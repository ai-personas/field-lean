/-!
================================================================================
MODULE M163: SECANT-INCREMENTAL RAYLEIGH SPLITTING, COLLAPSE OF THE
CALVERT-KEADY SERIES-PARALLEL TOPOLOGICAL SHIELD, CONDUCTANCE-ELASTICITY
THRESHOLD (E_g > 1) & OHM'S-LAW (s = 1) POWER-LAW UNIQUENESS
================================================================================
Constructed strictly bottom-up from raw elementary circuit building blocks
(two-terminal passive polynomial branch constitutive laws and local nodal KCL)
over an arbitrary `OrderedField F` (`Init`-only, zero external imports, zero
custom axioms, zero `propext`, zero `Quot.sound`, zero `Classical.choice`,
zero `sorryAx`).

Physical & Mathematical Breakthroughs Formalized:
1. While DC secant resistance (`R_sec = V / I`) obeys Rayleigh monotonicity on
   every Series-Parallel network for ALL strictly increasing passive
   nonlinearities (requiring a `K_4` Wheatstone minor for Braess/Rayleigh
   reversal, Calvert & Keady 1993 / M97), small-signal AC incremental
   driving-point resistance (`r_diff = dV / dI`) shatters the Series-Parallel
   topological shield even on a 2-branch parallel digon (at fixed DC current
   `I0`) and a 3-branch Series-Parallel divider (at fixed DC voltage `V0`).
2. Increasing a physical shunt resistance `Rp` (or opening a switch) strictly
   INCREASES DC secant resistance `R_sec` while strictly DECREASING AC
   incremental resistance `r_diff` (`dR_sec / dRp > 0 > dr_diff / dRp`)
   whenever conductance elasticity `E_g(V) = (V * i''(V)) / i'(V) > 1`.
3. Even for quadratic square-law elements (`s = 2`, `E_g <= 1`), which are
   provably shielded on all 2-branch digons and 3-branch fixed-`V0` dividers,
   Incremental Rayleigh Monotonicity collapses at Series-Parallel depth 2
   (4 branches) and dualizes to sublinear (`s = 1/2`) fixed-`V0` collapse,
   isolating Ohm's Law (`s = 1`, zero curvature) as the unique Rayleigh-monotone
   constitutive class on Series-Parallel networks.
================================================================================
-/

section M163IncrementalRayleighSeriesParallelCollapseModule

/-- Constructive natural-number embedding into `OrderedField F`. -/
def m163_natF {F : Type u} [OrderedField F] : Nat → F
  | 0 => 0
  | Nat.succ k => m163_natF k + 1

/-- Strictly passive, strictly monotone cubic two-terminal branch
    `i(v) = g0 * v + beta * v^3` (`g0 > 0, beta >= 0`), capturing odd-symmetric
    super-Ohmic COTS p-n junction curvature over an arbitrary `OrderedField F`
    without transcendental axioms. -/
structure m163_CubicPassiveBranch (F : Type u) where
  g0   : F
  beta : F

/-- Forward-quadrant quadratic (`s = 2`) passive branch `i(v) = g0 * v + k * v^2`
    (`g0 >= 0, k >= 0`), modeling a diode-connected zero-threshold square-law
    MOSFET (`V_DS = V_GS = v >= 0`). -/
structure m163_QuadraticPassiveBranch (F : Type u) where
  g0 : F
  k  : F

/-- Planar V-I dual current-controlled sublinear (`s = 1/2`) passive branch
    `v(i) = r0 * i + kappa * i^2` (`r0 >= 0, kappa >= 0` on `i >= 0`). -/
structure m163_DualSublinearBranch (F : Type u) where
  r0    : F
  kappa : F

/-- Constitutive branch current `i(v) = g0 * v + beta * (v * v^2)`. -/
def m163_cubicCurrent {F : Type u} [OrderedField F]
    (B : m163_CubicPassiveBranch F) (v : F) : F :=
  B.g0 * v + B.beta * (v * sq v)

/-- Exact first-order incremental (small-signal AC) conductance
    `g_diff(v) = di/dv = g0 + 3 * beta * v^2`. -/
def m163_cubicDiffCond {F : Type u} [OrderedField F]
    (B : m163_CubicPassiveBranch F) (v : F) : F :=
  B.g0 + 3 * (B.beta * sq v)

/-- Exact second-order curvature `i''(v) = 6 * beta * v`. -/
def m163_cubicSecondDeriv {F : Type u} [OrderedField F]
    (B : m163_CubicPassiveBranch F) (v : F) : F :=
  m163_natF 6 * (B.beta * v)

/-- Dimensionless conductance elasticity `E_g(v) = (v * i''(v)) / i'(v)`. -/
def m163_cubicElasticity {F : Type u} [OrderedField F]
    (B : m163_CubicPassiveBranch F) (v : F) : F :=
  (v * m163_cubicSecondDeriv B v) / m163_cubicDiffCond B v

/-- DC secant resistance `R_sec = V / I`. -/
def m163_secantRes {F : Type u} [OrderedField F] (V I : F) : F :=
  V / I

/-- Total DC current of a 2-branch parallel digon (`Rp || B`) at voltage `V`:
    `I_digon(Rp, V) = V / Rp + i_B(V)`. -/
def m163_digonCurrent {F : Type u} [OrderedField F]
    (B : m163_CubicPassiveBranch F) (Rp V : F) : F :=
  (V / Rp) + m163_cubicCurrent B V

/-- Total incremental conductance of a 2-branch parallel digon (`Rp || B`):
    `G_diff(Rp, V) = 1 / Rp + g_diff(V)`. -/
def m163_digonDiffCond {F : Type u} [OrderedField F]
    (B : m163_CubicPassiveBranch F) (Rp V : F) : F :=
  ((1 : F) / Rp) + m163_cubicDiffCond B V

/-- Incremental driving-point resistance of a 2-branch parallel digon (`Rp || B`):
    `r_diff(Rp, V) = 1 / G_diff(Rp, V)`. -/
def m163_digonDiffRes {F : Type u} [OrderedField F]
    (B : m163_CubicPassiveBranch F) (Rp V : F) : F :=
  (1 : F) / m163_digonDiffCond B Rp V

/-- Local nodal KCL at internal node `A` of a 3-branch Series-Parallel divider
    (`Rs` from terminal `V0` to `A`, in series with `Rp || B` from `A` to `0`):
    `(V0 - VA) / Rs = VA / Rp + i_B(VA)`. -/
def m163_sp3KCL {F : Type u} [OrderedField F]
    (Rs Rp : F) (B : m163_CubicPassiveBranch F) (V0 VA : F) : Prop :=
  (V0 - VA) / Rs = m163_digonCurrent B Rp VA

/-- Total DC current drawn from `V0` in the 3-branch Series-Parallel divider. -/
def m163_sp3Current {F : Type u} [OrderedField F] (Rs V0 VA : F) : F :=
  (V0 - VA) / Rs

/-- Incremental driving-point resistance of the 3-branch Series-Parallel divider:
    `r_diff = Rs + 1 / (1 / Rp + g_diff(VA))`. -/
def m163_sp3DiffRes {F : Type u} [OrderedField F]
    (Rs Rp : F) (B : m163_CubicPassiveBranch F) (VA : F) : F :=
  Rs + m163_digonDiffRes B Rp VA

/-- Constitutive current of a forward-biased quadratic (`s = 2`) passive branch:
    `i_Q(v) = g0 * v + k * v^2`. -/
def m163_quadCurrent {F : Type u} [OrderedField F]
    (Q : m163_QuadraticPassiveBranch F) (v : F) : F :=
  Q.g0 * v + Q.k * sq v

/-- Incremental conductance of a quadratic (`s = 2`) branch: `g_Q(v) = g0 + 2 * k * v`. -/
def m163_quadDiffCond {F : Type u} [OrderedField F]
    (Q : m163_QuadraticPassiveBranch F) (v : F) : F :=
  Q.g0 + 2 * (Q.k * v)

/-- Bottom parallel-stage incremental conductance `Gp + g0 + 2 * k * V` for a quadratic
    shunt pair (`Gp = 1 / Rp` in parallel with `Q`). -/
def m163_quadBotDiffCond {F : Type u} [OrderedField F]
    (Q : m163_QuadraticPassiveBranch F) (Gp V : F) : F :=
  Gp + m163_quadDiffCond Q V

/-- Incremental conductance of the 4-branch depth-2 Series-Parallel quadratic network
    `((Gp || Q1) + Gs1) || Q2` at inner voltage `v1` and terminal voltage `V`:
    `G_sp4 = ((Gp + g_Q1(v1)) * Gs1) / ((Gp + g_Q1(v1)) + Gs1) + g_Q2(V)`. -/
def m163_sp4QuadDiffCond {F : Type u} [OrderedField F]
    (Q1 Q2 : m163_QuadraticPassiveBranch F) (Gp Gs1 v1 V : F) : F :=
  ((m163_quadBotDiffCond Q1 Gp v1 * Gs1) / (m163_quadBotDiffCond Q1 Gp v1 + Gs1)) +
    m163_quadDiffCond Q2 V

/-- Incremental driving-point resistance `1 / G_sp4` of the 4-branch depth-2
    Series-Parallel quadratic network. -/
def m163_sp4QuadDiffRes {F : Type u} [OrderedField F]
    (Q1 Q2 : m163_QuadraticPassiveBranch F) (Gp Gs1 v1 V : F) : F :=
  (1 : F) / m163_sp4QuadDiffCond Q1 Q2 Gp Gs1 v1 V

/-- Constitutive voltage of a dual current-controlled sublinear (`s = 1/2`) branch:
    `v_D(i) = r0 * i + kappa * i^2`. -/
def m163_dualSublinearVoltage {F : Type u} [OrderedField F]
    (D : m163_DualSublinearBranch F) (i : F) : F :=
  D.r0 * i + D.kappa * sq i

/-- Incremental resistance of a dual sublinear (`s = 1/2`) branch:
    `r_D(i) = r0 + 2 * kappa * i`. -/
def m163_dualSublinearDiffRes {F : Type u} [OrderedField F]
    (D : m163_DualSublinearBranch F) (i : F) : F :=
  D.r0 + 2 * (D.kappa * i)

/-- Incremental driving-point resistance of the planar V-I dual 4-branch depth-2
    Series-Parallel sublinear (`s = 1/2`) network `((Rs_var + D1) || Rp1) + D2`
    at branch-1 current `i1` and total current `I`:
    `r_dual_sp4 = (((Rs_var + r_D1(i1)) * Rp1) / ((Rs_var + r_D1(i1)) + Rp1)) + r_D2(I)`. -/
def m163_sp4DualSublinearDiffRes {F : Type u} [OrderedField F]
    (D1 D2 : m163_DualSublinearBranch F) (Rs_var Rp1 i1 I : F) : F :=
  (((Rs_var + m163_dualSublinearDiffRes D1 i1) * Rp1) /
    ((Rs_var + m163_dualSublinearDiffRes D1 i1) + Rp1)) +
    m163_dualSublinearDiffRes D2 I

-- ============================================================================
-- PRIVATE CONSTRUCTIVE ALGEBRAIC & ORDER HELPERS (ZERO AXIOMS)
-- ============================================================================

private theorem m163_one_pos {F : Type u} [OrderedField F] : (0 : F) < 1 :=
  OrderedField.zero_lt_one

private theorem m163_one_ne_zero {F : Type u} [OrderedField F] : (1 : F) ≠ 0 :=
  ne_of_gt m163_one_pos

private theorem m163_natF_add {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m163_natF (a + b) : F) = m163_natF a + m163_natF b
  | 0 => by
      have h0 : (m163_natF 0 : F) = 0 := rfl
      rw [h0, add_zero]
      exact rfl
  | Nat.succ b => by
      have hs : (m163_natF (a + Nat.succ b) : F) = m163_natF (a + b) + 1 := rfl
      have hsb : (m163_natF (Nat.succ b) : F) = m163_natF b + 1 := rfl
      rw [hs, hsb, m163_natF_add a b, add_assoc]

private theorem m163_natF_mul {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m163_natF (a * b) : F) = m163_natF a * m163_natF b
  | 0 => by
      have h0 : (m163_natF 0 : F) = 0 := rfl
      rw [h0, mul_zero]
      exact rfl
  | Nat.succ b => by
      have hm : (m163_natF (a * Nat.succ b) : F) = m163_natF (a * b + a) := rfl
      have hsb : (m163_natF (Nat.succ b) : F) = m163_natF b + 1 := rfl
      rw [hm, m163_natF_add (a * b) a, m163_natF_mul a b, hsb, mul_add, mul_one]

private theorem m163_natF_succ_pos {F : Type u} [OrderedField F] :
    ∀ (k : Nat), (0 : F) < m163_natF (Nat.succ k)
  | 0 => by
      have h1 : (m163_natF 1 : F) = 0 + 1 := rfl
      rw [h1, zero_add]
      exact m163_one_pos
  | Nat.succ k =>
      add_pos (m163_natF_succ_pos k) m163_one_pos

private theorem m163_natF_lt {F : Type u} [OrderedField F] {a d : Nat} :
    (m163_natF a : F) < m163_natF (a + Nat.succ d) := by
  rw [m163_natF_add a (Nat.succ d)]
  apply lt_of_sub_pos
  rw [add_comm (m163_natF a) (m163_natF (Nat.succ d)), add_sub_cancel]
  exact m163_natF_succ_pos d

private theorem m163_natF_1 {F : Type u} [OrderedField F] : (m163_natF 1 : F) = 1 :=
  zero_add 1

private theorem m163_natF_2 {F : Type u} [OrderedField F] : (m163_natF 2 : F) = 2 := by
  show ((0 : F) + 1) + 1 = 1 + 1
  rw [zero_add]

private theorem m163_natF_3 {F : Type u} [OrderedField F] : (m163_natF 3 : F) = 3 := by
  show (((0 : F) + 1) + 1) + 1 = (1 + 1) + 1
  rw [zero_add]

private theorem m163_natF_4 {F : Type u} [OrderedField F] : (m163_natF 4 : F) = 4 := by
  show ((((0 : F) + 1) + 1) + 1) + 1 = (1 + 1) + (1 + 1)
  rw [zero_add, add_assoc (1 + 1) 1 1]

private theorem m163_div_eq_of_mul_eq {F : Type u} [OrderedField F]
    {a b c : F} (hb : b ≠ 0) (h : b * c = a) : a / b = c :=
  ((eq_div_iff_mul_eq hb).mpr h).symm

private theorem m163_div_self {F : Type u} [OrderedField F] {a : F} (ha : a ≠ 0) :
    a / a = 1 :=
  m163_div_eq_of_mul_eq ha (mul_one a)

private theorem m163_div_one {F : Type u} [OrderedField F] (a : F) :
    a / 1 = a :=
  m163_div_eq_of_mul_eq m163_one_ne_zero (one_mul a)

private theorem m163_inv_ne_zero {F : Type u} [OrderedField F] {a : F} (ha : a ≠ 0) :
    inv a ≠ 0 := by
  intro h0
  have h1 : (1 : F) = 0 := by
    rw [← mul_inv_cancel ha, h0, mul_zero]
  exact m163_one_ne_zero h1

private theorem m163_div_add_div {F : Type u} [OrderedField F]
    (a : F) {b : F} (c : F) {d : F} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) + (c / d) = (a * d + c * b) / (b * d) := by
  apply Eq.symm
  apply m163_div_eq_of_mul_eq (mul_ne_zero hb hd)
  rw [mul_add]
  have h1 : (b * d) * (a / b) = a * d := by
    calc (b * d) * (a / b)
      _ = (d * b) * (a / b) := by rw [mul_comm b d]
      _ = d * (b * (a / b)) := mul_assoc d b (a / b)
      _ = d * a := by rw [mul_div_cancel_left a hb]
      _ = a * d := mul_comm d a
  have h2 : (b * d) * (c / d) = c * b := by
    calc (b * d) * (c / d)
      _ = b * (d * (c / d)) := mul_assoc b d (c / d)
      _ = b * c := by rw [mul_div_cancel_left c hd]
      _ = c * b := mul_comm b c
  rw [h1, h2]

private theorem m163_div_sub_div {F : Type u} [OrderedField F]
    (a : F) {b : F} (c : F) {d : F} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) - (c / d) = (a * d - c * b) / (b * d) := by
  apply Eq.symm
  apply m163_div_eq_of_mul_eq (mul_ne_zero hb hd)
  rw [mul_sub]
  have h1 : (b * d) * (a / b) = a * d := by
    calc (b * d) * (a / b)
      _ = (d * b) * (a / b) := by rw [mul_comm b d]
      _ = d * (b * (a / b)) := mul_assoc d b (a / b)
      _ = d * a := by rw [mul_div_cancel_left a hb]
      _ = a * d := mul_comm d a
  have h2 : (b * d) * (c / d) = c * b := by
    calc (b * d) * (c / d)
      _ = b * (d * (c / d)) := mul_assoc b d (c / d)
      _ = b * c := by rw [mul_div_cancel_left c hd]
      _ = c * b := mul_comm b c
  rw [h1, h2]

private theorem m163_div_mul_div {F : Type u} [OrderedField F]
    {b d : F} (a c : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  apply (eq_div_iff_mul_eq (mul_ne_zero hb hd)).mpr
  calc (b * d) * ((a / b) * (c / d))
    _ = (b * (a / b)) * (d * (c / d)) := mul_mul_mul_comm b d (a / b) (c / d)
    _ = a * c := by rw [mul_div_cancel_left a hb, mul_div_cancel_left c hd]

private theorem m163_div_div_eq_mul_div {F : Type u} [OrderedField F]
    (a : F) {b c : F} (hb : b ≠ 0) (hc : c ≠ 0) :
    a / (b / c) = (a * c) / b := by
  have hbc : b / c ≠ 0 := by
    rw [div_eq_mul_inv]
    exact mul_ne_zero hb (m163_inv_ne_zero hc)
  apply m163_div_eq_of_mul_eq hbc
  calc (b / c) * ((a * c) / b)
    _ = ((b / c) * (a * c)) / b := by
        rw [div_eq_mul_inv (a * c) b, ← mul_assoc (b / c) (a * c) (inv b), ← div_eq_mul_inv]
    _ = (((b / c) * c) * a) / b := by
        rw [mul_comm a c, ← mul_assoc (b / c) c a]
    _ = (b * a) / b := by rw [div_mul_cancel b hc]
    _ = a := by rw [mul_comm b a, mul_div_cancel_right a hb]

private theorem m163_one_div_div {F : Type u} [OrderedField F]
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    (1 : F) / (a / b) = b / a := by
  rw [m163_div_div_eq_mul_div (1 : F) ha hb, one_mul]

private theorem m163_div_div_eq_div_mul {F : Type u} [OrderedField F]
    (a : F) {b c : F} (hb : b ≠ 0) (hc : c ≠ 0) :
    (a / b) / c = a / (b * c) := by
  apply Eq.symm
  apply m163_div_eq_of_mul_eq (mul_ne_zero hb hc)
  calc (b * c) * ((a / b) / c)
    _ = b * (c * ((a / b) / c)) := mul_assoc b c _
    _ = b * (a / b) := by rw [mul_div_cancel_left (a / b) hc]
    _ = a := mul_div_cancel_left a hb

private theorem m163_mul_div_mul_left {F : Type u} [OrderedField F]
    {k : F} (a : F) {b : F} (hk : k ≠ 0) (hb : b ≠ 0) :
    (k * a) / (k * b) = a / b := by
  rw [← m163_div_mul_div k a hk hb, m163_div_self hk, one_mul]

private theorem m163_lt_of_mul_pos_right {F : Type u} [OrderedField F]
    {a b c : F} (hc : (0 : F) < c) (h : a * c < b * c) : a < b := by
  have hinv : (0 : F) < inv c := inv_pos hc
  have hne : c ≠ 0 := ne_of_gt hc
  have hm := mul_lt_mul_of_pos_right h hinv
  rw [mul_assoc a c (inv c), mul_assoc b c (inv c), mul_inv_cancel hne, mul_one, mul_one] at hm
  exact hm

private theorem m163_lt_of_mul_pos_left {F : Type u} [OrderedField F]
    {a b c : F} (hc : (0 : F) < c) (h : c * a < c * b) : a < b := by
  rw [mul_comm c a, mul_comm c b] at h
  exact m163_lt_of_mul_pos_right hc h

private theorem m163_div_lt_div_iff_of_pos {F : Type u} [OrderedField F]
    (a : F) {b : F} (c : F) {d : F} (hb : (0 : F) < b) (hd : (0 : F) < d) :
    (a / b < c / d) ↔ (a * d < c * b) := by
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hd0 : d ≠ 0 := ne_of_gt hd
  have hbd : (0 : F) < b * d := OrderedField.mul_pos hb hd
  have hL : (a / b) * (b * d) = a * d := by
    rw [← mul_assoc (a / b) b d, div_mul_cancel a hb0]
  have hR : (c / d) * (b * d) = c * b := by
    rw [mul_comm b d, ← mul_assoc (c / d) d b, div_mul_cancel c hd0]
  constructor
  · intro h
    have hm := mul_lt_mul_of_pos_right h hbd
    rw [hL, hR] at hm
    exact hm
  · intro h
    apply m163_lt_of_mul_pos_right hbd
    rw [hL, hR]
    exact h

private theorem m163_inv_lt_inv_of_pos {F : Type u} [OrderedField F]
    {a b : F} (ha : (0 : F) < a) (hab : a < b) :
    (1 : F) / b < (1 : F) / a := by
  have hb : (0 : F) < b := OrderedField.lt_trans ha hab
  apply (m163_div_lt_div_iff_of_pos (1 : F) (1 : F) hb ha).mpr
  rw [one_mul, one_mul]
  exact hab

private theorem m163_add_lt_add_of_lt_of_le {F : Type u} [OrderedField F]
    {a b c d : F} (hab : a < b) (hcd : c ≤ d) : a + c < b + d := by
  have h1 : c + a < c + b := OrderedField.add_lt_add_left hab c
  rw [add_comm c a, add_comm c b] at h1
  cases (le_iff_lt_or_eq c d).mp hcd with
  | inl hlt =>
    have h2 : b + c < b + d := OrderedField.add_lt_add_left hlt b
    exact OrderedField.lt_trans h1 h2
  | inr heq =>
    rw [← heq]
    exact h1

private theorem m163_add_lt_add {F : Type u} [OrderedField F]
    {a b c d : F} (hab : a < b) (hcd : c < d) : a + c < b + d :=
  m163_add_lt_add_of_lt_of_le hab (le_of_lt hcd)

private theorem m163_cubic_diff_factor {F : Type u} [OrderedField F] (v2 v1 : F) :
    v2 * sq v2 - v1 * sq v1 = (v2 - v1) * (sq v2 + v2 * v1 + sq v1) := by
  unfold sq
  calc v2 * (v2 * v2) - v1 * (v1 * v1)
    _ = ((v2 * (v2 * v2) - v1 * (v2 * v2)) + (v1 * (v2 * v2) - v1 * (v1 * v1))) := by
        rw [sub_add_sub_cancel]
    _ = ((v2 - v1) * (v2 * v2)) + (v1 * ((v2 * v2) - (v1 * v1))) := by
        rw [sub_mul v2 v1 (v2 * v2), mul_sub v1 (v2 * v2) (v1 * v1)]
    _ = ((v2 - v1) * (v2 * v2)) + (v1 * ((v2 - v1) * (v2 + v1))) := by
        have hsq : (v2 - v1) * (v2 + v1) = (v2 * v2) - (v1 * v1) := by
          rw [mul_add, sub_mul, sub_mul, mul_comm v1 v2, sub_add_sub_cancel]
        rw [hsq]
    _ = ((v2 - v1) * (v2 * v2)) + ((v2 - v1) * (v2 * v1 + v1 * v1)) := by
        have hmid : v1 * ((v2 - v1) * (v2 + v1)) = (v2 - v1) * (v2 * v1 + v1 * v1) := by
          calc v1 * ((v2 - v1) * (v2 + v1))
            _ = (v1 * (v2 - v1)) * (v2 + v1) := (mul_assoc v1 (v2 - v1) (v2 + v1)).symm
            _ = ((v2 - v1) * v1) * (v2 + v1) := by rw [mul_comm v1 (v2 - v1)]
            _ = (v2 - v1) * (v1 * (v2 + v1)) := mul_assoc (v2 - v1) v1 (v2 + v1)
            _ = (v2 - v1) * (v2 * v1 + v1 * v1) := by rw [mul_add v1 v2 v1, mul_comm v1 v2]
        rw [hmid]
    _ = (v2 - v1) * ((v2 * v2) + (v2 * v1 + v1 * v1)) := (mul_add (v2 - v1) _ _).symm
    _ = (v2 - v1) * (v2 * v2 + v2 * v1 + v1 * v1) := by rw [← add_assoc (v2 * v2) (v2 * v1) (v1 * v1)]

private theorem m163_cubic_sos_kernel {F : Type u} [OrderedField F] (v2 v1 : F) :
    sq v2 + v2 * v1 + sq v1 = sq (v2 + v1 / 2) + (3 * sq v1) / 4 := by
  apply eq_of_mul_right_cancel four_ne_zero
  have h4 : (4 : F) = 2 * 2 := by
    rw [← m163_natF_2, ← m163_natF_mul 2 2, m163_natF_4]
  have h_sq_term : sq (v2 + v1 / 2) * 4 = sq (2 * v2 + v1) := by
    unfold sq
    calc ((v2 + v1 / 2) * (v2 + v1 / 2)) * 4
      _ = ((v2 + v1 / 2) * (v2 + v1 / 2)) * (2 * 2) := by rw [h4]
      _ = ((v2 + v1 / 2) * 2) * ((v2 + v1 / 2) * 2) :=
          mul_mul_mul_comm (v2 + v1 / 2) (v2 + v1 / 2) 2 2
      _ = (2 * v2 + v1) * (2 * v2 + v1) := by
          have hlin : (v2 + v1 / 2) * 2 = 2 * v2 + v1 := by
            rw [add_mul, mul_comm v2 2, div_mul_cancel v1 two_ne_zero]
          rw [hlin]
  have h_rhs : (sq (v2 + v1 / 2) + (3 * sq v1) / 4) * 4 =
      sq (2 * v2 + v1) + 3 * sq v1 := by
    rw [add_mul, h_sq_term, div_mul_cancel (3 * sq v1) four_ne_zero]
  have h_expand : sq (2 * v2 + v1) + 3 * sq v1 = (sq v2 + v2 * v1 + sq v1) * 4 := by
    unfold sq
    have h22 : (2 : F) * 2 = 4 := h4.symm
    have h2v : (2 * v2) * (2 * v2) = (v2 * v2) * 4 := by
      calc (2 * v2) * (2 * v2)
        _ = (2 * 2) * (v2 * v2) := mul_mul_mul_comm 2 v2 2 v2
        _ = 4 * (v2 * v2) := by rw [h22]
        _ = (v2 * v2) * 4 := mul_comm 4 (v2 * v2)
    have hcross : (2 * v2) * v1 + v1 * (2 * v2) = (v2 * v1) * 4 := by
      have hc1 : (2 * v2) * v1 = (v2 * v1) * 2 := by
        rw [mul_assoc 2 v2 v1, mul_comm 2 (v2 * v1)]
      have hc2 : v1 * (2 * v2) = (v2 * v1) * 2 := by
        rw [mul_comm v1 (2 * v2), hc1]
      rw [hc1, hc2, ← mul_add (v2 * v1) 2 2]
      rfl
    have hv1 : (v1 * v1) + 3 * (v1 * v1) = (v1 * v1) * 4 := by
      have h13 : (1 : F) + 3 = 4 := by
        rw [← m163_natF_1, ← m163_natF_3, ← m163_natF_add 1 3, m163_natF_4]
      calc (v1 * v1) + 3 * (v1 * v1)
        _ = 1 * (v1 * v1) + 3 * (v1 * v1) := by rw [one_mul]
        _ = (1 + 3) * (v1 * v1) := (add_mul 1 3 (v1 * v1)).symm
        _ = 4 * (v1 * v1) := by rw [h13]
        _ = (v1 * v1) * 4 := mul_comm 4 (v1 * v1)
    calc (2 * v2 + v1) * (2 * v2 + v1) + 3 * (v1 * v1)
      _ = (((2 * v2) * (2 * v2) + (2 * v2) * v1) + (v1 * (2 * v2) + v1 * v1)) + 3 * (v1 * v1) := by
          rw [add_mul (2 * v2) v1 (2 * v2 + v1), mul_add (2 * v2) (2 * v2) v1, mul_add v1 (2 * v2) v1]
      _ = ((2 * v2) * (2 * v2) + ((2 * v2) * v1 + v1 * (2 * v2))) + ((v1 * v1) + 3 * (v1 * v1)) := by
          rw [add_assoc ((2 * v2) * (2 * v2)) ((2 * v2) * v1) (v1 * (2 * v2) + v1 * v1),
              ← add_assoc ((2 * v2) * v1) (v1 * (2 * v2)) (v1 * v1),
              ← add_assoc ((2 * v2) * (2 * v2)) ((2 * v2) * v1 + v1 * (2 * v2)) (v1 * v1),
              add_assoc (((2 * v2) * (2 * v2)) + ((2 * v2) * v1 + v1 * (2 * v2))) (v1 * v1) (3 * (v1 * v1))]
      _ = ((v2 * v2) * 4 + (v2 * v1) * 4) + (v1 * v1) * 4 := by rw [h2v, hcross, hv1]
      _ = (v2 * v2 + v2 * v1 + v1 * v1) * 4 := by rw [← add_mul, ← add_mul]
  exact (h_rhs.trans h_expand).symm

-- ============================================================================
-- THEOREM 1: CUBIC PASSIVE BRANCH STRICT PASSIVITY & SECANT MONOTONICITY
-- ============================================================================
/-- **Theorem 1 (`m163_cubic_branch_strict_passivity_and_secant_monotonicity`)**:
    Over ANY `OrderedField F`, every cubic branch `i(v) = g0 * v + beta * v^3`
    with `g0 > 0` and `beta >= 0`:
    1. Satisfies exact sum-of-squares secant factorization (zero calculus!):
       `i(v2) - i(v1) = (v2 - v1) * (g0 + beta * ((v2 + v1 / 2)^2 + (3 * v1^2) / 4))`.
    2. Satisfies `IsDriftDiffusionDiode` (`i(0) = 0` and `v1 < v2 -> i(v1) < i(v2)`).
    3. Strictly dissipates power `0 < v * i(v)` for all `v != 0` (`0 <= v * i(v)` everywhere)
       and has strictly positive incremental conductance `0 < g0 <= g_diff(v)`. -/
theorem m163_cubic_branch_strict_passivity_and_secant_monotonicity
    {F : Type u} [OrderedField F] (B : m163_CubicPassiveBranch F)
    (hg0 : (0 : F) < B.g0) (hbeta : (0 : F) ≤ B.beta) :
    (∀ v1 v2 : F,
      m163_cubicCurrent B v2 - m163_cubicCurrent B v1 =
        (v2 - v1) * (B.g0 + B.beta * (sq (v2 + v1 / 2) + (3 * sq v1) / 4))) ∧
    IsDriftDiffusionDiode (m163_cubicCurrent B) ∧
    (∀ v : F, v ≠ 0 → (0 : F) < v * m163_cubicCurrent B v) ∧
    (∀ v : F, (0 : F) ≤ v * m163_cubicCurrent B v) ∧
    (∀ v : F, B.g0 ≤ m163_cubicDiffCond B v ∧ (0 : F) < m163_cubicDiffCond B v) := by
  have hFactor : ∀ v1 v2 : F,
      m163_cubicCurrent B v2 - m163_cubicCurrent B v1 =
        (v2 - v1) * (B.g0 + B.beta * (sq (v2 + v1 / 2) + (3 * sq v1) / 4)) := by
    intro v1 v2
    unfold m163_cubicCurrent
    calc (B.g0 * v2 + B.beta * (v2 * sq v2)) - (B.g0 * v1 + B.beta * (v1 * sq v1))
      _ = (B.g0 * v2 - B.g0 * v1) + (B.beta * (v2 * sq v2) - B.beta * (v1 * sq v1)) := by
          rw [← sub_add_sub_comm]
      _ = B.g0 * (v2 - v1) + B.beta * (v2 * sq v2 - v1 * sq v1) := by
          rw [← mul_sub B.g0 v2 v1, ← mul_sub B.beta (v2 * sq v2) (v1 * sq v1)]
      _ = (v2 - v1) * B.g0 + B.beta * ((v2 - v1) * (sq (v2 + v1 / 2) + (3 * sq v1) / 4)) := by
          rw [mul_comm B.g0 (v2 - v1), m163_cubic_diff_factor v2 v1, m163_cubic_sos_kernel v2 v1]
      _ = (v2 - v1) * B.g0 + (v2 - v1) * (B.beta * (sq (v2 + v1 / 2) + (3 * sq v1) / 4)) := by
          rw [← mul_assoc B.beta (v2 - v1) _, mul_comm B.beta (v2 - v1), mul_assoc (v2 - v1) B.beta _]
      _ = (v2 - v1) * (B.g0 + B.beta * (sq (v2 + v1 / 2) + (3 * sq v1) / 4)) :=
          (mul_add (v2 - v1) _ _).symm

  have hDiode : IsDriftDiffusionDiode (m163_cubicCurrent B) := by
    refine ⟨?_, ?_⟩
    · unfold m163_cubicCurrent
      rw [mul_zero, zero_mul, mul_zero, add_zero]
    · intro v1 v2 hlt
      apply lt_of_sub_pos
      rw [hFactor v1 v2]
      have hdv : (0 : F) < v2 - v1 := sub_pos_of_lt hlt
      have h3v1 : (0 : F) ≤ (3 * sq v1) / 4 := by
        rw [div_eq_mul_inv]
        exact mul_nonneg (mul_nonneg (le_of_lt three_pos) (sq_nonneg v1))
          (le_of_lt (inv_pos four_pos))
      have hker : (0 : F) ≤ sq (v2 + v1 / 2) + (3 * sq v1) / 4 :=
        add_nonneg (sq_nonneg (v2 + v1 / 2)) h3v1
      have hsec : (0 : F) < B.g0 + B.beta * (sq (v2 + v1 / 2) + (3 * sq v1) / 4) :=
        add_pos_of_pos_of_nonneg hg0 (mul_nonneg hbeta hker)
      exact OrderedField.mul_pos hdv hsec

  have hDiff : ∀ v : F, B.g0 ≤ m163_cubicDiffCond B v ∧ (0 : F) < m163_cubicDiffCond B v := by
    intro v
    unfold m163_cubicDiffCond
    have hterm : (0 : F) ≤ 3 * (B.beta * sq v) :=
      mul_nonneg (le_of_lt three_pos) (mul_nonneg hbeta (sq_nonneg v))
    have hle : B.g0 ≤ B.g0 + 3 * (B.beta * sq v) := by
      apply hyst_sub_nonneg_iff.mp
      rw [add_comm B.g0 (3 * (B.beta * sq v)), add_sub_cancel]
      exact hterm
    exact ⟨hle, add_pos_of_pos_of_nonneg hg0 hterm⟩

  exact ⟨hFactor, hDiode, fun _ hv => diode_strict_pos_power hDiode hv,
    diode_nonneg_power hDiode, hDiff⟩

-- ============================================================================
-- THEOREM 2: EXACT FIRST-ORDER ALGEBRAIC INCREMENT IDENTITY (ZERO CALCULUS)
-- ============================================================================
/-- **Theorem 2 (`m163_cubic_exact_first_order_increment_identity`)**:
    Exact finite-increment decomposition over `OrderedField F`:
    `i(v + dv) - i(v) = g_diff(v) * dv + beta * (3 * v * dv^2 + dv^3)`.
    Constructively grounds `m163_cubicDiffCond` as the exact linear small-signal
    conductance operator without limits or analytic axioms. -/
theorem m163_cubic_exact_first_order_increment_identity
    {F : Type u} [OrderedField F] (B : m163_CubicPassiveBranch F) (v dv : F) :
    m163_cubicCurrent B (v + dv) - m163_cubicCurrent B v =
      m163_cubicDiffCond B v * dv + B.beta * (3 * (v * sq dv) + dv * sq dv) := by
  unfold m163_cubicCurrent m163_cubicDiffCond
  have hDiffSub : (v + dv) - v = dv := by
    rw [add_comm v dv, add_sub_cancel]
  have hCube : (v + dv) * sq (v + dv) - v * sq v =
      (3 * sq v) * dv + (3 * (v * sq dv) + dv * sq dv) := by
    rw [m163_cubic_diff_factor (v + dv) v, hDiffSub]
    unfold sq
    have h1 : (v + dv) * (v + dv) = (v * v + v * dv) + (v * dv + dv * dv) := by
      rw [add_mul v dv (v + dv), mul_add v v dv, mul_add dv v dv, mul_comm dv v]
    have h2 : (v + dv) * v = v * v + v * dv := by
      rw [add_mul, mul_comm dv v]
    have h3vv : ((v * v + v * v) + v * v) = 3 * (v * v) := by
      show (v * v + v * v) + v * v = ((1 + 1) + 1) * (v * v)
      rw [add_mul, add_mul, one_mul]
    have h3vdv : ((v * dv + v * dv) + v * dv) = 3 * (v * dv) := by
      show (v * dv + v * dv) + v * dv = ((1 + 1) + 1) * (v * dv)
      rw [add_mul, add_mul, one_mul]
    have hsum : (v + dv) * (v + dv) + (v + dv) * v + v * v =
        3 * (v * v) + (3 * (v * dv) + dv * dv) := by
      rw [h1, h2]
      have hinner : ((v * v + v * dv) + (v * dv + dv * dv)) + (v * v + v * dv) =
          (v * v + v * v) + ((v * dv + v * dv) + (v * dv + dv * dv)) := by
        calc ((v * v + v * dv) + (v * dv + dv * dv)) + (v * v + v * dv)
          _ = ((v * v + v * dv) + (v * v + v * dv)) + (v * dv + dv * dv) := by
              rw [add_assoc (v * v + v * dv) (v * dv + dv * dv) (v * v + v * dv),
                  add_comm (v * dv + dv * dv) (v * v + v * dv),
                  ← add_assoc (v * v + v * dv) (v * v + v * dv) (v * dv + dv * dv)]
          _ = ((v * v + v * v) + (v * dv + v * dv)) + (v * dv + dv * dv) := by
              rw [add_add_add_comm (v * v) (v * dv) (v * v) (v * dv)]
          _ = (v * v + v * v) + ((v * dv + v * dv) + (v * dv + dv * dv)) :=
              add_assoc (v * v + v * v) (v * dv + v * dv) (v * dv + dv * dv)
      rw [hinner]
      calc ((v * v + v * v) + ((v * dv + v * dv) + (v * dv + dv * dv))) + v * v
        _ = ((v * v + v * v) + v * v) + (((v * dv + v * dv) + v * dv) + dv * dv) := by
            rw [add_assoc (v * v + v * v) _ (v * v),
                add_comm ((v * dv + v * dv) + (v * dv + dv * dv)) (v * v),
                ← add_assoc (v * v + v * v) (v * v) _,
                ← add_assoc (v * dv + v * dv) (v * dv) (dv * dv)]
        _ = 3 * (v * v) + (3 * (v * dv) + dv * dv) := by rw [h3vv, h3vdv]
    rw [hsum, mul_comm dv (3 * (v * v) + (3 * (v * dv) + dv * dv)), add_mul]
    have hmid : (3 * (v * dv) + dv * dv) * dv = 3 * (v * (dv * dv)) + dv * (dv * dv) := by
      rw [add_mul, mul_assoc 3 (v * dv) dv, mul_assoc v dv dv, mul_comm (dv * dv) dv]
    rw [hmid]
  calc (B.g0 * (v + dv) + B.beta * ((v + dv) * sq (v + dv))) - (B.g0 * v + B.beta * (v * sq v))
    _ = (B.g0 * (v + dv) - B.g0 * v) + (B.beta * ((v + dv) * sq (v + dv)) - B.beta * (v * sq v)) := by
        rw [← sub_add_sub_comm]
    _ = B.g0 * dv + B.beta * ((v + dv) * sq (v + dv) - v * sq v) := by
        rw [← mul_sub B.g0 (v + dv) v, hDiffSub, ← mul_sub B.beta _ _]
    _ = B.g0 * dv + B.beta * ((3 * sq v) * dv + (3 * (v * sq dv) + dv * sq dv)) := by rw [hCube]
    _ = (B.g0 * dv + (3 * (B.beta * sq v)) * dv) + B.beta * (3 * (v * sq dv) + dv * sq dv) := by
        rw [mul_add B.beta ((3 * sq v) * dv) _, ← add_assoc (B.g0 * dv) _ _]
        have hassoc : B.beta * ((3 * sq v) * dv) = (3 * (B.beta * sq v)) * dv := by
          calc B.beta * ((3 * sq v) * dv)
            _ = (B.beta * (3 * sq v)) * dv := (mul_assoc B.beta (3 * sq v) dv).symm
            _ = ((B.beta * 3) * sq v) * dv := by rw [← mul_assoc B.beta 3 (sq v)]
            _ = ((3 * B.beta) * sq v) * dv := by rw [mul_comm B.beta 3]
            _ = (3 * (B.beta * sq v)) * dv := by rw [mul_assoc 3 B.beta (sq v)]
        rw [hassoc]
    _ = (B.g0 + 3 * (B.beta * sq v)) * dv + B.beta * (3 * (v * sq dv) + dv * sq dv) := by
        rw [← add_mul]

-- ============================================================================
-- THEOREM 3: UNIVERSAL DC SECANT RAYLEIGH MONOTONICITY ON PARALLEL DIGONS
-- ============================================================================
/-- **Theorem 3 (`m163_parallel_digon_dc_secant_rayleigh_monotonicity`)**:
    In ANY 2-branch parallel digon (`Rp || B`) with strictly passive monotone `B`
    driven at fixed positive DC current `I0 > 0`, increasing shunt resistance
    `0 < Rp1 < Rp2` ALWAYS strictly increases terminal DC voltage `V1 < V2` and
    strictly increases DC secant resistance `R_sec(Rp1) < R_sec(Rp2)`. -/
theorem m163_parallel_digon_dc_secant_rayleigh_monotonicity
    {F : Type u} [OrderedField F] (B : m163_CubicPassiveBranch F)
    {Rp1 Rp2 V1 V2 I0 : F}
    (hg0 : (0 : F) < B.g0) (hbeta : (0 : F) ≤ B.beta)
    (hRp1 : (0 : F) < Rp1) (hRpLt : Rp1 < Rp2)
    (hV1 : (0 : F) < V1) (hI0 : (0 : F) < I0)
    (hKCL1 : m163_digonCurrent B Rp1 V1 = I0)
    (hKCL2 : m163_digonCurrent B Rp2 V2 = I0) :
    V1 < V2 ∧ m163_secantRes V1 I0 < m163_secantRes V2 I0 := by
  have hRp2 : (0 : F) < Rp2 := OrderedField.lt_trans hRp1 hRpLt
  have hDiode := (m163_cubic_branch_strict_passivity_and_secant_monotonicity B hg0 hbeta).2.1
  have hVlt : V1 < V2 := by
    cases OrderedField.lt_trichotomy V1 V2 with
    | inl hlt => exact hlt
    | inr hrest =>
      have hShunt : V1 / Rp2 < V1 / Rp1 :=
        (m163_div_lt_div_iff_of_pos V1 V1 hRp2 hRp1).mpr (mul_lt_mul_of_pos_left hRpLt hV1)
      cases hrest with
      | inl heq =>
        have hltI : m163_digonCurrent B Rp2 V2 < m163_digonCurrent B Rp1 V1 := by
          unfold m163_digonCurrent
          rw [← heq]
          exact m163_add_lt_add_of_lt_of_le hShunt (le_refl _)
        rw [hKCL1, hKCL2] at hltI
        exact False.elim (OrderedField.lt_irrefl I0 hltI)
      | inr hgt =>
        have hV2_div : V2 / Rp2 < V1 / Rp2 := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_lt_mul_of_pos_right hgt (inv_pos hRp2)
        have hShunt2 : V2 / Rp2 < V1 / Rp1 := OrderedField.lt_trans hV2_div hShunt
        have hCurrLt : m163_cubicCurrent B V2 < m163_cubicCurrent B V1 :=
          hDiode.strict_mono V2 V1 hgt
        have hltI : m163_digonCurrent B Rp2 V2 < m163_digonCurrent B Rp1 V1 :=
          m163_add_lt_add hShunt2 hCurrLt
        rw [hKCL1, hKCL2] at hltI
        exact False.elim (OrderedField.lt_irrefl I0 hltI)
  have hSec : m163_secantRes V1 I0 < m163_secantRes V2 I0 := by
    unfold m163_secantRes
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_lt_mul_of_pos_right hVlt (inv_pos hI0)
  exact ⟨hVlt, hSec⟩

-- ============================================================================
-- THEOREM 4: UNIVERSAL DC SECANT RAYLEIGH MONOTONICITY ON 3-BRANCH SP DIVIDERS
-- ============================================================================
/-- **Theorem 4 (`m163_sp3_divider_dc_secant_rayleigh_monotonicity`)**:
    In ANY 3-branch Series-Parallel divider (`Rs` in series with `Rp || B`) driven
    at fixed terminal voltage `V0 > 0`, increasing shunt resistance `0 < Rp1 < Rp2`
    strictly raises internal node voltage `VA1 < VA2`, strictly reduces total DC
    current `I2 < I1`, and strictly increases DC secant resistance
    `R_sec(Rp1) < R_sec(Rp2)` (Calvert-Keady Series-Parallel DC Rayleigh law). -/
theorem m163_sp3_divider_dc_secant_rayleigh_monotonicity
    {F : Type u} [OrderedField F] (B : m163_CubicPassiveBranch F)
    {Rs Rp1 Rp2 V0 VA1 VA2 : F}
    (hg0 : (0 : F) < B.g0) (hbeta : (0 : F) ≤ B.beta)
    (hRs : (0 : F) < Rs) (hRp1 : (0 : F) < Rp1) (hRpLt : Rp1 < Rp2)
    (hV0 : (0 : F) < V0) (hVA1 : (0 : F) < VA1) (hVA2lt : VA2 < V0)
    (hKCL1 : m163_sp3KCL Rs Rp1 B V0 VA1)
    (hKCL2 : m163_sp3KCL Rs Rp2 B V0 VA2) :
    VA1 < VA2 ∧
    m163_sp3Current Rs V0 VA2 < m163_sp3Current Rs V0 VA1 ∧
    m163_secantRes V0 (m163_sp3Current Rs V0 VA1) <
      m163_secantRes V0 (m163_sp3Current Rs V0 VA2) := by
  have hRp2 : (0 : F) < Rp2 := OrderedField.lt_trans hRp1 hRpLt
  have hDiode := (m163_cubic_branch_strict_passivity_and_secant_monotonicity B hg0 hbeta).2.1
  have hVAlt : VA1 < VA2 := by
    cases OrderedField.lt_trichotomy VA1 VA2 with
    | inl hlt => exact hlt
    | inr hrest =>
      have hShunt : VA1 / Rp2 < VA1 / Rp1 :=
        (m163_div_lt_div_iff_of_pos VA1 VA1 hRp2 hRp1).mpr (mul_lt_mul_of_pos_left hRpLt hVA1)
      cases hrest with
      | inl heq =>
        have hRHS : m163_digonCurrent B Rp2 VA2 < m163_digonCurrent B Rp1 VA1 := by
          unfold m163_digonCurrent
          rw [← heq]
          exact m163_add_lt_add_of_lt_of_le hShunt (le_refl _)
        rw [← hKCL1, ← hKCL2, ← heq] at hRHS
        exact False.elim (OrderedField.lt_irrefl _ hRHS)
      | inr hgt =>
        have hShunt2 : VA2 / Rp2 < VA1 / Rp1 := by
          have h1 : VA2 / Rp2 < VA1 / Rp2 := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            exact mul_lt_mul_of_pos_right hgt (inv_pos hRp2)
          exact OrderedField.lt_trans h1 hShunt
        have hRHS : m163_digonCurrent B Rp2 VA2 < m163_digonCurrent B Rp1 VA1 :=
          m163_add_lt_add hShunt2 (hDiode.strict_mono VA2 VA1 hgt)
        have hSubLt : V0 - VA1 < V0 - VA2 := by
          apply lt_of_sub_pos
          have hdiff : (V0 - VA2) - (V0 - VA1) = VA1 - VA2 := by
            rw [sub_eq_add_neg (V0 - VA2) (V0 - VA1), sub_eq_add_neg V0 VA1, neg_add, neg_neg,
                sub_eq_add_neg V0 VA2, add_add_add_comm V0 (-VA2) (-V0) VA1,
                add_neg_cancel V0, zero_add, add_comm (-VA2) VA1, ← sub_eq_add_neg]
          rw [hdiff]
          exact sub_pos_of_lt hgt
        have hLHS : (V0 - VA1) / Rs < (V0 - VA2) / Rs := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_lt_mul_of_pos_right hSubLt (inv_pos hRs)
        rw [hKCL1, hKCL2] at hLHS
        exact False.elim (OrderedField.lt_irrefl _ (OrderedField.lt_trans hLHS hRHS))

  have hSubDrop : V0 - VA2 < V0 - VA1 := by
    apply lt_of_sub_pos
    have hdiff : (V0 - VA1) - (V0 - VA2) = VA2 - VA1 := by
      rw [sub_eq_add_neg (V0 - VA1) (V0 - VA2), sub_eq_add_neg V0 VA2, neg_add, neg_neg,
          sub_eq_add_neg V0 VA1, add_add_add_comm V0 (-VA1) (-V0) VA2,
          add_neg_cancel V0, zero_add, add_comm (-VA1) VA2, ← sub_eq_add_neg]
    rw [hdiff]
    exact sub_pos_of_lt hVAlt

  have hILt : m163_sp3Current Rs V0 VA2 < m163_sp3Current Rs V0 VA1 := by
    unfold m163_sp3Current
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_lt_mul_of_pos_right hSubDrop (inv_pos hRs)

  have hI2Pos : (0 : F) < m163_sp3Current Rs V0 VA2 :=
    div_pos (sub_pos_of_lt hVA2lt) hRs

  have hSecLt : m163_secantRes V0 (m163_sp3Current Rs V0 VA1) <
      m163_secantRes V0 (m163_sp3Current Rs V0 VA2) := by
    unfold m163_secantRes
    have hinv := m163_inv_lt_inv_of_pos hI2Pos hILt
    have hm := mul_lt_mul_of_pos_left hinv hV0
    rw [div_eq_mul_inv (1 : F) _, div_eq_mul_inv (1 : F) _, one_mul, one_mul,
        ← div_eq_mul_inv V0 _, ← div_eq_mul_inv V0 _] at hm
    exact hm

  exact ⟨hVAlt, hILt, hSecLt⟩

-- ============================================================================
-- THEOREM 5: EXACT INCREMENTAL RAYLEIGH REVERSAL CRITERION ON PARALLEL DIGONS
-- ============================================================================
/-- **Theorem 5 (`m163_parallel_digon_incremental_rayleigh_reversal_iff`)**:
    Exact algebraic difference of small-signal incremental conductance between two
    operating states `(Rp1, V1)` and `(Rp2, V2)` (`0 < Rp1, 0 < Rp2`):
    `G_diff(Rp2, V2) - G_diff(Rp1, V1) = 3 * beta * (V2^2 - V1^2) - (Rp2 - Rp1) / (Rp1 * Rp2)`.
    Consequently, increasing `Rp1 < Rp2` strictly DECREASES AC incremental
    driving-point resistance (`r_diff(Rp2, V2) < r_diff(Rp1, V1)`) if and only if
    diode curvature gain `3 * beta * (V2^2 - V1^2)` exceeds lost shunt conductance
    `(Rp2 - Rp1) / (Rp1 * Rp2)` (zero `propext`!). -/
theorem m163_parallel_digon_incremental_rayleigh_reversal_iff
    {F : Type u} [OrderedField F] (B : m163_CubicPassiveBranch F)
    {Rp1 Rp2 V1 V2 : F}
    (hg0 : (0 : F) < B.g0) (hbeta : (0 : F) ≤ B.beta)
    (hRp1 : (0 : F) < Rp1) (hRp2 : (0 : F) < Rp2) :
    m163_digonDiffCond B Rp2 V2 - m163_digonDiffCond B Rp1 V1 =
      3 * (B.beta * (sq V2 - sq V1)) - ((Rp2 - Rp1) / (Rp1 * Rp2)) ∧
    (m163_digonDiffRes B Rp2 V2 < m163_digonDiffRes B Rp1 V1 ↔
      (Rp2 - Rp1) / (Rp1 * Rp2) < 3 * (B.beta * (sq V2 - sq V1))) := by
  have hDiffId : m163_digonDiffCond B Rp2 V2 - m163_digonDiffCond B Rp1 V1 =
      3 * (B.beta * (sq V2 - sq V1)) - ((Rp2 - Rp1) / (Rp1 * Rp2)) := by
    unfold m163_digonDiffCond m163_cubicDiffCond
    have h1 : ((1 : F) / Rp2) - ((1 : F) / Rp1) = -((Rp2 - Rp1) / (Rp1 * Rp2)) := by
      rw [m163_div_sub_div (1 : F) (1 : F) (ne_of_gt hRp2) (ne_of_gt hRp1), one_mul, one_mul,
          mul_comm Rp2 Rp1]
      apply Eq.symm
      rw [div_eq_mul_inv, ← neg_mul, neg_sub Rp2 Rp1, ← div_eq_mul_inv]
    have h2 : (B.g0 + 3 * (B.beta * sq V2)) - (B.g0 + 3 * (B.beta * sq V1)) =
        3 * (B.beta * (sq V2 - sq V1)) := by
      rw [← sub_add_sub_comm B.g0 (B.g0) (3 * (B.beta * sq V2)) (3 * (B.beta * sq V1)),
          sub_self, zero_add,
          ← mul_sub 3 (B.beta * sq V2) (B.beta * sq V1), ← mul_sub B.beta (sq V2) (sq V1)]
    rw [← sub_add_sub_comm ((1 : F) / Rp2) ((1 : F) / Rp1)
          (B.g0 + 3 * (B.beta * sq V2)) (B.g0 + 3 * (B.beta * sq V1)),
        h1, h2, add_comm, ← sub_eq_add_neg]

  have hBase := (m163_cubic_branch_strict_passivity_and_secant_monotonicity B hg0 hbeta).2.2.2.2
  have hG1Pos : (0 : F) < m163_digonDiffCond B Rp1 V1 :=
    add_pos (div_pos m163_one_pos hRp1) (hBase V1).2
  have hG2Pos : (0 : F) < m163_digonDiffCond B Rp2 V2 :=
    add_pos (div_pos m163_one_pos hRp2) (hBase V2).2

  have hIff : m163_digonDiffRes B Rp2 V2 < m163_digonDiffRes B Rp1 V1 ↔
      (Rp2 - Rp1) / (Rp1 * Rp2) < 3 * (B.beta * (sq V2 - sq V1)) := by
    unfold m163_digonDiffRes
    constructor
    · intro hResLt
      have hMul := (m163_div_lt_div_iff_of_pos (1 : F) (1 : F) hG2Pos hG1Pos).mp hResLt
      rw [one_mul, one_mul] at hMul
      have hpos : (0 : F) < m163_digonDiffCond B Rp2 V2 - m163_digonDiffCond B Rp1 V1 :=
        sub_pos_of_lt hMul
      rw [hDiffId] at hpos
      exact lt_of_sub_pos hpos
    · intro hCurv
      have hGlt : m163_digonDiffCond B Rp1 V1 < m163_digonDiffCond B Rp2 V2 := by
        apply lt_of_sub_pos
        rw [hDiffId]
        exact sub_pos_of_lt hCurv
      exact m163_inv_lt_inv_of_pos hG1Pos hGlt

  exact ⟨hDiffId, hIff⟩

-- ============================================================================
-- THEOREM 6: CONDUCTANCE-ELASTICITY THRESHOLD (E_g > 1 <-> g0 < 3 * beta * V^2)
-- ============================================================================
/-- **Theorem 6 (`m163_conductance_elasticity_gt_one_iff_superquadratic_threshold`)**:
    For any cubic passive branch `i(V) = g0 * V + beta * V^3` (`g0 > 0, beta >= 0`):
    1. Exact excess identity: `V * i''(V) - i'(V) = 3 * beta * V^2 - g0`.
    2. Conductance elasticity exceeds unity (`1 < E_g(V)`) if and only if
       `g0 < 3 * beta * V^2`.
    3. Whenever `1 < E_g(V)`, every positive shunt conductance
       `0 < Gp < 3 * beta * V^2 - g0` yields a strictly negative fixed-current
       differential conductance sensitivity numerator
       `Gp + i'(V) - V * i''(V) < 0` (local Incremental Rayleigh Reversal). -/
theorem m163_conductance_elasticity_gt_one_iff_superquadratic_threshold
    {F : Type u} [OrderedField F] (B : m163_CubicPassiveBranch F)
    (hg0 : (0 : F) < B.g0) (hbeta : (0 : F) ≤ B.beta) (V : F) :
    (V * m163_cubicSecondDeriv B V - m163_cubicDiffCond B V =
      3 * (B.beta * sq V) - B.g0) ∧
    ((1 : F) < m163_cubicElasticity B V ↔ B.g0 < 3 * (B.beta * sq V)) ∧
    (∀ Gp : F, (0 : F) < Gp → Gp < 3 * (B.beta * sq V) - B.g0 →
      Gp + m163_cubicDiffCond B V - V * m163_cubicSecondDeriv B V < 0) := by
  have h6 : (m163_natF 6 : F) = 3 + 3 := by
    have hadd := m163_natF_add (F := F) 3 3
    rw [m163_natF_3] at hadd
    exact hadd
  have hVi2 : V * m163_cubicSecondDeriv B V =
      3 * (B.beta * sq V) + 3 * (B.beta * sq V) := by
    unfold m163_cubicSecondDeriv sq
    calc V * (m163_natF 6 * (B.beta * V))
      _ = m163_natF 6 * (V * (B.beta * V)) := by
          rw [← mul_assoc V (m163_natF 6) _, mul_comm V (m163_natF 6), mul_assoc (m163_natF 6) V _]
      _ = m163_natF 6 * (B.beta * (V * V)) := by
          rw [← mul_assoc V B.beta V, mul_comm V B.beta, mul_assoc B.beta V V]
      _ = (3 + 3) * (B.beta * (V * V)) := by rw [h6]
      _ = 3 * (B.beta * (V * V)) + 3 * (B.beta * (V * V)) := add_mul 3 3 _

  have hExcess : V * m163_cubicSecondDeriv B V - m163_cubicDiffCond B V =
      3 * (B.beta * sq V) - B.g0 := by
    unfold m163_cubicDiffCond
    rw [hVi2, add_comm B.g0 (3 * (B.beta * sq V)),
        ← sub_add_sub_comm (3 * (B.beta * sq V)) (3 * (B.beta * sq V)) (3 * (B.beta * sq V)) B.g0,
        sub_self, zero_add]

  have hGpos : (0 : F) < m163_cubicDiffCond B V :=
    (m163_cubic_branch_strict_passivity_and_secant_monotonicity B hg0 hbeta).2.2.2.2 V |>.2

  have hElastIff : (1 : F) < m163_cubicElasticity B V ↔ B.g0 < 3 * (B.beta * sq V) := by
    unfold m163_cubicElasticity
    have h1div : (1 : F) = m163_cubicDiffCond B V / m163_cubicDiffCond B V :=
      (m163_div_self (ne_of_gt hGpos)).symm
    constructor
    · intro hlt
      rw [h1div] at hlt
      have hm := (m163_div_lt_div_iff_of_pos _ _ hGpos hGpos).mp hlt
      have hlt2 : m163_cubicDiffCond B V < V * m163_cubicSecondDeriv B V :=
        m163_lt_of_mul_pos_right hGpos hm
      have hpos := sub_pos_of_lt hlt2
      rw [hExcess] at hpos
      exact lt_of_sub_pos hpos
    · intro hth
      have hpos : (0 : F) < V * m163_cubicSecondDeriv B V - m163_cubicDiffCond B V := by
        rw [hExcess]
        exact sub_pos_of_lt hth
      have hlt2 : m163_cubicDiffCond B V < V * m163_cubicSecondDeriv B V := lt_of_sub_pos hpos
      rw [h1div]
      apply (m163_div_lt_div_iff_of_pos _ _ hGpos hGpos).mpr
      exact mul_lt_mul_of_pos_right hlt2 hGpos

  have hNegNum : ∀ Gp : F, (0 : F) < Gp → Gp < 3 * (B.beta * sq V) - B.g0 →
      Gp + m163_cubicDiffCond B V - V * m163_cubicSecondDeriv B V < 0 := by
    intro Gp _ hGpLt
    have hneg_diff : (0 : F) <
        0 - (Gp + m163_cubicDiffCond B V - V * m163_cubicSecondDeriv B V) := by
      have hid : (0 : F) - (Gp + m163_cubicDiffCond B V - V * m163_cubicSecondDeriv B V) =
          (3 * (B.beta * sq V) - B.g0) - Gp := by
        rw [sub_eq_add_neg 0 _, zero_add, neg_sub, sub_eq_add_neg (V * _) (Gp + _),
            neg_add, add_comm (-Gp) (-m163_cubicDiffCond B V), ← add_assoc,
            ← sub_eq_add_neg (V * _) _, hExcess, ← sub_eq_add_neg]
      rw [hid]
      exact sub_pos_of_lt hGpLt
    exact lt_of_sub_pos hneg_diff

  exact ⟨hExcess, hElastIff, hNegNum⟩

-- ============================================================================
-- THEOREM 7: OHMIC LINEAR (beta = 0) DC = AC RAYLEIGH INVARIANCE CONTROL
-- ============================================================================
/-- **Theorem 7 (`m163_ohmic_linear_digon_and_sp3_incremental_rayleigh_invariance`)**:
    In the pure Ohmic limit `B.beta = 0` (`B.g0 > 0`):
    1. DC secant resistance equals AC incremental resistance identically (`R_sec = r_diff`).
    2. Increasing shunt resistance `0 < Rp1 < Rp2` strictly INCREASES AC incremental
       driving-point resistance on both the 2-branch parallel digon and the 3-branch
       Series-Parallel divider (`r_diff(Rp1) < r_diff(Rp2)`), recovering classical
       linear Rayleigh monotonicity. -/
theorem m163_ohmic_linear_digon_and_sp3_incremental_rayleigh_invariance
    {F : Type u} [OrderedField F] (B : m163_CubicPassiveBranch F)
    (hg0 : (0 : F) < B.g0) (hbeta0 : B.beta = 0) :
    (∀ Rp V : F, (0 : F) < Rp → V ≠ 0 →
      m163_secantRes V (m163_digonCurrent B Rp V) = m163_digonDiffRes B Rp V) ∧
    (∀ Rp1 Rp2 V1 V2 : F, (0 : F) < Rp1 → Rp1 < Rp2 →
      m163_digonDiffRes B Rp1 V1 < m163_digonDiffRes B Rp2 V2) ∧
    (∀ Rs Rp1 Rp2 VA1 VA2 : F, (0 : F) < Rp1 → Rp1 < Rp2 →
      m163_sp3DiffRes Rs Rp1 B VA1 < m163_sp3DiffRes Rs Rp2 B VA2) := by
  have hDiffConst : ∀ v : F, m163_cubicDiffCond B v = B.g0 := by
    intro v
    unfold m163_cubicDiffCond
    rw [hbeta0, zero_mul, mul_zero, add_zero]

  have hEqSec : ∀ Rp V : F, (0 : F) < Rp → V ≠ 0 →
      m163_secantRes V (m163_digonCurrent B Rp V) = m163_digonDiffRes B Rp V := by
    intro Rp V hRp hV
    unfold m163_secantRes m163_digonCurrent m163_digonDiffRes m163_digonDiffCond m163_cubicCurrent
    rw [hDiffConst V, hbeta0, zero_mul, add_zero]
    have hCurrFactor : (V / Rp) + B.g0 * V = V * (((1 : F) / Rp) + B.g0) := by
      rw [mul_add, div_eq_mul_inv V Rp, div_eq_mul_inv (1 : F) Rp, one_mul, mul_comm B.g0 V]
    rw [hCurrFactor]
    have hGpos : (0 : F) < ((1 : F) / Rp) + B.g0 :=
      add_pos (div_pos m163_one_pos hRp) hg0
    apply m163_div_eq_of_mul_eq (mul_ne_zero hV (ne_of_gt hGpos))
    calc (V * (((1 : F) / Rp) + B.g0)) * ((1 : F) / (((1 : F) / Rp) + B.g0))
      _ = V * ((((1 : F) / Rp) + B.g0) * ((1 : F) / (((1 : F) / Rp) + B.g0))) := mul_assoc V _ _
      _ = V * 1 := by rw [mul_div_cancel_left (1 : F) (ne_of_gt hGpos)]
      _ = V := mul_one V

  have hDigonMono : ∀ Rp1 Rp2 V1 V2 : F, (0 : F) < Rp1 → Rp1 < Rp2 →
      m163_digonDiffRes B Rp1 V1 < m163_digonDiffRes B Rp2 V2 := by
    intro Rp1 Rp2 V1 V2 hRp1 hRpLt
    have hRp2 : (0 : F) < Rp2 := OrderedField.lt_trans hRp1 hRpLt
    unfold m163_digonDiffRes m163_digonDiffCond
    rw [hDiffConst V1, hDiffConst V2]
    have hG2Pos : (0 : F) < ((1 : F) / Rp2) + B.g0 :=
      add_pos (div_pos m163_one_pos hRp2) hg0
    have hGlt : ((1 : F) / Rp2) + B.g0 < ((1 : F) / Rp1) + B.g0 :=
      m163_add_lt_add_of_lt_of_le (m163_inv_lt_inv_of_pos hRp1 hRpLt) (le_refl B.g0)
    exact m163_inv_lt_inv_of_pos hG2Pos hGlt

  have hSp3Mono : ∀ Rs Rp1 Rp2 VA1 VA2 : F, (0 : F) < Rp1 → Rp1 < Rp2 →
      m163_sp3DiffRes Rs Rp1 B VA1 < m163_sp3DiffRes Rs Rp2 B VA2 := by
    intro Rs Rp1 Rp2 VA1 VA2 hRp1 hRpLt
    unfold m163_sp3DiffRes
    exact OrderedField.add_lt_add_left (hDigonMono Rp1 Rp2 VA1 VA2 hRp1 hRpLt) Rs

  exact ⟨hEqSec, hDigonMono, hSp3Mono⟩

-- ============================================================================
-- THEOREM 8: FIXED-CURRENT 2-BRANCH PARALLEL DIGON SPLITTING RATIONAL WITNESS
-- ============================================================================
/-- **Theorem 8 (`m163_parallel_digon_fixed_current_splitting_rational_witness`)**:
    Over ANY `OrderedField F`, the strictly passive monotone 2-branch parallel digon
    `B = ⟨1, 8⟩` (`i_D(v) = v + 8 * v^3`) driven at fixed DC current `I0 = 10`
    exhibits opposite-sign Secant-Incremental Rayleigh Splitting when shunt
    resistance increases from `Rp1 = 1/17` (`V1 = 1/2`) to `Rp2 = 1` (`V2 = 1`):
    - Exact KCL holds at both states (`I_digon = 10`);
    - DC secant resistance DOUBLES: `R_sec1 = 1/20 < 1/10 = R_sec2`;
    - AC incremental resistance STRICTLY DROPS: `r_diff2 = 1/26 < 1/24 = r_diff1`;
    - Conductance elasticity exceeds unity: `1 < E_g(1/2)`. -/
theorem m163_parallel_digon_fixed_current_splitting_rational_witness
    {F : Type u} [OrderedField F] :
    let B : m163_CubicPassiveBranch F := { g0 := 1, beta := m163_natF 8 }
    let I0 : F := m163_natF 10
    let Rp1 : F := (1 : F) / m163_natF 17
    let Rp2 : F := 1
    let V1 : F := (1 : F) / 2
    let V2 : F := 1
    m163_digonCurrent B Rp1 V1 = I0 ∧
    m163_digonCurrent B Rp2 V2 = I0 ∧
    Rp1 < Rp2 ∧
    m163_secantRes V1 I0 = (1 : F) / m163_natF 20 ∧
    m163_secantRes V2 I0 = (1 : F) / m163_natF 10 ∧
    m163_secantRes V1 I0 < m163_secantRes V2 I0 ∧
    m163_digonDiffRes B Rp1 V1 = (1 : F) / m163_natF 24 ∧
    m163_digonDiffRes B Rp2 V2 = (1 : F) / m163_natF 26 ∧
    m163_digonDiffRes B Rp2 V2 < m163_digonDiffRes B Rp1 V1 ∧
    (1 : F) < m163_cubicElasticity B V1 := by
  let B : m163_CubicPassiveBranch F := { g0 := 1, beta := m163_natF 8 }
  let I0 : F := m163_natF 10
  let Rp1 : F := (1 : F) / m163_natF 17
  let Rp2 : F := 1
  let V1 : F := (1 : F) / 2
  let V2 : F := 1

  have h17Pos : (0 : F) < m163_natF 17 := m163_natF_succ_pos 16
  have h17Ne  : m163_natF 17 ≠ (0 : F) := ne_of_gt h17Pos
  have h10Pos : (0 : F) < m163_natF 10 := m163_natF_succ_pos 9
  have h10Ne  : m163_natF 10 ≠ (0 : F) := ne_of_gt h10Pos
  have h24Pos : (0 : F) < m163_natF 24 := m163_natF_succ_pos 23

  have hSqHalf : sq ((1 : F) / 2) = (1 : F) / 4 := by
    unfold sq
    rw [m163_div_mul_div (1 : F) (1 : F) two_ne_zero two_ne_zero, one_mul]
    have h22 : (2 : F) * 2 = 4 := by
      rw [← m163_natF_2, ← m163_natF_mul 2 2, m163_natF_4]
    rw [h22]

  have h8div4 : m163_natF 8 * ((1 : F) / 4) = 2 := by
    rw [← m163_natF_4, div_eq_mul_inv (1 : F) (m163_natF 4), one_mul, ← div_eq_mul_inv]
    apply m163_div_eq_of_mul_eq (ne_of_gt (m163_natF_succ_pos 3))
    rw [← m163_natF_2, ← m163_natF_mul 4 2]

  have hCubicHalf : m163_cubicCurrent B ((1 : F) / 2) = (3 : F) / 2 := by
    unfold m163_cubicCurrent
    rw [one_mul, hSqHalf]
    have hterm : m163_natF 8 * (((1 : F) / 2) * ((1 : F) / 4)) = 1 := by
      calc m163_natF 8 * (((1 : F) / 2) * ((1 : F) / 4))
        _ = (m163_natF 8 * ((1 : F) / 4)) * ((1 : F) / 2) := by
            rw [mul_comm ((1 : F) / 2) ((1 : F) / 4), mul_assoc]
        _ = (2 : F) * ((1 : F) / 2) := by rw [h8div4]
        _ = 1 := mul_div_cancel_left (1 : F) two_ne_zero
    rw [hterm]
    calc ((1 : F) / 2) + (1 : F)
      _ = ((1 : F) / 2) + ((2 : F) / 2) := by rw [m163_div_self two_ne_zero]
      _ = ((1 : F) + 2) / 2 := by
          rw [div_eq_mul_inv (1 : F) 2, div_eq_mul_inv (2 : F) 2, ← add_mul, ← div_eq_mul_inv]
      _ = (3 : F) / 2 := by
          have h12 : (1 : F) + 2 = 3 := by
            rw [← m163_natF_1, ← m163_natF_2, ← m163_natF_add 1 2, m163_natF_3]
          rw [h12]

  have hKCL1 : m163_digonCurrent B Rp1 V1 = I0 := by
    unfold m163_digonCurrent
    show (((1 : F) / 2) / ((1 : F) / m163_natF 17)) + m163_cubicCurrent B ((1 : F) / 2) =
      m163_natF 10
    rw [m163_div_div_eq_mul_div ((1 : F) / 2) m163_one_ne_zero h17Ne, m163_div_one, hCubicHalf]
    have h17half : ((1 : F) / 2) * m163_natF 17 = m163_natF 17 / 2 := by
      rw [div_eq_mul_inv (1 : F) 2, one_mul, mul_comm (inv 2) (m163_natF 17), ← div_eq_mul_inv]
    rw [h17half]
    calc (m163_natF 17 / 2) + ((3 : F) / 2)
      _ = (m163_natF 17 + 3) / 2 := by
          rw [div_eq_mul_inv (m163_natF 17) 2, div_eq_mul_inv (3 : F) 2, ← add_mul,
              ← div_eq_mul_inv]
      _ = m163_natF 20 / 2 := by rw [← m163_natF_3, ← m163_natF_add 17 3]
      _ = m163_natF 10 := by
          apply m163_div_eq_of_mul_eq two_ne_zero
          rw [← m163_natF_2, ← m163_natF_mul 2 10]

  have hKCL2 : m163_digonCurrent B Rp2 V2 = I0 := by
    unfold m163_digonCurrent m163_cubicCurrent sq
    show ((1 : F) / 1) + ((1 : F) * 1 + m163_natF 8 * ((1 : F) * (1 * 1))) = m163_natF 10
    rw [m163_div_one, mul_one, mul_one, mul_one, ← m163_natF_1,
        add_comm (m163_natF 1) (m163_natF 8), ← m163_natF_add 8 1,
        add_comm (m163_natF 1) (m163_natF 9), ← m163_natF_add 9 1]

  have hRpLt : Rp1 < Rp2 := by
    show (1 : F) / m163_natF 17 < 1
    calc (1 : F) / m163_natF 17
      _ < (1 : F) / 1 := by
          apply m163_inv_lt_inv_of_pos m163_one_pos
          rw [← m163_natF_1]
          exact m163_natF_lt (a := 1) (d := 15)
      _ = 1 := m163_div_one (1 : F)

  have hSec1 : m163_secantRes V1 I0 = (1 : F) / m163_natF 20 := by
    unfold m163_secantRes
    show ((1 : F) / 2) / m163_natF 10 = (1 : F) / m163_natF 20
    rw [m163_div_div_eq_div_mul (1 : F) two_ne_zero h10Ne, ← m163_natF_2, ← m163_natF_mul 2 10]

  have hSec2 : m163_secantRes V2 I0 = (1 : F) / m163_natF 10 := rfl

  have hSecLt : m163_secantRes V1 I0 < m163_secantRes V2 I0 := by
    rw [hSec1, hSec2]
    exact m163_inv_lt_inv_of_pos h10Pos (m163_natF_lt (a := 10) (d := 9))

  have hDiff1 : m163_digonDiffRes B Rp1 V1 = (1 : F) / m163_natF 24 := by
    unfold m163_digonDiffRes m163_digonDiffCond m163_cubicDiffCond
    show (1 : F) / (((1 : F) / ((1 : F) / m163_natF 17)) +
      ((1 : F) + 3 * (m163_natF 8 * sq ((1 : F) / 2)))) = (1 : F) / m163_natF 24
    rw [m163_one_div_div m163_one_ne_zero h17Ne, m163_div_one, hSqHalf, h8div4]
    have hbot : m163_natF 17 + ((1 : F) + 3 * 2) = m163_natF 24 := by
      rw [← m163_natF_1, ← m163_natF_2, ← m163_natF_3, ← m163_natF_mul 3 2,
          ← m163_natF_add 1 6, ← m163_natF_add 17 7]
    rw [hbot]

  have hDiff2 : m163_digonDiffRes B Rp2 V2 = (1 : F) / m163_natF 26 := by
    unfold m163_digonDiffRes m163_digonDiffCond m163_cubicDiffCond sq
    show (1 : F) / (((1 : F) / 1) + ((1 : F) + 3 * (m163_natF 8 * ((1 : F) * 1)))) =
      (1 : F) / m163_natF 26
    rw [m163_div_one, mul_one, mul_one]
    have hbot : (1 : F) + ((1 : F) + 3 * m163_natF 8) = m163_natF 26 := by
      rw [← m163_natF_1, ← m163_natF_3, ← m163_natF_mul 3 8,
          ← m163_natF_add 1 24, ← m163_natF_add 1 25]
    rw [hbot]

  have hDiffLt : m163_digonDiffRes B Rp2 V2 < m163_digonDiffRes B Rp1 V1 := by
    rw [hDiff1, hDiff2]
    exact m163_inv_lt_inv_of_pos h24Pos (m163_natF_lt (a := 24) (d := 1))

  have hElast : (1 : F) < m163_cubicElasticity B V1 := by
    apply (m163_conductance_elasticity_gt_one_iff_superquadratic_threshold B
      m163_one_pos (le_of_lt (m163_natF_succ_pos 7)) V1).2.1.mpr
    show (1 : F) < 3 * (m163_natF 8 * sq ((1 : F) / 2))
    rw [hSqHalf, h8div4, ← m163_natF_1, ← m163_natF_2, ← m163_natF_3, ← m163_natF_mul 3 2]
    exact m163_natF_lt (a := 1) (d := 4)

  exact ⟨hKCL1, hKCL2, hRpLt, hSec1, hSec2, hSecLt, hDiff1, hDiff2, hDiffLt, hElast⟩

-- ============================================================================
-- THEOREM 9: FIXED-VOLTAGE 3-BRANCH SERIES-PARALLEL SPLITTING RATIONAL WITNESS
-- ============================================================================
/-- **Theorem 9 (`m163_sp3_fixed_voltage_splitting_rational_witness`)**:
    Over ANY `OrderedField F`, the 3-branch Series-Parallel divider (`Rs = 1` in
    series with `Rp || B`, `B = ⟨1, 8⟩`) driven at FIXED terminal voltage
    `V0 = 21/2` shatters the Series-Parallel topological shield for small-signal
    AC impedance when `Rp` increases from `Rp1 = 1/17` (`VA1 = 1/2`) to
    `Rp2 = 2` (`VA2 = 1`):
    - Exact nodal KCL holds at both states;
    - DC secant resistance strictly INCREASES: `R_sec1 = 21/20 < 21/19 = R_sec2`;
    - AC incremental driving-point resistance strictly DECREASES:
      `r_diff2 = 53/51 < 25/24 = r_diff1`! -/
theorem m163_sp3_fixed_voltage_splitting_rational_witness
    {F : Type u} [OrderedField F] :
    let B : m163_CubicPassiveBranch F := { g0 := 1, beta := m163_natF 8 }
    let Rs : F := 1
    let V0 : F := m163_natF 21 / 2
    let Rp1 : F := (1 : F) / m163_natF 17
    let Rp2 : F := 2
    let VA1 : F := (1 : F) / 2
    let VA2 : F := 1
    m163_sp3KCL Rs Rp1 B V0 VA1 ∧
    m163_sp3KCL Rs Rp2 B V0 VA2 ∧
    Rp1 < Rp2 ∧
    m163_secantRes V0 (m163_sp3Current Rs V0 VA1) = m163_natF 21 / m163_natF 20 ∧
    m163_secantRes V0 (m163_sp3Current Rs V0 VA2) = m163_natF 21 / m163_natF 19 ∧
    m163_secantRes V0 (m163_sp3Current Rs V0 VA1) <
      m163_secantRes V0 (m163_sp3Current Rs V0 VA2) ∧
    m163_sp3DiffRes Rs Rp1 B VA1 = m163_natF 25 / m163_natF 24 ∧
    m163_sp3DiffRes Rs Rp2 B VA2 = m163_natF 53 / m163_natF 51 ∧
    m163_sp3DiffRes Rs Rp2 B VA2 < m163_sp3DiffRes Rs Rp1 B VA1 := by
  let B : m163_CubicPassiveBranch F := { g0 := 1, beta := m163_natF 8 }
  let Rs : F := 1
  let V0 : F := m163_natF 21 / 2
  let Rp1 : F := (1 : F) / m163_natF 17
  let Rp2 : F := 2
  let VA1 : F := (1 : F) / 2
  let VA2 : F := 1

  have hDig := m163_parallel_digon_fixed_current_splitting_rational_witness (F := F)
  have h19Pos : (0 : F) < m163_natF 19 := m163_natF_succ_pos 18
  have h20Pos : (0 : F) < m163_natF 20 := m163_natF_succ_pos 19
  have h24Pos : (0 : F) < m163_natF 24 := m163_natF_succ_pos 23
  have h51Pos : (0 : F) < m163_natF 51 := m163_natF_succ_pos 50

  have hI1 : m163_sp3Current Rs V0 VA1 = m163_natF 10 := by
    unfold m163_sp3Current
    show ((m163_natF 21 / 2) - ((1 : F) / 2)) / 1 = m163_natF 10
    rw [m163_div_one, div_eq_mul_inv (m163_natF 21) 2, div_eq_mul_inv (1 : F) 2, ← sub_mul,
        ← div_eq_mul_inv]
    have h21sub1 : m163_natF 21 - (1 : F) = m163_natF 20 := by
      have h21 : (m163_natF 21 : F) = m163_natF 20 + 1 := rfl
      rw [h21, add_sub_cancel]
    rw [h21sub1]
    apply m163_div_eq_of_mul_eq two_ne_zero
    rw [← m163_natF_2, ← m163_natF_mul 2 10]

  have hKCL1 : m163_sp3KCL Rs Rp1 B V0 VA1 := by
    unfold m163_sp3KCL
    change m163_sp3Current Rs V0 VA1 = m163_digonCurrent B Rp1 VA1
    rw [hI1, hDig.1]

  have hI2 : m163_sp3Current Rs V0 VA2 = m163_natF 19 / 2 := by
    unfold m163_sp3Current
    show ((m163_natF 21 / 2) - (1 : F)) / 1 = m163_natF 19 / 2
    rw [m163_div_one, ← m163_div_self two_ne_zero,
        div_eq_mul_inv (m163_natF 21) 2, div_eq_mul_inv (2 : F) 2, ← sub_mul, ← div_eq_mul_inv]
    have h21sub2 : m163_natF 21 - (2 : F) = m163_natF 19 := by
      rw [← m163_natF_2]
      have h21 : (m163_natF 21 : F) = m163_natF 19 + m163_natF 2 := m163_natF_add 19 2
      rw [h21, add_sub_cancel]
    rw [h21sub2]

  have hKCL2 : m163_sp3KCL Rs Rp2 B V0 VA2 := by
    unfold m163_sp3KCL
    change m163_sp3Current Rs V0 VA2 = m163_digonCurrent B Rp2 VA2
    rw [hI2]
    apply Eq.symm
    unfold m163_digonCurrent m163_cubicCurrent sq
    show ((1 : F) / 2) + ((1 : F) * 1 + m163_natF 8 * ((1 : F) * (1 * 1))) = m163_natF 19 / 2
    rw [mul_one, mul_one, mul_one]
    have h18 : (1 : F) + m163_natF 8 = m163_natF 18 / (2 : F) := by
      rw [← m163_natF_1, add_comm (m163_natF 1) (m163_natF 8), ← m163_natF_add 8 1]
      apply Eq.symm
      apply m163_div_eq_of_mul_eq two_ne_zero
      rw [← m163_natF_2, ← m163_natF_mul 2 9]
    rw [h18, div_eq_mul_inv (1 : F) 2, div_eq_mul_inv (m163_natF 18) 2, ← add_mul,
        ← div_eq_mul_inv, ← m163_natF_1, add_comm (m163_natF 1) (m163_natF 18),
        ← m163_natF_add 18 1]

  have hRpLt : Rp1 < Rp2 := by
    have h1lt2 : (1 : F) < 2 := by
      rw [← m163_natF_1, ← m163_natF_2]
      exact m163_natF_lt (a := 1) (d := 0)
    exact OrderedField.lt_trans hDig.2.2.1 h1lt2

  have hSec1 : m163_secantRes V0 (m163_sp3Current Rs V0 VA1) = m163_natF 21 / m163_natF 20 := by
    unfold m163_secantRes
    rw [hI1]
    show (m163_natF 21 / (2 : F)) / m163_natF 10 = m163_natF 21 / m163_natF 20
    rw [m163_div_div_eq_div_mul (m163_natF 21) two_ne_zero (ne_of_gt (m163_natF_succ_pos 9)),
        ← m163_natF_2, ← m163_natF_mul 2 10]

  have hSec2 : m163_secantRes V0 (m163_sp3Current Rs V0 VA2) = m163_natF 21 / m163_natF 19 := by
    unfold m163_secantRes
    rw [hI2, m163_div_div_eq_mul_div (m163_natF 21 / 2) (ne_of_gt h19Pos) two_ne_zero,
        div_mul_cancel (m163_natF 21) two_ne_zero]

  have hSecLt : m163_secantRes V0 (m163_sp3Current Rs V0 VA1) <
      m163_secantRes V0 (m163_sp3Current Rs V0 VA2) := by
    rw [hSec1, hSec2]
    apply (m163_div_lt_div_iff_of_pos _ _ h20Pos h19Pos).mpr
    -- `21 * 19 < 21 * 20` immediately by `mul_lt_mul_of_pos_left` (zero large recursion!)
    exact mul_lt_mul_of_pos_left (m163_natF_lt (a := 19) (d := 0)) (m163_natF_succ_pos 20)

  have hDiff1 : m163_sp3DiffRes Rs Rp1 B VA1 = m163_natF 25 / m163_natF 24 := by
    unfold m163_sp3DiffRes
    have hDigDiff1 : m163_digonDiffRes B Rp1 VA1 = (1 : F) / m163_natF 24 := hDig.2.2.2.2.2.2.1
    rw [hDigDiff1]
    calc (1 : F) + ((1 : F) / m163_natF 24)
      _ = (m163_natF 24 / m163_natF 24) + ((1 : F) / m163_natF 24) := by
          rw [m163_div_self (ne_of_gt h24Pos)]
      _ = (m163_natF 24 + 1) / m163_natF 24 := by
          rw [div_eq_mul_inv (m163_natF 24) (m163_natF 24),
              div_eq_mul_inv (1 : F) (m163_natF 24), ← add_mul, ← div_eq_mul_inv]
      _ = m163_natF 25 / m163_natF 24 := rfl

  have hDiff2 : m163_sp3DiffRes Rs Rp2 B VA2 = m163_natF 53 / m163_natF 51 := by
    unfold m163_sp3DiffRes m163_digonDiffRes m163_digonDiffCond m163_cubicDiffCond sq
    show (1 : F) + ((1 : F) / (((1 : F) / 2) + ((1 : F) + 3 * (m163_natF 8 * ((1 : F) * 1))))) =
      m163_natF 53 / m163_natF 51
    rw [mul_one, mul_one]
    have h1_24 : (1 : F) + 3 * m163_natF 8 = m163_natF 50 / 2 := by
      rw [← m163_natF_1, ← m163_natF_3, ← m163_natF_mul 3 8, ← m163_natF_add 1 24]
      apply Eq.symm
      apply m163_div_eq_of_mul_eq two_ne_zero
      rw [← m163_natF_2, ← m163_natF_mul 2 25]
    have hbot : ((1 : F) / 2) + ((1 : F) + 3 * m163_natF 8) = m163_natF 51 / 2 := by
      rw [h1_24, div_eq_mul_inv (1 : F) 2, div_eq_mul_inv (m163_natF 50) 2, ← add_mul,
          ← div_eq_mul_inv, ← m163_natF_1, add_comm (m163_natF 1) (m163_natF 50),
          ← m163_natF_add 50 1]
    rw [hbot, m163_one_div_div (ne_of_gt h51Pos) two_ne_zero]
    rw [← m163_div_self (ne_of_gt h51Pos),
        div_eq_mul_inv (m163_natF 51) (m163_natF 51),
        div_eq_mul_inv (2 : F) (m163_natF 51), ← add_mul, ← div_eq_mul_inv,
        ← m163_natF_2, ← m163_natF_add 51 2]

  have hDiffLt : m163_sp3DiffRes Rs Rp2 B VA2 < m163_sp3DiffRes Rs Rp1 B VA1 := by
    rw [hDiff1, hDiff2]
    apply (m163_div_lt_div_iff_of_pos _ _ h51Pos h24Pos).mpr
    -- `53 * 24 = (50 + 3) * 24 = 1200 + 72` vs `25 * 51 = 25 * (50 + 1) = 1250 + 25` -> fast direct decomposition:
    -- `53 * 24 = (2 * 25 + 3) * 24 = 25 * 48 + 72` vs `25 * 51 = 25 * 48 + 75`!
    have hL : (m163_natF 53 : F) * m163_natF 24 = m163_natF 25 * m163_natF 48 + m163_natF 72 := by
      have h53 : (m163_natF 53 : F) = m163_natF 25 * m163_natF 2 + m163_natF 3 := by
        rw [← m163_natF_mul 25 2, ← m163_natF_add 50 3]
      rw [h53, add_mul, mul_assoc (m163_natF 25) (m163_natF 2) (m163_natF 24),
          ← m163_natF_mul 2 24, ← m163_natF_mul 3 24]
    have hR : (m163_natF 25 : F) * m163_natF 51 = m163_natF 25 * m163_natF 48 + m163_natF 75 := by
      have h51 : (m163_natF 51 : F) = m163_natF 48 + m163_natF 3 := m163_natF_add 48 3
      rw [h51, mul_add, ← m163_natF_mul 25 3]
    rw [hL, hR]
    exact OrderedField.add_lt_add_left (m163_natF_lt (a := 72) (d := 2)) _

  exact ⟨hKCL1, hKCL2, hRpLt, hSec1, hSec2, hSecLt, hDiff1, hDiff2, hDiffLt⟩

-- ============================================================================
-- THEOREM 10: QUADRATIC (s = 2) LOW-DEPTH INCREMENTAL RAYLEIGH SHIELD
-- ============================================================================
/-- **Theorem 10 (`m163_quadratic_s2_low_depth_incremental_rayleigh_shield`)**:
    Exact zero-calculus polynomial shield theorem for forward-quadrant quadratic
    (`s = 2`) passive branches `i_Q(V) = g0 * V + k * V^2` (`g0 >= 0, k >= 0`):
    Whenever two KCL operating points `(Gp1, V1)` and `(Gp2, V2)` with `0 < V1 < V2`,
    `0 < Gp2`, and series ballast `Gs >= 0` satisfy unified fixed-excitation KCL
    `(Gp1 * V1 + i_Q(V1)) + Gs * V1 = (Gp2 * V2 + i_Q(V2)) + Gs * V2`
    (covering BOTH `Gs = 0` fixed-current 2-branch digons AND `Gs > 0` fixed-voltage
    3-branch Series-Parallel dividers!), the exact algebraic identity
    `V1 * (G_bot(Gp1, V1) - G_bot(Gp2, V2)) = (V2 - V1) * ((Gp2 + Gs + g0) + k * (V2 - V1))`
    forces `G_bot(Gp2, V2) < G_bot(Gp1, V1)`: quadratic (`s = 2`) branches NEVER
    violate Incremental Rayleigh Monotonicity on 2-branch digons or 3-branch fixed-`V0` dividers! -/
theorem m163_quadratic_s2_low_depth_incremental_rayleigh_shield
    {F : Type u} [OrderedField F] (Q : m163_QuadraticPassiveBranch F)
    {Gp1 Gp2 Gs V1 V2 : F}
    (hg0 : (0 : F) ≤ Q.g0) (hk : (0 : F) ≤ Q.k) (hGs : (0 : F) ≤ Gs)
    (hGp2 : (0 : F) < Gp2) (hV1 : (0 : F) < V1) (hVlt : V1 < V2)
    (hUnifiedKCL : (Gp1 * V1 + m163_quadCurrent Q V1) + Gs * V1 =
      (Gp2 * V2 + m163_quadCurrent Q V2) + Gs * V2) :
    V1 * (m163_quadBotDiffCond Q Gp1 V1 - m163_quadBotDiffCond Q Gp2 V2) =
      (V2 - V1) * (((Gp2 + Gs) + Q.g0) + Q.k * (V2 - V1)) ∧
    m163_quadBotDiffCond Q Gp2 V2 < m163_quadBotDiffCond Q Gp1 V1 := by
  have hKCLZero : ((Gp1 * V1 + (Q.g0 * V1 + Q.k * sq V1)) + Gs * V1) -
      ((Gp2 * V2 + (Q.g0 * V2 + Q.k * sq V2)) + Gs * V2) = 0 := by
    unfold m163_quadCurrent at hUnifiedKCL
    rw [hUnifiedKCL, sub_self]

  have hPolyId : V1 * (m163_quadBotDiffCond Q Gp1 V1 - m163_quadBotDiffCond Q Gp2 V2) =
      (((Gp1 * V1 + (Q.g0 * V1 + Q.k * sq V1)) + Gs * V1) -
       ((Gp2 * V2 + (Q.g0 * V2 + Q.k * sq V2)) + Gs * V2)) +
      (V2 - V1) * (((Gp2 + Gs) + Q.g0) + Q.k * (V2 - V1)) := by
    unfold m163_quadBotDiffCond m163_quadDiffCond sq
    have h2kv : ∀ x : F, 2 * (Q.k * x) = Q.k * x + Q.k * x := by
      intro x
      have h2 : (2 : F) = 1 + 1 := rfl
      rw [h2, add_mul, one_mul]
    rw [h2kv V1, h2kv V2]
    have hBotSub : (Gp1 + (Q.g0 + (Q.k * V1 + Q.k * V1))) -
        (Gp2 + (Q.g0 + (Q.k * V2 + Q.k * V2))) =
        (Gp1 - Gp2) + ((Q.k * V1 - Q.k * V2) + (Q.k * V1 - Q.k * V2)) := by
      rw [← sub_add_sub_comm Gp1 Gp2 (Q.g0 + (Q.k * V1 + Q.k * V1)) (Q.g0 + (Q.k * V2 + Q.k * V2)),
          ← sub_add_sub_comm Q.g0 Q.g0 (Q.k * V1 + Q.k * V1) (Q.k * V2 + Q.k * V2),
          sub_self, zero_add,
          ← sub_add_sub_comm (Q.k * V1) (Q.k * V2) (Q.k * V1) (Q.k * V2)]
    rw [hBotSub, mul_add V1 (Gp1 - Gp2) _, mul_sub V1 Gp1 Gp2, mul_comm V1 Gp1, mul_comm V1 Gp2]
    have hKTerm : V1 * ((Q.k * V1 - Q.k * V2) + (Q.k * V1 - Q.k * V2)) =
        (Q.k * (V1 * V1) - Q.k * (V2 * V1)) + (Q.k * (V1 * V1) - Q.k * (V2 * V1)) := by
      rw [mul_add V1 (Q.k * V1 - Q.k * V2) (Q.k * V1 - Q.k * V2),
          mul_sub V1 (Q.k * V1) (Q.k * V2)]
      have hm1 : V1 * (Q.k * V1) = Q.k * (V1 * V1) := by
        rw [← mul_assoc V1 Q.k V1, mul_comm V1 Q.k, mul_assoc Q.k V1 V1]
      have hm2 : V1 * (Q.k * V2) = Q.k * (V2 * V1) := by
        rw [← mul_assoc V1 Q.k V2, mul_comm V1 Q.k, mul_assoc Q.k V1 V2, mul_comm V1 V2]
      rw [hm1, hm2]
    rw [hKTerm]

    have hR1 : (((Gp1 * V1 + (Q.g0 * V1 + Q.k * (V1 * V1))) + Gs * V1) -
        ((Gp2 * V2 + (Q.g0 * V2 + Q.k * (V2 * V2))) + Gs * V2)) =
        ((Gp1 * V1 - Gp2 * V2) + ((Gs * V1 - Gs * V2) + (Q.g0 * V1 - Q.g0 * V2))) +
          (Q.k * (V1 * V1) - Q.k * (V2 * V2)) := by
      rw [← sub_add_sub_comm (Gp1 * V1 + (Q.g0 * V1 + Q.k * (V1 * V1)))
            (Gp2 * V2 + (Q.g0 * V2 + Q.k * (V2 * V2))) (Gs * V1) (Gs * V2),
          ← sub_add_sub_comm (Gp1 * V1) (Gp2 * V2)
            (Q.g0 * V1 + Q.k * (V1 * V1)) (Q.g0 * V2 + Q.k * (V2 * V2)),
          ← sub_add_sub_comm (Q.g0 * V1) (Q.g0 * V2)
            (Q.k * (V1 * V1)) (Q.k * (V2 * V2))]
      rw [add_assoc (Gp1 * V1 - Gp2 * V2) ((Q.g0 * V1 - Q.g0 * V2) + _) (Gs * V1 - Gs * V2),
          add_comm ((Q.g0 * V1 - Q.g0 * V2) + (Q.k * (V1 * V1) - Q.k * (V2 * V2))) (Gs * V1 - Gs * V2),
          ← add_assoc (Gs * V1 - Gs * V2) (Q.g0 * V1 - Q.g0 * V2) _,
          ← add_assoc (Gp1 * V1 - Gp2 * V2) _ _]

    have hR2 : (V2 - V1) * (((Gp2 + Gs) + Q.g0) + Q.k * (V2 - V1)) =
        ((Gp2 * V2 - Gp2 * V1) + ((Gs * V2 - Gs * V1) + (Q.g0 * V2 - Q.g0 * V1))) +
          ((Q.k * (V2 * V2) - Q.k * (V2 * V1)) - (Q.k * (V2 * V1) - Q.k * (V1 * V1))) := by
      rw [mul_add (V2 - V1) ((Gp2 + Gs) + Q.g0) (Q.k * (V2 - V1)),
          mul_add (V2 - V1) (Gp2 + Gs) Q.g0,
          mul_add (V2 - V1) Gp2 Gs,
          add_assoc ((V2 - V1) * Gp2) ((V2 - V1) * Gs) ((V2 - V1) * Q.g0)]
      have hc1 : (V2 - V1) * Gp2 = Gp2 * V2 - Gp2 * V1 := by
        rw [mul_comm (V2 - V1) Gp2, mul_sub]
      have hc2 : (V2 - V1) * Gs = Gs * V2 - Gs * V1 := by
        rw [mul_comm (V2 - V1) Gs, mul_sub]
      have hc3 : (V2 - V1) * Q.g0 = Q.g0 * V2 - Q.g0 * V1 := by
        rw [mul_comm (V2 - V1) Q.g0, mul_sub]
      have hc4 : (V2 - V1) * (Q.k * (V2 - V1)) =
          (Q.k * (V2 * V2) - Q.k * (V2 * V1)) - (Q.k * (V2 * V1) - Q.k * (V1 * V1)) := by
        calc (V2 - V1) * (Q.k * (V2 - V1))
          _ = Q.k * ((V2 - V1) * (V2 - V1)) := by
              rw [← mul_assoc (V2 - V1) Q.k (V2 - V1), mul_comm (V2 - V1) Q.k,
                  mul_assoc Q.k (V2 - V1) (V2 - V1)]
          _ = Q.k * ((V2 * V2 - V2 * V1) - (V2 * V1 - V1 * V1)) := by
              rw [sub_mul V2 V1 (V2 - V1), mul_sub V2 V2 V1, mul_sub V1 V2 V1, mul_comm V1 V2]
          _ = (Q.k * (V2 * V2) - Q.k * (V2 * V1)) - (Q.k * (V2 * V1) - Q.k * (V1 * V1)) := by
              rw [mul_sub, mul_sub, mul_sub]
      rw [hc1, hc2, hc3, hc4]

    rw [hR1, hR2, add_add_add_comm]
    have hLinCancel : ((Gp1 * V1 - Gp2 * V2) + ((Gs * V1 - Gs * V2) + (Q.g0 * V1 - Q.g0 * V2))) +
        ((Gp2 * V2 - Gp2 * V1) + ((Gs * V2 - Gs * V1) + (Q.g0 * V2 - Q.g0 * V1))) =
        Gp1 * V1 - Gp2 * V1 := by
      rw [add_add_add_comm (Gp1 * V1 - Gp2 * V2) _ (Gp2 * V2 - Gp2 * V1) _,
          sub_add_sub_cancel (Gp1 * V1) (Gp2 * V2) (Gp2 * V1),
          add_add_add_comm (Gs * V1 - Gs * V2) _ (Gs * V2 - Gs * V1) _,
          sub_add_sub_cancel (Gs * V1) (Gs * V2) (Gs * V1),
          sub_add_sub_cancel (Q.g0 * V1) (Q.g0 * V2) (Q.g0 * V1),
          sub_self, sub_self, add_zero, add_zero]
    have hQuadCancel : (Q.k * (V1 * V1) - Q.k * (V2 * V2)) +
        ((Q.k * (V2 * V2) - Q.k * (V2 * V1)) - (Q.k * (V2 * V1) - Q.k * (V1 * V1))) =
        (Q.k * (V1 * V1) - Q.k * (V2 * V1)) + (Q.k * (V1 * V1) - Q.k * (V2 * V1)) := by
      calc (Q.k * (V1 * V1) - Q.k * (V2 * V2)) +
            ((Q.k * (V2 * V2) - Q.k * (V2 * V1)) - (Q.k * (V2 * V1) - Q.k * (V1 * V1)))
        _ = ((Q.k * (V1 * V1) - Q.k * (V2 * V2)) + (Q.k * (V2 * V2) - Q.k * (V2 * V1))) -
              (Q.k * (V2 * V1) - Q.k * (V1 * V1)) := by
            rw [sub_eq_add_neg (Q.k * (V2 * V2) - Q.k * (V2 * V1)) _,
                ← add_assoc (Q.k * (V1 * V1) - Q.k * (V2 * V2)) _ _,
                ← sub_eq_add_neg]
        _ = (Q.k * (V1 * V1) - Q.k * (V2 * V1)) - (Q.k * (V2 * V1) - Q.k * (V1 * V1)) := by
            rw [sub_add_sub_cancel]
        _ = (Q.k * (V1 * V1) - Q.k * (V2 * V1)) + (Q.k * (V1 * V1) - Q.k * (V2 * V1)) := by
            rw [sub_eq_add_neg (Q.k * (V1 * V1) - Q.k * (V2 * V1)) _, neg_sub]
    rw [hLinCancel, hQuadCancel]

  have hId : V1 * (m163_quadBotDiffCond Q Gp1 V1 - m163_quadBotDiffCond Q Gp2 V2) =
      (V2 - V1) * (((Gp2 + Gs) + Q.g0) + Q.k * (V2 - V1)) := by
    rw [hPolyId, hKCLZero, zero_add]

  have hPosRHS : (0 : F) < (V2 - V1) * (((Gp2 + Gs) + Q.g0) + Q.k * (V2 - V1)) := by
    have hdv : (0 : F) < V2 - V1 := sub_pos_of_lt hVlt
    have hbr : (0 : F) < ((Gp2 + Gs) + Q.g0) + Q.k * (V2 - V1) :=
      add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hGp2 hGs) hg0)
        (mul_nonneg hk (le_of_lt hdv))
    exact OrderedField.mul_pos hdv hbr

  have hBotLt : m163_quadBotDiffCond Q Gp2 V2 < m163_quadBotDiffCond Q Gp1 V1 := by
    apply lt_of_sub_pos
    have hm : V1 * (0 : F) < V1 * (m163_quadBotDiffCond Q Gp1 V1 - m163_quadBotDiffCond Q Gp2 V2) := by
      rw [mul_zero, hId]
      exact hPosRHS
    exact m163_lt_of_mul_pos_left hV1 hm

  exact ⟨hId, hBotLt⟩

-- ============================================================================
-- THEOREM 11: QUADRATIC (s = 2) DEPTH-2 SERIES-PARALLEL INCREMENTAL COLLAPSE
-- ============================================================================
/-- **Theorem 11 (`m163_quadratic_s2_depth2_sp4_incremental_rayleigh_collapse`)**:
    Despite Theorem 10's complete shield on 2-branch and 3-branch fixed-`V0`
    networks, quadratic (`s = 2`) Incremental Rayleigh Monotonicity COLLAPSES on
    the 4-branch depth-2 Series-Parallel network `((Gp || Q1) + Gs1) || Q2` with
    IDENTICAL square-law coefficients `Q1 = ⟨0, 1⟩, Q2 = ⟨1/2, 1⟩, Gs1 = 9` at
    fixed DC current `I0 = 36`:
    Stepping shunt conductance `GpA = 7` (`RpA = 1/7`) down to `GpB = 3/2`
    (`RpB = 2/3 > 1/7`) satisfies exact nodal KCL at `(v1A = 2, VA = 4)` and
    `(v1B = 3, VB = 9/2)` with `I0 = 36`, strictly INCREASES DC secant resistance
    `R_sec : 1/9 -> 1/8`, yet strictly DECREASES AC incremental resistance
    `r_diff : 20/269 -> 22/299` (`22 * 269 = 5918 < 5980 = 20 * 299`)! -/
theorem m163_quadratic_s2_depth2_sp4_incremental_rayleigh_collapse
    {F : Type u} [OrderedField F] :
    let Q1 : m163_QuadraticPassiveBranch F := { g0 := 0, k := 1 }
    let Q2 : m163_QuadraticPassiveBranch F := { g0 := (1 : F) / 2, k := 1 }
    let Gs1 : F := m163_natF 9
    let I0 : F := m163_natF 36
    let GpA : F := m163_natF 7
    let GpB : F := (3 : F) / 2
    let v1A : F := 2
    let VA  : F := 4
    let v1B : F := 3
    let VB  : F := m163_natF 9 / 2
    (GpA * v1A + m163_quadCurrent Q1 v1A = Gs1 * (VA - v1A)) ∧
    (Gs1 * (VA - v1A) + m163_quadCurrent Q2 VA = I0) ∧
    (GpB * v1B + m163_quadCurrent Q1 v1B = Gs1 * (VB - v1B)) ∧
    (Gs1 * (VB - v1B) + m163_quadCurrent Q2 VB = I0) ∧
    ((1 : F) / GpA < (1 : F) / GpB) ∧
    (m163_secantRes VA I0 < m163_secantRes VB I0) ∧
    (m163_sp4QuadDiffRes Q1 Q2 GpA Gs1 v1A VA = m163_natF 20 / m163_natF 269) ∧
    (m163_sp4QuadDiffRes Q1 Q2 GpB Gs1 v1B VB = m163_natF 22 / m163_natF 299) ∧
    (m163_sp4QuadDiffRes Q1 Q2 GpB Gs1 v1B VB < m163_sp4QuadDiffRes Q1 Q2 GpA Gs1 v1A VA) := by
  let Q1 : m163_QuadraticPassiveBranch F := { g0 := 0, k := 1 }
  let Q2 : m163_QuadraticPassiveBranch F := { g0 := (1 : F) / 2, k := 1 }
  let Gs1 : F := m163_natF 9
  let I0 : F := m163_natF 36
  let GpA : F := m163_natF 7
  let GpB : F := (3 : F) / 2
  let v1A : F := 2
  let VA  : F := 4
  let v1B : F := 3
  let VB  : F := m163_natF 9 / 2

  have h20Pos  : (0 : F) < m163_natF 20 := m163_natF_succ_pos 19
  have h22Pos  : (0 : F) < m163_natF 22 := m163_natF_succ_pos 21
  have h269Pos : (0 : F) < m163_natF 269 := m163_natF_succ_pos 268
  have h299Pos : (0 : F) < m163_natF 299 := m163_natF_succ_pos 298
  have h36Pos  : (0 : F) < m163_natF 36 := m163_natF_succ_pos 35

  have h4sub2 : (4 : F) - 2 = 2 := by
    rw [← m163_natF_4, ← m163_natF_2]
    have h4 : (m163_natF 4 : F) = m163_natF 2 + m163_natF 2 := m163_natF_add 2 2
    rw [h4, add_sub_cancel]

  have hKCL1A : GpA * v1A + m163_quadCurrent Q1 v1A = Gs1 * (VA - v1A) := by
    unfold m163_quadCurrent sq
    show m163_natF 7 * 2 + ((0 : F) * 2 + (1 : F) * (2 * 2)) = m163_natF 9 * (4 - 2)
    rw [zero_mul, zero_add, one_mul, h4sub2, ← m163_natF_2, ← m163_natF_mul 7 2,
        ← m163_natF_mul 2 2, ← m163_natF_add 14 4, ← m163_natF_mul 9 2]

  have hKCL2A : Gs1 * (VA - v1A) + m163_quadCurrent Q2 VA = I0 := by
    unfold m163_quadCurrent sq
    show m163_natF 9 * (4 - 2) + (((1 : F) / 2) * 4 + (1 : F) * (4 * 4)) = m163_natF 36
    rw [h4sub2, one_mul]
    have hhalf4 : ((1 : F) / 2) * 4 = 2 := by
      rw [← m163_natF_4, div_eq_mul_inv (1 : F) 2, one_mul, mul_comm (inv 2) (m163_natF 4),
          ← div_eq_mul_inv]
      apply m163_div_eq_of_mul_eq two_ne_zero
      rw [← m163_natF_2, ← m163_natF_mul 2 2]
    rw [hhalf4, ← m163_natF_2, ← m163_natF_4, ← m163_natF_mul 9 2, ← m163_natF_mul 4 4,
        ← m163_natF_add 2 16, ← m163_natF_add 18 18]

  have hVBsub : (m163_natF 9 / 2) - (3 : F) = (3 : F) / 2 := by
    have h3 : (3 : F) = m163_natF 6 / 2 := by
      apply Eq.symm
      apply m163_div_eq_of_mul_eq two_ne_zero
      rw [← m163_natF_2, ← m163_natF_3, ← m163_natF_mul 2 3]
    calc (m163_natF 9 / 2) - (3 : F)
      _ = (m163_natF 9 / 2) - (m163_natF 6 / 2) := by rw [h3]
      _ = (m163_natF 9 - m163_natF 6) / 2 := by
          rw [div_eq_mul_inv (m163_natF 9) 2, div_eq_mul_inv (m163_natF 6) 2, ← sub_mul,
              ← div_eq_mul_inv]
      _ = (3 : F) / 2 := by
          have h96 : m163_natF 9 - (m163_natF 6 : F) = 3 := by
            have h9 : (m163_natF 9 : F) = m163_natF 6 + m163_natF 3 := m163_natF_add 6 3
            rw [h9, add_comm (m163_natF 6) (m163_natF 3), add_sub_cancel, m163_natF_3]
          rw [h96]

  have hKCL1B : GpB * v1B + m163_quadCurrent Q1 v1B = Gs1 * (VB - v1B) := by
    unfold m163_quadCurrent sq
    show ((3 : F) / 2) * 3 + ((0 : F) * 3 + (1 : F) * (3 * 3)) =
      m163_natF 9 * ((m163_natF 9 / 2) - (3 : F))
    rw [zero_mul, zero_add, one_mul, hVBsub]
    have hLHS : ((3 : F) / 2) * 3 + ((3 : F) * 3) = m163_natF 27 / 2 := by
      have h33div : ((3 : F) / 2) * 3 = m163_natF 9 / 2 := by
        calc ((3 : F) / 2) * 3
          _ = ((3 : F) / 2) * ((3 : F) / 1) := by rw [m163_div_one (3 : F)]
          _ = ((3 : F) * 3) / (2 * 1) := m163_div_mul_div (3 : F) (3 : F) two_ne_zero m163_one_ne_zero
          _ = m163_natF 9 / 2 := by rw [mul_one, ← m163_natF_3, ← m163_natF_mul 3 3]
      have h9div : (3 : F) * 3 = m163_natF 18 / 2 := by
        rw [← m163_natF_3, ← m163_natF_mul 3 3]
        apply Eq.symm
        apply m163_div_eq_of_mul_eq two_ne_zero
        rw [← m163_natF_2, ← m163_natF_mul 2 9]
      rw [h33div, h9div, div_eq_mul_inv (m163_natF 9) 2, div_eq_mul_inv (m163_natF 18) 2,
          ← add_mul, ← div_eq_mul_inv, ← m163_natF_add 9 18]
    have hRHS : m163_natF 9 * ((3 : F) / 2) = m163_natF 27 / 2 := by
      rw [← m163_div_one (m163_natF 9),
          m163_div_mul_div (m163_natF 9) (3 : F) m163_one_ne_zero two_ne_zero,
          one_mul, ← m163_natF_3, ← m163_natF_mul 9 3]
    rw [hLHS, hRHS]

  have hKCL2B : Gs1 * (VB - v1B) + m163_quadCurrent Q2 VB = I0 := by
    unfold m163_quadCurrent sq
    show m163_natF 9 * ((m163_natF 9 / (2 : F)) - (3 : F)) +
      (((1 : F) / 2) * (m163_natF 9 / (2 : F)) +
        (1 : F) * ((m163_natF 9 / (2 : F)) * (m163_natF 9 / (2 : F)))) =
      m163_natF 36
    rw [hVBsub, one_mul]
    have h4eq : (2 : F) * 2 = 4 := by
      rw [← m163_natF_2, ← m163_natF_mul 2 2, m163_natF_4]
    have ht1 : (m163_natF 9 : F) * ((3 : F) / 2) = m163_natF 54 / (4 : F) := by
      calc (m163_natF 9 : F) * ((3 : F) / 2)
        _ = ((m163_natF 9 : F) / 1) * ((3 : F) / 2) := by rw [m163_div_one]
        _ = (m163_natF 9 * 3) / ((1 : F) * 2) :=
            m163_div_mul_div (m163_natF 9) (3 : F) m163_one_ne_zero two_ne_zero
        _ = m163_natF 27 / (2 : F) := by rw [one_mul, ← m163_natF_3, ← m163_natF_mul 9 3]
        _ = ((2 : F) * m163_natF 27) / ((2 : F) * 2) :=
            (m163_mul_div_mul_left (m163_natF 27) two_ne_zero two_ne_zero).symm
        _ = m163_natF 54 / (4 : F) := by rw [h4eq, ← m163_natF_2, ← m163_natF_mul 2 27]
    have ht2 : ((1 : F) / 2) * (m163_natF 9 / (2 : F)) = m163_natF 9 / (4 : F) := by
      rw [m163_div_mul_div (1 : F) (m163_natF 9) two_ne_zero two_ne_zero, one_mul, h4eq]
    have ht3 : (m163_natF 9 / (2 : F)) * (m163_natF 9 / (2 : F)) = m163_natF 81 / (4 : F) := by
      rw [m163_div_mul_div (m163_natF 9) (m163_natF 9) two_ne_zero two_ne_zero, h4eq,
          ← m163_natF_mul 9 9]
    rw [ht1, ht2, ht3, div_eq_mul_inv (m163_natF 54) 4, div_eq_mul_inv (m163_natF 9) 4,
        div_eq_mul_inv (m163_natF 81) 4, ← add_mul, ← add_mul, ← div_eq_mul_inv,
        ← m163_natF_add 9 81, ← m163_natF_add 54 90]
    apply m163_div_eq_of_mul_eq four_ne_zero
    rw [← m163_natF_4, ← m163_natF_mul 4 36]

  have hRpLt : (1 : F) / GpA < (1 : F) / GpB := by
    have hGpBPos : (0 : F) < ((3 : F) / 2) := div_pos three_pos two_pos
    apply m163_inv_lt_inv_of_pos hGpBPos
    show ((3 : F) / 2) < m163_natF 7
    rw [← m163_div_one (m163_natF 7)]
    apply (m163_div_lt_div_iff_of_pos (3 : F) (m163_natF 7) two_pos m163_one_pos).mpr
    rw [mul_one, ← m163_natF_3, ← m163_natF_2, ← m163_natF_mul 7 2]
    exact m163_natF_lt (a := 3) (d := 10)

  have hSecLt : m163_secantRes VA I0 < m163_secantRes VB I0 := by
    unfold m163_secantRes
    rw [div_eq_mul_inv VA I0, div_eq_mul_inv VB I0]
    apply mul_lt_mul_of_pos_right _ (inv_pos h36Pos)
    show (4 : F) < m163_natF 9 / (2 : F)
    rw [← m163_div_one (4 : F)]
    apply (m163_div_lt_div_iff_of_pos (4 : F) (m163_natF 9) m163_one_pos two_pos).mpr
    rw [mul_one, ← m163_natF_4, ← m163_natF_2, ← m163_natF_mul 4 2]
    exact m163_natF_lt (a := 8) (d := 0)

  have hCondA : m163_sp4QuadDiffCond Q1 Q2 GpA Gs1 v1A VA = m163_natF 269 / m163_natF 20 := by
    unfold m163_sp4QuadDiffCond m163_quadBotDiffCond m163_quadDiffCond
    show (((m163_natF 7 + ((0 : F) + 2 * ((1 : F) * 2))) * m163_natF 9) /
            ((m163_natF 7 + ((0 : F) + 2 * ((1 : F) * 2))) + m163_natF 9)) +
          (((1 : F) / 2) + 2 * ((1 : F) * 4)) = m163_natF 269 / m163_natF 20
    rw [zero_add, one_mul, one_mul]
    have hbotA : m163_natF 7 + (2 : F) * 2 = m163_natF 11 := by
      rw [← m163_natF_2, ← m163_natF_mul 2 2, ← m163_natF_add 7 4]
    have h24 : (2 : F) * 4 = m163_natF 8 := by
      rw [← m163_natF_2, ← m163_natF_4, ← m163_natF_mul 2 4]
    rw [hbotA, h24, ← m163_natF_mul 11 9, ← m163_natF_add 11 9]
    have h8half : ((1 : F) / 2) + m163_natF 8 = m163_natF 17 / (2 : F) := by
      have h8 : (m163_natF 8 : F) = m163_natF 16 / (2 : F) := by
        apply Eq.symm
        apply m163_div_eq_of_mul_eq two_ne_zero
        rw [← m163_natF_2, ← m163_natF_mul 2 8]
      rw [h8, div_eq_mul_inv (1 : F) 2, div_eq_mul_inv (m163_natF 16) 2, ← add_mul,
          ← div_eq_mul_inv, ← m163_natF_1, add_comm (m163_natF 1) (m163_natF 16),
          ← m163_natF_add 16 1]
    rw [h8half, m163_div_add_div (m163_natF 99) (m163_natF 17) (ne_of_gt h20Pos) two_ne_zero]
    have hNumA : m163_natF 99 * (2 : F) + m163_natF 17 * m163_natF 20 =
        (2 : F) * m163_natF 269 := by
      rw [← m163_natF_2, ← m163_natF_mul 99 2, ← m163_natF_mul 17 20, ← m163_natF_add 198 340,
          ← m163_natF_mul 2 269]
    have hDenA : m163_natF 20 * (2 : F) = (2 : F) * m163_natF 20 := mul_comm _ _
    rw [hNumA, hDenA]
    exact m163_mul_div_mul_left (m163_natF 269) two_ne_zero (ne_of_gt h20Pos)

  have hResA : m163_sp4QuadDiffRes Q1 Q2 GpA Gs1 v1A VA = m163_natF 20 / m163_natF 269 := by
    unfold m163_sp4QuadDiffRes
    rw [hCondA]
    exact m163_one_div_div (ne_of_gt h269Pos) (ne_of_gt h20Pos)

  have hCondB : m163_sp4QuadDiffCond Q1 Q2 GpB Gs1 v1B VB = m163_natF 299 / m163_natF 22 := by
    unfold m163_sp4QuadDiffCond m163_quadBotDiffCond m163_quadDiffCond
    show (((((3 : F) / 2) + ((0 : F) + 2 * ((1 : F) * 3))) * m163_natF 9) /
            ((((3 : F) / 2) + ((0 : F) + 2 * ((1 : F) * 3))) + m163_natF 9)) +
          (((1 : F) / 2) + 2 * ((1 : F) * (m163_natF 9 / (2 : F)))) =
      m163_natF 299 / m163_natF 22
    rw [zero_add, one_mul, one_mul, mul_div_cancel_left (m163_natF 9) two_ne_zero]
    have hbotB : ((3 : F) / 2) + (2 : F) * 3 = m163_natF 15 / (2 : F) := by
      have h6 : (2 : F) * 3 = m163_natF 12 / (2 : F) := by
        apply Eq.symm
        apply m163_div_eq_of_mul_eq two_ne_zero
        rw [← m163_natF_2, ← m163_natF_3, ← m163_natF_mul 2 3, ← m163_natF_mul 2 6]
      rw [h6, div_eq_mul_inv (3 : F) 2, div_eq_mul_inv (m163_natF 12) 2, ← add_mul,
          ← div_eq_mul_inv, ← m163_natF_3, ← m163_natF_add 3 12]
    rw [hbotB]
    have hnumB : (m163_natF 15 / (2 : F)) * m163_natF 9 = m163_natF 135 / (2 : F) := by
      calc (m163_natF 15 / (2 : F)) * m163_natF 9
        _ = (m163_natF 15 / (2 : F)) * ((m163_natF 9 : F) / 1) := by rw [m163_div_one]
        _ = (m163_natF 15 * m163_natF 9) / ((2 : F) * 1) :=
            m163_div_mul_div (m163_natF 15) (m163_natF 9) two_ne_zero m163_one_ne_zero
        _ = m163_natF 135 / (2 : F) := by rw [mul_one, ← m163_natF_mul 15 9]
    have hdenB : (m163_natF 15 / (2 : F)) + m163_natF 9 = m163_natF 33 / (2 : F) := by
      have h9 : (m163_natF 9 : F) = m163_natF 18 / (2 : F) := by
        apply Eq.symm
        apply m163_div_eq_of_mul_eq two_ne_zero
        rw [← m163_natF_2, ← m163_natF_mul 2 9]
      calc (m163_natF 15 / (2 : F)) + m163_natF 9
        _ = (m163_natF 15 / (2 : F)) + (m163_natF 18 / (2 : F)) := by rw [h9]
        _ = m163_natF 33 / (2 : F) := by
            rw [div_eq_mul_inv (m163_natF 15) 2, div_eq_mul_inv (m163_natF 18) 2, ← add_mul,
                ← div_eq_mul_inv, ← m163_natF_add 15 18]
    have h33Pos : (0 : F) < m163_natF 33 := m163_natF_succ_pos 32
    have h11Pos : (0 : F) < m163_natF 11 := m163_natF_succ_pos 10
    have hfrac1 : (m163_natF 135 / (2 : F)) / (m163_natF 33 / (2 : F)) =
        m163_natF 45 / m163_natF 11 := by
      rw [m163_div_div_eq_mul_div (m163_natF 135 / (2 : F)) (ne_of_gt h33Pos) two_ne_zero,
          div_mul_cancel (m163_natF 135) two_ne_zero]
      have h135 : (m163_natF 135 : F) = (3 : F) * m163_natF 45 := by
        rw [← m163_natF_3, ← m163_natF_mul 3 45]
      have h33 : (m163_natF 33 : F) = (3 : F) * m163_natF 11 := by
        rw [← m163_natF_3, ← m163_natF_mul 3 11]
      rw [h135, h33]
      exact m163_mul_div_mul_left (m163_natF 45) (ne_of_gt three_pos) (ne_of_gt h11Pos)
    have hfrac2 : ((1 : F) / 2) + m163_natF 9 = m163_natF 19 / (2 : F) := by
      have h9 : (m163_natF 9 : F) = m163_natF 18 / (2 : F) := by
        apply Eq.symm
        apply m163_div_eq_of_mul_eq two_ne_zero
        rw [← m163_natF_2, ← m163_natF_mul 2 9]
      calc ((1 : F) / 2) + m163_natF 9
        _ = ((1 : F) / 2) + (m163_natF 18 / (2 : F)) := by rw [h9]
        _ = m163_natF 19 / (2 : F) := by
            rw [div_eq_mul_inv (1 : F) 2, div_eq_mul_inv (m163_natF 18) 2, ← add_mul,
                ← div_eq_mul_inv, ← m163_natF_1, add_comm (m163_natF 1) (m163_natF 18),
                ← m163_natF_add 18 1]
    rw [hnumB, hdenB, hfrac1, hfrac2,
        m163_div_add_div (m163_natF 45) (m163_natF 19) (ne_of_gt h11Pos) two_ne_zero,
        ← m163_natF_2, ← m163_natF_mul 45 2, ← m163_natF_mul 19 11, ← m163_natF_add 90 209,
        ← m163_natF_mul 11 2]

  have hResB : m163_sp4QuadDiffRes Q1 Q2 GpB Gs1 v1B VB = m163_natF 22 / m163_natF 299 := by
    unfold m163_sp4QuadDiffRes
    rw [hCondB]
    exact m163_one_div_div (ne_of_gt h299Pos) (ne_of_gt h22Pos)

  -- Fast algebraic proof of `22 * 269 < 20 * 299` (zero large unary recursion!):
  -- `22 * 269 = (20 + 2) * 269 = 20 * 269 + 2 * 269 = 20 * 269 + 538`
  -- `20 * 299 = 20 * (269 + 30) = 20 * 269 + 600`
  -- and `538 < 600` is `m163_natF 10 * m163_natF 53 + m163_natF 8 < m163_natF 10 * m163_natF 60`!
  have h5918_lt_5980 : (m163_natF 22 : F) * m163_natF 269 < m163_natF 20 * m163_natF 299 := by
    have hL : (m163_natF 22 : F) * m163_natF 269 =
        m163_natF 20 * m163_natF 269 + m163_natF 538 := by
      have h22 : (m163_natF 22 : F) = m163_natF 20 + m163_natF 2 := m163_natF_add 20 2
      have h538 : (m163_natF 2 : F) * m163_natF 269 = m163_natF 538 := (m163_natF_mul 2 269).symm
      rw [h22, add_mul, h538]
    have hR : (m163_natF 20 : F) * m163_natF 299 =
        m163_natF 20 * m163_natF 269 + m163_natF 600 := by
      have h299 : (m163_natF 299 : F) = m163_natF 269 + m163_natF 30 := m163_natF_add 269 30
      have h600 : (m163_natF 20 : F) * m163_natF 30 = m163_natF 600 := (m163_natF_mul 20 30).symm
      rw [h299, mul_add, h600]
    rw [hL, hR]
    apply OrderedField.add_lt_add_left
    exact m163_natF_lt (a := 538) (d := 61)

  have hResLt : m163_sp4QuadDiffRes Q1 Q2 GpB Gs1 v1B VB <
      m163_sp4QuadDiffRes Q1 Q2 GpA Gs1 v1A VA := by
    rw [hResA, hResB]
    exact (m163_div_lt_div_iff_of_pos _ _ h299Pos h269Pos).mpr h5918_lt_5980

  exact ⟨hKCL1A, hKCL2A, hKCL1B, hKCL2B, hRpLt, hSecLt, hResA, hResB, hResLt⟩

-- ============================================================================
-- THEOREM 12: PLANAR V-I DUAL SUBLINEAR (s = 1/2) FIXED-V0 COLLAPSE & OHM UNIQUENESS
-- ============================================================================
/-- **Theorem 12 (`m163_dual_sublinear_s_half_sp4_fixed_voltage_collapse_and_ohm_uniqueness`)**:
    Planar V-I dualization (`V <-> I, G <-> R, parallel <-> series`) of Theorem 11
    yields a 4-branch depth-2 Series-Parallel network `((Rs_var + D1) || Rp1) + D2`
    of current-controlled sublinear (`s = 1/2`) passive branches
    `D1 = ⟨0, 1⟩, D2 = ⟨1/2, 1⟩, Rp1 = 9` driven at FIXED terminal voltage `V0 = 36`:
    Increasing physical series resistance `Rs_var` from `3/2` to `7`:
    - Satisfies exact loop KVL / node KCL at `(i1_low = 3, I_low = 9/2)` and
      `(i1_high = 2, I_high = 4)` under fixed `V0 = 36`;
    - Strictly INCREASES DC secant resistance `R_sec : 8 -> 9`;
    - Strictly DECREASES AC incremental driving-point resistance
      `r_diff : 299/22 -> 269/20` (`269 * 22 = 5918 < 5980 = 299 * 20`)!
    Together with Theorems 7, 8, 9, and 11, Ohm's Law (`s = 1`, zero curvature)
    stands as the unique Rayleigh-monotone member across `{s = 1/2, 1, 2, 3}`. -/
theorem m163_dual_sublinear_s_half_sp4_fixed_voltage_collapse_and_ohm_uniqueness
    {F : Type u} [OrderedField F] :
    let D1 : m163_DualSublinearBranch F := { r0 := 0, kappa := 1 }
    let D2 : m163_DualSublinearBranch F := { r0 := (1 : F) / 2, kappa := 1 }
    let Rp1 : F := m163_natF 9
    let V0 : F := m163_natF 36
    let Rs1 : F := (3 : F) / 2
    let Rs2 : F := m163_natF 7
    let i1_1 : F := 3
    let I_1  : F := m163_natF 9 / 2
    let i1_2 : F := 2
    let I_2  : F := 4
    (Rs1 * i1_1 + m163_dualSublinearVoltage D1 i1_1 = Rp1 * (I_1 - i1_1)) ∧
    (Rp1 * (I_1 - i1_1) + m163_dualSublinearVoltage D2 I_1 = V0) ∧
    (Rs2 * i1_2 + m163_dualSublinearVoltage D1 i1_2 = Rp1 * (I_2 - i1_2)) ∧
    (Rp1 * (I_2 - i1_2) + m163_dualSublinearVoltage D2 I_2 = V0) ∧
    (Rs1 < Rs2) ∧
    (m163_secantRes V0 I_1 = m163_natF 8) ∧
    (m163_secantRes V0 I_2 = m163_natF 9) ∧
    (m163_secantRes V0 I_1 < m163_secantRes V0 I_2) ∧
    (m163_sp4DualSublinearDiffRes D1 D2 Rs1 Rp1 i1_1 I_1 = m163_natF 299 / m163_natF 22) ∧
    (m163_sp4DualSublinearDiffRes D1 D2 Rs2 Rp1 i1_2 I_2 = m163_natF 269 / m163_natF 20) ∧
    (m163_sp4DualSublinearDiffRes D1 D2 Rs2 Rp1 i1_2 I_2 <
      m163_sp4DualSublinearDiffRes D1 D2 Rs1 Rp1 i1_1 I_1) := by
  let Q1 : m163_QuadraticPassiveBranch F := { g0 := 0, k := 1 }
  let Q2 : m163_QuadraticPassiveBranch F := { g0 := (1 : F) / 2, k := 1 }
  let D1 : m163_DualSublinearBranch F := { r0 := 0, kappa := 1 }
  let D2 : m163_DualSublinearBranch F := { r0 := (1 : F) / 2, kappa := 1 }
  let Rp1 : F := m163_natF 9
  let V0 : F := m163_natF 36
  let Rs1 : F := (3 : F) / 2
  let Rs2 : F := m163_natF 7
  let i1_1 : F := 3
  let I_1  : F := m163_natF 9 / 2
  let i1_2 : F := 2
  let I_2  : F := 4

  have hPrimal := m163_quadratic_s2_depth2_sp4_incremental_rayleigh_collapse (F := F)
  have h20Pos : (0 : F) < m163_natF 20 := m163_natF_succ_pos 19
  have h22Pos : (0 : F) < m163_natF 22 := m163_natF_succ_pos 21
  have h269Pos : (0 : F) < m163_natF 269 := m163_natF_succ_pos 268
  have h299Pos : (0 : F) < m163_natF 299 := m163_natF_succ_pos 298

  have hKVL1_1 : Rs1 * i1_1 + m163_dualSublinearVoltage D1 i1_1 = Rp1 * (I_1 - i1_1) :=
    hPrimal.2.2.1
  have hKVL2_1 : Rp1 * (I_1 - i1_1) + m163_dualSublinearVoltage D2 I_1 = V0 :=
    hPrimal.2.2.2.1
  have hKVL1_2 : Rs2 * i1_2 + m163_dualSublinearVoltage D1 i1_2 = Rp1 * (I_2 - i1_2) :=
    hPrimal.1
  have hKVL2_2 : Rp1 * (I_2 - i1_2) + m163_dualSublinearVoltage D2 I_2 = V0 :=
    hPrimal.2.1

  have hRsLt : Rs1 < Rs2 := by
    show ((3 : F) / 2) < m163_natF 7
    rw [← m163_div_one (m163_natF 7)]
    apply (m163_div_lt_div_iff_of_pos (3 : F) (m163_natF 7) two_pos m163_one_pos).mpr
    rw [mul_one, ← m163_natF_3, ← m163_natF_2, ← m163_natF_mul 7 2]
    exact m163_natF_lt (a := 3) (d := 10)

  have hSec1 : m163_secantRes V0 I_1 = m163_natF 8 := by
    unfold m163_secantRes
    show m163_natF 36 / (m163_natF 9 / 2) = m163_natF 8
    rw [m163_div_div_eq_mul_div (m163_natF 36) (ne_of_gt (m163_natF_succ_pos 8)) two_ne_zero]
    apply m163_div_eq_of_mul_eq (ne_of_gt (m163_natF_succ_pos 8))
    rw [← m163_natF_2, ← m163_natF_mul 36 2, ← m163_natF_mul 9 8]

  have hSec2 : m163_secantRes V0 I_2 = m163_natF 9 := by
    unfold m163_secantRes
    show m163_natF 36 / 4 = m163_natF 9
    apply m163_div_eq_of_mul_eq four_ne_zero
    rw [← m163_natF_4, ← m163_natF_mul 4 9]

  have hSecLt : m163_secantRes V0 I_1 < m163_secantRes V0 I_2 := by
    rw [hSec1, hSec2]
    exact m163_natF_lt (a := 8) (d := 0)

  have hDualEq1 : m163_sp4DualSublinearDiffRes D1 D2 Rs1 Rp1 i1_1 I_1 =
      m163_sp4QuadDiffCond Q1 Q2 Rs1 Rp1 i1_1 I_1 := rfl
  have hDualEq2 : m163_sp4DualSublinearDiffRes D1 D2 Rs2 Rp1 i1_2 I_2 =
      m163_sp4QuadDiffCond Q1 Q2 Rs2 Rp1 i1_2 I_2 := rfl

  have hCond1Pos : (0 : F) < m163_sp4QuadDiffCond Q1 Q2 Rs1 Rp1 i1_1 I_1 := by
    unfold m163_sp4QuadDiffCond m163_quadBotDiffCond m163_quadDiffCond
    have hbpos : (0 : F) < ((3 : F) / 2) + ((0 : F) + 2 * ((1 : F) * 3)) :=
      add_pos (div_pos three_pos two_pos)
        (add_pos_of_nonneg_of_pos (le_refl 0)
          (OrderedField.mul_pos two_pos (OrderedField.mul_pos m163_one_pos three_pos)))
    have h9pos : (0 : F) < m163_natF 9 := m163_natF_succ_pos 8
    have hq2pos : (0 : F) < ((1 : F) / 2) + 2 * ((1 : F) * (m163_natF 9 / 2)) :=
      add_pos (div_pos m163_one_pos two_pos)
        (OrderedField.mul_pos two_pos (OrderedField.mul_pos m163_one_pos (div_pos h9pos two_pos)))
    exact add_pos (div_pos (OrderedField.mul_pos hbpos h9pos) (add_pos hbpos h9pos)) hq2pos

  have hCond2Pos : (0 : F) < m163_sp4QuadDiffCond Q1 Q2 Rs2 Rp1 i1_2 I_2 := by
    unfold m163_sp4QuadDiffCond m163_quadBotDiffCond m163_quadDiffCond
    have hbpos : (0 : F) < m163_natF 7 + ((0 : F) + 2 * ((1 : F) * 2)) :=
      add_pos (m163_natF_succ_pos 6)
        (add_pos_of_nonneg_of_pos (le_refl 0)
          (OrderedField.mul_pos two_pos (OrderedField.mul_pos m163_one_pos two_pos)))
    have h9pos : (0 : F) < m163_natF 9 := m163_natF_succ_pos 8
    have hq2pos : (0 : F) < ((1 : F) / 2) + 2 * ((1 : F) * 4) :=
      add_pos (div_pos m163_one_pos two_pos)
        (OrderedField.mul_pos two_pos (OrderedField.mul_pos m163_one_pos four_pos))
    exact add_pos (div_pos (OrderedField.mul_pos hbpos h9pos) (add_pos hbpos h9pos)) hq2pos

  have hRes1Clean : m163_sp4DualSublinearDiffRes D1 D2 Rs1 Rp1 i1_1 I_1 =
      m163_natF 299 / m163_natF 22 := by
    rw [hDualEq1]
    have hInv : (1 : F) / m163_sp4QuadDiffCond Q1 Q2 Rs1 Rp1 i1_1 I_1 =
        m163_natF 22 / m163_natF 299 := hPrimal.2.2.2.2.2.2.2.1
    calc m163_sp4QuadDiffCond Q1 Q2 Rs1 Rp1 i1_1 I_1
      _ = m163_sp4QuadDiffCond Q1 Q2 Rs1 Rp1 i1_1 I_1 / 1 := (m163_div_one _).symm
      _ = (1 : F) / ((1 : F) / m163_sp4QuadDiffCond Q1 Q2 Rs1 Rp1 i1_1 I_1) :=
          (m163_one_div_div m163_one_ne_zero (ne_of_gt hCond1Pos)).symm
      _ = (1 : F) / (m163_natF 22 / m163_natF 299) := by rw [hInv]
      _ = m163_natF 299 / m163_natF 22 := m163_one_div_div (ne_of_gt h22Pos) (ne_of_gt h299Pos)

  have hRes2Clean : m163_sp4DualSublinearDiffRes D1 D2 Rs2 Rp1 i1_2 I_2 =
      m163_natF 269 / m163_natF 20 := by
    rw [hDualEq2]
    have hInv : (1 : F) / m163_sp4QuadDiffCond Q1 Q2 Rs2 Rp1 i1_2 I_2 =
        m163_natF 20 / m163_natF 269 := hPrimal.2.2.2.2.2.2.1
    calc m163_sp4QuadDiffCond Q1 Q2 Rs2 Rp1 i1_2 I_2
      _ = m163_sp4QuadDiffCond Q1 Q2 Rs2 Rp1 i1_2 I_2 / 1 := (m163_div_one _).symm
      _ = (1 : F) / ((1 : F) / m163_sp4QuadDiffCond Q1 Q2 Rs2 Rp1 i1_2 I_2) :=
          (m163_one_div_div m163_one_ne_zero (ne_of_gt hCond2Pos)).symm
      _ = (1 : F) / (m163_natF 20 / m163_natF 269) := by rw [hInv]
      _ = m163_natF 269 / m163_natF 20 := m163_one_div_div (ne_of_gt h20Pos) (ne_of_gt h269Pos)

  have hResLt : m163_sp4DualSublinearDiffRes D1 D2 Rs2 Rp1 i1_2 I_2 <
      m163_sp4DualSublinearDiffRes D1 D2 Rs1 Rp1 i1_1 I_1 := by
    have hPrimalLt := hPrimal.2.2.2.2.2.2.2.2
    rw [hPrimal.2.2.2.2.2.2.1, hPrimal.2.2.2.2.2.2.2.1] at hPrimalLt
    have hMul := (m163_div_lt_div_iff_of_pos _ _ h299Pos h269Pos).mp hPrimalLt
    rw [hRes1Clean, hRes2Clean]
    apply (m163_div_lt_div_iff_of_pos _ _ h20Pos h22Pos).mpr
    rw [mul_comm (m163_natF 269) (m163_natF 22), mul_comm (m163_natF 299) (m163_natF 20)]
    exact hMul

  exact ⟨hKVL1_1, hKVL2_1, hKVL1_2, hKVL2_2, hRsLt, hSec1, hSec2, hSecLt,
    hRes1Clean, hRes2Clean, hResLt⟩

-- ============================================================================
-- THEOREM 13: COTS 1N4148 & SQUARE-LAW MOSFET RATIONAL HARDWARE MASTER WITNESS
-- ============================================================================
/-- **Theorem 13 (`m163_incremental_rayleigh_collapse_rational_master_witness`)**:
    Unified master verification over ANY `OrderedField F` certifying:
    1. Strict passivity and drift-diffusion monotonicity of cubic passive branch `B = ⟨1, 8⟩`;
    2. Opposite-sign Secant-Incremental Rayleigh Splitting on the 2-branch parallel
       digon at fixed DC current `I0 = 10` (`R_sec : 1/20 -> 1/10` UP,
       `r_diff : 1/24 -> 1/26` DOWN, `1 < E_g(1/2)`);
    3. Opposite-sign Secant-Incremental Rayleigh Splitting on the 3-branch
       Series-Parallel divider at fixed DC terminal voltage `V0 = 21/2`
       (`R_sec : 21/20 -> 21/19` UP, `r_diff : 25/24 -> 53/51` DOWN);
    4. Depth-2 Series-Parallel collapse for both superlinear quadratic (`s = 2`,
       `r_diff : 20/269 -> 22/299` DOWN) and V-I dual sublinear (`s = 1/2`,
       `r_diff : 299/22 -> 269/20` DOWN) networks, alongside Ohmic (`beta = 0`)
       `R_sec = r_diff` Rayleigh invariance. -/
theorem m163_incremental_rayleigh_collapse_rational_master_witness
    {F : Type u} [OrderedField F] :
    let B : m163_CubicPassiveBranch F := { g0 := 1, beta := m163_natF 8 }
    let Bohm : m163_CubicPassiveBranch F := { g0 := 1, beta := 0 }
    let Q1 : m163_QuadraticPassiveBranch F := { g0 := 0, k := 1 }
    let Q2 : m163_QuadraticPassiveBranch F := { g0 := (1 : F) / 2, k := 1 }
    let D1 : m163_DualSublinearBranch F := { r0 := 0, kappa := 1 }
    let D2 : m163_DualSublinearBranch F := { r0 := (1 : F) / 2, kappa := 1 }
    IsDriftDiffusionDiode (m163_cubicCurrent B) ∧
    (1 : F) < m163_cubicElasticity B ((1 : F) / 2) ∧
    (m163_secantRes ((1 : F) / 2) (m163_natF 10) < m163_secantRes (1 : F) (m163_natF 10) ∧
      m163_digonDiffRes B (1 : F) (1 : F) <
        m163_digonDiffRes B ((1 : F) / m163_natF 17) ((1 : F) / 2)) ∧
    (m163_secantRes (m163_natF 21 / 2)
        (m163_sp3Current (1 : F) (m163_natF 21 / 2) ((1 : F) / 2)) <
        m163_secantRes (m163_natF 21 / 2)
          (m163_sp3Current (1 : F) (m163_natF 21 / 2) (1 : F)) ∧
      m163_sp3DiffRes (1 : F) (2 : F) B (1 : F) <
        m163_sp3DiffRes (1 : F) ((1 : F) / m163_natF 17) B ((1 : F) / 2)) ∧
    (m163_sp4QuadDiffRes Q1 Q2 ((3 : F) / 2) (m163_natF 9) (3 : F) (m163_natF 9 / 2) <
      m163_sp4QuadDiffRes Q1 Q2 (m163_natF 7) (m163_natF 9) (2 : F) (4 : F)) ∧
    (m163_sp4DualSublinearDiffRes D1 D2 (m163_natF 7) (m163_natF 9) (2 : F) (4 : F) <
      m163_sp4DualSublinearDiffRes D1 D2 ((3 : F) / 2) (m163_natF 9) (3 : F) (m163_natF 9 / 2)) ∧
    (m163_sp3DiffRes (1 : F) ((1 : F) / m163_natF 17) Bohm ((1 : F) / 2) <
      m163_sp3DiffRes (1 : F) (2 : F) Bohm (1 : F)) := by
  let B : m163_CubicPassiveBranch F := { g0 := 1, beta := m163_natF 8 }
  let Bohm : m163_CubicPassiveBranch F := { g0 := 1, beta := 0 }
  have hT1  := m163_cubic_branch_strict_passivity_and_secant_monotonicity B
    m163_one_pos (le_of_lt (m163_natF_succ_pos 7))
  have hT7  := m163_ohmic_linear_digon_and_sp3_incremental_rayleigh_invariance Bohm
    m163_one_pos rfl
  have hT8  := m163_parallel_digon_fixed_current_splitting_rational_witness (F := F)
  have hT9  := m163_sp3_fixed_voltage_splitting_rational_witness (F := F)
  have hT11 := m163_quadratic_s2_depth2_sp4_incremental_rayleigh_collapse (F := F)
  have hT12 := m163_dual_sublinear_s_half_sp4_fixed_voltage_collapse_and_ohm_uniqueness (F := F)
  have hRp1Pos : (0 : F) < (1 : F) / m163_natF 17 :=
    div_pos m163_one_pos (m163_natF_succ_pos 16)
  exact ⟨hT1.2.1, hT8.2.2.2.2.2.2.2.2.2, ⟨hT8.2.2.2.2.2.1, hT8.2.2.2.2.2.2.2.2.1⟩,
    ⟨hT9.2.2.2.2.2.1, hT9.2.2.2.2.2.2.2.2⟩, hT11.2.2.2.2.2.2.2.2,
    hT12.2.2.2.2.2.2.2.2.2.2,
    hT7.2.2 (1 : F) ((1 : F) / m163_natF 17) (2 : F) ((1 : F) / 2) (1 : F) hRp1Pos hT9.2.2.1⟩

end M163IncrementalRayleighSeriesParallelCollapseModule
