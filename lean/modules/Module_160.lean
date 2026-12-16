/-!
================================================================================
MODULE M160: THE UNIVERSAL WAVE 12 EIGHT-REALM CONSERVATION-BREAKING
ADJOINT-DEFECT META-THEOREM, ARBITRARY `N`-CYCLE GAUGE-HOLONOMY OBSTRUCTION,
EXACT ANOMALY-RESTORATION LEDGER, & UNIFIED `v160` RATIONAL MASTER WITNESS
================================================================================
Self-contained Wave 12 master unification module built strictly on top of
`prelude_header.lean` (`OrderedField F`, `finSum`, `finSum_comm`, `dot`, and
`CircuitGraph` only; zero cross-module `m153_..m159_` dependencies, `Init`-only,
100% constructive `rw`/`calc`/`exact` kernel proofs, zero unproved assumptions,
and zero postulated conservation or No-Go decrees).
================================================================================
-/

section M160Wave12UniversalConservationBreakingMasterDichotomyModule

-- ============================================================================
-- CORE DEFINITIONS: SCALARS, ADJOINT DEFECT, HOLONOMY, CYCLE WORK & QUARTIC DG
-- ============================================================================

def m160_natF {F : Type u} [OrderedField F] : Nat → F
  | 0 => 0
  | Nat.succ k => m160_natF k + 1

def m160_powF {F : Type u} [OrderedField F] (x : F) : Nat → F
  | 0 => 1
  | Nat.succ n => x * m160_powF x n

/-- Universal formal-adjoint defect (commutator / boundary / gain / dual-graph anomaly)
    between forward coboundary-like operator `L : (Fin N → F) → (Fin M → F)` and
    generalized divergence-like operator `L_adj : (Fin M → F) → (Fin N → F)`:
    `D(x, y) = ⟨L x, y⟩_M - ⟨x, L_adj y⟩_N`. -/
def m160_adjointDefect {F : Type u} [OrderedField F] {N M : Nat}
    (L : (Fin N → F) → (Fin M → F))
    (L_adj : (Fin M → F) → (Fin N → F))
    (x : Fin N → F) (y : Fin M → F) : F :=
  dot (L x) y - dot x (L_adj y)

/-- Carrier-multiplication / active gain-incidence divergence on `G : CircuitGraph V E`:
    branch `e` draws current `i e` from `src e` and injects `gain e * i e` into `dst e`
    (`gain e = 1` is passive KCL; `gain e > 1` is avalanche impact-ionization). -/
def m160_gainDivergence {F : Type u} [OrderedField F] {V E : Nat}
    (G : CircuitGraph V E) (gain : Fin E → F) (i : Fin E → F) (v : Fin V) : F :=
  finSum E (fun e =>
    (if G.src e = v then i e else 0) - (if G.dst e = v then gain e * i e else 0))

/-- Ordered path-product / gauge-holonomy multiplier around an `N`-link chain or ring:
    `Π_{k < N} r_k` (`0 ↦ 1`, `k + 1 ↦ r k * prod k`). -/
def m160_holonomyProd {F : Type u} [OrderedField F] (r : Nat → F) : Nat → F
  | 0 => 1
  | Nat.succ k => r k * m160_holonomyProd r k

/-- Exact 4-stroke midpoint work around the closed state rectangle
    `(x0, y0) → (x0 + dx, y0) → (x0 + dx, y0 + dy) → (x0, y0 + dy) → (x0, y0)`
    under linear coupled constitutive forces `F_1(x, y) = a x + b y`, `F_2(x, y) = c x + d y`. -/
def m160_rectCycleWork {F : Type u} [OrderedField F]
    (a b c d x0 y0 dx dy : F) : F :=
  ((a * (x0 + dx / 2) + b * y0) * dx +
   (c * (x0 + dx) + d * (y0 + dy / 2)) * dy) +
  ((a * (x0 + dx / 2) + b * (y0 + dy)) * (-dx) +
   (c * x0 + d * (y0 + dy / 2)) * (-dy))

/-- Exact quartic stored energy of a nonlinear cubic-elastance varactor / Duffing capacitor
    with constitutive law `v(q) = a q + b q³`:
    `U(q) = (a q²) / 2 + (b (q²)²) / 4`. -/
def m160_quarticEnergy {F : Type u} [OrderedField F] (a b q : F) : F :=
  (a * sq q) / 2 + (b * sq (sq q)) / 4

/-- Constitutive branch voltage `v(q) = a q + b q³` of a cubic-elastance capacitor. -/
def m160_cubicElastanceVoltage {F : Type u} [OrderedField F] (a b q : F) : F :=
  a * q + b * (q * sq q)

/-- SPICE `method=trap` (Trapezoidal Rule) single-step electrical work approximation:
    `W_trap(q0, q1) = ((v(q1) + v(q0)) / 2) * (q1 - q0)`. -/
def m160_trapStepWork {F : Type u} [OrderedField F] (a b q0 q1 : F) : F :=
  ((m160_cubicElastanceVoltage a b q1 + m160_cubicElastanceVoltage a b q0) / 2) * (q1 - q0)

/-- Itoh-Abe / Gonzalez exact Discrete-Gradient secant voltage across `q0 → q1`:
    `v_DG(q0, q1) = a * ((q1 + q0) / 2) + b * (((q1² + q0²) * (q1 + q0)) / 4)`. -/
def m160_discreteGradVoltage {F : Type u} [OrderedField F] (a b q0 q1 : F) : F :=
  a * ((q1 + q0) / 2) + b * (((sq q1 + sq q0) * (q1 + q0)) / 4)

/-- Itoh-Abe Discrete-Gradient single-step electrical work:
    `W_DG(q0, q1) = v_DG(q0, q1) * (q1 - q0)`. -/
def m160_discreteGradStepWork {F : Type u} [OrderedField F] (a b q0 q1 : F) : F :=
  m160_discreteGradVoltage a b q0 q1 * (q1 - q0)

-- ============================================================================
-- PRIVATE CONSTRUCTIVE ALGEBRAIC & FINITE-SUM HELPERS (100% ZERO-AXIOM)
-- ============================================================================

private theorem m160_zero_lt_one {F : Type u} [OrderedField F] : (0 : F) < (1 : F) :=
  OrderedField.zero_lt_one

private theorem m160_one_ne_zero {F : Type u} [OrderedField F] : (1 : F) ≠ 0 :=
  ne_of_gt m160_zero_lt_one

private theorem m160_eq_zero_of_mul_right {F : Type u} [OrderedField F]
    {a k : F} (hk : k ≠ 0) (h : a * k = 0) : a = 0 :=
  eq_of_mul_right_cancel hk (h.trans (zero_mul k).symm)

private theorem m160_eq_zero_of_mul_left {F : Type u} [OrderedField F]
    {k a : F} (hk : k ≠ 0) (h : k * a = 0) : a = 0 := by
  apply m160_eq_zero_of_mul_right hk
  rw [mul_comm a k]
  exact h

private theorem m160_div_self {F : Type u} [OrderedField F]
    {a : F} (ha : a ≠ 0) : a / a = 1 := by
  rw [div_eq_mul_inv, mul_inv_cancel ha]

private theorem m160_add_div {F : Type u} [OrderedField F] (a b c : F) :
    (a + b) / c = a / c + b / c := by
  rw [div_eq_mul_inv, add_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]

private theorem m160_sub_div {F : Type u} [OrderedField F] (a b c : F) :
    (a - b) / c = a / c - b / c := by
  rw [div_eq_mul_inv, sub_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]

private theorem m160_div_mul_eq_mul_div {F : Type u} [OrderedField F] (a b c : F) :
    (a / b) * c = (a * c) / b := by
  rw [div_eq_mul_inv, mul_assoc, mul_comm (inv b) c, ← mul_assoc, ← div_eq_mul_inv]

private theorem m160_div_mul_div {F : Type u} [OrderedField F]
    {b d : F} (a c : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  apply (eq_div_iff_mul_eq (mul_ne_zero hb hd)).mpr
  calc (b * d) * ((a / b) * (c / d))
    _ = (b * (a / b)) * (d * (c / d)) := mul_mul_mul_comm b d (a / b) (c / d)
    _ = a * c := by rw [mul_div_cancel_left a hb, mul_div_cancel_left c hd]

private theorem m160_diff_sq {F : Type u} [OrderedField F] (x y : F) :
    (x - y) * (x + y) = sq x - sq y := by
  unfold sq
  calc (x - y) * (x + y)
    _ = (x - y) * x + (x - y) * y := mul_add (x - y) x y
    _ = (x * x - y * x) + (x * y - y * y) := by rw [sub_mul, sub_mul]
    _ = (x * x - x * y) + (x * y - y * y) := by rw [mul_comm y x]
    _ = x * x - y * y := sub_add_sub_cancel (x * x) (x * y) (y * y)

private theorem m160_add_sub_add_left {F : Type u} [OrderedField F] (p x y : F) :
    (p + x) - (p + y) = x - y := by
  calc (p + x) - (p + y)
    _ = (p - p) + (x - y) := (sub_add_sub_comm p p x y).symm
    _ = x - y := by rw [sub_self, zero_add]

private theorem m160_two_mul {F : Type u} [OrderedField F] (x : F) :
    (2 : F) * x = x + x := by
  show (1 + 1) * x = x + x
  rw [add_mul, one_mul]

private theorem m160_two_mul_two {F : Type u} [OrderedField F] :
    (2 : F) * (2 : F) = (4 : F) := by
  show (2 : F) * (1 + 1) = (1 + 1) + (1 + 1)
  rw [mul_add, mul_one]
  exact rfl

private theorem m160_dot_comm {F : Type u} [OrderedField F] {n : Nat}
    (x y : Fin n → F) : dot x y = dot y x := by
  unfold dot
  exact finSum_congr (fun k => mul_comm (x k) (y k))

private theorem m160_dot_add_right {F : Type u} [OrderedField F] {n : Nat}
    (x y z : Fin n → F) : dot x (fun k => y k + z k) = dot x y + dot x z := by
  unfold dot
  calc finSum n (fun k => x k * (y k + z k))
    _ = finSum n (fun k => x k * y k + x k * z k) :=
        finSum_congr (fun k => mul_add (x k) (y k) (z k))
    _ = finSum n (fun k => x k * y k) + finSum n (fun k => x k * z k) :=
        finSum_add n _ _

private theorem m160_dot_sub_right {F : Type u} [OrderedField F] {n : Nat}
    (x y z : Fin n → F) : dot x (fun k => y k - z k) = dot x y - dot x z := by
  unfold dot
  calc finSum n (fun k => x k * (y k - z k))
    _ = finSum n (fun k => x k * y k - x k * z k) :=
        finSum_congr (fun k => mul_sub (x k) (y k) (z k))
    _ = finSum n (fun k => x k * y k) - finSum n (fun k => x k * z k) :=
        finSum_sub n _ _

private theorem m160_natF_add {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m160_natF (a + b) : F) = m160_natF a + m160_natF b
  | 0 => by
      have h0 : (m160_natF 0 : F) = 0 := rfl
      rw [h0, add_zero]
      exact rfl
  | Nat.succ b => by
      have hs : (m160_natF (a + Nat.succ b) : F) = m160_natF (a + b) + 1 := rfl
      have hsb : (m160_natF (Nat.succ b) : F) = m160_natF b + 1 := rfl
      rw [hs, hsb, m160_natF_add a b, add_assoc]

private theorem m160_natF_mul {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m160_natF (a * b) : F) = m160_natF a * m160_natF b
  | 0 => by
      have h0 : (m160_natF 0 : F) = 0 := rfl
      rw [h0, mul_zero]
      exact rfl
  | Nat.succ b => by
      have hm : (m160_natF (a * Nat.succ b) : F) = m160_natF (a * b + a) := rfl
      have hsb : (m160_natF (Nat.succ b) : F) = m160_natF b + 1 := rfl
      rw [hm, m160_natF_add (a * b) a, m160_natF_mul a b, hsb, mul_add, mul_one]

private theorem m160_natF_succ_pos {F : Type u} [OrderedField F] :
    ∀ (k : Nat), (0 : F) < m160_natF (Nat.succ k)
  | 0 => by
      have h1 : (m160_natF 1 : F) = 0 + 1 := rfl
      rw [h1, zero_add]
      exact m160_zero_lt_one
  | Nat.succ k =>
      add_pos (m160_natF_succ_pos k) m160_zero_lt_one

private theorem m160_powF_gt_one {F : Type u} [OrderedField F]
    {x : F} (hx : (1 : F) < x) : ∀ (k : Nat), (1 : F) < m160_powF x (Nat.succ k)
  | 0 => by
      show (1 : F) < x * 1
      rw [mul_one]
      exact hx
  | Nat.succ k => by
      show (1 : F) < x * m160_powF x (Nat.succ k)
      have hx0 : (0 : F) < x := OrderedField.lt_trans m160_zero_lt_one hx
      have hih : (1 : F) < m160_powF x (Nat.succ k) := m160_powF_gt_one hx k
      have hm : x * 1 < x * m160_powF x (Nat.succ k) := mul_lt_mul_of_pos_left hih hx0
      rw [mul_one] at hm
      exact OrderedField.lt_trans hx hm

private theorem m160_powF_lt_one {F : Type u} [OrderedField F]
    {x : F} (hx0 : (0 : F) < x) (hx1 : x < (1 : F)) :
    ∀ (k : Nat), m160_powF x (Nat.succ k) < (1 : F)
  | 0 => by
      show x * 1 < (1 : F)
      rw [mul_one]
      exact hx1
  | Nat.succ k => by
      show x * m160_powF x (Nat.succ k) < (1 : F)
      have hih : m160_powF x (Nat.succ k) < (1 : F) := m160_powF_lt_one hx0 hx1 k
      have hm : x * m160_powF x (Nat.succ k) < x * 1 := mul_lt_mul_of_pos_left hih hx0
      rw [mul_one] at hm
      exact OrderedField.lt_trans hm hx1

private theorem m160_powF_one : ∀ {F : Type u} [OrderedField F] (n : Nat),
    m160_powF (1 : F) n = 1
  | _, _, 0 => rfl
  | F, _, Nat.succ n => by
      show (1 : F) * m160_powF (1 : F) n = 1
      rw [one_mul]
      exact m160_powF_one n

private theorem m160_energy_step_diff {F : Type u} [OrderedField F]
    (x M0 M1 : F) (hM0 : M0 ≠ 0) (hM1 : M1 ≠ 0) :
    sq x / (2 * M1) - sq x / (2 * M0) = (sq x * (M0 - M1)) / (2 * (M0 * M1)) := by
  have h1 : sq x / (2 * M1) = (sq x * M0) / (2 * (M0 * M1)) := by
    calc sq x / (2 * M1)
      _ = (sq x / (2 * M1)) * 1 := (mul_one _).symm
      _ = (sq x / (2 * M1)) * (M0 / M0) := by rw [m160_div_self hM0]
      _ = (sq x * M0) / ((2 * M1) * M0) :=
          m160_div_mul_div (sq x) M0 (mul_ne_zero two_ne_zero hM1) hM0
      _ = (sq x * M0) / (2 * (M0 * M1)) := by rw [mul_assoc 2 M1 M0, mul_comm M1 M0]
  have h2 : sq x / (2 * M0) = (sq x * M1) / (2 * (M0 * M1)) := by
    calc sq x / (2 * M0)
      _ = (sq x / (2 * M0)) * 1 := (mul_one _).symm
      _ = (sq x / (2 * M0)) * (M1 / M1) := by rw [m160_div_self hM1]
      _ = (sq x * M1) / ((2 * M0) * M1) :=
          m160_div_mul_div (sq x) M1 (mul_ne_zero two_ne_zero hM0) hM1
      _ = (sq x * M1) / (2 * (M0 * M1)) := by rw [mul_assoc 2 M0 M1]
  rw [h1, h2, ← m160_sub_div, ← mul_sub]

-- ============================================================================
-- PUBLIC THEOREM 1: UNIVERSAL ADJOINT-DEFECT CONSERVATION DICHOTOMY
-- ============================================================================

/-- **Theorem M160.1 (`m160_universal_adjoint_defect_conservation_dichotomy`)**:
    For ANY finite operators `L : (Fin N → F) → (Fin M → F)` and
    `L_adj : (Fin M → F) → (Fin N → F)` with adjoint defect `D(x, y) = ⟨L x, y⟩ - ⟨x, L_adj y⟩`:
    1. Universal decomposition: `dot (L x) y = dot x (L_adj y) + m160_adjointDefect L L_adj x y`,
    2. Whenever `y` is divergence-free (`∀ u, L_adj y u = 0`) and `z` is an `L`-coboundary
       (`∀ e, z e = L x e`), `dot z y = m160_adjointDefect L L_adj x y`,
    3. **Exact Conservation Dichotomy**: under `L_adj y = 0` and `z = L x`, orthogonality /
       power conservation `dot z y = 0` holds **if and only if** `m160_adjointDefect L L_adj x y = 0`,
       and strictly breaks (`dot z y ≠ 0`) whenever `m160_adjointDefect L L_adj x y ≠ 0`! -/
theorem m160_universal_adjoint_defect_conservation_dichotomy {F : Type u} [OrderedField F]
    {N M : Nat}
    (L : (Fin N → F) → (Fin M → F))
    (L_adj : (Fin M → F) → (Fin N → F))
    (x : Fin N → F) (y z : Fin M → F) :
    dot (L x) y = dot x (L_adj y) + m160_adjointDefect L L_adj x y ∧
    ((∀ u : Fin N, L_adj y u = 0) → (∀ e : Fin M, z e = L x e) →
      dot z y = m160_adjointDefect L L_adj x y ∧
      (dot z y = 0 ↔ m160_adjointDefect L L_adj x y = 0) ∧
      (m160_adjointDefect L L_adj x y ≠ 0 → dot z y ≠ 0)) := by
  have hDecomp : dot (L x) y = dot x (L_adj y) + m160_adjointDefect L L_adj x y := by
    unfold m160_adjointDefect
    rw [add_comm (dot x (L_adj y)) _, sub_add_cancel]
  constructor
  · exact hDecomp
  · intro hDiv0 hCob
    have hz : dot z y = dot (L x) y := by
      unfold dot
      exact finSum_congr (fun e => by rw [hCob e])
    have hAdj0 : dot x (L_adj y) = 0 := dot_zero_right x (L_adj y) hDiv0
    have hEqD : dot z y = m160_adjointDefect L L_adj x y := by
      rw [hz, hDecomp, hAdj0, zero_add]
    have hIff : dot z y = 0 ↔ m160_adjointDefect L L_adj x y = 0 := by
      constructor
      · intro h0
        exact hEqD.symm.trans h0
      · intro hD0
        exact hEqD.trans hD0
    have hNe : m160_adjointDefect L L_adj x y ≠ 0 → dot z y ≠ 0 := by
      intro hDne h0
      exact hDne (hIff.mp h0)
    exact ⟨hEqD, hIff, hNe⟩

-- ============================================================================
-- PUBLIC THEOREM 2: GAIN-INCIDENCE KCL & TELLEGEN BREAKING SPECIALIZATION
-- ============================================================================

/-- **Theorem M160.2 (`m160_gain_incidence_kcl_and_tellegen_adjoint_specialization`)**:
    Specializing `m160_universal_adjoint_defect_conservation_dichotomy` to active
    carrier-multiplying branches (`m160_gainDivergence G gain` on `G : CircuitGraph V E`):
    1. **Global Charge-Conservation Anomaly**:
       `finSum V (m160_gainDivergence G gain i) = finSum E (fun e => (1 - gain e) * i e)`,
    2. **Exact Gain-Incidence Adjoint Defect**:
       `m160_adjointDefect (coboundary G) (m160_gainDivergence G gain) phi i = finSum E (fun e => phi (G.dst e) * ((gain e - 1) * i e))`,
    3. Under generalized steady-state node balance (`∀ v, m160_gainDivergence G gain i v = 0`)
       and `∀ e, v_br e = coboundary G phi e`, Tellegen's sum equals the exact avalanche
       collector power `dot v_br i = finSum E (fun e => phi (G.dst e) * ((gain e - 1) * i e))`! -/
theorem m160_gain_incidence_kcl_and_tellegen_adjoint_specialization
    {F : Type u} [OrderedField F] {V E : Nat}
    (G : CircuitGraph V E) (gain : Fin E → F) (phi : Fin V → F) (i v_br : Fin E → F) :
    finSum V (m160_gainDivergence G gain i) =
      finSum E (fun e => (1 - gain e) * i e) ∧
    m160_adjointDefect (coboundary G) (m160_gainDivergence G gain) phi i =
      finSum E (fun e => phi (G.dst e) * ((gain e - 1) * i e)) ∧
    ((∀ v : Fin V, m160_gainDivergence G gain i v = 0) →
     (∀ e : Fin E, v_br e = coboundary G phi e) →
      dot v_br i = finSum E (fun e => phi (G.dst e) * ((gain e - 1) * i e))) := by
  have hGlob :
      finSum V (m160_gainDivergence G gain i) =
        finSum E (fun e => (1 - gain e) * i e) := by
    unfold m160_gainDivergence
    calc finSum V (fun v => finSum E (fun e =>
            (if G.src e = v then i e else 0) - (if G.dst e = v then gain e * i e else 0)))
      _ = finSum E (fun e => finSum V (fun v =>
            (if G.src e = v then i e else 0) - (if G.dst e = v then gain e * i e else 0))) :=
          finSum_comm V E _
      _ = finSum E (fun e => (1 - gain e) * i e) := by
          apply finSum_congr
          intro e
          rw [finSum_sub, finSum_ite_eq V (G.src e), finSum_ite_eq V (G.dst e),
              sub_mul, one_mul]
  have hDivDiff : ∀ v : Fin V,
      divergence G i v - m160_gainDivergence G gain i v =
        finSum E (fun e => if G.dst e = v then (gain e - 1) * i e else 0) := by
    intro v
    unfold divergence m160_gainDivergence
    rw [← finSum_sub]
    apply finSum_congr
    intro e
    let S : F := if G.src e = v then i e else 0
    let D1 : F := if G.dst e = v then i e else 0
    let Dg : F := if G.dst e = v then gain e * i e else 0
    have hCancelS : (S - D1) - (S - Dg) = Dg - D1 := by
      calc (S - D1) - (S - Dg)
        _ = (S - S) + ((-D1) - (-Dg)) := by
            rw [sub_eq_add_neg S D1, sub_eq_add_neg S Dg,
                ← sub_add_sub_comm S S (-D1) (-Dg)]
        _ = Dg - D1 := by
            rw [sub_self, zero_add, sub_eq_add_neg (-D1) (-Dg), neg_neg,
                add_comm (-D1) Dg, ← sub_eq_add_neg]
    show (S - D1) - (S - Dg) = if G.dst e = v then (gain e - 1) * i e else 0
    rw [hCancelS]
    cases (inferInstance : Decidable (G.dst e = v)) with
    | isFalse hne =>
      unfold Dg D1
      rw [if_neg hne, if_neg hne, if_neg hne, sub_self]
    | isTrue heq =>
      unfold Dg D1
      rw [if_pos heq, if_pos heq, if_pos heq, sub_mul, one_mul]
  have hDefect :
      m160_adjointDefect (coboundary G) (m160_gainDivergence G gain) phi i =
        finSum E (fun e => phi (G.dst e) * ((gain e - 1) * i e)) := by
    unfold m160_adjointDefect
    rw [discrete_green_gauss G phi i, ← m160_dot_sub_right]
    unfold dot
    calc finSum V (fun v => phi v * (divergence G i v - m160_gainDivergence G gain i v))
      _ = finSum V (fun v => finSum E (fun e =>
            if G.dst e = v then phi v * ((gain e - 1) * i e) else 0)) := by
          apply finSum_congr
          intro v
          rw [hDivDiff v, mul_finSum]
          exact finSum_congr (fun e => mul_ite_zero (G.dst e = v) (phi v) ((gain e - 1) * i e))
      _ = finSum E (fun e => finSum V (fun v =>
            if G.dst e = v then phi v * ((gain e - 1) * i e) else 0)) :=
          finSum_comm V E _
      _ = finSum E (fun e => phi (G.dst e) * ((gain e - 1) * i e)) := by
          apply finSum_congr
          intro e
          exact finSum_ite_eq V (G.dst e) (fun v => phi v * ((gain e - 1) * i e))
  constructor
  · exact hGlob
  · constructor
    · exact hDefect
    · intro hKclG hCob
      have hMeta := (m160_universal_adjoint_defect_conservation_dichotomy
        (coboundary G) (m160_gainDivergence G gain) phi i v_br).2 hKclG hCob
      exact hMeta.1.trans hDefect

-- ============================================================================
-- PUBLIC THEOREM 3: DUAL-GRAPH (`G_V ≠ G_I`) TELLEGEN BREAKING SPECIALIZATION
-- ============================================================================

/-- **Theorem M160.3 (`m160_dual_graph_topology_swap_tellegen_adjoint_specialization`)**:
    Specializing `m160_universal_adjoint_defect_conservation_dichotomy` to voltage coboundary
    on `G_V : CircuitGraph V E` paired with current divergence on `G_I : CircuitGraph V E`
    (e.g., 2-phase switched-capacitor flying-capacitor topology swap):
    1. **Exact Dual-Graph Adjoint Defect**:
       `m160_adjointDefect (coboundary G_V) (divergence G_I) phi i = finSum E (fun e => (coboundary G_V phi e - coboundary G_I phi e) * i e)`,
    2. Whenever `∀ v, divergence G_I i v = 0` (exact KCL on `G_I`!) and `∀ e, v_br e = coboundary G_V phi e`
       (exact KVL on `G_V`!), `dot v_br i = finSum E (fun e => (coboundary G_V phi e - coboundary G_I phi e) * i e)`! -/
theorem m160_dual_graph_topology_swap_tellegen_adjoint_specialization
    {F : Type u} [OrderedField F] {V E : Nat}
    (G_V G_I : CircuitGraph V E) (phi : Fin V → F) (i v_br : Fin E → F) :
    m160_adjointDefect (coboundary G_V) (divergence G_I) phi i =
      finSum E (fun e => (coboundary G_V phi e - coboundary G_I phi e) * i e) ∧
    ((∀ v : Fin V, divergence G_I i v = 0) →
     (∀ e : Fin E, v_br e = coboundary G_V phi e) →
      dot v_br i =
        finSum E (fun e => (coboundary G_V phi e - coboundary G_I phi e) * i e)) := by
  have hDefect :
      m160_adjointDefect (coboundary G_V) (divergence G_I) phi i =
        finSum E (fun e => (coboundary G_V phi e - coboundary G_I phi e) * i e) := by
    unfold m160_adjointDefect
    rw [← discrete_green_gauss G_I phi i, ← dot_sub_left]
    rfl
  constructor
  · exact hDefect
  · intro hKclI hCobV
    have hMeta := (m160_universal_adjoint_defect_conservation_dichotomy
      (coboundary G_V) (divergence G_I) phi i v_br).2 hKclI hCobV
    exact hMeta.1.trans hDefect

-- ============================================================================
-- PUBLIC THEOREM 4: OPEN-BOUNDARY STOKES / APERTURE POYNTING SPECIALIZATION
-- ============================================================================

/-- **Theorem M160.4 (`m160_open_boundary_stokes_poynting_adjoint_specialization`)**:
    Specializing `m160_universal_adjoint_defect_conservation_dichotomy` to discrete
    electromagnetic curl operators `curlOp : (Fin N1 → F) → (Fin N2 → F)` and
    `curlStar : (Fin N2 → F) → (Fin N1 → F)` on an open domain with radiating/receiving
    boundary aperture flux `m160_adjointDefect curlOp curlStar E H`:
    Under Faraday (`∀ f, curlOp E f = -(dB f)`) and Ampère-Maxwell (`∀ e, curlStar H e = J e + dD e`):
    1. **Exact Open-Domain Poynting Identity**:
       `(dot E dD + dot H dB) + dot E J = -(m160_adjointDefect curlOp curlStar E H)`,
    2. **Aperture Dichotomy**: interior Poynting energy conservation
       `(dot E dD + dot H dB) + dot E J = 0` holds **if and only if** the boundary aperture
       Stokes defect `m160_adjointDefect curlOp curlStar E H = 0`! -/
theorem m160_open_boundary_stokes_poynting_adjoint_specialization
    {F : Type u} [OrderedField F] {N1 N2 : Nat}
    (curlOp : (Fin N1 → F) → (Fin N2 → F))
    (curlStar : (Fin N2 → F) → (Fin N1 → F))
    (E J dD : Fin N1 → F) (H dB : Fin N2 → F)
    (h_faraday : ∀ f : Fin N2, curlOp E f = -(dB f))
    (h_ampere  : ∀ e : Fin N1, curlStar H e = J e + dD e) :
    (dot E dD + dot H dB) + dot E J = -(m160_adjointDefect curlOp curlStar E H) ∧
    ((dot E dD + dot H dB) + dot E J = 0 ↔ m160_adjointDefect curlOp curlStar E H = 0) := by
  have hCurlE : dot (curlOp E) H = -(dot H dB) := by
    rw [m160_dot_comm (curlOp E) H]
    unfold dot
    calc finSum N2 (fun f => H f * curlOp E f)
      _ = finSum N2 (fun f => -(H f * dB f)) :=
          finSum_congr (fun f => by rw [h_faraday f, mul_neg])
      _ = -(finSum N2 (fun f => H f * dB f)) := finSum_neg N2 _
  have hCurlStarH : dot E (curlStar H) = dot E J + dot E dD := by
    have hSub : dot E (curlStar H) = dot E (fun e => J e + dD e) := by
      unfold dot
      exact finSum_congr (fun e => by rw [h_ampere e])
    rw [hSub, m160_dot_add_right]
  have hPoynt :
      (dot E dD + dot H dB) + dot E J = -(m160_adjointDefect curlOp curlStar E H) := by
    unfold m160_adjointDefect
    rw [neg_sub, hCurlE, hCurlStarH, sub_eq_add_neg, neg_neg,
        add_comm (dot E J) (dot E dD), add_assoc (dot E dD) (dot E J) (dot H dB),
        add_comm (dot E J) (dot H dB), ← add_assoc]
  have hIff :
      (dot E dD + dot H dB) + dot E J = 0 ↔ m160_adjointDefect curlOp curlStar E H = 0 := by
    constructor
    · intro h0
      exact eq_zero_of_neg_eq_zero (hPoynt.symm.trans h0)
    · intro hD0
      rw [hPoynt, hD0, neg_zero]
  exact ⟨hPoynt, hIff⟩

-- ============================================================================
-- PUBLIC THEOREM 5: UNIVERSAL DISCRETE NOETHER TIME-TRANSLATION LEDGER
-- ============================================================================

/-- **Theorem M160.5 (`m160_universal_noether_time_varying_invariant_ledger`)**:
    For ANY state type `α`, discrete trajectory `s : Nat → α`, and time-indexed functional
    `I : Nat → α → F` whose fixed-parameter step obeys `∀ k, I k (s (k + 1)) - I k (s k) = -(loss k)`:
    1. **Universal `K`-Step Noether Parameter-Jump + Dissipation Ledger**:
       `∀ K : Nat, I K (s K) - I 0 (s 0) = finSum K (fun k => (I (k.1 + 1) (s (k.1 + 1)) - I k.1 (s (k.1 + 1))) - loss k.1)`,
    2. **Lossless (`∀ k, loss k = 0`) Noether Symmetry-Breaking Equivalence**:
       `I K (s K) = I 0 (s 0) ↔ finSum K (fun k => I (k.1 + 1) (s (k.1 + 1)) - I k.1 (s (k.1 + 1))) = 0`,
    3. **Time-Translation Invariance Conservation Corollary**:
       when `∀ k, loss k = 0` AND `∀ k x, I (k + 1) x = I k x`, `∀ K : Nat, I K (s K) = I 0 (s 0)`. -/
theorem m160_universal_noether_time_varying_invariant_ledger
    {F : Type u} [OrderedField F] {α : Type u}
    (I : Nat → α → F) (s : Nat → α) (loss : Nat → F)
    (h_fixed : ∀ k : Nat, I k (s (k + 1)) - I k (s k) = -(loss k)) :
    (∀ K : Nat,
      I K (s K) - I 0 (s 0) =
        finSum K (fun k =>
          (I (k.1 + 1) (s (k.1 + 1)) - I k.1 (s (k.1 + 1))) - loss k.1)) ∧
    ((∀ k : Nat, loss k = 0) →
      ∀ K : Nat,
        I K (s K) - I 0 (s 0) =
          finSum K (fun k => I (k.1 + 1) (s (k.1 + 1)) - I k.1 (s (k.1 + 1))) ∧
        (I K (s K) = I 0 (s 0) ↔
          finSum K (fun k => I (k.1 + 1) (s (k.1 + 1)) - I k.1 (s (k.1 + 1))) = 0)) ∧
    ((∀ k : Nat, loss k = 0) → (∀ (k : Nat) (x : α), I (k + 1) x = I k x) →
      ∀ K : Nat, I K (s K) = I 0 (s 0)) := by
  have hLedger : ∀ K : Nat,
      I K (s K) - I 0 (s 0) =
        finSum K (fun k =>
          (I (k.1 + 1) (s (k.1 + 1)) - I k.1 (s (k.1 + 1))) - loss k.1) := by
    intro K
    induction K with
    | zero =>
      show I 0 (s 0) - I 0 (s 0) = 0
      exact sub_self (I 0 (s 0))
    | succ n ih =>
      have hStep :
          I (n + 1) (s (n + 1)) - I n (s n) =
            (I (n + 1) (s (n + 1)) - I n (s (n + 1))) - loss n := by
        calc I (n + 1) (s (n + 1)) - I n (s n)
          _ = (I (n + 1) (s (n + 1)) - I n (s (n + 1))) +
                (I n (s (n + 1)) - I n (s n)) :=
              (sub_add_sub_cancel (I (n + 1) (s (n + 1))) (I n (s (n + 1))) (I n (s n))).symm
          _ = (I (n + 1) (s (n + 1)) - I n (s (n + 1))) + (-(loss n)) := by rw [h_fixed n]
          _ = (I (n + 1) (s (n + 1)) - I n (s (n + 1))) - loss n :=
              (sub_eq_add_neg _ (loss n)).symm
      show I (n + 1) (s (n + 1)) - I 0 (s 0) =
           finSum n (fun k =>
             (I (k.1 + 1) (s (k.1 + 1)) - I k.1 (s (k.1 + 1))) - loss k.1) +
           ((I (n + 1) (s (n + 1)) - I n (s (n + 1))) - loss n)
      calc I (n + 1) (s (n + 1)) - I 0 (s 0)
        _ = (I (n + 1) (s (n + 1)) - I n (s n)) + (I n (s n) - I 0 (s 0)) :=
            (sub_add_sub_cancel (I (n + 1) (s (n + 1))) (I n (s n)) (I 0 (s 0))).symm
        _ = (I n (s n) - I 0 (s 0)) + (I (n + 1) (s (n + 1)) - I n (s n)) :=
            add_comm _ _
        _ = finSum n (fun k =>
              (I (k.1 + 1) (s (k.1 + 1)) - I k.1 (s (k.1 + 1))) - loss k.1) +
            ((I (n + 1) (s (n + 1)) - I n (s (n + 1))) - loss n) := by
            rw [ih, hStep]
  have hLossless : (∀ k : Nat, loss k = 0) →
      ∀ K : Nat,
        I K (s K) - I 0 (s 0) =
          finSum K (fun k => I (k.1 + 1) (s (k.1 + 1)) - I k.1 (s (k.1 + 1))) ∧
        (I K (s K) = I 0 (s 0) ↔
          finSum K (fun k => I (k.1 + 1) (s (k.1 + 1)) - I k.1 (s (k.1 + 1))) = 0) := by
    intro hL0 K
    have hSimpSum :
        finSum K (fun k =>
          (I (k.1 + 1) (s (k.1 + 1)) - I k.1 (s (k.1 + 1))) - loss k.1) =
        finSum K (fun k => I (k.1 + 1) (s (k.1 + 1)) - I k.1 (s (k.1 + 1))) :=
      finSum_congr (fun k => by rw [hL0 k.1, sub_zero])
    have hDiffEq :
        I K (s K) - I 0 (s 0) =
          finSum K (fun k => I (k.1 + 1) (s (k.1 + 1)) - I k.1 (s (k.1 + 1))) :=
      (hLedger K).trans hSimpSum
    have hIff :
        I K (s K) = I 0 (s 0) ↔
          finSum K (fun k => I (k.1 + 1) (s (k.1 + 1)) - I k.1 (s (k.1 + 1))) = 0 := by
      constructor
      · intro hEq
        rw [← hDiffEq, hEq, sub_self]
      · intro hSum0
        exact sub_eq_zero_iff.mp (hDiffEq.trans hSum0)
    exact ⟨hDiffEq, hIff⟩
  have hTimeInv :
      (∀ k : Nat, loss k = 0) → (∀ (k : Nat) (x : α), I (k + 1) x = I k x) →
        ∀ K : Nat, I K (s K) = I 0 (s 0) := by
    intro hL0 hInv K
    apply (hLossless hL0 K).2.mpr
    calc finSum K (fun k => I (k.1 + 1) (s (k.1 + 1)) - I k.1 (s (k.1 + 1)))
      _ = finSum K (fun _ => (0 : F)) :=
          finSum_congr (fun k => by rw [hInv k.1 (s (k.1 + 1)), sub_self])
      _ = 0 := finSum_zero K
  exact ⟨hLedger, hLossless, hTimeInv⟩

-- ============================================================================
-- PUBLIC THEOREM 6: PARAMETRIC `C(t)` REACTANCE NOETHER SPECIALIZATION
-- ============================================================================

/-- **Theorem M160.6 (`m160_parametric_reactance_noether_specialization`)**:
    Specializing `m160_universal_noether_time_varying_invariant_ledger` to a lossless
    time-modulated LC trajectory `(q, psi) : Nat → F × F` with `C : Nat → F` (`∀ k, 0 < C k`,
    `0 < L`) where each fixed-`C k` LC evolution step conserves energy:
    `I K (q_K, ψ_K) - I 0 (q_0, ψ_0) = finSum K (fun k => (sq (q (k.1 + 1)) * (C k.1 - C (k.1 + 1))) / (2 * (C k.1 * C (k.1 + 1))))`! -/
theorem m160_parametric_reactance_noether_specialization
    {F : Type u} [OrderedField F]
    (C q psi : Nat → F) (L : F)
    (hC : ∀ k : Nat, (0 : F) < C k)
    (h_lc_step : ∀ k : Nat,
      (sq (q (k + 1)) / (2 * C k) + sq (psi (k + 1)) / (2 * L)) -
      (sq (q k) / (2 * C k) + sq (psi k) / (2 * L)) = 0) :
    ∀ K : Nat,
      (sq (q K) / (2 * C K) + sq (psi K) / (2 * L)) -
      (sq (q 0) / (2 * C 0) + sq (psi 0) / (2 * L)) =
        finSum K (fun k =>
          (sq (q (k.1 + 1)) * (C k.1 - C (k.1 + 1))) / (2 * (C k.1 * C (k.1 + 1)))) := by
  let I : Nat → (F × F) → F := fun k st => sq st.1 / (2 * C k) + sq st.2 / (2 * L)
  let s : Nat → (F × F) := fun k => (q k, psi k)
  have hFixed : ∀ k : Nat, I k (s (k + 1)) - I k (s k) = -((0 : F)) := by
    intro k
    rw [neg_zero]
    exact h_lc_step k
  have hLossless :=
    (m160_universal_noether_time_varying_invariant_ledger I s (fun _ => (0 : F)) hFixed).2.1
      (fun _ => rfl)
  intro K
  have hK := (hLossless K).1
  show I K (s K) - I 0 (s 0) =
       finSum K (fun k =>
         (sq (q (k.1 + 1)) * (C k.1 - C (k.1 + 1))) / (2 * (C k.1 * C (k.1 + 1))))
  rw [hK]
  apply finSum_congr
  intro k
  show (sq (q (k.1 + 1)) / (2 * C (k.1 + 1)) + sq (psi (k.1 + 1)) / (2 * L)) -
       (sq (q (k.1 + 1)) / (2 * C k.1) + sq (psi (k.1 + 1)) / (2 * L)) =
       (sq (q (k.1 + 1)) * (C k.1 - C (k.1 + 1))) / (2 * (C k.1 * C (k.1 + 1)))
  calc (sq (q (k.1 + 1)) / (2 * C (k.1 + 1)) + sq (psi (k.1 + 1)) / (2 * L)) -
       (sq (q (k.1 + 1)) / (2 * C k.1) + sq (psi (k.1 + 1)) / (2 * L))
    _ = (sq (q (k.1 + 1)) / (2 * C (k.1 + 1)) - sq (q (k.1 + 1)) / (2 * C k.1)) +
        (sq (psi (k.1 + 1)) / (2 * L) - sq (psi (k.1 + 1)) / (2 * L)) := by
        rw [sub_add_sub_comm]
    _ = sq (q (k.1 + 1)) / (2 * C (k.1 + 1)) - sq (q (k.1 + 1)) / (2 * C k.1) := by
        rw [sub_self, add_zero]
    _ = (sq (q (k.1 + 1)) * (C k.1 - C (k.1 + 1))) / (2 * (C k.1 * C (k.1 + 1))) :=
        m160_energy_step_diff (q (k.1 + 1)) (C k.1) (C (k.1 + 1))
          (ne_of_gt (hC k.1)) (ne_of_gt (hC (k.1 + 1)))

-- ============================================================================
-- PUBLIC THEOREM 7: PARALLEL-TRANSPORT GAUGE-HOLONOMY CHAIN PRODUCT FORMULA
-- ============================================================================

/-- **Theorem M160.7 (`m160_parallel_transport_chain_product_formula`)**:
    Along any `N`-step gauge-weighted link chain `r : Nat → F` where nodal conservation
    weights `w : Nat → F` obey parallel transport `∀ k, w (k + 1) = r k * w k`:
    1. **Exact Path-Product Formula**: `∀ N : Nat, w N = m160_holonomyProd r N * w 0`,
    2. **Non-Singular Gauge Zero/Nonzero Dichotomy**: if `∀ k, r k ≠ 0`, then
       `∀ N, m160_holonomyProd r N ≠ 0` and `∀ k, (w k = 0 ↔ w 0 = 0)`. -/
theorem m160_parallel_transport_chain_product_formula
    {F : Type u} [OrderedField F]
    (r w : Nat → F)
    (h_transport : ∀ k : Nat, w (k + 1) = r k * w k) :
    (∀ N : Nat, w N = m160_holonomyProd r N * w 0) ∧
    ((∀ k : Nat, r k ≠ 0) →
      (∀ N : Nat, m160_holonomyProd r N ≠ 0) ∧
      (∀ k : Nat, w k = 0 ↔ w 0 = 0)) := by
  have hProd : ∀ N : Nat, w N = m160_holonomyProd r N * w 0 := by
    intro N
    induction N with
    | zero =>
      show w 0 = 1 * w 0
      exact (one_mul (w 0)).symm
    | succ k ih =>
      show w (k + 1) = (r k * m160_holonomyProd r k) * w 0
      rw [h_transport k, ih, mul_assoc (r k) (m160_holonomyProd r k) (w 0)]
  have hNonSing : (∀ k : Nat, r k ≠ 0) →
      (∀ N : Nat, m160_holonomyProd r N ≠ 0) ∧
      (∀ k : Nat, w k = 0 ↔ w 0 = 0) := by
    intro hrNe
    have hHolNe : ∀ N : Nat, m160_holonomyProd r N ≠ 0 := by
      intro N
      induction N with
      | zero => exact m160_one_ne_zero
      | succ k ih => exact mul_ne_zero (hrNe k) ih
    have hZeroIff : ∀ k : Nat, w k = 0 ↔ w 0 = 0 := by
      intro k
      rw [hProd k]
      constructor
      · intro hwk0
        exact m160_eq_zero_of_mul_left (hHolNe k) hwk0
      · intro hw0
        rw [hw0, mul_zero]
    exact ⟨hHolNe, hZeroIff⟩
  exact ⟨hProd, hNonSing⟩

-- ============================================================================
-- PUBLIC THEOREM 8: ARBITRARY `N`-CYCLE GAUGE-HOLONOMY OBSTRUCTION THEOREM
-- ============================================================================

/-- **Theorem M160.8 (`m160_arbitrary_n_cycle_holonomy_linear_conservation_iff`)**:
    **Universal Arbitrary `N`-Cycle Gauge-Holonomy Linear-Conservation Obstruction**:
    For ANY cycle length `N : Nat` and link multipliers `r : Nat → F`:
    1. Every closed-cycle parallel-transported weight `w : Nat → F` (`∀ k, w (k + 1) = r k * w k`,
       `w N = w 0`) satisfies `(m160_holonomyProd r N - 1) * w 0 = 0`,
    2. **Total Conservation Destruction under Frustrated Holonomy (`Π_{k<N} r_k ≠ 1`)**:
       whenever `m160_holonomyProd r N ≠ 1`, EVERY closed-cycle parallel-transported weight
       vanishes identically at ALL nodes (`∀ k : Nat, w k = 0`, so `(∃ k, k < N ∧ w k ≠ 0) → False`)!
    3. **Exact Constructive Existence Iff**: a non-trivial conserved linear invariant (`w 0 ≠ 0`)
       exists around the closed `N`-cycle **if and only if** `m160_holonomyProd r N = 1`! -/
theorem m160_arbitrary_n_cycle_holonomy_linear_conservation_iff
    {F : Type u} [OrderedField F]
    (r : Nat → F) (N : Nat) :
    (∀ w : Nat → F,
      (∀ k : Nat, w (k + 1) = r k * w k) → w N = w 0 →
        (m160_holonomyProd r N - 1) * w 0 = 0 ∧
        (m160_holonomyProd r N ≠ 1 →
          (∀ k : Nat, w k = 0) ∧ ((∃ k : Nat, k < N ∧ w k ≠ 0) → False))) ∧
    ((∃ w : Nat → F,
        (∀ k : Nat, w (k + 1) = r k * w k) ∧ w N = w 0 ∧ w 0 ≠ 0) ↔
      m160_holonomyProd r N = 1) := by
  have hForAllW :
      ∀ w : Nat → F,
        (∀ k : Nat, w (k + 1) = r k * w k) → w N = w 0 →
          (m160_holonomyProd r N - 1) * w 0 = 0 ∧
          (m160_holonomyProd r N ≠ 1 →
            (∀ k : Nat, w k = 0) ∧ ((∃ k : Nat, k < N ∧ w k ≠ 0) → False)) := by
    intro w hTrans hClose
    have hChain := (m160_parallel_transport_chain_product_formula r w hTrans).1
    have hDefect0 : (m160_holonomyProd r N - 1) * w 0 = 0 := by
      rw [sub_mul, one_mul, ← hChain N, hClose, sub_self]
    have hDestroy :
        m160_holonomyProd r N ≠ 1 →
          (∀ k : Nat, w k = 0) ∧ ((∃ k : Nat, k < N ∧ w k ≠ 0) → False) := by
      intro hHolNe1
      have hSubNe0 : m160_holonomyProd r N - 1 ≠ 0 :=
        fun h0 => hHolNe1 (sub_eq_zero_iff.mp h0)
      have hw0 : w 0 = 0 := m160_eq_zero_of_mul_left hSubNe0 hDefect0
      have hAll0 : ∀ k : Nat, w k = 0 := by
        intro k
        rw [hChain k, hw0, mul_zero]
      have hNoNonzero : (∃ k : Nat, k < N ∧ w k ≠ 0) → False := by
        intro hex
        cases hex with
        | intro k hk => exact hk.2 (hAll0 k)
      exact ⟨hAll0, hNoNonzero⟩
    exact ⟨hDefect0, hDestroy⟩
  have hExistsIff :
      (∃ w : Nat → F,
        (∀ k : Nat, w (k + 1) = r k * w k) ∧ w N = w 0 ∧ w 0 ≠ 0) ↔
      m160_holonomyProd r N = 1 := by
    constructor
    · intro hex
      cases hex with
      | intro w hw =>
        have hDef := (hForAllW w hw.1 hw.2.1).1
        have hSub0 : m160_holonomyProd r N - 1 = 0 :=
          m160_eq_zero_of_mul_right hw.2.2 hDef
        exact sub_eq_zero_iff.mp hSub0
    · intro hHol1
      let w_wit : Nat → F := fun k => m160_holonomyProd r k
      have hWitStep : ∀ k : Nat, w_wit (k + 1) = r k * w_wit k := fun _ => rfl
      have hWitClose : w_wit N = w_wit 0 := hHol1
      have hWitNe0 : w_wit 0 ≠ 0 := m160_one_ne_zero
      exact ⟨w_wit, hWitStep, hWitClose, hWitNe0⟩
  exact ⟨hForAllW, hExistsIff⟩

-- ============================================================================
-- PUBLIC THEOREM 9: UNIFORM ACTIVE/ATTENUATING `N`-RING HOLONOMY OBSTRUCTION
-- ============================================================================

/-- **Theorem M160.9 (`m160_uniform_gain_ring_holonomy_obstruction`)**:
    For a uniform `N`-stage ring with constant per-stage gain/attenuation `g` (`r k = g`):
    1. `∀ N : Nat, m160_holonomyProd (fun _ => g) N = m160_powF g N`,
    2. For any non-empty cycle `N = Nat.succ n` (`N ≥ 1`) with `(0 : F) < g`:
       `m160_powF g (Nat.succ n) = 1 ↔ g = 1`,
    3. Hence whenever `0 < g` and `g ≠ 1`, every closed `Nat.succ n`-cycle invariant `w`
       collapses identically to zero (`∀ k : Nat, w k = 0`)! -/
theorem m160_uniform_gain_ring_holonomy_obstruction
    {F : Type u} [OrderedField F]
    {g : F} (hg : (0 : F) < g) (n : Nat) :
    (∀ N : Nat, m160_holonomyProd (fun _ => g) N = m160_powF g N) ∧
    (m160_powF g (Nat.succ n) = 1 ↔ g = 1) ∧
    (g ≠ 1 → ∀ w : Nat → F,
      (∀ k : Nat, w (k + 1) = g * w k) → w (Nat.succ n) = w 0 →
        ∀ k : Nat, w k = 0) := by
  have hHolPow : ∀ N : Nat, m160_holonomyProd (fun _ => g) N = m160_powF g N := by
    intro N
    induction N with
    | zero => rfl
    | succ k ih =>
      show g * m160_holonomyProd (fun _ => g) k = g * m160_powF g k
      rw [ih]
  have hPow1Iff : m160_powF g (Nat.succ n) = 1 ↔ g = 1 := by
    constructor
    · intro hPow1
      cases OrderedField.lt_trichotomy g 1 with
      | inl hlt1 =>
        have hLt : m160_powF g (Nat.succ n) < 1 := m160_powF_lt_one hg hlt1 n
        rw [hPow1] at hLt
        exact False.elim (OrderedField.lt_irrefl (1 : F) hLt)
      | inr hrest =>
        cases hrest with
        | inl heq1 => exact heq1
        | inr hgt1 =>
          have hGt : (1 : F) < m160_powF g (Nat.succ n) := m160_powF_gt_one hgt1 n
          rw [hPow1] at hGt
          exact False.elim (OrderedField.lt_irrefl (1 : F) hGt)
    · intro hg1
      rw [hg1]
      exact m160_powF_one (Nat.succ n)
  have hCollapse :
      g ≠ 1 → ∀ w : Nat → F,
        (∀ k : Nat, w (k + 1) = g * w k) → w (Nat.succ n) = w 0 →
          ∀ k : Nat, w k = 0 := by
    intro hgNe1 w hStep hClose
    have hHolNe1 : m160_holonomyProd (fun _ => g) (Nat.succ n) ≠ 1 := by
      rw [hHolPow (Nat.succ n)]
      intro h1
      exact hgNe1 (hPow1Iff.mp h1)
    exact ((m160_arbitrary_n_cycle_holonomy_linear_conservation_iff
      (fun _ => g) (Nat.succ n)).1 w hStep hClose).2 hHolNe1 |>.1
  exact ⟨hHolPow, hPow1Iff, hCollapse⟩

-- ============================================================================
-- PUBLIC THEOREM 10: `2×2` SKEW-ASYMMETRY (`b - c`) FOURFOLD BREAKING TRIAD
-- ============================================================================

/-- **Theorem M160.10 (`m160_skew_asymmetry_fourfold_conservation_breaking_unification`)**:
    For ANY `2×2` constitutive / dynamical matrix `[[a, b], [c, d]]` over `OrderedField F`:
    1. **Zero-Power Skew Invisibility**: instantaneous quadratic dissipation
       `a x² + (b x y + c y x) + d y² = a x² + (b + c) x y + d y²` depends ONLY on `b + c`
       (and vanishes identically for pure skew gyrator/Hall coupling `a = 0, d = 0, c = -b`),
    2. **Closed-Rectangle Non-Conservative Cycle Work**:
       `m160_rectCycleWork a b c d x0 y0 dx dy = (c - b) * (dx * dy)` (for `dx ≠ 0, dy ≠ 0`,
       conservative `= 0 ↔ b = c`),
    3. **Admittance Asymmetry & Non-Reciprocal Dimer Momentum Anomaly**:
       `(c ≠ 0 → b / c - 1 = (b - c) / c)` and total 2-body dimer momentum step
       `(dt * (-(k0 * (x1 - x2)) + b * (x2 - x1))) + (dt * (-(k0 * (x2 - x1)) - c * (x2 - x1))) = dt * ((b - c) * (x2 - x1))`,
    4. **Characteristic Discriminant & Passive RC-Hall Real-Spectrum Breaking**:
       `sq (a + d) - 4 * (a * d - b * c) = sq (a - d) + 4 * (b * c)`, which is `≥ 0` whenever
       `b = c` (Onsager real spectrum), yet strictly negative `-(4 * sq b) < 0` when `a = d, c = -b, b ≠ 0`! -/
theorem m160_skew_asymmetry_fourfold_conservation_breaking_unification
    {F : Type u} [OrderedField F]
    (a b c d x y x0 y0 dx dy dt k0 x1 x2 : F) :
    (a * sq x + (b * (x * y) + c * (y * x)) + d * sq y =
      a * sq x + (b + c) * (x * y) + d * sq y ∧
     (0 : F) * sq x + (b * (x * y) + (-b) * (y * x)) + (0 : F) * sq y = 0) ∧
    (m160_rectCycleWork a b c d x0 y0 dx dy = (c - b) * (dx * dy) ∧
     (dx ≠ 0 → dy ≠ 0 → (m160_rectCycleWork a b c d x0 y0 dx dy = 0 ↔ b = c))) ∧
    ((c ≠ 0 → b / c - 1 = (b - c) / c) ∧
     (dt * (-(k0 * (x1 - x2)) + b * (x2 - x1))) +
     (dt * (-(k0 * (x2 - x1)) - c * (x2 - x1))) = dt * ((b - c) * (x2 - x1))) ∧
    (sq (a + d) - 4 * (a * d - b * c) = sq (a - d) + 4 * (b * c) ∧
     (b = c → (0 : F) ≤ sq (a + d) - 4 * (a * d - b * c)) ∧
     (a = d → c = -b → b ≠ 0 → sq (a + d) - 4 * (a * d - b * c) < 0)) := by
  have hQuad :
      a * sq x + (b * (x * y) + c * (y * x)) + d * sq y =
        a * sq x + (b + c) * (x * y) + d * sq y := by
    rw [mul_comm y x, ← add_mul b c (x * y)]
  have hPureSkew0 :
      (0 : F) * sq x + (b * (x * y) + (-b) * (y * x)) + (0 : F) * sq y = 0 := by
    rw [zero_mul, zero_mul, zero_add, add_zero, mul_comm y x, ← add_mul b (-b) (x * y),
        add_neg_cancel, zero_mul]
  have hRect : m160_rectCycleWork a b c d x0 y0 dx dy = (c - b) * (dx * dy) := by
    unfold m160_rectCycleWork
    let Ax : F := a * (x0 + dx / 2)
    let Dy : F := d * (y0 + dy / 2)
    have hPairX : (Ax + b * y0) * dx + (Ax + b * (y0 + dy)) * (-dx) = -(b * (dx * dy)) := by
      calc (Ax + b * y0) * dx + (Ax + b * (y0 + dy)) * (-dx)
        _ = ((Ax + b * y0) - (Ax + b * (y0 + dy))) * dx := by
            rw [mul_neg, ← sub_eq_add_neg, ← sub_mul]
        _ = (b * y0 - b * (y0 + dy)) * dx := by
            rw [m160_add_sub_add_left Ax (b * y0) (b * (y0 + dy))]
        _ = (-(b * dy)) * dx := by
            rw [mul_add b y0 dy, sub_eq_add_neg (b * y0) (b * y0 + b * dy),
                neg_add (b * y0) (b * dy), ← add_assoc (b * y0) (-(b * y0)) (-(b * dy)),
                add_neg_cancel (b * y0), zero_add]
        _ = -(b * (dx * dy)) := by
            rw [neg_mul, mul_assoc b dy dx, mul_comm dy dx]
    have hPairY : (c * (x0 + dx) + Dy) * dy + (c * x0 + Dy) * (-dy) = c * (dx * dy) := by
      calc (c * (x0 + dx) + Dy) * dy + (c * x0 + Dy) * (-dy)
        _ = ((Dy + c * (x0 + dx)) - (Dy + c * x0)) * dy := by
            rw [mul_neg, ← sub_eq_add_neg, ← sub_mul,
                add_comm (c * (x0 + dx)) Dy, add_comm (c * x0) Dy]
        _ = (c * (x0 + dx) - c * x0) * dy := by
            rw [m160_add_sub_add_left Dy (c * (x0 + dx)) (c * x0)]
        _ = (c * dx) * dy := by
            rw [mul_add c x0 dx, add_comm (c * x0) (c * dx), add_sub_cancel]
        _ = c * (dx * dy) := mul_assoc c dx dy
    calc ((Ax + b * y0) * dx + (c * (x0 + dx) + Dy) * dy) +
         ((Ax + b * (y0 + dy)) * (-dx) + (c * x0 + Dy) * (-dy))
      _ = ((Ax + b * y0) * dx + (Ax + b * (y0 + dy)) * (-dx)) +
          ((c * (x0 + dx) + Dy) * dy + (c * x0 + Dy) * (-dy)) :=
          add_add_add_comm _ _ _ _
      _ = (-(b * (dx * dy))) + c * (dx * dy) := by rw [hPairX, hPairY]
      _ = (c - b) * (dx * dy) := by
          rw [add_comm, ← sub_eq_add_neg, ← sub_mul]
  have hRectIff : dx ≠ 0 → dy ≠ 0 →
      (m160_rectCycleWork a b c d x0 y0 dx dy = 0 ↔ b = c) := by
    intro hdx hdy
    rw [hRect]
    have hdxy : dx * dy ≠ 0 := mul_ne_zero hdx hdy
    constructor
    · intro h0
      exact (sub_eq_zero_iff.mp (m160_eq_zero_of_mul_right hdxy h0)).symm
    · intro hbc
      rw [hbc, sub_self, zero_mul]
  have hRatio : c ≠ 0 → b / c - 1 = (b - c) / c := by
    intro hc
    rw [← m160_div_self hc, ← m160_sub_div]
  have hMom :
      (dt * (-(k0 * (x1 - x2)) + b * (x2 - x1))) +
      (dt * (-(k0 * (x2 - x1)) - c * (x2 - x1))) = dt * ((b - c) * (x2 - x1)) := by
    rw [← mul_add]
    have hRecipCancel : (-(k0 * (x1 - x2))) + (-(k0 * (x2 - x1))) = 0 := by
      rw [← neg_sub x2 x1, mul_neg k0 (x2 - x1), neg_neg, add_neg_cancel]
    have hInner :
        (-(k0 * (x1 - x2)) + b * (x2 - x1)) + (-(k0 * (x2 - x1)) - c * (x2 - x1)) =
          (b - c) * (x2 - x1) := by
      calc (-(k0 * (x1 - x2)) + b * (x2 - x1)) + (-(k0 * (x2 - x1)) - c * (x2 - x1))
        _ = ((-(k0 * (x1 - x2))) + (-(k0 * (x2 - x1)))) +
            (b * (x2 - x1) + (-(c * (x2 - x1)))) := by
            rw [sub_eq_add_neg (-(k0 * (x2 - x1))) (c * (x2 - x1)), add_add_add_comm]
        _ = (b - c) * (x2 - x1) := by
            rw [hRecipCancel, zero_add, ← sub_eq_add_neg, ← sub_mul]
    rw [hInner]
  have hDisc : sq (a + d) - 4 * (a * d - b * c) = sq (a - d) + 4 * (b * c) := by
    have hSqDiff : sq (a + d) - sq (a - d) = 4 * (a * d) := by
      rw [← m160_diff_sq (a + d) (a - d)]
      have hSub : (a + d) - (a - d) = 2 * d := by
        calc (a + d) - (a - d)
          _ = (a - a) + (d - (-d)) := by
              rw [sub_eq_add_neg a d, ← sub_add_sub_comm a a d (-d)]
          _ = 2 * d := by
              rw [sub_self, zero_add, sub_eq_add_neg d (-d), neg_neg, ← m160_two_mul d]
      have hAdd : (a + d) + (a - d) = 2 * a := by
        calc (a + d) + (a - d)
          _ = (a + a) + (d + (-d)) := by
              rw [sub_eq_add_neg a d, add_add_add_comm]
          _ = 2 * a := by rw [add_neg_cancel, add_zero, ← m160_two_mul a]
      rw [hSub, hAdd, mul_mul_mul_comm 2 d 2 a, m160_two_mul_two, mul_comm d a]
    have hSqPlus : sq (a + d) = sq (a - d) + 4 * (a * d) := by
      rw [← hSqDiff, add_comm (sq (a - d)) _, sub_add_cancel]
    calc sq (a + d) - 4 * (a * d - b * c)
      _ = (sq (a - d) + 4 * (a * d)) - (4 * (a * d) - 4 * (b * c)) := by
          rw [hSqPlus, mul_sub 4 (a * d) (b * c)]
      _ = sq (a - d) + (4 * (a * d) + (4 * (b * c) - 4 * (a * d))) := by
          rw [sub_eq_add_neg (sq (a - d) + 4 * (a * d)) _, neg_sub, add_assoc]
      _ = sq (a - d) + 4 * (b * c) := by
          rw [add_comm (4 * (a * d)) (4 * (b * c) - 4 * (a * d)), sub_add_cancel]
  have hDiscRecip : b = c → (0 : F) ≤ sq (a + d) - 4 * (a * d - b * c) := by
    intro hbc
    rw [hDisc, ← hbc]
    exact add_nonneg (sq_nonneg (a - d))
      (mul_nonneg (le_of_lt four_pos) (sq_nonneg b))
  have hDiscHall :
      a = d → c = -b → b ≠ 0 → sq (a + d) - 4 * (a * d - b * c) < 0 := by
    intro had hcb hbNe
    rw [hDisc, had, hcb, sub_self]
    have hSq0 : sq (0 : F) = 0 := mul_zero 0
    rw [hSq0, zero_add, mul_neg b b]
    show 4 * (-(sq b)) < 0
    rw [mul_neg]
    have hPos : (0 : F) < 4 * sq b := OrderedField.mul_pos four_pos (sq_pos_of_ne_zero hbNe)
    have hm := OrderedField.add_lt_add_left hPos (-(4 * sq b))
    rw [add_zero, neg_add_cancel] at hm
    exact hm
  exact ⟨⟨hQuad, hPureSkew0⟩, ⟨hRect, hRectIff⟩, ⟨hRatio, hMom⟩,
    ⟨hDisc, hDiscRecip, hDiscHall⟩⟩

-- ============================================================================
-- PUBLIC THEOREM 11: SYMPLECTIC DETERMINANT & SCATTERING UNITARITY BREAKING
-- ============================================================================

/-- **Theorem M160.11 (`m160_symplectic_determinant_and_scattering_unitarity_breaking`)**:
    1. **Exact `2×2` Symplectic Wronskian Scaling**:
       `(A u_q + B u_p)(C v_q + D v_p) - (C u_q + D u_p)(A v_q + B v_p) = (A D - B C)(u_q v_p - u_p v_q)`,
       so phase-space area is conserved on non-collinear states (`u_q v_p - u_p v_q ≠ 0`)
       **if and only if** `A D - B C = 1`,
    2. **Gyrator Anti-Symplectic Reversal**: `T_gyr = [[0, r], [1/r, 0]]` (`r ≠ 0`) has
       `det T_gyr = 0 * 0 - r * (1 / r) = -1 ≠ 1`,
    3. **Unilateral Active Amplifier Scattering Unitarity Breaking**: for `b1 = 0`,
       `b2 = g_fwd * a1` at incident `(a1, 0)`, `(b1² + b2²) - (a1² + 0²) = (g_fwd² - 1) * a1²`
       (`> 0` whenever `1 < g_fwd` and `a1 ≠ 0`). -/
theorem m160_symplectic_determinant_and_scattering_unitarity_breaking
    {F : Type u} [OrderedField F]
    (A B C D uq up vq vp r g_fwd a1 : F) :
    ((A * uq + B * up) * (C * vq + D * vp) -
     (C * uq + D * up) * (A * vq + B * vp) =
       (A * D - B * C) * (uq * vp - up * vq)) ∧
    (uq * vp - up * vq ≠ 0 →
      ((A * uq + B * up) * (C * vq + D * vp) -
       (C * uq + D * up) * (A * vq + B * vp) = uq * vp - up * vq ↔
        A * D - B * C = 1)) ∧
    (r ≠ 0 → (0 : F) * 0 - r * ((1 : F) / r) = -(1 : F) ∧ -(1 : F) ≠ 1) ∧
    ((sq (0 : F) + sq (g_fwd * a1)) - (sq a1 + sq (0 : F)) = (sq g_fwd - 1) * sq a1 ∧
     ((1 : F) < g_fwd → a1 ≠ 0 →
       (0 : F) < (sq (0 : F) + sq (g_fwd * a1)) - (sq a1 + sq (0 : F)))) := by
  have hExpand : ∀ (p1 p2 q1 q2 : F),
      (p1 * uq + p2 * up) * (q1 * vq + q2 * vp) =
        ((p1 * q1) * (uq * vq) + (p2 * q2) * (up * vp)) +
        ((p1 * q2) * (uq * vp) + (p2 * q1) * (up * vq)) := by
    intro p1 p2 q1 q2
    calc (p1 * uq + p2 * up) * (q1 * vq + q2 * vp)
      _ = ((p1 * uq) * (q1 * vq) + (p1 * uq) * (q2 * vp)) +
          ((p2 * up) * (q1 * vq) + (p2 * up) * (q2 * vp)) := by
          rw [add_mul, mul_add, mul_add]
      _ = ((p1 * q1) * (uq * vq) + (p1 * q2) * (uq * vp)) +
          ((p2 * q1) * (up * vq) + (p2 * q2) * (up * vp)) := by
          rw [mul_mul_mul_comm p1 uq q1 vq, mul_mul_mul_comm p1 uq q2 vp,
              mul_mul_mul_comm p2 up q1 vq, mul_mul_mul_comm p2 up q2 vp]
      _ = ((p1 * q1) * (uq * vq) + (p1 * q2) * (uq * vp)) +
          ((p2 * q2) * (up * vp) + (p2 * q1) * (up * vq)) := by
          rw [add_comm ((p2 * q1) * (up * vq)) ((p2 * q2) * (up * vp))]
      _ = ((p1 * q1) * (uq * vq) + (p2 * q2) * (up * vp)) +
          ((p1 * q2) * (uq * vp) + (p2 * q1) * (up * vq)) :=
          add_add_add_comm _ _ _ _
  have hWronsk :
      (A * uq + B * up) * (C * vq + D * vp) -
      (C * uq + D * up) * (A * vq + B * vp) =
        (A * D - B * C) * (uq * vp - up * vq) := by
    rw [hExpand A B C D, hExpand C D A B, mul_comm C A, mul_comm D B,
        m160_add_sub_add_left ((A * C) * (uq * vq) + (B * D) * (up * vp))]
    calc ((A * D) * (uq * vp) + (B * C) * (up * vq)) -
         ((C * B) * (uq * vp) + (D * A) * (up * vq))
      _ = ((A * D) * (uq * vp) - (B * C) * (uq * vp)) +
          ((B * C) * (up * vq) - (A * D) * (up * vq)) := by
          rw [mul_comm C B, mul_comm D A, ← sub_add_sub_comm]
      _ = (A * D - B * C) * (uq * vp) - (A * D - B * C) * (up * vq) := by
          rw [← sub_mul (A * D) (B * C) (uq * vp),
              ← neg_sub ((A * D) * (up * vq)) ((B * C) * (up * vq)),
              ← sub_mul (A * D) (B * C) (up * vq), ← sub_eq_add_neg]
      _ = (A * D - B * C) * (uq * vp - up * vq) := (mul_sub _ _ _).symm
  have hDetIff : uq * vp - up * vq ≠ 0 →
      ((A * uq + B * up) * (C * vq + D * vp) -
       (C * uq + D * up) * (A * vq + B * vp) = uq * vp - up * vq ↔
        A * D - B * C = 1) := by
    intro hWne
    rw [hWronsk]
    constructor
    · intro hEq
      apply eq_of_mul_right_cancel hWne
      rw [hEq, one_mul]
    · intro hDet1
      rw [hDet1, one_mul]
  have hGyr : r ≠ 0 → (0 : F) * 0 - r * ((1 : F) / r) = -(1 : F) ∧ -(1 : F) ≠ 1 := by
    intro hr
    have hVal : (0 : F) * 0 - r * ((1 : F) / r) = -(1 : F) := by
      rw [mul_zero, mul_div_cancel_left (1 : F) hr, sub_eq_add_neg 0 1, zero_add]
    have hNeg1Lt0 : -(1 : F) < 0 := by
      have hm := OrderedField.add_lt_add_left m160_zero_lt_one (-(1 : F))
      rw [add_zero, neg_add_cancel] at hm
      exact hm
    have hNeg1Ne1 : -(1 : F) ≠ 1 :=
      (ne_of_gt (OrderedField.lt_trans hNeg1Lt0 m160_zero_lt_one)).symm
    exact ⟨hVal, hNeg1Ne1⟩
  have hScatEq :
      (sq (0 : F) + sq (g_fwd * a1)) - (sq a1 + sq (0 : F)) = (sq g_fwd - 1) * sq a1 := by
    have h0sq : sq (0 : F) = 0 := mul_zero 0
    have hMulSq : sq (g_fwd * a1) = sq g_fwd * sq a1 :=
      mul_mul_mul_comm g_fwd a1 g_fwd a1
    rw [h0sq, zero_add, add_zero, hMulSq, sub_mul, one_mul]
  have hScatPos : (1 : F) < g_fwd → a1 ≠ 0 →
      (0 : F) < (sq (0 : F) + sq (g_fwd * a1)) - (sq a1 + sq (0 : F)) := by
    intro hg1 ha1
    have hDiff1 : sq g_fwd - 1 = (g_fwd - 1) * (g_fwd + 1) := by
      apply Eq.symm
      calc (g_fwd - 1) * (g_fwd + 1)
        _ = sq g_fwd - sq (1 : F) := m160_diff_sq g_fwd 1
        _ = sq g_fwd - 1 := by
            have h1sq : sq (1 : F) = 1 := mul_one 1
            rw [h1sq]
    rw [hScatEq, hDiff1]
    have hg0 : (0 : F) < g_fwd := OrderedField.lt_trans m160_zero_lt_one hg1
    exact OrderedField.mul_pos
      (OrderedField.mul_pos (sub_pos_of_lt hg1) (add_pos hg0 m160_zero_lt_one))
      (sq_pos_of_ne_zero ha1)
  exact ⟨hWronsk, hDetIff, hGyr, ⟨hScatEq, hScatPos⟩⟩

-- ============================================================================
-- PUBLIC THEOREM 12: HALL GROUNDED-CAPACITOR NORM ROTATION & SIGN REVERSAL
-- ============================================================================

/-- **Theorem M160.12 (`m160_hall_grounded_capacitor_norm_rotation_monotonicity_breaking`)**:
    In a 2-node grounded Hall-capacitor step `v1' = α v1 - β v2`, `v2' = β v1 + α v2`:
    1. **Exact Euclidean Energy Scaling**:
       `sq (α v1 - β v2) + sq (β v1 + α v2) = (sq α + sq β) * (sq v1 + sq v2)`,
    2. **Passive Polarity Reversal Without Inductance**: whenever `sq α + sq β = 1` (lossless
       Hall rotation), `α < 0`, and initial state is `(v1, 0)` with `0 < v1`, total stored
       electrostatic energy obeys `sq v1' + sq v2' = sq v1` while node-1 voltage **strictly
       reverses sign** (`v1' = α v1 < 0 < v1`), breaking grounded-RC overdamped positivity! -/
theorem m160_hall_grounded_capacitor_norm_rotation_monotonicity_breaking
    {F : Type u} [OrderedField F]
    (alpha beta v1 v2 : F) :
    sq (alpha * v1 - beta * v2) + sq (beta * v1 + alpha * v2) =
      (sq alpha + sq beta) * (sq v1 + sq v2) ∧
    (sq alpha + sq beta = 1 → alpha < 0 → (0 : F) < v1 →
      sq (alpha * v1 - beta * 0) + sq (beta * v1 + alpha * 0) = sq v1 ∧
      alpha * v1 - beta * 0 < 0) := by
  have hNormGen : ∀ (u1 u2 : F),
      sq (alpha * u1 - beta * u2) + sq (beta * u1 + alpha * u2) =
        (sq alpha + sq beta) * (sq u1 + sq u2) := by
    intro u1 u2
    unfold sq
    let A1 : F := (alpha * alpha) * (u1 * u1)
    let B2 : F := (beta * beta) * (u2 * u2)
    let B1 : F := (beta * beta) * (u1 * u1)
    let A2 : F := (alpha * alpha) * (u2 * u2)
    let Cr : F := (alpha * beta) * (u1 * u2)
    have hT1 : (alpha * u1 - beta * u2) * (alpha * u1 - beta * u2) = (A1 + B2) - (Cr + Cr) := by
      calc (alpha * u1 - beta * u2) * (alpha * u1 - beta * u2)
        _ = ((alpha * u1) * (alpha * u1) - (beta * u2) * (alpha * u1)) -
            ((alpha * u1) * (beta * u2) - (beta * u2) * (beta * u2)) := by
            rw [mul_sub, sub_mul, sub_mul]
        _ = (A1 - Cr) + (B2 - Cr) := by
            rw [mul_mul_mul_comm alpha u1 alpha u1,
                mul_mul_mul_comm beta u2 alpha u1, mul_comm beta alpha, mul_comm u2 u1,
                mul_mul_mul_comm alpha u1 beta u2,
                mul_mul_mul_comm beta u2 beta u2,
                sub_eq_add_neg (A1 - Cr) (Cr - B2), neg_sub]
        _ = (A1 + B2) - (Cr + Cr) := sub_add_sub_comm A1 Cr B2 Cr
    have hT2 : (beta * u1 + alpha * u2) * (beta * u1 + alpha * u2) = (B1 + A2) + (Cr + Cr) := by
      calc (beta * u1 + alpha * u2) * (beta * u1 + alpha * u2)
        _ = ((beta * u1) * (beta * u1) + (alpha * u2) * (beta * u1)) +
            ((beta * u1) * (alpha * u2) + (alpha * u2) * (alpha * u2)) := by
            rw [mul_add, add_mul, add_mul]
        _ = (B1 + Cr) + (Cr + A2) := by
            rw [mul_mul_mul_comm beta u1 beta u1,
                mul_mul_mul_comm alpha u2 beta u1, mul_comm u2 u1,
                mul_mul_mul_comm beta u1 alpha u2, mul_comm beta alpha,
                mul_mul_mul_comm alpha u2 alpha u2]
        _ = (B1 + Cr) + (A2 + Cr) := by rw [add_comm Cr A2]
        _ = (B1 + A2) + (Cr + Cr) := add_add_add_comm B1 Cr A2 Cr
    rw [hT1, hT2]
    have hCancelCr : ((A1 + B2) - (Cr + Cr)) + ((B1 + A2) + (Cr + Cr)) = (A1 + B2) + (B1 + A2) := by
      rw [add_comm (B1 + A2) (Cr + Cr), ← add_assoc ((A1 + B2) - (Cr + Cr)) (Cr + Cr) (B1 + A2),
          sub_add_cancel]
    rw [hCancelCr]
    calc (A1 + B2) + (B1 + A2)
      _ = (A1 + B1) + (B2 + A2) := add_add_add_comm A1 B2 B1 A2
      _ = (A1 + B1) + (A2 + B2) := by rw [add_comm B2 A2]
      _ = (alpha * alpha + beta * beta) * (u1 * u1) +
          (alpha * alpha + beta * beta) * (u2 * u2) := by
          unfold A1 B1 A2 B2
          rw [← add_mul, ← add_mul]
      _ = (alpha * alpha + beta * beta) * (u1 * u1 + u2 * u2) := (mul_add _ _ _).symm
  have hSignFlip :
      sq alpha + sq beta = 1 → alpha < 0 → (0 : F) < v1 →
        sq (alpha * v1 - beta * 0) + sq (beta * v1 + alpha * 0) = sq v1 ∧
        alpha * v1 - beta * 0 < 0 := by
    intro hUnit hAlphaNeg hv1Pos
    have h0sq : sq (0 : F) = 0 := mul_zero 0
    have hNormUnit : sq (alpha * v1 - beta * 0) + sq (beta * v1 + alpha * 0) = sq v1 := by
      rw [hNormGen v1 0, hUnit, h0sq, add_zero, one_mul]
    have hFlip : alpha * v1 - beta * 0 < 0 := by
      rw [mul_zero, sub_zero]
      have hNegPos : (0 : F) < (-alpha) * v1 :=
        OrderedField.mul_pos (neg_pos_of_neg hAlphaNeg) hv1Pos
      rw [neg_mul] at hNegPos
      have hm := OrderedField.add_lt_add_left hNegPos (alpha * v1)
      rw [add_zero, add_neg_cancel] at hm
      exact hm
    exact ⟨hNormUnit, hFlip⟩
  exact ⟨hNormGen v1 v2, hSignFlip⟩

-- ============================================================================
-- PUBLIC THEOREM 13: SPICE `method=trap` QUARTIC ENERGY-CONSERVATION BREAKING
-- VS. EXACT ITOH-ABE DISCRETE-GRADIENT RESTORATION
-- ============================================================================

/-- **Theorem M160.13 (`m160_spice_trapezoidal_quartic_drift_vs_itoh_abe_discrete_gradient`)**:
    For any cubic-elastance varactor / Duffing capacitor `v(q) = a q + b q³` with stored
    quartic energy `U(q) = (a q²)/2 + (b q⁴)/4`:
    1. **Itoh-Abe Discrete-Gradient Exact Conservation**:
       `(U(q_1) - U(q_0)) - W_DG(q_0, q_1) = 0` holds identically for ALL `(a, b, q_0, q_1)`!
    2. **Exact SPICE `method=trap` Quartic Energy-Drift Anomaly**:
       `(U(q_1) - U(q_0)) - W_trap(q_0, q_1) = -((b / 4) * (((q_1 - q_0) * sq (q_1 - q_0)) * (q_1 + q_0)))`,
    3. **Strict Numerical Conservation Breaking**: whenever `b ≠ 0`, `q_1 ≠ q_0`, and
       `q_1 + q_0 ≠ 0`, SPICE Trapezoidal integration strictly violates energy conservation (`≠ 0`)! -/
theorem m160_spice_trapezoidal_quartic_drift_vs_itoh_abe_discrete_gradient
    {F : Type u} [OrderedField F]
    (a b q0 q1 : F) :
    (m160_quarticEnergy a b q1 - m160_quarticEnergy a b q0) -
      m160_discreteGradStepWork a b q0 q1 = 0 ∧
    (m160_quarticEnergy a b q1 - m160_quarticEnergy a b q0) -
      m160_trapStepWork a b q0 q1 =
        -((b / 4) * (((q1 - q0) * sq (q1 - q0)) * (q1 + q0))) ∧
    (b ≠ 0 → q1 ≠ q0 → q1 + q0 ≠ 0 →
      (m160_quarticEnergy a b q1 - m160_quarticEnergy a b q0) -
        m160_trapStepWork a b q0 q1 ≠ 0) := by
  have hDG_eq :
      m160_quarticEnergy a b q1 - m160_quarticEnergy a b q0 =
        m160_discreteGradStepWork a b q0 q1 := by
    unfold m160_quarticEnergy m160_discreteGradStepWork m160_discreteGradVoltage
    rw [← sub_add_sub_comm, add_mul]
    have hQuadPart :
        (a * sq q1) / 2 - (a * sq q0) / 2 = (a * ((q1 + q0) / 2)) * (q1 - q0) := by
      rw [midpoint_quadratic_diff a q1 q0,
          mul_assoc a (q1 - q0) ((q1 + q0) / 2),
          mul_comm (q1 - q0) ((q1 + q0) / 2), ← mul_assoc]
    have hQuartPart :
        (b * sq (sq q1)) / 4 - (b * sq (sq q0)) / 4 =
          (b * (((sq q1 + sq q0) * (q1 + q0)) / 4)) * (q1 - q0) := by
      have h4diff :
          ((sq q1 + sq q0) * (q1 + q0)) * (q1 - q0) = sq (sq q1) - sq (sq q0) := by
        calc ((sq q1 + sq q0) * (q1 + q0)) * (q1 - q0)
          _ = (sq q1 + sq q0) * ((q1 - q0) * (q1 + q0)) := by
              rw [mul_assoc, mul_comm (q1 + q0) (q1 - q0)]
          _ = (sq q1 - sq q0) * (sq q1 + sq q0) := by
              rw [m160_diff_sq q1 q0, mul_comm (sq q1 + sq q0) (sq q1 - sq q0)]
          _ = sq (sq q1) - sq (sq q0) := m160_diff_sq (sq q1) (sq q0)
      calc (b * sq (sq q1)) / 4 - (b * sq (sq q0)) / 4
        _ = (b * (sq (sq q1) - sq (sq q0))) / 4 := by
            rw [← m160_sub_div, ← mul_sub]
        _ = (b * (((sq q1 + sq q0) * (q1 + q0)) * (q1 - q0))) / 4 := by rw [← h4diff]
        _ = (b * (((sq q1 + sq q0) * (q1 + q0)) / 4)) * (q1 - q0) := by
            rw [← mul_assoc b _ (q1 - q0), ← m160_div_mul_eq_mul_div,
                div_eq_mul_inv (b * ((sq q1 + sq q0) * (q1 + q0))) 4,
                mul_assoc b _ (inv 4), ← div_eq_mul_inv]
    rw [hQuadPart, hQuartPart]
  have hDG_zero :
      (m160_quarticEnergy a b q1 - m160_quarticEnergy a b q0) -
        m160_discreteGradStepWork a b q0 q1 = 0 := by
    rw [hDG_eq, sub_self]
  have hCubeId :
      (sq q1 + sq q0) * (q1 + q0) + sq (q1 - q0) * (q1 + q0) =
        2 * (q1 * sq q1 + q0 * sq q0) := by
    have hTerm2 :
        sq (q1 - q0) * (q1 + q0) =
          (q1 * sq q1 + q0 * sq q0) - (q1 * sq q0 + q0 * sq q1) := by
      unfold sq
      calc ((q1 - q0) * (q1 - q0)) * (q1 + q0)
        _ = (q1 - q0) * ((q1 - q0) * (q1 + q0)) := mul_assoc _ _ _
        _ = (q1 - q0) * (sq q1 - sq q0) := by rw [m160_diff_sq q1 q0]
        _ = (q1 * (q1 * q1) - q0 * (q1 * q1)) - (q1 * (q0 * q0) - q0 * (q0 * q0)) := by
            unfold sq
            rw [mul_sub, sub_mul, sub_mul]
        _ = (q1 * (q1 * q1) - q0 * (q1 * q1)) + (q0 * (q0 * q0) - q1 * (q0 * q0)) := by
            rw [sub_eq_add_neg (q1 * (q1 * q1) - q0 * (q1 * q1)) _, neg_sub]
        _ = (q1 * (q1 * q1) + q0 * (q0 * q0)) - (q1 * (q0 * q0) + q0 * (q1 * q1)) := by
            rw [sub_add_sub_comm, add_comm (q0 * (q1 * q1)) (q1 * (q0 * q0))]
    have hTerm1 :
        (sq q1 + sq q0) * (q1 + q0) =
          (q1 * sq q1 + q0 * sq q0) + (q1 * sq q0 + q0 * sq q1) := by
      calc (sq q1 + sq q0) * (q1 + q0)
        _ = sq q1 * (q1 + q0) + sq q0 * (q1 + q0) := add_mul (sq q1) (sq q0) (q1 + q0)
        _ = (sq q1 * q1 + sq q1 * q0) + (sq q0 * q1 + sq q0 * q0) := by
            rw [mul_add (sq q1) q1 q0, mul_add (sq q0) q1 q0]
        _ = (q1 * sq q1 + q0 * sq q1) + (q1 * sq q0 + q0 * sq q0) := by
            rw [mul_comm (sq q1) q1, mul_comm (sq q1) q0,
                mul_comm (sq q0) q1, mul_comm (sq q0) q0]
        _ = (q1 * sq q1 + q0 * sq q1) + (q0 * sq q0 + q1 * sq q0) := by
            rw [add_comm (q1 * sq q0) (q0 * sq q0)]
        _ = (q1 * sq q1 + q0 * sq q0) + (q0 * sq q1 + q1 * sq q0) :=
            add_add_add_comm _ _ _ _
        _ = (q1 * sq q1 + q0 * sq q0) + (q1 * sq q0 + q0 * sq q1) := by
            rw [add_comm (q0 * sq q1) (q1 * sq q0)]
    rw [hTerm1, hTerm2]
    let S3 : F := q1 * sq q1 + q0 * sq q0
    let M3 : F := q1 * sq q0 + q0 * sq q1
    show (S3 + M3) + (S3 - M3) = 2 * S3
    calc (S3 + M3) + (S3 - M3)
      _ = (S3 + S3) + (M3 + (-M3)) := by
          rw [sub_eq_add_neg S3 M3, add_add_add_comm]
      _ = 2 * S3 := by rw [add_neg_cancel, add_zero, ← m160_two_mul S3]
  have hTrapSplit :
      m160_trapStepWork a b q0 q1 =
        ((a * ((q1 + q0) / 2)) + b * ((2 * (q1 * sq q1 + q0 * sq q0)) / 4)) * (q1 - q0) := by
    unfold m160_trapStepWork m160_cubicElastanceVoltage
    have hHalfToQuarter : ∀ u : F, u / 2 = (2 * u) / 4 := by
      intro u
      calc u / 2
        _ = 1 * (u / 2) := (one_mul _).symm
        _ = (2 / 2) * (u / 2) := by rw [m160_div_self two_ne_zero]
        _ = (2 * u) / (2 * 2) := m160_div_mul_div 2 u two_ne_zero two_ne_zero
        _ = (2 * u) / 4 := by rw [m160_two_mul_two]
    have hInner :
        ((a * q1 + b * (q1 * sq q1)) + (a * q0 + b * (q0 * sq q0))) / 2 =
          a * ((q1 + q0) / 2) + b * ((2 * (q1 * sq q1 + q0 * sq q0)) / 4) := by
      rw [add_add_add_comm (a * q1) _ (a * q0) _,
          ← mul_add a q1 q0, ← mul_add b (q1 * sq q1) (q0 * sq q0),
          m160_add_div]
      have hMulDiv : ∀ (k u c : F), (k * u) / c = k * (u / c) := by
        intro k u c
        rw [div_eq_mul_inv, mul_assoc, ← div_eq_mul_inv]
      rw [hMulDiv a (q1 + q0) 2, hMulDiv b (q1 * sq q1 + q0 * sq q0) 2,
          hHalfToQuarter (q1 * sq q1 + q0 * sq q0)]
    rw [hInner]
  have hTrapAnom :
      (m160_quarticEnergy a b q1 - m160_quarticEnergy a b q0) -
        m160_trapStepWork a b q0 q1 =
          -((b / 4) * (((q1 - q0) * sq (q1 - q0)) * (q1 + q0))) := by
    rw [hDG_eq, hTrapSplit]
    unfold m160_discreteGradStepWork m160_discreteGradVoltage
    rw [← sub_mul, m160_add_sub_add_left (a * ((q1 + q0) / 2)), ← mul_sub]
    have hNumNeg :
        (sq q1 + sq q0) * (q1 + q0) - 2 * (q1 * sq q1 + q0 * sq q0) =
          -(sq (q1 - q0) * (q1 + q0)) := by
      rw [← hCubeId, sub_eq_add_neg ((sq q1 + sq q0) * (q1 + q0)) _,
          neg_add, ← add_assoc, add_neg_cancel, zero_add]
    rw [← m160_sub_div, hNumNeg]
    calc (b * (-(sq (q1 - q0) * (q1 + q0)) / 4)) * (q1 - q0)
      _ = (-((b / 4) * (sq (q1 - q0) * (q1 + q0)))) * (q1 - q0) := by
          rw [div_eq_mul_inv (-(sq (q1 - q0) * (q1 + q0))) 4,
              neg_mul (sq (q1 - q0) * (q1 + q0)) (inv 4), mul_neg,
              ← mul_assoc b (sq (q1 - q0) * (q1 + q0)) (inv 4),
              mul_comm b (sq (q1 - q0) * (q1 + q0)),
              mul_assoc (sq (q1 - q0) * (q1 + q0)) b (inv 4),
              ← div_eq_mul_inv b 4, mul_comm (sq (q1 - q0) * (q1 + q0)) (b / 4)]
      _ = -((b / 4) * (((q1 - q0) * sq (q1 - q0)) * (q1 + q0))) := by
          rw [neg_mul, mul_assoc (b / 4) (sq (q1 - q0) * (q1 + q0)) (q1 - q0),
              mul_comm (sq (q1 - q0) * (q1 + q0)) (q1 - q0),
              ← mul_assoc (q1 - q0) (sq (q1 - q0)) (q1 + q0)]
  have hTrapBreak : b ≠ 0 → q1 ≠ q0 → q1 + q0 ≠ 0 →
      (m160_quarticEnergy a b q1 - m160_quarticEnergy a b q0) -
        m160_trapStepWork a b q0 q1 ≠ 0 := by
    intro hb hqDiff hqSum
    rw [hTrapAnom]
    have hSubNe : q1 - q0 ≠ 0 := fun h0 => hqDiff (sub_eq_zero_iff.mp h0)
    have hSqNe : sq (q1 - q0) ≠ 0 := ne_of_gt (sq_pos_of_ne_zero hSubNe)
    have hb4Ne : b / 4 ≠ 0 := by
      intro h0
      apply hb
      calc b
        _ = (b / 4) * 4 := (div_mul_cancel b four_ne_zero).symm
        _ = 0 := by rw [h0, zero_mul]
    have hProdNe : (b / 4) * (((q1 - q0) * sq (q1 - q0)) * (q1 + q0)) ≠ 0 :=
      mul_ne_zero hb4Ne (mul_ne_zero (mul_ne_zero hSubNe hSqNe) hqSum)
    intro hNeg0
    exact hProdNe (eq_zero_of_neg_eq_zero hNeg0)
  exact ⟨hDG_zero, hTrapAnom, hTrapBreak⟩

-- ============================================================================
-- PUBLIC THEOREM 14: EXTENDED-UNIVERSE LEDGER RESTORATION PRINCIPLE
-- ============================================================================

/-- **Theorem M160.14 (`m160_extended_universe_ledger_restoration`)**:
    **The Extended-Universe Ledger Restoration vs. Numerical-Artifact Dichotomy**:
    1. **Avalanche Carrier Supply Restoration**: open node divergence plus active carrier
       generation ledger `finSum E (fun e => (gain e - 1) * i e)` sums identically to `0`;
    2. **Aperture Radiation Ledger Restoration**: interior Poynting energy rate plus
       radiating/incident boundary Stokes flux `m160_adjointDefect curlOp curlStar E H` sums to `0`;
    3. **Parametric Pump Work Restoration**: lossless time-modulated invariant jump `I K (s K) - I 0 (s 0)`
       minus cumulative external parameter-pump work sums identically to `0`;
    4. **Active Rail Momentum Restoration**: non-reciprocal dimer momentum anomaly plus
       recoil impulse `-(dt * ((b - c) * (x2 - x1)))` transferred to the active bias/substrate sums to `0`;
    5. **Numerical Quadrature Contrast**: in an isolated, unmodulated quartic oscillator (`W_ext = 0`),
       SPICE `method=trap` creates non-physical energy drift cured to `0` by the Discrete Gradient! -/
theorem m160_extended_universe_ledger_restoration
    {F : Type u} [OrderedField F] {V E N1 N2 : Nat}
    (G : CircuitGraph V E) (gain i : Fin E → F)
    (curlOp : (Fin N1 → F) → (Fin N2 → F))
    (curlStar : (Fin N2 → F) → (Fin N1 → F))
    (Ef J dD : Fin N1 → F) (Hf dB : Fin N2 → F)
    (h_faraday : ∀ f : Fin N2, curlOp Ef f = -(dB f))
    (h_ampere  : ∀ e : Fin N1, curlStar Hf e = J e + dD e)
    (I : Nat → F → F) (s : Nat → F) (K : Nat)
    (h_lossless_step : ∀ k : Nat, I k (s (k + 1)) - I k (s k) = -((0 : F)))
    (dt k0 b_cpl c_cpl x1 x2 a_q b_q q0 q1 : F) :
    (finSum V (m160_gainDivergence G gain i) +
      finSum E (fun e => (gain e - 1) * i e) = 0) ∧
    (((dot Ef dD + dot Hf dB) + dot Ef J) +
      m160_adjointDefect curlOp curlStar Ef Hf = 0) ∧
    ((I K (s K) - I 0 (s 0)) -
      finSum K (fun k => I (k.1 + 1) (s (k.1 + 1)) - I k.1 (s (k.1 + 1))) = 0) ∧
    (((dt * (-(k0 * (x1 - x2)) + b_cpl * (x2 - x1))) +
      (dt * (-(k0 * (x2 - x1)) - c_cpl * (x2 - x1)))) +
     (-(dt * ((b_cpl - c_cpl) * (x2 - x1)))) = 0) ∧
    ((m160_quarticEnergy a_q b_q q1 - m160_quarticEnergy a_q b_q q0) -
      m160_discreteGradStepWork a_q b_q q0 q1 = 0) := by
  have hAvalanche0 :
      finSum V (m160_gainDivergence G gain i) +
        finSum E (fun e => (gain e - 1) * i e) = 0 := by
    have hG := (m160_gain_incidence_kcl_and_tellegen_adjoint_specialization
      G gain (fun _ => (0 : F)) i i).1
    rw [hG, ← finSum_add]
    calc finSum E (fun e => (1 - gain e) * i e + (gain e - 1) * i e)
      _ = finSum E (fun _ => (0 : F)) := by
          apply finSum_congr
          intro e
          rw [← neg_sub (gain e) 1, neg_mul, neg_add_cancel]
      _ = 0 := finSum_zero E
  have hPoynt0 :
      ((dot Ef dD + dot Hf dB) + dot Ef J) +
        m160_adjointDefect curlOp curlStar Ef Hf = 0 := by
    have hP := (m160_open_boundary_stokes_poynting_adjoint_specialization
      curlOp curlStar Ef J dD Hf dB h_faraday h_ampere).1
    rw [hP, neg_add_cancel]
  have hNoether0 :
      (I K (s K) - I 0 (s 0)) -
        finSum K (fun k => I (k.1 + 1) (s (k.1 + 1)) - I k.1 (s (k.1 + 1))) = 0 := by
    have hN := ((m160_universal_noether_time_varying_invariant_ledger
      I s (fun _ => (0 : F)) h_lossless_step).2.1 (fun _ => rfl) K).1
    rw [hN, sub_self]
  have hMom0 :
      ((dt * (-(k0 * (x1 - x2)) + b_cpl * (x2 - x1))) +
       (dt * (-(k0 * (x2 - x1)) - c_cpl * (x2 - x1)))) +
      (-(dt * ((b_cpl - c_cpl) * (x2 - x1)))) = 0 := by
    have hM := (m160_skew_asymmetry_fourfold_conservation_breaking_unification
      (0 : F) b_cpl c_cpl 0 0 0 0 0 0 0 dt k0 x1 x2).2.2.1.2
    rw [hM, add_neg_cancel]
  have hDG0 := (m160_spice_trapezoidal_quartic_drift_vs_itoh_abe_discrete_gradient
    a_q b_q q0 q1).1
  exact ⟨hAvalanche0, hPoynt0, hNoether0, hMom0, hDG0⟩

-- ============================================================================
-- PUBLIC THEOREM 15: UNIFIED FIVE-PILLAR CONSERVATION TAXONOMY (`IFF` META-LAW)
-- ============================================================================

/-- **Theorem M160.15 (`m160_master_taxonomy_conservation_iff_vanishing_obstructions`)**:
    Master five-pillar necessary-and-sufficient (`↔`) taxonomy proving that EVERY classical
    circuit conservation law holds **if and only if** its canonical algebraic obstruction vanishes:
    1. **Adjoint Defect (`D = 0`)** ↔ Generalized Tellegen / Stokes-Poynting Orthogonality,
    2. **Noether Parameter-Jump Sum (`∑ Δ_t I = 0`)** ↔ Lossless Discrete Time-Translation Invariance,
    3. **Unit Cycle Holonomy (`Π_{k<N} r_k = 1`)** ↔ Non-Zero `N`-Cycle Linear Conservation Law,
    4. **Onsager Reciprocity (`b = c`)** ↔ Zero Closed-Rectangle Cycle Work (`dx, dy ≠ 0`),
    5. **Unit Symplectic Determinant (`A D - B C = 1`)** ↔ Phase-Space Wronskian Conservation! -/
theorem m160_master_taxonomy_conservation_iff_vanishing_obstructions
    {F : Type u} [OrderedField F] {N_op M_op : Nat}
    (L : (Fin N_op → F) → (Fin M_op → F))
    (L_adj : (Fin M_op → F) → (Fin N_op → F))
    (x : Fin N_op → F) (y z : Fin M_op → F)
    (h_div : ∀ u : Fin N_op, L_adj y u = 0) (h_cob : ∀ e : Fin M_op, z e = L x e)
    (I : Nat → F → F) (s : Nat → F) (K : Nat)
    (h_lossless : ∀ k : Nat, I k (s (k + 1)) - I k (s k) = -((0 : F)))
    (r : Nat → F) (N_cyc : Nat)
    (a b c d x0 y0 dx dy : F) (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (A B C D uq up vq vp : F) (hW : uq * vp - up * vq ≠ 0) :
    (dot z y = 0 ↔ m160_adjointDefect L L_adj x y = 0) ∧
    (I K (s K) = I 0 (s 0) ↔
      finSum K (fun k => I (k.1 + 1) (s (k.1 + 1)) - I k.1 (s (k.1 + 1))) = 0) ∧
    ((∃ w : Nat → F,
        (∀ k : Nat, w (k + 1) = r k * w k) ∧ w N_cyc = w 0 ∧ w 0 ≠ 0) ↔
      m160_holonomyProd r N_cyc = 1) ∧
    (m160_rectCycleWork a b c d x0 y0 dx dy = 0 ↔ b = c) ∧
    ((A * uq + B * up) * (C * vq + D * vp) -
     (C * uq + D * up) * (A * vq + B * vp) = uq * vp - up * vq ↔
      A * D - B * C = 1) := by
  have h1 := ((m160_universal_adjoint_defect_conservation_dichotomy
    L L_adj x y z).2 h_div h_cob).2.1
  have h2 := ((m160_universal_noether_time_varying_invariant_ledger
    I s (fun _ => (0 : F)) h_lossless).2.1 (fun _ => rfl) K).2
  have h3 := (m160_arbitrary_n_cycle_holonomy_linear_conservation_iff r N_cyc).2
  have h4 := ((m160_skew_asymmetry_fourfold_conservation_breaking_unification
    a b c d 0 0 x0 y0 dx dy 0 0 0 0).2.1.2 hdx hdy)
  have h5 := (m160_symplectic_determinant_and_scattering_unitarity_breaking
    A B C D uq up vq vp 1 1 1).2.1 hW
  exact ⟨h1, h2, h3, h4, h5⟩

-- ============================================================================
-- PUBLIC THEOREM 16: GRAND WAVE 12 EIGHT-REALM RATIONAL MASTER WITNESS
-- ============================================================================

/-- **Theorem M160.16 (`m160_wave12_eight_realm_conservation_breaking_grand_master_witness`)**:
    Unified constructive rational witness over arbitrary `OrderedField F` simultaneously
    certifying nonzero conservation-breaking anomalies across ALL EIGHT Wave 12 realms:
    1. **Realm 1 (`M153`)**: Avalanche Photodiode (`M = 3`, `i = 2`, `V = 5`) global charge
       creation `-4 ≠ 0` & Tellegen defect `+20 ≠ 0`; Dual-Graph Switched-Capacitor (`G_V ≠ G_I`
       with exact `divergence G_I i = 0` at every node!) cross-phase Tellegen power `+16` (`+16 W ≠ 0`),
    2. **Realm 2 (`M154`)**: Open-Aperture Stokes Poynting (`E = 2`, `H = ±2`) radiating/receiving
       boundary defects `-4` and `+4` (`±4 ≠ 0`),
    3. **Realm 3 (`M155`)**: Parametric Varactor 4-Cycle Pump (`C_high = 4, C_low = 2`, `K = 4`)
       `16x` energy gain (`m160_powF (4 / 2) 4 = 16 ≠ 1`),
    4. **Realm 4 (`M156`)**: Gyrator `[[0, 2], [1/2, 0]]` anti-symplectic `det = -1 ≠ 1` &
       unilateral active stage (`g_fwd = 2`) `|S_21|² = 4` with unitarity excess `+3 ≠ 0`,
    5. **Realm 5 (`M157`)**: Frustrated `N = 4` Gauge-Holonomy Ring (`r_k = 2`) holonomy
       `2^4 = 16 ≠ 1`, forcing `∀ k, w k = 0` on every closed 4-cycle invariant,
    6. **Realm 6 (`M158`)**: Hall Grounded-Capacitor step `(-3/5, -4/5)` mapping `(5, 0) → (-3, -4)`
       (energy `25` preserved, polarity reversed `-3 < 0`), closed-rectangle cycle work `-4 ≠ 0`,
       and negative Hall discriminant `-16 < 0`,
    7. **Realm 7 (`M159`)**: SPICE `method=trap` Quartic Varactor (`a = 0, b = 4, q_0 = 1 → q_1 = 2`)
       `-3` (`-3 J` numerical energy drift!) vs. `0` (`0 J`) Itoh-Abe Discrete-Gradient drift,
    8. **Realm 8 (`M160`)**: Extended-Universe Ledger Restoration summing APD carrier anomaly
       `(-4) + 4 = 0` and aperture radiation `4 + (-4) = 0` to exact zero! -/
theorem m160_wave12_eight_realm_conservation_breaking_grand_master_witness
    {F : Type u} [OrderedField F] :
    let v0 : Fin 2 := ⟨0, Nat.zero_lt_succ 1⟩
    let v1 : Fin 2 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
    let G_apd : CircuitGraph 2 1 := { src := fun _ => v0, dst := fun _ => v1 }
    let phi_apd : Fin 2 → F := fun v => if v = v0 then (0 : F) else m160_natF 5
    let G_V : CircuitGraph 2 2 := { src := fun _ => v0, dst := fun _ => v1 }
    let G_I : CircuitGraph 2 2 :=
      { src := fun e => if e.val = 0 then v0 else v1
        dst := fun e => if e.val = 0 then v1 else v0 }
    let phi_sc : Fin 2 → F := fun v => if v = v0 then (4 : F) else (0 : F)
    let i_sc : Fin 2 → F := fun _ => (2 : F)
    let curlOp0 : (Fin 1 → F) → (Fin 1 → F) := fun _ _ => (0 : F)
    let curlStar2 : (Fin 1 → F) → (Fin 1 → F) := fun H _ => H ⟨0, Nat.zero_lt_succ 0⟩
    -- Realm 1 (APD M=3 & Dual-Graph SC +16 W):
    (finSum 2 (m160_gainDivergence G_apd (fun _ => m160_natF 3) (fun _ => (2 : F))) = -(4 : F) ∧
     m160_adjointDefect (coboundary G_apd) (m160_gainDivergence G_apd (fun _ => m160_natF 3))
       phi_apd (fun _ => (2 : F)) = m160_natF 20 ∧
     (∀ v : Fin 2, divergence G_I i_sc v = 0) ∧
     dot (coboundary G_V phi_sc) i_sc = m160_natF 16) ∧
    -- Realm 2 (Open-Aperture Stokes Poynting ±4):
    (m160_adjointDefect curlOp0 curlStar2 (fun _ => (2 : F)) (fun _ => (2 : F)) = -(4 : F) ∧
     m160_adjointDefect curlOp0 curlStar2 (fun _ => (2 : F)) (fun _ => -(2 : F)) = (4 : F)) ∧
    -- Realm 3 (Varactor 16x 4-Cycle Parametric Pump):
    (m160_powF ((4 : F) / (2 : F)) 4 = m160_natF 16 ∧ m160_natF 16 ≠ (1 : F)) ∧
    -- Realm 4 (Gyrator det = -1 & Unilateral |S21|^2 = 4, Unitarity +3):
    ((0 : F) * 0 - (2 : F) * ((1 : F) / (2 : F)) = -(1 : F) ∧
     sq (2 : F) = (4 : F) ∧
     (sq (0 : F) + sq ((2 : F) * (1 : F))) - (sq (1 : F) + sq (0 : F)) = (3 : F)) ∧
    -- Realm 5 (N=4 Frustrated Gauge Holonomy 2^4 = 16 != 1 -> w = 0):
    (m160_holonomyProd (fun _ => (2 : F)) 4 = m160_natF 16 ∧
     (∀ w : Nat → F, (∀ k : Nat, w (k + 1) = (2 : F) * w k) → w 4 = w 0 →
       ∀ k : Nat, w k = 0)) ∧
    -- Realm 6 (Hall Grounded-C (5,0) -> (-3,-4), Cycle Work -4, Discriminant -16):
    ((((-(3 : F)) / m160_natF 5) * m160_natF 5 - ((-(4 : F)) / m160_natF 5) * (0 : F) = -(3 : F)) ∧
     (((-(4 : F)) / m160_natF 5) * m160_natF 5 + ((-(3 : F)) / m160_natF 5) * (0 : F) = -(4 : F)) ∧
     sq (-(3 : F)) + sq (-(4 : F)) = sq (m160_natF 5 : F) ∧
     -(3 : F) < (0 : F) ∧
     m160_rectCycleWork (1 : F) 2 (-(2 : F)) 1 0 0 1 1 = -(4 : F) ∧
     sq ((1 : F) + 1) - 4 * ((1 : F) * 1 - (2 : F) * (-(2 : F))) = -(m160_natF 16)) ∧
    -- Realm 7 (SPICE method=trap -3 J vs 0 J Discrete-Gradient):
    ((m160_quarticEnergy (0 : F) 4 2 - m160_quarticEnergy (0 : F) 4 1) -
       m160_trapStepWork (0 : F) 4 1 2 = -(3 : F) ∧
     (m160_quarticEnergy (0 : F) 4 2 - m160_quarticEnergy (0 : F) 4 1) -
       m160_discreteGradStepWork (0 : F) 4 1 2 = (0 : F)) ∧
    -- Realm 8 (Extended-Universe Ledger Exact Zero Restoration):
    (finSum 2 (m160_gainDivergence G_apd (fun _ => m160_natF 3) (fun _ => (2 : F))) +
       finSum 1 (fun _ => (m160_natF 3 - 1) * (2 : F)) = (0 : F) ∧
     (4 : F) + m160_adjointDefect curlOp0 curlStar2 (fun _ => (2 : F)) (fun _ => (2 : F)) = (0 : F)) := by
  intro v0 v1 G_apd phi_apd G_V G_I phi_sc i_sc curlOp0 curlStar2
  have hPos : ∀ (k : Nat), (0 : F) < m160_natF (Nat.succ k) := m160_natF_succ_pos
  have h2_eq : (2 : F) = m160_natF 2 := by
    have h : (m160_natF 2 : F) = (0 + 1) + 1 := rfl
    rw [h, zero_add]
    exact rfl
  have h3_eq : (3 : F) = m160_natF 3 := by
    have h : (m160_natF 3 : F) = ((0 + 1) + 1) + 1 := rfl
    rw [h, zero_add]
    exact rfl
  have h4_eq : (4 : F) = m160_natF 4 := by
    show ((1 : F) + 1) + (1 + 1) = (((0 + 1) + 1) + 1) + 1
    rw [zero_add, add_assoc (1 + 1) 1 1]
  have h4_div_2 : (4 : F) / (2 : F) = (2 : F) := by
    rw [← m160_two_mul_two]
    exact mul_div_cancel_right (2 : F) two_ne_zero
  have h1lt2 : (1 : F) < (2 : F) := by
    have hm := OrderedField.add_lt_add_left m160_zero_lt_one (1 : F)
    rw [add_zero] at hm
    exact hm
  have hv1_ne_v0 : v1 ≠ v0 := by
    intro hEq
    have hVal : (1 : Nat) = 0 := congrArg Fin.val hEq
    exact (nat_ne_of_lt (Nat.zero_lt_succ 0)).symm hVal
  have hv0_ne_v1 : v0 ≠ v1 := fun h => hv1_ne_v0 h.symm
  -- Realm 1 proofs:
  have h3m1 : (m160_natF 3 : F) - 1 = (2 : F) := by
    have h : (m160_natF 3 : F) = m160_natF 2 + 1 := rfl
    rw [h, add_sub_cancel, ← h2_eq]
  have h1m3 : (1 : F) - m160_natF 3 = -(2 : F) := by
    rw [← neg_sub (m160_natF 3) 1, h3m1]
  have hApdGlob :
      finSum 2 (m160_gainDivergence G_apd (fun _ => m160_natF 3) (fun _ => (2 : F))) = -(4 : F) := by
    have hG := (m160_gain_incidence_kcl_and_tellegen_adjoint_specialization
      G_apd (fun _ => m160_natF 3) phi_apd (fun _ => (2 : F)) (fun _ => (0 : F))).1
    rw [hG]
    show (0 : F) + ((1 : F) - m160_natF 3) * (2 : F) = -(4 : F)
    rw [zero_add, h1m3, neg_mul, m160_two_mul_two]
  have hApdTel :
      m160_adjointDefect (coboundary G_apd) (m160_gainDivergence G_apd (fun _ => m160_natF 3))
        phi_apd (fun _ => (2 : F)) = m160_natF 20 := by
    have hD := (m160_gain_incidence_kcl_and_tellegen_adjoint_specialization
      G_apd (fun _ => m160_natF 3) phi_apd (fun _ => (2 : F)) (fun _ => (0 : F))).2.1
    rw [hD]
    show (0 : F) + (if v1 = v0 then (0 : F) else m160_natF 5) * ((m160_natF 3 - 1) * (2 : F)) =
         m160_natF 20
    rw [zero_add, if_neg hv1_ne_v0, h3m1, m160_two_mul_two, h4_eq, ← m160_natF_mul 5 4]
  have hScDiv0 : ∀ v : Fin 2, divergence G_I i_sc v = 0 := by
    intro v
    cases lt_or_eq_of_lt_succ v.isLt with
    | inl hlt1 =>
      cases lt_or_eq_of_lt_succ hlt1 with
      | inl hlt0 => exact False.elim (not_lt_zero hlt0)
      | inr heq0 =>
        have hv : v = v0 := fin_eq_of_val_eq heq0
        rw [hv]
        show ((0 : F) + ((if v0 = v0 then (2 : F) else 0) - (if v1 = v0 then (2 : F) else 0))) +
             ((if v1 = v0 then (2 : F) else 0) - (if v0 = v0 then (2 : F) else 0)) = 0
        rw [zero_add, if_pos rfl, if_neg hv1_ne_v0, sub_zero,
            sub_eq_add_neg (0 : F) 2, zero_add, add_neg_cancel]
    | inr heq1 =>
      have hv : v = v1 := fin_eq_of_val_eq heq1
      rw [hv]
      show ((0 : F) + ((if v0 = v1 then (2 : F) else 0) - (if v1 = v1 then (2 : F) else 0))) +
           ((if v1 = v1 then (2 : F) else 0) - (if v0 = v1 then (2 : F) else 0)) = 0
      rw [zero_add, if_neg hv0_ne_v1, if_pos rfl, sub_zero,
          sub_eq_add_neg (0 : F) 2, zero_add, neg_add_cancel]
  have hScDot16 : dot (coboundary G_V phi_sc) i_sc = m160_natF 16 := by
    show ((0 : F) + ((if v0 = v0 then (4 : F) else 0) - (if v1 = v0 then (4 : F) else 0)) * 2) +
         (((if v0 = v0 then (4 : F) else 0) - (if v1 = v0 then (4 : F) else 0)) * 2) =
         m160_natF 16
    rw [zero_add, if_pos rfl, if_neg hv1_ne_v0, sub_zero,
        h4_eq, h2_eq, ← m160_natF_mul 4 2, ← m160_natF_add 8 8]
  -- Realm 2 proofs:
  have hApEmit :
      m160_adjointDefect curlOp0 curlStar2 (fun _ => (2 : F)) (fun _ => (2 : F)) = -(4 : F) := by
    show ((0 : F) + (0 : F) * 2) - ((0 : F) + (2 : F) * 2) = -(4 : F)
    rw [zero_mul, add_zero, zero_add, m160_two_mul_two, sub_eq_add_neg 0 4, zero_add]
  have hApRecv :
      m160_adjointDefect curlOp0 curlStar2 (fun _ => (2 : F)) (fun _ => -(2 : F)) = (4 : F) := by
    show ((0 : F) + (0 : F) * (-(2 : F))) - ((0 : F) + (2 : F) * (-(2 : F))) = (4 : F)
    rw [zero_mul, add_zero, zero_add, mul_neg, m160_two_mul_two,
        sub_eq_add_neg 0 (-(4 : F)), zero_add, neg_neg]
  -- Realm 3 proofs:
  have hPow2_4 : m160_powF (2 : F) 4 = m160_natF 16 := by
    show (2 : F) * ((2 : F) * ((2 : F) * ((2 : F) * 1))) = m160_natF 16
    rw [mul_one, h2_eq, ← m160_natF_mul 2 2, ← m160_natF_mul 2 4, ← m160_natF_mul 2 8]
  have hVar16 : m160_powF ((4 : F) / (2 : F)) 4 = m160_natF 16 := by
    rw [h4_div_2, hPow2_4]
  have h16Ne1 : (m160_natF 16 : F) ≠ 1 := by
    have hGt1 : (1 : F) < m160_natF 16 := by
      rw [← hPow2_4]
      exact m160_powF_gt_one h1lt2 3
    exact ne_of_gt hGt1
  -- Realm 4 proofs:
  have hGyrDet : (0 : F) * 0 - (2 : F) * ((1 : F) / (2 : F)) = -(1 : F) :=
    ((m160_symplectic_determinant_and_scattering_unitarity_breaking
      (0 : F) 2 1 0 0 0 0 0 2 2 1).2.2.1 two_ne_zero).1
  have hS21_4 : sq (2 : F) = (4 : F) := m160_two_mul_two
  have hScat3 :
      (sq (0 : F) + sq ((2 : F) * (1 : F))) - (sq (1 : F) + sq (0 : F)) = (3 : F) := by
    have hS := (m160_symplectic_determinant_and_scattering_unitarity_breaking
      (0 : F) 0 0 0 0 0 0 0 1 2 1).2.2.2.1
    rw [hS]
    unfold sq
    rw [mul_one, m160_two_mul_two, mul_one, h4_eq]
    have h4as3p1 : (m160_natF 4 : F) = m160_natF 3 + 1 := rfl
    rw [h4as3p1, add_sub_cancel, ← h3_eq]
  -- Realm 5 proofs:
  have hRing := m160_uniform_gain_ring_holonomy_obstruction (g := (2 : F)) two_pos 3
  have hHol16 : m160_holonomyProd (fun _ => (2 : F)) 4 = m160_natF 16 := by
    rw [hRing.1 4, hPow2_4]
  have h2Ne1 : (2 : F) ≠ 1 := ne_of_gt h1lt2
  have hHolKill :
      ∀ w : Nat → F, (∀ k : Nat, w (k + 1) = (2 : F) * w k) → w 4 = w 0 →
        ∀ k : Nat, w k = 0 :=
    hRing.2.2 h2Ne1
  -- Realm 6 proofs:
  have h5ne : (m160_natF 5 : F) ≠ 0 := ne_of_gt (hPos 4)
  have hHallV1 :
      ((-(3 : F)) / m160_natF 5) * m160_natF 5 - ((-(4 : F)) / m160_natF 5) * (0 : F) =
        -(3 : F) := by
    rw [mul_zero, sub_zero, div_mul_cancel (-(3 : F)) h5ne]
  have hHallV2 :
      ((-(4 : F)) / m160_natF 5) * m160_natF 5 + ((-(3 : F)) / m160_natF 5) * (0 : F) =
        -(4 : F) := by
    rw [mul_zero, add_zero, div_mul_cancel (-(4 : F)) h5ne]
  have hHallNorm25 : sq (-(3 : F)) + sq (-(4 : F)) = sq (m160_natF 5 : F) := by
    unfold sq
    rw [neg_mul_neg, neg_mul_neg, h3_eq, h4_eq,
        ← m160_natF_mul 3 3, ← m160_natF_mul 4 4,
        ← m160_natF_add 9 16, ← m160_natF_mul 5 5]
  have hNeg3Lt0 : -(3 : F) < (0 : F) := by
    have hm := OrderedField.add_lt_add_left three_pos (-(3 : F))
    rw [add_zero, neg_add_cancel] at hm
    exact hm
  have hHallRect : m160_rectCycleWork (1 : F) 2 (-(2 : F)) 1 0 0 1 1 = -(4 : F) := by
    have hR := (m160_skew_asymmetry_fourfold_conservation_breaking_unification
      (1 : F) 2 (-(2 : F)) 1 0 0 0 0 1 1 0 0 0 0).2.1.1
    rw [hR, mul_one, mul_one, sub_eq_add_neg (-(2 : F)) 2, ← neg_add 2 2]
    have h2p2 : (2 : F) + 2 = 4 := rfl
    rw [h2p2]
  have hHallDisc :
      sq ((1 : F) + 1) - 4 * ((1 : F) * 1 - (2 : F) * (-(2 : F))) = -(m160_natF 16) := by
    have hD := (m160_skew_asymmetry_fourfold_conservation_breaking_unification
      (1 : F) 2 (-(2 : F)) 1 0 0 0 0 0 0 0 0 0 0).2.2.2.1
    rw [hD, sub_self]
    unfold sq
    rw [mul_zero, zero_add, mul_neg 2 2, m160_two_mul_two, mul_neg 4 4,
        h4_eq, ← m160_natF_mul 4 4]
  -- Realm 7 proofs:
  have hTrapNeg3 :
      (m160_quarticEnergy (0 : F) 4 2 - m160_quarticEnergy (0 : F) 4 1) -
        m160_trapStepWork (0 : F) 4 1 2 = -(3 : F) := by
    have hT := (m160_spice_trapezoidal_quartic_drift_vs_itoh_abe_discrete_gradient
      (0 : F) 4 1 2).2.1
    rw [hT, m160_div_self four_ne_zero, one_mul]
    have h2m1 : (2 : F) - 1 = 1 := add_sub_cancel 1 1
    have h2p1 : (2 : F) + 1 = 3 := rfl
    unfold sq
    rw [h2m1, mul_one, mul_one, one_mul, h2p1]
  have hDG0 :
      (m160_quarticEnergy (0 : F) 4 2 - m160_quarticEnergy (0 : F) 4 1) -
        m160_discreteGradStepWork (0 : F) 4 1 2 = (0 : F) :=
    (m160_spice_trapezoidal_quartic_drift_vs_itoh_abe_discrete_gradient (0 : F) 4 1 2).1
  -- Realm 8 proofs:
  have hRestApd :
      finSum 2 (m160_gainDivergence G_apd (fun _ => m160_natF 3) (fun _ => (2 : F))) +
        finSum 1 (fun _ => (m160_natF 3 - 1) * (2 : F)) = (0 : F) := by
    rw [hApdGlob]
    show -(4 : F) + ((0 : F) + (m160_natF 3 - 1) * (2 : F)) = 0
    rw [zero_add, h3m1, m160_two_mul_two, neg_add_cancel]
  have hRestAp :
      (4 : F) + m160_adjointDefect curlOp0 curlStar2 (fun _ => (2 : F)) (fun _ => (2 : F)) =
        (0 : F) := by
    rw [hApEmit, add_neg_cancel]
  exact ⟨⟨hApdGlob, hApdTel, hScDiv0, hScDot16⟩,
         ⟨hApEmit, hApRecv⟩,
         ⟨hVar16, h16Ne1⟩,
         ⟨hGyrDet, hS21_4, hScat3⟩,
         ⟨hHol16, hHolKill⟩,
         ⟨hHallV1, hHallV2, hHallNorm25, hNeg3Lt0, hHallRect, hHallDisc⟩,
         ⟨hTrapNeg3, hDG0⟩,
         ⟨hRestApd, hRestAp⟩⟩

end M160Wave12UniversalConservationBreakingMasterDichotomyModule
