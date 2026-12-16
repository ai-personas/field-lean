/-!
================================================================================
MODULE M146: EMERGENT RECIPROCAL 3-PORT WILKINSON EVEN/ODD SELECTIVE-DISSIPATION
THEOREM, SQRT(2)-FREE ASYMMETRIC RATIONAL COMBINER SYNTHESIS & SINGLE-PA FAULT
ISOLATION
================================================================================
Constructed strictly bottom-up from raw elementary circuit building blocks over
an arbitrary `OrderedField F` (`Init`-only, zero external imports, zero `simp`,
zero `funext`, zero `propext`, zero `Quot.sound`, zero `Classical.choice`, zero
`sorryAx`, zero `instance : OfNat`, zero postulated conservation laws or No-Go
axioms).
================================================================================
-/

section M146WilkinsonSelectiveDissipationCombinerModule

-- ============================================================================
-- LAYER 0: NATURAL EMBEDDING & PURE-RW ORDERED-FIELD ALGEBRAIC HELPERS
-- ============================================================================

def m146_natF {F : Type u} [OrderedField F] : Nat → F
  | 0 => 0
  | Nat.succ k => m146_natF k + 1

private theorem m146_natF_add {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m146_natF (a + b) : F) = m146_natF a + m146_natF b
  | 0 => by
      have h0 : (m146_natF 0 : F) = 0 := rfl
      rw [h0, add_zero]
      exact rfl
  | Nat.succ b => by
      have hs : (m146_natF (a + Nat.succ b) : F) = m146_natF (a + b) + 1 := rfl
      have hsb : (m146_natF (Nat.succ b) : F) = m146_natF b + 1 := rfl
      rw [hs, hsb, m146_natF_add a b, add_assoc]

private theorem m146_natF_mul {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m146_natF (a * b) : F) = m146_natF a * m146_natF b
  | 0 => by
      have h0 : (m146_natF 0 : F) = 0 := rfl
      rw [h0, mul_zero]
      exact rfl
  | Nat.succ b => by
      have hm : (m146_natF (a * Nat.succ b) : F) = m146_natF (a * b + a) := rfl
      have hsb : (m146_natF (Nat.succ b) : F) = m146_natF b + 1 := rfl
      rw [hm, m146_natF_add (a * b) a, m146_natF_mul a b, hsb, mul_add, mul_one]

private theorem m146_natF_succ_pos {F : Type u} [OrderedField F] :
    ∀ (k : Nat), (0 : F) < m146_natF (Nat.succ k)
  | 0 => by
      have h1 : (m146_natF 1 : F) = 0 + 1 := rfl
      rw [h1, zero_add]
      exact OrderedField.zero_lt_one
  | Nat.succ k =>
      add_pos (m146_natF_succ_pos k) OrderedField.zero_lt_one

private theorem m146_mul_div_assoc {F : Type u} [OrderedField F] (a b c : F) :
    a * (b / c) = (a * b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

private theorem m146_div_mul_assoc {F : Type u} [OrderedField F] (a b c : F) :
    (a / c) * b = (a * b) / c := by
  rw [mul_comm (a / c) b, m146_mul_div_assoc, mul_comm b a]

private theorem m146_div_add_div_same {F : Type u} [OrderedField F] (a b c : F) :
    a / c + b / c = (a + b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ← add_mul, ← div_eq_mul_inv]

private theorem m146_div_sub_div_same {F : Type u} [OrderedField F] (a b c : F) :
    a / c - b / c = (a - b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ← sub_mul, ← div_eq_mul_inv]

private theorem m146_neg_div {F : Type u} [OrderedField F] (a c : F) :
    -(a / c) = (-a) / c := by
  rw [div_eq_mul_inv, ← neg_mul, ← div_eq_mul_inv]

private theorem m146_zero_div {F : Type u} [OrderedField F] (c : F) :
    (0 : F) / c = 0 := by
  rw [div_eq_mul_inv, zero_mul]

private theorem m146_div_self {F : Type u} [OrderedField F] {c : F} (hc : c ≠ 0) :
    c / c = 1 := by
  rw [div_eq_mul_inv]
  exact mul_inv_cancel hc

private theorem m146_div_mul_div {F : Type u} [OrderedField F]
    {b d : F} (a c : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  apply (eq_div_iff_mul_eq (mul_ne_zero hb hd)).mpr
  calc
    (b * d) * ((a / b) * (c / d))
      = (b * (a / b)) * (d * (c / d)) := by rw [mul_mul_mul_comm]
    _ = a * c := by rw [mul_div_cancel_left a hb, mul_div_cancel_left c hd]

private theorem m146_div_div {F : Type u} [OrderedField F]
    {b c : F} (a : F) (hb : b ≠ 0) (hc : c ≠ 0) :
    (a / b) / c = a / (b * c) := by
  apply (eq_div_iff_mul_eq (mul_ne_zero hb hc)).mpr
  calc
    (b * c) * ((a / b) / c)
      = b * (c * ((a / b) / c)) := by rw [mul_assoc]
    _ = b * (a / b) := by rw [mul_div_cancel_left _ hc]
    _ = a := mul_div_cancel_left a hb

private theorem m146_mul_div_mul_left {F : Type u} [OrderedField F]
    (a b : F) {c : F} (hc : c ≠ 0) (hb : b ≠ 0) :
    (c * a) / (c * b) = a / b := by
  rw [← m146_div_mul_div c a hc hb, m146_div_self hc, one_mul]

private theorem m146_mul_div_mul_right {F : Type u} [OrderedField F]
    (a b : F) {c : F} (hb : b ≠ 0) (hc : c ≠ 0) :
    (a * c) / (b * c) = a / b := by
  rw [← m146_div_mul_div a c hb hc, m146_div_self hc, mul_one]

private theorem m146_sq_div {F : Type u} [OrderedField F]
    {b : F} (a : F) (hb : b ≠ 0) :
    sq (a / b) = sq a / sq b := by
  dsimp only [sq]
  exact m146_div_mul_div a a hb hb

private theorem m146_sq_mul {F : Type u} [OrderedField F] (a b : F) :
    sq (a * b) = sq a * sq b := by
  dsimp only [sq]
  exact mul_mul_mul_comm a b a b

private theorem m146_sq_neg {F : Type u} [OrderedField F] (a : F) :
    sq (-a) = sq a := by
  dsimp only [sq]
  exact neg_mul_neg a a

private theorem m146_sq_sub_expand {F : Type u} [OrderedField F] (x y : F) :
    (x - y) * (x - y) = (x * x + y * y) - (x * y + x * y) := by
  rw [sub_mul, mul_sub, mul_sub, mul_comm y x]
  rw [sub_eq_add_neg (x * x - x * y) (x * y - y * y)]
  rw [sub_eq_add_neg (x * x) (x * y), sub_eq_add_neg (x * y) (y * y)]
  rw [neg_add, neg_neg, add_comm (-(x * y)) (y * y)]
  rw [add_add_add_comm (x * x) (-(x * y)) (y * y) (-(x * y))]
  rw [← neg_add, ← sub_eq_add_neg]

private theorem m146_nonneg_eq_zero_of_add_eq_zero {F : Type u} [OrderedField F]
    {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) ≤ b) (hab : a + b = 0) :
    a = 0 ∧ b = 0 := by
  cases (le_iff_lt_or_eq 0 a).mp ha with
  | inl ha_pos =>
      have hpos : (0 : F) < a + b := add_pos_of_pos_of_nonneg ha_pos hb
      rw [hab] at hpos
      exact False.elim (OrderedField.lt_irrefl 0 hpos)
  | inr ha_eq =>
      have ha0 : a = 0 := ha_eq.symm
      have hb0 : b = 0 := by
        rw [ha0, zero_add] at hab
        exact hab
      exact ⟨ha0, hb0⟩

private theorem m146_sq_eq_zero_of_eq_zero {F : Type u} [OrderedField F]
    {x : F} (h : sq x = 0) : x = 0 := by
  cases OrderedField.lt_trichotomy x 0 with
  | inl hlt =>
      have hne : x ≠ 0 := fun hx => OrderedField.lt_irrefl 0 (hx ▸ hlt)
      have hpos : (0 : F) < sq x := sq_pos_of_ne_zero hne
      rw [h] at hpos
      exact False.elim (OrderedField.lt_irrefl 0 hpos)
  | inr hrest =>
      cases hrest with
      | inl heq => exact heq
      | inr hgt =>
          have hpos : (0 : F) < sq x := sq_pos_of_ne_zero (ne_of_gt hgt)
          rw [h] at hpos
          exact False.elim (OrderedField.lt_irrefl 0 hpos)

private theorem m146_eq_of_mul_left_cancel {F : Type u} [OrderedField F]
    {a b k : F} (hk : k ≠ 0) (h : k * a = k * b) : a = b := by
  apply eq_of_mul_right_cancel hk
  rw [mul_comm a k, h, mul_comm k b]

private theorem m146_add_halves {F : Type u} [OrderedField F] (x : F) :
    x / 2 + x / 2 = x := by
  rw [m146_div_add_div_same]
  have h2x : x + x = 2 * x := by
    show x + x = (1 + 1) * x
    rw [add_mul, one_mul]
  rw [h2x, mul_comm 2 x]
  exact mul_div_cancel_right x two_ne_zero

-- ============================================================================
-- LAYER 1: REAL (I, Q) 2-TUPLE PHASOR ALGEBRA OVER ARBITRARY OrderedField F
-- ============================================================================

structure m146_Phasor (F : Type u) where
  re : F
  im : F

def m146_pZero {F : Type u} [OrderedField F] : m146_Phasor F :=
  { re := 0, im := 0 }

def m146_pOne {F : Type u} [OrderedField F] : m146_Phasor F :=
  { re := 1, im := 0 }

def m146_pUnitJ {F : Type u} [OrderedField F] : m146_Phasor F :=
  { re := 0, im := 1 }

def m146_pAdd {F : Type u} [OrderedField F] (u v : m146_Phasor F) : m146_Phasor F :=
  { re := u.re + v.re, im := u.im + v.im }

def m146_pSub {F : Type u} [OrderedField F] (u v : m146_Phasor F) : m146_Phasor F :=
  { re := u.re - v.re, im := u.im - v.im }

def m146_pNeg {F : Type u} [OrderedField F] (u : m146_Phasor F) : m146_Phasor F :=
  { re := -u.re, im := -u.im }

def m146_pScale {F : Type u} [OrderedField F] (c : F) (u : m146_Phasor F) : m146_Phasor F :=
  { re := c * u.re, im := c * u.im }

def m146_pDiv {F : Type u} [OrderedField F] (u : m146_Phasor F) (c : F) : m146_Phasor F :=
  { re := u.re / c, im := u.im / c }

def m146_pJ {F : Type u} [OrderedField F] (u : m146_Phasor F) : m146_Phasor F :=
  { re := -u.im, im := u.re }

def m146_pConj {F : Type u} [OrderedField F] (u : m146_Phasor F) : m146_Phasor F :=
  { re := u.re, im := -u.im }

def m146_pMul {F : Type u} [OrderedField F] (u v : m146_Phasor F) : m146_Phasor F :=
  { re := u.re * v.re - u.im * v.im, im := u.re * v.im + u.im * v.re }

/-- Real inner product `Re(u * conj(v))` = RMS time-averaged active power. -/
def m146_pDot {F : Type u} [OrderedField F] (u v : m146_Phasor F) : F :=
  u.re * v.re + u.im * v.im

/-- Squared phasor Euclidean norm `|u|^2 = u.re^2 + u.im^2`. -/
def m146_pNormSq {F : Type u} [OrderedField F] (u : m146_Phasor F) : F :=
  sq u.re + sq u.im

/-- Active Joule power dissipated in resistance `R` across RMS voltage phasor `V`. -/
def m146_resPower {F : Type u} [OrderedField F] (V : m146_Phasor F) (R : F) : F :=
  m146_pNormSq V / R

/-- Available active power from Thevenin RMS generator `(Vs, R)` into matched load `R`. -/
def m146_availPower {F : Type u} [OrderedField F] (Vs : m146_Phasor F) (R : F) : F :=
  m146_pNormSq Vs / (4 * R)

/-- Reflected voltage wave phasor `V_refl = (V - R * I) / 2 = V - Vs / 2` at Thevenin port `(Vs, R)`. -/
def m146_reflPhasor {F : Type u} [OrderedField F] (V Vs : m146_Phasor F) : m146_Phasor F :=
  m146_pSub V (m146_pDiv Vs 2)

private theorem m146_phasor_ext {F : Type u} {u v : m146_Phasor F}
    (hre : u.re = v.re) (him : u.im = v.im) : u = v := by
  cases u with
  | mk ur ui =>
      cases v with
      | mk vr vi =>
          dsimp only at hre him
          rw [hre, him]

private theorem m146_pNormSq_nonneg {F : Type u} [OrderedField F] (u : m146_Phasor F) :
    (0 : F) ≤ m146_pNormSq u :=
  add_nonneg (sq_nonneg u.re) (sq_nonneg u.im)

private theorem m146_pNormSq_eq_zero {F : Type u} [OrderedField F]
    {u : m146_Phasor F} (h : m146_pNormSq u = 0) : u = m146_pZero := by
  dsimp only [m146_pNormSq] at h
  have hBoth := m146_nonneg_eq_zero_of_add_eq_zero (sq_nonneg u.re) (sq_nonneg u.im) h
  exact m146_phasor_ext (m146_sq_eq_zero_of_eq_zero hBoth.1) (m146_sq_eq_zero_of_eq_zero hBoth.2)

private theorem m146_pSub_self {F : Type u} [OrderedField F] (u : m146_Phasor F) :
    m146_pSub u u = m146_pZero :=
  m146_phasor_ext (sub_self u.re) (sub_self u.im)

private theorem m146_pSub_zero_right {F : Type u} [OrderedField F] (u : m146_Phasor F) :
    m146_pSub u m146_pZero = u :=
  m146_phasor_ext (sub_zero u.re) (sub_zero u.im)

private theorem m146_pSub_eq_zero_of_eq {F : Type u} [OrderedField F]
    {u v : m146_Phasor F} (h : u = v) : m146_pSub u v = m146_pZero := by
  rw [h]
  exact m146_pSub_self v

private theorem m146_eq_of_pSub_eq_zero {F : Type u} [OrderedField F]
    {u v : m146_Phasor F} (h : m146_pSub u v = m146_pZero) : u = v := by
  have hre : u.re - v.re = 0 := congrArg m146_Phasor.re h
  have him : u.im - v.im = 0 := congrArg m146_Phasor.im h
  exact m146_phasor_ext (sub_eq_zero_iff.mp hre) (sub_eq_zero_iff.mp him)

private theorem m146_pDiv_zero {F : Type u} [OrderedField F] (c : F) :
    m146_pDiv m146_pZero c = m146_pZero :=
  m146_phasor_ext (m146_zero_div c) (m146_zero_div c)

private theorem m146_pJ_zero {F : Type u} [OrderedField F] :
    m146_pJ (m146_pZero : m146_Phasor F) = m146_pZero :=
  m146_phasor_ext neg_zero rfl

private theorem m146_pScale_zero_right {F : Type u} [OrderedField F] (c : F) :
    m146_pScale c m146_pZero = m146_pZero :=
  m146_phasor_ext (mul_zero c) (mul_zero c)

private theorem m146_pNormSq_pScale {F : Type u} [OrderedField F] (c : F) (u : m146_Phasor F) :
    m146_pNormSq (m146_pScale c u) = sq c * m146_pNormSq u := by
  dsimp only [m146_pNormSq, m146_pScale]
  rw [m146_sq_mul c u.re, m146_sq_mul c u.im, ← mul_add]

private theorem m146_pNormSq_pDiv {F : Type u} [OrderedField F]
    {c : F} (u : m146_Phasor F) (hc : c ≠ 0) :
    m146_pNormSq (m146_pDiv u c) = m146_pNormSq u / sq c := by
  dsimp only [m146_pNormSq, m146_pDiv]
  rw [m146_sq_div u.re hc, m146_sq_div u.im hc, m146_div_add_div_same]

private theorem m146_pNormSq_pJ {F : Type u} [OrderedField F] (u : m146_Phasor F) :
    m146_pNormSq (m146_pJ u) = m146_pNormSq u := by
  dsimp only [m146_pNormSq, m146_pJ]
  rw [m146_sq_neg u.im, add_comm]

private theorem m146_pNormSq_pNeg {F : Type u} [OrderedField F] (u : m146_Phasor F) :
    m146_pNormSq (m146_pNeg u) = m146_pNormSq u := by
  dsimp only [m146_pNormSq, m146_pNeg]
  rw [m146_sq_neg u.re, m146_sq_neg u.im]

private theorem m146_sq_add_sq_sub {F : Type u} [OrderedField F] (a b : F) :
    sq (a + b) + sq (a - b) = 2 * (sq a + sq b) := by
  dsimp only [sq]
  have h1 : (a + b) * (a + b) = (a * a + b * b) + (a * b + a * b) := by
    rw [add_mul, mul_add, mul_add, mul_comm b a]
    rw [add_comm (a * b) (b * b), add_add_add_comm]
  have h2 : (a - b) * (a - b) = (a * a + b * b) - (a * b + a * b) :=
    m146_sq_sub_expand a b
  have hCancel : ∀ (P R : F), (P + R) + (P - R) = 2 * P := by
    intro P R
    calc
      (P + R) + (P - R) = P + (R + (P - R)) := by rw [add_assoc]
      _ = P + ((P - R) + R) := by rw [add_comm R (P - R)]
      _ = P + P := by rw [sub_add_cancel]
      _ = (1 + 1) * P := by rw [add_mul, one_mul]
      _ = 2 * P := rfl
  rw [h1, h2, hCancel]

private theorem m146_parallelogram_phasor {F : Type u} [OrderedField F]
    (u v : m146_Phasor F) :
    m146_pNormSq (m146_pAdd u v) + m146_pNormSq (m146_pSub u v) =
      2 * (m146_pNormSq u + m146_pNormSq v) := by
  dsimp only [m146_pNormSq, m146_pAdd, m146_pSub]
  rw [add_add_add_comm (sq (u.re + v.re)) (sq (u.im + v.im)) (sq (u.re - v.re)) (sq (u.im - v.im))]
  rw [m146_sq_add_sq_sub u.re v.re, m146_sq_add_sq_sub u.im v.im, ← mul_add]
  rw [add_add_add_comm (sq u.re) (sq v.re) (sq u.im) (sq v.im)]

private theorem m146_sq_add_expand {F : Type u} [OrderedField F] (a b : F) :
    sq (a + b) = (sq a + sq b) + 2 * (a * b) := by
  dsimp only [sq]
  rw [add_mul, mul_add, mul_add, mul_comm b a]
  rw [add_comm (a * b) (b * b), add_add_add_comm]
  have h2 : a * b + a * b = 2 * (a * b) := by
    show a * b + a * b = (1 + 1) * (a * b)
    rw [add_mul, one_mul]
  rw [h2]

private theorem m146_pNormSq_pAdd_expand {F : Type u} [OrderedField F] (u v : m146_Phasor F) :
    m146_pNormSq (m146_pAdd u v) = (m146_pNormSq u + m146_pNormSq v) + 2 * m146_pDot u v := by
  dsimp only [m146_pNormSq, m146_pAdd, m146_pDot]
  rw [m146_sq_add_expand u.re v.re, m146_sq_add_expand u.im v.im]
  rw [add_add_add_comm (sq u.re + sq v.re) (2 * (u.re * v.re)) (sq u.im + sq v.im) (2 * (u.im * v.im))]
  rw [add_add_add_comm (sq u.re) (sq v.re) (sq u.im) (sq v.im), ← mul_add]

private theorem m146_brahmagupta_fibonacci {F : Type u} [OrderedField F]
    (u v : m146_Phasor F) :
    m146_pNormSq (m146_pMul u v) = m146_pNormSq u * m146_pNormSq v := by
  dsimp only [m146_pNormSq, m146_pMul, sq]
  have hAddSq : ∀ (x y : F), (x + y) * (x + y) = (x * x + y * y) + (x * y + x * y) := by
    intro x y
    rw [add_mul, mul_add, mul_add, mul_comm y x]
    rw [add_comm (x * y) (b := y * y), add_add_add_comm]
  rw [m146_sq_sub_expand (u.re * v.re) (u.im * v.im), hAddSq (u.re * v.im) (u.im * v.re)]
  have hCross : (u.re * v.re) * (u.im * v.im) = (u.re * v.im) * (u.im * v.re) := by
    rw [mul_mul_mul_comm u.re v.re u.im v.im, mul_comm v.re v.im]
    rw [← mul_mul_mul_comm u.re v.im u.im v.re]
  rw [hCross]
  have hCancel : ∀ (A B R : F), (A - R) + (B + R) = A + B := by
    intro A B R
    rw [add_comm B R, ← add_assoc (A - R) R B, sub_add_cancel]
  rw [hCancel]
  rw [mul_mul_mul_comm u.re v.re u.re v.re, mul_mul_mul_comm u.im v.im u.im v.im]
  rw [mul_mul_mul_comm u.re v.im u.re v.im, mul_mul_mul_comm u.im v.re u.im v.re]
  rw [add_mul (u.re * u.re) (u.im * u.im) (v.re * v.re + v.im * v.im)]
  rw [mul_add (u.re * u.re) (v.re * v.re) (v.im * v.im)]
  rw [mul_add (u.im * u.im) (v.re * v.re) (v.im * v.im)]
  rw [add_add_add_comm ((u.re * u.re) * (v.re * v.re)) ((u.im * u.im) * (v.im * v.im))
        ((u.re * u.re) * (v.im * v.im)) ((u.im * u.im) * (v.re * v.re))]
  rw [add_comm ((u.im * u.im) * (v.im * v.im)) ((u.im * u.im) * (v.re * v.re))]

-- ============================================================================
-- THEOREM 1: RAW LUMPED C-L-C PI-ARM BOUCHEROT QUARTER-WAVE IMPEDANCE INVERTER
-- ============================================================================
/-- **Theorem 1 (`m146_lumped_pi_arm_boucherot_quarter_wave_inverter`)**:
    From raw shunt-capacitor (`ICA = j VA / Z_arm`, `ICB = j VB / Z_arm`) and
    series-inductor (`Z_arm * (j IL) = VA - VB`) branch equations of a resonant
    lumped `C-L-C` Pi-section (`1/(w * C_arm) = w * L_arm = Z_arm != 0`) and local
    terminal KCL (`IAB = ICA + IL`, `IBA = ICB - IL`), derives:
    1. Exact terminal current transadmittance `IAB = j VB / Z_arm` and `IBA = j VA / Z_arm`,
    2. Emergent zero internal active-power dissipation `VA . IAB + VB . IBA = 0`,
    3. Exact Boucherot quarter-wave impedance inversion (`Z_in = Z_arm^2 / R_B`)
       with `-90 deg` quadrature phase lag `VB = -(R_B / Z_arm) * (j VA)` when
       terminal `B` is loaded by resistance `R_B`. -/
theorem m146_lumped_pi_arm_boucherot_quarter_wave_inverter {F : Type u} [OrderedField F]
    {Z_arm R_B : F} {VA VB ICA IL ICB IAB IBA : m146_Phasor F}
    (hZ : Z_arm ≠ 0)
    (hRB : R_B ≠ 0)
    (hICA : ICA = m146_pDiv (m146_pJ VA) Z_arm)
    (hICB : ICB = m146_pDiv (m146_pJ VB) Z_arm)
    (hIL : m146_pScale Z_arm (m146_pJ IL) = m146_pSub VA VB)
    (hKCL_A : IAB = m146_pAdd ICA IL)
    (hKCL_B : IBA = m146_pSub ICB IL) :
    IAB = m146_pDiv (m146_pJ VB) Z_arm ∧
    IBA = m146_pDiv (m146_pJ VA) Z_arm ∧
    m146_pDot VA IAB + m146_pDot VB IBA = 0 ∧
    (m146_pAdd IBA (m146_pDiv VB R_B) = m146_pZero →
      VB = m146_pScale (-(R_B / Z_arm)) (m146_pJ VA) ∧
      IAB = m146_pScale (R_B / sq Z_arm) VA) := by
  have hIL_re_eq : Z_arm * (-IL.im) = VA.re - VB.re := congrArg m146_Phasor.re hIL
  have hIL_im_eq : Z_arm * IL.re = VA.im - VB.im := congrArg m146_Phasor.im hIL
  have hIL_re : IL.re = (VA.im - VB.im) / Z_arm :=
    (eq_div_iff_mul_eq hZ).mpr hIL_im_eq
  have hNegIm : -IL.im = (VA.re - VB.re) / Z_arm :=
    (eq_div_iff_mul_eq hZ).mpr hIL_re_eq
  have hIL_im : IL.im = (VB.re - VA.re) / Z_arm := by
    calc
      IL.im = -(-IL.im) := (neg_neg IL.im).symm
      _ = -((VA.re - VB.re) / Z_arm) := by rw [hNegIm]
      _ = (-(VA.re - VB.re)) / Z_arm := m146_neg_div _ Z_arm
      _ = (VB.re - VA.re) / Z_arm := by rw [neg_sub]
  have hIAB : IAB = m146_pDiv (m146_pJ VB) Z_arm := by
    rw [hKCL_A, hICA]
    apply m146_phasor_ext
    · dsimp only [m146_pAdd, m146_pDiv, m146_pJ]
      rw [hIL_re, m146_div_add_div_same]
      have hCancel : (-VA.im) + (VA.im - VB.im) = -VB.im := by
        rw [sub_eq_add_neg, ← add_assoc, neg_add_cancel, zero_add]
      rw [hCancel]
    · dsimp only [m146_pAdd, m146_pDiv, m146_pJ]
      rw [hIL_im, m146_div_add_div_same]
      have hCancel : VA.re + (VB.re - VA.re) = VB.re := by
        rw [add_comm VA.re (VB.re - VA.re), sub_add_cancel]
      rw [hCancel]
  have hIBA : IBA = m146_pDiv (m146_pJ VA) Z_arm := by
    rw [hKCL_B, hICB]
    apply m146_phasor_ext
    · dsimp only [m146_pSub, m146_pDiv, m146_pJ]
      rw [hIL_re, m146_div_sub_div_same]
      have hCancel : (-VB.im) - (VA.im - VB.im) = -VA.im := by
        rw [sub_eq_add_neg (-VB.im) _, sub_eq_add_neg VA.im VB.im, neg_add, neg_neg]
        rw [add_comm (-VA.im) VB.im, ← add_assoc (-VB.im) VB.im (-VA.im), neg_add_cancel, zero_add]
      rw [hCancel]
    · dsimp only [m146_pSub, m146_pDiv, m146_pJ]
      rw [hIL_im, m146_div_sub_div_same]
      have hCancel : VB.re - (VB.re - VA.re) = VA.re := by
        rw [sub_eq_add_neg VB.re _, sub_eq_add_neg VB.re VA.re, neg_add, neg_neg]
        rw [← add_assoc VB.re (-VB.re) VA.re, add_neg_cancel, zero_add]
      rw [hCancel]
  have hLossless : m146_pDot VA IAB + m146_pDot VB IBA = 0 := by
    rw [hIAB, hIBA]
    dsimp only [m146_pDot, m146_pDiv, m146_pJ]
    rw [m146_mul_div_assoc, m146_mul_div_assoc, m146_mul_div_assoc, m146_mul_div_assoc]
    rw [m146_div_add_div_same, m146_div_add_div_same, m146_div_add_div_same]
    have hNumZero :
        ((VA.re * (-VB.im) + VA.im * VB.re) + (VB.re * (-VA.im) + VB.im * VA.re)) = 0 := by
      rw [mul_neg, mul_neg, mul_comm VB.re VA.im, mul_comm VB.im VA.re]
      rw [add_comm (-(VA.im * VB.re)) (VA.re * VB.im)]
      rw [add_add_add_comm (-(VA.re * VB.im)) (VA.im * VB.re) (VA.re * VB.im) (-(VA.im * VB.re))]
      rw [neg_add_cancel, add_neg_cancel, add_zero]
    rw [hNumZero, m146_zero_div]
  have hInv :
      m146_pAdd IBA (m146_pDiv VB R_B) = m146_pZero →
        VB = m146_pScale (-(R_B / Z_arm)) (m146_pJ VA) ∧
        IAB = m146_pScale (R_B / sq Z_arm) VA := by
    intro hLoad
    rw [hIBA] at hLoad
    have hLoadRe : (-VA.im) / Z_arm + VB.re / R_B = 0 := congrArg m146_Phasor.re hLoad
    have hLoadIm : VA.re / Z_arm + VB.im / R_B = 0 := congrArg m146_Phasor.im hLoad
    have hVBreDiv : VB.re / R_B = -((-VA.im) / Z_arm) := eq_neg_of_add_eq_zero hLoadRe
    have hVBimDiv : VB.im / R_B = -(VA.re / Z_arm) := eq_neg_of_add_eq_zero hLoadIm
    have hVB : VB = m146_pScale (-(R_B / Z_arm)) (m146_pJ VA) := by
      apply m146_phasor_ext
      · dsimp only [m146_pScale, m146_pJ]
        calc
          VB.re = R_B * (VB.re / R_B) := (mul_div_cancel_left VB.re hRB).symm
          _ = R_B * (-((-VA.im) / Z_arm)) := by rw [hVBreDiv]
          _ = -(R_B * ((-VA.im) / Z_arm)) := mul_neg R_B _
          _ = -((R_B / Z_arm) * (-VA.im)) := by
                rw [m146_mul_div_assoc R_B (-VA.im) Z_arm]
                rw [div_eq_mul_inv (R_B * (-VA.im)) Z_arm, div_eq_mul_inv R_B Z_arm]
                rw [mul_assoc R_B (-VA.im) (inv Z_arm), mul_comm (-VA.im) (inv Z_arm), ← mul_assoc]
          _ = (-(R_B / Z_arm)) * (-VA.im) := (neg_mul (R_B / Z_arm) (-VA.im)).symm
      · dsimp only [m146_pScale, m146_pJ]
        calc
          VB.im = R_B * (VB.im / R_B) := (mul_div_cancel_left VB.im hRB).symm
          _ = R_B * (-(VA.re / Z_arm)) := by rw [hVBimDiv]
          _ = -(R_B * (VA.re / Z_arm)) := mul_neg R_B _
          _ = -((R_B / Z_arm) * VA.re) := by
                rw [m146_mul_div_assoc R_B VA.re Z_arm]
                rw [div_eq_mul_inv (R_B * VA.re) Z_arm, div_eq_mul_inv R_B Z_arm]
                rw [mul_assoc R_B VA.re (inv Z_arm), mul_comm VA.re (inv Z_arm), ← mul_assoc]
          _ = (-(R_B / Z_arm)) * VA.re := (neg_mul (R_B / Z_arm) VA.re).symm
    have hIAB_inv : IAB = m146_pScale (R_B / sq Z_arm) VA := by
      rw [hIAB, hVB]
      apply m146_phasor_ext
      · dsimp only [m146_pDiv, m146_pJ, m146_pScale, sq]
        have hNegMul : -((-(R_B / Z_arm)) * VA.re) = (R_B / Z_arm) * VA.re := by
          rw [neg_mul, neg_neg]
        rw [hNegMul, mul_comm (R_B / Z_arm) VA.re, m146_mul_div_assoc VA.re R_B Z_arm]
        rw [m146_div_div (VA.re * R_B) hZ hZ, mul_comm VA.re R_B]
        rw [div_eq_mul_inv (R_B * VA.re) (Z_arm * Z_arm), div_eq_mul_inv R_B (Z_arm * Z_arm)]
        rw [mul_assoc R_B VA.re _, mul_comm VA.re _, ← mul_assoc]
      · dsimp only [m146_pDiv, m146_pJ, m146_pScale, sq]
        rw [neg_mul_neg (R_B / Z_arm) VA.im]
        rw [mul_comm (R_B / Z_arm) VA.im, m146_mul_div_assoc VA.im R_B Z_arm]
        rw [m146_div_div (VA.im * R_B) hZ hZ, mul_comm VA.im R_B]
        rw [div_eq_mul_inv (R_B * VA.im) (Z_arm * Z_arm), div_eq_mul_inv R_B (Z_arm * Z_arm)]
        rw [mul_assoc R_B VA.im _, mul_comm VA.im _, ← mul_assoc]
    exact ⟨hVB, hIAB_inv⟩
  exact ⟨hIAB, hIBA, hLossless, hInv⟩

-- ============================================================================
-- THEOREM 2: LOSSLESS RECIPROCAL 3-PORT SIMULTANEOUS-MATCH IMPOSSIBILITY
-- ============================================================================

structure m146_Wave3 (F : Type u) where
  w1 : m146_Phasor F
  w2 : m146_Phasor F
  w3 : m146_Phasor F

structure m146_SMatrix3 (F : Type u) where
  s11 : m146_Phasor F
  s12 : m146_Phasor F
  s13 : m146_Phasor F
  s21 : m146_Phasor F
  s22 : m146_Phasor F
  s23 : m146_Phasor F
  s31 : m146_Phasor F
  s32 : m146_Phasor F
  s33 : m146_Phasor F

def m146_scatter3 {F : Type u} [OrderedField F]
    (S : m146_SMatrix3 F) (a1 a2 a3 : m146_Phasor F) : m146_Wave3 F :=
  { w1 := m146_pAdd (m146_pAdd (m146_pMul S.s11 a1) (m146_pMul S.s12 a2)) (m146_pMul S.s13 a3),
    w2 := m146_pAdd (m146_pAdd (m146_pMul S.s21 a1) (m146_pMul S.s22 a2)) (m146_pMul S.s23 a3),
    w3 := m146_pAdd (m146_pAdd (m146_pMul S.s31 a1) (m146_pMul S.s32 a2)) (m146_pMul S.s33 a3) }

def m146_IsReciprocal3 {F : Type u} (S : m146_SMatrix3 F) : Prop :=
  S.s12 = S.s21 ∧ S.s13 = S.s31 ∧ S.s23 = S.s32

/-- Operational wave-power losslessness (`sum |b_p|^2 = sum |a_p|^2`, zero internal dissipation). -/
def m146_IsLossless3 {F : Type u} [OrderedField F] (S : m146_SMatrix3 F) : Prop :=
  ∀ a1 a2 a3 : m146_Phasor F,
    let b := m146_scatter3 S a1 a2 a3
    (m146_pNormSq b.w1 + m146_pNormSq b.w2) + m146_pNormSq b.w3 =
      (m146_pNormSq a1 + m146_pNormSq a2) + m146_pNormSq a3

private theorem m146_pMul_one {F : Type u} [OrderedField F] (u : m146_Phasor F) :
    m146_pMul u m146_pOne = u := by
  apply m146_phasor_ext
  · dsimp only [m146_pMul, m146_pOne]
    rw [mul_one, mul_zero, sub_zero]
  · dsimp only [m146_pMul, m146_pOne]
    rw [mul_zero, mul_one, zero_add]

private theorem m146_pMul_unitJ {F : Type u} [OrderedField F] (u : m146_Phasor F) :
    m146_pMul u m146_pUnitJ = m146_pJ u := by
  apply m146_phasor_ext
  · dsimp only [m146_pMul, m146_pUnitJ, m146_pJ]
    rw [mul_zero, mul_one, sub_eq_add_neg, zero_add]
  · dsimp only [m146_pMul, m146_pUnitJ, m146_pJ]
    rw [mul_one, mul_zero, add_zero]

private theorem m146_pMul_zero {F : Type u} [OrderedField F] (u : m146_Phasor F) :
    m146_pMul u m146_pZero = m146_pZero := by
  apply m146_phasor_ext
  · dsimp only [m146_pMul, m146_pZero]
    rw [mul_zero, mul_zero, sub_self]
  · dsimp only [m146_pMul, m146_pZero]
    rw [mul_zero, mul_zero, add_zero]

private theorem m146_pAdd_zero_right {F : Type u} [OrderedField F] (u : m146_Phasor F) :
    m146_pAdd u m146_pZero = u :=
  m146_phasor_ext (add_zero u.re) (add_zero u.im)

private theorem m146_pAdd_zero_left {F : Type u} [OrderedField F] (u : m146_Phasor F) :
    m146_pAdd m146_pZero u = u :=
  m146_phasor_ext (zero_add u.re) (zero_add u.im)

private theorem m146_pNormSq_zero {F : Type u} [OrderedField F] :
    m146_pNormSq (m146_pZero : m146_Phasor F) = 0 := by
  dsimp only [m146_pNormSq, m146_pZero, sq]
  rw [mul_zero, add_zero]

private theorem m146_pNormSq_one {F : Type u} [OrderedField F] :
    m146_pNormSq (m146_pOne : m146_Phasor F) = 1 := by
  dsimp only [m146_pNormSq, m146_pOne, sq]
  rw [mul_one, mul_zero, add_zero]

private theorem m146_pNormSq_unitJ {F : Type u} [OrderedField F] :
    m146_pNormSq (m146_pUnitJ : m146_Phasor F) = 1 := by
  dsimp only [m146_pNormSq, m146_pUnitJ, sq]
  rw [mul_zero, mul_one, zero_add]

private theorem m146_half_add_half {F : Type u} [OrderedField F] :
    (1 : F) / 2 + 1 / 2 = 1 := by
  rw [m146_div_add_div_same]
  have h11 : (1 : F) + 1 = 2 := rfl
  rw [h11]
  exact m146_div_self two_ne_zero

/-- **Theorem 2 (`m146_lossless_reciprocal_three_port_simultaneous_match_impossibility`)**:
    Over ANY `OrderedField F`, for any reciprocal (`S^T = S`), lossless (`sum |b_p|^2 = sum |a_p|^2`)
    3-port scattering junction:
    1. Equal power division `|S21|^2 = 1/2` forces `|S22|^2 + |S23|^2 = 1/2` (so output match
       `S22 = (0,0)` forces `|S23|^2 = 1/2` crosstalk, and isolation `S23 = (0,0)` forces
       `|S22|^2 = 1/2` output reflection),
    2. Simultaneous 3-port reflectionless matching (`S11 = (0,0), S22 = (0,0), S33 = (0,0)`)
       is strictly impossible (`False`), establishing the constructive necessity of
       Wilkinson's odd-mode dissipative bridge resistor `R_iso`. -/
theorem m146_lossless_reciprocal_three_port_simultaneous_match_impossibility
    {F : Type u} [OrderedField F] (S : m146_SMatrix3 F)
    (hRecip : m146_IsReciprocal3 S)
    (hLossless : m146_IsLossless3 S) :
    (m146_pNormSq S.s21 = 1 / 2 →
      m146_pNormSq S.s22 + m146_pNormSq S.s23 = 1 / 2 ∧
      (S.s22 = m146_pZero → m146_pNormSq S.s23 = 1 / 2) ∧
      (S.s23 = m146_pZero → m146_pNormSq S.s22 = 1 / 2)) ∧
    (S.s11 = m146_pZero → S.s22 = m146_pZero → S.s33 = m146_pZero → False) := by
  have hCol1 : (m146_pNormSq S.s11 + m146_pNormSq S.s21) + m146_pNormSq S.s31 = 1 := by
    have h := hLossless m146_pOne m146_pZero m146_pZero
    dsimp only [m146_scatter3] at h
    rw [m146_pMul_one, m146_pMul_zero, m146_pMul_zero, m146_pAdd_zero_right, m146_pAdd_zero_right] at h
    rw [m146_pMul_one, m146_pMul_zero, m146_pMul_zero, m146_pAdd_zero_right, m146_pAdd_zero_right] at h
    rw [m146_pMul_one, m146_pMul_zero, m146_pMul_zero, m146_pAdd_zero_right, m146_pAdd_zero_right] at h
    rw [m146_pNormSq_one, m146_pNormSq_zero, add_zero, add_zero] at h
    exact h
  have hCol2 : (m146_pNormSq S.s12 + m146_pNormSq S.s22) + m146_pNormSq S.s32 = 1 := by
    have h := hLossless m146_pZero m146_pOne m146_pZero
    dsimp only [m146_scatter3] at h
    rw [m146_pMul_zero, m146_pMul_one, m146_pMul_zero, m146_pAdd_zero_left, m146_pAdd_zero_right] at h
    rw [m146_pMul_zero, m146_pMul_one, m146_pMul_zero, m146_pAdd_zero_left, m146_pAdd_zero_right] at h
    rw [m146_pMul_zero, m146_pMul_one, m146_pMul_zero, m146_pAdd_zero_left, m146_pAdd_zero_right] at h
    rw [m146_pNormSq_zero, m146_pNormSq_one, zero_add, add_zero] at h
    exact h
  have hCol3 : (m146_pNormSq S.s13 + m146_pNormSq S.s23) + m146_pNormSq S.s33 = 1 := by
    have h := hLossless m146_pZero m146_pZero m146_pOne
    dsimp only [m146_scatter3] at h
    rw [m146_pMul_zero, m146_pMul_zero, m146_pMul_one, m146_pAdd_zero_left, m146_pAdd_zero_left] at h
    rw [m146_pMul_zero, m146_pMul_zero, m146_pMul_one, m146_pAdd_zero_left, m146_pAdd_zero_left] at h
    rw [m146_pMul_zero, m146_pMul_zero, m146_pMul_one, m146_pAdd_zero_left, m146_pAdd_zero_left] at h
    rw [m146_pNormSq_zero, m146_pNormSq_one, add_zero, zero_add] at h
    exact h

  have hPart1 :
      m146_pNormSq S.s21 = 1 / 2 →
        m146_pNormSq S.s22 + m146_pNormSq S.s23 = 1 / 2 ∧
        (S.s22 = m146_pZero → m146_pNormSq S.s23 = 1 / 2) ∧
        (S.s23 = m146_pZero → m146_pNormSq S.s22 = 1 / 2) := by
    intro hHalf
    have hC2 : (m146_pNormSq S.s21 + m146_pNormSq S.s22) + m146_pNormSq S.s23 = 1 := by
      rw [← hRecip.1, hRecip.2.2]
      exact hCol2
    have hOneSplit : (1 : F) / 2 + 1 / 2 = 1 := m146_half_add_half
    have hSum : m146_pNormSq S.s22 + m146_pNormSq S.s23 = 1 / 2 := by
      apply add_left_cancel (a := (1 : F) / 2)
      calc
        (1 : F) / 2 + (m146_pNormSq S.s22 + m146_pNormSq S.s23)
          = (m146_pNormSq S.s21 + m146_pNormSq S.s22) + m146_pNormSq S.s23 := by
              rw [hHalf, add_assoc]
        _ = (1 : F) := hC2
        _ = (1 : F) / 2 + 1 / 2 := hOneSplit.symm
    have hZ22 : S.s22 = m146_pZero → m146_pNormSq S.s23 = 1 / 2 := by
      intro h22
      rw [h22, m146_pNormSq_zero, zero_add] at hSum
      exact hSum
    have hZ23 : S.s23 = m146_pZero → m146_pNormSq S.s22 = 1 / 2 := by
      intro h23
      rw [h23, m146_pNormSq_zero, add_zero] at hSum
      exact hSum
    exact ⟨hSum, hZ22, hZ23⟩

  have hPart2 : S.s11 = m146_pZero → S.s22 = m146_pZero → S.s33 = m146_pZero → False := by
    intro h11 h22 h33
    have hU1 : m146_pNormSq S.s12 + m146_pNormSq S.s13 = 1 := by
      rw [hRecip.1, hRecip.2.1]
      have hc1 := hCol1
      rw [h11, m146_pNormSq_zero, zero_add] at hc1
      exact hc1
    have hU2 : m146_pNormSq S.s12 + m146_pNormSq S.s23 = 1 := by
      rw [hRecip.2.2]
      have hc2 := hCol2
      rw [h22, m146_pNormSq_zero, add_zero] at hc2
      exact hc2
    have hU3 : m146_pNormSq S.s13 + m146_pNormSq S.s23 = 1 := by
      have hc3 := hCol3
      rw [h33, m146_pNormSq_zero, add_zero] at hc3
      exact hc3
    have hTwoS13 : 2 * m146_pNormSq S.s13 = 1 := by
      calc
        2 * m146_pNormSq S.s13
          = (1 + 1) * m146_pNormSq S.s13 := rfl
        _ = m146_pNormSq S.s13 + m146_pNormSq S.s13 := by rw [add_mul, one_mul]
        _ = ((m146_pNormSq S.s12 + m146_pNormSq S.s13) + (m146_pNormSq S.s13 + m146_pNormSq S.s23)) -
              (m146_pNormSq S.s12 + m146_pNormSq S.s23) := by
            rw [add_comm (m146_pNormSq S.s12) (m146_pNormSq S.s13)]
            rw [add_add_add_comm (m146_pNormSq S.s13) (m146_pNormSq S.s12) (m146_pNormSq S.s13) (m146_pNormSq S.s23)]
            rw [add_sub_cancel]
        _ = (1 + 1) - 1 := by rw [hU1, hU3, hU2]
        _ = 1 := add_sub_cancel 1 1
    have hTwoS23 : 2 * m146_pNormSq S.s23 = 1 := by
      calc
        2 * m146_pNormSq S.s23
          = (1 + 1) * m146_pNormSq S.s23 := rfl
        _ = m146_pNormSq S.s23 + m146_pNormSq S.s23 := by rw [add_mul, one_mul]
        _ = ((m146_pNormSq S.s12 + m146_pNormSq S.s23) + (m146_pNormSq S.s13 + m146_pNormSq S.s23)) -
              (m146_pNormSq S.s12 + m146_pNormSq S.s13) := by
            rw [add_add_add_comm (m146_pNormSq S.s12) (m146_pNormSq S.s23) (m146_pNormSq S.s13) (m146_pNormSq S.s23)]
            rw [add_comm (m146_pNormSq S.s12 + m146_pNormSq S.s13) _]
            rw [add_sub_cancel]
        _ = (1 + 1) - 1 := by rw [hU2, hU3, hU1]
        _ = 1 := add_sub_cancel 1 1
    have hTestRe : 2 * m146_pDot S.s13 S.s23 = 0 := by
      have h := hLossless m146_pOne m146_pOne m146_pZero
      dsimp only [m146_scatter3] at h
      rw [h11, h22, h33, ← hRecip.1, ← hRecip.2.1, ← hRecip.2.2] at h
      rw [m146_pMul_one m146_pZero, m146_pMul_one S.s12, m146_pMul_one S.s13, m146_pMul_one S.s23] at h
      rw [m146_pMul_zero S.s13, m146_pMul_zero S.s23, m146_pMul_zero m146_pZero] at h
      rw [m146_pAdd_zero_left, m146_pAdd_zero_right, m146_pAdd_zero_right, m146_pAdd_zero_right] at h
      rw [m146_pNormSq_one, m146_pNormSq_zero, add_zero] at h
      rw [m146_pNormSq_pAdd_expand S.s13 S.s23] at h
      have hRearr :
          (m146_pNormSq S.s12 + m146_pNormSq S.s12) + ((m146_pNormSq S.s13 + m146_pNormSq S.s23) + 2 * m146_pDot S.s13 S.s23) =
            ((m146_pNormSq S.s12 + m146_pNormSq S.s13) + (m146_pNormSq S.s12 + m146_pNormSq S.s23)) +
              2 * m146_pDot S.s13 S.s23 := by
        rw [← add_assoc (m146_pNormSq S.s12 + m146_pNormSq S.s12) _ _]
        rw [add_add_add_comm (m146_pNormSq S.s12) (m146_pNormSq S.s12) (m146_pNormSq S.s13) (m146_pNormSq S.s23)]
      rw [hRearr, hU1, hU2] at h
      have hRhs : (1 : F) + 1 = (1 + 1) + 0 := (add_zero (1 + 1)).symm
      exact add_left_cancel (h.trans hRhs)
    have hTestIm : 2 * m146_pDot S.s13 (m146_pJ S.s23) = 0 := by
      have h := hLossless m146_pOne m146_pUnitJ m146_pZero
      dsimp only [m146_scatter3] at h
      rw [h11, h22, h33, ← hRecip.1, ← hRecip.2.1, ← hRecip.2.2] at h
      rw [m146_pMul_one m146_pZero, m146_pMul_one S.s12, m146_pMul_one S.s13] at h
      rw [m146_pMul_unitJ S.s12, m146_pMul_unitJ m146_pZero, m146_pMul_unitJ S.s23, m146_pJ_zero] at h
      rw [m146_pMul_zero S.s13, m146_pMul_zero S.s23, m146_pMul_zero m146_pZero] at h
      rw [m146_pAdd_zero_left, m146_pAdd_zero_right, m146_pAdd_zero_right, m146_pAdd_zero_right, m146_pAdd_zero_right] at h
      rw [m146_pNormSq_one, m146_pNormSq_unitJ, m146_pNormSq_zero, add_zero] at h
      rw [m146_pNormSq_pJ S.s12, m146_pNormSq_pAdd_expand S.s13 (m146_pJ S.s23), m146_pNormSq_pJ S.s23] at h
      have hRearr :
          (m146_pNormSq S.s12 + m146_pNormSq S.s12) +
              ((m146_pNormSq S.s13 + m146_pNormSq S.s23) + 2 * m146_pDot S.s13 (m146_pJ S.s23)) =
            ((m146_pNormSq S.s12 + m146_pNormSq S.s13) + (m146_pNormSq S.s12 + m146_pNormSq S.s23)) +
              2 * m146_pDot S.s13 (m146_pJ S.s23) := by
        rw [← add_assoc (m146_pNormSq S.s12 + m146_pNormSq S.s12) _ _]
        rw [add_add_add_comm (m146_pNormSq S.s12) (m146_pNormSq S.s12) (m146_pNormSq S.s13) (m146_pNormSq S.s23)]
      rw [hRearr, hU1, hU2] at h
      have hRhs : (1 : F) + 1 = (1 + 1) + 0 := (add_zero (1 + 1)).symm
      exact add_left_cancel (h.trans hRhs)
    have hDot1 : m146_pDot S.s13 S.s23 = 0 :=
      m146_eq_of_mul_left_cancel two_ne_zero (hTestRe.trans (mul_zero 2).symm)
    have hDot2 : m146_pDot S.s13 (m146_pJ S.s23) = 0 :=
      m146_eq_of_mul_left_cancel two_ne_zero (hTestIm.trans (mul_zero 2).symm)
    have hProdZero : m146_pMul (m146_pConj S.s13) S.s23 = m146_pZero := by
      apply m146_phasor_ext
      · dsimp only [m146_pMul, m146_pConj, m146_pZero]
        rw [neg_mul, sub_eq_add_neg, neg_neg]
        exact hDot1
      · dsimp only [m146_pMul, m146_pConj, m146_pZero]
        have hIm : S.s13.re * S.s23.im + (-S.s13.im) * S.s23.re = -(m146_pDot S.s13 (m146_pJ S.s23)) := by
          dsimp only [m146_pDot, m146_pJ]
          rw [mul_neg, neg_add, neg_neg, neg_mul, add_comm]
        rw [hIm, hDot2, neg_zero]
    have hConjNorm : m146_pNormSq (m146_pConj S.s13) = m146_pNormSq S.s13 := by
      dsimp only [m146_pNormSq, m146_pConj]
      rw [m146_sq_neg]
    have hBF := m146_brahmagupta_fibonacci (m146_pConj S.s13) S.s23
    rw [hProdZero, m146_pNormSq_zero, hConjNorm] at hBF
    have hOneEqZero : (1 : F) = 0 := by
      calc
        (1 : F) = 1 * 1 := (mul_one 1).symm
        _ = (2 * m146_pNormSq S.s13) * (2 * m146_pNormSq S.s23) := by rw [hTwoS13, hTwoS23]
        _ = (2 * 2) * (m146_pNormSq S.s13 * m146_pNormSq S.s23) := mul_mul_mul_comm _ _ _ _
        _ = (2 * 2) * 0 := by rw [← hBF]
        _ = 0 := mul_zero (2 * 2)
    exact ne_of_gt OrderedField.zero_lt_one hOneEqZero
  exact ⟨hPart1, hPart2⟩

-- ============================================================================
-- LAYER 2: LUMPED-PI 3-PORT WILKINSON NODAL KCL, TELLEGEN BALANCE & UNIQUENESS
-- ============================================================================

structure m146_WilkinsonNet (F : Type u) where
  R1    : F
  R2    : F
  R3    : F
  Z2    : F
  Z3    : F
  R_iso : F

structure m146_Port3Phasor (F : Type u) where
  p1 : m146_Phasor F
  p2 : m146_Phasor F
  p3 : m146_Phasor F

def m146_WilkinsonPos {F : Type u} [OrderedField F] (W : m146_WilkinsonNet F) : Prop :=
  (0 : F) < W.R1 ∧ (0 : F) < W.R2 ∧ (0 : F) < W.R3 ∧
  (0 : F) < W.Z2 ∧ (0 : F) < W.Z3 ∧ (0 : F) < W.R_iso

/-- Raw 3-node Kirchhoff Current Law of the lumped-Pi Wilkinson junction with Thevenin sources `Vs`. -/
def m146_WilkinsonKCL {F : Type u} [OrderedField F]
    (W : m146_WilkinsonNet F) (Vs V : m146_Port3Phasor F) : Prop :=
  m146_pAdd (m146_pAdd (m146_pDiv (m146_pSub V.p1 Vs.p1) W.R1) (m146_pDiv (m146_pJ V.p2) W.Z2))
    (m146_pDiv (m146_pJ V.p3) W.Z3) = m146_pZero ∧
  m146_pAdd (m146_pAdd (m146_pDiv (m146_pSub V.p2 Vs.p2) W.R2) (m146_pDiv (m146_pJ V.p1) W.Z2))
    (m146_pDiv (m146_pSub V.p2 V.p3) W.R_iso) = m146_pZero ∧
  m146_pAdd (m146_pAdd (m146_pDiv (m146_pSub V.p3 Vs.p3) W.R3) (m146_pDiv (m146_pJ V.p1) W.Z3))
    (m146_pDiv (m146_pSub V.p3 V.p2) W.R_iso) = m146_pZero

private theorem m146_port3_ext {F : Type u} {u v : m146_Port3Phasor F}
    (h1 : u.p1 = v.p1) (h2 : u.p2 = v.p2) (h3 : u.p3 = v.p3) : u = v := by
  cases u with
  | mk a1 a2 a3 =>
      cases v with
      | mk b1 b2 b3 =>
          dsimp only at h1 h2 h3
          rw [h1, h2, h3]

private theorem m146_pDot_zero_right {F : Type u} [OrderedField F] (u : m146_Phasor F) :
    m146_pDot u m146_pZero = 0 := by
  dsimp only [m146_pDot, m146_pZero]
  rw [mul_zero, mul_zero, add_zero]

private theorem m146_pDot_add_right {F : Type u} [OrderedField F] (u a b : m146_Phasor F) :
    m146_pDot u (m146_pAdd a b) = m146_pDot u a + m146_pDot u b := by
  dsimp only [m146_pDot, m146_pAdd]
  rw [mul_add, mul_add, add_add_add_comm]

private theorem m146_reactive_pair_dot_zero {F : Type u} [OrderedField F]
    (u v : m146_Phasor F) (Z : F) :
    m146_pDot u (m146_pDiv (m146_pJ v) Z) + m146_pDot v (m146_pDiv (m146_pJ u) Z) = 0 := by
  dsimp only [m146_pDot, m146_pDiv, m146_pJ]
  rw [m146_mul_div_assoc, m146_mul_div_assoc, m146_mul_div_assoc, m146_mul_div_assoc]
  rw [m146_div_add_div_same, m146_div_add_div_same, m146_div_add_div_same]
  have hNum : ((u.re * (-v.im) + u.im * v.re) + (v.re * (-u.im) + v.im * u.re)) = 0 := by
    rw [mul_neg, mul_neg, mul_comm v.re u.im, mul_comm v.im u.re]
    rw [add_comm (-(u.im * v.re)) (u.re * v.im)]
    rw [add_add_add_comm (-(u.re * v.im)) (u.im * v.re) (u.re * v.im) (-(u.im * v.re))]
    rw [neg_add_cancel, add_neg_cancel, add_zero]
  rw [hNum, m146_zero_div]

private theorem m146_bridge_pair_dot {F : Type u} [OrderedField F]
    (u v : m146_Phasor F) (R : F) :
    m146_pDot u (m146_pDiv (m146_pSub u v) R) + m146_pDot v (m146_pDiv (m146_pSub v u) R) =
      m146_pNormSq (m146_pSub u v) / R := by
  dsimp only [m146_pDot, m146_pDiv, m146_pSub, m146_pNormSq, sq]
  rw [m146_mul_div_assoc, m146_mul_div_assoc, m146_mul_div_assoc, m146_mul_div_assoc]
  rw [m146_div_add_div_same, m146_div_add_div_same, m146_div_add_div_same]
  have h1d : ∀ (a b : F), a * (a - b) + b * (b - a) = (a - b) * (a - b) := by
    intro a b
    have hNeg : b * (b - a) = (-b) * (a - b) := by
      rw [← neg_sub a b, mul_neg, neg_mul]
    rw [hNeg, ← add_mul, ← sub_eq_add_neg]
  rw [add_add_add_comm (u.re * (u.re - v.re)) (u.im * (u.im - v.im)) (v.re * (v.re - u.re)) (v.im * (v.im - u.im))]
  rw [h1d u.re v.re, h1d u.im v.im]

private theorem m146_port_dot_neg {F : Type u} [OrderedField F]
    (Vp Vsp : m146_Phasor F) (R : F) :
    m146_pDot Vp (m146_pDiv (m146_pSub Vp Vsp) R) =
      -(m146_pDot Vp (m146_pDiv (m146_pSub Vsp Vp) R)) := by
  dsimp only [m146_pDot, m146_pDiv, m146_pSub]
  rw [m146_mul_div_assoc, m146_mul_div_assoc, m146_mul_div_assoc, m146_mul_div_assoc]
  rw [m146_div_add_div_same, m146_div_add_div_same, m146_neg_div]
  rw [← neg_sub Vsp.re Vp.re, ← neg_sub Vsp.im Vp.im, mul_neg, mul_neg, ← neg_add]

/-- **Theorem 3 (`m146_wilkinson_nodal_kcl_uniqueness_and_tellegen_balance`)**:
    For ANY lumped-Pi 3-port Wilkinson junction with positive parameters `R1, R2, R3, Z2, Z3, R_iso > 0`:
    1. Emergent Global Active-Power Balance: total active power entering from all three ports
       equals the exact non-negative Joule power dissipated in the floating bridge resistor `R_iso`,
    2. Unconditional Nodal KCL Uniqueness: any two nodal solutions `V` and `V'` under the same
       Thevenin source vector `Vs` satisfy `V = V'`,
    3. Exact Scattering Wave-Power Identity: `(|Vs/2|^2 - |V - Vs/2|^2) / R = V . ((Vs - V) / R)`. -/
theorem m146_wilkinson_nodal_kcl_uniqueness_and_tellegen_balance {F : Type u} [OrderedField F]
    (W : m146_WilkinsonNet F) (Vs : m146_Port3Phasor F)
    (hPos : m146_WilkinsonPos W) :
    (∀ V : m146_Port3Phasor F, m146_WilkinsonKCL W Vs V →
      ((m146_pDot V.p1 (m146_pDiv (m146_pSub Vs.p1 V.p1) W.R1) +
        m146_pDot V.p2 (m146_pDiv (m146_pSub Vs.p2 V.p2) W.R2)) +
        m146_pDot V.p3 (m146_pDiv (m146_pSub Vs.p3 V.p3) W.R3) =
          m146_resPower (m146_pSub V.p2 V.p3) W.R_iso) ∧
      (0 : F) ≤ m146_resPower (m146_pSub V.p2 V.p3) W.R_iso) ∧
    (∀ V V' : m146_Port3Phasor F,
      m146_WilkinsonKCL W Vs V → m146_WilkinsonKCL W Vs V' → V = V') ∧
    (∀ (Vp Vsp : m146_Phasor F) (Rp : F), Rp ≠ 0 →
      (m146_pNormSq (m146_pDiv Vsp 2) - m146_pNormSq (m146_reflPhasor Vp Vsp)) / Rp =
        m146_pDot Vp (m146_pDiv (m146_pSub Vsp Vp) Rp)) := by
  have hTellegenAny : ∀ (Src U : m146_Port3Phasor F), m146_WilkinsonKCL W Src U →
      (m146_pDot U.p1 (m146_pDiv (m146_pSub Src.p1 U.p1) W.R1) +
       m146_pDot U.p2 (m146_pDiv (m146_pSub Src.p2 U.p2) W.R2)) +
       m146_pDot U.p3 (m146_pDiv (m146_pSub Src.p3 U.p3) W.R3) =
        m146_resPower (m146_pSub U.p2 U.p3) W.R_iso := by
    intro Src U hK
    have hD1 : m146_pDot U.p1
        (m146_pAdd (m146_pAdd (m146_pDiv (m146_pSub U.p1 Src.p1) W.R1) (m146_pDiv (m146_pJ U.p2) W.Z2))
          (m146_pDiv (m146_pJ U.p3) W.Z3)) = 0 := by
      rw [hK.1, m146_pDot_zero_right]
    have hD2 : m146_pDot U.p2
        (m146_pAdd (m146_pAdd (m146_pDiv (m146_pSub U.p2 Src.p2) W.R2) (m146_pDiv (m146_pJ U.p1) W.Z2))
          (m146_pDiv (m146_pSub U.p2 U.p3) W.R_iso)) = 0 := by
      rw [hK.2.1, m146_pDot_zero_right]
    have hD3 : m146_pDot U.p3
        (m146_pAdd (m146_pAdd (m146_pDiv (m146_pSub U.p3 Src.p3) W.R3) (m146_pDiv (m146_pJ U.p1) W.Z3))
          (m146_pDiv (m146_pSub U.p3 U.p2) W.R_iso)) = 0 := by
      rw [hK.2.2, m146_pDot_zero_right]
    rw [m146_pDot_add_right, m146_pDot_add_right] at hD1
    rw [m146_pDot_add_right, m146_pDot_add_right] at hD2
    rw [m146_pDot_add_right, m146_pDot_add_right] at hD3
    let P1 := m146_pDot U.p1 (m146_pDiv (m146_pSub Src.p1 U.p1) W.R1)
    let P2 := m146_pDot U.p2 (m146_pDiv (m146_pSub Src.p2 U.p2) W.R2)
    let P3 := m146_pDot U.p3 (m146_pDiv (m146_pSub Src.p3 U.p3) W.R3)
    rw [m146_port_dot_neg U.p1 Src.p1 W.R1] at hD1
    rw [m146_port_dot_neg U.p2 Src.p2 W.R2] at hD2
    rw [m146_port_dot_neg U.p3 Src.p3 W.R3] at hD3
    have hSumZero :
        (((-P1 + m146_pDot U.p1 (m146_pDiv (m146_pJ U.p2) W.Z2)) + m146_pDot U.p1 (m146_pDiv (m146_pJ U.p3) W.Z3)) +
         ((-P2 + m146_pDot U.p2 (m146_pDiv (m146_pJ U.p1) W.Z2)) + m146_pDot U.p2 (m146_pDiv (m146_pSub U.p2 U.p3) W.R_iso))) +
        ((-P3 + m146_pDot U.p3 (m146_pDiv (m146_pJ U.p1) W.Z3)) + m146_pDot U.p3 (m146_pDiv (m146_pSub U.p3 U.p2) W.R_iso)) = 0 := by
      rw [hD1, hD2, hD3, add_zero, add_zero]
    have hGroup12 :
        ((-P1 + m146_pDot U.p1 (m146_pDiv (m146_pJ U.p2) W.Z2)) + m146_pDot U.p1 (m146_pDiv (m146_pJ U.p3) W.Z3)) +
        ((-P2 + m146_pDot U.p2 (m146_pDiv (m146_pJ U.p1) W.Z2)) + m146_pDot U.p2 (m146_pDiv (m146_pSub U.p2 U.p3) W.R_iso)) =
          (-P1 + -P2) + (m146_pDot U.p1 (m146_pDiv (m146_pJ U.p3) W.Z3) + m146_pDot U.p2 (m146_pDiv (m146_pSub U.p2 U.p3) W.R_iso)) := by
      rw [add_add_add_comm (-P1 + m146_pDot U.p1 (m146_pDiv (m146_pJ U.p2) W.Z2)) _
            (-P2 + m146_pDot U.p2 (m146_pDiv (m146_pJ U.p1) W.Z2)) _]
      rw [add_add_add_comm (-P1) _ (-P2) _]
      rw [m146_reactive_pair_dot_zero U.p1 U.p2 W.Z2, add_zero]
    rw [hGroup12] at hSumZero
    have hGroup3 :
        ((-P1 + -P2) + (m146_pDot U.p1 (m146_pDiv (m146_pJ U.p3) W.Z3) + m146_pDot U.p2 (m146_pDiv (m146_pSub U.p2 U.p3) W.R_iso))) +
        ((-P3 + m146_pDot U.p3 (m146_pDiv (m146_pJ U.p1) W.Z3)) + m146_pDot U.p3 (m146_pDiv (m146_pSub U.p3 U.p2) W.R_iso)) =
          ((-P1 + -P2) + -P3) + m146_resPower (m146_pSub U.p2 U.p3) W.R_iso := by
      rw [add_add_add_comm (-P1 + -P2) _ (-P3 + m146_pDot U.p3 (m146_pDiv (m146_pJ U.p1) W.Z3)) _]
      rw [← add_assoc (-P1 + -P2) (-P3) _]
      rw [add_assoc (m146_pDot U.p1 (m146_pDiv (m146_pJ U.p3) W.Z3)) _ _]
      rw [add_assoc ((-P1 + -P2) + -P3) (m146_pDot U.p3 (m146_pDiv (m146_pJ U.p1) W.Z3)) _]
      rw [← add_assoc (m146_pDot U.p3 (m146_pDiv (m146_pJ U.p1) W.Z3))
            (m146_pDot U.p1 (m146_pDiv (m146_pJ U.p3) W.Z3)) _]
      rw [m146_reactive_pair_dot_zero U.p3 U.p1 W.Z3, zero_add]
      rw [m146_bridge_pair_dot U.p2 U.p3 W.R_iso]
      rfl
    rw [hGroup3, ← neg_add P1 P2, ← neg_add (P1 + P2) P3] at hSumZero
    exact ((eq_neg_of_add_eq_zero hSumZero).trans (neg_neg _)).symm

  have hPart1 : ∀ V : m146_Port3Phasor F, m146_WilkinsonKCL W Vs V →
      ((m146_pDot V.p1 (m146_pDiv (m146_pSub Vs.p1 V.p1) W.R1) +
        m146_pDot V.p2 (m146_pDiv (m146_pSub Vs.p2 V.p2) W.R2)) +
        m146_pDot V.p3 (m146_pDiv (m146_pSub Vs.p3 V.p3) W.R3) =
          m146_resPower (m146_pSub V.p2 V.p3) W.R_iso) ∧
      (0 : F) ≤ m146_resPower (m146_pSub V.p2 V.p3) W.R_iso := by
    intro V hK
    have hNonneg : (0 : F) ≤ m146_resPower (m146_pSub V.p2 V.p3) W.R_iso := by
      dsimp only [m146_resPower]
      rw [div_eq_mul_inv]
      exact mul_nonneg (m146_pNormSq_nonneg _) (le_of_lt (inv_pos hPos.2.2.2.2.2))
    exact ⟨hTellegenAny Vs V hK, hNonneg⟩

  have hPart2 : ∀ V V' : m146_Port3Phasor F,
      m146_WilkinsonKCL W Vs V → m146_WilkinsonKCL W Vs V' → V = V' := by
    intro V V' hKV hKV'
    let D : m146_Port3Phasor F :=
      { p1 := m146_pSub V.p1 V'.p1, p2 := m146_pSub V.p2 V'.p2, p3 := m146_pSub V.p3 V'.p3 }
    let Zsrc : m146_Port3Phasor F :=
      { p1 := m146_pZero, p2 := m146_pZero, p3 := m146_pZero }
    have hSubRow : ∀ (a1 a2 s R b1 b2 Zb c1 c2 Zc : F),
        ((a1 - s) / R + b1 / Zb) + c1 / Zc = 0 →
        ((a2 - s) / R + b2 / Zb) + c2 / Zc = 0 →
        (((a1 - a2) - 0) / R + (b1 - b2) / Zb) + (c1 - c2) / Zc = 0 := by
      intro a1 a2 s R b1 b2 Zb c1 c2 Zc h1 h2
      rw [sub_zero, ← m146_div_sub_div_same b1 b2 Zb, ← m146_div_sub_div_same c1 c2 Zc]
      have hSubS : (a1 - a2) / R = (a1 - s) / R - (a2 - s) / R := by
        rw [m146_div_sub_div_same]
        have hAlg : (a1 - s) - (a2 - s) = a1 - a2 := by
          rw [sub_eq_add_neg (a1 - s) (a2 - s), sub_eq_add_neg a1 s, sub_eq_add_neg a2 s]
          rw [neg_add, neg_neg, add_add_add_comm, neg_add_cancel, add_zero, ← sub_eq_add_neg]
        rw [hAlg]
      rw [hSubS, sub_add_sub_comm, sub_add_sub_comm, h1, h2, sub_self]
    have hNegDiff : ∀ (x1 x2 : F), -(x1 - x2) = (-x1) - (-x2) := by
      intro x1 x2
      rw [sub_eq_add_neg x1 x2, neg_add, sub_eq_add_neg (-x1) (-x2)]
    have hSubBridge : ∀ (u1 u2 v1 v2 : F), (u1 - u2) - (v1 - v2) = (u1 - v1) - (u2 - v2) := by
      intro u1 u2 v1 v2
      rw [sub_eq_add_neg (u1 - u2) (v1 - v2), sub_eq_add_neg u1 u2, sub_eq_add_neg v1 v2]
      rw [neg_add, neg_neg, add_add_add_comm, ← sub_eq_add_neg u1 v1]
      have hR : -u2 + v2 = -(u2 - v2) := by
        rw [sub_eq_add_neg u2 v2, neg_add, neg_neg]
      rw [hR, ← sub_eq_add_neg]
    have hKD : m146_WilkinsonKCL W Zsrc D := by
      refine ⟨?_, ?_, ?_⟩
      · apply m146_phasor_ext
        · dsimp only [D, Zsrc, m146_pAdd, m146_pDiv, m146_pSub, m146_pJ, m146_pZero]
          rw [hNegDiff V.p2.im V'.p2.im, hNegDiff V.p3.im V'.p3.im]
          exact hSubRow _ _ _ _ _ _ _ _ _ _ (congrArg m146_Phasor.re hKV.1) (congrArg m146_Phasor.re hKV'.1)
        · dsimp only [D, Zsrc, m146_pAdd, m146_pDiv, m146_pSub, m146_pJ, m146_pZero]
          exact hSubRow _ _ _ _ _ _ _ _ _ _ (congrArg m146_Phasor.im hKV.1) (congrArg m146_Phasor.im hKV'.1)
      · apply m146_phasor_ext
        · dsimp only [D, Zsrc, m146_pAdd, m146_pDiv, m146_pSub, m146_pJ, m146_pZero]
          rw [hNegDiff V.p1.im V'.p1.im, hSubBridge V.p2.re V'.p2.re V.p3.re V'.p3.re]
          exact hSubRow _ _ _ _ _ _ _ _ _ _ (congrArg m146_Phasor.re hKV.2.1) (congrArg m146_Phasor.re hKV'.2.1)
        · dsimp only [D, Zsrc, m146_pAdd, m146_pDiv, m146_pSub, m146_pJ, m146_pZero]
          rw [hSubBridge V.p2.im V'.p2.im V.p3.im V'.p3.im]
          exact hSubRow _ _ _ _ _ _ _ _ _ _ (congrArg m146_Phasor.im hKV.2.1) (congrArg m146_Phasor.im hKV'.2.1)
      · apply m146_phasor_ext
        · dsimp only [D, Zsrc, m146_pAdd, m146_pDiv, m146_pSub, m146_pJ, m146_pZero]
          rw [hNegDiff V.p1.im V'.p1.im, hSubBridge V.p3.re V'.p3.re V.p2.re V'.p2.re]
          exact hSubRow _ _ _ _ _ _ _ _ _ _ (congrArg m146_Phasor.re hKV.2.2) (congrArg m146_Phasor.re hKV'.2.2)
        · dsimp only [D, Zsrc, m146_pAdd, m146_pDiv, m146_pSub, m146_pJ, m146_pZero]
          rw [hSubBridge V.p3.im V'.p3.im V.p2.im V'.p2.im]
          exact hSubRow _ _ _ _ _ _ _ _ _ _ (congrArg m146_Phasor.im hKV.2.2) (congrArg m146_Phasor.im hKV'.2.2)
    have hTelD := hTellegenAny Zsrc D hKD
    have hSelfDot : ∀ (u : m146_Phasor F) (R : F),
        m146_pDot u (m146_pDiv (m146_pSub m146_pZero u) R) = -(m146_pNormSq u / R) := by
      intro u R
      dsimp only [m146_pDot, m146_pDiv, m146_pSub, m146_pZero, m146_pNormSq, sq]
      rw [sub_eq_add_neg 0 u.re, zero_add, sub_eq_add_neg 0 u.im, zero_add]
      rw [m146_mul_div_assoc, m146_mul_div_assoc, mul_neg, mul_neg, m146_div_add_div_same, ← neg_add, m146_neg_div]
    rw [hSelfDot D.p1 W.R1, hSelfDot D.p2 W.R2, hSelfDot D.p3 W.R3] at hTelD
    rw [← neg_add (m146_pNormSq D.p1 / W.R1) (m146_pNormSq D.p2 / W.R2)] at hTelD
    rw [← neg_add _ (m146_pNormSq D.p3 / W.R3)] at hTelD
    have hFourZero :
        ((m146_pNormSq D.p1 / W.R1 + m146_pNormSq D.p2 / W.R2) + m146_pNormSq D.p3 / W.R3) +
          m146_resPower (m146_pSub D.p2 D.p3) W.R_iso = 0 := by
      calc
        ((m146_pNormSq D.p1 / W.R1 + m146_pNormSq D.p2 / W.R2) + m146_pNormSq D.p3 / W.R3) +
            m146_resPower (m146_pSub D.p2 D.p3) W.R_iso
          = ((m146_pNormSq D.p1 / W.R1 + m146_pNormSq D.p2 / W.R2) + m146_pNormSq D.p3 / W.R3) +
              (-((m146_pNormSq D.p1 / W.R1 + m146_pNormSq D.p2 / W.R2) + m146_pNormSq D.p3 / W.R3)) := by
              rw [← hTelD]
        _ = 0 := add_neg_cancel _
    have hnn1 : (0 : F) ≤ m146_pNormSq D.p1 / W.R1 := by
      rw [div_eq_mul_inv]; exact mul_nonneg (m146_pNormSq_nonneg _) (le_of_lt (inv_pos hPos.1))
    have hnn2 : (0 : F) ≤ m146_pNormSq D.p2 / W.R2 := by
      rw [div_eq_mul_inv]; exact mul_nonneg (m146_pNormSq_nonneg _) (le_of_lt (inv_pos hPos.2.1))
    have hnn3 : (0 : F) ≤ m146_pNormSq D.p3 / W.R3 := by
      rw [div_eq_mul_inv]; exact mul_nonneg (m146_pNormSq_nonneg _) (le_of_lt (inv_pos hPos.2.2.1))
    have hnnI : (0 : F) ≤ m146_resPower (m146_pSub D.p2 D.p3) W.R_iso := by
      dsimp only [m146_resPower]
      rw [div_eq_mul_inv]; exact mul_nonneg (m146_pNormSq_nonneg _) (le_of_lt (inv_pos hPos.2.2.2.2.2))
    have hSplitA := m146_nonneg_eq_zero_of_add_eq_zero (add_nonneg (add_nonneg hnn1 hnn2) hnn3) hnnI hFourZero
    have hSplitB := m146_nonneg_eq_zero_of_add_eq_zero (add_nonneg hnn1 hnn2) hnn3 hSplitA.1
    have hSplitC := m146_nonneg_eq_zero_of_add_eq_zero hnn1 hnn2 hSplitB.1
    have hN1 : m146_pNormSq D.p1 = 0 := by
      calc
        m146_pNormSq D.p1 = W.R1 * (m146_pNormSq D.p1 / W.R1) := (mul_div_cancel_left _ (ne_of_gt hPos.1)).symm
        _ = W.R1 * 0 := by rw [hSplitC.1]
        _ = 0 := mul_zero W.R1
    have hN2 : m146_pNormSq D.p2 = 0 := by
      calc
        m146_pNormSq D.p2 = W.R2 * (m146_pNormSq D.p2 / W.R2) := (mul_div_cancel_left _ (ne_of_gt hPos.2.1)).symm
        _ = W.R2 * 0 := by rw [hSplitC.2]
        _ = 0 := mul_zero W.R2
    have hN3 : m146_pNormSq D.p3 = 0 := by
      calc
        m146_pNormSq D.p3 = W.R3 * (m146_pNormSq D.p3 / W.R3) := (mul_div_cancel_left _ (ne_of_gt hPos.2.2.1)).symm
        _ = W.R3 * 0 := by rw [hSplitB.2]
        _ = 0 := mul_zero W.R3
    exact m146_port3_ext
      (m146_eq_of_pSub_eq_zero (m146_pNormSq_eq_zero hN1))
      (m146_eq_of_pSub_eq_zero (m146_pNormSq_eq_zero hN2))
      (m146_eq_of_pSub_eq_zero (m146_pNormSq_eq_zero hN3))

  have hPart3 : ∀ (Vp Vsp : m146_Phasor F) (Rp : F), Rp ≠ 0 →
      (m146_pNormSq (m146_pDiv Vsp 2) - m146_pNormSq (m146_reflPhasor Vp Vsp)) / Rp =
        m146_pDot Vp (m146_pDiv (m146_pSub Vsp Vp) Rp) := by
    intro Vp Vsp Rp _
    have h1D : ∀ (v vs : F), sq (vs / 2) - sq (v - vs / 2) = v * (vs - v) := by
      intro v vs
      apply eq_of_mul_right_cancel four_ne_zero
      have h4 : (4 : F) = 2 * 2 := by
        show (1 + 1) + (1 + 1) = (1 + 1) * (1 + 1)
        rw [mul_add, mul_one]
      have hDiff2 : v - vs / 2 = (v * 2 - vs) / 2 := by
        rw [← m146_div_sub_div_same (v * 2) vs 2, mul_div_cancel_right v two_ne_zero]
      rw [hDiff2, m146_sq_div vs two_ne_zero, m146_sq_div (v * 2 - vs) two_ne_zero]
      rw [m146_div_sub_div_same, h4]
      have hSq2 : sq (2 : F) = 2 * 2 := rfl
      rw [hSq2, div_mul_cancel _ (mul_ne_zero two_ne_zero two_ne_zero)]
      dsimp only [sq]
      rw [m146_sq_sub_expand (v * 2) vs]
      rw [sub_eq_add_neg (vs * vs) _, neg_sub, add_comm (vs * vs) _]
      have hDropC : ∀ (A B C : F), (A - (B + C)) + C = A - B := by
        intro A B C
        rw [sub_eq_add_neg A (B + C), neg_add, add_assoc A (-B + -C) C]
        rw [add_assoc (-B) (-C) C, neg_add_cancel, add_zero, ← sub_eq_add_neg]
      rw [hDropC]
      have hTwo : (v * 2) * vs + (v * 2) * vs = v * (vs * (2 * 2)) := by
        have hA : (v * 2) * vs = (v * vs) * 2 := by
          rw [mul_assoc v 2 vs, mul_comm 2 vs, ← mul_assoc]
        rw [hA]
        calc
          (v * vs) * 2 + (v * vs) * 2 = ((v * vs) * 2) * (1 + 1) := by rw [mul_add, mul_one]
          _ = ((v * vs) * 2) * 2 := rfl
          _ = v * (vs * (2 * 2)) := by rw [mul_assoc (v * vs) 2 2, mul_assoc v vs (2 * 2)]
      have hFourV : (v * 2) * (v * 2) = v * (v * (2 * 2)) := by
        rw [mul_mul_mul_comm v 2 v 2, mul_assoc v v (2 * 2)]
      rw [hTwo, hFourV, ← mul_sub v (vs * (2 * 2)) (v * (2 * 2)), ← sub_mul vs v (2 * 2), mul_assoc]
    dsimp only [m146_pNormSq, m146_pDiv, m146_reflPhasor, m146_pSub, m146_pDot]
    rw [m146_mul_div_assoc Vp.re _ Rp, m146_mul_div_assoc Vp.im _ Rp, m146_div_add_div_same]
    have hSplit :
        (sq (Vsp.re / 2) + sq (Vsp.im / 2)) - (sq (Vp.re - Vsp.re / 2) + sq (Vp.im - Vsp.im / 2)) =
          (sq (Vsp.re / 2) - sq (Vp.re - Vsp.re / 2)) + (sq (Vsp.im / 2) - sq (Vp.im - Vsp.im / 2)) := by
      rw [sub_add_sub_comm]
    rw [hSplit, h1D Vp.re Vsp.re, h1D Vp.im Vsp.im]
  exact ⟨hPart1, hPart2, hPart3⟩

-- ============================================================================
-- LAYER 3: UNIVERSAL CLOSED-FORM KCL ENGINE FOR MATCHED WILKINSON JUNCTIONS
-- ============================================================================

def m146_wilkinsonSol {F : Type u} [OrderedField F]
    (W : m146_WilkinsonNet F) (Vs : m146_Port3Phasor F) : m146_Port3Phasor F :=
  { p1 := m146_pSub (m146_pDiv Vs.p1 2)
            (m146_pScale (W.R1 / 2) (m146_pJ (m146_pAdd (m146_pDiv Vs.p2 W.Z2) (m146_pDiv Vs.p3 W.Z3)))),
    p2 := m146_pSub (m146_pDiv Vs.p2 2) (m146_pScale (W.R2 / (2 * W.Z2)) (m146_pJ Vs.p1)),
    p3 := m146_pSub (m146_pDiv Vs.p3 2) (m146_pScale (W.R3 / (2 * W.Z3)) (m146_pJ Vs.p1)) }

private theorem m146_asym_aux_identities {F : Type u} [OrderedField F]
    {W : m146_WilkinsonNet F}
    (hPos : m146_WilkinsonPos W)
    (hRatio : W.R2 * W.Z3 = W.R3 * W.Z2)
    (hMatch : W.R3 * sq W.Z2 = (W.R1 * W.R2) * (W.R2 + W.R3)) :
    W.Z2 * W.Z3 = W.R1 * (W.R2 + W.R3) ∧
    W.R2 * sq W.Z3 = (W.R1 * W.R3) * (W.R2 + W.R3) ∧
    W.R2 / (2 * W.Z2) = W.R3 / (2 * W.Z3) := by
  have hR2ne : W.R2 ≠ 0 := ne_of_gt hPos.2.1
  have hZ2ne : W.Z2 ≠ 0 := ne_of_gt hPos.2.2.2.1
  have hZ3ne : W.Z3 ≠ 0 := ne_of_gt hPos.2.2.2.2.1
  have h2Z2ne : 2 * W.Z2 ≠ 0 := mul_ne_zero two_ne_zero hZ2ne
  have h2Z3ne : 2 * W.Z3 ≠ 0 := mul_ne_zero two_ne_zero hZ3ne
  have hZZ : W.Z2 * W.Z3 = W.R1 * (W.R2 + W.R3) := by
    apply m146_eq_of_mul_left_cancel hR2ne
    calc
      W.R2 * (W.Z2 * W.Z3) = W.Z2 * (W.R2 * W.Z3) := by
        rw [← mul_assoc W.R2 W.Z2 W.Z3, mul_comm W.R2 W.Z2, mul_assoc]
      _ = W.Z2 * (W.R3 * W.Z2) := by rw [hRatio]
      _ = W.R3 * sq W.Z2 := by
        dsimp only [sq]
        rw [← mul_assoc W.Z2 W.R3 W.Z2, mul_comm W.Z2 W.R3, mul_assoc]
      _ = (W.R1 * W.R2) * (W.R2 + W.R3) := hMatch
      _ = W.R2 * (W.R1 * (W.R2 + W.R3)) := by
        rw [mul_comm W.R1 W.R2, mul_assoc]
  have hMatch3 : W.R2 * sq W.Z3 = (W.R1 * W.R3) * (W.R2 + W.R3) := by
    calc
      W.R2 * sq W.Z3 = (W.R2 * W.Z3) * W.Z3 := by
        dsimp only [sq]; rw [mul_assoc]
      _ = (W.R3 * W.Z2) * W.Z3 := by rw [hRatio]
      _ = W.R3 * (W.Z2 * W.Z3) := mul_assoc W.R3 W.Z2 W.Z3
      _ = W.R3 * (W.R1 * (W.R2 + W.R3)) := by rw [hZZ]
      _ = (W.R1 * W.R3) * (W.R2 + W.R3) := by
        rw [← mul_assoc W.R3 W.R1 _, mul_comm W.R3 W.R1]
  have hAlpha : W.R2 / (2 * W.Z2) = W.R3 / (2 * W.Z3) := by
    apply (eq_div_iff_mul_eq h2Z3ne).mpr
    apply eq_of_mul_right_cancel h2Z2ne
    calc
      ((2 * W.Z3) * (W.R2 / (2 * W.Z2))) * (2 * W.Z2)
        = (2 * W.Z3) * ((W.R2 / (2 * W.Z2)) * (2 * W.Z2)) := mul_assoc _ _ _
      _ = (2 * W.Z3) * W.R2 := by rw [div_mul_cancel _ h2Z2ne]
      _ = 2 * (W.R2 * W.Z3) := by rw [mul_assoc 2 W.Z3 W.R2, mul_comm W.Z3 W.R2]
      _ = 2 * (W.R3 * W.Z2) := by rw [hRatio]
      _ = W.R3 * (2 * W.Z2) := by rw [← mul_assoc 2 W.R3 W.Z2, mul_comm 2 W.R3, mul_assoc]
  exact ⟨hZZ, hMatch3, hAlpha⟩

private theorem m146_closed_form_satisfies_wilkinson_kcl {F : Type u} [OrderedField F]
    (W : m146_WilkinsonNet F) (Vs : m146_Port3Phasor F)
    (hPos : m146_WilkinsonPos W)
    (hIso : W.R_iso = W.R2 + W.R3)
    (hRatio : W.R2 * W.Z3 = W.R3 * W.Z2)
    (hMatch : W.R3 * sq W.Z2 = (W.R1 * W.R2) * (W.R2 + W.R3)) :
    m146_WilkinsonKCL W Vs (m146_wilkinsonSol W Vs) := by
  have hAux := m146_asym_aux_identities hPos hRatio hMatch
  have hR1ne : W.R1 ≠ 0 := ne_of_gt hPos.1
  have hR2ne : W.R2 ≠ 0 := ne_of_gt hPos.2.1
  have hR3ne : W.R3 ≠ 0 := ne_of_gt hPos.2.2.1
  have hZ2ne : W.Z2 ≠ 0 := ne_of_gt hPos.2.2.2.1
  have hZ3ne : W.Z3 ≠ 0 := ne_of_gt hPos.2.2.2.2.1
  have hR23ne : W.R2 + W.R3 ≠ 0 := ne_of_gt (add_pos hPos.2.1 hPos.2.2.1)
  have hHalfSub : ∀ (x : F), x / 2 - x = -(x / 2) := by
    intro x
    calc
      x / 2 - x = x / 2 - (x / 2 + x / 2) := by rw [m146_add_halves x]
      _ = -(x / 2) := by
            rw [sub_eq_add_neg (x / 2) _, neg_add, ← add_assoc, add_neg_cancel, zero_add]

  -- Coefficient identity 1 for Node 1: (R2/(2*Z2))/Z2 + (R3/(2*Z3))/Z3 = 1/(2*R1)
  have hCoef1 : (W.R2 / (2 * W.Z2)) / W.Z2 + (W.R3 / (2 * W.Z3)) / W.Z3 = 1 / (2 * W.R1) := by
    have h2Z2ne : 2 * W.Z2 ≠ 0 := mul_ne_zero two_ne_zero hZ2ne
    have h2Z3ne : 2 * W.Z3 ≠ 0 := mul_ne_zero two_ne_zero hZ3ne
    have h2R1R23ne : (2 * W.R1) * (W.R2 + W.R3) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hR1ne) hR23ne
    rw [m146_div_div W.R2 h2Z2ne hZ2ne, m146_div_div W.R3 h2Z3ne hZ3ne]
    have hT2 : W.R2 / ((2 * W.Z2) * W.Z2) = W.R3 / ((2 * W.R1) * (W.R2 + W.R3)) := by
      apply (eq_div_iff_mul_eq h2R1R23ne).mpr
      have hDen : (2 * W.Z2) * W.Z2 ≠ 0 := mul_ne_zero h2Z2ne hZ2ne
      apply eq_of_mul_right_cancel hDen
      calc
        (((2 * W.R1) * (W.R2 + W.R3)) * (W.R2 / ((2 * W.Z2) * W.Z2))) * ((2 * W.Z2) * W.Z2)
          = ((2 * W.R1) * (W.R2 + W.R3)) * ((W.R2 / ((2 * W.Z2) * W.Z2)) * ((2 * W.Z2) * W.Z2)) :=
              mul_assoc _ _ _
        _ = ((2 * W.R1) * (W.R2 + W.R3)) * W.R2 := by rw [div_mul_cancel _ hDen]
        _ = 2 * ((W.R1 * W.R2) * (W.R2 + W.R3)) := by
              rw [mul_assoc 2 W.R1 (W.R2 + W.R3), mul_assoc 2 _ W.R2]
              rw [mul_comm (W.R1 * (W.R2 + W.R3)) W.R2, ← mul_assoc W.R2 W.R1 _, mul_comm W.R2 W.R1]
        _ = 2 * (W.R3 * sq W.Z2) := by rw [← hMatch]
        _ = W.R3 * ((2 * W.Z2) * W.Z2) := by
              dsimp only [sq]
              rw [← mul_assoc 2 W.R3 _, mul_comm 2 W.R3, mul_assoc W.R3 2 _, mul_assoc 2 W.Z2 W.Z2]
    have hT3 : W.R3 / ((2 * W.Z3) * W.Z3) = W.R2 / ((2 * W.R1) * (W.R2 + W.R3)) := by
      apply (eq_div_iff_mul_eq h2R1R23ne).mpr
      have hDen : (2 * W.Z3) * W.Z3 ≠ 0 := mul_ne_zero h2Z3ne hZ3ne
      apply eq_of_mul_right_cancel hDen
      calc
        (((2 * W.R1) * (W.R2 + W.R3)) * (W.R3 / ((2 * W.Z3) * W.Z3))) * ((2 * W.Z3) * W.Z3)
          = ((2 * W.R1) * (W.R2 + W.R3)) * ((W.R3 / ((2 * W.Z3) * W.Z3)) * ((2 * W.Z3) * W.Z3)) :=
              mul_assoc _ _ _
        _ = ((2 * W.R1) * (W.R2 + W.R3)) * W.R3 := by rw [div_mul_cancel _ hDen]
        _ = 2 * ((W.R1 * W.R3) * (W.R2 + W.R3)) := by
              rw [mul_assoc 2 W.R1 (W.R2 + W.R3), mul_assoc 2 _ W.R3]
              rw [mul_comm (W.R1 * (W.R2 + W.R3)) W.R3, ← mul_assoc W.R3 W.R1 _, mul_comm W.R3 W.R1]
        _ = 2 * (W.R2 * sq W.Z3) := by rw [← hAux.2.1]
        _ = W.R2 * ((2 * W.Z3) * W.Z3) := by
              dsimp only [sq]
              rw [← mul_assoc 2 W.R2 _, mul_comm 2 W.R2, mul_assoc W.R2 2 _, mul_assoc 2 W.Z3 W.Z3]
    rw [hT2, hT3, m146_div_add_div_same, add_comm W.R3 W.R2]
    calc
      (W.R2 + W.R3) / ((2 * W.R1) * (W.R2 + W.R3))
        = (1 * (W.R2 + W.R3)) / ((2 * W.R1) * (W.R2 + W.R3)) := by rw [one_mul]
      _ = 1 / (2 * W.R1) := m146_mul_div_mul_right 1 (2 * W.R1) (mul_ne_zero two_ne_zero hR1ne) hR23ne

  -- Coefficient helper for Nodes 2 and 3 (parameterized symmetrically over (Ra, Rb, Za, Zb)):
  have hNodeSide : ∀ (Ra Rb Za Zb : F) (sa sb s1 : F),
      Ra ≠ 0 → Za ≠ 0 → Zb ≠ 0 → Ra + Rb ≠ 0 →
      Rb * sq Za = (W.R1 * Ra) * (Ra + Rb) →
      Za * Zb = W.R1 * (Ra + Rb) →
      (((sa / 2 - (Ra / (2 * Za)) * s1) - sa) / Ra +
        (s1 / 2 + (W.R1 / 2) * (sa / Za + sb / Zb)) / Za) +
        ((sa / 2 - sb / 2) / (Ra + Rb)) = 0 := by
    intro Ra Rb Za Zb sa sb s1 hRane hZane hZbne hRabne hMatA hZZab
    have h2Rane : 2 * Ra ≠ 0 := mul_ne_zero two_ne_zero hRane
    have h2Zane : 2 * Za ≠ 0 := mul_ne_zero two_ne_zero hZane
    have h2Rabne : 2 * (Ra + Rb) ≠ 0 := mul_ne_zero two_ne_zero hRabne
    have hT1 : ((sa / 2 - (Ra / (2 * Za)) * s1) - sa) / Ra = -(sa / (2 * Ra)) - s1 / (2 * Za) := by
      have hSubRe : (sa / 2 - (Ra / (2 * Za)) * s1) - sa = (sa / 2 - sa) - (Ra / (2 * Za)) * s1 := by
        rw [sub_eq_add_neg (sa / 2 - _) sa, sub_eq_add_neg (sa / 2) _]
        rw [add_assoc (sa / 2) _ (-sa), add_comm _ (-sa), ← add_assoc]
        rw [← sub_eq_add_neg (sa / 2) sa, ← sub_eq_add_neg]
      rw [hSubRe, hHalfSub sa, ← m146_div_sub_div_same]
      have hL : (-(sa / 2)) / Ra = -(sa / (2 * Ra)) := by
        rw [← m146_neg_div (sa / 2) Ra, m146_div_div sa two_ne_zero hRane]
      have hR : ((Ra / (2 * Za)) * s1) / Ra = s1 / (2 * Za) := by
        rw [m146_div_mul_assoc Ra s1 (2 * Za)]
        calc
          ((Ra * s1) / (2 * Za)) / Ra = (Ra * s1) / ((2 * Za) * Ra) :=
            m146_div_div (Ra * s1) h2Zane hRane
          _ = (Ra * s1) / (Ra * (2 * Za)) := by rw [mul_comm (2 * Za) Ra]
          _ = s1 / (2 * Za) := m146_mul_div_mul_left s1 (2 * Za) hRane h2Zane
      rw [hL, hR]
    have hT2 : (s1 / 2 + (W.R1 / 2) * (sa / Za + sb / Zb)) / Za =
        s1 / (2 * Za) + ((sa * Rb) / ((2 * Ra) * (Ra + Rb)) + sb / (2 * (Ra + Rb))) := by
      rw [← m146_div_add_div_same (s1 / 2) _ Za, m146_div_div s1 two_ne_zero hZane]
      rw [mul_add (W.R1 / 2) (sa / Za) (sb / Zb), ← m146_div_add_div_same]
      rw [m146_div_mul_div W.R1 sa two_ne_zero hZane, m146_div_mul_div W.R1 sb two_ne_zero hZbne]
      rw [m146_div_div (W.R1 * sa) h2Zane hZane, m146_div_div (W.R1 * sb) (mul_ne_zero two_ne_zero hZbne) hZane]
      have hSa : (W.R1 * sa) / ((2 * Za) * Za) = (sa * Rb) / ((2 * Ra) * (Ra + Rb)) := by
        have hDenR : (2 * Ra) * (Ra + Rb) ≠ 0 := mul_ne_zero h2Rane hRabne
        have hDenL : (2 * Za) * Za ≠ 0 := mul_ne_zero h2Zane hZane
        apply (eq_div_iff_mul_eq hDenR).mpr
        apply eq_of_mul_right_cancel hDenL
        calc
          (((2 * Ra) * (Ra + Rb)) * ((W.R1 * sa) / ((2 * Za) * Za))) * ((2 * Za) * Za)
            = ((2 * Ra) * (Ra + Rb)) * (((W.R1 * sa) / ((2 * Za) * Za)) * ((2 * Za) * Za)) := mul_assoc _ _ _
          _ = ((2 * Ra) * (Ra + Rb)) * (W.R1 * sa) := by rw [div_mul_cancel _ hDenL]
          _ = (2 * sa) * ((W.R1 * Ra) * (Ra + Rb)) := by
                rw [mul_assoc 2 Ra (Ra + Rb), mul_comm W.R1 sa, ← mul_assoc _ sa W.R1]
                rw [mul_assoc 2 (Ra * (Ra + Rb)) sa, mul_comm (Ra * (Ra + Rb)) sa]
                rw [← mul_assoc 2 sa (Ra * (Ra + Rb)), mul_assoc (2 * sa) _ W.R1]
                rw [mul_comm (Ra * (Ra + Rb)) W.R1, mul_assoc W.R1 Ra (Ra + Rb)]
          _ = (2 * sa) * (Rb * sq Za) := by rw [← hMatA]
          _ = (sa * Rb) * ((2 * Za) * Za) := by
                dsimp only [sq]
                rw [mul_comm 2 sa, mul_assoc sa 2 (Rb * (Za * Za)), ← mul_assoc 2 Rb (Za * Za)]
                rw [mul_comm 2 Rb, mul_assoc Rb 2 (Za * Za), ← mul_assoc sa Rb _, mul_assoc 2 Za Za]
      have hSb : (W.R1 * sb) / ((2 * Zb) * Za) = sb / (2 * (Ra + Rb)) := by
        have hZZswap : (2 * Zb) * Za = (W.R1 * 2) * (Ra + Rb) := by
          calc
            (2 * Zb) * Za = 2 * (Za * Zb) := by rw [mul_assoc 2 Zb Za, mul_comm Zb Za]
            _ = 2 * (W.R1 * (Ra + Rb)) := by rw [hZZab]
            _ = (W.R1 * 2) * (Ra + Rb) := by rw [← mul_assoc 2 W.R1 _, mul_comm 2 W.R1]
        rw [hZZswap, mul_assoc W.R1 2 (Ra + Rb)]
        exact m146_mul_div_mul_left sb (2 * (Ra + Rb)) hR1ne h2Rabne
      rw [hSa, hSb]
    have hT3 : (sa / 2 - sb / 2) / (Ra + Rb) = sa / (2 * (Ra + Rb)) - sb / (2 * (Ra + Rb)) := by
      rw [← m146_div_sub_div_same (sa / 2) (sb / 2) (Ra + Rb)]
      rw [m146_div_div sa two_ne_zero hRabne, m146_div_div sb two_ne_zero hRabne]
    rw [hT1, hT2, hT3]
    have hCancelS1 :
        (-(sa / (2 * Ra)) - s1 / (2 * Za)) +
          (s1 / (2 * Za) + ((sa * Rb) / ((2 * Ra) * (Ra + Rb)) + sb / (2 * (Ra + Rb)))) =
          -(sa / (2 * Ra)) + ((sa * Rb) / ((2 * Ra) * (Ra + Rb)) + sb / (2 * (Ra + Rb))) := by
      rw [sub_eq_add_neg (-(sa / (2 * Ra))) (s1 / (2 * Za))]
      rw [add_assoc (-(sa / (2 * Ra))) (-(s1 / (2 * Za))) _]
      rw [← add_assoc (-(s1 / (2 * Za))) (s1 / (2 * Za)) _, neg_add_cancel, zero_add]
    rw [hCancelS1]
    have hSaCommon : sa / (2 * (Ra + Rb)) = (sa * Ra) / ((2 * Ra) * (Ra + Rb)) := by
      calc
        sa / (2 * (Ra + Rb)) = (Ra * sa) / (Ra * (2 * (Ra + Rb))) :=
          (m146_mul_div_mul_left sa (2 * (Ra + Rb)) hRane h2Rabne).symm
        _ = (sa * Ra) / ((2 * Ra) * (Ra + Rb)) := by
          rw [mul_comm Ra sa, ← mul_assoc Ra 2 (Ra + Rb), mul_comm Ra 2]
    rw [hSaCommon]
    have hCombineSb :
        (-(sa / (2 * Ra)) + ((sa * Rb) / ((2 * Ra) * (Ra + Rb)) + sb / (2 * (Ra + Rb)))) +
          ((sa * Ra) / ((2 * Ra) * (Ra + Rb)) - sb / (2 * (Ra + Rb))) =
          -(sa / (2 * Ra)) + ((sa * Rb) / ((2 * Ra) * (Ra + Rb)) + (sa * Ra) / ((2 * Ra) * (Ra + Rb))) := by
      rw [add_assoc (-(sa / (2 * Ra))) _ _]
      rw [add_assoc ((sa * Rb) / ((2 * Ra) * (Ra + Rb))) (sb / (2 * (Ra + Rb))) _]
      rw [add_comm (sb / (2 * (Ra + Rb))) (_ - _), sub_add_cancel]
    rw [hCombineSb, m146_div_add_div_same, ← mul_add sa Rb Ra, add_comm Rb Ra]
    have hCollapse : (sa * (Ra + Rb)) / ((2 * Ra) * (Ra + Rb)) = sa / (2 * Ra) :=
      m146_mul_div_mul_right sa (2 * Ra) h2Rane hRabne
    rw [hCollapse, neg_add_cancel]

  refine ⟨?_, ?_, ?_⟩
  · -- Node 1 KCL
    apply m146_phasor_ext
    · dsimp only [m146_wilkinsonSol, m146_pAdd, m146_pSub, m146_pDiv, m146_pScale, m146_pJ, m146_pZero]
      have hP1 : ((Vs.p1.re / 2 - (W.R1 / 2) * (-(Vs.p2.im / W.Z2 + Vs.p3.im / W.Z3))) - Vs.p1.re) / W.R1 =
          -(Vs.p1.re / (2 * W.R1)) + (Vs.p2.im / (2 * W.Z2) + Vs.p3.im / (2 * W.Z3)) := by
        rw [mul_neg, sub_eq_add_neg (Vs.p1.re / 2) _, neg_neg]
        have hRearr : (Vs.p1.re / 2 + (W.R1 / 2) * (Vs.p2.im / W.Z2 + Vs.p3.im / W.Z3)) - Vs.p1.re =
            (Vs.p1.re / 2 - Vs.p1.re) + (W.R1 / 2) * (Vs.p2.im / W.Z2 + Vs.p3.im / W.Z3) := by
          rw [sub_eq_add_neg (_ + _) Vs.p1.re, add_assoc (Vs.p1.re / 2) _ (-Vs.p1.re)]
          rw [add_comm _ (-Vs.p1.re), ← add_assoc, ← sub_eq_add_neg]
        rw [hRearr, hHalfSub Vs.p1.re, ← m146_div_add_div_same]
        rw [← m146_neg_div (Vs.p1.re / 2) W.R1, m146_div_div Vs.p1.re two_ne_zero hR1ne]
        have hScaleCancel : ((W.R1 / 2) * (Vs.p2.im / W.Z2 + Vs.p3.im / W.Z3)) / W.R1 =
            Vs.p2.im / (2 * W.Z2) + Vs.p3.im / (2 * W.Z3) := by
          rw [m146_div_mul_assoc W.R1 _ 2, m146_div_div _ two_ne_zero hR1ne, mul_comm 2 W.R1]
          rw [m146_mul_div_mul_left _ 2 hR1ne two_ne_zero, ← m146_div_add_div_same]
          rw [m146_div_div Vs.p2.im hZ2ne two_ne_zero, m146_div_div Vs.p3.im hZ3ne two_ne_zero]
          rw [mul_comm W.Z2 2, mul_comm W.Z3 2]
        rw [hScaleCancel]
      have hA2 : (-(Vs.p2.im / 2 - (W.R2 / (2 * W.Z2)) * Vs.p1.re)) / W.Z2 =
          ((W.R2 / (2 * W.Z2)) / W.Z2) * Vs.p1.re - Vs.p2.im / (2 * W.Z2) := by
        rw [neg_sub, ← m146_div_sub_div_same, m146_div_div Vs.p2.im two_ne_zero hZ2ne]
        rw [mul_comm (W.R2 / (2 * W.Z2)) Vs.p1.re, ← m146_mul_div_assoc Vs.p1.re _ W.Z2, mul_comm Vs.p1.re _]
      have hA3 : (-(Vs.p3.im / 2 - (W.R3 / (2 * W.Z3)) * Vs.p1.re)) / W.Z3 =
          ((W.R3 / (2 * W.Z3)) / W.Z3) * Vs.p1.re - Vs.p3.im / (2 * W.Z3) := by
        rw [neg_sub, ← m146_div_sub_div_same, m146_div_div Vs.p3.im two_ne_zero hZ3ne]
        rw [mul_comm (W.R3 / (2 * W.Z3)) Vs.p1.re, ← m146_mul_div_assoc Vs.p1.re _ W.Z3, mul_comm Vs.p1.re _]
      rw [hP1, hA2, hA3]
      have hMid :
          ((-(Vs.p1.re / (2 * W.R1)) + (Vs.p2.im / (2 * W.Z2) + Vs.p3.im / (2 * W.Z3))) +
            (((W.R2 / (2 * W.Z2)) / W.Z2) * Vs.p1.re - Vs.p2.im / (2 * W.Z2))) +
            (((W.R3 / (2 * W.Z3)) / W.Z3) * Vs.p1.re - Vs.p3.im / (2 * W.Z3)) =
          -(Vs.p1.re / (2 * W.R1)) +
            (((W.R2 / (2 * W.Z2)) / W.Z2 + (W.R3 / (2 * W.Z3)) / W.Z3) * Vs.p1.re) := by
        rw [add_mul]
        rw [add_comm (Vs.p2.im / (2 * W.Z2)) (Vs.p3.im / (2 * W.Z3))]
        rw [← add_assoc (-(Vs.p1.re / (2 * W.R1))) (Vs.p3.im / (2 * W.Z3)) (Vs.p2.im / (2 * W.Z2))]
        rw [add_assoc (-(Vs.p1.re / (2 * W.R1)) + Vs.p3.im / (2 * W.Z3)) (Vs.p2.im / (2 * W.Z2)) _]
        rw [add_comm (Vs.p2.im / (2 * W.Z2)) (_ - _), sub_add_cancel]
        rw [add_comm (-(Vs.p1.re / (2 * W.R1))) (Vs.p3.im / (2 * W.Z3))]
        rw [add_assoc (Vs.p3.im / (2 * W.Z3)) (-(Vs.p1.re / (2 * W.R1))) _]
        rw [add_comm (Vs.p3.im / (2 * W.Z3)) _]
        rw [add_assoc (-(Vs.p1.re / (2 * W.R1)) + _) (Vs.p3.im / (2 * W.Z3)) _]
        rw [add_comm (Vs.p3.im / (2 * W.Z3)) (_ - _), sub_add_cancel, add_assoc]
      rw [hMid, hCoef1, m146_div_mul_assoc 1 Vs.p1.re (2 * W.R1), one_mul, neg_add_cancel]
    · dsimp only [m146_wilkinsonSol, m146_pAdd, m146_pSub, m146_pDiv, m146_pScale, m146_pJ, m146_pZero]
      have hP1 : ((Vs.p1.im / 2 - (W.R1 / 2) * (Vs.p2.re / W.Z2 + Vs.p3.re / W.Z3)) - Vs.p1.im) / W.R1 =
          -(Vs.p1.im / (2 * W.R1)) - (Vs.p2.re / (2 * W.Z2) + Vs.p3.re / (2 * W.Z3)) := by
        have hRearr : (Vs.p1.im / 2 - (W.R1 / 2) * (Vs.p2.re / W.Z2 + Vs.p3.re / W.Z3)) - Vs.p1.im =
            (Vs.p1.im / 2 - Vs.p1.im) - (W.R1 / 2) * (Vs.p2.re / W.Z2 + Vs.p3.re / W.Z3) := by
          rw [sub_eq_add_neg (Vs.p1.im / 2 - _) Vs.p1.im, sub_eq_add_neg (Vs.p1.im / 2) _]
          rw [add_assoc (Vs.p1.im / 2) _ (-Vs.p1.im), add_comm _ (-Vs.p1.im), ← add_assoc]
          rw [← sub_eq_add_neg (Vs.p1.im / 2) Vs.p1.im, ← sub_eq_add_neg]
        rw [hRearr, hHalfSub Vs.p1.im, ← m146_div_sub_div_same]
        rw [← m146_neg_div (Vs.p1.im / 2) W.R1, m146_div_div Vs.p1.im two_ne_zero hR1ne]
        have hScaleCancel : ((W.R1 / 2) * (Vs.p2.re / W.Z2 + Vs.p3.re / W.Z3)) / W.R1 =
            Vs.p2.re / (2 * W.Z2) + Vs.p3.re / (2 * W.Z3) := by
          rw [m146_div_mul_assoc W.R1 _ 2, m146_div_div _ two_ne_zero hR1ne, mul_comm 2 W.R1]
          rw [m146_mul_div_mul_left _ 2 hR1ne two_ne_zero, ← m146_div_add_div_same]
          rw [m146_div_div Vs.p2.re hZ2ne two_ne_zero, m146_div_div Vs.p3.re hZ3ne two_ne_zero]
          rw [mul_comm W.Z2 2, mul_comm W.Z3 2]
        rw [hScaleCancel]
      have hA2 : (Vs.p2.re / 2 - (W.R2 / (2 * W.Z2)) * (-Vs.p1.im)) / W.Z2 =
          Vs.p2.re / (2 * W.Z2) + ((W.R2 / (2 * W.Z2)) / W.Z2) * Vs.p1.im := by
        rw [mul_neg, sub_eq_add_neg, neg_neg, ← m146_div_add_div_same, m146_div_div Vs.p2.re two_ne_zero hZ2ne]
        rw [mul_comm (W.R2 / (2 * W.Z2)) Vs.p1.im, ← m146_mul_div_assoc Vs.p1.im _ W.Z2, mul_comm Vs.p1.im _]
      have hA3 : (Vs.p3.re / 2 - (W.R3 / (2 * W.Z3)) * (-Vs.p1.im)) / W.Z3 =
          Vs.p3.re / (2 * W.Z3) + ((W.R3 / (2 * W.Z3)) / W.Z3) * Vs.p1.im := by
        rw [mul_neg, sub_eq_add_neg, neg_neg, ← m146_div_add_div_same, m146_div_div Vs.p3.re two_ne_zero hZ3ne]
        rw [mul_comm (W.R3 / (2 * W.Z3)) Vs.p1.im, ← m146_mul_div_assoc Vs.p1.im _ W.Z3, mul_comm Vs.p1.im _]
      rw [hP1, hA2, hA3]
      have hMid :
          ((-(Vs.p1.im / (2 * W.R1)) - (Vs.p2.re / (2 * W.Z2) + Vs.p3.re / (2 * W.Z3))) +
            (Vs.p2.re / (2 * W.Z2) + ((W.R2 / (2 * W.Z2)) / W.Z2) * Vs.p1.im)) +
            (Vs.p3.re / (2 * W.Z3) + ((W.R3 / (2 * W.Z3)) / W.Z3) * Vs.p1.im) =
          -(Vs.p1.im / (2 * W.R1)) +
            (((W.R2 / (2 * W.Z2)) / W.Z2 + (W.R3 / (2 * W.Z3)) / W.Z3) * Vs.p1.im) := by
        rw [add_mul, sub_eq_add_neg (-(Vs.p1.im / (2 * W.R1))) _, neg_add]
        rw [← add_assoc (-(Vs.p1.im / (2 * W.R1))) (-(Vs.p2.re / (2 * W.Z2))) (-(Vs.p3.re / (2 * W.Z3)))]
        rw [add_comm (-(Vs.p1.im / (2 * W.R1)) + -(Vs.p2.re / (2 * W.Z2))) (-(Vs.p3.re / (2 * W.Z3)))]
        rw [add_assoc (-(Vs.p3.re / (2 * W.Z3))) _ _]
        rw [add_assoc (-(Vs.p1.im / (2 * W.R1))) (-(Vs.p2.re / (2 * W.Z2))) _]
        rw [← add_assoc (-(Vs.p2.re / (2 * W.Z2))) (Vs.p2.re / (2 * W.Z2)) _, neg_add_cancel, zero_add]
        rw [← add_assoc (-(Vs.p3.re / (2 * W.Z3))) _ _, add_comm (-(Vs.p3.re / (2 * W.Z3))) _]
        rw [add_assoc (-(Vs.p1.im / (2 * W.R1))) (-(Vs.p3.re / (2 * W.Z3))) _]
        rw [add_comm (-(Vs.p3.re / (2 * W.Z3))) (((W.R2 / (2 * W.Z2)) / W.Z2) * Vs.p1.im)]
        rw [← add_assoc (-(Vs.p1.im / (2 * W.R1))) (((W.R2 / (2 * W.Z2)) / W.Z2) * Vs.p1.im) (-(Vs.p3.re / (2 * W.Z3)))]
        rw [add_assoc (-(Vs.p1.im / (2 * W.R1)) + ((W.R2 / (2 * W.Z2)) / W.Z2) * Vs.p1.im) (-(Vs.p3.re / (2 * W.Z3))) _]
        rw [← add_assoc (-(Vs.p3.re / (2 * W.Z3))) (Vs.p3.re / (2 * W.Z3)) _, neg_add_cancel, zero_add]
        rw [add_assoc]
      rw [hMid, hCoef1, m146_div_mul_assoc 1 Vs.p1.im (2 * W.R1), one_mul, neg_add_cancel]
  · -- Node 2 KCL
    have hCancelBridge : ∀ (a b c : F),
        (a - (W.R2 / (2 * W.Z2)) * c) - (b - (W.R3 / (2 * W.Z3)) * c) = a - b := by
      intro a b c
      rw [hAux.2.2]
      rw [sub_eq_add_neg (a - _) (b - _), sub_eq_add_neg a _, sub_eq_add_neg b _]
      rw [neg_add, neg_neg, add_add_add_comm, neg_add_cancel, add_zero, ← sub_eq_add_neg]
    apply m146_phasor_ext
    · dsimp only [m146_wilkinsonSol, m146_pAdd, m146_pSub, m146_pDiv, m146_pScale, m146_pJ, m146_pZero]
      rw [hIso, hCancelBridge (Vs.p2.re / 2) (Vs.p3.re / 2) (-Vs.p1.im)]
      have hNegJ : -(Vs.p1.im / 2 - (W.R1 / 2) * (Vs.p2.re / W.Z2 + Vs.p3.re / W.Z3)) =
          (-Vs.p1.im) / 2 + (W.R1 / 2) * (Vs.p2.re / W.Z2 + Vs.p3.re / W.Z3) := by
        rw [sub_eq_add_neg, neg_add, neg_neg, m146_neg_div]
      rw [hNegJ]
      exact hNodeSide W.R2 W.R3 W.Z2 W.Z3 Vs.p2.re Vs.p3.re (-Vs.p1.im)
        hR2ne hZ2ne hZ3ne hR23ne hMatch hAux.1
    · dsimp only [m146_wilkinsonSol, m146_pAdd, m146_pSub, m146_pDiv, m146_pScale, m146_pJ, m146_pZero]
      rw [hIso, hCancelBridge (Vs.p2.im / 2) (Vs.p3.im / 2) Vs.p1.re]
      rw [mul_neg (W.R1 / 2) (Vs.p2.im / W.Z2 + Vs.p3.im / W.Z3)]
      rw [sub_eq_add_neg (Vs.p1.re / 2) (-((W.R1 / 2) * (Vs.p2.im / W.Z2 + Vs.p3.im / W.Z3))), neg_neg]
      exact hNodeSide W.R2 W.R3 W.Z2 W.Z3 Vs.p2.im Vs.p3.im Vs.p1.re
        hR2ne hZ2ne hZ3ne hR23ne hMatch hAux.1
  · -- Node 3 KCL (by exact symmetry 2 <-> 3 of `hNodeSide`)
    have hCancelBridge3 : ∀ (a b c : F),
        (a - (W.R3 / (2 * W.Z3)) * c) - (b - (W.R2 / (2 * W.Z2)) * c) = a - b := by
      intro a b c
      rw [← hAux.2.2]
      rw [sub_eq_add_neg (a - _) (b - _), sub_eq_add_neg a _, sub_eq_add_neg b _]
      rw [neg_add, neg_neg, add_add_add_comm, neg_add_cancel, add_zero, ← sub_eq_add_neg]
    have hR32ne : W.R3 + W.R2 ≠ 0 := by rw [add_comm]; exact hR23ne
    have hMat3Swap : W.R2 * sq W.Z3 = (W.R1 * W.R3) * (W.R3 + W.R2) := by
      rw [add_comm W.R3 W.R2]; exact hAux.2.1
    have hZZSwap : W.Z3 * W.Z2 = W.R1 * (W.R3 + W.R2) := by
      rw [mul_comm W.Z3 W.Z2, add_comm W.R3 W.R2]; exact hAux.1
    apply m146_phasor_ext
    · dsimp only [m146_wilkinsonSol, m146_pAdd, m146_pSub, m146_pDiv, m146_pScale, m146_pJ, m146_pZero]
      rw [hIso, add_comm W.R2 W.R3, hCancelBridge3 (Vs.p3.re / 2) (Vs.p2.re / 2) (-Vs.p1.im)]
      have hNegJ : -(Vs.p1.im / 2 - (W.R1 / 2) * (Vs.p2.re / W.Z2 + Vs.p3.re / W.Z3)) =
          (-Vs.p1.im) / 2 + (W.R1 / 2) * (Vs.p3.re / W.Z3 + Vs.p2.re / W.Z2) := by
        rw [sub_eq_add_neg, neg_add, neg_neg, m146_neg_div, add_comm (Vs.p2.re / W.Z2) _]
      rw [hNegJ]
      exact hNodeSide W.R3 W.R2 W.Z3 W.Z2 Vs.p3.re Vs.p2.re (-Vs.p1.im)
        hR3ne hZ3ne hZ2ne hR32ne hMat3Swap hZZSwap
    · dsimp only [m146_wilkinsonSol, m146_pAdd, m146_pSub, m146_pDiv, m146_pScale, m146_pJ, m146_pZero]
      rw [hIso, add_comm W.R2 W.R3, hCancelBridge3 (Vs.p3.im / 2) (Vs.p2.im / 2) Vs.p1.re]
      rw [mul_neg (W.R1 / 2) (Vs.p2.im / W.Z2 + Vs.p3.im / W.Z3)]
      rw [sub_eq_add_neg (Vs.p1.re / 2) (-((W.R1 / 2) * (Vs.p2.im / W.Z2 + Vs.p3.im / W.Z3))), neg_neg]
      rw [add_comm (Vs.p2.im / W.Z2) (Vs.p3.im / W.Z3)]
      exact hNodeSide W.R3 W.R2 W.Z3 W.Z2 Vs.p3.im Vs.p2.im Vs.p1.re
        hR3ne hZ3ne hZ2ne hR32ne hMat3Swap hZZSwap

-- ============================================================================
-- THEOREM 4: WILKINSON EVEN/ODD ORTHOGONAL SUPERPOSITION FROM RAW NODAL KCL
-- ============================================================================

def m146_symWilkinson {F : Type u} [OrderedField F] (R_in R_out Z_arm : F) : m146_WilkinsonNet F :=
  { R1 := R_in, R2 := R_out, R3 := R_out, Z2 := Z_arm, Z3 := Z_arm, R_iso := 2 * R_out }

def m146_evenExcitation {F : Type u} [OrderedField F] (Vs : m146_Port3Phasor F) : m146_Port3Phasor F :=
  let ve := m146_pDiv (m146_pAdd Vs.p2 Vs.p3) 2
  { p1 := Vs.p1, p2 := ve, p3 := ve }

def m146_oddExcitation {F : Type u} [OrderedField F] (Vs : m146_Port3Phasor F) : m146_Port3Phasor F :=
  let vo := m146_pDiv (m146_pSub Vs.p2 Vs.p3) 2
  { p1 := m146_pZero, p2 := vo, p3 := m146_pNeg vo }

private theorem m146_sym_satisfies_matching {F : Type u} [OrderedField F]
    {R_in R_out Z_arm : F}
    (hRin : (0 : F) < R_in) (hRout : (0 : F) < R_out) (hZ : (0 : F) < Z_arm)
    (hSq : sq Z_arm = (2 * R_in) * R_out) :
    let W := m146_symWilkinson R_in R_out Z_arm
    m146_WilkinsonPos W ∧
    W.R_iso = W.R2 + W.R3 ∧
    W.R2 * W.Z3 = W.R3 * W.Z2 ∧
    W.R3 * sq W.Z2 = (W.R1 * W.R2) * (W.R2 + W.R3) := by
  dsimp only [m146_symWilkinson, m146_WilkinsonPos]
  have hRisoPos : (0 : F) < 2 * R_out := OrderedField.mul_pos two_pos hRout
  have hTwoRout : 2 * R_out = R_out + R_out := by
    show (1 + 1) * R_out = R_out + R_out
    rw [add_mul, one_mul]
  have hMat : R_out * sq Z_arm = (R_in * R_out) * (R_out + R_out) := by
    rw [hSq, ← hTwoRout]
    calc
      R_out * ((2 * R_in) * R_out) = ((2 * R_in) * R_out) * R_out := mul_comm R_out _
      _ = ((R_in * 2) * R_out) * R_out := by rw [mul_comm 2 R_in]
      _ = (R_in * (2 * R_out)) * R_out := by rw [mul_assoc R_in 2 R_out]
      _ = (R_in * R_out) * (2 * R_out) := by
            rw [mul_assoc R_in (2 * R_out) R_out, mul_comm (2 * R_out) R_out, ← mul_assoc]
  exact ⟨⟨hRin, hRout, hRout, hZ, hZ, hRisoPos⟩, hTwoRout, rfl, hMat⟩

private theorem m146_sym_unique_eq_sol {F : Type u} [OrderedField F]
    {R_in R_out Z_arm : F}
    (hRin : (0 : F) < R_in) (hRout : (0 : F) < R_out) (hZ : (0 : F) < Z_arm)
    (hSq : sq Z_arm = (2 * R_in) * R_out)
    (Vs V : m146_Port3Phasor F)
    (hKCL : m146_WilkinsonKCL (m146_symWilkinson R_in R_out Z_arm) Vs V) :
    V = m146_wilkinsonSol (m146_symWilkinson R_in R_out Z_arm) Vs := by
  have hM := m146_sym_satisfies_matching hRin hRout hZ hSq
  have hExist := m146_closed_form_satisfies_wilkinson_kcl _ Vs hM.1 hM.2.1 hM.2.2.1 hM.2.2.2
  exact (m146_wilkinson_nodal_kcl_uniqueness_and_tellegen_balance _ Vs hM.1).2.1 V _ hKCL hExist

/-- **Theorem 4 (`m146_wilkinson_even_odd_orthogonal_superposition`)**:
    Decomposes any arbitrary 3-port excitation `Vs = (Vs1, Vs2, Vs3)` on the lumped-Pi
    Wilkinson junction (`R_iso = 2 * R_out`, `sq Z_arm = 2 * R_in * R_out`) directly from
    raw nodal KCL into:
    1. Even Mode `V_even` (`V_even.p2 = V_even.p3`, zero bridge current / virtual open circuit),
    2. Odd Mode `V_odd` (`V_odd.p1 = (0,0)` virtual ground at Port 1, `V_odd.p3 = -V_odd.p2`),
    3. Exact nodal superposition `V.p_k = V_even.p_k + V_odd.p_k` for `k = 1, 2, 3`,
    4. Exact Euclidean output-mode orthogonality
       `|V2|^2 + |V3|^2 = 2 * |V2_even|^2 + 2 * |V2_odd|^2`. -/
theorem m146_wilkinson_even_odd_orthogonal_superposition {F : Type u} [OrderedField F]
    {R_in R_out Z_arm : F}
    (hRin : (0 : F) < R_in) (hRout : (0 : F) < R_out) (hZ : (0 : F) < Z_arm)
    (hSq : sq Z_arm = (2 * R_in) * R_out)
    (Vs V : m146_Port3Phasor F)
    (hKCL : m146_WilkinsonKCL (m146_symWilkinson R_in R_out Z_arm) Vs V) :
    let W := m146_symWilkinson R_in R_out Z_arm
    let Ve := m146_wilkinsonSol W (m146_evenExcitation Vs)
    let Vo := m146_wilkinsonSol W (m146_oddExcitation Vs)
    m146_WilkinsonKCL W (m146_evenExcitation Vs) Ve ∧
    m146_WilkinsonKCL W (m146_oddExcitation Vs) Vo ∧
    Ve.p2 = Ve.p3 ∧
    Vo.p1 = m146_pZero ∧
    Vo.p3 = m146_pNeg Vo.p2 ∧
    V.p1 = m146_pAdd Ve.p1 Vo.p1 ∧
    V.p2 = m146_pAdd Ve.p2 Vo.p2 ∧
    V.p3 = m146_pAdd Ve.p3 Vo.p3 ∧
    m146_pNormSq V.p2 + m146_pNormSq V.p3 =
      2 * m146_pNormSq Ve.p2 + 2 * m146_pNormSq Vo.p2 := by
  have hM := m146_sym_satisfies_matching hRin hRout hZ hSq
  let W := m146_symWilkinson R_in R_out Z_arm
  let Ve := m146_wilkinsonSol W (m146_evenExcitation Vs)
  let Vo := m146_wilkinsonSol W (m146_oddExcitation Vs)
  have hKe : m146_WilkinsonKCL W (m146_evenExcitation Vs) Ve :=
    m146_closed_form_satisfies_wilkinson_kcl W (m146_evenExcitation Vs) hM.1 hM.2.1 hM.2.2.1 hM.2.2.2
  have hKo : m146_WilkinsonKCL W (m146_oddExcitation Vs) Vo :=
    m146_closed_form_satisfies_wilkinson_kcl W (m146_oddExcitation Vs) hM.1 hM.2.1 hM.2.2.1 hM.2.2.2
  have hVeSym : Ve.p2 = Ve.p3 := rfl
  have hVo1 : Vo.p1 = m146_pZero := by
    apply m146_phasor_ext
    · dsimp only [Vo, W, m146_wilkinsonSol, m146_symWilkinson, m146_oddExcitation,
                  m146_pSub, m146_pAdd, m146_pDiv, m146_pScale, m146_pJ, m146_pNeg, m146_pZero]
      rw [m146_zero_div, ← m146_neg_div ((Vs.p2.im - Vs.p3.im) / 2) Z_arm]
      rw [add_neg_cancel, neg_zero, mul_zero, sub_self]
    · dsimp only [Vo, W, m146_wilkinsonSol, m146_symWilkinson, m146_oddExcitation,
                  m146_pSub, m146_pAdd, m146_pDiv, m146_pScale, m146_pJ, m146_pNeg, m146_pZero]
      rw [m146_zero_div, ← m146_neg_div ((Vs.p2.re - Vs.p3.re) / 2) Z_arm]
      rw [add_neg_cancel, mul_zero, sub_self]
  have hVo2Eq : Vo.p2 = m146_pDiv (m146_pDiv (m146_pSub Vs.p2 Vs.p3) 2) 2 := by
    dsimp only [Vo, W, m146_wilkinsonSol, m146_symWilkinson, m146_oddExcitation]
    rw [m146_pJ_zero, m146_pScale_zero_right, m146_pSub_zero_right]
  have hVo3Eq : Vo.p3 = m146_pDiv (m146_pNeg (m146_pDiv (m146_pSub Vs.p2 Vs.p3) 2)) 2 := by
    dsimp only [Vo, W, m146_wilkinsonSol, m146_symWilkinson, m146_oddExcitation]
    rw [m146_pJ_zero, m146_pScale_zero_right, m146_pSub_zero_right]
  have hVoAnti : Vo.p3 = m146_pNeg Vo.p2 := by
    rw [hVo2Eq, hVo3Eq]
    apply m146_phasor_ext
    · dsimp only [m146_pDiv, m146_pNeg]
      exact (m146_neg_div _ 2).symm
    · dsimp only [m146_pDiv, m146_pNeg]
      exact (m146_neg_div _ 2).symm
  have hVEq : V = m146_wilkinsonSol W Vs := m146_sym_unique_eq_sol hRin hRout hZ hSq Vs V hKCL
  have hHalfAvg : ∀ (a b : F), (a + b) / 2 + (a + b) / 2 = a + b :=
    fun a b => m146_add_halves (a + b)
  have hQuarSum : ∀ (a b : F), ((a + b) / 2) / 2 + ((a - b) / 2) / 2 = a / 2 := by
    intro a b
    rw [m146_div_add_div_same, m146_div_add_div_same]
    have hAB : (a + b) + (a - b) = a * 2 := by
      rw [sub_eq_add_neg a b, add_add_add_comm, add_neg_cancel, add_zero]
      show a + a = a * (1 + 1)
      rw [mul_add, mul_one]
    rw [hAB, mul_div_cancel_right a two_ne_zero]
  have hQuarDiff : ∀ (a b : F), ((a + b) / 2) / 2 + (-((a - b) / 2)) / 2 = b / 2 := by
    intro a b
    rw [m146_div_add_div_same, m146_neg_div (a - b) 2, neg_sub, m146_div_add_div_same]
    have hBA : (a + b) + (b - a) = b * 2 := by
      rw [add_comm a b, sub_eq_add_neg b a, add_add_add_comm, add_neg_cancel, add_zero]
      show b + b = b * (1 + 1)
      rw [mul_add, mul_one]
    rw [hBA, mul_div_cancel_right b two_ne_zero]
  have hSup1 : V.p1 = m146_pAdd Ve.p1 Vo.p1 := by
    rw [hVEq, hVo1, m146_pAdd_zero_right]
    apply m146_phasor_ext
    · dsimp only [Ve, W, m146_wilkinsonSol, m146_symWilkinson, m146_evenExcitation,
                  m146_pSub, m146_pAdd, m146_pDiv, m146_pScale, m146_pJ]
      rw [m146_div_add_div_same, m146_div_add_div_same, hHalfAvg Vs.p2.im Vs.p3.im]
    · dsimp only [Ve, W, m146_wilkinsonSol, m146_symWilkinson, m146_evenExcitation,
                  m146_pSub, m146_pAdd, m146_pDiv, m146_pScale, m146_pJ]
      rw [m146_div_add_div_same, m146_div_add_div_same, hHalfAvg Vs.p2.re Vs.p3.re]
  have hSup2 : V.p2 = m146_pAdd Ve.p2 Vo.p2 := by
    rw [hVEq, hVo2Eq]
    apply m146_phasor_ext
    · dsimp only [Ve, W, m146_wilkinsonSol, m146_symWilkinson, m146_evenExcitation,
                  m146_pSub, m146_pAdd, m146_pDiv, m146_pScale, m146_pJ]
      rw [sub_eq_add_neg (((Vs.p2.re + Vs.p3.re) / 2) / 2) _]
      rw [add_assoc (((Vs.p2.re + Vs.p3.re) / 2) / 2) _ _, add_comm (-_) _]
      rw [← add_assoc, hQuarSum Vs.p2.re Vs.p3.re, ← sub_eq_add_neg]
    · dsimp only [Ve, W, m146_wilkinsonSol, m146_symWilkinson, m146_evenExcitation,
                  m146_pSub, m146_pAdd, m146_pDiv, m146_pScale, m146_pJ]
      rw [sub_eq_add_neg (((Vs.p2.im + Vs.p3.im) / 2) / 2) _]
      rw [add_assoc (((Vs.p2.im + Vs.p3.im) / 2) / 2) _ _, add_comm (-_) _]
      rw [← add_assoc, hQuarSum Vs.p2.im Vs.p3.im, ← sub_eq_add_neg]
  have hSup3 : V.p3 = m146_pAdd Ve.p3 Vo.p3 := by
    rw [hVEq, hVo3Eq]
    apply m146_phasor_ext
    · dsimp only [Ve, W, m146_wilkinsonSol, m146_symWilkinson, m146_evenExcitation,
                  m146_pSub, m146_pAdd, m146_pDiv, m146_pScale, m146_pJ, m146_pNeg]
      rw [sub_eq_add_neg (((Vs.p2.re + Vs.p3.re) / 2) / 2) _]
      rw [add_assoc (((Vs.p2.re + Vs.p3.re) / 2) / 2) _ _, add_comm (-_) _]
      rw [← add_assoc, hQuarDiff Vs.p2.re Vs.p3.re, ← sub_eq_add_neg]
    · dsimp only [Ve, W, m146_wilkinsonSol, m146_symWilkinson, m146_evenExcitation,
                  m146_pSub, m146_pAdd, m146_pDiv, m146_pScale, m146_pJ, m146_pNeg]
      rw [sub_eq_add_neg (((Vs.p2.im + Vs.p3.im) / 2) / 2) _]
      rw [add_assoc (((Vs.p2.im + Vs.p3.im) / 2) / 2) _ _, add_comm (-_) _]
      rw [← add_assoc, hQuarDiff Vs.p2.im Vs.p3.im, ← sub_eq_add_neg]
  have hSubOrtho : m146_pAdd Ve.p3 Vo.p3 = m146_pSub Ve.p2 Vo.p2 := by
    rw [← hVeSym, hVoAnti]
    apply m146_phasor_ext
    · dsimp only [m146_pAdd, m146_pSub, m146_pNeg]; exact (sub_eq_add_neg _ _).symm
    · dsimp only [m146_pAdd, m146_pSub, m146_pNeg]; exact (sub_eq_add_neg _ _).symm
  have hOrtho : m146_pNormSq V.p2 + m146_pNormSq V.p3 =
      2 * m146_pNormSq Ve.p2 + 2 * m146_pNormSq Vo.p2 := by
    rw [hSup2, hSup3, hSubOrtho, m146_parallelogram_phasor, mul_add]
  exact ⟨hKe, hKo, hVeSym, hVo1, hVoAnti, hSup1, hSup2, hSup3, hOrtho⟩

-- ============================================================================
-- THEOREM 5: PORT-1 TRANSMIT SPLIT — ZERO REFLECTION & ZERO BRIDGE DISSIPATION
-- ============================================================================
/-- **Theorem 5 (`m146_port1_split_zero_reflection_and_zero_bridge_dissipation`)**:
    Under Port-1 transmit excitation `(Vs1, 0, 0)` on the lumped-Pi Wilkinson divider
    (`R_iso = 2 * R_out`, `sq Z_arm = 2 * R_in * R_out`), the unique KCL solution obeys:
    1. Exact Port-1 input match (`V1 = Vs1 / 2`, reflected wave `S11 = (0, 0)`),
    2. Identical quadrature output voltages `V2 = V3 = -(R_out / (2 * Z_arm)) * (j Vs1)`,
    3. Zero current and zero Joule dissipation in `R_iso` (`P_iso = 0`, 100% lossless),
    4. Exact 50%/50% power division `P_load2 = P_avail1 / 2` and `P_load3 = P_avail1 / 2`. -/
theorem m146_port1_split_zero_reflection_and_zero_bridge_dissipation {F : Type u} [OrderedField F]
    {R_in R_out Z_arm : F}
    (hRin : (0 : F) < R_in) (hRout : (0 : F) < R_out) (hZ : (0 : F) < Z_arm)
    (hSq : sq Z_arm = (2 * R_in) * R_out)
    (Vs1 : m146_Phasor F) (V : m146_Port3Phasor F)
    (hKCL : m146_WilkinsonKCL (m146_symWilkinson R_in R_out Z_arm)
              { p1 := Vs1, p2 := m146_pZero, p3 := m146_pZero } V) :
    let W := m146_symWilkinson R_in R_out Z_arm
    V.p1 = m146_pDiv Vs1 2 ∧
    m146_reflPhasor V.p1 Vs1 = m146_pZero ∧
    V.p2 = V.p3 ∧
    V.p2 = m146_pScale (-(R_out / (2 * Z_arm))) (m146_pJ Vs1) ∧
    m146_pDiv (m146_pSub V.p2 V.p3) W.R_iso = m146_pZero ∧
    m146_resPower (m146_pSub V.p2 V.p3) W.R_iso = 0 ∧
    m146_resPower V.p2 R_out = m146_availPower Vs1 R_in / 2 ∧
    m146_resPower V.p3 R_out = m146_availPower Vs1 R_in / 2 ∧
    m146_resPower V.p2 R_out + m146_resPower V.p3 R_out = m146_availPower Vs1 R_in := by
  have hVEq := m146_sym_unique_eq_sol hRin hRout hZ hSq
    { p1 := Vs1, p2 := m146_pZero, p3 := m146_pZero } V hKCL
  have hV1 : V.p1 = m146_pDiv Vs1 2 := by
    rw [hVEq]
    dsimp only [m146_wilkinsonSol, m146_symWilkinson]
    rw [m146_pDiv_zero, m146_pAdd_zero_right, m146_pJ_zero, m146_pScale_zero_right, m146_pSub_zero_right]
  have hRefl1 : m146_reflPhasor V.p1 Vs1 = m146_pZero := by
    dsimp only [m146_reflPhasor]
    rw [hV1]
    exact m146_pSub_self _
  have hV23 : V.p2 = V.p3 := by
    rw [hVEq]
    exact rfl
  have hV2 : V.p2 = m146_pScale (-(R_out / (2 * Z_arm))) (m146_pJ Vs1) := by
    rw [hVEq]
    apply m146_phasor_ext
    · dsimp only [m146_wilkinsonSol, m146_symWilkinson, m146_pSub, m146_pDiv, m146_pScale, m146_pZero]
      rw [m146_zero_div, sub_eq_add_neg, zero_add, neg_mul]
    · dsimp only [m146_wilkinsonSol, m146_symWilkinson, m146_pSub, m146_pDiv, m146_pScale, m146_pZero]
      rw [m146_zero_div, sub_eq_add_neg, zero_add, neg_mul]
  have hIiso : m146_pDiv (m146_pSub V.p2 V.p3) (2 * R_out) = m146_pZero := by
    rw [hV23, m146_pSub_self, m146_pDiv_zero]
  have hPiso : m146_resPower (m146_pSub V.p2 V.p3) (2 * R_out) = 0 := by
    dsimp only [m146_resPower]
    rw [hV23, m146_pSub_self, m146_pNormSq_zero, m146_zero_div]
  have hP2 : m146_resPower V.p2 R_out = m146_availPower Vs1 R_in / 2 := by
    dsimp only [m146_resPower, m146_availPower]
    rw [hV2, m146_pNormSq_pScale, m146_pNormSq_pJ, m146_sq_neg]
    have h2Zne : 2 * Z_arm ≠ 0 := mul_ne_zero two_ne_zero (ne_of_gt hZ)
    have h4Rinne : 4 * R_in ≠ 0 := mul_ne_zero four_ne_zero (ne_of_gt hRin)
    have hRoutne : R_out ≠ 0 := ne_of_gt hRout
    rw [m146_sq_div R_out h2Zne, m146_sq_mul 2 Z_arm, hSq]
    have hSq2eq4 : sq (2 : F) = 4 := by
      dsimp only [sq]
      show (1 + 1) * (1 + 1) = (1 + 1) + (1 + 1)
      rw [mul_add, mul_one]
    rw [hSq2eq4, m146_div_mul_assoc (sq R_out) (m146_pNormSq Vs1) (4 * ((2 * R_in) * R_out))]
    rw [m146_div_div (sq R_out * m146_pNormSq Vs1) (mul_ne_zero four_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (ne_of_gt hRin)) hRoutne)) hRoutne]
    rw [m146_div_div (m146_pNormSq Vs1) h4Rinne two_ne_zero]
    have hDenRearr : (4 * ((2 * R_in) * R_out)) * R_out = sq R_out * ((4 * R_in) * 2) := by
      dsimp only [sq]
      rw [mul_assoc 4 ((2 * R_in) * R_out) R_out, mul_assoc (2 * R_in) R_out R_out]
      rw [← mul_assoc 4 (2 * R_in) (R_out * R_out), mul_comm (4 * (2 * R_in)) (R_out * R_out)]
      rw [mul_comm 2 R_in, ← mul_assoc 4 R_in 2]
    rw [hDenRearr]
    exact m146_mul_div_mul_left (m146_pNormSq Vs1) ((4 * R_in) * 2) (mul_ne_zero hRoutne hRoutne) (mul_ne_zero h4Rinne two_ne_zero)
  have hP3 : m146_resPower V.p3 R_out = m146_availPower Vs1 R_in / 2 := by
    rw [← hV23, hP2]
  have hSumP : m146_resPower V.p2 R_out + m146_resPower V.p3 R_out = m146_availPower Vs1 R_in := by
    rw [hP2, hP3]
    exact m146_add_halves _
  exact ⟨hV1, hRefl1, hV23, hV2, hIiso, hPiso, hP2, hP3, hSumP⟩

-- ============================================================================
-- THEOREM 6: SIMULTANEOUS 3-PORT MATCH & PERFECT PORT-2-TO-3 ISOLATION
-- ============================================================================
/-- **Theorem 6 (`m146_simultaneous_three_port_match_and_perfect_port23_isolation`)**:
    Under Port-2 excitation `(0, Vs2, 0)` (and symmetrically Port-3 excitation `(0, 0, Vs3)`),
    Even and Odd modes interfere constructively at the driven port and destructively at the
    opposite output port, proving:
    1. Exact Port-2 reflectionless match `V2 = Vs2 / 2` (`S22 = (0, 0)`),
    2. Exact zero crosstalk at Port 3: `V3 = (0, 0)` (`S32 = (0, 0)`, `P_load3 = 0`),
    3. Exact selective Odd-mode dissipation: `R_iso` absorbs `50%` of `P_avail2` and Port 1
       receives `50%` of `P_avail2` (`P_load1 = P_iso = P_avail2 / 2`),
    4. Symmetrically under Port-3 drive: `S33 = (0, 0)` and `V2' = (0, 0)` (`S23 = (0, 0)`). -/
theorem m146_simultaneous_three_port_match_and_perfect_port23_isolation {F : Type u} [OrderedField F]
    {R_in R_out Z_arm : F}
    (hRin : (0 : F) < R_in) (hRout : (0 : F) < R_out) (hZ : (0 : F) < Z_arm)
    (hSq : sq Z_arm = (2 * R_in) * R_out)
    (Vs2 Vs3 : m146_Phasor F) (V V' : m146_Port3Phasor F)
    (hKCL2 : m146_WilkinsonKCL (m146_symWilkinson R_in R_out Z_arm)
               { p1 := m146_pZero, p2 := Vs2, p3 := m146_pZero } V)
    (hKCL3 : m146_WilkinsonKCL (m146_symWilkinson R_in R_out Z_arm)
               { p1 := m146_pZero, p2 := m146_pZero, p3 := Vs3 } V') :
    let W := m146_symWilkinson R_in R_out Z_arm
    V.p2 = m146_pDiv Vs2 2 ∧
    m146_reflPhasor V.p2 Vs2 = m146_pZero ∧
    V.p3 = m146_pZero ∧
    m146_resPower V.p3 R_out = 0 ∧
    m146_resPower (m146_pSub V.p2 V.p3) W.R_iso = m146_availPower Vs2 R_out / 2 ∧
    m146_resPower V.p1 R_in = m146_availPower Vs2 R_out / 2 ∧
    m146_reflPhasor V'.p3 Vs3 = m146_pZero ∧
    V'.p2 = m146_pZero := by
  have hVEq2 := m146_sym_unique_eq_sol hRin hRout hZ hSq
    { p1 := m146_pZero, p2 := Vs2, p3 := m146_pZero } V hKCL2
  have hVEq3 := m146_sym_unique_eq_sol hRin hRout hZ hSq
    { p1 := m146_pZero, p2 := m146_pZero, p3 := Vs3 } V' hKCL3
  have hV2 : V.p2 = m146_pDiv Vs2 2 := by
    rw [hVEq2]
    dsimp only [m146_wilkinsonSol, m146_symWilkinson]
    rw [m146_pJ_zero, m146_pScale_zero_right, m146_pSub_zero_right]
  have hRefl2 : m146_reflPhasor V.p2 Vs2 = m146_pZero := by
    dsimp only [m146_reflPhasor]
    rw [hV2]
    exact m146_pSub_self _
  have hV3 : V.p3 = m146_pZero := by
    rw [hVEq2]
    dsimp only [m146_wilkinsonSol, m146_symWilkinson]
    rw [m146_pDiv_zero, m146_pJ_zero, m146_pScale_zero_right, m146_pSub_zero_right]
  have hP3 : m146_resPower V.p3 R_out = 0 := by
    dsimp only [m146_resPower]
    rw [hV3, m146_pNormSq_zero, m146_zero_div]
  have h4eq : sq (2 : F) = 4 := by
    dsimp only [sq]; show (1 + 1) * (1 + 1) = (1 + 1) + (1 + 1); rw [mul_add, mul_one]
  have h4Routne : 4 * R_out ≠ 0 := mul_ne_zero four_ne_zero (ne_of_gt hRout)
  have hPiso : m146_resPower (m146_pSub V.p2 V.p3) (2 * R_out) = m146_availPower Vs2 R_out / 2 := by
    dsimp only [m146_resPower, m146_availPower]
    rw [hV2, hV3, m146_pSub_zero_right, m146_pNormSq_pDiv Vs2 two_ne_zero, h4eq]
    rw [m146_div_div (m146_pNormSq Vs2) four_ne_zero (mul_ne_zero two_ne_zero (ne_of_gt hRout))]
    rw [m146_div_div (m146_pNormSq Vs2) h4Routne two_ne_zero]
    have hDen : 4 * (2 * R_out) = (4 * R_out) * 2 := by
      rw [← mul_assoc 4 2 R_out, mul_comm 4 2, mul_assoc 2 4 R_out, mul_comm 2 (4 * R_out)]
    rw [hDen]
  have hV1 : V.p1 = m146_pScale (-(R_in / (2 * Z_arm))) (m146_pJ Vs2) := by
    rw [hVEq2]
    apply m146_phasor_ext
    · dsimp only [m146_wilkinsonSol, m146_symWilkinson, m146_pSub, m146_pAdd, m146_pDiv, m146_pScale, m146_pJ, m146_pZero]
      rw [m146_zero_div 2, m146_zero_div Z_arm, add_zero, sub_eq_add_neg, zero_add]
      rw [mul_neg, neg_neg, neg_mul_neg]
      rw [m146_mul_div_assoc (R_in / 2) Vs2.im Z_arm, m146_div_mul_assoc R_in Vs2.im 2]
      rw [m146_div_div (R_in * Vs2.im) two_ne_zero (ne_of_gt hZ), ← m146_div_mul_assoc R_in Vs2.im (2 * Z_arm)]
    · dsimp only [m146_wilkinsonSol, m146_symWilkinson, m146_pSub, m146_pAdd, m146_pDiv, m146_pScale, m146_pJ, m146_pZero]
      rw [m146_zero_div 2, m146_zero_div Z_arm, add_zero, sub_eq_add_neg, zero_add, neg_mul]
      rw [m146_mul_div_assoc (R_in / 2) Vs2.re Z_arm, m146_div_mul_assoc R_in Vs2.re 2]
      rw [m146_div_div (R_in * Vs2.re) two_ne_zero (ne_of_gt hZ), ← m146_div_mul_assoc R_in Vs2.re (2 * Z_arm)]
  have hP1 : m146_resPower V.p1 R_in = m146_availPower Vs2 R_out / 2 := by
    dsimp only [m146_resPower, m146_availPower]
    rw [hV1, m146_pNormSq_pScale, m146_pNormSq_pJ, m146_sq_neg]
    have h2Zne : 2 * Z_arm ≠ 0 := mul_ne_zero two_ne_zero (ne_of_gt hZ)
    have hRinne : R_in ≠ 0 := ne_of_gt hRin
    rw [m146_sq_div R_in h2Zne, m146_sq_mul 2 Z_arm, h4eq, hSq]
    rw [m146_div_mul_assoc (sq R_in) (m146_pNormSq Vs2) (4 * ((2 * R_in) * R_out))]
    rw [m146_div_div (sq R_in * m146_pNormSq Vs2) (mul_ne_zero four_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hRinne) (ne_of_gt hRout))) hRinne]
    rw [m146_div_div (m146_pNormSq Vs2) h4Routne two_ne_zero]
    have hDenRearr : (4 * ((2 * R_in) * R_out)) * R_in = sq R_in * ((4 * R_out) * 2) := by
      calc
        (4 * ((2 * R_in) * R_out)) * R_in = (4 * (R_in * (2 * R_out))) * R_in := by
          rw [mul_comm 2 R_in, mul_assoc R_in 2 R_out]
        _ = (R_in * R_in) * (4 * (2 * R_out)) := by
          rw [← mul_assoc 4 R_in (2 * R_out), mul_comm 4 R_in, mul_assoc R_in 4 (2 * R_out)]
          rw [mul_comm (R_in * (4 * (2 * R_out))) R_in, ← mul_assoc R_in R_in _]
        _ = sq R_in * ((4 * R_out) * 2) := by
          rw [← mul_assoc 4 2 R_out, mul_comm 4 2, mul_assoc 2 4 R_out, mul_comm 2 (4 * R_out)]
          rfl
    rw [hDenRearr]
    exact m146_mul_div_mul_left (m146_pNormSq Vs2) ((4 * R_out) * 2) (mul_ne_zero hRinne hRinne) (mul_ne_zero h4Routne two_ne_zero)
  have hV'3 : V'.p3 = m146_pDiv Vs3 2 := by
    rw [hVEq3]
    dsimp only [m146_wilkinsonSol, m146_symWilkinson]
    rw [m146_pJ_zero, m146_pScale_zero_right, m146_pSub_zero_right]
  have hRefl3 : m146_reflPhasor V'.p3 Vs3 = m146_pZero := by
    dsimp only [m146_reflPhasor]; rw [hV'3]; exact m146_pSub_self _
  have hV'2 : V'.p2 = m146_pZero := by
    rw [hVEq3]
    dsimp only [m146_wilkinsonSol, m146_symWilkinson]
    rw [m146_pDiv_zero, m146_pJ_zero, m146_pScale_zero_right, m146_pSub_zero_right]
  exact ⟨hV2, hRefl2, hV3, hP3, hPiso, hP1, hRefl3, hV'2⟩

-- ============================================================================
-- THEOREM 7: COHERENT IN-PHASE DUAL-PA COMBINING (100% EFFICIENCY, P_iso = 0)
-- ============================================================================
/-- **Theorem 7 (`m146_coherent_inphase_pa_combining_hundred_percent_efficiency`)**:
    When two phase-locked equal-amplitude PAs drive Ports 2 and 3 (`Vs2 = Vs3 = V_pa`,
    `Vs1 = (0, 0)`), the Odd mode vanishes identically (`V2 = V3 = V_pa / 2`), yielding
    zero reflection at both PAs, zero bridge dissipation (`P_iso = 0`), and `100%`
    power combining at the Port-1 antenna (`P_load1 = P_avail_PA2 + P_avail_PA3`). -/
theorem m146_coherent_inphase_pa_combining_hundred_percent_efficiency {F : Type u} [OrderedField F]
    {R_in R_out Z_arm : F}
    (hRin : (0 : F) < R_in) (hRout : (0 : F) < R_out) (hZ : (0 : F) < Z_arm)
    (hSq : sq Z_arm = (2 * R_in) * R_out)
    (V_pa : m146_Phasor F) (V : m146_Port3Phasor F)
    (hKCL : m146_WilkinsonKCL (m146_symWilkinson R_in R_out Z_arm)
              { p1 := m146_pZero, p2 := V_pa, p3 := V_pa } V) :
    let W := m146_symWilkinson R_in R_out Z_arm
    V.p2 = m146_pDiv V_pa 2 ∧
    V.p3 = m146_pDiv V_pa 2 ∧
    m146_reflPhasor V.p2 V_pa = m146_pZero ∧
    m146_reflPhasor V.p3 V_pa = m146_pZero ∧
    V.p1 = m146_pScale (-(R_in / Z_arm)) (m146_pJ V_pa) ∧
    m146_resPower (m146_pSub V.p2 V.p3) W.R_iso = 0 ∧
    m146_resPower V.p1 R_in = m146_availPower V_pa R_out + m146_availPower V_pa R_out := by
  have hVEq := m146_sym_unique_eq_sol hRin hRout hZ hSq
    { p1 := m146_pZero, p2 := V_pa, p3 := V_pa } V hKCL
  have hV2 : V.p2 = m146_pDiv V_pa 2 := by
    rw [hVEq]
    dsimp only [m146_wilkinsonSol, m146_symWilkinson]
    rw [m146_pJ_zero, m146_pScale_zero_right, m146_pSub_zero_right]
  have hV3 : V.p3 = m146_pDiv V_pa 2 := by
    rw [hVEq]
    dsimp only [m146_wilkinsonSol, m146_symWilkinson]
    rw [m146_pJ_zero, m146_pScale_zero_right, m146_pSub_zero_right]
  have hR2 : m146_reflPhasor V.p2 V_pa = m146_pZero := by
    dsimp only [m146_reflPhasor]; rw [hV2]; exact m146_pSub_self _
  have hR3 : m146_reflPhasor V.p3 V_pa = m146_pZero := by
    dsimp only [m146_reflPhasor]; rw [hV3]; exact m146_pSub_self _
  have hDoubleDiv : ∀ (x : F), (R_in / 2) * (x / Z_arm + x / Z_arm) = (R_in / Z_arm) * x := by
    intro x
    have hTwo : x / Z_arm + x / Z_arm = 2 * (x / Z_arm) := by
      show x / Z_arm + x / Z_arm = (1 + 1) * (x / Z_arm)
      rw [add_mul, one_mul]
    rw [hTwo, ← mul_assoc (R_in / 2) 2 (x / Z_arm), div_mul_cancel R_in two_ne_zero]
    rw [m146_mul_div_assoc R_in x Z_arm, ← m146_div_mul_assoc R_in x Z_arm]
  have hV1 : V.p1 = m146_pScale (-(R_in / Z_arm)) (m146_pJ V_pa) := by
    rw [hVEq]
    apply m146_phasor_ext
    · dsimp only [m146_wilkinsonSol, m146_symWilkinson, m146_pSub, m146_pAdd, m146_pDiv, m146_pScale, m146_pJ, m146_pZero]
      rw [m146_zero_div, sub_eq_add_neg, zero_add, mul_neg, neg_neg, neg_mul_neg, hDoubleDiv V_pa.im]
    · dsimp only [m146_wilkinsonSol, m146_symWilkinson, m146_pSub, m146_pAdd, m146_pDiv, m146_pScale, m146_pJ, m146_pZero]
      rw [m146_zero_div, sub_eq_add_neg, zero_add, neg_mul, hDoubleDiv V_pa.re]
  have hPiso : m146_resPower (m146_pSub V.p2 V.p3) (2 * R_out) = 0 := by
    dsimp only [m146_resPower]
    rw [hV2, hV3, m146_pSub_self, m146_pNormSq_zero, m146_zero_div]
  have hP1 : m146_resPower V.p1 R_in = m146_availPower V_pa R_out + m146_availPower V_pa R_out := by
    dsimp only [m146_resPower, m146_availPower]
    rw [hV1, m146_pNormSq_pScale, m146_pNormSq_pJ, m146_sq_neg]
    have hZne : Z_arm ≠ 0 := ne_of_gt hZ
    have hRinne : R_in ≠ 0 := ne_of_gt hRin
    have hRoutne : R_out ≠ 0 := ne_of_gt hRout
    rw [m146_sq_div R_in hZne, hSq]
    rw [m146_div_mul_assoc (sq R_in) (m146_pNormSq V_pa) ((2 * R_in) * R_out)]
    rw [m146_div_div (sq R_in * m146_pNormSq V_pa) (mul_ne_zero (mul_ne_zero two_ne_zero hRinne) hRoutne) hRinne]
    have hDenL : ((2 * R_in) * R_out) * R_in = sq R_in * (2 * R_out) := by
      calc
        ((2 * R_in) * R_out) * R_in = ((2 * R_out) * R_in) * R_in := by
          rw [mul_assoc 2 R_in R_out, mul_comm R_in R_out, ← mul_assoc 2 R_out R_in]
        _ = sq R_in * (2 * R_out) := by
          rw [mul_assoc (2 * R_out) R_in R_in, mul_comm (2 * R_out) (R_in * R_in)]
          rfl
    rw [hDenL, m146_mul_div_mul_left (m146_pNormSq V_pa) (2 * R_out) (ne_of_gt (sq_pos_of_ne_zero hRinne)) (mul_ne_zero two_ne_zero hRoutne)]
    rw [m146_div_add_div_same]
    have hNum2 : m146_pNormSq V_pa + m146_pNormSq V_pa = 2 * m146_pNormSq V_pa := by
      show m146_pNormSq V_pa + m146_pNormSq V_pa = (1 + 1) * m146_pNormSq V_pa
      rw [add_mul, one_mul]
    have hDen4 : 4 * R_out = 2 * (2 * R_out) := by
      have h422 : (4 : F) = 2 * 2 := by
        show (1 + 1) + (1 + 1) = (1 + 1) * (1 + 1)
        rw [mul_add, mul_one]
      rw [h422, mul_assoc]
    rw [hNum2, hDen4, m146_mul_div_mul_left (m146_pNormSq V_pa) (2 * R_out) two_ne_zero (mul_ne_zero two_ne_zero hRoutne)]
  exact ⟨hV2, hV3, hR2, hR3, hV1, hPiso, hP1⟩

-- ============================================================================
-- THEOREM 8: SINGLE-PA FAILURE GRACEFUL ISOLATION & HALF-POWER SURVIVAL
-- ============================================================================
/-- **Theorem 8 (`m146_single_pa_failure_graceful_isolation_and_half_power_survival`)**:
    Compares healthy dual-PA combining (`Vs2 = V_pa, Vs3 = V_pa`) against single-PA
    failure (`Vs2 = V_pa, Vs3 = (0, 0)` with passive Port-3 output termination `R_out`):
    1. Zero Load-Pulling on Surviving PA 2: `V_fault.p2 = V_healthy.p2 = V_pa / 2`,
       identical PA-2 output current, and zero reflected wave `S22 = (0, 0)`,
    2. Complete Fault Isolation of Dead PA 3: `V_fault.p3 = (0, 0)` (`P_into_PA3 = 0`),
    3. Graceful Half-Power Survival: antenna receives `P_avail_PA2 / 2` (`-3 dB` of
       surviving PA, `-6 dB` of dual-PA peak) while `R_iso` safely dumps `P_avail_PA2 / 2`. -/
theorem m146_single_pa_failure_graceful_isolation_and_half_power_survival {F : Type u} [OrderedField F]
    {R_in R_out Z_arm : F}
    (hRin : (0 : F) < R_in) (hRout : (0 : F) < R_out) (hZ : (0 : F) < Z_arm)
    (hSq : sq Z_arm = (2 * R_in) * R_out)
    (V_pa : m146_Phasor F) (V_healthy V_fault : m146_Port3Phasor F)
    (hHealthy : m146_WilkinsonKCL (m146_symWilkinson R_in R_out Z_arm)
                  { p1 := m146_pZero, p2 := V_pa, p3 := V_pa } V_healthy)
    (hFault : m146_WilkinsonKCL (m146_symWilkinson R_in R_out Z_arm)
                { p1 := m146_pZero, p2 := V_pa, p3 := m146_pZero } V_fault) :
    let W := m146_symWilkinson R_in R_out Z_arm
    V_fault.p2 = V_healthy.p2 ∧
    m146_pDiv (m146_pSub V_pa V_fault.p2) R_out = m146_pDiv (m146_pSub V_pa V_healthy.p2) R_out ∧
    m146_reflPhasor V_fault.p2 V_pa = m146_pZero ∧
    V_fault.p3 = m146_pZero ∧
    m146_resPower V_fault.p3 R_out = 0 ∧
    m146_resPower V_fault.p1 R_in = m146_availPower V_pa R_out / 2 ∧
    m146_resPower (m146_pSub V_fault.p2 V_fault.p3) W.R_iso = m146_availPower V_pa R_out / 2 ∧
    4 * m146_resPower V_fault.p1 R_in = m146_resPower V_healthy.p1 R_in := by
  have hH := m146_coherent_inphase_pa_combining_hundred_percent_efficiency hRin hRout hZ hSq V_pa V_healthy hHealthy
  have hM := m146_sym_satisfies_matching hRin hRout hZ hSq
  let V_dummy := m146_wilkinsonSol (m146_symWilkinson R_in R_out Z_arm)
    { p1 := m146_pZero, p2 := m146_pZero, p3 := m146_pZero }
  have hKDummy : m146_WilkinsonKCL (m146_symWilkinson R_in R_out Z_arm)
      { p1 := m146_pZero, p2 := m146_pZero, p3 := m146_pZero } V_dummy :=
    m146_closed_form_satisfies_wilkinson_kcl _ _ hM.1 hM.2.1 hM.2.2.1 hM.2.2.2
  have hF2 := m146_simultaneous_three_port_match_and_perfect_port23_isolation hRin hRout hZ hSq
    V_pa m146_pZero V_fault V_dummy hFault hKDummy
  have hEqP2 : V_fault.p2 = V_healthy.p2 := hF2.1.trans hH.1.symm
  have hEqI2 : m146_pDiv (m146_pSub V_pa V_fault.p2) R_out =
      m146_pDiv (m146_pSub V_pa V_healthy.p2) R_out := by
    rw [hEqP2]
  have hQuarter : 4 * m146_resPower V_fault.p1 R_in = m146_resPower V_healthy.p1 R_in := by
    rw [hF2.2.2.2.2.2.1, hH.2.2.2.2.2.2]
    have h4 : (4 : F) = 2 * 2 := by
      show (1 + 1) + (1 + 1) = (1 + 1) * (1 + 1)
      rw [mul_add, mul_one]
    rw [h4, mul_assoc 2 2 _, mul_div_cancel_left _ two_ne_zero]
    show (1 + 1) * m146_availPower V_pa R_out = _
    rw [add_mul, one_mul]
  exact ⟨hEqP2, hEqI2, hF2.2.1, hF2.2.2.1, hF2.2.2.2.1, hF2.2.2.2.2.2.1, hF2.2.2.2.2.1, hQuarter⟩

-- ============================================================================
-- THEOREM 9: ARBITRARY AMPLITUDE/PHASE IMBALANCE COMBINING LOSS LAW
-- ============================================================================
/-- **Theorem 9 (`m146_phase_imbalance_combining_loss_law`)**:
    Under arbitrary dual-PA excitations `(0, Vs2, Vs3)` on the lumped-Pi Wilkinson combiner:
    1. Neither PA suffers cross-load-pulling (`S22 = (0,0)` and `S33 = (0,0)` for ALL `Vs2, Vs3`!),
    2. Exact vector sum/difference power partition:
       `P_load1 = |Vs2 + Vs3|^2 / (8 * R_out)`, `P_iso = |Vs2 - Vs3|^2 / (8 * R_out)`,
       and `P_load1 + P_iso = P_avail2 + P_avail3`,
    3. Exact half-angle phase-imbalance law: for equal-amplitude PAs with symmetric phase
       offset `Vs2 = (ch + j*sh) * V0`, `Vs3 = (ch - j*sh) * V0` (`ch^2 + sh^2 = 1`, i.e.,
       `ch = cos(dphi/2)`, `sh = sin(dphi/2)`),
       `P_load1 = P_tot * ch^2` and `P_iso = P_tot * sh^2` (`P_tot * sin^2(dphi/2)`). -/
theorem m146_phase_imbalance_combining_loss_law {F : Type u} [OrderedField F]
    {R_in R_out Z_arm : F}
    (hRin : (0 : F) < R_in) (hRout : (0 : F) < R_out) (hZ : (0 : F) < Z_arm)
    (hSq : sq Z_arm = (2 * R_in) * R_out)
    (Vs2 Vs3 : m146_Phasor F) (V : m146_Port3Phasor F)
    (hKCL : m146_WilkinsonKCL (m146_symWilkinson R_in R_out Z_arm)
              { p1 := m146_pZero, p2 := Vs2, p3 := Vs3 } V) :
    let W := m146_symWilkinson R_in R_out Z_arm
    let eight : F := 4 + 4
    m146_reflPhasor V.p2 Vs2 = m146_pZero ∧
    m146_reflPhasor V.p3 Vs3 = m146_pZero ∧
    m146_resPower V.p1 R_in = m146_pNormSq (m146_pAdd Vs2 Vs3) / (eight * R_out) ∧
    m146_resPower (m146_pSub V.p2 V.p3) W.R_iso = m146_pNormSq (m146_pSub Vs2 Vs3) / (eight * R_out) ∧
    m146_resPower V.p1 R_in + m146_resPower (m146_pSub V.p2 V.p3) W.R_iso =
      m146_availPower Vs2 R_out + m146_availPower Vs3 R_out ∧
    (∀ (ch sh : F) (V0 : m146_Phasor F),
      sq ch + sq sh = 1 →
      Vs2 = m146_pMul { re := ch, im := sh } V0 →
      Vs3 = m146_pMul { re := ch, im := -sh } V0 →
      m146_resPower V.p1 R_in = (m146_availPower V0 R_out + m146_availPower V0 R_out) * sq ch ∧
      m146_resPower (m146_pSub V.p2 V.p3) W.R_iso =
        (m146_availPower V0 R_out + m146_availPower V0 R_out) * sq sh) := by
  have hVEq := m146_sym_unique_eq_sol hRin hRout hZ hSq
    { p1 := m146_pZero, p2 := Vs2, p3 := Vs3 } V hKCL
  have hV2 : V.p2 = m146_pDiv Vs2 2 := by
    rw [hVEq]
    dsimp only [m146_wilkinsonSol, m146_symWilkinson]
    rw [m146_pJ_zero, m146_pScale_zero_right, m146_pSub_zero_right]
  have hV3 : V.p3 = m146_pDiv Vs3 2 := by
    rw [hVEq]
    dsimp only [m146_wilkinsonSol, m146_symWilkinson]
    rw [m146_pJ_zero, m146_pScale_zero_right, m146_pSub_zero_right]
  have hR2 : m146_reflPhasor V.p2 Vs2 = m146_pZero := by
    dsimp only [m146_reflPhasor]; rw [hV2]; exact m146_pSub_self _
  have hR3 : m146_reflPhasor V.p3 Vs3 = m146_pZero := by
    dsimp only [m146_reflPhasor]; rw [hV3]; exact m146_pSub_self _
  let eight : F := 4 + 4
  have hEightPos : (0 : F) < eight := add_pos four_pos four_pos
  have hEightNe : eight ≠ 0 := ne_of_gt hEightPos
  have h4eq : sq (2 : F) = 4 := by
    dsimp only [sq]; show (1 + 1) * (1 + 1) = (1 + 1) + (1 + 1); rw [mul_add, mul_one]
  have h4x2 : (4 : F) * 2 = eight := by
    dsimp only [eight]
    show (4 : F) * (1 + 1) = 4 + 4
    rw [mul_add, mul_one]
  have hRoutne : R_out ≠ 0 := ne_of_gt hRout
  have hRinne : R_in ≠ 0 := ne_of_gt hRin
  have hZne : Z_arm ≠ 0 := ne_of_gt hZ
  have hV1 : V.p1 = m146_pScale (-(R_in / (2 * Z_arm))) (m146_pJ (m146_pAdd Vs2 Vs3)) := by
    rw [hVEq]
    apply m146_phasor_ext
    · dsimp only [m146_wilkinsonSol, m146_symWilkinson, m146_pSub, m146_pAdd, m146_pDiv, m146_pScale, m146_pJ, m146_pZero]
      rw [m146_zero_div, m146_div_add_div_same, sub_eq_add_neg, zero_add, mul_neg, neg_neg, neg_mul_neg]
      rw [m146_mul_div_assoc (R_in / 2) _ Z_arm, m146_div_mul_assoc R_in _ 2]
      rw [m146_div_div _ two_ne_zero hZne, ← m146_div_mul_assoc R_in _ (2 * Z_arm)]
    · dsimp only [m146_wilkinsonSol, m146_symWilkinson, m146_pSub, m146_pAdd, m146_pDiv, m146_pScale, m146_pJ, m146_pZero]
      rw [m146_zero_div, m146_div_add_div_same, sub_eq_add_neg, zero_add, neg_mul]
      rw [m146_mul_div_assoc (R_in / 2) _ Z_arm, m146_div_mul_assoc R_in _ 2]
      rw [m146_div_div _ two_ne_zero hZne, ← m146_div_mul_assoc R_in _ (2 * Z_arm)]
  have hP1 : m146_resPower V.p1 R_in = m146_pNormSq (m146_pAdd Vs2 Vs3) / (eight * R_out) := by
    dsimp only [m146_resPower]
    rw [hV1, m146_pNormSq_pScale, m146_pNormSq_pJ, m146_sq_neg]
    rw [m146_sq_div R_in (mul_ne_zero two_ne_zero hZne), m146_sq_mul 2 Z_arm, h4eq, hSq]
    rw [m146_div_mul_assoc (sq R_in) _ (4 * ((2 * R_in) * R_out))]
    rw [m146_div_div _ (mul_ne_zero four_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hRinne) hRoutne)) hRinne]
    have hDen : (4 * ((2 * R_in) * R_out)) * R_in = sq R_in * (eight * R_out) := by
      dsimp only [sq]
      rw [← mul_assoc 4 (2 * R_in) R_out, ← mul_assoc 4 2 R_in, h4x2]
      rw [mul_assoc eight R_in R_out, mul_comm R_in R_out, ← mul_assoc eight R_out R_in]
      rw [mul_assoc (eight * R_out) R_in R_in, mul_comm (eight * R_out) (R_in * R_in)]
    rw [hDen]
    exact m146_mul_div_mul_left _ (eight * R_out) (mul_ne_zero hRinne hRinne) (mul_ne_zero hEightNe hRoutne)
  have hSub23 : m146_pSub V.p2 V.p3 = m146_pDiv (m146_pSub Vs2 Vs3) 2 := by
    rw [hV2, hV3]
    exact m146_phasor_ext (m146_div_sub_div_same _ _ 2) (m146_div_sub_div_same _ _ 2)
  have hPiso : m146_resPower (m146_pSub V.p2 V.p3) (2 * R_out) =
      m146_pNormSq (m146_pSub Vs2 Vs3) / (eight * R_out) := by
    dsimp only [m146_resPower]
    rw [hSub23, m146_pNormSq_pDiv _ two_ne_zero, h4eq]
    rw [m146_div_div _ four_ne_zero (mul_ne_zero two_ne_zero hRoutne)]
    rw [← mul_assoc 4 2 R_out, h4x2]
  have hPart : m146_resPower V.p1 R_in + m146_resPower (m146_pSub V.p2 V.p3) (2 * R_out) =
      m146_availPower Vs2 R_out + m146_availPower Vs3 R_out := by
    rw [hP1, hPiso, m146_div_add_div_same, m146_parallelogram_phasor Vs2 Vs3]
    dsimp only [m146_availPower]
    rw [m146_div_add_div_same]
    have h8eq : eight * R_out = 2 * (4 * R_out) := by
      rw [← h4x2, mul_comm 4 2, mul_assoc]
    rw [h8eq]
    exact m146_mul_div_mul_left _ (4 * R_out) two_ne_zero (mul_ne_zero four_ne_zero hRoutne)
  have hHalfAngle : ∀ (ch sh : F) (V0 : m146_Phasor F),
      sq ch + sq sh = 1 →
      Vs2 = m146_pMul { re := ch, im := sh } V0 →
      Vs3 = m146_pMul { re := ch, im := -sh } V0 →
      m146_resPower V.p1 R_in = (m146_availPower V0 R_out + m146_availPower V0 R_out) * sq ch ∧
      m146_resPower (m146_pSub V.p2 V.p3) (2 * R_out) =
        (m146_availPower V0 R_out + m146_availPower V0 R_out) * sq sh := by
    intro ch sh V0 _ hVs2 hVs3
    have hSumPh : m146_pAdd Vs2 Vs3 = m146_pScale (2 * ch) V0 := by
      rw [hVs2, hVs3]
      apply m146_phasor_ext
      · dsimp only [m146_pAdd, m146_pMul, m146_pScale]
        rw [neg_mul, sub_eq_add_neg (ch * V0.re) (-(sh * V0.im)), neg_neg]
        rw [sub_eq_add_neg (ch * V0.re) (sh * V0.im)]
        rw [add_add_add_comm (ch * V0.re) (-(sh * V0.im)) (ch * V0.re) (sh * V0.im)]
        rw [neg_add_cancel, add_zero]
        show ch * V0.re + ch * V0.re = ((1 + 1) * ch) * V0.re
        rw [add_mul 1 1 ch, one_mul, add_mul]
      · dsimp only [m146_pAdd, m146_pMul, m146_pScale]
        rw [neg_mul, add_add_add_comm (ch * V0.im) (sh * V0.re) (ch * V0.im) (-(sh * V0.re))]
        rw [add_neg_cancel, add_zero]
        show ch * V0.im + ch * V0.im = ((1 + 1) * ch) * V0.im
        rw [add_mul 1 1 ch, one_mul, add_mul]
    have hDiffPh : m146_pSub Vs2 Vs3 = m146_pScale (2 * sh) (m146_pJ V0) := by
      rw [hVs2, hVs3]
      apply m146_phasor_ext
      · dsimp only [m146_pSub, m146_pMul, m146_pScale, m146_pJ]
        rw [neg_mul, sub_eq_add_neg (ch * V0.re) (-(sh * V0.im)), neg_neg]
        rw [sub_eq_add_neg (ch * V0.re - sh * V0.im) _, sub_eq_add_neg (ch * V0.re) (sh * V0.im), neg_add]
        rw [add_add_add_comm (ch * V0.re) (-(sh * V0.im)) (-(ch * V0.re)) (-(sh * V0.im))]
        rw [add_neg_cancel, zero_add, mul_neg, ← neg_add]
        have hTwoSh : sh * V0.im + sh * V0.im = (2 * sh) * V0.im := by
          show sh * V0.im + sh * V0.im = ((1 + 1) * sh) * V0.im
          rw [add_mul 1 1 sh, one_mul, add_mul]
        rw [hTwoSh]
      · dsimp only [m146_pSub, m146_pMul, m146_pScale, m146_pJ]
        rw [neg_mul, sub_eq_add_neg (_ + _) (_ + _), neg_add, neg_neg]
        rw [add_add_add_comm (ch * V0.im) (sh * V0.re) (-(ch * V0.im)) (sh * V0.re)]
        rw [add_neg_cancel, zero_add]
        show sh * V0.re + sh * V0.re = ((1 + 1) * sh) * V0.re
        rw [add_mul 1 1 sh, one_mul, add_mul]
    have hTot : m146_availPower V0 R_out + m146_availPower V0 R_out =
        (4 * m146_pNormSq V0) / (eight * R_out) := by
      dsimp only [m146_availPower]
      rw [m146_div_add_div_same]
      have hTwoN : m146_pNormSq V0 + m146_pNormSq V0 = 2 * m146_pNormSq V0 := by
        show m146_pNormSq V0 + m146_pNormSq V0 = (1 + 1) * m146_pNormSq V0
        rw [add_mul, one_mul]
      rw [hTwoN]
      have h4eq2x2 : (4 : F) * m146_pNormSq V0 = 2 * (2 * m146_pNormSq V0) := by
        rw [← mul_assoc 2 2 _, ← h4eq]
        rfl
      have h8eq : eight * R_out = 2 * (4 * R_out) := by
        rw [← h4x2, mul_comm 4 2, mul_assoc]
      rw [h4eq2x2, h8eq]
      exact (m146_mul_div_mul_left (2 * m146_pNormSq V0) (4 * R_out) two_ne_zero (mul_ne_zero four_ne_zero hRoutne)).symm
    have hCosLaw : m146_resPower V.p1 R_in = (m146_availPower V0 R_out + m146_availPower V0 R_out) * sq ch := by
      rw [hP1, hSumPh, m146_pNormSq_pScale, m146_sq_mul 2 ch, h4eq, hTot]
      rw [m146_div_mul_assoc (4 * m146_pNormSq V0) (sq ch) (eight * R_out)]
      rw [mul_assoc 4 (m146_pNormSq V0) (sq ch), mul_comm (m146_pNormSq V0) (sq ch), ← mul_assoc]
    have hSinLaw : m146_resPower (m146_pSub V.p2 V.p3) (2 * R_out) =
        (m146_availPower V0 R_out + m146_availPower V0 R_out) * sq sh := by
      rw [hPiso, hDiffPh, m146_pNormSq_pScale, m146_pNormSq_pJ, m146_sq_mul 2 sh, h4eq, hTot]
      rw [m146_div_mul_assoc (4 * m146_pNormSq V0) (sq sh) (eight * R_out)]
      rw [mul_assoc 4 (m146_pNormSq V0) (sq sh), mul_comm (m146_pNormSq V0) (sq sh), ← mul_assoc]
    exact ⟨hCosLaw, hSinLaw⟩
  exact ⟨hR2, hR3, hP1, hPiso, hPart, hHalfAngle⟩

-- ============================================================================
-- THEOREM 10: GENERAL POLYNOMIAL-MATCHED ASYMMETRIC WILKINSON COMBINER/DIVIDER
-- ============================================================================
/-- **Theorem 10 (`m146_general_asymmetric_wilkinson_simultaneous_match_and_isolation`)**:
    For ANY positive 6-element Wilkinson junction `W = (R1, R2, R3, Z2, Z3, R_iso)` obeying
    the three purely polynomial matching conditions (`R_iso = R2 + R3`, `R2 * Z3 = R3 * Z2`,
    `R3 * Z2^2 = R1 * R2 * (R2 + R3)`, zero square-root axiom!), proves:
    1. Existence & uniqueness of the exact nodal KCL solution `V = m146_wilkinsonSol W Vs`,
    2. Under Port-1 transmit `(Vs1, 0, 0)`: `S11 = (0,0)`, `V2 = V3`, `P_iso = 0`,
       `R2 * P_load2 = R3 * P_load3` (`P2 / P3 = R3 / R2`), and `P_load2 + P_load3 = P_avail1`,
    3. Under Port-2 drive `(0, Vs2, 0)`: `S22 = (0,0)` and `V3 = (0,0)` (`S32 = (0,0)`),
    4. Under Port-3 drive `(0, 0, Vs3)`: `S33 = (0,0)` and `V2 = (0,0)` (`S23 = (0,0)`). -/
theorem m146_general_asymmetric_wilkinson_simultaneous_match_and_isolation
    {F : Type u} [OrderedField F]
    (W : m146_WilkinsonNet F)
    (hPos : m146_WilkinsonPos W)
    (hIso : W.R_iso = W.R2 + W.R3)
    (hRatio : W.R2 * W.Z3 = W.R3 * W.Z2)
    (hMatch : W.R3 * sq W.Z2 = (W.R1 * W.R2) * (W.R2 + W.R3)) :
    (∀ Vs V : m146_Port3Phasor F, m146_WilkinsonKCL W Vs V ↔ V = m146_wilkinsonSol W Vs) ∧
    (∀ (Vs1 : m146_Phasor F) (V : m146_Port3Phasor F),
      m146_WilkinsonKCL W { p1 := Vs1, p2 := m146_pZero, p3 := m146_pZero } V →
      m146_reflPhasor V.p1 Vs1 = m146_pZero ∧
      V.p2 = V.p3 ∧
      m146_resPower (m146_pSub V.p2 V.p3) W.R_iso = 0 ∧
      W.R2 * m146_resPower V.p2 W.R2 = W.R3 * m146_resPower V.p3 W.R3 ∧
      m146_resPower V.p2 W.R2 + m146_resPower V.p3 W.R3 = m146_availPower Vs1 W.R1) ∧
    (∀ (Vs2 : m146_Phasor F) (V : m146_Port3Phasor F),
      m146_WilkinsonKCL W { p1 := m146_pZero, p2 := Vs2, p3 := m146_pZero } V →
      m146_reflPhasor V.p2 Vs2 = m146_pZero ∧ V.p3 = m146_pZero) ∧
    (∀ (Vs3 : m146_Phasor F) (V : m146_Port3Phasor F),
      m146_WilkinsonKCL W { p1 := m146_pZero, p2 := m146_pZero, p3 := Vs3 } V →
      m146_reflPhasor V.p3 Vs3 = m146_pZero ∧ V.p2 = m146_pZero) := by
  have hAux := m146_asym_aux_identities hPos hRatio hMatch
  have hIff : ∀ Vs V : m146_Port3Phasor F, m146_WilkinsonKCL W Vs V ↔ V = m146_wilkinsonSol W Vs := by
    intro Vs V
    have hEx := m146_closed_form_satisfies_wilkinson_kcl W Vs hPos hIso hRatio hMatch
    constructor
    · intro hK
      exact (m146_wilkinson_nodal_kcl_uniqueness_and_tellegen_balance W Vs hPos).2.1 V _ hK hEx
    · intro hEq
      rw [hEq]
      exact hEx
  have hP1Split : ∀ (Vs1 : m146_Phasor F) (V : m146_Port3Phasor F),
      m146_WilkinsonKCL W { p1 := Vs1, p2 := m146_pZero, p3 := m146_pZero } V →
      m146_reflPhasor V.p1 Vs1 = m146_pZero ∧
      V.p2 = V.p3 ∧
      m146_resPower (m146_pSub V.p2 V.p3) W.R_iso = 0 ∧
      W.R2 * m146_resPower V.p2 W.R2 = W.R3 * m146_resPower V.p3 W.R3 ∧
      m146_resPower V.p2 W.R2 + m146_resPower V.p3 W.R3 = m146_availPower Vs1 W.R1 := by
    intro Vs1 V hK
    have hEq := (hIff _ V).mp hK
    have hV1 : V.p1 = m146_pDiv Vs1 2 := by
      rw [hEq]
      dsimp only [m146_wilkinsonSol]
      rw [m146_pDiv_zero, m146_pDiv_zero, m146_pAdd_zero_right, m146_pJ_zero, m146_pScale_zero_right, m146_pSub_zero_right]
    have hRefl1 : m146_reflPhasor V.p1 Vs1 = m146_pZero := by
      dsimp only [m146_reflPhasor]; rw [hV1]; exact m146_pSub_self _
    have hV23 : V.p2 = V.p3 := by
      rw [hEq]
      dsimp only [m146_wilkinsonSol]
      rw [hAux.2.2]
    have hPiso : m146_resPower (m146_pSub V.p2 V.p3) W.R_iso = 0 := by
      dsimp only [m146_resPower]
      rw [hV23, m146_pSub_self, m146_pNormSq_zero, m146_zero_div]
    have hR2ne : W.R2 ≠ 0 := ne_of_gt hPos.2.1
    have hR3ne : W.R3 ≠ 0 := ne_of_gt hPos.2.2.1
    have hR1ne : W.R1 ≠ 0 := ne_of_gt hPos.1
    have hZ2ne : W.Z2 ≠ 0 := ne_of_gt hPos.2.2.2.1
    have hR23ne : W.R2 + W.R3 ≠ 0 := ne_of_gt (add_pos hPos.2.1 hPos.2.2.1)
    have hPowerRatio : W.R2 * m146_resPower V.p2 W.R2 = W.R3 * m146_resPower V.p3 W.R3 := by
      dsimp only [m146_resPower]
      rw [mul_div_cancel_left _ hR2ne, mul_div_cancel_left _ hR3ne, hV23]
    have hV2Val : V.p2 = m146_pScale (-(W.R2 / (2 * W.Z2))) (m146_pJ Vs1) := by
      rw [hEq]
      apply m146_phasor_ext
      · dsimp only [m146_wilkinsonSol, m146_pSub, m146_pDiv, m146_pScale, m146_pZero]
        rw [m146_zero_div, sub_eq_add_neg, zero_add, neg_mul]
      · dsimp only [m146_wilkinsonSol, m146_pSub, m146_pDiv, m146_pScale, m146_pZero]
        rw [m146_zero_div, sub_eq_add_neg, zero_add, neg_mul]
    have h4eq : sq (2 : F) = 4 := by
      dsimp only [sq]; show (1 + 1) * (1 + 1) = (1 + 1) + (1 + 1); rw [mul_add, mul_one]
    have hNormV2 : m146_pNormSq V.p2 =
        (W.R2 * W.R3 * m146_pNormSq Vs1) / ((4 * W.R1) * (W.R2 + W.R3)) := by
      rw [hV2Val, m146_pNormSq_pScale, m146_pNormSq_pJ, m146_sq_neg]
      rw [m146_sq_div W.R2 (mul_ne_zero two_ne_zero hZ2ne), m146_sq_mul 2 W.Z2, h4eq]
      rw [m146_div_mul_assoc (sq W.R2) (m146_pNormSq Vs1) (4 * sq W.Z2)]
      have hDenR : (4 * W.R1) * (W.R2 + W.R3) ≠ 0 :=
        mul_ne_zero (mul_ne_zero four_ne_zero hR1ne) hR23ne
      have hDenL : 4 * sq W.Z2 ≠ 0 := mul_ne_zero four_ne_zero (mul_ne_zero hZ2ne hZ2ne)
      apply (eq_div_iff_mul_eq hDenR).mpr
      apply eq_of_mul_right_cancel hDenL
      calc
        (((4 * W.R1) * (W.R2 + W.R3)) * ((sq W.R2 * m146_pNormSq Vs1) / (4 * sq W.Z2))) * (4 * sq W.Z2)
          = ((4 * W.R1) * (W.R2 + W.R3)) * (((sq W.R2 * m146_pNormSq Vs1) / (4 * sq W.Z2)) * (4 * sq W.Z2)) :=
              mul_assoc _ _ _
        _ = ((4 * W.R1) * (W.R2 + W.R3)) * (sq W.R2 * m146_pNormSq Vs1) := by
              rw [div_mul_cancel _ hDenL]
        _ = ((4 * W.R2) * m146_pNormSq Vs1) * ((W.R1 * W.R2) * (W.R2 + W.R3)) := by
              dsimp only [sq]
              rw [mul_assoc 4 W.R1 (W.R2 + W.R3)]
              rw [mul_mul_mul_comm 4 (W.R1 * (W.R2 + W.R3)) (W.R2 * W.R2) (m146_pNormSq Vs1)]
              rw [← mul_assoc 4 W.R2 W.R2]
              rw [mul_comm (W.R1 * (W.R2 + W.R3)) (m146_pNormSq Vs1)]
              rw [mul_mul_mul_comm (4 * W.R2) W.R2 (m146_pNormSq Vs1) (W.R1 * (W.R2 + W.R3))]
              rw [← mul_assoc W.R2 W.R1 (W.R2 + W.R3), mul_comm W.R2 W.R1]
        _ = ((4 * W.R2) * m146_pNormSq Vs1) * (W.R3 * sq W.Z2) := by rw [← hMatch]
        _ = (W.R2 * W.R3 * m146_pNormSq Vs1) * (4 * sq W.Z2) := by
              rw [mul_mul_mul_comm (4 * W.R2) (m146_pNormSq Vs1) W.R3 (sq W.Z2)]
              rw [mul_assoc 4 W.R2 W.R3, mul_comm 4 (W.R2 * W.R3)]
              rw [mul_mul_mul_comm (W.R2 * W.R3) 4 (m146_pNormSq Vs1) (sq W.Z2)]
    have hLosslessSum : m146_resPower V.p2 W.R2 + m146_resPower V.p3 W.R3 = m146_availPower Vs1 W.R1 := by
      dsimp only [m146_resPower, m146_availPower]
      rw [← hV23, hNormV2]
      have hDen4 : (4 * W.R1) * (W.R2 + W.R3) ≠ 0 :=
        mul_ne_zero (mul_ne_zero four_ne_zero hR1ne) hR23ne
      rw [m146_div_div _ hDen4 hR2ne, m146_div_div _ hDen4 hR3ne]
      have hL : (W.R2 * W.R3 * m146_pNormSq Vs1) / (((4 * W.R1) * (W.R2 + W.R3)) * W.R2) =
          (W.R3 * m146_pNormSq Vs1) / ((4 * W.R1) * (W.R2 + W.R3)) := by
        rw [mul_assoc W.R2 W.R3 (m146_pNormSq Vs1), mul_comm ((4 * W.R1) * (W.R2 + W.R3)) W.R2]
        exact m146_mul_div_mul_left _ _ hR2ne hDen4
      have hR : (W.R2 * W.R3 * m146_pNormSq Vs1) / (((4 * W.R1) * (W.R2 + W.R3)) * W.R3) =
          (W.R2 * m146_pNormSq Vs1) / ((4 * W.R1) * (W.R2 + W.R3)) := by
        rw [mul_comm W.R2 W.R3, mul_assoc W.R3 W.R2 (m146_pNormSq Vs1)]
        rw [mul_comm ((4 * W.R1) * (W.R2 + W.R3)) W.R3]
        exact m146_mul_div_mul_left _ _ hR3ne hDen4
      rw [hL, hR, m146_div_add_div_same, ← add_mul W.R3 W.R2 (m146_pNormSq Vs1), add_comm W.R3 W.R2]
      rw [mul_comm (W.R2 + W.R3) (m146_pNormSq Vs1)]
      exact m146_mul_div_mul_right (m146_pNormSq Vs1) (4 * W.R1) (mul_ne_zero four_ne_zero hR1ne) hR23ne
    exact ⟨hRefl1, hV23, hPiso, hPowerRatio, hLosslessSum⟩
  have hP2Drive : ∀ (Vs2 : m146_Phasor F) (V : m146_Port3Phasor F),
      m146_WilkinsonKCL W { p1 := m146_pZero, p2 := Vs2, p3 := m146_pZero } V →
      m146_reflPhasor V.p2 Vs2 = m146_pZero ∧ V.p3 = m146_pZero := by
    intro Vs2 V hK
    have hEq := (hIff _ V).mp hK
    have hV2 : V.p2 = m146_pDiv Vs2 2 := by
      rw [hEq]; dsimp only [m146_wilkinsonSol]
      rw [m146_pJ_zero, m146_pScale_zero_right, m146_pSub_zero_right]
    have hV3 : V.p3 = m146_pZero := by
      rw [hEq]; dsimp only [m146_wilkinsonSol]
      rw [m146_pDiv_zero, m146_pJ_zero, m146_pScale_zero_right, m146_pSub_zero_right]
    have hRefl2 : m146_reflPhasor V.p2 Vs2 = m146_pZero := by
      dsimp only [m146_reflPhasor]; rw [hV2]; exact m146_pSub_self _
    exact ⟨hRefl2, hV3⟩
  have hP3Drive : ∀ (Vs3 : m146_Phasor F) (V : m146_Port3Phasor F),
      m146_WilkinsonKCL W { p1 := m146_pZero, p2 := m146_pZero, p3 := Vs3 } V →
      m146_reflPhasor V.p3 Vs3 = m146_pZero ∧ V.p2 = m146_pZero := by
    intro Vs3 V hK
    have hEq := (hIff _ V).mp hK
    have hV3 : V.p3 = m146_pDiv Vs3 2 := by
      rw [hEq]; dsimp only [m146_wilkinsonSol]
      rw [m146_pJ_zero, m146_pScale_zero_right, m146_pSub_zero_right]
    have hV2 : V.p2 = m146_pZero := by
      rw [hEq]; dsimp only [m146_wilkinsonSol]
      rw [m146_pDiv_zero, m146_pJ_zero, m146_pScale_zero_right, m146_pSub_zero_right]
    have hRefl3 : m146_reflPhasor V.p3 Vs3 = m146_pZero := by
      dsimp only [m146_reflPhasor]; rw [hV3]; exact m146_pSub_self _
    exact ⟨hRefl3, hV2⟩
  exact ⟨hIff, hP1Split, hP2Drive, hP3Drive⟩

-- ============================================================================
-- THEOREM 11: SQRT(2)-FREE ASYMMETRIC k^2 : 1 RATIONAL WILKINSON SYNTHESIS
-- ============================================================================

def m146_rationalAsymWilkinson {F : Type u} [OrderedField F] (R_base k : F) : m146_WilkinsonNet F :=
  { R1    := R_base,
    R2    := (1 + sq k) * R_base,
    R3    := (sq k * (1 + sq k)) * R_base,
    Z2    := ((1 + sq k) / k) * R_base,
    Z3    := (k * (1 + sq k)) * R_base,
    R_iso := sq (1 + sq k) * R_base }

/-- **Theorem 11 (`m146_sqrt2_free_asymmetric_power_ratio_wilkinson_synthesis`)**:
    Over ANY `OrderedField F` (zero `sqrt(2)`, zero `sqrt(1 + k^2)`!), for ANY base
    resistance `R_base > 0` and ANY rational split parameter `k > 0`, the 100% rational
    6-element network `W = m146_rationalAsymWilkinson R_base k`:
    1. Has strictly positive rational component values `(R1, R2, R3, Z2, Z3, R_iso)`,
    2. Satisfies all three exact asymmetric Wilkinson polynomial matching equations,
    3. Under Port-1 transmit `(Vs1, 0, 0)`: achieves `S11 = (0,0)`, `V2 = V3 = -(k/2)*(j Vs1)`,
       zero isolation-bridge loss `P_iso = 0`, exact `k^2 : 1` power division
       `P_load2 = k^2 * P_load3`, and `P_load2 + P_load3 = P_avail1`,
    4. Achieves exact output reflectionless match & bidirectional isolation (`S22 = S33 = S23 = S32 = (0,0)`),
    5. Under unequal-power coherent PA combining (`Vs2 = Vs3 = V_pa`, `P_avail2 = k^2 * P_avail3`),
       achieves `P_iso = 0` and `100%` combining efficiency `P_load1 = P_avail2 + P_avail3`. -/
theorem m146_sqrt2_free_asymmetric_power_ratio_wilkinson_synthesis {F : Type u} [OrderedField F]
    {R_base k : F} (hRb : (0 : F) < R_base) (hk : (0 : F) < k) :
    let W := m146_rationalAsymWilkinson R_base k
    m146_WilkinsonPos W ∧
    W.R_iso = W.R2 + W.R3 ∧
    W.R2 * W.Z3 = W.R3 * W.Z2 ∧
    W.R3 * sq W.Z2 = (W.R1 * W.R2) * (W.R2 + W.R3) ∧
    (∀ (Vs1 : m146_Phasor F) (V : m146_Port3Phasor F),
      m146_WilkinsonKCL W { p1 := Vs1, p2 := m146_pZero, p3 := m146_pZero } V →
      m146_reflPhasor V.p1 Vs1 = m146_pZero ∧
      V.p2 = m146_pScale (-(k / 2)) (m146_pJ Vs1) ∧
      V.p3 = V.p2 ∧
      m146_resPower (m146_pSub V.p2 V.p3) W.R_iso = 0 ∧
      m146_resPower V.p2 W.R2 = sq k * m146_resPower V.p3 W.R3 ∧
      m146_resPower V.p2 W.R2 + m146_resPower V.p3 W.R3 = m146_availPower Vs1 W.R1) ∧
    (∀ (Vs2 : m146_Phasor F) (V : m146_Port3Phasor F),
      m146_WilkinsonKCL W { p1 := m146_pZero, p2 := Vs2, p3 := m146_pZero } V →
      m146_reflPhasor V.p2 Vs2 = m146_pZero ∧ V.p3 = m146_pZero) ∧
    (∀ (V_pa : m146_Phasor F) (Vc : m146_Port3Phasor F),
      m146_WilkinsonKCL W { p1 := m146_pZero, p2 := V_pa, p3 := V_pa } Vc →
      m146_resPower (m146_pSub Vc.p2 Vc.p3) W.R_iso = 0 ∧
      m146_availPower V_pa W.R2 = sq k * m146_availPower V_pa W.R3 ∧
      m146_resPower Vc.p1 W.R1 = m146_availPower V_pa W.R2 + m146_availPower V_pa W.R3) := by
  let W := m146_rationalAsymWilkinson R_base k
  have hkne : k ≠ 0 := ne_of_gt hk
  have hRbne : R_base ≠ 0 := ne_of_gt hRb
  have hSqKPos : (0 : F) < sq k := sq_pos_of_ne_zero hkne
  have h1pPos : (0 : F) < 1 + sq k := add_pos OrderedField.zero_lt_one hSqKPos
  have h1pne : 1 + sq k ≠ 0 := ne_of_gt h1pPos
  have hPos : m146_WilkinsonPos W := by
    dsimp only [W, m146_rationalAsymWilkinson, m146_WilkinsonPos]
    exact ⟨hRb,
      OrderedField.mul_pos h1pPos hRb,
      OrderedField.mul_pos (OrderedField.mul_pos hSqKPos h1pPos) hRb,
      OrderedField.mul_pos (div_pos h1pPos hk) hRb,
      OrderedField.mul_pos (OrderedField.mul_pos hk h1pPos) hRb,
      OrderedField.mul_pos (sq_pos_of_ne_zero h1pne) hRb⟩
  have hIso : W.R_iso = W.R2 + W.R3 := by
    dsimp only [W, m146_rationalAsymWilkinson, sq]
    rw [← add_mul ((1 + k * k)) ((k * k) * (1 + k * k)) R_base]
    have hFactor : (1 + k * k) + (k * k) * (1 + k * k) = (1 + k * k) * (1 + k * k) := by
      calc
        (1 + k * k) + (k * k) * (1 + k * k)
          = 1 * (1 + k * k) + (k * k) * (1 + k * k) := by rw [one_mul]
        _ = (1 + k * k) * (1 + k * k) := (add_mul 1 (k * k) (1 + k * k)).symm
    rw [hFactor]
  have hRatio : W.R2 * W.Z3 = W.R3 * W.Z2 := by
    dsimp only [W, m146_rationalAsymWilkinson]
    rw [mul_mul_mul_comm ((1 + sq k)) R_base (k * (1 + sq k)) R_base]
    rw [mul_mul_mul_comm (sq k * (1 + sq k)) R_base ((1 + sq k) / k) R_base]
    have hCore : (1 + sq k) * (k * (1 + sq k)) = (sq k * (1 + sq k)) * ((1 + sq k) / k) := by
      dsimp only [sq]
      rw [mul_assoc (k * k) (1 + k * k) ((1 + k * k) / k)]
      rw [mul_comm (1 + k * k) ((1 + k * k) / k)]
      rw [← mul_assoc (k * k) ((1 + k * k) / k) (1 + k * k)]
      rw [mul_assoc k k ((1 + k * k) / k), mul_div_cancel_left (1 + k * k) hkne]
      rw [mul_comm (k * (1 + k * k)) (1 + k * k)]
    rw [hCore]
  have hMatch : W.R3 * sq W.Z2 = (W.R1 * W.R2) * (W.R2 + W.R3) := by
    rw [← hIso]
    dsimp only [W, m146_rationalAsymWilkinson]
    rw [m146_sq_mul ((1 + sq k) / k) R_base, m146_sq_div (1 + sq k) hkne]
    have hCancelSqK : (sq k * (1 + sq k)) * (sq (1 + sq k) / sq k) = (1 + sq k) * sq (1 + sq k) := by
      rw [mul_comm (sq k) (1 + sq k), mul_assoc (1 + sq k) (sq k) _]
      rw [mul_div_cancel_left _ (ne_of_gt hSqKPos)]
    calc
      ((sq k * (1 + sq k)) * R_base) * ((sq (1 + sq k) / sq k) * sq R_base)
        = ((sq k * (1 + sq k)) * (sq (1 + sq k) / sq k)) * (R_base * sq R_base) :=
            mul_mul_mul_comm _ _ _ _
      _ = ((1 + sq k) * sq (1 + sq k)) * (R_base * sq R_base) := by rw [hCancelSqK]
      _ = (R_base * ((1 + sq k) * R_base)) * (sq (1 + sq k) * R_base) := by
            dsimp only [sq]
            rw [mul_comm R_base ((1 + k * k) * R_base)]
            rw [mul_mul_mul_comm (1 + k * k) ((1 + k * k) * (1 + k * k)) R_base (R_base * R_base)]
            rw [← mul_assoc ((1 + k * k) * (1 + k * k)) R_base R_base]
            rw [mul_comm (((1 + k * k) * (1 + k * k)) * R_base) R_base]
            rw [← mul_assoc ((1 + k * k) * R_base) R_base _]
  have hGen := m146_general_asymmetric_wilkinson_simultaneous_match_and_isolation W hPos hIso hRatio hMatch
  have hSplit : ∀ (Vs1 : m146_Phasor F) (V : m146_Port3Phasor F),
      m146_WilkinsonKCL W { p1 := Vs1, p2 := m146_pZero, p3 := m146_pZero } V →
      m146_reflPhasor V.p1 Vs1 = m146_pZero ∧
      V.p2 = m146_pScale (-(k / 2)) (m146_pJ Vs1) ∧
      V.p3 = V.p2 ∧
      m146_resPower (m146_pSub V.p2 V.p3) W.R_iso = 0 ∧
      m146_resPower V.p2 W.R2 = sq k * m146_resPower V.p3 W.R3 ∧
      m146_resPower V.p2 W.R2 + m146_resPower V.p3 W.R3 = m146_availPower Vs1 W.R1 := by
    intro Vs1 V hK
    have hG1 := hGen.2.1 Vs1 V hK
    have hEq := (hGen.1 _ V).mp hK
    have hGain : W.R2 / (2 * W.Z2) = k / 2 := by
      dsimp only [W, m146_rationalAsymWilkinson]
      have h2Z2ne : 2 * (((1 + sq k) / k) * R_base) ≠ 0 := ne_of_gt (OrderedField.mul_pos two_pos hPos.2.2.2.1)
      apply (eq_div_iff_mul_eq two_ne_zero).mpr
      apply eq_of_mul_right_cancel h2Z2ne
      calc
        (2 * (((1 + sq k) * R_base) / (2 * (((1 + sq k) / k) * R_base)))) * (2 * (((1 + sq k) / k) * R_base))
          = 2 * ((((1 + sq k) * R_base) / (2 * (((1 + sq k) / k) * R_base))) * (2 * (((1 + sq k) / k) * R_base))) :=
              mul_assoc 2 _ _
        _ = 2 * ((1 + sq k) * R_base) := by rw [div_mul_cancel _ h2Z2ne]
        _ = k * (2 * (((1 + sq k) / k) * R_base)) := by
              rw [← mul_assoc k 2 _, mul_comm k 2, mul_assoc 2 k _]
              rw [← mul_assoc k ((1 + sq k) / k) R_base, mul_div_cancel_left _ hkne]
    have hV2 : V.p2 = m146_pScale (-(k / 2)) (m146_pJ Vs1) := by
      rw [hEq]
      apply m146_phasor_ext
      · dsimp only [m146_wilkinsonSol, m146_pSub, m146_pDiv, m146_pScale, m146_pZero]
        rw [m146_zero_div, sub_eq_add_neg, zero_add, hGain, neg_mul]
      · dsimp only [m146_wilkinsonSol, m146_pSub, m146_pDiv, m146_pScale, m146_pZero]
        rw [m146_zero_div, sub_eq_add_neg, zero_add, hGain, neg_mul]
    have hK2Ratio : m146_resPower V.p2 W.R2 = sq k * m146_resPower V.p3 W.R3 := by
      apply m146_eq_of_mul_left_cancel (ne_of_gt hPos.2.1)
      rw [hG1.2.2.2.1]
      dsimp only [W, m146_rationalAsymWilkinson]
      rw [← mul_assoc ((1 + sq k) * R_base) (sq k) _]
      rw [mul_comm ((1 + sq k) * R_base) (sq k), mul_assoc (sq k) (1 + sq k) R_base]
    exact ⟨hG1.1, hV2, hG1.2.1.symm, hG1.2.2.1, hK2Ratio, hG1.2.2.2.2⟩
  have hCombine : ∀ (V_pa : m146_Phasor F) (Vc : m146_Port3Phasor F),
      m146_WilkinsonKCL W { p1 := m146_pZero, p2 := V_pa, p3 := V_pa } Vc →
      m146_resPower (m146_pSub Vc.p2 Vc.p3) W.R_iso = 0 ∧
      m146_availPower V_pa W.R2 = sq k * m146_availPower V_pa W.R3 ∧
      m146_resPower Vc.p1 W.R1 = m146_availPower V_pa W.R2 + m146_availPower V_pa W.R3 := by
    intro V_pa Vc hKc
    have hEq := (hGen.1 _ Vc).mp hKc
    have hVc2 : Vc.p2 = m146_pDiv V_pa 2 := by
      rw [hEq]; dsimp only [m146_wilkinsonSol]
      rw [m146_pJ_zero, m146_pScale_zero_right, m146_pSub_zero_right]
    have hVc3 : Vc.p3 = m146_pDiv V_pa 2 := by
      rw [hEq]; dsimp only [m146_wilkinsonSol]
      rw [m146_pJ_zero, m146_pScale_zero_right, m146_pSub_zero_right]
    have hPiso0 : m146_resPower (m146_pSub Vc.p2 Vc.p3) W.R_iso = 0 := by
      dsimp only [m146_resPower]
      rw [hVc2, hVc3, m146_pSub_self, m146_pNormSq_zero, m146_zero_div]
    have hAvailRatio : m146_availPower V_pa W.R2 = sq k * m146_availPower V_pa W.R3 := by
      dsimp only [m146_availPower, W, m146_rationalAsymWilkinson]
      rw [m146_mul_div_assoc (sq k) (m146_pNormSq V_pa) (4 * ((sq k * (1 + sq k)) * R_base))]
      have hDenRearr : 4 * ((sq k * (1 + sq k)) * R_base) = sq k * (4 * ((1 + sq k) * R_base)) := by
        rw [mul_assoc (sq k) (1 + sq k) R_base, ← mul_assoc 4 (sq k) ((1 + sq k) * R_base)]
        rw [mul_comm 4 (sq k), mul_assoc (sq k) 4 _]
      rw [hDenRearr]
      exact (m146_mul_div_mul_left _ _ (ne_of_gt hSqKPos)
        (mul_ne_zero four_ne_zero (mul_ne_zero h1pne hRbne))).symm
    -- Use Theorem 3 global Tellegen active-power balance to get 100% combining efficiency cleanly!
    have hTel := (m146_wilkinson_nodal_kcl_uniqueness_and_tellegen_balance W _ hPos).1 Vc hKc
    have hTelEq := hTel.1
    rw [hPiso0] at hTelEq
    have hSelf1 : m146_pDot Vc.p1 (m146_pDiv (m146_pSub m146_pZero Vc.p1) W.R1) =
        -(m146_resPower Vc.p1 W.R1) := by
      dsimp only [m146_pDot, m146_pDiv, m146_pSub, m146_pZero, m146_resPower, m146_pNormSq, sq]
      rw [sub_eq_add_neg 0 Vc.p1.re, zero_add, sub_eq_add_neg 0 Vc.p1.im, zero_add]
      rw [m146_mul_div_assoc, m146_mul_div_assoc, mul_neg, mul_neg, m146_div_add_div_same, ← neg_add, m146_neg_div]
    have hHalfMatchDot : ∀ (R : F), R ≠ 0 →
        m146_pDot (m146_pDiv V_pa 2) (m146_pDiv (m146_pSub V_pa (m146_pDiv V_pa 2)) R) =
          m146_availPower V_pa R := by
      intro R hR
      have hSubHalf : ∀ (x : F), x - x / 2 = x / 2 := by
        intro x
        calc
          x - x / 2 = (x / 2 + x / 2) - x / 2 := by rw [m146_add_halves x]
          _ = x / 2 := add_sub_cancel _ _
      have h4eq : (2 : F) * 2 = 4 := by
        show (1 + 1) * (1 + 1) = (1 + 1) + (1 + 1)
        rw [mul_add, mul_one]
      dsimp only [m146_pDot, m146_pDiv, m146_pSub, m146_availPower, m146_pNormSq, sq]
      rw [hSubHalf V_pa.re, hSubHalf V_pa.im]
      rw [m146_div_div V_pa.re two_ne_zero hR, m146_div_div V_pa.im two_ne_zero hR]
      rw [m146_div_mul_div V_pa.re V_pa.re two_ne_zero (mul_ne_zero two_ne_zero hR)]
      rw [m146_div_mul_div V_pa.im V_pa.im two_ne_zero (mul_ne_zero two_ne_zero hR)]
      rw [← mul_assoc 2 2 R, h4eq, m146_div_add_div_same]
    rw [hSelf1, hVc2, hVc3] at hTelEq
    rw [hHalfMatchDot W.R2 (ne_of_gt hPos.2.1), hHalfMatchDot W.R3 (ne_of_gt hPos.2.2.1)] at hTelEq
    rw [add_assoc (-(m146_resPower Vc.p1 W.R1)) _ _] at hTelEq
    have hEff : m146_resPower Vc.p1 W.R1 = m146_availPower V_pa W.R2 + m146_availPower V_pa W.R3 :=
      (neg_neg _).symm.trans (eq_neg_of_add_eq_zero hTelEq).symm
    exact ⟨hPiso0, hAvailRatio, hEff⟩
  exact ⟨hPos, hIso, hRatio, hMatch, hSplit, hGen.2.2.1, hCombine⟩

-- ============================================================================
-- THEOREM 12: RF PA COMBINER & 4:1 ASYMMETRIC SPLITTER RATIONAL MASTER WITNESS
-- ============================================================================
/-- **Theorem 12 (`m146_rf_pa_combiner_rational_master_witness`)**:
    Hardware rational master witness over ANY `OrderedField F` (matching SPICE Pack 36):
    - Witness A (`k = 1`, `R_base = 500`): `(R1, R2, R3, Z2, Z3, R_iso) = (500, 1000, 1000, 1000, 1000, 2000)` Ohm!
      Proves exact Port-1 50/50 split (`P_iso = 0`), Port-2 reflectionless match & zero Port-3 crosstalk,
      100% dual-PA coherent combining vs zero-load-pulling single-PA failure survival, and `3:4:5`
      Pythagorean phase-imbalance bridge dissipation `P_iso / P_tot = 9 / 25`.
    - Witness B (`k = 2`, `R_base = 200`): `(R1, R2, R3, Z2, Z3, R_iso) = (200, 1000, 4000, 500, 2000, 5000)` Ohm!
      Proves exact `4 : 1` lossless power split (`P_load2 = 4 * P_load3`, `P_iso = 0`), `S11 = (0,0)`,
      and exact Port-2-to-Port-3 isolation `V3 = (0,0)`. -/
theorem m146_rf_pa_combiner_rational_master_witness {F : Type u} [OrderedField F] :
    let R100 : F := sq (m146_natF 10)
    let W_sym := m146_rationalAsymWilkinson (m146_natF 5 * R100) 1
    let W_4to1 := m146_rationalAsymWilkinson (m146_natF 2 * R100) 2
    let Vs20 : m146_Phasor F := { re := m146_natF 20, im := 0 }
    W_sym.R1 = m146_natF 5 * R100 ∧
    W_sym.R2 = m146_natF 10 * R100 ∧
    W_sym.Z2 = m146_natF 10 * R100 ∧
    W_sym.R_iso = m146_natF 20 * R100 ∧
    W_4to1.R1 = m146_natF 2 * R100 ∧
    W_4to1.R2 = m146_natF 10 * R100 ∧
    W_4to1.R3 = m146_natF 40 * R100 ∧
    W_4to1.Z2 = m146_natF 5 * R100 ∧
    W_4to1.Z3 = m146_natF 20 * R100 ∧
    W_4to1.R_iso = m146_natF 50 * R100 ∧
    (let V_tx := m146_wilkinsonSol W_sym { p1 := Vs20, p2 := m146_pZero, p3 := m146_pZero }
     m146_reflPhasor V_tx.p1 Vs20 = m146_pZero ∧
     m146_resPower (m146_pSub V_tx.p2 V_tx.p3) W_sym.R_iso = 0 ∧
     m146_resPower V_tx.p2 W_sym.R2 = m146_resPower V_tx.p3 W_sym.R3) ∧
    (let V_iso := m146_wilkinsonSol W_sym { p1 := m146_pZero, p2 := Vs20, p3 := m146_pZero }
     let V_pa2 := m146_wilkinsonSol W_sym { p1 := m146_pZero, p2 := Vs20, p3 := Vs20 }
     V_iso.p3 = m146_pZero ∧
     V_iso.p2 = V_pa2.p2 ∧
     4 * m146_resPower V_iso.p1 W_sym.R1 = m146_resPower V_pa2.p1 W_sym.R1) ∧
    (let ch : F := m146_natF 4 / m146_natF 5
     let sh : F := m146_natF 3 / m146_natF 5
     let V_imb := m146_wilkinsonSol W_sym
       { p1 := m146_pZero,
         p2 := m146_pMul { re := ch, im := sh } Vs20,
         p3 := m146_pMul { re := ch, im := -sh } Vs20 }
     m146_resPower (m146_pSub V_imb.p2 V_imb.p3) W_sym.R_iso =
       (m146_availPower Vs20 W_sym.R2 + m146_availPower Vs20 W_sym.R2) * (m146_natF 9 / m146_natF 25)) ∧
    (let V_asym := m146_wilkinsonSol W_4to1 { p1 := Vs20, p2 := m146_pZero, p3 := m146_pZero }
     let V_aiso := m146_wilkinsonSol W_4to1 { p1 := m146_pZero, p2 := Vs20, p3 := m146_pZero }
     m146_reflPhasor V_asym.p1 Vs20 = m146_pZero ∧
     m146_resPower (m146_pSub V_asym.p2 V_asym.p3) W_4to1.R_iso = 0 ∧
     m146_resPower V_asym.p2 W_4to1.R2 = 4 * m146_resPower V_asym.p3 W_4to1.R3 ∧
     V_aiso.p3 = m146_pZero) := by
  let R100 : F := sq (m146_natF 10)
  have h10Pos : (0 : F) < m146_natF 10 := m146_natF_succ_pos 9
  have hR100Pos : (0 : F) < R100 := sq_pos_of_ne_zero (ne_of_gt h10Pos)
  have h2Pos : (0 : F) < m146_natF 2 := m146_natF_succ_pos 1
  have h5Pos : (0 : F) < m146_natF 5 := m146_natF_succ_pos 4
  have h500Pos : (0 : F) < m146_natF 5 * R100 := OrderedField.mul_pos h5Pos hR100Pos
  have h200Pos : (0 : F) < m146_natF 2 * R100 := OrderedField.mul_pos h2Pos hR100Pos

  let W_sym := m146_rationalAsymWilkinson (m146_natF 5 * R100) 1
  let W_4to1 := m146_rationalAsymWilkinson (m146_natF 2 * R100) 2
  let Vs20 : m146_Phasor F := { re := m146_natF 20, im := 0 }

  have hNat1 : (m146_natF 1 : F) = 1 := zero_add 1
  have hNat2 : (m146_natF 2 : F) = 2 := by
    show (0 + 1) + 1 = 1 + 1
    rw [zero_add]
  have hNat4 : (m146_natF 4 : F) = 4 := by
    calc
      (m146_natF 4 : F) = m146_natF (2 + 2) := rfl
      _ = m146_natF 2 + m146_natF 2 := m146_natF_add 2 2
      _ = 2 + 2 := by rw [hNat2]
      _ = 4 := rfl
  have hSq1 : sq (1 : F) = 1 := mul_one 1
  have h1pSq1 : (1 : F) + sq 1 = m146_natF 2 := by
    rw [hSq1, hNat2]; rfl
  have hSq2 : sq (2 : F) = 4 := by
    dsimp only [sq]; show (1 + 1) * (1 + 1) = (1 + 1) + (1 + 1); rw [mul_add, mul_one]
  have h1pSq2 : (1 : F) + sq 2 = m146_natF 5 := by
    rw [hSq2, ← hNat1, ← hNat4, ← m146_natF_add 1 4]

  have hOnePos : (0 : F) < (1 : F) := OrderedField.zero_lt_one
  have hWsymR1 : W_sym.R1 = m146_natF 5 * R100 := rfl
  have hWsymR2 : W_sym.R2 = m146_natF 10 * R100 := by
    dsimp only [W_sym, m146_rationalAsymWilkinson]
    rw [h1pSq1, ← mul_assoc (m146_natF 2) (m146_natF 5) R100, ← m146_natF_mul 2 5]
  have hWsymZ2 : W_sym.Z2 = m146_natF 10 * R100 := by
    dsimp only [W_sym, m146_rationalAsymWilkinson]
    have hDiv1 : ((1 : F) + sq 1) / 1 = m146_natF 2 := by
      rw [h1pSq1, div_eq_mul_inv]
      have hInv1 : inv (1 : F) = 1 := by
        calc
          inv (1 : F) = (1 : F) * inv 1 := (one_mul _).symm
          _ = 1 := mul_inv_cancel (ne_of_gt hOnePos)
      rw [hInv1, mul_one]
    rw [hDiv1, ← mul_assoc (m146_natF 2) (m146_natF 5) R100, ← m146_natF_mul 2 5]
  have hWsymRiso : W_sym.R_iso = m146_natF 20 * R100 := by
    dsimp only [W_sym, m146_rationalAsymWilkinson]
    rw [h1pSq1]
    dsimp only [sq]
    rw [← m146_natF_mul 2 2, ← mul_assoc (m146_natF (2 * 2)) (m146_natF 5) R100, ← m146_natF_mul 4 5]

  have hW4R1 : W_4to1.R1 = m146_natF 2 * R100 := rfl
  have hW4R2 : W_4to1.R2 = m146_natF 10 * R100 := by
    dsimp only [W_4to1, m146_rationalAsymWilkinson]
    rw [h1pSq2, ← mul_assoc (m146_natF 5) (m146_natF 2) R100, ← m146_natF_mul 5 2]
  have hW4R3 : W_4to1.R3 = m146_natF 40 * R100 := by
    dsimp only [W_4to1, m146_rationalAsymWilkinson]
    rw [h1pSq2, hSq2, ← hNat4, ← m146_natF_mul 4 5]
    rw [← mul_assoc (m146_natF (4 * 5)) (m146_natF 2) R100, ← m146_natF_mul 20 2]
  have hW4Z2 : W_4to1.Z2 = m146_natF 5 * R100 := by
    dsimp only [W_4to1, m146_rationalAsymWilkinson]
    rw [h1pSq2, hNat2, ← mul_assoc (m146_natF 5 / 2) 2 R100, div_mul_cancel _ two_ne_zero]
  have hW4Z3 : W_4to1.Z3 = m146_natF 20 * R100 := by
    dsimp only [W_4to1, m146_rationalAsymWilkinson]
    rw [h1pSq2, ← hNat2, ← m146_natF_mul 2 5]
    rw [← mul_assoc (m146_natF (2 * 5)) (m146_natF 2) R100, ← m146_natF_mul 10 2]
  have hW4Riso : W_4to1.R_iso = m146_natF 50 * R100 := by
    dsimp only [W_4to1, m146_rationalAsymWilkinson]
    rw [h1pSq2]
    dsimp only [sq]
    rw [← m146_natF_mul 5 5, ← mul_assoc (m146_natF (5 * 5)) (m146_natF 2) R100, ← m146_natF_mul 25 2]

  have hWsymEq : W_sym = m146_symWilkinson (m146_natF 5 * R100) (m146_natF 10 * R100) (m146_natF 10 * R100) := by
    have hWsymR3 : W_sym.R3 = m146_natF 10 * R100 := by
      dsimp only [W_sym, m146_rationalAsymWilkinson]
      have h1p1 : (1 : F) + 1 = m146_natF 2 := hNat2.symm
      rw [hSq1, one_mul, h1p1, ← mul_assoc (m146_natF 2) (m146_natF 5) R100, ← m146_natF_mul 2 5]
    have hWsymZ3 : W_sym.Z3 = m146_natF 10 * R100 := by
      dsimp only [W_sym, m146_rationalAsymWilkinson]
      rw [one_mul, h1pSq1, ← mul_assoc (m146_natF 2) (m146_natF 5) R100, ← m146_natF_mul 2 5]
    have h2x10 : 2 * (m146_natF 10 * R100) = m146_natF 20 * R100 := by
      rw [← hNat2, ← mul_assoc (m146_natF 2) (m146_natF 10) R100, ← m146_natF_mul 2 10]
    have hExt : ∀ (A B : m146_WilkinsonNet F),
        A.R1 = B.R1 → A.R2 = B.R2 → A.R3 = B.R3 → A.Z2 = B.Z2 → A.Z3 = B.Z3 → A.R_iso = B.R_iso → A = B := by
      intro A B e1 e2 e3 e4 e5 e6
      cases A with
      | mk a1 a2 a3 a4 a5 a6 =>
          cases B with
          | mk b1 b2 b3 b4 b5 b6 =>
              dsimp only at e1 e2 e3 e4 e5 e6
              rw [e1, e2, e3, e4, e5, e6]
    exact hExt _ _ hWsymR1 hWsymR2 hWsymR3 hWsymZ2 hWsymZ3 (hWsymRiso.trans h2x10.symm)

  have hSymThm := m146_sqrt2_free_asymmetric_power_ratio_wilkinson_synthesis h500Pos hOnePos
  have hSymGen := m146_general_asymmetric_wilkinson_simultaneous_match_and_isolation
    W_sym hSymThm.1 hSymThm.2.1 hSymThm.2.2.1 hSymThm.2.2.2.1

  -- Symmetric transmit check
  let V_tx := m146_wilkinsonSol W_sym { p1 := Vs20, p2 := m146_pZero, p3 := m146_pZero }
  have hK_tx : m146_WilkinsonKCL W_sym { p1 := Vs20, p2 := m146_pZero, p3 := m146_pZero } V_tx :=
    (hSymGen.1 _ V_tx).mpr rfl
  have hTx := hSymThm.2.2.2.2.1 Vs20 V_tx hK_tx
  have hTxP23 : m146_resPower V_tx.p2 W_sym.R2 = m146_resPower V_tx.p3 W_sym.R3 := by
    have h := hTx.2.2.2.2.1
    rw [hSq1, one_mul] at h
    exact h

  -- Symmetric fault & combining check
  have h1000Pos : (0 : F) < m146_natF 10 * R100 := OrderedField.mul_pos h10Pos hR100Pos
  have hSq1000 : sq (m146_natF 10 * R100) = (2 * (m146_natF 5 * R100)) * (m146_natF 10 * R100) := by
    dsimp only [sq]
    rw [← hNat2, ← mul_assoc (m146_natF 2) (m146_natF 5) R100, ← m146_natF_mul 2 5]
  let V_iso := m146_wilkinsonSol W_sym { p1 := m146_pZero, p2 := Vs20, p3 := m146_pZero }
  let V_pa2 := m146_wilkinsonSol W_sym { p1 := m146_pZero, p2 := Vs20, p3 := Vs20 }
  have hK_iso : m146_WilkinsonKCL (m146_symWilkinson (m146_natF 5 * R100) (m146_natF 10 * R100) (m146_natF 10 * R100))
      { p1 := m146_pZero, p2 := Vs20, p3 := m146_pZero } V_iso := by
    rw [← hWsymEq]
    exact (hSymGen.1 _ V_iso).mpr rfl
  have hK_pa2 : m146_WilkinsonKCL (m146_symWilkinson (m146_natF 5 * R100) (m146_natF 10 * R100) (m146_natF 10 * R100))
      { p1 := m146_pZero, p2 := Vs20, p3 := Vs20 } V_pa2 := by
    rw [← hWsymEq]
    exact (hSymGen.1 _ V_pa2).mpr rfl
  have hFaultRes := m146_single_pa_failure_graceful_isolation_and_half_power_survival
    h500Pos h1000Pos h1000Pos hSq1000 Vs20 V_pa2 V_iso hK_pa2 hK_iso

  -- 3:4:5 Pythagorean phase-imbalance check
  let ch : F := m146_natF 4 / m146_natF 5
  let sh : F := m146_natF 3 / m146_natF 5
  have h5ne : (m146_natF 5 : F) ≠ 0 := ne_of_gt h5Pos
  have h25ne : (m146_natF 25 : F) ≠ 0 := ne_of_gt (m146_natF_succ_pos 24)
  have hSqSh : sq sh = m146_natF 9 / m146_natF 25 := by
    dsimp only [sh]
    rw [m146_sq_div (m146_natF 3) h5ne]
    dsimp only [sq]
    rw [← m146_natF_mul 3 3, ← m146_natF_mul 5 5]
  have hPyth : sq ch + sq sh = 1 := by
    dsimp only [ch]
    rw [m146_sq_div (m146_natF 4) h5ne, hSqSh]
    dsimp only [sq]
    rw [← m146_natF_mul 4 4, ← m146_natF_mul 5 5]
    have r16 : (m146_natF (4 * 4) : F) = m146_natF 16 := rfl
    have r25 : (m146_natF (5 * 5) : F) = m146_natF 25 := rfl
    rw [r16, r25, m146_div_add_div_same, ← m146_natF_add 16 9]
    have r16p9 : (m146_natF (16 + 9) : F) = m146_natF 25 := rfl
    rw [r16p9]
    exact m146_div_self h25ne
  let V_imb := m146_wilkinsonSol W_sym
    { p1 := m146_pZero,
      p2 := m146_pMul { re := ch, im := sh } Vs20,
      p3 := m146_pMul { re := ch, im := -sh } Vs20 }
  have hK_imb : m146_WilkinsonKCL (m146_symWilkinson (m146_natF 5 * R100) (m146_natF 10 * R100) (m146_natF 10 * R100))
      { p1 := m146_pZero,
        p2 := m146_pMul { re := ch, im := sh } Vs20,
        p3 := m146_pMul { re := ch, im := -sh } Vs20 } V_imb := by
    rw [← hWsymEq]
    exact (hSymGen.1 _ V_imb).mpr rfl
  have hImbLaw := (m146_phase_imbalance_combining_loss_law h500Pos h1000Pos h1000Pos hSq1000
    (m146_pMul { re := ch, im := sh } Vs20) (m146_pMul { re := ch, im := -sh } Vs20) V_imb hK_imb).2.2.2.2.2
    ch sh Vs20 hPyth rfl rfl
  have hImbIso : m146_resPower (m146_pSub V_imb.p2 V_imb.p3) W_sym.R_iso =
      (m146_availPower Vs20 W_sym.R2 + m146_availPower Vs20 W_sym.R2) * (m146_natF 9 / m146_natF 25) := by
    have hRisoEq : W_sym.R_iso = 2 * (m146_natF 10 * R100) := by
      rw [hWsymEq]; rfl
    rw [hRisoEq, hWsymR2, ← hSqSh]
    exact hImbLaw.2

  -- Asymmetric 4:1 Wilkinson check
  have h4Thm := m146_sqrt2_free_asymmetric_power_ratio_wilkinson_synthesis h200Pos two_pos
  have h4Gen := m146_general_asymmetric_wilkinson_simultaneous_match_and_isolation
    W_4to1 h4Thm.1 h4Thm.2.1 h4Thm.2.2.1 h4Thm.2.2.2.1
  let V_asym := m146_wilkinsonSol W_4to1 { p1 := Vs20, p2 := m146_pZero, p3 := m146_pZero }
  let V_aiso := m146_wilkinsonSol W_4to1 { p1 := m146_pZero, p2 := Vs20, p3 := m146_pZero }
  have hK_asym : m146_WilkinsonKCL W_4to1 { p1 := Vs20, p2 := m146_pZero, p3 := m146_pZero } V_asym :=
    (h4Gen.1 _ V_asym).mpr rfl
  have hK_aiso : m146_WilkinsonKCL W_4to1 { p1 := m146_pZero, p2 := Vs20, p3 := m146_pZero } V_aiso :=
    (h4Gen.1 _ V_aiso).mpr rfl
  have hAsymSplit := h4Thm.2.2.2.2.1 Vs20 V_asym hK_asym
  have hAsymIso := h4Thm.2.2.2.2.2.1 Vs20 V_aiso hK_aiso
  have hAsymRatio4 : m146_resPower V_asym.p2 W_4to1.R2 = 4 * m146_resPower V_asym.p3 W_4to1.R3 := by
    have h := hAsymSplit.2.2.2.2.1
    rw [hSq2] at h
    exact h

  exact ⟨hWsymR1, hWsymR2, hWsymZ2, hWsymRiso,
         hW4R1, hW4R2, hW4R3, hW4Z2, hW4Z3, hW4Riso,
         ⟨hTx.1, hTx.2.2.2.1, hTxP23⟩,
         ⟨hFaultRes.2.2.2.1, hFaultRes.1, by rw [hWsymR1]; exact hFaultRes.2.2.2.2.2.2.2⟩,
         hImbIso,
         ⟨hAsymSplit.1, hAsymSplit.2.2.2.1, hAsymRatio4, hAsymIso.2⟩⟩

end M146WilkinsonSelectiveDissipationCombinerModule
