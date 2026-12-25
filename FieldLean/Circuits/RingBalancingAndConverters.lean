import FieldLean.Circuits.ChargeFluxBraidNetworks

set_option autoImplicit false

namespace AxiomaticCircuits

universe u

/-!
================================================================================
MODULE M145: EMERGENT FOUR-CELL OPEN-CHAIN DIPOLAR LOCALIZATION BOTTLENECK VS
WRAP-AROUND RING EXACT ONE-CYCLE DEADBEAT CHARGE-SHARING COLLAPSE, TOTAL HEAT
INVARIANCE & QUADRATIC CAPACITANCE-MISMATCH SUPPRESSION
================================================================================
Constructed strictly bottom-up from raw elementary circuit building blocks over
an arbitrary `OrderedField F` (`Init`-only, zero external imports, zero `simp`,
zero `funext`, zero `propext`, zero `Quot.sound`, zero `Classical.choice`, zero
`sorryAx`, zero custom `axiom`, zero `OfNat` instances, zero postulated
conservation laws or thermodynamic No-Go axioms).
================================================================================
-/

section M145FourCellRingDeadbeatEqualizationModule

structure m145_Cap4State (F : Type u) where
  v1 : F
  v2 : F
  v3 : F
  v4 : F

structure m145_CheckerboardBank (F : Type u) where
  Ca : F
  Cb : F

def m145_powF {F : Type u} [OrderedField F] (x : F) : Nat → F
  | 0 => 1
  | Nat.succ k => x * m145_powF x k

def m145_natF {F : Type u} [OrderedField F] : Nat → F
  | 0 => 0
  | Nat.succ k => m145_natF k + 1

def m145_isEvenNat : Nat → Bool
  | 0 => true
  | Nat.succ k =>
      match m145_isEvenNat k with
      | true => false
      | false => true

-- Walsh-Hadamard 4-Cell Multipole Modes (Monopole Mean, Quadrupole, Alternating Parity, Dipole)
def m145_equilMean {F : Type u} [OrderedField F] (s : m145_Cap4State F) : F :=
  ((s.v1 + s.v2) + (s.v3 + s.v4)) / 4

def m145_equilState {F : Type u} [OrderedField F] (s : m145_Cap4State F) : m145_Cap4State F :=
  let m := m145_equilMean s
  { v1 := m, v2 := m, v3 := m, v4 := m }

def m145_quadrupoleMode {F : Type u} [OrderedField F] (s : m145_Cap4State F) : F :=
  (s.v1 - s.v2) - (s.v3 - s.v4)

def m145_altParityMode {F : Type u} [OrderedField F] (s : m145_Cap4State F) : F :=
  (s.v1 - s.v2) + (s.v3 - s.v4)

def m145_dipoleMode {F : Type u} [OrderedField F] (s : m145_Cap4State F) : F :=
  (s.v1 + s.v2) - (s.v3 + s.v4)

-- Uniform-Capacitance 4-Cell Charge, Electrostatic Energy, and Free Electrostatic Energy
def m145_uniformTotalQ {F : Type u} [OrderedField F] (C : F) (s : m145_Cap4State F) : F :=
  C * ((s.v1 + s.v2) + (s.v3 + s.v4))

def m145_uniformEnergy {F : Type u} [OrderedField F] (C : F) (s : m145_Cap4State F) : F :=
  (C * ((sq s.v1 + sq s.v2) + (sq s.v3 + sq s.v4))) / 2

def m145_uniformEquilEnergy {F : Type u} [OrderedField F] (C : F) (s : m145_Cap4State F) : F :=
  m145_uniformEnergy C (m145_equilState s)

def m145_uniformFreeEnergy {F : Type u} [OrderedField F] (C : F) (s : m145_Cap4State F) : F :=
  m145_uniformEnergy C s - m145_uniformEquilEnergy C s

-- 2-Phase Pairwise Switch Maps: Open Chain ({S12,S34} -> {S23}) vs Wrap-Around Ring ({S12,S34} -> {S23,S41})
def m145_phase1 {F : Type u} [OrderedField F] (s : m145_Cap4State F) : m145_Cap4State F :=
  let u := (s.v1 + s.v2) / 2
  let w := (s.v3 + s.v4) / 2
  { v1 := u, v2 := u, v3 := w, v4 := w }

def m145_openPhase2 {F : Type u} [OrderedField F] (s : m145_Cap4State F) : m145_Cap4State F :=
  let m23 := (s.v2 + s.v3) / 2
  { v1 := s.v1, v2 := m23, v3 := m23, v4 := s.v4 }

def m145_ringPhase2 {F : Type u} [OrderedField F] (s : m145_Cap4State F) : m145_Cap4State F :=
  let m23 := (s.v2 + s.v3) / 2
  let m41 := (s.v4 + s.v1) / 2
  { v1 := m41, v2 := m23, v3 := m23, v4 := m41 }

def m145_openCycleStep {F : Type u} [OrderedField F] (s : m145_Cap4State F) : m145_Cap4State F :=
  m145_openPhase2 (m145_phase1 s)

def m145_ringCycle {F : Type u} [OrderedField F] (s : m145_Cap4State F) : m145_Cap4State F :=
  m145_ringPhase2 (m145_phase1 s)

def m145_openChainCycle {F : Type u} [OrderedField F] : Nat → m145_Cap4State F → m145_Cap4State F
  | 0, s => s
  | Nat.succ k, s => m145_openCycleStep (m145_openChainCycle k s)

def m145_openChainPhase {F : Type u} [OrderedField F] : Nat → m145_Cap4State F → m145_Cap4State F
  | 0, s => m145_phase1 s
  | Nat.succ p, s =>
      match m145_isEvenNat p with
      | true => m145_openPhase2 (m145_openChainPhase p s)
      | false => m145_phase1 (m145_openChainPhase p s)

def m145_phaseDelta {F : Type u} [OrderedField F] (s : m145_Cap4State F) : Nat → F
  | 0 => m145_dipoleMode s / 4
  | Nat.succ p =>
      match m145_isEvenNat p with
      | true => m145_phaseDelta s p
      | false => m145_phaseDelta s p / 2

-- Pairwise Two-Node Lagrange Joule Heats & Cumulative Dissipation
def m145_pairHeatUniform {F : Type u} [OrderedField F] (C va vb : F) : F :=
  (C * sq (va - vb)) / 4

def m145_phase1Heat {F : Type u} [OrderedField F] (C : F) (s : m145_Cap4State F) : F :=
  m145_pairHeatUniform C s.v1 s.v2 + m145_pairHeatUniform C s.v3 s.v4

def m145_openPhase2Heat {F : Type u} [OrderedField F] (C : F) (s : m145_Cap4State F) : F :=
  m145_pairHeatUniform C s.v2 s.v3

def m145_ringPhase2Heat {F : Type u} [OrderedField F] (C : F) (s : m145_Cap4State F) : F :=
  m145_pairHeatUniform C s.v2 s.v3 + m145_pairHeatUniform C s.v4 s.v1

def m145_ringCycle1Heat {F : Type u} [OrderedField F] (C : F) (s : m145_Cap4State F) : F :=
  m145_phase1Heat C s + m145_ringPhase2Heat C (m145_phase1 s)

def m145_openCycleStepHeat {F : Type u} [OrderedField F] (C : F) (s : m145_Cap4State F) : F :=
  m145_phase1Heat C s + m145_openPhase2Heat C (m145_phase1 s)

def m145_openChainCumHeatCycle {F : Type u} [OrderedField F] (C : F) : Nat → m145_Cap4State F → F
  | 0, _ => 0
  | Nat.succ k, s =>
      m145_openChainCumHeatCycle C k s + m145_openCycleStepHeat C (m145_openChainCycle k s)

def m145_openChainCumHeatPhase {F : Type u} [OrderedField F] (C : F) : Nat → m145_Cap4State F → F
  | 0, s => m145_phase1Heat C s
  | Nat.succ p, s =>
      m145_openChainCumHeatPhase C p s +
        match m145_isEvenNat p with
        | true => m145_openPhase2Heat C (m145_openChainPhase p s)
        | false => m145_phase1Heat C (m145_openChainPhase p s)

-- Alternating Checkerboard (Ca, Cb, Ca, Cb) 4-Cell Wrap-Around Ring Definitions
def m145_chkTotalC {F : Type u} [OrderedField F] (B : m145_CheckerboardBank F) : F :=
  (B.Ca + B.Cb) + (B.Ca + B.Cb)

def m145_chkTotalQ {F : Type u} [OrderedField F] (B : m145_CheckerboardBank F) (s : m145_Cap4State F) : F :=
  (B.Ca * s.v1 + B.Cb * s.v2) + (B.Ca * s.v3 + B.Cb * s.v4)

def m145_chkEquilV {F : Type u} [OrderedField F] (B : m145_CheckerboardBank F) (s : m145_Cap4State F) : F :=
  m145_chkTotalQ B s / m145_chkTotalC B

def m145_chkEnergy {F : Type u} [OrderedField F] (B : m145_CheckerboardBank F) (s : m145_Cap4State F) : F :=
  ((B.Ca * sq s.v1 + B.Cb * sq s.v2) + (B.Ca * sq s.v3 + B.Cb * sq s.v4)) / 2

def m145_chkEquilEnergy {F : Type u} [OrderedField F] (B : m145_CheckerboardBank F) (s : m145_Cap4State F) : F :=
  sq (m145_chkTotalQ B s) / (2 * m145_chkTotalC B)

def m145_chkFreeEnergy {F : Type u} [OrderedField F] (B : m145_CheckerboardBank F) (s : m145_Cap4State F) : F :=
  m145_chkEnergy B s - m145_chkEquilEnergy B s

def m145_chkPhase1 {F : Type u} [OrderedField F] (B : m145_CheckerboardBank F) (s : m145_Cap4State F) : m145_Cap4State F :=
  let u := (B.Ca * s.v1 + B.Cb * s.v2) / (B.Ca + B.Cb)
  let w := (B.Ca * s.v3 + B.Cb * s.v4) / (B.Ca + B.Cb)
  { v1 := u, v2 := u, v3 := w, v4 := w }

def m145_chkRingPhase2 {F : Type u} [OrderedField F] (B : m145_CheckerboardBank F) (s : m145_Cap4State F) : m145_Cap4State F :=
  let m23 := (B.Cb * s.v2 + B.Ca * s.v3) / (B.Cb + B.Ca)
  let m41 := (B.Cb * s.v4 + B.Ca * s.v1) / (B.Cb + B.Ca)
  { v1 := m41, v2 := m23, v3 := m23, v4 := m41 }

def m145_chkRingCycle {F : Type u} [OrderedField F] (B : m145_CheckerboardBank F) (s : m145_Cap4State F) : m145_Cap4State F :=
  m145_chkRingPhase2 B (m145_chkPhase1 B s)

def m145_chkRingCycleIter {F : Type u} [OrderedField F] (B : m145_CheckerboardBank F) : Nat → m145_Cap4State F → m145_Cap4State F
  | 0, s => s
  | Nat.succ k, s => m145_chkRingCycle B (m145_chkRingCycleIter B k s)

def m145_chkMismatchRho {F : Type u} [OrderedField F] (B : m145_CheckerboardBank F) : F :=
  sq ((B.Ca - B.Cb) / (B.Ca + B.Cb))

def m145_chkPhase1Heat {F : Type u} [OrderedField F] (B : m145_CheckerboardBank F) (s : m145_Cap4State F) : F :=
  (B.Ca * B.Cb * sq (s.v1 - s.v2)) / (2 * (B.Ca + B.Cb)) +
  (B.Ca * B.Cb * sq (s.v3 - s.v4)) / (2 * (B.Ca + B.Cb))

def m145_chkRingPhase2Heat {F : Type u} [OrderedField F] (B : m145_CheckerboardBank F) (s : m145_Cap4State F) : F :=
  (B.Cb * B.Ca * sq (s.v2 - s.v3)) / (2 * (B.Cb + B.Ca)) +
  (B.Cb * B.Ca * sq (s.v4 - s.v1)) / (2 * (B.Cb + B.Ca))

-- ============================================================================
-- PRIVATE CONSTRUCTIVE ALGEBRAIC HELPERS (ZERO AXIOMS, ZERO SIMP, ZERO OFNAT)
-- ============================================================================
private theorem m145_natF_add {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m145_natF (a + b) : F) = m145_natF a + m145_natF b
  | 0 => by
      have h0 : (m145_natF 0 : F) = 0 := rfl
      rw [h0, add_zero]
      exact rfl
  | Nat.succ b => by
      have hs : (m145_natF (a + Nat.succ b) : F) = m145_natF (a + b) + 1 := rfl
      have hsb : (m145_natF (Nat.succ b) : F) = m145_natF b + 1 := rfl
      rw [hs, hsb, m145_natF_add a b, add_assoc]

private theorem m145_natF_mul {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m145_natF (a * b) : F) = m145_natF a * m145_natF b
  | 0 => by
      have h0 : (m145_natF 0 : F) = 0 := rfl
      rw [h0, mul_zero]
      exact rfl
  | Nat.succ b => by
      have hm : (m145_natF (a * Nat.succ b) : F) = m145_natF (a * b + a) := rfl
      have hsb : (m145_natF (Nat.succ b) : F) = m145_natF b + 1 := rfl
      rw [hm, m145_natF_add (a * b) a, m145_natF_mul a b, hsb, mul_add, mul_one]

private theorem m145_natF_succ_pos {F : Type u} [OrderedField F] :
    ∀ (k : Nat), (0 : F) < m145_natF (Nat.succ k)
  | 0 => by
      have h1 : (m145_natF 1 : F) = 0 + 1 := rfl
      rw [h1, zero_add]
      exact OrderedField.zero_lt_one
  | Nat.succ k =>
      add_pos (m145_natF_succ_pos k) OrderedField.zero_lt_one

private theorem m145_natF_nonneg {F : Type u} [OrderedField F] :
    ∀ (k : Nat), (0 : F) ≤ m145_natF k
  | 0 => le_refl 0
  | Nat.succ k => le_of_lt (m145_natF_succ_pos k)

private theorem m145_powF_pos {F : Type u} [OrderedField F]
    {x : F} (hx : (0 : F) < x) : ∀ (k : Nat), (0 : F) < m145_powF x k
  | 0 => OrderedField.zero_lt_one
  | Nat.succ k => OrderedField.mul_pos hx (m145_powF_pos hx k)

private theorem m145_zero_div {F : Type u} [OrderedField F] (b : F) :
    (0 : F) / b = 0 := by
  rw [div_eq_mul_inv, zero_mul]

private theorem m145_add_div {F : Type u} [OrderedField F] (a b c : F) :
    (a + b) / c = a / c + b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, add_mul]

private theorem m145_sub_div {F : Type u} [OrderedField F] (a b c : F) :
    (a - b) / c = a / c - b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, sub_mul]

private theorem m145_mul_div_assoc {F : Type u} [OrderedField F] (a b c : F) :
    a * (b / c) = (a * b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

private theorem m145_div_eq_of_eq_mul {F : Type u} [OrderedField F]
    {a b c : F} (hb : b ≠ 0) (h : a = b * c) : a / b = c :=
  ((eq_div_iff_mul_eq hb).mpr h.symm).symm

private theorem m145_mul_div_cancel_left_num {F : Type u} [OrderedField F]
    {a : F} (b : F) (ha : a ≠ 0) : (a * b) / a = b := by
  rw [mul_comm a b, mul_div_cancel_right b ha]

private theorem m145_div_mul_div {F : Type u} [OrderedField F]
    {b d : F} (a c : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  apply (eq_div_iff_mul_eq (mul_ne_zero hb hd)).mpr
  calc
    (b * d) * ((a / b) * (c / d))
      = (b * (a / b)) * (d * (c / d)) := by rw [mul_mul_mul_comm]
    _ = a * c := by rw [mul_div_cancel_left a hb, mul_div_cancel_left c hd]

private theorem m145_div_div {F : Type u} [OrderedField F]
    {b c : F} (a : F) (hb : b ≠ 0) (hc : c ≠ 0) :
    (a / b) / c = a / (b * c) := by
  apply (eq_div_iff_mul_eq (mul_ne_zero hb hc)).mpr
  calc
    (b * c) * ((a / b) / c)
      = b * (c * ((a / b) / c)) := by rw [mul_assoc]
    _ = b * (a / b) := by rw [mul_div_cancel_left _ hc]
    _ = a := mul_div_cancel_left a hb

private theorem m145_sq_div {F : Type u} [OrderedField F]
    {b : F} (a : F) (hb : b ≠ 0) :
    sq (a / b) = sq a / sq b := by
  dsimp only [sq]
  exact m145_div_mul_div a a hb hb

private theorem m145_sq_zero {F : Type u} [OrderedField F] :
    sq (0 : F) = 0 := by
  dsimp only [sq]
  exact mul_zero 0

private theorem m145_sq_neg_sub {F : Type u} [OrderedField F] (a b : F) :
    sq (b - a) = sq (a - b) := by
  dsimp only [sq]
  rw [← neg_sub a b, neg_mul_neg]

private theorem m145_sq_eq_zero_iff {F : Type u} [OrderedField F] {x : F} :
    sq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    cases OrderedField.lt_trichotomy x 0 with
    | inl hlt =>
        have hne : x ≠ 0 := fun hx => OrderedField.lt_irrefl 0 (hx ▸ hlt)
        have hpos := sq_pos_of_ne_zero hne
        rw [h] at hpos
        exact False.elim (OrderedField.lt_irrefl 0 hpos)
    | inr hrest =>
        cases hrest with
        | inl heq => exact heq
        | inr hgt =>
            have hpos := sq_pos_of_ne_zero (ne_of_gt hgt)
            rw [h] at hpos
            exact False.elim (OrderedField.lt_irrefl 0 hpos)
  · intro h
    rw [h, m145_sq_zero]

private theorem m145_two_mul {F : Type u} [OrderedField F] (x : F) :
    (2 : F) * x = x + x := by
  show (1 + 1) * x = x + x
  rw [add_mul, one_mul]

private theorem m145_two_mul_two {F : Type u} [OrderedField F] :
    (2 : F) * 2 = 4 := by
  rw [m145_two_mul 2]
  exact rfl

private theorem m145_four_mul {F : Type u} [OrderedField F] (x : F) :
    (4 : F) * x = (x + x) + (x + x) := by
  rw [← m145_two_mul_two, mul_assoc, m145_two_mul, m145_two_mul]

private theorem m145_eight_pos {F : Type u} [OrderedField F] :
    (0 : F) < 2 * 4 :=
  OrderedField.mul_pos two_pos four_pos

private theorem m145_eight_ne_zero {F : Type u} [OrderedField F] :
    (2 : F) * 4 ≠ 0 :=
  ne_of_gt m145_eight_pos

private theorem m145_sixteen_pos {F : Type u} [OrderedField F] :
    (0 : F) < 4 * 4 :=
  OrderedField.mul_pos four_pos four_pos

private theorem m145_sixteen_ne_zero {F : Type u} [OrderedField F] :
    (4 : F) * 4 ≠ 0 :=
  ne_of_gt m145_sixteen_pos

private theorem m145_sub_sq_expand {F : Type u} [OrderedField F] (x y : F) :
    (x - y) * (x - y) = (x * x + y * y) - (x * y + x * y) := by
  rw [sub_mul, mul_sub, mul_sub, mul_comm y x]
  rw [sub_eq_add_neg (x * x - x * y) _, sub_eq_add_neg (x * x) (x * y), sub_eq_add_neg (x * y) (y * y)]
  rw [neg_add, neg_neg]
  rw [add_assoc (x * x) (-(x * y)) (-(x * y) + y * y)]
  rw [← add_assoc (-(x * y)) (-(x * y)) (y * y)]
  rw [add_comm (-(x * y) + -(x * y)) (y * y)]
  rw [← add_assoc (x * x) (y * y) (-(x * y) + -(x * y))]
  rw [← neg_add, ← sub_eq_add_neg]

private theorem m145_parallelogram_squares {F : Type u} [OrderedField F] (x y : F) :
    sq (x + y) + sq (x - y) = 2 * (sq x + sq y) := by
  dsimp only [sq]
  have hPlus : (x + y) * (x + y) = (x * x + y * y) + (x * y + x * y) := by
    rw [add_mul, mul_add, mul_add, mul_comm y x]
    rw [add_comm (x * y) (y * y), add_add_add_comm]
  rw [hPlus, m145_sub_sq_expand x y]
  calc
    ((x * x + y * y) + (x * y + x * y)) + ((x * x + y * y) - (x * y + x * y))
      = (x * x + y * y) + ((x * y + x * y) + ((x * x + y * y) - (x * y + x * y))) := by rw [add_assoc]
    _ = (x * x + y * y) + (((x * x + y * y) - (x * y + x * y)) + (x * y + x * y)) := by
          rw [add_comm (x * y + x * y) _]
    _ = (x * x + y * y) + (x * x + y * y) := by rw [sub_add_cancel]
    _ = 2 * (x * x + y * y) := (m145_two_mul _).symm

private theorem m145_lagrange_two_squares {F : Type u} [OrderedField F]
    (A B x y : F) :
    (A + B) * (A * sq x + B * sq y) = sq (A * x + B * y) + A * B * sq (x - y) := by
  dsimp only [sq]
  have hL : (A + B) * (A * (x * x) + B * (y * y)) =
      (A * (A * (x * x)) + B * (B * (y * y))) + (A * (B * (y * y)) + B * (A * (x * x))) := by
    rw [add_mul, mul_add, mul_add]
    rw [add_comm (B * (A * (x * x))) (B * (B * (y * y)))]
    rw [add_add_add_comm]
  have h1 : (A * x + B * y) * (A * x + B * y) =
      (A * (A * (x * x)) + B * (B * (y * y))) + ((A * B) * (x * y) + (A * B) * (x * y)) := by
    rw [add_mul, mul_add, mul_add]
    have hAA : (A * x) * (A * x) = A * (A * (x * x)) := by
      rw [mul_mul_mul_comm, mul_assoc]
    have hBB : (B * y) * (B * y) = B * (B * (y * y)) := by
      rw [mul_mul_mul_comm, mul_assoc]
    have hAB : (A * x) * (B * y) = (A * B) * (x * y) := by
      rw [mul_mul_mul_comm]
    have hBA : (B * y) * (A * x) = (A * B) * (x * y) := by
      rw [mul_mul_mul_comm, mul_comm B A, mul_comm y x]
    rw [hAA, hBB, hAB, hBA]
    rw [add_comm ((A * B) * (x * y)) (B * (B * (y * y)))]
    rw [add_add_add_comm]
  have h2 : A * B * ((x - y) * (x - y)) =
      (A * (B * (y * y)) + B * (A * (x * x))) - ((A * B) * (x * y) + (A * B) * (x * y)) := by
    rw [m145_sub_sq_expand x y, add_comm (x * x) (y * y), mul_sub, mul_add, mul_add]
    have hByy : (A * B) * (y * y) = A * (B * (y * y)) := by rw [mul_assoc]
    have hBxx : (A * B) * (x * x) = B * (A * (x * x)) := by
      rw [mul_comm A B, mul_assoc]
    rw [hByy, hBxx]
  rw [hL, h1, h2]
  apply Eq.symm
  calc
    ((A * (A * (x * x)) + B * (B * (y * y))) + ((A * B) * (x * y) + (A * B) * (x * y))) +
      ((A * (B * (y * y)) + B * (A * (x * x))) - ((A * B) * (x * y) + (A * B) * (x * y)))
      = (A * (A * (x * x)) + B * (B * (y * y))) +
        (((A * B) * (x * y) + (A * B) * (x * y)) +
          ((A * (B * (y * y)) + B * (A * (x * x))) - ((A * B) * (x * y) + (A * B) * (x * y)))) := by
            rw [add_assoc]
    _ = (A * (A * (x * x)) + B * (B * (y * y))) +
        (((A * (B * (y * y)) + B * (A * (x * x))) - ((A * B) * (x * y) + (A * B) * (x * y))) +
          ((A * B) * (x * y) + (A * B) * (x * y))) := by
            rw [add_comm ((A * B) * (x * y) + (A * B) * (x * y)) _]
    _ = (A * (A * (x * x)) + B * (B * (y * y))) + (A * (B * (y * y)) + B * (A * (x * x))) := by
          rw [sub_add_cancel]

private theorem m145_two_node_half_energy_drop {F : Type u} [OrderedField F]
    {A B : F} (x y : F) (hAB : A + B ≠ 0) :
    (A * sq x + B * sq y) / 2 -
      (A * sq ((A * x + B * y) / (A + B)) + B * sq ((A * x + B * y) / (A + B))) / 2 =
      (A * B * sq (x - y)) / (2 * (A + B)) := by
  have h2AB : 2 * (A + B) ≠ 0 := mul_ne_zero two_ne_zero hAB
  have hMerge : A * sq ((A * x + B * y) / (A + B)) + B * sq ((A * x + B * y) / (A + B)) =
      sq (A * x + B * y) / (A + B) := by
    rw [← add_mul, m145_sq_div (A * x + B * y) hAB]
    apply (eq_div_iff_mul_eq hAB).mpr
    dsimp only [sq]
    have hSqNe : (A + B) * (A + B) ≠ 0 := mul_ne_zero hAB hAB
    apply eq_of_mul_right_cancel hAB
    calc
      ((A + B) * ((A + B) * (((A * x + B * y) * (A * x + B * y)) / ((A + B) * (A + B))))) * (A + B)
        = (A + B) * (((A + B) * (A + B)) * (((A * x + B * y) * (A * x + B * y)) / ((A + B) * (A + B)))) := by
            rw [mul_assoc (A + B) (A + B) _, mul_comm ((A + B) * _) (A + B), ← mul_assoc (A + B) (A + B) _]
      _ = (A + B) * ((A * x + B * y) * (A * x + B * y)) := by
            rw [mul_div_cancel_left _ hSqNe]
      _ = ((A * x + B * y) * (A * x + B * y)) * (A + B) := by rw [mul_comm]
  rw [hMerge, ← m145_sub_div]
  apply (eq_div_iff_mul_eq h2AB).mpr
  calc
    (2 * (A + B)) * (((A * sq x + B * sq y) - sq (A * x + B * y) / (A + B)) / 2)
      = (A + B) * (2 * (((A * sq x + B * sq y) - sq (A * x + B * y) / (A + B)) / 2)) := by
          rw [mul_comm 2 (A + B), mul_assoc]
    _ = (A + B) * ((A * sq x + B * sq y) - sq (A * x + B * y) / (A + B)) := by
          rw [mul_div_cancel_left _ two_ne_zero]
    _ = (A + B) * (A * sq x + B * sq y) - sq (A * x + B * y) := by
          rw [mul_sub, mul_div_cancel_left _ hAB]
    _ = A * B * sq (x - y) := by
          rw [m145_lagrange_two_squares A B x y, add_comm (sq (A * x + B * y)) _, add_sub_cancel]

private theorem m145_uniform_pair_drop {F : Type u} [OrderedField F]
    (x y : F) :
    (sq x + sq y) - (sq ((x + y) / 2) + sq ((x + y) / 2)) = sq (x - y) / 2 := by
  have hSumSq : sq ((x + y) / 2) + sq ((x + y) / 2) = sq (x + y) / 2 := by
    rw [← m145_two_mul, m145_sq_div (x + y) two_ne_zero, m145_mul_div_assoc]
    dsimp only [sq]
    apply (eq_div_iff_mul_eq two_ne_zero).mpr
    have h4ne : (2 : F) * 2 ≠ 0 := mul_ne_zero two_ne_zero two_ne_zero
    calc
      2 * ((2 * ((x + y) * (x + y))) / (2 * 2))
        = (2 * 2) * (((x + y) * (x + y)) / (2 * 2)) := by
            rw [← m145_mul_div_assoc 2 ((x + y) * (x + y)) (2 * 2), ← mul_assoc]
      _ = (x + y) * (x + y) := mul_div_cancel_left _ h4ne
  rw [hSumSq]
  apply (eq_div_iff_mul_eq two_ne_zero).mpr
  rw [mul_sub, mul_div_cancel_left _ two_ne_zero, ← m145_parallelogram_squares x y]
  rw [add_comm (sq (x + y)) (sq (x - y)), add_sub_cancel]

private theorem m145_uniformEquilEnergy_formula {F : Type u} [OrderedField F]
    (C : F) (s : m145_Cap4State F) :
    m145_uniformEquilEnergy C s = (C * sq ((s.v1 + s.v2) + (s.v3 + s.v4))) / (2 * 4) := by
  dsimp only [m145_uniformEquilEnergy, m145_uniformEnergy, m145_equilState, m145_equilMean]
  rw [← m145_four_mul (sq (((s.v1 + s.v2) + (s.v3 + s.v4)) / 4))]
  rw [m145_sq_div _ four_ne_zero]
  have hFourCancel : 4 * (sq ((s.v1 + s.v2) + (s.v3 + s.v4)) / sq 4) =
      sq ((s.v1 + s.v2) + (s.v3 + s.v4)) / 4 := by
    dsimp only [sq]
    apply (eq_div_iff_mul_eq four_ne_zero).mpr
    calc
      4 * (4 * ((((s.v1 + s.v2) + (s.v3 + s.v4)) * ((s.v1 + s.v2) + (s.v3 + s.v4))) / (4 * 4)))
        = (4 * 4) * ((((s.v1 + s.v2) + (s.v3 + s.v4)) * ((s.v1 + s.v2) + (s.v3 + s.v4))) / (4 * 4)) := by
            rw [← mul_assoc]
      _ = ((s.v1 + s.v2) + (s.v3 + s.v4)) * ((s.v1 + s.v2) + (s.v3 + s.v4)) :=
            mul_div_cancel_left _ m145_sixteen_ne_zero
  rw [hFourCancel, m145_mul_div_assoc, m145_div_div _ four_ne_zero two_ne_zero, mul_comm 4 2]

-- ============================================================================
-- PUBLIC THEOREM 1: EMERGENT TWO-NODE CHARGE SHARING & PAIRWISE LAGRANGE HEAT
-- ============================================================================
theorem m145_emergent_two_node_charge_sharing {F : Type u} [OrderedField F]
    {Ca Cb va vb qa qb qa' qb' va' vb' dq Gab : F}
    (hqa : qa = Ca * va)
    (hqb : qb = Cb * vb)
    (hqa' : qa' = Ca * va')
    (hqb' : qb' = Cb * vb')
    (hKCLa : qa' = qa - dq)
    (hKCLb : qb' = qb + dq)
    (hWireEq : Gab * (va' - vb') = 0)
    (hGab : Gab ≠ 0)
    (hCab : Ca + Cb ≠ 0) :
    va' = (Ca * va + Cb * vb) / (Ca + Cb) ∧
    vb' = (Ca * va + Cb * vb) / (Ca + Cb) ∧
    dq = (Ca * Cb * (va - vb)) / (Ca + Cb) ∧
    (Ca * sq va + Cb * sq vb) / 2 - (Ca * sq va' + Cb * sq vb') / 2 =
      (Ca * Cb * sq (va - vb)) / (2 * (Ca + Cb)) := by
  have hDiffZero : va' - vb' = 0 := by
    apply eq_of_mul_right_cancel hGab
    rw [mul_comm, hWireEq, zero_mul]
  have hEqV : va' = vb' := sub_eq_zero_iff.mp hDiffZero
  have hSumQ : qa' + qb' = Ca * va + Cb * vb := by
    calc
      qa' + qb' = (qa - dq) + (qb + dq) := by rw [hKCLa, hKCLb]
      _ = ((qa - dq) + dq) + qb := by
            rw [add_comm qb dq, ← add_assoc (qa - dq) dq qb]
      _ = qa + qb := by rw [sub_add_cancel]
      _ = Ca * va + Cb * vb := by rw [hqa, hqb]
  have hSumLHS : qa' + qb' = (Ca + Cb) * va' := by
    rw [hqa', hqb', ← hEqV, ← add_mul]
  have hva' : va' = (Ca * va + Cb * vb) / (Ca + Cb) := by
    apply (eq_div_iff_mul_eq hCab).mpr
    rw [← hSumLHS, hSumQ]
  have hvb' : vb' = (Ca * va + Cb * vb) / (Ca + Cb) := by
    rw [← hEqV, hva']
  have hdq : dq = (Ca * Cb * (va - vb)) / (Ca + Cb) := by
    have hdq1 : dq = qa - qa' := by
      calc
        dq = qa - (qa - dq) := by
          rw [sub_eq_add_neg qa (qa - dq), sub_eq_add_neg qa dq, neg_add, neg_neg]
          rw [← add_assoc qa (-qa) dq, add_neg_cancel, zero_add]
        _ = qa - qa' := by rw [← hKCLa]
    rw [hdq1, hqa, hqa', hva']
    apply (eq_div_iff_mul_eq hCab).mpr
    rw [mul_sub, m145_mul_div_assoc Ca (Ca * va + Cb * vb) (Ca + Cb)]
    rw [mul_div_cancel_left _ hCab]
    calc
      (Ca + Cb) * (Ca * va) - Ca * (Ca * va + Cb * vb)
        = (Ca * (Ca * va) + Cb * (Ca * va)) - (Ca * (Ca * va) + Ca * (Cb * vb)) := by
            rw [add_mul, mul_add]
      _ = Cb * (Ca * va) - Ca * (Cb * vb) := by
            rw [sub_eq_add_neg (_ + _) (_ + _), neg_add, add_add_add_comm, add_neg_cancel, zero_add, ← sub_eq_add_neg]
      _ = Ca * Cb * (va - vb) := by
            rw [mul_sub]
            have ht1 : Cb * (Ca * va) = (Ca * Cb) * va := by
              rw [← mul_assoc, mul_comm Cb Ca]
            have ht2 : Ca * (Cb * vb) = (Ca * Cb) * vb := by
              rw [← mul_assoc]
            rw [ht1, ht2]
  have hHeat : (Ca * sq va + Cb * sq vb) / 2 - (Ca * sq va' + Cb * sq vb') / 2 =
      (Ca * Cb * sq (va - vb)) / (2 * (Ca + Cb)) := by
    rw [hva', hvb']
    exact m145_two_node_half_energy_drop va vb hCab
  exact ⟨hva', hvb', hdq, hHeat⟩

-- ============================================================================
-- PUBLIC THEOREM 2: WALSH-HADAMARD 4-MODE MULTIPOLE PARSEVAL DECOMPOSITION
-- ============================================================================
theorem m145_walsh_hadamard_multipole_free_energy_parseval {F : Type u} [OrderedField F]
    (C : F) (s : m145_Cap4State F) :
    4 * ((sq s.v1 + sq s.v2) + (sq s.v3 + sq s.v4)) =
      sq ((s.v1 + s.v2) + (s.v3 + s.v4)) +
        ((sq (m145_quadrupoleMode s) + sq (m145_altParityMode s)) + sq (m145_dipoleMode s)) ∧
    m145_uniformFreeEnergy C s =
      (C * ((sq (m145_quadrupoleMode s) + sq (m145_altParityMode s)) + sq (m145_dipoleMode s))) / (2 * 4) ∧
    ((0 : F) ≤ C → (0 : F) ≤ m145_uniformFreeEnergy C s) := by
  have hFour : 4 * ((sq s.v1 + sq s.v2) + (sq s.v3 + sq s.v4)) =
      sq ((s.v1 + s.v2) + (s.v3 + s.v4)) +
        ((sq (m145_quadrupoleMode s) + sq (m145_altParityMode s)) + sq (m145_dipoleMode s)) := by
    dsimp only [m145_quadrupoleMode, m145_altParityMode, m145_dipoleMode]
    calc
      4 * ((sq s.v1 + sq s.v2) + (sq s.v3 + sq s.v4))
        = 2 * (2 * (sq s.v1 + sq s.v2) + 2 * (sq s.v3 + sq s.v4)) := by
            rw [← m145_two_mul_two, mul_assoc, mul_add 2 (sq s.v1 + sq s.v2) (sq s.v3 + sq s.v4)]
      _ = 2 * ((sq (s.v1 + s.v2) + sq (s.v1 - s.v2)) + (sq (s.v3 + s.v4) + sq (s.v3 - s.v4))) := by
            rw [← m145_parallelogram_squares s.v1 s.v2, ← m145_parallelogram_squares s.v3 s.v4]
      _ = 2 * (sq (s.v1 + s.v2) + sq (s.v3 + s.v4)) + 2 * (sq (s.v1 - s.v2) + sq (s.v3 - s.v4)) := by
            rw [add_add_add_comm, mul_add]
      _ = (sq ((s.v1 + s.v2) + (s.v3 + s.v4)) + sq ((s.v1 + s.v2) - (s.v3 + s.v4))) +
          (sq ((s.v1 - s.v2) + (s.v3 - s.v4)) + sq ((s.v1 - s.v2) - (s.v3 - s.v4))) := by
            rw [← m145_parallelogram_squares (s.v1 + s.v2) (s.v3 + s.v4)]
            rw [← m145_parallelogram_squares (s.v1 - s.v2) (s.v3 - s.v4)]
      _ = sq ((s.v1 + s.v2) + (s.v3 + s.v4)) +
          ((sq ((s.v1 - s.v2) - (s.v3 - s.v4)) + sq ((s.v1 - s.v2) + (s.v3 - s.v4))) +
            sq ((s.v1 + s.v2) - (s.v3 + s.v4))) := by
            rw [add_comm (sq ((s.v1 - s.v2) + (s.v3 - s.v4))) (sq ((s.v1 - s.v2) - (s.v3 - s.v4)))]
            rw [add_assoc (sq ((s.v1 + s.v2) + (s.v3 + s.v4))) _ _]
            rw [add_comm (sq ((s.v1 + s.v2) - (s.v3 + s.v4))) _]
  have hFree : m145_uniformFreeEnergy C s =
      (C * ((sq (m145_quadrupoleMode s) + sq (m145_altParityMode s)) + sq (m145_dipoleMode s))) / (2 * 4) := by
    dsimp only [m145_uniformFreeEnergy, m145_uniformEnergy]
    rw [m145_uniformEquilEnergy_formula]
    apply (eq_div_iff_mul_eq m145_eight_ne_zero).mpr
    rw [mul_sub, mul_div_cancel_left _ m145_eight_ne_zero]
    have hL : (2 * 4) * ((C * ((sq s.v1 + sq s.v2) + (sq s.v3 + sq s.v4))) / 2) =
        C * (4 * ((sq s.v1 + sq s.v2) + (sq s.v3 + sq s.v4))) := by
      calc
        (2 * 4) * ((C * ((sq s.v1 + sq s.v2) + (sq s.v3 + sq s.v4))) / 2)
          = 4 * (2 * ((C * ((sq s.v1 + sq s.v2) + (sq s.v3 + sq s.v4))) / 2)) := by
              rw [mul_comm 2 4, mul_assoc]
        _ = 4 * (C * ((sq s.v1 + sq s.v2) + (sq s.v3 + sq s.v4))) := by
              rw [mul_div_cancel_left _ two_ne_zero]
        _ = C * (4 * ((sq s.v1 + sq s.v2) + (sq s.v3 + sq s.v4))) := by
              rw [← mul_assoc, mul_comm 4 C, mul_assoc]
    rw [hL, hFour, mul_add, add_comm (C * sq ((s.v1 + s.v2) + (s.v3 + s.v4))) _, add_sub_cancel]
  have hNonneg : (0 : F) ≤ C → (0 : F) ≤ m145_uniformFreeEnergy C s := by
    intro hC
    rw [hFree, div_eq_mul_inv]
    apply mul_nonneg
    · apply mul_nonneg hC
      exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
    · exact le_of_lt (inv_pos m145_eight_pos)
  exact ⟨hFour, hFree, hNonneg⟩

-- ============================================================================
-- PUBLIC THEOREM 3: WRAP-AROUND RING EXACT ONE-CYCLE DEADBEAT COLLAPSE
-- ============================================================================
theorem m145_wrap_around_ring_exact_one_cycle_deadbeat_collapse {F : Type u} [OrderedField F]
    (C : F) (s : m145_Cap4State F) :
    let s'' := m145_ringCycle s
    let v_inf := m145_equilMean s
    s''.v1 = v_inf ∧
    s''.v2 = v_inf ∧
    s''.v3 = v_inf ∧
    s''.v4 = v_inf ∧
    m145_quadrupoleMode s'' = 0 ∧
    m145_altParityMode s'' = 0 ∧
    m145_dipoleMode s'' = 0 ∧
    m145_uniformFreeEnergy C s'' = 0 := by
  have hHalfMean : ∀ (a b : F), (a / 2 + b / 2) / 2 = (a + b) / 4 := by
    intro a b
    rw [← m145_add_div a b 2, m145_div_div (a + b) two_ne_zero two_ne_zero, m145_two_mul_two]
  have hv23 : (((s.v1 + s.v2) / 2 + (s.v3 + s.v4) / 2) / 2) = m145_equilMean s := by
    dsimp only [m145_equilMean]
    exact hHalfMean (s.v1 + s.v2) (s.v3 + s.v4)
  have hv41 : (((s.v3 + s.v4) / 2 + (s.v1 + s.v2) / 2) / 2) = m145_equilMean s := by
    rw [add_comm ((s.v3 + s.v4) / 2) ((s.v1 + s.v2) / 2)]
    exact hv23
  have h1 : (m145_ringCycle s).v1 = m145_equilMean s := hv41
  have h2 : (m145_ringCycle s).v2 = m145_equilMean s := hv23
  have h3 : (m145_ringCycle s).v3 = m145_equilMean s := hv23
  have h4 : (m145_ringCycle s).v4 = m145_equilMean s := hv41
  have hQ : m145_quadrupoleMode (m145_ringCycle s) = 0 := by
    dsimp only [m145_quadrupoleMode]
    rw [h1, h2, h3, h4, sub_self]
  have hA : m145_altParityMode (m145_ringCycle s) = 0 := by
    dsimp only [m145_altParityMode]
    rw [h1, h2, h3, h4, sub_self, add_zero]
  have hD : m145_dipoleMode (m145_ringCycle s) = 0 := by
    dsimp only [m145_dipoleMode]
    rw [h1, h2, h3, h4, sub_self]
  have hF : m145_uniformFreeEnergy C (m145_ringCycle s) = 0 := by
    rw [(m145_walsh_hadamard_multipole_free_energy_parseval C (m145_ringCycle s)).2.1]
    rw [hQ, hA, hD, m145_sq_zero, add_zero, add_zero, mul_zero, m145_zero_div]
  exact ⟨h1, h2, h3, h4, hQ, hA, hD, hF⟩

-- ============================================================================
-- PUBLIC THEOREM 4: RING ONE-CYCLE PAIRWISE HEAT EQUALS 100% FREE ENERGY
-- ============================================================================
theorem m145_ring_one_cycle_heat_equals_total_free_energy {F : Type u} [OrderedField F]
    (C : F) (s : m145_Cap4State F) :
    m145_uniformTotalQ C (m145_phase1 s) = m145_uniformTotalQ C s ∧
    m145_uniformTotalQ C (m145_ringCycle s) = m145_uniformTotalQ C s ∧
    m145_phase1Heat C s =
      (C * (sq (m145_quadrupoleMode s) + sq (m145_altParityMode s))) / (2 * 4) ∧
    m145_ringPhase2Heat C (m145_phase1 s) =
      (C * sq (m145_dipoleMode s)) / (2 * 4) ∧
    m145_ringCycle1Heat C s = m145_uniformEnergy C s - m145_uniformEquilEnergy C s ∧
    ((0 : F) ≤ C → (0 : F) ≤ m145_ringCycle1Heat C s) := by
  have hDoubleHalf : ∀ (x : F), x / 2 + x / 2 = x := by
    intro x
    rw [← m145_two_mul (x / 2), mul_div_cancel_left x two_ne_zero]
  have hQp1 : m145_uniformTotalQ C (m145_phase1 s) = m145_uniformTotalQ C s := by
    dsimp only [m145_uniformTotalQ, m145_phase1]
    rw [hDoubleHalf (s.v1 + s.v2), hDoubleHalf (s.v3 + s.v4)]
  have hQring : m145_uniformTotalQ C (m145_ringCycle s) = m145_uniformTotalQ C s := by
    have hCol := m145_wrap_around_ring_exact_one_cycle_deadbeat_collapse C s
    dsimp only [m145_uniformTotalQ]
    rw [hCol.1, hCol.2.1, hCol.2.2.1, hCol.2.2.2.1, ← m145_four_mul (m145_equilMean s)]
    dsimp only [m145_equilMean]
    rw [mul_div_cancel_left _ four_ne_zero]
  have hH1 : m145_phase1Heat C s =
      (C * (sq (m145_quadrupoleMode s) + sq (m145_altParityMode s))) / (2 * 4) := by
    dsimp only [m145_phase1Heat, m145_pairHeatUniform, m145_quadrupoleMode, m145_altParityMode]
    rw [← m145_add_div, ← mul_add]
    apply Eq.symm
    apply m145_div_eq_of_eq_mul m145_eight_ne_zero
    have hPara := m145_parallelogram_squares (s.v1 - s.v2) (s.v3 - s.v4)
    rw [add_comm (sq ((s.v1 - s.v2) + (s.v3 - s.v4))) (sq ((s.v1 - s.v2) - (s.v3 - s.v4)))] at hPara
    rw [hPara]
    calc
      C * (2 * (sq (s.v1 - s.v2) + sq (s.v3 - s.v4)))
        = 2 * (C * (sq (s.v1 - s.v2) + sq (s.v3 - s.v4))) := by
            rw [← mul_assoc, mul_comm C 2, mul_assoc]
      _ = 2 * (4 * ((C * (sq (s.v1 - s.v2) + sq (s.v3 - s.v4))) / 4)) := by
            rw [mul_div_cancel_left _ four_ne_zero]
      _ = (2 * 4) * ((C * (sq (s.v1 - s.v2) + sq (s.v3 - s.v4))) / 4) := by
            rw [← mul_assoc]
  have hH2 : m145_ringPhase2Heat C (m145_phase1 s) =
      (C * sq (m145_dipoleMode s)) / (2 * 4) := by
    dsimp only [m145_ringPhase2Heat, m145_phase1, m145_pairHeatUniform, m145_dipoleMode]
    rw [m145_sq_neg_sub ((s.v1 + s.v2) / 2) ((s.v3 + s.v4) / 2)]
    rw [← m145_sub_div (s.v1 + s.v2) (s.v3 + s.v4) 2]
    rw [← m145_add_div, ← m145_two_mul]
    rw [m145_sq_div _ two_ne_zero]
    have hTwoSq : 2 * (C * (sq ((s.v1 + s.v2) - (s.v3 + s.v4)) / sq 2)) =
        (C * sq ((s.v1 + s.v2) - (s.v3 + s.v4))) / 2 := by
      dsimp only [sq]
      rw [m145_mul_div_assoc C _ (2 * 2)]
      apply (eq_div_iff_mul_eq two_ne_zero).mpr
      have h4ne : (2 : F) * 2 ≠ 0 := mul_ne_zero two_ne_zero two_ne_zero
      calc
        2 * (2 * ((C * (((s.v1 + s.v2) - (s.v3 + s.v4)) * ((s.v1 + s.v2) - (s.v3 + s.v4)))) / (2 * 2)))
          = (2 * 2) * ((C * (((s.v1 + s.v2) - (s.v3 + s.v4)) * ((s.v1 + s.v2) - (s.v3 + s.v4)))) / (2 * 2)) := by
              rw [← mul_assoc]
        _ = C * (((s.v1 + s.v2) - (s.v3 + s.v4)) * ((s.v1 + s.v2) - (s.v3 + s.v4))) :=
              mul_div_cancel_left _ h4ne
    rw [hTwoSq, m145_div_div _ two_ne_zero four_ne_zero]
  have hTot : m145_ringCycle1Heat C s = m145_uniformEnergy C s - m145_uniformEquilEnergy C s := by
    dsimp only [m145_ringCycle1Heat]
    rw [hH1, hH2, ← m145_add_div, ← mul_add]
    exact ((m145_walsh_hadamard_multipole_free_energy_parseval C s).2.1).symm
  have hNonneg : (0 : F) ≤ C → (0 : F) ≤ m145_ringCycle1Heat C s := by
    intro hC
    rw [hTot]
    exact (m145_walsh_hadamard_multipole_free_energy_parseval C s).2.2 hC
  exact ⟨hQp1, hQring, hH1, hH2, hTot, hNonneg⟩

-- ============================================================================
-- PRIVATE HELPERS FOR OPEN-CHAIN MULTI-PHASE & MULTI-CYCLE TRAJECTORY
-- ============================================================================
private theorem m145_open_phase1_step_drop {F : Type u} [OrderedField F]
    (C : F) (s : m145_Cap4State F) :
    m145_uniformEnergy C s - m145_uniformEnergy C (m145_phase1 s) = m145_phase1Heat C s := by
  dsimp only [m145_uniformEnergy, m145_phase1, m145_phase1Heat, m145_pairHeatUniform]
  rw [← m145_sub_div, ← mul_sub]
  rw [← sub_add_sub_comm (sq s.v1 + sq s.v2) _ (sq s.v3 + sq s.v4) _]
  rw [m145_uniform_pair_drop s.v1 s.v2, m145_uniform_pair_drop s.v3 s.v4]
  rw [← m145_add_div, m145_mul_div_assoc, m145_div_div _ two_ne_zero two_ne_zero, m145_two_mul_two]
  rw [← m145_add_div, ← mul_add]

private theorem m145_open_phase2_step_drop {F : Type u} [OrderedField F]
    (C : F) (s : m145_Cap4State F) :
    m145_uniformEnergy C s - m145_uniformEnergy C (m145_openPhase2 s) = m145_openPhase2Heat C s := by
  dsimp only [m145_uniformEnergy, m145_openPhase2, m145_openPhase2Heat, m145_pairHeatUniform]
  rw [← m145_sub_div, ← mul_sub]
  have hRearr : ∀ (a b c d m : F),
      ((a + b) + (c + d)) - ((a + m) + (m + d)) = (b + c) - (m + m) := by
    intro a b c d m
    have h1 : (a + b) + (c + d) = (a + d) + (b + c) := by
      rw [add_comm c d, add_add_add_comm]
    have h2 : (a + m) + (m + d) = (a + d) + (m + m) := by
      rw [add_comm m d, add_add_add_comm]
    rw [h1, h2, sub_eq_add_neg ((a + d) + (b + c)) ((a + d) + (m + m)), neg_add]
    rw [add_add_add_comm, add_neg_cancel, zero_add, ← sub_eq_add_neg]
  rw [hRearr, m145_uniform_pair_drop s.v2 s.v3]
  rw [m145_mul_div_assoc, m145_div_div _ two_ne_zero two_ne_zero, m145_two_mul_two]

private theorem m145_open_cycle_step_drop {F : Type u} [OrderedField F]
    (C : F) (s : m145_Cap4State F) :
    m145_uniformEnergy C s - m145_uniformEnergy C (m145_openCycleStep s) =
      m145_openCycleStepHeat C s := by
  dsimp only [m145_openCycleStep, m145_openCycleStepHeat]
  rw [← m145_open_phase1_step_drop C s, ← m145_open_phase2_step_drop C (m145_phase1 s)]
  exact (sub_add_sub_cancel _ _ _).symm

private theorem m145_phase1_mean_dipole_form {F : Type u} [OrderedField F]
    (s : m145_Cap4State F) :
    let m := m145_equilMean s
    let d := m145_dipoleMode s
    m145_phase1 s =
      { v1 := m + d / 4, v2 := m + d / 4, v3 := m - d / 4, v4 := m - d / 4 } := by
  dsimp only [m145_phase1, m145_equilMean, m145_dipoleMode]
  have hLeft : (s.v1 + s.v2) / 2 =
      ((s.v1 + s.v2) + (s.v3 + s.v4)) / 4 + ((s.v1 + s.v2) - (s.v3 + s.v4)) / 4 := by
    rw [← m145_add_div]
    have hSum : ((s.v1 + s.v2) + (s.v3 + s.v4)) + ((s.v1 + s.v2) - (s.v3 + s.v4)) =
        2 * (s.v1 + s.v2) := by
      rw [sub_eq_add_neg (s.v1 + s.v2) (s.v3 + s.v4), add_add_add_comm]
      rw [add_neg_cancel, add_zero, ← m145_two_mul]
    rw [hSum]
    apply Eq.symm
    apply m145_div_eq_of_eq_mul four_ne_zero
    calc
      2 * (s.v1 + s.v2) = 2 * (2 * ((s.v1 + s.v2) / 2)) := by
        rw [mul_div_cancel_left _ two_ne_zero]
      _ = 4 * ((s.v1 + s.v2) / 2) := by rw [← mul_assoc, m145_two_mul_two]
  have hRight : (s.v3 + s.v4) / 2 =
      ((s.v1 + s.v2) + (s.v3 + s.v4)) / 4 - ((s.v1 + s.v2) - (s.v3 + s.v4)) / 4 := by
    rw [← m145_sub_div]
    have hSub : ((s.v1 + s.v2) + (s.v3 + s.v4)) - ((s.v1 + s.v2) - (s.v3 + s.v4)) =
        2 * (s.v3 + s.v4) := by
      rw [sub_eq_add_neg ((s.v1 + s.v2) + (s.v3 + s.v4)) _, sub_eq_add_neg (s.v1 + s.v2) (s.v3 + s.v4)]
      rw [neg_add, neg_neg, add_add_add_comm, add_neg_cancel, zero_add, ← m145_two_mul]
    rw [hSub]
    apply Eq.symm
    apply m145_div_eq_of_eq_mul four_ne_zero
    calc
      2 * (s.v3 + s.v4) = 2 * (2 * ((s.v3 + s.v4) / 2)) := by
        rw [mul_div_cancel_left _ two_ne_zero]
      _ = 4 * ((s.v3 + s.v4) / 2) := by rw [← mul_assoc, m145_two_mul_two]
  rw [hLeft, hRight]

private theorem m145_open_symmetric_step {F : Type u} [OrderedField F]
    (m delta : F) :
    m145_phase1 { v1 := m + delta, v2 := m, v3 := m, v4 := m - delta } =
      { v1 := m + delta / 2, v2 := m + delta / 2, v3 := m - delta / 2, v4 := m - delta / 2 } ∧
    m145_openPhase2 { v1 := m + delta, v2 := m + delta, v3 := m - delta, v4 := m - delta } =
      { v1 := m + delta, v2 := m, v3 := m, v4 := m - delta } := by
  have h1L : ((m + delta) + m) / 2 = m + delta / 2 := by
    have hRearr : (m + delta) + m = 2 * m + delta := by
      rw [add_comm m delta, add_assoc, add_comm m m, ← m145_two_mul m, add_comm delta (2 * m)]
    rw [hRearr, m145_add_div, m145_mul_div_cancel_left_num m two_ne_zero]
  have h1R : (m + (m - delta)) / 2 = m - delta / 2 := by
    have hRearr : m + (m - delta) = 2 * m - delta := by
      rw [sub_eq_add_neg, ← add_assoc, ← m145_two_mul m, ← sub_eq_add_neg]
    rw [hRearr, m145_sub_div, m145_mul_div_cancel_left_num m two_ne_zero]
  have h2M : ((m + delta) + (m - delta)) / 2 = m := by
    have hRearr : (m + delta) + (m - delta) = 2 * m := by
      rw [sub_eq_add_neg, add_add_add_comm, add_neg_cancel, add_zero, ← m145_two_mul m]
    rw [hRearr, m145_mul_div_cancel_left_num m two_ne_zero]
  have hp1 : m145_phase1 { v1 := m + delta, v2 := m, v3 := m, v4 := m - delta } =
      { v1 := m + delta / 2, v2 := m + delta / 2, v3 := m - delta / 2, v4 := m - delta / 2 } := by
    dsimp only [m145_phase1]
    rw [h1L, h1R]
  have hp2 : m145_openPhase2 { v1 := m + delta, v2 := m + delta, v3 := m - delta, v4 := m - delta } =
      { v1 := m + delta, v2 := m, v3 := m, v4 := m - delta } := by
    dsimp only [m145_openPhase2]
    rw [h2M]
  exact ⟨hp1, hp2⟩

private theorem m145_open_cycle1_closed_form {F : Type u} [OrderedField F]
    (s : m145_Cap4State F) :
    let m := m145_equilMean s
    let d := m145_dipoleMode s
    m145_openCycleStep s =
      { v1 := m + d / 4, v2 := m, v3 := m, v4 := m - d / 4 } := by
  dsimp only [m145_openCycleStep]
  rw [m145_phase1_mean_dipole_form s]
  exact (m145_open_symmetric_step (m145_equilMean s) (m145_dipoleMode s / 4)).2

private theorem m145_equilMean_paired_invariance {F : Type u} [OrderedField F]
    (m delta : F) :
    m145_equilMean { v1 := m + delta, v2 := m + delta, v3 := m - delta, v4 := m - delta } = m ∧
    m145_equilMean { v1 := m + delta, v2 := m, v3 := m, v4 := m - delta } = m := by
  have h1 : m145_equilMean { v1 := m + delta, v2 := m + delta, v3 := m - delta, v4 := m - delta } = m := by
    dsimp only [m145_equilMean]
    have hSum : ((m + delta) + (m + delta)) + ((m - delta) + (m - delta)) = 4 * m := by
      have hPair : (m + delta) + (m - delta) = m + m := by
        rw [sub_eq_add_neg, add_add_add_comm, add_neg_cancel, add_zero]
      rw [add_add_add_comm, hPair, ← m145_four_mul]
    rw [hSum, m145_mul_div_cancel_left_num m four_ne_zero]
  have h2 : m145_equilMean { v1 := m + delta, v2 := m, v3 := m, v4 := m - delta } = m := by
    dsimp only [m145_equilMean]
    have hSum : ((m + delta) + m) + (m + (m - delta)) = 4 * m := by
      rw [add_comm m (m - delta), add_add_add_comm]
      have hPair : (m + delta) + (m - delta) = m + m := by
        rw [sub_eq_add_neg, add_add_add_comm, add_neg_cancel, add_zero]
      rw [hPair, ← m145_four_mul]
    rw [hSum, m145_mul_div_cancel_left_num m four_ne_zero]
  exact ⟨h1, h2⟩

private theorem m145_free_energy_paired_state {F : Type u} [OrderedField F]
    (C m delta : F) :
    m145_uniformFreeEnergy C { v1 := m + delta, v2 := m + delta, v3 := m - delta, v4 := m - delta } =
      2 * (C * sq delta) ∧
    m145_uniformFreeEnergy C { v1 := m + delta, v2 := m, v3 := m, v4 := m - delta } =
      C * sq delta := by
  have hSubSame : ∀ (x y : F), (x + y) - (x - y) = 2 * y := by
    intro x y
    rw [sub_eq_add_neg (x + y) (x - y), sub_eq_add_neg x y, neg_add, neg_neg]
    rw [add_add_add_comm, add_neg_cancel, zero_add, ← m145_two_mul y]
  have hP1 : m145_uniformFreeEnergy C
      { v1 := m + delta, v2 := m + delta, v3 := m - delta, v4 := m - delta } =
      2 * (C * sq delta) := by
    rw [(m145_walsh_hadamard_multipole_free_energy_parseval C _).2.1]
    dsimp only [m145_quadrupoleMode, m145_altParityMode, m145_dipoleMode]
    have hZeroQ : ((m + delta) - (m + delta)) - ((m - delta) - (m - delta)) = 0 := by
      rw [sub_self, sub_self, sub_self]
    have hZeroA : ((m + delta) - (m + delta)) + ((m - delta) - (m - delta)) = 0 := by
      rw [sub_self, sub_self, add_zero]
    rw [hZeroQ, hZeroA, m145_sq_zero, add_zero, zero_add]
    have hD : ((m + delta) + (m + delta)) - ((m - delta) + (m - delta)) = 4 * delta := by
      rw [← m145_two_mul (m + delta), ← m145_two_mul (m - delta), ← mul_sub]
      rw [hSubSame m delta, ← mul_assoc, m145_two_mul_two]
    rw [hD]
    apply m145_div_eq_of_eq_mul m145_eight_ne_zero
    dsimp only [sq]
    calc
      C * ((4 * delta) * (4 * delta))
        = C * ((4 * 4) * (delta * delta)) := by rw [mul_mul_mul_comm 4 delta 4 delta]
      _ = (2 * 4) * (2 * (C * (delta * delta))) := by
            have h16 : (4 : F) * 4 = (2 * 4) * 2 := by
              calc
                (4 : F) * 4 = 4 * (2 * 2) := by rw [← m145_two_mul_two]
                _ = (4 * 2) * 2 := (mul_assoc 4 2 2).symm
                _ = (2 * 4) * 2 := by rw [mul_comm 4 2]
            rw [← mul_assoc C (4 * 4) _, mul_comm C (4 * 4), h16]
            rw [mul_assoc (2 * 4) 2 C, mul_assoc (2 * 4) (2 * C) _, mul_assoc 2 C _]
  have hP2 : m145_uniformFreeEnergy C
      { v1 := m + delta, v2 := m, v3 := m, v4 := m - delta } =
      C * sq delta := by
    rw [(m145_walsh_hadamard_multipole_free_energy_parseval C _).2.1]
    dsimp only [m145_quadrupoleMode, m145_altParityMode, m145_dipoleMode]
    have hL : (m + delta) - m = delta := by
      rw [add_comm m delta, add_sub_cancel]
    have hR : m - (m - delta) = delta := by
      rw [sub_eq_add_neg m (m - delta), sub_eq_add_neg m delta, neg_add, neg_neg]
      rw [← add_assoc, add_neg_cancel, zero_add]
    have hD2 : ((m + delta) + m) - (m + (m - delta)) = 2 * delta := by
      have hA : (m + delta) + m = (m + m) + delta := by
        rw [add_comm m delta, add_assoc, add_comm delta (m + m)]
      have hB : m + (m - delta) = (m + m) - delta := by
        rw [sub_eq_add_neg, ← add_assoc, ← sub_eq_add_neg]
      rw [hA, hB]
      exact hSubSame (m + m) delta
    rw [hL, hR, sub_self, m145_sq_zero, zero_add, ← m145_two_mul delta, hD2]
    apply m145_div_eq_of_eq_mul m145_eight_ne_zero
    dsimp only [sq]
    have hTwoSq : (2 * delta) * (2 * delta) + (2 * delta) * (2 * delta) =
        (2 * 4) * (delta * delta) := by
      rw [← m145_two_mul ((2 * delta) * (2 * delta)), mul_mul_mul_comm 2 delta 2 delta]
      rw [m145_two_mul_two, ← mul_assoc]
    rw [hTwoSq, ← mul_assoc, mul_comm C (2 * 4), mul_assoc]
  exact ⟨hP1, hP2⟩

private theorem m145_open_phase_shape {F : Type u} [OrderedField F]
    (s : m145_Cap4State F) :
    ∀ (p : Nat),
      match m145_isEvenNat p with
      | true =>
          m145_openChainPhase p s =
            { v1 := m145_equilMean s + m145_phaseDelta s p,
              v2 := m145_equilMean s + m145_phaseDelta s p,
              v3 := m145_equilMean s - m145_phaseDelta s p,
              v4 := m145_equilMean s - m145_phaseDelta s p }
      | false =>
          m145_openChainPhase p s =
            { v1 := m145_equilMean s + m145_phaseDelta s p,
              v2 := m145_equilMean s,
              v3 := m145_equilMean s,
              v4 := m145_equilMean s - m145_phaseDelta s p }
  | 0 => m145_phase1_mean_dipole_form s
  | Nat.succ p => by
      have ih := m145_open_phase_shape s p
      dsimp only [m145_openChainPhase, m145_phaseDelta, m145_isEvenNat]
      cases hp : m145_isEvenNat p with
      | true =>
          rw [hp] at ih
          dsimp only at ih ⊢
          rw [ih]
          exact (m145_open_symmetric_step (m145_equilMean s) (m145_phaseDelta s p)).2
      | false =>
          rw [hp] at ih
          dsimp only at ih ⊢
          rw [ih]
          exact (m145_open_symmetric_step (m145_equilMean s) (m145_phaseDelta s p)).1

private theorem m145_phaseDelta_ne_zero {F : Type u} [OrderedField F]
    {s : m145_Cap4State F} (hD : m145_dipoleMode s ≠ 0) :
    ∀ (p : Nat), m145_phaseDelta s p ≠ 0
  | 0 => by
      dsimp only [m145_phaseDelta]
      intro h0
      apply hD
      calc
        m145_dipoleMode s = 4 * (m145_dipoleMode s / 4) :=
          (mul_div_cancel_left _ four_ne_zero).symm
        _ = 0 := by rw [h0, mul_zero]
  | Nat.succ p => by
      have ih := m145_phaseDelta_ne_zero hD p
      dsimp only [m145_phaseDelta]
      cases m145_isEvenNat p with
      | true => exact ih
      | false =>
          dsimp only
          intro h0
          apply ih
          calc
            m145_phaseDelta s p = 2 * (m145_phaseDelta s p / 2) :=
              (mul_div_cancel_left _ two_ne_zero).symm
            _ = 0 := by rw [h0, mul_zero]

-- ============================================================================
-- PUBLIC THEOREM 5: OPEN-CHAIN EXACT CLOSED-FORM MULTI-CYCLE TRAJECTORY
-- ============================================================================
theorem m145_open_chain_exact_closed_form_trajectory {F : Type u} [OrderedField F]
    (C : F) (s : m145_Cap4State F) :
    ∀ (k : Nat),
      m145_openChainCycle (Nat.succ k) s =
        { v1 := m145_equilMean s + m145_dipoleMode s / (4 * m145_powF 2 k),
          v2 := m145_equilMean s,
          v3 := m145_equilMean s,
          v4 := m145_equilMean s - m145_dipoleMode s / (4 * m145_powF 2 k) } ∧
      m145_uniformTotalQ C (m145_openChainCycle (Nat.succ k) s) = m145_uniformTotalQ C s
  | 0 => by
      dsimp only [m145_openChainCycle, m145_powF]
      rw [mul_one, m145_open_cycle1_closed_form s]
      have hQ : m145_uniformTotalQ C
          { v1 := m145_equilMean s + m145_dipoleMode s / 4,
            v2 := m145_equilMean s,
            v3 := m145_equilMean s,
            v4 := m145_equilMean s - m145_dipoleMode s / 4 } =
          m145_uniformTotalQ C s := by
        dsimp only [m145_uniformTotalQ]
        have hCancel : ((m145_equilMean s + m145_dipoleMode s / 4) + m145_equilMean s) +
            (m145_equilMean s + (m145_equilMean s - m145_dipoleMode s / 4)) =
            4 * m145_equilMean s := by
          rw [add_comm (m145_equilMean s) (m145_equilMean s - m145_dipoleMode s / 4)]
          rw [add_add_add_comm]
          have hSubAdd : (m145_equilMean s + m145_dipoleMode s / 4) +
              (m145_equilMean s - m145_dipoleMode s / 4) =
              m145_equilMean s + m145_equilMean s := by
            rw [sub_eq_add_neg, add_add_add_comm, add_neg_cancel, add_zero]
          rw [hSubAdd, ← m145_four_mul]
        rw [hCancel]
        dsimp only [m145_equilMean]
        rw [mul_div_cancel_left _ four_ne_zero]
      exact ⟨rfl, hQ⟩
  | Nat.succ k => by
      have ih := m145_open_chain_exact_closed_form_trajectory C s k
      have hState : m145_openChainCycle (Nat.succ (Nat.succ k)) s =
          m145_openCycleStep (m145_openChainCycle (Nat.succ k) s) := rfl
      rw [hState, ih.1]
      dsimp only [m145_openCycleStep]
      have hSym := m145_open_symmetric_step (m145_equilMean s)
        (m145_dipoleMode s / (4 * m145_powF 2 k))
      rw [hSym.1, (m145_open_symmetric_step (m145_equilMean s)
        ((m145_dipoleMode s / (4 * m145_powF 2 k)) / 2)).2]
      have hPowNe : m145_powF (2 : F) k ≠ 0 := ne_of_gt (m145_powF_pos two_pos k)
      have hDiv : (m145_dipoleMode s / (4 * m145_powF 2 k)) / 2 =
          m145_dipoleMode s / (4 * m145_powF 2 (Nat.succ k)) := by
        rw [m145_div_div _ (mul_ne_zero four_ne_zero hPowNe) two_ne_zero]
        dsimp only [m145_powF]
        rw [mul_assoc 4 (m145_powF 2 k) 2, mul_comm (m145_powF 2 k) 2]
      rw [hDiv]
      have hQ : m145_uniformTotalQ C
          { v1 := m145_equilMean s + m145_dipoleMode s / (4 * m145_powF 2 (Nat.succ k)),
            v2 := m145_equilMean s,
            v3 := m145_equilMean s,
            v4 := m145_equilMean s - m145_dipoleMode s / (4 * m145_powF 2 (Nat.succ k)) } =
          m145_uniformTotalQ C s := by
        dsimp only [m145_uniformTotalQ]
        have hCancel :
            ((m145_equilMean s + m145_dipoleMode s / (4 * m145_powF 2 (Nat.succ k))) + m145_equilMean s) +
            (m145_equilMean s + (m145_equilMean s - m145_dipoleMode s / (4 * m145_powF 2 (Nat.succ k)))) =
            4 * m145_equilMean s := by
          rw [add_comm (m145_equilMean s) (m145_equilMean s - _), add_add_add_comm]
          have hSubAdd :
              (m145_equilMean s + m145_dipoleMode s / (4 * m145_powF 2 (Nat.succ k))) +
              (m145_equilMean s - m145_dipoleMode s / (4 * m145_powF 2 (Nat.succ k))) =
              m145_equilMean s + m145_equilMean s := by
            rw [sub_eq_add_neg, add_add_add_comm, add_neg_cancel, add_zero]
          rw [hSubAdd, ← m145_four_mul]
        rw [hCancel]
        dsimp only [m145_equilMean]
        rw [mul_div_cancel_left _ four_ne_zero]
      exact ⟨rfl, hQ⟩

-- ============================================================================
-- PUBLIC THEOREM 6: OPEN-CHAIN QUADRUPOLE DEADBEAT VS DIPOLE 1/2 BOTTLENECK
-- ============================================================================
theorem m145_open_chain_quadrupole_deadbeat_vs_dipole_half_contraction_bottleneck
    {F : Type u} [OrderedField F]
    (C : F) (s : m145_Cap4State F) :
    (∀ p : Nat, m145_quadrupoleMode (m145_openChainPhase p s) = 0) ∧
    (∀ p : Nat,
      m145_uniformFreeEnergy C (m145_openChainPhase (Nat.succ p) s) =
        ((1 : F) / 2) * m145_uniformFreeEnergy C (m145_openChainPhase p s)) ∧
    (∀ k : Nat,
      m145_dipoleMode (m145_openChainCycle (Nat.succ k) s) =
        ((1 : F) / 2) * m145_dipoleMode (m145_openChainCycle k s)) ∧
    (∀ k : Nat,
      m145_uniformFreeEnergy C (m145_openChainCycle (Nat.succ (Nat.succ k)) s) =
        ((1 : F) / 4) * m145_uniformFreeEnergy C (m145_openChainCycle (Nat.succ k) s)) ∧
    ((0 : F) < C → s.v1 + s.v2 ≠ s.v3 + s.v4 →
      (∀ p : Nat, (0 : F) < m145_uniformFreeEnergy C (m145_openChainPhase p s)) ∧
      (∀ k : Nat, (0 : F) < m145_uniformFreeEnergy C (m145_openChainCycle (Nat.succ k) s))) := by
  have hQuad : ∀ p : Nat, m145_quadrupoleMode (m145_openChainPhase p s) = 0 := by
    intro p
    have hSh := m145_open_phase_shape s p
    cases hp : m145_isEvenNat p with
    | true =>
        rw [hp] at hSh
        dsimp only at hSh
        rw [hSh]
        dsimp only [m145_quadrupoleMode]
        rw [sub_self, sub_self, sub_self]
    | false =>
        rw [hp] at hSh
        dsimp only at hSh
        rw [hSh]
        dsimp only [m145_quadrupoleMode]
        have hL : (m145_equilMean s + m145_phaseDelta s p) - m145_equilMean s = m145_phaseDelta s p := by
          rw [add_comm (m145_equilMean s) _, add_sub_cancel]
        have hR : m145_equilMean s - (m145_equilMean s - m145_phaseDelta s p) = m145_phaseDelta s p := by
          rw [sub_eq_add_neg (m145_equilMean s) _, sub_eq_add_neg (m145_equilMean s) _]
          rw [neg_add, neg_neg, ← add_assoc, add_neg_cancel, zero_add]
        rw [hL, hR, sub_self]

  have hPhaseHalf : ∀ p : Nat,
      m145_uniformFreeEnergy C (m145_openChainPhase (Nat.succ p) s) =
        ((1 : F) / 2) * m145_uniformFreeEnergy C (m145_openChainPhase p s) := by
    intro p
    have hSh := m145_open_phase_shape s p
    have hShSucc := m145_open_phase_shape s (Nat.succ p)
    dsimp only [m145_isEvenNat, m145_phaseDelta] at hShSucc
    cases hp : m145_isEvenNat p with
    | true =>
        rw [hp] at hSh hShSucc
        dsimp only at hSh hShSucc
        rw [hSh, hShSucc]
        rw [(m145_free_energy_paired_state C (m145_equilMean s) (m145_phaseDelta s p)).1]
        rw [(m145_free_energy_paired_state C (m145_equilMean s) (m145_phaseDelta s p)).2]
        rw [← mul_assoc ((1 : F) / 2) 2 _, div_mul_cancel 1 two_ne_zero, one_mul]
    | false =>
        rw [hp] at hSh hShSucc
        dsimp only at hSh hShSucc
        rw [hSh, hShSucc]
        rw [(m145_free_energy_paired_state C (m145_equilMean s) (m145_phaseDelta s p / 2)).1]
        rw [(m145_free_energy_paired_state C (m145_equilMean s) (m145_phaseDelta s p)).2]
        rw [m145_sq_div _ two_ne_zero]
        dsimp only [sq]
        apply eq_of_mul_right_cancel two_ne_zero
        calc
          (2 * (C * (((m145_phaseDelta s p) * (m145_phaseDelta s p)) / (2 * 2)))) * 2
            = C * ((2 * 2) * (((m145_phaseDelta s p) * (m145_phaseDelta s p)) / (2 * 2))) := by
                rw [mul_comm _ 2, ← mul_assoc 2 2 _]
                rw [← mul_assoc (2 * 2) C _, mul_comm (2 * 2) C, mul_assoc]
          _ = C * ((m145_phaseDelta s p) * (m145_phaseDelta s p)) := by
                rw [mul_div_cancel_left _ (mul_ne_zero two_ne_zero two_ne_zero)]
          _ = (((1 : F) / 2) * (C * ((m145_phaseDelta s p) * (m145_phaseDelta s p)))) * 2 := by
                rw [mul_comm (((1 : F) / 2) * _) 2, ← mul_assoc 2 ((1 : F) / 2) _]
                rw [mul_div_cancel_left 1 two_ne_zero, one_mul]

  have hDipoleStep : ∀ (t : m145_Cap4State F),
      m145_dipoleMode (m145_openCycleStep t) = ((1 : F) / 2) * m145_dipoleMode t := by
    intro t
    rw [m145_open_cycle1_closed_form t]
    let d := m145_dipoleMode t
    let m := m145_equilMean t
    change ((m + d / 4) + m) - (m + (m - d / 4)) = ((1 : F) / 2) * d
    have hDiff : ((m + d / 4) + m) - (m + (m - d / 4)) = 2 * (d / 4) := by
      have hA : (m + d / 4) + m = (m + m) + d / 4 := by
        rw [add_comm m (d / 4), add_assoc, add_comm (d / 4) (m + m)]
      have hB : m + (m - d / 4) = (m + m) - d / 4 := by
        rw [sub_eq_add_neg, ← add_assoc, ← sub_eq_add_neg]
      rw [hA, hB, sub_eq_add_neg (_ + _) (_ - _), sub_eq_add_neg (m + m) (d / 4)]
      rw [neg_add, neg_neg, add_add_add_comm, add_neg_cancel, zero_add, ← m145_two_mul]
    rw [hDiff]
    apply eq_of_mul_right_cancel two_ne_zero
    calc
      (2 * (d / 4)) * 2
        = 4 * (d / 4) := by rw [mul_comm _ 2, ← mul_assoc, m145_two_mul_two]
      _ = d := mul_div_cancel_left _ four_ne_zero
      _ = (((1 : F) / 2) * d) * 2 := by
            rw [mul_comm _ 2, ← mul_assoc, mul_div_cancel_left 1 two_ne_zero, one_mul]

  have hDipoleCycle : ∀ k : Nat,
      m145_dipoleMode (m145_openChainCycle (Nat.succ k) s) =
        ((1 : F) / 2) * m145_dipoleMode (m145_openChainCycle k s) := by
    intro k
    exact hDipoleStep (m145_openChainCycle k s)

  have hCycleQuarter : ∀ k : Nat,
      m145_uniformFreeEnergy C (m145_openChainCycle (Nat.succ (Nat.succ k)) s) =
        ((1 : F) / 4) * m145_uniformFreeEnergy C (m145_openChainCycle (Nat.succ k) s) := by
    intro k
    rw [(m145_open_chain_exact_closed_form_trajectory C s (Nat.succ k)).1]
    rw [(m145_open_chain_exact_closed_form_trajectory C s k).1]
    rw [(m145_free_energy_paired_state C (m145_equilMean s) _).2]
    rw [(m145_free_energy_paired_state C (m145_equilMean s) _).2]
    have hPowNe : m145_powF (2 : F) k ≠ 0 := ne_of_gt (m145_powF_pos two_pos k)
    have hStepDelta : m145_dipoleMode s / (4 * m145_powF 2 (Nat.succ k)) =
        (m145_dipoleMode s / (4 * m145_powF 2 k)) / 2 := by
      rw [m145_div_div _ (mul_ne_zero four_ne_zero hPowNe) two_ne_zero]
      dsimp only [m145_powF]
      rw [mul_assoc 4 (m145_powF 2 k) 2, mul_comm (m145_powF 2 k) 2]
    rw [hStepDelta, m145_sq_div _ two_ne_zero]
    have hSq2 : sq (2 : F) = 4 := m145_two_mul_two
    rw [hSq2, m145_mul_div_assoc C _ 4]
    rw [mul_comm ((1 : F) / 4) _, m145_mul_div_assoc _ 1 4, mul_one]

  have hPosAll : (0 : F) < C → s.v1 + s.v2 ≠ s.v3 + s.v4 →
      (∀ p : Nat, (0 : F) < m145_uniformFreeEnergy C (m145_openChainPhase p s)) ∧
      (∀ k : Nat, (0 : F) < m145_uniformFreeEnergy C (m145_openChainCycle (Nat.succ k) s)) := by
    intro hC hNe
    have hDipNe : m145_dipoleMode s ≠ 0 := by
      dsimp only [m145_dipoleMode]
      intro h0
      exact hNe (sub_eq_zero_iff.mp h0)
    have hPhasePos : ∀ p : Nat, (0 : F) < m145_uniformFreeEnergy C (m145_openChainPhase p s) := by
      intro p
      have hSh := m145_open_phase_shape s p
      have hDne := m145_phaseDelta_ne_zero hDipNe p
      cases hp : m145_isEvenNat p with
      | true =>
          rw [hp] at hSh
          dsimp only at hSh
          rw [hSh, (m145_free_energy_paired_state C (m145_equilMean s) (m145_phaseDelta s p)).1]
          exact OrderedField.mul_pos two_pos (OrderedField.mul_pos hC (sq_pos_of_ne_zero hDne))
      | false =>
          rw [hp] at hSh
          dsimp only at hSh
          rw [hSh, (m145_free_energy_paired_state C (m145_equilMean s) (m145_phaseDelta s p)).2]
          exact OrderedField.mul_pos hC (sq_pos_of_ne_zero hDne)
    have hCyclePos : ∀ k : Nat, (0 : F) < m145_uniformFreeEnergy C (m145_openChainCycle (Nat.succ k) s) := by
      intro k
      rw [(m145_open_chain_exact_closed_form_trajectory C s k).1]
      rw [(m145_free_energy_paired_state C (m145_equilMean s) _).2]
      have hDenNe : 4 * m145_powF (2 : F) k ≠ 0 :=
        mul_ne_zero four_ne_zero (ne_of_gt (m145_powF_pos two_pos k))
      have hDeltaNe : m145_dipoleMode s / (4 * m145_powF 2 k) ≠ 0 := by
        intro h0
        apply hDipNe
        calc
          m145_dipoleMode s = (4 * m145_powF 2 k) * (m145_dipoleMode s / (4 * m145_powF 2 k)) :=
            (mul_div_cancel_left _ hDenNe).symm
          _ = 0 := by rw [h0, mul_zero]
      exact OrderedField.mul_pos hC (sq_pos_of_ne_zero hDeltaNe)
    exact ⟨hPhasePos, hCyclePos⟩

  exact ⟨hQuad, hPhaseHalf, hDipoleCycle, hCycleQuarter, hPosAll⟩

-- ============================================================================
-- PRIVATE HELPERS FOR CUMULATIVE HEAT TELESCOPING & BERNOULLI ASYMPTOTIC BOUND
-- ============================================================================
private theorem m145_equilEnergy_open_cycle_invariance {F : Type u} [OrderedField F]
    (C : F) (s : m145_Cap4State F) :
    ∀ (k : Nat), m145_uniformEquilEnergy C (m145_openChainCycle k s) = m145_uniformEquilEnergy C s
  | 0 => rfl
  | Nat.succ k => by
      have hTraj := (m145_open_chain_exact_closed_form_trajectory C s k).1
      dsimp only [m145_uniformEquilEnergy, m145_equilState]
      rw [hTraj, (m145_equilMean_paired_invariance (m145_equilMean s) _).2]

private theorem m145_equilEnergy_open_phase_invariance {F : Type u} [OrderedField F]
    (C : F) (s : m145_Cap4State F) (p : Nat) :
    m145_uniformEquilEnergy C (m145_openChainPhase p s) = m145_uniformEquilEnergy C s := by
  have hSh := m145_open_phase_shape s p
  dsimp only [m145_uniformEquilEnergy, m145_equilState]
  cases hp : m145_isEvenNat p with
  | true =>
      rw [hp] at hSh
      dsimp only at hSh
      rw [hSh, (m145_equilMean_paired_invariance (m145_equilMean s) _).1]
  | false =>
      rw [hp] at hSh
      dsimp only at hSh
      rw [hSh, (m145_equilMean_paired_invariance (m145_equilMean s) _).2]

private theorem m145_open_cum_heat_cycle_telescope {F : Type u} [OrderedField F]
    (C : F) (s : m145_Cap4State F) :
    ∀ (k : Nat),
      m145_openChainCumHeatCycle C k s =
        m145_uniformEnergy C s - m145_uniformEnergy C (m145_openChainCycle k s)
  | 0 => by
      dsimp only [m145_openChainCumHeatCycle, m145_openChainCycle]
      exact (sub_self _).symm
  | Nat.succ k => by
      dsimp only [m145_openChainCumHeatCycle, m145_openChainCycle]
      rw [m145_open_cum_heat_cycle_telescope C s k]
      rw [← m145_open_cycle_step_drop C (m145_openChainCycle k s)]
      exact sub_add_sub_cancel _ _ _

private theorem m145_open_cum_heat_phase_telescope {F : Type u} [OrderedField F]
    (C : F) (s : m145_Cap4State F) :
    ∀ (p : Nat),
      m145_openChainCumHeatPhase C p s =
        m145_uniformEnergy C s - m145_uniformEnergy C (m145_openChainPhase p s)
  | 0 => by
      dsimp only [m145_openChainCumHeatPhase, m145_openChainPhase]
      exact (m145_open_phase1_step_drop C s).symm
  | Nat.succ p => by
      dsimp only [m145_openChainCumHeatPhase, m145_openChainPhase]
      rw [m145_open_cum_heat_phase_telescope C s p]
      cases m145_isEvenNat p with
      | true =>
          dsimp only
          rw [← m145_open_phase2_step_drop C (m145_openChainPhase p s)]
          exact sub_add_sub_cancel _ _ _
      | false =>
          dsimp only
          rw [← m145_open_phase1_step_drop C (m145_openChainPhase p s)]
          exact sub_add_sub_cancel _ _ _

private theorem m145_pow_quarter_bernoulli_bound {F : Type u} [OrderedField F] :
    ∀ (k : Nat), m145_powF ((1 : F) / 4) k ≤ (1 : F) / m145_natF (Nat.succ k) := by
  have hPowInv : ∀ (k : Nat), m145_powF ((1 : F) / 4) k = (1 : F) / m145_powF (4 : F) k := by
    intro k
    induction k with
    | zero =>
        dsimp only [m145_powF]
        apply (eq_div_iff_mul_eq (ne_of_gt OrderedField.zero_lt_one)).mpr
        exact mul_one (1 : F)
    | succ k ih =>
        dsimp only [m145_powF]
        rw [ih]
        have hPowNe : m145_powF (4 : F) k ≠ 0 := ne_of_gt (m145_powF_pos four_pos k)
        rw [m145_div_mul_div (1 : F) (1 : F) four_ne_zero hPowNe, one_mul]
  have hDom : ∀ (k : Nat), (m145_natF (Nat.succ k) : F) ≤ m145_powF (4 : F) k := by
    intro k
    induction k with
    | zero =>
        have h1 : (m145_natF (Nat.succ 0) : F) = 1 := zero_add 1
        dsimp only [m145_powF]
        rw [h1]
        exact le_refl (1 : F)
    | succ k ih =>
        have hSucc : (m145_natF (Nat.succ (Nat.succ k)) : F) = (m145_natF (Nat.succ k) : F) + 1 := rfl
        have hOneLe : (1 : F) ≤ (m145_natF (Nat.succ k) : F) := by
          have hSplit : (m145_natF (Nat.succ k) : F) = (m145_natF k : F) + 1 := rfl
          apply hyst_sub_nonneg_iff.mp
          rw [hSplit, add_sub_cancel]
          exact m145_natF_nonneg k
        have hTwoLe : (m145_natF (Nat.succ (Nat.succ k)) : F) ≤ (2 : F) * (m145_natF (Nat.succ k) : F) := by
          rw [hSucc, m145_two_mul]
          exact hyst_add_le_add (le_refl _) hOneLe
        have hTwoLeFour : (2 : F) * (m145_natF (Nat.succ k) : F) ≤ (4 : F) * (m145_natF (Nat.succ k) : F) := by
          apply hyst_sub_nonneg_iff.mp
          have h4sub2 : (4 : F) - 2 = 2 := by
            show ((2 : F) + 2) - 2 = 2
            exact add_sub_cancel 2 2
          rw [← sub_mul, h4sub2]
          exact mul_nonneg (le_of_lt two_pos) (le_of_lt (m145_natF_succ_pos k))
        have hFourMono : (4 : F) * (m145_natF (Nat.succ k) : F) ≤ (4 : F) * m145_powF (4 : F) k := by
          apply hyst_sub_nonneg_iff.mp
          rw [← mul_sub]
          exact mul_nonneg (le_of_lt four_pos) (hyst_sub_nonneg_iff.mpr ih)
        dsimp only [m145_powF]
        exact hyst_le_trans (hyst_le_trans hTwoLe hTwoLeFour) hFourMono
  intro k
  rw [hPowInv k]
  have hNpos : (0 : F) < m145_natF (Nat.succ k) := m145_natF_succ_pos k
  have hPpos : (0 : F) < m145_powF (4 : F) k := m145_powF_pos four_pos k
  apply hyst_sub_nonneg_iff.mp
  have hDiff : (1 : F) / m145_natF (Nat.succ k) - (1 : F) / m145_powF (4 : F) k =
      (m145_powF (4 : F) k - m145_natF (Nat.succ k)) / (m145_natF (Nat.succ k) * m145_powF (4 : F) k) := by
    apply (eq_div_iff_mul_eq (mul_ne_zero (ne_of_gt hNpos) (ne_of_gt hPpos))).mpr
    rw [mul_sub]
    have hL : (m145_natF (Nat.succ k) * m145_powF (4 : F) k) * ((1 : F) / m145_natF (Nat.succ k)) =
        m145_powF (4 : F) k := by
      rw [mul_comm (m145_natF (Nat.succ k)) (m145_powF (4 : F) k), mul_assoc]
      rw [mul_div_cancel_left 1 (ne_of_gt hNpos), mul_one]
    have hR : (m145_natF (Nat.succ k) * m145_powF (4 : F) k) * ((1 : F) / m145_powF (4 : F) k) =
        m145_natF (Nat.succ k) := by
      rw [mul_assoc, mul_div_cancel_left 1 (ne_of_gt hPpos), mul_one]
    rw [hL, hR]
  rw [hDiff, div_eq_mul_inv]
  exact mul_nonneg
    (hyst_sub_nonneg_iff.mpr (hDom k))
    (le_of_lt (inv_pos (OrderedField.mul_pos hNpos hPpos)))

-- ============================================================================
-- PUBLIC THEOREM 7: OPEN-CHAIN CUMULATIVE HEAT GAP & ASYMPTOTIC HEAT INVARIANCE
-- ============================================================================
theorem m145_open_chain_cumulative_heat_horizon_gap_and_asymptotic_invariance
    {F : Type u} [OrderedField F]
    (C : F) (s : m145_Cap4State F) :
    (∀ k : Nat,
      m145_openChainCumHeatPhase C (Nat.succ k) s =
        (m145_uniformEnergy C s - m145_uniformEquilEnergy C s) -
          m145_powF ((1 : F) / 2) k * m145_uniformFreeEnergy C (m145_openChainCycle 1 s)) ∧
    (∀ k : Nat,
      m145_openChainCumHeatCycle C (Nat.succ k) s =
        (m145_uniformEnergy C s - m145_uniformEquilEnergy C s) -
          m145_powF ((1 : F) / 4) k * m145_uniformFreeEnergy C (m145_openChainCycle 1 s)) ∧
    ((0 : F) < C → s.v1 + s.v2 ≠ s.v3 + s.v4 →
      ∀ k : Nat,
        m145_uniformFreeEnergy C (m145_ringCycle s) <
          m145_uniformFreeEnergy C (m145_openChainCycle (Nat.succ k) s) ∧
        m145_openChainCumHeatCycle C (Nat.succ k) s < m145_ringCycle1Heat C s) ∧
    ((0 : F) ≤ C →
      ∀ k : Nat,
        (0 : F) ≤ m145_ringCycle1Heat C s - m145_openChainCumHeatCycle C (Nat.succ k) s ∧
        m145_ringCycle1Heat C s - m145_openChainCumHeatCycle C (Nat.succ k) s ≤
          m145_uniformFreeEnergy C (m145_openChainCycle 1 s) / m145_natF (Nat.succ k)) := by
  have hSubSplit : ∀ (E0 Einf Ek : F),
      E0 - Ek = (E0 - Einf) - (Ek - Einf) := by
    intro E0 Einf Ek
    rw [sub_eq_add_neg (E0 - Einf) (Ek - Einf), sub_eq_add_neg E0 Einf, sub_eq_add_neg Ek Einf]
    rw [neg_add, neg_neg, add_add_add_comm, neg_add_cancel, add_zero, ← sub_eq_add_neg]

  have hPhasePow : ∀ (k : Nat),
      m145_uniformFreeEnergy C (m145_openChainPhase (Nat.succ k) s) =
        m145_powF ((1 : F) / 2) k * m145_uniformFreeEnergy C (m145_openChainCycle 1 s) := by
    intro k
    induction k with
    | zero =>
        dsimp only [m145_powF]
        rw [one_mul]
        exact rfl
    | succ k ih =>
        rw [(m145_open_chain_quadrupole_deadbeat_vs_dipole_half_contraction_bottleneck C s).2.1 (Nat.succ k)]
        rw [ih, ← mul_assoc]
        exact rfl

  have hCyclePow : ∀ (k : Nat),
      m145_uniformFreeEnergy C (m145_openChainCycle (Nat.succ k) s) =
        m145_powF ((1 : F) / 4) k * m145_uniformFreeEnergy C (m145_openChainCycle 1 s) := by
    intro k
    induction k with
    | zero =>
        dsimp only [m145_powF]
        rw [one_mul]
    | succ k ih =>
        rw [(m145_open_chain_quadrupole_deadbeat_vs_dipole_half_contraction_bottleneck C s).2.2.2.1 k]
        rw [ih, ← mul_assoc]
        exact rfl

  have hCumPhase : ∀ (k : Nat),
      m145_openChainCumHeatPhase C (Nat.succ k) s =
        (m145_uniformEnergy C s - m145_uniformEquilEnergy C s) -
          m145_powF ((1 : F) / 2) k * m145_uniformFreeEnergy C (m145_openChainCycle 1 s) := by
    intro k
    rw [m145_open_cum_heat_phase_telescope C s (Nat.succ k)]
    rw [hSubSplit (m145_uniformEnergy C s) (m145_uniformEquilEnergy C s)
      (m145_uniformEnergy C (m145_openChainPhase (Nat.succ k) s))]
    rw [← m145_equilEnergy_open_phase_invariance C s (Nat.succ k)]
    have hDef : m145_uniformEnergy C (m145_openChainPhase (Nat.succ k) s) -
        m145_uniformEquilEnergy C (m145_openChainPhase (Nat.succ k) s) =
        m145_uniformFreeEnergy C (m145_openChainPhase (Nat.succ k) s) := rfl
    rw [hDef, m145_equilEnergy_open_phase_invariance C s (Nat.succ k), hPhasePow k]

  have hCumCycle : ∀ (k : Nat),
      m145_openChainCumHeatCycle C (Nat.succ k) s =
        (m145_uniformEnergy C s - m145_uniformEquilEnergy C s) -
          m145_powF ((1 : F) / 4) k * m145_uniformFreeEnergy C (m145_openChainCycle 1 s) := by
    intro k
    rw [m145_open_cum_heat_cycle_telescope C s (Nat.succ k)]
    rw [hSubSplit (m145_uniformEnergy C s) (m145_uniformEquilEnergy C s)
      (m145_uniformEnergy C (m145_openChainCycle (Nat.succ k) s))]
    rw [← m145_equilEnergy_open_cycle_invariance C s (Nat.succ k)]
    have hDef : m145_uniformEnergy C (m145_openChainCycle (Nat.succ k) s) -
        m145_uniformEquilEnergy C (m145_openChainCycle (Nat.succ k) s) =
        m145_uniformFreeEnergy C (m145_openChainCycle (Nat.succ k) s) := rfl
    rw [hDef, m145_equilEnergy_open_cycle_invariance C s (Nat.succ k), hCyclePow k]

  have hGapExact : ∀ (k : Nat),
      m145_ringCycle1Heat C s - m145_openChainCumHeatCycle C (Nat.succ k) s =
        m145_powF ((1 : F) / 4) k * m145_uniformFreeEnergy C (m145_openChainCycle 1 s) := by
    intro k
    rw [(m145_ring_one_cycle_heat_equals_total_free_energy C s).2.2.2.2.1, hCumCycle k]
    have hCancel : ∀ (A B : F), A - (A - B) = B := by
      intro A B
      rw [sub_eq_add_neg A (A - B), sub_eq_add_neg A B, neg_add, neg_neg]
      rw [← add_assoc, add_neg_cancel, zero_add]
    exact hCancel _ _

  have hStrict : (0 : F) < C → s.v1 + s.v2 ≠ s.v3 + s.v4 →
      ∀ k : Nat,
        m145_uniformFreeEnergy C (m145_ringCycle s) <
          m145_uniformFreeEnergy C (m145_openChainCycle (Nat.succ k) s) ∧
        m145_openChainCumHeatCycle C (Nat.succ k) s < m145_ringCycle1Heat C s := by
    intro hC hNe k
    have hRingZero := (m145_wrap_around_ring_exact_one_cycle_deadbeat_collapse C s).2.2.2.2.2.2.2
    have hBot := (m145_open_chain_quadrupole_deadbeat_vs_dipole_half_contraction_bottleneck C s).2.2.2.2 hC hNe
    have hFpos := hBot.2 k
    have hFLt : m145_uniformFreeEnergy C (m145_ringCycle s) <
        m145_uniformFreeEnergy C (m145_openChainCycle (Nat.succ k) s) := by
      rw [hRingZero]
      exact hFpos
    have hHLt : m145_openChainCumHeatCycle C (Nat.succ k) s < m145_ringCycle1Heat C s := by
      apply lt_of_sub_pos
      rw [hGapExact k, ← hCyclePow k]
      exact hFpos
    exact ⟨hFLt, hHLt⟩

  have hAsymp : (0 : F) ≤ C →
      ∀ k : Nat,
        (0 : F) ≤ m145_ringCycle1Heat C s - m145_openChainCumHeatCycle C (Nat.succ k) s ∧
        m145_ringCycle1Heat C s - m145_openChainCumHeatCycle C (Nat.succ k) s ≤
          m145_uniformFreeEnergy C (m145_openChainCycle 1 s) / m145_natF (Nat.succ k) := by
    intro hC k
    rw [hGapExact k]
    have hF1nn : (0 : F) ≤ m145_uniformFreeEnergy C (m145_openChainCycle 1 s) :=
      (m145_walsh_hadamard_multipole_free_energy_parseval C (m145_openChainCycle 1 s)).2.2 hC
    have hQpos : (0 : F) < (1 : F) / 4 := div_pos OrderedField.zero_lt_one four_pos
    have hLo : (0 : F) ≤ m145_powF ((1 : F) / 4) k * m145_uniformFreeEnergy C (m145_openChainCycle 1 s) :=
      mul_nonneg (le_of_lt (m145_powF_pos hQpos k)) hF1nn
    have hBern := m145_pow_quarter_bernoulli_bound (F := F) k
    have hHi : m145_powF ((1 : F) / 4) k * m145_uniformFreeEnergy C (m145_openChainCycle 1 s) ≤
        m145_uniformFreeEnergy C (m145_openChainCycle 1 s) / m145_natF (Nat.succ k) := by
      have hRewrite : ((1 : F) / m145_natF (Nat.succ k)) *
          m145_uniformFreeEnergy C (m145_openChainCycle 1 s) =
          m145_uniformFreeEnergy C (m145_openChainCycle 1 s) / m145_natF (Nat.succ k) := by
        rw [mul_comm, m145_mul_div_assoc, mul_one]
      rw [← hRewrite]
      apply hyst_sub_nonneg_iff.mp
      rw [← sub_mul]
      exact mul_nonneg (hyst_sub_nonneg_iff.mpr hBern) hF1nn
    exact ⟨hLo, hHi⟩

  exact ⟨hCumPhase, hCumCycle, hStrict, hAsymp⟩

-- ============================================================================
-- PRIVATE HELPERS FOR CHECKERBOARD (Ca, Cb, Ca, Cb) WRAP-AROUND RING
-- ============================================================================
private theorem m145_chk_paired_free_energy {F : Type u} [OrderedField F]
    (B : m145_CheckerboardBank F) (u w : F)
    (hCab : B.Ca + B.Cb ≠ 0) :
    m145_chkFreeEnergy B { v1 := u, v2 := u, v3 := w, v4 := w } =
      ((B.Ca + B.Cb) * sq (u - w)) / 4 ∧
    m145_chkFreeEnergy B { v1 := u, v2 := w, v3 := w, v4 := u } =
      ((B.Ca + B.Cb) * sq (u - w)) / 4 := by
  have hTotEq : m145_chkTotalC B = 2 * (B.Ca + B.Cb) := by
    dsimp only [m145_chkTotalC]
    exact (m145_two_mul (B.Ca + B.Cb)).symm
  have h2TotNe : 2 * m145_chkTotalC B ≠ 0 := by
    rw [hTotEq]
    exact mul_ne_zero two_ne_zero (mul_ne_zero two_ne_zero hCab)
  have h1 : m145_chkFreeEnergy B { v1 := u, v2 := u, v3 := w, v4 := w } =
      ((B.Ca + B.Cb) * sq (u - w)) / 4 := by
    dsimp only [m145_chkFreeEnergy, m145_chkEnergy, m145_chkEquilEnergy, m145_chkTotalQ]
    rw [← add_mul B.Ca B.Cb (sq u), ← add_mul B.Ca B.Cb (sq w), ← mul_add (B.Ca + B.Cb) (sq u) (sq w)]
    rw [← add_mul B.Ca B.Cb u, ← add_mul B.Ca B.Cb w, ← mul_add (B.Ca + B.Cb) u w]
    have hEqE : sq ((B.Ca + B.Cb) * (u + w)) / (2 * m145_chkTotalC B) =
        ((B.Ca + B.Cb) * sq (u + w)) / 4 := by
      apply m145_div_eq_of_eq_mul h2TotNe
      apply eq_of_mul_right_cancel four_ne_zero
      rw [hTotEq]
      dsimp only [sq]
      calc
        (((B.Ca + B.Cb) * (u + w)) * ((B.Ca + B.Cb) * (u + w))) * 4
          = (4 * (B.Ca + B.Cb)) * ((B.Ca + B.Cb) * ((u + w) * (u + w))) := by
              rw [mul_mul_mul_comm (B.Ca + B.Cb) (u + w) (B.Ca + B.Cb) (u + w)]
              rw [mul_comm _ 4, ← mul_assoc 4 ((B.Ca + B.Cb) * (B.Ca + B.Cb)) _]
              rw [← mul_assoc 4 (B.Ca + B.Cb) (B.Ca + B.Cb), mul_assoc (4 * (B.Ca + B.Cb)) (B.Ca + B.Cb) _]
        _ = ((2 * (2 * (B.Ca + B.Cb))) * (((B.Ca + B.Cb) * ((u + w) * (u + w))) / 4)) * 4 := by
              rw [← mul_assoc 2 2 (B.Ca + B.Cb), m145_two_mul_two]
              rw [mul_assoc (4 * (B.Ca + B.Cb)) _ 4, div_mul_cancel _ four_ne_zero]
    rw [hEqE]
    apply (eq_div_iff_mul_eq four_ne_zero).mpr
    rw [mul_sub, mul_div_cancel_left _ four_ne_zero]
    have hL : 4 * (((B.Ca + B.Cb) * (sq u + sq w)) / 2) =
        (B.Ca + B.Cb) * (2 * (sq u + sq w)) := by
      calc
        4 * (((B.Ca + B.Cb) * (sq u + sq w)) / 2)
          = 2 * (2 * (((B.Ca + B.Cb) * (sq u + sq w)) / 2)) := by
              rw [← m145_two_mul_two, mul_assoc]
        _ = 2 * ((B.Ca + B.Cb) * (sq u + sq w)) := by
              rw [mul_div_cancel_left _ two_ne_zero]
        _ = (B.Ca + B.Cb) * (2 * (sq u + sq w)) := by
              rw [← mul_assoc, mul_comm 2 (B.Ca + B.Cb), mul_assoc]
    rw [hL, ← m145_parallelogram_squares u w, mul_add, add_comm ((B.Ca + B.Cb) * sq (u + w)) _, add_sub_cancel]
  have hSameE : m145_chkEnergy B { v1 := u, v2 := w, v3 := w, v4 := u } =
      m145_chkEnergy B { v1 := u, v2 := u, v3 := w, v4 := w } := by
    dsimp only [m145_chkEnergy]
    rw [add_add_add_comm (B.Ca * sq u) (B.Cb * sq w) (B.Ca * sq w) (B.Cb * sq u)]
    rw [add_add_add_comm (B.Ca * sq u) (B.Cb * sq u) (B.Ca * sq w) (B.Cb * sq w)]
    rw [add_comm (B.Cb * sq w) (B.Cb * sq u)]
  have hSameQ : m145_chkTotalQ B { v1 := u, v2 := w, v3 := w, v4 := u } =
      m145_chkTotalQ B { v1 := u, v2 := u, v3 := w, v4 := w } := by
    dsimp only [m145_chkTotalQ]
    rw [add_add_add_comm (B.Ca * u) (B.Cb * w) (B.Ca * w) (B.Cb * u)]
    rw [add_add_add_comm (B.Ca * u) (B.Cb * u) (B.Ca * w) (B.Cb * w)]
    rw [add_comm (B.Cb * w) (B.Cb * u)]
  have h2 : m145_chkFreeEnergy B { v1 := u, v2 := w, v3 := w, v4 := u } =
      ((B.Ca + B.Cb) * sq (u - w)) / 4 := by
    dsimp only [m145_chkFreeEnergy, m145_chkEquilEnergy]
    rw [hSameE, hSameQ]
    exact h1
  exact ⟨h1, h2⟩

-- ============================================================================
-- PUBLIC THEOREM 8: CHECKERBOARD RING CHARGE & EQUILIBRIUM INVARIANCE
-- ============================================================================
theorem m145_checkerboard_ring_charge_and_equilibrium_invariance {F : Type u} [OrderedField F]
    (B : m145_CheckerboardBank F) (s : m145_Cap4State F)
    (hCa : (0 : F) < B.Ca) (hCb : (0 : F) < B.Cb) :
    m145_chkTotalQ B (m145_chkPhase1 B s) = m145_chkTotalQ B s ∧
    m145_chkTotalQ B (m145_chkRingCycle B s) = m145_chkTotalQ B s ∧
    m145_chkEquilV B s = ((m145_chkPhase1 B s).v1 + (m145_chkPhase1 B s).v3) / 2 ∧
    m145_chkEnergy B s - m145_chkEnergy B (m145_chkPhase1 B s) = m145_chkPhase1Heat B s ∧
    m145_chkEnergy B s - m145_chkEnergy B (m145_chkRingCycle B s) =
      m145_chkPhase1Heat B s + m145_chkRingPhase2Heat B (m145_chkPhase1 B s) := by
  have hCabPos : (0 : F) < B.Ca + B.Cb := add_pos hCa hCb
  have hCabNe : B.Ca + B.Cb ≠ 0 := ne_of_gt hCabPos
  have hCbaNe : B.Cb + B.Ca ≠ 0 := by
    rw [add_comm B.Cb B.Ca]
    exact hCabNe
  have hQ1 : m145_chkTotalQ B (m145_chkPhase1 B s) = m145_chkTotalQ B s := by
    dsimp only [m145_chkTotalQ, m145_chkPhase1]
    rw [← add_mul, ← add_mul, mul_div_cancel_left _ hCabNe, mul_div_cancel_left _ hCabNe]
  have hQ2step : ∀ (t : m145_Cap4State F),
      m145_chkTotalQ B (m145_chkRingPhase2 B t) = m145_chkTotalQ B t := by
    intro t
    dsimp only [m145_chkTotalQ, m145_chkRingPhase2]
    have hRearrL : ∀ (a b c d : F), (a + b) + (c + d) = (a + d) + (b + c) := by
      intro a b c d
      rw [add_comm c d, add_add_add_comm]
    rw [hRearrL (B.Ca * _) (B.Cb * _) (B.Ca * _) (B.Cb * _)]
    rw [hRearrL (B.Ca * t.v1) (B.Cb * t.v2) (B.Ca * t.v3) (B.Cb * t.v4)]
    rw [← add_mul, ← add_mul]
    rw [add_comm B.Ca B.Cb, mul_div_cancel_left _ hCbaNe, mul_div_cancel_left _ hCbaNe]
    rw [add_comm (B.Cb * t.v4) (B.Ca * t.v1)]
  have hQring : m145_chkTotalQ B (m145_chkRingCycle B s) = m145_chkTotalQ B s := by
    dsimp only [m145_chkRingCycle]
    rw [hQ2step (m145_chkPhase1 B s), hQ1]
  have hEqV : m145_chkEquilV B s = ((m145_chkPhase1 B s).v1 + (m145_chkPhase1 B s).v3) / 2 := by
    dsimp only [m145_chkEquilV, m145_chkTotalC]
    rw [← hQ1]
    dsimp only [m145_chkTotalQ, m145_chkPhase1]
    rw [← add_mul, ← add_mul, ← mul_add (B.Ca + B.Cb)]
    rw [← m145_two_mul (B.Ca + B.Cb)]
    apply m145_div_eq_of_eq_mul (mul_ne_zero two_ne_zero hCabNe)
    apply Eq.symm
    calc
      (2 * (B.Ca + B.Cb)) *
        ((((B.Ca * s.v1 + B.Cb * s.v2) / (B.Ca + B.Cb)) +
          ((B.Ca * s.v3 + B.Cb * s.v4) / (B.Ca + B.Cb))) / 2)
        = (B.Ca + B.Cb) *
          (2 * (((((B.Ca * s.v1 + B.Cb * s.v2) / (B.Ca + B.Cb)) +
            ((B.Ca * s.v3 + B.Cb * s.v4) / (B.Ca + B.Cb))) / 2))) := by
            rw [mul_comm 2 (B.Ca + B.Cb), mul_assoc]
      _ = (B.Ca + B.Cb) *
          (((B.Ca * s.v1 + B.Cb * s.v2) / (B.Ca + B.Cb)) +
            ((B.Ca * s.v3 + B.Cb * s.v4) / (B.Ca + B.Cb))) := by
            rw [mul_div_cancel_left _ two_ne_zero]
  have hE1 : m145_chkEnergy B s - m145_chkEnergy B (m145_chkPhase1 B s) = m145_chkPhase1Heat B s := by
    dsimp only [m145_chkEnergy, m145_chkPhase1, m145_chkPhase1Heat]
    rw [m145_add_div (B.Ca * sq s.v1 + B.Cb * sq s.v2) (B.Ca * sq s.v3 + B.Cb * sq s.v4) 2]
    rw [m145_add_div
      (B.Ca * sq ((B.Ca * s.v1 + B.Cb * s.v2) / (B.Ca + B.Cb)) +
       B.Cb * sq ((B.Ca * s.v1 + B.Cb * s.v2) / (B.Ca + B.Cb)))
      (B.Ca * sq ((B.Ca * s.v3 + B.Cb * s.v4) / (B.Ca + B.Cb)) +
       B.Cb * sq ((B.Ca * s.v3 + B.Cb * s.v4) / (B.Ca + B.Cb))) 2]
    rw [← sub_add_sub_comm]
    rw [m145_two_node_half_energy_drop s.v1 s.v2 hCabNe]
    rw [m145_two_node_half_energy_drop s.v3 s.v4 hCabNe]
  have hE2step : ∀ (t : m145_Cap4State F),
      m145_chkEnergy B t - m145_chkEnergy B (m145_chkRingPhase2 B t) = m145_chkRingPhase2Heat B t := by
    intro t
    dsimp only [m145_chkEnergy, m145_chkRingPhase2, m145_chkRingPhase2Heat]
    have hRearr : ∀ (a b c d : F), (a + b) + (c + d) = (b + c) + (d + a) := by
      intro a b c d
      rw [add_comm a b, add_assoc b a (c + d), ← add_assoc a c d, add_comm a c]
      rw [add_assoc c a d, add_comm a d, ← add_assoc b c (d + a)]
    rw [hRearr (B.Ca * sq t.v1) (B.Cb * sq t.v2) (B.Ca * sq t.v3) (B.Cb * sq t.v4)]
    rw [hRearr (B.Ca * sq ((B.Cb * t.v4 + B.Ca * t.v1) / (B.Cb + B.Ca)))
               (B.Cb * sq ((B.Cb * t.v2 + B.Ca * t.v3) / (B.Cb + B.Ca)))
               (B.Ca * sq ((B.Cb * t.v2 + B.Ca * t.v3) / (B.Cb + B.Ca)))
               (B.Cb * sq ((B.Cb * t.v4 + B.Ca * t.v1) / (B.Cb + B.Ca)))]
    rw [m145_add_div (B.Cb * sq t.v2 + B.Ca * sq t.v3) (B.Cb * sq t.v4 + B.Ca * sq t.v1) 2]
    rw [m145_add_div
      (B.Cb * sq ((B.Cb * t.v2 + B.Ca * t.v3) / (B.Cb + B.Ca)) +
       B.Ca * sq ((B.Cb * t.v2 + B.Ca * t.v3) / (B.Cb + B.Ca)))
      (B.Cb * sq ((B.Cb * t.v4 + B.Ca * t.v1) / (B.Cb + B.Ca)) +
       B.Ca * sq ((B.Cb * t.v4 + B.Ca * t.v1) / (B.Cb + B.Ca))) 2]
    rw [← sub_add_sub_comm]
    rw [m145_two_node_half_energy_drop t.v2 t.v3 hCbaNe]
    rw [m145_two_node_half_energy_drop t.v4 t.v1 hCbaNe]
  have hEtot : m145_chkEnergy B s - m145_chkEnergy B (m145_chkRingCycle B s) =
      m145_chkPhase1Heat B s + m145_chkRingPhase2Heat B (m145_chkPhase1 B s) := by
    dsimp only [m145_chkRingCycle]
    rw [← hE1, ← hE2step (m145_chkPhase1 B s)]
    exact (sub_add_sub_cancel _ _ _).symm
  exact ⟨hQ1, hQring, hEqV, hE1, hEtot⟩

-- ============================================================================
-- PUBLIC THEOREM 9: CHECKERBOARD UNEQUAL RING QUADRATIC MISMATCH CONTRACTION
-- ============================================================================
theorem m145_checkerboard_unequal_ring_contraction {F : Type u} [OrderedField F]
    (B : m145_CheckerboardBank F) (s : m145_Cap4State F)
    (hCa : (0 : F) < B.Ca) (hCb : (0 : F) < B.Cb) :
    let s1 := m145_chkPhase1 B s
    let s'' := m145_chkRingCycle B s
    s''.v1 = s''.v4 ∧
    s''.v2 = s''.v3 ∧
    s''.v1 - s''.v2 = ((B.Ca - B.Cb) / (B.Ca + B.Cb)) * (s1.v1 - s1.v3) ∧
    m145_chkFreeEnergy B s'' = m145_chkMismatchRho B * m145_chkFreeEnergy B s1 ∧
    m145_chkFreeEnergy B s'' ≤ m145_chkMismatchRho B * m145_chkFreeEnergy B s ∧
    (0 : F) ≤ m145_chkMismatchRho B ∧
    m145_chkMismatchRho B < 1 ∧
    1 - m145_chkMismatchRho B = (4 * (B.Ca * B.Cb)) / sq (B.Ca + B.Cb) ∧
    (m145_chkMismatchRho B = 0 ↔ B.Ca = B.Cb) := by
  have hCabPos : (0 : F) < B.Ca + B.Cb := add_pos hCa hCb
  have hCabNe : B.Ca + B.Cb ≠ 0 := ne_of_gt hCabPos
  let u := (m145_chkPhase1 B s).v1
  let w := (m145_chkPhase1 B s).v3
  have hs1Shape : m145_chkPhase1 B s = { v1 := u, v2 := u, v3 := w, v4 := w } := rfl
  have hv14 : (m145_chkRingCycle B s).v1 = (m145_chkRingCycle B s).v4 := rfl
  have hv23 : (m145_chkRingCycle B s).v2 = (m145_chkRingCycle B s).v3 := rfl

  have hDiff12 : (m145_chkRingCycle B s).v1 - (m145_chkRingCycle B s).v2 =
      ((B.Ca - B.Cb) / (B.Ca + B.Cb)) * (u - w) := by
    dsimp only [m145_chkRingCycle, m145_chkRingPhase2]
    rw [hs1Shape]
    dsimp only
    rw [add_comm B.Cb B.Ca, ← m145_sub_div]
    rw [mul_comm ((B.Ca - B.Cb) / (B.Ca + B.Cb)) (u - w)]
    rw [m145_mul_div_assoc (u - w) (B.Ca - B.Cb) (B.Ca + B.Cb)]
    have hNum : (B.Cb * w + B.Ca * u) - (B.Cb * u + B.Ca * w) = (u - w) * (B.Ca - B.Cb) := by
      calc
        (B.Cb * w + B.Ca * u) - (B.Cb * u + B.Ca * w)
          = (B.Ca * u - B.Cb * u) - (B.Ca * w - B.Cb * w) := by
              rw [add_comm (B.Cb * w) (B.Ca * u)]
              rw [sub_eq_add_neg (B.Ca * u + B.Cb * w) _, neg_add, add_add_add_comm]
              rw [← sub_eq_add_neg (B.Ca * u) (B.Cb * u)]
              rw [sub_eq_add_neg (B.Ca * u - B.Cb * u) (B.Ca * w - B.Cb * w)]
              rw [sub_eq_add_neg (B.Ca * w) (B.Cb * w), neg_add, neg_neg, add_comm (-(B.Ca * w)) (B.Cb * w)]
        _ = (B.Ca - B.Cb) * u - (B.Ca - B.Cb) * w := by rw [← sub_mul, ← sub_mul]
        _ = (u - w) * (B.Ca - B.Cb) := by rw [← mul_sub, mul_comm]
    rw [hNum]

  have hFreeContr : m145_chkFreeEnergy B (m145_chkRingCycle B s) =
      m145_chkMismatchRho B * m145_chkFreeEnergy B (m145_chkPhase1 B s) := by
    have hs''Shape : m145_chkRingCycle B s =
        { v1 := (m145_chkRingCycle B s).v1,
          v2 := (m145_chkRingCycle B s).v2,
          v3 := (m145_chkRingCycle B s).v2,
          v4 := (m145_chkRingCycle B s).v1 } := rfl
    rw [hs''Shape, (m145_chk_paired_free_energy B _ _ hCabNe).2]
    rw [hs1Shape, (m145_chk_paired_free_energy B u w hCabNe).1]
    rw [hDiff12]
    dsimp only [m145_chkMismatchRho]
    have hSqProd : sq (((B.Ca - B.Cb) / (B.Ca + B.Cb)) * (u - w)) =
        sq ((B.Ca - B.Cb) / (B.Ca + B.Cb)) * sq (u - w) := by
      dsimp only [sq]
      rw [mul_mul_mul_comm]
    rw [hSqProd, m145_mul_div_assoc (sq ((B.Ca - B.Cb) / (B.Ca + B.Cb))) _ 4]
    rw [← mul_assoc (B.Ca + B.Cb) _ (sq (u - w))]
    rw [mul_comm (B.Ca + B.Cb) (sq ((B.Ca - B.Cb) / (B.Ca + B.Cb)))]
    rw [mul_assoc (sq ((B.Ca - B.Cb) / (B.Ca + B.Cb))) (B.Ca + B.Cb) (sq (u - w))]

  have hRhoNN : (0 : F) ≤ m145_chkMismatchRho B := sq_nonneg _

  have hFreeS1Le : m145_chkFreeEnergy B (m145_chkPhase1 B s) ≤ m145_chkFreeEnergy B s := by
    apply hyst_sub_nonneg_iff.mp
    have hInv := m145_checkerboard_ring_charge_and_equilibrium_invariance B s hCa hCb
    dsimp only [m145_chkFreeEnergy, m145_chkEquilEnergy]
    rw [hInv.1]
    have hSubCommon : ∀ (X Y Z : F), (X - Z) - (Y - Z) = X - Y := by
      intro X Y Z
      rw [sub_eq_add_neg (X - Z) (Y - Z), sub_eq_add_neg X Z, sub_eq_add_neg Y Z]
      rw [neg_add, neg_neg, add_add_add_comm, neg_add_cancel, add_zero, ← sub_eq_add_neg]
    rw [hSubCommon, hInv.2.2.2.1]
    dsimp only [m145_chkPhase1Heat]
    have hDenPos : (0 : F) < 2 * (B.Ca + B.Cb) := OrderedField.mul_pos two_pos hCabPos
    apply add_nonneg
    · rw [div_eq_mul_inv]
      exact mul_nonneg
        (mul_nonneg (le_of_lt (OrderedField.mul_pos hCa hCb)) (sq_nonneg _))
        (le_of_lt (inv_pos hDenPos))
    · rw [div_eq_mul_inv]
      exact mul_nonneg
        (mul_nonneg (le_of_lt (OrderedField.mul_pos hCa hCb)) (sq_nonneg _))
        (le_of_lt (inv_pos hDenPos))

  have hFreeS0Bound : m145_chkFreeEnergy B (m145_chkRingCycle B s) ≤
      m145_chkMismatchRho B * m145_chkFreeEnergy B s := by
    rw [hFreeContr]
    apply hyst_sub_nonneg_iff.mp
    rw [← mul_sub]
    exact mul_nonneg hRhoNN (hyst_sub_nonneg_iff.mpr hFreeS1Le)

  have hOneSub : 1 - m145_chkMismatchRho B = (4 * (B.Ca * B.Cb)) / sq (B.Ca + B.Cb) := by
    dsimp only [m145_chkMismatchRho]
    rw [m145_sq_div _ hCabNe]
    have hSqCabNe : sq (B.Ca + B.Cb) ≠ 0 := by
      dsimp only [sq]
      exact mul_ne_zero hCabNe hCabNe
    apply (eq_div_iff_mul_eq hSqCabNe).mpr
    rw [mul_sub, mul_one, mul_div_cancel_left _ hSqCabNe]
    dsimp only [sq]
    have hP : (B.Ca + B.Cb) * (B.Ca + B.Cb) =
        (B.Ca * B.Ca + B.Cb * B.Cb) + (B.Ca * B.Cb + B.Ca * B.Cb) := by
      rw [add_mul, mul_add, mul_add, mul_comm B.Cb B.Ca]
      rw [add_comm (B.Ca * B.Cb) (B.Cb * B.Cb), add_add_add_comm]
    rw [hP, m145_sub_sq_expand B.Ca B.Cb]
    rw [sub_eq_add_neg (_ + _) (_ - _), sub_eq_add_neg (B.Ca * B.Ca + B.Cb * B.Cb) _]
    rw [neg_add, neg_neg, add_add_add_comm, add_neg_cancel, zero_add, ← m145_four_mul]

  have hRhoLtOne : m145_chkMismatchRho B < 1 := by
    apply lt_of_sub_pos
    rw [hOneSub]
    exact div_pos
      (OrderedField.mul_pos four_pos (OrderedField.mul_pos hCa hCb))
      (sq_pos_of_ne_zero hCabNe)

  have hDeadbeatIff : m145_chkMismatchRho B = 0 ↔ B.Ca = B.Cb := by
    dsimp only [m145_chkMismatchRho]
    constructor
    · intro h0
      have hRat0 : (B.Ca - B.Cb) / (B.Ca + B.Cb) = 0 := m145_sq_eq_zero_iff.mp h0
      have hDiff0 : B.Ca - B.Cb = 0 := by
        calc
          B.Ca - B.Cb = (B.Ca + B.Cb) * ((B.Ca - B.Cb) / (B.Ca + B.Cb)) :=
            (mul_div_cancel_left _ hCabNe).symm
          _ = 0 := by rw [hRat0, mul_zero]
      exact sub_eq_zero_iff.mp hDiff0
    · intro hEq
      rw [hEq, sub_self, m145_zero_div, m145_sq_zero]

  exact ⟨hv14, hv23, hDiff12, hFreeContr, hFreeS0Bound, hRhoNN, hRhoLtOne, hOneSub, hDeadbeatIff⟩

-- ============================================================================
-- PUBLIC THEOREM 10: CHECKERBOARD MULTI-CYCLE QUARTIC MISMATCH CONTRACTION
-- ============================================================================
theorem m145_checkerboard_ring_multi_cycle_quartic_contraction {F : Type u} [OrderedField F]
    (B : m145_CheckerboardBank F) (s : m145_Cap4State F)
    (hCa : (0 : F) < B.Ca) (hCb : (0 : F) < B.Cb) :
    ∀ (k : Nat),
      m145_chkFreeEnergy B (m145_chkRingCycleIter B (Nat.succ k) s) =
        m145_powF (sq (m145_chkMismatchRho B)) k *
          m145_chkFreeEnergy B (m145_chkRingCycle B s) := by
  have hCabNe : B.Ca + B.Cb ≠ 0 := ne_of_gt (add_pos hCa hCb)
  have hPhase1OnSym : ∀ (x y : F),
      m145_chkFreeEnergy B (m145_chkPhase1 B { v1 := x, v2 := y, v3 := y, v4 := x }) =
        m145_chkMismatchRho B * m145_chkFreeEnergy B { v1 := x, v2 := y, v3 := y, v4 := x } := by
    intro x y
    have hDiff : (m145_chkPhase1 B { v1 := x, v2 := y, v3 := y, v4 := x }).v1 -
        (m145_chkPhase1 B { v1 := x, v2 := y, v3 := y, v4 := x }).v3 =
        ((B.Ca - B.Cb) / (B.Ca + B.Cb)) * (x - y) := by
      dsimp only [m145_chkPhase1]
      rw [← m145_sub_div]
      rw [mul_comm ((B.Ca - B.Cb) / (B.Ca + B.Cb)) (x - y)]
      rw [m145_mul_div_assoc (x - y) (B.Ca - B.Cb) (B.Ca + B.Cb)]
      have hNum : (B.Ca * x + B.Cb * y) - (B.Ca * y + B.Cb * x) = (x - y) * (B.Ca - B.Cb) := by
        calc
          (B.Ca * x + B.Cb * y) - (B.Ca * y + B.Cb * x)
            = (B.Ca * x - B.Cb * x) - (B.Ca * y - B.Cb * y) := by
                rw [sub_eq_add_neg (B.Ca * x + B.Cb * y) _, neg_add, add_comm (-(B.Ca * y)) (-(B.Cb * x))]
                rw [add_add_add_comm, ← sub_eq_add_neg (B.Ca * x) (B.Cb * x)]
                rw [sub_eq_add_neg (B.Ca * x - B.Cb * x) (B.Ca * y - B.Cb * y)]
                rw [sub_eq_add_neg (B.Ca * y) (B.Cb * y), neg_add, neg_neg, add_comm (-(B.Ca * y)) (B.Cb * y)]
          _ = (B.Ca - B.Cb) * x - (B.Ca - B.Cb) * y := by rw [← sub_mul, ← sub_mul]
          _ = (x - y) * (B.Ca - B.Cb) := by rw [← mul_sub, mul_comm]
      rw [hNum]
    have hP1Shape : m145_chkPhase1 B { v1 := x, v2 := y, v3 := y, v4 := x } =
        { v1 := (m145_chkPhase1 B { v1 := x, v2 := y, v3 := y, v4 := x }).v1,
          v2 := (m145_chkPhase1 B { v1 := x, v2 := y, v3 := y, v4 := x }).v1,
          v3 := (m145_chkPhase1 B { v1 := x, v2 := y, v3 := y, v4 := x }).v3,
          v4 := (m145_chkPhase1 B { v1 := x, v2 := y, v3 := y, v4 := x }).v3 } := rfl
    rw [hP1Shape, (m145_chk_paired_free_energy B _ _ hCabNe).1]
    rw [(m145_chk_paired_free_energy B x y hCabNe).2, hDiff]
    dsimp only [m145_chkMismatchRho]
    have hSqProd : sq (((B.Ca - B.Cb) / (B.Ca + B.Cb)) * (x - y)) =
        sq ((B.Ca - B.Cb) / (B.Ca + B.Cb)) * sq (x - y) := by
      dsimp only [sq]
      rw [mul_mul_mul_comm]
    rw [hSqProd, m145_mul_div_assoc (sq ((B.Ca - B.Cb) / (B.Ca + B.Cb))) _ 4]
    rw [← mul_assoc (B.Ca + B.Cb) _ (sq (x - y))]
    rw [mul_comm (B.Ca + B.Cb) (sq ((B.Ca - B.Cb) / (B.Ca + B.Cb)))]
    rw [mul_assoc (sq ((B.Ca - B.Cb) / (B.Ca + B.Cb))) (B.Ca + B.Cb) (sq (x - y))]

  have hSymExact : ∀ (k : Nat),
      m145_chkRingCycleIter B (Nat.succ k) s =
        { v1 := (m145_chkRingCycleIter B (Nat.succ k) s).v1,
          v2 := (m145_chkRingCycleIter B (Nat.succ k) s).v2,
          v3 := (m145_chkRingCycleIter B (Nat.succ k) s).v2,
          v4 := (m145_chkRingCycleIter B (Nat.succ k) s).v1 } := by
    intro k
    exact rfl

  intro k
  induction k with
  | zero =>
      dsimp only [m145_chkRingCycleIter, m145_powF]
      rw [one_mul]
  | succ k ih =>
      have hStep : m145_chkRingCycleIter B (Nat.succ (Nat.succ k)) s =
          m145_chkRingCycle B (m145_chkRingCycleIter B (Nat.succ k) s) := rfl
      rw [hStep]
      have hC9 := m145_checkerboard_unequal_ring_contraction B
        (m145_chkRingCycleIter B (Nat.succ k) s) hCa hCb
      rw [hC9.2.2.2.1]
      have hP1 : m145_chkFreeEnergy B (m145_chkPhase1 B (m145_chkRingCycleIter B (Nat.succ k) s)) =
          m145_chkMismatchRho B * m145_chkFreeEnergy B (m145_chkRingCycleIter B (Nat.succ k) s) := by
        have hEq := hSymExact k
        have hInst := hPhase1OnSym
          (m145_chkRingCycleIter B (Nat.succ k) s).v1
          (m145_chkRingCycleIter B (Nat.succ k) s).v2
        rw [← hEq] at hInst
        exact hInst
      rw [hP1, ← mul_assoc (m145_chkMismatchRho B) (m145_chkMismatchRho B) _]
      have hSqRho : m145_chkMismatchRho B * m145_chkMismatchRho B = sq (m145_chkMismatchRho B) := rfl
      rw [hSqRho, ih, ← mul_assoc]
      exact rfl

-- ============================================================================
-- PUBLIC THEOREM 11: END-TO-END BYPASS SWITCH TOPOLOGICAL DICHOTOMY
-- ============================================================================
theorem m145_bypass_switch_topological_speedup_dichotomy {F : Type u} [OrderedField F]
    (C : F) (s : m145_Cap4State F)
    (hC : (0 : F) < C) (hDip : s.v1 + s.v2 ≠ s.v3 + s.v4) :
    (m145_ringCycle s).v1 - (m145_ringCycle s).v4 = 0 ∧
    (m145_openCycleStep s).v1 - (m145_openCycleStep s).v4 = m145_dipoleMode s / 2 ∧
    (m145_openCycleStep s).v1 ≠ (m145_openCycleStep s).v4 ∧
    m145_uniformFreeEnergy C (m145_ringCycle s) = 0 ∧
    m145_uniformFreeEnergy C (m145_openCycleStep s) =
      (C * sq (m145_dipoleMode s)) / (4 * 4) ∧
    (0 : F) < m145_uniformFreeEnergy C (m145_openCycleStep s) := by
  have hCol := m145_wrap_around_ring_exact_one_cycle_deadbeat_collapse C s
  have hRingSpread : (m145_ringCycle s).v1 - (m145_ringCycle s).v4 = 0 := by
    rw [hCol.1, hCol.2.2.2.1, sub_self]
  have hChainSpread : (m145_openCycleStep s).v1 - (m145_openCycleStep s).v4 =
      m145_dipoleMode s / 2 := by
    rw [m145_open_cycle1_closed_form s]
    dsimp only
    rw [sub_eq_add_neg (m145_equilMean s + _) (m145_equilMean s - _)]
    rw [sub_eq_add_neg (m145_equilMean s) (m145_dipoleMode s / 4), neg_add, neg_neg]
    rw [add_add_add_comm, add_neg_cancel, zero_add, ← m145_two_mul]
    apply (eq_div_iff_mul_eq two_ne_zero).mpr
    rw [← mul_assoc, m145_two_mul_two, mul_div_cancel_left _ four_ne_zero]
  have hDipNe : m145_dipoleMode s ≠ 0 := by
    dsimp only [m145_dipoleMode]
    intro h0
    exact hDip (sub_eq_zero_iff.mp h0)
  have hChainNe : (m145_openCycleStep s).v1 ≠ (m145_openCycleStep s).v4 := by
    intro hEq
    have h0 : m145_dipoleMode s / 2 = 0 := by
      rw [← hChainSpread, hEq, sub_self]
    apply hDipNe
    calc
      m145_dipoleMode s = 2 * (m145_dipoleMode s / 2) :=
        (mul_div_cancel_left _ two_ne_zero).symm
      _ = 0 := by rw [h0, mul_zero]
  have hChainFree : m145_uniformFreeEnergy C (m145_openCycleStep s) =
      (C * sq (m145_dipoleMode s)) / (4 * 4) := by
    rw [m145_open_cycle1_closed_form s]
    rw [(m145_free_energy_paired_state C (m145_equilMean s) (m145_dipoleMode s / 4)).2]
    rw [m145_sq_div _ four_ne_zero, m145_mul_div_assoc]
    rfl
  have hChainPos : (0 : F) < m145_uniformFreeEnergy C (m145_openCycleStep s) := by
    rw [hChainFree]
    exact div_pos (OrderedField.mul_pos hC (sq_pos_of_ne_zero hDipNe)) m145_sixteen_pos
  exact ⟨hRingSpread, hChainSpread, hChainNe, hCol.2.2.2.2.2.2.2, hChainFree, hChainPos⟩

-- ============================================================================
-- PUBLIC THEOREM 12: RATIONAL 4-CELL SUPERCAPACITOR BANK HARDWARE WITNESS
-- ============================================================================
theorem m145_supercap_48v_bank_rational_master_witness {F : Type u} [OrderedField F] :
    let C : F := m145_natF 4
    let s0 : m145_Cap4State F :=
      { v1 := m145_natF 48 / m145_natF 10,
        v2 := m145_natF 36 / m145_natF 10,
        v3 := m145_natF 24 / m145_natF 10,
        v4 := m145_natF 12 / m145_natF 10 }
    let B5pct : m145_CheckerboardBank F :=
      { Ca := m145_natF 21 / m145_natF 10, Cb := m145_natF 19 / m145_natF 10 }
    let B1pct : m145_CheckerboardBank F :=
      { Ca := m145_natF 101, Cb := m145_natF 99 }
    (m145_ringCycle s0).v1 = m145_natF 3 ∧
    (m145_ringCycle s0).v2 = m145_natF 3 ∧
    (m145_ringCycle s0).v3 = m145_natF 3 ∧
    (m145_ringCycle s0).v4 = m145_natF 3 ∧
    m145_ringCycle1Heat C s0 = m145_natF 72 / m145_natF 5 ∧
    (m145_openCycleStep s0).v1 = m145_natF 21 / m145_natF 5 ∧
    (m145_openCycleStep s0).v4 = m145_natF 9 / m145_natF 5 ∧
    (∀ k : Nat, (0 : F) < m145_uniformFreeEnergy C (m145_openChainCycle (Nat.succ k) s0)) ∧
    m145_chkMismatchRho B5pct = m145_natF 1 / (m145_natF 20 * m145_natF 20) ∧
    m145_chkMismatchRho B1pct = m145_natF 1 / (m145_natF 100 * m145_natF 100) := by
  let C : F := m145_natF 4
  let s0 : m145_Cap4State F :=
    { v1 := m145_natF 48 / m145_natF 10,
      v2 := m145_natF 36 / m145_natF 10,
      v3 := m145_natF 24 / m145_natF 10,
      v4 := m145_natF 12 / m145_natF 10 }
  let B5pct : m145_CheckerboardBank F :=
    { Ca := m145_natF 21 / m145_natF 10, Cb := m145_natF 19 / m145_natF 10 }
  let B1pct : m145_CheckerboardBank F :=
    { Ca := m145_natF 101, Cb := m145_natF 99 }

  have h5pos : (0 : F) < m145_natF 5 := m145_natF_succ_pos 4
  have h10pos : (0 : F) < m145_natF 10 := m145_natF_succ_pos 9
  have h20pos : (0 : F) < m145_natF 20 := m145_natF_succ_pos 19
  have h25pos : (0 : F) < m145_natF 25 := m145_natF_succ_pos 24
  have h100pos : (0 : F) < m145_natF 100 := m145_natF_succ_pos 99
  have h200pos : (0 : F) < m145_natF 200 := m145_natF_succ_pos 199

  have hNat1Eq : (m145_natF 1 : F) = 1 := zero_add 1

  have hNat2Eq : (m145_natF 2 : F) = 2 := by
    show m145_natF 1 + 1 = 1 + 1
    rw [hNat1Eq]

  have hNat4Eq : (m145_natF 4 : F) = 4 := by
    have h4 : (m145_natF 4 : F) = m145_natF 2 + m145_natF 2 := m145_natF_add 2 2
    rw [h4, hNat2Eq]
    exact rfl

  have hPair12 : s0.v1 + s0.v2 = m145_natF 84 / m145_natF 10 := by
    dsimp only [s0]
    rw [← m145_add_div, ← m145_natF_add 48 36]

  have hPair34 : s0.v3 + s0.v4 = m145_natF 36 / m145_natF 10 := by
    dsimp only [s0]
    rw [← m145_add_div, ← m145_natF_add 24 12]

  have hMean3 : m145_equilMean s0 = m145_natF 3 := by
    dsimp only [m145_equilMean]
    rw [hPair12, hPair34, ← m145_add_div, ← m145_natF_add 84 36]
    have h120 : (m145_natF (84 + 36) : F) = m145_natF (3 * 40) := rfl
    have h40 : (m145_natF 10 : F) * 4 = m145_natF 40 := by
      rw [← hNat4Eq, ← m145_natF_mul 10 4]
    rw [m145_div_div _ (ne_of_gt h10pos) four_ne_zero, h40, h120, m145_natF_mul 3 40]
    exact mul_div_cancel_right (m145_natF 3) (ne_of_gt (m145_natF_succ_pos 39))

  have hCol := m145_wrap_around_ring_exact_one_cycle_deadbeat_collapse C s0
  have hr1 : (m145_ringCycle s0).v1 = m145_natF 3 := hCol.1.trans hMean3
  have hr2 : (m145_ringCycle s0).v2 = m145_natF 3 := hCol.2.1.trans hMean3
  have hr3 : (m145_ringCycle s0).v3 = m145_natF 3 := hCol.2.2.1.trans hMean3
  have hr4 : (m145_ringCycle s0).v4 = m145_natF 3 := hCol.2.2.2.1.trans hMean3

  have hDip24_5 : m145_dipoleMode s0 = m145_natF 24 / m145_natF 5 := by
    dsimp only [m145_dipoleMode]
    rw [hPair12, hPair34, ← m145_sub_div]
    have h84 : (m145_natF 84 : F) = m145_natF 36 + m145_natF 48 := m145_natF_add 36 48
    rw [h84, add_comm (m145_natF 36) (m145_natF 48), add_sub_cancel]
    have h48 : (m145_natF 48 : F) = m145_natF 24 * m145_natF 2 := m145_natF_mul 24 2
    have h10 : (m145_natF 10 : F) = m145_natF 5 * m145_natF 2 := m145_natF_mul 5 2
    rw [h48, h10, ← m145_div_mul_div _ _ (ne_of_gt h5pos) (ne_of_gt (m145_natF_succ_pos 1))]
    rw [div_eq_mul_inv (m145_natF 2) (m145_natF 2)]
    rw [mul_inv_cancel (ne_of_gt (m145_natF_succ_pos 1)), mul_one]

  have hQuad0 : m145_quadrupoleMode s0 = 0 := by
    dsimp only [m145_quadrupoleMode, s0]
    rw [← m145_sub_div, ← m145_sub_div]
    have h48 : (m145_natF 48 : F) = m145_natF 36 + m145_natF 12 := m145_natF_add 36 12
    have h24 : (m145_natF 24 : F) = m145_natF 12 + m145_natF 12 := m145_natF_add 12 12
    rw [h48, add_comm (m145_natF 36) (m145_natF 12), add_sub_cancel]
    rw [h24, add_sub_cancel, sub_self]

  have hAlt12_5 : m145_altParityMode s0 = m145_natF 12 / m145_natF 5 := by
    dsimp only [m145_altParityMode, s0]
    rw [← m145_sub_div, ← m145_sub_div, ← m145_add_div]
    have h48 : (m145_natF 48 : F) = m145_natF 36 + m145_natF 12 := m145_natF_add 36 12
    have h24 : (m145_natF 24 : F) = m145_natF 12 + m145_natF 12 := m145_natF_add 12 12
    rw [h48, add_comm (m145_natF 36) (m145_natF 12), add_sub_cancel]
    rw [h24, add_sub_cancel, ← m145_natF_add 12 12]
    have h24b : (m145_natF (12 + 12) : F) = m145_natF 12 * m145_natF 2 := m145_natF_mul 12 2
    have h10 : (m145_natF 10 : F) = m145_natF 5 * m145_natF 2 := m145_natF_mul 5 2
    rw [h24b, h10, ← m145_div_mul_div _ _ (ne_of_gt h5pos) (ne_of_gt (m145_natF_succ_pos 1))]
    rw [div_eq_mul_inv (m145_natF 2) (m145_natF 2)]
    rw [mul_inv_cancel (ne_of_gt (m145_natF_succ_pos 1)), mul_one]

  have hHeat72_5 : m145_ringCycle1Heat C s0 = m145_natF 72 / m145_natF 5 := by
    rw [(m145_ring_one_cycle_heat_equals_total_free_energy C s0).2.2.2.2.1]
    have hDefF : m145_uniformEnergy C s0 - m145_uniformEquilEnergy C s0 =
        m145_uniformFreeEnergy C s0 := rfl
    rw [hDefF, (m145_walsh_hadamard_multipole_free_energy_parseval C s0).2.1]
    rw [hQuad0, hAlt12_5, hDip24_5, m145_sq_zero, zero_add]
    rw [m145_sq_div _ (ne_of_gt h5pos), m145_sq_div _ (ne_of_gt h5pos), ← m145_add_div]
    dsimp only [C, sq]
    rw [← m145_natF_mul 12 12, ← m145_natF_mul 24 24, ← m145_natF_add (12 * 12) (24 * 24)]
    rw [← m145_natF_mul 5 5, m145_mul_div_assoc (m145_natF 4) _ (m145_natF (5 * 5))]
    rw [← m145_natF_mul 4 (12 * 12 + 24 * 24)]
    have h8 : (2 : F) * 4 = m145_natF 8 := by
      rw [← hNat2Eq, ← hNat4Eq, ← m145_natF_mul 2 4]
    rw [h8, m145_div_div _ (ne_of_gt h25pos) (ne_of_gt (m145_natF_succ_pos 7))]
    rw [← m145_natF_mul (5 * 5) 8]
    have hNumEq : (m145_natF (4 * (12 * 12 + 24 * 24)) : F) = m145_natF 72 * m145_natF 40 :=
      m145_natF_mul 72 40
    have hDenEq : (m145_natF ((5 * 5) * 8) : F) = m145_natF 5 * m145_natF 40 :=
      m145_natF_mul 5 40
    rw [hNumEq, hDenEq, ← m145_div_mul_div _ _ (ne_of_gt h5pos) (ne_of_gt (m145_natF_succ_pos 39))]
    rw [div_eq_mul_inv (m145_natF 40) (m145_natF 40)]
    rw [mul_inv_cancel (ne_of_gt (m145_natF_succ_pos 39)), mul_one]

  have hDipDiv4 : m145_dipoleMode s0 / 4 = m145_natF 6 / m145_natF 5 := by
    rw [hDip24_5, ← hNat4Eq, m145_div_div _ (ne_of_gt h5pos) (ne_of_gt (m145_natF_succ_pos 3))]
    have h24 : (m145_natF 24 : F) = m145_natF 6 * m145_natF 4 := m145_natF_mul 6 4
    rw [h24, ← m145_div_mul_div _ _ (ne_of_gt h5pos) (ne_of_gt (m145_natF_succ_pos 3))]
    rw [div_eq_mul_inv (m145_natF 4) (m145_natF 4)]
    rw [mul_inv_cancel (ne_of_gt (m145_natF_succ_pos 3)), mul_one]

  have h3As15_5 : (m145_natF 3 : F) = m145_natF 15 / m145_natF 5 := by
    have h15 : (m145_natF 15 : F) = m145_natF 3 * m145_natF 5 := m145_natF_mul 3 5
    rw [h15, mul_div_cancel_right _ (ne_of_gt h5pos)]

  have hOpenV1 : (m145_openCycleStep s0).v1 = m145_natF 21 / m145_natF 5 := by
    rw [m145_open_cycle1_closed_form s0]
    dsimp only
    rw [hMean3, hDipDiv4, h3As15_5, ← m145_add_div, ← m145_natF_add 15 6]

  have hOpenV4 : (m145_openCycleStep s0).v4 = m145_natF 9 / m145_natF 5 := by
    rw [m145_open_cycle1_closed_form s0]
    dsimp only
    rw [hMean3, hDipDiv4, h3As15_5, ← m145_sub_div]
    have h15 : (m145_natF 15 : F) = m145_natF 6 + m145_natF 9 := m145_natF_add 6 9
    rw [h15, add_comm (m145_natF 6) (m145_natF 9), add_sub_cancel]

  have hPairNe : s0.v1 + s0.v2 ≠ s0.v3 + s0.v4 := by
    intro hEq
    have hDip0 : m145_dipoleMode s0 = 0 := by
      dsimp only [m145_dipoleMode]
      rw [hEq, sub_self]
    rw [hDip24_5] at hDip0
    have hPos : (0 : F) < m145_natF 24 / m145_natF 5 :=
      div_pos (m145_natF_succ_pos 23) h5pos
    rw [hDip0] at hPos
    exact OrderedField.lt_irrefl 0 hPos

  have hOpenPosAll : ∀ k : Nat, (0 : F) < m145_uniformFreeEnergy C (m145_openChainCycle (Nat.succ k) s0) :=
    ((m145_open_chain_quadrupole_deadbeat_vs_dipole_half_contraction_bottleneck C s0).2.2.2.2
      (m145_natF_succ_pos 3) hPairNe).2

  have hRho5 : m145_chkMismatchRho B5pct = m145_natF 1 / (m145_natF 20 * m145_natF 20) := by
    dsimp only [m145_chkMismatchRho, B5pct]
    rw [← m145_sub_div, ← m145_add_div, ← m145_natF_add 21 19]
    have h21 : (m145_natF 21 : F) = m145_natF 19 + m145_natF 2 := m145_natF_add 19 2
    rw [h21, add_comm (m145_natF 19) (m145_natF 2), add_sub_cancel]
    have hRat : ((m145_natF 2 : F) / m145_natF 10) / (m145_natF (21 + 19) / m145_natF 10) =
        m145_natF 1 / m145_natF 20 := by
      have hDenPos : (0 : F) < m145_natF 40 / m145_natF 10 :=
        div_pos (m145_natF_succ_pos 39) h10pos
      have h40 : (m145_natF (21 + 19) : F) = m145_natF 40 := rfl
      rw [h40]
      apply m145_div_eq_of_eq_mul (ne_of_gt hDenPos)
      apply Eq.symm
      rw [m145_div_mul_div (m145_natF 40) (m145_natF 1) (ne_of_gt h10pos) (ne_of_gt h20pos)]
      rw [← m145_natF_mul 40 1, ← m145_natF_mul 10 20]
      have hN : (m145_natF (40 * 1) : F) = m145_natF 2 * m145_natF 20 := m145_natF_mul 2 20
      have hD : (m145_natF (10 * 20) : F) = m145_natF 10 * m145_natF 20 := m145_natF_mul 10 20
      rw [hN, hD, ← m145_div_mul_div (m145_natF 2) (m145_natF 20) (ne_of_gt h10pos) (ne_of_gt h20pos)]
      rw [div_eq_mul_inv (m145_natF 20) (m145_natF 20), mul_inv_cancel (ne_of_gt h20pos), mul_one]
    rw [hRat, m145_sq_div _ (ne_of_gt h20pos)]
    dsimp only [sq]
    rw [hNat1Eq, mul_one]

  have hRho1 : m145_chkMismatchRho B1pct = m145_natF 1 / (m145_natF 100 * m145_natF 100) := by
    dsimp only [m145_chkMismatchRho, B1pct]
    rw [← m145_natF_add 101 99]
    have h101 : (m145_natF 101 : F) = m145_natF 99 + m145_natF 2 := m145_natF_add 99 2
    rw [h101, add_comm (m145_natF 99) (m145_natF 2), add_sub_cancel]
    have h200 : (m145_natF (101 + 99) : F) = m145_natF 200 := rfl
    have hRat : (m145_natF 2 : F) / m145_natF (101 + 99) = m145_natF 1 / m145_natF 100 := by
      rw [h200]
      apply m145_div_eq_of_eq_mul (ne_of_gt h200pos)
      apply Eq.symm
      rw [m145_mul_div_assoc, ← m145_natF_mul 200 1]
      have h200eq : (m145_natF (200 * 1) : F) = m145_natF 2 * m145_natF 100 := m145_natF_mul 2 100
      rw [h200eq, mul_div_cancel_right _ (ne_of_gt h100pos)]
    rw [hRat, m145_sq_div _ (ne_of_gt h100pos)]
    dsimp only [sq]
    rw [hNat1Eq, mul_one]

  exact ⟨hr1, hr2, hr3, hr4, hHeat72_5, hOpenV1, hOpenV4, hOpenPosAll, hRho5, hRho1⟩

end M145FourCellRingDeadbeatEqualizationModule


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


/-!
================================================================================
MODULE M147: EMERGENT MILLER VS BOOTSTRAP REACTANCE CROSSOVER, FINITE-GBW OP-AMP
FOLLOWER SYNTHETIC INDUCTANCE, PARASITIC NEGATIVE-RESISTANCE TRAP & EXACT
PASSIVE COMPENSATION
================================================================================
Constructed strictly bottom-up from raw KCL, Ohm's law, capacitive susceptance,
and 1-pole integrator op-amp branch primitives using real `(I, Q)` 2-tuple
phasors over an arbitrary `OrderedField F` (`Init`-only, zero external imports,
zero `simp`, zero `funext`, zero `propext`, zero `Quot.sound`, zero
`Classical.choice`, zero `sorryAx`, zero `OfNat` instances, zero postulated
passivity or stability decrees).
================================================================================
-/

section M147MillerGICFiniteGBWNegativeResistanceModule

structure m147_Phasor (F : Type u) where
  re : F
  im : F

def m147_pAdd {F : Type u} [OrderedField F] (z w : m147_Phasor F) : m147_Phasor F :=
  { re := z.re + w.re, im := z.im + w.im }

def m147_pSub {F : Type u} [OrderedField F] (z w : m147_Phasor F) : m147_Phasor F :=
  { re := z.re - w.re, im := z.im - w.im }

def m147_pScale {F : Type u} [OrderedField F] (c : F) (z : m147_Phasor F) : m147_Phasor F :=
  { re := c * z.re, im := c * z.im }

def m147_pMul {F : Type u} [OrderedField F] (z w : m147_Phasor F) : m147_Phasor F :=
  { re := z.re * w.re - z.im * w.im,
    im := z.re * w.im + z.im * w.re }

def m147_pNormSq {F : Type u} [OrderedField F] (z : m147_Phasor F) : F :=
  sq z.re + sq z.im

def m147_pDiv {F : Type u} [OrderedField F] (z w : m147_Phasor F) : m147_Phasor F :=
  { re := (z.re * w.re + z.im * w.im) / m147_pNormSq w,
    im := (z.im * w.re - z.re * w.im) / m147_pNormSq w }

def m147_natF {F : Type u} [OrderedField F] : Nat → F
  | 0 => 0
  | Nat.succ k => m147_natF k + 1

def m147_millerReq {F : Type u} [OrderedField F] (Ro A0 : F) : F :=
  Ro / (1 + A0)

def m147_millerCeq {F : Type u} [OrderedField F] (Cf A0 : F) : F :=
  (1 + A0) * Cf

def m147_millerZin {F : Type u} [OrderedField F] (Ro Cf A0 w : F) : m147_Phasor F :=
  { re := m147_millerReq Ro A0,
    im := -(1 / (w * m147_millerCeq Cf A0)) }

def m147_bootstrapSusceptance {F : Type u} [OrderedField F] (Cf K w : F) : F :=
  w * ((1 - K) * Cf)

def m147_bootstrapYin {F : Type u} [OrderedField F] (Cf K w : F) : m147_Phasor F :=
  { re := 0, im := m147_bootstrapSusceptance Cf K w }

def m147_followerZout {F : Type u} [OrderedField F] (Ro wt w : F) : m147_Phasor F :=
  { re := (Ro * sq w) / (sq wt + sq w),
    im := (Ro * w * wt) / (sq wt + sq w) }

def m147_followerSyntheticL {F : Type u} [OrderedField F] (Ro wt : F) : F :=
  Ro / wt

def m147_followerLagDen {F : Type u} [OrderedField F] (wt tau_in w : F) : F :=
  sq w + sq (sq w * tau_in - wt)

def m147_followerLagZout {F : Type u} [OrderedField F] (Ro wt tau_in w : F) : m147_Phasor F :=
  m147_pDiv
    { re := Ro * w, im := (Ro * w) * (w * tau_in) }
    { re := w, im := sq w * tau_in - wt }

def m147_followerLagZoutRe {F : Type u} [OrderedField F] (Ro wt tau_in w : F) : F :=
  (Ro * sq w * ((1 - wt * tau_in) + sq (w * tau_in))) / m147_followerLagDen wt tau_in w

def m147_sallenKeyDen {F : Type u} [OrderedField F] (R C K w : F) : m147_Phasor F :=
  { re := 1 - sq (w * (R * C)),
    im := (3 - K) * (w * (R * C)) }

def m147_antoniouGicL {F : Type u} [OrderedField F] (R1 R2 R3 C4 R5 : F) : F :=
  ((R1 * R3) * (R5 * C4)) / R2

def m147_antoniouGicZin {F : Type u} [OrderedField F] (R1 R2 R3 C4 R5 w : F) : m147_Phasor F :=
  { re := 0, im := w * m147_antoniouGicL R1 R2 R3 C4 R5 }

-- Private zero-axiom algebraic helpers (0 propext, 0 Classical.choice)
private theorem m147_phasor_ext {F : Type u} [OrderedField F]
    {a b : m147_Phasor F} (hre : a.re = b.re) (him : a.im = b.im) : a = b := by
  cases a with
  | mk ar ai =>
      cases b with
      | mk br bi =>
          dsimp only at hre him
          rw [hre, him]

private theorem m147_natF_add {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m147_natF (a + b) : F) = m147_natF a + m147_natF b
  | 0 => by
      have h0 : (m147_natF 0 : F) = 0 := rfl
      rw [h0, add_zero]
      exact rfl
  | Nat.succ b => by
      have hs : (m147_natF (a + Nat.succ b) : F) = m147_natF (a + b) + 1 := rfl
      have hsb : (m147_natF (Nat.succ b) : F) = m147_natF b + 1 := rfl
      rw [hs, hsb, @m147_natF_add F _ a b, add_assoc]

private theorem m147_natF_mul {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m147_natF (a * b) : F) = m147_natF a * m147_natF b
  | 0 => by
      have h0 : (m147_natF 0 : F) = 0 := rfl
      rw [h0, mul_zero]
      exact rfl
  | Nat.succ b => by
      have hm : (m147_natF (a * Nat.succ b) : F) = m147_natF (a * b + a) := rfl
      have hsb : (m147_natF (Nat.succ b) : F) = m147_natF b + 1 := rfl
      rw [hm, @m147_natF_add F _ (a * b) a, @m147_natF_mul F _ a b, hsb, mul_add, mul_one]

private theorem m147_natF_succ_pos {F : Type u} [OrderedField F] :
    ∀ (k : Nat), (0 : F) < m147_natF (Nat.succ k)
  | 0 => by
      have h1 : (m147_natF 1 : F) = 0 + 1 := rfl
      rw [h1, zero_add]
      exact OrderedField.zero_lt_one
  | Nat.succ k =>
      add_pos (m147_natF_succ_pos k) OrderedField.zero_lt_one

private theorem m147_pos_mul_pos {F : Type u} [OrderedField F]
    {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b) : (0 : F) < a * b :=
  OrderedField.mul_pos ha hb

private theorem m147_div_mul_div {F : Type u} [OrderedField F]
    {b d : F} (a c : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  apply (eq_div_iff_mul_eq (mul_ne_zero hb hd)).mpr
  calc
    (b * d) * ((a / b) * (c / d))
      = (b * (a / b)) * (d * (c / d)) := by rw [mul_mul_mul_comm]
    _ = a * c := by rw [mul_div_cancel_left a hb, mul_div_cancel_left c hd]

private theorem m147_sq_div {F : Type u} [OrderedField F]
    {b : F} (a : F) (hb : b ≠ 0) :
    sq (a / b) = sq a / sq b := by
  dsimp only [sq]
  exact m147_div_mul_div a a hb hb

private theorem m147_pos_of_mul_pos_left {F : Type u} [OrderedField F]
    {c x : F} (hc : (0 : F) < c) (hcx : (0 : F) < c * x) : (0 : F) < x := by
  have hmul : (0 : F) < inv c * (c * x) := m147_pos_mul_pos (inv_pos hc) hcx
  rw [← mul_assoc, inv_mul_cancel (ne_of_gt hc), one_mul] at hmul
  exact hmul

private theorem m147_neg_of_mul_neg_left {F : Type u} [OrderedField F]
    {c x : F} (hc : (0 : F) < c) (hcx : c * x < 0) : x < 0 := by
  have hpos : (0 : F) < -(c * x) := neg_pos_of_neg hcx
  rw [← mul_neg] at hpos
  have hnx : (0 : F) < -x := m147_pos_of_mul_pos_left hc hpos
  have h1 := OrderedField.add_lt_add_left hnx x
  rw [add_zero, add_neg_cancel] at h1
  exact h1

private theorem m147_mul_neg_of_pos_of_neg {F : Type u} [OrderedField F]
    {c x : F} (hc : (0 : F) < c) (hx : x < 0) : c * x < 0 := by
  have hmul : (0 : F) < c * (-x) := m147_pos_mul_pos hc (neg_pos_of_neg hx)
  rw [mul_neg] at hmul
  have h1 := OrderedField.add_lt_add_left hmul (c * x)
  rw [add_zero, add_neg_cancel] at h1
  exact h1

private theorem m147_pScale_cancel {F : Type u} [OrderedField F]
    {c : F} {a b : m147_Phasor F} (hc : c ≠ 0)
    (h : m147_pScale c a = m147_pScale c b) : a = b := by
  have hre : c * a.re = c * b.re := congrArg m147_Phasor.re h
  have him : c * a.im = c * b.im := congrArg m147_Phasor.im h
  apply m147_phasor_ext
  · apply eq_of_mul_right_cancel hc
    rw [mul_comm a.re c, hre, mul_comm]
  · apply eq_of_mul_right_cancel hc
    rw [mul_comm a.im c, him, mul_comm]

private theorem m147_pMul_pScale_right {F : Type u} [OrderedField F]
    (c : F) (a b : m147_Phasor F) :
    m147_pMul a (m147_pScale c b) = m147_pScale c (m147_pMul a b) := by
  apply m147_phasor_ext
  · dsimp only [m147_pMul, m147_pScale]
    rw [← mul_assoc a.re c b.re, mul_comm a.re c, mul_assoc c a.re b.re]
    rw [← mul_assoc a.im c b.im, mul_comm a.im c, mul_assoc c a.im b.im]
    rw [← mul_sub]
  · dsimp only [m147_pMul, m147_pScale]
    rw [← mul_assoc a.re c b.im, mul_comm a.re c, mul_assoc c a.re b.im]
    rw [← mul_assoc a.im c b.re, mul_comm a.im c, mul_assoc c a.im b.re]
    rw [← mul_add]

private theorem m147_pMul_pScale_left {F : Type u} [OrderedField F]
    (c : F) (a b : m147_Phasor F) :
    m147_pMul (m147_pScale c a) b = m147_pScale c (m147_pMul a b) := by
  apply m147_phasor_ext
  · dsimp only [m147_pMul, m147_pScale]
    rw [mul_assoc c a.re b.re, mul_assoc c a.im b.im, ← mul_sub]
  · dsimp only [m147_pMul, m147_pScale]
    rw [mul_assoc c a.re b.im, mul_assoc c a.im b.re, ← mul_add]

private theorem m147_pMul_assoc {F : Type u} [OrderedField F]
    (a b c : m147_Phasor F) :
    m147_pMul (m147_pMul a b) c = m147_pMul a (m147_pMul b c) := by
  apply m147_phasor_ext
  · dsimp only [m147_pMul]
    rw [sub_mul, add_mul, mul_sub, mul_add]
    rw [mul_assoc a.re b.re c.re, mul_assoc a.im b.im c.re, mul_assoc a.re b.im c.im, mul_assoc a.im b.re c.im]
    rw [sub_eq_add_neg ((a.re * (b.re * c.re)) - _) _, neg_add]
    rw [sub_eq_add_neg (a.re * (b.re * c.re)) (a.im * (b.im * c.re))]
    rw [add_add_add_comm]
    rw [← sub_eq_add_neg (a.re * (b.re * c.re)) (a.re * (b.im * c.im))]
    rw [add_comm (-(a.im * (b.im * c.re))) (-(a.im * (b.re * c.im)))]
    rw [← neg_add, ← sub_eq_add_neg]
  · dsimp only [m147_pMul]
    rw [sub_mul, add_mul, mul_add, mul_sub]
    rw [mul_assoc a.re b.re c.im, mul_assoc a.im b.im c.im, mul_assoc a.re b.im c.re, mul_assoc a.im b.re c.re]
    rw [sub_eq_add_neg (a.re * (b.re * c.im)) (a.im * (b.im * c.im))]
    rw [sub_eq_add_neg (a.im * (b.re * c.re)) (a.im * (b.im * c.im))]
    rw [add_add_add_comm]
    rw [add_comm (-(a.im * (b.im * c.im))) (a.im * (b.re * c.re))]

-- ============================================================================
-- THEOREM 1: CONSTRUCTIVE (I, Q) 2-TUPLE PHASOR DIVISION & CANCELLATION
-- ============================================================================
theorem m147_phasor_div_mul_identity {F : Type u} [OrderedField F]
    (z w : m147_Phasor F) (hw : (0 : F) < m147_pNormSq w) :
    m147_pMul (m147_pDiv z w) w = z ∧
    m147_pMul w (m147_pDiv z w) = z := by
  have hDne : m147_pNormSq w ≠ 0 := ne_of_gt hw
  have hComm : ∀ (a b : m147_Phasor F), m147_pMul a b = m147_pMul b a := by
    intro a b
    apply m147_phasor_ext
    · dsimp only [m147_pMul]
      rw [mul_comm a.re b.re, mul_comm a.im b.im]
    · dsimp only [m147_pMul]
      rw [mul_comm a.re b.im, mul_comm a.im b.re, add_comm]
  have hRight : m147_pMul (m147_pDiv z w) w = z := by
    apply m147_phasor_ext
    · dsimp only [m147_pMul, m147_pDiv]
      rw [div_eq_mul_inv, div_eq_mul_inv]
      rw [mul_assoc (z.re * w.re + z.im * w.im) _ w.re, mul_comm (inv (m147_pNormSq w)) w.re, ← mul_assoc]
      rw [mul_assoc (z.im * w.re - z.re * w.im) _ w.im, mul_comm (inv (m147_pNormSq w)) w.im, ← mul_assoc]
      rw [← sub_mul, ← div_eq_mul_inv]
      apply Eq.symm
      apply (eq_div_iff_mul_eq hDne).mpr
      apply Eq.symm
      dsimp only [m147_pNormSq, sq]
      calc
        ((z.re * w.re + z.im * w.im) * w.re - (z.im * w.re - z.re * w.im) * w.im)
          = (z.re * (w.re * w.re) + (z.im * w.im) * w.re) -
              ((z.im * w.re) * w.im - z.re * (w.im * w.im)) := by
              rw [add_mul, sub_mul, mul_assoc z.re w.re w.re, mul_assoc z.re w.im w.im]
        _ = (z.re * (w.re * w.re) + (z.im * w.im) * w.re) -
              ((z.im * w.im) * w.re - z.re * (w.im * w.im)) := by
              have hSwap : (z.im * w.re) * w.im = (z.im * w.im) * w.re := by
                rw [mul_assoc z.im w.re w.im, mul_comm w.re w.im, ← mul_assoc]
              rw [hSwap]
        _ = z.re * (w.re * w.re) + z.re * (w.im * w.im) := by
              rw [sub_eq_add_neg (_ + _) (_ - _), sub_eq_add_neg ((z.im * w.im) * w.re) _]
              rw [neg_add, neg_neg, add_assoc (z.re * (w.re * w.re)) _ _, ← add_assoc ((z.im * w.im) * w.re) _ _, add_neg_cancel, zero_add]
        _ = (w.re * w.re + w.im * w.im) * z.re := by
              rw [← mul_add, mul_comm]
    · dsimp only [m147_pMul, m147_pDiv]
      rw [div_eq_mul_inv, div_eq_mul_inv]
      rw [mul_assoc (z.re * w.re + z.im * w.im) _ w.im, mul_comm (inv (m147_pNormSq w)) w.im, ← mul_assoc]
      rw [mul_assoc (z.im * w.re - z.re * w.im) _ w.re, mul_comm (inv (m147_pNormSq w)) w.re, ← mul_assoc]
      rw [← add_mul, ← div_eq_mul_inv]
      apply Eq.symm
      apply (eq_div_iff_mul_eq hDne).mpr
      apply Eq.symm
      dsimp only [m147_pNormSq, sq]
      calc
        ((z.re * w.re + z.im * w.im) * w.im + (z.im * w.re - z.re * w.im) * w.re)
          = ((z.re * w.re) * w.im + z.im * (w.im * w.im)) +
              (z.im * (w.re * w.re) - (z.re * w.im) * w.re) := by
              rw [add_mul, sub_mul, mul_assoc z.im w.im w.im, mul_assoc z.im w.re w.re]
        _ = ((z.re * w.re) * w.im + z.im * (w.im * w.im)) +
              (z.im * (w.re * w.re) - (z.re * w.re) * w.im) := by
              have hSwap : (z.re * w.im) * w.re = (z.re * w.re) * w.im := by
                rw [mul_assoc z.re w.im w.re, mul_comm w.im w.re, ← mul_assoc]
              rw [hSwap]
        _ = z.im * (w.re * w.re) + z.im * (w.im * w.im) := by
              rw [sub_eq_add_neg (z.im * (w.re * w.re)) _]
              rw [add_comm ((z.re * w.re) * w.im) (z.im * (w.im * w.im))]
              rw [add_add_add_comm, add_neg_cancel, add_zero, add_comm]
        _ = (w.re * w.re + w.im * w.im) * z.im := by
              rw [← mul_add, mul_comm]
  exact ⟨hRight, (hComm w (m147_pDiv z w)).trans hRight⟩

-- ============================================================================
-- THEOREM 2: INVERTING MILLER CAPACITANCE & UNCONDITIONAL ALL-FREQ PASSIVITY
-- ============================================================================
theorem m147_inverting_miller_capacitance_unconditional_passivity {F : Type u} [OrderedField F]
    {Ro Cf A0 w : F} {Vin Vint Vout Iin : m147_Phasor F}
    (hRo : (0 : F) < Ro) (hCf : (0 : F) < Cf) (hA0 : (0 : F) < A0) (hw : (0 : F) < w)
    (hGain : Vint = m147_pScale (-A0) Vin)
    (hOutKCL : m147_pSub Vout Vint = m147_pScale Ro Iin)
    (hCapLaw : Iin = m147_pMul { re := 0, im := w * Cf } (m147_pSub Vin Vout)) :
    Vin = m147_pMul (m147_millerZin Ro Cf A0 w) Iin ∧
    (0 : F) < m147_millerReq Ro A0 ∧
    Cf < m147_millerCeq Cf A0 ∧
    m147_millerReq Ro A0 * m147_millerCeq Cf A0 = Ro * Cf ∧
    (0 : F) < (m147_millerZin Ro Cf A0 w).re ∧
    (m147_millerZin Ro Cf A0 w).im < 0 := by
  have h1pA0Pos : (0 : F) < 1 + A0 := add_pos OrderedField.zero_lt_one hA0
  have h1pA0Ne : 1 + A0 ≠ 0 := ne_of_gt h1pA0Pos
  have hCeqPos : (0 : F) < m147_millerCeq Cf A0 := m147_pos_mul_pos h1pA0Pos hCf
  have hwCeqPos : (0 : F) < w * m147_millerCeq Cf A0 := m147_pos_mul_pos hw hCeqPos
  have hwCeqNe : w * m147_millerCeq Cf A0 ≠ 0 := ne_of_gt hwCeqPos

  have hReqPos : (0 : F) < m147_millerReq Ro A0 := div_pos hRo h1pA0Pos
  have hCeqGt : Cf < m147_millerCeq Cf A0 := by
    dsimp only [m147_millerCeq]
    rw [add_mul, one_mul]
    apply lt_of_sub_pos
    rw [add_comm Cf (A0 * Cf), add_sub_cancel]
    exact m147_pos_mul_pos hA0 hCf
  have hTimeConst : m147_millerReq Ro A0 * m147_millerCeq Cf A0 = Ro * Cf := by
    dsimp only [m147_millerReq, m147_millerCeq]
    rw [← mul_assoc, div_mul_cancel _ h1pA0Ne]
  have hImNeg : (m147_millerZin Ro Cf A0 w).im < 0 := by
    dsimp only [m147_millerZin]
    have hPos : (0 : F) < 1 / (w * m147_millerCeq Cf A0) :=
      div_pos OrderedField.zero_lt_one hwCeqPos
    have h1 := OrderedField.add_lt_add_left hPos (-(1 / (w * m147_millerCeq Cf A0)))
    rw [add_zero, neg_add_cancel] at h1
    exact h1

  have hOutRe : Vout.re + A0 * Vin.re = Ro * Iin.re := by
    have h := congrArg m147_Phasor.re hOutKCL
    rw [hGain] at h
    dsimp only [m147_pSub, m147_pScale] at h
    rw [sub_eq_add_neg, neg_mul, neg_neg] at h
    exact h
  have hOutIm : Vout.im + A0 * Vin.im = Ro * Iin.im := by
    have h := congrArg m147_Phasor.im hOutKCL
    rw [hGain] at h
    dsimp only [m147_pSub, m147_pScale] at h
    rw [sub_eq_add_neg, neg_mul, neg_neg] at h
    exact h

  have hDiffRe : Vin.re - Vout.re = (1 + A0) * Vin.re - Ro * Iin.re := by
    calc
      Vin.re - Vout.re
        = (Vin.re + A0 * Vin.re) - (Vout.re + A0 * Vin.re) := by
            rw [sub_eq_add_neg (Vin.re + A0 * Vin.re) _, neg_add, add_add_add_comm, add_neg_cancel, add_zero, ← sub_eq_add_neg]
      _ = (1 + A0) * Vin.re - Ro * Iin.re := by
            rw [hOutRe, add_mul, one_mul]
  have hDiffIm : Vin.im - Vout.im = (1 + A0) * Vin.im - Ro * Iin.im := by
    calc
      Vin.im - Vout.im
        = (Vin.im + A0 * Vin.im) - (Vout.im + A0 * Vin.im) := by
            rw [sub_eq_add_neg (Vin.im + A0 * Vin.im) _, neg_add, add_add_add_comm, add_neg_cancel, add_zero, ← sub_eq_add_neg]
      _ = (1 + A0) * Vin.im - Ro * Iin.im := by
            rw [hOutIm, add_mul, one_mul]

  have hCapRe : Iin.re = -((w * Cf) * (Vin.im - Vout.im)) := by
    have h := congrArg m147_Phasor.re hCapLaw
    dsimp only [m147_pMul, m147_pSub] at h
    rw [zero_mul, sub_eq_add_neg, zero_add] at h
    exact h
  have hCapIm : Iin.im = (w * Cf) * (Vin.re - Vout.re) := by
    have h := congrArg m147_Phasor.im hCapLaw
    dsimp only [m147_pMul, m147_pSub] at h
    rw [zero_mul, zero_add] at h
    exact h

  have hPortLaw : Vin = m147_pMul (m147_millerZin Ro Cf A0 w) Iin := by
    have hDenRe : w * m147_millerCeq Cf A0 = (w * Cf) * (1 + A0) := by
      dsimp only [m147_millerCeq]
      rw [← mul_assoc w (1 + A0) Cf, mul_comm w (1 + A0), mul_assoc (1 + A0) w Cf, mul_comm (1 + A0) (w * Cf)]
    apply m147_phasor_ext
    · dsimp only [m147_pMul, m147_millerZin, m147_millerReq]
      rw [neg_mul, sub_eq_add_neg, neg_neg]
      apply eq_of_mul_right_cancel hwCeqNe
      rw [add_mul]
      have hT1 : ((Ro / (1 + A0)) * Iin.re) * (w * m147_millerCeq Cf A0) =
          (w * Cf) * (Ro * Iin.re) := by
        rw [hDenRe]
        calc
          ((Ro / (1 + A0)) * Iin.re) * ((w * Cf) * (1 + A0))
            = (((Ro / (1 + A0)) * (1 + A0)) * Iin.re) * (w * Cf) := by
                rw [mul_comm (w * Cf) (1 + A0), mul_mul_mul_comm (Ro / (1 + A0)) Iin.re (1 + A0) (w * Cf)]
                rw [← mul_assoc ((Ro / (1 + A0)) * (1 + A0)) Iin.re (w * Cf)]
          _ = (w * Cf) * (Ro * Iin.re) := by
                rw [div_mul_cancel _ h1pA0Ne, mul_comm]
      have hT2 : ((1 / (w * m147_millerCeq Cf A0)) * Iin.im) * (w * m147_millerCeq Cf A0) = Iin.im := by
        rw [mul_comm (1 / _) Iin.im, mul_assoc, div_mul_cancel _ hwCeqNe, mul_one]
      rw [hT1, hT2, hCapIm, hDiffRe, mul_sub]
      rw [add_comm ((w * Cf) * (Ro * Iin.re)) _, sub_add_cancel]
      rw [hDenRe, mul_comm Vin.re _, ← mul_assoc (w * Cf) (1 + A0) Vin.re]
    · dsimp only [m147_pMul, m147_millerZin, m147_millerReq]
      rw [neg_mul]
      apply eq_of_mul_right_cancel hwCeqNe
      rw [add_mul]
      have hT1 : ((Ro / (1 + A0)) * Iin.im) * (w * m147_millerCeq Cf A0) =
          (w * Cf) * (Ro * Iin.im) := by
        rw [hDenRe]
        calc
          ((Ro / (1 + A0)) * Iin.im) * ((w * Cf) * (1 + A0))
            = (((Ro / (1 + A0)) * (1 + A0)) * Iin.im) * (w * Cf) := by
                rw [mul_comm (w * Cf) (1 + A0), mul_mul_mul_comm (Ro / (1 + A0)) Iin.im (1 + A0) (w * Cf)]
                rw [← mul_assoc ((Ro / (1 + A0)) * (1 + A0)) Iin.im (w * Cf)]
          _ = (w * Cf) * (Ro * Iin.im) := by
                rw [div_mul_cancel _ h1pA0Ne, mul_comm]
      have hT2 : (-((1 / (w * m147_millerCeq Cf A0)) * Iin.re)) * (w * m147_millerCeq Cf A0) = -Iin.re := by
        rw [neg_mul, mul_comm (1 / _) Iin.re, mul_assoc, div_mul_cancel _ hwCeqNe, mul_one]
      rw [hT1, hT2, hCapRe, neg_neg, hDiffIm, mul_sub]
      rw [add_comm ((w * Cf) * (Ro * Iin.im)) _, sub_add_cancel]
      rw [hDenRe, mul_comm Vin.im _, ← mul_assoc (w * Cf) (1 + A0) Vin.im]

  exact ⟨hPortLaw, hReqPos, hCeqGt, hTimeConst, hReqPos, hImNeg⟩

-- ============================================================================
-- THEOREM 3: NON-INVERTING BOOTSTRAP NEGATIVE-CAPACITANCE CROSSOVER TRICHOTOMY
-- ============================================================================
theorem m147_noninverting_bootstrap_negative_capacitance_crossover_iff {F : Type u} [OrderedField F]
    {Cf K w : F} {Vin Vout Iin : m147_Phasor F}
    (hCf : (0 : F) < Cf) (hw : (0 : F) < w)
    (hGain : Vout = m147_pScale K Vin)
    (hCapLaw : Iin = m147_pMul { re := 0, im := w * Cf } (m147_pSub Vin Vout)) :
    Iin = m147_pMul (m147_bootstrapYin Cf K w) Vin ∧
    ((0 : F) < m147_bootstrapSusceptance Cf K w ↔ K < 1) ∧
    (m147_bootstrapSusceptance Cf K w = 0 ↔ K = 1) ∧
    (m147_bootstrapSusceptance Cf K w < 0 ↔ (1 : F) < K) := by
  have hSubScale : m147_pSub Vin Vout = m147_pScale (1 - K) Vin := by
    rw [hGain]
    apply m147_phasor_ext
    · dsimp only [m147_pSub, m147_pScale]
      rw [sub_mul, one_mul]
    · dsimp only [m147_pSub, m147_pScale]
      rw [sub_mul, one_mul]
  have hPort : Iin = m147_pMul (m147_bootstrapYin Cf K w) Vin := by
    rw [hCapLaw, hSubScale]
    apply m147_phasor_ext
    · dsimp only [m147_pMul, m147_pScale, m147_bootstrapYin, m147_bootstrapSusceptance]
      rw [zero_mul, zero_mul]
      have hRearr : (w * Cf) * ((1 - K) * Vin.im) = (w * ((1 - K) * Cf)) * Vin.im := by
        rw [← mul_assoc (w * Cf) (1 - K) Vin.im, mul_assoc w Cf (1 - K), mul_comm Cf (1 - K)]
      rw [hRearr]
    · dsimp only [m147_pMul, m147_pScale, m147_bootstrapYin, m147_bootstrapSusceptance]
      rw [zero_mul, zero_mul, zero_add, zero_add]
      rw [← mul_assoc (w * Cf) (1 - K) Vin.re, mul_assoc w Cf (1 - K), mul_comm Cf (1 - K)]

  have hwCfPos : (0 : F) < w * Cf := m147_pos_mul_pos hw hCf
  have hwCfNe : w * Cf ≠ 0 := ne_of_gt hwCfPos
  have hFact : m147_bootstrapSusceptance Cf K w = (w * Cf) * (1 - K) := by
    dsimp only [m147_bootstrapSusceptance]
    rw [mul_comm (1 - K) Cf, ← mul_assoc]

  have hPosIff : (0 : F) < m147_bootstrapSusceptance Cf K w ↔ K < 1 := by
    rw [hFact]
    constructor
    · intro h
      exact lt_of_sub_pos (m147_pos_of_mul_pos_left hwCfPos h)
    · intro h
      exact m147_pos_mul_pos hwCfPos (sub_pos_of_lt h)

  have hZeroIff : m147_bootstrapSusceptance Cf K w = 0 ↔ K = 1 := by
    rw [hFact]
    constructor
    · intro h0
      have h1mK : 1 - K = 0 := by
        apply eq_of_mul_right_cancel hwCfNe
        rw [mul_comm, h0, zero_mul]
      exact Eq.symm (sub_eq_zero_iff.mp h1mK)
    · intro hK1
      rw [hK1, sub_self, mul_zero]

  have hNegIff : m147_bootstrapSusceptance Cf K w < 0 ↔ (1 : F) < K := by
    rw [hFact]
    constructor
    · intro hNeg
      have h1mKNeg : 1 - K < 0 := m147_neg_of_mul_neg_left hwCfPos hNeg
      have hPos : (0 : F) < -(1 - K) := neg_pos_of_neg h1mKNeg
      rw [neg_sub] at hPos
      exact lt_of_sub_pos hPos
    · intro h1LtK
      have hPos : (0 : F) < K - 1 := sub_pos_of_lt h1LtK
      rw [← neg_sub 1 K] at hPos
      have h1 := OrderedField.add_lt_add_left hPos (1 - K)
      rw [add_zero, add_neg_cancel] at h1
      exact m147_mul_neg_of_pos_of_neg hwCfPos h1

  exact ⟨hPort, hPosIff, hZeroIff, hNegIff⟩

-- ============================================================================
-- THEOREM 4: MILLER VS BOOTSTRAP SIGN-FLIP DUALITY AT EQUAL GAIN MAGNITUDE
-- ============================================================================
theorem m147_miller_vs_bootstrap_reactance_duality {F : Type u} [OrderedField F]
    {Cf G w : F} (hCf : (0 : F) < Cf) (hG : (1 : F) < G) (hw : (0 : F) < w) :
    Cf < m147_millerCeq Cf G ∧
    m147_bootstrapSusceptance Cf G w < 0 ∧
    m147_millerCeq Cf G + (1 - G) * Cf = 2 * Cf := by
  have hGpos : (0 : F) < G := OrderedField.lt_trans OrderedField.zero_lt_one hG
  have hMilGt : Cf < m147_millerCeq Cf G := by
    dsimp only [m147_millerCeq]
    rw [add_mul, one_mul]
    apply lt_of_sub_pos
    rw [add_comm Cf (G * Cf), add_sub_cancel]
    exact m147_pos_mul_pos hGpos hCf
  have hBootNeg : m147_bootstrapSusceptance Cf G w < 0 := by
    dsimp only [m147_bootstrapSusceptance]
    rw [mul_comm (1 - G) Cf, ← mul_assoc]
    have hPos : (0 : F) < G - 1 := sub_pos_of_lt hG
    rw [← neg_sub 1 G] at hPos
    have h1 := OrderedField.add_lt_add_left hPos (1 - G)
    rw [add_zero, add_neg_cancel] at h1
    exact m147_mul_neg_of_pos_of_neg (m147_pos_mul_pos hw hCf) h1
  have hSum : m147_millerCeq Cf G + (1 - G) * Cf = 2 * Cf := by
    dsimp only [m147_millerCeq]
    rw [← add_mul]
    have hTwo : (1 + G) + (1 - G) = (2 : F) := by
      rw [sub_eq_add_neg 1 G, add_add_add_comm 1 G 1 (-G), add_neg_cancel, add_zero]
      exact rfl
    rw [hTwo]
  exact ⟨hMilGt, hBootNeg, hSum⟩

-- ============================================================================
-- THEOREM 5: FINITE-GBW OP-AMP FOLLOWER EMERGENT SYNTHETIC OUTPUT INDUCTANCE
-- ============================================================================
theorem m147_finite_gbw_follower_emergent_synthetic_output_inductance {F : Type u} [OrderedField F]
    {Ro wt w : F} {Vout Vint Itest : m147_Phasor F}
    (hRo : (0 : F) < Ro) (hwt : (0 : F) < wt) (hw : (0 : F) < w)
    (hIntegrator : Vint = m147_pMul { re := 0, im := -(wt / w) } (m147_pScale (-1) Vout))
    (hOutKCL : m147_pSub Vout Vint = m147_pScale Ro Itest) :
    Vout = m147_pMul (m147_followerZout Ro wt w) Itest ∧
    (0 : F) < (m147_followerZout Ro wt w).re ∧
    (m147_followerZout Ro wt w).re < Ro ∧
    (0 : F) < (m147_followerZout Ro wt w).im ∧
    (0 : F) < m147_followerSyntheticL Ro wt ∧
    sq (m147_followerZout Ro wt w).re + sq (m147_followerZout Ro wt w).im =
      Ro * (m147_followerZout Ro wt w).re := by
  have hwNe : w ≠ 0 := ne_of_gt hw
  have hwtNe : wt ≠ 0 := ne_of_gt hwt
  have hRoPosW : (0 : F) < Ro * w := m147_pos_mul_pos hRo hw
  have hRoWNe : Ro * w ≠ 0 := ne_of_gt hRoPosW
  have hSqWtPos : (0 : F) < sq wt := sq_pos_of_ne_zero hwtNe
  have hSqWPos : (0 : F) < sq w := sq_pos_of_ne_zero hwNe
  have hDenPos : (0 : F) < sq wt + sq w := add_pos hSqWtPos hSqWPos
  have hDenNe : sq wt + sq w ≠ 0 := ne_of_gt hDenPos

  have hVintSimp : Vint = m147_pMul { re := 0, im := wt / w } Vout := by
    rw [hIntegrator]
    apply m147_phasor_ext
    · dsimp only [m147_pMul, m147_pScale]
      rw [zero_mul, zero_mul, neg_mul 1, one_mul, neg_mul_neg]
    · dsimp only [m147_pMul, m147_pScale]
      rw [zero_mul, zero_mul, neg_mul 1, one_mul, neg_mul_neg]

  have hScaledKCL : m147_pScale (Ro * w) Itest = m147_pMul { re := w, im := -wt } Vout := by
    have hRe := congrArg m147_Phasor.re hOutKCL
    have hIm := congrArg m147_Phasor.im hOutKCL
    rw [hVintSimp] at hRe hIm
    dsimp only [m147_pSub, m147_pMul, m147_pScale] at hRe hIm
    rw [zero_mul, sub_eq_add_neg 0 _, zero_add] at hRe
    rw [zero_mul, zero_add] at hIm
    apply m147_phasor_ext
    · dsimp only [m147_pScale, m147_pMul]
      calc
        (Ro * w) * Itest.re
          = w * (Ro * Itest.re) := by rw [mul_comm Ro w, mul_assoc]
        _ = w * (Vout.re - (-(wt / w * Vout.im))) := by rw [← hRe]
        _ = w * Vout.re - (-wt) * Vout.im := by
            rw [sub_eq_add_neg Vout.re _, neg_neg, mul_add]
            rw [← mul_assoc w (wt / w) Vout.im, mul_div_cancel_left wt hwNe]
            rw [neg_mul, sub_eq_add_neg, neg_neg]
    · dsimp only [m147_pScale, m147_pMul]
      calc
        (Ro * w) * Itest.im
          = w * (Ro * Itest.im) := by rw [mul_comm Ro w, mul_assoc]
        _ = w * (Vout.im - (wt / w) * Vout.re) := by rw [← hIm]
        _ = w * Vout.im + (-wt) * Vout.re := by
            rw [mul_sub, ← mul_assoc w (wt / w) Vout.re, mul_div_cancel_left wt hwNe]
            rw [neg_mul, ← sub_eq_add_neg]

  have hZmulInv : m147_pMul (m147_followerZout Ro wt w) { re := w, im := -wt } =
      { re := Ro * w, im := 0 } := by
    apply m147_phasor_ext
    · dsimp only [m147_pMul, m147_followerZout]
      rw [mul_neg, sub_eq_add_neg, neg_neg]
      rw [div_eq_mul_inv, div_eq_mul_inv]
      rw [mul_assoc (Ro * sq w) _ w, mul_comm (inv (sq wt + sq w)) w, ← mul_assoc]
      rw [mul_assoc (Ro * w * wt) _ wt, mul_comm (inv (sq wt + sq w)) wt, ← mul_assoc]
      rw [← add_mul, ← div_eq_mul_inv]
      apply Eq.symm
      apply (eq_div_iff_mul_eq hDenNe).mpr
      apply Eq.symm
      dsimp only [sq]
      calc
        (Ro * (w * w)) * w + ((Ro * w) * wt) * wt
          = (Ro * w) * (w * w) + (Ro * w) * (wt * wt) := by
              rw [← mul_assoc Ro w w, mul_assoc (Ro * w) w w, mul_assoc (Ro * w) wt wt]
        _ = (wt * wt + w * w) * (Ro * w) := by
              rw [← mul_add, add_comm (w * w) (wt * wt), mul_comm]
    · dsimp only [m147_pMul, m147_followerZout]
      rw [mul_neg]
      have hCancelTerm : ((Ro * sq w) / (sq wt + sq w)) * wt = ((Ro * w * wt) / (sq wt + sq w)) * w := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        rw [mul_assoc (Ro * sq w) _ wt, mul_comm (inv _) wt, ← mul_assoc]
        rw [mul_assoc (Ro * w * wt) _ w, mul_comm (inv _) w, ← mul_assoc]
        have hN : (Ro * sq w) * wt = (Ro * w * wt) * w := by
          dsimp only [sq]
          rw [← mul_assoc Ro w w, mul_assoc (Ro * w) w wt, mul_comm w wt, ← mul_assoc (Ro * w) wt w]
        rw [hN]
      rw [hCancelTerm, neg_add_cancel]

  have hPort : Vout = m147_pMul (m147_followerZout Ro wt w) Itest := by
    apply m147_pScale_cancel hRoWNe
    apply Eq.symm
    calc
      m147_pScale (Ro * w) (m147_pMul (m147_followerZout Ro wt w) Itest)
        = m147_pMul (m147_followerZout Ro wt w) (m147_pScale (Ro * w) Itest) :=
            Eq.symm (m147_pMul_pScale_right (Ro * w) _ Itest)
      _ = m147_pMul (m147_followerZout Ro wt w) (m147_pMul { re := w, im := -wt } Vout) := by
            rw [hScaledKCL]
      _ = m147_pMul (m147_pMul (m147_followerZout Ro wt w) { re := w, im := -wt }) Vout :=
            Eq.symm (m147_pMul_assoc _ _ Vout)
      _ = m147_pMul { re := Ro * w, im := 0 } Vout := by rw [hZmulInv]
      _ = m147_pScale (Ro * w) Vout := by
            apply m147_phasor_ext
            · dsimp only [m147_pMul, m147_pScale]
              rw [zero_mul, sub_zero]
            · dsimp only [m147_pMul, m147_pScale]
              rw [zero_mul, add_zero]

  have hRePos : (0 : F) < (m147_followerZout Ro wt w).re :=
    div_pos (m147_pos_mul_pos hRo hSqWPos) hDenPos
  have hReLtRo : (m147_followerZout Ro wt w).re < Ro := by
    dsimp only [m147_followerZout]
    apply lt_of_sub_pos
    have hDiff : Ro - (Ro * sq w) / (sq wt + sq w) = (Ro * sq wt) / (sq wt + sq w) := by
      apply (eq_div_iff_mul_eq hDenNe).mpr
      rw [mul_sub, mul_div_cancel_left _ hDenNe, add_mul, mul_comm (sq wt) Ro, mul_comm (sq w) Ro, add_sub_cancel]
    rw [hDiff]
    exact div_pos (m147_pos_mul_pos hRo hSqWtPos) hDenPos
  have hImPos : (0 : F) < (m147_followerZout Ro wt w).im :=
    div_pos (m147_pos_mul_pos (m147_pos_mul_pos hRo hw) hwt) hDenPos
  have hLPos : (0 : F) < m147_followerSyntheticL Ro wt := div_pos hRo hwt

  have hCircle : sq (m147_followerZout Ro wt w).re + sq (m147_followerZout Ro wt w).im =
      Ro * (m147_followerZout Ro wt w).re := by
    dsimp only [m147_followerZout]
    rw [m147_sq_div _ hDenNe, m147_sq_div _ hDenNe]
    rw [div_eq_mul_inv (sq (Ro * sq w)) _, div_eq_mul_inv (sq (Ro * w * wt)) _, ← add_mul, ← div_eq_mul_inv]
    have hSqDenNe : sq (sq wt + sq w) ≠ 0 := mul_ne_zero hDenNe hDenNe
    apply Eq.symm
    apply (eq_div_iff_mul_eq hSqDenNe).mpr
    dsimp only [sq]
    have hDenNeExp : wt * wt + w * w ≠ 0 := hDenNe
    calc
      ((wt * wt + w * w) * (wt * wt + w * w)) * (Ro * ((Ro * (w * w)) / (wt * wt + w * w)))
        = ((wt * wt + w * w) * Ro) * ((wt * wt + w * w) * ((Ro * (w * w)) / (wt * wt + w * w))) := by
            rw [mul_mul_mul_comm (wt * wt + w * w) (wt * wt + w * w) Ro _]
      _ = ((wt * wt + w * w) * Ro) * (Ro * (w * w)) := by
            rw [mul_div_cancel_left _ hDenNeExp]
      _ = (Ro * (w * w)) * (Ro * (w * w)) + ((Ro * w) * wt) * ((Ro * w) * wt) := by
            rw [add_mul (wt * wt) (w * w) Ro, add_mul]
            rw [add_comm (((wt * wt) * Ro) * (Ro * (w * w))) (((w * w) * Ro) * (Ro * (w * w)))]
            have h1 : ((w * w) * Ro) * (Ro * (w * w)) = (Ro * (w * w)) * (Ro * (w * w)) := by
              rw [mul_comm (w * w) Ro]
            have h2 : ((wt * wt) * Ro) * (Ro * (w * w)) = ((Ro * w) * wt) * ((Ro * w) * wt) := by
              apply Eq.symm
              calc
                ((Ro * w) * wt) * ((Ro * w) * wt)
                  = ((Ro * Ro) * (w * w)) * (wt * wt) := by
                      rw [mul_mul_mul_comm (Ro * w) wt (Ro * w) wt, mul_mul_mul_comm Ro w Ro w]
                _ = (wt * wt) * ((Ro * Ro) * (w * w)) := by rw [mul_comm]
                _ = ((wt * wt) * Ro) * (Ro * (w * w)) := by
                      rw [mul_assoc Ro Ro (w * w), ← mul_assoc (wt * wt) Ro (Ro * (w * w))]
            rw [h1, h2]

  exact ⟨hPort, hRePos, hReLtRo, hImPos, hLPos, hCircle⟩

-- ============================================================================
-- THEOREM 6: FOLLOWER PEAK SYNTHETIC REACTANCE AT CROSSOVER w = wt
-- ============================================================================
theorem m147_finite_gbw_follower_peak_reactance_at_crossover {F : Type u} [OrderedField F]
    {Ro wt w : F} (hRo : (0 : F) < Ro) (hwt : (0 : F) < wt) (hw : (0 : F) < w) :
    m147_followerZout Ro wt wt = { re := Ro / 2, im := Ro / 2 } ∧
    (m147_followerZout Ro wt w).im ≤ Ro / 2 := by
  have hwtNe : wt ≠ 0 := ne_of_gt hwt
  have hwNe : w ≠ 0 := ne_of_gt hw
  have hSqWtPos : (0 : F) < sq wt := sq_pos_of_ne_zero hwtNe
  have hDenPos : (0 : F) < sq wt + sq w := add_pos hSqWtPos (sq_pos_of_ne_zero hwNe)
  have hDenNe : sq wt + sq w ≠ 0 := ne_of_gt hDenPos
  have hDenWtNe : sq wt + sq wt ≠ 0 := ne_of_gt (add_pos hSqWtPos hSqWtPos)

  have hHalf : (Ro * sq wt) / (sq wt + sq wt) = Ro / 2 := by
    apply (eq_div_iff_mul_eq two_ne_zero).mpr
    apply eq_of_mul_right_cancel hDenWtNe
    calc
      (2 * ((Ro * sq wt) / (sq wt + sq wt))) * (sq wt + sq wt)
        = 2 * (((Ro * sq wt) / (sq wt + sq wt)) * (sq wt + sq wt)) := by rw [mul_assoc]
      _ = 2 * (Ro * sq wt) := by rw [div_mul_cancel _ hDenWtNe]
      _ = Ro * (sq wt + sq wt) := by
          have hTwo : (2 : F) = 1 + 1 := rfl
          rw [hTwo, add_mul, one_mul, ← mul_add]

  have hAtWt : m147_followerZout Ro wt wt = { re := Ro / 2, im := Ro / 2 } := by
    apply m147_phasor_ext
    · dsimp only [m147_followerZout]
      exact hHalf
    · dsimp only [m147_followerZout]
      have hrw : Ro * wt * wt = Ro * sq wt := by
        dsimp only [sq]
        rw [mul_assoc]
      rw [hrw]
      exact hHalf

  have hPeakLe : (m147_followerZout Ro wt w).im ≤ Ro / 2 := by
    apply hyst_sub_nonneg_iff.mp
    dsimp only [m147_followerZout]
    have hDiff : Ro / 2 - (Ro * w * wt) / (sq wt + sq w) =
        (Ro * sq (wt - w)) / (2 * (sq wt + sq w)) := by
      have h2DenNe : 2 * (sq wt + sq w) ≠ 0 := mul_ne_zero two_ne_zero hDenNe
      apply (eq_div_iff_mul_eq h2DenNe).mpr
      rw [mul_sub]
      have hL1 : (2 * (sq wt + sq w)) * (Ro / 2) = Ro * (sq wt + sq w) := by
        rw [mul_comm 2 (sq wt + sq w), mul_assoc (sq wt + sq w) 2 (Ro / 2)]
        rw [mul_div_cancel_left Ro two_ne_zero, mul_comm]
      have hL2 : (2 * (sq wt + sq w)) * ((Ro * w * wt) / (sq wt + sq w)) = Ro * ((w * wt) + (w * wt)) := by
        rw [mul_assoc 2 (sq wt + sq w) _, mul_div_cancel_left _ hDenNe]
        have hTwo : (2 : F) = 1 + 1 := rfl
        rw [hTwo, add_mul, one_mul, mul_assoc Ro w wt, ← mul_add]
      rw [hL1, hL2, ← mul_sub]
      have hSqSub : (sq wt + sq w) - (w * wt + w * wt) = sq (wt - w) := by
        dsimp only [sq]
        rw [sub_mul, mul_sub, mul_sub, mul_comm w wt]
        rw [sub_eq_add_neg (wt * wt - wt * w) _, sub_eq_add_neg (wt * wt) (wt * w), sub_eq_add_neg (wt * w) (w * w)]
        rw [neg_add, neg_neg]
        rw [add_assoc (wt * wt) (-(wt * w)) (-(wt * w) + w * w)]
        rw [← add_assoc (-(wt * w)) (-(wt * w)) (w * w)]
        rw [add_comm (-(wt * w) + -(wt * w)) (w * w)]
        rw [← add_assoc (wt * wt) (w * w) (-(wt * w) + -(wt * w))]
        rw [← neg_add, ← sub_eq_add_neg]
      rw [hSqSub]
    rw [hDiff, div_eq_mul_inv]
    apply mul_nonneg
    · exact mul_nonneg (le_of_lt hRo) (sq_nonneg (wt - w))
    · exact le_of_lt (inv_pos (m147_pos_mul_pos two_pos hDenPos))

  exact ⟨hAtWt, hPeakLe⟩

-- ============================================================================
-- THEOREM 7: FINITE-GBW PARASITIC NEGATIVE-RESISTANCE TRAP (FEEDBACK RC LAG)
-- ============================================================================
theorem m147_finite_gbw_parasitic_negative_resistance_trap {F : Type u} [OrderedField F]
    {Ro wt tau_in w : F} {Vout Vminus Vint Itest : m147_Phasor F}
    (hRo : (0 : F) < Ro) (hw : (0 : F) < w)
    (hFbLag : Vout = m147_pMul { re := 1, im := w * tau_in } Vminus)
    (hIntegrator : Vint = m147_pMul { re := 0, im := -(wt / w) } (m147_pScale (-1) Vminus))
    (hOutKCL : m147_pSub Vout Vint = m147_pScale Ro Itest) :
    (0 : F) < m147_followerLagDen wt tau_in w ∧
    Vout = m147_pMul (m147_followerLagZout Ro wt tau_in w) Itest ∧
    (m147_followerLagZout Ro wt tau_in w).re = m147_followerLagZoutRe Ro wt tau_in w ∧
    ((m147_followerLagZout Ro wt tau_in w).re < 0 ↔ sq (w * tau_in) < wt * tau_in - 1) := by
  have hwNe : w ≠ 0 := ne_of_gt hw
  have hRoWPos : (0 : F) < Ro * w := m147_pos_mul_pos hRo hw
  have hRoWNe : Ro * w ≠ 0 := ne_of_gt hRoWPos
  have hSqWPos : (0 : F) < sq w := sq_pos_of_ne_zero hwNe
  have hDenPos : (0 : F) < m147_followerLagDen wt tau_in w :=
    add_pos_of_pos_of_nonneg hSqWPos (sq_nonneg (sq w * tau_in - wt))

  let Dp : m147_Phasor F := { re := w, im := sq w * tau_in - wt }
  let Np : m147_Phasor F := { re := Ro * w, im := (Ro * w) * (w * tau_in) }

  have hNormDp : m147_pNormSq Dp = m147_followerLagDen wt tau_in w := rfl
  have hNormDpPos : (0 : F) < m147_pNormSq Dp := hDenPos

  have hVintSimp : Vint = m147_pMul { re := 0, im := wt / w } Vminus := by
    rw [hIntegrator]
    apply m147_phasor_ext
    · dsimp only [m147_pMul, m147_pScale]
      rw [zero_mul, zero_mul, neg_mul 1, one_mul, neg_mul_neg]
    · dsimp only [m147_pMul, m147_pScale]
      rw [zero_mul, zero_mul, neg_mul 1, one_mul, neg_mul_neg]

  have hScaledKCL : m147_pScale (Ro * w) Itest = m147_pMul Dp Vminus := by
    have hRe := congrArg m147_Phasor.re hOutKCL
    have hIm := congrArg m147_Phasor.im hOutKCL
    rw [hFbLag, hVintSimp] at hRe hIm
    dsimp only [m147_pSub, m147_pMul, m147_pScale] at hRe hIm
    rw [one_mul, zero_mul, sub_eq_add_neg 0 _, zero_add] at hRe
    rw [one_mul, zero_mul, zero_add] at hIm
    apply m147_phasor_ext
    · dsimp only [m147_pScale, m147_pMul, Dp]
      calc
        (Ro * w) * Itest.re
          = w * (Ro * Itest.re) := by rw [mul_comm Ro w, mul_assoc]
        _ = w * ((Vminus.re - (w * tau_in) * Vminus.im) - (-((wt / w) * Vminus.im))) := by rw [← hRe]
        _ = w * Vminus.re - (sq w * tau_in - wt) * Vminus.im := by
            dsimp only [sq]
            rw [sub_eq_add_neg (Vminus.re - _) _, neg_neg]
            rw [mul_add, mul_sub]
            rw [← mul_assoc w (w * tau_in) Vminus.im, ← mul_assoc w w tau_in]
            rw [← mul_assoc w (wt / w) Vminus.im, mul_div_cancel_left wt hwNe]
            rw [sub_mul (w * w * tau_in) wt Vminus.im]
            rw [sub_eq_add_neg (w * Vminus.re) (_ - _), sub_eq_add_neg ((w * w * tau_in) * Vminus.im) (wt * Vminus.im)]
            rw [neg_add, neg_neg, ← add_assoc, ← sub_eq_add_neg]
    · dsimp only [m147_pScale, m147_pMul, Dp]
      calc
        (Ro * w) * Itest.im
          = w * (Ro * Itest.im) := by rw [mul_comm Ro w, mul_assoc]
        _ = w * ((Vminus.im + (w * tau_in) * Vminus.re) - (wt / w) * Vminus.re) := by rw [← hIm]
        _ = w * Vminus.im + (sq w * tau_in - wt) * Vminus.re := by
            dsimp only [sq]
            rw [mul_sub, mul_add]
            rw [← mul_assoc w (w * tau_in) Vminus.re, ← mul_assoc w w tau_in]
            rw [← mul_assoc w (wt / w) Vminus.re, mul_div_cancel_left wt hwNe]
            rw [sub_mul (w * w * tau_in) wt Vminus.re]
            rw [sub_eq_add_neg (w * Vminus.im + _) (wt * Vminus.re), add_assoc, ← sub_eq_add_neg]

  have hNpScale : Np = m147_pScale (Ro * w) { re := 1, im := w * tau_in } := by
    apply m147_phasor_ext
    · dsimp only [Np, m147_pScale]
      rw [mul_one]
    · dsimp only [Np, m147_pScale]

  have hPort : Vout = m147_pMul (m147_followerLagZout Ro wt tau_in w) Itest := by
    apply m147_pScale_cancel hRoWNe
    apply Eq.symm
    calc
      m147_pScale (Ro * w) (m147_pMul (m147_followerLagZout Ro wt tau_in w) Itest)
        = m147_pMul (m147_followerLagZout Ro wt tau_in w) (m147_pScale (Ro * w) Itest) :=
            Eq.symm (m147_pMul_pScale_right (Ro * w) _ Itest)
      _ = m147_pMul (m147_pDiv Np Dp) (m147_pMul Dp Vminus) := by
            dsimp only [m147_followerLagZout]
            rw [hScaledKCL]
      _ = m147_pMul (m147_pMul (m147_pDiv Np Dp) Dp) Vminus :=
            Eq.symm (m147_pMul_assoc _ _ Vminus)
      _ = m147_pMul Np Vminus := by
            rw [(m147_phasor_div_mul_identity Np Dp hNormDpPos).1]
      _ = m147_pScale (Ro * w) Vout := by
            rw [hNpScale, m147_pMul_pScale_left, ← hFbLag]

  have hReFormula : (m147_followerLagZout Ro wt tau_in w).re = m147_followerLagZoutRe Ro wt tau_in w := by
    dsimp only [m147_followerLagZout, m147_followerLagZoutRe, m147_pDiv]
    rw [hNormDp]
    have hNum : (Ro * w) * w + ((Ro * w) * (w * tau_in)) * (sq w * tau_in - wt) =
        (Ro * sq w) * ((1 - wt * tau_in) + sq (w * tau_in)) := by
      dsimp only [sq]
      calc
        (Ro * w) * w + ((Ro * w) * (w * tau_in)) * ((w * w) * tau_in - wt)
          = (Ro * (w * w)) * 1 + (Ro * (w * w)) * (tau_in * ((w * w) * tau_in - wt)) := by
              rw [mul_assoc Ro w w, mul_one (Ro * (w * w))]
              have hFactor : ((Ro * w) * (w * tau_in)) * ((w * w) * tau_in - wt) =
                  (Ro * (w * w)) * (tau_in * ((w * w) * tau_in - wt)) := by
                rw [← mul_assoc (Ro * w) w tau_in, mul_assoc Ro w w, mul_assoc (Ro * (w * w)) tau_in _]
              rw [hFactor]
        _ = (Ro * (w * w)) * (1 + (tau_in * ((w * w) * tau_in) - tau_in * wt)) := by
              rw [← mul_add (Ro * (w * w)) 1 _, mul_sub tau_in ((w * w) * tau_in) wt]
        _ = (Ro * (w * w)) * ((1 - wt * tau_in) + (w * tau_in) * (w * tau_in)) := by
              have hSqT : tau_in * ((w * w) * tau_in) = (w * tau_in) * (w * tau_in) := by
                rw [mul_comm tau_in ((w * w) * tau_in), mul_assoc (w * w) tau_in tau_in]
                rw [mul_mul_mul_comm w tau_in w tau_in]
              rw [hSqT, mul_comm tau_in wt]
              rw [sub_eq_add_neg ((w * tau_in) * (w * tau_in)) (wt * tau_in)]
              rw [add_comm ((w * tau_in) * (w * tau_in)) (-(wt * tau_in))]
              rw [← add_assoc 1 (-(wt * tau_in)) _, ← sub_eq_add_neg 1 (wt * tau_in)]
    rw [hNum]

  have hNegIff : (m147_followerLagZout Ro wt tau_in w).re < 0 ↔ sq (w * tau_in) < wt * tau_in - 1 := by
    rw [hReFormula]
    dsimp only [m147_followerLagZoutRe]
    rw [div_eq_mul_inv]
    have hCoeffPos : (0 : F) < inv (m147_followerLagDen wt tau_in w) * (Ro * sq w) :=
      m147_pos_mul_pos (inv_pos hDenPos) (m147_pos_mul_pos hRo hSqWPos)
    have hSwap : ((Ro * sq w) * ((1 - wt * tau_in) + sq (w * tau_in))) * inv (m147_followerLagDen wt tau_in w) =
        (inv (m147_followerLagDen wt tau_in w) * (Ro * sq w)) * ((1 - wt * tau_in) + sq (w * tau_in)) := by
      rw [mul_comm _ (inv _), ← mul_assoc]
    rw [hSwap]
    have hInnerEq : (1 - wt * tau_in) + sq (w * tau_in) = sq (w * tau_in) - (wt * tau_in - 1) := by
      rw [← neg_sub (wt * tau_in) 1, add_comm, ← sub_eq_add_neg]
    rw [hInnerEq]
    constructor
    · intro hNeg
      have hCoreNeg := m147_neg_of_mul_neg_left hCoeffPos hNeg
      have hPos : (0 : F) < -(sq (w * tau_in) - (wt * tau_in - 1)) := neg_pos_of_neg hCoreNeg
      rw [neg_sub] at hPos
      exact lt_of_sub_pos hPos
    · intro hLt
      have hPos : (0 : F) < (wt * tau_in - 1) - sq (w * tau_in) := sub_pos_of_lt hLt
      rw [← neg_sub (sq (w * tau_in)) (wt * tau_in - 1)] at hPos
      have h1 := OrderedField.add_lt_add_left hPos (sq (w * tau_in) - (wt * tau_in - 1))
      rw [add_zero, add_neg_cancel] at h1
      exact m147_mul_neg_of_pos_of_neg hCoeffPos h1

  exact ⟨hDenPos, hPort, hReFormula, hNegIff⟩

-- ============================================================================
-- THEOREM 8: UNCONDITIONAL FOLLOWER PASSIVITY WHEN wt * tau_in <= 1
-- ============================================================================
theorem m147_parasitic_lag_unconditional_passivity_below_unity_threshold {F : Type u} [OrderedField F]
    {Ro wt tau_in w : F}
    (hRo : (0 : F) < Ro) (htau : (0 : F) < tau_in) (hw : (0 : F) < w)
    (hFast : wt * tau_in ≤ 1) :
    (0 : F) < m147_followerLagZoutRe Ro wt tau_in w := by
  have hwNe : w ≠ 0 := ne_of_gt hw
  have hSqWPos : (0 : F) < sq w := sq_pos_of_ne_zero hwNe
  have hDenPos : (0 : F) < m147_followerLagDen wt tau_in w :=
    add_pos_of_pos_of_nonneg hSqWPos (sq_nonneg (sq w * tau_in - wt))
  have h1mNn : (0 : F) ≤ 1 - wt * tau_in := hyst_sub_nonneg_iff.mpr hFast
  have hSqWTauPos : (0 : F) < sq (w * tau_in) :=
    sq_pos_of_ne_zero (ne_of_gt (m147_pos_mul_pos hw htau))
  have hCorePos : (0 : F) < (1 - wt * tau_in) + sq (w * tau_in) :=
    add_pos_of_nonneg_of_pos h1mNn hSqWTauPos
  dsimp only [m147_followerLagZoutRe]
  exact div_pos (m147_pos_mul_pos (m147_pos_mul_pos hRo hSqWPos) hCorePos) hDenPos

-- ============================================================================
-- THEOREM 9: EXACT PASSIVE OUTPUT ISOLATION COMPENSATION (ALL-FREQ PASSIVITY)
-- ============================================================================
theorem m147_exact_passive_compensation_restores_all_frequency_passivity {F : Type u} [OrderedField F]
    {Ro wt tau_in R_iso w : F}
    (hRo : (0 : F) < Ro) (htau : (0 : F) < tau_in) (hw : (0 : F) < w)
    (hTrapRegime : (1 : F) < wt * tau_in)
    (hComp : Ro * (wt * tau_in - 1) ≤ R_iso) :
    R_iso + m147_followerLagZoutRe Ro wt tau_in w =
      (R_iso - Ro * (wt * tau_in - 1)) +
        (Ro * ((wt * tau_in - 1) * sq (sq w * tau_in - wt) + sq w * sq (w * tau_in))) /
          m147_followerLagDen wt tau_in w ∧
    (0 : F) < R_iso + m147_followerLagZoutRe Ro wt tau_in w := by
  have hwNe : w ≠ 0 := ne_of_gt hw
  have hSqWPos : (0 : F) < sq w := sq_pos_of_ne_zero hwNe
  have hDenPos : (0 : F) < m147_followerLagDen wt tau_in w :=
    add_pos_of_pos_of_nonneg hSqWPos (sq_nonneg (sq w * tau_in - wt))
  have hDenNe : m147_followerLagDen wt tau_in w ≠ 0 := ne_of_gt hDenPos

  let A := wt * tau_in - 1
  let P := sq w
  let Q := sq (sq w * tau_in - wt)
  let S := sq (w * tau_in)

  have hSosEq : Ro * A + m147_followerLagZoutRe Ro wt tau_in w =
      (Ro * (A * Q + P * S)) / (P + Q) := by
    have hZeq : m147_followerLagZoutRe Ro wt tau_in w = ((Ro * P) * (S - A)) / (P + Q) := by
      dsimp only [m147_followerLagZoutRe, m147_followerLagDen, A, P, Q, S]
      have hNegA : (1 - wt * tau_in) + sq (w * tau_in) = sq (w * tau_in) - (wt * tau_in - 1) := by
        rw [← neg_sub (wt * tau_in) 1, add_comm, ← sub_eq_add_neg]
      rw [hNegA]
    rw [hZeq]
    have hDenPQ : P + Q ≠ 0 := hDenNe
    apply (eq_div_iff_mul_eq hDenPQ).mpr
    rw [mul_add, mul_div_cancel_left _ hDenPQ]
    rw [add_mul P Q (Ro * A), mul_sub (Ro * P) S A]
    have hT1 : P * (Ro * A) = (Ro * P) * A := by
      rw [← mul_assoc P Ro A, mul_comm P Ro]
    have hT2 : Q * (Ro * A) = Ro * (A * Q) := by
      rw [mul_comm Q (Ro * A), mul_assoc]
    rw [hT1, hT2]
    calc
      ((Ro * P) * A + Ro * (A * Q)) + ((Ro * P) * S - (Ro * P) * A)
        = Ro * (A * Q) + (((Ro * P) * S - (Ro * P) * A) + (Ro * P) * A) := by
            rw [add_comm ((Ro * P) * A) (Ro * (A * Q))]
            rw [add_assoc (Ro * (A * Q)) ((Ro * P) * A) _]
            rw [add_comm ((Ro * P) * A) _]
      _ = Ro * (A * Q + P * S) := by
            rw [sub_add_cancel, mul_assoc Ro P S, ← mul_add]

  have hSplitIso : R_iso + m147_followerLagZoutRe Ro wt tau_in w =
      (R_iso - Ro * A) + (Ro * A + m147_followerLagZoutRe Ro wt tau_in w) := by
    rw [← add_assoc (R_iso - Ro * A) (Ro * A) _, sub_add_cancel]

  have hExactId : R_iso + m147_followerLagZoutRe Ro wt tau_in w =
      (R_iso - Ro * (wt * tau_in - 1)) +
        (Ro * ((wt * tau_in - 1) * sq (sq w * tau_in - wt) + sq w * sq (w * tau_in))) /
          m147_followerLagDen wt tau_in w := by
    rw [hSplitIso, hSosEq]
    rfl

  have hMarginNn : (0 : F) ≤ R_iso - Ro * (wt * tau_in - 1) :=
    hyst_sub_nonneg_iff.mpr hComp
  have hAPos : (0 : F) < wt * tau_in - 1 := sub_pos_of_lt hTrapRegime
  have hAQNn : (0 : F) ≤ (wt * tau_in - 1) * sq (sq w * tau_in - wt) :=
    mul_nonneg (le_of_lt hAPos) (sq_nonneg _)
  have hPSPos : (0 : F) < sq w * sq (w * tau_in) :=
    m147_pos_mul_pos hSqWPos (sq_pos_of_ne_zero (ne_of_gt (m147_pos_mul_pos hw htau)))
  have hFracPos : (0 : F) <
      (Ro * ((wt * tau_in - 1) * sq (sq w * tau_in - wt) + sq w * sq (w * tau_in))) /
        m147_followerLagDen wt tau_in w :=
    div_pos (m147_pos_mul_pos hRo (add_pos_of_nonneg_of_pos hAQNn hPSPos)) hDenPos
  have hTotPos : (0 : F) < R_iso + m147_followerLagZoutRe Ro wt tau_in w := by
    rw [hExactId]
    exact add_pos_of_nonneg_of_pos hMarginNn hFracPos

  exact ⟨hExactId, hTotPos⟩

-- ============================================================================
-- THEOREM 10: EQUAL-COMPONENT SALLEN-KEY K < 3 ROUTH-BARKHAUSEN STABILITY IFF
-- ============================================================================
theorem m147_sallen_key_equal_component_k_lt_three_stability_iff {F : Type u} [OrderedField F]
    {R C K w : F} {Vin V1 V2 Vout : m147_Phasor F}
    (hR : (0 : F) < R) (hC : (0 : F) < C) (hw : (0 : F) < w)
    (hAmp : Vout = m147_pScale K V2)
    (hNode2KCL : m147_pSub V1 V2 = m147_pMul { re := 0, im := w * (R * C) } V2)
    (hNode1KCL : m147_pSub Vin V1 =
      m147_pAdd (m147_pSub V1 V2) (m147_pMul { re := 0, im := w * (R * C) } (m147_pSub V1 Vout))) :
    Vin = m147_pMul (m147_sallenKeyDen R C K w) V2 ∧
    ((0 : F) < (m147_sallenKeyDen R C K w).im ↔ K < 3) ∧
    m147_sallenKeyDen R C 3 (1 / (R * C)) = { re := 0, im := 0 } := by
  let x := w * (R * C)
  have hV1 : V1 = m147_pMul { re := 1, im := x } V2 := by
    have hRe := congrArg m147_Phasor.re hNode2KCL
    have hIm := congrArg m147_Phasor.im hNode2KCL
    dsimp only [m147_pSub, m147_pMul] at hRe hIm
    rw [zero_mul, sub_eq_add_neg 0 _] at hRe
    rw [zero_mul, zero_add] at hIm
    apply m147_phasor_ext
    · dsimp only [m147_pMul, x]
      calc
        V1.re = (V1.re - V2.re) + V2.re := by rw [sub_add_cancel]
        _ = 1 * V2.re - (w * (R * C)) * V2.im := by
            rw [hRe, zero_add, one_mul, add_comm, ← sub_eq_add_neg]
    · dsimp only [m147_pMul, x]
      calc
        V1.im = (V1.im - V2.im) + V2.im := by rw [sub_add_cancel]
        _ = 1 * V2.im + (w * (R * C)) * V2.re := by
            rw [hIm, one_mul, add_comm]

  have hLinRe : ∀ (vr A B C1 : F),
      ((-A) + ((-B) + (-C1))) + (vr + (-A)) = (vr - B) - ((A + A) + C1) := by
    intro vr A B C1
    rw [sub_eq_add_neg (vr - B) _, sub_eq_add_neg vr B, neg_add, neg_add]
    rw [add_comm vr (-A), add_add_add_comm (-A) ((-B) + (-C1)) (-A) vr]
    rw [add_comm ((-B) + (-C1)) vr, ← add_assoc (-A + -A) vr ((-B) + (-C1))]
    rw [add_assoc (-A + -A) vr (-B + -C1), ← add_assoc vr (-B) (-C1)]
    rw [add_comm (-A + -A) ((vr + -B) + -C1)]
    rw [add_assoc (vr + -B) (-C1) (-A + -A), add_comm (-C1) (-A + -A)]

  have hLinIm : ∀ (vi A B C1 : F),
      (A + (C1 - B)) + (vi + A) = (vi - B) + ((A + A) + C1) := by
    intro vi A B C1
    rw [sub_eq_add_neg C1 B, sub_eq_add_neg vi B]
    rw [add_comm C1 (-B), ← add_assoc A (-B) C1]
    rw [add_comm (A + -B) C1, add_add_add_comm C1 (A + -B) vi A]
    rw [add_comm C1 vi, add_assoc vi C1 ((A + -B) + A)]
    rw [add_comm (A + -B) A, ← add_assoc A A (-B)]
    rw [add_comm (A + A) (-B), ← add_assoc C1 (-B) (A + A)]
    rw [add_comm C1 (-B), ← add_assoc vi (-B + C1) (A + A)]
    rw [← add_assoc vi (-B) C1, add_assoc (vi + -B) C1 (A + A), add_comm C1 (A + A)]

  have hVinRel : Vin = m147_pMul (m147_sallenKeyDen R C K w) V2 := by
    have hRe := congrArg m147_Phasor.re hNode1KCL
    have hIm := congrArg m147_Phasor.im hNode1KCL
    rw [hAmp, hV1] at hRe hIm
    dsimp only [m147_pSub, m147_pAdd, m147_pMul, m147_pScale, x] at hRe hIm
    rw [one_mul, one_mul, zero_mul, sub_eq_add_neg 0 _, zero_add] at hRe
    rw [one_mul, one_mul, zero_mul, zero_add] at hIm
    have hThree : (3 : F) - K = (1 + 1) + (1 - K) := by
      have h3def : (3 : F) = (1 + 1) + 1 := rfl
      rw [h3def, sub_eq_add_neg ((1 + 1) + 1) K, add_assoc (1 + 1) 1 (-K), ← sub_eq_add_neg 1 K]
    apply m147_phasor_ext
    · dsimp only [m147_pMul, m147_sallenKeyDen, sq]
      calc
        Vin.re
          = (Vin.re - (V2.re - (w * (R * C)) * V2.im)) + (V2.re - (w * (R * C)) * V2.im) := by
              rw [sub_add_cancel]
        _ = (((V2.re - (w * (R * C)) * V2.im) - V2.re) +
              (-((w * (R * C)) * ((V2.im + (w * (R * C)) * V2.re) - K * V2.im)))) +
              (V2.re - (w * (R * C)) * V2.im) := by rw [hRe]
        _ = (1 - (w * (R * C)) * (w * (R * C))) * V2.re - ((3 - K) * (w * (R * C))) * V2.im := by
              have hS1 : (V2.re - (w * (R * C)) * V2.im) - V2.re = -((w * (R * C)) * V2.im) := by
                rw [sub_eq_add_neg V2.re _, add_comm V2.re _, sub_eq_add_neg (_ + V2.re) V2.re]
                rw [add_assoc, add_neg_cancel, add_zero]
              have hS2 : (V2.im + (w * (R * C)) * V2.re) - K * V2.im =
                  (w * (R * C)) * V2.re + (1 - K) * V2.im := by
                rw [sub_mul 1 K V2.im, one_mul, add_comm V2.im _, sub_eq_add_neg (_ + V2.im) _, add_assoc, ← sub_eq_add_neg V2.im _]
              rw [hS1, hS2, mul_add (w * (R * C)), neg_add]
              rw [← mul_assoc (w * (R * C)) (w * (R * C)) V2.re]
              rw [← mul_assoc (w * (R * C)) (1 - K) V2.im, mul_comm (w * (R * C)) (1 - K)]
              rw [sub_eq_add_neg V2.re ((w * (R * C)) * V2.im)]
              rw [hLinRe V2.re ((w * (R * C)) * V2.im) (((w * (R * C)) * (w * (R * C))) * V2.re) (((1 - K) * (w * (R * C))) * V2.im)]
              rw [sub_mul 1 ((w * (R * C)) * (w * (R * C))) V2.re, one_mul]
              rw [hThree, add_mul (1 + 1) (1 - K) (w * (R * C)), add_mul 1 1 (w * (R * C)), one_mul]
              rw [add_mul, add_mul]
    · dsimp only [m147_pMul, m147_sallenKeyDen, sq]
      calc
        Vin.im
          = (Vin.im - (V2.im + (w * (R * C)) * V2.re)) + (V2.im + (w * (R * C)) * V2.re) := by
              rw [sub_add_cancel]
        _ = (((V2.im + (w * (R * C)) * V2.re) - V2.im) +
              (w * (R * C)) * ((V2.re - (w * (R * C)) * V2.im) - K * V2.re)) +
              (V2.im + (w * (R * C)) * V2.re) := by rw [hIm]
        _ = (1 - (w * (R * C)) * (w * (R * C))) * V2.im + ((3 - K) * (w * (R * C))) * V2.re := by
              have hS1 : (V2.im + (w * (R * C)) * V2.re) - V2.im = (w * (R * C)) * V2.re := by
                rw [add_comm V2.im _, add_sub_cancel]
              have hS2 : (V2.re - (w * (R * C)) * V2.im) - K * V2.re =
                  (1 - K) * V2.re - (w * (R * C)) * V2.im := by
                rw [sub_mul 1 K V2.re, one_mul, sub_eq_add_neg (V2.re - _) (K * V2.re)]
                rw [sub_eq_add_neg V2.re ((w * (R * C)) * V2.im)]
                rw [add_assoc V2.re (-(w * (R * C) * V2.im)) (-(K * V2.re))]
                rw [add_comm (-(w * (R * C) * V2.im)) (-(K * V2.re))]
                rw [← add_assoc V2.re (-(K * V2.re)) _, ← sub_eq_add_neg V2.re (K * V2.re), ← sub_eq_add_neg]
              rw [hS1, hS2, mul_sub (w * (R * C))]
              rw [← mul_assoc (w * (R * C)) (1 - K) V2.re, mul_comm (w * (R * C)) (1 - K)]
              rw [← mul_assoc (w * (R * C)) (w * (R * C)) V2.im]
              rw [hLinIm V2.im ((w * (R * C)) * V2.re) (((w * (R * C)) * (w * (R * C))) * V2.im) (((1 - K) * (w * (R * C))) * V2.re)]
              rw [sub_mul 1 ((w * (R * C)) * (w * (R * C))) V2.im, one_mul]
              rw [hThree, add_mul (1 + 1) (1 - K) (w * (R * C)), add_mul 1 1 (w * (R * C)), one_mul]
              rw [add_mul, add_mul]

  have hXPos : (0 : F) < w * (R * C) := m147_pos_mul_pos hw (m147_pos_mul_pos hR hC)
  have hStabIff : (0 : F) < (m147_sallenKeyDen R C K w).im ↔ K < 3 := by
    dsimp only [m147_sallenKeyDen]
    rw [mul_comm (3 - K) (w * (R * C))]
    constructor
    · intro h
      exact lt_of_sub_pos (m147_pos_of_mul_pos_left hXPos h)
    · intro h
      exact m147_pos_mul_pos hXPos (sub_pos_of_lt h)

  have hRCNe : R * C ≠ 0 := ne_of_gt (m147_pos_mul_pos hR hC)
  have hBark : m147_sallenKeyDen R C 3 (1 / (R * C)) = { re := 0, im := 0 } := by
    apply m147_phasor_ext
    · dsimp only [m147_sallenKeyDen, sq]
      rw [div_mul_cancel 1 hRCNe, mul_one, sub_self]
    · dsimp only [m147_sallenKeyDen]
      rw [sub_self, zero_mul]

  exact ⟨hVinRel, hStabIff, hBark⟩

-- ============================================================================
-- THEOREM 11: ANTONIOU GIC COIL-LESS GROUNDED SYNTHETIC INDUCTOR POSITIVITY
-- ============================================================================
theorem m147_antoniou_gic_synthetic_inductance_pos {F : Type u} [OrderedField F]
    {R1 R2 R3 C4 R5 w : F} {V1 V2 V3 V4 V5 Iin : m147_Phasor F}
    (hR1 : (0 : F) < R1) (hR2 : (0 : F) < R2) (hR3 : (0 : F) < R3)
    (hC4 : (0 : F) < C4) (hR5 : (0 : F) < R5) (hw : (0 : F) < w)
    (hBranch1 : m147_pSub V1 V2 = m147_pScale R1 Iin)
    (hNode3KCL : m147_pScale R3 (m147_pSub V1 V2) = m147_pScale R2 (m147_pSub V4 V3))
    (hNode5KCL : m147_pMul { re := 0, im := w * (R5 * C4) } (m147_pSub V4 V5) = V5)
    (hVirt1 : V3 = V1)
    (hVirt2 : V5 = V1) :
    V1 = m147_pMul (m147_antoniouGicZin R1 R2 R3 C4 R5 w) Iin ∧
    (0 : F) < m147_antoniouGicL R1 R2 R3 C4 R5 ∧
    (0 : F) < (m147_antoniouGicZin R1 R2 R3 C4 R5 w).im := by
  have hR2Ne : R2 ≠ 0 := ne_of_gt hR2
  have hLPos : (0 : F) < m147_antoniouGicL R1 R2 R3 C4 R5 :=
    div_pos (m147_pos_mul_pos (m147_pos_mul_pos hR1 hR3) (m147_pos_mul_pos hR5 hC4)) hR2
  have hImPos : (0 : F) < (m147_antoniouGicZin R1 R2 R3 C4 R5 w).im :=
    m147_pos_mul_pos hw hLPos

  have hPort : V1 = m147_pMul (m147_antoniouGicZin R1 R2 R3 C4 R5 w) Iin := by
    apply m147_pScale_cancel hR2Ne
    have hK5 := hNode5KCL
    rw [hVirt2] at hK5
    have hK3 := hNode3KCL
    rw [hVirt1, hBranch1] at hK3
    have hScale13 : m147_pScale R3 (m147_pScale R1 Iin) = m147_pScale (R1 * R3) Iin := by
      apply m147_phasor_ext
      · dsimp only [m147_pScale]
        rw [← mul_assoc, mul_comm R3 R1]
      · dsimp only [m147_pScale]
        rw [← mul_assoc, mul_comm R3 R1]
    rw [hScale13] at hK3
    calc
      m147_pScale R2 V1
        = m147_pScale R2 (m147_pMul { re := 0, im := w * (R5 * C4) } (m147_pSub V4 V1)) :=
            congrArg (m147_pScale R2) (Eq.symm hK5)
      _ = m147_pMul { re := 0, im := w * (R5 * C4) } (m147_pScale R2 (m147_pSub V4 V1)) :=
            Eq.symm (m147_pMul_pScale_right R2 _ _)
      _ = m147_pMul { re := 0, im := w * (R5 * C4) } (m147_pScale (R1 * R3) Iin) := by
            rw [← hK3]
      _ = m147_pScale R2 (m147_pMul (m147_antoniouGicZin R1 R2 R3 C4 R5 w) Iin) := by
            apply m147_phasor_ext
            · dsimp only [m147_pMul, m147_pScale, m147_antoniouGicZin, m147_antoniouGicL]
              rw [zero_mul, zero_mul, sub_eq_add_neg 0 _, sub_eq_add_neg 0 _, zero_add, zero_add]
              rw [mul_neg]
              have hCoeff : (w * (R5 * C4)) * ((R1 * R3) * Iin.im) =
                  R2 * ((w * (((R1 * R3) * (R5 * C4)) / R2)) * Iin.im) := by
                rw [← mul_assoc R2 _ Iin.im, ← mul_assoc R2 w _, mul_comm R2 w, mul_assoc w R2 _]
                rw [mul_div_cancel_left _ hR2Ne]
                rw [← mul_assoc (w * (R5 * C4)) (R1 * R3) Iin.im]
                rw [mul_assoc w (R5 * C4) (R1 * R3), mul_comm (R5 * C4) (R1 * R3)]
              rw [hCoeff]
            · dsimp only [m147_pMul, m147_pScale, m147_antoniouGicZin, m147_antoniouGicL]
              rw [zero_mul, zero_mul, zero_add, zero_add]
              rw [← mul_assoc R2 _ Iin.re, ← mul_assoc R2 w _, mul_comm R2 w, mul_assoc w R2 _]
              rw [mul_div_cancel_left _ hR2Ne]
              rw [← mul_assoc (w * (R5 * C4)) (R1 * R3) Iin.re]
              rw [mul_assoc w (R5 * C4) (R1 * R3), mul_comm (R5 * C4) (R1 * R3)]

  exact ⟨hPort, hLPos, hImPos⟩

-- ============================================================================
-- THEOREM 12: TL072 ANALOG DESIGN RATIONAL MASTER WITNESS
-- ============================================================================
theorem m147_tl072_analog_design_rational_master_witness {F : Type u} [OrderedField F] :
    let Ro := (m147_natF 100 : F)
    let wt := (m147_natF 6 : F)
    let tau_in := (m147_natF 1 : F)
    let w_trap := (m147_natF 1 : F)
    let R_iso := (m147_natF 500 : F)
    m147_millerCeq (m147_natF 1 : F) (m147_natF 99) = (m147_natF 100 : F) ∧
    m147_millerReq Ro (m147_natF 99) = m147_natF 1 ∧
    m147_bootstrapSusceptance (m147_natF 1) (m147_natF 2) w_trap < 0 ∧
    m147_followerLagZoutRe Ro wt tau_in w_trap = -(m147_natF 200 / m147_natF 13) ∧
    m147_followerLagZoutRe Ro wt tau_in w_trap < 0 ∧
    (∀ w : F, (0 : F) < w → (0 : F) < R_iso + m147_followerLagZoutRe Ro wt tau_in w) ∧
    m147_antoniouGicL (m147_natF 10 : F) (m147_natF 10) (m147_natF 10) (m147_natF 1) (m147_natF 10) =
      (m147_natF 100 : F) := by
  let Ro := (m147_natF 100 : F)
  let wt := (m147_natF 6 : F)
  let tau_in := (m147_natF 1 : F)
  let w_trap := (m147_natF 1 : F)
  let R_iso := (m147_natF 500 : F)

  have h1 : (0 : F) < m147_natF 1 := m147_natF_succ_pos 0
  have h5 : (0 : F) < m147_natF 5 := m147_natF_succ_pos 4
  have h10 : (0 : F) < m147_natF 10 := m147_natF_succ_pos 9
  have h13 : (0 : F) < m147_natF 13 := m147_natF_succ_pos 12
  have h26 : (0 : F) < m147_natF 26 := m147_natF_succ_pos 25
  have h100 : (0 : F) < m147_natF 100 := m147_natF_succ_pos 99
  have h200 : (0 : F) < m147_natF 200 := m147_natF_succ_pos 199

  have hNat1 : (m147_natF 1 : F) = 1 := zero_add 1

  have hMilC : m147_millerCeq (m147_natF 1 : F) (m147_natF 99) = (m147_natF 100 : F) := by
    dsimp only [m147_millerCeq]
    rw [← hNat1, ← @m147_natF_add F _ 1 99, ← @m147_natF_mul F _ 100 1]

  have hMilR : m147_millerReq Ro (m147_natF 99) = m147_natF 1 := by
    dsimp only [m147_millerReq, Ro]
    rw [← hNat1, ← @m147_natF_add F _ 1 99]
    have r100 : (m147_natF (1 + 99) : F) = m147_natF 100 := rfl
    rw [r100]
    apply Eq.symm
    apply (eq_div_iff_mul_eq (ne_of_gt h100)).mpr
    rw [← @m147_natF_mul F _ 100 1]

  have h1Lt2 : (1 : F) < m147_natF 2 := by
    rw [← hNat1]
    have hSplit : (m147_natF 2 : F) = m147_natF 1 + m147_natF 1 := @m147_natF_add F _ 1 1
    rw [hSplit]
    apply lt_of_sub_pos
    rw [add_sub_cancel]
    exact h1

  have hBootNeg : m147_bootstrapSusceptance (m147_natF 1) (m147_natF 2) w_trap < 0 :=
    (@m147_miller_vs_bootstrap_reactance_duality F _ (m147_natF 1) (m147_natF 2) w_trap h1 h1Lt2 h1).2.1

  have hTrapVal : m147_followerLagZoutRe Ro wt tau_in w_trap = -(m147_natF 200 / m147_natF 13) := by
    dsimp only [m147_followerLagZoutRe, m147_followerLagDen, Ro, wt, tau_in, w_trap, sq]
    rw [← hNat1]
    rw [← @m147_natF_mul F _ 1 1, ← @m147_natF_mul F _ 6 1]
    have r1 : (m147_natF (1 * 1) : F) = m147_natF 1 := rfl
    have r6 : (m147_natF (6 * 1) : F) = m147_natF 6 := rfl
    rw [r1, r6]
    have h1m6 : (m147_natF 1 : F) - m147_natF 6 = -(m147_natF 5) := by
      rw [← neg_sub (m147_natF 6) (m147_natF 1)]
      have hSplit : (m147_natF 6 : F) = m147_natF 1 + m147_natF 5 := @m147_natF_add F _ 1 5
      rw [hSplit, add_comm (m147_natF 1) (m147_natF 5), add_sub_cancel]
    rw [← @m147_natF_mul F _ 1 1, r1, h1m6]
    have hNegSq5 : (-(m147_natF 5 : F)) * (-(m147_natF 5)) = m147_natF 25 := by
      rw [neg_mul_neg, ← @m147_natF_mul F _ 5 5]
    rw [hNegSq5, ← @m147_natF_add F _ 1 25, ← @m147_natF_mul F _ 100 1]
    have r26 : (m147_natF (1 + 25) : F) = m147_natF 26 := rfl
    have r100 : (m147_natF (100 * 1) : F) = m147_natF 100 := rfl
    rw [r26, r100]
    have hNeg4 : (-(m147_natF 5 : F)) + m147_natF 1 = -(m147_natF 4) := by
      have hSplit : (m147_natF 5 : F) = m147_natF 4 + m147_natF 1 := @m147_natF_add F _ 4 1
      rw [hSplit, neg_add, add_assoc, neg_add_cancel, add_zero]
    rw [hNeg4, mul_neg, ← @m147_natF_mul F _ 100 4]
    have r400 : (m147_natF (100 * 4) : F) = m147_natF 400 := rfl
    rw [r400]
    have hNegDiv : (-(m147_natF 400 : F)) / m147_natF 26 = -(m147_natF 400 / m147_natF 26) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, neg_mul]
    rw [hNegDiv]
    have hSimpFrac : (m147_natF 400 : F) / m147_natF 26 = m147_natF 200 / m147_natF 13 := by
      apply (eq_div_iff_mul_eq (ne_of_gt h13)).mpr
      apply eq_of_mul_right_cancel (ne_of_gt h26)
      calc
        (m147_natF 13 * (m147_natF 400 / m147_natF 26)) * m147_natF 26
          = m147_natF 13 * ((m147_natF 400 / m147_natF 26) * m147_natF 26) := by rw [mul_assoc]
        _ = m147_natF 13 * m147_natF 400 := by rw [div_mul_cancel _ (ne_of_gt h26)]
        _ = m147_natF 200 * m147_natF 26 := by rw [← @m147_natF_mul F _ 13 400, ← @m147_natF_mul F _ 200 26]
    rw [hSimpFrac]

  have hTrapNeg : m147_followerLagZoutRe Ro wt tau_in w_trap < 0 := by
    rw [hTrapVal]
    have hPos : (0 : F) < m147_natF 200 / m147_natF 13 := div_pos h200 h13
    have hStep := OrderedField.add_lt_add_left hPos (-(m147_natF 200 / m147_natF 13))
    rw [add_zero, neg_add_cancel] at hStep
    exact hStep

  have hTrapRegime : (1 : F) < wt * tau_in := by
    dsimp only [wt, tau_in]
    rw [← hNat1, ← @m147_natF_mul F _ 6 1]
    have hSplit : (m147_natF (6 * 1) : F) = m147_natF 1 + m147_natF 5 := @m147_natF_add F _ 1 5
    rw [hSplit]
    apply lt_of_sub_pos
    rw [add_comm (m147_natF 1) (m147_natF 5), add_sub_cancel]
    exact h5

  have hIsoThresh : Ro * (wt * tau_in - 1) ≤ R_iso := by
    dsimp only [Ro, wt, tau_in, R_iso]
    rw [← hNat1, ← @m147_natF_mul F _ 6 1]
    have h6m1 : (m147_natF (6 * 1) : F) - m147_natF 1 = m147_natF 5 := by
      have hSplit : (m147_natF 6 : F) = m147_natF 1 + m147_natF 5 := @m147_natF_add F _ 1 5
      rw [hSplit, add_comm (m147_natF 1) (m147_natF 5), add_sub_cancel]
    rw [h6m1, ← @m147_natF_mul F _ 100 5]
    exact le_refl (m147_natF 500)

  have hCompAll : ∀ w : F, (0 : F) < w → (0 : F) < R_iso + m147_followerLagZoutRe Ro wt tau_in w :=
    fun w hw =>
      (m147_exact_passive_compensation_restores_all_frequency_passivity h100 h1 hw hTrapRegime hIsoThresh).2

  have hGic100 : m147_antoniouGicL (m147_natF 10 : F) (m147_natF 10) (m147_natF 10) (m147_natF 1) (m147_natF 10) =
      (m147_natF 100 : F) := by
    dsimp only [m147_antoniouGicL]
    rw [← @m147_natF_mul F _ 10 10, ← @m147_natF_mul F _ 10 1]
    have r100 : (m147_natF (10 * 10) : F) = m147_natF 100 := rfl
    have r10 : (m147_natF (10 * 1) : F) = m147_natF 10 := rfl
    rw [r100, r10, mul_div_cancel_right _ (ne_of_gt h10)]

  exact ⟨hMilC, hMilR, hBootNeg, hTrapVal, hTrapNeg, hCompAll, hGic100⟩

end M147MillerGICFiniteGBWNegativeResistanceModule


/-!
================================================================================
MODULE M148: EMERGENT N-BIT R-2R LADDER SELF-REPLICATION INDUCTION,
CODE-INVARIANT OUTPUT IMPEDANCE UNDER CMOS SWITCH MATCHING &
THERMOMETER-SEGMENTED MAJOR-CARRY MONOTONICITY
================================================================================
Constructed strictly bottom-up from raw nodal KCL and resistive branch laws over
an arbitrary `OrderedField F` (`Init`-only, zero external imports, zero `simp`,
zero `funext`, zero `propext`, zero `Quot.sound`, zero `Classical.choice`, zero
`sorryAx`, zero custom `axiom`, zero local `OfNat` instances, zero postulated
Thevenin or superposition decrees).
================================================================================
-/

section M148R2RSelfSimilaritySwitchMatchingDNLModule

def m148_natF {F : Type u} [OrderedField F] : Nat → F
  | 0 => 0
  | Nat.succ k => m148_natF k + 1

def m148_pow2 {F : Type u} [OrderedField F] : Nat → F
  | 0 => 1
  | Nat.succ k => 2 * m148_pow2 k

/-- Parallel combination `(Ra * Rb) / (Ra + Rb)` derived from raw nodal KCL. -/
def m148_parR {F : Type u} [OrderedField F] (Ra Rb : F) : F :=
  (Ra * Rb) / (Ra + Rb)

/-- Open-circuit voltage divider `(Rb * Va + Ra * Vb) / (Ra + Rb)` derived from raw nodal KCL. -/
def m148_stageVth {F : Type u} [OrderedField F] (Ra Rb Va Vb : F) : F :=
  (Rb * Va + Ra * Vb) / (Ra + Rb)

/-- Recursive N-stage R-2R ladder Thevenin output resistance starting from `2R = R + R` ground termination. -/
def m148_r2rRth {F : Type u} [OrderedField F] (R : F) : Nat → F
  | 0 => R
  | Nat.succ k => m148_parR (m148_r2rRth R k + R) (2 * R)

/-- Recursive N-stage R-2R ladder open-circuit output voltage for digital bit weights `bits : Nat → F`. -/
def m148_r2rVout {F : Type u} [OrderedField F] (R Vref : F) (bits : Nat → F) : Nat → F
  | 0 => 0
  | Nat.succ k =>
      m148_stageVth (m148_r2rRth R k + R) (2 * R) (m148_r2rVout R Vref bits k) (bits k * Vref)

/-- Binary-weighted digital code numerator `∑_{j < N} bits(j) · 2^j`. -/
def m148_binWeightSum {F : Type u} [OrderedField F] (bits : Nat → F) : Nat → F
  | 0 => 0
  | Nat.succ k => m148_binWeightSum bits k + bits k * m148_pow2 k

/-- Recursive N-stage R-2R ladder Thevenin resistance with matched CMOS switch `R_sw`
    and absorbed horizontal resistance `R_horiz = R + R_sw / 2` (vertical leg `2R + R_sw`). -/
def m148_r2rSwRth {F : Type u} [OrderedField F] (R R_sw : F) : Nat → F
  | 0 => R + R_sw / 2
  | Nat.succ k => m148_parR (m148_r2rSwRth R R_sw k + (R + R_sw / 2)) (2 * R + R_sw)

/-- Recursive N-stage R-2R ladder output voltage with matched CMOS switch `R_sw`
    and absorbed horizontal resistance `R_horiz = R + R_sw / 2`. -/
def m148_r2rSwVout {F : Type u} [OrderedField F] (R R_sw Vref : F) (bits : Nat → F) : Nat → F
  | 0 => 0
  | Nat.succ k =>
      m148_stageVth
        (m148_r2rSwRth R R_sw k + (R + R_sw / 2))
        (2 * R + R_sw)
        (m148_r2rSwVout R R_sw Vref bits k)
        (bits k * Vref)

/-- Cumulative thermometer unary cell sum `∑_{j < m} w(j)`. -/
def m148_thermSum {F : Type u} [OrderedField F] (w : Nat → F) : Nat → F
  | 0 => 0
  | Nat.succ m => m148_thermSum w m + w m

-- ============================================================================
-- PRIVATE PURE-RW ALGEBRAIC HELPERS (ZERO AXIOMS, ZERO SIMP, ZERO PROPEXT)
-- ============================================================================

private theorem m148_div_self {F : Type u} [OrderedField F] {a : F} (ha : a ≠ 0) :
    a / a = 1 := by
  rw [div_eq_mul_inv, mul_inv_cancel ha]

private theorem m148_div_eq_of_mul_eq {F : Type u} [OrderedField F]
    {a b c : F} (hb : b ≠ 0) (h : b * a = c) : c / b = a :=
  ((eq_div_iff_mul_eq hb).mpr h).symm

private theorem m148_mul_div_assoc {F : Type u} [OrderedField F] (a b c : F) :
    a * (b / c) = (a * b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

private theorem m148_div_mul_assoc {F : Type u} [OrderedField F] (a b c : F) :
    (a / b) * c = (a * c) / b := by
  rw [mul_comm (a / b) c, m148_mul_div_assoc, mul_comm c a]

private theorem m148_div_mul_div {F : Type u} [OrderedField F]
    {b d : F} (a c : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  apply (eq_div_iff_mul_eq (mul_ne_zero hb hd)).mpr
  calc
    (b * d) * ((a / b) * (c / d))
      = (b * (a / b)) * (d * (c / d)) := by rw [mul_mul_mul_comm]
    _ = a * c := by rw [mul_div_cancel_left a hb, mul_div_cancel_left c hd]

private theorem m148_cancel_common_left {F : Type u} [OrderedField F]
    {k a b : F} (hk : k ≠ 0) (hb : b ≠ 0) : (k * a) / (k * b) = a / b := by
  apply m148_div_eq_of_mul_eq (mul_ne_zero hk hb)
  calc
    (k * b) * (a / b) = k * (b * (a / b)) := mul_assoc k b (a / b)
    _ = k * a := by rw [mul_div_cancel_left a hb]

private theorem m148_add_div {F : Type u} [OrderedField F] (a b c : F) :
    (a + b) / c = a / c + b / c := by
  rw [div_eq_mul_inv, add_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]

private theorem m148_sub_div {F : Type u} [OrderedField F] (a b c : F) :
    (a - b) / c = a / c - b / c := by
  rw [div_eq_mul_inv, sub_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]

private theorem m148_neg_div {F : Type u} [OrderedField F] (a b : F) :
    (-a) / b = -(a / b) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, neg_mul]

private theorem m148_two_mul {F : Type u} [OrderedField F] (x : F) :
    (2 : F) * x = x + x := by
  show (1 + 1) * x = x + x
  rw [add_mul, one_mul]

private theorem m148_natF_add {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m148_natF (a + b) : F) = m148_natF a + m148_natF b
  | 0 => by
      have h0 : (m148_natF 0 : F) = 0 := rfl
      rw [h0, add_zero]
      exact rfl
  | Nat.succ b => by
      have hs : (m148_natF (a + Nat.succ b) : F) = m148_natF (a + b) + 1 := rfl
      have hsb : (m148_natF (Nat.succ b) : F) = m148_natF b + 1 := rfl
      rw [hs, hsb, m148_natF_add a b, add_assoc]

private theorem m148_natF_mul {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m148_natF (a * b) : F) = m148_natF a * m148_natF b
  | 0 => by
      have h0 : (m148_natF 0 : F) = 0 := rfl
      rw [h0, mul_zero]
      exact rfl
  | Nat.succ b => by
      have hm : (m148_natF (a * Nat.succ b) : F) = m148_natF (a * b + a) := rfl
      have hsb : (m148_natF (Nat.succ b) : F) = m148_natF b + 1 := rfl
      rw [hm, m148_natF_add (a * b) a, m148_natF_mul a b, hsb, mul_add, mul_one]

private theorem m148_natF_succ_pos {F : Type u} [OrderedField F] :
    ∀ (k : Nat), (0 : F) < m148_natF (Nat.succ k)
  | 0 => by
      have h1 : (m148_natF 1 : F) = 0 + 1 := rfl
      rw [h1, zero_add]
      exact OrderedField.zero_lt_one
  | Nat.succ k =>
      add_pos (m148_natF_succ_pos k) OrderedField.zero_lt_one

private theorem m148_pow2_pos {F : Type u} [OrderedField F] :
    ∀ (k : Nat), (0 : F) < m148_pow2 k
  | 0 => OrderedField.zero_lt_one
  | Nat.succ k => OrderedField.mul_pos two_pos (m148_pow2_pos k)

private theorem m148_pow2_ne_zero {F : Type u} [OrderedField F] (k : Nat) :
    (m148_pow2 k : F) ≠ 0 :=
  ne_of_gt (m148_pow2_pos k)

-- ============================================================================
-- THEOREM 1: EMERGENT LADDER STAGE EQUILIBRIUM FROM RAW NODAL KCL
-- ============================================================================
theorem m148_raw_kcl_ladder_stage_equilibrium
    {F : Type u} [OrderedField F]
    {R_left R_leg V_prev V_bit V_node i_left i_leg I_out : F}
    (hRleft : R_left ≠ 0)
    (hRleg : R_leg ≠ 0)
    (hRsum : R_left + R_leg ≠ 0)
    (hOhmLeft : i_left = (V_node - V_prev) / R_left)
    (hOhmLeg : i_leg = (V_node - V_bit) / R_leg)
    (hKCL : (i_left + i_leg) + I_out = 0) :
    V_node = m148_stageVth R_left R_leg V_prev V_bit -
             m148_parR R_left R_leg * I_out ∧
    (I_out = 0 → V_node = m148_stageVth R_left R_leg V_prev V_bit) := by
  have hProdNe : R_left * R_leg ≠ 0 := mul_ne_zero hRleft hRleg
  have hScale : (R_left * R_leg) * ((i_left + i_leg) + I_out) = 0 := by
    rw [hKCL, mul_zero]
  have hTermL : (R_left * R_leg) * ((V_node - V_prev) / R_left) =
      R_leg * V_node - R_leg * V_prev := by
    calc
      (R_left * R_leg) * ((V_node - V_prev) / R_left)
        = R_leg * (R_left * ((V_node - V_prev) / R_left)) := by
            rw [mul_comm R_left R_leg, mul_assoc]
      _ = R_leg * (V_node - V_prev) := by rw [mul_div_cancel_left _ hRleft]
      _ = R_leg * V_node - R_leg * V_prev := mul_sub R_leg V_node V_prev
  have hTermR : (R_left * R_leg) * ((V_node - V_bit) / R_leg) =
      R_left * V_node - R_left * V_bit := by
    calc
      (R_left * R_leg) * ((V_node - V_bit) / R_leg)
        = R_left * (R_leg * ((V_node - V_bit) / R_leg)) := mul_assoc _ _ _
      _ = R_left * (V_node - V_bit) := by rw [mul_div_cancel_left _ hRleg]
      _ = R_left * V_node - R_left * V_bit := mul_sub R_left V_node V_bit
  rw [hOhmLeft, hOhmLeg, mul_add, mul_add, hTermL, hTermR] at hScale
  rw [sub_add_sub_comm, ← add_mul R_leg R_left V_node, add_comm R_leg R_left] at hScale
  have hLinear :
      (R_left + R_leg) * V_node =
      (R_leg * V_prev + R_left * V_bit) - (R_left * R_leg) * I_out := by
    apply add_right_cancel (c := -((R_leg * V_prev + R_left * V_bit) - (R_left * R_leg) * I_out))
    rw [← sub_eq_add_neg ((R_leg * V_prev + R_left * V_bit) - (R_left * R_leg) * I_out) _,
        sub_self]
    rw [sub_eq_add_neg (R_leg * V_prev + R_left * V_bit) ((R_left * R_leg) * I_out),
        neg_add, neg_neg,
        ← add_assoc ((R_left + R_leg) * V_node) (-(R_leg * V_prev + R_left * V_bit)) _,
        ← sub_eq_add_neg]
    exact hScale
  have hVnode :
      V_node = m148_stageVth R_left R_leg V_prev V_bit -
               m148_parR R_left R_leg * I_out := by
    dsimp only [m148_stageVth, m148_parR]
    rw [m148_div_mul_assoc, ← m148_sub_div]
    exact (eq_div_iff_mul_eq hRsum).mpr hLinear
  refine ⟨hVnode, ?_⟩
  intro hI0
  rw [hVnode, hI0, mul_zero, sub_zero]

-- ============================================================================
-- THEOREM 2: SELF-REPLICATING (R + R) || 2R = R & HALF-SUM STAGE INVARIANCE
-- ============================================================================
theorem m148_parallel_two_r_self_replication_step
    {F : Type u} [OrderedField F]
    {R V_prev V_bit V_node i_left i_leg I_out : F}
    (hR : R ≠ 0) :
    m148_parR (R + R) (2 * R) = R ∧
    m148_stageVth (R + R) (2 * R) V_prev V_bit = (V_prev + V_bit) / 2 ∧
    (i_left = (V_node - V_prev) / (R + R) →
     i_leg = (V_node - V_bit) / (2 * R) →
     (i_left + i_leg) + I_out = 0 →
     V_node = (V_prev + V_bit) / 2 - R * I_out) := by
  have h2R_ne : (2 : F) * R ≠ 0 := mul_ne_zero two_ne_zero hR
  have hRR : R + R = 2 * R := (m148_two_mul R).symm
  have hDen4R : (2 : F) * R + 2 * R = (2 * R) * 2 := by
    have hTwo2 : (2 : F) * R + 2 * R = 2 * (2 * R) := (m148_two_mul (2 * R)).symm
    rw [hTwo2, mul_comm 2 (2 * R)]
  have hDenNe : (R + R) + 2 * R ≠ 0 := by
    rw [hRR, hDen4R]
    exact mul_ne_zero h2R_ne two_ne_zero
  have hPar : m148_parR (R + R) (2 * R) = R := by
    dsimp only [m148_parR]
    rw [hRR, hDen4R]
    have hNum : (2 * R) * (2 * R) = (2 * R) * (R * 2) := by
      rw [mul_comm 2 R]
    rw [hNum, m148_cancel_common_left h2R_ne two_ne_zero, mul_div_cancel_right R two_ne_zero]
  have hVth : m148_stageVth (R + R) (2 * R) V_prev V_bit = (V_prev + V_bit) / 2 := by
    dsimp only [m148_stageVth]
    rw [hRR, hDen4R, ← mul_add (2 * R) V_prev V_bit]
    exact m148_cancel_common_left h2R_ne two_ne_zero
  refine ⟨hPar, hVth, ?_⟩
  intro hL hG hK
  have hRR_ne : R + R ≠ 0 := by
    rw [hRR]
    exact h2R_ne
  have hEq := (m148_raw_kcl_ladder_stage_equilibrium hRR_ne h2R_ne hDenNe hL hG hK).1
  rw [hPar, hVth] at hEq
  exact hEq

-- ============================================================================
-- THEOREM 3: N-BIT R-2R EXACT OUTPUT IMPEDANCE & BINARY SUPERPOSITION INDUCTION
-- ============================================================================
theorem m148_n_bit_r2r_exact_output_impedance_and_binary_superposition
    {F : Type u} [OrderedField F]
    {R : F} (Vref : F) (bits a b : Nat → F)
    (hR : R ≠ 0) :
    ∀ (N : Nat),
      m148_r2rRth R N = R ∧
      m148_r2rVout R Vref bits N = Vref * (m148_binWeightSum bits N / m148_pow2 N) ∧
      m148_r2rVout R Vref (fun k => a k + b k) N =
        m148_r2rVout R Vref a N + m148_r2rVout R Vref b N := by
  have hStep := fun (Vp Vb : F) =>
    m148_parallel_two_r_self_replication_step
      (V_prev := Vp) (V_bit := Vb) (V_node := 0) (i_left := 0) (i_leg := 0) (I_out := 0) hR
  have hMain : ∀ (g : Nat → F) (N : Nat),
      m148_r2rRth R N = R ∧
      m148_r2rVout R Vref g N = Vref * (m148_binWeightSum g N / m148_pow2 N) := by
    intro g N
    induction N with
    | zero =>
        refine ⟨rfl, ?_⟩
        dsimp only [m148_r2rVout, m148_binWeightSum, m148_pow2]
        rw [div_eq_mul_inv 0 1, zero_mul, mul_zero]
    | succ k ih =>
        have hRth_next : m148_r2rRth R (Nat.succ k) = R := by
          dsimp only [m148_r2rRth]
          rw [ih.1]
          exact (hStep 0 0).1
        have hV_next :
            m148_r2rVout R Vref g (Nat.succ k) =
            Vref * (m148_binWeightSum g (Nat.succ k) / m148_pow2 (Nat.succ k)) := by
          dsimp only [m148_r2rVout]
          rw [ih.1, (hStep (m148_r2rVout R Vref g k) (g k * Vref)).2.1, ih.2]
          dsimp only [m148_binWeightSum, m148_pow2]
          have hPk_ne : (m148_pow2 k : F) ≠ 0 := m148_pow2_ne_zero k
          have h2Pk_ne : (2 : F) * m148_pow2 k ≠ 0 := mul_ne_zero two_ne_zero hPk_ne
          have hBitRewrite :
              g k * Vref = Vref * ((g k * m148_pow2 k) / m148_pow2 k) := by
            rw [mul_div_cancel_right (g k) hPk_ne, mul_comm Vref (g k)]
          rw [hBitRewrite, ← mul_add Vref _ _, ← m148_add_div]
          rw [m148_mul_div_assoc Vref _ (m148_pow2 k)]
          apply m148_div_eq_of_mul_eq two_ne_zero
          rw [m148_mul_div_assoc Vref _ (2 * m148_pow2 k)]
          apply Eq.symm
          apply m148_div_eq_of_mul_eq hPk_ne
          calc
            m148_pow2 k * (2 * ((Vref * (m148_binWeightSum g k + g k * m148_pow2 k)) /
              (2 * m148_pow2 k)))
              = (2 * m148_pow2 k) * ((Vref * (m148_binWeightSum g k + g k * m148_pow2 k)) /
                  (2 * m148_pow2 k)) := by
                  rw [← mul_assoc (m148_pow2 k) 2 _, mul_comm (m148_pow2 k) 2]
            _ = Vref * (m148_binWeightSum g k + g k * m148_pow2 k) :=
                  mul_div_cancel_left _ h2Pk_ne
        exact ⟨hRth_next, hV_next⟩
  have hSumAdd : ∀ (N : Nat),
      m148_binWeightSum (fun k => a k + b k) N =
      m148_binWeightSum a N + m148_binWeightSum b N := by
    intro N
    induction N with
    | zero =>
        dsimp only [m148_binWeightSum]
        exact (add_zero 0).symm
    | succ k ih =>
        dsimp only [m148_binWeightSum]
        rw [ih, add_mul, add_add_add_comm]
  intro N
  have hB := hMain bits N
  have hAB := (hMain (fun k => a k + b k) N).2
  have hA := (hMain a N).2
  have hBn := (hMain b N).2
  have hLin :
      m148_r2rVout R Vref (fun k => a k + b k) N =
      m148_r2rVout R Vref a N + m148_r2rVout R Vref b N := by
    rw [hAB, hA, hBn, hSumAdd N, m148_add_div, mul_add]
  exact ⟨hB.1, hB.2, hLin⟩

-- ============================================================================
-- THEOREM 4: EXPLICIT 3-BIT R-2R BINARY WEIGHTS (1/2, 1/4, 1/8)
-- ============================================================================
theorem m148_three_bit_explicit_binary_weights
    {F : Type u} [OrderedField F]
    {R : F} (Vref : F) (bits : Nat → F)
    (hR : R ≠ 0) :
    m148_r2rRth R 3 = R ∧
    m148_r2rVout R Vref bits 3 =
      Vref * (((bits 0 + 2 * bits 1) + (m148_natF 4) * bits 2) / m148_natF 8) := by
  have hGen := m148_n_bit_r2r_exact_output_impedance_and_binary_superposition
    Vref bits bits bits hR 3
  refine ⟨hGen.1, ?_⟩
  rw [hGen.2.1]
  have h1 : (m148_natF 1 : F) = 1 := zero_add 1
  have h2 : (m148_natF 2 : F) = 2 := by
    have hr : (m148_natF 2 : F) = m148_natF 1 + 1 := rfl
    rw [hr, h1]
    rfl
  have h4 : (m148_pow2 2 : F) = m148_natF 4 := by
    dsimp only [m148_pow2]
    rw [mul_one, ← h2, ← m148_natF_mul 2 2]
  have h8 : (m148_pow2 3 : F) = m148_natF 8 := by
    have hp3 : (m148_pow2 3 : F) = 2 * m148_pow2 2 := rfl
    rw [hp3, h4, ← h2, ← m148_natF_mul 2 4]
  have hSum :
      m148_binWeightSum bits 3 = (bits 0 + 2 * bits 1) + (m148_natF 4) * bits 2 := by
    have hs3 : m148_binWeightSum bits 3 =
        ((0 + bits 0 * m148_pow2 0) + bits 1 * m148_pow2 1) + bits 2 * m148_pow2 2 := rfl
    have hp0 : (m148_pow2 0 : F) = 1 := rfl
    have hp1 : (m148_pow2 1 : F) = 2 := mul_one 2
    rw [hs3, hp0, hp1, h4, zero_add, mul_one,
        mul_comm (bits 1) 2, mul_comm (bits 2) (m148_natF 4)]
  rw [hSum, h8]

-- ============================================================================
-- THEOREM 5: BINARY-WEIGHTED EXPONENTIAL RESISTOR SPREAD VS R-2R CONSTANT TWO
-- ============================================================================
theorem m148_binary_weighted_exponential_spread_vs_r2r_constant_two
    {F : Type u} [OrderedField F]
    {R : F} (hR_pos : (0 : F) < R) :
    (2 * R) / R = 2 ∧
    (∀ k : Nat, (2 : F) < m148_pow2 (k + 2)) ∧
    (∀ M : Nat, (m148_natF M : F) < m148_pow2 M) := by
  have hR_ne : R ≠ 0 := ne_of_gt hR_pos
  have hConst2 : (2 * R) / R = 2 := mul_div_cancel_right 2 hR_ne
  have hGt2 : ∀ k : Nat, (2 : F) < m148_pow2 (k + 2) := by
    intro k
    induction k with
    | zero =>
        have hp2 : (m148_pow2 2 : F) = 2 + 2 := by
          dsimp only [m148_pow2]
          rw [mul_one, m148_two_mul]
        rw [hp2]
        apply lt_of_sub_pos
        rw [add_sub_cancel]
        exact two_pos
    | succ m ih =>
        have hNext : (m148_pow2 (Nat.succ m + 2) : F) =
            (m148_pow2 (m + 2) : F) + m148_pow2 (m + 2) :=
          m148_two_mul (m148_pow2 (m + 2) : F)
        rw [hNext]
        have hStep : (m148_pow2 (m + 2) : F) < (m148_pow2 (m + 2) : F) + m148_pow2 (m + 2) := by
          apply lt_of_sub_pos
          rw [add_sub_cancel]
          exact m148_pow2_pos (m + 2)
        exact OrderedField.lt_trans ih hStep
  have hExp : ∀ M : Nat, (m148_natF M : F) < m148_pow2 M := by
    intro M
    induction M with
    | zero =>
        dsimp only [m148_natF, m148_pow2]
        exact OrderedField.zero_lt_one
    | succ m ih =>
        have hNatS : (m148_natF (Nat.succ m) : F) = (m148_natF m : F) + 1 := rfl
        have hPowS : (m148_pow2 (Nat.succ m) : F) = (m148_pow2 m : F) + m148_pow2 m :=
          m148_two_mul (m148_pow2 m : F)
        rw [hNatS, hPowS]
        have h1_le_pow : ∀ j : Nat, (1 : F) ≤ m148_pow2 j := by
          intro j
          induction j with
          | zero => exact le_refl 1
          | succ r ihr =>
              have hPr : (m148_pow2 (Nat.succ r) : F) = (m148_pow2 r : F) + m148_pow2 r :=
                m148_two_mul (m148_pow2 r : F)
              rw [hPr]
              have hGrow : (m148_pow2 r : F) < (m148_pow2 r : F) + m148_pow2 r := by
                apply lt_of_sub_pos
                rw [add_sub_cancel]
                exact m148_pow2_pos r
              exact hyst_le_trans ihr (le_of_lt hGrow)
        have hA : (m148_natF m : F) + 1 < (m148_pow2 m : F) + 1 := by
          apply lt_of_sub_pos
          have hSub : ((m148_pow2 m : F) + 1) - ((m148_natF m : F) + 1) =
              (m148_pow2 m : F) - m148_natF m := by
            rw [sub_eq_add_neg, neg_add, add_add_add_comm, add_neg_cancel, add_zero, ← sub_eq_add_neg]
          rw [hSub]
          exact sub_pos_of_lt ih
        cases (le_iff_lt_or_eq (1 : F) (m148_pow2 m : F)).mp (h1_le_pow m) with
        | inr hEq1 =>
            have hA' := hA
            rw [← hEq1] at hA' ⊢
            exact hA'
        | inl hLt1 =>
            have hB : (m148_pow2 m : F) + 1 < (m148_pow2 m : F) + m148_pow2 m := by
              apply lt_of_sub_pos
              have hSub2 : ((m148_pow2 m : F) + m148_pow2 m) - ((m148_pow2 m : F) + 1) =
                  (m148_pow2 m : F) - 1 := by
                rw [sub_eq_add_neg, neg_add, add_add_add_comm, add_neg_cancel, zero_add, ← sub_eq_add_neg]
              rw [hSub2]
              exact sub_pos_of_lt hLt1
            exact OrderedField.lt_trans hA hB
  exact ⟨hConst2, hGt2, hExp⟩

-- ============================================================================
-- THEOREM 6: ASYMMETRIC PMOS/NMOS SWITCH RESISTANCE CODE-DEPENDENT CORRUPTION
-- ============================================================================
theorem m148_asymmetric_pmos_nmos_switch_resistance_code_dependent_corruption
    {F : Type u} [OrderedField F]
    {R R_left RonH RonL Vref : F}
    (hR_pos : (0 : F) < R)
    (hRleft_pos : (0 : F) < R_left)
    (hRonH_nn : (0 : F) ≤ RonH)
    (hRonL_nn : (0 : F) ≤ RonL) :
    let RlegH := 2 * R + RonH
    let RlegL := 2 * R + RonL
    let Rth1 := m148_parR R_left RlegH
    let Rth0 := m148_parR R_left RlegL
    -- (1) Exact stage output impedance mismatch formula & non-zero code dependence iff RonH != RonL
    Rth1 - Rth0 =
      (sq R_left * (RonH - RonL)) / ((R_left + RlegH) * (R_left + RlegL)) ∧
    (RonH ≠ RonL → Rth1 ≠ Rth0) ∧
    -- (2) Under RonL < RonH and Vref > 0, 2-stage open-circuit binary superposition fails strictly!
    (RonL < RonH → (0 : F) < Vref →
      let V00 : F := 0
      let V01 : F := m148_stageVth (Rth0 + R) RlegH 0 Vref
      let Vth1_lsb : F := m148_stageVth R_left RlegH 0 Vref
      let V10 : F := m148_stageVth (Rth1 + R) RlegL Vth1_lsb 0
      let V11 : F := m148_stageVth (Rth1 + R) RlegH Vth1_lsb Vref
      V10 + V01 < V11 + V00) := by
  let RlegH : F := 2 * R + RonH
  let RlegL : F := 2 * R + RonL
  have h2R_pos : (0 : F) < 2 * R := OrderedField.mul_pos two_pos hR_pos
  have hLegH_pos : (0 : F) < RlegH := add_pos_of_pos_of_nonneg h2R_pos hRonH_nn
  have hLegL_pos : (0 : F) < RlegL := add_pos_of_pos_of_nonneg h2R_pos hRonL_nn
  have hDenH_pos : (0 : F) < R_left + RlegH := add_pos hRleft_pos hLegH_pos
  have hDenL_pos : (0 : F) < R_left + RlegL := add_pos hRleft_pos hLegL_pos
  have hDenH_ne : R_left + RlegH ≠ 0 := ne_of_gt hDenH_pos
  have hDenL_ne : R_left + RlegL ≠ 0 := ne_of_gt hDenL_pos
  have hProdDen_pos : (0 : F) < (R_left + RlegH) * (R_left + RlegL) :=
    OrderedField.mul_pos hDenH_pos hDenL_pos
  have hProdDen_ne : (R_left + RlegH) * (R_left + RlegL) ≠ 0 := ne_of_gt hProdDen_pos
  have hDiffId :
      m148_parR R_left RlegH - m148_parR R_left RlegL =
      (sq R_left * (RonH - RonL)) / ((R_left + RlegH) * (R_left + RlegL)) := by
    dsimp only [m148_parR]
    apply (eq_div_iff_mul_eq hProdDen_ne).mpr
    rw [mul_sub]
    have hT1 :
        ((R_left + RlegH) * (R_left + RlegL)) * ((R_left * RlegH) / (R_left + RlegH)) =
        (R_left * RlegH) * (R_left + RlegL) := by
      rw [mul_comm (R_left + RlegH) (R_left + RlegL), mul_assoc,
          mul_div_cancel_left _ hDenH_ne, mul_comm]
    have hT2 :
        ((R_left + RlegH) * (R_left + RlegL)) * ((R_left * RlegL) / (R_left + RlegL)) =
        (R_left * RlegL) * (R_left + RlegH) := by
      rw [mul_assoc, mul_div_cancel_left _ hDenL_ne, mul_comm]
    rw [hT1, hT2]
    have hCancelCross :
        (R_left * RlegH) * (R_left + RlegL) - (R_left * RlegL) * (R_left + RlegH) =
        sq R_left * (RlegH - RlegL) := by
      rw [mul_add (R_left * RlegH) R_left RlegL, mul_add (R_left * RlegL) R_left RlegH]
      have c1 : (R_left * RlegH) * R_left = sq R_left * RlegH := by
        dsimp only [sq]
        rw [mul_assoc, mul_comm RlegH R_left, ← mul_assoc]
      have c2 : (R_left * RlegL) * R_left = sq R_left * RlegL := by
        dsimp only [sq]
        rw [mul_assoc, mul_comm RlegL R_left, ← mul_assoc]
      have c3 : (R_left * RlegL) * RlegH = (R_left * RlegH) * RlegL := by
        rw [mul_assoc, mul_comm RlegL RlegH, ← mul_assoc]
      rw [c1, c2, c3]
      rw [sub_eq_add_neg, neg_add,
          add_add_add_comm (sq R_left * RlegH) ((R_left * RlegH) * RlegL) _ _,
          add_neg_cancel, add_zero, ← sub_eq_add_neg, ← mul_sub]
    rw [hCancelCross]
    have hLegSub : RlegH - RlegL = RonH - RonL := by
      dsimp only [RlegH, RlegL]
      rw [sub_eq_add_neg, neg_add, add_add_add_comm (2 * R) RonH (-(2 * R)) (-RonL),
          add_neg_cancel, zero_add, ← sub_eq_add_neg]
    rw [hLegSub]
  have hNe : RonH ≠ RonL → m148_parR R_left RlegH ≠ m148_parR R_left RlegL := by
    intro hRonNe hEq
    have hZero : m148_parR R_left RlegH - m148_parR R_left RlegL = 0 := by
      rw [hEq, sub_self]
    rw [hDiffId] at hZero
    have hNum0 : (sq R_left * (RonH - RonL)) = 0 := by
      calc
        sq R_left * (RonH - RonL)
          = ((sq R_left * (RonH - RonL)) / ((R_left + RlegH) * (R_left + RlegL))) *
              ((R_left + RlegH) * (R_left + RlegL)) :=
            (div_mul_cancel _ hProdDen_ne).symm
        _ = 0 := by rw [hZero, zero_mul]
    have hSqPos : (0 : F) < sq R_left := sq_pos_of_ne_zero (ne_of_gt hRleft_pos)
    have hDiffNe : RonH - RonL ≠ 0 := fun h0 => hRonNe (sub_eq_zero_iff.mp h0)
    exact mul_ne_zero (ne_of_gt hSqPos) hDiffNe hNum0
  refine ⟨hDiffId, hNe, ?_⟩
  intro hLtRon hVref_pos
  let Rth1 : F := m148_parR R_left RlegH
  let Rth0 : F := m148_parR R_left RlegL
  let A1 : F := Rth1 + R
  let A0 : F := Rth0 + R
  have hRonDiff_pos : (0 : F) < RonH - RonL := sub_pos_of_lt hLtRon
  have hRth_diff_pos : (0 : F) < Rth1 - Rth0 := by
    dsimp only [Rth1, Rth0]
    rw [hDiffId]
    exact div_pos
      (OrderedField.mul_pos (sq_pos_of_ne_zero (ne_of_gt hRleft_pos)) hRonDiff_pos)
      hProdDen_pos
  have hRth0_pos : (0 : F) < Rth0 :=
    div_pos (OrderedField.mul_pos hRleft_pos hLegL_pos) hDenL_pos
  have hRth1_pos : (0 : F) < Rth1 :=
    div_pos (OrderedField.mul_pos hRleft_pos hLegH_pos) hDenH_pos
  have hA0_pos : (0 : F) < A0 := add_pos hRth0_pos hR_pos
  have hA1_pos : (0 : F) < A1 := add_pos hRth1_pos hR_pos
  have hA1_gt_A0 : A0 < A1 := by
    apply lt_of_sub_pos
    dsimp only [A1, A0]
    rw [sub_eq_add_neg, neg_add, add_add_add_comm, add_neg_cancel, add_zero, ← sub_eq_add_neg]
    exact hRth_diff_pos
  -- Helper: x / (x + C) is strictly increasing in x when C > 0 and x + C > 0!
  have hFracMono : ∀ {x y C : F},
      (0 : F) < C → (0 : F) < x + C → (0 : F) < y + C → x < y →
      x / (x + C) < y / (y + C) := by
    intro x y C hC hxC hyC hxy
    apply lt_of_sub_pos
    have hxC_ne : x + C ≠ 0 := ne_of_gt hxC
    have hyC_ne : y + C ≠ 0 := ne_of_gt hyC
    have hDiffFrac : y / (y + C) - x / (x + C) =
        (C * (y - x)) / ((y + C) * (x + C)) := by
      apply (eq_div_iff_mul_eq (mul_ne_zero hyC_ne hxC_ne)).mpr
      rw [mul_sub]
      have t1 : ((y + C) * (x + C)) * (y / (y + C)) = y * (x + C) := by
        rw [mul_comm (y + C) (x + C), mul_assoc, mul_div_cancel_left y hyC_ne, mul_comm]
      have t2 : ((y + C) * (x + C)) * (x / (x + C)) = x * (y + C) := by
        rw [mul_assoc, mul_div_cancel_left x hxC_ne, mul_comm]
      rw [t1, t2, mul_add, mul_add, mul_comm x y]
      rw [sub_eq_add_neg, neg_add,
          add_add_add_comm (y * x) (y * C) (-(y * x)) (-(x * C)),
          add_neg_cancel, zero_add, ← sub_eq_add_neg,
          mul_comm y C, mul_comm x C, ← mul_sub]
    rw [hDiffFrac]
    exact div_pos (OrderedField.mul_pos hC (sub_pos_of_lt hxy)) (OrderedField.mul_pos hyC hxC)
  let Vth1_lsb : F := m148_stageVth R_left RlegH 0 Vref
  have hVlsb_pos : (0 : F) < Vth1_lsb := by
    dsimp only [Vth1_lsb, m148_stageVth]
    rw [mul_zero, zero_add]
    exact div_pos (OrderedField.mul_pos hRleft_pos hVref_pos) hDenH_pos
  -- V11 = (RlegH * Vth1_lsb + A1 * Vref) / (A1 + RlegH)
  --     = (RlegH / (RlegH + A1)) * Vth1_lsb + (A1 / (A1 + RlegH)) * Vref
  -- V10 = (RlegL / (RlegL + A1)) * Vth1_lsb
  -- V01 = (A0 / (A0 + RlegH)) * Vref, V00 = 0
  have hV01_eq : m148_stageVth A0 RlegH 0 Vref = (A0 / (A0 + RlegH)) * Vref := by
    dsimp only [m148_stageVth]
    rw [mul_zero, zero_add, m148_div_mul_assoc]
  have hV10_eq : m148_stageVth A1 RlegL Vth1_lsb 0 = (RlegL / (RlegL + A1)) * Vth1_lsb := by
    dsimp only [m148_stageVth]
    rw [mul_zero, add_zero, add_comm A1 RlegL, m148_div_mul_assoc]
  have hV11_eq : m148_stageVth A1 RlegH Vth1_lsb Vref =
      (RlegH / (RlegH + A1)) * Vth1_lsb + (A1 / (A1 + RlegH)) * Vref := by
    dsimp only [m148_stageVth]
    rw [m148_add_div, m148_div_mul_assoc, m148_div_mul_assoc]
    rw [add_comm RlegH A1]
  dsimp only
  change m148_stageVth A1 RlegL Vth1_lsb 0 + m148_stageVth A0 RlegH 0 Vref <
         m148_stageVth A1 RlegH Vth1_lsb Vref + 0
  rw [add_zero, hV01_eq, hV10_eq, hV11_eq]
  have hLegL_lt_H : RlegL < RlegH := by
    apply lt_of_sub_pos
    have hSub : RlegH - RlegL = RonH - RonL := by
      dsimp only [RlegH, RlegL]
      rw [sub_eq_add_neg, neg_add, add_add_add_comm (2 * R) RonH (-(2 * R)) (-RonL),
          add_neg_cancel, zero_add, ← sub_eq_add_neg]
    rw [hSub]
    exact hRonDiff_pos
  have hPart1Lt : (RlegL / (RlegL + A1)) * Vth1_lsb < (RlegH / (RlegH + A1)) * Vth1_lsb :=
    mul_lt_mul_of_pos_right
      (hFracMono hA1_pos (add_pos hLegL_pos hA1_pos) (add_pos hLegH_pos hA1_pos) hLegL_lt_H)
      hVlsb_pos
  have hPart2Lt : (A0 / (A0 + RlegH)) * Vref < (A1 / (A1 + RlegH)) * Vref :=
    mul_lt_mul_of_pos_right
      (hFracMono hLegH_pos (add_pos hA0_pos hLegH_pos) (add_pos hA1_pos hLegH_pos) hA1_gt_A0)
      hVref_pos
  apply lt_of_sub_pos
  rw [sub_eq_add_neg, neg_add, add_add_add_comm, ← sub_eq_add_neg, ← sub_eq_add_neg]
  exact add_pos (sub_pos_of_lt hPart1Lt) (sub_pos_of_lt hPart2Lt)

-- ============================================================================
-- THEOREM 7: MATCHED CMOS SWITCH ABSORPTION EXACT INVARIANCE (R_horiz = R + R_sw/2)
-- ============================================================================
theorem m148_matched_cmos_switch_absorption_exact_invariance
    {F : Type u} [OrderedField F]
    {R R_sw : F} (Vref : F) (bits : Nat → F)
    (hR_pos : (0 : F) < R)
    (hRsw_nn : (0 : F) ≤ R_sw) :
    ∀ (N : Nat),
      m148_r2rSwRth R R_sw N = R + R_sw / 2 ∧
      m148_r2rSwVout R R_sw Vref bits N = Vref * (m148_binWeightSum bits N / m148_pow2 N) ∧
      m148_r2rSwVout R R_sw Vref bits N = m148_r2rVout R Vref bits N := by
  let Reff : F := R + R_sw / 2
  have hHalf_nn : (0 : F) ≤ R_sw / 2 := by
    rw [div_eq_mul_inv]
    exact mul_nonneg hRsw_nn (le_of_lt (inv_pos two_pos))
  have hReff_pos : (0 : F) < Reff := add_pos_of_pos_of_nonneg hR_pos hHalf_nn
  have hReff_ne : Reff ≠ 0 := ne_of_gt hReff_pos
  have hR_ne : R ≠ 0 := ne_of_gt hR_pos
  have hLegEq : (2 : F) * R + R_sw = 2 * Reff := by
    dsimp only [Reff]
    rw [mul_add, mul_div_cancel_left R_sw two_ne_zero]
  have hIso : ∀ (N : Nat),
      m148_r2rSwRth R R_sw N = m148_r2rRth Reff N ∧
      m148_r2rSwVout R R_sw Vref bits N = m148_r2rVout Reff Vref bits N := by
    intro N
    induction N with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
        refine ⟨?_, ?_⟩
        · dsimp only [m148_r2rSwRth, m148_r2rRth]
          rw [ih.1, hLegEq]
        · dsimp only [m148_r2rSwVout, m148_r2rVout]
          rw [ih.1, ih.2, hLegEq]
  intro N
  have hEqN := hIso N
  have hEffGen := m148_n_bit_r2r_exact_output_impedance_and_binary_superposition
    Vref bits bits bits hReff_ne N
  have hIdealGen := m148_n_bit_r2r_exact_output_impedance_and_binary_superposition
    Vref bits bits bits hR_ne N
  have hRthEq : m148_r2rSwRth R R_sw N = R + R_sw / 2 := by
    rw [hEqN.1, hEffGen.1]
  have hVoutFormula :
      m148_r2rSwVout R R_sw Vref bits N = Vref * (m148_binWeightSum bits N / m148_pow2 N) := by
    rw [hEqN.2, hEffGen.2.1]
  have hVoutIdeal :
      m148_r2rSwVout R R_sw Vref bits N = m148_r2rVout R Vref bits N := by
    rw [hVoutFormula, hIdealGen.2.1]
  exact ⟨hRthEq, hVoutFormula, hVoutIdeal⟩

-- ============================================================================
-- THEOREM 8: EXTERNAL RESISTIVE LOAD ATTENUATION CODE-INVARIANCE VS CORRUPTION
-- ============================================================================
theorem m148_loaded_r2r_attenuation_factor_code_invariance
    {F : Type u} [OrderedField F]
    {R R_sw R_load Rth1 Rth0 : F}
    (Vref : F) (bits : Nat → F) (N : Nat)
    (hR_pos : (0 : F) < R)
    (hRsw_nn : (0 : F) ≤ R_sw)
    (hRload_pos : (0 : F) < R_load)
    (hRth1_pos : (0 : F) < Rth1)
    (hRth0_pos : (0 : F) < Rth0) :
    let Reff := R + R_sw / 2
    -- (1) Under matched CMOS switch absorption, loaded output V_load across R_load
    --     scales by a SINGLE code-independent gain factor R_load / (R_load + Reff)!
    (∀ (V_load I_load : F),
      V_load = m148_r2rSwVout R R_sw Vref bits N - m148_r2rSwRth R R_sw N * I_load →
      V_load = R_load * I_load →
      V_load = (R_load / (R_load + Reff)) * (Vref * (m148_binWeightSum bits N / m148_pow2 N))) ∧
    -- (2) Conversely, whenever Rth1 != Rth0, the loaded gain factor varies across codes!
    (Rth1 ≠ Rth0 → R_load / (R_load + Rth1) ≠ R_load / (R_load + Rth0)) := by
  let Reff : F := R + R_sw / 2
  have hHalf_nn : (0 : F) ≤ R_sw / 2 := by
    rw [div_eq_mul_inv]
    exact mul_nonneg hRsw_nn (le_of_lt (inv_pos two_pos))
  have hReff_pos : (0 : F) < Reff := add_pos_of_pos_of_nonneg hR_pos hHalf_nn
  have hSumEff_ne : R_load + Reff ≠ 0 := ne_of_gt (add_pos hRload_pos hReff_pos)
  have hRload_ne : R_load ≠ 0 := ne_of_gt hRload_pos
  refine ⟨?_, ?_⟩
  · intro V_load I_load hThev hLoad
    have hSw := m148_matched_cmos_switch_absorption_exact_invariance Vref bits hR_pos hRsw_nn N
    rw [hSw.1, hSw.2.1] at hThev
    have hI : I_load = V_load / R_load := (eq_div_iff_mul_eq hRload_ne).mpr hLoad.symm
    rw [hI] at hThev
    have hSolve : (R_load + Reff) * V_load =
        R_load * (Vref * (m148_binWeightSum bits N / m148_pow2 N)) := by
      calc
        (R_load + Reff) * V_load
          = R_load * V_load + R_load * (Reff * (V_load / R_load)) := by
              rw [add_mul]
              have hMid : Reff * V_load = R_load * (Reff * (V_load / R_load)) := by
                rw [← mul_assoc R_load Reff _, mul_comm R_load Reff,
                    mul_assoc Reff R_load _, mul_div_cancel_left V_load hRload_ne]
              rw [hMid]
        _ = R_load * (V_load + Reff * (V_load / R_load)) := (mul_add _ _ _).symm
        _ = R_load * (Vref * (m148_binWeightSum bits N / m148_pow2 N)) := by
              have hSumV : V_load + Reff * (V_load / R_load) =
                  Vref * (m148_binWeightSum bits N / m148_pow2 N) := by
                calc
                  V_load + Reff * (V_load / R_load)
                    = ((Vref * (m148_binWeightSum bits N / m148_pow2 N)) -
                        Reff * (V_load / R_load)) + Reff * (V_load / R_load) := by
                        rw [← hThev]
                  _ = Vref * (m148_binWeightSum bits N / m148_pow2 N) := sub_add_cancel _ _
              rw [hSumV]
    rw [m148_div_mul_assoc]
    exact (eq_div_iff_mul_eq hSumEff_ne).mpr hSolve
  · intro hNe hEqGain
    have hS1_ne : R_load + Rth1 ≠ 0 := ne_of_gt (add_pos hRload_pos hRth1_pos)
    have hS0_ne : R_load + Rth0 ≠ 0 := ne_of_gt (add_pos hRload_pos hRth0_pos)
    have hCross : R_load * (R_load + Rth0) = R_load * (R_load + Rth1) := by
      calc
        R_load * (R_load + Rth0)
          = ((R_load / (R_load + Rth1)) * (R_load + Rth1)) * (R_load + Rth0) := by
              rw [div_mul_cancel R_load hS1_ne]
        _ = ((R_load / (R_load + Rth0)) * (R_load + Rth0)) * (R_load + Rth1) := by
              rw [hEqGain, mul_assoc, mul_comm (R_load + Rth1) (R_load + Rth0), ← mul_assoc]
        _ = R_load * (R_load + Rth1) := by rw [div_mul_cancel R_load hS0_ne]
    have hSumEq : R_load + Rth0 = R_load + Rth1 :=
      eq_of_mul_right_cancel hRload_ne
        (by rw [mul_comm (R_load + Rth0) R_load, hCross, mul_comm R_load (R_load + Rth1)])
    exact hNe (add_left_cancel hSumEq).symm

-- ============================================================================
-- THEOREM 9: MAJOR-CARRY MIDSCALE WORST-CASE DNL & MONOTONICITY THRESHOLD IFF
-- ============================================================================
theorem m148_major_carry_midscale_worst_case_dnl_and_monotonicity_iff
    {F : Type u} [OrderedField F]
    {L dLSB eps : F}
    (hL_pos : (0 : F) < L)
    (hdLSB_pos : (0 : F) < dLSB) :
    let V_pre  := (L - 1) * dLSB
    let V_post := (L * (1 + eps)) * dLSB
    let DNL_mid := (V_post - V_pre) / dLSB - 1
    V_post - V_pre = (1 + L * eps) * dLSB ∧
    DNL_mid = L * eps ∧
    (V_pre < V_post ↔ -(1 / L) < eps) := by
  let V_pre : F := (L - 1) * dLSB
  let V_post : F := (L * (1 + eps)) * dLSB
  have hL_ne : L ≠ 0 := ne_of_gt hL_pos
  have hd_ne : dLSB ≠ 0 := ne_of_gt hdLSB_pos
  have hStep : V_post - V_pre = (1 + L * eps) * dLSB := by
    dsimp only [V_post, V_pre]
    rw [← sub_mul]
    have hInner : L * (1 + eps) - (L - 1) = 1 + L * eps := by
      rw [mul_add, mul_one, sub_eq_add_neg (L + L * eps) (L - 1),
          neg_sub, sub_eq_add_neg (1 : F) L,
          add_comm (L + L * eps) (1 + -L),
          add_assoc 1 (-L) (L + L * eps),
          ← add_assoc (-L) L (L * eps),
          neg_add_cancel, zero_add]
    rw [hInner]
  have hDNL : (V_post - V_pre) / dLSB - 1 = L * eps := by
    rw [hStep, mul_div_cancel_right (1 + L * eps) hd_ne,
        add_comm 1 (L * eps), add_sub_cancel]
  have hMonoIff : V_pre < V_post ↔ -(1 / L) < eps := by
    constructor
    · intro hLt
      have hDiffPos : (0 : F) < (1 + L * eps) * dLSB := by
        rw [← hStep]
        exact sub_pos_of_lt hLt
      have h1p_pos : (0 : F) < (1 + L * eps) * (dLSB * inv dLSB) := by
        rw [← mul_assoc]
        exact OrderedField.mul_pos hDiffPos (inv_pos hdLSB_pos)
      rw [mul_inv_cancel hd_ne, mul_one] at h1p_pos
      have hDivL : (0 : F) < (1 + L * eps) / L := div_pos h1p_pos hL_pos
      have hSplit : (1 + L * eps) / L = eps - (-(1 / L)) := by
        rw [m148_add_div, mul_comm L eps, mul_div_cancel_right eps hL_ne,
            add_comm (1 / L) eps, sub_eq_add_neg, neg_neg]
      rw [hSplit] at hDivL
      exact lt_of_sub_pos hDivL
    · intro hEpsGt
      apply lt_of_sub_pos
      rw [hStep]
      have hSubPos : (0 : F) < eps - (-(1 / L)) := sub_pos_of_lt hEpsGt
      rw [sub_eq_add_neg, neg_neg] at hSubPos
      have hMulL : (0 : F) < L * (eps + 1 / L) := OrderedField.mul_pos hL_pos hSubPos
      rw [mul_add, mul_div_cancel_left 1 hL_ne, add_comm (L * eps) 1] at hMulL
      exact OrderedField.mul_pos hMulL hdLSB_pos
  exact ⟨hStep, hDNL, hMonoIff⟩

-- ============================================================================
-- THEOREM 10: MICROSCOPIC R-2R MSB LEG TOLERANCE EXACT MONOTONICITY THRESHOLD
-- ============================================================================
theorem m148_r2r_msb_resistor_mismatch_exact_monotonicity_threshold
    {F : Type u} [OrderedField F]
    {R L eta Vref : F}
    (hR_pos : (0 : F) < R)
    (hL_gt1 : (1 : F) < L)
    (h2pEta_pos : (0 : F) < 2 + eta)
    (hVref_pos : (0 : F) < Vref) :
    let R_left := R + R
    let R_msb  := (2 * R) * (1 + eta)
    let V_prev_pre := ((L - 1) / L) * Vref
    let V_pre  := m148_stageVth R_left R_msb V_prev_pre 0
    let V_post := m148_stageVth R_left R_msb 0 Vref
    V_post - V_pre = ((1 - (L - 1) * eta) / ((2 + eta) * L)) * Vref ∧
    (V_pre < V_post ↔ eta < 1 / (L - 1)) := by
  let R_left : F := R + R
  let R_msb : F := (2 * R) * (1 + eta)
  let V_prev_pre : F := ((L - 1) / L) * Vref
  let V_pre : F := m148_stageVth R_left R_msb V_prev_pre 0
  let V_post : F := m148_stageVth R_left R_msb 0 Vref
  have h2R_ne : (2 : F) * R ≠ 0 := ne_of_gt (OrderedField.mul_pos two_pos hR_pos)
  have hL_pos : (0 : F) < L := OrderedField.lt_trans OrderedField.zero_lt_one hL_gt1
  have hL_ne : L ≠ 0 := ne_of_gt hL_pos
  have hLm1_pos : (0 : F) < L - 1 := sub_pos_of_lt hL_gt1
  have hLm1_ne : L - 1 ≠ 0 := ne_of_gt hLm1_pos
  have h2p_ne : (2 : F) + eta ≠ 0 := ne_of_gt h2pEta_pos
  have hRR : R_left = 2 * R := (m148_two_mul R).symm
  have hDenFact : R_left + R_msb = (2 * R) * (2 + eta) := by
    dsimp only [R_msb]
    rw [hRR]
    calc
      (2 * R) + (2 * R) * (1 + eta)
        = (2 * R) * 1 + (2 * R) * (1 + eta) := by rw [mul_one]
      _ = (2 * R) * (1 + (1 + eta)) := (mul_add _ _ _).symm
      _ = (2 * R) * (2 + eta) := by
            have h11 : (1 : F) + (1 + eta) = 2 + eta := by
              rw [← add_assoc]
              rfl
            rw [h11]
  have hVpost_eq : V_post = (1 / (2 + eta)) * Vref := by
    dsimp only [V_post, m148_stageVth]
    rw [mul_zero, zero_add, hDenFact, hRR]
    have hNum : (2 * R) * Vref = (2 * R) * (1 * Vref) := by rw [one_mul]
    rw [hNum, m148_cancel_common_left h2R_ne h2p_ne, ← m148_div_mul_assoc]
  have hVpre_eq : V_pre = (((1 + eta) * (L - 1)) / ((2 + eta) * L)) * Vref := by
    dsimp only [V_pre, m148_stageVth, V_prev_pre, R_msb]
    rw [mul_zero, add_zero, hDenFact]
    have hNum : ((2 * R) * (1 + eta)) * (((L - 1) / L) * Vref) =
        (2 * R) * ((1 + eta) * (((L - 1) / L) * Vref)) := mul_assoc _ _ _
    rw [hNum, m148_cancel_common_left h2R_ne h2p_ne]
    rw [← mul_assoc (1 + eta) ((L - 1) / L) Vref,
        m148_mul_div_assoc (1 + eta) (L - 1) L,
        ← m148_div_mul_assoc]
    have hDivDiv : (((1 + eta) * (L - 1)) / L) / (2 + eta) =
        ((1 + eta) * (L - 1)) / ((2 + eta) * L) := by
      apply m148_div_eq_of_mul_eq h2p_ne
      apply Eq.symm
      apply m148_div_eq_of_mul_eq hL_ne
      rw [← mul_assoc L (2 + eta) _, mul_comm L (2 + eta),
          mul_div_cancel_left _ (mul_ne_zero h2p_ne hL_ne)]
    rw [hDivDiv]
  have hDiff : V_post - V_pre = ((1 - (L - 1) * eta) / ((2 + eta) * L)) * Vref := by
    rw [hVpost_eq, hVpre_eq, ← sub_mul]
    have hExpand1 : (1 : F) / (2 + eta) = L / ((2 + eta) * L) := by
      apply Eq.symm
      have hNumL : L = L * 1 := (mul_one L).symm
      have hDenL : (2 + eta) * L = L * (2 + eta) := mul_comm _ _
      rw [hDenL]
      calc
        L / (L * (2 + eta)) = (L * 1) / (L * (2 + eta)) := by
          exact congrArg (fun x => x / (L * (2 + eta))) hNumL
        _ = 1 / (2 + eta) := m148_cancel_common_left hL_ne h2p_ne
    rw [hExpand1, ← m148_sub_div]
    have hTop : L - (1 + eta) * (L - 1) = 1 - (L - 1) * eta := by
      rw [add_mul 1 eta (L - 1), one_mul, mul_comm eta (L - 1)]
      rw [sub_eq_add_neg L ((L - 1) + (L - 1) * eta), neg_add,
          ← add_assoc L (-(L - 1)) (-((L - 1) * eta)),
          ← sub_eq_add_neg L (L - 1)]
      have hLsub : L - (L - 1) = 1 := by
        rw [sub_eq_add_neg L (L - 1), neg_sub, sub_eq_add_neg 1 L,
            add_comm 1 (-L), ← add_assoc L (-L) 1,
            add_neg_cancel, zero_add]
      rw [hLsub, ← sub_eq_add_neg]
    rw [hTop]
  have hDenPos : (0 : F) < (2 + eta) * L := OrderedField.mul_pos h2pEta_pos hL_pos
  have hIff : V_pre < V_post ↔ eta < 1 / (L - 1) := by
    constructor
    · intro hLt
      have hPos : (0 : F) < ((1 - (L - 1) * eta) / ((2 + eta) * L)) * Vref := by
        rw [← hDiff]
        exact sub_pos_of_lt hLt
      have hPos2 : (0 : F) < (((1 - (L - 1) * eta) / ((2 + eta) * L)) * Vref) * inv Vref :=
        OrderedField.mul_pos hPos (inv_pos hVref_pos)
      rw [mul_assoc, mul_inv_cancel (ne_of_gt hVref_pos), mul_one] at hPos2
      have hPos3 : (0 : F) < ((1 - (L - 1) * eta) / ((2 + eta) * L)) * ((2 + eta) * L) :=
        OrderedField.mul_pos hPos2 hDenPos
      rw [div_mul_cancel _ (ne_of_gt hDenPos)] at hPos3
      have hPos4 : (0 : F) < (1 - (L - 1) * eta) / (L - 1) := div_pos hPos3 hLm1_pos
      rw [m148_sub_div, mul_comm (L - 1) eta, mul_div_cancel_right eta hLm1_ne] at hPos4
      exact lt_of_sub_pos hPos4
    · intro hEtaLt
      apply lt_of_sub_pos
      rw [hDiff]
      have hSubPos : (0 : F) < (1 / (L - 1)) - eta := sub_pos_of_lt hEtaLt
      have hMulPos : (0 : F) < (L - 1) * ((1 / (L - 1)) - eta) :=
        OrderedField.mul_pos hLm1_pos hSubPos
      rw [mul_sub, mul_div_cancel_left 1 hLm1_ne] at hMulPos
      exact OrderedField.mul_pos (div_pos hMulPos hDenPos) hVref_pos
  exact ⟨hDiff, hIff⟩

-- ============================================================================
-- THEOREM 11: THERMOMETER MSB SEGMENTATION UNCONDITIONAL MONOTONICITY & DNL RESCUE
-- ============================================================================
theorem m148_thermometer_msb_segmentation_unconditional_major_carry_monotonicity
    {F : Type u} [OrderedField F]
    (w : Nat → F)
    {L_sub L_bin dLSB eps : F}
    (hw_pos : ∀ j : Nat, (0 : F) < w j)
    (hLsub_pos : (0 : F) < L_sub)
    (hSubLtBin : L_sub < L_bin)
    (hdLSB_pos : (0 : F) < dLSB) :
    -- (1) Pure unary thermometer step m -> m + 1 is UNCONDITIONALLY monotonic for ALL w(m) > 0!
    (∀ m : Nat,
      m148_thermSum w (Nat.succ m) - m148_thermSum w m = w m ∧
      m148_thermSum w m < m148_thermSum w (Nat.succ m)) ∧
    -- (2) Hybrid M-MSB thermometer + K-LSB binary major-carry DNL compression (L_sub vs L_bin):
    --     In the critical negative-mismatch window -(1 / L_sub) < eps <= -(1 / L_bin),
    --     the unsegmented binary DAC fails monotonicity while the segmented DAC stays strictly monotonic!
    (-(1 / L_sub) < eps → eps ≤ -(1 / L_bin) →
      let V_pre := (L_bin - 1) * dLSB
      let V_post_bin := (L_bin * (1 + eps)) * dLSB
      let V_post_seg := ((L_bin - L_sub) + L_sub * (1 + eps)) * dLSB
      V_post_bin ≤ V_pre ∧ V_pre < V_post_seg) := by
  have hLbin_pos : (0 : F) < L_bin := OrderedField.lt_trans hLsub_pos hSubLtBin
  have hLbin_ne : L_bin ≠ 0 := ne_of_gt hLbin_pos
  refine ⟨?_, ?_⟩
  · intro m
    have hDiff : m148_thermSum w (Nat.succ m) - m148_thermSum w m = w m := by
      dsimp only [m148_thermSum]
      rw [add_comm (m148_thermSum w m) (w m), add_sub_cancel]
    have hLt : m148_thermSum w m < m148_thermSum w (Nat.succ m) := by
      apply lt_of_sub_pos
      rw [hDiff]
      exact hw_pos m
    exact ⟨hDiff, hLt⟩
  · intro hEpsGtSub hEpsLeBin
    dsimp only
    -- Binary reversal: V_pre - V_post_bin = (-(1 + L_bin * eps)) * dLSB >= 0
    have hBinRev : (L_bin * (1 + eps)) * dLSB ≤ (L_bin - 1) * dLSB := by
      apply hyst_sub_nonneg_iff.mp
      have hStepBin := (m148_major_carry_midscale_worst_case_dnl_and_monotonicity_iff
        (eps := eps) hLbin_pos hdLSB_pos).1
      have hFlip : (L_bin - 1) * dLSB - (L_bin * (1 + eps)) * dLSB =
          (-(1 + L_bin * eps)) * dLSB := by
        rw [← neg_sub ((L_bin * (1 + eps)) * dLSB) ((L_bin - 1) * dLSB),
            hStepBin, ← neg_mul]
      rw [hFlip]
      have hNegEps : (0 : F) ≤ (-(1 / L_bin)) - eps := hyst_sub_nonneg_iff.mpr hEpsLeBin
      have hMulL : (0 : F) ≤ L_bin * ((-(1 / L_bin)) - eps) :=
        mul_nonneg (le_of_lt hLbin_pos) hNegEps
      have hSimpl : L_bin * ((-(1 / L_bin)) - eps) = -(1 + L_bin * eps) := by
        rw [mul_sub, mul_neg, mul_div_cancel_left 1 hLbin_ne,
            sub_eq_add_neg (-1) (L_bin * eps), ← neg_add]
      rw [← hSimpl]
      exact mul_nonneg hMulL (le_of_lt hdLSB_pos)
    -- Segmented rescue: V_post_seg - V_pre = (1 + L_sub * eps) * dLSB > 0
    have hSegMono : (L_bin - 1) * dLSB < ((L_bin - L_sub) + L_sub * (1 + eps)) * dLSB := by
      have hSubMono := (m148_major_carry_midscale_worst_case_dnl_and_monotonicity_iff
        (L := L_sub) (dLSB := dLSB) (eps := eps) hLsub_pos hdLSB_pos).2.2.mpr hEpsGtSub
      have hStepSub := (m148_major_carry_midscale_worst_case_dnl_and_monotonicity_iff
        (L := L_sub) (dLSB := dLSB) (eps := eps) hLsub_pos hdLSB_pos).1
      have hPosSub : (0 : F) < (1 + L_sub * eps) * dLSB := by
        rw [← hStepSub]
        exact sub_pos_of_lt hSubMono
      apply lt_of_sub_pos
      have hSegDiff :
          ((L_bin - L_sub) + L_sub * (1 + eps)) * dLSB - (L_bin - 1) * dLSB =
          (1 + L_sub * eps) * dLSB := by
        rw [← sub_mul]
        have hCore : ((L_bin - L_sub) + L_sub * (1 + eps)) - (L_bin - 1) =
            1 + L_sub * eps := by
          rw [mul_add L_sub 1 eps, mul_one,
              ← add_assoc (L_bin - L_sub) L_sub (L_sub * eps),
              sub_add_cancel L_bin L_sub,
              sub_eq_add_neg (L_bin + L_sub * eps) (L_bin - 1),
              neg_sub, sub_eq_add_neg (1 : F) L_bin,
              add_comm (L_bin + L_sub * eps) (1 + -L_bin),
              add_assoc 1 (-L_bin) (L_bin + L_sub * eps),
              ← add_assoc (-L_bin) L_bin (L_sub * eps),
              neg_add_cancel, zero_add]
        rw [hCore]
      rw [hSegDiff]
      exact hPosSub
    exact ⟨hBinRev, hSegMono⟩

-- ============================================================================
-- THEOREM 12: PRECISION R-2R & SEGMENTED DAC RATIONAL HARDWARE MASTER WITNESS
-- ============================================================================
theorem m148_precision_r2r_dac_rational_master_witness
    {F : Type u} [OrderedField F] :
    let n10 : F := m148_natF 10
    let n100 : F := n10 * n10
    let R : F := n100 * n100
    let R_sw : F := m148_natF 2 * n100
    let Vref : F := m148_natF 4
    let bits101 : Nat → F
      | 0 => 1
      | 1 => 0
      | 2 => 1
      | _ => 0
    let L_bin : F := m148_pow2 7
    let L_sub : F := m148_pow2 4
    let eps_neg1pct : F := -(1 / n100)
    -- (1) Ideal 3-bit R-2R at code 101_2 = 5 (R = 10 kOhm, Vref = 4 V): Rth = 10 kOhm, Vout = 5/2 V
    m148_r2rRth R 3 = R ∧
    m148_r2rVout R Vref bits101 3 = m148_natF 5 / 2 ∧
    -- (2) Matched CMOS switch absorption (R_sw = 200 Ohm, R_horiz = 10.1 kOhm):
    --     exact Rth = 10.1 kOhm & exact unchanged Vout = 5/2 V, while asymmetric 300/100 Ohm corrupts Rth!
    m148_r2rSwRth R R_sw 3 = R + n100 ∧
    m148_r2rSwVout R R_sw Vref bits101 3 = m148_natF 5 / 2 ∧
    m148_parR (R + R) (2 * R + m148_natF 3 * n100) ≠
      m148_parR (R + R) (2 * R + n100) ∧
    -- (3) 8-bit midscale (-1% MSB mismatch): binary R-2R reverses non-monotonically (V_post <= V_pre),
    --     whereas 4-MSB thermometer + 4-LSB R-2R segmentation stays strictly monotonic (V_pre < V_post)!
    (L_bin * (1 + eps_neg1pct)) * 1 ≤ (L_bin - 1) * 1 ∧
    (L_bin - 1) * 1 < ((L_bin - L_sub) + L_sub * (1 + eps_neg1pct)) * 1 := by
  let n10 : F := m148_natF 10
  let n100 : F := n10 * n10
  let R : F := n100 * n100
  let R_sw : F := m148_natF 2 * n100
  let Vref : F := m148_natF 4
  let bits101 : Nat → F
    | 0 => 1
    | 1 => 0
    | 2 => 1
    | _ => 0
  let L_bin : F := m148_pow2 7
  let L_sub : F := m148_pow2 4
  let eps_neg1pct : F := -(1 / n100)
  have h1 : (m148_natF 1 : F) = 1 := zero_add 1
  have h2_eq : (m148_natF 2 : F) = 2 := by
    have hr : (m148_natF 2 : F) = m148_natF 1 + 1 := rfl
    rw [hr, h1]
    rfl
  have h2_pos : (0 : F) < m148_natF 2 := m148_natF_succ_pos 1
  have h3_pos : (0 : F) < m148_natF 3 := m148_natF_succ_pos 2
  have h4_pos : (0 : F) < m148_natF 4 := m148_natF_succ_pos 3
  have h8_pos : (0 : F) < m148_natF 8 := m148_natF_succ_pos 7
  have h10_pos : (0 : F) < n10 := m148_natF_succ_pos 9
  have h100_pos : (0 : F) < n100 := OrderedField.mul_pos h10_pos h10_pos
  have hR_pos : (0 : F) < R := OrderedField.mul_pos h100_pos h100_pos
  have hR_ne : R ≠ 0 := ne_of_gt hR_pos
  have hRsw_nn : (0 : F) ≤ R_sw := le_of_lt (OrderedField.mul_pos h2_pos h100_pos)
  -- (1) 3-bit explicit weights at code 101_2 = 5
  have h3Bit := m148_three_bit_explicit_binary_weights Vref bits101 hR_ne
  have hCode5 :
      Vref * (((bits101 0 + 2 * bits101 1) + (m148_natF 4) * bits101 2) / m148_natF 8) =
      m148_natF 5 / 2 := by
    dsimp only [bits101, Vref]
    rw [mul_zero, add_zero, mul_one, ← h1, add_comm (m148_natF 1) (m148_natF 4),
        ← m148_natF_add 4 1, m148_mul_div_assoc]
    have h8eq : (m148_natF 8 : F) = m148_natF 4 * 2 := by
      rw [← h2_eq, ← m148_natF_mul 4 2]
    rw [h8eq]
    exact m148_cancel_common_left (ne_of_gt h4_pos) two_ne_zero
  have hVout3 : m148_r2rVout R Vref bits101 3 = m148_natF 5 / 2 := by
    rw [h3Bit.2, hCode5]
  -- (2) Matched CMOS switch absorption vs asymmetric corruption
  have hSw := m148_matched_cmos_switch_absorption_exact_invariance
    Vref bits101 hR_pos hRsw_nn 3
  have hSwRth : m148_r2rSwRth R R_sw 3 = R + n100 := by
    rw [hSw.1]
    dsimp only [R_sw]
    rw [h2_eq, mul_comm 2 n100, mul_div_cancel_right n100 two_ne_zero]
  have hSwVout : m148_r2rSwVout R R_sw Vref bits101 3 = m148_natF 5 / 2 := by
    rw [hSw.2.2, hVout3]
  have hRon300_ne_100 : m148_natF 3 * n100 ≠ n100 := by
    apply ne_of_gt
    apply lt_of_sub_pos
    have hSub : m148_natF 3 * n100 - n100 = m148_natF 2 * n100 := by
      have h3split : (m148_natF 3 : F) = m148_natF 2 + 1 := rfl
      rw [h3split, add_mul, one_mul, add_sub_cancel]
    rw [hSub]
    exact OrderedField.mul_pos h2_pos h100_pos
  have hAsymNe := (m148_asymmetric_pmos_nmos_switch_resistance_code_dependent_corruption
    (R := R) (R_left := R + R) (RonH := m148_natF 3 * n100) (RonL := n100) (Vref := Vref)
    hR_pos (add_pos hR_pos hR_pos)
    (le_of_lt (OrderedField.mul_pos h3_pos h100_pos))
    (le_of_lt h100_pos)).2.1 hRon300_ne_100
  -- (3) 8-bit midscale major-carry failure vs 4-MSB thermometer rescue at eps = -1/100
  have hPow4 : (L_sub : F) = m148_natF 16 := by
    dsimp only [L_sub, m148_pow2]
    rw [mul_one, ← h2_eq, ← m148_natF_mul 2 2, ← m148_natF_mul 2 4, ← m148_natF_mul 2 8]
  have hPow7 : (L_bin : F) = m148_natF 16 * m148_natF 8 := by
    have hp7 : (L_bin : F) = 2 * (2 * (2 * L_sub)) := rfl
    rw [hp7, hPow4, ← h2_eq,
        ← mul_assoc (m148_natF 2) (m148_natF 2) _,
        ← mul_assoc ((m148_natF 2) * (m148_natF 2)) (m148_natF 2) _,
        ← m148_natF_mul 2 2, ← m148_natF_mul 4 2,
        mul_comm (m148_natF 8) (m148_natF 16)]
  have h100_eq : n100 = m148_natF 100 := by
    dsimp only [n100, n10]
    exact (m148_natF_mul 10 10).symm
  have h16_lt_100 : (L_sub : F) < n100 := by
    rw [hPow4, h100_eq]
    have hSplit : (m148_natF 100 : F) = m148_natF 16 + m148_natF 84 := m148_natF_add 16 84
    rw [hSplit]
    apply lt_of_sub_pos
    rw [add_comm (m148_natF 16) (m148_natF 84), add_sub_cancel]
    exact m148_natF_succ_pos 83
  have h100_lt_128 : n100 < L_bin := by
    rw [h100_eq, hPow7]
    -- 16 * 8 = (10 + 6) * 8 = 80 + 48 = 100 + 28
    have h128_split : (m148_natF 16 : F) * m148_natF 8 = m148_natF 100 + m148_natF 28 := by
      have s16 : (m148_natF 16 : F) = m148_natF 10 + m148_natF 6 := m148_natF_add 10 6
      have s48 : (m148_natF 48 : F) = m148_natF 20 + m148_natF 28 := m148_natF_add 20 28
      rw [s16, add_mul, ← m148_natF_mul 10 8, ← m148_natF_mul 6 8]
      have r80 : (m148_natF (10 * 8) : F) = m148_natF 80 := rfl
      have r48 : (m148_natF (6 * 8) : F) = m148_natF 48 := rfl
      rw [r80, r48, s48, ← add_assoc, ← m148_natF_add 80 20]
    rw [h128_split]
    apply lt_of_sub_pos
    rw [add_comm (m148_natF 100) (m148_natF 28), add_sub_cancel]
    exact m148_natF_succ_pos 27
  have hSubLtBin : L_sub < L_bin := OrderedField.lt_trans h16_lt_100 h100_lt_128
  have hLsub_pos : (0 : F) < L_sub := m148_pow2_pos 4
  have hLbin_pos : (0 : F) < L_bin := m148_pow2_pos 7
  -- Show 1 / n100 < 1 / L_sub, hence -(1 / L_sub) < -(1 / n100) = eps_neg1pct
  have hInvLt1 : (1 : F) / n100 < 1 / L_sub := by
    have hStep := mul_lt_mul_of_pos_right h16_lt_100
      (inv_pos (OrderedField.mul_pos h100_pos hLsub_pos))
    have hL : L_sub * inv (n100 * L_sub) = 1 / n100 := by
      rw [← div_eq_mul_inv, mul_comm n100 L_sub]
      have hL1 : L_sub = L_sub * 1 := (mul_one L_sub).symm
      calc
        L_sub / (L_sub * n100) = (L_sub * 1) / (L_sub * n100) :=
          congrArg (fun x => x / (L_sub * n100)) hL1
        _ = 1 / n100 := m148_cancel_common_left (ne_of_gt hLsub_pos) (ne_of_gt h100_pos)
    have hR_id : n100 * inv (n100 * L_sub) = 1 / L_sub := by
      rw [← div_eq_mul_inv]
      have h100_1 : n100 = n100 * 1 := (mul_one n100).symm
      calc
        n100 / (n100 * L_sub) = (n100 * 1) / (n100 * L_sub) :=
          congrArg (fun x => x / (n100 * L_sub)) h100_1
        _ = 1 / L_sub := m148_cancel_common_left (ne_of_gt h100_pos) (ne_of_gt hLsub_pos)
    rw [hL, hR_id] at hStep
    exact hStep
  have hEpsGtSub : -(1 / L_sub) < eps_neg1pct := by
    dsimp only [eps_neg1pct]
    apply lt_of_sub_pos
    rw [sub_eq_add_neg, neg_neg, add_comm, ← sub_eq_add_neg]
    exact sub_pos_of_lt hInvLt1
  -- Show 1 / L_bin < 1 / n100, hence eps_neg1pct <= -(1 / L_bin)
  have hInvLt2 : (1 : F) / L_bin < 1 / n100 := by
    have hStep := mul_lt_mul_of_pos_right h100_lt_128
      (inv_pos (OrderedField.mul_pos hLbin_pos h100_pos))
    have hL : n100 * inv (L_bin * n100) = 1 / L_bin := by
      rw [← div_eq_mul_inv, mul_comm L_bin n100]
      have h100_1 : n100 = n100 * 1 := (mul_one n100).symm
      calc
        n100 / (n100 * L_bin) = (n100 * 1) / (n100 * L_bin) :=
          congrArg (fun x => x / (n100 * L_bin)) h100_1
        _ = 1 / L_bin := m148_cancel_common_left (ne_of_gt h100_pos) (ne_of_gt hLbin_pos)
    have hR_id : L_bin * inv (L_bin * n100) = 1 / n100 := by
      rw [← div_eq_mul_inv]
      have hLb1 : L_bin = L_bin * 1 := (mul_one L_bin).symm
      calc
        L_bin / (L_bin * n100) = (L_bin * 1) / (L_bin * n100) :=
          congrArg (fun x => x / (L_bin * n100)) hLb1
        _ = 1 / n100 := m148_cancel_common_left (ne_of_gt hLbin_pos) (ne_of_gt h100_pos)
    rw [hL, hR_id] at hStep
    exact hStep
  have hEpsLeBin : eps_neg1pct ≤ -(1 / L_bin) := by
    apply le_of_lt
    dsimp only [eps_neg1pct]
    apply lt_of_sub_pos
    rw [sub_eq_add_neg, neg_neg, add_comm, ← sub_eq_add_neg]
    exact sub_pos_of_lt hInvLt2
  have hSegThm := (m148_thermometer_msb_segmentation_unconditional_major_carry_monotonicity
    (fun _ => (1 : F)) (L_sub := L_sub) (L_bin := L_bin) (dLSB := 1) (eps := eps_neg1pct)
    (fun _ => OrderedField.zero_lt_one) hLsub_pos hSubLtBin OrderedField.zero_lt_one).2
    hEpsGtSub hEpsLeBin
  exact ⟨h3Bit.1, hVout3, hSwRth, hSwVout, hAsymNe, hSegThm.1, hSegThm.2⟩

end M148R2RSelfSimilaritySwitchMatchingDNLModule


/-!
================================================================================
MODULE M149: EMERGENT DISCRETE PHYSICAL ORIGIN OF BOOST CONVERTER RHP-ZERO
STEP-UP UNDERSHOOT, INDUCTOR ENERGY-DEFICIT BOUND & TRI-STATE MINIMUM-PHASE
ELIMINATION
================================================================================
Constructed strictly bottom-up from raw discrete PWM cycle Faraday flux and KCL
charge balance over an arbitrary `OrderedField F` (`Init`-only, zero external
imports, zero `simp`, zero `funext`, zero `propext`, zero `Quot.sound`, zero
`Classical.choice`, zero `sorryAx`, zero `OfNat` instances, zero Laplace
transforms, and zero postulated conservation laws).
================================================================================
-/

section M149BoostRHPZUndershootTriStateEliminationModule

structure m149_BoostParams (F : Type u) where
  Vin   : F
  L     : F
  C     : F
  Rload : F
  dt    : F

def m149_natF {F : Type u} [OrderedField F] : Nat → F
  | 0 => 0
  | Nat.succ k => m149_natF k + 1

def m149_boostSteadyV {F : Type u} [OrderedField F] (Vin D : F) : F :=
  Vin / (1 - D)

def m149_boostSteadyI {F : Type u} [OrderedField F] (Vin Rload D : F) : F :=
  Vin / (sq (1 - D) * Rload)

def m149_boostCycle1I {F : Type u} [OrderedField F]
    (P : m149_BoostParams F) (D0 D1 : F) : F :=
  let V0 := m149_boostSteadyV P.Vin D0
  let I0 := m149_boostSteadyI P.Vin P.Rload D0
  I0 + (P.dt * (D1 * P.Vin + (1 - D1) * (P.Vin - V0))) / P.L

def m149_boostCycle1CapI {F : Type u} [OrderedField F]
    (P : m149_BoostParams F) (D0 D1 : F) : F :=
  let V0 := m149_boostSteadyV P.Vin D0
  let I0 := m149_boostSteadyI P.Vin P.Rload D0
  let I1 := m149_boostCycle1I P D0 D1
  (1 - D1) * ((I0 + I1) / 2) - V0 / P.Rload

def m149_boostCycle1V {F : Type u} [OrderedField F]
    (P : m149_BoostParams F) (D0 D1 : F) : F :=
  m149_boostSteadyV P.Vin D0 + (P.dt * m149_boostCycle1CapI P D0 D1) / P.C

def m149_boostStiffCycle1V {F : Type u} [OrderedField F]
    (P : m149_BoostParams F) (D0 D1 : F) : F :=
  let V0 := m149_boostSteadyV P.Vin D0
  let I0 := m149_boostSteadyI P.Vin P.Rload D0
  V0 + (P.dt * ((1 - D1) * I0 - V0 / P.Rload)) / P.C

def m149_buckSteadyV {F : Type u} [OrderedField F] (Vin D : F) : F :=
  D * Vin

def m149_buckSteadyI {F : Type u} [OrderedField F] (Vin Rload D : F) : F :=
  (D * Vin) / Rload

def m149_buckCycle1I {F : Type u} [OrderedField F]
    (P : m149_BoostParams F) (D0 D1 : F) : F :=
  let V0 := m149_buckSteadyV P.Vin D0
  let I0 := m149_buckSteadyI P.Vin P.Rload D0
  I0 + (P.dt * (D1 * (P.Vin - V0) + (1 - D1) * (-V0))) / P.L

def m149_buckCycle1V {F : Type u} [OrderedField F]
    (P : m149_BoostParams F) (D0 D1 : F) : F :=
  let V0 := m149_buckSteadyV P.Vin D0
  let I0 := m149_buckSteadyI P.Vin P.Rload D0
  let I1 := m149_buckCycle1I P D0 D1
  V0 + (P.dt * (((I0 + I1) / 2) - V0 / P.Rload)) / P.C

def m149_triSteadyV {F : Type u} [OrderedField F] (Vin Don Doff : F) : F :=
  ((Don + Doff) * Vin) / Doff

def m149_triSteadyI {F : Type u} [OrderedField F] (Vin Rload Don Doff : F) : F :=
  ((Don + Doff) * Vin) / (sq Doff * Rload)

def m149_triCycle1I {F : Type u} [OrderedField F]
    (P : m149_BoostParams F) (Don0 Don1 Doff : F) : F :=
  let V0 := m149_triSteadyV P.Vin Don0 Doff
  let I0 := m149_triSteadyI P.Vin P.Rload Don0 Doff
  I0 + (P.dt * (Don1 * P.Vin + Doff * (P.Vin - V0))) / P.L

def m149_triCycle1V {F : Type u} [OrderedField F]
    (P : m149_BoostParams F) (Don0 Don1 Doff : F) : F :=
  let V0 := m149_triSteadyV P.Vin Don0 Doff
  let I0 := m149_triSteadyI P.Vin P.Rload Don0 Doff
  let I1 := m149_triCycle1I P Don0 Don1 Doff
  V0 + (P.dt * (Doff * ((I0 + I1) / 2) - V0 / P.Rload)) / P.C

def m149_lcEnergy {F : Type u} [OrderedField F] (L C i v : F) : F :=
  (L * sq i) / 2 + (C * sq v) / 2

-- ============================================================================
-- PRIVATE PURE-RW ALGEBRAIC HELPERS (0 AXIOMS)
-- ============================================================================

private theorem m149_natF_add {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m149_natF (a + b) : F) = m149_natF a + m149_natF b
  | 0 => by
      have h0 : (m149_natF 0 : F) = 0 := rfl
      rw [h0, add_zero]
      exact rfl
  | Nat.succ b => by
      have hs : (m149_natF (a + Nat.succ b) : F) = m149_natF (a + b) + 1 := rfl
      have hsb : (m149_natF (Nat.succ b) : F) = m149_natF b + 1 := rfl
      rw [hs, hsb, m149_natF_add a b, add_assoc]

private theorem m149_natF_mul {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m149_natF (a * b) : F) = m149_natF a * m149_natF b
  | 0 => by
      have h0 : (m149_natF 0 : F) = 0 := rfl
      rw [h0, mul_zero]
      exact rfl
  | Nat.succ b => by
      have hm : (m149_natF (a * Nat.succ b) : F) = m149_natF (a * b + a) := rfl
      have hsb : (m149_natF (Nat.succ b) : F) = m149_natF b + 1 := rfl
      rw [hm, m149_natF_add (a * b) a, m149_natF_mul a b, hsb, mul_add, mul_one]

private theorem m149_natF_succ_pos {F : Type u} [OrderedField F] :
    ∀ (k : Nat), (0 : F) < m149_natF (Nat.succ k)
  | 0 => by
      have h1 : (m149_natF 1 : F) = 0 + 1 := rfl
      rw [h1, zero_add]
      exact OrderedField.zero_lt_one
  | Nat.succ k =>
      add_pos (m149_natF_succ_pos k) OrderedField.zero_lt_one

private theorem m149_mul_div_assoc {F : Type u} [OrderedField F] (a b c : F) :
    a * (b / c) = (a * b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

private theorem m149_neg_div {F : Type u} [OrderedField F] (a b : F) :
    (-a) / b = -(a / b) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, neg_mul]

private theorem m149_div_mul_div {F : Type u} [OrderedField F]
    {b d : F} (a c : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  apply (eq_div_iff_mul_eq (mul_ne_zero hb hd)).mpr
  calc
    (b * d) * ((a / b) * (c / d))
      = (b * (a / b)) * (d * (c / d)) := by rw [mul_mul_mul_comm]
    _ = a * c := by rw [mul_div_cancel_left a hb, mul_div_cancel_left c hd]

private theorem m149_div_div {F : Type u} [OrderedField F]
    {b c : F} (a : F) (hb : b ≠ 0) (hc : c ≠ 0) :
    (a / b) / c = a / (b * c) := by
  apply (eq_div_iff_mul_eq (mul_ne_zero hb hc)).mpr
  calc
    (b * c) * ((a / b) / c)
      = b * (c * ((a / b) / c)) := by rw [mul_assoc]
    _ = b * (a / b) := by rw [mul_div_cancel_left _ hc]
    _ = a := mul_div_cancel_left a hb

private theorem m149_sq_div {F : Type u} [OrderedField F]
    {b : F} (a : F) (hb : b ≠ 0) :
    sq (a / b) = sq a / sq b := by
  dsimp only [sq]
  exact m149_div_mul_div a a hb hb

private theorem m149_div_eq_iff {F : Type u} [OrderedField F]
    {a b c : F} (hb : b ≠ 0) : a / b = c ↔ b * c = a := by
  constructor
  · intro h
    rw [← h]
    exact mul_div_cancel_left a hb
  · intro h
    apply Eq.symm
    exact (eq_div_iff_mul_eq hb).mpr h

private theorem m149_diff_squares {F : Type u} [OrderedField F] (a b : F) :
    sq a - sq b = (a - b) * (a + b) := by
  dsimp only [sq]
  apply Eq.symm
  calc
    (a - b) * (a + b)
      = (a - b) * a + (a - b) * b := mul_add (a - b) a b
    _ = (a * a - b * a) + (a * b - b * b) := by rw [sub_mul, sub_mul]
    _ = (a * a - a * b) + (a * b - b * b) := by rw [mul_comm b a]
    _ = a * a - b * b := sub_add_sub_cancel (a * a) (a * b) (b * b)

private theorem m149_flux_combine {F : Type u} [OrderedField F] (D Vin Vout : F) :
    D * Vin + (1 - D) * (Vin - Vout) = Vin - (1 - D) * Vout := by
  rw [mul_sub (1 - D) Vin Vout, sub_mul 1 D Vin, one_mul]
  rw [sub_eq_add_neg ((Vin - D * Vin)) ((1 - D) * Vout)]
  rw [ ← add_assoc (D * Vin) (Vin - D * Vin) (-((1 - D) * Vout))]
  rw [add_comm (D * Vin) (Vin - D * Vin), sub_add_cancel, ← sub_eq_add_neg]

private theorem m149_charge_combine {F : Type u} [OrderedField F] (D IL Iq : F) :
    D * (-Iq) + (1 - D) * (IL - Iq) = (1 - D) * IL - Iq := by
  rw [mul_neg D Iq, mul_sub (1 - D) IL Iq, sub_mul 1 D Iq, one_mul]
  rw [sub_eq_add_neg ((1 - D) * IL) (Iq - D * Iq)]
  rw [sub_eq_add_neg Iq (D * Iq), neg_add, neg_neg]
  rw [add_comm (-(D * Iq)) _, add_assoc ((1 - D) * IL) (-Iq + D * Iq) (-(D * Iq))]
  rw [add_assoc (-Iq) (D * Iq) (-(D * Iq)), add_neg_cancel, add_zero, ← sub_eq_add_neg]

-- ============================================================================
-- THEOREM 1: BOOST STEADY-STATE VOLTAGE, CURRENT & EMERGENT POWER BALANCE
-- ============================================================================
theorem m149_boost_steady_state_voltage_current_and_emergent_power_balance
    {F : Type u} [OrderedField F]
    {Vin Vout IL Rload D dt : F}
    (hDt : dt ≠ 0)
    (hOneSubD : 1 - D ≠ 0)
    (hRload : Rload ≠ 0)
    (hFluxBal : (D * dt) * Vin + ((1 - D) * dt) * (Vin - Vout) = 0)
    (hChargeBal : (D * dt) * (-(Vout / Rload)) + ((1 - D) * dt) * (IL - Vout / Rload) = 0) :
    Vout = Vin / (1 - D) ∧
    IL = Vin / (sq (1 - D) * Rload) ∧
    Vin * IL = sq Vout / Rload ∧
    ((0 : F) < Vin → (0 : F) < D → D < 1 → Vin < Vout) := by
  have hFlux1 : (D * Vin + (1 - D) * (Vin - Vout)) * dt = 0 := by
    calc
      (D * Vin + (1 - D) * (Vin - Vout)) * dt
        = (D * Vin) * dt + ((1 - D) * (Vin - Vout)) * dt := add_mul _ _ dt
      _ = (D * dt) * Vin + ((1 - D) * dt) * (Vin - Vout) := by
            rw [mul_assoc D Vin dt, mul_comm Vin dt, ← mul_assoc D dt Vin]
            rw [mul_assoc (1 - D) (Vin - Vout) dt, mul_comm (Vin - Vout) dt, ← mul_assoc (1 - D) dt _]
      _ = 0 := hFluxBal
  have hFlux2 : Vin - (1 - D) * Vout = 0 := by
    rw [← m149_flux_combine D Vin Vout]
    apply eq_of_mul_right_cancel hDt
    rw [hFlux1, zero_mul]
  have hVout : Vout = Vin / (1 - D) := by
    apply (eq_div_iff_mul_eq hOneSubD).mpr
    exact (sub_eq_zero_iff.mp hFlux2).symm

  have hChg1 : (D * (-(Vout / Rload)) + (1 - D) * (IL - Vout / Rload)) * dt = 0 := by
    calc
      (D * (-(Vout / Rload)) + (1 - D) * (IL - Vout / Rload)) * dt
        = (D * (-(Vout / Rload))) * dt + ((1 - D) * (IL - Vout / Rload)) * dt := add_mul _ _ dt
      _ = (D * dt) * (-(Vout / Rload)) + ((1 - D) * dt) * (IL - Vout / Rload) := by
            rw [mul_assoc D _ dt, mul_comm (-(Vout / Rload)) dt, ← mul_assoc D dt _]
            rw [mul_assoc (1 - D) _ dt, mul_comm (IL - Vout / Rload) dt, ← mul_assoc (1 - D) dt _]
      _ = 0 := hChargeBal
  have hChg2 : (1 - D) * IL - Vout / Rload = 0 := by
    rw [← m149_charge_combine D IL (Vout / Rload)]
    apply eq_of_mul_right_cancel hDt
    rw [hChg1, zero_mul]
  have hIL_vout : (1 - D) * IL = Vout / Rload := sub_eq_zero_iff.mp hChg2
  have hIL : IL = Vin / (sq (1 - D) * Rload) := by
    have hIL1 : IL = (Vout / Rload) / (1 - D) :=
      (eq_div_iff_mul_eq hOneSubD).mpr hIL_vout
    rw [hIL1, hVout, m149_div_div _ hOneSubD hRload, m149_div_div _ (mul_ne_zero hOneSubD hRload) hOneSubD]
    have hDenEq : ((1 - D) * Rload) * (1 - D) = sq (1 - D) * Rload := by
      dsimp only [sq]
      rw [mul_assoc (1 - D) Rload (1 - D), mul_comm Rload (1 - D), ← mul_assoc]
    rw [hDenEq]

  have hPow : Vin * IL = sq Vout / Rload := by
    have hSqDne : sq (1 - D) ≠ 0 := mul_ne_zero hOneSubD hOneSubD
    rw [hIL, hVout, m149_sq_div Vin hOneSubD, m149_div_div (sq Vin) hSqDne hRload]
    rw [m149_mul_div_assoc]
    rfl

  have hStepUp : (0 : F) < Vin → (0 : F) < D → D < 1 → Vin < Vout := by
    intro hVinPos hDpos hDlt1
    have h1mDpos : (0 : F) < 1 - D := sub_pos_of_lt hDlt1
    rw [hVout]
    apply lt_of_sub_pos
    have hGap : Vin / (1 - D) - Vin = (D * Vin) / (1 - D) := by
      apply (eq_div_iff_mul_eq hOneSubD).mpr
      rw [mul_sub, mul_div_cancel_left _ hOneSubD, sub_mul 1 D Vin, one_mul]
      rw [sub_eq_add_neg Vin (Vin - D * Vin), sub_eq_add_neg Vin (D * Vin), neg_add, neg_neg]
      rw [← add_assoc Vin (-Vin) (D * Vin), add_neg_cancel, zero_add]
    rw [hGap]
    exact div_pos (OrderedField.mul_pos hDpos hVinPos) h1mDpos

  exact ⟨hVout, hIL, hPow, hStepUp⟩

-- ============================================================================
-- THEOREM 2: INDUCTOR KINETIC-ENERGY BOTTLENECK & QUADRATIC CURRENT SCALING
-- ============================================================================
theorem m149_inductor_kinetic_energy_bottleneck_deficit_identity
    {F : Type u} [OrderedField F]
    {Vin L Rload D0 dD : F}
    (hVin : (0 : F) < Vin)
    (hL : (0 : F) < L)
    (hRload : (0 : F) < Rload)
    (hdD : (0 : F) < dD)
    (hD1lt1 : D0 + dD < 1) :
    let D1 := D0 + dD
    let V0 := m149_boostSteadyV Vin D0
    let V1ss := m149_boostSteadyV Vin D1
    let I0 := m149_boostSteadyI Vin Rload D0
    let I1ss := m149_boostSteadyI Vin Rload D1
    I1ss - I0 =
      ((dD * ((1 - D0) + (1 - D1))) / (sq (1 - D0) * sq (1 - D1))) * (Vin / Rload) ∧
    I1ss * sq V0 = I0 * sq V1ss ∧
    L * sq I1ss - L * sq I0 = L * ((I1ss - I0) * (I1ss + I0)) ∧
    V0 < V1ss ∧
    I0 < I1ss ∧
    (0 : F) < L * sq I1ss - L * sq I0 := by
  let D1 := D0 + dD
  have h1mD1pos : (0 : F) < 1 - D1 := sub_pos_of_lt hD1lt1
  have hD0ltD1 : D0 < D1 := by
    apply lt_of_sub_pos
    dsimp only [D1]
    rw [add_comm D0 dD, add_sub_cancel]
    exact hdD
  have hD0lt1 : D0 < 1 := OrderedField.lt_trans hD0ltD1 hD1lt1
  have h1mD0pos : (0 : F) < 1 - D0 := sub_pos_of_lt hD0lt1
  have h1mD0ne : 1 - D0 ≠ 0 := ne_of_gt h1mD0pos
  have h1mD1ne : 1 - D1 ≠ 0 := ne_of_gt h1mD1pos
  have hRne : Rload ≠ 0 := ne_of_gt hRload
  have hSq0Pos : (0 : F) < sq (1 - D0) := OrderedField.mul_pos h1mD0pos h1mD0pos
  have hSq1Pos : (0 : F) < sq (1 - D1) := OrderedField.mul_pos h1mD1pos h1mD1pos
  have hSq0Ne : sq (1 - D0) ≠ 0 := ne_of_gt hSq0Pos
  have hSq1Ne : sq (1 - D1) ≠ 0 := ne_of_gt hSq1Pos

  let V0 := m149_boostSteadyV Vin D0
  let V1ss := m149_boostSteadyV Vin D1
  let I0 := m149_boostSteadyI Vin Rload D0
  let I1ss := m149_boostSteadyI Vin Rload D1

  have hSub1mD : (1 - D0) - (1 - D1) = dD := by
    dsimp only [D1]
    rw [sub_eq_add_neg (1 - D0) (1 - (D0 + dD))]
    rw [sub_eq_add_neg 1 D0, sub_eq_add_neg 1 (D0 + dD), neg_add 1 (-(D0 + dD)), neg_neg]
    rw [add_add_add_comm 1 (-D0) (-1) (D0 + dD)]
    rw [add_neg_cancel, zero_add]
    rw [← add_assoc (-D0) D0 dD, neg_add_cancel, zero_add]

  have hIdiff : I1ss - I0 =
      ((dD * ((1 - D0) + (1 - D1))) / (sq (1 - D0) * sq (1 - D1))) * (Vin / Rload) := by
    dsimp only [I1ss, I0, m149_boostSteadyI]
    have hFactorR : ∀ (S : F), S ≠ 0 → Vin / (S * Rload) = (1 / S) * (Vin / Rload) := by
      intro S hS
      rw [m149_div_mul_div 1 Vin hS hRne, one_mul]
    rw [hFactorR (sq (1 - D1)) hSq1Ne, hFactorR (sq (1 - D0)) hSq0Ne, ← sub_mul]
    have hInvDiff : 1 / sq (1 - D1) - 1 / sq (1 - D0) =
        (dD * ((1 - D0) + (1 - D1))) / (sq (1 - D0) * sq (1 - D1)) := by
      have hDenNe : sq (1 - D0) * sq (1 - D1) ≠ 0 := mul_ne_zero hSq0Ne hSq1Ne
      apply (eq_div_iff_mul_eq hDenNe).mpr
      rw [mul_sub]
      have hT1 : (sq (1 - D0) * sq (1 - D1)) * (1 / sq (1 - D1)) = sq (1 - D0) := by
        rw [mul_assoc, mul_div_cancel_left 1 hSq1Ne, mul_one]
      have hT2 : (sq (1 - D0) * sq (1 - D1)) * (1 / sq (1 - D0)) = sq (1 - D1) := by
        rw [mul_comm (sq (1 - D0)) (sq (1 - D1)), mul_assoc, mul_div_cancel_left 1 hSq0Ne, mul_one]
      rw [hT1, hT2, m149_diff_squares (1 - D0) (1 - D1), hSub1mD]
    rw [hInvDiff]

  have hQuadScale : I1ss * sq V0 = I0 * sq V1ss := by
    dsimp only [I1ss, I0, V0, V1ss, m149_boostSteadyI, m149_boostSteadyV]
    rw [m149_sq_div Vin h1mD0ne, m149_sq_div Vin h1mD1ne]
    rw [m149_div_mul_div _ _ (mul_ne_zero hSq1Ne hRne) hSq0Ne]
    rw [m149_div_mul_div _ _ (mul_ne_zero hSq0Ne hRne) hSq1Ne]
    have hDenComm : (sq (1 - D1) * Rload) * sq (1 - D0) =
        (sq (1 - D0) * Rload) * sq (1 - D1) := by
      rw [mul_assoc (sq (1 - D1)) Rload (sq (1 - D0)), mul_comm Rload (sq (1 - D0))]
      rw [← mul_assoc (sq (1 - D1)) (sq (1 - D0)) Rload, mul_comm (sq (1 - D1)) (sq (1 - D0))]
      rw [mul_assoc (sq (1 - D0)) Rload (sq (1 - D1)), mul_comm Rload (sq (1 - D1)), ← mul_assoc]
    rw [hDenComm]

  have hKinId : L * sq I1ss - L * sq I0 = L * ((I1ss - I0) * (I1ss + I0)) := by
    rw [← mul_sub, m149_diff_squares]

  have hVlt : V0 < V1ss := by
    apply lt_of_sub_pos
    dsimp only [V0, V1ss, m149_boostSteadyV]
    have hVdiff : Vin / (1 - D1) - Vin / (1 - D0) =
        (dD * Vin) / ((1 - D0) * (1 - D1)) := by
      apply (eq_div_iff_mul_eq (mul_ne_zero h1mD0ne h1mD1ne)).mpr
      rw [mul_sub]
      have hA : ((1 - D0) * (1 - D1)) * (Vin / (1 - D1)) = (1 - D0) * Vin := by
        rw [mul_assoc, mul_div_cancel_left _ h1mD1ne]
      have hB : ((1 - D0) * (1 - D1)) * (Vin / (1 - D0)) = (1 - D1) * Vin := by
        rw [mul_comm (1 - D0) (1 - D1), mul_assoc, mul_div_cancel_left _ h1mD0ne]
      rw [hA, hB, ← sub_mul, hSub1mD]
    rw [hVdiff]
    exact div_pos (OrderedField.mul_pos hdD hVin) (OrderedField.mul_pos h1mD0pos h1mD1pos)

  have hIdiffPos : (0 : F) < I1ss - I0 := by
    rw [hIdiff]
    exact OrderedField.mul_pos
      (div_pos
        (OrderedField.mul_pos hdD (add_pos h1mD0pos h1mD1pos))
        (OrderedField.mul_pos hSq0Pos hSq1Pos))
      (div_pos hVin hRload)
  have hIlt : I0 < I1ss := lt_of_sub_pos hIdiffPos

  have hI0pos : (0 : F) < I0 :=
    div_pos hVin (OrderedField.mul_pos hSq0Pos hRload)
  have hI1pos : (0 : F) < I1ss := OrderedField.lt_trans hI0pos hIlt
  have hKinPos : (0 : F) < L * sq I1ss - L * sq I0 := by
    rw [hKinId]
    exact OrderedField.mul_pos hL (OrderedField.mul_pos hIdiffPos (add_pos hI1pos hI0pos))

  exact ⟨hIdiff, hQuadScale, hKinId, hVlt, hIlt, hKinPos⟩

-- ============================================================================
-- THEOREM 3: CYCLE-1 INDUCTOR STEP & CAPACITOR CURRENT RHPZ FACTORIZATION
-- ============================================================================
theorem m149_duty_step_cycle1_capacitor_current_factorization
    {F : Type u} [OrderedField F]
    (P : m149_BoostParams F) (D0 dD : F)
    (hL : P.L ≠ 0)
    (hRload : P.Rload ≠ 0)
    (h1mD0 : 1 - D0 ≠ 0) :
    let D1 := D0 + dD
    let V0 := m149_boostSteadyV P.Vin D0
    let I0 := m149_boostSteadyI P.Vin P.Rload D0
    let I1 := m149_boostCycle1I P D0 D1
    I1 - I0 = ((dD * P.dt) * V0) / P.L ∧
    m149_boostCycle1CapI P D0 D1 =
      -((dD * V0) * (2 * P.L - ((1 - D0) * (1 - D1) * P.Rload) * P.dt)) /
        ((2 * P.L) * ((1 - D0) * P.Rload)) := by
  let D1 := D0 + dD
  let V0 := m149_boostSteadyV P.Vin D0
  let I0 := m149_boostSteadyI P.Vin P.Rload D0
  let I1 := m149_boostCycle1I P D0 D1

  have hVinEq : P.Vin = (1 - D0) * V0 := by
    dsimp only [V0, m149_boostSteadyV]
    exact (mul_div_cancel_left P.Vin h1mD0).symm

  have hFluxStep : D1 * P.Vin + (1 - D1) * (P.Vin - V0) = dD * V0 := by
    rw [m149_flux_combine D1 P.Vin V0, hVinEq, ← sub_mul]
    have hSubD : (1 - D0) - (1 - D1) = dD := by
      dsimp only [D1]
      rw [sub_eq_add_neg (1 - D0) (1 - (D0 + dD))]
      rw [sub_eq_add_neg 1 D0, sub_eq_add_neg 1 (D0 + dD), neg_add 1 (-(D0 + dD)), neg_neg]
      rw [add_add_add_comm 1 (-D0) (-1) (D0 + dD), add_neg_cancel, zero_add]
      rw [← add_assoc (-D0) D0 dD, neg_add_cancel, zero_add]
    rw [hSubD]

  have hIstep : I1 - I0 = ((dD * P.dt) * V0) / P.L := by
    dsimp only [I1, m149_boostCycle1I]
    change (I0 + (P.dt * (D1 * P.Vin + (1 - D1) * (P.Vin - V0))) / P.L) - I0 = _
    rw [add_comm I0 _, add_sub_cancel, hFluxStep]
    rw [← mul_assoc P.dt dD V0, mul_comm P.dt dD]

  have hI0rel : (1 - D0) * I0 = V0 / P.Rload := by
    dsimp only [I0, V0, m149_boostSteadyI, m149_boostSteadyV]
    apply (eq_div_iff_mul_eq hRload).mpr
    apply eq_of_mul_right_cancel h1mD0
    have hSqNe : sq (1 - D0) * P.Rload ≠ 0 :=
      mul_ne_zero (mul_ne_zero h1mD0 h1mD0) hRload
    calc
      (P.Rload * ((1 - D0) * (P.Vin / (sq (1 - D0) * P.Rload)))) * (1 - D0)
        = (sq (1 - D0) * P.Rload) * (P.Vin / (sq (1 - D0) * P.Rload)) := by
            dsimp only [sq]
            rw [mul_comm _ (1 - D0), ← mul_assoc (1 - D0) P.Rload _]
            rw [← mul_assoc ((1 - D0) * P.Rload) (1 - D0) _]
            rw [mul_assoc (1 - D0) P.Rload (1 - D0), mul_comm P.Rload (1 - D0), ← mul_assoc (1 - D0) (1 - D0) P.Rload]
      _ = P.Vin := mul_div_cancel_left P.Vin hSqNe
      _ = (P.Vin / (1 - D0)) * (1 - D0) := (div_mul_cancel P.Vin h1mD0).symm

  have hI0formula : I0 = V0 / ((1 - D0) * P.Rload) := by
    apply (eq_div_iff_mul_eq (mul_ne_zero h1mD0 hRload)).mpr
    rw [mul_comm (1 - D0) P.Rload, mul_assoc P.Rload (1 - D0) I0, hI0rel]
    exact mul_div_cancel_left V0 hRload

  have hMidI : (I0 + I1) / 2 = I0 + (((dD * P.dt) * V0) / (2 * P.L)) := by
    have hI1eq : I1 = I0 + ((dD * P.dt) * V0) / P.L := by
      rw [← hIstep, add_comm I0 (I1 - I0), sub_add_cancel]
    rw [hI1eq]
    apply (m149_div_eq_iff two_ne_zero).mpr
    rw [mul_add 2 I0 _]
    have h2I0 : 2 * I0 = I0 + I0 := by
      show ((1 : F) + 1) * I0 = I0 + I0
      rw [add_mul, one_mul]
    rw [h2I0, ← add_assoc I0 I0 _]
    have hHalfL : 2 * (((dD * P.dt) * V0) / (2 * P.L)) = ((dD * P.dt) * V0) / P.L := by
      apply (eq_div_iff_mul_eq hL).mpr
      rw [← mul_assoc P.L 2 _, mul_comm P.L 2]
      exact mul_div_cancel_left _ (mul_ne_zero two_ne_zero hL)
    rw [hHalfL]

  have hDenNe : (2 * P.L) * ((1 - D0) * P.Rload) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hL) (mul_ne_zero h1mD0 hRload)

  have hCapFact : m149_boostCycle1CapI P D0 D1 =
      -((dD * V0) * (2 * P.L - ((1 - D0) * (1 - D1) * P.Rload) * P.dt)) /
        ((2 * P.L) * ((1 - D0) * P.Rload)) := by
    dsimp only [m149_boostCycle1CapI]
    change (1 - D1) * ((I0 + I1) / 2) - V0 / P.Rload = _
    rw [hMidI, mul_add (1 - D1) I0 _, ← hI0rel]
    have hSteal : ((1 - D1) * I0 + (1 - D1) * (((dD * P.dt) * V0) / (2 * P.L))) - (1 - D0) * I0 =
        (1 - D1) * (((dD * P.dt) * V0) / (2 * P.L)) - dD * I0 := by
      have hDiff1 : (1 - D0) - (1 - D1) = dD := by
        dsimp only [D1]
        rw [sub_eq_add_neg (1 - D0) (1 - (D0 + dD))]
        rw [sub_eq_add_neg 1 D0, sub_eq_add_neg 1 (D0 + dD), neg_add 1 (-(D0 + dD)), neg_neg]
        rw [add_add_add_comm 1 (-D0) (-1) (D0 + dD), add_neg_cancel, zero_add]
        rw [← add_assoc (-D0) D0 dD, neg_add_cancel, zero_add]
      have hD0I0 : (1 - D0) * I0 = (1 - D1) * I0 + dD * I0 := by
        rw [← add_mul, ← hDiff1, add_comm (1 - D1) _, sub_add_cancel]
      rw [hD0I0]
      rw [sub_eq_add_neg ((1 - D1) * I0 + _) ((1 - D1) * I0 + dD * I0), neg_add]
      rw [add_add_add_comm ((1 - D1) * I0) _ (-((1 - D1) * I0)) (-(dD * I0))]
      rw [add_neg_cancel, zero_add, ← sub_eq_add_neg]
    rw [hSteal, hI0formula]
    apply (eq_div_iff_mul_eq hDenNe).mpr
    rw [mul_sub]
    have hLeft1 : ((2 * P.L) * ((1 - D0) * P.Rload)) *
        ((1 - D1) * (((dD * P.dt) * V0) / (2 * P.L))) =
        (dD * V0) * (((1 - D0) * (1 - D1) * P.Rload) * P.dt) := by
      rw [m149_mul_div_assoc (1 - D1) ((dD * P.dt) * V0) (2 * P.L)]
      rw [mul_comm (2 * P.L) ((1 - D0) * P.Rload), mul_assoc ((1 - D0) * P.Rload) (2 * P.L) _]
      rw [mul_div_cancel_left _ (mul_ne_zero two_ne_zero hL)]
      -- Now pure commutative-associative product of (1-D0), P.Rload, (1-D1), dD, P.dt, V0
      calc
        ((1 - D0) * P.Rload) * ((1 - D1) * ((dD * P.dt) * V0))
          = (((1 - D0) * (1 - D1)) * P.Rload) * ((dD * V0) * P.dt) := by
              rw [← mul_assoc ((1 - D0) * P.Rload) (1 - D1) _]
              rw [mul_assoc (1 - D0) P.Rload (1 - D1), mul_comm P.Rload (1 - D1), ← mul_assoc (1 - D0) (1 - D1) P.Rload]
              rw [mul_assoc dD P.dt V0, mul_comm P.dt V0, ← mul_assoc dD V0 P.dt]
        _ = (dD * V0) * (((1 - D0) * (1 - D1) * P.Rload) * P.dt) := by
              rw [← mul_assoc (((1 - D0) * (1 - D1)) * P.Rload) (dD * V0) P.dt]
              rw [mul_comm (((1 - D0) * (1 - D1)) * P.Rload) (dD * V0), mul_assoc (dD * V0) _ P.dt]
    have hLeft2 : ((2 * P.L) * ((1 - D0) * P.Rload)) * (dD * (V0 / ((1 - D0) * P.Rload))) =
        (dD * V0) * (2 * P.L) := by
      rw [m149_mul_div_assoc dD V0 ((1 - D0) * P.Rload)]
      rw [mul_assoc (2 * P.L) ((1 - D0) * P.Rload) _, mul_div_cancel_left _ (mul_ne_zero h1mD0 hRload)]
      rw [mul_comm (2 * P.L) (dD * V0)]
    rw [hLeft1, hLeft2, ← mul_sub (dD * V0)]
    rw [← neg_sub (2 * P.L) (((1 - D0) * (1 - D1) * P.Rload) * P.dt), mul_neg]

  exact ⟨hIstep, hCapFact⟩

-- ============================================================================
-- THEOREM 4: EMERGENT MANDATORY BOOST STEP-UP VOLTAGE UNDERSHOOT (RHPZ BOUND)
-- ============================================================================
theorem m149_emergent_duty_step_up_mandatory_initial_voltage_undershoot
    {F : Type u} [OrderedField F]
    (P : m149_BoostParams F) (D0 dD : F)
    (hVin : (0 : F) < P.Vin)
    (hL : (0 : F) < P.L)
    (hC : (0 : F) < P.C)
    (hRload : (0 : F) < P.Rload)
    (hDt : (0 : F) < P.dt)
    (hdD : (0 : F) < dD)
    (hD1lt1 : D0 + dD < 1) :
    let D1 := D0 + dD
    let V0 := m149_boostSteadyV P.Vin D0
    let V1ss := m149_boostSteadyV P.Vin D1
    let I0 := m149_boostSteadyI P.Vin P.Rload D0
    let I1 := m149_boostCycle1I P D0 D1
    let V1 := m149_boostCycle1V P D0 D1
    V0 < V1ss ∧
    I0 < I1 ∧
    (P.dt < (2 * P.L) / (((1 - D0) * (1 - D1)) * P.Rload) ↔ V1 < V0) := by
  let D1 := D0 + dD
  have h1mD1pos : (0 : F) < 1 - D1 := sub_pos_of_lt hD1lt1
  have hD0ltD1 : D0 < D1 := by
    apply lt_of_sub_pos
    dsimp only [D1]
    rw [add_comm D0 dD, add_sub_cancel]
    exact hdD
  have hD0lt1 : D0 < 1 := OrderedField.lt_trans hD0ltD1 hD1lt1
  have h1mD0pos : (0 : F) < 1 - D0 := sub_pos_of_lt hD0lt1
  have hLne : P.L ≠ 0 := ne_of_gt hL
  have hRne : P.Rload ≠ 0 := ne_of_gt hRload
  have h1mD0ne : 1 - D0 ≠ 0 := ne_of_gt h1mD0pos

  have hBot := m149_inductor_kinetic_energy_bottleneck_deficit_identity
    hVin hL hRload hdD hD1lt1
  have hFac := m149_duty_step_cycle1_capacitor_current_factorization P D0 dD hLne hRne h1mD0ne

  let V0 := m149_boostSteadyV P.Vin D0
  let I0 := m149_boostSteadyI P.Vin P.Rload D0
  let I1 := m149_boostCycle1I P D0 D1
  let V1 := m149_boostCycle1V P D0 D1

  have hV0pos : (0 : F) < V0 := div_pos hVin h1mD0pos
  have hI0ltI1 : I0 < I1 := by
    apply lt_of_sub_pos
    rw [hFac.1]
    exact div_pos (OrderedField.mul_pos (OrderedField.mul_pos hdD hDt) hV0pos) hL

  have hCoeffPos : (0 : F) < ((1 - D0) * (1 - D1)) * P.Rload :=
    OrderedField.mul_pos (OrderedField.mul_pos h1mD0pos h1mD1pos) hRload
  have hDenCapPos : (0 : F) < (2 * P.L) * ((1 - D0) * P.Rload) :=
    OrderedField.mul_pos (OrderedField.mul_pos two_pos hL) (OrderedField.mul_pos h1mD0pos hRload)

  have hV0subV1 : V0 - V1 =
      (P.dt * (((dD * V0) * (2 * P.L - (((1 - D0) * (1 - D1)) * P.Rload) * P.dt)) /
        ((2 * P.L) * ((1 - D0) * P.Rload)))) / P.C := by
    dsimp only [V1, m149_boostCycle1V]
    change V0 - (V0 + (P.dt * m149_boostCycle1CapI P D0 D1) / P.C) = _
    have hSubAdd : ∀ (A B : F), A - (A + B) = -B := by
      intro A B
      rw [sub_eq_add_neg A (A + B), neg_add, ← add_assoc, add_neg_cancel, zero_add]
    have hFac2 : m149_boostCycle1CapI P D0 D1 =
        -((dD * V0) * (2 * P.L - (((1 - D0) * (1 - D1)) * P.Rload) * P.dt)) /
          ((2 * P.L) * ((1 - D0) * P.Rload)) := hFac.2
    rw [hSubAdd, hFac2, ← m149_neg_div, ← mul_neg, m149_neg_div, neg_neg]

  have hIff : P.dt < (2 * P.L) / (((1 - D0) * (1 - D1)) * P.Rload) ↔ V1 < V0 := by
    constructor
    · intro hDtBound
      have hMulLt := mul_lt_mul_of_pos_left hDtBound hCoeffPos
      rw [mul_div_cancel_left _ (ne_of_gt hCoeffPos)] at hMulLt
      rw [mul_comm (((1 - D0) * (1 - D1)) * P.Rload) P.dt] at hMulLt
      have hCorePos : (0 : F) < 2 * P.L - (P.dt * (((1 - D0) * (1 - D1)) * P.Rload)) :=
        sub_pos_of_lt hMulLt
      rw [mul_comm P.dt (((1 - D0) * (1 - D1)) * P.Rload)] at hCorePos
      apply lt_of_sub_pos
      rw [hV0subV1]
      exact div_pos
        (OrderedField.mul_pos hDt
          (div_pos
            (OrderedField.mul_pos (OrderedField.mul_pos hdD hV0pos) hCorePos)
            hDenCapPos))
        hC
    · intro hUndershoot
      have hDipPos : (0 : F) < V0 - V1 := sub_pos_of_lt hUndershoot
      rw [hV0subV1] at hDipPos
      have hStep1 := mul_lt_mul_of_pos_right hDipPos hC
      rw [zero_mul, div_mul_cancel _ (ne_of_gt hC)] at hStep1
      have hStep2 := mul_lt_mul_of_pos_left hStep1 (inv_pos hDt)
      rw [mul_zero, ← mul_assoc (inv P.dt) P.dt _, inv_mul_cancel (ne_of_gt hDt), one_mul] at hStep2
      have hStep3 := mul_lt_mul_of_pos_right hStep2 hDenCapPos
      rw [zero_mul, div_mul_cancel _ (ne_of_gt hDenCapPos)] at hStep3
      have hStep4 := mul_lt_mul_of_pos_left hStep3 (inv_pos (OrderedField.mul_pos hdD hV0pos))
      rw [mul_zero, ← mul_assoc (inv (dD * V0)) (dD * V0) _,
          inv_mul_cancel (ne_of_gt (OrderedField.mul_pos hdD hV0pos)), one_mul] at hStep4
      have hProdLt : (((1 - D0) * (1 - D1)) * P.Rload) * P.dt < 2 * P.L :=
        lt_of_sub_pos hStep4
      have hDivLt := mul_lt_mul_of_pos_right hProdLt (inv_pos hCoeffPos)
      rw [mul_comm (((1 - D0) * (1 - D1)) * P.Rload) P.dt,
          mul_assoc P.dt _ (inv _),
          mul_inv_cancel (ne_of_gt hCoeffPos), mul_one,
          ← div_eq_mul_inv (2 * P.L) _] at hDivLt
      exact hDivLt

  exact ⟨hBot.2.2.2.1, hI0ltI1, hIff⟩

-- ============================================================================
-- THEOREM 5: STIFF-INDUCTOR EXACT VOLTAGE DIP & FINITE-L ENVELOPE BOUND
-- ============================================================================
theorem m149_stiff_inductor_exact_voltage_dip_formula
    {F : Type u} [OrderedField F]
    (P : m149_BoostParams F) (D0 dD : F)
    (hVin : (0 : F) < P.Vin)
    (hL : (0 : F) < P.L)
    (hC : (0 : F) < P.C)
    (hRload : (0 : F) < P.Rload)
    (hDt : (0 : F) < P.dt)
    (hdD : (0 : F) < dD)
    (hD1lt1 : D0 + dD < 1) :
    let D1 := D0 + dD
    let V0 := m149_boostSteadyV P.Vin D0
    let I0 := m149_boostSteadyI P.Vin P.Rload D0
    let V1 := m149_boostCycle1V P D0 D1
    let V1stiff := m149_boostStiffCycle1V P D0 D1
    V0 - V1stiff = ((dD * P.dt) * I0) / P.C ∧
    (0 : F) < V0 - V1stiff ∧
    V1 - V1stiff = (((1 - D1) * dD * sq P.dt) * V0) / ((2 * P.L) * P.C) ∧
    V1stiff < V1 := by
  let D1 := D0 + dD
  have h1mD1pos : (0 : F) < 1 - D1 := sub_pos_of_lt hD1lt1
  have hD0lt1 : D0 < 1 := OrderedField.lt_trans
    (lt_of_sub_pos (by rw [add_comm D0 dD, add_sub_cancel]; exact hdD))
    hD1lt1
  have h1mD0pos : (0 : F) < 1 - D0 := sub_pos_of_lt hD0lt1
  have h1mD0ne : 1 - D0 ≠ 0 := ne_of_gt h1mD0pos
  have hRne : P.Rload ≠ 0 := ne_of_gt hRload
  have hLne : P.L ≠ 0 := ne_of_gt hL
  have hCne : P.C ≠ 0 := ne_of_gt hC

  let V0 := m149_boostSteadyV P.Vin D0
  let I0 := m149_boostSteadyI P.Vin P.Rload D0
  let I1 := m149_boostCycle1I P D0 D1
  let V1 := m149_boostCycle1V P D0 D1
  let V1stiff := m149_boostStiffCycle1V P D0 D1

  have hI0rel : V0 / P.Rload = (1 - D0) * I0 := by
    dsimp only [I0, V0, m149_boostSteadyI, m149_boostSteadyV]
    apply Eq.symm
    apply (eq_div_iff_mul_eq hRne).mpr
    apply eq_of_mul_right_cancel h1mD0ne
    have hSqNe : sq (1 - D0) * P.Rload ≠ 0 :=
      mul_ne_zero (mul_ne_zero h1mD0ne h1mD0ne) hRne
    calc
      (P.Rload * ((1 - D0) * (P.Vin / (sq (1 - D0) * P.Rload)))) * (1 - D0)
        = (sq (1 - D0) * P.Rload) * (P.Vin / (sq (1 - D0) * P.Rload)) := by
            dsimp only [sq]
            rw [mul_comm _ (1 - D0), ← mul_assoc (1 - D0) P.Rload _]
            rw [← mul_assoc ((1 - D0) * P.Rload) (1 - D0) _]
            rw [mul_assoc (1 - D0) P.Rload (1 - D0), mul_comm P.Rload (1 - D0), ← mul_assoc (1 - D0) (1 - D0) P.Rload]
      _ = P.Vin := mul_div_cancel_left P.Vin hSqNe
      _ = (P.Vin / (1 - D0)) * (1 - D0) := (div_mul_cancel P.Vin h1mD0ne).symm

  have hStiffCapI : (1 - D1) * I0 - V0 / P.Rload = -(dD * I0) := by
    rw [hI0rel, ← sub_mul]
    have hSubD : (1 - D1) - (1 - D0) = -dD := by
      change (1 - (D0 + dD)) - (1 - D0) = -dD
      rw [sub_eq_add_neg (1 - (D0 + dD)) (1 - D0)]
      rw [sub_eq_add_neg 1 (D0 + dD), sub_eq_add_neg 1 D0, neg_add 1 (-D0), neg_neg]
      rw [neg_add D0 dD, add_add_add_comm 1 (-D0 + -dD) (-1) D0, add_neg_cancel, zero_add]
      rw [add_comm (-D0) (-dD), add_assoc (-dD) (-D0) D0, neg_add_cancel, add_zero]
    rw [hSubD, neg_mul]

  have hStiffDip : V0 - V1stiff = ((dD * P.dt) * I0) / P.C := by
    dsimp only [V1stiff, m149_boostStiffCycle1V]
    change V0 - (V0 + (P.dt * ((1 - D1) * I0 - V0 / P.Rload)) / P.C) = _
    have hSubAdd : ∀ (A B : F), A - (A + B) = -B := by
      intro A B
      rw [sub_eq_add_neg A (A + B), neg_add, ← add_assoc, add_neg_cancel, zero_add]
    rw [hSubAdd, hStiffCapI, mul_neg, m149_neg_div, neg_neg]
    rw [← mul_assoc P.dt dD I0, mul_comm P.dt dD]

  have hI0pos : (0 : F) < I0 :=
    div_pos hVin (OrderedField.mul_pos (OrderedField.mul_pos h1mD0pos h1mD0pos) hRload)
  have hDipPos : (0 : F) < V0 - V1stiff := by
    rw [hStiffDip]
    exact div_pos (OrderedField.mul_pos (OrderedField.mul_pos hdD hDt) hI0pos) hC

  have hIstep : I1 - I0 = ((dD * P.dt) * V0) / P.L :=
    (m149_duty_step_cycle1_capacitor_current_factorization P D0 dD hLne hRne h1mD0ne).1
  have hMidDiff : (I0 + I1) / 2 - I0 = ((dD * P.dt) * V0) / (2 * P.L) := by
    have hI1eq : I1 = I0 + ((dD * P.dt) * V0) / P.L := by
      rw [← hIstep, add_comm I0 (I1 - I0), sub_add_cancel]
    rw [hI1eq]
    apply (eq_div_iff_mul_eq (mul_ne_zero two_ne_zero hLne)).mpr
    calc
      (2 * P.L) * (((I0 + (I0 + ((dD * P.dt) * V0) / P.L)) / 2) - I0)
        = P.L * (2 * (((I0 + (I0 + ((dD * P.dt) * V0) / P.L)) / 2) - I0)) := by
            rw [mul_comm 2 P.L, mul_assoc]
      _ = P.L * (((dD * P.dt) * V0) / P.L) := by
            rw [mul_sub 2 _ I0, mul_div_cancel_left _ two_ne_zero]
            have h2I0 : 2 * I0 = I0 + I0 := by
              show ((1 : F) + 1) * I0 = I0 + I0
              rw [add_mul, one_mul]
            rw [h2I0, ← add_assoc I0 I0 _, add_comm (I0 + I0) _, add_sub_cancel]
      _ = (dD * P.dt) * V0 := mul_div_cancel_left _ hLne

  have hVdiff : V1 - V1stiff = (((1 - D1) * dD * sq P.dt) * V0) / ((2 * P.L) * P.C) := by
    dsimp only [V1, V1stiff, m149_boostCycle1V, m149_boostStiffCycle1V, m149_boostCycle1CapI]
    change (V0 + (P.dt * ((1 - D1) * ((I0 + I1) / 2) - V0 / P.Rload)) / P.C) -
      (V0 + (P.dt * ((1 - D1) * I0 - V0 / P.Rload)) / P.C) = _
    have hCancelV0 : ∀ (A X Y : F), (A + X) - (A + Y) = X - Y := by
      intro A X Y
      rw [sub_eq_add_neg (A + X) (A + Y), neg_add, add_add_add_comm, add_neg_cancel, zero_add, ← sub_eq_add_neg]
    rw [hCancelV0]
    rw [div_eq_mul_inv (P.dt * _) P.C, div_eq_mul_inv (P.dt * _) P.C, ← sub_mul, ← div_eq_mul_inv]
    rw [← mul_sub P.dt _ _]
    have hCancelLoad : ∀ (U W Z : F), (U - Z) - (W - Z) = U - W := by
      intro U W Z
      rw [sub_eq_add_neg (U - Z) (W - Z), sub_eq_add_neg U Z, sub_eq_add_neg W Z]
      rw [neg_add, neg_neg, add_add_add_comm, neg_add_cancel, add_zero, ← sub_eq_add_neg]
    rw [hCancelLoad, ← mul_sub (1 - D1), hMidDiff]
    rw [m149_mul_div_assoc (1 - D1) _ (2 * P.L), m149_mul_div_assoc P.dt _ (2 * P.L)]
    rw [m149_div_div _ (mul_ne_zero two_ne_zero hLne) hCne]
    dsimp only [sq]
    have hNum : P.dt * ((1 - D1) * ((dD * P.dt) * V0)) =
        (((1 - D1) * dD) * (P.dt * P.dt)) * V0 := by
      rw [← mul_assoc (1 - D1) (dD * P.dt) V0, ← mul_assoc P.dt ((1 - D1) * (dD * P.dt)) V0]
      rw [← mul_assoc (1 - D1) dD P.dt, mul_comm P.dt (((1 - D1) * dD) * P.dt), mul_assoc ((1 - D1) * dD) P.dt P.dt]
    rw [hNum]

  have hV0pos : (0 : F) < V0 := div_pos hVin h1mD0pos
  have hStiffLt : V1stiff < V1 := by
    apply lt_of_sub_pos
    rw [hVdiff]
    exact div_pos
      (OrderedField.mul_pos
        (OrderedField.mul_pos
          (OrderedField.mul_pos h1mD1pos hdD)
          (OrderedField.mul_pos hDt hDt))
        hV0pos)
      (OrderedField.mul_pos (OrderedField.mul_pos two_pos hL) hC)

  exact ⟨hStiffDip, hDipPos, hVdiff, hStiffLt⟩

-- ============================================================================
-- THEOREM 6: BUCK CONVERTER MONOTONIC MINIMUM-PHASE CONTRAST (ZERO UNDERSHOOT)
-- ============================================================================
theorem m149_buck_converter_monotonic_minimum_phase_contrast
    {F : Type u} [OrderedField F]
    (P : m149_BoostParams F) (D0 dD : F)
    (hVin : (0 : F) < P.Vin)
    (hL : (0 : F) < P.L)
    (hC : (0 : F) < P.C)
    (hDt : (0 : F) < P.dt)
    (hdD : (0 : F) < dD) :
    let D1 := D0 + dD
    let V0 := m149_buckSteadyV P.Vin D0
    let V1ss := m149_buckSteadyV P.Vin D1
    let I0 := m149_buckSteadyI P.Vin P.Rload D0
    let I1 := m149_buckCycle1I P D0 D1
    let V1 := m149_buckCycle1V P D0 D1
    V0 < V1ss ∧
    I1 - I0 = ((dD * P.dt) * P.Vin) / P.L ∧
    V1 - V0 = ((dD * sq P.dt) * P.Vin) / ((2 * P.L) * P.C) ∧
    I0 < I1 ∧
    V0 < V1 := by
  let D1 := D0 + dD
  let V0 := m149_buckSteadyV P.Vin D0
  let V1ss := m149_buckSteadyV P.Vin D1
  let I0 := m149_buckSteadyI P.Vin P.Rload D0
  let I1 := m149_buckCycle1I P D0 D1
  let V1 := m149_buckCycle1V P D0 D1

  have hLne : P.L ≠ 0 := ne_of_gt hL
  have hCne : P.C ≠ 0 := ne_of_gt hC

  have hVssLt : V0 < V1ss := by
    apply lt_of_sub_pos
    dsimp only [V0, V1ss, m149_buckSteadyV, D1]
    rw [add_mul D0 dD P.Vin, add_comm (D0 * P.Vin) (dD * P.Vin), add_sub_cancel]
    exact OrderedField.mul_pos hdD hVin

  have hBuckFlux : D1 * (P.Vin - V0) + (1 - D1) * (-V0) = dD * P.Vin := by
    dsimp only [V0, m149_buckSteadyV, D1]
    rw [mul_sub (D0 + dD) P.Vin (D0 * P.Vin), mul_neg (1 - (D0 + dD)) (D0 * P.Vin)]
    rw [sub_eq_add_neg ((D0 + dD) * P.Vin) ((D0 + dD) * (D0 * P.Vin))]
    rw [add_assoc ((D0 + dD) * P.Vin) (-((D0 + dD) * (D0 * P.Vin))) (-((1 - (D0 + dD)) * (D0 * P.Vin)))]
    rw [← neg_add, ← add_mul (D0 + dD) (1 - (D0 + dD)) (D0 * P.Vin)]
    rw [add_comm (D0 + dD) (1 - (D0 + dD)), sub_add_cancel, one_mul]
    rw [add_mul D0 dD P.Vin, add_comm (D0 * P.Vin) (dD * P.Vin), ← sub_eq_add_neg, add_sub_cancel]

  have hIstep : I1 - I0 = ((dD * P.dt) * P.Vin) / P.L := by
    dsimp only [I1, m149_buckCycle1I]
    change (I0 + (P.dt * (D1 * (P.Vin - V0) + (1 - D1) * (-V0))) / P.L) - I0 = _
    rw [add_comm I0 _, add_sub_cancel, hBuckFlux]
    rw [← mul_assoc P.dt dD P.Vin, mul_comm P.dt dD]

  have hI0eqLoad : I0 = V0 / P.Rload := rfl

  have hMidSub : (I0 + I1) / 2 - V0 / P.Rload = ((dD * P.dt) * P.Vin) / (2 * P.L) := by
    rw [← hI0eqLoad]
    have hI1eq : I1 = I0 + ((dD * P.dt) * P.Vin) / P.L := by
      rw [← hIstep, add_comm I0 (I1 - I0), sub_add_cancel]
    rw [hI1eq]
    apply (eq_div_iff_mul_eq (mul_ne_zero two_ne_zero hLne)).mpr
    calc
      (2 * P.L) * (((I0 + (I0 + ((dD * P.dt) * P.Vin) / P.L)) / 2) - I0)
        = P.L * (2 * (((I0 + (I0 + ((dD * P.dt) * P.Vin) / P.L)) / 2) - I0)) := by
            rw [mul_comm 2 P.L, mul_assoc]
      _ = P.L * (((dD * P.dt) * P.Vin) / P.L) := by
            rw [mul_sub 2 _ I0, mul_div_cancel_left _ two_ne_zero]
            have h2I0 : 2 * I0 = I0 + I0 := by
              show ((1 : F) + 1) * I0 = I0 + I0
              rw [add_mul, one_mul]
            rw [h2I0, ← add_assoc I0 I0 _, add_comm (I0 + I0) _, add_sub_cancel]
      _ = (dD * P.dt) * P.Vin := mul_div_cancel_left _ hLne

  have hVstep : V1 - V0 = ((dD * sq P.dt) * P.Vin) / ((2 * P.L) * P.C) := by
    dsimp only [V1, m149_buckCycle1V]
    change (V0 + (P.dt * (((I0 + I1) / 2) - V0 / P.Rload)) / P.C) - V0 = _
    rw [add_comm V0 _, add_sub_cancel, hMidSub]
    rw [m149_mul_div_assoc P.dt _ (2 * P.L), m149_div_div _ (mul_ne_zero two_ne_zero hLne) hCne]
    dsimp only [sq]
    rw [← mul_assoc P.dt (dD * P.dt) P.Vin, mul_comm P.dt (dD * P.dt), mul_assoc dD P.dt P.dt]

  have hIlt : I0 < I1 := by
    apply lt_of_sub_pos
    rw [hIstep]
    exact div_pos (OrderedField.mul_pos (OrderedField.mul_pos hdD hDt) hVin) hL

  have hVlt : V0 < V1 := by
    apply lt_of_sub_pos
    rw [hVstep]
    exact div_pos
      (OrderedField.mul_pos (OrderedField.mul_pos hdD (OrderedField.mul_pos hDt hDt)) hVin)
      (OrderedField.mul_pos (OrderedField.mul_pos two_pos hL) hC)

  exact ⟨hVssLt, hIstep, hVstep, hIlt, hVlt⟩

-- ============================================================================
-- THEOREM 7: TRI-STATE BOOST STEADY-STATE GAIN, POWER & MONOTONICITY
-- ============================================================================
theorem m149_tristate_steady_state_gain_and_monotonicity
    {F : Type u} [OrderedField F]
    {Vin Vout IL Rload Don Doff Dfree dt dD : F}
    (hDt : dt ≠ 0)
    (hDoffPos : (0 : F) < Doff)
    (hRload : Rload ≠ 0)
    (hPartition : (Don + Doff) + Dfree = 1)
    (hTriFluxBal :
      (Don * dt) * Vin + (Doff * dt) * (Vin - Vout) + (Dfree * dt) * 0 = 0)
    (hTriChargeBal :
      (Don * dt) * (-(Vout / Rload)) + (Doff * dt) * (IL - Vout / Rload) +
        (Dfree * dt) * (-(Vout / Rload)) = 0) :
    Vout = m149_triSteadyV Vin Don Doff ∧
    IL = m149_triSteadyI Vin Rload Don Doff ∧
    Vin * ((Don + Doff) * IL) = sq Vout / Rload ∧
    ((0 : F) < Vin → (0 : F) < dD →
      m149_triSteadyV Vin Don Doff < m149_triSteadyV Vin (Don + dD) Doff) := by
  have hDoffNe : Doff ≠ 0 := ne_of_gt hDoffPos

  have hFlux1 : ((Don + Doff) * Vin - Doff * Vout) * dt = 0 := by
    have hF := hTriFluxBal
    rw [mul_zero, add_zero] at hF
    calc
      ((Don + Doff) * Vin - Doff * Vout) * dt
        = (Don * Vin + (Doff * Vin - Doff * Vout)) * dt := by
            rw [add_mul Don Doff Vin, sub_eq_add_neg, add_assoc, ← sub_eq_add_neg]
      _ = (Don * dt) * Vin + (Doff * dt) * (Vin - Vout) := by
            rw [← mul_sub Doff Vin Vout, add_mul]
            rw [mul_assoc Don Vin dt, mul_comm Vin dt, ← mul_assoc Don dt Vin]
            rw [mul_assoc Doff (Vin - Vout) dt, mul_comm (Vin - Vout) dt, ← mul_assoc Doff dt _]
      _ = 0 := hF
  have hFlux2 : (Don + Doff) * Vin = Doff * Vout := by
    apply sub_eq_zero_iff.mp
    apply eq_of_mul_right_cancel hDt
    rw [hFlux1, zero_mul]
  have hVout : Vout = m149_triSteadyV Vin Don Doff := by
    dsimp only [m149_triSteadyV]
    exact (eq_div_iff_mul_eq hDoffNe).mpr hFlux2.symm

  have hChg1 : (Doff * IL - Vout / Rload) * dt = 0 := by
    let Iq := Vout / Rload
    have hC := hTriChargeBal
    have hFactorDt :
        (Don * dt) * (-Iq) + (Doff * dt) * (IL - Iq) + (Dfree * dt) * (-Iq) =
        ((Don * (-Iq) + Doff * (IL - Iq)) + Dfree * (-Iq)) * dt := by
      rw [add_mul, add_mul]
      rw [mul_assoc Don (-Iq) dt, mul_comm (-Iq) dt, ← mul_assoc Don dt (-Iq)]
      rw [mul_assoc Doff (IL - Iq) dt, mul_comm (IL - Iq) dt, ← mul_assoc Doff dt (IL - Iq)]
      rw [mul_assoc Dfree (-Iq) dt, mul_comm (-Iq) dt, ← mul_assoc Dfree dt (-Iq)]
    change (Don * dt) * (-Iq) + (Doff * dt) * (IL - Iq) + (Dfree * dt) * (-Iq) = 0 at hC
    rw [hFactorDt] at hC
    have hSumD : (Don * (-Iq) + Doff * (IL - Iq)) + Dfree * (-Iq) = Doff * IL - Iq := by
      rw [mul_sub Doff IL Iq, sub_eq_add_neg (Doff * IL) (Doff * Iq), ← mul_neg Doff Iq]
      rw [add_comm (Don * (-Iq)) (Doff * IL + Doff * (-Iq))]
      rw [add_assoc (Doff * IL) (Doff * (-Iq)) (Don * (-Iq))]
      rw [add_comm (Doff * (-Iq)) (Don * (-Iq)), ← add_mul Don Doff (-Iq)]
      rw [add_assoc (Doff * IL) ((Don + Doff) * (-Iq)) (Dfree * (-Iq)), ← add_mul (Don + Doff) Dfree (-Iq)]
      rw [hPartition, one_mul, ← sub_eq_add_neg]
    rw [← hSumD]
    exact hC
  have hChg2 : Doff * IL = Vout / Rload := by
    apply sub_eq_zero_iff.mp
    apply eq_of_mul_right_cancel hDt
    rw [hChg1, zero_mul]
  have hIL : IL = m149_triSteadyI Vin Rload Don Doff := by
    dsimp only [m149_triSteadyI]
    have hIL1 : IL = (Vout / Rload) / Doff := (eq_div_iff_mul_eq hDoffNe).mpr hChg2
    rw [hIL1, hVout]
    dsimp only [m149_triSteadyV]
    rw [m149_div_div _ hDoffNe hRload, m149_div_div _ (mul_ne_zero hDoffNe hRload) hDoffNe]
    have hDenEq : (Doff * Rload) * Doff = sq Doff * Rload := by
      dsimp only [sq]
      rw [mul_assoc Doff Rload Doff, mul_comm Rload Doff, ← mul_assoc]
    rw [hDenEq]

  have hPow : Vin * ((Don + Doff) * IL) = sq Vout / Rload := by
    calc
      Vin * ((Don + Doff) * IL)
        = ((Don + Doff) * Vin) * IL := by
            rw [← mul_assoc Vin (Don + Doff) IL, mul_comm Vin (Don + Doff)]
      _ = (Doff * Vout) * IL := by rw [hFlux2]
      _ = Vout * (Doff * IL) := by
            rw [mul_comm Doff Vout, mul_assoc Vout Doff IL]
      _ = Vout * (Vout / Rload) := by rw [hChg2]
      _ = sq Vout / Rload := by
            dsimp only [sq]
            exact m149_mul_div_assoc Vout Vout Rload

  have hMono : (0 : F) < Vin → (0 : F) < dD →
      m149_triSteadyV Vin Don Doff < m149_triSteadyV Vin (Don + dD) Doff := by
    intro hVinPos hdDpos
    apply lt_of_sub_pos
    dsimp only [m149_triSteadyV]
    rw [div_eq_mul_inv (((Don + dD) + Doff) * Vin) Doff,
        div_eq_mul_inv ((Don + Doff) * Vin) Doff,
        ← sub_mul, ← div_eq_mul_inv, ← sub_mul]
    have hDiffDon : ((Don + dD) + Doff) - (Don + Doff) = dD := by
      rw [add_assoc Don dD Doff, add_comm dD Doff, ← add_assoc Don Doff dD]
      rw [add_comm (Don + Doff) dD, add_sub_cancel]
    rw [hDiffDon]
    exact div_pos (OrderedField.mul_pos hdDpos hVinPos) hDoffPos

  exact ⟨hVout, hIL, hPow, hMono⟩

-- ============================================================================
-- THEOREM 8: TRI-STATE FREEWHEELING BOOST COMPLETE RHPZ UNDERSHOOT ELIMINATION
-- ============================================================================
theorem m149_tristate_freewheeling_boost_complete_rhpz_undershoot_elimination
    {F : Type u} [OrderedField F]
    (P : m149_BoostParams F) (Don0 Doff Dfree0 dD : F)
    (hVin : (0 : F) < P.Vin)
    (hL : (0 : F) < P.L)
    (hC : (0 : F) < P.C)
    (hRload : (0 : F) < P.Rload)
    (hDt : (0 : F) < P.dt)
    (hDoff : (0 : F) < Doff)
    (hdD : (0 : F) < dD)
    (hFreeAvail : dD ≤ Dfree0)
    (hPart0 : (Don0 + Doff) + Dfree0 = 1) :
    let Don1 := Don0 + dD
    let Dfree1 := Dfree0 - dD
    let V0 := m149_triSteadyV P.Vin Don0 Doff
    let V1ss := m149_triSteadyV P.Vin Don1 Doff
    let I0 := m149_triSteadyI P.Vin P.Rload Don0 Doff
    let I1 := m149_triCycle1I P Don0 Don1 Doff
    let V1 := m149_triCycle1V P Don0 Don1 Doff
    (Don1 + Doff) + Dfree1 = 1 ∧
    (0 : F) ≤ Dfree1 ∧
    V0 < V1ss ∧
    I1 - I0 = ((dD * P.dt) * P.Vin) / P.L ∧
    V1 - V0 = ((Doff * dD * sq P.dt) * P.Vin) / ((2 * P.L) * P.C) ∧
    I0 < I1 ∧
    V0 < V1 := by
  let Don1 := Don0 + dD
  let Dfree1 := Dfree0 - dD
  let V0 := m149_triSteadyV P.Vin Don0 Doff
  let V1ss := m149_triSteadyV P.Vin Don1 Doff
  let I0 := m149_triSteadyI P.Vin P.Rload Don0 Doff
  let I1 := m149_triCycle1I P Don0 Don1 Doff
  let V1 := m149_triCycle1V P Don0 Don1 Doff

  have hDoffNe : Doff ≠ 0 := ne_of_gt hDoff
  have hRne : P.Rload ≠ 0 := ne_of_gt hRload
  have hLne : P.L ≠ 0 := ne_of_gt hL
  have hCne : P.C ≠ 0 := ne_of_gt hC

  have hPart1 : (Don1 + Doff) + Dfree1 = 1 := by
    dsimp only [Don1, Dfree1]
    rw [add_assoc Don0 dD Doff, add_comm dD Doff, ← add_assoc Don0 Doff dD]
    rw [add_assoc (Don0 + Doff) dD (Dfree0 - dD), add_comm dD (Dfree0 - dD), sub_add_cancel]
    exact hPart0

  have hFreeNN : (0 : F) ≤ Dfree1 := hyst_sub_nonneg_iff.mpr hFreeAvail

  have hVssLt : V0 < V1ss := by
    apply lt_of_sub_pos
    dsimp only [V0, V1ss, m149_triSteadyV, Don1]
    rw [div_eq_mul_inv (((Don0 + dD) + Doff) * P.Vin) Doff,
        div_eq_mul_inv ((Don0 + Doff) * P.Vin) Doff,
        ← sub_mul, ← div_eq_mul_inv, ← sub_mul]
    have hDiffDon : ((Don0 + dD) + Doff) - (Don0 + Doff) = dD := by
      rw [add_assoc Don0 dD Doff, add_comm dD Doff, ← add_assoc Don0 Doff dD]
      rw [add_comm (Don0 + Doff) dD, add_sub_cancel]
    rw [hDiffDon]
    exact div_pos (OrderedField.mul_pos hdD hVin) hDoff

  have hTriFlux : Don1 * P.Vin + Doff * (P.Vin - V0) = dD * P.Vin := by
    have hDoffV0 : Doff * V0 = (Don0 + Doff) * P.Vin := by
      dsimp only [V0, m149_triSteadyV]
      exact mul_div_cancel_left _ hDoffNe
    rw [mul_sub Doff P.Vin V0, hDoffV0]
    dsimp only [Don1]
    have hLhs : (Don0 + dD) * P.Vin + (Doff * P.Vin - (Don0 + Doff) * P.Vin) = dD * P.Vin := by
      rw [add_mul Don0 dD P.Vin, add_mul Don0 Doff P.Vin]
      rw [sub_eq_add_neg (Doff * P.Vin) (Don0 * P.Vin + Doff * P.Vin), neg_add]
      rw [add_comm (-(Don0 * P.Vin)) (-(Doff * P.Vin))]
      rw [← add_assoc (Doff * P.Vin) (-(Doff * P.Vin)) (-(Don0 * P.Vin)), add_neg_cancel, zero_add]
      rw [add_comm (Don0 * P.Vin) (dD * P.Vin), add_assoc (dD * P.Vin) (Don0 * P.Vin) (-(Don0 * P.Vin))]
      rw [add_neg_cancel, add_zero]
    exact hLhs

  have hIstep : I1 - I0 = ((dD * P.dt) * P.Vin) / P.L := by
    dsimp only [I1, m149_triCycle1I]
    change (I0 + (P.dt * (Don1 * P.Vin + Doff * (P.Vin - V0))) / P.L) - I0 = _
    rw [add_comm I0 _, add_sub_cancel, hTriFlux]
    rw [← mul_assoc P.dt dD P.Vin, mul_comm P.dt dD]

  have hDoffI0 : Doff * I0 = V0 / P.Rload := by
    dsimp only [I0, V0, m149_triSteadyI, m149_triSteadyV]
    apply (eq_div_iff_mul_eq hRne).mpr
    apply eq_of_mul_right_cancel hDoffNe
    have hSqNe : sq Doff * P.Rload ≠ 0 := mul_ne_zero (mul_ne_zero hDoffNe hDoffNe) hRne
    calc
      (P.Rload * (Doff * (((Don0 + Doff) * P.Vin) / (sq Doff * P.Rload)))) * Doff
        = (sq Doff * P.Rload) * (((Don0 + Doff) * P.Vin) / (sq Doff * P.Rload)) := by
            dsimp only [sq]
            rw [mul_comm _ Doff, ← mul_assoc Doff P.Rload _]
            rw [← mul_assoc (Doff * P.Rload) Doff _]
            rw [mul_assoc Doff P.Rload Doff, mul_comm P.Rload Doff, ← mul_assoc Doff Doff P.Rload]
      _ = (Don0 + Doff) * P.Vin := mul_div_cancel_left _ hSqNe
      _ = (((Don0 + Doff) * P.Vin) / Doff) * Doff := (div_mul_cancel _ hDoffNe).symm

  have hMidDiff : (I0 + I1) / 2 - I0 = ((dD * P.dt) * P.Vin) / (2 * P.L) := by
    have hI1eq : I1 = I0 + ((dD * P.dt) * P.Vin) / P.L := by
      rw [← hIstep, add_comm I0 (I1 - I0), sub_add_cancel]
    rw [hI1eq]
    apply (eq_div_iff_mul_eq (mul_ne_zero two_ne_zero hLne)).mpr
    calc
      (2 * P.L) * (((I0 + (I0 + ((dD * P.dt) * P.Vin) / P.L)) / 2) - I0)
        = P.L * (2 * (((I0 + (I0 + ((dD * P.dt) * P.Vin) / P.L)) / 2) - I0)) := by
            rw [mul_comm 2 P.L, mul_assoc]
      _ = P.L * (((dD * P.dt) * P.Vin) / P.L) := by
            rw [mul_sub 2 _ I0, mul_div_cancel_left _ two_ne_zero]
            have h2I0 : 2 * I0 = I0 + I0 := by
              show ((1 : F) + 1) * I0 = I0 + I0
              rw [add_mul, one_mul]
            rw [h2I0, ← add_assoc I0 I0 _, add_comm (I0 + I0) _, add_sub_cancel]
      _ = (dD * P.dt) * P.Vin := mul_div_cancel_left _ hLne

  have hVstep : V1 - V0 = ((Doff * dD * sq P.dt) * P.Vin) / ((2 * P.L) * P.C) := by
    dsimp only [V1, m149_triCycle1V]
    change (V0 + (P.dt * (Doff * ((I0 + I1) / 2) - V0 / P.Rload)) / P.C) - V0 = _
    rw [add_comm V0 _, add_sub_cancel, ← hDoffI0, ← mul_sub Doff, hMidDiff]
    rw [m149_mul_div_assoc Doff _ (2 * P.L), m149_mul_div_assoc P.dt _ (2 * P.L)]
    rw [m149_div_div _ (mul_ne_zero two_ne_zero hLne) hCne]
    dsimp only [sq]
    have hNum : P.dt * (Doff * ((dD * P.dt) * P.Vin)) =
        ((Doff * dD) * (P.dt * P.dt)) * P.Vin := by
      rw [← mul_assoc Doff (dD * P.dt) P.Vin, ← mul_assoc P.dt (Doff * (dD * P.dt)) P.Vin]
      rw [← mul_assoc Doff dD P.dt, mul_comm P.dt ((Doff * dD) * P.dt), mul_assoc (Doff * dD) P.dt P.dt]
    rw [hNum]

  have hIlt : I0 < I1 := by
    apply lt_of_sub_pos
    rw [hIstep]
    exact div_pos (OrderedField.mul_pos (OrderedField.mul_pos hdD hDt) hVin) hL

  have hVlt : V0 < V1 := by
    apply lt_of_sub_pos
    rw [hVstep]
    exact div_pos
      (OrderedField.mul_pos
        (OrderedField.mul_pos (OrderedField.mul_pos hDoff hdD) (OrderedField.mul_pos hDt hDt))
        hVin)
      (OrderedField.mul_pos (OrderedField.mul_pos two_pos hL) hC)

  exact ⟨hPart1, hFreeNN, hVssLt, hIstep, hVstep, hIlt, hVlt⟩

-- ============================================================================
-- THEOREM 9: MATCHED-OPERATING-POINT CONVENTIONAL VS. TRI-STATE DICHOTOMY
-- ============================================================================
theorem m149_conventional_vs_tristate_matched_target_step_dichotomy
    {F : Type u} [OrderedField F]
    (P : m149_BoostParams F) (D0 dDConv Don0 Doff Dfree0 dDTri : F)
    (hVin : (0 : F) < P.Vin)
    (hL : (0 : F) < P.L)
    (hC : (0 : F) < P.C)
    (hRload : (0 : F) < P.Rload)
    (hDt : (0 : F) < P.dt)
    (hdDConv : (0 : F) < dDConv)
    (hD1ConvLt1 : D0 + dDConv < 1)
    (hRHPZ : P.dt < (2 * P.L) / (((1 - D0) * (1 - (D0 + dDConv))) * P.Rload))
    (hDoff : (0 : F) < Doff)
    (hdDTri : (0 : F) < dDTri)
    (hFreeAvail : dDTri ≤ Dfree0)
    (hPart0 : (Don0 + Doff) + Dfree0 = 1)
    (hMatchInit : m149_triSteadyV P.Vin Don0 Doff = m149_boostSteadyV P.Vin D0) :
    m149_boostCycle1V P D0 (D0 + dDConv) < m149_boostSteadyV P.Vin D0 ∧
    m149_boostSteadyV P.Vin D0 < m149_triCycle1V P Don0 (Don0 + dDTri) Doff ∧
    m149_boostCycle1V P D0 (D0 + dDConv) < m149_triCycle1V P Don0 (Don0 + dDTri) Doff := by
  have hConv := (m149_emergent_duty_step_up_mandatory_initial_voltage_undershoot
    P D0 dDConv hVin hL hC hRload hDt hdDConv hD1ConvLt1).2.2.mp hRHPZ
  have hTri := (m149_tristate_freewheeling_boost_complete_rhpz_undershoot_elimination
    P Don0 Doff Dfree0 dDTri hVin hL hC hRload hDt hDoff hdDTri hFreeAvail hPart0).2.2.2.2.2.2
  rw [hMatchInit] at hTri
  exact ⟨hConv, hTri, OrderedField.lt_trans hConv hTri⟩

-- ============================================================================
-- THEOREM 10: TRI-STATE DISCRETE IMPLICIT-MIDPOINT FIRST-LAW ENERGY CONSERVATION
-- ============================================================================
theorem m149_tristate_discrete_midpoint_energy_conservation
    {F : Type u} [OrderedField F]
    {Vin L C Rload Rsw Rd Rfw dtOn dtOff dtFree
     i0 v0 iA vA iB vB iC vC : F}
    -- Sub-interval 1 (ON / Energize):
    (hLon : L * (iA - i0) = dtOn * (Vin - Rsw * ((iA + i0) / 2)))
    (hCon : C * (vA - v0) = dtOn * (-(((vA + v0) / 2) / Rload)))
    -- Sub-interval 2 (OFF / Deliver):
    (hLoff : L * (iB - iA) = dtOff * ((Vin - ((vB + vA) / 2)) - Rd * ((iB + iA) / 2)))
    (hCoff : C * (vB - vA) = dtOff * (((iB + iA) / 2) - (((vB + vA) / 2) / Rload)))
    -- Sub-interval 3 (FREE / Freewheel):
    (hLfree : L * (iC - iB) = dtFree * (-(Rfw * ((iC + iB) / 2))))
    (hCfree : C * (vC - vB) = dtFree * (-(((vC + vB) / 2) / Rload))) :
    let iMid1 := (iA + i0) / 2
    let vMid1 := (vA + v0) / 2
    let iMid2 := (iB + iA) / 2
    let vMid2 := (vB + vA) / 2
    let iMid3 := (iC + iB) / 2
    let vMid3 := (vC + vB) / 2
    let Qon := dtOn * (Rsw * sq iMid1 + sq vMid1 / Rload)
    let Qoff := dtOff * (Rd * sq iMid2 + sq vMid2 / Rload)
    let Qfree := dtFree * (Rfw * sq iMid3 + sq vMid3 / Rload)
    let Win := dtOn * (Vin * iMid1) + dtOff * (Vin * iMid2)
    -- (1) Freewheeling sub-interval zero-input passivity & lossless magnetic flywheel at Rfw = 0:
    (m149_lcEnergy L C iC vC - m149_lcEnergy L C iB vB) + Qfree = 0 ∧
    (Rfw = 0 → (L * sq iC) / 2 = (L * sq iB) / 2) ∧
    -- (2) Whole-cycle 3-phase telescoping discrete energy conservation:
    (m149_lcEnergy L C iC vC - m149_lcEnergy L C i0 v0) + ((Qon + Qoff) + Qfree) = Win := by
  let iMid1 := (iA + i0) / 2
  let vMid1 := (vA + v0) / 2
  let iMid2 := (iB + iA) / 2
  let vMid2 := (vB + vA) / 2
  let iMid3 := (iC + iB) / 2
  let vMid3 := (vC + vB) / 2

  have hEnergyDiff : ∀ (ia va ib vb : F),
      m149_lcEnergy L C ib vb - m149_lcEnergy L C ia va =
        (L * (ib - ia)) * ((ib + ia) / 2) + (C * (vb - va)) * ((vb + va) / 2) := by
    intro ia va ib vb
    dsimp only [m149_lcEnergy]
    have hSplit : ((L * sq ib) / 2 + (C * sq vb) / 2) - ((L * sq ia) / 2 + (C * sq va) / 2) =
        ((L * sq ib) / 2 - (L * sq ia) / 2) + ((C * sq vb) / 2 - (C * sq va) / 2) := by
      rw [sub_eq_add_neg ((L * sq ib) / 2 + _) _, neg_add, add_add_add_comm,
          ← sub_eq_add_neg ((L * sq ib) / 2) _, ← sub_eq_add_neg ((C * sq vb) / 2) _]
    rw [hSplit, midpoint_quadratic_diff L ib ia, midpoint_quadratic_diff C vb va]

  have hStepOn :
      (m149_lcEnergy L C iA vA - m149_lcEnergy L C i0 v0) +
        dtOn * (Rsw * sq iMid1 + sq vMid1 / Rload) = dtOn * (Vin * iMid1) := by
    rw [hEnergyDiff i0 v0 iA vA]
    change (L * (iA - i0)) * iMid1 + (C * (vA - v0)) * vMid1 +
      dtOn * (Rsw * sq iMid1 + sq vMid1 / Rload) = dtOn * (Vin * iMid1)
    rw [hLon, hCon]
    have hT1 : (dtOn * (Vin - Rsw * iMid1)) * iMid1 =
        dtOn * (Vin * iMid1) - dtOn * (Rsw * sq iMid1) := by
      dsimp only [sq]
      rw [mul_assoc dtOn (Vin - Rsw * iMid1) iMid1, sub_mul Vin (Rsw * iMid1) iMid1]
      rw [mul_assoc Rsw iMid1 iMid1, mul_sub dtOn]
    have hT2 : (dtOn * (-(vMid1 / Rload))) * vMid1 = -(dtOn * (sq vMid1 / Rload)) := by
      dsimp only [sq]
      rw [mul_neg dtOn (vMid1 / Rload), neg_mul, mul_assoc dtOn (vMid1 / Rload) vMid1]
      rw [mul_comm (vMid1 / Rload) vMid1, m149_mul_div_assoc vMid1 vMid1 Rload]
    rw [hT1, hT2, mul_add dtOn (Rsw * sq iMid1) (sq vMid1 / Rload)]
    rw [sub_eq_add_neg (dtOn * (Vin * iMid1)) (dtOn * (Rsw * sq iMid1))]
    rw [add_assoc (dtOn * (Vin * iMid1)) (-(dtOn * (Rsw * sq iMid1))) (-(dtOn * (sq vMid1 / Rload)))]
    rw [← neg_add (dtOn * (Rsw * sq iMid1)) (dtOn * (sq vMid1 / Rload))]
    rw [add_assoc (dtOn * (Vin * iMid1)) _ _, neg_add_cancel, add_zero]

  have hStepOff :
      (m149_lcEnergy L C iB vB - m149_lcEnergy L C iA vA) +
        dtOff * (Rd * sq iMid2 + sq vMid2 / Rload) = dtOff * (Vin * iMid2) := by
    rw [hEnergyDiff iA vA iB vB]
    change (L * (iB - iA)) * iMid2 + (C * (vB - vA)) * vMid2 +
      dtOff * (Rd * sq iMid2 + sq vMid2 / Rload) = dtOff * (Vin * iMid2)
    rw [hLoff, hCoff]
    have hT1 : (dtOff * ((Vin - vMid2) - Rd * iMid2)) * iMid2 =
        (dtOff * (Vin * iMid2) - dtOff * (vMid2 * iMid2)) - dtOff * (Rd * sq iMid2) := by
      dsimp only [sq]
      rw [mul_assoc dtOff _ iMid2, sub_mul (Vin - vMid2) (Rd * iMid2) iMid2]
      rw [sub_mul Vin vMid2 iMid2, mul_assoc Rd iMid2 iMid2, mul_sub dtOff, mul_sub dtOff]
    have hT2 : (dtOff * (iMid2 - vMid2 / Rload)) * vMid2 =
        dtOff * (vMid2 * iMid2) - dtOff * (sq vMid2 / Rload) := by
      dsimp only [sq]
      rw [mul_assoc dtOff _ vMid2, sub_mul iMid2 (vMid2 / Rload) vMid2, mul_comm iMid2 vMid2]
      rw [mul_comm (vMid2 / Rload) vMid2, m149_mul_div_assoc vMid2 vMid2 Rload, mul_sub dtOff]
    rw [hT1, hT2, mul_add dtOff (Rd * sq iMid2) (sq vMid2 / Rload)]
    have hCancelPoynting :
        ((dtOff * (Vin * iMid2) - dtOff * (vMid2 * iMid2)) - dtOff * (Rd * sq iMid2)) +
          (dtOff * (vMid2 * iMid2) - dtOff * (sq vMid2 / Rload)) =
          dtOff * (Vin * iMid2) - (dtOff * (Rd * sq iMid2) + dtOff * (sq vMid2 / Rload)) := by
      let W2 := dtOff * (Vin * iMid2)
      let P2 := dtOff * (vMid2 * iMid2)
      let J1 := dtOff * (Rd * sq iMid2)
      let J2 := dtOff * (sq vMid2 / Rload)
      change ((W2 - P2) - J1) + (P2 - J2) = W2 - (J1 + J2)
      rw [sub_eq_add_neg (W2 - P2) J1, sub_eq_add_neg P2 J2]
      rw [add_add_add_comm (W2 - P2) (-J1) P2 (-J2)]
      rw [sub_add_cancel W2 P2, ← neg_add J1 J2, ← sub_eq_add_neg]
    rw [hCancelPoynting, sub_add_cancel]

  have hStepFree :
      (m149_lcEnergy L C iC vC - m149_lcEnergy L C iB vB) +
        dtFree * (Rfw * sq iMid3 + sq vMid3 / Rload) = 0 := by
    rw [hEnergyDiff iB vB iC vC]
    change (L * (iC - iB)) * iMid3 + (C * (vC - vB)) * vMid3 +
      dtFree * (Rfw * sq iMid3 + sq vMid3 / Rload) = 0
    rw [hLfree, hCfree]
    have hT1 : (dtFree * (-(Rfw * iMid3))) * iMid3 = -(dtFree * (Rfw * sq iMid3)) := by
      dsimp only [sq]
      rw [mul_neg dtFree (Rfw * iMid3), neg_mul, mul_assoc dtFree (Rfw * iMid3) iMid3, mul_assoc Rfw iMid3 iMid3]
    have hT2 : (dtFree * (-(vMid3 / Rload))) * vMid3 = -(dtFree * (sq vMid3 / Rload)) := by
      dsimp only [sq]
      rw [mul_neg dtFree (vMid3 / Rload), neg_mul, mul_assoc dtFree (vMid3 / Rload) vMid3]
      rw [mul_comm (vMid3 / Rload) vMid3, m149_mul_div_assoc vMid3 vMid3 Rload]
    rw [hT1, hT2, mul_add dtFree (Rfw * sq iMid3) (sq vMid3 / Rload), ← neg_add, neg_add_cancel]

  have hFlywheel : Rfw = 0 → (L * sq iC) / 2 = (L * sq iB) / 2 := by
    intro hR0
    apply sub_eq_zero_iff.mp
    rw [midpoint_quadratic_diff L iC iB]
    change (L * (iC - iB)) * iMid3 = 0
    rw [hLfree, hR0, zero_mul, neg_zero, mul_zero, zero_mul]

  have hWholeCycle :
      (m149_lcEnergy L C iC vC - m149_lcEnergy L C i0 v0) +
        ((dtOn * (Rsw * sq iMid1 + sq vMid1 / Rload) +
          dtOff * (Rd * sq iMid2 + sq vMid2 / Rload)) +
          dtFree * (Rfw * sq iMid3 + sq vMid3 / Rload)) =
        dtOn * (Vin * iMid1) + dtOff * (Vin * iMid2) := by
    have hTel : m149_lcEnergy L C iC vC - m149_lcEnergy L C i0 v0 =
        ((m149_lcEnergy L C iA vA - m149_lcEnergy L C i0 v0) +
         (m149_lcEnergy L C iB vB - m149_lcEnergy L C iA vA)) +
        (m149_lcEnergy L C iC vC - m149_lcEnergy L C iB vB) := by
      rw [add_comm (m149_lcEnergy L C iA vA - m149_lcEnergy L C i0 v0) _,
          sub_add_sub_cancel,
          add_comm (m149_lcEnergy L C iB vB - m149_lcEnergy L C i0 v0) _,
          sub_add_sub_cancel]
    rw [hTel]
    rw [add_add_add_comm
          ((m149_lcEnergy L C iA vA - m149_lcEnergy L C i0 v0) +
           (m149_lcEnergy L C iB vB - m149_lcEnergy L C iA vA))
          (m149_lcEnergy L C iC vC - m149_lcEnergy L C iB vB)
          (dtOn * _ + dtOff * _)
          (dtFree * _)]
    rw [add_add_add_comm
          (m149_lcEnergy L C iA vA - m149_lcEnergy L C i0 v0)
          (m149_lcEnergy L C iB vB - m149_lcEnergy L C iA vA)
          (dtOn * _)
          (dtOff * _)]
    rw [hStepOn, hStepOff, hStepFree, add_zero]

  exact ⟨hStepFree, hFlywheel, hWholeCycle⟩

-- ============================================================================
-- THEOREM 11: 12V-TO-24V HARDWARE RATIONAL MASTER WITNESS (MATCHING PACK 39)
-- ============================================================================
theorem m149_boost_12v_to_24v_rational_master_witness {F : Type u} [OrderedField F] :
    -- Scaled millisecond/milliamp/kOhm rational units matching SPICE Pack 39:
    -- Vin = 12 V, L = 20 mH, C = 1/10 mF (100 uF), Rload = 24 Ohm, dt = 1/10 ms (10 kHz):
    -- (L / dt = 200 Ohm, C / dt = 1 S^-1 scaled; exact ratio dt / (2*L / ((1-D0)*(1-D1)*Rload)) = 9 / 4000 < 1!)
    let P : m149_BoostParams F :=
      { Vin := m149_natF 12,
        L := m149_natF 20,
        C := m149_natF 1 / m149_natF 10,
        Rload := m149_natF 24,
        dt := m149_natF 1 / m149_natF 10 }
    let D0 : F := m149_natF 1 / m149_natF 2
    let dD : F := m149_natF 1 / m149_natF 10
    let D1 : F := D0 + dD
    -- Tri-state initial 24 V operating point: Don0 = 2/5, Doff = 2/5, Dfree0 = 1/5 (V_tri = ((2/5+2/5)/(2/5))*12 = 24 V!),
    -- stepping Don0 -> 2/5 + 1/10 = 1/2, Dfree1 = 1/10 at constant Doff = 2/5 (target V_tri_ss = 27 V!)
    let Don0 : F := m149_natF 2 / m149_natF 5
    let Doff : F := m149_natF 2 / m149_natF 5
    let Dfree0 : F := m149_natF 1 / m149_natF 5
    -- (1) Exact 12 V -> 24 V steady-state boost voltage & 2 A inductor current at D0 = 1/2:
    m149_boostSteadyV P.Vin D0 = m149_natF 24 ∧
    m149_boostSteadyI P.Vin P.Rload D0 = m149_natF 2 ∧
    -- (2) Duty step D0 = 0.5 -> D1 = 0.6 targets V_ss = 30 V, yet MANDATORILY UNDERSHOOTS V_conv(1) < 24 V!
    m149_boostSteadyV P.Vin D1 = m149_natF 30 ∧
    m149_boostCycle1V P D0 D1 < m149_boostSteadyV P.Vin D0 ∧
    m149_boostStiffCycle1V P D0 D1 < m149_boostCycle1V P D0 D1 ∧
    -- (3) Buck converter at identical parameters rises monotonically V0 < V_buck(1):
    m149_buckSteadyV P.Vin D0 < m149_buckCycle1V P D0 D1 ∧
    -- (4) Matched-24V Tri-State Boost completely eliminates RHPZ undershoot (24 V < V_tri(1)):
    (Don0 + Doff) + Dfree0 = 1 ∧
    m149_triSteadyV P.Vin Don0 Doff = m149_natF 24 ∧
    m149_boostSteadyV P.Vin D0 < m149_triCycle1V P Don0 (Don0 + dD) Doff ∧
    m149_boostCycle1V P D0 D1 < m149_triCycle1V P Don0 (Don0 + dD) Doff := by
  let P : m149_BoostParams F :=
    { Vin := m149_natF 12,
      L := m149_natF 20,
      C := m149_natF 1 / m149_natF 10,
      Rload := m149_natF 24,
      dt := m149_natF 1 / m149_natF 10 }
  let D0 : F := m149_natF 1 / m149_natF 2
  let dD : F := m149_natF 1 / m149_natF 10
  let D1 : F := D0 + dD
  let Don0 : F := m149_natF 2 / m149_natF 5
  let Doff : F := m149_natF 2 / m149_natF 5
  let Dfree0 : F := m149_natF 1 / m149_natF 5

  have h1 : (0 : F) < m149_natF 1 := m149_natF_succ_pos 0
  have h2 : (0 : F) < m149_natF 2 := m149_natF_succ_pos 1
  have h4 : (0 : F) < m149_natF 4 := m149_natF_succ_pos 3
  have h5 : (0 : F) < m149_natF 5 := m149_natF_succ_pos 4
  have h10 : (0 : F) < m149_natF 10 := m149_natF_succ_pos 9
  have h12 : (0 : F) < m149_natF 12 := m149_natF_succ_pos 11
  have h20 : (0 : F) < m149_natF 20 := m149_natF_succ_pos 19
  have h24 : (0 : F) < m149_natF 24 := m149_natF_succ_pos 23

  have hNat1 : (m149_natF 1 : F) = 1 := zero_add 1
  have hNat2 : (m149_natF 2 : F) = 2 := by
    show (0 + 1) + 1 = 1 + 1
    rw [zero_add]

  have hVinPos : (0 : F) < P.Vin := h12
  have hLPos : (0 : F) < P.L := h20
  have hCPos : (0 : F) < P.C := div_pos h1 h10
  have hRPos : (0 : F) < P.Rload := h24
  have hDtPos : (0 : F) < P.dt := div_pos h1 h10
  have hdDPos : (0 : F) < dD := div_pos h1 h10
  have hDoffPos : (0 : F) < Doff := div_pos h2 h5

  have h1subD0 : 1 - D0 = m149_natF 1 / m149_natF 2 := by
    dsimp only [D0]
    apply (eq_div_iff_mul_eq (ne_of_gt h2)).mpr
    rw [mul_sub, mul_one, mul_div_cancel_left _ (ne_of_gt h2)]
    have h2split : (m149_natF 2 : F) = m149_natF 1 + m149_natF 1 := m149_natF_add 1 1
    rw [h2split, add_sub_cancel]

  have hD1eq : D1 = m149_natF 6 / m149_natF 10 := by
    dsimp only [D1, D0, dD]
    have hHalf10 : (m149_natF 1 : F) / m149_natF 2 = m149_natF 5 / m149_natF 10 := by
      apply (eq_div_iff_mul_eq (ne_of_gt h10)).mpr
      apply eq_of_mul_right_cancel (ne_of_gt h2)
      calc
        (m149_natF 10 * (m149_natF 1 / m149_natF 2)) * m149_natF 2
          = m149_natF 10 * ((m149_natF 1 / m149_natF 2) * m149_natF 2) := by rw [mul_assoc]
        _ = m149_natF 10 * m149_natF 1 := by rw [div_mul_cancel _ (ne_of_gt h2)]
        _ = m149_natF 5 * m149_natF 2 := by rw [← m149_natF_mul 10 1, ← m149_natF_mul 5 2]
    rw [hHalf10, div_eq_mul_inv, div_eq_mul_inv, ← add_mul, ← div_eq_mul_inv, ← m149_natF_add 5 1]

  have h1subD1 : 1 - D1 = m149_natF 4 / m149_natF 10 := by
    rw [hD1eq]
    apply (eq_div_iff_mul_eq (ne_of_gt h10)).mpr
    rw [mul_sub, mul_one, mul_div_cancel_left _ (ne_of_gt h10)]
    have h10split : (m149_natF 10 : F) = m149_natF 6 + m149_natF 4 := m149_natF_add 6 4
    rw [h10split, add_comm (m149_natF 6) (m149_natF 4), add_sub_cancel]

  have hD1lt1 : D0 + dD < 1 := by
    apply lt_of_sub_pos
    change (0 : F) < 1 - D1
    rw [h1subD1]
    exact div_pos h4 h10

  have hV0_24 : m149_boostSteadyV P.Vin D0 = m149_natF 24 := by
    dsimp only [m149_boostSteadyV, P]
    rw [h1subD0]
    apply (m149_div_eq_iff (ne_of_gt (div_pos h1 h2))).mpr
    rw [mul_comm _ (m149_natF 24), m149_mul_div_assoc, ← m149_natF_mul 24 1]
    apply (m149_div_eq_iff (ne_of_gt h2)).mpr
    rw [← m149_natF_mul 2 12]

  have hI0_2 : m149_boostSteadyI P.Vin P.Rload D0 = m149_natF 2 := by
    dsimp only [m149_boostSteadyI, P]
    rw [h1subD0, m149_sq_div _ (ne_of_gt h2)]
    dsimp only [sq]
    rw [← m149_natF_mul 1 1, ← m149_natF_mul 2 2]
    have hDen6 : ((m149_natF 1 : F) / m149_natF 4) * m149_natF 24 = m149_natF 6 := by
      rw [mul_comm, m149_mul_div_assoc, ← m149_natF_mul 24 1]
      apply (m149_div_eq_iff (ne_of_gt h4)).mpr
      rw [← m149_natF_mul 4 6]
    rw [hDen6]
    apply (m149_div_eq_iff (ne_of_gt (m149_natF_succ_pos 5))).mpr
    rw [← m149_natF_mul 6 2]

  have hV1ss_30 : m149_boostSteadyV P.Vin D1 = m149_natF 30 := by
    dsimp only [m149_boostSteadyV, P]
    rw [h1subD1]
    apply (m149_div_eq_iff (ne_of_gt (div_pos h4 h10))).mpr
    rw [mul_comm _ (m149_natF 30), m149_mul_div_assoc, ← m149_natF_mul 30 4]
    apply (m149_div_eq_iff (ne_of_gt h10)).mpr
    rw [← m149_natF_mul 10 12]

  -- Verify physical RHPZ timescale bound: dt = 1/10 < 2*20 / ((1/2)*(4/10)*24) = 40 / (24/5) = 25/3
  have hRHPZ : P.dt < (2 * P.L) / (((1 - D0) * (1 - D1)) * P.Rload) := by
    change (m149_natF 1 : F) / m149_natF 10 <
      (2 * m149_natF 20) / (((1 - D0) * (1 - D1)) * m149_natF 24)
    rw [h1subD0, h1subD1, ← hNat2, ← m149_natF_mul 2 20]
    have hDenSimpl : (((m149_natF 1 : F) / m149_natF 2) * (m149_natF 4 / m149_natF 10)) * m149_natF 24 =
        m149_natF 48 / m149_natF 10 := by
      rw [m149_div_mul_div _ _ (ne_of_gt h2) (ne_of_gt h10)]
      rw [mul_comm _ (m149_natF 24), m149_mul_div_assoc]
      rw [← m149_natF_mul 1 4, ← m149_natF_mul 24 4, ← m149_natF_mul 2 10]
      apply (eq_div_iff_mul_eq (ne_of_gt h10)).mpr
      apply eq_of_mul_right_cancel (ne_of_gt h20)
      calc
        (m149_natF 10 * (m149_natF 96 / m149_natF 20)) * m149_natF 20
          = m149_natF 10 * ((m149_natF 96 / m149_natF 20) * m149_natF 20) := by rw [mul_assoc]
        _ = m149_natF 10 * m149_natF 96 := by rw [div_mul_cancel _ (ne_of_gt h20)]
        _ = m149_natF 48 * m149_natF 20 := by rw [← m149_natF_mul 10 96, ← m149_natF_mul 48 20]
    rw [hDenSimpl]
    have h48pos : (0 : F) < m149_natF 48 := m149_natF_succ_pos 47
    have hDenPos : (0 : F) < m149_natF 48 / m149_natF 10 := div_pos h48pos h10
    have hRhsVal : (m149_natF 40 : F) / (m149_natF 48 / m149_natF 10) =
        m149_natF 400 / m149_natF 48 := by
      apply (eq_div_iff_mul_eq (ne_of_gt h48pos)).mpr
      apply eq_of_mul_right_cancel (ne_of_gt hDenPos)
      calc
        (m149_natF 48 * (m149_natF 40 / (m149_natF 48 / m149_natF 10))) * (m149_natF 48 / m149_natF 10)
          = m149_natF 48 * ((m149_natF 40 / (m149_natF 48 / m149_natF 10)) * (m149_natF 48 / m149_natF 10)) := by
              rw [mul_assoc]
        _ = m149_natF 48 * m149_natF 40 := by rw [div_mul_cancel _ (ne_of_gt hDenPos)]
        _ = m149_natF 400 * (m149_natF 48 / m149_natF 10) := by
              rw [m149_mul_div_assoc, ← m149_natF_mul 400 48, ← m149_natF_mul 48 40]
              apply Eq.symm
              apply (m149_div_eq_iff (ne_of_gt h10)).mpr
              rw [← m149_natF_mul 10 (48 * 40)]
    rw [hRhsVal]
    -- Compare 1/10 < 400/48 via 1 * 48 < 400 * 10 (48 < 4000) — actually 1/10 < 1 < 400/48!
    have hLt1 : (m149_natF 1 : F) / m149_natF 10 < 1 := by
      have h1lt10 : (m149_natF 1 : F) < m149_natF 10 := by
        have hSp : (m149_natF 10 : F) = m149_natF 1 + m149_natF 9 := m149_natF_add 1 9
        rw [hSp]
        apply lt_of_sub_pos
        rw [add_comm (m149_natF 1) (m149_natF 9), add_sub_cancel]
        exact m149_natF_succ_pos 8
      have hM := mul_lt_mul_of_pos_right h1lt10 (inv_pos h10)
      rw [mul_inv_cancel (ne_of_gt h10), ← div_eq_mul_inv] at hM
      exact hM
    have hGt1 : (1 : F) < m149_natF 400 / m149_natF 48 := by
      have h48lt400 : (m149_natF 48 : F) < m149_natF 400 := by
        have hSp : (m149_natF 400 : F) = m149_natF 48 + m149_natF 352 := m149_natF_add 48 352
        rw [hSp]
        apply lt_of_sub_pos
        rw [add_comm (m149_natF 48) (m149_natF 352), add_sub_cancel]
        exact m149_natF_succ_pos 351
      have hM := mul_lt_mul_of_pos_right h48lt400 (inv_pos h48pos)
      rw [mul_inv_cancel (ne_of_gt h48pos), ← div_eq_mul_inv] at hM
      exact hM
    exact OrderedField.lt_trans hLt1 hGt1

  have hStiff := m149_stiff_inductor_exact_voltage_dip_formula
    P D0 dD hVinPos hLPos hCPos hRPos hDtPos hdDPos hD1lt1

  have hBuck := m149_buck_converter_monotonic_minimum_phase_contrast
    P D0 dD hVinPos hLPos hCPos hDtPos hdDPos

  have hPart0 : (Don0 + Doff) + Dfree0 = 1 := by
    dsimp only [Don0, Doff, Dfree0]
    rw [div_eq_mul_inv (m149_natF 2) (m149_natF 5),
        div_eq_mul_inv (m149_natF 1) (m149_natF 5),
        ← add_mul, ← add_mul, ← m149_natF_add 2 2, ← m149_natF_add 4 1]
    exact mul_inv_cancel (ne_of_gt h5)

  have hFreeAvail : dD ≤ Dfree0 := by
    dsimp only [dD, Dfree0]
    have hEq : (m149_natF 1 : F) / m149_natF 5 = m149_natF 2 / m149_natF 10 := by
      apply (eq_div_iff_mul_eq (ne_of_gt h10)).mpr
      apply eq_of_mul_right_cancel (ne_of_gt h5)
      calc
        (m149_natF 10 * (m149_natF 1 / m149_natF 5)) * m149_natF 5
          = m149_natF 10 * ((m149_natF 1 / m149_natF 5) * m149_natF 5) := by rw [mul_assoc]
        _ = m149_natF 10 * m149_natF 1 := by rw [div_mul_cancel _ (ne_of_gt h5)]
        _ = m149_natF 2 * m149_natF 5 := by rw [← m149_natF_mul 10 1, ← m149_natF_mul 2 5]
    rw [hEq]
    apply le_of_lt
    have h1lt2 : (m149_natF 1 : F) < m149_natF 2 := by
      rw [m149_natF_add 1 1]
      apply lt_of_sub_pos
      rw [add_sub_cancel]
      exact h1
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_lt_mul_of_pos_right h1lt2 (inv_pos h10)

  have hTri24 : m149_triSteadyV P.Vin Don0 Doff = m149_natF 24 := by
    dsimp only [m149_triSteadyV, P]
    have hSumDonDoff : Don0 + Doff = m149_natF 4 / m149_natF 5 := by
      dsimp only [Don0, Doff]
      rw [div_eq_mul_inv, ← add_mul, ← m149_natF_add 2 2, ← div_eq_mul_inv]
    rw [hSumDonDoff]
    apply (m149_div_eq_iff (ne_of_gt hDoffPos)).mpr
    dsimp only [Doff]
    rw [mul_comm _ (m149_natF 24), m149_mul_div_assoc (m149_natF 24) (m149_natF 2) (m149_natF 5)]
    rw [mul_comm _ (m149_natF 12), m149_mul_div_assoc (m149_natF 12) (m149_natF 4) (m149_natF 5)]
    rw [← m149_natF_mul 12 4, ← m149_natF_mul 24 2]

  have hMatchInit : m149_triSteadyV P.Vin Don0 Doff = m149_boostSteadyV P.Vin D0 := by
    rw [hTri24, hV0_24]

  have hDich := m149_conventional_vs_tristate_matched_target_step_dichotomy
    P D0 dD Don0 Doff Dfree0 dD
    hVinPos hLPos hCPos hRPos hDtPos hdDPos hD1lt1 hRHPZ
    hDoffPos hdDPos hFreeAvail hPart0 hMatchInit

  exact ⟨hV0_24, hI0_2, hV1ss_30, hDich.1, hStiff.2.2.2, hBuck.2.2.2.2, hPart0, hTri24, hDich.2.1, hDich.2.2⟩

end M149BoostRHPZUndershootTriStateEliminationModule


/-!
================================================================================
MODULE M150: EMERGENT NON-EQUILIBRIUM KINETIC PROOFREADING CIRCUIT THEOREM —
EQUILIBRIUM WEGSCHEIDER SELECTIVITY CEILING VS ACTIVE-RESET QUADRATIC ERROR
COLLAPSE (`γ → γ² → γⁿ`) & CMOS PULSE-DISCRIMINATOR CIRCUIT ISOMORPHISM
================================================================================
Constructed strictly bottom-up from raw 2-node and N-node linear Kirchhoff flux
balance (`0 <-> 1 <-> 2 <-> 0` + catalytic readout `k_cat`) over an arbitrary
`OrderedField F` (`Init`-only, zero external imports, zero `simp`, zero `funext`,
zero `propext`, zero `Quot.sound`, zero `Classical.choice`, zero `sorryAx`,
zero custom `axiom`, zero `OfNat` instance declarations, and zero postulated
thermodynamic No-Go decrees).
================================================================================
-/

section M150KineticProofreadingSelectivityCircuitModule

def m150_natF {F : Type u} [OrderedField F] : Nat → F
  | 0 => 0
  | Nat.succ k => m150_natF k + 1

def m150_powF {F : Type u} [OrderedField F] (x : F) : Nat → F
  | 0 => 1
  | Nat.succ n => x * m150_powF x n

structure m150_TriangleRates (F : Type u) where
  k1_on  : F
  k1_off : F
  k2_fwd : F
  k2_rev : F
  g_off  : F
  g_on   : F
  k_cat  : F

def m150_triangleDenom {F : Type u} [OrderedField F] (R : m150_TriangleRates F) : F :=
  R.k1_off * ((R.k2_rev + R.g_off) + R.k_cat) + R.k2_fwd * (R.g_off + R.k_cat)

def m150_steadyP1 {F : Type u} [OrderedField F] (R : m150_TriangleRates F) (p0 : F) : F :=
  ((((R.k2_rev + R.g_off) + R.k_cat) * R.k1_on + R.k2_rev * R.g_on) * p0) /
    m150_triangleDenom R

def m150_steadyP2 {F : Type u} [OrderedField F] (R : m150_TriangleRates F) (p0 : F) : F :=
  (((R.k2_fwd * R.k1_on + (R.k1_off + R.k2_fwd) * R.g_on)) * p0) /
    m150_triangleDenom R

def m150_cycleAffinityForce {F : Type u} [OrderedField F] (R : m150_TriangleRates F) : F :=
  (R.k1_on * R.k2_fwd * R.g_off) - (R.k1_off * R.k2_rev * R.g_on)

def m150_cycleVortexCurrent {F : Type u} [OrderedField F] (R : m150_TriangleRates F) (p0 : F) : F :=
  (m150_cycleAffinityForce R * p0) / m150_triangleDenom R

def m150_cycleDissipationPower {F : Type u} [OrderedField F] (R : m150_TriangleRates F) (p0 : F) : F :=
  m150_cycleAffinityForce R * m150_cycleVortexCurrent R p0

def m150_singleStageP1 {F : Type u} [OrderedField F] (k_on k_off k_cat p0 : F) : F :=
  (k_on * p0) / (k_off + k_cat)

def m150_singleStageError {F : Type u} [OrderedField F] (k_off_R k_off_W k_cat : F) : F :=
  (k_off_R + k_cat) / (k_off_W + k_cat)

def m150_activeRates {F : Type u} [OrderedField F]
    (k1_on k1_off k2_fwd g_off k_cat : F) : m150_TriangleRates F :=
  { k1_on := k1_on, k1_off := k1_off, k2_fwd := k2_fwd,
    k2_rev := 0, g_off := g_off, g_on := 0, k_cat := k_cat }

-- ============================================================================
-- PRIVATE CONSTRUCTIVE ALGEBRAIC & ORDER HELPERS (0 AXIOMS)
-- ============================================================================

private theorem m150_zero_lt_one {F : Type u} [OrderedField F] : (0 : F) < (1 : F) :=
  OrderedField.zero_lt_one

private theorem m150_natF_add {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m150_natF (a + b) : F) = m150_natF a + m150_natF b
  | 0 => by
      have h0 : (m150_natF 0 : F) = 0 := rfl
      rw [h0, add_zero]
      exact rfl
  | Nat.succ b => by
      have hs : (m150_natF (a + Nat.succ b) : F) = m150_natF (a + b) + 1 := rfl
      have hsb : (m150_natF (Nat.succ b) : F) = m150_natF b + 1 := rfl
      rw [hs, hsb, m150_natF_add a b, add_assoc]

private theorem m150_natF_mul {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m150_natF (a * b) : F) = m150_natF a * m150_natF b
  | 0 => by
      have h0 : (m150_natF 0 : F) = 0 := rfl
      rw [h0, mul_zero]
      exact rfl
  | Nat.succ b => by
      have hm : (m150_natF (a * Nat.succ b) : F) = m150_natF (a * b + a) := rfl
      have hsb : (m150_natF (Nat.succ b) : F) = m150_natF b + 1 := rfl
      rw [hm, m150_natF_add (a * b) a, m150_natF_mul a b, hsb, mul_add, mul_one]

private theorem m150_natF_succ_pos {F : Type u} [OrderedField F] :
    ∀ (k : Nat), (0 : F) < m150_natF (Nat.succ k)
  | 0 => by
      have h1 : (m150_natF 1 : F) = 0 + 1 := rfl
      rw [h1, zero_add]
      exact m150_zero_lt_one
  | Nat.succ k =>
      add_pos (m150_natF_succ_pos k) m150_zero_lt_one

private theorem m150_natF_lt_of_add {F : Type u} [OrderedField F]
    (a k b : Nat) (h : a + Nat.succ k = b) :
    (m150_natF a : F) < m150_natF b := by
  rw [← h, m150_natF_add a (Nat.succ k)]
  have hPos : (0 : F) < m150_natF (Nat.succ k) := m150_natF_succ_pos k
  have hm := OrderedField.add_lt_add_left hPos (m150_natF a)
  rw [add_zero] at hm
  exact hm

private theorem m150_div_self_one {F : Type u} [OrderedField F]
    {a : F} (ha : a ≠ 0) : a / a = 1 := by
  rw [div_eq_mul_inv, mul_inv_cancel ha]

private theorem m150_div_one_eq {F : Type u} [OrderedField F] (a : F) :
    a / (1 : F) = a := by
  calc a / (1 : F)
    _ = (a * 1) / 1 := by rw [mul_one]
    _ = a := mul_div_cancel_right a (ne_of_gt m150_zero_lt_one)

private theorem m150_div_eq_div_iff {F : Type u} [OrderedField F]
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

private theorem m150_div_mul_div {F : Type u} [OrderedField F]
    {b d : F} (a c : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  apply (eq_div_iff_mul_eq (mul_ne_zero hb hd)).mpr
  calc (b * d) * ((a / b) * (c / d))
    _ = (b * (a / b)) * (d * (c / d)) := mul_mul_mul_comm b d (a / b) (c / d)
    _ = a * c := by rw [mul_div_cancel_left a hb, mul_div_cancel_left c hd]

private theorem m150_div_div_cancel_common {F : Type u} [OrderedField F]
    {c a b : F} (hc : c ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    (c / b) / (c / a) = a / b := by
  have hca_ne : c / a ≠ 0 := by
    intro h0
    apply hc
    calc c
      _ = (c / a) * a := (div_mul_cancel c ha).symm
      _ = 0 := by rw [h0, zero_mul]
  apply Eq.symm
  apply (eq_div_iff_mul_eq hca_ne).mpr
  rw [m150_div_mul_div c a ha hb, mul_comm c a,
      ← m150_div_mul_div a c ha hb, m150_div_self_one ha, one_mul]

private theorem m150_div_lt_div_iff {F : Type u} [OrderedField F]
    {a b c d : F} (hb : (0 : F) < b) (hd : (0 : F) < d) :
    a / b < c / d ↔ a * d < c * b := by
  have hbd : (0 : F) < b * d := OrderedField.mul_pos hb hd
  have hL : (a / b) * (b * d) = a * d := by
    calc (a / b) * (b * d)
      _ = ((a / b) * b) * d := (mul_assoc (a / b) b d).symm
      _ = a * d := by rw [div_mul_cancel a (ne_of_gt hb)]
  have hR : (c / d) * (b * d) = c * b := by
    calc (c / d) * (b * d)
      _ = (c / d) * (d * b) := by rw [mul_comm b d]
      _ = ((c / d) * d) * b := (mul_assoc (c / d) d b).symm
      _ = c * b := by rw [div_mul_cancel c (ne_of_gt hd)]
  constructor
  · intro hlt
    have hm := mul_lt_mul_of_pos_right hlt hbd
    rw [hL, hR] at hm
    exact hm
  · intro hlt
    have hm := mul_lt_mul_of_pos_right hlt (inv_pos hbd)
    rw [← hL, ← hR, ← div_eq_mul_inv ((a / b) * (b * d)) (b * d),
        ← div_eq_mul_inv ((c / d) * (b * d)) (b * d),
        mul_div_cancel_right (a / b) (ne_of_gt hbd),
        mul_div_cancel_right (c / d) (ne_of_gt hbd)] at hm
    exact hm

private theorem m150_solve_2x2 {F : Type u} [OrderedField F]
    {a11 a12 a21 a22 r1 r2 x y : F}
    (h1 : a11 * x - a12 * y = r1)
    (h2 : a22 * y - a21 * x = r2)
    (hD : a11 * a22 - a12 * a21 ≠ 0) :
    x = (a22 * r1 + a12 * r2) / (a11 * a22 - a12 * a21) ∧
    y = (a21 * r1 + a11 * r2) / (a11 * a22 - a12 * a21) := by
  have hx : (a11 * a22 - a12 * a21) * x = a22 * r1 + a12 * r2 := by
    calc (a11 * a22 - a12 * a21) * x
      _ = (a11 * a22) * x - (a12 * a21) * x := sub_mul _ _ x
      _ = a22 * (a11 * x) - a12 * (a21 * x) := by
          rw [mul_comm a11 a22, mul_assoc a22 a11 x, mul_assoc a12 a21 x]
      _ = (a22 * (a11 * x) - a22 * (a12 * y)) + (a12 * (a22 * y) - a12 * (a21 * x)) := by
          have hmid : a22 * (a12 * y) = a12 * (a22 * y) := by
            rw [← mul_assoc a22 a12 y, mul_comm a22 a12, mul_assoc a12 a22 y]
          rw [hmid, sub_add_sub_cancel]
      _ = a22 * (a11 * x - a12 * y) + a12 * (a22 * y - a21 * x) := by
          rw [← mul_sub, ← mul_sub]
      _ = a22 * r1 + a12 * r2 := by rw [h1, h2]
  have hy : (a11 * a22 - a12 * a21) * y = a21 * r1 + a11 * r2 := by
    calc (a11 * a22 - a12 * a21) * y
      _ = (a11 * a22) * y - (a12 * a21) * y := sub_mul _ _ y
      _ = a11 * (a22 * y) - a21 * (a12 * y) := by
          rw [mul_assoc a11 a22 y, mul_comm a12 a21, mul_assoc a21 a12 y]
      _ = (a21 * (a11 * x) - a21 * (a12 * y)) + (a11 * (a22 * y) - a11 * (a21 * x)) := by
          have hmid : a21 * (a11 * x) = a11 * (a21 * x) := by
            rw [← mul_assoc a21 a11 x, mul_comm a21 a11, mul_assoc a11 a21 x]
          rw [add_comm, ← hmid, sub_add_sub_cancel]
      _ = a21 * (a11 * x - a12 * y) + a11 * (a22 * y - a21 * x) := by
          rw [← mul_sub, ← mul_sub]
      _ = a21 * r1 + a11 * r2 := by rw [h1, h2]
  exact ⟨(eq_div_iff_mul_eq hD).mpr hx, (eq_div_iff_mul_eq hD).mpr hy⟩

private theorem m150_denom_pos {F : Type u} [OrderedField F]
    (R : m150_TriangleRates F)
    (hk1_off : (0 : F) < R.k1_off) (hk2_fwd : (0 : F) < R.k2_fwd)
    (hg_off : (0 : F) < R.g_off) (hk2_rev : (0 : F) ≤ R.k2_rev)
    (hk_cat : (0 : F) ≤ R.k_cat) :
    (0 : F) < m150_triangleDenom R := by
  dsimp only [m150_triangleDenom]
  have hgc : (0 : F) < R.g_off + R.k_cat := add_pos_of_pos_of_nonneg hg_off hk_cat
  have hrgc : (0 : F) < (R.k2_rev + R.g_off) + R.k_cat :=
    add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos hk2_rev hg_off) hk_cat
  exact add_pos (OrderedField.mul_pos hk1_off hrgc) (OrderedField.mul_pos hk2_fwd hgc)

private theorem m150_det_eq_denom {F : Type u} [OrderedField F]
    (R : m150_TriangleRates F) :
    (R.k1_off + R.k2_fwd) * ((R.k2_rev + R.g_off) + R.k_cat) - R.k2_rev * R.k2_fwd =
      m150_triangleDenom R := by
  dsimp only [m150_triangleDenom]
  have hSplit : (R.k2_rev + R.g_off) + R.k_cat = R.k2_rev + (R.g_off + R.k_cat) :=
    add_assoc R.k2_rev R.g_off R.k_cat
  calc (R.k1_off + R.k2_fwd) * ((R.k2_rev + R.g_off) + R.k_cat) - R.k2_rev * R.k2_fwd
    _ = (R.k1_off * ((R.k2_rev + R.g_off) + R.k_cat) +
          (R.k2_fwd * (R.g_off + R.k_cat) + R.k2_rev * R.k2_fwd)) - R.k2_rev * R.k2_fwd := by
        rw [add_mul R.k1_off R.k2_fwd _,
            hSplit, mul_add R.k2_fwd R.k2_rev (R.g_off + R.k_cat),
            mul_comm R.k2_fwd R.k2_rev,
            add_comm (R.k2_rev * R.k2_fwd) (R.k2_fwd * (R.g_off + R.k_cat)),
            ← hSplit]
    _ = R.k1_off * ((R.k2_rev + R.g_off) + R.k_cat) +
          ((R.k2_fwd * (R.g_off + R.k_cat) + R.k2_rev * R.k2_fwd) - R.k2_rev * R.k2_fwd) := by
        rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc]
    _ = R.k1_off * ((R.k2_rev + R.g_off) + R.k_cat) + R.k2_fwd * (R.g_off + R.k_cat) := by
        rw [add_sub_cancel]

private theorem m150_powF_pos {F : Type u} [OrderedField F]
    {x : F} (hx : (0 : F) < x) : ∀ n : Nat, (0 : F) < m150_powF x n
  | 0 => m150_zero_lt_one
  | Nat.succ n => OrderedField.mul_pos hx (m150_powF_pos hx n)

private theorem m150_powF_one {F : Type u} [OrderedField F] :
    ∀ n : Nat, m150_powF (1 : F) n = 1
  | 0 => rfl
  | Nat.succ n => by
      dsimp only [m150_powF]
      rw [one_mul, m150_powF_one n]

private theorem m150_powF_div {F : Type u} [OrderedField F]
    {a b : F} (hb : b ≠ 0) :
    ∀ n : Nat, m150_powF (a / b) n = m150_powF a n / m150_powF b n
  | 0 => by
      dsimp only [m150_powF]
      exact (m150_div_one_eq 1).symm
  | Nat.succ n => by
      have hbn : m150_powF b n ≠ 0 := by
        induction n with
        | zero => exact ne_of_gt m150_zero_lt_one
        | succ m ih => exact mul_ne_zero hb ih
      dsimp only [m150_powF]
      rw [m150_powF_div hb n, m150_div_mul_div a (m150_powF a n) hb hbn]

private theorem m150_powF_strict_mono_succ {F : Type u} [OrderedField F]
    {a b : F} (ha : (0 : F) < a) (hab : a < b) :
    ∀ m : Nat, m150_powF a (Nat.succ m) < m150_powF b (Nat.succ m)
  | 0 => by
      dsimp only [m150_powF]
      rw [mul_one, mul_one]
      exact hab
  | Nat.succ m => by
      have hb : (0 : F) < b := OrderedField.lt_trans ha hab
      have ih := m150_powF_strict_mono_succ ha hab m
      have hpa : (0 : F) < m150_powF a (Nat.succ m) := m150_powF_pos ha (Nat.succ m)
      dsimp only [m150_powF]
      exact OrderedField.lt_trans
        (mul_lt_mul_of_pos_right hab hpa)
        (mul_lt_mul_of_pos_left ih hb)

-- ============================================================================
-- THEOREM 1: EMERGENT TWO-NODE KIRCHHOFF STEADY STATE & VORTEX CIRCULATION
-- ============================================================================
theorem m150_emergent_two_node_kirchhoff_steady_state {F : Type u} [OrderedField F]
    (R : m150_TriangleRates F) {p0 p1 p2 J01 J12 J20 Jcat : F}
    (hk1_off : (0 : F) < R.k1_off) (hk2_fwd : (0 : F) < R.k2_fwd)
    (hg_off : (0 : F) < R.g_off) (hk2_rev : (0 : F) ≤ R.k2_rev)
    (hk_cat : (0 : F) ≤ R.k_cat)
    (hJ01 : J01 = R.k1_on * p0 - R.k1_off * p1)
    (hJ12 : J12 = R.k2_fwd * p1 - R.k2_rev * p2)
    (hJ20 : J20 = R.g_off * p2 - R.g_on * p0)
    (hJcat : Jcat = R.k_cat * p2)
    (hKCL1 : J01 - J12 = 0)
    (hKCL2 : J12 - (J20 + Jcat) = 0) :
    (0 : F) < m150_triangleDenom R ∧
    p1 = m150_steadyP1 R p0 ∧
    p2 = m150_steadyP2 R p0 ∧
    (R.k_cat = 0 →
      J01 = m150_cycleVortexCurrent R p0 ∧
      J12 = J01 ∧
      J20 = J01) := by
  have hDpos := m150_denom_pos R hk1_off hk2_fwd hg_off hk2_rev hk_cat
  have hDet := m150_det_eq_denom R
  have hDetNe : (R.k1_off + R.k2_fwd) * ((R.k2_rev + R.g_off) + R.k_cat) - R.k2_rev * R.k2_fwd ≠ 0 := by
    rw [hDet]
    exact ne_of_gt hDpos
  have hJ12_eq_J01 : J01 = J12 := sub_eq_zero_iff.mp hKCL1
  have hEq1 : (R.k1_off + R.k2_fwd) * p1 - R.k2_rev * p2 = R.k1_on * p0 := by
    have h0 := hJ12_eq_J01
    rw [hJ01, hJ12] at h0
    apply sub_eq_zero_iff.mp
    calc ((R.k1_off + R.k2_fwd) * p1 - R.k2_rev * p2) - R.k1_on * p0
      _ = (R.k2_fwd * p1 - R.k2_rev * p2) - (R.k1_on * p0 - R.k1_off * p1) := by
          rw [add_mul, sub_eq_add_neg (R.k1_off * p1 + R.k2_fwd * p1) _,
              sub_eq_add_neg _ (R.k1_on * p0),
              sub_eq_add_neg (R.k2_fwd * p1 - R.k2_rev * p2) _,
              sub_eq_add_neg (R.k2_fwd * p1) (R.k2_rev * p2),
              sub_eq_add_neg (R.k1_on * p0) (R.k1_off * p1),
              neg_add, neg_neg,
              add_comm (-(R.k1_on * p0)) (R.k1_off * p1),
              add_comm (R.k1_off * p1) (R.k2_fwd * p1),
              add_assoc (R.k2_fwd * p1 + R.k1_off * p1) (-(R.k2_rev * p2)) (-(R.k1_on * p0)),
              add_add_add_comm (R.k2_fwd * p1) (R.k1_off * p1) (-(R.k2_rev * p2)) (-(R.k1_on * p0))]
      _ = 0 := by rw [h0, sub_self]
  have hJ12_eq_20 : J12 = J20 + Jcat := sub_eq_zero_iff.mp hKCL2
  have hEq2 : ((R.k2_rev + R.g_off) + R.k_cat) * p2 - R.k2_fwd * p1 = R.g_on * p0 := by
    have h0 := hJ12_eq_20
    rw [hJ12, hJ20, hJcat] at h0
    apply sub_eq_zero_iff.mp
    calc (((R.k2_rev + R.g_off) + R.k_cat) * p2 - R.k2_fwd * p1) - R.g_on * p0
      _ = ((R.g_off * p2 - R.g_on * p0) + R.k_cat * p2) - (R.k2_fwd * p1 - R.k2_rev * p2) := by
          rw [add_mul, add_mul,
              sub_eq_add_neg (R.k2_rev * p2 + R.g_off * p2 + R.k_cat * p2) _,
              sub_eq_add_neg _ (R.g_on * p0),
              sub_eq_add_neg (R.g_off * p2) (R.g_on * p0),
              sub_eq_add_neg (R.k2_fwd * p1) (R.k2_rev * p2),
              sub_eq_add_neg ((R.g_off * p2 + -(R.g_on * p0)) + R.k_cat * p2) _,
              neg_add, neg_neg,
              add_comm (-(R.k2_fwd * p1)) (R.k2_rev * p2)]
          calc ((R.k2_rev * p2 + R.g_off * p2) + R.k_cat * p2 + -(R.k2_fwd * p1)) + -(R.g_on * p0)
            _ = (R.k2_rev * p2 + (R.g_off * p2 + R.k_cat * p2)) + (-(R.k2_fwd * p1) + -(R.g_on * p0)) := by
                rw [add_assoc (R.k2_rev * p2) (R.g_off * p2) (R.k_cat * p2),
                    add_assoc (R.k2_rev * p2 + (R.g_off * p2 + R.k_cat * p2)) (-(R.k2_fwd * p1)) _]
            _ = (R.k2_rev * p2 + -(R.k2_fwd * p1)) + ((R.g_off * p2 + R.k_cat * p2) + -(R.g_on * p0)) :=
                add_add_add_comm _ _ _ _
            _ = ((R.g_off * p2 + -(R.g_on * p0)) + R.k_cat * p2) + (R.k2_rev * p2 + -(R.k2_fwd * p1)) := by
                rw [add_comm (R.k2_rev * p2 + -(R.k2_fwd * p1)) _,
                    add_assoc (R.g_off * p2) (R.k_cat * p2) (-(R.g_on * p0)),
                    add_comm (R.k_cat * p2) (-(R.g_on * p0)),
                    ← add_assoc (R.g_off * p2) (-(R.g_on * p0)) (R.k_cat * p2)]
      _ = 0 := by rw [← h0, sub_self]
  have hSol := m150_solve_2x2 hEq1 hEq2 hDetNe
  have hp1 : p1 = m150_steadyP1 R p0 := by
    dsimp only [m150_steadyP1]
    rw [hSol.1, hDet,
        ← mul_assoc ((R.k2_rev + R.g_off) + R.k_cat) R.k1_on p0,
        ← mul_assoc R.k2_rev R.g_on p0, ← add_mul]
  have hp2 : p2 = m150_steadyP2 R p0 := by
    dsimp only [m150_steadyP2]
    rw [hSol.2, hDet,
        ← mul_assoc R.k2_fwd R.k1_on p0,
        ← mul_assoc (R.k1_off + R.k2_fwd) R.g_on p0, ← add_mul]
  refine ⟨hDpos, hp1, hp2, ?_⟩
  intro hcat0
  have hJcat0 : Jcat = 0 := by rw [hJcat, hcat0, zero_mul]
  have hJ20_eq : J20 = J01 := by
    rw [hJ12_eq_J01, hJ12_eq_20, hJcat0, add_zero]
  have hJ20_val : J20 = m150_cycleVortexCurrent R p0 := by
    rw [hJ20, hp2]
    dsimp only [m150_steadyP2, m150_cycleVortexCurrent, m150_cycleAffinityForce]
    apply (eq_div_iff_mul_eq (ne_of_gt hDpos)).mpr
    have hD0 : m150_triangleDenom R = R.k1_off * (R.k2_rev + R.g_off) + R.k2_fwd * R.g_off := by
      dsimp only [m150_triangleDenom]
      rw [hcat0, add_zero, add_zero]
    calc m150_triangleDenom R *
            (R.g_off * (((R.k2_fwd * R.k1_on + (R.k1_off + R.k2_fwd) * R.g_on) * p0) /
              m150_triangleDenom R) - R.g_on * p0)
      _ = R.g_off * ((R.k2_fwd * R.k1_on + (R.k1_off + R.k2_fwd) * R.g_on) * p0) -
            m150_triangleDenom R * (R.g_on * p0) := by
          rw [mul_sub, ← mul_assoc (m150_triangleDenom R) R.g_off _,
              mul_comm (m150_triangleDenom R) R.g_off,
              mul_assoc R.g_off (m150_triangleDenom R) _,
              mul_div_cancel_left _ (ne_of_gt hDpos)]
      _ = ((R.g_off * (R.k2_fwd * R.k1_on + (R.k1_off + R.k2_fwd) * R.g_on)) -
            (m150_triangleDenom R * R.g_on)) * p0 := by
          rw [← mul_assoc, ← mul_assoc, ← sub_mul]
      _ = ((R.k1_on * R.k2_fwd * R.g_off) - (R.k1_off * R.k2_rev * R.g_on)) * p0 := by
          rw [hD0]
          have hCore : R.g_off * (R.k2_fwd * R.k1_on + (R.k1_off + R.k2_fwd) * R.g_on) -
              (R.k1_off * (R.k2_rev + R.g_off) + R.k2_fwd * R.g_off) * R.g_on =
              (R.k1_on * R.k2_fwd * R.g_off) - (R.k1_off * R.k2_rev * R.g_on) := by
            have hA : R.g_off * (R.k2_fwd * R.k1_on + (R.k1_off + R.k2_fwd) * R.g_on) =
                (R.k1_on * R.k2_fwd * R.g_off) + ((R.k1_off + R.k2_fwd) * R.g_off) * R.g_on := by
              rw [mul_add, mul_comm R.k2_fwd R.k1_on, mul_comm R.g_off (R.k1_on * R.k2_fwd),
                  ← mul_assoc R.g_off (R.k1_off + R.k2_fwd) R.g_on,
                  mul_comm R.g_off (R.k1_off + R.k2_fwd)]
            have hB : (R.k1_off * (R.k2_rev + R.g_off) + R.k2_fwd * R.g_off) * R.g_on =
                (R.k1_off * R.k2_rev * R.g_on) + ((R.k1_off + R.k2_fwd) * R.g_off) * R.g_on := by
              rw [mul_add R.k1_off R.k2_rev R.g_off,
                  add_assoc (R.k1_off * R.k2_rev) (R.k1_off * R.g_off) (R.k2_fwd * R.g_off),
                  ← add_mul R.k1_off R.k2_fwd R.g_off,
                  add_mul (R.k1_off * R.k2_rev) ((R.k1_off + R.k2_fwd) * R.g_off) R.g_on]
            rw [hA, hB,
                sub_eq_add_neg ((R.k1_on * R.k2_fwd * R.g_off) + _) _,
                neg_add,
                add_add_add_comm (R.k1_on * R.k2_fwd * R.g_off) _ (-(R.k1_off * R.k2_rev * R.g_on)) _,
                add_neg_cancel (((R.k1_off + R.k2_fwd) * R.g_off) * R.g_on),
                add_zero, ← sub_eq_add_neg]
          rw [hCore]
  exact ⟨hJ20_eq.symm.trans hJ20_val, hJ12_eq_J01.symm, hJ20_eq⟩

-- ============================================================================
-- THEOREM 2: SINGLE-STAGE SELECTIVITY FLOOR (`err_1stage = (k_R + k_cat)/(k_W + k_cat) > γ`)
-- ============================================================================
theorem m150_single_stage_selectivity_floor {F : Type u} [OrderedField F]
    {k_on k_off_R k_off_W k_cat p0 p1_R p1_W : F}
    (hk_on : (0 : F) < k_on) (hp0 : (0 : F) < p0)
    (hk_R : (0 : F) < k_off_R) (hRW : k_off_R < k_off_W)
    (hKCL_R : k_on * p0 - (k_off_R + k_cat) * p1_R = 0)
    (hKCL_W : k_on * p0 - (k_off_W + k_cat) * p1_W = 0)
    (hk_cat_nn : (0 : F) ≤ k_cat) :
    let gamma := k_off_R / k_off_W
    (0 : F) < gamma ∧ gamma < 1 ∧
    p1_W / p1_R = m150_singleStageError k_off_R k_off_W k_cat ∧
    (k_cat = 0 → p1_W / p1_R = gamma) ∧
    ((0 : F) < k_cat → gamma < p1_W / p1_R ∧ p1_W / p1_R < 1) := by
  intro gamma
  have hk_W : (0 : F) < k_off_W := OrderedField.lt_trans hk_R hRW
  have hdR : (0 : F) < k_off_R + k_cat := add_pos_of_pos_of_nonneg hk_R hk_cat_nn
  have hdW : (0 : F) < k_off_W + k_cat := add_pos_of_pos_of_nonneg hk_W hk_cat_nn
  have hnum : (0 : F) < k_on * p0 := OrderedField.mul_pos hk_on hp0
  have hGamPos : (0 : F) < gamma := div_pos hk_R hk_W
  have hGamLt1 : gamma < 1 := by
    dsimp only [gamma]
    have hm := mul_lt_mul_of_pos_right hRW (inv_pos hk_W)
    rw [← div_eq_mul_inv k_off_R k_off_W, mul_inv_cancel (ne_of_gt hk_W)] at hm
    exact hm
  have hp1R : p1_R = (k_on * p0) / (k_off_R + k_cat) := by
    apply (eq_div_iff_mul_eq (ne_of_gt hdR)).mpr
    exact (sub_eq_zero_iff.mp hKCL_R).symm
  have hp1W : p1_W = (k_on * p0) / (k_off_W + k_cat) := by
    apply (eq_div_iff_mul_eq (ne_of_gt hdW)).mpr
    exact (sub_eq_zero_iff.mp hKCL_W).symm
  have hRatio : p1_W / p1_R = m150_singleStageError k_off_R k_off_W k_cat := by
    rw [hp1W, hp1R]
    exact m150_div_div_cancel_common (ne_of_gt hnum) (ne_of_gt hdR) (ne_of_gt hdW)
  refine ⟨hGamPos, hGamLt1, hRatio, ?_, ?_⟩
  · intro hc0
    rw [hRatio]
    dsimp only [m150_singleStageError, gamma]
    rw [hc0, add_zero, add_zero]
  · intro hc_pos
    rw [hRatio]
    dsimp only [m150_singleStageError, gamma]
    constructor
    · apply (m150_div_lt_div_iff hk_W hdW).mpr
      rw [mul_add k_off_R k_off_W k_cat, add_mul k_off_R k_cat k_off_W]
      have hSub : ((k_off_R * k_off_W + k_cat * k_off_W) -
          (k_off_R * k_off_W + k_off_R * k_cat)) = (k_off_W - k_off_R) * k_cat := by
        rw [sub_eq_add_neg, neg_add,
            add_add_add_comm (k_off_R * k_off_W) (k_cat * k_off_W)
              (-(k_off_R * k_off_W)) (-(k_off_R * k_cat)),
            add_neg_cancel, zero_add, mul_comm k_cat k_off_W,
            ← sub_eq_add_neg, ← sub_mul]
      apply lt_of_sub_pos
      rw [hSub]
      exact OrderedField.mul_pos (sub_pos_of_lt hRW) hc_pos
    · have hLt : k_off_R + k_cat < k_off_W + k_cat := by
        rw [add_comm k_off_R k_cat, add_comm k_off_W k_cat]
        exact OrderedField.add_lt_add_left hRW k_cat
      have hm := mul_lt_mul_of_pos_right hLt (inv_pos hdW)
      rw [← div_eq_mul_inv (k_off_R + k_cat) _, mul_inv_cancel (ne_of_gt hdW)] at hm
      exact hm

-- ============================================================================
-- THEOREM 3: TWO-STAGE EQUILIBRIUM WEGSCHEIDER SELECTIVITY NO-GO CEILING
-- ============================================================================
theorem m150_two_stage_detailed_balance_wegscheider_selectivity_nogo
    {F : Type u} [OrderedField F]
    (RR RW : m150_TriangleRates F) (p0 : F)
    (hp0 : (0 : F) < p0) (hg_on : (0 : F) < RR.g_on)
    (hk1_off_R : (0 : F) < RR.k1_off) (hk1_off_W : (0 : F) < RW.k1_off)
    (hk2_fwd_R : (0 : F) < RR.k2_fwd) (hk2_fwd_W : (0 : F) < RW.k2_fwd)
    (hg_off_R : (0 : F) < RR.g_off) (hg_off_W : (0 : F) < RW.g_off)
    (hk2_rev_R : (0 : F) ≤ RR.k2_rev) (hk2_rev_W : (0 : F) ≤ RW.k2_rev)
    (hcat_R : RR.k_cat = 0) (hcat_W : RW.k_cat = 0)
    (hSameGon : RW.g_on = RR.g_on)
    (hWeg_R : RR.k1_on * RR.k2_fwd * RR.g_off = RR.k1_off * RR.k2_rev * RR.g_on)
    (hWeg_W : RW.k1_on * RW.k2_fwd * RW.g_off = RW.k1_off * RW.k2_rev * RW.g_on) :
    m150_steadyP2 RR p0 = (RR.g_on * p0) / RR.g_off ∧
    m150_steadyP2 RW p0 = (RR.g_on * p0) / RW.g_off ∧
    m150_cycleVortexCurrent RR p0 = 0 ∧
    m150_cycleVortexCurrent RW p0 = 0 ∧
    m150_steadyP2 RW p0 / m150_steadyP2 RR p0 = RR.g_off / RW.g_off := by
  have hCollapse : ∀ (R : m150_TriangleRates F),
      (0 : F) < R.k1_off → (0 : F) < R.k2_fwd → (0 : F) < R.g_off → (0 : F) ≤ R.k2_rev →
      R.k_cat = 0 →
      R.k1_on * R.k2_fwd * R.g_off = R.k1_off * R.k2_rev * R.g_on →
      m150_steadyP2 R p0 = (R.g_on * p0) / R.g_off ∧
      m150_cycleVortexCurrent R p0 = 0 := by
    intro R hk1 hk2 hg hrev hc0 hWeg
    have hcat_nn : (0 : F) ≤ R.k_cat := by
      rw [hc0]
      exact le_refl 0
    have hDpos := m150_denom_pos R hk1 hk2 hg hrev hcat_nn
    have hJ0 : m150_cycleVortexCurrent R p0 = 0 := by
      dsimp only [m150_cycleVortexCurrent, m150_cycleAffinityForce]
      rw [hWeg, sub_self, zero_mul, div_eq_mul_inv, zero_mul]
    have hP2 : m150_steadyP2 R p0 = (R.g_on * p0) / R.g_off := by
      dsimp only [m150_steadyP2]
      apply (m150_div_eq_div_iff (ne_of_gt hDpos) (ne_of_gt hg)).mpr
      dsimp only [m150_triangleDenom]
      rw [hc0, add_zero, add_zero]
      calc ((R.k2_fwd * R.k1_on + (R.k1_off + R.k2_fwd) * R.g_on) * p0) * R.g_off
        _ = ((R.k1_on * R.k2_fwd * R.g_off) + ((R.k1_off + R.k2_fwd) * R.g_on) * R.g_off) * p0 := by
            rw [mul_comm _ p0, mul_assoc p0 _ R.g_off, mul_comm p0 _,
                add_mul, mul_comm R.k2_fwd R.k1_on]
        _ = ((R.k1_off * (R.k2_rev + R.g_off) + R.k2_fwd * R.g_off) * R.g_on) * p0 := by
            rw [hWeg, add_mul R.k1_off R.k2_fwd R.g_on,
                add_mul (R.k1_off * R.g_on) (R.k2_fwd * R.g_on) R.g_off,
                mul_assoc R.k1_off R.g_on R.g_off, mul_comm R.g_on R.g_off,
                ← mul_assoc R.k1_off R.g_off R.g_on,
                mul_assoc R.k2_fwd R.g_on R.g_off, mul_comm R.g_on R.g_off,
                ← mul_assoc R.k2_fwd R.g_off R.g_on,
                ← add_assoc (R.k1_off * R.k2_rev * R.g_on) (R.k1_off * R.g_off * R.g_on) _,
                ← add_mul (R.k1_off * R.k2_rev) (R.k1_off * R.g_off) R.g_on,
                ← mul_add R.k1_off R.k2_rev R.g_off,
                ← add_mul (R.k1_off * (R.k2_rev + R.g_off)) (R.k2_fwd * R.g_off) R.g_on]
        _ = (R.g_on * p0) * (R.k1_off * (R.k2_rev + R.g_off) + R.k2_fwd * R.g_off) := by
            rw [mul_assoc _ R.g_on p0, mul_comm _ (R.g_on * p0)]
    exact ⟨hP2, hJ0⟩
  have hR := hCollapse RR hk1_off_R hk2_fwd_R hg_off_R hk2_rev_R hcat_R hWeg_R
  have hW := hCollapse RW hk1_off_W hk2_fwd_W hg_off_W hk2_rev_W hcat_W hWeg_W
  have hWp2 : m150_steadyP2 RW p0 = (RR.g_on * p0) / RW.g_off := by
    rw [hW.1, hSameGon]
  have hNumNe : RR.g_on * p0 ≠ 0 := ne_of_gt (OrderedField.mul_pos hg_on hp0)
  have hRatio : m150_steadyP2 RW p0 / m150_steadyP2 RR p0 = RR.g_off / RW.g_off := by
    rw [hWp2, hR.1]
    exact m150_div_div_cancel_common hNumNe (ne_of_gt hg_off_R) (ne_of_gt hg_off_W)
  exact ⟨hR.1, hWp2, hR.2, hW.2, hRatio⟩

-- ============================================================================
-- THEOREM 4: ACTIVE-RESET TWO-STAGE ERROR MULTIPLICATIVE FACTORIZATION
-- ============================================================================
theorem m150_active_reset_two_stage_error_factorization {F : Type u} [OrderedField F]
    {k1_on k1_off_R k1_off_W k2_fwd g_off_R g_off_W k_cat p0 : F}
    (hk1_on : (0 : F) < k1_on) (hp0 : (0 : F) < p0)
    (hk1_R : (0 : F) < k1_off_R) (hk1_W : (0 : F) < k1_off_W)
    (hk2_fwd : (0 : F) < k2_fwd)
    (hg_R : (0 : F) < g_off_R) (hg_W : (0 : F) < g_off_W)
    (hk_cat : (0 : F) ≤ k_cat) :
    let RR := m150_activeRates k1_on k1_off_R k2_fwd g_off_R k_cat
    let RW := m150_activeRates k1_on k1_off_W k2_fwd g_off_W k_cat
    m150_triangleDenom RR = (k1_off_R + k2_fwd) * (g_off_R + k_cat) ∧
    m150_triangleDenom RW = (k1_off_W + k2_fwd) * (g_off_W + k_cat) ∧
    m150_steadyP2 RW p0 / m150_steadyP2 RR p0 =
      m150_singleStageError k1_off_R k1_off_W k2_fwd *
        m150_singleStageError g_off_R g_off_W k_cat := by
  intro RR RW
  have hDen : ∀ (k1_off g_off : F),
      m150_triangleDenom (m150_activeRates k1_on k1_off k2_fwd g_off k_cat) =
      (k1_off + k2_fwd) * (g_off + k_cat) := by
    intro k1_off g_off
    dsimp only [m150_triangleDenom, m150_activeRates]
    rw [zero_add, ← add_mul]
  have hDenR := hDen k1_off_R g_off_R
  have hDenW := hDen k1_off_W g_off_W
  have hP2 : ∀ (k1_off g_off : F),
      m150_steadyP2 (m150_activeRates k1_on k1_off k2_fwd g_off k_cat) p0 =
      ((k2_fwd * k1_on) * p0) / ((k1_off + k2_fwd) * (g_off + k_cat)) := by
    intro k1_off g_off
    dsimp only [m150_steadyP2]
    rw [hDen k1_off g_off]
    dsimp only [m150_activeRates]
    rw [mul_zero, add_zero]
  have hdR1 : (0 : F) < k1_off_R + k2_fwd := add_pos hk1_R hk2_fwd
  have hdW1 : (0 : F) < k1_off_W + k2_fwd := add_pos hk1_W hk2_fwd
  have hdR2 : (0 : F) < g_off_R + k_cat := add_pos_of_pos_of_nonneg hg_R hk_cat
  have hdW2 : (0 : F) < g_off_W + k_cat := add_pos_of_pos_of_nonneg hg_W hk_cat
  have hNumPos : (0 : F) < (k2_fwd * k1_on) * p0 :=
    OrderedField.mul_pos (OrderedField.mul_pos hk2_fwd hk1_on) hp0
  have hDR : (0 : F) < (k1_off_R + k2_fwd) * (g_off_R + k_cat) := OrderedField.mul_pos hdR1 hdR2
  have hDW : (0 : F) < (k1_off_W + k2_fwd) * (g_off_W + k_cat) := OrderedField.mul_pos hdW1 hdW2
  have hFact : m150_steadyP2 RW p0 / m150_steadyP2 RR p0 =
      m150_singleStageError k1_off_R k1_off_W k2_fwd *
        m150_singleStageError g_off_R g_off_W k_cat := by
    rw [hP2 k1_off_W g_off_W, hP2 k1_off_R g_off_R,
        m150_div_div_cancel_common (ne_of_gt hNumPos) (ne_of_gt hDR) (ne_of_gt hDW)]
    dsimp only [m150_singleStageError]
    exact (m150_div_mul_div (k1_off_R + k2_fwd) (g_off_R + k_cat)
      (ne_of_gt hdW1) (ne_of_gt hdW2)).symm
  exact ⟨hDenR, hDenW, hFact⟩

-- ============================================================================
-- THEOREM 5: DRIVEN IRREVERSIBLE RESET QUADRATIC ERROR COLLAPSE (`γ → γ²`)
-- ============================================================================
theorem m150_driven_irreversible_reset_quadratic_error_collapse {F : Type u} [OrderedField F]
    {gamma k1_on Kw Gw k2_fwd k_cat p0 : F}
    (hGam0 : (0 : F) < gamma) (hGam1 : gamma < 1)
    (hk1_on : (0 : F) < k1_on) (hp0 : (0 : F) < p0)
    (hKw : (0 : F) < Kw) (hGw : (0 : F) < Gw)
    (hk2_fwd : (0 : F) < k2_fwd) (hk_cat : (0 : F) < k_cat) :
    let RR := m150_activeRates k1_on (gamma * Kw) k2_fwd (gamma * Gw) k_cat
    let RW := m150_activeRates k1_on Kw k2_fwd Gw k_cat
    let err2 := m150_steadyP2 RW p0 / m150_steadyP2 RR p0
    sq gamma < err2 ∧
    (err2 < gamma ↔ k2_fwd * k_cat < (gamma * Kw) * Gw) ∧
    (m150_singleStageError (gamma * Kw) Kw 0 * m150_singleStageError (gamma * Gw) Gw 0 = sq gamma) := by
  intro RR RW err2
  have hKr : (0 : F) < gamma * Kw := OrderedField.mul_pos hGam0 hKw
  have hGr : (0 : F) < gamma * Gw := OrderedField.mul_pos hGam0 hGw
  have hKrLt : gamma * Kw < Kw := by
    have hm := mul_lt_mul_of_pos_right hGam1 hKw
    rw [one_mul] at hm
    exact hm
  have hGrLt : gamma * Gw < Gw := by
    have hm := mul_lt_mul_of_pos_right hGam1 hGw
    rw [one_mul] at hm
    exact hm
  have hFact := (m150_active_reset_two_stage_error_factorization
    hk1_on hp0 hKr hKw hk2_fwd hGr hGw (le_of_lt hk_cat)).2.2
  have hGamKw : (gamma * Kw) / Kw = gamma := mul_div_cancel_right gamma (ne_of_gt hKw)
  have hGamGw : (gamma * Gw) / Gw = gamma := mul_div_cancel_right gamma (ne_of_gt hGw)
  have hLim : m150_singleStageError (gamma * Kw) Kw 0 *
      m150_singleStageError (gamma * Gw) Gw 0 = sq gamma := by
    dsimp only [m150_singleStageError, sq]
    rw [add_zero, add_zero, add_zero, add_zero, hGamKw, hGamGw]
  have hdW1 : (0 : F) < Kw + k2_fwd := add_pos hKw hk2_fwd
  have hdW2 : (0 : F) < Gw + k_cat := add_pos hGw hk_cat
  have hs1_gt : gamma < m150_singleStageError (gamma * Kw) Kw k2_fwd := by
    have hlt : (gamma * Kw) / Kw < m150_singleStageError (gamma * Kw) Kw k2_fwd := by
      dsimp only [m150_singleStageError]
      apply (m150_div_lt_div_iff hKw hdW1).mpr
      rw [mul_add (gamma * Kw) Kw k2_fwd, add_mul (gamma * Kw) k2_fwd Kw,
          mul_comm k2_fwd Kw]
      exact OrderedField.add_lt_add_left (mul_lt_mul_of_pos_right hKrLt hk2_fwd)
        ((gamma * Kw) * Kw)
    rw [hGamKw] at hlt
    exact hlt
  have hs2_gt : gamma < m150_singleStageError (gamma * Gw) Gw k_cat := by
    have hlt : (gamma * Gw) / Gw < m150_singleStageError (gamma * Gw) Gw k_cat := by
      dsimp only [m150_singleStageError]
      apply (m150_div_lt_div_iff hGw hdW2).mpr
      rw [mul_add (gamma * Gw) Gw k_cat, add_mul (gamma * Gw) k_cat Gw,
          mul_comm k_cat Gw]
      exact OrderedField.add_lt_add_left (mul_lt_mul_of_pos_right hGrLt hk_cat)
        ((gamma * Gw) * Gw)
    rw [hGamGw] at hlt
    exact hlt
  have hs1_pos : (0 : F) < m150_singleStageError (gamma * Kw) Kw k2_fwd :=
    OrderedField.lt_trans hGam0 hs1_gt
  have hGtSq : sq gamma < err2 := by
    dsimp only [err2, sq]
    rw [hFact]
    exact OrderedField.lt_trans
      (mul_lt_mul_of_pos_right hs1_gt hGam0)
      (mul_lt_mul_of_pos_left hs2_gt hs1_pos)
  have hSubBoltIff : err2 < gamma ↔ k2_fwd * k_cat < (gamma * Kw) * Gw := by
    dsimp only [err2]
    rw [hFact]
    dsimp only [m150_singleStageError]
    have hProd : ((gamma * Kw + k2_fwd) / (Kw + k2_fwd)) * ((gamma * Gw + k_cat) / (Gw + k_cat)) =
        ((gamma * Kw + k2_fwd) * (gamma * Gw + k_cat)) / ((Kw + k2_fwd) * (Gw + k_cat)) :=
      m150_div_mul_div _ _ (ne_of_gt hdW1) (ne_of_gt hdW2)
    have hGam1Eq : gamma / (1 : F) = gamma := m150_div_one_eq gamma
    rw [hProd]
    have hDenPos : (0 : F) < (Kw + k2_fwd) * (Gw + k_cat) := OrderedField.mul_pos hdW1 hdW2
    have h1 : ((gamma * Kw + k2_fwd) * (gamma * Gw + k_cat)) / ((Kw + k2_fwd) * (Gw + k_cat)) < gamma ↔
        ((gamma * Kw + k2_fwd) * (gamma * Gw + k_cat)) / ((Kw + k2_fwd) * (Gw + k_cat)) < gamma / (1 : F) := by
      constructor
      · intro h
        rw [hGam1Eq]
        exact h
      · intro h
        rw [hGam1Eq] at h
        exact h
    apply Iff.trans h1
    apply Iff.trans (m150_div_lt_div_iff hDenPos m150_zero_lt_one)
    rw [mul_one]
    let Ccross := (gamma * Kw) * k_cat + (gamma * Gw) * k2_fwd
    have hLHS : (gamma * Kw + k2_fwd) * (gamma * Gw + k_cat) =
        Ccross + ((gamma * Kw) * (gamma * Gw) + k2_fwd * k_cat) := by
      dsimp only [Ccross]
      rw [add_mul (gamma * Kw) k2_fwd (gamma * Gw + k_cat),
          mul_add (gamma * Kw) (gamma * Gw) k_cat,
          mul_add k2_fwd (gamma * Gw) k_cat,
          mul_comm k2_fwd (gamma * Gw),
          add_add_add_comm ((gamma * Kw) * (gamma * Gw)) ((gamma * Kw) * k_cat)
            ((gamma * Gw) * k2_fwd) (k2_fwd * k_cat),
          add_comm ((gamma * Kw) * (gamma * Gw) + (gamma * Gw) * k2_fwd) _,
          add_add_add_comm ((gamma * Kw) * k_cat) (k2_fwd * k_cat)
            ((gamma * Kw) * (gamma * Gw)) ((gamma * Gw) * k2_fwd),
          add_comm (k2_fwd * k_cat) ((gamma * Gw) * k2_fwd)]
      exact add_add_add_comm _ _ _ _
    have hRHS : gamma * ((Kw + k2_fwd) * (Gw + k_cat)) =
        Ccross + ((gamma * Kw) * Gw + gamma * (k2_fwd * k_cat)) := by
      dsimp only [Ccross]
      rw [add_mul Kw k2_fwd (Gw + k_cat),
          mul_add Kw Gw k_cat, mul_add k2_fwd Gw k_cat,
          mul_add gamma (Kw * Gw + Kw * k_cat) (k2_fwd * Gw + k2_fwd * k_cat),
          mul_add gamma (Kw * Gw) (Kw * k_cat),
          mul_add gamma (k2_fwd * Gw) (k2_fwd * k_cat),
          ← mul_assoc gamma Kw Gw, ← mul_assoc gamma Kw k_cat,
          mul_comm k2_fwd Gw, ← mul_assoc gamma Gw k2_fwd,
          add_add_add_comm ((gamma * Kw) * Gw) ((gamma * Kw) * k_cat)
            ((gamma * Gw) * k2_fwd) (gamma * (k2_fwd * k_cat)),
          add_comm ((gamma * Kw) * Gw + (gamma * Gw) * k2_fwd) _,
          add_add_add_comm ((gamma * Kw) * k_cat) (gamma * (k2_fwd * k_cat))
            ((gamma * Kw) * Gw) ((gamma * Gw) * k2_fwd),
          add_comm (gamma * (k2_fwd * k_cat)) ((gamma * Gw) * k2_fwd)]
      exact add_add_add_comm _ _ _ _
    rw [hLHS, hRHS]
    have h1mGam : (0 : F) < 1 - gamma := sub_pos_of_lt hGam1
    have hDiffId : ((gamma * Kw) * Gw + gamma * (k2_fwd * k_cat)) -
        ((gamma * Kw) * (gamma * Gw) + k2_fwd * k_cat) =
        (1 - gamma) * ((gamma * Kw) * Gw - k2_fwd * k_cat) := by
      have hKG : (gamma * Kw) * Gw - (gamma * Kw) * (gamma * Gw) =
          (1 - gamma) * ((gamma * Kw) * Gw) := by
        calc (gamma * Kw) * Gw - (gamma * Kw) * (gamma * Gw)
          _ = (gamma * Kw) * (1 * Gw - gamma * Gw) := by
              rw [one_mul, mul_sub]
          _ = (gamma * Kw) * ((1 - gamma) * Gw) := by rw [← sub_mul]
          _ = (1 - gamma) * ((gamma * Kw) * Gw) := by
              rw [← mul_assoc (gamma * Kw) (1 - gamma) Gw,
                  mul_comm (gamma * Kw) (1 - gamma), mul_assoc]
      have hKC : (k2_fwd * k_cat) - gamma * (k2_fwd * k_cat) =
          (1 - gamma) * (k2_fwd * k_cat) := by
        calc (k2_fwd * k_cat) - gamma * (k2_fwd * k_cat)
          _ = 1 * (k2_fwd * k_cat) - gamma * (k2_fwd * k_cat) := by rw [one_mul]
          _ = (1 - gamma) * (k2_fwd * k_cat) := (sub_mul 1 gamma (k2_fwd * k_cat)).symm
      calc ((gamma * Kw) * Gw + gamma * (k2_fwd * k_cat)) -
              ((gamma * Kw) * (gamma * Gw) + k2_fwd * k_cat)
        _ = ((gamma * Kw) * Gw - (gamma * Kw) * (gamma * Gw)) -
              ((k2_fwd * k_cat) - gamma * (k2_fwd * k_cat)) := by
            rw [sub_eq_add_neg ((gamma * Kw) * Gw + _) _, neg_add,
                add_add_add_comm ((gamma * Kw) * Gw) (gamma * (k2_fwd * k_cat))
                  (-((gamma * Kw) * (gamma * Gw))) (-(k2_fwd * k_cat)),
                ← sub_eq_add_neg ((gamma * Kw) * Gw) _,
                ← sub_eq_add_neg (gamma * (k2_fwd * k_cat)) (k2_fwd * k_cat),
                ← neg_sub (k2_fwd * k_cat) (gamma * (k2_fwd * k_cat)),
                ← sub_eq_add_neg]
        _ = (1 - gamma) * ((gamma * Kw) * Gw - k2_fwd * k_cat) := by
            rw [hKG, hKC, ← mul_sub]
    constructor
    · intro hlt
      have hs := OrderedField.add_lt_add_left hlt (-Ccross)
      rw [← add_assoc (-Ccross) Ccross _, ← add_assoc (-Ccross) Ccross _,
          neg_add_cancel Ccross, zero_add, zero_add] at hs
      have hPos := sub_pos_of_lt hs
      rw [hDiffId] at hPos
      have hm := mul_lt_mul_of_pos_left hPos (inv_pos h1mGam)
      rw [mul_zero, ← mul_assoc (inv (1 - gamma)) (1 - gamma) _,
          inv_mul_cancel (ne_of_gt h1mGam), one_mul] at hm
      exact lt_of_sub_pos hm
    · intro hlt
      have hPos := OrderedField.mul_pos h1mGam (sub_pos_of_lt hlt)
      rw [← hDiffId] at hPos
      exact OrderedField.add_lt_add_left (lt_of_sub_pos hPos) Ccross
  exact ⟨hGtSq, hSubBoltIff, hLim⟩

-- ============================================================================
-- THEOREM 6: SINGLE-EDGE RESET IRREVERSIBILITY VIOLATES γ EVEN WITH k2_rev >= 0
-- ============================================================================
theorem m150_reversible_internal_step_reset_only_sub_boltzmann {F : Type u} [OrderedField F]
    {gamma k1_on Kw Gw k2_fwd k2_rev p0 : F}
    (hGam0 : (0 : F) < gamma) (hGam1 : gamma < 1)
    (hk1_on : (0 : F) < k1_on) (hp0 : (0 : F) < p0)
    (hKw : (0 : F) < Kw) (hGw : (0 : F) < Gw)
    (hk2_fwd : (0 : F) < k2_fwd) (hk2_rev : (0 : F) ≤ k2_rev) :
    let RR : m150_TriangleRates F := {
      k1_on := k1_on, k1_off := gamma * Kw, k2_fwd := k2_fwd,
      k2_rev := k2_rev, g_off := gamma * Gw, g_on := 0, k_cat := 0
    }
    let RW : m150_TriangleRates F := {
      k1_on := k1_on, k1_off := Kw, k2_fwd := k2_fwd,
      k2_rev := k2_rev, g_off := Gw, g_on := 0, k_cat := 0
    }
    sq gamma < m150_steadyP2 RW p0 / m150_steadyP2 RR p0 ∧
    m150_steadyP2 RW p0 / m150_steadyP2 RR p0 < gamma := by
  intro RR RW
  have hKr : (0 : F) < gamma * Kw := OrderedField.mul_pos hGam0 hKw
  have hGr : (0 : F) < gamma * Gw := OrderedField.mul_pos hGam0 hGw
  have hDR := m150_denom_pos RR hKr hk2_fwd hGr hk2_rev (le_refl 0)
  have hDW := m150_denom_pos RW hKw hk2_fwd hGw hk2_rev (le_refl 0)
  have hNumPos : (0 : F) < (k2_fwd * k1_on) * p0 :=
    OrderedField.mul_pos (OrderedField.mul_pos hk2_fwd hk1_on) hp0
  have hRatio : m150_steadyP2 RW p0 / m150_steadyP2 RR p0 =
      m150_triangleDenom RR / m150_triangleDenom RW := by
    dsimp only [m150_steadyP2, RR, RW]
    rw [mul_zero, add_zero, mul_zero, add_zero]
    exact m150_div_div_cancel_common (ne_of_gt hNumPos) (ne_of_gt hDR) (ne_of_gt hDW)
  rw [hRatio]
  have hDenR : m150_triangleDenom RR =
      gamma * ((gamma * Kw) * Gw + (Kw * k2_rev + k2_fwd * Gw)) := by
    dsimp only [m150_triangleDenom, RR]
    rw [add_zero, add_zero, mul_add (gamma * Kw) k2_rev (gamma * Gw),
        mul_assoc gamma Kw k2_rev,
        mul_comm (gamma * Kw) (gamma * Gw), mul_assoc gamma Gw (gamma * Kw),
        mul_comm Gw (gamma * Kw),
        ← mul_assoc k2_fwd gamma Gw, mul_comm k2_fwd gamma, mul_assoc gamma k2_fwd Gw,
        add_comm (gamma * (Kw * k2_rev)) (gamma * ((gamma * Kw) * Gw)),
        add_assoc (gamma * ((gamma * Kw) * Gw)) (gamma * (Kw * k2_rev)) (gamma * (k2_fwd * Gw)),
        ← mul_add gamma (Kw * k2_rev) (k2_fwd * Gw),
        ← mul_add gamma ((gamma * Kw) * Gw) (Kw * k2_rev + k2_fwd * Gw)]
  have hDenW : m150_triangleDenom RW = Kw * Gw + (Kw * k2_rev + k2_fwd * Gw) := by
    dsimp only [m150_triangleDenom, RW]
    rw [add_zero, add_zero, mul_add Kw k2_rev Gw,
        add_comm (Kw * k2_rev) (Kw * Gw), add_assoc (Kw * Gw) (Kw * k2_rev) (k2_fwd * Gw)]
  have hTailPos : (0 : F) < Kw * k2_rev + k2_fwd * Gw :=
    add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt hKw) hk2_rev) (OrderedField.mul_pos hk2_fwd hGw)
  constructor
  · have hlt : (sq gamma) / (1 : F) < m150_triangleDenom RR / m150_triangleDenom RW := by
      apply (m150_div_lt_div_iff m150_zero_lt_one hDW).mpr
      rw [mul_one, hDenR, hDenW]
      dsimp only [sq]
      rw [mul_add (gamma * gamma) (Kw * Gw) _, mul_add gamma ((gamma * Kw) * Gw) _,
          ← mul_assoc gamma (gamma * Kw) Gw, ← mul_assoc gamma gamma Kw,
          mul_assoc (gamma * gamma) Kw Gw]
      have hTailLt : (gamma * gamma) * (Kw * k2_rev + k2_fwd * Gw) <
          gamma * (Kw * k2_rev + k2_fwd * Gw) := by
        have hg2 : gamma * gamma < gamma := by
          have hm := mul_lt_mul_of_pos_left hGam1 hGam0
          rw [mul_one] at hm
          exact hm
        exact mul_lt_mul_of_pos_right hg2 hTailPos
      exact OrderedField.add_lt_add_left hTailLt ((gamma * gamma) * (Kw * Gw))
    rw [m150_div_one_eq (sq gamma)] at hlt
    exact hlt
  · have hlt : m150_triangleDenom RR / m150_triangleDenom RW < gamma / (1 : F) := by
      apply (m150_div_lt_div_iff hDW m150_zero_lt_one).mpr
      rw [mul_one, hDenR, hDenW]
      apply mul_lt_mul_of_pos_left _ hGam0
      have hHeadLt : (gamma * Kw) * Gw < Kw * Gw := by
        have hm := mul_lt_mul_of_pos_right hGam1 hKw
        rw [one_mul] at hm
        exact mul_lt_mul_of_pos_right hm hGw
      rw [add_comm ((gamma * Kw) * Gw) _, add_comm (Kw * Gw) _]
      exact OrderedField.add_lt_add_left hHeadLt (Kw * k2_rev + k2_fwd * Gw)
    rw [m150_div_one_eq gamma] at hlt
    exact hlt

-- ============================================================================
-- THEOREM 7: SUB-BOLTZMANN ACCURACY IMPLIES NON-ZERO CYCLIC VORTEX CIRCULATION
-- ============================================================================
theorem m150_sub_boltzmann_accuracy_implies_nonzero_vortex_circulation
    {F : Type u} [OrderedField F]
    {gamma k1_on Kw Gw k2_fwd k2_rev g_on p0 : F}
    (hGam0 : (0 : F) < gamma)
    (hk1_on : (0 : F) < k1_on) (hp0 : (0 : F) < p0)
    (hKw : (0 : F) < Kw) (hGw : (0 : F) < Gw)
    (hk2_fwd : (0 : F) < k2_fwd) (hk2_rev : (0 : F) ≤ k2_rev)
    (hg_on : (0 : F) ≤ g_on) :
    let RR : m150_TriangleRates F := {
      k1_on := k1_on, k1_off := gamma * Kw, k2_fwd := k2_fwd,
      k2_rev := k2_rev, g_off := gamma * Gw, g_on := g_on, k_cat := 0
    }
    let RW : m150_TriangleRates F := {
      k1_on := k1_on, k1_off := Kw, k2_fwd := k2_fwd,
      k2_rev := k2_rev, g_off := Gw, g_on := g_on, k_cat := 0
    }
    m150_steadyP2 RW p0 / m150_steadyP2 RR p0 < gamma →
      m150_cycleVortexCurrent RR p0 ≠ 0 ∧ m150_cycleVortexCurrent RW p0 ≠ 0 := by
  intro RR RW hSubBolt
  have hKr : (0 : F) < gamma * Kw := OrderedField.mul_pos hGam0 hKw
  have hGr : (0 : F) < gamma * Gw := OrderedField.mul_pos hGam0 hGw
  have hDR := m150_denom_pos RR hKr hk2_fwd hGr hk2_rev (le_refl 0)
  have hDW := m150_denom_pos RW hKw hk2_fwd hGw hk2_rev (le_refl 0)
  have hForceScale : m150_cycleAffinityForce RR = gamma * m150_cycleAffinityForce RW := by
    dsimp only [m150_cycleAffinityForce, RR, RW]
    rw [mul_sub gamma,
        ← mul_assoc (k1_on * k2_fwd) gamma Gw, mul_comm (k1_on * k2_fwd) gamma,
        mul_assoc gamma (k1_on * k2_fwd) Gw,
        mul_assoc (gamma * Kw) k2_rev g_on, mul_assoc gamma Kw (k2_rev * g_on),
        ← mul_assoc Kw k2_rev g_on]
  have hNotZeroW : m150_cycleAffinityForce RW ≠ 0 := by
    intro hF0
    have hWegW : k1_on * k2_fwd * Gw = Kw * k2_rev * g_on := sub_eq_zero_iff.mp hF0
    have hFR0 : m150_cycleAffinityForce RR = 0 := by rw [hForceScale, hF0, mul_zero]
    have hWegR : k1_on * k2_fwd * (gamma * Gw) = (gamma * Kw) * k2_rev * g_on :=
      sub_eq_zero_iff.mp hFR0
    cases (le_iff_lt_or_eq 0 g_on).mp hg_on with
    | inl hgon_pos =>
      have hNogo := m150_two_stage_detailed_balance_wegscheider_selectivity_nogo
        RR RW p0 hp0 hgon_pos hKr hKw hk2_fwd hk2_fwd hGr hGw hk2_rev hk2_rev
        rfl rfl rfl hWegR hWegW
      have hGamEq : RR.g_off / RW.g_off = gamma := by
        dsimp only [RR, RW]
        exact mul_div_cancel_right gamma (ne_of_gt hGw)
      rw [hNogo.2.2.2.2, hGamEq] at hSubBolt
      exact OrderedField.lt_irrefl gamma hSubBolt
    | inr hgon_zero =>
      have hFwdPos : (0 : F) < k1_on * k2_fwd * Gw :=
        OrderedField.mul_pos (OrderedField.mul_pos hk1_on hk2_fwd) hGw
      have hZeroFwd : k1_on * k2_fwd * Gw = 0 := by
        rw [hWegW, ← hgon_zero, mul_zero]
      exact (ne_of_gt hFwdPos) hZeroFwd
  have hNotZeroR : m150_cycleAffinityForce RR ≠ 0 := by
    rw [hForceScale]
    exact mul_ne_zero (ne_of_gt hGam0) hNotZeroW
  have hJR_ne : m150_cycleVortexCurrent RR p0 ≠ 0 := by
    intro hJ0
    dsimp only [m150_cycleVortexCurrent] at hJ0
    have hm : m150_triangleDenom RR * ((m150_cycleAffinityForce RR * p0) / m150_triangleDenom RR) =
        m150_triangleDenom RR * 0 := by
      rw [hJ0]
    rw [mul_div_cancel_left _ (ne_of_gt hDR), mul_zero] at hm
    exact (mul_ne_zero hNotZeroR (ne_of_gt hp0)) hm
  have hJW_ne : m150_cycleVortexCurrent RW p0 ≠ 0 := by
    intro hJ0
    dsimp only [m150_cycleVortexCurrent] at hJ0
    have hm : m150_triangleDenom RW * ((m150_cycleAffinityForce RW * p0) / m150_triangleDenom RW) =
        m150_triangleDenom RW * 0 := by
      rw [hJ0]
    rw [mul_div_cancel_left _ (ne_of_gt hDW), mul_zero] at hm
    exact (mul_ne_zero hNotZeroW (ne_of_gt hp0)) hm
  exact ⟨hJR_ne, hJW_ne⟩

-- ============================================================================
-- THEOREM 8: CYCLIC VORTEX DISSIPATION POWER POSITIVITY (SECOND-LAW EMERGENCE)
-- ============================================================================
theorem m150_cyclic_vortex_dissipation_work_positivity
    {F : Type u} [OrderedField F]
    {gamma k1_on Kw Gw k2_fwd k2_rev g_on p0 : F}
    (hGam0 : (0 : F) < gamma)
    (hk1_on : (0 : F) < k1_on) (hp0 : (0 : F) < p0)
    (hKw : (0 : F) < Kw) (hGw : (0 : F) < Gw)
    (hk2_fwd : (0 : F) < k2_fwd) (hk2_rev : (0 : F) ≤ k2_rev)
    (hg_on : (0 : F) ≤ g_on) :
    let RR : m150_TriangleRates F := {
      k1_on := k1_on, k1_off := gamma * Kw, k2_fwd := k2_fwd,
      k2_rev := k2_rev, g_off := gamma * Gw, g_on := g_on, k_cat := 0
    }
    let RW : m150_TriangleRates F := {
      k1_on := k1_on, k1_off := Kw, k2_fwd := k2_fwd,
      k2_rev := k2_rev, g_off := Gw, g_on := g_on, k_cat := 0
    }
    m150_cycleDissipationPower RR p0 =
      (sq (m150_cycleAffinityForce RR) * p0) / m150_triangleDenom RR ∧
    (0 : F) ≤ m150_cycleDissipationPower RR p0 ∧
    (m150_cycleDissipationPower RR p0 = 0 ↔ m150_cycleVortexCurrent RR p0 = 0) ∧
    (m150_steadyP2 RW p0 / m150_steadyP2 RR p0 < gamma →
      (0 : F) < m150_cycleDissipationPower RR p0 ∧
      (0 : F) < m150_cycleDissipationPower RW p0) := by
  intro RR RW
  have hKr : (0 : F) < gamma * Kw := OrderedField.mul_pos hGam0 hKw
  have hGr : (0 : F) < gamma * Gw := OrderedField.mul_pos hGam0 hGw
  have hDR := m150_denom_pos RR hKr hk2_fwd hGr hk2_rev (le_refl 0)
  have hDW := m150_denom_pos RW hKw hk2_fwd hGw hk2_rev (le_refl 0)
  have hPowerId : ∀ (R : m150_TriangleRates F), (0 : F) < m150_triangleDenom R →
      m150_cycleDissipationPower R p0 =
      (sq (m150_cycleAffinityForce R) * p0) / m150_triangleDenom R := by
    intro R hD
    dsimp only [m150_cycleDissipationPower, m150_cycleVortexCurrent, sq]
    apply (eq_div_iff_mul_eq (ne_of_gt hD)).mpr
    calc m150_triangleDenom R *
            (m150_cycleAffinityForce R * ((m150_cycleAffinityForce R * p0) / m150_triangleDenom R))
      _ = m150_cycleAffinityForce R *
            (m150_triangleDenom R * ((m150_cycleAffinityForce R * p0) / m150_triangleDenom R)) := by
          rw [← mul_assoc (m150_triangleDenom R) (m150_cycleAffinityForce R) _,
              mul_comm (m150_triangleDenom R) (m150_cycleAffinityForce R),
              mul_assoc (m150_cycleAffinityForce R) (m150_triangleDenom R) _]
      _ = (m150_cycleAffinityForce R * m150_cycleAffinityForce R) * p0 := by
          rw [mul_div_cancel_left _ (ne_of_gt hD), mul_assoc]
  have hIdR := hPowerId RR hDR
  have hIdW := hPowerId RW hDW
  have hNonnegR : (0 : F) ≤ m150_cycleDissipationPower RR p0 := by
    rw [hIdR, div_eq_mul_inv]
    exact mul_nonneg
      (mul_nonneg (sq_nonneg (m150_cycleAffinityForce RR)) (le_of_lt hp0))
      (le_of_lt (inv_pos hDR))
  have hZeroIffR : m150_cycleDissipationPower RR p0 = 0 ↔ m150_cycleVortexCurrent RR p0 = 0 := by
    constructor
    · intro hP0
      dsimp only [m150_cycleDissipationPower] at hP0
      cases OrderedField.lt_trichotomy (m150_cycleAffinityForce RR) 0 with
      | inl hNeg =>
        have hFne : m150_cycleAffinityForce RR ≠ 0 := by
          intro h0
          rw [h0] at hNeg
          exact OrderedField.lt_irrefl 0 hNeg
        have hm : inv (m150_cycleAffinityForce RR) *
            (m150_cycleAffinityForce RR * m150_cycleVortexCurrent RR p0) =
            inv (m150_cycleAffinityForce RR) * 0 := by rw [hP0]
        rw [← mul_assoc, inv_mul_cancel hFne, one_mul, mul_zero] at hm
        exact hm
      | inr hGe =>
        cases hGe with
        | inl hF0 =>
          dsimp only [m150_cycleVortexCurrent]
          rw [hF0, zero_mul, div_eq_mul_inv, zero_mul]
        | inr hPos =>
          have hm : inv (m150_cycleAffinityForce RR) *
              (m150_cycleAffinityForce RR * m150_cycleVortexCurrent RR p0) =
              inv (m150_cycleAffinityForce RR) * 0 := by rw [hP0]
          rw [← mul_assoc, inv_mul_cancel (ne_of_gt hPos), one_mul, mul_zero] at hm
          exact hm
    · intro hJ0
      dsimp only [m150_cycleDissipationPower]
      rw [hJ0, mul_zero]
  refine ⟨hIdR, hNonnegR, hZeroIffR, ?_⟩
  intro hSub
  have hJne := m150_sub_boltzmann_accuracy_implies_nonzero_vortex_circulation
    hGam0 hk1_on hp0 hKw hGw hk2_fwd hk2_rev hg_on hSub
  have hFRne : m150_cycleAffinityForce RR ≠ 0 := by
    intro h0
    apply hJne.1
    dsimp only [m150_cycleVortexCurrent]
    rw [h0, zero_mul, div_eq_mul_inv, zero_mul]
  have hFWne : m150_cycleAffinityForce RW ≠ 0 := by
    intro h0
    apply hJne.2
    dsimp only [m150_cycleVortexCurrent]
    rw [h0, zero_mul, div_eq_mul_inv, zero_mul]
  have hPRpos : (0 : F) < m150_cycleDissipationPower RR p0 := by
    rw [hIdR]
    exact div_pos (OrderedField.mul_pos (sq_pos_of_ne_zero hFRne) hp0) hDR
  have hPWpos : (0 : F) < m150_cycleDissipationPower RW p0 := by
    rw [hIdW]
    exact div_pos (OrderedField.mul_pos (sq_pos_of_ne_zero hFWne) hp0) hDW
  exact ⟨hPRpos, hPWpos⟩

-- ============================================================================
-- THEOREM 9: SPEED-ACCURACY PARETO MONOTONICITY (SINGLE & TWO-STAGE ACTIVE)
-- ============================================================================
theorem m150_speed_accuracy_pareto_monotonicity {F : Type u} [OrderedField F]
    {gamma k1_on Kw Gw c_slow c_fast kf_slow kf_fast kc_slow kc_fast p0 : F}
    (hGam0 : (0 : F) < gamma) (hGam1 : gamma < 1)
    (hk1_on : (0 : F) < k1_on) (hp0 : (0 : F) < p0)
    (hKw : (0 : F) < Kw) (hGw : (0 : F) < Gw)
    (hc_nn : (0 : F) ≤ c_slow) (hc_lt : c_slow < c_fast)
    (hkf_pos : (0 : F) < kf_slow) (hkf_lt : kf_slow < kf_fast)
    (hkc_pos : (0 : F) < kc_slow) (hkc_lt : kc_slow < kc_fast) :
    let RR_slow := m150_activeRates k1_on (gamma * Kw) kf_slow (gamma * Gw) kc_slow
    let RW_slow := m150_activeRates k1_on Kw kf_slow Gw kc_slow
    let RR_fast := m150_activeRates k1_on (gamma * Kw) kf_fast (gamma * Gw) kc_fast
    let RW_fast := m150_activeRates k1_on Kw kf_fast Gw kc_fast
    m150_singleStageError (gamma * Kw) Kw c_slow <
      m150_singleStageError (gamma * Kw) Kw c_fast ∧
    c_slow * m150_singleStageP1 k1_on (gamma * Kw) c_slow p0 <
      c_fast * m150_singleStageP1 k1_on (gamma * Kw) c_fast p0 ∧
    m150_steadyP2 RW_slow p0 / m150_steadyP2 RR_slow p0 <
      m150_steadyP2 RW_fast p0 / m150_steadyP2 RR_fast p0 ∧
    kc_slow * m150_steadyP2 RR_slow p0 <
      kc_fast * m150_steadyP2 RR_fast p0 := by
  intro RR_slow RW_slow RR_fast RW_fast
  have hKr : (0 : F) < gamma * Kw := OrderedField.mul_pos hGam0 hKw
  have hGr : (0 : F) < gamma * Gw := OrderedField.mul_pos hGam0 hGw
  have hKrLt : gamma * Kw < Kw := by
    have hm := mul_lt_mul_of_pos_right hGam1 hKw
    rw [one_mul] at hm
    exact hm
  have hGrLt : gamma * Gw < Gw := by
    have hm := mul_lt_mul_of_pos_right hGam1 hGw
    rw [one_mul] at hm
    exact hm
  have hErrMono : ∀ {K_R K_W s1 s2 : F},
      (0 : F) < K_R → K_R < K_W → (0 : F) ≤ s1 → s1 < s2 →
      m150_singleStageError K_R K_W s1 < m150_singleStageError K_R K_W s2 := by
    intro K_R K_W s1 s2 hKR hLT hs1nn hsLT
    have hKW : (0 : F) < K_W := OrderedField.lt_trans hKR hLT
    have hs2nn : (0 : F) ≤ s2 := by
      have hsum : s1 + (s2 - s1) = s2 := by rw [add_comm, sub_add_cancel]
      rw [← hsum]
      exact le_of_lt (add_pos_of_nonneg_of_pos hs1nn (sub_pos_of_lt hsLT))
    have hd1 : (0 : F) < K_W + s1 := add_pos_of_pos_of_nonneg hKW hs1nn
    have hd2 : (0 : F) < K_W + s2 := add_pos_of_pos_of_nonneg hKW hs2nn
    dsimp only [m150_singleStageError]
    apply (m150_div_lt_div_iff hd1 hd2).mpr
    have hDiff : ((K_R + s2) * (K_W + s1)) - ((K_R + s1) * (K_W + s2)) =
        (K_W - K_R) * (s2 - s1) := by
      have hA : (K_R + s2) * (K_W + s1) = (K_R * K_W + s2 * s1) + (s2 * K_W + K_R * s1) := by
        rw [add_mul K_R s2 (K_W + s1), mul_add K_R K_W s1, mul_add s2 K_W s1,
            add_comm (s2 * K_W) (s2 * s1),
            add_add_add_comm (K_R * K_W) (K_R * s1) (s2 * s1) (s2 * K_W),
            add_comm (K_R * s1) (s2 * K_W)]
      have hB : (K_R + s1) * (K_W + s2) = (K_R * K_W + s2 * s1) + (s1 * K_W + K_R * s2) := by
        rw [add_mul K_R s1 (K_W + s2), mul_add K_R K_W s2, mul_add s1 K_W s2,
            mul_comm s1 s2,
            add_comm (s1 * K_W) (s2 * s1),
            add_add_add_comm (K_R * K_W) (K_R * s2) (s2 * s1) (s1 * K_W),
            add_comm (K_R * s2) (s1 * K_W)]
      have hC : (K_W - K_R) * (s2 - s1) = (s2 * K_W + K_R * s1) - (s1 * K_W + K_R * s2) := by
        rw [sub_mul K_W K_R (s2 - s1), mul_sub K_W s2 s1, mul_sub K_R s2 s1,
            mul_comm K_W s2, mul_comm K_W s1,
            sub_eq_add_neg (s2 * K_W - s1 * K_W) (K_R * s2 - K_R * s1),
            sub_eq_add_neg (s2 * K_W) (s1 * K_W),
            sub_eq_add_neg (K_R * s2) (K_R * s1),
            neg_add, neg_neg,
            add_comm (-(K_R * s2)) (K_R * s1),
            add_add_add_comm (s2 * K_W) (-(s1 * K_W)) (K_R * s1) (-(K_R * s2)),
            ← neg_add (s1 * K_W) (K_R * s2),
            ← sub_eq_add_neg]
      rw [hA, hB, hC,
          sub_eq_add_neg ((K_R * K_W + s2 * s1) + _) _,
          neg_add,
          add_add_add_comm (K_R * K_W + s2 * s1) _ (-(K_R * K_W + s2 * s1)) _,
          add_neg_cancel (K_R * K_W + s2 * s1), zero_add, ← sub_eq_add_neg]
    apply lt_of_sub_pos
    rw [hDiff]
    exact OrderedField.mul_pos (sub_pos_of_lt hLT) (sub_pos_of_lt hsLT)
  have hFracMono : ∀ {K s1 s2 : F},
      (0 : F) < K → (0 : F) ≤ s1 → s1 < s2 →
      s1 / (K + s1) < s2 / (K + s2) := by
    intro K s1 s2 hK hs1nn hsLT
    have hs2pos : (0 : F) < s2 := by
      have hsum : s1 + (s2 - s1) = s2 := by rw [add_comm, sub_add_cancel]
      rw [← hsum]
      exact add_pos_of_nonneg_of_pos hs1nn (sub_pos_of_lt hsLT)
    have hd1 : (0 : F) < K + s1 := add_pos_of_pos_of_nonneg hK hs1nn
    have hd2 : (0 : F) < K + s2 := add_pos hK hs2pos
    apply (m150_div_lt_div_iff hd1 hd2).mpr
    rw [mul_add s1 K s2, mul_add s2 K s1, mul_comm s2 s1,
        add_comm (s1 * K) (s1 * s2), add_comm (s2 * K) (s1 * s2)]
    exact OrderedField.add_lt_add_left (mul_lt_mul_of_pos_right hsLT hK) (s1 * s2)
  have h1Err := hErrMono hKr hKrLt hc_nn hc_lt
  have hNum0 : (0 : F) < k1_on * p0 := OrderedField.mul_pos hk1_on hp0
  have h1Flux : c_slow * m150_singleStageP1 k1_on (gamma * Kw) c_slow p0 <
      c_fast * m150_singleStageP1 k1_on (gamma * Kw) c_fast p0 := by
    dsimp only [m150_singleStageP1]
    have hRw : ∀ (c : F),
        c * ((k1_on * p0) / ((gamma * Kw) + c)) =
        (k1_on * p0) * (c / ((gamma * Kw) + c)) := by
      intro c
      rw [div_eq_mul_inv, div_eq_mul_inv,
          ← mul_assoc c (k1_on * p0) _, mul_comm c (k1_on * p0), mul_assoc]
    rw [hRw c_slow, hRw c_fast]
    exact mul_lt_mul_of_pos_left (hFracMono hKr hc_nn hc_lt) hNum0
  have hkf_fast_pos : (0 : F) < kf_fast := OrderedField.lt_trans hkf_pos hkf_lt
  have hkc_fast_pos : (0 : F) < kc_fast := OrderedField.lt_trans hkc_pos hkc_lt
  have hFactSlow := (m150_active_reset_two_stage_error_factorization
    hk1_on hp0 hKr hKw hkf_pos hGr hGw (le_of_lt hkc_pos)).2.2
  have hFactFast := (m150_active_reset_two_stage_error_factorization
    hk1_on hp0 hKr hKw hkf_fast_pos hGr hGw (le_of_lt hkc_fast_pos)).2.2
  have h2Err : m150_steadyP2 RW_slow p0 / m150_steadyP2 RR_slow p0 <
      m150_steadyP2 RW_fast p0 / m150_steadyP2 RR_fast p0 := by
    rw [hFactSlow, hFactFast]
    have he1 := hErrMono hKr hKrLt (le_of_lt hkf_pos) hkf_lt
    have he2 := hErrMono hGr hGrLt (le_of_lt hkc_pos) hkc_lt
    have he1_fast_pos : (0 : F) < m150_singleStageError (gamma * Kw) Kw kf_fast :=
      div_pos (add_pos hKr hkf_fast_pos) (add_pos hKw hkf_fast_pos)
    have he2_slow_pos : (0 : F) < m150_singleStageError (gamma * Gw) Gw kc_slow :=
      div_pos (add_pos hGr hkc_pos) (add_pos hGw hkc_pos)
    exact OrderedField.lt_trans
      (mul_lt_mul_of_pos_right he1 he2_slow_pos)
      (mul_lt_mul_of_pos_left he2 he1_fast_pos)
  have h2Flux : kc_slow * m150_steadyP2 RR_slow p0 < kc_fast * m150_steadyP2 RR_fast p0 := by
    have hFluxId : ∀ (kf kc : F), (0 : F) < kf → (0 : F) < kc →
        kc * m150_steadyP2 (m150_activeRates k1_on (gamma * Kw) kf (gamma * Gw) kc) p0 =
        (k1_on * p0) * ((kf / ((gamma * Kw) + kf)) * (kc / ((gamma * Gw) + kc))) := by
      intro kf kc hkf hkc
      have hd1 : (0 : F) < (gamma * Kw) + kf := add_pos hKr hkf
      have hd2 : (0 : F) < (gamma * Gw) + kc := add_pos hGr hkc
      dsimp only [m150_steadyP2, m150_activeRates, m150_triangleDenom]
      rw [mul_zero, add_zero, zero_add, ← add_mul,
          m150_div_mul_div kf kc (ne_of_gt hd1) (ne_of_gt hd2)]
      rw [div_eq_mul_inv, div_eq_mul_inv,
          ← mul_assoc kc ((kf * k1_on) * p0) _,
          ← mul_assoc (k1_on * p0) (kf * kc) _]
      have hNumEq : kc * ((kf * k1_on) * p0) = (k1_on * p0) * (kf * kc) := by
        rw [mul_comm kf k1_on, mul_assoc k1_on kf p0, mul_comm kf p0,
            ← mul_assoc k1_on p0 kf,
            ← mul_assoc kc (k1_on * p0) kf, mul_comm kc (k1_on * p0),
            mul_assoc (k1_on * p0) kc kf, mul_comm kc kf]
      rw [hNumEq]
    rw [hFluxId kf_slow kc_slow hkf_pos hkc_pos,
        hFluxId kf_fast kc_fast hkf_fast_pos hkc_fast_pos]
    have hf1 := hFracMono hKr (le_of_lt hkf_pos) hkf_lt
    have hf2 := hFracMono hGr (le_of_lt hkc_pos) hkc_lt
    have hf1_fast_pos : (0 : F) < kf_fast / ((gamma * Kw) + kf_fast) :=
      div_pos hkf_fast_pos (add_pos hKr hkf_fast_pos)
    have hf2_slow_pos : (0 : F) < kc_slow / ((gamma * Gw) + kc_slow) :=
      div_pos hkc_pos (add_pos hGr hkc_pos)
    exact mul_lt_mul_of_pos_left
      (OrderedField.lt_trans
        (mul_lt_mul_of_pos_right hf1 hf2_slow_pos)
        (mul_lt_mul_of_pos_left hf2 hf1_fast_pos))
      hNum0
  exact ⟨h1Err, h1Flux, h2Err, h2Flux⟩

-- ============================================================================
-- THEOREM 10: N-STAGE CASCADE EXPONENTIAL ERROR COLLAPSE (`γⁿ` NAT INDUCTION)
-- ============================================================================
theorem m150_n_stage_cascade_gamma_power_n_induction {F : Type u} [OrderedField F]
    {gamma Kw k_step p0 : F} {p_R p_W : Nat → F}
    (hGam0 : (0 : F) < gamma) (hGam1 : gamma < 1)
    (hKw : (0 : F) < Kw) (hk_step : (0 : F) < k_step) (hp0 : (0 : F) < p0)
    (hBaseR : p_R 0 = p0) (hBaseW : p_W 0 = p0)
    (hStepR : ∀ m : Nat, k_step * p_R m - (gamma * Kw + k_step) * p_R (Nat.succ m) = 0)
    (hStepW : ∀ m : Nat, k_step * p_W m - (Kw + k_step) * p_W (Nat.succ m) = 0) :
    ∀ n : Nat,
      (0 : F) < p_R n ∧
      (0 : F) < p_W n ∧
      p_W n / p_R n = m150_powF (m150_singleStageError (gamma * Kw) Kw k_step) n ∧
      p_W (Nat.succ n) / p_R (Nat.succ n) < p_W n / p_R n ∧
      m150_powF gamma (Nat.succ n) < p_W (Nat.succ n) / p_R (Nat.succ n) ∧
      m150_powF (m150_singleStageError (gamma * Kw) Kw 0) n = m150_powF gamma n := by
  have hKr : (0 : F) < gamma * Kw := OrderedField.mul_pos hGam0 hKw
  have hKrLt : gamma * Kw < Kw := by
    have hm := mul_lt_mul_of_pos_right hGam1 hKw
    rw [one_mul] at hm
    exact hm
  have hdR : (0 : F) < gamma * Kw + k_step := add_pos hKr hk_step
  have hdW : (0 : F) < Kw + k_step := add_pos hKw hk_step
  let e1 := m150_singleStageError (gamma * Kw) Kw k_step
  have hGamKw : (gamma * Kw) / Kw = gamma := mul_div_cancel_right gamma (ne_of_gt hKw)
  have he1_gt_gam : gamma < e1 := by
    have hlt : (gamma * Kw) / Kw < e1 := by
      dsimp only [e1, m150_singleStageError]
      apply (m150_div_lt_div_iff hKw hdW).mpr
      rw [mul_add (gamma * Kw) Kw k_step, add_mul (gamma * Kw) k_step Kw,
          mul_comm k_step Kw]
      exact OrderedField.add_lt_add_left (mul_lt_mul_of_pos_right hKrLt hk_step)
        ((gamma * Kw) * Kw)
    rw [hGamKw] at hlt
    exact hlt
  have he1_lt_one : e1 < 1 := by
    dsimp only [e1, m150_singleStageError]
    have hLt : gamma * Kw + k_step < Kw + k_step := by
      rw [add_comm (gamma * Kw) k_step, add_comm Kw k_step]
      exact OrderedField.add_lt_add_left hKrLt k_step
    have hm := mul_lt_mul_of_pos_right hLt (inv_pos hdW)
    rw [← div_eq_mul_inv (gamma * Kw + k_step) _, mul_inv_cancel (ne_of_gt hdW)] at hm
    exact hm
  have he1_pos : (0 : F) < e1 := OrderedField.lt_trans hGam0 he1_gt_gam
  have hStepRec : ∀ (m : Nat),
      (0 : F) < p_R m → (0 : F) < p_W m →
      (0 : F) < p_R (Nat.succ m) ∧ (0 : F) < p_W (Nat.succ m) ∧
      p_W (Nat.succ m) / p_R (Nat.succ m) = e1 * (p_W m / p_R m) := by
    intro m hpRm hpWm
    have hEqR : p_R (Nat.succ m) = (k_step * p_R m) / (gamma * Kw + k_step) :=
      (eq_div_iff_mul_eq (ne_of_gt hdR)).mpr (sub_eq_zero_iff.mp (hStepR m)).symm
    have hEqW : p_W (Nat.succ m) = (k_step * p_W m) / (Kw + k_step) :=
      (eq_div_iff_mul_eq (ne_of_gt hdW)).mpr (sub_eq_zero_iff.mp (hStepW m)).symm
    have hpRn : (0 : F) < p_R (Nat.succ m) := by
      rw [hEqR]
      exact div_pos (OrderedField.mul_pos hk_step hpRm) hdR
    have hpWn : (0 : F) < p_W (Nat.succ m) := by
      rw [hEqW]
      exact div_pos (OrderedField.mul_pos hk_step hpWm) hdW
    have hRat : p_W (Nat.succ m) / p_R (Nat.succ m) = e1 * (p_W m / p_R m) := by
      apply Eq.symm
      apply (eq_div_iff_mul_eq (ne_of_gt hpRn)).mpr
      rw [hEqR, hEqW]
      dsimp only [e1, m150_singleStageError]
      calc ((k_step * p_R m) / (gamma * Kw + k_step)) *
              (((gamma * Kw + k_step) / (Kw + k_step)) * (p_W m / p_R m))
        _ = ((k_step * p_R m) / (gamma * Kw + k_step)) *
              (((gamma * Kw + k_step) * p_W m) / ((Kw + k_step) * p_R m)) := by
            rw [m150_div_mul_div _ _ (ne_of_gt hdW) (ne_of_gt hpRm)]
        _ = ((k_step * p_R m) * ((gamma * Kw + k_step) * p_W m)) /
              ((gamma * Kw + k_step) * ((Kw + k_step) * p_R m)) :=
            m150_div_mul_div _ _ (ne_of_gt hdR)
              (ne_of_gt (OrderedField.mul_pos hdW hpRm))
        _ = (k_step * p_W m) / (Kw + k_step) := by
            apply (m150_div_eq_div_iff
              (ne_of_gt (OrderedField.mul_pos hdR (OrderedField.mul_pos hdW hpRm)))
              (ne_of_gt hdW)).mpr
            calc ((k_step * p_R m) * ((gamma * Kw + k_step) * p_W m)) * (Kw + k_step)
              _ = ((k_step * p_W m) * (gamma * Kw + k_step)) * ((Kw + k_step) * p_R m) := by
                  rw [mul_mul_mul_comm k_step (p_R m) (gamma * Kw + k_step) (p_W m),
                      mul_comm (k_step * (gamma * Kw + k_step)) (p_R m * p_W m),
                      mul_assoc (p_R m) (p_W m) (k_step * (gamma * Kw + k_step)),
                      mul_comm (p_W m) (k_step * (gamma * Kw + k_step)),
                      mul_assoc k_step (gamma * Kw + k_step) (p_W m),
                      mul_comm (gamma * Kw + k_step) (p_W m),
                      ← mul_assoc k_step (p_W m) (gamma * Kw + k_step),
                      mul_comm (p_R m) ((k_step * p_W m) * (gamma * Kw + k_step)),
                      mul_assoc ((k_step * p_W m) * (gamma * Kw + k_step)) (p_R m) (Kw + k_step),
                      mul_comm (p_R m) (Kw + k_step)]
              _ = (k_step * p_W m) * ((gamma * Kw + k_step) * ((Kw + k_step) * p_R m)) :=
                  mul_assoc _ _ _
    exact ⟨hpRn, hpWn, hRat⟩
  have hCore : ∀ n : Nat,
      (0 : F) < p_R n ∧ (0 : F) < p_W n ∧ p_W n / p_R n = m150_powF e1 n := by
    intro n
    induction n with
    | zero =>
      have hpR0 : (0 : F) < p_R 0 := by rw [hBaseR]; exact hp0
      have hpW0 : (0 : F) < p_W 0 := by rw [hBaseW]; exact hp0
      have hRat0 : p_W 0 / p_R 0 = m150_powF e1 0 := by
        dsimp only [m150_powF]
        rw [hBaseW, hBaseR]
        exact m150_div_self_one (ne_of_gt hp0)
      exact ⟨hpR0, hpW0, hRat0⟩
    | succ m ih =>
      have hNext := hStepRec m ih.1 ih.2.1
      have hRatSucc : p_W (Nat.succ m) / p_R (Nat.succ m) = m150_powF e1 (Nat.succ m) := by
        dsimp only [m150_powF]
        rw [hNext.2.2, ih.2.2]
      exact ⟨hNext.1, hNext.2.1, hRatSucc⟩
  have hZeroLim : ∀ n : Nat,
      m150_powF (m150_singleStageError (gamma * Kw) Kw 0) n = m150_powF gamma n := by
    intro n
    have h0 : m150_singleStageError (gamma * Kw) Kw 0 = gamma := by
      dsimp only [m150_singleStageError]
      rw [add_zero, add_zero, hGamKw]
    rw [h0]
  intro n
  have hc_n := hCore n
  have hc_sn := hCore (Nat.succ n)
  have hDec : p_W (Nat.succ n) / p_R (Nat.succ n) < p_W n / p_R n := by
    rw [hc_sn.2.2, hc_n.2.2]
    dsimp only [m150_powF]
    have hm := mul_lt_mul_of_pos_right he1_lt_one (m150_powF_pos he1_pos n)
    rw [one_mul] at hm
    exact hm
  have hFloor : m150_powF gamma (Nat.succ n) < p_W (Nat.succ n) / p_R (Nat.succ n) := by
    rw [hc_sn.2.2]
    exact m150_powF_strict_mono_succ hGam0 he1_gt_gam n
  exact ⟨hc_n.1, hc_n.2.1, hc_n.2.2, hDec, hFloor, hZeroLim n⟩

-- ============================================================================
-- THEOREM 11: SYMMETRIC BARRIER (`γ = 1`) UNIT-SELECTIVITY BASELINE
-- ============================================================================
theorem m150_symmetric_barrier_unit_selectivity_baseline {F : Type u} [OrderedField F]
    (R : m150_TriangleRates F) {Kw k_step p0 : F}
    (hk1_on : (0 : F) < R.k1_on) (hk1_off : (0 : F) < R.k1_off)
    (hk2_fwd : (0 : F) < R.k2_fwd) (hg_off : (0 : F) < R.g_off)
    (hk2_rev : (0 : F) ≤ R.k2_rev) (hg_on : (0 : F) ≤ R.g_on)
    (hk_cat : (0 : F) ≤ R.k_cat) (hp0 : (0 : F) < p0)
    (hKw : (0 : F) < Kw) (hk_step : (0 : F) ≤ k_step) :
    (0 : F) < m150_steadyP2 R p0 ∧
    m150_steadyP2 R p0 / m150_steadyP2 R p0 = 1 ∧
    ∀ n : Nat, m150_powF (m150_singleStageError Kw Kw k_step) n = 1 := by
  have hDpos := m150_denom_pos R hk1_off hk2_fwd hg_off hk2_rev hk_cat
  have hLeadPos : (0 : F) < R.k2_fwd * R.k1_on := OrderedField.mul_pos hk2_fwd hk1_on
  have hTailNN : (0 : F) ≤ (R.k1_off + R.k2_fwd) * R.g_on :=
    mul_nonneg (le_of_lt (add_pos hk1_off hk2_fwd)) hg_on
  have hP2pos : (0 : F) < m150_steadyP2 R p0 := by
    dsimp only [m150_steadyP2]
    exact div_pos (OrderedField.mul_pos (add_pos_of_pos_of_nonneg hLeadPos hTailNN) hp0) hDpos
  have hUnit2 : m150_steadyP2 R p0 / m150_steadyP2 R p0 = 1 :=
    m150_div_self_one (ne_of_gt hP2pos)
  have hUnitN : ∀ n : Nat, m150_powF (m150_singleStageError Kw Kw k_step) n = 1 := by
    intro n
    have hd : (0 : F) < Kw + k_step := add_pos_of_pos_of_nonneg hKw hk_step
    have he1 : m150_singleStageError Kw Kw k_step = 1 := by
      dsimp only [m150_singleStageError]
      exact m150_div_self_one (ne_of_gt hd)
    rw [he1]
    exact m150_powF_one n
  exact ⟨hP2pos, hUnit2, hUnitN⟩

-- ============================================================================
-- THEOREM 12: CMOS / COTS PULSE-DISCRIMINATOR RATIONAL MASTER WITNESS (`γ = 1/5`)
-- ============================================================================
theorem m150_cmos_pulse_discriminator_rational_master_witness {F : Type u} [OrderedField F] :
    let gamma : F := (1 : F) / m150_natF 5
    let Kw : F := m150_natF 20
    let Kr : F := m150_natF 4
    let RR_eq : m150_TriangleRates F := {
      k1_on := Kr, k1_off := Kr, k2_fwd := 1, k2_rev := m150_natF 2,
      g_off := Kr, g_on := m150_natF 2, k_cat := 0
    }
    let RW_eq : m150_TriangleRates F := {
      k1_on := Kr, k1_off := Kw, k2_fwd := 1, k2_rev := m150_natF 2,
      g_off := Kw, g_on := m150_natF 2, k_cat := 0
    }
    let RR_act : m150_TriangleRates F := m150_activeRates Kr Kr 1 Kr 1
    let RW_act : m150_TriangleRates F := m150_activeRates Kr Kw 1 Kw 1
    let RR_act0 : m150_TriangleRates F := m150_activeRates Kr Kr 1 Kr 0
    m150_singleStageError Kr Kw 1 = m150_natF 5 / m150_natF 21 ∧
    gamma < m150_singleStageError Kr Kw 1 ∧
    m150_cycleVortexCurrent RR_eq 1 = 0 ∧
    m150_cycleVortexCurrent RW_eq 1 = 0 ∧
    m150_steadyP2 RW_eq 1 / m150_steadyP2 RR_eq 1 = gamma ∧
    m150_steadyP2 RW_act 1 / m150_steadyP2 RR_act 1 = m150_natF 25 / m150_natF 441 ∧
    sq gamma < m150_steadyP2 RW_act 1 / m150_steadyP2 RR_act 1 ∧
    m150_steadyP2 RW_act 1 / m150_steadyP2 RR_act 1 < gamma ∧
    m150_cycleVortexCurrent RR_act0 1 = m150_natF 4 / m150_natF 5 ∧
    (0 : F) < m150_cycleDissipationPower RR_act0 1 ∧
    m150_powF (m150_singleStageError Kr Kw 1) 3 = m150_natF 125 / m150_natF 9261 ∧
    m150_powF (m150_singleStageError Kr Kw 1) 3 < sq gamma := by
  intro gamma Kw Kr RR_eq RW_eq RR_act RW_act RR_act0
  have h1_nat : (m150_natF 1 : F) = 1 := by
    have h : (m150_natF 1 : F) = 0 + 1 := rfl
    rw [h, zero_add]
  have hPos : ∀ (k : Nat), (0 : F) < m150_natF (Nat.succ k) := m150_natF_succ_pos
  have h4pos : (0 : F) < m150_natF 4 := hPos 3
  have h5pos : (0 : F) < m150_natF 5 := hPos 4
  have h20pos : (0 : F) < m150_natF 20 := hPos 19
  have h21pos : (0 : F) < m150_natF 21 := hPos 20
  have h25pos : (0 : F) < m150_natF 25 := hPos 24
  have h441pos : (0 : F) < m150_natF 441 := hPos 440
  have h9261pos : (0 : F) < m150_natF 9261 := hPos 9260
  have h4p1 : (m150_natF 4 : F) + 1 = m150_natF 5 := by
    rw [← h1_nat, ← m150_natF_add 4 1]
  have h20p1 : (m150_natF 20 : F) + 1 = m150_natF 21 := by
    rw [← h1_nat, ← m150_natF_add 20 1]
  have h1Stage : m150_singleStageError Kr Kw 1 = m150_natF 5 / m150_natF 21 := by
    dsimp only [m150_singleStageError, Kr, Kw]
    rw [h4p1, h20p1]
  have h1GtGam : gamma < m150_singleStageError Kr Kw 1 := by
    rw [h1Stage]
    dsimp only [gamma]
    apply (m150_div_lt_div_iff h5pos h21pos).mpr
    rw [one_mul, ← m150_natF_mul 5 5]
    exact m150_natF_lt_of_add 21 3 25 rfl
  have h2pos : (0 : F) < m150_natF 2 := hPos 1
  have hWegR : RR_eq.k1_on * RR_eq.k2_fwd * RR_eq.g_off =
      RR_eq.k1_off * RR_eq.k2_rev * RR_eq.g_on := by
    dsimp only [RR_eq, Kr]
    rw [mul_one, ← m150_natF_mul 4 4,
        mul_assoc (m150_natF 4) (m150_natF 2) (m150_natF 2),
        ← m150_natF_mul 2 2, ← m150_natF_mul 4 4]
  have hWegW : RW_eq.k1_on * RW_eq.k2_fwd * RW_eq.g_off =
      RW_eq.k1_off * RW_eq.k2_rev * RW_eq.g_on := by
    dsimp only [RW_eq, Kr, Kw]
    rw [mul_one, ← m150_natF_mul 4 20,
        mul_assoc (m150_natF 20) (m150_natF 2) (m150_natF 2),
        ← m150_natF_mul 2 2, ← m150_natF_mul 20 4]
  have hEqNogo := m150_two_stage_detailed_balance_wegscheider_selectivity_nogo
    RR_eq RW_eq 1 m150_zero_lt_one h2pos h4pos h20pos
    m150_zero_lt_one m150_zero_lt_one h4pos h20pos
    (le_of_lt h2pos) (le_of_lt h2pos) rfl rfl rfl hWegR hWegW
  have h4div20 : (m150_natF 4 : F) / m150_natF 20 = gamma := by
    dsimp only [gamma]
    apply (m150_div_eq_div_iff (ne_of_gt h20pos) (ne_of_gt h5pos)).mpr
    rw [one_mul, ← m150_natF_mul 4 5]
  have hEqRat : m150_steadyP2 RW_eq 1 / m150_steadyP2 RR_eq 1 = gamma := by
    rw [hEqNogo.2.2.2.2]
    dsimp only [RR_eq, RW_eq, Kr, Kw]
    exact h4div20
  have hActFact := (m150_active_reset_two_stage_error_factorization
    h4pos m150_zero_lt_one h4pos h20pos m150_zero_lt_one
    h4pos h20pos (le_of_lt m150_zero_lt_one)).2.2
  have h5x5 : (m150_natF 5 : F) * m150_natF 5 = m150_natF 25 := by
    rw [← m150_natF_mul 5 5]
  have h21x21 : (m150_natF 21 : F) * m150_natF 21 = m150_natF 441 := by
    rw [← m150_natF_mul 21 21]
  have hAct2Val : m150_steadyP2 RW_act 1 / m150_steadyP2 RR_act 1 =
      m150_natF 25 / m150_natF 441 := by
    dsimp only [RR_act, RW_act, Kr, Kw]
    rw [hActFact]
    dsimp only [Kr, Kw] at h1Stage
    rw [h1Stage, m150_div_mul_div _ _ (ne_of_gt h21pos) (ne_of_gt h21pos),
        h5x5, h21x21]
  have hSqGamVal : sq gamma = (1 : F) / m150_natF 25 := by
    dsimp only [sq, gamma]
    rw [m150_div_mul_div 1 1 (ne_of_gt h5pos) (ne_of_gt h5pos), one_mul, h5x5]
  have hSqLtAct2 : sq gamma < m150_steadyP2 RW_act 1 / m150_steadyP2 RR_act 1 := by
    rw [hSqGamVal, hAct2Val]
    apply (m150_div_lt_div_iff h25pos h441pos).mpr
    rw [one_mul, ← m150_natF_mul 25 25]
    exact m150_natF_lt_of_add 441 183 625 rfl
  have hAct2LtGam : m150_steadyP2 RW_act 1 / m150_steadyP2 RR_act 1 < gamma := by
    rw [hAct2Val]
    dsimp only [gamma]
    apply (m150_div_lt_div_iff h441pos h5pos).mpr
    rw [one_mul, ← m150_natF_mul 25 5]
    exact m150_natF_lt_of_add 125 315 441 rfl
  have hVortexAct0 : m150_cycleVortexCurrent RR_act0 1 = m150_natF 4 / m150_natF 5 := by
    dsimp only [m150_cycleVortexCurrent, m150_cycleAffinityForce, m150_triangleDenom,
      RR_act0, m150_activeRates, Kr]
    rw [mul_zero, sub_zero, mul_one, mul_one, zero_add, add_zero, one_mul,
        ← m150_natF_mul 4 4, ← m150_natF_add 16 4]
    apply (m150_div_eq_div_iff (ne_of_gt h20pos) (ne_of_gt h5pos)).mpr
    rw [← m150_natF_mul 16 5, ← m150_natF_mul 4 20]
  have hAffAct0 : m150_cycleAffinityForce RR_act0 = m150_natF 16 := by
    dsimp only [m150_cycleAffinityForce, RR_act0, m150_activeRates, Kr]
    rw [mul_zero, sub_zero, mul_one, ← m150_natF_mul 4 4]
  have hDissAct0 : (0 : F) < m150_cycleDissipationPower RR_act0 1 := by
    dsimp only [m150_cycleDissipationPower]
    rw [hAffAct0, hVortexAct0]
    exact OrderedField.mul_pos (hPos 15) (div_pos h4pos h5pos)
  have hAct3Val : m150_powF (m150_singleStageError Kr Kw 1) 3 =
      m150_natF 125 / m150_natF 9261 := by
    rw [h1Stage, m150_powF_div (ne_of_gt h21pos) 3]
    have hp5 : m150_powF (m150_natF 5 : F) 3 = m150_natF 125 := by
      dsimp only [m150_powF]
      rw [mul_one, h5x5, ← m150_natF_mul 5 25]
    have hp21 : m150_powF (m150_natF 21 : F) 3 = m150_natF 9261 := by
      dsimp only [m150_powF]
      rw [mul_one, h21x21, ← m150_natF_mul 21 441]
    rw [hp5, hp21]
  have hAct3LtSq : m150_powF (m150_singleStageError Kr Kw 1) 3 < sq gamma := by
    rw [hAct3Val, hSqGamVal]
    apply (m150_div_lt_div_iff h9261pos h25pos).mpr
    rw [one_mul, ← m150_natF_mul 125 25]
    exact m150_natF_lt_of_add 3125 6135 9261 rfl
  exact ⟨h1Stage, h1GtGam, hEqNogo.2.2.1, hEqNogo.2.2.2.1, hEqRat,
    hAct2Val, hSqLtAct2, hAct2LtGam, hVortexAct0, hDissAct0, hAct3Val, hAct3LtSq⟩

end M150KineticProofreadingSelectivityCircuitModule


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

  exact ⟨hDet11, hDetPos, hLoop3, hL2LtM, hi1_val, hi2_val, hi1_neg, hi2_gt,
    hExcessPos, hTr0.2.2.1, hTr0.2.2.2.1, hTrAllW⟩

end M151ParallelBusbarCurrentReversalTranspositionModule


/-!
================================================================================
MODULE M152: WAVE 11 (M137–M152) SIXTEEN-REALM CROSS-DOMAIN DUALITY,
GL(2, F) MÖBIUS CASCADE CLOSURE & END-TO-END SENSOR-TO-POWER PIPELINE
MASTER SYNTHESIS
================================================================================
Zero-axiom synthesis module (`Init`-only, zero external imports, zero custom `axiom`,
zero `sorry`, zero `Classical.choice`, zero `propext`, zero `Quot.sound`,
zero `funext`, zero `instance : OfNat` declarations) over an arbitrary
`OrderedField F`, composing sibling theorems from `M136`, `M139`, and `M145`–`M151`.

Unifies Wave 11 (`M137–M152`) across five cross-domain structural pillars:
1. Universal Signed-Metric Orthogonal Projection (`M136`, `M137`, `M138`, `M145`):
   capacitive charge sharing, magnetic SMES flux sharing, polarity-inverting
   H-bridge signed anti-braids (`sgn = -1`), equal-weight 1-step total energy
   annihilation, and frustrated 3-cell signed anti-braid non-commutativity.
2. `GL(2, F)` Fractional-Linear Möbius Cascade Closure (`M139`):
   raw node-KCL/Ohm emergence of resistive T-stage `GL(2, F)` matrices
   (`det = sq Rp > 0`), `2×2` matrix composition & determinant multiplicativity,
   `Nat` induction across arbitrary `K`-stage non-degenerate cable/attenuator/ADC
   cascades, `4`-tap cross-ratio invariance, and singularity-free closed-form
   blind RTD `Rx` recovery.
3. Universal `4`-Node Ring `1`-Cycle Deadbeat vs Open-Chain Dipolar Bottleneck
   (`M145`, `M136`, `M137`): `1`-cycle exact collapse to `((x1+x2+x3+x4)/4)`
   with exact two-phase pairwise Joule/impulse loss accounting.
4. Cascaded Boucherot LCL Passive Immittance Gyrator & Constant-Resistance
   Absorptive Reflectionless Notch Fault Firewall (`M143` + `M141`):
   raw `2`-tuple real-phasor KCL/Ohm derivation of load-independent CC output,
   constant real input impedance `(sq X0 / R0, 0)`, silent harmonic absorption,
   and dead-short fault firewall (`I_src = (0, 0)` when `V_out = (0, 0)`).
5. End-to-End `4`-Realm Hardware Pipeline (`M139 → M148 → M151 → M141`):
   blind `GL(2, F)` RTD metrology → `N`-bit `R_sw/2`-compensated `R–2R` DAC
   Thévenin induction → proximity-coupled (`M > L2`) parallel busbar backward
   current reversal & midpoint trace transposition `50%/50%` cure →
   constant-resistance absorptive load global Joule power conservation, plus
   the Wave-11 sixteen-realm rational master witness.
================================================================================
-/

/-! Note (Wave-5 audit): Finite-field `GF5` synthesis checks use the 4-point
    Walsh–Hadamard / discrete number-theoretic transform (NTT) orthogonality on
    `𝔽₅` (`ω = 2`, `ω⁴ = 1`, `4⁻¹ = 4`) as an algebraic ring witness, not an
    analytic complex FFT or physical continuum proof. -/
section M152Wave11SixteenRealmMasterSynthesisModule

def m152_natF {F : Type u} [OrderedField F] : Nat → F
  | 0 => 0
  | Nat.succ k => m152_natF k + 1

def m152_powF {F : Type u} [OrderedField F] (x : F) : Nat → F
  | 0 => 1
  | Nat.succ k => x * m152_powF x k

-- ============================================================================
-- 1. UNIVERSAL SIGNED-METRIC PROJECTION PRIMITIVES (M136, M137, M138, M145)
-- ============================================================================

def m152_projMean {F : Type u} [OrderedField F] (wa wb sgn xa xb : F) : F :=
  (wa * xa + sgn * (wb * xb)) / (wa + wb)

def m152_projPair {F : Type u} [OrderedField F] (wa wb sgn xa xb : F) : F × F :=
  let m := m152_projMean wa wb sgn xa xb
  (m, sgn * m)

def m152_metricEnergy2 {F : Type u} [OrderedField F] (wa wb : F) (p : F × F) : F :=
  wa * sq p.1 + wb * sq p.2

def m152_signedInvariant {F : Type u} [OrderedField F] (wa wb sgn : F) (p : F × F) : F :=
  wa * p.1 + sgn * (wb * p.2)

def m152_projLoss2 {F : Type u} [OrderedField F] (wa wb sgn : F) (p : F × F) : F :=
  (wa * wb * sq (p.1 - sgn * p.2)) / (wa + wb)

structure m152_ThreeState (F : Type u) where
  x1 : F
  x2 : F
  x3 : F

def m152_antiShare12 {F : Type u} [OrderedField F] (w : F) (s : m152_ThreeState F) : m152_ThreeState F :=
  let p := m152_projPair w w (-1) s.x1 s.x2
  { x1 := p.1, x2 := p.2, x3 := s.x3 }

def m152_antiShare23 {F : Type u} [OrderedField F] (w : F) (s : m152_ThreeState F) : m152_ThreeState F :=
  let p := m152_projPair w w (-1) s.x2 s.x3
  { x1 := s.x1, x2 := p.1, x3 := p.2 }

-- ============================================================================
-- 2. GL(2, F) MÖBIUS CASCADE & 4-TAP CROSS-RATIO METROLOGY PRIMITIVES (M139)
-- ============================================================================

structure m152_GL2 (F : Type u) where
  a : F
  b : F
  c : F
  d : F

abbrev m152_det2 {F : Type u} [OrderedField F] (M : m152_GL2 F) : F :=
  m139_mobiusDet M.a M.b M.c M.d

def m152_id2 {F : Type u} [OrderedField F] : m152_GL2 F :=
  { a := 1, b := 0, c := 0, d := 1 }

def m152_mul2 {F : Type u} [OrderedField F] (M1 M2 : m152_GL2 F) : m152_GL2 F :=
  { a := M1.a * M2.a + M1.b * M2.c
    b := M1.a * M2.b + M1.b * M2.d
    c := M1.c * M2.a + M1.d * M2.c
    d := M1.c * M2.b + M1.d * M2.d }

abbrev m152_mobius {F : Type u} [OrderedField F] (M : m152_GL2 F) (x : F) : F :=
  m139_mobiusEval M.a M.b M.c M.d x

/-- Exact GL(2, F) input-resistance matrix of a resistive T-stage (series `Ra`, shunt `Rp`, series `Rb`). -/
def m152_tStageMatrix {F : Type u} [OrderedField F] (Ra Rp Rb : F) : m152_GL2 F :=
  { a := Ra + Rp
    b := (Ra * Rp + Ra * Rb) + Rp * Rb
    c := 1
    d := Rp + Rb }

def m152_cascadeGL2 {F : Type u} [OrderedField F] (stages : Nat → m152_GL2 F) : Nat → m152_GL2 F
  | 0 => m152_id2
  | Nat.succ k => m152_mul2 (stages k) (m152_cascadeGL2 stages k)

def m152_cascadeEval {F : Type u} [OrderedField F] (stages : Nat → m152_GL2 F) : Nat → F → F
  | 0, x => x
  | Nat.succ k, x => m152_mobius (stages k) (m152_cascadeEval stages k x)

def m152_AllStagesValid {F : Type u} [OrderedField F] (stages : Nat → m152_GL2 F) : Nat → F → Prop
  | 0, _ => True
  | Nat.succ k, x =>
      m152_AllStagesValid stages k x ∧
      ((stages k).c * m152_cascadeEval stages k x + (stages k).d ≠ 0)

def m152_crossRatio {F : Type u} [OrderedField F] (x1 x2 x3 x4 : F) : F :=
  ((x1 - x3) * (x2 - x4)) / ((x1 - x2) * (x3 - x4))

/-- Singularity-free homogeneous cross-ratio blind RTD estimator valid across all `Rx`
    (even when `Rx` coincides with any calibration reference `R1, R2, R3`). -/
def m152_blindRecoverRx {F : Type u} [OrderedField F]
    (R1 R2 R3 V1 V2 V3 Vx : F) : F :=
  let alpha := ((V1 - V3) * (V2 - Vx)) * (R1 - R2)
  let beta  := ((V1 - V2) * (V3 - Vx)) * (R1 - R3)
  (alpha * R3 - beta * R2) / (alpha - beta)

-- ============================================================================
-- 3. FOUR-NODE RING DEADBEAT, PHASOR GYRATOR/NOTCH & PIPELINE PRIMITIVES
-- ============================================================================

structure m152_FourBank (F : Type u) where
  x1 : F
  x2 : F
  x3 : F
  x4 : F

def m152_fourMean {F : Type u} [OrderedField F] (s : m152_FourBank F) : F :=
  ((s.x1 + s.x2) + (s.x3 + s.x4)) / 4

def m152_fourEnergy2 {F : Type u} [OrderedField F] (w : F) (s : m152_FourBank F) : F :=
  (w * sq s.x1 + w * sq s.x2) + (w * sq s.x3 + w * sq s.x4)

def m152_ringPhase1 {F : Type u} [OrderedField F] (w : F) (s : m152_FourBank F) : m152_FourBank F :=
  let p12 := m152_projPair w w 1 s.x1 s.x2
  let p34 := m152_projPair w w 1 s.x3 s.x4
  { x1 := p12.1, x2 := p12.2, x3 := p34.1, x4 := p34.2 }

def m152_openChainCycle {F : Type u} [OrderedField F] (w : F) (s : m152_FourBank F) : m152_FourBank F :=
  let u := m152_ringPhase1 w s
  let p23 := m152_projPair w w 1 u.x2 u.x3
  { x1 := u.x1, x2 := p23.1, x3 := p23.2, x4 := u.x4 }

def m152_wrapRingCycle {F : Type u} [OrderedField F] (w : F) (s : m152_FourBank F) : m152_FourBank F :=
  let u := m152_ringPhase1 w s
  let p23 := m152_projPair w w 1 u.x2 u.x3
  let p41 := m152_projPair w w 1 u.x4 u.x1
  { x1 := p41.2, x2 := p23.1, x3 := p23.2, x4 := p41.1 }

-- Self-contained 2-tuple real phasor operations for Boucherot gyrator + absorptive notch firewall
def m152_cAdd {F : Type u} [OrderedField F] (z1 z2 : F × F) : F × F :=
  (z1.1 + z2.1, z1.2 + z2.2)

def m152_cSub {F : Type u} [OrderedField F] (z1 z2 : F × F) : F × F :=
  (z1.1 - z2.1, z1.2 - z2.2)

def m152_cScale {F : Type u} [OrderedField F] (k : F) (z : F × F) : F × F :=
  (k * z.1, k * z.2)

def m152_cMul {F : Type u} [OrderedField F] (z1 z2 : F × F) : F × F :=
  (z1.1 * z2.1 - z1.2 * z2.2, z1.1 * z2.2 + z1.2 * z2.1)

def m152_normSq {F : Type u} [OrderedField F] (z : F × F) : F :=
  sq z.1 + sq z.2

def m152_cInv {F : Type u} [OrderedField F] (z : F × F) : F × F :=
  (z.1 / m152_normSq z, (-z.2) / m152_normSq z)

def m152_cDiv {F : Type u} [OrderedField F] (z1 z2 : F × F) : F × F :=
  m152_cMul z1 (m152_cInv z2)

def m152_diplexerYIn {F : Type u} [OrderedField F] (R0 u : F) : F × F :=
  m152_cAdd (m152_cInv (R0, R0 * u)) (m152_cInv (R0, -(R0 / u)))

-- Switch-compensated N-bit R-2R DAC inductive Thevenin model (M148)
-- LSB termination leg is `2*R + R_sw`; each shunt bit leg is `2*R + R_sw`;
-- each horizontal inter-stage resistor is `R_horiz = R + R_sw / 2`.
def m152_dacCodeFrac {F : Type u} [OrderedField F] (bits : Nat → F) : Nat → F
  | 0 => 0
  | Nat.succ k => (m152_dacCodeFrac bits k + bits k) / 2

def m152_r2rSectionR {F : Type u} [OrderedField F] (R R_sw : F) : Nat → F
  | 0 => 2 * R + R_sw
  | Nat.succ k =>
      let R_leg := 2 * R + R_sw
      let R_prev := m152_r2rSectionR R R_sw k
      (R_prev * R_leg) / (R_prev + R_leg) + (R + R_sw / 2)

def m152_r2rOutR {F : Type u} [OrderedField F] (R R_sw : F) (k : Nat) : F :=
  let R_leg := 2 * R + R_sw
  let R_prev := m152_r2rSectionR R R_sw k
  (R_prev * R_leg) / (R_prev + R_leg)

def m152_r2rTheveninV {F : Type u} [OrderedField F] (R R_sw Vref : F) (bits : Nat → F) : Nat → F
  | 0 => 0
  | Nat.succ k =>
      let R_leg := 2 * R + R_sw
      let R_prev := m152_r2rSectionR R R_sw k
      let V_prev := m152_r2rTheveninV R R_sw Vref bits k
      (R_leg * V_prev + R_prev * (Vref * bits k)) / (R_prev + R_leg)

-- ============================================================================
-- PRIVATE PURE-RW ALGEBRAIC HELPERS OVER `OrderedField F` (ZERO AXIOMS)
-- ============================================================================

private theorem m152_pair_ext {α β : Type u} {p q : α × β}
    (h1 : p.1 = q.1) (h2 : p.2 = q.2) : p = q := by
  cases p with
  | mk p1 p2 =>
    cases q with
    | mk q1 q2 =>
      dsimp only at h1 h2
      rw [h1, h2]

private theorem m152_fourbank_ext {F : Type u} {s t : m152_FourBank F}
    (h1 : s.x1 = t.x1) (h2 : s.x2 = t.x2) (h3 : s.x3 = t.x3) (h4 : s.x4 = t.x4) :
    s = t := by
  cases s with
  | mk a1 a2 a3 a4 =>
    cases t with
    | mk b1 b2 b3 b4 =>
      dsimp only at h1 h2 h3 h4
      rw [h1, h2, h3, h4]

private theorem m152_four_ne_zero {F : Type u} [OrderedField F] : (4 : F) ≠ 0 :=
  ne_of_gt four_pos

private theorem m152_zero_sub {F : Type u} [OrderedField F] (a : F) :
    (0 : F) - a = -a := by
  rw [sub_eq_add_neg, zero_add]

private theorem m152_neg_one_mul {F : Type u} [OrderedField F] (a : F) :
    (-(1 : F)) * a = -a := by
  rw [neg_mul, one_mul]

private theorem m152_two_mul {F : Type u} [OrderedField F] (a : F) :
    (2 : F) * a = a + a := by
  show (1 + 1) * a = a + a
  rw [add_mul, one_mul]

private theorem m152_mul_two {F : Type u} [OrderedField F] (a : F) :
    a * (2 : F) = a + a := by
  rw [mul_comm, m152_two_mul]

private theorem m152_sq_two {F : Type u} [OrderedField F] :
    sq (2 : F) = 4 := by
  dsimp only [sq]
  exact m152_two_mul 2

private theorem m152_two_mul_two {F : Type u} [OrderedField F] :
    (2 : F) * 2 = 4 :=
  m152_two_mul 2

private theorem m152_natF_succ_pos {F : Type u} [OrderedField F] :
    ∀ (k : Nat), (0 : F) < m152_natF (Nat.succ k)
  | 0 => by
      have h1 : (m152_natF 1 : F) = 0 + 1 := rfl
      rw [h1, zero_add]
      exact OrderedField.zero_lt_one
  | Nat.succ k =>
      add_pos (m152_natF_succ_pos k) OrderedField.zero_lt_one

private theorem m152_add_div_same {F : Type u} [OrderedField F] {d : F} (a b : F) :
    a / d + b / d = (a + b) / d := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ← add_mul, ← div_eq_mul_inv]

private theorem m152_sub_div_same {F : Type u} [OrderedField F] {d : F} (a b : F) :
    a / d - b / d = (a - b) / d := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ← sub_mul, ← div_eq_mul_inv]

private theorem m152_neg_div {F : Type u} [OrderedField F] (a b : F) :
    (-a) / b = -(a / b) := by
  rw [div_eq_mul_inv, neg_mul, ← div_eq_mul_inv]

private theorem m152_zero_div {F : Type u} [OrderedField F] (d : F) :
    (0 : F) / d = 0 := by
  rw [div_eq_mul_inv, zero_mul]

private theorem m152_div_self {F : Type u} [OrderedField F] {d : F} (hd : d ≠ 0) :
    d / d = 1 := by
  rw [div_eq_mul_inv, mul_inv_cancel hd]

private theorem m152_div_ne_zero {F : Type u} [OrderedField F] {a b : F}
    (ha : a ≠ 0) (hb : b ≠ 0) : a / b ≠ 0 := by
  intro h0
  apply ha
  calc
    a = (a / b) * b := (div_mul_cancel a hb).symm
    _ = 0 * b := by rw [h0]
    _ = 0 := zero_mul b

private theorem m152_sub_ne_zero_of_ne {F : Type u} [OrderedField F] {a b : F}
    (h : a ≠ b) : a - b ≠ 0 := by
  intro h0
  exact h (sub_eq_zero_iff.mp h0)

private theorem m152_mul_div_cancel_left_num {F : Type u} [OrderedField F]
    {a : F} (b : F) (ha : a ≠ 0) : (a * b) / a = b := by
  rw [mul_comm a b]
  exact mul_div_cancel_right b ha

private theorem m152_half_add_half {F : Type u} [OrderedField F] (a : F) :
    a / 2 + a / 2 = a := by
  rw [m152_add_div_same, ← m152_two_mul]
  exact m152_mul_div_cancel_left_num a two_ne_zero

private theorem m152_swap_inner_outer {F : Type u} [OrderedField F] (A B C D : F) :
    (A + B) + (C + D) = (A + D) + (B + C) := by
  calc
    (A + B) + (C + D) = (A + B) + (D + C) := by rw [add_comm C D]
    _ = (A + D) + (B + C) := add_add_add_comm A B D C

private theorem m152_det2_tStage {F : Type u} [OrderedField F] (Ra Rp Rb : F) :
    m152_det2 (m152_tStageMatrix Ra Rp Rb) = sq Rp := by
  dsimp only [m152_det2, m139_mobiusDet, m152_tStageMatrix, sq]
  rw [mul_one, add_mul Ra Rp (Rp + Rb), mul_add Ra Rp Rb, mul_add Rp Rp Rb]
  rw [add_comm (Rp * Rp) (Rp * Rb), ← add_assoc (Ra * Rp + Ra * Rb) (Rp * Rb) (Rp * Rp)]
  rw [add_comm ((Ra * Rp + Ra * Rb) + Rp * Rb) (Rp * Rp)]
  exact add_sub_cancel (Rp * Rp) ((Ra * Rp + Ra * Rb) + Rp * Rb)

private theorem m152_mul_div_assoc {F : Type u} [OrderedField F] (a b c : F) :
    a * (b / c) = (a * b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

private theorem m152_div_mul_assoc {F : Type u} [OrderedField F] (a b c : F) :
    (a / b) * c = (a * c) / b := by
  rw [mul_comm (a / b) c, m152_mul_div_assoc, mul_comm c a]

private theorem m152_div_mul_div {F : Type u} [OrderedField F]
    {b d : F} (a c : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  apply (eq_div_iff_mul_eq (mul_ne_zero hb hd)).mpr
  calc
    (b * d) * ((a / b) * (c / d))
      = (b * (a / b)) * (d * (c / d)) := by rw [mul_mul_mul_comm]
    _ = a * c := by rw [mul_div_cancel_left a hb, mul_div_cancel_left c hd]

private theorem m152_div_div_eq_div_mul {F : Type u} [OrderedField F]
    {b c : F} (a : F) (hb : b ≠ 0) (hc : c ≠ 0) :
    (a / b) / c = a / (b * c) := by
  apply (eq_div_iff_mul_eq (mul_ne_zero hb hc)).mpr
  calc
    (b * c) * ((a / b) / c)
      = b * (c * ((a / b) / c)) := by rw [mul_assoc]
    _ = b * (a / b) := by rw [mul_div_cancel_left (a / b) hc]
    _ = a := mul_div_cancel_left a hb

private theorem m152_mul_div_mul_left {F : Type u} [OrderedField F]
    {c b : F} (a : F) (hc : c ≠ 0) (hb : b ≠ 0) :
    (c * a) / (c * b) = a / b := by
  apply (eq_div_iff_mul_eq hb).mpr
  apply eq_of_mul_right_cancel hc
  calc
    (b * ((c * a) / (c * b))) * c
      = (c * b) * ((c * a) / (c * b)) := by
          rw [mul_comm _ c, ← mul_assoc c b _]
    _ = c * a := mul_div_cancel_left (c * a) (mul_ne_zero hc hb)
    _ = a * c := mul_comm c a

private theorem m152_quot_div_quot_same_denom {F : Type u} [OrderedField F]
    {d q : F} (p : F) (hd : d ≠ 0) (hq : q ≠ 0) :
    (p / d) / (q / d) = p / q := by
  have hqd : q / d ≠ 0 := m152_div_ne_zero hq hd
  apply Eq.symm
  apply (eq_div_iff_mul_eq hqd).mpr
  rw [m152_div_mul_div q p hd hq, mul_comm d q]
  exact m152_mul_div_mul_left p hq hd

private theorem m152_sq_mul {F : Type u} [OrderedField F] (a b : F) :
    sq (a * b) = sq a * sq b := by
  dsimp only [sq]
  exact mul_mul_mul_comm a b a b

private theorem m152_sq_div {F : Type u} [OrderedField F]
    {b : F} (a : F) (hb : b ≠ 0) :
    sq (a / b) = sq a / sq b := by
  dsimp only [sq]
  exact m152_div_mul_div a a hb hb

private theorem m152_sq_neg {F : Type u} [OrderedField F] (a : F) :
    sq (-a) = sq a := by
  dsimp only [sq]
  exact neg_mul_neg a a

private theorem m152_sq_neg_one {F : Type u} [OrderedField F] :
    sq (-(1 : F)) = 1 := by
  rw [m152_sq_neg]
  dsimp only [sq]
  exact mul_one 1

private theorem m152_sq_one {F : Type u} [OrderedField F] :
    sq (1 : F) = 1 :=
  mul_one 1

private theorem m152_sq_zero {F : Type u} [OrderedField F] :
    sq (0 : F) = 0 :=
  mul_zero 0

private theorem m152_add_sub_add_left {F : Type u} [OrderedField F] (A Q R : F) :
    (A + Q) - (A + R) = Q - R := by
  rw [sub_eq_add_neg (A + Q) (A + R), neg_add, add_add_add_comm A Q (-A) (-R)]
  rw [add_neg_cancel A, zero_add, ← sub_eq_add_neg]

private theorem m152_lagrange_two_squares {F : Type u} [OrderedField F]
    (A B x y : F) :
    (A + B) * (A * sq x + B * sq y) = sq (A * x + B * y) + A * B * sq (x - y) := by
  dsimp only [sq]
  have hL : (A + B) * (A * (x * x) + B * (y * y)) =
      (A * (A * (x * x)) + B * (B * (y * y))) + (A * (B * (y * y)) + B * (A * (x * x))) := by
    rw [add_mul, mul_add, mul_add]
    rw [add_comm (B * (A * (x * x))) (B * (B * (y * y)))]
    rw [add_add_add_comm]
  have h1 : (A * x + B * y) * (A * x + B * y) =
      (A * (A * (x * x)) + B * (B * (y * y))) + ((A * B) * (x * y) + (A * B) * (x * y)) := by
    rw [add_mul, mul_add, mul_add]
    have hAA : (A * x) * (A * x) = A * (A * (x * x)) := by rw [mul_mul_mul_comm, mul_assoc]
    have hBB : (B * y) * (B * y) = B * (B * (y * y)) := by rw [mul_mul_mul_comm, mul_assoc]
    have hAB : (A * x) * (B * y) = (A * B) * (x * y) := by rw [mul_mul_mul_comm]
    have hBA : (B * y) * (A * x) = (A * B) * (x * y) := by
      rw [mul_mul_mul_comm, mul_comm B A, mul_comm y x]
    rw [hAA, hBB, hAB, hBA]
    rw [add_comm ((A * B) * (x * y)) (B * (B * (y * y)))]
    rw [add_add_add_comm]
  have h2 : A * B * ((x - y) * (x - y)) =
      (A * (B * (y * y)) + B * (A * (x * x))) - ((A * B) * (x * y) + (A * B) * (x * y)) := by
    have hxy : (x - y) * (x - y) = (y * y + x * x) - (x * y + x * y) := by
      rw [sub_mul, mul_sub, mul_sub, mul_comm y x]
      rw [sub_eq_add_neg (x * x - x * y) _, sub_eq_add_neg (x * x) (x * y), sub_eq_add_neg (x * y) (y * y)]
      rw [neg_add, neg_neg]
      rw [add_assoc (x * x) (-(x * y)) (-(x * y) + y * y)]
      rw [← add_assoc (-(x * y)) (-(x * y)) (y * y)]
      rw [add_comm (-(x * y) + -(x * y)) (y * y)]
      rw [← add_assoc (x * x) (y * y) (-(x * y) + -(x * y))]
      rw [add_comm (x * x) (y * y), ← neg_add, ← sub_eq_add_neg]
    rw [hxy, mul_sub, mul_add, mul_add]
    have hByy : (A * B) * (y * y) = A * (B * (y * y)) := by rw [mul_assoc]
    have hBxx : (A * B) * (x * x) = B * (A * (x * x)) := by rw [mul_comm A B, mul_assoc]
    rw [hByy, hBxx]
  rw [hL, h1, h2]
  have hCancel : ∀ (P Q R : F), (P + R) + (Q - R) = P + Q := by
    intro P Q R
    calc
      (P + R) + (Q - R) = P + (R + (Q - R)) := by rw [add_assoc]
      _ = P + ((Q - R) + R) := by rw [add_comm R (Q - R)]
      _ = P + Q := by rw [sub_add_cancel]
  rw [hCancel]

-- ============================================================================
-- THEOREM 1: UNIVERSAL SIGNED-METRIC PROJECTION PYTHAGORAS & LAGRANGE LOSS
-- ============================================================================
theorem m152_universal_signed_metric_projection_pythagoras_and_loss
    {F : Type u} [OrderedField F]
    {wa wb sgn : F} (p : F × F)
    (hwa : (0 : F) < wa) (hwb : (0 : F) < wb) (hsgn : sq sgn = 1) :
    let q := m152_projPair wa wb sgn p.1 p.2
    m152_signedInvariant wa wb sgn q = m152_signedInvariant wa wb sgn p ∧
    m152_projPair wa wb sgn q.1 q.2 = q ∧
    m152_metricEnergy2 wa wb q = sq (m152_signedInvariant wa wb sgn p) / (wa + wb) ∧
    m152_metricEnergy2 wa wb p = m152_metricEnergy2 wa wb q + m152_projLoss2 wa wb sgn p ∧
    (0 : F) ≤ m152_projLoss2 wa wb sgn p ∧
    (∀ (xa' xb' dq G : F),
      wa * xa' = wa * p.1 - dq →
      wb * xb' = wb * p.2 + sgn * dq →
      G * (xa' - sgn * xb') = 0 →
      G ≠ 0 →
      (xa', xb') = q) := by
  have hwPos : (0 : F) < wa + wb := add_pos hwa hwb
  have hwNe : wa + wb ≠ 0 := ne_of_gt hwPos
  let m := m152_projMean wa wb sgn p.1 p.2
  have hss : sgn * sgn = 1 := hsgn
  have hSgnCancel : ∀ (z : F), sgn * (wb * (sgn * z)) = wb * z := by
    intro z
    calc
      sgn * (wb * (sgn * z))
        = (sgn * wb) * (sgn * z) := (mul_assoc sgn wb (sgn * z)).symm
      _ = (sgn * sgn) * (wb * z) := mul_mul_mul_comm sgn wb sgn z
      _ = 1 * (wb * z) := by rw [hss]
      _ = wb * z := one_mul (wb * z)
  have hInv : m152_signedInvariant wa wb sgn (m152_projPair wa wb sgn p.1 p.2) =
      m152_signedInvariant wa wb sgn p := by
    dsimp only [m152_signedInvariant, m152_projPair]
    rw [hSgnCancel (m152_projMean wa wb sgn p.1 p.2), ← add_mul]
    dsimp only [m152_projMean]
    exact mul_div_cancel_left _ hwNe
  have hIdem : m152_projPair wa wb sgn (m152_projPair wa wb sgn p.1 p.2).1
      (m152_projPair wa wb sgn p.1 p.2).2 = m152_projPair wa wb sgn p.1 p.2 := by
    have hMeanEq : m152_projMean wa wb sgn m (sgn * m) = m := by
      dsimp only [m152_projMean]
      rw [hSgnCancel m, ← add_mul]
      exact m152_mul_div_cancel_left_num m hwNe
    dsimp only [m152_projPair]
    exact m152_pair_ext hMeanEq (congrArg (fun t => sgn * t) hMeanEq)
  have hEProj : m152_metricEnergy2 wa wb (m152_projPair wa wb sgn p.1 p.2) =
      sq (m152_signedInvariant wa wb sgn p) / (wa + wb) := by
    dsimp only [m152_metricEnergy2, m152_projPair]
    rw [m152_sq_mul sgn (m152_projMean wa wb sgn p.1 p.2), hsgn, one_mul, ← add_mul]
    dsimp only [m152_projMean, m152_signedInvariant]
    rw [m152_sq_div _ hwNe]
    have hNumSplit : sq (wa + wb) = (wa + wb) * (wa + wb) := rfl
    rw [m152_mul_div_assoc (wa + wb) (sq (wa * p.1 + sgn * (wb * p.2))) (sq (wa + wb)), hNumSplit]
    exact m152_mul_div_mul_left _ hwNe hwNe
  have hPyth : m152_metricEnergy2 wa wb p =
      m152_metricEnergy2 wa wb (m152_projPair wa wb sgn p.1 p.2) + m152_projLoss2 wa wb sgn p := by
    rw [hEProj]
    dsimp only [m152_metricEnergy2, m152_signedInvariant, m152_projLoss2]
    rw [m152_add_div_same]
    apply (eq_div_iff_mul_eq hwNe).mpr
    have hSgnY : wb * sq p.2 = wb * sq (sgn * p.2) := by
      rw [m152_sq_mul, hsgn, one_mul]
    have hInvY : wa * p.1 + sgn * (wb * p.2) = wa * p.1 + wb * (sgn * p.2) := by
      rw [← mul_assoc sgn wb p.2, mul_comm sgn wb, mul_assoc]
    rw [hSgnY, hInvY]
    exact m152_lagrange_two_squares wa wb p.1 (sgn * p.2)
  have hLossNN : (0 : F) ≤ m152_projLoss2 wa wb sgn p := by
    dsimp only [m152_projLoss2]
    rw [div_eq_mul_inv]
    exact mul_nonneg
      (mul_nonneg (le_of_lt (OrderedField.mul_pos hwa hwb)) (sq_nonneg (p.1 - sgn * p.2)))
      (le_of_lt (inv_pos hwPos))
  have hEmergent : ∀ (xa' xb' dq G : F),
      wa * xa' = wa * p.1 - dq →
      wb * xb' = wb * p.2 + sgn * dq →
      G * (xa' - sgn * xb') = 0 →
      G ≠ 0 →
      (xa', xb') = m152_projPair wa wb sgn p.1 p.2 := by
    intro xa' xb' dq G hQa hQb hWire hG
    have hDiff0 : xa' - sgn * xb' = 0 := by
      apply eq_of_mul_right_cancel hG
      rw [mul_comm, hWire, zero_mul]
    have hxa_eq : xa' = sgn * xb' := sub_eq_zero_iff.mp hDiff0
    have hxb_eq : xb' = sgn * xa' := by
      rw [hxa_eq, ← mul_assoc, hss, one_mul]
    have hSumInv : wa * xa' + sgn * (wb * xb') = wa * p.1 + sgn * (wb * p.2) := by
      rw [hQa, hQb, mul_add sgn (wb * p.2) (sgn * dq)]
      rw [← mul_assoc sgn sgn dq, hss, one_mul]
      rw [sub_eq_add_neg (wa * p.1) dq, add_add_add_comm (wa * p.1) (-dq) (sgn * (wb * p.2)) dq]
      rw [neg_add_cancel, add_zero]
    have hLhs : wa * xa' + sgn * (wb * xb') = (wa + wb) * xa' := by
      rw [hxb_eq, hSgnCancel xa', ← add_mul]
    have hxa_val : xa' = m152_projMean wa wb sgn p.1 p.2 := by
      dsimp only [m152_projMean]
      apply (eq_div_iff_mul_eq hwNe).mpr
      rw [← hLhs, hSumInv]
    dsimp only [m152_projPair]
    rw [hxb_eq, hxa_val]
  exact ⟨hInv, hIdem, hEProj, hPyth, hLossNN, hEmergent⟩

-- ============================================================================
-- THEOREM 2: EQUAL-WEIGHT SIGNED ANTI-BRAID TOTAL ANNIHILATION & FRUSTRATION
-- ============================================================================
theorem m152_equal_weight_signed_antibraid_total_annihilation
    {F : Type u} [OrderedField F]
    {w : F} (x0 : F) (hw : (0 : F) < w) :
    m152_projPair w w (-1) x0 x0 = (0, 0) ∧
    m152_metricEnergy2 w w (m152_projPair w w (-1) x0 x0) = 0 ∧
    m152_projLoss2 w w (-1) (x0, x0) = m152_metricEnergy2 w w (x0, x0) ∧
    (let s0 : m152_ThreeState F := { x1 := 1, x2 := 0, x3 := 1 }
     let bA := m152_antiShare12 w (m152_antiShare23 w (m152_antiShare12 w s0))
     let bB := m152_antiShare23 w (m152_antiShare12 w (m152_antiShare23 w s0))
     bA.x1 - bB.x1 = -(1 / (2 * 4)) ∧
     bA.x2 = bB.x2 ∧
     bA.x3 - bB.x3 = 1 / (2 * 4) ∧
     bA.x1 ≠ bB.x1) := by
  have hwNe : w ≠ 0 := ne_of_gt hw
  have h8Pos : (0 : F) < 2 * 4 := OrderedField.mul_pos two_pos four_pos
  have h8Ne : (2 : F) * 4 ≠ 0 := ne_of_gt h8Pos
  have hMean0 : m152_projMean w w (-1) x0 x0 = 0 := by
    dsimp only [m152_projMean]
    rw [neg_mul, one_mul, add_neg_cancel, m152_zero_div]
  have hPair0 : m152_projPair w w (-1) x0 x0 = (0, 0) := by
    dsimp only [m152_projPair]
    rw [hMean0, mul_zero]
  have hE0 : m152_metricEnergy2 w w (m152_projPair w w (-1) x0 x0) = 0 := by
    rw [hPair0]
    dsimp only [m152_metricEnergy2]
    rw [m152_sq_zero, mul_zero, add_zero]
  have hLossAll : m152_projLoss2 w w (-1) (x0, x0) = m152_metricEnergy2 w w (x0, x0) := by
    have hPyth := (m152_universal_signed_metric_projection_pythagoras_and_loss
      (x0, x0) hw hw m152_sq_neg_one).2.2.2.1
    rw [hE0, zero_add] at hPyth
    exact hPyth.symm
  have hHalfMean : ∀ (a b : F), m152_projMean w w (-1) a b = (a - b) / 2 := by
    intro a b
    dsimp only [m152_projMean]
    rw [neg_mul, one_mul, ← sub_eq_add_neg, ← mul_sub w a b, ← m152_mul_two w]
    exact m152_mul_div_mul_left (a - b) hwNe two_ne_zero
  let s0 : m152_ThreeState F := { x1 := 1, x2 := 0, x3 := 1 }
  let bA := m152_antiShare12 w (m152_antiShare23 w (m152_antiShare12 w s0))
  let bB := m152_antiShare23 w (m152_antiShare12 w (m152_antiShare23 w s0))
  have hStep2A : (-(1 / (2 : F)) - 1) / 2 = -((1 + 2) / 4) := by
    apply eq_of_mul_right_cancel m152_four_ne_zero
    rw [← m152_two_mul_two, ← mul_assoc _ 2 2, div_mul_cancel _ two_ne_zero]
    rw [m152_two_mul_two, neg_mul, div_mul_cancel (1 + 2) m152_four_ne_zero]
    rw [sub_mul, neg_mul, div_mul_cancel 1 two_ne_zero, one_mul, sub_eq_add_neg, ← neg_add]
  have hStep2B : ((1 : F) - (-(1 / 2))) / 2 = (1 + 2) / 4 := by
    apply eq_of_mul_right_cancel m152_four_ne_zero
    rw [div_mul_cancel (1 + 2) m152_four_ne_zero]
    rw [← m152_two_mul_two, ← mul_assoc _ 2 2, div_mul_cancel _ two_ne_zero]
    rw [sub_eq_add_neg 1 (-(1 / 2)), neg_neg, add_mul, one_mul, div_mul_cancel 1 two_ne_zero]
    exact add_comm 2 1
  have hThreeFour : ((1 : F) + 2) / 4 = (4 + 2) / (2 * 4) := by
    calc
      ((1 : F) + 2) / 4 = (2 * (1 + 2)) / (2 * 4) :=
        (m152_mul_div_mul_left (1 + 2) two_ne_zero m152_four_ne_zero).symm
      _ = (4 + 2) / (2 * 4) := by
        rw [mul_add 2 1 2, mul_one, m152_two_mul_two, add_comm 2 4]
  have hStep3A : ((1 / (2 : F)) - (-((1 + 2) / 4))) / 2 = (4 + 1) / (2 * 4) := by
    apply eq_of_mul_right_cancel h8Ne
    rw [div_mul_cancel (4 + 1) h8Ne]
    rw [← mul_assoc _ 2 4, div_mul_cancel _ two_ne_zero]
    rw [sub_eq_add_neg (1 / 2) (-((1 + 2) / 4)), neg_neg, add_mul]
    rw [← m152_two_mul_two, ← mul_assoc (1 / 2) 2 2, div_mul_cancel 1 two_ne_zero, one_mul]
    rw [m152_two_mul_two, div_mul_cancel (1 + 2) m152_four_ne_zero]
    rw [add_comm (1 : F) 2, ← add_assoc 2 2 1]
    rfl
  have hStep3B : (-(((1 : F) + 2) / 4) - (1 / 2)) / 2 = -((4 + 1) / (2 * 4)) := by
    apply eq_of_mul_right_cancel h8Ne
    rw [neg_mul, div_mul_cancel (4 + 1) h8Ne]
    rw [← mul_assoc _ 2 4, div_mul_cancel _ two_ne_zero]
    rw [sub_mul, neg_mul, div_mul_cancel (1 + 2) m152_four_ne_zero]
    rw [← m152_two_mul_two, ← mul_assoc (1 / 2) 2 2, div_mul_cancel 1 two_ne_zero, one_mul]
    rw [m152_two_mul_two]
    rw [sub_eq_add_neg, ← neg_add, add_comm (1 : F) 2, add_assoc 2 1 2, add_comm (1 : F) 2, ← add_assoc 2 2 1]
    rfl
  have hbA1 : bA.x1 = (4 + 1) / (2 * 4) := by
    dsimp only [bA, s0, m152_antiShare12, m152_antiShare23, m152_projPair]
    rw [hHalfMean 1 0, sub_zero, m152_neg_one_mul (1 / 2)]
    rw [hHalfMean (-(1 / 2)) 1, hStep2A]
    rw [hHalfMean (1 / 2) (-((1 + 2) / 4)), hStep3A]
  have hbA2 : bA.x2 = -((4 + 1) / (2 * 4)) := by
    dsimp only [bA, s0, m152_antiShare12, m152_antiShare23, m152_projPair]
    rw [hHalfMean 1 0, sub_zero, m152_neg_one_mul (1 / 2)]
    rw [hHalfMean (-(1 / 2)) 1, hStep2A]
    rw [hHalfMean (1 / 2) (-((1 + 2) / 4)), hStep3A, m152_neg_one_mul]
  have hbA3 : bA.x3 = (4 + 2) / (2 * 4) := by
    dsimp only [bA, s0, m152_antiShare12, m152_antiShare23, m152_projPair]
    rw [hHalfMean 1 0, sub_zero, m152_neg_one_mul (1 / 2)]
    rw [hHalfMean (-(1 / 2)) 1, hStep2A, m152_neg_one_mul (-((1 + 2) / 4)), neg_neg]
    exact hThreeFour
  have hbB1 : bB.x1 = (4 + 2) / (2 * 4) := by
    dsimp only [bB, s0, m152_antiShare12, m152_antiShare23, m152_projPair]
    rw [hHalfMean 0 1, m152_zero_sub, m152_neg_div]
    rw [hHalfMean 1 (-(1 / 2)), hStep2B]
    exact hThreeFour
  have hbB2 : bB.x2 = -((4 + 1) / (2 * 4)) := by
    dsimp only [bB, s0, m152_antiShare12, m152_antiShare23, m152_projPair]
    rw [hHalfMean 0 1, m152_zero_sub, m152_neg_div, m152_neg_one_mul (-(1 / 2)), neg_neg]
    rw [hHalfMean 1 (-(1 / 2)), hStep2B, m152_neg_one_mul ((1 + 2) / 4)]
    rw [hHalfMean (-((1 + 2) / 4)) (1 / 2), hStep3B]
  have hbB3 : bB.x3 = (4 + 1) / (2 * 4) := by
    dsimp only [bB, s0, m152_antiShare12, m152_antiShare23, m152_projPair]
    rw [hHalfMean 0 1, m152_zero_sub, m152_neg_div, m152_neg_one_mul (-(1 / 2)), neg_neg]
    rw [hHalfMean 1 (-(1 / 2)), hStep2B, m152_neg_one_mul ((1 + 2) / 4)]
    rw [hHalfMean (-((1 + 2) / 4)) (1 / 2), hStep3B, m152_neg_one_mul (-((4 + 1) / (2 * 4))), neg_neg]
  have hDiff56 : ((4 : F) + 1) - (4 + 2) = -1 := by
    have h2 : (4 : F) + 2 = (4 + 1) + 1 := (add_assoc (4 : F) 1 1).symm
    rw [h2, sub_eq_add_neg (4 + 1) ((4 + 1) + 1), neg_add, ← add_assoc (4 + 1) (-(4 + 1)) (-1)]
    rw [add_neg_cancel (4 + 1), zero_add]
  have hDiff65 : ((4 : F) + 2) - (4 + 1) = 1 := by
    rw [← neg_sub (4 + 1) (4 + 2), hDiff56, neg_neg]
  have hBraid1 : bA.x1 - bB.x1 = -(1 / (2 * 4)) := by
    rw [hbA1, hbB1, m152_sub_div_same, hDiff56, m152_neg_div]
  have hBraid2 : bA.x2 = bB.x2 := by
    rw [hbA2, hbB2]
  have hBraid3 : bA.x3 - bB.x3 = 1 / (2 * 4) := by
    rw [hbA3, hbB3, m152_sub_div_same, hDiff65]
  have hNeBraid : bA.x1 ≠ bB.x1 := by
    intro hEq
    have h0 : bB.x1 - bA.x1 = 0 := by rw [hEq, sub_self]
    have hPos : (0 : F) < 1 / (2 * 4) := div_pos OrderedField.zero_lt_one h8Pos
    have hSub : bB.x1 - bA.x1 = 1 / (2 * 4) := by
      rw [← neg_sub bA.x1 bB.x1, hBraid1, neg_neg]
    rw [hSub] at h0
    exact (ne_of_gt hPos) h0
  exact ⟨hPair0, hE0, hLossAll, hBraid1, hBraid2, hBraid3, hNeBraid⟩

-- ============================================================================
-- THEOREM 3: GL(2, F) MÖBIUS COMPOSITION, DETERMINANT MULTIPLICATIVITY &
--            RAW NODE-KCL/OHM RESISTIVE T-STAGE EMERGENCE
-- ============================================================================
theorem m152_gl2_mobius_composition_and_determinant_multiplicativity
    {F : Type u} [OrderedField F]
    (M1 M2 : m152_GL2 F) :
    m152_det2 (m152_mul2 M1 M2) = m152_det2 M1 * m152_det2 M2 ∧
    (∀ (x : F),
      M2.c * x + M2.d ≠ 0 →
      M1.c * m152_mobius M2 x + M1.d ≠ 0 →
      ((m152_mul2 M1 M2).c * x + (m152_mul2 M1 M2).d =
        (M1.c * m152_mobius M2 x + M1.d) * (M2.c * x + M2.d) ∧
       m152_mobius M1 (m152_mobius M2 x) = m152_mobius (m152_mul2 M1 M2) x)) ∧
    (∀ (Ra Rp Rb RL V_in I_in V_p I_p I_L : F),
      I_in = I_p + I_L →
      V_p = Rp * I_p →
      V_p = (Rb + RL) * I_L →
      V_in = Ra * I_in + V_p →
      I_in ≠ 0 →
      1 * RL + (Rp + Rb) ≠ 0 →
      (V_in / I_in = m152_mobius (m152_tStageMatrix Ra Rp Rb) RL ∧
       m152_det2 (m152_tStageMatrix Ra Rp Rb) = sq Rp)) := by
  have hDetMul : m152_det2 (m152_mul2 M1 M2) = m152_det2 M1 * m152_det2 M2 := by
    dsimp only [m152_det2, m139_mobiusDet, m152_mul2]
    have hP1 : (M1.a * M2.a + M1.b * M2.c) * (M1.c * M2.b + M1.d * M2.d) =
        ((M1.a * M2.a) * (M1.c * M2.b) + (M1.b * M2.c) * (M1.d * M2.d)) +
        ((M1.a * M2.a) * (M1.d * M2.d) + (M1.b * M2.c) * (M1.c * M2.b)) := by
      rw [add_mul, mul_add, mul_add]
      exact m152_swap_inner_outer _ _ _ _
    have hP2 : (M1.a * M2.b + M1.b * M2.d) * (M1.c * M2.a + M1.d * M2.c) =
        ((M1.a * M2.a) * (M1.c * M2.b) + (M1.b * M2.c) * (M1.d * M2.d)) +
        ((M1.a * M2.b) * (M1.d * M2.c) + (M1.b * M2.d) * (M1.c * M2.a)) := by
      rw [add_mul, mul_add, mul_add]
      have hC1 : (M1.a * M2.b) * (M1.c * M2.a) = (M1.a * M2.a) * (M1.c * M2.b) := by
        rw [mul_mul_mul_comm (M1.a) (M2.b) (M1.c) (M2.a), mul_comm M2.b M2.a, ← mul_mul_mul_comm]
      have hC2 : (M1.b * M2.d) * (M1.d * M2.c) = (M1.b * M2.c) * (M1.d * M2.d) := by
        rw [mul_mul_mul_comm (M1.b) (M2.d) (M1.d) (M2.c), mul_comm M2.d M2.c, ← mul_mul_mul_comm]
      rw [hC1, hC2]
      exact m152_swap_inner_outer _ _ _ _
    rw [hP1, hP2, m152_add_sub_add_left]
    have hR : (M1.a * M1.d - M1.b * M1.c) * (M2.a * M2.d - M2.b * M2.c) =
        ((M1.a * M2.a) * (M1.d * M2.d) + (M1.b * M2.c) * (M1.c * M2.b)) -
        ((M1.a * M2.b) * (M1.d * M2.c) + (M1.b * M2.d) * (M1.c * M2.a)) := by
      rw [sub_mul, mul_sub, mul_sub]
      have hT1 : (M1.a * M1.d) * (M2.a * M2.d) = (M1.a * M2.a) * (M1.d * M2.d) :=
        mul_mul_mul_comm M1.a M1.d M2.a M2.d
      have hT2 : (M1.a * M1.d) * (M2.b * M2.c) = (M1.a * M2.b) * (M1.d * M2.c) :=
        mul_mul_mul_comm M1.a M1.d M2.b M2.c
      have hT3 : (M1.b * M1.c) * (M2.a * M2.d) = (M1.b * M2.d) * (M1.c * M2.a) := by
        rw [mul_comm M2.a M2.d]
        exact mul_mul_mul_comm M1.b M1.c M2.d M2.a
      have hT4 : (M1.b * M1.c) * (M2.b * M2.c) = (M1.b * M2.c) * (M1.c * M2.b) := by
        rw [mul_comm M2.b M2.c]
        exact mul_mul_mul_comm M1.b M1.c M2.c M2.b
      rw [hT1, hT2, hT3, hT4]
      rw [sub_eq_add_neg (_ - _) (_ - _), neg_sub]
      exact sub_add_sub_comm _ _ _ _
    exact hR.symm
  have hComp : ∀ (x : F),
      M2.c * x + M2.d ≠ 0 →
      M1.c * m152_mobius M2 x + M1.d ≠ 0 →
      ((m152_mul2 M1 M2).c * x + (m152_mul2 M1 M2).d =
        (M1.c * m152_mobius M2 x + M1.d) * (M2.c * x + M2.d) ∧
       m152_mobius M1 (m152_mobius M2 x) = m152_mobius (m152_mul2 M1 M2) x) := by
    intro x hD2 hD1
    have hLin : ∀ (p q : F),
        (p * m152_mobius M2 x + q) * (M2.c * x + M2.d) =
        (p * M2.a + q * M2.c) * x + (p * M2.b + q * M2.d) := by
      intro p q
      dsimp only [m152_mobius, m139_mobiusEval]
      rw [add_mul, mul_assoc p _ (M2.c * x + M2.d), div_mul_cancel _ hD2]
      rw [mul_add p (M2.a * x) M2.b, mul_add q (M2.c * x) M2.d]
      rw [← mul_assoc p M2.a x, ← mul_assoc q M2.c x]
      rw [add_add_add_comm (p * M2.a * x) (p * M2.b) (q * M2.c * x) (q * M2.d)]
      rw [← add_mul (p * M2.a) (q * M2.c) x]
    have hDenEq : (m152_mul2 M1 M2).c * x + (m152_mul2 M1 M2).d =
        (M1.c * m152_mobius M2 x + M1.d) * (M2.c * x + M2.d) := by
      dsimp only [m152_mul2]
      exact (hLin M1.c M1.d).symm
    have hNumEq : (m152_mul2 M1 M2).a * x + (m152_mul2 M1 M2).b =
        (M1.a * m152_mobius M2 x + M1.b) * (M2.c * x + M2.d) := by
      dsimp only [m152_mul2]
      exact (hLin M1.a M1.b).symm
    have hMobEq : m152_mobius M1 (m152_mobius M2 x) = m152_mobius (m152_mul2 M1 M2) x := by
      dsimp only [m152_mobius, m139_mobiusEval]
      change (M1.a * m152_mobius M2 x + M1.b) / (M1.c * m152_mobius M2 x + M1.d) =
        ((m152_mul2 M1 M2).a * x + (m152_mul2 M1 M2).b) /
        ((m152_mul2 M1 M2).c * x + (m152_mul2 M1 M2).d)
      rw [hNumEq, hDenEq, mul_comm (M1.a * m152_mobius M2 x + M1.b) (M2.c * x + M2.d)]
      rw [mul_comm (M1.c * m152_mobius M2 x + M1.d) (M2.c * x + M2.d)]
      exact (m152_mul_div_mul_left _ hD2 hD1).symm
    exact ⟨hDenEq, hMobEq⟩
  have hTStage : ∀ (Ra Rp Rb RL V_in I_in V_p I_p I_L : F),
      I_in = I_p + I_L →
      V_p = Rp * I_p →
      V_p = (Rb + RL) * I_L →
      V_in = Ra * I_in + V_p →
      I_in ≠ 0 →
      1 * RL + (Rp + Rb) ≠ 0 →
      (V_in / I_in = m152_mobius (m152_tStageMatrix Ra Rp Rb) RL ∧
       m152_det2 (m152_tStageMatrix Ra Rp Rb) = sq Rp) := by
    intro Ra Rp Rb RL V_in I_in V_p I_p I_L hKCL hVp hVL hVin hIin hDen
    have hDenSimp : (1 : F) * RL + (Rp + Rb) = Rp + (Rb + RL) := by
      rw [one_mul, add_comm RL (Rp + Rb), add_assoc Rp Rb RL]
    have hIL_rel : (1 * RL + (Rp + Rb)) * I_L = Rp * I_in := by
      rw [hDenSimp, add_mul, ← hVL, hVp, ← mul_add Rp I_L I_p, add_comm I_L I_p, ← hKCL]
    have hVp_rel : (1 * RL + (Rp + Rb)) * V_p = (Rp * RL + Rp * Rb) * I_in := by
      calc
        (1 * RL + (Rp + Rb)) * V_p
          = (Rb + RL) * ((1 * RL + (Rp + Rb)) * I_L) := by
              rw [hVL, ← mul_assoc, mul_comm (1 * RL + (Rp + Rb)) (Rb + RL), mul_assoc]
        _ = (Rb + RL) * (Rp * I_in) := by rw [hIL_rel]
        _ = ((Rb + RL) * Rp) * I_in := (mul_assoc (Rb + RL) Rp I_in).symm
        _ = (Rp * RL + Rp * Rb) * I_in := by
              rw [mul_comm (Rb + RL) Rp, mul_add Rp Rb RL, add_comm (Rp * Rb) (Rp * RL)]
    have hVin_rel : (1 * RL + (Rp + Rb)) * V_in =
        ((Ra + Rp) * RL + ((Ra * Rp + Ra * Rb) + Rp * Rb)) * I_in := by
      rw [hVin, mul_add (1 * RL + (Rp + Rb)) (Ra * I_in) V_p, hVp_rel]
      have hRaTerm : (1 * RL + (Rp + Rb)) * (Ra * I_in) =
          (Ra * RL + (Ra * Rp + Ra * Rb)) * I_in := by
        rw [one_mul, ← mul_assoc (RL + (Rp + Rb)) Ra I_in, mul_comm (RL + (Rp + Rb)) Ra]
        rw [mul_add Ra RL (Rp + Rb), mul_add Ra Rp Rb]
      rw [hRaTerm, ← add_mul]
      have hCoeff : (Ra * RL + (Ra * Rp + Ra * Rb)) + (Rp * RL + Rp * Rb) =
          (Ra + Rp) * RL + ((Ra * Rp + Ra * Rb) + Rp * Rb) := by
        rw [add_add_add_comm (Ra * RL) (Ra * Rp + Ra * Rb) (Rp * RL) (Rp * Rb), ← add_mul Ra Rp RL]
      rw [hCoeff]
    have hZin : V_in / I_in = m152_mobius (m152_tStageMatrix Ra Rp Rb) RL := by
      dsimp only [m152_mobius, m139_mobiusEval, m152_tStageMatrix]
      apply (eq_div_iff_mul_eq hDen).mpr
      apply eq_of_mul_right_cancel hIin
      rw [mul_assoc (1 * RL + (Rp + Rb)) (V_in / I_in) I_in, div_mul_cancel V_in hIin]
      exact hVin_rel
    have hDetT : m152_det2 (m152_tStageMatrix Ra Rp Rb) = sq Rp :=
      m152_det2_tStage Ra Rp Rb
    exact ⟨hZin, hDetT⟩
  exact ⟨hDetMul, hComp, hTStage⟩

-- ============================================================================
-- THEOREM 4: ARBITRARY K-STAGE GL(2, F) CASCADE NON-DEGENERACY INDUCTION
-- ============================================================================
theorem m152_arbitrary_k_stage_cascade_nondegenerate_induction
    {F : Type u} [OrderedField F]
    (stages : Nat → m152_GL2 F) :
    ∀ (K : Nat),
      ((∀ (k : Nat), m152_det2 (stages k) ≠ 0) →
        m152_det2 (m152_cascadeGL2 stages K) ≠ 0) ∧
      (∀ (x : F),
        m152_AllStagesValid stages K x →
        ((m152_cascadeGL2 stages K).c * x + (m152_cascadeGL2 stages K).d ≠ 0 ∧
         m152_cascadeEval stages K x = m152_mobius (m152_cascadeGL2 stages K) x))
  | 0 => by
      have hDet0 : (∀ (k : Nat), m152_det2 (stages k) ≠ 0) →
          m152_det2 (m152_cascadeGL2 stages 0) ≠ 0 := by
        intro _
        dsimp only [m152_cascadeGL2, m152_det2, m139_mobiusDet, m152_id2]
        rw [mul_one, mul_zero, sub_zero]
        exact ne_of_gt OrderedField.zero_lt_one
      have hEval0 : ∀ (x : F),
          m152_AllStagesValid stages 0 x →
          ((m152_cascadeGL2 stages 0).c * x + (m152_cascadeGL2 stages 0).d ≠ 0 ∧
           m152_cascadeEval stages 0 x = m152_mobius (m152_cascadeGL2 stages 0) x) := by
        intro x _
        dsimp only [m152_cascadeGL2, m152_cascadeEval, m152_mobius, m139_mobiusEval, m152_id2]
        rw [zero_mul, zero_add, one_mul, add_zero]
        have h1Ne : (1 : F) ≠ 0 := ne_of_gt OrderedField.zero_lt_one
        have hxDiv1 : x = x / 1 :=
          (eq_div_iff_mul_eq h1Ne).mpr (one_mul x)
        exact ⟨h1Ne, hxDiv1⟩
      exact ⟨hDet0, hEval0⟩
  | Nat.succ k => by
      have ih := m152_arbitrary_k_stage_cascade_nondegenerate_induction stages k
      have hThm3 := m152_gl2_mobius_composition_and_determinant_multiplicativity
        (stages k) (m152_cascadeGL2 stages k)
      have hDetSucc : (∀ (j : Nat), m152_det2 (stages j) ≠ 0) →
          m152_det2 (m152_cascadeGL2 stages (Nat.succ k)) ≠ 0 := by
        intro hAll
        dsimp only [m152_cascadeGL2]
        rw [hThm3.1]
        exact mul_ne_zero (hAll k) (ih.1 hAll)
      have hEvalSucc : ∀ (x : F),
          m152_AllStagesValid stages (Nat.succ k) x →
          ((m152_cascadeGL2 stages (Nat.succ k)).c * x +
             (m152_cascadeGL2 stages (Nat.succ k)).d ≠ 0 ∧
           m152_cascadeEval stages (Nat.succ k) x =
             m152_mobius (m152_cascadeGL2 stages (Nat.succ k)) x) := by
        intro x hVal
        have ihx := ih.2 x hVal.1
        have hStep := hVal.2
        rw [ihx.2] at hStep
        have hComp := hThm3.2.1 x ihx.1 hStep
        dsimp only [m152_cascadeGL2, m152_cascadeEval]
        have hDenNe : (m152_mul2 (stages k) (m152_cascadeGL2 stages k)).c * x +
            (m152_mul2 (stages k) (m152_cascadeGL2 stages k)).d ≠ 0 := by
          rw [hComp.1]
          exact mul_ne_zero hStep ihx.1
        have hEqVal : m152_mobius (stages k) (m152_cascadeEval stages k x) =
            m152_mobius (m152_mul2 (stages k) (m152_cascadeGL2 stages k)) x := by
          rw [ihx.2]
          exact hComp.2
        exact ⟨hDenNe, hEqVal⟩
      exact ⟨hDetSucc, hEvalSucc⟩

-- ============================================================================
-- THEOREM 5: MÖBIUS DIFFERENCE FACTORIZATION & INJECTIVITY
-- ============================================================================
theorem m152_mobius_difference_identity
    {F : Type u} [OrderedField F]
    (M : m152_GL2 F) {x y : F}
    (hx : M.c * x + M.d ≠ 0) (hy : M.c * y + M.d ≠ 0) :
    m152_mobius M x - m152_mobius M y =
      (m152_det2 M * (x - y)) / ((M.c * x + M.d) * (M.c * y + M.d)) ∧
    (m152_det2 M ≠ 0 → x ≠ y → m152_mobius M x ≠ m152_mobius M y) := by
  have hDenNe : (M.c * x + M.d) * (M.c * y + M.d) ≠ 0 := mul_ne_zero hx hy
  have hDiff : m152_mobius M x - m152_mobius M y =
      (m152_det2 M * (x - y)) / ((M.c * x + M.d) * (M.c * y + M.d)) := by
    dsimp only [m152_mobius, m139_mobiusEval, m152_det2, m139_mobiusDet]
    apply (eq_div_iff_mul_eq hDenNe).mpr
    rw [mul_sub]
    have hL1 : ((M.c * x + M.d) * (M.c * y + M.d)) * ((M.a * x + M.b) / (M.c * x + M.d)) =
        (M.a * x + M.b) * (M.c * y + M.d) := by
      rw [mul_comm (M.c * x + M.d) (M.c * y + M.d), mul_assoc (M.c * y + M.d) (M.c * x + M.d) _]
      rw [mul_div_cancel_left (M.a * x + M.b) hx, mul_comm]
    have hL2 : ((M.c * x + M.d) * (M.c * y + M.d)) * ((M.a * y + M.b) / (M.c * y + M.d)) =
        (M.a * y + M.b) * (M.c * x + M.d) := by
      rw [mul_assoc (M.c * x + M.d) (M.c * y + M.d) _]
      rw [mul_div_cancel_left (M.a * y + M.b) hy, mul_comm]
    rw [hL1, hL2]
    have hE1 : (M.a * x + M.b) * (M.c * y + M.d) =
        ((M.a * x) * (M.c * y) + M.b * M.d) + ((M.a * M.d) * x + (M.b * M.c) * y) := by
      rw [add_mul, mul_add, mul_add]
      have h1 : (M.a * x) * M.d = (M.a * M.d) * x := by
        rw [mul_assoc, mul_comm x M.d, ← mul_assoc]
      have h2 : M.b * (M.c * y) = (M.b * M.c) * y := (mul_assoc M.b M.c y).symm
      rw [h1, h2]
      rw [add_comm ((M.b * M.c) * y) (M.b * M.d)]
      exact add_add_add_comm ((M.a * x) * (M.c * y)) ((M.a * M.d) * x) (M.b * M.d) ((M.b * M.c) * y)
    have hE2 : (M.a * y + M.b) * (M.c * x + M.d) =
        ((M.a * x) * (M.c * y) + M.b * M.d) + ((M.a * M.d) * y + (M.b * M.c) * x) := by
      rw [add_mul, mul_add, mul_add]
      have h0 : (M.a * y) * (M.c * x) = (M.a * x) * (M.c * y) := by
        rw [mul_mul_mul_comm M.a y M.c x, mul_comm y x, ← mul_mul_mul_comm]
      have h1 : (M.a * y) * M.d = (M.a * M.d) * y := by
        rw [mul_assoc, mul_comm y M.d, ← mul_assoc]
      have h2 : M.b * (M.c * x) = (M.b * M.c) * x := (mul_assoc M.b M.c x).symm
      rw [h0, h1, h2]
      rw [add_comm ((M.b * M.c) * x) (M.b * M.d)]
      exact add_add_add_comm ((M.a * x) * (M.c * y)) ((M.a * M.d) * y) (M.b * M.d) ((M.b * M.c) * x)
    rw [hE1, hE2, m152_add_sub_add_left]
    have hR : (M.a * M.d - M.b * M.c) * (x - y) =
        ((M.a * M.d) * x + (M.b * M.c) * y) - ((M.a * M.d) * y + (M.b * M.c) * x) := by
      rw [sub_mul, mul_sub, mul_sub]
      rw [sub_eq_add_neg (_ - _) (_ - _), neg_sub]
      exact sub_add_sub_comm _ _ _ _
    exact hR.symm
  have hInj : m152_det2 M ≠ 0 → x ≠ y → m152_mobius M x ≠ m152_mobius M y := by
    intro hDet hNe hEq
    have hSub0 : m152_mobius M x - m152_mobius M y = 0 := by rw [hEq, sub_self]
    rw [hDiff] at hSub0
    have hNumNe : m152_det2 M * (x - y) ≠ 0 :=
      mul_ne_zero hDet (m152_sub_ne_zero_of_ne hNe)
    exact (m152_div_ne_zero hNumNe hDenNe) hSub0
  exact ⟨hDiff, hInj⟩

-- ============================================================================
-- THEOREM 6: ARBITRARY K-STAGE 4-TAP CROSS-RATIO COMPLETE INVARIANCE
-- ============================================================================
theorem m152_arbitrary_k_stage_cross_ratio_invariance
    {F : Type u} [OrderedField F]
    (stages : Nat → m152_GL2 F) (K : Nat)
    {x1 x2 x3 x4 : F}
    (hDet : ∀ (k : Nat), m152_det2 (stages k) ≠ 0)
    (hV1 : m152_AllStagesValid stages K x1)
    (hV2 : m152_AllStagesValid stages K x2)
    (hV3 : m152_AllStagesValid stages K x3)
    (hV4 : m152_AllStagesValid stages K x4)
    (h12 : x1 ≠ x2) (h34 : x3 ≠ x4) :
    let y1 := m152_cascadeEval stages K x1
    let y2 := m152_cascadeEval stages K x2
    let y3 := m152_cascadeEval stages K x3
    let y4 := m152_cascadeEval stages K x4
    (y1 - y2) * (y3 - y4) ≠ 0 ∧
    m152_crossRatio y1 y2 y3 y4 = m152_crossRatio x1 x2 x3 x4 := by
  have hCasc := m152_arbitrary_k_stage_cascade_nondegenerate_induction stages K
  let M := m152_cascadeGL2 stages K
  have hMDet : m152_det2 M ≠ 0 := hCasc.1 hDet
  have hSqDetNe : sq (m152_det2 M) ≠ 0 := ne_of_gt (sq_pos_of_ne_zero hMDet)
  have hE1 := hCasc.2 x1 hV1
  have hE2 := hCasc.2 x2 hV2
  have hE3 := hCasc.2 x3 hV3
  have hE4 := hCasc.2 x4 hV4
  have hD13 := (m152_mobius_difference_identity M hE1.1 hE3.1).1
  have hD24 := (m152_mobius_difference_identity M hE2.1 hE4.1).1
  have hD12_full := m152_mobius_difference_identity M hE1.1 hE2.1
  have hD34_full := m152_mobius_difference_identity M hE3.1 hE4.1
  have hy12Ne : m152_cascadeEval stages K x1 - m152_cascadeEval stages K x2 ≠ 0 := by
    rw [hE1.2, hE2.2]
    exact m152_sub_ne_zero_of_ne (hD12_full.2 hMDet h12)
  have hy34Ne : m152_cascadeEval stages K x3 - m152_cascadeEval stages K x4 ≠ 0 := by
    rw [hE3.2, hE4.2]
    exact m152_sub_ne_zero_of_ne (hD34_full.2 hMDet h34)
  have hDenYNe : (m152_cascadeEval stages K x1 - m152_cascadeEval stages K x2) *
      (m152_cascadeEval stages K x3 - m152_cascadeEval stages K x4) ≠ 0 :=
    mul_ne_zero hy12Ne hy34Ne
  let D1 := M.c * x1 + M.d
  let D2 := M.c * x2 + M.d
  let D3 := M.c * x3 + M.d
  let D4 := M.c * x4 + M.d
  have hD13Ne : D1 * D3 ≠ 0 := mul_ne_zero hE1.1 hE3.1
  have hD24Ne : D2 * D4 ≠ 0 := mul_ne_zero hE2.1 hE4.1
  have hD12Ne : D1 * D2 ≠ 0 := mul_ne_zero hE1.1 hE2.1
  have hD34Ne : D3 * D4 ≠ 0 := mul_ne_zero hE3.1 hE4.1
  have hD4Perm : (D1 * D3) * (D2 * D4) = (D1 * D2) * (D3 * D4) :=
    mul_mul_mul_comm D1 D3 D2 D4
  have hDAllNe : (D1 * D2) * (D3 * D4) ≠ 0 := mul_ne_zero hD12Ne hD34Ne
  have hDenXNe : (x1 - x2) * (x3 - x4) ≠ 0 :=
    mul_ne_zero (m152_sub_ne_zero_of_ne h12) (m152_sub_ne_zero_of_ne h34)
  have hCREq : m152_crossRatio (m152_cascadeEval stages K x1) (m152_cascadeEval stages K x2)
      (m152_cascadeEval stages K x3) (m152_cascadeEval stages K x4) =
      m152_crossRatio x1 x2 x3 x4 := by
    dsimp only [m152_crossRatio]
    rw [hE1.2, hE2.2, hE3.2, hE4.2, hD13, hD24, hD12_full.1, hD34_full.1]
    rw [m152_div_mul_div _ _ hD13Ne hD24Ne, m152_div_mul_div _ _ hD12Ne hD34Ne]
    change ((m152_det2 M * (x1 - x3)) * (m152_det2 M * (x2 - x4))) / ((D1 * D3) * (D2 * D4)) /
        (((m152_det2 M * (x1 - x2)) * (m152_det2 M * (x3 - x4))) / ((D1 * D2) * (D3 * D4))) =
        ((x1 - x3) * (x2 - x4)) / ((x1 - x2) * (x3 - x4))
    rw [hD4Perm]
    have hNumProd : (m152_det2 M * (x1 - x3)) * (m152_det2 M * (x2 - x4)) =
        sq (m152_det2 M) * ((x1 - x3) * (x2 - x4)) :=
      mul_mul_mul_comm (m152_det2 M) (x1 - x3) (m152_det2 M) (x2 - x4)
    have hDenProd : (m152_det2 M * (x1 - x2)) * (m152_det2 M * (x3 - x4)) =
        sq (m152_det2 M) * ((x1 - x2) * (x3 - x4)) :=
      mul_mul_mul_comm (m152_det2 M) (x1 - x2) (m152_det2 M) (x3 - x4)
    rw [hNumProd, hDenProd]
    rw [m152_quot_div_quot_same_denom _ hDAllNe (mul_ne_zero hSqDetNe hDenXNe)]
    exact m152_mul_div_mul_left _ hSqDetNe hDenXNe
  exact ⟨hDenYNe, hCREq⟩

-- ============================================================================
-- THEOREM 7: EXACT SINGULARITY-FREE BLIND RTD RECOVERY THROUGH K-STAGE GL(2, F)
-- ============================================================================
theorem m152_blind_rtd_exact_recovery_through_gl2_cascade
    {F : Type u} [OrderedField F]
    (stages : Nat → m152_GL2 F) (K : Nat)
    {R1 R2 R3 : F} (Rx : F)
    (hDet : ∀ (k : Nat), m152_det2 (stages k) ≠ 0)
    (hV1 : m152_AllStagesValid stages K R1)
    (hV2 : m152_AllStagesValid stages K R2)
    (hV3 : m152_AllStagesValid stages K R3)
    (hVx : m152_AllStagesValid stages K Rx)
    (h12 : R1 ≠ R2) (h13 : R1 ≠ R3) (h23 : R2 ≠ R3) :
    let V1 := m152_cascadeEval stages K R1
    let V2 := m152_cascadeEval stages K R2
    let V3 := m152_cascadeEval stages K R3
    let Vx := m152_cascadeEval stages K Rx
    let alpha := ((V1 - V3) * (V2 - Vx)) * (R1 - R2)
    let beta  := ((V1 - V2) * (V3 - Vx)) * (R1 - R3)
    alpha - beta ≠ 0 ∧
    m152_blindRecoverRx R1 R2 R3 V1 V2 V3 Vx = Rx := by
  have hCasc := m152_arbitrary_k_stage_cascade_nondegenerate_induction stages K
  let M := m152_cascadeGL2 stages K
  have hMDet : m152_det2 M ≠ 0 := hCasc.1 hDet
  have hSqDetNe : sq (m152_det2 M) ≠ 0 := ne_of_gt (sq_pos_of_ne_zero hMDet)
  have hE1 := hCasc.2 R1 hV1
  have hE2 := hCasc.2 R2 hV2
  have hE3 := hCasc.2 R3 hV3
  have hEx := hCasc.2 Rx hVx
  let D1 := M.c * R1 + M.d
  let D2 := M.c * R2 + M.d
  let D3 := M.c * R3 + M.d
  let Dx := M.c * Rx + M.d
  have hD13Ne : D1 * D3 ≠ 0 := mul_ne_zero hE1.1 hE3.1
  have hD2xNe : D2 * Dx ≠ 0 := mul_ne_zero hE2.1 hEx.1
  have hD12Ne : D1 * D2 ≠ 0 := mul_ne_zero hE1.1 hE2.1
  have hD3xNe : D3 * Dx ≠ 0 := mul_ne_zero hE3.1 hEx.1
  let D := (D1 * D2) * (D3 * Dx)
  have hDNe : D ≠ 0 := mul_ne_zero hD12Ne hD3xNe
  have hDPerm : (D1 * D3) * (D2 * Dx) = D := mul_mul_mul_comm D1 D3 D2 Dx
  have hDiff13 := (m152_mobius_difference_identity M hE1.1 hE3.1).1
  have hDiff2x := (m152_mobius_difference_identity M hE2.1 hEx.1).1
  have hDiff12 := (m152_mobius_difference_identity M hE1.1 hE2.1).1
  have hDiff3x := (m152_mobius_difference_identity M hE3.1 hEx.1).1
  let C123 := sq (m152_det2 M) * ((R1 - R2) * (R1 - R3))
  have hC123Ne : C123 ≠ 0 :=
    mul_ne_zero hSqDetNe
      (mul_ne_zero (m152_sub_ne_zero_of_ne h12) (m152_sub_ne_zero_of_ne h13))
  let V1 := m152_cascadeEval stages K R1
  let V2 := m152_cascadeEval stages K R2
  let V3 := m152_cascadeEval stages K R3
  let Vx := m152_cascadeEval stages K Rx
  have hAlpha : ((V1 - V3) * (V2 - Vx)) * (R1 - R2) = (C123 * (R2 - Rx)) / D := by
    dsimp only [V1, V2, V3, Vx]
    rw [hE1.2, hE3.2, hE2.2, hEx.2, hDiff13, hDiff2x]
    rw [m152_div_mul_div _ _ hD13Ne hD2xNe]
    change (((m152_det2 M * (R1 - R3)) * (m152_det2 M * (R2 - Rx))) / ((D1 * D3) * (D2 * Dx))) *
        (R1 - R2) = (C123 * (R2 - Rx)) / D
    rw [hDPerm, m152_div_mul_assoc]
    have hNum : ((m152_det2 M * (R1 - R3)) * (m152_det2 M * (R2 - Rx))) * (R1 - R2) =
        C123 * (R2 - Rx) := by
      dsimp only [C123]
      rw [mul_mul_mul_comm (m152_det2 M) (R1 - R3) (m152_det2 M) (R2 - Rx)]
      change (sq (m152_det2 M) * ((R1 - R3) * (R2 - Rx))) * (R1 - R2) =
          (sq (m152_det2 M) * ((R1 - R2) * (R1 - R3))) * (R2 - Rx)
      rw [mul_assoc (sq (m152_det2 M)) ((R1 - R3) * (R2 - Rx)) (R1 - R2)]
      rw [mul_assoc (R1 - R3) (R2 - Rx) (R1 - R2), mul_comm (R2 - Rx) (R1 - R2)]
      rw [← mul_assoc (R1 - R3) (R1 - R2) (R2 - Rx), mul_comm (R1 - R3) (R1 - R2)]
      rw [← mul_assoc (sq (m152_det2 M)) ((R1 - R2) * (R1 - R3)) (R2 - Rx)]
    rw [hNum]
  have hBeta : ((V1 - V2) * (V3 - Vx)) * (R1 - R3) = (C123 * (R3 - Rx)) / D := by
    dsimp only [V1, V2, V3, Vx]
    rw [hE1.2, hE2.2, hE3.2, hEx.2, hDiff12, hDiff3x]
    rw [m152_div_mul_div _ _ hD12Ne hD3xNe]
    change (((m152_det2 M * (R1 - R2)) * (m152_det2 M * (R3 - Rx))) / D) *
        (R1 - R3) = (C123 * (R3 - Rx)) / D
    rw [m152_div_mul_assoc]
    have hNum : ((m152_det2 M * (R1 - R2)) * (m152_det2 M * (R3 - Rx))) * (R1 - R3) =
        C123 * (R3 - Rx) := by
      dsimp only [C123]
      rw [mul_mul_mul_comm (m152_det2 M) (R1 - R2) (m152_det2 M) (R3 - Rx)]
      change (sq (m152_det2 M) * ((R1 - R2) * (R3 - Rx))) * (R1 - R3) =
          (sq (m152_det2 M) * ((R1 - R2) * (R1 - R3))) * (R3 - Rx)
      rw [mul_assoc (sq (m152_det2 M)) ((R1 - R2) * (R3 - Rx)) (R1 - R3)]
      rw [mul_assoc (R1 - R2) (R3 - Rx) (R1 - R3), mul_comm (R3 - Rx) (R1 - R3)]
      rw [← mul_assoc (R1 - R2) (R1 - R3) (R3 - Rx)]
      rw [← mul_assoc (sq (m152_det2 M)) ((R1 - R2) * (R1 - R3)) (R3 - Rx)]
    rw [hNum]
  have hSubRx : (R2 - Rx) - (R3 - Rx) = R2 - R3 := by
    rw [sub_eq_add_neg (R2 - Rx) (R3 - Rx), neg_sub, sub_add_sub_cancel]
  have hWeightedRx : (R2 - Rx) * R3 - (R3 - Rx) * R2 = (R2 - R3) * Rx := by
    rw [sub_mul R2 Rx R3, sub_mul R3 Rx R2, mul_comm R3 R2]
    rw [sub_eq_add_neg (R2 * R3) (Rx * R3), sub_eq_add_neg (R2 * R3) (Rx * R2)]
    rw [m152_add_sub_add_left (R2 * R3) (-(Rx * R3)) (-(Rx * R2))]
    rw [sub_eq_add_neg (-(Rx * R3)) (-(Rx * R2)), neg_neg, add_comm, ← sub_eq_add_neg]
    rw [mul_comm Rx R2, mul_comm Rx R3, ← sub_mul]
  let Kfull := C123 * (R2 - R3)
  have hKfullNe : Kfull ≠ 0 := mul_ne_zero hC123Ne (m152_sub_ne_zero_of_ne h23)
  have hDenForm : ((V1 - V3) * (V2 - Vx)) * (R1 - R2) -
      ((V1 - V2) * (V3 - Vx)) * (R1 - R3) = Kfull / D := by
    rw [hAlpha, hBeta, m152_sub_div_same, ← mul_sub C123 (R2 - Rx) (R3 - Rx), hSubRx]
  have hNumForm : (((V1 - V3) * (V2 - Vx)) * (R1 - R2)) * R3 -
      (((V1 - V2) * (V3 - Vx)) * (R1 - R3)) * R2 = (Kfull * Rx) / D := by
    rw [hAlpha, hBeta, m152_div_mul_assoc, m152_div_mul_assoc, m152_sub_div_same]
    rw [mul_assoc C123 (R2 - Rx) R3, mul_assoc C123 (R3 - Rx) R2]
    rw [← mul_sub C123 ((R2 - Rx) * R3) ((R3 - Rx) * R2), hWeightedRx]
    rw [← mul_assoc C123 (R2 - R3) Rx]
  have hDenNe : ((V1 - V3) * (V2 - Vx)) * (R1 - R2) -
      ((V1 - V2) * (V3 - Vx)) * (R1 - R3) ≠ 0 := by
    rw [hDenForm]
    exact m152_div_ne_zero hKfullNe hDNe
  have hRec : m152_blindRecoverRx R1 R2 R3 V1 V2 V3 Vx = Rx := by
    dsimp only [m152_blindRecoverRx]
    change ((((V1 - V3) * (V2 - Vx)) * (R1 - R2)) * R3 -
        (((V1 - V2) * (V3 - Vx)) * (R1 - R3)) * R2) /
      (((V1 - V3) * (V2 - Vx)) * (R1 - R2) -
        ((V1 - V2) * (V3 - Vx)) * (R1 - R3)) = Rx
    rw [hNumForm, hDenForm, m152_quot_div_quot_same_denom _ hDNe hKfullNe]
    exact m152_mul_div_cancel_left_num Rx hKfullNe
  exact ⟨hDenNe, hRec⟩

-- ============================================================================
-- THEOREM 8: UNIVERSAL 4-NODE RING 1-CYCLE DEADBEAT VS OPEN-CHAIN BOTTLENECK
-- ============================================================================
theorem m152_universal_four_node_ring_one_cycle_deadbeat
    {F : Type u} [OrderedField F]
    {w : F} (s : m152_FourBank F) (hw : (0 : F) < w) :
    let m := m152_fourMean s
    let u := m152_ringPhase1 w s
    let r := m152_wrapRingCycle w s
    r = { x1 := m, x2 := m, x3 := m, x4 := m } ∧
    m152_fourEnergy2 w r = 4 * (w * sq m) ∧
    m152_fourEnergy2 w s =
      m152_fourEnergy2 w r +
      ((m152_projLoss2 w w 1 (s.x1, s.x2) + m152_projLoss2 w w 1 (s.x3, s.x4)) +
       (m152_projLoss2 w w 1 (u.x2, u.x3) + m152_projLoss2 w w 1 (u.x4, u.x1))) ∧
    (let s_dip : m152_FourBank F := { x1 := 1, x2 := 1, x3 := -1, x4 := -1 }
     m152_fourEnergy2 w (m152_wrapRingCycle w s_dip) = 0 ∧
     m152_openChainCycle w s_dip = { x1 := 1, x2 := 0, x3 := 0, x4 := -1 } ∧
     m152_fourEnergy2 w (m152_openChainCycle w s_dip) = 2 * w) := by
  have hwNe : w ≠ 0 := ne_of_gt hw
  have hAvg : ∀ (a b : F), m152_projMean w w 1 a b = (a + b) / 2 := by
    intro a b
    dsimp only [m152_projMean]
    rw [one_mul, ← mul_add w a b, ← m152_mul_two w]
    exact m152_mul_div_mul_left (a + b) hwNe two_ne_zero
  have hAvgPair : ∀ (a b : F), m152_projPair w w 1 a b = ((a + b) / 2, (a + b) / 2) := by
    intro a b
    dsimp only [m152_projPair]
    rw [hAvg a b, one_mul]
  have hHalfHalf4 : ∀ (p q : F), (p / 2 + q / 2) / 2 = (p + q) / 4 := by
    intro p q
    rw [m152_add_div_same, m152_div_div_eq_div_mul _ two_ne_zero two_ne_zero, m152_two_mul_two]
  have hRingEq : m152_wrapRingCycle w s =
      { x1 := m152_fourMean s, x2 := m152_fourMean s,
        x3 := m152_fourMean s, x4 := m152_fourMean s } := by
    dsimp only [m152_wrapRingCycle, m152_ringPhase1, m152_fourMean]
    rw [hAvgPair s.x1 s.x2, hAvgPair s.x3 s.x4]
    dsimp only
    rw [hAvgPair ((s.x1 + s.x2) / 2) ((s.x3 + s.x4) / 2)]
    rw [hAvgPair ((s.x3 + s.x4) / 2) ((s.x1 + s.x2) / 2)]
    dsimp only
    rw [hHalfHalf4 (s.x1 + s.x2) (s.x3 + s.x4)]
    rw [hHalfHalf4 (s.x3 + s.x4) (s.x1 + s.x2), add_comm (s.x3 + s.x4) (s.x1 + s.x2)]
  have hRingE : m152_fourEnergy2 w (m152_wrapRingCycle w s) = 4 * (w * sq (m152_fourMean s)) := by
    rw [hRingEq]
    dsimp only [m152_fourEnergy2]
    show (w * sq (m152_fourMean s) + w * sq (m152_fourMean s)) +
        (w * sq (m152_fourMean s) + w * sq (m152_fourMean s)) =
      ((1 + 1) + (1 + 1)) * (w * sq (m152_fourMean s))
    rw [add_mul, add_mul, one_mul]
  have hLossDecomp : m152_fourEnergy2 w s =
      m152_fourEnergy2 w (m152_wrapRingCycle w s) +
      ((m152_projLoss2 w w 1 (s.x1, s.x2) + m152_projLoss2 w w 1 (s.x3, s.x4)) +
       (m152_projLoss2 w w 1 ((m152_ringPhase1 w s).x2, (m152_ringPhase1 w s).x3) +
        m152_projLoss2 w w 1 ((m152_ringPhase1 w s).x4, (m152_ringPhase1 w s).x1))) := by
    let u := m152_ringPhase1 w s
    have hP12 := (m152_universal_signed_metric_projection_pythagoras_and_loss
      (s.x1, s.x2) hw hw m152_sq_one).2.2.2.1
    have hP34 := (m152_universal_signed_metric_projection_pythagoras_and_loss
      (s.x3, s.x4) hw hw m152_sq_one).2.2.2.1
    have hP23 := (m152_universal_signed_metric_projection_pythagoras_and_loss
      (u.x2, u.x3) hw hw m152_sq_one).2.2.2.1
    have hP41 := (m152_universal_signed_metric_projection_pythagoras_and_loss
      (u.x4, u.x1) hw hw m152_sq_one).2.2.2.1
    have hPhase1 : m152_fourEnergy2 w s =
        m152_fourEnergy2 w u +
        (m152_projLoss2 w w 1 (s.x1, s.x2) + m152_projLoss2 w w 1 (s.x3, s.x4)) := by
      dsimp only [m152_fourEnergy2, u, m152_ringPhase1]
      change m152_metricEnergy2 w w (s.x1, s.x2) + m152_metricEnergy2 w w (s.x3, s.x4) =
        (m152_metricEnergy2 w w (m152_projPair w w 1 s.x1 s.x2) +
         m152_metricEnergy2 w w (m152_projPair w w 1 s.x3 s.x4)) +
        (m152_projLoss2 w w 1 (s.x1, s.x2) + m152_projLoss2 w w 1 (s.x3, s.x4))
      rw [hP12, hP34, add_add_add_comm]
    have hUPerm : m152_fourEnergy2 w u =
        m152_metricEnergy2 w w (u.x2, u.x3) + m152_metricEnergy2 w w (u.x4, u.x1) := by
      dsimp only [m152_fourEnergy2, m152_metricEnergy2]
      rw [add_comm (w * sq u.x1) (w * sq u.x2)]
      rw [add_assoc (w * sq u.x2) (w * sq u.x1) (w * sq u.x3 + w * sq u.x4)]
      rw [← add_assoc (w * sq u.x1) (w * sq u.x3) (w * sq u.x4)]
      rw [add_comm (w * sq u.x1) (w * sq u.x3)]
      rw [add_assoc (w * sq u.x3) (w * sq u.x1) (w * sq u.x4)]
      rw [add_comm (w * sq u.x1) (w * sq u.x4)]
      rw [← add_assoc (w * sq u.x2) (w * sq u.x3) (w * sq u.x4 + w * sq u.x1)]
    have hRPerm : m152_fourEnergy2 w (m152_wrapRingCycle w s) =
        m152_metricEnergy2 w w (m152_projPair w w 1 u.x2 u.x3) +
        m152_metricEnergy2 w w (m152_projPair w w 1 u.x4 u.x1) := by
      dsimp only [m152_fourEnergy2, m152_wrapRingCycle, m152_metricEnergy2]
      change (w * sq (m152_projPair w w 1 u.x4 u.x1).2 +
              w * sq (m152_projPair w w 1 u.x2 u.x3).1) +
             (w * sq (m152_projPair w w 1 u.x2 u.x3).2 +
              w * sq (m152_projPair w w 1 u.x4 u.x1).1) =
             (w * sq (m152_projPair w w 1 u.x2 u.x3).1 +
              w * sq (m152_projPair w w 1 u.x2 u.x3).2) +
             (w * sq (m152_projPair w w 1 u.x4 u.x1).1 +
              w * sq (m152_projPair w w 1 u.x4 u.x1).2)
      rw [add_comm (w * sq (m152_projPair w w 1 u.x4 u.x1).2)
                   (w * sq (m152_projPair w w 1 u.x2 u.x3).1)]
      rw [add_add_add_comm]
      rw [add_comm (w * sq (m152_projPair w w 1 u.x4 u.x1).2)
                   (w * sq (m152_projPair w w 1 u.x4 u.x1).1)]
    dsimp only at hP23 hP41
    calc
      m152_fourEnergy2 w s
        = m152_fourEnergy2 w u +
            (m152_projLoss2 w w 1 (s.x1, s.x2) + m152_projLoss2 w w 1 (s.x3, s.x4)) := hPhase1
      _ = ((m152_metricEnergy2 w w (m152_projPair w w 1 u.x2 u.x3) + m152_projLoss2 w w 1 (u.x2, u.x3)) +
           (m152_metricEnergy2 w w (m152_projPair w w 1 u.x4 u.x1) + m152_projLoss2 w w 1 (u.x4, u.x1))) +
            (m152_projLoss2 w w 1 (s.x1, s.x2) + m152_projLoss2 w w 1 (s.x3, s.x4)) := by
            rw [hUPerm, hP23, hP41]
      _ = ((m152_metricEnergy2 w w (m152_projPair w w 1 u.x2 u.x3) +
            m152_metricEnergy2 w w (m152_projPair w w 1 u.x4 u.x1)) +
           (m152_projLoss2 w w 1 (u.x2, u.x3) + m152_projLoss2 w w 1 (u.x4, u.x1))) +
            (m152_projLoss2 w w 1 (s.x1, s.x2) + m152_projLoss2 w w 1 (s.x3, s.x4)) := by
            rw [add_add_add_comm
              (m152_metricEnergy2 w w (m152_projPair w w 1 u.x2 u.x3))
              (m152_projLoss2 w w 1 (u.x2, u.x3))
              (m152_metricEnergy2 w w (m152_projPair w w 1 u.x4 u.x1))
              (m152_projLoss2 w w 1 (u.x4, u.x1))]
      _ = m152_fourEnergy2 w (m152_wrapRingCycle w s) +
            ((m152_projLoss2 w w 1 (s.x1, s.x2) + m152_projLoss2 w w 1 (s.x3, s.x4)) +
             (m152_projLoss2 w w 1 (u.x2, u.x3) + m152_projLoss2 w w 1 (u.x4, u.x1))) := by
            rw [← hRPerm, add_assoc]
            rw [add_comm (m152_projLoss2 w w 1 (u.x2, u.x3) + m152_projLoss2 w w 1 (u.x4, u.x1))
                         (m152_projLoss2 w w 1 (s.x1, s.x2) + m152_projLoss2 w w 1 (s.x3, s.x4))]
  let s_dip : m152_FourBank F := { x1 := 1, x2 := 1, x3 := -1, x4 := -1 }
  have hDipMean0 : m152_fourMean s_dip = 0 := by
    dsimp only [m152_fourMean, s_dip]
    rw [← neg_add 1 1, add_neg_cancel, m152_zero_div]
  have hDipRingE0 : m152_fourEnergy2 w (m152_wrapRingCycle w s_dip) = 0 := by
    have hE := (by
      rw [hDipMean0, m152_sq_zero, mul_zero, mul_zero] :
      4 * (w * sq (m152_fourMean s_dip)) = 0)
    -- Apply hRingE pattern to s_dip
    have hEqDip : m152_wrapRingCycle w s_dip =
        { x1 := 0, x2 := 0, x3 := 0, x4 := 0 } := by
      dsimp only [m152_wrapRingCycle, m152_ringPhase1, s_dip]
      rw [hAvgPair 1 1, hAvgPair (-1) (-1)]
      dsimp only
      have h11 : ((1 : F) + 1) / 2 = 1 := m152_div_self two_ne_zero
      have hm11 : (-(1 : F) + -1) / 2 = -1 := by
        rw [← neg_add 1 1, m152_neg_div, h11]
      rw [h11, hm11, hAvgPair 1 (-1), hAvgPair (-1) 1]
      dsimp only
      rw [add_neg_cancel, neg_add_cancel, m152_zero_div]
    rw [hEqDip]
    dsimp only [m152_fourEnergy2]
    rw [m152_sq_zero, mul_zero, add_zero, add_zero]
  have hDipOpen : m152_openChainCycle w s_dip = { x1 := 1, x2 := 0, x3 := 0, x4 := -1 } := by
    dsimp only [m152_openChainCycle, m152_ringPhase1, s_dip]
    rw [hAvgPair 1 1, hAvgPair (-1) (-1)]
    dsimp only
    have h11 : ((1 : F) + 1) / 2 = 1 := m152_div_self two_ne_zero
    have hm11 : (-(1 : F) + -1) / 2 = -1 := by
      rw [← neg_add 1 1, m152_neg_div, h11]
    rw [h11, hm11, hAvgPair 1 (-1)]
    dsimp only
    rw [add_neg_cancel, m152_zero_div]
  have hDipOpenE : m152_fourEnergy2 w (m152_openChainCycle w s_dip) = 2 * w := by
    rw [hDipOpen]
    dsimp only [m152_fourEnergy2]
    rw [m152_sq_one, m152_sq_zero, m152_sq_neg 1, m152_sq_one]
    rw [mul_one, mul_zero, add_zero, zero_add, ← m152_two_mul w]
  exact ⟨hRingEq, hRingE, hLossDecomp, hDipRingE0, hDipOpen, hDipOpenE⟩

-- ============================================================================
-- THEOREM 9: CASCADED BOUCHEROT LCL GYRATOR & ABSORPTIVE NOTCH FAULT FIREWALL
-- ============================================================================
theorem m152_cascaded_boucherot_gyrator_and_absorptive_notch_fault_firewall
    {F : Type u} [OrderedField F]
    {X0 R0 : F} (hX0 : X0 ≠ 0) (hR0 : (0 : F) < R0) :
    (∀ (V_src V_C V_out I_src I_C I_out : F × F),
      I_src = m152_cAdd I_C I_out →
      V_C = m152_cMul (0, -X0) I_C →
      m152_cSub V_C V_out = m152_cMul (0, X0) I_out →
      m152_cSub V_src V_C = m152_cMul (0, X0) I_src →
      (V_src = m152_cMul (0, X0) I_out ∧
       V_out = m152_cMul (0, -X0) I_src ∧
       I_out = (V_src.2 / X0, -(V_src.1 / X0)) ∧
       (V_out = (0, 0) → I_src = (0, 0) ∧ m152_normSq I_src = 0) ∧
       (V_out = m152_cMul (R0, 0) I_out →
         V_src = m152_cMul (sq X0 / R0, 0) I_src ∧
         V_src.1 * I_src.1 + V_src.2 * I_src.2 = R0 * m152_normSq I_out))) ∧
    (∀ (u : F), u ≠ 0 → m152_diplexerYIn R0 u = (1 / R0, 0)) := by
  have hR0Ne : R0 ≠ 0 := ne_of_gt hR0
  have hLCL : ∀ (V_src V_C V_out I_src I_C I_out : F × F),
      I_src = m152_cAdd I_C I_out →
      V_C = m152_cMul (0, -X0) I_C →
      m152_cSub V_C V_out = m152_cMul (0, X0) I_out →
      m152_cSub V_src V_C = m152_cMul (0, X0) I_src →
      (V_src = m152_cMul (0, X0) I_out ∧
       V_out = m152_cMul (0, -X0) I_src ∧
       I_out = (V_src.2 / X0, -(V_src.1 / X0)) ∧
       (V_out = (0, 0) → I_src = (0, 0) ∧ m152_normSq I_src = 0) ∧
       (V_out = m152_cMul (R0, 0) I_out →
         V_src = m152_cMul (sq X0 / R0, 0) I_src ∧
         V_src.1 * I_src.1 + V_src.2 * I_src.2 = R0 * m152_normSq I_out)) := by
    intro V_src V_C V_out I_src I_C I_out hKCL hCap hL2 hL1
    have hVC_1 : V_C.1 = X0 * I_C.2 := by
      have h := congrArg Prod.fst hCap
      dsimp only [m152_cMul] at h
      rw [zero_mul, neg_mul, m152_zero_sub, neg_neg] at h
      exact h
    have hVC_2 : V_C.2 = -(X0 * I_C.1) := by
      have h := congrArg Prod.snd hCap
      dsimp only [m152_cMul] at h
      rw [zero_mul, zero_add, neg_mul] at h
      exact h
    have hVsrc_1 : V_src.1 = -(X0 * I_out.2) := by
      have h := congrArg Prod.fst hL1
      rw [hKCL] at h
      dsimp only [m152_cSub, m152_cMul, m152_cAdd] at h
      rw [zero_mul, m152_zero_sub, mul_add X0 I_C.2 I_out.2, neg_add, ← hVC_1] at h
      have hAdd := congrArg (fun t => t + V_C.1) h
      dsimp only at hAdd
      rw [sub_add_cancel, add_comm (-(V_C.1)) (-(X0 * I_out.2)), add_assoc, neg_add_cancel, add_zero] at hAdd
      exact hAdd
    have hVsrc_2 : V_src.2 = X0 * I_out.1 := by
      have h := congrArg Prod.snd hL1
      rw [hKCL] at h
      dsimp only [m152_cSub, m152_cMul, m152_cAdd] at h
      rw [zero_mul, zero_add, mul_add X0 I_C.1 I_out.1] at h
      have hAdd := congrArg (fun t => t + V_C.2) h
      dsimp only at hAdd
      rw [sub_add_cancel, hVC_2, add_comm (X0 * I_C.1) (X0 * I_out.1), add_assoc, add_neg_cancel, add_zero] at hAdd
      exact hAdd
    have hVsrcEq : V_src = m152_cMul (0, X0) I_out := by
      apply m152_pair_ext
      · dsimp only [m152_cMul]
        rw [zero_mul, m152_zero_sub]
        exact hVsrc_1
      · dsimp only [m152_cMul]
        rw [zero_mul, zero_add]
        exact hVsrc_2
    have hVout_1 : V_out.1 = X0 * I_src.2 := by
      have h := congrArg Prod.fst hL2
      dsimp only [m152_cSub, m152_cMul] at h
      rw [zero_mul, m152_zero_sub] at h
      have hSub : V_C.1 + X0 * I_out.2 = V_out.1 := by
        have h1 := congrArg (fun t => t + (V_out.1 + X0 * I_out.2)) h
        dsimp only at h1
        rw [← add_assoc (V_C.1 - V_out.1) V_out.1 (X0 * I_out.2), sub_add_cancel] at h1
        rw [add_comm V_out.1 (X0 * I_out.2), ← add_assoc (-(X0 * I_out.2)) (X0 * I_out.2) V_out.1] at h1
        rw [neg_add_cancel, zero_add] at h1
        exact h1
      rw [← hSub, hVC_1, ← mul_add X0 I_C.2 I_out.2, hKCL]
      rfl
    have hVout_2 : V_out.2 = -(X0 * I_src.1) := by
      have h := congrArg Prod.snd hL2
      dsimp only [m152_cSub, m152_cMul] at h
      rw [zero_mul, zero_add] at h
      have hSub : V_C.2 - X0 * I_out.1 = V_out.2 := by
        rw [← h, sub_eq_add_neg V_C.2 (V_C.2 - V_out.2), sub_eq_add_neg V_C.2 V_out.2]
        rw [neg_add, neg_neg, ← add_assoc V_C.2 (-V_C.2) V_out.2, add_neg_cancel, zero_add]
      rw [← hSub, hVC_2, sub_eq_add_neg, ← neg_add, ← mul_add X0 I_C.1 I_out.1, hKCL]
      rfl
    have hVoutEq : V_out = m152_cMul (0, -X0) I_src := by
      apply m152_pair_ext
      · dsimp only [m152_cMul]
        rw [zero_mul, neg_mul, m152_zero_sub, neg_neg]
        exact hVout_1
      · dsimp only [m152_cMul]
        rw [zero_mul, zero_add, neg_mul]
        exact hVout_2
    have hIoutExplicit : I_out = (V_src.2 / X0, -(V_src.1 / X0)) := by
      apply m152_pair_ext
      · rw [hVsrc_2, mul_comm X0 I_out.1, mul_div_cancel_right I_out.1 hX0]
      · rw [hVsrc_1, m152_neg_div, neg_neg, mul_comm X0 I_out.2, mul_div_cancel_right I_out.2 hX0]
    have hFirewall : V_out = (0, 0) → I_src = (0, 0) ∧ m152_normSq I_src = 0 := by
      intro hShort
      have h0_1 : (0 : F) = X0 * I_src.2 := by
        rw [← hVout_1, hShort]
      have h0_2 : (0 : F) = -(X0 * I_src.1) := by
        rw [← hVout_2, hShort]
      have hIs2 : I_src.2 = 0 := by
        apply eq_of_mul_right_cancel hX0
        rw [zero_mul, mul_comm I_src.2 X0, ← h0_1]
      have hIs1 : I_src.1 = 0 := by
        have hNeg0 : X0 * I_src.1 = 0 := eq_zero_of_neg_eq_zero h0_2.symm
        apply eq_of_mul_right_cancel hX0
        rw [zero_mul, mul_comm I_src.1 X0, hNeg0]
      have hIsZero : I_src = (0, 0) := m152_pair_ext hIs1 hIs2
      have hNorm0 : m152_normSq I_src = 0 := by
        rw [hIsZero]
        dsimp only [m152_normSq]
        rw [m152_sq_zero, add_zero]
      exact ⟨hIsZero, hNorm0⟩
    have hLoaded : V_out = m152_cMul (R0, 0) I_out →
        V_src = m152_cMul (sq X0 / R0, 0) I_src ∧
        V_src.1 * I_src.1 + V_src.2 * I_src.2 = R0 * m152_normSq I_out := by
      intro hOhmLoad
      have hVo1 : V_out.1 = R0 * I_out.1 := by
        have h := congrArg Prod.fst hOhmLoad
        dsimp only [m152_cMul] at h
        rw [zero_mul, sub_zero] at h
        exact h
      have hVo2 : V_out.2 = R0 * I_out.2 := by
        have h := congrArg Prod.snd hOhmLoad
        dsimp only [m152_cMul] at h
        rw [zero_mul, add_zero] at h
        exact h
      have hIo1 : I_out.1 = (X0 * I_src.2) / R0 := by
        apply (eq_div_iff_mul_eq hR0Ne).mpr
        rw [← hVo1, hVout_1]
      have hIo2 : I_out.2 = -(X0 * I_src.1) / R0 := by
        apply (eq_div_iff_mul_eq hR0Ne).mpr
        rw [← hVo2, hVout_2]
      have hZin : V_src = m152_cMul (sq X0 / R0, 0) I_src := by
        apply m152_pair_ext
        · dsimp only [m152_cMul]
          rw [zero_mul, sub_zero, hVsrc_1, hIo2, m152_neg_div, mul_neg, neg_neg]
          rw [m152_mul_div_assoc X0 (X0 * I_src.1) R0, ← mul_assoc X0 X0 I_src.1]
          exact (m152_div_mul_assoc (sq X0) R0 I_src.1).symm
        · dsimp only [m152_cMul]
          rw [zero_mul, add_zero, hVsrc_2, hIo1]
          rw [m152_mul_div_assoc X0 (X0 * I_src.2) R0, ← mul_assoc X0 X0 I_src.2]
          exact (m152_div_mul_assoc (sq X0) R0 I_src.2).symm
      have hPwr : V_src.1 * I_src.1 + V_src.2 * I_src.2 = R0 * m152_normSq I_out := by
        have hIs1_from_Io2 : I_src.1 = -((R0 * I_out.2) / X0) := by
          have h1 : X0 * I_src.1 = -(R0 * I_out.2) := by
            rw [← hVo2, hVout_2, neg_neg]
          rw [← m152_neg_div]
          apply (eq_div_iff_mul_eq hX0).mpr
          exact h1
        have hIs2_from_Io1 : I_src.2 = (R0 * I_out.1) / X0 := by
          apply (eq_div_iff_mul_eq hX0).mpr
          rw [← hVo1, hVout_1]
        rw [hVsrc_1, hVsrc_2, hIs1_from_Io2, hIs2_from_Io1]
        rw [neg_mul_neg, mul_comm X0 I_out.2, mul_assoc I_out.2 X0 ((R0 * I_out.2) / X0)]
        rw [mul_div_cancel_left (R0 * I_out.2) hX0]
        rw [mul_comm X0 I_out.1, mul_assoc I_out.1 X0 ((R0 * I_out.1) / X0)]
        rw [mul_div_cancel_left (R0 * I_out.1) hX0]
        dsimp only [m152_normSq, sq]
        rw [← mul_assoc I_out.2 R0 I_out.2, mul_comm I_out.2 R0, mul_assoc R0 I_out.2 I_out.2]
        rw [← mul_assoc I_out.1 R0 I_out.1, mul_comm I_out.1 R0, mul_assoc R0 I_out.1 I_out.1]
        rw [add_comm (R0 * (I_out.2 * I_out.2)) (R0 * (I_out.1 * I_out.1)), ← mul_add]
      exact ⟨hZin, hPwr⟩
    exact ⟨hVsrcEq, hVoutEq, hIoutExplicit, hFirewall, hLoaded⟩
  have hDiplex : ∀ (u : F), u ≠ 0 → m152_diplexerYIn R0 u = (1 / R0, 0) := by
    intro u hu
    have h1uPos : (0 : F) < 1 + sq u :=
      add_pos_of_pos_of_nonneg OrderedField.zero_lt_one (sq_nonneg u)
    have h1uNe : 1 + sq u ≠ 0 := ne_of_gt h1uPos
    have hSqUNe : sq u ≠ 0 := ne_of_gt (sq_pos_of_ne_zero hu)
    have hSqR0Ne : sq R0 ≠ 0 := ne_of_gt (sq_pos_of_ne_zero hR0Ne)
    have hNormLP : m152_normSq (R0, R0 * u) = sq R0 * (1 + sq u) := by
      dsimp only [m152_normSq]
      rw [m152_sq_mul R0 u]
      calc
        sq R0 + sq R0 * sq u = sq R0 * 1 + sq R0 * sq u := by rw [mul_one]
        _ = sq R0 * (1 + sq u) := (mul_add (sq R0) 1 (sq u)).symm
    have hNormHP : m152_normSq (R0, -(R0 / u)) = (sq R0 * (1 + sq u)) / sq u := by
      dsimp only [m152_normSq]
      rw [m152_sq_neg, m152_sq_div R0 hu]
      have hR0Expand : sq R0 = (sq R0 * sq u) / sq u :=
        (mul_div_cancel_right (sq R0) hSqUNe).symm
      have hRewrite : (sq R0 * sq u) / sq u + sq R0 / sq u =
          (sq R0 * (1 + sq u)) / sq u := by
        rw [m152_add_div_same]
        have hN : sq R0 * sq u + sq R0 = sq R0 * (1 + sq u) := by
          rw [mul_add, mul_one, add_comm]
        rw [hN]
      calc
        sq R0 + sq R0 / sq u = (sq R0 * sq u) / sq u + sq R0 / sq u := by
          exact congrArg (fun t => t + sq R0 / sq u) hR0Expand
        _ = (sq R0 * (1 + sq u)) / sq u := hRewrite
    have hRealHP : R0 / ((sq R0 * (1 + sq u)) / sq u) = (R0 * sq u) / (sq R0 * (1 + sq u)) := by
      have hNum : R0 = (R0 * sq u) / sq u := (mul_div_cancel_right R0 hSqUNe).symm
      calc
        R0 / ((sq R0 * (1 + sq u)) / sq u)
          = ((R0 * sq u) / sq u) / ((sq R0 * (1 + sq u)) / sq u) :=
              congrArg (fun t => t / ((sq R0 * (1 + sq u)) / sq u)) hNum
        _ = (R0 * sq u) / (sq R0 * (1 + sq u)) :=
              m152_quot_div_quot_same_denom (R0 * sq u) hSqUNe (mul_ne_zero hSqR0Ne h1uNe)
    have hImagHP : (-(-(R0 / u))) / ((sq R0 * (1 + sq u)) / sq u) =
        (R0 * u) / (sq R0 * (1 + sq u)) := by
      rw [neg_neg]
      have hRu : R0 / u = ((R0 * u) / sq u) := by
        dsimp only [sq]
        rw [mul_comm R0 u, mul_comm u u]
        exact (m152_mul_div_mul_left R0 hu hu).symm
      rw [hRu]
      exact m152_quot_div_quot_same_denom (R0 * u) hSqUNe (mul_ne_zero hSqR0Ne h1uNe)
    dsimp only [m152_diplexerYIn, m152_cAdd, m152_cInv]
    rw [hNormLP, hNormHP, hRealHP, hImagHP]
    apply m152_pair_ext
    · rw [m152_add_div_same]
      have hF1 : R0 + R0 * sq u = (R0 * (1 + sq u)) * 1 := by
        rw [mul_one, mul_add R0 1 (sq u), mul_one]
      have hF2 : sq R0 * (1 + sq u) = (R0 * (1 + sq u)) * R0 := by
        change (R0 * R0) * (1 + sq u) = (R0 * (1 + sq u)) * R0
        rw [mul_assoc R0 R0 (1 + sq u), mul_comm R0 (R0 * (1 + sq u))]
      rw [hF1, hF2]
      exact m152_mul_div_mul_left 1 (mul_ne_zero hR0Ne h1uNe) hR0Ne
    · rw [m152_neg_div, neg_add_cancel]
  exact ⟨hLCL, hDiplex⟩

-- ============================================================================
-- THEOREM 10: N-BIT SWITCH-COMPENSATED R-2R DAC INDUCTION &
--             PROXIMITY-COUPLED PARALLEL BUSBAR TRANSPOSITION CURE
-- ============================================================================
theorem m152_r2r_switch_compensated_thevenin_and_transposed_busbar_cure
    {F : Type u} [OrderedField F] :
    (∀ (R R_sw Vref : F) (bits : Nat → F),
      (0 : F) < R → (0 : F) ≤ R_sw →
      ∀ (N : Nat),
        m152_r2rSectionR R R_sw N = 2 * R + R_sw ∧
        m152_r2rOutR R R_sw N = R + R_sw / 2 ∧
        m152_r2rTheveninV R R_sw Vref bits N = Vref * m152_dacCodeFrac bits N) ∧
    (∀ (L1 L2 M dPhi R_bus : F),
      (0 : F) < L1 → (0 : F) < L2 → (0 : F) ≤ M →
      (0 : F) < L1 * L2 - sq M → (0 : F) < dPhi → (0 : F) < R_bus →
      (∀ (di1 di2 : F),
        L1 * di1 + M * di2 = dPhi →
        M * di1 + L2 * di2 = dPhi →
        (di1 = ((L2 - M) * dPhi) / (L1 * L2 - sq M) ∧
         di2 = ((L1 - M) * dPhi) / (L1 * L2 - sq M) ∧
         (L2 < M → di1 < 0) ∧
         R_bus * (sq di1 + sq di2) =
           R_bus * (sq (di1 + di2) / 2) + R_bus * (sq (di1 - di2) / 2))) ∧
      (let L_sym := (L1 + L2) / 2
       M < L_sym ∧
       ∀ (diA diB : F),
         L_sym * diA + M * diB = dPhi →
         M * diA + L_sym * diB = dPhi →
         (diA = dPhi / (L_sym + M) ∧
          diB = dPhi / (L_sym + M) ∧
          diA = diB ∧
          (0 : F) < diA))) := by
  have hR2R : ∀ (R R_sw Vref : F) (bits : Nat → F),
      (0 : F) < R → (0 : F) ≤ R_sw →
      ∀ (N : Nat),
        m152_r2rSectionR R R_sw N = 2 * R + R_sw ∧
        m152_r2rOutR R R_sw N = R + R_sw / 2 ∧
        m152_r2rTheveninV R R_sw Vref bits N = Vref * m152_dacCodeFrac bits N := by
    intro R R_sw Vref bits hR hRsw
    let R_leg := 2 * R + R_sw
    have hLegPos : (0 : F) < R_leg :=
      add_pos_of_pos_of_nonneg (OrderedField.mul_pos two_pos hR) hRsw
    have hLegNe : R_leg ≠ 0 := ne_of_gt hLegPos
    have hLegHalf : R_leg / 2 = R + R_sw / 2 := by
      dsimp only [R_leg]
      rw [← m152_add_div_same (2 * R) R_sw, m152_mul_div_cancel_left_num R two_ne_zero]
    have hParEq : (R_leg * R_leg) / (R_leg + R_leg) = R + R_sw / 2 := by
      rw [← m152_mul_two R_leg, m152_mul_div_mul_left R_leg hLegNe two_ne_zero]
      exact hLegHalf
    have hTwoHoriz : (R + R_sw / 2) + (R + R_sw / 2) = R_leg := by
      rw [add_add_add_comm R (R_sw / 2) R (R_sw / 2), ← m152_two_mul R, m152_half_add_half R_sw]
    intro N
    induction N with
    | zero =>
        have hSec0 : m152_r2rSectionR R R_sw 0 = R_leg := rfl
        have hOut0 : m152_r2rOutR R R_sw 0 = R + R_sw / 2 := by
          dsimp only [m152_r2rOutR, m152_r2rSectionR]
          exact hParEq
        have hV0 : m152_r2rTheveninV R R_sw Vref bits 0 = Vref * m152_dacCodeFrac bits 0 := by
          dsimp only [m152_r2rTheveninV, m152_dacCodeFrac]
          exact (mul_zero Vref).symm
        exact ⟨hSec0, hOut0, hV0⟩
    | succ k ih =>
        have hSecSucc : m152_r2rSectionR R R_sw (Nat.succ k) = R_leg := by
          dsimp only [m152_r2rSectionR]
          rw [ih.1]
          change (R_leg * R_leg) / (R_leg + R_leg) + (R + R_sw / 2) = R_leg
          rw [hParEq, hTwoHoriz]
        have hOutSucc : m152_r2rOutR R R_sw (Nat.succ k) = R + R_sw / 2 := by
          dsimp only [m152_r2rOutR]
          rw [hSecSucc]
          exact hParEq
        have hVSucc : m152_r2rTheveninV R R_sw Vref bits (Nat.succ k) =
            Vref * m152_dacCodeFrac bits (Nat.succ k) := by
          dsimp only [m152_r2rTheveninV, m152_dacCodeFrac]
          rw [ih.1, ih.2.2]
          change (R_leg * (Vref * m152_dacCodeFrac bits k) + R_leg * (Vref * bits k)) /
              (R_leg + R_leg) = Vref * ((m152_dacCodeFrac bits k + bits k) / 2)
          rw [← mul_add R_leg (Vref * m152_dacCodeFrac bits k) (Vref * bits k)]
          rw [← m152_mul_two R_leg]
          rw [m152_mul_div_mul_left _ hLegNe two_ne_zero]
          rw [← mul_add Vref (m152_dacCodeFrac bits k) (bits k)]
          exact (m152_mul_div_assoc Vref (m152_dacCodeFrac bits k + bits k) 2).symm
        exact ⟨hSecSucc, hOutSucc, hVSucc⟩
  have hBus : ∀ (L1 L2 M dPhi R_bus : F),
      (0 : F) < L1 → (0 : F) < L2 → (0 : F) ≤ M →
      (0 : F) < L1 * L2 - sq M → (0 : F) < dPhi → (0 : F) < R_bus →
      (∀ (di1 di2 : F),
        L1 * di1 + M * di2 = dPhi →
        M * di1 + L2 * di2 = dPhi →
        (di1 = ((L2 - M) * dPhi) / (L1 * L2 - sq M) ∧
         di2 = ((L1 - M) * dPhi) / (L1 * L2 - sq M) ∧
         (L2 < M → di1 < 0) ∧
         R_bus * (sq di1 + sq di2) =
           R_bus * (sq (di1 + di2) / 2) + R_bus * (sq (di1 - di2) / 2))) ∧
      (let L_sym := (L1 + L2) / 2
       M < L_sym ∧
       ∀ (diA diB : F),
         L_sym * diA + M * diB = dPhi →
         M * diA + L_sym * diB = dPhi →
         (diA = dPhi / (L_sym + M) ∧
          diB = dPhi / (L_sym + M) ∧
          diA = diB ∧
          (0 : F) < diA)) := by
    intro L1 L2 M dPhi R_bus hL1 hL2 hM hDetPos hdPhi hRbus
    have hDetNe : L1 * L2 - sq M ≠ 0 := ne_of_gt hDetPos
    have hUntrans : ∀ (di1 di2 : F),
        L1 * di1 + M * di2 = dPhi →
        M * di1 + L2 * di2 = dPhi →
        (di1 = ((L2 - M) * dPhi) / (L1 * L2 - sq M) ∧
         di2 = ((L1 - M) * dPhi) / (L1 * L2 - sq M) ∧
         (L2 < M → di1 < 0) ∧
         R_bus * (sq di1 + sq di2) =
           R_bus * (sq (di1 + di2) / 2) + R_bus * (sq (di1 - di2) / 2)) := by
      intro di1 di2 hEq1 hEq2
      have hElim1 : (L1 * L2 - sq M) * di1 = (L2 - M) * dPhi := by
        calc
          (L1 * L2 - sq M) * di1
            = (L2 * (L1 * di1) + L2 * (M * di2)) - (M * (M * di1) + M * (L2 * di2)) := by
                rw [sub_mul, mul_comm L1 L2, mul_assoc L2 L1 di1]
                dsimp only [sq]
                rw [mul_assoc M M di1]
                have hSame : L2 * (M * di2) = M * (L2 * di2) := by
                  rw [← mul_assoc L2 M di2, mul_comm L2 M, mul_assoc M L2 di2]
                rw [hSame, add_comm (L2 * (L1 * di1)) (M * (L2 * di2))]
                rw [add_comm (M * (M * di1)) (M * (L2 * di2))]
                exact (m152_add_sub_add_left (M * (L2 * di2)) (L2 * (L1 * di1)) (M * (M * di1))).symm
          _ = L2 * dPhi - M * dPhi := by
                rw [← mul_add L2 (L1 * di1) (M * di2), ← mul_add M (M * di1) (L2 * di2), hEq1, hEq2]
          _ = (L2 - M) * dPhi := (sub_mul L2 M dPhi).symm
      have hElim2 : (L1 * L2 - sq M) * di2 = (L1 - M) * dPhi := by
        calc
          (L1 * L2 - sq M) * di2
            = (L1 * (M * di1) + L1 * (L2 * di2)) - (M * (L1 * di1) + M * (M * di2)) := by
                rw [sub_mul, mul_assoc L1 L2 di2]
                dsimp only [sq]
                rw [mul_assoc M M di2]
                have hSame : L1 * (M * di1) = M * (L1 * di1) := by
                  rw [← mul_assoc L1 M di1, mul_comm L1 M, mul_assoc M L1 di1]
                rw [hSame]
                exact (m152_add_sub_add_left (M * (L1 * di1)) (L1 * (L2 * di2)) (M * (M * di2))).symm
          _ = L1 * dPhi - M * dPhi := by
                rw [← mul_add L1 (M * di1) (L2 * di2), ← mul_add M (L1 * di1) (M * di2), hEq2, hEq1]
          _ = (L1 - M) * dPhi := (sub_mul L1 M dPhi).symm
      have hdi1 : di1 = ((L2 - M) * dPhi) / (L1 * L2 - sq M) :=
        (eq_div_iff_mul_eq hDetNe).mpr hElim1
      have hdi2 : di2 = ((L1 - M) * dPhi) / (L1 * L2 - sq M) :=
        (eq_div_iff_mul_eq hDetNe).mpr hElim2
      have hRev : L2 < M → di1 < 0 := by
        intro hL2ltM
        have hML2Pos : (0 : F) < M - L2 := sub_pos_of_lt hL2ltM
        have hNegPos : (0 : F) < -di1 := by
          have hNegEq : -di1 = ((M - L2) * dPhi) / (L1 * L2 - sq M) := by
            rw [hdi1, ← m152_neg_div, ← neg_mul, neg_sub]
          rw [hNegEq]
          exact div_pos (OrderedField.mul_pos hML2Pos hdPhi) hDetPos
        have hStep := OrderedField.add_lt_add_left hNegPos di1
        rw [add_zero, add_neg_cancel] at hStep
        exact hStep
      have hEddy : R_bus * (sq di1 + sq di2) =
          R_bus * (sq (di1 + di2) / 2) + R_bus * (sq (di1 - di2) / 2) := by
        rw [← mul_add R_bus (sq (di1 + di2) / 2) (sq (di1 - di2) / 2), m152_add_div_same]
        apply congrArg (fun t => R_bus * t)
        apply (eq_div_iff_mul_eq two_ne_zero).mpr
        have hLag := m152_lagrange_two_squares (1 : F) 1 di1 di2
        rw [one_mul, one_mul, one_mul, one_mul, one_mul, one_mul] at hLag
        exact hLag
      exact ⟨hdi1, hdi2, hRev, hEddy⟩
    let L_sym := (L1 + L2) / 2
    have hLsymPos : (0 : F) < L_sym := div_pos (add_pos hL1 hL2) two_pos
    have hLsymAddMPos : (0 : F) < L_sym + M := add_pos_of_pos_of_nonneg hLsymPos hM
    have hLsymAddMNe : L_sym + M ≠ 0 := ne_of_gt hLsymAddMPos
    have hAmGmDiff : sq L_sym - sq M = sq (L1 - L2) / 4 + (L1 * L2 - sq M) := by
      dsimp only [L_sym]
      rw [m152_sq_div (L1 + L2) two_ne_zero, m152_sq_two]
      have hSqSum : sq (L1 + L2) = sq (L1 - L2) + 4 * (L1 * L2) := by
        apply add_right_cancel (c := -(sq (L1 - L2)))
        rw [← sub_eq_add_neg, ← sub_eq_add_neg, add_comm (sq (L1 - L2)) (4 * (L1 * L2)), add_sub_cancel]
        dsimp only [sq]
        rw [add_mul, mul_add, mul_add, mul_comm L2 L1]
        rw [sub_mul, mul_sub, mul_sub, mul_comm L2 L1]
        rw [sub_eq_add_neg (L1 * L1 - L1 * L2) (L1 * L2 - L2 * L2), neg_sub]
        rw [add_assoc (L1 * L1) (L1 * L2) (L1 * L2 + L2 * L2)]
        rw [← add_assoc (L1 * L2) (L1 * L2) (L2 * L2), add_comm (L1 * L2 + L1 * L2) (L2 * L2)]
        rw [← add_assoc (L1 * L1) (L2 * L2) (L1 * L2 + L1 * L2)]
        rw [sub_eq_add_neg (L1 * L1) (L1 * L2), sub_eq_add_neg (L2 * L2) (L1 * L2)]
        rw [add_add_add_comm (L1 * L1) (-(L1 * L2)) (L2 * L2) (-(L1 * L2))]
        rw [m152_add_sub_add_left (L1 * L1 + L2 * L2) (L1 * L2 + L1 * L2) (-(L1 * L2) + -(L1 * L2))]
        rw [← neg_add, sub_eq_add_neg, neg_neg]
        show (L1 * L2 + L1 * L2) + (L1 * L2 + L1 * L2) = ((1 + 1) + (1 + 1)) * (L1 * L2)
        rw [add_mul, add_mul, one_mul]
      rw [hSqSum, ← m152_add_div_same (sq (L1 - L2)) (4 * (L1 * L2))]
      rw [m152_mul_div_cancel_left_num (L1 * L2) m152_four_ne_zero]
      rw [sub_eq_add_neg (sq (L1 - L2) / 4 + L1 * L2) (sq M), add_assoc, ← sub_eq_add_neg (L1 * L2) (sq M)]
    have hDiffSqPos : (0 : F) < sq L_sym - sq M := by
      rw [hAmGmDiff]
      have hFirstNN : (0 : F) ≤ sq (L1 - L2) / 4 := by
        rw [div_eq_mul_inv]
        exact mul_nonneg (sq_nonneg (L1 - L2)) (le_of_lt (inv_pos four_pos))
      exact add_pos_of_nonneg_of_pos hFirstNN hDetPos
    have hFactSq : sq L_sym - sq M = (L_sym - M) * (L_sym + M) := by
      dsimp only [sq]
      rw [sub_mul, mul_add, mul_add, mul_comm M L_sym]
      rw [sub_eq_add_neg (L_sym * L_sym + L_sym * M) (L_sym * M + M * M), neg_add]
      rw [add_assoc (L_sym * L_sym) (L_sym * M) (-(L_sym * M) + -(M * M))]
      rw [← add_assoc (L_sym * M) (-(L_sym * M)) (-(M * M)), add_neg_cancel, zero_add]
      rw [← sub_eq_add_neg]
    have hLsymSubMPos : (0 : F) < L_sym - M := by
      rw [hFactSq] at hDiffSqPos
      have hMulInv := OrderedField.mul_pos hDiffSqPos (inv_pos hLsymAddMPos)
      rw [← div_eq_mul_inv, mul_div_cancel_right (L_sym - M) hLsymAddMNe] at hMulInv
      exact hMulInv
    have hMltLsym : M < L_sym := lt_of_sub_pos hLsymSubMPos
    have hLsymSubMNe : L_sym - M ≠ 0 := ne_of_gt hLsymSubMPos
    have hTransSolve : ∀ (diA diB : F),
        L_sym * diA + M * diB = dPhi →
        M * diA + L_sym * diB = dPhi →
        (diA = dPhi / (L_sym + M) ∧
         diB = dPhi / (L_sym + M) ∧
         diA = diB ∧
         (0 : F) < diA) := by
      intro diA diB hA hB
      have hSubEq : (L_sym - M) * (diA - diB) = 0 := by
        have h0 : (L_sym * diA + M * diB) - (M * diA + L_sym * diB) = 0 := by
          rw [hA, hB, sub_self]
        have hExpand : (L_sym * diA + M * diB) - (M * diA + L_sym * diB) =
            (L_sym - M) * (diA - diB) := by
          rw [add_comm (M * diA) (L_sym * diB)]
          rw [← sub_add_sub_comm (L_sym * diA) (L_sym * diB) (M * diB) (M * diA)]
          rw [← mul_sub L_sym diA diB, ← mul_sub M diB diA]
          rw [← neg_sub diA diB, mul_neg, ← sub_eq_add_neg, ← sub_mul]
        rw [← hExpand]
        exact h0
      have hDiffAB0 : diA - diB = 0 := by
        apply eq_of_mul_right_cancel hLsymSubMNe
        rw [zero_mul, mul_comm (diA - diB) (L_sym - M), hSubEq]
      have hEqAB : diA = diB := sub_eq_zero_iff.mp hDiffAB0
      have hdiA : diA = dPhi / (L_sym + M) := by
        apply (eq_div_iff_mul_eq hLsymAddMNe).mpr
        rw [add_mul, hEqAB]
        rw [hEqAB] at hA
        exact hA
      have hdiB : diB = dPhi / (L_sym + M) := by
        rw [← hEqAB]
        exact hdiA
      have hdiAPos : (0 : F) < diA := by
        rw [hdiA]
        exact div_pos hdPhi hLsymAddMPos
      exact ⟨hdiA, hdiB, hEqAB, hdiAPos⟩
    exact ⟨hUntrans, hMltLsym, hTransSolve⟩
  exact ⟨hR2R, hBus⟩

-- ============================================================================
-- THEOREM 11: END-TO-END 4-REALM SENSOR-TO-DAC-TO-BUSBAR-TO-LOAD PIPELINE
-- ============================================================================
theorem m152_end_to_end_metrology_dac_busbar_power_pipeline_conservation
    {F : Type u} [OrderedField F]
    (stages : Nat → m152_GL2 F) (K N : Nat) (bits : Nat → F)
    {R1 R2 R3 Rx R R_sw Vref R_bus R0 : F} (X : F)
    (hDet : ∀ (k : Nat), m152_det2 (stages k) ≠ 0)
    (hV1 : m152_AllStagesValid stages K R1)
    (hV2 : m152_AllStagesValid stages K R2)
    (hV3 : m152_AllStagesValid stages K R3)
    (hVx : m152_AllStagesValid stages K Rx)
    (h12 : R1 ≠ R2) (h13 : R1 ≠ R3) (h23 : R2 ≠ R3)
    (hR : (0 : F) < R) (hRsw : (0 : F) ≤ R_sw)
    (hRbus : (0 : F) < R_bus) (hR0 : (0 : F) < R0) :
    let V1 := m152_cascadeEval stages K R1
    let V2 := m152_cascadeEval stages K R2
    let V3 := m152_cascadeEval stages K R3
    let Vx := m152_cascadeEval stages K Rx
    let R_dac := m152_r2rOutR R R_sw N
    let V_th := m152_r2rTheveninV R R_sw Vref bits N
    m152_blindRecoverRx R1 R2 R3 V1 V2 V3 Vx = Rx ∧
    R_dac = R + R_sw / 2 ∧
    V_th = Vref * m152_dacCodeFrac bits N ∧
    (∀ (I_load I_A I_B V_bus_drop V_load : F),
      I_load = I_A + I_B →
      V_bus_drop = R_bus * I_A →
      V_bus_drop = R_bus * I_B →
      V_load = R0 * I_load →
      V_th = R_dac * I_load + V_bus_drop + V_load →
      let P_pass := (R0 * sq I_load) * (sq X / (sq R0 + sq X))
      let P_dump := (R0 * sq I_load) * (sq R0 / (sq R0 + sq X))
      I_A = I_load / 2 ∧
      I_B = I_load / 2 ∧
      I_load = V_th / (R_dac + R_bus / 2 + R0) ∧
      P_pass + P_dump = R0 * sq I_load ∧
      V_th * I_load =
        R_dac * sq I_load + (R_bus * sq I_A + R_bus * sq I_B) + (P_pass + P_dump)) := by
  have hRec := (m152_blind_rtd_exact_recovery_through_gl2_cascade
    stages K Rx hDet hV1 hV2 hV3 hVx h12 h13 h23).2
  have hDAC := (m152_r2r_switch_compensated_thevenin_and_transposed_busbar_cure).1
    R R_sw Vref bits hR hRsw N
  have hRbusNe : R_bus ≠ 0 := ne_of_gt hRbus
  have hRdacPos : (0 : F) < m152_r2rOutR R R_sw N := by
    rw [hDAC.2.1]
    have hHalfNN : (0 : F) ≤ R_sw / 2 := by
      rw [div_eq_mul_inv]
      exact mul_nonneg hRsw (le_of_lt (inv_pos two_pos))
    exact add_pos_of_pos_of_nonneg hR hHalfNN
  have hLoopRPos : (0 : F) < m152_r2rOutR R R_sw N + R_bus / 2 + R0 :=
    add_pos (add_pos hRdacPos (div_pos hRbus two_pos)) hR0
  have hLoopRNe : m152_r2rOutR R R_sw N + R_bus / 2 + R0 ≠ 0 := ne_of_gt hLoopRPos
  have hSqDenPos : (0 : F) < sq R0 + sq X :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (ne_of_gt hR0)) (sq_nonneg X)
  have hSqDenNe : sq R0 + sq X ≠ 0 := ne_of_gt hSqDenPos
  have hPipe : ∀ (I_load I_A I_B V_bus_drop V_load : F),
      I_load = I_A + I_B →
      V_bus_drop = R_bus * I_A →
      V_bus_drop = R_bus * I_B →
      V_load = R0 * I_load →
      m152_r2rTheveninV R R_sw Vref bits N =
        m152_r2rOutR R R_sw N * I_load + V_bus_drop + V_load →
      let P_pass := (R0 * sq I_load) * (sq X / (sq R0 + sq X))
      let P_dump := (R0 * sq I_load) * (sq R0 / (sq R0 + sq X))
      I_A = I_load / 2 ∧
      I_B = I_load / 2 ∧
      I_load = m152_r2rTheveninV R R_sw Vref bits N /
        (m152_r2rOutR R R_sw N + R_bus / 2 + R0) ∧
      P_pass + P_dump = R0 * sq I_load ∧
      m152_r2rTheveninV R R_sw Vref bits N * I_load =
        m152_r2rOutR R R_sw N * sq I_load +
        (R_bus * sq I_A + R_bus * sq I_B) +
        (P_pass + P_dump) := by
    intro I_load I_A I_B V_bus_drop V_load hKCL hVA hVB hVL hKVL
    have hAB : I_A = I_B := by
      apply eq_of_mul_right_cancel hRbusNe
      rw [mul_comm I_A R_bus, mul_comm I_B R_bus, ← hVA, ← hVB]
    have hIA : I_A = I_load / 2 := by
      apply (eq_div_iff_mul_eq two_ne_zero).mpr
      rw [m152_two_mul, hKCL, hAB]
    have hIB : I_B = I_load / 2 := by
      rw [← hAB]
      exact hIA
    have hVdrop : V_bus_drop = (R_bus / 2) * I_load := by
      rw [hVA, hIA, m152_mul_div_assoc, ← m152_div_mul_assoc]
    have hKVL_fact : m152_r2rTheveninV R R_sw Vref bits N =
        (m152_r2rOutR R R_sw N + R_bus / 2 + R0) * I_load := by
      rw [hKVL, hVdrop, hVL, ← add_mul, ← add_mul]
    have hIload : I_load = m152_r2rTheveninV R R_sw Vref bits N /
        (m152_r2rOutR R R_sw N + R_bus / 2 + R0) :=
      (eq_div_iff_mul_eq hLoopRNe).mpr hKVL_fact.symm
    have hPart : (R0 * sq I_load) * (sq X / (sq R0 + sq X)) +
        (R0 * sq I_load) * (sq R0 / (sq R0 + sq X)) = R0 * sq I_load := by
      rw [← mul_add, m152_add_div_same, add_comm (sq X) (sq R0), m152_div_self hSqDenNe, mul_one]
    have hBusPwr : R_bus * sq I_A + R_bus * sq I_B = (R_bus / 2) * sq I_load := by
      rw [hIA, hIB, ← m152_two_mul (R_bus * sq (I_load / 2))]
      rw [m152_sq_div I_load two_ne_zero, m152_sq_two]
      calc
        (2 : F) * (R_bus * (sq I_load / 4))
          = ((2 * R_bus) * sq I_load) / (2 * 2) := by
              rw [← mul_assoc 2 R_bus (sq I_load / 4), m152_mul_div_assoc (2 * R_bus) (sq I_load) 4, m152_two_mul_two]
        _ = (2 * (R_bus * sq I_load)) / (2 * 2) := by rw [mul_assoc 2 R_bus (sq I_load)]
        _ = (R_bus * sq I_load) / 2 := m152_mul_div_mul_left _ two_ne_zero two_ne_zero
        _ = (R_bus / 2) * sq I_load := (m152_div_mul_assoc R_bus 2 (sq I_load)).symm
    have hGlobalPwr : m152_r2rTheveninV R R_sw Vref bits N * I_load =
        m152_r2rOutR R R_sw N * sq I_load +
        (R_bus * sq I_A + R_bus * sq I_B) +
        ((R0 * sq I_load) * (sq X / (sq R0 + sq X)) +
         (R0 * sq I_load) * (sq R0 / (sq R0 + sq X))) := by
      rw [hPart, hBusPwr, hKVL_fact]
      dsimp only [sq]
      rw [mul_assoc (m152_r2rOutR R R_sw N + R_bus / 2 + R0) I_load I_load]
      rw [add_mul (m152_r2rOutR R R_sw N + R_bus / 2) R0 (I_load * I_load)]
      rw [add_mul (m152_r2rOutR R R_sw N) (R_bus / 2) (I_load * I_load)]
    exact ⟨hIA, hIB, hIload, hPart, hGlobalPwr⟩
  exact ⟨hRec, hDAC.2.1, hDAC.2.2, hPipe⟩

-- ============================================================================
-- THEOREM 12: WAVE-11 SIXTEEN-REALM GRAND RATIONAL MASTER WITNESS (PACK 42)
-- ============================================================================
theorem m152_wave11_sixteen_realm_grand_rational_master_witness
    {F : Type u} [OrderedField F] :
    let n5 := m152_natF 5
    let n10 := m152_natF 10
    let n100 := sq n10
    let R1 := n100
    let R2 := 2 * n100
    let R3 := 4 * n100
    let Rx := m152_natF 11 * sq n5
    let stages : Nat → m152_GL2 F
      | 0 => m152_tStageMatrix n10 (n10 * n100) n10
      | Nat.succ _ => { a := 2, b := n5, c := 0, d := 1 }
    let V1 := m152_cascadeEval stages 2 R1
    let V2 := m152_cascadeEval stages 2 R2
    let V3 := m152_cascadeEval stages 2 R3
    let Vx := m152_cascadeEval stages 2 Rx
    let R_dac := m152_natF 9 * n100 + n5 * n10
    let L1 := m152_natF 8 * n10
    let L2 := 4 * n10
    let M_bus := m152_natF 6 * m152_natF 8
    m152_blindRecoverRx R1 R2 R3 V1 V2 V3 Vx = Rx ∧
    m152_r2rOutR R_dac n100 3 = n10 * n100 ∧
    L2 < M_bus ∧
    (0 : F) < L1 * L2 - sq M_bus ∧
    M_bus < (L1 + L2) / 2 ∧
    m152_wrapRingCycle (1 : F) ({ x1 := 4, x2 := 0, x3 := 0, x4 := 0 } : m152_FourBank F) =
      { x1 := 1, x2 := 1, x3 := 1, x4 := 1 } ∧
    m152_openChainCycle (1 : F) ({ x1 := 4, x2 := 0, x3 := 0, x4 := 0 } : m152_FourBank F) =
      { x1 := 2, x2 := 1, x3 := 1, x4 := 0 } ∧
    m152_diplexerYIn (n10 * n100) 1 = (1 / (n10 * n100), 0) := by
  let n5 : F := m152_natF 5
  let n10 : F := m152_natF 10
  let n100 : F := sq n10
  have hn5Pos : (0 : F) < n5 := m152_natF_succ_pos 4
  have hn10Pos : (0 : F) < n10 := m152_natF_succ_pos 9
  have hn100Pos : (0 : F) < n100 := OrderedField.mul_pos hn10Pos hn10Pos
  have hn1000Pos : (0 : F) < n10 * n100 := OrderedField.mul_pos hn10Pos hn100Pos
  have h1Ne0 : (1 : F) ≠ 0 := ne_of_gt OrderedField.zero_lt_one
  let R1 : F := n100
  let R2 : F := 2 * n100
  let R3 : F := 4 * n100
  let Rx : F := m152_natF 11 * sq n5
  have hRxPos : (0 : F) < Rx :=
    OrderedField.mul_pos (m152_natF_succ_pos 10) (OrderedField.mul_pos hn5Pos hn5Pos)
  have hR1ltR2 : R1 < R2 := by
    apply lt_of_sub_pos
    dsimp only [R1, R2]
    rw [m152_two_mul, add_sub_cancel]
    exact hn100Pos
  have hR2ltR3 : R2 < R3 := by
    apply lt_of_sub_pos
    dsimp only [R2, R3]
    show (2 + 2) * n100 - 2 * n100 > 0
    rw [add_mul, add_sub_cancel]
    exact OrderedField.mul_pos two_pos hn100Pos
  have hR1ltR3 : R1 < R3 := OrderedField.lt_trans hR1ltR2 hR2ltR3
  have h12 : R1 ≠ R2 := fun h => (ne_of_gt hR1ltR2) h.symm
  have h13 : R1 ≠ R3 := fun h => (ne_of_gt hR1ltR3) h.symm
  have h23 : R2 ≠ R3 := fun h => (ne_of_gt hR2ltR3) h.symm
  let stages : Nat → m152_GL2 F
    | 0 => m152_tStageMatrix n10 (n10 * n100) n10
    | Nat.succ _ => { a := 2, b := n5, c := 0, d := 1 }
  have hDetAll : ∀ (k : Nat), m152_det2 (stages k) ≠ 0 := by
    intro k
    cases k with
    | zero =>
        dsimp only [stages]
        rw [m152_det2_tStage]
        exact ne_of_gt (sq_pos_of_ne_zero (ne_of_gt hn1000Pos))
    | succ _ =>
        dsimp only [stages, m152_det2, m139_mobiusDet]
        rw [mul_one, mul_zero, sub_zero]
        exact two_ne_zero
  have hValid2 : ∀ (x : F), (0 : F) < x → m152_AllStagesValid stages 2 x := by
    intro x hxPos
    dsimp only [m152_AllStagesValid, m152_cascadeEval, stages, m152_tStageMatrix]
    have hS0Den : (1 : F) * x + (n10 * n100 + n10) ≠ 0 := by
      rw [one_mul]
      exact ne_of_gt (add_pos hxPos (add_pos hn1000Pos hn10Pos))
    have hS1Den : (0 : F) * m152_mobius (m152_tStageMatrix n10 (n10 * n100) n10) x + 1 ≠ 0 := by
      rw [zero_mul, zero_add]
      exact h1Ne0
    exact ⟨⟨True.intro, hS0Den⟩, hS1Den⟩
  have hBlind := (m152_blind_rtd_exact_recovery_through_gl2_cascade
    stages 2 Rx hDetAll
    (hValid2 R1 hn100Pos)
    (hValid2 R2 (OrderedField.mul_pos two_pos hn100Pos))
    (hValid2 R3 (OrderedField.mul_pos four_pos hn100Pos))
    (hValid2 Rx hRxPos)
    h12 h13 h23).2
  let R_dac : F := m152_natF 9 * n100 + n5 * n10
  have hRdacPos : (0 : F) < R_dac :=
    add_pos (OrderedField.mul_pos (m152_natF_succ_pos 8) hn100Pos)
            (OrderedField.mul_pos hn5Pos hn10Pos)
  have hTwoN5 : (2 : F) * n5 = n10 := by
    dsimp only [n5, n10, m152_natF]
    rw [m152_two_mul, zero_add]
    repeat rw [← add_assoc]
  have hOutDAC : m152_r2rOutR R_dac n100 3 = n10 * n100 := by
    have hR := ((m152_r2r_switch_compensated_thevenin_and_transposed_busbar_cure).1
      R_dac n100 1 (fun _ => 0) hRdacPos (le_of_lt hn100Pos) 3).2.1
    rw [hR]
    dsimp only [R_dac, n100, sq]
    have hHalf100 : (n10 * n10) / 2 = n5 * n10 := by
      rw [← hTwoN5, mul_assoc 2 n5 (2 * n5), m152_mul_div_cancel_left_num _ two_ne_zero, hTwoN5]
    rw [hHalf100, add_assoc (m152_natF 9 * (n10 * n10)) (n5 * n10) (n5 * n10)]
    rw [← m152_two_mul (n5 * n10), ← mul_assoc 2 n5 n10, hTwoN5]
    calc
      m152_natF 9 * (n10 * n10) + n10 * n10
        = m152_natF 9 * (n10 * n10) + 1 * (n10 * n10) := by rw [one_mul]
      _ = (m152_natF 9 + 1) * (n10 * n10) := (add_mul (m152_natF 9) 1 (n10 * n10)).symm
      _ = n10 * (n10 * n10) := rfl
  let L1 : F := m152_natF 8 * n10
  let L2 : F := 4 * n10
  let M_bus : F := m152_natF 6 * m152_natF 8
  have hL1Pos : (0 : F) < L1 := OrderedField.mul_pos (m152_natF_succ_pos 7) hn10Pos
  have hL2Pos : (0 : F) < L2 := OrderedField.mul_pos four_pos hn10Pos
  have hMPos : (0 : F) < M_bus :=
    OrderedField.mul_pos (m152_natF_succ_pos 5) (m152_natF_succ_pos 7)
  have h40eq : L2 = m152_natF 5 * m152_natF 8 := by
    dsimp only [L2]
    rw [← hTwoN5, ← mul_assoc 4 2 n5, mul_comm (4 * 2) n5]
    have h42 : (4 : F) * 2 = m152_natF 8 := by
      dsimp only [m152_natF]
      rw [m152_mul_two 4, zero_add]
      show ((1 + 1) + (1 + 1)) + ((1 + 1) + (1 + 1)) =
        (((((((1 + 1) + 1) + 1) + 1) + 1) + 1) + 1)
      repeat rw [← add_assoc]
    rw [h42]
  have hL2ltM : L2 < M_bus := by
    apply lt_of_sub_pos
    rw [h40eq]
    dsimp only [M_bus]
    have h65 : (m152_natF 6 : F) = m152_natF 5 + 1 := rfl
    rw [h65, add_mul, one_mul, add_comm (m152_natF 5 * m152_natF 8) (m152_natF 8), add_sub_cancel]
    exact m152_natF_succ_pos 7
  have hBusDetPos : (0 : F) < L1 * L2 - sq M_bus := by
    have hL1eq : L1 = m152_natF 10 * m152_natF 8 := mul_comm (m152_natF 8) n10
    rw [hL1eq, h40eq]
    dsimp only [M_bus, sq]
    have hProd1 : ((m152_natF 10 : F) * m152_natF 8) * (m152_natF 5 * m152_natF 8) =
        (m152_natF 10 * m152_natF 5) * sq (m152_natF 8) :=
      mul_mul_mul_comm (m152_natF 10) (m152_natF 8) (m152_natF 5) (m152_natF 8)
    have hProd2 : ((m152_natF 6 : F) * m152_natF 8) * (m152_natF 6 * m152_natF 8) =
        sq (m152_natF 6) * sq (m152_natF 8) :=
      mul_mul_mul_comm (m152_natF 6) (m152_natF 8) (m152_natF 6) (m152_natF 8)
    rw [hProd1, hProd2, ← sub_mul]
    have h50_36 : (m152_natF 10 : F) * m152_natF 5 - sq (m152_natF 6) =
        m152_natF 10 + 4 := by
      have h10_64 : (m152_natF 10 : F) = m152_natF 6 + 4 := by
        dsimp only [m152_natF]
        show (((((((((0 + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 =
          ((((((0 + 1) + 1) + 1) + 1) + 1) + 1) + ((1 + 1) + (1 + 1))
        repeat rw [← add_assoc]
      have hSq6 : sq (m152_natF 6 : F) = m152_natF 6 * m152_natF 5 + m152_natF 6 := by
        calc
          sq (m152_natF 6 : F) = (m152_natF 6 : F) * (m152_natF 5 + 1) := rfl
          _ = m152_natF 6 * m152_natF 5 + m152_natF 6 * 1 := mul_add (m152_natF 6) (m152_natF 5) 1
          _ = m152_natF 6 * m152_natF 5 + m152_natF 6 := by rw [mul_one]
      have h10_5 : (m152_natF 10 : F) * m152_natF 5 = m152_natF 6 * m152_natF 5 + 4 * m152_natF 5 := by
        calc
          (m152_natF 10 : F) * m152_natF 5 = (m152_natF 6 + 4) * m152_natF 5 := by rw [h10_64]
          _ = m152_natF 6 * m152_natF 5 + 4 * m152_natF 5 := add_mul (m152_natF 6) 4 (m152_natF 5)
      have h45 : (4 : F) * m152_natF 5 = (m152_natF 10 + 4) + m152_natF 6 := by
        calc
          (4 : F) * m152_natF 5 = (2 * 2) * n5 := by rw [m152_two_mul_two]
          _ = 2 * n10 := by rw [mul_assoc 2 2 n5, hTwoN5]
          _ = m152_natF 10 + (m152_natF 6 + 4) := by
                rw [m152_two_mul n10]
                exact congrArg (fun t => m152_natF 10 + t) h10_64
          _ = (m152_natF 10 + 4) + m152_natF 6 := by
                rw [add_comm (m152_natF 6) 4, ← add_assoc (m152_natF 10) 4 (m152_natF 6)]
      rw [h10_5, hSq6, m152_add_sub_add_left, h45]
      exact add_sub_cancel (m152_natF 10 + 4) (m152_natF 6)
    rw [h50_36]
    exact OrderedField.mul_pos
      (add_pos hn10Pos four_pos)
      (sq_pos_of_ne_zero (ne_of_gt (m152_natF_succ_pos 7)))
  have hMltSym : M_bus < (L1 + L2) / 2 :=
    ((m152_r2r_switch_compensated_thevenin_and_transposed_busbar_cure (F := F)).2
      L1 L2 M_bus (1 : F) (1 : F) hL1Pos hL2Pos (le_of_lt hMPos) hBusDetPos
      OrderedField.zero_lt_one OrderedField.zero_lt_one).2.1
  have hRing4000 : m152_wrapRingCycle 1 ({ x1 := 4, x2 := 0, x3 := 0, x4 := 0 } : m152_FourBank F) =
      { x1 := 1, x2 := 1, x3 := 1, x4 := 1 } := by
    have hR := (m152_universal_four_node_ring_one_cycle_deadbeat
      ({ x1 := 4, x2 := 0, x3 := 0, x4 := 0 } : m152_FourBank F) OrderedField.zero_lt_one).1
    have hM : m152_fourMean ({ x1 := 4, x2 := 0, x3 := 0, x4 := 0 } : m152_FourBank F) = 1 := by
      dsimp only [m152_fourMean]
      rw [add_zero, add_zero, add_zero]
      exact m152_div_self m152_four_ne_zero
    rw [hM] at hR
    exact hR
  have hOpen4000 : m152_openChainCycle (1 : F) ({ x1 := 4, x2 := 0, x3 := 0, x4 := 0 } : m152_FourBank F) =
      { x1 := 2, x2 := 1, x3 := 1, x4 := 0 } := by
    have hAvg1 : ∀ (a b : F), m152_projPair (1 : F) 1 1 a b = ((a + b) / 2, (a + b) / 2) := by
      intro a b
      dsimp only [m152_projPair, m152_projMean]
      rw [one_mul, one_mul, one_mul, one_mul]
      rfl
    dsimp only [m152_openChainCycle, m152_ringPhase1]
    rw [hAvg1 4 0, hAvg1 0 0]
    dsimp only
    have h40_2 : ((4 : F) + 0) / 2 = 2 := by
      rw [add_zero, ← m152_two_mul_two]
      exact m152_mul_div_cancel_left_num 2 two_ne_zero
    have h00_0 : ((0 : F) + 0) / 2 = 0 := by
      rw [add_zero, m152_zero_div]
    rw [h40_2, h00_0, hAvg1 2 0]
    dsimp only
    have h20_1 : ((2 : F) + 0) / 2 = 1 := by
      rw [add_zero]
      exact m152_div_self two_ne_zero
    rw [h20_1]
  have hDip := (m152_cascaded_boucherot_gyrator_and_absorptive_notch_fault_firewall
    h1Ne0 hn1000Pos).2 1 h1Ne0
  exact ⟨hBlind, hOutDAC, hL2ltM, hBusDetPos, hMltSym, hRing4000, hOpen4000, hDip⟩


/-- **Lemma W2-S06.3 (`m152_gf5_walsh_hadamard_parseval_and_ntt_ripple_null`)**:
    Lifts `M145`'s 4-node Walsh–Hadamard Parseval energy identity to `GF5` and fuses it
    with `M186`'s primitive 4th-root-of-unity (`GF5.z2`) ripple extinction `1 + 2 + 4 + 3 = 0`. -/
theorem m152_gf5_walsh_hadamard_parseval_and_ntt_ripple_null (v1 v2 v3 v4 : GF5) :
    let s0 := (v1 + v2) + (v3 + v4)
    let s1 := (v1 - v2) + (v3 - v4)
    let s2 := (v1 + v2) - (v3 + v4)
    let s3 := (v1 - v2) - (v3 - v4)
    (GF5.z4 * ((v1 * v1 + v2 * v2) + (v3 * v3 + v4 * v4)) =
      (s0 * s0 + s1 * s1) + (s2 * s2 + s3 * s3)) ∧
    (GF5.z1 + GF5.z2 + GF5.z2 * GF5.z2 + (GF5.z2 * GF5.z2) * GF5.z2 = GF5.z0) := by
  refine ⟨?_, rfl⟩
  cases v1 <;> cases v2 <;> cases v3 <;> cases v4 <;> rfl

/-- **Lemma W2-S06.5 (`m152_m136_m145_unified_braid_deadbeat_bridge`)**:
    Unites `W06a`'s `M136` charge conservation, `W06`'s `M145` Walsh–Hadamard ring
    deadbeat collapse, and `W06`'s `M152` `GL(2, F)` Möbius determinant multiplicativity
    (via `M139`'s deduplicated `m139_mobiusDet`). -/
theorem m152_m136_m145_unified_braid_deadbeat_bridge
    {F : Type u} [OrderedField F]
    (C4 : F) (hC4 : (0 : F) < C4) (s4 : m145_Cap4State F)
    (M1 M2 : m152_GL2 F) :
    (cap3TotalQ ⟨C4, C4, C4⟩ (share12 ⟨C4, C4, C4⟩ ⟨s4.v1, s4.v2, s4.v3⟩) =
      cap3TotalQ ⟨C4, C4, C4⟩ ⟨s4.v1, s4.v2, s4.v3⟩) ∧
    ((m145_ringCycle s4).v1 = m145_equilMean s4 ∧
      m145_quadrupoleMode (m145_ringCycle s4) = 0) ∧
    (m152_det2 (m152_mul2 M1 M2) = m152_det2 M1 * m152_det2 M2) := by
  have h136 := (m136_emergent_pairwise_global_charge_and_joule_heat
    ⟨C4, C4, C4⟩ ⟨s4.v1, s4.v2, s4.v3⟩ hC4 hC4 hC4).1
  have h145d := m145_wrap_around_ring_exact_one_cycle_deadbeat_collapse C4 s4
  have h152 := (m152_gl2_mobius_composition_and_determinant_multiplicativity M1 M2).1
  exact ⟨h136, ⟨h145d.1, h145d.2.2.2.2.1⟩, h152⟩

/-- **Theorem W1-A4 (`m152_sibling_m145_to_m151_composition_bridge`)**:
    Directly composes verified sibling theorems from every module `M145` through `M151`
    in a single zero-axiom cross-domain conjunction over any `OrderedField F`:
    - `M145`: `m145_wrap_around_ring_exact_one_cycle_deadbeat_collapse`
    - `M146`: `m146_lumped_pi_arm_boucherot_quarter_wave_inverter`
    - `M147`: `m147_phasor_div_mul_identity`
    - `M148`: `m148_raw_kcl_ladder_stage_equilibrium`
    - `M149`: `m149_boost_steady_state_voltage_current_and_emergent_power_balance`
    - `M150`: `m150_emergent_two_node_kirchhoff_steady_state`
    - `M151`: `m151_two_branch_magnetic_energy_strict_pos_def`. -/
theorem m152_sibling_m145_to_m151_composition_bridge
    {F : Type u} [OrderedField F]
    -- M145
    (C4 : F) (s4 : m145_Cap4State F)
    -- M146
    {Z_arm R_B : F} {VA VB ICA IL ICB IAB IBA : m146_Phasor F}
    (hZ : Z_arm ≠ 0) (hRB : R_B ≠ 0)
    (hICA : ICA = m146_pDiv (m146_pJ VA) Z_arm)
    (hICB : ICB = m146_pDiv (m146_pJ VB) Z_arm)
    (hIL : m146_pScale Z_arm (m146_pJ IL) = m146_pSub VA VB)
    (hKCL_A : IAB = m146_pAdd ICA IL)
    (hKCL_B : IBA = m146_pSub ICB IL)
    -- M147
    (z147 w147 : m147_Phasor F) (hw147 : (0 : F) < m147_pNormSq w147)
    -- M148
    {R_left R_leg V_prev V_bit V_node i_left i_leg I_out : F}
    (hRleft : R_left ≠ 0) (hRleg : R_leg ≠ 0) (hRsum : R_left + R_leg ≠ 0)
    (hOhmLeft : i_left = (V_node - V_prev) / R_left)
    (hOhmLeg : i_leg = (V_node - V_bit) / R_leg)
    (hKCL148 : (i_left + i_leg) + I_out = 0)
    -- M149
    {Vin Vout IL149 Rload D dt : F}
    (hDt : dt ≠ 0) (hOneSubD : 1 - D ≠ 0) (hRload : Rload ≠ 0)
    (hFluxBal : (D * dt) * Vin + ((1 - D) * dt) * (Vin - Vout) = 0)
    (hChargeBal : (D * dt) * (-(Vout / Rload)) + ((1 - D) * dt) * (IL149 - Vout / Rload) = 0)
    -- M150
    (R150 : m150_TriangleRates F) {p0 p1 p2 J01 J12 J20 Jcat : F}
    (hk1_off : (0 : F) < R150.k1_off) (hk2_fwd : (0 : F) < R150.k2_fwd)
    (hg_off : (0 : F) < R150.g_off) (hk2_rev : (0 : F) ≤ R150.k2_rev)
    (hk_cat : (0 : F) ≤ R150.k_cat)
    (hJ01 : J01 = R150.k1_on * p0 - R150.k1_off * p1)
    (hJ12 : J12 = R150.k2_fwd * p1 - R150.k2_rev * p2)
    (hJ20 : J20 = R150.g_off * p2 - R150.g_on * p0)
    (hJcat : Jcat = R150.k_cat * p2)
    (hKCL150_1 : J01 - J12 = 0) (hKCL150_2 : J12 - (J20 + Jcat) = 0)
    -- M151
    (B151 : m151_CoupledBusbarPair F)
    (hL1 : (0 : F) < B151.L1) (hDet : (0 : F) < B151.L1 * B151.L2 - sq B151.M) :
    ((m145_ringCycle s4).v1 = m145_equilMean s4) ∧
    (m146_pDot VA IAB + m146_pDot VB IBA = 0) ∧
    (m147_pMul (m147_pDiv z147 w147) w147 = z147) ∧
    (I_out = 0 → V_node = m148_stageVth R_left R_leg V_prev V_bit) ∧
    (Vin * IL149 = sq Vout / Rload) ∧
    ((0 : F) < m150_triangleDenom R150) ∧
    (∀ i1 i2 : F, (0 : F) ≤ m151_twoMagEnergy B151 i1 i2) := by
  have h145 := (m145_wrap_around_ring_exact_one_cycle_deadbeat_collapse C4 s4).1
  have h146 := (m146_lumped_pi_arm_boucherot_quarter_wave_inverter
    hZ hRB hICA hICB hIL hKCL_A hKCL_B).2.2.1
  have h147 := (m147_phasor_div_mul_identity z147 w147 hw147).1
  have h148 := (m148_raw_kcl_ladder_stage_equilibrium
    hRleft hRleg hRsum hOhmLeft hOhmLeg hKCL148).2
  have h149 := (m149_boost_steady_state_voltage_current_and_emergent_power_balance
    hDt hOneSubD hRload hFluxBal hChargeBal).2.2.1
  have h150 := (m150_emergent_two_node_kirchhoff_steady_state
    R150 hk1_off hk2_fwd hg_off hk2_rev hk_cat hJ01 hJ12 hJ20 hJcat hKCL150_1 hKCL150_2).1
  have h151 := (m151_two_branch_magnetic_energy_strict_pos_def B151 hL1 hDet).2.1
  exact ⟨h145, h146, h147, h148, h149, h150, h151⟩


end M152Wave11SixteenRealmMasterSynthesisModule


end AxiomaticCircuits
