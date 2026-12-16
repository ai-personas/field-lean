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
