/-!
================================================================================
MODULE M157: THE FRUSTRATED NON-UNIT GAUGE-HOLONOMY (`r_12 * r_23 * r_31 ≠ 1`)
THEOREM — BREAKING SCALAR CHARGE/FLUX CONSERVATION VIA `1 : r` TRANSFORMER/MARX
COUPLERS & COMPLETE DESTRUCTION OF ALL LINEAR CONSERVATION LAWS ON A 3-NODE
HOLONOMY RING
================================================================================
Constructed strictly bottom-up from raw elementary circuit building blocks over
an arbitrary `OrderedField F` (`Init`-only, zero external imports, zero `simp`,
zero `funext`, zero `propext`, zero `Quot.sound`, zero `Classical.choice`, zero
`sorryAx`, zero new `OfNat` instances, zero postulated conservation laws or
No-Go decrees).
================================================================================
-/

section M157FrustratedGaugeHolonomyConservationDestructionModule

-- ============================================================================
-- CORE STRUCTURES & DEFINITIONS (ALL PREFIXED `m157_`)
-- ============================================================================

def m157_natF {F : Type u} [OrderedField F] : Nat → F
  | 0 => 0
  | Nat.succ k => m157_natF k + 1

def m157_powF {F : Type u} [OrderedField F] (x : F) : Nat → F
  | 0 => 1
  | Nat.succ k => x * m157_powF x k

def m157_ratioDenom {F : Type u} [OrderedField F] (Ca Cb r : F) : F :=
  Ca + sq r * Cb

def m157_ratioShareVa {F : Type u} [OrderedField F] (Ca Cb r va vb : F) : F :=
  (Ca * va + r * Cb * vb) / (Ca + sq r * Cb)

def m157_ratioShareVb {F : Type u} [OrderedField F] (Ca Cb r va vb : F) : F :=
  r * m157_ratioShareVa Ca Cb r va vb

def m157_rawPairCharge {F : Type u} [OrderedField F] (Ca Cb va vb : F) : F :=
  Ca * va + Cb * vb

def m157_weightedPairCharge {F : Type u} [OrderedField F] (Ca Cb r va vb : F) : F :=
  Ca * va + r * Cb * vb

def m157_twoPairE {F : Type u} [OrderedField F] (Ca Cb va vb : F) : F :=
  Ca * sq va + Cb * sq vb

def m157_twoRatioHeat {F : Type u} [OrderedField F] (Ca Cb r va vb : F) : F :=
  (Ca * Cb * sq (r * va - vb)) / (Ca + sq r * Cb)

structure m157_Cap3Bank (F : Type u) where
  C1 : F
  C2 : F
  C3 : F

structure m157_Cap3State (F : Type u) where
  v1 : F
  v2 : F
  v3 : F

structure m157_HolonomyRing3 (F : Type u) where
  r12 : F
  r23 : F
  r31 : F

def m157_holonomyLoop {F : Type u} [OrderedField F] (R : m157_HolonomyRing3 F) : F :=
  R.r12 * R.r23 * R.r31

def m157_cap3RawQ {F : Type u} [OrderedField F]
    (B : m157_Cap3Bank F) (s : m157_Cap3State F) : F :=
  (B.C1 * s.v1 + B.C2 * s.v2) + B.C3 * s.v3

def m157_cap3TwoE {F : Type u} [OrderedField F]
    (B : m157_Cap3Bank F) (s : m157_Cap3State F) : F :=
  (B.C1 * sq s.v1 + B.C2 * sq s.v2) + B.C3 * sq s.v3

def m157_cap3LinearLaw {F : Type u} [OrderedField F]
    (B : m157_Cap3Bank F) (w1 w2 w3 : F) (s : m157_Cap3State F) : F :=
  (w1 * (B.C1 * s.v1) + w2 * (B.C2 * s.v2)) + w3 * (B.C3 * s.v3)

def m157_treeGaugeCharge {F : Type u} [OrderedField F]
    (B : m157_Cap3Bank F) (r12 r23 : F) (s : m157_Cap3State F) : F :=
  (B.C1 * s.v1 + r12 * (B.C2 * s.v2)) + (r12 * r23) * (B.C3 * s.v3)

def m157_treeEffCap {F : Type u} [OrderedField F]
    (B : m157_Cap3Bank F) (r12 r23 : F) : F :=
  (B.C1 + sq r12 * B.C2) + sq (r12 * r23) * B.C3

def m157_share12 {F : Type u} [OrderedField F]
    (B : m157_Cap3Bank F) (r12 : F) (s : m157_Cap3State F) : m157_Cap3State F :=
  let va' := m157_ratioShareVa B.C1 B.C2 r12 s.v1 s.v2
  { v1 := va', v2 := r12 * va', v3 := s.v3 }

def m157_share23 {F : Type u} [OrderedField F]
    (B : m157_Cap3Bank F) (r23 : F) (s : m157_Cap3State F) : m157_Cap3State F :=
  let vb' := m157_ratioShareVa B.C2 B.C3 r23 s.v2 s.v3
  { v1 := s.v1, v2 := vb', v3 := r23 * vb' }

def m157_share31 {F : Type u} [OrderedField F]
    (B : m157_Cap3Bank F) (r31 : F) (s : m157_Cap3State F) : m157_Cap3State F :=
  let vc' := m157_ratioShareVa B.C3 B.C1 r31 s.v3 s.v1
  { v1 := r31 * vc', v2 := s.v2, v3 := vc' }

def m157_twoHeat12 {F : Type u} [OrderedField F]
    (B : m157_Cap3Bank F) (r12 : F) (s : m157_Cap3State F) : F :=
  m157_twoRatioHeat B.C1 B.C2 r12 s.v1 s.v2

def m157_twoHeat23 {F : Type u} [OrderedField F]
    (B : m157_Cap3Bank F) (r23 : F) (s : m157_Cap3State F) : F :=
  m157_twoRatioHeat B.C2 B.C3 r23 s.v2 s.v3

def m157_twoHeat31 {F : Type u} [OrderedField F]
    (B : m157_Cap3Bank F) (r31 : F) (s : m157_Cap3State F) : F :=
  m157_twoRatioHeat B.C3 B.C1 r31 s.v3 s.v1

inductive m157_TreeSwitchOp where
  | step12 : m157_TreeSwitchOp
  | step23 : m157_TreeSwitchOp

def m157_applyTreeOp {F : Type u} [OrderedField F]
    (B : m157_Cap3Bank F) (r12 r23 : F)
    (op : m157_TreeSwitchOp) (s : m157_Cap3State F) : m157_Cap3State F :=
  match op with
  | m157_TreeSwitchOp.step12 => m157_share12 B r12 s
  | m157_TreeSwitchOp.step23 => m157_share23 B r23 s

def m157_runTreeSchedule {F : Type u} [OrderedField F]
    (B : m157_Cap3Bank F) (r12 r23 : F)
    (sched : Nat → m157_TreeSwitchOp) : Nat → m157_Cap3State F → m157_Cap3State F
  | 0, s => s
  | Nat.succ k, s =>
      m157_applyTreeOp B r12 r23 (sched k) (m157_runTreeSchedule B r12 r23 sched k s)

def m157_holonomyCycleStep {F : Type u} [OrderedField F]
    (B : m157_Cap3Bank F) (R : m157_HolonomyRing3 F) (s : m157_Cap3State F) :
    m157_Cap3State F :=
  m157_share31 B R.r31 (m157_share23 B R.r23 (m157_share12 B R.r12 s))

def m157_holonomyCycleIter {F : Type u} [OrderedField F]
    (B : m157_Cap3Bank F) (R : m157_HolonomyRing3 F) :
    Nat → m157_Cap3State F → m157_Cap3State F
  | 0, s => s
  | Nat.succ k, s => m157_holonomyCycleStep B R (m157_holonomyCycleIter B R k s)

-- Dual Tapped-Autotransformer SMES Inductor Structures & Operators
structure m157_Smes3Bank (F : Type u) where
  L1 : F
  L2 : F
  L3 : F

structure m157_Smes3State (F : Type u) where
  i1 : F
  i2 : F
  i3 : F

def m157_smesToCapBank {F : Type u} (B : m157_Smes3Bank F) : m157_Cap3Bank F :=
  { C1 := B.L1, C2 := B.L2, C3 := B.L3 }

def m157_smesToCapState {F : Type u} (s : m157_Smes3State F) : m157_Cap3State F :=
  { v1 := s.i1, v2 := s.i2, v3 := s.i3 }

def m157_capToSmesState {F : Type u} (s : m157_Cap3State F) : m157_Smes3State F :=
  { i1 := s.v1, i2 := s.v2, i3 := s.v3 }

def m157_smes3RawFlux {F : Type u} [OrderedField F]
    (B : m157_Smes3Bank F) (s : m157_Smes3State F) : F :=
  (B.L1 * s.i1 + B.L2 * s.i2) + B.L3 * s.i3

def m157_smes3TwoMagE {F : Type u} [OrderedField F]
    (B : m157_Smes3Bank F) (s : m157_Smes3State F) : F :=
  (B.L1 * sq s.i1 + B.L2 * sq s.i2) + B.L3 * sq s.i3

def m157_smes3LinearFluxLaw {F : Type u} [OrderedField F]
    (B : m157_Smes3Bank F) (w1 w2 w3 : F) (s : m157_Smes3State F) : F :=
  (w1 * (B.L1 * s.i1) + w2 * (B.L2 * s.i2)) + w3 * (B.L3 * s.i3)

def m157_smesShare12 {F : Type u} [OrderedField F]
    (B : m157_Smes3Bank F) (r12 : F) (s : m157_Smes3State F) : m157_Smes3State F :=
  m157_capToSmesState (m157_share12 (m157_smesToCapBank B) r12 (m157_smesToCapState s))

def m157_smesShare23 {F : Type u} [OrderedField F]
    (B : m157_Smes3Bank F) (r23 : F) (s : m157_Smes3State F) : m157_Smes3State F :=
  m157_capToSmesState (m157_share23 (m157_smesToCapBank B) r23 (m157_smesToCapState s))

def m157_smesShare31 {F : Type u} [OrderedField F]
    (B : m157_Smes3Bank F) (r31 : F) (s : m157_Smes3State F) : m157_Smes3State F :=
  m157_capToSmesState (m157_share31 (m157_smesToCapBank B) r31 (m157_smesToCapState s))

def m157_smesHolonomyCycleStep {F : Type u} [OrderedField F]
    (B : m157_Smes3Bank F) (R : m157_HolonomyRing3 F) (s : m157_Smes3State F) :
    m157_Smes3State F :=
  m157_smesShare31 B R.r31 (m157_smesShare23 B R.r23 (m157_smesShare12 B R.r12 s))

-- ============================================================================
-- PRIVATE PURE-RW ALGEBRAIC & ORDER HELPERS (ZERO AXIOMS)
-- ============================================================================

private theorem m157_natF_add {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m157_natF (a + b) : F) = m157_natF a + m157_natF b
  | 0 => by
      have h0 : (m157_natF 0 : F) = 0 := rfl
      rw [h0, add_zero]
      exact rfl
  | Nat.succ b => by
      have hs : (m157_natF (a + Nat.succ b) : F) = m157_natF (a + b) + 1 := rfl
      have hsb : (m157_natF (Nat.succ b) : F) = m157_natF b + 1 := rfl
      rw [hs, hsb, m157_natF_add a b, add_assoc]

private theorem m157_natF_mul {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m157_natF (a * b) : F) = m157_natF a * m157_natF b
  | 0 => by
      have h0 : (m157_natF 0 : F) = 0 := rfl
      rw [h0, mul_zero]
      exact rfl
  | Nat.succ b => by
      have hm : (m157_natF (a * Nat.succ b) : F) = m157_natF (a * b + a) := rfl
      have hsb : (m157_natF (Nat.succ b) : F) = m157_natF b + 1 := rfl
      rw [hm, m157_natF_add (a * b) a, m157_natF_mul a b, hsb, mul_add, mul_one]

private theorem m157_natF_succ_pos {F : Type u} [OrderedField F] :
    ∀ (k : Nat), (0 : F) < m157_natF (Nat.succ k)
  | 0 => by
      have h1 : (m157_natF 1 : F) = 0 + 1 := rfl
      rw [h1, zero_add]
      exact OrderedField.zero_lt_one
  | Nat.succ k =>
      add_pos (m157_natF_succ_pos k) OrderedField.zero_lt_one

private theorem m157_powF_pos {F : Type u} [OrderedField F]
    {x : F} (hx : (0 : F) < x) : ∀ (k : Nat), (0 : F) < m157_powF x k
  | 0 => by
      show (0 : F) < 1
      exact OrderedField.zero_lt_one
  | Nat.succ k => by
      show (0 : F) < x * m157_powF x k
      exact OrderedField.mul_pos hx (m157_powF_pos hx k)

private theorem m157_mul_le_mul_of_nonneg_left {F : Type u} [OrderedField F]
    {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) :
    c * a ≤ c * b := by
  apply hyst_sub_nonneg_iff.mp
  rw [← mul_sub]
  exact mul_nonneg hc (hyst_sub_nonneg_iff.mpr hab)

private theorem m157_ne_of_lt {F : Type u} [OrderedField F] {a b : F} (h : a < b) : a ≠ b := by
  intro heq
  rw [heq] at h
  exact OrderedField.lt_irrefl b h

private theorem m157_eq_zero_or_eq_zero_of_mul_eq_zero {F : Type u} [OrderedField F]
    {a b : F} (hab : a * b = 0) : a = 0 ∨ b = 0 := by
  cases OrderedField.lt_trichotomy a 0 with
  | inl hlt =>
    have ha_ne : a ≠ 0 := m157_ne_of_lt hlt
    have hb0 : b = 0 := by
      apply eq_of_mul_right_cancel ha_ne
      rw [mul_comm b a, hab, zero_mul]
    exact Or.inr hb0
  | inr hrest =>
    cases hrest with
    | inl heq => exact Or.inl heq
    | inr hgt =>
      have ha_ne : a ≠ 0 := ne_of_gt hgt
      have hb0 : b = 0 := by
        apply eq_of_mul_right_cancel ha_ne
        rw [mul_comm b a, hab, zero_mul]
      exact Or.inr hb0

private theorem m157_sq_eq_zero_iff {F : Type u} [OrderedField F] {x : F} :
    sq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    unfold sq at h
    cases m157_eq_zero_or_eq_zero_of_mul_eq_zero h with
    | inl hx => exact hx
    | inr hx => exact hx
  · intro h
    unfold sq
    rw [h, mul_zero]

private theorem m157_add_eq_zero_of_nonneg {F : Type u} [OrderedField F]
    {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) ≤ b) (hab : a + b = 0) :
    a = 0 ∧ b = 0 := by
  cases (le_iff_lt_or_eq 0 a).mp ha with
  | inl halt =>
    have hpos : (0 : F) < a + b := add_pos_of_pos_of_nonneg halt hb
    rw [hab] at hpos
    exact False.elim (OrderedField.lt_irrefl 0 hpos)
  | inr ha0 =>
    have ha_eq : a = 0 := ha0.symm
    have hb_eq : b = 0 := by
      rw [ha_eq, zero_add] at hab
      exact hab
    exact ⟨ha_eq, hb_eq⟩

private theorem m157_mul_div_assoc {F : Type u} [OrderedField F] (a b c : F) :
    a * (b / c) = (a * b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

private theorem m157_div_add_div_same {F : Type u} [OrderedField F] (a b c : F) :
    a / c + b / c = (a + b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ← add_mul, ← div_eq_mul_inv]

private theorem m157_div_sub_div_same {F : Type u} [OrderedField F] (a b c : F) :
    a / c - b / c = (a - b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ← sub_mul, ← div_eq_mul_inv]

private theorem m157_div_mul_div {F : Type u} [OrderedField F]
    {b d : F} (a c : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  apply (eq_div_iff_mul_eq (mul_ne_zero hb hd)).mpr
  calc
    (b * d) * ((a / b) * (c / d))
      = (b * (a / b)) * (d * (c / d)) := mul_mul_mul_comm b d (a / b) (c / d)
    _ = a * c := by rw [mul_div_cancel_left a hb, mul_div_cancel_left c hd]

private theorem m157_sq_div {F : Type u} [OrderedField F]
    {b : F} (a : F) (hb : b ≠ 0) :
    sq (a / b) = sq a / sq b := by
  unfold sq
  exact m157_div_mul_div a a hb hb

private theorem m157_sq_mul {F : Type u} [OrderedField F] (a b : F) :
    sq (a * b) = sq a * sq b := by
  unfold sq
  exact mul_mul_mul_comm a b a b

private theorem m157_ratioDenom_pos {F : Type u} [OrderedField F]
    {Ca Cb : F} (hCa : (0 : F) < Ca) (hCb : (0 : F) < Cb) (r : F) :
    (0 : F) < Ca + sq r * Cb :=
  add_pos_of_pos_of_nonneg hCa (mul_nonneg (sq_nonneg r) (le_of_lt hCb))

private theorem m157_neg_div {F : Type u} [OrderedField F] (a b : F) :
    (-a) / b = -(a / b) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, neg_mul]

private theorem m157_div_eq_iff_mul_eq {F : Type u} [OrderedField F]
    {a b c : F} (hb : b ≠ 0) : c / b = a ↔ b * a = c := by
  constructor
  · intro h
    exact (eq_div_iff_mul_eq hb).mp h.symm
  · intro h
    exact ((eq_div_iff_mul_eq hb).mpr h).symm

private theorem m157_twoRatioHeat_nonneg {F : Type u} [OrderedField F]
    {Ca Cb : F} (hCa : (0 : F) < Ca) (hCb : (0 : F) < Cb) (r va vb : F) :
    (0 : F) ≤ m157_twoRatioHeat Ca Cb r va vb := by
  unfold m157_twoRatioHeat
  rw [div_eq_mul_inv]
  exact mul_nonneg
    (mul_nonneg (le_of_lt (OrderedField.mul_pos hCa hCb)) (sq_nonneg (r * va - vb)))
    (le_of_lt (inv_pos (m157_ratioDenom_pos hCa hCb r)))

/-- Exact generalized ratio-Lagrange polynomial identity over any `OrderedField F`
    (valid for ALL `r : F`, zero division by `r`):
    `(Ca + r² Cb) (Ca va² + Cb vb²) = (Ca va + r Cb vb)² + Ca Cb (r va - vb)²`. -/
private theorem m157_ratio_lagrange_identity {F : Type u} [OrderedField F]
    (Ca Cb r va vb : F) :
    (Ca + sq r * Cb) * (Ca * sq va + Cb * sq vb) =
      sq (Ca * va + r * Cb * vb) + (Ca * Cb) * sq (r * va - vb) := by
  unfold sq
  have hLHS :
      (Ca + (r * r) * Cb) * (Ca * (va * va) + Cb * (vb * vb)) =
      (Ca * (Ca * (va * va)) + ((r * r) * Cb) * (Cb * (vb * vb))) +
        (Ca * (Cb * (vb * vb)) + ((r * r) * Cb) * (Ca * (va * va))) := by
    rw [add_mul, mul_add, mul_add]
    rw [add_comm (((r * r) * Cb) * (Ca * (va * va))) (((r * r) * Cb) * (Cb * (vb * vb)))]
    exact add_add_add_comm _ _ _ _
  have hSqSum :
      (Ca * va + (r * Cb) * vb) * (Ca * va + (r * Cb) * vb) =
      (Ca * (Ca * (va * va)) + ((r * r) * Cb) * (Cb * (vb * vb))) +
        (((Ca * Cb) * ((r * va) * vb)) + ((Ca * Cb) * ((r * va) * vb))) := by
    rw [add_mul, mul_add, mul_add]
    have t1 : (Ca * va) * (Ca * va) = Ca * (Ca * (va * va)) := by
      rw [mul_mul_mul_comm, mul_assoc]
    have t2 : ((r * Cb) * vb) * ((r * Cb) * vb) = ((r * r) * Cb) * (Cb * (vb * vb)) := by
      calc ((r * Cb) * vb) * ((r * Cb) * vb)
        _ = ((r * Cb) * (r * Cb)) * (vb * vb) := mul_mul_mul_comm (r * Cb) vb (r * Cb) vb
        _ = ((r * r) * (Cb * Cb)) * (vb * vb) := by rw [mul_mul_mul_comm r Cb r Cb]
        _ = ((r * r) * Cb) * (Cb * (vb * vb)) := by
            rw [← mul_assoc (r * r) Cb Cb, mul_assoc ((r * r) * Cb) Cb (vb * vb)]
    have t12 : (Ca * va) * ((r * Cb) * vb) = (Ca * Cb) * ((r * va) * vb) := by
      calc (Ca * va) * ((r * Cb) * vb)
        _ = (Ca * (r * Cb)) * (va * vb) := mul_mul_mul_comm Ca va (r * Cb) vb
        _ = ((Ca * Cb) * r) * (va * vb) := by
            rw [mul_comm r Cb, ← mul_assoc Ca Cb r]
        _ = (Ca * Cb) * (r * (va * vb)) := mul_assoc (Ca * Cb) r (va * vb)
        _ = (Ca * Cb) * ((r * va) * vb) := by rw [← mul_assoc r va vb]
    have t21 : ((r * Cb) * vb) * (Ca * va) = (Ca * Cb) * ((r * va) * vb) := by
      rw [mul_comm ((r * Cb) * vb) (Ca * va), t12]
    rw [t1, t2, t12, t21]
    rw [add_comm ((Ca * Cb) * ((r * va) * vb)) (((r * r) * Cb) * (Cb * (vb * vb)))]
    exact add_add_add_comm _ _ _ _
  have hSqDiff :
      (Ca * Cb) * ((r * va - vb) * (r * va - vb)) =
      (Ca * (Cb * (vb * vb)) + ((r * r) * Cb) * (Ca * (va * va))) -
        (((Ca * Cb) * ((r * va) * vb)) + ((Ca * Cb) * ((r * va) * vb))) := by
    have hxy : ∀ (x y : F), (x - y) * (x - y) = (y * y + x * x) - (x * y + x * y) := by
      intro x y
      rw [sub_mul, mul_sub, mul_sub, mul_comm y x]
      rw [sub_eq_add_neg (x * x - x * y) _, sub_eq_add_neg (x * x) (x * y),
          sub_eq_add_neg (x * y) (y * y)]
      rw [neg_add, neg_neg]
      rw [add_assoc (x * x) (-(x * y)) (-(x * y) + y * y)]
      rw [← add_assoc (-(x * y)) (-(x * y)) (y * y)]
      rw [add_comm (-(x * y) + -(x * y)) (y * y)]
      rw [← add_assoc (x * x) (y * y) (-(x * y) + -(x * y))]
      rw [add_comm (x * x) (y * y), ← neg_add, ← sub_eq_add_neg]
    rw [hxy (r * va) vb, mul_sub, mul_add, mul_add]
    have s1 : (Ca * Cb) * (vb * vb) = Ca * (Cb * (vb * vb)) := mul_assoc Ca Cb (vb * vb)
    have s2 : (Ca * Cb) * ((r * va) * (r * va)) = ((r * r) * Cb) * (Ca * (va * va)) := by
      calc (Ca * Cb) * ((r * va) * (r * va))
        _ = (Cb * Ca) * ((r * r) * (va * va)) := by
            rw [mul_comm Ca Cb, mul_mul_mul_comm r va r va]
        _ = (Cb * (r * r)) * (Ca * (va * va)) := mul_mul_mul_comm Cb Ca (r * r) (va * va)
        _ = ((r * r) * Cb) * (Ca * (va * va)) := by rw [mul_comm Cb (r * r)]
    rw [s1, s2]
  rw [hLHS, hSqSum, hSqDiff]
  have hCancel : ∀ (P Q R : F), (P + R) + (Q - R) = P + Q := by
    intro P Q R
    calc (P + R) + (Q - R)
      _ = P + (R + (Q - R)) := add_assoc P R (Q - R)
      _ = P + ((Q - R) + R) := by rw [add_comm R (Q - R)]
      _ = P + Q := by rw [sub_add_cancel]
  exact (hCancel _ _ _).symm

private theorem m157_two_node_ratio_post_energy {F : Type u} [OrderedField F]
    {Ca Cb r : F} (va vb : F) (hDen : Ca + sq r * Cb ≠ 0) :
    Ca * sq (m157_ratioShareVa Ca Cb r va vb) +
      Cb * sq (m157_ratioShareVb Ca Cb r va vb) =
      sq (Ca * va + r * Cb * vb) / (Ca + sq r * Cb) := by
  unfold m157_ratioShareVb
  rw [m157_sq_mul r (m157_ratioShareVa Ca Cb r va vb)]
  rw [← mul_assoc Cb (sq r) _, mul_comm Cb (sq r), ← add_mul Ca (sq r * Cb) _]
  unfold m157_ratioShareVa
  rw [m157_sq_div (Ca * va + r * Cb * vb) hDen]
  apply (eq_div_iff_mul_eq hDen).mpr
  unfold sq
  have hSqNe : (Ca + (r * r) * Cb) * (Ca + (r * r) * Cb) ≠ 0 := mul_ne_zero hDen hDen
  apply eq_of_mul_right_cancel hDen
  calc ((Ca + (r * r) * Cb) * ((Ca + (r * r) * Cb) *
          (((Ca * va + (r * Cb) * vb) * (Ca * va + (r * Cb) * vb)) /
           ((Ca + (r * r) * Cb) * (Ca + (r * r) * Cb))))) * (Ca + (r * r) * Cb)
    _ = (Ca + (r * r) * Cb) * (((Ca + (r * r) * Cb) * (Ca + (r * r) * Cb)) *
          (((Ca * va + (r * Cb) * vb) * (Ca * va + (r * Cb) * vb)) /
           ((Ca + (r * r) * Cb) * (Ca + (r * r) * Cb)))) := by
        rw [mul_assoc (Ca + (r * r) * Cb) (Ca + (r * r) * Cb) _,
            mul_comm ((Ca + (r * r) * Cb) * _) (Ca + (r * r) * Cb),
            ← mul_assoc (Ca + (r * r) * Cb) (Ca + (r * r) * Cb) _]
    _ = (Ca + (r * r) * Cb) * ((Ca * va + (r * Cb) * vb) * (Ca * va + (r * Cb) * vb)) := by
        rw [mul_div_cancel_left _ hSqNe]
    _ = ((Ca * va + (r * Cb) * vb) * (Ca * va + (r * Cb) * vb)) * (Ca + (r * r) * Cb) :=
        mul_comm _ _

private theorem m157_two_node_ratio_energy_drop {F : Type u} [OrderedField F]
    {Ca Cb r : F} (va vb : F) (hDen : Ca + sq r * Cb ≠ 0) :
    (Ca * sq va + Cb * sq vb) -
      (Ca * sq (m157_ratioShareVa Ca Cb r va vb) +
       Cb * sq (m157_ratioShareVb Ca Cb r va vb)) =
      (Ca * Cb * sq (r * va - vb)) / (Ca + sq r * Cb) := by
  rw [m157_two_node_ratio_post_energy va vb hDen]
  apply (eq_div_iff_mul_eq hDen).mpr
  rw [mul_sub, mul_div_cancel_left _ hDen, m157_ratio_lagrange_identity Ca Cb r va vb]
  rw [add_comm (sq (Ca * va + r * Cb * vb)) _, add_sub_cancel]

private theorem m157_two_node_individual_charge_jumps {F : Type u} [OrderedField F]
    {Ca Cb r : F} (va vb : F) (hDen : Ca + sq r * Cb ≠ 0) :
    Ca * m157_ratioShareVa Ca Cb r va vb - Ca * va =
      -((r * (Ca * Cb) * (r * va - vb)) / (Ca + sq r * Cb)) ∧
    Cb * m157_ratioShareVb Ca Cb r va vb - Cb * vb =
      ((Ca * Cb) * (r * va - vb)) / (Ca + sq r * Cb) := by
  have h1 : Ca * m157_ratioShareVa Ca Cb r va vb - Ca * va =
      -((r * (Ca * Cb) * (r * va - vb)) / (Ca + sq r * Cb)) := by
    unfold m157_ratioShareVa
    rw [m157_mul_div_assoc, ← m157_neg_div]
    apply (eq_div_iff_mul_eq hDen).mpr
    rw [mul_sub, mul_div_cancel_left _ hDen]
    unfold sq
    calc Ca * (Ca * va + (r * Cb) * vb) - (Ca + (r * r) * Cb) * (Ca * va)
      _ = (Ca * (Ca * va) + Ca * ((r * Cb) * vb)) -
            (Ca * (Ca * va) + ((r * r) * Cb) * (Ca * va)) := by
          rw [mul_add, add_mul]
      _ = Ca * ((r * Cb) * vb) - ((r * r) * Cb) * (Ca * va) := by
          rw [sub_eq_add_neg (Ca * (Ca * va) + _) _, neg_add,
              add_add_add_comm, add_neg_cancel, zero_add, ← sub_eq_add_neg]
      _ = -((r * (Ca * Cb)) * (r * va - vb)) := by
          rw [mul_sub, neg_sub]
          have p1 : (r * (Ca * Cb)) * vb = Ca * ((r * Cb) * vb) := by
            calc (r * (Ca * Cb)) * vb
              _ = (Ca * (r * Cb)) * vb := by
                  rw [mul_comm r (Ca * Cb), mul_assoc Ca Cb r, mul_comm Cb r]
              _ = Ca * ((r * Cb) * vb) := mul_assoc Ca (r * Cb) vb
          have p2 : (r * (Ca * Cb)) * (r * va) = ((r * r) * Cb) * (Ca * va) := by
            calc (r * (Ca * Cb)) * (r * va)
              _ = (r * r) * ((Ca * Cb) * va) := mul_mul_mul_comm r (Ca * Cb) r va
              _ = (r * r) * (Cb * (Ca * va)) := by
                  rw [mul_comm Ca Cb, mul_assoc Cb Ca va]
              _ = ((r * r) * Cb) * (Ca * va) := (mul_assoc (r * r) Cb (Ca * va)).symm
          rw [p1, p2]
  have h2 : Cb * m157_ratioShareVb Ca Cb r va vb - Cb * vb =
      ((Ca * Cb) * (r * va - vb)) / (Ca + sq r * Cb) := by
    unfold m157_ratioShareVb m157_ratioShareVa
    rw [← mul_assoc Cb r _, m157_mul_div_assoc (Cb * r) _ _]
    apply (eq_div_iff_mul_eq hDen).mpr
    rw [mul_sub, mul_div_cancel_left _ hDen]
    unfold sq
    calc (Cb * r) * (Ca * va + (r * Cb) * vb) - (Ca + (r * r) * Cb) * (Cb * vb)
      _ = ((Cb * r) * (Ca * va) + (Cb * r) * ((r * Cb) * vb)) -
            (Ca * (Cb * vb) + ((r * r) * Cb) * (Cb * vb)) := by
          rw [mul_add, add_mul]
      _ = (Cb * r) * (Ca * va) - Ca * (Cb * vb) := by
          have qEq : (Cb * r) * ((r * Cb) * vb) = ((r * r) * Cb) * (Cb * vb) := by
            calc (Cb * r) * ((r * Cb) * vb)
              _ = ((r * Cb) * (r * Cb)) * vb := by
                  rw [mul_comm Cb r, ← mul_assoc (r * Cb) (r * Cb) vb]
              _ = ((r * r) * (Cb * Cb)) * vb := by rw [mul_mul_mul_comm r Cb r Cb]
              _ = ((r * r) * Cb) * (Cb * vb) := by
                  rw [← mul_assoc (r * r) Cb Cb, mul_assoc ((r * r) * Cb) Cb vb]
          rw [qEq, sub_eq_add_neg (_ + _) (_ + _), neg_add,
              add_add_add_comm, add_neg_cancel, add_zero, ← sub_eq_add_neg]
      _ = (Ca * Cb) * (r * va - vb) := by
          rw [mul_sub]
          have m1 : (Cb * r) * (Ca * va) = (Ca * Cb) * (r * va) := by
            calc (Cb * r) * (Ca * va)
              _ = (Cb * Ca) * (r * va) := mul_mul_mul_comm Cb r Ca va
              _ = (Ca * Cb) * (r * va) := by rw [mul_comm Cb Ca]
          have m2 : Ca * (Cb * vb) = (Ca * Cb) * vb := (mul_assoc Ca Cb vb).symm
          rw [m1, m2]
  exact ⟨h1, h2⟩

-- ============================================================================
-- PUBLIC THEOREM 1: RAW `1 : r` RATIO-COUPLED TRANSIENT & EQUILIBRIUM EMERGENCE
-- ============================================================================
/-- **Theorem 1 (`m157_raw_ratio_coupler_transient_and_equilibrium_emergence`)**:
    Strictly bottom-up derivation of `1 : r` ratio-coupled capacitor equilibration from:
    (1) turns-ratio definition `r = N2 / N1` (`N1 ≠ 0`),
    (2) magnetizing-core ampere-turn charge-impulse balance `N1 * (qa' - qa) + N2 * (qb' - qb) = 0`,
    (3) Faraday winding terminal scaling `N1 * v_sec' = N2 * va'`,
    (4) series switch resistor KVL `vb' = v_sec' - R_sw * i_sw'` at steady-state end of
        transient (`i_sw' = 0`), and
    (5) capacitor constitutive laws `qa = Ca * va`, `qb = Cb * vb`, `qa' = Ca * va'`, `qb' = Cb * vb'`.
    Proves both emergent constraints `(qa' - qa) + r * (qb' - qb) = 0` and `vb' = r * va'`,
    uniquely determines `va'` and `vb'`, and proves local `1 : r` gauge-weighted charge conservation. -/
theorem m157_raw_ratio_coupler_transient_and_equilibrium_emergence
    {F : Type u} [OrderedField F]
    {Ca Cb N1 N2 r R_sw i_sw' v_sec' va vb va' vb' qa qb qa' qb' : F}
    (hN1 : N1 ≠ 0)
    (hr : r = N2 / N1)
    (hAmpereTurn : N1 * (qa' - qa) + N2 * (qb' - qb) = 0)
    (hFaradayRatio : N1 * v_sec' = N2 * va')
    (hSwitchKVL : vb' = v_sec' - R_sw * i_sw')
    (hEndTransient : i_sw' = 0)
    (hqa : qa = Ca * va)
    (hqb : qb = Cb * vb)
    (hqa' : qa' = Ca * va')
    (hqb' : qb' = Cb * vb')
    (hDen : Ca + sq r * Cb ≠ 0) :
    (qa' - qa) + r * (qb' - qb) = 0 ∧
    vb' = r * va' ∧
    va' = (Ca * va + r * Cb * vb) / (Ca + sq r * Cb) ∧
    vb' = r * ((Ca * va + r * Cb * vb) / (Ca + sq r * Cb)) ∧
    qa' + r * qb' = qa + r * qb := by
  have hN2 : N2 = N1 * r := by
    rw [hr]
    exact (mul_div_cancel_left N2 hN1).symm
  have hImpulse : (qa' - qa) + r * (qb' - qb) = 0 := by
    have hA := hAmpereTurn
    rw [hN2, mul_assoc N1 r (qb' - qb), ← mul_add N1 (qa' - qa) (r * (qb' - qb))] at hA
    apply eq_of_mul_right_cancel hN1
    rw [mul_comm _ N1, hA, zero_mul]
  have hv_sec : v_sec' = r * va' := by
    have hF := hFaradayRatio
    rw [hN2, mul_assoc N1 r va'] at hF
    apply eq_of_mul_right_cancel hN1
    rw [mul_comm v_sec' N1, hF, mul_comm N1 (r * va')]
  have hvb_eq : vb' = r * va' := by
    rw [hSwitchKVL, hEndTransient, mul_zero, sub_zero, hv_sec]
  have hWeighted : qa' + r * qb' = qa + r * qb := by
    have hDiff : (qa' + r * qb') - (qa + r * qb) = 0 := by
      calc (qa' + r * qb') - (qa + r * qb)
        _ = (qa' - qa) + (r * qb' - r * qb) := by
            rw [sub_add_sub_comm qa' qa (r * qb') (r * qb)]
        _ = (qa' - qa) + r * (qb' - qb) := by rw [← mul_sub r qb' qb]
        _ = 0 := hImpulse
    exact sub_eq_zero_iff.mp hDiff
  have hLin : (Ca + sq r * Cb) * va' = Ca * va + r * Cb * vb := by
    have hW := hWeighted
    rw [hqa', hqb', hqa, hqb, hvb_eq] at hW
    calc (Ca + sq r * Cb) * va'
      _ = Ca * va' + (sq r * Cb) * va' := add_mul Ca (sq r * Cb) va'
      _ = Ca * va' + r * (Cb * (r * va')) := by
          unfold sq
          have hRearr : ((r * r) * Cb) * va' = r * (Cb * (r * va')) := by
            calc ((r * r) * Cb) * va'
              _ = (r * (r * Cb)) * va' := by rw [mul_assoc r r Cb]
              _ = (r * (Cb * r)) * va' := by rw [mul_comm r Cb]
              _ = r * ((Cb * r) * va') := mul_assoc r (Cb * r) va'
              _ = r * (Cb * (r * va')) := by rw [mul_assoc Cb r va']
          rw [hRearr]
      _ = Ca * va + r * (Cb * vb) := hW
      _ = Ca * va + r * Cb * vb := by rw [← mul_assoc r Cb vb]
  have hva_sol : va' = (Ca * va + r * Cb * vb) / (Ca + sq r * Cb) :=
    (eq_div_iff_mul_eq hDen).mpr hLin
  have hvb_sol : vb' = r * ((Ca * va + r * Cb * vb) / (Ca + sq r * Cb)) := by
    rw [hvb_eq, hva_sol]
  exact ⟨hImpulse, hvb_eq, hva_sol, hvb_sol, hWeighted⟩

-- ============================================================================
-- PUBLIC THEOREM 2: FINITE-STEP IMPLICIT-MIDPOINT JOULE & CHARGE-DEFECT LAW
-- ============================================================================
/-- **Theorem 2 (`m157_discrete_midpoint_ratio_step_joule_and_charge_defect`)**:
    Over ANY finite transient time step `dt ≥ 0` with switch resistance `R_sw ≥ 0`
    before asymptotic equilibrium is even reached:
    - Primary/secondary `1 : r` current balance: `Ca * (va1 - va0) = -(r * (dt * isw))`,
      `Cb * (vb1 - vb0) = dt * isw`,
    - Switch Ohm's law at midpoint voltage mismatch:
      `R_sw * isw = r * ((va0 + va1) / 2) - (vb0 + vb1) / 2`.
    Proves simultaneously:
    (1) Exact discrete Joule energy balance `(E0 - E1) = dt * (R_sw * sq isw) ≥ 0`,
    (2) Exact finite-step raw scalar charge non-conservation `(qa1 + qb1) - (qa0 + qb0) = (1 - r) * (dt * isw)`,
    (3) Exact finite-step `1 : r` weighted charge conservation `(qa1 + r * qb1) = (qa0 + r * qb0)`. -/
theorem m157_discrete_midpoint_ratio_step_joule_and_charge_defect
    {F : Type u} [OrderedField F]
    {Ca Cb r dt R_sw isw va0 vb0 va1 vb1 : F}
    (hdt : (0 : F) ≤ dt)
    (hR : (0 : F) ≤ R_sw)
    (hCapA : Ca * (va1 - va0) = -(r * (dt * isw)))
    (hCapB : Cb * (vb1 - vb0) = dt * isw)
    (hOhmMid : R_sw * isw = r * ((va1 + va0) / 2) - (vb1 + vb0) / 2) :
    ((Ca * sq va0) / 2 + (Cb * sq vb0) / 2) -
      ((Ca * sq va1) / 2 + (Cb * sq vb1) / 2) = dt * (R_sw * sq isw) ∧
    (0 : F) ≤ ((Ca * sq va0) / 2 + (Cb * sq vb0) / 2) -
      ((Ca * sq va1) / 2 + (Cb * sq vb1) / 2) ∧
    (Ca * va1 + Cb * vb1) - (Ca * va0 + Cb * vb0) = (1 - r) * (dt * isw) ∧
    Ca * va1 + r * (Cb * vb1) = Ca * va0 + r * (Cb * vb0) := by
  have hDiffA : (Ca * sq va0) / 2 - (Ca * sq va1) / 2 =
      (dt * isw) * (r * ((va1 + va0) / 2)) := by
    calc (Ca * sq va0) / 2 - (Ca * sq va1) / 2
      _ = -((Ca * sq va1) / 2 - (Ca * sq va0) / 2) := (neg_sub _ _).symm
      _ = -(Ca * (va1 - va0) * ((va1 + va0) / 2)) := by
          rw [midpoint_quadratic_diff Ca va1 va0]
      _ = -((-(r * (dt * isw))) * ((va1 + va0) / 2)) := by rw [hCapA]
      _ = (r * (dt * isw)) * ((va1 + va0) / 2) := by rw [neg_mul, neg_neg]
      _ = (dt * isw) * (r * ((va1 + va0) / 2)) := by
          rw [mul_comm r (dt * isw), mul_assoc (dt * isw) r _]
  have hDiffB : (Cb * sq vb0) / 2 - (Cb * sq vb1) / 2 =
      -((dt * isw) * ((vb1 + vb0) / 2)) := by
    calc (Cb * sq vb0) / 2 - (Cb * sq vb1) / 2
      _ = -((Cb * sq vb1) / 2 - (Cb * sq vb0) / 2) := (neg_sub _ _).symm
      _ = -(Cb * (vb1 - vb0) * ((vb1 + vb0) / 2)) := by
          rw [midpoint_quadratic_diff Cb vb1 vb0]
      _ = -((dt * isw) * ((vb1 + vb0) / 2)) := by rw [hCapB]
  have hJoule :
      ((Ca * sq va0) / 2 + (Cb * sq vb0) / 2) -
        ((Ca * sq va1) / 2 + (Cb * sq vb1) / 2) = dt * (R_sw * sq isw) := by
    calc ((Ca * sq va0) / 2 + (Cb * sq vb0) / 2) -
           ((Ca * sq va1) / 2 + (Cb * sq vb1) / 2)
      _ = ((Ca * sq va0) / 2 - (Ca * sq va1) / 2) +
            ((Cb * sq vb0) / 2 - (Cb * sq vb1) / 2) := by
          rw [sub_add_sub_comm]
      _ = (dt * isw) * (r * ((va1 + va0) / 2)) -
            (dt * isw) * ((vb1 + vb0) / 2) := by
          rw [hDiffA, hDiffB, ← sub_eq_add_neg]
      _ = (dt * isw) * (R_sw * isw) := by
          rw [← mul_sub, ← hOhmMid]
      _ = dt * (R_sw * sq isw) := by
          unfold sq
          calc (dt * isw) * (R_sw * isw)
            _ = (dt * R_sw) * (isw * isw) := mul_mul_mul_comm dt isw R_sw isw
            _ = dt * (R_sw * (isw * isw)) := mul_assoc dt R_sw (isw * isw)
  have hNonneg :
      (0 : F) ≤ ((Ca * sq va0) / 2 + (Cb * sq vb0) / 2) -
        ((Ca * sq va1) / 2 + (Cb * sq vb1) / 2) := by
    rw [hJoule]
    exact mul_nonneg hdt (mul_nonneg hR (sq_nonneg isw))
  have hRawDefect :
      (Ca * va1 + Cb * vb1) - (Ca * va0 + Cb * vb0) = (1 - r) * (dt * isw) := by
    calc (Ca * va1 + Cb * vb1) - (Ca * va0 + Cb * vb0)
      _ = (Ca * va1 - Ca * va0) + (Cb * vb1 - Cb * vb0) := by rw [sub_add_sub_comm]
      _ = Ca * (va1 - va0) + Cb * (vb1 - vb0) := by rw [← mul_sub, ← mul_sub]
      _ = -(r * (dt * isw)) + (1 * (dt * isw)) := by rw [hCapA, hCapB, one_mul]
      _ = (1 - r) * (dt * isw) := by
          rw [add_comm, ← sub_eq_add_neg, ← sub_mul 1 r (dt * isw)]
  have hWeightedStep : Ca * va1 + r * (Cb * vb1) = Ca * va0 + r * (Cb * vb0) := by
    apply sub_eq_zero_iff.mp
    calc (Ca * va1 + r * (Cb * vb1)) - (Ca * va0 + r * (Cb * vb0))
      _ = (Ca * va1 - Ca * va0) + (r * (Cb * vb1) - r * (Cb * vb0)) := by
          rw [sub_add_sub_comm]
      _ = Ca * (va1 - va0) + r * (Cb * (vb1 - vb0)) := by
          rw [← mul_sub Ca va1 va0, ← mul_sub r (Cb * vb1) (Cb * vb0), ← mul_sub Cb vb1 vb0]
      _ = -(r * (dt * isw)) + r * (dt * isw) := by rw [hCapA, hCapB]
      _ = 0 := neg_add_cancel _
  exact ⟨hJoule, hNonneg, hRawDefect, hWeightedStep⟩

-- ============================================================================
-- PUBLIC THEOREM 3: EXACT SCALAR CHARGE CONSERVATION-BREAKING FORMULA & IFF
-- ============================================================================
/-- **Theorem 3 (`m157_scalar_charge_conservation_breaking_exact_formula_and_iff`)**:
    Under `1 : r` ratio-coupled charge equilibration (`va' = m157_ratioShareVa Ca Cb r va vb`,
    `vb' = m157_ratioShareVb Ca Cb r va vb`) with `0 < Ca`, `0 < Cb`:
    (1) Unweighted total charge `Q_raw = qa + qb` obeys the exact breaking formula
        `(qa' + qb') - (qa + qb) = ((1 - r) * Ca * Cb * (r * va - vb)) / (Ca + sq r * Cb)`,
    (2) Across all states, `qa' + qb' = qa + qb ↔ (r = 1 ∨ vb = r * va)`,
    (3) For any non-equilibrium initial state (`vb ≠ r * va`), unweighted total charge is
        conserved **if and only if** `r = 1`! -/
theorem m157_scalar_charge_conservation_breaking_exact_formula_and_iff
    {F : Type u} [OrderedField F]
    {Ca Cb : F} (hCa : (0 : F) < Ca) (hCb : (0 : F) < Cb) (r va vb : F) :
    let va' := m157_ratioShareVa Ca Cb r va vb
    let vb' := m157_ratioShareVb Ca Cb r va vb
    ((Ca * va' + Cb * vb') - (Ca * va + Cb * vb) =
      ((1 - r) * Ca * Cb * (r * va - vb)) / (Ca + sq r * Cb)) ∧
    (Ca * va' + Cb * vb' = Ca * va + Cb * vb ↔ (r = 1 ∨ vb = r * va)) ∧
    (vb ≠ r * va → ((Ca * va' + Cb * vb') - (Ca * va + Cb * vb) = 0 ↔ r = 1)) := by
  have hDenPos : (0 : F) < Ca + sq r * Cb := m157_ratioDenom_pos hCa hCb r
  have hDenNe : Ca + sq r * Cb ≠ 0 := ne_of_gt hDenPos
  have hCaCbNe : Ca * Cb ≠ 0 := mul_ne_zero (ne_of_gt hCa) (ne_of_gt hCb)
  have hJumps := m157_two_node_individual_charge_jumps (r := r) va vb hDenNe
  have hFormula :
      (Ca * m157_ratioShareVa Ca Cb r va vb + Cb * m157_ratioShareVb Ca Cb r va vb) -
        (Ca * va + Cb * vb) =
      ((1 - r) * Ca * Cb * (r * va - vb)) / (Ca + sq r * Cb) := by
    calc (Ca * m157_ratioShareVa Ca Cb r va vb + Cb * m157_ratioShareVb Ca Cb r va vb) -
           (Ca * va + Cb * vb)
      _ = (Ca * m157_ratioShareVa Ca Cb r va vb - Ca * va) +
            (Cb * m157_ratioShareVb Ca Cb r va vb - Cb * vb) := by
          rw [sub_add_sub_comm]
      _ = ((Ca * Cb) * (r * va - vb)) / (Ca + sq r * Cb) -
            (r * (Ca * Cb) * (r * va - vb)) / (Ca + sq r * Cb) := by
          rw [hJumps.1, hJumps.2, add_comm, ← sub_eq_add_neg]
      _ = (((Ca * Cb) * (r * va - vb)) - (r * (Ca * Cb) * (r * va - vb))) /
            (Ca + sq r * Cb) := m157_div_sub_div_same _ _ _
      _ = ((1 - r) * Ca * Cb * (r * va - vb)) / (Ca + sq r * Cb) := by
          have hNum : ((Ca * Cb) * (r * va - vb)) - (r * (Ca * Cb) * (r * va - vb)) =
              ((1 - r) * Ca * Cb) * (r * va - vb) := by
            calc ((Ca * Cb) * (r * va - vb)) - (r * (Ca * Cb) * (r * va - vb))
              _ = (1 * (Ca * Cb) - r * (Ca * Cb)) * (r * va - vb) := by
                  rw [sub_mul (1 * (Ca * Cb)) (r * (Ca * Cb)) (r * va - vb), one_mul]
              _ = ((1 - r) * (Ca * Cb)) * (r * va - vb) := by
                  rw [← sub_mul 1 r (Ca * Cb)]
              _ = ((1 - r) * Ca * Cb) * (r * va - vb) := by
                  rw [← mul_assoc (1 - r) Ca Cb]
          rw [hNum]
  have hAllStatesIff :
      Ca * m157_ratioShareVa Ca Cb r va vb + Cb * m157_ratioShareVb Ca Cb r va vb =
        Ca * va + Cb * vb ↔ (r = 1 ∨ vb = r * va) := by
    constructor
    · intro hEq
      have hSub0 : (Ca * m157_ratioShareVa Ca Cb r va vb + Cb * m157_ratioShareVb Ca Cb r va vb) -
          (Ca * va + Cb * vb) = 0 := sub_eq_zero_iff.mpr hEq
      rw [hFormula] at hSub0
      have hNum0 : ((1 - r) * Ca * Cb * (r * va - vb)) = 0 := by
        calc (1 - r) * Ca * Cb * (r * va - vb)
          _ = (((1 - r) * Ca * Cb * (r * va - vb)) / (Ca + sq r * Cb)) * (Ca + sq r * Cb) :=
              (div_mul_cancel _ hDenNe).symm
          _ = 0 * (Ca + sq r * Cb) := by rw [hSub0]
          _ = 0 := zero_mul _
      cases m157_eq_zero_or_eq_zero_of_mul_eq_zero hNum0 with
      | inl hLeft0 =>
        have h1r0 : 1 - r = 0 := by
          rw [mul_assoc (1 - r) Ca Cb] at hLeft0
          apply eq_of_mul_right_cancel hCaCbNe
          rw [hLeft0, zero_mul]
        exact Or.inl (sub_eq_zero_iff.mp h1r0).symm
      | inr hRight0 =>
        exact Or.inr (sub_eq_zero_iff.mp hRight0).symm
    · intro hOr
      apply sub_eq_zero_iff.mp
      rw [hFormula]
      cases hOr with
      | inl hr1 =>
        rw [hr1, sub_self, zero_mul, zero_mul, zero_mul, div_eq_mul_inv, zero_mul]
      | inr hvb =>
        rw [hvb, sub_self, mul_zero, div_eq_mul_inv, zero_mul]
  have hNonEqIff :
      vb ≠ r * va →
        ((Ca * m157_ratioShareVa Ca Cb r va vb + Cb * m157_ratioShareVb Ca Cb r va vb) -
          (Ca * va + Cb * vb) = 0 ↔ r = 1) := by
    intro hNe
    constructor
    · intro hZero
      cases hAllStatesIff.mp (sub_eq_zero_iff.mp hZero) with
      | inl hr1 => exact hr1
      | inr hvb => exact False.elim (hNe hvb)
    · intro hr1
      exact sub_eq_zero_iff.mpr (hAllStatesIff.mpr (Or.inl hr1))
  exact ⟨hFormula, hAllStatesIff, hNonEqIff⟩

-- ============================================================================
-- PUBLIC THEOREM 4: PASSIVE JOULE ENERGY DROP & CHARGE MULTIPLICATION PARADOX
-- ============================================================================
/-- **Theorem 4 (`m157_passive_ratio_joule_energy_drop_and_charge_multiplication`)**:
    Under `1 : r` ratio sharing with `0 < Ca`, `0 < Cb`:
    (1) Exact `R_sw`-invariant Lagrange quadratic energy drop:
        `(Ca * sq va + Cb * sq vb) - (Ca * sq va' + Cb * sq vb') = (Ca * Cb * sq (r * va - vb)) / (Ca + sq r * Cb)`,
    (2) Universal Second-Law passivity `(0 : F) ≤ 2E - 2E'`, with strict dissipation `0 < 2E - 2E' ↔ vb ≠ r * va`,
    (3) **Passive Charge Multiplication with Strict Energy Drop**: whenever `1 < r` and `r * va < vb`,
        raw unweighted total charge **strictly increases** (`Ca * va + Cb * vb < Ca * va' + Cb * vb'`),
        yet stored electrostatic energy **simultaneously strictly decreases**! -/
theorem m157_passive_ratio_joule_energy_drop_and_charge_multiplication
    {F : Type u} [OrderedField F]
    {Ca Cb : F} (hCa : (0 : F) < Ca) (hCb : (0 : F) < Cb) (r va vb : F) :
    let va' := m157_ratioShareVa Ca Cb r va vb
    let vb' := m157_ratioShareVb Ca Cb r va vb
    ((Ca * sq va + Cb * sq vb) - (Ca * sq va' + Cb * sq vb') =
      (Ca * Cb * sq (r * va - vb)) / (Ca + sq r * Cb)) ∧
    (0 : F) ≤ (Ca * sq va + Cb * sq vb) - (Ca * sq va' + Cb * sq vb') ∧
    ((0 : F) < (Ca * sq va + Cb * sq vb) - (Ca * sq va' + Cb * sq vb') ↔ vb ≠ r * va) ∧
    (1 < r → r * va < vb →
      Ca * va + Cb * vb < Ca * va' + Cb * vb' ∧
      Ca * sq va' + Cb * sq vb' < Ca * sq va + Cb * sq vb) := by
  have hDenPos : (0 : F) < Ca + sq r * Cb := m157_ratioDenom_pos hCa hCb r
  have hDenNe : Ca + sq r * Cb ≠ 0 := ne_of_gt hDenPos
  have hCaCbPos : (0 : F) < Ca * Cb := OrderedField.mul_pos hCa hCb
  have hDrop := m157_two_node_ratio_energy_drop (r := r) va vb hDenNe
  have hNonneg :
      (0 : F) ≤ (Ca * sq va + Cb * sq vb) -
        (Ca * sq (m157_ratioShareVa Ca Cb r va vb) +
         Cb * sq (m157_ratioShareVb Ca Cb r va vb)) := by
    rw [hDrop, div_eq_mul_inv]
    exact mul_nonneg (mul_nonneg (le_of_lt hCaCbPos) (sq_nonneg (r * va - vb)))
      (le_of_lt (inv_pos hDenPos))
  have hStrictIff :
      (0 : F) < (Ca * sq va + Cb * sq vb) -
        (Ca * sq (m157_ratioShareVa Ca Cb r va vb) +
         Cb * sq (m157_ratioShareVb Ca Cb r va vb)) ↔ vb ≠ r * va := by
    constructor
    · intro hPos hEq
      rw [hDrop, hEq, sub_self] at hPos
      have hSq0 : sq (0 : F) = 0 := m157_sq_eq_zero_iff.mpr rfl
      rw [hSq0, mul_zero, div_eq_mul_inv, zero_mul] at hPos
      exact OrderedField.lt_irrefl 0 hPos
    · intro hNe
      rw [hDrop]
      have hDiffNe : r * va - vb ≠ 0 := by
        intro hz
        exact hNe (sub_eq_zero_iff.mp hz).symm
      exact div_pos (OrderedField.mul_pos hCaCbPos (sq_pos_of_ne_zero hDiffNe)) hDenPos
  have hChargeMult :
      1 < r → r * va < vb →
        Ca * va + Cb * vb <
          Ca * m157_ratioShareVa Ca Cb r va vb + Cb * m157_ratioShareVb Ca Cb r va vb ∧
        Ca * sq (m157_ratioShareVa Ca Cb r va vb) +
          Cb * sq (m157_ratioShareVb Ca Cb r va vb) < Ca * sq va + Cb * sq vb := by
    intro hr1 hrv
    have hQFormula := (m157_scalar_charge_conservation_breaking_exact_formula_and_iff hCa hCb r va vb).1
    have hrm1 : (0 : F) < r - 1 := sub_pos_of_lt hr1
    have hvbr : (0 : F) < vb - r * va := sub_pos_of_lt hrv
    have hNumSign :
        ((1 - r) * Ca * Cb * (r * va - vb)) = ((r - 1) * (Ca * Cb)) * (vb - r * va) := by
      calc (1 - r) * Ca * Cb * (r * va - vb)
        _ = ((-(r - 1)) * (Ca * Cb)) * (-(vb - r * va)) := by
            rw [← neg_sub r 1, ← neg_sub vb (r * va), mul_assoc (-(r - 1)) Ca Cb]
        _ = (-((r - 1) * (Ca * Cb))) * (-(vb - r * va)) := by
            rw [neg_mul (r - 1) (Ca * Cb)]
        _ = ((r - 1) * (Ca * Cb)) * (vb - r * va) := neg_mul_neg _ _
    have hQPos :
        (0 : F) < (Ca * m157_ratioShareVa Ca Cb r va vb +
          Cb * m157_ratioShareVb Ca Cb r va vb) - (Ca * va + Cb * vb) := by
      rw [hQFormula, hNumSign]
      exact div_pos (OrderedField.mul_pos (OrderedField.mul_pos hrm1 hCaCbPos) hvbr) hDenPos
    have hNe : vb ≠ r * va := ne_of_gt hrv
    have hEPos := hStrictIff.mpr hNe
    exact ⟨lt_of_sub_pos hQPos, lt_of_sub_pos hEPos⟩
  exact ⟨hDrop, hNonneg, hStrictIff, hChargeMult⟩

-- ============================================================================
-- PUBLIC THEOREM 5: DUAL TAPPED-AUTOTRANSFORMER SMES MAGNETIC-FLUX BREAKING
-- ============================================================================
/-- **Theorem 5 (`m157_dual_tapped_autotransformer_smes_flux_breaking_and_energy_drop`)**:
    Strictly bottom-up dual derivation for two superconducting / inductive coils `La, Lb > 0`
    (`Phia = La * ia`, `Phib = Lb * ib`) coupled through an `r : 1` tapped autotransformer
    and shunt dump resistor `R_sh ≠ 0`:
    - Faraday volt-second winding linkage: `Phia' - Phia = -(r * dLambda)`, `Phib' - Phib = dLambda`,
    - Shunt resistor steady-state end-of-transient Ohm's law: `R_sh * (r * ia' - ib') = 0`.
    Proves emergent post-switch currents `ia', ib'`, exact unweighted magnetic-flux breaking
    `(Phia' + Phib') - (Phia + Phib) = ((1 - r) * La * Lb * (r * ia - ib)) / (La + sq r * Lb)`
    (which vanishes for `ib ≠ r * ia` iff `r = 1`), and exact passive magnetic energy drop! -/
theorem m157_dual_tapped_autotransformer_smes_flux_breaking_and_energy_drop
    {F : Type u} [OrderedField F]
    {La Lb r R_sh dLambda ia ib ia' ib' Phia Phib Phia' Phib' : F}
    (hLa : (0 : F) < La)
    (hLb : (0 : F) < Lb)
    (hRsh : R_sh ≠ 0)
    (hVoltSecA : Phia' - Phia = -(r * dLambda))
    (hVoltSecB : Phib' - Phib = dLambda)
    (hShuntEnd : R_sh * (r * ia' - ib') = 0)
    (hPhia : Phia = La * ia)
    (hPhib : Phib = Lb * ib)
    (hPhia' : Phia' = La * ia')
    (hPhib' : Phib' = Lb * ib') :
    (Phia' - Phia) + r * (Phib' - Phib) = 0 ∧
    ib' = r * ia' ∧
    ia' = m157_ratioShareVa La Lb r ia ib ∧
    ib' = m157_ratioShareVb La Lb r ia ib ∧
    (Phia' + Phib') - (Phia + Phib) =
      ((1 - r) * La * Lb * (r * ia - ib)) / (La + sq r * Lb) ∧
    (ib ≠ r * ia → ((Phia' + Phib') - (Phia + Phib) = 0 ↔ r = 1)) ∧
    (La * sq ia + Lb * sq ib) - (La * sq ia' + Lb * sq ib') =
      (La * Lb * sq (r * ia - ib)) / (La + sq r * Lb) := by
  have hDenNe : La + sq r * Lb ≠ 0 := ne_of_gt (m157_ratioDenom_pos hLa hLb r)
  have hFluxImpulse : (Phia' - Phia) + r * (Phib' - Phib) = 0 := by
    rw [hVoltSecA, hVoltSecB, neg_add_cancel]
  have hib_eq : ib' = r * ia' := by
    have hDiff0 : r * ia' - ib' = 0 := by
      apply eq_of_mul_right_cancel hRsh
      rw [mul_comm _ R_sh, hShuntEnd, zero_mul]
    exact (sub_eq_zero_iff.mp hDiff0).symm
  have hOneNe : (1 : F) ≠ 0 := ne_of_gt OrderedField.zero_lt_one
  have hr1 : r = r / 1 :=
    (eq_div_iff_mul_eq hOneNe).mpr (one_mul r)
  have hAmp1 : (1 : F) * (Phia' - Phia) + r * (Phib' - Phib) = 0 := by
    rw [one_mul]
    exact hFluxImpulse
  have hFar1 : (1 : F) * (r * ia') = r * ia' := one_mul _
  have hSw1 : ib' = r * ia' - (0 : F) * 0 := by
    rw [mul_zero, sub_zero]
    exact hib_eq
  have hEmerg := m157_raw_ratio_coupler_transient_and_equilibrium_emergence
    hOneNe hr1 hAmp1 hFar1 hSw1 rfl hPhia hPhib hPhia' hPhib' hDenNe
  have hia_sol : ia' = m157_ratioShareVa La Lb r ia ib := hEmerg.2.2.1
  have hib_sol : ib' = m157_ratioShareVb La Lb r ia ib := by
    unfold m157_ratioShareVb
    exact hEmerg.2.2.2.1
  have hBreakThm := m157_scalar_charge_conservation_breaking_exact_formula_and_iff hLa hLb r ia ib
  have hFluxBreak :
      (Phia' + Phib') - (Phia + Phib) =
        ((1 - r) * La * Lb * (r * ia - ib)) / (La + sq r * Lb) := by
    rw [hPhia', hPhib', hPhia, hPhib, hia_sol, hib_sol]
    exact hBreakThm.1
  have hFluxIff : ib ≠ r * ia → ((Phia' + Phib') - (Phia + Phib) = 0 ↔ r = 1) := by
    intro hNe
    rw [hPhia', hPhib', hPhia, hPhib, hia_sol, hib_sol]
    exact hBreakThm.2.2 hNe
  have hEDrop :
      (La * sq ia + Lb * sq ib) - (La * sq ia' + Lb * sq ib') =
        (La * Lb * sq (r * ia - ib)) / (La + sq r * Lb) := by
    rw [hia_sol, hib_sol]
    exact m157_two_node_ratio_energy_drop ia ib hDenNe
  exact ⟨hFluxImpulse, hib_eq, hia_sol, hib_sol, hFluxBreak, hFluxIff, hEDrop⟩

-- ============================================================================
-- PUBLIC THEOREM 6: OPEN-TREE GAUGE-WEIGHTED CHARGE CONSERVATION (ALL SCHEDULES)
-- ============================================================================
/-- **Theorem 6 (`m157_open_tree_gauge_weighted_charge_conservation_all_schedules`)**:
    On a cycle-free 3-node open chain `(1)--r12--(2)--r23--(3)` (`0 < C1, C2, C3`),
    even though raw scalar charge `q_1 + q_2 + q_3` is broken when `r12 ≠ 1` or `r23 ≠ 1`,
    the local gauge-covariant functional `I_tree(q) = q_1 + r12 * q_2 + (r12 * r23) * q_3`
    is **strictly conserved** under `S_12(r12)`, under `S_23(r23)`, and by induction across
    **every** arbitrary finite switching schedule `sched : Nat → m157_TreeSwitchOp` of length `K`! -/
theorem m157_open_tree_gauge_weighted_charge_conservation_all_schedules
    {F : Type u} [OrderedField F]
    (B : m157_Cap3Bank F) (r12 r23 : F)
    (hC1 : (0 : F) < B.C1) (hC2 : (0 : F) < B.C2) (hC3 : (0 : F) < B.C3) :
    (∀ s : m157_Cap3State F,
      m157_treeGaugeCharge B r12 r23 (m157_share12 B r12 s) =
        m157_treeGaugeCharge B r12 r23 s) ∧
    (∀ s : m157_Cap3State F,
      m157_treeGaugeCharge B r12 r23 (m157_share23 B r23 s) =
        m157_treeGaugeCharge B r12 r23 s) ∧
    (∀ (sched : Nat → m157_TreeSwitchOp) (K : Nat) (s : m157_Cap3State F),
      m157_treeGaugeCharge B r12 r23 (m157_runTreeSchedule B r12 r23 sched K s) =
        m157_treeGaugeCharge B r12 r23 s) := by
  have hDen12 : B.C1 + sq r12 * B.C2 ≠ 0 := ne_of_gt (m157_ratioDenom_pos hC1 hC2 r12)
  have hDen23 : B.C2 + sq r23 * B.C3 ≠ 0 := ne_of_gt (m157_ratioDenom_pos hC2 hC3 r23)
  have hStep12 : ∀ s : m157_Cap3State F,
      m157_treeGaugeCharge B r12 r23 (m157_share12 B r12 s) =
        m157_treeGaugeCharge B r12 r23 s := by
    intro s
    unfold m157_treeGaugeCharge m157_share12
    show (B.C1 * m157_ratioShareVa B.C1 B.C2 r12 s.v1 s.v2 +
            r12 * (B.C2 * (r12 * m157_ratioShareVa B.C1 B.C2 r12 s.v1 s.v2))) +
          (r12 * r23) * (B.C3 * s.v3) =
         (B.C1 * s.v1 + r12 * (B.C2 * s.v2)) + (r12 * r23) * (B.C3 * s.v3)
    have hPair12 :
        B.C1 * m157_ratioShareVa B.C1 B.C2 r12 s.v1 s.v2 +
          r12 * (B.C2 * (r12 * m157_ratioShareVa B.C1 B.C2 r12 s.v1 s.v2)) =
        B.C1 * s.v1 + r12 * (B.C2 * s.v2) := by
      let vm := m157_ratioShareVa B.C1 B.C2 r12 s.v1 s.v2
      show B.C1 * vm + r12 * (B.C2 * (r12 * vm)) = B.C1 * s.v1 + r12 * (B.C2 * s.v2)
      have hFactor : B.C1 * vm + r12 * (B.C2 * (r12 * vm)) = (B.C1 + sq r12 * B.C2) * vm := by
        unfold sq
        rw [add_mul B.C1 ((r12 * r12) * B.C2) vm]
        have hR : r12 * (B.C2 * (r12 * vm)) = ((r12 * r12) * B.C2) * vm := by
          calc r12 * (B.C2 * (r12 * vm))
            _ = r12 * ((B.C2 * r12) * vm) := by rw [← mul_assoc B.C2 r12 vm]
            _ = r12 * ((r12 * B.C2) * vm) := by rw [mul_comm B.C2 r12]
            _ = (r12 * (r12 * B.C2)) * vm := (mul_assoc r12 (r12 * B.C2) vm).symm
            _ = ((r12 * r12) * B.C2) * vm := by rw [← mul_assoc r12 r12 B.C2]
        rw [hR]
      rw [hFactor]
      unfold vm m157_ratioShareVa
      rw [mul_div_cancel_left _ hDen12, mul_assoc r12 B.C2 s.v2]
    rw [hPair12]
  have hStep23 : ∀ s : m157_Cap3State F,
      m157_treeGaugeCharge B r12 r23 (m157_share23 B r23 s) =
        m157_treeGaugeCharge B r12 r23 s := by
    intro s
    unfold m157_treeGaugeCharge m157_share23
    show (B.C1 * s.v1 + r12 * (B.C2 * m157_ratioShareVa B.C2 B.C3 r23 s.v2 s.v3)) +
            (r12 * r23) * (B.C3 * (r23 * m157_ratioShareVa B.C2 B.C3 r23 s.v2 s.v3)) =
         (B.C1 * s.v1 + r12 * (B.C2 * s.v2)) + (r12 * r23) * (B.C3 * s.v3)
    rw [add_assoc (B.C1 * s.v1) _ _, add_assoc (B.C1 * s.v1) _ _]
    have hPair23 :
        r12 * (B.C2 * m157_ratioShareVa B.C2 B.C3 r23 s.v2 s.v3) +
          (r12 * r23) * (B.C3 * (r23 * m157_ratioShareVa B.C2 B.C3 r23 s.v2 s.v3)) =
        r12 * (B.C2 * s.v2) + (r12 * r23) * (B.C3 * s.v3) := by
      let vm := m157_ratioShareVa B.C2 B.C3 r23 s.v2 s.v3
      show r12 * (B.C2 * vm) + (r12 * r23) * (B.C3 * (r23 * vm)) =
           r12 * (B.C2 * s.v2) + (r12 * r23) * (B.C3 * s.v3)
      have hInner :
          B.C2 * vm + r23 * (B.C3 * (r23 * vm)) = B.C2 * s.v2 + r23 * (B.C3 * s.v3) := by
        have hFactor : B.C2 * vm + r23 * (B.C3 * (r23 * vm)) = (B.C2 + sq r23 * B.C3) * vm := by
          unfold sq
          rw [add_mul B.C2 ((r23 * r23) * B.C3) vm]
          have hR : r23 * (B.C3 * (r23 * vm)) = ((r23 * r23) * B.C3) * vm := by
            calc r23 * (B.C3 * (r23 * vm))
              _ = r23 * ((B.C3 * r23) * vm) := by rw [← mul_assoc B.C3 r23 vm]
              _ = r23 * ((r23 * B.C3) * vm) := by rw [mul_comm B.C3 r23]
              _ = (r23 * (r23 * B.C3)) * vm := (mul_assoc r23 (r23 * B.C3) vm).symm
              _ = ((r23 * r23) * B.C3) * vm := by rw [← mul_assoc r23 r23 B.C3]
          rw [hR]
        rw [hFactor]
        unfold vm m157_ratioShareVa
        rw [mul_div_cancel_left _ hDen23, mul_assoc r23 B.C3 s.v3]
      calc r12 * (B.C2 * vm) + (r12 * r23) * (B.C3 * (r23 * vm))
        _ = r12 * (B.C2 * vm + r23 * (B.C3 * (r23 * vm))) := by
            rw [mul_add, ← mul_assoc r12 r23 (B.C3 * (r23 * vm))]
        _ = r12 * (B.C2 * s.v2 + r23 * (B.C3 * s.v3)) := by rw [hInner]
        _ = r12 * (B.C2 * s.v2) + (r12 * r23) * (B.C3 * s.v3) := by
            rw [mul_add, ← mul_assoc r12 r23 (B.C3 * s.v3)]
    rw [hPair23]
  have hSched : ∀ (sched : Nat → m157_TreeSwitchOp) (K : Nat) (s : m157_Cap3State F),
      m157_treeGaugeCharge B r12 r23 (m157_runTreeSchedule B r12 r23 sched K s) =
        m157_treeGaugeCharge B r12 r23 s := by
    intro sched K
    induction K with
    | zero =>
      intro s
      exact rfl
    | succ k ih =>
      intro s
      show m157_treeGaugeCharge B r12 r23
             (m157_applyTreeOp B r12 r23 (sched k) (m157_runTreeSchedule B r12 r23 sched k s)) =
           m157_treeGaugeCharge B r12 r23 s
      cases sched k with
      | step12 =>
        show m157_treeGaugeCharge B r12 r23
               (m157_share12 B r12 (m157_runTreeSchedule B r12 r23 sched k s)) =
             m157_treeGaugeCharge B r12 r23 s
        rw [hStep12, ih s]
      | step23 =>
        show m157_treeGaugeCharge B r12 r23
               (m157_share23 B r23 (m157_runTreeSchedule B r12 r23 sched k s)) =
             m157_treeGaugeCharge B r12 r23 s
        rw [hStep23, ih s]
  exact ⟨hStep12, hStep23, hSched⟩

-- ============================================================================
-- PUBLIC THEOREM 7: OPEN-TREE POSITIVE ENERGY FLOOR & NON-TRIVIAL EQUILIBRIUM
-- ============================================================================
/-- **Theorem 7 (`m157_open_tree_positive_energy_floor_and_nontrivial_equilibrium`)**:
    On the cycle-free open chain `(1)--r12--(2)--r23--(3)` (`0 < C1, C2, C3`),
    local gauge conservation protects a **strictly positive energy floor** whenever
    `I_tree(s) ≠ 0`:
    (1) Universal Cauchy-Schwarz / Helmholtz floor:
        `sq (m157_treeGaugeCharge B r12 r23 s) / m157_treeEffCap B r12 r23 ≤ m157_cap3TwoE B s`,
    (2) Across EVERY finite tree schedule `sched` of length `K`, if `I_tree(s) ≠ 0`,
        stored energy is bounded strictly away from zero (`0 < floor ≤ 2E(s_K)`),
    (3) Every open-tree sector `I0` admits an explicit joint fixed-point equilibrium
        `s_eq = (veq, r12 * veq, (r12 * r23) * veq)` invariant under both `S_12` and `S_23`! -/
theorem m157_open_tree_positive_energy_floor_and_nontrivial_equilibrium
    {F : Type u} [OrderedField F]
    (B : m157_Cap3Bank F) (r12 r23 : F)
    (hC1 : (0 : F) < B.C1) (hC2 : (0 : F) < B.C2) (hC3 : (0 : F) < B.C3) :
    (∀ s : m157_Cap3State F,
      sq (m157_treeGaugeCharge B r12 r23 s) / m157_treeEffCap B r12 r23 ≤
        m157_cap3TwoE B s) ∧
    (∀ (sched : Nat → m157_TreeSwitchOp) (K : Nat) (s : m157_Cap3State F),
      m157_treeGaugeCharge B r12 r23 s ≠ 0 →
      (0 : F) < sq (m157_treeGaugeCharge B r12 r23 s) / m157_treeEffCap B r12 r23 ∧
      sq (m157_treeGaugeCharge B r12 r23 s) / m157_treeEffCap B r12 r23 ≤
        m157_cap3TwoE B (m157_runTreeSchedule B r12 r23 sched K s)) ∧
    (∀ I0 : F,
      let veq := I0 / m157_treeEffCap B r12 r23
      let seq : m157_Cap3State F :=
        { v1 := veq, v2 := r12 * veq, v3 := (r12 * r23) * veq }
      m157_treeGaugeCharge B r12 r23 seq = I0 ∧
      m157_share12 B r12 seq = seq ∧
      m157_share23 B r23 seq = seq) := by
  have hC12Pos : (0 : F) < B.C1 + sq r12 * B.C2 := m157_ratioDenom_pos hC1 hC2 r12
  have hC12Ne : B.C1 + sq r12 * B.C2 ≠ 0 := ne_of_gt hC12Pos
  have hC23Ne : B.C2 + sq r23 * B.C3 ≠ 0 := ne_of_gt (m157_ratioDenom_pos hC2 hC3 r23)
  have hEffPos : (0 : F) < m157_treeEffCap B r12 r23 :=
    m157_ratioDenom_pos hC12Pos hC3 (r12 * r23)
  have hEffNe : m157_treeEffCap B r12 r23 ≠ 0 := ne_of_gt hEffPos
  have hFloor : ∀ s : m157_Cap3State F,
      sq (m157_treeGaugeCharge B r12 r23 s) / m157_treeEffCap B r12 r23 ≤
        m157_cap3TwoE B s := by
    intro s
    -- Step A: B.C1 * sq s.v1 + B.C2 * sq s.v2 ≥ (B.C1 + sq r12 * B.C2) * sq v12
    let C12 := B.C1 + sq r12 * B.C2
    let v12 := m157_ratioShareVa B.C1 B.C2 r12 s.v1 s.v2
    have hPair12Le : C12 * sq v12 ≤ B.C1 * sq s.v1 + B.C2 * sq s.v2 := by
      apply hyst_sub_nonneg_iff.mp
      have hPost12 : C12 * sq v12 =
          B.C1 * sq v12 + B.C2 * sq (m157_ratioShareVb B.C1 B.C2 r12 s.v1 s.v2) := by
        unfold m157_ratioShareVb
        rw [m157_sq_mul r12 v12, ← mul_assoc B.C2 (sq r12) (sq v12),
            mul_comm B.C2 (sq r12), ← add_mul B.C1 (sq r12 * B.C2) (sq v12)]
      rw [hPost12]
      exact (m157_passive_ratio_joule_energy_drop_and_charge_multiplication hC1 hC2 r12 s.v1 s.v2).2.1
    have hStepA : C12 * sq v12 + B.C3 * sq s.v3 ≤ m157_cap3TwoE B s :=
      hyst_add_le_add hPair12Le (le_refl (B.C3 * sq s.v3))
    -- Step B: C12 * sq v12 + B.C3 * sq s.v3 ≥ sq I_tree / C_eff
    have hStepB :
        sq (m157_treeGaugeCharge B r12 r23 s) / m157_treeEffCap B r12 r23 ≤
          C12 * sq v12 + B.C3 * sq s.v3 := by
      apply hyst_sub_nonneg_iff.mp
      have hIeq : C12 * v12 + (r12 * r23) * B.C3 * s.v3 =
          m157_treeGaugeCharge B r12 r23 s := by
        unfold v12 m157_ratioShareVa m157_treeGaugeCharge
        rw [mul_div_cancel_left _ hC12Ne, mul_assoc r12 B.C2 s.v2,
            mul_assoc (r12 * r23) B.C3 s.v3]
      have hPostTree := m157_two_node_ratio_post_energy (Ca := C12) (Cb := B.C3)
        (r := r12 * r23) v12 s.v3 hEffNe
      rw [hIeq] at hPostTree
      show (C12 * sq v12 + B.C3 * sq s.v3) -
             sq (m157_treeGaugeCharge B r12 r23 s) / m157_treeEffCap B r12 r23 ≥ 0
      unfold m157_treeEffCap
      rw [← hPostTree]
      exact (m157_passive_ratio_joule_energy_drop_and_charge_multiplication
        hC12Pos hC3 (r12 * r23) v12 s.v3).2.1
    exact hyst_le_trans hStepB hStepA
  have hTrajFloor :
      ∀ (sched : Nat → m157_TreeSwitchOp) (K : Nat) (s : m157_Cap3State F),
        m157_treeGaugeCharge B r12 r23 s ≠ 0 →
        (0 : F) < sq (m157_treeGaugeCharge B r12 r23 s) / m157_treeEffCap B r12 r23 ∧
        sq (m157_treeGaugeCharge B r12 r23 s) / m157_treeEffCap B r12 r23 ≤
          m157_cap3TwoE B (m157_runTreeSchedule B r12 r23 sched K s) := by
    intro sched K s hIne
    have hPos : (0 : F) < sq (m157_treeGaugeCharge B r12 r23 s) / m157_treeEffCap B r12 r23 :=
      div_pos (sq_pos_of_ne_zero hIne) hEffPos
    have hCons := (m157_open_tree_gauge_weighted_charge_conservation_all_schedules
      B r12 r23 hC1 hC2 hC3).2.2 sched K s
    have hBound := hFloor (m157_runTreeSchedule B r12 r23 sched K s)
    rw [hCons] at hBound
    exact ⟨hPos, hBound⟩
  have hEquil :
      ∀ I0 : F,
        let veq := I0 / m157_treeEffCap B r12 r23
        let seq : m157_Cap3State F :=
          { v1 := veq, v2 := r12 * veq, v3 := (r12 * r23) * veq }
        m157_treeGaugeCharge B r12 r23 seq = I0 ∧
        m157_share12 B r12 seq = seq ∧
        m157_share23 B r23 seq = seq := by
    intro I0
    let veq := I0 / m157_treeEffCap B r12 r23
    let seq : m157_Cap3State F :=
      { v1 := veq, v2 := r12 * veq, v3 := (r12 * r23) * veq }
    have hI0 : m157_treeGaugeCharge B r12 r23 seq = I0 := by
      unfold m157_treeGaugeCharge
      show (B.C1 * veq + r12 * (B.C2 * (r12 * veq))) +
             (r12 * r23) * (B.C3 * ((r12 * r23) * veq)) = I0
      have h12 : r12 * (B.C2 * (r12 * veq)) = (sq r12 * B.C2) * veq := by
        unfold sq
        calc r12 * (B.C2 * (r12 * veq))
          _ = r12 * ((r12 * B.C2) * veq) := by
              rw [← mul_assoc B.C2 r12 veq, mul_comm B.C2 r12]
          _ = ((r12 * r12) * B.C2) * veq := by
              rw [← mul_assoc r12 (r12 * B.C2) veq, ← mul_assoc r12 r12 B.C2]
      have h13 : (r12 * r23) * (B.C3 * ((r12 * r23) * veq)) =
          (sq (r12 * r23) * B.C3) * veq := by
        unfold sq
        calc (r12 * r23) * (B.C3 * ((r12 * r23) * veq))
          _ = (r12 * r23) * (((r12 * r23) * B.C3) * veq) := by
              rw [← mul_assoc B.C3 (r12 * r23) veq, mul_comm B.C3 (r12 * r23)]
          _ = (((r12 * r23) * (r12 * r23)) * B.C3) * veq := by
              rw [← mul_assoc (r12 * r23) ((r12 * r23) * B.C3) veq,
                  ← mul_assoc (r12 * r23) (r12 * r23) B.C3]
      rw [h12, h13, ← add_mul B.C1 (sq r12 * B.C2) veq,
          ← add_mul (B.C1 + sq r12 * B.C2) (sq (r12 * r23) * B.C3) veq]
      exact mul_div_cancel_left I0 hEffNe
    have hFix12 : m157_share12 B r12 seq = seq := by
      unfold m157_share12
      have hva : m157_ratioShareVa B.C1 B.C2 r12 veq (r12 * veq) = veq := by
        unfold m157_ratioShareVa
        apply (m157_div_eq_iff_mul_eq hC12Ne).mpr
        unfold sq
        rw [add_mul]
        have hR : ((r12 * r12) * B.C2) * veq = (r12 * B.C2) * (r12 * veq) := by
          calc ((r12 * r12) * B.C2) * veq
            _ = (r12 * (r12 * B.C2)) * veq := by rw [mul_assoc r12 r12 B.C2]
            _ = ((r12 * B.C2) * r12) * veq := by rw [mul_comm r12 (r12 * B.C2)]
            _ = (r12 * B.C2) * (r12 * veq) := mul_assoc (r12 * B.C2) r12 veq
        rw [hR]
      show ({ v1 := m157_ratioShareVa B.C1 B.C2 r12 veq (r12 * veq),
              v2 := r12 * m157_ratioShareVa B.C1 B.C2 r12 veq (r12 * veq),
              v3 := (r12 * r23) * veq } : m157_Cap3State F) = seq
      rw [hva]
    have hFix23 : m157_share23 B r23 seq = seq := by
      unfold m157_share23
      have hvb : m157_ratioShareVa B.C2 B.C3 r23 (r12 * veq) ((r12 * r23) * veq) =
          r12 * veq := by
        unfold m157_ratioShareVa
        apply (m157_div_eq_iff_mul_eq hC23Ne).mpr
        unfold sq
        rw [add_mul]
        have hR : ((r23 * r23) * B.C3) * (r12 * veq) =
            (r23 * B.C3) * ((r12 * r23) * veq) := by
          calc ((r23 * r23) * B.C3) * (r12 * veq)
            _ = ((r23 * B.C3) * r23) * (r12 * veq) := by
                rw [mul_assoc r23 r23 B.C3, mul_comm r23 (r23 * B.C3)]
            _ = (r23 * B.C3) * (r23 * (r12 * veq)) := mul_assoc (r23 * B.C3) r23 (r12 * veq)
            _ = (r23 * B.C3) * ((r12 * r23) * veq) := by
                rw [← mul_assoc r23 r12 veq, mul_comm r23 r12]
        rw [hR]
      have hv3 : r23 * (r12 * veq) = (r12 * r23) * veq := by
        rw [← mul_assoc r23 r12 veq, mul_comm r23 r12]
      show ({ v1 := veq,
              v2 := m157_ratioShareVa B.C2 B.C3 r23 (r12 * veq) ((r12 * r23) * veq),
              v3 := r23 * m157_ratioShareVa B.C2 B.C3 r23 (r12 * veq) ((r12 * r23) * veq) } :
              m157_Cap3State F) = seq
      rw [hvb, hv3]
    exact ⟨hI0, hFix12, hFix23⟩
  exact ⟨hFloor, hTrajFloor, hEquil⟩

-- ============================================================================
-- PUBLIC THEOREM 8: EDGE PARALLEL-TRANSPORT CHARACTERIZATION OF LINEAR LAWS
-- ============================================================================
/-- **Theorem 8 (`m157_edge_linear_law_invariance_characterization`)**:
    For any 3-node bank `0 < C1, C2, C3` and positive edge ratios `0 < r12, r23, r31`,
    any linear charge functional `L(q) = w1 * q1 + w2 * q2 + w3 * q3` jumps by exact closed
    forms across `S_12(r12)`, `S_23(r23)`, and `S_31(r31)`, yielding exact parallel-transport
    equivalences:
    - `(∀ s, L(S_12 s) = L(s)) ↔ w2 = r12 * w1`,
    - `(∀ s, L(S_23 s) = L(s)) ↔ w3 = r23 * w2`,
    - `(∀ s, L(S_31 s) = L(s)) ↔ w1 = r31 * w3`. -/
theorem m157_edge_linear_law_invariance_characterization
    {F : Type u} [OrderedField F]
    (B : m157_Cap3Bank F) (R : m157_HolonomyRing3 F) (w1 w2 w3 : F)
    (hC1 : (0 : F) < B.C1) (hC2 : (0 : F) < B.C2) (hC3 : (0 : F) < B.C3)
    (hr12 : (0 : F) < R.r12) (hr23 : (0 : F) < R.r23) (hr31 : (0 : F) < R.r31) :
    (∀ s : m157_Cap3State F,
      m157_cap3LinearLaw B w1 w2 w3 (m157_share12 B R.r12 s) -
        m157_cap3LinearLaw B w1 w2 w3 s =
      ((w2 - R.r12 * w1) * (B.C1 * B.C2) * (R.r12 * s.v1 - s.v2)) /
        (B.C1 + sq R.r12 * B.C2)) ∧
    ((∀ s : m157_Cap3State F,
        m157_cap3LinearLaw B w1 w2 w3 (m157_share12 B R.r12 s) =
          m157_cap3LinearLaw B w1 w2 w3 s) ↔ w2 = R.r12 * w1) ∧
    ((∀ s : m157_Cap3State F,
        m157_cap3LinearLaw B w1 w2 w3 (m157_share23 B R.r23 s) =
          m157_cap3LinearLaw B w1 w2 w3 s) ↔ w3 = R.r23 * w2) ∧
    ((∀ s : m157_Cap3State F,
        m157_cap3LinearLaw B w1 w2 w3 (m157_share31 B R.r31 s) =
          m157_cap3LinearLaw B w1 w2 w3 s) ↔ w1 = R.r31 * w3) := by
  have hDen12Pos : (0 : F) < B.C1 + sq R.r12 * B.C2 := m157_ratioDenom_pos hC1 hC2 R.r12
  have hDen23Pos : (0 : F) < B.C2 + sq R.r23 * B.C3 := m157_ratioDenom_pos hC2 hC3 R.r23
  have hDen31Pos : (0 : F) < B.C3 + sq R.r31 * B.C1 := m157_ratioDenom_pos hC3 hC1 R.r31
  have hDen12Ne : B.C1 + sq R.r12 * B.C2 ≠ 0 := ne_of_gt hDen12Pos
  have hDen23Ne : B.C2 + sq R.r23 * B.C3 ≠ 0 := ne_of_gt hDen23Pos
  have hDen31Ne : B.C3 + sq R.r31 * B.C1 ≠ 0 := ne_of_gt hDen31Pos

  have hJump12 : ∀ s : m157_Cap3State F,
      m157_cap3LinearLaw B w1 w2 w3 (m157_share12 B R.r12 s) -
        m157_cap3LinearLaw B w1 w2 w3 s =
      ((w2 - R.r12 * w1) * (B.C1 * B.C2) * (R.r12 * s.v1 - s.v2)) /
        (B.C1 + sq R.r12 * B.C2) := by
    intro s
    unfold m157_cap3LinearLaw m157_share12
    have hJ := m157_two_node_individual_charge_jumps (Ca := B.C1) (Cb := B.C2) (r := R.r12)
      s.v1 s.v2 hDen12Ne
    unfold m157_ratioShareVb at hJ
    calc ((w1 * (B.C1 * m157_ratioShareVa B.C1 B.C2 R.r12 s.v1 s.v2) +
           w2 * (B.C2 * (R.r12 * m157_ratioShareVa B.C1 B.C2 R.r12 s.v1 s.v2))) +
          w3 * (B.C3 * s.v3)) -
         ((w1 * (B.C1 * s.v1) + w2 * (B.C2 * s.v2)) + w3 * (B.C3 * s.v3))
      _ = (w1 * (B.C1 * m157_ratioShareVa B.C1 B.C2 R.r12 s.v1 s.v2) +
           w2 * (B.C2 * (R.r12 * m157_ratioShareVa B.C1 B.C2 R.r12 s.v1 s.v2))) -
          (w1 * (B.C1 * s.v1) + w2 * (B.C2 * s.v2)) := by
          rw [← sub_add_sub_comm, sub_self, add_zero]
      _ = w1 * (B.C1 * m157_ratioShareVa B.C1 B.C2 R.r12 s.v1 s.v2 - B.C1 * s.v1) +
          w2 * (B.C2 * (R.r12 * m157_ratioShareVa B.C1 B.C2 R.r12 s.v1 s.v2) - B.C2 * s.v2) := by
          rw [← sub_add_sub_comm, ← mul_sub w1, ← mul_sub w2]
      _ = (w2 * ((B.C1 * B.C2) * (R.r12 * s.v1 - s.v2))) / (B.C1 + sq R.r12 * B.C2) -
          (w1 * (R.r12 * (B.C1 * B.C2) * (R.r12 * s.v1 - s.v2))) / (B.C1 + sq R.r12 * B.C2) := by
          rw [hJ.1, hJ.2, mul_neg, m157_mul_div_assoc, m157_mul_div_assoc,
              add_comm, ← sub_eq_add_neg]
      _ = ((w2 - R.r12 * w1) * (B.C1 * B.C2) * (R.r12 * s.v1 - s.v2)) /
            (B.C1 + sq R.r12 * B.C2) := by
          rw [m157_div_sub_div_same]
          have hN : w2 * ((B.C1 * B.C2) * (R.r12 * s.v1 - s.v2)) -
              w1 * (R.r12 * (B.C1 * B.C2) * (R.r12 * s.v1 - s.v2)) =
              ((w2 - R.r12 * w1) * (B.C1 * B.C2)) * (R.r12 * s.v1 - s.v2) := by
            have hSubR : w1 * (R.r12 * (B.C1 * B.C2) * (R.r12 * s.v1 - s.v2)) =
                ((R.r12 * w1) * (B.C1 * B.C2)) * (R.r12 * s.v1 - s.v2) := by
              rw [← mul_assoc w1 (R.r12 * (B.C1 * B.C2)) _,
                  ← mul_assoc w1 R.r12 (B.C1 * B.C2), mul_comm w1 R.r12]
            rw [hSubR, ← mul_assoc w2 (B.C1 * B.C2) _, ← sub_mul, ← sub_mul]
          rw [hN]

  have hJump23 : ∀ s : m157_Cap3State F,
      m157_cap3LinearLaw B w1 w2 w3 (m157_share23 B R.r23 s) -
        m157_cap3LinearLaw B w1 w2 w3 s =
      ((w3 - R.r23 * w2) * (B.C2 * B.C3) * (R.r23 * s.v2 - s.v3)) /
        (B.C2 + sq R.r23 * B.C3) := by
    intro s
    unfold m157_cap3LinearLaw m157_share23
    have hJ := m157_two_node_individual_charge_jumps (Ca := B.C2) (Cb := B.C3) (r := R.r23)
      s.v2 s.v3 hDen23Ne
    unfold m157_ratioShareVb at hJ
    calc ((w1 * (B.C1 * s.v1) +
           w2 * (B.C2 * m157_ratioShareVa B.C2 B.C3 R.r23 s.v2 s.v3)) +
          w3 * (B.C3 * (R.r23 * m157_ratioShareVa B.C2 B.C3 R.r23 s.v2 s.v3))) -
         ((w1 * (B.C1 * s.v1) + w2 * (B.C2 * s.v2)) + w3 * (B.C3 * s.v3))
      _ = w2 * (B.C2 * m157_ratioShareVa B.C2 B.C3 R.r23 s.v2 s.v3 - B.C2 * s.v2) +
          w3 * (B.C3 * (R.r23 * m157_ratioShareVa B.C2 B.C3 R.r23 s.v2 s.v3) - B.C3 * s.v3) := by
          rw [add_assoc (w1 * (B.C1 * s.v1)) _ _, add_assoc (w1 * (B.C1 * s.v1)) _ _,
              ← sub_add_sub_comm, sub_self, zero_add, ← sub_add_sub_comm, ← mul_sub w2, ← mul_sub w3]
      _ = (w3 * ((B.C2 * B.C3) * (R.r23 * s.v2 - s.v3))) / (B.C2 + sq R.r23 * B.C3) -
          (w2 * (R.r23 * (B.C2 * B.C3) * (R.r23 * s.v2 - s.v3))) / (B.C2 + sq R.r23 * B.C3) := by
          rw [hJ.1, hJ.2, mul_neg, m157_mul_div_assoc, m157_mul_div_assoc,
              add_comm, ← sub_eq_add_neg]
      _ = ((w3 - R.r23 * w2) * (B.C2 * B.C3) * (R.r23 * s.v2 - s.v3)) /
            (B.C2 + sq R.r23 * B.C3) := by
          rw [m157_div_sub_div_same]
          have hN : w3 * ((B.C2 * B.C3) * (R.r23 * s.v2 - s.v3)) -
              w2 * (R.r23 * (B.C2 * B.C3) * (R.r23 * s.v2 - s.v3)) =
              ((w3 - R.r23 * w2) * (B.C2 * B.C3)) * (R.r23 * s.v2 - s.v3) := by
            have hSubR : w2 * (R.r23 * (B.C2 * B.C3) * (R.r23 * s.v2 - s.v3)) =
                ((R.r23 * w2) * (B.C2 * B.C3)) * (R.r23 * s.v2 - s.v3) := by
              rw [← mul_assoc w2 (R.r23 * (B.C2 * B.C3)) _,
                  ← mul_assoc w2 R.r23 (B.C2 * B.C3), mul_comm w2 R.r23]
            rw [hSubR, ← mul_assoc w3 (B.C2 * B.C3) _, ← sub_mul, ← sub_mul]
          rw [hN]

  have hJump31 : ∀ s : m157_Cap3State F,
      m157_cap3LinearLaw B w1 w2 w3 (m157_share31 B R.r31 s) -
        m157_cap3LinearLaw B w1 w2 w3 s =
      ((w1 - R.r31 * w3) * (B.C3 * B.C1) * (R.r31 * s.v3 - s.v1)) /
        (B.C3 + sq R.r31 * B.C1) := by
    intro s
    unfold m157_cap3LinearLaw m157_share31
    have hJ := m157_two_node_individual_charge_jumps (Ca := B.C3) (Cb := B.C1) (r := R.r31)
      s.v3 s.v1 hDen31Ne
    unfold m157_ratioShareVb at hJ
    calc ((w1 * (B.C1 * (R.r31 * m157_ratioShareVa B.C3 B.C1 R.r31 s.v3 s.v1)) +
           w2 * (B.C2 * s.v2)) +
          w3 * (B.C3 * m157_ratioShareVa B.C3 B.C1 R.r31 s.v3 s.v1)) -
         ((w1 * (B.C1 * s.v1) + w2 * (B.C2 * s.v2)) + w3 * (B.C3 * s.v3))
      _ = w1 * (B.C1 * (R.r31 * m157_ratioShareVa B.C3 B.C1 R.r31 s.v3 s.v1) - B.C1 * s.v1) +
          w3 * (B.C3 * m157_ratioShareVa B.C3 B.C1 R.r31 s.v3 s.v1 - B.C3 * s.v3) := by
          rw [← sub_add_sub_comm, ← sub_add_sub_comm (w1 * _) (w1 * _) (w2 * _) (w2 * _),
              sub_self, add_zero, ← mul_sub w1, ← mul_sub w3]
      _ = (w1 * ((B.C3 * B.C1) * (R.r31 * s.v3 - s.v1))) / (B.C3 + sq R.r31 * B.C1) -
          (w3 * (R.r31 * (B.C3 * B.C1) * (R.r31 * s.v3 - s.v1))) / (B.C3 + sq R.r31 * B.C1) := by
          rw [hJ.1, hJ.2, mul_neg, m157_mul_div_assoc, m157_mul_div_assoc, ← sub_eq_add_neg]
      _ = ((w1 - R.r31 * w3) * (B.C3 * B.C1) * (R.r31 * s.v3 - s.v1)) /
            (B.C3 + sq R.r31 * B.C1) := by
          rw [m157_div_sub_div_same]
          have hN : w1 * ((B.C3 * B.C1) * (R.r31 * s.v3 - s.v1)) -
              w3 * (R.r31 * (B.C3 * B.C1) * (R.r31 * s.v3 - s.v1)) =
              ((w1 - R.r31 * w3) * (B.C3 * B.C1)) * (R.r31 * s.v3 - s.v1) := by
            have hSubR : w3 * (R.r31 * (B.C3 * B.C1) * (R.r31 * s.v3 - s.v1)) =
                ((R.r31 * w3) * (B.C3 * B.C1)) * (R.r31 * s.v3 - s.v1) := by
              rw [← mul_assoc w3 (R.r31 * (B.C3 * B.C1)) _,
                  ← mul_assoc w3 R.r31 (B.C3 * B.C1), mul_comm w3 R.r31]
            rw [hSubR, ← mul_assoc w1 (B.C3 * B.C1) _, ← sub_mul, ← sub_mul]
          rw [hN]

  have hIff12 :
      (∀ s : m157_Cap3State F,
        m157_cap3LinearLaw B w1 w2 w3 (m157_share12 B R.r12 s) =
          m157_cap3LinearLaw B w1 w2 w3 s) ↔ w2 = R.r12 * w1 := by
    constructor
    · intro hAll
      let s0 : m157_Cap3State F := { v1 := 1, v2 := 0, v3 := 0 }
      have h0 := sub_eq_zero_iff.mpr (hAll s0)
      rw [hJump12 s0] at h0
      show w2 = R.r12 * w1
      have hSimp : R.r12 * s0.v1 - s0.v2 = R.r12 := by
        show R.r12 * 1 - 0 = R.r12
        rw [mul_one, sub_zero]
      rw [hSimp] at h0
      have hNum0 : ((w2 - R.r12 * w1) * (B.C1 * B.C2)) * R.r12 = 0 := by
        calc ((w2 - R.r12 * w1) * (B.C1 * B.C2)) * R.r12
          _ = ((((w2 - R.r12 * w1) * (B.C1 * B.C2)) * R.r12) /
                (B.C1 + sq R.r12 * B.C2)) * (B.C1 + sq R.r12 * B.C2) :=
              (div_mul_cancel _ hDen12Ne).symm
          _ = 0 * (B.C1 + sq R.r12 * B.C2) := by rw [h0]
          _ = 0 := zero_mul _
      have hFactorPos : (0 : F) < (B.C1 * B.C2) * R.r12 :=
        OrderedField.mul_pos (OrderedField.mul_pos hC1 hC2) hr12
      rw [mul_assoc (w2 - R.r12 * w1) (B.C1 * B.C2) R.r12] at hNum0
      have hSub0 : w2 - R.r12 * w1 = 0 := by
        apply eq_of_mul_right_cancel (ne_of_gt hFactorPos)
        rw [hNum0, zero_mul]
      exact sub_eq_zero_iff.mp hSub0
    · intro hw2 s
      apply sub_eq_zero_iff.mp
      rw [hJump12 s, hw2, sub_self, zero_mul, zero_mul, div_eq_mul_inv, zero_mul]

  have hIff23 :
      (∀ s : m157_Cap3State F,
        m157_cap3LinearLaw B w1 w2 w3 (m157_share23 B R.r23 s) =
          m157_cap3LinearLaw B w1 w2 w3 s) ↔ w3 = R.r23 * w2 := by
    constructor
    · intro hAll
      let s0 : m157_Cap3State F := { v1 := 0, v2 := 1, v3 := 0 }
      have h0 := sub_eq_zero_iff.mpr (hAll s0)
      rw [hJump23 s0] at h0
      have hSimp : R.r23 * s0.v2 - s0.v3 = R.r23 := by
        show R.r23 * 1 - 0 = R.r23
        rw [mul_one, sub_zero]
      rw [hSimp] at h0
      have hNum0 : ((w3 - R.r23 * w2) * (B.C2 * B.C3)) * R.r23 = 0 := by
        calc ((w3 - R.r23 * w2) * (B.C2 * B.C3)) * R.r23
          _ = ((((w3 - R.r23 * w2) * (B.C2 * B.C3)) * R.r23) /
                (B.C2 + sq R.r23 * B.C3)) * (B.C2 + sq R.r23 * B.C3) :=
              (div_mul_cancel _ hDen23Ne).symm
          _ = 0 * (B.C2 + sq R.r23 * B.C3) := by rw [h0]
          _ = 0 := zero_mul _
      have hFactorPos : (0 : F) < (B.C2 * B.C3) * R.r23 :=
        OrderedField.mul_pos (OrderedField.mul_pos hC2 hC3) hr23
      rw [mul_assoc (w3 - R.r23 * w2) (B.C2 * B.C3) R.r23] at hNum0
      have hSub0 : w3 - R.r23 * w2 = 0 := by
        apply eq_of_mul_right_cancel (ne_of_gt hFactorPos)
        rw [hNum0, zero_mul]
      exact sub_eq_zero_iff.mp hSub0
    · intro hw3 s
      apply sub_eq_zero_iff.mp
      rw [hJump23 s, hw3, sub_self, zero_mul, zero_mul, div_eq_mul_inv, zero_mul]

  have hIff31 :
      (∀ s : m157_Cap3State F,
        m157_cap3LinearLaw B w1 w2 w3 (m157_share31 B R.r31 s) =
          m157_cap3LinearLaw B w1 w2 w3 s) ↔ w1 = R.r31 * w3 := by
    constructor
    · intro hAll
      let s0 : m157_Cap3State F := { v1 := 0, v2 := 0, v3 := 1 }
      have h0 := sub_eq_zero_iff.mpr (hAll s0)
      rw [hJump31 s0] at h0
      have hSimp : R.r31 * s0.v3 - s0.v1 = R.r31 := by
        show R.r31 * 1 - 0 = R.r31
        rw [mul_one, sub_zero]
      rw [hSimp] at h0
      have hNum0 : ((w1 - R.r31 * w3) * (B.C3 * B.C1)) * R.r31 = 0 := by
        calc ((w1 - R.r31 * w3) * (B.C3 * B.C1)) * R.r31
          _ = ((((w1 - R.r31 * w3) * (B.C3 * B.C1)) * R.r31) /
                (B.C3 + sq R.r31 * B.C1)) * (B.C3 + sq R.r31 * B.C1) :=
              (div_mul_cancel _ hDen31Ne).symm
          _ = 0 * (B.C3 + sq R.r31 * B.C1) := by rw [h0]
          _ = 0 := zero_mul _
      have hFactorPos : (0 : F) < (B.C3 * B.C1) * R.r31 :=
        OrderedField.mul_pos (OrderedField.mul_pos hC3 hC1) hr31
      rw [mul_assoc (w1 - R.r31 * w3) (B.C3 * B.C1) R.r31] at hNum0
      have hSub0 : w1 - R.r31 * w3 = 0 := by
        apply eq_of_mul_right_cancel (ne_of_gt hFactorPos)
        rw [hNum0, zero_mul]
      exact sub_eq_zero_iff.mp hSub0
    · intro hw1 s
      apply sub_eq_zero_iff.mp
      rw [hJump31 s, hw1, sub_self, zero_mul, zero_mul, div_eq_mul_inv, zero_mul]

  exact ⟨hJump12, hIff12, hIff23, hIff31⟩

-- ============================================================================
-- PUBLIC THEOREM 9: FRUSTRATED HOLONOMY FORCES ALL CONSERVED WEIGHTS TO ZERO
-- ============================================================================
/-- **Theorem 9 (`m157_frustrated_holonomy_forces_trivial_zero_weights`)**:
    On a 3-node ring `(C1, C2, C3)` with positive capacitances and positive coupler ratios
    `(r12, r23, r31)`, whenever the loop gauge holonomy is frustrated (`r12 * r23 * r31 ≠ 1`),
    **every** linear charge functional `L(q) = w1 * q1 + w2 * q2 + w3 * q3` conserved across
    `S_12(r12)`, `S_23(r23)`, and `S_31(r31)` collapses identically to `w1 = 0 ∧ w2 = 0 ∧ w3 = 0`! -/
theorem m157_frustrated_holonomy_forces_trivial_zero_weights
    {F : Type u} [OrderedField F]
    (B : m157_Cap3Bank F) (R : m157_HolonomyRing3 F) (w1 w2 w3 : F)
    (hC1 : (0 : F) < B.C1) (hC2 : (0 : F) < B.C2) (hC3 : (0 : F) < B.C3)
    (hr12 : (0 : F) < R.r12) (hr23 : (0 : F) < R.r23) (hr31 : (0 : F) < R.r31)
    (hFrust : R.r12 * R.r23 * R.r31 ≠ 1)
    (hCons : ∀ s : m157_Cap3State F,
      m157_cap3LinearLaw B w1 w2 w3 (m157_share12 B R.r12 s) = m157_cap3LinearLaw B w1 w2 w3 s ∧
      m157_cap3LinearLaw B w1 w2 w3 (m157_share23 B R.r23 s) = m157_cap3LinearLaw B w1 w2 w3 s ∧
      m157_cap3LinearLaw B w1 w2 w3 (m157_share31 B R.r31 s) = m157_cap3LinearLaw B w1 w2 w3 s) :
    w1 = 0 ∧ w2 = 0 ∧ w3 = 0 := by
  have hEdge := m157_edge_linear_law_invariance_characterization
    B R w1 w2 w3 hC1 hC2 hC3 hr12 hr23 hr31
  have hw2 : w2 = R.r12 * w1 := hEdge.2.1.mp (fun s => (hCons s).1)
  have hw3 : w3 = R.r23 * w2 := hEdge.2.2.1.mp (fun s => (hCons s).2.1)
  have hw1 : w1 = R.r31 * w3 := hEdge.2.2.2.mp (fun s => (hCons s).2.2)
  have hLoopEq : (R.r12 * R.r23 * R.r31 - 1) * w1 = 0 := by
    have hProd : R.r31 * (R.r23 * (R.r12 * w1)) = (R.r12 * R.r23 * R.r31) * w1 := by
      calc R.r31 * (R.r23 * (R.r12 * w1))
        _ = (R.r31 * (R.r23 * R.r12)) * w1 := by
            rw [← mul_assoc R.r23 R.r12 w1, ← mul_assoc R.r31 (R.r23 * R.r12) w1]
        _ = (R.r12 * R.r23 * R.r31) * w1 := by
            rw [mul_comm R.r23 R.r12, mul_comm R.r31 (R.r12 * R.r23)]
    rw [sub_mul, one_mul, ← hProd, ← hw2, ← hw3, ← hw1, sub_self]
  have hDiffNe : R.r12 * R.r23 * R.r31 - 1 ≠ 0 := by
    intro hz
    exact hFrust (sub_eq_zero_iff.mp hz)
  have hw1_0 : w1 = 0 := by
    apply eq_of_mul_right_cancel hDiffNe
    rw [mul_comm w1 _, hLoopEq, zero_mul]
  have hw2_0 : w2 = 0 := by
    rw [hw2, hw1_0, mul_zero]
  have hw3_0 : w3 = 0 := by
    rw [hw3, hw2_0, mul_zero]
  exact ⟨hw1_0, hw2_0, hw3_0⟩

-- ============================================================================
-- PUBLIC THEOREM 10 (THE CROWN JEWEL): FRUSTRATED HOLONOMY DESTROYS ALL
-- NON-TRIVIAL LINEAR CONSERVATION LAWS (CONSTRUCTIVE IFF + 1D FLAT UNIQUENESS)
-- ============================================================================
/-- **Theorem 10 (`m157_frustrated_holonomy_destroys_all_linear_conservation_laws_iff`)**:
    **THE CROWN JEWEL** — Constructive Equivalence on a 3-node ratio-coupled ring
    `(C1, C2, C3 > 0; r12, r23, r31 > 0)`:
    (1) A non-zero linear charge conservation law `(w1 ≠ 0 ∨ w2 ≠ 0 ∨ w3 ≠ 0)` conserved across
        `S_12(r12)`, `S_23(r23)`, and `S_31(r31)` for all initial states exists **if and only if**
        the loop gauge holonomy is flat: `r12 * r23 * r31 = 1`!
    (2) When `r12 * r23 * r31 = 1`, the space of linear conservation laws is strictly
        1-dimensional (`w2 = r12 * w1 ∧ w3 = (r12 * r23) * w1`), whereas whenever
        `r12 * r23 * r31 ≠ 1`, it jumps discontinuously to dimension 0 (`w1 = w2 = w3 = 0`)! -/
theorem m157_frustrated_holonomy_destroys_all_linear_conservation_laws_iff
    {F : Type u} [OrderedField F]
    (B : m157_Cap3Bank F) (R : m157_HolonomyRing3 F)
    (hC1 : (0 : F) < B.C1) (hC2 : (0 : F) < B.C2) (hC3 : (0 : F) < B.C3)
    (hr12 : (0 : F) < R.r12) (hr23 : (0 : F) < R.r23) (hr31 : (0 : F) < R.r31) :
    ((∃ w1 w2 w3 : F,
        (w1 ≠ 0 ∨ w2 ≠ 0 ∨ w3 ≠ 0) ∧
        (∀ s : m157_Cap3State F,
          m157_cap3LinearLaw B w1 w2 w3 (m157_share12 B R.r12 s) =
            m157_cap3LinearLaw B w1 w2 w3 s ∧
          m157_cap3LinearLaw B w1 w2 w3 (m157_share23 B R.r23 s) =
            m157_cap3LinearLaw B w1 w2 w3 s ∧
          m157_cap3LinearLaw B w1 w2 w3 (m157_share31 B R.r31 s) =
            m157_cap3LinearLaw B w1 w2 w3 s)) ↔
      R.r12 * R.r23 * R.r31 = 1) ∧
    (∀ w1 w2 w3 : F,
      (∀ s : m157_Cap3State F,
        m157_cap3LinearLaw B w1 w2 w3 (m157_share12 B R.r12 s) =
          m157_cap3LinearLaw B w1 w2 w3 s ∧
        m157_cap3LinearLaw B w1 w2 w3 (m157_share23 B R.r23 s) =
          m157_cap3LinearLaw B w1 w2 w3 s ∧
        m157_cap3LinearLaw B w1 w2 w3 (m157_share31 B R.r31 s) =
          m157_cap3LinearLaw B w1 w2 w3 s) →
      w2 = R.r12 * w1 ∧ w3 = (R.r12 * R.r23) * w1) := by
  have hMainIff :
      (∃ w1 w2 w3 : F,
        (w1 ≠ 0 ∨ w2 ≠ 0 ∨ w3 ≠ 0) ∧
        (∀ s : m157_Cap3State F,
          m157_cap3LinearLaw B w1 w2 w3 (m157_share12 B R.r12 s) =
            m157_cap3LinearLaw B w1 w2 w3 s ∧
          m157_cap3LinearLaw B w1 w2 w3 (m157_share23 B R.r23 s) =
            m157_cap3LinearLaw B w1 w2 w3 s ∧
          m157_cap3LinearLaw B w1 w2 w3 (m157_share31 B R.r31 s) =
            m157_cap3LinearLaw B w1 w2 w3 s)) ↔
      R.r12 * R.r23 * R.r31 = 1 := by
    constructor
    · intro hEx
      cases hEx with
      | intro w1 hEx2 =>
        cases hEx2 with
        | intro w2 hEx3 =>
          cases hEx3 with
          | intro w3 hPair =>
            have hNz := hPair.1
            have hCons := hPair.2
            have hEdge := m157_edge_linear_law_invariance_characterization
              B R w1 w2 w3 hC1 hC2 hC3 hr12 hr23 hr31
            have hw2 : w2 = R.r12 * w1 := hEdge.2.1.mp (fun s => (hCons s).1)
            have hw3 : w3 = R.r23 * w2 := hEdge.2.2.1.mp (fun s => (hCons s).2.1)
            have hw1 : w1 = R.r31 * w3 := hEdge.2.2.2.mp (fun s => (hCons s).2.2)
            have hw1_nz : w1 ≠ 0 := by
              intro hw1_0
              cases hNz with
              | inl h1 => exact h1 hw1_0
              | inr h23 =>
                cases h23 with
                | inl h2 =>
                  have hw2_0 : w2 = 0 := by rw [hw2, hw1_0, mul_zero]
                  exact h2 hw2_0
                | inr h3 =>
                  have hw3_0 : w3 = 0 := by rw [hw3, hw2, hw1_0, mul_zero, mul_zero]
                  exact h3 hw3_0
            have hLoopEq : (R.r12 * R.r23 * R.r31 - 1) * w1 = 0 := by
              have hProd : R.r31 * (R.r23 * (R.r12 * w1)) = (R.r12 * R.r23 * R.r31) * w1 := by
                calc R.r31 * (R.r23 * (R.r12 * w1))
                  _ = (R.r31 * (R.r23 * R.r12)) * w1 := by
                      rw [← mul_assoc R.r23 R.r12 w1, ← mul_assoc R.r31 (R.r23 * R.r12) w1]
                  _ = (R.r12 * R.r23 * R.r31) * w1 := by
                      rw [mul_comm R.r23 R.r12, mul_comm R.r31 (R.r12 * R.r23)]
              rw [sub_mul, one_mul, ← hProd, ← hw2, ← hw3, ← hw1, sub_self]
            have hDiff0 : R.r12 * R.r23 * R.r31 - 1 = 0 := by
              apply eq_of_mul_right_cancel hw1_nz
              rw [hLoopEq, zero_mul]
            exact sub_eq_zero_iff.mp hDiff0
    · intro hFlat
      let w1 : F := 1
      let w2 : F := R.r12
      let w3 : F := R.r12 * R.r23
      have hEdge := m157_edge_linear_law_invariance_characterization
        B R w1 w2 w3 hC1 hC2 hC3 hr12 hr23 hr31
      have hw2_ok : w2 = R.r12 * w1 := by
        show R.r12 = R.r12 * 1
        exact (mul_one R.r12).symm
      have hw3_ok : w3 = R.r23 * w2 := by
        show R.r12 * R.r23 = R.r23 * R.r12
        exact mul_comm R.r12 R.r23
      have hw1_ok : w1 = R.r31 * w3 := by
        show (1 : F) = R.r31 * (R.r12 * R.r23)
        rw [mul_comm R.r31 (R.r12 * R.r23), hFlat]
      have hC12 := hEdge.2.1.mpr hw2_ok
      have hC23 := hEdge.2.2.1.mpr hw3_ok
      have hC31 := hEdge.2.2.2.mpr hw1_ok
      exact ⟨w1, w2, w3, Or.inl (ne_of_gt OrderedField.zero_lt_one),
        fun s => ⟨hC12 s, hC23 s, hC31 s⟩⟩
  have hOneDim :
      ∀ w1 w2 w3 : F,
        (∀ s : m157_Cap3State F,
          m157_cap3LinearLaw B w1 w2 w3 (m157_share12 B R.r12 s) =
            m157_cap3LinearLaw B w1 w2 w3 s ∧
          m157_cap3LinearLaw B w1 w2 w3 (m157_share23 B R.r23 s) =
            m157_cap3LinearLaw B w1 w2 w3 s ∧
          m157_cap3LinearLaw B w1 w2 w3 (m157_share31 B R.r31 s) =
            m157_cap3LinearLaw B w1 w2 w3 s) →
        w2 = R.r12 * w1 ∧ w3 = (R.r12 * R.r23) * w1 := by
    intro w1 w2 w3 hCons
    have hEdge := m157_edge_linear_law_invariance_characterization
      B R w1 w2 w3 hC1 hC2 hC3 hr12 hr23 hr31
    have hw2 : w2 = R.r12 * w1 := hEdge.2.1.mp (fun s => (hCons s).1)
    have hw3 : w3 = R.r23 * w2 := hEdge.2.2.1.mp (fun s => (hCons s).2.1)
    have hw3_flat : w3 = (R.r12 * R.r23) * w1 := by
      rw [hw3, hw2, ← mul_assoc R.r23 R.r12 w1, mul_comm R.r23 R.r12]
    exact ⟨hw2, hw3_flat⟩
  exact ⟨hMainIff, hOneDim⟩

-- ============================================================================
-- PUBLIC THEOREM 11: WILSON-LOOP GAUGE INVARIANCE & COHOMOLOGICAL FLATNESS IFF
-- ============================================================================
/-- **Theorem 11 (`m157_wilson_loop_gauge_invariance_and_cohomological_flatness_iff`)**:
    Discrete $GL(1, F)$ lattice gauge theory on the 3-node circuit ring:
    (1) Under any local vertex rescaling `(a1, a2, a3)` (`a1, a2, a3 ≠ 0`) transforming edge
        ratios to `r12' = (a2 / a1) * r12`, `r23' = (a3 / a2) * r23`, `r31' = (a1 / a3) * r31`,
        the loop product `r12 * r23 * r31` (the **Wilson Loop / Gauge Holonomy**) is strictly
        gauge-invariant: `r12' * r23' * r31' = r12 * r23 * r31`!
    (2) For positive ratios `0 < r12, r23, r31`, a global positive vertex gauge `(a1, a2, a3 > 0)`
        trivializing all 3 couplers to `1 : 1` (`a2 = r12 * a1 ∧ a3 = r23 * a2 ∧ a1 = r31 * a3`)
        exists **if and only if** `r12 * r23 * r31 = 1`! -/
theorem m157_wilson_loop_gauge_invariance_and_cohomological_flatness_iff
    {F : Type u} [OrderedField F]
    (R : m157_HolonomyRing3 F)
    (hr12 : (0 : F) < R.r12) (hr23 : (0 : F) < R.r23) :
    (∀ {a1 a2 a3 : F}, a1 ≠ 0 → a2 ≠ 0 → a3 ≠ 0 →
      (((a2 / a1) * R.r12) * ((a3 / a2) * R.r23)) * ((a1 / a3) * R.r31) =
        R.r12 * R.r23 * R.r31) ∧
    ((∃ a1 a2 a3 : F,
        (0 : F) < a1 ∧ (0 : F) < a2 ∧ (0 : F) < a3 ∧
        a2 = R.r12 * a1 ∧ a3 = R.r23 * a2 ∧ a1 = R.r31 * a3) ↔
      R.r12 * R.r23 * R.r31 = 1) := by
  have hGaugeInv :
      ∀ {a1 a2 a3 : F}, a1 ≠ 0 → a2 ≠ 0 → a3 ≠ 0 →
        (((a2 / a1) * R.r12) * ((a3 / a2) * R.r23)) * ((a1 / a3) * R.r31) =
          R.r12 * R.r23 * R.r31 := by
    intro a1 a2 a3 ha1 ha2 ha3
    have hCycle1 : ((a2 / a1) * (a3 / a2)) * (a1 / a3) = 1 := by
      rw [m157_div_mul_div a2 a3 ha1 ha2,
          m157_div_mul_div (a2 * a3) a1 (mul_ne_zero ha1 ha2) ha3]
      have hPerm : (a2 * a3) * a1 = (a1 * a2) * a3 := by
        rw [mul_comm (a2 * a3) a1, ← mul_assoc a1 a2 a3]
      rw [hPerm, div_eq_mul_inv]
      exact mul_inv_cancel (mul_ne_zero (mul_ne_zero ha1 ha2) ha3)
    calc (((a2 / a1) * R.r12) * ((a3 / a2) * R.r23)) * ((a1 / a3) * R.r31)
      _ = (((a2 / a1) * (a3 / a2)) * (R.r12 * R.r23)) * ((a1 / a3) * R.r31) := by
          rw [mul_mul_mul_comm (a2 / a1) R.r12 (a3 / a2) R.r23]
      _ = (((a2 / a1) * (a3 / a2)) * (a1 / a3)) * ((R.r12 * R.r23) * R.r31) :=
          mul_mul_mul_comm _ (R.r12 * R.r23) (a1 / a3) R.r31
      _ = 1 * (R.r12 * R.r23 * R.r31) := by rw [hCycle1]
      _ = R.r12 * R.r23 * R.r31 := one_mul _
  have hFlatIff :
      (∃ a1 a2 a3 : F,
        (0 : F) < a1 ∧ (0 : F) < a2 ∧ (0 : F) < a3 ∧
        a2 = R.r12 * a1 ∧ a3 = R.r23 * a2 ∧ a1 = R.r31 * a3) ↔
      R.r12 * R.r23 * R.r31 = 1 := by
    constructor
    · intro hEx
      cases hEx with
      | intro a1 hEx2 =>
        cases hEx2 with
        | intro a2 hEx3 =>
          cases hEx3 with
          | intro a3 hP =>
            have ha1Ne : a1 ≠ 0 := ne_of_gt hP.1
            have ha2Eq := hP.2.2.2.1
            have ha3Eq := hP.2.2.2.2.1
            have ha1Eq := hP.2.2.2.2.2
            have hLoop : (R.r12 * R.r23 * R.r31) * a1 = 1 * a1 := by
              rw [one_mul]
              calc (R.r12 * R.r23 * R.r31) * a1
                _ = R.r31 * (R.r23 * (R.r12 * a1)) := by
                    rw [mul_comm (R.r12 * R.r23) R.r31, mul_comm R.r12 R.r23,
                        mul_assoc R.r31 (R.r23 * R.r12) a1, mul_assoc R.r23 R.r12 a1]
                _ = a1 := by rw [← ha2Eq, ← ha3Eq, ← ha1Eq]
            exact eq_of_mul_right_cancel ha1Ne hLoop
    · intro hHol
      have h1Eq : (1 : F) = R.r31 * (R.r12 * R.r23) := by
        rw [mul_comm R.r31 (R.r12 * R.r23), hHol]
      exact ⟨1, R.r12, R.r12 * R.r23, OrderedField.zero_lt_one, hr12,
        OrderedField.mul_pos hr12 hr23, (mul_one R.r12).symm, mul_comm R.r12 R.r23, h1Eq⟩
  exact ⟨hGaugeInv, hFlatIff⟩

-- ============================================================================
-- PUBLIC THEOREM 12: UNIQUE VACUUM FIXED POINT & 1-CYCLE STRICT DISSIPATION
-- ============================================================================
/-- **Theorem 12 (`m157_frustrated_holonomy_unique_vacuum_equilibrium_and_cycle_strict_dissipation`)**:
    When `0 < C1, C2, C3` and `r12 * r23 * r31 ≠ 1`:
    (1) **Unique Vacuum Joint Equilibrium**: `(v1, v2, v3)` satisfies
        `v2 = r12 * v1 ∧ v3 = r23 * v2 ∧ v1 = r31 * v3` **if and only if**
        `v1 = 0 ∧ v2 = 0 ∧ v3 = 0`!
    (2) **Exact 1-Cycle Joule Heat Telescoping**:
        `2E(s) - 2E(cycleStep s) = (heat12(s) + heat23(S_12 s)) + heat31(S_23(S_12 s))`,
    (3) **Strict 1-Cycle Contraction & Unique Vacuum Fixed Point**: every round-robin fixed point
        `holonomyCycleStep B R s = s` is the total vacuum `(0, 0, 0)`, and **every** non-zero
        state `(s.v1 ≠ 0 ∨ s.v2 ≠ 0 ∨ s.v3 ≠ 0)` strictly loses stored energy in a single cycle:
        `m157_cap3TwoE B (m157_holonomyCycleStep B R s) < m157_cap3TwoE B s`! -/
theorem m157_frustrated_holonomy_unique_vacuum_equilibrium_and_cycle_strict_dissipation
    {F : Type u} [OrderedField F]
    (B : m157_Cap3Bank F) (R : m157_HolonomyRing3 F)
    (hC1 : (0 : F) < B.C1) (hC2 : (0 : F) < B.C2) (hC3 : (0 : F) < B.C3)
    (hFrust : R.r12 * R.r23 * R.r31 ≠ 1) :
    (∀ s : m157_Cap3State F,
      (s.v2 = R.r12 * s.v1 ∧ s.v3 = R.r23 * s.v2 ∧ s.v1 = R.r31 * s.v3) ↔
        (s.v1 = 0 ∧ s.v2 = 0 ∧ s.v3 = 0)) ∧
    (∀ s : m157_Cap3State F,
      m157_cap3TwoE B s - m157_cap3TwoE B (m157_holonomyCycleStep B R s) =
        (m157_twoHeat12 B R.r12 s + m157_twoHeat23 B R.r23 (m157_share12 B R.r12 s)) +
          m157_twoHeat31 B R.r31 (m157_share23 B R.r23 (m157_share12 B R.r12 s))) ∧
    (∀ s : m157_Cap3State F,
      m157_holonomyCycleStep B R s = s → (s.v1 = 0 ∧ s.v2 = 0 ∧ s.v3 = 0)) ∧
    (∀ s : m157_Cap3State F,
      (s.v1 ≠ 0 ∨ s.v2 ≠ 0 ∨ s.v3 ≠ 0) →
      m157_cap3TwoE B (m157_holonomyCycleStep B R s) < m157_cap3TwoE B s) := by
  have hDen12Pos : (0 : F) < B.C1 + sq R.r12 * B.C2 := m157_ratioDenom_pos hC1 hC2 R.r12
  have hDen23Pos : (0 : F) < B.C2 + sq R.r23 * B.C3 := m157_ratioDenom_pos hC2 hC3 R.r23
  have hDen31Pos : (0 : F) < B.C3 + sq R.r31 * B.C1 := m157_ratioDenom_pos hC3 hC1 R.r31
  have hDen12Ne : B.C1 + sq R.r12 * B.C2 ≠ 0 := ne_of_gt hDen12Pos
  have hDen23Ne : B.C2 + sq R.r23 * B.C3 ≠ 0 := ne_of_gt hDen23Pos
  have hDen31Ne : B.C3 + sq R.r31 * B.C1 ≠ 0 := ne_of_gt hDen31Pos

  have hVacIff : ∀ s : m157_Cap3State F,
      (s.v2 = R.r12 * s.v1 ∧ s.v3 = R.r23 * s.v2 ∧ s.v1 = R.r31 * s.v3) ↔
        (s.v1 = 0 ∧ s.v2 = 0 ∧ s.v3 = 0) := by
    intro s
    constructor
    · intro hEqs
      have hv2 := hEqs.1
      have hv3 := hEqs.2.1
      have hv1 := hEqs.2.2
      have hLoop : (R.r12 * R.r23 * R.r31 - 1) * s.v1 = 0 := by
        have hProd : R.r31 * (R.r23 * (R.r12 * s.v1)) = (R.r12 * R.r23 * R.r31) * s.v1 := by
          calc R.r31 * (R.r23 * (R.r12 * s.v1))
            _ = (R.r31 * (R.r23 * R.r12)) * s.v1 := by
                rw [← mul_assoc R.r23 R.r12 s.v1, ← mul_assoc R.r31 (R.r23 * R.r12) s.v1]
            _ = (R.r12 * R.r23 * R.r31) * s.v1 := by
                rw [mul_comm R.r23 R.r12, mul_comm R.r31 (R.r12 * R.r23)]
        rw [sub_mul, one_mul, ← hProd, ← hv2, ← hv3, ← hv1, sub_self]
      have hDiffNe : R.r12 * R.r23 * R.r31 - 1 ≠ 0 := by
        intro hz
        exact hFrust (sub_eq_zero_iff.mp hz)
      have hv1_0 : s.v1 = 0 := by
        apply eq_of_mul_right_cancel hDiffNe
        rw [mul_comm s.v1 _, hLoop, zero_mul]
      have hv2_0 : s.v2 = 0 := by rw [hv2, hv1_0, mul_zero]
      have hv3_0 : s.v3 = 0 := by rw [hv3, hv2_0, mul_zero]
      exact ⟨hv1_0, hv2_0, hv3_0⟩
    · intro hZ
      rw [hZ.1, hZ.2.1, hZ.2.2, mul_zero, mul_zero, mul_zero]
      exact ⟨rfl, rfl, rfl⟩

  have hDrop12 : ∀ u : m157_Cap3State F,
      m157_cap3TwoE B u - m157_cap3TwoE B (m157_share12 B R.r12 u) =
        m157_twoHeat12 B R.r12 u := by
    intro u
    unfold m157_cap3TwoE m157_share12 m157_twoHeat12 m157_twoRatioHeat
    show ((B.C1 * sq u.v1 + B.C2 * sq u.v2) + B.C3 * sq u.v3) -
           ((B.C1 * sq (m157_ratioShareVa B.C1 B.C2 R.r12 u.v1 u.v2) +
             B.C2 * sq (m157_ratioShareVb B.C1 B.C2 R.r12 u.v1 u.v2)) + B.C3 * sq u.v3) =
         (B.C1 * B.C2 * sq (R.r12 * u.v1 - u.v2)) / (B.C1 + sq R.r12 * B.C2)
    rw [← sub_add_sub_comm, sub_self, add_zero]
    exact m157_two_node_ratio_energy_drop u.v1 u.v2 hDen12Ne

  have hDrop23 : ∀ u : m157_Cap3State F,
      m157_cap3TwoE B u - m157_cap3TwoE B (m157_share23 B R.r23 u) =
        m157_twoHeat23 B R.r23 u := by
    intro u
    unfold m157_cap3TwoE m157_share23 m157_twoHeat23 m157_twoRatioHeat
    show ((B.C1 * sq u.v1 + B.C2 * sq u.v2) + B.C3 * sq u.v3) -
           ((B.C1 * sq u.v1 +
             B.C2 * sq (m157_ratioShareVa B.C2 B.C3 R.r23 u.v2 u.v3)) +
            B.C3 * sq (m157_ratioShareVb B.C2 B.C3 R.r23 u.v2 u.v3)) =
         (B.C2 * B.C3 * sq (R.r23 * u.v2 - u.v3)) / (B.C2 + sq R.r23 * B.C3)
    rw [add_assoc (B.C1 * sq u.v1) _ _, add_assoc (B.C1 * sq u.v1) _ _,
        ← sub_add_sub_comm, sub_self, zero_add]
    exact m157_two_node_ratio_energy_drop u.v2 u.v3 hDen23Ne

  have hDrop31 : ∀ u : m157_Cap3State F,
      m157_cap3TwoE B u - m157_cap3TwoE B (m157_share31 B R.r31 u) =
        m157_twoHeat31 B R.r31 u := by
    intro u
    unfold m157_cap3TwoE m157_share31 m157_twoHeat31 m157_twoRatioHeat
    show ((B.C1 * sq u.v1 + B.C2 * sq u.v2) + B.C3 * sq u.v3) -
           ((B.C1 * sq (m157_ratioShareVb B.C3 B.C1 R.r31 u.v3 u.v1) + B.C2 * sq u.v2) +
            B.C3 * sq (m157_ratioShareVa B.C3 B.C1 R.r31 u.v3 u.v1)) =
         (B.C3 * B.C1 * sq (R.r31 * u.v3 - u.v1)) / (B.C3 + sq R.r31 * B.C1)
    rw [← sub_add_sub_comm,
        ← sub_add_sub_comm (B.C1 * sq u.v1) _ (B.C2 * sq u.v2) (B.C2 * sq u.v2),
        sub_self, add_zero, sub_add_sub_comm,
        add_comm (B.C1 * sq u.v1) (B.C3 * sq u.v3),
        add_comm (B.C1 * sq (m157_ratioShareVb B.C3 B.C1 R.r31 u.v3 u.v1)) _]
    exact m157_two_node_ratio_energy_drop u.v3 u.v1 hDen31Ne

  have hTelescope : ∀ s : m157_Cap3State F,
      m157_cap3TwoE B s - m157_cap3TwoE B (m157_holonomyCycleStep B R s) =
        (m157_twoHeat12 B R.r12 s + m157_twoHeat23 B R.r23 (m157_share12 B R.r12 s)) +
          m157_twoHeat31 B R.r31 (m157_share23 B R.r23 (m157_share12 B R.r12 s)) := by
    intro s
    let s1 := m157_share12 B R.r12 s
    let s2 := m157_share23 B R.r23 s1
    let s3 := m157_share31 B R.r31 s2
    calc m157_cap3TwoE B s - m157_cap3TwoE B s3
      _ = ((m157_cap3TwoE B s - m157_cap3TwoE B s1) +
            (m157_cap3TwoE B s1 - m157_cap3TwoE B s2)) +
          (m157_cap3TwoE B s2 - m157_cap3TwoE B s3) := by
          rw [sub_add_sub_cancel, sub_add_sub_cancel]
      _ = (m157_twoHeat12 B R.r12 s + m157_twoHeat23 B R.r23 s1) +
            m157_twoHeat31 B R.r31 s2 := by
          rw [hDrop12 s, hDrop23 s1, hDrop31 s2]

  have hZeroDropImpliesVac : ∀ s : m157_Cap3State F,
      m157_cap3TwoE B s - m157_cap3TwoE B (m157_holonomyCycleStep B R s) = 0 →
        (s.v1 = 0 ∧ s.v2 = 0 ∧ s.v3 = 0) := by
    intro s hZero
    let s1 := m157_share12 B R.r12 s
    let s2 := m157_share23 B R.r23 s1
    have hH1_nn : (0 : F) ≤ m157_twoHeat12 B R.r12 s :=
      m157_twoRatioHeat_nonneg hC1 hC2 R.r12 s.v1 s.v2
    have hH2_nn : (0 : F) ≤ m157_twoHeat23 B R.r23 s1 :=
      m157_twoRatioHeat_nonneg hC2 hC3 R.r23 s1.v2 s1.v3
    have hH3_nn : (0 : F) ≤ m157_twoHeat31 B R.r31 s2 :=
      m157_twoRatioHeat_nonneg hC3 hC1 R.r31 s2.v3 s2.v1
    rw [hTelescope s] at hZero
    have h12_3 := m157_add_eq_zero_of_nonneg (add_nonneg hH1_nn hH2_nn) hH3_nn hZero
    have h1_2 := m157_add_eq_zero_of_nonneg hH1_nn hH2_nn h12_3.1
    have hv2_eq : s.v2 = R.r12 * s.v1 := by
      have hSq0 : sq (R.r12 * s.v1 - s.v2) = 0 := by
        have hNum0 : (B.C1 * B.C2) * sq (R.r12 * s.v1 - s.v2) = 0 := by
          calc (B.C1 * B.C2) * sq (R.r12 * s.v1 - s.v2)
            _ = (m157_twoHeat12 B R.r12 s) * (B.C1 + sq R.r12 * B.C2) :=
                (div_mul_cancel _ hDen12Ne).symm
            _ = 0 * (B.C1 + sq R.r12 * B.C2) := by rw [h1_2.1]
            _ = 0 := zero_mul _
        apply eq_of_mul_right_cancel (ne_of_gt (OrderedField.mul_pos hC1 hC2))
        rw [mul_comm _ (B.C1 * B.C2), hNum0, zero_mul]
      exact (sub_eq_zero_iff.mp (m157_sq_eq_zero_iff.mp hSq0)).symm
    have hs1_eq : s1 = s := by
      cases s with
      | mk v1 v2 v3 =>
        show ({ v1 := m157_ratioShareVa B.C1 B.C2 R.r12 v1 v2,
                v2 := R.r12 * m157_ratioShareVa B.C1 B.C2 R.r12 v1 v2,
                v3 := v3 } : m157_Cap3State F) = { v1 := v1, v2 := v2, v3 := v3 }
        have hva : m157_ratioShareVa B.C1 B.C2 R.r12 v1 v2 = v1 := by
          show (B.C1 * v1 + R.r12 * B.C2 * v2) / (B.C1 + sq R.r12 * B.C2) = v1
          have hv2' : v2 = R.r12 * v1 := hv2_eq
          rw [hv2']
          apply (m157_div_eq_iff_mul_eq hDen12Ne).mpr
          unfold sq
          rw [add_mul]
          have hR : ((R.r12 * R.r12) * B.C2) * v1 = (R.r12 * B.C2) * (R.r12 * v1) := by
            calc ((R.r12 * R.r12) * B.C2) * v1
              _ = ((R.r12 * B.C2) * R.r12) * v1 := by
                  rw [mul_assoc R.r12 R.r12 B.C2, mul_comm R.r12 (R.r12 * B.C2)]
              _ = (R.r12 * B.C2) * (R.r12 * v1) := mul_assoc (R.r12 * B.C2) R.r12 v1
          rw [hR]
        rw [hva, ← hv2_eq]
    have hH2_s : m157_twoHeat23 B R.r23 s = 0 := by
      have h20 := h1_2.2
      rw [hs1_eq] at h20
      exact h20
    have hv3_eq : s.v3 = R.r23 * s.v2 := by
      have hSq0 : sq (R.r23 * s.v2 - s.v3) = 0 := by
        have hNum0 : (B.C2 * B.C3) * sq (R.r23 * s.v2 - s.v3) = 0 := by
          calc (B.C2 * B.C3) * sq (R.r23 * s.v2 - s.v3)
            _ = (m157_twoHeat23 B R.r23 s) * (B.C2 + sq R.r23 * B.C3) :=
                (div_mul_cancel _ hDen23Ne).symm
            _ = 0 * (B.C2 + sq R.r23 * B.C3) := by rw [hH2_s]
            _ = 0 := zero_mul _
        apply eq_of_mul_right_cancel (ne_of_gt (OrderedField.mul_pos hC2 hC3))
        rw [mul_comm _ (B.C2 * B.C3), hNum0, zero_mul]
      exact (sub_eq_zero_iff.mp (m157_sq_eq_zero_iff.mp hSq0)).symm
    have hs2_eq : s2 = s := by
      show m157_share23 B R.r23 s1 = s
      rw [hs1_eq]
      cases s with
      | mk v1 v2 v3 =>
        show ({ v1 := v1,
                v2 := m157_ratioShareVa B.C2 B.C3 R.r23 v2 v3,
                v3 := R.r23 * m157_ratioShareVa B.C2 B.C3 R.r23 v2 v3 } :
                m157_Cap3State F) = { v1 := v1, v2 := v2, v3 := v3 }
        have hvb : m157_ratioShareVa B.C2 B.C3 R.r23 v2 v3 = v2 := by
          show (B.C2 * v2 + R.r23 * B.C3 * v3) / (B.C2 + sq R.r23 * B.C3) = v2
          have hv3' : v3 = R.r23 * v2 := hv3_eq
          rw [hv3']
          apply (m157_div_eq_iff_mul_eq hDen23Ne).mpr
          unfold sq
          rw [add_mul]
          have hR : ((R.r23 * R.r23) * B.C3) * v2 = (R.r23 * B.C3) * (R.r23 * v2) := by
            calc ((R.r23 * R.r23) * B.C3) * v2
              _ = ((R.r23 * B.C3) * R.r23) * v2 := by
                  rw [mul_assoc R.r23 R.r23 B.C3, mul_comm R.r23 (R.r23 * B.C3)]
              _ = (R.r23 * B.C3) * (R.r23 * v2) := mul_assoc (R.r23 * B.C3) R.r23 v2
          rw [hR]
        rw [hvb, ← hv3_eq]
    have hH3_s : m157_twoHeat31 B R.r31 s = 0 := by
      have h30 := h12_3.2
      rw [hs2_eq] at h30
      exact h30
    have hv1_eq : s.v1 = R.r31 * s.v3 := by
      have hSq0 : sq (R.r31 * s.v3 - s.v1) = 0 := by
        have hNum0 : (B.C3 * B.C1) * sq (R.r31 * s.v3 - s.v1) = 0 := by
          calc (B.C3 * B.C1) * sq (R.r31 * s.v3 - s.v1)
            _ = (m157_twoHeat31 B R.r31 s) * (B.C3 + sq R.r31 * B.C1) :=
                (div_mul_cancel _ hDen31Ne).symm
            _ = 0 * (B.C3 + sq R.r31 * B.C1) := by rw [hH3_s]
            _ = 0 := zero_mul _
        apply eq_of_mul_right_cancel (ne_of_gt (OrderedField.mul_pos hC3 hC1))
        rw [mul_comm _ (B.C3 * B.C1), hNum0, zero_mul]
      exact (sub_eq_zero_iff.mp (m157_sq_eq_zero_iff.mp hSq0)).symm
    exact (hVacIff s).mp ⟨hv2_eq, hv3_eq, hv1_eq⟩

  have hCycleFixedVac : ∀ s : m157_Cap3State F,
      m157_holonomyCycleStep B R s = s → (s.v1 = 0 ∧ s.v2 = 0 ∧ s.v3 = 0) := by
    intro s hFix
    apply hZeroDropImpliesVac s
    rw [hFix, sub_self]

  have hStrictCycle : ∀ s : m157_Cap3State F,
      (s.v1 ≠ 0 ∨ s.v2 ≠ 0 ∨ s.v3 ≠ 0) →
      m157_cap3TwoE B (m157_holonomyCycleStep B R s) < m157_cap3TwoE B s := by
    intro s hNz
    let s1 := m157_share12 B R.r12 s
    let s2 := m157_share23 B R.r23 s1
    have hH1_nn : (0 : F) ≤ m157_twoHeat12 B R.r12 s :=
      m157_twoRatioHeat_nonneg hC1 hC2 R.r12 s.v1 s.v2
    have hH2_nn : (0 : F) ≤ m157_twoHeat23 B R.r23 s1 :=
      m157_twoRatioHeat_nonneg hC2 hC3 R.r23 s1.v2 s1.v3
    have hH3_nn : (0 : F) ≤ m157_twoHeat31 B R.r31 s2 :=
      m157_twoRatioHeat_nonneg hC3 hC1 R.r31 s2.v3 s2.v1
    have hDiff_nn : (0 : F) ≤ m157_cap3TwoE B s - m157_cap3TwoE B (m157_holonomyCycleStep B R s) := by
      rw [hTelescope s]
      exact add_nonneg (add_nonneg hH1_nn hH2_nn) hH3_nn
    cases (le_iff_lt_or_eq 0
      (m157_cap3TwoE B s - m157_cap3TwoE B (m157_holonomyCycleStep B R s))).mp hDiff_nn with
    | inl hPos => exact lt_of_sub_pos hPos
    | inr hEq0 =>
      have hVac := hZeroDropImpliesVac s hEq0.symm
      cases hNz with
      | inl h1 => exact False.elim (h1 hVac.1)
      | inr h23 =>
        cases h23 with
        | inl h2 => exact False.elim (h2 hVac.2.1)
        | inr h3 => exact False.elim (h3 hVac.2.2)

  exact ⟨hVacIff, hTelescope, hCycleFixedVac, hStrictCycle⟩

-- ============================================================================
-- PRIVATE SOS HELPER FOR UNIFORM `(3/5)^k` SYMMETRIC HOLONOMY CONTRACTION
-- ============================================================================

private theorem m157_two_eq_natF2 {F : Type u} [OrderedField F] :
    (2 : F) = m157_natF 2 := by
  show (1 : F) + 1 = (0 + 1) + 1
  rw [zero_add]



private theorem m157_one_eq_natF1 {F : Type u} [OrderedField F] :
    (1 : F) = m157_natF 1 := by
  show (1 : F) = 0 + 1
  rw [zero_add]

/-- Pure-addition integer SOS polynomial certificate (`z = 5 * v3`, `u = v1 + 2 * v2`):
    `25 * (4 u - z)^2 + (3 u + 8 z)^2 = (250 u^2 + 50 z^2) + ((38 * (2 u - z)^2 + 7 u^2) + z^2)`. -/
private theorem m157_sos_two_var_certificate {F : Type u} [OrderedField F] (u z : F) :
    m157_natF 25 * sq (m157_natF 4 * u - z) + sq (m157_natF 3 * u + m157_natF 8 * z) =
      (m157_natF 250 * sq u + m157_natF 50 * sq z) +
        ((m157_natF 38 * sq (m157_natF 2 * u - z) + m157_natF 7 * sq u) + sq z) := by
  have hDiffSq : ∀ (a k : F),
      sq (k * u - a) = (sq k * sq u + sq a) - ((2 * k) * (u * a)) := by
    intro a k
    unfold sq
    rw [sub_mul, mul_sub, mul_sub]
    have t1 : (k * u) * (k * u) = (k * k) * (u * u) := mul_mul_mul_comm k u k u
    have t2 : (k * u) * a = k * (u * a) := mul_assoc k u a
    have t3 : a * (k * u) = k * (u * a) := by
      rw [mul_comm a (k * u), mul_assoc k u a]
    have t2k : k * (u * a) + k * (u * a) = (2 * k) * (u * a) := by
      show k * (u * a) + k * (u * a) = ((1 + 1) * k) * (u * a)
      rw [add_mul (1 : F) 1 k, one_mul, add_mul k k (u * a)]
    rw [t1, t2, t3]
    rw [sub_eq_add_neg ((k * k) * (u * u) - k * (u * a)) _,
        sub_eq_add_neg ((k * k) * (u * u)) (k * (u * a)),
        sub_eq_add_neg (k * (u * a)) (a * a),
        neg_add, neg_neg,
        add_assoc ((k * k) * (u * u)) (-(k * (u * a))) (-(k * (u * a)) + a * a),
        ← add_assoc (-(k * (u * a))) (-(k * (u * a))) (a * a),
        add_comm (-(k * (u * a)) + -(k * (u * a))) (a * a),
        ← add_assoc ((k * k) * (u * u)) (a * a) (-(k * (u * a)) + -(k * (u * a))),
        ← neg_add, t2k, ← sub_eq_add_neg]
  have hSumSq : ∀ (k m : F),
      sq (k * u + m * z) = (sq k * sq u + sq m * sq z) + ((2 * (k * m)) * (u * z)) := by
    intro k m
    unfold sq
    rw [add_mul, mul_add, mul_add]
    have t1 : (k * u) * (k * u) = (k * k) * (u * u) := mul_mul_mul_comm k u k u
    have t2 : (m * z) * (m * z) = (m * m) * (z * z) := mul_mul_mul_comm m z m z
    have t12 : (k * u) * (m * z) = (k * m) * (u * z) := mul_mul_mul_comm k u m z
    have t21 : (m * z) * (k * u) = (k * m) * (u * z) := by
      rw [mul_comm (m * z) (k * u), t12]
    have t2km : (k * m) * (u * z) + (k * m) * (u * z) = (2 * (k * m)) * (u * z) := by
      show (k * m) * (u * z) + (k * m) * (u * z) = ((1 + 1) * (k * m)) * (u * z)
      rw [add_mul (1 : F) 1 (k * m), one_mul, add_mul (k * m) (k * m) (u * z)]
    rw [t1, t2, t12, t21,
        add_comm ((k * m) * (u * z)) ((m * m) * (z * z)),
        add_add_add_comm, t2km]
  -- Evaluate LHS:
  have hL :
      m157_natF 25 * sq (m157_natF 4 * u - z) + sq (m157_natF 3 * u + m157_natF 8 * z) =
      (m157_natF 409 * sq u + m157_natF 89 * sq z) - m157_natF 152 * (u * z) := by
    rw [hDiffSq z (m157_natF 4), hSumSq (m157_natF 3) (m157_natF 8)]
    rw [m157_two_eq_natF2]
    unfold sq
    rw [← m157_natF_mul 4 4, ← m157_natF_mul 2 4, ← m157_natF_mul 3 3,
        ← m157_natF_mul 8 8, ← m157_natF_mul 3 8, ← m157_natF_mul 2 (3 * 8)]
    rw [mul_sub (m157_natF 25) _ _, mul_add (m157_natF 25) _ _,
        ← mul_assoc (m157_natF 25) (m157_natF (4 * 4)) (u * u),
        ← mul_assoc (m157_natF 25) (m157_natF (2 * 4)) (u * z),
        ← m157_natF_mul 25 (4 * 4), ← m157_natF_mul 25 (2 * 4)]
    have c400 : (m157_natF (25 * (4 * 4)) : F) = m157_natF 400 := rfl
    have c200 : (m157_natF (25 * (2 * 4)) : F) = m157_natF 200 := rfl
    have c9 : (m157_natF (3 * 3) : F) = m157_natF 9 := rfl
    have c64 : (m157_natF (8 * 8) : F) = m157_natF 64 := rfl
    have c48 : (m157_natF (2 * (3 * 8)) : F) = m157_natF 48 := rfl
    rw [c400, c200, c9, c64, c48]
    have hSplit200 : (m157_natF 200 : F) * (u * z) =
        m157_natF 152 * (u * z) + m157_natF 48 * (u * z) := by
      rw [← add_mul, ← m157_natF_add 152 48]
    rw [hSplit200]
    let A := m157_natF 400 * (u * u) + m157_natF 25 * (z * z)
    let B := m157_natF 9 * (u * u) + m157_natF 64 * (z * z)
    let P := m157_natF 152 * (u * z)
    let Q := m157_natF 48 * (u * z)
    have hComb : (A - (P + Q)) + (B + Q) = (A + B) - P := by
      rw [sub_eq_add_neg A (P + Q), neg_add P Q,
          add_assoc A (-P + -Q) (B + Q),
          add_comm (-P) (-Q), add_comm B Q,
          add_add_add_comm (-Q) (-P) Q B,
          neg_add_cancel Q, zero_add,
          add_comm (-P) B, ← add_assoc A B (-P), ← sub_eq_add_neg]
    rw [hComb]
    have hAB : A + B = m157_natF 409 * (u * u) + m157_natF 89 * (z * z) := by
      unfold A B
      rw [add_add_add_comm, ← add_mul, ← add_mul,
          ← m157_natF_add 400 9, ← m157_natF_add 25 64]
    rw [hAB]
  -- Evaluate RHS:
  have hR :
      (m157_natF 250 * sq u + m157_natF 50 * sq z) +
        ((m157_natF 38 * sq (m157_natF 2 * u - z) + m157_natF 7 * sq u) + sq z) =
      (m157_natF 409 * sq u + m157_natF 89 * sq z) - m157_natF 152 * (u * z) := by
    rw [hDiffSq z (m157_natF 2), m157_two_eq_natF2]
    unfold sq
    rw [← m157_natF_mul 2 2,
        mul_sub (m157_natF 38) _ _, mul_add (m157_natF 38) _ _,
        ← mul_assoc (m157_natF 38) (m157_natF (2 * 2)) (u * u),
        ← mul_assoc (m157_natF 38) (m157_natF (2 * 2)) (u * z),
        ← m157_natF_mul 38 (2 * 2)]
    have c152 : (m157_natF (38 * (2 * 2)) : F) = m157_natF 152 := rfl
    rw [c152]
    let D := m157_natF 250 * (u * u) + m157_natF 50 * (z * z)
    let E := m157_natF 152 * (u * u) + m157_natF 38 * (z * z)
    let P := m157_natF 152 * (u * z)
    let G := m157_natF 7 * (u * u)
    let H := z * z
    have hShift : D + (((E - P) + G) + H) = ((D + E) + (G + H)) - P := by
      rw [sub_eq_add_neg E P,
          add_assoc E (-P) G, add_comm (-P) G, ← add_assoc E G (-P),
          add_assoc (E + G) (-P) H, add_comm (-P) H, ← add_assoc (E + G) H (-P),
          add_assoc E G H,
          ← add_assoc D (E + (G + H)) (-P), ← sub_eq_add_neg,
          ← add_assoc D E (G + H)]
    rw [hShift]
    have hSumCoeff : (D + E) + (G + H) =
        m157_natF 409 * (u * u) + m157_natF 89 * (z * z) := by
      have hGH : G + H = m157_natF 7 * (u * u) + m157_natF 1 * (z * z) := by
        unfold G H
        rw [← m157_one_eq_natF1, one_mul]
      rw [hGH]
      unfold D E
      rw [add_add_add_comm (m157_natF 250 * (u * u)) (m157_natF 50 * (z * z)) _ _,
          ← add_mul (m157_natF 250) (m157_natF 152) (u * u),
          ← add_mul (m157_natF 50) (m157_natF 38) (z * z),
          ← m157_natF_add 250 152, ← m157_natF_add 50 38,
          add_add_add_comm,
          ← add_mul (m157_natF (250 + 152)) (m157_natF 7) (u * u),
          ← add_mul (m157_natF (50 + 38)) (m157_natF 1) (z * z),
          ← m157_natF_add (250 + 152) 7, ← m157_natF_add (50 + 38) 1]
    rw [hSumCoeff]
  rw [hL, hR]

-- ============================================================================
-- PUBLIC THEOREM 13: SYMMETRIC `1 : 2` HOLONOMY UNIFORM `(3/5)^k` EXTINCTION
-- ============================================================================
/-- **Theorem 13 (`m157_symmetric_doubling_holonomy_uniform_geometric_energy_extinction`)**:
    On the symmetric `1 : 2` frustrated holonomy ring (`B = {C, C, C}` with `0 < C`,
    `R = {2, 2, 2}`, loop holonomy `2 * 2 * 2 = 8 ≠ 1`):
    (1) Every single round-robin cycle contracts total stored energy uniformly by at least `3 / 5`
        across **all** initial states `s`:
        `m157_natF 5 * m157_cap3TwoE B (m157_holonomyCycleStep B R s) ≤ m157_natF 3 * m157_cap3TwoE B s`,
    (2) Across `k : Nat` cycles, stored electrostatic energy decays geometrically to total vacuum
        extinction:
        `m157_powF (m157_natF 5) k * m157_cap3TwoE B (m157_holonomyCycleIter B R k s) ≤ m157_powF (m157_natF 3) k * m157_cap3TwoE B s`! -/
theorem m157_symmetric_doubling_holonomy_uniform_geometric_energy_extinction
    {F : Type u} [OrderedField F]
    {C : F} (hC : (0 : F) < C) :
    let B : m157_Cap3Bank F := { C1 := C, C2 := C, C3 := C }
    let R : m157_HolonomyRing3 F := { r12 := 2, r23 := 2, r31 := 2 }
    (∀ s : m157_Cap3State F,
      m157_natF 5 * m157_cap3TwoE B (m157_holonomyCycleStep B R s) ≤
        m157_natF 3 * m157_cap3TwoE B s) ∧
    (∀ (k : Nat) (s : m157_Cap3State F),
      m157_powF (m157_natF 5) k * m157_cap3TwoE B (m157_holonomyCycleIter B R k s) ≤
        m157_powF (m157_natF 3) k * m157_cap3TwoE B s) := by
  let B : m157_Cap3Bank F := { C1 := C, C2 := C, C3 := C }
  let R : m157_HolonomyRing3 F := { r12 := 2, r23 := 2, r31 := 2 }
  have hCne : C ≠ 0 := ne_of_gt hC
  have h5pos : (0 : F) < m157_natF 5 := m157_natF_succ_pos 4
  have h25pos : (0 : F) < m157_natF 25 := m157_natF_succ_pos 24
  have h125pos : (0 : F) < m157_natF 125 := m157_natF_succ_pos 124
  have h625pos : (0 : F) < m157_natF 625 := m157_natF_succ_pos 624
  have h3125pos : (0 : F) < m157_natF 3125 := m157_natF_succ_pos 3124
  have h5ne : (m157_natF 5 : F) ≠ 0 := ne_of_gt h5pos
  have h25ne : (m157_natF 25 : F) ≠ 0 := ne_of_gt h25pos
  have h125ne : (m157_natF 125 : F) ≠ 0 := ne_of_gt h125pos
  have h625ne : (m157_natF 625 : F) ≠ 0 := ne_of_gt h625pos
  have h3125ne : (m157_natF 3125 : F) ≠ 0 := ne_of_gt h3125pos

  have h1pSq2 : (1 : F) + sq 2 = m157_natF 5 := by
    unfold sq
    rw [m157_one_eq_natF1, m157_two_eq_natF2, ← m157_natF_mul 2 2, ← m157_natF_add 1 (2 * 2)]

  have hDenC : C + sq (2 : F) * C = C * m157_natF 5 := by
    calc C + sq (2 : F) * C
      _ = (1 + sq (2 : F)) * C := by rw [add_mul, one_mul]
      _ = m157_natF 5 * C := by rw [h1pSq2]
      _ = C * m157_natF 5 := mul_comm _ C

  have hShareVaC : ∀ (va vb : F),
      m157_ratioShareVa C C 2 va vb = (va + 2 * vb) / m157_natF 5 := by
    intro va vb
    unfold m157_ratioShareVa
    rw [hDenC]
    apply (m157_div_eq_iff_mul_eq (mul_ne_zero hCne h5ne)).mpr
    calc (C * m157_natF 5) * ((va + 2 * vb) / m157_natF 5)
      _ = C * (m157_natF 5 * ((va + 2 * vb) / m157_natF 5)) := mul_assoc C _ _
      _ = C * (va + 2 * vb) := by rw [mul_div_cancel_left _ h5ne]
      _ = C * va + 2 * C * vb := by
          rw [mul_add, ← mul_assoc C 2 vb, mul_comm C 2]

  have hHeatC : ∀ (va vb : F),
      m157_twoRatioHeat C C 2 va vb = C * (sq (2 * va - vb) / m157_natF 5) := by
    intro va vb
    unfold m157_twoRatioHeat
    rw [hDenC, m157_mul_div_assoc C (sq (2 * va - vb)) (m157_natF 5)]
    apply (m157_div_eq_iff_mul_eq (mul_ne_zero hCne h5ne)).mpr
    calc (C * m157_natF 5) * ((C * sq (2 * va - vb)) / m157_natF 5)
      _ = C * (m157_natF 5 * ((C * sq (2 * va - vb)) / m157_natF 5)) := mul_assoc C _ _
      _ = (C * C) * sq (2 * va - vb) := by
          rw [mul_div_cancel_left _ h5ne, ← mul_assoc C C _]

  have hHol8 : R.r12 * R.r23 * R.r31 ≠ 1 := by
    show ((2 : F) * 2) * 2 ≠ 1
    rw [m157_two_eq_natF2, ← m157_natF_mul 2 2, ← m157_natF_mul (2 * 2) 2, m157_one_eq_natF1]
    have h1lt8 : (m157_natF 1 : F) < m157_natF (2 * 2 * 2) := by
      have hSplit : (m157_natF (2 * 2 * 2) : F) = m157_natF 1 + m157_natF 7 :=
        m157_natF_add 1 7
      rw [hSplit]
      apply lt_of_sub_pos
      rw [add_comm (m157_natF 1) (m157_natF 7), add_sub_cancel]
      exact m157_natF_succ_pos 6
    exact ne_of_gt h1lt8

  have hTelescope :=
    (m157_frustrated_holonomy_unique_vacuum_equilibrium_and_cycle_strict_dissipation
      B R hC hC hC hHol8).2.1

  have hOneCycle : ∀ s : m157_Cap3State F,
      m157_natF 5 * m157_cap3TwoE B (m157_holonomyCycleStep B R s) ≤
        m157_natF 3 * m157_cap3TwoE B s := by
    intro s
    let u := s.v1 + 2 * s.v2
    let w := 2 * s.v1 - s.v2
    let z := m157_natF 5 * s.v3
    let s1 := m157_share12 B R.r12 s
    let s2 := m157_share23 B R.r23 s1
    let e0 := (sq s.v1 + sq s.v2) + sq s.v3

    have hE0_C : m157_cap3TwoE B s = C * e0 := by
      unfold m157_cap3TwoE e0
      show (C * sq s.v1 + C * sq s.v2) + C * sq s.v3 = C * ((sq s.v1 + sq s.v2) + sq s.v3)
      rw [mul_add C (sq s.v1 + sq s.v2) (sq s.v3), mul_add C (sq s.v1) (sq s.v2)]

    -- Compute 3125 * totalHeat / C
    have hs1_v1 : s1.v1 = u / m157_natF 5 := hShareVaC s.v1 s.v2
    have hs1_v2 : s1.v2 = (2 * u) / m157_natF 5 := by
      show 2 * m157_ratioShareVa C C 2 s.v1 s.v2 = (2 * u) / m157_natF 5
      rw [hShareVaC s.v1 s.v2, m157_mul_div_assoc]
    have hs1_v3 : s1.v3 = s.v3 := rfl

    have hMismatch2 : 2 * s1.v2 - s1.v3 = (m157_natF 4 * u - z) / m157_natF 5 := by
      rw [hs1_v2, hs1_v3, m157_mul_div_assoc 2 (2 * u) (m157_natF 5),
          ← mul_assoc (2 : F) 2 u]
      have h4 : (2 : F) * 2 = m157_natF 4 := by
        rw [m157_two_eq_natF2, ← m157_natF_mul 2 2]
      rw [h4]
      have hzDiv : s.v3 = z / m157_natF 5 := by
        unfold z
        rw [mul_comm (m157_natF 5) s.v3, mul_div_cancel_right s.v3 h5ne]
      rw [hzDiv, m157_div_sub_div_same]

    have hs2_v1 : s2.v1 = u / m157_natF 5 := hs1_v1
    have hs2_v2 : s2.v2 = (m157_natF 2 * u + m157_natF 2 * z) / m157_natF 25 := by
      show m157_ratioShareVa C C 2 s1.v2 s1.v3 = _
      rw [hShareVaC s1.v2 s1.v3, hs1_v2, hs1_v3]
      have h2v3 : 2 * s.v3 = (m157_natF 2 * z) / m157_natF 5 := by
        unfold z
        rw [m157_two_eq_natF2]
        apply (eq_div_iff_mul_eq h5ne).mpr
        calc m157_natF 5 * (m157_natF 2 * s.v3)
          _ = m157_natF 2 * (m157_natF 5 * s.v3) := by
              rw [← mul_assoc (m157_natF 5) (m157_natF 2) s.v3,
                  mul_comm (m157_natF 5) (m157_natF 2), mul_assoc]
      rw [h2v3, m157_two_eq_natF2, m157_div_add_div_same]
      apply (eq_div_iff_mul_eq h25ne).mpr
      have h25 : (m157_natF 25 : F) = m157_natF 5 * m157_natF 5 :=
        m157_natF_mul 5 5
      rw [h25, mul_assoc (m157_natF 5) (m157_natF 5) _,
          mul_div_cancel_left _ h5ne, mul_div_cancel_left _ h5ne]
    have hs2_v3 : s2.v3 = (m157_natF 4 * u + m157_natF 4 * z) / m157_natF 25 := by
      show 2 * s2.v2 = _
      rw [hs2_v2, m157_mul_div_assoc, m157_two_eq_natF2, mul_add,
          ← mul_assoc (m157_natF 2) (m157_natF 2) u,
          ← mul_assoc (m157_natF 2) (m157_natF 2) z, ← m157_natF_mul 2 2]

    have hMismatch3 : 2 * s2.v3 - s2.v1 =
        (m157_natF 3 * u + m157_natF 8 * z) / m157_natF 25 := by
      rw [hs2_v3, hs2_v1, m157_mul_div_assoc 2 _ (m157_natF 25)]
      have hs2_v1_25 : u / m157_natF 5 = (m157_natF 5 * u) / m157_natF 25 := by
        apply (m157_div_eq_iff_mul_eq h5ne).mpr
        apply eq_of_mul_right_cancel h5ne
        have h25 : (m157_natF 25 : F) = m157_natF 5 * m157_natF 5 := m157_natF_mul 5 5
        calc (m157_natF 5 * ((m157_natF 5 * u) / m157_natF 25)) * m157_natF 5
          _ = m157_natF 25 * ((m157_natF 5 * u) / m157_natF 25) := by
              rw [h25, mul_comm _ (m157_natF 5), ← mul_assoc (m157_natF 5) (m157_natF 5) _]
          _ = u * m157_natF 5 := by rw [mul_div_cancel_left _ h25ne, mul_comm]
      rw [hs2_v1_25, m157_div_sub_div_same, m157_two_eq_natF2,
          mul_add (m157_natF 2) (m157_natF 4 * u) (m157_natF 4 * z),
          ← mul_assoc (m157_natF 2) (m157_natF 4) u,
          ← mul_assoc (m157_natF 2) (m157_natF 4) z,
          ← m157_natF_mul 2 4]
      have h8sub5 : (m157_natF (2 * 4) * u + m157_natF (2 * 4) * z) - m157_natF 5 * u =
          m157_natF 3 * u + m157_natF 8 * z := by
        have r8 : (m157_natF (2 * 4) : F) = m157_natF 8 := rfl
        have h8eq : (m157_natF 8 : F) * u = m157_natF 5 * u + m157_natF 3 * u := by
          rw [← add_mul, ← m157_natF_add 5 3]
        rw [r8, h8eq, add_assoc (m157_natF 5 * u) (m157_natF 3 * u) (m157_natF 8 * z),
            add_comm (m157_natF 5 * u) _,
            sub_eq_add_neg (_ + m157_natF 5 * u) (m157_natF 5 * u),
            add_assoc, add_neg_cancel, add_zero]
      rw [h8sub5]

    have hH1 : m157_natF 3125 * m157_twoHeat12 B R.r12 s = C * (m157_natF 625 * sq w) := by
      show m157_natF 3125 * m157_twoRatioHeat C C 2 s.v1 s.v2 = C * (m157_natF 625 * sq w)
      rw [hHeatC s.v1 s.v2]
      have hSplit3125 : (m157_natF 3125 : F) = m157_natF 625 * m157_natF 5 :=
        m157_natF_mul 625 5
      calc m157_natF 3125 * (C * (sq w / m157_natF 5))
        _ = C * ((m157_natF 625 * m157_natF 5) * (sq w / m157_natF 5)) := by
            rw [← mul_assoc (m157_natF 3125) C _, mul_comm (m157_natF 3125) C,
                mul_assoc C (m157_natF 3125) _, hSplit3125]
        _ = C * (m157_natF 625 * sq w) := by
            rw [mul_assoc (m157_natF 625) (m157_natF 5) _, mul_div_cancel_left _ h5ne]

    have hH2 : m157_natF 3125 * m157_twoHeat23 B R.r23 s1 =
        C * (m157_natF 25 * sq (m157_natF 4 * u - z)) := by
      show m157_natF 3125 * m157_twoRatioHeat C C 2 s1.v2 s1.v3 = _
      rw [hHeatC s1.v2 s1.v3, hMismatch2, m157_sq_div _ h5ne]
      have hSq5 : sq (m157_natF 5 : F) = m157_natF 25 := by
        unfold sq
        exact (m157_natF_mul 5 5).symm
      rw [hSq5]
      have hDiv125 :
          (sq (m157_natF 4 * u - z) / m157_natF 25) / m157_natF 5 =
            sq (m157_natF 4 * u - z) / m157_natF 125 := by
        apply (m157_div_eq_iff_mul_eq h5ne).mpr
        apply eq_of_mul_right_cancel h25ne
        have h125 : (m157_natF 125 : F) = m157_natF 5 * m157_natF 25 := m157_natF_mul 5 25
        calc (m157_natF 5 * (sq (m157_natF 4 * u - z) / m157_natF 125)) * m157_natF 25
          _ = m157_natF 125 * (sq (m157_natF 4 * u - z) / m157_natF 125) := by
              rw [h125, mul_comm _ (m157_natF 25), ← mul_assoc (m157_natF 25) (m157_natF 5) _,
                  mul_comm (m157_natF 25) (m157_natF 5)]
          _ = (sq (m157_natF 4 * u - z) / m157_natF 25) * m157_natF 25 := by
              rw [mul_div_cancel_left _ h125ne, div_mul_cancel _ h25ne]
      rw [hDiv125]
      have hSplit3125 : (m157_natF 3125 : F) = m157_natF 25 * m157_natF 125 :=
        m157_natF_mul 25 125
      calc m157_natF 3125 * (C * (sq (m157_natF 4 * u - z) / m157_natF 125))
        _ = C * ((m157_natF 25 * m157_natF 125) * (sq (m157_natF 4 * u - z) / m157_natF 125)) := by
            rw [← mul_assoc (m157_natF 3125) C _, mul_comm (m157_natF 3125) C,
                mul_assoc C (m157_natF 3125) _, hSplit3125]
        _ = C * (m157_natF 25 * sq (m157_natF 4 * u - z)) := by
            rw [mul_assoc (m157_natF 25) (m157_natF 125) _, mul_div_cancel_left _ h125ne]

    have hH3 : m157_natF 3125 * m157_twoHeat31 B R.r31 s2 =
        C * sq (m157_natF 3 * u + m157_natF 8 * z) := by
      show m157_natF 3125 * m157_twoRatioHeat C C 2 s2.v3 s2.v1 = _
      rw [hHeatC s2.v3 s2.v1, hMismatch3, m157_sq_div _ h25ne]
      have hSq25 : sq (m157_natF 25 : F) = m157_natF 625 := by
        unfold sq
        exact (m157_natF_mul 25 25).symm
      rw [hSq25]
      have hDiv3125 :
          (sq (m157_natF 3 * u + m157_natF 8 * z) / m157_natF 625) / m157_natF 5 =
            sq (m157_natF 3 * u + m157_natF 8 * z) / m157_natF 3125 := by
        apply (m157_div_eq_iff_mul_eq h5ne).mpr
        apply eq_of_mul_right_cancel h625ne
        have h3125 : (m157_natF 3125 : F) = m157_natF 5 * m157_natF 625 := m157_natF_mul 5 625
        calc (m157_natF 5 * (sq (m157_natF 3 * u + m157_natF 8 * z) / m157_natF 3125)) * m157_natF 625
          _ = m157_natF 3125 * (sq (m157_natF 3 * u + m157_natF 8 * z) / m157_natF 3125) := by
              rw [h3125, mul_comm _ (m157_natF 625),
                  ← mul_assoc (m157_natF 625) (m157_natF 5) _,
                  mul_comm (m157_natF 625) (m157_natF 5)]
          _ = (sq (m157_natF 3 * u + m157_natF 8 * z) / m157_natF 625) * m157_natF 625 := by
              rw [mul_div_cancel_left _ h3125ne, div_mul_cancel _ h625ne]
      rw [hDiv3125]
      calc m157_natF 3125 * (C * (sq (m157_natF 3 * u + m157_natF 8 * z) / m157_natF 3125))
        _ = C * (m157_natF 3125 * (sq (m157_natF 3 * u + m157_natF 8 * z) / m157_natF 3125)) := by
            rw [← mul_assoc (m157_natF 3125) C _, mul_comm (m157_natF 3125) C, mul_assoc]
        _ = C * sq (m157_natF 3 * u + m157_natF 8 * z) := by
            rw [mul_div_cancel_left _ h3125ne]

    -- Express 1250 * E0 in terms of u, w, z:
    have hLag12 : m157_natF 5 * (sq s.v1 + sq s.v2) = sq u + sq w := by
      have hL := m157_ratio_lagrange_identity 1 1 2 s.v1 s.v2
      rw [mul_one, mul_one, one_mul, one_mul, one_mul, one_mul, one_mul, h1pSq2] at hL
      exact hL
    have h1250_E0 :
        m157_natF 1250 * m157_cap3TwoE B s =
          C * (m157_natF 250 * sq w + (m157_natF 250 * sq u + m157_natF 50 * sq z)) := by
      rw [hE0_C, ← mul_assoc (m157_natF 1250) C e0, mul_comm (m157_natF 1250) C, mul_assoc]
      have hInner : m157_natF 1250 * e0 =
          m157_natF 250 * sq w + (m157_natF 250 * sq u + m157_natF 50 * sq z) := by
        unfold e0
        have h1250 : (m157_natF 1250 : F) = m157_natF 250 * m157_natF 5 := m157_natF_mul 250 5
        have h1250_z : m157_natF 1250 * sq s.v3 = m157_natF 50 * sq z := by
          unfold z
          rw [m157_sq_mul (m157_natF 5) s.v3]
          have hSq5 : sq (m157_natF 5 : F) = m157_natF 25 := by
            unfold sq
            exact (m157_natF_mul 5 5).symm
          rw [hSq5, ← mul_assoc (m157_natF 50) (m157_natF 25) (sq s.v3),
              ← m157_natF_mul 50 25]
        rw [mul_add (m157_natF 1250) (sq s.v1 + sq s.v2) (sq s.v3), h1250_z,
            h1250, mul_assoc (m157_natF 250) (m157_natF 5) (sq s.v1 + sq s.v2),
            hLag12, mul_add (m157_natF 250) (sq u) (sq w),
            add_comm (m157_natF 250 * sq u) (m157_natF 250 * sq w), add_assoc]
      rw [hInner]

    -- Combine 3125 * (E0 - E3) - 1250 * E0 ≥ 0:
    let remSOS :=
      m157_natF 375 * sq w +
        ((m157_natF 38 * sq (m157_natF 2 * u - z) + m157_natF 7 * sq u) + sq z)
    have hRemNonneg : (0 : F) ≤ C * remSOS := by
      have hw_nn : (0 : F) ≤ m157_natF 375 * sq w :=
        mul_nonneg (le_of_lt (m157_natF_succ_pos 374)) (sq_nonneg w)
      have h38_nn : (0 : F) ≤ m157_natF 38 * sq (m157_natF 2 * u - z) :=
        mul_nonneg (le_of_lt (m157_natF_succ_pos 37)) (sq_nonneg _)
      have h7_nn : (0 : F) ≤ m157_natF 7 * sq u :=
        mul_nonneg (le_of_lt (m157_natF_succ_pos 6)) (sq_nonneg u)
      exact mul_nonneg (le_of_lt hC)
        (add_nonneg hw_nn (add_nonneg (add_nonneg h38_nn h7_nn) (sq_nonneg z)))

    have hExactSOS :
        m157_natF 625 * (m157_natF 3 * m157_cap3TwoE B s -
          m157_natF 5 * m157_cap3TwoE B (m157_holonomyCycleStep B R s)) = C * remSOS := by
      let E0 := m157_cap3TwoE B s
      let E3 := m157_cap3TwoE B (m157_holonomyCycleStep B R s)
      have hLHS_id :
          m157_natF 625 * (m157_natF 3 * E0 - m157_natF 5 * E3) =
            m157_natF 3125 * (E0 - E3) - m157_natF 1250 * E0 := by
        rw [mul_sub, ← mul_assoc (m157_natF 625) (m157_natF 3) E0,
            ← mul_assoc (m157_natF 625) (m157_natF 5) E3,
            ← m157_natF_mul 625 3, ← m157_natF_mul 625 5]
        have r1875 : (m157_natF (625 * 3) : F) = m157_natF 1875 := rfl
        have r3125 : (m157_natF (625 * 5) : F) = m157_natF 3125 := rfl
        rw [r1875, r3125, mul_sub (m157_natF 3125) E0 E3]
        have h3125_split : (m157_natF 3125 : F) * E0 =
            m157_natF 1875 * E0 + m157_natF 1250 * E0 := by
          rw [← add_mul, ← m157_natF_add 1875 1250]
        rw [h3125_split, sub_eq_add_neg (_ + m157_natF 1250 * E0) (m157_natF 3125 * E3),
            sub_eq_add_neg (_ + -(m157_natF 3125 * E3)) (m157_natF 1250 * E0),
            add_assoc (m157_natF 1875 * E0) (m157_natF 1250 * E0) _,
            add_comm (m157_natF 1250 * E0) (-(m157_natF 3125 * E3)),
            ← add_assoc (m157_natF 1875 * E0) (-(m157_natF 3125 * E3)) (m157_natF 1250 * E0),
            add_assoc (_ + _) (m157_natF 1250 * E0) (-(m157_natF 1250 * E0)),
            add_neg_cancel, add_zero, ← sub_eq_add_neg]
      rw [hLHS_id]
      have h3125_drop :
          m157_natF 3125 * (E0 - E3) =
            m157_natF 1250 * E0 + C * remSOS := by
        show m157_natF 3125 * (m157_cap3TwoE B s - m157_cap3TwoE B (m157_holonomyCycleStep B R s)) = _
        rw [hTelescope s, mul_add, mul_add, hH1, hH2, hH3, h1250_E0]
        rw [← mul_add C (m157_natF 625 * sq w) _,
            ← mul_add C _ (sq (m157_natF 3 * u + m157_natF 8 * z)),
            ← mul_add C _ remSOS]
        have hPoly :
            (m157_natF 625 * sq w + m157_natF 25 * sq (m157_natF 4 * u - z)) +
              sq (m157_natF 3 * u + m157_natF 8 * z) =
            (m157_natF 250 * sq w + (m157_natF 250 * sq u + m157_natF 50 * sq z)) + remSOS := by
          rw [add_assoc (m157_natF 625 * sq w) _ _, m157_sos_two_var_certificate u z]
          unfold remSOS
          have h625_split : (m157_natF 625 : F) * sq w =
              m157_natF 250 * sq w + m157_natF 375 * sq w := by
            rw [← add_mul, ← m157_natF_add 250 375]
          rw [h625_split, add_add_add_comm]
        rw [hPoly]
      rw [h3125_drop, add_comm (m157_natF 1250 * E0) (C * remSOS), add_sub_cancel]

    apply hyst_sub_nonneg_iff.mp
    have hDiv :
        m157_natF 3 * m157_cap3TwoE B s -
          m157_natF 5 * m157_cap3TwoE B (m157_holonomyCycleStep B R s) =
        (C * remSOS) / m157_natF 625 :=
      (eq_div_iff_mul_eq h625ne).mpr hExactSOS
    rw [hDiv, div_eq_mul_inv]
    exact mul_nonneg hRemNonneg (le_of_lt (inv_pos h625pos))

  have hAllK : ∀ (k : Nat) (s : m157_Cap3State F),
      m157_powF (m157_natF 5) k * m157_cap3TwoE B (m157_holonomyCycleIter B R k s) ≤
        m157_powF (m157_natF 3) k * m157_cap3TwoE B s := by
    intro k
    induction k with
    | zero =>
      intro s
      show (1 : F) * m157_cap3TwoE B s ≤ 1 * m157_cap3TwoE B s
      exact le_refl _
    | succ k ih =>
      intro s
      show (m157_natF 5 * m157_powF (m157_natF 5) k) *
             m157_cap3TwoE B (m157_holonomyCycleStep B R (m157_holonomyCycleIter B R k s)) ≤
           (m157_natF 3 * m157_powF (m157_natF 3) k) * m157_cap3TwoE B s
      let sk := m157_holonomyCycleIter B R k s
      have hStep := hOneCycle sk
      have hPow5_nn : (0 : F) ≤ m157_powF (m157_natF 5) k :=
        le_of_lt (m157_powF_pos h5pos k)
      have h3_nn : (0 : F) ≤ m157_natF 3 := le_of_lt (m157_natF_succ_pos 2)
      have h1 :
          (m157_natF 5 * m157_powF (m157_natF 5) k) *
            m157_cap3TwoE B (m157_holonomyCycleStep B R sk) ≤
          m157_natF 3 * (m157_powF (m157_natF 5) k * m157_cap3TwoE B sk) := by
        have hA := m157_mul_le_mul_of_nonneg_left hStep hPow5_nn
        have hL : (m157_natF 5 * m157_powF (m157_natF 5) k) *
            m157_cap3TwoE B (m157_holonomyCycleStep B R sk) =
            m157_powF (m157_natF 5) k *
              (m157_natF 5 * m157_cap3TwoE B (m157_holonomyCycleStep B R sk)) := by
          rw [mul_comm (m157_natF 5) (m157_powF (m157_natF 5) k), mul_assoc]
        have hR : m157_powF (m157_natF 5) k * (m157_natF 3 * m157_cap3TwoE B sk) =
            m157_natF 3 * (m157_powF (m157_natF 5) k * m157_cap3TwoE B sk) := by
          rw [← mul_assoc (m157_powF (m157_natF 5) k) (m157_natF 3) _,
              mul_comm (m157_powF (m157_natF 5) k) (m157_natF 3), mul_assoc]
        rw [hL, ← hR]
        exact hA
      have h2 :
          m157_natF 3 * (m157_powF (m157_natF 5) k * m157_cap3TwoE B sk) ≤
          (m157_natF 3 * m157_powF (m157_natF 3) k) * m157_cap3TwoE B s := by
        rw [mul_assoc (m157_natF 3) (m157_powF (m157_natF 3) k) _]
        exact m157_mul_le_mul_of_nonneg_left (ih s) h3_nn
      exact hyst_le_trans h1 h2

  exact ⟨hOneCycle, hAllK⟩

-- ============================================================================
-- PUBLIC THEOREM 14: DUAL 3-NODE SMES TAPPED-AUTOTRANSFORMER HOLONOMY RING IFF
-- ============================================================================
/-- **Theorem 14 (`m157_dual_smes_frustrated_holonomy_destroys_all_linear_flux_laws_iff`)**:
    Magnetic Dual of the Frustrated Gauge-Holonomy Theorem on a 3-node superconducting SMES
    inductor ring `(L1, L2, L3 > 0)` coupled by `r12, r23, r31 > 0` tapped autotransformers:
    (1) A non-zero linear magnetic-flux conservation law `w1 * Phi1 + w2 * Phi2 + w3 * Phi3`
        conserved across `smesShare12`, `smesShare23`, and `smesShare31` exists **if and only if**
        `r12 * r23 * r31 = 1`!
    (2) Whenever `r12 * r23 * r31 ≠ 1`, every conserved linear flux law vanishes
        (`w1 = 0 ∧ w2 = 0 ∧ w3 = 0`), and every non-zero current state strictly dissipates
        magnetic energy in one round-robin cycle toward the unique zero-flux vacuum `(0, 0, 0)`! -/
theorem m157_dual_smes_frustrated_holonomy_destroys_all_linear_flux_laws_iff
    {F : Type u} [OrderedField F]
    (B : m157_Smes3Bank F) (R : m157_HolonomyRing3 F)
    (hL1 : (0 : F) < B.L1) (hL2 : (0 : F) < B.L2) (hL3 : (0 : F) < B.L3)
    (hr12 : (0 : F) < R.r12) (hr23 : (0 : F) < R.r23) (hr31 : (0 : F) < R.r31) :
    ((∃ w1 w2 w3 : F,
        (w1 ≠ 0 ∨ w2 ≠ 0 ∨ w3 ≠ 0) ∧
        (∀ s : m157_Smes3State F,
          m157_smes3LinearFluxLaw B w1 w2 w3 (m157_smesShare12 B R.r12 s) =
            m157_smes3LinearFluxLaw B w1 w2 w3 s ∧
          m157_smes3LinearFluxLaw B w1 w2 w3 (m157_smesShare23 B R.r23 s) =
            m157_smes3LinearFluxLaw B w1 w2 w3 s ∧
          m157_smes3LinearFluxLaw B w1 w2 w3 (m157_smesShare31 B R.r31 s) =
            m157_smes3LinearFluxLaw B w1 w2 w3 s)) ↔
      R.r12 * R.r23 * R.r31 = 1) ∧
    (R.r12 * R.r23 * R.r31 ≠ 1 →
      ∀ s : m157_Smes3State F,
        (s.i1 ≠ 0 ∨ s.i2 ≠ 0 ∨ s.i3 ≠ 0) →
        m157_smes3TwoMagE B (m157_smesHolonomyCycleStep B R s) < m157_smes3TwoMagE B s) := by
  let Bc := m157_smesToCapBank B
  have hCapIff := (m157_frustrated_holonomy_destroys_all_linear_conservation_laws_iff
    Bc R hL1 hL2 hL3 hr12 hr23 hr31).1
  have hSmesIff :
      (∃ w1 w2 w3 : F,
        (w1 ≠ 0 ∨ w2 ≠ 0 ∨ w3 ≠ 0) ∧
        (∀ s : m157_Smes3State F,
          m157_smes3LinearFluxLaw B w1 w2 w3 (m157_smesShare12 B R.r12 s) =
            m157_smes3LinearFluxLaw B w1 w2 w3 s ∧
          m157_smes3LinearFluxLaw B w1 w2 w3 (m157_smesShare23 B R.r23 s) =
            m157_smes3LinearFluxLaw B w1 w2 w3 s ∧
          m157_smes3LinearFluxLaw B w1 w2 w3 (m157_smesShare31 B R.r31 s) =
            m157_smes3LinearFluxLaw B w1 w2 w3 s)) ↔
      R.r12 * R.r23 * R.r31 = 1 := by
    constructor
    · intro hEx
      cases hEx with
      | intro w1 hEx2 =>
        cases hEx2 with
        | intro w2 hEx3 =>
          cases hEx3 with
          | intro w3 hP =>
            apply hCapIff.mp
            exact ⟨w1, w2, w3, hP.1, fun sc => hP.2 (m157_capToSmesState sc)⟩
    · intro hHol
      cases hCapIff.mpr hHol with
      | intro w1 hEx2 =>
        cases hEx2 with
        | intro w2 hEx3 =>
          cases hEx3 with
          | intro w3 hP =>
            exact ⟨w1, w2, w3, hP.1, fun ss => hP.2 (m157_smesToCapState ss)⟩
  have hStrictMag :
      R.r12 * R.r23 * R.r31 ≠ 1 →
        ∀ s : m157_Smes3State F,
          (s.i1 ≠ 0 ∨ s.i2 ≠ 0 ∨ s.i3 ≠ 0) →
          m157_smes3TwoMagE B (m157_smesHolonomyCycleStep B R s) < m157_smes3TwoMagE B s := by
    intro hFrust s hNz
    exact (m157_frustrated_holonomy_unique_vacuum_equilibrium_and_cycle_strict_dissipation
      Bc R hL1 hL2 hL3 hFrust).2.2.2 (m157_smesToCapState s) hNz
  exact ⟨hSmesIff, hStrictMag⟩

-- ============================================================================
-- PUBLIC THEOREM 15: RATIONAL MASTER WITNESS (CHARGE, TREE, CYCLE & SMES FLUX)
-- ============================================================================
/-- **Theorem 15 (`m157_frustrated_holonomy_charge_flux_breaking_master_witness`)**:
    Complete concrete rational hardware witness over any `OrderedField F` for
    `r12 = r23 = r31 = 2` (holonomy `2 * 2 * 2 = 8 ≠ 1`), `C1 = C2 = C3 = 1` (and dual
    `L1 = L2 = L3 = 1`), from initial state `s0 = (5, 0, 0)`:
    (1) Loop gauge holonomy `R.r12 * R.r23 * R.r31 = m157_natF 8 ≠ 1`, destroying ALL non-trivial
        linear charge and SMES magnetic-flux conservation laws (`w1 = 0 ∧ w2 = 0 ∧ w3 = 0`);
    (2) Step-by-step exact trajectory from `(5, 0, 0)`:
        - `s1 = S_12(2)(s0) = (1, 2, 0)`: raw charge breaks `5 → 3`, open-tree gauge charge
          `I_tree = q1 + 2 q2 + 4 q3` stays `5`, twice-energy drops `25 → 5`;
        - `s2 = S_23(2)(s1) = (1, 2/5, 4/5)`: raw charge breaks `3 → 11/5`, open-tree gauge
          charge `I_tree` STILL stays `5`, twice-energy drops `5 → 9/5`;
        - `s3 = S_31(2)(s2) = holonomyCycleStep s0 = (28/25, 2/5, 14/25)`: closing the frustrated
          loop breaks raw charge to `52/25`, SHATTERS the open-tree invariant `I_tree` from
          `5` to `104/25 ≠ 5`, and contracts twice-energy to `216/125 < 25` (`93.088%` energy
          dissipation in 1 cycle!);
    (3) Passive Charge-Multiplication Witness on `(0, 5)` with `r = 2, C = 1`: raw total charge
        strictly INCREASES `5 → 6` while twice-energy strictly DECREASES `25 → 20`;
    (4) Dual Tapped-Autotransformer SMES Inductor Ring `L1 = L2 = L3 = 1` from `(5, 0, 0)`:
        raw magnetic flux breaks `5 → 52/25` and twice-magnetic-energy drops `25 → 216/125`! -/
theorem m157_frustrated_holonomy_charge_flux_breaking_master_witness
    {F : Type u} [OrderedField F] :
    let B : m157_Cap3Bank F := { C1 := 1, C2 := 1, C3 := 1 }
    let Bs : m157_Smes3Bank F := { L1 := 1, L2 := 1, L3 := 1 }
    let R : m157_HolonomyRing3 F := { r12 := 2, r23 := 2, r31 := 2 }
    let s0 : m157_Cap3State F := { v1 := m157_natF 5, v2 := 0, v3 := 0 }
    let s1 := m157_share12 B R.r12 s0
    let s2 := m157_share23 B R.r23 s1
    let s3 := m157_holonomyCycleStep B R s0
    let sm0 : m157_Smes3State F := { i1 := m157_natF 5, i2 := 0, i3 := 0 }
    let sm3 := m157_smesHolonomyCycleStep Bs R sm0
    -- (1) Non-unit loop holonomy 8 ≠ 1 & destruction of all linear conservation laws
    m157_holonomyLoop R = m157_natF 8 ∧
    m157_holonomyLoop R ≠ 1 ∧
    ¬ (∃ w1 w2 w3 : F,
        (w1 ≠ 0 ∨ w2 ≠ 0 ∨ w3 ≠ 0) ∧
        (∀ s : m157_Cap3State F,
          m157_cap3LinearLaw B w1 w2 w3 (m157_share12 B R.r12 s) = m157_cap3LinearLaw B w1 w2 w3 s ∧
          m157_cap3LinearLaw B w1 w2 w3 (m157_share23 B R.r23 s) = m157_cap3LinearLaw B w1 w2 w3 s ∧
          m157_cap3LinearLaw B w1 w2 w3 (m157_share31 B R.r31 s) = m157_cap3LinearLaw B w1 w2 w3 s)) ∧
    -- (2) Exact 3-step trajectory from (5, 0, 0) -> (1, 2, 0) -> (1, 2/5, 4/5) -> (28/25, 2/5, 14/25)
    m157_cap3RawQ B s0 = m157_natF 5 ∧
    m157_cap3TwoE B s0 = m157_natF 25 ∧
    s1.v1 = 1 ∧ s1.v2 = 2 ∧ s1.v3 = 0 ∧
    m157_cap3RawQ B s1 = m157_natF 3 ∧
    m157_treeGaugeCharge B R.r12 R.r23 s1 = m157_natF 5 ∧
    m157_cap3TwoE B s1 = m157_natF 5 ∧
    s2.v1 = 1 ∧ s2.v2 = m157_natF 2 / m157_natF 5 ∧ s2.v3 = m157_natF 4 / m157_natF 5 ∧
    m157_cap3RawQ B s2 = m157_natF 11 / m157_natF 5 ∧
    m157_treeGaugeCharge B R.r12 R.r23 s2 = m157_natF 5 ∧
    m157_cap3TwoE B s2 = m157_natF 9 / m157_natF 5 ∧
    s3.v1 = m157_natF 28 / m157_natF 25 ∧
    s3.v2 = m157_natF 2 / m157_natF 5 ∧
    s3.v3 = m157_natF 14 / m157_natF 25 ∧
    m157_cap3RawQ B s3 = m157_natF 52 / m157_natF 25 ∧
    m157_treeGaugeCharge B R.r12 R.r23 s3 = m157_natF 104 / m157_natF 25 ∧
    m157_treeGaugeCharge B R.r12 R.r23 s3 ≠ m157_treeGaugeCharge B R.r12 R.r23 s0 ∧
    m157_cap3TwoE B s3 = m157_natF 216 / m157_natF 125 ∧
    m157_cap3TwoE B s3 < m157_cap3TwoE B s0 ∧
    -- (3) Passive charge multiplication witness on (0, 5) -> (2, 4): Q increases 5 -> 6 while 2E drops 25 -> 20
    m157_rawPairCharge (1 : F) 1
      (m157_ratioShareVa 1 1 2 0 (m157_natF 5))
      (m157_ratioShareVb 1 1 2 0 (m157_natF 5)) = m157_natF 6 ∧
    m157_twoPairE (1 : F) 1
      (m157_ratioShareVa 1 1 2 0 (m157_natF 5))
      (m157_ratioShareVb 1 1 2 0 (m157_natF 5)) = m157_natF 20 ∧
    -- (4) Dual tapped-autotransformer SMES magnetic flux breaking & energy contraction
    m157_smes3RawFlux Bs sm0 = m157_natF 5 ∧
    m157_smes3RawFlux Bs sm3 = m157_natF 52 / m157_natF 25 ∧
    m157_smes3TwoMagE Bs sm3 = m157_natF 216 / m157_natF 125 := by
  let B : m157_Cap3Bank F := { C1 := 1, C2 := 1, C3 := 1 }
  let Bs : m157_Smes3Bank F := { L1 := 1, L2 := 1, L3 := 1 }
  let R : m157_HolonomyRing3 F := { r12 := 2, r23 := 2, r31 := 2 }
  let s0 : m157_Cap3State F := { v1 := m157_natF 5, v2 := 0, v3 := 0 }
  let s1 := m157_share12 B R.r12 s0
  let s2 := m157_share23 B R.r23 s1
  let s3 := m157_holonomyCycleStep B R s0
  let sm0 : m157_Smes3State F := { i1 := m157_natF 5, i2 := 0, i3 := 0 }
  let sm3 := m157_smesHolonomyCycleStep Bs R sm0

  have h1pos : (0 : F) < 1 := OrderedField.zero_lt_one
  have h2pos : (0 : F) < 2 := two_pos
  have h5pos : (0 : F) < m157_natF 5 := m157_natF_succ_pos 4
  have h25pos : (0 : F) < m157_natF 25 := m157_natF_succ_pos 24
  have h125pos : (0 : F) < m157_natF 125 := m157_natF_succ_pos 124
  have h625pos : (0 : F) < m157_natF 625 := m157_natF_succ_pos 624
  have h5ne : (m157_natF 5 : F) ≠ 0 := ne_of_gt h5pos
  have h25ne : (m157_natF 25 : F) ≠ 0 := ne_of_gt h25pos
  have h125ne : (m157_natF 125 : F) ≠ 0 := ne_of_gt h125pos
  have h625ne : (m157_natF 625 : F) ≠ 0 := ne_of_gt h625pos

  have hDen5 : (1 : F) + sq 2 * 1 = m157_natF 5 := by
    rw [mul_one]
    unfold sq
    rw [m157_one_eq_natF1, m157_two_eq_natF2, ← m157_natF_mul 2 2, ← m157_natF_add 1 (2 * 2)]

  have hHol8 : m157_holonomyLoop R = m157_natF 8 := by
    show ((2 : F) * 2) * 2 = m157_natF 8
    rw [m157_two_eq_natF2, ← m157_natF_mul 2 2, ← m157_natF_mul (2 * 2) 2]

  have hHolNe1 : m157_holonomyLoop R ≠ 1 := by
    rw [hHol8, m157_one_eq_natF1]
    have h1lt8 : (m157_natF 1 : F) < m157_natF 8 := by
      have hSplit : (m157_natF 8 : F) = m157_natF 1 + m157_natF 7 := m157_natF_add 1 7
      rw [hSplit]
      apply lt_of_sub_pos
      rw [add_comm (m157_natF 1) (m157_natF 7), add_sub_cancel]
      exact m157_natF_succ_pos 6
    exact ne_of_gt h1lt8

  have hNoLaw :
      ¬ (∃ w1 w2 w3 : F,
        (w1 ≠ 0 ∨ w2 ≠ 0 ∨ w3 ≠ 0) ∧
        (∀ s : m157_Cap3State F,
          m157_cap3LinearLaw B w1 w2 w3 (m157_share12 B R.r12 s) = m157_cap3LinearLaw B w1 w2 w3 s ∧
          m157_cap3LinearLaw B w1 w2 w3 (m157_share23 B R.r23 s) = m157_cap3LinearLaw B w1 w2 w3 s ∧
          m157_cap3LinearLaw B w1 w2 w3 (m157_share31 B R.r31 s) = m157_cap3LinearLaw B w1 w2 w3 s)) := by
    intro hEx
    have hEq1 := (m157_frustrated_holonomy_destroys_all_linear_conservation_laws_iff
      B R h1pos h1pos h1pos h2pos h2pos h2pos).1.mp hEx
    exact hHolNe1 hEq1

  have hSq0 : sq (0 : F) = 0 := m157_sq_eq_zero_iff.mpr rfl

  have hQ0 : m157_cap3RawQ B s0 = m157_natF 5 := by
    show ((1 * m157_natF 5 + 1 * 0) + 1 * 0) = m157_natF 5
    rw [one_mul, mul_zero, add_zero, add_zero]

  have hI0 : m157_treeGaugeCharge B R.r12 R.r23 s0 = m157_natF 5 := by
    show ((1 * m157_natF 5 + 2 * (1 * 0)) + (2 * 2) * (1 * 0)) = m157_natF 5
    rw [one_mul, mul_zero, mul_zero, mul_zero, add_zero, add_zero]

  have hE0 : m157_cap3TwoE B s0 = m157_natF 25 := by
    show ((1 * sq (m157_natF 5) + 1 * sq 0) + 1 * sq 0) = m157_natF 25
    rw [one_mul, hSq0, mul_zero, add_zero, add_zero]
    unfold sq
    rw [← m157_natF_mul 5 5]

  -- Step 1: s1 = (1, 2, 0)
  have hs1_v1 : s1.v1 = 1 := by
    show (1 * m157_natF 5 + 2 * 1 * 0) / (1 + sq 2 * 1) = 1
    rw [one_mul, mul_zero, add_zero, hDen5, div_eq_mul_inv]
    exact mul_inv_cancel h5ne

  have hs1_v2 : s1.v2 = 2 := by
    show 2 * s1.v1 = 2
    rw [hs1_v1, mul_one]

  have hs1_v3 : s1.v3 = 0 := rfl

  have hQ1 : m157_cap3RawQ B s1 = m157_natF 3 := by
    unfold m157_cap3RawQ
    rw [hs1_v1, hs1_v2, hs1_v3]
    show ((1 : F) * 1 + 1 * 2) + 1 * 0 = m157_natF 3
    rw [one_mul, one_mul, mul_zero, add_zero, m157_one_eq_natF1, m157_two_eq_natF2,
        ← m157_natF_add 1 2]

  have hTreeCons := m157_open_tree_gauge_weighted_charge_conservation_all_schedules
    B R.r12 R.r23 h1pos h1pos h1pos

  have hI1 : m157_treeGaugeCharge B R.r12 R.r23 s1 = m157_natF 5 := by
    rw [hTreeCons.1 s0, hI0]

  have hE1_clean : m157_cap3TwoE B s1 = m157_natF 5 := by
    unfold m157_cap3TwoE
    rw [hs1_v1, hs1_v2, hs1_v3]
    show ((1 : F) * sq 1 + 1 * sq 2) + 1 * sq 0 = m157_natF 5
    rw [one_mul, one_mul, hSq0, mul_zero, add_zero]
    unfold sq
    rw [mul_one, m157_one_eq_natF1, m157_two_eq_natF2,
        ← m157_natF_mul 2 2, ← m157_natF_add 1 (2 * 2)]

  -- Step 2: s2 = (1, 2/5, 4/5)
  have hs2_v1 : s2.v1 = 1 := hs1_v1

  have hs2_v2 : s2.v2 = m157_natF 2 / m157_natF 5 := by
    show (1 * s1.v2 + 2 * 1 * s1.v3) / (1 + sq 2 * 1) = m157_natF 2 / m157_natF 5
    rw [hs1_v2, hs1_v3, one_mul, mul_zero, add_zero, hDen5, m157_two_eq_natF2]

  have hs2_v3 : s2.v3 = m157_natF 4 / m157_natF 5 := by
    show 2 * s2.v2 = m157_natF 4 / m157_natF 5
    rw [hs2_v2, m157_mul_div_assoc, m157_two_eq_natF2, ← m157_natF_mul 2 2]

  have hQ2 : m157_cap3RawQ B s2 = m157_natF 11 / m157_natF 5 := by
    unfold m157_cap3RawQ
    rw [hs2_v1, hs2_v2, hs2_v3]
    show ((1 : F) * 1 + 1 * (m157_natF 2 / m157_natF 5)) +
           1 * (m157_natF 4 / m157_natF 5) = m157_natF 11 / m157_natF 5
    rw [one_mul, one_mul, one_mul]
    have h1as5 : (1 : F) = m157_natF 5 / m157_natF 5 := by
      rw [div_eq_mul_inv]
      exact (mul_inv_cancel h5ne).symm
    rw [h1as5, m157_div_add_div_same, m157_div_add_div_same,
        ← m157_natF_add 5 2, ← m157_natF_add (5 + 2) 4]

  have hI2 : m157_treeGaugeCharge B R.r12 R.r23 s2 = m157_natF 5 := by
    rw [hTreeCons.2.1 s1, hI1]

  have hE2 : m157_cap3TwoE B s2 = m157_natF 9 / m157_natF 5 := by
    unfold m157_cap3TwoE
    rw [hs2_v1, hs2_v2, hs2_v3]
    show ((1 : F) * sq 1 + 1 * sq (m157_natF 2 / m157_natF 5)) +
           1 * sq (m157_natF 4 / m157_natF 5) = m157_natF 9 / m157_natF 5
    rw [one_mul, one_mul, one_mul, m157_sq_div _ h5ne, m157_sq_div _ h5ne]
    unfold sq
    rw [mul_one, ← m157_natF_mul 5 5, ← m157_natF_mul 2 2, ← m157_natF_mul 4 4]
    have r25 : (m157_natF (5 * 5) : F) = m157_natF 25 := rfl
    rw [r25]
    have h1as25 : (1 : F) = m157_natF 25 / m157_natF 25 := by
      rw [div_eq_mul_inv]
      exact (mul_inv_cancel h25ne).symm
    rw [h1as25, m157_div_add_div_same, m157_div_add_div_same,
        ← m157_natF_add 25 (2 * 2), ← m157_natF_add (25 + 2 * 2) (4 * 4)]
    have r45 : (m157_natF ((25 + 2 * 2) + 4 * 4) : F) = m157_natF 45 := rfl
    rw [r45]
    apply (m157_div_eq_iff_mul_eq h25ne).mpr
    apply eq_of_mul_right_cancel h5ne
    calc (m157_natF 25 * (m157_natF 9 / m157_natF 5)) * m157_natF 5
      _ = m157_natF 25 * ((m157_natF 9 / m157_natF 5) * m157_natF 5) := mul_assoc _ _ _
      _ = m157_natF 25 * m157_natF 9 := by rw [div_mul_cancel _ h5ne]
      _ = m157_natF 45 * m157_natF 5 := by
          rw [← m157_natF_mul 25 9, ← m157_natF_mul 45 5]

  -- Step 3: s3 = (28/25, 2/5, 14/25)
  have hs3_v3 : s3.v3 = m157_natF 14 / m157_natF 25 := by
    show (1 * s2.v3 + 2 * 1 * s2.v1) / (1 + sq 2 * 1) = m157_natF 14 / m157_natF 25
    rw [hs2_v3, hs2_v1, one_mul, mul_one, mul_one, hDen5]
    have h2as10 : (2 : F) = m157_natF 10 / m157_natF 5 := by
      rw [m157_two_eq_natF2]
      apply (eq_div_iff_mul_eq h5ne).mpr
      rw [← m157_natF_mul 5 2]
    rw [h2as10, m157_div_add_div_same, ← m157_natF_add 4 10]
    have r14 : (m157_natF (4 + 10) : F) = m157_natF 14 := rfl
    rw [r14]
    apply (m157_div_eq_iff_mul_eq h5ne).mpr
    apply eq_of_mul_right_cancel h5ne
    have h25 : (m157_natF 25 : F) = m157_natF 5 * m157_natF 5 := m157_natF_mul 5 5
    calc (m157_natF 5 * (m157_natF 14 / m157_natF 25)) * m157_natF 5
      _ = m157_natF 25 * (m157_natF 14 / m157_natF 25) := by
          rw [h25, mul_comm _ (m157_natF 5), ← mul_assoc (m157_natF 5) (m157_natF 5) _]
      _ = (m157_natF 14 / m157_natF 5) * m157_natF 5 := by
          rw [mul_div_cancel_left _ h25ne, div_mul_cancel _ h5ne]

  have hs3_v1 : s3.v1 = m157_natF 28 / m157_natF 25 := by
    show 2 * s3.v3 = m157_natF 28 / m157_natF 25
    rw [hs3_v3, m157_mul_div_assoc, m157_two_eq_natF2, ← m157_natF_mul 2 14]

  have hs3_v2 : s3.v2 = m157_natF 2 / m157_natF 5 := hs2_v2

  have hs3_v2_25 : s3.v2 = m157_natF 10 / m157_natF 25 := by
    rw [hs3_v2]
    apply (eq_div_iff_mul_eq h25ne).mpr
    apply eq_of_mul_right_cancel h5ne
    calc (m157_natF 25 * (m157_natF 2 / m157_natF 5)) * m157_natF 5
      _ = m157_natF 25 * ((m157_natF 2 / m157_natF 5) * m157_natF 5) := mul_assoc _ _ _
      _ = m157_natF 25 * m157_natF 2 := by rw [div_mul_cancel _ h5ne]
      _ = m157_natF 10 * m157_natF 5 := by
          rw [← m157_natF_mul 25 2, ← m157_natF_mul 10 5]

  have hQ3 : m157_cap3RawQ B s3 = m157_natF 52 / m157_natF 25 := by
    unfold m157_cap3RawQ
    rw [hs3_v1, hs3_v2_25, hs3_v3]
    show ((1 : F) * (m157_natF 28 / m157_natF 25) + 1 * (m157_natF 10 / m157_natF 25)) +
           1 * (m157_natF 14 / m157_natF 25) = m157_natF 52 / m157_natF 25
    rw [one_mul, one_mul, one_mul, m157_div_add_div_same, m157_div_add_div_same,
        ← m157_natF_add 28 10, ← m157_natF_add (28 + 10) 14]

  have hI3 : m157_treeGaugeCharge B R.r12 R.r23 s3 = m157_natF 104 / m157_natF 25 := by
    unfold m157_treeGaugeCharge
    rw [hs3_v1, hs3_v2_25, hs3_v3]
    show ((1 : F) * (m157_natF 28 / m157_natF 25) +
            2 * (1 * (m157_natF 10 / m157_natF 25))) +
          (2 * 2) * (1 * (m157_natF 14 / m157_natF 25)) = m157_natF 104 / m157_natF 25
    rw [one_mul, one_mul, one_mul, m157_mul_div_assoc, m157_mul_div_assoc,
        m157_two_eq_natF2, ← m157_natF_mul 2 10, ← m157_natF_mul 2 2,
        ← m157_natF_mul (2 * 2) 14, m157_div_add_div_same, m157_div_add_div_same,
        ← m157_natF_add 28 (2 * 10), ← m157_natF_add (28 + 2 * 10) ((2 * 2) * 14)]

  have hI3_ne_I0 :
      m157_treeGaugeCharge B R.r12 R.r23 s3 ≠ m157_treeGaugeCharge B R.r12 R.r23 s0 := by
    rw [hI3, hI0]
    intro hEq
    have hMul : m157_natF 25 * (m157_natF 104 / m157_natF 25) =
        (m157_natF 25 : F) * m157_natF 5 := by rw [hEq]
    rw [mul_div_cancel_left _ h25ne, ← m157_natF_mul 25 5] at hMul
    have hLt : (m157_natF 104 : F) < m157_natF (25 * 5) := by
      have hSplit : (m157_natF (25 * 5) : F) = m157_natF 104 + m157_natF 21 :=
        m157_natF_add 104 21
      rw [hSplit]
      apply lt_of_sub_pos
      rw [add_comm (m157_natF 104) (m157_natF 21), add_sub_cancel]
      exact m157_natF_succ_pos 20
    exact (m157_ne_of_lt hLt) hMul

  have hE3 : m157_cap3TwoE B s3 = m157_natF 216 / m157_natF 125 := by
    unfold m157_cap3TwoE
    rw [hs3_v1, hs3_v2_25, hs3_v3]
    show ((1 : F) * sq (m157_natF 28 / m157_natF 25) +
            1 * sq (m157_natF 10 / m157_natF 25)) +
          1 * sq (m157_natF 14 / m157_natF 25) = m157_natF 216 / m157_natF 125
    rw [one_mul, one_mul, one_mul,
        m157_sq_div _ h25ne, m157_sq_div _ h25ne, m157_sq_div _ h25ne]
    unfold sq
    rw [← m157_natF_mul 25 25, ← m157_natF_mul 28 28,
        ← m157_natF_mul 10 10, ← m157_natF_mul 14 14]
    have r625 : (m157_natF (25 * 25) : F) = m157_natF 625 := rfl
    rw [r625, m157_div_add_div_same, m157_div_add_div_same,
        ← m157_natF_add (28 * 28) (10 * 10),
        ← m157_natF_add (28 * 28 + 10 * 10) (14 * 14)]
    have r1080 : (m157_natF ((28 * 28 + 10 * 10) + 14 * 14) : F) = m157_natF 1080 := rfl
    rw [r1080]
    apply (eq_div_iff_mul_eq h125ne).mpr
    apply eq_of_mul_right_cancel h625ne
    calc (m157_natF 125 * (m157_natF 1080 / m157_natF 625)) * m157_natF 625
      _ = m157_natF 125 * ((m157_natF 1080 / m157_natF 625) * m157_natF 625) := mul_assoc _ _ _
      _ = m157_natF 125 * m157_natF 1080 := by rw [div_mul_cancel _ h625ne]
      _ = m157_natF 216 * m157_natF 625 := by
          rw [← m157_natF_mul 125 1080, ← m157_natF_mul 216 625]

  have hE3_lt_E0 : m157_cap3TwoE B s3 < m157_cap3TwoE B s0 :=
    (m157_frustrated_holonomy_unique_vacuum_equilibrium_and_cycle_strict_dissipation
      B R h1pos h1pos h1pos hHolNe1).2.2.2 s0 (Or.inl h5ne)

  -- Charge multiplication witness on (0, 5): va' = 2, vb' = 4 -> Q' = 6, 2E' = 20
  have hMultVa : m157_ratioShareVa (1 : F) 1 2 0 (m157_natF 5) = m157_natF 2 := by
    unfold m157_ratioShareVa
    rw [mul_zero, zero_add, mul_one, hDen5, m157_two_eq_natF2,
        mul_div_cancel_right (m157_natF 2) h5ne]
  have hMultVb : m157_ratioShareVb (1 : F) 1 2 0 (m157_natF 5) = m157_natF 4 := by
    unfold m157_ratioShareVb
    rw [hMultVa, m157_two_eq_natF2, ← m157_natF_mul 2 2]
  have hMultQ :
      m157_rawPairCharge (1 : F) 1
        (m157_ratioShareVa 1 1 2 0 (m157_natF 5))
        (m157_ratioShareVb 1 1 2 0 (m157_natF 5)) = m157_natF 6 := by
    unfold m157_rawPairCharge
    rw [hMultVa, hMultVb, one_mul, one_mul, ← m157_natF_add 2 4]
  have hMultE :
      m157_twoPairE (1 : F) 1
        (m157_ratioShareVa 1 1 2 0 (m157_natF 5))
        (m157_ratioShareVb 1 1 2 0 (m157_natF 5)) = m157_natF 20 := by
    unfold m157_twoPairE
    rw [hMultVa, hMultVb, one_mul, one_mul]
    unfold sq
    rw [← m157_natF_mul 2 2, ← m157_natF_mul 4 4, ← m157_natF_add (2 * 2) (4 * 4)]

  -- Dual SMES flux & magnetic energy
  have hSmesFlux0 : m157_smes3RawFlux Bs sm0 = m157_natF 5 := hQ0
  have hSmesFlux3 : m157_smes3RawFlux Bs sm3 = m157_natF 52 / m157_natF 25 := hQ3
  have hSmesE3 : m157_smes3TwoMagE Bs sm3 = m157_natF 216 / m157_natF 125 := hE3

  exact ⟨hHol8, hHolNe1, hNoLaw, hQ0, hE0, hs1_v1, hs1_v2, hs1_v3, hQ1, hI1, hE1_clean,
    hs2_v1, hs2_v2, hs2_v3, hQ2, hI2, hE2, hs3_v1, hs3_v2, hs3_v3, hQ3, hI3, hI3_ne_I0,
    hE3, hE3_lt_E0, hMultQ, hMultE, hSmesFlux0, hSmesFlux3, hSmesE3⟩

end M157FrustratedGaugeHolonomyConservationDestructionModule
