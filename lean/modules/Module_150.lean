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
-- THEOREM 6: SINGLE-EDGE RESET IRREVERSIBILITY SHATTERS γ EVEN WITH k2_rev >= 0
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
