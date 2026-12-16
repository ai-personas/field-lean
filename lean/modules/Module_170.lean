/-!
================================================================================
MODULE M170: ELECTROSTATIC CATALYSIS — PATH-INDEPENDENT CATALYTIC DISSIPATION
TELESCOPING, 3-PHASE OVERDAMPED-RC ORDER INVERSION, THE 28-CHORD 7-VERTEX
INVARIANT REACHABILITY HEPTAGON & (1+2γ)/(2+3γ) < 2/3 UNIVERSAL CEILING,
SIGNED-PARALLEL ℓ_∞ NO-MAGNIFICATION BARRIER, AND COLD / VACUUM OVER-UNITY PUMPS
================================================================================
Constructed strictly bottom-up from raw elementary circuit building blocks
(nodal KCL charge redistribution and passive resistive switch equilibrium) over
an arbitrary `OrderedField F` (`Init`-only, zero external imports, zero custom
postulates, zero `propext`, zero `Quot.sound`, zero `Classical.choice`).
================================================================================
-/

section M170ElectrostaticCatalysisHeptagonVacuumPumpModule

/-- Three-capacitor voltage state `(va, vb, vc)` for primary capacitors `C_A = 1`, `C_B = 1`
    and auxiliary catalyst capacitor `C_cat = g`. -/
structure m170_ThreeCapState (F : Type u) where
  va : F
  vb : F
  vc : F

/-- Four-capacitor voltage state `(va, vb, vc1, vc2)` for primary capacitors `C_A = 1`, `C_B = 1`
    and dual zero-volt vacuum catalyst capacitors `C_cat1 = g`, `C_cat2 = g`. -/
structure m170_FourCapState (F : Type u) where
  va  : F
  vb  : F
  vc1 : F
  vc2 : F

/-- Elementary common-ground passive parallel resistive-switch equilibrium topologies
    on `{A, B, cat}`. -/
inductive m170_ParOp where
  | ab
  | ac
  | bc
  | abc

/-- Constructive natural-number embedding into `OrderedField F`. -/
def m170_natF {F : Type u} [OrderedField F] : Nat → F
  | 0 => 0
  | Nat.succ k => m170_natF k + 1

/-- Single-step passive common-ground parallel charge-redistribution update derived
    directly from KCL (`∑_{i ∈ S} C_i V_i' = ∑_{i ∈ S} C_i V_i`) and resistive switch
    equilibrium (`V_i' = V_j'` for `i, j ∈ S`) with `C_A = 1, C_B = 1, C_cat = g`. -/
def m170_stepPar {F : Type u} [OrderedField F]
    (g : F) (op : m170_ParOp) (s : m170_ThreeCapState F) : m170_ThreeCapState F :=
  match op with
  | .ab  => { va := (s.va + s.vb) / 2, vb := (s.va + s.vb) / 2, vc := s.vc }
  | .ac  => { va := (s.va + g * s.vc) / (1 + g), vb := s.vb, vc := (s.va + g * s.vc) / (1 + g) }
  | .bc  => { va := s.va, vb := (s.vb + g * s.vc) / (1 + g), vc := (s.vb + g * s.vc) / (1 + g) }
  | .abc =>
      let veq := (s.va + s.vb + g * s.vc) / (2 + g)
      { va := veq, vb := veq, vc := veq }

/-- Multi-phase execution of a finite parallel switching word `List m170_ParOp`. -/
def m170_runPar {F : Type u} [OrderedField F]
    (g : F) : List m170_ParOp → m170_ThreeCapState F → m170_ThreeCapState F
  | [], s => s
  | op :: rest, s => m170_runPar g rest (m170_stepPar g op s)

/-- Total 3-capacitor electrostatic charge `Q = (V_A + V_B) + g * V_cat`. -/
def m170_totalCharge3 {F : Type u} [OrderedField F]
    (g : F) (s : m170_ThreeCapState F) : F :=
  (s.va + s.vb) + g * s.vc

/-- Total 3-capacitor stored electrostatic energy `((V_A^2 + V_B^2) + g * V_cat^2) / 2`. -/
def m170_totalEnergy3 {F : Type u} [OrderedField F]
    (g : F) (s : m170_ThreeCapState F) : F :=
  ((sq s.va + sq s.vb) + g * sq s.vc) / 2

/-- Primary 2-capacitor stored electrostatic energy `(V_A^2 + V_B^2) / 2`. -/
def m170_primEnergy2 {F : Type u} [OrderedField F] (va vb : F) : F :=
  (sq va + sq vb) / 2

/-- Single-phase resistive switch Joule dissipation `E(s) - E(stepPar g op s)`. -/
def m170_stepDissPar {F : Type u} [OrderedField F]
    (g : F) (op : m170_ParOp) (s : m170_ThreeCapState F) : F :=
  m170_totalEnergy3 g s - m170_totalEnergy3 g (m170_stepPar g op s)

/-- Cumulative resistive Joule dissipation summed step-by-step across a finite switching word. -/
def m170_wordDissPar {F : Type u} [OrderedField F]
    (g : F) : List m170_ParOp → m170_ThreeCapState F → F
  | [], _ => 0
  | op :: rest, s => m170_stepDissPar g op s + m170_wordDissPar g rest (m170_stepPar g op s)

/-- Unique cyclic fixed-point catalyst voltage `v0*(g) = (1 + 2*g) / (2 + 3*g)` for 3-phase
    parallel RC order inversion. -/
def m170_v0StarPar {F : Type u} [OrderedField F] (g : F) : F :=
  (1 + 2 * g) / (2 + 3 * g)

/-- Canonical 3-phase common-ground parallel RC catalytic order-inversion schedule `[.ac, .ab, .bc]`. -/
def m170_catInvertSchedule : List m170_ParOp :=
  [.ac, .ab, .bc]

/-- Affine segment combination `w • u + (1 - w) • v` of two 3-capacitor states. -/
def m170_segComb3 {F : Type u} [OrderedField F]
    (w : F) (u v : m170_ThreeCapState F) : m170_ThreeCapState F :=
  { va := w * u.va + (1 - w) * v.va
    vb := w * u.vb + (1 - w) * v.vb
    vc := w * u.vc + (1 - w) * v.vc }

/-- Explicit 7-vertex barycentric combination `∑_{k=0}^6 w_k • p_k`. -/
def m170_baryComb7 {F : Type u} [OrderedField F]
    (w0 w1 w2 w3 w4 w5 w6 : F)
    (p0 p1 p2 p3 p4 p5 p6 : m170_ThreeCapState F) : m170_ThreeCapState F :=
  { va := (((((w0 * p0.va + w1 * p1.va) + w2 * p2.va) + w3 * p3.va) + w4 * p4.va) + w5 * p5.va) + w6 * p6.va
    vb := (((((w0 * p0.vb + w1 * p1.vb) + w2 * p2.vb) + w3 * p3.vb) + w4 * p4.vb) + w5 * p5.vb) + w6 * p6.vb
    vc := (((((w0 * p0.vc + w1 * p1.vc) + w2 * p2.vc) + w3 * p3.vc) + w4 * p4.vc) + w5 * p5.vc) + w6 * p6.vc }

/-- Vertex 0 of the reachability heptagon `ℋ(g, v0)`: initial state `(1, 0, v0)`. -/
def m170_hepP0 {F : Type u} [OrderedField F] (v0 : F) : m170_ThreeCapState F :=
  { va := 1, vb := 0, vc := v0 }

/-- Vertex 1 of `ℋ(g, v0)`: `S_ac(p0)`. -/
def m170_hepP1 {F : Type u} [OrderedField F] (g v0 : F) : m170_ThreeCapState F :=
  m170_stepPar g .ac (m170_hepP0 v0)

/-- Vertex 2 of `ℋ(g, v0)`: `S_ab(S_ac(p0))`. -/
def m170_hepP2 {F : Type u} [OrderedField F] (g v0 : F) : m170_ThreeCapState F :=
  m170_stepPar g .ab (m170_hepP1 g v0)

/-- Vertex 3 of `ℋ(g, v0)`: `S_bc(S_ab(S_ac(p0)))` (optimal order-inversion vertex). -/
def m170_hepP3 {F : Type u} [OrderedField F] (g v0 : F) : m170_ThreeCapState F :=
  m170_stepPar g .bc (m170_hepP2 g v0)

/-- Vertex 4 of `ℋ(g, v0)`: `S_bc(p0)`. -/
def m170_hepP4 {F : Type u} [OrderedField F] (g v0 : F) : m170_ThreeCapState F :=
  m170_stepPar g .bc (m170_hepP0 v0)

/-- Vertex 5 of `ℋ(g, v0)`: `S_ab(S_bc(p0))`. -/
def m170_hepP5 {F : Type u} [OrderedField F] (g v0 : F) : m170_ThreeCapState F :=
  m170_stepPar g .ab (m170_hepP4 g v0)

/-- Vertex 6 of `ℋ(g, v0)`: `S_ac(S_ab(S_bc(p0)))` (dual order-inversion vertex). -/
def m170_hepP6 {F : Type u} [OrderedField F] (g v0 : F) : m170_ThreeCapState F :=
  m170_stepPar g .ac (m170_hepP5 g v0)

/-- Constructive membership in the 7-vertex convex reachability heptagon `ℋ(g, v0) ⊂ F³`. -/
def m170_InHeptagon {F : Type u} [OrderedField F]
    (g v0 : F) (s : m170_ThreeCapState F) : Prop :=
  ∃ w0 w1 w2 w3 w4 w5 w6 : F,
    (0 : F) ≤ w0 ∧ (0 : F) ≤ w1 ∧ (0 : F) ≤ w2 ∧ (0 : F) ≤ w3 ∧
    (0 : F) ≤ w4 ∧ (0 : F) ≤ w5 ∧ (0 : F) ≤ w6 ∧
    (((((w0 + w1) + w2) + w3) + w4) + w5) + w6 = 1 ∧
    s = m170_baryComb7 w0 w1 w2 w3 w4 w5 w6
          (m170_hepP0 v0) (m170_hepP1 g v0) (m170_hepP2 g v0) (m170_hepP3 g v0)
          (m170_hepP4 g v0) (m170_hepP5 g v0) (m170_hepP6 g v0)

-- ============================================================================
-- PRIVATE CONSTRUCTIVE ALGEBRAIC & ORDER HELPERS (ZERO AXIOMS)
-- ============================================================================

private theorem m170_state3_ext {F : Type u} {s t : m170_ThreeCapState F}
    (ha : s.va = t.va) (hb : s.vb = t.vb) (hc : s.vc = t.vc) : s = t := by
  cases s with
  | mk sa sb sc =>
    cases t with
    | mk ta tb tc =>
      cases ha
      cases hb
      cases hc
      rfl

private theorem m170_state4_ext {F : Type u} {s t : m170_FourCapState F}
    (ha : s.va = t.va) (hb : s.vb = t.vb) (hc1 : s.vc1 = t.vc1) (hc2 : s.vc2 = t.vc2) : s = t := by
  cases s with
  | mk sa sb sc1 sc2 =>
    cases t with
    | mk ta tb tc1 tc2 =>
      cases ha
      cases hb
      cases hc1
      cases hc2
      rfl

private theorem m170_natF_add {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m170_natF (a + b) : F) = m170_natF a + m170_natF b
  | 0 => by
      have h0 : (m170_natF 0 : F) = 0 := rfl
      rw [h0, add_zero]
      exact rfl
  | Nat.succ b => by
      have hs : (m170_natF (a + Nat.succ b) : F) = m170_natF (a + b) + 1 := rfl
      have hsb : (m170_natF (Nat.succ b) : F) = m170_natF b + 1 := rfl
      rw [hs, hsb, m170_natF_add a b, add_assoc]

private theorem m170_natF_mul {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m170_natF (a * b) : F) = m170_natF a * m170_natF b
  | 0 => by
      have h0 : (m170_natF 0 : F) = 0 := rfl
      rw [h0, mul_zero]
      exact rfl
  | Nat.succ b => by
      have hm : (m170_natF (a * Nat.succ b) : F) = m170_natF (a * b + a) := rfl
      have hsb : (m170_natF (Nat.succ b) : F) = m170_natF b + 1 := rfl
      rw [hm, m170_natF_add (a * b) a, m170_natF_mul a b, hsb, mul_add, mul_one]

private theorem m170_natF_succ_pos {F : Type u} [OrderedField F] :
    ∀ (k : Nat), (0 : F) < m170_natF (Nat.succ k)
  | 0 => by
      have h1 : (m170_natF 1 : F) = 0 + 1 := rfl
      rw [h1, zero_add]
      exact OrderedField.zero_lt_one
  | Nat.succ k =>
      add_pos (m170_natF_succ_pos k) OrderedField.zero_lt_one

private theorem m170_div_eq_of_mul_eq {F : Type u} [OrderedField F]
    {a b c : F} (hb : b ≠ 0) (h : b * c = a) : a / b = c :=
  ((eq_div_iff_mul_eq hb).mpr h).symm

private theorem m170_mul_div_assoc {F : Type u} [OrderedField F] (a b c : F) :
    a * (b / c) = (a * b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

private theorem m170_two_mul {F : Type u} [OrderedField F] (x : F) :
    (2 : F) * x = x + x := by
  have h2 : (2 : F) = 1 + 1 := rfl
  rw [h2, add_mul, one_mul]

private theorem m170_three_mul {F : Type u} [OrderedField F] (x : F) :
    (3 : F) * x = (x + x) + x := by
  have h3 : (3 : F) = 2 + 1 := rfl
  rw [h3, add_mul, m170_two_mul, one_mul]

private theorem m170_four_mul {F : Type u} [OrderedField F] (x : F) :
    (4 : F) * x = (x + x) + (x + x) := by
  have h4 : (4 : F) = 2 + 2 := rfl
  rw [h4, add_mul, m170_two_mul]

private theorem m170_div_add_div_same {F : Type u} [OrderedField F]
    (a b d : F) : a / d + b / d = (a + b) / d := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ← add_mul, ← div_eq_mul_inv]

private theorem m170_div_sub_div_same {F : Type u} [OrderedField F]
    (a b d : F) : a / d - b / d = (a - b) / d := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ← sub_mul, ← div_eq_mul_inv]

private theorem m170_div_mul_div {F : Type u} [OrderedField F]
    {b d : F} (a c : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  apply (eq_div_iff_mul_eq (mul_ne_zero hb hd)).mpr
  calc
    (b * d) * ((a / b) * (c / d))
      = (b * (a / b)) * (d * (c / d)) := mul_mul_mul_comm b d (a / b) (c / d)
    _ = a * c := by rw [mul_div_cancel_left a hb, mul_div_cancel_left c hd]

private theorem m170_sq_div {F : Type u} [OrderedField F]
    {b : F} (a : F) (hb : b ≠ 0) :
    sq (a / b) = sq a / sq b :=
  m170_div_mul_div a a hb hb

private theorem m170_div_div {F : Type u} [OrderedField F]
    {b c : F} (a : F) (hb : b ≠ 0) (hc : c ≠ 0) :
    (a / b) / c = a / (b * c) := by
  apply m170_div_eq_of_mul_eq hc
  apply Eq.symm
  apply m170_div_eq_of_mul_eq hb
  calc
    b * (c * (a / (b * c)))
      = (b * c) * (a / (b * c)) := (mul_assoc b c _).symm
    _ = a := mul_div_cancel_left a (mul_ne_zero hb hc)

private theorem m170_div_nonneg {F : Type u} [OrderedField F]
    {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) : (0 : F) ≤ a / b := by
  rw [div_eq_mul_inv]
  exact mul_nonneg ha (le_of_lt (inv_pos hb))

private theorem m170_mul_le_mul_of_nonneg_left {F : Type u} [OrderedField F]
    {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) : c * a ≤ c * b := by
  apply hyst_sub_nonneg_iff.mp
  rw [← mul_sub]
  exact mul_nonneg hc (hyst_sub_nonneg_iff.mpr hab)

private theorem m170_mul_le_mul_of_nonneg_right {F : Type u} [OrderedField F]
    {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact m170_mul_le_mul_of_nonneg_left hab hc

private theorem m170_div_le_of_le_mul {F : Type u} [OrderedField F]
    {a b c : F} (hb : (0 : F) < b) (h : a ≤ b * c) : a / b ≤ c := by
  have hne : b ≠ 0 := ne_of_gt hb
  have h1 : a * inv b ≤ (b * c) * inv b :=
    m170_mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hb))
  rw [← div_eq_mul_inv a b] at h1
  have hr : (b * c) * inv b = c := by
    rw [mul_comm b c, mul_assoc, mul_inv_cancel hne, mul_one]
  rw [hr] at h1
  exact h1

private theorem m170_le_div_of_mul_le {F : Type u} [OrderedField F]
    {a b c : F} (hb : (0 : F) < b) (h : b * a ≤ c) : a ≤ c / b := by
  have hne : b ≠ 0 := ne_of_gt hb
  have h1 : (b * a) * inv b ≤ c * inv b :=
    m170_mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hb))
  have hl : (b * a) * inv b = a := by
    rw [mul_comm b a, mul_assoc, mul_inv_cancel hne, mul_one]
  rw [hl, ← div_eq_mul_inv c b] at h1
  exact h1

private theorem m170_div_lt_of_lt_mul {F : Type u} [OrderedField F]
    {a b c : F} (hb : (0 : F) < b) (h : a < b * c) : a / b < c := by
  have hne : b ≠ 0 := ne_of_gt hb
  have h1 : a * inv b < (b * c) * inv b := mul_lt_mul_of_pos_right h (inv_pos hb)
  have hr : (b * c) * inv b = c := by
    rw [mul_comm b c, mul_assoc, mul_inv_cancel hne, mul_one]
  rw [← div_eq_mul_inv a b, hr] at h1
  exact h1

private theorem m170_lt_div_of_mul_lt {F : Type u} [OrderedField F]
    {a b c : F} (hb : (0 : F) < b) (h : b * a < c) : a < c / b := by
  have hne : b ≠ 0 := ne_of_gt hb
  have h1 : (b * a) * inv b < c * inv b := mul_lt_mul_of_pos_right h (inv_pos hb)
  have hl : (b * a) * inv b = a := by
    rw [mul_comm b a, mul_assoc, mul_inv_cancel hne, mul_one]
  rw [hl, ← div_eq_mul_inv c b] at h1
  exact h1

private theorem m170_swap24 {F : Type u} [OrderedField F] (a b c d : F) :
    (a + b) + (c + d) = (a + d) + (b + c) := by
  rw [add_comm c d]
  exact add_add_add_comm a b d c

private theorem m170_cancel_add_left_sub {F : Type u} [OrderedField F] (k a b : F) :
    (k + a) - (k + b) = a - b := by
  rw [sub_eq_add_neg (k + a) (k + b), neg_add, add_add_add_comm k a (-k) (-b)]
  rw [add_neg_cancel k, zero_add, ← sub_eq_add_neg]

private theorem m170_sq_add_expand {F : Type u} [OrderedField F] (x y : F) :
    sq (x + y) = (sq x + sq y) + (x * y + x * y) := by
  unfold sq
  rw [add_mul, mul_add, mul_add, mul_comm y x]
  exact m170_swap24 (x * x) (x * y) (x * y) (y * y)

private theorem m170_sq_sub_expand {F : Type u} [OrderedField F] (x y : F) :
    sq (x - y) = (sq x + sq y) - (x * y + x * y) := by
  unfold sq
  rw [sub_mul, mul_sub, mul_sub, mul_comm y x]
  rw [sub_eq_add_neg (x * x - x * y) (x * y - y * y), neg_sub]
  rw [sub_eq_add_neg (x * x) (x * y), sub_eq_add_neg (y * y) (x * y)]
  rw [add_add_add_comm (x * x) (-(x * y)) (y * y) (-(x * y)), ← neg_add, ← sub_eq_add_neg]

private theorem m170_gen_pair_lagrange {F : Type u} [OrderedField F]
    (c1 c2 x z : F) :
    (c1 + c2) * (c1 * sq x + c2 * sq z) - sq (c1 * x + c2 * z) =
      (c1 * c2) * sq (x - z) := by
  have hLHS : (c1 + c2) * (c1 * sq x + c2 * sq z) =
      (sq (c1 * x) + sq (c2 * z)) + ((c1 * c2) * sq x + (c1 * c2) * sq z) := by
    unfold sq
    rw [add_mul, mul_add, mul_add]
    have p1 : c1 * (c1 * (x * x)) = (c1 * x) * (c1 * x) := by
      rw [← mul_assoc c1 c1 (x * x), mul_mul_mul_comm c1 c1 x x]
    have p2 : c2 * (c2 * (z * z)) = (c2 * z) * (c2 * z) := by
      rw [← mul_assoc c2 c2 (z * z), mul_mul_mul_comm c2 c2 z z]
    have p3 : c1 * (c2 * (z * z)) = (c1 * c2) * (z * z) := (mul_assoc c1 c2 (z * z)).symm
    have p4 : c2 * (c1 * (x * x)) = (c1 * c2) * (x * x) := by
      rw [← mul_assoc c2 c1 (x * x), mul_comm c2 c1]
    rw [p1, p2, p3, p4]
    rw [m170_swap24 ((c1 * x) * (c1 * x)) ((c1 * c2) * (z * z))
        ((c1 * c2) * (x * x)) ((c2 * z) * (c2 * z))]
    rw [add_comm ((c1 * c2) * (z * z)) ((c1 * c2) * (x * x))]
  have hSq : sq (c1 * x + c2 * z) =
      (sq (c1 * x) + sq (c2 * z)) + ((c1 * c2) * (x * z) + (c1 * c2) * (x * z)) := by
    rw [m170_sq_add_expand]
    have hc : (c1 * x) * (c2 * z) = (c1 * c2) * (x * z) := mul_mul_mul_comm c1 x c2 z
    rw [hc]
  rw [hLHS, hSq, m170_cancel_add_left_sub]
  rw [m170_sq_sub_expand x z, mul_sub, mul_add, mul_add]

private theorem m170_weighted_pair_lagrange {F : Type u} [OrderedField F]
    (g x z : F) :
    (1 + g) * (sq x + g * sq z) - sq (x + g * z) = g * sq (x - z) := by
  have h := m170_gen_pair_lagrange 1 g x z
  rw [one_mul, one_mul, one_mul] at h
  exact h

private theorem m170_weighted_triple_lagrange {F : Type u} [OrderedField F]
    (g a b c : F) :
    (2 + g) * ((sq a + sq b) + g * sq c) - sq ((a + b) + g * c) =
      sq (a - b) + g * (sq (a - c) + sq (b - c)) := by
  have hAB : (2 : F) * (sq a + sq b) = sq (a + b) + sq (a - b) := by
    have h1 := m170_gen_pair_lagrange 1 1 a b
    have h11 : (1 : F) + 1 = 2 := rfl
    rw [h11, one_mul, one_mul, one_mul, one_mul, one_mul, one_mul] at h1
    rw [add_comm (sq (a + b)) (sq (a - b)), ← h1, sub_add_cancel]
  apply eq_of_mul_right_cancel two_ne_zero
  have h2step := m170_gen_pair_lagrange 2 g ((a + b) / 2) c
  have h2x : (2 : F) * ((a + b) / 2) = a + b := mul_div_cancel_left (a + b) two_ne_zero
  have h2x_sq : (2 : F) * sq ((a + b) / 2) = sq (a + b) / 2 := by
    rw [m170_sq_div (a + b) two_ne_zero]
    unfold sq
    rw [m170_mul_div_assoc 2 ((a + b) * (a + b)) (2 * 2)]
    apply m170_div_eq_of_mul_eq (mul_ne_zero two_ne_zero two_ne_zero)
    calc
      (2 * 2) * (((a + b) * (a + b)) / 2)
        = 2 * (2 * (((a + b) * (a + b)) / 2)) := mul_assoc 2 2 _
      _ = 2 * ((a + b) * (a + b)) := by rw [mul_div_cancel_left _ two_ne_zero]
  rw [h2x, h2x_sq] at h2step
  have hDiff2 : (2 * g) * sq ((a + b) / 2 - c) = (g * sq ((a - c) + (b - c))) / 2 := by
    have h_in : (a + b) / 2 - c = ((a - c) + (b - c)) / 2 := by
      apply Eq.symm
      apply m170_div_eq_of_mul_eq two_ne_zero
      rw [mul_sub, mul_div_cancel_left (a + b) two_ne_zero, m170_two_mul c]
      rw [← sub_add_sub_comm a c b c]
    rw [h_in, m170_sq_div _ two_ne_zero]
    unfold sq
    rw [m170_mul_div_assoc (2 * g) _ (2 * 2)]
    apply m170_div_eq_of_mul_eq (mul_ne_zero two_ne_zero two_ne_zero)
    calc
      (2 * 2) * ((g * (((a - c) + (b - c)) * ((a - c) + (b - c)))) / 2)
        = 2 * (2 * ((g * (((a - c) + (b - c)) * ((a - c) + (b - c)))) / 2)) := mul_assoc 2 2 _
      _ = (2 * g) * (((a - c) + (b - c)) * ((a - c) + (b - c))) := by
          rw [mul_div_cancel_left _ two_ne_zero, ← mul_assoc 2 g _]
  rw [hDiff2] at h2step
  have hPar : (2 : F) * (sq (a - c) + sq (b - c)) =
      sq ((a - c) + (b - c)) + sq (a - b) := by
    have hp := m170_gen_pair_lagrange 1 1 (a - c) (b - c)
    have h11 : (1 : F) + 1 = 2 := rfl
    rw [h11, one_mul, one_mul, one_mul, one_mul, one_mul, one_mul] at hp
    have hsub_c : (a - c) - (b - c) = a - b := by
      rw [sub_eq_add_neg (a - c) (b - c), neg_sub]
      rw [sub_eq_add_neg a c, sub_eq_add_neg c b, add_assoc a (-c) (c + (-b))]
      rw [← add_assoc (-c) c (-b), neg_add_cancel c, zero_add, ← sub_eq_add_neg]
    rw [hsub_c] at hp
    rw [add_comm (sq ((a - c) + (b - c))) (sq (a - b)), ← hp, sub_add_cancel]
  have hSplitAB : sq a + sq b = sq (a + b) / 2 + sq (a - b) / 2 := by
    rw [m170_div_add_div_same, ← hAB, mul_comm 2 (sq a + sq b), mul_div_cancel_right _ two_ne_zero]
  rw [hSplitAB]
  have hExpand1 : (2 + g) * ((sq (a + b) / 2 + sq (a - b) / 2) + g * sq c) =
      (2 + g) * (sq (a + b) / 2 + g * sq c) + (2 + g) * (sq (a - b) / 2) := by
    rw [add_comm (sq (a + b) / 2) (sq (a - b) / 2), add_assoc (sq (a - b) / 2) (sq (a + b) / 2) (g * sq c)]
    rw [mul_add (2 + g) (sq (a - b) / 2) _, add_comm ((2 + g) * (sq (a - b) / 2)) _]
  rw [hExpand1]
  have hSubAssoc : ∀ u v w : F, (u + v) - w = (u - w) + v := by
    intro u v w
    rw [sub_eq_add_neg (u + v) w, add_comm u v, add_assoc v u (-w), ← sub_eq_add_neg u w, add_comm v (u - w)]
  rw [hSubAssoc, h2step]
  rw [add_mul _ _ 2]
  have hT1 : ((g * sq ((a - c) + (b - c))) / 2) * 2 = g * sq ((a - c) + (b - c)) :=
    div_mul_cancel _ two_ne_zero
  have hT2 : ((2 + g) * (sq (a - b) / 2)) * 2 = (2 * sq (a - b)) + g * sq (a - b) := by
    rw [mul_assoc (2 + g) (sq (a - b) / 2) 2, div_mul_cancel _ two_ne_zero, add_mul 2 g (sq (a - b))]
  rw [hT1, hT2]
  rw [add_comm (2 * sq (a - b)) (g * sq (a - b)), ← add_assoc (g * sq ((a - c) + (b - c))) (g * sq (a - b)) _]
  rw [← mul_add g (sq ((a - c) + (b - c))) (sq (a - b)), ← hPar]
  rw [add_comm (g * (2 * (sq (a - c) + sq (b - c)))) (2 * sq (a - b))]
  rw [← mul_assoc g 2 _, mul_comm g 2, mul_assoc 2 g _]
  rw [mul_comm 2 (sq (a - b)), mul_comm 2 (g * (sq (a - c) + sq (b - c))), ← add_mul]
-- ============================================================================
-- THEOREM 1: CONSTRUCTIVE KCL STEP CHARGE CONSERVATION & SUM-OF-SQUARES JOULE LOSS
-- ============================================================================
/-- **Theorem 1 (`m170_step_charge_conservation_and_joule_sos`)**:
    Derived strictly from the operational KCL charge-redistribution map `m170_stepPar`
    (with zero assumed energy or thermodynamic laws), every single passive common-ground
    parallel merge `op` with `g > 0`:
    1. Strictly conserves total electrostatic charge `V_A + V_B + g * V_cat`,
    2. Satisfies exact sum-of-squares Joule dissipation formulas across `.ab`, `.ac`, `.bc`, `.abc`,
    3. Satisfies `(0 : F) ≤ m170_stepDissPar g op s` unconditionally. -/
theorem m170_step_charge_conservation_and_joule_sos {F : Type u} [OrderedField F]
    (g : F) (hg : (0 : F) < g) (s : m170_ThreeCapState F) :
    (∀ op : m170_ParOp, m170_totalCharge3 g (m170_stepPar g op s) = m170_totalCharge3 g s) ∧
    m170_stepDissPar g .ab s = sq (s.va - s.vb) / 4 ∧
    m170_stepDissPar g .ac s = (g * sq (s.va - s.vc)) / (2 * (1 + g)) ∧
    m170_stepDissPar g .bc s = (g * sq (s.vb - s.vc)) / (2 * (1 + g)) ∧
    m170_stepDissPar g .abc s =
      (sq (s.va - s.vb) + g * (sq (s.va - s.vc) + sq (s.vb - s.vc))) / (2 * (2 + g)) ∧
    (∀ op : m170_ParOp, (0 : F) ≤ m170_stepDissPar g op s) := by
  have h1gPos : (0 : F) < 1 + g := add_pos OrderedField.zero_lt_one hg
  have h2gPos : (0 : F) < 2 + g := add_pos two_pos hg
  have h1gNe : (1 : F) + g ≠ 0 := ne_of_gt h1gPos
  have h2gNe : (2 : F) + g ≠ 0 := ne_of_gt h2gPos

  have hCharge : ∀ op : m170_ParOp,
      m170_totalCharge3 g (m170_stepPar g op s) = m170_totalCharge3 g s := by
    intro op
    cases op with
    | ab =>
      unfold m170_totalCharge3 m170_stepPar
      show ((s.va + s.vb) / 2 + (s.va + s.vb) / 2) + g * s.vc = (s.va + s.vb) + g * s.vc
      rw [← m170_two_mul ((s.va + s.vb) / 2), mul_div_cancel_left (s.va + s.vb) two_ne_zero]
    | ac =>
      unfold m170_totalCharge3 m170_stepPar
      show ((s.va + g * s.vc) / (1 + g) + s.vb) + g * ((s.va + g * s.vc) / (1 + g)) =
           (s.va + s.vb) + g * s.vc
      rw [add_comm ((s.va + g * s.vc) / (1 + g)) s.vb, add_assoc s.vb _ _]
      have hcomb : (s.va + g * s.vc) / (1 + g) + g * ((s.va + g * s.vc) / (1 + g)) =
          s.va + g * s.vc := by
        have h1 : (s.va + g * s.vc) / (1 + g) + g * ((s.va + g * s.vc) / (1 + g)) =
            (1 + g) * ((s.va + g * s.vc) / (1 + g)) := by
          rw [add_mul 1 g _, one_mul]
        rw [h1, mul_div_cancel_left _ h1gNe]
      rw [hcomb, ← add_assoc s.vb s.va (g * s.vc), add_comm s.vb s.va]
    | bc =>
      unfold m170_totalCharge3 m170_stepPar
      show (s.va + (s.vb + g * s.vc) / (1 + g)) + g * ((s.vb + g * s.vc) / (1 + g)) =
           (s.va + s.vb) + g * s.vc
      rw [add_assoc s.va _ _]
      have hcomb : (s.vb + g * s.vc) / (1 + g) + g * ((s.vb + g * s.vc) / (1 + g)) =
          s.vb + g * s.vc := by
        have h1 : (s.vb + g * s.vc) / (1 + g) + g * ((s.vb + g * s.vc) / (1 + g)) =
            (1 + g) * ((s.vb + g * s.vc) / (1 + g)) := by
          rw [add_mul 1 g _, one_mul]
        rw [h1, mul_div_cancel_left _ h1gNe]
      rw [hcomb, add_assoc s.va s.vb (g * s.vc)]
    | abc =>
      unfold m170_totalCharge3 m170_stepPar
      show (((s.va + s.vb + g * s.vc) / (2 + g) + (s.va + s.vb + g * s.vc) / (2 + g)) +
             g * ((s.va + s.vb + g * s.vc) / (2 + g))) = (s.va + s.vb) + g * s.vc
      rw [← m170_two_mul ((s.va + s.vb + g * s.vc) / (2 + g)), ← add_mul 2 g _]
      exact mul_div_cancel_left _ h2gNe

  have hDissAB : m170_stepDissPar g .ab s = sq (s.va - s.vb) / 4 := by
    unfold m170_stepDissPar m170_totalEnergy3 m170_stepPar
    show (((sq s.va + sq s.vb) + g * sq s.vc) / 2) -
         (((sq ((s.va + s.vb) / 2) + sq ((s.va + s.vb) / 2)) + g * sq s.vc) / 2) =
         sq (s.va - s.vb) / 4
    rw [m170_div_sub_div_same]
    have hCancel : ((sq s.va + sq s.vb) + g * sq s.vc) -
        ((sq ((s.va + s.vb) / 2) + sq ((s.va + s.vb) / 2)) + g * sq s.vc) =
        (sq s.va + sq s.vb) - (sq ((s.va + s.vb) / 2) + sq ((s.va + s.vb) / 2)) := by
      rw [add_comm (sq s.va + sq s.vb) (g * sq s.vc)]
      rw [add_comm (sq ((s.va + s.vb) / 2) + sq ((s.va + s.vb) / 2)) (g * sq s.vc)]
      exact m170_cancel_add_left_sub (g * sq s.vc) _ _
    rw [hCancel, ← m170_two_mul (sq ((s.va + s.vb) / 2)), m170_sq_div (s.va + s.vb) two_ne_zero]
    have h22 : (2 : F) * (sq (s.va + s.vb) / (2 * 2)) = sq (s.va + s.vb) / 2 := by
      apply Eq.symm
      apply m170_div_eq_of_mul_eq two_ne_zero
      rw [← mul_assoc 2 2 _, mul_comm (2 * 2) _, div_mul_cancel _ (mul_ne_zero two_ne_zero two_ne_zero)]
    have hSq2 : sq (2 : F) = 2 * 2 := rfl
    rw [hSq2, h22]
    apply m170_div_eq_of_mul_eq two_ne_zero
    have hPair := m170_gen_pair_lagrange 1 1 s.va s.vb
    have h11 : (1 : F) + 1 = 2 := rfl
    rw [h11, one_mul, one_mul, one_mul, one_mul, one_mul, one_mul] at hPair
    apply eq_of_mul_right_cancel two_ne_zero
    have hL : ((sq s.va + sq s.vb) - sq (s.va + s.vb) / 2) * 2 = sq (s.va - s.vb) := by
      rw [sub_mul, div_mul_cancel _ two_ne_zero, mul_comm (sq s.va + sq s.vb) 2, hPair]
    have hR : ((2 : F) * (sq (s.va - s.vb) / 4)) * 2 = sq (s.va - s.vb) := by
      have h24 : (2 : F) + 2 = 4 := rfl
      have h4eq : (2 : F) * 2 = 4 := by rw [m170_two_mul 2, h24]
      calc
        ((2 : F) * (sq (s.va - s.vb) / 4)) * 2
          = (2 * 2) * (sq (s.va - s.vb) / 4) := by
              rw [mul_comm (2 * (sq (s.va - s.vb) / 4)) 2, ← mul_assoc 2 2 _]
        _ = sq (s.va - s.vb) := by rw [h4eq, mul_div_cancel_left _ four_ne_zero]
    rw [hR, hL]

  have hDissAC : m170_stepDissPar g .ac s = (g * sq (s.va - s.vc)) / (2 * (1 + g)) := by
    unfold m170_stepDissPar m170_totalEnergy3 m170_stepPar
    let u := (s.va + g * s.vc) / (1 + g)
    show (((sq s.va + sq s.vb) + g * sq s.vc) / 2) - (((sq u + sq s.vb) + g * sq u) / 2) =
         (g * sq (s.va - s.vc)) / (2 * (1 + g))
    rw [m170_div_sub_div_same]
    have hRearr1 : (sq s.va + sq s.vb) + g * sq s.vc = sq s.vb + (sq s.va + g * sq s.vc) := by
      rw [add_comm (sq s.va) (sq s.vb), add_assoc (sq s.vb) (sq s.va) (g * sq s.vc)]
    have hRearr2 : (sq u + sq s.vb) + g * sq u = sq s.vb + ((1 + g) * sq u) := by
      rw [add_comm (sq u) (sq s.vb), add_assoc (sq s.vb) (sq u) (g * sq u)]
      have h1gu : sq u + g * sq u = (1 + g) * sq u := by rw [add_mul 1 g (sq u), one_mul]
      rw [h1gu]
    rw [hRearr1, hRearr2, m170_cancel_add_left_sub (sq s.vb)]
    have huSq : (1 + g) * sq u = sq (s.va + g * s.vc) / (1 + g) := by
      show (1 + g) * sq ((s.va + g * s.vc) / (1 + g)) = sq (s.va + g * s.vc) / (1 + g)
      rw [m170_sq_div _ h1gNe]
      unfold sq
      apply Eq.symm
      apply m170_div_eq_of_mul_eq h1gNe
      rw [← mul_assoc (1 + g) (1 + g) _, mul_div_cancel_left _ (mul_ne_zero h1gNe h1gNe)]
    rw [huSq]
    apply m170_div_eq_of_mul_eq two_ne_zero
    apply eq_of_mul_right_cancel h1gNe
    have hR : ((sq s.va + g * sq s.vc) - sq (s.va + g * s.vc) / (1 + g)) * (1 + g) =
        g * sq (s.va - s.vc) := by
      rw [sub_mul, div_mul_cancel _ h1gNe, mul_comm (sq s.va + g * sq s.vc) (1 + g)]
      exact m170_weighted_pair_lagrange g s.va s.vc
    have hL : ((2 : F) * ((g * sq (s.va - s.vc)) / (2 * (1 + g)))) * (1 + g) =
        g * sq (s.va - s.vc) := by
      calc
        ((2 : F) * ((g * sq (s.va - s.vc)) / (2 * (1 + g)))) * (1 + g)
          = (2 * (1 + g)) * ((g * sq (s.va - s.vc)) / (2 * (1 + g))) := by
              rw [mul_comm (2 * _) (1 + g), ← mul_assoc (1 + g) 2 _, mul_comm (1 + g) 2]
        _ = g * sq (s.va - s.vc) := mul_div_cancel_left _ (mul_ne_zero two_ne_zero h1gNe)
    rw [hL, hR]

  have hDissBC : m170_stepDissPar g .bc s = (g * sq (s.vb - s.vc)) / (2 * (1 + g)) := by
    unfold m170_stepDissPar m170_totalEnergy3 m170_stepPar
    let u := (s.vb + g * s.vc) / (1 + g)
    show (((sq s.va + sq s.vb) + g * sq s.vc) / 2) - (((sq s.va + sq u) + g * sq u) / 2) =
         (g * sq (s.vb - s.vc)) / (2 * (1 + g))
    rw [m170_div_sub_div_same]
    rw [add_assoc (sq s.va) (sq s.vb) (g * sq s.vc), add_assoc (sq s.va) (sq u) (g * sq u)]
    rw [m170_cancel_add_left_sub (sq s.va)]
    have h1gu : sq u + g * sq u = sq (s.vb + g * s.vc) / (1 + g) := by
      have h1 : sq u + g * sq u = (1 + g) * sq u := by rw [add_mul 1 g (sq u), one_mul]
      rw [h1]
      show (1 + g) * sq ((s.vb + g * s.vc) / (1 + g)) = sq (s.vb + g * s.vc) / (1 + g)
      rw [m170_sq_div _ h1gNe]
      unfold sq
      apply Eq.symm
      apply m170_div_eq_of_mul_eq h1gNe
      rw [← mul_assoc (1 + g) (1 + g) _, mul_div_cancel_left _ (mul_ne_zero h1gNe h1gNe)]
    rw [h1gu]
    apply m170_div_eq_of_mul_eq two_ne_zero
    apply eq_of_mul_right_cancel h1gNe
    have hR : ((sq s.vb + g * sq s.vc) - sq (s.vb + g * s.vc) / (1 + g)) * (1 + g) =
        g * sq (s.vb - s.vc) := by
      rw [sub_mul, div_mul_cancel _ h1gNe, mul_comm (sq s.vb + g * sq s.vc) (1 + g)]
      exact m170_weighted_pair_lagrange g s.vb s.vc
    have hL : ((2 : F) * ((g * sq (s.vb - s.vc)) / (2 * (1 + g)))) * (1 + g) =
        g * sq (s.vb - s.vc) := by
      calc
        ((2 : F) * ((g * sq (s.vb - s.vc)) / (2 * (1 + g)))) * (1 + g)
          = (2 * (1 + g)) * ((g * sq (s.vb - s.vc)) / (2 * (1 + g))) := by
              rw [mul_comm (2 * _) (1 + g), ← mul_assoc (1 + g) 2 _, mul_comm (1 + g) 2]
        _ = g * sq (s.vb - s.vc) := mul_div_cancel_left _ (mul_ne_zero two_ne_zero h1gNe)
    rw [hL, hR]

  have hDissABC : m170_stepDissPar g .abc s =
      (sq (s.va - s.vb) + g * (sq (s.va - s.vc) + sq (s.vb - s.vc))) / (2 * (2 + g)) := by
    unfold m170_stepDissPar m170_totalEnergy3 m170_stepPar
    let u := ((s.va + s.vb) + g * s.vc) / (2 + g)
    show (((sq s.va + sq s.vb) + g * sq s.vc) / 2) - (((sq u + sq u) + g * sq u) / 2) =
         (sq (s.va - s.vb) + g * (sq (s.va - s.vc) + sq (s.vb - s.vc))) / (2 * (2 + g))
    rw [m170_div_sub_div_same]
    have h2gu : (sq u + sq u) + g * sq u = sq ((s.va + s.vb) + g * s.vc) / (2 + g) := by
      rw [← m170_two_mul (sq u), ← add_mul 2 g (sq u)]
      show (2 + g) * sq (((s.va + s.vb) + g * s.vc) / (2 + g)) =
           sq ((s.va + s.vb) + g * s.vc) / (2 + g)
      rw [m170_sq_div _ h2gNe]
      unfold sq
      apply Eq.symm
      apply m170_div_eq_of_mul_eq h2gNe
      rw [← mul_assoc (2 + g) (2 + g) _, mul_div_cancel_left _ (mul_ne_zero h2gNe h2gNe)]
    rw [h2gu]
    apply m170_div_eq_of_mul_eq two_ne_zero
    apply eq_of_mul_right_cancel h2gNe
    have hR : (((sq s.va + sq s.vb) + g * sq s.vc) -
        sq ((s.va + s.vb) + g * s.vc) / (2 + g)) * (2 + g) =
        sq (s.va - s.vb) + g * (sq (s.va - s.vc) + sq (s.vb - s.vc)) := by
      rw [sub_mul, div_mul_cancel _ h2gNe, mul_comm ((sq s.va + sq s.vb) + g * sq s.vc) (2 + g)]
      exact m170_weighted_triple_lagrange g s.va s.vb s.vc
    have hL : ((2 : F) * ((sq (s.va - s.vb) + g * (sq (s.va - s.vc) + sq (s.vb - s.vc))) /
        (2 * (2 + g)))) * (2 + g) =
        sq (s.va - s.vb) + g * (sq (s.va - s.vc) + sq (s.vb - s.vc)) := by
      calc
        ((2 : F) * ((sq (s.va - s.vb) + g * (sq (s.va - s.vc) + sq (s.vb - s.vc))) /
            (2 * (2 + g)))) * (2 + g)
          = (2 * (2 + g)) * ((sq (s.va - s.vb) + g * (sq (s.va - s.vc) + sq (s.vb - s.vc))) /
              (2 * (2 + g))) := by
              rw [mul_comm (2 * _) (2 + g), ← mul_assoc (2 + g) 2 _, mul_comm (2 + g) 2]
        _ = sq (s.va - s.vb) + g * (sq (s.va - s.vc) + sq (s.vb - s.vc)) :=
            mul_div_cancel_left _ (mul_ne_zero two_ne_zero h2gNe)
    rw [hL, hR]

  have hNonneg : ∀ op : m170_ParOp, (0 : F) ≤ m170_stepDissPar g op s := by
    intro op
    cases op with
    | ab =>
      rw [hDissAB]
      exact m170_div_nonneg (sq_nonneg _) four_pos
    | ac =>
      rw [hDissAC]
      exact m170_div_nonneg (mul_nonneg (le_of_lt hg) (sq_nonneg _))
        (OrderedField.mul_pos two_pos h1gPos)
    | bc =>
      rw [hDissBC]
      exact m170_div_nonneg (mul_nonneg (le_of_lt hg) (sq_nonneg _))
        (OrderedField.mul_pos two_pos h1gPos)
    | abc =>
      rw [hDissABC]
      have hNum : (0 : F) ≤ sq (s.va - s.vb) + g * (sq (s.va - s.vc) + sq (s.vb - s.vc)) :=
        add_nonneg (sq_nonneg _)
          (mul_nonneg (le_of_lt hg) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      exact m170_div_nonneg hNum (OrderedField.mul_pos two_pos h2gPos)

  exact ⟨hCharge, hDissAB, hDissAC, hDissBC, hDissABC, hNonneg⟩

-- ============================================================================
-- THEOREM 2: CYCLIC CATALYTIC PATH-INDEPENDENT DISSIPATION TELESCOPING
-- ============================================================================
/-- **Theorem 2 (`m170_cyclic_catalyst_path_independent_dissipation_telescoping`)**:
    Across ANY finite parallel switching schedule `ops : List m170_ParOp` (`g > 0`):
    1. Cumulative resistive Joule dissipation is non-negative (`0 ≤ wordDissPar g ops s0`),
    2. Total 3-capacitor charge is conserved (`totalCharge3 g s_f = totalCharge3 g s0`),
    3. Cumulative Joule dissipation telescopes identically to `totalEnergy3 g s0 - totalEnergy3 g s_f`,
    4. **No Fixed-Endpoint Catalytic Joule Saving**: Whenever the catalyst returns to the same
       voltage magnitude (`sq s_f.vc = sq s0.vc`, in particular when `s_f.vc = s0.vc`), total
       Joule dissipation reduces to `primEnergy2 s0.va s0.vb - primEnergy2 s_f.va s_f.vb`,
       depending ONLY on primary boundary voltages! In particular, any cyclic-catalyst protocol
       equalizing `(1, 0)` to `s_f.va = s_f.vb` forces `s_f.va = 1/2`, `s_f.vb = 1/2`, and
       `wordDissPar = 1/4` (identical to a single uncatalyzed direct short-circuit merge!). -/
theorem m170_cyclic_catalyst_path_independent_dissipation_telescoping {F : Type u} [OrderedField F]
    (g : F) (hg : (0 : F) < g) (ops : List m170_ParOp) :
    (∀ s0 : m170_ThreeCapState F, (0 : F) ≤ m170_wordDissPar g ops s0) ∧
    (∀ s0 : m170_ThreeCapState F,
      m170_totalCharge3 g (m170_runPar g ops s0) = m170_totalCharge3 g s0) ∧
    (∀ s0 : m170_ThreeCapState F,
      m170_wordDissPar g ops s0 =
        m170_totalEnergy3 g s0 - m170_totalEnergy3 g (m170_runPar g ops s0)) ∧
    (∀ s0 : m170_ThreeCapState F,
      sq (m170_runPar g ops s0).vc = sq s0.vc →
        m170_wordDissPar g ops s0 =
          m170_primEnergy2 s0.va s0.vb -
            m170_primEnergy2 (m170_runPar g ops s0).va (m170_runPar g ops s0).vb) ∧
    (∀ v0 : F,
      let s0 : m170_ThreeCapState F := { va := 1, vb := 0, vc := v0 }
      let sf := m170_runPar g ops s0
      sf.vc = v0 → sf.va = sf.vb →
        sf.va = (1 : F) / 2 ∧ sf.vb = (1 : F) / 2 ∧ m170_wordDissPar g ops s0 = (1 : F) / 4) := by
  have hInd : ∀ (w : List m170_ParOp) (s0 : m170_ThreeCapState F),
      (0 : F) ≤ m170_wordDissPar g w s0 ∧
      m170_totalCharge3 g (m170_runPar g w s0) = m170_totalCharge3 g s0 ∧
      m170_wordDissPar g w s0 =
        m170_totalEnergy3 g s0 - m170_totalEnergy3 g (m170_runPar g w s0) := by
    intro w
    induction w with
    | nil =>
      intro s0
      refine ⟨le_refl 0, rfl, ?_⟩
      show (0 : F) = m170_totalEnergy3 g s0 - m170_totalEnergy3 g s0
      exact (sub_self _).symm
    | cons op rest ih =>
      intro s0
      let s1 := m170_stepPar g op s0
      have hStep := m170_step_charge_conservation_and_joule_sos g hg s0
      have hRest := ih s1
      have hNN : (0 : F) ≤ m170_wordDissPar g (op :: rest) s0 :=
        add_nonneg (hStep.2.2.2.2.2 op) hRest.1
      have hQ : m170_totalCharge3 g (m170_runPar g (op :: rest) s0) = m170_totalCharge3 g s0 :=
        hRest.2.1.trans (hStep.1 op)
      have hTel : m170_wordDissPar g (op :: rest) s0 =
          m170_totalEnergy3 g s0 - m170_totalEnergy3 g (m170_runPar g (op :: rest) s0) := by
        show m170_stepDissPar g op s0 + m170_wordDissPar g rest s1 =
             m170_totalEnergy3 g s0 - m170_totalEnergy3 g (m170_runPar g rest s1)
        rw [hRest.2.2]
        unfold m170_stepDissPar
        exact sub_add_sub_cancel (m170_totalEnergy3 g s0) (m170_totalEnergy3 g s1) _
      exact ⟨hNN, hQ, hTel⟩

  have hCyc : ∀ (s0 : m170_ThreeCapState F),
      sq (m170_runPar g ops s0).vc = sq s0.vc →
        m170_wordDissPar g ops s0 =
          m170_primEnergy2 s0.va s0.vb -
            m170_primEnergy2 (m170_runPar g ops s0).va (m170_runPar g ops s0).vb := by
    intro s0 hSqVc
    let sf := m170_runPar g ops s0
    rw [(hInd ops s0).2.2]
    unfold m170_totalEnergy3 m170_primEnergy2
    rw [m170_div_sub_div_same, m170_div_sub_div_same]
    have hRewrite : ((sq sf.va + sq sf.vb) + g * sq sf.vc) =
        ((sq sf.va + sq sf.vb) + g * sq s0.vc) := by rw [hSqVc]
    rw [hRewrite]
    rw [add_comm (sq s0.va + sq s0.vb) (g * sq s0.vc)]
    rw [add_comm (sq sf.va + sq sf.vb) (g * sq s0.vc)]
    rw [m170_cancel_add_left_sub (g * sq s0.vc)]

  have hEqEnd : ∀ v0 : F,
      let s0 : m170_ThreeCapState F := { va := 1, vb := 0, vc := v0 }
      let sf := m170_runPar g ops s0
      sf.vc = v0 → sf.va = sf.vb →
        sf.va = (1 : F) / 2 ∧ sf.vb = (1 : F) / 2 ∧ m170_wordDissPar g ops s0 = (1 : F) / 4 := by
    intro v0 s0 sf hVc hVab
    have hQ := (hInd ops s0).2.1
    unfold m170_totalCharge3 at hQ
    have hPrimQ : sf.va + sf.vb = 1 := by
      have h1 : (sf.va + sf.vb) + g * v0 = (1 + 0) + g * v0 := by
        have hQ' : (sf.va + sf.vb) + g * sf.vc = (1 + 0) + g * v0 := hQ
        rw [hVc] at hQ'
        exact hQ'
      rw [add_zero] at h1
      exact add_right_cancel h1
    have hVaHalf : sf.va = (1 : F) / 2 := by
      rw [← hVab, ← m170_two_mul sf.va] at hPrimQ
      exact (eq_div_iff_mul_eq two_ne_zero).mpr hPrimQ
    have hVbHalf : sf.vb = (1 : F) / 2 := hVab.symm.trans hVaHalf
    have hSqVc : sq sf.vc = sq s0.vc := by
      show sq sf.vc = sq v0
      rw [hVc]
    have hDiss := hCyc s0 hSqVc
    have hVal : m170_primEnergy2 s0.va s0.vb - m170_primEnergy2 sf.va sf.vb = (1 : F) / 4 := by
      unfold m170_primEnergy2
      show ((sq (1 : F) + sq (0 : F)) / 2) - ((sq sf.va + sq sf.vb) / 2) = (1 : F) / 4
      rw [hVaHalf, hVbHalf]
      have hSq1 : sq (1 : F) = 1 := one_mul 1
      have hSq0 : sq (0 : F) = 0 := mul_zero 0
      rw [hSq1, hSq0, add_zero, ← m170_two_mul (sq ((1 : F) / 2))]
      rw [m170_sq_div 1 two_ne_zero, hSq1]
      have h24 : (2 : F) * ((1 : F) / (2 * 2)) = (1 : F) / 2 := by
        apply Eq.symm
        apply m170_div_eq_of_mul_eq two_ne_zero
        rw [← mul_assoc 2 2 _, mul_comm (2 * 2) _,
            div_mul_cancel _ (mul_ne_zero two_ne_zero two_ne_zero)]
      have hSq2 : sq (2 : F) = 2 * 2 := rfl
      rw [hSq2, h24, m170_div_sub_div_same]
      apply m170_div_eq_of_mul_eq two_ne_zero
      have h2eq4 : (2 : F) * 2 = 4 := by
        have h : (2 : F) + 2 = 4 := rfl
        rw [m170_two_mul 2, h]
      calc
        (2 : F) * ((1 : F) / 4)
          = (1 : F) / 2 := by
              apply Eq.symm
              apply m170_div_eq_of_mul_eq two_ne_zero
              rw [← mul_assoc 2 2 ((1 : F) / 4), h2eq4, mul_div_cancel_left 1 four_ne_zero]
        _ = (1 : F) - (1 : F) / 2 := by
              apply Eq.symm
              apply add_right_cancel (c := (1 : F) / 2)
              rw [sub_add_cancel, ← m170_two_mul ((1 : F) / 2), mul_div_cancel_left 1 two_ne_zero]
    rw [hVal] at hDiss
    exact ⟨hVaHalf, hVbHalf, hDiss⟩

  exact ⟨fun s0 => (hInd ops s0).1,
         fun s0 => (hInd ops s0).2.1,
         fun s0 => (hInd ops s0).2.2,
         hCyc,
         hEqEnd⟩

-- ============================================================================
-- THEOREM 3: UNCHARGED PARALLEL CATALYST STRICT INERTNESS (EXACT COLLAPSE)
-- ============================================================================
private theorem m170_pos_vc_irreversible {F : Type u} [OrderedField F]
    (g : F) (hg : (0 : F) < g) :
    ∀ (ops : List m170_ParOp) (s : m170_ThreeCapState F),
      (0 : F) ≤ s.va → (0 : F) ≤ s.vb → (0 : F) < s.vc →
        (0 : F) < (m170_runPar g ops s).vc := by
  intro ops
  induction ops with
  | nil =>
    intro s _ _ hvc
    exact hvc
  | cons op rest ih =>
    intro s hva hvb hvc
    have h1g : (0 : F) < 1 + g := add_pos OrderedField.zero_lt_one hg
    have h2g : (0 : F) < 2 + g := add_pos two_pos hg
    have hgvc : (0 : F) < g * s.vc := OrderedField.mul_pos hg hvc
    cases op with
    | ab =>
      have hm : (0 : F) ≤ (s.va + s.vb) / 2 := m170_div_nonneg (add_nonneg hva hvb) two_pos
      exact ih (m170_stepPar g .ab s) hm hm hvc
    | ac =>
      have hu : (0 : F) < (s.va + g * s.vc) / (1 + g) :=
        div_pos (add_pos_of_nonneg_of_pos hva hgvc) h1g
      exact ih (m170_stepPar g .ac s) (le_of_lt hu) hvb hu
    | bc =>
      have hu : (0 : F) < (s.vb + g * s.vc) / (1 + g) :=
        div_pos (add_pos_of_nonneg_of_pos hvb hgvc) h1g
      exact ih (m170_stepPar g .bc s) hva (le_of_lt hu) hu
    | abc =>
      have hu : (0 : F) < ((s.va + s.vb) + g * s.vc) / (2 + g) :=
        div_pos (add_pos_of_nonneg_of_pos (add_nonneg hva hvb) hgvc) h2g
      exact ih (m170_stepPar g .abc s) (le_of_lt hu) (le_of_lt hu) hu

/-- **Theorem 3 (`m170_uncharged_parallel_catalyst_strict_inertness`)**:
    Under unsigned common-ground parallel switches (`List m170_ParOp`), an **uncharged**
    cyclic catalyst (`V_cat(0) = 0 → V_cat(L) = 0`) is completely inert on `(1, 0, 0)`:
    for EVERY `ops : List m170_ParOp` and `g > 0`, if `(runPar g ops ⟨1, 0, 0⟩).vc = 0`,
    then the final primary voltages collapse strictly to the 2-point uncatalyzed set
    `{(1, 0), (1/2, 1/2)}` (so `V_B(L) ≤ 1/2 ≤ V_A(L)` universally)! -/
theorem m170_uncharged_parallel_catalyst_strict_inertness {F : Type u} [OrderedField F]
    (g : F) (hg : (0 : F) < g) (ops : List m170_ParOp) :
    let sf := m170_runPar g ops { va := 1, vb := 0, vc := 0 }
    sf.vc = 0 →
      ((sf.va = 1 ∧ sf.vb = 0) ∨ (sf.va = (1 : F) / 2 ∧ sf.vb = (1 : F) / 2)) ∧
      sf.vb ≤ (1 : F) / 2 ∧ (1 : F) / 2 ≤ sf.va := by
  have h1g : (0 : F) < 1 + g := add_pos OrderedField.zero_lt_one hg
  have h2g : (0 : F) < 2 + g := add_pos two_pos hg
  have hHalfPos : (0 : F) < (1 : F) / 2 := div_pos OrderedField.zero_lt_one two_pos
  have hFrom10_or_half : ∀ (w : List m170_ParOp) (s : m170_ThreeCapState F),
      (s = { va := 1, vb := 0, vc := 0 } ∨ s = { va := (1 : F) / 2, vb := (1 : F) / 2, vc := 0 }) →
      (m170_runPar g w s).vc = 0 →
      ((m170_runPar g w s).va = 1 ∧ (m170_runPar g w s).vb = 0) ∨
      ((m170_runPar g w s).va = (1 : F) / 2 ∧ (m170_runPar g w s).vb = (1 : F) / 2) := by
    intro w
    induction w with
    | nil =>
      intro s hs _
      cases hs with
      | inl h10 =>
        rw [h10]
        exact Or.inl ⟨rfl, rfl⟩
      | inr hhh =>
        rw [hhh]
        exact Or.inr ⟨rfl, rfl⟩
    | cons op rest ih =>
      intro s hs hVc0
      cases hs with
      | inl h10 =>
        rw [h10] at hVc0 ⊢
        cases op with
        | ab =>
          have hStep : m170_stepPar g .ab { va := (1 : F), vb := 0, vc := 0 } =
              { va := (1 : F) / 2, vb := (1 : F) / 2, vc := 0 } := by
            unfold m170_stepPar
            rw [add_zero]
          change (m170_runPar g rest (m170_stepPar g .ab { va := 1, vb := 0, vc := 0 })).vc = 0 at hVc0
          change ((m170_runPar g rest (m170_stepPar g .ab { va := 1, vb := 0, vc := 0 })).va = 1 ∧
                  (m170_runPar g rest (m170_stepPar g .ab { va := 1, vb := 0, vc := 0 })).vb = 0) ∨
                 ((m170_runPar g rest (m170_stepPar g .ab { va := 1, vb := 0, vc := 0 })).va = (1 : F) / 2 ∧
                  (m170_runPar g rest (m170_stepPar g .ab { va := 1, vb := 0, vc := 0 })).vb = (1 : F) / 2)
          rw [hStep] at hVc0 ⊢
          exact ih _ (Or.inr rfl) hVc0
        | bc =>
          have hStep : m170_stepPar g .bc { va := (1 : F), vb := 0, vc := 0 } =
              { va := (1 : F), vb := 0, vc := 0 } := by
            unfold m170_stepPar
            have hz : ((0 : F) + g * 0) / (1 + g) = 0 := by
              rw [mul_zero, add_zero, div_eq_mul_inv, zero_mul]
            rw [hz]
          change (m170_runPar g rest (m170_stepPar g .bc { va := 1, vb := 0, vc := 0 })).vc = 0 at hVc0
          change ((m170_runPar g rest (m170_stepPar g .bc { va := 1, vb := 0, vc := 0 })).va = 1 ∧
                  (m170_runPar g rest (m170_stepPar g .bc { va := 1, vb := 0, vc := 0 })).vb = 0) ∨
                 ((m170_runPar g rest (m170_stepPar g .bc { va := 1, vb := 0, vc := 0 })).va = (1 : F) / 2 ∧
                  (m170_runPar g rest (m170_stepPar g .bc { va := 1, vb := 0, vc := 0 })).vb = (1 : F) / 2)
          rw [hStep] at hVc0 ⊢
          exact ih _ (Or.inl rfl) hVc0
        | ac =>
          have huPos : (0 : F) < ((1 : F) + g * 0) / (1 + g) := by
            rw [mul_zero, add_zero]
            exact div_pos OrderedField.zero_lt_one h1g
          have hPosEnd := m170_pos_vc_irreversible g hg rest
            (m170_stepPar g .ac { va := 1, vb := 0, vc := 0 })
            (le_of_lt huPos) (le_refl 0) huPos
          exact False.elim (OrderedField.lt_irrefl 0 (hVc0 ▸ hPosEnd))
        | abc =>
          have huPos : (0 : F) < (((1 : F) + 0) + g * 0) / (2 + g) := by
            rw [add_zero, mul_zero, add_zero]
            exact div_pos OrderedField.zero_lt_one h2g
          have hPosEnd := m170_pos_vc_irreversible g hg rest
            (m170_stepPar g .abc { va := 1, vb := 0, vc := 0 })
            (le_of_lt huPos) (le_of_lt huPos) huPos
          exact False.elim (OrderedField.lt_irrefl 0 (hVc0 ▸ hPosEnd))
      | inr hhh =>
        rw [hhh] at hVc0 ⊢
        cases op with
        | ab =>
          have hStep : m170_stepPar g .ab { va := (1 : F) / 2, vb := (1 : F) / 2, vc := 0 } =
              { va := (1 : F) / 2, vb := (1 : F) / 2, vc := 0 } := by
            unfold m170_stepPar
            have hh : ((1 : F) / 2 + (1 : F) / 2) / 2 = (1 : F) / 2 := by
              rw [← m170_two_mul ((1 : F) / 2), mul_div_cancel_left _ two_ne_zero]
            rw [hh]
          change (m170_runPar g rest (m170_stepPar g .ab { va := (1 : F) / 2, vb := (1 : F) / 2, vc := 0 })).vc = 0 at hVc0
          change ((m170_runPar g rest (m170_stepPar g .ab { va := (1 : F) / 2, vb := (1 : F) / 2, vc := 0 })).va = 1 ∧
                  (m170_runPar g rest (m170_stepPar g .ab { va := (1 : F) / 2, vb := (1 : F) / 2, vc := 0 })).vb = 0) ∨
                 ((m170_runPar g rest (m170_stepPar g .ab { va := (1 : F) / 2, vb := (1 : F) / 2, vc := 0 })).va = (1 : F) / 2 ∧
                  (m170_runPar g rest (m170_stepPar g .ab { va := (1 : F) / 2, vb := (1 : F) / 2, vc := 0 })).vb = (1 : F) / 2)
          rw [hStep] at hVc0 ⊢
          exact ih _ (Or.inr rfl) hVc0
        | ac =>
          have huPos : (0 : F) < ((1 : F) / 2 + g * 0) / (1 + g) := by
            rw [mul_zero, add_zero]
            exact div_pos hHalfPos h1g
          have hPosEnd := m170_pos_vc_irreversible g hg rest
            (m170_stepPar g .ac { va := (1 : F) / 2, vb := (1 : F) / 2, vc := 0 })
            (le_of_lt huPos) (le_of_lt hHalfPos) huPos
          exact False.elim (OrderedField.lt_irrefl 0 (hVc0 ▸ hPosEnd))
        | bc =>
          have huPos : (0 : F) < ((1 : F) / 2 + g * 0) / (1 + g) := by
            rw [mul_zero, add_zero]
            exact div_pos hHalfPos h1g
          have hPosEnd := m170_pos_vc_irreversible g hg rest
            (m170_stepPar g .bc { va := (1 : F) / 2, vb := (1 : F) / 2, vc := 0 })
            (le_of_lt hHalfPos) (le_of_lt huPos) huPos
          exact False.elim (OrderedField.lt_irrefl 0 (hVc0 ▸ hPosEnd))
        | abc =>
          have huPos : (0 : F) < (((1 : F) / 2 + (1 : F) / 2) + g * 0) / (2 + g) := by
            rw [mul_zero, add_zero, ← m170_two_mul ((1 : F) / 2), mul_div_cancel_left 1 two_ne_zero]
            exact div_pos OrderedField.zero_lt_one h2g
          have hPosEnd := m170_pos_vc_irreversible g hg rest
            (m170_stepPar g .abc { va := (1 : F) / 2, vb := (1 : F) / 2, vc := 0 })
            (le_of_lt huPos) (le_of_lt huPos) huPos
          exact False.elim (OrderedField.lt_irrefl 0 (hVc0 ▸ hPosEnd))

  intro sf hVc0
  have hCases := hFrom10_or_half ops { va := 1, vb := 0, vc := 0 } (Or.inl rfl) hVc0
  have hBounds : sf.vb ≤ (1 : F) / 2 ∧ (1 : F) / 2 ≤ sf.va := by
    cases hCases with
    | inl h10 =>
      rw [h10.1, h10.2]
      have hHalfLt1 : (1 : F) / 2 < 1 := by
        apply m170_div_lt_of_lt_mul two_pos
        rw [mul_one]
        have h1 : (1 : F) + 0 < 1 + 1 := OrderedField.add_lt_add_left OrderedField.zero_lt_one 1
        rw [add_zero] at h1
        exact h1
      exact ⟨le_of_lt hHalfPos, le_of_lt hHalfLt1⟩
    | inr hhh =>
      rw [hhh.1, hhh.2]
      exact ⟨le_refl _, le_refl _⟩
  exact ⟨hCases, hBounds.1, hBounds.2⟩

-- ============================================================================
-- THEOREM 4: 3-PHASE COMMON-GROUND PARALLEL RC CATALYTIC ORDER INVERSION
-- ============================================================================
/-- **Theorem 4 (`m170_three_phase_catalytic_rc_order_inversion`)**:
    For EVERY catalyst capacitance ratio `g > 0` (even `g = 10⁻⁶`), initializing a single
    common-ground catalyst capacitor at `v0*(g) = (1 + 2*g) / (2 + 3*g)` and running the
    3-phase passive parallel RC schedule `[.ac, .ab, .bc]` on `(1, 0, v0*(g))`:
    1. Returns the catalyst **identically** to `V_cat(3) = v0*(g)` (zero net charge or energy
       extracted from the catalyst),
    2. Maps primary capacitors to `V_A(3) = (1 + g)/(2 + 3*g)` and `V_B(3) = (1 + 2*g)/(2 + 3*g)`,
    3. **Strictly inverts primary voltage ordering**: `V_A(3) < 1/2 < V_B(3)` with
       `V_B(3) - V_A(3) = g / (2 + 3*g) > 0`,
    4. Strictly reduces total Joule dissipation below uncatalyzed equalization
       (`wordDissPar = 1/4 - sq (g / (2 + 3*g)) / 4 < 1/4`)! -/
theorem m170_three_phase_catalytic_rc_order_inversion {F : Type u} [OrderedField F]
    (g : F) (hg : (0 : F) < g) :
    let v0 := m170_v0StarPar g
    let s0 : m170_ThreeCapState F := { va := 1, vb := 0, vc := v0 }
    let s3 := m170_runPar g m170_catInvertSchedule s0
    s3.va = (1 + g) / (2 + 3 * g) ∧
    s3.vb = (1 + 2 * g) / (2 + 3 * g) ∧
    s3.vc = v0 ∧
    s3.va < (1 : F) / 2 ∧
    (1 : F) / 2 < s3.vb ∧
    s3.vb - s3.va = g / (2 + 3 * g) ∧
    (0 : F) < s3.vb - s3.va ∧
    m170_wordDissPar g m170_catInvertSchedule s0 =
      (1 : F) / 4 - sq (g / (2 + 3 * g)) / 4 ∧
    m170_wordDissPar g m170_catInvertSchedule s0 < (1 : F) / 4 := by
  intro v0 s0 s3
  have h1gPos : (0 : F) < 1 + g := add_pos OrderedField.zero_lt_one hg
  have h1gNe  : (1 : F) + g ≠ 0 := ne_of_gt h1gPos
  have h3gPos : (0 : F) < 3 * g := OrderedField.mul_pos three_pos hg
  have hDenPos : (0 : F) < 2 + 3 * g := add_pos two_pos h3gPos
  have hDenNe  : (2 : F) + 3 * g ≠ 0 := ne_of_gt hDenPos

  have hStep1Val : (1 + g * v0) / (1 + g) = (2 * (1 + g)) / (2 + 3 * g) := by
    unfold v0 m170_v0StarPar
    apply m170_div_eq_of_mul_eq h1gNe
    apply eq_of_mul_right_cancel hDenNe
    have hL : ((1 + g) * ((2 * (1 + g)) / (2 + 3 * g))) * (2 + 3 * g) =
        (2 + 3 * g) + g * (1 + 2 * g) := by
      calc
        ((1 + g) * ((2 * (1 + g)) / (2 + 3 * g))) * (2 + 3 * g)
          = (1 + g) * (((2 * (1 + g)) / (2 + 3 * g)) * (2 + 3 * g)) := mul_assoc _ _ _
        _ = (1 + g) * (2 * (1 + g)) := by rw [div_mul_cancel _ hDenNe]
        _ = 2 * ((1 + g) * (1 + g)) := by
            rw [← mul_assoc (1 + g) 2 (1 + g), mul_comm (1 + g) 2, mul_assoc 2 (1 + g) (1 + g)]
        _ = (2 + 3 * g) + g * (1 + 2 * g) := by
            rw [add_mul 1 g (1 + g), one_mul, mul_add g 1 (g), mul_one]
            rw [m170_two_mul ((1 + g) + (g + g * g))]
            rw [mul_add g 1 (2 * g), mul_one, m170_two_mul g, mul_add g g g]
            rw [m170_three_mul g]
            have h11 : (1 : F) + 1 = 2 := rfl
            rw [add_add_add_comm (1 + g) (g + g * g) (1 + g) (g + g * g)]
            rw [add_add_add_comm 1 g 1 g, h11]
            rw [add_add_add_comm g (g * g) g (g * g)]
            rw [add_assoc 2 (g + g) ((g + g) + (g * g + g * g))]
            rw [← add_assoc (g + g) (g + g) (g * g + g * g)]
            have h4g : (g + g) + (g + g) = ((g + g) + g) + g := by
              rw [← add_assoc (g + g) g g]
            rw [h4g, add_assoc ((g + g) + g) g (g * g + g * g)]
            rw [← add_assoc 2 ((g + g) + g) (g + (g * g + g * g))]
    have hR : (1 + g * ((1 + 2 * g) / (2 + 3 * g))) * (2 + 3 * g) =
        (2 + 3 * g) + g * (1 + 2 * g) := by
      rw [add_mul 1 _ (2 + 3 * g), one_mul, m170_mul_div_assoc g (1 + 2 * g) (2 + 3 * g)]
      rw [div_mul_cancel _ hDenNe]
    exact hL.trans hR.symm

  have hStep2Val : ((2 * (1 + g)) / (2 + 3 * g) + 0) / 2 = (1 + g) / (2 + 3 * g) := by
    rw [add_zero]
    apply m170_div_eq_of_mul_eq two_ne_zero
    rw [← m170_mul_div_assoc 2 (1 + g) (2 + 3 * g)]

  have hStep3Val :
      ((1 + g) / (2 + 3 * g) + g * ((2 * (1 + g)) / (2 + 3 * g))) / (1 + g) =
        (1 + 2 * g) / (2 + 3 * g) := by
    rw [m170_mul_div_assoc g (2 * (1 + g)) (2 + 3 * g), m170_div_add_div_same]
    have hNum : (1 + g) + g * (2 * (1 + g)) = (1 + g) * (1 + 2 * g) := by
      rw [← mul_assoc g 2 (1 + g), mul_comm g 2]
      have h1 : (1 + g) + (2 * g) * (1 + g) = (1 + 2 * g) * (1 + g) := by
        rw [add_mul 1 (2 * g) (1 + g), one_mul]
      rw [h1, mul_comm (1 + 2 * g) (1 + g)]
    rw [hNum]
    apply m170_div_eq_of_mul_eq h1gNe
    rw [← m170_mul_div_assoc (1 + g) (1 + 2 * g) (2 + 3 * g)]

  have hs3_va : s3.va = (1 + g) / (2 + 3 * g) := by
    show (m170_runPar g [.ac, .ab, .bc] s0).va = (1 + g) / (2 + 3 * g)
    unfold m170_runPar m170_stepPar
    show (((1 + g * v0) / (1 + g) + 0) / 2) = (1 + g) / (2 + 3 * g)
    rw [hStep1Val, hStep2Val]

  have hs3_vb : s3.vb = (1 + 2 * g) / (2 + 3 * g) := by
    show (m170_runPar g [.ac, .ab, .bc] s0).vb = (1 + 2 * g) / (2 + 3 * g)
    unfold m170_runPar m170_stepPar
    show ((((1 + g * v0) / (1 + g) + 0) / 2 + g * ((1 + g * v0) / (1 + g))) / (1 + g)) =
         (1 + 2 * g) / (2 + 3 * g)
    rw [hStep1Val, hStep2Val, hStep3Val]

  have hs3_vc : s3.vc = v0 := by
    show (m170_runPar g [.ac, .ab, .bc] s0).vc = (1 + 2 * g) / (2 + 3 * g)
    unfold m170_runPar m170_stepPar
    show ((((1 + g * v0) / (1 + g) + 0) / 2 + g * ((1 + g * v0) / (1 + g))) / (1 + g)) =
         (1 + 2 * g) / (2 + 3 * g)
    rw [hStep1Val, hStep2Val, hStep3Val]

  have hDiff : s3.vb - s3.va = g / (2 + 3 * g) := by
    rw [hs3_vb, hs3_va, m170_div_sub_div_same]
    have hSub : (1 + 2 * g) - (1 + g) = g := by
      rw [m170_cancel_add_left_sub 1 (2 * g) g, m170_two_mul g, add_sub_cancel]
    rw [hSub]

  have hDiffPos : (0 : F) < s3.vb - s3.va := by
    rw [hDiff]
    exact div_pos hg hDenPos

  have hSum1 : s3.va + s3.vb = 1 := by
    rw [hs3_va, hs3_vb, m170_div_add_div_same]
    have hNum : (1 + g) + (1 + 2 * g) = 2 + 3 * g := by
      have h11 : (1 : F) + 1 = 2 := rfl
      rw [add_add_add_comm 1 g 1 (2 * g), h11, m170_two_mul g, m170_three_mul g, add_comm g (g + g)]
    rw [hNum]
    exact m170_div_eq_of_mul_eq hDenNe (mul_one (2 + 3 * g))

  have hVaLtHalf : s3.va < (1 : F) / 2 := by
    have h2va : 2 * s3.va < 1 := by
      rw [m170_two_mul s3.va, ← hSum1]
      exact OrderedField.add_lt_add_left (lt_of_sub_pos hDiffPos) s3.va
    exact m170_lt_div_of_mul_lt two_pos h2va

  have hHalfLtVb : (1 : F) / 2 < s3.vb := by
    have h2vb : (1 : F) < 2 * s3.vb := by
      rw [m170_two_mul s3.vb, ← hSum1]
      have hlt := OrderedField.add_lt_add_left (lt_of_sub_pos hDiffPos) s3.vb
      rw [add_comm s3.vb s3.va] at hlt
      exact hlt
    exact m170_div_lt_of_lt_mul two_pos h2vb

  have hTel := m170_cyclic_catalyst_path_independent_dissipation_telescoping g hg m170_catInvertSchedule
  have hSqVc : sq s3.vc = sq s0.vc := by
    show sq s3.vc = sq v0
    rw [hs3_vc]
  have hDissPrim := hTel.2.2.2.1 s0 hSqVc

  have hDissEq : m170_wordDissPar g m170_catInvertSchedule s0 =
      (1 : F) / 4 - sq (g / (2 + 3 * g)) / 4 := by
    rw [hDissPrim]
    unfold m170_primEnergy2
    show ((sq (1 : F) + sq (0 : F)) / 2) - ((sq s3.va + sq s3.vb) / 2) =
         (1 : F) / 4 - sq (g / (2 + 3 * g)) / 4
    have hSq1 : sq (1 : F) = 1 := one_mul 1
    have hSq0 : sq (0 : F) = 0 := mul_zero 0
    rw [hSq1, hSq0, add_zero]
    have hPar := m170_gen_pair_lagrange 1 1 s3.vb s3.va
    have h11 : (1 : F) + 1 = 2 := rfl
    rw [h11, one_mul, one_mul, one_mul, one_mul, one_mul, one_mul] at hPar
    rw [add_comm s3.vb s3.va, hSum1, hDiff, hSq1] at hPar
    have hSumSq : (sq s3.va + sq s3.vb) / 2 = (1 + sq (g / (2 + 3 * g))) / 4 := by
      have h2sum : (2 : F) * (sq s3.va + sq s3.vb) = 1 + sq (g / (2 + 3 * g)) := by
        rw [add_comm (sq s3.va) (sq s3.vb), add_comm (1 : F) (sq (g / (2 + 3 * g))), ← hPar, sub_add_cancel]
      apply m170_div_eq_of_mul_eq two_ne_zero
      apply eq_of_mul_right_cancel two_ne_zero
      have h22 : (2 : F) * 2 = 4 := by
        have h24 : (2 : F) + 2 = 4 := rfl
        rw [m170_two_mul 2, h24]
      calc
        (2 * ((1 + sq (g / (2 + 3 * g))) / 4)) * 2
          = 4 * ((1 + sq (g / (2 + 3 * g))) / 4) := by
              rw [mul_comm (2 * _) 2, ← mul_assoc 2 2 _, h22]
        _ = 1 + sq (g / (2 + 3 * g)) := mul_div_cancel_left _ four_ne_zero
        _ = (sq s3.va + sq s3.vb) * 2 := by rw [mul_comm _ 2, h2sum]
    rw [hSumSq]
    have hHalf24 : (1 : F) / 2 = (2 : F) / 4 := by
      apply Eq.symm
      apply m170_div_eq_of_mul_eq four_ne_zero
      apply eq_of_mul_right_cancel two_ne_zero
      have h22 : (2 : F) * 2 = 4 := by
        have h24 : (2 : F) + 2 = 4 := rfl
        rw [m170_two_mul 2, h24]
      rw [mul_assoc 4 ((1 : F) / 2) 2, div_mul_cancel 1 two_ne_zero, mul_one, h22]
    rw [hHalf24, m170_div_sub_div_same]
    have hNum2 : (2 : F) - (1 + sq (g / (2 + 3 * g))) = 1 - sq (g / (2 + 3 * g)) :=
      m170_cancel_add_left_sub 1 1 (sq (g / (2 + 3 * g)))
    rw [hNum2, ← m170_div_sub_div_same]

  have hDissLt : m170_wordDissPar g m170_catInvertSchedule s0 < (1 : F) / 4 := by
    rw [hDissEq]
    apply lt_of_sub_pos
    have hSub : (1 : F) / 4 - ((1 : F) / 4 - sq (g / (2 + 3 * g)) / 4) =
        sq (g / (2 + 3 * g)) / 4 := by
      rw [sub_eq_add_neg ((1 : F) / 4) _, neg_sub, add_comm ((1 : F) / 4) _, sub_add_cancel]
    rw [hSub]
    exact div_pos (sq_pos_of_ne_zero (ne_of_gt (div_pos hg hDenPos))) four_pos

  exact ⟨hs3_va, hs3_vb, hs3_vc, hVaLtHalf, hHalfLtVb, hDiff, hDiffPos, hDissEq, hDissLt⟩
-- ============================================================================
-- PRIVATE HELPERS FOR THEOREM 5 & THEOREM 6 (SLAB-TO-CHORD & HEPTAGON SLICE)
-- ============================================================================

private def m170_InSlab {F : Type u} [OrderedField F]
    (g v0 : F) (s : m170_ThreeCapState F) : Prop :=
  m170_totalCharge3 g s = 1 + g * v0 ∧
  (m170_hepP2 g v0).va ≤ s.va ∧ s.va ≤ 1 ∧
  (0 : F) ≤ s.vb ∧ s.vb ≤ (m170_hepP5 g v0).vb ∧
  (m170_hepP4 g v0).vc ≤ s.vc ∧ s.vc ≤ (m170_hepP1 g v0).vc

private theorem m170_eq_of_va_eq_vb_charge_vc {F : Type u} [OrderedField F]
    (g : F) {u v : m170_ThreeCapState F}
    (hu : u.va = u.vb) (hv : v.va = v.vb)
    (hQ : m170_totalCharge3 g u = m170_totalCharge3 g v)
    (hc : u.vc = v.vc) : u = v := by
  unfold m170_totalCharge3 at hQ
  rw [← hu, ← hv, hc, ← m170_two_mul u.va, ← m170_two_mul v.va] at hQ
  have h2eq : (2 : F) * u.va = (2 : F) * v.va := add_right_cancel hQ
  have ha : u.va = v.va := by
    rw [mul_comm 2 u.va, mul_comm 2 v.va] at h2eq
    exact eq_of_mul_right_cancel two_ne_zero h2eq
  have hb : u.vb = v.vb := hu.symm.trans (ha.trans hv)
  exact m170_state3_ext ha hb hc

private theorem m170_eq_of_va_eq_vc_charge_vb {F : Type u} [OrderedField F]
    (g : F) (hg : (0 : F) < g) {u v : m170_ThreeCapState F}
    (hu : u.va = u.vc) (hv : v.va = v.vc)
    (hQ : m170_totalCharge3 g u = m170_totalCharge3 g v)
    (hb : u.vb = v.vb) : u = v := by
  have h1gNe : (1 : F) + g ≠ 0 := ne_of_gt (add_pos OrderedField.zero_lt_one hg)
  unfold m170_totalCharge3 at hQ
  have hL : (u.va + u.vb) + g * u.vc = u.vb + u.va * (1 + g) := by
    rw [← hu, add_comm u.va u.vb, add_assoc u.vb u.va (g * u.va)]
    rw [mul_add u.va 1 g, mul_one, mul_comm g u.va]
  have hR : (v.va + v.vb) + g * v.vc = u.vb + v.va * (1 + g) := by
    rw [← hv, ← hb, add_comm v.va u.vb, add_assoc u.vb v.va (g * v.va)]
    rw [mul_add v.va 1 g, mul_one, mul_comm g v.va]
  rw [hL, hR] at hQ
  have ha : u.va = v.va := eq_of_mul_right_cancel h1gNe (add_left_cancel hQ)
  have hc : u.vc = v.vc := hu.symm.trans (ha.trans hv)
  exact m170_state3_ext ha hb hc

private theorem m170_eq_of_vb_eq_vc_charge_va {F : Type u} [OrderedField F]
    (g : F) (hg : (0 : F) < g) {u v : m170_ThreeCapState F}
    (hu : u.vb = u.vc) (hv : v.vb = v.vc)
    (hQ : m170_totalCharge3 g u = m170_totalCharge3 g v)
    (ha : u.va = v.va) : u = v := by
  have h1gNe : (1 : F) + g ≠ 0 := ne_of_gt (add_pos OrderedField.zero_lt_one hg)
  unfold m170_totalCharge3 at hQ
  have hL : (u.va + u.vb) + g * u.vc = u.va + u.vb * (1 + g) := by
    rw [← hu, add_assoc u.va u.vb (g * u.vb)]
    rw [mul_add u.vb 1 g, mul_one, mul_comm g u.vb]
  have hR : (v.va + v.vb) + g * v.vc = u.va + v.vb * (1 + g) := by
    rw [← hv, ← ha, add_assoc u.va v.vb (g * v.vb)]
    rw [mul_add v.vb 1 g, mul_one, mul_comm g v.vb]
  rw [hL, hR] at hQ
  have hb : u.vb = v.vb := eq_of_mul_right_cancel h1gNe (add_left_cancel hQ)
  have hc : u.vc = v.vc := hu.symm.trans (hb.trans hv)
  exact m170_state3_ext ha hb hc

private theorem m170_segComb3_charge {F : Type u} [OrderedField F]
    (g w Q : F) {u v : m170_ThreeCapState F}
    (hu : m170_totalCharge3 g u = Q) (hv : m170_totalCharge3 g v = Q) :
    m170_totalCharge3 g (m170_segComb3 w u v) = Q := by
  unfold m170_totalCharge3 m170_segComb3
  show ((w * u.va + (1 - w) * v.va) + (w * u.vb + (1 - w) * v.vb)) +
       g * (w * u.vc + (1 - w) * v.vc) = Q
  rw [add_add_add_comm (w * u.va) ((1 - w) * v.va) (w * u.vb) ((1 - w) * v.vb)]
  rw [← mul_add w u.va u.vb, ← mul_add (1 - w) v.va v.vb]
  rw [mul_add g (w * u.vc) ((1 - w) * v.vc)]
  have hgw : g * (w * u.vc) = w * (g * u.vc) := by
    rw [← mul_assoc g w u.vc, mul_comm g w, mul_assoc w g u.vc]
  have hg1w : g * ((1 - w) * v.vc) = (1 - w) * (g * v.vc) := by
    rw [← mul_assoc g (1 - w) v.vc, mul_comm g (1 - w), mul_assoc (1 - w) g v.vc]
  rw [hgw, hg1w, add_add_add_comm (w * (u.va + u.vb)) ((1 - w) * (v.va + v.vb)) _ _]
  rw [← mul_add w (u.va + u.vb) (g * u.vc), ← mul_add (1 - w) (v.va + v.vb) (g * v.vc)]
  unfold m170_totalCharge3 at hu hv
  rw [hu, hv, ← add_mul w (1 - w) Q, add_comm w (1 - w), sub_add_cancel, one_mul]

private theorem m170_bary7_linear_le {F : Type u} [OrderedField F]
    {w0 w1 w2 w3 w4 w5 w6 M x0 x1 x2 x3 x4 x5 x6 : F}
    (hw0 : (0 : F) ≤ w0) (hw1 : (0 : F) ≤ w1) (hw2 : (0 : F) ≤ w2) (hw3 : (0 : F) ≤ w3)
    (hw4 : (0 : F) ≤ w4) (hw5 : (0 : F) ≤ w5) (hw6 : (0 : F) ≤ w6)
    (hsum : (((((w0 + w1) + w2) + w3) + w4) + w5) + w6 = 1)
    (hx0 : x0 ≤ M) (hx1 : x1 ≤ M) (hx2 : x2 ≤ M) (hx3 : x3 ≤ M)
    (hx4 : x4 ≤ M) (hx5 : x5 ≤ M) (hx6 : x6 ≤ M) :
    (((((w0 * x0 + w1 * x1) + w2 * x2) + w3 * x3) + w4 * x4) + w5 * x5) + w6 * x6 ≤ M := by
  have t0 := m170_mul_le_mul_of_nonneg_left hx0 hw0
  have t1 := m170_mul_le_mul_of_nonneg_left hx1 hw1
  have t2 := m170_mul_le_mul_of_nonneg_left hx2 hw2
  have t3 := m170_mul_le_mul_of_nonneg_left hx3 hw3
  have t4 := m170_mul_le_mul_of_nonneg_left hx4 hw4
  have t5 := m170_mul_le_mul_of_nonneg_left hx5 hw5
  have t6 := m170_mul_le_mul_of_nonneg_left hx6 hw6
  have s01 := hyst_add_le_add t0 t1
  have s02 := hyst_add_le_add s01 t2
  have s03 := hyst_add_le_add s02 t3
  have s04 := hyst_add_le_add s03 t4
  have s05 := hyst_add_le_add s04 t5
  have s06 := hyst_add_le_add s05 t6
  have hRHS : (((((w0 * M + w1 * M) + w2 * M) + w3 * M) + w4 * M) + w5 * M) + w6 * M = M := by
    rw [← add_mul w0 w1 M, ← add_mul (w0 + w1) w2 M, ← add_mul ((w0 + w1) + w2) w3 M,
        ← add_mul (((w0 + w1) + w2) + w3) w4 M, ← add_mul ((((w0 + w1) + w2) + w3) + w4) w5 M,
        ← add_mul (((((w0 + w1) + w2) + w3) + w4) + w5) w6 M, hsum, one_mul]
  rw [hRHS] at s06
  exact s06

private theorem m170_bary7_le_linear {F : Type u} [OrderedField F]
    {w0 w1 w2 w3 w4 w5 w6 m x0 x1 x2 x3 x4 x5 x6 : F}
    (hw0 : (0 : F) ≤ w0) (hw1 : (0 : F) ≤ w1) (hw2 : (0 : F) ≤ w2) (hw3 : (0 : F) ≤ w3)
    (hw4 : (0 : F) ≤ w4) (hw5 : (0 : F) ≤ w5) (hw6 : (0 : F) ≤ w6)
    (hsum : (((((w0 + w1) + w2) + w3) + w4) + w5) + w6 = 1)
    (hx0 : m ≤ x0) (hx1 : m ≤ x1) (hx2 : m ≤ x2) (hx3 : m ≤ x3)
    (hx4 : m ≤ x4) (hx5 : m ≤ x5) (hx6 : m ≤ x6) :
    m ≤ (((((w0 * x0 + w1 * x1) + w2 * x2) + w3 * x3) + w4 * x4) + w5 * x5) + w6 * x6 := by
  have t0 := m170_mul_le_mul_of_nonneg_left hx0 hw0
  have t1 := m170_mul_le_mul_of_nonneg_left hx1 hw1
  have t2 := m170_mul_le_mul_of_nonneg_left hx2 hw2
  have t3 := m170_mul_le_mul_of_nonneg_left hx3 hw3
  have t4 := m170_mul_le_mul_of_nonneg_left hx4 hw4
  have t5 := m170_mul_le_mul_of_nonneg_left hx5 hw5
  have t6 := m170_mul_le_mul_of_nonneg_left hx6 hw6
  have s01 := hyst_add_le_add t0 t1
  have s02 := hyst_add_le_add s01 t2
  have s03 := hyst_add_le_add s02 t3
  have s04 := hyst_add_le_add s03 t4
  have s05 := hyst_add_le_add s04 t5
  have s06 := hyst_add_le_add s05 t6
  have hLHS : (((((w0 * m + w1 * m) + w2 * m) + w3 * m) + w4 * m) + w5 * m) + w6 * m = m := by
    rw [← add_mul w0 w1 m, ← add_mul (w0 + w1) w2 m, ← add_mul ((w0 + w1) + w2) w3 m,
        ← add_mul (((w0 + w1) + w2) + w3) w4 m, ← add_mul ((((w0 + w1) + w2) + w3) + w4) w5 m,
        ← add_mul (((((w0 + w1) + w2) + w3) + w4) + w5) w6 m, hsum, one_mul]
  rw [hLHS] at s06
  exact s06

private theorem m170_vertices_in_slab {F : Type u} [OrderedField F]
    (g v0 : F) (hg : (0 : F) < g) (hv0_lo : (0 : F) ≤ v0) (hv0_hi : v0 ≤ 1) :
    m170_InSlab g v0 (m170_hepP0 v0) ∧
    m170_InSlab g v0 (m170_hepP1 g v0) ∧
    m170_InSlab g v0 (m170_hepP2 g v0) ∧
    m170_InSlab g v0 (m170_hepP3 g v0) ∧
    m170_InSlab g v0 (m170_hepP4 g v0) ∧
    m170_InSlab g v0 (m170_hepP5 g v0) ∧
    m170_InSlab g v0 (m170_hepP6 g v0) := by
  have h1gPos : (0 : F) < 1 + g := add_pos OrderedField.zero_lt_one hg
  have h1gNe  : (1 : F) + g ≠ 0 := ne_of_gt h1gPos
  let cmin := (g * v0) / (1 + g)
  let cmax := (1 + g * v0) / (1 + g)
  let amin := cmax / 2
  let bmax := (1 + cmin) / 2

  have hp1_va : (m170_hepP1 g v0).va = cmax := rfl
  have hp1_vb : (m170_hepP1 g v0).vb = 0 := rfl
  have hp1_vc : (m170_hepP1 g v0).vc = cmax := rfl
  have hp2_va : (m170_hepP2 g v0).va = amin := by
    show (cmax + 0) / 2 = cmax / 2
    rw [add_zero]
  have hp2_vb : (m170_hepP2 g v0).vb = amin := hp2_va
  have hp2_vc : (m170_hepP2 g v0).vc = cmax := rfl
  have hp4_va : (m170_hepP4 g v0).va = 1 := rfl
  have hp4_vb : (m170_hepP4 g v0).vb = cmin := by
    show (0 + g * v0) / (1 + g) = (g * v0) / (1 + g)
    rw [zero_add]
  have hp4_vc : (m170_hepP4 g v0).vc = cmin := hp4_vb
  have hp5_va : (m170_hepP5 g v0).va = bmax := by
    show (1 + ((0 + g * v0) / (1 + g))) / 2 = (1 + cmin) / 2
    rw [zero_add]
  have hp5_vb : (m170_hepP5 g v0).vb = bmax := hp5_va
  have hp5_vc : (m170_hepP5 g v0).vc = cmin := hp4_vb

  have hcmin_nn : (0 : F) ≤ cmin :=
    m170_div_nonneg (mul_nonneg (le_of_lt hg) hv0_lo) h1gPos
  have hcmin_le_v0 : cmin ≤ v0 := by
    apply m170_div_le_of_le_mul h1gPos
    rw [add_mul 1 g v0, one_mul]
    have h0v : (0 : F) + g * v0 ≤ v0 + g * v0 := hyst_add_le_add hv0_lo (le_refl _)
    rw [zero_add] at h0v
    exact h0v
  have hv0_le_cmax : v0 ≤ cmax := by
    apply m170_le_div_of_mul_le h1gPos
    rw [add_mul 1 g v0, one_mul]
    exact hyst_add_le_add hv0_hi (le_refl _)
  have hcmin_le_cmax : cmin ≤ cmax := hyst_le_trans hcmin_le_v0 hv0_le_cmax
  have hcmax_pos : (0 : F) < cmax :=
    div_pos (add_pos_of_pos_of_nonneg OrderedField.zero_lt_one
      (mul_nonneg (le_of_lt hg) hv0_lo)) h1gPos
  have hcmax_le_1 : cmax ≤ 1 := by
    apply m170_div_le_of_le_mul h1gPos
    rw [mul_one]
    have hgv : g * v0 ≤ g := by
      have h1 := m170_mul_le_mul_of_nonneg_left hv0_hi (le_of_lt hg)
      rw [mul_one] at h1
      exact h1
    exact hyst_add_le_add (le_refl 1) hgv
  have hcmin_le_1 : cmin ≤ 1 := hyst_le_trans hcmin_le_cmax hcmax_le_1

  have hamin_nn : (0 : F) ≤ amin := le_of_lt (div_pos hcmax_pos two_pos)
  have hamin_le_cmax : amin ≤ cmax := by
    apply m170_div_le_of_le_mul two_pos
    rw [m170_two_mul cmax]
    have h0c : cmax + 0 ≤ cmax + cmax := hyst_add_le_add (le_refl cmax) (le_of_lt hcmax_pos)
    rw [add_zero] at h0c
    exact h0c
  have hamin_le_1 : amin ≤ 1 := hyst_le_trans hamin_le_cmax hcmax_le_1

  have h1g_cmax : (1 + g) * cmax = 1 + g * v0 := mul_div_cancel_left _ h1gNe
  have h1g_cmin : (1 + g) * cmin = g * v0 := mul_div_cancel_left _ h1gNe

  have hcmax_le_1cmin : cmax ≤ 1 + cmin := by
    apply m170_div_le_of_le_mul h1gPos
    rw [mul_add (1 + g) 1 cmin, mul_one, h1g_cmin]
    have h1_le_1g : (1 : F) ≤ 1 + g := by
      have h0 : (1 : F) + 0 ≤ 1 + g := hyst_add_le_add (le_refl 1) (le_of_lt hg)
      rw [add_zero] at h0
      exact h0
    exact hyst_add_le_add h1_le_1g (le_refl _)

  have hamin_le_bmax : amin ≤ bmax := by
    show cmax / 2 ≤ (1 + cmin) / 2
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact m170_mul_le_mul_of_nonneg_right hcmax_le_1cmin (le_of_lt (inv_pos two_pos))
  have hbmax_nn : (0 : F) ≤ bmax := hyst_le_trans hamin_nn hamin_le_bmax
  have hbmax_le_1 : bmax ≤ 1 := by
    apply m170_div_le_of_le_mul two_pos
    rw [mul_one]
    exact hyst_add_le_add (le_refl 1) hcmin_le_1
  have hcmin_le_bmax : cmin ≤ bmax := by
    apply m170_le_div_of_mul_le two_pos
    rw [m170_two_mul cmin]
    exact hyst_add_le_add hcmin_le_1 (le_refl cmin)

  have hAvgBounds : ∀ {lo hi x z : F},
      lo ≤ x → x ≤ hi → lo ≤ z → z ≤ hi →
      lo ≤ (x + g * z) / (1 + g) ∧ (x + g * z) / (1 + g) ≤ hi := by
    intro lo hi x z hxl hxh hzl hzh
    constructor
    · apply m170_le_div_of_mul_le h1gPos
      rw [add_mul 1 g lo, one_mul]
      exact hyst_add_le_add hxl (m170_mul_le_mul_of_nonneg_left hzl (le_of_lt hg))
    · apply m170_div_le_of_le_mul h1gPos
      rw [add_mul 1 g hi, one_mul]
      exact hyst_add_le_add hxh (m170_mul_le_mul_of_nonneg_left hzh (le_of_lt hg))

  have hQ0 : m170_totalCharge3 g (m170_hepP0 v0) = 1 + g * v0 := by
    unfold m170_totalCharge3 m170_hepP0
    show (1 + 0) + g * v0 = 1 + g * v0
    rw [add_zero]
  have hStepQ := fun (op : m170_ParOp) (s : m170_ThreeCapState F) =>
    (m170_step_charge_conservation_and_joule_sos g hg s).1 op
  have hQ1 : m170_totalCharge3 g (m170_hepP1 g v0) = 1 + g * v0 := (hStepQ .ac _).trans hQ0
  have hQ2 : m170_totalCharge3 g (m170_hepP2 g v0) = 1 + g * v0 := (hStepQ .ab _).trans hQ1
  have hQ3 : m170_totalCharge3 g (m170_hepP3 g v0) = 1 + g * v0 := (hStepQ .bc _).trans hQ2
  have hQ4 : m170_totalCharge3 g (m170_hepP4 g v0) = 1 + g * v0 := (hStepQ .bc _).trans hQ0
  have hQ5 : m170_totalCharge3 g (m170_hepP5 g v0) = 1 + g * v0 := (hStepQ .ab _).trans hQ4
  have hQ6 : m170_totalCharge3 g (m170_hepP6 g v0) = 1 + g * v0 := (hStepQ .ac _).trans hQ5

  let u3 := (amin + g * cmax) / (1 + g)
  have hp3_va : (m170_hepP3 g v0).va = amin := hp2_va
  have hp3_vb : (m170_hepP3 g v0).vb = u3 := by
    show ((m170_hepP2 g v0).vb + g * (m170_hepP2 g v0).vc) / (1 + g) = u3
    rw [hp2_vb, hp2_vc]
  have hp3_vc : (m170_hepP3 g v0).vc = u3 := hp3_vb

  have hu3_nn : (0 : F) ≤ u3 :=
    (hAvgBounds hamin_nn hamin_le_cmax (le_of_lt hcmax_pos) (le_refl cmax)).1
  have hu3_le_cmax : u3 ≤ cmax :=
    (hAvgBounds hamin_nn hamin_le_cmax (le_of_lt hcmax_pos) (le_refl cmax)).2
  have hcmin_le_u3 : cmin ≤ u3 := by
    have hnum : g * v0 ≤ amin + g * cmax := by
      have hgv : (0 : F) + g * v0 ≤ amin + g * cmax :=
        hyst_add_le_add hamin_nn (m170_mul_le_mul_of_nonneg_left hv0_le_cmax (le_of_lt hg))
      rw [zero_add] at hgv
      exact hgv
    show (g * v0) / (1 + g) ≤ (amin + g * cmax) / (1 + g)
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact m170_mul_le_mul_of_nonneg_right hnum (le_of_lt (inv_pos h1gPos))
  have hu3_le_bmax : u3 ≤ bmax := by
    apply m170_div_le_of_le_mul h1gPos
    -- Compare `(amin + g * cmax) * 2 ≤ ((1 + g) * bmax) * 2`!
    have h2L : (amin + g * cmax) * 2 = (cmax + g * cmax) + g * cmax := by
      rw [add_mul amin (g * cmax) 2, div_mul_cancel cmax two_ne_zero]
      rw [mul_comm (g * cmax) 2, m170_two_mul (g * cmax), ← add_assoc cmax (g * cmax) (g * cmax)]
    have h2R : ((1 + g) * bmax) * 2 = (cmax + g * cmax) + g := by
      calc
        ((1 + g) * ((1 + cmin) / 2)) * 2
          = (1 + g) * (((1 + cmin) / 2) * 2) := mul_assoc (1 + g) _ 2
        _ = (1 + g) * (1 + cmin) := by rw [div_mul_cancel _ two_ne_zero]
        _ = (1 + g) + g * v0 := by rw [mul_add (1 + g) 1 cmin, mul_one, h1g_cmin]
        _ = (1 + g * v0) + g := by
            rw [add_assoc 1 g (g * v0), add_comm g (g * v0), ← add_assoc 1 (g * v0) g]
        _ = (cmax + g * cmax) + g := by
            rw [← h1g_cmax, add_mul 1 g cmax, one_mul]
    have hgc_le_g : g * cmax ≤ g := by
      have h1 := m170_mul_le_mul_of_nonneg_left hcmax_le_1 (le_of_lt hg)
      rw [mul_one] at h1
      exact h1
    have hMul2 : (amin + g * cmax) * 2 ≤ ((1 + g) * bmax) * 2 := by
      rw [h2L, h2R]
      exact hyst_add_le_add (le_refl _) hgc_le_g
    have hHalf := m170_mul_le_mul_of_nonneg_right hMul2 (le_of_lt (inv_pos two_pos))
    rw [← div_eq_mul_inv _ 2, ← div_eq_mul_inv _ 2,
        mul_div_cancel_right _ two_ne_zero, mul_div_cancel_right _ two_ne_zero] at hHalf
    exact hHalf

  let u6 := (bmax + g * cmin) / (1 + g)
  have hp6_va : (m170_hepP6 g v0).va = u6 := by
    show ((m170_hepP5 g v0).va + g * (m170_hepP5 g v0).vc) / (1 + g) = u6
    rw [hp5_va, hp5_vc]
  have hp6_vb : (m170_hepP6 g v0).vb = bmax := hp5_vb
  have hp6_vc : (m170_hepP6 g v0).vc = u6 := hp6_va

  have hcmin_le_u6 : cmin ≤ u6 :=
    (hAvgBounds hcmin_le_bmax (le_refl bmax) (le_refl cmin) hcmin_le_bmax).1
  have hu6_le_bmax : u6 ≤ bmax :=
    (hAvgBounds hcmin_le_bmax (le_refl bmax) (le_refl cmin) hcmin_le_bmax).2
  have hu6_le_1 : u6 ≤ 1 := hyst_le_trans hu6_le_bmax hbmax_le_1
  have hu6_le_cmax : u6 ≤ cmax := by
    have hnum : bmax + g * cmin ≤ 1 + g * v0 :=
      hyst_add_le_add hbmax_le_1 (m170_mul_le_mul_of_nonneg_left hcmin_le_v0 (le_of_lt hg))
    show (bmax + g * cmin) / (1 + g) ≤ (1 + g * v0) / (1 + g)
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact m170_mul_le_mul_of_nonneg_right hnum (le_of_lt (inv_pos h1gPos))
  have hamin_le_u6 : amin ≤ u6 := by
    apply m170_le_div_of_mul_le h1gPos
    have h2L : ((1 + g) * amin) * 2 = (1 + cmin) + g * cmin := by
      calc
        ((1 + g) * (cmax / 2)) * 2
          = (1 + g) * ((cmax / 2) * 2) := mul_assoc (1 + g) _ 2
        _ = 1 + g * v0 := by rw [div_mul_cancel cmax two_ne_zero, h1g_cmax]
        _ = 1 + (1 + g) * cmin := by rw [h1g_cmin]
        _ = (1 + cmin) + g * cmin := by rw [add_mul 1 g cmin, one_mul, add_assoc 1 cmin (g * cmin)]
    have h2R : (bmax + g * cmin) * 2 = ((1 + cmin) + g * cmin) + g * cmin := by
      rw [add_mul bmax (g * cmin) 2, div_mul_cancel (1 + cmin) two_ne_zero]
      rw [mul_comm (g * cmin) 2, m170_two_mul (g * cmin), ← add_assoc (1 + cmin) (g * cmin) (g * cmin)]
    have hgc_nn : (0 : F) ≤ g * cmin := mul_nonneg (le_of_lt hg) hcmin_nn
    have hMul2 : ((1 + g) * amin) * 2 ≤ (bmax + g * cmin) * 2 := by
      rw [h2L, h2R]
      have h0 : ((1 + cmin) + g * cmin) + 0 ≤ ((1 + cmin) + g * cmin) + g * cmin :=
        hyst_add_le_add (le_refl _) hgc_nn
      rw [add_zero] at h0
      exact h0
    have hHalf := m170_mul_le_mul_of_nonneg_right hMul2 (le_of_lt (inv_pos two_pos))
    rw [← div_eq_mul_inv _ 2, ← div_eq_mul_inv _ 2,
        mul_div_cancel_right _ two_ne_zero, mul_div_cancel_right _ two_ne_zero] at hHalf
    exact hHalf

  -- Assemble `InSlab` for all 7 vertices!
  have hS0 : m170_InSlab g v0 (m170_hepP0 v0) := by
    unfold m170_InSlab
    rw [hp2_va, hp5_vb, hp4_vc, hp1_vc]
    exact ⟨hQ0, hamin_le_1, le_refl 1, le_refl 0, hbmax_nn, hcmin_le_v0, hv0_le_cmax⟩
  have hS1 : m170_InSlab g v0 (m170_hepP1 g v0) := by
    unfold m170_InSlab
    rw [hp2_va, hp5_vb, hp4_vc, hp1_vc, hp1_va, hp1_vb]
    exact ⟨hQ1, hamin_le_cmax, hcmax_le_1, le_refl 0, hbmax_nn, hcmin_le_cmax, le_refl cmax⟩
  have hS2 : m170_InSlab g v0 (m170_hepP2 g v0) := by
    unfold m170_InSlab
    rw [hp2_va, hp5_vb, hp4_vc, hp1_vc, hp2_vb, hp2_vc]
    exact ⟨hQ2, le_refl amin, hamin_le_1, hamin_nn, hamin_le_bmax, hcmin_le_cmax, le_refl cmax⟩
  have hS3 : m170_InSlab g v0 (m170_hepP3 g v0) := by
    unfold m170_InSlab
    rw [hp2_va, hp5_vb, hp4_vc, hp1_vc, hp3_va, hp3_vb, hp3_vc]
    exact ⟨hQ3, le_refl amin, hamin_le_1, hu3_nn, hu3_le_bmax, hcmin_le_u3, hu3_le_cmax⟩
  have hS4 : m170_InSlab g v0 (m170_hepP4 g v0) := by
    unfold m170_InSlab
    rw [hp2_va, hp5_vb, hp4_vc, hp1_vc, hp4_va, hp4_vb]
    exact ⟨hQ4, hamin_le_1, le_refl 1, hcmin_nn, hcmin_le_bmax, le_refl cmin, hcmin_le_cmax⟩
  have hS5 : m170_InSlab g v0 (m170_hepP5 g v0) := by
    unfold m170_InSlab
    rw [hp2_va, hp5_vb, hp4_vc, hp1_vc, hp5_va, hp5_vc]
    exact ⟨hQ5, hamin_le_bmax, hbmax_le_1, hbmax_nn, le_refl bmax, le_refl cmin, hcmin_le_cmax⟩
  have hS6 : m170_InSlab g v0 (m170_hepP6 g v0) := by
    unfold m170_InSlab
    rw [hp2_va, hp5_vb, hp4_vc, hp1_vc, hp6_va, hp6_vb, hp6_vc]
    exact ⟨hQ6, hamin_le_u6, hu6_le_1, hbmax_nn, le_refl bmax, hcmin_le_u6, hu6_le_cmax⟩

  exact ⟨hS0, hS1, hS2, hS3, hS4, hS5, hS6⟩

private theorem m170_heptagon_subset_slab {F : Type u} [OrderedField F]
    (g v0 : F) (hg : (0 : F) < g) (hv0_lo : (0 : F) ≤ v0) (hv0_hi : v0 ≤ 1)
    {s : m170_ThreeCapState F} (hH : m170_InHeptagon g v0 s) :
    m170_InSlab g v0 s := by
  have hV := m170_vertices_in_slab g v0 hg hv0_lo hv0_hi
  rcases hH with ⟨w0, w1, w2, w3, w4, w5, w6, hw0, hw1, hw2, hw3, hw4, hw5, hw6, hsum, hs⟩
  rw [hs]
  unfold m170_InSlab
  -- Charge of baryComb7:
  have hQ : m170_totalCharge3 g (m170_baryComb7 w0 w1 w2 w3 w4 w5 w6
      (m170_hepP0 v0) (m170_hepP1 g v0) (m170_hepP2 g v0) (m170_hepP3 g v0)
      (m170_hepP4 g v0) (m170_hepP5 g v0) (m170_hepP6 g v0)) = 1 + g * v0 := by
    -- Each `w_k * va_k + w_k * vb_k + g * (w_k * vc_k) = w_k * (1 + g * v0)`
    have hTerm : ∀ (w : F) (p : m170_ThreeCapState F),
        m170_totalCharge3 g p = 1 + g * v0 →
        (w * p.va + w * p.vb) + g * (w * p.vc) = w * (1 + g * v0) := by
      intro w p hp
      rw [← mul_add w p.va p.vb, ← mul_assoc g w p.vc, mul_comm g w, mul_assoc w g p.vc]
      rw [← mul_add w (p.va + p.vb) (g * p.vc)]
      unfold m170_totalCharge3 at hp
      rw [hp]
    -- Fold 7-term charge sum by pairwise grouping:
    have hDist : ∀ (a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 c0 c1 c2 c3 c4 c5 c6 : F),
        (((((((a0 + a1) + a2) + a3) + a4) + a5) + a6) +
         ((((((b0 + b1) + b2) + b3) + b4) + b5) + b6)) +
        g * ((((((c0 + c1) + c2) + c3) + c4) + c5) + c6) =
        (((((((a0 + b0) + g * c0) + ((a1 + b1) + g * c1)) + ((a2 + b2) + g * c2)) +
           ((a3 + b3) + g * c3)) + ((a4 + b4) + g * c4)) + ((a5 + b5) + g * c5)) +
         ((a6 + b6) + g * c6) := by
      intro a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 c0 c1 c2 c3 c4 c5 c6
      rw [mul_add g _ c6, mul_add g _ c5, mul_add g _ c4, mul_add g _ c3, mul_add g _ c2, mul_add g _ c1]
      rw [add_add_add_comm (((((a0 + a1) + a2) + a3) + a4) + a5) a6 (((((b0 + b1) + b2) + b3) + b4) + b5) b6]
      rw [add_add_add_comm _ (a6 + b6) _ (g * c6)]
      rw [add_add_add_comm ((((a0 + a1) + a2) + a3) + a4) a5 ((((b0 + b1) + b2) + b3) + b4) b5]
      rw [add_add_add_comm _ (a5 + b5) _ (g * c5)]
      rw [add_add_add_comm (((a0 + a1) + a2) + a3) a4 (((b0 + b1) + b2) + b3) b4]
      rw [add_add_add_comm _ (a4 + b4) _ (g * c4)]
      rw [add_add_add_comm ((a0 + a1) + a2) a3 ((b0 + b1) + b2) b3]
      rw [add_add_add_comm _ (a3 + b3) _ (g * c3)]
      rw [add_add_add_comm (a0 + a1) a2 (b0 + b1) b2]
      rw [add_add_add_comm _ (a2 + b2) _ (g * c2)]
      rw [add_add_add_comm a0 a1 b0 b1]
      rw [add_add_add_comm (a0 + b0) (a1 + b1) (g * c0) (g * c1)]
    unfold m170_totalCharge3 m170_baryComb7
    dsimp only
    rw [hDist]
    rw [hTerm w0 _ hV.1.1, hTerm w1 _ hV.2.1.1, hTerm w2 _ hV.2.2.1.1, hTerm w3 _ hV.2.2.2.1.1,
        hTerm w4 _ hV.2.2.2.2.1.1, hTerm w5 _ hV.2.2.2.2.2.1.1, hTerm w6 _ hV.2.2.2.2.2.2.1]
    rw [← add_mul, ← add_mul, ← add_mul, ← add_mul, ← add_mul, ← add_mul, hsum, one_mul]

  refine ⟨hQ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact m170_bary7_le_linear hw0 hw1 hw2 hw3 hw4 hw5 hw6 hsum
      hV.1.2.1 hV.2.1.2.1 hV.2.2.1.2.1 hV.2.2.2.1.2.1 hV.2.2.2.2.1.2.1 hV.2.2.2.2.2.1.2.1 hV.2.2.2.2.2.2.2.1
  · exact m170_bary7_linear_le hw0 hw1 hw2 hw3 hw4 hw5 hw6 hsum
      hV.1.2.2.1 hV.2.1.2.2.1 hV.2.2.1.2.2.1 hV.2.2.2.1.2.2.1 hV.2.2.2.2.1.2.2.1 hV.2.2.2.2.2.1.2.2.1 hV.2.2.2.2.2.2.2.2.1
  · exact m170_bary7_le_linear hw0 hw1 hw2 hw3 hw4 hw5 hw6 hsum
      hV.1.2.2.2.1 hV.2.1.2.2.2.1 hV.2.2.1.2.2.2.1 hV.2.2.2.1.2.2.2.1 hV.2.2.2.2.1.2.2.2.1 hV.2.2.2.2.2.1.2.2.2.1 hV.2.2.2.2.2.2.2.2.2.1
  · exact m170_bary7_linear_le hw0 hw1 hw2 hw3 hw4 hw5 hw6 hsum
      hV.1.2.2.2.2.1 hV.2.1.2.2.2.2.1 hV.2.2.1.2.2.2.2.1 hV.2.2.2.1.2.2.2.2.1 hV.2.2.2.2.1.2.2.2.2.1 hV.2.2.2.2.2.1.2.2.2.2.1 hV.2.2.2.2.2.2.2.2.2.2.1
  · exact m170_bary7_le_linear hw0 hw1 hw2 hw3 hw4 hw5 hw6 hsum
      hV.1.2.2.2.2.2.1 hV.2.1.2.2.2.2.2.1 hV.2.2.1.2.2.2.2.2.1 hV.2.2.2.1.2.2.2.2.2.1 hV.2.2.2.2.1.2.2.2.2.2.1 hV.2.2.2.2.2.1.2.2.2.2.2.1 hV.2.2.2.2.2.2.2.2.2.2.2.1
  · exact m170_bary7_linear_le hw0 hw1 hw2 hw3 hw4 hw5 hw6 hsum
      hV.1.2.2.2.2.2.2 hV.2.1.2.2.2.2.2.2 hV.2.2.1.2.2.2.2.2.2 hV.2.2.2.1.2.2.2.2.2.2 hV.2.2.2.2.1.2.2.2.2.2.2 hV.2.2.2.2.2.1.2.2.2.2.2.2 hV.2.2.2.2.2.2.2.2.2.2.2.2

/-- Slab-to-Chord Collapse Lemma: every state `s ∈ InSlab g v0` maps onto the target 2-vertex
    chord (`[p2, p5]` for `.ab`, `[p1, p6]` for `.ac` and `.abc`, `[p3, p4]` for `.bc`) with
    explicit convex weight `w ∈ [0, 1]`, and hence lands inside `InHeptagon g v0`! -/
private theorem m170_slab_step_to_chord {F : Type u} [OrderedField F]
    (g v0 : F) (hg : (0 : F) < g) (hv0_lo : (0 : F) ≤ v0) (hv0_hi : v0 ≤ 1)
    {s : m170_ThreeCapState F} (hS : m170_InSlab g v0 s) :
    (∃ w : F, (0 : F) ≤ w ∧ w ≤ 1 ∧
      m170_stepPar g .ab s = m170_segComb3 w (m170_hepP2 g v0) (m170_hepP5 g v0)) ∧
    (∃ w : F, (0 : F) ≤ w ∧ w ≤ 1 ∧
      m170_stepPar g .ac s = m170_segComb3 w (m170_hepP1 g v0) (m170_hepP6 g v0)) ∧
    (∃ w : F, (0 : F) ≤ w ∧ w ≤ 1 ∧
      m170_stepPar g .bc s = m170_segComb3 w (m170_hepP3 g v0) (m170_hepP4 g v0)) ∧
    (∃ w : F, (0 : F) ≤ w ∧ w ≤ 1 ∧
      m170_stepPar g .abc s = m170_segComb3 w (m170_hepP1 g v0) (m170_hepP6 g v0)) ∧
    (∀ op : m170_ParOp, m170_InHeptagon g v0 (m170_stepPar g op s)) := by
  have h1gPos : (0 : F) < 1 + g := add_pos OrderedField.zero_lt_one hg
  have h1gNe  : (1 : F) + g ≠ 0 := ne_of_gt h1gPos
  have h2gPos : (0 : F) < 2 + g := add_pos two_pos hg
  have hV := m170_vertices_in_slab g v0 hg hv0_lo hv0_hi
  have hStepQ := fun (op : m170_ParOp) (x : m170_ThreeCapState F) =>
    (m170_step_charge_conservation_and_joule_sos g hg x).1 op

  -- 1. `.ab` -> chord `[p2, p5]` with `w = (1 + g) * s.vc - g * v0`
  have hAB : ∃ w : F, (0 : F) ≤ w ∧ w ≤ 1 ∧
      m170_stepPar g .ab s = m170_segComb3 w (m170_hepP2 g v0) (m170_hepP5 g v0) := by
    let w := (1 + g) * s.vc - g * v0
    have hp4_vc : (m170_hepP4 g v0).vc = (g * v0) / (1 + g) := by
      show (0 + g * v0) / (1 + g) = (g * v0) / (1 + g)
      rw [zero_add]
    have hp1_vc : (m170_hepP1 g v0).vc = (1 + g * v0) / (1 + g) := rfl
    have hvc_lo := hS.2.2.2.2.2.1
    have hvc_hi := hS.2.2.2.2.2.2
    rw [hp4_vc] at hvc_lo
    rw [hp1_vc] at hvc_hi
    have hw_lo : (0 : F) ≤ w := by
      have hm := m170_mul_le_mul_of_nonneg_left hvc_lo (le_of_lt h1gPos)
      rw [mul_div_cancel_left (g * v0) h1gNe] at hm
      exact hyst_sub_nonneg_iff.mpr hm
    have hw_hi : w ≤ 1 := by
      have hm := m170_mul_le_mul_of_nonneg_left hvc_hi (le_of_lt h1gPos)
      rw [mul_div_cancel_left (1 + g * v0) h1gNe] at hm
      apply hyst_sub_nonneg_iff.mp
      have hsub : (1 : F) - ((1 + g) * s.vc - g * v0) = (1 + g * v0) - (1 + g) * s.vc := by
        rw [sub_eq_add_neg 1 _, neg_sub, sub_eq_add_neg (g * v0) _,
            ← add_assoc 1 (g * v0) (-((1 + g) * s.vc)), ← sub_eq_add_neg]
      rw [hsub]
      exact hyst_sub_nonneg_iff.mpr hm
    have hEq : m170_stepPar g .ab s = m170_segComb3 w (m170_hepP2 g v0) (m170_hepP5 g v0) := by
      apply m170_eq_of_va_eq_vb_charge_vc g
      · rfl
      · unfold m170_segComb3
        have hp2_eq : (m170_hepP2 g v0).va = (m170_hepP2 g v0).vb := rfl
        have hp5_eq : (m170_hepP5 g v0).va = (m170_hepP5 g v0).vb := rfl
        show w * (m170_hepP2 g v0).va + (1 - w) * (m170_hepP5 g v0).va =
             w * (m170_hepP2 g v0).vb + (1 - w) * (m170_hepP5 g v0).vb
        rw [hp2_eq, hp5_eq]
      · rw [(hStepQ .ab s).trans hS.1]
        exact (m170_segComb3_charge g w (1 + g * v0) hV.2.2.1.1 hV.2.2.2.2.2.1.1).symm
      · show s.vc = w * ((1 + g * v0) / (1 + g)) + (1 - w) * ((0 + g * v0) / (1 + g))
        rw [zero_add, m170_mul_div_assoc w (1 + g * v0) (1 + g),
            m170_mul_div_assoc (1 - w) (g * v0) (1 + g), m170_div_add_div_same]
        apply Eq.symm
        apply m170_div_eq_of_mul_eq h1gNe
        rw [mul_add w 1 (g * v0), mul_one, sub_mul 1 w (g * v0), one_mul]
        rw [add_assoc w (w * (g * v0)) (g * v0 - w * (g * v0))]
        rw [add_comm (w * (g * v0)) (g * v0 - w * (g * v0)), sub_add_cancel (g * v0) (w * (g * v0))]
        exact (sub_add_cancel ((1 + g) * s.vc) (g * v0)).symm
    exact ⟨w, hw_lo, hw_hi, hEq⟩

  -- 2. `.ac` -> chord `[p1, p6]` with `w = 1 - s.vb / p6.vb`
  have hp6_vb_eq : (m170_hepP6 g v0).vb = (m170_hepP5 g v0).vb := rfl
  have hp5_vb_pos : (0 : F) < (m170_hepP5 g v0).vb := by
    show (0 : F) < (1 + ((0 + g * v0) / (1 + g))) / 2
    rw [zero_add]
    exact div_pos (add_pos_of_pos_of_nonneg OrderedField.zero_lt_one
      (m170_div_nonneg (mul_nonneg (le_of_lt hg) hv0_lo) h1gPos)) two_pos
  have hp6_vb_pos : (0 : F) < (m170_hepP6 g v0).vb := by
    rw [hp6_vb_eq]
    exact hp5_vb_pos
  have hp6_vb_ne : (m170_hepP6 g v0).vb ≠ 0 := ne_of_gt hp6_vb_pos

  have hAC_of_vb : ∀ {t : m170_ThreeCapState F},
      t.va = t.vc → m170_totalCharge3 g t = 1 + g * v0 →
      (0 : F) ≤ t.vb → t.vb ≤ (m170_hepP5 g v0).vb →
      ∃ w : F, (0 : F) ≤ w ∧ w ≤ 1 ∧
        t = m170_segComb3 w (m170_hepP1 g v0) (m170_hepP6 g v0) := by
    intro t ht_ac ht_Q htb_lo htb_hi
    rw [← hp6_vb_eq] at htb_hi
    let theta := t.vb / (m170_hepP6 g v0).vb
    let w := 1 - theta
    have hth_lo : (0 : F) ≤ theta := m170_div_nonneg htb_lo hp6_vb_pos
    have hth_hi : theta ≤ 1 := by
      apply m170_div_le_of_le_mul hp6_vb_pos
      rw [mul_one]
      exact htb_hi
    have hw_lo : (0 : F) ≤ w := hyst_sub_nonneg_iff.mpr hth_hi
    have hw_hi : w ≤ 1 := by
      apply hyst_sub_nonneg_iff.mp
      have h1w : (1 : F) - (1 - theta) = theta := by
        rw [sub_eq_add_neg 1 (1 - theta), neg_sub, add_comm 1 _, sub_add_cancel]
      rw [h1w]
      exact hth_lo
    have h1subw : 1 - w = theta := by
      show (1 : F) - (1 - theta) = theta
      rw [sub_eq_add_neg 1 (1 - theta), neg_sub, add_comm 1 _, sub_add_cancel]
    have hEq : t = m170_segComb3 w (m170_hepP1 g v0) (m170_hepP6 g v0) := by
      apply m170_eq_of_va_eq_vc_charge_vb g hg ht_ac
      · unfold m170_segComb3
        have hp1_eq : (m170_hepP1 g v0).va = (m170_hepP1 g v0).vc := rfl
        have hp6_eq : (m170_hepP6 g v0).va = (m170_hepP6 g v0).vc := rfl
        show w * (m170_hepP1 g v0).va + (1 - w) * (m170_hepP6 g v0).va =
             w * (m170_hepP1 g v0).vc + (1 - w) * (m170_hepP6 g v0).vc
        rw [hp1_eq, hp6_eq]
      · rw [ht_Q]
        exact (m170_segComb3_charge g w (1 + g * v0) hV.2.1.1 hV.2.2.2.2.2.2.1).symm
      · show t.vb = w * 0 + (1 - w) * (m170_hepP6 g v0).vb
        rw [mul_zero, zero_add, h1subw]
        exact (div_mul_cancel t.vb hp6_vb_ne).symm
    exact ⟨w, hw_lo, hw_hi, hEq⟩

  have hAC : ∃ w : F, (0 : F) ≤ w ∧ w ≤ 1 ∧
      m170_stepPar g .ac s = m170_segComb3 w (m170_hepP1 g v0) (m170_hepP6 g v0) :=
    hAC_of_vb rfl ((hStepQ .ac s).trans hS.1) hS.2.2.2.1 hS.2.2.2.2.1

  -- 3. `.bc` -> chord `[p3, p4]` with `w = (1 - s.va) / (1 - p3.va)`
  have hBC : ∃ w : F, (0 : F) ≤ w ∧ w ≤ 1 ∧
      m170_stepPar g .bc s = m170_segComb3 w (m170_hepP3 g v0) (m170_hepP4 g v0) := by
    have hp3_va_eq : (m170_hepP3 g v0).va = (m170_hepP2 g v0).va := rfl
    have hp2_va_lt1 : (m170_hepP2 g v0).va < 1 := by
      have hcmax_le1 : (m170_hepP1 g v0).vc ≤ 1 := hV.2.1.2.2.1
      have hcmax_pos : (0 : F) < (m170_hepP1 g v0).vc :=
        div_pos (add_pos_of_pos_of_nonneg OrderedField.zero_lt_one
          (mul_nonneg (le_of_lt hg) hv0_lo)) h1gPos
      have hp2_val : (m170_hepP2 g v0).va = (m170_hepP1 g v0).vc / 2 := by
        show ((m170_hepP1 g v0).vc + 0) / 2 = (m170_hepP1 g v0).vc / 2
        rw [add_zero]
      rw [hp2_val]
      apply m170_div_lt_of_lt_mul two_pos
      rw [mul_one]
      have hlt2 : (m170_hepP1 g v0).vc < (m170_hepP1 g v0).vc + (m170_hepP1 g v0).vc := by
        have h0 := OrderedField.add_lt_add_left hcmax_pos (m170_hepP1 g v0).vc
        rw [add_zero] at h0
        exact h0
      have hle2 : (m170_hepP1 g v0).vc + (m170_hepP1 g v0).vc ≤ 2 := by
        have h2 : (1 : F) + 1 = 2 := rfl
        rw [← h2]
        exact hyst_add_le_add hcmax_le1 hcmax_le1
      cases (le_iff_lt_or_eq _ 2).mp hle2 with
      | inl hlt => exact OrderedField.lt_trans hlt2 hlt
      | inr heq =>
        rw [← heq]
        exact hlt2
    have hDenPos : (0 : F) < 1 - (m170_hepP3 g v0).va := by
      rw [hp3_va_eq]
      exact sub_pos_of_lt hp2_va_lt1
    have hDenNe : (1 : F) - (m170_hepP3 g v0).va ≠ 0 := ne_of_gt hDenPos
    let w := (1 - s.va) / (1 - (m170_hepP3 g v0).va)
    have hw_lo : (0 : F) ≤ w :=
      m170_div_nonneg (hyst_sub_nonneg_iff.mpr hS.2.2.1) hDenPos
    have hw_hi : w ≤ 1 := by
      apply m170_div_le_of_le_mul hDenPos
      rw [mul_one, hp3_va_eq]
      apply hyst_sub_nonneg_iff.mp
      have hsub2 : (1 - (m170_hepP2 g v0).va) - (1 - s.va) = s.va - (m170_hepP2 g v0).va := by
        rw [sub_eq_add_neg 1 (m170_hepP2 g v0).va, sub_eq_add_neg 1 s.va]
        rw [m170_cancel_add_left_sub 1 (-(m170_hepP2 g v0).va) (-s.va)]
        rw [sub_eq_add_neg (-(m170_hepP2 g v0).va) (-s.va), neg_neg,
            add_comm (-(m170_hepP2 g v0).va) s.va, ← sub_eq_add_neg]
      rw [hsub2]
      exact hyst_sub_nonneg_iff.mpr hS.2.1
    have hEq : m170_stepPar g .bc s = m170_segComb3 w (m170_hepP3 g v0) (m170_hepP4 g v0) := by
      apply m170_eq_of_vb_eq_vc_charge_va g hg rfl
      · unfold m170_segComb3
        have hp3_eq : (m170_hepP3 g v0).vb = (m170_hepP3 g v0).vc := rfl
        have hp4_eq : (m170_hepP4 g v0).vb = (m170_hepP4 g v0).vc := rfl
        show w * (m170_hepP3 g v0).vb + (1 - w) * (m170_hepP4 g v0).vb =
             w * (m170_hepP3 g v0).vc + (1 - w) * (m170_hepP4 g v0).vc
        rw [hp3_eq, hp4_eq]
      · rw [(hStepQ .bc s).trans hS.1]
        exact (m170_segComb3_charge g w (1 + g * v0) hV.2.2.2.1.1 hV.2.2.2.2.1.1).symm
      · show s.va = w * (m170_hepP3 g v0).va + (1 - w) * 1
        rw [mul_one, sub_eq_add_neg 1 w, add_comm 1 (-w), ← add_assoc (w * (m170_hepP3 g v0).va) (-w) 1]
        have hFactor : w * (m170_hepP3 g v0).va + (-w) = -(w * (1 - (m170_hepP3 g v0).va)) := by
          rw [mul_sub w 1 _, mul_one, neg_sub, sub_eq_add_neg]
        rw [hFactor, div_mul_cancel (1 - s.va) hDenNe, neg_sub]
        rw [sub_add_cancel s.va 1]
    exact ⟨w, hw_lo, hw_hi, hEq⟩

  -- 4. `.abc` -> chord `[p1, p6]` via `hAC_of_vb`!
  have hABC : ∃ w : F, (0 : F) ≤ w ∧ w ≤ 1 ∧
      m170_stepPar g .abc s = m170_segComb3 w (m170_hepP1 g v0) (m170_hepP6 g v0) := by
    let veq := ((s.va + s.vb) + g * s.vc) / (2 + g)
    have hveq_val : veq = (1 + g * v0) / (2 + g) := by
      show (m170_totalCharge3 g s) / (2 + g) = (1 + g * v0) / (2 + g)
      rw [hS.1]
    have hveq_lo : (0 : F) ≤ veq := by
      rw [hveq_val]
      exact m170_div_nonneg (le_of_lt (add_pos_of_pos_of_nonneg OrderedField.zero_lt_one
        (mul_nonneg (le_of_lt hg) hv0_lo))) h2gPos
    have hveq_hi : veq ≤ (m170_hepP5 g v0).vb := by
      rw [hveq_val]
      show (1 + g * v0) / (2 + g) ≤ (1 + ((0 + g * v0) / (1 + g))) / 2
      rw [zero_add]
      apply m170_div_le_of_le_mul h2gPos
      -- Compare `(1 + g * v0) * 2 ≤ (2 + g) * (1 + (g * v0) / (1 + g))`
      -- Multiply both by `(1 + g) > 0`!
      have hMul : ((1 + g * v0) * 2) * (1 + g) ≤
          ((2 + g) * (1 + (g * v0) / (1 + g))) * (1 + g) := by
        have hR : ((2 + g) * (1 + (g * v0) / (1 + g))) * (1 + g) =
            (2 + g) * ((1 + g) + g * v0) := by
          rw [mul_assoc (2 + g) _ (1 + g), add_mul 1 _ (1 + g), one_mul, div_mul_cancel _ h1gNe]
        have hR2 : (2 + g) * ((1 + g) + g * v0) =
            ((1 + g * v0) * 2) * (1 + g) + g * (1 + g * (1 - v0)) := by
          -- `(2 + g) * ((1 + g * v0) + g)`:
          have hSwap : (1 + g) + g * v0 = (1 + g * v0) + g := by
            rw [add_assoc 1 g (g * v0), add_comm g (g * v0), ← add_assoc 1 (g * v0) g]
          rw [hSwap, mul_add (2 + g) (1 + g * v0) g]
          -- `(2 + g) * (1 + g * v0) + (2 + g) * g` vs `(2 + 2g)*(1 + g * v0) + g + g^2 - g^2*v0`
          -- Notice `2 * (1 + g) = (2 + g) + g`!
          have h21g : ((1 + g * v0) * 2) * (1 + g) =
              (2 + g) * (1 + g * v0) + g * (1 + g * v0) := by
            rw [mul_assoc (1 + g * v0) 2 (1 + g), mul_comm (1 + g * v0) (2 * (1 + g))]
            have hSplit2 : 2 * (1 + g) = (2 + g) + g := by
              rw [mul_add 2 1 g, mul_one, m170_two_mul g, add_assoc 2 g g]
            rw [hSplit2, add_mul (2 + g) g (1 + g * v0)]
          rw [h21g, add_assoc ((2 + g) * (1 + g * v0)) (g * (1 + g * v0)) _]
          have hTail : g * (1 + g * v0) + g * (1 + g * (1 - v0)) = (2 + g) * g := by
            rw [← mul_add g (1 + g * v0) (1 + g * (1 - v0))]
            rw [mul_sub g 1 v0, mul_one]
            rw [add_add_add_comm 1 (g * v0) 1 (g - g * v0)]
            have h11 : (1 : F) + 1 = 2 := rfl
            rw [h11, add_comm (g * v0) (g - g * v0), sub_add_cancel g (g * v0), mul_comm g (2 + g)]
          rw [hTail]
        rw [hR, hR2]
        have hExtra : (0 : F) ≤ g * (1 + g * (1 - v0)) :=
          mul_nonneg (le_of_lt hg) (le_of_lt (add_pos_of_pos_of_nonneg OrderedField.zero_lt_one
            (mul_nonneg (le_of_lt hg) (hyst_sub_nonneg_iff.mpr hv0_hi))))
        have h0 : ((1 + g * v0) * 2) * (1 + g) + 0 ≤
            ((1 + g * v0) * 2) * (1 + g) + g * (1 + g * (1 - v0)) :=
          hyst_add_le_add (le_refl _) hExtra
        rw [add_zero] at h0
        exact h0
      have hDiv := m170_mul_le_mul_of_nonneg_right hMul (le_of_lt (inv_pos h1gPos))
      rw [← div_eq_mul_inv _ (1 + g), ← div_eq_mul_inv _ (1 + g),
          mul_div_cancel_right _ h1gNe, mul_div_cancel_right _ h1gNe] at hDiv
      have hDiv2 := m170_mul_le_mul_of_nonneg_right hDiv (le_of_lt (inv_pos two_pos))
      rw [← div_eq_mul_inv _ 2, ← div_eq_mul_inv _ 2, mul_div_cancel_right _ two_ne_zero] at hDiv2
      rw [← m170_mul_div_assoc (2 + g) (1 + (g * v0) / (1 + g)) 2] at hDiv2
      exact hDiv2
    exact hAC_of_vb rfl ((hStepQ .abc s).trans hS.1) hveq_lo hveq_hi

  -- Helper turning each of the 3 chords into `m170_InHeptagon g v0`
  have hSeg25 : ∀ {w : F}, (0 : F) ≤ w → w ≤ 1 →
      m170_InHeptagon g v0 (m170_segComb3 w (m170_hepP2 g v0) (m170_hepP5 g v0)) := by
    intro w hw0 hw1
    refine ⟨0, 0, w, 0, 0, 1 - w, 0, le_refl 0, le_refl 0, hw0, le_refl 0, le_refl 0,
      hyst_sub_nonneg_iff.mpr hw1, le_refl 0, ?_, ?_⟩
    · rw [zero_add, zero_add, add_zero, add_zero, add_zero, add_comm w (1 - w), sub_add_cancel]
    · apply m170_state3_ext
      · show w * _ + (1 - w) * _ = (((((0 * _ + 0 * _) + w * _) + 0 * _) + 0 * _) + (1 - w) * _) + 0 * _
        rw [zero_mul, zero_mul, zero_mul, zero_mul, zero_mul, zero_add, zero_add, add_zero, add_zero, add_zero]
      · show w * _ + (1 - w) * _ = (((((0 * _ + 0 * _) + w * _) + 0 * _) + 0 * _) + (1 - w) * _) + 0 * _
        rw [zero_mul, zero_mul, zero_mul, zero_mul, zero_mul, zero_add, zero_add, add_zero, add_zero, add_zero]
      · show w * _ + (1 - w) * _ = (((((0 * _ + 0 * _) + w * _) + 0 * _) + 0 * _) + (1 - w) * _) + 0 * _
        rw [zero_mul, zero_mul, zero_mul, zero_mul, zero_mul, zero_add, zero_add, add_zero, add_zero, add_zero]

  have hSeg16 : ∀ {w : F}, (0 : F) ≤ w → w ≤ 1 →
      m170_InHeptagon g v0 (m170_segComb3 w (m170_hepP1 g v0) (m170_hepP6 g v0)) := by
    intro w hw0 hw1
    refine ⟨0, w, 0, 0, 0, 0, 1 - w, le_refl 0, hw0, le_refl 0, le_refl 0, le_refl 0,
      le_refl 0, hyst_sub_nonneg_iff.mpr hw1, ?_, ?_⟩
    · rw [zero_add, add_zero, add_zero, add_zero, add_zero, add_comm w (1 - w), sub_add_cancel]
    · apply m170_state3_ext
      · show w * _ + (1 - w) * _ = (((((0 * _ + w * _) + 0 * _) + 0 * _) + 0 * _) + 0 * _) + (1 - w) * _
        rw [zero_mul, zero_mul, zero_mul, zero_mul, zero_mul, zero_add, add_zero, add_zero, add_zero, add_zero]
      · show w * _ + (1 - w) * _ = (((((0 * _ + w * _) + 0 * _) + 0 * _) + 0 * _) + 0 * _) + (1 - w) * _
        rw [zero_mul, zero_mul, zero_mul, zero_mul, zero_mul, zero_add, add_zero, add_zero, add_zero, add_zero]
      · show w * _ + (1 - w) * _ = (((((0 * _ + w * _) + 0 * _) + 0 * _) + 0 * _) + 0 * _) + (1 - w) * _
        rw [zero_mul, zero_mul, zero_mul, zero_mul, zero_mul, zero_add, add_zero, add_zero, add_zero, add_zero]

  have hSeg34 : ∀ {w : F}, (0 : F) ≤ w → w ≤ 1 →
      m170_InHeptagon g v0 (m170_segComb3 w (m170_hepP3 g v0) (m170_hepP4 g v0)) := by
    intro w hw0 hw1
    refine ⟨0, 0, 0, w, 1 - w, 0, 0, le_refl 0, le_refl 0, le_refl 0, hw0,
      hyst_sub_nonneg_iff.mpr hw1, le_refl 0, le_refl 0, ?_, ?_⟩
    · rw [zero_add, zero_add, zero_add, add_zero, add_zero, add_comm w (1 - w), sub_add_cancel]
    · apply m170_state3_ext
      · show w * _ + (1 - w) * _ = (((((0 * _ + 0 * _) + 0 * _) + w * _) + (1 - w) * _) + 0 * _) + 0 * _
        rw [zero_mul, zero_mul, zero_mul, zero_mul, zero_mul, zero_add, zero_add, zero_add, add_zero, add_zero]
      · show w * _ + (1 - w) * _ = (((((0 * _ + 0 * _) + 0 * _) + w * _) + (1 - w) * _) + 0 * _) + 0 * _
        rw [zero_mul, zero_mul, zero_mul, zero_mul, zero_mul, zero_add, zero_add, zero_add, add_zero, add_zero]
      · show w * _ + (1 - w) * _ = (((((0 * _ + 0 * _) + 0 * _) + w * _) + (1 - w) * _) + 0 * _) + 0 * _
        rw [zero_mul, zero_mul, zero_mul, zero_mul, zero_mul, zero_add, zero_add, zero_add, add_zero, add_zero]

  have hAllHep : ∀ op : m170_ParOp, m170_InHeptagon g v0 (m170_stepPar g op s) := by
    intro op
    cases op with
    | ab =>
      rcases hAB with ⟨w, hw0, hw1, heq⟩
      rw [heq]
      exact hSeg25 hw0 hw1
    | ac =>
      rcases hAC with ⟨w, hw0, hw1, heq⟩
      rw [heq]
      exact hSeg16 hw0 hw1
    | bc =>
      rcases hBC with ⟨w, hw0, hw1, heq⟩
      rw [heq]
      exact hSeg34 hw0 hw1
    | abc =>
      rcases hABC with ⟨w, hw0, hw1, heq⟩
      rw [heq]
      exact hSeg16 hw0 hw1

  exact ⟨hAB, hAC, hBC, hABC, hAllHep⟩

-- ============================================================================
-- THEOREM 5: 28-CHORD BARYCENTRIC COLLAPSE & 7-VERTEX REACHABILITY HEPTAGON
-- ============================================================================
/-- **Theorem 5 (`m170_heptagon_28_chord_barycentric_invariance`)**:
    For every `g > 0` and every initial catalyst voltage `v0 ∈ [0, 1]`, the 7-vertex convex
    polytope `ℋ(g, v0) = conv_F(p0, p1, p2, p3, p4, p5, p6)`:
    1. Contains the initial state `p0 = (1, 0, v0)`,
    2. Collapses every state `s ∈ ℋ(g, v0)` (and in particular all `4 × 7 = 28` vertex images
       `S_op(p_k)`) onto the three 2-vertex chords `[p2, p5]` (under `.ab`), `[p1, p6]`
       (under `.ac` and `.abc`), and `[p3, p4]` (under `.bc`) with explicit convex weights `w ∈ [0, 1]`,
    3. Is **strictly closed** under all four generators `stepPar g op`,
    4. Confines **every** reachable state `runPar g ops (1, 0, v0)` across **all** finite
       switching words `ops : List m170_ParOp`! -/
theorem m170_heptagon_28_chord_barycentric_invariance {F : Type u} [OrderedField F]
    (g v0 : F) (hg : (0 : F) < g) (hv0_lo : (0 : F) ≤ v0) (hv0_hi : v0 ≤ 1) :
    m170_InHeptagon g v0 (m170_hepP0 v0) ∧
    (∀ s : m170_ThreeCapState F, m170_InHeptagon g v0 s →
      (∃ w : F, (0 : F) ≤ w ∧ w ≤ 1 ∧
        m170_stepPar g .ab s = m170_segComb3 w (m170_hepP2 g v0) (m170_hepP5 g v0)) ∧
      (∃ w : F, (0 : F) ≤ w ∧ w ≤ 1 ∧
        m170_stepPar g .ac s = m170_segComb3 w (m170_hepP1 g v0) (m170_hepP6 g v0)) ∧
      (∃ w : F, (0 : F) ≤ w ∧ w ≤ 1 ∧
        m170_stepPar g .bc s = m170_segComb3 w (m170_hepP3 g v0) (m170_hepP4 g v0)) ∧
      (∃ w : F, (0 : F) ≤ w ∧ w ≤ 1 ∧
        m170_stepPar g .abc s = m170_segComb3 w (m170_hepP1 g v0) (m170_hepP6 g v0)) ∧
      (∀ op : m170_ParOp, m170_InHeptagon g v0 (m170_stepPar g op s))) ∧
    (∀ ops : List m170_ParOp, m170_InHeptagon g v0 (m170_runPar g ops (m170_hepP0 v0))) := by
  have hInit : m170_InHeptagon g v0 (m170_hepP0 v0) := by
    refine ⟨1, 0, 0, 0, 0, 0, 0, le_of_lt OrderedField.zero_lt_one,
      le_refl 0, le_refl 0, le_refl 0, le_refl 0, le_refl 0, le_refl 0, ?_, ?_⟩
    · rw [add_zero, add_zero, add_zero, add_zero, add_zero, add_zero]
    · apply m170_state3_ext
      · show (1 : F) = (((((1 * 1 + 0 * _) + 0 * _) + 0 * _) + 0 * _) + 0 * _) + 0 * _
        rw [one_mul, zero_mul, zero_mul, zero_mul, zero_mul, zero_mul, zero_mul,
            add_zero, add_zero, add_zero, add_zero, add_zero, add_zero]
      · show (0 : F) = (((((1 * 0 + 0 * _) + 0 * _) + 0 * _) + 0 * _) + 0 * _) + 0 * _
        rw [one_mul, zero_mul, zero_mul, zero_mul, zero_mul, zero_mul, zero_mul,
            add_zero, add_zero, add_zero, add_zero, add_zero, add_zero]
      · show v0 = (((((1 * v0 + 0 * _) + 0 * _) + 0 * _) + 0 * _) + 0 * _) + 0 * _
        rw [one_mul, zero_mul, zero_mul, zero_mul, zero_mul, zero_mul, zero_mul,
            add_zero, add_zero, add_zero, add_zero, add_zero, add_zero]

  have hStep : ∀ s : m170_ThreeCapState F, m170_InHeptagon g v0 s →
      (∃ w : F, (0 : F) ≤ w ∧ w ≤ 1 ∧
        m170_stepPar g .ab s = m170_segComb3 w (m170_hepP2 g v0) (m170_hepP5 g v0)) ∧
      (∃ w : F, (0 : F) ≤ w ∧ w ≤ 1 ∧
        m170_stepPar g .ac s = m170_segComb3 w (m170_hepP1 g v0) (m170_hepP6 g v0)) ∧
      (∃ w : F, (0 : F) ≤ w ∧ w ≤ 1 ∧
        m170_stepPar g .bc s = m170_segComb3 w (m170_hepP3 g v0) (m170_hepP4 g v0)) ∧
      (∃ w : F, (0 : F) ≤ w ∧ w ≤ 1 ∧
        m170_stepPar g .abc s = m170_segComb3 w (m170_hepP1 g v0) (m170_hepP6 g v0)) ∧
      (∀ op : m170_ParOp, m170_InHeptagon g v0 (m170_stepPar g op s)) :=
    fun _ hH => m170_slab_step_to_chord g v0 hg hv0_lo hv0_hi
      (m170_heptagon_subset_slab g v0 hg hv0_lo hv0_hi hH)

  have hWord : ∀ (ops : List m170_ParOp) (s : m170_ThreeCapState F),
      m170_InHeptagon g v0 s → m170_InHeptagon g v0 (m170_runPar g ops s) := by
    intro ops
    induction ops with
    | nil =>
      intro s hH
      exact hH
    | cons op rest ih =>
      intro s hH
      exact ih (m170_stepPar g op s) ((hStep s hH).2.2.2.2 op)

  exact ⟨hInit, hStep, fun ops => hWord ops (m170_hepP0 v0) hInit⟩

-- ============================================================================
-- THEOREM 6: UNIVERSAL ONE-CATALYST PARALLEL CEILING (1+2γ)/(2+3γ) < 2/3
-- ============================================================================

private theorem m170_strict_lt_v0_preserved {F : Type u} [OrderedField F]
    (g v0 : F) (hg : (0 : F) < g) :
    ∀ (ops : List m170_ParOp) (s : m170_ThreeCapState F),
      s.va < v0 → s.vb < v0 → s.vc < v0 →
        (m170_runPar g ops s).vc < v0 := by
  intro ops
  induction ops with
  | nil =>
    intro s _ _ hvc
    exact hvc
  | cons op rest ih =>
    intro s hva hvb hvc
    have h1g : (0 : F) < 1 + g := add_pos OrderedField.zero_lt_one hg
    have h2g : (0 : F) < 2 + g := add_pos two_pos hg
    have hAddLt : ∀ {a b c d : F}, a < b → c < d → a + c < b + d := by
      intro a b c d hab hcd
      have h1 : a + c < a + d := OrderedField.add_lt_add_left hcd a
      have h2 : d + a < d + b := OrderedField.add_lt_add_left hab d
      rw [add_comm d a, add_comm d b] at h2
      exact OrderedField.lt_trans h1 h2
    have hgvc : g * s.vc < g * v0 := mul_lt_mul_of_pos_left hvc hg
    cases op with
    | ab =>
      have hm : (s.va + s.vb) / 2 < v0 := by
        apply m170_div_lt_of_lt_mul two_pos
        rw [m170_two_mul v0]
        exact hAddLt hva hvb
      exact ih (m170_stepPar g .ab s) hm hm hvc
    | ac =>
      have hu : (s.va + g * s.vc) / (1 + g) < v0 := by
        apply m170_div_lt_of_lt_mul h1g
        rw [add_mul 1 g v0, one_mul]
        exact hAddLt hva hgvc
      exact ih (m170_stepPar g .ac s) hu hvb hu
    | bc =>
      have hu : (s.vb + g * s.vc) / (1 + g) < v0 := by
        apply m170_div_lt_of_lt_mul h1g
        rw [add_mul 1 g v0, one_mul]
        exact hAddLt hvb hgvc
      exact ih (m170_stepPar g .bc s) hva hu hu
    | abc =>
      have hu : ((s.va + s.vb) + g * s.vc) / (2 + g) < v0 := by
        apply m170_div_lt_of_lt_mul h2g
        rw [add_mul 2 g v0, m170_two_mul v0]
        exact hAddLt (hAddLt hva hvb) hgvc
      exact ih (m170_stepPar g .abc s) hu hu hu

private theorem m170_strict_gt_v0_preserved {F : Type u} [OrderedField F]
    (g v0 : F) (hg : (0 : F) < g) :
    ∀ (ops : List m170_ParOp) (s : m170_ThreeCapState F),
      v0 < s.va → v0 < s.vb → v0 < s.vc →
        v0 < (m170_runPar g ops s).vc := by
  intro ops
  induction ops with
  | nil =>
    intro s _ _ hvc
    exact hvc
  | cons op rest ih =>
    intro s hva hvb hvc
    have h1g : (0 : F) < 1 + g := add_pos OrderedField.zero_lt_one hg
    have h2g : (0 : F) < 2 + g := add_pos two_pos hg
    have hAddLt : ∀ {a b c d : F}, a < b → c < d → a + c < b + d := by
      intro a b c d hab hcd
      have h1 : a + c < a + d := OrderedField.add_lt_add_left hcd a
      have h2 : d + a < d + b := OrderedField.add_lt_add_left hab d
      rw [add_comm d a, add_comm d b] at h2
      exact OrderedField.lt_trans h1 h2
    have hgvc : g * v0 < g * s.vc := mul_lt_mul_of_pos_left hvc hg
    cases op with
    | ab =>
      have hm : v0 < (s.va + s.vb) / 2 := by
        apply m170_lt_div_of_mul_lt two_pos
        rw [m170_two_mul v0]
        exact hAddLt hva hvb
      exact ih (m170_stepPar g .ab s) hm hm hvc
    | ac =>
      have hu : v0 < (s.va + g * s.vc) / (1 + g) := by
        apply m170_lt_div_of_mul_lt h1g
        rw [add_mul 1 g v0, one_mul]
        exact hAddLt hva hgvc
      exact ih (m170_stepPar g .ac s) hu hvb hu
    | bc =>
      have hu : v0 < (s.vb + g * s.vc) / (1 + g) := by
        apply m170_lt_div_of_mul_lt h1g
        rw [add_mul 1 g v0, one_mul]
        exact hAddLt hvb hgvc
      exact ih (m170_stepPar g .bc s) hva hu hu
    | abc =>
      have hu : v0 < ((s.va + s.vb) + g * s.vc) / (2 + g) := by
        apply m170_lt_div_of_mul_lt h2g
        rw [add_mul 2 g v0, m170_two_mul v0]
        exact hAddLt (hAddLt hva hvb) hgvc
      exact ih (m170_stepPar g .abc s) hu hu hu

/-- **Theorem 6 (`m170_universal_one_catalyst_parallel_ceiling`)**:
    Across **ALL** finite common-ground parallel switching schedules `ops : List m170_ParOp`
    of **ANY** length and **ALL** initial catalyst voltages `v0 : F` (unrestricted over `F`),
    whenever the catalyst returns strictly to its initial voltage
    `(runPar g ops ⟨1, 0, v0⟩).vc = v0` (`g > 0`):
    1. `V_B(L) ≤ (1 + 2*g) / (2 + 3*g)` (attained with equality in 3 steps by Theorem 4!),
    2. `(1 + 2*g) / (2 + 3*g) < 2 / 3` (no single cyclic catalyst of any finite capacitance,
       however large, can ever reach or exceed `2/3` under common-ground parallel switching). -/
theorem m170_universal_one_catalyst_parallel_ceiling {F : Type u} [OrderedField F]
    (g v0 : F) (hg : (0 : F) < g) (ops : List m170_ParOp) :
    let sf := m170_runPar g ops (m170_hepP0 v0)
    ((1 + 2 * g) / (2 + 3 * g) < (2 : F) / 3) ∧
    (sf.vc = v0 → sf.vb ≤ (1 + 2 * g) / (2 + 3 * g)) := by
  intro sf
  have h1gPos  : (0 : F) < 1 + g := add_pos OrderedField.zero_lt_one hg
  have h1gNe   : (1 : F) + g ≠ 0 := ne_of_gt h1gPos
  have h2gPos  : (0 : F) < 2 + g := add_pos two_pos hg
  have h3gPos  : (0 : F) < 3 * g := OrderedField.mul_pos three_pos hg
  have hDenPos : (0 : F) < 2 + 3 * g := add_pos two_pos h3gPos
  have hDenNe  : (2 : F) + 3 * g ≠ 0 := ne_of_gt hDenPos

  have hLtTwoThirds : (1 + 2 * g) / (2 + 3 * g) < (2 : F) / 3 := by
    apply m170_div_lt_of_lt_mul hDenPos
    rw [m170_mul_div_assoc (2 + 3 * g) 2 3]
    apply m170_lt_div_of_mul_lt three_pos
    -- Prove `3 * (1 + 2 * g) < (2 + 3 * g) * 2`!
    apply lt_of_sub_pos
    have hDiff1 : ((2 + 3 * g) * 2) - (3 * (1 + 2 * g)) = 1 := by
      rw [mul_comm (2 + 3 * g) 2, m170_two_mul (2 + 3 * g)]
      rw [m170_three_mul (1 + 2 * g), m170_three_mul g, m170_two_mul g]
      have h22 : (2 : F) + 2 = 3 + 1 := by
        show (1 + 1) + (1 + 1) = ((1 + 1) + 1) + 1
        rw [add_assoc (1 + 1) 1 1]
      have hL : (2 + ((g + g) + g)) + (2 + ((g + g) + g)) =
          (3 + (((g + g) + (g + g)) + (g + g))) + 1 := by
        rw [add_add_add_comm 2 ((g + g) + g) 2 ((g + g) + g), h22]
        have h6g : ((g + g) + g) + ((g + g) + g) = ((g + g) + (g + g)) + (g + g) := by
          rw [add_add_add_comm (g + g) g (g + g) g]
        rw [h6g, add_assoc 3 1 _, add_comm 1 _, ← add_assoc 3 _ 1]
      have hR : ((1 + (g + g)) + (1 + (g + g))) + (1 + (g + g)) =
          3 + (((g + g) + (g + g)) + (g + g)) := by
        rw [add_add_add_comm 1 (g + g) 1 (g + g)]
        rw [add_add_add_comm (1 + 1) ((g + g) + (g + g)) 1 (g + g)]
        rfl
      rw [hL, hR, add_comm (3 + (((g + g) + (g + g)) + (g + g))) 1, add_sub_cancel]
    rw [hDiff1]
    exact OrderedField.zero_lt_one

  have hHalfLtStar : (1 : F) / 2 ≤ (1 + 2 * g) / (2 + 3 * g) := by
    have hThm4 := m170_three_phase_catalytic_rc_order_inversion g hg
    have hlt := hThm4.2.2.2.2.1
    rw [hThm4.2.1] at hlt
    exact le_of_lt hlt

  refine ⟨hLtTwoThirds, ?_⟩
  intro hVcEq

  -- Trichotomy on `v0 < 0` vs `0 ≤ v0`, and `1 < v0` vs `v0 ≤ 1`:
  cases OrderedField.lt_trichotomy v0 0 with
  | inl hv0_neg =>
    -- When `v0 < 0`: any step touching `cat` makes all 3 > v0 forever!
    have hOut : ∀ (w : List m170_ParOp) (s : m170_ThreeCapState F),
        (s = { va := 1, vb := 0, vc := v0 } ∨ s = { va := (1 : F) / 2, vb := (1 : F) / 2, vc := v0 }) →
        (m170_runPar g w s).vc = v0 →
        (m170_runPar g w s).vb ≤ (1 : F) / 2 := by
      intro w
      induction w with
      | nil =>
        intro s hs _
        cases hs with
        | inl h10 =>
          rw [h10]
          exact le_of_lt (div_pos OrderedField.zero_lt_one two_pos)
        | inr hhh =>
          rw [hhh]
          exact le_refl _
      | cons op rest ih =>
        intro s hs hEnd
        have hs_props : (0 : F) ≤ s.va ∧ (0 : F) ≤ s.vb ∧ s.vc = v0 := by
          cases hs with
          | inl h10 =>
            rw [h10]
            exact ⟨le_of_lt OrderedField.zero_lt_one, le_refl 0, rfl⟩
          | inr hhh =>
            rw [hhh]
            have hh : (0 : F) ≤ (1 : F) / 2 := le_of_lt (div_pos OrderedField.zero_lt_one two_pos)
            exact ⟨hh, hh, rfl⟩
        have hva_gt : v0 < s.va := by
          cases (le_iff_lt_or_eq 0 s.va).mp hs_props.1 with
          | inl hp => exact OrderedField.lt_trans hv0_neg hp
          | inr h0 => rw [← h0]; exact hv0_neg
        have hvb_gt : v0 < s.vb := by
          cases (le_iff_lt_or_eq 0 s.vb).mp hs_props.2.1 with
          | inl hp => exact OrderedField.lt_trans hv0_neg hp
          | inr h0 => rw [← h0]; exact hv0_neg
        cases op with
        | ab =>
          have hNext : m170_stepPar g .ab s = { va := (1 : F) / 2, vb := (1 : F) / 2, vc := v0 } := by
            cases hs with
            | inl h10 =>
              rw [h10]
              unfold m170_stepPar
              rw [add_zero]
            | inr hhh =>
              rw [hhh]
              unfold m170_stepPar
              have hh : ((1 : F) / 2 + (1 : F) / 2) / 2 = (1 : F) / 2 := by
                rw [← m170_two_mul ((1 : F) / 2), mul_div_cancel_left _ two_ne_zero]
              rw [hh]
          change (m170_runPar g rest (m170_stepPar g .ab s)).vc = v0 at hEnd
          change (m170_runPar g rest (m170_stepPar g .ab s)).vb ≤ (1 : F) / 2
          rw [hNext] at hEnd ⊢
          exact ih _ (Or.inr rfl) hEnd
        | ac =>
          have hu : v0 < (s.va + g * s.vc) / (1 + g) := by
            rw [hs_props.2.2]
            apply m170_lt_div_of_mul_lt h1gPos
            rw [add_mul 1 g v0, one_mul, add_comm v0 (g * v0), add_comm s.va (g * v0)]
            exact OrderedField.add_lt_add_left hva_gt (g * v0)
          have hImp := m170_strict_gt_v0_preserved g v0 hg rest (m170_stepPar g .ac s) hu hvb_gt hu
          exact False.elim (OrderedField.lt_irrefl v0 (hEnd ▸ hImp))
        | bc =>
          have hu : v0 < (s.vb + g * s.vc) / (1 + g) := by
            rw [hs_props.2.2]
            apply m170_lt_div_of_mul_lt h1gPos
            rw [add_mul 1 g v0, one_mul, add_comm v0 (g * v0), add_comm s.vb (g * v0)]
            exact OrderedField.add_lt_add_left hvb_gt (g * v0)
          have hImp := m170_strict_gt_v0_preserved g v0 hg rest (m170_stepPar g .bc s) hva_gt hu hu
          exact False.elim (OrderedField.lt_irrefl v0 (hEnd ▸ hImp))
        | abc =>
          have hu : v0 < ((s.va + s.vb) + g * s.vc) / (2 + g) := by
            rw [hs_props.2.2]
            apply m170_lt_div_of_mul_lt h2gPos
            rw [add_mul 2 g v0, m170_two_mul v0]
            have h2v : v0 + v0 < s.va + s.vb := by
              have h1 := OrderedField.add_lt_add_left hvb_gt v0
              have h2 := OrderedField.add_lt_add_left hva_gt s.vb
              rw [add_comm s.vb v0, add_comm s.vb s.va] at h2
              exact OrderedField.lt_trans h1 h2
            rw [add_comm (v0 + v0) (g * v0), add_comm (s.va + s.vb) (g * v0)]
            exact OrderedField.add_lt_add_left h2v (g * v0)
          have hImp := m170_strict_gt_v0_preserved g v0 hg rest (m170_stepPar g .abc s) hu hu hu
          exact False.elim (OrderedField.lt_irrefl v0 (hEnd ▸ hImp))
    exact hyst_le_trans (hOut ops (m170_hepP0 v0) (Or.inl rfl) hVcEq) hHalfLtStar
  | inr hv0_ge0_rest =>
    have hv0_lo : (0 : F) ≤ v0 := by
      cases hv0_ge0_rest with
      | inl heq => rw [heq]; exact le_refl 0
      | inr hgt => exact le_of_lt hgt
    cases OrderedField.lt_trichotomy 1 v0 with
    | inl hv0_gt1 =>
      -- When `1 < v0`: any step touching `cat` makes all 3 < v0 forever!
      have hHalfLt1 : (1 : F) / 2 < 1 := by
        apply m170_div_lt_of_lt_mul two_pos
        rw [mul_one]
        have h1 : (1 : F) + 0 < 1 + 1 := OrderedField.add_lt_add_left OrderedField.zero_lt_one 1
        rw [add_zero] at h1
        exact h1
      have hOut : ∀ (w : List m170_ParOp) (s : m170_ThreeCapState F),
          (s = { va := 1, vb := 0, vc := v0 } ∨ s = { va := (1 : F) / 2, vb := (1 : F) / 2, vc := v0 }) →
          (m170_runPar g w s).vc = v0 →
          (m170_runPar g w s).vb ≤ (1 : F) / 2 := by
        intro w
        induction w with
        | nil =>
          intro s hs _
          cases hs with
          | inl h10 =>
            rw [h10]
            exact le_of_lt (div_pos OrderedField.zero_lt_one two_pos)
          | inr hhh =>
            rw [hhh]
            exact le_refl _
        | cons op rest ih =>
          intro s hs hEnd
          have hs_props : s.va ≤ 1 ∧ s.vb ≤ 1 ∧ s.vc = v0 := by
            cases hs with
            | inl h10 =>
              rw [h10]
              exact ⟨le_refl 1, le_of_lt OrderedField.zero_lt_one, rfl⟩
            | inr hhh =>
              rw [hhh]
              exact ⟨le_of_lt hHalfLt1, le_of_lt hHalfLt1, rfl⟩
          have hva_lt : s.va < v0 := by
            cases (le_iff_lt_or_eq s.va 1).mp hs_props.1 with
            | inl hlt => exact OrderedField.lt_trans hlt hv0_gt1
            | inr heq => rw [heq]; exact hv0_gt1
          have hvb_lt : s.vb < v0 := by
            cases (le_iff_lt_or_eq s.vb 1).mp hs_props.2.1 with
            | inl hlt => exact OrderedField.lt_trans hlt hv0_gt1
            | inr heq => rw [heq]; exact hv0_gt1
          cases op with
          | ab =>
            have hNext : m170_stepPar g .ab s = { va := (1 : F) / 2, vb := (1 : F) / 2, vc := v0 } := by
              cases hs with
              | inl h10 =>
                rw [h10]
                unfold m170_stepPar
                rw [add_zero]
              | inr hhh =>
                rw [hhh]
                unfold m170_stepPar
                have hh : ((1 : F) / 2 + (1 : F) / 2) / 2 = (1 : F) / 2 := by
                  rw [← m170_two_mul ((1 : F) / 2), mul_div_cancel_left _ two_ne_zero]
                rw [hh]
            change (m170_runPar g rest (m170_stepPar g .ab s)).vc = v0 at hEnd
            change (m170_runPar g rest (m170_stepPar g .ab s)).vb ≤ (1 : F) / 2
            rw [hNext] at hEnd ⊢
            exact ih _ (Or.inr rfl) hEnd
          | ac =>
            have hu : (s.va + g * s.vc) / (1 + g) < v0 := by
              rw [hs_props.2.2]
              apply m170_div_lt_of_lt_mul h1gPos
              rw [add_mul 1 g v0, one_mul, add_comm v0 (g * v0), add_comm s.va (g * v0)]
              exact OrderedField.add_lt_add_left hva_lt (g * v0)
            have hImp := m170_strict_lt_v0_preserved g v0 hg rest (m170_stepPar g .ac s) hu hvb_lt hu
            exact False.elim (OrderedField.lt_irrefl v0 (hEnd ▸ hImp))
          | bc =>
            have hu : (s.vb + g * s.vc) / (1 + g) < v0 := by
              rw [hs_props.2.2]
              apply m170_div_lt_of_lt_mul h1gPos
              rw [add_mul 1 g v0, one_mul, add_comm v0 (g * v0), add_comm s.vb (g * v0)]
              exact OrderedField.add_lt_add_left hvb_lt (g * v0)
            have hImp := m170_strict_lt_v0_preserved g v0 hg rest (m170_stepPar g .bc s) hva_lt hu hu
            exact False.elim (OrderedField.lt_irrefl v0 (hEnd ▸ hImp))
          | abc =>
            have hu : ((s.va + s.vb) + g * s.vc) / (2 + g) < v0 := by
              rw [hs_props.2.2]
              apply m170_div_lt_of_lt_mul h2gPos
              rw [add_mul 2 g v0, m170_two_mul v0]
              have h2v : s.va + s.vb < v0 + v0 := by
                have h1 := OrderedField.add_lt_add_left hvb_lt s.va
                have h2 := OrderedField.add_lt_add_left hva_lt v0
                rw [add_comm v0 s.va] at h2
                exact OrderedField.lt_trans h1 h2
              rw [add_comm (v0 + v0) (g * v0), add_comm (s.va + s.vb) (g * v0)]
              exact OrderedField.add_lt_add_left h2v (g * v0)
            have hImp := m170_strict_lt_v0_preserved g v0 hg rest (m170_stepPar g .abc s) hu hu hu
            exact False.elim (OrderedField.lt_irrefl v0 (hEnd ▸ hImp))
      exact hyst_le_trans (hOut ops (m170_hepP0 v0) (Or.inl rfl) hVcEq) hHalfLtStar
    | inr hv0_le1_rest =>
      have hv0_hi : v0 ≤ 1 := by
        cases hv0_le1_rest with
        | inl heq => rw [← heq]; exact le_refl 1
        | inr hlt => exact le_of_lt hlt
      -- MAIN REGIME `0 ≤ v0 ≤ 1`: `sf ∈ InHeptagon g v0` and `sf ∈ InSlab g v0`!
      have hHep : m170_InHeptagon g v0 sf :=
        (m170_heptagon_28_chord_barycentric_invariance g v0 hg hv0_lo hv0_hi).2.2 ops
      have hSlab : m170_InSlab g v0 sf :=
        m170_heptagon_subset_slab g v0 hg hv0_lo hv0_hi hHep
      let v_lo := (1 + g) / (2 + 3 * g)
      let v_hi := (1 + 2 * g) / (2 + 3 * g)

      -- Split `v0 ∈ [0, 1]` into the 3 intervals relative to `v_lo` and `v_hi`:
      cases OrderedField.lt_trichotomy v0 v_lo with
      | inl hReg1 =>
        -- Regime 1 (`v0 < v_lo`): `sf.vb ≤ p5.vb ≤ v_hi`
        have hb_le_p5 : sf.vb ≤ (m170_hepP5 g v0).vb := hSlab.2.2.2.2.1
        have hp5_le : (m170_hepP5 g v0).vb ≤ v_hi := by
          show (1 + ((0 + g * v0) / (1 + g))) / 2 ≤ (1 + 2 * g) / (2 + 3 * g)
          rw [zero_add]
          apply m170_div_le_of_le_mul two_pos
          have hcmin_le : (g * v0) / (1 + g) ≤ g / (2 + 3 * g) := by
            apply m170_div_le_of_le_mul h1gPos
            have hv0_le_vlo : v0 ≤ (1 + g) / (2 + 3 * g) := le_of_lt hReg1
            have hm := m170_mul_le_mul_of_nonneg_left hv0_le_vlo (le_of_lt hg)
            rw [m170_mul_div_assoc g (1 + g) (2 + 3 * g)] at hm
            have hRHS_eq : (1 + g) * (g / (2 + 3 * g)) = (g * (1 + g)) / (2 + 3 * g) := by
              rw [m170_mul_div_assoc (1 + g) g (2 + 3 * g), mul_comm (1 + g) g]
            rw [hRHS_eq]
            exact hm
          have h1c : 1 + (g * v0) / (1 + g) ≤ 1 + g / (2 + 3 * g) :=
            hyst_add_le_add (le_refl 1) hcmin_le
          have hEq : 1 + g / (2 + 3 * g) = 2 * ((1 + 2 * g) / (2 + 3 * g)) := by
            rw [m170_mul_div_assoc 2 (1 + 2 * g) (2 + 3 * g)]
            apply Eq.symm
            apply m170_div_eq_of_mul_eq hDenNe
            rw [mul_add (2 + 3 * g) 1 _, mul_one, mul_div_cancel_left g hDenNe]
            rw [mul_add 2 1 (2 * g), mul_one, m170_three_mul g, m170_two_mul (2 * g), m170_two_mul g]
            rw [add_assoc 2 ((g + g) + g) g, ← add_assoc (g + g) g g]
          rw [← hEq]
          exact h1c
        exact hyst_le_trans hb_le_p5 hp5_le
      | inr hGeVlo =>
        have hv0_ge_vlo : v_lo ≤ v0 := by
          cases hGeVlo with
          | inl heq => rw [heq]; exact le_refl _
          | inr hlt => exact le_of_lt hlt
        cases OrderedField.lt_trichotomy v_hi v0 with
        | inl hReg3 =>
          -- Regime 3 (`v_hi < v0`): `sf.va + sf.vb = 1` and `p2.va ≤ sf.va` => `sf.vb ≤ 1 - p2.va ≤ v_hi`
          have hPrimQ : sf.va + sf.vb = 1 := by
            have hQ := hSlab.1
            unfold m170_totalCharge3 at hQ
            rw [hVcEq] at hQ
            exact add_right_cancel hQ
          have hp2_ge : v_lo ≤ (m170_hepP2 g v0).va := by
            show (1 + g) / (2 + 3 * g) ≤ (((1 + g * v0) / (1 + g)) + 0) / 2
            rw [add_zero]
            apply m170_le_div_of_mul_le two_pos
            apply m170_le_div_of_mul_le h1gPos
            -- Prove `(1 + g) * (2 * ((1 + g) / (2 + 3 * g))) ≤ 1 + g * v0`!
            have hEq : (1 + g) * (2 * ((1 + g) / (2 + 3 * g))) = 1 + g * v_hi := by
              -- From Theorem 4's identity `(1 + g * v_hi) / (1 + g) = (2 * (1 + g)) / (2 + 3 * g)`!
              apply eq_of_mul_right_cancel hDenNe
              rw [m170_mul_div_assoc 2 (1 + g) (2 + 3 * g), m170_mul_div_assoc (1 + g) _ (2 + 3 * g)]
              rw [div_mul_cancel _ hDenNe]
              unfold v_hi
              rw [add_mul 1 (g * ((1 + 2 * g) / (2 + 3 * g))) (2 + 3 * g), one_mul]
              rw [m170_mul_div_assoc g (1 + 2 * g) (2 + 3 * g), div_mul_cancel _ hDenNe]
              rw [mul_comm (1 + g) (2 * (1 + g)), mul_assoc 2 (1 + g) (1 + g)]
              rw [add_mul 1 g (1 + g), one_mul, mul_add g 1 g, mul_one]
              rw [m170_two_mul ((1 + g) + (g + g * g))]
              rw [mul_add g 1 (2 * g), mul_one, m170_two_mul g, mul_add g g g, m170_three_mul g]
              have h11 : (1 : F) + 1 = 2 := rfl
              rw [add_add_add_comm (1 + g) (g + g * g) (1 + g) (g + g * g)]
              rw [add_add_add_comm 1 g 1 g, h11, add_add_add_comm g (g * g) g (g * g)]
              rw [add_assoc 2 (g + g) ((g + g) + (g * g + g * g))]
              rw [← add_assoc (g + g) (g + g) (g * g + g * g)]
              have h4g : (g + g) + (g + g) = ((g + g) + g) + g := by
                rw [← add_assoc (g + g) g g]
              rw [h4g, add_assoc ((g + g) + g) g (g * g + g * g)]
              rw [← add_assoc 2 ((g + g) + g) (g + (g * g + g * g))]
            rw [hEq]
            exact hyst_add_le_add (le_refl 1)
              (m170_mul_le_mul_of_nonneg_left (le_of_lt hReg3) (le_of_lt hg))
          have hva_ge : v_lo ≤ sf.va := hyst_le_trans hp2_ge hSlab.2.1
          have hSumV : v_lo + v_hi = 1 := by
            unfold v_lo v_hi
            rw [m170_div_add_div_same]
            have hNum : (1 + g) + (1 + 2 * g) = 2 + 3 * g := by
              have h11 : (1 : F) + 1 = 2 := rfl
              rw [add_add_add_comm 1 g 1 (2 * g), h11, m170_two_mul g, m170_three_mul g, add_comm g (g + g)]
            rw [hNum]
            exact m170_div_eq_of_mul_eq hDenNe (mul_one (2 + 3 * g))
          -- `v_lo + sf.vb ≤ sf.va + sf.vb = 1 = v_lo + v_hi` => `sf.vb ≤ v_hi`!
          have hAdd : v_lo + sf.vb ≤ v_lo + v_hi := by
            rw [hSumV, ← hPrimQ]
            exact hyst_add_le_add hva_ge (le_refl sf.vb)
          have hSub := hyst_add_le_add (le_refl (-v_lo)) hAdd
          rw [← add_assoc (-v_lo) v_lo sf.vb, ← add_assoc (-v_lo) v_lo v_hi,
              neg_add_cancel v_lo, zero_add, zero_add] at hSub
          exact hSub
        | inr hLeVhi =>
          have hv0_le_vhi : v0 ≤ v_hi := by
            cases hLeVhi with
            | inl heq => rw [← heq]; exact le_refl _
            | inr hlt => exact le_of_lt hlt
          -- Regime 2 (`v_lo ≤ v0 ≤ v_hi`): Supporting functional `Phi(x) = x.vb + lam * x.vc ≤ Phi(p6)`!
          let lam := g * (1 - v0)
          have hlam_nn : (0 : F) ≤ lam :=
            mul_nonneg (le_of_lt hg) (hyst_sub_nonneg_iff.mpr hv0_hi)
          let cmin := (g * v0) / (1 + g)
          let cmax := (1 + g * v0) / (1 + g)
          let amin := cmax / 2
          let bmax := (1 + cmin) / 2
          let u3 := (amin + g * cmax) / (1 + g)
          let u6 := (bmax + g * cmin) / (1 + g)
          let Mphi := bmax + lam * u6

          have hV := m170_vertices_in_slab g v0 hg hv0_lo hv0_hi
          have h1g_cmax : (1 + g) * cmax = 1 + g * v0 := mul_div_cancel_left _ h1gNe
          have h1g_cmin : (1 + g) * cmin = g * v0 := mul_div_cancel_left _ h1gNe

          -- Key equality `Phi(p3) = Phi(p6)`: `u3 + lam * u3 = bmax + lam * u6`
          have hPhi3_eq_6 : u3 + lam * u3 = Mphi := by
            -- Multiply both sides by `2 * (1 + g)`!
            apply eq_of_mul_right_cancel (mul_ne_zero two_ne_zero h1gNe)
            -- Better: check `(bmax - u3) = lam * (u3 - u6)`!
            -- `(1 + g) * (bmax - u3) = (g * (1 - cmax)) / 2` and `1 - cmax = (g * (1 - v0)) / (1 + g) = lam / (1 + g)`!
            -- `(1 + g) * (u3 - u6) = g / (2 * (1 + g))`!
            have h1sub_cmax : 1 - cmax = lam / (1 + g) := by
              apply Eq.symm
              apply m170_div_eq_of_mul_eq h1gNe
              rw [mul_sub (1 + g) 1 cmax, mul_one, h1g_cmax]
              unfold lam
              rw [mul_sub g 1 v0, mul_one, m170_cancel_add_left_sub 1 g (g * v0)]
            have hb_sub_u3 : bmax - u3 = (g * (lam / (1 + g))) / (2 * (1 + g)) := by
              apply Eq.symm
              apply m170_div_eq_of_mul_eq (mul_ne_zero two_ne_zero h1gNe)
              rw [← h1sub_cmax, mul_sub (2 * (1 + g)) bmax u3]
              have h1 : (2 * (1 + g)) * bmax = (cmax + g * cmax) + g := by
                calc
                  (2 * (1 + g)) * ((1 + cmin) / 2)
                    = (1 + g) * (2 * ((1 + cmin) / 2)) := by
                        rw [mul_comm 2 (1 + g), mul_assoc (1 + g) 2 _]
                  _ = (1 + g) * (1 + cmin) := by rw [mul_div_cancel_left _ two_ne_zero]
                  _ = (1 + g) + g * v0 := by rw [mul_add (1 + g) 1 cmin, mul_one, h1g_cmin]
                  _ = (1 + g * v0) + g := by
                      rw [add_assoc 1 g (g * v0), add_comm g (g * v0), ← add_assoc 1 (g * v0) g]
                  _ = (cmax + g * cmax) + g := by rw [← h1g_cmax, add_mul 1 g cmax, one_mul]
              have h2 : (2 * (1 + g)) * u3 = (cmax + g * cmax) + g * cmax := by
                calc
                  (2 * (1 + g)) * ((amin + g * cmax) / (1 + g))
                    = 2 * ((1 + g) * ((amin + g * cmax) / (1 + g))) := mul_assoc 2 (1 + g) _
                  _ = 2 * (amin + g * cmax) := by rw [mul_div_cancel_left _ h1gNe]
                  _ = cmax + 2 * (g * cmax) := by rw [mul_add 2 amin _, mul_div_cancel_left cmax two_ne_zero]
                  _ = (cmax + g * cmax) + g * cmax := by
                      rw [m170_two_mul (g * cmax), ← add_assoc cmax (g * cmax) (g * cmax)]
              rw [h1, h2, m170_cancel_add_left_sub (cmax + g * cmax) g (g * cmax)]
              rw [mul_sub g 1 cmax, mul_one]
            have hu3_sub_u6 : u3 - u6 = g / (2 * ((1 + g) * (1 + g))) := by
              apply Eq.symm
              apply m170_div_eq_of_mul_eq (mul_ne_zero two_ne_zero (mul_ne_zero h1gNe h1gNe))
              rw [mul_sub _ u3 u6]
              have h1 : (2 * ((1 + g) * (1 + g))) * u3 =
                  ((1 + cmin) + (g * cmin + 2 * (g * (1 + g * v0)))) := by
                calc
                  (2 * ((1 + g) * (1 + g))) * ((amin + g * cmax) / (1 + g))
                    = (2 * (1 + g)) * ((1 + g) * ((amin + g * cmax) / (1 + g))) := by
                        rw [← mul_assoc 2 (1 + g) (1 + g), mul_assoc (2 * (1 + g)) (1 + g) _]
                  _ = (1 + g) * (2 * (amin + g * cmax)) := by
                      rw [mul_div_cancel_left _ h1gNe, mul_comm 2 (1 + g), mul_assoc (1 + g) 2 _]
                  _ = (1 + g) * (cmax + 2 * (g * cmax)) := by
                      rw [mul_add 2 amin _, mul_div_cancel_left cmax two_ne_zero]
                  _ = (1 + g * v0) + 2 * (g * (1 + g * v0)) := by
                      rw [mul_add (1 + g) cmax _, h1g_cmax]
                      have hgc : (1 + g) * (2 * (g * cmax)) = 2 * (g * (1 + g * v0)) := by
                        rw [← mul_assoc (1 + g) 2 _, mul_comm (1 + g) 2, mul_assoc 2 (1 + g) _,
                            ← mul_assoc (1 + g) g cmax, mul_comm (1 + g) g, mul_assoc g (1 + g) cmax, h1g_cmax]
                      rw [hgc]
                  _ = (1 + cmin) + (g * cmin + 2 * (g * (1 + g * v0))) := by
                      rw [← h1g_cmin, add_mul 1 g cmin, one_mul, ← add_assoc 1 cmin (g * cmin),
                          add_assoc (1 + cmin) (g * cmin) _]
              have h2 : (2 * ((1 + g) * (1 + g))) * u6 =
                  ((1 + cmin) + (g * cmin + 2 * (g * (g * v0)))) + g := by
                -- wait: `(1+g)*(2*(bmax + g*cmin)) = (1+g)*((1 + cmin) + 2*g*cmin)`!
                calc
                  (2 * ((1 + g) * (1 + g))) * ((bmax + g * cmin) / (1 + g))
                    = (2 * (1 + g)) * ((1 + g) * ((bmax + g * cmin) / (1 + g))) := by
                        rw [← mul_assoc 2 (1 + g) (1 + g), mul_assoc (2 * (1 + g)) (1 + g) _]
                  _ = (1 + g) * (2 * (bmax + g * cmin)) := by
                      rw [mul_div_cancel_left _ h1gNe, mul_comm 2 (1 + g), mul_assoc (1 + g) 2 _]
                  _ = (1 + g) * ((1 + cmin) + 2 * (g * cmin)) := by
                      rw [mul_add 2 bmax _, mul_div_cancel_left (1 + cmin) two_ne_zero]
                  _ = ((1 + g) + g * v0) + 2 * (g * (g * v0)) := by
                      rw [mul_add (1 + g) (1 + cmin) _, mul_add (1 + g) 1 cmin, mul_one, h1g_cmin]
                      have hgc : (1 + g) * (2 * (g * cmin)) = 2 * (g * (g * v0)) := by
                        rw [← mul_assoc (1 + g) 2 _, mul_comm (1 + g) 2, mul_assoc 2 (1 + g) _,
                            ← mul_assoc (1 + g) g cmin, mul_comm (1 + g) g, mul_assoc g (1 + g) cmin, h1g_cmin]
                      rw [hgc]
                  _ = ((1 + cmin) + (g * cmin + 2 * (g * (g * v0)))) + g := by
                      rw [add_assoc 1 g (g * v0), add_comm g (g * v0), ← add_assoc 1 (g * v0) g]
                      rw [add_assoc (1 + g * v0) g _, add_comm g (2 * (g * (g * v0))),
                          ← add_assoc (1 + g * v0) _ g]
                      rw [← h1g_cmin, add_mul 1 g cmin, one_mul, ← add_assoc 1 cmin (g * cmin),
                          add_assoc (1 + cmin) (g * cmin) _]
              rw [h1, h2]
              -- Now simplify `((1+cmin) + (g*cmin + 2*g*(1+g*v0))) - (((1+cmin) + (g*cmin + 2*g*(g*v0))) + g) = g`!
              rw [← add_assoc (1 + cmin) (g * cmin) _, ← add_assoc (1 + cmin) (g * cmin) _]
              rw [add_assoc ((1 + cmin) + g * cmin) (2 * (g * (g * v0))) g]
              rw [m170_cancel_add_left_sub ((1 + cmin) + g * cmin)]
              rw [mul_add g 1 (g * v0), mul_one, mul_add 2 g (g * (g * v0)), m170_two_mul g]
              rw [add_comm (g + g) (2 * (g * (g * v0)))]
              rw [m170_cancel_add_left_sub (2 * (g * (g * v0))) (g + g) g, add_sub_cancel]
            -- Now `bmax - u3 = lam * (u3 - u6)`!
            have hMatch : bmax - u3 = lam * (u3 - u6) := by
              rw [hb_sub_u3, hu3_sub_u6, m170_mul_div_assoc g lam (1 + g),
                  m170_div_div (g * lam) h1gNe (mul_ne_zero two_ne_zero h1gNe)]
              rw [m170_mul_div_assoc lam g _, mul_comm lam g]
              have hDenEq : (1 + g) * (2 * (1 + g)) = 2 * ((1 + g) * (1 + g)) := by
                rw [← mul_assoc (1 + g) 2 (1 + g), mul_comm (1 + g) 2, mul_assoc 2 (1 + g) (1 + g)]
              rw [hDenEq]
            -- From `bmax - u3 = lam * u3 - lam * u6`, get `(u3 + lam * u3) * (2*(1+g)) = (bmax + lam * u6) * (2*(1+g))`!
            have hEqDirect : u3 + lam * u3 = bmax + lam * u6 := by
              rw [mul_sub lam u3 u6] at hMatch
              have h1 := congrArg (fun x => x + (u3 + lam * u6)) hMatch
              dsimp only at h1
              have hL1 : (bmax - u3) + (u3 + lam * u6) = bmax + lam * u6 := by
                rw [← add_assoc (bmax - u3) u3 _, sub_add_cancel]
              have hR1 : (lam * u3 - lam * u6) + (u3 + lam * u6) = u3 + lam * u3 := by
                rw [add_comm u3 (lam * u6), ← add_assoc (lam * u3 - lam * u6) (lam * u6) u3,
                    sub_add_cancel, add_comm (lam * u3) u3]
              rw [hL1, hR1] at h1
              exact h1.symm
            rw [hEqDirect]

          -- Vertex bounds `Phi(p_k) ≤ Mphi` for `k = 0..6`:
          have hPhi6 : (m170_hepP6 g v0).vb + lam * (m170_hepP6 g v0).vc ≤ Mphi := by
            have hb6 : (m170_hepP6 g v0).vb = bmax := by
              show (1 + ((0 + g * v0) / (1 + g))) / 2 = bmax
              rw [zero_add]
            have hc6 : (m170_hepP6 g v0).vc = u6 := by
              show (((1 + ((0 + g * v0) / (1 + g))) / 2) + g * ((0 + g * v0) / (1 + g))) / (1 + g) = u6
              rw [zero_add]
            rw [hb6, hc6]
            exact le_refl Mphi

          have hPhi5 : (m170_hepP5 g v0).vb + lam * (m170_hepP5 g v0).vc ≤ Mphi := by
            have hb5 : (m170_hepP5 g v0).vb = bmax := by
              show (1 + ((0 + g * v0) / (1 + g))) / 2 = bmax
              rw [zero_add]
            have hc5 : (m170_hepP5 g v0).vc = cmin := by
              show (0 + g * v0) / (1 + g) = cmin
              rw [zero_add]
            have hc6_lo : cmin ≤ u6 := by
              have h := hV.2.2.2.2.2.2.2.2.2.2.2.1
              have hp4c : (m170_hepP4 g v0).vc = cmin := by
                show (0 + g * v0) / (1 + g) = cmin
                rw [zero_add]
              have hp6c : (m170_hepP6 g v0).vc = u6 := by
                show (((1 + ((0 + g * v0) / (1 + g))) / 2) + g * ((0 + g * v0) / (1 + g))) / (1 + g) = u6
                rw [zero_add]
              rw [hp4c, hp6c] at h
              exact h
            rw [hb5, hc5]
            exact hyst_add_le_add (le_refl bmax) (m170_mul_le_mul_of_nonneg_left hc6_lo hlam_nn)

          have hPhi4 : (m170_hepP4 g v0).vb + lam * (m170_hepP4 g v0).vc ≤ Mphi := by
            have hb4 : (m170_hepP4 g v0).vb = cmin := by
              show (0 + g * v0) / (1 + g) = cmin
              rw [zero_add]
            have hc4 : (m170_hepP4 g v0).vc = cmin := hb4
            have hcmin_le_bmax : cmin ≤ bmax := by
              have h := hV.2.2.2.2.1.2.2.2.2.1
              have hp5b : (m170_hepP5 g v0).vb = bmax := by
                show (1 + ((0 + g * v0) / (1 + g))) / 2 = bmax
                rw [zero_add]
              rw [hb4, hp5b] at h
              exact h
            have h45 : cmin + lam * cmin ≤ bmax + lam * cmin :=
              hyst_add_le_add hcmin_le_bmax (le_refl _)
            have hb5 : (m170_hepP5 g v0).vb = bmax := by
              show (1 + ((0 + g * v0) / (1 + g))) / 2 = bmax
              rw [zero_add]
            have hc5 : (m170_hepP5 g v0).vc = cmin := hb4
            rw [hb4, hc4]
            rw [hb5, hc5] at hPhi5
            exact hyst_le_trans h45 hPhi5

          have hPhi3 : (m170_hepP3 g v0).vb + lam * (m170_hepP3 g v0).vc ≤ Mphi := by
            have hb3 : (m170_hepP3 g v0).vb = u3 := by
              show ((((1 + g * v0) / (1 + g) + 0) / 2) + g * ((1 + g * v0) / (1 + g))) / (1 + g) = u3
              rw [add_zero]
            have hc3 : (m170_hepP3 g v0).vc = u3 := hb3
            rw [hb3, hc3, hPhi3_eq_6]
            exact le_refl Mphi

          have hPhi2 : (m170_hepP2 g v0).vb + lam * (m170_hepP2 g v0).vc ≤ Mphi := by
            have hb2 : (m170_hepP2 g v0).vb = amin := by
              show ((1 + g * v0) / (1 + g) + 0) / 2 = amin
              rw [add_zero]
            have hc2 : (m170_hepP2 g v0).vc = cmax := rfl
            rw [hb2, hc2, ← hPhi3_eq_6]
            apply hyst_sub_nonneg_iff.mp
            have hu3_sub_amin : u3 - amin = (g * cmax) / (2 * (1 + g)) := by
              apply Eq.symm
              apply m170_div_eq_of_mul_eq (mul_ne_zero two_ne_zero h1gNe)
              rw [mul_sub (2 * (1 + g)) u3 amin]
              have h1 : (2 * (1 + g)) * u3 = cmax + 2 * (g * cmax) := by
                rw [mul_assoc 2 (1 + g) u3, mul_div_cancel_left (amin + g * cmax) h1gNe,
                    mul_add 2 amin (g * cmax), mul_div_cancel_left cmax two_ne_zero]
              have h2 : (2 * (1 + g)) * amin = cmax + g * cmax := by
                rw [mul_comm 2 (1 + g), mul_assoc (1 + g) 2 amin,
                    mul_div_cancel_left cmax two_ne_zero, add_mul 1 g cmax, one_mul]
              rw [h1, h2, m170_two_mul (g * cmax), ← add_assoc cmax (g * cmax) (g * cmax),
                  add_comm (cmax + g * cmax) (g * cmax), add_sub_cancel]
            have hcmax_sub_u3 : cmax - u3 = cmax / (2 * (1 + g)) := by
              apply Eq.symm
              apply m170_div_eq_of_mul_eq (mul_ne_zero two_ne_zero h1gNe)
              rw [mul_sub (2 * (1 + g)) cmax u3]
              have h1 : (2 * (1 + g)) * cmax = (cmax + cmax) + 2 * (g * cmax) := by
                rw [mul_comm 2 (1 + g), mul_assoc (1 + g) 2 cmax, m170_two_mul cmax,
                    add_mul 1 g (cmax + cmax), one_mul, mul_add g cmax cmax, ← m170_two_mul (g * cmax)]
              have h2 : (2 * (1 + g)) * u3 = cmax + 2 * (g * cmax) := by
                rw [mul_assoc 2 (1 + g) u3, mul_div_cancel_left (amin + g * cmax) h1gNe,
                    mul_add 2 amin (g * cmax), mul_div_cancel_left cmax two_ne_zero]
              rw [h1, h2, add_comm (cmax + cmax) (2 * (g * cmax)), add_comm cmax (2 * (g * cmax)),
                  m170_cancel_add_left_sub (2 * (g * cmax)) (cmax + cmax) cmax, add_sub_cancel]
            have hDiff23 : (u3 + lam * u3) - (amin + lam * cmax) =
                ((g * v0) * cmax) / (2 * (1 + g)) := by
              rw [← sub_add_sub_comm u3 amin (lam * u3) (lam * cmax), ← mul_sub lam u3 cmax]
              have huc : u3 - cmax = -(cmax - u3) := (neg_sub cmax u3).symm
              rw [huc, mul_neg, ← sub_eq_add_neg (u3 - amin) (lam * (cmax - u3))]
              rw [hu3_sub_amin, hcmax_sub_u3, m170_mul_div_assoc lam cmax (2 * (1 + g)),
                  m170_div_sub_div_same, ← sub_mul g lam cmax]
              have hg_sub_lam : g - lam = g * v0 := by
                unfold lam
                rw [mul_sub g 1 v0, mul_one, sub_eq_add_neg g (g - g * v0),
                    neg_sub, add_comm g (g * v0 - g), sub_add_cancel]
              rw [hg_sub_lam]
            rw [hDiff23]
            have hcmax_nn : (0 : F) ≤ cmax :=
              m170_div_nonneg (le_of_lt (add_pos_of_pos_of_nonneg OrderedField.zero_lt_one
                (mul_nonneg (le_of_lt hg) hv0_lo))) h1gPos
            exact m170_div_nonneg (mul_nonneg (mul_nonneg (le_of_lt hg) hv0_lo) hcmax_nn)
              (OrderedField.mul_pos two_pos h1gPos)

          have hPhi1 : (m170_hepP1 g v0).vb + lam * (m170_hepP1 g v0).vc ≤ Mphi := by
            have hb1 : (m170_hepP1 g v0).vb = 0 := rfl
            have hc1 : (m170_hepP1 g v0).vc = cmax := rfl
            have hb2 : (m170_hepP2 g v0).vb = amin := by
              show ((1 + g * v0) / (1 + g) + 0) / 2 = amin
              rw [add_zero]
            have hc2 : (m170_hepP2 g v0).vc = cmax := rfl
            have hamin_nn : (0 : F) ≤ amin :=
              m170_div_nonneg (m170_div_nonneg (le_of_lt (add_pos_of_pos_of_nonneg OrderedField.zero_lt_one
                (mul_nonneg (le_of_lt hg) hv0_lo))) h1gPos) two_pos
            have h12 : 0 + lam * cmax ≤ amin + lam * cmax := hyst_add_le_add hamin_nn (le_refl _)
            rw [hb1, hc1]
            rw [hb2, hc2] at hPhi2
            exact hyst_le_trans h12 hPhi2

          have hPhi0 : (m170_hepP0 v0).vb + lam * (m170_hepP0 v0).vc ≤ Mphi := by
            have hb0 : (m170_hepP0 v0).vb = 0 := rfl
            have hc0 : (m170_hepP0 v0).vc = v0 := rfl
            have hb5 : (m170_hepP5 g v0).vb = bmax := by
              show (1 + ((0 + g * v0) / (1 + g))) / 2 = bmax
              rw [zero_add]
            have hc5 : (m170_hepP5 g v0).vc = cmin := by
              show (0 + g * v0) / (1 + g) = cmin
              rw [zero_add]
            -- Prove `0 + lam * v0 ≤ bmax + lam * cmin` via `(bmax + lam * cmin) - lam * v0 = (1 + g*(1-v0) + 2*g*sq v0)/(2*(1+g)) ≥ 0`!
            have h05 : 0 + lam * v0 ≤ bmax + lam * cmin := by
              rw [zero_add]
              apply hyst_sub_nonneg_iff.mp
              have hv0_sub_cmin : v0 - cmin = v0 / (1 + g) := by
                apply Eq.symm
                apply m170_div_eq_of_mul_eq h1gNe
                rw [mul_sub (1 + g) v0 cmin, h1g_cmin, add_mul 1 g v0, one_mul, add_sub_cancel]
              have hDiff05 : (bmax + lam * cmin) - lam * v0 =
                  ((1 + lam) + 2 * (g * sq v0)) / (2 * (1 + g)) := by
                have hSub : (bmax + lam * cmin) - lam * v0 = bmax - lam * (v0 - cmin) := by
                  rw [sub_eq_add_neg (bmax + lam * cmin) (lam * v0),
                      add_assoc bmax (lam * cmin) (-(lam * v0)),
                      ← mul_neg lam v0, ← mul_add lam cmin (-v0),
                      ← sub_eq_add_neg cmin v0]
                  have hcv : cmin - v0 = -(v0 - cmin) := (neg_sub v0 cmin).symm
                  rw [hcv, mul_neg, ← sub_eq_add_neg]
                rw [hSub, hv0_sub_cmin]
                apply Eq.symm
                apply m170_div_eq_of_mul_eq (mul_ne_zero two_ne_zero h1gNe)
                rw [mul_sub (2 * (1 + g)) bmax (lam * (v0 / (1 + g)))]
                have hB : (2 * (1 + g)) * bmax = (1 + g) + g * v0 := by
                  rw [mul_comm 2 (1 + g), mul_assoc (1 + g) 2 bmax,
                      mul_div_cancel_left (1 + cmin) two_ne_zero,
                      mul_add (1 + g) 1 cmin, mul_one, h1g_cmin]
                have hL : (2 * (1 + g)) * (lam * (v0 / (1 + g))) = 2 * (lam * v0) := by
                  rw [m170_mul_div_assoc lam v0 (1 + g), mul_assoc 2 (1 + g) _,
                      mul_div_cancel_left _ h1gNe]
                rw [hB, hL]
                unfold lam sq
                rw [mul_sub g 1 v0, mul_one, sub_mul g (g * v0) v0, mul_assoc g v0 v0]
                rw [mul_sub 2 (g * v0) (g * (v0 * v0))]
                -- Goal: `((1 + g) + g * v0) - (2 * (g * v0) - 2 * (g * (v0 * v0))) = (1 + (g - g * v0)) + 2 * (g * (v0 * v0))`
                rw [sub_eq_add_neg ((1 + g) + g * v0) _, neg_sub]
                rw [sub_eq_add_neg (2 * (g * (v0 * v0))) (2 * (g * v0))]
                rw [add_comm (2 * (g * (v0 * v0))) (-(2 * (g * v0)))]
                rw [← add_assoc ((1 + g) + g * v0) (-(2 * (g * v0))) (2 * (g * (v0 * v0)))]
                rw [m170_two_mul (g * v0), neg_add, add_assoc (1 + g) (g * v0) (-(g * v0) + -(g * v0))]
                rw [← add_assoc (g * v0) (-(g * v0)) (-(g * v0)), add_neg_cancel, zero_add]
                rw [add_assoc 1 g (-(g * v0)), ← sub_eq_add_neg g (g * v0)]
              rw [hDiff05]
              have hNumPos : (0 : F) ≤ (1 + lam) + 2 * (g * sq v0) :=
                add_nonneg (le_of_lt (add_pos_of_pos_of_nonneg OrderedField.zero_lt_one hlam_nn))
                  (mul_nonneg (le_of_lt two_pos) (mul_nonneg (le_of_lt hg) (sq_nonneg v0)))
              exact m170_div_nonneg hNumPos (OrderedField.mul_pos two_pos h1gPos)
            rw [hb0, hc0]
            rw [hb5, hc5] at hPhi5
            exact hyst_le_trans h05 hPhi5

          -- Lift `Phi ≤ Mphi` across `sf ∈ InHeptagon g v0`:
          have hPhiSf : sf.vb + lam * sf.vc ≤ Mphi := by
            rcases hHep with ⟨w0, w1, w2, w3, w4, w5, w6, hw0, hw1, hw2, hw3, hw4, hw5, hw6, hsum, hsf⟩
            have hLin : sf.vb + lam * sf.vc =
                (((((w0 * ((m170_hepP0 v0).vb + lam * (m170_hepP0 v0).vc) +
                     w1 * ((m170_hepP1 g v0).vb + lam * (m170_hepP1 g v0).vc)) +
                     w2 * ((m170_hepP2 g v0).vb + lam * (m170_hepP2 g v0).vc)) +
                     w3 * ((m170_hepP3 g v0).vb + lam * (m170_hepP3 g v0).vc)) +
                     w4 * ((m170_hepP4 g v0).vb + lam * (m170_hepP4 g v0).vc)) +
                     w5 * ((m170_hepP5 g v0).vb + lam * (m170_hepP5 g v0).vc)) +
                     w6 * ((m170_hepP6 g v0).vb + lam * (m170_hepP6 g v0).vc) := by
              rw [hsf]
              unfold m170_baryComb7
              dsimp only
              have hStep : ∀ (y z w b c : F),
                  (y + w * b) + lam * (z + w * c) = (y + lam * z) + w * (b + lam * c) := by
                intro y z w b c
                rw [mul_add lam z (w * c), ← mul_assoc lam w c, mul_comm lam w, mul_assoc w lam c,
                    add_add_add_comm y (w * b) (lam * z) (w * (lam * c)), ← mul_add w b (lam * c)]
              rw [hStep, hStep, hStep, hStep, hStep, hStep]
              rw [mul_add w0, ← mul_assoc lam w0 _, mul_comm lam w0, mul_assoc w0 lam _]
            rw [hLin]
            exact m170_bary7_linear_le hw0 hw1 hw2 hw3 hw4 hw5 hw6 hsum
              hPhi0 hPhi1 hPhi2 hPhi3 hPhi4 hPhi5 hPhi6

          -- Finally use `sf.vc = v0` and the factored Regime-2 gap `v_hi - (Mphi - lam * v0) ≥ 0`!
          rw [hVcEq] at hPhiSf
          have hSfLe : sf.vb ≤ Mphi - lam * v0 := by
            have h1 := hyst_add_le_add hPhiSf (le_refl (-(lam * v0)))
            rw [← sub_eq_add_neg (sf.vb + lam * v0) (lam * v0), add_sub_cancel,
                ← sub_eq_add_neg Mphi (lam * v0)] at h1
            exact h1
          have hMphiLe : Mphi - lam * v0 ≤ v_hi := by
            apply hyst_sub_nonneg_iff.mp
            -- Factor `v_hi - (Mphi - lam * v0)` using `Δ1 = (2 + 3*g)*v0 - (1 + g) ≥ 0`
            -- and `Δ2 = (1 + 2*g) - (2 + 3*g)*v0 ≥ 0`!
            let d1 := (2 + 3 * g) * v0 - (1 + g)
            let d2 := (1 + 2 * g) - (2 + 3 * g) * v0
            have hd1_nn : (0 : F) ≤ d1 := by
              have hm := m170_mul_le_mul_of_nonneg_left hv0_ge_vlo (le_of_lt hDenPos)
              unfold v_lo at hm
              rw [mul_div_cancel_left (1 + g) hDenNe] at hm
              exact hyst_sub_nonneg_iff.mpr hm
            have hd2_nn : (0 : F) ≤ d2 := by
              have hm := m170_mul_le_mul_of_nonneg_left hv0_le_vhi (le_of_lt hDenPos)
              unfold v_hi at hm
              rw [mul_div_cancel_left (1 + 2 * g) hDenNe] at hm
              exact hyst_sub_nonneg_iff.mpr hm
            -- Compute `v_hi - bmax = -(g * d1) / (2 * ((1 + g) * (2 + 3 * g)))`
            -- and `u6 - v0 = -d1 / (2 * ((1 + g) * (1 + g)))`!
            have hb_sub_vhi : bmax - v_hi = (g * d1) / (2 * ((1 + g) * (2 + 3 * g))) := by
              apply Eq.symm
              apply m170_div_eq_of_mul_eq (mul_ne_zero two_ne_zero (mul_ne_zero h1gNe hDenNe))
              rw [mul_sub _ bmax v_hi]
              have h1 : (2 * ((1 + g) * (2 + 3 * g))) * bmax =
                  ((1 + g) + g * v0) * (2 + 3 * g) := by
                calc
                  (2 * ((1 + g) * (2 + 3 * g))) * ((1 + cmin) / 2)
                    = ((1 + g) * (2 + 3 * g)) * (2 * ((1 + cmin) / 2)) := by
                        rw [mul_comm 2 ((1 + g) * (2 + 3 * g)), mul_assoc _ 2 _]
                  _ = ((2 + 3 * g) * (1 + g)) * (1 + cmin) := by
                      rw [mul_div_cancel_left _ two_ne_zero, mul_comm (1 + g) (2 + 3 * g)]
                  _ = (2 + 3 * g) * ((1 + g) * (1 + cmin)) := mul_assoc _ (1 + g) (1 + cmin)
                  _ = ((1 + g) + g * v0) * (2 + 3 * g) := by
                      rw [mul_add (1 + g) 1 cmin, mul_one, h1g_cmin, mul_comm (2 + 3 * g) _]
              have h2 : (2 * ((1 + g) * (2 + 3 * g))) * v_hi = (1 + g) * (2 * (1 + 2 * g)) := by
                unfold v_hi
                calc
                  (2 * ((1 + g) * (2 + 3 * g))) * ((1 + 2 * g) / (2 + 3 * g))
                    = (2 * (1 + g)) * ((2 + 3 * g) * ((1 + 2 * g) / (2 + 3 * g))) := by
                        rw [← mul_assoc 2 (1 + g) (2 + 3 * g), mul_assoc (2 * (1 + g)) (2 + 3 * g) _]
                  _ = (1 + g) * (2 * (1 + 2 * g)) := by
                      rw [mul_div_cancel_left _ hDenNe, mul_comm 2 (1 + g), mul_assoc (1 + g) 2 _]
              rw [h1, h2, add_mul (1 + g) (g * v0) (2 + 3 * g)]
              have h2_12g : (2 : F) * (1 + 2 * g) = (2 + 3 * g) + g := by
                rw [mul_add 2 1 (2 * g), mul_one, m170_two_mul (2 * g), m170_two_mul g, m170_three_mul g]
                rw [add_assoc 2 ((g + g) + g) g, ← add_assoc (g + g) g g]
              rw [h2_12g, mul_add (1 + g) (2 + 3 * g) g]
              rw [m170_cancel_add_left_sub ((1 + g) * (2 + 3 * g))]
              rw [mul_assoc g v0 (2 + 3 * g), mul_comm v0 (2 + 3 * g), mul_comm (1 + g) g, ← mul_sub g _ (1 + g)]
            have hv0_sub_u6 : v0 - u6 = d1 / (2 * ((1 + g) * (1 + g))) := by
              apply Eq.symm
              apply m170_div_eq_of_mul_eq (mul_ne_zero two_ne_zero (mul_ne_zero h1gNe h1gNe))
              rw [mul_sub _ v0 u6]
              have h2 : (2 * ((1 + g) * (1 + g))) * u6 =
                  ((1 + g) + g * v0) + 2 * (g * (g * v0)) := by
                calc
                  (2 * ((1 + g) * (1 + g))) * ((bmax + g * cmin) / (1 + g))
                    = (2 * (1 + g)) * ((1 + g) * ((bmax + g * cmin) / (1 + g))) := by
                        rw [← mul_assoc 2 (1 + g) (1 + g), mul_assoc (2 * (1 + g)) (1 + g) _]
                  _ = (1 + g) * (2 * (bmax + g * cmin)) := by
                      rw [mul_div_cancel_left _ h1gNe, mul_comm 2 (1 + g), mul_assoc (1 + g) 2 _]
                  _ = (1 + g) * ((1 + cmin) + 2 * (g * cmin)) := by
                      rw [mul_add 2 bmax _, mul_div_cancel_left (1 + cmin) two_ne_zero]
                  _ = ((1 + g) + g * v0) + 2 * (g * (g * v0)) := by
                      rw [mul_add (1 + g) (1 + cmin) _, mul_add (1 + g) 1 cmin, mul_one, h1g_cmin]
                      have hgc : (1 + g) * (2 * (g * cmin)) = 2 * (g * (g * v0)) := by
                        rw [← mul_assoc (1 + g) 2 _, mul_comm (1 + g) 2, mul_assoc 2 (1 + g) _,
                            ← mul_assoc (1 + g) g cmin, mul_comm (1 + g) g, mul_assoc g (1 + g) cmin, h1g_cmin]
                      rw [hgc]
              have h1 : (2 * ((1 + g) * (1 + g))) * v0 =
                  ((2 + 3 * g) * v0 + g * v0) + 2 * (g * (g * v0)) := by
                calc
                  (2 * ((1 + g) * (1 + g))) * v0
                    = 2 * (((1 + g) * (1 + g)) * v0) := mul_assoc 2 _ v0
                  _ = 2 * (((1 + g) + (g + g * (g))) * v0) := by
                      rw [add_mul 1 g (1 + g), one_mul, mul_add g 1 g, mul_one]
                  _ = 2 * (((1 + g) * v0 + g * v0) + (g * (g * v0))) := by
                      rw [add_mul (1 + g) (g + g * g) v0, add_mul g (g * g) v0,
                          mul_assoc g g v0, ← add_assoc ((1 + g) * v0) (g * v0) _]
                  _ = 2 * ((1 + g) * v0 + g * v0) + 2 * (g * (g * v0)) := mul_add 2 _ _
                  _ = ((2 + 3 * g) * v0 + g * v0) + 2 * (g * (g * v0)) := by
                      rw [← add_mul (1 + g) g v0, ← mul_assoc 2 (1 + g + g) v0]
                      have h4 : 2 * ((1 + g) + g) = (2 + 3 * g) + g := by
                        rw [m170_two_mul ((1 + g) + g), m170_three_mul g]
                        have h11 : (1 : F) + 1 = 2 := rfl
                        rw [add_assoc 1 g g, add_add_add_comm 1 (g + g) 1 (g + g), h11]
                        rw [add_add_add_comm g g g g, add_assoc 2 ((g + g) + g) g, ← add_assoc (g + g) g g]
                      rw [h4, add_mul (2 + 3 * g) g v0]
              rw [h1, h2]
              rw [add_comm ((2 + 3 * g) * v0 + g * v0) (2 * (g * (g * v0))),
                  add_comm ((1 + g) + g * v0) (2 * (g * (g * v0)))]
              rw [m170_cancel_add_left_sub (2 * (g * (g * v0)))]
              rw [add_comm ((2 + 3 * g) * v0) (g * v0), add_comm (1 + g) (g * v0)]
              rw [m170_cancel_add_left_sub (g * v0)]
            let BigDen := 2 * (((1 + g) * (1 + g)) * (2 + 3 * g))
            have hBigPos : (0 : F) < BigDen :=
              OrderedField.mul_pos two_pos (OrderedField.mul_pos (OrderedField.mul_pos h1gPos h1gPos) hDenPos)
            have hBigNe : BigDen ≠ 0 := ne_of_gt hBigPos
            have hGapFact : v_hi - (Mphi - lam * v0) = (g * (d1 * d2)) / BigDen := by
              have hRew : v_hi - (Mphi - lam * v0) = lam * (v0 - u6) - (bmax - v_hi) := by
                unfold Mphi
                rw [sub_eq_add_neg v_hi _, neg_sub, sub_eq_add_neg (lam * v0) (bmax + lam * u6), neg_add]
                rw [add_comm (-bmax) (-(lam * u6)), ← add_assoc (lam * v0) (-(lam * u6)) (-bmax),
                    ← mul_neg lam u6, ← mul_add lam v0 (-u6), ← sub_eq_add_neg v0 u6]
                rw [add_comm v_hi (lam * (v0 - u6) + (-bmax)), add_assoc (lam * (v0 - u6)) (-bmax) v_hi]
                have hnb : (-bmax) + v_hi = -(bmax - v_hi) := by
                  rw [add_comm (-bmax) v_hi, ← sub_eq_add_neg v_hi bmax]
                  exact (neg_sub bmax v_hi).symm
                rw [hnb, ← sub_eq_add_neg]
              rw [hRew, hv0_sub_u6, hb_sub_vhi]
              apply Eq.symm
              apply m170_div_eq_of_mul_eq hBigNe
              rw [mul_sub BigDen (lam * (d1 / (2 * ((1 + g) * (1 + g))))) _]
              have hT1 : BigDen * (lam * (d1 / (2 * ((1 + g) * (1 + g))))) =
                  (2 + 3 * g) * (lam * d1) := by
                rw [m170_mul_div_assoc lam d1 _]
                unfold BigDen
                calc
                  (2 * (((1 + g) * (1 + g)) * (2 + 3 * g))) * ((lam * d1) / (2 * ((1 + g) * (1 + g))))
                    = (2 + 3 * g) * ((2 * ((1 + g) * (1 + g))) * ((lam * d1) / (2 * ((1 + g) * (1 + g))))) := by
                        rw [← mul_assoc 2 ((1 + g) * (1 + g)) (2 + 3 * g),
                            mul_comm (2 * ((1 + g) * (1 + g))) (2 + 3 * g),
                            mul_assoc (2 + 3 * g) (2 * ((1 + g) * (1 + g))) _]
                  _ = (2 + 3 * g) * (lam * d1) := by
                      rw [mul_div_cancel_left _ (mul_ne_zero two_ne_zero (mul_ne_zero h1gNe h1gNe))]
              have hT2 : BigDen * ((g * d1) / (2 * ((1 + g) * (2 + 3 * g)))) =
                  (1 + g) * (g * d1) := by
                unfold BigDen
                calc
                  (2 * (((1 + g) * (1 + g)) * (2 + 3 * g))) * ((g * d1) / (2 * ((1 + g) * (2 + 3 * g))))
                    = (1 + g) * ((2 * ((1 + g) * (2 + 3 * g))) * ((g * d1) / (2 * ((1 + g) * (2 + 3 * g))))) := by
                        rw [mul_assoc (1 + g) (1 + g) (2 + 3 * g),
                            ← mul_assoc 2 (1 + g) ((1 + g) * (2 + 3 * g)),
                            mul_comm 2 (1 + g), mul_assoc (1 + g) 2 ((1 + g) * (2 + 3 * g)),
                            mul_assoc (1 + g) (2 * ((1 + g) * (2 + 3 * g))) _]
                  _ = (1 + g) * (g * d1) := by
                      rw [mul_div_cancel_left _ (mul_ne_zero two_ne_zero (mul_ne_zero h1gNe hDenNe))]
              rw [hT1, hT2]
              rw [← mul_assoc (2 + 3 * g) lam d1, ← mul_assoc (1 + g) g d1, ← sub_mul _ _ d1]
              have hFactorLam : (2 + 3 * g) * lam - (1 + g) * g = g * d2 := by
                unfold lam d2
                rw [mul_comm (2 + 3 * g) (g * (1 - v0)), mul_assoc g (1 - v0) (2 + 3 * g),
                    mul_comm (1 + g) g, ← mul_sub g _ (1 + g)]
                rw [sub_mul 1 v0 (2 + 3 * g), one_mul, mul_comm v0 (2 + 3 * g)]
                -- Goal: `g * (((2 + 3 * g) - (2 + 3 * g) * v0) - (1 + g)) = g * ((1 + 2 * g) - (2 + 3 * g) * v0)`
                have hSubLin : ((2 + 3 * g) - (2 + 3 * g) * v0) - (1 + g) =
                    (1 + 2 * g) - (2 + 3 * g) * v0 := by
                  rw [sub_eq_add_neg ((2 + 3 * g) - (2 + 3 * g) * v0) (1 + g),
                      sub_eq_add_neg (2 + 3 * g) ((2 + 3 * g) * v0),
                      add_assoc (2 + 3 * g) (-((2 + 3 * g) * v0)) (-(1 + g)),
                      add_comm (-((2 + 3 * g) * v0)) (-(1 + g)),
                      ← add_assoc (2 + 3 * g) (-(1 + g)) _, ← sub_eq_add_neg (2 + 3 * g) (1 + g),
                      ← sub_eq_add_neg]
                  have h23_11 : (2 + 3 * g) - (1 + g) = 1 + 2 * g := by
                    have hSplit : (2 + 3 * g) = (1 + g) + (1 + 2 * g) := by
                      have h11 : (1 : F) + 1 = 2 := rfl
                      rw [add_add_add_comm 1 g 1 (2 * g), h11, m170_two_mul g, m170_three_mul g, add_comm g (g + g)]
                    rw [hSplit, add_comm (1 + g) (1 + 2 * g), add_sub_cancel]
                  rw [h23_11]
                rw [hSubLin]
              rw [hFactorLam, mul_assoc g d2 d1, mul_comm d2 d1]
            rw [hGapFact]
            exact m170_div_nonneg (mul_nonneg (le_of_lt hg) (mul_nonneg hd1_nn hd2_nn)) hBigPos
          exact hyst_le_trans hSfLe hMphiLe

-- ============================================================================
-- SIGNED-PARALLEL + H-BRIDGE NETWORKS & SERIES-PARALLEL LOOP DEFINITIONS
-- ============================================================================

/-- Unit polarity sign `+1` (`true`) or `-1` (`false`) for lossless 4-switch CMOS H-bridge
    terminal inversions. -/
def m170_signB {F : Type u} [OrderedField F] (b : Bool) : F :=
  match b with
  | true  => 1
  | false => -1

/-- General `n`-capacitor signed-parallel + H-bridge switching step:
    `active j = true` selects the subset merged in parallel after input H-bridge polarity
    selection `sIn j`, followed by output H-bridge polarity selection `sOut i`. -/
structure m170_SignedParStepN (n : Nat) where
  active : Fin n → Bool
  sIn    : Fin n → Bool
  sOut   : Fin n → Bool

/-- Operational KCL update for an `n`-capacitor signed-parallel + H-bridge step. -/
def m170_stepSignedParN {F : Type u} [OrderedField F] {n : Nat}
    (C : Fin n → F) (st : m170_SignedParStepN n) (V : Fin n → F) (i : Fin n) : F :=
  if st.active i = true then
    let C_act := finSum n (fun j => if st.active j = true then C j else 0)
    let Q_act := finSum n (fun j => if st.active j = true then C j * (m170_signB (st.sIn j) * V j) else 0)
    m170_signB (st.sOut i) * (Q_act / C_act)
  else
    m170_signB (st.sOut i) * V i

/-- Multi-step execution of an `n`-capacitor signed-parallel + H-bridge schedule. -/
def m170_runSignedParN {F : Type u} [OrderedField F] {n : Nat}
    (C : Fin n → F) : List (m170_SignedParStepN n) → (Fin n → F) → (Fin n → F)
  | [], V => V
  | st :: rest, V => m170_runSignedParN C rest (m170_stepSignedParN C st V)

/-- General 3-capacitor (`C_A, C_B, C_cat > 0`) signed-parallel + H-bridge topology selector. -/
inductive m170_SignedMergeKind3 where
  | flipOnly
  | ab
  | ac
  | bc
  | abc

/-- Complete 3-capacitor signed-parallel + H-bridge operation with arbitrary input/output
    H-bridge polarities on all three branches. -/
structure m170_SignedParOp3 where
  kind  : m170_SignedMergeKind3
  sInA  : Bool
  sInB  : Bool
  sInC  : Bool
  sOutA : Bool
  sOutB : Bool
  sOutC : Bool

/-- Operational KCL update for arbitrary 3-capacitor signed-parallel + H-bridge steps. -/
def m170_stepSignedPar3 {F : Type u} [OrderedField F]
    (CA CB CC : F) (op : m170_SignedParOp3) (s : m170_ThreeCapState F) : m170_ThreeCapState F :=
  let a := m170_signB op.sInA * s.va
  let b := m170_signB op.sInB * s.vb
  let c := m170_signB op.sInC * s.vc
  let oa := m170_signB op.sOutA
  let ob := m170_signB op.sOutB
  let oc := m170_signB op.sOutC
  match op.kind with
  | .flipOnly => { va := oa * a, vb := ob * b, vc := oc * c }
  | .ab =>
      let u := (CA * a + CB * b) / (CA + CB)
      { va := oa * u, vb := ob * u, vc := oc * c }
  | .ac =>
      let u := (CA * a + CC * c) / (CA + CC)
      { va := oa * u, vb := ob * b, vc := oc * u }
  | .bc =>
      let u := (CB * b + CC * c) / (CB + CC)
      { va := oa * a, vb := ob * u, vc := oc * u }
  | .abc =>
      let u := ((CA * a + CB * b) + CC * c) / ((CA + CB) + CC)
      { va := oa * u, vb := ob * u, vc := oc * u }

/-- Multi-step execution of a 3-capacitor signed-parallel + H-bridge word. -/
def m170_runSignedPar3 {F : Type u} [OrderedField F]
    (CA CB CC : F) : List m170_SignedParOp3 → m170_ThreeCapState F → m170_ThreeCapState F
  | [], s => s
  | op :: rest, s => m170_runSignedPar3 CA CB CC rest (m170_stepSignedPar3 CA CB CC op s)

/-- All possible passive 2-capacitor resistive-switch + H-bridge topologies on `(C_A, C_B)`:
    either open/polarity-flip (`merged = false`) or closed 2-capacitor KVL/KCL loop (`merged = true`,
    covering parallel, anti-parallel, and 2-branch series loops identically). -/
structure m170_TwoCapPassiveOp where
  merged : Bool
  sInA   : Bool
  sInB   : Bool
  sOutA  : Bool
  sOutB  : Bool

/-- Operational KCL update for a 2-capacitor passive network. -/
def m170_stepTwoCapPassive {F : Type u} [OrderedField F]
    (CA CB : F) (op : m170_TwoCapPassiveOp) (p : F × F) : F × F :=
  let a := m170_signB op.sInA * p.1
  let b := m170_signB op.sInB * p.2
  if op.merged = true then
    let u := (CA * a + CB * b) / (CA + CB)
    (m170_signB op.sOutA * u, m170_signB op.sOutB * u)
  else
    (m170_signB op.sOutA * a, m170_signB op.sOutB * b)

/-- Multi-step execution of a 2-capacitor passive switching word. -/
def m170_runTwoCapPassive {F : Type u} [OrderedField F]
    (CA CB : F) : List m170_TwoCapPassiveOp → (F × F) → (F × F)
  | [], p => p
  | op :: rest, p => m170_runTwoCapPassive CA CB rest (m170_stepTwoCapPassive CA CB op p)

/-- Equivalent series capacitance `C_eq = (CA * CB * CC) / ((CA * CB + CB * CC) + CC * CA)`
    of a 3-capacitor series KVL loop. -/
def m170_seriesCeq3 {F : Type u} [OrderedField F] (CA CB CC : F) : F :=
  ((CA * CB) * CC) / (((CA * CB) + (CB * CC)) + (CC * CA))

/-- Operational 3-branch passive series-loop KCL/KVL equilibrium operator:
    connecting `(C_A, C_B, C_C)` in a single closed resistive loop with branch orientations
    `(sA, sB, sC)` circulates charge `q = C_eq * (sA * va + sB * vb + sC * vc)` until
    loop KVL `sA * va' + sB * vb' + sC * vc' = 0` holds at zero steady-state loop current. -/
def m170_stepLoop3 {F : Type u} [OrderedField F]
    (CA CB CC sA sB sC : F) (s : m170_ThreeCapState F) : m170_ThreeCapState F :=
  let ceq := m170_seriesCeq3 CA CB CC
  let q := ceq * ((sA * s.va + sB * s.vb) + sC * s.vc)
  { va := s.va - (sA * q) / CA
    vb := s.vb - (sB * q) / CB
    vc := s.vc - (sC * q) / CC }

/-- Total weighted 3-capacitor stored electrostatic energy
    `((CA * va^2 + CB * vb^2) + CC * vc^2) / 2`. -/
def m170_weightedEnergy3 {F : Type u} [OrderedField F]
    (CA CB CC : F) (s : m170_ThreeCapState F) : F :=
  ((CA * sq s.va + CB * sq s.vb) + CC * sq s.vc) / 2

-- ============================================================================
-- PRIVATE HELPERS FOR THEOREMS 7, 8, 9
-- ============================================================================

private theorem m170_signB_sq {F : Type u} [OrderedField F] (b : Bool) :
    sq (m170_signB b : F) = 1 := by
  cases b with
  | true =>
    show (1 : F) * 1 = 1
    exact one_mul 1
  | false =>
    show (-(1 : F)) * (-1) = 1
    rw [neg_mul_neg, one_mul]

private theorem m170_signB_box {F : Type u} [OrderedField F]
    (b : Bool) {x M : F} (hlo : -M ≤ x) (hhi : x ≤ M) :
    -M ≤ m170_signB b * x ∧ m170_signB b * x ≤ M := by
  cases b with
  | true =>
    show -M ≤ (1 : F) * x ∧ (1 : F) * x ≤ M
    rw [one_mul]
    exact ⟨hlo, hhi⟩
  | false =>
    show -M ≤ (-(1 : F)) * x ∧ (-(1 : F)) * x ≤ M
    have hnx : (-(1 : F)) * x = -x := by rw [neg_mul, one_mul]
    rw [hnx]
    have h1 := hyst_neg_le_neg hhi
    have h2 := hyst_neg_le_neg hlo
    rw [neg_neg] at h2
    exact ⟨h1, h2⟩

private theorem m170_signB_strict_box {F : Type u} [OrderedField F]
    (b : Bool) {x B : F} (hlo : -B < x) (hhi : x < B) :
    -B < m170_signB b * x ∧ m170_signB b * x < B := by
  cases b with
  | true =>
    show -B < (1 : F) * x ∧ (1 : F) * x < B
    rw [one_mul]
    exact ⟨hlo, hhi⟩
  | false =>
    show -B < (-(1 : F)) * x ∧ (-(1 : F)) * x < B
    have hnx : (-(1 : F)) * x = -x := by rw [neg_mul, one_mul]
    rw [hnx]
    have h1 : -B < -x := by
      apply lt_of_sub_pos
      have hs : (-x) - (-B) = B - x := by
        rw [sub_eq_add_neg (-x) (-B), neg_neg, add_comm (-x) B, ← sub_eq_add_neg]
      rw [hs]
      exact sub_pos_of_lt hhi
    have h2 : -x < B := by
      apply lt_of_sub_pos
      have hs : B - (-x) = x - (-B) := by
        rw [sub_eq_add_neg B (-x), neg_neg, add_comm B x, sub_eq_add_neg x (-B), neg_neg]
      rw [hs]
      exact sub_pos_of_lt hlo
    exact ⟨h1, h2⟩

private theorem m170_pair_avg_box {F : Type u} [OrderedField F]
    {c1 c2 a b M : F} (hc1 : (0 : F) < c1) (hc2 : (0 : F) < c2)
    (ha_lo : -M ≤ a) (ha_hi : a ≤ M) (hb_lo : -M ≤ b) (hb_hi : b ≤ M) :
    -M ≤ (c1 * a + c2 * b) / (c1 + c2) ∧ (c1 * a + c2 * b) / (c1 + c2) ≤ M := by
  have hden : (0 : F) < c1 + c2 := add_pos hc1 hc2
  constructor
  · apply m170_le_div_of_mul_le hden
    rw [add_mul c1 c2 (-M), mul_neg, mul_neg]
    have t1 : -(c1 * M) ≤ c1 * a := by
      rw [← mul_neg c1 M]
      exact m170_mul_le_mul_of_nonneg_left ha_lo (le_of_lt hc1)
    have t2 : -(c2 * M) ≤ c2 * b := by
      rw [← mul_neg c2 M]
      exact m170_mul_le_mul_of_nonneg_left hb_lo (le_of_lt hc2)
    exact hyst_add_le_add t1 t2
  · apply m170_div_le_of_le_mul hden
    rw [add_mul c1 c2 M]
    exact hyst_add_le_add
      (m170_mul_le_mul_of_nonneg_left ha_hi (le_of_lt hc1))
      (m170_mul_le_mul_of_nonneg_left hb_hi (le_of_lt hc2))

private theorem m170_finSum_le {F : Type u} [OrderedField F] :
    ∀ (n : Nat) (f g : Fin n → F),
      (∀ j : Fin n, f j ≤ g j) → finSum n f ≤ finSum n g
  | 0, _, _, _ => le_refl 0
  | n + 1, f, g, hfg =>
      hyst_add_le_add
        (m170_finSum_le n (fun i => f (castSuccFin i)) (fun i => g (castSuccFin i))
          (fun i => hfg (castSuccFin i)))
        (hfg (lastFin n))

private theorem m170_finSum_mul_right {F : Type u} [OrderedField F] :
    ∀ (n : Nat) (f : Fin n → F) (c : F),
      finSum n (fun j => f j * c) = finSum n f * c
  | 0, _, c => (zero_mul c).symm
  | n + 1, f, c => by
      show finSum n (fun i => f (castSuccFin i) * c) + f (lastFin n) * c =
           (finSum n (fun i => f (castSuccFin i)) + f (lastFin n)) * c
      rw [m170_finSum_mul_right n, add_mul]

-- ============================================================================
-- THEOREM 7: SIGNED-PARALLEL + H-BRIDGE ℓ_∞ NO-MAGNIFICATION BARRIER
-- ============================================================================
/-- **Theorem 7 (`m170_signed_parallel_hbridge_linf_no_magnification`)**:
    Without a 3-branch series KVL loop, passive parallel merges + lossless 4-MOSFET H-bridge
    polarity inversions can **never** achieve over-unity voltage magnification:
    1. **Arbitrary `n`-Capacitor Box Invariance (Including Arbitrary `K` Vacuum `0 V` or
       Cold Sub-Ceiling Catalysts)**: For any `n` capacitors `C : Fin n → F` (`∀ i, 0 < C i`),
       any `M : F`, and any finite schedule `ops : List (m170_SignedParStepN n)`, if every
       capacitor starts in `[-M, M]`, every capacitor remains in `[-M, M]`!
    2. **Arbitrary-Voltage Cyclic Catalyst Exclusion (`|V_cat(0)|` Unrestricted)**: On
       `(CA, CB, CC > 0)`, even if `C_cat` is pre-charged to an arbitrarily large voltage
       `|V_cat(0)| ≫ M`, strict cyclic magnitude restoration `sq sf.vc = sq s0.vc`
       (`V_cat(L) = ±V_cat(0)`) forces `-M ≤ sf.va ≤ M` and `-M ≤ sf.vb ≤ M`! -/
theorem m170_signed_parallel_hbridge_linf_no_magnification {F : Type u} [OrderedField F] :
    (∀ (n : Nat) (C : Fin n → F) (M : F) (ops : List (m170_SignedParStepN n)) (V0 : Fin n → F),
      (∀ i : Fin n, (0 : F) < C i) →
      (∀ i : Fin n, -M ≤ V0 i ∧ V0 i ≤ M) →
      (∀ i : Fin n, -M ≤ m170_runSignedParN C ops V0 i ∧ m170_runSignedParN C ops V0 i ≤ M)) ∧
    (∀ (CA CB CC M : F) (ops : List m170_SignedParOp3) (s0 : m170_ThreeCapState F),
      (0 : F) < CA → (0 : F) < CB → (0 : F) < CC → (0 : F) ≤ M →
      -M ≤ s0.va → s0.va ≤ M → -M ≤ s0.vb → s0.vb ≤ M →
      sq (m170_runSignedPar3 CA CB CC ops s0).vc = sq s0.vc →
        -M ≤ (m170_runSignedPar3 CA CB CC ops s0).va ∧
        (m170_runSignedPar3 CA CB CC ops s0).va ≤ M ∧
        -M ≤ (m170_runSignedPar3 CA CB CC ops s0).vb ∧
        (m170_runSignedPar3 CA CB CC ops s0).vb ≤ M) := by
  -- Part 1: Arbitrary `n`-branch `[-M, M]^n` invariance
  have hPart1Step : ∀ (n : Nat) (C : Fin n → F) (M : F) (st : m170_SignedParStepN n) (V : Fin n → F),
      (∀ i : Fin n, (0 : F) < C i) →
      (∀ i : Fin n, -M ≤ V i ∧ V i ≤ M) →
      (∀ i : Fin n, -M ≤ m170_stepSignedParN C st V i ∧ m170_stepSignedParN C st V i ≤ M) := by
    intro n C M st V hC hV i
    unfold m170_stepSignedParN
    cases hAct : st.active i with
    | false =>
      have hNot : ¬ (false = true) := fun h => Bool.noConfusion h
      rw [if_neg hNot]
      exact m170_signB_box (st.sOut i) (hV i).1 (hV i).2
    | true =>
      rw [if_pos rfl]
      let fC : Fin n → F := fun j => if st.active j = true then C j else 0
      let fQ : Fin n → F := fun j => if st.active j = true then C j * (m170_signB (st.sIn j) * V j) else 0
      have hfC_nn : ∀ j : Fin n, (0 : F) ≤ fC j := by
        intro j
        unfold fC
        cases st.active j with
        | false =>
          have hNot : ¬ (false = true) := fun h => Bool.noConfusion h
          rw [if_neg hNot]
          exact le_refl 0
        | true =>
          rw [if_pos rfl]
          exact le_of_lt (hC j)
      have hfC_i : (0 : F) < fC i := by
        unfold fC
        rw [hAct, if_pos rfl]
        exact hC i
      have hCact_pos : (0 : F) < finSum n fC :=
        finSum_pos_of_pos_at n fC hfC_nn i hfC_i
      have hQ_hi : finSum n fQ ≤ finSum n fC * M := by
        rw [← m170_finSum_mul_right n fC M]
        apply m170_finSum_le
        intro j
        unfold fQ fC
        cases st.active j with
        | false =>
          have hNot : ¬ (false = true) := fun h => Bool.noConfusion h
          rw [if_neg hNot, if_neg hNot, zero_mul]
          exact le_refl 0
        | true =>
          rw [if_pos rfl, if_pos rfl]
          exact m170_mul_le_mul_of_nonneg_left
            (m170_signB_box (st.sIn j) (hV j).1 (hV j).2).2 (le_of_lt (hC j))
      have hQ_lo : finSum n fC * (-M) ≤ finSum n fQ := by
        rw [← m170_finSum_mul_right n fC (-M)]
        apply m170_finSum_le
        intro j
        unfold fQ fC
        cases st.active j with
        | false =>
          have hNot : ¬ (false = true) := fun h => Bool.noConfusion h
          rw [if_neg hNot, if_neg hNot, zero_mul]
          exact le_refl 0
        | true =>
          rw [if_pos rfl, if_pos rfl]
          exact m170_mul_le_mul_of_nonneg_left
            (m170_signB_box (st.sIn j) (hV j).1 (hV j).2).1 (le_of_lt (hC j))
      rw [mul_neg] at hQ_lo
      have hAvg_hi : finSum n fQ / finSum n fC ≤ M :=
        m170_div_le_of_le_mul hCact_pos hQ_hi
      have hAvg_lo : -M ≤ finSum n fQ / finSum n fC := by
        apply m170_le_div_of_mul_le hCact_pos
        rw [mul_neg]
        exact hQ_lo
      exact m170_signB_box (st.sOut i) hAvg_lo hAvg_hi

  have hPart1 : ∀ (n : Nat) (C : Fin n → F) (M : F) (ops : List (m170_SignedParStepN n)) (V0 : Fin n → F),
      (∀ i : Fin n, (0 : F) < C i) →
      (∀ i : Fin n, -M ≤ V0 i ∧ V0 i ≤ M) →
      (∀ i : Fin n, -M ≤ m170_runSignedParN C ops V0 i ∧ m170_runSignedParN C ops V0 i ≤ M) := by
    intro n C M ops
    induction ops with
    | nil =>
      intro V0 _ hV0
      exact hV0
    | cons st rest ih =>
      intro V0 hC hV0
      exact ih (m170_stepSignedParN C st V0) hC (hPart1Step n C M st V0 hC hV0)

  -- Part 2: 3-Branch arbitrary-voltage cyclic catalyst `[-M, M]` confinement
  have hStep3Box : ∀ (CA CB CC B : F) (op : m170_SignedParOp3) (s : m170_ThreeCapState F),
      (0 : F) < CA → (0 : F) < CB → (0 : F) < CC →
      -B ≤ s.va → s.va ≤ B → -B ≤ s.vb → s.vb ≤ B → -B ≤ s.vc → s.vc ≤ B →
      -B ≤ (m170_stepSignedPar3 CA CB CC op s).va ∧ (m170_stepSignedPar3 CA CB CC op s).va ≤ B ∧
      -B ≤ (m170_stepSignedPar3 CA CB CC op s).vb ∧ (m170_stepSignedPar3 CA CB CC op s).vb ≤ B ∧
      -B ≤ (m170_stepSignedPar3 CA CB CC op s).vc ∧ (m170_stepSignedPar3 CA CB CC op s).vc ≤ B := by
    intro CA CB CC B op s hCA hCB hCC ha1 ha2 hb1 hb2 hc1 hc2
    have hA := m170_signB_box op.sInA ha1 ha2
    have hB := m170_signB_box op.sInB hb1 hb2
    have hC := m170_signB_box op.sInC hc1 hc2
    unfold m170_stepSignedPar3
    cases op.kind with
    | flipOnly =>
      have oA := m170_signB_box op.sOutA hA.1 hA.2
      have oB := m170_signB_box op.sOutB hB.1 hB.2
      have oC := m170_signB_box op.sOutC hC.1 hC.2
      exact ⟨oA.1, oA.2, oB.1, oB.2, oC.1, oC.2⟩
    | ab =>
      have hU := m170_pair_avg_box hCA hCB hA.1 hA.2 hB.1 hB.2
      have oA := m170_signB_box op.sOutA hU.1 hU.2
      have oB := m170_signB_box op.sOutB hU.1 hU.2
      have oC := m170_signB_box op.sOutC hC.1 hC.2
      exact ⟨oA.1, oA.2, oB.1, oB.2, oC.1, oC.2⟩
    | ac =>
      have hU := m170_pair_avg_box hCA hCC hA.1 hA.2 hC.1 hC.2
      have oA := m170_signB_box op.sOutA hU.1 hU.2
      have oB := m170_signB_box op.sOutB hB.1 hB.2
      have oC := m170_signB_box op.sOutC hU.1 hU.2
      exact ⟨oA.1, oA.2, oB.1, oB.2, oC.1, oC.2⟩
    | bc =>
      have hU := m170_pair_avg_box hCB hCC hB.1 hB.2 hC.1 hC.2
      have oA := m170_signB_box op.sOutA hA.1 hA.2
      have oB := m170_signB_box op.sOutB hU.1 hU.2
      have oC := m170_signB_box op.sOutC hU.1 hU.2
      exact ⟨oA.1, oA.2, oB.1, oB.2, oC.1, oC.2⟩
    | abc =>
      have hAB := m170_pair_avg_box hCA hCB hA.1 hA.2 hB.1 hB.2
      have hU := m170_pair_avg_box (add_pos hCA hCB) hCC hAB.1 hAB.2 hC.1 hC.2
      have hEqU : ((CA + CB) * ((CA * (m170_signB op.sInA * s.va) + CB * (m170_signB op.sInB * s.vb)) / (CA + CB)) +
          CC * (m170_signB op.sInC * s.vc)) / ((CA + CB) + CC) =
          ((CA * (m170_signB op.sInA * s.va) + CB * (m170_signB op.sInB * s.vb)) +
          CC * (m170_signB op.sInC * s.vc)) / ((CA + CB) + CC) := by
        rw [mul_div_cancel_left _ (ne_of_gt (add_pos hCA hCB))]
      rw [hEqU] at hU
      have oA := m170_signB_box op.sOutA hU.1 hU.2
      have oB := m170_signB_box op.sOutB hU.1 hU.2
      have oC := m170_signB_box op.sOutC hU.1 hU.2
      exact ⟨oA.1, oA.2, oB.1, oB.2, oC.1, oC.2⟩

  have hRun3Box : ∀ (CA CB CC B : F) (ops : List m170_SignedParOp3) (s : m170_ThreeCapState F),
      (0 : F) < CA → (0 : F) < CB → (0 : F) < CC →
      -B ≤ s.va → s.va ≤ B → -B ≤ s.vb → s.vb ≤ B → -B ≤ s.vc → s.vc ≤ B →
      -B ≤ (m170_runSignedPar3 CA CB CC ops s).va ∧ (m170_runSignedPar3 CA CB CC ops s).va ≤ B ∧
      -B ≤ (m170_runSignedPar3 CA CB CC ops s).vb ∧ (m170_runSignedPar3 CA CB CC ops s).vb ≤ B ∧
      -B ≤ (m170_runSignedPar3 CA CB CC ops s).vc ∧ (m170_runSignedPar3 CA CB CC ops s).vc ≤ B := by
    intro CA CB CC B ops
    induction ops with
    | nil =>
      intro s _ _ _ ha1 ha2 hb1 hb2 hc1 hc2
      exact ⟨ha1, ha2, hb1, hb2, hc1, hc2⟩
    | cons op rest ih =>
      intro s hCA hCB hCC ha1 ha2 hb1 hb2 hc1 hc2
      have h1 := hStep3Box CA CB CC B op s hCA hCB hCC ha1 ha2 hb1 hb2 hc1 hc2
      exact ih _ hCA hCB hCC h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1 h1.2.2.2.2.2

  -- Strict open box `(-B, B)^3` invariance for excluding `|V_cat(0)| = B > M`:
  have hPairStrict : ∀ {c1 c2 a b B : F},
      (0 : F) < c1 → (0 : F) < c2 →
      -B < a → a < B → -B ≤ b → b ≤ B →
      -B < (c1 * a + c2 * b) / (c1 + c2) ∧ (c1 * a + c2 * b) / (c1 + c2) < B := by
    intro c1 c2 a b B hc1 hc2 ha1 ha2 hb1 hb2
    have hden : (0 : F) < c1 + c2 := add_pos hc1 hc2
    have hAddLtLe : ∀ {x1 y1 x2 y2 : F}, x1 < y1 → x2 ≤ y2 → x1 + x2 < y1 + y2 := by
      intro x1 y1 x2 y2 h1 h2
      have p1 : x1 + x2 < y1 + x2 := by
        rw [add_comm x1 x2, add_comm y1 x2]
        exact OrderedField.add_lt_add_left h1 x2
      cases (le_iff_lt_or_eq x2 y2).mp h2 with
      | inl hlt => exact OrderedField.lt_trans p1 (OrderedField.add_lt_add_left hlt y1)
      | inr heq => rw [← heq]; exact p1
    constructor
    · apply m170_lt_div_of_mul_lt hden
      rw [add_mul c1 c2 (-B)]
      have t1 : c1 * (-B) < c1 * a := mul_lt_mul_of_pos_left ha1 hc1
      have t2 : c2 * (-B) ≤ c2 * b := m170_mul_le_mul_of_nonneg_left hb1 (le_of_lt hc2)
      exact hAddLtLe t1 t2
    · apply m170_div_lt_of_lt_mul hden
      rw [add_mul c1 c2 B]
      exact hAddLtLe (mul_lt_mul_of_pos_left ha2 hc1)
        (m170_mul_le_mul_of_nonneg_left hb2 (le_of_lt hc2))

  have hRun3Strict : ∀ (CA CB CC B : F) (ops : List m170_SignedParOp3) (s : m170_ThreeCapState F),
      (0 : F) < CA → (0 : F) < CB → (0 : F) < CC →
      -B < s.va → s.va < B → -B < s.vb → s.vb < B → -B < s.vc → s.vc < B →
      -B < (m170_runSignedPar3 CA CB CC ops s).vc ∧ (m170_runSignedPar3 CA CB CC ops s).vc < B := by
    intro CA CB CC B ops
    induction ops with
    | nil =>
      intro s _ _ _ _ _ _ _ hc1 hc2
      exact ⟨hc1, hc2⟩
    | cons op rest ih =>
      intro s hCA hCB hCC ha1 ha2 hb1 hb2 hc1 hc2
      have hA := m170_signB_strict_box op.sInA ha1 ha2
      have hB := m170_signB_strict_box op.sInB hb1 hb2
      have hC := m170_signB_strict_box op.sInC hc1 hc2
      cases hKind : op.kind with
      | flipOnly =>
        have oA := m170_signB_strict_box op.sOutA hA.1 hA.2
        have oB := m170_signB_strict_box op.sOutB hB.1 hB.2
        have oC := m170_signB_strict_box op.sOutC hC.1 hC.2
        have hs1 : m170_stepSignedPar3 CA CB CC op s =
            { va := m170_signB op.sOutA * (m170_signB op.sInA * s.va)
              vb := m170_signB op.sOutB * (m170_signB op.sInB * s.vb)
              vc := m170_signB op.sOutC * (m170_signB op.sInC * s.vc) } := by
          unfold m170_stepSignedPar3
          rw [hKind]
        change -B < (m170_runSignedPar3 CA CB CC rest (m170_stepSignedPar3 CA CB CC op s)).vc ∧
               (m170_runSignedPar3 CA CB CC rest (m170_stepSignedPar3 CA CB CC op s)).vc < B
        rw [hs1]
        exact ih _ hCA hCB hCC oA.1 oA.2 oB.1 oB.2 oC.1 oC.2
      | ab =>
        have hU := hPairStrict hCA hCB hA.1 hA.2 (le_of_lt hB.1) (le_of_lt hB.2)
        have oA := m170_signB_strict_box op.sOutA hU.1 hU.2
        have oB := m170_signB_strict_box op.sOutB hU.1 hU.2
        have oC := m170_signB_strict_box op.sOutC hC.1 hC.2
        have hs1 : m170_stepSignedPar3 CA CB CC op s =
            { va := m170_signB op.sOutA * ((CA * (m170_signB op.sInA * s.va) + CB * (m170_signB op.sInB * s.vb)) / (CA + CB))
              vb := m170_signB op.sOutB * ((CA * (m170_signB op.sInA * s.va) + CB * (m170_signB op.sInB * s.vb)) / (CA + CB))
              vc := m170_signB op.sOutC * (m170_signB op.sInC * s.vc) } := by
          unfold m170_stepSignedPar3
          rw [hKind]
        change -B < (m170_runSignedPar3 CA CB CC rest (m170_stepSignedPar3 CA CB CC op s)).vc ∧
               (m170_runSignedPar3 CA CB CC rest (m170_stepSignedPar3 CA CB CC op s)).vc < B
        rw [hs1]
        exact ih _ hCA hCB hCC oA.1 oA.2 oB.1 oB.2 oC.1 oC.2
      | ac =>
        have hU := hPairStrict hCA hCC hA.1 hA.2 (le_of_lt hC.1) (le_of_lt hC.2)
        have oA := m170_signB_strict_box op.sOutA hU.1 hU.2
        have oB := m170_signB_strict_box op.sOutB hB.1 hB.2
        have oC := m170_signB_strict_box op.sOutC hU.1 hU.2
        have hs1 : m170_stepSignedPar3 CA CB CC op s =
            { va := m170_signB op.sOutA * ((CA * (m170_signB op.sInA * s.va) + CC * (m170_signB op.sInC * s.vc)) / (CA + CC))
              vb := m170_signB op.sOutB * (m170_signB op.sInB * s.vb)
              vc := m170_signB op.sOutC * ((CA * (m170_signB op.sInA * s.va) + CC * (m170_signB op.sInC * s.vc)) / (CA + CC)) } := by
          unfold m170_stepSignedPar3
          rw [hKind]
        change -B < (m170_runSignedPar3 CA CB CC rest (m170_stepSignedPar3 CA CB CC op s)).vc ∧
               (m170_runSignedPar3 CA CB CC rest (m170_stepSignedPar3 CA CB CC op s)).vc < B
        rw [hs1]
        exact ih _ hCA hCB hCC oA.1 oA.2 oB.1 oB.2 oC.1 oC.2
      | bc =>
        have hU := hPairStrict hCB hCC hB.1 hB.2 (le_of_lt hC.1) (le_of_lt hC.2)
        have oA := m170_signB_strict_box op.sOutA hA.1 hA.2
        have oB := m170_signB_strict_box op.sOutB hU.1 hU.2
        have oC := m170_signB_strict_box op.sOutC hU.1 hU.2
        have hs1 : m170_stepSignedPar3 CA CB CC op s =
            { va := m170_signB op.sOutA * (m170_signB op.sInA * s.va)
              vb := m170_signB op.sOutB * ((CB * (m170_signB op.sInB * s.vb) + CC * (m170_signB op.sInC * s.vc)) / (CB + CC))
              vc := m170_signB op.sOutC * ((CB * (m170_signB op.sInB * s.vb) + CC * (m170_signB op.sInC * s.vc)) / (CB + CC)) } := by
          unfold m170_stepSignedPar3
          rw [hKind]
        change -B < (m170_runSignedPar3 CA CB CC rest (m170_stepSignedPar3 CA CB CC op s)).vc ∧
               (m170_runSignedPar3 CA CB CC rest (m170_stepSignedPar3 CA CB CC op s)).vc < B
        rw [hs1]
        exact ih _ hCA hCB hCC oA.1 oA.2 oB.1 oB.2 oC.1 oC.2
      | abc =>
        have hAB := hPairStrict hCA hCB hA.1 hA.2 (le_of_lt hB.1) (le_of_lt hB.2)
        have hU := hPairStrict (add_pos hCA hCB) hCC hAB.1 hAB.2 (le_of_lt hC.1) (le_of_lt hC.2)
        have hEqU : ((CA + CB) * ((CA * (m170_signB op.sInA * s.va) + CB * (m170_signB op.sInB * s.vb)) / (CA + CB)) +
            CC * (m170_signB op.sInC * s.vc)) / ((CA + CB) + CC) =
            ((CA * (m170_signB op.sInA * s.va) + CB * (m170_signB op.sInB * s.vb)) +
            CC * (m170_signB op.sInC * s.vc)) / ((CA + CB) + CC) := by
          rw [mul_div_cancel_left _ (ne_of_gt (add_pos hCA hCB))]
        rw [hEqU] at hU
        have oA := m170_signB_strict_box op.sOutA hU.1 hU.2
        have oB := m170_signB_strict_box op.sOutB hU.1 hU.2
        have oC := m170_signB_strict_box op.sOutC hU.1 hU.2
        have hs1 : m170_stepSignedPar3 CA CB CC op s =
            { va := m170_signB op.sOutA * (((CA * (m170_signB op.sInA * s.va) + CB * (m170_signB op.sInB * s.vb)) + CC * (m170_signB op.sInC * s.vc)) / ((CA + CB) + CC))
              vb := m170_signB op.sOutB * (((CA * (m170_signB op.sInA * s.va) + CB * (m170_signB op.sInB * s.vb)) + CC * (m170_signB op.sInC * s.vc)) / ((CA + CB) + CC))
              vc := m170_signB op.sOutC * (((CA * (m170_signB op.sInA * s.va) + CB * (m170_signB op.sInB * s.vb)) + CC * (m170_signB op.sInC * s.vc)) / ((CA + CB) + CC)) } := by
          unfold m170_stepSignedPar3
          rw [hKind]
        change -B < (m170_runSignedPar3 CA CB CC rest (m170_stepSignedPar3 CA CB CC op s)).vc ∧
               (m170_runSignedPar3 CA CB CC rest (m170_stepSignedPar3 CA CB CC op s)).vc < B
        rw [hs1]
        exact ih _ hCA hCB hCC oA.1 oA.2 oB.1 oB.2 oC.1 oC.2

  -- Inductive exclusion when `M < B` and `sq s.vc = sq B`:
  have hHighCatExclude : ∀ (CA CB CC M B : F) (ops : List m170_SignedParOp3) (s : m170_ThreeCapState F),
      (0 : F) < CA → (0 : F) < CB → (0 : F) < CC → (0 : F) ≤ M → M < B →
      -M ≤ s.va → s.va ≤ M → -M ≤ s.vb → s.vb ≤ M →
      -B ≤ s.vc → s.vc ≤ B → sq s.vc = sq B →
      sq (m170_runSignedPar3 CA CB CC ops s).vc = sq B →
      -M ≤ (m170_runSignedPar3 CA CB CC ops s).va ∧
      (m170_runSignedPar3 CA CB CC ops s).va ≤ M ∧
      -M ≤ (m170_runSignedPar3 CA CB CC ops s).vb ∧
      (m170_runSignedPar3 CA CB CC ops s).vb ≤ M := by
    intro CA CB CC M B ops
    induction ops with
    | nil =>
      intro s _ _ _ _ _ ha1 ha2 hb1 hb2 _ _ _ _
      exact ⟨ha1, ha2, hb1, hb2⟩
    | cons op rest ih =>
      intro s hCA hCB hCC hM hMB ha1 ha2 hb1 hb2 hc1 hc2 hSqC hSqEnd
      have hNegBM : -B < -M := by
        apply lt_of_sub_pos
        have hs : (-M) - (-B) = B - M := by
          rw [sub_eq_add_neg (-M) (-B), neg_neg, add_comm (-M) B, ← sub_eq_add_neg]
        rw [hs]
        exact sub_pos_of_lt hMB
      have hStrictM : ∀ {x : F}, -M ≤ x → x ≤ M → -B < x ∧ x < B := by
        intro x hx1 hx2
        have lo : -B < x := by
          cases (le_iff_lt_or_eq (-M) x).mp hx1 with
          | inl hlt => exact OrderedField.lt_trans hNegBM hlt
          | inr heq => rw [← heq]; exact hNegBM
        have hi : x < B := by
          cases (le_iff_lt_or_eq x M).mp hx2 with
          | inl hlt => exact OrderedField.lt_trans hlt hMB
          | inr heq => rw [heq]; exact hMB
        exact ⟨lo, hi⟩
      have hA_M := m170_signB_box op.sInA ha1 ha2
      have hB_M := m170_signB_box op.sInB hb1 hb2
      have hA_B := hStrictM hA_M.1 hA_M.2
      have hB_B := hStrictM hB_M.1 hB_M.2
      have hC_B := m170_signB_box op.sInC hc1 hc2
      have hSqSign : ∀ (b : Bool) (x : F), sq (m170_signB b * x) = sq x := by
        intro b x
        unfold sq
        rw [mul_mul_mul_comm (m170_signB b) x (m170_signB b) x]
        have hsb := m170_signB_sq (F := F) b
        unfold sq at hsb
        rw [hsb, one_mul]
      have hContraOfStrict : ∀ {x : F}, -B < x → x < B → sq x = sq B → False := by
        intro x hx1 hx2 hSqEq
        have hPos1 : (0 : F) < B - x := sub_pos_of_lt hx2
        have hPos2 : (0 : F) < B + x := by
          have hp := sub_pos_of_lt hx1
          rw [sub_eq_add_neg x (-B), neg_neg, add_comm x B] at hp
          exact hp
        have hProd : (0 : F) < (B - x) * (B + x) := OrderedField.mul_pos hPos1 hPos2
        have hDiffSq : (B - x) * (B + x) = sq B - sq x := by
          unfold sq
          rw [sub_mul B x (B + x), mul_add B B x, mul_add x B x, mul_comm x B]
          rw [add_comm (B * B) (B * x), m170_cancel_add_left_sub (B * x) (B * B) (x * x)]
        rw [hDiffSq, hSqEq, sub_self] at hProd
        exact OrderedField.lt_irrefl 0 hProd

      cases hKind : op.kind with
      | flipOnly =>
        have oA := m170_signB_box op.sOutA hA_M.1 hA_M.2
        have oB := m170_signB_box op.sOutB hB_M.1 hB_M.2
        have oC := m170_signB_box op.sOutC hC_B.1 hC_B.2
        have hs1 : m170_stepSignedPar3 CA CB CC op s =
            { va := m170_signB op.sOutA * (m170_signB op.sInA * s.va)
              vb := m170_signB op.sOutB * (m170_signB op.sInB * s.vb)
              vc := m170_signB op.sOutC * (m170_signB op.sInC * s.vc) } := by
          unfold m170_stepSignedPar3; rw [hKind]
        have hSq1 : sq (m170_signB op.sOutC * (m170_signB op.sInC * s.vc)) = sq B := by
          rw [hSqSign, hSqSign, hSqC]
        unfold m170_runSignedPar3 at hSqEnd ⊢
        rw [hs1] at hSqEnd ⊢
        exact ih _ hCA hCB hCC hM hMB oA.1 oA.2 oB.1 oB.2 oC.1 oC.2 hSq1 hSqEnd
      | ab =>
        have hU := m170_pair_avg_box hCA hCB hA_M.1 hA_M.2 hB_M.1 hB_M.2
        have oA := m170_signB_box op.sOutA hU.1 hU.2
        have oB := m170_signB_box op.sOutB hU.1 hU.2
        have oC := m170_signB_box op.sOutC hC_B.1 hC_B.2
        have hs1 : m170_stepSignedPar3 CA CB CC op s =
            { va := m170_signB op.sOutA * ((CA * (m170_signB op.sInA * s.va) + CB * (m170_signB op.sInB * s.vb)) / (CA + CB))
              vb := m170_signB op.sOutB * ((CA * (m170_signB op.sInA * s.va) + CB * (m170_signB op.sInB * s.vb)) / (CA + CB))
              vc := m170_signB op.sOutC * (m170_signB op.sInC * s.vc) } := by
          unfold m170_stepSignedPar3; rw [hKind]
        have hSq1 : sq (m170_signB op.sOutC * (m170_signB op.sInC * s.vc)) = sq B := by
          rw [hSqSign, hSqSign, hSqC]
        unfold m170_runSignedPar3 at hSqEnd ⊢
        rw [hs1] at hSqEnd ⊢
        exact ih _ hCA hCB hCC hM hMB oA.1 oA.2 oB.1 oB.2 oC.1 oC.2 hSq1 hSqEnd
      | ac =>
        have hU := hPairStrict hCA hCC hA_B.1 hA_B.2 hC_B.1 hC_B.2
        have oA := m170_signB_strict_box op.sOutA hU.1 hU.2
        have oB := m170_signB_strict_box op.sOutB hB_B.1 hB_B.2
        have oC := m170_signB_strict_box op.sOutC hU.1 hU.2
        let s1 : m170_ThreeCapState F :=
            { va := m170_signB op.sOutA * ((CA * (m170_signB op.sInA * s.va) + CC * (m170_signB op.sInC * s.vc)) / (CA + CC))
              vb := m170_signB op.sOutB * (m170_signB op.sInB * s.vb)
              vc := m170_signB op.sOutC * ((CA * (m170_signB op.sInA * s.va) + CC * (m170_signB op.sInC * s.vc)) / (CA + CC)) }
        have hs1 : m170_stepSignedPar3 CA CB CC op s = s1 := by
          unfold m170_stepSignedPar3; rw [hKind]
        unfold m170_runSignedPar3 at hSqEnd
        rw [hs1] at hSqEnd
        have hStr := hRun3Strict CA CB CC B rest s1 hCA hCB hCC oA.1 oA.2 oB.1 oB.2 oC.1 oC.2
        exact False.elim (hContraOfStrict hStr.1 hStr.2 hSqEnd)
      | bc =>
        have hU := hPairStrict hCB hCC hB_B.1 hB_B.2 hC_B.1 hC_B.2
        have oA := m170_signB_strict_box op.sOutA hA_B.1 hA_B.2
        have oB := m170_signB_strict_box op.sOutB hU.1 hU.2
        have oC := m170_signB_strict_box op.sOutC hU.1 hU.2
        let s1 : m170_ThreeCapState F :=
            { va := m170_signB op.sOutA * (m170_signB op.sInA * s.va)
              vb := m170_signB op.sOutB * ((CB * (m170_signB op.sInB * s.vb) + CC * (m170_signB op.sInC * s.vc)) / (CB + CC))
              vc := m170_signB op.sOutC * ((CB * (m170_signB op.sInB * s.vb) + CC * (m170_signB op.sInC * s.vc)) / (CB + CC)) }
        have hs1 : m170_stepSignedPar3 CA CB CC op s = s1 := by
          unfold m170_stepSignedPar3; rw [hKind]
        unfold m170_runSignedPar3 at hSqEnd
        rw [hs1] at hSqEnd
        have hStr := hRun3Strict CA CB CC B rest s1 hCA hCB hCC oA.1 oA.2 oB.1 oB.2 oC.1 oC.2
        exact False.elim (hContraOfStrict hStr.1 hStr.2 hSqEnd)
      | abc =>
        have hAB := hPairStrict hCA hCB hA_B.1 hA_B.2 (le_of_lt hB_B.1) (le_of_lt hB_B.2)
        have hU := hPairStrict (add_pos hCA hCB) hCC hAB.1 hAB.2 hC_B.1 hC_B.2
        have hEqU : ((CA + CB) * ((CA * (m170_signB op.sInA * s.va) + CB * (m170_signB op.sInB * s.vb)) / (CA + CB)) +
            CC * (m170_signB op.sInC * s.vc)) / ((CA + CB) + CC) =
            ((CA * (m170_signB op.sInA * s.va) + CB * (m170_signB op.sInB * s.vb)) +
            CC * (m170_signB op.sInC * s.vc)) / ((CA + CB) + CC) := by
          rw [mul_div_cancel_left _ (ne_of_gt (add_pos hCA hCB))]
        rw [hEqU] at hU
        have oA := m170_signB_strict_box op.sOutA hU.1 hU.2
        have oB := m170_signB_strict_box op.sOutB hU.1 hU.2
        have oC := m170_signB_strict_box op.sOutC hU.1 hU.2
        let s1 : m170_ThreeCapState F :=
            { va := m170_signB op.sOutA * (((CA * (m170_signB op.sInA * s.va) + CB * (m170_signB op.sInB * s.vb)) + CC * (m170_signB op.sInC * s.vc)) / ((CA + CB) + CC))
              vb := m170_signB op.sOutB * (((CA * (m170_signB op.sInA * s.va) + CB * (m170_signB op.sInB * s.vb)) + CC * (m170_signB op.sInC * s.vc)) / ((CA + CB) + CC))
              vc := m170_signB op.sOutC * (((CA * (m170_signB op.sInA * s.va) + CB * (m170_signB op.sInB * s.vb)) + CC * (m170_signB op.sInC * s.vc)) / ((CA + CB) + CC)) }
        have hs1 : m170_stepSignedPar3 CA CB CC op s = s1 := by
          unfold m170_stepSignedPar3; rw [hKind]
        unfold m170_runSignedPar3 at hSqEnd
        rw [hs1] at hSqEnd
        have hStr := hRun3Strict CA CB CC B rest s1 hCA hCB hCC oA.1 oA.2 oB.1 oB.2 oC.1 oC.2
        exact False.elim (hContraOfStrict hStr.1 hStr.2 hSqEnd)

  have hPart2 : ∀ (CA CB CC M : F) (ops : List m170_SignedParOp3) (s0 : m170_ThreeCapState F),
      (0 : F) < CA → (0 : F) < CB → (0 : F) < CC → (0 : F) ≤ M →
      -M ≤ s0.va → s0.va ≤ M → -M ≤ s0.vb → s0.vb ≤ M →
      sq (m170_runSignedPar3 CA CB CC ops s0).vc = sq s0.vc →
        -M ≤ (m170_runSignedPar3 CA CB CC ops s0).va ∧
        (m170_runSignedPar3 CA CB CC ops s0).va ≤ M ∧
        -M ≤ (m170_runSignedPar3 CA CB CC ops s0).vb ∧
        (m170_runSignedPar3 CA CB CC ops s0).vb ≤ M := by
    intro CA CB CC M ops s0 hCA hCB hCC hM ha1 ha2 hb1 hb2 hSqEnd
    cases OrderedField.lt_trichotomy M s0.vc with
    | inl hGtM =>
      have hc_pos : (0 : F) ≤ s0.vc := hyst_le_trans hM (le_of_lt hGtM)
      have hc_lo : -s0.vc ≤ s0.vc := hyst_le_trans (by
        have hn := hyst_neg_le_neg hc_pos
        rw [neg_zero] at hn
        exact hn) hc_pos
      exact hHighCatExclude CA CB CC M s0.vc ops s0 hCA hCB hCC hM hGtM
        ha1 ha2 hb1 hb2 hc_lo (le_refl s0.vc) rfl hSqEnd
    | inr hLeM_rest =>
      have hc_hi : s0.vc ≤ M := by
        cases hLeM_rest with
        | inl heq => rw [← heq]; exact le_refl M
        | inr hlt => exact le_of_lt hlt
      cases OrderedField.lt_trichotomy s0.vc (-M) with
      | inl hLtNegM =>
        let B := -s0.vc
        have hMB : M < B := by
          apply lt_of_sub_pos
          have hs : (-s0.vc) - M = (-M) - s0.vc := by
            rw [sub_eq_add_neg (-s0.vc) M, add_comm (-s0.vc) (-M), ← sub_eq_add_neg]
          rw [hs]
          exact sub_pos_of_lt hLtNegM
        have hB_pos : (0 : F) ≤ B := hyst_le_trans hM (le_of_lt hMB)
        have hc_loB : -B ≤ s0.vc := by
          unfold B
          rw [neg_neg]
          exact le_refl s0.vc
        have hc_hiB : s0.vc ≤ B := by
          have hn : -B ≤ 0 := by
            have h1 := hyst_neg_le_neg hB_pos
            rw [neg_zero] at h1
            exact h1
          have hsc : s0.vc = -B := by
            unfold B
            exact (neg_neg s0.vc).symm
          rw [hsc]
          exact hyst_le_trans hn hB_pos
        have hSqB : sq s0.vc = sq B := by
          unfold B sq
          exact (neg_mul_neg s0.vc s0.vc).symm
        rw [hSqB] at hSqEnd
        exact hHighCatExclude CA CB CC M B ops s0 hCA hCB hCC hM hMB
          ha1 ha2 hb1 hb2 hc_loB hc_hiB hSqB hSqEnd
      | inr hGeNegM_rest =>
        have hc_lo : -M ≤ s0.vc := by
          cases hGeNegM_rest with
          | inl heq => rw [heq]; exact le_refl (-M)
          | inr hgt => exact le_of_lt hgt
        have hAll := hRun3Box CA CB CC M ops s0 hCA hCB hCC ha1 ha2 hb1 hb2 hc_lo hc_hi
        exact ⟨hAll.1, hAll.2.1, hAll.2.2.1, hAll.2.2.2.1⟩

  exact ⟨hPart1, hPart2⟩

-- ============================================================================
-- THEOREM 8: 2-CAPACITOR COMPLETE PASSIVE GRAPH NO-MAGNIFICATION BASELINE
-- ============================================================================
/-- **Theorem 8 (`m170_two_cap_all_passive_graphs_no_magnification`)**:
    On two primary capacitors `(C_A, C_B > 0)` alone (without a third catalyst capacitor),
    **every** finite sequence of passive 2-capacitor resistive-switch and H-bridge topologies
    (open, polarity-inverted, parallel, anti-parallel, or 2-capacitor series KVL loop):
    1. Strictly confines both capacitor voltages to `[-M, M]` whenever `(va(0), vb(0)) ∈ [-M, M]²`
       (so starting from `(1, 1)`, `-1 ≤ va(L) ≤ 1` and `-1 ≤ vb(L) ≤ 1` across ALL capacitance
       ratios `C_A / C_B`),
    2. Dissipates non-negative Joule energy `(CA * va^2 + CB * vb^2)/2 - (CA * va'^2 + CB * vb'^2)/2 ≥ 0`
       at every step. -/
theorem m170_two_cap_all_passive_graphs_no_magnification {F : Type u} [OrderedField F]
    (CA CB : F) (hCA : (0 : F) < CA) (hCB : (0 : F) < CB) :
    (∀ (M : F) (ops : List m170_TwoCapPassiveOp) (p0 : F × F),
      -M ≤ p0.1 → p0.1 ≤ M → -M ≤ p0.2 → p0.2 ≤ M →
        -M ≤ (m170_runTwoCapPassive CA CB ops p0).1 ∧
        (m170_runTwoCapPassive CA CB ops p0).1 ≤ M ∧
        -M ≤ (m170_runTwoCapPassive CA CB ops p0).2 ∧
        (m170_runTwoCapPassive CA CB ops p0).2 ≤ M) ∧
    (∀ (op : m170_TwoCapPassiveOp) (p : F × F),
      let p' := m170_stepTwoCapPassive CA CB op p
      (0 : F) ≤ ((CA * sq p.1 + CB * sq p.2) / 2) - ((CA * sq p'.1 + CB * sq p'.2) / 2)) ∧
    (∀ (ops : List m170_TwoCapPassiveOp),
      let pf := m170_runTwoCapPassive CA CB ops (Prod.mk (1 : F) 1);
      -(1 : F) ≤ pf.1 ∧ pf.1 ≤ 1 ∧ -(1 : F) ≤ pf.2 ∧ pf.2 ≤ 1) := by
  have hSqSign : ∀ (b : Bool) (x : F), sq (m170_signB b * x) = sq x := by
    intro b x
    unfold sq
    rw [mul_mul_mul_comm (m170_signB b) x (m170_signB b) x]
    have hsb := m170_signB_sq (F := F) b
    unfold sq at hsb
    rw [hsb, one_mul]

  have hBoxInd : ∀ (M : F) (ops : List m170_TwoCapPassiveOp) (p0 : F × F),
      -M ≤ p0.1 → p0.1 ≤ M → -M ≤ p0.2 → p0.2 ≤ M →
        -M ≤ (m170_runTwoCapPassive CA CB ops p0).1 ∧
        (m170_runTwoCapPassive CA CB ops p0).1 ≤ M ∧
        -M ≤ (m170_runTwoCapPassive CA CB ops p0).2 ∧
        (m170_runTwoCapPassive CA CB ops p0).2 ≤ M := by
    intro M ops
    induction ops with
    | nil =>
      intro p0 ha1 ha2 hb1 hb2
      exact ⟨ha1, ha2, hb1, hb2⟩
    | cons op rest ih =>
      intro p0 ha1 ha2 hb1 hb2
      have hA := m170_signB_box op.sInA ha1 ha2
      have hB := m170_signB_box op.sInB hb1 hb2
      unfold m170_runTwoCapPassive m170_stepTwoCapPassive
      cases hM : op.merged with
      | false =>
        have hNot : ¬ (false = true) := fun h => Bool.noConfusion h
        rw [if_neg hNot]
        have oA := m170_signB_box op.sOutA hA.1 hA.2
        have oB := m170_signB_box op.sOutB hB.1 hB.2
        exact ih _ oA.1 oA.2 oB.1 oB.2
      | true =>
        rw [if_pos rfl]
        have hU := m170_pair_avg_box hCA hCB hA.1 hA.2 hB.1 hB.2
        have oA := m170_signB_box op.sOutA hU.1 hU.2
        have oB := m170_signB_box op.sOutB hU.1 hU.2
        exact ih _ oA.1 oA.2 oB.1 oB.2

  have hStepEnergy : ∀ (op : m170_TwoCapPassiveOp) (p : F × F),
      let p' := m170_stepTwoCapPassive CA CB op p
      (0 : F) ≤ ((CA * sq p.1 + CB * sq p.2) / 2) - ((CA * sq p'.1 + CB * sq p'.2) / 2) := by
    intro op p
    unfold m170_stepTwoCapPassive
    let a := m170_signB op.sInA * p.1
    let b := m170_signB op.sInB * p.2
    have hInitEq : CA * sq p.1 + CB * sq p.2 = CA * sq a + CB * sq b := by
      unfold a b
      rw [hSqSign, hSqSign]
    cases hM : op.merged with
    | false =>
      have hNot : ¬ (false = true) := fun h => Bool.noConfusion h
      dsimp only
      rw [if_neg hNot]
      dsimp only
      rw [hSqSign op.sOutA, hSqSign op.sOutB, ← hInitEq, sub_self]
      exact le_refl 0
    | true =>
      dsimp only
      rw [if_pos rfl]
      dsimp only
      rw [hSqSign op.sOutA, hSqSign op.sOutB, hInitEq, m170_div_sub_div_same, ← add_mul CA CB _]
      have hDenPos : (0 : F) < CA + CB := add_pos hCA hCB
      have hDenNe : CA + CB ≠ 0 := ne_of_gt hDenPos
      let u := (CA * a + CB * b) / (CA + CB)
      have huSq : (CA + CB) * sq u = sq (CA * a + CB * b) / (CA + CB) := by
        unfold u
        rw [m170_sq_div _ hDenNe]
        unfold sq
        apply Eq.symm
        apply m170_div_eq_of_mul_eq hDenNe
        rw [← mul_assoc (CA + CB) (CA + CB) _, mul_div_cancel_left _ (mul_ne_zero hDenNe hDenNe)]
      rw [huSq]
      have hIdentity : (CA * sq a + CB * sq b) - sq (CA * a + CB * b) / (CA + CB) =
          ((CA * CB) * sq (a - b)) / (CA + CB) := by
        apply Eq.symm
        apply m170_div_eq_of_mul_eq hDenNe
        rw [mul_sub (CA + CB) (CA * sq a + CB * sq b) _, mul_div_cancel_left _ hDenNe]
        exact m170_gen_pair_lagrange CA CB a b
      rw [hIdentity]
      exact m170_div_nonneg
        (m170_div_nonneg (mul_nonneg (le_of_lt (OrderedField.mul_pos hCA hCB)) (sq_nonneg _)) hDenPos)
        two_pos

  have hFrom11 : ∀ (ops : List m170_TwoCapPassiveOp),
      let pf := m170_runTwoCapPassive CA CB ops (Prod.mk (1 : F) 1);
      -(1 : F) ≤ pf.1 ∧ pf.1 ≤ 1 ∧ -(1 : F) ≤ pf.2 ∧ pf.2 ≤ 1 := by
    intro ops
    have hNeg1Le1 : -(1 : F) ≤ 1 := by
      have hn : -(1 : F) ≤ 0 := by
        apply hyst_sub_nonneg_iff.mp
        rw [sub_eq_add_neg 0 (-(1 : F)), neg_neg, zero_add]
        exact le_of_lt OrderedField.zero_lt_one
      exact hyst_le_trans hn (le_of_lt OrderedField.zero_lt_one)
    exact hBoxInd (1 : F) ops (Prod.mk (1 : F) 1) hNeg1Le1 (le_refl 1) hNeg1Le1 (le_refl 1)

  exact ⟨hBoxInd, hStepEnergy, hFrom11⟩

-- ============================================================================
-- THEOREM 9: 3-BRANCH PASSIVE SERIES LOOP KCL/KVL EQUILIBRIUM & JOULE SOS
-- ============================================================================
/-- **Theorem 9 (`m170_three_branch_series_loop_kcl_kvl_and_joule_sos`)**:
    For any three positive capacitors `CA, CB, CC > 0` connected in a single closed passive
    series loop `m170_stepLoop3 CA CB CC sA sB sC s` with unit branch signs
    (`sq sA = 1`, `sq sB = 1`, `sq sC = 1`):
    1. `0 < seriesCeq3 CA CB CC`,
    2. **Exact Post-Equilibrium Loop KVL**: `(sA * s'.va + sB * s'.vb) + sC * s'.vc = 0`,
    3. **Exact Series Differential Charge Conservation**:
       `CA * (sA * s'.va) - CC * (sC * s'.vc) = CA * (sA * s.va) - CC * (sC * s.vc)`,
    4. **Exact Sum-of-Squares Joule Dissipation**:
       `weightedEnergy3 CA CB CC s - weightedEnergy3 CA CB CC s' =
        (seriesCeq3 CA CB CC * sq ((sA * s.va + sB * s.vb) + sC * s.vc)) / 2 ≥ 0`! -/
theorem m170_three_branch_series_loop_kcl_kvl_and_joule_sos {F : Type u} [OrderedField F]
    (CA CB CC sA sB sC : F) (s : m170_ThreeCapState F)
    (hCA : (0 : F) < CA) (hCB : (0 : F) < CB) (hCC : (0 : F) < CC)
    (hsA : sq sA = 1) (hsB : sq sB = 1) (hsC : sq sC = 1) :
    let ceq := m170_seriesCeq3 CA CB CC
    let vloop := (sA * s.va + sB * s.vb) + sC * s.vc
    let s' := m170_stepLoop3 CA CB CC sA sB sC s
    (0 : F) < ceq ∧
    (sA * s'.va + sB * s'.vb) + sC * s'.vc = 0 ∧
    CA * (sA * s'.va) - CC * (sC * s'.vc) = CA * (sA * s.va) - CC * (sC * s.vc) ∧
    m170_weightedEnergy3 CA CB CC s - m170_weightedEnergy3 CA CB CC s' =
      (ceq * sq vloop) / 2 ∧
    (0 : F) ≤ m170_weightedEnergy3 CA CB CC s - m170_weightedEnergy3 CA CB CC s' := by
  intro ceq vloop s'
  have hCA_ne : CA ≠ 0 := ne_of_gt hCA
  have hCB_ne : CB ≠ 0 := ne_of_gt hCB
  have hCC_ne : CC ≠ 0 := ne_of_gt hCC
  have hAB : (0 : F) < CA * CB := OrderedField.mul_pos hCA hCB
  have hBC : (0 : F) < CB * CC := OrderedField.mul_pos hCB hCC
  have hCA_CC : (0 : F) < CC * CA := OrderedField.mul_pos hCC hCA
  have hNumPos : (0 : F) < (CA * CB) * CC := OrderedField.mul_pos hAB hCC
  have hDenPos : (0 : F) < ((CA * CB) + (CB * CC)) + (CC * CA) := add_pos (add_pos hAB hBC) hCA_CC
  have hNumNe : (CA * CB) * CC ≠ 0 := ne_of_gt hNumPos
  have hDenNe : ((CA * CB) + (CB * CC)) + (CC * CA) ≠ 0 := ne_of_gt hDenPos

  have hCeqPos : (0 : F) < ceq := div_pos hNumPos hDenPos

  -- Fundamental reciprocal capacitance sum: `(q / CA + q / CB) + q / CC = q / ceq`
  -- Written multiplication-first: `((ceq / CA + ceq / CB) + ceq / CC) = 1`!
  have hSumCeq : (ceq / CA + ceq / CB) + ceq / CC = 1 := by
    apply eq_of_mul_right_cancel hNumNe
    rw [one_mul, add_mul (ceq / CA + ceq / CB) (ceq / CC) ((CA * CB) * CC),
        add_mul (ceq / CA) (ceq / CB) ((CA * CB) * CC)]
    have tA : (ceq / CA) * ((CA * CB) * CC) = ceq * (CB * CC) := by
      rw [mul_assoc CA CB CC, mul_comm CA (CB * CC)]
      calc
        (ceq / CA) * ((CB * CC) * CA)
          = ((ceq / CA) * CA) * (CB * CC) := by
              rw [mul_comm (CB * CC) CA, ← mul_assoc (ceq / CA) CA (CB * CC)]
        _ = ceq * (CB * CC) := by rw [div_mul_cancel ceq hCA_ne]
    have tB : (ceq / CB) * ((CA * CB) * CC) = ceq * (CC * CA) := by
      have hRearr : (CA * CB) * CC = CB * (CC * CA) := by
        rw [mul_comm CA CB, mul_assoc CB CA CC, mul_comm CA CC]
      rw [hRearr, ← mul_assoc (ceq / CB) CB (CC * CA), div_mul_cancel ceq hCB_ne]
    have tC : (ceq / CC) * ((CA * CB) * CC) = ceq * (CA * CB) := by
      rw [mul_comm (CA * CB) CC, ← mul_assoc (ceq / CC) CC (CA * CB), div_mul_cancel ceq hCC_ne]
    rw [tA, tB, tC, ← mul_add ceq (CB * CC) (CC * CA), ← mul_add ceq _ (CA * CB)]
    have hPerm : ((CB * CC) + (CC * CA)) + (CA * CB) = ((CA * CB) + (CB * CC)) + (CC * CA) := by
      rw [add_comm ((CB * CC) + (CC * CA)) (CA * CB), add_assoc (CA * CB) (CB * CC) (CC * CA)]
    rw [hPerm]
    unfold ceq m170_seriesCeq3
    rw [div_mul_cancel _ hDenNe]

  let q := ceq * vloop
  have hqSum : (q / CA + q / CB) + q / CC = vloop := by
    unfold q
    have pA : (ceq * vloop) / CA = (ceq / CA) * vloop := by
      rw [div_eq_mul_inv (ceq * vloop) CA, mul_assoc ceq vloop (inv CA),
          mul_comm vloop (inv CA), ← mul_assoc ceq (inv CA) vloop, ← div_eq_mul_inv ceq CA]
    have pB : (ceq * vloop) / CB = (ceq / CB) * vloop := by
      rw [div_eq_mul_inv (ceq * vloop) CB, mul_assoc ceq vloop (inv CB),
          mul_comm vloop (inv CB), ← mul_assoc ceq (inv CB) vloop, ← div_eq_mul_inv ceq CB]
    have pC : (ceq * vloop) / CC = (ceq / CC) * vloop := by
      rw [div_eq_mul_inv (ceq * vloop) CC, mul_assoc ceq vloop (inv CC),
          mul_comm vloop (inv CC), ← mul_assoc ceq (inv CC) vloop, ← div_eq_mul_inv ceq CC]
    rw [pA, pB, pC, ← add_mul (ceq / CA) (ceq / CB) vloop, ← add_mul _ (ceq / CC) vloop,
        hSumCeq, one_mul]

  have hUnitSignDiv : ∀ (sg C_x : F), sq sg = 1 → sg * ((sg * q) / C_x) = q / C_x := by
    intro sg Cx hsg
    unfold sq at hsg
    rw [m170_mul_div_assoc sg (sg * q) Cx, ← mul_assoc sg sg q, hsg, one_mul]

  have hKVL : (sA * s'.va + sB * s'.vb) + sC * s'.vc = 0 := by
    show (sA * (s.va - (sA * q) / CA) + sB * (s.vb - (sB * q) / CB)) +
         sC * (s.vc - (sC * q) / CC) = 0
    rw [mul_sub sA, mul_sub sB, mul_sub sC]
    rw [hUnitSignDiv sA CA hsA, hUnitSignDiv sB CB hsB, hUnitSignDiv sC CC hsC]
    rw [sub_add_sub_comm (sA * s.va) (q / CA) (sB * s.vb) (q / CB)]
    rw [sub_add_sub_comm (sA * s.va + sB * s.vb) (q / CA + q / CB) (sC * s.vc) (q / CC)]
    show vloop - ((q / CA + q / CB) + q / CC) = 0
    rw [hqSum, sub_self]

  have hDiffQ : CA * (sA * s'.va) - CC * (sC * s'.vc) = CA * (sA * s.va) - CC * (sC * s.vc) := by
    show CA * (sA * (s.va - (sA * q) / CA)) - CC * (sC * (s.vc - (sC * q) / CC)) =
         CA * (sA * s.va) - CC * (sC * s.vc)
    rw [mul_sub sA, mul_sub sC, hUnitSignDiv sA CA hsA, hUnitSignDiv sC CC hsC]
    rw [mul_sub CA (sA * s.va) (q / CA), mul_sub CC (sC * s.vc) (q / CC)]
    rw [mul_div_cancel_left q hCA_ne, mul_div_cancel_left q hCC_ne]
    rw [sub_eq_add_neg (CA * (sA * s.va) - q) (CC * (sC * s.vc) - q), neg_sub]
    rw [sub_eq_add_neg (CA * (sA * s.va)) q, sub_eq_add_neg q (CC * (sC * s.vc))]
    rw [add_assoc (CA * (sA * s.va)) (-q) (q + -(CC * (sC * s.vc))),
        ← add_assoc (-q) q (-(CC * (sC * s.vc))),
        neg_add_cancel q, zero_add, ← sub_eq_add_neg]

  -- Single-branch energy drop identity: `C * sq v - C * sq (v - (sg * q)/C) = 2 * (q * (sg * v)) - sq q / C`
  have hBranchDrop : ∀ (Cx sg vx : F), Cx ≠ 0 → sq sg = 1 →
      Cx * sq vx - Cx * sq (vx - (sg * q) / Cx) =
        2 * (q * (sg * vx)) - (q * (q / Cx)) := by
    intro Cx sg vx hCxNe hsg
    rw [m170_sq_sub_expand vx ((sg * q) / Cx), mul_sub Cx]
    -- `Cx * sq vx - (Cx * (sq vx + sq ((sg*q)/Cx)) - Cx * (vx * ... + vx * ...))`
    rw [mul_add Cx (sq vx) (sq ((sg * q) / Cx))]
    have hSub1 : Cx * sq vx - ((Cx * sq vx + Cx * sq ((sg * q) / Cx)) -
        Cx * (vx * ((sg * q) / Cx) + vx * ((sg * q) / Cx))) =
        Cx * (vx * ((sg * q) / Cx) + vx * ((sg * q) / Cx)) - Cx * sq ((sg * q) / Cx) := by
      rw [sub_eq_add_neg (Cx * sq vx) _, neg_sub]
      rw [sub_eq_add_neg (Cx * (vx * ((sg * q) / Cx) + vx * ((sg * q) / Cx)))
          (Cx * sq vx + Cx * sq ((sg * q) / Cx)), neg_add]
      rw [add_comm (Cx * (vx * ((sg * q) / Cx) + vx * ((sg * q) / Cx))) _]
      rw [← add_assoc (Cx * sq vx) (-(Cx * sq vx) + -(Cx * sq ((sg * q) / Cx))) _]
      rw [← add_assoc (Cx * sq vx) (-(Cx * sq vx)) _, add_neg_cancel, zero_add]
      rw [add_comm (-(Cx * sq ((sg * q) / Cx))) _, ← sub_eq_add_neg]
    rw [hSub1]
    have hCross : Cx * (vx * ((sg * q) / Cx) + vx * ((sg * q) / Cx)) = 2 * (q * (sg * vx)) := by
      rw [← m170_two_mul (vx * ((sg * q) / Cx))]
      have h1 : Cx * (2 * (vx * ((sg * q) / Cx))) = 2 * (vx * (Cx * ((sg * q) / Cx))) := by
        rw [← mul_assoc Cx 2 _, mul_comm Cx 2, mul_assoc 2 Cx _,
            ← mul_assoc Cx vx _, mul_comm Cx vx, mul_assoc vx Cx _]
      rw [h1, mul_div_cancel_left (sg * q) hCxNe]
      have h2 : vx * (sg * q) = q * (sg * vx) := by
        rw [← mul_assoc vx sg q, mul_comm (vx * sg) q, mul_comm vx sg]
      rw [h2]
    have hQuad : Cx * sq ((sg * q) / Cx) = q * (q / Cx) := by
      rw [m170_sq_div (sg * q) hCxNe]
      have hSqSgQ : sq (sg * q) = q * q := by
        unfold sq at hsg ⊢
        rw [mul_mul_mul_comm sg q sg q, hsg, one_mul]
      rw [hSqSgQ]
      unfold sq
      apply Eq.symm
      apply eq_of_mul_right_cancel hCxNe
      have hL : (q * (q / Cx)) * Cx = q * q := by
        rw [mul_assoc q (q / Cx) Cx, div_mul_cancel q hCxNe]
      have hR : (Cx * ((q * q) / (Cx * Cx))) * Cx = q * q := by
        rw [mul_comm (Cx * _) Cx, ← mul_assoc Cx Cx _,
            mul_div_cancel_left (q * q) (mul_ne_zero hCxNe hCxNe)]
      rw [hL, hR]
    rw [hCross, hQuad]

  have hEnergyEq : m170_weightedEnergy3 CA CB CC s - m170_weightedEnergy3 CA CB CC s' =
      (ceq * sq vloop) / 2 := by
    unfold m170_weightedEnergy3
    rw [m170_div_sub_div_same]
    have hGroup : ((CA * sq s.va + CB * sq s.vb) + CC * sq s.vc) -
        ((CA * sq s'.va + CB * sq s'.vb) + CC * sq s'.vc) =
        ((CA * sq s.va - CA * sq s'.va) + (CB * sq s.vb - CB * sq s'.vb)) +
        (CC * sq s.vc - CC * sq s'.vc) := by
      rw [← sub_add_sub_comm (CA * sq s.va + CB * sq s.vb) (CA * sq s'.va + CB * sq s'.vb)
          (CC * sq s.vc) (CC * sq s'.vc)]
      rw [← sub_add_sub_comm (CA * sq s.va) (CA * sq s'.va) (CB * sq s.vb) (CB * sq s'.vb)]
    rw [hGroup]
    have dA := hBranchDrop CA sA s.va hCA_ne hsA
    have dB := hBranchDrop CB sB s.vb hCB_ne hsB
    have dC := hBranchDrop CC sC s.vc hCC_ne hsC
    show (((CA * sq s.va - CA * sq (s.va - (sA * q) / CA)) +
           (CB * sq s.vb - CB * sq (s.vb - (sB * q) / CB))) +
          (CC * sq s.vc - CC * sq (s.vc - (sC * q) / CC))) / 2 = (ceq * sq vloop) / 2
    rw [dA, dB, dC]
    rw [sub_add_sub_comm (2 * (q * (sA * s.va))) (q * (q / CA))
        (2 * (q * (sB * s.vb))) (q * (q / CB))]
    rw [sub_add_sub_comm _ _ (2 * (q * (sC * s.vc))) (q * (q / CC))]
    rw [← mul_add 2 (q * (sA * s.va)) (q * (sB * s.vb)), ← mul_add 2 _ (q * (sC * s.vc))]
    rw [← mul_add q (sA * s.va) (sB * s.vb), ← mul_add q _ (sC * s.vc)]
    rw [← mul_add q (q / CA) (q / CB), ← mul_add q _ (q / CC)]
    show (2 * (q * vloop) - q * ((q / CA + q / CB) + q / CC)) / 2 = (ceq * sq vloop) / 2
    rw [hqSum, m170_two_mul (q * vloop), add_sub_cancel]
    have hqv : q * vloop = ceq * sq vloop := by
      unfold q sq
      exact mul_assoc ceq vloop vloop
    rw [hqv]

  have hEnergyNN : (0 : F) ≤ m170_weightedEnergy3 CA CB CC s - m170_weightedEnergy3 CA CB CC s' := by
    rw [hEnergyEq]
    exact m170_div_nonneg (mul_nonneg (le_of_lt hCeqPos) (sq_nonneg vloop)) two_pos

  exact ⟨hCeqPos, hKVL, hDiffQ, hEnergyEq, hEnergyNN⟩

-- ============================================================================
-- COLD-CATALYST & ZERO-VOLT VACUUM-CATALYST OVER-UNITY PUMP DEFINITIONS
-- ============================================================================

/-- Sub-unity ("cold") cyclic fixed-point catalyst voltage `v0_cold(g) = (3 * g) / (4 * g + 1) < 3/4 < 1`. -/
def m170_v0Cold {F : Type u} [OrderedField F] (g : F) : F :=
  (3 * g) / (4 * g + 1)

/-- Execution of the 2-phase H-bridge-free Sub-Unity Cold-Catalyst Over-Unity Voltage Pump:
    Phase 1: parallel merge `C_A || C_cat` (`stepPar g .ac`),
    Phase 2: 3-branch series-parallel loop `(C_A + C_cat in series) || C_B` (`stepLoop3 1 1 g 1 (-1) 1`). -/
def m170_runColdPump2 {F : Type u} [OrderedField F]
    (g v0 : F) : m170_ThreeCapState F :=
  let s0 : m170_ThreeCapState F := { va := 1, vb := 1, vc := v0 }
  let s1 := m170_stepPar g .ac s0
  m170_stepLoop3 1 1 g 1 (-(1 : F)) 1 s1

/-- Phase 1 of the 4-phase Zero-Volt Vacuum-Catalyst Pump (`C_A || C_cat1`, `C_B` & `C_cat2` idle). -/
def m170_vacPhase1 {F : Type u} [OrderedField F]
    (g : F) (s : m170_FourCapState F) : m170_FourCapState F :=
  let s3 := m170_stepPar g .ac { va := s.va, vb := s.vb, vc := s.vc1 }
  { va := s3.va, vb := s3.vb, vc1 := s3.vc, vc2 := s.vc2 }

/-- Phase 2 of the 4-phase Zero-Volt Vacuum-Catalyst Pump (`(C_A + C_cat1 in series) || C_B`, `C_cat2` idle). -/
def m170_vacPhase2 {F : Type u} [OrderedField F]
    (g : F) (s : m170_FourCapState F) : m170_FourCapState F :=
  let s3 := m170_stepLoop3 1 1 g 1 (-(1 : F)) 1 { va := s.va, vb := s.vb, vc := s.vc1 }
  { va := s3.va, vb := s3.vb, vc1 := s3.vc, vc2 := s.vc2 }

/-- Phase 3 of the 4-phase Zero-Volt Vacuum-Catalyst Pump (equalize `C_cat1 || +C_cat2` of equal capacitance `g`). -/
def m170_vacPhase3 {F : Type u} [OrderedField F]
    (g : F) (s : m170_FourCapState F) : m170_FourCapState F :=
  let u := (g * s.vc1 + g * s.vc2) / (g + g)
  { va := s.va, vb := s.vb, vc1 := u, vc2 := u }

/-- Phase 4 of the 4-phase Zero-Volt Vacuum-Catalyst Pump (anti-parallel H-bridge self-annihilation `C_cat1 || -C_cat2`). -/
def m170_vacPhase4 {F : Type u} [OrderedField F]
    (g : F) (s : m170_FourCapState F) : m170_FourCapState F :=
  let u := (g * s.vc1 + g * (-s.vc2)) / (g + g)
  { va := s.va, vb := s.vb, vc1 := u, vc2 := -u }

/-- Complete 4-phase Zero-Volt Vacuum-Catalyst Over-Unity Pump starting from `(1, 1, 0, 0)`. -/
def m170_runVacuumPump4 {F : Type u} [OrderedField F] (g : F) : m170_FourCapState F :=
  let s0 : m170_FourCapState F := { va := 1, vb := 1, vc1 := 0, vc2 := 0 }
  m170_vacPhase4 g (m170_vacPhase3 g (m170_vacPhase2 g (m170_vacPhase1 g s0)))

/-- Total 4-capacitor stored electrostatic energy `((V_A^2 + V_B^2) + g * (V_c1^2 + V_c2^2)) / 2`. -/
def m170_totalEnergy4 {F : Type u} [OrderedField F]
    (g : F) (s : m170_FourCapState F) : F :=
  ((sq s.va + sq s.vb) + g * (sq s.vc1 + sq s.vc2)) / 2

private theorem m170_div_one {F : Type u} [OrderedField F] (x : F) : x / 1 = x :=
  m170_div_eq_of_mul_eq (ne_of_gt OrderedField.zero_lt_one) (one_mul x)

private theorem m170_nat1_eq {F : Type u} [OrderedField F] : (m170_natF 1 : F) = 1 :=
  zero_add 1

private theorem m170_nat2_eq {F : Type u} [OrderedField F] : (m170_natF 2 : F) = 2 := by
  show ((0 : F) + 1) + 1 = 1 + 1
  rw [zero_add]

private theorem m170_nat3_eq {F : Type u} [OrderedField F] : (m170_natF 3 : F) = 3 := by
  show (((0 : F) + 1) + 1) + 1 = (1 + 1) + 1
  rw [zero_add]

private theorem m170_nat4_eq {F : Type u} [OrderedField F] : (m170_natF 4 : F) = 4 := by
  show ((((0 : F) + 1) + 1) + 1) + 1 = (1 + 1) + (1 + 1)
  rw [zero_add, add_assoc (1 + 1) 1 1]

-- ============================================================================
-- THEOREM 10: 2-PHASE SUB-UNITY ("COLD-CATALYST") OVER-UNITY VOLTAGE PUMP
-- ============================================================================
/-- **Theorem 10 (`m170_two_phase_subunity_cold_catalyst_overunity_pump`)**:
    On two identical primary capacitors `C_A = 1, C_B = 1` initialized at `(1, 1)` (which
    by Theorem 8 can NEVER exceed `1` on their own in any passive 2-capacitor graph), adding
    one catalyst capacitor `C_cat = g > 0` pre-charged to the **strictly colder sub-unity
    voltage** `v0_cold(g) = (3*g) / (4*g + 1) < 3/4 < 1` and running 2 H-bridge-free phases
    (`C_A || C_cat`, then `(C_A + C_cat in series) || C_B`):
    1. Satisfies `0 < v0_cold(g) < 3/4 < 1`,
    2. Returns the catalyst **identically** to `s2.vc = v0_cold(g)` (zero net charge or energy
       borrowed from the catalyst!),
    3. Boosts `C_B` strictly above unity: `s2.vb = (5*g + 1)/(4*g + 1) = 1 + g/(4*g + 1) > 1`
       (with `s2.vb < 5/4` and `s2.va = (2*g + 1)/(4*g + 1)`),
    4. Satisfies exact strictly positive passive Joule dissipation
       `primEnergy2 1 1 - primEnergy2 s2.va s2.vb = (g * (3*g + 2)) / (2 * sq (4*g + 1)) > 0`! -/
theorem m170_two_phase_subunity_cold_catalyst_overunity_pump {F : Type u} [OrderedField F]
    (g : F) (hg : (0 : F) < g) :
    let v0 := m170_v0Cold g
    let s2 := m170_runColdPump2 g v0;
    (0 : F) < v0 ∧
    v0 < (3 : F) / 4 ∧
    (3 : F) / 4 < 1 ∧
    s2.va = (2 * g + 1) / (4 * g + 1) ∧
    s2.vb = (m170_natF 5 * g + 1) / (4 * g + 1) ∧
    s2.vc = v0 ∧
    s2.vb - 1 = g / (4 * g + 1) ∧
    (1 : F) < s2.vb ∧
    s2.vb < (m170_natF 5) / 4 ∧
    m170_primEnergy2 1 1 - m170_primEnergy2 s2.va s2.vb =
      (g * (3 * g + 2)) / (2 * sq (4 * g + 1)) ∧
    (0 : F) < m170_primEnergy2 1 1 - m170_primEnergy2 s2.va s2.vb := by
  intro v0 s2
  have hgNe    : g ≠ 0 := ne_of_gt hg
  have h1gPos  : (0 : F) < 1 + g := add_pos OrderedField.zero_lt_one hg
  have h1gNe   : (1 : F) + g ≠ 0 := ne_of_gt h1gPos
  have h2g1Pos : (0 : F) < 2 * g + 1 :=
    add_pos (OrderedField.mul_pos two_pos hg) OrderedField.zero_lt_one
  have h2g1Ne  : 2 * g + 1 ≠ 0 := ne_of_gt h2g1Pos
  have h3gPos  : (0 : F) < 3 * g := OrderedField.mul_pos three_pos hg
  have h3g2Pos : (0 : F) < 3 * g + 2 := add_pos h3gPos two_pos
  have h4gPos  : (0 : F) < 4 * g := OrderedField.mul_pos four_pos hg
  have h4g1Pos : (0 : F) < 4 * g + 1 := add_pos h4gPos OrderedField.zero_lt_one
  have h4g1Ne  : 4 * g + 1 ≠ 0 := ne_of_gt h4g1Pos
  have h5Eq    : (m170_natF 5 : F) = 4 + 1 := by
    rw [m170_natF_add 4 1, m170_nat4_eq, m170_nat1_eq]

  have hv0_pos : (0 : F) < v0 := div_pos h3gPos h4g1Pos
  have hv0_lt34 : v0 < (3 : F) / 4 := by
    unfold v0 m170_v0Cold
    apply m170_div_lt_of_lt_mul h4g1Pos
    rw [m170_mul_div_assoc (4 * g + 1) 3 4]
    apply m170_lt_div_of_mul_lt four_pos
    apply lt_of_sub_pos
    have hDiff3 : ((4 * g + 1) * 3) - (4 * (3 * g)) = 3 := by
      rw [add_mul (4 * g) 1 3, one_mul]
      have h12 : (4 * g) * 3 = 4 * (3 * g) := by
        rw [mul_comm (4 * g) 3, ← mul_assoc 3 4 g, mul_comm 3 4, mul_assoc 4 3 g]
      rw [h12, add_comm (4 * (3 * g)) 3, add_sub_cancel]
    rw [hDiff3]
    exact three_pos

  have h34_lt1 : (3 : F) / 4 < 1 := by
    apply m170_div_lt_of_lt_mul four_pos
    rw [mul_one, ← m170_nat3_eq, ← m170_nat4_eq, m170_natF_add 3 1, m170_nat1_eq]
    have h0 : m170_natF 3 + (0 : F) < m170_natF 3 + 1 :=
      OrderedField.add_lt_add_left OrderedField.zero_lt_one (m170_natF 3)
    rw [add_zero] at h0
    exact h0

  let u1 := (3 * g + 1) / (4 * g + 1)
  have hPhase1 : (1 + g * v0) / (1 + g) = u1 := by
    unfold v0 m170_v0Cold u1
    apply m170_div_eq_of_mul_eq h1gNe
    apply eq_of_mul_right_cancel h4g1Ne
    have hR : (1 + g * ((3 * g) / (4 * g + 1))) * (4 * g + 1) = (4 * g + 1) + g * (3 * g) := by
      rw [add_mul 1 _ (4 * g + 1), one_mul, m170_mul_div_assoc g (3 * g) (4 * g + 1),
          div_mul_cancel _ h4g1Ne]
    have hL : ((1 + g) * ((3 * g + 1) / (4 * g + 1))) * (4 * g + 1) = (4 * g + 1) + g * (3 * g) := by
      rw [mul_assoc (1 + g) _ (4 * g + 1), div_mul_cancel _ h4g1Ne]
      rw [add_mul 1 g (3 * g + 1), one_mul, mul_add g (3 * g) 1, mul_one]
      rw [add_comm (3 * g + 1) (g * (3 * g) + g), add_assoc (g * (3 * g)) g (3 * g + 1),
          ← add_assoc g (3 * g) 1]
      have h13 : g + 3 * g = 4 * g := by
        rw [← m170_nat3_eq, ← m170_nat4_eq, m170_natF_add 1 3, m170_nat1_eq, add_mul 1 (m170_natF 3) g, one_mul]
      rw [h13, add_comm (g * (3 * g)) (4 * g + 1)]
    exact hL.trans hR.symm

  have hCeq : m170_seriesCeq3 (1 : F) 1 g = g / (2 * g + 1) := by
    unfold m170_seriesCeq3
    rw [one_mul, one_mul, mul_one]
    have hDen : ((1 + g) + g) = 2 * g + 1 := by
      rw [add_assoc 1 g g, ← m170_two_mul g, add_comm 1 (2 * g)]
    rw [hDen]

  have hVloop : (1 * u1 + (-(1 : F)) * 1) + 1 * u1 = (2 * g + 1) / (4 * g + 1) := by
    rw [one_mul u1, mul_one (-(1 : F))]
    rw [add_comm u1 (-1), add_assoc (-1) u1 u1, add_comm (-1) (u1 + u1), ← sub_eq_add_neg (u1 + u1) 1]
    unfold u1
    apply Eq.symm
    apply m170_div_eq_of_mul_eq h4g1Ne
    rw [mul_comm (4 * g + 1) _, sub_mul, add_mul, div_mul_cancel _ h4g1Ne, one_mul]
    rw [add_add_add_comm (3 * g) 1 (3 * g) 1, ← add_mul 3 3 g]
    have h33 : (3 : F) + 3 = 4 + 2 := by
      rw [← m170_nat3_eq, ← m170_nat4_eq, ← m170_nat2_eq, ← m170_natF_add 3 3, ← m170_natF_add 4 2]
    have h11 : (1 : F) + 1 = 1 + 1 := rfl
    rw [h33, add_mul 4 2 g, add_add_add_comm (4 * g) (2 * g) 1 1,
        add_comm (4 * g + 1) (2 * g + 1), add_sub_cancel]

  have hQloop : m170_seriesCeq3 (1 : F) 1 g * ((1 * ((1 + g * v0) / (1 + g)) + (-(1 : F)) * 1) +
      1 * ((1 + g * v0) / (1 + g))) = g / (4 * g + 1) := by
    rw [hPhase1, hCeq, hVloop, m170_div_mul_div g (2 * g + 1) h2g1Ne h4g1Ne]
    apply m170_div_eq_of_mul_eq (mul_ne_zero h2g1Ne h4g1Ne)
    calc
      ((2 * g + 1) * (4 * g + 1)) * (g / (4 * g + 1))
        = (2 * g + 1) * ((4 * g + 1) * (g / (4 * g + 1))) := mul_assoc _ _ _
      _ = g * (2 * g + 1) := by rw [mul_div_cancel_left g h4g1Ne, mul_comm (2 * g + 1) g]

  have hs2_va : s2.va = (2 * g + 1) / (4 * g + 1) := by
    show (1 + g * v0) / (1 + g) - (1 * (m170_seriesCeq3 1 1 g *
      ((1 * ((1 + g * v0) / (1 + g)) + (-(1 : F)) * 1) + 1 * ((1 + g * v0) / (1 + g))))) / 1 =
      (2 * g + 1) / (4 * g + 1)
    rw [hQloop, one_mul, m170_div_one, hPhase1]
    unfold u1
    rw [m170_div_sub_div_same]
    have hNum : (3 * g + 1) - g = 2 * g + 1 := by
      rw [m170_three_mul g, m170_two_mul g, add_comm ((g + g) + g) 1,
          ← add_assoc 1 (g + g) g, add_sub_cancel, add_comm 1 (g + g)]
    rw [hNum]

  have hs2_vb : s2.vb = (m170_natF 5 * g + 1) / (4 * g + 1) := by
    show (1 : F) - ((-(1 : F)) * (m170_seriesCeq3 1 1 g *
      ((1 * ((1 + g * v0) / (1 + g)) + (-(1 : F)) * 1) + 1 * ((1 + g * v0) / (1 + g))))) / 1 =
      (m170_natF 5 * g + 1) / (4 * g + 1)
    rw [hQloop, neg_mul, one_mul, m170_div_one, sub_eq_add_neg 1 _, neg_neg]
    apply Eq.symm
    apply m170_div_eq_of_mul_eq h4g1Ne
    rw [mul_add (4 * g + 1) 1 _, mul_one, mul_div_cancel_left g h4g1Ne]
    rw [h5Eq, add_mul 4 1 g, one_mul, add_comm (4 * g) g, add_assoc g (4 * g) 1, add_comm g (4 * g + 1)]

  have hs2_vc : s2.vc = v0 := by
    show (1 + g * v0) / (1 + g) - (1 * (m170_seriesCeq3 1 1 g *
      ((1 * ((1 + g * v0) / (1 + g)) + (-(1 : F)) * 1) + 1 * ((1 + g * v0) / (1 + g))))) / g = v0
    rw [hQloop, one_mul, hPhase1]
    have hqg : (g / (4 * g + 1)) / g = (1 : F) / (4 * g + 1) := by
      apply m170_div_eq_of_mul_eq hgNe
      rw [m170_mul_div_assoc g 1 (4 * g + 1), mul_one]
    rw [hqg]
    unfold u1 v0 m170_v0Cold
    rw [m170_div_sub_div_same, add_sub_cancel]

  have hVbSub1 : s2.vb - 1 = g / (4 * g + 1) := by
    rw [hs2_vb]
    apply Eq.symm
    apply m170_div_eq_of_mul_eq h4g1Ne
    rw [mul_sub (4 * g + 1) _ 1, mul_div_cancel_left _ h4g1Ne, mul_one]
    rw [h5Eq, add_mul 4 1 g, one_mul, add_comm (4 * g) g, add_assoc g (4 * g) 1, add_sub_cancel]

  have hVbGt1 : (1 : F) < s2.vb := by
    apply lt_of_sub_pos
    rw [hVbSub1]
    exact div_pos hg h4g1Pos

  have hVbLt54 : s2.vb < (m170_natF 5) / 4 := by
    rw [hs2_vb]
    apply m170_div_lt_of_lt_mul h4g1Pos
    rw [m170_mul_div_assoc (4 * g + 1) (m170_natF 5) 4]
    apply m170_lt_div_of_mul_lt four_pos
    apply lt_of_sub_pos
    have hDiff1 : ((4 * g + 1) * m170_natF 5) - (4 * (m170_natF 5 * g + 1)) = 1 := by
      rw [add_mul (4 * g) 1 (m170_natF 5), one_mul, mul_add 4 (m170_natF 5 * g) 1, mul_one]
      have h20 : (4 * g) * m170_natF 5 = 4 * (m170_natF 5 * g) := by
        rw [mul_assoc 4 g (m170_natF 5), mul_comm g (m170_natF 5)]
      rw [h20, m170_cancel_add_left_sub (4 * (m170_natF 5 * g)), h5Eq,
          add_comm (4 : F) 1, add_sub_cancel]
    rw [hDiff1]
    exact OrderedField.zero_lt_one

  have hEnergyEq : m170_primEnergy2 1 1 - m170_primEnergy2 s2.va s2.vb =
      (g * (3 * g + 2)) / (2 * sq (4 * g + 1)) := by
    unfold m170_primEnergy2
    have hSq1 : sq (1 : F) = 1 := one_mul 1
    rw [hSq1, ← m170_two_mul 1, mul_one, hs2_va, hs2_vb]
    rw [m170_sq_div _ h4g1Ne, m170_sq_div _ h4g1Ne, m170_div_add_div_same]
    have hSqNe : sq (4 * g + 1) ≠ 0 := ne_of_gt (sq_pos_of_ne_zero h4g1Ne)
    rw [m170_div_div _ hSqNe two_ne_zero, mul_comm (sq (4 * g + 1)) 2]
    have hTwo2 : (2 : F) / 2 = 1 := m170_div_eq_of_mul_eq two_ne_zero (mul_one 2)
    rw [hTwo2]
    apply Eq.symm
    apply m170_div_eq_of_mul_eq (mul_ne_zero two_ne_zero hSqNe)
    rw [mul_sub (2 * sq (4 * g + 1)) 1 _, mul_one, mul_div_cancel_left _ (mul_ne_zero two_ne_zero hSqNe)]
    have hSplit2 : 2 * sq (4 * g + 1) - (sq (2 * g + 1) + sq (m170_natF 5 * g + 1)) =
        (sq (4 * g + 1) - sq (2 * g + 1)) - (sq (m170_natF 5 * g + 1) - sq (4 * g + 1)) := by
      rw [m170_two_mul (sq (4 * g + 1))]
      rw [sub_eq_add_neg (sq (4 * g + 1) + sq (4 * g + 1)) _, neg_add]
      rw [add_add_add_comm (sq (4 * g + 1)) (sq (4 * g + 1)) (-(sq (2 * g + 1))) (-(sq (m170_natF 5 * g + 1)))]
      rw [← sub_eq_add_neg (sq (4 * g + 1)) (sq (2 * g + 1))]
      have hNegDiff : sq (4 * g + 1) + -(sq (m170_natF 5 * g + 1)) =
          -(sq (m170_natF 5 * g + 1) - sq (4 * g + 1)) := by
        rw [neg_sub, sub_eq_add_neg]
      rw [hNegDiff, ← sub_eq_add_neg]
    rw [hSplit2]
    have hDiffSqGen : ∀ x y : F, sq x - sq y = (x - y) * (x + y) := by
      intro x y
      unfold sq
      rw [sub_mul x y (x + y), mul_add x x y, mul_add y x y, mul_comm y x]
      rw [add_comm (x * x) (x * y), m170_cancel_add_left_sub (x * y) (x * x) (y * y)]
    rw [hDiffSqGen (4 * g + 1) (2 * g + 1), hDiffSqGen (m170_natF 5 * g + 1) (4 * g + 1)]
    have d1 : (4 * g + 1) - (2 * g + 1) = m170_natF 2 * g := by
      rw [add_comm (4 * g) 1, add_comm (2 * g) 1, m170_cancel_add_left_sub 1 (4 * g) (2 * g)]
      rw [← m170_nat4_eq, ← m170_nat2_eq, m170_natF_add 2 2, add_mul, add_sub_cancel]
    have s1_sum : (4 * g + 1) + (2 * g + 1) = m170_natF 6 * g + m170_natF 2 := by
      rw [add_add_add_comm (4 * g) 1 (2 * g) 1, ← m170_nat4_eq, ← m170_nat2_eq,
          ← add_mul (m170_natF 4) (m170_natF 2) g, ← m170_natF_add 4 2]
      have h11 : (1 : F) + 1 = m170_natF 2 := m170_nat2_eq.symm
      rw [h11]
    have d2 : (m170_natF 5 * g + 1) - (4 * g + 1) = g := by
      rw [add_comm (m170_natF 5 * g) 1, add_comm (4 * g) 1, m170_cancel_add_left_sub 1]
      rw [h5Eq, add_mul 4 1 g, one_mul, add_comm (4 * g) g, add_sub_cancel]
    have s2_sum : (m170_natF 5 * g + 1) + (4 * g + 1) = m170_natF 9 * g + m170_natF 2 := by
      rw [add_add_add_comm (m170_natF 5 * g) 1 (4 * g) 1, ← m170_nat4_eq,
          ← add_mul (m170_natF 5) (m170_natF 4) g, ← m170_natF_add 5 4]
      have h11 : (1 : F) + 1 = m170_natF 2 := m170_nat2_eq.symm
      rw [h11]
    rw [d1, s1_sum, d2, s2_sum]
    -- `(m170_natF 2 * g) * (m170_natF 6 * g + m170_natF 2) - g * (m170_natF 9 * g + m170_natF 2) = g * (3 * g + 2)`
    have hFactorG : (m170_natF 2 * g) * (m170_natF 6 * g + m170_natF 2) =
        g * (m170_natF 12 * g + m170_natF 4) := by
      rw [mul_comm (m170_natF 2) g, mul_assoc g (m170_natF 2) _,
          mul_add (m170_natF 2) (m170_natF 6 * g) (m170_natF 2),
          ← mul_assoc (m170_natF 2) (m170_natF 6) g, ← m170_natF_mul 2 6, ← m170_natF_mul 2 2]
    rw [hFactorG, ← mul_sub g (m170_natF 12 * g + m170_natF 4) (m170_natF 9 * g + m170_natF 2)]
    rw [← sub_add_sub_comm (m170_natF 12 * g) (m170_natF 9 * g) (m170_natF 4) (m170_natF 2)]
    rw [← sub_mul (m170_natF 12) (m170_natF 9) g]
    have h12_9 : (m170_natF 12 : F) - m170_natF 9 = 3 := by
      rw [m170_natF_add 9 3, add_comm (m170_natF 9) (m170_natF 3), add_sub_cancel, m170_nat3_eq]
    have h4_2 : (m170_natF 4 : F) - m170_natF 2 = 2 := by
      rw [m170_natF_add 2 2, add_sub_cancel, m170_nat2_eq]
    rw [h12_9, h4_2]

  have hEnergyPos : (0 : F) < m170_primEnergy2 1 1 - m170_primEnergy2 s2.va s2.vb := by
    rw [hEnergyEq]
    exact div_pos (OrderedField.mul_pos hg h3g2Pos)
      (OrderedField.mul_pos two_pos (sq_pos_of_ne_zero h4g1Ne))

  exact ⟨hv0_pos, hv0_lt34, h34_lt1, hs2_va, hs2_vb, hs2_vc, hVbSub1, hVbGt1, hVbLt54,
         hEnergyEq, hEnergyPos⟩

-- ============================================================================
-- THEOREM 11: 4-PHASE ZERO-VOLT ("VACUUM-CATALYST") OVER-UNITY VOLTAGE PUMP
-- ============================================================================
/-- **Theorem 11 (`m170_four_phase_zerovolt_vacuum_catalyst_overunity_pump`)**:
    On primary capacitors `C_A = 1, C_B = 1` initialized at `(1, 1)` together with **two
    completely uncharged (`0 V`) vacuum catalyst capacitors** `C_cat1 = g, C_cat2 = g`
    (`0 < g < 1`) initialized at `(0, 0)`, executing the 4 passive phases (`m170_runVacuumPump4 g`):
    1. Returns **both** catalysts to **exact zero-volt vacuum**: `s4.vc1 = 0` and `s4.vc2 = 0`!
    2. Maps primary capacitors to exact rational closed forms:
       `s4.va = ((sq g + g) + 1) / ((g + 1) * (2 * g + 1))` and
       `s4.vb = ((sq g + 4 * g) + 1) / ((g + 1) * (2 * g + 1))`,
    3. Satisfies `s4.vb - 1 = (g * (1 - g)) / ((g + 1) * (2 * g + 1))` and **strict over-unity
       voltage magnification** `1 < s4.vb` across ALL `g ∈ (0, 1)`,
    4. Satisfies non-negative stepwise Joule dissipation at every single one of the 4 phases! -/
theorem m170_four_phase_zerovolt_vacuum_catalyst_overunity_pump {F : Type u} [OrderedField F]
    (g : F) (hg : (0 : F) < g) (hg1 : g < 1) :
    let s0 : m170_FourCapState F := { va := 1, vb := 1, vc1 := 0, vc2 := 0 }
    let s1 := m170_vacPhase1 g s0
    let s2 := m170_vacPhase2 g s1
    let s3 := m170_vacPhase3 g s2
    let s4 := m170_runVacuumPump4 g;
    s4.vc1 = 0 ∧
    s4.vc2 = 0 ∧
    s4.va = ((sq g + g) + 1) / ((g + 1) * (2 * g + 1)) ∧
    s4.vb = ((sq g + 4 * g) + 1) / ((g + 1) * (2 * g + 1)) ∧
    s4.vb - 1 = (g * (1 - g)) / ((g + 1) * (2 * g + 1)) ∧
    (1 : F) < s4.vb ∧
    (0 : F) ≤ m170_totalEnergy4 g s0 - m170_totalEnergy4 g s1 ∧
    (0 : F) ≤ m170_totalEnergy4 g s1 - m170_totalEnergy4 g s2 ∧
    (0 : F) ≤ m170_totalEnergy4 g s2 - m170_totalEnergy4 g s3 ∧
    (0 : F) ≤ m170_totalEnergy4 g s3 - m170_totalEnergy4 g s4 := by
  intro s0 s1 s2 s3 s4
  have hgNe    : g ≠ 0 := ne_of_gt hg
  have hggPos  : (0 : F) < g + g := add_pos hg hg
  have hggNe   : g + g ≠ 0 := ne_of_gt hggPos
  have hg1Pos  : (0 : F) < g + 1 := add_pos hg OrderedField.zero_lt_one
  have hg1Ne   : g + 1 ≠ 0 := ne_of_gt hg1Pos
  have h1gNe   : 1 + g ≠ 0 := ne_of_gt (add_pos OrderedField.zero_lt_one hg)
  have h2g1Pos : (0 : F) < 2 * g + 1 :=
    add_pos (OrderedField.mul_pos two_pos hg) OrderedField.zero_lt_one
  have h2g1Ne  : 2 * g + 1 ≠ 0 := ne_of_gt h2g1Pos
  have hProdPos : (0 : F) < (g + 1) * (2 * g + 1) := OrderedField.mul_pos hg1Pos h2g1Pos
  have hProdNe  : (g + 1) * (2 * g + 1) ≠ 0 := ne_of_gt hProdPos

  -- Phase 4 exact zeroing (because `s3.vc1 = s3.vc2`)!
  have hs4_eq : s4 = m170_vacPhase4 g s3 := rfl
  have hs3_eqc : s3.vc1 = s3.vc2 := rfl
  have hs4_vc1 : s4.vc1 = 0 := by
    rw [hs4_eq]
    unfold m170_vacPhase4
    dsimp only
    rw [← hs3_eqc, mul_neg g s3.vc1, add_neg_cancel (g * s3.vc1), div_eq_mul_inv, zero_mul]
  have hs4_vc2 : s4.vc2 = 0 := by
    rw [hs4_eq]
    have h1 : (m170_vacPhase4 g s3).vc2 = -((m170_vacPhase4 g s3).vc1) := rfl
    rw [h1, ← hs4_eq, hs4_vc1, neg_zero]

  -- Note `s4.va = s2.va` and `s4.vb = s2.vb`!
  have hs4_va_s2 : s4.va = s2.va := rfl
  have hs4_vb_s2 : s4.vb = s2.vb := rfl

  -- Phase 1 voltages: `s1.va = 1 / (g + 1)`, `s1.vb = 1`, `s1.vc1 = 1 / (g + 1)`, `s1.vc2 = 0`
  have hs1_va : s1.va = (1 : F) / (g + 1) := by
    show ((1 : F) + g * 0) / (1 + g) = 1 / (g + 1)
    rw [mul_zero, add_zero, add_comm 1 g]
  have hs1_vb : s1.vb = 1 := rfl
  have hs1_vc1 : s1.vc1 = (1 : F) / (g + 1) := hs1_va

  have hCeq : m170_seriesCeq3 (1 : F) 1 g = g / (2 * g + 1) := by
    unfold m170_seriesCeq3
    rw [one_mul, one_mul, mul_one, add_assoc 1 g g, ← m170_two_mul g, add_comm 1 (2 * g)]

  -- Phase 2 loop voltage: `(1 * (1/(g+1)) + (-1) * 1) + 1 * (1/(g+1)) = (1 - g) / (g + 1)`
  have hVloop : (1 * s1.va + (-(1 : F)) * s1.vb) + 1 * s1.vc1 = (1 - g) / (g + 1) := by
    rw [hs1_va, hs1_vb, hs1_vc1, one_mul, mul_one (-(1 : F))]
    rw [add_comm ((1 : F) / (g + 1)) (-1), add_assoc (-1) _ _, add_comm (-1) _,
        ← sub_eq_add_neg _ 1, m170_div_add_div_same]
    apply Eq.symm
    apply m170_div_eq_of_mul_eq hg1Ne
    rw [mul_comm (g + 1) _, sub_mul, div_mul_cancel _ hg1Ne, one_mul]
    have h11_g1 : ((1 : F) + 1) - (g + 1) = 1 - g := by
      rw [add_comm g 1, m170_cancel_add_left_sub 1 1 g]
    rw [h11_g1]

  have hQloop : m170_seriesCeq3 (1 : F) 1 g * ((1 * s1.va + (-(1 : F)) * s1.vb) + 1 * s1.vc1) =
      (g * (1 - g)) / ((g + 1) * (2 * g + 1)) := by
    rw [hCeq, hVloop, m170_div_mul_div g (1 - g) h2g1Ne hg1Ne, mul_comm (2 * g + 1) (g + 1)]

  have hs4_va : s4.va = ((sq g + g) + 1) / ((g + 1) * (2 * g + 1)) := by
    rw [hs4_va_s2]
    show s1.va - (1 * (m170_seriesCeq3 1 1 g * ((1 * s1.va + (-(1 : F)) * s1.vb) + 1 * s1.vc1))) / 1 = _
    rw [hQloop, one_mul, m170_div_one, hs1_va]
    apply Eq.symm
    apply m170_div_eq_of_mul_eq hProdNe
    rw [mul_sub ((g + 1) * (2 * g + 1)) ((1 : F) / (g + 1)) _,
        mul_div_cancel_left (g * (1 - g)) hProdNe]
    have hFirst : ((g + 1) * (2 * g + 1)) * ((1 : F) / (g + 1)) = 2 * g + 1 := by
      rw [mul_comm (g + 1) (2 * g + 1), mul_assoc (2 * g + 1) (g + 1) _,
          mul_div_cancel_left 1 hg1Ne, mul_one]
    rw [hFirst, mul_sub g 1 g, mul_one]
    unfold sq
    rw [sub_eq_add_neg (2 * g + 1) (g - g * g), neg_sub]
    rw [m170_two_mul g]
    rw [sub_eq_add_neg (g * g) g, ← add_assoc ((g + g) + 1) (g * g) (-g)]
    rw [add_comm ((g + g) + 1) (g * g), add_assoc (g * g) ((g + g) + 1) (-g)]
    have hgCancel : ((g + g) + 1) + (-g) = g + 1 := by
      rw [add_comm (g + g) 1, ← add_assoc 1 g g, add_assoc (1 + g) g (-g),
          add_neg_cancel g, add_zero, add_comm 1 g]
    rw [hgCancel, add_assoc (g * g) g 1]

  have hs4_vb_sub1 : s4.vb - 1 = (g * (1 - g)) / ((g + 1) * (2 * g + 1)) := by
    rw [hs4_vb_s2]
    show (s1.vb - ((-(1 : F)) * (m170_seriesCeq3 1 1 g * ((1 * s1.va + (-(1 : F)) * s1.vb) + 1 * s1.vc1))) / 1) - 1 = _
    rw [hQloop, hs1_vb, neg_mul, one_mul, m170_div_one, sub_eq_add_neg 1 _, neg_neg]
    rw [add_comm (1 : F) _, add_sub_cancel]

  have hs4_vb : s4.vb = ((sq g + 4 * g) + 1) / ((g + 1) * (2 * g + 1)) := by
    have h1 : s4.vb = 1 + (g * (1 - g)) / ((g + 1) * (2 * g + 1)) := by
      rw [← hs4_vb_sub1, add_comm 1 (s4.vb - 1), sub_add_cancel]
    rw [h1]
    apply Eq.symm
    apply m170_div_eq_of_mul_eq hProdNe
    rw [mul_add ((g + 1) * (2 * g + 1)) 1 _, mul_one, mul_div_cancel_left (g * (1 - g)) hProdNe]
    -- Expand `(g + 1) * (2 * g + 1) + (g - g * g) = (g * g + 4 * g) + 1`!
    unfold sq
    rw [add_mul g 1 (2 * g + 1), one_mul, mul_add g (2 * g) 1, mul_one, mul_sub g 1 g, mul_one]
    have h2gg : g * (2 * g) = (g * g) + (g * g) := by
      rw [m170_two_mul g, mul_add g g g]
    rw [h2gg]
    -- `(((g*g + g*g) + g) + (2*g + 1)) + (g - g*g) = (g*g + 4*g) + 1`
    rw [m170_two_mul g, m170_four_mul g]
    rw [← add_assoc ((g * g + g * g) + g) (g + g) 1, add_comm (((g * g + g * g) + g) + (g + g)) 1]
    rw [add_assoc 1 (((g * g + g * g) + g) + (g + g)) (g - g * g)]
    rw [add_assoc (g * g + g * g) g (g + g), add_comm (g * g + g * g) (g + (g + g))]
    rw [add_assoc (g + (g + g)) (g * g + g * g) (g - g * g)]
    have hSubGG : (g * g + g * g) + (g - g * g) = g * g + g := by
      rw [sub_eq_add_neg g (g * g), add_comm g (-(g * g)),
          ← add_assoc (g * g + g * g) (-(g * g)) g,
          add_assoc (g * g) (g * g) (-(g * g)), add_neg_cancel, add_zero]
    rw [hSubGG]
    rw [← add_assoc (g + (g + g)) (g * g) g, add_comm (g + (g + g)) (g * g),
        add_assoc (g * g) (g + (g + g)) g]
    have h4gEq : (g + (g + g)) + g = (g + g) + (g + g) := by
      rw [← add_assoc g g g, add_assoc (g + g) g g]
    rw [h4gEq, add_comm 1 _]

  have hs4_vb_gt1 : (1 : F) < s4.vb := by
    apply lt_of_sub_pos
    rw [hs4_vb_sub1]
    exact div_pos (OrderedField.mul_pos hg (sub_pos_of_lt hg1)) hProdPos

  -- Stepwise non-negative Joule dissipation across all 4 phases!
  have hE4_split : ∀ (x y : m170_FourCapState F),
      x.vc2 = y.vc2 →
      m170_totalEnergy4 g x - m170_totalEnergy4 g y =
        m170_totalEnergy3 g { va := x.va, vb := x.vb, vc := x.vc1 } -
          m170_totalEnergy3 g { va := y.va, vb := y.vb, vc := y.vc1 } := by
    intro x y hc2
    unfold m170_totalEnergy4 m170_totalEnergy3
    dsimp only
    rw [m170_div_sub_div_same, m170_div_sub_div_same, hc2]
    rw [mul_add g (sq x.vc1) (sq y.vc2), mul_add g (sq y.vc1) (sq y.vc2)]
    rw [← add_assoc (sq x.va + sq x.vb) (g * sq x.vc1) (g * sq y.vc2)]
    rw [← add_assoc (sq y.va + sq y.vb) (g * sq y.vc1) (g * sq y.vc2)]
    rw [add_comm ((sq x.va + sq x.vb) + g * sq x.vc1) (g * sq y.vc2)]
    rw [add_comm ((sq y.va + sq y.vb) + g * sq y.vc1) (g * sq y.vc2)]
    rw [m170_cancel_add_left_sub (g * sq y.vc2)]

  have hDiss1 : (0 : F) ≤ m170_totalEnergy4 g s0 - m170_totalEnergy4 g s1 := by
    rw [hE4_split s0 s1 rfl]
    exact (m170_step_charge_conservation_and_joule_sos g hg { va := 1, vb := 1, vc := 0 }).2.2.2.2.2 .ac

  have hDiss2 : (0 : F) ≤ m170_totalEnergy4 g s1 - m170_totalEnergy4 g s2 := by
    rw [hE4_split s1 s2 rfl]
    have hW_eq : ∀ z : m170_ThreeCapState F, m170_totalEnergy3 g z = m170_weightedEnergy3 1 1 g z := by
      intro z
      unfold m170_totalEnergy3 m170_weightedEnergy3
      rw [one_mul, one_mul]
    rw [hW_eq, hW_eq]
    have hSqNeg1 : sq (-(1 : F)) = 1 := by
      unfold sq
      rw [neg_mul_neg, one_mul]
    exact (m170_three_branch_series_loop_kcl_kvl_and_joule_sos 1 1 g 1 (-1) 1
      { va := s1.va, vb := s1.vb, vc := s1.vc1 }
      OrderedField.zero_lt_one OrderedField.zero_lt_one hg
      (one_mul 1) hSqNeg1 (one_mul 1)).2.2.2.2

  -- Phases 3 & 4 act purely as 2-capacitor passive merges on `(C_cat1 = g, C_cat2 = g)`!
  have hE4_cat_split : ∀ (x y : m170_FourCapState F),
      x.va = y.va → x.vb = y.vb →
      m170_totalEnergy4 g x - m170_totalEnergy4 g y =
        ((g * sq x.vc1 + g * sq x.vc2) / 2) - ((g * sq y.vc1 + g * sq y.vc2) / 2) := by
    intro x y ha hb
    unfold m170_totalEnergy4
    rw [m170_div_sub_div_same, m170_div_sub_div_same, ha, hb]
    rw [m170_cancel_add_left_sub (sq y.va + sq y.vb), mul_add g (sq x.vc1) (sq x.vc2),
        mul_add g (sq y.vc1) (sq y.vc2)]

  have hTwoCapG := (m170_two_cap_all_passive_graphs_no_magnification g g hg hg).2.1

  have hDiss3 : (0 : F) ≤ m170_totalEnergy4 g s2 - m170_totalEnergy4 g s3 := by
    rw [hE4_cat_split s2 s3 rfl rfl]
    let op3 : m170_TwoCapPassiveOp := { merged := true, sInA := true, sInB := true, sOutA := true, sOutB := true }
    have hStep3 := hTwoCapG op3 (Prod.mk s2.vc1 s2.vc2)
    unfold m170_stepTwoCapPassive m170_signB at hStep3
    dsimp only at hStep3
    rw [if_pos rfl] at hStep3
    dsimp only at hStep3
    rw [one_mul, one_mul, one_mul] at hStep3
    exact hStep3

  have hDiss4 : (0 : F) ≤ m170_totalEnergy4 g s3 - m170_totalEnergy4 g s4 := by
    rw [hs4_eq, hE4_cat_split s3 (m170_vacPhase4 g s3) rfl rfl]
    let op4 : m170_TwoCapPassiveOp := { merged := true, sInA := true, sInB := false, sOutA := true, sOutB := false }
    have hStep4 := hTwoCapG op4 (Prod.mk s3.vc1 s3.vc2)
    unfold m170_stepTwoCapPassive m170_signB at hStep4
    dsimp only at hStep4
    rw [if_pos rfl] at hStep4
    dsimp only at hStep4
    have hNeg1Mul : ∀ z : F, (-(1 : F)) * z = -z := fun z => by rw [neg_mul, one_mul]
    rw [one_mul, one_mul, hNeg1Mul, hNeg1Mul] at hStep4
    exact hStep4

  exact ⟨hs4_vc1, hs4_vc2, hs4_va, hs4_vb, hs4_vb_sub1, hs4_vb_gt1,
         hDiss1, hDiss2, hDiss3, hDiss4⟩

-- ============================================================================
-- THEOREM 12: COTS HARDWARE RATIONAL MASTER WITNESS (PACK 52 BENCHMARK ANCHOR)
-- ============================================================================
/-- **Theorem 12 (`m170_electrostatic_catalysis_cots_rational_master_witness`)**:
    Over **ANY** `OrderedField F`, simultaneously certifies all three COTS hardware benchmarks
    verified in `ngspice-39` SPICE Pack 52:
    1. **3-Phase Parallel RC Order Inversion & Heptagon Optimality (`g = 1, v0 = 3/5`)**:
       `(1, 0, 3/5) ↦ (2/5, 3/5, 3/5)` with `2/5 < 1/2 < 3/5`, exact catalyst restoration
       `3/5`, total loss `6/25 < 1/4`, and universal optimality `sf.vb ≤ 3/5` across ALL
       finite parallel schedules `ops : List m170_ParOp` and ALL `v0 : F`!
    2. **2-Phase Sub-Unity Cold-Catalyst Over-Unity Pump (`g = 1, v0 = 3/5 < 1`)**:
       `(1, 1, 3/5) ↦ (3/5, 6/5, 3/5)` with `1 < 6/5` (`+20%` over-unity boost), exact
       catalyst restoration `3/5`, and exact `1/10` total Joule loss (`90%` efficiency)!
    3. **4-Phase Zero-Volt Vacuum-Catalyst Over-Unity Pump (`g = 1/3`)**:
       `(1, 1, 0, 0) ↦ (13/20, 11/10, 0, 0)` with `1 < 11/10` (`+10%` over-unity boost)
       and exact dual zero-volt vacuum restoration `(0, 0)`, whereas **every** signed-parallel
       + H-bridge schedule without the series loop remains strictly confined to `[-1, 1]`! -/
theorem m170_electrostatic_catalysis_cots_rational_master_witness {F : Type u} [OrderedField F] :
    let n3 : F := m170_natF 3
    let n5 : F := m170_natF 5
    let n6 : F := m170_natF 6
    let n10 : F := m170_natF 10
    let n11 : F := m170_natF 11
    let n13 : F := m170_natF 13
    let n20 : F := m170_natF 20
    let n25 : F := m170_natF 25
    let sPar := m170_runPar (1 : F) m170_catInvertSchedule { va := 1, vb := 0, vc := n3 / n5 }
    let sCold := m170_runColdPump2 (1 : F) (n3 / n5)
    let sVac := m170_runVacuumPump4 ((1 : F) / 3);
    -- 1. Parallel RC Catalytic Order Inversion & Universal Heptagon Ceiling
    sPar.va = (2 : F) / n5 ∧
    sPar.vb = n3 / n5 ∧
    sPar.vc = n3 / n5 ∧
    sPar.va < (1 : F) / 2 ∧
    (1 : F) / 2 < sPar.vb ∧
    m170_wordDissPar 1 m170_catInvertSchedule { va := 1, vb := 0, vc := n3 / n5 } = n6 / n25 ∧
    (∀ (ops : List m170_ParOp) (v0 : F),
      (m170_runPar 1 ops (m170_hepP0 v0)).vc = v0 →
        (m170_runPar 1 ops (m170_hepP0 v0)).vb ≤ n3 / n5) ∧
    -- 2. 2-Phase Sub-Unity Cold-Catalyst Over-Unity Pump
    n3 / n5 < (1 : F) ∧
    sCold.va = n3 / n5 ∧
    sCold.vb = n6 / n5 ∧
    sCold.vc = n3 / n5 ∧
    (1 : F) < sCold.vb ∧
    m170_primEnergy2 1 1 - m170_primEnergy2 sCold.va sCold.vb = (1 : F) / n10 ∧
    -- 3. 4-Phase Zero-Volt Vacuum-Catalyst Over-Unity Pump vs Signed-Parallel Barrier
    sVac.vc1 = 0 ∧
    sVac.vc2 = 0 ∧
    sVac.va = n13 / n20 ∧
    sVac.vb = n11 / n10 ∧
    (1 : F) < sVac.vb ∧
    (∀ (ops : List (m170_SignedParStepN 4)) (V0 : Fin 4 → F),
      (∀ i : Fin 4, -(1 : F) ≤ V0 i ∧ V0 i ≤ 1) →
      (∀ i : Fin 4,
        -(1 : F) ≤ m170_runSignedParN (fun _ => (1 : F)) ops V0 i ∧
        m170_runSignedParN (fun _ => (1 : F)) ops V0 i ≤ 1)) := by
  intro n3 n5 n6 n10 n11 n13 n20 n25 sPar sCold sVac
  have h1Pos  : (0 : F) < 1 := OrderedField.zero_lt_one
  have h3Ne   : (3 : F) ≠ 0 := ne_of_gt three_pos
  have h5Pos  : (0 : F) < n5 := m170_natF_succ_pos 4
  have h5Ne   : n5 ≠ 0 := ne_of_gt h5Pos
  have h10Pos : (0 : F) < n10 := m170_natF_succ_pos 9
  have h10Ne  : n10 ≠ 0 := ne_of_gt h10Pos
  have h20Pos : (0 : F) < n20 := m170_natF_succ_pos 19
  have h20Ne  : n20 ≠ 0 := ne_of_gt h20Pos
  have h25Ne  : n25 ≠ 0 := ne_of_gt (m170_natF_succ_pos 24)

  -- Useful small `natF` identifications
  have h_1p2 : (1 : F) + 2 * 1 = n3 := by
    rw [mul_one, ← m170_nat1_eq, ← m170_nat2_eq, ← m170_natF_add 1 2]
  have h_2p3 : (2 : F) + 3 * 1 = n5 := by
    rw [mul_one, ← m170_nat2_eq, ← m170_nat3_eq, ← m170_natF_add 2 3]
  have h_4p1 : (4 : F) * 1 + 1 = n5 := by
    rw [mul_one, ← m170_nat4_eq, ← m170_nat1_eq, ← m170_natF_add 4 1]
  have h_v0_1 : m170_v0StarPar (1 : F) = n3 / n5 := by
    unfold m170_v0StarPar
    rw [h_1p2, h_2p3]
  have h_v0_cold1 : m170_v0Cold (1 : F) = n3 / n5 := by
    unfold m170_v0Cold
    rw [mul_one, ← m170_nat3_eq, h_4p1]

  -- 1. Parallel RC Witness (`g = 1`)
  have hT4 := m170_three_phase_catalytic_rc_order_inversion (1 : F) h1Pos
  have hSq1 : sq (1 : F) = 1 := one_mul 1
  have hsParEq : sPar = m170_runPar (1 : F) m170_catInvertSchedule { va := 1, vb := 0, vc := m170_v0StarPar (1 : F) } := by
    show m170_runPar (1 : F) m170_catInvertSchedule { va := 1, vb := 0, vc := n3 / n5 } =
      m170_runPar (1 : F) m170_catInvertSchedule { va := 1, vb := 0, vc := m170_v0StarPar (1 : F) }
    rw [h_v0_1]
  have hsPar_va : sPar.va = (2 : F) / n5 := by
    rw [hsParEq, hT4.1, h_2p3]
    rfl
  have hsPar_vb : sPar.vb = n3 / n5 := by
    rw [hsParEq, hT4.2.1, h_1p2, h_2p3]
  have hsPar_vc : sPar.vc = n3 / n5 := by
    rw [hsParEq, hT4.2.2.1, h_v0_1]
  have hsPar_lt : sPar.va < (1 : F) / 2 := by
    rw [hsParEq]
    exact hT4.2.2.2.1
  have hsPar_gt : (1 : F) / 2 < sPar.vb := by
    rw [hsParEq]
    exact hT4.2.2.2.2.1
  have hsPar_diss : m170_wordDissPar 1 m170_catInvertSchedule { va := 1, vb := 0, vc := n3 / n5 } =
      n6 / n25 := by
    rw [← h_v0_1, hT4.2.2.2.2.2.2.2.1, h_2p3]
    rw [m170_sq_div 1 h5Ne, hSq1, m170_div_sub_div_same]
    apply m170_div_eq_of_mul_eq four_ne_zero
    apply eq_of_mul_right_cancel h25Ne
    have hSq5 : sq n5 = n25 := (m170_natF_mul 5 5).symm
    rw [hSq5, sub_mul 1 ((1 : F) / n25) n25, one_mul, div_mul_cancel 1 h25Ne]
    have h4x6 : (4 : F) * (n6 / n25) * n25 = m170_natF 24 := by
      rw [mul_assoc 4 (n6 / n25) n25, div_mul_cancel n6 h25Ne, ← m170_nat4_eq, ← m170_natF_mul 4 6]
    rw [h4x6]
    have h25_24 : (n25 : F) - 1 = m170_natF 24 := by
      show (m170_natF 24 + 1) - 1 = m170_natF 24
      exact add_sub_cancel _ 1
    rw [h25_24]
  have hUniv1 : ∀ (ops : List m170_ParOp) (v0 : F),
      (m170_runPar 1 ops (m170_hepP0 v0)).vc = v0 →
        (m170_runPar 1 ops (m170_hepP0 v0)).vb ≤ n3 / n5 := by
    intro ops v0 hvc
    have hU := (m170_universal_one_catalyst_parallel_ceiling (1 : F) v0 h1Pos ops).2 hvc
    rw [h_1p2, h_2p3] at hU
    exact hU

  -- 2. Cold-Catalyst Over-Unity Pump Witness (`g = 1`)
  have hT10 := m170_two_phase_subunity_cold_catalyst_overunity_pump (1 : F) h1Pos
  have h35_lt1 : n3 / n5 < (1 : F) := by
    rw [← h_v0_cold1]
    exact OrderedField.lt_trans hT10.2.1 hT10.2.2.1
  have hsColdEq : sCold = m170_runColdPump2 (1 : F) (m170_v0Cold (1 : F)) := by
    show m170_runColdPump2 (1 : F) (n3 / n5) = m170_runColdPump2 (1 : F) (m170_v0Cold (1 : F))
    rw [h_v0_cold1]
  have hsCold_va : sCold.va = n3 / n5 := by
    rw [hsColdEq, hT10.2.2.2.1, mul_one, h_4p1]
    have h21 : (2 : F) + 1 = n3 := m170_nat3_eq.symm
    rw [h21]
  have hsCold_vb : sCold.vb = n6 / n5 := by
    rw [hsColdEq, hT10.2.2.2.2.1, mul_one, h_4p1]
    rfl
  have hsCold_vc : sCold.vc = n3 / n5 := by
    rw [hsColdEq, hT10.2.2.2.2.2.1, h_v0_cold1]
  have hsCold_gt1 : (1 : F) < sCold.vb := by
    rw [hsColdEq]
    exact hT10.2.2.2.2.2.2.2.1
  have hsCold_loss : m170_primEnergy2 1 1 - m170_primEnergy2 sCold.va sCold.vb = (1 : F) / n10 := by
    rw [hsColdEq, hT10.2.2.2.2.2.2.2.2.2.1, one_mul, mul_one, h_4p1]
    have h32 : (3 : F) + 2 = n5 := by
      rw [← m170_nat3_eq, ← m170_nat2_eq, ← m170_natF_add 3 2]
    have hSq5 : sq n5 = n25 := (m170_natF_mul 5 5).symm
    rw [h32, hSq5]
    apply m170_div_eq_of_mul_eq (mul_ne_zero two_ne_zero h25Ne)
    apply eq_of_mul_right_cancel h10Ne
    rw [mul_assoc (2 * n25) ((1 : F) / n10) n10, div_mul_cancel 1 h10Ne, mul_one]
    rw [← m170_nat2_eq, ← m170_natF_mul 2 25, ← m170_natF_mul 5 10]

  -- 3. Zero-Volt Vacuum-Catalyst Over-Unity Pump Witness (`g = 1/3`)
  have h13Pos : (0 : F) < (1 : F) / 3 := div_pos h1Pos three_pos
  have h13Lt1 : (1 : F) / 3 < 1 := by
    apply m170_div_lt_of_lt_mul three_pos
    rw [mul_one, ← m170_nat1_eq, ← m170_nat3_eq, m170_natF_add 1 2]
    have h0 := OrderedField.add_lt_add_left (m170_natF_succ_pos 1 : (0 : F) < m170_natF 2) (m170_natF 1 : F)
    rw [add_zero] at h0
    exact h0
  have hT11 := m170_four_phase_zerovolt_vacuum_catalyst_overunity_pump ((1 : F) / 3) h13Pos h13Lt1
  have hSq3 : sq (3 : F) = m170_natF 9 := by
    unfold sq
    rw [← m170_nat3_eq, ← m170_natF_mul 3 3]
  have h9Pos : (0 : F) < m170_natF 9 := m170_natF_succ_pos 8
  have h9Ne  : (m170_natF 9 : F) ≠ 0 := ne_of_gt h9Pos
  have hDen9 : (m170_natF 9 : F) * ((((1 : F) / 3) + 1) * (2 * ((1 : F) / 3) + 1)) = n20 := by
    have hFac : (m170_natF 9 : F) = (3 : F) * 3 := by
      rw [← hSq3]; rfl
    rw [hFac, mul_mul_mul_comm 3 3 (((1 : F) / 3) + 1) (2 * ((1 : F) / 3) + 1)]
    have p1 : (3 : F) * (((1 : F) / 3) + 1) = m170_natF 4 := by
      rw [mul_add 3 ((1 : F) / 3) 1, mul_div_cancel_left 1 h3Ne, mul_one,
          ← m170_nat1_eq, ← m170_nat3_eq, ← m170_natF_add 1 3]
    have p2 : (3 : F) * (2 * ((1 : F) / 3) + 1) = n5 := by
      rw [mul_add 3 (2 * ((1 : F) / 3)) 1, mul_one, m170_mul_div_assoc 2 1 3, mul_one,
          mul_div_cancel_left 2 h3Ne, ← m170_nat2_eq, ← m170_nat3_eq, ← m170_natF_add 2 3]
    rw [p1, p2, ← m170_natF_mul 4 5]

  have hsVac_va : sVac.va = n13 / n20 := by
    rw [hT11.2.2.1]
    have hDenNe : (((1 : F) / 3) + 1) * (2 * ((1 : F) / 3) + 1) ≠ 0 := by
      intro h0
      have hz : (n20 : F) = 0 := by rw [← hDen9, h0, mul_zero]
      exact h20Ne hz
    apply m170_div_eq_of_mul_eq hDenNe
    apply eq_of_mul_right_cancel h9Ne
    have hL : (((((1 : F) / 3) + 1) * (2 * ((1 : F) / 3) + 1)) * (n13 / n20)) * m170_natF 9 = n13 := by
      rw [mul_comm _ (m170_natF 9), ← mul_assoc (m170_natF 9) _ (n13 / n20), hDen9,
          mul_div_cancel_left n13 h20Ne]
    have hR : ((sq ((1 : F) / 3) + (1 : F) / 3) + 1) * m170_natF 9 = n13 := by
      rw [m170_sq_div 1 h3Ne, hSq1, hSq3]
      rw [add_mul _ 1 (m170_natF 9), one_mul, add_mul _ ((1 : F) / 3) (m170_natF 9),
          div_mul_cancel 1 h9Ne]
      have h13_9 : ((1 : F) / 3) * m170_natF 9 = m170_natF 3 := by
        rw [← hSq3]
        unfold sq
        rw [← mul_assoc ((1 : F) / 3) 3 3, div_mul_cancel 1 h3Ne, one_mul, ← m170_nat3_eq]
      rw [h13_9, ← m170_nat1_eq, ← m170_natF_add 1 3, ← m170_natF_add 4 9]
    exact hL.trans hR.symm

  have hsVac_vb : sVac.vb = n11 / n10 := by
    rw [hT11.2.2.2.1]
    have hDenNe : (((1 : F) / 3) + 1) * (2 * ((1 : F) / 3) + 1) ≠ 0 := by
      intro h0
      have hz : (n20 : F) = 0 := by rw [← hDen9, h0, mul_zero]
      exact h20Ne hz
    apply m170_div_eq_of_mul_eq hDenNe
    apply eq_of_mul_right_cancel h9Ne
    have hL : (((((1 : F) / 3) + 1) * (2 * ((1 : F) / 3) + 1)) * (n11 / n10)) * m170_natF 9 =
        m170_natF 22 := by
      rw [mul_comm _ (m170_natF 9), ← mul_assoc (m170_natF 9) _ (n11 / n10), hDen9]
      have h20_10 : n20 = m170_natF 2 * n10 := m170_natF_mul 2 10
      rw [h20_10, mul_assoc (m170_natF 2) n10 (n11 / n10), mul_div_cancel_left n11 h10Ne,
          ← m170_natF_mul 2 11]
    have hR : ((sq ((1 : F) / 3) + 4 * ((1 : F) / 3)) + 1) * m170_natF 9 = m170_natF 22 := by
      rw [m170_sq_div 1 h3Ne, hSq1, hSq3]
      rw [add_mul _ 1 (m170_natF 9), one_mul, add_mul _ (4 * ((1 : F) / 3)) (m170_natF 9),
          div_mul_cancel 1 h9Ne]
      have h43_9 : (4 * ((1 : F) / 3)) * m170_natF 9 = m170_natF 12 := by
        rw [mul_assoc 4 ((1 : F) / 3) (m170_natF 9)]
        have h13_9 : ((1 : F) / 3) * m170_natF 9 = m170_natF 3 := by
          rw [← hSq3]
          unfold sq
          rw [← mul_assoc ((1 : F) / 3) 3 3, div_mul_cancel 1 h3Ne, one_mul, ← m170_nat3_eq]
        rw [h13_9, ← m170_nat4_eq, ← m170_natF_mul 4 3]
      rw [h43_9, ← m170_nat1_eq, ← m170_natF_add 1 12, ← m170_natF_add 13 9]
    exact hL.trans hR.symm

  have hSignedBarrier : ∀ (ops : List (m170_SignedParStepN 4)) (V0 : Fin 4 → F),
      (∀ i : Fin 4, -(1 : F) ≤ V0 i ∧ V0 i ≤ 1) →
      (∀ i : Fin 4,
        -(1 : F) ≤ m170_runSignedParN (fun _ => (1 : F)) ops V0 i ∧
        m170_runSignedParN (fun _ => (1 : F)) ops V0 i ≤ 1) :=
    fun ops V0 hV0 => m170_signed_parallel_hbridge_linf_no_magnification.1
      4 (fun _ => (1 : F)) 1 ops V0 (fun _ => h1Pos) hV0

  exact ⟨hsPar_va, hsPar_vb, hsPar_vc, hsPar_lt, hsPar_gt, hsPar_diss, hUniv1,
         h35_lt1, hsCold_va, hsCold_vb, hsCold_vc, hsCold_gt1, hsCold_loss,
         hT11.1, hT11.2.1, hsVac_va, hsVac_vb, hT11.2.2.2.2.2.1, hSignedBarrier⟩

end M170ElectrostaticCatalysisHeptagonVacuumPumpModule
