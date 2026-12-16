/-!
================================================================================
MODULE M138: POLARITY-INVERTING H-BRIDGE SIGNED-CHARGE ANTI-BRAID,
EQUAL-CAPACITANCE TOTAL ENERGY ANNIHILATION & FRUSTRATED SIGNED-GRAPH CONTRACTION
================================================================================
Constructed strictly bottom-up from raw elementary circuit building blocks over
an arbitrary `OrderedField F` (`Init`-only, zero external imports, zero `simp`,
zero `funext`, zero `propext`, zero `Quot.sound`, zero `Classical.choice`, zero
`sorryAx`, zero `OfNat` instances, zero postulated conservation laws or No-Go
decrees).
================================================================================
-/

section M138PolarityInvertingSignedBraidModule

structure m138_Cap3Bank (F : Type u) where
  C1 : F
  C2 : F
  C3 : F

structure m138_Cap3State (F : Type u) where
  v1 : F
  v2 : F
  v3 : F

def m138_invShareVa {F : Type u} [OrderedField F] (Ca Cb va vb : F) : F :=
  (Ca * va - Cb * vb) / (Ca + Cb)

def m138_invShareVb {F : Type u} [OrderedField F] (Ca Cb va vb : F) : F :=
  -((Ca * va - Cb * vb) / (Ca + Cb))

def m138_normShareV {F : Type u} [OrderedField F] (Ca Cb va vb : F) : F :=
  (Ca * va + Cb * vb) / (Ca + Cb)

def m138_twoPairE {F : Type u} [OrderedField F] (Ca Cb va vb : F) : F :=
  Ca * sq va + Cb * sq vb

def m138_twoInvHeat {F : Type u} [OrderedField F] (Ca Cb va vb : F) : F :=
  (Ca * Cb * sq (va + vb)) / (Ca + Cb)

def m138_twoNormHeat {F : Type u} [OrderedField F] (Ca Cb va vb : F) : F :=
  (Ca * Cb * sq (va - vb)) / (Ca + Cb)

def m138_cap3TotalC {F : Type u} [OrderedField F] (B : m138_Cap3Bank F) : F :=
  (B.C1 + B.C2) + B.C3

def m138_cap3UnsignedQ {F : Type u} [OrderedField F]
    (B : m138_Cap3Bank F) (s : m138_Cap3State F) : F :=
  (B.C1 * s.v1 + B.C2 * s.v2) + B.C3 * s.v3

def m138_cap3SignedQ {F : Type u} [OrderedField F]
    (B : m138_Cap3Bank F) (s : m138_Cap3State F) : F :=
  (B.C1 * s.v1 + B.C2 * s.v2) - B.C3 * s.v3

def m138_cap3TwoE {F : Type u} [OrderedField F]
    (B : m138_Cap3Bank F) (s : m138_Cap3State F) : F :=
  (B.C1 * sq s.v1 + B.C2 * sq s.v2) + B.C3 * sq s.v3

def m138_cap3TwoUnsignedFreeE {F : Type u} [OrderedField F]
    (B : m138_Cap3Bank F) (s : m138_Cap3State F) : F :=
  m138_cap3TwoE B s - sq (m138_cap3UnsignedQ B s) / m138_cap3TotalC B

def m138_cap3TwoSignedFreeE {F : Type u} [OrderedField F]
    (B : m138_Cap3Bank F) (s : m138_Cap3State F) : F :=
  m138_cap3TwoE B s - sq (m138_cap3SignedQ B s) / m138_cap3TotalC B

def m138_cap3SignedEquilV {F : Type u} [OrderedField F]
    (B : m138_Cap3Bank F) (s : m138_Cap3State F) : F :=
  m138_cap3SignedQ B s / m138_cap3TotalC B

def m138_gaugeFlip3 {F : Type u} [OrderedField F]
    (s : m138_Cap3State F) : m138_Cap3State F :=
  { v1 := s.v1, v2 := s.v2, v3 := -s.v3 }

def m138_share12Pos {F : Type u} [OrderedField F]
    (B : m138_Cap3Bank F) (s : m138_Cap3State F) : m138_Cap3State F :=
  let vm := (B.C1 * s.v1 + B.C2 * s.v2) / (B.C1 + B.C2)
  { v1 := vm, v2 := vm, v3 := s.v3 }

def m138_share23Pos {F : Type u} [OrderedField F]
    (B : m138_Cap3Bank F) (s : m138_Cap3State F) : m138_Cap3State F :=
  let vm := (B.C2 * s.v2 + B.C3 * s.v3) / (B.C2 + B.C3)
  { v1 := s.v1, v2 := vm, v3 := vm }

def m138_share23Neg {F : Type u} [OrderedField F]
    (B : m138_Cap3Bank F) (s : m138_Cap3State F) : m138_Cap3State F :=
  let vm := (B.C2 * s.v2 - B.C3 * s.v3) / (B.C2 + B.C3)
  { v1 := s.v1, v2 := vm, v3 := -vm }

def m138_share31Neg {F : Type u} [OrderedField F]
    (B : m138_Cap3Bank F) (s : m138_Cap3State F) : m138_Cap3State F :=
  let vm := (B.C3 * s.v3 - B.C1 * s.v1) / (B.C3 + B.C1)
  { v1 := -vm, v2 := s.v2, v3 := vm }

def m138_twoHeat12Pos {F : Type u} [OrderedField F]
    (B : m138_Cap3Bank F) (s : m138_Cap3State F) : F :=
  (B.C1 * B.C2 * sq (s.v1 - s.v2)) / (B.C1 + B.C2)

def m138_twoHeat23Pos {F : Type u} [OrderedField F]
    (B : m138_Cap3Bank F) (s : m138_Cap3State F) : F :=
  (B.C2 * B.C3 * sq (s.v2 - s.v3)) / (B.C2 + B.C3)

def m138_twoHeat23Neg {F : Type u} [OrderedField F]
    (B : m138_Cap3Bank F) (s : m138_Cap3State F) : F :=
  (B.C2 * B.C3 * sq (s.v2 + s.v3)) / (B.C2 + B.C3)

def m138_twoHeat31Neg {F : Type u} [OrderedField F]
    (B : m138_Cap3Bank F) (s : m138_Cap3State F) : F :=
  (B.C3 * B.C1 * sq (s.v3 + s.v1)) / (B.C3 + B.C1)

def m138_kappa123 {F : Type u} [OrderedField F] (B : m138_Cap3Bank F) : F :=
  (B.C1 * B.C3) / ((B.C1 + B.C2) * (B.C2 + B.C3))

def m138_powF {F : Type u} [OrderedField F] (x : F) : Nat → F
  | 0 => 1
  | Nat.succ k => x * m138_powF x k

def m138_natF {F : Type u} [OrderedField F] : Nat → F
  | 0 => 0
  | Nat.succ k => m138_natF k + 1

def m138_isEvenStep : Nat → Bool
  | 0 => true
  | Nat.succ k =>
      match m138_isEvenStep k with
      | true => false
      | false => true

def m138_unsignedSchedA {F : Type u} [OrderedField F]
    (B : m138_Cap3Bank F) : Nat → m138_Cap3State F → m138_Cap3State F
  | 0, s => m138_share12Pos B s
  | Nat.succ k, s =>
      match m138_isEvenStep k with
      | true => m138_share23Pos B (m138_unsignedSchedA B k s)
      | false => m138_share12Pos B (m138_unsignedSchedA B k s)

def m138_unsignedSchedB {F : Type u} [OrderedField F]
    (B : m138_Cap3Bank F) : Nat → m138_Cap3State F → m138_Cap3State F
  | 0, s => m138_share23Pos B s
  | Nat.succ k, s =>
      match m138_isEvenStep k with
      | true => m138_share12Pos B (m138_unsignedSchedB B k s)
      | false => m138_share23Pos B (m138_unsignedSchedB B k s)

def m138_mixedSchedA {F : Type u} [OrderedField F]
    (B : m138_Cap3Bank F) : Nat → m138_Cap3State F → m138_Cap3State F
  | 0, s => m138_share12Pos B s
  | Nat.succ k, s =>
      match m138_isEvenStep k with
      | true => m138_share23Neg B (m138_mixedSchedA B k s)
      | false => m138_share12Pos B (m138_mixedSchedA B k s)

def m138_mixedSchedB {F : Type u} [OrderedField F]
    (B : m138_Cap3Bank F) : Nat → m138_Cap3State F → m138_Cap3State F
  | 0, s => m138_share23Neg B s
  | Nat.succ k, s =>
      match m138_isEvenStep k with
      | true => m138_share12Pos B (m138_mixedSchedB B k s)
      | false => m138_share23Neg B (m138_mixedSchedB B k s)

def m138_frustTriangleStep {F : Type u} [OrderedField F]
    (B : m138_Cap3Bank F) (s : m138_Cap3State F) : m138_Cap3State F :=
  m138_share31Neg B (m138_share23Pos B (m138_share12Pos B s))

def m138_frustTriangleIter {F : Type u} [OrderedField F]
    (B : m138_Cap3Bank F) : Nat → m138_Cap3State F → m138_Cap3State F
  | 0, s => s
  | Nat.succ k, s => m138_frustTriangleStep B (m138_frustTriangleIter B k s)

-- ============================================================================
-- PRIVATE PURE-RW ALGEBRAIC HELPERS (0 AXIOMS)
-- ============================================================================

private theorem m138_natF_add {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m138_natF (a + b) : F) = m138_natF a + m138_natF b
  | 0 => by
      have h0 : (m138_natF 0 : F) = 0 := rfl
      rw [h0, add_zero]
      exact rfl
  | Nat.succ b => by
      have hs : (m138_natF (a + Nat.succ b) : F) = m138_natF (a + b) + 1 := rfl
      have hsb : (m138_natF (Nat.succ b) : F) = m138_natF b + 1 := rfl
      rw [hs, hsb, m138_natF_add a b, add_assoc]

private theorem m138_natF_mul {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m138_natF (a * b) : F) = m138_natF a * m138_natF b
  | 0 => by
      have h0 : (m138_natF 0 : F) = 0 := rfl
      rw [h0, mul_zero]
      exact rfl
  | Nat.succ b => by
      have hm : (m138_natF (a * Nat.succ b) : F) = m138_natF (a * b + a) := rfl
      have hsb : (m138_natF (Nat.succ b) : F) = m138_natF b + 1 := rfl
      rw [hm, m138_natF_add (a * b) a, m138_natF_mul a b, hsb, mul_add, mul_one]

private theorem m138_natF_succ_pos {F : Type u} [OrderedField F] :
    ∀ (k : Nat), (0 : F) < m138_natF (Nat.succ k)
  | 0 => by
      have h1 : (m138_natF 1 : F) = 0 + 1 := rfl
      rw [h1, zero_add]
      exact OrderedField.zero_lt_one
  | Nat.succ k =>
      add_pos (m138_natF_succ_pos k) OrderedField.zero_lt_one

private theorem m138_sq_neg {F : Type u} [OrderedField F] (x : F) :
    sq (-x) = sq x := by
  dsimp only [sq]
  exact neg_mul_neg x x

private theorem m138_sq_zero {F : Type u} [OrderedField F] :
    sq (0 : F) = 0 := by
  dsimp only [sq]
  exact mul_zero 0

private theorem m138_neg_div {F : Type u} [OrderedField F] (a b : F) :
    (-a) / b = -(a / b) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, neg_mul]

private theorem m138_mul_div_assoc {F : Type u} [OrderedField F] (a b c : F) :
    a * (b / c) = (a * b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

private theorem m138_div_mul_div {F : Type u} [OrderedField F]
    {b d : F} (a c : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  apply (eq_div_iff_mul_eq (mul_ne_zero hb hd)).mpr
  calc
    (b * d) * ((a / b) * (c / d))
      = (b * (a / b)) * (d * (c / d)) := by rw [mul_mul_mul_comm]
    _ = a * c := by rw [mul_div_cancel_left a hb, mul_div_cancel_left c hd]

private theorem m138_sq_div {F : Type u} [OrderedField F]
    {b : F} (a : F) (hb : b ≠ 0) :
    sq (a / b) = sq a / sq b := by
  dsimp only [sq]
  exact m138_div_mul_div a a hb hb

private theorem m138_zero_div {F : Type u} [OrderedField F] (b : F) :
    (0 : F) / b = 0 := by
  rw [div_eq_mul_inv, zero_mul]

private theorem m138_powF_pos {F : Type u} [OrderedField F]
    {x : F} (hx : (0 : F) < x) : ∀ (k : Nat), (0 : F) < m138_powF x k
  | 0 => by
      dsimp only [m138_powF]
      exact OrderedField.zero_lt_one
  | Nat.succ k => by
      dsimp only [m138_powF]
      exact OrderedField.mul_pos hx (m138_powF_pos hx k)

private theorem m138_mul_le_mul_of_nonneg_left {F : Type u} [OrderedField F]
    {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) :
    c * a ≤ c * b := by
  apply hyst_sub_nonneg_iff.mp
  rw [← mul_sub]
  exact mul_nonneg hc (hyst_sub_nonneg_iff.mpr hab)

private theorem m138_lagrange_two_squares {F : Type u} [OrderedField F]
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
    have hBxx : (A * B) * (x * x) = B * (A * (x * x)) := by
      rw [mul_comm A B, mul_assoc]
    rw [hByy, hBxx]
  rw [hL, h1, h2]
  have hCancel : ∀ (P Q R : F), (P + R) + (Q - R) = P + Q := by
    intro P Q R
    calc
      (P + R) + (Q - R) = P + (R + (Q - R)) := by rw [add_assoc]
      _ = P + ((Q - R) + R) := by rw [add_comm R (Q - R)]
      _ = P + Q := by rw [sub_add_cancel]
  rw [hCancel]

private theorem m138_signed_lagrange_two_squares {F : Type u} [OrderedField F]
    (A B x y : F) :
    (A + B) * (A * sq x + B * sq y) = sq (A * x - B * y) + A * B * sq (x + y) := by
  have h := m138_lagrange_two_squares A B x (-y)
  rw [m138_sq_neg y] at h
  have h1 : A * x + B * (-y) = A * x - B * y := by
    rw [mul_neg, ← sub_eq_add_neg]
  have h2 : x - (-y) = x + y := by
    rw [sub_eq_add_neg, neg_neg]
  rw [h1, h2] at h
  exact h

private theorem m138_two_node_norm_energy_drop {F : Type u} [OrderedField F]
    {A B : F} (x y : F) (hAB : A + B ≠ 0) :
    (A * sq x + B * sq y) -
      (A * sq ((A * x + B * y) / (A + B)) + B * sq ((A * x + B * y) / (A + B))) =
      (A * B * sq (x - y)) / (A + B) := by
  have hMerge : A * sq ((A * x + B * y) / (A + B)) + B * sq ((A * x + B * y) / (A + B)) =
      sq (A * x + B * y) / (A + B) := by
    rw [← add_mul, m138_sq_div (A * x + B * y) hAB]
    apply (eq_div_iff_mul_eq hAB).mpr
    dsimp only [sq]
    have hSqNe : (A + B) * (A + B) ≠ 0 := mul_ne_zero hAB hAB
    apply eq_of_mul_right_cancel hAB
    calc
      ((A + B) * ((A + B) * (((A * x + B * y) * (A * x + B * y)) / ((A + B) * (A + B))))) * (A + B)
        = (A + B) * (((A + B) * (A + B)) *
            (((A * x + B * y) * (A * x + B * y)) / ((A + B) * (A + B)))) := by
            rw [mul_assoc (A + B) (A + B) _, mul_comm ((A + B) * _) (A + B), ← mul_assoc (A + B) (A + B) _]
      _ = (A + B) * ((A * x + B * y) * (A * x + B * y)) := by
            rw [mul_div_cancel_left _ hSqNe]
      _ = ((A * x + B * y) * (A * x + B * y)) * (A + B) := by rw [mul_comm]
  rw [hMerge]
  apply (eq_div_iff_mul_eq hAB).mpr
  rw [mul_sub, mul_div_cancel_left _ hAB, m138_lagrange_two_squares A B x y]
  rw [add_comm (sq (A * x + B * y)) _, add_sub_cancel]

private theorem m138_two_node_inv_energy_drop {F : Type u} [OrderedField F]
    {A B : F} (x y : F) (hAB : A + B ≠ 0) :
    (A * sq x + B * sq y) -
      (A * sq ((A * x - B * y) / (A + B)) + B * sq (-((A * x - B * y) / (A + B)))) =
      (A * B * sq (x + y)) / (A + B) := by
  rw [m138_sq_neg]
  have hMerge : A * sq ((A * x - B * y) / (A + B)) + B * sq ((A * x - B * y) / (A + B)) =
      sq (A * x - B * y) / (A + B) := by
    rw [← add_mul, m138_sq_div (A * x - B * y) hAB]
    apply (eq_div_iff_mul_eq hAB).mpr
    dsimp only [sq]
    have hSqNe : (A + B) * (A + B) ≠ 0 := mul_ne_zero hAB hAB
    apply eq_of_mul_right_cancel hAB
    calc
      ((A + B) * ((A + B) * (((A * x - B * y) * (A * x - B * y)) / ((A + B) * (A + B))))) * (A + B)
        = (A + B) * (((A + B) * (A + B)) *
            (((A * x - B * y) * (A * x - B * y)) / ((A + B) * (A + B)))) := by
            rw [mul_assoc (A + B) (A + B) _, mul_comm ((A + B) * _) (A + B), ← mul_assoc (A + B) (A + B) _]
      _ = (A + B) * ((A * x - B * y) * (A * x - B * y)) := by
            rw [mul_div_cancel_left _ hSqNe]
      _ = ((A * x - B * y) * (A * x - B * y)) * (A + B) := by rw [mul_comm]
  rw [hMerge]
  apply (eq_div_iff_mul_eq hAB).mpr
  rw [mul_sub, mul_div_cancel_left _ hAB, m138_signed_lagrange_two_squares A B x y]
  rw [add_comm (sq (A * x - B * y)) _, add_sub_cancel]

-- ============================================================================
-- THEOREM 1: RAW FOUR-PLATE FLOATING H-BRIDGE TERMINAL & CHARGE EMERGENCE
-- ============================================================================
theorem m138_raw_four_plate_floating_hbridge_emergence {F : Type u} [OrderedField F]
    {Ca Cb va vb va' vb' phiAp' phiAm' phiBp' phiBm' qa qb qa' qb' dq G1 G2 : F}
    (hva' : va' = phiAp' - phiAm')
    (hvb' : vb' = phiBp' - phiBm')
    (hCrossWire1 : G1 * (phiAp' - phiBm') = 0)
    (hCrossWire2 : G2 * (phiBp' - phiAm') = 0)
    (hG1 : G1 ≠ 0)
    (hG2 : G2 ≠ 0)
    (hqa : qa = Ca * va)
    (hqb : qb = Cb * vb)
    (hqa' : qa' = Ca * va')
    (hqb' : qb' = Cb * vb')
    (hKCL_ApBm : qa' = qa - dq)
    (hKCL_BmPlate : -qb' = -qb + dq) :
    va' + vb' = 0 ∧
    Ca * (va' - va) - Cb * (vb' - vb) = 0 := by
  have hDiff1 : phiAp' - phiBm' = 0 := by
    apply eq_of_mul_right_cancel hG1
    rw [mul_comm, hCrossWire1, zero_mul]
  have hDiff2 : phiBp' - phiAm' = 0 := by
    apply eq_of_mul_right_cancel hG2
    rw [mul_comm, hCrossWire2, zero_mul]
  have hEq1 : phiAp' = phiBm' := sub_eq_zero_iff.mp hDiff1
  have hEq2 : phiBp' = phiAm' := sub_eq_zero_iff.mp hDiff2
  have hTermSum : va' + vb' = 0 := by
    rw [hva', hvb', hEq1, hEq2]
    rw [sub_eq_add_neg phiBm' phiAm', sub_eq_add_neg phiAm' phiBm']
    rw [add_comm phiAm' (-phiBm'), add_add_add_comm, add_neg_cancel, neg_add_cancel, add_zero]
  have hqb_step : qb' = qb - dq := by
    calc
      qb' = -(-qb') := (neg_neg qb').symm
      _ = -(-qb + dq) := by rw [hKCL_BmPlate]
      _ = qb + (-dq) := by rw [neg_add, neg_neg]
      _ = qb - dq := (sub_eq_add_neg qb dq).symm
  have hChargeCont : Ca * (va' - va) - Cb * (vb' - vb) = 0 := by
    rw [mul_sub, mul_sub, ← hqa', ← hqa, ← hqb', ← hqb]
    rw [hKCL_ApBm, hqb_step]
    have hSubDq : ∀ (X d : F), (X - d) - X = -d := by
      intro X d
      rw [sub_eq_add_neg (X - d) X, sub_eq_add_neg X d, add_assoc, add_comm (-d) (-X),
          ← add_assoc, add_neg_cancel, zero_add]
    rw [hSubDq qa dq, hSubDq qb dq, sub_self]
  exact ⟨hTermSum, hChargeCont⟩

-- ============================================================================
-- THEOREM 2: EMERGENT INVERTED SHARING POTENTIALS FROM CROSS-COUPLED KCL/KVL
-- ============================================================================
theorem m138_emergent_inverted_sharing_potentials {F : Type u} [OrderedField F]
    {Ca Cb va vb va' vb' : F}
    (hTerm : va' + vb' = 0)
    (hCrossKCL : Ca * (va' - va) - Cb * (vb' - vb) = 0)
    (hCab : Ca + Cb ≠ 0) :
    va' = (Ca * va - Cb * vb) / (Ca + Cb) ∧
    vb' = -((Ca * va - Cb * vb) / (Ca + Cb)) ∧
    vb' = -(Ca * va - Cb * vb) / (Ca + Cb) := by
  have hvb_neg : vb' = -va' := eq_neg_of_add_eq_zero hTerm
  have hDiffEq : Ca * (va' - va) = Cb * (vb' - vb) :=
    sub_eq_zero_iff.mp hCrossKCL
  have hLinear : (Ca + Cb) * va' = Ca * va - Cb * vb := by
    have hL : Ca * va' - Ca * va = Cb * (-va') - Cb * vb := by
      rw [← mul_sub Ca va' va, ← mul_sub Cb (-va') vb, ← hvb_neg]
      exact hDiffEq
    calc
      (Ca + Cb) * va'
        = Ca * va' + Cb * va' := add_mul Ca Cb va'
      _ = (Ca * va' - Ca * va) + Ca * va + Cb * va' := by rw [sub_add_cancel]
      _ = (Cb * (-va') - Cb * vb) + Ca * va + Cb * va' := by rw [hL]
      _ = (-(Cb * va') + (-(Cb * vb))) + Ca * va + Cb * va' := by
            rw [mul_neg, sub_eq_add_neg]
      _ = ((-(Cb * va') + Cb * va') + (-(Cb * vb))) + Ca * va := by
            rw [add_assoc (-(Cb * va') + -(Cb * vb)) (Ca * va) (Cb * va')]
            rw [add_comm (Ca * va) (Cb * va')]
            rw [← add_assoc (-(Cb * va') + -(Cb * vb)) (Cb * va') (Ca * va)]
            rw [add_assoc (-(Cb * va')) (-(Cb * vb)) (Cb * va')]
            rw [add_comm (-(Cb * vb)) (Cb * va')]
            rw [← add_assoc (-(Cb * va')) (Cb * va') (-(Cb * vb))]
      _ = Ca * va - Cb * vb := by
            rw [neg_add_cancel, zero_add, add_comm, ← sub_eq_add_neg]
  have hva_eq : va' = (Ca * va - Cb * vb) / (Ca + Cb) :=
    (eq_div_iff_mul_eq hCab).mpr hLinear
  have hvb_eq1 : vb' = -((Ca * va - Cb * vb) / (Ca + Cb)) := by
    rw [hvb_neg, hva_eq]
  have hvb_eq2 : vb' = -(Ca * va - Cb * vb) / (Ca + Cb) := by
    rw [m138_neg_div, hvb_eq1]
  exact ⟨hva_eq, hvb_eq1, hvb_eq2⟩

-- ============================================================================
-- THEOREM 3: SIGNED-CHARGE INVARIANCE & SCALAR-CHARGE DEFECT ON H-BRIDGE FLIPS
-- ============================================================================
theorem m138_signed_charge_invariance_and_scalar_charge_defect {F : Type u} [OrderedField F]
    {Ca Cb va vb va' vb' : F}
    (hTerm : va' + vb' = 0)
    (hCrossKCL : Ca * (va' - va) - Cb * (vb' - vb) = 0)
    (hCab : Ca + Cb ≠ 0) :
    Ca * va' - Cb * vb' = Ca * va - Cb * vb ∧
    Ca * va' + Cb * vb' = ((Ca - Cb) / (Ca + Cb)) * (Ca * va - Cb * vb) ∧
    (Ca * va' + Cb * vb') - (Ca * va + Cb * vb) =
      -((2 * (Ca * Cb) * (va + vb)) / (Ca + Cb)) := by
  have hPot := m138_emergent_inverted_sharing_potentials hTerm hCrossKCL hCab
  have hva_eq := hPot.1
  have hvb_eq := hPot.2.1
  have hSigned : Ca * va' - Cb * vb' = Ca * va - Cb * vb := by
    rw [hva_eq, hvb_eq, mul_neg, sub_eq_add_neg, neg_neg, ← add_mul]
    exact mul_div_cancel_left (Ca * va - Cb * vb) hCab
  have hScalarPost : Ca * va' + Cb * vb' = ((Ca - Cb) / (Ca + Cb)) * (Ca * va - Cb * vb) := by
    rw [hva_eq, hvb_eq, mul_neg, ← sub_eq_add_neg, ← sub_mul]
    rw [div_eq_mul_inv (Ca - Cb) (Ca + Cb), div_eq_mul_inv (Ca * va - Cb * vb) (Ca + Cb)]
    rw [mul_assoc (Ca - Cb) _ _, mul_comm (inv (Ca + Cb)) (Ca * va - Cb * vb), ← mul_assoc]
  have hScalarPostDiv : Ca * va' + Cb * vb' = ((Ca - Cb) * (Ca * va - Cb * vb)) / (Ca + Cb) := by
    rw [hScalarPost, div_eq_mul_inv, mul_assoc, mul_comm (inv (Ca + Cb)) _, ← mul_assoc, ← div_eq_mul_inv]
  have hScalarDefect : (Ca * va' + Cb * vb') - (Ca * va + Cb * vb) =
      -((2 * (Ca * Cb) * (va + vb)) / (Ca + Cb)) := by
    rw [hScalarPostDiv, ← m138_neg_div]
    apply (eq_div_iff_mul_eq hCab).mpr
    rw [mul_sub, mul_div_cancel_left _ hCab]
    have hL1 : (Ca - Cb) * (Ca * va - Cb * vb) =
        (Ca * (Ca * va) + Cb * (Cb * vb)) - (Ca * (Cb * vb) + Cb * (Ca * va)) := by
      rw [sub_mul, mul_sub, mul_sub]
      rw [sub_eq_add_neg (Ca * (Ca * va) - Ca * (Cb * vb)) _]
      rw [sub_eq_add_neg (Ca * (Ca * va)) (Ca * (Cb * vb))]
      rw [sub_eq_add_neg (Cb * (Ca * va)) (Cb * (Cb * vb))]
      rw [neg_add, neg_neg]
      rw [add_comm (-(Cb * (Ca * va))) (Cb * (Cb * vb))]
      rw [add_add_add_comm, ← neg_add, ← sub_eq_add_neg]
    have hL2 : (Ca + Cb) * (Ca * va + Cb * vb) =
        (Ca * (Ca * va) + Cb * (Cb * vb)) + (Ca * (Cb * vb) + Cb * (Ca * va)) := by
      rw [add_mul, mul_add, mul_add]
      rw [add_comm (Cb * (Ca * va)) (Cb * (Cb * vb))]
      rw [add_add_add_comm]
    rw [hL1, hL2]
    have hCancel : ∀ (P Q : F), (P - Q) - (P + Q) = -(Q + Q) := by
      intro P Q
      rw [sub_eq_add_neg (P - Q) (P + Q), sub_eq_add_neg P Q, neg_add]
      rw [add_add_add_comm P (-Q) (-P) (-Q), add_neg_cancel, zero_add, ← neg_add]
    rw [hCancel]
    have hQ : Ca * (Cb * vb) + Cb * (Ca * va) = (Ca * Cb) * (va + vb) := by
      rw [mul_add, ← mul_assoc Ca Cb vb, ← mul_assoc Cb Ca va, mul_comm Cb Ca, add_comm]
    rw [hQ]
    have hTwo : (2 : F) * (Ca * Cb) * (va + vb) =
        (Ca * Cb) * (va + vb) + (Ca * Cb) * (va + vb) := by
      show ((1 : F) + 1) * (Ca * Cb) * (va + vb) = _
      rw [mul_assoc ((1 : F) + 1) (Ca * Cb) (va + vb), add_mul, one_mul]
    rw [hTwo]
  exact ⟨hSigned, hScalarPost, hScalarDefect⟩

-- ============================================================================
-- THEOREM 4: RON-INVARIANT ADDITIVE-VOLTAGE LAGRANGE JOULE HEAT
-- ============================================================================
theorem m138_ron_invariant_additive_voltage_joule_heat {F : Type u} [OrderedField F]
    {Ca Cb va vb va' vb' : F}
    (hCa : (0 : F) < Ca)
    (hCb : (0 : F) < Cb)
    (hTerm : va' + vb' = 0)
    (hCrossKCL : Ca * (va' - va) - Cb * (vb' - vb) = 0) :
    m138_twoPairE Ca Cb va vb - m138_twoPairE Ca Cb va' vb' =
      (Ca * Cb * sq (va + vb)) / (Ca + Cb) ∧
    (0 : F) ≤ (Ca * Cb * sq (va + vb)) / (Ca + Cb) ∧
    (va + vb ≠ 0 → (0 : F) < (Ca * Cb * sq (va + vb)) / (Ca + Cb)) := by
  have hCabPos : (0 : F) < Ca + Cb := add_pos hCa hCb
  have hCabNe : Ca + Cb ≠ 0 := ne_of_gt hCabPos
  have hPot := m138_emergent_inverted_sharing_potentials hTerm hCrossKCL hCabNe
  have hDrop : m138_twoPairE Ca Cb va vb - m138_twoPairE Ca Cb va' vb' =
      (Ca * Cb * sq (va + vb)) / (Ca + Cb) := by
    dsimp only [m138_twoPairE]
    rw [hPot.1, hPot.2.1]
    exact m138_two_node_inv_energy_drop va vb hCabNe
  have hNonneg : (0 : F) ≤ (Ca * Cb * sq (va + vb)) / (Ca + Cb) := by
    rw [div_eq_mul_inv]
    apply mul_nonneg
    · apply mul_nonneg
      · exact le_of_lt (OrderedField.mul_pos hCa hCb)
      · exact sq_nonneg (va + vb)
    · exact le_of_lt (inv_pos hCabPos)
  have hStrict : va + vb ≠ 0 → (0 : F) < (Ca * Cb * sq (va + vb)) / (Ca + Cb) := by
    intro hSumNe
    exact div_pos
      (OrderedField.mul_pos (OrderedField.mul_pos hCa hCb) (sq_pos_of_ne_zero hSumNe))
      hCabPos
  exact ⟨hDrop, hNonneg, hStrict⟩

-- ============================================================================
-- THEOREM 5: EQUAL-CAPACITANCE SAME-POLARITY 100% ENERGY ANNIHILATION DUALITY
-- ============================================================================
theorem m138_equal_cap_same_polarity_complete_energy_annihilation {F : Type u} [OrderedField F]
    {C V0 : F}
    (hC : (0 : F) < C)
    (hV0 : V0 ≠ 0) :
    m138_invShareVa C C V0 V0 = 0 ∧
    m138_invShareVb C C V0 V0 = 0 ∧
    m138_twoPairE C C (m138_invShareVa C C V0 V0) (m138_invShareVb C C V0 V0) = 0 ∧
    (0 : F) < m138_twoPairE C C V0 V0 ∧
    m138_twoInvHeat C C V0 V0 = m138_twoPairE C C V0 V0 ∧
    m138_invShareVa C C V0 (-V0) = V0 ∧
    m138_invShareVb C C V0 (-V0) = -V0 ∧
    m138_twoInvHeat C C V0 (-V0) = 0 ∧
    m138_twoPairE C C (m138_invShareVa C C V0 (-V0)) (m138_invShareVb C C V0 (-V0)) =
      m138_twoPairE C C V0 (-V0) ∧
    m138_normShareV C C V0 (-V0) = 0 ∧
    m138_twoPairE C C (m138_normShareV C C V0 (-V0)) (m138_normShareV C C V0 (-V0)) = 0 := by
  have hCCpos : (0 : F) < C + C := add_pos hC hC
  have hCCne : C + C ≠ 0 := ne_of_gt hCCpos
  have hInvSameA : m138_invShareVa C C V0 V0 = 0 := by
    dsimp only [m138_invShareVa]
    rw [sub_self, m138_zero_div]
  have hInvSameB : m138_invShareVb C C V0 V0 = 0 := by
    dsimp only [m138_invShareVb]
    rw [sub_self, m138_zero_div, neg_zero]
  have hESameAfter :
      m138_twoPairE C C (m138_invShareVa C C V0 V0) (m138_invShareVb C C V0 V0) = 0 := by
    rw [hInvSameA, hInvSameB]
    dsimp only [m138_twoPairE]
    rw [m138_sq_zero, mul_zero, add_zero]
  have hESamePos : (0 : F) < m138_twoPairE C C V0 V0 := by
    dsimp only [m138_twoPairE]
    have hTermPos : (0 : F) < C * sq V0 := OrderedField.mul_pos hC (sq_pos_of_ne_zero hV0)
    exact add_pos hTermPos hTermPos
  have hHeatSame : m138_twoInvHeat C C V0 V0 = m138_twoPairE C C V0 V0 := by
    have hDrop := m138_two_node_inv_energy_drop (A := C) (B := C) V0 V0 hCCne
    change m138_twoPairE C C V0 V0 -
      m138_twoPairE C C (m138_invShareVa C C V0 V0) (m138_invShareVb C C V0 V0) =
      m138_twoInvHeat C C V0 V0 at hDrop
    rw [hESameAfter, sub_zero] at hDrop
    exact hDrop.symm
  have hInvOppA : m138_invShareVa C C V0 (-V0) = V0 := by
    dsimp only [m138_invShareVa]
    rw [mul_neg, sub_eq_add_neg, neg_neg, ← add_mul, mul_comm (C + C) V0, mul_div_cancel_right V0 hCCne]
  have hInvOppB : m138_invShareVb C C V0 (-V0) = -V0 := by
    dsimp only [m138_invShareVb]
    rw [mul_neg, sub_eq_add_neg, neg_neg, ← add_mul, mul_comm (C + C) V0, mul_div_cancel_right V0 hCCne]
  have hHeatOpp : m138_twoInvHeat C C V0 (-V0) = 0 := by
    dsimp only [m138_twoInvHeat]
    rw [add_neg_cancel, m138_sq_zero, mul_zero, m138_zero_div]
  have hEOppSurvive :
      m138_twoPairE C C (m138_invShareVa C C V0 (-V0)) (m138_invShareVb C C V0 (-V0)) =
        m138_twoPairE C C V0 (-V0) := by
    rw [hInvOppA, hInvOppB]
  have hNormOpp : m138_normShareV C C V0 (-V0) = 0 := by
    dsimp only [m138_normShareV]
    rw [mul_neg, add_neg_cancel, m138_zero_div]
  have hENormOppAfter :
      m138_twoPairE C C (m138_normShareV C C V0 (-V0)) (m138_normShareV C C V0 (-V0)) = 0 := by
    rw [hNormOpp]
    dsimp only [m138_twoPairE]
    rw [m138_sq_zero, mul_zero, add_zero]
  exact ⟨hInvSameA, hInvSameB, hESameAfter, hESamePos, hHeatSame,
         hInvOppA, hInvOppB, hHeatOpp, hEOppSurvive, hNormOpp, hENormOppAfter⟩

-- ============================================================================
-- THEOREM 6: HARARY GAUGE INTERTWINER ISOMETRY ON MIXED SIGNED 3-CAP TREES
-- ============================================================================
theorem m138_harary_gauge_intertwiner_isometry {F : Type u} [OrderedField F]
    (B : m138_Cap3Bank F) (s : m138_Cap3State F) :
    m138_gaugeFlip3 (m138_gaugeFlip3 s) = s ∧
    m138_cap3TwoE B (m138_gaugeFlip3 s) = m138_cap3TwoE B s ∧
    m138_cap3UnsignedQ B (m138_gaugeFlip3 s) = m138_cap3SignedQ B s ∧
    m138_cap3TwoUnsignedFreeE B (m138_gaugeFlip3 s) = m138_cap3TwoSignedFreeE B s ∧
    m138_twoHeat12Pos B (m138_gaugeFlip3 s) = m138_twoHeat12Pos B s ∧
    m138_twoHeat23Pos B (m138_gaugeFlip3 s) = m138_twoHeat23Neg B s ∧
    m138_gaugeFlip3 (m138_share12Pos B s) = m138_share12Pos B (m138_gaugeFlip3 s) ∧
    m138_gaugeFlip3 (m138_share23Neg B s) = m138_share23Pos B (m138_gaugeFlip3 s) := by
  have hInvol : m138_gaugeFlip3 (m138_gaugeFlip3 s) = s := by
    cases s with
    | mk v1 v2 v3 =>
        dsimp only [m138_gaugeFlip3]
        rw [neg_neg]
  have hE : m138_cap3TwoE B (m138_gaugeFlip3 s) = m138_cap3TwoE B s := by
    dsimp only [m138_cap3TwoE, m138_gaugeFlip3]
    rw [m138_sq_neg]
  have hQ : m138_cap3UnsignedQ B (m138_gaugeFlip3 s) = m138_cap3SignedQ B s := by
    dsimp only [m138_cap3UnsignedQ, m138_cap3SignedQ, m138_gaugeFlip3]
    rw [mul_neg, ← sub_eq_add_neg]
  have hFree : m138_cap3TwoUnsignedFreeE B (m138_gaugeFlip3 s) = m138_cap3TwoSignedFreeE B s := by
    dsimp only [m138_cap3TwoUnsignedFreeE, m138_cap3TwoSignedFreeE]
    rw [hE, hQ]
  have hH12 : m138_twoHeat12Pos B (m138_gaugeFlip3 s) = m138_twoHeat12Pos B s := rfl
  have hH23 : m138_twoHeat23Pos B (m138_gaugeFlip3 s) = m138_twoHeat23Neg B s := by
    dsimp only [m138_twoHeat23Pos, m138_twoHeat23Neg, m138_gaugeFlip3]
    rw [sub_eq_add_neg s.v2 (-s.v3), neg_neg]
  have hS12 : m138_gaugeFlip3 (m138_share12Pos B s) = m138_share12Pos B (m138_gaugeFlip3 s) := rfl
  have hS23 : m138_gaugeFlip3 (m138_share23Neg B s) = m138_share23Pos B (m138_gaugeFlip3 s) := by
    dsimp only [m138_gaugeFlip3, m138_share23Neg, m138_share23Pos]
    rw [neg_neg, mul_neg, ← sub_eq_add_neg]
  exact ⟨hInvol, hE, hQ, hFree, hH12, hH23, hS12, hS23⟩

-- Unsigned 3-cell spectral collapse & braid engine (transported via Theorem 6)
private theorem m138_unsigned_pairwise_charge_and_heat {F : Type u} [OrderedField F]
    (B : m138_Cap3Bank F) (s : m138_Cap3State F)
    (h12ne : B.C1 + B.C2 ≠ 0) (h23ne : B.C2 + B.C3 ≠ 0) :
    m138_cap3UnsignedQ B (m138_share12Pos B s) = m138_cap3UnsignedQ B s ∧
    m138_cap3UnsignedQ B (m138_share23Pos B s) = m138_cap3UnsignedQ B s ∧
    m138_cap3TwoE B s - m138_cap3TwoE B (m138_share12Pos B s) = m138_twoHeat12Pos B s ∧
    m138_cap3TwoE B s - m138_cap3TwoE B (m138_share23Pos B s) = m138_twoHeat23Pos B s := by
  have hQ12 : m138_cap3UnsignedQ B (m138_share12Pos B s) = m138_cap3UnsignedQ B s := by
    dsimp only [m138_cap3UnsignedQ, m138_share12Pos]
    rw [← add_mul, mul_div_cancel_left _ h12ne]
  have hQ23 : m138_cap3UnsignedQ B (m138_share23Pos B s) = m138_cap3UnsignedQ B s := by
    dsimp only [m138_cap3UnsignedQ, m138_share23Pos]
    rw [add_assoc (B.C1 * s.v1) _ _, ← add_mul, mul_div_cancel_left _ h23ne, ← add_assoc]
  have hE12 : m138_cap3TwoE B s - m138_cap3TwoE B (m138_share12Pos B s) = m138_twoHeat12Pos B s := by
    dsimp only [m138_cap3TwoE, m138_share12Pos, m138_twoHeat12Pos]
    have hSubCancel : ∀ (X Y Z : F), (X + Z) - (Y + Z) = X - Y := by
      intro X Y Z
      rw [sub_eq_add_neg (X + Z) (Y + Z), neg_add, add_add_add_comm, add_neg_cancel, add_zero, ← sub_eq_add_neg]
    rw [hSubCancel]
    exact m138_two_node_norm_energy_drop s.v1 s.v2 h12ne
  have hE23 : m138_cap3TwoE B s - m138_cap3TwoE B (m138_share23Pos B s) = m138_twoHeat23Pos B s := by
    dsimp only [m138_cap3TwoE, m138_share23Pos, m138_twoHeat23Pos]
    have hSubL : ∀ (X U V : F), (X + U) - (X + V) = U - V := by
      intro X U V
      rw [sub_eq_add_neg (X + U) (X + V), neg_add, add_add_add_comm, add_neg_cancel, zero_add, ← sub_eq_add_neg]
    rw [add_assoc (B.C1 * sq s.v1) (B.C2 * sq s.v2) (B.C3 * sq s.v3)]
    rw [add_assoc (B.C1 * sq s.v1) _ _]
    rw [hSubL]
    exact m138_two_node_norm_energy_drop s.v2 s.v3 h23ne
  exact ⟨hQ12, hQ23, hE12, hE23⟩

private theorem m138_unsigned_merged_free_energy {F : Type u} [OrderedField F]
    (B : m138_Cap3Bank F) (u v3 v1 w : F)
    (hTot : m138_cap3TotalC B ≠ 0) :
    m138_cap3TwoUnsignedFreeE B { v1 := u, v2 := u, v3 := v3 } =
      (((B.C1 + B.C2) * B.C3) * sq (u - v3)) / m138_cap3TotalC B ∧
    m138_cap3TwoUnsignedFreeE B { v1 := v1, v2 := w, v3 := w } =
      ((B.C1 * (B.C2 + B.C3)) * sq (v1 - w)) / m138_cap3TotalC B := by
  have h1 : m138_cap3TwoUnsignedFreeE B { v1 := u, v2 := u, v3 := v3 } =
      (((B.C1 + B.C2) * B.C3) * sq (u - v3)) / m138_cap3TotalC B := by
    dsimp only [m138_cap3TwoUnsignedFreeE, m138_cap3TwoE, m138_cap3UnsignedQ]
    rw [← add_mul B.C1 B.C2 (sq u), ← add_mul B.C1 B.C2 u]
    apply (eq_div_iff_mul_eq hTot).mpr
    rw [mul_sub, mul_div_cancel_left _ hTot]
    dsimp only [m138_cap3TotalC]
    rw [m138_lagrange_two_squares (B.C1 + B.C2) B.C3 u v3]
    rw [add_comm (sq ((B.C1 + B.C2) * u + B.C3 * v3)) _, add_sub_cancel]
  have h2 : m138_cap3TwoUnsignedFreeE B { v1 := v1, v2 := w, v3 := w } =
      ((B.C1 * (B.C2 + B.C3)) * sq (v1 - w)) / m138_cap3TotalC B := by
    dsimp only [m138_cap3TwoUnsignedFreeE, m138_cap3TwoE, m138_cap3UnsignedQ]
    have hTotRe : m138_cap3TotalC B = B.C1 + (B.C2 + B.C3) := by
      dsimp only [m138_cap3TotalC]
      rw [add_assoc]
    have hTot2 : B.C1 + (B.C2 + B.C3) ≠ 0 := by
      rw [← hTotRe]
      exact hTot
    rw [add_assoc (B.C1 * sq v1) (B.C2 * sq w) (B.C3 * sq w), ← add_mul B.C2 B.C3 (sq w)]
    rw [add_assoc (B.C1 * v1) (B.C2 * w) (B.C3 * w), ← add_mul B.C2 B.C3 w]
    rw [hTotRe]
    apply (eq_div_iff_mul_eq hTot2).mpr
    rw [mul_sub, mul_div_cancel_left _ hTot2]
    rw [m138_lagrange_two_squares B.C1 (B.C2 + B.C3) v1 w]
    rw [add_comm (sq (B.C1 * v1 + (B.C2 + B.C3) * w)) _, add_sub_cancel]
  exact ⟨h1, h2⟩

private theorem m138_unsigned_one_step_collapse {F : Type u} [OrderedField F]
    (B : m138_Cap3Bank F) (u v3 v1 w : F)
    (hC1 : (0 : F) < B.C1) (hC2 : (0 : F) < B.C2) (hC3 : (0 : F) < B.C3) :
    m138_cap3TwoUnsignedFreeE B (m138_share23Pos B { v1 := u, v2 := u, v3 := v3 }) =
      m138_kappa123 B * m138_cap3TwoUnsignedFreeE B { v1 := u, v2 := u, v3 := v3 } ∧
    m138_cap3TwoUnsignedFreeE B (m138_share12Pos B { v1 := v1, v2 := w, v3 := w }) =
      m138_kappa123 B * m138_cap3TwoUnsignedFreeE B { v1 := v1, v2 := w, v3 := w } ∧
    (0 : F) < m138_kappa123 B ∧
    m138_kappa123 B < 1 := by
  have h12pos : (0 : F) < B.C1 + B.C2 := add_pos hC1 hC2
  have h23pos : (0 : F) < B.C2 + B.C3 := add_pos hC2 hC3
  have hTotPos : (0 : F) < m138_cap3TotalC B := add_pos h12pos hC3
  have h12ne : B.C1 + B.C2 ≠ 0 := ne_of_gt h12pos
  have h23ne : B.C2 + B.C3 ≠ 0 := ne_of_gt h23pos
  have hTotNe : m138_cap3TotalC B ≠ 0 := ne_of_gt hTotPos
  have hDenPos : (0 : F) < (B.C1 + B.C2) * (B.C2 + B.C3) := OrderedField.mul_pos h12pos h23pos
  have hDenNe : (B.C1 + B.C2) * (B.C2 + B.C3) ≠ 0 := ne_of_gt hDenPos

  have hFac1 := m138_unsigned_merged_free_energy B u v3 u
    ((B.C2 * u + B.C3 * v3) / (B.C2 + B.C3)) hTotNe
  have hGap23 : u - (B.C2 * u + B.C3 * v3) / (B.C2 + B.C3) =
      (B.C3 * (u - v3)) / (B.C2 + B.C3) := by
    apply (eq_div_iff_mul_eq h23ne).mpr
    rw [mul_sub, mul_div_cancel_left _ h23ne, add_mul, mul_sub]
    rw [sub_eq_add_neg, neg_add, add_add_add_comm, add_neg_cancel, zero_add, ← sub_eq_add_neg]
  have hStep23 : m138_cap3TwoUnsignedFreeE B (m138_share23Pos B { v1 := u, v2 := u, v3 := v3 }) =
      m138_kappa123 B * m138_cap3TwoUnsignedFreeE B { v1 := u, v2 := u, v3 := v3 } := by
    dsimp only [m138_share23Pos]
    rw [hFac1.2, hFac1.1, hGap23, m138_sq_div _ h23ne]
    dsimp only [m138_kappa123]
    rw [m138_div_mul_div _ _ hDenNe hTotNe]
    have hNum : (B.C1 * (B.C2 + B.C3)) * (sq (B.C3 * (u - v3)) / sq (B.C2 + B.C3)) =
        ((B.C1 * B.C3) * (((B.C1 + B.C2) * B.C3) * sq (u - v3))) /
          ((B.C1 + B.C2) * (B.C2 + B.C3)) := by
      apply (eq_div_iff_mul_eq hDenNe).mpr
      have hSq23 : (B.C2 + B.C3) * (B.C2 + B.C3) ≠ 0 := mul_ne_zero h23ne h23ne
      apply eq_of_mul_right_cancel h23ne
      dsimp only [sq]
      calc
        (((B.C1 + B.C2) * (B.C2 + B.C3)) *
          ((B.C1 * (B.C2 + B.C3)) *
            (((B.C3 * (u - v3)) * (B.C3 * (u - v3))) / ((B.C2 + B.C3) * (B.C2 + B.C3))))) * (B.C2 + B.C3)
          = ((B.C1 + B.C2) * B.C1) * ((B.C2 + B.C3) *
              (((B.C2 + B.C3) * (B.C2 + B.C3)) *
                (((B.C3 * (u - v3)) * (B.C3 * (u - v3))) / ((B.C2 + B.C3) * (B.C2 + B.C3))))) := by
              rw [mul_mul_mul_comm (B.C1 + B.C2) (B.C2 + B.C3) (B.C1 * (B.C2 + B.C3)) _]
              rw [mul_assoc ((B.C1 + B.C2) * (B.C1 * (B.C2 + B.C3))) _ (B.C2 + B.C3)]
              rw [← mul_assoc (B.C1 + B.C2) B.C1 (B.C2 + B.C3)]
              rw [mul_assoc ((B.C1 + B.C2) * B.C1) (B.C2 + B.C3) _]
              have hInner : ∀ (S Q : F), (S * Q) * S = (S * S) * Q := by
                intro S Q
                rw [mul_comm (S * Q) S, ← mul_assoc S S Q]
              rw [hInner (B.C2 + B.C3) _]
        _ = ((B.C1 + B.C2) * B.C1) * ((B.C2 + B.C3) * ((B.C3 * (u - v3)) * (B.C3 * (u - v3)))) := by
              rw [mul_div_cancel_left _ hSq23]
        _ = ((B.C1 * B.C3) * (((B.C1 + B.C2) * B.C3) * ((u - v3) * (u - v3)))) * (B.C2 + B.C3) := by
              have hProd : (B.C3 * (u - v3)) * (B.C3 * (u - v3)) =
                  (B.C3 * B.C3) * ((u - v3) * (u - v3)) := by rw [mul_mul_mul_comm]
              rw [hProd]
              rw [mul_comm (B.C2 + B.C3) _, ← mul_assoc ((B.C1 + B.C2) * B.C1) _ (B.C2 + B.C3)]
              have hCore : ((B.C1 + B.C2) * B.C1) * ((B.C3 * B.C3) * ((u - v3) * (u - v3))) =
                  (B.C1 * B.C3) * (((B.C1 + B.C2) * B.C3) * ((u - v3) * (u - v3))) := by
                rw [← mul_assoc ((B.C1 + B.C2) * B.C1) (B.C3 * B.C3) _]
                rw [mul_comm (B.C1 + B.C2) B.C1, mul_mul_mul_comm B.C1 (B.C1 + B.C2) B.C3 B.C3]
                rw [mul_assoc (B.C1 * B.C3) ((B.C1 + B.C2) * B.C3) _]
              rw [hCore]
    rw [hNum]
    apply (eq_div_iff_mul_eq (mul_ne_zero hDenNe hTotNe)).mpr
    calc
      (((B.C1 + B.C2) * (B.C2 + B.C3)) * m138_cap3TotalC B) *
        ((((B.C1 * B.C3) * (((B.C1 + B.C2) * B.C3) * sq (u - v3))) /
          ((B.C1 + B.C2) * (B.C2 + B.C3))) / m138_cap3TotalC B)
        = ((B.C1 + B.C2) * (B.C2 + B.C3)) *
          (m138_cap3TotalC B *
            ((((B.C1 * B.C3) * (((B.C1 + B.C2) * B.C3) * sq (u - v3))) /
              ((B.C1 + B.C2) * (B.C2 + B.C3))) / m138_cap3TotalC B)) := by rw [mul_assoc]
      _ = ((B.C1 * B.C3) * (((B.C1 + B.C2) * B.C3) * sq (u - v3))) := by
          rw [mul_div_cancel_left _ hTotNe, mul_div_cancel_left _ hDenNe]

  have hFac2 := m138_unsigned_merged_free_energy B
    ((B.C1 * v1 + B.C2 * w) / (B.C1 + B.C2)) w v1 w hTotNe
  have hGap12 : (B.C1 * v1 + B.C2 * w) / (B.C1 + B.C2) - w =
      (B.C1 * (v1 - w)) / (B.C1 + B.C2) := by
    apply (eq_div_iff_mul_eq h12ne).mpr
    rw [mul_sub, mul_div_cancel_left _ h12ne, add_mul, mul_sub]
    rw [sub_eq_add_neg, neg_add, add_add_add_comm, add_neg_cancel, add_zero, ← sub_eq_add_neg]
  have hStep12 : m138_cap3TwoUnsignedFreeE B (m138_share12Pos B { v1 := v1, v2 := w, v3 := w }) =
      m138_kappa123 B * m138_cap3TwoUnsignedFreeE B { v1 := v1, v2 := w, v3 := w } := by
    dsimp only [m138_share12Pos]
    rw [hFac2.1, hFac2.2, hGap12, m138_sq_div _ h12ne]
    dsimp only [m138_kappa123]
    rw [m138_div_mul_div _ _ hDenNe hTotNe]
    have hNum : ((B.C1 + B.C2) * B.C3) * (sq (B.C1 * (v1 - w)) / sq (B.C1 + B.C2)) =
        ((B.C1 * B.C3) * ((B.C1 * (B.C2 + B.C3)) * sq (v1 - w))) /
          ((B.C1 + B.C2) * (B.C2 + B.C3)) := by
      apply (eq_div_iff_mul_eq hDenNe).mpr
      have hSq12 : (B.C1 + B.C2) * (B.C1 + B.C2) ≠ 0 := mul_ne_zero h12ne h12ne
      apply eq_of_mul_right_cancel h12ne
      dsimp only [sq]
      calc
        (((B.C1 + B.C2) * (B.C2 + B.C3)) *
          (((B.C1 + B.C2) * B.C3) *
            (((B.C1 * (v1 - w)) * (B.C1 * (v1 - w))) / ((B.C1 + B.C2) * (B.C1 + B.C2))))) * (B.C1 + B.C2)
          = ((B.C2 + B.C3) * B.C3) * ((B.C1 + B.C2) *
              (((B.C1 + B.C2) * (B.C1 + B.C2)) *
                (((B.C1 * (v1 - w)) * (B.C1 * (v1 - w))) / ((B.C1 + B.C2) * (B.C1 + B.C2))))) := by
              rw [mul_comm (B.C1 + B.C2) (B.C2 + B.C3)]
              rw [mul_mul_mul_comm (B.C2 + B.C3) (B.C1 + B.C2) ((B.C1 + B.C2) * B.C3) _]
              rw [mul_comm (B.C1 + B.C2) B.C3]
              rw [mul_assoc ((B.C2 + B.C3) * (B.C3 * (B.C1 + B.C2))) _ (B.C1 + B.C2)]
              rw [← mul_assoc (B.C2 + B.C3) B.C3 (B.C1 + B.C2)]
              rw [mul_assoc ((B.C2 + B.C3) * B.C3) (B.C1 + B.C2) _]
              have hInner : ∀ (S Q : F), (S * Q) * S = (S * S) * Q := by
                intro S Q
                rw [mul_comm (S * Q) S, ← mul_assoc S S Q]
              rw [hInner (B.C1 + B.C2) _]
        _ = ((B.C2 + B.C3) * B.C3) * ((B.C1 + B.C2) * ((B.C1 * (v1 - w)) * (B.C1 * (v1 - w)))) := by
              rw [mul_div_cancel_left _ hSq12]
        _ = ((B.C1 * B.C3) * ((B.C1 * (B.C2 + B.C3)) * ((v1 - w) * (v1 - w)))) * (B.C1 + B.C2) := by
              have hProd : (B.C1 * (v1 - w)) * (B.C1 * (v1 - w)) =
                  (B.C1 * B.C1) * ((v1 - w) * (v1 - w)) := by rw [mul_mul_mul_comm]
              rw [hProd]
              rw [mul_comm (B.C1 + B.C2) _, ← mul_assoc ((B.C2 + B.C3) * B.C3) _ (B.C1 + B.C2)]
              have hCore : ((B.C2 + B.C3) * B.C3) * ((B.C1 * B.C1) * ((v1 - w) * (v1 - w))) =
                  (B.C1 * B.C3) * ((B.C1 * (B.C2 + B.C3)) * ((v1 - w) * (v1 - w))) := by
                rw [← mul_assoc ((B.C2 + B.C3) * B.C3) (B.C1 * B.C1) _]
                rw [mul_mul_mul_comm (B.C2 + B.C3) B.C3 B.C1 B.C1]
                rw [mul_comm (B.C2 + B.C3) B.C1, mul_comm B.C3 B.C1]
                rw [mul_comm (B.C1 * (B.C2 + B.C3)) (B.C1 * B.C3)]
                rw [mul_assoc (B.C1 * B.C3) (B.C1 * (B.C2 + B.C3)) _]
              rw [hCore]
    rw [hNum]
    apply (eq_div_iff_mul_eq (mul_ne_zero hDenNe hTotNe)).mpr
    calc
      (((B.C1 + B.C2) * (B.C2 + B.C3)) * m138_cap3TotalC B) *
        ((((B.C1 * B.C3) * ((B.C1 * (B.C2 + B.C3)) * sq (v1 - w))) /
          ((B.C1 + B.C2) * (B.C2 + B.C3))) / m138_cap3TotalC B)
        = ((B.C1 + B.C2) * (B.C2 + B.C3)) *
          (m138_cap3TotalC B *
            ((((B.C1 * B.C3) * ((B.C1 * (B.C2 + B.C3)) * sq (v1 - w))) /
              ((B.C1 + B.C2) * (B.C2 + B.C3))) / m138_cap3TotalC B)) := by rw [mul_assoc]
      _ = ((B.C1 * B.C3) * ((B.C1 * (B.C2 + B.C3)) * sq (v1 - w))) := by
          rw [mul_div_cancel_left _ hTotNe, mul_div_cancel_left _ hDenNe]

  have hKapPos : (0 : F) < m138_kappa123 B :=
    div_pos (OrderedField.mul_pos hC1 hC3) hDenPos
  have hOneSub : 1 - m138_kappa123 B = (B.C2 * m138_cap3TotalC B) / ((B.C1 + B.C2) * (B.C2 + B.C3)) := by
    dsimp only [m138_kappa123, m138_cap3TotalC]
    apply (eq_div_iff_mul_eq hDenNe).mpr
    rw [mul_sub, mul_one, mul_div_cancel_left _ hDenNe]
    calc
      (B.C1 + B.C2) * (B.C2 + B.C3) - B.C1 * B.C3
        = (B.C1 * B.C2 + B.C1 * B.C3) + (B.C2 * B.C2 + B.C2 * B.C3) - B.C1 * B.C3 := by
            rw [add_mul, mul_add, mul_add]
      _ = (B.C1 * B.C2 + (B.C2 * B.C2 + B.C2 * B.C3)) + B.C1 * B.C3 - B.C1 * B.C3 := by
            rw [add_assoc (B.C1 * B.C2) (B.C1 * B.C3) _, add_comm (B.C1 * B.C3) _]
            rw [← add_assoc (B.C1 * B.C2) _ (B.C1 * B.C3)]
      _ = B.C1 * B.C2 + (B.C2 * B.C2 + B.C2 * B.C3) := by rw [add_sub_cancel]
      _ = B.C2 * ((B.C1 + B.C2) + B.C3) := by
            rw [mul_add B.C2 (B.C1 + B.C2) B.C3, mul_add B.C2 B.C1 B.C2]
            rw [mul_comm B.C2 B.C1, add_assoc]
  have hKapLtOne : m138_kappa123 B < 1 := by
    apply lt_of_sub_pos
    rw [hOneSub]
    exact div_pos (OrderedField.mul_pos hC2 hTotPos) hDenPos
  exact ⟨hStep23, hStep12, hKapPos, hKapLtOne⟩

private theorem m138_unsigned_sched_invariants {F : Type u} [OrderedField F]
    (B : m138_Cap3Bank F) (s : m138_Cap3State F)
    (hC1 : (0 : F) < B.C1) (hC2 : (0 : F) < B.C2) (hC3 : (0 : F) < B.C3) :
    ∀ (k : Nat),
      m138_cap3UnsignedQ B (m138_unsignedSchedA B k s) = m138_cap3UnsignedQ B s ∧
      m138_cap3UnsignedQ B (m138_unsignedSchedB B k s) = m138_cap3UnsignedQ B s ∧
      (match m138_isEvenStep k with
       | true =>
           (m138_unsignedSchedA B k s).v1 = (m138_unsignedSchedA B k s).v2 ∧
           (m138_unsignedSchedB B k s).v2 = (m138_unsignedSchedB B k s).v3
       | false =>
           (m138_unsignedSchedA B k s).v2 = (m138_unsignedSchedA B k s).v3 ∧
           (m138_unsignedSchedB B k s).v1 = (m138_unsignedSchedB B k s).v2)
  | 0 => by
      dsimp only [m138_unsignedSchedA, m138_unsignedSchedB, m138_isEvenStep]
      have h12ne : B.C1 + B.C2 ≠ 0 := ne_of_gt (add_pos hC1 hC2)
      have h23ne : B.C2 + B.C3 ≠ 0 := ne_of_gt (add_pos hC2 hC3)
      have hBase := m138_unsigned_pairwise_charge_and_heat B s h12ne h23ne
      exact ⟨hBase.1, hBase.2.1, ⟨rfl, rfl⟩⟩
  | Nat.succ k => by
      have ih := m138_unsigned_sched_invariants B s hC1 hC2 hC3 k
      have h12ne : B.C1 + B.C2 ≠ 0 := ne_of_gt (add_pos hC1 hC2)
      have h23ne : B.C2 + B.C3 ≠ 0 := ne_of_gt (add_pos hC2 hC3)
      dsimp only [m138_unsignedSchedA, m138_unsignedSchedB, m138_isEvenStep]
      cases m138_isEvenStep k with
      | true =>
          dsimp only
          have hCA := (m138_unsigned_pairwise_charge_and_heat B (m138_unsignedSchedA B k s) h12ne h23ne).2.1
          have hCB := (m138_unsigned_pairwise_charge_and_heat B (m138_unsignedSchedB B k s) h12ne h23ne).1
          rw [ih.1] at hCA
          rw [ih.2.1] at hCB
          exact ⟨hCA, hCB, ⟨rfl, rfl⟩⟩
      | false =>
          dsimp only
          have hCA := (m138_unsigned_pairwise_charge_and_heat B (m138_unsignedSchedA B k s) h12ne h23ne).1
          have hCB := (m138_unsigned_pairwise_charge_and_heat B (m138_unsignedSchedB B k s) h12ne h23ne).2.1
          rw [ih.1] at hCA
          rw [ih.2.1] at hCB
          exact ⟨hCA, hCB, ⟨rfl, rfl⟩⟩

private theorem m138_unsigned_energy_commutator {F : Type u} [OrderedField F]
    (B : m138_Cap3Bank F) (s : m138_Cap3State F)
    (hC1 : (0 : F) < B.C1) (hC2 : (0 : F) < B.C2) (hC3 : (0 : F) < B.C3) :
    ∀ (k : Nat),
      m138_cap3TwoE B (m138_unsignedSchedA B k s) -
        m138_cap3TwoE B (m138_unsignedSchedB B k s) =
        -(m138_powF (m138_kappa123 B) k * (m138_twoHeat12Pos B s - m138_twoHeat23Pos B s)) := by
  have h12ne : B.C1 + B.C2 ≠ 0 := ne_of_gt (add_pos hC1 hC2)
  have h23ne : B.C2 + B.C3 ≠ 0 := ne_of_gt (add_pos hC2 hC3)
  have hDiffFree : ∀ (k : Nat),
      m138_cap3TwoE B (m138_unsignedSchedA B k s) -
        m138_cap3TwoE B (m138_unsignedSchedB B k s) =
        m138_cap3TwoUnsignedFreeE B (m138_unsignedSchedA B k s) -
          m138_cap3TwoUnsignedFreeE B (m138_unsignedSchedB B k s) := by
    intro k
    have hQ := m138_unsigned_sched_invariants B s hC1 hC2 hC3 k
    dsimp only [m138_cap3TwoUnsignedFreeE]
    rw [hQ.1, hQ.2.1]
    have hSubCommon : ∀ (X Y Z : F), (X - Z) - (Y - Z) = X - Y := by
      intro X Y Z
      rw [sub_eq_add_neg (X - Z) (Y - Z), sub_eq_add_neg X Z, sub_eq_add_neg Y Z]
      rw [neg_add, neg_neg, add_add_add_comm, neg_add_cancel, add_zero, ← sub_eq_add_neg]
    rw [hSubCommon]
  have hFreeStep : ∀ (k : Nat),
      m138_cap3TwoUnsignedFreeE B (m138_unsignedSchedA B (Nat.succ k) s) =
        m138_kappa123 B * m138_cap3TwoUnsignedFreeE B (m138_unsignedSchedA B k s) ∧
      m138_cap3TwoUnsignedFreeE B (m138_unsignedSchedB B (Nat.succ k) s) =
        m138_kappa123 B * m138_cap3TwoUnsignedFreeE B (m138_unsignedSchedB B k s) := by
    intro k
    have hShape := (m138_unsigned_sched_invariants B s hC1 hC2 hC3 k).2.2
    dsimp only [m138_unsignedSchedA, m138_unsignedSchedB]
    cases hk : m138_isEvenStep k with
    | true =>
        rw [hk] at hShape
        dsimp only at hShape ⊢
        have hAeq : m138_unsignedSchedA B k s =
            { v1 := (m138_unsignedSchedA B k s).v1,
              v2 := (m138_unsignedSchedA B k s).v1,
              v3 := (m138_unsignedSchedA B k s).v3 } := by
          cases hA : m138_unsignedSchedA B k s with
          | mk a1 a2 a3 =>
              rw [hA] at hShape
              dsimp only at hShape ⊢
              rw [hShape.1]
        have hBeq : m138_unsignedSchedB B k s =
            { v1 := (m138_unsignedSchedB B k s).v1,
              v2 := (m138_unsignedSchedB B k s).v2,
              v3 := (m138_unsignedSchedB B k s).v2 } := by
          cases hB : m138_unsignedSchedB B k s with
          | mk b1 b2 b3 =>
              rw [hB] at hShape
              dsimp only at hShape ⊢
              rw [hShape.2]
        have hCol := m138_unsigned_one_step_collapse B
          (m138_unsignedSchedA B k s).v1 (m138_unsignedSchedA B k s).v3
          (m138_unsignedSchedB B k s).v1 (m138_unsignedSchedB B k s).v2 hC1 hC2 hC3
        have h1 := hCol.1
        have h2 := hCol.2.1
        rw [← hAeq] at h1
        rw [← hBeq] at h2
        exact ⟨h1, h2⟩
    | false =>
        rw [hk] at hShape
        dsimp only at hShape ⊢
        have hAeq : m138_unsignedSchedA B k s =
            { v1 := (m138_unsignedSchedA B k s).v1,
              v2 := (m138_unsignedSchedA B k s).v2,
              v3 := (m138_unsignedSchedA B k s).v2 } := by
          cases hA : m138_unsignedSchedA B k s with
          | mk a1 a2 a3 =>
              rw [hA] at hShape
              dsimp only at hShape ⊢
              rw [hShape.1]
        have hBeq : m138_unsignedSchedB B k s =
            { v1 := (m138_unsignedSchedB B k s).v1,
              v2 := (m138_unsignedSchedB B k s).v1,
              v3 := (m138_unsignedSchedB B k s).v3 } := by
          cases hB : m138_unsignedSchedB B k s with
          | mk b1 b2 b3 =>
              rw [hB] at hShape
              dsimp only at hShape ⊢
              rw [hShape.2]
        have hCol := m138_unsigned_one_step_collapse B
          (m138_unsignedSchedB B k s).v1 (m138_unsignedSchedB B k s).v3
          (m138_unsignedSchedA B k s).v1 (m138_unsignedSchedA B k s).v2 hC1 hC2 hC3
        have h1 := hCol.2.1
        have h2 := hCol.1
        rw [← hAeq] at h1
        rw [← hBeq] at h2
        exact ⟨h1, h2⟩
  have hFreeComm : ∀ (k : Nat),
      m138_cap3TwoUnsignedFreeE B (m138_unsignedSchedA B k s) -
        m138_cap3TwoUnsignedFreeE B (m138_unsignedSchedB B k s) =
        -(m138_powF (m138_kappa123 B) k * (m138_twoHeat12Pos B s - m138_twoHeat23Pos B s)) := by
    intro k
    induction k with
    | zero =>
        rw [← hDiffFree 0]
        dsimp only [m138_unsignedSchedA, m138_unsignedSchedB, m138_powF]
        rw [one_mul]
        have hJ := m138_unsigned_pairwise_charge_and_heat B s h12ne h23ne
        have hEA : m138_cap3TwoE B (m138_share12Pos B s) =
            m138_cap3TwoE B s - m138_twoHeat12Pos B s := by
          calc
            m138_cap3TwoE B (m138_share12Pos B s)
              = m138_cap3TwoE B s - (m138_cap3TwoE B s - m138_cap3TwoE B (m138_share12Pos B s)) := by
                  rw [sub_eq_add_neg (m138_cap3TwoE B s) (m138_cap3TwoE B s - _)]
                  rw [sub_eq_add_neg (m138_cap3TwoE B s) (m138_cap3TwoE B (m138_share12Pos B s)), neg_add, neg_neg]
                  rw [← add_assoc, add_neg_cancel, zero_add]
            _ = m138_cap3TwoE B s - m138_twoHeat12Pos B s := by rw [hJ.2.2.1]
        have hEB : m138_cap3TwoE B (m138_share23Pos B s) =
            m138_cap3TwoE B s - m138_twoHeat23Pos B s := by
          calc
            m138_cap3TwoE B (m138_share23Pos B s)
              = m138_cap3TwoE B s - (m138_cap3TwoE B s - m138_cap3TwoE B (m138_share23Pos B s)) := by
                  rw [sub_eq_add_neg (m138_cap3TwoE B s) (m138_cap3TwoE B s - _)]
                  rw [sub_eq_add_neg (m138_cap3TwoE B s) (m138_cap3TwoE B (m138_share23Pos B s)), neg_add, neg_neg]
                  rw [← add_assoc, add_neg_cancel, zero_add]
            _ = m138_cap3TwoE B s - m138_twoHeat23Pos B s := by rw [hJ.2.2.2]
        rw [hEA, hEB]
        rw [sub_eq_add_neg (m138_cap3TwoE B s - m138_twoHeat12Pos B s) (m138_cap3TwoE B s - m138_twoHeat23Pos B s)]
        rw [sub_eq_add_neg (m138_cap3TwoE B s) (m138_twoHeat12Pos B s)]
        rw [sub_eq_add_neg (m138_cap3TwoE B s) (m138_twoHeat23Pos B s)]
        rw [neg_add, neg_neg, add_add_add_comm, add_neg_cancel, zero_add]
        rw [add_comm, ← sub_eq_add_neg, ← neg_sub (m138_twoHeat12Pos B s) (m138_twoHeat23Pos B s)]
    | succ k ih =>
        have hStep := hFreeStep k
        rw [hStep.1, hStep.2, ← mul_sub, ih]
        dsimp only [m138_powF]
        rw [mul_neg, mul_assoc]
  intro k
  rw [hDiffFree k, hFreeComm k]

private theorem m138_unsigned_two_step_pair_contraction {F : Type u} [OrderedField F]
    (B : m138_Cap3Bank F) (uA zA xB wB : F)
    (h12ne : B.C1 + B.C2 ≠ 0) (h23ne : B.C2 + B.C3 ≠ 0)
    (hQ : m138_cap3UnsignedQ B { v1 := uA, v2 := uA, v3 := zA } =
          m138_cap3UnsignedQ B { v1 := xB, v2 := wB, v3 := wB }) :
    let A2 := m138_share12Pos B (m138_share23Pos B { v1 := uA, v2 := uA, v3 := zA })
    let B2 := m138_share23Pos B (m138_share12Pos B { v1 := xB, v2 := wB, v3 := wB })
    A2.v1 - B2.v1 = m138_kappa123 B * (uA - xB) ∧
    A2.v2 - B2.v2 = m138_kappa123 B * (uA - wB) ∧
    A2.v3 - B2.v3 = m138_kappa123 B * (zA - wB) := by
  dsimp only [m138_cap3UnsignedQ] at hQ
  have hDenNe : (B.C1 + B.C2) * (B.C2 + B.C3) ≠ 0 := mul_ne_zero h12ne h23ne
  have hKapClear : ∀ (diff : F),
      (m138_kappa123 B * diff) * ((B.C1 + B.C2) * (B.C2 + B.C3)) = (B.C1 * B.C3) * diff := by
    intro diff
    dsimp only [m138_kappa123]
    rw [mul_comm _ diff, mul_assoc diff _ _, div_mul_cancel _ hDenNe, mul_comm]
  have hSub23A : B.C2 * uA + B.C3 * zA = ((B.C1 * xB + B.C2 * wB) + B.C3 * wB) - B.C1 * uA := by
    calc
      B.C2 * uA + B.C3 * zA
        = ((B.C1 * uA + B.C2 * uA) + B.C3 * zA) - B.C1 * uA := by
            rw [add_comm (B.C1 * uA) (B.C2 * uA), add_assoc (B.C2 * uA) (B.C1 * uA) (B.C3 * zA)]
            rw [add_comm (B.C1 * uA) (B.C3 * zA), ← add_assoc, add_sub_cancel]
      _ = ((B.C1 * xB + B.C2 * wB) + B.C3 * wB) - B.C1 * uA := by rw [hQ]
  let wA := (B.C2 * uA + B.C3 * zA) / (B.C2 + B.C3)
  let uB := (B.C1 * xB + B.C2 * wB) / (B.C1 + B.C2)
  have hwA_mul : (B.C2 + B.C3) * wA = ((B.C1 * xB + B.C2 * wB) + B.C3 * wB) - B.C1 * uA := by
    dsimp only [wA]
    rw [mul_div_cancel_left _ h23ne, hSub23A]
  have huB_mul : (B.C1 + B.C2) * uB = B.C1 * xB + B.C2 * wB := by
    dsimp only [uB]
    rw [mul_div_cancel_left _ h12ne]

  have hComp1 : (B.C1 * uA + B.C2 * wA) / (B.C1 + B.C2) - uB = m138_kappa123 B * (uA - xB) := by
    apply eq_of_mul_right_cancel hDenNe
    rw [hKapClear (uA - xB), sub_mul]
    have hL1 : ((B.C1 * uA + B.C2 * wA) / (B.C1 + B.C2)) * ((B.C1 + B.C2) * (B.C2 + B.C3)) =
        (B.C2 + B.C3) * (B.C1 * uA) + B.C2 * ((B.C2 + B.C3) * wA) := by
      rw [← mul_assoc _ (B.C1 + B.C2) (B.C2 + B.C3), div_mul_cancel _ h12ne]
      rw [mul_comm _ (B.C2 + B.C3), mul_add]
      rw [mul_comm (B.C2 + B.C3) (B.C2 * wA), mul_assoc B.C2 wA (B.C2 + B.C3)]
      rw [mul_comm wA (B.C2 + B.C3)]
    have hL2 : uB * ((B.C1 + B.C2) * (B.C2 + B.C3)) = (B.C2 + B.C3) * (B.C1 * xB + B.C2 * wB) := by
      rw [← mul_assoc uB (B.C1 + B.C2) (B.C2 + B.C3), mul_comm uB (B.C1 + B.C2), huB_mul, mul_comm]
    rw [hL1, hL2, hwA_mul]
    calc
      ((B.C2 + B.C3) * (B.C1 * uA) + B.C2 * (((B.C1 * xB + B.C2 * wB) + B.C3 * wB) - B.C1 * uA)) -
        (B.C2 + B.C3) * (B.C1 * xB + B.C2 * wB)
        = ((B.C2 * (B.C1 * uA) + B.C3 * (B.C1 * uA)) +
            (B.C2 * ((B.C1 * xB + B.C2 * wB) + B.C3 * wB) - B.C2 * (B.C1 * uA))) -
          (B.C2 * (B.C1 * xB + B.C2 * wB) + B.C3 * (B.C1 * xB + B.C2 * wB)) := by
            rw [add_mul B.C2 B.C3 (B.C1 * uA), mul_sub B.C2 _ (B.C1 * uA)]
            rw [add_mul B.C2 B.C3 (B.C1 * xB + B.C2 * wB)]
      _ = (B.C3 * (B.C1 * uA) + B.C2 * ((B.C1 * xB + B.C2 * wB) + B.C3 * wB)) -
          (B.C2 * (B.C1 * xB + B.C2 * wB) + B.C3 * (B.C1 * xB + B.C2 * wB)) := by
            have hMid : (B.C2 * (B.C1 * uA) + B.C3 * (B.C1 * uA)) +
                (B.C2 * ((B.C1 * xB + B.C2 * wB) + B.C3 * wB) - B.C2 * (B.C1 * uA)) =
                B.C3 * (B.C1 * uA) + B.C2 * ((B.C1 * xB + B.C2 * wB) + B.C3 * wB) := by
              rw [add_comm (B.C2 * (B.C1 * uA)) (B.C3 * (B.C1 * uA))]
              rw [add_assoc (B.C3 * (B.C1 * uA)) (B.C2 * (B.C1 * uA)) _]
              rw [add_comm (B.C2 * (B.C1 * uA)) _, sub_add_cancel]
            rw [hMid]
      _ = (B.C3 * (B.C1 * uA) + (B.C2 * (B.C1 * xB + B.C2 * wB) + B.C2 * (B.C3 * wB))) -
          (B.C2 * (B.C1 * xB + B.C2 * wB) + (B.C3 * (B.C1 * xB) + B.C3 * (B.C2 * wB))) := by
            rw [mul_add B.C2 (B.C1 * xB + B.C2 * wB) (B.C3 * wB)]
            rw [mul_add B.C3 (B.C1 * xB) (B.C2 * wB)]
      _ = B.C3 * (B.C1 * uA) - B.C3 * (B.C1 * xB) := by
            have hSwap : B.C2 * (B.C3 * wB) = B.C3 * (B.C2 * wB) := by
              rw [← mul_assoc, ← mul_assoc, mul_comm B.C2 B.C3]
            rw [hSwap]
            rw [add_comm (B.C3 * (B.C1 * xB)) (B.C3 * (B.C2 * wB))]
            rw [← add_assoc (B.C2 * (B.C1 * xB + B.C2 * wB)) (B.C3 * (B.C2 * wB)) (B.C3 * (B.C1 * xB))]
            rw [add_comm (B.C2 * (B.C1 * xB + B.C2 * wB) + B.C3 * (B.C2 * wB)) (B.C3 * (B.C1 * xB))]
            rw [sub_eq_add_neg, neg_add, add_add_add_comm, add_neg_cancel, add_zero, ← sub_eq_add_neg]
      _ = (B.C1 * B.C3) * (uA - xB) := by
            rw [← mul_sub B.C3 (B.C1 * uA) (B.C1 * xB), ← mul_sub B.C1 uA xB, ← mul_assoc B.C3 B.C1 (uA - xB), mul_comm B.C3 B.C1]

  have hComp2 : (B.C1 * uA + B.C2 * wA) / (B.C1 + B.C2) -
      (B.C2 * uB + B.C3 * wB) / (B.C2 + B.C3) = m138_kappa123 B * (uA - wB) := by
    apply eq_of_mul_right_cancel hDenNe
    rw [hKapClear (uA - wB), sub_mul]
    have hL1 : ((B.C1 * uA + B.C2 * wA) / (B.C1 + B.C2)) * ((B.C1 + B.C2) * (B.C2 + B.C3)) =
        (B.C2 + B.C3) * (B.C1 * uA) + B.C2 * ((B.C2 + B.C3) * wA) := by
      rw [← mul_assoc _ (B.C1 + B.C2) (B.C2 + B.C3), div_mul_cancel _ h12ne]
      rw [mul_comm _ (B.C2 + B.C3), mul_add]
      rw [mul_comm (B.C2 + B.C3) (B.C2 * wA), mul_assoc B.C2 wA (B.C2 + B.C3)]
      rw [mul_comm wA (B.C2 + B.C3)]
    have hL2 : ((B.C2 * uB + B.C3 * wB) / (B.C2 + B.C3)) * ((B.C1 + B.C2) * (B.C2 + B.C3)) =
        B.C2 * ((B.C1 + B.C2) * uB) + (B.C1 + B.C2) * (B.C3 * wB) := by
      rw [mul_comm (B.C1 + B.C2) (B.C2 + B.C3)]
      rw [← mul_assoc _ (B.C2 + B.C3) (B.C1 + B.C2), div_mul_cancel _ h23ne]
      rw [mul_comm _ (B.C1 + B.C2), mul_add]
      rw [mul_comm (B.C1 + B.C2) (B.C2 * uB), mul_assoc B.C2 uB (B.C1 + B.C2)]
      rw [mul_comm uB (B.C1 + B.C2)]
    rw [hL1, hL2, hwA_mul, huB_mul]
    calc
      ((B.C2 + B.C3) * (B.C1 * uA) + B.C2 * (((B.C1 * xB + B.C2 * wB) + B.C3 * wB) - B.C1 * uA)) -
        (B.C2 * (B.C1 * xB + B.C2 * wB) + (B.C1 + B.C2) * (B.C3 * wB))
        = (B.C3 * (B.C1 * uA) + (B.C2 * (B.C1 * xB + B.C2 * wB) + B.C2 * (B.C3 * wB))) -
          ((B.C2 * (B.C1 * xB + B.C2 * wB) + B.C2 * (B.C3 * wB)) + B.C1 * (B.C3 * wB)) := by
            rw [add_mul B.C2 B.C3 (B.C1 * uA), mul_sub B.C2 _ (B.C1 * uA)]
            have hMid : (B.C2 * (B.C1 * uA) + B.C3 * (B.C1 * uA)) +
                (B.C2 * ((B.C1 * xB + B.C2 * wB) + B.C3 * wB) - B.C2 * (B.C1 * uA)) =
                B.C3 * (B.C1 * uA) + B.C2 * ((B.C1 * xB + B.C2 * wB) + B.C3 * wB) := by
              rw [add_comm (B.C2 * (B.C1 * uA)) (B.C3 * (B.C1 * uA))]
              rw [add_assoc (B.C3 * (B.C1 * uA)) (B.C2 * (B.C1 * uA)) _]
              rw [add_comm (B.C2 * (B.C1 * uA)) _, sub_add_cancel]
            rw [hMid, mul_add B.C2 (B.C1 * xB + B.C2 * wB) (B.C3 * wB)]
            rw [add_mul B.C1 B.C2 (B.C3 * wB), add_comm (B.C1 * (B.C3 * wB)) (B.C2 * (B.C3 * wB))]
            rw [← add_assoc (B.C2 * (B.C1 * xB + B.C2 * wB)) (B.C2 * (B.C3 * wB)) (B.C1 * (B.C3 * wB))]
      _ = B.C3 * (B.C1 * uA) - B.C1 * (B.C3 * wB) := by
            rw [add_comm (B.C2 * (B.C1 * xB + B.C2 * wB) + B.C2 * (B.C3 * wB)) (B.C1 * (B.C3 * wB))]
            rw [sub_eq_add_neg, neg_add, add_add_add_comm, add_neg_cancel, add_zero, ← sub_eq_add_neg]
      _ = (B.C1 * B.C3) * (uA - wB) := by
            have h1 : B.C3 * (B.C1 * uA) = (B.C1 * B.C3) * uA := by
              rw [← mul_assoc, mul_comm B.C3 B.C1]
            have h2 : B.C1 * (B.C3 * wB) = (B.C1 * B.C3) * wB := by rw [← mul_assoc]
            rw [h1, h2, ← mul_sub]

  have hSub12B : B.C1 * xB + B.C2 * wB = ((B.C1 * uA + B.C2 * uA) + B.C3 * zA) - B.C3 * wB := by
    calc
      B.C1 * xB + B.C2 * wB
        = ((B.C1 * xB + B.C2 * wB) + B.C3 * wB) - B.C3 * wB := by rw [add_sub_cancel]
      _ = ((B.C1 * uA + B.C2 * uA) + B.C3 * zA) - B.C3 * wB := by rw [← hQ]
  have hwA_direct : (B.C2 + B.C3) * wA = B.C2 * uA + B.C3 * zA := by
    dsimp only [wA]
    rw [mul_div_cancel_left _ h23ne]
  have huB_alt : (B.C1 + B.C2) * uB = ((B.C1 * uA + B.C2 * uA) + B.C3 * zA) - B.C3 * wB := by
    rw [huB_mul, hSub12B]
  have hComp3 : wA - (B.C2 * uB + B.C3 * wB) / (B.C2 + B.C3) = m138_kappa123 B * (zA - wB) := by
    apply eq_of_mul_right_cancel hDenNe
    rw [hKapClear (zA - wB), sub_mul]
    have hL1 : wA * ((B.C1 + B.C2) * (B.C2 + B.C3)) = (B.C1 + B.C2) * (B.C2 * uA + B.C3 * zA) := by
      rw [mul_comm (B.C1 + B.C2) (B.C2 + B.C3), ← mul_assoc wA (B.C2 + B.C3) (B.C1 + B.C2)]
      rw [mul_comm wA (B.C2 + B.C3), hwA_direct, mul_comm]
    have hL2 : ((B.C2 * uB + B.C3 * wB) / (B.C2 + B.C3)) * ((B.C1 + B.C2) * (B.C2 + B.C3)) =
        B.C2 * ((B.C1 + B.C2) * uB) + (B.C1 + B.C2) * (B.C3 * wB) := by
      rw [mul_comm (B.C1 + B.C2) (B.C2 + B.C3)]
      rw [← mul_assoc _ (B.C2 + B.C3) (B.C1 + B.C2), div_mul_cancel _ h23ne]
      rw [mul_comm _ (B.C1 + B.C2), mul_add]
      rw [mul_comm (B.C1 + B.C2) (B.C2 * uB), mul_assoc B.C2 uB (B.C1 + B.C2)]
      rw [mul_comm uB (B.C1 + B.C2)]
    rw [hL1, hL2, huB_alt]
    calc
      (B.C1 + B.C2) * (B.C2 * uA + B.C3 * zA) -
        (B.C2 * (((B.C1 * uA + B.C2 * uA) + B.C3 * zA) - B.C3 * wB) + (B.C1 + B.C2) * (B.C3 * wB))
        = (B.C1 * (B.C2 * uA + B.C3 * zA) + B.C2 * (B.C2 * uA + B.C3 * zA)) -
          ((B.C2 * ((B.C1 * uA + B.C2 * uA) + B.C3 * zA) - B.C2 * (B.C3 * wB)) +
            (B.C1 * (B.C3 * wB) + B.C2 * (B.C3 * wB))) := by
            rw [add_mul B.C1 B.C2 (B.C2 * uA + B.C3 * zA)]
            rw [mul_sub B.C2 _ (B.C3 * wB), add_mul B.C1 B.C2 (B.C3 * wB)]
      _ = ((B.C1 * (B.C2 * uA) + B.C1 * (B.C3 * zA)) + (B.C2 * (B.C2 * uA) + B.C2 * (B.C3 * zA))) -
          (B.C2 * ((B.C1 * uA + B.C2 * uA) + B.C3 * zA) + B.C1 * (B.C3 * wB)) := by
            rw [mul_add B.C1 (B.C2 * uA) (B.C3 * zA), mul_add B.C2 (B.C2 * uA) (B.C3 * zA)]
            have hSubAdd : (B.C2 * ((B.C1 * uA + B.C2 * uA) + B.C3 * zA) - B.C2 * (B.C3 * wB)) +
                (B.C1 * (B.C3 * wB) + B.C2 * (B.C3 * wB)) =
                B.C2 * ((B.C1 * uA + B.C2 * uA) + B.C3 * zA) + B.C1 * (B.C3 * wB) := by
              rw [add_comm (B.C1 * (B.C3 * wB)) (B.C2 * (B.C3 * wB))]
              rw [← add_assoc _ (B.C2 * (B.C3 * wB)) (B.C1 * (B.C3 * wB)), sub_add_cancel]
            rw [hSubAdd]
      _ = (B.C1 * (B.C3 * zA) + B.C2 * ((B.C1 * uA + B.C2 * uA) + B.C3 * zA)) -
          (B.C2 * ((B.C1 * uA + B.C2 * uA) + B.C3 * zA) + B.C1 * (B.C3 * wB)) := by
            have hRearr : (B.C1 * (B.C2 * uA) + B.C1 * (B.C3 * zA)) +
                (B.C2 * (B.C2 * uA) + B.C2 * (B.C3 * zA)) =
                B.C1 * (B.C3 * zA) + B.C2 * ((B.C1 * uA + B.C2 * uA) + B.C3 * zA) := by
              have hC1C2 : B.C1 * (B.C2 * uA) = B.C2 * (B.C1 * uA) := by
                rw [← mul_assoc, ← mul_assoc, mul_comm B.C1 B.C2]
              rw [hC1C2, mul_add B.C2 (B.C1 * uA + B.C2 * uA) (B.C3 * zA), mul_add B.C2 (B.C1 * uA) (B.C2 * uA)]
              rw [add_comm (B.C2 * (B.C1 * uA)) (B.C1 * (B.C3 * zA))]
              rw [add_assoc (B.C1 * (B.C3 * zA)) (B.C2 * (B.C1 * uA)) _]
              rw [← add_assoc (B.C2 * (B.C1 * uA)) (B.C2 * (B.C2 * uA)) (B.C2 * (B.C3 * zA))]
            rw [hRearr]
      _ = B.C1 * (B.C3 * zA) - B.C1 * (B.C3 * wB) := by
            rw [add_comm (B.C2 * ((B.C1 * uA + B.C2 * uA) + B.C3 * zA)) (B.C1 * (B.C3 * wB))]
            rw [sub_eq_add_neg, neg_add, add_add_add_comm, add_neg_cancel, add_zero, ← sub_eq_add_neg]
      _ = (B.C1 * B.C3) * (zA - wB) := by
            rw [← mul_assoc, ← mul_assoc, ← mul_sub]
  dsimp only [m138_share12Pos, m138_share23Pos]
  exact ⟨hComp1, hComp2, hComp3⟩

private theorem m138_unsigned_braid_two_step_recurrence {F : Type u} [OrderedField F]
    (B : m138_Cap3Bank F) (s : m138_Cap3State F)
    (hC1 : (0 : F) < B.C1) (hC2 : (0 : F) < B.C2) (hC3 : (0 : F) < B.C3)
    (k : Nat) :
    (m138_unsignedSchedA B (Nat.succ (Nat.succ k)) s).v1 -
      (m138_unsignedSchedB B (Nat.succ (Nat.succ k)) s).v1 =
      m138_kappa123 B * ((m138_unsignedSchedA B k s).v1 - (m138_unsignedSchedB B k s).v1) ∧
    (m138_unsignedSchedA B (Nat.succ (Nat.succ k)) s).v2 -
      (m138_unsignedSchedB B (Nat.succ (Nat.succ k)) s).v2 =
      m138_kappa123 B * ((m138_unsignedSchedA B k s).v2 - (m138_unsignedSchedB B k s).v2) ∧
    (m138_unsignedSchedA B (Nat.succ (Nat.succ k)) s).v3 -
      (m138_unsignedSchedB B (Nat.succ (Nat.succ k)) s).v3 =
      m138_kappa123 B * ((m138_unsignedSchedA B k s).v3 - (m138_unsignedSchedB B k s).v3) := by
  have h12ne : B.C1 + B.C2 ≠ 0 := ne_of_gt (add_pos hC1 hC2)
  have h23ne : B.C2 + B.C3 ≠ 0 := ne_of_gt (add_pos hC2 hC3)
  have hInv := m138_unsigned_sched_invariants B s hC1 hC2 hC3 k
  have hQeq : m138_cap3UnsignedQ B (m138_unsignedSchedA B k s) =
      m138_cap3UnsignedQ B (m138_unsignedSchedB B k s) := by
    rw [hInv.1, hInv.2.1]
  have hShape := hInv.2.2
  dsimp only [m138_unsignedSchedA, m138_unsignedSchedB, m138_isEvenStep]
  cases hk : m138_isEvenStep k with
  | true =>
      rw [hk] at hShape
      dsimp only at hShape ⊢
      have hAeq : m138_unsignedSchedA B k s =
          { v1 := (m138_unsignedSchedA B k s).v1,
            v2 := (m138_unsignedSchedA B k s).v1,
            v3 := (m138_unsignedSchedA B k s).v3 } := by
        cases hA : m138_unsignedSchedA B k s with
        | mk a1 a2 a3 =>
            rw [hA] at hShape
            dsimp only at hShape ⊢
            rw [hShape.1]
      have hBeq : m138_unsignedSchedB B k s =
          { v1 := (m138_unsignedSchedB B k s).v1,
            v2 := (m138_unsignedSchedB B k s).v2,
            v3 := (m138_unsignedSchedB B k s).v2 } := by
        cases hB : m138_unsignedSchedB B k s with
        | mk b1 b2 b3 =>
            rw [hB] at hShape
            dsimp only at hShape ⊢
            rw [hShape.2]
      have hQsub : m138_cap3UnsignedQ B
          { v1 := (m138_unsignedSchedA B k s).v1,
            v2 := (m138_unsignedSchedA B k s).v1,
            v3 := (m138_unsignedSchedA B k s).v3 } =
          m138_cap3UnsignedQ B
          { v1 := (m138_unsignedSchedB B k s).v1,
            v2 := (m138_unsignedSchedB B k s).v2,
            v3 := (m138_unsignedSchedB B k s).v2 } := by
        rw [← hAeq, ← hBeq, hQeq]
      have hRes := m138_unsigned_two_step_pair_contraction B
        (m138_unsignedSchedA B k s).v1 (m138_unsignedSchedA B k s).v3
        (m138_unsignedSchedB B k s).v1 (m138_unsignedSchedB B k s).v2 h12ne h23ne hQsub
      rw [← hAeq, ← hBeq] at hRes
      have hR1 := hRes.1
      have hR2 := hRes.2.1
      have hR3 := hRes.2.2
      rw [hShape.1] at hR2
      rw [hShape.2] at hR3
      exact ⟨hR1, hR2, hR3⟩
  | false =>
      rw [hk] at hShape
      dsimp only at hShape ⊢
      have hAeq : m138_unsignedSchedA B k s =
          { v1 := (m138_unsignedSchedA B k s).v1,
            v2 := (m138_unsignedSchedA B k s).v2,
            v3 := (m138_unsignedSchedA B k s).v2 } := by
        cases hA : m138_unsignedSchedA B k s with
        | mk a1 a2 a3 =>
            rw [hA] at hShape
            dsimp only at hShape ⊢
            rw [hShape.1]
      have hBeq : m138_unsignedSchedB B k s =
          { v1 := (m138_unsignedSchedB B k s).v1,
            v2 := (m138_unsignedSchedB B k s).v1,
            v3 := (m138_unsignedSchedB B k s).v3 } := by
        cases hB : m138_unsignedSchedB B k s with
        | mk b1 b2 b3 =>
            rw [hB] at hShape
            dsimp only at hShape ⊢
            rw [hShape.2]
      have hQsub : m138_cap3UnsignedQ B
          { v1 := (m138_unsignedSchedB B k s).v1,
            v2 := (m138_unsignedSchedB B k s).v1,
            v3 := (m138_unsignedSchedB B k s).v3 } =
          m138_cap3UnsignedQ B
          { v1 := (m138_unsignedSchedA B k s).v1,
            v2 := (m138_unsignedSchedA B k s).v2,
            v3 := (m138_unsignedSchedA B k s).v2 } := by
        rw [← hBeq, ← hAeq, hQeq]
      have hRes := m138_unsigned_two_step_pair_contraction B
        (m138_unsignedSchedB B k s).v1 (m138_unsignedSchedB B k s).v3
        (m138_unsignedSchedA B k s).v1 (m138_unsignedSchedA B k s).v2 h12ne h23ne hQsub
      rw [← hBeq, ← hAeq] at hRes
      have hNegFlip : ∀ (X Y K U V : F), Y - X = K * (V - U) → X - Y = K * (U - V) := by
        intro X Y K U V h
        calc
          X - Y = -(Y - X) := by rw [neg_sub]
          _ = -(K * (V - U)) := by rw [h]
          _ = K * (-(V - U)) := by rw [← mul_neg]
          _ = K * (U - V) := by rw [neg_sub]
      have hR1 := hNegFlip _ _ _ _ _ hRes.1
      have hR2 := hNegFlip _ _ _ _ _ hRes.2.1
      have hR3 := hNegFlip _ _ _ _ _ hRes.2.2
      rw [hShape.2] at hR2
      rw [hShape.1] at hR3
      exact ⟨hR1, hR2, hR3⟩

private theorem m138_mixed_sched_gauge_conjugacy {F : Type u} [OrderedField F]
    (B : m138_Cap3Bank F) (s : m138_Cap3State F) :
    ∀ (k : Nat),
      m138_gaugeFlip3 (m138_mixedSchedA B k s) =
        m138_unsignedSchedA B k (m138_gaugeFlip3 s) ∧
      m138_gaugeFlip3 (m138_mixedSchedB B k s) =
        m138_unsignedSchedB B k (m138_gaugeFlip3 s)
  | 0 => by
      dsimp only [m138_mixedSchedA, m138_mixedSchedB, m138_unsignedSchedA, m138_unsignedSchedB]
      have hG := m138_harary_gauge_intertwiner_isometry B s
      exact ⟨hG.2.2.2.2.2.2.1, hG.2.2.2.2.2.2.2⟩
  | Nat.succ k => by
      have ih := m138_mixed_sched_gauge_conjugacy B s k
      dsimp only [m138_mixedSchedA, m138_mixedSchedB, m138_unsignedSchedA, m138_unsignedSchedB]
      cases m138_isEvenStep k with
      | true =>
          dsimp only
          have hGA := (m138_harary_gauge_intertwiner_isometry B (m138_mixedSchedA B k s)).2.2.2.2.2.2.2
          have hGB := (m138_harary_gauge_intertwiner_isometry B (m138_mixedSchedB B k s)).2.2.2.2.2.2.1
          rw [ih.1] at hGA
          rw [ih.2] at hGB
          exact ⟨hGA, hGB⟩
      | false =>
          dsimp only
          have hGA := (m138_harary_gauge_intertwiner_isometry B (m138_mixedSchedA B k s)).2.2.2.2.2.2.1
          have hGB := (m138_harary_gauge_intertwiner_isometry B (m138_mixedSchedB B k s)).2.2.2.2.2.2.2
          rw [ih.1] at hGA
          rw [ih.2] at hGB
          exact ⟨hGA, hGB⟩

-- ============================================================================
-- THEOREM 7: SIGNED-TREE GAUGE CONSERVATION & ONE-STEP SPECTRAL COLLAPSE
-- ============================================================================
theorem m138_signed_tree_gauge_conservation_and_one_step_spectral_collapse
    {F : Type u} [OrderedField F]
    (B : m138_Cap3Bank F) (s : m138_Cap3State F) (u v3 v1 w : F)
    (hC1 : (0 : F) < B.C1) (hC2 : (0 : F) < B.C2) (hC3 : (0 : F) < B.C3) :
    let Veq := m138_cap3SignedEquilV B s
    let sEq : m138_Cap3State F := { v1 := Veq, v2 := Veq, v3 := -Veq }
    m138_cap3SignedQ B (m138_share12Pos B s) = m138_cap3SignedQ B s ∧
    m138_cap3SignedQ B (m138_share23Neg B s) = m138_cap3SignedQ B s ∧
    m138_share12Pos B sEq = sEq ∧
    m138_share23Neg B sEq = sEq ∧
    m138_cap3TwoSignedFreeE B s =
      (B.C1 * sq (s.v1 - Veq) + B.C2 * sq (s.v2 - Veq)) + B.C3 * sq (s.v3 + Veq) ∧
    m138_cap3TwoSignedFreeE B (m138_share23Neg B { v1 := u, v2 := u, v3 := v3 }) =
      m138_kappa123 B * m138_cap3TwoSignedFreeE B { v1 := u, v2 := u, v3 := v3 } ∧
    m138_cap3TwoSignedFreeE B (m138_share12Pos B { v1 := v1, v2 := w, v3 := -w }) =
      m138_kappa123 B * m138_cap3TwoSignedFreeE B { v1 := v1, v2 := w, v3 := -w } ∧
    (0 : F) < m138_kappa123 B ∧
    m138_kappa123 B < 1 := by
  have h12ne : B.C1 + B.C2 ≠ 0 := ne_of_gt (add_pos hC1 hC2)
  have h23ne : B.C2 + B.C3 ≠ 0 := ne_of_gt (add_pos hC2 hC3)
  have hTotPos : (0 : F) < m138_cap3TotalC B := add_pos (add_pos hC1 hC2) hC3
  have hTotNe : m138_cap3TotalC B ≠ 0 := ne_of_gt hTotPos

  have hG := m138_harary_gauge_intertwiner_isometry B s
  have hUns := m138_unsigned_pairwise_charge_and_heat B (m138_gaugeFlip3 s) h12ne h23ne

  have hQ12 : m138_cap3SignedQ B (m138_share12Pos B s) = m138_cap3SignedQ B s := by
    rw [← (m138_harary_gauge_intertwiner_isometry B (m138_share12Pos B s)).2.2.1]
    rw [hG.2.2.2.2.2.2.1, hUns.1, hG.2.2.1]
  have hQ23 : m138_cap3SignedQ B (m138_share23Neg B s) = m138_cap3SignedQ B s := by
    rw [← (m138_harary_gauge_intertwiner_isometry B (m138_share23Neg B s)).2.2.1]
    rw [hG.2.2.2.2.2.2.2, hUns.2.1, hG.2.2.1]

  let Veq := m138_cap3SignedEquilV B s
  let sEq : m138_Cap3State F := { v1 := Veq, v2 := Veq, v3 := -Veq }
  have hFix12 : m138_share12Pos B sEq = sEq := by
    dsimp only [m138_share12Pos, sEq]
    have hm : (B.C1 * Veq + B.C2 * Veq) / (B.C1 + B.C2) = Veq := by
      rw [← add_mul, mul_comm (B.C1 + B.C2) Veq, mul_div_cancel_right Veq h12ne]
    rw [hm]
  have hFix23 : m138_share23Neg B sEq = sEq := by
    dsimp only [m138_share23Neg, sEq]
    have hm : (B.C2 * Veq - B.C3 * (-Veq)) / (B.C2 + B.C3) = Veq := by
      rw [mul_neg, sub_eq_add_neg, neg_neg, ← add_mul, mul_comm (B.C2 + B.C3) Veq, mul_div_cancel_right Veq h23ne]
    rw [hm]

  have hFreeEqDist : m138_cap3TwoSignedFreeE B s =
      (B.C1 * sq (s.v1 - Veq) + B.C2 * sq (s.v2 - Veq)) + B.C3 * sq (s.v3 + Veq) := by
    have hExpSub : ∀ (x a : F), sq (x - a) = (sq x + sq a) - 2 * a * x := by
      intro x a
      dsimp only [sq]
      rw [sub_mul, mul_sub, mul_sub, mul_comm x a]
      show (x * x - a * x) - (a * x - a * a) = (x * x + a * a) - ((1 + 1) * a) * x
      rw [add_mul (1 : F) 1 a, one_mul, add_mul a a x]
      rw [sub_eq_add_neg (x * x - a * x) (a * x - a * a)]
      rw [sub_eq_add_neg (x * x) (a * x), sub_eq_add_neg (a * x) (a * a)]
      rw [neg_add, neg_neg]
      rw [add_comm (-(a * x)) (a * a), add_add_add_comm, ← neg_add, ← sub_eq_add_neg]
    have hExpAdd : ∀ (x a : F), sq (x + a) = (sq x + sq a) + 2 * a * x := by
      intro x a
      have h := hExpSub x (-a)
      rw [sub_eq_add_neg x (-a), neg_neg, m138_sq_neg] at h
      rw [h, mul_neg, neg_mul, sub_eq_add_neg, neg_neg]
    have hQuad : (B.C1 * sq (s.v1 - Veq) + B.C2 * sq (s.v2 - Veq)) + B.C3 * sq (s.v3 + Veq) =
        (m138_cap3TwoE B s + m138_cap3TotalC B * sq Veq) - 2 * Veq * m138_cap3SignedQ B s := by
      rw [hExpSub s.v1 Veq, hExpSub s.v2 Veq, hExpAdd s.v3 Veq]
      rw [mul_sub, mul_sub, mul_add B.C3 (sq s.v3 + sq Veq) _]
      rw [mul_add B.C1 (sq s.v1) (sq Veq), mul_add B.C2 (sq s.v2) (sq Veq), mul_add B.C3 (sq s.v3) (sq Veq)]
      have hSubAdd12 : (B.C1 * sq s.v1 + B.C1 * sq Veq - B.C1 * (2 * Veq * s.v1)) +
          (B.C2 * sq s.v2 + B.C2 * sq Veq - B.C2 * (2 * Veq * s.v2)) =
          ((B.C1 * sq s.v1 + B.C2 * sq s.v2) + (B.C1 + B.C2) * sq Veq) -
            (B.C1 * (2 * Veq * s.v1) + B.C2 * (2 * Veq * s.v2)) := by
        rw [sub_add_sub_comm, add_add_add_comm (B.C1 * sq s.v1) (B.C1 * sq Veq) (B.C2 * sq s.v2) (B.C2 * sq Veq)]
        rw [← add_mul B.C1 B.C2 (sq Veq)]
      rw [hSubAdd12]
      have hAdd3 : (((B.C1 * sq s.v1 + B.C2 * sq s.v2) + (B.C1 + B.C2) * sq Veq) -
          (B.C1 * (2 * Veq * s.v1) + B.C2 * (2 * Veq * s.v2))) +
          ((B.C3 * sq s.v3 + B.C3 * sq Veq) + B.C3 * (2 * Veq * s.v3)) =
          (m138_cap3TwoE B s + m138_cap3TotalC B * sq Veq) -
            ((B.C1 * (2 * Veq * s.v1) + B.C2 * (2 * Veq * s.v2)) - B.C3 * (2 * Veq * s.v3)) := by
        dsimp only [m138_cap3TwoE, m138_cap3TotalC]
        rw [sub_eq_add_neg _ (B.C1 * (2 * Veq * s.v1) + B.C2 * (2 * Veq * s.v2))]
        rw [add_add_add_comm
              ((B.C1 * sq s.v1 + B.C2 * sq s.v2) + (B.C1 + B.C2) * sq Veq)
              (-(B.C1 * (2 * Veq * s.v1) + B.C2 * (2 * Veq * s.v2)))
              (B.C3 * sq s.v3 + B.C3 * sq Veq)
              (B.C3 * (2 * Veq * s.v3))]
        rw [add_add_add_comm (B.C1 * sq s.v1 + B.C2 * sq s.v2) ((B.C1 + B.C2) * sq Veq) (B.C3 * sq s.v3) (B.C3 * sq Veq)]
        rw [← add_mul (B.C1 + B.C2) B.C3 (sq Veq)]
        have hNegFlip : -(B.C1 * (2 * Veq * s.v1) + B.C2 * (2 * Veq * s.v2)) + B.C3 * (2 * Veq * s.v3) =
            -((B.C1 * (2 * Veq * s.v1) + B.C2 * (2 * Veq * s.v2)) - B.C3 * (2 * Veq * s.v3)) := by
          rw [sub_eq_add_neg (B.C1 * (2 * Veq * s.v1) + B.C2 * (2 * Veq * s.v2)) (B.C3 * (2 * Veq * s.v3))]
          rw [neg_add (B.C1 * (2 * Veq * s.v1) + B.C2 * (2 * Veq * s.v2)) _, neg_neg]
        rw [hNegFlip, ← sub_eq_add_neg]
      rw [hAdd3]
      have hLinFactor : (B.C1 * (2 * Veq * s.v1) + B.C2 * (2 * Veq * s.v2)) - B.C3 * (2 * Veq * s.v3) =
          2 * Veq * m138_cap3SignedQ B s := by
        dsimp only [m138_cap3SignedQ]
        have hFactor : ∀ (c x : F), c * (2 * Veq * x) = (2 * Veq) * (c * x) := by
          intro c x
          rw [← mul_assoc c (2 * Veq) x, mul_comm c (2 * Veq), mul_assoc (2 * Veq) c x]
        rw [hFactor B.C1 s.v1, hFactor B.C2 s.v2, hFactor B.C3 s.v3]
        rw [← mul_add (2 * Veq) (B.C1 * s.v1) (B.C2 * s.v2), ← mul_sub (2 * Veq)]
      rw [hLinFactor]
    rw [hQuad]
    dsimp only [m138_cap3TwoSignedFreeE, Veq, m138_cap3SignedEquilV]
    have hCV2 : m138_cap3TotalC B * sq (m138_cap3SignedQ B s / m138_cap3TotalC B) =
        sq (m138_cap3SignedQ B s) / m138_cap3TotalC B := by
      dsimp only [sq]
      rw [← mul_assoc (m138_cap3TotalC B) _ _, mul_div_cancel_left _ hTotNe]
      exact m138_mul_div_assoc (m138_cap3SignedQ B s) (m138_cap3SignedQ B s) (m138_cap3TotalC B)
    have hTwoVQ : 2 * (m138_cap3SignedQ B s / m138_cap3TotalC B) * m138_cap3SignedQ B s =
        sq (m138_cap3SignedQ B s) / m138_cap3TotalC B + sq (m138_cap3SignedQ B s) / m138_cap3TotalC B := by
      show ((1 : F) + 1) * (m138_cap3SignedQ B s / m138_cap3TotalC B) * m138_cap3SignedQ B s = _
      rw [add_mul (1 : F) 1 _, one_mul, add_mul]
      have hHalf : (m138_cap3SignedQ B s / m138_cap3TotalC B) * m138_cap3SignedQ B s =
          sq (m138_cap3SignedQ B s) / m138_cap3TotalC B := by
        dsimp only [sq]
        rw [mul_comm, m138_mul_div_assoc]
      rw [hHalf]
    rw [hCV2, hTwoVQ]
    rw [sub_eq_add_neg (m138_cap3TwoE B s + _) _, neg_add, add_assoc (m138_cap3TwoE B s)]
    rw [← add_assoc (sq (m138_cap3SignedQ B s) / m138_cap3TotalC B), add_neg_cancel, zero_add]
    rw [← sub_eq_add_neg]

  have hCol := m138_unsigned_one_step_collapse B u (-v3) v1 w hC1 hC2 hC3
  have hStep23Neg :
      m138_cap3TwoSignedFreeE B (m138_share23Neg B { v1 := u, v2 := u, v3 := v3 }) =
        m138_kappa123 B * m138_cap3TwoSignedFreeE B { v1 := u, v2 := u, v3 := v3 } := by
    let sA : m138_Cap3State F := { v1 := u, v2 := u, v3 := v3 }
    rw [← (m138_harary_gauge_intertwiner_isometry B (m138_share23Neg B sA)).2.2.2.1]
    rw [(m138_harary_gauge_intertwiner_isometry B sA).2.2.2.2.2.2.2]
    rw [← (m138_harary_gauge_intertwiner_isometry B sA).2.2.2.1]
    exact hCol.1
  have hStep12Pos :
      m138_cap3TwoSignedFreeE B (m138_share12Pos B { v1 := v1, v2 := w, v3 := -w }) =
        m138_kappa123 B * m138_cap3TwoSignedFreeE B { v1 := v1, v2 := w, v3 := -w } := by
    let sB : m138_Cap3State F := { v1 := v1, v2 := w, v3 := -w }
    rw [← (m138_harary_gauge_intertwiner_isometry B (m138_share12Pos B sB)).2.2.2.1]
    rw [(m138_harary_gauge_intertwiner_isometry B sB).2.2.2.2.2.2.1]
    rw [← (m138_harary_gauge_intertwiner_isometry B sB).2.2.2.1]
    have hgB : m138_gaugeFlip3 sB = { v1 := v1, v2 := w, v3 := w } := by
      dsimp only [m138_gaugeFlip3, sB]
      rw [neg_neg]
    rw [hgB]
    exact hCol.2.1

  exact ⟨hQ12, hQ23, hFix12, hFix23, hFreeEqDist, hStep23Neg, hStep12Pos, hCol.2.2.1, hCol.2.2.2⟩

-- ============================================================================
-- THEOREM 8: FRUSTRATED SIGNED TRIANGLE COERCIVITY & TOTAL CHARGE EXTINCTION
-- ============================================================================
theorem m138_frustrated_triangle_total_charge_extinction {F : Type u} [OrderedField F]
    (B : m138_Cap3Bank F) (s : m138_Cap3State F)
    (hC1 : (0 : F) < B.C1) (hC2 : (0 : F) < B.C2) (hC3 : (0 : F) < B.C3) :
    (sq (s.v1 - s.v2) + sq (s.v2 - s.v3)) + sq (s.v3 + s.v1) =
      ((sq s.v1 + sq s.v2) + sq s.v3) + sq ((s.v1 - s.v2) + s.v3) ∧
    ((sq (s.v1 - s.v2) + sq (s.v2 - s.v3)) + sq (s.v3 + s.v1) = 0 ↔
      (s.v1 = 0 ∧ s.v2 = 0 ∧ s.v3 = 0)) ∧
    ((s.v1 = s.v2 ∧ s.v2 = s.v3 ∧ s.v3 = -s.v1) ↔
      (s.v1 = 0 ∧ s.v2 = 0 ∧ s.v3 = 0)) ∧
    ((s.v1 ≠ 0 ∨ s.v2 ≠ 0 ∨ s.v3 ≠ 0) →
      (0 : F) < (m138_twoHeat12Pos B s + m138_twoHeat23Pos B s) + m138_twoHeat31Neg B s) := by
  have hSpectral : (sq (s.v1 - s.v2) + sq (s.v2 - s.v3)) + sq (s.v3 + s.v1) =
      ((sq s.v1 + sq s.v2) + sq s.v3) + sq ((s.v1 - s.v2) + s.v3) := by
    let a := s.v1 - s.v2
    let b := s.v2 - s.v3
    have hv1 : s.v1 = a + (b + s.v3) := by
      dsimp only [a, b]
      rw [← add_assoc, sub_add_sub_cancel, sub_add_cancel]
    have hLHS : (sq a + sq b) + sq (s.v3 + (a + (b + s.v3))) =
        ((sq (a + (b + s.v3)) + sq (b + s.v3)) + sq s.v3) + sq (a + s.v3) := by
      let u := a + s.v3
      have hRe1 : s.v3 + (a + (b + s.v3)) = (u + b) + s.v3 := by
        dsimp only [u]
        rw [add_comm s.v3 (a + (b + s.v3)), ← add_assoc a b s.v3]
        rw [add_comm a b, add_assoc b a s.v3, add_comm b u]
      have hRe2 : a + (b + s.v3) = u + b := by
        dsimp only [u]
        rw [← add_assoc a b s.v3, add_comm a b, add_assoc b a s.v3, add_comm b (a + s.v3)]
      rw [hRe1, hRe2]
      dsimp only [sq]
      have hExp : ∀ (x y : F), (x + y) * (x + y) = (x * x + y * y) + (x * y + x * y) := by
        intro x y
        rw [add_mul, mul_add, mul_add, mul_comm y x]
        rw [add_comm (x * y) (y * y), add_add_add_comm]
      rw [hExp (u + b) s.v3, hExp u b, hExp b s.v3]
      have ha_eq : a = u - s.v3 := by
        dsimp only [u]
        rw [add_sub_cancel]
      have ha2 : a * a = (u * u + s.v3 * s.v3) - (u * s.v3 + u * s.v3) := by
        rw [ha_eq, sub_mul, mul_sub, mul_sub, mul_comm s.v3 u]
        rw [sub_eq_add_neg (u * u - u * s.v3) (u * s.v3 - s.v3 * s.v3)]
        rw [sub_eq_add_neg (u * u) (u * s.v3), sub_eq_add_neg (u * s.v3) (s.v3 * s.v3)]
        rw [neg_add, neg_neg, add_comm (-(u * s.v3)) (s.v3 * s.v3), add_add_add_comm, ← neg_add, ← sub_eq_add_neg]
      rw [ha2]
      have hSplitUBS : (u + b) * s.v3 + (u + b) * s.v3 =
          (u * s.v3 + u * s.v3) + (b * s.v3 + b * s.v3) := by
        rw [add_mul u b s.v3, add_add_add_comm]
      rw [hSplitUBS]
      let UU := u * u
      let BB := b * b
      let VV := s.v3 * s.v3
      let U2V := u * s.v3 + u * s.v3
      let U2B := u * b + u * b
      let B2V := b * s.v3 + b * s.v3
      change (((UU + VV) - U2V) + BB) + ((((UU + BB) + U2B) + VV) + (U2V + B2V)) =
        ((((UU + BB) + U2B) + ((BB + VV) + B2V)) + VV) + UU
      have hCancelU2V : (((UU + VV) - U2V) + BB) + ((((UU + BB) + U2B) + VV) + (U2V + B2V)) =
          ((UU + VV) + BB) + ((((UU + BB) + U2B) + VV) + B2V) := by
        rw [add_comm (((UU + VV) - U2V)) BB]
        rw [add_assoc BB ((UU + VV) - U2V) _]
        rw [← add_assoc (((UU + BB) + U2B) + VV) U2V B2V]
        rw [add_comm (((UU + BB) + U2B) + VV) U2V]
        rw [add_assoc U2V (((UU + BB) + U2B) + VV) B2V]
        rw [← add_assoc ((UU + VV) - U2V) U2V _, sub_add_cancel]
        rw [← add_assoc BB (UU + VV) _, add_comm BB (UU + VV)]
      rw [hCancelU2V]
      calc
        ((UU + VV) + BB) + ((((UU + BB) + U2B) + VV) + B2V)
          = ((((UU + BB) + U2B) + VV) + B2V) + ((BB + VV) + UU) := by
              rw [add_comm ((UU + VV) + BB) _]
              rw [add_comm (UU + VV) BB, add_comm UU VV, ← add_assoc BB VV UU]
        _ = ((((UU + BB) + U2B) + ((BB + VV) + B2V)) + VV) + UU := by
              rw [← add_assoc ((((UU + BB) + U2B) + VV) + B2V) (BB + VV) UU]
              rw [add_assoc (((UU + BB) + U2B) + VV) B2V (BB + VV)]
              rw [add_comm B2V (BB + VV)]
              rw [add_assoc ((UU + BB) + U2B) VV ((BB + VV) + B2V)]
              rw [add_comm VV ((BB + VV) + B2V)]
              rw [← add_assoc ((UU + BB) + U2B) ((BB + VV) + B2V) VV]
    have hSubV2 : b + s.v3 = s.v2 := sub_add_cancel s.v2 s.v3
    have hGoal := hLHS
    rw [← hv1] at hGoal
    rw [hSubV2] at hGoal
    exact hGoal

  have hZeroIff : (sq (s.v1 - s.v2) + sq (s.v2 - s.v3)) + sq (s.v3 + s.v1) = 0 ↔
      (s.v1 = 0 ∧ s.v2 = 0 ∧ s.v3 = 0) := by
    constructor
    · intro hZ
      rw [hSpectral] at hZ
      have hExtra_nn : (0 : F) ≤ sq ((s.v1 - s.v2) + s.v3) := sq_nonneg _
      have hv1_zero : s.v1 = 0 := by
        cases OrderedField.lt_trichotomy s.v1 0 with
        | inl hlt =>
            have hne : s.v1 ≠ 0 := fun h => OrderedField.lt_irrefl 0 (h ▸ hlt)
            have hp1 : (0 : F) < sq s.v1 := sq_pos_of_ne_zero hne
            have hp12 : (0 : F) < sq s.v1 + sq s.v2 := add_pos_of_pos_of_nonneg hp1 (sq_nonneg s.v2)
            have hp123 : (0 : F) < (sq s.v1 + sq s.v2) + sq s.v3 := add_pos_of_pos_of_nonneg hp12 (sq_nonneg s.v3)
            have hpAll : (0 : F) < ((sq s.v1 + sq s.v2) + sq s.v3) + sq ((s.v1 - s.v2) + s.v3) :=
              add_pos_of_pos_of_nonneg hp123 hExtra_nn
            rw [hZ] at hpAll
            exact False.elim (OrderedField.lt_irrefl 0 hpAll)
        | inr hrest =>
            cases hrest with
            | inl heq => exact heq
            | inr hgt =>
                have hp1 : (0 : F) < sq s.v1 := sq_pos_of_ne_zero (ne_of_gt hgt)
                have hp12 : (0 : F) < sq s.v1 + sq s.v2 := add_pos_of_pos_of_nonneg hp1 (sq_nonneg s.v2)
                have hp123 : (0 : F) < (sq s.v1 + sq s.v2) + sq s.v3 := add_pos_of_pos_of_nonneg hp12 (sq_nonneg s.v3)
                have hpAll : (0 : F) < ((sq s.v1 + sq s.v2) + sq s.v3) + sq ((s.v1 - s.v2) + s.v3) :=
                  add_pos_of_pos_of_nonneg hp123 hExtra_nn
                rw [hZ] at hpAll
                exact False.elim (OrderedField.lt_irrefl 0 hpAll)
      have hv2_zero : s.v2 = 0 := by
        cases OrderedField.lt_trichotomy s.v2 0 with
        | inl hlt =>
            have hne : s.v2 ≠ 0 := fun h => OrderedField.lt_irrefl 0 (h ▸ hlt)
            have hp2 : (0 : F) < sq s.v2 := sq_pos_of_ne_zero hne
            have hp12 : (0 : F) < sq s.v1 + sq s.v2 := add_pos_of_nonneg_of_pos (sq_nonneg s.v1) hp2
            have hp123 : (0 : F) < (sq s.v1 + sq s.v2) + sq s.v3 := add_pos_of_pos_of_nonneg hp12 (sq_nonneg s.v3)
            have hpAll : (0 : F) < ((sq s.v1 + sq s.v2) + sq s.v3) + sq ((s.v1 - s.v2) + s.v3) :=
              add_pos_of_pos_of_nonneg hp123 hExtra_nn
            rw [hZ] at hpAll
            exact False.elim (OrderedField.lt_irrefl 0 hpAll)
        | inr hrest =>
            cases hrest with
            | inl heq => exact heq
            | inr hgt =>
                have hp2 : (0 : F) < sq s.v2 := sq_pos_of_ne_zero (ne_of_gt hgt)
                have hp12 : (0 : F) < sq s.v1 + sq s.v2 := add_pos_of_nonneg_of_pos (sq_nonneg s.v1) hp2
                have hp123 : (0 : F) < (sq s.v1 + sq s.v2) + sq s.v3 := add_pos_of_pos_of_nonneg hp12 (sq_nonneg s.v3)
                have hpAll : (0 : F) < ((sq s.v1 + sq s.v2) + sq s.v3) + sq ((s.v1 - s.v2) + s.v3) :=
                  add_pos_of_pos_of_nonneg hp123 hExtra_nn
                rw [hZ] at hpAll
                exact False.elim (OrderedField.lt_irrefl 0 hpAll)
      have hv3_zero : s.v3 = 0 := by
        cases OrderedField.lt_trichotomy s.v3 0 with
        | inl hlt =>
            have hne : s.v3 ≠ 0 := fun h => OrderedField.lt_irrefl 0 (h ▸ hlt)
            have hp3 : (0 : F) < sq s.v3 := sq_pos_of_ne_zero hne
            have hp123 : (0 : F) < (sq s.v1 + sq s.v2) + sq s.v3 :=
              add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg s.v1) (sq_nonneg s.v2)) hp3
            have hpAll : (0 : F) < ((sq s.v1 + sq s.v2) + sq s.v3) + sq ((s.v1 - s.v2) + s.v3) :=
              add_pos_of_pos_of_nonneg hp123 hExtra_nn
            rw [hZ] at hpAll
            exact False.elim (OrderedField.lt_irrefl 0 hpAll)
        | inr hrest =>
            cases hrest with
            | inl heq => exact heq
            | inr hgt =>
                have hp3 : (0 : F) < sq s.v3 := sq_pos_of_ne_zero (ne_of_gt hgt)
                have hp123 : (0 : F) < (sq s.v1 + sq s.v2) + sq s.v3 :=
                  add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg s.v1) (sq_nonneg s.v2)) hp3
                have hpAll : (0 : F) < ((sq s.v1 + sq s.v2) + sq s.v3) + sq ((s.v1 - s.v2) + s.v3) :=
                  add_pos_of_pos_of_nonneg hp123 hExtra_nn
                rw [hZ] at hpAll
                exact False.elim (OrderedField.lt_irrefl 0 hpAll)
      exact ⟨hv1_zero, hv2_zero, hv3_zero⟩
    · intro hAllZ
      rw [hAllZ.1, hAllZ.2.1, hAllZ.2.2, sub_self, add_zero, m138_sq_zero, add_zero, add_zero]

  have hEquilIff : (s.v1 = s.v2 ∧ s.v2 = s.v3 ∧ s.v3 = -s.v1) ↔
      (s.v1 = 0 ∧ s.v2 = 0 ∧ s.v3 = 0) := by
    constructor
    · intro hEq
      have h12 : s.v1 - s.v2 = 0 := sub_eq_zero_iff.mpr hEq.1
      have h23 : s.v2 - s.v3 = 0 := sub_eq_zero_iff.mpr hEq.2.1
      have h31 : s.v3 + s.v1 = 0 := by rw [hEq.2.2, neg_add_cancel]
      apply hZeroIff.mp
      rw [h12, h23, h31, m138_sq_zero, add_zero, add_zero]
    · intro hZ
      rw [hZ.1, hZ.2.1, hZ.2.2, neg_zero]
      exact ⟨rfl, rfl, rfl⟩

  have hHeatPos : (s.v1 ≠ 0 ∨ s.v2 ≠ 0 ∨ s.v3 ≠ 0) →
      (0 : F) < (m138_twoHeat12Pos B s + m138_twoHeat23Pos B s) + m138_twoHeat31Neg B s := by
    intro hNz
    have hH12_nn : (0 : F) ≤ m138_twoHeat12Pos B s := by
      dsimp only [m138_twoHeat12Pos]
      rw [div_eq_mul_inv]
      exact mul_nonneg
        (mul_nonneg (le_of_lt (OrderedField.mul_pos hC1 hC2)) (sq_nonneg _))
        (le_of_lt (inv_pos (add_pos hC1 hC2)))
    have hH23_nn : (0 : F) ≤ m138_twoHeat23Pos B s := by
      dsimp only [m138_twoHeat23Pos]
      rw [div_eq_mul_inv]
      exact mul_nonneg
        (mul_nonneg (le_of_lt (OrderedField.mul_pos hC2 hC3)) (sq_nonneg _))
        (le_of_lt (inv_pos (add_pos hC2 hC3)))
    have hH31_nn : (0 : F) ≤ m138_twoHeat31Neg B s := by
      dsimp only [m138_twoHeat31Neg]
      rw [div_eq_mul_inv]
      exact mul_nonneg
        (mul_nonneg (le_of_lt (OrderedField.mul_pos hC3 hC1)) (sq_nonneg _))
        (le_of_lt (inv_pos (add_pos hC3 hC1)))
    cases OrderedField.lt_trichotomy (s.v1 - s.v2) 0 with
    | inl hlt12 =>
        have hne12 : s.v1 - s.v2 ≠ 0 := fun h => OrderedField.lt_irrefl 0 (h ▸ hlt12)
        have hp12 : (0 : F) < m138_twoHeat12Pos B s :=
          div_pos (OrderedField.mul_pos (OrderedField.mul_pos hC1 hC2) (sq_pos_of_ne_zero hne12)) (add_pos hC1 hC2)
        exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hp12 hH23_nn) hH31_nn
    | inr hrest12 =>
        cases hrest12 with
        | inr hgt12 =>
            have hp12 : (0 : F) < m138_twoHeat12Pos B s :=
              div_pos (OrderedField.mul_pos (OrderedField.mul_pos hC1 hC2) (sq_pos_of_ne_zero (ne_of_gt hgt12))) (add_pos hC1 hC2)
            exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hp12 hH23_nn) hH31_nn
        | inl heq12 =>
            cases OrderedField.lt_trichotomy (s.v2 - s.v3) 0 with
            | inl hlt23 =>
                have hne23 : s.v2 - s.v3 ≠ 0 := fun h => OrderedField.lt_irrefl 0 (h ▸ hlt23)
                have hp23 : (0 : F) < m138_twoHeat23Pos B s :=
                  div_pos (OrderedField.mul_pos (OrderedField.mul_pos hC2 hC3) (sq_pos_of_ne_zero hne23)) (add_pos hC2 hC3)
                exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos hH12_nn hp23) hH31_nn
            | inr hrest23 =>
                cases hrest23 with
                | inr hgt23 =>
                    have hp23 : (0 : F) < m138_twoHeat23Pos B s :=
                      div_pos (OrderedField.mul_pos (OrderedField.mul_pos hC2 hC3) (sq_pos_of_ne_zero (ne_of_gt hgt23))) (add_pos hC2 hC3)
                    exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos hH12_nn hp23) hH31_nn
                | inl heq23 =>
                    have hne31 : s.v3 + s.v1 ≠ 0 := by
                      intro heq31
                      have hSumZ : (sq (s.v1 - s.v2) + sq (s.v2 - s.v3)) + sq (s.v3 + s.v1) = 0 := by
                        rw [heq12, heq23, heq31, m138_sq_zero, add_zero, add_zero]
                      have hAllZ := hZeroIff.mp hSumZ
                      cases hNz with
                      | inl h1 => exact h1 hAllZ.1
                      | inr h23z =>
                          cases h23z with
                          | inl h2 => exact h2 hAllZ.2.1
                          | inr h3 => exact h3 hAllZ.2.2
                    have hp31 : (0 : F) < m138_twoHeat31Neg B s :=
                      div_pos (OrderedField.mul_pos (OrderedField.mul_pos hC3 hC1) (sq_pos_of_ne_zero hne31)) (add_pos hC3 hC1)
                    exact add_pos_of_nonneg_of_pos (add_nonneg hH12_nn hH23_nn) hp31

  exact ⟨hSpectral, hZeroIff, hEquilIff, hHeatPos⟩

private theorem m138_frustrated_triangle_one_cycle_bound {F : Type u} [OrderedField F]
    {C : F} (hC : (0 : F) < C) (s : m138_Cap3State F) :
    let B : m138_Cap3Bank F := { C1 := C, C2 := C, C3 := C }
    2 * m138_cap3TwoE B (m138_frustTriangleStep B s) ≤ m138_cap3TwoE B s := by
  let B : m138_Cap3Bank F := { C1 := C, C2 := C, C3 := C }
  have hCCpos : (0 : F) < C + C := add_pos hC hC
  have hCCne : C + C ≠ 0 := ne_of_gt hCCpos
  have hCne : C ≠ 0 := ne_of_gt hC
  have hHalfEq : ∀ (x y : F), (C * x + C * y) / (C + C) = (x + y) / 2 := by
    intro x y
    apply (eq_div_iff_mul_eq two_ne_zero).mpr
    apply eq_of_mul_right_cancel hCne
    have hC2 : C + C = 2 * C := by
      show C + C = (1 + 1) * C
      rw [add_mul, one_mul]
    rw [hC2]
    calc
      (2 * ((C * x + C * y) / (2 * C))) * C
        = (2 * C) * ((C * x + C * y) / (2 * C)) := by
            rw [mul_comm (2 * _) C, ← mul_assoc C 2 _, mul_comm C 2]
      _ = C * x + C * y := mul_div_cancel_left _ (by rw [← hC2]; exact hCCne)
      _ = (x + y) * C := by rw [← mul_add, mul_comm]
  have hHalfDiff : ∀ (x y : F), (C * x - C * y) / (C + C) = (x - y) / 2 := by
    intro x y
    have h := hHalfEq x (-y)
    rw [mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at h
    exact h
  let s1 := m138_share12Pos B s
  let s2 := m138_share23Pos B s1
  let s3 := m138_share31Neg B s2
  let S := s.v1 + s.v2
  let D := s.v1 - s.v2
  have hs1_v1 : s1.v1 = S / 2 := hHalfEq s.v1 s.v2
  have hs1_v2 : s1.v2 = S / 2 := hHalfEq s.v1 s.v2
  have hs2_v1 : s2.v1 = S / 2 := hs1_v1
  have hs1_v3 : s1.v3 = s.v3 := rfl
  have hs2_v2 : s2.v2 = (S + 2 * s.v3) / 4 := by
    dsimp only [s2, m138_share23Pos, B]
    rw [hHalfEq s1.v2 s1.v3, hs1_v2, hs1_v3]
    apply (eq_div_iff_mul_eq four_ne_zero).mpr
    have h4eq : (4 : F) = 2 * 2 := by
      show ((1 : F) + 1) + (1 + 1) = (1 + 1) * (1 + 1)
      rw [add_mul, one_mul]
    rw [h4eq, mul_assoc (2 : F) 2 _, mul_div_cancel_left _ two_ne_zero]
    rw [mul_add, mul_div_cancel_left S two_ne_zero]
  have hs2_v3 : s2.v3 = (S + 2 * s.v3) / 4 := hs2_v2
  have h4x2_pos : (0 : F) < 4 * 2 := OrderedField.mul_pos four_pos two_pos
  have h4x2_ne : (4 : F) * 2 ≠ 0 := ne_of_gt h4x2_pos
  have hs3_v3_clean : s3.v3 = (2 * s.v3 - S) / (4 * 2) := by
    dsimp only [s3, m138_share31Neg, B]
    rw [hHalfDiff s2.v3 s2.v1, hs2_v3, hs2_v1]
    apply (eq_div_iff_mul_eq h4x2_ne).mpr
    rw [mul_assoc (4 : F) 2 _, mul_div_cancel_left _ two_ne_zero]
    rw [mul_sub, mul_div_cancel_left _ four_ne_zero]
    have h4S2 : (4 : F) * (S / 2) = S + S := by
      have h4eq : (4 : F) = 2 * 2 := by
        show ((1 : F) + 1) + (1 + 1) = (1 + 1) * (1 + 1)
        rw [add_mul, one_mul]
      rw [h4eq, mul_assoc (2 : F) 2 (S / 2), mul_div_cancel_left S two_ne_zero]
      show ((1 : F) + 1) * S = S + S
      rw [add_mul, one_mul]
    rw [h4S2]
    rw [sub_eq_add_neg (S + 2 * s.v3) (S + S), neg_add, add_add_add_comm]
    rw [add_neg_cancel, zero_add, ← sub_eq_add_neg]
  have hs3_v1_clean : s3.v1 = -((2 * s.v3 - S) / (4 * 2)) := by
    have hNeg31 : s3.v1 = -s3.v3 := rfl
    rw [hNeg31, hs3_v3_clean]
  have hs3_v2_clean : s3.v2 = (S + 2 * s.v3) / 4 := hs2_v2
  have h16pos : (0 : F) < 4 * 4 := OrderedField.mul_pos four_pos four_pos
  apply hyst_sub_nonneg_iff.mp
  have hDiffE : m138_cap3TwoE B s - 2 * m138_cap3TwoE B s3 =
      C * ((sq s.v1 + sq s.v2 + sq s.v3) -
        2 * ((sq s3.v1 + sq s3.v2) + sq s3.v3)) := by
    dsimp only [m138_cap3TwoE, B]
    rw [← mul_add C (sq s.v1) (sq s.v2), ← mul_add C (sq s.v1 + sq s.v2) (sq s.v3)]
    rw [← mul_add C (sq s3.v1) (sq s3.v2), ← mul_add C (sq s3.v1 + sq s3.v2) (sq s3.v3)]
    rw [← mul_assoc 2 C _, mul_comm 2 C, mul_assoc C 2 _, ← mul_sub]
  change (0 : F) ≤ m138_cap3TwoE B s - 2 * m138_cap3TwoE B s3
  rw [hDiffE]
  apply mul_nonneg (le_of_lt hC)
  have hScaled : (4 * 4) * ((sq s.v1 + sq s.v2 + sq s.v3) -
      2 * ((sq s3.v1 + sq s3.v2) + sq s3.v3)) =
      ((4 * 2) * sq D + 4 * sq S) + sq (S - 2 * s.v3) := by
    rw [hs3_v1_clean, hs3_v2_clean, hs3_v3_clean, m138_sq_neg]
    have hTwoSq3 : (sq ((2 * s.v3 - S) / (4 * 2)) + sq ((S + 2 * s.v3) / 4)) +
        sq ((2 * s.v3 - S) / (4 * 2)) =
        (sq ((2 * s.v3 - S) / (4 * 2)) + sq ((2 * s.v3 - S) / (4 * 2))) +
          sq ((S + 2 * s.v3) / 4) := by
      rw [add_comm (sq ((2 * s.v3 - S) / (4 * 2))) (sq ((S + 2 * s.v3) / 4)), add_assoc]
      rw [add_comm (sq ((S + 2 * s.v3) / 4)) _]
    rw [hTwoSq3]
    have hTermA : (4 * 4) * (2 * (sq ((2 * s.v3 - S) / (4 * 2)) + sq ((2 * s.v3 - S) / (4 * 2)))) =
        sq (S - 2 * s.v3) := by
      have hFlipSq : sq (2 * s.v3 - S) = sq (S - 2 * s.v3) := by
        rw [← neg_sub S (2 * s.v3), m138_sq_neg]
      have hDouble : sq ((2 * s.v3 - S) / (4 * 2)) + sq ((2 * s.v3 - S) / (4 * 2)) =
          2 * sq ((2 * s.v3 - S) / (4 * 2)) := by
        show _ = ((1 : F) + 1) * _
        rw [add_mul, one_mul]
      rw [hDouble, m138_sq_div _ h4x2_ne, hFlipSq]
      have h64 : sq ((4 : F) * 2) = (4 * 4) * (2 * 2) := by
        dsimp only [sq]
        rw [mul_mul_mul_comm]
      rw [h64, ← mul_assoc 2 2 _, ← mul_assoc (4 * 4) (2 * 2) _]
      exact mul_div_cancel_left _ (mul_ne_zero (ne_of_gt h16pos) (mul_ne_zero two_ne_zero two_ne_zero))
    have hTermB : ((4 : F) * 4) * (2 * sq ((S + 2 * s.v3) / 4)) = 2 * sq (S + 2 * s.v3) := by
      rw [m138_sq_div _ four_ne_zero]
      dsimp only [sq]
      rw [mul_comm (2 : F) _, ← mul_assoc ((4 : F) * 4) _ 2, mul_div_cancel_left _ (ne_of_gt h16pos), mul_comm]
    rw [mul_sub ((4 : F) * 4), mul_add (2 : F) _ (sq ((S + 2 * s.v3) / 4)),
        mul_add ((4 : F) * 4) (2 * _) (2 * _), hTermA, hTermB]
    have hPara : (2 : F) * (sq s.v1 + sq s.v2) = sq D + sq S := by
      dsimp only [D, S]
      have hL1 := m138_lagrange_two_squares (1 : F) 1 s.v1 s.v2
      rw [one_mul, one_mul, one_mul, one_mul, one_mul, one_mul] at hL1
      show ((1 : F) + 1) * (sq s.v1 + sq s.v2) = _
      rw [hL1, add_comm]
    have h16v12 : (4 * 4) * (sq s.v1 + sq s.v2 + sq s.v3) =
        ((4 * 2) * sq D + (4 * 2) * sq S) + (4 * 4) * sq s.v3 := by
      rw [mul_add (4 * 4) (sq s.v1 + sq s.v2) (sq s.v3)]
      have h16eq8x2 : (4 : F) * 4 = (4 * 2) * 2 := by
        have h4eq2x2 : (4 : F) = 2 * 2 := by
          show ((1 : F) + 1) + (1 + 1) = (1 + 1) * (1 + 1)
          rw [add_mul, one_mul]
        rw [h4eq2x2, mul_assoc (2 * 2) 2 2]
      rw [h16eq8x2, mul_assoc (4 * 2) 2 (sq s.v1 + sq s.v2), hPara, mul_add (4 * 2)]
    rw [h16v12]
    have hPara2 : 4 * sq S + (4 * 4) * sq s.v3 =
        (sq (S - 2 * s.v3) + sq (S - 2 * s.v3)) + 2 * sq (S + 2 * s.v3) := by
      have hL2 := m138_lagrange_two_squares (1 : F) 1 S (2 * s.v3)
      rw [one_mul, one_mul, one_mul, one_mul, one_mul, one_mul] at hL2
      change (2 : F) * (sq S + sq (2 * s.v3)) = sq (S + 2 * s.v3) + sq (S - 2 * s.v3) at hL2
      have hMult2 : 2 * ((2 : F) * (sq S + sq (2 * s.v3))) =
          2 * (sq (S + 2 * s.v3) + sq (S - 2 * s.v3)) := by rw [hL2]
      have h4eq : (2 : F) * 2 = 4 := by
        show ((1 : F) + 1) * (1 + 1) = (1 + 1) + (1 + 1)
        rw [add_mul, one_mul]
      have hSq2v : sq (2 * s.v3) = 4 * sq s.v3 := by
        dsimp only [sq]
        rw [mul_mul_mul_comm, h4eq]
      rw [← mul_assoc 2 2 _, h4eq, mul_add 4 (sq S) _, hSq2v, ← mul_assoc 4 4 (sq s.v3)] at hMult2
      rw [mul_add 2 (sq (S + 2 * s.v3)) (sq (S - 2 * s.v3)), add_comm (2 * sq (S + 2 * s.v3))] at hMult2
      have hTwoX : 2 * sq (S - 2 * s.v3) = sq (S - 2 * s.v3) + sq (S - 2 * s.v3) := by
        show ((1 : F) + 1) * _ = _
        rw [add_mul, one_mul]
      rw [hTwoX] at hMult2
      exact hMult2
    have h8S : (4 * 2) * sq S = 4 * sq S + 4 * sq S := by
      show (4 * (1 + 1)) * sq S = _
      rw [mul_add 4 1 1, mul_one, add_mul]
    rw [h8S]
    calc
      (((4 * 2) * sq D + (4 * sq S + 4 * sq S)) + (4 * 4) * sq s.v3) -
        (sq (S - 2 * s.v3) + 2 * sq (S + 2 * s.v3))
        = (((4 * 2) * sq D + 4 * sq S) + (4 * sq S + (4 * 4) * sq s.v3)) -
          (sq (S - 2 * s.v3) + 2 * sq (S + 2 * s.v3)) := by
            rw [← add_assoc ((4 * 2) * sq D) (4 * sq S) (4 * sq S)]
            rw [add_assoc ((4 * 2) * sq D + 4 * sq S) (4 * sq S) ((4 * 4) * sq s.v3)]
      _ = (((4 * 2) * sq D + 4 * sq S) +
            (sq (S - 2 * s.v3) + (sq (S - 2 * s.v3) + 2 * sq (S + 2 * s.v3)))) -
          (sq (S - 2 * s.v3) + 2 * sq (S + 2 * s.v3)) := by
            rw [hPara2, add_assoc (sq (S - 2 * s.v3)) (sq (S - 2 * s.v3)) _]
      _ = ((4 * 2) * sq D + 4 * sq S) + sq (S - 2 * s.v3) := by
            rw [← add_assoc ((4 * 2) * sq D + 4 * sq S) (sq (S - 2 * s.v3)) _, add_sub_cancel]

  have hRhsNN : (0 : F) ≤ ((4 * 2) * sq D + 4 * sq S) + sq (S - 2 * s.v3) :=
    add_nonneg
      (add_nonneg
        (mul_nonneg (le_of_lt h4x2_pos) (sq_nonneg D))
        (mul_nonneg (le_of_lt four_pos) (sq_nonneg S)))
      (sq_nonneg (S - 2 * s.v3))
  have hInv16 : (0 : F) ≤ inv (4 * 4) := le_of_lt (inv_pos h16pos)
  have hMulInv := m138_mul_le_mul_of_nonneg_left
    (a := 0)
    (b := (4 * 4) * ((sq s.v1 + sq s.v2 + sq s.v3) - 2 * ((sq s3.v1 + sq s3.v2) + sq s3.v3)))
    (c := inv (4 * 4))
    (by rw [hScaled]; exact hRhsNN) hInv16
  rw [mul_zero, ← mul_assoc, inv_mul_cancel (ne_of_gt h16pos), one_mul] at hMulInv
  exact hMulInv

-- ============================================================================
-- THEOREM 9: FRUSTRATED TRIANGLE ROUND-ROBIN GEOMETRIC ENERGY EXTINCTION
-- ============================================================================
theorem m138_frustrated_triangle_geometric_energy_extinction {F : Type u} [OrderedField F]
    {C : F} (hC : (0 : F) < C) (s : m138_Cap3State F) :
    let B : m138_Cap3Bank F := { C1 := C, C2 := C, C3 := C }
    2 * m138_cap3TwoE B (m138_frustTriangleStep B s) ≤ m138_cap3TwoE B s ∧
    ∀ (k : Nat),
      m138_powF 2 k * m138_cap3TwoE B (m138_frustTriangleIter B k s) ≤ m138_cap3TwoE B s := by
  let B : m138_Cap3Bank F := { C1 := C, C2 := C, C3 := C }
  have hOne := m138_frustrated_triangle_one_cycle_bound hC s
  have hAll : ∀ (k : Nat),
      m138_powF 2 k * m138_cap3TwoE B (m138_frustTriangleIter B k s) ≤ m138_cap3TwoE B s := by
    intro k
    induction k with
    | zero =>
        dsimp only [m138_powF, m138_frustTriangleIter]
        rw [one_mul]
        exact le_refl _
    | succ k ih =>
        dsimp only [m138_powF, m138_frustTriangleIter]
        have hStep := m138_frustrated_triangle_one_cycle_bound hC (m138_frustTriangleIter B k s)
        have hPowNN : (0 : F) ≤ m138_powF 2 k := le_of_lt (m138_powF_pos two_pos k)
        have hMul := m138_mul_le_mul_of_nonneg_left hStep hPowNN
        have hCommPow : (2 * m138_powF 2 k) *
            m138_cap3TwoE B (m138_frustTriangleStep B (m138_frustTriangleIter B k s)) =
            m138_powF 2 k *
              (2 * m138_cap3TwoE B (m138_frustTriangleStep B (m138_frustTriangleIter B k s))) := by
          rw [mul_comm 2 (m138_powF 2 k), mul_assoc]
        rw [hCommPow]
        exact hyst_le_trans hMul ih
  exact ⟨hOne, hAll⟩

-- ============================================================================
-- THEOREM 10: ALL-HORIZON MIXED-BRAID GREEDY ENERGY DOMINANCE (ZERO CROSSOVER)
-- ============================================================================
theorem m138_all_horizon_mixed_braid_greedy_dominance {F : Type u} [OrderedField F]
    (B : m138_Cap3Bank F) (s : m138_Cap3State F)
    (hC1 : (0 : F) < B.C1) (hC2 : (0 : F) < B.C2) (hC3 : (0 : F) < B.C3) :
    (∀ (k : Nat),
      m138_cap3TwoE B (m138_mixedSchedA B k s) - m138_cap3TwoE B (m138_mixedSchedB B k s) =
        -(m138_powF (m138_kappa123 B) k * (m138_twoHeat12Pos B s - m138_twoHeat23Neg B s))) ∧
    (m138_twoHeat12Pos B s < m138_twoHeat23Neg B s →
      ∀ (k : Nat),
        m138_cap3TwoE B (m138_mixedSchedB B k s) < m138_cap3TwoE B (m138_mixedSchedA B k s) ∧
        (m138_cap3TwoE B s - m138_cap3TwoE B (m138_mixedSchedA B k s)) <
          (m138_cap3TwoE B s - m138_cap3TwoE B (m138_mixedSchedB B k s))) := by
  have hComm : ∀ (k : Nat),
      m138_cap3TwoE B (m138_mixedSchedA B k s) - m138_cap3TwoE B (m138_mixedSchedB B k s) =
        -(m138_powF (m138_kappa123 B) k * (m138_twoHeat12Pos B s - m138_twoHeat23Neg B s)) := by
    intro k
    have hConj := m138_mixed_sched_gauge_conjugacy B s k
    have hEA := (m138_harary_gauge_intertwiner_isometry B (m138_mixedSchedA B k s)).2.1
    have hEB := (m138_harary_gauge_intertwiner_isometry B (m138_mixedSchedB B k s)).2.1
    have hGs := m138_harary_gauge_intertwiner_isometry B s
    rw [← hEA, ← hEB, hConj.1, hConj.2]
    rw [m138_unsigned_energy_commutator B (m138_gaugeFlip3 s) hC1 hC2 hC3 k]
    rw [hGs.2.2.2.2.1, hGs.2.2.2.2.2.1]
  have hDom : m138_twoHeat12Pos B s < m138_twoHeat23Neg B s →
      ∀ (k : Nat),
        m138_cap3TwoE B (m138_mixedSchedB B k s) < m138_cap3TwoE B (m138_mixedSchedA B k s) ∧
        (m138_cap3TwoE B s - m138_cap3TwoE B (m138_mixedSchedA B k s)) <
          (m138_cap3TwoE B s - m138_cap3TwoE B (m138_mixedSchedB B k s)) := by
    intro hGreedy k
    have hKapPos := (m138_unsigned_one_step_collapse B 0 0 0 0 hC1 hC2 hC3).2.2.1
    have hPowPos : (0 : F) < m138_powF (m138_kappa123 B) k := m138_powF_pos hKapPos k
    have hHeatDiffPos : (0 : F) < m138_twoHeat23Neg B s - m138_twoHeat12Pos B s :=
      sub_pos_of_lt hGreedy
    have hRhs : -(m138_powF (m138_kappa123 B) k * (m138_twoHeat12Pos B s - m138_twoHeat23Neg B s)) =
        m138_powF (m138_kappa123 B) k * (m138_twoHeat23Neg B s - m138_twoHeat12Pos B s) := by
      rw [← mul_neg, neg_sub]
    have hEDiffPos : (0 : F) <
        m138_cap3TwoE B (m138_mixedSchedA B k s) - m138_cap3TwoE B (m138_mixedSchedB B k s) := by
      rw [hComm k, hRhs]
      exact OrderedField.mul_pos hPowPos hHeatDiffPos
    have hELt : m138_cap3TwoE B (m138_mixedSchedB B k s) <
        m138_cap3TwoE B (m138_mixedSchedA B k s) :=
      lt_of_sub_pos hEDiffPos
    have hLossDiff :
        (m138_cap3TwoE B s - m138_cap3TwoE B (m138_mixedSchedB B k s)) -
          (m138_cap3TwoE B s - m138_cap3TwoE B (m138_mixedSchedA B k s)) =
          m138_cap3TwoE B (m138_mixedSchedA B k s) - m138_cap3TwoE B (m138_mixedSchedB B k s) := by
      rw [sub_eq_add_neg (m138_cap3TwoE B s - m138_cap3TwoE B (m138_mixedSchedB B k s)) _]
      rw [sub_eq_add_neg (m138_cap3TwoE B s) (m138_cap3TwoE B (m138_mixedSchedB B k s))]
      rw [sub_eq_add_neg (m138_cap3TwoE B s) (m138_cap3TwoE B (m138_mixedSchedA B k s))]
      rw [neg_add, neg_neg, add_add_add_comm, add_neg_cancel, zero_add]
      rw [add_comm, ← sub_eq_add_neg]
    have hLossLt :
        (m138_cap3TwoE B s - m138_cap3TwoE B (m138_mixedSchedA B k s)) <
          (m138_cap3TwoE B s - m138_cap3TwoE B (m138_mixedSchedB B k s)) := by
      apply lt_of_sub_pos
      rw [hLossDiff]
      exact hEDiffPos
    exact ⟨hELt, hLossLt⟩
  exact ⟨hComm, hDom⟩

-- ============================================================================
-- THEOREM 11: MIXED ARTIN BRAID TWO-STEP VOLTAGE ANOMALY & ISO-HEAT CONE
-- ============================================================================
theorem m138_mixed_artin_braid_anomaly {F : Type u} [OrderedField F]
    (B : m138_Cap3Bank F) (s : m138_Cap3State F)
    (hC1 : (0 : F) < B.C1) (hC2 : (0 : F) < B.C2) (hC3 : (0 : F) < B.C3) :
    (∀ (k : Nat),
      (m138_mixedSchedA B (Nat.succ (Nat.succ k)) s).v1 -
        (m138_mixedSchedB B (Nat.succ (Nat.succ k)) s).v1 =
        m138_kappa123 B * ((m138_mixedSchedA B k s).v1 - (m138_mixedSchedB B k s).v1) ∧
      (m138_mixedSchedA B (Nat.succ (Nat.succ k)) s).v2 -
        (m138_mixedSchedB B (Nat.succ (Nat.succ k)) s).v2 =
        m138_kappa123 B * ((m138_mixedSchedA B k s).v2 - (m138_mixedSchedB B k s).v2) ∧
      (m138_mixedSchedA B (Nat.succ (Nat.succ k)) s).v3 -
        (m138_mixedSchedB B (Nat.succ (Nat.succ k)) s).v3 =
        m138_kappa123 B * ((m138_mixedSchedA B k s).v3 - (m138_mixedSchedB B k s).v3)) ∧
    (m138_cap3TwoE B (m138_share12Pos B (m138_share23Neg B (m138_share12Pos B s))) =
      m138_cap3TwoE B (m138_share23Neg B (m138_share12Pos B (m138_share23Neg B s))) ↔
      m138_twoHeat12Pos B s = m138_twoHeat23Neg B s) := by
  have hRec : ∀ (k : Nat),
      (m138_mixedSchedA B (Nat.succ (Nat.succ k)) s).v1 -
        (m138_mixedSchedB B (Nat.succ (Nat.succ k)) s).v1 =
        m138_kappa123 B * ((m138_mixedSchedA B k s).v1 - (m138_mixedSchedB B k s).v1) ∧
      (m138_mixedSchedA B (Nat.succ (Nat.succ k)) s).v2 -
        (m138_mixedSchedB B (Nat.succ (Nat.succ k)) s).v2 =
        m138_kappa123 B * ((m138_mixedSchedA B k s).v2 - (m138_mixedSchedB B k s).v2) ∧
      (m138_mixedSchedA B (Nat.succ (Nat.succ k)) s).v3 -
        (m138_mixedSchedB B (Nat.succ (Nat.succ k)) s).v3 =
        m138_kappa123 B * ((m138_mixedSchedA B k s).v3 - (m138_mixedSchedB B k s).v3) := by
    intro k
    have hUns := m138_unsigned_braid_two_step_recurrence B (m138_gaugeFlip3 s) hC1 hC2 hC3 k
    have hConj0 := m138_mixed_sched_gauge_conjugacy B s k
    have hConj2 := m138_mixed_sched_gauge_conjugacy B s (Nat.succ (Nat.succ k))
    have hCoord : ∀ (x : m138_Cap3State F),
        x.v1 = (m138_gaugeFlip3 x).v1 ∧
        x.v2 = (m138_gaugeFlip3 x).v2 ∧
        x.v3 = -((m138_gaugeFlip3 x).v3) := by
      intro x
      dsimp only [m138_gaugeFlip3]
      rw [neg_neg]
      exact ⟨rfl, rfl, rfl⟩
    have hcA0 := hCoord (m138_mixedSchedA B k s)
    have hcB0 := hCoord (m138_mixedSchedB B k s)
    have hcA2 := hCoord (m138_mixedSchedA B (Nat.succ (Nat.succ k)) s)
    have hcB2 := hCoord (m138_mixedSchedB B (Nat.succ (Nat.succ k)) s)
    have h1 : (m138_mixedSchedA B (Nat.succ (Nat.succ k)) s).v1 -
        (m138_mixedSchedB B (Nat.succ (Nat.succ k)) s).v1 =
        m138_kappa123 B * ((m138_mixedSchedA B k s).v1 - (m138_mixedSchedB B k s).v1) := by
      rw [hcA2.1, hcB2.1, hcA0.1, hcB0.1, hConj2.1, hConj2.2, hConj0.1, hConj0.2]
      exact hUns.1
    have h2 : (m138_mixedSchedA B (Nat.succ (Nat.succ k)) s).v2 -
        (m138_mixedSchedB B (Nat.succ (Nat.succ k)) s).v2 =
        m138_kappa123 B * ((m138_mixedSchedA B k s).v2 - (m138_mixedSchedB B k s).v2) := by
      rw [hcA2.2.1, hcB2.2.1, hcA0.2.1, hcB0.2.1, hConj2.1, hConj2.2, hConj0.1, hConj0.2]
      exact hUns.2.1
    have h3 : (m138_mixedSchedA B (Nat.succ (Nat.succ k)) s).v3 -
        (m138_mixedSchedB B (Nat.succ (Nat.succ k)) s).v3 =
        m138_kappa123 B * ((m138_mixedSchedA B k s).v3 - (m138_mixedSchedB B k s).v3) := by
      rw [hcA2.2.2, hcB2.2.2, hcA0.2.2, hcB0.2.2, hConj2.1, hConj2.2, hConj0.1, hConj0.2]
      have hNegDiff : ∀ (X Y : F), (-X) - (-Y) = -(X - Y) := by
        intro X Y
        rw [sub_eq_add_neg (-X) (-Y), neg_neg, sub_eq_add_neg X Y, neg_add, neg_neg]
      rw [hNegDiff, hNegDiff, hUns.2.2, mul_neg]
    exact ⟨h1, h2, h3⟩

  have hIso : m138_cap3TwoE B (m138_share12Pos B (m138_share23Neg B (m138_share12Pos B s))) =
      m138_cap3TwoE B (m138_share23Neg B (m138_share12Pos B (m138_share23Neg B s))) ↔
      m138_twoHeat12Pos B s = m138_twoHeat23Neg B s := by
    have hComm2 := (m138_all_horizon_mixed_braid_greedy_dominance B s hC1 hC2 hC3).1 2
    dsimp only [m138_mixedSchedA, m138_mixedSchedB, m138_isEvenStep] at hComm2
    have hKapPos := (m138_unsigned_one_step_collapse B 0 0 0 0 hC1 hC2 hC3).2.2.1
    have hPowNe : m138_powF (m138_kappa123 B) 2 ≠ 0 := ne_of_gt (m138_powF_pos hKapPos 2)
    constructor
    · intro hEq
      have hZero := sub_eq_zero_iff.mpr hEq
      rw [hComm2] at hZero
      have hProdZero : m138_powF (m138_kappa123 B) 2 *
          (m138_twoHeat12Pos B s - m138_twoHeat23Neg B s) = 0 :=
        eq_zero_of_neg_eq_zero hZero
      have hDiffZero : m138_twoHeat12Pos B s - m138_twoHeat23Neg B s = 0 := by
        apply eq_of_mul_right_cancel hPowNe
        rw [mul_comm, hProdZero, zero_mul]
      exact sub_eq_zero_iff.mp hDiffZero
    · intro hHeatEq
      apply sub_eq_zero_iff.mp
      rw [hComm2, sub_eq_zero_iff.mpr hHeatEq, mul_zero, neg_zero]

  exact ⟨hRec, hIso⟩

-- ============================================================================
-- THEOREM 12: INDUCTIVE RESONANT SSHI FLIP VS. RESISTIVE H-BRIDGE DOMINANCE
-- ============================================================================
theorem m138_inductive_resonant_flip_vs_resistive_hbridge_efficiency_dominance
    {F : Type u} [OrderedField F]
    {C L R Z0 dt V0 v1 i1 v2 i2 : F}
    (hC : (0 : F) < C)
    (hZ0 : (0 : F) < Z0)
    (hR_nn : (0 : F) ≤ R)
    (hR_under : R < 2 * Z0)
    (hV0 : V0 ≠ 0)
    (hL : L = C * sq Z0)
    (hdt : dt = (2 * C) * Z0)
    -- Quarter-cycle 1 implicit-midpoint KCL & KVL from (v0 = V0, i0 = 0)
    (hCap1 : C * (v1 - V0) = -(dt * ((0 + i1) / 2)))
    (hInd1 : L * (i1 - 0) = dt * ((V0 + v1) / 2 - R * ((0 + i1) / 2)))
    -- Quarter-cycle 2 implicit-midpoint KCL & KVL to (v2, i2)
    (hCap2 : C * (v2 - v1) = -(dt * ((i1 + i2) / 2)))
    (hInd2 : L * (i2 - i1) = dt * ((v1 + v2) / 2 - R * ((i1 + i2) / 2))) :
    i2 = 0 ∧
    v2 = -(((2 * Z0 - R) / (2 * Z0 + R)) * V0) ∧
    v2 * V0 < 0 ∧
    C * sq V0 - C * sq v2 = ((m138_natF 8 * Z0 * R) / sq (2 * Z0 + R)) * (C * sq V0) ∧
    m138_twoPairE C C (m138_invShareVa C C V0 V0) (m138_invShareVb C C V0 V0) < C * sq v2 ∧
    (R = 0 → v2 = -V0 ∧ C * sq v2 = C * sq V0) := by
  have hCne : C ≠ 0 := ne_of_gt hC
  have hZ0ne : Z0 ≠ 0 := ne_of_gt hZ0
  have hCZ0ne : C * Z0 ≠ 0 := mul_ne_zero hCne hZ0ne
  have h2Z0pos : (0 : F) < 2 * Z0 := OrderedField.mul_pos two_pos hZ0
  have hDenPos : (0 : F) < 2 * Z0 + R := add_pos_of_pos_of_nonneg h2Z0pos hR_nn
  have hDenNe : 2 * Z0 + R ≠ 0 := ne_of_gt hDenPos

  have hDtHalf : ∀ (x : F), dt * (x / 2) = (C * Z0) * x := by
    intro x
    rw [hdt]
    calc
      ((2 * C) * Z0) * (x / 2)
        = (C * Z0) * (2 * (x / 2)) := by
            rw [mul_comm (2 : F) C, mul_assoc C 2 Z0, mul_comm (2 : F) Z0, ← mul_assoc C Z0 2, mul_assoc (C * Z0) 2 (x / 2)]
      _ = (C * Z0) * x := by rw [mul_div_cancel_left x two_ne_zero]

  have hv1_rel : v1 = V0 - Z0 * i1 := by
    have hc1 := hCap1
    rw [zero_add, hDtHalf i1, mul_assoc C Z0 i1, ← mul_neg C (Z0 * i1)] at hc1
    have hSub : v1 - V0 = -(Z0 * i1) := by
      apply eq_of_mul_right_cancel hCne
      rw [mul_comm (v1 - V0) C, hc1, mul_comm C _]
    calc
      v1 = (v1 - V0) + V0 := (sub_add_cancel v1 V0).symm
      _ = -(Z0 * i1) + V0 := by rw [hSub]
      _ = V0 - Z0 * i1 := by rw [add_comm, ← sub_eq_add_neg]

  have hInd1_clean : Z0 * i1 = (V0 + v1) - R * i1 := by
    have hi1 := hInd1
    have hRhsHalf : (V0 + v1) / 2 - R * ((0 + i1) / 2) = ((V0 + v1) - R * i1) / 2 := by
      rw [zero_add, m138_mul_div_assoc R i1 2]
      rw [div_eq_mul_inv (V0 + v1) 2, div_eq_mul_inv (R * i1) 2, ← sub_mul, ← div_eq_mul_inv]
    rw [sub_zero, hRhsHalf, hDtHalf ((V0 + v1) - R * i1), hL] at hi1
    dsimp only [sq] at hi1
    rw [← mul_assoc C Z0 Z0, mul_assoc (C * Z0) Z0 i1] at hi1
    apply eq_of_mul_right_cancel hCZ0ne
    rw [mul_comm (Z0 * i1) (C * Z0), hi1, mul_comm (C * Z0) _]

  have hi1_linear : (2 * Z0 + R) * i1 = 2 * V0 := by
    have h1 := hInd1_clean
    rw [hv1_rel] at h1
    -- Z0 * i1 = (V0 + (V0 - Z0 * i1)) - R * i1
    calc
      (2 * Z0 + R) * i1
        = (Z0 * i1 + Z0 * i1) + R * i1 := by
            rw [add_mul (2 * Z0) R i1]
            show (((1 : F) + 1) * Z0) * i1 + R * i1 = _
            rw [add_mul (1 : F) 1 Z0, one_mul, add_mul Z0 Z0 i1]
      _ = (((V0 + (V0 - Z0 * i1)) - R * i1) + Z0 * i1) + R * i1 := by
            rw [← h1]
      _ = (V0 + (V0 - Z0 * i1)) + Z0 * i1 := by
            rw [add_comm (((V0 + (V0 - Z0 * i1)) - R * i1)) (Z0 * i1)]
            rw [add_assoc (Z0 * i1) _ (R * i1), sub_add_cancel, add_comm (Z0 * i1)]
      _ = 2 * V0 := by
            rw [add_assoc V0 (V0 - Z0 * i1) (Z0 * i1), sub_add_cancel]
            show V0 + V0 = ((1 : F) + 1) * V0
            rw [add_mul, one_mul]

  have h2v1_eq_Ri1 : 2 * v1 = R * i1 := by
    calc
      2 * v1 = 2 * (V0 - Z0 * i1) := by rw [hv1_rel]
      _ = 2 * V0 - (2 * Z0) * i1 := by rw [mul_sub, ← mul_assoc 2 Z0 i1]
      _ = (2 * Z0 + R) * i1 - (2 * Z0) * i1 := by rw [hi1_linear]
      _ = R * i1 := by rw [add_mul (2 * Z0) R i1, add_comm ((2 * Z0) * i1) (R * i1), add_sub_cancel]

  have hv2_rel : v2 = v1 - Z0 * (i1 + i2) := by
    have hc2 := hCap2
    rw [hDtHalf (i1 + i2), mul_assoc C Z0 (i1 + i2), ← mul_neg C (Z0 * (i1 + i2))] at hc2
    have hSub : v2 - v1 = -(Z0 * (i1 + i2)) := by
      apply eq_of_mul_right_cancel hCne
      rw [mul_comm (v2 - v1) C, hc2, mul_comm C _]
    calc
      v2 = (v2 - v1) + v1 := (sub_add_cancel v2 v1).symm
      _ = -(Z0 * (i1 + i2)) + v1 := by rw [hSub]
      _ = v1 - Z0 * (i1 + i2) := by rw [add_comm, ← sub_eq_add_neg]

  have hInd2_clean : Z0 * (i2 - i1) = (v1 + v2) - R * (i1 + i2) := by
    have hi2 := hInd2
    have hRhsHalf : (v1 + v2) / 2 - R * ((i1 + i2) / 2) = ((v1 + v2) - R * (i1 + i2)) / 2 := by
      rw [m138_mul_div_assoc R (i1 + i2) 2]
      rw [div_eq_mul_inv (v1 + v2) 2, div_eq_mul_inv (R * (i1 + i2)) 2, ← sub_mul, ← div_eq_mul_inv]
    rw [hRhsHalf, hDtHalf ((v1 + v2) - R * (i1 + i2)), hL] at hi2
    dsimp only [sq] at hi2
    rw [← mul_assoc C Z0 Z0, mul_assoc (C * Z0) Z0 (i2 - i1)] at hi2
    apply eq_of_mul_right_cancel hCZ0ne
    rw [mul_comm (Z0 * (i2 - i1)) (C * Z0), hi2, mul_comm (C * Z0) _]

  have hi2_zero : i2 = 0 := by
    have h2 := hInd2_clean
    rw [hv2_rel] at h2
    have hV1sum : v1 + (v1 - Z0 * (i1 + i2)) = 2 * v1 - Z0 * (i1 + i2) := by
      have h2v : v1 + v1 = 2 * v1 := by
        show v1 + v1 = ((1 : F) + 1) * v1
        rw [add_mul, one_mul]
      rw [sub_eq_add_neg v1 (Z0 * (i1 + i2)), ← add_assoc v1 v1 _, h2v, ← sub_eq_add_neg]
    rw [hV1sum, h2v1_eq_Ri1] at h2
    -- Z0 * (i2 - i1) = (R * i1 - Z0 * (i1 + i2)) - R * (i1 + i2) = -(Z0 * i1) - (Z0 + R) * i2
    have hRhsSimp : (R * i1 - Z0 * (i1 + i2)) - R * (i1 + i2) =
        -(Z0 * i1) - (Z0 + R) * i2 := by
      rw [mul_add Z0 i1 i2, mul_add R i1 i2, add_mul Z0 R i2]
      rw [sub_eq_add_neg (R * i1 - (Z0 * i1 + Z0 * i2)) (R * i1 + R * i2)]
      rw [sub_eq_add_neg (R * i1) (Z0 * i1 + Z0 * i2)]
      rw [neg_add (Z0 * i1) (Z0 * i2), neg_add (R * i1) (R * i2)]
      rw [add_add_add_comm (R * i1) (-(Z0 * i1) + -(Z0 * i2)) (-(R * i1)) (-(R * i2))]
      rw [add_neg_cancel, zero_add]
      rw [add_assoc (-(Z0 * i1)) (-(Z0 * i2)) (-(R * i2))]
      rw [← neg_add (Z0 * i2) (R * i2), ← sub_eq_add_neg]
    rw [hRhsSimp, mul_sub Z0 i2 i1] at h2
    have hLinI2 : (2 * Z0 + R) * i2 = 0 := by
      have hEqNeg : Z0 * i2 = -((Z0 + R) * i2) := by
        have hAddZ : (Z0 * i2 - Z0 * i1) + Z0 * i1 = (-(Z0 * i1) - (Z0 + R) * i2) + Z0 * i1 := by
          rw [h2]
        rw [sub_add_cancel] at hAddZ
        rw [sub_eq_add_neg (-(Z0 * i1)) ((Z0 + R) * i2), add_comm (-(Z0 * i1)) _, add_assoc, neg_add_cancel, add_zero] at hAddZ
        exact hAddZ
      calc
        (2 * Z0 + R) * i2
          = Z0 * i2 + (Z0 + R) * i2 := by
              have h2Z : 2 * Z0 + R = Z0 + (Z0 + R) := by
                show ((1 : F) + 1) * Z0 + R = _
                rw [add_mul, one_mul, add_assoc]
              rw [h2Z, add_mul]
        _ = -((Z0 + R) * i2) + (Z0 + R) * i2 := by rw [hEqNeg]
        _ = 0 := neg_add_cancel _
    apply eq_of_mul_right_cancel hDenNe
    rw [mul_comm i2 (2 * Z0 + R), hLinI2, zero_mul]

  have hv2_formula : v2 = -(((2 * Z0 - R) / (2 * Z0 + R)) * V0) := by
    have hv2_i1 : v2 = V0 - (2 * Z0) * i1 := by
      rw [hv2_rel, hi2_zero, add_zero, hv1_rel]
      have hTwoZ : Z0 * i1 + Z0 * i1 = (2 * Z0) * i1 := by
        show _ = (((1 : F) + 1) * Z0) * i1
        rw [add_mul (1 : F) 1 Z0, one_mul, add_mul]
      rw [sub_eq_add_neg (V0 - Z0 * i1) (Z0 * i1), sub_eq_add_neg V0 (Z0 * i1)]
      rw [add_assoc V0 (-(Z0 * i1)) (-(Z0 * i1)), ← neg_add, hTwoZ, ← sub_eq_add_neg]
    apply eq_of_mul_right_cancel hDenNe
    calc
      v2 * (2 * Z0 + R)
        = (2 * Z0 + R) * V0 - (2 * Z0) * ((2 * Z0 + R) * i1) := by
            rw [hv2_i1, sub_mul, mul_comm V0 (2 * Z0 + R)]
            rw [mul_assoc (2 * Z0) i1 (2 * Z0 + R), mul_comm i1 (2 * Z0 + R)]
      _ = ((2 * Z0) * V0 + R * V0) - (2 * Z0) * (2 * V0) := by
            rw [hi1_linear, add_mul (2 * Z0) R V0]
      _ = -( (2 * Z0 - R) * V0 ) := by
            have h4Z : (2 * Z0) * (2 * V0) = (2 * Z0) * V0 + (2 * Z0) * V0 := by
              have h2V : 2 * V0 = V0 + V0 := by
                show ((1 : F) + 1) * V0 = V0 + V0
                rw [add_mul, one_mul]
              rw [h2V, mul_add]
            rw [h4Z, sub_mul (2 * Z0) R V0]
            rw [sub_eq_add_neg ((2 * Z0) * V0 + R * V0) _, neg_add]
            rw [add_add_add_comm ((2 * Z0) * V0) (R * V0) (-((2 * Z0) * V0)) (-((2 * Z0) * V0))]
            rw [add_neg_cancel, zero_add, ← sub_eq_add_neg, ← neg_sub ((2 * Z0) * V0) (R * V0)]
      _ = (-(((2 * Z0 - R) / (2 * Z0 + R)) * V0)) * (2 * Z0 + R) := by
            rw [neg_mul, mul_comm (((2 * Z0 - R) / (2 * Z0 + R)) * V0) (2 * Z0 + R)]
            rw [← mul_assoc (2 * Z0 + R) ((2 * Z0 - R) / (2 * Z0 + R)) V0]
            rw [mul_div_cancel_left _ hDenNe]

  have hNumPos : (0 : F) < 2 * Z0 - R := sub_pos_of_lt hR_under
  have hRatioPos : (0 : F) < (2 * Z0 - R) / (2 * Z0 + R) := div_pos hNumPos hDenPos

  have hv2V0_neg : v2 * V0 < 0 := by
    rw [hv2_formula, neg_mul]
    have hProd : (((2 * Z0 - R) / (2 * Z0 + R)) * V0) * V0 =
        ((2 * Z0 - R) / (2 * Z0 + R)) * sq V0 := by
      dsimp only [sq]
      rw [mul_assoc]
    rw [hProd]
    have hPos : (0 : F) < ((2 * Z0 - R) / (2 * Z0 + R)) * sq V0 :=
      OrderedField.mul_pos hRatioPos (sq_pos_of_ne_zero hV0)
    have hShifted := OrderedField.add_lt_add_left hPos (-(((2 * Z0 - R) / (2 * Z0 + R)) * sq V0))
    rw [add_zero, neg_add_cancel] at hShifted
    exact hShifted

  have hEnergyBal : C * sq V0 - C * sq v2 =
      ((m138_natF 8 * Z0 * R) / sq (2 * Z0 + R)) * (C * sq V0) := by
    rw [hv2_formula, m138_sq_neg]
    have hSqProd : sq (((2 * Z0 - R) / (2 * Z0 + R)) * V0) =
        (sq (2 * Z0 - R) / sq (2 * Z0 + R)) * sq V0 := by
      dsimp only [sq]
      rw [mul_mul_mul_comm]
      have hDivSq := m138_sq_div (2 * Z0 - R) hDenNe
      dsimp only [sq] at hDivSq
      rw [hDivSq]
    rw [hSqProd]
    have hSqDenNe : sq (2 * Z0 + R) ≠ 0 := mul_ne_zero hDenNe hDenNe
    have hDiffSq : sq (2 * Z0 + R) - sq (2 * Z0 - R) = m138_natF 8 * Z0 * R := by
      let A := 2 * Z0
      dsimp only [sq]
      have hDiff4 : (A + R) * (A + R) - (A - R) * (A - R) = (2 + 2) * (A * R) := by
        rw [add_mul, mul_add, mul_add, sub_mul, mul_sub, mul_sub, mul_comm R A]
        have hRearr1 : (A * A + A * R) + (A * R + R * R) = (A * A + R * R) + (A * R + A * R) := by
          rw [add_comm (A * R) (R * R), add_add_add_comm]
        have hRearr2 : (A * A - A * R) - (A * R - R * R) = (A * A + R * R) - (A * R + A * R) := by
          rw [sub_eq_add_neg (A * A - A * R) _, sub_eq_add_neg (A * A) (A * R), sub_eq_add_neg (A * R) (R * R)]
          rw [neg_add, neg_neg, add_comm (-(A * R)) (R * R), add_add_add_comm, ← neg_add, ← sub_eq_add_neg]
        rw [hRearr1, hRearr2]
        have hPQR : ∀ (P Q : F), (P + Q) - (P - Q) = Q + Q := by
          intro P Q
          rw [sub_eq_add_neg (P + Q) (P - Q), sub_eq_add_neg P Q, neg_add, neg_neg]
          rw [add_add_add_comm, add_neg_cancel, zero_add]
        rw [hPQR]
        show _ = (((1 : F) + 1) + (1 + 1)) * (A * R)
        rw [add_mul ((1 : F) + 1) (1 + 1) (A * R), add_mul (1 : F) 1 (A * R), one_mul]
      rw [hDiff4]
      dsimp only [A]
      have h8eq : (m138_natF 8 : F) = (2 + 2) * 2 := by
        show (((((((0 + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 = ((1 + 1) + (1 + 1)) * (1 + 1)
        rw [zero_add, mul_add (((1 : F) + 1) + (1 + 1)) 1 1, mul_one]
        rw [← add_assoc (((1 : F) + 1) + (1 + 1)) (1 + 1) (1 + 1)]
        rw [← add_assoc ((((1 : F) + 1) + (1 + 1)) + (1 + 1)) 1 1]
        rw [← add_assoc (((1 : F) + 1) + (1 + 1)) 1 1]
        rw [← add_assoc ((1 : F) + 1) 1 1]
      rw [h8eq, mul_assoc ((2 : F) + 2) 2 Z0, mul_assoc ((2 : F) + 2) (2 * Z0) R]
    calc
      C * sq V0 - C * ((sq (2 * Z0 - R) / sq (2 * Z0 + R)) * sq V0)
        = (1 - sq (2 * Z0 - R) / sq (2 * Z0 + R)) * (C * sq V0) := by
            rw [sub_mul 1 _ (C * sq V0), one_mul]
            rw [← mul_assoc _ C (sq V0), mul_comm _ C, mul_assoc C _ (sq V0)]
      _ = ((m138_natF 8 * Z0 * R) / sq (2 * Z0 + R)) * (C * sq V0) := by
            have hFrac : 1 - sq (2 * Z0 - R) / sq (2 * Z0 + R) =
                (m138_natF 8 * Z0 * R) / sq (2 * Z0 + R) := by
              apply (eq_div_iff_mul_eq hSqDenNe).mpr
              rw [mul_sub, mul_one, mul_div_cancel_left _ hSqDenNe, hDiffSq]
            rw [hFrac]

  have hResZero := (m138_equal_cap_same_polarity_complete_energy_annihilation hC hV0).2.2.1
  have hDom : m138_twoPairE C C (m138_invShareVa C C V0 V0) (m138_invShareVb C C V0 V0) < C * sq v2 := by
    rw [hResZero]
    have hv2_ne : v2 ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at hv2V0_neg
      exact OrderedField.lt_irrefl 0 hv2V0_neg
    exact OrderedField.mul_pos hC (sq_pos_of_ne_zero hv2_ne)

  have hLossless : R = 0 → v2 = -V0 ∧ C * sq v2 = C * sq V0 := by
    intro hR0
    have hv2_0 : v2 = -V0 := by
      rw [hv2_formula, hR0, sub_zero, add_zero]
      have hDivSelf : (2 * Z0) / (2 * Z0) = 1 := by
        rw [div_eq_mul_inv]
        exact mul_inv_cancel (ne_of_gt h2Z0pos)
      rw [hDivSelf, one_mul]
    have hE_0 : C * sq v2 = C * sq V0 := by
      rw [hv2_0, m138_sq_neg]
    exact ⟨hv2_0, hE_0⟩

  exact ⟨hi2_zero, hv2_formula, hv2V0_neg, hEnergyBal, hDom, hLossless⟩

-- ============================================================================
-- THEOREM 13: RATIONAL SIGNED-BRAID MASTER HARDWARE WITNESS (MATCHING PACK 28)
-- ============================================================================
theorem m138_rational_signed_braid_master_witness {F : Type u} [OrderedField F] :
    let B : m138_Cap3Bank F :=
      { C1 := m138_natF 4, C2 := m138_natF 2, C3 := m138_natF 6 }
    let s : m138_Cap3State F :=
      { v1 := m138_natF 42 / m138_natF 10,
        v2 := m138_natF 35 / m138_natF 10,
        v3 := m138_natF 25 / m138_natF 10 }
    let B_tri : m138_Cap3Bank F :=
      { C1 := m138_natF 4, C2 := m138_natF 4, C3 := m138_natF 4 }
    let s_tri : m138_Cap3State F :=
      { v1 := m138_natF 4, v2 := m138_natF 4, v3 := m138_natF 4 }
    -- (1) Equal-cap 4 mF at (+4 V, +4 V) annihilates 100% of energy, while (+4 V, -4 V) loses 0
    m138_twoPairE (m138_natF 4 : F) (m138_natF 4)
      (m138_invShareVa (m138_natF 4) (m138_natF 4) (m138_natF 4) (m138_natF 4))
      (m138_invShareVb (m138_natF 4) (m138_natF 4) (m138_natF 4) (m138_natF 4)) = 0 ∧
    m138_twoInvHeat (m138_natF 4 : F) (m138_natF 4) (m138_natF 4) (-(m138_natF 4)) = 0 ∧
    -- (2) 3-cap signed tree (4, 2, 6) mF contracts at exact kappa = 1/2 to V_eq = 88/120 = 11/15 V
    m138_kappa123 B = m138_natF 1 / m138_natF 2 ∧
    m138_cap3SignedEquilV B s = m138_natF 11 / m138_natF 15 ∧
    -- (3) All-horizon mixed greedy dominance: S12+ (heat ~ 0.7^2) strictly beats S23- (heat ~ 6.0^2)
    (∀ k : Nat, m138_cap3TwoE B (m138_mixedSchedB B k s) < m138_cap3TwoE B (m138_mixedSchedA B k s)) ∧
    -- (4) Frustrated equal-cap triangle (4, 4, 4) mF at (+4, +4, +4) V has strictly positive heat
    --     and contracts energy by <= 1/2^k every round-robin cycle
    (0 : F) < (m138_twoHeat12Pos B_tri s_tri + m138_twoHeat23Pos B_tri s_tri) +
      m138_twoHeat31Neg B_tri s_tri ∧
    (∀ k : Nat,
      m138_powF 2 k * m138_cap3TwoE B_tri (m138_frustTriangleIter B_tri k s_tri) ≤
        m138_cap3TwoE B_tri s_tri) := by
  let B : m138_Cap3Bank F :=
    { C1 := m138_natF 4, C2 := m138_natF 2, C3 := m138_natF 6 }
  let s : m138_Cap3State F :=
    { v1 := m138_natF 42 / m138_natF 10,
      v2 := m138_natF 35 / m138_natF 10,
      v3 := m138_natF 25 / m138_natF 10 }
  let B_tri : m138_Cap3Bank F :=
    { C1 := m138_natF 4, C2 := m138_natF 4, C3 := m138_natF 4 }
  let s_tri : m138_Cap3State F :=
    { v1 := m138_natF 4, v2 := m138_natF 4, v3 := m138_natF 4 }

  have hC1 : (0 : F) < m138_natF 4 := m138_natF_succ_pos 3
  have hC2 : (0 : F) < m138_natF 2 := m138_natF_succ_pos 1
  have hC3 : (0 : F) < m138_natF 6 := m138_natF_succ_pos 5
  have h7 : (0 : F) < m138_natF 7 := m138_natF_succ_pos 6
  have h8 : (0 : F) < m138_natF 8 := m138_natF_succ_pos 7
  have h10 : (0 : F) < m138_natF 10 := m138_natF_succ_pos 9
  have h12 : (0 : F) < m138_natF 12 := m138_natF_succ_pos 11
  have h15 : (0 : F) < m138_natF 15 := m138_natF_succ_pos 14
  have h48 : (0 : F) < m138_natF 48 := m138_natF_succ_pos 47

  have hAnn := m138_equal_cap_same_polarity_complete_energy_annihilation hC1 (ne_of_gt hC1)

  have h4p2 : (m138_natF 4 : F) + m138_natF 2 = m138_natF 6 := Eq.symm (m138_natF_add 4 2)
  have h2p6 : (m138_natF 2 : F) + m138_natF 6 = m138_natF 8 := Eq.symm (m138_natF_add 2 6)
  have h6p6 : (m138_natF 6 : F) + m138_natF 6 = m138_natF 12 := Eq.symm (m138_natF_add 6 6)

  have hKapHalf : m138_kappa123 B = m138_natF 1 / m138_natF 2 := by
    dsimp only [B, m138_kappa123]
    rw [h4p2, h2p6, ← m138_natF_mul 4 6, ← m138_natF_mul 6 8]
    have r24 : (m138_natF (4 * 6) : F) = m138_natF 24 := rfl
    have r48 : (m138_natF (6 * 8) : F) = m138_natF 48 := rfl
    rw [r24, r48]
    apply (eq_div_iff_mul_eq (ne_of_gt hC2)).mpr
    apply eq_of_mul_right_cancel (ne_of_gt h48)
    calc
      (m138_natF 2 * (m138_natF 24 / m138_natF 48)) * m138_natF 48
        = m138_natF 2 * ((m138_natF 24 / m138_natF 48) * m138_natF 48) := by rw [mul_assoc]
      _ = m138_natF 2 * m138_natF 24 := by rw [div_mul_cancel _ (ne_of_gt h48)]
      _ = m138_natF 1 * m138_natF 48 := by rw [← m138_natF_mul 2 24, ← m138_natF_mul 1 48]

  have hVeq : m138_cap3SignedEquilV B s = m138_natF 11 / m138_natF 15 := by
    dsimp only [B, s, m138_cap3SignedEquilV, m138_cap3SignedQ, m138_cap3TotalC]
    rw [h4p2, h6p6]
    rw [m138_mul_div_assoc (m138_natF 4) (m138_natF 42) (m138_natF 10)]
    rw [m138_mul_div_assoc (m138_natF 2) (m138_natF 35) (m138_natF 10)]
    rw [m138_mul_div_assoc (m138_natF 6) (m138_natF 25) (m138_natF 10)]
    rw [← m138_natF_mul 4 42, ← m138_natF_mul 2 35, ← m138_natF_mul 6 25]
    rw [div_eq_mul_inv (m138_natF (4 * 42)) (m138_natF 10)]
    rw [div_eq_mul_inv (m138_natF (2 * 35)) (m138_natF 10)]
    rw [div_eq_mul_inv (m138_natF (6 * 25)) (m138_natF 10)]
    rw [← add_mul, ← sub_mul, ← div_eq_mul_inv]
    have hNum88 : (m138_natF (4 * 42) : F) + m138_natF (2 * 35) - m138_natF (6 * 25) = m138_natF 88 := by
      have hAdd238 : (m138_natF (4 * 42) : F) + m138_natF (2 * 35) = m138_natF 238 :=
        Eq.symm (m138_natF_add 168 70)
      have hSplit : (m138_natF 238 : F) = m138_natF 150 + m138_natF 88 :=
        m138_natF_add 150 88
      have h150 : (m138_natF (6 * 25) : F) = m138_natF 150 := rfl
      rw [hAdd238, h150, hSplit, add_comm (m138_natF 150) (m138_natF 88), add_sub_cancel]
    rw [hNum88]
    apply (eq_div_iff_mul_eq (ne_of_gt h15)).mpr
    apply eq_of_mul_right_cancel (ne_of_gt h12)
    apply eq_of_mul_right_cancel (ne_of_gt h10)
    calc
      ((m138_natF 15 * ((m138_natF 88 / m138_natF 10) / m138_natF 12)) * m138_natF 12) * m138_natF 10
        = m138_natF 15 * ((((m138_natF 88 / m138_natF 10) / m138_natF 12) * m138_natF 12) * m138_natF 10) := by
            rw [mul_assoc (m138_natF 15) _ (m138_natF 12), mul_assoc (m138_natF 15) _ (m138_natF 10)]
      _ = m138_natF 15 * m138_natF 88 := by
            rw [div_mul_cancel _ (ne_of_gt h12), div_mul_cancel _ (ne_of_gt h10)]
      _ = (m138_natF 11 * m138_natF 12) * m138_natF 10 := by
            rw [← m138_natF_mul 15 88, ← m138_natF_mul 11 12, ← m138_natF_mul (11 * 12) 10]

  have hDiff12 : (m138_natF 42 : F) / m138_natF 10 - m138_natF 35 / m138_natF 10 =
      m138_natF 7 / m138_natF 10 := by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← sub_mul, ← div_eq_mul_inv]
    have hAdd : (m138_natF 42 : F) = m138_natF 35 + m138_natF 7 := m138_natF_add 35 7
    rw [hAdd, add_comm (m138_natF 35) (m138_natF 7), add_sub_cancel]

  have hSum23 : (m138_natF 35 : F) / m138_natF 10 + m138_natF 25 / m138_natF 10 =
      m138_natF 60 / m138_natF 10 := by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← add_mul, ← div_eq_mul_inv]
    rw [← m138_natF_add 35 25]

  have hHeatLt : m138_twoHeat12Pos B s < m138_twoHeat23Neg B s := by
    dsimp only [B, s, m138_twoHeat12Pos, m138_twoHeat23Neg]
    rw [h4p2, h2p6, hDiff12, hSum23]
    have h7lt60 : (m138_natF 7 : F) < m138_natF 60 := by
      have hSplit : (m138_natF 60 : F) = m138_natF 7 + m138_natF 53 := m138_natF_add 7 53
      rw [hSplit]
      apply lt_of_sub_pos
      rw [add_comm (m138_natF 7) (m138_natF 53), add_sub_cancel]
      exact m138_natF_succ_pos 52
    have h7divPos : (0 : F) < m138_natF 7 / m138_natF 10 := div_pos h7 h10
    have h7lt60div : (m138_natF 7 : F) / m138_natF 10 < m138_natF 60 / m138_natF 10 := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_lt_mul_of_pos_right h7lt60 (inv_pos h10)
    have h60divPos : (0 : F) < m138_natF 60 / m138_natF 10 :=
      OrderedField.lt_trans h7divPos h7lt60div
    have hSqLt : sq ((m138_natF 7 : F) / m138_natF 10) < sq (m138_natF 60 / m138_natF 10) := by
      dsimp only [sq]
      exact OrderedField.lt_trans
        (mul_lt_mul_of_pos_right h7lt60div h7divPos)
        (mul_lt_mul_of_pos_left h7lt60div h60divPos)
    have hCapLt : ((m138_natF 4 : F) * m138_natF 2) / m138_natF 6 <
        (m138_natF 2 * m138_natF 6) / m138_natF 8 := by
      rw [← m138_natF_mul 4 2, ← m138_natF_mul 2 6]
      have r8 : (m138_natF (4 * 2) : F) = m138_natF 8 := rfl
      have r12 : (m138_natF (2 * 6) : F) = m138_natF 12 := rfl
      rw [r8, r12]
      have hCross : (m138_natF 8 : F) * m138_natF 8 < m138_natF 12 * m138_natF 6 := by
        rw [← m138_natF_mul 8 8, ← m138_natF_mul 12 6]
        have r64 : (m138_natF (8 * 8) : F) = m138_natF 64 := rfl
        have r72 : (m138_natF (12 * 6) : F) = m138_natF 72 := rfl
        rw [r64, r72]
        have hSplit : (m138_natF 72 : F) = m138_natF 64 + m138_natF 8 := m138_natF_add 64 8
        rw [hSplit]
        apply lt_of_sub_pos
        rw [add_comm (m138_natF 64) (m138_natF 8), add_sub_cancel]
        exact h8
      have hStep1 := mul_lt_mul_of_pos_right hCross (inv_pos (OrderedField.mul_pos hC3 h8))
      have hL1 : ((m138_natF 8 : F) * m138_natF 8) * inv (m138_natF 6 * m138_natF 8) =
          m138_natF 8 / m138_natF 6 := by
        rw [← div_eq_mul_inv]
        apply (eq_div_iff_mul_eq (ne_of_gt hC3)).mpr
        apply eq_of_mul_right_cancel (ne_of_gt h8)
        calc
          (m138_natF 6 * ((m138_natF 8 * m138_natF 8) / (m138_natF 6 * m138_natF 8))) * m138_natF 8
            = (m138_natF 6 * m138_natF 8) *
                ((m138_natF 8 * m138_natF 8) / (m138_natF 6 * m138_natF 8)) := by
                rw [mul_comm _ (m138_natF 8), ← mul_assoc (m138_natF 8) (m138_natF 6) _,
                    mul_comm (m138_natF 8) (m138_natF 6)]
          _ = m138_natF 8 * m138_natF 8 := by
                rw [mul_div_cancel_left _ (mul_ne_zero (ne_of_gt hC3) (ne_of_gt h8))]
      have hR1 : ((m138_natF 12 : F) * m138_natF 6) * inv (m138_natF 6 * m138_natF 8) =
          m138_natF 12 / m138_natF 8 := by
        rw [← div_eq_mul_inv]
        apply (eq_div_iff_mul_eq (ne_of_gt h8)).mpr
        apply eq_of_mul_right_cancel (ne_of_gt hC3)
        calc
          (m138_natF 8 * ((m138_natF 12 * m138_natF 6) / (m138_natF 6 * m138_natF 8))) * m138_natF 6
            = (m138_natF 6 * m138_natF 8) *
                ((m138_natF 12 * m138_natF 6) / (m138_natF 6 * m138_natF 8)) := by
                rw [mul_comm _ (m138_natF 6), ← mul_assoc (m138_natF 6) (m138_natF 8) _]
          _ = m138_natF 12 * m138_natF 6 := by
                rw [mul_div_cancel_left _ (mul_ne_zero (ne_of_gt hC3) (ne_of_gt h8))]
      rw [hL1, hR1] at hStep1
      exact hStep1
    have hShift : ∀ (A Q D : F), (A * Q) / D = (A / D) * Q := by
      intro A Q D
      rw [div_eq_mul_inv (A * Q) D, div_eq_mul_inv A D, mul_assoc A Q (inv D)]
      rw [mul_comm Q (inv D), ← mul_assoc]
    rw [hShift (m138_natF 4 * m138_natF 2) _ (m138_natF 6)]
    rw [hShift (m138_natF 2 * m138_natF 6) _ (m138_natF 8)]
    exact OrderedField.lt_trans
      (mul_lt_mul_of_pos_right hCapLt (OrderedField.mul_pos h7divPos h7divPos))
      (mul_lt_mul_of_pos_left hSqLt (div_pos (OrderedField.mul_pos hC2 hC3) h8))

  have hAllHor : ∀ k : Nat,
      m138_cap3TwoE B (m138_mixedSchedB B k s) < m138_cap3TwoE B (m138_mixedSchedA B k s) :=
    fun k => ((m138_all_horizon_mixed_braid_greedy_dominance B s hC1 hC2 hC3).2 hHeatLt k).1

  have hFrustPos :=
    (m138_frustrated_triangle_total_charge_extinction B_tri s_tri hC1 hC1 hC1).2.2.2
      (Or.inl (ne_of_gt hC1))
  have hFrustIter :=
    (m138_frustrated_triangle_geometric_energy_extinction hC1 s_tri).2

  exact ⟨hAnn.2.2.1, hAnn.2.2.2.2.2.2.2.1, hKapHalf, hVeq, hAllHor, hFrustPos, hFrustIter⟩

end M138PolarityInvertingSignedBraidModule
