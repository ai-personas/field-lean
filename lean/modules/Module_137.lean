/-!
================================================================================
MODULE M137: DUAL FLUX-SHARING BRAID ALGEBRA, R_SW-INVARIANT MAGNETIC IMPULSE
LOSS, ALL-HORIZON GREEDY FLUX COMMUTATOR & SINGLE-HALL-SENSOR 4-SAMPLE HANKEL
SMES / PULSED-POWER DIAGNOSTICS
================================================================================
Constructed strictly bottom-up from raw two-coil Faraday flux-impulse balance
and crowbar switch equilibrium over an arbitrary `OrderedField F` (`Init`-only,
zero external imports, zero `simp`, zero `funext`, zero `propext`, zero
`Quot.sound`, zero `Classical.choice`, zero `sorryAx`, zero `OfNat` instances,
zero postulated conservation laws or thermodynamic No-Go axioms).
================================================================================
-/

section M137FluxSharingBraidHankelModule

structure m137_Ind3Ladder (F : Type u) where
  L1 : F
  L2 : F
  L3 : F

structure m137_Ind3State (F : Type u) where
  i1 : F
  i2 : F
  i3 : F

def m137_ind3TotalL {F : Type u} [OrderedField F] (L : m137_Ind3Ladder F) : F :=
  (L.L1 + L.L2) + L.L3

def m137_ind3TotalPhi {F : Type u} [OrderedField F] (L : m137_Ind3Ladder F) (s : m137_Ind3State F) : F :=
  (L.L1 * s.i1 + L.L2 * s.i2) + L.L3 * s.i3

def m137_ind3TwoE {F : Type u} [OrderedField F] (L : m137_Ind3Ladder F) (s : m137_Ind3State F) : F :=
  (L.L1 * sq s.i1 + L.L2 * sq s.i2) + L.L3 * sq s.i3

def m137_ind3TwoFreeE {F : Type u} [OrderedField F] (L : m137_Ind3Ladder F) (s : m137_Ind3State F) : F :=
  m137_ind3TwoE L s - sq (m137_ind3TotalPhi L s) / m137_ind3TotalL L

def m137_ind3EquilI {F : Type u} [OrderedField F] (L : m137_Ind3Ladder F) (s : m137_Ind3State F) : F :=
  m137_ind3TotalPhi L s / m137_ind3TotalL L

def m137_commute12 {F : Type u} [OrderedField F] (L : m137_Ind3Ladder F) (s : m137_Ind3State F) : m137_Ind3State F :=
  let im := (L.L1 * s.i1 + L.L2 * s.i2) / (L.L1 + L.L2)
  { i1 := im, i2 := im, i3 := s.i3 }

def m137_commute23 {F : Type u} [OrderedField F] (L : m137_Ind3Ladder F) (s : m137_Ind3State F) : m137_Ind3State F :=
  let im := (L.L2 * s.i2 + L.L3 * s.i3) / (L.L2 + L.L3)
  { i1 := s.i1, i2 := im, i3 := im }

def m137_twoLoss12 {F : Type u} [OrderedField F] (L : m137_Ind3Ladder F) (s : m137_Ind3State F) : F :=
  (L.L1 * L.L2 * sq (s.i1 - s.i2)) / (L.L1 + L.L2)

def m137_twoLoss23 {F : Type u} [OrderedField F] (L : m137_Ind3Ladder F) (s : m137_Ind3State F) : F :=
  (L.L2 * L.L3 * sq (s.i2 - s.i3)) / (L.L2 + L.L3)

def m137_kappaL {F : Type u} [OrderedField F] (L : m137_Ind3Ladder F) : F :=
  (L.L1 * L.L3) / ((L.L1 + L.L2) * (L.L2 + L.L3))

def m137_powF {F : Type u} [OrderedField F] (x : F) : Nat → F
  | 0 => 1
  | Nat.succ k => x * m137_powF x k

def m137_natF {F : Type u} [OrderedField F] : Nat → F
  | 0 => 0
  | Nat.succ k => m137_natF k + 1

def m137_isEvenStep : Nat → Bool
  | 0 => true
  | Nat.succ k =>
      match m137_isEvenStep k with
      | true => false
      | false => true

def m137_schedA {F : Type u} [OrderedField F] (L : m137_Ind3Ladder F) : Nat → m137_Ind3State F → m137_Ind3State F
  | 0, s => m137_commute12 L s
  | Nat.succ k, s =>
      match m137_isEvenStep k with
      | true => m137_commute23 L (m137_schedA L k s)
      | false => m137_commute12 L (m137_schedA L k s)

def m137_schedB {F : Type u} [OrderedField F] (L : m137_Ind3Ladder F) : Nat → m137_Ind3State F → m137_Ind3State F
  | 0, s => m137_commute23 L s
  | Nat.succ k, s =>
      match m137_isEvenStep k with
      | true => m137_commute12 L (m137_schedB L k s)
      | false => m137_commute23 L (m137_schedB L k s)

-- Four consecutive single-Hall-sensor center-coil (`L2`) current observations along Schedule A
def m137_hallJ1 {F : Type u} [OrderedField F] (L : m137_Ind3Ladder F) (s : m137_Ind3State F) : F :=
  (m137_schedA L 0 s).i2

def m137_hallJ2 {F : Type u} [OrderedField F] (L : m137_Ind3Ladder F) (s : m137_Ind3State F) : F :=
  (m137_schedA L 1 s).i2

def m137_hallJ3 {F : Type u} [OrderedField F] (L : m137_Ind3Ladder F) (s : m137_Ind3State F) : F :=
  (m137_schedA L 2 s).i2

def m137_hallJ4 {F : Type u} [OrderedField F] (L : m137_Ind3Ladder F) (s : m137_Ind3State F) : F :=
  (m137_schedA L 3 s).i2

-- Pure-rw algebraic & natural-embedding helpers (0 axioms)
private theorem m137_natF_add {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m137_natF (a + b) : F) = m137_natF a + m137_natF b
  | 0 => by
      have h0 : (m137_natF 0 : F) = 0 := rfl
      rw [h0, add_zero]
      exact rfl
  | Nat.succ b => by
      have hs : (m137_natF (a + Nat.succ b) : F) = m137_natF (a + b) + 1 := rfl
      have hsb : (m137_natF (Nat.succ b) : F) = m137_natF b + 1 := rfl
      rw [hs, hsb, m137_natF_add a b, add_assoc]

private theorem m137_natF_mul {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m137_natF (a * b) : F) = m137_natF a * m137_natF b
  | 0 => by
      have h0 : (m137_natF 0 : F) = 0 := rfl
      rw [h0, mul_zero]
      exact rfl
  | Nat.succ b => by
      have hm : (m137_natF (a * Nat.succ b) : F) = m137_natF (a * b + a) := rfl
      have hsb : (m137_natF (Nat.succ b) : F) = m137_natF b + 1 := rfl
      rw [hm, m137_natF_add (a * b) a, m137_natF_mul a b, hsb, mul_add, mul_one]

private theorem m137_natF_succ_pos {F : Type u} [OrderedField F] :
    ∀ (k : Nat), (0 : F) < m137_natF (Nat.succ k)
  | 0 => by
      have h1 : (m137_natF 1 : F) = 0 + 1 := rfl
      rw [h1, zero_add]
      exact OrderedField.zero_lt_one
  | Nat.succ k =>
      add_pos (m137_natF_succ_pos k) OrderedField.zero_lt_one

private theorem m137_mul_div_assoc {F : Type u} [OrderedField F] (a b c : F) :
    a * (b / c) = (a * b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

private theorem m137_div_mul_div {F : Type u} [OrderedField F]
    {b d : F} (a c : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  apply (eq_div_iff_mul_eq (mul_ne_zero hb hd)).mpr
  calc
    (b * d) * ((a / b) * (c / d))
      = (b * (a / b)) * (d * (c / d)) := by rw [mul_mul_mul_comm]
    _ = a * c := by rw [mul_div_cancel_left a hb, mul_div_cancel_left c hd]

private theorem m137_sq_div {F : Type u} [OrderedField F]
    {b : F} (a : F) (hb : b ≠ 0) :
    sq (a / b) = sq a / sq b := by
  dsimp only [sq]
  exact m137_div_mul_div a a hb hb

private theorem m137_pos_mul_pos {F : Type u} [OrderedField F]
    {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b) : (0 : F) < a * b :=
  OrderedField.mul_pos ha hb

private theorem m137_powF_pos {F : Type u} [OrderedField F]
    {x : F} (hx : (0 : F) < x) : ∀ (k : Nat), (0 : F) < m137_powF x k
  | 0 => by
      dsimp only [m137_powF]
      exact OrderedField.zero_lt_one
  | Nat.succ k => by
      dsimp only [m137_powF]
      exact m137_pos_mul_pos hx (m137_powF_pos hx k)

private theorem m137_lagrange_two_squares {F : Type u} [OrderedField F]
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

private theorem m137_two_coil_energy_drop {F : Type u} [OrderedField F]
    {A B : F} (x y : F) (hAB : A + B ≠ 0) :
    (A * sq x + B * sq y) - (A * sq ((A * x + B * y) / (A + B)) + B * sq ((A * x + B * y) / (A + B))) =
      (A * B * sq (x - y)) / (A + B) := by
  have hMerge : A * sq ((A * x + B * y) / (A + B)) + B * sq ((A * x + B * y) / (A + B)) =
      sq (A * x + B * y) / (A + B) := by
    rw [← add_mul, m137_sq_div (A * x + B * y) hAB]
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
  rw [hMerge]
  apply (eq_div_iff_mul_eq hAB).mpr
  rw [mul_sub, mul_div_cancel_left _ hAB, m137_lagrange_two_squares A B x y]
  rw [add_comm (sq (A * x + B * y)) _, add_sub_cancel]

-- ============================================================================
-- THEOREM 1: EMERGENT TWO-COIL SHARED CURRENT FROM FARADAY IMPULSE BALANCE
-- ============================================================================
theorem m137_emergent_two_coil_shared_current {F : Type u} [OrderedField F]
    {La Lb ia ib im : F}
    (hFaraday : La * (im - ia) + Lb * (im - ib) = 0)
    (hLab : La + Lb ≠ 0) :
    im = (La * ia + Lb * ib) / (La + Lb) ∧
    Lb * (im - ib) = (La * Lb * (ia - ib)) / (La + Lb) := by
  have hLin : (La + Lb) * im - (La * ia + Lb * ib) = 0 := by
    rw [← hFaraday, mul_sub, mul_sub, sub_add_sub_comm, ← add_mul]
  have hMulEq : (La + Lb) * im = La * ia + Lb * ib := sub_eq_zero_iff.mp hLin
  have him : im = (La * ia + Lb * ib) / (La + Lb) :=
    (eq_div_iff_mul_eq hLab).mpr hMulEq
  have hImp : Lb * (im - ib) = (La * Lb * (ia - ib)) / (La + Lb) := by
    rw [him]
    apply (eq_div_iff_mul_eq hLab).mpr
    calc
      (La + Lb) * (Lb * ((La * ia + Lb * ib) / (La + Lb) - ib))
        = Lb * ((La + Lb) * ((La * ia + Lb * ib) / (La + Lb) - ib)) := by
            rw [← mul_assoc (La + Lb) Lb _, mul_comm (La + Lb) Lb, mul_assoc]
      _ = Lb * ((La * ia + Lb * ib) - (La + Lb) * ib) := by
            rw [mul_sub (La + Lb), mul_div_cancel_left _ hLab]
      _ = Lb * (La * (ia - ib)) := by
            rw [add_mul La Lb ib]
            rw [sub_eq_add_neg (La * ia + Lb * ib) (La * ib + Lb * ib), neg_add]
            rw [add_add_add_comm, add_neg_cancel, add_zero, ← sub_eq_add_neg, ← mul_sub]
      _ = La * Lb * (ia - ib) := by
            rw [← mul_assoc, mul_comm Lb La]
  exact ⟨him, hImp⟩

-- ============================================================================
-- THEOREM 2: EMERGENT GLOBAL FLUX LINKAGE & R_SW-INVARIANT MAGNETIC LOSS
-- ============================================================================
theorem m137_emergent_global_flux_and_rsw_invariant_loss {F : Type u} [OrderedField F]
    {La Lb ia ib ia' ib' J_sw R_sw : F}
    (hLa : (0 : F) < La)
    (hLb : (0 : F) < Lb)
    (hRsw : (0 : F) < R_sw)
    (hFaradayA : La * (ia' - ia) = -J_sw)
    (hFaradayB : Lb * (ib' - ib) = J_sw)
    (hCrowbarEq : R_sw * (ia' - ib') = 0) :
    ia' = ib' ∧
    ia' = (La * ia + Lb * ib) / (La + Lb) ∧
    La * ia' + Lb * ia' = La * ia + Lb * ib ∧
    (La * sq ia + Lb * sq ib) - (La * sq ia' + Lb * sq ib') =
      (La * Lb * sq (ia - ib)) / (La + Lb) ∧
    (0 : F) ≤ (La * Lb * sq (ia - ib)) / (La + Lb) := by
  have hRne : R_sw ≠ 0 := ne_of_gt hRsw
  have hLabPos : (0 : F) < La + Lb := add_pos hLa hLb
  have hLabNe : La + Lb ≠ 0 := ne_of_gt hLabPos
  have hDiffZero : ia' - ib' = 0 := by
    apply eq_of_mul_right_cancel hRne
    rw [mul_comm, hCrowbarEq, zero_mul]
  have hEqI : ia' = ib' := sub_eq_zero_iff.mp hDiffZero
  have hFaradaySum : La * (ia' - ia) + Lb * (ia' - ib) = 0 := by
    calc
      La * (ia' - ia) + Lb * (ia' - ib)
        = La * (ia' - ia) + Lb * (ib' - ib) := by rw [hEqI]
      _ = (-J_sw) + J_sw := by rw [hFaradayA, hFaradayB]
      _ = 0 := neg_add_cancel J_sw
  have hShared := (m137_emergent_two_coil_shared_current hFaradaySum hLabNe).1
  have hFlux : La * ia' + Lb * ia' = La * ia + Lb * ib := by
    rw [← add_mul, hShared, mul_div_cancel_left _ hLabNe]
  have hLoss : (La * sq ia + Lb * sq ib) - (La * sq ia' + Lb * sq ib') =
      (La * Lb * sq (ia - ib)) / (La + Lb) := by
    rw [← hEqI, hShared]
    exact m137_two_coil_energy_drop ia ib hLabNe
  have hLossNn : (0 : F) ≤ (La * Lb * sq (ia - ib)) / (La + Lb) := by
    rw [div_eq_mul_inv]
    apply mul_nonneg
    · apply mul_nonneg
      · exact le_of_lt (m137_pos_mul_pos hLa hLb)
      · exact sq_nonneg (ia - ib)
    · exact le_of_lt (inv_pos hLabPos)
  exact ⟨hEqI, hShared, hFlux, hLoss, hLossNn⟩

-- ============================================================================
-- THEOREM 3: 3-INDUCTOR SMES LADDER GLOBAL FLUX CONSERVATION & STEP LOSS
-- ============================================================================
theorem m137_emergent_ladder_flux_and_step_loss {F : Type u} [OrderedField F]
    (L : m137_Ind3Ladder F) (s : m137_Ind3State F)
    (hL1 : (0 : F) < L.L1) (hL2 : (0 : F) < L.L2) (hL3 : (0 : F) < L.L3) :
    m137_ind3TotalPhi L (m137_commute12 L s) = m137_ind3TotalPhi L s ∧
    m137_ind3TotalPhi L (m137_commute23 L s) = m137_ind3TotalPhi L s ∧
    m137_ind3TwoE L s - m137_ind3TwoE L (m137_commute12 L s) = m137_twoLoss12 L s ∧
    m137_ind3TwoE L s - m137_ind3TwoE L (m137_commute23 L s) = m137_twoLoss23 L s ∧
    (0 : F) ≤ m137_twoLoss12 L s ∧
    (0 : F) ≤ m137_twoLoss23 L s := by
  have h12pos : (0 : F) < L.L1 + L.L2 := add_pos hL1 hL2
  have h23pos : (0 : F) < L.L2 + L.L3 := add_pos hL2 hL3
  have h12ne : L.L1 + L.L2 ≠ 0 := ne_of_gt h12pos
  have h23ne : L.L2 + L.L3 ≠ 0 := ne_of_gt h23pos
  have hP12 : m137_ind3TotalPhi L (m137_commute12 L s) = m137_ind3TotalPhi L s := by
    dsimp only [m137_ind3TotalPhi, m137_commute12]
    rw [← add_mul, mul_div_cancel_left _ h12ne]
  have hP23 : m137_ind3TotalPhi L (m137_commute23 L s) = m137_ind3TotalPhi L s := by
    dsimp only [m137_ind3TotalPhi, m137_commute23]
    rw [add_assoc (L.L1 * s.i1) _ _, ← add_mul, mul_div_cancel_left _ h23ne, ← add_assoc]
  have hE12 : m137_ind3TwoE L s - m137_ind3TwoE L (m137_commute12 L s) = m137_twoLoss12 L s := by
    dsimp only [m137_ind3TwoE, m137_commute12, m137_twoLoss12]
    have hSubCancel : ∀ (X Y Z : F), (X + Z) - (Y + Z) = X - Y := by
      intro X Y Z
      rw [sub_eq_add_neg (X + Z) (Y + Z), neg_add, add_add_add_comm, add_neg_cancel, add_zero, ← sub_eq_add_neg]
    rw [hSubCancel]
    exact m137_two_coil_energy_drop s.i1 s.i2 h12ne
  have hE23 : m137_ind3TwoE L s - m137_ind3TwoE L (m137_commute23 L s) = m137_twoLoss23 L s := by
    dsimp only [m137_ind3TwoE, m137_commute23, m137_twoLoss23]
    have hSubL : ∀ (X U V : F), (X + U) - (X + V) = U - V := by
      intro X U V
      rw [sub_eq_add_neg (X + U) (X + V), neg_add, add_add_add_comm, add_neg_cancel, zero_add, ← sub_eq_add_neg]
    rw [add_assoc (L.L1 * sq s.i1) (L.L2 * sq s.i2) (L.L3 * sq s.i3)]
    rw [add_assoc (L.L1 * sq s.i1) _ _]
    rw [hSubL]
    exact m137_two_coil_energy_drop s.i2 s.i3 h23ne
  have hL12nn : (0 : F) ≤ m137_twoLoss12 L s := by
    dsimp only [m137_twoLoss12]
    rw [div_eq_mul_inv]
    apply mul_nonneg
    · apply mul_nonneg
      · exact le_of_lt (m137_pos_mul_pos hL1 hL2)
      · exact sq_nonneg (s.i1 - s.i2)
    · exact le_of_lt (inv_pos h12pos)
  have hL23nn : (0 : F) ≤ m137_twoLoss23 L s := by
    dsimp only [m137_twoLoss23]
    rw [div_eq_mul_inv]
    apply mul_nonneg
    · apply mul_nonneg
      · exact le_of_lt (m137_pos_mul_pos hL2 hL3)
      · exact sq_nonneg (s.i2 - s.i3)
    · exact le_of_lt (inv_pos h23pos)
  exact ⟨hP12, hP23, hE12, hE23, hL12nn, hL23nn⟩

-- ============================================================================
-- THEOREM 4: MAGNETIC FREE ENERGY NON-NEGATIVITY, STEP DROP & FACTORIZATION
-- ============================================================================
theorem m137_magnetic_free_energy_factorization {F : Type u} [OrderedField F]
    (L : m137_Ind3Ladder F) (s : m137_Ind3State F) (u i3 i1 w : F)
    (hL1 : (0 : F) < L.L1) (hL2 : (0 : F) < L.L2) (hL3 : (0 : F) < L.L3) :
    (0 : F) ≤ m137_ind3TwoFreeE L s ∧
    m137_ind3TwoFreeE L s - m137_ind3TwoFreeE L (m137_commute12 L s) = m137_twoLoss12 L s ∧
    m137_ind3TwoFreeE L s - m137_ind3TwoFreeE L (m137_commute23 L s) = m137_twoLoss23 L s ∧
    m137_ind3TwoFreeE L { i1 := u, i2 := u, i3 := i3 } =
      (((L.L1 + L.L2) * L.L3) * sq (u - i3)) / m137_ind3TotalL L ∧
    m137_ind3TwoFreeE L { i1 := i1, i2 := w, i3 := w } =
      ((L.L1 * (L.L2 + L.L3)) * sq (i1 - w)) / m137_ind3TotalL L := by
  have h12pos : (0 : F) < L.L1 + L.L2 := add_pos hL1 hL2
  have hTotPos : (0 : F) < m137_ind3TotalL L := add_pos h12pos hL3
  have hTot : m137_ind3TotalL L ≠ 0 := ne_of_gt hTotPos
  have hStep := m137_emergent_ladder_flux_and_step_loss L s hL1 hL2 hL3

  have hFac1 : ∀ (u0 z0 : F),
      m137_ind3TwoFreeE L { i1 := u0, i2 := u0, i3 := z0 } =
        (((L.L1 + L.L2) * L.L3) * sq (u0 - z0)) / m137_ind3TotalL L := by
    intro u0 z0
    dsimp only [m137_ind3TwoFreeE, m137_ind3TwoE, m137_ind3TotalPhi]
    rw [← add_mul L.L1 L.L2 (sq u0), ← add_mul L.L1 L.L2 u0]
    apply (eq_div_iff_mul_eq hTot).mpr
    rw [mul_sub, mul_div_cancel_left _ hTot]
    dsimp only [m137_ind3TotalL]
    rw [m137_lagrange_two_squares (L.L1 + L.L2) L.L3 u0 z0]
    rw [add_comm (sq ((L.L1 + L.L2) * u0 + L.L3 * z0)) _, add_sub_cancel]

  have hFac2 : ∀ (x0 w0 : F),
      m137_ind3TwoFreeE L { i1 := x0, i2 := w0, i3 := w0 } =
        ((L.L1 * (L.L2 + L.L3)) * sq (x0 - w0)) / m137_ind3TotalL L := by
    intro x0 w0
    dsimp only [m137_ind3TwoFreeE, m137_ind3TwoE, m137_ind3TotalPhi]
    have hTotRe : m137_ind3TotalL L = L.L1 + (L.L2 + L.L3) := by
      dsimp only [m137_ind3TotalL]
      rw [add_assoc]
    have hTot2 : L.L1 + (L.L2 + L.L3) ≠ 0 := by
      rw [← hTotRe]
      exact hTot
    rw [add_assoc (L.L1 * sq x0) (L.L2 * sq w0) (L.L3 * sq w0), ← add_mul L.L2 L.L3 (sq w0)]
    rw [add_assoc (L.L1 * x0) (L.L2 * w0) (L.L3 * w0), ← add_mul L.L2 L.L3 w0]
    rw [hTotRe]
    apply (eq_div_iff_mul_eq hTot2).mpr
    rw [mul_sub, mul_div_cancel_left _ hTot2]
    rw [m137_lagrange_two_squares L.L1 (L.L2 + L.L3) x0 w0]
    rw [add_comm (sq (L.L1 * x0 + (L.L2 + L.L3) * w0)) _, add_sub_cancel]

  have hSubCommon : ∀ (X Y Z : F), (X - Z) - (Y - Z) = X - Y := by
    intro X Y Z
    rw [sub_eq_add_neg (X - Z) (Y - Z), sub_eq_add_neg X Z, sub_eq_add_neg Y Z]
    rw [neg_add, neg_neg, add_add_add_comm, neg_add_cancel, add_zero, ← sub_eq_add_neg]

  have hDrop12 : m137_ind3TwoFreeE L s - m137_ind3TwoFreeE L (m137_commute12 L s) = m137_twoLoss12 L s := by
    dsimp only [m137_ind3TwoFreeE]
    rw [hStep.1, hSubCommon]
    exact hStep.2.2.1

  have hDrop23 : m137_ind3TwoFreeE L s - m137_ind3TwoFreeE L (m137_commute23 L s) = m137_twoLoss23 L s := by
    dsimp only [m137_ind3TwoFreeE]
    rw [hStep.2.1, hSubCommon]
    exact hStep.2.2.2.1

  have hFreeAfter12Nn : (0 : F) ≤ m137_ind3TwoFreeE L (m137_commute12 L s) := by
    dsimp only [m137_commute12]
    rw [hFac1 ((L.L1 * s.i1 + L.L2 * s.i2) / (L.L1 + L.L2)) s.i3, div_eq_mul_inv]
    apply mul_nonneg
    · apply mul_nonneg
      · exact le_of_lt (m137_pos_mul_pos h12pos hL3)
      · exact sq_nonneg _
    · exact le_of_lt (inv_pos hTotPos)

  have hFreeNn : (0 : F) ≤ m137_ind3TwoFreeE L s := by
    have hDecomp : m137_ind3TwoFreeE L s =
        m137_twoLoss12 L s + m137_ind3TwoFreeE L (m137_commute12 L s) := by
      rw [← hDrop12, sub_add_cancel]
    rw [hDecomp]
    exact add_nonneg hStep.2.2.2.2.1 hFreeAfter12Nn

  exact ⟨hFreeNn, hDrop12, hDrop23, hFac1 u i3, hFac2 i1 w⟩

private theorem m137_merged_pair_spectral_step {F : Type u} [OrderedField F]
    (L : m137_Ind3Ladder F) (u i3 i1 w : F)
    (hL1 : (0 : F) < L.L1) (hL2 : (0 : F) < L.L2) (hL3 : (0 : F) < L.L3) :
    m137_ind3TwoFreeE L (m137_commute23 L { i1 := u, i2 := u, i3 := i3 }) =
      m137_kappaL L * m137_ind3TwoFreeE L { i1 := u, i2 := u, i3 := i3 } ∧
    m137_ind3TwoFreeE L (m137_commute12 L { i1 := i1, i2 := w, i3 := w }) =
      m137_kappaL L * m137_ind3TwoFreeE L { i1 := i1, i2 := w, i3 := w } ∧
    (0 : F) < m137_kappaL L ∧
    m137_kappaL L < 1 ∧
    1 - m137_kappaL L = (L.L2 * m137_ind3TotalL L) / ((L.L1 + L.L2) * (L.L2 + L.L3)) := by
  have h12pos : (0 : F) < L.L1 + L.L2 := add_pos hL1 hL2
  have h23pos : (0 : F) < L.L2 + L.L3 := add_pos hL2 hL3
  have hTotPos : (0 : F) < m137_ind3TotalL L := add_pos h12pos hL3
  have h12ne : L.L1 + L.L2 ≠ 0 := ne_of_gt h12pos
  have h23ne : L.L2 + L.L3 ≠ 0 := ne_of_gt h23pos
  have hTotNe : m137_ind3TotalL L ≠ 0 := ne_of_gt hTotPos
  have hDenPos : (0 : F) < (L.L1 + L.L2) * (L.L2 + L.L3) := m137_pos_mul_pos h12pos h23pos
  have hDenNe : (L.L1 + L.L2) * (L.L2 + L.L3) ≠ 0 := ne_of_gt hDenPos

  have hFac1 := (m137_magnetic_free_energy_factorization L { i1 := 0, i2 := 0, i3 := 0 } u i3 u
    ((L.L2 * u + L.L3 * i3) / (L.L2 + L.L3)) hL1 hL2 hL3).2.2.2
  have hGap23 : u - (L.L2 * u + L.L3 * i3) / (L.L2 + L.L3) =
      (L.L3 * (u - i3)) / (L.L2 + L.L3) := by
    apply (eq_div_iff_mul_eq h23ne).mpr
    rw [mul_sub, mul_div_cancel_left _ h23ne, add_mul, mul_sub]
    rw [sub_eq_add_neg, neg_add, add_add_add_comm, add_neg_cancel, zero_add, ← sub_eq_add_neg]
  have hStep23 : m137_ind3TwoFreeE L (m137_commute23 L { i1 := u, i2 := u, i3 := i3 }) =
      m137_kappaL L * m137_ind3TwoFreeE L { i1 := u, i2 := u, i3 := i3 } := by
    dsimp only [m137_commute23]
    rw [hFac1.2, hFac1.1, hGap23, m137_sq_div _ h23ne]
    dsimp only [m137_kappaL]
    rw [m137_div_mul_div _ _ hDenNe hTotNe]
    have hNum : (L.L1 * (L.L2 + L.L3)) * (sq (L.L3 * (u - i3)) / sq (L.L2 + L.L3)) =
        ((L.L1 * L.L3) * (((L.L1 + L.L2) * L.L3) * sq (u - i3))) /
          ((L.L1 + L.L2) * (L.L2 + L.L3)) := by
      apply (eq_div_iff_mul_eq hDenNe).mpr
      have hSq23 : (L.L2 + L.L3) * (L.L2 + L.L3) ≠ 0 := mul_ne_zero h23ne h23ne
      apply eq_of_mul_right_cancel h23ne
      dsimp only [sq]
      calc
        (((L.L1 + L.L2) * (L.L2 + L.L3)) *
          ((L.L1 * (L.L2 + L.L3)) *
            (((L.L3 * (u - i3)) * (L.L3 * (u - i3))) / ((L.L2 + L.L3) * (L.L2 + L.L3))))) * (L.L2 + L.L3)
          = ((L.L1 + L.L2) * L.L1) * ((L.L2 + L.L3) *
              (((L.L2 + L.L3) * (L.L2 + L.L3)) *
                (((L.L3 * (u - i3)) * (L.L3 * (u - i3))) / ((L.L2 + L.L3) * (L.L2 + L.L3))))) := by
              rw [mul_mul_mul_comm (L.L1 + L.L2) (L.L2 + L.L3) (L.L1 * (L.L2 + L.L3)) _]
              rw [mul_assoc ((L.L1 + L.L2) * (L.L1 * (L.L2 + L.L3))) _ (L.L2 + L.L3)]
              rw [← mul_assoc (L.L1 + L.L2) L.L1 (L.L2 + L.L3)]
              rw [mul_assoc ((L.L1 + L.L2) * L.L1) (L.L2 + L.L3) _]
              have hInner : ∀ (S Q : F), (S * Q) * S = (S * S) * Q := by
                intro S Q
                rw [mul_comm (S * Q) S, ← mul_assoc S S Q]
              rw [hInner (L.L2 + L.L3) _]
        _ = ((L.L1 + L.L2) * L.L1) * ((L.L2 + L.L3) * ((L.L3 * (u - i3)) * (L.L3 * (u - i3)))) := by
              rw [mul_div_cancel_left _ hSq23]
        _ = ((L.L1 * L.L3) * (((L.L1 + L.L2) * L.L3) * ((u - i3) * (u - i3)))) * (L.L2 + L.L3) := by
              have hProd : (L.L3 * (u - i3)) * (L.L3 * (u - i3)) =
                  (L.L3 * L.L3) * ((u - i3) * (u - i3)) := by rw [mul_mul_mul_comm]
              rw [hProd]
              rw [mul_comm (L.L2 + L.L3) _, ← mul_assoc ((L.L1 + L.L2) * L.L1) _ (L.L2 + L.L3)]
              have hCore : ((L.L1 + L.L2) * L.L1) * ((L.L3 * L.L3) * ((u - i3) * (u - i3))) =
                  (L.L1 * L.L3) * (((L.L1 + L.L2) * L.L3) * ((u - i3) * (u - i3))) := by
                rw [← mul_assoc ((L.L1 + L.L2) * L.L1) (L.L3 * L.L3) _]
                rw [mul_comm (L.L1 + L.L2) L.L1, mul_mul_mul_comm L.L1 (L.L1 + L.L2) L.L3 L.L3]
                rw [mul_assoc (L.L1 * L.L3) ((L.L1 + L.L2) * L.L3) _]
              rw [hCore]
    rw [hNum]
    apply (eq_div_iff_mul_eq (mul_ne_zero hDenNe hTotNe)).mpr
    calc
      (((L.L1 + L.L2) * (L.L2 + L.L3)) * m137_ind3TotalL L) *
        ((((L.L1 * L.L3) * (((L.L1 + L.L2) * L.L3) * sq (u - i3))) /
          ((L.L1 + L.L2) * (L.L2 + L.L3))) / m137_ind3TotalL L)
        = ((L.L1 + L.L2) * (L.L2 + L.L3)) *
          (m137_ind3TotalL L *
            ((((L.L1 * L.L3) * (((L.L1 + L.L2) * L.L3) * sq (u - i3))) /
              ((L.L1 + L.L2) * (L.L2 + L.L3))) / m137_ind3TotalL L)) := by rw [mul_assoc]
      _ = ((L.L1 * L.L3) * (((L.L1 + L.L2) * L.L3) * sq (u - i3))) := by
          rw [mul_div_cancel_left _ hTotNe, mul_div_cancel_left _ hDenNe]

  have hFac2 := (m137_magnetic_free_energy_factorization L { i1 := 0, i2 := 0, i3 := 0 }
    ((L.L1 * i1 + L.L2 * w) / (L.L1 + L.L2)) w i1 w hL1 hL2 hL3).2.2.2
  have hGap12 : (L.L1 * i1 + L.L2 * w) / (L.L1 + L.L2) - w =
      (L.L1 * (i1 - w)) / (L.L1 + L.L2) := by
    apply (eq_div_iff_mul_eq h12ne).mpr
    rw [mul_sub, mul_div_cancel_left _ h12ne, add_mul, mul_sub]
    rw [sub_eq_add_neg, neg_add, add_add_add_comm, add_neg_cancel, add_zero, ← sub_eq_add_neg]
  have hStep12 : m137_ind3TwoFreeE L (m137_commute12 L { i1 := i1, i2 := w, i3 := w }) =
      m137_kappaL L * m137_ind3TwoFreeE L { i1 := i1, i2 := w, i3 := w } := by
    dsimp only [m137_commute12]
    rw [hFac2.1, hFac2.2, hGap12, m137_sq_div _ h12ne]
    dsimp only [m137_kappaL]
    rw [m137_div_mul_div _ _ hDenNe hTotNe]
    have hNum : ((L.L1 + L.L2) * L.L3) * (sq (L.L1 * (i1 - w)) / sq (L.L1 + L.L2)) =
        ((L.L1 * L.L3) * ((L.L1 * (L.L2 + L.L3)) * sq (i1 - w))) /
          ((L.L1 + L.L2) * (L.L2 + L.L3)) := by
      apply (eq_div_iff_mul_eq hDenNe).mpr
      have hSq12 : (L.L1 + L.L2) * (L.L1 + L.L2) ≠ 0 := mul_ne_zero h12ne h12ne
      apply eq_of_mul_right_cancel h12ne
      dsimp only [sq]
      calc
        (((L.L1 + L.L2) * (L.L2 + L.L3)) *
          (((L.L1 + L.L2) * L.L3) *
            (((L.L1 * (i1 - w)) * (L.L1 * (i1 - w))) / ((L.L1 + L.L2) * (L.L1 + L.L2))))) * (L.L1 + L.L2)
          = ((L.L2 + L.L3) * L.L3) * ((L.L1 + L.L2) *
              (((L.L1 + L.L2) * (L.L1 + L.L2)) *
                (((L.L1 * (i1 - w)) * (L.L1 * (i1 - w))) / ((L.L1 + L.L2) * (L.L1 + L.L2))))) := by
              rw [mul_comm (L.L1 + L.L2) (L.L2 + L.L3)]
              rw [mul_mul_mul_comm (L.L2 + L.L3) (L.L1 + L.L2) ((L.L1 + L.L2) * L.L3) _]
              rw [mul_comm (L.L1 + L.L2) L.L3]
              rw [mul_assoc ((L.L2 + L.L3) * (L.L3 * (L.L1 + L.L2))) _ (L.L1 + L.L2)]
              rw [← mul_assoc (L.L2 + L.L3) L.L3 (L.L1 + L.L2)]
              rw [mul_assoc ((L.L2 + L.L3) * L.L3) (L.L1 + L.L2) _]
              have hInner : ∀ (S Q : F), (S * Q) * S = (S * S) * Q := by
                intro S Q
                rw [mul_comm (S * Q) S, ← mul_assoc S S Q]
              rw [hInner (L.L1 + L.L2) _]
        _ = ((L.L2 + L.L3) * L.L3) * ((L.L1 + L.L2) * ((L.L1 * (i1 - w)) * (L.L1 * (i1 - w)))) := by
              rw [mul_div_cancel_left _ hSq12]
        _ = ((L.L1 * L.L3) * ((L.L1 * (L.L2 + L.L3)) * ((i1 - w) * (i1 - w)))) * (L.L1 + L.L2) := by
              have hProd : (L.L1 * (i1 - w)) * (L.L1 * (i1 - w)) =
                  (L.L1 * L.L1) * ((i1 - w) * (i1 - w)) := by rw [mul_mul_mul_comm]
              rw [hProd]
              rw [mul_comm (L.L1 + L.L2) _, ← mul_assoc ((L.L2 + L.L3) * L.L3) _ (L.L1 + L.L2)]
              have hCore : ((L.L2 + L.L3) * L.L3) * ((L.L1 * L.L1) * ((i1 - w) * (i1 - w))) =
                  (L.L1 * L.L3) * ((L.L1 * (L.L2 + L.L3)) * ((i1 - w) * (i1 - w))) := by
                rw [← mul_assoc ((L.L2 + L.L3) * L.L3) (L.L1 * L.L1) _]
                rw [mul_mul_mul_comm (L.L2 + L.L3) L.L3 L.L1 L.L1]
                rw [mul_comm (L.L2 + L.L3) L.L1, mul_comm L.L3 L.L1]
                rw [mul_comm (L.L1 * (L.L2 + L.L3)) (L.L1 * L.L3)]
                rw [mul_assoc (L.L1 * L.L3) (L.L1 * (L.L2 + L.L3)) _]
              rw [hCore]
    rw [hNum]
    apply (eq_div_iff_mul_eq (mul_ne_zero hDenNe hTotNe)).mpr
    calc
      (((L.L1 + L.L2) * (L.L2 + L.L3)) * m137_ind3TotalL L) *
        ((((L.L1 * L.L3) * ((L.L1 * (L.L2 + L.L3)) * sq (i1 - w))) /
          ((L.L1 + L.L2) * (L.L2 + L.L3))) / m137_ind3TotalL L)
        = ((L.L1 + L.L2) * (L.L2 + L.L3)) *
          (m137_ind3TotalL L *
            ((((L.L1 * L.L3) * ((L.L1 * (L.L2 + L.L3)) * sq (i1 - w))) /
              ((L.L1 + L.L2) * (L.L2 + L.L3))) / m137_ind3TotalL L)) := by rw [mul_assoc]
      _ = ((L.L1 * L.L3) * ((L.L1 * (L.L2 + L.L3)) * sq (i1 - w))) := by
          rw [mul_div_cancel_left _ hTotNe, mul_div_cancel_left _ hDenNe]

  have hKapPos : (0 : F) < m137_kappaL L :=
    div_pos (m137_pos_mul_pos hL1 hL3) hDenPos
  have hOneSub : 1 - m137_kappaL L = (L.L2 * m137_ind3TotalL L) / ((L.L1 + L.L2) * (L.L2 + L.L3)) := by
    dsimp only [m137_kappaL, m137_ind3TotalL]
    apply (eq_div_iff_mul_eq hDenNe).mpr
    rw [mul_sub, mul_one, mul_div_cancel_left _ hDenNe]
    calc
      (L.L1 + L.L2) * (L.L2 + L.L3) - L.L1 * L.L3
        = (L.L1 * L.L2 + L.L1 * L.L3) + (L.L2 * L.L2 + L.L2 * L.L3) - L.L1 * L.L3 := by
            rw [add_mul, mul_add, mul_add]
      _ = (L.L1 * L.L2 + (L.L2 * L.L2 + L.L2 * L.L3)) + L.L1 * L.L3 - L.L1 * L.L3 := by
            rw [add_assoc (L.L1 * L.L2) (L.L1 * L.L3) _, add_comm (L.L1 * L.L3) _]
            rw [← add_assoc (L.L1 * L.L2) _ (L.L1 * L.L3)]
      _ = L.L1 * L.L2 + (L.L2 * L.L2 + L.L2 * L.L3) := by rw [add_sub_cancel]
      _ = L.L2 * ((L.L1 + L.L2) + L.L3) := by
            rw [mul_add L.L2 (L.L1 + L.L2) L.L3, mul_add L.L2 L.L1 L.L2]
            rw [mul_comm L.L2 L.L1, add_assoc]
  have hKapLtOne : m137_kappaL L < 1 := by
    apply lt_of_sub_pos
    rw [hOneSub]
    exact div_pos (m137_pos_mul_pos hL2 hTotPos) hDenPos
  exact ⟨hStep23, hStep12, hKapPos, hKapLtOne, hOneSub⟩

private theorem m137_sched_merged_and_flux {F : Type u} [OrderedField F]
    (L : m137_Ind3Ladder F) (s : m137_Ind3State F)
    (hL1 : (0 : F) < L.L1) (hL2 : (0 : F) < L.L2) (hL3 : (0 : F) < L.L3) :
    ∀ (k : Nat),
      m137_ind3TotalPhi L (m137_schedA L k s) = m137_ind3TotalPhi L s ∧
      m137_ind3TotalPhi L (m137_schedB L k s) = m137_ind3TotalPhi L s ∧
      (match m137_isEvenStep k with
       | true => (m137_schedA L k s).i1 = (m137_schedA L k s).i2 ∧ (m137_schedB L k s).i2 = (m137_schedB L k s).i3
       | false => (m137_schedA L k s).i2 = (m137_schedA L k s).i3 ∧ (m137_schedB L k s).i1 = (m137_schedB L k s).i2)
  | 0 => by
      dsimp only [m137_schedA, m137_schedB, m137_isEvenStep]
      have hBase := m137_emergent_ladder_flux_and_step_loss L s hL1 hL2 hL3
      exact ⟨hBase.1, hBase.2.1, ⟨rfl, rfl⟩⟩
  | Nat.succ k => by
      have ih := m137_sched_merged_and_flux L s hL1 hL2 hL3 k
      dsimp only [m137_schedA, m137_schedB, m137_isEvenStep]
      cases m137_isEvenStep k with
      | true =>
          dsimp only
          have hFA := (m137_emergent_ladder_flux_and_step_loss L (m137_schedA L k s) hL1 hL2 hL3).2.1
          have hFB := (m137_emergent_ladder_flux_and_step_loss L (m137_schedB L k s) hL1 hL2 hL3).1
          rw [ih.1] at hFA
          rw [ih.2.1] at hFB
          exact ⟨hFA, hFB, ⟨rfl, rfl⟩⟩
      | false =>
          dsimp only
          have hFA := (m137_emergent_ladder_flux_and_step_loss L (m137_schedA L k s) hL1 hL2 hL3).1
          have hFB := (m137_emergent_ladder_flux_and_step_loss L (m137_schedB L k s) hL1 hL2 hL3).2.1
          rw [ih.1] at hFA
          rw [ih.2.1] at hFB
          exact ⟨hFA, hFB, ⟨rfl, rfl⟩⟩

-- ============================================================================
-- THEOREM 5: ONE-STEP MAGNETIC SPECTRAL COLLAPSE FOR ALL HORIZONS m = k + 1 >= 1
-- ============================================================================
theorem m137_one_step_magnetic_spectral_collapse {F : Type u} [OrderedField F]
    (L : m137_Ind3Ladder F) (s : m137_Ind3State F)
    (hL1 : (0 : F) < L.L1) (hL2 : (0 : F) < L.L2) (hL3 : (0 : F) < L.L3) :
    (0 : F) < m137_kappaL L ∧
    m137_kappaL L < 1 ∧
    1 - m137_kappaL L = (L.L2 * m137_ind3TotalL L) / ((L.L1 + L.L2) * (L.L2 + L.L3)) ∧
    (∀ (k : Nat),
      m137_ind3TwoFreeE L (m137_schedA L (Nat.succ k) s) =
        m137_kappaL L * m137_ind3TwoFreeE L (m137_schedA L k s) ∧
      m137_ind3TwoFreeE L (m137_schedB L (Nat.succ k) s) =
        m137_kappaL L * m137_ind3TwoFreeE L (m137_schedB L k s) ∧
      m137_ind3TwoFreeE L (m137_schedA L k s) =
        m137_powF (m137_kappaL L) k * m137_ind3TwoFreeE L (m137_commute12 L s) ∧
      m137_ind3TwoFreeE L (m137_schedB L k s) =
        m137_powF (m137_kappaL L) k * m137_ind3TwoFreeE L (m137_commute23 L s)) := by
  have hBnd := (m137_merged_pair_spectral_step L 0 0 0 0 hL1 hL2 hL3).2.2
  have hStep : ∀ (k : Nat),
      m137_ind3TwoFreeE L (m137_schedA L (Nat.succ k) s) =
        m137_kappaL L * m137_ind3TwoFreeE L (m137_schedA L k s) ∧
      m137_ind3TwoFreeE L (m137_schedB L (Nat.succ k) s) =
        m137_kappaL L * m137_ind3TwoFreeE L (m137_schedB L k s) := by
    intro k
    have hShape := (m137_sched_merged_and_flux L s hL1 hL2 hL3 k).2.2
    dsimp only [m137_schedA, m137_schedB]
    cases hk : m137_isEvenStep k with
    | true =>
        rw [hk] at hShape
        dsimp only at hShape ⊢
        have hAeq : m137_schedA L k s =
            { i1 := (m137_schedA L k s).i1, i2 := (m137_schedA L k s).i1, i3 := (m137_schedA L k s).i3 } := by
          cases hA : m137_schedA L k s with
          | mk a1 a2 a3 =>
              rw [hA] at hShape
              dsimp only at hShape ⊢
              rw [hShape.1]
        have hBeq : m137_schedB L k s =
            { i1 := (m137_schedB L k s).i1, i2 := (m137_schedB L k s).i2, i3 := (m137_schedB L k s).i2 } := by
          cases hB : m137_schedB L k s with
          | mk b1 b2 b3 =>
              rw [hB] at hShape
              dsimp only at hShape ⊢
              rw [hShape.2]
        have hCol := m137_merged_pair_spectral_step L
          (m137_schedA L k s).i1 (m137_schedA L k s).i3 (m137_schedB L k s).i1 (m137_schedB L k s).i2 hL1 hL2 hL3
        have h1 := hCol.1
        have h2 := hCol.2.1
        rw [← hAeq] at h1
        rw [← hBeq] at h2
        exact ⟨h1, h2⟩
    | false =>
        rw [hk] at hShape
        dsimp only at hShape ⊢
        have hAeq : m137_schedA L k s =
            { i1 := (m137_schedA L k s).i1, i2 := (m137_schedA L k s).i2, i3 := (m137_schedA L k s).i2 } := by
          cases hA : m137_schedA L k s with
          | mk a1 a2 a3 =>
              rw [hA] at hShape
              dsimp only at hShape ⊢
              rw [hShape.1]
        have hBeq : m137_schedB L k s =
            { i1 := (m137_schedB L k s).i1, i2 := (m137_schedB L k s).i1, i3 := (m137_schedB L k s).i3 } := by
          cases hB : m137_schedB L k s with
          | mk b1 b2 b3 =>
              rw [hB] at hShape
              dsimp only at hShape ⊢
              rw [hShape.2]
        have hCol := m137_merged_pair_spectral_step L
          (m137_schedB L k s).i1 (m137_schedB L k s).i3 (m137_schedA L k s).i1 (m137_schedA L k s).i2 hL1 hL2 hL3
        have h1 := hCol.2.1
        have h2 := hCol.1
        rw [← hAeq] at h1
        rw [← hBeq] at h2
        exact ⟨h1, h2⟩
  have hClosed : ∀ (k : Nat),
      m137_ind3TwoFreeE L (m137_schedA L k s) =
        m137_powF (m137_kappaL L) k * m137_ind3TwoFreeE L (m137_commute12 L s) ∧
      m137_ind3TwoFreeE L (m137_schedB L k s) =
        m137_powF (m137_kappaL L) k * m137_ind3TwoFreeE L (m137_commute23 L s) := by
    intro k
    induction k with
    | zero =>
        dsimp only [m137_schedA, m137_schedB, m137_powF]
        rw [one_mul, one_mul]
        exact ⟨rfl, rfl⟩
    | succ k ih =>
        have hs := hStep k
        dsimp only [m137_powF]
        rw [hs.1, hs.2, ih.1, ih.2, ← mul_assoc, ← mul_assoc]
        exact ⟨rfl, rfl⟩
  exact ⟨hBnd.1, hBnd.2.1, hBnd.2.2, fun k => ⟨(hStep k).1, (hStep k).2, (hClosed k).1, (hClosed k).2⟩⟩

-- ============================================================================
-- THEOREM 6: ALL-HORIZON NON-COMMUTATIVE GREEDY FLUX ENERGY COMMUTATOR
-- ============================================================================
theorem m137_all_horizon_greedy_flux_commutator {F : Type u} [OrderedField F]
    (L : m137_Ind3Ladder F) (s : m137_Ind3State F)
    (hL1 : (0 : F) < L.L1) (hL2 : (0 : F) < L.L2) (hL3 : (0 : F) < L.L3) :
    ∀ (k : Nat),
      m137_ind3TwoE L (m137_schedA L k s) - m137_ind3TwoE L (m137_schedB L k s) =
        m137_powF (m137_kappaL L) k * (m137_twoLoss23 L s - m137_twoLoss12 L s) := by
  have hCollapse := (m137_one_step_magnetic_spectral_collapse L s hL1 hL2 hL3).2.2.2
  have hFac := m137_magnetic_free_energy_factorization L s 0 0 0 0 hL1 hL2 hL3
  have hSubCommon : ∀ (X Y Z : F), (X - Z) - (Y - Z) = X - Y := by
    intro X Y Z
    rw [sub_eq_add_neg (X - Z) (Y - Z), sub_eq_add_neg X Z, sub_eq_add_neg Y Z]
    rw [neg_add, neg_neg, add_add_add_comm, neg_add_cancel, add_zero, ← sub_eq_add_neg]
  intro k
  have hPhi := m137_sched_merged_and_flux L s hL1 hL2 hL3 k
  have hDiffFree : m137_ind3TwoE L (m137_schedA L k s) - m137_ind3TwoE L (m137_schedB L k s) =
      m137_ind3TwoFreeE L (m137_schedA L k s) - m137_ind3TwoFreeE L (m137_schedB L k s) := by
    dsimp only [m137_ind3TwoFreeE]
    rw [hPhi.1, hPhi.2.1, hSubCommon]
  rw [hDiffFree, (hCollapse k).2.2.1, (hCollapse k).2.2.2, ← mul_sub]
  have hFree12 : m137_ind3TwoFreeE L (m137_commute12 L s) = m137_ind3TwoFreeE L s - m137_twoLoss12 L s := by
    rw [← hFac.2.1]
    rw [sub_eq_add_neg (m137_ind3TwoFreeE L s) (m137_ind3TwoFreeE L s - _)]
    rw [sub_eq_add_neg (m137_ind3TwoFreeE L s) (m137_ind3TwoFreeE L (m137_commute12 L s)), neg_add, neg_neg]
    rw [← add_assoc, add_neg_cancel, zero_add]
  have hFree23 : m137_ind3TwoFreeE L (m137_commute23 L s) = m137_ind3TwoFreeE L s - m137_twoLoss23 L s := by
    rw [← hFac.2.2.1]
    rw [sub_eq_add_neg (m137_ind3TwoFreeE L s) (m137_ind3TwoFreeE L s - _)]
    rw [sub_eq_add_neg (m137_ind3TwoFreeE L s) (m137_ind3TwoFreeE L (m137_commute23 L s)), neg_add, neg_neg]
    rw [← add_assoc, add_neg_cancel, zero_add]
  rw [hFree12, hFree23]
  have hFlip : ∀ (F0 A B : F), (F0 - A) - (F0 - B) = B - A := by
    intro F0 A B
    rw [sub_eq_add_neg (F0 - A) (F0 - B), sub_eq_add_neg F0 A, sub_eq_add_neg F0 B]
    rw [neg_add, neg_neg, add_add_add_comm, add_neg_cancel, zero_add, add_comm, ← sub_eq_add_neg]
  rw [hFlip]

-- ============================================================================
-- THEOREM 7: ZERO HORIZON CROSSOVER — GREEDY FIRST COMMUTATION WINS GLOBALLY
-- ============================================================================
theorem m137_greedy_flux_dominates_all_horizons {F : Type u} [OrderedField F]
    (L : m137_Ind3Ladder F) (s : m137_Ind3State F)
    (hL1 : (0 : F) < L.L1) (hL2 : (0 : F) < L.L2) (hL3 : (0 : F) < L.L3)
    (k : Nat) :
    (m137_twoLoss12 L s < m137_twoLoss23 L s →
      m137_ind3TwoE L (m137_schedB L k s) < m137_ind3TwoE L (m137_schedA L k s) ∧
      (m137_ind3TwoE L s - m137_ind3TwoE L (m137_schedA L k s)) <
        (m137_ind3TwoE L s - m137_ind3TwoE L (m137_schedB L k s))) ∧
    (m137_twoLoss23 L s < m137_twoLoss12 L s →
      m137_ind3TwoE L (m137_schedA L k s) < m137_ind3TwoE L (m137_schedB L k s) ∧
      (m137_ind3TwoE L s - m137_ind3TwoE L (m137_schedB L k s)) <
        (m137_ind3TwoE L s - m137_ind3TwoE L (m137_schedA L k s))) := by
  have hComm := m137_all_horizon_greedy_flux_commutator L s hL1 hL2 hL3 k
  have hKapPos := (m137_one_step_magnetic_spectral_collapse L s hL1 hL2 hL3).1
  have hPowPos : (0 : F) < m137_powF (m137_kappaL L) k := m137_powF_pos hKapPos k
  have hFlip : ∀ (E0 EA EB : F), (E0 - EB) - (E0 - EA) = EA - EB := by
    intro E0 EA EB
    rw [sub_eq_add_neg (E0 - EB) (E0 - EA), sub_eq_add_neg E0 EB, sub_eq_add_neg E0 EA]
    rw [neg_add, neg_neg, add_add_add_comm, add_neg_cancel, zero_add, add_comm, ← sub_eq_add_neg]
  constructor
  · intro h12lt23
    have hDiffPos : (0 : F) < m137_ind3TwoE L (m137_schedA L k s) - m137_ind3TwoE L (m137_schedB L k s) := by
      rw [hComm]
      exact m137_pos_mul_pos hPowPos (sub_pos_of_lt h12lt23)
    have hELt : m137_ind3TwoE L (m137_schedB L k s) < m137_ind3TwoE L (m137_schedA L k s) :=
      lt_of_sub_pos hDiffPos
    have hLossLt : (m137_ind3TwoE L s - m137_ind3TwoE L (m137_schedA L k s)) <
        (m137_ind3TwoE L s - m137_ind3TwoE L (m137_schedB L k s)) := by
      apply lt_of_sub_pos
      rw [hFlip]
      exact hDiffPos
    exact ⟨hELt, hLossLt⟩
  · intro h23lt12
    have hDiffBA : m137_ind3TwoE L (m137_schedB L k s) - m137_ind3TwoE L (m137_schedA L k s) =
        m137_powF (m137_kappaL L) k * (m137_twoLoss12 L s - m137_twoLoss23 L s) := by
      calc
        m137_ind3TwoE L (m137_schedB L k s) - m137_ind3TwoE L (m137_schedA L k s)
          = -(m137_ind3TwoE L (m137_schedA L k s) - m137_ind3TwoE L (m137_schedB L k s)) := by rw [neg_sub]
        _ = -(m137_powF (m137_kappaL L) k * (m137_twoLoss23 L s - m137_twoLoss12 L s)) := by rw [hComm]
        _ = m137_powF (m137_kappaL L) k * (-(m137_twoLoss23 L s - m137_twoLoss12 L s)) := by rw [← mul_neg]
        _ = m137_powF (m137_kappaL L) k * (m137_twoLoss12 L s - m137_twoLoss23 L s) := by rw [neg_sub]
    have hDiffPos : (0 : F) < m137_ind3TwoE L (m137_schedB L k s) - m137_ind3TwoE L (m137_schedA L k s) := by
      rw [hDiffBA]
      exact m137_pos_mul_pos hPowPos (sub_pos_of_lt h23lt12)
    have hELt : m137_ind3TwoE L (m137_schedA L k s) < m137_ind3TwoE L (m137_schedB L k s) :=
      lt_of_sub_pos hDiffPos
    have hLossLt : (m137_ind3TwoE L s - m137_ind3TwoE L (m137_schedB L k s)) <
        (m137_ind3TwoE L s - m137_ind3TwoE L (m137_schedA L k s)) := by
      apply lt_of_sub_pos
      rw [hFlip]
      exact hDiffPos
    exact ⟨hELt, hLossLt⟩

private theorem m137_merged_pair_two_step_contraction {F : Type u} [OrderedField F]
    (L : m137_Ind3Ladder F) (uA zA xB wB : F)
    (h12ne : L.L1 + L.L2 ≠ 0) (h23ne : L.L2 + L.L3 ≠ 0)
    (hPhi : m137_ind3TotalPhi L { i1 := uA, i2 := uA, i3 := zA } =
            m137_ind3TotalPhi L { i1 := xB, i2 := wB, i3 := wB }) :
    let A2 := m137_commute12 L (m137_commute23 L { i1 := uA, i2 := uA, i3 := zA })
    let B2 := m137_commute23 L (m137_commute12 L { i1 := xB, i2 := wB, i3 := wB })
    A2.i1 - B2.i1 = m137_kappaL L * (uA - xB) ∧
    A2.i2 - B2.i2 = m137_kappaL L * (uA - wB) ∧
    A2.i3 - B2.i3 = m137_kappaL L * (zA - wB) := by
  dsimp only [m137_ind3TotalPhi] at hPhi
  have hDenNe : (L.L1 + L.L2) * (L.L2 + L.L3) ≠ 0 := mul_ne_zero h12ne h23ne
  have hKapClear : ∀ (diff : F),
      (m137_kappaL L * diff) * ((L.L1 + L.L2) * (L.L2 + L.L3)) = (L.L1 * L.L3) * diff := by
    intro diff
    dsimp only [m137_kappaL]
    rw [mul_comm _ diff, mul_assoc diff _ _, div_mul_cancel _ hDenNe, mul_comm]

  have hSub23A : L.L2 * uA + L.L3 * zA = ((L.L1 * xB + L.L2 * wB) + L.L3 * wB) - L.L1 * uA := by
    calc
      L.L2 * uA + L.L3 * zA
        = ((L.L1 * uA + L.L2 * uA) + L.L3 * zA) - L.L1 * uA := by
            rw [add_comm (L.L1 * uA) (L.L2 * uA), add_assoc (L.L2 * uA) (L.L1 * uA) (L.L3 * zA)]
            rw [add_comm (L.L1 * uA) (L.L3 * zA), ← add_assoc, add_sub_cancel]
      _ = ((L.L1 * xB + L.L2 * wB) + L.L3 * wB) - L.L1 * uA := by rw [hPhi]
  let wA := (L.L2 * uA + L.L3 * zA) / (L.L2 + L.L3)
  let uB := (L.L1 * xB + L.L2 * wB) / (L.L1 + L.L2)
  have hwA_mul : (L.L2 + L.L3) * wA = ((L.L1 * xB + L.L2 * wB) + L.L3 * wB) - L.L1 * uA := by
    dsimp only [wA]
    rw [mul_div_cancel_left _ h23ne, hSub23A]
  have huB_mul : (L.L1 + L.L2) * uB = L.L1 * xB + L.L2 * wB := by
    dsimp only [uB]
    rw [mul_div_cancel_left _ h12ne]

  have hComp1 : (L.L1 * uA + L.L2 * wA) / (L.L1 + L.L2) - uB = m137_kappaL L * (uA - xB) := by
    apply eq_of_mul_right_cancel hDenNe
    rw [hKapClear (uA - xB), sub_mul]
    have hL1 : ((L.L1 * uA + L.L2 * wA) / (L.L1 + L.L2)) * ((L.L1 + L.L2) * (L.L2 + L.L3)) =
        (L.L2 + L.L3) * (L.L1 * uA) + L.L2 * ((L.L2 + L.L3) * wA) := by
      rw [← mul_assoc _ (L.L1 + L.L2) (L.L2 + L.L3), div_mul_cancel _ h12ne]
      rw [mul_comm _ (L.L2 + L.L3), mul_add]
      rw [mul_comm (L.L2 + L.L3) (L.L2 * wA), mul_assoc L.L2 wA (L.L2 + L.L3)]
      rw [mul_comm wA (L.L2 + L.L3)]
    have hL2 : uB * ((L.L1 + L.L2) * (L.L2 + L.L3)) = (L.L2 + L.L3) * (L.L1 * xB + L.L2 * wB) := by
      rw [← mul_assoc uB (L.L1 + L.L2) (L.L2 + L.L3), mul_comm uB (L.L1 + L.L2), huB_mul, mul_comm]
    rw [hL1, hL2, hwA_mul]
    calc
      ((L.L2 + L.L3) * (L.L1 * uA) + L.L2 * (((L.L1 * xB + L.L2 * wB) + L.L3 * wB) - L.L1 * uA)) -
        (L.L2 + L.L3) * (L.L1 * xB + L.L2 * wB)
        = ((L.L2 * (L.L1 * uA) + L.L3 * (L.L1 * uA)) +
            (L.L2 * ((L.L1 * xB + L.L2 * wB) + L.L3 * wB) - L.L2 * (L.L1 * uA))) -
          (L.L2 * (L.L1 * xB + L.L2 * wB) + L.L3 * (L.L1 * xB + L.L2 * wB)) := by
            rw [add_mul L.L2 L.L3 (L.L1 * uA), mul_sub L.L2 _ (L.L1 * uA)]
            rw [add_mul L.L2 L.L3 (L.L1 * xB + L.L2 * wB)]
      _ = (L.L3 * (L.L1 * uA) + L.L2 * ((L.L1 * xB + L.L2 * wB) + L.L3 * wB)) -
          (L.L2 * (L.L1 * xB + L.L2 * wB) + L.L3 * (L.L1 * xB + L.L2 * wB)) := by
            have hMid : (L.L2 * (L.L1 * uA) + L.L3 * (L.L1 * uA)) +
                (L.L2 * ((L.L1 * xB + L.L2 * wB) + L.L3 * wB) - L.L2 * (L.L1 * uA)) =
                L.L3 * (L.L1 * uA) + L.L2 * ((L.L1 * xB + L.L2 * wB) + L.L3 * wB) := by
              rw [add_comm (L.L2 * (L.L1 * uA)) (L.L3 * (L.L1 * uA))]
              rw [add_assoc (L.L3 * (L.L1 * uA)) (L.L2 * (L.L1 * uA)) _]
              rw [add_comm (L.L2 * (L.L1 * uA)) _, sub_add_cancel]
            rw [hMid]
      _ = (L.L3 * (L.L1 * uA) + (L.L2 * (L.L1 * xB + L.L2 * wB) + L.L2 * (L.L3 * wB))) -
          (L.L2 * (L.L1 * xB + L.L2 * wB) + (L.L3 * (L.L1 * xB) + L.L3 * (L.L2 * wB))) := by
            rw [mul_add L.L2 (L.L1 * xB + L.L2 * wB) (L.L3 * wB)]
            rw [mul_add L.L3 (L.L1 * xB) (L.L2 * wB)]
      _ = L.L3 * (L.L1 * uA) - L.L3 * (L.L1 * xB) := by
            have hSwap : L.L2 * (L.L3 * wB) = L.L3 * (L.L2 * wB) := by
              rw [← mul_assoc, ← mul_assoc, mul_comm L.L2 L.L3]
            rw [hSwap]
            rw [add_comm (L.L3 * (L.L1 * xB)) (L.L3 * (L.L2 * wB))]
            rw [← add_assoc (L.L2 * (L.L1 * xB + L.L2 * wB)) (L.L3 * (L.L2 * wB)) (L.L3 * (L.L1 * xB))]
            rw [add_comm (L.L2 * (L.L1 * xB + L.L2 * wB) + L.L3 * (L.L2 * wB)) (L.L3 * (L.L1 * xB))]
            rw [sub_eq_add_neg, neg_add, add_add_add_comm, add_neg_cancel, add_zero, ← sub_eq_add_neg]
      _ = (L.L1 * L.L3) * (uA - xB) := by
            rw [← mul_sub L.L3 (L.L1 * uA) (L.L1 * xB), ← mul_sub L.L1 uA xB, ← mul_assoc L.L3 L.L1 (uA - xB), mul_comm L.L3 L.L1]

  have hComp2 : (L.L1 * uA + L.L2 * wA) / (L.L1 + L.L2) -
      (L.L2 * uB + L.L3 * wB) / (L.L2 + L.L3) = m137_kappaL L * (uA - wB) := by
    apply eq_of_mul_right_cancel hDenNe
    rw [hKapClear (uA - wB), sub_mul]
    have hL1 : ((L.L1 * uA + L.L2 * wA) / (L.L1 + L.L2)) * ((L.L1 + L.L2) * (L.L2 + L.L3)) =
        (L.L2 + L.L3) * (L.L1 * uA) + L.L2 * ((L.L2 + L.L3) * wA) := by
      rw [← mul_assoc _ (L.L1 + L.L2) (L.L2 + L.L3), div_mul_cancel _ h12ne]
      rw [mul_comm _ (L.L2 + L.L3), mul_add]
      rw [mul_comm (L.L2 + L.L3) (L.L2 * wA), mul_assoc L.L2 wA (L.L2 + L.L3)]
      rw [mul_comm wA (L.L2 + L.L3)]
    have hL2 : ((L.L2 * uB + L.L3 * wB) / (L.L2 + L.L3)) * ((L.L1 + L.L2) * (L.L2 + L.L3)) =
        L.L2 * ((L.L1 + L.L2) * uB) + (L.L1 + L.L2) * (L.L3 * wB) := by
      rw [mul_comm (L.L1 + L.L2) (L.L2 + L.L3)]
      rw [← mul_assoc _ (L.L2 + L.L3) (L.L1 + L.L2), div_mul_cancel _ h23ne]
      rw [mul_comm _ (L.L1 + L.L2), mul_add]
      rw [mul_comm (L.L1 + L.L2) (L.L2 * uB), mul_assoc L.L2 uB (L.L1 + L.L2)]
      rw [mul_comm uB (L.L1 + L.L2)]
    rw [hL1, hL2, hwA_mul, huB_mul]
    calc
      ((L.L2 + L.L3) * (L.L1 * uA) + L.L2 * (((L.L1 * xB + L.L2 * wB) + L.L3 * wB) - L.L1 * uA)) -
        (L.L2 * (L.L1 * xB + L.L2 * wB) + (L.L1 + L.L2) * (L.L3 * wB))
        = (L.L3 * (L.L1 * uA) + (L.L2 * (L.L1 * xB + L.L2 * wB) + L.L2 * (L.L3 * wB))) -
          ((L.L2 * (L.L1 * xB + L.L2 * wB) + L.L2 * (L.L3 * wB)) + L.L1 * (L.L3 * wB)) := by
            rw [add_mul L.L2 L.L3 (L.L1 * uA), mul_sub L.L2 _ (L.L1 * uA)]
            have hMid : (L.L2 * (L.L1 * uA) + L.L3 * (L.L1 * uA)) +
                (L.L2 * ((L.L1 * xB + L.L2 * wB) + L.L3 * wB) - L.L2 * (L.L1 * uA)) =
                L.L3 * (L.L1 * uA) + L.L2 * ((L.L1 * xB + L.L2 * wB) + L.L3 * wB) := by
              rw [add_comm (L.L2 * (L.L1 * uA)) (L.L3 * (L.L1 * uA))]
              rw [add_assoc (L.L3 * (L.L1 * uA)) (L.L2 * (L.L1 * uA)) _]
              rw [add_comm (L.L2 * (L.L1 * uA)) _, sub_add_cancel]
            rw [hMid, mul_add L.L2 (L.L1 * xB + L.L2 * wB) (L.L3 * wB)]
            rw [add_mul L.L1 L.L2 (L.L3 * wB), add_comm (L.L1 * (L.L3 * wB)) (L.L2 * (L.L3 * wB))]
            rw [← add_assoc (L.L2 * (L.L1 * xB + L.L2 * wB)) (L.L2 * (L.L3 * wB)) (L.L1 * (L.L3 * wB))]
      _ = L.L3 * (L.L1 * uA) - L.L1 * (L.L3 * wB) := by
            rw [add_comm (L.L2 * (L.L1 * xB + L.L2 * wB) + L.L2 * (L.L3 * wB)) (L.L1 * (L.L3 * wB))]
            rw [sub_eq_add_neg, neg_add, add_add_add_comm, add_neg_cancel, add_zero, ← sub_eq_add_neg]
      _ = (L.L1 * L.L3) * (uA - wB) := by
            have h1 : L.L3 * (L.L1 * uA) = (L.L1 * L.L3) * uA := by
              rw [← mul_assoc, mul_comm L.L3 L.L1]
            have h2 : L.L1 * (L.L3 * wB) = (L.L1 * L.L3) * wB := by rw [← mul_assoc]
            rw [h1, h2, ← mul_sub]

  have hSub12B : L.L1 * xB + L.L2 * wB = ((L.L1 * uA + L.L2 * uA) + L.L3 * zA) - L.L3 * wB := by
    calc
      L.L1 * xB + L.L2 * wB
        = ((L.L1 * xB + L.L2 * wB) + L.L3 * wB) - L.L3 * wB := by rw [add_sub_cancel]
      _ = ((L.L1 * uA + L.L2 * uA) + L.L3 * zA) - L.L3 * wB := by rw [← hPhi]
  have hwA_direct : (L.L2 + L.L3) * wA = L.L2 * uA + L.L3 * zA := by
    dsimp only [wA]
    rw [mul_div_cancel_left _ h23ne]
  have huB_alt : (L.L1 + L.L2) * uB = ((L.L1 * uA + L.L2 * uA) + L.L3 * zA) - L.L3 * wB := by
    rw [huB_mul, hSub12B]
  have hComp3 : wA - (L.L2 * uB + L.L3 * wB) / (L.L2 + L.L3) = m137_kappaL L * (zA - wB) := by
    apply eq_of_mul_right_cancel hDenNe
    rw [hKapClear (zA - wB), sub_mul]
    have hL1 : wA * ((L.L1 + L.L2) * (L.L2 + L.L3)) = (L.L1 + L.L2) * (L.L2 * uA + L.L3 * zA) := by
      rw [mul_comm (L.L1 + L.L2) (L.L2 + L.L3), ← mul_assoc wA (L.L2 + L.L3) (L.L1 + L.L2)]
      rw [mul_comm wA (L.L2 + L.L3), hwA_direct, mul_comm]
    have hL2 : ((L.L2 * uB + L.L3 * wB) / (L.L2 + L.L3)) * ((L.L1 + L.L2) * (L.L2 + L.L3)) =
        L.L2 * ((L.L1 + L.L2) * uB) + (L.L1 + L.L2) * (L.L3 * wB) := by
      rw [mul_comm (L.L1 + L.L2) (L.L2 + L.L3)]
      rw [← mul_assoc _ (L.L2 + L.L3) (L.L1 + L.L2), div_mul_cancel _ h23ne]
      rw [mul_comm _ (L.L1 + L.L2), mul_add]
      rw [mul_comm (L.L1 + L.L2) (L.L2 * uB), mul_assoc L.L2 uB (L.L1 + L.L2)]
      rw [mul_comm uB (L.L1 + L.L2)]
    rw [hL1, hL2, huB_alt]
    calc
      (L.L1 + L.L2) * (L.L2 * uA + L.L3 * zA) -
        (L.L2 * (((L.L1 * uA + L.L2 * uA) + L.L3 * zA) - L.L3 * wB) + (L.L1 + L.L2) * (L.L3 * wB))
        = (L.L1 * (L.L2 * uA + L.L3 * zA) + L.L2 * (L.L2 * uA + L.L3 * zA)) -
          ((L.L2 * ((L.L1 * uA + L.L2 * uA) + L.L3 * zA) - L.L2 * (L.L3 * wB)) +
            (L.L1 * (L.L3 * wB) + L.L2 * (L.L3 * wB))) := by
            rw [add_mul L.L1 L.L2 (L.L2 * uA + L.L3 * zA)]
            rw [mul_sub L.L2 _ (L.L3 * wB), add_mul L.L1 L.L2 (L.L3 * wB)]
      _ = ((L.L1 * (L.L2 * uA) + L.L1 * (L.L3 * zA)) + (L.L2 * (L.L2 * uA) + L.L2 * (L.L3 * zA))) -
          (L.L2 * ((L.L1 * uA + L.L2 * uA) + L.L3 * zA) + L.L1 * (L.L3 * wB)) := by
            rw [mul_add L.L1 (L.L2 * uA) (L.L3 * zA), mul_add L.L2 (L.L2 * uA) (L.L3 * zA)]
            have hSubAdd : (L.L2 * ((L.L1 * uA + L.L2 * uA) + L.L3 * zA) - L.L2 * (L.L3 * wB)) +
                (L.L1 * (L.L3 * wB) + L.L2 * (L.L3 * wB)) =
                L.L2 * ((L.L1 * uA + L.L2 * uA) + L.L3 * zA) + L.L1 * (L.L3 * wB) := by
              rw [add_comm (L.L1 * (L.L3 * wB)) (L.L2 * (L.L3 * wB))]
              rw [← add_assoc _ (L.L2 * (L.L3 * wB)) (L.L1 * (L.L3 * wB)), sub_add_cancel]
            rw [hSubAdd]
      _ = (L.L1 * (L.L3 * zA) + L.L2 * ((L.L1 * uA + L.L2 * uA) + L.L3 * zA)) -
          (L.L2 * ((L.L1 * uA + L.L2 * uA) + L.L3 * zA) + L.L1 * (L.L3 * wB)) := by
            have hRearr : (L.L1 * (L.L2 * uA) + L.L1 * (L.L3 * zA)) +
                (L.L2 * (L.L2 * uA) + L.L2 * (L.L3 * zA)) =
                L.L1 * (L.L3 * zA) + L.L2 * ((L.L1 * uA + L.L2 * uA) + L.L3 * zA) := by
              have hL1L2 : L.L1 * (L.L2 * uA) = L.L2 * (L.L1 * uA) := by
                rw [← mul_assoc, ← mul_assoc, mul_comm L.L1 L.L2]
              rw [hL1L2, mul_add L.L2 (L.L1 * uA + L.L2 * uA) (L.L3 * zA), mul_add L.L2 (L.L1 * uA) (L.L2 * uA)]
              rw [add_comm (L.L2 * (L.L1 * uA)) (L.L1 * (L.L3 * zA))]
              rw [add_assoc (L.L1 * (L.L3 * zA)) (L.L2 * (L.L1 * uA)) _]
              rw [← add_assoc (L.L2 * (L.L1 * uA)) (L.L2 * (L.L2 * uA)) (L.L2 * (L.L3 * zA))]
            rw [hRearr]
      _ = L.L1 * (L.L3 * zA) - L.L1 * (L.L3 * wB) := by
            rw [add_comm (L.L2 * ((L.L1 * uA + L.L2 * uA) + L.L3 * zA)) (L.L1 * (L.L3 * wB))]
            rw [sub_eq_add_neg, neg_add, add_add_add_comm, add_neg_cancel, add_zero, ← sub_eq_add_neg]
      _ = (L.L1 * L.L3) * (zA - wB) := by
            rw [← mul_assoc, ← mul_assoc, ← mul_sub]
  dsimp only [m137_commute12, m137_commute23]
  exact ⟨hComp1, hComp2, hComp3⟩

-- ============================================================================
-- THEOREM 8: DISSIPATIVE MAGNETIC ARTIN BRAID ANOMALY & TWO-STEP CONTRACTION
-- ============================================================================
theorem m137_dissipative_magnetic_artin_braid_anomaly {F : Type u} [OrderedField F]
    (L : m137_Ind3Ladder F) (s : m137_Ind3State F)
    (hL1 : (0 : F) < L.L1) (hL2 : (0 : F) < L.L2) (hL3 : (0 : F) < L.L3) :
    (∀ (k : Nat),
      (m137_schedA L (Nat.succ (Nat.succ k)) s).i1 - (m137_schedB L (Nat.succ (Nat.succ k)) s).i1 =
        m137_kappaL L * ((m137_schedA L k s).i1 - (m137_schedB L k s).i1) ∧
      (m137_schedA L (Nat.succ (Nat.succ k)) s).i2 - (m137_schedB L (Nat.succ (Nat.succ k)) s).i2 =
        m137_kappaL L * ((m137_schedA L k s).i2 - (m137_schedB L k s).i2) ∧
      (m137_schedA L (Nat.succ (Nat.succ k)) s).i3 - (m137_schedB L (Nat.succ (Nat.succ k)) s).i3 =
        m137_kappaL L * ((m137_schedA L k s).i3 - (m137_schedB L k s).i3)) ∧
    (m137_commute12 L s ≠ m137_commute23 L s →
      m137_commute12 L (m137_commute23 L (m137_commute12 L s)) ≠
        m137_commute23 L (m137_commute12 L (m137_commute23 L s))) := by
  have h12ne : L.L1 + L.L2 ≠ 0 := ne_of_gt (add_pos hL1 hL2)
  have h23ne : L.L2 + L.L3 ≠ 0 := ne_of_gt (add_pos hL2 hL3)
  have hRec : ∀ (k : Nat),
      (m137_schedA L (Nat.succ (Nat.succ k)) s).i1 - (m137_schedB L (Nat.succ (Nat.succ k)) s).i1 =
        m137_kappaL L * ((m137_schedA L k s).i1 - (m137_schedB L k s).i1) ∧
      (m137_schedA L (Nat.succ (Nat.succ k)) s).i2 - (m137_schedB L (Nat.succ (Nat.succ k)) s).i2 =
        m137_kappaL L * ((m137_schedA L k s).i2 - (m137_schedB L k s).i2) ∧
      (m137_schedA L (Nat.succ (Nat.succ k)) s).i3 - (m137_schedB L (Nat.succ (Nat.succ k)) s).i3 =
        m137_kappaL L * ((m137_schedA L k s).i3 - (m137_schedB L k s).i3) := by
    intro k
    have hInv := m137_sched_merged_and_flux L s hL1 hL2 hL3 k
    have hPeq : m137_ind3TotalPhi L (m137_schedA L k s) = m137_ind3TotalPhi L (m137_schedB L k s) := by
      rw [hInv.1, hInv.2.1]
    have hShape := hInv.2.2
    dsimp only [m137_schedA, m137_schedB, m137_isEvenStep]
    cases hk : m137_isEvenStep k with
    | true =>
        rw [hk] at hShape
        dsimp only at hShape ⊢
        have hAeq : m137_schedA L k s =
            { i1 := (m137_schedA L k s).i1, i2 := (m137_schedA L k s).i1, i3 := (m137_schedA L k s).i3 } := by
          cases hA : m137_schedA L k s with
          | mk a1 a2 a3 =>
              rw [hA] at hShape
              dsimp only at hShape ⊢
              rw [hShape.1]
        have hBeq : m137_schedB L k s =
            { i1 := (m137_schedB L k s).i1, i2 := (m137_schedB L k s).i2, i3 := (m137_schedB L k s).i2 } := by
          cases hB : m137_schedB L k s with
          | mk b1 b2 b3 =>
              rw [hB] at hShape
              dsimp only at hShape ⊢
              rw [hShape.2]
        have hPsub : m137_ind3TotalPhi L { i1 := (m137_schedA L k s).i1, i2 := (m137_schedA L k s).i1, i3 := (m137_schedA L k s).i3 } =
            m137_ind3TotalPhi L { i1 := (m137_schedB L k s).i1, i2 := (m137_schedB L k s).i2, i3 := (m137_schedB L k s).i2 } := by
          rw [← hAeq, ← hBeq, hPeq]
        have hRes := m137_merged_pair_two_step_contraction L
          (m137_schedA L k s).i1 (m137_schedA L k s).i3 (m137_schedB L k s).i1 (m137_schedB L k s).i2 h12ne h23ne hPsub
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
        have hAeq : m137_schedA L k s =
            { i1 := (m137_schedA L k s).i1, i2 := (m137_schedA L k s).i2, i3 := (m137_schedA L k s).i2 } := by
          cases hA : m137_schedA L k s with
          | mk a1 a2 a3 =>
              rw [hA] at hShape
              dsimp only at hShape ⊢
              rw [hShape.1]
        have hBeq : m137_schedB L k s =
            { i1 := (m137_schedB L k s).i1, i2 := (m137_schedB L k s).i1, i3 := (m137_schedB L k s).i3 } := by
          cases hB : m137_schedB L k s with
          | mk b1 b2 b3 =>
              rw [hB] at hShape
              dsimp only at hShape ⊢
              rw [hShape.2]
        have hPsub : m137_ind3TotalPhi L { i1 := (m137_schedB L k s).i1, i2 := (m137_schedB L k s).i1, i3 := (m137_schedB L k s).i3 } =
            m137_ind3TotalPhi L { i1 := (m137_schedA L k s).i1, i2 := (m137_schedA L k s).i2, i3 := (m137_schedA L k s).i2 } := by
          rw [← hBeq, ← hAeq, hPeq]
        have hRes := m137_merged_pair_two_step_contraction L
          (m137_schedB L k s).i1 (m137_schedB L k s).i3 (m137_schedA L k s).i1 (m137_schedA L k s).i2 h12ne h23ne hPsub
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

  have hNonComm : m137_commute12 L s ≠ m137_commute23 L s →
      m137_commute12 L (m137_commute23 L (m137_commute12 L s)) ≠
        m137_commute23 L (m137_commute12 L (m137_commute23 L s)) := by
    intro hNe1 hEq3
    have hKapNe : m137_kappaL L ≠ 0 :=
      ne_of_gt (m137_one_step_magnetic_spectral_collapse L s hL1 hL2 hL3).1
    have h0 := hRec 0
    dsimp only [m137_schedA, m137_schedB, m137_isEvenStep] at h0
    have hCancelKap : ∀ (a b c d : F), a = b → a - b = m137_kappaL L * (c - d) → c = d := by
      intro a b c d hab hrel
      have h0ab : a - b = 0 := sub_eq_zero_iff.mpr hab
      rw [h0ab] at hrel
      have hcd0 : c - d = 0 := by
        apply eq_of_mul_right_cancel hKapNe
        rw [mul_comm, ← hrel, zero_mul]
      exact sub_eq_zero_iff.mp hcd0
    have hi1 : (m137_commute12 L s).i1 = (m137_commute23 L s).i1 :=
      hCancelKap _ _ _ _ (congrArg m137_Ind3State.i1 hEq3) h0.1
    have hi2 : (m137_commute12 L s).i2 = (m137_commute23 L s).i2 :=
      hCancelKap _ _ _ _ (congrArg m137_Ind3State.i2 hEq3) h0.2.1
    have hi3 : (m137_commute12 L s).i3 = (m137_commute23 L s).i3 :=
      hCancelKap _ _ _ _ (congrArg m137_Ind3State.i3 hEq3) h0.2.2
    have hStateEq : m137_commute12 L s = m137_commute23 L s := by
      cases hA : m137_commute12 L s with
      | mk a1 a2 a3 =>
          cases hB : m137_commute23 L s with
          | mk b1 b2 b3 =>
              rw [hA, hB] at hi1 hi2 hi3
              dsimp only at hi1 hi2 hi3
              rw [hi1, hi2, hi3]
    exact hNe1 hStateEq
  exact ⟨hRec, hNonComm⟩

-- ============================================================================
-- THEOREM 9: MAGNETIC BRAID ISO-LOSS CONE CHARACTERIZATION (IFF)
-- ============================================================================
theorem m137_magnetic_braid_iso_loss_cone_iff {F : Type u} [OrderedField F]
    (L : m137_Ind3Ladder F) (s : m137_Ind3State F)
    (hL1 : (0 : F) < L.L1) (hL2 : (0 : F) < L.L2) (hL3 : (0 : F) < L.L3) :
    m137_ind3TwoE L (m137_commute12 L (m137_commute23 L (m137_commute12 L s))) =
      m137_ind3TwoE L (m137_commute23 L (m137_commute12 L (m137_commute23 L s))) ↔
    m137_twoLoss12 L s = m137_twoLoss23 L s := by
  have hComm := m137_all_horizon_greedy_flux_commutator L s hL1 hL2 hL3 2
  dsimp only [m137_schedA, m137_schedB, m137_isEvenStep] at hComm
  have hKapPos := (m137_one_step_magnetic_spectral_collapse L s hL1 hL2 hL3).1
  have hPowNe : m137_powF (m137_kappaL L) 2 ≠ 0 := ne_of_gt (m137_powF_pos hKapPos 2)
  constructor
  · intro hEq
    have hZero : m137_ind3TwoE L (m137_commute12 L (m137_commute23 L (m137_commute12 L s))) -
        m137_ind3TwoE L (m137_commute23 L (m137_commute12 L (m137_commute23 L s))) = 0 :=
      sub_eq_zero_iff.mpr hEq
    rw [hComm] at hZero
    have hDiffZero : m137_twoLoss23 L s - m137_twoLoss12 L s = 0 := by
      apply eq_of_mul_right_cancel hPowNe
      rw [mul_comm, hZero, zero_mul]
    exact Eq.symm (sub_eq_zero_iff.mp hDiffZero)
  · intro hLossEq
    apply sub_eq_zero_iff.mp
    rw [hComm, sub_eq_zero_iff.mpr (Eq.symm hLossEq), mul_zero]

-- ============================================================================
-- THEOREM 10: RATIONAL 6:2:1 INDUCTANCE ISO-LOSS CONE NON-COMMUTING WITNESS
-- ============================================================================
theorem m137_magnetic_braid_iso_loss_621_witness {F : Type u} [OrderedField F] :
    let L : m137_Ind3Ladder F := { L1 := m137_natF 6, L2 := m137_natF 2, L3 := m137_natF 1 }
    let s : m137_Ind3State F := { i1 := m137_natF 6, i2 := m137_natF 4, i3 := m137_natF 1 }
    m137_twoLoss12 L s = m137_natF 6 ∧
    m137_twoLoss23 L s = m137_natF 6 ∧
    m137_ind3TwoE L (m137_commute12 L (m137_commute23 L (m137_commute12 L s))) =
      m137_ind3TwoE L (m137_commute23 L (m137_commute12 L (m137_commute23 L s))) ∧
    (m137_commute12 L (m137_commute23 L (m137_commute12 L s))).i2 -
      (m137_commute23 L (m137_commute12 L (m137_commute23 L s))).i2 = m137_natF 5 / m137_natF 8 ∧
    m137_commute12 L (m137_commute23 L (m137_commute12 L s)) ≠
      m137_commute23 L (m137_commute12 L (m137_commute23 L s)) := by
  let L : m137_Ind3Ladder F := { L1 := m137_natF 6, L2 := m137_natF 2, L3 := m137_natF 1 }
  let s : m137_Ind3State F := { i1 := m137_natF 6, i2 := m137_natF 4, i3 := m137_natF 1 }
  have hL1 : (0 : F) < m137_natF 6 := m137_natF_succ_pos 5
  have hL2 : (0 : F) < m137_natF 2 := m137_natF_succ_pos 1
  have hL3 : (0 : F) < m137_natF 1 := m137_natF_succ_pos 0
  have h3 : (0 : F) < m137_natF 3 := m137_natF_succ_pos 2
  have h4 : (0 : F) < m137_natF 4 := m137_natF_succ_pos 3
  have h5 : (0 : F) < m137_natF 5 := m137_natF_succ_pos 4
  have h8 : (0 : F) < m137_natF 8 := m137_natF_succ_pos 7
  have h24 : (0 : F) < m137_natF 24 := m137_natF_succ_pos 23

  have h6p2 : (m137_natF 6 : F) + m137_natF 2 = m137_natF 8 := Eq.symm (m137_natF_add 6 2)
  have h2p1 : (m137_natF 2 : F) + m137_natF 1 = m137_natF 3 := Eq.symm (m137_natF_add 2 1)
  have h6m4 : (m137_natF 6 : F) - m137_natF 4 = m137_natF 2 := by
    have hSplit : (m137_natF 6 : F) = m137_natF 4 + m137_natF 2 := m137_natF_add 4 2
    rw [hSplit, add_comm (m137_natF 4) (m137_natF 2), add_sub_cancel]
  have h4m1 : (m137_natF 4 : F) - m137_natF 1 = m137_natF 3 := by
    have hSplit : (m137_natF 4 : F) = m137_natF 1 + m137_natF 3 := m137_natF_add 1 3
    rw [hSplit, add_comm (m137_natF 1) (m137_natF 3), add_sub_cancel]

  have hLoss12 : m137_twoLoss12 L s = m137_natF 6 := by
    dsimp only [L, s, m137_twoLoss12, sq]
    rw [h6p2, h6m4, ← m137_natF_mul 6 2, ← m137_natF_mul 2 2]
    have r12 : (m137_natF (6 * 2) : F) = m137_natF 12 := rfl
    have r4 : (m137_natF (2 * 2) : F) = m137_natF 4 := rfl
    rw [r12, r4, ← m137_natF_mul 12 4]
    have r48 : (m137_natF (12 * 4) : F) = m137_natF 48 := rfl
    rw [r48]
    apply Eq.symm
    apply (eq_div_iff_mul_eq (ne_of_gt h8)).mpr
    rw [← m137_natF_mul 8 6]

  have hLoss23 : m137_twoLoss23 L s = m137_natF 6 := by
    dsimp only [L, s, m137_twoLoss23, sq]
    rw [h2p1, h4m1, ← m137_natF_mul 2 1, ← m137_natF_mul 3 3]
    have r2 : (m137_natF (2 * 1) : F) = m137_natF 2 := rfl
    have r9 : (m137_natF (3 * 3) : F) = m137_natF 9 := rfl
    rw [r2, r9, ← m137_natF_mul 2 9]
    have r18 : (m137_natF (2 * 9) : F) = m137_natF 18 := rfl
    rw [r18]
    apply Eq.symm
    apply (eq_div_iff_mul_eq (ne_of_gt h3)).mpr
    rw [← m137_natF_mul 3 6]

  have hEqE : m137_ind3TwoE L (m137_commute12 L (m137_commute23 L (m137_commute12 L s))) =
      m137_ind3TwoE L (m137_commute23 L (m137_commute12 L (m137_commute23 L s))) := by
    apply (m137_magnetic_braid_iso_loss_cone_iff L s hL1 hL2 hL3).mpr
    rw [hLoss12, hLoss23]

  have hKap621 : m137_kappaL L = m137_natF 1 / m137_natF 4 := by
    dsimp only [L, m137_kappaL]
    rw [h6p2, h2p1, ← m137_natF_mul 6 1, ← m137_natF_mul 8 3]
    have r6 : (m137_natF (6 * 1) : F) = m137_natF 6 := rfl
    have r24 : (m137_natF (8 * 3) : F) = m137_natF 24 := rfl
    rw [r6, r24]
    apply (eq_div_iff_mul_eq (ne_of_gt h4)).mpr
    apply eq_of_mul_right_cancel (ne_of_gt h24)
    calc
      (m137_natF 4 * (m137_natF 6 / m137_natF 24)) * m137_natF 24
        = m137_natF 4 * ((m137_natF 6 / m137_natF 24) * m137_natF 24) := by rw [mul_assoc]
      _ = m137_natF 4 * m137_natF 6 := by rw [div_mul_cancel _ (ne_of_gt h24)]
      _ = m137_natF 1 * m137_natF 24 := by rw [← m137_natF_mul 4 6, ← m137_natF_mul 1 24]

  have hStep1_i2 : (m137_commute12 L s).i2 - (m137_commute23 L s).i2 = m137_natF 5 / m137_natF 2 := by
    dsimp only [L, s, m137_commute12, m137_commute23]
    rw [h6p2, h2p1, ← m137_natF_mul 6 6, ← m137_natF_mul 2 4, ← m137_natF_mul 1 1]
    have r36 : (m137_natF (6 * 6) : F) = m137_natF 36 := rfl
    have r8 : (m137_natF (2 * 4) : F) = m137_natF 8 := rfl
    have r1 : (m137_natF (1 * 1) : F) = m137_natF 1 := rfl
    rw [r36, r8, r1, ← m137_natF_add 36 8, ← m137_natF_add 8 1]
    have r44 : (m137_natF (36 + 8) : F) = m137_natF 44 := rfl
    have r9 : (m137_natF (8 + 1) : F) = m137_natF 9 := rfl
    rw [r44, r9]
    have h44div8 : (m137_natF 44 : F) / m137_natF 8 = m137_natF 11 / m137_natF 2 := by
      apply (eq_div_iff_mul_eq (ne_of_gt hL2)).mpr
      apply eq_of_mul_right_cancel (ne_of_gt h8)
      calc
        (m137_natF 2 * (m137_natF 44 / m137_natF 8)) * m137_natF 8
          = m137_natF 2 * ((m137_natF 44 / m137_natF 8) * m137_natF 8) := by rw [mul_assoc]
        _ = m137_natF 2 * m137_natF 44 := by rw [div_mul_cancel _ (ne_of_gt h8)]
        _ = m137_natF 11 * m137_natF 8 := by rw [← m137_natF_mul 2 44, ← m137_natF_mul 11 8]
    have h9div3 : (m137_natF 9 : F) / m137_natF 3 = m137_natF 6 / m137_natF 2 := by
      apply (eq_div_iff_mul_eq (ne_of_gt hL2)).mpr
      apply eq_of_mul_right_cancel (ne_of_gt h3)
      calc
        (m137_natF 2 * (m137_natF 9 / m137_natF 3)) * m137_natF 3
          = m137_natF 2 * ((m137_natF 9 / m137_natF 3) * m137_natF 3) := by rw [mul_assoc]
        _ = m137_natF 2 * m137_natF 9 := by rw [div_mul_cancel _ (ne_of_gt h3)]
        _ = m137_natF 6 * m137_natF 3 := by rw [← m137_natF_mul 2 9, ← m137_natF_mul 6 3]
    rw [h44div8, h9div3, div_eq_mul_inv, div_eq_mul_inv, ← sub_mul, ← div_eq_mul_inv]
    have h11m6 : (m137_natF 11 : F) = m137_natF 6 + m137_natF 5 := m137_natF_add 6 5
    rw [h11m6, add_comm (m137_natF 6) (m137_natF 5), add_sub_cancel]

  have hBraid0 := ((m137_dissipative_magnetic_artin_braid_anomaly L s hL1 hL2 hL3).1 0).2.1
  dsimp only [m137_schedA, m137_schedB, m137_isEvenStep] at hBraid0
  have hDiff3 : (m137_commute12 L (m137_commute23 L (m137_commute12 L s))).i2 -
      (m137_commute23 L (m137_commute12 L (m137_commute23 L s))).i2 = m137_natF 5 / m137_natF 8 := by
    rw [hBraid0, hKap621, hStep1_i2, m137_div_mul_div _ _ (ne_of_gt h4) (ne_of_gt hL2)]
    rw [← m137_natF_mul 1 5, ← m137_natF_mul 4 2]

  have hNe3 : m137_commute12 L (m137_commute23 L (m137_commute12 L s)) ≠
      m137_commute23 L (m137_commute12 L (m137_commute23 L s)) := by
    intro hEq
    have hSub0 : (m137_commute12 L (m137_commute23 L (m137_commute12 L s))).i2 -
        (m137_commute23 L (m137_commute12 L (m137_commute23 L s))).i2 = 0 :=
      sub_eq_zero_iff.mpr (congrArg m137_Ind3State.i2 hEq)
    rw [hDiff3] at hSub0
    exact ne_of_gt (div_pos h5 h8) hSub0

  exact ⟨hLoss12, hLoss23, hEqE, hDiff3, hNe3⟩

-- Clean 4-sample structural equalities for center-coil Hall sensor readings `m137_hallJ1..m137_hallJ4`
private theorem m137_hall_sample_relations {F : Type u} [OrderedField F]
    (L : m137_Ind3Ladder F) (s : m137_Ind3State F) :
    m137_hallJ2 L s = (L.L2 * m137_hallJ1 L s + L.L3 * s.i3) / (L.L2 + L.L3) ∧
    m137_hallJ3 L s = (L.L1 * m137_hallJ1 L s + L.L2 * m137_hallJ2 L s) / (L.L1 + L.L2) ∧
    m137_hallJ4 L s = (L.L2 * m137_hallJ3 L s + L.L3 * m137_hallJ2 L s) / (L.L2 + L.L3) := by
  exact ⟨rfl, rfl, rfl⟩

private theorem m137_hall_diff_identities {F : Type u} [OrderedField F]
    (L : m137_Ind3Ladder F) (s : m137_Ind3State F)
    (h12ne : L.L1 + L.L2 ≠ 0) (h23ne : L.L2 + L.L3 ≠ 0) :
    m137_hallJ3 L s - m137_hallJ2 L s = (L.L1 * (m137_hallJ1 L s - m137_hallJ2 L s)) / (L.L1 + L.L2) ∧
    m137_hallJ1 L s - m137_hallJ3 L s = (L.L2 * (m137_hallJ1 L s - m137_hallJ2 L s)) / (L.L1 + L.L2) ∧
    m137_hallJ3 L s - m137_hallJ4 L s = (L.L3 * (m137_hallJ3 L s - m137_hallJ2 L s)) / (L.L2 + L.L3) ∧
    m137_hallJ4 L s - m137_hallJ2 L s = (L.L2 * (m137_hallJ3 L s - m137_hallJ2 L s)) / (L.L2 + L.L3) := by
  have hRel := m137_hall_sample_relations L s
  have h32 : m137_hallJ3 L s - m137_hallJ2 L s = (L.L1 * (m137_hallJ1 L s - m137_hallJ2 L s)) / (L.L1 + L.L2) := by
    rw [hRel.2.1]
    apply (eq_div_iff_mul_eq h12ne).mpr
    rw [mul_sub, mul_div_cancel_left _ h12ne, add_mul, mul_sub]
    rw [sub_eq_add_neg, neg_add, add_add_add_comm, add_neg_cancel, add_zero, ← sub_eq_add_neg]
  have h13 : m137_hallJ1 L s - m137_hallJ3 L s = (L.L2 * (m137_hallJ1 L s - m137_hallJ2 L s)) / (L.L1 + L.L2) := by
    rw [hRel.2.1]
    apply (eq_div_iff_mul_eq h12ne).mpr
    rw [mul_sub, mul_div_cancel_left _ h12ne, add_mul, mul_sub]
    rw [sub_eq_add_neg, neg_add, add_add_add_comm, add_neg_cancel, zero_add, ← sub_eq_add_neg]
  have h34 : m137_hallJ3 L s - m137_hallJ4 L s = (L.L3 * (m137_hallJ3 L s - m137_hallJ2 L s)) / (L.L2 + L.L3) := by
    rw [hRel.2.2]
    apply (eq_div_iff_mul_eq h23ne).mpr
    rw [mul_sub, mul_div_cancel_left _ h23ne, add_mul, mul_sub]
    rw [sub_eq_add_neg, neg_add, add_add_add_comm, add_neg_cancel, zero_add, ← sub_eq_add_neg]
  have h42 : m137_hallJ4 L s - m137_hallJ2 L s = (L.L2 * (m137_hallJ3 L s - m137_hallJ2 L s)) / (L.L2 + L.L3) := by
    rw [hRel.2.2]
    apply (eq_div_iff_mul_eq h23ne).mpr
    rw [mul_sub, mul_div_cancel_left _ h23ne, add_mul, mul_sub]
    rw [sub_eq_add_neg, neg_add, add_add_add_comm, add_neg_cancel, add_zero, ← sub_eq_add_neg]
  exact ⟨h32, h13, h34, h42⟩

-- ============================================================================
-- THEOREMS 11, 12 & 13: SINGLE-HALL-SENSOR 4-SAMPLE SMES HANKEL DIAGNOSTICS
-- ============================================================================
theorem m137_single_hall_four_sample_blind_inductance_reconstruction {F : Type u} [OrderedField F]
    (L : m137_Ind3Ladder F) (s : m137_Ind3State F)
    (hL1 : (0 : F) < L.L1) (hL2 : (0 : F) < L.L2) (hL3 : (0 : F) < L.L3)
    (hj12 : m137_hallJ1 L s ≠ m137_hallJ2 L s) :
    m137_hallJ1 L s - m137_hallJ3 L s ≠ 0 ∧
    m137_hallJ4 L s - m137_hallJ2 L s ≠ 0 ∧
    L.L2 * ((m137_hallJ3 L s - m137_hallJ2 L s) / (m137_hallJ1 L s - m137_hallJ3 L s)) = L.L1 ∧
    L.L2 * ((m137_hallJ3 L s - m137_hallJ4 L s) / (m137_hallJ4 L s - m137_hallJ2 L s)) = L.L3 := by
  have h12ne : L.L1 + L.L2 ≠ 0 := ne_of_gt (add_pos hL1 hL2)
  have h23ne : L.L2 + L.L3 ≠ 0 := ne_of_gt (add_pos hL2 hL3)
  have hL1ne : L.L1 ≠ 0 := ne_of_gt hL1
  have hL2ne : L.L2 ≠ 0 := ne_of_gt hL2
  have hd12 : m137_hallJ1 L s - m137_hallJ2 L s ≠ 0 := fun h => hj12 (sub_eq_zero_iff.mp h)
  have hD := m137_hall_diff_identities L s h12ne h23ne

  have hNe13 : m137_hallJ1 L s - m137_hallJ3 L s ≠ 0 := by
    intro h0
    have hMul0 : L.L2 * (m137_hallJ1 L s - m137_hallJ2 L s) = 0 := by
      calc
        L.L2 * (m137_hallJ1 L s - m137_hallJ2 L s)
          = (L.L1 + L.L2) * ((L.L2 * (m137_hallJ1 L s - m137_hallJ2 L s)) / (L.L1 + L.L2)) := by
              rw [mul_div_cancel_left _ h12ne]
        _ = (L.L1 + L.L2) * (m137_hallJ1 L s - m137_hallJ3 L s) := by rw [← hD.2.1]
        _ = (L.L1 + L.L2) * 0 := by rw [h0]
        _ = 0 := by rw [mul_zero]
    have hd0 : m137_hallJ1 L s - m137_hallJ2 L s = 0 := by
      apply eq_of_mul_right_cancel hL2ne
      rw [mul_comm, hMul0, zero_mul]
    exact hd12 hd0

  have hd32 : m137_hallJ3 L s - m137_hallJ2 L s ≠ 0 := by
    intro h0
    have hMul0 : L.L1 * (m137_hallJ1 L s - m137_hallJ2 L s) = 0 := by
      calc
        L.L1 * (m137_hallJ1 L s - m137_hallJ2 L s)
          = (L.L1 + L.L2) * ((L.L1 * (m137_hallJ1 L s - m137_hallJ2 L s)) / (L.L1 + L.L2)) := by
              rw [mul_div_cancel_left _ h12ne]
        _ = (L.L1 + L.L2) * (m137_hallJ3 L s - m137_hallJ2 L s) := by rw [← hD.1]
        _ = (L.L1 + L.L2) * 0 := by rw [h0]
        _ = 0 := by rw [mul_zero]
    have hd0 : m137_hallJ1 L s - m137_hallJ2 L s = 0 := by
      apply eq_of_mul_right_cancel hL1ne
      rw [mul_comm, hMul0, zero_mul]
    exact hd12 hd0

  have hNe42 : m137_hallJ4 L s - m137_hallJ2 L s ≠ 0 := by
    intro h0
    have hMul0 : L.L2 * (m137_hallJ3 L s - m137_hallJ2 L s) = 0 := by
      calc
        L.L2 * (m137_hallJ3 L s - m137_hallJ2 L s)
          = (L.L2 + L.L3) * ((L.L2 * (m137_hallJ3 L s - m137_hallJ2 L s)) / (L.L2 + L.L3)) := by
              rw [mul_div_cancel_left _ h23ne]
        _ = (L.L2 + L.L3) * (m137_hallJ4 L s - m137_hallJ2 L s) := by rw [← hD.2.2.2]
        _ = (L.L2 + L.L3) * 0 := by rw [h0]
        _ = 0 := by rw [mul_zero]
    have hd0 : m137_hallJ3 L s - m137_hallJ2 L s = 0 := by
      apply eq_of_mul_right_cancel hL2ne
      rw [mul_comm, hMul0, zero_mul]
    exact hd32 hd0

  have hEstL1 : L.L2 * ((m137_hallJ3 L s - m137_hallJ2 L s) / (m137_hallJ1 L s - m137_hallJ3 L s)) = L.L1 := by
    rw [m137_mul_div_assoc]
    apply Eq.symm
    apply (eq_div_iff_mul_eq hNe13).mpr
    apply eq_of_mul_right_cancel h12ne
    calc
      ((m137_hallJ1 L s - m137_hallJ3 L s) * L.L1) * (L.L1 + L.L2)
        = L.L1 * ((L.L1 + L.L2) * (m137_hallJ1 L s - m137_hallJ3 L s)) := by
            rw [mul_comm (m137_hallJ1 L s - m137_hallJ3 L s) L.L1]
            rw [mul_assoc L.L1 (m137_hallJ1 L s - m137_hallJ3 L s) (L.L1 + L.L2)]
            rw [mul_comm (m137_hallJ1 L s - m137_hallJ3 L s) (L.L1 + L.L2)]
      _ = L.L1 * (L.L2 * (m137_hallJ1 L s - m137_hallJ2 L s)) := by
            rw [hD.2.1, mul_div_cancel_left _ h12ne]
      _ = L.L2 * (L.L1 * (m137_hallJ1 L s - m137_hallJ2 L s)) := by
            rw [← mul_assoc, ← mul_assoc, mul_comm L.L1 L.L2]
      _ = L.L2 * ((L.L1 + L.L2) * (m137_hallJ3 L s - m137_hallJ2 L s)) := by
            rw [hD.1, mul_div_cancel_left _ h12ne]
      _ = (L.L2 * (m137_hallJ3 L s - m137_hallJ2 L s)) * (L.L1 + L.L2) := by
            rw [mul_comm (L.L1 + L.L2) (m137_hallJ3 L s - m137_hallJ2 L s), ← mul_assoc]

  have hEstL3 : L.L2 * ((m137_hallJ3 L s - m137_hallJ4 L s) / (m137_hallJ4 L s - m137_hallJ2 L s)) = L.L3 := by
    rw [m137_mul_div_assoc]
    apply Eq.symm
    apply (eq_div_iff_mul_eq hNe42).mpr
    apply eq_of_mul_right_cancel h23ne
    calc
      ((m137_hallJ4 L s - m137_hallJ2 L s) * L.L3) * (L.L2 + L.L3)
        = L.L3 * ((L.L2 + L.L3) * (m137_hallJ4 L s - m137_hallJ2 L s)) := by
            rw [mul_comm (m137_hallJ4 L s - m137_hallJ2 L s) L.L3]
            rw [mul_assoc L.L3 (m137_hallJ4 L s - m137_hallJ2 L s) (L.L2 + L.L3)]
            rw [mul_comm (m137_hallJ4 L s - m137_hallJ2 L s) (L.L2 + L.L3)]
      _ = L.L3 * (L.L2 * (m137_hallJ3 L s - m137_hallJ2 L s)) := by
            rw [hD.2.2.2, mul_div_cancel_left _ h23ne]
      _ = L.L2 * (L.L3 * (m137_hallJ3 L s - m137_hallJ2 L s)) := by
            rw [← mul_assoc, ← mul_assoc, mul_comm L.L3 L.L2]
      _ = L.L2 * ((L.L2 + L.L3) * (m137_hallJ3 L s - m137_hallJ4 L s)) := by
            rw [hD.2.2.1, mul_div_cancel_left _ h23ne]
      _ = (L.L2 * (m137_hallJ3 L s - m137_hallJ4 L s)) * (L.L2 + L.L3) := by
            rw [mul_comm (L.L2 + L.L3) (m137_hallJ3 L s - m137_hallJ4 L s), ← mul_assoc]

  exact ⟨hNe13, hNe42, hEstL1, hEstL3⟩

theorem m137_single_hall_inductance_free_hidden_current {F : Type u} [OrderedField F]
    (L : m137_Ind3Ladder F) (s : m137_Ind3State F)
    (hL1 : (0 : F) < L.L1) (hL2 : (0 : F) < L.L2) (hL3 : (0 : F) < L.L3)
    (hj12 : m137_hallJ1 L s ≠ m137_hallJ2 L s) :
    m137_hallJ3 L s - m137_hallJ4 L s ≠ 0 ∧
    (m137_hallJ3 L s - m137_hallJ4 L s) / (m137_hallJ1 L s - m137_hallJ2 L s) = m137_kappaL L ∧
    ((m137_hallJ1 L s * m137_hallJ2 L s - m137_hallJ1 L s * m137_hallJ4 L s) -
      sq (m137_hallJ2 L s) + m137_hallJ2 L s * m137_hallJ3 L s) /
      (m137_hallJ3 L s - m137_hallJ4 L s) = s.i3 := by
  have hRec := m137_single_hall_four_sample_blind_inductance_reconstruction L s hL1 hL2 hL3 hj12
  have hRel := m137_hall_sample_relations L s
  have h12ne : L.L1 + L.L2 ≠ 0 := ne_of_gt (add_pos hL1 hL2)
  have h23ne : L.L2 + L.L3 ≠ 0 := ne_of_gt (add_pos hL2 hL3)
  have hDenNe : (L.L1 + L.L2) * (L.L2 + L.L3) ≠ 0 := mul_ne_zero h12ne h23ne
  have hd12 : m137_hallJ1 L s - m137_hallJ2 L s ≠ 0 := fun h => hj12 (sub_eq_zero_iff.mp h)
  have hD := m137_hall_diff_identities L s h12ne h23ne

  have h34_kap : m137_hallJ3 L s - m137_hallJ4 L s = m137_kappaL L * (m137_hallJ1 L s - m137_hallJ2 L s) := by
    rw [hD.2.2.1, hD.1]
    dsimp only [m137_kappaL]
    apply Eq.symm
    apply (eq_div_iff_mul_eq h23ne).mpr
    apply eq_of_mul_right_cancel h12ne
    calc
      ((L.L2 + L.L3) * (((L.L1 * L.L3) / ((L.L1 + L.L2) * (L.L2 + L.L3))) *
        (m137_hallJ1 L s - m137_hallJ2 L s))) * (L.L1 + L.L2)
        = (((L.L1 + L.L2) * (L.L2 + L.L3)) * ((L.L1 * L.L3) / ((L.L1 + L.L2) * (L.L2 + L.L3)))) *
          (m137_hallJ1 L s - m137_hallJ2 L s) := by
            rw [mul_comm _ (L.L1 + L.L2)]
            rw [← mul_assoc (L.L1 + L.L2) (L.L2 + L.L3) _]
            rw [← mul_assoc ((L.L1 + L.L2) * (L.L2 + L.L3)) _ (m137_hallJ1 L s - m137_hallJ2 L s)]
      _ = (L.L1 * L.L3) * (m137_hallJ1 L s - m137_hallJ2 L s) := by rw [mul_div_cancel_left _ hDenNe]
      _ = (L.L3 * ((L.L1 * (m137_hallJ1 L s - m137_hallJ2 L s)) / (L.L1 + L.L2))) * (L.L1 + L.L2) := by
            rw [mul_assoc L.L3 _ (L.L1 + L.L2), div_mul_cancel _ h12ne]
            rw [← mul_assoc L.L3 L.L1 (m137_hallJ1 L s - m137_hallJ2 L s), mul_comm L.L3 L.L1]

  have hKapPos := (m137_one_step_magnetic_spectral_collapse L s hL1 hL2 hL3).1
  have hNe34 : m137_hallJ3 L s - m137_hallJ4 L s ≠ 0 := by
    rw [h34_kap]
    exact mul_ne_zero (ne_of_gt hKapPos) hd12

  have hEstKap : (m137_hallJ3 L s - m137_hallJ4 L s) / (m137_hallJ1 L s - m137_hallJ2 L s) = m137_kappaL L := by
    rw [h34_kap, mul_div_cancel_right _ hd12]

  have hNumFact : ∀ (j1 j2 j3 j4 : F),
      (j1 * j2 - j1 * j4) - sq j2 + j2 * j3 = j2 * (j3 - j4) + (j4 - j2) * (j2 - j1) := by
    intro j1 j2 j3 j4
    dsimp only [sq]
    apply Eq.symm
    calc
      j2 * (j3 - j4) + (j4 - j2) * (j2 - j1)
        = (j2 * j3 - j2 * j4) + ((j4 * j2 - j4 * j1) - (j2 * j2 - j2 * j1)) := by
            rw [mul_sub j2 j3 j4, sub_mul j4 j2 (j2 - j1), mul_sub j4 j2 j1, mul_sub j2 j2 j1]
      _ = (j2 * j3 - j2 * j4) + ((j2 * j4 - j1 * j4) + (j1 * j2 - j2 * j2)) := by
            rw [mul_comm j4 j2, mul_comm j4 j1, mul_comm j2 j1]
            have hNegSub : ∀ (P Q R : F), P - (Q - R) = P + (R - Q) := by
              intro P Q R
              rw [sub_eq_add_neg P (Q - R), sub_eq_add_neg Q R, neg_add, neg_neg]
              rw [add_comm (-Q) R, ← sub_eq_add_neg R Q]
            rw [hNegSub (j2 * j4 - j1 * j4) (j2 * j2) (j1 * j2)]
      _ = ((j2 * j3 - j2 * j4) + (j2 * j4 - j1 * j4)) + (j1 * j2 - j2 * j2) := by
            rw [← add_assoc]
      _ = (j2 * j3 - j1 * j4) + (j1 * j2 - j2 * j2) := by
            have hTel : (j2 * j3 - j2 * j4) + (j2 * j4 - j1 * j4) = j2 * j3 - j1 * j4 := by
              rw [sub_add_sub_cancel]
            rw [hTel]
      _ = (j1 * j2 - j1 * j4) - j2 * j2 + j2 * j3 := by
            rw [add_comm (j2 * j3 - j1 * j4) (j1 * j2 - j2 * j2)]
            rw [sub_eq_add_neg (j1 * j2) (j2 * j2), sub_eq_add_neg (j2 * j3) (j1 * j4)]
            rw [add_add_add_comm (j1 * j2) (-(j2 * j2)) (j2 * j3) (-(j1 * j4))]
            rw [add_comm (j1 * j2) (j2 * j3)]
            rw [add_assoc (j2 * j3) (j1 * j2) (-(j2 * j2) + -(j1 * j4))]
            rw [add_comm (-(j2 * j2)) (-(j1 * j4))]
            rw [← add_assoc (j1 * j2) (-(j1 * j4)) (-(j2 * j2))]
            rw [add_comm (j2 * j3) ((j1 * j2 + -(j1 * j4)) + -(j2 * j2))]
            rw [← sub_eq_add_neg (j1 * j2) (j1 * j4), ← sub_eq_add_neg _ (j2 * j2)]

  have hL3Rel : L.L3 * (s.i3 - m137_hallJ2 L s) = L.L2 * (m137_hallJ2 L s - m137_hallJ1 L s) := by
    have hj2_eq : (L.L2 + L.L3) * m137_hallJ2 L s = L.L2 * m137_hallJ1 L s + L.L3 * s.i3 := by
      rw [hRel.1, mul_div_cancel_left _ h23ne]
    apply Eq.symm
    calc
      L.L2 * (m137_hallJ2 L s - m137_hallJ1 L s)
        = (L.L2 * m137_hallJ2 L s + L.L3 * m137_hallJ2 L s) - (L.L2 * m137_hallJ1 L s + L.L3 * m137_hallJ2 L s) := by
            apply Eq.symm
            rw [sub_eq_add_neg (_ + _) (_ + _), neg_add, add_add_add_comm, add_neg_cancel, add_zero, ← sub_eq_add_neg, ← mul_sub]
      _ = (L.L2 + L.L3) * m137_hallJ2 L s - (L.L2 * m137_hallJ1 L s + L.L3 * m137_hallJ2 L s) := by rw [← add_mul]
      _ = (L.L2 * m137_hallJ1 L s + L.L3 * s.i3) - (L.L2 * m137_hallJ1 L s + L.L3 * m137_hallJ2 L s) := by rw [hj2_eq]
      _ = L.L3 * (s.i3 - m137_hallJ2 L s) := by
            rw [sub_eq_add_neg, neg_add, add_add_add_comm, add_neg_cancel, zero_add, ← sub_eq_add_neg, ← mul_sub]

  have hL23Ratio : L.L2 * (m137_hallJ3 L s - m137_hallJ4 L s) = L.L3 * (m137_hallJ4 L s - m137_hallJ2 L s) := by
    have hE3 := hRec.2.2.2
    rw [m137_mul_div_assoc] at hE3
    have hSym := (eq_div_iff_mul_eq hRec.2.1).mp (Eq.symm hE3)
    rw [mul_comm (m137_hallJ4 L s - m137_hallJ2 L s) L.L3] at hSym
    exact Eq.symm hSym

  have hEstI3 : ((m137_hallJ1 L s * m137_hallJ2 L s - m137_hallJ1 L s * m137_hallJ4 L s) -
      sq (m137_hallJ2 L s) + m137_hallJ2 L s * m137_hallJ3 L s) /
      (m137_hallJ3 L s - m137_hallJ4 L s) = s.i3 := by
    apply Eq.symm
    apply (eq_div_iff_mul_eq hNe34).mpr
    rw [hNumFact]
    apply eq_of_mul_right_cancel (ne_of_gt hL3)
    calc
      ((m137_hallJ3 L s - m137_hallJ4 L s) * s.i3) * L.L3
        = (m137_hallJ3 L s - m137_hallJ4 L s) * (L.L3 * (m137_hallJ2 L s + (s.i3 - m137_hallJ2 L s))) := by
            rw [add_comm (m137_hallJ2 L s) (s.i3 - m137_hallJ2 L s), sub_add_cancel]
            rw [mul_assoc (m137_hallJ3 L s - m137_hallJ4 L s) s.i3 L.L3, mul_comm s.i3 L.L3]
      _ = (m137_hallJ3 L s - m137_hallJ4 L s) * (L.L3 * m137_hallJ2 L s + L.L2 * (m137_hallJ2 L s - m137_hallJ1 L s)) := by
            rw [mul_add L.L3 (m137_hallJ2 L s) (s.i3 - m137_hallJ2 L s), hL3Rel]
      _ = (m137_hallJ2 L s * (m137_hallJ3 L s - m137_hallJ4 L s)) * L.L3 +
          ((m137_hallJ3 L s - m137_hallJ4 L s) * L.L2) * (m137_hallJ2 L s - m137_hallJ1 L s) := by
            rw [mul_add (m137_hallJ3 L s - m137_hallJ4 L s) (L.L3 * m137_hallJ2 L s) _]
            have hT1 : (m137_hallJ3 L s - m137_hallJ4 L s) * (L.L3 * m137_hallJ2 L s) =
                (m137_hallJ2 L s * (m137_hallJ3 L s - m137_hallJ4 L s)) * L.L3 := by
              rw [mul_comm L.L3 (m137_hallJ2 L s), ← mul_assoc, mul_comm (m137_hallJ3 L s - m137_hallJ4 L s) (m137_hallJ2 L s)]
            have hT2 : (m137_hallJ3 L s - m137_hallJ4 L s) * (L.L2 * (m137_hallJ2 L s - m137_hallJ1 L s)) =
                ((m137_hallJ3 L s - m137_hallJ4 L s) * L.L2) * (m137_hallJ2 L s - m137_hallJ1 L s) := by
              rw [← mul_assoc]
            rw [hT1, hT2]
      _ = (m137_hallJ2 L s * (m137_hallJ3 L s - m137_hallJ4 L s) +
          (m137_hallJ4 L s - m137_hallJ2 L s) * (m137_hallJ2 L s - m137_hallJ1 L s)) * L.L3 := by
            rw [mul_comm (m137_hallJ3 L s - m137_hallJ4 L s) L.L2, hL23Ratio]
            rw [mul_assoc L.L3 (m137_hallJ4 L s - m137_hallJ2 L s) (m137_hallJ2 L s - m137_hallJ1 L s)]
            rw [mul_comm L.L3 ((m137_hallJ4 L s - m137_hallJ2 L s) * (m137_hallJ2 L s - m137_hallJ1 L s))]
            rw [← add_mul]

  exact ⟨hNe34, hEstKap, hEstI3⟩

theorem m137_single_hall_hankel_equilibrium_current_predictor {F : Type u} [OrderedField F]
    (L : m137_Ind3Ladder F) (s : m137_Ind3State F)
    (hL1 : (0 : F) < L.L1) (hL2 : (0 : F) < L.L2) (hL3 : (0 : F) < L.L3)
    (hj12 : m137_hallJ1 L s ≠ m137_hallJ2 L s) :
    (m137_hallJ1 L s - m137_hallJ2 L s) - m137_hallJ3 L s + m137_hallJ4 L s ≠ 0 ∧
    (m137_hallJ1 L s * m137_hallJ4 L s - m137_hallJ2 L s * m137_hallJ3 L s) /
      ((m137_hallJ1 L s - m137_hallJ2 L s) - m137_hallJ3 L s + m137_hallJ4 L s) = m137_ind3EquilI L s := by
  have hPstep1 := (m137_sched_merged_and_flux L s hL1 hL2 hL3 1).1
  have h12pos : (0 : F) < L.L1 + L.L2 := add_pos hL1 hL2
  have h23pos : (0 : F) < L.L2 + L.L3 := add_pos hL2 hL3
  have hTotPos : (0 : F) < m137_ind3TotalL L := add_pos h12pos hL3
  have h12ne : L.L1 + L.L2 ≠ 0 := ne_of_gt h12pos
  have h23ne : L.L2 + L.L3 ≠ 0 := ne_of_gt h23pos
  have hTotNe : m137_ind3TotalL L ≠ 0 := ne_of_gt hTotPos
  have hDenNe : (L.L1 + L.L2) * (L.L2 + L.L3) ≠ 0 := mul_ne_zero h12ne h23ne
  have hd12 : m137_hallJ1 L s - m137_hallJ2 L s ≠ 0 := fun h => hj12 (sub_eq_zero_iff.mp h)
  have hD := m137_hall_diff_identities L s h12ne h23ne

  have hDenSplit : ∀ (j1 j2 j3 j4 : F), (j1 - j2) - j3 + j4 = (j4 - j2) + (j1 - j3) := by
    intro j1 j2 j3 j4
    rw [sub_eq_add_neg j1 j2, sub_eq_add_neg (j1 + -j2) j3, sub_eq_add_neg j4 j2, sub_eq_add_neg j1 j3]
    rw [add_comm (j4 + -j2) (j1 + -j3)]
    rw [add_add_add_comm j1 (-j3) j4 (-j2)]
    rw [add_comm (-j3) (-j2)]
    rw [← add_assoc (j1 + j4) (-j2) (-j3)]
    rw [add_assoc j1 j4 (-j2), add_comm j4 (-j2), ← add_assoc j1 (-j2) j4]
    rw [add_assoc (j1 + -j2) j4 (-j3), add_comm j4 (-j3), ← add_assoc (j1 + -j2) (-j3) j4]

  have hNumSplit : ∀ (j1 j2 j3 j4 : F), j1 * j4 - j2 * j3 = j1 * (j4 - j2) + j2 * (j1 - j3) := by
    intro j1 j2 j3 j4
    rw [mul_sub, mul_sub, mul_comm j2 j1]
    rw [sub_eq_add_neg (j1 * j4) (j1 * j2), sub_eq_add_neg (j1 * j2) (j2 * j3)]
    rw [add_assoc (j1 * j4) (-(j1 * j2)) (j1 * j2 + -(j2 * j3))]
    rw [← add_assoc (-(j1 * j2)) (j1 * j2) (-(j2 * j3)), neg_add_cancel, zero_add]
    rw [← sub_eq_add_neg]

  have hwB_formula : m137_hallJ1 L s - m137_hallJ3 L s =
      ((L.L2 * (L.L2 + L.L3)) * (m137_hallJ1 L s - m137_hallJ2 L s)) / ((L.L1 + L.L2) * (L.L2 + L.L3)) := by
    rw [hD.2.1]
    apply (eq_div_iff_mul_eq hDenNe).mpr
    rw [mul_comm (L.L1 + L.L2) (L.L2 + L.L3), mul_assoc (L.L2 + L.L3) (L.L1 + L.L2) _]
    rw [mul_div_cancel_left _ h12ne]
    rw [← mul_assoc (L.L2 + L.L3) L.L2 _, mul_comm (L.L2 + L.L3) L.L2]

  have hwA_formula : m137_hallJ4 L s - m137_hallJ2 L s =
      ((L.L2 * L.L1) * (m137_hallJ1 L s - m137_hallJ2 L s)) / ((L.L1 + L.L2) * (L.L2 + L.L3)) := by
    rw [hD.2.2.2, hD.1]
    apply (eq_div_iff_mul_eq hDenNe).mpr
    calc
      ((L.L1 + L.L2) * (L.L2 + L.L3)) *
        ((L.L2 * ((L.L1 * (m137_hallJ1 L s - m137_hallJ2 L s)) / (L.L1 + L.L2))) / (L.L2 + L.L3))
        = (L.L1 + L.L2) * ((L.L2 + L.L3) *
            ((L.L2 * ((L.L1 * (m137_hallJ1 L s - m137_hallJ2 L s)) / (L.L1 + L.L2))) / (L.L2 + L.L3))) := by
            rw [mul_assoc]
      _ = (L.L1 + L.L2) * (L.L2 * ((L.L1 * (m137_hallJ1 L s - m137_hallJ2 L s)) / (L.L1 + L.L2))) := by
            rw [mul_div_cancel_left _ h23ne]
      _ = L.L2 * ((L.L1 + L.L2) * ((L.L1 * (m137_hallJ1 L s - m137_hallJ2 L s)) / (L.L1 + L.L2))) := by
            rw [← mul_assoc (L.L1 + L.L2) L.L2 _, mul_comm (L.L1 + L.L2) L.L2, mul_assoc]
      _ = (L.L2 * L.L1) * (m137_hallJ1 L s - m137_hallJ2 L s) := by
            rw [mul_div_cancel_left _ h12ne, ← mul_assoc]

  have hDenExact : (m137_hallJ1 L s - m137_hallJ2 L s) - m137_hallJ3 L s + m137_hallJ4 L s =
      ((L.L2 * m137_ind3TotalL L) * (m137_hallJ1 L s - m137_hallJ2 L s)) / ((L.L1 + L.L2) * (L.L2 + L.L3)) := by
    rw [hDenSplit, hwA_formula, hwB_formula]
    rw [div_eq_mul_inv, div_eq_mul_inv, ← add_mul, ← div_eq_mul_inv]
    rw [← add_mul (L.L2 * L.L1) (L.L2 * (L.L2 + L.L3)) (m137_hallJ1 L s - m137_hallJ2 L s)]
    rw [← mul_add L.L2 L.L1 (L.L2 + L.L3)]
    have hTotAssoc : L.L1 + (L.L2 + L.L3) = m137_ind3TotalL L := by
      dsimp only [m137_ind3TotalL]
      rw [add_assoc]
    rw [hTotAssoc]

  have hDenHankelNe : (m137_hallJ1 L s - m137_hallJ2 L s) - m137_hallJ3 L s + m137_hallJ4 L s ≠ 0 := by
    rw [hDenExact]
    intro h0
    have hNum0 : (L.L2 * m137_ind3TotalL L) * (m137_hallJ1 L s - m137_hallJ2 L s) = 0 := by
      calc
        (L.L2 * m137_ind3TotalL L) * (m137_hallJ1 L s - m137_hallJ2 L s)
          = ((L.L1 + L.L2) * (L.L2 + L.L3)) *
              (((L.L2 * m137_ind3TotalL L) * (m137_hallJ1 L s - m137_hallJ2 L s)) / ((L.L1 + L.L2) * (L.L2 + L.L3))) := by
                rw [mul_div_cancel_left _ hDenNe]
        _ = ((L.L1 + L.L2) * (L.L2 + L.L3)) * 0 := by rw [h0]
        _ = 0 := by rw [mul_zero]
    have hCoeffNe : L.L2 * m137_ind3TotalL L ≠ 0 := mul_ne_zero (ne_of_gt hL2) hTotNe
    have hd0 : m137_hallJ1 L s - m137_hallJ2 L s = 0 := by
      apply eq_of_mul_right_cancel hCoeffNe
      rw [mul_comm, hNum0, zero_mul]
    exact hd12 hd0

  have hPhi2 : m137_ind3TotalPhi L s = L.L1 * m137_hallJ1 L s + (L.L2 + L.L3) * m137_hallJ2 L s := by
    rw [← hPstep1]
    have hS1 : m137_schedA L 1 s = { i1 := m137_hallJ1 L s, i2 := m137_hallJ2 L s, i3 := m137_hallJ2 L s } := rfl
    rw [hS1]
    dsimp only [m137_ind3TotalPhi]
    rw [add_assoc, ← add_mul L.L2 L.L3 (m137_hallJ2 L s)]

  have hNumExact : m137_hallJ1 L s * m137_hallJ4 L s - m137_hallJ2 L s * m137_hallJ3 L s =
      ((L.L2 * m137_ind3TotalPhi L s) * (m137_hallJ1 L s - m137_hallJ2 L s)) / ((L.L1 + L.L2) * (L.L2 + L.L3)) := by
    rw [hNumSplit, hwA_formula, hwB_formula, m137_mul_div_assoc, m137_mul_div_assoc]
    rw [div_eq_mul_inv, div_eq_mul_inv, ← add_mul, ← div_eq_mul_inv]
    have hInner : m137_hallJ1 L s * ((L.L2 * L.L1) * (m137_hallJ1 L s - m137_hallJ2 L s)) +
        m137_hallJ2 L s * ((L.L2 * (L.L2 + L.L3)) * (m137_hallJ1 L s - m137_hallJ2 L s)) =
        (L.L2 * m137_ind3TotalPhi L s) * (m137_hallJ1 L s - m137_hallJ2 L s) := by
      rw [← mul_assoc (m137_hallJ1 L s) (L.L2 * L.L1) _]
      rw [← mul_assoc (m137_hallJ2 L s) (L.L2 * (L.L2 + L.L3)) _]
      rw [← add_mul]
      rw [mul_comm (m137_hallJ1 L s) (L.L2 * L.L1), mul_assoc L.L2 L.L1 (m137_hallJ1 L s)]
      rw [mul_comm (m137_hallJ2 L s) (L.L2 * (L.L2 + L.L3)), mul_assoc L.L2 (L.L2 + L.L3) (m137_hallJ2 L s)]
      rw [← mul_add L.L2 (L.L1 * m137_hallJ1 L s) ((L.L2 + L.L3) * m137_hallJ2 L s), ← hPhi2]
    rw [hInner]

  have hPred : (m137_hallJ1 L s * m137_hallJ4 L s - m137_hallJ2 L s * m137_hallJ3 L s) /
      ((m137_hallJ1 L s - m137_hallJ2 L s) - m137_hallJ3 L s + m137_hallJ4 L s) = m137_ind3EquilI L s := by
    dsimp only [m137_ind3EquilI]
    apply Eq.symm
    apply (eq_div_iff_mul_eq hDenHankelNe).mpr
    rw [hDenExact, hNumExact]
    apply (eq_div_iff_mul_eq hDenNe).mpr
    apply eq_of_mul_right_cancel hTotNe
    calc
      (((L.L1 + L.L2) * (L.L2 + L.L3)) *
        ((((L.L2 * m137_ind3TotalL L) * (m137_hallJ1 L s - m137_hallJ2 L s)) / ((L.L1 + L.L2) * (L.L2 + L.L3))) *
          (m137_ind3TotalPhi L s / m137_ind3TotalL L))) * m137_ind3TotalL L
        = (((L.L1 + L.L2) * (L.L2 + L.L3)) *
            (((L.L2 * m137_ind3TotalL L) * (m137_hallJ1 L s - m137_hallJ2 L s)) / ((L.L1 + L.L2) * (L.L2 + L.L3)))) *
          ((m137_ind3TotalPhi L s / m137_ind3TotalL L) * m137_ind3TotalL L) := by
            rw [← mul_assoc ((L.L1 + L.L2) * (L.L2 + L.L3)) _ (m137_ind3TotalPhi L s / m137_ind3TotalL L)]
            rw [mul_assoc]
      _ = ((L.L2 * m137_ind3TotalL L) * (m137_hallJ1 L s - m137_hallJ2 L s)) * m137_ind3TotalPhi L s := by
            rw [mul_div_cancel_left _ hDenNe, div_mul_cancel _ hTotNe]
      _ = ((L.L2 * m137_ind3TotalPhi L s) * (m137_hallJ1 L s - m137_hallJ2 L s)) * m137_ind3TotalL L := by
            rw [mul_assoc (L.L2 * m137_ind3TotalL L) (m137_hallJ1 L s - m137_hallJ2 L s) (m137_ind3TotalPhi L s)]
            rw [mul_comm (m137_hallJ1 L s - m137_hallJ2 L s) (m137_ind3TotalPhi L s)]
            rw [← mul_assoc (L.L2 * m137_ind3TotalL L) (m137_ind3TotalPhi L s) (m137_hallJ1 L s - m137_hallJ2 L s)]
            rw [mul_assoc L.L2 (m137_ind3TotalL L) (m137_ind3TotalPhi L s)]
            rw [mul_comm (m137_ind3TotalL L) (m137_ind3TotalPhi L s)]
            rw [← mul_assoc L.L2 (m137_ind3TotalPhi L s) (m137_ind3TotalL L)]
            rw [mul_assoc (L.L2 * m137_ind3TotalPhi L s) (m137_ind3TotalL L) (m137_hallJ1 L s - m137_hallJ2 L s)]
            rw [mul_comm (m137_ind3TotalL L) (m137_hallJ1 L s - m137_hallJ2 L s)]
            rw [← mul_assoc (L.L2 * m137_ind3TotalPhi L s) (m137_hallJ1 L s - m137_hallJ2 L s) (m137_ind3TotalL L)]

  exact ⟨hDenHankelNe, hPred⟩

-- ============================================================================
-- THEOREM 14: SMES / PULSED-POWER RATIONAL MASTER WITNESS (L = 4,2,6; i0 = 12,6,2)
-- ============================================================================
theorem m137_smes_pulsed_power_rational_master_witness {F : Type u} [OrderedField F] :
    let L : m137_Ind3Ladder F := { L1 := m137_natF 4, L2 := m137_natF 2, L3 := m137_natF 6 }
    let s : m137_Ind3State F := { i1 := m137_natF 12, i2 := m137_natF 6, i3 := m137_natF 2 }
    m137_kappaL L = m137_natF 1 / m137_natF 2 ∧
    m137_hallJ1 L s = m137_natF 10 ∧
    m137_hallJ2 L s = m137_natF 4 ∧
    m137_hallJ3 L s = m137_natF 8 ∧
    m137_hallJ4 L s = m137_natF 5 ∧
    (∀ k : Nat, m137_ind3TwoE L (m137_schedA L k s) < m137_ind3TwoE L (m137_schedB L k s)) ∧
    L.L2 * ((m137_hallJ3 L s - m137_hallJ2 L s) / (m137_hallJ1 L s - m137_hallJ3 L s)) = m137_natF 4 ∧
    L.L2 * ((m137_hallJ3 L s - m137_hallJ4 L s) / (m137_hallJ4 L s - m137_hallJ2 L s)) = m137_natF 6 ∧
    ((m137_hallJ1 L s * m137_hallJ2 L s - m137_hallJ1 L s * m137_hallJ4 L s) -
      sq (m137_hallJ2 L s) + m137_hallJ2 L s * m137_hallJ3 L s) /
      (m137_hallJ3 L s - m137_hallJ4 L s) = m137_natF 2 ∧
    (m137_hallJ1 L s * m137_hallJ4 L s - m137_hallJ2 L s * m137_hallJ3 L s) /
      ((m137_hallJ1 L s - m137_hallJ2 L s) - m137_hallJ3 L s + m137_hallJ4 L s) = m137_natF 6 ∧
    m137_ind3EquilI L s = m137_natF 6 := by
  let L : m137_Ind3Ladder F := { L1 := m137_natF 4, L2 := m137_natF 2, L3 := m137_natF 6 }
  let s : m137_Ind3State F := { i1 := m137_natF 12, i2 := m137_natF 6, i3 := m137_natF 2 }
  have hL1 : (0 : F) < m137_natF 4 := m137_natF_succ_pos 3
  have hL2 : (0 : F) < m137_natF 2 := m137_natF_succ_pos 1
  have hL3 : (0 : F) < m137_natF 6 := m137_natF_succ_pos 5
  have h6 : (0 : F) < m137_natF 6 := hL3
  have h8 : (0 : F) < m137_natF 8 := m137_natF_succ_pos 7
  have h12 : (0 : F) < m137_natF 12 := m137_natF_succ_pos 11
  have h24 : (0 : F) < m137_natF 24 := m137_natF_succ_pos 23
  have h48 : (0 : F) < m137_natF 48 := m137_natF_succ_pos 47

  have h4p2 : (m137_natF 4 : F) + m137_natF 2 = m137_natF 6 := Eq.symm (m137_natF_add 4 2)
  have h2p6 : (m137_natF 2 : F) + m137_natF 6 = m137_natF 8 := Eq.symm (m137_natF_add 2 6)

  have hKapHalf : m137_kappaL L = m137_natF 1 / m137_natF 2 := by
    dsimp only [L, m137_kappaL]
    rw [h4p2, h2p6, ← m137_natF_mul 4 6, ← m137_natF_mul 6 8]
    have r24 : (m137_natF (4 * 6) : F) = m137_natF 24 := rfl
    have r48 : (m137_natF (6 * 8) : F) = m137_natF 48 := rfl
    rw [r24, r48]
    apply (eq_div_iff_mul_eq (ne_of_gt hL2)).mpr
    apply eq_of_mul_right_cancel (ne_of_gt h48)
    calc
      (m137_natF 2 * (m137_natF 24 / m137_natF 48)) * m137_natF 48
        = m137_natF 2 * ((m137_natF 24 / m137_natF 48) * m137_natF 48) := by rw [mul_assoc]
      _ = m137_natF 2 * m137_natF 24 := by rw [div_mul_cancel _ (ne_of_gt h48)]
      _ = m137_natF 1 * m137_natF 48 := by rw [← m137_natF_mul 2 24, ← m137_natF_mul 1 48]

  have hJ1 : m137_hallJ1 L s = m137_natF 10 := by
    dsimp only [L, s, m137_hallJ1, m137_schedA, m137_commute12]
    rw [h4p2, ← m137_natF_mul 4 12, ← m137_natF_mul 2 6]
    have r48 : (m137_natF (4 * 12) : F) = m137_natF 48 := rfl
    have r12 : (m137_natF (2 * 6) : F) = m137_natF 12 := rfl
    rw [r48, r12, ← m137_natF_add 48 12]
    have r60 : (m137_natF (48 + 12) : F) = m137_natF 60 := rfl
    rw [r60]
    apply Eq.symm
    apply (eq_div_iff_mul_eq (ne_of_gt h6)).mpr
    rw [← m137_natF_mul 6 10]

  have hRel := m137_hall_sample_relations L s

  have hJ2 : m137_hallJ2 L s = m137_natF 4 := by
    rw [hRel.1, hJ1]
    dsimp only [L, s]
    rw [h2p6, ← m137_natF_mul 2 10, ← m137_natF_mul 6 2]
    have r20 : (m137_natF (2 * 10) : F) = m137_natF 20 := rfl
    have r12 : (m137_natF (6 * 2) : F) = m137_natF 12 := rfl
    rw [r20, r12, ← m137_natF_add 20 12]
    have r32 : (m137_natF (20 + 12) : F) = m137_natF 32 := rfl
    rw [r32]
    apply Eq.symm
    apply (eq_div_iff_mul_eq (ne_of_gt h8)).mpr
    rw [← m137_natF_mul 8 4]

  have hJ3 : m137_hallJ3 L s = m137_natF 8 := by
    rw [hRel.2.1, hJ1, hJ2]
    dsimp only [L]
    rw [h4p2, ← m137_natF_mul 4 10, ← m137_natF_mul 2 4]
    have r40 : (m137_natF (4 * 10) : F) = m137_natF 40 := rfl
    have r8 : (m137_natF (2 * 4) : F) = m137_natF 8 := rfl
    rw [r40, r8, ← m137_natF_add 40 8]
    have r48 : (m137_natF (40 + 8) : F) = m137_natF 48 := rfl
    rw [r48]
    apply Eq.symm
    apply (eq_div_iff_mul_eq (ne_of_gt h6)).mpr
    rw [← m137_natF_mul 6 8]

  have hJ4 : m137_hallJ4 L s = m137_natF 5 := by
    rw [hRel.2.2, hJ3, hJ2]
    dsimp only [L]
    rw [h2p6, ← m137_natF_mul 2 8, ← m137_natF_mul 6 4]
    have r16 : (m137_natF (2 * 8) : F) = m137_natF 16 := rfl
    have r24 : (m137_natF (6 * 4) : F) = m137_natF 24 := rfl
    rw [r16, r24, ← m137_natF_add 16 24]
    have r40 : (m137_natF (16 + 24) : F) = m137_natF 40 := rfl
    rw [r40]
    apply Eq.symm
    apply (eq_div_iff_mul_eq (ne_of_gt h8)).mpr
    rw [← m137_natF_mul 8 5]

  have hLoss12_48 : m137_twoLoss12 L s = m137_natF 48 := by
    dsimp only [L, s, m137_twoLoss12, sq]
    have h12m6 : (m137_natF 12 : F) - m137_natF 6 = m137_natF 6 := by
      have hSplit : (m137_natF 12 : F) = m137_natF 6 + m137_natF 6 := m137_natF_add 6 6
      rw [hSplit, add_sub_cancel]
    rw [h4p2, h12m6, ← m137_natF_mul 4 2, ← m137_natF_mul 6 6]
    have r8 : (m137_natF (4 * 2) : F) = m137_natF 8 := rfl
    have r36 : (m137_natF (6 * 6) : F) = m137_natF 36 := rfl
    rw [r8, r36, ← m137_natF_mul 8 36]
    apply Eq.symm
    apply (eq_div_iff_mul_eq (ne_of_gt h6)).mpr
    rw [← m137_natF_mul 6 48]

  have hLoss23_24 : m137_twoLoss23 L s = m137_natF 24 := by
    dsimp only [L, s, m137_twoLoss23, sq]
    have h6m2 : (m137_natF 6 : F) - m137_natF 2 = m137_natF 4 := by
      have hSplit : (m137_natF 6 : F) = m137_natF 2 + m137_natF 4 := m137_natF_add 2 4
      rw [hSplit, add_comm (m137_natF 2) (m137_natF 4), add_sub_cancel]
    rw [h2p6, h6m2, ← m137_natF_mul 2 6, ← m137_natF_mul 4 4]
    have r12 : (m137_natF (2 * 6) : F) = m137_natF 12 := rfl
    have r16 : (m137_natF (4 * 4) : F) = m137_natF 16 := rfl
    rw [r12, r16, ← m137_natF_mul 12 16]
    apply Eq.symm
    apply (eq_div_iff_mul_eq (ne_of_gt h8)).mpr
    rw [← m137_natF_mul 8 24]

  have hLoss23Lt12 : m137_twoLoss23 L s < m137_twoLoss12 L s := by
    rw [hLoss23_24, hLoss12_48]
    have hSplit : (m137_natF 48 : F) = m137_natF 24 + m137_natF 24 := m137_natF_add 24 24
    rw [hSplit]
    apply lt_of_sub_pos
    rw [add_sub_cancel]
    exact h24

  have hAllHor : ∀ k : Nat, m137_ind3TwoE L (m137_schedA L k s) < m137_ind3TwoE L (m137_schedB L k s) :=
    fun k => ((m137_greedy_flux_dominates_all_horizons L s hL1 hL2 hL3 k).2 hLoss23Lt12).1

  have hj1_ne_j2 : m137_hallJ1 L s ≠ m137_hallJ2 L s := by
    rw [hJ1, hJ2]
    apply ne_of_gt
    have hSplit : (m137_natF 10 : F) = m137_natF 4 + m137_natF 6 := m137_natF_add 4 6
    rw [hSplit]
    apply lt_of_sub_pos
    rw [add_comm (m137_natF 4) (m137_natF 6), add_sub_cancel]
    exact h6

  have hEquil6 : m137_ind3EquilI L s = m137_natF 6 := by
    dsimp only [L, s, m137_ind3EquilI, m137_ind3TotalPhi, m137_ind3TotalL]
    rw [h4p2, ← m137_natF_add 6 6, ← m137_natF_mul 4 12, ← m137_natF_mul 2 6, ← m137_natF_mul 6 2]
    have r12 : (m137_natF (6 + 6) : F) = m137_natF 12 := rfl
    have r48 : (m137_natF (4 * 12) : F) = m137_natF 48 := rfl
    have r12a : (m137_natF (2 * 6) : F) = m137_natF 12 := rfl
    have r12b : (m137_natF (6 * 2) : F) = m137_natF 12 := rfl
    rw [r12, r48, r12a, r12b, ← m137_natF_add 48 12]
    have r60 : (m137_natF (48 + 12) : F) = m137_natF 60 := rfl
    rw [r60, ← m137_natF_add 60 12]
    have r72 : (m137_natF (60 + 12) : F) = m137_natF 72 := rfl
    rw [r72]
    apply Eq.symm
    apply (eq_div_iff_mul_eq (ne_of_gt h12)).mpr
    rw [← m137_natF_mul 12 6]

  have hRec := m137_single_hall_four_sample_blind_inductance_reconstruction L s hL1 hL2 hL3 hj1_ne_j2
  have hHid := m137_single_hall_inductance_free_hidden_current L s hL1 hL2 hL3 hj1_ne_j2
  have hHank := m137_single_hall_hankel_equilibrium_current_predictor L s hL1 hL2 hL3 hj1_ne_j2
  have hHank6 := hHank.2
  rw [hEquil6] at hHank6
  exact ⟨hKapHalf, hJ1, hJ2, hJ3, hJ4, hAllHor, hRec.2.2.1, hRec.2.2.2, hHid.2.2, hHank6, hEquil6⟩

end M137FluxSharingBraidHankelModule
