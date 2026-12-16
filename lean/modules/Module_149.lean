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
    (hRload : Rload ≠ 0)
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

  have _ := hRload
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

  have _ := hNat1
  exact ⟨hV0_24, hI0_2, hV1ss_30, hDich.1, hStiff.2.2.2, hBuck.2.2.2.2, hPart0, hTri24, hDich.2.1, hDich.2.2⟩

end M149BoostRHPZUndershootTriStateEliminationModule
