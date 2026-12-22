/-!
================================================================================
MODULE M139: EMERGENT PROJECTIVE MÖBIUS SENSOR DIVIDER THEOREM, FOUR-TAP
CROSS-RATIO COMPLETE DRIFT/LEAD-RESISTANCE INVARIANCE & BLIND RESISTANCE
RECONSTRUCTION
================================================================================
Constructed strictly bottom-up from raw elementary circuit building blocks
(Ohm's law and local nodal KCL) over an arbitrary `OrderedField F` (`Init`-only,
zero external imports, zero custom axioms, zero `propext`, zero `Quot.sound`,
zero `Classical.choice`, zero `sorryAx`).
================================================================================
-/

section M139ProjectiveMobiusCrossRatioMetrologyModule

/-- Loaded two-wire remote resistive sensor cable, bridge pull-up divider, and
    linear instrumentation-amplifier / ADC acquisition chain.
    - `V_exc`: bridge excitation supply voltage
    - `R_top`: local bridge upper reference pull-up resistance
    - `Rl1`: outgoing long-cable series lead-1 resistance (`v_b → v_p`)
    - `Rl2`: return long-cable series lead-2 resistance (`v_n → 0`)
    - `G_leak`: shunt cable / terminal-block insulation leakage conductance across `(v_p, v_n)`
    - `A_adc`: linear analog front-end + ADC gain
    - `V_off`: total front-end amplifier + ADC offset -/
structure m139_LoadedCableSensorChain (F : Type u) where
  V_exc  : F
  R_top  : F
  Rl1    : F
  Rl2    : F
  G_leak : F
  A_adc  : F
  V_off  : F

/-- Total two-wire cable series loop lead resistance `Rl1 + Rl2`. -/
def m139_leadSum {F : Type u} [OrderedField F] (S : m139_LoadedCableSensorChain F) : F :=
  S.Rl1 + S.Rl2

/-- Total unshunted bridge + cable series resistance `R_top + (Rl1 + Rl2)`. -/
def m139_loopSum {F : Type u} [OrderedField F] (S : m139_LoadedCableSensorChain F) : F :=
  S.R_top + (S.Rl1 + S.Rl2)

/-- Bridge sense-node numerator slope factor `1 + (Rl1 + Rl2) * G_leak`. -/
def m139_alpha {F : Type u} [OrderedField F] (S : m139_LoadedCableSensorChain F) : F :=
  1 + (S.Rl1 + S.Rl2) * S.G_leak

/-- Bridge sense-node numerator intercept `Rl1 + Rl2`. -/
def m139_beta {F : Type u} [OrderedField F] (S : m139_LoadedCableSensorChain F) : F :=
  S.Rl1 + S.Rl2

/-- Projective Möbius denominator `x`-coefficient `c = 1 + (R_top + (Rl1 + Rl2)) * G_leak`. -/
def m139_mobiusC {F : Type u} [OrderedField F] (S : m139_LoadedCableSensorChain F) : F :=
  1 + (S.R_top + (S.Rl1 + S.Rl2)) * S.G_leak

/-- Projective Möbius denominator constant `d = R_top + (Rl1 + Rl2)`. -/
def m139_mobiusD {F : Type u} [OrderedField F] (S : m139_LoadedCableSensorChain F) : F :=
  S.R_top + (S.Rl1 + S.Rl2)

/-- Projective Möbius numerator `x`-coefficient `a = (A_adc * V_exc) * alpha + V_off * c`. -/
def m139_mobiusA {F : Type u} [OrderedField F] (S : m139_LoadedCableSensorChain F) : F :=
  (S.A_adc * S.V_exc) * m139_alpha S + S.V_off * m139_mobiusC S

/-- Projective Möbius numerator constant `b = (A_adc * V_exc) * beta + V_off * d`. -/
def m139_mobiusB {F : Type u} [OrderedField F] (S : m139_LoadedCableSensorChain F) : F :=
  (S.A_adc * S.V_exc) * m139_beta S + S.V_off * m139_mobiusD S

/-- Fractional-linear (Möbius) evaluation `(a * x + b) / (c * x + d)`. -/
def m139_mobiusEval {F : Type u} [OrderedField F] (a b c d x : F) : F :=
  (a * x + b) / (c * x + d)

/-- Determinant `a * d - b * c` of a projective Möbius map. -/
def m139_mobiusDet {F : Type u} [OrderedField F] (a b c d : F) : F :=
  a * d - b * c

/-- Emergent ADC reading `y(x) = (a * x + b) / (c * x + d)` for switched remote termination `x`. -/
def m139_chainReading {F : Type u} [OrderedField F]
    (S : m139_LoadedCableSensorChain F) (x : F) : F :=
  m139_mobiusEval (m139_mobiusA S) (m139_mobiusB S) (m139_mobiusC S) (m139_mobiusD S) x

/-- Projective four-point cross-ratio `[z_x, z_0; z_1, z_2] = ((z_x - z_1) * (z_0 - z_2)) / ((z_x - z_2) * (z_0 - z_1))`. -/
def m139_crossRatio {F : Type u} [OrderedField F] (zx z0 z1 z2 : F) : F :=
  ((zx - z1) * (z0 - z2)) / ((zx - z2) * (z0 - z1))

/-- Universal pole-free closed-form blind reconstruction of `Rx` from arbitrary calibration
    resistances `(R0, R1, R2)` and their four ADC samples `(y_x, y_0, y_1, y_2)`. -/
def m139_blindRxReconstruct {F : Type u} [OrderedField F]
    (R0 R1 R2 y_x y_0 y_1 y_2 : F) : F :=
  let W1 := (y_x - y_1) * (y_0 - y_2)
  let W2 := (y_x - y_2) * (y_0 - y_1)
  (R1 * (W2 * (R0 - R2)) - R2 * (W1 * (R0 - R1))) /
    (W2 * (R0 - R2) - W1 * (R0 - R1))

/-- Direct inversion of `Rx` from `(R0, R1, R2)` and a measured cross-ratio `Lambda`. -/
def m139_rxFromCrossRatio {F : Type u} [OrderedField F]
    (R0 R1 R2 Lambda : F) : F :=
  (R1 * (R0 - R2) - R2 * (Lambda * (R0 - R1))) /
    ((R0 - R2) - Lambda * (R0 - R1))

/-- Naive 1-sample two-wire divider resistance estimator assuming nominal `V_exc_nom`,
    nominal ADC gain `A_nom`, zero offset, zero lead resistance, and zero cable leakage. -/
def m139_naiveTwoWireEst {F : Type u} [OrderedField F]
    (R_top V_exc_nom A_nom y_x : F) : F :=
  (R_top * y_x) / (A_nom * V_exc_nom - y_x)

/-- Industrial 3-wire RTD estimator subtracting `2 * Rl2` from the 2-wire loop resistance
    under the matched-lead assumption `Rl1 = Rl2`. -/
def m139_threeWireMatchedEst {F : Type u} [OrderedField F]
    (R_top V_exc_nom A_nom Rl2_sense y_x : F) : F :=
  m139_naiveTwoWireEst R_top V_exc_nom A_nom y_x - 2 * Rl2_sense

/-- Three-tap affine linear-interpolation estimator from two reference resistors `(R1, R2)`
    and three ADC readings `(y_x, y_1, y_2)`. -/
def m139_threeTapAffineEst {F : Type u} [OrderedField F]
    (R1 R2 y_x y_1 y_2 : F) : F :=
  R1 + (R2 - R1) * ((y_x - y_1) / (y_2 - y_1))

/-- Relative Jacobian condition number `(rho - 1) / (rho + 1)` of a geometric tap bracket
    `(0, R_c / rho, R_c, rho * R_c)` with geometric ratio `rho > 1`. -/
def m139_geomCondNumber {F : Type u} [OrderedField F] (rho : F) : F :=
  (rho - 1) / (rho + 1)

/-- Constructive natural-number embedding into `OrderedField F` (zero `OfNat` instances). -/
def m139_natF {F : Type u} [OrderedField F] : Nat → F
  | 0 => 0
  | Nat.succ k => m139_natF k + 1

-- ============================================================================
-- PRIVATE CONSTRUCTIVE ALGEBRAIC & ORDER HELPERS (ZERO AXIOMS)
-- ============================================================================

private theorem m139_natF_add {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m139_natF (a + b) : F) = m139_natF a + m139_natF b
  | 0 => by
      have h0 : (m139_natF 0 : F) = 0 := rfl
      rw [h0, add_zero]
      exact rfl
  | Nat.succ b => by
      have hs : (m139_natF (a + Nat.succ b) : F) = m139_natF (a + b) + 1 := rfl
      have hsb : (m139_natF (Nat.succ b) : F) = m139_natF b + 1 := rfl
      rw [hs, hsb, m139_natF_add a b, add_assoc]

private theorem m139_natF_mul {F : Type u} [OrderedField F] (a : Nat) :
    ∀ (b : Nat), (m139_natF (a * b) : F) = m139_natF a * m139_natF b
  | 0 => by
      have h0 : (m139_natF 0 : F) = 0 := rfl
      rw [h0, mul_zero]
      exact rfl
  | Nat.succ b => by
      have hm : (m139_natF (a * Nat.succ b) : F) = m139_natF (a * b + a) := rfl
      have hsb : (m139_natF (Nat.succ b) : F) = m139_natF b + 1 := rfl
      rw [hm, m139_natF_add (a * b) a, m139_natF_mul a b, hsb, mul_add, mul_one]

private theorem m139_natF_succ_pos {F : Type u} [OrderedField F] :
    ∀ (k : Nat), (0 : F) < m139_natF (Nat.succ k)
  | 0 => by
      have h1 : (m139_natF 1 : F) = 0 + 1 := rfl
      rw [h1, zero_add]
      exact OrderedField.zero_lt_one
  | Nat.succ k =>
      add_pos (m139_natF_succ_pos k) OrderedField.zero_lt_one

private theorem m139_div_eq_of_mul_eq {F : Type u} [OrderedField F]
    {a b c : F} (hb : b ≠ 0) (h : b * c = a) : a / b = c :=
  ((eq_div_iff_mul_eq hb).mpr h).symm

private theorem m139_mul_div_cancel_left_num {F : Type u} [OrderedField F]
    {k : F} (x : F) (hk : k ≠ 0) : (k * x) / k = x := by
  rw [mul_comm k x]
  exact mul_div_cancel_right x hk

private theorem m139_mul_div_assoc {F : Type u} [OrderedField F] (a b c : F) :
    a * (b / c) = (a * b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

private theorem m139_div_mul_assoc {F : Type u} [OrderedField F] (a b c : F) :
    (a / b) * c = (a * c) / b := by
  rw [mul_comm (a / b) c, m139_mul_div_assoc, mul_comm c a]

private theorem m139_div_ne_zero {F : Type u} [OrderedField F]
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : a / b ≠ 0 := by
  intro h0
  apply ha
  calc
    a = (a / b) * b := (div_mul_cancel a hb).symm
    _ = 0 * b := by rw [h0]
    _ = 0 := zero_mul b

private theorem m139_div_mul_div {F : Type u} [OrderedField F]
    {b d : F} (a c : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  apply (eq_div_iff_mul_eq (mul_ne_zero hb hd)).mpr
  calc
    (b * d) * ((a / b) * (c / d))
      = (b * (a / b)) * (d * (c / d)) := mul_mul_mul_comm b d (a / b) (c / d)
    _ = a * c := by rw [mul_div_cancel_left a hb, mul_div_cancel_left c hd]

private theorem m139_div_same_denom {F : Type u} [OrderedField F]
    {c d : F} (a : F) (hc : c ≠ 0) (hd : d ≠ 0) :
    (a / d) / (c / d) = a / c := by
  have hcd : c / d ≠ 0 := m139_div_ne_zero hc hd
  apply m139_div_eq_of_mul_eq hcd
  calc
    (c / d) * (a / c)
      = (c * a) / (d * c) := m139_div_mul_div c a hd hc
    _ = (c * a) / (c * d) := by rw [mul_comm d c]
    _ = a / d := by
        apply m139_div_eq_of_mul_eq (mul_ne_zero hc hd)
        calc
          (c * d) * (a / d)
            = c * (d * (a / d)) := mul_assoc c d (a / d)
          _ = c * a := by rw [mul_div_cancel_left a hd]

private theorem m139_mul_div_mul_left {F : Type u} [OrderedField F]
    {k b : F} (a : F) (hk : k ≠ 0) (hb : b ≠ 0) :
    (k * a) / (k * b) = a / b := by
  apply m139_div_eq_of_mul_eq (mul_ne_zero hk hb)
  calc
    (k * b) * (a / b)
      = k * (b * (a / b)) := mul_assoc k b (a / b)
    _ = k * a := by rw [mul_div_cancel_left a hb]

private theorem m139_div_sub_div {F : Type u} [OrderedField F]
    {b d : F} (a c : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b - c / d = (a * d - c * b) / (b * d) := by
  apply (eq_div_iff_mul_eq (mul_ne_zero hb hd)).mpr
  rw [mul_sub]
  have h1 : (b * d) * (a / b) = a * d := by
    rw [mul_comm b d, mul_assoc d b (a / b), mul_div_cancel_left a hb, mul_comm d a]
  have h2 : (b * d) * (c / d) = c * b := by
    rw [mul_assoc b d (c / d), mul_div_cancel_left c hd, mul_comm b c]
  rw [h1, h2]

private theorem m139_add_div_scalar {F : Type u} [OrderedField F]
    {d : F} (a b c : F) (hd : d ≠ 0) :
    a * (b / d) + c = (a * b + c * d) / d := by
  apply (eq_div_iff_mul_eq hd).mpr
  rw [mul_add, m139_mul_div_assoc a b d, mul_div_cancel_left (a * b) hd, mul_comm d c]

private theorem m139_sub_ne_zero_of_ne {F : Type u} [OrderedField F]
    {a b : F} (h : a ≠ b) : a - b ≠ 0 := by
  intro h0
  exact h (sub_eq_zero_iff.mp h0)

-- ============================================================================
-- THEOREM 1: EMERGENT LOADED-CABLE PROJECTIVE MÖBIUS TRANSFER FROM RAW KCL
-- ============================================================================
/-- **Theorem 1 (`m139_emergent_loaded_cable_mobius_transfer`)**:
    Starting purely from raw Ohm's law on `(R_top, Rl1, Rl2, G_leak, x)`, local nodal KCL
    at `(v_b, v_p, v_n)`, and linear ADC transfer `y = A_adc * v_b + V_off`, the ADC reading
    for any switched remote termination resistance `x` has the exact fractional-linear
    (Möbius) form `y = (a * x + b) / (c * x + d)` with explicit `(a, b, c, d)`. -/
theorem m139_emergent_loaded_cable_mobius_transfer {F : Type u} [OrderedField F]
    (S : m139_LoadedCableSensorChain F)
    {x v_b v_p v_n i_top i_l1 i_l2 i_leak i_x y : F}
    (hOhmTop  : S.V_exc - v_b = S.R_top * i_top)
    (hOhmL1   : v_b - v_p = S.Rl1 * i_l1)
    (hOhmL2   : v_n = S.Rl2 * i_l2)
    (hOhmLeak : i_leak = S.G_leak * (v_p - v_n))
    (hOhmX    : v_p - v_n = x * i_x)
    (hKCL_b   : i_top = i_l1)
    (hKCL_p   : i_l1 = i_leak + i_x)
    (hKCL_n   : i_leak + i_x = i_l2)
    (hADC     : y = S.A_adc * v_b + S.V_off)
    (hDen     : m139_mobiusC S * x + m139_mobiusD S ≠ 0) :
    (m139_mobiusC S * x + m139_mobiusD S) * i_x = S.V_exc ∧
    v_b = (S.V_exc * (m139_alpha S * x + m139_beta S)) /
            (m139_mobiusC S * x + m139_mobiusD S) ∧
    y = (m139_mobiusA S * x + m139_mobiusB S) /
          (m139_mobiusC S * x + m139_mobiusD S) ∧
    y = m139_chainReading S x := by
  have hi_leak : i_leak = (x * S.G_leak) * i_x := by
    rw [hOhmLeak, hOhmX, ← mul_assoc S.G_leak x i_x, mul_comm S.G_leak x]
  have hi_sum : i_leak + i_x = (x * S.G_leak + 1) * i_x := by
    rw [hi_leak, add_mul, one_mul]
  have hi_l1 : i_l1 = (x * S.G_leak + 1) * i_x := hKCL_p.trans hi_sum
  have hi_top : i_top = (x * S.G_leak + 1) * i_x := hKCL_b.trans hi_l1
  have hi_l2 : i_l2 = (x * S.G_leak + 1) * i_x := hKCL_n.symm.trans hi_sum

  have hvb_tel : v_b = ((v_b - v_p) + v_n) + (v_p - v_n) := by
    calc
      v_b = (v_b - v_p) + v_p := (sub_add_cancel v_b v_p).symm
      _ = (v_b - v_p) + ((v_p - v_n) + v_n) := by rw [sub_add_cancel v_p v_n]
      _ = (v_b - v_p) + (v_n + (v_p - v_n)) := by rw [add_comm (v_p - v_n) v_n]
      _ = ((v_b - v_p) + v_n) + (v_p - v_n) := (add_assoc (v_b - v_p) v_n (v_p - v_n)).symm

  have hLeadDrop : (v_b - v_p) + v_n = S.Rl1 * i_l1 + S.Rl2 * i_l2 := by
    rw [hOhmL1, hOhmL2]

  have hvb_ix : v_b = (m139_alpha S * x + m139_beta S) * i_x := by
    unfold m139_alpha m139_beta
    rw [hvb_tel, hLeadDrop, hOhmX, hi_l1, hi_l2]
    rw [← add_mul S.Rl1 S.Rl2 ((x * S.G_leak + 1) * i_x)]
    rw [← mul_assoc (S.Rl1 + S.Rl2) (x * S.G_leak + 1) i_x]
    rw [← add_mul ((S.Rl1 + S.Rl2) * (x * S.G_leak + 1)) x i_x]
    have hCoeff : (S.Rl1 + S.Rl2) * (x * S.G_leak + 1) + x =
        (1 + (S.Rl1 + S.Rl2) * S.G_leak) * x + (S.Rl1 + S.Rl2) := by
      calc
        (S.Rl1 + S.Rl2) * (x * S.G_leak + 1) + x
          = ((S.Rl1 + S.Rl2) * (x * S.G_leak) + (S.Rl1 + S.Rl2)) + x := by
              rw [mul_add, mul_one]
        _ = ((S.Rl1 + S.Rl2) * (x * S.G_leak) + x) + (S.Rl1 + S.Rl2) := by
              rw [add_assoc, add_comm (S.Rl1 + S.Rl2) x, ← add_assoc]
        _ = (1 * x + ((S.Rl1 + S.Rl2) * S.G_leak) * x) + (S.Rl1 + S.Rl2) := by
              have hReorder : (S.Rl1 + S.Rl2) * (x * S.G_leak) =
                  ((S.Rl1 + S.Rl2) * S.G_leak) * x := by
                rw [mul_comm x S.G_leak, ← mul_assoc]
              have h1x : (1 : F) * x = x := one_mul x
              rw [hReorder, add_comm (((S.Rl1 + S.Rl2) * S.G_leak) * x) x]
              rw [h1x]
        _ = (1 + (S.Rl1 + S.Rl2) * S.G_leak) * x + (S.Rl1 + S.Rl2) := by
              rw [← add_mul]
    rw [hCoeff]

  have hVexc_ix : (m139_mobiusC S * x + m139_mobiusD S) * i_x = S.V_exc := by
    apply Eq.symm
    calc
      S.V_exc = (S.V_exc - v_b) + v_b := (sub_add_cancel S.V_exc v_b).symm
      _ = S.R_top * ((x * S.G_leak + 1) * i_x) + (m139_alpha S * x + m139_beta S) * i_x := by
            rw [hOhmTop, hi_top, hvb_ix]
      _ = (S.R_top * (x * S.G_leak + 1) + (m139_alpha S * x + m139_beta S)) * i_x := by
            rw [← mul_assoc S.R_top (x * S.G_leak + 1) i_x, ← add_mul]
      _ = (m139_mobiusC S * x + m139_mobiusD S) * i_x := by
            unfold m139_alpha m139_beta m139_mobiusC m139_mobiusD
            have hDenCoeff : S.R_top * (x * S.G_leak + 1) +
                ((1 + (S.Rl1 + S.Rl2) * S.G_leak) * x + (S.Rl1 + S.Rl2)) =
                (1 + (S.R_top + (S.Rl1 + S.Rl2)) * S.G_leak) * x +
                  (S.R_top + (S.Rl1 + S.Rl2)) := by
              have hRtopExp : S.R_top * (x * S.G_leak + 1) =
                  (S.R_top * S.G_leak) * x + S.R_top := by
                rw [mul_add, mul_one, mul_comm x S.G_leak, ← mul_assoc]
              rw [hRtopExp, add_add_add_comm]
              rw [← add_mul (S.R_top * S.G_leak) (1 + (S.Rl1 + S.Rl2) * S.G_leak) x]
              have hSlope : S.R_top * S.G_leak + (1 + (S.Rl1 + S.Rl2) * S.G_leak) =
                  1 + (S.R_top + (S.Rl1 + S.Rl2)) * S.G_leak := by
                rw [← add_assoc, add_comm (S.R_top * S.G_leak) 1, add_assoc, ← add_mul]
              rw [hSlope]
            rw [hDenCoeff]

  have hix_eq : i_x = S.V_exc / (m139_mobiusC S * x + m139_mobiusD S) :=
    (eq_div_iff_mul_eq hDen).mpr hVexc_ix

  have hvb_eq : v_b = (S.V_exc * (m139_alpha S * x + m139_beta S)) /
      (m139_mobiusC S * x + m139_mobiusD S) := by
    rw [hvb_ix, hix_eq, m139_mul_div_assoc, mul_comm (m139_alpha S * x + m139_beta S) S.V_exc]

  have hy_eq : y = (m139_mobiusA S * x + m139_mobiusB S) /
      (m139_mobiusC S * x + m139_mobiusD S) := by
    rw [hADC, hvb_eq, m139_add_div_scalar S.A_adc _ S.V_off hDen]
    have hNum : S.A_adc * (S.V_exc * (m139_alpha S * x + m139_beta S)) +
        S.V_off * (m139_mobiusC S * x + m139_mobiusD S) =
        m139_mobiusA S * x + m139_mobiusB S := by
      unfold m139_mobiusA m139_mobiusB
      rw [← mul_assoc S.A_adc S.V_exc (m139_alpha S * x + m139_beta S)]
      rw [mul_add (S.A_adc * S.V_exc) (m139_alpha S * x) (m139_beta S)]
      rw [mul_add S.V_off (m139_mobiusC S * x) (m139_mobiusD S)]
      rw [← mul_assoc (S.A_adc * S.V_exc) (m139_alpha S) x]
      rw [← mul_assoc S.V_off (m139_mobiusC S) x]
      rw [add_add_add_comm, ← add_mul]
    rw [hNum]

  have hy_chain : y = m139_chainReading S x := hy_eq
  exact ⟨hVexc_ix, hvb_eq, hy_eq, hy_chain⟩

-- ============================================================================
-- THEOREM 2: CONSTRUCTIVE REMOTE OPEN-CIRCUIT ASYMPTOTE (i_x = 0 -> y = a / c)
-- ============================================================================
/-- **Theorem 2 (`m139_emergent_remote_open_circuit_asymptote`)**:
    When the remote probe multiplexer selects an open circuit (`i_x = 0`), raw Ohm's law
    and nodal KCL directly produce `y_open = a / c` for EVERY `G_leak ≥ 0` (including
    `G_leak = 0`), without invoking infinite resistances or calculus limits. -/
theorem m139_emergent_remote_open_circuit_asymptote {F : Type u} [OrderedField F]
    (S : m139_LoadedCableSensorChain F)
    {v_b v_p v_n i_top i_l1 i_l2 i_leak i_x y_open : F}
    (hOhmTop  : S.V_exc - v_b = S.R_top * i_top)
    (hOhmL1   : v_b - v_p = S.Rl1 * i_l1)
    (hOhmL2   : v_n = S.Rl2 * i_l2)
    (hOhmLeak : i_leak = S.G_leak * (v_p - v_n))
    (hOpen    : i_x = 0)
    (hKCL_b   : i_top = i_l1)
    (hKCL_p   : i_l1 = i_leak + i_x)
    (hKCL_n   : i_leak + i_x = i_l2)
    (hADC     : y_open = S.A_adc * v_b + S.V_off)
    (hCne     : m139_mobiusC S ≠ 0) :
    m139_mobiusC S * (v_p - v_n) = S.V_exc ∧
    v_b = (S.V_exc * m139_alpha S) / m139_mobiusC S ∧
    y_open = m139_mobiusA S / m139_mobiusC S := by
  have hi_sum : i_leak + i_x = S.G_leak * (v_p - v_n) := by
    rw [hOpen, add_zero, hOhmLeak]
  have hi_l1 : i_l1 = S.G_leak * (v_p - v_n) := hKCL_p.trans hi_sum
  have hi_top : i_top = S.G_leak * (v_p - v_n) := hKCL_b.trans hi_l1
  have hi_l2 : i_l2 = S.G_leak * (v_p - v_n) := hKCL_n.symm.trans hi_sum

  have hvb_tel : v_b = (v_p - v_n) + ((v_b - v_p) + v_n) := by
    calc
      v_b = (v_b - v_p) + v_p := (sub_add_cancel v_b v_p).symm
      _ = (v_b - v_p) + ((v_p - v_n) + v_n) := by rw [sub_add_cancel v_p v_n]
      _ = ((v_b - v_p) + (v_p - v_n)) + v_n := (add_assoc (v_b - v_p) (v_p - v_n) v_n).symm
      _ = ((v_p - v_n) + (v_b - v_p)) + v_n := by rw [add_comm (v_b - v_p) (v_p - v_n)]
      _ = (v_p - v_n) + ((v_b - v_p) + v_n) := add_assoc (v_p - v_n) (v_b - v_p) v_n

  have hLeadDrop : (v_b - v_p) + v_n = ((S.Rl1 + S.Rl2) * S.G_leak) * (v_p - v_n) :=
    calc
      (v_b - v_p) + v_n = S.Rl1 * i_l1 + S.Rl2 * i_l2 := by rw [hOhmL1, hOhmL2]
      _ = S.Rl1 * (S.G_leak * (v_p - v_n)) + S.Rl2 * (S.G_leak * (v_p - v_n)) := by
            rw [hi_l1, hi_l2]
      _ = ((S.Rl1 + S.Rl2) * S.G_leak) * (v_p - v_n) := by
            rw [← add_mul S.Rl1 S.Rl2 (S.G_leak * (v_p - v_n))]
            rw [← mul_assoc (S.Rl1 + S.Rl2) S.G_leak (v_p - v_n)]

  have hvb_u : v_b = m139_alpha S * (v_p - v_n) := by
    unfold m139_alpha
    rw [hvb_tel, hLeadDrop, add_mul 1 ((S.Rl1 + S.Rl2) * S.G_leak) (v_p - v_n), one_mul]

  have hCu : m139_mobiusC S * (v_p - v_n) = S.V_exc := by
    apply Eq.symm
    calc
      S.V_exc = (S.V_exc - v_b) + v_b := (sub_add_cancel S.V_exc v_b).symm
      _ = S.R_top * (S.G_leak * (v_p - v_n)) + m139_alpha S * (v_p - v_n) := by
            rw [hOhmTop, hi_top, hvb_u]
      _ = ((S.R_top * S.G_leak) + m139_alpha S) * (v_p - v_n) := by
            rw [← mul_assoc S.R_top S.G_leak (v_p - v_n), ← add_mul]
      _ = m139_mobiusC S * (v_p - v_n) := by
            unfold m139_alpha m139_mobiusC
            rw [← add_assoc (S.R_top * S.G_leak) 1 _, add_comm (S.R_top * S.G_leak) 1]
            rw [add_assoc 1 (S.R_top * S.G_leak) _, ← add_mul]

  have hu_eq : v_p - v_n = S.V_exc / m139_mobiusC S :=
    (eq_div_iff_mul_eq hCne).mpr hCu

  have hvb_eq : v_b = (S.V_exc * m139_alpha S) / m139_mobiusC S := by
    rw [hvb_u, hu_eq, m139_mul_div_assoc, mul_comm (m139_alpha S) S.V_exc]

  have hy_eq : y_open = m139_mobiusA S / m139_mobiusC S := by
    rw [hADC, hvb_eq, m139_add_div_scalar S.A_adc _ S.V_off hCne]
    unfold m139_mobiusA
    rw [← mul_assoc S.A_adc S.V_exc (m139_alpha S)]

  exact ⟨hCu, hvb_eq, hy_eq⟩

-- ============================================================================
-- THEOREM 3: MÖBIUS DETERMINANT COLLAPSE & STRICT POSITIVITY
-- ============================================================================
private theorem m139_chain_determinant_collapse {F : Type u} [OrderedField F]
    (S : m139_LoadedCableSensorChain F) :
    m139_mobiusA S * m139_mobiusD S - m139_mobiusB S * m139_mobiusC S =
      (S.A_adc * S.V_exc) * S.R_top := by
  unfold m139_mobiusA m139_mobiusB
  have hSubOff :
      ((S.A_adc * S.V_exc) * m139_alpha S + S.V_off * m139_mobiusC S) * m139_mobiusD S -
      ((S.A_adc * S.V_exc) * m139_beta S + S.V_off * m139_mobiusD S) * m139_mobiusC S =
      (S.A_adc * S.V_exc) * (m139_alpha S * m139_mobiusD S - m139_beta S * m139_mobiusC S) := by
    rw [add_mul, add_mul]
    have hOffEq : (S.V_off * m139_mobiusD S) * m139_mobiusC S =
        (S.V_off * m139_mobiusC S) * m139_mobiusD S := by
      rw [mul_assoc, mul_comm (m139_mobiusD S) (m139_mobiusC S), ← mul_assoc]
    rw [hOffEq]
    have hCancelR : ∀ (X Y Z : F), (X + Z) - (Y + Z) = X - Y := by
      intro X Y Z
      rw [sub_eq_add_neg (X + Z) (Y + Z), neg_add, add_add_add_comm, add_neg_cancel, add_zero, ← sub_eq_add_neg]
    rw [hCancelR]
    rw [mul_assoc (S.A_adc * S.V_exc) (m139_alpha S) (m139_mobiusD S)]
    rw [mul_assoc (S.A_adc * S.V_exc) (m139_beta S) (m139_mobiusC S)]
    rw [← mul_sub]
  rw [hSubOff]
  have hCore : m139_alpha S * m139_mobiusD S - m139_beta S * m139_mobiusC S = S.R_top := by
    unfold m139_alpha m139_beta m139_mobiusC m139_mobiusD
    rw [add_mul 1 ((S.Rl1 + S.Rl2) * S.G_leak) (S.R_top + (S.Rl1 + S.Rl2))]
    rw [one_mul]
    rw [mul_add (S.Rl1 + S.Rl2) 1 ((S.R_top + (S.Rl1 + S.Rl2)) * S.G_leak)]
    rw [mul_one]
    have hLeakEq : (S.Rl1 + S.Rl2) * ((S.R_top + (S.Rl1 + S.Rl2)) * S.G_leak) =
        ((S.Rl1 + S.Rl2) * S.G_leak) * (S.R_top + (S.Rl1 + S.Rl2)) := by
      rw [mul_comm (S.R_top + (S.Rl1 + S.Rl2)) S.G_leak, mul_assoc]
    rw [hLeakEq]
    have hCancelR : ∀ (X Y Z : F), (X + Z) - (Y + Z) = X - Y := by
      intro X Y Z
      rw [sub_eq_add_neg (X + Z) (Y + Z), neg_add, add_add_add_comm, add_neg_cancel, add_zero, ← sub_eq_add_neg]
    rw [hCancelR, add_sub_cancel]
  rw [hCore]

/-- **Theorem 3 (`m139_mobius_determinant_strict_positivity`)**:
    For positive excitation, positive ADC gain, positive bridge resistor, and non-negative
    passive cable parameters (`V_exc > 0, A_adc > 0, R_top > 0, Rl1 ≥ 0, Rl2 ≥ 0, G_leak ≥ 0`),
    the Möbius determinant collapses identically to `(A_adc * V_exc) * R_top`, is strictly
    positive (`a * d - b * c > 0` and `≠ 0`), and the denominator `c * x + d` is strictly
    positive (`> 0`) across the entire passive termination half-line `x ≥ 0`. -/
theorem m139_mobius_determinant_strict_positivity {F : Type u} [OrderedField F]
    (S : m139_LoadedCableSensorChain F)
    (hVexc  : (0 : F) < S.V_exc)
    (hAadc  : (0 : F) < S.A_adc)
    (hRtop  : (0 : F) < S.R_top)
    (hRl1   : (0 : F) ≤ S.Rl1)
    (hRl2   : (0 : F) ≤ S.Rl2)
    (hGleak : (0 : F) ≤ S.G_leak) :
    m139_mobiusA S * m139_mobiusD S - m139_mobiusB S * m139_mobiusC S =
      (S.A_adc * S.V_exc) * S.R_top ∧
    (0 : F) < m139_mobiusA S * m139_mobiusD S - m139_mobiusB S * m139_mobiusC S ∧
    m139_mobiusA S * m139_mobiusD S - m139_mobiusB S * m139_mobiusC S ≠ 0 ∧
    (0 : F) < m139_mobiusC S ∧
    (0 : F) < m139_mobiusD S ∧
    (∀ x : F, (0 : F) ≤ x → (0 : F) < m139_mobiusC S * x + m139_mobiusD S) := by
  have hCollapse := m139_chain_determinant_collapse S
  have hDetPos : (0 : F) < m139_mobiusA S * m139_mobiusD S - m139_mobiusB S * m139_mobiusC S := by
    rw [hCollapse]
    exact OrderedField.mul_pos (OrderedField.mul_pos hAadc hVexc) hRtop
  have hDetNe : m139_mobiusA S * m139_mobiusD S - m139_mobiusB S * m139_mobiusC S ≠ 0 :=
    ne_of_gt hDetPos
  have hLeadNN : (0 : F) ≤ S.Rl1 + S.Rl2 := add_nonneg hRl1 hRl2
  have hDPos : (0 : F) < m139_mobiusD S := by
    unfold m139_mobiusD
    exact add_pos_of_pos_of_nonneg hRtop hLeadNN
  have hCPos : (0 : F) < m139_mobiusC S := by
    unfold m139_mobiusC
    exact add_pos_of_pos_of_nonneg OrderedField.zero_lt_one
      (mul_nonneg (le_of_lt hDPos) hGleak)
  have hPoleFree : ∀ x : F, (0 : F) ≤ x → (0 : F) < m139_mobiusC S * x + m139_mobiusD S := by
    intro x hx
    exact add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt hCPos) hx) hDPos
  exact ⟨hCollapse, hDetPos, hDetNe, hCPos, hDPos, hPoleFree⟩

-- ============================================================================
-- THEOREM 4: EXACT MÖBIUS DIFFERENCE FACTORIZATION
-- ============================================================================
/-- **Theorem 4 (`m139_mobius_difference_factorization`)**:
    Key algebraic determinant difference identity over `OrderedField F`:
    `((a * u + b) / (c * u + d)) - ((a * w + b) / (c * w + d)) = ((a * d - b * c) * (u - w)) / ((c * u + d) * (c * w + d))`. -/
theorem m139_mobius_difference_factorization {F : Type u} [OrderedField F]
    (a b c d u w : F)
    (hu : c * u + d ≠ 0)
    (hw : c * w + d ≠ 0) :
    m139_mobiusEval a b c d u - m139_mobiusEval a b c d w =
      ((a * d - b * c) * (u - w)) / ((c * u + d) * (c * w + d)) := by
  unfold m139_mobiusEval
  rw [m139_div_sub_div (a * u + b) (a * w + b) hu hw]
  have hNum : (a * u + b) * (c * w + d) - (a * w + b) * (c * u + d) =
      (a * d - b * c) * (u - w) := by
    have hL : (a * u + b) * (c * w + d) =
        ((a * u) * (c * w) + b * d) + ((a * d) * u + (b * c) * w) := by
      rw [add_mul, mul_add, mul_add]
      have h1 : (a * u) * d = (a * d) * u := by
        rw [mul_assoc a u d, mul_comm u d, ← mul_assoc a d u]
      have h2 : b * (c * w) = (b * c) * w := (mul_assoc b c w).symm
      rw [h1, h2, add_comm ((b * c) * w) (b * d), add_add_add_comm]
    have hR : (a * w + b) * (c * u + d) =
        ((a * u) * (c * w) + b * d) + ((a * d) * w + (b * c) * u) := by
      rw [add_mul, mul_add, mul_add]
      have h0 : (a * w) * (c * u) = (a * u) * (c * w) := by
        rw [mul_mul_mul_comm a w c u, mul_mul_mul_comm a u c w, mul_comm w u]
      have h1 : (a * w) * d = (a * d) * w := by
        rw [mul_assoc a w d, mul_comm w d, ← mul_assoc a d w]
      have h2 : b * (c * u) = (b * c) * u := (mul_assoc b c u).symm
      rw [h0, h1, h2, add_comm ((b * c) * u) (b * d), add_add_add_comm]
    rw [hL, hR]
    have hCancelL : ∀ (Z X Y : F), (Z + X) - (Z + Y) = X - Y := by
      intro Z X Y
      rw [sub_eq_add_neg (Z + X) (Z + Y), neg_add, add_add_add_comm, add_neg_cancel, zero_add, ← sub_eq_add_neg]
    rw [hCancelL]
    calc
      ((a * d) * u + (b * c) * w) - ((a * d) * w + (b * c) * u)
        = ((a * d) * u - (a * d) * w) + ((b * c) * w - (b * c) * u) := by
            rw [sub_add_sub_comm]
      _ = (a * d) * (u - w) - (b * c) * (u - w) := by
            rw [← mul_sub (a * d) u w, ← mul_sub (b * c) w u]
            rw [← neg_sub u w, mul_neg (b * c) (u - w), ← sub_eq_add_neg]
      _ = (a * d - b * c) * (u - w) := (sub_mul (a * d) (b * c) (u - w)).symm
  rw [hNum]

-- ============================================================================
-- THEOREM 5: STRICT MONOTONICITY & INJECTIVITY OF LOADED SENSOR CHAIN
-- ============================================================================
/-- **Theorem 5 (`m139_loaded_chain_strict_monotonicity_and_injectivity`)**:
    Under positive excitation, ADC gain, and bridge upper resistor (`V_exc > 0, A_adc > 0,
    R_top > 0, Rl1 ≥ 0, Rl2 ≥ 0, G_leak ≥ 0`), `m139_chainReading S` is strictly increasing
    and injective across the entire passive domain `x ≥ 0`. -/
theorem m139_loaded_chain_strict_monotonicity_and_injectivity {F : Type u} [OrderedField F]
    (S : m139_LoadedCableSensorChain F)
    (hVexc  : (0 : F) < S.V_exc)
    (hAadc  : (0 : F) < S.A_adc)
    (hRtop  : (0 : F) < S.R_top)
    (hRl1   : (0 : F) ≤ S.Rl1)
    (hRl2   : (0 : F) ≤ S.Rl2)
    (hGleak : (0 : F) ≤ S.G_leak) :
    (∀ u w : F, (0 : F) ≤ u → (0 : F) ≤ w → u < w →
      m139_chainReading S u < m139_chainReading S w) ∧
    (∀ u w : F, (0 : F) ≤ u → (0 : F) ≤ w →
      (m139_chainReading S u = m139_chainReading S w ↔ u = w)) := by
  have hDetSuite := m139_mobius_determinant_strict_positivity S hVexc hAadc hRtop hRl1 hRl2 hGleak
  have hDetPos := hDetSuite.2.1
  have hDetNe  := hDetSuite.2.2.1
  have hPoles  := hDetSuite.2.2.2.2.2
  have hMono : ∀ u w : F, (0 : F) ≤ u → (0 : F) ≤ w → u < w →
      m139_chainReading S u < m139_chainReading S w := by
    intro u w hu hw hlt
    have hPu : (0 : F) < m139_mobiusC S * u + m139_mobiusD S := hPoles u hu
    have hPw : (0 : F) < m139_mobiusC S * w + m139_mobiusD S := hPoles w hw
    apply lt_of_sub_pos
    unfold m139_chainReading
    rw [m139_mobius_difference_factorization _ _ _ _ w u (ne_of_gt hPw) (ne_of_gt hPu)]
    exact div_pos
      (OrderedField.mul_pos hDetPos (sub_pos_of_lt hlt))
      (OrderedField.mul_pos hPw hPu)
  have hInj : ∀ u w : F, (0 : F) ≤ u → (0 : F) ≤ w →
      (m139_chainReading S u = m139_chainReading S w ↔ u = w) := by
    intro u w hu hw
    constructor
    · intro hEq
      have hPu : m139_mobiusC S * u + m139_mobiusD S ≠ 0 := ne_of_gt (hPoles u hu)
      have hPw : m139_mobiusC S * w + m139_mobiusD S ≠ 0 := ne_of_gt (hPoles w hw)
      have hSub0 : m139_chainReading S u - m139_chainReading S w = 0 :=
        sub_eq_zero_iff.mpr hEq
      unfold m139_chainReading at hSub0
      rw [m139_mobius_difference_factorization _ _ _ _ u w hPu hPw] at hSub0
      have hProd0 : (m139_mobiusA S * m139_mobiusD S - m139_mobiusB S * m139_mobiusC S) *
          (u - w) = 0 := by
        calc
          (m139_mobiusA S * m139_mobiusD S - m139_mobiusB S * m139_mobiusC S) * (u - w)
            = (((m139_mobiusA S * m139_mobiusD S - m139_mobiusB S * m139_mobiusC S) * (u - w)) /
                ((m139_mobiusC S * u + m139_mobiusD S) * (m139_mobiusC S * w + m139_mobiusD S))) *
                ((m139_mobiusC S * u + m139_mobiusD S) * (m139_mobiusC S * w + m139_mobiusD S)) :=
              (div_mul_cancel _ (mul_ne_zero hPu hPw)).symm
          _ = 0 * ((m139_mobiusC S * u + m139_mobiusD S) *
                (m139_mobiusC S * w + m139_mobiusD S)) := by rw [hSub0]
          _ = 0 := zero_mul _
      have huw0 : u - w = 0 := by
        apply eq_of_mul_right_cancel hDetNe
        rw [mul_comm (u - w) _, hProd0, zero_mul]
      exact sub_eq_zero_iff.mp huw0
    · intro hEq
      rw [hEq]
  exact ⟨hMono, hInj⟩

-- ============================================================================
-- THEOREM 6: FOUR-TAP PROJECTIVE CROSS-RATIO UNIVERSAL INVARIANCE
-- ============================================================================
private theorem m139_general_mobius_cross_ratio_invariance {F : Type u} [OrderedField F]
    (a b c d Rx R0 R1 R2 : F)
    (hDet : a * d - b * c ≠ 0)
    (hPx  : c * Rx + d ≠ 0)
    (hP0  : c * R0 + d ≠ 0)
    (hP1  : c * R1 + d ≠ 0)
    (hP2  : c * R2 + d ≠ 0)
    (hx2  : Rx ≠ R2)
    (h01  : R0 ≠ R1) :
    let y := m139_mobiusEval a b c d
    ((y Rx - y R1) * (y R0 - y R2)) / ((y Rx - y R2) * (y R0 - y R1)) =
      ((Rx - R1) * (R0 - R2)) / ((Rx - R2) * (R0 - R1)) := by
  intro y
  have hDiff_x1 : y Rx - y R1 = ((a * d - b * c) * (Rx - R1)) / ((c * Rx + d) * (c * R1 + d)) :=
    m139_mobius_difference_factorization a b c d Rx R1 hPx hP1
  have hDiff_02 : y R0 - y R2 = ((a * d - b * c) * (R0 - R2)) / ((c * R0 + d) * (c * R2 + d)) :=
    m139_mobius_difference_factorization a b c d R0 R2 hP0 hP2
  have hDiff_x2 : y Rx - y R2 = ((a * d - b * c) * (Rx - R2)) / ((c * Rx + d) * (c * R2 + d)) :=
    m139_mobius_difference_factorization a b c d Rx R2 hPx hP2
  have hDiff_01 : y R0 - y R1 = ((a * d - b * c) * (R0 - R1)) / ((c * R0 + d) * (c * R1 + d)) :=
    m139_mobius_difference_factorization a b c d R0 R1 hP0 hP1
  rw [hDiff_x1, hDiff_02, hDiff_x2, hDiff_01]
  rw [m139_div_mul_div _ _ (mul_ne_zero hPx hP1) (mul_ne_zero hP0 hP2)]
  rw [m139_div_mul_div _ _ (mul_ne_zero hPx hP2) (mul_ne_zero hP0 hP1)]
  have hDenPerm : ((c * Rx + d) * (c * R2 + d)) * ((c * R0 + d) * (c * R1 + d)) =
      ((c * Rx + d) * (c * R1 + d)) * ((c * R0 + d) * (c * R2 + d)) := by
    rw [mul_mul_mul_comm (c * Rx + d) (c * R2 + d) (c * R0 + d) (c * R1 + d)]
    rw [mul_comm (c * R2 + d) (c * R1 + d)]
    rw [← mul_mul_mul_comm (c * Rx + d) (c * R1 + d) (c * R0 + d) (c * R2 + d)]
  rw [hDenPerm]
  have hD2 : (a * d - b * c) * (a * d - b * c) ≠ 0 := mul_ne_zero hDet hDet
  have hRDenNe : (Rx - R2) * (R0 - R1) ≠ 0 :=
    mul_ne_zero (m139_sub_ne_zero_of_ne hx2) (m139_sub_ne_zero_of_ne h01)
  have hNumReorder1 : ((a * d - b * c) * (Rx - R1)) * ((a * d - b * c) * (R0 - R2)) =
      ((a * d - b * c) * (a * d - b * c)) * ((Rx - R1) * (R0 - R2)) :=
    mul_mul_mul_comm _ _ _ _
  have hNumReorder2 : ((a * d - b * c) * (Rx - R2)) * ((a * d - b * c) * (R0 - R1)) =
      ((a * d - b * c) * (a * d - b * c)) * ((Rx - R2) * (R0 - R1)) :=
    mul_mul_mul_comm _ _ _ _
  rw [hNumReorder1, hNumReorder2]
  have hCommonDenNe : ((c * Rx + d) * (c * R1 + d)) * ((c * R0 + d) * (c * R2 + d)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hPx hP1) (mul_ne_zero hP0 hP2)
  rw [m139_div_same_denom _ (mul_ne_zero hD2 hRDenNe) hCommonDenNe]
  exact m139_mul_div_mul_left ((Rx - R1) * (R0 - R2)) hD2 hRDenNe

/-- **Theorem 6 (`m139_emergent_four_tap_cross_ratio_universal_invariance`)**:
    For ANY non-zero excitation `V_exc ≠ 0` (positive DC or negative/chopped AC), ANY non-zero
    ADC gain `A_adc ≠ 0` (non-inverting or inverting), ANY offset `V_off`, ANY `R_top ≠ 0`,
    ANY asymmetric cable lead resistances `(Rl1, Rl2)`, and ANY shunt cable leakage `G_leak`,
    the 4-sample ADC cross-ratio equals the pure resistance cross-ratio IDENTICALLY! -/
theorem m139_emergent_four_tap_cross_ratio_universal_invariance {F : Type u} [OrderedField F]
    (S : m139_LoadedCableSensorChain F)
    (Rx R0 R1 R2 : F)
    (hVexc : S.V_exc ≠ 0)
    (hAadc : S.A_adc ≠ 0)
    (hRtop : S.R_top ≠ 0)
    (hPx   : m139_mobiusC S * Rx + m139_mobiusD S ≠ 0)
    (hP0   : m139_mobiusC S * R0 + m139_mobiusD S ≠ 0)
    (hP1   : m139_mobiusC S * R1 + m139_mobiusD S ≠ 0)
    (hP2   : m139_mobiusC S * R2 + m139_mobiusD S ≠ 0)
    (hx2   : Rx ≠ R2)
    (h01   : R0 ≠ R1) :
    ((m139_chainReading S Rx - m139_chainReading S R1) *
      (m139_chainReading S R0 - m139_chainReading S R2)) /
    ((m139_chainReading S Rx - m139_chainReading S R2) *
      (m139_chainReading S R0 - m139_chainReading S R1)) =
      ((Rx - R1) * (R0 - R2)) / ((Rx - R2) * (R0 - R1)) ∧
    m139_crossRatio (m139_chainReading S Rx) (m139_chainReading S R0)
      (m139_chainReading S R1) (m139_chainReading S R2) =
      m139_crossRatio Rx R0 R1 R2 := by
  have hDet : m139_mobiusA S * m139_mobiusD S - m139_mobiusB S * m139_mobiusC S ≠ 0 := by
    rw [m139_chain_determinant_collapse S]
    exact mul_ne_zero (mul_ne_zero hAadc hVexc) hRtop
  have hInv := m139_general_mobius_cross_ratio_invariance
    (m139_mobiusA S) (m139_mobiusB S) (m139_mobiusC S) (m139_mobiusD S)
    Rx R0 R1 R2 hDet hPx hP0 hP1 hP2 hx2 h01
  exact ⟨hInv, hInv⟩

-- ============================================================================
-- THEOREM 7: SHORT / OPEN / REF & (0, R_ref, 2*R_ref) THREE-CALIBRATION LAWS
-- ============================================================================
private theorem m139_asymptote_sub_mobius {F : Type u} [OrderedField F]
    (a b c d u : F) (hc : c ≠ 0) (hu : c * u + d ≠ 0) :
    a / c - m139_mobiusEval a b c d u = (a * d - b * c) / (c * (c * u + d)) := by
  unfold m139_mobiusEval
  rw [m139_div_sub_div a (a * u + b) hc hu]
  have hNum : a * (c * u + d) - (a * u + b) * c = a * d - b * c := by
    rw [mul_add a (c * u) d, add_mul (a * u) b c]
    have h1 : (a * u) * c = a * (c * u) := by
      rw [mul_assoc a u c, mul_comm u c]
    rw [h1, mul_comm b c]
    have hCancelL : ∀ (Z X Y : F), (Z + X) - (Z + Y) = X - Y := by
      intro Z X Y
      rw [sub_eq_add_neg (Z + X) (Z + Y), neg_add, add_add_add_comm, add_neg_cancel, zero_add, ← sub_eq_add_neg]
    rw [hCancelL]
  rw [hNum]

/-- **Theorem 7 (`m139_short_open_ref_three_calibration_simplification`)**:
    1. When the remote calibration taps are a dead short (`R0 = 0`), a precision reference
       (`R1 = R_ref ≠ 0`), and the open-circuit tap (`y_inf = a / c` from `i_x = 0`),
       `Rx` collapses to the 1-line rational formula:
       `Rx = (R_ref * ((y_x - y_0) * (y_inf - y_ref))) / ((y_inf - y_x) * (y_ref - y_0))`.
    2. When the open tap is replaced by a finite second reference `R2 = 2 * R_ref`,
       `Rx` collapses for EVERY `Rx` (pole-free denominator!) to:
       `Rx = ((2 * R_ref) * ((y_x - y_0) * (y_2 - y_ref))) / ((y_x - y_0) * (y_2 - y_ref) + (y_2 - y_x) * (y_ref - y_0))`. -/
theorem m139_short_open_ref_three_calibration_simplification {F : Type u} [OrderedField F]
    (S : m139_LoadedCableSensorChain F)
    (Rx R_ref : F)
    (hVexc : S.V_exc ≠ 0)
    (hAadc : S.A_adc ≠ 0)
    (hRtop : S.R_top ≠ 0)
    (hRref : R_ref ≠ 0)
    (hCne  : m139_mobiusC S ≠ 0)
    (hDne  : m139_mobiusD S ≠ 0)
    (hPx   : m139_mobiusC S * Rx + m139_mobiusD S ≠ 0)
    (hPref : m139_mobiusC S * R_ref + m139_mobiusD S ≠ 0)
    (hP2   : m139_mobiusC S * (2 * R_ref) + m139_mobiusD S ≠ 0) :
    let y_x   := m139_chainReading S Rx
    let y_0   := m139_chainReading S 0
    let y_ref := m139_chainReading S R_ref
    let y_2   := m139_chainReading S (2 * R_ref)
    let y_inf := m139_mobiusA S / m139_mobiusC S
    (y_inf - y_x) * (y_ref - y_0) ≠ 0 ∧
    (R_ref * ((y_x - y_0) * (y_inf - y_ref))) / ((y_inf - y_x) * (y_ref - y_0)) = Rx ∧
    (y_x - y_0) * (y_2 - y_ref) + (y_2 - y_x) * (y_ref - y_0) ≠ 0 ∧
    ((2 * R_ref) * ((y_x - y_0) * (y_2 - y_ref))) /
      ((y_x - y_0) * (y_2 - y_ref) + (y_2 - y_x) * (y_ref - y_0)) = Rx := by
  have hDet : m139_mobiusA S * m139_mobiusD S - m139_mobiusB S * m139_mobiusC S ≠ 0 := by
    rw [m139_chain_determinant_collapse S]
    exact mul_ne_zero (mul_ne_zero hAadc hVexc) hRtop
  have hP0 : m139_mobiusC S * 0 + m139_mobiusD S ≠ 0 := by
    rw [mul_zero, zero_add]
    exact hDne

  intro y_x y_0 y_ref y_2 y_inf

  have hyx_0 : y_x - y_0 =
      ((m139_mobiusA S * m139_mobiusD S - m139_mobiusB S * m139_mobiusC S) * Rx) /
        ((m139_mobiusC S * Rx + m139_mobiusD S) * (m139_mobiusC S * 0 + m139_mobiusD S)) := by
    have hRaw := m139_mobius_difference_factorization
      (m139_mobiusA S) (m139_mobiusB S) (m139_mobiusC S) (m139_mobiusD S) Rx 0 hPx hP0
    rw [sub_zero Rx] at hRaw
    exact hRaw
  have hyref_0 : y_ref - y_0 =
      ((m139_mobiusA S * m139_mobiusD S - m139_mobiusB S * m139_mobiusC S) * R_ref) /
        ((m139_mobiusC S * R_ref + m139_mobiusD S) * (m139_mobiusC S * 0 + m139_mobiusD S)) := by
    have hRaw := m139_mobius_difference_factorization
      (m139_mobiusA S) (m139_mobiusB S) (m139_mobiusC S) (m139_mobiusD S) R_ref 0 hPref hP0
    rw [sub_zero R_ref] at hRaw
    exact hRaw
  have hyinf_ref : y_inf - y_ref =
      (m139_mobiusA S * m139_mobiusD S - m139_mobiusB S * m139_mobiusC S) /
        (m139_mobiusC S * (m139_mobiusC S * R_ref + m139_mobiusD S)) :=
    m139_asymptote_sub_mobius
      (m139_mobiusA S) (m139_mobiusB S) (m139_mobiusC S) (m139_mobiusD S) R_ref hCne hPref
  have hyinf_x : y_inf - y_x =
      (m139_mobiusA S * m139_mobiusD S - m139_mobiusB S * m139_mobiusC S) /
        (m139_mobiusC S * (m139_mobiusC S * Rx + m139_mobiusD S)) :=
    m139_asymptote_sub_mobius
      (m139_mobiusA S) (m139_mobiusB S) (m139_mobiusC S) (m139_mobiusD S) Rx hCne hPx

  have hOpenDenNe : (y_inf - y_x) * (y_ref - y_0) ≠ 0 := by
    rw [hyinf_x, hyref_0]
    exact mul_ne_zero
      (m139_div_ne_zero hDet (mul_ne_zero hCne hPx))
      (m139_div_ne_zero (mul_ne_zero hDet hRref) (mul_ne_zero hPref hP0))

  have hOpenRatio : ((y_x - y_0) * (y_inf - y_ref)) / ((y_inf - y_x) * (y_ref - y_0)) =
      Rx / R_ref := by
    rw [hyx_0, hyinf_ref, hyinf_x, hyref_0]
    rw [m139_div_mul_div _ _ (mul_ne_zero hPx hP0) (mul_ne_zero hCne hPref)]
    rw [m139_div_mul_div _ _ (mul_ne_zero hCne hPx) (mul_ne_zero hPref hP0)]
    have hDenEq :
        (m139_mobiusC S * (m139_mobiusC S * Rx + m139_mobiusD S)) *
          ((m139_mobiusC S * R_ref + m139_mobiusD S) * (m139_mobiusC S * 0 + m139_mobiusD S)) =
        ((m139_mobiusC S * Rx + m139_mobiusD S) * (m139_mobiusC S * 0 + m139_mobiusD S)) *
          (m139_mobiusC S * (m139_mobiusC S * R_ref + m139_mobiusD S)) := by
      rw [mul_comm (m139_mobiusC S) (m139_mobiusC S * Rx + m139_mobiusD S)]
      rw [mul_mul_mul_comm (m139_mobiusC S * Rx + m139_mobiusD S) (m139_mobiusC S)
            (m139_mobiusC S * R_ref + m139_mobiusD S) (m139_mobiusC S * 0 + m139_mobiusD S)]
      rw [mul_comm ((m139_mobiusC S * Rx + m139_mobiusD S) * (m139_mobiusC S * R_ref + m139_mobiusD S)) _]
      rw [mul_comm (m139_mobiusC S) (m139_mobiusC S * 0 + m139_mobiusD S)]
      rw [mul_mul_mul_comm (m139_mobiusC S * 0 + m139_mobiusD S) (m139_mobiusC S)
            (m139_mobiusC S * Rx + m139_mobiusD S) (m139_mobiusC S * R_ref + m139_mobiusD S)]
      rw [mul_comm (m139_mobiusC S * 0 + m139_mobiusD S) (m139_mobiusC S * Rx + m139_mobiusD S)]
    rw [hDenEq]
    have hCommonDen :
        ((m139_mobiusC S * Rx + m139_mobiusD S) * (m139_mobiusC S * 0 + m139_mobiusD S)) *
          (m139_mobiusC S * (m139_mobiusC S * R_ref + m139_mobiusD S)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hPx hP0) (mul_ne_zero hCne hPref)
    have hD2 : (m139_mobiusA S * m139_mobiusD S - m139_mobiusB S * m139_mobiusC S) *
        (m139_mobiusA S * m139_mobiusD S - m139_mobiusB S * m139_mobiusC S) ≠ 0 :=
      mul_ne_zero hDet hDet
    rw [mul_comm (_ * Rx) _, ← mul_assoc _ _ Rx, ← mul_assoc _ _ R_ref]
    rw [m139_div_same_denom _ (mul_ne_zero hD2 hRref) hCommonDen]
    exact m139_mul_div_mul_left Rx hD2 hRref

  have hOpenRx : (R_ref * ((y_x - y_0) * (y_inf - y_ref))) / ((y_inf - y_x) * (y_ref - y_0)) = Rx := by
    rw [← m139_mul_div_assoc R_ref _ _, hOpenRatio, mul_div_cancel_left Rx hRref]

  have h2RsubR : 2 * R_ref - R_ref = R_ref := by
    have hTwo : (2 : F) = 1 + 1 := rfl
    rw [hTwo, add_mul, one_mul, add_sub_cancel]
  have hy2_ref : y_2 - y_ref =
      ((m139_mobiusA S * m139_mobiusD S - m139_mobiusB S * m139_mobiusC S) * R_ref) /
        ((m139_mobiusC S * (2 * R_ref) + m139_mobiusD S) * (m139_mobiusC S * R_ref + m139_mobiusD S)) := by
    have hRaw := m139_mobius_difference_factorization
      (m139_mobiusA S) (m139_mobiusB S) (m139_mobiusC S) (m139_mobiusD S) (2 * R_ref) R_ref hP2 hPref
    rw [h2RsubR] at hRaw
    exact hRaw
  have hy2_x : y_2 - y_x =
      ((m139_mobiusA S * m139_mobiusD S - m139_mobiusB S * m139_mobiusC S) * (2 * R_ref - Rx)) /
        ((m139_mobiusC S * (2 * R_ref) + m139_mobiusD S) * (m139_mobiusC S * Rx + m139_mobiusD S)) :=
    m139_mobius_difference_factorization
      (m139_mobiusA S) (m139_mobiusB S) (m139_mobiusC S) (m139_mobiusD S) (2 * R_ref) Rx hP2 hPx

  have hQdenNe :
      ((m139_mobiusC S * Rx + m139_mobiusD S) * (m139_mobiusC S * 0 + m139_mobiusD S)) *
        ((m139_mobiusC S * (2 * R_ref) + m139_mobiusD S) *
          (m139_mobiusC S * R_ref + m139_mobiusD S)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hPx hP0) (mul_ne_zero hP2 hPref)

  have hTermA : (y_x - y_0) * (y_2 - y_ref) =
      ((((m139_mobiusA S * m139_mobiusD S - m139_mobiusB S * m139_mobiusC S) *
          (m139_mobiusA S * m139_mobiusD S - m139_mobiusB S * m139_mobiusC S)) * R_ref) * Rx) /
      (((m139_mobiusC S * Rx + m139_mobiusD S) * (m139_mobiusC S * 0 + m139_mobiusD S)) *
        ((m139_mobiusC S * (2 * R_ref) + m139_mobiusD S) *
          (m139_mobiusC S * R_ref + m139_mobiusD S))) := by
    rw [hyx_0, hy2_ref]
    rw [m139_div_mul_div _ _ (mul_ne_zero hPx hP0) (mul_ne_zero hP2 hPref)]
    rw [mul_mul_mul_comm _ Rx _ R_ref, mul_comm Rx R_ref, ← mul_assoc (_ * _) R_ref Rx]

  have hTermB : (y_2 - y_x) * (y_ref - y_0) =
      ((((m139_mobiusA S * m139_mobiusD S - m139_mobiusB S * m139_mobiusC S) *
          (m139_mobiusA S * m139_mobiusD S - m139_mobiusB S * m139_mobiusC S)) * R_ref) *
        (2 * R_ref - Rx)) /
      (((m139_mobiusC S * Rx + m139_mobiusD S) * (m139_mobiusC S * 0 + m139_mobiusD S)) *
        ((m139_mobiusC S * (2 * R_ref) + m139_mobiusD S) *
          (m139_mobiusC S * R_ref + m139_mobiusD S))) := by
    rw [hy2_x, hyref_0]
    rw [m139_div_mul_div _ _ (mul_ne_zero hP2 hPx) (mul_ne_zero hPref hP0)]
    have hDenSwap :
        ((m139_mobiusC S * (2 * R_ref) + m139_mobiusD S) *
          (m139_mobiusC S * Rx + m139_mobiusD S)) *
        ((m139_mobiusC S * R_ref + m139_mobiusD S) *
          (m139_mobiusC S * 0 + m139_mobiusD S)) =
        ((m139_mobiusC S * Rx + m139_mobiusD S) * (m139_mobiusC S * 0 + m139_mobiusD S)) *
        ((m139_mobiusC S * (2 * R_ref) + m139_mobiusD S) *
          (m139_mobiusC S * R_ref + m139_mobiusD S)) := by
      rw [mul_comm (m139_mobiusC S * (2 * R_ref) + m139_mobiusD S)
            (m139_mobiusC S * Rx + m139_mobiusD S)]
      rw [mul_comm (m139_mobiusC S * R_ref + m139_mobiusD S)
            (m139_mobiusC S * 0 + m139_mobiusD S)]
      exact mul_mul_mul_comm _ _ _ _
    rw [hDenSwap]
    rw [mul_mul_mul_comm _ (2 * R_ref - Rx) _ R_ref]
    rw [mul_comm (2 * R_ref - Rx) R_ref, ← mul_assoc (_ * _) R_ref (2 * R_ref - Rx)]

  have hSumTerms : (y_x - y_0) * (y_2 - y_ref) + (y_2 - y_x) * (y_ref - y_0) =
      ((((m139_mobiusA S * m139_mobiusD S - m139_mobiusB S * m139_mobiusC S) *
          (m139_mobiusA S * m139_mobiusD S - m139_mobiusB S * m139_mobiusC S)) * R_ref) *
        (2 * R_ref)) /
      (((m139_mobiusC S * Rx + m139_mobiusD S) * (m139_mobiusC S * 0 + m139_mobiusD S)) *
        ((m139_mobiusC S * (2 * R_ref) + m139_mobiusD S) *
          (m139_mobiusC S * R_ref + m139_mobiusD S))) := by
    rw [hTermA, hTermB, div_eq_mul_inv, div_eq_mul_inv, ← add_mul, ← div_eq_mul_inv]
    rw [← mul_add _ Rx (2 * R_ref - Rx), add_comm Rx (2 * R_ref - Rx), sub_add_cancel]

  have h2Rne : 2 * R_ref ≠ 0 := mul_ne_zero two_ne_zero hRref
  have hD2R : ((m139_mobiusA S * m139_mobiusD S - m139_mobiusB S * m139_mobiusC S) *
      (m139_mobiusA S * m139_mobiusD S - m139_mobiusB S * m139_mobiusC S)) * R_ref ≠ 0 :=
    mul_ne_zero (mul_ne_zero hDet hDet) hRref

  have hFinDenNe : (y_x - y_0) * (y_2 - y_ref) + (y_2 - y_x) * (y_ref - y_0) ≠ 0 := by
    rw [hSumTerms]
    exact m139_div_ne_zero (mul_ne_zero hD2R h2Rne) hQdenNe

  have hFinRx : ((2 * R_ref) * ((y_x - y_0) * (y_2 - y_ref))) /
      ((y_x - y_0) * (y_2 - y_ref) + (y_2 - y_x) * (y_ref - y_0)) = Rx := by
    rw [hSumTerms, hTermA, m139_mul_div_assoc (2 * R_ref) _ _]
    rw [← mul_assoc (2 * R_ref) _ Rx, mul_comm (2 * R_ref) _]
    rw [m139_div_same_denom _ (mul_ne_zero hD2R h2Rne) hQdenNe]
    exact m139_mul_div_cancel_left_num Rx (mul_ne_zero hD2R h2Rne)

  exact ⟨hOpenDenNe, hOpenRx, hFinDenNe, hFinRx⟩

-- ============================================================================
-- THEOREM 8: UNIVERSAL CLOSED-FORM BLIND Rx INVERSION (POLE-FREE FOR ALL Rx)
-- ============================================================================
/-- **Theorem 8 (`m139_blind_rx_closed_form_inversion`)**:
    Given ANY three pairwise-distinct calibration resistances `(R0, R1, R2)` and four ADC
    samples `(y_x, y_0, y_1, y_2)` from `m139_chainReading S`, the closed-form rational
    estimator `m139_blindRxReconstruct R0 R1 R2 y_x y_0 y_1 y_2` has a provably non-zero
    denominator for EVERY `Rx` (even when `Rx ∈ {R0, R1, R2}`) and recovers `Rx` with
    ZERO algebraic error and zero knowledge of `(V_exc, A_adc, V_off, R_top, Rl1, Rl2, G_leak)`. -/
theorem m139_blind_rx_closed_form_inversion {F : Type u} [OrderedField F]
    (S : m139_LoadedCableSensorChain F)
    (Rx R0 R1 R2 : F)
    (hVexc : S.V_exc ≠ 0)
    (hAadc : S.A_adc ≠ 0)
    (hRtop : S.R_top ≠ 0)
    (h01   : R0 ≠ R1)
    (h02   : R0 ≠ R2)
    (h12   : R1 ≠ R2)
    (hPx   : m139_mobiusC S * Rx + m139_mobiusD S ≠ 0)
    (hP0   : m139_mobiusC S * R0 + m139_mobiusD S ≠ 0)
    (hP1   : m139_mobiusC S * R1 + m139_mobiusD S ≠ 0)
    (hP2   : m139_mobiusC S * R2 + m139_mobiusD S ≠ 0) :
    let y_x := m139_chainReading S Rx
    let y_0 := m139_chainReading S R0
    let y_1 := m139_chainReading S R1
    let y_2 := m139_chainReading S R2
    let W1  := (y_x - y_1) * (y_0 - y_2)
    let W2  := (y_x - y_2) * (y_0 - y_1)
    W2 * (R0 - R2) - W1 * (R0 - R1) ≠ 0 ∧
    m139_blindRxReconstruct R0 R1 R2 y_x y_0 y_1 y_2 = Rx := by
  have hDet : m139_mobiusA S * m139_mobiusD S - m139_mobiusB S * m139_mobiusC S ≠ 0 := by
    rw [m139_chain_determinant_collapse S]
    exact mul_ne_zero (mul_ne_zero hAadc hVexc) hRtop

  intro y_x y_0 y_1 y_2 W1 W2
  have hQne :
      ((m139_mobiusC S * Rx + m139_mobiusD S) * (m139_mobiusC S * R1 + m139_mobiusD S)) *
        ((m139_mobiusC S * R0 + m139_mobiusD S) * (m139_mobiusC S * R2 + m139_mobiusD S)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hPx hP1) (mul_ne_zero hP0 hP2)

  have hyx_1 : y_x - y_1 =
      ((m139_mobiusA S * m139_mobiusD S - m139_mobiusB S * m139_mobiusC S) * (Rx - R1)) /
        ((m139_mobiusC S * Rx + m139_mobiusD S) * (m139_mobiusC S * R1 + m139_mobiusD S)) :=
    m139_mobius_difference_factorization
      (m139_mobiusA S) (m139_mobiusB S) (m139_mobiusC S) (m139_mobiusD S) Rx R1 hPx hP1
  have hy0_2 : y_0 - y_2 =
      ((m139_mobiusA S * m139_mobiusD S - m139_mobiusB S * m139_mobiusC S) * (R0 - R2)) /
        ((m139_mobiusC S * R0 + m139_mobiusD S) * (m139_mobiusC S * R2 + m139_mobiusD S)) :=
    m139_mobius_difference_factorization
      (m139_mobiusA S) (m139_mobiusB S) (m139_mobiusC S) (m139_mobiusD S) R0 R2 hP0 hP2
  have hyx_2 : y_x - y_2 =
      ((m139_mobiusA S * m139_mobiusD S - m139_mobiusB S * m139_mobiusC S) * (Rx - R2)) /
        ((m139_mobiusC S * Rx + m139_mobiusD S) * (m139_mobiusC S * R2 + m139_mobiusD S)) :=
    m139_mobius_difference_factorization
      (m139_mobiusA S) (m139_mobiusB S) (m139_mobiusC S) (m139_mobiusD S) Rx R2 hPx hP2
  have hy0_1 : y_0 - y_1 =
      ((m139_mobiusA S * m139_mobiusD S - m139_mobiusB S * m139_mobiusC S) * (R0 - R1)) /
        ((m139_mobiusC S * R0 + m139_mobiusD S) * (m139_mobiusC S * R1 + m139_mobiusD S)) :=
    m139_mobius_difference_factorization
      (m139_mobiusA S) (m139_mobiusB S) (m139_mobiusC S) (m139_mobiusD S) R0 R1 hP0 hP1

  have hW1 : W1 =
      (((m139_mobiusA S * m139_mobiusD S - m139_mobiusB S * m139_mobiusC S) *
        (m139_mobiusA S * m139_mobiusD S - m139_mobiusB S * m139_mobiusC S)) *
        ((Rx - R1) * (R0 - R2))) /
      (((m139_mobiusC S * Rx + m139_mobiusD S) * (m139_mobiusC S * R1 + m139_mobiusD S)) *
        ((m139_mobiusC S * R0 + m139_mobiusD S) * (m139_mobiusC S * R2 + m139_mobiusD S))) := by
    show (y_x - y_1) * (y_0 - y_2) = _
    rw [hyx_1, hy0_2]
    rw [m139_div_mul_div _ _ (mul_ne_zero hPx hP1) (mul_ne_zero hP0 hP2)]
    rw [mul_mul_mul_comm _ (Rx - R1) _ (R0 - R2)]

  have hW2 : W2 =
      (((m139_mobiusA S * m139_mobiusD S - m139_mobiusB S * m139_mobiusC S) *
        (m139_mobiusA S * m139_mobiusD S - m139_mobiusB S * m139_mobiusC S)) *
        ((Rx - R2) * (R0 - R1))) /
      (((m139_mobiusC S * Rx + m139_mobiusD S) * (m139_mobiusC S * R1 + m139_mobiusD S)) *
        ((m139_mobiusC S * R0 + m139_mobiusD S) * (m139_mobiusC S * R2 + m139_mobiusD S))) := by
    show (y_x - y_2) * (y_0 - y_1) = _
    rw [hyx_2, hy0_1]
    rw [m139_div_mul_div _ _ (mul_ne_zero hPx hP2) (mul_ne_zero hP0 hP1)]
    have hDenPerm :
        ((m139_mobiusC S * Rx + m139_mobiusD S) * (m139_mobiusC S * R2 + m139_mobiusD S)) *
          ((m139_mobiusC S * R0 + m139_mobiusD S) * (m139_mobiusC S * R1 + m139_mobiusD S)) =
        ((m139_mobiusC S * Rx + m139_mobiusD S) * (m139_mobiusC S * R1 + m139_mobiusD S)) *
          ((m139_mobiusC S * R0 + m139_mobiusD S) * (m139_mobiusC S * R2 + m139_mobiusD S)) := by
      rw [mul_mul_mul_comm (m139_mobiusC S * Rx + m139_mobiusD S)
            (m139_mobiusC S * R2 + m139_mobiusD S)
            (m139_mobiusC S * R0 + m139_mobiusD S)
            (m139_mobiusC S * R1 + m139_mobiusD S)]
      rw [mul_comm (m139_mobiusC S * R2 + m139_mobiusD S)
            (m139_mobiusC S * R1 + m139_mobiusD S)]
      rw [← mul_mul_mul_comm (m139_mobiusC S * Rx + m139_mobiusD S)
            (m139_mobiusC S * R1 + m139_mobiusD S)
            (m139_mobiusC S * R0 + m139_mobiusD S)
            (m139_mobiusC S * R2 + m139_mobiusD S)]
    rw [hDenPerm, mul_mul_mul_comm _ (Rx - R2) _ (R0 - R1)]

  have hKvandNe :
      ((((m139_mobiusA S * m139_mobiusD S - m139_mobiusB S * m139_mobiusC S) *
         (m139_mobiusA S * m139_mobiusD S - m139_mobiusB S * m139_mobiusC S)) *
        ((R0 - R1) * (R0 - R2))) * (R1 - R2)) ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero (mul_ne_zero hDet hDet)
        (mul_ne_zero (m139_sub_ne_zero_of_ne h01) (m139_sub_ne_zero_of_ne h02)))
      (m139_sub_ne_zero_of_ne h12)

  have hDenExact : W2 * (R0 - R2) - W1 * (R0 - R1) =
      ((((m139_mobiusA S * m139_mobiusD S - m139_mobiusB S * m139_mobiusC S) *
         (m139_mobiusA S * m139_mobiusD S - m139_mobiusB S * m139_mobiusC S)) *
        ((R0 - R1) * (R0 - R2))) * (R1 - R2)) /
      (((m139_mobiusC S * Rx + m139_mobiusD S) * (m139_mobiusC S * R1 + m139_mobiusD S)) *
        ((m139_mobiusC S * R0 + m139_mobiusD S) * (m139_mobiusC S * R2 + m139_mobiusD S))) := by
    rw [hW2, hW1, m139_div_mul_assoc, m139_div_mul_assoc]
    rw [div_eq_mul_inv, div_eq_mul_inv, ← sub_mul, ← div_eq_mul_inv]
    have hT2 : ∀ (D2 : F), (D2 * ((Rx - R2) * (R0 - R1))) * (R0 - R2) =
        (D2 * ((R0 - R1) * (R0 - R2))) * (Rx - R2) := by
      intro D2
      rw [mul_assoc D2 _ (R0 - R2), mul_assoc (Rx - R2) (R0 - R1) (R0 - R2)]
      rw [mul_comm (Rx - R2) ((R0 - R1) * (R0 - R2)), ← mul_assoc D2 _ (Rx - R2)]
    have hT1 : ∀ (D2 : F), (D2 * ((Rx - R1) * (R0 - R2))) * (R0 - R1) =
        (D2 * ((R0 - R1) * (R0 - R2))) * (Rx - R1) := by
      intro D2
      rw [mul_assoc D2 _ (R0 - R1), mul_assoc (Rx - R1) (R0 - R2) (R0 - R1)]
      rw [mul_comm (R0 - R2) (R0 - R1)]
      rw [mul_comm (Rx - R1) ((R0 - R1) * (R0 - R2)), ← mul_assoc D2 _ (Rx - R1)]
    rw [hT2, hT1, ← mul_sub _ (Rx - R2) (Rx - R1)]
    have hSubRx : (Rx - R2) - (Rx - R1) = R1 - R2 := by
      rw [sub_eq_add_neg (Rx - R2) (Rx - R1), sub_eq_add_neg Rx R2, sub_eq_add_neg Rx R1]
      rw [neg_add, neg_neg, add_add_add_comm, add_neg_cancel, zero_add]
      rw [add_comm (-R2) R1, ← sub_eq_add_neg]
    rw [hSubRx]

  have hDenNe : W2 * (R0 - R2) - W1 * (R0 - R1) ≠ 0 := by
    rw [hDenExact]
    exact m139_div_ne_zero hKvandNe hQne

  have hNumExact : R1 * (W2 * (R0 - R2)) - R2 * (W1 * (R0 - R1)) =
      (((((m139_mobiusA S * m139_mobiusD S - m139_mobiusB S * m139_mobiusC S) *
          (m139_mobiusA S * m139_mobiusD S - m139_mobiusB S * m139_mobiusC S)) *
         ((R0 - R1) * (R0 - R2))) * (R1 - R2)) * Rx) /
      (((m139_mobiusC S * Rx + m139_mobiusD S) * (m139_mobiusC S * R1 + m139_mobiusD S)) *
        ((m139_mobiusC S * R0 + m139_mobiusD S) * (m139_mobiusC S * R2 + m139_mobiusD S))) := by
    rw [hW2, hW1, m139_div_mul_assoc, m139_div_mul_assoc]
    rw [m139_mul_div_assoc R1 _ _, m139_mul_div_assoc R2 _ _]
    rw [div_eq_mul_inv, div_eq_mul_inv, ← sub_mul, ← div_eq_mul_inv]
    have hN2 : ∀ (D2 : F), R1 * ((D2 * ((Rx - R2) * (R0 - R1))) * (R0 - R2)) =
        (D2 * ((R0 - R1) * (R0 - R2))) * (R1 * (Rx - R2)) := by
      intro D2
      rw [mul_assoc D2 _ (R0 - R2), mul_assoc (Rx - R2) (R0 - R1) (R0 - R2)]
      rw [mul_comm (Rx - R2) ((R0 - R1) * (R0 - R2)), ← mul_assoc D2 _ (Rx - R2)]
      rw [← mul_assoc R1 (D2 * ((R0 - R1) * (R0 - R2))) (Rx - R2)]
      rw [mul_comm R1 (D2 * ((R0 - R1) * (R0 - R2))), mul_assoc]
    have hN1 : ∀ (D2 : F), R2 * ((D2 * ((Rx - R1) * (R0 - R2))) * (R0 - R1)) =
        (D2 * ((R0 - R1) * (R0 - R2))) * (R2 * (Rx - R1)) := by
      intro D2
      rw [mul_assoc D2 _ (R0 - R1), mul_assoc (Rx - R1) (R0 - R2) (R0 - R1)]
      rw [mul_comm (R0 - R2) (R0 - R1)]
      rw [mul_comm (Rx - R1) ((R0 - R1) * (R0 - R2)), ← mul_assoc D2 _ (Rx - R1)]
      rw [← mul_assoc R2 (D2 * ((R0 - R1) * (R0 - R2))) (Rx - R1)]
      rw [mul_comm R2 (D2 * ((R0 - R1) * (R0 - R2))), mul_assoc]
    rw [hN2, hN1, ← mul_sub _ (R1 * (Rx - R2)) (R2 * (Rx - R1))]
    have hBil : R1 * (Rx - R2) - R2 * (Rx - R1) = (R1 - R2) * Rx := by
      rw [mul_sub R1 Rx R2, mul_sub R2 Rx R1, mul_comm R2 R1]
      have hCancelR : ∀ (X Y Z : F), (X - Z) - (Y - Z) = X - Y := by
        intro X Y Z
        rw [sub_eq_add_neg (X - Z) (Y - Z), sub_eq_add_neg X Z, sub_eq_add_neg Y Z]
        rw [neg_add, neg_neg, add_add_add_comm, neg_add_cancel, add_zero, ← sub_eq_add_neg]
      rw [hCancelR, ← sub_mul]
    rw [hBil, ← mul_assoc]

  have hRec : m139_blindRxReconstruct R0 R1 R2 y_x y_0 y_1 y_2 = Rx := by
    show (R1 * (W2 * (R0 - R2)) - R2 * (W1 * (R0 - R1))) /
      (W2 * (R0 - R2) - W1 * (R0 - R1)) = Rx
    rw [hNumExact, hDenExact]
    rw [m139_div_same_denom _ hKvandNe hQne]
    exact m139_mul_div_cancel_left_num Rx hKvandNe

  exact ⟨hDenNe, hRec⟩

-- ============================================================================
-- THEOREM 9: NAIVE TWO-WIRE DIVIDER LEAD & SUPPLY-DROOP ERROR LAW
-- ============================================================================
/-- **Theorem 9 (`m139_naive_two_wire_divider_lead_and_supply_error`)**:
    Even with zero op-amp offset (`V_off = 0`), exact nominal ADC gain (`A_adc = A_nom ≠ 0`),
    and zero cable leakage (`G_leak = 0`), a 1-sample two-wire voltage-divider estimator
    incurs the exact combined lead-resistance and supply-droop bias:
    - Exact general error:
      `(V_exc_nom * R_top * (Rl1 + Rl2) + (V_exc - V_exc_nom) * (R_top + Rx) * (Rx + (Rl1 + Rl2))) / (V_exc_nom * R_top - (V_exc - V_exc_nom) * (Rx + (Rl1 + Rl2)))`
    - At nominal supply (`V_exc = V_exc_nom`): additive `O(Rl1 + Rl2)` error `= Rl1 + Rl2`! -/
theorem m139_naive_two_wire_divider_lead_and_supply_error {F : Type u} [OrderedField F]
    (V_exc V_exc_nom R_top Rl1 Rl2 A_nom Rx : F)
    (hAnom   : A_nom ≠ 0)
    (hVnom   : V_exc_nom ≠ 0)
    (hRtop   : R_top ≠ 0)
    (hLoopNe : R_top + (Rl1 + Rl2) + Rx ≠ 0)
    (hDenNe  : V_exc_nom * R_top - (V_exc - V_exc_nom) * (Rx + (Rl1 + Rl2)) ≠ 0) :
    let S : m139_LoadedCableSensorChain F :=
      { V_exc := V_exc, R_top := R_top, Rl1 := Rl1, Rl2 := Rl2,
        G_leak := 0, A_adc := A_nom, V_off := 0 }
    let y_x := m139_chainReading S Rx
    m139_naiveTwoWireEst R_top V_exc_nom A_nom y_x - Rx =
      ((V_exc_nom * R_top) * (Rl1 + Rl2) +
        ((V_exc - V_exc_nom) * (R_top + Rx)) * (Rx + (Rl1 + Rl2))) /
      (V_exc_nom * R_top - (V_exc - V_exc_nom) * (Rx + (Rl1 + Rl2))) ∧
    (V_exc = V_exc_nom → m139_naiveTwoWireEst R_top V_exc_nom A_nom y_x - Rx = Rl1 + Rl2) := by
  intro S y_x
  have hC1 : m139_mobiusC S = 1 := by
    show 1 + (R_top + (Rl1 + Rl2)) * 0 = 1
    rw [mul_zero, add_zero]
  have hAlpha1 : m139_alpha S = 1 := by
    show 1 + (Rl1 + Rl2) * 0 = 1
    rw [mul_zero, add_zero]
  have hDenChain : m139_mobiusC S * Rx + m139_mobiusD S = (R_top + (Rl1 + Rl2)) + Rx := by
    rw [hC1, one_mul, add_comm Rx (m139_mobiusD S)]
    rfl
  have hy_simple : y_x = ((A_nom * V_exc) * (Rx + (Rl1 + Rl2))) / ((R_top + (Rl1 + Rl2)) + Rx) := by
    show (m139_mobiusA S * Rx + m139_mobiusB S) / (m139_mobiusC S * Rx + m139_mobiusD S) = _
    rw [hDenChain]
    have hA : m139_mobiusA S = A_nom * V_exc := by
      show (A_nom * V_exc) * m139_alpha S + 0 * m139_mobiusC S = A_nom * V_exc
      rw [hAlpha1, mul_one, zero_mul, add_zero]
    have hB : m139_mobiusB S = (A_nom * V_exc) * (Rl1 + Rl2) := by
      show (A_nom * V_exc) * (Rl1 + Rl2) + 0 * m139_mobiusD S = (A_nom * V_exc) * (Rl1 + Rl2)
      rw [zero_mul, add_zero]
    rw [hA, hB, ← mul_add (A_nom * V_exc) Rx (Rl1 + Rl2)]

  have hNaiveDen : A_nom * V_exc_nom - y_x =
      (A_nom * (V_exc_nom * R_top - (V_exc - V_exc_nom) * (Rx + (Rl1 + Rl2)))) /
        ((R_top + (Rl1 + Rl2)) + Rx) := by
    rw [hy_simple]
    apply (eq_div_iff_mul_eq hLoopNe).mpr
    rw [mul_sub, mul_div_cancel_left _ hLoopNe]
    have hL : ((R_top + (Rl1 + Rl2)) + Rx) * (A_nom * V_exc_nom) =
        A_nom * (V_exc_nom * (R_top + (Rx + (Rl1 + Rl2)))) := by
      have hPerm : (R_top + (Rl1 + Rl2)) + Rx = R_top + (Rx + (Rl1 + Rl2)) := by
        rw [add_assoc R_top (Rl1 + Rl2) Rx, add_comm (Rl1 + Rl2) Rx]
      rw [hPerm, mul_comm _ (A_nom * V_exc_nom), mul_assoc A_nom V_exc_nom _]
    rw [hL, mul_assoc A_nom V_exc (Rx + (Rl1 + Rl2)), ← mul_sub A_nom _ _]
    have hInner : V_exc_nom * (R_top + (Rx + (Rl1 + Rl2))) - V_exc * (Rx + (Rl1 + Rl2)) =
        V_exc_nom * R_top - (V_exc - V_exc_nom) * (Rx + (Rl1 + Rl2)) := by
      rw [mul_add V_exc_nom R_top (Rx + (Rl1 + Rl2)), sub_mul V_exc V_exc_nom (Rx + (Rl1 + Rl2))]
      rw [sub_eq_add_neg (V_exc_nom * R_top) _, neg_sub]
      rw [sub_eq_add_neg (V_exc_nom * R_top + _) _, add_assoc]
      rw [← sub_eq_add_neg (V_exc_nom * (Rx + (Rl1 + Rl2))) _]
    rw [hInner]

  have hNaiveVal : m139_naiveTwoWireEst R_top V_exc_nom A_nom y_x =
      ((R_top * V_exc) * (Rx + (Rl1 + Rl2))) /
        (V_exc_nom * R_top - (V_exc - V_exc_nom) * (Rx + (Rl1 + Rl2))) := by
    unfold m139_naiveTwoWireEst
    rw [hNaiveDen, hy_simple, m139_mul_div_assoc R_top _ ((R_top + (Rl1 + Rl2)) + Rx)]
    rw [m139_div_same_denom _ (mul_ne_zero hAnom hDenNe) hLoopNe]
    have hN : R_top * ((A_nom * V_exc) * (Rx + (Rl1 + Rl2))) =
        A_nom * ((R_top * V_exc) * (Rx + (Rl1 + Rl2))) := by
      rw [← mul_assoc R_top (A_nom * V_exc) _, ← mul_assoc R_top A_nom V_exc]
      rw [mul_comm R_top A_nom, mul_assoc A_nom R_top V_exc, mul_assoc A_nom (R_top * V_exc) _]
    rw [hN]
    exact m139_mul_div_mul_left _ hAnom hDenNe

  have hMainErr : m139_naiveTwoWireEst R_top V_exc_nom A_nom y_x - Rx =
      ((V_exc_nom * R_top) * (Rl1 + Rl2) +
        ((V_exc - V_exc_nom) * (R_top + Rx)) * (Rx + (Rl1 + Rl2))) /
      (V_exc_nom * R_top - (V_exc - V_exc_nom) * (Rx + (Rl1 + Rl2))) := by
    rw [hNaiveVal]
    apply (eq_div_iff_mul_eq hDenNe).mpr
    rw [mul_sub, mul_div_cancel_left _ hDenNe]
    have hSplitV : V_exc = V_exc_nom + (V_exc - V_exc_nom) := by
      rw [add_comm V_exc_nom (V_exc - V_exc_nom), sub_add_cancel]
    have hTerm1 : (R_top * V_exc) * (Rx + (Rl1 + Rl2)) =
        ((V_exc_nom * R_top) * Rx + (V_exc_nom * R_top) * (Rl1 + Rl2)) +
          ((V_exc - V_exc_nom) * R_top) * (Rx + (Rl1 + Rl2)) := by
      calc
        (R_top * V_exc) * (Rx + (Rl1 + Rl2))
          = (R_top * (V_exc_nom + (V_exc - V_exc_nom))) * (Rx + (Rl1 + Rl2)) := by
              rw [← hSplitV]
        _ = ((V_exc_nom * R_top) + ((V_exc - V_exc_nom) * R_top)) * (Rx + (Rl1 + Rl2)) := by
              rw [mul_add R_top V_exc_nom (V_exc - V_exc_nom)]
              rw [mul_comm R_top V_exc_nom, mul_comm R_top (V_exc - V_exc_nom)]
        _ = (V_exc_nom * R_top) * (Rx + (Rl1 + Rl2)) +
              ((V_exc - V_exc_nom) * R_top) * (Rx + (Rl1 + Rl2)) := add_mul _ _ _
        _ = ((V_exc_nom * R_top) * Rx + (V_exc_nom * R_top) * (Rl1 + Rl2)) +
              ((V_exc - V_exc_nom) * R_top) * (Rx + (Rl1 + Rl2)) := by
              rw [mul_add (V_exc_nom * R_top) Rx (Rl1 + Rl2)]
    have hTerm2 : (V_exc_nom * R_top - (V_exc - V_exc_nom) * (Rx + (Rl1 + Rl2))) * Rx =
        (V_exc_nom * R_top) * Rx - ((V_exc - V_exc_nom) * Rx) * (Rx + (Rl1 + Rl2)) := by
      rw [sub_mul]
      rw [mul_assoc (V_exc - V_exc_nom) (Rx + (Rl1 + Rl2)) Rx]
      rw [mul_comm (Rx + (Rl1 + Rl2)) Rx, ← mul_assoc]
    rw [hTerm1, hTerm2]
    rw [sub_eq_add_neg _ ((V_exc_nom * R_top) * Rx - _)]
    rw [sub_eq_add_neg ((V_exc_nom * R_top) * Rx) _]
    rw [neg_add, neg_neg]
    rw [add_add_add_comm]
    rw [add_comm ((V_exc_nom * R_top) * Rx) ((V_exc_nom * R_top) * (Rl1 + Rl2))]
    rw [add_assoc ((V_exc_nom * R_top) * (Rl1 + Rl2)) ((V_exc_nom * R_top) * Rx) (-((V_exc_nom * R_top) * Rx))]
    rw [add_neg_cancel, add_zero]
    rw [← add_mul ((V_exc - V_exc_nom) * R_top) ((V_exc - V_exc_nom) * Rx) (Rx + (Rl1 + Rl2))]
    rw [← mul_add (V_exc - V_exc_nom) R_top Rx]

  have hLeadOnly : V_exc = V_exc_nom →
      m139_naiveTwoWireEst R_top V_exc_nom A_nom y_x - Rx = Rl1 + Rl2 := by
    intro hVeq
    rw [hMainErr, hVeq, sub_self, zero_mul, zero_mul, add_zero, sub_zero]
    exact m139_mul_div_cancel_left_num (Rl1 + Rl2) (mul_ne_zero hVnom hRtop)

  exact ⟨hMainErr, hLeadOnly⟩

-- ============================================================================
-- THEOREM 10: THREE-WIRE RTD ASYMMETRIC LEAD RESIDUAL VS FOUR-TAP INVARIANCE
-- ============================================================================
/-- **Theorem 10 (`m139_three_wire_wheatstone_asymmetric_lead_residual`)**:
    Standard industrial 3-wire RTD lead compensation (`Rx_3w = Rx_2w_loop - 2 * Rl2`)
    assumes symmetric cable conductors (`Rl1 = Rl2`); under any lead asymmetry (`Rl1 ≠ Rl2`),
    even with exact supply `V_exc = V_exc_nom`, zero offset, and zero leakage, it leaves
    an uncanceled residual bias `Rl1 - Rl2 ≠ 0`, whereas 4-tap Möbius reconstruction
    recovers `Rx` identically regardless of `Rl1 - Rl2`! -/
theorem m139_three_wire_wheatstone_asymmetric_lead_residual {F : Type u} [OrderedField F]
    (V_exc_nom R_top Rl1 Rl2 A_nom Rx R1 R2 : F)
    (hAnom   : A_nom ≠ 0)
    (hVnom   : V_exc_nom ≠ 0)
    (hRtop   : R_top ≠ 0)
    (hAsym   : Rl1 ≠ Rl2)
    (hLoopNe : R_top + (Rl1 + Rl2) + Rx ≠ 0)
    (hDne    : R_top + (Rl1 + Rl2) ≠ 0)
    (h01     : (0 : F) ≠ R1)
    (h02     : (0 : F) ≠ R2)
    (h12     : R1 ≠ R2)
    (hP1     : (R_top + (Rl1 + Rl2)) + R1 ≠ 0)
    (hP2     : (R_top + (Rl1 + Rl2)) + R2 ≠ 0) :
    let S : m139_LoadedCableSensorChain F :=
      { V_exc := V_exc_nom, R_top := R_top, Rl1 := Rl1, Rl2 := Rl2,
        G_leak := 0, A_adc := A_nom, V_off := 0 }
    let y_x := m139_chainReading S Rx
    let y_0 := m139_chainReading S 0
    let y_1 := m139_chainReading S R1
    let y_2 := m139_chainReading S R2
    m139_threeWireMatchedEst R_top V_exc_nom A_nom Rl2 y_x - Rx = Rl1 - Rl2 ∧
    m139_threeWireMatchedEst R_top V_exc_nom A_nom Rl2 y_x - Rx ≠ 0 ∧
    m139_blindRxReconstruct 0 R1 R2 y_x y_0 y_1 y_2 = Rx := by
  intro S y_x y_0 y_1 y_2
  have hDenNe : V_exc_nom * R_top - (V_exc_nom - V_exc_nom) * (Rx + (Rl1 + Rl2)) ≠ 0 := by
    rw [sub_self, zero_mul, sub_zero]
    exact mul_ne_zero hVnom hRtop
  have h2w := (m139_naive_two_wire_divider_lead_and_supply_error
    V_exc_nom V_exc_nom R_top Rl1 Rl2 A_nom Rx hAnom hVnom hRtop hLoopNe hDenNe).2 rfl
  have h3w : m139_threeWireMatchedEst R_top V_exc_nom A_nom Rl2 y_x - Rx = Rl1 - Rl2 := by
    unfold m139_threeWireMatchedEst
    have hRearr : (m139_naiveTwoWireEst R_top V_exc_nom A_nom y_x - 2 * Rl2) - Rx =
        (m139_naiveTwoWireEst R_top V_exc_nom A_nom y_x - Rx) - 2 * Rl2 := by
      rw [sub_eq_add_neg, sub_eq_add_neg _ (2 * Rl2), add_assoc, add_comm (-(2 * Rl2)) (-Rx)]
      rw [← add_assoc, ← sub_eq_add_neg, ← sub_eq_add_neg]
    rw [hRearr, h2w]
    have hTwo : (2 : F) * Rl2 = Rl2 + Rl2 := by
      have h2 : (2 : F) = 1 + 1 := rfl
      rw [h2, add_mul, one_mul]
    rw [hTwo, sub_eq_add_neg (Rl1 + Rl2) (Rl2 + Rl2), neg_add]
    rw [add_add_add_comm Rl1 Rl2 (-Rl2) (-Rl2), add_neg_cancel, add_zero, ← sub_eq_add_neg]
  have h3wNe : m139_threeWireMatchedEst R_top V_exc_nom A_nom Rl2 y_x - Rx ≠ 0 := by
    rw [h3w]
    exact m139_sub_ne_zero_of_ne hAsym
  have hC1 : m139_mobiusC S = 1 := by
    show 1 + (R_top + (Rl1 + Rl2)) * 0 = 1
    rw [mul_zero, add_zero]
  have hPx : m139_mobiusC S * Rx + m139_mobiusD S ≠ 0 := by
    rw [hC1, one_mul, add_comm Rx (m139_mobiusD S)]
    exact hLoopNe
  have hP0 : m139_mobiusC S * 0 + m139_mobiusD S ≠ 0 := by
    rw [mul_zero, zero_add]
    exact hDne
  have hP1' : m139_mobiusC S * R1 + m139_mobiusD S ≠ 0 := by
    rw [hC1, one_mul, add_comm R1 (m139_mobiusD S)]
    exact hP1
  have hP2' : m139_mobiusC S * R2 + m139_mobiusD S ≠ 0 := by
    rw [hC1, one_mul, add_comm R2 (m139_mobiusD S)]
    exact hP2
  have h4tap := (m139_blind_rx_closed_form_inversion S Rx 0 R1 R2
    hVnom hAnom hRtop h01 h02 h12 hPx hP0 hP1' hP2').2
  exact ⟨h3w, h3wNe, h4tap⟩

-- ============================================================================
-- THEOREM 11: THREE-TAP AFFINE INSUFFICIENCY UNDER DIVIDER & SHUNT LOADING
-- ============================================================================
/-- **Theorem 11 (`m139_three_tap_affine_insufficiency_under_shunt_loading`)**:
    1. Three-tap linear interpolation `m139_threeTapAffineEst R1 R2 y_x y_1 y_2` is exact
       on any purely affine transfer `y_aff(x) = K * x + B_off` (`K ≠ 0`).
    2. On any real passive resistive divider + loaded cable (`c = 1 + (R_top + Rl1 + Rl2) * G_leak`),
       although 3 taps cancel `(A_adc, V_off, V_exc)`, they leave the exact projective
       bowing/loading error `(c * ((Rx - R1) * (R2 - Rx))) / (c * Rx + d)`, which is
       STRICTLY POSITIVE (`> 0`, hence `≠ 0`) for every interior sensor value `R1 < Rx < R2`! -/
theorem m139_three_tap_affine_insufficiency_under_shunt_loading {F : Type u} [OrderedField F]
    (S : m139_LoadedCableSensorChain F)
    (Rx R1 R2 K B_off : F)
    (hK     : K ≠ 0)
    (hVexc  : (0 : F) < S.V_exc)
    (hAadc  : (0 : F) < S.A_adc)
    (hRtop  : (0 : F) < S.R_top)
    (hRl1   : (0 : F) ≤ S.Rl1)
    (hRl2   : (0 : F) ≤ S.Rl2)
    (hGleak : (0 : F) ≤ S.G_leak)
    (hR1nn  : (0 : F) ≤ R1)
    (hLow   : R1 < Rx)
    (hHigh  : Rx < R2) :
    let y_aff := fun x : F => K * x + B_off
    let y_x   := m139_chainReading S Rx
    let y_1   := m139_chainReading S R1
    let y_2   := m139_chainReading S R2
    m139_threeTapAffineEst R1 R2 (y_aff Rx) (y_aff R1) (y_aff R2) = Rx ∧
    m139_threeTapAffineEst R1 R2 y_x y_1 y_2 - Rx =
      (m139_mobiusC S * ((Rx - R1) * (R2 - Rx))) /
        (m139_mobiusC S * Rx + m139_mobiusD S) ∧
    (0 : F) < m139_threeTapAffineEst R1 R2 y_x y_1 y_2 - Rx := by
  intro y_aff y_x y_1 y_2

  have hR2gtR1 : R1 < R2 := OrderedField.lt_trans hLow hHigh
  have hR2subR1 : R2 - R1 ≠ 0 := ne_of_gt (sub_pos_of_lt hR2gtR1)

  have hAffDiff : ∀ u w : F, y_aff u - y_aff w = K * (u - w) := by
    intro u w
    show (K * u + B_off) - (K * w + B_off) = K * (u - w)
    rw [sub_eq_add_neg (K * u + B_off) (K * w + B_off), neg_add]
    rw [add_add_add_comm, add_neg_cancel, add_zero, ← sub_eq_add_neg, ← mul_sub]

  have hAffExact : m139_threeTapAffineEst R1 R2 (y_aff Rx) (y_aff R1) (y_aff R2) = Rx := by
    unfold m139_threeTapAffineEst
    rw [hAffDiff Rx R1, hAffDiff R2 R1]
    rw [m139_mul_div_mul_left (Rx - R1) hK hR2subR1]
    rw [mul_div_cancel_left (Rx - R1) hR2subR1]
    rw [add_comm R1 (Rx - R1), sub_add_cancel]

  have hSuite := m139_mobius_determinant_strict_positivity S hVexc hAadc hRtop hRl1 hRl2 hGleak
  have hDetNe := hSuite.2.2.1
  have hCPos  := hSuite.2.2.2.1
  have hPoles := hSuite.2.2.2.2.2

  have hRxnn : (0 : F) ≤ Rx := hyst_le_trans hR1nn (le_of_lt hLow)
  have hR2nn : (0 : F) ≤ R2 := hyst_le_trans hRxnn (le_of_lt hHigh)

  have hPxPos : (0 : F) < m139_mobiusC S * Rx + m139_mobiusD S := hPoles Rx hRxnn
  have hPx : m139_mobiusC S * Rx + m139_mobiusD S ≠ 0 := ne_of_gt hPxPos
  have hP1 : m139_mobiusC S * R1 + m139_mobiusD S ≠ 0 := ne_of_gt (hPoles R1 hR1nn)
  have hP2 : m139_mobiusC S * R2 + m139_mobiusD S ≠ 0 := ne_of_gt (hPoles R2 hR2nn)

  have hyx_1 : y_x - y_1 =
      ((m139_mobiusA S * m139_mobiusD S - m139_mobiusB S * m139_mobiusC S) * (Rx - R1)) /
        ((m139_mobiusC S * Rx + m139_mobiusD S) * (m139_mobiusC S * R1 + m139_mobiusD S)) :=
    m139_mobius_difference_factorization
      (m139_mobiusA S) (m139_mobiusB S) (m139_mobiusC S) (m139_mobiusD S) Rx R1 hPx hP1
  have hy2_1 : y_2 - y_1 =
      ((m139_mobiusA S * m139_mobiusD S - m139_mobiusB S * m139_mobiusC S) * (R2 - R1)) /
        ((m139_mobiusC S * R2 + m139_mobiusD S) * (m139_mobiusC S * R1 + m139_mobiusD S)) :=
    m139_mobius_difference_factorization
      (m139_mobiusA S) (m139_mobiusB S) (m139_mobiusC S) (m139_mobiusD S) R2 R1 hP2 hP1

  have hRatio : (y_x - y_1) / (y_2 - y_1) =
      ((Rx - R1) * (m139_mobiusC S * R2 + m139_mobiusD S)) /
        ((R2 - R1) * (m139_mobiusC S * Rx + m139_mobiusD S)) := by
    have hy21Ne : y_2 - y_1 ≠ 0 := by
      rw [hy2_1]
      exact m139_div_ne_zero (mul_ne_zero hDetNe hR2subR1) (mul_ne_zero hP2 hP1)
    apply m139_div_eq_of_mul_eq hy21Ne
    rw [hyx_1, hy2_1]
    rw [m139_div_mul_div _ _ (mul_ne_zero hP2 hP1) (mul_ne_zero hR2subR1 hPx)]
    apply m139_div_eq_of_mul_eq (mul_ne_zero (mul_ne_zero hP2 hP1) (mul_ne_zero hR2subR1 hPx))
    calc
      (((m139_mobiusC S * R2 + m139_mobiusD S) * (m139_mobiusC S * R1 + m139_mobiusD S)) *
        ((R2 - R1) * (m139_mobiusC S * Rx + m139_mobiusD S))) *
        (((m139_mobiusA S * m139_mobiusD S - m139_mobiusB S * m139_mobiusC S) * (Rx - R1)) /
          ((m139_mobiusC S * Rx + m139_mobiusD S) * (m139_mobiusC S * R1 + m139_mobiusD S)))
        = (((m139_mobiusC S * R2 + m139_mobiusD S) * (R2 - R1)) *
            ((m139_mobiusC S * Rx + m139_mobiusD S) * (m139_mobiusC S * R1 + m139_mobiusD S))) *
          (((m139_mobiusA S * m139_mobiusD S - m139_mobiusB S * m139_mobiusC S) * (Rx - R1)) /
            ((m139_mobiusC S * Rx + m139_mobiusD S) * (m139_mobiusC S * R1 + m139_mobiusD S))) := by
            rw [mul_mul_mul_comm (m139_mobiusC S * R2 + m139_mobiusD S)
                  (m139_mobiusC S * R1 + m139_mobiusD S)
                  (R2 - R1)
                  (m139_mobiusC S * Rx + m139_mobiusD S)]
            rw [mul_comm (m139_mobiusC S * R1 + m139_mobiusD S)
                  (m139_mobiusC S * Rx + m139_mobiusD S)]
      _ = ((m139_mobiusC S * R2 + m139_mobiusD S) * (R2 - R1)) *
            (((m139_mobiusC S * Rx + m139_mobiusD S) * (m139_mobiusC S * R1 + m139_mobiusD S)) *
              (((m139_mobiusA S * m139_mobiusD S - m139_mobiusB S * m139_mobiusC S) * (Rx - R1)) /
                ((m139_mobiusC S * Rx + m139_mobiusD S) * (m139_mobiusC S * R1 + m139_mobiusD S)))) :=
            mul_assoc _ _ _
      _ = ((m139_mobiusC S * R2 + m139_mobiusD S) * (R2 - R1)) *
            ((m139_mobiusA S * m139_mobiusD S - m139_mobiusB S * m139_mobiusC S) * (Rx - R1)) := by
            rw [mul_div_cancel_left _ (mul_ne_zero hPx hP1)]
      _ = ((m139_mobiusA S * m139_mobiusD S - m139_mobiusB S * m139_mobiusC S) * (R2 - R1)) *
            ((Rx - R1) * (m139_mobiusC S * R2 + m139_mobiusD S)) := by
            rw [mul_comm (m139_mobiusC S * R2 + m139_mobiusD S) (R2 - R1)]
            rw [mul_mul_mul_comm (R2 - R1) (m139_mobiusC S * R2 + m139_mobiusD S) _ (Rx - R1)]
            rw [mul_comm (R2 - R1) _, mul_comm (m139_mobiusC S * R2 + m139_mobiusD S) (Rx - R1)]

  have h3TapErr : m139_threeTapAffineEst R1 R2 y_x y_1 y_2 - Rx =
      (m139_mobiusC S * ((Rx - R1) * (R2 - Rx))) /
        (m139_mobiusC S * Rx + m139_mobiusD S) := by
    unfold m139_threeTapAffineEst
    rw [hRatio]
    have hCancelR21 :
        (R2 - R1) * (((Rx - R1) * (m139_mobiusC S * R2 + m139_mobiusD S)) /
          ((R2 - R1) * (m139_mobiusC S * Rx + m139_mobiusD S))) =
        ((Rx - R1) * (m139_mobiusC S * R2 + m139_mobiusD S)) /
          (m139_mobiusC S * Rx + m139_mobiusD S) := by
      apply (eq_div_iff_mul_eq hPx).mpr
      calc
        (m139_mobiusC S * Rx + m139_mobiusD S) *
          ((R2 - R1) * (((Rx - R1) * (m139_mobiusC S * R2 + m139_mobiusD S)) /
            ((R2 - R1) * (m139_mobiusC S * Rx + m139_mobiusD S))))
          = ((R2 - R1) * (m139_mobiusC S * Rx + m139_mobiusD S)) *
            (((Rx - R1) * (m139_mobiusC S * R2 + m139_mobiusD S)) /
              ((R2 - R1) * (m139_mobiusC S * Rx + m139_mobiusD S))) := by
              rw [← mul_assoc (m139_mobiusC S * Rx + m139_mobiusD S) (R2 - R1) _]
              rw [mul_comm (m139_mobiusC S * Rx + m139_mobiusD S) (R2 - R1)]
        _ = (Rx - R1) * (m139_mobiusC S * R2 + m139_mobiusD S) :=
              mul_div_cancel_left _ (mul_ne_zero hR2subR1 hPx)
    rw [hCancelR21]
    have hShiftR1 : ∀ (U : F), (R1 + U) - Rx = U - (Rx - R1) := by
      intro U
      rw [add_comm R1 U, sub_eq_add_neg (U + R1) Rx, add_assoc]
      rw [← sub_eq_add_neg R1 Rx, ← neg_sub Rx R1, ← sub_eq_add_neg]
    rw [hShiftR1]
    apply (eq_div_iff_mul_eq hPx).mpr
    rw [mul_sub, mul_div_cancel_left _ hPx]
    rw [mul_comm (m139_mobiusC S * Rx + m139_mobiusD S) (Rx - R1)]
    rw [← mul_sub (Rx - R1) (m139_mobiusC S * R2 + m139_mobiusD S)
          (m139_mobiusC S * Rx + m139_mobiusD S)]
    have hSubDen :
        (m139_mobiusC S * R2 + m139_mobiusD S) - (m139_mobiusC S * Rx + m139_mobiusD S) =
        m139_mobiusC S * (R2 - Rx) := by
      rw [sub_eq_add_neg (m139_mobiusC S * R2 + m139_mobiusD S)
            (m139_mobiusC S * Rx + m139_mobiusD S), neg_add]
      rw [add_add_add_comm, add_neg_cancel, add_zero, ← sub_eq_add_neg, ← mul_sub]
    rw [hSubDen, ← mul_assoc (Rx - R1) (m139_mobiusC S) (R2 - Rx)]
    rw [mul_comm (Rx - R1) (m139_mobiusC S), mul_assoc]

  have h3TapPos : (0 : F) < m139_threeTapAffineEst R1 R2 y_x y_1 y_2 - Rx := by
    rw [h3TapErr]
    exact div_pos
      (OrderedField.mul_pos hCPos
        (OrderedField.mul_pos (sub_pos_of_lt hLow) (sub_pos_of_lt hHigh)))
      hPxPos

  exact ⟨hAffExact, h3TapErr, h3TapPos⟩

-- ============================================================================
-- THEOREM 12: GEOMETRIC TAP SPACING & SUB-UNITY CONDITION-NUMBER IDENTITY
-- ============================================================================
/-- **Theorem 12 (`m139_geometric_tap_spacing_condition_number_identity`)**:
    For geometric calibration tap spacing `(R0 = 0, R1 = R_c / rho, R2 = rho * R_c)` centered
    around `Rx = R_c > 0` with spacing factor `rho > 1`:
    1. `R1 * R2 = sq R_c` (exact geometric mean symmetry).
    2. `m139_crossRatio R_c 0 (R_c / rho) (rho * R_c) = -rho`.
    3. `0 < m139_geomCondNumber rho` and `m139_geomCondNumber rho < 1` (sub-unity error attenuation).
    4. Under ANY finite relative cross-ratio perturbation `Lambda_hat = (-rho) * (1 + eps)`,
       `(m139_rxFromCrossRatio 0 (R_c / rho) (rho * R_c) ((-rho) * (1 + eps)) - R_c) / R_c = ((rho - 1) * eps) / ((rho + 1) + eps)`. -/
theorem m139_geometric_tap_spacing_condition_number_identity {F : Type u} [OrderedField F]
    (R_c rho eps : F)
    (hRc      : (0 : F) < R_c)
    (hRhoGt1  : (1 : F) < rho)
    (hPertDen : (rho + 1) + eps ≠ 0) :
    let R1 := R_c / rho
    let R2 := rho * R_c
    R1 * R2 = sq R_c ∧
    m139_crossRatio R_c 0 R1 R2 = -rho ∧
    (0 : F) < m139_geomCondNumber rho ∧
    m139_geomCondNumber rho < 1 ∧
    (m139_rxFromCrossRatio 0 R1 R2 ((-rho) * (1 + eps)) - R_c) / R_c =
      ((rho - 1) * eps) / ((rho + 1) + eps) := by
  intro R1 R2
  have hRcNe : R_c ≠ 0 := ne_of_gt hRc
  have hRhoPos : (0 : F) < rho := OrderedField.lt_trans OrderedField.zero_lt_one hRhoGt1
  have hRhoNe : rho ≠ 0 := ne_of_gt hRhoPos
  have hRhoSub1Pos : (0 : F) < rho - 1 := sub_pos_of_lt hRhoGt1
  have hRhoSub1Ne : rho - 1 ≠ 0 := ne_of_gt hRhoSub1Pos
  have hRhoAdd1Pos : (0 : F) < rho + 1 := add_pos hRhoPos OrderedField.zero_lt_one

  have hGeomMean : R1 * R2 = sq R_c := by
    show (R_c / rho) * (rho * R_c) = R_c * R_c
    rw [← mul_assoc (R_c / rho) rho R_c, div_mul_cancel R_c hRhoNe]

  have hRcSubR1 : R_c - R_c / rho = (R_c * (rho - 1)) / rho := by
    apply (eq_div_iff_mul_eq hRhoNe).mpr
    rw [mul_sub, mul_div_cancel_left R_c hRhoNe, mul_sub R_c rho 1, mul_one, mul_comm rho R_c]

  have hRcSubR2 : R_c - rho * R_c = -(R_c * (rho - 1)) := by
    calc
      R_c - rho * R_c = -(rho * R_c - R_c) := (neg_sub (rho * R_c) R_c).symm
      _ = -((rho - 1) * R_c) := by rw [sub_mul, one_mul]
      _ = -(R_c * (rho - 1)) := by rw [mul_comm (rho - 1) R_c]

  have hZeroSub : ∀ x : F, (0 : F) - x = -x := by
    intro x
    rw [sub_eq_add_neg, zero_add]

  have hCR : m139_crossRatio R_c 0 R1 R2 = -rho := by
    show ((R_c - R_c / rho) * ((0 : F) - rho * R_c)) /
      ((R_c - rho * R_c) * ((0 : F) - R_c / rho)) = -rho
    rw [hRcSubR1, hRcSubR2, hZeroSub (rho * R_c), hZeroSub (R_c / rho)]
    rw [neg_mul_neg (R_c * (rho - 1)) (R_c / rho)]
    rw [mul_neg ((R_c * (rho - 1)) / rho) (rho * R_c)]
    have hNumProd : ((R_c * (rho - 1)) / rho) * (rho * R_c) = (R_c * (rho - 1)) * R_c := by
      rw [← mul_assoc ((R_c * (rho - 1)) / rho) rho R_c]
      rw [div_mul_cancel (R_c * (rho - 1)) hRhoNe]
    have hDenProd : (R_c * (rho - 1)) * (R_c / rho) = ((R_c * (rho - 1)) * R_c) / rho :=
      m139_mul_div_assoc (R_c * (rho - 1)) R_c rho
    rw [hNumProd, hDenProd]
    have hCoreNe : (R_c * (rho - 1)) * R_c ≠ 0 :=
      mul_ne_zero (mul_ne_zero hRcNe hRhoSub1Ne) hRcNe
    have hDenCRNe : ((R_c * (rho - 1)) * R_c) / rho ≠ 0 :=
      m139_div_ne_zero hCoreNe hRhoNe
    apply m139_div_eq_of_mul_eq hDenCRNe
    rw [mul_neg, div_mul_cancel _ hRhoNe]

  have hCondPos : (0 : F) < m139_geomCondNumber rho := by
    unfold m139_geomCondNumber
    exact div_pos hRhoSub1Pos hRhoAdd1Pos

  have hCondLt1 : m139_geomCondNumber rho < 1 := by
    unfold m139_geomCondNumber
    apply lt_of_sub_pos
    have hGap : (1 : F) - (rho - 1) / (rho + 1) = (2 : F) / (rho + 1) := by
      apply (eq_div_iff_mul_eq (ne_of_gt hRhoAdd1Pos)).mpr
      rw [mul_sub, mul_one, mul_div_cancel_left (rho - 1) (ne_of_gt hRhoAdd1Pos)]
      rw [sub_eq_add_neg (rho + 1) (rho - 1), sub_eq_add_neg rho 1, neg_add, neg_neg]
      rw [add_add_add_comm rho 1 (-rho) 1, add_neg_cancel, zero_add]
      rfl
    rw [hGap]
    exact div_pos two_pos hRhoAdd1Pos

  have hLProd : ((-rho) * (1 + eps)) * ((0 : F) - R_c / rho) = (1 + eps) * R_c := by
    rw [hZeroSub (R_c / rho), neg_mul rho (1 + eps), neg_mul_neg (rho * (1 + eps)) (R_c / rho)]
    rw [mul_comm rho (1 + eps), mul_assoc (1 + eps) rho (R_c / rho)]
    rw [mul_div_cancel_left R_c hRhoNe]

  have hRxDen : ((0 : F) - R2) - ((-rho) * (1 + eps)) * ((0 : F) - R1) =
      -(((rho + 1) + eps) * R_c) := by
    show ((0 : F) - rho * R_c) - ((-rho) * (1 + eps)) * ((0 : F) - R_c / rho) = _
    rw [hLProd, hZeroSub (rho * R_c), sub_eq_add_neg (-(rho * R_c)) ((1 + eps) * R_c)]
    rw [← neg_add (rho * R_c) ((1 + eps) * R_c), ← add_mul rho (1 + eps) R_c]
    rw [← add_assoc rho 1 eps]

  have hRxNum : R1 * ((0 : F) - R2) - R2 * (((-rho) * (1 + eps)) * ((0 : F) - R1)) =
      -(((rho + 1) + rho * eps) * (R_c * R_c)) := by
    show (R_c / rho) * ((0 : F) - rho * R_c) -
        (rho * R_c) * (((-rho) * (1 + eps)) * ((0 : F) - R_c / rho)) = _
    rw [hLProd, hZeroSub (rho * R_c), mul_neg (R_c / rho) (rho * R_c)]
    have hG : (R_c / rho) * (rho * R_c) = 1 * (R_c * R_c) := by
      rw [← mul_assoc (R_c / rho) rho R_c, div_mul_cancel R_c hRhoNe, one_mul]
    have hH : (rho * R_c) * ((1 + eps) * R_c) = (rho + rho * eps) * (R_c * R_c) := by
      rw [mul_mul_mul_comm rho R_c (1 + eps) R_c, mul_add rho 1 eps, mul_one]
    rw [hG, hH, sub_eq_add_neg, ← neg_add, ← add_mul 1 (rho + rho * eps) (R_c * R_c)]
    rw [← add_assoc 1 rho (rho * eps), add_comm 1 rho]

  have hRxHat : m139_rxFromCrossRatio 0 R1 R2 ((-rho) * (1 + eps)) =
      (((rho + 1) + rho * eps) * R_c) / ((rho + 1) + eps) := by
    unfold m139_rxFromCrossRatio
    rw [hRxNum, hRxDen]
    have hNegDenNe : -(((rho + 1) + eps) * R_c) ≠ 0 := by
      intro h0
      exact (mul_ne_zero hPertDen hRcNe) (eq_zero_of_neg_eq_zero h0)
    apply m139_div_eq_of_mul_eq hNegDenNe
    rw [neg_mul]
    apply congrArg Neg.neg
    calc
      (((rho + 1) + eps) * R_c) * ((((rho + 1) + rho * eps) * R_c) / ((rho + 1) + eps))
        = R_c * (((rho + 1) + eps) * ((((rho + 1) + rho * eps) * R_c) / ((rho + 1) + eps))) := by
            rw [mul_comm ((rho + 1) + eps) R_c, mul_assoc]
      _ = R_c * (((rho + 1) + rho * eps) * R_c) := by
            rw [mul_div_cancel_left _ hPertDen]
      _ = ((rho + 1) + rho * eps) * (R_c * R_c) := by
            rw [mul_comm R_c _, mul_assoc]

  have hRelErr : (m139_rxFromCrossRatio 0 R1 R2 ((-rho) * (1 + eps)) - R_c) / R_c =
      ((rho - 1) * eps) / ((rho + 1) + eps) := by
    rw [hRxHat]
    have hSubRc : ((((rho + 1) + rho * eps) * R_c) / ((rho + 1) + eps)) - R_c =
        (((rho - 1) * eps) * R_c) / ((rho + 1) + eps) := by
      apply (eq_div_iff_mul_eq hPertDen).mpr
      rw [mul_sub, mul_div_cancel_left _ hPertDen, ← sub_mul]
      have hDiffCoeff : ((rho + 1) + rho * eps) - ((rho + 1) + eps) = (rho - 1) * eps := by
        rw [sub_eq_add_neg ((rho + 1) + rho * eps) ((rho + 1) + eps), neg_add]
        rw [add_add_add_comm, add_neg_cancel, zero_add, ← sub_eq_add_neg]
        rw [sub_mul rho 1 eps, one_mul]
      rw [hDiffCoeff]
    rw [hSubRc]
    apply m139_div_eq_of_mul_eq hRcNe
    rw [m139_mul_div_assoc, mul_comm R_c ((rho - 1) * eps)]

  exact ⟨hGeomMean, hCR, hCondPos, hCondLt1, hRelErr⟩

-- ============================================================================
-- THEOREM 13: INDUSTRIAL Pt100 RTD RATIONAL HARDWARE MASTER WITNESS
-- ============================================================================
/-- **Theorem 13 (`m139_pt100_industrial_rtd_rational_master_witness`)**:
    Over ANY `OrderedField F`, a Pt100 RTD at `100°C` (`Rx = 138.5 Ω = 277/2 Ω`) interrogated
    over an asymmetric `45 Ω` long cable (`Rl1 = 28 Ω, Rl2 = 17 Ω`), `10 kΩ` shunt cable
    insulation leakage (`G_leak = 1/10000 S`), `18%` excitation supply droop (`V_exc = 4.1 V`
    from nominal `5 V`), `1 kΩ` bridge resistor, `4 V/V` frontend gain, and `120 mV` (`3/25 V`)
    op-amp offset satisfies:
    1. `Rl1 + Rl2 = 45 Ω` with `Rl1 ≠ Rl2` (asymmetric cable) and `18%` supply droop `(5 - V_exc)/5 = 18/100`.
    2. Strictly positive Möbius determinant `0 < a * d - b * c`.
    3. ZERO algebraic reconstruction error via 4-tap finite bank `(0, 100, 200) Ω`.
    4. ZERO algebraic reconstruction error via 4-tap Short/100-Ω-Ref/Open mux bank.
    5. Strictly positive failure (`> 0`) of 3-tap affine calibration on the exact same readings. -/
theorem m139_pt100_industrial_rtd_rational_master_witness {F : Type u} [OrderedField F] :
    let ten         : F := m139_natF 10
    let hundred     : F := ten * ten
    let twoHundred  : F := 2 * hundred
    let thousand    : F := ten * hundred
    let tenThousand : F := hundred * hundred
    let Rx          : F := (m139_natF 27 * ten + m139_natF 7) / m139_natF 2
    let S : m139_LoadedCableSensorChain F :=
      { V_exc  := m139_natF 41 / ten
        R_top  := thousand
        Rl1    := m139_natF 28
        Rl2    := m139_natF 17
        G_leak := m139_natF 1 / tenThousand
        A_adc  := m139_natF 4
        V_off  := m139_natF 3 / m139_natF 25 }
    let y_x   := m139_chainReading S Rx
    let y_0   := m139_chainReading S 0
    let y_100 := m139_chainReading S hundred
    let y_200 := m139_chainReading S twoHundred
    let y_inf := m139_mobiusA S / m139_mobiusC S
    S.Rl1 + S.Rl2 = m139_natF 45 ∧
    S.Rl1 ≠ S.Rl2 ∧
    (m139_natF 5 - S.V_exc) / m139_natF 5 = m139_natF 18 / hundred ∧
    (0 : F) < m139_mobiusA S * m139_mobiusD S - m139_mobiusB S * m139_mobiusC S ∧
    m139_blindRxReconstruct 0 hundred twoHundred y_x y_0 y_100 y_200 = Rx ∧
    (hundred * ((y_x - y_0) * (y_inf - y_100))) / ((y_inf - y_x) * (y_100 - y_0)) = Rx ∧
    (0 : F) < m139_threeTapAffineEst hundred twoHundred y_x y_100 y_200 - Rx := by
  let ten         : F := m139_natF 10
  let hundred     : F := ten * ten
  let twoHundred  : F := 2 * hundred
  let thousand    : F := ten * hundred
  let tenThousand : F := hundred * hundred
  let Rx          : F := (m139_natF 27 * ten + m139_natF 7) / m139_natF 2
  let S : m139_LoadedCableSensorChain F :=
    { V_exc  := m139_natF 41 / ten
      R_top  := thousand
      Rl1    := m139_natF 28
      Rl2    := m139_natF 17
      G_leak := m139_natF 1 / tenThousand
      A_adc  := m139_natF 4
      V_off  := m139_natF 3 / m139_natF 25 }

  have h2Pos     : (0 : F) < m139_natF 2 := m139_natF_succ_pos 1
  have h5Pos     : (0 : F) < m139_natF 5 := m139_natF_succ_pos 4
  have h10Pos    : (0 : F) < ten := m139_natF_succ_pos 9
  have h100Pos   : (0 : F) < hundred := OrderedField.mul_pos h10Pos h10Pos
  have h200Pos   : (0 : F) < twoHundred := OrderedField.mul_pos two_pos h100Pos
  have h1000Pos  : (0 : F) < thousand := OrderedField.mul_pos h10Pos h100Pos
  have h10000Pos : (0 : F) < tenThousand := OrderedField.mul_pos h100Pos h100Pos

  have hLead45 : S.Rl1 + S.Rl2 = m139_natF 45 :=
    (m139_natF_add 28 17).symm

  have hAsym : S.Rl1 ≠ S.Rl2 := by
    apply ne_of_gt
    apply lt_of_sub_pos
    show (0 : F) < m139_natF 28 - m139_natF 17
    have h28 : (m139_natF 28 : F) = m139_natF 17 + m139_natF 11 := m139_natF_add 17 11
    rw [h28, add_comm (m139_natF 17) (m139_natF 11), add_sub_cancel]
    exact m139_natF_succ_pos 10

  have hDroop18 : (m139_natF 5 - S.V_exc) / m139_natF 5 = m139_natF 18 / hundred := by
    show (m139_natF 5 - m139_natF 41 / ten) / m139_natF 5 = m139_natF 18 / (ten * ten)
    have hSub : (m139_natF 5 : F) - m139_natF 41 / ten = m139_natF 9 / ten := by
      apply (eq_div_iff_mul_eq (ne_of_gt h10Pos)).mpr
      rw [mul_sub, mul_div_cancel_left _ (ne_of_gt h10Pos)]
      show ten * m139_natF 5 - m139_natF 41 = m139_natF 9
      rw [← m139_natF_mul 10 5]
      have h50 : (m139_natF (10 * 5) : F) = m139_natF 41 + m139_natF 9 := m139_natF_add 41 9
      rw [h50, add_comm (m139_natF 41) (m139_natF 9), add_sub_cancel]
    rw [hSub]
    apply m139_div_eq_of_mul_eq (ne_of_gt h5Pos)
    apply eq_of_mul_right_cancel (ne_of_gt h100Pos)
    calc
      (m139_natF 5 * (m139_natF 18 / (ten * ten))) * (ten * ten)
        = m139_natF 5 * ((m139_natF 18 / (ten * ten)) * (ten * ten)) := mul_assoc _ _ _
      _ = m139_natF 5 * m139_natF 18 := by rw [div_mul_cancel _ (ne_of_gt h100Pos)]
      _ = m139_natF 9 * ten := by
          show m139_natF 5 * m139_natF 18 = m139_natF 9 * m139_natF 10
          rw [← m139_natF_mul 5 18, ← m139_natF_mul 9 10]
      _ = (m139_natF 9 / ten) * (ten * ten) := by
          rw [← mul_assoc (m139_natF 9 / ten) ten ten, div_mul_cancel _ (ne_of_gt h10Pos)]

  have hVexcPos  : (0 : F) < S.V_exc := div_pos (m139_natF_succ_pos 40) h10Pos
  have hAadcPos  : (0 : F) < S.A_adc := m139_natF_succ_pos 3
  have hRtopPos  : (0 : F) < S.R_top := h1000Pos
  have hRl1NN    : (0 : F) ≤ S.Rl1 := le_of_lt (m139_natF_succ_pos 27)
  have hRl2NN    : (0 : F) ≤ S.Rl2 := le_of_lt (m139_natF_succ_pos 16)
  have hGleakNN  : (0 : F) ≤ S.G_leak := le_of_lt (div_pos (m139_natF_succ_pos 0) h10000Pos)

  have hSuite := m139_mobius_determinant_strict_positivity S
    hVexcPos hAadcPos hRtopPos hRl1NN hRl2NN hGleakNN
  have hDetPos := hSuite.2.1
  have hCPos   := hSuite.2.2.2.1
  have hDPos   := hSuite.2.2.2.2.1
  have hPoles  := hSuite.2.2.2.2.2

  have hNat2Eq2 : (m139_natF 2 : F) = 2 := by
    show (0 + 1) + 1 = 1 + 1
    rw [zero_add]

  have hLow : hundred < Rx := by
    apply lt_of_sub_pos
    show (0 : F) < (m139_natF 27 * ten + m139_natF 7) / m139_natF 2 - hundred
    have hDiff : (m139_natF 27 * ten + m139_natF 7) / m139_natF 2 - hundred =
        (m139_natF 7 * ten + m139_natF 7) / m139_natF 2 := by
      apply (eq_div_iff_mul_eq (ne_of_gt h2Pos)).mpr
      rw [mul_sub, mul_div_cancel_left _ (ne_of_gt h2Pos)]
      have h200 : m139_natF 2 * hundred = m139_natF 20 * ten := by
        show m139_natF 2 * (m139_natF 10 * m139_natF 10) = m139_natF 20 * m139_natF 10
        rw [← mul_assoc (m139_natF 2) (m139_natF 10) (m139_natF 10), ← m139_natF_mul 2 10]
      rw [h200]
      have h27 : (m139_natF 27 : F) = m139_natF 20 + m139_natF 7 := m139_natF_add 20 7
      rw [h27, add_mul (m139_natF 20) (m139_natF 7) ten, add_assoc (m139_natF 20 * ten) _ _]
      rw [add_comm (m139_natF 20 * ten) _, add_sub_cancel]
    rw [hDiff]
    exact div_pos
      (add_pos (OrderedField.mul_pos (m139_natF_succ_pos 6) h10Pos) (m139_natF_succ_pos 6))
      h2Pos

  have hHigh : Rx < twoHundred := by
    apply lt_of_sub_pos
    show (0 : F) < twoHundred - (m139_natF 27 * ten + m139_natF 7) / m139_natF 2
    have hDiff : twoHundred - (m139_natF 27 * ten + m139_natF 7) / m139_natF 2 =
        (m139_natF 12 * ten + m139_natF 3) / m139_natF 2 := by
      apply (eq_div_iff_mul_eq (ne_of_gt h2Pos)).mpr
      rw [mul_sub, mul_div_cancel_left _ (ne_of_gt h2Pos)]
      have h400 : m139_natF 2 * twoHundred =
          (m139_natF 27 * ten + m139_natF 7) + (m139_natF 12 * ten + m139_natF 3) := by
        have hLHS : m139_natF 2 * twoHundred = m139_natF 40 * ten := by
          show m139_natF 2 * (2 * (m139_natF 10 * m139_natF 10)) = m139_natF 40 * m139_natF 10
          rw [← hNat2Eq2]
          rw [← mul_assoc (m139_natF 2) (m139_natF 2) (m139_natF 10 * m139_natF 10)]
          rw [← m139_natF_mul 2 2]
          rw [← mul_assoc (m139_natF (2 * 2)) (m139_natF 10) (m139_natF 10)]
          rw [← m139_natF_mul 4 10]
        rw [hLHS]
        have h40 : (m139_natF 40 : F) = (m139_natF 27 + m139_natF 12) + m139_natF 1 := by
          rw [← m139_natF_add 27 12, ← m139_natF_add 39 1]
        have h1_10 : m139_natF 1 * ten = m139_natF 7 + m139_natF 3 := by
          show m139_natF 1 * m139_natF 10 = m139_natF 7 + m139_natF 3
          rw [← m139_natF_mul 1 10]
          exact m139_natF_add 7 3
        rw [h40, add_mul (m139_natF 27 + m139_natF 12) (m139_natF 1) ten]
        rw [add_mul (m139_natF 27) (m139_natF 12) ten, h1_10, add_add_add_comm]
      rw [h400, add_comm (m139_natF 27 * ten + m139_natF 7) _, add_sub_cancel]
    rw [hDiff]
    exact div_pos
      (add_pos (OrderedField.mul_pos (m139_natF_succ_pos 11) h10Pos) (m139_natF_succ_pos 2))
      h2Pos

  have hRxPos : (0 : F) < Rx := OrderedField.lt_trans h100Pos hLow
  have hPx   : m139_mobiusC S * Rx + m139_mobiusD S ≠ 0 := ne_of_gt (hPoles Rx (le_of_lt hRxPos))
  have hP0   : m139_mobiusC S * 0 + m139_mobiusD S ≠ 0 := ne_of_gt (hPoles 0 (le_refl 0))
  have hP100 : m139_mobiusC S * hundred + m139_mobiusD S ≠ 0 := ne_of_gt (hPoles hundred (le_of_lt h100Pos))
  have hP200 : m139_mobiusC S * twoHundred + m139_mobiusD S ≠ 0 := ne_of_gt (hPoles twoHundred (le_of_lt h200Pos))

  have h0_100   : (0 : F) ≠ hundred := fun h => ne_of_gt h100Pos h.symm
  have h0_200   : (0 : F) ≠ twoHundred := fun h => ne_of_gt h200Pos h.symm
  have h100_200 : hundred ≠ twoHundred :=
    fun h => ne_of_gt (OrderedField.lt_trans hLow hHigh) h.symm

  have hBlindFin := (m139_blind_rx_closed_form_inversion S Rx 0 hundred twoHundred
    (ne_of_gt hVexcPos) (ne_of_gt hAadcPos) (ne_of_gt hRtopPos)
    h0_100 h0_200 h100_200 hPx hP0 hP100 hP200).2

  have hBlindOpen := (m139_short_open_ref_three_calibration_simplification S Rx hundred
    (ne_of_gt hVexcPos) (ne_of_gt hAadcPos) (ne_of_gt hRtopPos) (ne_of_gt h100Pos)
    (ne_of_gt hCPos) (ne_of_gt hDPos) hPx hP100 hP200).2.1

  have h3TapFail := (m139_three_tap_affine_insufficiency_under_shunt_loading S
    Rx hundred twoHundred 1 0 (ne_of_gt OrderedField.zero_lt_one)
    hVexcPos hAadcPos hRtopPos hRl1NN hRl2NN hGleakNN (le_of_lt h100Pos) hLow hHigh).2.2

  exact ⟨hLead45, hAsym, hDroop18, hDetPos, hBlindFin, hBlindOpen, h3TapFail⟩


/-- Generic 2×2 matrix over any `[NonOrderedField K]` for Möbius / Stern–Brocot / Artin braids. -/
structure m139_NoFMat2 (K : Type u) where
  a11 : K
  a12 : K
  a21 : K
  a22 : K

def m139_nofDet2 {K : Type u} [NonOrderedField K] (M : m139_NoFMat2 K) : K :=
  M.a11 * M.a22 - M.a12 * M.a21

def m139_nofMul2 {K : Type u} [NonOrderedField K] (M N : m139_NoFMat2 K) : m139_NoFMat2 K where
  a11 := M.a11 * N.a11 + M.a12 * N.a21
  a12 := M.a11 * N.a12 + M.a12 * N.a22
  a21 := M.a21 * N.a11 + M.a22 * N.a21
  a22 := M.a21 * N.a12 + M.a22 * N.a22

private theorem m139_nof_add_zero {K : Type u} [NonOrderedField K] (a : K) : a + 0 = a :=
  NonOrderedField.add_zero a

private theorem m139_nof_zero_mul {K : Type u} [NonOrderedField K] (a : K) : 0 * a = 0 :=
  NonOrderedField.zero_mul a

private theorem m139_nof_one_mul {K : Type u} [NonOrderedField K] (a : K) : 1 * a = a :=
  NonOrderedField.one_mul a

private theorem m139_nof_neg_mul {K : Type u} [NonOrderedField K] (p q : K) :
    (-p) * q = -(p * q) := by
  have hs : p * q + (-p) * q = 0 := by
    rw [← NonOrderedField.right_distrib, NonOrderedField.add_neg_cancel]
    exact m139_nof_zero_mul q
  have h2 := congrArg (fun t => -(p * q) + t) hs
  dsimp at h2
  rw [← NonOrderedField.add_assoc, NonOrderedField.neg_add_cancel,
      NonOrderedField.zero_add, m139_nof_add_zero] at h2
  exact h2

private theorem m139_nof_mul_neg {K : Type u} [NonOrderedField K] (p q : K) :
    p * (-q) = -(p * q) := by
  rw [NonOrderedField.mul_comm p (-q), m139_nof_neg_mul q p, NonOrderedField.mul_comm q p]

private theorem m139_nof_neg_add {K : Type u} [NonOrderedField K] (p q : K) :
    -(p + q) = -p + -q := by
  have hs : (p + q) + (-p + -q) = 0 := by
    calc (p + q) + (-p + -q)
      _ = p + (q + (-p + -q)) := NonOrderedField.add_assoc p q _
      _ = p + ((q + -p) + -q) := by rw [← NonOrderedField.add_assoc q (-p) (-q)]
      _ = p + ((-p + q) + -q) := by rw [NonOrderedField.add_comm q (-p)]
      _ = p + (-p + (q + -q)) := by rw [NonOrderedField.add_assoc (-p) q (-q)]
      _ = p + (-p + 0) := by
          have hq : q + -q = 0 := NonOrderedField.add_neg_cancel q
          rw [hq]
      _ = p + -p := by rw [m139_nof_add_zero]
      _ = 0 := NonOrderedField.add_neg_cancel p
  have h2 := congrArg (fun t => -(p + q) + t) hs
  dsimp at h2
  rw [← NonOrderedField.add_assoc, NonOrderedField.neg_add_cancel,
      NonOrderedField.zero_add, m139_nof_add_zero] at h2
  exact h2.symm

/-- **Lemma W2-S06.1 (`m139_nof_det2_mul_multiplicative`)**:
    Over ANY `[NonOrderedField K]`, `det(M * N) = det(M) * det(N)` for 2×2 Möbius/braid matrices. -/
theorem m139_nof_det2_mul_multiplicative {K : Type u} [NonOrderedField K]
    (M N : m139_NoFMat2 K) :
    m139_nofDet2 (m139_nofMul2 M N) = m139_nofDet2 M * m139_nofDet2 N := by
  unfold m139_nofDet2 m139_nofMul2
  dsimp only
  let a := M.a11; let b := M.a12; let c := M.a21; let d := M.a22
  let e := N.a11; let f := N.a12; let g := N.a21; let h := N.a22
  let t_adeh := (a * d) * (e * h)
  let t_adfg := (a * d) * (f * g)
  let t_bceh := (b * c) * (e * h)
  let t_bcfg := (b * c) * (f * g)
  have h4 : ∀ p q r s : K, (p * q) * (r * s) = (p * r) * (q * s) := fun p q r s => by
    rw [NonOrderedField.mul_assoc p q _, ← NonOrderedField.mul_assoc q r s,
        NonOrderedField.mul_comm q r, NonOrderedField.mul_assoc r q s,
        ← NonOrderedField.mul_assoc p r _]
  have hL1 : (a * e + b * g) * (c * f + d * h) =
      ((a * e) * (c * f) + t_adeh) + (t_bcfg + (b * g) * (d * h)) := by
    rw [NonOrderedField.right_distrib, NonOrderedField.left_distrib, NonOrderedField.left_distrib]
    have h_ae_dh : (a * e) * (d * h) = t_adeh := h4 a e d h
    have h_bg_cf : (b * g) * (c * f) = t_bcfg := by
      calc (b * g) * (c * f)
        _ = (b * c) * (g * f) := h4 b g c f
        _ = (b * c) * (f * g) := by rw [NonOrderedField.mul_comm g f]
    rw [h_ae_dh, h_bg_cf]
  have hL2 : (a * f + b * h) * (c * e + d * g) =
      ((a * e) * (c * f) + t_adfg) + (t_bceh + (b * g) * (d * h)) := by
    rw [NonOrderedField.right_distrib, NonOrderedField.left_distrib, NonOrderedField.left_distrib]
    have h1 : (a * f) * (c * e) = (a * e) * (c * f) := by
      calc (a * f) * (c * e)
        _ = (a * c) * (f * e) := h4 a f c e
        _ = (a * c) * (e * f) := by rw [NonOrderedField.mul_comm f e]
        _ = (a * e) * (c * f) := h4 a c e f
    have h2 : (a * f) * (d * g) = t_adfg := h4 a f d g
    have h3 : (b * h) * (c * e) = t_bceh := by
      calc (b * h) * (c * e)
        _ = (b * c) * (h * e) := h4 b h c e
        _ = (b * c) * (e * h) := by rw [NonOrderedField.mul_comm h e]
    have h4' : (b * h) * (d * g) = (b * g) * (d * h) := by
      calc (b * h) * (d * g)
        _ = (b * d) * (h * g) := h4 b h d g
        _ = (b * d) * (g * h) := by rw [NonOrderedField.mul_comm h g]
        _ = (b * g) * (d * h) := h4 b d g h
    rw [h1, h2, h3, h4']
  have hRHS : (a * d - b * c) * (e * h - f * g) =
      (t_adeh + -t_adfg) + (-t_bceh + t_bcfg) := by
    rw [NonOrderedField.sub_def, NonOrderedField.sub_def,
        NonOrderedField.right_distrib, NonOrderedField.left_distrib, NonOrderedField.left_distrib,
        m139_nof_mul_neg (a * d) (f * g),
        m139_nof_neg_mul (b * c) (e * h),
        m139_nof_mul_neg (-(b * c)) (f * g),
        m139_nof_neg_mul (b * c) (f * g)]
    have hnn : -(-t_bcfg) = t_bcfg := by
      have hs : -t_bcfg + t_bcfg = 0 := NonOrderedField.neg_add_cancel t_bcfg
      have h2 := congrArg (fun t => -(-t_bcfg) + t) hs
      dsimp at h2
      rw [← NonOrderedField.add_assoc, NonOrderedField.neg_add_cancel,
          NonOrderedField.zero_add, m139_nof_add_zero] at h2
      exact h2.symm
    rw [hnn]
  let X := (a * e) * (c * f)
  let Y := (b * g) * (d * h)
  have h_mid : ∀ p q r s : K, (p + q) + (r + s) = (p + r) + (q + s) := fun p q r s => by
    rw [NonOrderedField.add_assoc p q _, ← NonOrderedField.add_assoc q r s,
        NonOrderedField.add_comm q r, NonOrderedField.add_assoc r q s,
        ← NonOrderedField.add_assoc p r _]
  rw [hL1, hL2, NonOrderedField.sub_def, m139_nof_neg_add, m139_nof_neg_add, m139_nof_neg_add, hRHS]
  have h_swap_cancel : ∀ p q : K, (p + q) + -p = q := fun p q => by
    rw [NonOrderedField.add_comm p q, NonOrderedField.add_assoc q p (-p),
        NonOrderedField.add_neg_cancel, NonOrderedField.add_zero]
  rw [h_mid (X + t_adeh) (t_bcfg + Y) (-X + -t_adfg) (-t_bceh + -Y)]
  have hA : (X + t_adeh) + (-X + -t_adfg) = t_adeh + -t_adfg := by
    rw [← NonOrderedField.add_assoc (X + t_adeh) (-X) (-t_adfg), h_swap_cancel X t_adeh]
  have hB : (t_bcfg + Y) + (-t_bceh + -Y) = -t_bceh + t_bcfg := by
    rw [NonOrderedField.add_comm (-t_bceh) (-Y),
        ← NonOrderedField.add_assoc (t_bcfg + Y) (-Y) (-t_bceh),
        NonOrderedField.add_assoc t_bcfg Y (-Y), NonOrderedField.add_neg_cancel,
        NonOrderedField.add_zero, NonOrderedField.add_comm t_bcfg (-t_bceh)]
  rw [hA, hB]

/-- **Lemma W2-S06.2 (`m139_stern_brocot_unimodular_nof`)**:
    Over ANY `[NonOrderedField K]`, the Stern–Brocot left/right generators
    `M_L = [[1,0],[1,1]]` and `M_R = [[1,1],[0,1]]` have determinant `1` and
    preserve `det` under right multiplication (matching `M186` unimodularity). -/
theorem m139_stern_brocot_unimodular_nof {K : Type u} [NonOrderedField K] (M : m139_NoFMat2 K) :
    let ML : m139_NoFMat2 K := ⟨1, 0, 1, 1⟩
    let MR : m139_NoFMat2 K := ⟨1, 1, 0, 1⟩
    m139_nofDet2 ML = 1 ∧
    m139_nofDet2 MR = 1 ∧
    m139_nofDet2 (m139_nofMul2 M ML) = m139_nofDet2 M ∧
    m139_nofDet2 (m139_nofMul2 M MR) = m139_nofDet2 M := by
  have hmul_one : ∀ x : K, x * 1 = x := fun x => by
    rw [NonOrderedField.mul_comm x 1, m139_nof_one_mul x]
  have hneg_zero : -(0 : K) = 0 :=
    (NonOrderedField.zero_add (-(0 : K))).symm.trans (NonOrderedField.add_neg_cancel (0 : K))
  have hML : m139_nofDet2 (⟨1, 0, 1, 1⟩ : m139_NoFMat2 K) = 1 := by
    unfold m139_nofDet2; dsimp only
    rw [hmul_one 1, hmul_one 0, NonOrderedField.sub_def, hneg_zero, m139_nof_add_zero]
  have hMR : m139_nofDet2 (⟨1, 1, 0, 1⟩ : m139_NoFMat2 K) = 1 := by
    unfold m139_nofDet2; dsimp only
    rw [hmul_one 1, m139_nof_one_mul 0, NonOrderedField.sub_def, hneg_zero, m139_nof_add_zero]
  refine ⟨hML, hMR, ?_, ?_⟩
  · rw [m139_nof_det2_mul_multiplicative M _, hML, hmul_one]
  · rw [m139_nof_det2_mul_multiplicative M _, hMR, hmul_one]

#print axioms m139_nof_det2_mul_multiplicative
#print axioms m139_stern_brocot_unimodular_nof

end M139ProjectiveMobiusCrossRatioMetrologyModule
