/-! ## Module 66: Shattering Distance-Dependent Wireless Power Collapse via Unbroken Parity-Time (`PT`) Symmetric Self-Tuning Coupled Resonators -/

section ParityTimeSymmetricWirelessPowerConstantEfficiencyModule

variable {F : Type u} [OrderedField F]

/-! ### Section 66.1: Constructive `OrderedField` Algebraic & Complex-Quadrature Helpers -/

private theorem m66_eq_of_mul_left_cancel {k a b : F} (hk : k ≠ 0) (h : k * a = k * b) : a = b := by
  apply eq_of_mul_right_cancel hk
  rw [mul_comm a k, h, mul_comm k b]

theorem m66_div_eq_div_of_mul_eq {a b c d : F} (hb : b ≠ 0) (hd : d ≠ 0)
    (h : a * d = c * b) : a / b = c / d := by
  apply eq_of_mul_right_cancel hb
  rw [div_mul_cancel a hb]
  apply eq_of_mul_right_cancel hd
  calc a * d
    _ = c * b := h
    _ = ((c / d) * d) * b := by rw [div_mul_cancel c hd]
    _ = ((c / d) * b) * d := by
        rw [mul_assoc (c / d) d b, mul_comm d b, ← mul_assoc (c / d) b d]

theorem m66_sub_div_eq_div_of_mul_eq {a b c d num den : F}
    (hb : b ≠ 0) (hd : d ≠ 0) (hden : den ≠ 0)
    (h : (a * d - c * b) * den = num * (b * d)) :
    a / b - c / d = num / den := by
  have hbd : b * d ≠ 0 := mul_ne_zero hb hd
  apply eq_of_mul_right_cancel hbd
  have h_lhs : (a / b - c / d) * (b * d) = a * d - c * b := by
    calc (a / b - c / d) * (b * d)
      _ = (a / b) * (b * d) - (c / d) * (b * d) := sub_mul _ _ _
      _ = ((a / b) * b) * d - ((c / d) * d) * b := by
          rw [← mul_assoc (a / b) b d, mul_comm b d, ← mul_assoc (c / d) d b]
      _ = a * d - c * b := by rw [div_mul_cancel a hb, div_mul_cancel c hd]
  rw [h_lhs]
  apply eq_of_mul_right_cancel hden
  calc (a * d - c * b) * den
    _ = num * (b * d) := h
    _ = ((num / den) * den) * (b * d) := by rw [div_mul_cancel num hden]
    _ = ((num / den) * (b * d)) * den := by
        rw [mul_assoc (num / den) den (b * d), mul_comm den (b * d),
            ← mul_assoc (num / den) (b * d) den]

private theorem m66_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) : (0 : F) ≤ a / b := by
  rw [div_eq_mul_inv]
  exact mul_nonneg ha (le_of_lt (inv_pos hb))

private theorem m66_div_lt_one_of_lt {a b : F} (hb : (0 : F) < b) (hab : a < b) : a / b < 1 := by
  have h1 : a * inv b < b * inv b := mul_lt_mul_of_pos_right hab (inv_pos hb)
  rw [← div_eq_mul_inv, mul_inv_cancel (ne_of_gt hb)] at h1
  exact h1

theorem m66_lt_div_of_mul_lt {a b c : F} (hc : (0 : F) < c) (h : a * c < b) : a < b / c := by
  have h1 : (a * c) * inv c < b * inv c := mul_lt_mul_of_pos_right h (inv_pos hc)
  rw [mul_assoc a c (inv c), mul_inv_cancel (ne_of_gt hc), mul_one, ← div_eq_mul_inv] at h1
  exact h1

private theorem m66_two_mul (z : F) : (2 : F) * z = z + z := by
  show ((1 : F) + 1) * z = z + z
  rw [add_mul, one_mul]

theorem m66_four_eq_two_add_two : (4 : F) = 2 + 2 := rfl

private theorem m66_two_mul_two : (2 : F) * 2 = 4 := by
  rw [m66_two_mul 2]
  rfl

theorem m66_four_mul (z : F) : (4 : F) * z = (z + z) + (z + z) := by
  rw [m66_four_eq_two_add_two, add_mul, m66_two_mul]

private theorem m66_sq_neg (x : F) : sq (-x) = sq x := by
  unfold sq
  exact neg_mul_neg x x

private theorem m66_sq_mul (a b : F) : sq (a * b) = sq a * sq b := by
  unfold sq
  exact mul_mul_mul_comm a b a b

private theorem m66_sq_div (a b : F) (hb : b ≠ 0) : sq (a / b) = sq a / sq b := by
  have hsb : sq b ≠ 0 := by
    unfold sq
    exact mul_ne_zero hb hb
  apply (eq_div_iff_mul_eq hsb).mpr
  calc sq b * sq (a / b)
    _ = sq (b * (a / b)) := (m66_sq_mul b (a / b)).symm
    _ = sq a := by rw [mul_div_cancel_left a hb]

private theorem m66_sq_lt_sq_of_pos {a b : F} (ha : (0 : F) < a) (hab : a < b) : sq a < sq b := by
  unfold sq
  have hb : (0 : F) < b := OrderedField.lt_trans ha hab
  exact OrderedField.lt_trans (mul_lt_mul_of_pos_right hab ha) (mul_lt_mul_of_pos_left hab hb)

private theorem m66_eq_zero_of_sq_eq_zero {x : F} (h : sq x = 0) : x = 0 := by
  cases OrderedField.lt_trichotomy x 0 with
  | inl hlt =>
    have hne : x ≠ 0 := fun hx0 => OrderedField.lt_irrefl 0 (hx0 ▸ hlt)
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

theorem m66_sq_sub_add_two_mul (x y : F) : sq (x - y) + (x * y + x * y) = sq x + sq y := by
  have hexp : sq (x - y) = (sq x - x * y) - (x * y - sq y) := by
    unfold sq
    calc (x - y) * (x - y)
      _ = (x - y) * x - (x - y) * y := mul_sub (x - y) x y
      _ = (x * x - y * x) - (x * y - y * y) := by rw [sub_mul, sub_mul]
      _ = (x * x - x * y) - (x * y - y * y) := by rw [mul_comm y x]
  calc sq (x - y) + (x * y + x * y)
    _ = ((sq x - x * y) - (x * y - sq y)) + (x * y + x * y) := by rw [hexp]
    _ = ((sq x - x * y) + (sq y - x * y)) + (x * y + x * y) := by
        rw [sub_eq_add_neg (sq x - x * y) (x * y - sq y), neg_sub (x * y) (sq y)]
    _ = ((sq x - x * y) + x * y) + ((sq y - x * y) + x * y) :=
        add_add_add_comm (sq x - x * y) (sq y - x * y) (x * y) (x * y)
    _ = sq x + sq y := by rw [sub_add_cancel (sq x) (x * y), sub_add_cancel (sq y) (x * y)]

private theorem m66_sq_add_expand (x y : F) : sq (x + y) = (sq x + sq y) + (x * y + x * y) := by
  unfold sq
  calc (x + y) * (x + y)
    _ = (x + y) * x + (x + y) * y := mul_add (x + y) x y
    _ = (x * x + y * x) + (x * y + y * y) := by rw [add_mul, add_mul]
    _ = (x * x + x * y) + (x * y + y * y) := by rw [mul_comm y x]
    _ = (x * x + x * y) + (y * y + x * y) := by rw [add_comm (x * y) (y * y)]
    _ = (x * x + y * y) + (x * y + x * y) := add_add_add_comm (x * x) (x * y) (y * y) (x * y)

/-- Fundamental distance-detuning algebraic identity:
    `(x + y)² - 4 x y = (x - y)²`. -/
private theorem m66_sq_add_sub_four_mul (x y : F) : sq (x + y) - 4 * (x * y) = sq (x - y) := by
  have hsum : sq (x - y) + 4 * (x * y) = sq (x + y) := by
    calc sq (x - y) + 4 * (x * y)
      _ = sq (x - y) + ((x * y + x * y) + (x * y + x * y)) := by rw [m66_four_mul (x * y)]
      _ = (sq (x - y) + (x * y + x * y)) + (x * y + x * y) :=
          (add_assoc (sq (x - y)) (x * y + x * y) (x * y + x * y)).symm
      _ = (sq x + sq y) + (x * y + x * y) := by rw [m66_sq_sub_add_two_mul x y]
      _ = sq (x + y) := (m66_sq_add_expand x y).symm
  rw [← hsum, add_sub_cancel]

/-- Brahmagupta-Fibonacci complex-modulus identity:
    `(a c - b d)² + (b c + a d)² = (a² + b²) (c² + d²)`. -/
private theorem m66_brahmagupta_two_sq (a b c d : F) :
    sq (a * c - b * d) + sq (b * c + a * d) = (sq a + sq b) * (sq c + sq d) := by
  have habcd : (a * c) * (b * d) = (b * c) * (a * d) := by
    calc (a * c) * (b * d)
      _ = (a * b) * (c * d) := mul_mul_mul_comm a c b d
      _ = (b * a) * (c * d) := by rw [mul_comm a b]
      _ = (b * c) * (a * d) := mul_mul_mul_comm b a c d
  let p := (a * c) * (b * d) + (a * c) * (b * d)
  have h1 : sq (a * c - b * d) + p = sq (a * c) + sq (b * d) :=
    m66_sq_sub_add_two_mul (a * c) (b * d)
  have h2 : sq (b * c + a * d) = (sq (b * c) + sq (a * d)) + p := by
    calc sq (b * c + a * d)
      _ = (sq (b * c) + sq (a * d)) + ((b * c) * (a * d) + (b * c) * (a * d)) :=
          m66_sq_add_expand (b * c) (a * d)
      _ = (sq (b * c) + sq (a * d)) + p := by rw [← habcd]
  calc sq (a * c - b * d) + sq (b * c + a * d)
    _ = sq (a * c - b * d) + ((sq (b * c) + sq (a * d)) + p) := by rw [h2]
    _ = sq (a * c - b * d) + (p + (sq (b * c) + sq (a * d))) := by
        rw [add_comm (sq (b * c) + sq (a * d)) p]
    _ = (sq (a * c - b * d) + p) + (sq (b * c) + sq (a * d)) :=
        (add_assoc (sq (a * c - b * d)) p (sq (b * c) + sq (a * d))).symm
    _ = (sq (a * c) + sq (b * d)) + (sq (b * c) + sq (a * d)) := by rw [h1]
    _ = (sq a * sq c + sq b * sq d) + (sq b * sq c + sq a * sq d) := by
        rw [m66_sq_mul a c, m66_sq_mul b d, m66_sq_mul b c, m66_sq_mul a d]
    _ = (sq a * sq c + sq b * sq d) + (sq a * sq d + sq b * sq c) := by
        rw [add_comm (sq b * sq c) (sq a * sq d)]
    _ = (sq a * sq c + sq a * sq d) + (sq b * sq d + sq b * sq c) :=
        add_add_add_comm (sq a * sq c) (sq b * sq d) (sq a * sq d) (sq b * sq c)
    _ = sq a * (sq c + sq d) + sq b * (sq c + sq d) := by
        rw [add_comm (sq b * sq d) (sq b * sq c), ← mul_add (sq a), ← mul_add (sq b)]
    _ = (sq a + sq b) * (sq c + sq d) := (add_mul (sq a) (sq b) (sq c + sq d)).symm

/-! ### Section 66.2: Operational Coupled-Resonator WPT Circuit Models -/

/-- Exact 2-coil quadrature KVL for a passive fixed-frequency resonant wireless power link
    (`ω = ω₀`, tank self-reactance `X_det = 0`, matched source impedance `R_s = R_load`,
    mutual reactance `X_m = ω₀ M(d)`, RMS voltage source `V_s`):
    - `Tx` loop: `R_load · I_tx + j X_m · I_rx = V_s`
    - `Rx` loop: `j X_m · I_tx + R_load · I_rx = 0`. -/
def m66_isPassiveFixedFreqKVL
    (V_s R_load X_m Itx_re Itx_im Irx_re Irx_im : F) : Prop :=
  R_load * Itx_re - X_m * Irx_im = V_s ∧
  R_load * Itx_im + X_m * Irx_re = 0 ∧
  -(X_m * Itx_im) + R_load * Irx_re = 0 ∧
  X_m * Itx_re + R_load * Irx_im = 0

/-- Delivered receiver load power `P_passive(X_m)` of a passive fixed-frequency resonant WPT link. -/
def m66_passiveFixedFreqLoadPower (V_s R_load X_m : F) : F :=
  (R_load * sq V_s * sq X_m) / sq (sq R_load + sq X_m)

/-- General coupled active-gain / passive-loss 2-coil quadrature KVL residuals:
    - `Tx` loop: `(-R_gain + j X_det) · I_tx + j X_m · I_rx = 0`
    - `Rx` loop: `j X_m · I_tx + (R_0 + j X_det) · I_rx = 0`. -/
def m66_gainLossTxRe (R_gain X_det X_m Itx_re Itx_im Irx_im : F) : F :=
  -(R_gain * Itx_re) - X_det * Itx_im - X_m * Irx_im

def m66_gainLossTxIm (R_gain X_det X_m Itx_re Itx_im Irx_re : F) : F :=
  -(R_gain * Itx_im) + X_det * Itx_re + X_m * Irx_re

def m66_gainLossRxRe (R_0 X_det X_m Itx_im Irx_re Irx_im : F) : F :=
  -(X_m * Itx_im) + R_0 * Irx_re - X_det * Irx_im

def m66_gainLossRxIm (R_0 X_det X_m Itx_re Irx_re Irx_im : F) : F :=
  X_m * Itx_re + R_0 * Irx_im + X_det * Irx_re

def m66_isGainLossCoupledKVL
    (R_gain R_0 X_det X_m Itx_re Itx_im Irx_re Irx_im : F) : Prop :=
  m66_gainLossTxRe R_gain X_det X_m Itx_re Itx_im Irx_im = 0 ∧
  m66_gainLossTxIm R_gain X_det X_m Itx_re Itx_im Irx_re = 0 ∧
  m66_gainLossRxRe R_0 X_det X_m Itx_im Irx_re Irx_im = 0 ∧
  m66_gainLossRxIm R_0 X_det X_m Itx_re Irx_re Irx_im = 0

/-- Exact Parity-Time (`PT`) symmetric coupled gain-loss KVL (`R_gain = R_0`):
    `(-R_0 + j X_det) I_tx + j X_m I_rx = 0` and `j X_m I_tx + (R_0 + j X_det) I_rx = 0`. -/
def m66_isPTCoupledKVL
    (R_0 X_det X_m Itx_re Itx_im Irx_re Irx_im : F) : Prop :=
  m66_isGainLossCoupledKVL R_0 R_0 X_det X_m Itx_re Itx_im Irx_re Irx_im

/-- Effective non-Hermitian coupled-mode Hamiltonian `H_eff = -j Z`:
    `H_1(I) = (X_det + j R_0) I_tx + X_m I_rx`, `H_2(I) = X_m I_tx + (X_det - j R_0) I_rx`. -/
def m66_ptEffHam1Re (R_0 X_det X_m Itx_re Itx_im Irx_re : F) : F :=
  X_det * Itx_re - R_0 * Itx_im + X_m * Irx_re

def m66_ptEffHam1Im (R_0 X_det X_m Itx_re Itx_im Irx_im : F) : F :=
  R_0 * Itx_re + X_det * Itx_im + X_m * Irx_im

def m66_ptEffHam2Re (R_0 X_det X_m Itx_re Irx_re Irx_im : F) : F :=
  X_m * Itx_re + X_det * Irx_re + R_0 * Irx_im

def m66_ptEffHam2Im (R_0 X_det X_m Itx_im Irx_re Irx_im : F) : F :=
  X_m * Itx_im - R_0 * Irx_re + X_det * Irx_im

/-- Reflected input impedance `Z_in(X_det) = j X_det + X_m² / (R_0 + j X_det)` looking into the
    transmitter resonator loaded by the coupled receiver loop `(R_0 + j X_det)`. -/
def m66_reflectedZinRe (R_0 X_det X_m : F) : F :=
  (sq X_m * R_0) / (sq R_0 + sq X_det)

def m66_reflectedZinIm (R_0 X_det X_m : F) : F :=
  X_det - (sq X_m * X_det) / (sq R_0 + sq X_det)

/-- Secular determinant elimination for any coupled gain-loss KVL solution:
    eliminating `(Irx_re, Irx_im)` proves both real and imaginary parts of the 2×2 secular
    determinant annihilate `sq Itx_re + sq Itx_im`. -/
theorem m66_secularElimination
    {R_gain R_0 X_det X_m Itx_re Itx_im Irx_re Irx_im : F}
    (hkvl : m66_isGainLossCoupledKVL R_gain R_0 X_det X_m Itx_re Itx_im Irx_re Irx_im) :
    (sq X_m - R_gain * R_0 - sq X_det) * (sq Itx_re + sq Itx_im) = 0 ∧
    (X_det * (R_0 - R_gain)) * (sq Itx_re + sq Itx_im) = 0 := by
  rcases hkvl with ⟨htx_re, htx_im, hrx_re, hrx_im⟩
  unfold m66_gainLossTxRe at htx_re
  unfold m66_gainLossTxIm at htx_im
  unfold m66_gainLossRxRe at hrx_re
  unfold m66_gainLossRxIm at hrx_im
  have h_xm_irx_im : X_m * Irx_im = -(R_gain * Itx_re) - X_det * Itx_im := by
    apply sub_eq_zero_iff.mp
    calc X_m * Irx_im - (-(R_gain * Itx_re) - X_det * Itx_im)
      _ = -((-(R_gain * Itx_re) - X_det * Itx_im) - X_m * Irx_im) :=
          (neg_sub (-(R_gain * Itx_re) - X_det * Itx_im) (X_m * Irx_im)).symm
      _ = 0 := by rw [htx_re, neg_zero]
  have h_xm_irx_re : X_m * Irx_re = R_gain * Itx_im - X_det * Itx_re := by
    have h2 : X_m * Irx_re = -(-(R_gain * Itx_im) + X_det * Itx_re) :=
      eq_neg_of_add_eq_zero htx_im
    rw [h2, neg_add, neg_neg, ← sub_eq_add_neg]
  have h_ere :
      (sq X_m - R_gain * R_0 - sq X_det) * Itx_re - (X_det * (R_0 - R_gain)) * Itx_im = 0 := by
    have h0 : X_m * (X_m * Itx_re + R_0 * Irx_im + X_det * Irx_re) = 0 := by
      rw [hrx_im, mul_zero]
    have h_exp :
        X_m * (X_m * Itx_re + R_0 * Irx_im + X_det * Irx_re) =
        (sq X_m - R_gain * R_0 - sq X_det) * Itx_re - (X_det * (R_0 - R_gain)) * Itx_im := by
      unfold sq
      calc X_m * ((X_m * Itx_re + R_0 * Irx_im) + X_det * Irx_re)
        _ = (X_m * (X_m * Itx_re) + X_m * (R_0 * Irx_im)) + X_m * (X_det * Irx_re) := by
            rw [mul_add, mul_add]
        _ = ((X_m * X_m) * Itx_re + R_0 * (X_m * Irx_im)) + X_det * (X_m * Irx_re) := by
            rw [← mul_assoc X_m X_m Itx_re,
                ← mul_assoc X_m R_0 Irx_im, mul_comm X_m R_0, mul_assoc R_0 X_m Irx_im,
                ← mul_assoc X_m X_det Irx_re, mul_comm X_m X_det, mul_assoc X_det X_m Irx_re]
        _ = ((X_m * X_m) * Itx_re + R_0 * (-(R_gain * Itx_re) - X_det * Itx_im)) +
              X_det * (R_gain * Itx_im - X_det * Itx_re) := by
            rw [h_xm_irx_im, h_xm_irx_re]
        _ = (((X_m * X_m) * Itx_re - (R_gain * R_0) * Itx_re) - (X_det * R_0) * Itx_im) +
              ((X_det * R_gain) * Itx_im - (X_det * X_det) * Itx_re) := by
            rw [mul_sub R_0 (-(R_gain * Itx_re)) (X_det * Itx_im),
                mul_neg R_0 (R_gain * Itx_re),
                ← mul_assoc R_0 R_gain Itx_re, mul_comm R_0 R_gain,
                ← mul_assoc R_0 X_det Itx_im, mul_comm R_0 X_det,
                sub_eq_add_neg (-( (R_gain * R_0) * Itx_re)) ((X_det * R_0) * Itx_im),
                ← add_assoc ((X_m * X_m) * Itx_re) (-((R_gain * R_0) * Itx_re))
                  (-((X_det * R_0) * Itx_im)),
                ← sub_eq_add_neg ((X_m * X_m) * Itx_re) ((R_gain * R_0) * Itx_re),
                ← sub_eq_add_neg (((X_m * X_m) * Itx_re - (R_gain * R_0) * Itx_re))
                  ((X_det * R_0) * Itx_im),
                mul_sub X_det (R_gain * Itx_im) (X_det * Itx_re),
                ← mul_assoc X_det R_gain Itx_im,
                ← mul_assoc X_det X_det Itx_re]
        _ = ((X_m * X_m) * Itx_re - (R_gain * R_0) * Itx_re - (X_det * X_det) * Itx_re) -
              ((X_det * R_0) * Itx_im - (X_det * R_gain) * Itx_im) := by
            rw [sub_eq_add_neg (((X_m * X_m) * Itx_re - (R_gain * R_0) * Itx_re))
                  ((X_det * R_0) * Itx_im),
                sub_eq_add_neg ((X_det * R_gain) * Itx_im) ((X_det * X_det) * Itx_re),
                add_comm ((X_det * R_gain) * Itx_im) (-((X_det * X_det) * Itx_re)),
                add_add_add_comm ((X_m * X_m) * Itx_re - (R_gain * R_0) * Itx_re)
                  (-((X_det * R_0) * Itx_im))
                  (-((X_det * X_det) * Itx_re))
                  ((X_det * R_gain) * Itx_im),
                ← sub_eq_add_neg ((X_m * X_m) * Itx_re - (R_gain * R_0) * Itx_re)
                  ((X_det * X_det) * Itx_re),
                add_comm (-((X_det * R_0) * Itx_im)) ((X_det * R_gain) * Itx_im),
                ← sub_eq_add_neg ((X_det * R_gain) * Itx_im) ((X_det * R_0) * Itx_im),
                ← neg_sub ((X_det * R_0) * Itx_im) ((X_det * R_gain) * Itx_im),
                ← sub_eq_add_neg]
        _ = (X_m * X_m - R_gain * R_0 - X_det * X_det) * Itx_re -
              (X_det * (R_0 - R_gain)) * Itx_im := by
            rw [← sub_mul, ← sub_mul, ← sub_mul, ← mul_sub X_det R_0 R_gain]
    rw [← h_exp]
    exact h0
  have h_eim :
      (sq X_m - R_gain * R_0 - sq X_det) * Itx_im + (X_det * (R_0 - R_gain)) * Itx_re = 0 := by
    have h0 : -(X_m * (-(X_m * Itx_im) + R_0 * Irx_re - X_det * Irx_im)) = 0 := by
      rw [hrx_re, mul_zero, neg_zero]
    have h_exp :
        -(X_m * (-(X_m * Itx_im) + R_0 * Irx_re - X_det * Irx_im)) =
        (sq X_m - R_gain * R_0 - sq X_det) * Itx_im + (X_det * (R_0 - R_gain)) * Itx_re := by
      unfold sq
      calc -(X_m * ((-(X_m * Itx_im) + R_0 * Irx_re) - X_det * Irx_im))
        _ = X_m * (X_det * Irx_im - (-(X_m * Itx_im) + R_0 * Irx_re)) := by
            rw [← mul_neg, neg_sub]
        _ = X_m * (X_det * Irx_im) - X_m * (-(X_m * Itx_im) + R_0 * Irx_re) := mul_sub _ _ _
        _ = X_det * (X_m * Irx_im) - (-((X_m * X_m) * Itx_im) + R_0 * (X_m * Irx_re)) := by
            rw [← mul_assoc X_m X_det Irx_im, mul_comm X_m X_det, mul_assoc X_det X_m Irx_im,
                mul_add X_m (-(X_m * Itx_im)) (R_0 * Irx_re),
                mul_neg X_m (X_m * Itx_im), ← mul_assoc X_m X_m Itx_im,
                ← mul_assoc X_m R_0 Irx_re, mul_comm X_m R_0, mul_assoc R_0 X_m Irx_re]
        _ = X_det * (-(R_gain * Itx_re) - X_det * Itx_im) +
              ((X_m * X_m) * Itx_im - R_0 * (R_gain * Itx_im - X_det * Itx_re)) := by
            rw [h_xm_irx_im, h_xm_irx_re,
                sub_eq_add_neg (X_det * (-(R_gain * Itx_re) - X_det * Itx_im)),
                neg_add, neg_neg, ← sub_eq_add_neg ((X_m * X_m) * Itx_im)]
        _ = (-((X_det * R_gain) * Itx_re) - (X_det * X_det) * Itx_im) +
              (((X_m * X_m) * Itx_im - (R_gain * R_0) * Itx_im) + (X_det * R_0) * Itx_re) := by
            rw [mul_sub X_det (-(R_gain * Itx_re)) (X_det * Itx_im),
                mul_neg X_det (R_gain * Itx_re),
                ← mul_assoc X_det R_gain Itx_re, ← mul_assoc X_det X_det Itx_im,
                mul_sub R_0 (R_gain * Itx_im) (X_det * Itx_re),
                ← mul_assoc R_0 R_gain Itx_im, mul_comm R_0 R_gain,
                ← mul_assoc R_0 X_det Itx_re, mul_comm R_0 X_det,
                sub_eq_add_neg ((X_m * X_m) * Itx_im)
                  ((R_gain * R_0) * Itx_im - (X_det * R_0) * Itx_re),
                neg_sub ((R_gain * R_0) * Itx_im) ((X_det * R_0) * Itx_re),
                sub_eq_add_neg ((X_det * R_0) * Itx_re) ((R_gain * R_0) * Itx_im),
                add_comm ((X_det * R_0) * Itx_re) (-((R_gain * R_0) * Itx_im)),
                ← add_assoc ((X_m * X_m) * Itx_im) (-((R_gain * R_0) * Itx_im))
                  ((X_det * R_0) * Itx_re),
                ← sub_eq_add_neg ((X_m * X_m) * Itx_im) ((R_gain * R_0) * Itx_im)]
        _ = ((X_m * X_m) * Itx_im - (R_gain * R_0) * Itx_im - (X_det * X_det) * Itx_im) +
              ((X_det * R_0) * Itx_re - (X_det * R_gain) * Itx_re) := by
            rw [sub_eq_add_neg (-((X_det * R_gain) * Itx_re)) ((X_det * X_det) * Itx_im),
                add_comm (-((X_det * R_gain) * Itx_re)) (-((X_det * X_det) * Itx_im)),
                add_add_add_comm (-((X_det * X_det) * Itx_im)) (-((X_det * R_gain) * Itx_re))
                  ((X_m * X_m) * Itx_im - (R_gain * R_0) * Itx_im) ((X_det * R_0) * Itx_re),
                add_comm (-((X_det * X_det) * Itx_im))
                  ((X_m * X_m) * Itx_im - (R_gain * R_0) * Itx_im),
                ← sub_eq_add_neg ((X_m * X_m) * Itx_im - (R_gain * R_0) * Itx_im)
                  ((X_det * X_det) * Itx_im),
                add_comm (-((X_det * R_gain) * Itx_re)) ((X_det * R_0) * Itx_re),
                ← sub_eq_add_neg ((X_det * R_0) * Itx_re) ((X_det * R_gain) * Itx_re)]
        _ = (X_m * X_m - R_gain * R_0 - X_det * X_det) * Itx_im +
              (X_det * (R_0 - R_gain)) * Itx_re := by
            rw [← sub_mul, ← sub_mul, ← sub_mul, ← mul_sub X_det R_0 R_gain]
    rw [← h_exp]
    exact h0
  let A := sq X_m - R_gain * R_0 - sq X_det
  let B := X_det * (R_0 - R_gain)
  constructor
  · have h_comb : Itx_re * (A * Itx_re - B * Itx_im) + Itx_im * (A * Itx_im + B * Itx_re) = 0 := by
      rw [h_ere, h_eim, mul_zero, mul_zero, add_zero]
    have h_cancel :
        (A * sq Itx_re - (B * Itx_im) * Itx_re) + (A * sq Itx_im + (B * Itx_im) * Itx_re) =
          A * (sq Itx_re + sq Itx_im) := by
      rw [sub_eq_add_neg (A * sq Itx_re) ((B * Itx_im) * Itx_re),
          add_add_add_comm (A * sq Itx_re) (-((B * Itx_im) * Itx_re))
            (A * sq Itx_im) ((B * Itx_im) * Itx_re),
          neg_add_cancel ((B * Itx_im) * Itx_re), add_zero, ← mul_add]
    calc A * (sq Itx_re + sq Itx_im)
      _ = (A * sq Itx_re - (B * Itx_im) * Itx_re) +
            (A * sq Itx_im + (B * Itx_im) * Itx_re) := h_cancel.symm
      _ = Itx_re * (A * Itx_re - B * Itx_im) + Itx_im * (A * Itx_im + B * Itx_re) := by
          unfold sq
          rw [mul_sub Itx_re (A * Itx_re) (B * Itx_im),
              mul_add Itx_im (A * Itx_im) (B * Itx_re),
              mul_comm Itx_re (A * Itx_re), mul_assoc A Itx_re Itx_re,
              mul_comm Itx_re (B * Itx_im),
              mul_comm Itx_im (A * Itx_im), mul_assoc A Itx_im Itx_im,
              ← mul_assoc Itx_im B Itx_re, mul_comm Itx_im B]
      _ = 0 := h_comb
  · have h_comb : Itx_re * (A * Itx_im + B * Itx_re) - Itx_im * (A * Itx_re - B * Itx_im) = 0 := by
      rw [h_eim, h_ere, mul_zero, mul_zero, sub_zero]
    have h_cancel2 :
        ((A * Itx_im) * Itx_re + B * sq Itx_re) - ((A * Itx_im) * Itx_re - B * sq Itx_im) =
          B * (sq Itx_re + sq Itx_im) := by
      rw [sub_eq_add_neg ((A * Itx_im) * Itx_re + B * sq Itx_re),
          neg_sub ((A * Itx_im) * Itx_re) (B * sq Itx_im),
          sub_eq_add_neg (B * sq Itx_im) ((A * Itx_im) * Itx_re),
          add_comm (B * sq Itx_im) (-((A * Itx_im) * Itx_re)),
          add_add_add_comm ((A * Itx_im) * Itx_re) (B * sq Itx_re)
            (-((A * Itx_im) * Itx_re)) (B * sq Itx_im),
          add_neg_cancel ((A * Itx_im) * Itx_re), zero_add, ← mul_add]
    calc B * (sq Itx_re + sq Itx_im)
      _ = ((A * Itx_im) * Itx_re + B * sq Itx_re) -
            ((A * Itx_im) * Itx_re - B * sq Itx_im) := h_cancel2.symm
      _ = Itx_re * (A * Itx_im + B * Itx_re) - Itx_im * (A * Itx_re - B * Itx_im) := by
          unfold sq
          rw [mul_add Itx_re (A * Itx_im) (B * Itx_re),
              mul_sub Itx_im (A * Itx_re) (B * Itx_im),
              mul_comm Itx_re (A * Itx_im),
              mul_comm Itx_re (B * Itx_re), mul_assoc B Itx_re Itx_re,
              ← mul_assoc Itx_im A Itx_re, mul_comm Itx_im A,
              mul_comm Itx_im (B * Itx_im), mul_assoc B Itx_im Itx_im]
      _ = 0 := h_comb

/-- Complex Tellegen active & reactive power balance across any `PT`-symmetric coupled 2-coil KVL state:
    1. Active power generated by `-R_0` equals active power absorbed by `+R_0`:
       `R_0 * (sq Irx_re + sq Irx_im) = R_0 * (sq Itx_re + sq Itx_im)`.
    2. Individual coil reactive balance:
       `X_det * (sq Itx_re + sq Itx_im) + X_m * (Itx_re * Irx_re + Itx_im * Irx_im) = 0`, and
       total reactive balance:
       `X_det * (sq Itx_re + sq Itx_im) + X_det * (sq Irx_re + sq Irx_im) + 2 * (X_m * (Itx_re * Irx_re + Itx_im * Irx_im)) = 0`. -/
theorem m66_ptTellegenActiveReactive
    {R_0 X_det X_m Itx_re Itx_im Irx_re Irx_im : F}
    (hkvl : m66_isPTCoupledKVL R_0 X_det X_m Itx_re Itx_im Irx_re Irx_im) :
    R_0 * (sq Irx_re + sq Irx_im) = R_0 * (sq Itx_re + sq Itx_im) ∧
    X_det * (sq Itx_re + sq Itx_im) + X_m * (Itx_re * Irx_re + Itx_im * Irx_im) = 0 ∧
    X_det * (sq Itx_re + sq Itx_im) + X_det * (sq Irx_re + sq Irx_im) +
      2 * (X_m * (Itx_re * Irx_re + Itx_im * Irx_im)) = 0 := by
  rcases hkvl with ⟨htx_re, htx_im, hrx_re, hrx_im⟩
  unfold m66_gainLossTxRe at htx_re
  unfold m66_gainLossTxIm at htx_im
  unfold m66_gainLossRxRe at hrx_re
  unfold m66_gainLossRxIm at hrx_im
  have htx1 : R_0 * Itx_re = -(X_det * Itx_im) - X_m * Irx_im := by
    have h1 : (-(R_0 * Itx_re)) + (-(X_det * Itx_im) - X_m * Irx_im) = 0 := by
      calc (-(R_0 * Itx_re)) + (-(X_det * Itx_im) - X_m * Irx_im)
        _ = (-(R_0 * Itx_re) - X_det * Itx_im) - X_m * Irx_im := by
            rw [sub_eq_add_neg (-(X_det * Itx_im)) (X_m * Irx_im),
                ← add_assoc (-(R_0 * Itx_re)) (-(X_det * Itx_im)) (-(X_m * Irx_im)),
                ← sub_eq_add_neg (-(R_0 * Itx_re)) (X_det * Itx_im),
                ← sub_eq_add_neg]
        _ = 0 := htx_re
    have h2 := eq_neg_of_add_eq_zero h1
    rw [neg_neg] at h2
    exact h2.symm
  have htx2 : R_0 * Itx_im = X_det * Itx_re + X_m * Irx_re := by
    have h1 : (-(R_0 * Itx_im)) + (X_det * Itx_re + X_m * Irx_re) = 0 := by
      rw [← add_assoc]
      exact htx_im
    have h2 := eq_neg_of_add_eq_zero h1
    rw [neg_neg] at h2
    exact h2.symm
  have hrx1 : R_0 * Irx_re = X_m * Itx_im + X_det * Irx_im := by
    apply sub_eq_zero_iff.mp
    calc R_0 * Irx_re - (X_m * Itx_im + X_det * Irx_im)
      _ = (-(X_m * Itx_im) + R_0 * Irx_re) - X_det * Irx_im := by
          rw [sub_eq_add_neg (R_0 * Irx_re), neg_add,
              ← add_assoc (R_0 * Irx_re) (-(X_m * Itx_im)) (-(X_det * Irx_im)),
              add_comm (R_0 * Irx_re) (-(X_m * Itx_im)), ← sub_eq_add_neg]
      _ = 0 := hrx_re
  have hrx2 : R_0 * Irx_im = -(X_m * Itx_re) - X_det * Irx_re := by
    have h1 : (X_m * Itx_re + X_det * Irx_re) + R_0 * Irx_im = 0 := by
      calc (X_m * Itx_re + X_det * Irx_re) + R_0 * Irx_im
        _ = (X_m * Itx_re + R_0 * Irx_im) + X_det * Irx_re := by
            rw [add_assoc (X_m * Itx_re) (X_det * Irx_re) (R_0 * Irx_im),
                add_comm (X_det * Irx_re) (R_0 * Irx_im), ← add_assoc]
        _ = 0 := hrx_im
    rw [eq_neg_of_add_eq_zero h1, neg_add, ← sub_eq_add_neg]
  have h_q1 : X_det * (sq Itx_re + sq Itx_im) + X_m * (Itx_re * Irx_re + Itx_im * Irx_im) = 0 := by
    unfold sq
    calc X_det * (Itx_re * Itx_re + Itx_im * Itx_im) +
          X_m * (Itx_re * Irx_re + Itx_im * Irx_im)
      _ = ((X_det * Itx_re) * Itx_re + (X_m * Irx_re) * Itx_re) +
            ((X_det * Itx_im) * Itx_im + (X_m * Irx_im) * Itx_im) := by
          rw [mul_add, mul_add, ← mul_assoc X_det Itx_re Itx_re,
              ← mul_assoc X_det Itx_im Itx_im,
              mul_comm Itx_re Irx_re, ← mul_assoc X_m Irx_re Itx_re,
              mul_comm Itx_im Irx_im, ← mul_assoc X_m Irx_im Itx_im,
              add_add_add_comm]
      _ = (R_0 * Itx_im) * Itx_re + (-(R_0 * Itx_re)) * Itx_im := by
          rw [← add_mul (X_det * Itx_re) (X_m * Irx_re) Itx_re, ← htx2,
              ← add_mul (X_det * Itx_im) (X_m * Irx_im) Itx_im]
          have hneg1 : X_det * Itx_im + X_m * Irx_im = -(R_0 * Itx_re) := by
            calc X_det * Itx_im + X_m * Irx_im
              _ = -(-(X_det * Itx_im) - X_m * Irx_im) := by
                  rw [sub_eq_add_neg, neg_add, neg_neg, neg_neg]
              _ = -(R_0 * Itx_re) := by rw [← htx1]
          rw [hneg1]
      _ = 0 := by
          rw [neg_mul, mul_assoc R_0 Itx_im Itx_re, mul_comm Itx_im Itx_re,
              ← mul_assoc R_0 Itx_re Itx_im, add_neg_cancel]
  have h_q2 : X_det * (sq Irx_re + sq Irx_im) + X_m * (Itx_re * Irx_re + Itx_im * Irx_im) = 0 := by
    unfold sq
    calc X_det * (Irx_re * Irx_re + Irx_im * Irx_im) +
          X_m * (Itx_re * Irx_re + Itx_im * Irx_im)
      _ = ((X_m * Itx_re) * Irx_re + (X_det * Irx_re) * Irx_re) +
            ((X_m * Itx_im) * Irx_im + (X_det * Irx_im) * Irx_im) := by
          rw [mul_add, mul_add,
              ← mul_assoc X_det Irx_re Irx_re, ← mul_assoc X_det Irx_im Irx_im,
              ← mul_assoc X_m Itx_re Irx_re, ← mul_assoc X_m Itx_im Irx_im,
              add_comm ((X_det * Irx_re) * Irx_re + (X_det * Irx_im) * Irx_im),
              add_add_add_comm]
      _ = (-(R_0 * Irx_im)) * Irx_re + (R_0 * Irx_re) * Irx_im := by
          rw [← add_mul (X_m * Itx_re) (X_det * Irx_re) Irx_re,
              ← add_mul (X_m * Itx_im) (X_det * Irx_im) Irx_im, ← hrx1]
          have hneg2 : X_m * Itx_re + X_det * Irx_re = -(R_0 * Irx_im) := by
            calc X_m * Itx_re + X_det * Irx_re
              _ = -(-(X_m * Itx_re) - X_det * Irx_re) := by
                  rw [sub_eq_add_neg, neg_add, neg_neg, neg_neg]
              _ = -(R_0 * Irx_im) := by rw [← hrx2]
          rw [hneg2]
      _ = 0 := by
          rw [neg_mul, mul_assoc R_0 Irx_im Irx_re, mul_comm Irx_im Irx_re,
              ← mul_assoc R_0 Irx_re Irx_im, neg_add_cancel]
  refine ⟨?_, h_q1, ?_⟩
  · have h_rx_p : R_0 * (sq Irx_re + sq Irx_im) =
        X_m * (Itx_im * Irx_re - Itx_re * Irx_im) := by
      unfold sq
      calc R_0 * (Irx_re * Irx_re + Irx_im * Irx_im)
        _ = (R_0 * Irx_re) * Irx_re + (R_0 * Irx_im) * Irx_im := by
            rw [mul_add, ← mul_assoc, ← mul_assoc]
        _ = (X_m * Itx_im + X_det * Irx_im) * Irx_re +
              (-(X_m * Itx_re) - X_det * Irx_re) * Irx_im := by
            rw [hrx1, hrx2]
        _ = ((X_m * (Itx_im * Irx_re)) + X_det * (Irx_im * Irx_re)) +
              (-(X_m * (Itx_re * Irx_im)) - X_det * (Irx_im * Irx_re)) := by
            rw [add_mul, sub_mul, neg_mul,
                mul_assoc X_m Itx_im Irx_re, mul_assoc X_det Irx_im Irx_re,
                mul_assoc X_m Itx_re Irx_im, mul_assoc X_det Irx_re Irx_im,
                mul_comm Irx_re Irx_im]
        _ = X_m * (Itx_im * Irx_re) - X_m * (Itx_re * Irx_im) := by
            rw [sub_eq_add_neg (-(X_m * (Itx_re * Irx_im))) (X_det * (Irx_im * Irx_re)),
                add_add_add_comm (X_m * (Itx_im * Irx_re)) (X_det * (Irx_im * Irx_re))
                  (-(X_m * (Itx_re * Irx_im))) (-(X_det * (Irx_im * Irx_re))),
                add_neg_cancel (X_det * (Irx_im * Irx_re)), add_zero, ← sub_eq_add_neg]
        _ = X_m * (Itx_im * Irx_re - Itx_re * Irx_im) := (mul_sub _ _ _).symm
    have h_tx_p : R_0 * (sq Itx_re + sq Itx_im) =
        X_m * (Itx_im * Irx_re - Itx_re * Irx_im) := by
      unfold sq
      calc R_0 * (Itx_re * Itx_re + Itx_im * Itx_im)
        _ = (R_0 * Itx_re) * Itx_re + (R_0 * Itx_im) * Itx_im := by
            rw [mul_add, ← mul_assoc, ← mul_assoc]
        _ = (-(X_det * Itx_im) - X_m * Irx_im) * Itx_re +
              (X_det * Itx_re + X_m * Irx_re) * Itx_im := by
            rw [htx1, htx2]
        _ = (-(X_det * (Itx_re * Itx_im)) - X_m * (Itx_re * Irx_im)) +
              (X_det * (Itx_re * Itx_im) + X_m * (Itx_im * Irx_re)) := by
            rw [sub_mul, add_mul, neg_mul,
                mul_assoc X_det Itx_im Itx_re, mul_comm Itx_im Itx_re,
                mul_assoc X_m Irx_im Itx_re, mul_comm Irx_im Itx_re,
                mul_assoc X_det Itx_re Itx_im,
                mul_assoc X_m Irx_re Itx_im, mul_comm Irx_re Itx_im]
        _ = X_m * (Itx_im * Irx_re) - X_m * (Itx_re * Irx_im) := by
            rw [sub_eq_add_neg (-(X_det * (Itx_re * Itx_im))) (X_m * (Itx_re * Irx_im)),
                add_add_add_comm (-(X_det * (Itx_re * Itx_im))) (-(X_m * (Itx_re * Irx_im)))
                  (X_det * (Itx_re * Itx_im)) (X_m * (Itx_im * Irx_re)),
                neg_add_cancel (X_det * (Itx_re * Itx_im)), zero_add,
                add_comm (-(X_m * (Itx_re * Irx_im))) (X_m * (Itx_im * Irx_re)),
                ← sub_eq_add_neg]
        _ = X_m * (Itx_im * Irx_re - Itx_re * Irx_im) := (mul_sub _ _ _).symm
    exact h_rx_p.trans h_tx_p.symm
  · calc X_det * (sq Itx_re + sq Itx_im) + X_det * (sq Irx_re + sq Irx_im) +
          2 * (X_m * (Itx_re * Irx_re + Itx_im * Irx_im))
      _ = (X_det * (sq Itx_re + sq Itx_im) + X_m * (Itx_re * Irx_re + Itx_im * Irx_im)) +
            (X_det * (sq Irx_re + sq Irx_im) + X_m * (Itx_re * Irx_re + Itx_im * Irx_im)) := by
          rw [m66_two_mul, add_add_add_comm]
      _ = 0 := by rw [h_q1, h_q2, add_zero]

/-! ### Section 66.3: Flagship `invented_...` Theorems on `PT`-Symmetric Wireless Power Transfer -/

/-- **Flagship Theorem 66.1 (`invented_passive_fixed_freq_wpt_kvl_and_power_law`)**:
    Exact 2-coil quadrature KVL solution and delivered load-power formula for a passive
    fixed-frequency resonant wireless power link (`ω = ω₀`, matched source `R_s = R_load > 0`)
    across arbitrary air-gap mutual reactance `X_m = ω₀ M(d)`. -/
theorem invented_passive_fixed_freq_wpt_kvl_and_power_law
    (V_s R_load X_m : F) (hR : (0 : F) < R_load) :
    let D := sq R_load + sq X_m
    let Itx_re := (R_load * V_s) / D
    let Itx_im := (0 : F)
    let Irx_re := (0 : F)
    let Irx_im := -((X_m * V_s) / D)
    m66_isPassiveFixedFreqKVL V_s R_load X_m Itx_re Itx_im Irx_re Irx_im ∧
    R_load * (sq Itx_im + sq Irx_re) = 0 ∧
    R_load * (sq Irx_re + sq Irx_im) = m66_passiveFixedFreqLoadPower V_s R_load X_m := by
  have hD_pos : (0 : F) < sq R_load + sq X_m :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (ne_of_gt hR)) (sq_nonneg X_m)
  have hD_ne : sq R_load + sq X_m ≠ 0 := ne_of_gt hD_pos
  refine ⟨?_, ?_, ?_⟩
  · unfold m66_isPassiveFixedFreqKVL
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply eq_of_mul_right_cancel hD_ne
      calc (R_load * ((R_load * V_s) / (sq R_load + sq X_m)) -
              X_m * (-((X_m * V_s) / (sq R_load + sq X_m)))) * (sq R_load + sq X_m)
        _ = (R_load * ((R_load * V_s) / (sq R_load + sq X_m))) * (sq R_load + sq X_m) +
              (X_m * ((X_m * V_s) / (sq R_load + sq X_m))) * (sq R_load + sq X_m) := by
            rw [mul_neg, sub_eq_add_neg, neg_neg, add_mul]
        _ = R_load * (R_load * V_s) + X_m * (X_m * V_s) := by
            rw [mul_assoc R_load _ (sq R_load + sq X_m),
                div_mul_cancel (R_load * V_s) hD_ne,
                mul_assoc X_m _ (sq R_load + sq X_m),
                div_mul_cancel (X_m * V_s) hD_ne]
        _ = V_s * (sq R_load + sq X_m) := by
            unfold sq
            rw [← mul_assoc R_load R_load V_s, ← mul_assoc X_m X_m V_s,
                ← add_mul, mul_comm _ V_s]
    · rw [mul_zero, mul_zero, add_zero]
    · rw [mul_zero, neg_zero, mul_zero, add_zero]
    · apply eq_of_mul_right_cancel hD_ne
      rw [zero_mul, add_mul, mul_neg, neg_mul,
          mul_assoc X_m _ (sq R_load + sq X_m), div_mul_cancel (R_load * V_s) hD_ne,
          mul_assoc R_load _ (sq R_load + sq X_m), div_mul_cancel (X_m * V_s) hD_ne,
          ← mul_assoc X_m R_load V_s, ← mul_assoc R_load X_m V_s, mul_comm X_m R_load,
          add_neg_cancel]
  · unfold sq
    rw [mul_zero, add_zero, mul_zero]
  · unfold m66_passiveFixedFreqLoadPower
    have hsq0 : sq (0 : F) = 0 := mul_zero 0
    rw [hsq0, zero_add, m66_sq_neg, m66_sq_div (X_m * V_s) (sq R_load + sq X_m) hD_ne,
        m66_sq_mul X_m V_s]
    have hsqD_ne : sq (sq R_load + sq X_m) ≠ 0 := by
      unfold sq
      exact mul_ne_zero hD_ne hD_ne
    apply (eq_div_iff_mul_eq hsqD_ne).mpr
    calc sq (sq R_load + sq X_m) * (R_load * ((sq X_m * sq V_s) / sq (sq R_load + sq X_m)))
      _ = R_load * (sq (sq R_load + sq X_m) * ((sq X_m * sq V_s) / sq (sq R_load + sq X_m))) := by
          rw [← mul_assoc, mul_comm (sq (sq R_load + sq X_m)) R_load, mul_assoc]
      _ = R_load * (sq X_m * sq V_s) := by rw [mul_div_cancel_left _ hsqD_ne]
      _ = R_load * sq V_s * sq X_m := by
          rw [mul_comm (sq X_m) (sq V_s), ← mul_assoc]

/-- **Flagship Theorem 66.2 (`invented_passive_fixed_freq_wpt_distance_detuning_collapse`)**:
    Passive Fixed-Frequency Wireless Power Distance-Detuning Collapse:
    `sq V_s / (4 * R_load) - P_passive(X_m) = (sq V_s * sq (sq R_load - sq X_m)) / (4 * R_load * sq (sq R_load + sq X_m)) ≥ 0`.
    Consequently, a fixed-frequency passive resonant WPT link achieves maximum matched power
    `sq V_s / (4 * R_load)` ONLY at the isolated critical air gap `sq X_m = sq R_load`, and strictly
    loses power at every closer (over-coupled) or farther (under-coupled) air gap `sq X_m ≠ sq R_load`! -/
theorem invented_passive_fixed_freq_wpt_distance_detuning_collapse
    (V_s R_load X_m : F) (hR : (0 : F) < R_load) :
    sq V_s / (4 * R_load) - m66_passiveFixedFreqLoadPower V_s R_load X_m =
      (sq V_s * sq (sq R_load - sq X_m)) / (4 * R_load * sq (sq R_load + sq X_m)) ∧
    (0 : F) ≤ sq V_s / (4 * R_load) - m66_passiveFixedFreqLoadPower V_s R_load X_m ∧
    (V_s ≠ 0 → sq X_m ≠ sq R_load →
      m66_passiveFixedFreqLoadPower V_s R_load X_m < sq V_s / (4 * R_load)) ∧
    (V_s ≠ 0 →
      (m66_passiveFixedFreqLoadPower V_s R_load X_m = sq V_s / (4 * R_load) ↔
        sq X_m = sq R_load)) := by
  unfold m66_passiveFixedFreqLoadPower
  have h4R_pos : (0 : F) < 4 * R_load := OrderedField.mul_pos four_pos hR
  have h4R_ne : 4 * R_load ≠ 0 := ne_of_gt h4R_pos
  have hD_pos : (0 : F) < sq R_load + sq X_m :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (ne_of_gt hR)) (sq_nonneg X_m)
  have hsqD_pos : (0 : F) < sq (sq R_load + sq X_m) := sq_pos_of_ne_zero (ne_of_gt hD_pos)
  have hsqD_ne : sq (sq R_load + sq X_m) ≠ 0 := ne_of_gt hsqD_pos
  have hden_pos : (0 : F) < 4 * R_load * sq (sq R_load + sq X_m) :=
    OrderedField.mul_pos h4R_pos hsqD_pos
  have hden_ne : 4 * R_load * sq (sq R_load + sq X_m) ≠ 0 := ne_of_gt hden_pos
  have h_id :
      sq V_s / (4 * R_load) - (R_load * sq V_s * sq X_m) / sq (sq R_load + sq X_m) =
        (sq V_s * sq (sq R_load - sq X_m)) / (4 * R_load * sq (sq R_load + sq X_m)) := by
    apply m66_sub_div_eq_div_of_mul_eq h4R_ne hsqD_ne hden_ne
    have h_core :
        sq V_s * sq (sq R_load + sq X_m) - (R_load * sq V_s * sq X_m) * (4 * R_load) =
          sq V_s * sq (sq R_load - sq X_m) := by
      have h_4rx : (R_load * sq V_s * sq X_m) * (4 * R_load) =
          sq V_s * (4 * (sq R_load * sq X_m)) := by
        calc (R_load * sq V_s * sq X_m) * (4 * R_load)
          _ = sq V_s * ((R_load * sq X_m) * (4 * R_load)) := by
              rw [mul_comm R_load (sq V_s), mul_assoc (sq V_s) R_load (sq X_m),
                  mul_assoc (sq V_s) (R_load * sq X_m) (4 * R_load)]
          _ = sq V_s * ((R_load * R_load) * (sq X_m * 4)) := by
              rw [mul_comm 4 R_load, mul_mul_mul_comm R_load (sq X_m) R_load 4]
          _ = sq V_s * (4 * (sq R_load * sq X_m)) := by
              unfold sq
              rw [← mul_assoc (R_load * R_load) (X_m * X_m) 4,
                  mul_comm ((R_load * R_load) * (X_m * X_m)) 4]
      rw [h_4rx, ← mul_sub (sq V_s), m66_sq_add_sub_four_mul (sq R_load) (sq X_m)]
    rw [h_core]
  refine ⟨h_id, ?_, ?_, ?_⟩
  · rw [h_id]
    exact m66_div_nonneg (mul_nonneg (sq_nonneg V_s) (sq_nonneg (sq R_load - sq X_m))) hden_pos
  · intro hVs hXm_ne
    apply lt_of_sub_pos
    rw [h_id]
    have hdiff_ne : sq R_load - sq X_m ≠ 0 := fun h0 =>
      hXm_ne (sub_eq_zero_iff.mp h0).symm
    exact div_pos
      (OrderedField.mul_pos (sq_pos_of_ne_zero hVs) (sq_pos_of_ne_zero hdiff_ne))
      hden_pos
  · intro hVs
    constructor
    · intro heq
      have hsub0 : sq V_s / (4 * R_load) -
          (R_load * sq V_s * sq X_m) / sq (sq R_load + sq X_m) = 0 := by
        rw [heq, sub_self]
      rw [h_id] at hsub0
      have hnum0 : sq V_s * sq (sq R_load - sq X_m) = 0 := by
        calc sq V_s * sq (sq R_load - sq X_m)
          _ = ((sq V_s * sq (sq R_load - sq X_m)) /
                (4 * R_load * sq (sq R_load + sq X_m))) *
                (4 * R_load * sq (sq R_load + sq X_m)) :=
              (div_mul_cancel _ hden_ne).symm
          _ = 0 := by rw [hsub0, zero_mul]
      have hsq_diff0 : sq (sq R_load - sq X_m) = 0 := by
        apply m66_eq_of_mul_left_cancel (ne_of_gt (sq_pos_of_ne_zero hVs))
        rw [hnum0, mul_zero]
      exact (sub_eq_zero_iff.mp (m66_eq_zero_of_sq_eq_zero hsq_diff0)).symm
    · intro hmatch
      apply Eq.symm
      apply sub_eq_zero_iff.mp
      rw [h_id, hmatch, sub_self]
      unfold sq
      rw [mul_zero, mul_zero, div_eq_mul_inv, zero_mul]

/-- **Flagship Theorem 66.3 (`invented_pt_symmetry_coupled_coil_operator_invariance`)**:
    Exact Parity-Time (`PT`) Symmetry Invariance of Gain-Loss Coupled Coils:
    Composing Parity `P` (`I_tx ↔ I_rx`, coil-index swap `1 ↔ 2`) with Time-Reversal `T`
    (`t → -t`, complex conjugation `j → -j` / `Im → -Im`, and gain-loss exchange `-R_0 ↔ +R_0`)
    maps the coupled gain-loss KVL residuals via exact involutive cross-duality, maps the KVL
    solution space identically onto itself, and commutes strictly (`(PT) H_eff = H_eff (PT)`)
    with the effective coupled-mode Hamiltonian `H_eff = -j Z`! -/
theorem invented_pt_symmetry_coupled_coil_operator_invariance
    (R_0 X_det X_m Itx_re Itx_im Irx_re Irx_im : F) :
    -- 1. Involutive PT state action: PT(PT(I_tx, I_rx)) = (I_tx, I_rx)
    ((Itx_re, -(-Itx_im), Irx_re, -(-Irx_im)) = (Itx_re, Itx_im, Irx_re, Irx_im)) ∧
    -- 2. Exact cross-duality of the 4 coupled gain-loss KVL residuals under PT: (I_tx, I_rx) ↦ (I_rx*, I_tx*)
    m66_gainLossTxRe R_0 X_det X_m Irx_re (-Irx_im) (-Itx_im) =
      -(m66_gainLossRxRe R_0 X_det X_m Itx_im Irx_re Irx_im) ∧
    m66_gainLossTxIm R_0 X_det X_m Irx_re (-Irx_im) Itx_re =
      m66_gainLossRxIm R_0 X_det X_m Itx_re Irx_re Irx_im ∧
    m66_gainLossRxRe R_0 X_det X_m (-Irx_im) Itx_re (-Itx_im) =
      -(m66_gainLossTxRe R_0 X_det X_m Itx_re Itx_im Irx_im) ∧
    m66_gainLossRxIm R_0 X_det X_m Irx_re Itx_re (-Itx_im) =
      m66_gainLossTxIm R_0 X_det X_m Itx_re Itx_im Irx_re ∧
    -- 3. Exact invariance of the coupled gain-loss KVL solution space under PT
    (m66_isPTCoupledKVL R_0 X_det X_m Itx_re Itx_im Irx_re Irx_im ↔
      m66_isPTCoupledKVL R_0 X_det X_m Irx_re (-Irx_im) Itx_re (-Itx_im)) ∧
    -- 4. Exact commutation of the effective Hamiltonian H_eff = -j Z with PT: H_eff(PT(I)) = PT(H_eff(I))
    m66_ptEffHam1Re R_0 X_det X_m Irx_re (-Irx_im) Itx_re =
      m66_ptEffHam2Re R_0 X_det X_m Itx_re Irx_re Irx_im ∧
    m66_ptEffHam1Im R_0 X_det X_m Irx_re (-Irx_im) (-Itx_im) =
      -(m66_ptEffHam2Im R_0 X_det X_m Itx_im Irx_re Irx_im) := by
  have hc1 :
      m66_gainLossTxRe R_0 X_det X_m Irx_re (-Irx_im) (-Itx_im) =
        -(m66_gainLossRxRe R_0 X_det X_m Itx_im Irx_re Irx_im) := by
    unfold m66_gainLossTxRe m66_gainLossRxRe
    rw [mul_neg, mul_neg, sub_eq_add_neg (-(R_0 * Irx_re)), neg_neg,
        sub_eq_add_neg (-(R_0 * Irx_re) + X_det * Irx_im), neg_neg,
        sub_eq_add_neg (-(X_m * Itx_im) + R_0 * Irx_re), neg_add, neg_add,
        neg_neg, neg_neg, add_comm (X_m * Itx_im) (-(R_0 * Irx_re)),
        add_assoc (-(R_0 * Irx_re)) (X_m * Itx_im) (X_det * Irx_im),
        add_comm (X_m * Itx_im) (X_det * Irx_im),
        ← add_assoc (-(R_0 * Irx_re)) (X_det * Irx_im) (X_m * Itx_im)]
  have hc2 :
      m66_gainLossTxIm R_0 X_det X_m Irx_re (-Irx_im) Itx_re =
        m66_gainLossRxIm R_0 X_det X_m Itx_re Irx_re Irx_im := by
    unfold m66_gainLossTxIm m66_gainLossRxIm
    rw [mul_neg, neg_neg, add_comm (R_0 * Irx_im) (X_det * Irx_re),
        add_comm (X_det * Irx_re + R_0 * Irx_im) (X_m * Itx_re),
        add_comm (X_det * Irx_re) (R_0 * Irx_im), ← add_assoc]
  have hc3 :
      m66_gainLossRxRe R_0 X_det X_m (-Irx_im) Itx_re (-Itx_im) =
        -(m66_gainLossTxRe R_0 X_det X_m Itx_re Itx_im Irx_im) := by
    unfold m66_gainLossRxRe m66_gainLossTxRe
    rw [mul_neg, mul_neg, neg_neg, sub_eq_add_neg (X_m * Irx_im + R_0 * Itx_re), neg_neg,
        sub_eq_add_neg (-(R_0 * Itx_re)), sub_eq_add_neg (-(R_0 * Itx_re) + -(X_det * Itx_im)),
        neg_add, neg_add, neg_neg, neg_neg, neg_neg,
        add_comm (X_m * Irx_im) (R_0 * Itx_re),
        add_assoc (R_0 * Itx_re) (X_m * Irx_im) (X_det * Itx_im),
        add_comm (X_m * Irx_im) (X_det * Itx_im),
        ← add_assoc (R_0 * Itx_re) (X_det * Itx_im) (X_m * Irx_im)]
  have hc4 :
      m66_gainLossRxIm R_0 X_det X_m Irx_re Itx_re (-Itx_im) =
        m66_gainLossTxIm R_0 X_det X_m Itx_re Itx_im Irx_re := by
    unfold m66_gainLossRxIm m66_gainLossTxIm
    rw [mul_neg, add_comm (X_m * Irx_re) (-(R_0 * Itx_im)),
        add_assoc (-(R_0 * Itx_im)) (X_m * Irx_re) (X_det * Itx_re),
        add_comm (X_m * Irx_re) (X_det * Itx_re),
        ← add_assoc (-(R_0 * Itx_im)) (X_det * Itx_re) (X_m * Irx_re)]
  refine ⟨?_, hc1, hc2, hc3, hc4, ?_, ?_, ?_⟩
  · rw [neg_neg, neg_neg]
  · unfold m66_isPTCoupledKVL m66_isGainLossCoupledKVL
    rw [hc1, hc2, hc3, hc4]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      rw [h1, h2, h3, h4, neg_zero]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · rintro ⟨h3, h4, h1, h2⟩
      exact ⟨eq_zero_of_neg_eq_zero h1, h2, eq_zero_of_neg_eq_zero h3, h4⟩
  · unfold m66_ptEffHam1Re m66_ptEffHam2Re
    rw [mul_neg, sub_eq_add_neg, neg_neg,
        add_comm (X_det * Irx_re + R_0 * Irx_im) (X_m * Itx_re), ← add_assoc]
  · unfold m66_ptEffHam1Im m66_ptEffHam2Im
    rw [mul_neg, mul_neg, sub_eq_add_neg (X_m * Itx_im),
        neg_add, neg_add, neg_neg,
        add_comm (-(X_m * Itx_im)) (R_0 * Irx_re),
        add_assoc (R_0 * Irx_re) (-(X_m * Itx_im)) (-(X_det * Irx_im)),
        add_comm (-(X_m * Itx_im)) (-(X_det * Irx_im)),
        ← add_assoc (R_0 * Irx_re) (-(X_det * Irx_im)) (-(X_m * Itx_im))]

/-- **Flagship Theorem 66.4 (`invented_pt_saturable_gain_automatic_balance_clamping`)**:
    Zero-Microcontroller Automatic Gain-Loss Clamping:
    Whenever a general coupled active-gain / passive-loss link oscillates at any non-zero
    split real frequency `X_det ≠ 0` with non-zero transmitter current (`sq Itx_re + sq Itx_im ≠ 0`),
    KVL secular balance automatically clamps the saturable negative resistance to exact `PT`
    symmetry (`R_gain = R_0`) and locks the split frequency to `sq X_det = sq X_m - sq R_0`! -/
theorem invented_pt_saturable_gain_automatic_balance_clamping
    {R_gain R_0 X_det X_m Itx_re Itx_im Irx_re Irx_im : F}
    (hkvl : m66_isGainLossCoupledKVL R_gain R_0 X_det X_m Itx_re Itx_im Irx_re Irx_im)
    (hXdet : X_det ≠ 0)
    (hItx : sq Itx_re + sq Itx_im ≠ 0) :
    R_gain = R_0 ∧ sq X_det = sq X_m - sq R_0 := by
  have ⟨h_re, h_im⟩ := m66_secularElimination hkvl
  have hB0 : X_det * (R_0 - R_gain) = 0 := by
    apply eq_of_mul_right_cancel hItx
    rw [h_im, zero_mul]
  have hdiff0 : R_0 - R_gain = 0 := by
    apply m66_eq_of_mul_left_cancel hXdet
    rw [hB0, mul_zero]
  have hRg : R_gain = R_0 := (sub_eq_zero_iff.mp hdiff0).symm
  have hA0 : sq X_m - R_gain * R_0 - sq X_det = 0 := by
    apply eq_of_mul_right_cancel hItx
    rw [h_re, zero_mul]
  rw [hRg] at hA0
  have hsq : sq X_m - sq R_0 = sq X_det := sub_eq_zero_iff.mp hA0
  exact ⟨hRg, hsq.symm⟩

/-- **Flagship Theorem 66.5 (`invented_pt_reflected_zpa_distance_invariant_input_resistance`)**:
    Zero-Phase-Angle (`ZPA`) Self-Tuning Reflected Input Resistance Law:
    Looking into the coupled transmitter resonator `Z_in(X_det) = j X_det + X_m² / (R_0 + j X_det)`:
    1. `Im(Z_in) = (X_det * (sq R_0 + sq X_det - sq X_m)) / (sq R_0 + sq X_det)`.
    2. On BOTH unbroken `PT` branches (`sq X_det = sq X_m - sq R_0`), the net input reactance
       vanishes identically (`Im(Z_in) = 0`, exact Zero-Phase-Angle switching condition!) while
       the reflected real input resistance locks identically to `Re(Z_in) = R_0` — completely
       independent of coil distance `X_m`! -/
theorem invented_pt_reflected_zpa_distance_invariant_input_resistance
    (R_0 X_det X_m : F) (hR0 : (0 : F) < R_0) :
    m66_reflectedZinIm R_0 X_det X_m =
      (X_det * (sq R_0 + sq X_det - sq X_m)) / (sq R_0 + sq X_det) ∧
    (sq X_det = sq X_m - sq R_0 →
      m66_reflectedZinIm R_0 X_det X_m = 0 ∧
      m66_reflectedZinRe R_0 X_det X_m = R_0) := by
  have hD_pos : (0 : F) < sq R_0 + sq X_det :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (ne_of_gt hR0)) (sq_nonneg X_det)
  have hD_ne : sq R_0 + sq X_det ≠ 0 := ne_of_gt hD_pos
  constructor
  · unfold m66_reflectedZinIm
    apply eq_of_mul_right_cancel hD_ne
    rw [sub_mul, div_mul_cancel _ hD_ne, div_mul_cancel _ hD_ne]
    calc X_det * (sq R_0 + sq X_det) - sq X_m * X_det
      _ = X_det * (sq R_0 + sq X_det) - X_det * sq X_m := by rw [mul_comm (sq X_m) X_det]
      _ = X_det * (sq R_0 + sq X_det - sq X_m) := (mul_sub _ _ _).symm
  · intro hbranch
    have hsum : sq R_0 + sq X_det = sq X_m := by
      rw [hbranch, add_comm (sq R_0), sub_add_cancel]
    have hXm2_ne : sq X_m ≠ 0 := by
      rw [← hsum]
      exact hD_ne
    constructor
    · unfold m66_reflectedZinIm
      rw [hsum]
      apply sub_eq_zero_iff.mpr
      apply Eq.symm
      rw [mul_comm (sq X_m) X_det]
      exact mul_div_cancel_right X_det hXm2_ne
    · unfold m66_reflectedZinRe
      rw [hsum, mul_comm (sq X_m) R_0]
      exact mul_div_cancel_right R_0 hXm2_ne

/-- **Flagship Theorem 66.6 (`invented_pt_symmetric_unbroken_current_magnitude_lock`)**:
    Unbroken `PT`-Symmetric Regime (`R_0 ≤ X_m`, `sq delta_X = sq X_m - sq R_0`):
    1. **Dual-Branch Constructive Eigenmodes**: BOTH upper (`X_det = +delta_X`) and lower
       (`X_det = -delta_X`) self-tuned real frequency branches satisfy exact 2-coil quadrature KVL
       with `sq Irx_re + sq Irx_im = sq (V_sat / R_0)` (`= sq Itx_re + sq Itx_im`).
    2. **Universal Phase-Free Current-Magnitude Locking**: Every solution of `m66_isPTCoupledKVL`
       at any real frequency satisfies `sq Irx_re + sq Irx_im = sq Itx_re + sq Itx_im`! -/
theorem invented_pt_symmetric_unbroken_current_magnitude_lock
    (R_0 X_m delta_X V_sat : F)
    (hR0 : (0 : F) < R_0) (hXm : (0 : F) < X_m)
    (h_unbroken : sq delta_X = sq X_m - sq R_0) :
    let Itx_amp := V_sat / R_0
    -- Upper branch X_det = +delta_X
    (m66_isPTCoupledKVL R_0 delta_X X_m
        Itx_amp 0 (-((delta_X * Itx_amp) / X_m)) (-((R_0 * Itx_amp) / X_m)) ∧
      sq (-((delta_X * Itx_amp) / X_m)) + sq (-((R_0 * Itx_amp) / X_m)) = sq Itx_amp) ∧
    -- Lower branch X_det = -delta_X
    (m66_isPTCoupledKVL R_0 (-delta_X) X_m
        Itx_amp 0 (-(((-delta_X) * Itx_amp) / X_m)) (-((R_0 * Itx_amp) / X_m)) ∧
      sq (-(((-delta_X) * Itx_amp) / X_m)) + sq (-((R_0 * Itx_amp) / X_m)) = sq Itx_amp) ∧
    -- Arbitrary reference phase universality
    (∀ X_det Itx_re Itx_im Irx_re Irx_im : F,
      m66_isPTCoupledKVL R_0 X_det X_m Itx_re Itx_im Irx_re Irx_im →
      sq Irx_re + sq Irx_im = sq Itx_re + sq Itx_im) := by
  have hR0_ne : R_0 ≠ 0 := ne_of_gt hR0
  have hXm_ne : X_m ≠ 0 := ne_of_gt hXm
  have h_branch : ∀ xdet : F, sq xdet = sq X_m - sq R_0 →
      m66_isPTCoupledKVL R_0 xdet X_m
        (V_sat / R_0) 0 (-((xdet * (V_sat / R_0)) / X_m)) (-((R_0 * (V_sat / R_0)) / X_m)) ∧
      sq (-((xdet * (V_sat / R_0)) / X_m)) + sq (-((R_0 * (V_sat / R_0)) / X_m)) =
        sq (V_sat / R_0) := by
    intro xdet hxdet
    have hxsum : sq xdet + sq R_0 = sq X_m := by
      rw [hxdet, sub_add_cancel]
    have h_kvl : m66_isPTCoupledKVL R_0 xdet X_m
        (V_sat / R_0) 0 (-((xdet * (V_sat / R_0)) / X_m)) (-((R_0 * (V_sat / R_0)) / X_m)) := by
      unfold m66_isPTCoupledKVL m66_isGainLossCoupledKVL
      unfold m66_gainLossTxRe m66_gainLossTxIm m66_gainLossRxRe m66_gainLossRxIm
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [mul_zero, sub_zero, mul_neg, mul_div_cancel_left _ hXm_ne,
            sub_eq_add_neg, neg_neg, neg_add_cancel]
      · rw [mul_zero, neg_zero, zero_add, mul_neg, mul_div_cancel_left _ hXm_ne, add_neg_cancel]
      · rw [mul_zero, neg_zero, zero_add]
        apply eq_of_mul_right_cancel hXm_ne
        rw [zero_mul, sub_mul, mul_neg, mul_neg, neg_mul, neg_mul,
            mul_assoc R_0 _ X_m, div_mul_cancel _ hXm_ne,
            mul_assoc xdet _ X_m, div_mul_cancel _ hXm_ne,
            ← mul_assoc R_0 xdet (V_sat / R_0), ← mul_assoc xdet R_0 (V_sat / R_0),
            mul_comm R_0 xdet, sub_eq_add_neg, neg_neg, neg_add_cancel]
      · apply eq_of_mul_right_cancel hXm_ne
        rw [zero_mul, add_mul, add_mul, mul_neg, mul_neg, neg_mul, neg_mul,
            mul_assoc R_0 _ X_m, div_mul_cancel _ hXm_ne,
            mul_assoc xdet _ X_m, div_mul_cancel _ hXm_ne]
        calc (X_m * (V_sat / R_0)) * X_m + -(R_0 * (R_0 * (V_sat / R_0))) +
              -(xdet * (xdet * (V_sat / R_0)))
          _ = sq X_m * (V_sat / R_0) - (sq xdet + sq R_0) * (V_sat / R_0) := by
              unfold sq
              rw [mul_comm (X_m * (V_sat / R_0)) X_m, ← mul_assoc X_m X_m (V_sat / R_0),
                  ← mul_assoc R_0 R_0 (V_sat / R_0), ← mul_assoc xdet xdet (V_sat / R_0),
                  add_assoc, ← neg_add, add_comm ((R_0 * R_0) * (V_sat / R_0)),
                  ← add_mul, ← sub_eq_add_neg]
          _ = 0 := by rw [hxsum, sub_self]
    refine ⟨h_kvl, ?_⟩
    have ⟨h_act, _, _⟩ := m66_ptTellegenActiveReactive h_kvl
    have hsq_lock :
        sq (-((xdet * (V_sat / R_0)) / X_m)) + sq (-((R_0 * (V_sat / R_0)) / X_m)) =
          sq (V_sat / R_0) + sq (0 : F) :=
      m66_eq_of_mul_left_cancel hR0_ne h_act
    have hsq0 : sq (0 : F) = 0 := mul_zero 0
    rw [hsq0, add_zero] at hsq_lock
    exact hsq_lock
  refine ⟨h_branch delta_X h_unbroken, ?_, ?_⟩
  · apply h_branch (-delta_X)
    rw [m66_sq_neg]
    exact h_unbroken
  · intro X_det Itx_re Itx_im Irx_re Irx_im hkvl
    have ⟨h_act, _, _⟩ := m66_ptTellegenActiveReactive hkvl
    exact m66_eq_of_mul_left_cancel hR0_ne h_act

/-- **Flagship Theorem 66.7 (`invented_pt_symmetric_wireless_power_distance_invariant_transfer`)**:
    100% Distance-Invariant Wireless Power & Efficiency Across the Entire Unbroken `PT` Zone:
    On BOTH self-tuned real frequency branches `X_det = ± delta_X` across ANY two coil distances
    `X_m1, X_m2 > 0` in the unbroken `PT` regime (`sq delta_X1 = sq X_m1 - sq R_0`,
    `sq delta_X2 = sq X_m2 - sq R_0`), time-averaged receiver load power locks identically to
    `P_load = (R_load * sq V_sat) / (2 * sq R_0)` and link efficiency (for matched active driver
    dissipation `R_tx_loss = R_0`, input power `P_in = R_0 * |I_tx|²`) locks identically to
    `η_PT = R_load / (2 * R_0)` — with **zero** distance dependence (`P_load(X_m1) = P_load(X_m2)`
    and `η_PT(X_m1) = η_PT(X_m2)`) and zero tuning loops! -/
theorem invented_pt_symmetric_wireless_power_distance_invariant_transfer
    (R_0 R_load V_sat X_m1 delta_X1 X_m2 delta_X2 : F)
    (hR0 : (0 : F) < R_0) (hXm1 : (0 : F) < X_m1) (hXm2 : (0 : F) < X_m2)
    (hVsat : V_sat ≠ 0)
    (h_unbroken1 : sq delta_X1 = sq X_m1 - sq R_0)
    (h_unbroken2 : sq delta_X2 = sq X_m2 - sq R_0) :
    let Itx_amp := V_sat / R_0
    let Irx1_sq := sq (-((delta_X1 * Itx_amp) / X_m1)) + sq (-((R_0 * Itx_amp) / X_m1))
    let Irx2_sq := sq (-((delta_X2 * Itx_amp) / X_m2)) + sq (-((R_0 * Itx_amp) / X_m2))
    let P_load1 := (R_load * Irx1_sq) / 2
    let P_load2 := (R_load * Irx2_sq) / 2
    let P_in1 := R_0 * sq Itx_amp
    let P_in2 := R_0 * sq Itx_amp
    P_load1 = (R_load * sq V_sat) / (2 * sq R_0) ∧
    P_load2 = (R_load * sq V_sat) / (2 * sq R_0) ∧
    P_load1 = P_load2 ∧
    P_load1 / P_in1 = R_load / (2 * R_0) ∧
    P_load1 / P_in1 = P_load2 / P_in2 := by
  have hR0_ne : R_0 ≠ 0 := ne_of_gt hR0
  have hsqR0_ne : sq R_0 ≠ 0 := ne_of_gt (sq_pos_of_ne_zero hR0_ne)
  have h2sqR0_ne : 2 * sq R_0 ≠ 0 := mul_ne_zero two_ne_zero hsqR0_ne
  have h2R0_ne : 2 * R_0 ≠ 0 := mul_ne_zero two_ne_zero hR0_ne
  have ⟨⟨_, hlock1⟩, _, _⟩ :=
    invented_pt_symmetric_unbroken_current_magnitude_lock R_0 X_m1 delta_X1 V_sat hR0 hXm1 h_unbroken1
  have ⟨⟨_, hlock2⟩, _, _⟩ :=
    invented_pt_symmetric_unbroken_current_magnitude_lock R_0 X_m2 delta_X2 V_sat hR0 hXm2 h_unbroken2
  have h_p_formula :
      (R_load * sq (V_sat / R_0)) / 2 = (R_load * sq V_sat) / (2 * sq R_0) := by
    rw [m66_sq_div V_sat R_0 hR0_ne]
    apply m66_div_eq_div_of_mul_eq two_ne_zero h2sqR0_ne
    calc (R_load * (sq V_sat / sq R_0)) * (2 * sq R_0)
      _ = (R_load * ((sq V_sat / sq R_0) * sq R_0)) * 2 := by
          rw [mul_comm 2 (sq R_0), ← mul_assoc (R_load * (sq V_sat / sq R_0)) (sq R_0) 2,
              mul_assoc R_load (sq V_sat / sq R_0) (sq R_0)]
      _ = (R_load * sq V_sat) * 2 := by rw [div_mul_cancel (sq V_sat) hsqR0_ne]
  have hp1 : (R_load * (sq (-((delta_X1 * (V_sat / R_0)) / X_m1)) +
      sq (-((R_0 * (V_sat / R_0)) / X_m1)))) / 2 = (R_load * sq V_sat) / (2 * sq R_0) := by
    rw [hlock1]
    exact h_p_formula
  have hp2 : (R_load * (sq (-((delta_X2 * (V_sat / R_0)) / X_m2)) +
      sq (-((R_0 * (V_sat / R_0)) / X_m2)))) / 2 = (R_load * sq V_sat) / (2 * sq R_0) := by
    rw [hlock2]
    exact h_p_formula
  have hItx_ne : V_sat / R_0 ≠ 0 := by
    rw [div_eq_mul_inv]
    exact mul_ne_zero hVsat (ne_of_gt (inv_pos hR0))
  have hPin_ne : R_0 * sq (V_sat / R_0) ≠ 0 :=
    mul_ne_zero hR0_ne (ne_of_gt (sq_pos_of_ne_zero hItx_ne))
  have heta1 : ((R_load * (sq (-((delta_X1 * (V_sat / R_0)) / X_m1)) +
      sq (-((R_0 * (V_sat / R_0)) / X_m1)))) / 2) / (R_0 * sq (V_sat / R_0)) =
      R_load / (2 * R_0) := by
    rw [hlock1]
    apply m66_div_eq_div_of_mul_eq hPin_ne h2R0_ne
    calc ((R_load * sq (V_sat / R_0)) / 2) * (2 * R_0)
      _ = (((R_load * sq (V_sat / R_0)) / 2) * 2) * R_0 :=
          (mul_assoc _ 2 R_0).symm
      _ = (R_load * sq (V_sat / R_0)) * R_0 := by rw [div_mul_cancel _ two_ne_zero]
      _ = R_load * (R_0 * sq (V_sat / R_0)) := by
          rw [mul_assoc R_load (sq (V_sat / R_0)) R_0, mul_comm (sq (V_sat / R_0)) R_0]
  refine ⟨hp1, hp2, hp1.trans hp2.symm, heta1, ?_⟩
  rw [hp1, hp2]

/-- **Flagship Theorem 66.8 (`invented_generalized_asymmetric_pt_distance_invariant_efficiency`)**:
    Asymmetric `Tx`/`Rx` Coil-Loss Generalization (`R_tx_coil ≠ R_rx_coil`):
    In realistic links with unequal intrinsic coil resistances (`0 ≤ R_tx_coil`, `0 ≤ R_rx_coil`,
    `0 < R_load`), total receiver loop damping is `R_0 = R_rx_coil + R_load > 0` and the saturable
    switch-mode active inverter supplies negative resistance `R_amp = R_tx_coil + R_0` so net `Tx`
    gain balances total `Rx` damping (`R_amp - R_tx_coil = R_0`):
    1. Exact 3-way AC power conservation `P_amp = P_tx_coil + P_rx_coil + P_load` holds on every
       unbroken `PT` eigenmode (`|I_rx|² = |I_tx|² > 0`).
    2. Link efficiency `P_load / P_amp = R_load / (R_tx_coil + R_rx_coil + R_load)` is strictly
       constant across all unbroken air-gap couplings `X_m`, reduces to `R_load / (2 * R_0)` when
       `R_tx_coil = R_0`, shatters the `50%` linear-amplifier limit (`1 / 2 < η_asym`) whenever
       `R_tx_coil + R_rx_coil < R_load`, and approaches `100%` (`1 - ε < η_asym ≤ 1`) as
       `R_load ≫ R_tx_coil + R_rx_coil`! -/
theorem invented_generalized_asymmetric_pt_distance_invariant_efficiency
    (R_tx_coil R_rx_coil R_load X_m delta_X Itx_re Itx_im Irx_re Irx_im : F)
    (hRtx : (0 : F) ≤ R_tx_coil) (hRrx : (0 : F) ≤ R_rx_coil) (hRload : (0 : F) < R_load)
    (hItx_pos : (0 : F) < sq Itx_re + sq Itx_im)
    (h_unbroken : sq delta_X = sq X_m - sq (R_rx_coil + R_load))
    (hkvl : m66_isPTCoupledKVL (R_rx_coil + R_load) delta_X X_m Itx_re Itx_im Irx_re Irx_im) :
    let R_0 := R_rx_coil + R_load
    let R_amp := R_tx_coil + R_0
    let Itx_sq := sq Itx_re + sq Itx_im
    let Irx_sq := sq Irx_re + sq Irx_im
    let P_amp := (R_amp * Itx_sq) / 2
    let P_tx_coil := (R_tx_coil * Itx_sq) / 2
    let P_rx_coil := (R_rx_coil * Irx_sq) / 2
    let P_load := (R_load * Irx_sq) / 2
    let eta_asym := R_load / (R_tx_coil + R_rx_coil + R_load)
    -- 1. Net Tx loop gain balances total Rx loop damping
    (R_amp - R_tx_coil = R_0 ∧ sq delta_X + sq R_0 = sq X_m) ∧
    -- 2. Exact AC power conservation across active inverter, Tx coil, Rx coil, and load
    P_amp = P_tx_coil + P_rx_coil + P_load ∧
    -- 3. Distance-invariant link efficiency formula & exact coil-loss shortfall from 100%
    (P_load / P_amp = eta_asym ∧
      1 - eta_asym = (R_tx_coil + R_rx_coil) / (R_tx_coil + R_rx_coil + R_load)) ∧
    -- 4. Unification with symmetric linear-PA limit (R_tx_coil = R_0 => R_load / (2 * R_0))
    (R_tx_coil = R_0 → eta_asym = R_load / (2 * R_0)) ∧
    -- 5. Shattering the 50% efficiency ceiling & asymptotic approach to 100% (η → 1)
    ((R_tx_coil + R_rx_coil < R_load → (1 : F) / 2 < eta_asym) ∧
      eta_asym ≤ 1 ∧
      ∀ eps : F, (0 : F) < eps →
        R_tx_coil + R_rx_coil < eps * (R_tx_coil + R_rx_coil + R_load) →
        1 - eps < eta_asym) := by
  have hR0_pos : (0 : F) < R_rx_coil + R_load := add_pos_of_nonneg_of_pos hRrx hRload
  have hR0_ne : R_rx_coil + R_load ≠ 0 := ne_of_gt hR0_pos
  have hRtot_eq : R_tx_coil + (R_rx_coil + R_load) = R_tx_coil + R_rx_coil + R_load :=
    (add_assoc R_tx_coil R_rx_coil R_load).symm
  have hRtot_pos : (0 : F) < R_tx_coil + R_rx_coil + R_load := by
    rw [← hRtot_eq]
    exact add_pos_of_nonneg_of_pos hRtx hR0_pos
  have hRtot_ne : R_tx_coil + R_rx_coil + R_load ≠ 0 := ne_of_gt hRtot_pos
  have ⟨h_act, _, _⟩ := m66_ptTellegenActiveReactive hkvl
  have h_lock : sq Irx_re + sq Irx_im = sq Itx_re + sq Itx_im :=
    m66_eq_of_mul_left_cancel hR0_ne h_act
  have hPamp_pos2 : (0 : F) < ((R_tx_coil + R_rx_coil + R_load) * (sq Itx_re + sq Itx_im)) / 2 :=
    div_pos (OrderedField.mul_pos hRtot_pos hItx_pos) two_pos
  have hPamp_ne2 : ((R_tx_coil + R_rx_coil + R_load) * (sq Itx_re + sq Itx_im)) / 2 ≠ 0 :=
    ne_of_gt hPamp_pos2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · rw [add_comm R_tx_coil, add_sub_cancel]
    · rw [h_unbroken, sub_add_cancel]
  · dsimp only
    rw [h_lock, hRtot_eq]
    apply eq_of_mul_right_cancel two_ne_zero
    calc (((R_tx_coil + R_rx_coil + R_load) * (sq Itx_re + sq Itx_im)) / 2) * 2
      _ = (R_tx_coil + R_rx_coil + R_load) * (sq Itx_re + sq Itx_im) :=
          div_mul_cancel _ two_ne_zero
      _ = R_tx_coil * (sq Itx_re + sq Itx_im) + R_rx_coil * (sq Itx_re + sq Itx_im) +
            R_load * (sq Itx_re + sq Itx_im) := by
          rw [add_mul (R_tx_coil + R_rx_coil) R_load, add_mul R_tx_coil R_rx_coil]
      _ = (((R_tx_coil * (sq Itx_re + sq Itx_im)) / 2) * 2 +
            ((R_rx_coil * (sq Itx_re + sq Itx_im)) / 2) * 2) +
            ((R_load * (sq Itx_re + sq Itx_im)) / 2) * 2 := by
          rw [div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero,
              div_mul_cancel _ two_ne_zero]
      _ = ((R_tx_coil * (sq Itx_re + sq Itx_im)) / 2 +
            (R_rx_coil * (sq Itx_re + sq Itx_im)) / 2 +
            (R_load * (sq Itx_re + sq Itx_im)) / 2) * 2 := by
          rw [← add_mul, ← add_mul]
  · constructor
    · dsimp only
      rw [h_lock, hRtot_eq]
      apply m66_div_eq_div_of_mul_eq hPamp_ne2 hRtot_ne
      calc ((R_load * (sq Itx_re + sq Itx_im)) / 2) * (R_tx_coil + R_rx_coil + R_load)
        _ = (R_load * (R_tx_coil + R_rx_coil + R_load)) * ((sq Itx_re + sq Itx_im) / 2) := by
            rw [div_eq_mul_inv, div_eq_mul_inv,
                mul_assoc R_load (sq Itx_re + sq Itx_im) (inv 2),
                mul_assoc R_load ((sq Itx_re + sq Itx_im) * inv 2) (R_tx_coil + R_rx_coil + R_load),
                mul_comm ((sq Itx_re + sq Itx_im) * inv 2) (R_tx_coil + R_rx_coil + R_load),
                ← mul_assoc R_load (R_tx_coil + R_rx_coil + R_load)]
        _ = R_load * (((R_tx_coil + R_rx_coil + R_load) * (sq Itx_re + sq Itx_im)) / 2) := by
            rw [div_eq_mul_inv, div_eq_mul_inv,
                mul_assoc R_load (R_tx_coil + R_rx_coil + R_load),
                mul_assoc (R_tx_coil + R_rx_coil + R_load) (sq Itx_re + sq Itx_im) (inv 2)]
    · apply eq_of_mul_right_cancel hRtot_ne
      rw [sub_mul, one_mul, div_mul_cancel _ hRtot_ne, div_mul_cancel _ hRtot_ne, add_sub_cancel]
  · intro hsym
    rw [← hRtot_eq, hsym, ← m66_two_mul (R_rx_coil + R_load)]
  · refine ⟨?_, ?_, ?_⟩
    · intro hcoil_lt
      apply m66_lt_div_of_mul_lt hRtot_pos
      have h1 : (R_tx_coil + R_rx_coil) + R_load < R_load + R_load := by
        rw [add_comm (R_tx_coil + R_rx_coil) R_load]
        exact OrderedField.add_lt_add_left hcoil_lt R_load
      have h2 : ((1 : F) / 2) * (R_tx_coil + R_rx_coil + R_load) <
          ((1 : F) / 2) * (2 * R_load) := by
        rw [m66_two_mul R_load]
        exact mul_lt_mul_of_pos_left h1 (div_pos OrderedField.zero_lt_one two_pos)
      have h3 : ((1 : F) / 2) * (2 * R_load) = R_load := by
        rw [← mul_assoc, div_mul_cancel 1 two_ne_zero, one_mul]
      rw [h3] at h2
      exact h2
    · apply hyst_sub_nonneg_iff.mp
      have h1_sub :
          1 - R_load / (R_tx_coil + R_rx_coil + R_load) =
            (R_tx_coil + R_rx_coil) / (R_tx_coil + R_rx_coil + R_load) := by
        apply eq_of_mul_right_cancel hRtot_ne
        rw [sub_mul, one_mul, div_mul_cancel _ hRtot_ne, div_mul_cancel _ hRtot_ne, add_sub_cancel]
      rw [h1_sub]
      exact m66_div_nonneg (add_nonneg hRtx hRrx) hRtot_pos
    · intro eps _ hbound
      apply m66_lt_div_of_mul_lt hRtot_pos
      have h_ineq :
          (R_tx_coil + R_rx_coil + R_load) - eps * (R_tx_coil + R_rx_coil + R_load) < R_load := by
        have hneg : -(eps * (R_tx_coil + R_rx_coil + R_load)) < -(R_tx_coil + R_rx_coil) := by
          have hd : (0 : F) < eps * (R_tx_coil + R_rx_coil + R_load) - (R_tx_coil + R_rx_coil) :=
            sub_pos_of_lt hbound
          apply lt_of_sub_pos
          rw [sub_eq_add_neg (-(R_tx_coil + R_rx_coil)), neg_neg, add_comm, ← sub_eq_add_neg]
          exact hd
        have hstep1 := OrderedField.add_lt_add_left hneg (R_tx_coil + R_rx_coil + R_load)
        rw [← sub_eq_add_neg] at hstep1
        have hrhs : (R_tx_coil + R_rx_coil + R_load) + (-(R_tx_coil + R_rx_coil)) = R_load := by
          rw [← sub_eq_add_neg, add_comm (R_tx_coil + R_rx_coil) R_load, add_sub_cancel]
        rw [hrhs] at hstep1
        exact hstep1
      rw [sub_mul, one_mul]
      exact h_ineq

/-- **Flagship Theorem 66.9 (`invented_pt_exceptional_point_bifurcation_and_broken_phase_decay`)**:
    Exceptional-Point (`EP`) Bifurcation (`X_m = R_0`) & Broken-`PT` Weak-Coupling Regime (`0 < X_m < R_0`):
    1. **Exceptional-Point Coalescence (`X_m = R_0`)**: `sq delta_X = sq X_m - sq R_0 = 0` forces
       `delta_X = -delta_X = 0` (exact eigenmode coalescence at `ω = ω₀`), where `I_rx = -j I_tx`
       locks into exact `90°` phase quadrature (`Itx_re * Irx_re + Itx_im * Irx_im = 0`) with
       `sq Irx_re + sq Irx_im = sq Itx_re + sq Itx_im`.
    2. **Broken-`PT` Weak-Coupling Regime (`0 < X_m < R_0`)**: For every non-trivial real-frequency
       oscillation (`sq Itx_re + sq Itx_im > 0`), `X_det = 0` is the **unique** real oscillation
       frequency (with unsaturated gain `R_gain = sq X_m / R_0 < R_0`), the current transfer ratio
       decays to `(sq Irx_re + sq Irx_im) / (sq Itx_re + sq Itx_im) = sq (X_m / R_0) < 1`, AND
       it **strictly beats** the passive unmatched fixed-frequency link both in normalized receiver
       current/power (`sq (X_m / R_0) - (sq R_0 * sq X_m) / sq (sq R_0 + sq X_m) > 0`) and in link
       efficiency for every low-loss active `Tx` coil `0 ≤ R_tx_coil < R_0`! -/
theorem invented_pt_exceptional_point_bifurcation_and_broken_phase_decay
    (R_0 R_load R_tx_coil X_m delta_X : F)
    (hR0 : (0 : F) < R_0) (hRload : (0 : F) < R_load) :
    -- Part A: Exceptional Point (X_m = R_0) eigenmode coalescence & 90-degree quadrature lock
    (X_m = R_0 → sq delta_X = sq X_m - sq R_0 →
      delta_X = 0 ∧ -delta_X = delta_X ∧
      ∀ Itx_re Itx_im Irx_re Irx_im : F,
        m66_isPTCoupledKVL R_0 0 R_0 Itx_re Itx_im Irx_re Irx_im →
        Irx_re = Itx_im ∧ Irx_im = -Itx_re ∧
        Itx_re * Irx_re + Itx_im * Irx_im = 0 ∧
        sq Irx_re + sq Irx_im = sq Itx_re + sq Itx_im) ∧
    -- Part B: Broken-PT weak-coupling regime (0 < X_m < R_0)
    ((0 : F) < X_m → X_m < R_0 →
      -- B1: X_det = 0 is the UNIQUE real oscillation frequency and R_gain = sq X_m / R_0 < R_0
      (∀ R_gain X_det Itx_re Itx_im Irx_re Irx_im : F,
        (0 : F) < sq Itx_re + sq Itx_im →
        m66_isGainLossCoupledKVL R_gain R_0 X_det X_m Itx_re Itx_im Irx_re Irx_im →
        X_det = 0 ∧ R_gain = sq X_m / R_0 ∧ R_gain < R_0 ∧
        (sq Irx_re + sq Irx_im) / (sq Itx_re + sq Itx_im) = sq (X_m / R_0)) ∧
      -- B2: Strict broken-PT decay sq (X_m / R_0) < 1
      sq (X_m / R_0) < 1 ∧
      -- B3: Strictly beats passive unmatched WPT in normalized receiver current/power
      (sq (X_m / R_0) - (sq R_0 * sq X_m) / sq (sq R_0 + sq X_m) =
        (sq (sq X_m) * (2 * sq R_0 + sq X_m)) / (sq R_0 * sq (sq R_0 + sq X_m)) ∧
        (sq R_0 * sq X_m) / sq (sq R_0 + sq X_m) < sq (X_m / R_0)) ∧
      -- B4: Strictly beats passive matched-source WPT efficiency whenever 0 ≤ R_tx_coil < R_0
      ((0 : F) ≤ R_tx_coil → R_tx_coil < R_0 →
        (R_load * sq X_m) / (R_0 * (sq R_0 + sq X_m)) <
          (R_load * sq X_m) / (R_0 * (R_0 * R_tx_coil + sq X_m)))) := by
  have hR0_ne : R_0 ≠ 0 := ne_of_gt hR0
  constructor
  · intro hEP hsq
    rw [hEP, sub_self] at hsq
    have hd0 : delta_X = 0 := m66_eq_zero_of_sq_eq_zero hsq
    refine ⟨hd0, by rw [hd0, neg_zero], ?_⟩
    intro Itx_re Itx_im Irx_re Irx_im hkvl
    rcases hkvl with ⟨_, _, hrx_re, hrx_im⟩
    unfold m66_gainLossRxRe at hrx_re
    unfold m66_gainLossRxIm at hrx_im
    rw [zero_mul, sub_zero] at hrx_re
    rw [zero_mul, add_zero] at hrx_im
    have hirx_re : Irx_re = Itx_im := by
      apply m66_eq_of_mul_left_cancel hR0_ne
      apply sub_eq_zero_iff.mp
      rw [sub_eq_add_neg, add_comm]
      exact hrx_re
    have hirx_im : Irx_im = -Itx_re := by
      apply m66_eq_of_mul_left_cancel hR0_ne
      rw [mul_neg]
      exact eq_neg_of_add_eq_zero hrx_im
    refine ⟨hirx_re, hirx_im, ?_, ?_⟩
    · rw [hirx_re, hirx_im, mul_neg, mul_comm Itx_im Itx_re, add_neg_cancel]
    · rw [hirx_re, hirx_im, m66_sq_neg, add_comm]
  · intro hXm_pos hXm_lt
    have hXm_ne : X_m ≠ 0 := ne_of_gt hXm_pos
    have hsq_lt : sq X_m < sq R_0 := m66_sq_lt_sq_of_pos hXm_pos hXm_lt
    have hsqR0_pos : (0 : F) < sq R_0 := sq_pos_of_ne_zero hR0_ne
    have hsqR0_ne : sq R_0 ≠ 0 := ne_of_gt hsqR0_pos
    have hsqXm_pos : (0 : F) < sq X_m := sq_pos_of_ne_zero hXm_ne
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro R_gain X_det Itx_re Itx_im Irx_re Irx_im hItx_pos hkvl
      have hItx_ne : sq Itx_re + sq Itx_im ≠ 0 := ne_of_gt hItx_pos
      have ⟨h_re, h_im⟩ := m66_secularElimination hkvl
      have hA0 : sq X_m - R_gain * R_0 - sq X_det = 0 := by
        apply eq_of_mul_right_cancel hItx_ne
        rw [h_re, zero_mul]
      have hRgR0 : R_gain * R_0 = sq X_m - sq X_det := by
        have h1 : sq X_m - R_gain * R_0 = sq X_det := sub_eq_zero_iff.mp hA0
        calc R_gain * R_0
          _ = sq X_m - (sq X_m - R_gain * R_0) := by
              rw [sub_eq_add_neg (sq X_m) (sq X_m - R_gain * R_0), neg_sub,
                  add_comm (sq X_m), sub_add_cancel]
          _ = sq X_m - sq X_det := by rw [h1]
      have hRgR0_lt : R_gain * R_0 < sq R_0 := by
        have hle : sq X_m - sq X_det ≤ sq X_m := by
          apply hyst_sub_nonneg_iff.mp
          rw [sub_eq_add_neg (sq X_m) (sq X_m - sq X_det), neg_sub,
              add_comm (sq X_m), sub_add_cancel]
          exact sq_nonneg X_det
        rw [hRgR0]
        cases (le_iff_lt_or_eq (sq X_m - sq X_det) (sq X_m)).mp hle with
        | inl h1 => exact OrderedField.lt_trans h1 hsq_lt
        | inr h2 =>
          rw [h2]
          exact hsq_lt
      have hRg_ne_R0 : R_0 - R_gain ≠ 0 := by
        intro h0
        have heq : R_0 = R_gain := sub_eq_zero_iff.mp h0
        rw [← heq] at hRgR0_lt
        exact OrderedField.lt_irrefl (sq R_0) hRgR0_lt
      have hB0 : X_det * (R_0 - R_gain) = 0 := by
        apply eq_of_mul_right_cancel hItx_ne
        rw [h_im, zero_mul]
      have hXdet0 : X_det = 0 := by
        apply eq_of_mul_right_cancel hRg_ne_R0
        rw [hB0, zero_mul]
      have hRg_lt : R_gain < R_0 := by
        have hm := mul_lt_mul_of_pos_right hRgR0_lt (inv_pos hR0)
        unfold sq at hm
        rw [mul_assoc R_gain R_0 (inv R_0), mul_assoc R_0 R_0 (inv R_0),
            mul_inv_cancel hR0_ne, mul_one, mul_one] at hm
        exact hm
      rw [hXdet0] at hRgR0
      have hsq0 : sq (0 : F) = 0 := mul_zero 0
      rw [hsq0, sub_zero] at hRgR0
      have hRg_eq : R_gain = sq X_m / R_0 := by
        apply (eq_div_iff_mul_eq hR0_ne).mpr
        rw [mul_comm]
        exact hRgR0
      rcases hkvl with ⟨_, _, hrx_re, hrx_im⟩
      unfold m66_gainLossRxRe at hrx_re
      unfold m66_gainLossRxIm at hrx_im
      rw [hXdet0, zero_mul, sub_zero] at hrx_re
      rw [hXdet0, zero_mul, add_zero] at hrx_im
      have hr1 : R_0 * Irx_re = X_m * Itx_im := by
        apply sub_eq_zero_iff.mp
        rw [sub_eq_add_neg, add_comm]
        exact hrx_re
      have hr2 : R_0 * Irx_im = -(X_m * Itx_re) := eq_neg_of_add_eq_zero hrx_im
      have h_ratio : (sq Irx_re + sq Irx_im) / (sq Itx_re + sq Itx_im) = sq (X_m / R_0) := by
        rw [m66_sq_div X_m R_0 hR0_ne]
        apply m66_div_eq_div_of_mul_eq hItx_ne hsqR0_ne
        calc (sq Irx_re + sq Irx_im) * sq R_0
          _ = sq (R_0 * Irx_re) + sq (R_0 * Irx_im) := by
              rw [mul_comm (sq Irx_re + sq Irx_im) (sq R_0), mul_add,
                  ← m66_sq_mul, ← m66_sq_mul]
          _ = sq (X_m * Itx_im) + sq (-(X_m * Itx_re)) := by rw [hr1, hr2]
          _ = sq X_m * (sq Itx_re + sq Itx_im) := by
              rw [m66_sq_neg, m66_sq_mul, m66_sq_mul,
                  add_comm (sq X_m * sq Itx_im) (sq X_m * sq Itx_re), ← mul_add]
      exact ⟨hXdet0, hRg_eq, hRg_lt, h_ratio⟩
    · rw [m66_sq_div X_m R_0 hR0_ne]
      exact m66_div_lt_one_of_lt hsqR0_pos hsq_lt
    · have hD_pos : (0 : F) < sq R_0 + sq X_m := add_pos hsqR0_pos hsqXm_pos
      have hsqD_pos : (0 : F) < sq (sq R_0 + sq X_m) := sq_pos_of_ne_zero (ne_of_gt hD_pos)
      have hsqD_ne : sq (sq R_0 + sq X_m) ≠ 0 := ne_of_gt hsqD_pos
      have hden_pos : (0 : F) < sq R_0 * sq (sq R_0 + sq X_m) :=
        OrderedField.mul_pos hsqR0_pos hsqD_pos
      have hden_ne : sq R_0 * sq (sq R_0 + sq X_m) ≠ 0 := ne_of_gt hden_pos
      have hid :
          sq (X_m / R_0) - (sq R_0 * sq X_m) / sq (sq R_0 + sq X_m) =
            (sq (sq X_m) * (2 * sq R_0 + sq X_m)) / (sq R_0 * sq (sq R_0 + sq X_m)) := by
        rw [m66_sq_div X_m R_0 hR0_ne]
        apply m66_sub_div_eq_div_of_mul_eq hsqR0_ne hsqD_ne hden_ne
        have hcore :
            sq X_m * sq (sq R_0 + sq X_m) - (sq R_0 * sq X_m) * sq R_0 =
              sq (sq X_m) * (2 * sq R_0 + sq X_m) := by
          have h1 : (sq R_0 * sq X_m) * sq R_0 = sq X_m * sq (sq R_0) := by
            unfold sq
            rw [mul_comm (R_0 * R_0) (X_m * X_m), mul_assoc (X_m * X_m) (R_0 * R_0) (R_0 * R_0)]
          have h2a : sq X_m * (2 * (sq R_0 * sq X_m)) = sq (sq X_m) * (2 * sq R_0) := by
            calc sq X_m * (2 * (sq R_0 * sq X_m))
              _ = sq X_m * ((2 * sq R_0) * sq X_m) := by rw [mul_assoc 2 (sq R_0) (sq X_m)]
              _ = (sq X_m * sq X_m) * (2 * sq R_0) := by
                  rw [mul_comm (2 * sq R_0) (sq X_m), ← mul_assoc]
              _ = sq (sq X_m) * (2 * sq R_0) := rfl
          calc sq X_m * sq (sq R_0 + sq X_m) - (sq R_0 * sq X_m) * sq R_0
            _ = (sq X_m * sq (sq R_0) +
                  sq X_m * (sq (sq X_m) + (sq R_0 * sq X_m + sq R_0 * sq X_m))) -
                  sq X_m * sq (sq R_0) := by
                rw [h1, m66_sq_add_expand (sq R_0) (sq X_m),
                    add_assoc (sq (sq R_0)) (sq (sq X_m)) _, mul_add (sq X_m) (sq (sq R_0))]
            _ = sq X_m * (2 * (sq R_0 * sq X_m) + sq (sq X_m)) := by
                rw [add_comm (sq X_m * sq (sq R_0)), add_sub_cancel, ← m66_two_mul,
                    add_comm (sq (sq X_m))]
            _ = sq (sq X_m) * (2 * sq R_0 + sq X_m) := by
                rw [mul_add (sq X_m), mul_add (sq (sq X_m)), h2a,
                    mul_comm (sq X_m) (sq (sq X_m))]
        rw [hcore]
      refine ⟨hid, ?_⟩
      apply lt_of_sub_pos
      rw [hid]
      have hnum_pos : (0 : F) < sq (sq X_m) * (2 * sq R_0 + sq X_m) :=
        OrderedField.mul_pos (sq_pos_of_ne_zero (ne_of_gt hsqXm_pos))
          (add_pos (OrderedField.mul_pos two_pos hsqR0_pos) hsqXm_pos)
      exact div_pos hnum_pos hden_pos
    · intro hRtx_nn hRtx_lt
      have hden1_pos : (0 : F) < R_0 * (sq R_0 + sq X_m) :=
        OrderedField.mul_pos hR0 (add_pos hsqR0_pos hsqXm_pos)
      have hden2_pos : (0 : F) < R_0 * (R_0 * R_tx_coil + sq X_m) :=
        OrderedField.mul_pos hR0
          (add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt hR0) hRtx_nn) hsqXm_pos)
      have hden1_ne : R_0 * (sq R_0 + sq X_m) ≠ 0 := ne_of_gt hden1_pos
      have hden2_ne : R_0 * (R_0 * R_tx_coil + sq X_m) ≠ 0 := ne_of_gt hden2_pos
      have hprod_pos :
          (0 : F) < (R_0 * (R_0 * R_tx_coil + sq X_m)) * (R_0 * (sq R_0 + sq X_m)) :=
        OrderedField.mul_pos hden2_pos hden1_pos
      apply lt_of_sub_pos
      have hdiff :
          (R_load * sq X_m) / (R_0 * (R_0 * R_tx_coil + sq X_m)) -
            (R_load * sq X_m) / (R_0 * (sq R_0 + sq X_m)) =
          ((R_load * sq X_m) * (R_0 * (sq R_0 - R_0 * R_tx_coil))) /
            ((R_0 * (R_0 * R_tx_coil + sq X_m)) * (R_0 * (sq R_0 + sq X_m))) := by
        apply m66_sub_div_eq_div_of_mul_eq hden2_ne hden1_ne (ne_of_gt hprod_pos)
        have hsub_den :
            R_0 * (sq R_0 + sq X_m) - R_0 * (R_0 * R_tx_coil + sq X_m) =
              R_0 * (sq R_0 - R_0 * R_tx_coil) := by
          rw [← mul_sub, sub_eq_add_neg (sq R_0 + sq X_m), neg_add,
              add_add_add_comm (sq R_0) (sq X_m) (-(R_0 * R_tx_coil)) (-(sq X_m)),
              add_neg_cancel (sq X_m), add_zero, ← sub_eq_add_neg]
        rw [← mul_sub (R_load * sq X_m), hsub_den]
      rw [hdiff]
      have hsub_pos : (0 : F) < sq R_0 - R_0 * R_tx_coil := by
        unfold sq
        rw [← mul_sub]
        exact OrderedField.mul_pos hR0 (sub_pos_of_lt hRtx_lt)
      exact div_pos
        (OrderedField.mul_pos (OrderedField.mul_pos hRload hsqXm_pos)
          (OrderedField.mul_pos hR0 hsub_pos))
        hprod_pos

/-- **Flagship Theorem 66.10 (`invented_pt_vs_passive_multi_fold_airgap_sweep_superiority`)**:
    Multi-Fold (`2×–10×`) Variable Air-Gap Coupling Sweep (`X_m = k * R_load`, `1 < k`):
    When an EV, mobile robot, or biomedical implant sweeps across a `k`-fold coupling range
    `X_m = k * R_load` (`1 < k`):
    1. Passive fixed-frequency WPT collapses to `(4 * sq k) / sq (1 + sq k)` of its peak power,
       suffering strictly positive fractional collapse `sq (1 - sq k) / sq (1 + sq k) > 0`
       (`9/25 = 36%` loss at `k = 2` and `9801/10201 > 96%` loss at `k = 10`!).
    2. Unbroken `PT`-symmetric WPT (`R_0 = R_load`, `V_sat = V_s`) delivers flat, invariant power
       `(R_load * sq V_s) / (2 * sq R_load) = sq V_s / (2 * R_load)` across EVERY `k` — zero
       sweep degradation and strictly greater power than passive matched-source WPT at all `k`! -/
theorem invented_pt_vs_passive_multi_fold_airgap_sweep_superiority
    (V_s R_load k delta_X : F)
    (hR : (0 : F) < R_load) (hk : (1 : F) < k) (hVs : V_s ≠ 0)
    (h_unbroken : sq delta_X = sq (k * R_load) - sq R_load) :
    let P_passive_max := sq V_s / (4 * R_load)
    let P_passive_k := m66_passiveFixedFreqLoadPower V_s R_load (k * R_load)
    let Itx_amp := V_s / R_load
    let Irx_k_sq :=
      sq (-((delta_X * Itx_amp) / (k * R_load))) + sq (-((R_load * Itx_amp) / (k * R_load)))
    let P_pt_k := (R_load * Irx_k_sq) / 2
    -- 1. Exact passive power fraction & fractional detuning collapse under k-fold coupling shift
    P_passive_k / P_passive_max = (4 * sq k) / sq (1 + sq k) ∧
    1 - P_passive_k / P_passive_max = sq (1 - sq k) / sq (1 + sq k) ∧
    (0 : F) < 1 - P_passive_k / P_passive_max ∧
    -- 2. PT-symmetric unbroken power stays locked at sq V_s / (2 * R_load) > P_passive_max > P_passive_k
    P_pt_k = sq V_s / (2 * R_load) ∧
    P_passive_k < P_pt_k := by
  have hR_ne : R_load ≠ 0 := ne_of_gt hR
  have hk_pos : (0 : F) < k := OrderedField.lt_trans OrderedField.zero_lt_one hk
  have hkR_pos : (0 : F) < k * R_load := OrderedField.mul_pos hk_pos hR
  have h1k_pos : (0 : F) < 1 + sq k :=
    add_pos OrderedField.zero_lt_one (sq_pos_of_ne_zero (ne_of_gt hk_pos))
  have hsq1k_pos : (0 : F) < sq (1 + sq k) := sq_pos_of_ne_zero (ne_of_gt h1k_pos)
  have hsq1k_ne : sq (1 + sq k) ≠ 0 := ne_of_gt hsq1k_pos
  have hVs2_pos : (0 : F) < sq V_s := sq_pos_of_ne_zero hVs
  have h4R_pos : (0 : F) < 4 * R_load := OrderedField.mul_pos four_pos hR
  have hPmax_pos : (0 : F) < sq V_s / (4 * R_load) := div_pos hVs2_pos h4R_pos
  have hPmax_ne : sq V_s / (4 * R_load) ≠ 0 := ne_of_gt hPmax_pos
  have h_pk_simp :
      m66_passiveFixedFreqLoadPower V_s R_load (k * R_load) =
        (sq V_s * sq k) / (R_load * sq (1 + sq k)) := by
    unfold m66_passiveFixedFreqLoadPower
    have hD : sq R_load + sq (k * R_load) = sq R_load * (1 + sq k) := by
      rw [m66_sq_mul k R_load, mul_comm (sq k) (sq R_load), mul_add (sq R_load) 1 (sq k), mul_one]
    rw [hD, m66_sq_mul (sq R_load) (1 + sq k), m66_sq_mul k R_load]
    have hden1_ne : sq (sq R_load) * sq (1 + sq k) ≠ 0 :=
      mul_ne_zero (ne_of_gt (sq_pos_of_ne_zero (ne_of_gt (sq_pos_of_ne_zero hR_ne)))) hsq1k_ne
    have hden2_ne : R_load * sq (1 + sq k) ≠ 0 := mul_ne_zero hR_ne hsq1k_ne
    apply m66_div_eq_div_of_mul_eq hden1_ne hden2_ne
    calc ((R_load * sq V_s) * (sq k * sq R_load)) * (R_load * sq (1 + sq k))
      _ = ((sq V_s * sq k) * (sq R_load * R_load)) * (R_load * sq (1 + sq k)) := by
          rw [mul_comm R_load (sq V_s), mul_assoc (sq V_s) R_load (sq k * sq R_load),
              ← mul_assoc R_load (sq k) (sq R_load), mul_comm R_load (sq k),
              mul_assoc (sq k) R_load (sq R_load), mul_comm R_load (sq R_load),
              ← mul_assoc (sq V_s) (sq k) (sq R_load * R_load)]
      _ = (sq V_s * sq k) * ((sq R_load * R_load) * (R_load * sq (1 + sq k))) :=
          mul_assoc (sq V_s * sq k) (sq R_load * R_load) (R_load * sq (1 + sq k))
      _ = (sq V_s * sq k) * (sq (sq R_load) * sq (1 + sq k)) := by
          have hr4 : (sq R_load * R_load) * (R_load * sq (1 + sq k)) =
              sq (sq R_load) * sq (1 + sq k) := by
            unfold sq
            rw [← mul_assoc ((R_load * R_load) * R_load) R_load,
                mul_assoc (R_load * R_load) R_load R_load]
          rw [hr4]
  have h_ratio :
      m66_passiveFixedFreqLoadPower V_s R_load (k * R_load) / (sq V_s / (4 * R_load)) =
        (4 * sq k) / sq (1 + sq k) := by
    rw [h_pk_simp]
    apply m66_div_eq_div_of_mul_eq hPmax_ne hsq1k_ne
    have hden2_ne : R_load * sq (1 + sq k) ≠ 0 := mul_ne_zero hR_ne hsq1k_ne
    have h4R_ne : 4 * R_load ≠ 0 := ne_of_gt h4R_pos
    calc ((sq V_s * sq k) / (R_load * sq (1 + sq k))) * sq (1 + sq k)
      _ = (sq V_s * sq k) / R_load := by
          apply (eq_div_iff_mul_eq hR_ne).mpr
          calc R_load * (((sq V_s * sq k) / (R_load * sq (1 + sq k))) * sq (1 + sq k))
            _ = ((sq V_s * sq k) / (R_load * sq (1 + sq k))) * (R_load * sq (1 + sq k)) := by
                rw [← mul_assoc, mul_comm R_load (_ / _), mul_assoc]
            _ = sq V_s * sq k := div_mul_cancel _ hden2_ne
      _ = (4 * sq k) * (sq V_s / (4 * R_load)) := by
          apply Eq.symm
          apply (eq_div_iff_mul_eq hR_ne).mpr
          calc R_load * ((4 * sq k) * (sq V_s / (4 * R_load)))
            _ = sq k * ((4 * R_load) * (sq V_s / (4 * R_load))) := by
                rw [← mul_assoc R_load (4 * sq k), mul_comm R_load (4 * sq k),
                    mul_comm 4 (sq k), mul_assoc (sq k) 4 R_load,
                    mul_assoc (sq k) (4 * R_load)]
            _ = sq V_s * sq k := by rw [mul_div_cancel_left _ h4R_ne, mul_comm]
  have h_loss :
      1 - m66_passiveFixedFreqLoadPower V_s R_load (k * R_load) / (sq V_s / (4 * R_load)) =
        sq (1 - sq k) / sq (1 + sq k) := by
    rw [h_ratio]
    apply eq_of_mul_right_cancel hsq1k_ne
    rw [sub_mul, one_mul, div_mul_cancel _ hsq1k_ne, div_mul_cancel _ hsq1k_ne]
    have h4k : 4 * sq k = 4 * (1 * sq k) := by rw [one_mul]
    rw [h4k]
    exact m66_sq_add_sub_four_mul 1 (sq k)
  have h1_lt_k2 : (1 : F) < sq k := by
    have hsq1 : sq (1 : F) = 1 := one_mul 1
    rw [← hsq1]
    exact m66_sq_lt_sq_of_pos OrderedField.zero_lt_one hk
  have h_loss_pos :
      (0 : F) < 1 - m66_passiveFixedFreqLoadPower V_s R_load (k * R_load) / (sq V_s / (4 * R_load)) := by
    rw [h_loss]
    have hne : 1 - sq k ≠ 0 := fun h0 =>
      OrderedField.lt_irrefl (1 : F) ((sub_eq_zero_iff.mp h0) ▸ h1_lt_k2)
    exact div_pos (sq_pos_of_ne_zero hne) hsq1k_pos
  have ⟨⟨_, hlock⟩, _, _⟩ :=
    invented_pt_symmetric_unbroken_current_magnitude_lock R_load (k * R_load) delta_X V_s
      hR hkR_pos h_unbroken
  have h2R_pos : (0 : F) < 2 * R_load := OrderedField.mul_pos two_pos hR
  have h2R_ne : 2 * R_load ≠ 0 := ne_of_gt h2R_pos
  have h_pt_eq :
      (R_load * (sq (-((delta_X * (V_s / R_load)) / (k * R_load))) +
        sq (-((R_load * (V_s / R_load)) / (k * R_load))))) / 2 =
      sq V_s / (2 * R_load) := by
    rw [hlock, m66_sq_div V_s R_load hR_ne]
    have hsqR_ne : sq R_load ≠ 0 := ne_of_gt (sq_pos_of_ne_zero hR_ne)
    apply m66_div_eq_div_of_mul_eq two_ne_zero h2R_ne
    calc (R_load * (sq V_s / sq R_load)) * (2 * R_load)
      _ = ((sq V_s / sq R_load) * sq R_load) * 2 := by
          unfold sq
          rw [mul_comm 2 R_load, ← mul_assoc (R_load * _) R_load 2,
              mul_comm R_load (_ / _), mul_assoc (_ / _) R_load R_load]
      _ = sq V_s * 2 := by rw [div_mul_cancel _ hsqR_ne]
  refine ⟨h_ratio, h_loss, h_loss_pos, h_pt_eq, ?_⟩
  have h_pk_lt_max :
      m66_passiveFixedFreqLoadPower V_s R_load (k * R_load) < sq V_s / (4 * R_load) := by
    have ⟨_, _, hstrict, _⟩ :=
      invented_passive_fixed_freq_wpt_distance_detuning_collapse V_s R_load (k * R_load) hR
    apply hstrict hVs
    intro heq
    rw [m66_sq_mul] at heq
    have hk2_eq1 : sq k = 1 := by
      apply eq_of_mul_right_cancel (ne_of_gt (sq_pos_of_ne_zero hR_ne))
      rw [one_mul]
      exact heq
    rw [hk2_eq1] at h1_lt_k2
    exact OrderedField.lt_irrefl 1 h1_lt_k2
  have h_max_lt_pt : sq V_s / (4 * R_load) < sq V_s / (2 * R_load) := by
    apply lt_of_sub_pos
    have hdiff : sq V_s / (2 * R_load) - sq V_s / (4 * R_load) = sq V_s / (4 * R_load) := by
      apply m66_sub_div_eq_div_of_mul_eq h2R_ne (ne_of_gt h4R_pos) (ne_of_gt h4R_pos)
      calc (sq V_s * (4 * R_load) - sq V_s * (2 * R_load)) * (4 * R_load)
        _ = (sq V_s * (2 * R_load)) * (4 * R_load) := by
            rw [← mul_sub (sq V_s), m66_four_eq_two_add_two, add_mul 2 2 R_load, add_sub_cancel]
        _ = sq V_s * ((2 * R_load) * (4 * R_load)) := mul_assoc _ _ _
    rw [hdiff]
    exact hPmax_pos
  rw [h_pt_eq]
  exact OrderedField.lt_trans h_pk_lt_max h_max_lt_pt

/-- **Flagship Theorem 66.11 (`invented_pt_instantaneous_reactive_energy_exchange_and_kvl_synthesis`)**:
    Zero-Capacitor-Bank Self-Cancelling Reactive Power Synthesis:
    Explains from electromagnetic reactive energy conservation *why* `PT` frequency splitting
    eliminates switched capacitor banks:
    1. Across EVERY `PT`-symmetric coupled KVL state, self-detuning tank reactive power
       `X_det * (|I_tx|² + |I_rx|²)` is identically cancelled by mutual magnetic reactive power
       `2 * X_m * (Itx_re * Irx_re + Itx_im * Irx_im)`.
    2. On the upper (`+delta_X`) and lower (`-delta_X`) unbroken branches (`R_0 > 0, X_m > 0`,
       `sq delta_X = sq X_m - sq R_0`, `Itx_amp = V_sat / R_0`), the mutual in-phase current
       projection evaluates to `Itx_re * Irx_re + Itx_im * Irx_im = -((X_det * sq Itx_amp) / X_m)`,
       flipping sign symmetrically between the antisymmetric (`+delta_X`) and symmetric
       (`-delta_X`) modes! -/
theorem invented_pt_instantaneous_reactive_energy_exchange_and_kvl_synthesis
    (R_0 X_m delta_X V_sat : F)
    (hR0 : (0 : F) < R_0) (hXm : (0 : F) < X_m)
    (h_unbroken : sq delta_X = sq X_m - sq R_0) :
    let Itx_amp := V_sat / R_0
    -- 1. Universal self-cancellation of tank detuning and mutual magnetic reactive power
    (∀ X_det Itx_re Itx_im Irx_re Irx_im : F,
      m66_isPTCoupledKVL R_0 X_det X_m Itx_re Itx_im Irx_re Irx_im →
      X_det * (sq Itx_re + sq Itx_im) + X_m * (Itx_re * Irx_re + Itx_im * Irx_im) = 0 ∧
      X_det * (sq Itx_re + sq Itx_im) + X_det * (sq Irx_re + sq Irx_im) +
        2 * (X_m * (Itx_re * Irx_re + Itx_im * Irx_im)) = 0) ∧
    -- 2. Both ±delta_X branches satisfy KVL and exhibit opposite-sign mutual reactive projections
    m66_isPTCoupledKVL R_0 delta_X X_m
      Itx_amp 0 (-((delta_X * Itx_amp) / X_m)) (-((R_0 * Itx_amp) / X_m)) ∧
    Itx_amp * (-((delta_X * Itx_amp) / X_m)) + 0 * (-((R_0 * Itx_amp) / X_m)) =
      -((delta_X * sq Itx_amp) / X_m) ∧
    Itx_amp * (-(((-delta_X) * Itx_amp) / X_m)) + 0 * (-((R_0 * Itx_amp) / X_m)) =
      (delta_X * sq Itx_amp) / X_m := by
  have hXm_ne : X_m ≠ 0 := ne_of_gt hXm
  have ⟨⟨hkvl_up, _⟩, _, _⟩ :=
    invented_pt_symmetric_unbroken_current_magnitude_lock R_0 X_m delta_X V_sat hR0 hXm h_unbroken
  refine ⟨?_, hkvl_up, ?_, ?_⟩
  · intro X_det Itx_re Itx_im Irx_re Irx_im hkvl
    have ⟨_, hq1, hqtot⟩ := m66_ptTellegenActiveReactive hkvl
    exact ⟨hq1, hqtot⟩
  · rw [zero_mul, add_zero, mul_neg]
    apply congrArg Neg.neg
    apply eq_of_mul_right_cancel hXm_ne
    rw [mul_assoc (V_sat / R_0) _ X_m, div_mul_cancel _ hXm_ne, div_mul_cancel _ hXm_ne]
    unfold sq
    rw [mul_comm (V_sat / R_0) (delta_X * (V_sat / R_0)), mul_assoc]
  · rw [zero_mul, add_zero, mul_neg, neg_mul]
    apply eq_of_mul_right_cancel hXm_ne
    rw [neg_mul, mul_assoc (V_sat / R_0) _ X_m, div_mul_cancel _ hXm_ne,
        mul_neg, neg_neg, div_mul_cancel _ hXm_ne]
    unfold sq
    rw [mul_comm (V_sat / R_0) (delta_X * (V_sat / R_0)), mul_assoc]

end ParityTimeSymmetricWirelessPowerConstantEfficiencyModule
