/-! ## Module 49: The Resistive-Corrected Two-Step Rational Deadbeat Zero-Ringing Chip PDN & EV Contactor Precharge Circuit (`V_tap = V_bus · (dt + R·C) / (2·dt)`, Exact `(v₂ = V_bus, i₂ = 0)` Deadbeat Settling for Arbitrary `R ≥ 0`, 50% Joule-Loss Reduction, & Quadratic `O((4LC - dt²)²)` Tolerance Certificate) -/

section DeadbeatResonantPrechargeAndZeroRingPDNModule

variable {F : Type u} [OrderedField F]

/-- First-principles implicit-midpoint series `R-L-C` branch transition `(v₀, i₀) → (v₁, i₁)`
    driven by rail voltage `V_drive` over step `dt`:
    1. Capacitor charge balance: `C · (v₁ - v₀) = dt · ((i₀ + i₁) / 2)`
    2. Inductor flux-Faraday balance: `L · (i₁ - i₀) = dt · (V_drive - (v₀ + v₁) / 2 - R · ((i₀ + i₁) / 2))`. -/
structure m49_IsRLCMidpointStep (R L C dt V_drive v0 i0 v1 i1 : F) : Prop where
  cap_law : C * (v1 - v0) = dt * ((i0 + i1) / 2)
  ind_law : L * (i1 - i0) = dt * (V_drive - (v0 + v1) / 2 - R * ((i0 + i1) / 2))

/-- Total electromagnetic energy stored in the series `L-C` load:
    `E_stored(v, i) = (C · v²) / 2 + (L · i²) / 2`. -/
def m49_storedEnergy (L C v i : F) : F :=
  (C * sq v) / 2 + (L * sq i) / 2

/-- Residual post-precharge ringing energy relative to target equilibrium `(v = V_bus, i = 0)`:
    `E_ring(v, i) = (C · (v - V_bus)²) / 2 + (L · i²) / 2`. -/
def m49_residualRingingEnergy (L C V_bus v i : F) : F :=
  (C * sq (v - V_bus)) / 2 + (L * sq i) / 2

/-- Single-step parasitic resistive Joule heat dissipated over `dt`:
    `E_J = dt · (R · i_mid²)` with `i_mid = (i₀ + i₁) / 2`. -/
def m49_stepJouleLoss (R dt i0 i1 : F) : F :=
  dt * (R * sq ((i0 + i1) / 2))

/-- Single-step electrical work delivered by the driving voltage rail `V_drive`:
    `W_src = dt · (V_drive · i_mid)` with `i_mid = (i₀ + i₁) / 2`. -/
def m49_stepSourceWork (V_drive dt i0 i1 : F) : F :=
  dt * (V_drive * ((i0 + i1) / 2))

/-- Universal implicit-midpoint `R-L-C` step denominator:
    `D(R, L, C, dt) = 4·L·C + 2·R·C·dt + dt²`. -/
def m49_stepDenom (R L C dt : F) : F :=
  4 * L * C + 2 * R * C * dt + sq dt

/-- Closed-form next-step capacitor voltage `v₁` of the implicit-midpoint `R-L-C` branch. -/
def m49_nextV (R L C dt V_drive v0 i0 : F) : F :=
  ((4 * L * C + 2 * R * C * dt - sq dt) * v0 + (4 * L * dt) * i0 + (2 * sq dt) * V_drive) /
    m49_stepDenom R L C dt

/-- Closed-form next-step inductor current `i₁` of the implicit-midpoint `R-L-C` branch. -/
def m49_nextI (R L C dt V_drive v0 i0 : F) : F :=
  ((4 * C * dt) * (V_drive - v0) + (4 * L * C - 2 * R * C * dt - sq dt) * i0) /
    m49_stepDenom R L C dt

/-- **Invented Resistive-Corrected Rational Deadbeat Single-Tap Precharge Voltage**:
    `V_tap(R, C, dt, V_bus) = (V_bus · (dt + R · C)) / (2 · dt)`.
    At `R = 0`, `V_tap = V_bus / 2` (split-pack / half-rail Posicast tap); for `R > 0`, the exact
    rational resistive boost `+(R·C / (2·dt)) · V_bus` pre-compensates `I·R` line droop so the
    2-step resonant trajectory (`dt² = 4·L·C`) lands at `(v₂ = V_bus, i₂ = 0)` identically! -/
def m49_deadbeatTapVoltage (R C dt V_bus : F) : F :=
  (V_bus * (dt + R * C)) / (2 * dt)

/-- Equivalent inductive form of the resistive-corrected deadbeat tap at `dt² = 4·L·C`:
    `V_tap_L(R, L, dt, V_bus) = (V_bus · (4 · L + R · dt)) / (2 · (4 · L))`. -/
def m49_deadbeatTapVoltageInductive (R L dt V_bus : F) : F :=
  (V_bus * (4 * L + R * dt)) / (2 * (4 * L))

/-- **Universal Arbitrary-`dt` Two-Tap Deadbeat Step-1 Rail Voltage**:
    `V_tap1 = (V_bus · (4·L·C + 2·R·C·dt + dt²)) / (4 · dt²)`. -/
def m49_universalTwoTapV1 (R L C dt V_bus : F) : F :=
  (V_bus * (4 * L * C + 2 * R * C * dt + sq dt)) / (4 * sq dt)

/-- **Universal Arbitrary-`dt` Two-Tap Deadbeat Step-2 Rail Voltage**:
    `V_tap2 = (V_bus · (3·dt² + 2·R·C·dt - 4·L·C)) / (4 · dt²)`. -/
def m49_universalTwoTapV2 (R L C dt V_bus : F) : F :=
  (V_bus * (3 * sq dt + 2 * R * C * dt - 4 * L * C)) / (4 * sq dt)

/-! ### Helper Field & Polynomial Factorization Lemmas (`m49_...`) -/

private theorem m49_inv_ne_zero {b : F} (hb : b ≠ 0) : inv b ≠ 0 := by
  intro h0
  have h1 : b * inv b = 1 := mul_inv_cancel hb
  rw [h0, mul_zero] at h1
  exact (ne_of_gt OrderedField.zero_lt_one) h1.symm

private theorem m49_div_ne_zero {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : a / b ≠ 0 := by
  rw [div_eq_mul_inv]
  exact mul_ne_zero ha (m49_inv_ne_zero hb)

private theorem m49_zero_div (b : F) : (0 : F) / b = 0 := by
  rw [div_eq_mul_inv, zero_mul]

private theorem m49_neg_div (a b : F) : (-a) / b = -(a / b) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, neg_mul]

private theorem m49_add_div (a b c : F) : (a + b) / c = a / c + b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, add_mul]

private theorem m49_sub_div (a b c : F) : (a - b) / c = a / c - b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, sub_mul]

private theorem m49_add_sub_add_right (a b c : F) : (a + c) - (b + c) = a - b := by
  rw [← sub_add_sub_comm a b c c, sub_self, add_zero]

private theorem m49_sq_zero : sq (0 : F) = 0 := mul_zero 0

private theorem m49_div_mul_div {a b c d : F} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  have hbd : b * d ≠ 0 := mul_ne_zero hb hd
  apply eq_of_mul_right_cancel hbd
  rw [div_mul_cancel (a * c) hbd]
  calc ((a / b) * (c / d)) * (b * d)
    _ = ((a / b) * b) * ((c / d) * d) := mul_mul_mul_comm (a / b) (c / d) b d
    _ = a * c := by rw [div_mul_cancel a hb, div_mul_cancel c hd]

private theorem m49_sq_div {a b : F} (hb : b ≠ 0) : sq (a / b) = sq a / sq b := by
  unfold sq
  exact m49_div_mul_div hb hb

private theorem m49_mul_div_assoc (a b c : F) : a * (b / c) = (a * b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

private theorem m49_div_div {a b c : F} (hb : b ≠ 0) (hc : c ≠ 0) :
    (a / b) / c = a / (b * c) := by
  have hbc : b * c ≠ 0 := mul_ne_zero hb hc
  apply eq_of_mul_right_cancel hbc
  rw [div_mul_cancel a hbc]
  calc ((a / b) / c) * (b * c)
    _ = (((a / b) / c) * c) * b := by
        rw [mul_comm b c, ← mul_assoc ((a / b) / c) c b]
    _ = (a / b) * b := by rw [div_mul_cancel (a / b) hc]
    _ = a := div_mul_cancel a hb

private theorem m49_mul_div_mul_left {a b c : F} (hc : c ≠ 0) (hb : b ≠ 0) :
    (c * a) / (c * b) = a / b := by
  rw [← m49_div_mul_div hc hb, div_eq_mul_inv c c, mul_inv_cancel hc, one_mul]

private theorem m49_mul_div_mul_right {a b c : F} (hb : b ≠ 0) (hc : c ≠ 0) :
    (a * c) / (b * c) = a / b := by
  rw [mul_comm a c, mul_comm b c]
  exact m49_mul_div_mul_left hc hb

private theorem m49_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) :
    (0 : F) ≤ a / b := by
  rw [div_eq_mul_inv]
  exact mul_nonneg ha (le_of_lt (inv_pos hb))

private theorem m49_mul_le_mul_of_nonneg_left {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) :
    c * a ≤ c * b := by
  apply hyst_sub_nonneg_iff.mp
  rw [← mul_sub c b a]
  exact mul_nonneg hc (hyst_sub_nonneg_iff.mpr hab)

theorem m49_div_le_div_of_nonneg_right {a b c : F} (hab : a ≤ b) (hc : (0 : F) < c) :
    a / c ≤ b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_comm a (inv c), mul_comm b (inv c)]
  exact m49_mul_le_mul_of_nonneg_left hab (le_of_lt (inv_pos hc))

private theorem m49_diff_of_squares (a b : F) : (a + b) * (a - b) = sq a - sq b := by
  unfold sq
  calc (a + b) * (a - b)
    _ = a * (a - b) + b * (a - b) := add_mul a b (a - b)
    _ = (a * a - a * b) + (b * a - b * b) := by rw [mul_sub, mul_sub]
    _ = (a * a - a * b) + (a * b - b * b) := by rw [mul_comm b a]
    _ = a * a - b * b := sub_add_sub_cancel (a * a) (a * b) (b * b)

private theorem m49_sq_neg (a : F) : sq (-a) = sq a := by
  unfold sq
  exact neg_mul_neg a a

private theorem m49_sq_mul (a b : F) : sq (a * b) = sq a * sq b := by
  unfold sq
  exact mul_mul_mul_comm a b a b

private theorem m49_sq_add (a b : F) : sq (a + b) = sq a + 2 * (a * b) + sq b := by
  have h2 : (2 : F) * (a * b) = a * b + a * b := by
    show (1 + 1) * (a * b) = a * b + a * b
    rw [add_mul, one_mul]
  unfold sq
  calc (a + b) * (a + b)
    _ = a * (a + b) + b * (a + b) := add_mul a b (a + b)
    _ = (a * a + a * b) + (b * a + b * b) := by rw [mul_add, mul_add]
    _ = (a * a + a * b) + (a * b + b * b) := by rw [mul_comm b a]
    _ = ((a * a + a * b) + a * b) + b * b := (add_assoc (a * a + a * b) (a * b) (b * b)).symm
    _ = (a * a + (a * b + a * b)) + b * b := by rw [add_assoc (a * a) (a * b) (a * b)]
    _ = (a * a + 2 * (a * b)) + b * b := by rw [← h2]

private theorem m49_sq_sub (a b : F) : sq (a - b) = sq a - 2 * (a * b) + sq b := by
  rw [sub_eq_add_neg a b, m49_sq_add a (-b), mul_neg, mul_neg, m49_sq_neg, ← sub_eq_add_neg]

private theorem m49_two_mul (a : F) : (2 : F) * a = a + a := by
  show (1 + 1) * a = a + a
  rw [add_mul, one_mul]

private theorem m49_four_eq_two_mul_two : (4 : F) = 2 * 2 :=
  (m49_two_mul (2 : F)).symm

private theorem m49_three_add_one : (3 : F) + 1 = 4 := by
  show ((1 + 1) + 1) + 1 = (1 + 1) + (1 + 1)
  exact add_assoc (1 + 1) 1 1

private theorem m49_sq_eq_zero_iff {x : F} : sq x = 0 ↔ x = 0 := by
  constructor
  · intro h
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
  · intro h
    unfold sq
    rw [h, mul_zero]

/-- Positivity of `m49_stepDenom R L C dt = 4·L·C + 2·R·C·dt + dt²` for `R ≥ 0, L > 0, C > 0, dt > 0`. -/
theorem m49_stepDenom_pos {R L C dt : F}
    (hR : (0 : F) ≤ R) (hL : (0 : F) < L) (hC : (0 : F) < C) (hdt : (0 : F) < dt) :
    (0 : F) < m49_stepDenom R L C dt := by
  unfold m49_stepDenom
  have h4LC : (0 : F) < 4 * L * C :=
    OrderedField.mul_pos (OrderedField.mul_pos four_pos hL) hC
  have h2RCdt : (0 : F) ≤ 2 * R * C * dt :=
    mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt two_pos) hR) (le_of_lt hC)) (le_of_lt hdt)
  have hdt2 : (0 : F) < sq dt := sq_pos_of_ne_zero (ne_of_gt hdt)
  exact add_pos (add_pos_of_pos_of_nonneg h4LC h2RCdt) hdt2

/-- Exact single-step discrete First-Law / Poynting power balance for any implicit-midpoint `R-L-C` step. -/
theorem m49_rlc_step_energy_identity {R L C dt V_drive v0 i0 v1 i1 : F}
    (h_step : m49_IsRLCMidpointStep R L C dt V_drive v0 i0 v1 i1) :
    (m49_storedEnergy L C v1 i1 - m49_storedEnergy L C v0 i0) +
      m49_stepJouleLoss R dt i0 i1 = m49_stepSourceWork V_drive dt i0 i1 := by
  unfold m49_storedEnergy m49_stepJouleLoss m49_stepSourceWork
  let vm : F := (v0 + v1) / 2
  let im : F := (i0 + i1) / 2
  have h_cap_e : (C * sq v1) / 2 - (C * sq v0) / 2 = (dt * im) * vm := by
    calc (C * sq v1) / 2 - (C * sq v0) / 2
      _ = C * (v1 - v0) * ((v1 + v0) / 2) := midpoint_quadratic_diff C v1 v0
      _ = (dt * im) * vm := by rw [h_step.cap_law, add_comm v1 v0]
  have h_ind_e : (L * sq i1) / 2 - (L * sq i0) / 2 =
      (dt * (V_drive - vm - R * im)) * im := by
    calc (L * sq i1) / 2 - (L * sq i0) / 2
      _ = L * (i1 - i0) * ((i1 + i0) / 2) := midpoint_quadratic_diff L i1 i0
      _ = (dt * (V_drive - vm - R * im)) * im := by rw [h_step.ind_law, add_comm i1 i0]
  have h_split :
      ((C * sq v1) / 2 + (L * sq i1) / 2) - ((C * sq v0) / 2 + (L * sq i0) / 2) =
      ((C * sq v1) / 2 - (C * sq v0) / 2) + ((L * sq i1) / 2 - (L * sq i0) / 2) :=
    (sub_add_sub_comm _ _ _ _).symm
  rw [h_split, h_cap_e, h_ind_e]
  show ((dt * im) * vm + (dt * (V_drive - vm - R * im)) * im) + dt * (R * sq im) =
       dt * (V_drive * im)
  unfold sq
  calc ((dt * im) * vm + (dt * (V_drive - vm - R * im)) * im) + dt * (R * (im * im))
    _ = (dt * (vm * im) + dt * ((V_drive - vm - R * im) * im)) + dt * ((R * im) * im) := by
        rw [mul_assoc dt im vm, mul_comm im vm,
            mul_assoc dt (V_drive - vm - R * im) im,
            mul_assoc R im im]
    _ = dt * ((vm * im + (V_drive - vm - R * im) * im) + (R * im) * im) := by
        rw [← mul_add dt (vm * im) ((V_drive - vm - R * im) * im),
            ← mul_add dt _ ((R * im) * im)]
    _ = dt * (((vm + (V_drive - vm - R * im)) + R * im) * im) := by
        rw [← add_mul vm (V_drive - vm - R * im) im,
            ← add_mul (vm + (V_drive - vm - R * im)) (R * im) im]
    _ = dt * (V_drive * im) := by
        have h_cancel : (vm + (V_drive - vm - R * im)) + R * im = V_drive := by
          calc (vm + (V_drive - vm - R * im)) + R * im
            _ = vm + ((V_drive - vm - R * im) + R * im) := add_assoc _ _ _
            _ = vm + (V_drive - vm) := by rw [sub_add_cancel (V_drive - vm) (R * im)]
            _ = (V_drive - vm) + vm := add_comm vm (V_drive - vm)
            _ = V_drive := sub_add_cancel V_drive vm
        rw [h_cancel]

/-- Linear system elimination lemma: every solution `(v₁, i₁)` of `m49_IsRLCMidpointStep` satisfies
    the exact denominator-scaled update equations without division. -/
theorem m49_rlc_step_scaled_equations {R L C dt V_drive v0 i0 v1 i1 : F}
    (h_step : m49_IsRLCMidpointStep R L C dt V_drive v0 i0 v1 i1) :
    m49_stepDenom R L C dt * v1 =
      (4 * L * C + 2 * R * C * dt - sq dt) * v0 + (4 * L * dt) * i0 + (2 * sq dt) * V_drive ∧
    m49_stepDenom R L C dt * i1 =
      (4 * C * dt) * (V_drive - v0) + (4 * L * C - 2 * R * C * dt - sq dt) * i0 := by
  have hC2 : (2 * C) * v1 - dt * i1 = (2 * C) * v0 + dt * i0 := by
    have h1 : (C * (v1 - v0)) * 2 = (dt * ((i0 + i1) / 2)) * 2 :=
      congrArg (fun x => x * 2) h_step.cap_law
    rw [mul_assoc dt ((i0 + i1) / 2) 2, div_mul_cancel (i0 + i1) two_ne_zero] at h1
    have hL : (C * (v1 - v0)) * 2 = (2 * C) * v1 - (2 * C) * v0 := by
      calc (C * (v1 - v0)) * 2
        _ = 2 * (C * (v1 - v0)) := mul_comm _ 2
        _ = (2 * C) * (v1 - v0) := (mul_assoc 2 C (v1 - v0)).symm
        _ = (2 * C) * v1 - (2 * C) * v0 := mul_sub (2 * C) v1 v0
    rw [hL, mul_add dt i0 i1] at h1
    calc (2 * C) * v1 - dt * i1
      _ = (((2 * C) * v1 - (2 * C) * v0) + (2 * C) * v0) - dt * i1 := by
          rw [sub_add_cancel ((2 * C) * v1) ((2 * C) * v0)]
      _ = ((dt * i0 + dt * i1) + (2 * C) * v0) - dt * i1 := by rw [h1]
      _ = (((2 * C) * v0 + dt * i0) + dt * i1) - dt * i1 := by
          rw [add_comm (dt * i0 + dt * i1) ((2 * C) * v0), add_assoc ((2 * C) * v0) (dt * i0) (dt * i1)]
      _ = (2 * C) * v0 + dt * i0 := add_sub_cancel ((2 * C) * v0 + dt * i0) (dt * i1)
  have hL2 : dt * v1 + (2 * L + R * dt) * i1 =
      (2 * dt) * V_drive - dt * v0 + (2 * L - R * dt) * i0 := by
    have h2 : (L * (i1 - i0)) * 2 = (dt * (V_drive - (v0 + v1) / 2 - R * ((i0 + i1) / 2))) * 2 :=
      congrArg (fun x => x * 2) h_step.ind_law
    have hL_lhs : (L * (i1 - i0)) * 2 = (2 * L) * i1 - (2 * L) * i0 := by
      calc (L * (i1 - i0)) * 2
        _ = 2 * (L * (i1 - i0)) := mul_comm _ 2
        _ = (2 * L) * (i1 - i0) := (mul_assoc 2 L (i1 - i0)).symm
        _ = (2 * L) * i1 - (2 * L) * i0 := mul_sub (2 * L) i1 i0
    have hL_rhs : (dt * (V_drive - (v0 + v1) / 2 - R * ((i0 + i1) / 2))) * 2 =
        (2 * dt) * V_drive - dt * (v0 + v1) - (R * dt) * (i0 + i1) := by
      calc (dt * (V_drive - (v0 + v1) / 2 - R * ((i0 + i1) / 2))) * 2
        _ = dt * ((V_drive - (v0 + v1) / 2 - R * ((i0 + i1) / 2)) * 2) := mul_assoc dt _ 2
        _ = dt * ((V_drive - (v0 + v1) / 2) * 2 - (R * ((i0 + i1) / 2)) * 2) := by
            rw [sub_mul _ _ 2]
        _ = dt * ((V_drive * 2 - ((v0 + v1) / 2) * 2) - R * (((i0 + i1) / 2) * 2)) := by
            rw [sub_mul V_drive ((v0 + v1) / 2) 2, mul_assoc R ((i0 + i1) / 2) 2]
        _ = dt * ((V_drive * 2 - (v0 + v1)) - R * (i0 + i1)) := by
            rw [div_mul_cancel (v0 + v1) two_ne_zero, div_mul_cancel (i0 + i1) two_ne_zero]
        _ = dt * (V_drive * 2 - (v0 + v1)) - dt * (R * (i0 + i1)) := mul_sub dt _ _
        _ = (dt * (V_drive * 2) - dt * (v0 + v1)) - (dt * R) * (i0 + i1) := by
            rw [mul_sub dt (V_drive * 2) (v0 + v1), ← mul_assoc dt R (i0 + i1)]
        _ = (2 * dt) * V_drive - dt * (v0 + v1) - (R * dt) * (i0 + i1) := by
            rw [mul_comm V_drive 2, ← mul_assoc dt 2 V_drive, mul_comm dt 2, mul_comm dt R]
    rw [hL_lhs, hL_rhs] at h2
    calc dt * v1 + (2 * L + R * dt) * i1
      _ = dt * v1 + ((2 * L) * i1 + (R * dt) * i1) := by rw [add_mul (2 * L) (R * dt) i1]
      _ = dt * v1 + ((((2 * L) * i1 - (2 * L) * i0) + (2 * L) * i0) + (R * dt) * i1) := by
          rw [sub_add_cancel ((2 * L) * i1) ((2 * L) * i0)]
      _ = dt * v1 + (((((2 * dt) * V_drive - dt * (v0 + v1) - (R * dt) * (i0 + i1)) + (2 * L) * i0) + (R * dt) * i1)) := by
          rw [h2]
      _ = ((2 * dt) * V_drive - dt * v0) + ((2 * L) * i0 - (R * dt) * i0) := by
          rw [mul_add dt v0 v1, mul_add (R * dt) i0 i1]
          have h_v : dt * v1 + (((2 * dt) * V_drive - (dt * v0 + dt * v1) - ((R * dt) * i0 + (R * dt) * i1) + (2 * L) * i0) + (R * dt) * i1) =
              ((2 * dt) * V_drive - dt * v0) + ((2 * L) * i0 - (R * dt) * i0) := by
            have h_step1 :
                ((2 * dt) * V_drive - (dt * v0 + dt * v1) - ((R * dt) * i0 + (R * dt) * i1) + (2 * L) * i0) + (R * dt) * i1 =
                ((2 * dt) * V_drive - (dt * v0 + dt * v1) - (R * dt) * i0) + (2 * L) * i0 := by
              have h_r : (2 * dt) * V_drive - (dt * v0 + dt * v1) - ((R * dt) * i0 + (R * dt) * i1) =
                  ((2 * dt) * V_drive - (dt * v0 + dt * v1) - (R * dt) * i0) - (R * dt) * i1 := by
                rw [sub_eq_add_neg _ ((R * dt) * i0 + (R * dt) * i1), neg_add,
                    ← add_assoc, ← sub_eq_add_neg _ ((R * dt) * i0), ← sub_eq_add_neg]
              rw [h_r, add_comm _ ((2 * L) * i0), add_assoc ((2 * L) * i0) _ ((R * dt) * i1),
                  sub_add_cancel, add_comm ((2 * L) * i0)]
            rw [h_step1]
            have h_v2 : (2 * dt) * V_drive - (dt * v0 + dt * v1) =
                ((2 * dt) * V_drive - dt * v0) - dt * v1 := by
              rw [sub_eq_add_neg _ (dt * v0 + dt * v1), neg_add,
                  ← add_assoc, ← sub_eq_add_neg _ (dt * v0), ← sub_eq_add_neg]
            rw [h_v2]
            calc dt * v1 + (((((2 * dt) * V_drive - dt * v0) - dt * v1) - (R * dt) * i0) + (2 * L) * i0)
              _ = (dt * v1 + (((2 * dt) * V_drive - dt * v0) - dt * v1)) + ((2 * L) * i0 - (R * dt) * i0) := by
                  rw [sub_eq_add_neg (((2 * dt) * V_drive - dt * v0) - dt * v1) ((R * dt) * i0),
                      add_assoc (((2 * dt) * V_drive - dt * v0) - dt * v1) (-((R * dt) * i0)) ((2 * L) * i0),
                      add_comm (-((R * dt) * i0)) ((2 * L) * i0),
                      ← sub_eq_add_neg ((2 * L) * i0) ((R * dt) * i0),
                      ← add_assoc (dt * v1)]
              _ = ((2 * dt) * V_drive - dt * v0) + ((2 * L) * i0 - (R * dt) * i0) := by
                  rw [add_comm (dt * v1) _, sub_add_cancel]
          exact h_v
      _ = (2 * dt) * V_drive - dt * v0 + (2 * L - R * dt) * i0 := by
          rw [← sub_mul (2 * L) (R * dt) i0]
  have hD_coe_base : (2 * L + R * dt) * (2 * C) = 4 * L * C + 2 * R * C * dt := by
    have h1 : (2 * L) * (2 * C) = 4 * L * C := by
      calc (2 * L) * (2 * C)
        _ = ((2 * 2) * L) * C := by
            rw [mul_mul_mul_comm 2 L 2 C, ← mul_assoc (2 * 2) L C]
        _ = 4 * L * C := by rw [← m49_four_eq_two_mul_two]
    have h2 : (R * dt) * (2 * C) = 2 * R * C * dt := by
      calc (R * dt) * (2 * C)
        _ = (R * (2 * C)) * dt := by
            rw [mul_comm R dt, mul_assoc dt R (2 * C), mul_comm dt (R * (2 * C))]
        _ = ((2 * R) * C) * dt := by
            rw [← mul_assoc R 2 C, mul_comm R 2]
        _ = 2 * R * C * dt := rfl
    rw [add_mul (2 * L) (R * dt) (2 * C), h1, h2]
  have hD_coe : (2 * L + R * dt) * (2 * C) + sq dt = m49_stepDenom R L C dt := by
    unfold m49_stepDenom
    rw [hD_coe_base]
  constructor
  · have h_elim_i :
        (2 * L + R * dt) * ((2 * C) * v1 - dt * i1) +
          dt * (dt * v1 + (2 * L + R * dt) * i1) =
        m49_stepDenom R L C dt * v1 := by
      calc (2 * L + R * dt) * ((2 * C) * v1 - dt * i1) +
             dt * (dt * v1 + (2 * L + R * dt) * i1)
        _ = (((2 * L + R * dt) * (2 * C)) * v1 - ((2 * L + R * dt) * dt) * i1) +
              ((sq dt) * v1 + ((2 * L + R * dt) * dt) * i1) := by
            unfold sq
            rw [mul_sub (2 * L + R * dt) ((2 * C) * v1) (dt * i1),
                mul_add dt (dt * v1) ((2 * L + R * dt) * i1),
                ← mul_assoc (2 * L + R * dt) (2 * C) v1,
                ← mul_assoc (2 * L + R * dt) dt i1,
                ← mul_assoc dt dt v1,
                ← mul_assoc dt (2 * L + R * dt) i1,
                mul_comm dt (2 * L + R * dt)]
        _ = ((2 * L + R * dt) * (2 * C)) * v1 + (sq dt) * v1 := by
            rw [sub_eq_add_neg _ (((2 * L + R * dt) * dt) * i1),
                add_add_add_comm,
                neg_add_cancel (((2 * L + R * dt) * dt) * i1), add_zero]
        _ = ((2 * L + R * dt) * (2 * C) + sq dt) * v1 := (add_mul _ _ v1).symm
        _ = m49_stepDenom R L C dt * v1 := by rw [hD_coe]
    rw [← h_elim_i, hC2, hL2]
    have h_i0_coeff : (2 * L + R * dt) * dt + dt * (2 * L - R * dt) = 4 * L * dt := by
      calc (2 * L + R * dt) * dt + dt * (2 * L - R * dt)
        _ = ((2 * L) * dt + (R * dt) * dt) + ((2 * L) * dt - (R * dt) * dt) := by
            rw [mul_comm dt (2 * L - R * dt), add_mul (2 * L) (R * dt) dt,
                sub_mul (2 * L) (R * dt) dt]
        _ = ((2 * L) * dt + (2 * L) * dt) + ((R * dt) * dt - (R * dt) * dt) := by
            rw [sub_eq_add_neg ((2 * L) * dt) ((R * dt) * dt), add_add_add_comm,
                ← sub_eq_add_neg]
        _ = (2 * (2 * L)) * dt := by
            rw [sub_self, add_zero, ← m49_two_mul ((2 * L) * dt),
                ← mul_assoc 2 (2 * L) dt]
        _ = (4 * L) * dt := by
            rw [← mul_assoc 2 2 L, ← m49_four_eq_two_mul_two]
    calc (2 * L + R * dt) * ((2 * C) * v0 + dt * i0) +
           dt * ((2 * dt) * V_drive - dt * v0 + (2 * L - R * dt) * i0)
      _ = (((2 * L + R * dt) * (2 * C)) * v0 + ((2 * L + R * dt) * dt) * i0) +
            (((2 * sq dt) * V_drive - (sq dt) * v0) + (dt * (2 * L - R * dt)) * i0) := by
          unfold sq
          rw [mul_add (2 * L + R * dt) ((2 * C) * v0) (dt * i0),
              ← mul_assoc (2 * L + R * dt) (2 * C) v0,
              ← mul_assoc (2 * L + R * dt) dt i0,
              mul_add dt ((2 * dt) * V_drive - dt * v0) ((2 * L - R * dt) * i0),
              mul_sub dt ((2 * dt) * V_drive) (dt * v0),
              ← mul_assoc dt (2 * dt) V_drive,
              mul_comm dt (2 * dt), mul_assoc 2 dt dt,
              ← mul_assoc dt dt v0,
              ← mul_assoc dt (2 * L - R * dt) i0]
      _ = (((2 * L + R * dt) * (2 * C)) * v0 + ((2 * sq dt) * V_drive - (sq dt) * v0)) +
            (((2 * L + R * dt) * dt + dt * (2 * L - R * dt)) * i0) := by
          rw [add_add_add_comm, ← add_mul ((2 * L + R * dt) * dt) (dt * (2 * L - R * dt)) i0]
      _ = (((4 * L * C + 2 * R * C * dt) - sq dt) * v0 + (2 * sq dt) * V_drive) +
            (4 * L * dt) * i0 := by
          rw [hD_coe_base, h_i0_coeff, sub_mul (4 * L * C + 2 * R * C * dt) (sq dt) v0,
              sub_eq_add_neg ((2 * sq dt) * V_drive) (sq dt * v0),
              add_comm ((2 * sq dt) * V_drive) (-(sq dt * v0)),
              ← add_assoc ((4 * L * C + 2 * R * C * dt) * v0) (-(sq dt * v0)) ((2 * sq dt) * V_drive),
              ← sub_eq_add_neg]
      _ = (4 * L * C + 2 * R * C * dt - sq dt) * v0 + (4 * L * dt) * i0 + (2 * sq dt) * V_drive := by
          rw [add_assoc ((4 * L * C + 2 * R * C * dt - sq dt) * v0) ((2 * sq dt) * V_drive) ((4 * L * dt) * i0),
              add_comm ((2 * sq dt) * V_drive) ((4 * L * dt) * i0),
              ← add_assoc]
  · have h_elim_v :
        (2 * C) * (dt * v1 + (2 * L + R * dt) * i1) - dt * ((2 * C) * v1 - dt * i1) =
        m49_stepDenom R L C dt * i1 := by
      calc (2 * C) * (dt * v1 + (2 * L + R * dt) * i1) - dt * ((2 * C) * v1 - dt * i1)
        _ = (((2 * C) * dt) * v1 + ((2 * C) * (2 * L + R * dt)) * i1) -
              (((2 * C) * dt) * v1 - (sq dt) * i1) := by
            unfold sq
            rw [mul_add (2 * C) (dt * v1) ((2 * L + R * dt) * i1),
                mul_sub dt ((2 * C) * v1) (dt * i1),
                ← mul_assoc (2 * C) dt v1,
                ← mul_assoc (2 * C) (2 * L + R * dt) i1,
                ← mul_assoc dt (2 * C) v1, mul_comm dt (2 * C),
                ← mul_assoc dt dt i1]
        _ = (((2 * L + R * dt) * (2 * C)) + sq dt) * i1 := by
            rw [mul_comm (2 * C) (2 * L + R * dt), add_mul _ (sq dt) i1,
                sub_eq_add_neg _ (((2 * C) * dt) * v1 - (sq dt) * i1),
                neg_sub (((2 * C) * dt) * v1) ((sq dt) * i1),
                sub_eq_add_neg ((sq dt) * i1) (((2 * C) * dt) * v1),
                add_comm (((2 * C) * dt) * v1) (((2 * L + R * dt) * (2 * C)) * i1),
                add_add_add_comm,
                add_neg_cancel (((2 * C) * dt) * v1), add_zero]
        _ = m49_stepDenom R L C dt * i1 := by rw [hD_coe]
    rw [← h_elim_v, hC2, hL2]
    have h_2C_2dt : (2 * C) * (2 * dt) = 4 * C * dt := by
      calc (2 * C) * (2 * dt)
        _ = ((2 * 2) * C) * dt := by
            rw [mul_mul_mul_comm 2 C 2 dt, ← mul_assoc (2 * 2) C dt]
        _ = 4 * C * dt := by rw [← m49_four_eq_two_mul_two]
    have h_2C_dt_2 : (2 * C) * dt + dt * (2 * C) = 4 * C * dt := by
      rw [mul_comm dt (2 * C), ← m49_two_mul ((2 * C) * dt),
          ← mul_assoc 2 (2 * C) dt, ← mul_assoc 2 2 C, ← m49_four_eq_two_mul_two]
    have h_i0_c : (2 * C) * (2 * L - R * dt) - sq dt = 4 * L * C - 2 * R * C * dt - sq dt := by
      have h1 : (2 * C) * (2 * L) = 4 * L * C := by
        calc (2 * C) * (2 * L)
          _ = ((2 * 2) * L) * C := by
              rw [mul_comm (2 * C) (2 * L), mul_mul_mul_comm 2 L 2 C, ← mul_assoc (2 * 2) L C]
          _ = 4 * L * C := by rw [← m49_four_eq_two_mul_two]
      have h2 : (2 * C) * (R * dt) = 2 * R * C * dt := by
        calc (2 * C) * (R * dt)
          _ = ((2 * C) * R) * dt := (mul_assoc (2 * C) R dt).symm
          _ = ((2 * R) * C) * dt := by rw [mul_assoc 2 C R, mul_comm C R, ← mul_assoc 2 R C]
          _ = 2 * R * C * dt := rfl
      rw [mul_sub (2 * C) (2 * L) (R * dt), h1, h2]
    calc (2 * C) * ((2 * dt) * V_drive - dt * v0 + (2 * L - R * dt) * i0) -
           dt * ((2 * C) * v0 + dt * i0)
      _ = (((4 * C * dt) * V_drive - ((2 * C) * dt) * v0) + ((2 * C) * (2 * L - R * dt)) * i0) -
            ((dt * (2 * C)) * v0 + (sq dt) * i0) := by
          unfold sq
          rw [mul_add (2 * C) ((2 * dt) * V_drive - dt * v0) ((2 * L - R * dt) * i0),
              mul_sub (2 * C) ((2 * dt) * V_drive) (dt * v0),
              ← mul_assoc (2 * C) (2 * dt) V_drive, h_2C_2dt,
              ← mul_assoc (2 * C) dt v0,
              ← mul_assoc (2 * C) (2 * L - R * dt) i0,
              mul_add dt ((2 * C) * v0) (dt * i0),
              ← mul_assoc dt (2 * C) v0,
              ← mul_assoc dt dt i0]
      _ = ((4 * C * dt) * V_drive - (((2 * C) * dt + dt * (2 * C)) * v0)) +
            (((2 * C) * (2 * L - R * dt) - sq dt) * i0) := by
          rw [add_mul ((2 * C) * dt) (dt * (2 * C)) v0,
              sub_mul ((2 * C) * (2 * L - R * dt)) (sq dt) i0,
              sub_eq_add_neg _ ((dt * (2 * C)) * v0 + (sq dt) * i0),
              neg_add, add_add_add_comm,
              sub_eq_add_neg ((4 * C * dt) * V_drive) (((2 * C) * dt) * v0),
              add_assoc ((4 * C * dt) * V_drive) (-(((2 * C) * dt) * v0)) (-((dt * (2 * C)) * v0)),
              ← neg_add (((2 * C) * dt) * v0) ((dt * (2 * C)) * v0),
              ← sub_eq_add_neg, ← sub_eq_add_neg]
      _ = (4 * C * dt) * (V_drive - v0) + (4 * L * C - 2 * R * C * dt - sq dt) * i0 := by
          rw [h_2C_dt_2, ← mul_sub (4 * C * dt) V_drive v0, h_i0_c]

/-- Uniqueness: when `m49_stepDenom R L C dt ≠ 0`, any implicit-midpoint solution equals
    `(m49_nextV ..., m49_nextI ...)`. -/
theorem m49_rlc_step_unique {R L C dt V_drive v0 i0 v1 i1 : F}
    (hD : m49_stepDenom R L C dt ≠ 0)
    (h_step : m49_IsRLCMidpointStep R L C dt V_drive v0 i0 v1 i1) :
    v1 = m49_nextV R L C dt V_drive v0 i0 ∧
    i1 = m49_nextI R L C dt V_drive v0 i0 := by
  have h_sc := m49_rlc_step_scaled_equations h_step
  unfold m49_nextV m49_nextI
  exact ⟨(eq_div_iff_mul_eq hD).mpr h_sc.1, (eq_div_iff_mul_eq hD).mpr h_sc.2⟩

/-- Existence: when `m49_stepDenom R L C dt ≠ 0`, `(m49_nextV ..., m49_nextI ...)` satisfies
    both implicit-midpoint `R-L-C` branch equations identically. -/
theorem m49_rlc_step_exists {R L C dt V_drive v0 i0 : F}
    (hD : m49_stepDenom R L C dt ≠ 0) :
    m49_IsRLCMidpointStep R L C dt V_drive v0 i0
      (m49_nextV R L C dt V_drive v0 i0)
      (m49_nextI R L C dt V_drive v0 i0) := by
  let D : F := m49_stepDenom R L C dt
  let Nv : F := (4 * L * C + 2 * R * C * dt - sq dt) * v0 + (4 * L * dt) * i0 + (2 * sq dt) * V_drive
  let Ni : F := (4 * C * dt) * (V_drive - v0) + (4 * L * C - 2 * R * C * dt - sq dt) * i0
  let A : F := dt * (V_drive - v0) + (2 * L) * i0
  let B : F := (2 * C) * (V_drive - v0) - (2 * R * C + dt) * i0
  have h_Nv_sub : Nv - D * v0 = (2 * dt) * A := by
    dsimp [Nv, D, A]
    unfold m49_stepDenom
    have h_v0_diff :
        (4 * L * C + 2 * R * C * dt - sq dt) * v0 - (4 * L * C + 2 * R * C * dt + sq dt) * v0 =
        -((2 * sq dt) * v0) := by
      rw [← sub_mul _ _ v0]
      have h_c : (4 * L * C + 2 * R * C * dt - sq dt) - (4 * L * C + 2 * R * C * dt + sq dt) =
          -(2 * sq dt) := by
        rw [sub_eq_add_neg _ (4 * L * C + 2 * R * C * dt + sq dt),
            neg_add (4 * L * C + 2 * R * C * dt) (sq dt),
            sub_eq_add_neg (4 * L * C + 2 * R * C * dt) (sq dt),
            add_add_add_comm,
            add_neg_cancel (4 * L * C + 2 * R * C * dt), zero_add,
            ← neg_add (sq dt) (sq dt), ← m49_two_mul (sq dt)]
      rw [h_c, neg_mul]
    calc ((4 * L * C + 2 * R * C * dt - sq dt) * v0 + (4 * L * dt) * i0 + (2 * sq dt) * V_drive) -
           (4 * L * C + 2 * R * C * dt + sq dt) * v0
      _ = ((4 * L * C + 2 * R * C * dt - sq dt) * v0 - (4 * L * C + 2 * R * C * dt + sq dt) * v0) +
            ((2 * sq dt) * V_drive + (4 * L * dt) * i0) := by
          rw [add_comm ((4 * L * C + 2 * R * C * dt - sq dt) * v0 + (4 * L * dt) * i0) ((2 * sq dt) * V_drive),
              add_comm ((4 * L * C + 2 * R * C * dt - sq dt) * v0) ((4 * L * dt) * i0),
              ← add_assoc ((2 * sq dt) * V_drive) ((4 * L * dt) * i0) ((4 * L * C + 2 * R * C * dt - sq dt) * v0),
              sub_eq_add_neg _ ((4 * L * C + 2 * R * C * dt + sq dt) * v0),
              add_assoc ((2 * sq dt) * V_drive + (4 * L * dt) * i0),
              ← sub_eq_add_neg,
              add_comm ((2 * sq dt) * V_drive + (4 * L * dt) * i0)]
      _ = ((2 * sq dt) * V_drive - (2 * sq dt) * v0) + (4 * L * dt) * i0 := by
          rw [h_v0_diff, ← add_assoc, add_comm (-((2 * sq dt) * v0)) ((2 * sq dt) * V_drive),
              ← sub_eq_add_neg]
      _ = (2 * dt) * (dt * (V_drive - v0) + (2 * L) * i0) := by
          unfold sq
          have h2s : (2 * (dt * dt)) = (2 * dt) * dt := (mul_assoc 2 dt dt).symm
          have h4L : (4 * L * dt) = (2 * dt) * (2 * L) := by
            calc (4 * L) * dt
              _ = ((2 * 2) * L) * dt := by rw [m49_four_eq_two_mul_two]
              _ = (2 * (2 * L)) * dt := by rw [mul_assoc 2 2 L]
              _ = (2 * dt) * (2 * L) := by
                  rw [mul_assoc 2 (2 * L) dt, mul_comm (2 * L) dt, ← mul_assoc 2 dt (2 * L)]
          rw [← mul_sub (2 * (dt * dt)) V_drive v0, h2s, h4L,
              mul_assoc (2 * dt) dt (V_drive - v0),
              mul_assoc (2 * dt) (2 * L) i0,
              ← mul_add (2 * dt)]
  have h_Ni_add : D * i0 + Ni = (4 * C) * A := by
    dsimp [Ni, D, A]
    unfold m49_stepDenom
    have h_i0_sum :
        (4 * L * C + 2 * R * C * dt + sq dt) * i0 + (4 * L * C - 2 * R * C * dt - sq dt) * i0 =
        (4 * C) * ((2 * L) * i0) := by
      rw [← add_mul _ _ i0]
      have h_c : (4 * L * C + 2 * R * C * dt + sq dt) + (4 * L * C - 2 * R * C * dt - sq dt) =
          (4 * C) * (2 * L) := by
        have h_cancel1 :
            (4 * L * C + 2 * R * C * dt + sq dt) + (4 * L * C - 2 * R * C * dt - sq dt) =
            4 * L * C + 4 * L * C := by
          rw [sub_eq_add_neg (4 * L * C - 2 * R * C * dt) (sq dt),
              add_add_add_comm (4 * L * C + 2 * R * C * dt) (sq dt) (4 * L * C - 2 * R * C * dt) (-(sq dt)),
              add_neg_cancel (sq dt), add_zero,
              sub_eq_add_neg (4 * L * C) (2 * R * C * dt),
              add_add_add_comm (4 * L * C) (2 * R * C * dt) (4 * L * C) (-(2 * R * C * dt)),
              add_neg_cancel (2 * R * C * dt), add_zero]
        rw [h_cancel1, ← m49_two_mul (4 * L * C)]
        calc 2 * ((4 * L) * C)
          _ = (2 * (4 * L)) * C := (mul_assoc 2 (4 * L) C).symm
          _ = ((2 * L) * 4) * C := by rw [mul_comm 4 L, mul_assoc 2 L 4]
          _ = (2 * L) * (4 * C) := mul_assoc (2 * L) 4 C
          _ = (4 * C) * (2 * L) := mul_comm (2 * L) (4 * C)
      rw [h_c, mul_assoc (4 * C) (2 * L) i0]
    calc (4 * L * C + 2 * R * C * dt + sq dt) * i0 +
           ((4 * C * dt) * (V_drive - v0) + (4 * L * C - 2 * R * C * dt - sq dt) * i0)
      _ = (4 * C * dt) * (V_drive - v0) +
            ((4 * L * C + 2 * R * C * dt + sq dt) * i0 + (4 * L * C - 2 * R * C * dt - sq dt) * i0) := by
          rw [add_comm ((4 * C * dt) * (V_drive - v0)) _, ← add_assoc,
              add_comm _ ((4 * C * dt) * (V_drive - v0))]
      _ = (4 * C) * (dt * (V_drive - v0) + (2 * L) * i0) := by
          rw [h_i0_sum, mul_assoc (4 * C) dt (V_drive - v0), ← mul_add (4 * C)]
  have h_Ni_sub : Ni - D * i0 = (2 * dt) * B := by
    dsimp [Ni, D, B]
    unfold m49_stepDenom
    have h_i0_diff :
        (4 * L * C - 2 * R * C * dt - sq dt) * i0 - (4 * L * C + 2 * R * C * dt + sq dt) * i0 =
        -((2 * dt) * ((2 * R * C + dt) * i0)) := by
      rw [← sub_mul _ _ i0]
      have h_c : (4 * L * C - 2 * R * C * dt - sq dt) - (4 * L * C + 2 * R * C * dt + sq dt) =
          -((2 * dt) * (2 * R * C + dt)) := by
        have h_s :
            (4 * L * C - 2 * R * C * dt - sq dt) - (4 * L * C + 2 * R * C * dt + sq dt) =
            -(2 * (2 * R * C * dt + sq dt)) := by
          rw [sub_eq_add_neg (4 * L * C - 2 * R * C * dt) (sq dt),
              sub_eq_add_neg (4 * L * C) (2 * R * C * dt),
              add_assoc (4 * L * C) (-(2 * R * C * dt)) (-(sq dt)),
              ← neg_add (2 * R * C * dt) (sq dt),
              add_assoc (4 * L * C) (2 * R * C * dt) (sq dt),
              sub_eq_add_neg _ (4 * L * C + (2 * R * C * dt + sq dt)),
              neg_add (4 * L * C) (2 * R * C * dt + sq dt),
              add_add_add_comm,
              add_neg_cancel (4 * L * C), zero_add,
              ← neg_add (2 * R * C * dt + sq dt) (2 * R * C * dt + sq dt),
              ← m49_two_mul (2 * R * C * dt + sq dt)]
        rw [h_s]
        apply congrArg Neg.neg
        unfold sq
        rw [← add_mul (2 * R * C) dt dt,
            mul_comm (2 * R * C + dt) dt,
            ← mul_assoc 2 dt (2 * R * C + dt)]
      rw [h_c, neg_mul, mul_assoc (2 * dt) (2 * R * C + dt) i0]
    have h_4Cd : (4 * C * dt) = (2 * dt) * (2 * C) := by
      calc (4 * C) * dt
        _ = ((2 * 2) * C) * dt := by rw [m49_four_eq_two_mul_two]
        _ = (2 * (2 * C)) * dt := by rw [mul_assoc 2 2 C]
        _ = (2 * dt) * (2 * C) := by
            rw [mul_assoc 2 (2 * C) dt, mul_comm (2 * C) dt, ← mul_assoc 2 dt (2 * C)]
    calc ((4 * C * dt) * (V_drive - v0) + (4 * L * C - 2 * R * C * dt - sq dt) * i0) -
           (4 * L * C + 2 * R * C * dt + sq dt) * i0
      _ = (4 * C * dt) * (V_drive - v0) +
            ((4 * L * C - 2 * R * C * dt - sq dt) * i0 - (4 * L * C + 2 * R * C * dt + sq dt) * i0) := by
          rw [sub_eq_add_neg, add_assoc, ← sub_eq_add_neg]
      _ = (2 * dt) * ((2 * C) * (V_drive - v0)) - (2 * dt) * ((2 * R * C + dt) * i0) := by
          rw [h_i0_diff, ← sub_eq_add_neg, h_4Cd, mul_assoc (2 * dt) (2 * C) (V_drive - v0)]
      _ = (2 * dt) * ((2 * C) * (V_drive - v0) - (2 * R * C + dt) * i0) :=
          (mul_sub (2 * dt) _ _).symm
  have h_ind_num : 2 * D * V_drive - (D * v0 + Nv) - R * (D * i0 + Ni) = (4 * L) * B := by
    have h_Dv_add : D * v0 + Nv = (2 * (4 * L * C + 2 * R * C * dt)) * v0 +
        (4 * L * dt) * i0 + (2 * sq dt) * V_drive := by
      dsimp [D, Nv]
      unfold m49_stepDenom
      have h_v0_s :
          (4 * L * C + 2 * R * C * dt + sq dt) * v0 + (4 * L * C + 2 * R * C * dt - sq dt) * v0 =
          (2 * (4 * L * C + 2 * R * C * dt)) * v0 := by
        rw [← add_mul _ _ v0, sub_eq_add_neg (4 * L * C + 2 * R * C * dt) (sq dt),
            add_add_add_comm, add_neg_cancel (sq dt), add_zero, ← m49_two_mul]
      rw [← add_assoc ((4 * L * C + 2 * R * C * dt + sq dt) * v0) _ ((2 * sq dt) * V_drive),
          ← add_assoc ((4 * L * C + 2 * R * C * dt + sq dt) * v0) _ ((4 * L * dt) * i0),
          h_v0_s]
    have h_2DV_sub :
        2 * D * V_drive - (D * v0 + Nv) =
        (2 * (4 * L * C + 2 * R * C * dt)) * (V_drive - v0) - (4 * L * dt) * i0 := by
      rw [h_Dv_add]
      dsimp [D]
      unfold m49_stepDenom
      have h_2D : 2 * (4 * L * C + 2 * R * C * dt + sq dt) * V_drive =
          (2 * (4 * L * C + 2 * R * C * dt)) * V_drive + (2 * sq dt) * V_drive := by
        rw [mul_add 2 (4 * L * C + 2 * R * C * dt) (sq dt), add_mul]
      rw [h_2D, m49_add_sub_add_right,
          sub_eq_add_neg _ ((2 * (4 * L * C + 2 * R * C * dt)) * v0 + (4 * L * dt) * i0),
          neg_add, ← add_assoc, ← sub_eq_add_neg, ← sub_eq_add_neg,
          ← mul_sub (2 * (4 * L * C + 2 * R * C * dt)) V_drive v0]
    rw [h_2DV_sub, h_Ni_add]
    dsimp [A, B]
    have h_R4C : R * ((4 * C) * (dt * (V_drive - v0) + (2 * L) * i0)) =
        (2 * (2 * R * C * dt)) * (V_drive - v0) + ((4 * L) * (2 * R * C)) * i0 := by
      have h_c1 : R * ((4 * C) * dt) = 2 * (2 * R * C * dt) := by
        calc R * ((4 * C) * dt)
          _ = (4 * (R * C)) * dt := by
              rw [← mul_assoc R (4 * C) dt, mul_comm R (4 * C),
                  mul_assoc 4 C R, mul_comm C R]
          _ = ((2 * 2) * (R * C)) * dt := by rw [m49_four_eq_two_mul_two]
          _ = 2 * (2 * R * C * dt) := by
              rw [mul_assoc 2 2 (R * C), mul_assoc 2 (2 * (R * C)) dt,
                  ← mul_assoc 2 R C]
      have h_c2 : R * ((4 * C) * (2 * L)) = (4 * L) * (2 * R * C) := by
        have h_swap : (4 * C) * (2 * L) = (4 * L) * (2 * C) := by
          rw [mul_comm 2 L, mul_mul_mul_comm 4 C L 2, mul_comm C 2]
        rw [h_swap, ← mul_assoc R (4 * L) (2 * C), mul_comm R (4 * L),
            mul_assoc (4 * L) R (2 * C), ← mul_assoc R 2 C, mul_comm R 2]
      rw [mul_add (4 * C) (dt * (V_drive - v0)) ((2 * L) * i0),
          mul_add R _ _,
          ← mul_assoc (4 * C) dt (V_drive - v0),
          ← mul_assoc R ((4 * C) * dt) (V_drive - v0), h_c1,
          ← mul_assoc (4 * C) (2 * L) i0,
          ← mul_assoc R ((4 * C) * (2 * L)) i0, h_c2]
    rw [h_R4C]
    have h_v_rem :
        (2 * (4 * L * C + 2 * R * C * dt)) * (V_drive - v0) - (2 * (2 * R * C * dt)) * (V_drive - v0) =
        (4 * L) * ((2 * C) * (V_drive - v0)) := by
      rw [mul_add 2 (4 * L * C) (2 * R * C * dt), add_mul, add_sub_cancel]
      calc (2 * ((4 * L) * C)) * (V_drive - v0)
        _ = ((4 * L) * (2 * C)) * (V_drive - v0) := by
            rw [← mul_assoc 2 (4 * L) C, mul_comm 2 (4 * L), mul_assoc (4 * L) 2 C]
        _ = (4 * L) * ((2 * C) * (V_drive - v0)) := mul_assoc (4 * L) (2 * C) (V_drive - v0)
    have h_i_rem :
        (4 * L * dt) * i0 + ((4 * L) * (2 * R * C)) * i0 = (4 * L) * ((2 * R * C + dt) * i0) := by
      rw [add_comm ((4 * L * dt) * i0),
          mul_assoc (4 * L) (2 * R * C) i0,
          mul_assoc (4 * L) dt i0,
          ← mul_add (4 * L), ← add_mul (2 * R * C) dt i0]
    calc ((2 * (4 * L * C + 2 * R * C * dt)) * (V_drive - v0) - (4 * L * dt) * i0) -
           ((2 * (2 * R * C * dt)) * (V_drive - v0) + ((4 * L) * (2 * R * C)) * i0)
      _ = ((2 * (4 * L * C + 2 * R * C * dt)) * (V_drive - v0) - (2 * (2 * R * C * dt)) * (V_drive - v0)) -
            ((4 * L * dt) * i0 + ((4 * L) * (2 * R * C)) * i0) := by
          rw [sub_eq_add_neg _ ((4 * L * dt) * i0),
              sub_eq_add_neg _ ((2 * (2 * R * C * dt)) * (V_drive - v0) + ((4 * L) * (2 * R * C)) * i0),
              neg_add, add_add_add_comm,
              ← neg_add ((4 * L * dt) * i0) (((4 * L) * (2 * R * C)) * i0),
              ← sub_eq_add_neg, ← sub_eq_add_neg]
      _ = (4 * L) * ((2 * C) * (V_drive - v0)) - (4 * L) * ((2 * R * C + dt) * i0) := by
          rw [h_v_rem, h_i_rem]
      _ = (4 * L) * ((2 * C) * (V_drive - v0) - (2 * R * C + dt) * i0) :=
          (mul_sub (4 * L) _ _).symm
  have h2D : 2 * D ≠ 0 := mul_ne_zero two_ne_zero hD
  refine ⟨?_, ?_⟩
  · show C * (Nv / D - v0) = dt * ((i0 + Ni / D) / 2)
    apply eq_of_mul_right_cancel h2D
    have h_lhs : (C * (Nv / D - v0)) * (2 * D) = (4 * C * dt) * A := by
      have h1 : (Nv / D - v0) * D = Nv - D * v0 := by
        rw [sub_mul, div_mul_cancel Nv hD, mul_comm v0 D]
      calc (C * (Nv / D - v0)) * (2 * D)
        _ = (2 * C) * ((Nv / D - v0) * D) := by
            rw [mul_comm 2 D, ← mul_assoc (C * (Nv / D - v0)) D 2,
                mul_assoc C (Nv / D - v0) D, mul_comm (C * ((Nv / D - v0) * D)) 2,
                ← mul_assoc 2 C ((Nv / D - v0) * D)]
        _ = (2 * C) * ((2 * dt) * A) := by rw [h1, h_Nv_sub]
        _ = (4 * C * dt) * A := by
            rw [← mul_assoc (2 * C) (2 * dt) A,
                mul_mul_mul_comm 2 C 2 dt, ← m49_four_eq_two_mul_two,
                ← mul_assoc 4 C dt]
    have h_rhs : (dt * ((i0 + Ni / D) / 2)) * (2 * D) = (4 * C * dt) * A := by
      have h2 : (i0 + Ni / D) * D = D * i0 + Ni := by
        rw [add_mul, div_mul_cancel Ni hD, mul_comm i0 D]
      calc (dt * ((i0 + Ni / D) / 2)) * (2 * D)
        _ = dt * ((((i0 + Ni / D) / 2) * 2) * D) := by
            rw [mul_assoc dt ((i0 + Ni / D) / 2) (2 * D),
                ← mul_assoc ((i0 + Ni / D) / 2) 2 D]
        _ = dt * ((4 * C) * A) := by
            rw [div_mul_cancel (i0 + Ni / D) two_ne_zero, h2, h_Ni_add]
        _ = (4 * C * dt) * A := by
            rw [← mul_assoc dt (4 * C) A, mul_comm dt (4 * C)]
    exact h_lhs.trans h_rhs.symm
  · show L * (Ni / D - i0) = dt * (V_drive - (v0 + Nv / D) / 2 - R * ((i0 + Ni / D) / 2))
    apply eq_of_mul_right_cancel h2D
    have h_lhs : (L * (Ni / D - i0)) * (2 * D) = (4 * L * dt) * B := by
      have h1 : (Ni / D - i0) * D = Ni - D * i0 := by
        rw [sub_mul, div_mul_cancel Ni hD, mul_comm i0 D]
      calc (L * (Ni / D - i0)) * (2 * D)
        _ = (2 * L) * ((Ni / D - i0) * D) := by
            rw [mul_comm 2 D, ← mul_assoc (L * (Ni / D - i0)) D 2,
                mul_assoc L (Ni / D - i0) D, mul_comm (L * ((Ni / D - i0) * D)) 2,
                ← mul_assoc 2 L ((Ni / D - i0) * D)]
        _ = (2 * L) * ((2 * dt) * B) := by rw [h1, h_Ni_sub]
        _ = (4 * L * dt) * B := by
            rw [← mul_assoc (2 * L) (2 * dt) B,
                mul_mul_mul_comm 2 L 2 dt, ← m49_four_eq_two_mul_two,
                ← mul_assoc 4 L dt]
    have h_rhs : (dt * (V_drive - (v0 + Nv / D) / 2 - R * ((i0 + Ni / D) / 2))) * (2 * D) =
        (4 * L * dt) * B := by
      have hv_sum : (v0 + Nv / D) * D = D * v0 + Nv := by
        rw [add_mul, div_mul_cancel Nv hD, mul_comm v0 D]
      have hi_sum : (i0 + Ni / D) * D = D * i0 + Ni := by
        rw [add_mul, div_mul_cancel Ni hD, mul_comm i0 D]
      have h_inner :
          (V_drive - (v0 + Nv / D) / 2 - R * ((i0 + Ni / D) / 2)) * (2 * D) =
          2 * D * V_drive - (D * v0 + Nv) - R * (D * i0 + Ni) := by
        calc (V_drive - (v0 + Nv / D) / 2 - R * ((i0 + Ni / D) / 2)) * (2 * D)
          _ = (V_drive - (v0 + Nv / D) / 2) * (2 * D) -
                (R * ((i0 + Ni / D) / 2)) * (2 * D) := sub_mul _ _ (2 * D)
          _ = (V_drive * (2 * D) - ((v0 + Nv / D) / 2) * (2 * D)) -
                R * (((i0 + Ni / D) / 2) * (2 * D)) := by
              rw [sub_mul V_drive ((v0 + Nv / D) / 2) (2 * D),
                  mul_assoc R ((i0 + Ni / D) / 2) (2 * D)]
          _ = (2 * D * V_drive - (((v0 + Nv / D) / 2) * 2) * D) -
                R * ((((i0 + Ni / D) / 2) * 2) * D) := by
              rw [mul_comm V_drive (2 * D),
                  ← mul_assoc ((v0 + Nv / D) / 2) 2 D,
                  ← mul_assoc ((i0 + Ni / D) / 2) 2 D]
          _ = 2 * D * V_drive - (D * v0 + Nv) - R * (D * i0 + Ni) := by
              rw [div_mul_cancel (v0 + Nv / D) two_ne_zero, hv_sum,
                  div_mul_cancel (i0 + Ni / D) two_ne_zero, hi_sum]
      calc (dt * (V_drive - (v0 + Nv / D) / 2 - R * ((i0 + Ni / D) / 2))) * (2 * D)
        _ = dt * ((V_drive - (v0 + Nv / D) / 2 - R * ((i0 + Ni / D) / 2)) * (2 * D)) :=
            mul_assoc dt _ (2 * D)
        _ = dt * ((4 * L) * B) := by rw [h_inner, h_ind_num]
        _ = (4 * L * dt) * B := by
            rw [← mul_assoc dt (4 * L) B, mul_comm dt (4 * L)]
    exact h_lhs.trans h_rhs.symm

/-- Exact equivalence between the implicit-midpoint `R-L-C` branch equations and the closed-form
    rational transition map `(m49_nextV, m49_nextI)`. -/
theorem m49_rlc_step_iff {R L C dt V_drive v0 i0 v1 i1 : F}
    (hD : m49_stepDenom R L C dt ≠ 0) :
    m49_IsRLCMidpointStep R L C dt V_drive v0 i0 v1 i1 ↔
      (v1 = m49_nextV R L C dt V_drive v0 i0 ∧
       i1 = m49_nextI R L C dt V_drive v0 i0) := by
  constructor
  · exact m49_rlc_step_unique hD
  · intro h
    rw [h.1, h.2]
    exact m49_rlc_step_exists hD

/-- Closed-form two-step trajectory from rest `(v₀ = 0, i₀ = 0)` under constant drive `V_drv`
    for arbitrary `(R, L, C, dt)` with `D = m49_stepDenom R L C dt ≠ 0`:
    - Step 1: `v₁ = (2 · dt² · V_drv) / D`, `i₁ = (4 · C · dt · V_drv) / D`
    - Step 2: `v₂ = (4 · dt² · (2 · (4·L·C) + 2·R·C·dt) · V_drv) / D²`,
              `i₂ = (2 · (4 · C · dt) · (4·L·C - dt²) · V_drv) / D²`. -/
theorem m49_two_steps_const_drive_from_zero {R L C dt V_drv v1 i1 v2 i2 : F}
    (hD : m49_stepDenom R L C dt ≠ 0)
    (h1 : m49_IsRLCMidpointStep R L C dt V_drv 0 0 v1 i1)
    (h2 : m49_IsRLCMidpointStep R L C dt V_drv v1 i1 v2 i2) :
    v1 = (2 * sq dt * V_drv) / m49_stepDenom R L C dt ∧
    i1 = (4 * C * dt * V_drv) / m49_stepDenom R L C dt ∧
    v2 = (4 * sq dt * (2 * (4 * L * C) + 2 * R * C * dt) * V_drv) /
          sq (m49_stepDenom R L C dt) ∧
    i2 = (2 * (4 * C * dt) * (4 * L * C - sq dt) * V_drv) /
          sq (m49_stepDenom R L C dt) := by
  let D : F := m49_stepDenom R L C dt
  let p : F := 4 * L * C
  let q : F := 2 * R * C * dt
  let s : F := sq dt
  have h1_u := m49_rlc_step_unique hD h1
  have hv1 : v1 = (2 * s * V_drv) / D := by
    rw [h1_u.1]
    unfold m49_nextV
    rw [mul_zero, mul_zero, add_zero, zero_add]
  have hi1 : i1 = (4 * C * dt * V_drv) / D := by
    rw [h1_u.2]
    unfold m49_nextI
    rw [sub_zero, mul_zero, add_zero]
  have h2_sc := m49_rlc_step_scaled_equations h2
  have hD_sq_nz : sq D ≠ 0 := by
    unfold sq
    exact mul_ne_zero hD hD
  have h_4Ld_4Cd : (4 * L * dt) * (4 * C * dt * V_drv) = (4 * p * s) * V_drv := by
    dsimp [p, s]
    unfold sq
    calc (4 * L * dt) * (4 * C * dt * V_drv)
      _ = ((4 * L * dt) * (4 * C * dt)) * V_drv := (mul_assoc _ _ V_drv).symm
      _ = ((4 * (4 * L * C)) * (dt * dt)) * V_drv := by
          have h_in : (4 * L * dt) * (4 * C * dt) = (4 * (4 * L * C)) * (dt * dt) := by
            rw [mul_mul_mul_comm (4 * L) dt (4 * C) dt]
            exact congrArg (fun x => x * (dt * dt)) (by
              calc (4 * L) * (4 * C)
                _ = 4 * (L * (4 * C)) := mul_assoc 4 L (4 * C)
                _ = 4 * ((4 * L) * C) := by rw [← mul_assoc L 4 C, mul_comm L 4])
          exact congrArg (fun x => x * V_drv) h_in
  have hv2_scaled : sq D * v2 = (4 * s * (2 * p + q)) * V_drv := by
    have hm : (D * v2) * D =
        ((p + q - s) * v1 + (4 * L * dt) * i1 + (2 * s) * V_drv) * D :=
      congrArg (fun x => x * D) h2_sc.1
    have h_lhs : (D * v2) * D = sq D * v2 := by
      unfold sq
      rw [mul_comm D v2, mul_assoc v2 D D, mul_comm v2 (D * D)]
    rw [h_lhs, hv1, hi1] at hm
    have h_rhs :
        ((p + q - s) * ((2 * s * V_drv) / D) +
          (4 * L * dt) * ((4 * C * dt * V_drv) / D) + (2 * s) * V_drv) * D =
        (4 * s * (2 * p + q)) * V_drv := by
      rw [add_mul, add_mul,
          mul_assoc (p + q - s) ((2 * s * V_drv) / D) D,
          div_mul_cancel (2 * s * V_drv) hD,
          mul_assoc (4 * L * dt) ((4 * C * dt * V_drv) / D) D,
          div_mul_cancel (4 * C * dt * V_drv) hD,
          h_4Ld_4Cd]
      have h_D_def : D = p + q + s := rfl
      rw [h_D_def]
      calc (p + q - s) * (2 * s * V_drv) + (4 * p * s) * V_drv + ((2 * s) * V_drv) * (p + q + s)
        _ = (((p + q - s) * (2 * s)) + 4 * p * s + (2 * s) * (p + q + s)) * V_drv := by
            rw [← mul_assoc (p + q - s) (2 * s) V_drv,
                mul_comm ((2 * s) * V_drv) (p + q + s),
                ← mul_assoc (p + q + s) (2 * s) V_drv,
                mul_comm (p + q + s) (2 * s),
                ← add_mul, ← add_mul]
        _ = (4 * s * (2 * p + q)) * V_drv := by
            have h_poly :
                (p + q - s) * (2 * s) + 4 * p * s + (2 * s) * (p + q + s) =
                4 * s * (2 * p + q) := by
              rw [mul_comm (2 * s) (p + q + s),
                  add_comm ((p + q - s) * (2 * s) + 4 * p * s) ((p + q + s) * (2 * s)),
                  ← add_assoc ((p + q + s) * (2 * s)) ((p + q - s) * (2 * s)) (4 * p * s),
                  ← add_mul (p + q + s) (p + q - s) (2 * s)]
              have h_pqs : (p + q + s) + (p + q - s) = 2 * (p + q) := by
                rw [sub_eq_add_neg (p + q) s, add_add_add_comm,
                    add_neg_cancel s, add_zero, ← m49_two_mul (p + q)]
              rw [h_pqs]
              calc (2 * (p + q)) * (2 * s) + 4 * p * s
                _ = (4 * s) * (p + q) + (4 * s) * p := by
                    have h1 : (2 * (p + q)) * (2 * s) = (4 * s) * (p + q) := by
                      rw [mul_mul_mul_comm 2 (p + q) 2 s, ← m49_four_eq_two_mul_two,
                          mul_comm (p + q) s, ← mul_assoc 4 s (p + q)]
                    have h2 : 4 * p * s = (4 * s) * p := by
                      rw [mul_assoc 4 p s, mul_comm p s, ← mul_assoc 4 s p]
                    rw [h1, h2]
                _ = (4 * s) * ((p + q) + p) := (mul_add (4 * s) (p + q) p).symm
                _ = (4 * s) * (2 * p + q) := by
                    rw [add_comm (p + q) p, ← add_assoc p p q, ← m49_two_mul p]
            rw [h_poly]
    exact hm.trans h_rhs
  have hi2_scaled : sq D * i2 = (2 * (4 * C * dt) * (p - s)) * V_drv := by
    have hm : (D * i2) * D =
        ((4 * C * dt) * (V_drv - v1) + (p - q - s) * i1) * D :=
      congrArg (fun x => x * D) h2_sc.2
    have h_lhs : (D * i2) * D = sq D * i2 := by
      unfold sq
      rw [mul_comm D i2, mul_assoc i2 D D, mul_comm i2 (D * D)]
    rw [h_lhs, hv1, hi1] at hm
    have h_rhs :
        ((4 * C * dt) * (V_drv - (2 * s * V_drv) / D) +
          (p - q - s) * ((4 * C * dt * V_drv) / D)) * D =
        (2 * (4 * C * dt) * (p - s)) * V_drv := by
      have h_vsub : (V_drv - (2 * s * V_drv) / D) * D = (D - 2 * s) * V_drv := by
        rw [sub_mul, div_mul_cancel (2 * s * V_drv) hD, mul_comm V_drv D, ← sub_mul D (2 * s) V_drv]
      rw [add_mul,
          mul_assoc (4 * C * dt) (V_drv - (2 * s * V_drv) / D) D, h_vsub,
          mul_assoc (p - q - s) ((4 * C * dt * V_drv) / D) D,
          div_mul_cancel (4 * C * dt * V_drv) hD]
      have h_D_def : D = p + q + s := rfl
      rw [h_D_def]
      have h_sum_c : (p + q + s - 2 * s) + (p - q - s) = 2 * (p - s) := by
        have h_a : p + q + s - 2 * s = (p - s) + q := by
          rw [m49_two_mul s, sub_eq_add_neg (p + q + s) (s + s), neg_add,
              ← add_assoc (p + q + s) (-s) (-s),
              add_assoc (p + q) s (-s), add_neg_cancel s, add_zero,
              add_comm p q, add_assoc q p (-s), ← sub_eq_add_neg p s, add_comm q (p - s)]
        have h_b : p - q - s = (p - s) - q := by
          rw [sub_eq_add_neg (p - q) s, sub_eq_add_neg p q,
              add_assoc p (-q) (-s), add_comm (-q) (-s), ← add_assoc p (-s) (-q),
              ← sub_eq_add_neg p s, ← sub_eq_add_neg (p - s) q]
        rw [h_a, h_b, sub_eq_add_neg (p - s) q, add_add_add_comm,
            add_neg_cancel q, add_zero, ← m49_two_mul (p - s)]
      calc (4 * C * dt) * ((p + q + s - 2 * s) * V_drv) + (p - q - s) * ((4 * C * dt) * V_drv)
        _ = ((4 * C * dt) * ((p + q + s - 2 * s) + (p - q - s))) * V_drv := by
            rw [← mul_assoc (4 * C * dt) (p + q + s - 2 * s) V_drv,
                ← mul_assoc (p - q - s) (4 * C * dt) V_drv,
                mul_comm (p - q - s) (4 * C * dt),
                ← add_mul, ← mul_add (4 * C * dt)]
        _ = (2 * (4 * C * dt) * (p - s)) * V_drv := by
            rw [h_sum_c, ← mul_assoc (4 * C * dt) 2 (p - s), mul_comm (4 * C * dt) 2]
    exact hm.trans h_rhs
  exact ⟨hv1, hi1,
    (eq_div_iff_mul_eq hD_sq_nz).mpr hv2_scaled,
    (eq_div_iff_mul_eq hD_sq_nz).mpr hi2_scaled⟩

/-- Specialization of `m49_two_steps_const_drive_from_zero` at resonant self-timing `dt² = 4·L·C`:
    since `D = 8·L·C + 2·R·C·dt = 2·dt·(dt + R·C)`, ANY constant drive `V_drv` over 2 resonant steps
    yields `v₁ = (V_drv · dt) / (dt + R · C)`, `i₁ = (2 · C · V_drv) / (dt + R · C)`,
    `v₂ = (2 · V_drv · dt) / (dt + R · C)`, and **identically zero** terminal current `i₂ = 0`! -/
theorem m49_resonant_two_steps_const_drive {R L C dt V_drv v1 i1 v2 i2 : F}
    (hR : (0 : F) ≤ R) (hL : (0 : F) < L) (hC : (0 : F) < C) (hdt : (0 : F) < dt)
    (h_res : sq dt = 4 * L * C)
    (h1 : m49_IsRLCMidpointStep R L C dt V_drv 0 0 v1 i1)
    (h2 : m49_IsRLCMidpointStep R L C dt V_drv v1 i1 v2 i2) :
    v1 = (V_drv * dt) / (dt + R * C) ∧
    i1 = (2 * C * V_drv) / (dt + R * C) ∧
    v2 = (2 * V_drv * dt) / (dt + R * C) ∧
    i2 = 0 := by
  have hD_pos : (0 : F) < m49_stepDenom R L C dt := m49_stepDenom_pos hR hL hC hdt
  have hD_nz : m49_stepDenom R L C dt ≠ 0 := ne_of_gt hD_pos
  have h_gen := m49_two_steps_const_drive_from_zero hD_nz h1 h2
  have hw_pos : (0 : F) < dt + R * C :=
    add_pos_of_pos_of_nonneg hdt (mul_nonneg hR (le_of_lt hC))
  have hw_nz : dt + R * C ≠ 0 := ne_of_gt hw_pos
  have hdt_nz : dt ≠ 0 := ne_of_gt hdt
  have h2dt_nz : 2 * dt ≠ 0 := mul_ne_zero two_ne_zero hdt_nz
  have hD_factor : m49_stepDenom R L C dt = (2 * dt) * (dt + R * C) := by
    unfold m49_stepDenom
    rw [← h_res]
    unfold sq
    calc dt * dt + 2 * R * C * dt + dt * dt
      _ = (dt * dt + dt * dt) + 2 * R * C * dt := by
          rw [add_assoc (dt * dt) (2 * R * C * dt) (dt * dt),
              add_comm (2 * R * C * dt) (dt * dt),
              ← add_assoc]
      _ = (2 * dt) * dt + (2 * dt) * (R * C) := by
          rw [← m49_two_mul (dt * dt), ← mul_assoc 2 dt dt]
          have h_rc : 2 * R * C * dt = (2 * dt) * (R * C) := by
            calc ((2 * R) * C) * dt
              _ = (2 * (R * C)) * dt := by rw [mul_assoc 2 R C]
              _ = (2 * dt) * (R * C) := by
                  rw [mul_assoc 2 (R * C) dt, mul_comm (R * C) dt, ← mul_assoc 2 dt (R * C)]
          rw [h_rc]
      _ = (2 * dt) * (dt + R * C) := (mul_add (2 * dt) dt (R * C)).symm
  have hv1 : v1 = (V_drv * dt) / (dt + R * C) := by
    rw [h_gen.1, hD_factor]
    unfold sq
    have h_num : 2 * (dt * dt) * V_drv = (2 * dt) * (V_drv * dt) := by
      rw [← mul_assoc 2 dt dt, mul_assoc (2 * dt) dt V_drv, mul_comm dt V_drv]
    rw [h_num]
    exact m49_mul_div_mul_left h2dt_nz hw_nz
  have hi1 : i1 = (2 * C * V_drv) / (dt + R * C) := by
    rw [h_gen.2.1, hD_factor]
    have h_num : 4 * C * dt * V_drv = (2 * dt) * (2 * C * V_drv) := by
      calc ((4 * C) * dt) * V_drv
        _ = (((2 * 2) * C) * dt) * V_drv := by rw [m49_four_eq_two_mul_two]
        _ = ((2 * dt) * (2 * C)) * V_drv := by
            rw [mul_assoc 2 2 C, mul_assoc 2 (2 * C) dt,
                mul_comm (2 * C) dt, ← mul_assoc 2 dt (2 * C)]
        _ = (2 * dt) * (2 * C * V_drv) := mul_assoc (2 * dt) (2 * C) V_drv
    rw [h_num]
    exact m49_mul_div_mul_left h2dt_nz hw_nz
  have hv2 : v2 = (2 * V_drv * dt) / (dt + R * C) := by
    rw [h_gen.2.2.1]
    have h2pq : 2 * (4 * L * C) + 2 * R * C * dt = m49_stepDenom R L C dt := by
      unfold m49_stepDenom
      calc 2 * (4 * L * C) + 2 * R * C * dt
        _ = (4 * L * C + 4 * L * C) + 2 * R * C * dt := by rw [m49_two_mul]
        _ = 4 * L * C + (4 * L * C + 2 * R * C * dt) := add_assoc _ _ _
        _ = 4 * L * C + (2 * R * C * dt + 4 * L * C) :=
            congrArg (fun x => 4 * L * C + x) (add_comm (4 * L * C) (2 * R * C * dt))
        _ = (4 * L * C + 2 * R * C * dt) + 4 * L * C := (add_assoc _ _ _).symm
        _ = 4 * L * C + 2 * R * C * dt + sq dt :=
            congrArg (fun x => (4 * L * C + 2 * R * C * dt) + x) h_res.symm
    rw [h2pq]
    unfold sq
    have h_num :
        4 * (dt * dt) * m49_stepDenom R L C dt * V_drv =
        (m49_stepDenom R L C dt * (2 * dt)) * (2 * V_drv * dt) := by
      calc ((4 * (dt * dt)) * m49_stepDenom R L C dt) * V_drv
        _ = m49_stepDenom R L C dt * ((4 * (dt * dt)) * V_drv) := by
            rw [mul_comm (4 * (dt * dt)) (m49_stepDenom R L C dt), mul_assoc]
        _ = m49_stepDenom R L C dt * ((2 * dt) * (2 * V_drv * dt)) := by
            have h4 : (4 * (dt * dt)) * V_drv = (2 * dt) * (2 * V_drv * dt) := by
              rw [m49_four_eq_two_mul_two, mul_mul_mul_comm 2 2 dt dt,
                  mul_assoc (2 * dt) (2 * dt) V_drv]
              apply congrArg (fun x => (2 * dt) * x)
              rw [mul_comm (2 * dt) V_drv, ← mul_assoc V_drv 2 dt, mul_comm V_drv 2]
            rw [h4]
        _ = (m49_stepDenom R L C dt * (2 * dt)) * (2 * V_drv * dt) :=
            (mul_assoc _ (2 * dt) _).symm
    have h_den :
        m49_stepDenom R L C dt * m49_stepDenom R L C dt =
        (m49_stepDenom R L C dt * (2 * dt)) * (dt + R * C) := by
      calc m49_stepDenom R L C dt * m49_stepDenom R L C dt
        _ = m49_stepDenom R L C dt * ((2 * dt) * (dt + R * C)) :=
            congrArg (fun x => m49_stepDenom R L C dt * x) hD_factor
        _ = (m49_stepDenom R L C dt * (2 * dt)) * (dt + R * C) :=
            (mul_assoc _ (2 * dt) _).symm
    rw [h_num, h_den]
    exact m49_mul_div_mul_left (mul_ne_zero hD_nz h2dt_nz) hw_nz
  have hi2 : i2 = 0 := by
    rw [h_gen.2.2.2, ← h_res, sub_self, mul_zero, zero_mul, m49_zero_div]
  exact ⟨hv1, hi1, hv2, hi2⟩

/-- 2-point Cauchy-Schwarz / variance identity over any `OrderedField F`:
    `a² + b² = ((a + b)² + (a - b)²) / 2`, written division-by-2 cleanly as
    `a² + b² = (a + b)² / 2 + (a - b)² / 2`. -/
theorem m49_two_step_cauchy_variance (a b : F) :
    sq a + sq b = sq (a + b) / 2 + sq (a - b) / 2 := by
  apply eq_of_mul_right_cancel two_ne_zero
  rw [add_mul (sq (a + b) / 2) (sq (a - b) / 2) 2,
      div_mul_cancel (sq (a + b)) two_ne_zero,
      div_mul_cancel (sq (a - b)) two_ne_zero,
      m49_sq_add a b, m49_sq_sub a b]
  calc (sq a + sq b) * 2
    _ = (sq a + sq b) + (sq a + sq b) := by
        rw [mul_comm _ 2, m49_two_mul]
    _ = (sq a + sq a) + (sq b + sq b) := add_add_add_comm (sq a) (sq b) (sq a) (sq b)
    _ = ((sq a + 2 * (a * b)) + sq b) + ((sq a - 2 * (a * b)) + sq b) := by
        rw [sub_eq_add_neg (sq a) (2 * (a * b)),
            add_add_add_comm (sq a + 2 * (a * b)) (sq b) (sq a + -(2 * (a * b))) (sq b),
            add_add_add_comm (sq a) (2 * (a * b)) (sq a) (-(2 * (a * b))),
            add_neg_cancel (2 * (a * b)), add_zero]

/-! ### Flagship Theorems (`invented_deadbeat_...`) -/

/-- **Theorem 49.1 (`invented_deadbeat_rlc_midpoint_well_posed_and_energy_conserving`)**:
    For every series `R-L-C` power rail with `0 ≤ R`, `0 < L`, `0 < C`, `0 < dt`, the implicit-midpoint
    step denominator satisfies `0 < m49_stepDenom R L C dt`, the implicit-midpoint transition `(v₁, i₁)`
    exists and is uniquely given by `(m49_nextV, m49_nextI)`, and exact discrete First-Law energy
    conservation holds on every step with zero time-step truncation error. -/
theorem invented_deadbeat_rlc_midpoint_well_posed_and_energy_conserving
    {R L C dt V_drive v0 i0 v1 i1 : F}
    (hR : (0 : F) ≤ R) (hL : (0 : F) < L) (hC : (0 : F) < C) (hdt : (0 : F) < dt) :
    (0 : F) < m49_stepDenom R L C dt ∧
    (m49_IsRLCMidpointStep R L C dt V_drive v0 i0 v1 i1 ↔
      (v1 = m49_nextV R L C dt V_drive v0 i0 ∧
       i1 = m49_nextI R L C dt V_drive v0 i0)) ∧
    (m49_IsRLCMidpointStep R L C dt V_drive v0 i0 v1 i1 →
      (m49_storedEnergy L C v1 i1 - m49_storedEnergy L C v0 i0) +
        m49_stepJouleLoss R dt i0 i1 = m49_stepSourceWork V_drive dt i0 i1) := by
  have hD_pos : (0 : F) < m49_stepDenom R L C dt := m49_stepDenom_pos hR hL hC hdt
  exact ⟨hD_pos, m49_rlc_step_iff (ne_of_gt hD_pos), m49_rlc_step_energy_identity⟩

/-- **Theorem 49.2 (`invented_deadbeat_hotplug_single_step_overshoot_and_residual_current`)**:
    **The Direct Hot-Plug Overshoot & Trapped-Current Catastrophe**:
    Connecting an uncharged series `R-L-C` load (`v₀ = 0, i₀ = 0`) directly to `V_bus > 0`
    across resonant self-timed steps (`dt² = 4·L·C`):
    1. After Step 1, inductor current is strictly positive `i₁ = (2·C·V_bus) / (dt + R·C) > 0`
       with strictly positive trapped magnetic kinetic energy `(L · i₁²) / 2 > 0`;
    2. For every underdamped cable/bus (`R · C < dt`), Step 2 overshoots `V_bus` with exact strictly
       positive overshoot excess `v₂ - V_bus = (V_bus · (dt - R·C)) / (dt + R·C) > 0`;
    3. At `R = 0` (lossless USB-C / low-ESR ceramic PDN), `v₁ = V_bus` already at Step 1 while
       `(L · i₁²) / 2 = (C · V_bus²) / 2 > 0` drives Step 2 to **100% peak voltage overshoot**
       `v₂ = 2 · V_bus` (`v₂ - V_bus = V_bus > 0`)! -/
theorem invented_deadbeat_hotplug_single_step_overshoot_and_residual_current
    {R L C dt V_bus v1 i1 v2 i2 : F}
    (hR : (0 : F) ≤ R) (hL : (0 : F) < L) (hC : (0 : F) < C) (hdt : (0 : F) < dt)
    (hV : (0 : F) < V_bus) (h_res : sq dt = 4 * L * C)
    (h1 : m49_IsRLCMidpointStep R L C dt V_bus 0 0 v1 i1)
    (h2 : m49_IsRLCMidpointStep R L C dt V_bus v1 i1 v2 i2) :
    v1 = (V_bus * dt) / (dt + R * C) ∧
    i1 = (2 * C * V_bus) / (dt + R * C) ∧
    (0 : F) < i1 ∧
    (0 : F) < (L * sq i1) / 2 ∧
    v2 - V_bus = (V_bus * (dt - R * C)) / (dt + R * C) ∧
    (R * C < dt → (0 : F) < v2 - V_bus) ∧
    (R = 0 → v1 = V_bus ∧ (L * sq i1) / 2 = (C * sq V_bus) / 2 ∧ v2 - V_bus = V_bus) := by
  have h_traj := m49_resonant_two_steps_const_drive hR hL hC hdt h_res h1 h2
  have hw_pos : (0 : F) < dt + R * C :=
    add_pos_of_pos_of_nonneg hdt (mul_nonneg hR (le_of_lt hC))
  have hw_nz : dt + R * C ≠ 0 := ne_of_gt hw_pos
  have hdt_nz : dt ≠ 0 := ne_of_gt hdt
  have hi1_pos : (0 : F) < i1 := by
    rw [h_traj.2.1]
    exact div_pos (OrderedField.mul_pos (OrderedField.mul_pos two_pos hC) hV) hw_pos
  have hE_ind_pos : (0 : F) < (L * sq i1) / 2 :=
    div_pos (OrderedField.mul_pos hL (sq_pos_of_ne_zero (ne_of_gt hi1_pos))) two_pos
  have hv2_excess : v2 - V_bus = (V_bus * (dt - R * C)) / (dt + R * C) := by
    rw [h_traj.2.2.1]
    apply eq_of_mul_right_cancel hw_nz
    rw [sub_mul, div_mul_cancel (2 * V_bus * dt) hw_nz,
        div_mul_cancel (V_bus * (dt - R * C)) hw_nz]
    calc 2 * V_bus * dt - V_bus * (dt + R * C)
      _ = (V_bus * dt + V_bus * dt) - (V_bus * dt + V_bus * (R * C)) := by
          rw [mul_assoc 2 V_bus dt, m49_two_mul (V_bus * dt), mul_add V_bus dt (R * C)]
      _ = V_bus * dt - V_bus * (R * C) := by
          rw [sub_eq_add_neg _ (V_bus * dt + V_bus * (R * C)), neg_add,
              add_add_add_comm, add_neg_cancel (V_bus * dt), zero_add, ← sub_eq_add_neg]
      _ = V_bus * (dt - R * C) := (mul_sub V_bus dt (R * C)).symm
  refine ⟨h_traj.1, h_traj.2.1, hi1_pos, hE_ind_pos, hv2_excess, ?_, ?_⟩
  · intro h_under
    rw [hv2_excess]
    exact div_pos (OrderedField.mul_pos hV (sub_pos_of_lt h_under)) hw_pos
  · intro hR0
    have hv1_0 : v1 = V_bus := by
      rw [h_traj.1, hR0, zero_mul, add_zero, mul_div_cancel_right V_bus hdt_nz]
    have hv2_0 : v2 - V_bus = V_bus := by
      rw [hv2_excess, hR0, zero_mul, sub_zero, add_zero, mul_div_cancel_right V_bus hdt_nz]
    have hE_0 : (L * sq i1) / 2 = (C * sq V_bus) / 2 := by
      have hi1_0 : i1 = (2 * C * V_bus) / dt := by
        rw [h_traj.2.1, hR0, zero_mul, add_zero]
      rw [hi1_0, m49_sq_div hdt_nz]
      have h_num_sq : L * (sq (2 * C * V_bus) / sq dt) = C * sq V_bus := by
        rw [m49_mul_div_assoc L (sq (2 * C * V_bus)) (sq dt), h_res]
        have h_4LC_nz : 4 * L * C ≠ 0 :=
          mul_ne_zero (mul_ne_zero four_ne_zero (ne_of_gt hL)) (ne_of_gt hC)
        apply Eq.symm
        apply (eq_div_iff_mul_eq h_4LC_nz).mpr
        unfold sq
        calc ((4 * L) * C) * (C * (V_bus * V_bus))
          _ = (((4 * L) * C) * C) * (V_bus * V_bus) :=
              (mul_assoc ((4 * L) * C) C (V_bus * V_bus)).symm
          _ = (L * (4 * (C * C))) * (V_bus * V_bus) := by
              rw [mul_assoc (4 * L) C C, mul_comm 4 L, mul_assoc L 4 (C * C)]
          _ = L * ((4 * (C * C)) * (V_bus * V_bus)) :=
              mul_assoc L (4 * (C * C)) (V_bus * V_bus)
          _ = L * (((2 * C) * V_bus) * ((2 * C) * V_bus)) := by
              rw [m49_four_eq_two_mul_two,
                  ← mul_mul_mul_comm 2 C 2 C,
                  ← mul_mul_mul_comm (2 * C) V_bus (2 * C) V_bus]
      rw [h_num_sq]
    exact ⟨hv1_0, hE_0, hv2_0⟩

/-- **Theorem 49.3 (`invented_deadbeat_naive_half_bus_resistive_shortfall`)**:
    **Refutation of Classic Lossless Posicast (`V_tap = V_bus / 2`) on Resistive Hardware**:
    Driving a resistive series `R-L-C` rail (`R > 0`) with the textbook lossless half-bus tap
    `V_drive = V_bus / 2` across two resonant steps (`dt² = 4·L·C`) strictly undershoots `V_bus`,
    leaving exact voltage shortfall `V_bus - v₂ = (V_bus · (R · C)) / (dt + R · C) > 0` across the
    main contactor at handover! -/
theorem invented_deadbeat_naive_half_bus_resistive_shortfall
    {R L C dt V_bus v1 i1 v2 i2 : F}
    (hR_pos : (0 : F) < R) (hL : (0 : F) < L) (hC : (0 : F) < C) (hdt : (0 : F) < dt)
    (hV : (0 : F) < V_bus) (h_res : sq dt = 4 * L * C)
    (h1 : m49_IsRLCMidpointStep R L C dt (V_bus / 2) 0 0 v1 i1)
    (h2 : m49_IsRLCMidpointStep R L C dt (V_bus / 2) v1 i1 v2 i2) :
    v2 = (V_bus * dt) / (dt + R * C) ∧
    i2 = 0 ∧
    V_bus - v2 = (V_bus * (R * C)) / (dt + R * C) ∧
    (0 : F) < V_bus - v2 := by
  have h_traj := m49_resonant_two_steps_const_drive (le_of_lt hR_pos) hL hC hdt h_res h1 h2
  have hw_pos : (0 : F) < dt + R * C :=
    add_pos hdt (OrderedField.mul_pos hR_pos hC)
  have hw_nz : dt + R * C ≠ 0 := ne_of_gt hw_pos
  have hv2 : v2 = (V_bus * dt) / (dt + R * C) := by
    rw [h_traj.2.2.1, mul_div_cancel_left V_bus two_ne_zero]
  have h_short : V_bus - v2 = (V_bus * (R * C)) / (dt + R * C) := by
    rw [hv2]
    apply eq_of_mul_right_cancel hw_nz
    rw [sub_mul, div_mul_cancel (V_bus * dt) hw_nz,
        div_mul_cancel (V_bus * (R * C)) hw_nz,
        mul_add V_bus dt (R * C), add_comm (V_bus * dt) (V_bus * (R * C)),
        add_sub_cancel]
  have h_short_pos : (0 : F) < V_bus - v2 := by
    rw [h_short]
    exact div_pos (OrderedField.mul_pos hV (OrderedField.mul_pos hR_pos hC)) hw_pos
  exact ⟨hv2, h_traj.2.2.2, h_short, h_short_pos⟩

/-- **Theorem 49.4 (`invented_deadbeat_resistive_two_step_exact_settling`)**:
    **The Resistive-Corrected Rational Deadbeat Single-Tap Precharge Synthesis Theorem**:
    At resonant self-timing `dt² = 4·L·C`, driving both precharge steps with the resistive-corrected tap
    `V_tap = m49_deadbeatTapVoltage R C dt V_bus = (V_bus · (dt + R·C)) / (2·dt)`
    (which equals `m49_deadbeatTapVoltageInductive R L dt V_bus = (V_bus · (4·L + R·dt)) / (8·L)`):
    1. Passes through the `R`-invariant half-voltage midpoint `(v₁ = V_bus / 2, i₁ = (C · V_bus) / dt)` at `t = dt`;
    2. Settles at **exact bus equilibrium** `v₂ = V_bus` AND `i₂ = 0` at `t = 2·dt` for **EVERY** `R ≥ 0`;
    3. Eliminates voltage overshoot (`v₂ - V_bus = 0`), residual inductor kinetic energy (`(L · i₂²) / 2 = 0`),
       and total residual ringing energy (`m49_residualRingingEnergy L C V_bus v₂ i₂ = 0`) identically! -/
theorem invented_deadbeat_resistive_two_step_exact_settling
    {R L C dt V_bus v1 i1 v2 i2 : F}
    (hR : (0 : F) ≤ R) (hL : (0 : F) < L) (hC : (0 : F) < C) (hdt : (0 : F) < dt)
    (h_res : sq dt = 4 * L * C)
    (h1 : m49_IsRLCMidpointStep R L C dt (m49_deadbeatTapVoltage R C dt V_bus) 0 0 v1 i1)
    (h2 : m49_IsRLCMidpointStep R L C dt (m49_deadbeatTapVoltage R C dt V_bus) v1 i1 v2 i2) :
    m49_deadbeatTapVoltage R C dt V_bus = m49_deadbeatTapVoltageInductive R L dt V_bus ∧
    v1 = V_bus / 2 ∧
    i1 = (C * V_bus) / dt ∧
    v2 = V_bus ∧
    i2 = 0 ∧
    (L * sq i2) / 2 = 0 ∧
    m49_residualRingingEnergy L C V_bus v2 i2 = 0 := by
  have h_traj := m49_resonant_two_steps_const_drive hR hL hC hdt h_res h1 h2
  have hw_pos : (0 : F) < dt + R * C :=
    add_pos_of_pos_of_nonneg hdt (mul_nonneg hR (le_of_lt hC))
  have hw_nz : dt + R * C ≠ 0 := ne_of_gt hw_pos
  have hdt_nz : dt ≠ 0 := ne_of_gt hdt
  have hL_nz : L ≠ 0 := ne_of_gt hL
  have hC_nz : C ≠ 0 := ne_of_gt hC
  have h2dt_nz : 2 * dt ≠ 0 := mul_ne_zero two_ne_zero hdt_nz
  have h_tap_ind :
      m49_deadbeatTapVoltage R C dt V_bus = m49_deadbeatTapVoltageInductive R L dt V_bus := by
    unfold m49_deadbeatTapVoltage m49_deadbeatTapVoltageInductive
    have h8L_nz : 2 * (4 * L) ≠ 0 := mul_ne_zero two_ne_zero (mul_ne_zero four_ne_zero hL_nz)
    apply Eq.symm
    apply (eq_div_iff_mul_eq h2dt_nz).mpr
    apply eq_of_mul_right_cancel hC_nz
    apply eq_of_mul_right_cancel h8L_nz
    have h_a :
        (((2 * dt) * ((V_bus * (4 * L + R * dt)) / (2 * (4 * L)))) * C) * (2 * (4 * L)) =
        V_bus * (dt * ((4 * L) * C + (R * dt) * C) * 2) := by
      calc (((2 * dt) * ((V_bus * (4 * L + R * dt)) / (2 * (4 * L)))) * C) * (2 * (4 * L))
        _ = ((2 * dt) * C) * (((V_bus * (4 * L + R * dt)) / (2 * (4 * L))) * (2 * (4 * L))) := by
            rw [mul_comm ((2 * dt) * ((V_bus * (4 * L + R * dt)) / (2 * (4 * L)))) C,
                ← mul_assoc C (2 * dt) _, mul_comm C (2 * dt),
                mul_assoc ((2 * dt) * C) _ (2 * (4 * L))]
        _ = ((2 * dt) * C) * (V_bus * (4 * L + R * dt)) := by
            rw [div_mul_cancel _ h8L_nz]
        _ = V_bus * (dt * ((4 * L) * C + (R * dt) * C) * 2) := by
            rw [mul_comm ((2 * dt) * C) (V_bus * (4 * L + R * dt)),
                mul_assoc V_bus (4 * L + R * dt) ((2 * dt) * C),
                mul_comm (2 * dt) C,
                ← mul_assoc (4 * L + R * dt) C (2 * dt),
                add_mul (4 * L) (R * dt) C,
                mul_comm 2 dt, ← mul_assoc ((4 * L) * C + (R * dt) * C) dt 2,
                mul_comm ((4 * L) * C + (R * dt) * C) dt]
    have h_b :
        ((V_bus * (dt + R * C)) * C) * (2 * (4 * L)) =
        V_bus * (dt * ((4 * L) * C + (R * dt) * C) * 2) := by
      have h_res_u : dt * dt = (4 * L) * C := h_res
      calc ((V_bus * (dt + R * C)) * C) * (2 * (4 * L))
        _ = V_bus * (((dt + R * C) * ((4 * L) * C)) * 2) := by
            rw [mul_assoc V_bus (dt + R * C) C,
                mul_assoc V_bus ((dt + R * C) * C) (2 * (4 * L)),
                mul_comm 2 (4 * L),
                ← mul_assoc ((dt + R * C) * C) (4 * L) 2,
                mul_assoc (dt + R * C) C (4 * L), mul_comm C (4 * L)]
        _ = V_bus * (((dt + R * C) * (dt * dt)) * 2) := by rw [← h_res_u]
        _ = V_bus * (dt * ((dt * dt) + (R * dt) * C) * 2) := by
            have h_in : (dt + R * C) * (dt * dt) = dt * ((dt * dt) + (R * dt) * C) := by
              calc (dt + R * C) * (dt * dt)
                _ = dt * ((dt + R * C) * dt) := by
                    rw [← mul_assoc (dt + R * C) dt dt, mul_comm ((dt + R * C) * dt) dt]
                _ = dt * (dt * dt + (R * C) * dt) := by rw [add_mul dt (R * C) dt]
                _ = dt * (dt * dt + (R * dt) * C) := by
                    rw [mul_assoc R C dt, mul_comm C dt, ← mul_assoc R dt C]
            rw [h_in]
        _ = V_bus * (dt * ((4 * L) * C + (R * dt) * C) * 2) := by rw [h_res_u]
    exact h_a.trans h_b.symm
  have hv1 : v1 = V_bus / 2 := by
    rw [h_traj.1]
    unfold m49_deadbeatTapVoltage
    calc (((V_bus * (dt + R * C)) / (2 * dt)) * dt) / (dt + R * C)
      _ = ((V_bus * (dt + R * C) * dt) / (2 * dt)) / (dt + R * C) := by
          rw [mul_comm _ dt, m49_mul_div_assoc dt (V_bus * (dt + R * C)) (2 * dt),
              mul_comm dt (V_bus * (dt + R * C))]
      _ = ((V_bus * (dt + R * C)) / 2) / (dt + R * C) := by
          rw [m49_mul_div_mul_right two_ne_zero hdt_nz]
      _ = (V_bus * (dt + R * C)) / (2 * (dt + R * C)) := m49_div_div two_ne_zero hw_nz
      _ = V_bus / 2 := m49_mul_div_mul_right two_ne_zero hw_nz
  have hi1 : i1 = (C * V_bus) / dt := by
    rw [h_traj.2.1]
    unfold m49_deadbeatTapVoltage
    have h_num :
        2 * C * ((V_bus * (dt + R * C)) / (2 * dt)) =
        ((C * V_bus) * (dt + R * C)) / dt := by
      calc (2 * C) * ((V_bus * (dt + R * C)) / (2 * dt))
        _ = ((2 * C) * (V_bus * (dt + R * C))) / (2 * dt) := m49_mul_div_assoc _ _ _
        _ = (2 * ((C * V_bus) * (dt + R * C))) / (2 * dt) := by
            rw [mul_assoc 2 C (V_bus * (dt + R * C)), ← mul_assoc C V_bus (dt + R * C)]
        _ = ((C * V_bus) * (dt + R * C)) / dt := m49_mul_div_mul_left two_ne_zero hdt_nz
    rw [h_num, m49_div_div hdt_nz hw_nz]
    exact m49_mul_div_mul_right hdt_nz hw_nz
  have hv2 : v2 = V_bus := by
    rw [h_traj.2.2.1]
    unfold m49_deadbeatTapVoltage
    have h_2tap_dt : 2 * ((V_bus * (dt + R * C)) / (2 * dt)) * dt = V_bus * (dt + R * C) := by
      calc (2 * ((V_bus * (dt + R * C)) / (2 * dt))) * dt
        _ = (2 * dt) * ((V_bus * (dt + R * C)) / (2 * dt)) := by
            rw [mul_comm (2 * _) dt, ← mul_assoc dt 2 _, mul_comm dt 2]
        _ = V_bus * (dt + R * C) := mul_div_cancel_left _ h2dt_nz
    rw [h_2tap_dt, mul_div_cancel_right V_bus hw_nz]
  have hi2 : i2 = 0 := h_traj.2.2.2
  have hE_ind2 : (L * sq i2) / 2 = 0 := by
    rw [hi2, m49_sq_zero, mul_zero, m49_zero_div]
  have hE_ring2 : m49_residualRingingEnergy L C V_bus v2 i2 = 0 := by
    unfold m49_residualRingingEnergy
    rw [hv2, sub_self, m49_sq_zero, mul_zero, m49_zero_div, hE_ind2, add_zero]
  exact ⟨h_tap_ind, hv1, hi1, hv2, hi2, hE_ind2, hE_ring2⟩

/-- **Theorem 49.5 (`invented_deadbeat_arc_free_contactor_closure_equilibrium`)**:
    **Zero-Arc / Zero-Bounce Main Contactor & Bypass-FET Handover Theorem**:
    Once the 2-step deadbeat precharge lands at `(v₂ = V_bus, i₂ = 0)`, closing the main contactor
    or low-`R_ds(on)` bypass MOSFET directly onto `V_bus` over any hold interval `dt_hold > 0`
    occurs with zero contactor voltage drop (`V_bus - v₂ = 0`), zero switching current (`i₂ = 0`),
    uniquely holds `(v₃ = V_bus, i₃ = 0)`, and dissipates zero steady-state Joule energy! -/
theorem invented_deadbeat_arc_free_contactor_closure_equilibrium
    {R L C dt_hold V_bus v2 i2 v3 i3 : F}
    (hR : (0 : F) ≤ R) (hL : (0 : F) < L) (hC : (0 : F) < C) (hdt : (0 : F) < dt_hold)
    (hv2 : v2 = V_bus) (hi2 : i2 = 0) :
    V_bus - v2 = 0 ∧
    m49_IsRLCMidpointStep R L C dt_hold V_bus V_bus 0 V_bus 0 ∧
    (m49_IsRLCMidpointStep R L C dt_hold V_bus v2 i2 v3 i3 →
      v3 = V_bus ∧ i3 = 0 ∧ m49_stepJouleLoss R dt_hold i2 i3 = 0) := by
  have h_vdrop : V_bus - v2 = 0 := by rw [hv2, sub_self]
  have h_eq_step : m49_IsRLCMidpointStep R L C dt_hold V_bus V_bus 0 V_bus 0 := by
    refine ⟨?_, ?_⟩
    · rw [sub_self, mul_zero, add_zero, m49_zero_div, mul_zero]
    · have h_vm : (V_bus + V_bus) / 2 = V_bus := by
        rw [← m49_two_mul V_bus, mul_comm 2 V_bus, mul_div_cancel_right V_bus two_ne_zero]
      rw [sub_self, mul_zero, h_vm, sub_self, add_zero, m49_zero_div, mul_zero, sub_zero, mul_zero]
  refine ⟨h_vdrop, h_eq_step, ?_⟩
  intro h3
  rw [hv2, hi2] at h3
  have hD_nz : m49_stepDenom R L C dt_hold ≠ 0 :=
    ne_of_gt (m49_stepDenom_pos hR hL hC hdt)
  have h_u3 := m49_rlc_step_unique hD_nz h3
  have h_u_eq := m49_rlc_step_unique hD_nz h_eq_step
  have hv3 : v3 = V_bus := h_u3.1.trans h_u_eq.1.symm
  have hi3 : i3 = 0 := h_u3.2.trans h_u_eq.2.symm
  have hJ3 : m49_stepJouleLoss R dt_hold i2 i3 = 0 := by
    unfold m49_stepJouleLoss
    rw [hi2, hi3, add_zero, m49_zero_div, m49_sq_zero, mul_zero, mul_zero]
  exact ⟨hv3, hi3, hJ3⟩

/-- **Theorem 49.6 (`invented_deadbeat_universal_two_tap_exact_settling`)**:
    **Universal Arbitrary-`dt` Two-Tap Rational Deadbeat Synthesis Theorem**:
    For **ANY** positive digital clock / PWM step `dt > 0` (even far from LC resonance `dt² ≠ 4·L·C`!)
    and **ANY** `R ≥ 0, L > 0, C > 0`, driving Step 1 with `m49_universalTwoTapV1 R L C dt V_bus`
    and Step 2 with `m49_universalTwoTapV2 R L C dt V_bus`:
    1. Exists uniquely as an implicit-midpoint trajectory from `(v₀ = 0, i₀ = 0)`;
    2. Passes through the optimal midpoint state `(v₁ = V_bus / 2, i₁ = (C · V_bus) / dt)`;
    3. Settles at **exact deadbeat equilibrium** `(v₂ = V_bus, i₂ = 0)` with zero residual ringing energy! -/
theorem invented_deadbeat_universal_two_tap_exact_settling
    {R L C dt V_bus v1 i1 v2 i2 : F}
    (hR : (0 : F) ≤ R) (hL : (0 : F) < L) (hC : (0 : F) < C) (hdt : (0 : F) < dt)
    (h1 : m49_IsRLCMidpointStep R L C dt (m49_universalTwoTapV1 R L C dt V_bus) 0 0 v1 i1)
    (h2 : m49_IsRLCMidpointStep R L C dt (m49_universalTwoTapV2 R L C dt V_bus) v1 i1 v2 i2) :
    m49_IsRLCMidpointStep R L C dt (m49_universalTwoTapV1 R L C dt V_bus)
      0 0 (V_bus / 2) ((C * V_bus) / dt) ∧
    m49_IsRLCMidpointStep R L C dt (m49_universalTwoTapV2 R L C dt V_bus)
      (V_bus / 2) ((C * V_bus) / dt) V_bus 0 ∧
    v1 = V_bus / 2 ∧
    i1 = (C * V_bus) / dt ∧
    v2 = V_bus ∧
    i2 = 0 ∧
    m49_residualRingingEnergy L C V_bus v2 i2 = 0 := by
  have hdt_nz : dt ≠ 0 := ne_of_gt hdt
  have hdt2_nz : sq dt ≠ 0 := ne_of_gt (sq_pos_of_ne_zero hdt_nz)
  have h4dt2_nz : 4 * sq dt ≠ 0 := mul_ne_zero four_ne_zero hdt2_nz
  have hD_nz : m49_stepDenom R L C dt ≠ 0 := ne_of_gt (m49_stepDenom_pos hR hL hC hdt)
  have h_im1 : ((0 : F) + (C * V_bus) / dt) / 2 = (C * V_bus) / (2 * dt) := by
    rw [zero_add, m49_div_div hdt_nz two_ne_zero, mul_comm dt 2]
  have h_L_id : (L * ((C * V_bus) / dt)) * (4 * sq dt) = (4 * L * C * dt) * V_bus := by
    unfold sq
    calc (L * ((C * V_bus) / dt)) * (4 * (dt * dt))
      _ = (4 * L * dt) * (((C * V_bus) / dt) * dt) := by
          have h4 : 4 * (dt * dt) = (4 * dt) * dt := (mul_assoc 4 dt dt).symm
          rw [h4, ← mul_assoc (L * ((C * V_bus) / dt)) (4 * dt) dt,
              mul_assoc L ((C * V_bus) / dt) (4 * dt),
              mul_comm ((C * V_bus) / dt) (4 * dt),
              ← mul_assoc L (4 * dt) ((C * V_bus) / dt),
              ← mul_assoc L 4 dt, mul_comm L 4,
              mul_assoc (4 * L * dt) ((C * V_bus) / dt) dt]
      _ = (4 * L * C * dt) * V_bus := by
          rw [div_mul_cancel (C * V_bus) hdt_nz,
              ← mul_assoc (4 * L * dt) C V_bus,
              mul_assoc (4 * L) dt C, mul_comm dt C, ← mul_assoc (4 * L) C dt]
  have h_step1_witness :
      m49_IsRLCMidpointStep R L C dt (m49_universalTwoTapV1 R L C dt V_bus)
        0 0 (V_bus / 2) ((C * V_bus) / dt) := by
    refine ⟨?_, ?_⟩
    · rw [sub_zero, h_im1, m49_mul_div_assoc C V_bus 2]
      calc (C * V_bus) / 2
        _ = (dt * (C * V_bus)) / (dt * 2) :=
            (m49_mul_div_mul_left hdt_nz two_ne_zero).symm
        _ = dt * ((C * V_bus) / (2 * dt)) := by
            rw [mul_comm dt 2, ← m49_mul_div_assoc dt (C * V_bus) (2 * dt)]
    · rw [sub_zero, zero_add, h_im1]
      unfold m49_universalTwoTapV1
      apply eq_of_mul_right_cancel h4dt2_nz
      have h_rhs :
          (dt * ((V_bus * (4 * L * C + 2 * R * C * dt + sq dt)) / (4 * sq dt) -
            (V_bus / 2) / 2 - R * ((C * V_bus) / (2 * dt)))) * (4 * sq dt) =
          (4 * L * C * dt) * V_bus := by
        have h_vm1 : ((V_bus / 2) / 2) * (4 * sq dt) = V_bus * sq dt := by
          rw [m49_div_div two_ne_zero two_ne_zero, ← m49_four_eq_two_mul_two,
              ← mul_assoc ((V_bus) / 4) 4 (sq dt),
              div_mul_cancel V_bus four_ne_zero]
        have h_rim1 : (R * ((C * V_bus) / (2 * dt))) * (4 * sq dt) =
            V_bus * (2 * R * C * dt) := by
          have h_4dt2_eq : (4 : F) * sq dt = (2 * dt) * (2 * dt) := by
            unfold sq
            rw [m49_four_eq_two_mul_two]
            exact mul_mul_mul_comm 2 2 dt dt
          rw [h_4dt2_eq, mul_assoc R ((C * V_bus) / (2 * dt)) ((2 * dt) * (2 * dt)),
              ← mul_assoc ((C * V_bus) / (2 * dt)) (2 * dt) (2 * dt),
              div_mul_cancel (C * V_bus) (mul_ne_zero two_ne_zero hdt_nz)]
          calc R * ((C * V_bus) * (2 * dt))
            _ = V_bus * (2 * R * C * dt) := by
                rw [mul_comm C V_bus, mul_assoc V_bus C (2 * dt),
                    ← mul_assoc R V_bus (C * (2 * dt)), mul_comm R V_bus,
                    mul_assoc V_bus R (C * (2 * dt)),
                    ← mul_assoc C 2 dt, mul_comm C 2,
                    ← mul_assoc R (2 * C) dt, ← mul_assoc R 2 C, mul_comm R 2]
        calc (dt * ((V_bus * (4 * L * C + 2 * R * C * dt + sq dt)) / (4 * sq dt) -
               (V_bus / 2) / 2 - R * ((C * V_bus) / (2 * dt)))) * (4 * sq dt)
          _ = dt * (((V_bus * (4 * L * C + 2 * R * C * dt + sq dt)) / (4 * sq dt) -
               (V_bus / 2) / 2 - R * ((C * V_bus) / (2 * dt))) * (4 * sq dt)) :=
              mul_assoc dt _ (4 * sq dt)
          _ = dt * ((V_bus * (4 * L * C + 2 * R * C * dt + sq dt) - V_bus * sq dt) -
                V_bus * (2 * R * C * dt)) := by
              rw [sub_mul _ _ (4 * sq dt), sub_mul _ _ (4 * sq dt),
                  div_mul_cancel _ h4dt2_nz, h_vm1, h_rim1]
          _ = dt * (V_bus * (4 * L * C)) := by
              rw [mul_add V_bus (4 * L * C + 2 * R * C * dt) (sq dt), add_sub_cancel,
                  mul_add V_bus (4 * L * C) (2 * R * C * dt), add_sub_cancel]
          _ = (4 * L * C * dt) * V_bus := by
              rw [mul_comm V_bus (4 * L * C), ← mul_assoc dt (4 * L * C) V_bus,
                  mul_comm dt (4 * L * C)]
      exact h_L_id.trans h_rhs.symm
  have h_im2 : ((C * V_bus) / dt + 0) / 2 = (C * V_bus) / (2 * dt) := by
    rw [add_zero, m49_div_div hdt_nz two_ne_zero, mul_comm dt 2]
  have h_step2_witness :
      m49_IsRLCMidpointStep R L C dt (m49_universalTwoTapV2 R L C dt V_bus)
        (V_bus / 2) ((C * V_bus) / dt) V_bus 0 := by
    refine ⟨?_, ?_⟩
    · have hv_diff : V_bus - V_bus / 2 = V_bus / 2 := by
        apply eq_of_mul_right_cancel two_ne_zero
        rw [sub_mul, div_mul_cancel V_bus two_ne_zero, mul_comm V_bus 2,
            m49_two_mul V_bus, add_sub_cancel]
      rw [hv_diff, h_im2, m49_mul_div_assoc C V_bus 2]
      calc (C * V_bus) / 2
        _ = (dt * (C * V_bus)) / (dt * 2) :=
            (m49_mul_div_mul_left hdt_nz two_ne_zero).symm
        _ = dt * ((C * V_bus) / (2 * dt)) := by
            rw [mul_comm dt 2, ← m49_mul_div_assoc dt (C * V_bus) (2 * dt)]
    · rw [h_im2]
      unfold m49_universalTwoTapV2
      apply eq_of_mul_right_cancel h4dt2_nz
      have h_lhs : (L * ((0 : F) - (C * V_bus) / dt)) * (4 * sq dt) = -((4 * L * C * dt) * V_bus) := by
        rw [sub_eq_add_neg 0 _, zero_add, mul_neg, neg_mul, h_L_id]
      have h_vm2 : ((V_bus / 2 + V_bus) / 2) * (4 * sq dt) = V_bus * (3 * sq dt) := by
        have h_3v : V_bus / 2 + V_bus = (3 * V_bus) / 2 := by
          apply eq_of_mul_right_cancel two_ne_zero
          rw [add_mul, div_mul_cancel V_bus two_ne_zero, div_mul_cancel (3 * V_bus) two_ne_zero]
          show V_bus + V_bus * (1 + 1) = ((1 + 1) + 1) * V_bus
          rw [mul_add V_bus 1 1, mul_one, add_mul (1 + 1) 1 V_bus,
              add_mul 1 1 V_bus, one_mul, add_comm V_bus (V_bus + V_bus)]
        rw [h_3v, m49_div_div two_ne_zero two_ne_zero, ← m49_four_eq_two_mul_two,
            ← mul_assoc ((3 * V_bus) / 4) 4 (sq dt),
            div_mul_cancel (3 * V_bus) four_ne_zero,
            mul_comm 3 V_bus, mul_assoc V_bus 3 (sq dt)]
      have h_rim2 : (R * ((C * V_bus) / (2 * dt))) * (4 * sq dt) =
          V_bus * (2 * R * C * dt) := by
        have h_4dt2_eq : (4 : F) * sq dt = (2 * dt) * (2 * dt) := by
          unfold sq
          rw [m49_four_eq_two_mul_two]
          exact mul_mul_mul_comm 2 2 dt dt
        rw [h_4dt2_eq, mul_assoc R ((C * V_bus) / (2 * dt)) ((2 * dt) * (2 * dt)),
            ← mul_assoc ((C * V_bus) / (2 * dt)) (2 * dt) (2 * dt),
            div_mul_cancel (C * V_bus) (mul_ne_zero two_ne_zero hdt_nz),
            mul_comm C V_bus, mul_assoc V_bus C (2 * dt),
            ← mul_assoc R V_bus (C * (2 * dt)), mul_comm R V_bus,
            mul_assoc V_bus R (C * (2 * dt)),
            ← mul_assoc C 2 dt, mul_comm C 2,
            ← mul_assoc R (2 * C) dt, ← mul_assoc R 2 C, mul_comm R 2]
      have h_rhs :
          (dt * ((V_bus * (3 * sq dt + 2 * R * C * dt - 4 * L * C)) / (4 * sq dt) -
            (V_bus / 2 + V_bus) / 2 - R * ((C * V_bus) / (2 * dt)))) * (4 * sq dt) =
          -((4 * L * C * dt) * V_bus) := by
        calc (dt * ((V_bus * (3 * sq dt + 2 * R * C * dt - 4 * L * C)) / (4 * sq dt) -
               (V_bus / 2 + V_bus) / 2 - R * ((C * V_bus) / (2 * dt)))) * (4 * sq dt)
          _ = dt * (((V_bus * (3 * sq dt + 2 * R * C * dt - 4 * L * C)) / (4 * sq dt) -
               (V_bus / 2 + V_bus) / 2 - R * ((C * V_bus) / (2 * dt))) * (4 * sq dt)) :=
              mul_assoc dt _ (4 * sq dt)
          _ = dt * ((V_bus * (3 * sq dt + 2 * R * C * dt - 4 * L * C) - V_bus * (3 * sq dt)) -
                V_bus * (2 * R * C * dt)) := by
              rw [sub_mul _ _ (4 * sq dt), sub_mul _ _ (4 * sq dt),
                  div_mul_cancel _ h4dt2_nz, h_vm2, h_rim2]
          _ = dt * (-(V_bus * (4 * L * C))) := by
              have h_c :
                  (V_bus * (3 * sq dt + 2 * R * C * dt - 4 * L * C) - V_bus * (3 * sq dt)) -
                  V_bus * (2 * R * C * dt) = -(V_bus * (4 * L * C)) := by
                rw [mul_sub V_bus (3 * sq dt + 2 * R * C * dt) (4 * L * C),
                    mul_add V_bus (3 * sq dt) (2 * R * C * dt),
                    sub_eq_add_neg (V_bus * (3 * sq dt) + V_bus * (2 * R * C * dt)) (V_bus * (4 * L * C)),
                    add_assoc (V_bus * (3 * sq dt)) (V_bus * (2 * R * C * dt)) (-(V_bus * (4 * L * C))),
                    add_comm (V_bus * (3 * sq dt)) _,
                    add_sub_cancel,
                    add_comm (V_bus * (2 * R * C * dt)) (-(V_bus * (4 * L * C))),
                    add_sub_cancel]
              rw [h_c]
          _ = -((4 * L * C * dt) * V_bus) := by
              rw [mul_neg, mul_comm V_bus (4 * L * C), ← mul_assoc dt (4 * L * C) V_bus,
                  mul_comm dt (4 * L * C)]
      exact h_lhs.trans h_rhs.symm
  have hu1 := m49_rlc_step_unique hD_nz h1
  have hu1_w := m49_rlc_step_unique hD_nz h_step1_witness
  have hv1 : v1 = V_bus / 2 := hu1.1.trans hu1_w.1.symm
  have hi1 : i1 = (C * V_bus) / dt := hu1.2.trans hu1_w.2.symm
  rw [hv1, hi1] at h2
  have hu2 := m49_rlc_step_unique hD_nz h2
  have hu2_w := m49_rlc_step_unique hD_nz h_step2_witness
  have hv2 : v2 = V_bus := hu2.1.trans hu2_w.1.symm
  have hi2 : i2 = 0 := hu2.2.trans hu2_w.2.symm
  have hE_ring : m49_residualRingingEnergy L C V_bus v2 i2 = 0 := by
    unfold m49_residualRingingEnergy
    rw [hv2, hi2, sub_self, m49_sq_zero, mul_zero C, mul_zero L, m49_zero_div, add_zero]
  exact ⟨h_step1_witness, h_step2_witness, hv1, hi1, hv2, hi2, hE_ring⟩

/-- **Theorem 49.7 (`invented_deadbeat_resonant_single_tap_collapse_iff`)**:
    **Necessary & Sufficient Single-Tap Collapse Theorem**:
    The universal two-tap deadbeat schedule `(V_tap1, V_tap2)` satisfies exact difference law
    `V_tap1 - V_tap2 = (V_bus · (4·L·C - dt²)) / (2 · dt²)`, so for `V_bus ≠ 0` and `dt ≠ 0`,
    `V_tap1 = V_tap2` holds **if and only if** `dt² = 4·L·C`, at which point both taps collapse to
    the single resistive-corrected tap `m49_deadbeatTapVoltage R C dt V_bus`! -/
theorem invented_deadbeat_resonant_single_tap_collapse_iff
    {R L C dt V_bus : F} (hdt : dt ≠ 0) (hV : V_bus ≠ 0) :
    m49_universalTwoTapV1 R L C dt V_bus - m49_universalTwoTapV2 R L C dt V_bus =
      (V_bus * (4 * L * C - sq dt)) / (2 * sq dt) ∧
    (m49_universalTwoTapV1 R L C dt V_bus = m49_universalTwoTapV2 R L C dt V_bus ↔
      sq dt = 4 * L * C) ∧
    (sq dt = 4 * L * C →
      m49_universalTwoTapV1 R L C dt V_bus = m49_deadbeatTapVoltage R C dt V_bus ∧
      m49_universalTwoTapV2 R L C dt V_bus = m49_deadbeatTapVoltage R C dt V_bus) := by
  have hdt2_nz : sq dt ≠ 0 := by
    unfold sq
    exact mul_ne_zero hdt hdt
  have h2dt2_nz : 2 * sq dt ≠ 0 := mul_ne_zero two_ne_zero hdt2_nz
  have h_diff :
      m49_universalTwoTapV1 R L C dt V_bus - m49_universalTwoTapV2 R L C dt V_bus =
      (V_bus * (4 * L * C - sq dt)) / (2 * sq dt) := by
    unfold m49_universalTwoTapV1 m49_universalTwoTapV2
    rw [← m49_sub_div, ← mul_sub V_bus]
    have h_num :
        (4 * L * C + 2 * R * C * dt + sq dt) - (3 * sq dt + 2 * R * C * dt - 4 * L * C) =
        2 * (4 * L * C - sq dt) := by
      have h_lhs_r : 4 * L * C + 2 * R * C * dt + sq dt = (4 * L * C + sq dt) + 2 * R * C * dt := by
        rw [add_assoc (4 * L * C) (2 * R * C * dt) (sq dt),
            add_comm (2 * R * C * dt) (sq dt), ← add_assoc]
      have h_rhs_r : 3 * sq dt + 2 * R * C * dt - 4 * L * C =
          (3 * sq dt - 4 * L * C) + 2 * R * C * dt := by
        rw [sub_eq_add_neg (3 * sq dt + 2 * R * C * dt) (4 * L * C),
            add_assoc (3 * sq dt) (2 * R * C * dt) (-(4 * L * C)),
            add_comm (2 * R * C * dt) (-(4 * L * C)),
            ← add_assoc, ← sub_eq_add_neg]
      have h3_1 : (3 : F) * sq dt = 2 * sq dt + sq dt := by
        show ((1 + 1) + 1) * sq dt = (1 + 1) * sq dt + sq dt
        rw [add_mul (1 + 1) 1 (sq dt), one_mul]
      rw [h_lhs_r, h_rhs_r, m49_add_sub_add_right]
      calc (4 * L * C + sq dt) - (3 * sq dt - 4 * L * C)
        _ = (4 * L * C + sq dt) - ((2 * sq dt - 4 * L * C) + sq dt) := by
            rw [h3_1, sub_eq_add_neg (2 * sq dt + sq dt) (4 * L * C),
                add_assoc (2 * sq dt) (sq dt) (-(4 * L * C)),
                add_comm (sq dt) (-(4 * L * C)),
                ← add_assoc, ← sub_eq_add_neg]
        _ = 4 * L * C - (2 * sq dt - 4 * L * C) := m49_add_sub_add_right _ _ (sq dt)
        _ = 2 * (4 * L * C - sq dt) := by
            rw [sub_eq_add_neg (4 * L * C) (2 * sq dt - 4 * L * C),
                neg_sub (2 * sq dt) (4 * L * C),
                sub_eq_add_neg (4 * L * C) (2 * sq dt),
                ← add_assoc (4 * L * C) (4 * L * C) (-(2 * sq dt)),
                ← m49_two_mul (4 * L * C),
                ← sub_eq_add_neg, ← mul_sub 2 (4 * L * C) (sq dt)]
    have h4s : 4 * sq dt = 2 * (2 * sq dt) := by
      rw [m49_four_eq_two_mul_two, mul_assoc]
    rw [h_num, h4s,
        ← mul_assoc V_bus 2 (4 * L * C - sq dt), mul_comm V_bus 2,
        mul_assoc 2 V_bus (4 * L * C - sq dt)]
    exact m49_mul_div_mul_left two_ne_zero h2dt2_nz
  refine ⟨h_diff, ?_, ?_⟩
  · constructor
    · intro heq
      have h0 : (V_bus * (4 * L * C - sq dt)) / (2 * sq dt) = 0 := by
        rw [← h_diff, heq, sub_self]
      have h_mul0 : V_bus * (4 * L * C - sq dt) = 0 := by
        calc V_bus * (4 * L * C - sq dt)
          _ = ((V_bus * (4 * L * C - sq dt)) / (2 * sq dt)) * (2 * sq dt) :=
              (div_mul_cancel _ h2dt2_nz).symm
          _ = 0 := by rw [h0, zero_mul]
      have h_sub0 : 4 * L * C - sq dt = 0 := by
        calc 4 * L * C - sq dt
          _ = (inv V_bus * V_bus) * (4 * L * C - sq dt) := by rw [inv_mul_cancel hV, one_mul]
          _ = inv V_bus * (V_bus * (4 * L * C - sq dt)) := mul_assoc _ _ _
          _ = 0 := by rw [h_mul0, mul_zero]
      exact (sub_eq_zero_iff.mp h_sub0).symm
    · intro h_res
      apply sub_eq_zero_iff.mp
      rw [h_diff, h_res, sub_self, mul_zero, m49_zero_div]
  · intro h_res
    have hv1_eq : m49_universalTwoTapV1 R L C dt V_bus = m49_deadbeatTapVoltage R C dt V_bus := by
      unfold m49_universalTwoTapV1 m49_deadbeatTapVoltage
      rw [← h_res]
      unfold sq
      have h_n : dt * dt + 2 * R * C * dt + dt * dt = (2 * dt) * (dt + R * C) := by
        calc dt * dt + 2 * R * C * dt + dt * dt
          _ = (dt * dt + dt * dt) + 2 * R * C * dt := by
              rw [add_assoc (dt * dt) (2 * R * C * dt) (dt * dt),
                  add_comm (2 * R * C * dt) (dt * dt), ← add_assoc]
          _ = (2 * dt) * dt + (2 * dt) * (R * C) := by
              rw [← m49_two_mul (dt * dt), ← mul_assoc 2 dt dt]
              have h_rc : 2 * R * C * dt = (2 * dt) * (R * C) := by
                rw [mul_assoc 2 R C, mul_assoc 2 (R * C) dt,
                    mul_comm (R * C) dt, ← mul_assoc 2 dt (R * C)]
              rw [h_rc]
          _ = (2 * dt) * (dt + R * C) := (mul_add (2 * dt) dt (R * C)).symm
      have h_d : 4 * (dt * dt) = (2 * dt) * (2 * dt) := by
        rw [m49_four_eq_two_mul_two]
        exact mul_mul_mul_comm 2 2 dt dt
      rw [h_n, h_d, ← mul_assoc V_bus (2 * dt) (dt + R * C),
          mul_comm V_bus (2 * dt), mul_assoc (2 * dt) V_bus (dt + R * C)]
      exact m49_mul_div_mul_left (mul_ne_zero two_ne_zero hdt) (mul_ne_zero two_ne_zero hdt)
    have hv2_eq : m49_universalTwoTapV2 R L C dt V_bus = m49_deadbeatTapVoltage R C dt V_bus := by
      have heq_12 : m49_universalTwoTapV1 R L C dt V_bus = m49_universalTwoTapV2 R L C dt V_bus := by
        apply sub_eq_zero_iff.mp
        rw [h_diff, h_res, sub_self, mul_zero, m49_zero_div]
      exact heq_12.symm.trans hv1_eq
    exact ⟨hv1_eq, hv2_eq⟩

/-- **Theorem 49.8 (`invented_deadbeat_precharge_exact_energy_accounting`)**:
    **Exact Two-Step Precharge Energy Conservation & Closed-Form Power Budget**:
    Along the universal 2-step deadbeat trajectory `(0, 0) → (V_bus / 2, C·V_bus / dt) → (V_bus, 0)`:
    1. Step 1 and Step 2 dissipate equal Joule heat `E_J1 = E_J2 = (R · C² · V_bus²) / (4 · dt)`;
    2. Total parasitic Joule loss is `E_J1 + E_J2 = (R · C² · V_bus²) / (2 · dt)`;
    3. Final stored load energy is `m49_storedEnergy L C V_bus 0 = (C · V_bus²) / 2` (zero inductor ringing energy);
    4. Total source work equals stored capacitive energy plus Joule loss identically:
       `W_1 + W_2 = (C · V_bus²) / 2 + (R · C² · V_bus²) / (2 · dt)`. -/
theorem invented_deadbeat_precharge_exact_energy_accounting
    {R L C dt V1 V2 V_bus : F}
    (hdt : dt ≠ 0)
    (h1 : m49_IsRLCMidpointStep R L C dt V1 0 0 (V_bus / 2) ((C * V_bus) / dt))
    (h2 : m49_IsRLCMidpointStep R L C dt V2 (V_bus / 2) ((C * V_bus) / dt) V_bus 0) :
    m49_stepJouleLoss R dt 0 ((C * V_bus) / dt) = (R * sq C * sq V_bus) / (4 * dt) ∧
    m49_stepJouleLoss R dt ((C * V_bus) / dt) 0 = (R * sq C * sq V_bus) / (4 * dt) ∧
    m49_stepJouleLoss R dt 0 ((C * V_bus) / dt) +
      m49_stepJouleLoss R dt ((C * V_bus) / dt) 0 = (R * sq C * sq V_bus) / (2 * dt) ∧
    m49_storedEnergy L C V_bus 0 = (C * sq V_bus) / 2 ∧
    m49_stepSourceWork V1 dt 0 ((C * V_bus) / dt) +
      m49_stepSourceWork V2 dt ((C * V_bus) / dt) 0 =
      (C * sq V_bus) / 2 + (R * sq C * sq V_bus) / (2 * dt) := by
  let i1 : F := (C * V_bus) / dt
  have h2dt_nz : 2 * dt ≠ 0 := mul_ne_zero two_ne_zero hdt
  have h4dt_nz : 4 * dt ≠ 0 := mul_ne_zero four_ne_zero hdt
  have h_J_calc : dt * (R * sq (i1 / 2)) = (R * sq C * sq V_bus) / (4 * dt) := by
    dsimp [i1]
    rw [m49_div_div hdt two_ne_zero, m49_sq_div (mul_ne_zero hdt two_ne_zero),
        m49_sq_mul C V_bus, m49_sq_mul dt 2]
    have h_sq2 : sq (2 : F) = 4 := m49_four_eq_two_mul_two.symm
    rw [h_sq2, mul_comm (sq dt) 4,
        m49_mul_div_assoc R (sq C * sq V_bus) (4 * sq dt),
        m49_mul_div_assoc dt (R * (sq C * sq V_bus)) (4 * sq dt),
        ← mul_assoc R (sq C) (sq V_bus)]
    unfold sq
    have h_den : 4 * (dt * dt) = dt * (4 * dt) := by
      calc 4 * (dt * dt)
        _ = (4 * dt) * dt := (mul_assoc 4 dt dt).symm
        _ = (dt * 4) * dt := by rw [mul_comm 4 dt]
        _ = dt * (4 * dt) := mul_assoc dt 4 dt
    rw [h_den]
    exact m49_mul_div_mul_left hdt h4dt_nz
  have hJ1 : m49_stepJouleLoss R dt 0 i1 = (R * sq C * sq V_bus) / (4 * dt) := by
    unfold m49_stepJouleLoss
    rw [zero_add]
    exact h_J_calc
  have hJ2 : m49_stepJouleLoss R dt i1 0 = (R * sq C * sq V_bus) / (4 * dt) := by
    unfold m49_stepJouleLoss
    rw [add_zero]
    exact h_J_calc
  have hJ_tot :
      m49_stepJouleLoss R dt 0 i1 + m49_stepJouleLoss R dt i1 0 =
      (R * sq C * sq V_bus) / (2 * dt) := by
    rw [hJ1, hJ2, ← m49_add_div, ← m49_two_mul (R * sq C * sq V_bus),
        m49_four_eq_two_mul_two, mul_assoc 2 2 dt]
    exact m49_mul_div_mul_left two_ne_zero h2dt_nz
  have hE0 : m49_storedEnergy L C 0 0 = 0 := by
    unfold m49_storedEnergy
    rw [m49_sq_zero, mul_zero C, mul_zero L, m49_zero_div, add_zero]
  have hE2 : m49_storedEnergy L C V_bus 0 = (C * sq V_bus) / 2 := by
    unfold m49_storedEnergy
    rw [m49_sq_zero, mul_zero L, m49_zero_div, add_zero]
  have h_b1 := m49_rlc_step_energy_identity h1
  have h_b2 := m49_rlc_step_energy_identity h2
  have hW_tot :
      m49_stepSourceWork V1 dt 0 i1 + m49_stepSourceWork V2 dt i1 0 =
      (C * sq V_bus) / 2 + (R * sq C * sq V_bus) / (2 * dt) := by
    rw [← h_b1, ← h_b2]
    calc ((m49_storedEnergy L C (V_bus / 2) i1 - m49_storedEnergy L C 0 0) +
            m49_stepJouleLoss R dt 0 i1) +
           ((m49_storedEnergy L C V_bus 0 - m49_storedEnergy L C (V_bus / 2) i1) +
            m49_stepJouleLoss R dt i1 0)
      _ = ((m49_storedEnergy L C V_bus 0 - m49_storedEnergy L C (V_bus / 2) i1) +
            (m49_storedEnergy L C (V_bus / 2) i1 - m49_storedEnergy L C 0 0)) +
           (m49_stepJouleLoss R dt 0 i1 + m49_stepJouleLoss R dt i1 0) := by
          rw [add_add_add_comm,
              add_comm (m49_storedEnergy L C (V_bus / 2) i1 - m49_storedEnergy L C 0 0)]
      _ = (m49_storedEnergy L C V_bus 0 - m49_storedEnergy L C 0 0) +
            (R * sq C * sq V_bus) / (2 * dt) := by
          rw [sub_add_sub_cancel, hJ_tot]
      _ = (C * sq V_bus) / 2 + (R * sq C * sq V_bus) / (2 * dt) := by
          rw [hE0, sub_zero, hE2]
  exact ⟨hJ1, hJ2, hJ_tot, hE2, hW_tot⟩

/-- **Theorem 49.9 (`invented_deadbeat_precharge_halves_dissipation`)**:
    **Exact 50% Joule-Loss Reduction, Cauchy-Schwarz Global 2-Step Optimality, & Snubber-Loss Elimination**:
    1. **Exact 50% Reduction vs Single-Step Precharge**: Charging `C` from `0` to `V_bus` in a single
       implicit-midpoint step `dt` (`0 → V_bus`) dissipates `E_J_1step = (R · C² · V_bus²) / dt`,
       whereas our 2-step deadbeat precharge dissipates **exactly half**:
       `E_J_2step = E_J_1step / 2`!
    2. **Global Cauchy-Schwarz Optimality over ALL 2-Step Schedules**: For *any* 2-step implicit-midpoint
       trajectory `(0, i₀) → (v₁, i₁) → (V_bus, i₂)` of equal step `dt > 0`, total Joule loss decomposes as
       `E_J_any = (R · C² · V_bus²) / (2 · dt) + ((dt · R) / 2) · (i_mid1 - i_mid2)² ≥ E_J_2step`!
    3. **Snubber-Loss Elimination vs Critically-Damped Direct Hot-Plug (`R_crit = dt / C`)**:
       Eliminating 2-step hot-plug overshoot via series snubber/precharge damping `R_crit = dt / C`
       always burns `(C · V_bus²) / 2` in heat; for every underdamped rail (`R · C < dt`, `V_bus > 0`),
       the switched-tap deadbeat precharge saves strictly positive energy
       `(C · V_bus²) / 2 - E_J_2step = (((dt - R · C) / dt) * ((C · V_bus²) / 2)) > 0`! -/
theorem invented_deadbeat_precharge_halves_dissipation
    {R L C dt V_single V1_any V2_any V_bus i0_s i1_s i0_a v1_a i1_a i2_a : F}
    (hR : (0 : F) ≤ R) (hC : (0 : F) < C) (hdt : (0 : F) < dt) (hV : (0 : F) < V_bus)
    (h_single : m49_IsRLCMidpointStep R L C dt V_single 0 i0_s V_bus i1_s)
    (h_any1 : m49_IsRLCMidpointStep R L C dt V1_any 0 i0_a v1_a i1_a)
    (h_any2 : m49_IsRLCMidpointStep R L C dt V2_any v1_a i1_a V_bus i2_a) :
    let E_J_2step : F := (R * sq C * sq V_bus) / (2 * dt)
    m49_stepJouleLoss R dt i0_s i1_s = (R * sq C * sq V_bus) / dt ∧
    E_J_2step = m49_stepJouleLoss R dt i0_s i1_s / 2 ∧
    m49_stepJouleLoss R dt i0_a i1_a + m49_stepJouleLoss R dt i1_a i2_a =
      E_J_2step + ((dt * R) / 2) * sq (((i0_a + i1_a) / 2) - ((i1_a + i2_a) / 2)) ∧
    E_J_2step ≤ m49_stepJouleLoss R dt i0_a i1_a + m49_stepJouleLoss R dt i1_a i2_a ∧
    (C * sq V_bus) / 2 - E_J_2step = ((dt - R * C) / dt) * ((C * sq V_bus) / 2) ∧
    (R * C < dt → (0 : F) < (C * sq V_bus) / 2 - E_J_2step) := by
  dsimp only
  have hdt_nz : dt ≠ 0 := ne_of_gt hdt
  have hdt2_nz : sq dt ≠ 0 := ne_of_gt (sq_pos_of_ne_zero hdt_nz)
  have h2dt_nz : 2 * dt ≠ 0 := mul_ne_zero two_ne_zero hdt_nz
  have h_im_s : (i0_s + i1_s) / 2 = (C * V_bus) / dt := by
    apply (eq_div_iff_mul_eq hdt_nz).mpr
    rw [← h_single.cap_law, sub_zero]
  have hJ_single : m49_stepJouleLoss R dt i0_s i1_s = (R * sq C * sq V_bus) / dt := by
    unfold m49_stepJouleLoss
    rw [h_im_s, m49_sq_div hdt_nz, m49_sq_mul C V_bus,
        m49_mul_div_assoc R (sq C * sq V_bus) (sq dt),
        m49_mul_div_assoc dt (R * (sq C * sq V_bus)) (sq dt),
        ← mul_assoc R (sq C) (sq V_bus)]
    unfold sq
    exact m49_mul_div_mul_left hdt_nz hdt_nz
  have h_half :
      (R * sq C * sq V_bus) / (2 * dt) = m49_stepJouleLoss R dt i0_s i1_s / 2 := by
    rw [hJ_single, m49_div_div hdt_nz two_ne_zero, mul_comm dt 2]
  let im1 : F := (i0_a + i1_a) / 2
  let im2 : F := (i1_a + i2_a) / 2
  have h_im_sum : im1 + im2 = (C * V_bus) / dt := by
    apply (eq_div_iff_mul_eq hdt_nz).mpr
    calc dt * (im1 + im2)
      _ = dt * im1 + dt * im2 := mul_add dt im1 im2
      _ = C * (v1_a - 0) + C * (V_bus - v1_a) := by rw [← h_any1.cap_law, ← h_any2.cap_law]
      _ = C * ((V_bus - v1_a) + (v1_a - 0)) := by
          rw [← mul_add C, add_comm (v1_a - 0) (V_bus - v1_a)]
      _ = C * V_bus := by rw [sub_add_sub_cancel, sub_zero]
  have h_cauchy :
      m49_stepJouleLoss R dt i0_a i1_a + m49_stepJouleLoss R dt i1_a i2_a =
      (R * sq C * sq V_bus) / (2 * dt) + ((dt * R) / 2) * sq (im1 - im2) := by
    unfold m49_stepJouleLoss
    show dt * (R * sq im1) + dt * (R * sq im2) =
         (R * sq C * sq V_bus) / (2 * dt) + ((dt * R) / 2) * sq (im1 - im2)
    have h_f : dt * (R * sq im1) + dt * (R * sq im2) = (dt * R) * (sq im1 + sq im2) := by
      rw [← mul_assoc dt R (sq im1), ← mul_assoc dt R (sq im2), ← mul_add (dt * R)]
    rw [h_f, m49_two_step_cauchy_variance im1 im2, mul_add (dt * R),
        h_im_sum, m49_sq_div hdt_nz, m49_sq_mul C V_bus,
        m49_div_div hdt2_nz two_ne_zero]
    have h_t1 : (dt * R) * ((sq C * sq V_bus) / (sq dt * 2)) =
        (R * sq C * sq V_bus) / (2 * dt) := by
      rw [m49_mul_div_assoc (dt * R) (sq C * sq V_bus) (sq dt * 2),
          mul_assoc dt R (sq C * sq V_bus),
          ← mul_assoc R (sq C) (sq V_bus)]
      unfold sq
      have h_d : (dt * dt) * 2 = dt * (2 * dt) := by
        rw [mul_assoc dt dt 2, mul_comm dt 2]
      rw [h_d]
      exact m49_mul_div_mul_left hdt_nz h2dt_nz
    have h_t2 : (dt * R) * (sq (im1 - im2) / 2) = ((dt * R) / 2) * sq (im1 - im2) := by
      rw [m49_mul_div_assoc (dt * R) (sq (im1 - im2)) 2,
          mul_comm ((dt * R) / 2) (sq (im1 - im2)),
          m49_mul_div_assoc (sq (im1 - im2)) (dt * R) 2,
          mul_comm (sq (im1 - im2)) (dt * R)]
    rw [h_t1, h_t2]
  have h_le_any :
      (R * sq C * sq V_bus) / (2 * dt) ≤
      m49_stepJouleLoss R dt i0_a i1_a + m49_stepJouleLoss R dt i1_a i2_a := by
    apply hyst_sub_nonneg_iff.mp
    rw [h_cauchy, add_comm ((R * sq C * sq V_bus) / (2 * dt)), add_sub_cancel]
    exact mul_nonneg (m49_div_nonneg (mul_nonneg (le_of_lt hdt) hR) two_pos) (sq_nonneg _)
  have h_snubber_clean :
      (C * sq V_bus) / 2 - (R * sq C * sq V_bus) / (2 * dt) =
      ((dt - R * C) / dt) * ((C * sq V_bus) / 2) := by
    rw [m49_div_mul_div hdt_nz two_ne_zero, mul_comm dt 2]
    have h_l : (C * sq V_bus) / 2 = (dt * (C * sq V_bus)) / (2 * dt) := by
      rw [mul_comm 2 dt]
      exact (m49_mul_div_mul_left hdt_nz two_ne_zero).symm
    rw [h_l, ← m49_sub_div]
    have h_num : dt * (C * sq V_bus) - R * sq C * sq V_bus = (dt - R * C) * (C * sq V_bus) := by
      rw [sub_mul dt (R * C) (C * sq V_bus)]
      have h_rc : (R * C) * (C * sq V_bus) = R * sq C * sq V_bus := by
        unfold sq
        rw [← mul_assoc (R * C) C (V_bus * V_bus), mul_assoc R C C]
      rw [h_rc]
    rw [h_num]
  refine ⟨hJ_single, h_half, h_cauchy, h_le_any, h_snubber_clean, ?_⟩
  intro h_under
  rw [h_snubber_clean]
  exact OrderedField.mul_pos (div_pos (sub_pos_of_lt h_under) hdt)
    (div_pos (OrderedField.mul_pos hC (sq_pos_of_ne_zero (ne_of_gt hV))) two_pos)

/-- **Theorem 49.10 (`invented_deadbeat_precharge_universal_no_overshoot_under_lc_mismatch`)**:
    **Universal Zero-Overshoot & Quadratic Voltage Error Theorem under Arbitrary `(L, C)` Tolerance**:
    When the resistive-corrected single tap `V_tap = m49_deadbeatTapVoltage R C dt V_bus` is applied
    for two steps `dt > 0` to an `R-L-C` load whose actual `(L, C)` deviates **arbitrarily** from
    resonance (`e_LC = 4·L·C - dt² ≠ 0`), for **EVERY** `R ≥ 0, L > 0, C > 0, dt > 0, V_bus > 0`:
    1. `v₂ - V_bus = -(V_bus · (4·L·C - dt²)²) / D²` (purely quadratic `O(e_LC²)` — **zero first-order error**!);
    2. `i₂ = (4 · C · V_bus · (4·L·C - dt²) · (dt + R·C)) / D²`;
    3. **Universal Zero-Overshoot Guarantee**: `v₂ ≤ V_bus` ALWAYS holds regardless of how large or small
       the actual cable/trace inductance `L > 0` is! -/
theorem invented_deadbeat_precharge_universal_no_overshoot_under_lc_mismatch
    {R L C dt V_bus v1 i1 v2 i2 : F}
    (hR : (0 : F) ≤ R) (hL : (0 : F) < L) (hC : (0 : F) < C) (hdt : (0 : F) < dt)
    (hV : (0 : F) < V_bus)
    (h1 : m49_IsRLCMidpointStep R L C dt (m49_deadbeatTapVoltage R C dt V_bus) 0 0 v1 i1)
    (h2 : m49_IsRLCMidpointStep R L C dt (m49_deadbeatTapVoltage R C dt V_bus) v1 i1 v2 i2) :
    v2 - V_bus = -((V_bus * sq (4 * L * C - sq dt)) / sq (m49_stepDenom R L C dt)) ∧
    i2 = (4 * C * V_bus * (4 * L * C - sq dt) * (dt + R * C)) / sq (m49_stepDenom R L C dt) ∧
    v2 ≤ V_bus := by
  let D : F := m49_stepDenom R L C dt
  let p : F := 4 * L * C
  let q : F := 2 * R * C * dt
  let s : F := sq dt
  have hD_pos : (0 : F) < D := m49_stepDenom_pos hR hL hC hdt
  have hD_nz : D ≠ 0 := ne_of_gt hD_pos
  have hD2_pos : (0 : F) < sq D := sq_pos_of_ne_zero hD_nz
  have hD2_nz : sq D ≠ 0 := ne_of_gt hD2_pos
  have hdt_nz : dt ≠ 0 := ne_of_gt hdt
  have h2dt_nz : 2 * dt ≠ 0 := mul_ne_zero two_ne_zero hdt_nz
  have h_gen := m49_two_steps_const_drive_from_zero hD_nz h1 h2
  have h_4s_tap : (4 * s) * m49_deadbeatTapVoltage R C dt V_bus = V_bus * (2 * s + q) := by
    dsimp [s, q]
    unfold m49_deadbeatTapVoltage sq
    have h_4d2 : (4 * (dt * dt)) = (2 * dt) * (2 * dt) := by
      rw [m49_four_eq_two_mul_two]
      exact mul_mul_mul_comm 2 2 dt dt
    calc (4 * (dt * dt)) * ((V_bus * (dt + R * C)) / (2 * dt))
      _ = (2 * dt) * ((2 * dt) * ((V_bus * (dt + R * C)) / (2 * dt))) := by
          rw [h_4d2, mul_assoc (2 * dt) (2 * dt) _]
      _ = (2 * dt) * (V_bus * (dt + R * C)) := by rw [mul_div_cancel_left _ h2dt_nz]
      _ = V_bus * ((2 * dt) * (dt + R * C)) := by
          rw [← mul_assoc (2 * dt) V_bus _, mul_comm (2 * dt) V_bus, mul_assoc]
      _ = V_bus * (2 * (dt * dt) + 2 * R * C * dt) := by
          have h_2sq : (2 * dt) * (dt + R * C) = 2 * (dt * dt) + 2 * R * C * dt := by
            rw [mul_add (2 * dt) dt (R * C), mul_assoc 2 dt dt]
            have h_rc : (2 * dt) * (R * C) = 2 * R * C * dt := by
              rw [mul_assoc 2 dt (R * C), mul_comm dt (R * C), ← mul_assoc 2 (R * C) dt,
                  ← mul_assoc 2 R C]
            rw [h_rc]
          rw [h_2sq]
  have h_prod_diff_sq : (2 * p + q) * (2 * s + q) = sq D - sq (p - s) := by
    have h_plus : D + (p - s) = 2 * p + q := by
      dsimp [D]
      unfold m49_stepDenom
      show (p + q + s) + (p - s) = 2 * p + q
      rw [sub_eq_add_neg p s, add_add_add_comm (p + q) s p (-s),
          add_neg_cancel s, add_zero,
          add_comm (p + q) p, ← add_assoc p p q, ← m49_two_mul p]
    have h_minus : D - (p - s) = 2 * s + q := by
      dsimp [D]
      unfold m49_stepDenom
      calc ((p + q) + s) - (p - s)
        _ = ((p + q) + s) + (s - p) := by rw [sub_eq_add_neg _ (p - s), neg_sub p s]
        _ = ((p + q) + (s - p)) + s := by
            rw [add_assoc (p + q) s (s - p), add_comm s (s - p), ← add_assoc]
        _ = (q + ((s - p) + p)) + s := by
            rw [add_comm p q, add_assoc q p (s - p), add_comm p (s - p)]
        _ = (q + s) + s := by rw [sub_add_cancel s p]
        _ = 2 * s + q := by rw [add_assoc q s s, ← m49_two_mul s, add_comm q (2 * s)]
    rw [← h_plus, ← h_minus]
    exact m49_diff_of_squares D (p - s)
  have hv2_err :
      v2 - V_bus = -((V_bus * sq (p - s)) / sq D) := by
    rw [h_gen.2.2.1]
    have h_num_v2 :
        4 * s * (2 * p + q) * m49_deadbeatTapVoltage R C dt V_bus =
        V_bus * (sq D - sq (p - s)) := by
      calc ((4 * s) * (2 * p + q)) * m49_deadbeatTapVoltage R C dt V_bus
        _ = (2 * p + q) * ((4 * s) * m49_deadbeatTapVoltage R C dt V_bus) := by
            rw [mul_comm (4 * s) (2 * p + q), mul_assoc]
        _ = (2 * p + q) * (V_bus * (2 * s + q)) := by rw [h_4s_tap]
        _ = V_bus * ((2 * p + q) * (2 * s + q)) := by
            rw [← mul_assoc (2 * p + q) V_bus (2 * s + q),
                mul_comm (2 * p + q) V_bus, mul_assoc]
        _ = V_bus * (sq D - sq (p - s)) := by rw [h_prod_diff_sq]
    show (4 * s * (2 * p + q) * m49_deadbeatTapVoltage R C dt V_bus) / sq D - V_bus =
         -((V_bus * sq (p - s)) / sq D)
    rw [h_num_v2, mul_sub V_bus (sq D) (sq (p - s)), m49_sub_div,
        mul_div_cancel_right V_bus hD2_nz,
        sub_eq_add_neg (V_bus - (V_bus * sq (p - s)) / sq D) V_bus,
        sub_eq_add_neg V_bus ((V_bus * sq (p - s)) / sq D),
        add_assoc V_bus (-((V_bus * sq (p - s)) / sq D)) (-V_bus),
        add_comm (-((V_bus * sq (p - s)) / sq D)) (-V_bus),
        ← add_assoc V_bus (-V_bus), add_neg_cancel V_bus, zero_add]
  have hi2_form :
      i2 = (4 * C * V_bus * (p - s) * (dt + R * C)) / sq D := by
    rw [h_gen.2.2.2]
    show (2 * (4 * C * dt) * (p - s) * m49_deadbeatTapVoltage R C dt V_bus) / sq D =
         (4 * C * V_bus * (p - s) * (dt + R * C)) / sq D
    apply congrArg (fun x => x / sq D)
    unfold m49_deadbeatTapVoltage
    calc (2 * (4 * C * dt) * (p - s)) * ((V_bus * (dt + R * C)) / (2 * dt))
      _ = ((4 * C) * (p - s)) * ((2 * dt) * ((V_bus * (dt + R * C)) / (2 * dt))) := by
          have h_2_4Cd : 2 * (4 * C * dt) = (4 * C) * (2 * dt) := by
            rw [← mul_assoc 2 (4 * C) dt, mul_comm 2 (4 * C), mul_assoc (4 * C) 2 dt]
          rw [h_2_4Cd, mul_assoc (4 * C) (2 * dt) (p - s),
              mul_comm (2 * dt) (p - s), ← mul_assoc (4 * C) (p - s) (2 * dt),
              mul_assoc ((4 * C) * (p - s)) (2 * dt) _]
      _ = ((4 * C) * (p - s)) * (V_bus * (dt + R * C)) := by
          rw [mul_div_cancel_left _ h2dt_nz]
      _ = 4 * C * V_bus * (p - s) * (dt + R * C) := by
          rw [← mul_assoc ((4 * C) * (p - s)) V_bus (dt + R * C),
              mul_assoc (4 * C) (p - s) V_bus, mul_comm (p - s) V_bus,
              ← mul_assoc (4 * C) V_bus (p - s)]
  have hv2_le : v2 ≤ V_bus := by
    apply hyst_sub_nonneg_iff.mp
    have h_pos_diff : V_bus - v2 = (V_bus * sq (p - s)) / sq D := by
      rw [← neg_sub v2 V_bus, hv2_err, neg_neg]
    rw [h_pos_diff]
    exact m49_div_nonneg (mul_nonneg (le_of_lt hV) (sq_nonneg (p - s))) hD2_pos
  exact ⟨hv2_err, hi2_form, hv2_le⟩

/-- **Theorem 49.11 (`invented_deadbeat_precharge_tolerance_residual_energy_bound`)**:
    **Exact Closed-Form Quadratic Residual Ringing Energy & Certified Tolerance Bound**:
    Under arbitrary `(L, C)` resonant timing mismatch `e_LC = 4·L·C - dt²` with the resistive-corrected
    single tap `V_tap = m49_deadbeatTapVoltage R C dt V_bus`:
    1. **Exact Closed-Form Rational Residual Energy (`O(e_LC²)`, zero first-order sensitivity!)**:
       `E_ring = (((C · V_bus²) / 2) · (4·L·C - dt²)² · ((4·L·C - dt²)² + 16·L·C·(dt + R·C)²)) / D⁴`;
    2. **Exact Lossless Cancellation (`R = 0`)**:
       At `R = 0`, `E_ring = ((C · V_bus²) / 2) · ((4·L·C - dt²)² / (4·L·C + dt²)²)`;
    3. **Certified Upper Bound (`4·L·C ≤ dt²`, `R ≥ 0`)**:
       Whenever actual inductance is at or below nominal (`4·L·C ≤ dt²`),
       `E_ring ≤ ((C · V_bus²) / 2) · ((4·L·C - dt²)² / D²)`! -/
theorem invented_deadbeat_precharge_tolerance_residual_energy_bound
    {R L C dt V_bus v1 i1 v2 i2 : F}
    (hR : (0 : F) ≤ R) (hL : (0 : F) < L) (hC : (0 : F) < C) (hdt : (0 : F) < dt)
    (hV : (0 : F) < V_bus)
    (h1 : m49_IsRLCMidpointStep R L C dt (m49_deadbeatTapVoltage R C dt V_bus) 0 0 v1 i1)
    (h2 : m49_IsRLCMidpointStep R L C dt (m49_deadbeatTapVoltage R C dt V_bus) v1 i1 v2 i2) :
    let D : F := m49_stepDenom R L C dt
    let e_LC : F := 4 * L * C - sq dt
    m49_residualRingingEnergy L C V_bus v2 i2 =
      (((C * sq V_bus) / 2) * sq e_LC *
        (sq e_LC + (4 * 4) * L * C * sq (dt + R * C))) / sq (sq D) ∧
    (R = 0 →
      m49_residualRingingEnergy L C V_bus v2 i2 =
        ((C * sq V_bus) / 2) * (sq e_LC / sq (4 * L * C + sq dt))) ∧
    (4 * L * C ≤ sq dt →
      m49_residualRingingEnergy L C V_bus v2 i2 ≤
        ((C * sq V_bus) / 2) * (sq e_LC / sq D)) := by
  dsimp only
  let D : F := m49_stepDenom R L C dt
  let e_LC : F := 4 * L * C - sq dt
  let w : F := dt + R * C
  have hD_pos : (0 : F) < D := m49_stepDenom_pos hR hL hC hdt
  have hD_nz : D ≠ 0 := ne_of_gt hD_pos
  have hD2_pos : (0 : F) < sq D := sq_pos_of_ne_zero hD_nz
  have hD2_nz : sq D ≠ 0 := ne_of_gt hD2_pos
  have hD4_pos : (0 : F) < sq (sq D) := sq_pos_of_ne_zero hD2_nz
  have hD4_nz : sq (sq D) ≠ 0 := ne_of_gt hD4_pos
  have h_mis := invented_deadbeat_precharge_universal_no_overshoot_under_lc_mismatch
    hR hL hC hdt hV h1 h2
  have h_exact :
      m49_residualRingingEnergy L C V_bus v2 i2 =
      (((C * sq V_bus) / 2) * sq e_LC *
        (sq e_LC + (4 * 4) * L * C * sq w)) / sq (sq D) := by
    unfold m49_residualRingingEnergy
    rw [h_mis.1, h_mis.2.1, m49_sq_neg,
        m49_sq_div hD2_nz, m49_sq_div hD2_nz,
        m49_sq_mul V_bus (sq e_LC)]
    have h_cap_term :
        (C * ((sq V_bus * sq (sq e_LC)) / sq (sq D))) / 2 =
        (((C * sq V_bus) / 2) * sq e_LC * sq e_LC) / sq (sq D) := by
      rw [m49_mul_div_assoc C (sq V_bus * sq (sq e_LC)) (sq (sq D)),
          ← mul_assoc C (sq V_bus) (sq (sq e_LC)),
          m49_div_div hD4_nz two_ne_zero,
          mul_comm (sq (sq D)) 2]
      have h_sq_e : sq e_LC * sq e_LC = sq (sq e_LC) := rfl
      have h_r :
          (((C * sq V_bus) / 2) * sq e_LC * sq e_LC) / sq (sq D) =
          ((C * sq V_bus) * sq (sq e_LC)) / (2 * sq (sq D)) := by
        rw [mul_assoc ((C * sq V_bus) / 2) (sq e_LC) (sq e_LC), h_sq_e,
            mul_comm ((C * sq V_bus) / 2) (sq (sq e_LC)),
            m49_mul_div_assoc (sq (sq e_LC)) (C * sq V_bus) 2,
            mul_comm (sq (sq e_LC)) (C * sq V_bus),
            m49_div_div two_ne_zero hD4_nz]
      rw [h_r]
    have h_ind_term :
        (L * (sq (4 * C * V_bus * e_LC * w) / sq (sq D))) / 2 =
        (((C * sq V_bus) / 2) * sq e_LC * ((4 * 4) * L * C * sq w)) / sq (sq D) := by
      rw [m49_mul_div_assoc L (sq (4 * C * V_bus * e_LC * w)) (sq (sq D)),
          m49_div_div hD4_nz two_ne_zero, mul_comm (sq (sq D)) 2]
      have h_r :
          (((C * sq V_bus) / 2) * sq e_LC * ((4 * 4) * L * C * sq w)) / sq (sq D) =
          (((C * sq V_bus) * sq e_LC * ((4 * 4) * L * C * sq w))) / (2 * sq (sq D)) := by
        rw [mul_assoc ((C * sq V_bus) / 2) (sq e_LC) ((4 * 4) * L * C * sq w),
            mul_comm ((C * sq V_bus) / 2) _,
            m49_mul_div_assoc _ (C * sq V_bus) 2,
            mul_comm _ (C * sq V_bus),
            ← mul_assoc (C * sq V_bus) (sq e_LC) _,
            m49_div_div two_ne_zero hD4_nz]
      rw [h_r]
      apply congrArg (fun x => x / (2 * sq (sq D)))
      rw [m49_sq_mul (4 * C * V_bus * e_LC) w,
          m49_sq_mul (4 * C * V_bus) e_LC,
          m49_sq_mul (4 * C) V_bus,
          m49_sq_mul 4 C]
      unfold sq
      calc L * (((((4 * 4) * (C * C)) * (V_bus * V_bus)) * (e_LC * e_LC)) * (w * w))
        _ = ((C * (V_bus * V_bus)) * (e_LC * e_LC)) * ((((4 * 4) * L) * C) * (w * w)) := by
            have h_44C : L * ((4 * 4) * (C * C)) = (((4 * 4) * L) * C) * C := by
              rw [← mul_assoc L (4 * 4) (C * C), mul_comm L (4 * 4),
                  ← mul_assoc ((4 * 4) * L) C C]
            rw [← mul_assoc L (((4 * 4) * (C * C)) * (V_bus * V_bus) * (e_LC * e_LC)) (w * w),
                ← mul_assoc L (((4 * 4) * (C * C)) * (V_bus * V_bus)) (e_LC * e_LC),
                ← mul_assoc L ((4 * 4) * (C * C)) (V_bus * V_bus),
                h_44C,
                mul_assoc (((4 * 4) * L) * C) C (V_bus * V_bus),
                mul_comm (((4 * 4) * L) * C) (C * (V_bus * V_bus)),
                mul_assoc (C * (V_bus * V_bus)) (((4 * 4) * L) * C) (e_LC * e_LC),
                mul_comm (((4 * 4) * L) * C) (e_LC * e_LC),
                ← mul_assoc (C * (V_bus * V_bus)) (e_LC * e_LC) (((4 * 4) * L) * C),
                mul_assoc ((C * (V_bus * V_bus)) * (e_LC * e_LC)) (((4 * 4) * L) * C) (w * w)]
    rw [h_cap_term, h_ind_term, ← m49_add_div, ← mul_add (((C * sq V_bus) / 2) * sq e_LC)]
  have h_D_decomp : D = e_LC + (2 * dt) * w := by
    dsimp [D, e_LC, w]
    unfold m49_stepDenom sq
    have h_4LC_split : 4 * L * C = (4 * L * C - dt * dt) + dt * dt :=
      (sub_add_cancel (4 * L * C) (dt * dt)).symm
    calc 4 * L * C + 2 * R * C * dt + dt * dt
      _ = ((4 * L * C - dt * dt) + dt * dt) + 2 * R * C * dt + dt * dt :=
          congrArg (fun x => x + 2 * R * C * dt + dt * dt) h_4LC_split
      _ = (4 * L * C - dt * dt) + ((dt * dt + dt * dt) + 2 * R * C * dt) := by
          rw [add_assoc (4 * L * C - dt * dt) (dt * dt) (2 * R * C * dt),
              add_assoc (4 * L * C - dt * dt) (dt * dt + 2 * R * C * dt) (dt * dt),
              add_comm (dt * dt + 2 * R * C * dt) (dt * dt),
              ← add_assoc (dt * dt) (dt * dt) (2 * R * C * dt)]
      _ = (4 * L * C - dt * dt) + (2 * dt) * (dt + R * C) := by
          rw [← m49_two_mul (dt * dt), ← mul_assoc 2 dt dt]
          have h_rc : 2 * R * C * dt = (2 * dt) * (R * C) := by
            rw [mul_assoc 2 R C, mul_assoc 2 (R * C) dt,
                mul_comm (R * C) dt, ← mul_assoc 2 dt (R * C)]
          rw [h_rc, ← mul_add (2 * dt) dt (R * C)]
  have h_num_diff :
      sq D - (sq e_LC + (4 * 4) * L * C * sq w) =
      (4 * R * C) * (sq dt - 4 * L * C) * w := by
    have h_sqD : sq D = sq e_LC + (4 * dt * w) * e_LC + 4 * sq dt * sq w := by
      rw [h_D_decomp, m49_sq_add e_LC ((2 * dt) * w),
          m49_sq_mul (2 * dt) w, m49_sq_mul 2 dt]
      have h_sq2 : sq (2 : F) = 4 := m49_four_eq_two_mul_two.symm
      rw [h_sq2]
      have h_mid : 2 * (e_LC * ((2 * dt) * w)) = (4 * dt * w) * e_LC := by
        calc 2 * (e_LC * ((2 * dt) * w))
          _ = ((2 * (2 * dt)) * w) * e_LC := by
              rw [mul_comm e_LC ((2 * dt) * w),
                  ← mul_assoc 2 ((2 * dt) * w) e_LC,
                  ← mul_assoc 2 (2 * dt) w]
          _ = (4 * dt * w) * e_LC := by
              rw [← mul_assoc 2 2 dt, ← m49_four_eq_two_mul_two]
      rw [h_mid]
    have h_16LC : (4 * 4) * L * C * sq w = (4 * sq w) * e_LC + 4 * sq dt * sq w := by
      have h_4LC : 4 * L * C = e_LC + sq dt := by
        dsimp [e_LC]
        exact (sub_add_cancel (4 * L * C) (sq dt)).symm
      calc ((4 * 4) * L) * C * sq w
        _ = (4 * (4 * L * C)) * sq w := by
            rw [mul_assoc (4 * 4) L C, mul_assoc 4 4 (L * C), ← mul_assoc 4 L C]
        _ = (4 * (e_LC + sq dt)) * sq w := by rw [h_4LC]
        _ = (4 * sq w) * e_LC + 4 * sq dt * sq w := by
            rw [mul_add 4 e_LC (sq dt), add_mul,
                mul_assoc 4 e_LC (sq w), mul_comm e_LC (sq w), ← mul_assoc 4 (sq w) e_LC]
    rw [h_sqD, h_16LC]
    have h_cancel :
        (sq e_LC + (4 * dt * w) * e_LC + 4 * sq dt * sq w) -
          (sq e_LC + ((4 * sq w) * e_LC + 4 * sq dt * sq w)) =
        ((4 * dt * w) - (4 * sq w)) * e_LC := by
      rw [add_assoc (sq e_LC) ((4 * dt * w) * e_LC) (4 * sq dt * sq w),
          sub_eq_add_neg _ (sq e_LC + _), neg_add,
          add_add_add_comm, add_neg_cancel (sq e_LC), zero_add,
          neg_add ((4 * sq w) * e_LC) (4 * sq dt * sq w),
          add_add_add_comm, add_neg_cancel (4 * sq dt * sq w), add_zero,
          ← sub_eq_add_neg, ← sub_mul (4 * dt * w) (4 * sq w) e_LC]
    rw [h_cancel]
    have h_dw : (4 * dt * w) - (4 * sq w) = -((4 * R * C) * w) := by
      unfold sq
      have h_f : (4 * dt) * w - 4 * (w * w) = (4 * (dt - w)) * w := by
        rw [← mul_assoc 4 w w, ← sub_mul (4 * dt) (4 * w) w, ← mul_sub (4 : F) dt w]
      have h_d_sub_w : dt - w = -(R * C) := by
        dsimp [w]
        rw [sub_eq_add_neg dt (dt + R * C), neg_add, ← add_assoc,
            add_neg_cancel dt, zero_add]
      rw [h_f, h_d_sub_w, mul_neg, neg_mul, ← mul_assoc 4 R C]
    have h_neg_e : -e_LC = sq dt - 4 * L * C := neg_sub (4 * L * C) (sq dt)
    rw [h_dw]
    calc -((4 * R * C) * w) * e_LC
      _ = ((4 * R * C) * w) * (-e_LC) := by rw [neg_mul, ← mul_neg]
      _ = (4 * R * C) * (sq dt - 4 * L * C) * w := by
          rw [h_neg_e, mul_assoc (4 * R * C) w (sq dt - 4 * L * C),
              mul_comm w (sq dt - 4 * L * C), ← mul_assoc]
  refine ⟨h_exact, ?_, ?_⟩
  · intro hR0
    have h_eq_sqD : sq e_LC + (4 * 4) * L * C * sq w = sq D := by
      apply sub_eq_zero_iff.mp
      rw [← neg_sub (sq D) _, h_num_diff, hR0, mul_zero, zero_mul, zero_mul, zero_mul, neg_zero]
    have hD_R0 : D = 4 * L * C + sq dt := by
      dsimp [D]
      unfold m49_stepDenom
      rw [hR0, mul_zero, zero_mul, zero_mul, add_zero]
    have h_sqsq : sq (sq D) = sq D * sq D := rfl
    rw [h_exact, h_eq_sqD, h_sqsq,
        m49_mul_div_mul_right hD2_nz hD2_nz,
        ← m49_mul_div_assoc ((C * sq V_bus) / 2) (sq e_LC) (sq D),
        hD_R0]
  · intro h_le_dt2
    rw [h_exact]
    have h_num_le_sqD : sq e_LC + (4 * 4) * L * C * sq w ≤ sq D := by
      apply hyst_sub_nonneg_iff.mp
      rw [h_num_diff]
      have h4RC_nn : (0 : F) ≤ 4 * R * C :=
        mul_nonneg (mul_nonneg (le_of_lt four_pos) hR) (le_of_lt hC)
      have hw_nn : (0 : F) ≤ w :=
        le_of_lt (add_pos_of_pos_of_nonneg hdt (mul_nonneg hR (le_of_lt hC)))
      exact mul_nonneg (mul_nonneg h4RC_nn (hyst_sub_nonneg_iff.mpr h_le_dt2)) hw_nn
    have h_pref_nn : (0 : F) ≤ ((C * sq V_bus) / 2) * sq e_LC :=
      mul_nonneg (m49_div_nonneg (mul_nonneg (le_of_lt hC) (sq_nonneg V_bus)) two_pos)
        (sq_nonneg e_LC)
    have h_prod_le := m49_mul_le_mul_of_nonneg_left h_num_le_sqD h_pref_nn
    have h_div_le := m49_div_le_div_of_nonneg_right h_prod_le hD4_pos
    have h_cancel_rhs :
        ((((C * sq V_bus) / 2) * sq e_LC) * sq D) / sq (sq D) =
        ((C * sq V_bus) / 2) * (sq e_LC / sq D) := by
      have h_sqsq : sq (sq D) = sq D * sq D := rfl
      rw [h_sqsq, m49_mul_div_mul_right hD2_nz hD2_nz,
          m49_mul_div_assoc ((C * sq V_bus) / 2) (sq e_LC) (sq D)]
    rw [h_cancel_rhs] at h_div_le
    exact h_div_le

/-- **Theorem 49.12 (`invented_deadbeat_precharge_resistance_mismatch_quadratic_energy`)**:
    **Parasitic-ESR & Contact-Resistance Mismatch Theorem**:
    At resonant self-timing `dt² = 4·L·C`, if the precharge tap is synthesized from a nominal
    resistance estimate `R_nom` (`V_tap_nom = m49_deadbeatTapVoltage R_nom C dt V_bus`) while the
    actual cable/contactor resistance is `R ≥ 0`:
    1. **Terminal inductor current STILL vanishes identically** (`i₂ = 0`, zero magnetic kickback!);
    2. **Terminal voltage error**: `v₂ - V_bus = -(C · V_bus · (R - R_nom)) / (dt + R · C)`;
    3. **Exact quadratic residual energy**:
       `m49_residualRingingEnergy L C V_bus v₂ i₂ = ((C · V_bus²) / 2) · ((C · (R - R_nom))² / (dt + R · C)²)`! -/
theorem invented_deadbeat_precharge_resistance_mismatch_quadratic_energy
    {R R_nom L C dt V_bus v1 i1 v2 i2 : F}
    (hR : (0 : F) ≤ R) (hL : (0 : F) < L) (hC : (0 : F) < C) (hdt : (0 : F) < dt)
    (h_res : sq dt = 4 * L * C)
    (h1 : m49_IsRLCMidpointStep R L C dt (m49_deadbeatTapVoltage R_nom C dt V_bus) 0 0 v1 i1)
    (h2 : m49_IsRLCMidpointStep R L C dt (m49_deadbeatTapVoltage R_nom C dt V_bus) v1 i1 v2 i2) :
    i2 = 0 ∧
    v2 - V_bus = -((C * V_bus * (R - R_nom)) / (dt + R * C)) ∧
    m49_residualRingingEnergy L C V_bus v2 i2 =
      ((C * sq V_bus) / 2) * (sq (C * (R - R_nom)) / sq (dt + R * C)) := by
  have h_traj := m49_resonant_two_steps_const_drive hR hL hC hdt h_res h1 h2
  have hw_pos : (0 : F) < dt + R * C :=
    add_pos_of_pos_of_nonneg hdt (mul_nonneg hR (le_of_lt hC))
  have hw_nz : dt + R * C ≠ 0 := ne_of_gt hw_pos
  have hw2_nz : sq (dt + R * C) ≠ 0 := ne_of_gt (sq_pos_of_ne_zero hw_nz)
  have hdt_nz : dt ≠ 0 := ne_of_gt hdt
  have h2dt_nz : 2 * dt ≠ 0 := mul_ne_zero two_ne_zero hdt_nz
  have hv2_val : v2 = (V_bus * (dt + R_nom * C)) / (dt + R * C) := by
    rw [h_traj.2.2.1]
    unfold m49_deadbeatTapVoltage
    have h_num : 2 * ((V_bus * (dt + R_nom * C)) / (2 * dt)) * dt = V_bus * (dt + R_nom * C) := by
      calc (2 * ((V_bus * (dt + R_nom * C)) / (2 * dt))) * dt
        _ = (2 * dt) * ((V_bus * (dt + R_nom * C)) / (2 * dt)) := by
            rw [mul_comm (2 * _) dt, ← mul_assoc dt 2 _, mul_comm dt 2]
        _ = V_bus * (dt + R_nom * C) := mul_div_cancel_left _ h2dt_nz
    rw [h_num]
  have hv2_err : v2 - V_bus = -((C * V_bus * (R - R_nom)) / (dt + R * C)) := by
    rw [hv2_val]
    have h_vb : V_bus = (V_bus * (dt + R * C)) / (dt + R * C) :=
      (mul_div_cancel_right V_bus hw_nz).symm
    calc (V_bus * (dt + R_nom * C)) / (dt + R * C) - V_bus
      _ = (V_bus * (dt + R_nom * C)) / (dt + R * C) -
            (V_bus * (dt + R * C)) / (dt + R * C) := by
          exact congrArg (fun x => (V_bus * (dt + R_nom * C)) / (dt + R * C) - x) h_vb
      _ = (V_bus * ((dt + R_nom * C) - (dt + R * C))) / (dt + R * C) := by
          rw [← m49_sub_div, ← mul_sub V_bus]
      _ = -((C * V_bus * (R - R_nom)) / (dt + R * C)) := by
          have h_d : (dt + R_nom * C) - (dt + R * C) = -((R - R_nom) * C) := by
            rw [sub_eq_add_neg (dt + R_nom * C) (dt + R * C), neg_add,
                add_add_add_comm, add_neg_cancel dt, zero_add,
                ← sub_eq_add_neg (R_nom * C) (R * C),
                ← neg_sub (R * C) (R_nom * C), ← sub_mul R R_nom C]
          rw [h_d, mul_neg, m49_neg_div]
          apply congrArg (fun x => -(x / (dt + R * C)))
          rw [mul_comm (R - R_nom) C, ← mul_assoc V_bus C (R - R_nom), mul_comm V_bus C]
  have hE_ring :
      m49_residualRingingEnergy L C V_bus v2 i2 =
      ((C * sq V_bus) / 2) * (sq (C * (R - R_nom)) / sq (dt + R * C)) := by
    unfold m49_residualRingingEnergy
    have h_i0 : (L * sq i2) / 2 = 0 := by
      rw [h_traj.2.2.2, m49_sq_zero, mul_zero L, m49_zero_div]
    rw [h_i0, add_zero, hv2_err, m49_sq_neg, m49_sq_div hw_nz]
    have h_num_sq : sq (C * V_bus * (R - R_nom)) = sq V_bus * sq (C * (R - R_nom)) := by
      have h_re : C * V_bus * (R - R_nom) = V_bus * (C * (R - R_nom)) := by
        rw [mul_comm C V_bus, mul_assoc V_bus C (R - R_nom)]
      rw [h_re, m49_sq_mul]
    rw [h_num_sq,
        m49_mul_div_assoc C (sq V_bus * sq (C * (R - R_nom))) (sq (dt + R * C)),
        ← mul_assoc C (sq V_bus) (sq (C * (R - R_nom))),
        m49_div_div hw2_nz two_ne_zero,
        mul_comm (sq (dt + R * C)) 2,
        ← m49_div_mul_div two_ne_zero hw2_nz]
  exact ⟨h_traj.2.2.2, hv2_err, hE_ring⟩

end DeadbeatResonantPrechargeAndZeroRingPDNModule
