/-! ## Module 45: Emergent Adiabatic `N`-Step Staircase Capacitor Charging (`1 / N` Joule Loss Vanishing & Variational Optimal Schedule), Switched-Capacitor Voltage-Doubler Charge-Pump Conservation, & Reversible vs. Irreversible CMOS Bit-Erasure Entropy Floor -/

section AdiabaticChargingAndChargePumpModule

variable {F : Type u} [OrderedField F]

/-- Helper (`m45_natToField`): Constructive embedding `Nat → F` (`0 ↦ 0`, `n + 1 ↦ m45_natToField n + 1`)
    into any `OrderedField F` (`Init`-only, zero `Classical.choice`). -/
def m45_natToField : Nat → F
  | 0 => 0
  | n + 1 => m45_natToField n + 1

/-- Helper (`m45_pow`): Constructive natural-number power `x^k` in `OrderedField F`. -/
def m45_pow (x : F) : Nat → F
  | 0 => 1
  | k + 1 => m45_pow x k * x

/-- Helper (`m45_natToField_nonneg`): `0 ≤ m45_natToField n` for every `n : Nat`. -/
theorem m45_natToField_nonneg : ∀ (n : Nat), (0 : F) ≤ m45_natToField n
  | 0 => le_refl 0
  | n + 1 => add_nonneg (m45_natToField_nonneg n) (le_of_lt OrderedField.zero_lt_one)

/-- Helper (`m45_natToField_succ_pos`): `0 < m45_natToField (n + 1)` for every `n : Nat`,
    proved directly by induction over `OrderedField F`. -/
theorem m45_natToField_succ_pos : ∀ (n : Nat), (0 : F) < m45_natToField (n + 1)
  | 0 => by
    show (0 : F) < 0 + 1
    rw [zero_add]
    exact OrderedField.zero_lt_one
  | n + 1 => by
    show (0 : F) < m45_natToField (n + 1) + 1
    exact add_pos (m45_natToField_succ_pos n) OrderedField.zero_lt_one

/-- Helper (`m45_natToField_succ_ne_zero`): `m45_natToField (n + 1) ≠ 0`. -/
theorem m45_natToField_succ_ne_zero (n : Nat) : m45_natToField (F := F) (n + 1) ≠ 0 :=
  ne_of_gt (m45_natToField_succ_pos n)

/-- Helper (`m45_one_lt_natToField_succ_of_one_le`): `1 < m45_natToField (N + 1)` whenever `1 ≤ N`. -/
theorem m45_one_lt_natToField_succ_of_one_le {N : Nat} (hN : 1 ≤ N) :
    (1 : F) < m45_natToField (N + 1) := by
  cases N with
  | zero => cases hN
  | succ M =>
    show (1 : F) < m45_natToField (M + 1) + 1
    have h1 : (1 : F) + 0 < 1 + m45_natToField (M + 1) :=
      OrderedField.add_lt_add_left (m45_natToField_succ_pos M) 1
    rw [add_zero, add_comm 1 (m45_natToField (M + 1))] at h1
    exact h1

/-- Helper (`m45_two_mul`): `2 * x = x + x`. -/
private theorem m45_two_mul (x : F) : (2 : F) * x = x + x := by
  show ((1 : F) + 1) * x = x + x
  rw [add_mul, one_mul]

/-- Helper (`m45_mul_two`): `x * 2 = x + x`. -/
private theorem m45_mul_two (x : F) : x * (2 : F) = x + x := by
  rw [mul_comm, m45_two_mul]

/-- Helper (`m45_eq_of_mul_left_cancel`): Left multiplicative cancellation for `k ≠ 0`. -/
private theorem m45_eq_of_mul_left_cancel {a b k : F} (hk : k ≠ 0) (h : k * a = k * b) : a = b := by
  apply eq_of_mul_right_cancel hk
  rw [mul_comm a k, h, mul_comm k b]

/-- Helper (`m45_lt_of_mul_pos_right`): `a * c < b * c → a < b` for `0 < c`. -/
private theorem m45_lt_of_mul_pos_right {a b c : F} (hc : (0 : F) < c) (h : a * c < b * c) : a < b := by
  have h1 := mul_lt_mul_of_pos_right h (inv_pos hc)
  rw [mul_assoc a c (inv c), mul_assoc b c (inv c),
      mul_inv_cancel (ne_of_gt hc), mul_one, mul_one] at h1
  exact h1

/-- Helper (`m45_div_nonneg`): `0 ≤ a / b` for `0 ≤ a` and `0 < b`. -/
private theorem m45_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) : (0 : F) ≤ a / b := by
  rw [div_eq_mul_inv]
  exact mul_nonneg ha (le_of_lt (inv_pos hb))

/-- Helper (`m45_add_div`): `(a + b) / c = a / c + b / c`. -/
private theorem m45_add_div (a b c : F) : (a + b) / c = a / c + b / c := by
  rw [div_eq_mul_inv, add_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]

/-- Helper (`m45_sub_div`): `(a - b) / c = a / c - b / c`. -/
private theorem m45_sub_div (a b c : F) : (a - b) / c = a / c - b / c := by
  rw [div_eq_mul_inv, sub_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]

/-- Helper (`m45_div_div`): `(a / b) / c = a / (b * c)` for `b ≠ 0` and `c ≠ 0`. -/
private theorem m45_div_div (a : F) {b c : F} (hb : b ≠ 0) (hc : c ≠ 0) :
    (a / b) / c = a / (b * c) := by
  have hbc : b * c ≠ 0 := mul_ne_zero hb hc
  apply eq_of_mul_right_cancel hbc
  calc ((a / b) / c) * (b * c)
    _ = ((a / b) / c) * (c * b) := by rw [mul_comm b c]
    _ = (((a / b) / c) * c) * b := (mul_assoc ((a / b) / c) c b).symm
    _ = (a / b) * b := by rw [div_mul_cancel (a / b) hc]
    _ = a := div_mul_cancel a hb
    _ = (a / (b * c)) * (b * c) := (div_mul_cancel a hbc).symm

/-- Helper (`m45_sq_zero`): `sq 0 = 0`. -/
private theorem m45_sq_zero : sq (0 : F) = 0 := by
  unfold sq
  exact mul_zero 0

/-- Helper (`m45_sq_neg`): `sq (-x) = sq x`. -/
private theorem m45_sq_neg (x : F) : sq (-x) = sq x := by
  unfold sq
  exact neg_mul_neg x x

/-- Helper (`m45_sq_sub_comm`): `sq (a - b) = sq (b - a)`. -/
private theorem m45_sq_sub_comm (a b : F) : sq (a - b) = sq (b - a) := by
  rw [← neg_sub b a, m45_sq_neg]

/-- Helper (`m45_eq_zero_of_sq_eq_zero`): Constructive trichotomy proof that `sq x = 0 → x = 0`
    (zero `Classical.choice`). -/
private theorem m45_eq_zero_of_sq_eq_zero {x : F} (h : sq x = 0) : x = 0 := by
  cases OrderedField.lt_trichotomy x 0 with
  | inl hlt =>
    have hne : x ≠ 0 := fun h0 => OrderedField.lt_irrefl 0 (h0 ▸ hlt)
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

/-- Helper (`m45_finSum_const`): Summing constant `c` over `Fin n` yields `m45_natToField n * c`. -/
theorem m45_finSum_const : ∀ (n : Nat) (c : F),
    finSum n (fun _ => c) = m45_natToField n * c
  | 0, c => (zero_mul c).symm
  | n + 1, c => by
    show finSum n (fun _ => c) + c = (m45_natToField n + 1) * c
    rw [m45_finSum_const n c, add_mul, one_mul]

/-- Helper (`m45_finSum_div`): `finSum n (fun k => f k / c) = (finSum n f) / c`. -/
private theorem m45_finSum_div : ∀ (n : Nat) (f : Fin n → F) (c : F),
    finSum n (fun k => f k / c) = (finSum n f) / c
  | 0, _, c => by
    show (0 : F) = (0 : F) / c
    rw [div_eq_mul_inv, zero_mul]
  | n + 1, f, c => by
    show finSum n (fun k => f (castSuccFin k) / c) + f (lastFin n) / c =
         (finSum n (fun k => f (castSuccFin k)) + f (lastFin n)) / c
    rw [m45_finSum_div n (fun k => f (castSuccFin k)) c, m45_add_div]

/-- Helper (`m45_finSum_forward_telescope`):
    `∑_{k < K} (v (k + 1) - v k) = v K - v 0`. -/
private theorem m45_finSum_forward_telescope : ∀ (K : Nat) (v : Nat → F),
    finSum K (fun k => v (k.val + 1) - v k.val) = v K - v 0
  | 0, v => (sub_self (v 0)).symm
  | n + 1, v => by
    show finSum n (fun k => v ((castSuccFin k).val + 1) - v (castSuccFin k).val) +
           (v ((lastFin n).val + 1) - v (lastFin n).val) = v (n + 1) - v 0
    have h_head :
        finSum n (fun k => v ((castSuccFin k).val + 1) - v (castSuccFin k).val) =
        finSum n (fun k => v (k.val + 1) - v k.val) := rfl
    rw [h_head, m45_finSum_forward_telescope n v]
    show (v n - v 0) + (v (n + 1) - v n) = v (n + 1) - v 0
    rw [add_comm (v n - v 0) (v (n + 1) - v n)]
    exact sub_add_sub_cancel (v (n + 1)) (v n) (v 0)

/-- Helper (`m45_add_eq_zero_of_nonneg`): If `0 ≤ a`, `0 ≤ b`, and `a + b = 0`, then `a = 0 ∧ b = 0`. -/
private theorem m45_add_eq_zero_of_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) ≤ b)
    (hab : a + b = 0) : a = 0 ∧ b = 0 := by
  cases (le_iff_lt_or_eq 0 a).mp ha with
  | inl ha_pos =>
    have hpos : (0 : F) < a + b := add_pos_of_pos_of_nonneg ha_pos hb
    rw [hab] at hpos
    exact False.elim (OrderedField.lt_irrefl 0 hpos)
  | inr ha0 =>
    have ha_eq : a = 0 := ha0.symm
    have hb_eq : b = 0 :=
      calc b
        _ = 0 + b := (zero_add b).symm
        _ = a + b := by rw [ha_eq]
        _ = 0 := hab
    exact ⟨ha_eq, hb_eq⟩

/-- Helper (`m45_finSum_eq_zero_of_nonneg`): Purely axiom-free constructive proof that
    if `0 ≤ f k` for all `k : Fin n` and `finSum n f = 0`, then `f k = 0` for every `k : Fin n`. -/
private theorem m45_finSum_eq_zero_of_nonneg (n : Nat) :
    ∀ (f : Fin n → F),
      (∀ k : Fin n, (0 : F) ≤ f k) → finSum n f = 0 → ∀ k : Fin n, f k = 0 := by
  induction n with
  | zero =>
    intro _ _ _ k
    exact False.elim (by cases k.isLt)
  | succ n ih =>
    intro f hf hsum k
    have h_head_nn : (0 : F) ≤ finSum n (fun i => f (castSuccFin i)) :=
      finSum_nonneg n _ (fun i => hf (castSuccFin i))
    have h_both := m45_add_eq_zero_of_nonneg h_head_nn (hf (lastFin n)) hsum
    cases lt_or_eq_of_lt_succ k.isLt with
    | inl hlt =>
      have hk : k = castSuccFin ⟨k.val, hlt⟩ := fin_eq_of_val_eq rfl
      rw [hk]
      exact ih (fun i => f (castSuccFin i)) (fun i => hf (castSuccFin i)) h_both.1 ⟨k.val, hlt⟩
    | inr heq =>
      have hk : k = lastFin n := fin_eq_of_val_eq heq
      rw [hk]
      exact h_both.2

/-! ### Part 1: Single-Step vs. Multi-Step Staircase Capacitor Charging Exact Accounting -/

/-- Helper (`m45_rail_minus_midpoint`): `V_rail - (V_rail + v_prev) / 2 = (V_rail - v_prev) / 2`. -/
theorem m45_rail_minus_midpoint (V_rail v_prev : F) :
    V_rail - (V_rail + v_prev) / 2 = (V_rail - v_prev) / 2 := by
  apply eq_of_mul_right_cancel two_ne_zero
  calc (V_rail - (V_rail + v_prev) / 2) * 2
    _ = V_rail * 2 - ((V_rail + v_prev) / 2) * 2 := sub_mul _ _ 2
    _ = (V_rail + V_rail) - (V_rail + v_prev) := by
        rw [m45_mul_two V_rail, div_mul_cancel (V_rail + v_prev) two_ne_zero]
    _ = (V_rail - V_rail) + (V_rail - v_prev) :=
        (sub_add_sub_comm V_rail V_rail V_rail v_prev).symm
    _ = V_rail - v_prev := by rw [sub_self, zero_add]
    _ = ((V_rail - v_prev) / 2) * 2 := (div_mul_cancel (V_rail - v_prev) two_ne_zero).symm

/-- Operational discrete-midpoint R-L-C rail-charging trajectory over `M` arbitrary substeps `dt m`
    at constant voltage rail `V_rail`, built EXCLUSIVELY from raw Coulomb continuity, Ohm's law,
    and Faraday-Biot-Savart induction (`0 < C`, `0 ≤ L`, arbitrary `R`). -/
structure m45_RailChargingTransient (F : Type u) [OrderedField F] (M : Nat) where
  C       : F
  L       : F
  R       : F
  V_rail  : F
  dt      : Fin M → F
  v       : Nat → F
  i       : Nat → F
  i_mid   : Fin M → F
  vL_mid  : Fin M → F
  h_i_mid : ∀ m : Fin M, i_mid m = (i (m.val + 1) + i m.val) / 2
  h_coul  : ∀ m : Fin M, C * (v (m.val + 1) - v m.val) = dt m * i_mid m
  h_ind   : ∀ m : Fin M, L * (i (m.val + 1) - i m.val) = dt m * vL_mid m
  h_loop  : ∀ m : Fin M, (V_rail - (v (m.val + 1) + v m.val) / 2) - R * i_mid m = vL_mid m

/-- Helper (`m45_rlc_rail_transient_conservation`):
    Across ANY `M`-substep R-L-C midpoint transient driven by constant rail `V_rail`,
    `((C * v_M^2 / 2 + L * i_M^2 / 2) - (C * v_0^2 / 2 + L * i_0^2 / 2)) + ∑ dt_m * R * i_mid_m^2 = V_rail * C * (v_M - v_0)`
    emerges purely from raw Coulomb + Faraday-Biot-Savart + Ohm substep laws! -/
theorem m45_rlc_rail_transient_conservation {M : Nat}
    (T : m45_RailChargingTransient F M) :
    (((T.C * sq (T.v M)) / 2 + (T.L * sq (T.i M)) / 2) -
     ((T.C * sq (T.v 0)) / 2 + (T.L * sq (T.i 0)) / 2)) +
      finSum M (fun m => T.dt m * (T.R * sq (T.i_mid m))) =
    T.V_rail * (T.C * (T.v M - T.v 0)) := by
  have h_substep : ∀ m : Fin M,
      (((T.C * sq (T.v (m.val + 1))) / 2 - (T.C * sq (T.v m.val)) / 2) +
       ((T.L * sq (T.i (m.val + 1))) / 2 - (T.L * sq (T.i m.val)) / 2)) +
        T.dt m * (T.R * sq (T.i_mid m)) =
      T.V_rail * (T.C * (T.v (m.val + 1) - T.v m.val)) := by
    intro m
    let dq := T.dt m * T.i_mid m
    let v_mid := (T.v (m.val + 1) + T.v m.val) / 2
    have h_cap :
        (T.C * sq (T.v (m.val + 1))) / 2 - (T.C * sq (T.v m.val)) / 2 = dq * v_mid := by
      rw [midpoint_quadratic_diff T.C (T.v (m.val + 1)) (T.v m.val), T.h_coul m]
    have h_ind :
        (T.L * sq (T.i (m.val + 1))) / 2 - (T.L * sq (T.i m.val)) / 2 =
          dq * ((T.V_rail - v_mid) - T.R * T.i_mid m) := by
      calc (T.L * sq (T.i (m.val + 1))) / 2 - (T.L * sq (T.i m.val)) / 2
        _ = (T.dt m * T.vL_mid m) * T.i_mid m := by
            rw [midpoint_quadratic_diff T.L (T.i (m.val + 1)) (T.i m.val),
                T.h_ind m, ← T.h_i_mid m]
        _ = (T.dt m * T.i_mid m) * T.vL_mid m := by
            rw [mul_assoc (T.dt m) (T.vL_mid m) (T.i_mid m),
                mul_comm (T.vL_mid m) (T.i_mid m),
                ← mul_assoc (T.dt m) (T.i_mid m) (T.vL_mid m)]
        _ = dq * ((T.V_rail - v_mid) - T.R * T.i_mid m) := by rw [← T.h_loop m]
    have h_res :
        T.dt m * (T.R * sq (T.i_mid m)) = dq * (T.R * T.i_mid m) := by
      unfold sq
      calc T.dt m * (T.R * (T.i_mid m * T.i_mid m))
        _ = T.dt m * ((T.i_mid m * T.R) * T.i_mid m) := by
            rw [← mul_assoc T.R (T.i_mid m) (T.i_mid m), mul_comm T.R (T.i_mid m)]
        _ = T.dt m * (T.i_mid m * (T.R * T.i_mid m)) := by
            rw [mul_assoc (T.i_mid m) T.R (T.i_mid m)]
        _ = (T.dt m * T.i_mid m) * (T.R * T.i_mid m) :=
            (mul_assoc (T.dt m) (T.i_mid m) (T.R * T.i_mid m)).symm
    rw [h_cap, h_ind, h_res, ← mul_add, ← mul_add,
        add_assoc v_mid ((T.V_rail - v_mid) - T.R * T.i_mid m) (T.R * T.i_mid m),
        sub_add_cancel (T.V_rail - v_mid) (T.R * T.i_mid m),
        add_comm v_mid (T.V_rail - v_mid), sub_add_cancel T.V_rail v_mid]
    dsimp only [dq]
    rw [← T.h_coul m, mul_comm]
  have h_sum_eq := finSum_congr h_substep
  rw [finSum_add, finSum_add,
      m45_finSum_forward_telescope M (fun k => (T.C * sq (T.v k)) / 2),
      m45_finSum_forward_telescope M (fun k => (T.L * sq (T.i k)) / 2),
      sub_add_sub_comm] at h_sum_eq
  have h_rhs :
      finSum M (fun m => T.V_rail * (T.C * (T.v (m.val + 1) - T.v m.val))) =
        T.V_rail * (T.C * (T.v M - T.v 0)) := by
    calc finSum M (fun m => T.V_rail * (T.C * (T.v (m.val + 1) - T.v m.val)))
      _ = T.V_rail * finSum M (fun m => T.C * (T.v (m.val + 1) - T.v m.val)) :=
          (mul_finSum M T.V_rail _).symm
      _ = T.V_rail * (T.C * finSum M (fun m => T.v (m.val + 1) - T.v m.val)) := by
          rw [← mul_finSum M T.C _]
      _ = T.V_rail * (T.C * (T.v M - T.v 0)) := by
          rw [m45_finSum_forward_telescope M T.v]
  exact h_sum_eq.trans h_rhs

/-- **Theorem 45.1 (`emergent_single_rail_step_charging_dissipation`)**:
    **Exact Single-Rail-Step Charging Dissipation & R-L-C Independence Law**:
    Across ANY single rail step charging capacitor `0 < C` from `v_prev` to equilibrium at constant
    supply rail `V_rail` (even through an arbitrary R-L-C loop with `0 ≤ L` and arbitrary `R`
    starting and ending at zero current `i_0 = 0, i_f = 0`):
    1. Supply rail work minus capacitor electrostatic energy gain equals `(C * (V_rail - v_prev)^2) / 2`:
       `V_rail * (C * (V_rail - v_prev)) - ((C * sq V_rail) / 2 - (C * sq v_prev) / 2) = (C * sq (V_rail - v_prev)) / 2`,
    2. Step dissipation is always `≥ 0`, and strictly `> 0` iff `V_rail ≠ v_prev`,
    3. Along ANY rest-to-rest R-L-C transient (`i_0 = 0, i_f = 0`) obeying global loop conservation,
       total dissipated Joule energy `Q_joule` equals `(C * sq (V_rail - v_prev)) / 2` independently of `R` and `L`! -/
theorem emergent_single_rail_step_charging_dissipation
    {C L : F} (hC : (0 : F) < C) (_hL : (0 : F) ≤ L)
    (V_rail v_prev : F) :
    let W_rail := V_rail * (C * (V_rail - v_prev))
    let dU_cap := (C * sq V_rail) / 2 - (C * sq v_prev) / 2
    let Q_step := (C * sq (V_rail - v_prev)) / 2
    (W_rail - dU_cap = Q_step) ∧
    ((0 : F) ≤ Q_step) ∧
    (V_rail ≠ v_prev ↔ (0 : F) < Q_step) ∧
    (∀ (i_0 i_f Q_joule : F),
      i_0 = 0 → i_f = 0 →
      (((C * sq V_rail) / 2 + (L * sq i_f) / 2) -
       ((C * sq v_prev) / 2 + (L * sq i_0) / 2)) + Q_joule = W_rail →
      Q_joule = Q_step) ∧
    (∀ i : F, (0 : F) ≤ (L * sq i) / 2) := by
  intro W_rail dU_cap Q_step
  have h_gap : W_rail - dU_cap = Q_step := by
    unfold W_rail dU_cap Q_step
    rw [midpoint_quadratic_diff C V_rail v_prev,
        mul_comm V_rail (C * (V_rail - v_prev)),
        ← mul_sub (C * (V_rail - v_prev)) V_rail ((V_rail + v_prev) / 2),
        m45_rail_minus_midpoint V_rail v_prev]
    apply eq_of_mul_right_cancel two_ne_zero
    calc ((C * (V_rail - v_prev)) * ((V_rail - v_prev) / 2)) * 2
      _ = (C * (V_rail - v_prev)) * (((V_rail - v_prev) / 2) * 2) := mul_assoc _ _ 2
      _ = (C * (V_rail - v_prev)) * (V_rail - v_prev) := by
          rw [div_mul_cancel (V_rail - v_prev) two_ne_zero]
      _ = C * sq (V_rail - v_prev) := mul_assoc C (V_rail - v_prev) (V_rail - v_prev)
      _ = ((C * sq (V_rail - v_prev)) / 2) * 2 :=
          (div_mul_cancel (C * sq (V_rail - v_prev)) two_ne_zero).symm
  have h_nn : (0 : F) ≤ Q_step :=
    m45_div_nonneg (mul_nonneg (le_of_lt hC) (sq_nonneg (V_rail - v_prev))) two_pos
  have h_pos_iff : V_rail ≠ v_prev ↔ (0 : F) < Q_step := by
    constructor
    · intro hne
      have hdiff_ne : V_rail - v_prev ≠ 0 := fun h0 => hne (sub_eq_zero_iff.mp h0)
      exact div_pos (OrderedField.mul_pos hC (sq_pos_of_ne_zero hdiff_ne)) two_pos
    · intro hpos heq
      have h0 : Q_step = 0 := by
        unfold Q_step
        rw [heq, sub_self, m45_sq_zero, mul_zero, div_eq_mul_inv, zero_mul]
      rw [h0] at hpos
      exact OrderedField.lt_irrefl 0 hpos
  have h_rlc : ∀ (i_0 i_f Q_joule : F),
      i_0 = 0 → i_f = 0 →
      (((C * sq V_rail) / 2 + (L * sq i_f) / 2) -
       ((C * sq v_prev) / 2 + (L * sq i_0) / 2)) + Q_joule = W_rail →
      Q_joule = Q_step := by
    intro i_0 i_f Q_joule hi0 hif hbal
    have hL0 : (L * sq (0 : F)) / 2 = 0 := by
      rw [m45_sq_zero, mul_zero, div_eq_mul_inv, zero_mul]
    rw [hi0, hif, hL0, add_zero, add_zero] at hbal
    show Q_joule = Q_step
    rw [← h_gap, ← hbal, add_comm dU_cap Q_joule, add_sub_cancel]
  exact ⟨h_gap, h_nn, h_pos_iff, h_rlc, fun i => m45_div_nonneg (mul_nonneg _hL (sq_nonneg i)) two_pos⟩

/-- Constructive uniform `(N + 1)`-step adiabatic voltage-rail staircase schedule:
    `v_sched(k) = k * (V / (N + 1))`. -/
def m45_uniformStaircase (N : Nat) (V : F) (k : Nat) : F :=
  m45_natToField k * (V / m45_natToField (N + 1))

/-- Helper (`m45_uniformStaircase_props`):
    `m45_uniformStaircase N V` starts at `0`, ends at `V` at step `N + 1`, and has uniform increment
    `V / m45_natToField (N + 1)` at every step `k`. -/
theorem m45_uniformStaircase_props (N : Nat) (V : F) :
    m45_uniformStaircase N V 0 = 0 ∧
    m45_uniformStaircase N V (N + 1) = V ∧
    (∀ k : Nat, m45_uniformStaircase N V (k + 1) - m45_uniformStaircase N V k =
      V / m45_natToField (N + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold m45_uniformStaircase m45_natToField
    exact zero_mul _
  · unfold m45_uniformStaircase
    exact mul_div_cancel_left V (m45_natToField_succ_ne_zero N)
  · intro k
    unfold m45_uniformStaircase
    show (m45_natToField k + 1) * (V / m45_natToField (N + 1)) -
         m45_natToField k * (V / m45_natToField (N + 1)) =
         V / m45_natToField (N + 1)
    rw [add_mul, one_mul, add_comm (m45_natToField k * _), add_sub_cancel]

/-- Helper (`m45_uniform_loss_collapse`):
    `K_F * ((C * sq (V / K_F)) / 2) = ((C * sq V) / 2) / K_F` for any `K_F ≠ 0`. -/
theorem m45_uniform_loss_collapse (C V : F) {K_F : F} (hK : K_F ≠ 0) :
    K_F * ((C * sq (V / K_F)) / 2) = ((C * sq V) / 2) / K_F := by
  have h2K : (2 : F) * K_F ≠ 0 := mul_ne_zero two_ne_zero hK
  apply eq_of_mul_right_cancel h2K
  have h_lhs : (K_F * ((C * sq (V / K_F)) / 2)) * (2 * K_F) = C * sq V := by
    calc (K_F * ((C * sq (V / K_F)) / 2)) * (2 * K_F)
      _ = (((C * sq (V / K_F)) / 2) * 2) * (K_F * K_F) := by
          rw [mul_comm K_F ((C * sq (V / K_F)) / 2), mul_mul_mul_comm]
      _ = (C * ((V / K_F) * (V / K_F))) * (K_F * K_F) := by
          unfold sq
          rw [div_mul_cancel _ two_ne_zero]
      _ = C * (((V / K_F) * (V / K_F)) * (K_F * K_F)) :=
          mul_assoc C ((V / K_F) * (V / K_F)) (K_F * K_F)
      _ = C * (((V / K_F) * K_F) * ((V / K_F) * K_F)) := by
          rw [mul_mul_mul_comm (V / K_F) (V / K_F) K_F K_F]
      _ = C * sq V := by
          unfold sq
          rw [div_mul_cancel V hK]
  have h_rhs : (((C * sq V) / 2) / K_F) * (2 * K_F) = C * sq V := by
    rw [m45_div_div (C * sq V) two_ne_zero hK]
    exact div_mul_cancel (C * sq V) h2K
  exact h_lhs.trans h_rhs.symm

/-- **Theorem 45.2 (`emergent_adiabatic_uniform_staircase_one_over_N_loss`)**:
    **Refutation of the `1/2 C V²` Charging Myth — `1 / (N + 1)` Adiabatic Staircase Dissipation**:
    For ANY `(N + 1)`-step charging schedule `v_sched : Nat → F` starting at `v_sched 0 = 0` with
    uniform voltage increments `v_sched (k + 1) - v_sched k = V / m45_natToField (N + 1)` (`0 < C`),
    as witnessed constructively by `m45_uniformStaircase N V`:
    1. `v_sched (N + 1) = V` and final stored capacitor energy is the FULL `(C * sq V) / 2`,
    2. Cumulative charging dissipation across all `N + 1` steps equals
       `((C * sq V) / 2) / m45_natToField (N + 1) = (C * sq V) / (2 * m45_natToField (N + 1))`,
       while total multi-rail supply work equals `(C * sq V) / 2 + ((C * sq V) / 2) / m45_natToField (N + 1)`,
    3. For every `1 ≤ N` (`N + 1 ≥ 2` steps) and `V ≠ 0`, cumulative dissipation is STRICTLY less than
       `(C * sq V) / 2` (`0 < Q_total ∧ Q_total < (C * sq V) / 2`),
    4. Arbitrarily small Joule loss as `N` grows: for any `0 < eps`, whenever
       `((C * sq V) / 2) / eps < m45_natToField (N + 1)`, cumulative dissipation is strictly `< eps`! -/
theorem emergent_adiabatic_uniform_staircase_one_over_N_loss
    {C : F} (hC : (0 : F) < C) (N : Nat) (V : F) (v_sched : Nat → F)
    (hv0 : v_sched 0 = 0)
    (hdv : ∀ k : Fin (N + 1),
      v_sched (k.val + 1) - v_sched k.val = V / m45_natToField (N + 1)) :
    let K_F := m45_natToField (N + 1)
    let Q_total := finSum (N + 1) (fun k => (C * sq (v_sched (k.val + 1) - v_sched k.val)) / 2)
    let W_total := finSum (N + 1) (fun k => v_sched (k.val + 1) * (C * (v_sched (k.val + 1) - v_sched k.val)))
    (v_sched (N + 1) = V ∧ (C * sq (v_sched (N + 1))) / 2 = (C * sq V) / 2) ∧
    (Q_total = ((C * sq V) / 2) / K_F ∧
     Q_total = (C * sq V) / (2 * K_F) ∧
     W_total = (C * sq V) / 2 + Q_total) ∧
    (1 ≤ N → V ≠ 0 → (0 : F) < Q_total ∧ Q_total < (C * sq V) / 2) ∧
    (∀ eps : F, (0 : F) < eps → ((C * sq V) / 2) / eps < K_F → Q_total < eps) := by
  intro K_F Q_total W_total
  have hK_pos : (0 : F) < K_F := m45_natToField_succ_pos N
  have hK_ne : K_F ≠ 0 := ne_of_gt hK_pos
  have hvN : v_sched (N + 1) = V := by
    calc v_sched (N + 1)
      _ = v_sched (N + 1) - 0 := (sub_zero _).symm
      _ = v_sched (N + 1) - v_sched 0 := by rw [hv0]
      _ = finSum (N + 1) (fun k => v_sched (k.val + 1) - v_sched k.val) :=
          (m45_finSum_forward_telescope (N + 1) v_sched).symm
      _ = finSum (N + 1) (fun _ => V / K_F) := finSum_congr hdv
      _ = K_F * (V / K_F) := m45_finSum_const (N + 1) (V / K_F)
      _ = V := mul_div_cancel_left V hK_ne
  have hU_final : (C * sq (v_sched (N + 1))) / 2 = (C * sq V) / 2 := by
    rw [hvN]
  have hQ_eq1 : Q_total = ((C * sq V) / 2) / K_F := by
    unfold Q_total
    calc finSum (N + 1) (fun k => (C * sq (v_sched (k.val + 1) - v_sched k.val)) / 2)
      _ = finSum (N + 1) (fun _ => (C * sq (V / K_F)) / 2) :=
          finSum_congr (fun k => by rw [hdv k])
      _ = K_F * ((C * sq (V / K_F)) / 2) := m45_finSum_const (N + 1) _
      _ = ((C * sq V) / 2) / K_F := m45_uniform_loss_collapse C V hK_ne
  have hQ_eq2 : Q_total = (C * sq V) / (2 * K_F) :=
    hQ_eq1.trans (m45_div_div (C * sq V) two_ne_zero hK_ne)
  have hW_eq : W_total = (C * sq V) / 2 + Q_total := by
    have h_step_w : ∀ k : Fin (N + 1),
        v_sched (k.val + 1) * (C * (v_sched (k.val + 1) - v_sched k.val)) =
          ((C * sq (v_sched (k.val + 1))) / 2 - (C * sq (v_sched k.val)) / 2) +
          (C * sq (v_sched (k.val + 1) - v_sched k.val)) / 2 := by
      intro k
      have h_single := (emergent_single_rail_step_charging_dissipation
        hC (le_refl (0 : F)) (v_sched (k.val + 1)) (v_sched k.val)).1
      calc v_sched (k.val + 1) * (C * (v_sched (k.val + 1) - v_sched k.val))
        _ = (v_sched (k.val + 1) * (C * (v_sched (k.val + 1) - v_sched k.val)) -
             ((C * sq (v_sched (k.val + 1))) / 2 - (C * sq (v_sched k.val)) / 2)) +
            ((C * sq (v_sched (k.val + 1))) / 2 - (C * sq (v_sched k.val)) / 2) :=
            (sub_add_cancel _ _).symm
        _ = ((C * sq (v_sched (k.val + 1))) / 2 - (C * sq (v_sched k.val)) / 2) +
            (C * sq (v_sched (k.val + 1) - v_sched k.val)) / 2 := by
            rw [h_single, add_comm]
    unfold W_total Q_total
    rw [finSum_congr h_step_w, finSum_add,
        m45_finSum_forward_telescope (N + 1) (fun j => (C * sq (v_sched j)) / 2),
        hvN, hv0, m45_sq_zero, mul_zero, div_eq_mul_inv (0 : F) 2, zero_mul, sub_zero]
  have h_strict : 1 ≤ N → V ≠ 0 → (0 : F) < Q_total ∧ Q_total < (C * sq V) / 2 := by
    intro hN hV
    let E_cap := (C * sq V) / 2
    have hE_pos : (0 : F) < E_cap :=
      div_pos (OrderedField.mul_pos hC (sq_pos_of_ne_zero hV)) two_pos
    have hQ_pos : (0 : F) < Q_total := by
      rw [hQ_eq1]
      exact div_pos hE_pos hK_pos
    have h1_lt : (1 : F) < K_F := m45_one_lt_natToField_succ_of_one_le hN
    have hQ_lt : Q_total < E_cap := by
      apply m45_lt_of_mul_pos_right hK_pos
      rw [hQ_eq1, div_mul_cancel E_cap hK_ne]
      calc E_cap
        _ = E_cap * 1 := (mul_one E_cap).symm
        _ < E_cap * K_F := mul_lt_mul_of_pos_left h1_lt hE_pos
    exact ⟨hQ_pos, hQ_lt⟩
  have h_eps : ∀ eps : F, (0 : F) < eps → ((C * sq V) / 2) / eps < K_F → Q_total < eps := by
    intro eps heps hthresh
    let E_cap := (C * sq V) / 2
    have h_mul1 : (E_cap / eps) * eps < K_F * eps :=
      mul_lt_mul_of_pos_right hthresh heps
    rw [div_mul_cancel E_cap (ne_of_gt heps), mul_comm K_F eps] at h_mul1
    apply m45_lt_of_mul_pos_right hK_pos
    rw [hQ_eq1, div_mul_cancel E_cap hK_ne]
    exact h_mul1
  exact ⟨⟨hvN, hU_final⟩, ⟨hQ_eq1, hQ_eq2, hW_eq⟩, h_strict, h_eps⟩

/-! ### Part 2: Out-of-the-Blue Variational Optimal Staircase Schedule Theorem -/

/-- Helper (`m45_pointwise_variance_decomp`):
    Exact pointwise quadratic completion around mean step increment `mu`:
    `(C * sq (x - mu)) / 2 = ((C * sq x) / 2 - (C * mu) * x) + (C * sq mu) / 2`. -/
theorem m45_pointwise_variance_decomp (C x mu : F) :
    (C * sq (x - mu)) / 2 = ((C * sq x) / 2 - (C * mu) * x) + (C * sq mu) / 2 := by
  apply eq_of_mul_right_cancel two_ne_zero
  have h_sq_expand : sq (x - mu) = (sq x - (mu * x) * 2) + sq mu := by
    unfold sq
    rw [m45_mul_two (mu * x)]
    calc (x - mu) * (x - mu)
      _ = (x - mu) * x - (x - mu) * mu := mul_sub (x - mu) x mu
      _ = (x * x - mu * x) - (x * mu - mu * mu) := by rw [sub_mul, sub_mul]
      _ = (x * x - mu * x) - (mu * x - mu * mu) := by rw [mul_comm x mu]
      _ = ((x * x - mu * x) + (-(mu * x))) + mu * mu := by
          rw [sub_eq_add_neg (x * x - mu * x), neg_sub (mu * x) (mu * mu),
              sub_eq_add_neg (mu * mu) (mu * x), add_comm (mu * mu) (-(mu * x)),
              ← add_assoc]
      _ = (x * x - (mu * x + mu * x)) + mu * mu := by
          rw [sub_eq_add_neg (x * x) (mu * x), add_assoc (x * x) (-(mu * x)) (-(mu * x)),
              ← neg_add, ← sub_eq_add_neg]
  have h_lhs : ((C * sq (x - mu)) / 2) * 2 = (C * sq x - ((C * mu) * x) * 2) + C * sq mu := by
    rw [div_mul_cancel _ two_ne_zero, h_sq_expand, mul_add, mul_sub]
    have h_mid : C * ((mu * x) * 2) = ((C * mu) * x) * 2 := by
      rw [← mul_assoc C (mu * x) 2, ← mul_assoc C mu x]
    rw [h_mid]
  have h_rhs :
      ((((C * sq x) / 2 - (C * mu) * x) + (C * sq mu) / 2) * 2) =
        (C * sq x - ((C * mu) * x) * 2) + C * sq mu := by
    rw [add_mul, sub_mul, div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero]
  exact h_lhs.trans h_rhs.symm

/-- Helper (`m45_sub_double_add`): `(A - (B + B)) + B = A - B`. -/
theorem m45_sub_double_add (A B : F) : (A - (B + B)) + B = A - B := by
  calc (A - (B + B)) + B
    _ = (A + ((-B) + (-B))) + B := by rw [sub_eq_add_neg, neg_add]
    _ = (A + (-B)) + ((-B) + B) := by
        rw [← add_assoc A (-B) (-B), add_assoc (A + (-B)) (-B) B]
    _ = A - B := by rw [neg_add_cancel, add_zero, ← sub_eq_add_neg]

/-- **Theorem 45.3 (`emergent_optimal_adiabatic_staircase_unique_minimum`)**:
    **Variational Cauchy-Schwarz / Variance Decomposition & Unique Optimal Staircase Theorem**:
    Among ALL `(N + 1)`-step charging schedules `v_sched : Nat → F` satisfying `v_sched 0 = 0`
    and `v_sched (N + 1) = V` (`0 < C`):
    1. **Exact Variance Decomposition**:
       `∑_{k=0}^N (C * (v_{k+1} - v_k)^2) / 2 - ((C * V^2) / 2) / (N + 1) = ∑_{k=0}^N (C * ((v_{k+1} - v_k) - V / (N + 1))^2) / 2`,
    2. **Sharp Universal Lower Bound**:
       `(C * sq V) / (2 * m45_natToField (N + 1)) ≤ ∑_{k=0}^N (C * sq (v_{k+1} - v_k)) / 2`,
    3. **Unique Equality Characterization**:
       Equality with `(C * sq V) / (2 * m45_natToField (N + 1))` holds **IF AND ONLY IF**
       every step increment equals `V / m45_natToField (N + 1)`! -/
theorem emergent_optimal_adiabatic_staircase_unique_minimum
    {C : F} (hC : (0 : F) < C) (N : Nat) (V : F) (v_sched : Nat → F)
    (hv0 : v_sched 0 = 0) (hvN : v_sched (N + 1) = V) :
    let K_F := m45_natToField (N + 1)
    let mu := V / K_F
    let Q_sched := finSum (N + 1) (fun k => (C * sq (v_sched (k.val + 1) - v_sched k.val)) / 2)
    let Q_var := finSum (N + 1) (fun k => (C * sq ((v_sched (k.val + 1) - v_sched k.val) - mu)) / 2)
    (Q_sched - ((C * sq V) / 2) / K_F = Q_var) ∧
    ((C * sq V) / (2 * K_F) ≤ Q_sched) ∧
    (Q_sched = (C * sq V) / (2 * K_F) ↔
      ∀ k : Fin (N + 1), v_sched (k.val + 1) - v_sched k.val = mu) := by
  intro K_F mu Q_sched Q_var
  have hK_pos : (0 : F) < K_F := m45_natToField_succ_pos N
  have hK_ne : K_F ≠ 0 := ne_of_gt hK_pos
  have h_bound_eq : ((C * sq V) / 2) / K_F = (C * sq V) / (2 * K_F) :=
    m45_div_div (C * sq V) two_ne_zero hK_ne
  let dv : Fin (N + 1) → F := fun k => v_sched (k.val + 1) - v_sched k.val
  have h_sum_dv : finSum (N + 1) dv = V := by
    unfold dv
    rw [m45_finSum_forward_telescope (N + 1) v_sched, hvN, hv0, sub_zero]
  let B := ((C * sq V) / 2) / K_F
  have h_const_sum : finSum (N + 1) (fun _ => (C * sq mu) / 2) = B := by
    rw [m45_finSum_const (N + 1) ((C * sq mu) / 2)]
    exact m45_uniform_loss_collapse C V hK_ne
  have h_cross_sum : finSum (N + 1) (fun k => (C * mu) * dv k) = B + B := by
    rw [← mul_finSum (N + 1) (C * mu) dv, h_sum_dv, ← m45_mul_two B]
    apply eq_of_mul_right_cancel hK_ne
    have h1 : ((C * (V / K_F)) * V) * K_F = C * sq V := by
      unfold sq
      calc ((C * (V / K_F)) * V) * K_F
        _ = (C * ((V / K_F) * K_F)) * V := by
            rw [mul_assoc (C * (V / K_F)) V K_F, mul_comm V K_F,
                ← mul_assoc (C * (V / K_F)) K_F V, mul_assoc C (V / K_F) K_F]
        _ = (C * V) * V := by rw [div_mul_cancel V hK_ne]
        _ = C * (V * V) := mul_assoc C V V
    have h2 : (B * 2) * K_F = C * sq V := by
      unfold B
      calc ((((C * sq V) / 2) / K_F) * 2) * K_F
        _ = (((C * sq V) / 2) / K_F) * (K_F * 2) := by
            rw [mul_assoc, mul_comm 2 K_F]
        _ = ((((C * sq V) / 2) / K_F) * K_F) * 2 := (mul_assoc _ K_F 2).symm
        _ = ((C * sq V) / 2) * 2 := by rw [div_mul_cancel _ hK_ne]
        _ = C * sq V := div_mul_cancel _ two_ne_zero
    exact h1.trans h2.symm
  have h_decomp : Q_sched - B = Q_var := by
    apply Eq.symm
    unfold Q_var Q_sched
    calc finSum (N + 1) (fun k => (C * sq (dv k - mu)) / 2)
      _ = finSum (N + 1) (fun k => ((C * sq (dv k)) / 2 - (C * mu) * dv k) + (C * sq mu) / 2) :=
          finSum_congr (fun k => m45_pointwise_variance_decomp C (dv k) mu)
      _ = (finSum (N + 1) (fun k => (C * sq (dv k)) / 2) -
           finSum (N + 1) (fun k => (C * mu) * dv k)) +
          finSum (N + 1) (fun _ => (C * sq mu) / 2) := by
          rw [finSum_add, finSum_sub]
      _ = (finSum (N + 1) (fun k => (C * sq (dv k)) / 2) - (B + B)) + B := by
          rw [h_cross_sum, h_const_sum]
      _ = finSum (N + 1) (fun k => (C * sq (dv k)) / 2) - B := m45_sub_double_add _ B
  have h_term_nn : ∀ k : Fin (N + 1), (0 : F) ≤ (C * sq (dv k - mu)) / 2 :=
    fun k => m45_div_nonneg (mul_nonneg (le_of_lt hC) (sq_nonneg (dv k - mu))) two_pos
  have h_var_nn : (0 : F) ≤ Q_var := finSum_nonneg (N + 1) _ h_term_nn
  have h_lb : (C * sq V) / (2 * K_F) ≤ Q_sched := by
    rw [← h_bound_eq]
    apply hyst_sub_nonneg_iff.mp
    rw [h_decomp]
    exact h_var_nn
  have h_iff : Q_sched = (C * sq V) / (2 * K_F) ↔ ∀ k : Fin (N + 1), dv k = mu := by
    constructor
    · intro h_eq
      have h_var_zero : Q_var = 0 := by
        rw [← h_decomp, h_eq, ← h_bound_eq, sub_self]
      have h_each := m45_finSum_eq_zero_of_nonneg (N + 1) _ h_term_nn h_var_zero
      intro k
      have hk0 : (C * sq (dv k - mu)) / 2 = 0 := h_each k
      have hCsq0 : C * sq (dv k - mu) = 0 := by
        calc C * sq (dv k - mu)
          _ = ((C * sq (dv k - mu)) / 2) * 2 := (div_mul_cancel _ two_ne_zero).symm
          _ = 0 * 2 := by rw [hk0]
          _ = 0 := zero_mul 2
      have hsq0 : sq (dv k - mu) = 0 := by
        apply m45_eq_of_mul_left_cancel (ne_of_gt hC)
        rw [hCsq0, mul_zero]
      exact sub_eq_zero_iff.mp (m45_eq_zero_of_sq_eq_zero hsq0)
    · intro h_all
      have h_var_zero : Q_var = 0 := by
        unfold Q_var
        calc finSum (N + 1) (fun k => (C * sq (dv k - mu)) / 2)
          _ = finSum (N + 1) (fun _ => (0 : F)) := by
              apply finSum_congr
              intro k
              rw [h_all k, sub_self, m45_sq_zero, mul_zero, div_eq_mul_inv, zero_mul]
          _ = 0 := finSum_zero (N + 1)
      have hB : Q_sched = B := by
        apply sub_eq_zero_iff.mp
        rw [h_decomp, h_var_zero]
      exact hB.trans h_bound_eq
  exact ⟨h_decomp, h_lb, h_iff⟩

/-- **Corollary 45.3b (`emergent_optimal_adiabatic_staircase_node_voltages_unique`)**:
    Any `(N + 1)`-step charging schedule `v_sched` (`v_sched 0 = 0`, `v_sched (N + 1) = V`, `0 < C`)
    achieving the sharp lower bound `(C * sq V) / (2 * m45_natToField (N + 1))` uniquely coincides
    with `m45_uniformStaircase N V` at every intermediate rail index `j ≤ N + 1`! -/
theorem emergent_optimal_adiabatic_staircase_node_voltages_unique
    {C : F} (hC : (0 : F) < C) (N : Nat) (V : F) (v_sched : Nat → F)
    (hv0 : v_sched 0 = 0) (hvN : v_sched (N + 1) = V)
    (h_opt : finSum (N + 1) (fun k => (C * sq (v_sched (k.val + 1) - v_sched k.val)) / 2) =
               (C * sq V) / (2 * m45_natToField (N + 1))) :
    ∀ j : Nat, j ≤ N + 1 → v_sched j = m45_uniformStaircase N V j := by
  have h_inc :=
    ((emergent_optimal_adiabatic_staircase_unique_minimum hC N V v_sched hv0 hvN).2.2).mp h_opt
  intro j
  induction j with
  | zero =>
    intro _
    rw [hv0, (m45_uniformStaircase_props N V).1]
  | succ j ih =>
    intro hj
    have hj_lt : j < N + 1 := hj
    have hj_le : j ≤ N + 1 := le_of_succ_le hj
    have h_step := h_inc ⟨j, hj_lt⟩
    calc v_sched (j + 1)
      _ = (v_sched (j + 1) - v_sched j) + v_sched j := (sub_add_cancel _ _).symm
      _ = V / m45_natToField (N + 1) + m45_uniformStaircase N V j := by
          rw [h_step, ih hj_le]
      _ = m45_uniformStaircase N V (j + 1) := by
          rw [← (m45_uniformStaircase_props N V).2.2 j, sub_add_cancel]

/-! ### Part 3: Switched-Capacitor Dickson / Flying-Capacitor Voltage-Doubler Exact Accounting -/

/-- Helper (`m45_boosted_plate_thevenin_energy_identity`):
    **Boosted-Bottom-Plate Virtual-2Vdd Energy Equivalence**:
    When `C_fly` (charged to `V_dd`) has its bottom plate connected to `V_dd` and discharges its
    top plate to node potential `v_out_1`, `C_fly`'s electrostatic energy drop plus Phase-2 `V_dd`
    rail work equals the energy drop of a grounded `C_fly` discharging from `2 * V_dd` to `v_out_1`:
    `((C_fly * V_dd^2) / 2 - (C_fly * (v_out_1 - V_dd)^2) / 2) + V_dd * (C_fly * (2 * V_dd - v_out_1)) = (C_fly * (2 * V_dd)^2) / 2 - (C_fly * v_out_1^2) / 2`. -/
theorem m45_boosted_plate_thevenin_energy_identity (C_fly V_dd v_out_1 : F) :
    ((C_fly * sq V_dd) / 2 - (C_fly * sq (v_out_1 - V_dd)) / 2) +
      V_dd * (C_fly * (2 * V_dd - v_out_1)) =
    (C_fly * sq (2 * V_dd)) / 2 - (C_fly * sq v_out_1) / 2 := by
  have h_diff1 : V_dd - (v_out_1 - V_dd) = 2 * V_dd - v_out_1 := by
    calc V_dd - (v_out_1 - V_dd)
      _ = V_dd + (V_dd - v_out_1) := by rw [sub_eq_add_neg V_dd, neg_sub]
      _ = (V_dd + V_dd) - v_out_1 := by
          rw [sub_eq_add_neg V_dd v_out_1, ← add_assoc, ← sub_eq_add_neg]
      _ = 2 * V_dd - v_out_1 := by rw [m45_two_mul]
  have h_sum1 : V_dd + (v_out_1 - V_dd) = v_out_1 := by
    rw [add_comm V_dd (v_out_1 - V_dd), sub_add_cancel]
  have h_mid_shift : v_out_1 / 2 + V_dd = (2 * V_dd + v_out_1) / 2 := by
    apply eq_of_mul_right_cancel two_ne_zero
    calc (v_out_1 / 2 + V_dd) * 2
      _ = (v_out_1 / 2) * 2 + V_dd * 2 := add_mul _ _ 2
      _ = v_out_1 + 2 * V_dd := by
          rw [div_mul_cancel v_out_1 two_ne_zero, mul_comm V_dd 2]
      _ = 2 * V_dd + v_out_1 := add_comm _ _
      _ = ((2 * V_dd + v_out_1) / 2) * 2 := (div_mul_cancel _ two_ne_zero).symm
  rw [midpoint_quadratic_diff C_fly V_dd (v_out_1 - V_dd),
      midpoint_quadratic_diff C_fly (2 * V_dd) v_out_1,
      h_diff1, h_sum1,
      mul_comm V_dd (C_fly * (2 * V_dd - v_out_1)),
      ← mul_add (C_fly * (2 * V_dd - v_out_1)) (v_out_1 / 2) V_dd,
      h_mid_shift]

/-- Helper (`m45_two_cap_voltage_form_gap`):
    Voltage-form parallel capacitor quadratic gap identity (`0 < C1`, `0 < C2`):
    if `(C1 + C2) * v_eq = C1 * v1 + C2 * v2`, then
    `((C1 * sq v1) / 2 + (C2 * sq v2) / 2) - ((C1 + C2) * sq v_eq) / 2 = ((C1 * C2) / (2 * (C1 + C2))) * sq (v1 - v2)`. -/
theorem m45_two_cap_voltage_form_gap {C1 C2 : F} (hC1 : (0 : F) < C1) (hC2 : (0 : F) < C2)
    (v1 v2 v_eq : F) (h_eq : (C1 + C2) * v_eq = C1 * v1 + C2 * v2) :
    ((C1 * sq v1) / 2 + (C2 * sq v2) / 2) - ((C1 + C2) * sq v_eq) / 2 =
      ((C1 * C2) / (2 * (C1 + C2))) * sq (v1 - v2) := by
  have h12_ne : C1 + C2 ≠ 0 := ne_of_gt (add_pos hC1 hC2)
  have h2_12 : 2 * (C1 + C2) ≠ 0 := mul_ne_zero two_ne_zero h12_ne
  apply eq_of_mul_right_cancel h2_12
  have h_lhs :
      (((C1 * sq v1) / 2 + (C2 * sq v2) / 2) - ((C1 + C2) * sq v_eq) / 2) * (2 * (C1 + C2)) =
        (C1 * sq v1 + C2 * sq v2) * (C1 + C2) - sq (C1 * v1 + C2 * v2) := by
    have h_two :
        (((C1 * sq v1) / 2 + (C2 * sq v2) / 2) - ((C1 + C2) * sq v_eq) / 2) * 2 =
          (C1 * sq v1 + C2 * sq v2) - (C1 + C2) * sq v_eq := by
      rw [sub_mul, add_mul,
          div_mul_cancel _ two_ne_zero,
          div_mul_cancel _ two_ne_zero,
          div_mul_cancel _ two_ne_zero]
    have h_veq_sq : ((C1 + C2) * sq v_eq) * (C1 + C2) = sq (C1 * v1 + C2 * v2) := by
      unfold sq
      calc ((C1 + C2) * (v_eq * v_eq)) * (C1 + C2)
        _ = ((C1 + C2) * v_eq) * ((C1 + C2) * v_eq) := by
            rw [mul_comm ((C1 + C2) * (v_eq * v_eq)) (C1 + C2),
                ← mul_assoc (C1 + C2) (C1 + C2) (v_eq * v_eq),
                mul_mul_mul_comm (C1 + C2) (C1 + C2) v_eq v_eq]
        _ = (C1 * v1 + C2 * v2) * (C1 * v1 + C2 * v2) := by rw [h_eq]
    rw [← mul_assoc _ 2 (C1 + C2), h_two, sub_mul, h_veq_sq]
  have h_rhs :
      (((C1 * C2) / (2 * (C1 + C2))) * sq (v1 - v2)) * (2 * (C1 + C2)) =
        (C1 * C2) * sq (v1 - v2) := by
    rw [mul_assoc, mul_comm (sq (v1 - v2)) (2 * (C1 + C2)),
        ← mul_assoc, div_mul_cancel _ h2_12]
  have h_poly :
      (C1 * sq v1 + C2 * sq v2) * (C1 + C2) - sq (C1 * v1 + C2 * v2) =
        (C1 * C2) * sq (v1 - v2) := by
    let A := (C1 * C1) * (v1 * v1) + (C2 * C2) * (v2 * v2)
    have hexp1 :
        (C1 * sq v1 + C2 * sq v2) * (C1 + C2) =
          A + (C1 * C2) * (v1 * v1 + v2 * v2) := by
      unfold sq A
      calc (C1 * (v1 * v1) + C2 * (v2 * v2)) * (C1 + C2)
        _ = ((C1 * (v1 * v1)) * C1 + (C1 * (v1 * v1)) * C2) +
            ((C2 * (v2 * v2)) * C1 + (C2 * (v2 * v2)) * C2) := by
            rw [add_mul, mul_add, mul_add]
        _ = ((C1 * C1) * (v1 * v1) + (C1 * C2) * (v1 * v1)) +
            ((C1 * C2) * (v2 * v2) + (C2 * C2) * (v2 * v2)) := by
            have e1 : (C1 * (v1 * v1)) * C1 = (C1 * C1) * (v1 * v1) := by
              rw [mul_comm (C1 * (v1 * v1)) C1, ← mul_assoc]
            have e2 : (C1 * (v1 * v1)) * C2 = (C1 * C2) * (v1 * v1) := by
              rw [mul_assoc, mul_comm (v1 * v1) C2, ← mul_assoc]
            have e3 : (C2 * (v2 * v2)) * C1 = (C1 * C2) * (v2 * v2) := by
              rw [mul_comm (C2 * (v2 * v2)) C1, ← mul_assoc]
            have e4 : (C2 * (v2 * v2)) * C2 = (C2 * C2) * (v2 * v2) := by
              rw [mul_comm (C2 * (v2 * v2)) C2, ← mul_assoc]
            rw [e1, e2, e3, e4]
        _ = ((C1 * C1) * (v1 * v1) + (C2 * C2) * (v2 * v2)) +
            ((C1 * C2) * (v1 * v1) + (C1 * C2) * (v2 * v2)) := by
            rw [add_comm ((C1 * C2) * (v2 * v2)) ((C2 * C2) * (v2 * v2)), add_add_add_comm]
        _ = ((C1 * C1) * (v1 * v1) + (C2 * C2) * (v2 * v2)) +
            (C1 * C2) * (v1 * v1 + v2 * v2) := by rw [← mul_add]
    have hexp2 :
        sq (C1 * v1 + C2 * v2) = A + (C1 * C2) * (v1 * v2 + v2 * v1) := by
      unfold sq A
      calc (C1 * v1 + C2 * v2) * (C1 * v1 + C2 * v2)
        _ = ((C1 * v1) * (C1 * v1) + (C1 * v1) * (C2 * v2)) +
            ((C2 * v2) * (C1 * v1) + (C2 * v2) * (C2 * v2)) := by
            rw [add_mul, mul_add, mul_add]
        _ = ((C1 * C1) * (v1 * v1) + (C1 * C2) * (v1 * v2)) +
            ((C1 * C2) * (v2 * v1) + (C2 * C2) * (v2 * v2)) := by
            rw [mul_mul_mul_comm C1 v1 C1 v1, mul_mul_mul_comm C1 v1 C2 v2,
                mul_mul_mul_comm C2 v2 C1 v1, mul_comm C2 C1,
                mul_mul_mul_comm C2 v2 C2 v2]
        _ = ((C1 * C1) * (v1 * v1) + (C2 * C2) * (v2 * v2)) +
            ((C1 * C2) * (v1 * v2) + (C1 * C2) * (v2 * v1)) := by
            rw [add_comm ((C1 * C2) * (v2 * v1)) ((C2 * C2) * (v2 * v2)), add_add_add_comm]
        _ = ((C1 * C1) * (v1 * v1) + (C2 * C2) * (v2 * v2)) +
            (C1 * C2) * (v1 * v2 + v2 * v1) := by rw [← mul_add]
    have h_vdiff : (v1 * v1 + v2 * v2) - (v1 * v2 + v2 * v1) = sq (v1 - v2) := by
      unfold sq
      calc (v1 * v1 + v2 * v2) - (v1 * v2 + v2 * v1)
        _ = (v1 * v1 - v1 * v2) + (v2 * v2 - v2 * v1) :=
            (sub_add_sub_comm (v1 * v1) (v1 * v2) (v2 * v2) (v2 * v1)).symm
        _ = v1 * (v1 - v2) - v2 * (v1 - v2) := by
            rw [← mul_sub v1 v1 v2, ← mul_sub v2 v2 v1,
                ← neg_sub v1 v2, mul_neg, ← sub_eq_add_neg]
        _ = (v1 - v2) * (v1 - v2) := (sub_mul v1 v2 (v1 - v2)).symm
    calc (C1 * sq v1 + C2 * sq v2) * (C1 + C2) - sq (C1 * v1 + C2 * v2)
      _ = (A + (C1 * C2) * (v1 * v1 + v2 * v2)) - (A + (C1 * C2) * (v1 * v2 + v2 * v1)) := by
          rw [hexp1, hexp2]
      _ = (A - A) + ((C1 * C2) * (v1 * v1 + v2 * v2) - (C1 * C2) * (v1 * v2 + v2 * v1)) :=
          (sub_add_sub_comm A A _ _).symm
      _ = (C1 * C2) * ((v1 * v1 + v2 * v2) - (v1 * v2 + v2 * v1)) := by
          rw [sub_self A, zero_add, ← mul_sub]
      _ = (C1 * C2) * sq (v1 - v2) := by rw [h_vdiff]
  exact h_lhs.trans (h_poly.trans h_rhs.symm)

/-- **Theorem 45.4 (`emergent_flying_capacitor_voltage_doubler_accounting`)**:
    **Switched-Capacitor Dickson / Flying-Capacitor Voltage-Doubler Charge-Energy Conservation**:
    For flying capacitor `0 < C_fly`, output reservoir capacitor `0 < C_out`, supply rail `V_dd`,
    initial Phase-1 flying voltage `v_fly_0`, initial output voltage `v_out_0`, and Phase-2
    output voltage `v_out_1`:
    1. **Phase-1 Charging & Bootstrap Open-Circuit Boost**:
       Phase-1 charging from `v_fly_0` to `V_dd` dissipates `(C_fly * sq (V_dd - v_fly_0)) / 2 ≥ 0`;
       switching `C_fly`'s bottom plate from `0` to `V_dd` boosts its open-circuit top potential to
       `V_dd + V_dd = 2 * V_dd` with conserved dielectric voltage `(2 * V_dd) - V_dd = V_dd`,
    2. **Phase-2 Charge Conservation & Explicit Closed-Form Output Voltage**:
       `C_fly * (v_out_1 - V_dd) + C_out * v_out_1 = C_fly * V_dd + C_out * v_out_0` holds
       **if and only if** `v_out_1 = ((2 * C_fly) * V_dd + C_out * v_out_0) / (C_fly + C_out)`,
    3. **Monotonic Convergence & Geometric Error Contraction Toward `2 * V_dd`**:
       Under Phase-2 charge conservation, `2 * V_dd - v_out_1 = (C_out / (C_fly + C_out)) * (2 * V_dd - v_out_0)`,
       and `v_out_0 < 2 * V_dd → (v_out_0 < v_out_1 ∧ v_out_1 < 2 * V_dd)`,
    4. **Exact Phase-2 Battery + Capacitor Charge-Transfer Energy Conservation**:
       Under Phase-2 charge conservation, total Phase-2 battery work `V_dd * (C_fly * (2 * V_dd - v_out_1))`
       plus capacitor electrostatic energy drop `U_cap_0 - U_cap_1` equals
       `((C_fly * C_out) / (2 * (C_fly + C_out))) * sq (2 * V_dd - v_out_0) ≥ 0`! -/
theorem emergent_flying_capacitor_voltage_doubler_accounting
    {C_fly C_out : F} (hC_fly : (0 : F) < C_fly) (hC_out : (0 : F) < C_out)
    (V_dd v_fly_0 v_out_0 v_out_1 : F) :
    let h_charge_cons :=
      C_fly * (v_out_1 - V_dd) + C_out * v_out_1 = C_fly * V_dd + C_out * v_out_0
    let U_cap_0 := (C_fly * sq V_dd) / 2 + (C_out * sq v_out_0) / 2
    let U_cap_1 := (C_fly * sq (v_out_1 - V_dd)) / 2 + (C_out * sq v_out_1) / 2
    let W_batt_2 := V_dd * (C_fly * (2 * V_dd - v_out_1))
    let Q_loss_2 := ((C_fly * C_out) / (2 * (C_fly + C_out))) * sq (2 * V_dd - v_out_0)
    ((V_dd * (C_fly * (V_dd - v_fly_0)) - ((C_fly * sq V_dd) / 2 - (C_fly * sq v_fly_0) / 2) =
        (C_fly * sq (V_dd - v_fly_0)) / 2) ∧
     (V_dd + V_dd = 2 * V_dd ∧ (2 * V_dd) - V_dd = V_dd)) ∧
    (h_charge_cons ↔ v_out_1 = ((2 * C_fly) * V_dd + C_out * v_out_0) / (C_fly + C_out)) ∧
    (h_charge_cons →
      (2 * V_dd - v_out_1 = (C_out / (C_fly + C_out)) * (2 * V_dd - v_out_0)) ∧
      (v_out_0 < 2 * V_dd → v_out_0 < v_out_1 ∧ v_out_1 < 2 * V_dd)) ∧
    (h_charge_cons →
      (U_cap_0 - U_cap_1) + W_batt_2 = Q_loss_2 ∧ (0 : F) ≤ Q_loss_2) := by
  intro h_charge_cons U_cap_0 U_cap_1 W_batt_2 Q_loss_2
  have hC_sum_pos : (0 : F) < C_fly + C_out := add_pos hC_fly hC_out
  have hC_sum_ne : C_fly + C_out ≠ 0 := ne_of_gt hC_sum_pos
  have h_phase1 :
      (V_dd * (C_fly * (V_dd - v_fly_0)) - ((C_fly * sq V_dd) / 2 - (C_fly * sq v_fly_0) / 2) =
        (C_fly * sq (V_dd - v_fly_0)) / 2) ∧
      (V_dd + V_dd = 2 * V_dd ∧ (2 * V_dd) - V_dd = V_dd) := by
    refine ⟨(emergent_single_rail_step_charging_dissipation hC_fly (le_refl (0 : F)) V_dd v_fly_0).1,
            (m45_two_mul V_dd).symm, ?_⟩
    rw [m45_two_mul V_dd, add_sub_cancel]
  have h_linear_rearrange :
      C_fly * (v_out_1 - V_dd) + C_out * v_out_1 =
        (C_fly + C_out) * v_out_1 - C_fly * V_dd := by
    rw [mul_sub, add_mul, sub_eq_add_neg (C_fly * v_out_1) (C_fly * V_dd),
        add_comm (C_fly * v_out_1) (-(C_fly * V_dd)),
        add_assoc (-(C_fly * V_dd)) (C_fly * v_out_1) (C_out * v_out_1),
        add_comm (-(C_fly * V_dd)) (C_fly * v_out_1 + C_out * v_out_1),
        ← sub_eq_add_neg]
  have h_two_cfly : C_fly * V_dd + C_fly * V_dd = (2 * C_fly) * V_dd := by
    rw [m45_two_mul C_fly, add_mul]
  have h_solve_iff :
      h_charge_cons ↔ v_out_1 = ((2 * C_fly) * V_dd + C_out * v_out_0) / (C_fly + C_out) := by
    unfold h_charge_cons
    constructor
    · intro h
      apply (eq_div_iff_mul_eq hC_sum_ne).mpr
      rw [h_linear_rearrange] at h
      calc (C_fly + C_out) * v_out_1
        _ = ((C_fly + C_out) * v_out_1 - C_fly * V_dd) + C_fly * V_dd :=
            (sub_add_cancel _ _).symm
        _ = (C_fly * V_dd + C_out * v_out_0) + C_fly * V_dd := by rw [h]
        _ = (C_fly * V_dd + C_fly * V_dd) + C_out * v_out_0 := by
            rw [add_assoc (C_fly * V_dd) (C_out * v_out_0) (C_fly * V_dd),
                add_comm (C_out * v_out_0) (C_fly * V_dd), ← add_assoc]
        _ = (2 * C_fly) * V_dd + C_out * v_out_0 := by rw [h_two_cfly]
    · intro h
      have hmul := (eq_div_iff_mul_eq hC_sum_ne).mp h
      rw [h_linear_rearrange, hmul, ← h_two_cfly,
          add_comm (C_fly * V_dd + C_fly * V_dd) (C_out * v_out_0),
          ← add_assoc (C_out * v_out_0) (C_fly * V_dd) (C_fly * V_dd),
          add_sub_cancel, add_comm]
  have h_conv :
      h_charge_cons →
        (2 * V_dd - v_out_1 = (C_out / (C_fly + C_out)) * (2 * V_dd - v_out_0)) ∧
        (v_out_0 < 2 * V_dd → v_out_0 < v_out_1 ∧ v_out_1 < 2 * V_dd) := by
    intro hcons
    have hv1_mul : (C_fly + C_out) * v_out_1 = (2 * C_fly) * V_dd + C_out * v_out_0 :=
      (eq_div_iff_mul_eq hC_sum_ne).mp (h_solve_iff.mp hcons)
    have h_cfly_2v : C_fly * (2 * V_dd) = (2 * C_fly) * V_dd := by
      rw [← mul_assoc C_fly 2 V_dd, mul_comm C_fly 2]
    have h_err : 2 * V_dd - v_out_1 = (C_out / (C_fly + C_out)) * (2 * V_dd - v_out_0) := by
      apply eq_of_mul_right_cancel hC_sum_ne
      have h_l : (2 * V_dd - v_out_1) * (C_fly + C_out) = C_out * (2 * V_dd - v_out_0) := by
        calc (2 * V_dd - v_out_1) * (C_fly + C_out)
          _ = (C_fly + C_out) * (2 * V_dd) - (C_fly + C_out) * v_out_1 := by
              rw [mul_comm (2 * V_dd - v_out_1) (C_fly + C_out), mul_sub]
          _ = ((2 * C_fly) * V_dd + C_out * (2 * V_dd)) -
              ((2 * C_fly) * V_dd + C_out * v_out_0) := by
              rw [add_mul C_fly C_out (2 * V_dd), h_cfly_2v, hv1_mul]
          _ = ((2 * C_fly) * V_dd - (2 * C_fly) * V_dd) +
              (C_out * (2 * V_dd) - C_out * v_out_0) :=
              (sub_add_sub_comm _ _ _ _).symm
          _ = C_out * (2 * V_dd - v_out_0) := by rw [sub_self, zero_add, ← mul_sub]
      have h_r :
          ((C_out / (C_fly + C_out)) * (2 * V_dd - v_out_0)) * (C_fly + C_out) =
            C_out * (2 * V_dd - v_out_0) := by
        rw [mul_assoc, mul_comm (2 * V_dd - v_out_0) (C_fly + C_out),
            ← mul_assoc, div_mul_cancel C_out hC_sum_ne]
      exact h_l.trans h_r.symm
    have h_step_inc : v_out_1 - v_out_0 = (C_fly / (C_fly + C_out)) * (2 * V_dd - v_out_0) := by
      apply eq_of_mul_right_cancel hC_sum_ne
      have h_l : (v_out_1 - v_out_0) * (C_fly + C_out) = C_fly * (2 * V_dd - v_out_0) := by
        calc (v_out_1 - v_out_0) * (C_fly + C_out)
          _ = (C_fly + C_out) * v_out_1 - (C_fly + C_out) * v_out_0 := by
              rw [mul_comm (v_out_1 - v_out_0) (C_fly + C_out), mul_sub]
          _ = (C_fly * (2 * V_dd) + C_out * v_out_0) - (C_fly * v_out_0 + C_out * v_out_0) := by
              rw [hv1_mul, ← h_cfly_2v, add_mul C_fly C_out v_out_0]
          _ = (C_fly * (2 * V_dd) - C_fly * v_out_0) + (C_out * v_out_0 - C_out * v_out_0) :=
              (sub_add_sub_comm _ _ _ _).symm
          _ = C_fly * (2 * V_dd - v_out_0) := by rw [sub_self, add_zero, ← mul_sub]
      have h_r :
          ((C_fly / (C_fly + C_out)) * (2 * V_dd - v_out_0)) * (C_fly + C_out) =
            C_fly * (2 * V_dd - v_out_0) := by
        rw [mul_assoc, mul_comm (2 * V_dd - v_out_0) (C_fly + C_out),
            ← mul_assoc, div_mul_cancel C_fly hC_sum_ne]
      exact h_l.trans h_r.symm
    refine ⟨h_err, ?_⟩
    intro hlt
    have hgap_pos : (0 : F) < 2 * V_dd - v_out_0 := sub_pos_of_lt hlt
    have h_inc_pos : (0 : F) < v_out_1 - v_out_0 := by
      rw [h_step_inc]
      exact OrderedField.mul_pos (div_pos hC_fly hC_sum_pos) hgap_pos
    have h_rem_pos : (0 : F) < 2 * V_dd - v_out_1 := by
      rw [h_err]
      exact OrderedField.mul_pos (div_pos hC_out hC_sum_pos) hgap_pos
    exact ⟨lt_of_sub_pos h_inc_pos, lt_of_sub_pos h_rem_pos⟩
  have h_energy :
      h_charge_cons →
        (U_cap_0 - U_cap_1) + W_batt_2 = Q_loss_2 ∧ (0 : F) ≤ Q_loss_2 := by
    intro hcons
    have hv1_mul : (C_fly + C_out) * v_out_1 = C_fly * (2 * V_dd) + C_out * v_out_0 := by
      have h1 := (eq_div_iff_mul_eq hC_sum_ne).mp (h_solve_iff.mp hcons)
      have h_cfly_2v : (2 * C_fly) * V_dd = C_fly * (2 * V_dd) := by
        rw [mul_comm 2 C_fly, mul_assoc C_fly 2 V_dd]
      rw [h_cfly_2v] at h1
      exact h1
    have h_bal : (U_cap_0 - U_cap_1) + W_batt_2 = Q_loss_2 := by
      unfold U_cap_0 U_cap_1 W_batt_2 Q_loss_2
      calc (((C_fly * sq V_dd) / 2 + (C_out * sq v_out_0) / 2) -
            ((C_fly * sq (v_out_1 - V_dd)) / 2 + (C_out * sq v_out_1) / 2)) +
           V_dd * (C_fly * (2 * V_dd - v_out_1))
        _ = (((C_fly * sq V_dd) / 2 - (C_fly * sq (v_out_1 - V_dd)) / 2) +
             V_dd * (C_fly * (2 * V_dd - v_out_1))) +
            ((C_out * sq v_out_0) / 2 - (C_out * sq v_out_1) / 2) := by
            rw [← sub_add_sub_comm,
                add_assoc ((C_fly * sq V_dd) / 2 - (C_fly * sq (v_out_1 - V_dd)) / 2),
                add_comm ((C_out * sq v_out_0) / 2 - (C_out * sq v_out_1) / 2)
                  (V_dd * (C_fly * (2 * V_dd - v_out_1))),
                ← add_assoc]
        _ = ((C_fly * sq (2 * V_dd)) / 2 - (C_fly * sq v_out_1) / 2) +
            ((C_out * sq v_out_0) / 2 - (C_out * sq v_out_1) / 2) := by
            rw [m45_boosted_plate_thevenin_energy_identity C_fly V_dd v_out_1]
        _ = ((C_fly * sq (2 * V_dd)) / 2 + (C_out * sq v_out_0) / 2) -
            ((C_fly + C_out) * sq v_out_1) / 2 := by
            rw [sub_add_sub_comm,
                ← m45_add_div (C_fly * sq v_out_1) (C_out * sq v_out_1) 2,
                ← add_mul C_fly C_out (sq v_out_1)]
        _ = ((C_fly * C_out) / (2 * (C_fly + C_out))) * sq (2 * V_dd - v_out_0) :=
            m45_two_cap_voltage_form_gap hC_fly hC_out (2 * V_dd) v_out_0 v_out_1 hv1_mul
    have h_nn : (0 : F) ≤ Q_loss_2 := by
      unfold Q_loss_2
      exact mul_nonneg
        (le_of_lt (div_pos (OrderedField.mul_pos hC_fly hC_out)
          (OrderedField.mul_pos two_pos hC_sum_pos)))
        (sq_nonneg (2 * V_dd - v_out_0))
    exact ⟨h_bal, h_nn⟩
  exact ⟨h_phase1, h_solve_iff, h_conv, h_energy⟩

/-- **Corollary 45.4b (`emergent_flying_capacitor_multi_cycle_convergence`)**:
    Across `K` consecutive switched-capacitor voltage-doubler clock cycles obeying Phase-2
    charge conservation (`C_fly * (v_out (c + 1) - V_dd) + C_out * v_out (c + 1) = C_fly * V_dd + C_out * v_out c`),
    the deficit `2 * V_dd - v_out K` contracts geometrically as `(C_out / (C_fly + C_out))^K * (2 * V_dd - v_out 0)`
    with strict contraction ratio `0 < C_out / (C_fly + C_out) < 1`! -/
theorem emergent_flying_capacitor_multi_cycle_convergence
    {C_fly C_out : F} (hC_fly : (0 : F) < C_fly) (hC_out : (0 : F) < C_out)
    (V_dd : F) (v_out : Nat → F)
    (h_cycle : ∀ c : Nat,
      C_fly * (v_out (c + 1) - V_dd) + C_out * v_out (c + 1) =
        C_fly * V_dd + C_out * v_out c) :
    let alpha := C_out / (C_fly + C_out)
    ((0 : F) < alpha ∧ alpha < 1) ∧
    (∀ K : Nat, 2 * V_dd - v_out K = m45_pow alpha K * (2 * V_dd - v_out 0)) := by
  intro alpha
  have hC_sum_pos : (0 : F) < C_fly + C_out := add_pos hC_fly hC_out
  have hC_sum_ne : C_fly + C_out ≠ 0 := ne_of_gt hC_sum_pos
  have h_alpha_pos : (0 : F) < alpha := div_pos hC_out hC_sum_pos
  have h_alpha_lt1 : alpha < 1 := by
    apply m45_lt_of_mul_pos_right hC_sum_pos
    unfold alpha
    rw [div_mul_cancel C_out hC_sum_ne, one_mul]
    have hlt := OrderedField.add_lt_add_left hC_fly C_out
    rw [add_zero, add_comm C_out C_fly] at hlt
    exact hlt
  have h_geom : ∀ K : Nat, 2 * V_dd - v_out K = m45_pow alpha K * (2 * V_dd - v_out 0) := by
    intro K
    induction K with
    | zero =>
      show 2 * V_dd - v_out 0 = (1 : F) * (2 * V_dd - v_out 0)
      exact (one_mul _).symm
    | succ c ih =>
      have h_step :=
        ((emergent_flying_capacitor_voltage_doubler_accounting
          hC_fly hC_out V_dd 0 (v_out c) (v_out (c + 1))).2.2.1 (h_cycle c)).1
      show 2 * V_dd - v_out (c + 1) = (m45_pow alpha c * alpha) * (2 * V_dd - v_out 0)
      rw [h_step, ih, ← mul_assoc alpha (m45_pow alpha c),
          mul_comm alpha (m45_pow alpha c)]
  exact ⟨⟨h_alpha_pos, h_alpha_lt1⟩, h_geom⟩

/-! ### Part 4: Irreversible vs. Adiabatic CMOS Logic Bit-Erasure Clausius Entropy Floor -/

/-- Constructive `(N + 1)`-step uniform adiabatic energy-recovery rail discharge schedule
    from logic-1 voltage `V_dd` down to logic-0 ground `0`:
    `v_dis(k) = V_dd - k * (V_dd / (N + 1))`. -/
def m45_uniformDischargeStaircase (N : Nat) (V_dd : F) (k : Nat) : F :=
  V_dd - m45_natToField k * (V_dd / m45_natToField (N + 1))

/-- Helper (`m45_uniformDischargeStaircase_props`):
    `m45_uniformDischargeStaircase N V_dd` starts at `V_dd`, ends at `0` at step `N + 1`,
    and steps downward by `V_dd / m45_natToField (N + 1)` at every step `k`. -/
theorem m45_uniformDischargeStaircase_props (N : Nat) (V_dd : F) :
    m45_uniformDischargeStaircase N V_dd 0 = V_dd ∧
    m45_uniformDischargeStaircase N V_dd (N + 1) = 0 ∧
    (∀ k : Nat,
      m45_uniformDischargeStaircase N V_dd k - m45_uniformDischargeStaircase N V_dd (k + 1) =
        V_dd / m45_natToField (N + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold m45_uniformDischargeStaircase m45_natToField
    rw [zero_mul, sub_zero]
  · unfold m45_uniformDischargeStaircase
    rw [mul_div_cancel_left V_dd (m45_natToField_succ_ne_zero N), sub_self]
  · intro k
    unfold m45_uniformDischargeStaircase
    let d := V_dd / m45_natToField (N + 1)
    show (V_dd - m45_natToField k * d) - (V_dd - (m45_natToField k + 1) * d) = d
    calc (V_dd - m45_natToField k * d) - (V_dd - (m45_natToField k + 1) * d)
      _ = (V_dd - m45_natToField k * d) + ((m45_natToField k + 1) * d - V_dd) := by
          rw [sub_eq_add_neg (V_dd - m45_natToField k * d),
              neg_sub V_dd ((m45_natToField k + 1) * d)]
      _ = ((m45_natToField k + 1) * d - V_dd) + (V_dd - m45_natToField k * d) :=
          add_comm _ _
      _ = (m45_natToField k + 1) * d - m45_natToField k * d :=
          sub_add_sub_cancel _ V_dd _
      _ = d := by
          rw [add_mul, one_mul, add_comm (m45_natToField k * d) d, add_sub_cancel]

/-- **Theorem 45.5 (`emergent_cmos_irreversible_vs_adiabatic_erasure_entropy`)**:
    **Irreversible vs. Adiabatic CMOS Bit-Erasure Clausius Entropy & Energy-Recovery Law**:
    Comparing direct 1-step CMOS discharge of a logic-1 capacitor (`0 < C`, `V_dd ≠ 0`) to ground
    at ambient bath temperature `0 < T_amb` against an `(N + 1)`-step adiabatic energy-recovery
    rail discharge `v_dis := m45_uniformDischargeStaircase N V_dd` (`v_dis 0 = V_dd`, `v_dis (N + 1) = 0`):
    1. **Irreversible Direct Discharge Entropy**:
       Direct discharge to `0 V` ground dissipates `Q_direct = (C * sq (0 - V_dd)) / 2 = (C * sq V_dd) / 2`
       and produces strictly positive Clausius entropy `dS_direct = (C * sq V_dd) / (2 * T_amb) > 0`,
    2. **`(N + 1)`-Step Adiabatic Discharge Entropy**:
       Adiabatic rail discharge dissipates total heat `Q_adiab = ((C * sq V_dd) / 2) / m45_natToField (N + 1)`
       and generates bath entropy `Q_adiab / T_amb = dS_adiab = ((C * sq V_dd) / (2 * T_amb)) / m45_natToField (N + 1) > 0`,
    3. **Exact `(N + 1)`-Fold Entropy Reduction**:
       `m45_natToField (N + 1) * dS_adiab = dS_direct` (`dS_adiab = dS_direct / m45_natToField (N + 1)`),
       with `dS_adiab < dS_direct` for every `1 ≤ N`,
    4. **Exact Power-Supply Rail Energy Recovery**:
       Cumulative electrical work returned INTO the power-clock rails across all `N + 1` steps equals
       `E_recovered = (m45_natToField N / m45_natToField (N + 1)) * ((C * sq V_dd) / 2)`,
       with `E_recovered + Q_adiab = (C * sq V_dd) / 2`! -/
theorem emergent_cmos_irreversible_vs_adiabatic_erasure_entropy
    {C T_amb : F} (hC : (0 : F) < C) (hT_amb : (0 : F) < T_amb)
    {V_dd : F} (hV_dd : V_dd ≠ 0) (N : Nat) :
    let K_F := m45_natToField (N + 1)
    let v_dis := m45_uniformDischargeStaircase N V_dd
    let E_bit := (C * sq V_dd) / 2
    let Q_direct := (C * sq ((0 : F) - V_dd)) / 2
    let dS_direct := (C * sq V_dd) / (2 * T_amb)
    let Q_adiab := finSum (N + 1) (fun k => (C * sq (v_dis (k.val + 1) - v_dis k.val)) / 2)
    let dS_adiab := ((C * sq V_dd) / (2 * T_amb)) / K_F
    let E_recovered := finSum (N + 1) (fun k => v_dis (k.val + 1) * (C * (v_dis k.val - v_dis (k.val + 1))))
    (Q_direct = E_bit ∧ Q_direct / T_amb = dS_direct ∧ (0 : F) < dS_direct) ∧
    (v_dis 0 = V_dd ∧ v_dis (N + 1) = 0 ∧
     Q_adiab = E_bit / K_F ∧ Q_adiab / T_amb = dS_adiab ∧ (0 : F) < dS_adiab) ∧
    (K_F * dS_adiab = dS_direct ∧ dS_adiab = dS_direct / K_F ∧
     (1 ≤ N → dS_adiab < dS_direct)) ∧
    (E_recovered = (m45_natToField N / K_F) * E_bit ∧
     E_recovered + Q_adiab = E_bit) := by
  intro K_F v_dis E_bit Q_direct dS_direct Q_adiab dS_adiab E_recovered
  have hK_pos : (0 : F) < K_F := m45_natToField_succ_pos N
  have hK_ne : K_F ≠ 0 := ne_of_gt hK_pos
  have hT_ne : T_amb ≠ 0 := ne_of_gt hT_amb
  have hE_pos : (0 : F) < E_bit :=
    div_pos (OrderedField.mul_pos hC (sq_pos_of_ne_zero hV_dd)) two_pos
  have h_dis_props := m45_uniformDischargeStaircase_props N V_dd
  have hQ_dir : Q_direct = E_bit := by
    unfold Q_direct E_bit
    rw [m45_sq_sub_comm 0 V_dd, sub_zero]
  have hdS_dir_eq : Q_direct / T_amb = dS_direct := by
    rw [hQ_dir]
    exact m45_div_div (C * sq V_dd) two_ne_zero hT_ne
  have hdS_dir_pos : (0 : F) < dS_direct := by
    rw [← hdS_dir_eq, hQ_dir]
    exact div_pos hE_pos hT_amb
  have hQ_adiab_eq : Q_adiab = E_bit / K_F := by
    unfold Q_adiab E_bit
    calc finSum (N + 1) (fun k => (C * sq (v_dis (k.val + 1) - v_dis k.val)) / 2)
      _ = finSum (N + 1) (fun _ => (C * sq (V_dd / K_F)) / 2) := by
          apply finSum_congr
          intro k
          rw [m45_sq_sub_comm (v_dis (k.val + 1)) (v_dis k.val), h_dis_props.2.2 k.val]
      _ = K_F * ((C * sq (V_dd / K_F)) / 2) := m45_finSum_const (N + 1) _
      _ = ((C * sq V_dd) / 2) / K_F := m45_uniform_loss_collapse C V_dd hK_ne
  have hdS_adiab_eq : Q_adiab / T_amb = dS_adiab := by
    have h2K : (2 : F) * K_F ≠ 0 := mul_ne_zero two_ne_zero hK_ne
    have h2T : (2 : F) * T_amb ≠ 0 := mul_ne_zero two_ne_zero hT_ne
    rw [hQ_adiab_eq]
    unfold E_bit dS_adiab
    rw [m45_div_div (C * sq V_dd) two_ne_zero hK_ne,
        m45_div_div (C * sq V_dd) h2K hT_ne,
        m45_div_div (C * sq V_dd) h2T hK_ne,
        mul_assoc 2 K_F T_amb, mul_comm K_F T_amb, ← mul_assoc 2 T_amb K_F]
  have hdS_adiab_pos : (0 : F) < dS_adiab := div_pos hdS_dir_pos hK_pos
  have h_scale : K_F * dS_adiab = dS_direct := mul_div_cancel_left dS_direct hK_ne
  have h_strict : 1 ≤ N → dS_adiab < dS_direct := by
    intro hN
    apply m45_lt_of_mul_pos_right hK_pos
    unfold dS_adiab
    rw [div_mul_cancel dS_direct hK_ne]
    calc dS_direct
      _ = dS_direct * 1 := (mul_one dS_direct).symm
      _ < dS_direct * K_F :=
          mul_lt_mul_of_pos_left (m45_one_lt_natToField_succ_of_one_le hN) hdS_dir_pos
  have h_recov_sum : E_recovered + Q_adiab = E_bit := by
    have h_step_recov : ∀ k : Fin (N + 1),
        v_dis (k.val + 1) * (C * (v_dis k.val - v_dis (k.val + 1))) +
          (C * sq (v_dis (k.val + 1) - v_dis k.val)) / 2 =
        (C * sq (v_dis k.val)) / 2 - (C * sq (v_dis (k.val + 1))) / 2 := by
      intro k
      have h_single := (emergent_single_rail_step_charging_dissipation
        hC (le_refl (0 : F)) (v_dis (k.val + 1)) (v_dis k.val)).1
      have h_neg_w :
          v_dis (k.val + 1) * (C * (v_dis k.val - v_dis (k.val + 1))) =
            -(v_dis (k.val + 1) * (C * (v_dis (k.val + 1) - v_dis k.val))) := by
        rw [← neg_sub (v_dis (k.val + 1)) (v_dis k.val), mul_neg, mul_neg]
      rw [h_neg_w, ← h_single]
      let Wk := v_dis (k.val + 1) * (C * (v_dis (k.val + 1) - v_dis k.val))
      let dUk := (C * sq (v_dis (k.val + 1))) / 2 - (C * sq (v_dis k.val)) / 2
      show (-Wk) + (Wk - dUk) = (C * sq (v_dis k.val)) / 2 - (C * sq (v_dis (k.val + 1))) / 2
      calc (-Wk) + (Wk - dUk)
        _ = ((-Wk) + Wk) + (-dUk) := by
            rw [sub_eq_add_neg Wk dUk, ← add_assoc (-Wk) Wk (-dUk)]
        _ = -dUk := by rw [neg_add_cancel Wk, zero_add]
        _ = (C * sq (v_dis k.val)) / 2 - (C * sq (v_dis (k.val + 1))) / 2 :=
            neg_sub _ _
    unfold E_recovered Q_adiab E_bit
    rw [← finSum_add, finSum_congr h_step_recov,
        yee2d_finSum_telescope (N + 1) (fun j => (C * sq (v_dis j)) / 2)]
    dsimp only [v_dis]
    rw [h_dis_props.1, h_dis_props.2.1, m45_sq_zero, mul_zero,
        div_eq_mul_inv (0 : F) 2, zero_mul, sub_zero]
  have h_recov_closed : E_recovered = (m45_natToField N / K_F) * E_bit := by
    have h_sub : E_recovered = E_bit - E_bit / K_F := by
      rw [← hQ_adiab_eq, ← h_recov_sum, add_sub_cancel]
    rw [h_sub]
    apply eq_of_mul_right_cancel hK_ne
    have h_l : (E_bit - E_bit / K_F) * K_F = m45_natToField N * E_bit := by
      calc (E_bit - E_bit / K_F) * K_F
        _ = E_bit * (m45_natToField N + 1) - E_bit := by
            rw [sub_mul, div_mul_cancel E_bit hK_ne]
            rfl
        _ = (E_bit * m45_natToField N + E_bit) - E_bit := by
            rw [mul_add, mul_one]
        _ = m45_natToField N * E_bit := by
            rw [add_sub_cancel, mul_comm]
    have h_r : ((m45_natToField N / K_F) * E_bit) * K_F = m45_natToField N * E_bit := by
      rw [mul_assoc, mul_comm E_bit K_F, ← mul_assoc, div_mul_cancel _ hK_ne]
    exact h_l.trans h_r.symm
  exact ⟨⟨hQ_dir, hdS_dir_eq, hdS_dir_pos⟩,
         ⟨h_dis_props.1, h_dis_props.2.1, hQ_adiab_eq, hdS_adiab_eq, hdS_adiab_pos⟩,
         ⟨h_scale, rfl, h_strict⟩,
         ⟨h_recov_closed, h_recov_sum⟩⟩

/-- **Corollary 45.6 (`emergent_adiabatic_cmos_full_charge_discharge_cycle`)**:
    **Complete `0 → V_dd → 0` Logic-Bit Charge-Reset Cycle Entropy Comparison**:
    Across a full CMOS logic switching cycle (charging `0 → V_dd` then resetting `V_dd → 0` at `0 < T_amb`):
    - Conventional irreversible CMOS dissipates `C * sq V_dd` and generates entropy `(C * sq V_dd) / T_amb > 0`,
    - `(N + 1)`-step adiabatic reversible CMOS dissipates `(C * sq V_dd) / m45_natToField (N + 1)` and
      generates entropy `((C * sq V_dd) / T_amb) / m45_natToField (N + 1)`, beating conventional CMOS
      by an exact factor of `N + 1` with **zero fixed `C V_dd²` circuit floor**! -/
theorem emergent_adiabatic_cmos_full_charge_discharge_cycle
    {C T_amb : F} (hC : (0 : F) < C) (hT_amb : (0 : F) < T_amb)
    {V_dd : F} (hV_dd : V_dd ≠ 0) (N : Nat) :
    let K_F := m45_natToField (N + 1)
    let v_chg := m45_uniformStaircase N V_dd
    let v_dis := m45_uniformDischargeStaircase N V_dd
    let Q_cycle_cmos := (C * sq (V_dd - 0)) / 2 + (C * sq ((0 : F) - V_dd)) / 2
    let Q_cycle_adiab :=
      finSum (N + 1) (fun k => (C * sq (v_chg (k.val + 1) - v_chg k.val)) / 2) +
      finSum (N + 1) (fun k => (C * sq (v_dis (k.val + 1) - v_dis k.val)) / 2)
    Q_cycle_cmos = C * sq V_dd ∧
    Q_cycle_adiab = (C * sq V_dd) / K_F ∧
    K_F * (Q_cycle_adiab / T_amb) = Q_cycle_cmos / T_amb := by
  intro K_F v_chg v_dis Q_cycle_cmos Q_cycle_adiab
  have hK_ne : K_F ≠ 0 := m45_natToField_succ_ne_zero N
  have hT_ne : T_amb ≠ 0 := ne_of_gt hT_amb
  have h_half_add : (C * sq V_dd) / 2 + (C * sq V_dd) / 2 = C * sq V_dd := by
    apply eq_of_mul_right_cancel two_ne_zero
    rw [add_mul, div_mul_cancel _ two_ne_zero, m45_mul_two (C * sq V_dd)]
  have h_cmos : Q_cycle_cmos = C * sq V_dd := by
    unfold Q_cycle_cmos
    rw [sub_zero, m45_sq_sub_comm 0 V_dd, sub_zero, h_half_add]
  have h_chg_props := m45_uniformStaircase_props N V_dd
  have h_chg := (emergent_adiabatic_uniform_staircase_one_over_N_loss
    hC N V_dd v_chg h_chg_props.1 (fun k => h_chg_props.2.2 k.val)).2.1.1
  have h_dis := (emergent_cmos_irreversible_vs_adiabatic_erasure_entropy
    hC hT_amb hV_dd N).2.1.2.2.1
  have h_adiab : Q_cycle_adiab = (C * sq V_dd) / K_F := by
    unfold Q_cycle_adiab
    rw [h_chg, h_dis, ← m45_add_div, h_half_add]
  have h_ent : K_F * (Q_cycle_adiab / T_amb) = Q_cycle_cmos / T_amb := by
    rw [h_adiab, h_cmos,
        m45_div_div (C * sq V_dd) hK_ne hT_ne,
        mul_comm K_F T_amb,
        ← m45_div_div (C * sq V_dd) hT_ne hK_ne,
        mul_div_cancel_left _ hK_ne]
  exact ⟨h_cmos, h_adiab, h_ent⟩

end AdiabaticChargingAndChargePumpModule
