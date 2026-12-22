/-! ## Module 42: Emergent Memcapacitors, Meminductors, Chua-Di Ventra Four-Element Periodic Table Symmetry, & Naive vs. Thermodynamic Memory-Reactance No-Go Theorem -/

section MemcapacitorMeminductorPeriodicTableModule

variable {F : Type u} [OrderedField F]

/-! ### 42.0 Local Algebraic & Finite-Trajectory Helpers (`m42_*`) -/

/-- Local helper (`m42_two_mul`): `2 * x = x + x` over any `OrderedField F`. -/
private theorem m42_two_mul (x : F) : 2 * x = x + x := by
  show (1 + 1) * x = x + x
  rw [add_mul, one_mul]

/-- Local helper (`m42_mul_two`): `x * 2 = x + x` over any `OrderedField F`. -/
private theorem m42_mul_two (x : F) : x * 2 = x + x := by
  rw [mul_comm, m42_two_mul]

/-- Local helper (`m42_two_mul_two`): `(2 : F) * 2 = 4`. -/
private theorem m42_two_mul_two : (2 : F) * 2 = 4 := by
  show (1 + 1) * (1 + 1) = (1 + 1) + (1 + 1)
  rw [mul_add, add_mul, one_mul]

/-- Local helper (`m42_three_add_one`): `(3 : F) + 1 = 4`. -/
private theorem m42_three_add_one : (3 : F) + 1 = 4 := by
  show ((1 + 1) + 1) + 1 = (1 + 1) + (1 + 1)
  exact add_assoc (1 + 1) 1 1

/-- Local helper (`m42_one_add_three`): `(1 : F) + 3 = 4`. -/
private theorem m42_one_add_three : (1 : F) + 3 = 4 := by
  rw [add_comm, m42_three_add_one]

/-- Local helper (`m42_four_sub_one`): `(4 : F) - 1 = 3`. -/
theorem m42_four_sub_one : (4 : F) - 1 = 3 := by
  rw [← m42_three_add_one, add_sub_cancel]

/-- Local helper (`m42_diff_sq`): `(a - b) * (a + b) = sq a - sq b`. -/
private theorem m42_diff_sq (a b : F) : (a - b) * (a + b) = sq a - sq b := by
  unfold sq
  calc (a - b) * (a + b)
    _ = (a - b) * a + (a - b) * b := mul_add (a - b) a b
    _ = (a * a - b * a) + (a * b - b * b) := by rw [sub_mul, sub_mul]
    _ = (a * a - a * b) + (a * b - b * b) := by rw [mul_comm b a]
    _ = a * a - b * b := sub_add_sub_cancel (a * a) (a * b) (b * b)

/-- Local helper (`m42_sum_mul_diff`): `(a + b) * (a - b) = sq a - sq b`. -/
private theorem m42_sum_mul_diff (a b : F) : (a + b) * (a - b) = sq a - sq b := by
  rw [mul_comm, m42_diff_sq]

/-- Local helper (`m42_add_div`): `(a + b) / c = a / c + b / c`. -/
private theorem m42_add_div (a b c : F) : (a + b) / c = a / c + b / c := by
  rw [div_eq_mul_inv, add_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]

/-- Local helper (`m42_sub_div`): `(a - b) / c = a / c - b / c`. -/
private theorem m42_sub_div (a b c : F) : (a - b) / c = a / c - b / c := by
  rw [div_eq_mul_inv, sub_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]

/-- Local helper (`m42_neg_div`): `(-a) / b = -(a / b)`. -/
private theorem m42_neg_div (a b : F) : (-a) / b = -(a / b) := by
  rw [div_eq_mul_inv, neg_mul, ← div_eq_mul_inv]

/-- Local helper (`m42_div_self`): `a / a = 1` for `a ≠ 0`. -/
private theorem m42_div_self {a : F} (ha : a ≠ 0) : a / a = 1 := by
  rw [div_eq_mul_inv, mul_inv_cancel ha]

/-- Local helper (`m42_div_nonneg`): `0 ≤ a / b` whenever `0 ≤ a` and `0 < b`. -/
private theorem m42_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) : (0 : F) ≤ a / b := by
  rw [div_eq_mul_inv]
  exact mul_nonneg ha (le_of_lt (inv_pos hb))

/-- Local helper (`m42_neg_lt_zero_of_pos`): `0 < x → -x < 0`. -/
private theorem m42_neg_lt_zero_of_pos {x : F} (hx : (0 : F) < x) : -x < 0 := by
  have h := OrderedField.add_lt_add_left hx (-x)
  rw [neg_add_cancel, add_zero] at h
  exact h

/-- Local helper (`m42_half_div_two`): `(a / 2) / 2 = a / 4`. -/
private theorem m42_half_div_two (a : F) : (a / 2) / 2 = a / 4 := by
  apply eq_of_mul_right_cancel four_ne_zero
  rw [div_mul_cancel a four_ne_zero, ← m42_two_mul_two,
      ← mul_assoc ((a / 2) / 2) 2 2,
      div_mul_cancel (a / 2) two_ne_zero,
      div_mul_cancel a two_ne_zero]

/-- Local helper (`m42_half_mul_half`): `(a / 2) * (b / 2) = (a * b) / 4`. -/
theorem m42_half_mul_half (a b : F) : (a / 2) * (b / 2) = (a * b) / 4 := by
  apply eq_of_mul_right_cancel four_ne_zero
  rw [div_mul_cancel (a * b) four_ne_zero, ← m42_two_mul_two,
      mul_mul_mul_comm (a / 2) (b / 2) 2 2,
      div_mul_cancel a two_ne_zero,
      div_mul_cancel b two_ne_zero]

/-- Local helper (`m42_half_diff_sq`): `(sq x1 - sq x0) / 2 = ((x1 + x0) / 2) * (x1 - x0)`. -/
theorem m42_half_diff_sq (x0 x1 : F) :
    (sq x1 - sq x0) / 2 = ((x1 + x0) / 2) * (x1 - x0) := by
  apply eq_of_mul_right_cancel two_ne_zero
  rw [div_mul_cancel _ two_ne_zero,
      mul_comm ((x1 + x0) / 2) (x1 - x0),
      mul_assoc (x1 - x0) ((x1 + x0) / 2) 2,
      div_mul_cancel (x1 + x0) two_ne_zero,
      m42_diff_sq]

/-- Local helper (`m42_finSum_telescope_fwd`): forward finite-difference telescoping
    `∑_{k < K} (f (k + 1) - f k) = f K - f 0`. -/
private theorem m42_finSum_telescope_fwd : ∀ (K : Nat) (f : Nat → F),
    finSum K (fun k => f (k.val + 1) - f k.val) = f K - f 0
  | 0, f => (sub_self (f 0)).symm
  | n + 1, f => by
    show finSum n (fun k => f ((castSuccFin k).val + 1) - f (castSuccFin k).val) +
           (f ((lastFin n).val + 1) - f (lastFin n).val) = f (n + 1) - f 0
    have h_head :
        finSum n (fun k => f ((castSuccFin k).val + 1) - f (castSuccFin k).val) =
        finSum n (fun k => f (k.val + 1) - f k.val) := rfl
    rw [h_head, m42_finSum_telescope_fwd n f, add_comm]
    exact sub_add_sub_cancel (f (n + 1)) (f n) (f 0)

/-! ### 42.1 Active-Pump No-Go Theorem for Naive Stateless Memcapacitors & Meminductors -/

/-- Naive internal-energy-free electrostatic energy expression `(S * q²) / 2`. -/
def uNaiveMemC (S q : F) : F :=
  (S * sq q) / 2

/-- Midpoint terminal voltage of a naive stateless charge-controlled memcapacitor `v = S(σ) · q`:
    `v_bar = ((S₁ + S₀) / 2) · ((q₁ + q₀) / 2)`. -/
def vBarNaiveMemC (S0 S1 q0 q1 : F) : F :=
  ((S1 + S0) / 2) * ((q1 + q0) / 2)

/-- Unaccounted parametric stiffness-pumping energy discrepancy on a naive memcapacitor step:
    `ΔA_naive = ((S₁ - S₀) · (q₁² + q₀²)) / 4`. -/
def naiveMemCStepAnomaly (S0 S1 q0 q1 : F) : F :=
  ((S1 - S0) * (sq q1 + sq q0)) / 4

/-- Smooth, even, globally strictly positive polynomial elastance witness
    `S(σ) = S_base + k_S · σ²` (`S(σ) ≥ S_base > 0` for EVERY `σ : F`). -/
def naiveQuadElastance (S_base k_S sigma : F) : F :=
  S_base + k_S * sq sigma

/-- **Theorem 42.1 (`emergent_naive_memcapacitor_step_discrepancy`)**:
    Exact Algebraic First-Law Discrepancy of a Naive Stateless Memcapacitor:
    For ANY step `(q0, S0) → (q1, S1)` over `OrderedField F`:
    1. `(S1 * q1²) / 2 - (S0 * q0²) / 2 = (((S1 + S0) / 2) * ((q1 + q0) / 2)) * (q1 - q0) + ((S1 - S0) * (q1² + q0²)) / 4`;
    2. Subtracting electrical input work `v_bar * (q1 - q0)` leaves the exact non-conservative residual
       `((S1 * q1²) / 2 - (S0 * q0²) / 2) - v_bar * (q1 - q0) = ((S1 - S0) * (q1² + q0²)) / 4`;
    3. Under charge continuity `q1 - q0 = dt * i_bar`, step electrical work obeys
       `dt * (v_bar * i_bar) = ((S1 * q1²) / 2 - (S0 * q0²) / 2) - ((S1 - S0) * (q1² + q0²)) / 4`. -/
theorem emergent_naive_memcapacitor_step_discrepancy
    (S0 S1 q0 q1 dt i_bar : F)
    (h_charge : q1 - q0 = dt * i_bar) :
    ((S1 * sq q1) / 2 - (S0 * sq q0) / 2 =
      (((S1 + S0) / 2) * ((q1 + q0) / 2)) * (q1 - q0) +
        ((S1 - S0) * (sq q1 + sq q0)) / 4) ∧
    (((S1 * sq q1) / 2 - (S0 * sq q0) / 2) -
      vBarNaiveMemC S0 S1 q0 q1 * (q1 - q0) =
        naiveMemCStepAnomaly S0 S1 q0 q1) ∧
    (dt * (vBarNaiveMemC S0 S1 q0 q1 * i_bar) =
      (uNaiveMemC S1 q1 - uNaiveMemC S0 q0) - naiveMemCStepAnomaly S0 S1 q0 q1) := by
  have h_bilin := bilinear_midpoint_diff S0 S1 (sq q0) (sq q1)
  have h_term1 :
      (((S1 + S0) / 2) * (sq q1 - sq q0)) / 2 =
        (((S1 + S0) / 2) * ((q1 + q0) / 2)) * (q1 - q0) := by
    calc (((S1 + S0) / 2) * (sq q1 - sq q0)) / 2
      _ = ((S1 + S0) / 2) * ((sq q1 - sq q0) / 2) := by
          rw [div_eq_mul_inv, mul_assoc, ← div_eq_mul_inv]
      _ = ((S1 + S0) / 2) * (((q1 + q0) / 2) * (q1 - q0)) := by
          rw [m42_half_diff_sq q0 q1]
      _ = (((S1 + S0) / 2) * ((q1 + q0) / 2)) * (q1 - q0) :=
          (mul_assoc _ _ _).symm
  have h_term2 :
      ((S1 - S0) * ((sq q1 + sq q0) / 2)) / 2 =
        ((S1 - S0) * (sq q1 + sq q0)) / 4 := by
    calc ((S1 - S0) * ((sq q1 + sq q0) / 2)) / 2
      _ = ((S1 - S0) * (sq q1 + sq q0)) / 2 / 2 := by
          rw [div_eq_mul_inv (sq q1 + sq q0) 2,
              ← mul_assoc (S1 - S0) (sq q1 + sq q0) (inv 2),
              ← div_eq_mul_inv ((S1 - S0) * (sq q1 + sq q0)) 2]
      _ = ((S1 - S0) * (sq q1 + sq q0)) / 4 :=
          m42_half_div_two ((S1 - S0) * (sq q1 + sq q0))
  have h_split :
      (S1 * sq q1) / 2 - (S0 * sq q0) / 2 =
        (((S1 + S0) / 2) * ((q1 + q0) / 2)) * (q1 - q0) +
          ((S1 - S0) * (sq q1 + sq q0)) / 4 := by
    calc (S1 * sq q1) / 2 - (S0 * sq q0) / 2
      _ = (S1 * sq q1 - S0 * sq q0) / 2 := (m42_sub_div _ _ 2).symm
      _ = ((((S1 + S0) / 2) * (sq q1 - sq q0)) +
           ((S1 - S0) * ((sq q1 + sq q0) / 2))) / 2 := by rw [h_bilin]
      _ = (((S1 + S0) / 2) * (sq q1 - sq q0)) / 2 +
          ((S1 - S0) * ((sq q1 + sq q0) / 2)) / 2 := m42_add_div _ _ 2
      _ = (((S1 + S0) / 2) * ((q1 + q0) / 2)) * (q1 - q0) +
          ((S1 - S0) * (sq q1 + sq q0)) / 4 := by rw [h_term1, h_term2]
  have h_anom :
      ((S1 * sq q1) / 2 - (S0 * sq q0) / 2) -
        vBarNaiveMemC S0 S1 q0 q1 * (q1 - q0) =
          naiveMemCStepAnomaly S0 S1 q0 q1 := by
    unfold vBarNaiveMemC naiveMemCStepAnomaly
    rw [h_split, add_comm, add_sub_cancel]
  have h_work :
      dt * (vBarNaiveMemC S0 S1 q0 q1 * i_bar) =
        (uNaiveMemC S1 q1 - uNaiveMemC S0 q0) - naiveMemCStepAnomaly S0 S1 q0 q1 := by
    unfold uNaiveMemC
    have h_vw : dt * (vBarNaiveMemC S0 S1 q0 q1 * i_bar) =
        vBarNaiveMemC S0 S1 q0 q1 * (q1 - q0) := by
      rw [h_charge, mul_comm dt (vBarNaiveMemC S0 S1 q0 q1 * i_bar),
          mul_assoc (vBarNaiveMemC S0 S1 q0 q1) i_bar dt, mul_comm i_bar dt]
    rw [h_vw, h_split]
    unfold vBarNaiveMemC naiveMemCStepAnomaly
    rw [add_sub_cancel]
  exact ⟨h_split, h_anom, h_work⟩

/-- **Theorem 42.2 (`emergent_naive_memcapacitor_closed_cycle_work_identity`)**:
    Over ANY `K`-step closed state cycle (`q K = q 0` and `S (sigma K) = S (sigma 0)`) of a naive
    stateless memcapacitor, stored electrostatic energy `(S · q²) / 2` cancels identically and
    cumulative electrical input work equals the NEGATIVE cumulative stiffness-charge anomaly:
    `∑_{k < K} dt_k · (v_k · i_k) = - ∑_{k < K} ((S(σ_{k+1}) - S(σ_k)) · (q_{k+1}² + q_k²)) / 4`. -/
theorem emergent_naive_memcapacitor_closed_cycle_work_identity
    {K : Nat} (S : F → F) (q sigma : Nat → F) (dt v_bar i_bar : Fin K → F)
    (h_charge : ∀ k : Fin K, q (k.val + 1) - q k.val = dt k * i_bar k)
    (h_v : ∀ k : Fin K,
      v_bar k = vBarNaiveMemC (S (sigma k.val)) (S (sigma (k.val + 1))) (q k.val) (q (k.val + 1)))
    (hq_closed : q K = q 0)
    (hS_closed : S (sigma K) = S (sigma 0)) :
    finSum K (fun k => dt k * (v_bar k * i_bar k)) =
      -(finSum K (fun k =>
          naiveMemCStepAnomaly (S (sigma k.val)) (S (sigma (k.val + 1))) (q k.val) (q (k.val + 1)))) := by
  have h_step : ∀ k : Fin K,
      dt k * (v_bar k * i_bar k) =
        (uNaiveMemC (S (sigma (k.val + 1))) (q (k.val + 1)) -
         uNaiveMemC (S (sigma k.val)) (q k.val)) -
        naiveMemCStepAnomaly (S (sigma k.val)) (S (sigma (k.val + 1))) (q k.val) (q (k.val + 1)) := by
    intro k
    rw [h_v k]
    exact (emergent_naive_memcapacitor_step_discrepancy
      (S (sigma k.val)) (S (sigma (k.val + 1))) (q k.val) (q (k.val + 1))
      (dt k) (i_bar k) (h_charge k)).2.2
  calc finSum K (fun k => dt k * (v_bar k * i_bar k))
    _ = finSum K (fun k =>
          (uNaiveMemC (S (sigma (k.val + 1))) (q (k.val + 1)) -
           uNaiveMemC (S (sigma k.val)) (q k.val)) -
          naiveMemCStepAnomaly (S (sigma k.val)) (S (sigma (k.val + 1))) (q k.val) (q (k.val + 1))) :=
        finSum_congr h_step
    _ = finSum K (fun k =>
          uNaiveMemC (S (sigma (k.val + 1))) (q (k.val + 1)) -
          uNaiveMemC (S (sigma k.val)) (q k.val)) -
        finSum K (fun k =>
          naiveMemCStepAnomaly (S (sigma k.val)) (S (sigma (k.val + 1))) (q k.val) (q (k.val + 1))) :=
        finSum_sub K _ _
    _ = (uNaiveMemC (S (sigma K)) (q K) - uNaiveMemC (S (sigma 0)) (q 0)) -
        finSum K (fun k =>
          naiveMemCStepAnomaly (S (sigma k.val)) (S (sigma (k.val + 1))) (q k.val) (q (k.val + 1))) := by
        rw [m42_finSum_telescope_fwd K (fun n => uNaiveMemC (S (sigma n)) (q n))]
    _ = -(finSum K (fun k =>
          naiveMemCStepAnomaly (S (sigma k.val)) (S (sigma (k.val + 1))) (q k.val) (q (k.val + 1)))) := by
        rw [hq_closed, hS_closed, sub_self, sub_eq_add_neg, zero_add]

/-- **Theorem 42.3 (`emergent_naive_memcapacitor_free_energy_violation`)**:
    **Out-of-the-Blue Active-Pump No-Go Theorem for Naive Stateless Memcapacitors**:
    Consider the smooth, symmetric, globally positive charge-integral elastance law
    `S(σ) = S_base + k_S · σ²` (`0 < S_base`, `0 < k_S`) with naive stateless voltage law
    `v_bar = ((S(σ₁) + S(σ₀)) / 2) · ((q₁ + q₀) / 2)`, charge continuity `q₁ - q₀ = dt · i_bar`,
    and Chua-Di Ventra charge-integral memory kinematics `σ₁ - σ₀ = dt · ((q₁ + q₀) / 2)`.
    1. **Global Strict Elastance Positivity**: `S_base ≤ S(σ)` and `0 < S(σ)` for EVERY `σ : F`;
    2. **Exact Step Discrepancy**: `((S(σ₁) · q₁²) / 2 - (S(σ₀) · q₀²) / 2) - v_bar · (q₁ - q₀) = ((S(σ₁) - S(σ₀)) · (q₁² + q₀²)) / 4`;
    3. **Constructive 4-Step Closed `(q, σ)` Perpetual-Motion Cycle**:
       Along the exact 4-step trajectory
       `(q, σ) : (0, 0) → (2, 1) → (0, 2) → (-1, 1) → (0, 0)`
       with strictly positive time steps `dt = (1, 1, 2, 2)` and currents `i = (2, -2, -1/2, 1/2)`:
       - Every step satisfies `0 < dt_m`, `q_m - q_{m-1} = dt_m · i_m`, and `σ_m - σ_{m-1} = dt_m · ((q_m + q_{m-1}) / 2)`;
       - Both charge `q` and memory state `σ` return identically to `(0, 0)`;
       - Yet total electrical work supplied INTO the naive memcapacitor evaluates to
         `W_elec_in = -(3 * k_S) < 0` (`0 < -W_elec_in = 3 * k_S`), proving spontaneous generation of
         free electrical energy out of nothing in violation of the First and Second Laws! -/
theorem emergent_naive_memcapacitor_free_energy_violation
    {S_base k_S : F} (hS_base : (0 : F) < S_base) (hk_S : (0 : F) < k_S) :
    let S := naiveQuadElastance S_base k_S
    let q0 : F := 0
    let q1 : F := 2
    let q2 : F := 0
    let q3 : F := -(1 : F)
    let q4 : F := 0
    let s0 : F := 0
    let s1 : F := 1
    let s2 : F := 2
    let s3 : F := 1
    let s4 : F := 0
    let dt1 : F := 1
    let dt2 : F := 1
    let dt3 : F := 2
    let dt4 : F := 2
    let i1 : F := 2
    let i2 : F := -(2 : F)
    let i3 : F := -((1 : F) / 2)
    let i4 : F := (1 : F) / 2
    let v1 := vBarNaiveMemC (S s0) (S s1) q0 q1
    let v2 := vBarNaiveMemC (S s1) (S s2) q1 q2
    let v3 := vBarNaiveMemC (S s2) (S s3) q2 q3
    let v4 := vBarNaiveMemC (S s3) (S s4) q3 q4
    let W_elec_in :=
      ((dt1 * (v1 * i1) + dt2 * (v2 * i2)) + dt3 * (v3 * i3)) + dt4 * (v4 * i4)
    (∀ sigma : F, S_base ≤ S sigma ∧ (0 : F) < S sigma) ∧
    (∀ sigma0 sigma1 qa qb : F,
      ((S sigma1 * sq qb) / 2 - (S sigma0 * sq qa) / 2) -
        vBarNaiveMemC (S sigma0) (S sigma1) qa qb * (qb - qa) =
        ((S sigma1 - S sigma0) * (sq qb + sq qa)) / 4) ∧
    (((0 : F) < dt1 ∧ (0 : F) < dt2 ∧ (0 : F) < dt3 ∧ (0 : F) < dt4) ∧
     (q1 - q0 = dt1 * i1 ∧ q2 - q1 = dt2 * i2 ∧
      q3 - q2 = dt3 * i3 ∧ q4 - q3 = dt4 * i4) ∧
     (s1 - s0 = dt1 * ((q1 + q0) / 2) ∧ s2 - s1 = dt2 * ((q2 + q1) / 2) ∧
      s3 - s2 = dt3 * ((q3 + q2) / 2) ∧ s4 - s3 = dt4 * ((q4 + q3) / 2)) ∧
     (q4 = q0 ∧ s4 = s0)) ∧
    (W_elec_in = -(3 * k_S) ∧ W_elec_in < 0) := by
  intro S q0 q1 q2 q3 q4 s0 s1 s2 s3 s4 dt1 dt2 dt3 dt4 i1 i2 i3 i4 v1 v2 v3 v4 W_elec_in
  have hS_pos : ∀ sigma : F, S_base ≤ S sigma ∧ (0 : F) < S sigma := by
    intro sigma
    have h_term_nn : (0 : F) ≤ k_S * sq sigma := mul_nonneg (le_of_lt hk_S) (sq_nonneg sigma)
    have h_le : S_base ≤ S sigma := by
      apply hyst_sub_nonneg_iff.mp
      show (0 : F) ≤ (S_base + k_S * sq sigma) - S_base
      rw [add_comm S_base _, add_sub_cancel]
      exact h_term_nn
    exact ⟨h_le, add_pos_of_pos_of_nonneg hS_base h_term_nn⟩
  have h_disc : ∀ sigma0 sigma1 qa qb : F,
      ((S sigma1 * sq qb) / 2 - (S sigma0 * sq qa) / 2) -
        vBarNaiveMemC (S sigma0) (S sigma1) qa qb * (qb - qa) =
        ((S sigma1 - S sigma0) * (sq qb + sq qa)) / 4 := by
    intro sigma0 sigma1 qa qb
    exact (emergent_naive_memcapacitor_step_discrepancy
      (S sigma0) (S sigma1) qa qb 1 (qb - qa) (one_mul _).symm).2.1
  have h_dt_pos : (0 : F) < dt1 ∧ (0 : F) < dt2 ∧ (0 : F) < dt3 ∧ (0 : F) < dt4 :=
    ⟨OrderedField.zero_lt_one, OrderedField.zero_lt_one, two_pos, two_pos⟩
  have hq1 : q1 - q0 = dt1 * i1 := by
    show (2 : F) - 0 = 1 * 2
    rw [sub_zero, one_mul]
  have hq2 : q2 - q1 = dt2 * i2 := by
    show (0 : F) - 2 = 1 * (-(2 : F))
    rw [sub_eq_add_neg, zero_add, one_mul]
  have hq3 : q3 - q2 = dt3 * i3 := by
    show (-(1 : F)) - 0 = 2 * (-((1 : F) / 2))
    rw [sub_zero, mul_neg, mul_div_cancel_left 1 two_ne_zero]
  have hq4 : q4 - q3 = dt4 * i4 := by
    show (0 : F) - (-(1 : F)) = 2 * ((1 : F) / 2)
    rw [sub_eq_add_neg, zero_add, neg_neg, mul_div_cancel_left 1 two_ne_zero]
  have hs1 : s1 - s0 = dt1 * ((q1 + q0) / 2) := by
    show (1 : F) - 0 = 1 * (((2 : F) + 0) / 2)
    rw [sub_zero, one_mul, add_zero, m42_div_self two_ne_zero]
  have hs2 : s2 - s1 = dt2 * ((q2 + q1) / 2) := by
    show ((1 : F) + 1) - 1 = 1 * (((0 : F) + 2) / 2)
    rw [add_sub_cancel, one_mul, zero_add, m42_div_self two_ne_zero]
  have hs3 : s3 - s2 = dt3 * ((q3 + q2) / 2) := by
    show (1 : F) - (1 + 1) = 2 * (((-(1 : F)) + 0) / 2)
    have h12 : (1 : F) - (1 + 1) = -(1 : F) := by
      rw [← neg_sub (1 + 1) 1, add_sub_cancel]
    rw [h12, add_zero, mul_div_cancel_left (-(1 : F)) two_ne_zero]
  have hs4 : s4 - s3 = dt4 * ((q4 + q3) / 2) := by
    show (0 : F) - 1 = 2 * (((0 : F) + (-(1 : F))) / 2)
    rw [sub_eq_add_neg 0 1, zero_add, mul_div_cancel_left (-(1 : F)) two_ne_zero]
  -- Evaluate total work via step discrepancy identity + exact state telescoping
  have hw1 := (emergent_naive_memcapacitor_step_discrepancy (S s0) (S s1) q0 q1 dt1 i1 hq1).2.2
  have hw2 := (emergent_naive_memcapacitor_step_discrepancy (S s1) (S s2) q1 q2 dt2 i2 hq2).2.2
  have hw3 := (emergent_naive_memcapacitor_step_discrepancy (S s2) (S s3) q2 q3 dt3 i3 hq3).2.2
  have hw4 := (emergent_naive_memcapacitor_step_discrepancy (S s3) (S s4) q3 q4 dt4 i4 hq4).2.2
  let U0 := uNaiveMemC (S s0) q0
  let U1 := uNaiveMemC (S s1) q1
  let U2 := uNaiveMemC (S s2) q2
  let U3 := uNaiveMemC (S s3) q3
  let A1 := naiveMemCStepAnomaly (S s0) (S s1) q0 q1
  let A2 := naiveMemCStepAnomaly (S s1) (S s2) q1 q2
  let A3 := naiveMemCStepAnomaly (S s2) (S s3) q2 q3
  let A4 := naiveMemCStepAnomaly (S s3) (S s0) q3 q0
  have h_w_tele : W_elec_in = -(((A1 + A2) + A3) + A4) := by
    unfold W_elec_in
    have hw4' : dt4 * (v4 * i4) = (U0 - U3) - A4 := hw4
    rw [hw1, hw2, hw3, hw4']
    calc ((((U1 - U0) - A1) + ((U2 - U1) - A2)) + ((U3 - U2) - A3)) + ((U0 - U3) - A4)
      _ = ((((U1 - U0) + (U2 - U1)) - (A1 + A2)) + ((U3 - U2) - A3)) + ((U0 - U3) - A4) := by
          rw [sub_add_sub_comm (U1 - U0) A1 (U2 - U1) A2]
      _ = (((U2 - U0) - (A1 + A2)) + ((U3 - U2) - A3)) + ((U0 - U3) - A4) := by
          rw [add_comm (U1 - U0) (U2 - U1), sub_add_sub_cancel U2 U1 U0]
      _ = (((U2 - U0) + (U3 - U2)) - ((A1 + A2) + A3)) + ((U0 - U3) - A4) := by
          rw [sub_add_sub_comm (U2 - U0) (A1 + A2) (U3 - U2) A3]
      _ = ((U3 - U0) - ((A1 + A2) + A3)) + ((U0 - U3) - A4) := by
          rw [add_comm (U2 - U0) (U3 - U2), sub_add_sub_cancel U3 U2 U0]
      _ = ((U3 - U0) + (U0 - U3)) - (((A1 + A2) + A3) + A4) := by
          rw [sub_add_sub_comm (U3 - U0) ((A1 + A2) + A3) (U0 - U3) A4]
      _ = -(((A1 + A2) + A3) + A4) := by
          rw [sub_add_sub_cancel U3 U0 U3, sub_self, sub_eq_add_neg, zero_add]
  have h_sq0 : sq (0 : F) = 0 := mul_zero 0
  have h_sq1 : sq (1 : F) = 1 := mul_one 1
  have h_sqn1 : sq (-(1 : F)) = 1 := by
    unfold sq
    rw [neg_mul_neg, mul_one]
  have h_sq2 : sq (2 : F) = 4 := m42_two_mul_two
  have h_dS1 : S s1 - S s0 = k_S := by
    show (S_base + k_S * sq (1 : F)) - (S_base + k_S * sq (0 : F)) = k_S
    rw [h_sq1, h_sq0, mul_one, mul_zero, add_zero, add_comm S_base k_S, add_sub_cancel]
  have h_dS2 : S s2 - S s1 = 3 * k_S := by
    show (S_base + k_S * sq (2 : F)) - (S_base + k_S * sq (1 : F)) = 3 * k_S
    rw [h_sq2, h_sq1, ← sub_add_sub_comm S_base S_base (k_S * 4) (k_S * 1),
        sub_self, zero_add, ← mul_sub k_S 4 1, m42_four_sub_one, mul_comm]
  have h_dS3 : S s3 - S s2 = -(3 * k_S) := by
    show S s1 - S s2 = -(3 * k_S)
    rw [← neg_sub (S s2) (S s1), h_dS2]
  have h_dS4 : S s0 - S s3 = -k_S := by
    show S s0 - S s1 = -k_S
    rw [← neg_sub (S s1) (S s0), h_dS1]
  have hA1 : A1 = k_S := by
    show ((S s1 - S s0) * (sq (2 : F) + sq (0 : F))) / 4 = k_S
    rw [h_dS1, h_sq2, h_sq0, add_zero, mul_div_cancel_right k_S four_ne_zero]
  have hA2 : A2 = 3 * k_S := by
    show ((S s2 - S s1) * (sq (0 : F) + sq (2 : F))) / 4 = 3 * k_S
    rw [h_dS2, h_sq0, h_sq2, zero_add, mul_div_cancel_right (3 * k_S) four_ne_zero]
  have hA3 : A3 = (-(3 * k_S)) / 4 := by
    show ((S s3 - S s2) * (sq (-(1 : F)) + sq (0 : F))) / 4 = (-(3 * k_S)) / 4
    rw [h_dS3, h_sqn1, h_sq0, add_zero, mul_one]
  have hA4 : A4 = (-k_S) / 4 := by
    show ((S s0 - S s3) * (sq (0 : F) + sq (-(1 : F)))) / 4 = (-k_S) / 4
    rw [h_dS4, h_sq0, h_sqn1, zero_add, mul_one]
  have h_13_kS : k_S + 3 * k_S = 4 * k_S := by
    calc k_S + 3 * k_S
      _ = 1 * k_S + 3 * k_S := by rw [one_mul]
      _ = (1 + 3) * k_S := (add_mul 1 3 k_S).symm
      _ = 4 * k_S := by rw [m42_one_add_three]
  have hA34 : A3 + A4 = -k_S := by
    rw [hA3, hA4, ← m42_add_div, ← neg_add (3 * k_S) k_S,
        add_comm (3 * k_S) k_S, h_13_kS, m42_neg_div,
        mul_comm 4 k_S, mul_div_cancel_right k_S four_ne_zero]
  have h_Asum : ((A1 + A2) + A3) + A4 = 3 * k_S := by
    rw [add_assoc (A1 + A2) A3 A4, hA1, hA2, h_13_kS, hA34,
        ← m42_three_add_one, add_mul 3 1 k_S, one_mul,
        add_assoc (3 * k_S) k_S (-k_S), add_neg_cancel, add_zero]
  have hW_eq : W_elec_in = -(3 * k_S) := by
    rw [h_w_tele, h_Asum]
  have hW_lt : W_elec_in < 0 := by
    rw [hW_eq]
    exact m42_neg_lt_zero_of_pos (OrderedField.mul_pos three_pos hk_S)
  exact ⟨hS_pos, h_disc, ⟨h_dt_pos, ⟨hq1, hq2, hq3, hq4⟩, ⟨hs1, hs2, hs3, hs4⟩, ⟨rfl, rfl⟩⟩,
    ⟨hW_eq, hW_lt⟩⟩

/-- **Theorem 42.4 (`emergent_naive_meminductor_free_energy_violation`)**:
    Exact Magnetic Dual Active-Pump No-Go Theorem for Naive Stateless Meminductors:
    For any naive flux-controlled meminductor `i_bar = ((Γ(ρ₁) + Γ(ρ₀)) / 2) · ((Φ₁ + Φ₀) / 2)`
    with Faraday linkage `Φ₁ - Φ₀ = dt · v_bar`, time-integrated flux memory `ρ₁ - ρ₀ = dt · ((Φ₁ + Φ₀) / 2)`,
    and globally positive inverse inductance `Γ(ρ) = Γ_base + k_G · ρ²` (`0 < Γ_base`, `0 < k_G`),
    the exact 4-step closed `(Φ, ρ)` cycle `(0, 0) → (2, 1) → (0, 2) → (-1, 1) → (0, 0)` yields
    `W_mag_in = -(3 * k_G) < 0` (spontaneous active magnetic power generation out of nothing). -/
theorem emergent_naive_meminductor_free_energy_violation
    {Gamma_base k_G : F} (hG_base : (0 : F) < Gamma_base) (hk_G : (0 : F) < k_G) :
    let Gamma := naiveQuadElastance Gamma_base k_G
    let Phi0 : F := 0
    let Phi1 : F := 2
    let Phi2 : F := 0
    let Phi3 : F := -(1 : F)
    let Phi4 : F := 0
    let r0 : F := 0
    let r1 : F := 1
    let r2 : F := 2
    let r3 : F := 1
    let r4 : F := 0
    let dt1 : F := 1
    let dt2 : F := 1
    let dt3 : F := 2
    let dt4 : F := 2
    let v1 : F := 2
    let v2 : F := -(2 : F)
    let v3 : F := -((1 : F) / 2)
    let v4 : F := (1 : F) / 2
    let i1 := vBarNaiveMemC (Gamma r0) (Gamma r1) Phi0 Phi1
    let i2 := vBarNaiveMemC (Gamma r1) (Gamma r2) Phi1 Phi2
    let i3 := vBarNaiveMemC (Gamma r2) (Gamma r3) Phi2 Phi3
    let i4 := vBarNaiveMemC (Gamma r3) (Gamma r4) Phi3 Phi4
    let W_mag_in :=
      ((dt1 * (v1 * i1) + dt2 * (v2 * i2)) + dt3 * (v3 * i3)) + dt4 * (v4 * i4)
    (∀ rho : F, Gamma_base ≤ Gamma rho ∧ (0 : F) < Gamma rho) ∧
    (∀ rho0 rho1 Pa Pb : F,
      ((Gamma rho1 * sq Pb) / 2 - (Gamma rho0 * sq Pa) / 2) -
        vBarNaiveMemC (Gamma rho0) (Gamma rho1) Pa Pb * (Pb - Pa) =
        ((Gamma rho1 - Gamma rho0) * (sq Pb + sq Pa)) / 4) ∧
    (Phi4 = Phi0 ∧ r4 = r0) ∧
    (W_mag_in = -(3 * k_G) ∧ W_mag_in < 0) := by
  intro Gamma Phi0 Phi1 Phi2 Phi3 Phi4 r0 r1 r2 r3 r4 dt1 dt2 dt3 dt4 v1 v2 v3 v4 i1 i2 i3 i4 W_mag_in
  have h_dual := emergent_naive_memcapacitor_free_energy_violation hG_base hk_G
  have h_comm_W :
      W_mag_in =
        ((dt1 * (i1 * v1) + dt2 * (i2 * v2)) + dt3 * (i3 * v3)) + dt4 * (i4 * v4) := by
    unfold W_mag_in
    rw [mul_comm v1 i1, mul_comm v2 i2, mul_comm v3 i3, mul_comm v4 i4]
  rw [h_comm_W]
  exact ⟨h_dual.1, h_dual.2.1, ⟨rfl, rfl⟩, h_dual.2.2.2⟩

/-! ### 42.2 Thermodynamically Consistent Ferroelectric-Poling / Viscoelastic Memcapacitor -/

/-- Joint Helmholtz free energy of a thermodynamically consistent ferroelectric-poling /
    viscoelastic-membrane memcapacitor with terminal charge `q` and internal domain coordinate `z`:
    `U_memC(q, z) = ((S_min + ds · z²) · q²) / 2 + (k_z · z²) / 2`. -/
def uMemcapacitor (S_min ds k_z q z : F) : F :=
  ((S_min + ds * sq z) * sq q) / 2 + (k_z * sq z) / 2

/-- History-dependent effective step elastance `S_eff(z₀, z₁) = S_min + ds · ((z₁² + z₀²) / 2)`. -/
def memcapacitorElastance (S_min ds z0 z1 : F) : F :=
  S_min + ds * ((sq z1 + sq z0) / 2)

/-- Charge-modulated effective internal domain restoring stiffness
    `K_eff(q₀, q₁) = k_z + ds · ((q₁² + q₀²) / 2)`. -/
def memcapacitorDomainStiffness (k_z ds q0 q1 : F) : F :=
  k_z + ds * ((sq q1 + sq q0) / 2)

/-- Conjugate thermodynamic restoring + electrostrictive force on internal coordinate `z`:
    `f_z(q₀, q₁, z₀, z₁) = (k_z + ds · ((q₁² + q₀²) / 2)) · ((z₁ + z₀) / 2)`. -/
def memcapacitorDomainForce (k_z ds q0 q1 z0 z1 : F) : F :=
  memcapacitorDomainStiffness k_z ds q0 q1 * ((z1 + z0) / 2)

/-- Per-step internal Landau-Khalatnikov / viscoelastic domain-wall relaxation heat:
    `Q_domain = (η_z · (z₁ - z₀)²) / dt`. -/
def memcapacitorDomainDiss (eta_z dt z0 z1 : F) : F :=
  (eta_z * sq (z1 - z0)) / dt

/-- **Theorem 42.5 (`emergent_memcapacitor_free_energy_gradient_and_positivity`)**:
    Exact Joint Variational Discrete Gradient & Positivity of `uMemcapacitor`:
    For all parameters `S_min ds k_z : F` and states `(q0, z0), (q1, z1) : F`:
    1. **Exact Discrete Partial-Gradient Identity** (zero calculus assumed!):
       `uMemcapacitor S_min ds k_z q1 z1 - uMemcapacitor S_min ds k_z q0 z0 = (memcapacitorElastance S_min ds z0 z1 * ((q1 + q0) / 2)) * (q1 - q0) + memcapacitorDomainForce k_z ds q0 q1 z0 z1 * (z1 - z0)`;
    2. When `0 < S_min`, `0 ≤ ds`, `0 ≤ k_z`:
       - `uMemcapacitor S_min ds k_z 0 0 = 0`,
       - `0 ≤ uMemcapacitor S_min ds k_z q z` for all `q, z : F`,
       - `0 < uMemcapacitor S_min ds k_z q z` whenever `q ≠ 0`,
       - `S_min ≤ memcapacitorElastance S_min ds z0 z1` and `0 < memcapacitorElastance S_min ds z0 z1`. -/
theorem emergent_memcapacitor_free_energy_gradient_and_positivity
    (S_min ds k_z : F) :
    (∀ q0 q1 z0 z1 : F,
      uMemcapacitor S_min ds k_z q1 z1 - uMemcapacitor S_min ds k_z q0 z0 =
        (memcapacitorElastance S_min ds z0 z1 * ((q1 + q0) / 2)) * (q1 - q0) +
          memcapacitorDomainForce k_z ds q0 q1 z0 z1 * (z1 - z0)) ∧
    ((0 : F) < S_min → (0 : F) ≤ ds → (0 : F) ≤ k_z →
      uMemcapacitor S_min ds k_z 0 0 = 0 ∧
      (∀ q z : F, (0 : F) ≤ uMemcapacitor S_min ds k_z q z) ∧
      (∀ q z : F, q ≠ 0 → (0 : F) < uMemcapacitor S_min ds k_z q z) ∧
      (∀ z0 z1 : F,
        S_min ≤ memcapacitorElastance S_min ds z0 z1 ∧
        (0 : F) < memcapacitorElastance S_min ds z0 z1)) := by
  have h_grad : ∀ q0 q1 z0 z1 : F,
      uMemcapacitor S_min ds k_z q1 z1 - uMemcapacitor S_min ds k_z q0 z0 =
        (memcapacitorElastance S_min ds z0 z1 * ((q1 + q0) / 2)) * (q1 - q0) +
          memcapacitorDomainForce k_z ds q0 q1 z0 z1 * (z1 - z0) := by
    intro q0 q1 z0 z1
    unfold uMemcapacitor memcapacitorElastance memcapacitorDomainForce memcapacitorDomainStiffness
    have h_s_quad :
        (S_min * sq q1) / 2 - (S_min * sq q0) / 2 =
          (S_min * ((q1 + q0) / 2)) * (q1 - q0) := by
      rw [midpoint_quadratic_diff S_min q1 q0,
          mul_assoc S_min (q1 - q0) ((q1 + q0) / 2),
          mul_comm (q1 - q0) ((q1 + q0) / 2),
          ← mul_assoc S_min ((q1 + q0) / 2) (q1 - q0)]
    have h_k_quad :
        (k_z * sq z1) / 2 - (k_z * sq z0) / 2 =
          (k_z * ((z1 + z0) / 2)) * (z1 - z0) := by
      rw [midpoint_quadratic_diff k_z z1 z0,
          mul_assoc k_z (z1 - z0) ((z1 + z0) / 2),
          mul_comm (z1 - z0) ((z1 + z0) / 2),
          ← mul_assoc k_z ((z1 + z0) / 2) (z1 - z0)]
    have h_zq_bilin :
        ((ds * sq z1) * sq q1) / 2 - ((ds * sq z0) * sq q0) / 2 =
          ((ds * ((sq z1 + sq z0) / 2)) * ((q1 + q0) / 2)) * (q1 - q0) +
          ((ds * ((sq q1 + sq q0) / 2)) * ((z1 + z0) / 2)) * (z1 - z0) := by
      have h_b := bilinear_midpoint_diff (sq z0) (sq z1) (sq q0) (sq q1)
      have h_half_b :
          (sq z1 * sq q1 - sq z0 * sq q0) / 2 =
            (((sq z1 + sq z0) / 2) * ((q1 + q0) / 2)) * (q1 - q0) +
            (((sq q1 + sq q0) / 2) * ((z1 + z0) / 2)) * (z1 - z0) := by
        calc (sq z1 * sq q1 - sq z0 * sq q0) / 2
          _ = (((sq z1 + sq z0) / 2) * (sq q1 - sq q0) +
               (sq z1 - sq z0) * ((sq q1 + sq q0) / 2)) / 2 := by rw [h_b]
          _ = (((sq z1 + sq z0) / 2) * (sq q1 - sq q0)) / 2 +
              ((sq z1 - sq z0) * ((sq q1 + sq q0) / 2)) / 2 := m42_add_div _ _ 2
          _ = ((sq z1 + sq z0) / 2) * ((sq q1 - sq q0) / 2) +
              ((sq q1 + sq q0) / 2) * ((sq z1 - sq z0) / 2) := by
              rw [div_eq_mul_inv (((sq z1 + sq z0) / 2) * (sq q1 - sq q0)) 2,
                  mul_assoc ((sq z1 + sq z0) / 2) (sq q1 - sq q0) (inv 2),
                  ← div_eq_mul_inv (sq q1 - sq q0) 2,
                  mul_comm (sq z1 - sq z0) ((sq q1 + sq q0) / 2),
                  div_eq_mul_inv (((sq q1 + sq q0) / 2) * (sq z1 - sq z0)) 2,
                  mul_assoc ((sq q1 + sq q0) / 2) (sq z1 - sq z0) (inv 2),
                  ← div_eq_mul_inv (sq z1 - sq z0) 2]
          _ = (((sq z1 + sq z0) / 2) * ((q1 + q0) / 2)) * (q1 - q0) +
              (((sq q1 + sq q0) / 2) * ((z1 + z0) / 2)) * (z1 - z0) := by
              rw [m42_half_diff_sq q0 q1, m42_half_diff_sq z0 z1,
                  ← mul_assoc ((sq z1 + sq z0) / 2) ((q1 + q0) / 2) (q1 - q0),
                  ← mul_assoc ((sq q1 + sq q0) / 2) ((z1 + z0) / 2) (z1 - z0)]
      calc ((ds * sq z1) * sq q1) / 2 - ((ds * sq z0) * sq q0) / 2
        _ = (ds * (sq z1 * sq q1) - ds * (sq z0 * sq q0)) / 2 := by
            rw [mul_assoc ds (sq z1) (sq q1), mul_assoc ds (sq z0) (sq q0), m42_sub_div]
        _ = ds * ((sq z1 * sq q1 - sq z0 * sq q0) / 2) := by
            rw [← mul_sub ds, div_eq_mul_inv, mul_assoc, ← div_eq_mul_inv]
        _ = ds * ((((sq z1 + sq z0) / 2) * ((q1 + q0) / 2)) * (q1 - q0) +
                  (((sq q1 + sq q0) / 2) * ((z1 + z0) / 2)) * (z1 - z0)) := by
            rw [h_half_b]
        _ = ((ds * ((sq z1 + sq z0) / 2)) * ((q1 + q0) / 2)) * (q1 - q0) +
            ((ds * ((sq q1 + sq q0) / 2)) * ((z1 + z0) / 2)) * (z1 - z0) := by
            rw [mul_add ds,
                ← mul_assoc ds (((sq z1 + sq z0) / 2) * ((q1 + q0) / 2)) (q1 - q0),
                ← mul_assoc ds ((sq z1 + sq z0) / 2) ((q1 + q0) / 2),
                ← mul_assoc ds (((sq q1 + sq q0) / 2) * ((z1 + z0) / 2)) (z1 - z0),
                ← mul_assoc ds ((sq q1 + sq q0) / 2) ((z1 + z0) / 2)]
    have h_u1 :
        ((S_min + ds * sq z1) * sq q1) / 2 =
          (S_min * sq q1) / 2 + ((ds * sq z1) * sq q1) / 2 := by
      rw [add_mul, m42_add_div]
    have h_u0 :
        ((S_min + ds * sq z0) * sq q0) / 2 =
          (S_min * sq q0) / 2 + ((ds * sq z0) * sq q0) / 2 := by
      rw [add_mul, m42_add_div]
    rw [h_u1, h_u0,
        ← sub_add_sub_comm
            ((S_min * sq q1) / 2 + ((ds * sq z1) * sq q1) / 2)
            ((S_min * sq q0) / 2 + ((ds * sq z0) * sq q0) / 2)
            ((k_z * sq z1) / 2) ((k_z * sq z0) / 2),
        ← sub_add_sub_comm
            ((S_min * sq q1) / 2) ((S_min * sq q0) / 2)
            (((ds * sq z1) * sq q1) / 2) (((ds * sq z0) * sq q0) / 2),
        h_s_quad, h_zq_bilin, h_k_quad]
    let Aq := (S_min * ((q1 + q0) / 2)) * (q1 - q0)
    let Bq := ((ds * ((sq z1 + sq z0) / 2)) * ((q1 + q0) / 2)) * (q1 - q0)
    let Bz := ((ds * ((sq q1 + sq q0) / 2)) * ((z1 + z0) / 2)) * (z1 - z0)
    let Az := (k_z * ((z1 + z0) / 2)) * (z1 - z0)
    calc (Aq + (Bq + Bz)) + Az
      _ = (Aq + Bq) + (Az + Bz) := by
          rw [← add_assoc Aq Bq Bz, add_assoc (Aq + Bq) Bz Az, add_comm Bz Az]
      _ = ((S_min + ds * ((sq z1 + sq z0) / 2)) * ((q1 + q0) / 2)) * (q1 - q0) +
          ((k_z + ds * ((sq q1 + sq q0) / 2)) * ((z1 + z0) / 2)) * (z1 - z0) := by
          unfold Aq Bq Az Bz
          rw [← add_mul (S_min * ((q1 + q0) / 2)) _ (q1 - q0),
              ← add_mul S_min (ds * ((sq z1 + sq z0) / 2)) ((q1 + q0) / 2),
              ← add_mul (k_z * ((z1 + z0) / 2)) _ (z1 - z0),
              ← add_mul k_z (ds * ((sq q1 + sq q0) / 2)) ((z1 + z0) / 2)]
  refine ⟨h_grad, ?_⟩
  intro hS hds hkz
  have h_zero : uMemcapacitor S_min ds k_z 0 0 = 0 := by
    unfold uMemcapacitor sq
    rw [mul_zero, mul_zero, mul_zero, div_eq_mul_inv 0 2, zero_mul, add_zero]
  have h_nn : ∀ q z : F, (0 : F) ≤ uMemcapacitor S_min ds k_z q z := by
    intro q z
    unfold uMemcapacitor
    have hSz_pos : (0 : F) < S_min + ds * sq z :=
      add_pos_of_pos_of_nonneg hS (mul_nonneg hds (sq_nonneg z))
    exact add_nonneg
      (m42_div_nonneg (mul_nonneg (le_of_lt hSz_pos) (sq_nonneg q)) two_pos)
      (m42_div_nonneg (mul_nonneg hkz (sq_nonneg z)) two_pos)
  have h_pos_q : ∀ q z : F, q ≠ 0 → (0 : F) < uMemcapacitor S_min ds k_z q z := by
    intro q z hq
    unfold uMemcapacitor
    have hSz_pos : (0 : F) < S_min + ds * sq z :=
      add_pos_of_pos_of_nonneg hS (mul_nonneg hds (sq_nonneg z))
    exact add_pos_of_pos_of_nonneg
      (div_pos (OrderedField.mul_pos hSz_pos (sq_pos_of_ne_zero hq)) two_pos)
      (m42_div_nonneg (mul_nonneg hkz (sq_nonneg z)) two_pos)
  have h_elast : ∀ z0 z1 : F,
      S_min ≤ memcapacitorElastance S_min ds z0 z1 ∧
      (0 : F) < memcapacitorElastance S_min ds z0 z1 := by
    intro z0 z1
    unfold memcapacitorElastance
    have h_mod_nn : (0 : F) ≤ ds * ((sq z1 + sq z0) / 2) :=
      mul_nonneg hds (m42_div_nonneg (add_nonneg (sq_nonneg z1) (sq_nonneg z0)) two_pos)
    have h_le : S_min ≤ S_min + ds * ((sq z1 + sq z0) / 2) := by
      apply hyst_sub_nonneg_iff.mp
      rw [add_comm S_min _, add_sub_cancel]
      exact h_mod_nn
    exact ⟨h_le, add_pos_of_pos_of_nonneg hS h_mod_nn⟩
  exact ⟨h_zero, h_nn, h_pos_q, h_elast⟩

/-- **Theorem 42.6 (`emergent_thermodynamic_memcapacitor_passivity_and_pinched_hysteresis`)**:
    First- & Second-Law Compliant Ferroelectric / Viscoelastic Memcapacitor Theorem:
    Given `0 < S_min`, `0 ≤ ds`, `0 ≤ k_z`, `0 < eta_z`, `0 < dt`, charge continuity
    `q1 - q0 = dt * i_bar`, state-dependent elastance voltage law
    `v_bar = (S_min + ds * ((sq z1 + sq z0) / 2)) * ((q1 + q0) / 2)`, and overdamped
    domain-wall relaxation `eta_z * (z1 - z0) = -(dt * ((k_z + ds * ((sq q1 + sq q0) / 2)) * ((z1 + z0) / 2)))`:
    1. **Unconditional Elastance Positivity**: `S_min ≤ S_eff(z0, z1)` and `0 < S_eff(z0, z1)`;
    2. **Pinched `(0, 0)` Charge-Voltage Hysteresis**: `(q1 + q0) / 2 = 0 ↔ v_bar = 0` regardless
       of internal memory state `(z0, z1)`, while for `0 < ds` and `(q1 + q0) / 2 ≠ 0`, distinct
       internal domain amplitudes `sq z1 + sq z0 ≠ sq z1' + sq z0'` yield strictly distinct
       terminal voltages (history-dependent multi-valued pinched hysteresis);
    3. **Exact Discrete First-Law Energy Balance**:
       `(uMemcapacitor S_min ds k_z q1 z1 - uMemcapacitor S_min ds k_z q0 z0) + (eta_z * sq (z1 - z0)) / dt = dt * (v_bar * i_bar)`;
    4. **Unconditional Second-Law Domain Dissipation Positivity**:
       `0 ≤ (eta_z * sq (z1 - z0)) / dt` and `(z1 ≠ z0 ↔ 0 < (eta_z * sq (z1 - z0)) / dt)`. -/
theorem emergent_thermodynamic_memcapacitor_passivity_and_pinched_hysteresis
    {S_min ds k_z eta_z dt q0 q1 z0 z1 v_bar i_bar : F}
    (hS_min : (0 : F) < S_min)
    (hds    : (0 : F) ≤ ds)
    (hk_z   : (0 : F) ≤ k_z)
    (heta_z : (0 : F) < eta_z)
    (hdt    : (0 : F) < dt)
    (h_charge : q1 - q0 = dt * i_bar)
    (h_volt   : v_bar = memcapacitorElastance S_min ds z0 z1 * ((q1 + q0) / 2))
    (h_relax  : eta_z * (z1 - z0) = -(dt * memcapacitorDomainForce k_z ds q0 q1 z0 z1)) :
    (S_min ≤ memcapacitorElastance S_min ds z0 z1 ∧
     (0 : F) < memcapacitorElastance S_min ds z0 z1) ∧
    (((q1 + q0) / 2 = 0 ↔ v_bar = 0) ∧
     (∀ z0' z1' : F, (0 : F) < ds → (q1 + q0) / 2 ≠ 0 →
       sq z1 + sq z0 ≠ sq z1' + sq z0' →
       v_bar ≠ memcapacitorElastance S_min ds z0' z1' * ((q1 + q0) / 2))) ∧
    ((uMemcapacitor S_min ds k_z q1 z1 - uMemcapacitor S_min ds k_z q0 z0) +
       (eta_z * sq (z1 - z0)) / dt = dt * (v_bar * i_bar)) ∧
    ((0 : F) ≤ (eta_z * sq (z1 - z0)) / dt ∧
     (z1 ≠ z0 ↔ (0 : F) < (eta_z * sq (z1 - z0)) / dt)) := by
  have h_base := emergent_memcapacitor_free_energy_gradient_and_positivity S_min ds k_z
  have h_elast := (h_base.2 hS_min hds hk_z).2.2.2 z0 z1
  have hS_ne : memcapacitorElastance S_min ds z0 z1 ≠ 0 := ne_of_gt h_elast.2
  have hdt_ne : dt ≠ 0 := ne_of_gt hdt
  have h_pinch : (q1 + q0) / 2 = 0 ↔ v_bar = 0 := by
    constructor
    · intro hq0
      rw [h_volt, hq0, mul_zero]
    · intro hv0
      rw [h_volt] at hv0
      apply eq_of_mul_right_cancel hS_ne
      rw [zero_mul, mul_comm ((q1 + q0) / 2) _, hv0]
  have h_branch_sep : ∀ z0' z1' : F, (0 : F) < ds → (q1 + q0) / 2 ≠ 0 →
      sq z1 + sq z0 ≠ sq z1' + sq z0' →
      v_bar ≠ memcapacitorElastance S_min ds z0' z1' * ((q1 + q0) / 2) := by
    intro z0' z1' hds_pos hq_ne hz_ne hv_eq
    rw [h_volt] at hv_eq
    have hS_eq : memcapacitorElastance S_min ds z0 z1 = memcapacitorElastance S_min ds z0' z1' :=
      eq_of_mul_right_cancel hq_ne hv_eq
    unfold memcapacitorElastance at hS_eq
    have h_ds_eq : ds * ((sq z1 + sq z0) / 2) = ds * ((sq z1' + sq z0') / 2) :=
      add_left_cancel hS_eq
    have h_half_eq : (sq z1 + sq z0) / 2 = (sq z1' + sq z0') / 2 := by
      apply eq_of_mul_right_cancel (ne_of_gt hds_pos)
      rw [mul_comm _ ds, h_ds_eq, mul_comm ds _]
    have h_sum_eq : sq z1 + sq z0 = sq z1' + sq z0' := by
      calc sq z1 + sq z0
        _ = ((sq z1 + sq z0) / 2) * 2 := (div_mul_cancel _ two_ne_zero).symm
        _ = ((sq z1' + sq z0') / 2) * 2 := by rw [h_half_eq]
        _ = sq z1' + sq z0' := div_mul_cancel _ two_ne_zero
    exact hz_ne h_sum_eq
  -- Domain-wall force work equals negative internal dissipation
  have h_force_diss :
      memcapacitorDomainForce k_z ds q0 q1 z0 z1 * (z1 - z0) =
        -((eta_z * sq (z1 - z0)) / dt) := by
    apply eq_of_mul_right_cancel hdt_ne
    have h_lhs :
        (memcapacitorDomainForce k_z ds q0 q1 z0 z1 * (z1 - z0)) * dt =
          -(eta_z * sq (z1 - z0)) := by
      calc (memcapacitorDomainForce k_z ds q0 q1 z0 z1 * (z1 - z0)) * dt
        _ = (dt * memcapacitorDomainForce k_z ds q0 q1 z0 z1) * (z1 - z0) := by
            rw [mul_comm _ dt, ← mul_assoc dt _ (z1 - z0)]
        _ = (-(eta_z * (z1 - z0))) * (z1 - z0) := by
            have h_neg_r : dt * memcapacitorDomainForce k_z ds q0 q1 z0 z1 =
                -(eta_z * (z1 - z0)) := by
              rw [← neg_neg (dt * memcapacitorDomainForce k_z ds q0 q1 z0 z1), ← h_relax]
            rw [h_neg_r]
        _ = -(eta_z * sq (z1 - z0)) := by
            unfold sq
            rw [neg_mul, mul_assoc]
    have h_rhs : (-((eta_z * sq (z1 - z0)) / dt)) * dt = -(eta_z * sq (z1 - z0)) := by
      rw [neg_mul, div_mul_cancel _ hdt_ne]
    exact h_lhs.trans h_rhs.symm
  have h_elec_work :
      (memcapacitorElastance S_min ds z0 z1 * ((q1 + q0) / 2)) * (q1 - q0) =
        dt * (v_bar * i_bar) := by
    rw [← h_volt, h_charge, mul_comm v_bar (dt * i_bar), mul_assoc dt i_bar v_bar,
        mul_comm i_bar v_bar]
  have h_balance :
      (uMemcapacitor S_min ds k_z q1 z1 - uMemcapacitor S_min ds k_z q0 z0) +
        (eta_z * sq (z1 - z0)) / dt = dt * (v_bar * i_bar) := by
    rw [h_base.1 q0 q1 z0 z1, h_elec_work, h_force_diss, ← sub_eq_add_neg, sub_add_cancel]
  have h_diss_nn : (0 : F) ≤ (eta_z * sq (z1 - z0)) / dt :=
    m42_div_nonneg (mul_nonneg (le_of_lt heta_z) (sq_nonneg (z1 - z0))) hdt
  have h_diss_strict : z1 ≠ z0 ↔ (0 : F) < (eta_z * sq (z1 - z0)) / dt := by
    constructor
    · intro hne
      have h_dz_ne : z1 - z0 ≠ 0 := fun h0 => hne (sub_eq_zero_iff.mp h0)
      exact div_pos (OrderedField.mul_pos heta_z (sq_pos_of_ne_zero h_dz_ne)) hdt
    · intro hpos heq
      rw [heq, sub_self] at hpos
      unfold sq at hpos
      rw [mul_zero, mul_zero, div_eq_mul_inv 0 dt, zero_mul] at hpos
      exact OrderedField.lt_irrefl 0 hpos
  exact ⟨h_elast, ⟨h_pinch, h_branch_sep⟩, h_balance, ⟨h_diss_nn, h_diss_strict⟩⟩

/-- Closed-form implicit midpoint domain-wall update for a thermodynamic memcapacitor:
    `z₁ = ((2 η_z - dt · K_eff(q₀, q₁)) / (2 η_z + dt · K_eff(q₀, q₁))) · z₀`. -/
def memcapacitorImplicitDomainStep (k_z ds eta_z dt q0 q1 z0 : F) : F :=
  ((2 * eta_z - dt * memcapacitorDomainStiffness k_z ds q0 q1) /
   (2 * eta_z + dt * memcapacitorDomainStiffness k_z ds q0 q1)) * z0

/-- **Theorem 42.7 (`emergent_thermodynamic_memcapacitor_implicit_step_well_posed`)**:
    Unconditional Solvability & Uniqueness of the Implicit Domain-Wall Relaxation Step:
    For ANY `0 ≤ ds`, `0 ≤ k_z`, `0 < eta_z`, `0 < dt`, and arbitrary `(q0, q1, z0) : F`,
    the implicit denominator `2 * eta_z + dt * K_eff(q0, q1)` is strictly positive,
    `memcapacitorImplicitDomainStep` satisfies the exact relaxation equation, and it is the
    UNIQUE `z1 : F` satisfying `eta_z * (z1 - z0) = -(dt * memcapacitorDomainForce k_z ds q0 q1 z0 z1)`. -/
theorem emergent_thermodynamic_memcapacitor_implicit_step_well_posed
    {ds k_z eta_z dt : F}
    (hds : (0 : F) ≤ ds) (hk_z : (0 : F) ≤ k_z)
    (heta_z : (0 : F) < eta_z) (hdt : (0 : F) < dt)
    (q0 q1 z0 : F) :
    let K_eff := memcapacitorDomainStiffness k_z ds q0 q1
    let z_next := memcapacitorImplicitDomainStep k_z ds eta_z dt q0 q1 z0
    ((0 : F) < 2 * eta_z + dt * K_eff) ∧
    (eta_z * (z_next - z0) = -(dt * memcapacitorDomainForce k_z ds q0 q1 z0 z_next)) ∧
    (∀ z1 : F,
      eta_z * (z1 - z0) = -(dt * memcapacitorDomainForce k_z ds q0 q1 z0 z1) →
      z1 = z_next) := by
  intro K_eff z_next
  have hK_nn : (0 : F) ≤ K_eff := by
    unfold K_eff memcapacitorDomainStiffness
    exact add_nonneg hk_z
      (mul_nonneg hds (m42_div_nonneg (add_nonneg (sq_nonneg q1) (sq_nonneg q0)) two_pos))
  have hD_pos : (0 : F) < 2 * eta_z + dt * K_eff :=
    add_pos_of_pos_of_nonneg (OrderedField.mul_pos two_pos heta_z)
      (mul_nonneg (le_of_lt hdt) hK_nn)
  have hD_ne : 2 * eta_z + dt * K_eff ≠ 0 := ne_of_gt hD_pos
  -- Linear equivalence: relaxation law ↔ (2 * eta_z + dt * K_eff) * z1 = (2 * eta_z - dt * K_eff) * z0
  have h_lin_equiv : ∀ z1 : F,
      (eta_z * (z1 - z0) = -(dt * memcapacitorDomainForce k_z ds q0 q1 z0 z1)) ↔
      ((2 * eta_z + dt * K_eff) * z1 = (2 * eta_z - dt * K_eff) * z0) := by
    intro z1
    unfold memcapacitorDomainForce
    show (eta_z * (z1 - z0) = -(dt * (K_eff * ((z1 + z0) / 2)))) ↔
         ((2 * eta_z + dt * K_eff) * z1 = (2 * eta_z - dt * K_eff) * z0)
    have h_rhs2 : (-(dt * (K_eff * ((z1 + z0) / 2)))) * 2 = -((dt * K_eff) * (z1 + z0)) := by
      rw [neg_mul, ← mul_assoc dt K_eff ((z1 + z0) / 2),
          mul_assoc (dt * K_eff) ((z1 + z0) / 2) 2,
          div_mul_cancel (z1 + z0) two_ne_zero]
    have h_lhs2 : (eta_z * (z1 - z0)) * 2 = (2 * eta_z) * z1 - (2 * eta_z) * z0 := by
      rw [mul_comm (eta_z * (z1 - z0)) 2, ← mul_assoc 2 eta_z (z1 - z0), mul_sub]
    constructor
    · intro h_eq
      have h2 : (eta_z * (z1 - z0)) * 2 = (-(dt * (K_eff * ((z1 + z0) / 2)))) * 2 :=
        congrArg (fun x => x * 2) h_eq
      rw [h_lhs2, h_rhs2, mul_add (dt * K_eff) z1 z0, neg_add] at h2
      have h3 := congrArg (fun x => (x + (2 * eta_z) * z0) + (dt * K_eff) * z1) h2
      dsimp only at h3
      rw [sub_add_cancel ((2 * eta_z) * z1) ((2 * eta_z) * z0),
          ← add_mul (2 * eta_z) (dt * K_eff) z1] at h3
      have h_r :
          (((-((dt * K_eff) * z1) + -((dt * K_eff) * z0)) + (2 * eta_z) * z0) +
            (dt * K_eff) * z1) =
          (2 * eta_z - dt * K_eff) * z0 := by
        rw [add_comm (-((dt * K_eff) * z1)) (-((dt * K_eff) * z0)),
            add_assoc (-((dt * K_eff) * z0)) (-((dt * K_eff) * z1)) ((2 * eta_z) * z0),
            add_comm (-((dt * K_eff) * z1)) ((2 * eta_z) * z0),
            ← add_assoc (-((dt * K_eff) * z0)) ((2 * eta_z) * z0) (-((dt * K_eff) * z1)),
            add_assoc (-((dt * K_eff) * z0) + (2 * eta_z) * z0) (-((dt * K_eff) * z1)) _,
            neg_add_cancel ((dt * K_eff) * z1), add_zero,
            add_comm (-((dt * K_eff) * z0)) ((2 * eta_z) * z0),
            ← sub_eq_add_neg ((2 * eta_z) * z0) ((dt * K_eff) * z0),
            ← sub_mul (2 * eta_z) (dt * K_eff) z0]
      rw [h_r] at h3
      exact h3
    · intro h_lin
      apply eq_of_mul_right_cancel two_ne_zero
      rw [h_lhs2, h_rhs2, mul_add (dt * K_eff) z1 z0, neg_add]
      rw [add_mul (2 * eta_z) (dt * K_eff) z1, sub_mul (2 * eta_z) (dt * K_eff) z0] at h_lin
      have h_sub := congrArg (fun x => (x - (dt * K_eff) * z1) - (2 * eta_z) * z0) h_lin
      dsimp only at h_sub
      rw [add_sub_cancel ((2 * eta_z) * z1) ((dt * K_eff) * z1)] at h_sub
      have h_r2 :
          (((2 * eta_z) * z0 - (dt * K_eff) * z0) - (dt * K_eff) * z1) - (2 * eta_z) * z0 =
            -((dt * K_eff) * z1) + -((dt * K_eff) * z0) := by
        rw [sub_eq_add_neg ((2 * eta_z) * z0) ((dt * K_eff) * z0),
            sub_eq_add_neg _ ((dt * K_eff) * z1),
            sub_eq_add_neg _ ((2 * eta_z) * z0),
            add_assoc ((2 * eta_z) * z0) (-((dt * K_eff) * z0)) (-((dt * K_eff) * z1)),
            add_assoc ((2 * eta_z) * z0) _ (-((2 * eta_z) * z0)),
            add_comm (-((dt * K_eff) * z0) + -((dt * K_eff) * z1)) (-((2 * eta_z) * z0)),
            ← add_assoc ((2 * eta_z) * z0) (-((2 * eta_z) * z0)) _,
            add_neg_cancel, zero_add, add_comm]
      rw [h_r2] at h_sub
      exact h_sub
  have h_znext_sat :
      eta_z * (z_next - z0) = -(dt * memcapacitorDomainForce k_z ds q0 q1 z0 z_next) := by
    apply (h_lin_equiv z_next).mpr
    unfold z_next memcapacitorImplicitDomainStep
    show (2 * eta_z + dt * K_eff) * (((2 * eta_z - dt * K_eff) / (2 * eta_z + dt * K_eff)) * z0) =
         (2 * eta_z - dt * K_eff) * z0
    rw [← mul_assoc (2 * eta_z + dt * K_eff) _ z0, mul_div_cancel_left _ hD_ne]
  have h_uniq : ∀ z1 : F,
      eta_z * (z1 - z0) = -(dt * memcapacitorDomainForce k_z ds q0 q1 z0 z1) →
      z1 = z_next := by
    intro z1 hz1
    have h1 := (h_lin_equiv z1).mp hz1
    have h2 := (h_lin_equiv z_next).mp h_znext_sat
    apply eq_of_mul_right_cancel hD_ne
    rw [mul_comm z1 _, h1, ← h2, mul_comm _ z_next]
  exact ⟨hD_pos, h_znext_sat, h_uniq⟩

/-- **Theorem 42.8 (`emergent_thermodynamic_memcapacitor_closed_cycle_passivity`)**:
    Multi-Step Trajectory Passivity & Closed-Cycle Hysteresis Area Positivity (Zero Perpetual Motion!):
    Along ANY `K`-step trajectory `(q k, z k)` of a thermodynamic memcapacitor (`0 < S_min`,
    `0 ≤ ds`, `0 ≤ k_z`, `0 < eta_z`, `∀ k, 0 < dt k`):
    1. **Exact `K`-Step First-Law Conservation**:
       `(U_memC(q_K, z_K) - U_memC(q_0, z_0)) + ∑_{k < K} (η_z · (z_{k+1} - z_k)²) / dt_k = ∑_{k < K} dt_k · (v_k · i_k)`;
    2. **Unconditional Zero-State Passivity**:
       Starting from `(q 0 = 0, z 0 = 0)`, `0 ≤ ∑_{k < K} dt_k · (v_k · i_k)` for ALL `K` and ALL waveforms;
    3. **Closed-Cycle Hysteresis Area Positivity**:
       Over ANY closed `(q, z)` cycle (`q K = q 0`, `z K = z 0`), net electrical work equals
       cumulative internal domain-wall relaxation heat `≥ 0`, and is **strictly positive (`> 0`)**
       whenever `z (k0.val + 1) ≠ z k0.val` on at least one step `k0 : Fin K`! -/
theorem emergent_thermodynamic_memcapacitor_closed_cycle_passivity
    {K : Nat} {S_min ds k_z eta_z : F}
    (hS_min : (0 : F) < S_min) (hds : (0 : F) ≤ ds)
    (hk_z : (0 : F) ≤ k_z) (heta_z : (0 : F) < eta_z)
    (q z : Nat → F) (dt v_bar i_bar : Fin K → F)
    (hdt     : ∀ k : Fin K, (0 : F) < dt k)
    (h_chg   : ∀ k : Fin K, q (k.val + 1) - q k.val = dt k * i_bar k)
    (h_volt  : ∀ k : Fin K,
      v_bar k = memcapacitorElastance S_min ds (z k.val) (z (k.val + 1)) *
                  ((q (k.val + 1) + q k.val) / 2))
    (h_relax : ∀ k : Fin K,
      eta_z * (z (k.val + 1) - z k.val) =
        -(dt k * memcapacitorDomainForce k_z ds (q k.val) (q (k.val + 1)) (z k.val) (z (k.val + 1)))) :
    let Q_diss := fun k : Fin K => (eta_z * sq (z (k.val + 1) - z k.val)) / dt k
    let dW     := fun k : Fin K => dt k * (v_bar k * i_bar k)
    ((uMemcapacitor S_min ds k_z (q K) (z K) - uMemcapacitor S_min ds k_z (q 0) (z 0)) +
       finSum K Q_diss = finSum K dW) ∧
    (q 0 = 0 → z 0 = 0 → (0 : F) ≤ finSum K dW) ∧
    (q K = q 0 → z K = z 0 →
      finSum K dW = finSum K Q_diss ∧
      (0 : F) ≤ finSum K dW ∧
      (∀ k0 : Fin K, z (k0.val + 1) ≠ z k0.val → (0 : F) < finSum K dW)) := by
  intro Q_diss dW
  have h_step : ∀ k : Fin K,
      ((uMemcapacitor S_min ds k_z (q (k.val + 1)) (z (k.val + 1)) -
        uMemcapacitor S_min ds k_z (q k.val) (z k.val)) + Q_diss k = dW k) ∧
      ((0 : F) ≤ Q_diss k ∧ (z (k.val + 1) ≠ z k.val ↔ (0 : F) < Q_diss k)) := by
    intro k
    have hm := emergent_thermodynamic_memcapacitor_passivity_and_pinched_hysteresis
      hS_min hds hk_z heta_z (hdt k) (h_chg k) (h_volt k) (h_relax k)
    exact ⟨hm.2.2.1, hm.2.2.2⟩
  have h_traj :
      (uMemcapacitor S_min ds k_z (q K) (z K) - uMemcapacitor S_min ds k_z (q 0) (z 0)) +
        finSum K Q_diss = finSum K dW := by
    rw [← m42_finSum_telescope_fwd K (fun n => uMemcapacitor S_min ds k_z (q n) (z n)),
        ← finSum_add]
    exact finSum_congr (fun k => (h_step k).1)
  have hQ_sum_nn : (0 : F) ≤ finSum K Q_diss :=
    finSum_nonneg K Q_diss (fun k => (h_step k).2.1)
  have h_base := (emergent_memcapacitor_free_energy_gradient_and_positivity S_min ds k_z).2
    hS_min hds hk_z
  have h_zero_pass : q 0 = 0 → z 0 = 0 → (0 : F) ≤ finSum K dW := by
    intro hq0 hz0
    rw [← h_traj, hq0, hz0, h_base.1, sub_zero]
    exact add_nonneg (h_base.2.1 (q K) (z K)) hQ_sum_nn
  have h_cycle : q K = q 0 → z K = z 0 →
      finSum K dW = finSum K Q_diss ∧
      (0 : F) ≤ finSum K dW ∧
      (∀ k0 : Fin K, z (k0.val + 1) ≠ z k0.val → (0 : F) < finSum K dW) := by
    intro hqK hzK
    have h_eq : finSum K dW = finSum K Q_diss := by
      rw [← h_traj, hqK, hzK, sub_self, zero_add]
    refine ⟨h_eq, ?_, ?_⟩
    · rw [h_eq]
      exact hQ_sum_nn
    · intro k0 hk0
      rw [h_eq]
      exact finSum_pos_of_pos_at K Q_diss (fun k => (h_step k).2.1) k0
        (((h_step k0).2.2).mp hk0)
  exact ⟨h_traj, h_zero_pass, h_cycle⟩

/-! ### 42.3 Exact Dual Thermodynamically Consistent Meminductor -/

/-- Joint magnetic + domain-wall Helmholtz free energy of a thermodynamically consistent
    magnetostrictive / ferromagnetic-domain meminductor in `(Phi, z_mag)` coordinates:
    `U_memL(Φ, z_mag) = ((Γ_min + dg · z_mag²) · Φ²) / 2 + (k_zm · z_mag²) / 2`. -/
def uMeminductor (Gamma_min dg k_zm Phi z_mag : F) : F :=
  ((Gamma_min + dg * sq z_mag) * sq Phi) / 2 + (k_zm * sq z_mag) / 2

/-- History-dependent effective step inverse inductance (magnetic reluctance)
    `Γ_eff(z₀, z₁) = Γ_min + dg · ((z₁² + z₀²) / 2)`. -/
def meminductorInvInductance (Gamma_min dg z0 z1 : F) : F :=
  Gamma_min + dg * ((sq z1 + sq z0) / 2)

/-- Conjugate thermodynamic magnetic-domain restoring + magnetostrictive force:
    `f_zm(Φ₀, Φ₁, z₀, z₁) = (k_zm + dg · ((Φ₁² + Φ₀²) / 2)) · ((z₁ + z₀) / 2)`. -/
def meminductorDomainForce (k_zm dg Phi0 Phi1 z0 z1 : F) : F :=
  (k_zm + dg * ((sq Phi1 + sq Phi0) / 2)) * ((z1 + z0) / 2)

/-- **Theorem 42.9 (`emergent_thermodynamic_meminductor_passivity_and_pinched_hysteresis`)**:
    Exact Magnetic Dual First- & Second-Law Compliant Meminductor Theorem:
    Given `0 < Gamma_min`, `0 ≤ dg`, `0 ≤ k_zm`, `0 < eta_zm`, `0 < dt`,
    Faraday flux linkage `Phi1 - Phi0 = dt * v_bar`, state-dependent inverse-inductance current law
    `i_bar = (Gamma_min + dg * ((sq z1 + sq z0) / 2)) * ((Phi1 + Phi0) / 2)`, and overdamped
    magnetic-domain relaxation `eta_zm * (z1 - z0) = -(dt * ((k_zm + dg * ((sq Phi1 + sq Phi0) / 2)) * ((z1 + z0) / 2)))`:
    1. **Unconditional Inverse-Inductance Positivity**: `Gamma_min ≤ Γ_eff(z0, z1)` and `0 < Γ_eff(z0, z1)`;
    2. **Pinched `(0, 0)` Flux-Current Hysteresis**: `(Phi1 + Phi0) / 2 = 0 ↔ i_bar = 0` regardless
       of magnetic memory state `(z0, z1)`, with distinct domain states yielding distinct currents
       whenever `0 < dg` and `(Phi1 + Phi0) / 2 ≠ 0`;
    3. **Exact Discrete First-Law Energy Balance**:
       `(uMeminductor Gamma_min dg k_zm Phi1 z1 - uMeminductor Gamma_min dg k_zm Phi0 z0) + (eta_zm * sq (z1 - z0)) / dt = dt * (v_bar * i_bar)`;
    4. **Unconditional Second-Law Magnetic-Domain Dissipation Positivity**:
       `0 ≤ (eta_zm * sq (z1 - z0)) / dt` and `(z1 ≠ z0 ↔ 0 < (eta_zm * sq (z1 - z0)) / dt)`. -/
theorem emergent_thermodynamic_meminductor_passivity_and_pinched_hysteresis
    {Gamma_min dg k_zm eta_zm dt Phi0 Phi1 z0 z1 v_bar i_bar : F}
    (hG_min  : (0 : F) < Gamma_min)
    (hdg     : (0 : F) ≤ dg)
    (hk_zm   : (0 : F) ≤ k_zm)
    (heta_zm : (0 : F) < eta_zm)
    (hdt     : (0 : F) < dt)
    (h_faraday : Phi1 - Phi0 = dt * v_bar)
    (h_curr    : i_bar = meminductorInvInductance Gamma_min dg z0 z1 * ((Phi1 + Phi0) / 2))
    (h_relax   : eta_zm * (z1 - z0) = -(dt * meminductorDomainForce k_zm dg Phi0 Phi1 z0 z1)) :
    (Gamma_min ≤ meminductorInvInductance Gamma_min dg z0 z1 ∧
     (0 : F) < meminductorInvInductance Gamma_min dg z0 z1) ∧
    (((Phi1 + Phi0) / 2 = 0 ↔ i_bar = 0) ∧
     (∀ z0' z1' : F, (0 : F) < dg → (Phi1 + Phi0) / 2 ≠ 0 →
       sq z1 + sq z0 ≠ sq z1' + sq z0' →
       i_bar ≠ meminductorInvInductance Gamma_min dg z0' z1' * ((Phi1 + Phi0) / 2))) ∧
    ((uMeminductor Gamma_min dg k_zm Phi1 z1 - uMeminductor Gamma_min dg k_zm Phi0 z0) +
       (eta_zm * sq (z1 - z0)) / dt = dt * (v_bar * i_bar)) ∧
    ((0 : F) ≤ (eta_zm * sq (z1 - z0)) / dt ∧
     (z1 ≠ z0 ↔ (0 : F) < (eta_zm * sq (z1 - z0)) / dt)) := by
  have h_dual := emergent_thermodynamic_memcapacitor_passivity_and_pinched_hysteresis
    (S_min := Gamma_min) (ds := dg) (k_z := k_zm) (eta_z := eta_zm) (dt := dt)
    (q0 := Phi0) (q1 := Phi1) (z0 := z0) (z1 := z1) (v_bar := i_bar) (i_bar := v_bar)
    hG_min hdg hk_zm heta_zm hdt h_faraday h_curr h_relax
  have h_bal :
      (uMeminductor Gamma_min dg k_zm Phi1 z1 - uMeminductor Gamma_min dg k_zm Phi0 z0) +
        (eta_zm * sq (z1 - z0)) / dt = dt * (v_bar * i_bar) := by
    show (uMemcapacitor Gamma_min dg k_zm Phi1 z1 - uMemcapacitor Gamma_min dg k_zm Phi0 z0) +
           (eta_zm * sq (z1 - z0)) / dt = dt * (v_bar * i_bar)
    rw [mul_comm v_bar i_bar]
    exact h_dual.2.2.1
  exact ⟨h_dual.1, h_dual.2.1, h_bal, h_dual.2.2.2⟩

/-- **Theorem 42.10 (`emergent_thermodynamic_meminductor_closed_cycle_passivity`)**:
    Multi-Step Trajectory Passivity & Closed-Cycle `(Φ, i)` Hysteresis Area Positivity for the
    Thermodynamic Meminductor: over ANY `K`-step trajectory `(Phi k, z_mag k)`, exact discrete
    First-Law conservation holds, zero-state energy input is unconditionally non-negative, and over
    any closed `(Phi, z_mag)` cycle, net electrical work equals cumulative magnetic-domain
    relaxation heat (`> 0` whenever `z_mag (k0.val + 1) ≠ z_mag k0.val`). -/
theorem emergent_thermodynamic_meminductor_closed_cycle_passivity
    {K : Nat} {Gamma_min dg k_zm eta_zm : F}
    (hG_min : (0 : F) < Gamma_min) (hdg : (0 : F) ≤ dg)
    (hk_zm : (0 : F) ≤ k_zm) (heta_zm : (0 : F) < eta_zm)
    (Phi z_mag : Nat → F) (dt v_bar i_bar : Fin K → F)
    (hdt      : ∀ k : Fin K, (0 : F) < dt k)
    (h_far    : ∀ k : Fin K, Phi (k.val + 1) - Phi k.val = dt k * v_bar k)
    (h_curr   : ∀ k : Fin K,
      i_bar k = meminductorInvInductance Gamma_min dg (z_mag k.val) (z_mag (k.val + 1)) *
                  ((Phi (k.val + 1) + Phi k.val) / 2))
    (h_relax  : ∀ k : Fin K,
      eta_zm * (z_mag (k.val + 1) - z_mag k.val) =
        -(dt k * meminductorDomainForce k_zm dg (Phi k.val) (Phi (k.val + 1))
                   (z_mag k.val) (z_mag (k.val + 1)))) :
    let Q_diss := fun k : Fin K => (eta_zm * sq (z_mag (k.val + 1) - z_mag k.val)) / dt k
    let dW     := fun k : Fin K => dt k * (v_bar k * i_bar k)
    ((uMeminductor Gamma_min dg k_zm (Phi K) (z_mag K) -
        uMeminductor Gamma_min dg k_zm (Phi 0) (z_mag 0)) +
       finSum K Q_diss = finSum K dW) ∧
    (Phi 0 = 0 → z_mag 0 = 0 → (0 : F) ≤ finSum K dW) ∧
    (Phi K = Phi 0 → z_mag K = z_mag 0 →
      finSum K dW = finSum K Q_diss ∧
      (0 : F) ≤ finSum K dW ∧
      (∀ k0 : Fin K, z_mag (k0.val + 1) ≠ z_mag k0.val → (0 : F) < finSum K dW)) := by
  intro Q_diss dW
  have h_dual := emergent_thermodynamic_memcapacitor_closed_cycle_passivity
    (K := K) (S_min := Gamma_min) (ds := dg) (k_z := k_zm) (eta_z := eta_zm)
    hG_min hdg hk_zm heta_zm Phi z_mag dt i_bar v_bar hdt h_far h_curr h_relax
  dsimp only at h_dual
  have h_w_eq : finSum K (fun k => dt k * (i_bar k * v_bar k)) = finSum K dW :=
    finSum_congr (fun k => by unfold dW; rw [mul_comm (i_bar k) (v_bar k)])
  rw [h_w_eq] at h_dual
  exact h_dual

/-! ### 42.4 Chua-Di Ventra Complete Four-Quadrant Periodic Table & Electromagnetic Involution Symmetry -/

/-- Chua's four fundamental circuit observables `(v, i, q, Phi)` at a two-terminal branch. -/
structure ChuaPortVariables (F : Type u) where
  v   : F
  i   : F
  q   : F
  Phi : F

/-- Electromagnetic duality involution `(v ↔ i, q ↔ Phi)` on Chua's four fundamental observables. -/
def chuaDualPort (p : ChuaPortVariables F) : ChuaPortVariables F :=
  { v := p.i, i := p.v, q := p.Phi, Phi := p.q }

/-- Quadrant I (Ohmic Resistor): `v_bar = R · i_bar`. -/
def IsChuaResistorStep (R v_bar i_bar : F) : Prop :=
  v_bar = R * i_bar

/-- Quadrant I Dual (Conductance): `i_bar = G · v_bar`. -/
def IsChuaConductanceStep (G v_bar i_bar : F) : Prop :=
  i_bar = G * v_bar

/-- Quadrant II (Capacitor with capacitance `C`):
    charge continuity `q₁ - q₀ = dt · i_bar` and midpoint constitutive law `C · v_bar = (q₁ + q₀) / 2`. -/
def IsChuaCapacitorStep (C dt q0 q1 v_bar i_bar : F) : Prop :=
  q1 - q0 = dt * i_bar ∧ C * v_bar = (q1 + q0) / 2

/-- Quadrant II Dual (Inductor with inductance `L`):
    Faraday linkage `Φ₁ - Φ₀ = dt · v_bar` and midpoint constitutive law `L · i_bar = (Φ₁ + Φ₀) / 2`. -/
def IsChuaInductorStep (L dt Phi0 Phi1 v_bar i_bar : F) : Prop :=
  Phi1 - Phi0 = dt * v_bar ∧ L * i_bar = (Phi1 + Phi0) / 2

/-- Quadrant III (Chua 1971 Charge-Controlled Memristor):
    `q₁ - q₀ = dt · i_bar`, `Φ_M(q₁) - Φ_M(q₀) = dt · v_bar`, and secant law
    `M_sec(q₀, q₁) · (q₁ - q₀) = Φ_M(q₁) - Φ_M(q₀)`. -/
def IsChuaChargeMemristorStep (Phi_M : F → F) (M_sec : F → F → F)
    (dt q0 q1 v_bar i_bar : F) : Prop :=
  q1 - q0 = dt * i_bar ∧
  Phi_M q1 - Phi_M q0 = dt * v_bar ∧
  M_sec q0 q1 * (q1 - q0) = Phi_M q1 - Phi_M q0

/-- Quadrant III Dual (Chua 1971 Flux-Controlled Memductor):
    `Φ₁ - Φ₀ = dt · v_bar`, `Q_W(Φ₁) - Q_W(Φ₀) = dt · i_bar`, and secant law
    `W_sec(Φ₀, Φ₁) · (Φ₁ - Φ₀) = Q_W(Φ₁) - Q_W(Φ₀)`. -/
def IsChuaFluxMemductorStep (Q_W : F → F) (W_sec : F → F → F)
    (dt Phi0 Phi1 v_bar i_bar : F) : Prop :=
  Phi1 - Phi0 = dt * v_bar ∧
  Q_W Phi1 - Q_W Phi0 = dt * i_bar ∧
  W_sec Phi0 Phi1 * (Phi1 - Phi0) = Q_W Phi1 - Q_W Phi0

/-- Quadrant IV (Di Ventra-Pershin-Chua Thermodynamic Memcapacitor):
    charge continuity, history-dependent elastance voltage law, and internal domain relaxation. -/
def IsChuaThermoMemcapacitorStep
    (S_min ds k_z eta_z dt q0 q1 z0 z1 v_bar i_bar : F) : Prop :=
  q1 - q0 = dt * i_bar ∧
  v_bar = memcapacitorElastance S_min ds z0 z1 * ((q1 + q0) / 2) ∧
  eta_z * (z1 - z0) = -(dt * memcapacitorDomainForce k_z ds q0 q1 z0 z1)

/-- Quadrant IV Dual (Di Ventra-Pershin-Chua Thermodynamic Meminductor):
    Faraday flux linkage, history-dependent inverse-inductance current law, and magnetic-domain relaxation. -/
def IsChuaThermoMeminductorStep
    (Gamma_min dg k_zm eta_zm dt Phi0 Phi1 z0 z1 v_bar i_bar : F) : Prop :=
  Phi1 - Phi0 = dt * v_bar ∧
  i_bar = meminductorInvInductance Gamma_min dg z0 z1 * ((Phi1 + Phi0) / 2) ∧
  eta_zm * (z1 - z0) = -(dt * meminductorDomainForce k_zm dg Phi0 Phi1 z0 z1)

/-- **Theorem 42.11 (`emergent_chua_four_element_duality_symmetry`)**:
    **Chua-Di Ventra Complete Four-Quadrant Periodic Table Involution & Duality Master Theorem**:
    Under the electromagnetic duality involution `(v ↔ i, q ↔ Phi, C ↔ L, R ↔ G, M ↔ W, S_memC ↔ Γ_memL)`:
    1. **Exact Port Involution & Power Invariance**:
       `chuaDualPort (chuaDualPort p) = p` and `(chuaDualPort p).v * (chuaDualPort p).i = p.v * p.i`;
    2. **Kinematic Charge-Continuity ↔ Faraday-Induction Duality**:
       `(p1.q - p0.q = dt * p_bar.i ∧ p1.Phi - p0.Phi = dt * p_bar.v) ↔ ((chuaDualPort p1).Phi - (chuaDualPort p0).Phi = dt * (chuaDualPort p_bar).v ∧ (chuaDualPort p1).q - (chuaDualPort p0).q = dt * (chuaDualPort p_bar).i)`;
    3. **Quadrant I Duality (Resistor ↔ Conductance)**:
       `IsChuaResistorStep R v i ↔ IsChuaConductanceStep R i v`, and under `R * G = 1` (`R ≠ 0`),
       `IsChuaResistorStep R v i ↔ IsChuaConductanceStep G v i` with identical Joule power `R * i² = G * v²`;
    4. **Quadrant II Duality (Capacitor ↔ Inductor)**:
       `IsChuaCapacitorStep C dt q0 q1 v i ↔ IsChuaInductorStep C dt q0 q1 i v`, with exact midpoint
       energy laws `0 < C → sq q1 / (2 * C) - sq q0 / (2 * C) = dt * (v * i)` and
       `0 < L → sq Phi1 / (2 * L) - sq Phi0 / (2 * L) = dt * (v * i)`;
    5. **Quadrant III Duality (Charge-Controlled Memristor ↔ Flux-Controlled Memductor)**:
       `IsChuaChargeMemristorStep Phi_M M_sec dt q0 q1 v i ↔ IsChuaFluxMemductorStep Phi_M M_sec dt q0 q1 i v`,
       and `0 < dt → IsChuaFluxMemductorStep Q_W W_sec dt Phi0 Phi1 v i → (i = W_sec Phi0 Phi1 * v ∧ (v = 0 → i = 0))`;
    6. **Quadrant IV Duality (Thermodynamic Memcapacitor ↔ Thermodynamic Meminductor)**:
       `IsChuaThermoMemcapacitorStep S_min ds k_z eta_z dt q0 q1 z0 z1 v i ↔ IsChuaThermoMeminductorStep S_min ds k_z eta_z dt q0 q1 z0 z1 i v`
       and `uMemcapacitor S_min ds k_z q z = uMeminductor S_min ds k_z q z`. -/
theorem emergent_chua_four_element_duality_symmetry :
    (∀ p : ChuaPortVariables F,
      chuaDualPort (chuaDualPort p) = p ∧
      (chuaDualPort p).v * (chuaDualPort p).i = p.v * p.i) ∧
    (∀ (p0 p1 p_bar : ChuaPortVariables F) (dt : F),
      (p1.q - p0.q = dt * p_bar.i ∧ p1.Phi - p0.Phi = dt * p_bar.v) ↔
      ((chuaDualPort p1).Phi - (chuaDualPort p0).Phi = dt * (chuaDualPort p_bar).v ∧
       (chuaDualPort p1).q - (chuaDualPort p0).q = dt * (chuaDualPort p_bar).i)) ∧
    ((∀ R v i : F, IsChuaResistorStep R v i ↔ IsChuaConductanceStep R i v) ∧
     (∀ R G v i : F, R * G = 1 →
       (IsChuaResistorStep R v i ↔ IsChuaConductanceStep G v i) ∧
       (IsChuaResistorStep R v i → R * sq i = G * sq v))) ∧
    ((∀ C dt q0 q1 v i : F,
        IsChuaCapacitorStep C dt q0 q1 v i ↔ IsChuaInductorStep C dt q0 q1 i v) ∧
     (∀ C dt q0 q1 v i : F, (0 : F) < C → IsChuaCapacitorStep C dt q0 q1 v i →
        sq q1 / (2 * C) - sq q0 / (2 * C) = dt * (v * i)) ∧
     (∀ L dt Phi0 Phi1 v i : F, (0 : F) < L → IsChuaInductorStep L dt Phi0 Phi1 v i →
        sq Phi1 / (2 * L) - sq Phi0 / (2 * L) = dt * (v * i))) ∧
    ((∀ (Phi_M : F → F) (M_sec : F → F → F) (dt q0 q1 v i : F),
        IsChuaChargeMemristorStep Phi_M M_sec dt q0 q1 v i ↔
        IsChuaFluxMemductorStep Phi_M M_sec dt q0 q1 i v) ∧
     (∀ (Q_W : F → F) (W_sec : F → F → F) (dt Phi0 Phi1 v i : F),
        (0 : F) < dt → IsChuaFluxMemductorStep Q_W W_sec dt Phi0 Phi1 v i →
        i = W_sec Phi0 Phi1 * v ∧ (v = 0 → i = 0))) ∧
    ((∀ S_min ds k_z eta_z dt q0 q1 z0 z1 v i : F,
        IsChuaThermoMemcapacitorStep S_min ds k_z eta_z dt q0 q1 z0 z1 v i ↔
        IsChuaThermoMeminductorStep S_min ds k_z eta_z dt q0 q1 z0 z1 i v) ∧
     (∀ S_min ds k_z q z : F,
        uMemcapacitor S_min ds k_z q z = uMeminductor S_min ds k_z q z)) := by
  have h1 : ∀ p : ChuaPortVariables F,
      chuaDualPort (chuaDualPort p) = p ∧
      (chuaDualPort p).v * (chuaDualPort p).i = p.v * p.i := by
    intro p
    cases p with
    | mk v i q Phi =>
      exact ⟨rfl, mul_comm i v⟩
  have h2 : ∀ (p0 p1 p_bar : ChuaPortVariables F) (dt : F),
      (p1.q - p0.q = dt * p_bar.i ∧ p1.Phi - p0.Phi = dt * p_bar.v) ↔
      ((chuaDualPort p1).Phi - (chuaDualPort p0).Phi = dt * (chuaDualPort p_bar).v ∧
       (chuaDualPort p1).q - (chuaDualPort p0).q = dt * (chuaDualPort p_bar).i) := by
    intro _ _ _ _
    exact Iff.rfl
  have h3_swap : ∀ R v i : F, IsChuaResistorStep R v i ↔ IsChuaConductanceStep R i v :=
    fun _ _ _ => Iff.rfl
  have h3_inv : ∀ R G v i : F, R * G = 1 →
      (IsChuaResistorStep R v i ↔ IsChuaConductanceStep G v i) ∧
      (IsChuaResistorStep R v i → R * sq i = G * sq v) := by
    intro R G v i hRG
    unfold IsChuaResistorStep IsChuaConductanceStep
    refine ⟨?_, ?_⟩
    · constructor
      · intro hv
        calc i
          _ = 1 * i := (one_mul i).symm
          _ = (G * R) * i := by rw [mul_comm G R, hRG]
          _ = G * (R * i) := mul_assoc G R i
          _ = G * v := by rw [← hv]
      · intro hi
        calc v
          _ = 1 * v := (one_mul v).symm
          _ = (R * G) * v := by rw [hRG]
          _ = R * (G * v) := mul_assoc R G v
          _ = R * i := by rw [← hi]
    · intro hv
      unfold sq
      rw [hv, mul_mul_mul_comm R i R i, ← mul_assoc G (R * R) (i * i)]
      have hGR : G * (R * R) = R := by
        rw [← mul_assoc G R R, mul_comm G R, hRG, one_mul]
      rw [hGR]
  have h4_swap : ∀ C dt q0 q1 v i : F,
      IsChuaCapacitorStep C dt q0 q1 v i ↔ IsChuaInductorStep C dt q0 q1 i v :=
    fun _ _ _ _ _ _ => Iff.rfl
  have h4_cap : ∀ C dt q0 q1 v i : F, (0 : F) < C → IsChuaCapacitorStep C dt q0 q1 v i →
      sq q1 / (2 * C) - sq q0 / (2 * C) = dt * (v * i) := by
    intro C dt q0 q1 v i hC hcap
    have h2C_ne : 2 * C ≠ 0 := mul_ne_zero two_ne_zero (ne_of_gt hC)
    apply eq_of_mul_right_cancel h2C_ne
    rw [sub_mul, div_mul_cancel _ h2C_ne, div_mul_cancel _ h2C_ne, ← m42_sum_mul_diff q1 q0]
    have hq_sum : q1 + q0 = 2 * (C * v) := by
      calc q1 + q0
        _ = 2 * ((q1 + q0) / 2) := (mul_div_cancel_left (q1 + q0) two_ne_zero).symm
        _ = 2 * (C * v) := by rw [← hcap.2]
    rw [hq_sum, hcap.1]
    calc (2 * (C * v)) * (dt * i)
      _ = ((2 * C) * v) * (dt * i) := by rw [← mul_assoc 2 C v]
      _ = ((2 * C) * dt) * (v * i) := mul_mul_mul_comm (2 * C) v dt i
      _ = (dt * (v * i)) * (2 * C) := by
          rw [mul_comm (2 * C) dt, mul_assoc dt (2 * C) (v * i),
              mul_comm (2 * C) (v * i), ← mul_assoc dt (v * i) (2 * C)]
  have h4_ind : ∀ L dt Phi0 Phi1 v i : F, (0 : F) < L → IsChuaInductorStep L dt Phi0 Phi1 v i →
      sq Phi1 / (2 * L) - sq Phi0 / (2 * L) = dt * (v * i) := by
    intro L dt Phi0 Phi1 v i hL hind
    rw [mul_comm v i]
    exact h4_cap L dt Phi0 Phi1 i v hL hind
  have h5_swap : ∀ (Phi_M : F → F) (M_sec : F → F → F) (dt q0 q1 v i : F),
      IsChuaChargeMemristorStep Phi_M M_sec dt q0 q1 v i ↔
      IsChuaFluxMemductorStep Phi_M M_sec dt q0 q1 i v :=
    fun _ _ _ _ _ _ _ => Iff.rfl
  have h5_memd : ∀ (Q_W : F → F) (W_sec : F → F → F) (dt Phi0 Phi1 v i : F),
      (0 : F) < dt → IsChuaFluxMemductorStep Q_W W_sec dt Phi0 Phi1 v i →
      i = W_sec Phi0 Phi1 * v ∧ (v = 0 → i = 0) := by
    intro Q_W W_sec dt Phi0 Phi1 v i hdt hmd
    have hdt_ne : dt ≠ 0 := ne_of_gt hdt
    have hi_eq : i = W_sec Phi0 Phi1 * v := by
      apply eq_of_mul_right_cancel hdt_ne
      calc i * dt
        _ = dt * i := mul_comm i dt
        _ = Q_W Phi1 - Q_W Phi0 := hmd.2.1.symm
        _ = W_sec Phi0 Phi1 * (Phi1 - Phi0) := hmd.2.2.symm
        _ = W_sec Phi0 Phi1 * (dt * v) := by rw [hmd.1]
        _ = (W_sec Phi0 Phi1 * v) * dt := by
            rw [mul_comm dt v, ← mul_assoc (W_sec Phi0 Phi1) v dt]
    refine ⟨hi_eq, ?_⟩
    intro hv0
    rw [hi_eq, hv0, mul_zero]
  have h6_swap : ∀ S_min ds k_z eta_z dt q0 q1 z0 z1 v i : F,
      IsChuaThermoMemcapacitorStep S_min ds k_z eta_z dt q0 q1 z0 z1 v i ↔
      IsChuaThermoMeminductorStep S_min ds k_z eta_z dt q0 q1 z0 z1 i v :=
    fun _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl
  have h6_u : ∀ S_min ds k_z q z : F,
      uMemcapacitor S_min ds k_z q z = uMeminductor S_min ds k_z q z :=
    fun _ _ _ _ _ => rfl
  exact ⟨h1, h2, ⟨h3_swap, h3_inv⟩, ⟨h4_swap, h4_cap, h4_ind⟩,
    ⟨h5_swap, h5_memd⟩, ⟨h6_swap, h6_u⟩⟩

/-- **Theorem 42.12 (`emergent_chua_periodic_table_unified_network_conservation`)**:
    **Whole-Graph Chua-Di Ventra Six-Element Network First- & Second-Law Conservation Theorem**:
    On ANY directed graph `G : CircuitGraph V E` where each edge `e : Fin E` houses a parallel
    Chua-Di Ventra composite branch (Ohmic Resistor + Capacitor + Inductor + Charge-Controlled
    Memristor + Thermodynamic Memcapacitor + Thermodynamic Meminductor + External Source `i_src e`)
    under KCL `∀ w, divergence G i_net w = 0` and conservative nodal drop `∀ e, v e = coboundary G phi e`:
    1. **Exact Whole-Network First-Law Balance**:
       `(U_total_1 - U_total_0) + Q_total_diss = finSum E (fun e => dt * (v e * i_src e))`;
    2. **Unconditional Whole-Network Second-Law Non-Negative Dissipation**: `0 ≤ Q_total_diss`;
    3. **Unforced Passive Decay**: if `∀ e, i_src e = 0`, then `U_total_1 ≤ U_total_0`! -/
theorem emergent_chua_periodic_table_unified_network_conservation
    {V E : Nat} (G : CircuitGraph V E)
    (phi : Fin V → F)
    (v i_net i_R i_C i_L i_M i_memC i_memL i_src : Fin E → F)
    (R C L M_bar S_min ds_C k_zC eta_zC Gamma_min dg_L k_zL eta_zL : Fin E → F)
    (Phi_M : Fin E → F → F) (M_sec : Fin E → F → F → F)
    (qC0 qC1 PhiL0 PhiL1 qM0 qM1 qMC0 qMC1 zC0 zC1 PhiML0 PhiML1 zL0 zL1 : Fin E → F)
    (dt : F)
    (hdt   : (0 : F) < dt)
    (h_kcl : ∀ w : Fin V, divergence G i_net w = 0)
    (h_pot : ∀ e : Fin E, v e = coboundary G phi e)
    (h_br  : ∀ e : Fin E,
      i_net e = (((((i_R e + i_C e) + i_L e) + i_M e) + i_memC e) + i_memL e) - i_src e)
    (hR    : ∀ e : Fin E, (0 : F) ≤ R e ∧ IsChuaResistorStep (R e) (v e) (i_R e))
    (hC    : ∀ e : Fin E, (0 : F) < C e ∧ IsChuaCapacitorStep (C e) dt (qC0 e) (qC1 e) (v e) (i_C e))
    (hL    : ∀ e : Fin E, (0 : F) < L e ∧ IsChuaInductorStep (L e) dt (PhiL0 e) (PhiL1 e) (v e) (i_L e))
    (hM    : ∀ e : Fin E,
      (0 : F) ≤ M_bar e ∧ M_bar e = M_sec e (qM0 e) (qM1 e) ∧
      IsChuaChargeMemristorStep (Phi_M e) (M_sec e) dt (qM0 e) (qM1 e) (v e) (i_M e))
    (hMC   : ∀ e : Fin E,
      (0 : F) < S_min e ∧ (0 : F) ≤ ds_C e ∧ (0 : F) ≤ k_zC e ∧ (0 : F) < eta_zC e ∧
      IsChuaThermoMemcapacitorStep (S_min e) (ds_C e) (k_zC e) (eta_zC e) dt
        (qMC0 e) (qMC1 e) (zC0 e) (zC1 e) (v e) (i_memC e))
    (hML   : ∀ e : Fin E,
      (0 : F) < Gamma_min e ∧ (0 : F) ≤ dg_L e ∧ (0 : F) ≤ k_zL e ∧ (0 : F) < eta_zL e ∧
      IsChuaThermoMeminductorStep (Gamma_min e) (dg_L e) (k_zL e) (eta_zL e) dt
        (PhiML0 e) (PhiML1 e) (zL0 e) (zL1 e) (v e) (i_memL e)) :
    let uEdge0 := fun e : Fin E =>
      ((sq (qC0 e) / (2 * C e) + sq (PhiL0 e) / (2 * L e)) +
        uMemcapacitor (S_min e) (ds_C e) (k_zC e) (qMC0 e) (zC0 e)) +
      uMeminductor (Gamma_min e) (dg_L e) (k_zL e) (PhiML0 e) (zL0 e)
    let uEdge1 := fun e : Fin E =>
      ((sq (qC1 e) / (2 * C e) + sq (PhiL1 e) / (2 * L e)) +
        uMemcapacitor (S_min e) (ds_C e) (k_zC e) (qMC1 e) (zC1 e)) +
      uMeminductor (Gamma_min e) (dg_L e) (k_zL e) (PhiML1 e) (zL1 e)
    let qDissEdge := fun e : Fin E =>
      ((dt * (R e * sq (i_R e)) + dt * (M_bar e * sq (i_M e))) +
        (eta_zC e * sq (zC1 e - zC0 e)) / dt) +
      (eta_zL e * sq (zL1 e - zL0 e)) / dt
    let U_total_0 := finSum E uEdge0
    let U_total_1 := finSum E uEdge1
    let Q_total_diss := finSum E qDissEdge
    let W_src := finSum E (fun e => dt * (v e * i_src e))
    ((U_total_1 - U_total_0) + Q_total_diss = W_src) ∧
    ((0 : F) ≤ Q_total_diss) ∧
    ((∀ e : Fin E, i_src e = 0) → U_total_1 ≤ U_total_0) := by
  intro uEdge0 uEdge1 qDissEdge U_total_0 U_total_1 Q_total_diss W_src
  have h_dual := emergent_chua_four_element_duality_symmetry (F := F)
  have h_edge_bal : ∀ e : Fin E,
      (uEdge1 e - uEdge0 e) + qDissEdge e =
        dt * (v e * (((((i_R e + i_C e) + i_L e) + i_M e) + i_memC e) + i_memL e)) := by
    intro e
    have hwR : dt * (R e * sq (i_R e)) = dt * (v e * i_R e) := by
      unfold sq
      rw [(hR e).2, mul_assoc (R e) (i_R e) (i_R e)]
    have hwC : sq (qC1 e) / (2 * C e) - sq (qC0 e) / (2 * C e) = dt * (v e * i_C e) :=
      h_dual.2.2.2.1.2.1 (C e) dt (qC0 e) (qC1 e) (v e) (i_C e) (hC e).1 (hC e).2
    have hwL : sq (PhiL1 e) / (2 * L e) - sq (PhiL0 e) / (2 * L e) = dt * (v e * i_L e) :=
      h_dual.2.2.2.1.2.2 (L e) dt (PhiL0 e) (PhiL1 e) (v e) (i_L e) (hL e).1 (hL e).2
    have hwM : dt * (M_bar e * sq (i_M e)) = dt * (v e * i_M e) := by
      have hm_md : IsChuaFluxMemductorStep (Phi_M e) (M_sec e) dt (qM0 e) (qM1 e) (i_M e) (v e) :=
        (hM e).2.2
      have hv_ohm := (h_dual.2.2.2.2.1.2 (Phi_M e) (M_sec e) dt (qM0 e) (qM1 e) (i_M e) (v e)
        hdt hm_md).1
      unfold sq
      rw [(hM e).2.1, hv_ohm, mul_assoc]
    have hwMC :
        (uMemcapacitor (S_min e) (ds_C e) (k_zC e) (qMC1 e) (zC1 e) -
         uMemcapacitor (S_min e) (ds_C e) (k_zC e) (qMC0 e) (zC0 e)) +
        (eta_zC e * sq (zC1 e - zC0 e)) / dt = dt * (v e * i_memC e) :=
      (emergent_thermodynamic_memcapacitor_passivity_and_pinched_hysteresis
        (hMC e).1 (hMC e).2.1 (hMC e).2.2.1 (hMC e).2.2.2.1 hdt
        (hMC e).2.2.2.2.1 (hMC e).2.2.2.2.2.1 (hMC e).2.2.2.2.2.2).2.2.1
    have hwML :
        (uMeminductor (Gamma_min e) (dg_L e) (k_zL e) (PhiML1 e) (zL1 e) -
         uMeminductor (Gamma_min e) (dg_L e) (k_zL e) (PhiML0 e) (zL0 e)) +
        (eta_zL e * sq (zL1 e - zL0 e)) / dt = dt * (v e * i_memL e) :=
      (emergent_thermodynamic_meminductor_passivity_and_pinched_hysteresis
        (hML e).1 (hML e).2.1 (hML e).2.2.1 (hML e).2.2.2.1 hdt
        (hML e).2.2.2.2.1 (hML e).2.2.2.2.2.1 (hML e).2.2.2.2.2.2).2.2.1
    unfold uEdge1 uEdge0 qDissEdge
    let dUC := sq (qC1 e) / (2 * C e) - sq (qC0 e) / (2 * C e)
    let dUL := sq (PhiL1 e) / (2 * L e) - sq (PhiL0 e) / (2 * L e)
    let dUMC := uMemcapacitor (S_min e) (ds_C e) (k_zC e) (qMC1 e) (zC1 e) -
                uMemcapacitor (S_min e) (ds_C e) (k_zC e) (qMC0 e) (zC0 e)
    let dUML := uMeminductor (Gamma_min e) (dg_L e) (k_zL e) (PhiML1 e) (zL1 e) -
                uMeminductor (Gamma_min e) (dg_L e) (k_zL e) (PhiML0 e) (zL0 e)
    let qR := dt * (R e * sq (i_R e))
    let qM := dt * (M_bar e * sq (i_M e))
    let qMC := (eta_zC e * sq (zC1 e - zC0 e)) / dt
    let qML := (eta_zL e * sq (zL1 e - zL0 e)) / dt
    have h_u_diff :
        (((sq (qC1 e) / (2 * C e) + sq (PhiL1 e) / (2 * L e)) +
           uMemcapacitor (S_min e) (ds_C e) (k_zC e) (qMC1 e) (zC1 e)) +
          uMeminductor (Gamma_min e) (dg_L e) (k_zL e) (PhiML1 e) (zL1 e)) -
        (((sq (qC0 e) / (2 * C e) + sq (PhiL0 e) / (2 * L e)) +
           uMemcapacitor (S_min e) (ds_C e) (k_zC e) (qMC0 e) (zC0 e)) +
          uMeminductor (Gamma_min e) (dg_L e) (k_zL e) (PhiML0 e) (zL0 e)) =
        ((dUC + dUL) + dUMC) + dUML := by
      rw [← sub_add_sub_comm _ _ (uMeminductor (Gamma_min e) (dg_L e) (k_zL e) (PhiML1 e) (zL1 e)) _,
          ← sub_add_sub_comm _ _ (uMemcapacitor (S_min e) (ds_C e) (k_zC e) (qMC1 e) (zC1 e)) _,
          ← sub_add_sub_comm (sq (qC1 e) / (2 * C e)) _ (sq (PhiL1 e) / (2 * L e)) _]
    rw [h_u_diff]
    calc (((dUC + dUL) + dUMC) + dUML) + (((qR + qM) + qMC) + qML)
      _ = (((dUC + dUL) + (qR + qM)) + (dUMC + qMC)) + (dUML + qML) := by
          rw [add_add_add_comm ((dUC + dUL) + dUMC) dUML ((qR + qM) + qMC) qML,
              add_add_add_comm (dUC + dUL) dUMC (qR + qM) qMC]
      _ = ((((qR + dUC) + dUL) + qM) + (dUMC + qMC)) + (dUML + qML) := by
          have h4 : (dUC + dUL) + (qR + qM) = ((qR + dUC) + dUL) + qM := by
            rw [← add_assoc (dUC + dUL) qR qM,
                add_comm (dUC + dUL) qR,
                ← add_assoc qR dUC dUL]
          rw [h4]
      _ = ((((dt * (v e * i_R e) + dt * (v e * i_C e)) + dt * (v e * i_L e)) +
             dt * (v e * i_M e)) + dt * (v e * i_memC e)) + dt * (v e * i_memL e) := by
          unfold qR dUC dUL qM dUMC qMC dUML qML
          rw [hwR, hwC, hwL, hwM, hwMC, hwML]
      _ = dt * (v e * (((((i_R e + i_C e) + i_L e) + i_M e) + i_memC e) + i_memL e)) := by
          rw [← mul_add dt (v e * i_R e) (v e * i_C e), ← mul_add (v e) (i_R e) (i_C e),
              ← mul_add dt _ (v e * i_L e), ← mul_add (v e) _ (i_L e),
              ← mul_add dt _ (v e * i_M e), ← mul_add (v e) _ (i_M e),
              ← mul_add dt _ (v e * i_memC e), ← mul_add (v e) _ (i_memC e),
              ← mul_add dt _ (v e * i_memL e), ← mul_add (v e) _ (i_memL e)]
  -- Apply Tellegen / Discrete Green-Gauss orthogonality on G
  have h_tellegen : dot v i_net = 0 := by
    have hv_eq : dot v i_net = dot (coboundary G phi) i_net :=
      finSum_congr (fun e => by rw [h_pot e])
    rw [hv_eq, discrete_green_gauss G phi i_net]
    exact dot_zero_right phi (divergence G i_net) h_kcl
  have h_net_sum :
      finSum E (fun e =>
        dt * (v e * (((((i_R e + i_C e) + i_L e) + i_M e) + i_memC e) + i_memL e))) = W_src := by
    have h_diff_zero :
        finSum E (fun e =>
          dt * (v e * (((((i_R e + i_C e) + i_L e) + i_M e) + i_memC e) + i_memL e)) -
          dt * (v e * i_src e)) = 0 := by
      calc finSum E (fun e =>
            dt * (v e * (((((i_R e + i_C e) + i_L e) + i_M e) + i_memC e) + i_memL e)) -
            dt * (v e * i_src e))
        _ = finSum E (fun e => dt * (v e * i_net e)) := by
            apply finSum_congr
            intro e
            rw [← mul_sub dt, ← mul_sub (v e), ← h_br e]
        _ = dt * dot v i_net := (mul_finSum E dt (fun e => v e * i_net e)).symm
        _ = 0 := by rw [h_tellegen, mul_zero]
    rw [finSum_sub] at h_diff_zero
    exact sub_eq_zero_iff.mp h_diff_zero
  have h_global_first_law : (U_total_1 - U_total_0) + Q_total_diss = W_src := by
    unfold U_total_1 U_total_0 Q_total_diss
    rw [← finSum_sub, ← finSum_add]
    calc finSum E (fun e => (uEdge1 e - uEdge0 e) + qDissEdge e)
      _ = finSum E (fun e =>
            dt * (v e * (((((i_R e + i_C e) + i_L e) + i_M e) + i_memC e) + i_memL e))) :=
          finSum_congr h_edge_bal
      _ = W_src := h_net_sum
  have h_diss_nn : (0 : F) ≤ Q_total_diss := by
    apply finSum_nonneg
    intro e
    unfold qDissEdge
    have h_dt_nn : (0 : F) ≤ dt := le_of_lt hdt
    have h_qR_nn : (0 : F) ≤ dt * (R e * sq (i_R e)) :=
      mul_nonneg h_dt_nn (mul_nonneg (hR e).1 (sq_nonneg _))
    have h_qM_nn : (0 : F) ≤ dt * (M_bar e * sq (i_M e)) :=
      mul_nonneg h_dt_nn (mul_nonneg (hM e).1 (sq_nonneg _))
    have h_qMC_nn : (0 : F) ≤ (eta_zC e * sq (zC1 e - zC0 e)) / dt :=
      m42_div_nonneg (mul_nonneg (le_of_lt (hMC e).2.2.2.1) (sq_nonneg _)) hdt
    have h_qML_nn : (0 : F) ≤ (eta_zL e * sq (zL1 e - zL0 e)) / dt :=
      m42_div_nonneg (mul_nonneg (le_of_lt (hML e).2.2.2.1) (sq_nonneg _)) hdt
    exact add_nonneg (add_nonneg (add_nonneg h_qR_nn h_qM_nn) h_qMC_nn) h_qML_nn
  have h_decay : (∀ e : Fin E, i_src e = 0) → U_total_1 ≤ U_total_0 := by
    intro h_no_src
    have hW0 : W_src = 0 := by
      unfold W_src
      calc finSum E (fun e => dt * (v e * i_src e))
        _ = finSum E (fun _ => (0 : F)) :=
            finSum_congr (fun e => by rw [h_no_src e, mul_zero, mul_zero])
        _ = 0 := finSum_zero E
    have h_bal0 : (U_total_1 - U_total_0) + Q_total_diss = 0 := h_global_first_law.trans hW0
    apply hyst_sub_nonneg_iff.mp
    have h_drop : U_total_0 - U_total_1 = Q_total_diss := by
      have hn := eq_neg_of_add_eq_zero (add_comm (U_total_1 - U_total_0) Q_total_diss ▸ h_bal0)
      rw [← neg_sub U_total_1 U_total_0, hn, neg_neg]
    rw [h_drop]
    exact h_diss_nn
  exact ⟨h_global_first_law, h_diss_nn, h_decay⟩

end MemcapacitorMeminductorPeriodicTableModule
