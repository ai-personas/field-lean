/-! ## Module 89: Shattering "Magnet-Free Static Conductors Without an External Power Supply Cannot Bootstrap Microvolt Stray Charge Into High-Voltage DC Power" via Parametric Variable-Elastance Pumps & Bennet's Exponential Electrostatic Doubler (`Init`-Only, Zero `Classical.choice`) -/

section ParametricVariableCapacitanceElectrostaticBennetDoublerHarvesterModule

variable {F : Type u} [OrderedField F]

/-! ### 89.1 Constructive Ordered-Field Fraction, Power, & Summation Calculus (`m89_`) -/
/-- Additive doubling identity `2 * x = x + x` over any `OrderedField F`. -/
private theorem m89_two_mul (x : F) : (2 : F) * x = x + x := by
  calc (2 : F) * x
    _ = ((1 : F) + 1) * x := rfl
    _ = (1 : F) * x + (1 : F) * x := add_mul 1 1 x
    _ = x + x := by rw [one_mul]
/-- Exact field numeral identity `2 * 2 = 4`. -/
private theorem m89_two_mul_two : (2 : F) * 2 = 4 := by
  rw [m89_two_mul 2]; rfl
/-- Associative numeral bridge `3 + 1 = 4` over arbitrary `OrderedField F`. -/
private theorem m89_three_add_one : (3 : F) + 1 = 4 :=
  add_assoc ((1 : F) + 1) 1 1
/-- Common-denominator fraction addition `a / c + b / c = (a + b) / c`. -/
private theorem m89_div_add_div_same (a b c : F) : a / c + b / c = (a + b) / c := by
  rw [div_eq_mul_inv a c, div_eq_mul_inv b c, div_eq_mul_inv (a + b) c, ← add_mul]
/-- Common-denominator fraction subtraction `a / c - b / c = (a - b) / c`. -/
private theorem m89_div_sub_div_same (a b c : F) : a / c - b / c = (a - b) / c := by
  rw [div_eq_mul_inv a c, div_eq_mul_inv b c, div_eq_mul_inv (a - b) c, ← sub_mul]
/-- Associativity of multiplication with division `a * (b / c) = (a * b) / c`. -/
private theorem m89_mul_div_assoc (a b c : F) : a * (b / c) = (a * b) / c := by
  rw [div_eq_mul_inv b c, div_eq_mul_inv (a * b) c, mul_assoc]
/-- Cross-multiplication equivalence `a / b = c / d ↔ a * d = c * b` for `b ≠ 0, d ≠ 0`. -/
private theorem m89_div_eq_div_iff {a b c d : F} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b = c / d ↔ a * d = c * b := by
  have hbd : b * d ≠ 0 := mul_ne_zero hb hd
  have h_lhs : (a / b) * (b * d) = a * d := by rw [← mul_assoc (a / b) b d, div_mul_cancel a hb]
  have h_rhs : (c / d) * (b * d) = c * b := by
    rw [mul_comm b d, ← mul_assoc (c / d) d b, div_mul_cancel c hd]
  constructor
  · intro h; rw [← h_lhs, h, h_rhs]
  · intro h; apply eq_of_mul_right_cancel hbd; rw [h_lhs, h_rhs, h]
/-- Cross-multiplication strict inequality `a / b < c / d ↔ a * d < c * b` for `b > 0, d > 0`. -/
private theorem m89_div_lt_div_iff_of_pos {a b c d : F} (hb : (0 : F) < b) (hd : (0 : F) < d) :
    a / b < c / d ↔ a * d < c * b := by
  have hb_ne : b ≠ 0 := ne_of_gt hb
  have hd_ne : d ≠ 0 := ne_of_gt hd
  have hbd_pos : (0 : F) < b * d := OrderedField.mul_pos hb hd
  have h_lhs : (a / b) * (b * d) = a * d := by rw [← mul_assoc (a / b) b d, div_mul_cancel a hb_ne]
  have h_rhs : (c / d) * (b * d) = c * b := by
    rw [mul_comm b d, ← mul_assoc (c / d) d b, div_mul_cancel c hd_ne]
  constructor
  · intro h
    have hm := mul_lt_mul_of_pos_right h hbd_pos
    rw [h_lhs, h_rhs] at hm; exact hm
  · intro h
    rw [← h_lhs, ← h_rhs] at h
    have hbd_ne : b * d ≠ 0 := ne_of_gt hbd_pos
    have hm := mul_lt_mul_of_pos_right h (inv_pos hbd_pos)
    rw [mul_assoc (a / b) (b * d) (inv (b * d)), mul_inv_cancel hbd_ne, mul_one,
        mul_assoc (c / d) (b * d) (inv (b * d)), mul_inv_cancel hbd_ne, mul_one] at hm
    exact hm
/-- Reciprocal difference identity `1 / a - 1 / b = (b - a) / (a * b)` for `a ≠ 0, b ≠ 0`. -/
theorem m89_inv_sub_inv {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    (1 : F) / a - (1 : F) / b = (b - a) / (a * b) := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  apply eq_of_mul_right_cancel hab
  rw [div_mul_cancel _ hab, sub_mul, ← mul_assoc ((1 : F) / a) a b, div_mul_cancel 1 ha, one_mul,
      mul_comm a b, ← mul_assoc ((1 : F) / b) b a, div_mul_cancel 1 hb, one_mul]
/-- Strict reciprocal order reversal `0 < a < b → 1 / b < 1 / a`. -/
theorem m89_inv_lt_inv_of_pos {a b : F} (ha : (0 : F) < a) (hab : a < b) :
    (1 : F) / b < (1 : F) / a := by
  apply (m89_div_lt_div_iff_of_pos (OrderedField.lt_trans ha hab) ha).mpr
  rw [one_mul, one_mul]; exact hab
/-- Upper division bound `a / b < c ↔ a < c * b` for `b > 0`. -/
private theorem m89_div_lt_iff_of_pos {a b c : F} (hb : (0 : F) < b) :
    a / b < c ↔ a < c * b := by
  have hb_ne : b ≠ 0 := ne_of_gt hb
  constructor
  · intro h
    have hm := mul_lt_mul_of_pos_right h hb
    rw [div_mul_cancel a hb_ne] at hm; exact hm
  · intro h
    have hm := mul_lt_mul_of_pos_right h (inv_pos hb)
    rw [← div_eq_mul_inv a b, mul_assoc c b (inv b), mul_inv_cancel hb_ne, mul_one] at hm
    exact hm
/-- Lower division bound `a < b / c ↔ a * c < b` for `c > 0`. -/
private theorem m89_lt_div_iff_of_pos {a b c : F} (hc : (0 : F) < c) :
    a < b / c ↔ a * c < b := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  constructor
  · intro h
    have hm := mul_lt_mul_of_pos_right h hc
    rw [div_mul_cancel b hc_ne] at hm; exact hm
  · intro h
    have hm := mul_lt_mul_of_pos_right h (inv_pos hc)
    rw [← div_eq_mul_inv b c, mul_assoc a c (inv c), mul_inv_cancel hc_ne, mul_one] at hm
    exact hm
/-- Unity ratio amplification criterion `1 < a / b ↔ b < a` for `b > 0`. -/
theorem m89_one_lt_div_iff_of_pos {a b : F} (hb : (0 : F) < b) :
    (1 : F) < a / b ↔ b < a := by
  constructor
  · intro h; have hm := (m89_lt_div_iff_of_pos hb).mp h; rw [one_mul] at hm; exact hm
  · intro h; apply (m89_lt_div_iff_of_pos hb).mpr; rw [one_mul]; exact h
/-- Sub-unity ratio attenuation criterion `a / b < 1 ↔ a < b` for `b > 0`. -/
theorem m89_div_lt_one_iff_of_pos {a b : F} (hb : (0 : F) < b) :
    a / b < (1 : F) ↔ a < b := by
  constructor
  · intro h; have hm := (m89_div_lt_iff_of_pos hb).mp h; rw [one_mul] at hm; exact hm
  · intro h; apply (m89_div_lt_iff_of_pos hb).mpr; rw [one_mul]; exact h
/-- Parity invariance of squaring `sq (-x) = sq x`. -/
private theorem m89_sq_neg (x : F) : sq (-x) = sq x := by
  unfold sq; exact neg_mul_neg x x
/-- Difference of squares factorization `(a - b) * (a + b) = sq a - sq b`. -/
private theorem m89_diff_of_squares (a b : F) : (a - b) * (a + b) = sq a - sq b := by
  unfold sq
  calc (a - b) * (a + b)
    _ = (a - b) * a + (a - b) * b := mul_add (a - b) a b
    _ = (a * a - a * b) + (a * b - b * b) := by rw [sub_mul, sub_mul, mul_comm b a]
    _ = a * a - b * b := sub_add_sub_cancel (a * a) (a * b) (b * b)
/-- Strict monotonicity of `sq` on positive field elements: `0 < a → a < b → sq a < sq b`. -/
private theorem m89_sq_lt_sq_of_pos {a b : F} (ha : (0 : F) < a) (hab : a < b) :
    sq a < sq b := by
  have hdiff : (0 : F) < (b - a) * (b + a) :=
    OrderedField.mul_pos (sub_pos_of_lt hab) (add_pos (OrderedField.lt_trans ha hab) ha)
  rw [m89_diff_of_squares] at hdiff; exact lt_of_sub_pos hdiff
/-- Canonical embedding of `Nat` into any `OrderedField F`. -/
def m89_natCast : Nat → F
  | 0 => 0
  | n + 1 => m89_natCast n + 1
/-- Every embedded natural number is non-negative (`0 ≤ m89_natCast n`). -/
theorem m89_natCast_nonneg : ∀ (n : Nat), (0 : F) ≤ m89_natCast n
  | 0 => le_refl 0
  | n + 1 => add_nonneg (m89_natCast_nonneg n) (le_of_lt OrderedField.zero_lt_one)
/-- Every strictly positive natural number embeds strictly positively (`0 < n → 0 < m89_natCast n`). -/
theorem m89_natCast_pos_of_pos : ∀ {n : Nat}, 0 < n → (0 : F) < m89_natCast n
  | 0, h => False.elim (by cases h)
  | n + 1, _ => add_pos_of_nonneg_of_pos (m89_natCast_nonneg n) OrderedField.zero_lt_one
/-- Finite sum of an `N`-element constant comb-finger array equals `m89_natCast N * c`. -/
theorem m89_finSum_const : ∀ (N : Nat) (c : F),
    finSum N (fun _ => c) = m89_natCast N * c
  | 0, c => (zero_mul c).symm
  | n + 1, c => by
    show finSum n (fun _ => c) + c = (m89_natCast n + 1) * c
    rw [m89_finSum_const n c, add_mul, one_mul]
/-- Recursive natural-number exponentiation `r^k` over `OrderedField F`. -/
def m89_pow (r : F) : Nat → F
  | 0 => 1
  | k + 1 => r * m89_pow r k
/-- Strict positivity of powers `0 < r → 0 < r^k`. -/
theorem m89_pow_pos {r : F} (hr : (0 : F) < r) : ∀ (k : Nat), (0 : F) < m89_pow r k
  | 0 => OrderedField.zero_lt_one
  | k + 1 => OrderedField.mul_pos hr (m89_pow_pos hr k)
/-- Strict step growth `r^k < r^(k+1)` whenever `1 < r`. -/
theorem m89_pow_strict_step {r : F} (hr : (1 : F) < r) (k : Nat) :
    m89_pow r k < m89_pow r (k + 1) := by
  have hr_pos : (0 : F) < r := OrderedField.lt_trans OrderedField.zero_lt_one hr
  have hm := mul_lt_mul_of_pos_right hr (m89_pow_pos hr_pos k)
  rw [one_mul] at hm; exact hm
/-- Law of exponents `r^(m + n) = r^m * r^n`. -/
theorem m89_pow_add (r : F) : ∀ (m n : Nat),
    m89_pow r (m + n) = m89_pow r m * m89_pow r n
  | m, 0 => (mul_one (m89_pow r m)).symm
  | m, n + 1 => by
    show r * m89_pow r (m + n) = m89_pow r m * (r * m89_pow r n)
    rw [m89_pow_add r m n, ← mul_assoc (m89_pow r m) r (m89_pow r n),
        mul_comm (m89_pow r m) r, mul_assoc]

/-- **Constructive Bernoulli Exponential Dominance Bound**:
    For any `0 ≤ delta` and `k : Nat`, `1 + k * delta ≤ (1 + delta)^k` over ANY `OrderedField F`. -/
theorem m89_bernoulli_growth_lower_bound {delta : F} (hd : (0 : F) ≤ delta) :
    ∀ (k : Nat), (1 : F) + m89_natCast k * delta ≤ m89_pow (1 + delta) k
  | 0 => by show (1 : F) + 0 * delta ≤ 1; rw [zero_mul, add_zero]; exact le_refl 1
  | k + 1 => by
    show (1 : F) + (m89_natCast k + 1) * delta ≤ (1 + delta) * m89_pow (1 + delta) k
    have ih := m89_bernoulli_growth_lower_bound hd k
    have h1d_pos : (0 : F) < 1 + delta := add_pos_of_pos_of_nonneg OrderedField.zero_lt_one hd
    have h_step1 : (1 + delta) * (1 + m89_natCast k * delta) ≤
        (1 + delta) * m89_pow (1 + delta) k := by
      apply hyst_sub_nonneg_iff.mp; rw [← mul_sub]
      exact mul_nonneg (le_of_lt h1d_pos) (hyst_sub_nonneg_iff.mpr ih)
    have h_expand :
        (1 + delta) * (1 + m89_natCast k * delta) =
          (1 + (m89_natCast k + 1) * delta) + m89_natCast k * sq delta := by
      unfold sq
      calc (1 + delta) * (1 + m89_natCast k * delta)
        _ = (1 + delta) * 1 + (1 + delta) * (m89_natCast k * delta) :=
            mul_add (1 + delta) 1 (m89_natCast k * delta)
        _ = (1 + delta) + (m89_natCast k * delta + delta * (m89_natCast k * delta)) := by
            rw [mul_one, add_mul 1 delta (m89_natCast k * delta), one_mul]
        _ = ((1 + delta) + m89_natCast k * delta) + m89_natCast k * (delta * delta) := by
            rw [← add_assoc (1 + delta) (m89_natCast k * delta) _,
                mul_comm delta (m89_natCast k * delta), mul_assoc (m89_natCast k) delta delta]
        _ = (1 + (m89_natCast k + 1) * delta) + m89_natCast k * (delta * delta) := by
            rw [add_assoc 1 delta (m89_natCast k * delta),
                add_comm delta (m89_natCast k * delta), add_mul (m89_natCast k) 1 delta, one_mul]
    have h_step0 :
        (1 : F) + (m89_natCast k + 1) * delta ≤ (1 + delta) * (1 + m89_natCast k * delta) := by
      apply hyst_sub_nonneg_iff.mp
      rw [h_expand, add_comm (1 + (m89_natCast k + 1) * delta) _, add_sub_cancel]
      exact mul_nonneg (m89_natCast_nonneg k) (sq_nonneg delta)
    exact hyst_le_trans h_step0 h_step1

/-! ### 89.2 First-Principles Electrostatic Variable-Elastance & Parallel-Plate Primitives -/
/-- Inverse capacitance (elastance) `S = 1 / C`. -/
def m89_elastance (C : F) : F := (1 : F) / C
/-- Terminal potential difference `v = q / C` across capacitance `C` carrying charge `q`. -/
def m89_cap_voltage (C q : F) : F := q / C
/-- Electrostatic energy `(S * q^2) / 2` parameterized by elastance `S` and charge `q`. -/
def m89_stored_energy_elastance (S q : F) : F := (S * sq q) / 2
/-- Electrostatic energy `q^2 / (2 * C)` parameterized by capacitance `C` and charge `q`. -/
def m89_stored_energy_cap (C q : F) : F := sq q / (2 * C)
/-- Parallel-plate capacitance `C(g) = eps_A / g` for permittivity-area product `eps_A = ε A` and gap `g`. -/
def m89_parallel_plate_cap (eps_A g : F) : F := eps_A / g
/-- Attractive Coulomb plate force `F_e = Q^2 / (2 * eps_A)` at trapped plate charge `Q`
    (spatially invariant with respect to gap `g` by Gauss's Law `E_gap = Q / (ε A)`!). -/
def m89_coulomb_plate_force (eps_A Q : F) : F := sq Q / (2 * eps_A)
/-- Variable MEMS/vibration capacitor specification `0 < C_min < C_max`. -/
structure m89_VariableCapacitorSpec (F : Type u) [OrderedField F] where
  C_min      : F
  C_max      : F
  hC_min_pos : (0 : F) < C_min
  hC_swing   : C_min < C_max
/-- Equivalence of all three electrostatic stored-energy representations:
    `(S * q^2) / 2 = q^2 / (2 * C)` and, at `q = C * V`, `q^2 / (2 * C) = (C * V^2) / 2 = ((C * V) * V) / 2`. -/
theorem m89_stored_energy_cap_forms {C q V : F} (hC : C ≠ 0) :
    m89_stored_energy_elastance (m89_elastance C) q = m89_stored_energy_cap C q ∧
    m89_stored_energy_cap C (C * V) = (C * sq V) / 2 ∧
    m89_stored_energy_cap C (C * V) = ((C * V) * V) / 2 := by
  unfold m89_stored_energy_elastance m89_elastance m89_stored_energy_cap
  have h2C : 2 * C ≠ 0 := mul_ne_zero two_ne_zero hC
  have h1 : (((1 : F) / C) * sq q) / 2 = sq q / (2 * C) := by
    apply (m89_div_eq_div_iff two_ne_zero h2C).mpr
    calc (((1 : F) / C) * sq q) * (2 * C)
      _ = (((1 : F) / C) * C) * (sq q * 2) := by
          rw [mul_comm 2 C, mul_mul_mul_comm ((1 : F) / C) (sq q) C 2]
      _ = sq q * 2 := by rw [div_mul_cancel 1 hC, one_mul]
  have h2 : sq (C * V) / (2 * C) = (C * sq V) / 2 := by
    apply (m89_div_eq_div_iff h2C two_ne_zero).mpr
    unfold sq
    calc ((C * V) * (C * V)) * 2
      _ = (C * C) * ((V * V) * 2) := by
          rw [mul_mul_mul_comm C V C V, mul_assoc (C * C) (V * V) 2]
      _ = (C * (V * V)) * (2 * C) := by
          rw [← mul_mul_mul_comm C (V * V) C 2, mul_comm C 2]
  have h3 : (C * sq V) / 2 = ((C * V) * V) / 2 := by unfold sq; rw [mul_assoc C V V]
  exact ⟨h1, h2, h2.trans h3⟩

/-- **Multi-Step Time-Invariant Fixed-Elastance Work Telescoping**:
    Along ANY `K`-step discrete charge trajectory `q : Nat → F` on a fixed elastance `S_0`,
    cumulative midpoint port electrical work `∑_{k < K} S_0 * (q_{k+1} - q_k) * ((q_{k+1} + q_k)/2)`
    equals `(S_0 * q_K^2)/2 - (S_0 * q_0^2)/2` identically. -/
theorem m89_fixed_elastance_trajectory_work_telescope (S_0 : F) (q : Nat → F) (K : Nat) :
    cumTrajectorySum (fun k => S_0 * (q (k + 1) - q k) * ((q (k + 1) + q k) / 2)) K =
      m89_stored_energy_elastance S_0 (q K) - m89_stored_energy_elastance S_0 (q 0) := by
  have h_step : ∀ k : Nat,
      (m89_stored_energy_elastance S_0 (q (k + 1)) - m89_stored_energy_elastance S_0 (q k)) + 0 =
        S_0 * (q (k + 1) - q k) * ((q (k + 1) + q k) / 2) := by
    intro k; rw [add_zero]; unfold m89_stored_energy_elastance
    exact midpoint_quadratic_diff S_0 (q (k + 1)) (q k)
  have h_traj := simulator_trajectory_conservation K
    (fun k => m89_stored_energy_elastance S_0 (q k)) (fun _ => (0 : F))
    (fun k => S_0 * (q (k + 1) - q k) * ((q (k + 1) + q k) / 2)) h_step
  have h_zero_sum : ∀ m : Nat, cumTrajectorySum (fun _ => (0 : F)) m = 0 := by
    intro m; induction m with
    | zero => rfl
    | succ n ih => show cumTrajectorySum (fun _ => (0 : F)) n + 0 = 0; rw [ih, add_zero]
  rw [h_zero_sum K, add_zero] at h_traj
  exact h_traj.symm

/-- **Theorem 89.1 (Time-Invariant Fixed-Capacitor Zero Closed-Cycle Work No-Go)**:
    For ANY time-invariant fixed capacitance `C_0 > 0` (fixed elastance `S_0 = 1 / C_0 > 0`):
    1. Cycling charge between any equal endpoints (`q_final = q_init`) changes stored electrostatic
       energy by identically `0`: `(S_0 * sq q_final) / 2 - (S_0 * sq q_init) / 2 = 0`,
    2. Along ANY `K`-step discrete periodic closed trajectory (`q K = q 0`), cumulative electrical
       port work over the full cycle vanishes identically (`0`),
    3. Across ANY `N`-capacitor passive network with time-invariant branch elastances `S_net : Fin N → F`
       undergoing any periodic closed cycle (`∀ b, q_net K b = q_net 0 b`), net cyclic electrical
       energy generated is identically `0` — static fixed conductors can NEVER generate net cyclic DC power! -/
theorem invented_m89_time_invariant_fixed_capacitor_zero_closed_cycle_work_nogo
    {C_0 q_init q_final : F} (hC0 : (0 : F) < C_0) (h_closed : q_final = q_init)
    (K N : Nat) (q : Nat → F) (hq_per : q K = q 0)
    (S_net : Fin N → F) (q_net : Nat → Fin N → F)
    (hnet_per : ∀ b : Fin N, q_net K b = q_net 0 b) :
    let S_0 := m89_elastance C_0
    (0 : F) < S_0 ∧
    ((S_0 * sq q_final) / 2 - (S_0 * sq q_init) / 2 = 0) ∧
    (cumTrajectorySum (fun k => S_0 * (q (k + 1) - q k) * ((q (k + 1) + q k) / 2)) K = 0) ∧
    (finSum N (fun b =>
      cumTrajectorySum
        (fun k => S_net b * (q_net (k + 1) b - q_net k b) * ((q_net (k + 1) b + q_net k b) / 2)) K) = 0) := by
  dsimp only
  have hS0_pos : (0 : F) < m89_elastance C_0 := div_pos OrderedField.zero_lt_one hC0
  have h_endpoint : (m89_elastance C_0 * sq q_final) / 2 - (m89_elastance C_0 * sq q_init) / 2 = 0 := by
    rw [h_closed, sub_self]
  have h_single_loop :
      cumTrajectorySum (fun k => m89_elastance C_0 * (q (k + 1) - q k) * ((q (k + 1) + q k) / 2)) K = 0 := by
    rw [m89_fixed_elastance_trajectory_work_telescope, hq_per, sub_self]
  have h_network_loop :
      finSum N (fun b =>
        cumTrajectorySum
          (fun k => S_net b * (q_net (k + 1) b - q_net k b) * ((q_net (k + 1) b + q_net k b) / 2)) K) = 0 := by
    calc finSum N (fun b =>
          cumTrajectorySum
            (fun k => S_net b * (q_net (k + 1) b - q_net k b) * ((q_net (k + 1) b + q_net k b) / 2)) K)
      _ = finSum N (fun _ => (0 : F)) := by
          apply finSum_congr; intro b
          have hb := m89_fixed_elastance_trajectory_work_telescope (S_net b) (fun k => q_net k b) K
          rw [hb, hnet_per b, sub_self]
      _ = 0 := finSum_zero N
  exact ⟨hS0_pos, h_endpoint, h_single_loop, h_network_loop⟩

/-- **First-Principles Parallel-Plate Coulomb Force-Displacement Work Identity**:
    Pulling parallel plates (`C(g) = eps_A / g`) apart from `g_min` to `g_max` at constant trapped
    charge `Q` performs mechanical work `W_mech_pull = F_coulomb * (g_max - g_min)` against
    attractive electrostatic force `F_coulomb = Q^2 / (2 * eps_A)` equal identically to
    `(Q^2 / 2) * (1 / C_min - 1 / C_max)`. -/
theorem m89_parallel_plate_constant_charge_work_identity
    {eps_A g_min g_max : F} (Q : F)
    (heps : eps_A ≠ 0) (hg_min : g_min ≠ 0) (hg_max : g_max ≠ 0) :
    let C_max := m89_parallel_plate_cap eps_A g_min
    let C_min := m89_parallel_plate_cap eps_A g_max
    m89_coulomb_plate_force eps_A Q * (g_max - g_min) =
      (sq Q / 2) * ((1 : F) / C_min - (1 : F) / C_max) := by
  dsimp only
  unfold m89_coulomb_plate_force m89_parallel_plate_cap
  have hCmax_ne : eps_A / g_min ≠ 0 :=
    fun h0 => heps (by rw [← div_mul_cancel eps_A hg_min, h0, zero_mul])
  have hCmin_ne : eps_A / g_max ≠ 0 :=
    fun h0 => heps (by rw [← div_mul_cancel eps_A hg_max, h0, zero_mul])
  have h_rec_min : (1 : F) / (eps_A / g_max) = g_max / eps_A := by
    apply (m89_div_eq_div_iff hCmin_ne heps).mpr
    rw [one_mul, mul_comm g_max (eps_A / g_max), div_mul_cancel eps_A hg_max]
  have h_rec_max : (1 : F) / (eps_A / g_min) = g_min / eps_A := by
    apply (m89_div_eq_div_iff hCmax_ne heps).mpr
    rw [one_mul, mul_comm g_min (eps_A / g_min), div_mul_cancel eps_A hg_min]
  rw [h_rec_min, h_rec_max, m89_div_sub_div_same]
  have h2eps : 2 * eps_A ≠ 0 := mul_ne_zero two_ne_zero heps
  apply eq_of_mul_right_cancel h2eps
  calc (sq Q / (2 * eps_A) * (g_max - g_min)) * (2 * eps_A)
    _ = ((sq Q / (2 * eps_A)) * (2 * eps_A)) * (g_max - g_min) := by
        rw [mul_assoc, mul_comm (g_max - g_min) (2 * eps_A), ← mul_assoc]
    _ = sq Q * (g_max - g_min) := by rw [div_mul_cancel _ h2eps]
    _ = ((sq Q / 2) * 2) * (((g_max - g_min) / eps_A) * eps_A) := by
        rw [div_mul_cancel _ two_ne_zero, div_mul_cancel _ heps]
    _ = ((sq Q / 2) * ((g_max - g_min) / eps_A)) * (2 * eps_A) :=
        mul_mul_mul_comm (sq Q / 2) 2 ((g_max - g_min) / eps_A) eps_A

/-- **Theorem 89.2 (Parametric Plate Separation Constant-Charge Energy Creation & Electromechanical First Law)**:
    Pulling apart a variable MEMS/vibration capacitor at constant trapped charge `Q > 0` from
    maximum capacitance `C_max = eps_A / g_min > 0` to minimum capacitance `0 < C_min = eps_A / g_max < C_max`
    (`S_min = 1 / C_max < S_max = 1 / C_min`):
    1. Multiplies terminal voltage by `V_sep = (C_max / C_min) * V_0` with strict amplification `V_0 < V_sep`,
    2. Creates strictly positive new electrical stored energy
       `ΔE_elec = m89_stored_energy_elastance S_max Q - m89_stored_energy_elastance S_min Q`
       `= (sq Q / 2) * (1 / C_min - 1 / C_max) > 0`,
    3. Satisfies exact First-Law electromechanical conservation `W_mech_pull = ΔE_elec`
       (`W_mech_pull = F_coulomb * (g_max - g_min)`, 100% supplied by mechanical work against Coulomb attraction)! -/
theorem invented_m89_parametric_plate_separation_constant_charge_energy_creation
    {eps_A g_min g_max Q : F}
    (heps : (0 : F) < eps_A) (hg_min : (0 : F) < g_min)
    (hg_sep : g_min < g_max) (hQ : (0 : F) < Q) :
    let C_max := m89_parallel_plate_cap eps_A g_min; let C_min := m89_parallel_plate_cap eps_A g_max
    let S_min := m89_elastance C_max; let S_max := m89_elastance C_min
    let V_0 := m89_cap_voltage C_max Q; let V_sep := m89_cap_voltage C_min Q
    let dE_elec := m89_stored_energy_elastance S_max Q - m89_stored_energy_elastance S_min Q
    let W_mech_pull := m89_coulomb_plate_force eps_A Q * (g_max - g_min)
    ((0 : F) < C_min ∧ C_min < C_max ∧ S_min < S_max) ∧
    (V_sep = (C_max / C_min) * V_0 ∧ V_0 < V_sep) ∧
    (dE_elec = (sq Q / 2) * ((1 : F) / C_min - (1 : F) / C_max) ∧ (0 : F) < dE_elec) ∧
    (W_mech_pull = dE_elec) := by
  dsimp only
  let C_max := m89_parallel_plate_cap eps_A g_min
  let C_min := m89_parallel_plate_cap eps_A g_max
  have hg_max : (0 : F) < g_max := OrderedField.lt_trans hg_min hg_sep
  have hCmin_pos : (0 : F) < C_min := div_pos heps hg_max
  have hCmax_pos : (0 : F) < C_max := div_pos heps hg_min
  have hCmin_lt_Cmax : C_min < C_max :=
    (m89_div_lt_div_iff_of_pos hg_max hg_min).mpr (mul_lt_mul_of_pos_left hg_sep heps)
  have hSmin_lt_Smax : m89_elastance C_max < m89_elastance C_min :=
    m89_inv_lt_inv_of_pos hCmin_pos hCmin_lt_Cmax
  have hCmin_ne : C_min ≠ 0 := ne_of_gt hCmin_pos
  have hCmax_ne : C_max ≠ 0 := ne_of_gt hCmax_pos
  have hV_mult : m89_cap_voltage C_min Q = (C_max / C_min) * m89_cap_voltage C_max Q := by
    unfold m89_cap_voltage
    apply eq_of_mul_right_cancel hCmin_ne
    rw [div_mul_cancel Q hCmin_ne, mul_comm (C_max / C_min) _,
        mul_assoc (Q / C_max) _ C_min, div_mul_cancel _ hCmin_ne, div_mul_cancel Q hCmax_ne]
  have hV_amp : m89_cap_voltage C_max Q < m89_cap_voltage C_min Q := by
    rw [hV_mult]
    have hm := mul_lt_mul_of_pos_right ((m89_one_lt_div_iff_of_pos hCmin_pos).mpr hCmin_lt_Cmax)
      (div_pos hQ hCmax_pos)
    rw [one_mul] at hm; exact hm
  have hdE_form :
      m89_stored_energy_elastance (m89_elastance C_min) Q -
        m89_stored_energy_elastance (m89_elastance C_max) Q =
      (sq Q / 2) * ((1 : F) / C_min - (1 : F) / C_max) := by
    unfold m89_stored_energy_elastance m89_elastance
    rw [m89_div_sub_div_same, ← sub_mul]
    apply eq_of_mul_right_cancel two_ne_zero
    rw [div_mul_cancel _ two_ne_zero, mul_comm (sq Q / 2) _,
        mul_assoc _ (sq Q / 2) 2, div_mul_cancel _ two_ne_zero]
  have hdE_pos :
      (0 : F) < m89_stored_energy_elastance (m89_elastance C_min) Q -
                  m89_stored_energy_elastance (m89_elastance C_max) Q := by
    rw [hdE_form]
    exact OrderedField.mul_pos (div_pos (sq_pos_of_ne_zero (ne_of_gt hQ)) two_pos)
      (sub_pos_of_lt hSmin_lt_Smax)
  have h_first_law :
      m89_coulomb_plate_force eps_A Q * (g_max - g_min) =
        m89_stored_energy_elastance (m89_elastance C_min) Q -
          m89_stored_energy_elastance (m89_elastance C_max) Q := by
    rw [hdE_form]
    exact m89_parallel_plate_constant_charge_work_identity Q
      (ne_of_gt heps) (ne_of_gt hg_min) (ne_of_gt hg_max)
  exact ⟨⟨hCmin_pos, hCmin_lt_Cmax, hSmin_lt_Smax⟩,
         ⟨hV_mult, hV_amp⟩, ⟨hdE_form, hdE_pos⟩, h_first_law⟩

/-! ### 89.3 Four-Stroke Rectangular `Q-V` Cycle & Completion-of-Square Optimal HV Bus Ratio -/
/-- Net electrical energy generated per 4-stroke rectangular `(Q, V)` electrostatic generator cycle:
    `W_net = (C_max * V_low - C_min * V_high) * (V_high - V_low)`. -/
def m89_qv_rect_cycle_energy (C_max C_min V_low V_high : F) : F := (C_max * V_low - C_min * V_high) * (V_high - V_low)
/-- Optimal high-voltage DC bus potential maximizing 4-stroke rectangular `Q-V` cycle output:
    `V_high_opt = ((C_max + C_min) / (2 * C_min)) * V_low`. -/
def m89_optimal_hv_bus (C_max C_min V_low : F) : F := ((C_max + C_min) / (2 * C_min)) * V_low
/-- Maximum achievable net electrical energy per 4-stroke rectangular `Q-V` cycle:
    `W_net_max = (sq (C_max - C_min) / (4 * C_min)) * sq V_low`. -/
def m89_max_qv_cycle_energy (C_max C_min V_low : F) : F := (sq (C_max - C_min) / (4 * C_min)) * sq V_low
/-- Complete 4-stroke synchronous/diode-commutated electrostatic generator cycle parameters. -/
structure m89_FourStrokeCycleSpec (F : Type u) [OrderedField F] extends
    m89_VariableCapacitorSpec F where
  V_low       : F
  V_high      : F
  hV_low_pos  : (0 : F) < V_low
  hV_step_up  : V_low < V_high
  hV_active   : V_high < (C_max / C_min) * V_low

/-- **Theorem 89.3 (Four-Stroke Constant-Charge Rectangular `Q-V` Cycle Net Positive Power & Exact 4-Stroke First Law)**:
    In the complete 4-stroke synchronous/diode-commutated electrostatic generator cycle
    (`0 < C_min < C_max`, `0 < V_low < V_high < (C_max / C_min) * V_low`) with peak charge
    `Q_max = C_max * V_low`, residual charge `Q_min = C_min * V_high`, and commutation capacitances
    `C_a = Q_max / V_high` (`Stroke 2 → 3`) and `C_b = Q_min / V_low` (`Stroke 4 → 1`):
    1. Both commutation capacitances lie strictly inside the mechanical stroke (`C_min < C_a < C_max`
       and `C_min < C_b < C_max`), and net pumped charge `ΔQ = Q_max - Q_min > 0` is strictly positive,
    2. Across all 4 strokes (`1: C_b → C_max` recharge at `V_low`; `2: C_max → C_a` open-circuit voltage boost
       `V_low → V_high`; `3: C_a → C_min` HV discharge into `V_high`; `4: C_min → C_b` open-circuit return
       `V_high → V_low`), cyclic capacitor energy change vanishes (`ΔE_cap_cycle = 0`),
    3. Net electrical energy delivered to the DC buses `E_out_high - E_in_low` equals
       `W_net_cycle = (C_max * V_low - C_min * V_high) * (V_high - V_low) > 0`, matching total
       4-stroke mechanical vibration work `W_mech_1 + W_mech_2 + W_mech_3 + W_mech_4 = W_net_cycle`! -/
theorem invented_m89_four_stroke_constant_charge_rectangular_qv_cycle_net_power
    (S : m89_FourStrokeCycleSpec F) :
    let Q_max := S.C_max * S.V_low; let Q_min := S.C_min * S.V_high
    let C_a := Q_max / S.V_high; let C_b := Q_min / S.V_low
    let E_1 := (Q_max * S.V_low) / 2; let E_2 := (Q_max * S.V_high) / 2
    let E_3 := (Q_min * S.V_high) / 2; let E_4 := (Q_min * S.V_low) / 2
    let E_in_low := S.V_low * (Q_max - Q_min); let E_out_high := S.V_high * (Q_max - Q_min)
    let W_mech_1 := -((S.V_low * (Q_max - Q_min)) / 2); let W_mech_2 := (Q_max * (S.V_high - S.V_low)) / 2
    let W_mech_3 := (S.V_high * (Q_max - Q_min)) / 2; let W_mech_4 := (Q_min * (S.V_low - S.V_high)) / 2
    let W_net_cycle := m89_qv_rect_cycle_energy S.C_max S.C_min S.V_low S.V_high
    (S.C_min < C_a ∧ C_a < S.C_max ∧ S.C_min < C_b ∧ C_b < S.C_max) ∧
    ((E_1 - E_4) + (E_2 - E_1) + (E_3 - E_2) + (E_4 - E_3) = 0) ∧
    (E_out_high - E_in_low = W_net_cycle ∧ (0 : F) < W_net_cycle) ∧
    (W_mech_1 + W_mech_2 + W_mech_3 + W_mech_4 = W_net_cycle) := by
  dsimp only
  unfold m89_qv_rect_cycle_energy
  have hVhigh_pos : (0 : F) < S.V_high := OrderedField.lt_trans S.hV_low_pos S.hV_step_up
  have hQmin_lt_Qmax : S.C_min * S.V_high < S.C_max * S.V_low := by
    have hm := mul_lt_mul_of_pos_left S.hV_active S.hC_min_pos
    rw [← mul_assoc S.C_min (S.C_max / S.C_min) S.V_low,
        mul_comm S.C_min (S.C_max / S.C_min), div_mul_cancel S.C_max (ne_of_gt S.hC_min_pos)] at hm
    exact hm
  have hCa_gt : S.C_min < (S.C_max * S.V_low) / S.V_high :=
    (m89_lt_div_iff_of_pos hVhigh_pos).mpr hQmin_lt_Qmax
  have hCa_lt : (S.C_max * S.V_low) / S.V_high < S.C_max :=
    (m89_div_lt_iff_of_pos hVhigh_pos).mpr
      (mul_lt_mul_of_pos_left S.hV_step_up (OrderedField.lt_trans S.hC_min_pos S.hC_swing))
  have hCb_gt : S.C_min < (S.C_min * S.V_high) / S.V_low :=
    (m89_lt_div_iff_of_pos S.hV_low_pos).mpr (mul_lt_mul_of_pos_left S.hV_step_up S.hC_min_pos)
  have hCb_lt : (S.C_min * S.V_high) / S.V_low < S.C_max :=
    (m89_div_lt_iff_of_pos S.hV_low_pos).mpr hQmin_lt_Qmax
  have h_cap_cycle :
      (((S.C_max * S.V_low) * S.V_low) / 2 - ((S.C_min * S.V_high) * S.V_low) / 2) +
      (((S.C_max * S.V_low) * S.V_high) / 2 - ((S.C_max * S.V_low) * S.V_low) / 2) +
      (((S.C_min * S.V_high) * S.V_high) / 2 - ((S.C_max * S.V_low) * S.V_high) / 2) +
      (((S.C_min * S.V_high) * S.V_low) / 2 - ((S.C_min * S.V_high) * S.V_high) / 2) = 0 := by
    rw [add_comm (((S.C_max * S.V_low) * S.V_low) / 2 - ((S.C_min * S.V_high) * S.V_low) / 2) _,
        sub_add_sub_cancel,
        add_comm (((S.C_max * S.V_low) * S.V_high) / 2 - ((S.C_min * S.V_high) * S.V_low) / 2) _,
        sub_add_sub_cancel,
        add_comm (((S.C_min * S.V_high) * S.V_high) / 2 - ((S.C_min * S.V_high) * S.V_low) / 2) _,
        sub_add_sub_cancel, sub_self]
  have h_elec_net :
      S.V_high * (S.C_max * S.V_low - S.C_min * S.V_high) -
        S.V_low * (S.C_max * S.V_low - S.C_min * S.V_high) =
      (S.C_max * S.V_low - S.C_min * S.V_high) * (S.V_high - S.V_low) := by
    rw [← sub_mul, mul_comm]
  have h_net_pos : (0 : F) < (S.C_max * S.V_low - S.C_min * S.V_high) * (S.V_high - S.V_low) :=
    OrderedField.mul_pos (sub_pos_of_lt hQmin_lt_Qmax) (sub_pos_of_lt S.hV_step_up)
  have h_mech_sum :
      -((S.V_low * (S.C_max * S.V_low - S.C_min * S.V_high)) / 2) +
        ((S.C_max * S.V_low) * (S.V_high - S.V_low)) / 2 +
        (S.V_high * (S.C_max * S.V_low - S.C_min * S.V_high)) / 2 +
        ((S.C_min * S.V_high) * (S.V_low - S.V_high)) / 2 =
      (S.C_max * S.V_low - S.C_min * S.V_high) * (S.V_high - S.V_low) := by
    apply eq_of_mul_right_cancel two_ne_zero
    rw [add_mul, add_mul, add_mul, neg_mul,
        div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero,
        div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero]
    have h13 :
        -(S.V_low * (S.C_max * S.V_low - S.C_min * S.V_high)) +
          S.V_high * (S.C_max * S.V_low - S.C_min * S.V_high) =
        (S.C_max * S.V_low - S.C_min * S.V_high) * (S.V_high - S.V_low) := by
      rw [add_comm, ← sub_eq_add_neg, ← sub_mul, mul_comm]
    have h24 :
        (S.C_max * S.V_low) * (S.V_high - S.V_low) +
          (S.C_min * S.V_high) * (S.V_low - S.V_high) =
        (S.C_max * S.V_low - S.C_min * S.V_high) * (S.V_high - S.V_low) := by
      rw [(neg_sub S.V_high S.V_low).symm, mul_neg, ← sub_eq_add_neg, ← sub_mul]
    calc (-(S.V_low * (S.C_max * S.V_low - S.C_min * S.V_high)) +
            (S.C_max * S.V_low) * (S.V_high - S.V_low) +
            S.V_high * (S.C_max * S.V_low - S.C_min * S.V_high)) +
            (S.C_min * S.V_high) * (S.V_low - S.V_high)
      _ = (-(S.V_low * (S.C_max * S.V_low - S.C_min * S.V_high)) +
            S.V_high * (S.C_max * S.V_low - S.C_min * S.V_high)) +
          ((S.C_max * S.V_low) * (S.V_high - S.V_low) +
            (S.C_min * S.V_high) * (S.V_low - S.V_high)) := by
          rw [add_assoc (-(S.V_low * (S.C_max * S.V_low - S.C_min * S.V_high)))
                ((S.C_max * S.V_low) * (S.V_high - S.V_low)) _,
              add_comm ((S.C_max * S.V_low) * (S.V_high - S.V_low)) _,
              ← add_assoc (-(S.V_low * (S.C_max * S.V_low - S.C_min * S.V_high)))
                (S.V_high * (S.C_max * S.V_low - S.C_min * S.V_high)) _, add_assoc]
      _ = ((S.C_max * S.V_low - S.C_min * S.V_high) * (S.V_high - S.V_low)) * 2 := by
          rw [h13, h24, mul_comm _ 2, m89_two_mul]
  exact ⟨⟨hCa_gt, hCa_lt, hCb_gt, hCb_lt⟩, h_cap_cycle, ⟨h_elec_net, h_net_pos⟩, h_mech_sum⟩

/-- **Theorem 89.4 (Optimal HV Bus Ratio Maximizing Electrostatic Cycle Energy via Completion of the Square)**:
    For any variable capacitor `0 < C_min < C_max` and priming bias `V_low > 0`:
    1. **Exact Completion-of-the-Square Identity**: For every `V_high : F`,
       `m89_qv_rect_cycle_energy C_max C_min V_low V_high =`
       `m89_max_qv_cycle_energy C_max C_min V_low - C_min * sq (V_high - m89_optimal_hv_bus C_max C_min V_low)`,
    2. **Strict Active-Window Admissibility**: `V_low < m89_optimal_hv_bus C_max C_min V_low < (C_max / C_min) * V_low`,
    3. **Attainment & Strict Positivity**: Evaluating at `V_high_opt = ((C_max + C_min) / (2 * C_min)) * V_low`
       attains `W_net_max = (sq (C_max - C_min) / (4 * C_min)) * sq V_low > 0`,
    4. **Unique Global Optimality**: `W_net(V_high) ≤ W_net_max` for all `V_high : F`, with strict inequality
       `W_net(V_high) < W_net_max` whenever `V_high ≠ V_high_opt`! -/
theorem invented_m89_optimal_hv_bus_ratio_maximizing_electrostatic_cycle_energy
    {C_max C_min V_low : F}
    (hCmin : (0 : F) < C_min) (h_swing : C_min < C_max) (hVlow : (0 : F) < V_low) :
    let V_opt := m89_optimal_hv_bus C_max C_min V_low
    let W_max := m89_max_qv_cycle_energy C_max C_min V_low
    (∀ V_high : F,
      m89_qv_rect_cycle_energy C_max C_min V_low V_high =
        W_max - C_min * sq (V_high - V_opt)) ∧
    (V_low < V_opt ∧ V_opt < (C_max / C_min) * V_low) ∧
    (m89_qv_rect_cycle_energy C_max C_min V_low V_opt = W_max ∧ (0 : F) < W_max) ∧
    (∀ V_high : F,
      m89_qv_rect_cycle_energy C_max C_min V_low V_high ≤ W_max ∧
      (V_high ≠ V_opt → m89_qv_rect_cycle_energy C_max C_min V_low V_high < W_max)) := by
  dsimp only
  have h2C_pos : (0 : F) < 2 * C_min := OrderedField.mul_pos two_pos hCmin
  have h2C_ne : 2 * C_min ≠ 0 := ne_of_gt h2C_pos
  have h4C_pos : (0 : F) < 4 * C_min := OrderedField.mul_pos four_pos hCmin
  have h4C_ne : 4 * C_min ≠ 0 := ne_of_gt h4C_pos
  have h_complete_sq : ∀ V_high : F,
      m89_qv_rect_cycle_energy C_max C_min V_low V_high =
        m89_max_qv_cycle_energy C_max C_min V_low -
          C_min * sq (V_high - m89_optimal_hv_bus C_max C_min V_low) := by
    intro V_high
    unfold m89_qv_rect_cycle_energy m89_max_qv_cycle_energy m89_optimal_hv_bus
    let X := (2 * C_min) * V_high - (C_max + C_min) * V_low
    have h_dev : V_high - ((C_max + C_min) / (2 * C_min)) * V_low = X / (2 * C_min) := by
      apply eq_of_mul_right_cancel h2C_ne
      rw [div_mul_cancel X h2C_ne, sub_mul, mul_comm V_high (2 * C_min),
          mul_comm ((C_max + C_min) / (2 * C_min)) V_low,
          mul_assoc V_low _ (2 * C_min), div_mul_cancel _ h2C_ne, mul_comm V_low _]
    have h_pen_mul : (C_min * sq (X / (2 * C_min))) * (4 * C_min) = sq X := by
      unfold sq
      have h4CC : C_min * (4 * C_min) = (2 * C_min) * (2 * C_min) := by
        calc C_min * (4 * C_min)
          _ = 4 * (C_min * C_min) := by rw [← mul_assoc C_min 4 C_min, mul_comm C_min 4, mul_assoc]
          _ = (2 * C_min) * (2 * C_min) := by rw [← m89_two_mul_two, mul_mul_mul_comm 2 2 C_min C_min]
      calc (C_min * ((X / (2 * C_min)) * (X / (2 * C_min)))) * (4 * C_min)
        _ = ((X / (2 * C_min)) * (X / (2 * C_min))) * (C_min * (4 * C_min)) := by
            rw [mul_comm C_min _, mul_assoc]
        _ = ((X / (2 * C_min)) * (2 * C_min)) * ((X / (2 * C_min)) * (2 * C_min)) := by
            rw [h4CC, mul_mul_mul_comm]
        _ = X * X := by rw [div_mul_cancel X h2C_ne]
    have h_max_mul :
        ((sq (C_max - C_min) / (4 * C_min)) * sq V_low) * (4 * C_min) =
          sq ((C_max - C_min) * V_low) := by
      rw [mul_comm (sq (C_max - C_min) / (4 * C_min)) (sq V_low),
          mul_assoc (sq V_low) _ (4 * C_min), div_mul_cancel _ h4C_ne,
          mul_comm (sq V_low) (sq (C_max - C_min))]
      unfold sq; exact mul_mul_mul_comm (C_max - C_min) (C_max - C_min) V_low V_low
    have h_sum_dx : (C_max - C_min) * V_low + X = (2 * C_min) * (V_high - V_low) := by
      show (C_max - C_min) * V_low + ((2 * C_min) * V_high - (C_max + C_min) * V_low) =
        (2 * C_min) * (V_high - V_low)
      have h_cd : (C_max - C_min) - (C_max + C_min) = -(2 * C_min) := by
        rw [sub_eq_add_neg (C_max - C_min) (C_max + C_min), neg_add, sub_eq_add_neg C_max C_min,
            add_add_add_comm C_max (-C_min) (-C_max) (-C_min),
            add_neg_cancel, zero_add, ← neg_add, ← m89_two_mul]
      rw [sub_eq_add_neg ((2 * C_min) * V_high) ((C_max + C_min) * V_low),
          add_comm ((2 * C_min) * V_high) (-((C_max + C_min) * V_low)),
          ← add_assoc ((C_max - C_min) * V_low) (-((C_max + C_min) * V_low)) _,
          ← sub_eq_add_neg ((C_max - C_min) * V_low) ((C_max + C_min) * V_low),
          ← sub_mul, h_cd, neg_mul, add_comm (-((2 * C_min) * V_low)) _, ← sub_eq_add_neg, ← mul_sub]
    have h_diff_dx : (C_max - C_min) * V_low - X = 2 * (C_max * V_low - C_min * V_high) := by
      show (C_max - C_min) * V_low - ((2 * C_min) * V_high - (C_max + C_min) * V_low) =
        2 * (C_max * V_low - C_min * V_high)
      have h_cs : (C_max - C_min) + (C_max + C_min) = 2 * C_max := by
        rw [sub_eq_add_neg, add_add_add_comm C_max (-C_min) C_max C_min,
            neg_add_cancel, add_zero, ← m89_two_mul]
      calc (C_max - C_min) * V_low - ((2 * C_min) * V_high - (C_max + C_min) * V_low)
        _ = (C_max - C_min) * V_low + ((C_max + C_min) * V_low - (2 * C_min) * V_high) := by
            rw [sub_eq_add_neg ((C_max - C_min) * V_low) _, neg_sub]
        _ = ((C_max - C_min) + (C_max + C_min)) * V_low - (2 * C_min) * V_high := by
            rw [sub_eq_add_neg ((C_max + C_min) * V_low) _,
                ← add_assoc ((C_max - C_min) * V_low) ((C_max + C_min) * V_low) _,
                ← add_mul, ← sub_eq_add_neg]
        _ = 2 * (C_max * V_low - C_min * V_high) := by
            rw [h_cs, mul_assoc 2 C_max V_low, mul_assoc 2 C_min V_high, ← mul_sub]
    apply eq_of_mul_right_cancel h4C_ne
    calc ((C_max * V_low - C_min * V_high) * (V_high - V_low)) * (4 * C_min)
      _ = (2 * (C_max * V_low - C_min * V_high)) * ((2 * C_min) * (V_high - V_low)) := by
          rw [mul_comm _ (4 * C_min), ← m89_two_mul_two, mul_assoc 2 2 C_min,
              mul_mul_mul_comm 2 (2 * C_min) (C_max * V_low - C_min * V_high) (V_high - V_low)]
      _ = ((C_max - C_min) * V_low - X) * ((C_max - C_min) * V_low + X) := by
          rw [← h_diff_dx, ← h_sum_dx]
      _ = sq ((C_max - C_min) * V_low) - sq X := m89_diff_of_squares ((C_max - C_min) * V_low) X
      _ = ((sq (C_max - C_min) / (4 * C_min)) * sq V_low) * (4 * C_min) -
          (C_min * sq (X / (2 * C_min))) * (4 * C_min) := by rw [← h_max_mul, ← h_pen_mul]
      _ = ((sq (C_max - C_min) / (4 * C_min)) * sq V_low -
          C_min * sq (V_high - ((C_max + C_min) / (2 * C_min)) * V_low)) * (4 * C_min) := by
          rw [← h_dev, ← sub_mul]
  have h_opt_gt_low : V_low < m89_optimal_hv_bus C_max C_min V_low := by
    unfold m89_optimal_hv_bus
    have hr : (1 : F) < (C_max + C_min) / (2 * C_min) := by
      apply (m89_one_lt_div_iff_of_pos h2C_pos).mpr
      rw [m89_two_mul, add_comm C_max C_min]; exact OrderedField.add_lt_add_left h_swing C_min
    have hm := mul_lt_mul_of_pos_right hr hVlow; rw [one_mul] at hm; exact hm
  have h_opt_lt_oc : m89_optimal_hv_bus C_max C_min V_low < (C_max / C_min) * V_low := by
    unfold m89_optimal_hv_bus
    apply mul_lt_mul_of_pos_right _ hVlow
    apply (m89_div_lt_div_iff_of_pos h2C_pos hCmin).mpr
    rw [mul_comm C_max (2 * C_min), mul_assoc 2 C_min C_max, m89_two_mul (C_min * C_max),
        add_mul C_max C_min C_min, mul_comm C_max C_min]
    exact OrderedField.add_lt_add_left (mul_lt_mul_of_pos_left h_swing hCmin) (C_min * C_max)
  have h_attain :
      m89_qv_rect_cycle_energy C_max C_min V_low (m89_optimal_hv_bus C_max C_min V_low) =
        m89_max_qv_cycle_energy C_max C_min V_low := by
    rw [h_complete_sq, sub_self]; unfold sq; rw [mul_zero, mul_zero, sub_zero]
  have h_wmax_pos : (0 : F) < m89_max_qv_cycle_energy C_max C_min V_low :=
    OrderedField.mul_pos (div_pos (sq_pos_of_ne_zero (ne_of_gt (sub_pos_of_lt h_swing))) h4C_pos)
      (sq_pos_of_ne_zero (ne_of_gt hVlow))
  have h_global : ∀ V_high : F,
      m89_qv_rect_cycle_energy C_max C_min V_low V_high ≤ m89_max_qv_cycle_energy C_max C_min V_low ∧
      (V_high ≠ m89_optimal_hv_bus C_max C_min V_low →
        m89_qv_rect_cycle_energy C_max C_min V_low V_high < m89_max_qv_cycle_energy C_max C_min V_low) := by
    intro V_high
    have h_diff_pen :
        m89_max_qv_cycle_energy C_max C_min V_low -
          m89_qv_rect_cycle_energy C_max C_min V_low V_high =
        C_min * sq (V_high - m89_optimal_hv_bus C_max C_min V_low) := by
      rw [h_complete_sq V_high, sub_eq_add_neg _ (m89_max_qv_cycle_energy C_max C_min V_low - _),
          neg_sub, add_comm (m89_max_qv_cycle_energy C_max C_min V_low) _, sub_add_cancel]
    have h_le : m89_qv_rect_cycle_energy C_max C_min V_low V_high ≤
        m89_max_qv_cycle_energy C_max C_min V_low := by
      apply hyst_sub_nonneg_iff.mp; rw [h_diff_pen]
      exact mul_nonneg (le_of_lt hCmin) (sq_nonneg _)
    refine ⟨h_le, fun hne => ?_⟩
    apply lt_of_sub_pos; rw [h_diff_pen]
    exact OrderedField.mul_pos hCmin (sq_pos_of_ne_zero (fun h0 => hne (sub_eq_zero_iff.mp h0)))
  exact ⟨h_complete_sq, ⟨h_opt_gt_low, h_opt_lt_oc⟩, ⟨h_attain, h_wmax_pos⟩, h_global⟩

/-! ### 89.4 Bennet's Doubler Self-Excited Exponential Bootstrap & Critical Bifurcation Threshold -/
/-- Critical active capacitance threshold `C_crit = 2 * C_min + C_par` for self-excited Bennet doubling
    in the presence of fixed stray pad/diode parasitic capacitance `C_par ≥ 0`. -/
def m89_bennet_crit_cap (C_min C_par : F) : F := 2 * C_min + C_par
/-- Single-cycle KCL charge-sharing voltage gain of a passive 3-plate / diode-commutated Bennet Doubler:
    `r_bennet = (C_max + C_par) / (2 * (C_min + C_par))`. -/
def m89_bennet_plate_gain (C_max C_min C_par : F) : F := (C_max + C_par) / (2 * (C_min + C_par))
/-- Single-cycle reservoir-fed 3-diode Bennet voltage multiplier gain onto reservoir `C_res > 0`:
    `r_res = 1 + (C_max - (2 * C_min + C_par)) / C_res`. -/
def m89_bennet_reservoir_gain (C_max C_min C_par C_res : F) : F := 1 + (C_max - m89_bennet_crit_cap C_min C_par) / C_res
/-- Discrete cycle-by-cycle Bennet Doubler self-excited voltage sequence starting from `eps_seed`. -/
def m89_bennet_voltage_seq (r_gain eps_seed : F) : Nat → F
  | 0 => eps_seed
  | k + 1 => r_gain * m89_bennet_voltage_seq r_gain eps_seed k
/-- Exact closed-form exponential solution `V_k = r_gain^k * eps_seed` of the Bennet pump recurrence. -/
theorem m89_bennet_voltage_seq_closed_form (r_gain eps_seed : F) :
    ∀ (k : Nat), m89_bennet_voltage_seq r_gain eps_seed k = m89_pow r_gain k * eps_seed
  | 0 => (one_mul eps_seed).symm
  | k + 1 => by
    show r_gain * m89_bennet_voltage_seq r_gain eps_seed k = (r_gain * m89_pow r_gain k) * eps_seed
    rw [m89_bennet_voltage_seq_closed_form r_gain eps_seed k, mul_assoc]
/-- Specification of a battery-free, magnet-free diode-commutated Bennet Doubler harvester. -/
structure m89_BennetDoublerSpec (F : Type u) [OrderedField F] where
  C_min      : F
  C_max      : F
  C_par      : F
  eps_seed   : F
  hC_min_pos : (0 : F) < C_min
  hC_par_nn  : (0 : F) ≤ C_par
  h_super    : m89_bennet_crit_cap C_min C_par < C_max
  h_seed_pos : (0 : F) < eps_seed

/-- **Theorem 89.5 (Bennet's Doubler Self-Excited Exponential Voltage Bootstrap Theorem)**:
    In a magnet-free, piezo-free, battery-free diode-commutated Bennet's Doubler parametric pump
    (`C_max > 2 * C_min + C_par`, reducing to `C_max > 2 * C_min > 0` at `C_par = 0` with
    `r_bennet = C_max / (2 * C_min) > 1`):
    1. Exact KCL charge-sharing `(C_max + C_par) * V_k = 2 * (C_min + C_par) * V_{k+1}` yields
       strictly super-unity single-cycle gain `1 < r_gain = m89_bennet_plate_gain C_max C_min C_par`
       (and `m89_bennet_plate_gain C_max C_min 0 = C_max / (2 * C_min)`),
    2. ANY arbitrarily tiny microvolt stray contact-potential / cosmic-ray seed `V_0 = eps_seed > 0`
       grows strictly monotonically in both voltage (`V_k < V_{k+1}`) and quadratic energy density
       (`sq V_k < sq V_{k+1}`) on every single vibration cycle `k : Nat`,
    3. Exact closed-form exponential amplification `V_K = (r_gain^K) * eps_seed` satisfies the
       unbounded Bernoulli growth lower bound `(1 + K * (r_gain - 1)) * eps_seed ≤ V_K` for all `K : Nat`! -/
theorem invented_m89_bennets_doubler_self_excited_exponential_voltage_bootstrap
    (B : m89_BennetDoublerSpec F) :
    let r_gain := m89_bennet_plate_gain B.C_max B.C_min B.C_par
    let V := m89_bennet_voltage_seq r_gain B.eps_seed
    (m89_bennet_plate_gain B.C_max B.C_min 0 = B.C_max / (2 * B.C_min)) ∧
    ((1 : F) < r_gain) ∧
    (∀ k : Nat,
      (B.C_max + B.C_par) * V k = (2 * (B.C_min + B.C_par)) * V (k + 1) ∧
      (0 : F) < V k ∧ V k < V (k + 1) ∧ sq (V k) < sq (V (k + 1))) ∧
    (∀ K : Nat,
      V K = m89_pow r_gain K * B.eps_seed ∧
      (1 + m89_natCast K * (r_gain - 1)) * B.eps_seed ≤ V K) := by
  dsimp only
  let r := m89_bennet_plate_gain B.C_max B.C_min B.C_par
  have h_zero_par : m89_bennet_plate_gain B.C_max B.C_min 0 = B.C_max / (2 * B.C_min) := by
    unfold m89_bennet_plate_gain; rw [add_zero, add_zero]
  have h_den_pos : (0 : F) < 2 * (B.C_min + B.C_par) :=
    OrderedField.mul_pos two_pos (add_pos_of_pos_of_nonneg B.hC_min_pos B.hC_par_nn)
  have h_num_gt_den : 2 * (B.C_min + B.C_par) < B.C_max + B.C_par := by
    rw [mul_add 2 B.C_min B.C_par, m89_two_mul B.C_par, ← add_assoc (2 * B.C_min) B.C_par B.C_par]
    have h_crit : 2 * B.C_min + B.C_par < B.C_max := B.h_super
    have h1 := OrderedField.add_lt_add_left h_crit B.C_par
    rw [add_comm B.C_par (2 * B.C_min + B.C_par), add_comm B.C_par B.C_max] at h1; exact h1
  have hr_gt1 : (1 : F) < r := (m89_one_lt_div_iff_of_pos h_den_pos).mpr h_num_gt_den
  have hr_pos : (0 : F) < r := OrderedField.lt_trans OrderedField.zero_lt_one hr_gt1
  have h_step_all : ∀ k : Nat,
      (B.C_max + B.C_par) * m89_bennet_voltage_seq r B.eps_seed k =
        (2 * (B.C_min + B.C_par)) * m89_bennet_voltage_seq r B.eps_seed (k + 1) ∧
      (0 : F) < m89_bennet_voltage_seq r B.eps_seed k ∧
      m89_bennet_voltage_seq r B.eps_seed k < m89_bennet_voltage_seq r B.eps_seed (k + 1) ∧
      sq (m89_bennet_voltage_seq r B.eps_seed k) < sq (m89_bennet_voltage_seq r B.eps_seed (k + 1)) := by
    intro k
    let Vk := m89_bennet_voltage_seq r B.eps_seed k
    have h_kcl : (B.C_max + B.C_par) * Vk = (2 * (B.C_min + B.C_par)) * (r * Vk) := by
      unfold r m89_bennet_plate_gain
      rw [← mul_assoc (2 * (B.C_min + B.C_par)) _ Vk,
          mul_comm (2 * (B.C_min + B.C_par)) _, div_mul_cancel _ (ne_of_gt h_den_pos)]
    have hVk_pos : (0 : F) < Vk := by
      show (0 : F) < m89_bennet_voltage_seq r B.eps_seed k
      rw [m89_bennet_voltage_seq_closed_form]
      exact OrderedField.mul_pos (m89_pow_pos hr_pos k) B.h_seed_pos
    have hVk_lt : Vk < r * Vk := by
      have hm := mul_lt_mul_of_pos_right hr_gt1 hVk_pos; rw [one_mul] at hm; exact hm
    exact ⟨h_kcl, hVk_pos, hVk_lt, m89_sq_lt_sq_of_pos hVk_pos hVk_lt⟩
  have h_closed_bernoulli : ∀ K : Nat,
      m89_bennet_voltage_seq r B.eps_seed K = m89_pow r K * B.eps_seed ∧
      (1 + m89_natCast K * (r - 1)) * B.eps_seed ≤ m89_bennet_voltage_seq r B.eps_seed K := by
    intro K
    have h_cf := m89_bennet_voltage_seq_closed_form r B.eps_seed K
    refine ⟨h_cf, ?_⟩; rw [h_cf]
    have h_bern := m89_bernoulli_growth_lower_bound (le_of_lt (sub_pos_of_lt hr_gt1)) K
    have h_r_id : 1 + (r - 1) = r := by rw [add_comm 1 (r - 1), sub_add_cancel]
    rw [h_r_id] at h_bern
    apply hyst_sub_nonneg_iff.mp; rw [← sub_mul]
    exact mul_nonneg (hyst_sub_nonneg_iff.mpr h_bern) (le_of_lt B.h_seed_pos)
  exact ⟨h_zero_par, hr_gt1, h_step_all, h_closed_bernoulli⟩

/-- **Theorem 89.6 (Critical Capacitance-Swing Bifurcation Threshold `iff` for Self-Excitation)**:
    For any passive Bennet electrostatic doubler with minimum capacitance `C_min > 0`, parasitic fixed
    pad capacitance `C_par ≥ 0`, reservoir capacitance `C_res > 0`, and seed voltage `eps_seed > 0`:
    1. **Sharp Plate-Sharing Bifurcation `iff`**: `1 < m89_bennet_plate_gain C_max C_min C_par`
       if and only if `C_max > m89_bennet_crit_cap C_min C_par` (`C_max > 2 * C_min + C_par`),
    2. **Sharp Reservoir-Pump Bifurcation `iff`**: `1 < m89_bennet_reservoir_gain C_max C_min C_par C_res`
       if and only if `C_max > m89_bennet_crit_cap C_min C_par`,
    3. **Critical Neutrality & Sub-Critical Quenching**:
       - At `C_max = 2 * C_min + C_par`, `r_gain = 1` and `V_{k+1} = V_k` (zero net growth),
       - Whenever `0 < C_max < 2 * C_min + C_par`, `0 < r_gain < 1` and `V_1 < eps_seed`
         (parasitic capacitance quenches self-excitation)! -/
theorem invented_m89_critical_capacitance_swing_threshold_for_self_excitation_iff
    {C_max C_min C_par C_res eps_seed : F}
    (hCmin : (0 : F) < C_min) (hCpar : (0 : F) ≤ C_par)
    (hCres : (0 : F) < C_res) (hseed : (0 : F) < eps_seed) :
    let C_crit := m89_bennet_crit_cap C_min C_par
    let r_plate := m89_bennet_plate_gain C_max C_min C_par
    let r_res := m89_bennet_reservoir_gain C_max C_min C_par C_res
    ((1 : F) < r_plate ↔ C_crit < C_max) ∧
    ((1 : F) < r_res ↔ C_crit < C_max) ∧
    (C_max = C_crit → r_plate = 1 ∧ m89_bennet_voltage_seq r_plate eps_seed 1 = eps_seed) ∧
    ((0 : F) < C_max ∧ C_max < C_crit →
      (0 : F) < r_plate ∧ r_plate < 1 ∧ m89_bennet_voltage_seq r_plate eps_seed 1 < eps_seed) := by
  dsimp only
  have h_den_pos : (0 : F) < 2 * (C_min + C_par) :=
    OrderedField.mul_pos two_pos (add_pos_of_pos_of_nonneg hCmin hCpar)
  have h_den_eq : 2 * (C_min + C_par) = m89_bennet_crit_cap C_min C_par + C_par := by
    unfold m89_bennet_crit_cap
    rw [mul_add 2 C_min C_par, m89_two_mul C_par, add_assoc (2 * C_min) C_par C_par]
  have h_iff_plate :
      (1 : F) < m89_bennet_plate_gain C_max C_min C_par ↔
        m89_bennet_crit_cap C_min C_par < C_max := by
    unfold m89_bennet_plate_gain
    constructor
    · intro h
      have hm := (m89_one_lt_div_iff_of_pos h_den_pos).mp h
      rw [h_den_eq] at hm
      have h1 := OrderedField.add_lt_add_left hm (-C_par)
      rw [add_comm (-C_par) (m89_bennet_crit_cap C_min C_par + C_par), ← sub_eq_add_neg,
          add_sub_cancel, add_comm (-C_par) (C_max + C_par), ← sub_eq_add_neg, add_sub_cancel] at h1
      exact h1
    · intro h
      apply (m89_one_lt_div_iff_of_pos h_den_pos).mpr; rw [h_den_eq]
      have h1 := OrderedField.add_lt_add_left h C_par
      rw [add_comm C_par _, add_comm C_par C_max] at h1; exact h1
  have h_iff_res :
      (1 : F) < m89_bennet_reservoir_gain C_max C_min C_par C_res ↔
        m89_bennet_crit_cap C_min C_par < C_max := by
    unfold m89_bennet_reservoir_gain
    constructor
    · intro h
      have h1 := OrderedField.add_lt_add_left h (-(1 : F))
      rw [neg_add_cancel, ← add_assoc (-1) 1 _, neg_add_cancel, zero_add] at h1
      have hm := mul_lt_mul_of_pos_right h1 hCres
      rw [zero_mul, div_mul_cancel _ (ne_of_gt hCres)] at hm
      exact lt_of_sub_pos hm
    · intro h
      have h1 := OrderedField.add_lt_add_left (div_pos (sub_pos_of_lt h) hCres) 1
      rw [add_zero] at h1; exact h1
  have h_crit_eq :
      C_max = m89_bennet_crit_cap C_min C_par →
        m89_bennet_plate_gain C_max C_min C_par = 1 ∧
        m89_bennet_voltage_seq (m89_bennet_plate_gain C_max C_min C_par) eps_seed 1 = eps_seed := by
    intro heq
    have hr1 : m89_bennet_plate_gain C_max C_min C_par = 1 := by
      unfold m89_bennet_plate_gain; rw [heq, ← h_den_eq]
      apply eq_of_mul_right_cancel (ne_of_gt h_den_pos)
      rw [div_mul_cancel _ (ne_of_gt h_den_pos), one_mul]
    refine ⟨hr1, ?_⟩
    show m89_bennet_plate_gain C_max C_min C_par * eps_seed = eps_seed
    rw [hr1, one_mul]
  have h_sub_quench :
      (0 : F) < C_max ∧ C_max < m89_bennet_crit_cap C_min C_par →
        (0 : F) < m89_bennet_plate_gain C_max C_min C_par ∧
        m89_bennet_plate_gain C_max C_min C_par < 1 ∧
        m89_bennet_voltage_seq (m89_bennet_plate_gain C_max C_min C_par) eps_seed 1 < eps_seed := by
    intro ⟨hCmax_pos, h_sub⟩
    have hr_pos : (0 : F) < m89_bennet_plate_gain C_max C_min C_par :=
      div_pos (add_pos_of_pos_of_nonneg hCmax_pos hCpar) h_den_pos
    have hr_lt1 : m89_bennet_plate_gain C_max C_min C_par < 1 := by
      unfold m89_bennet_plate_gain
      apply (m89_div_lt_one_iff_of_pos h_den_pos).mpr; rw [h_den_eq]
      have h1 := OrderedField.add_lt_add_left h_sub C_par
      rw [add_comm C_par C_max, add_comm C_par _] at h1; exact h1
    have hV1_lt :
        m89_bennet_voltage_seq (m89_bennet_plate_gain C_max C_min C_par) eps_seed 1 < eps_seed := by
      show m89_bennet_plate_gain C_max C_min C_par * eps_seed < eps_seed
      have hm := mul_lt_mul_of_pos_right hr_lt1 hseed; rw [one_mul] at hm; exact hm
    exact ⟨hr_pos, hr_lt1, hV1_lt⟩
  exact ⟨h_iff_plate, h_iff_res, h_crit_eq, h_sub_quench⟩

/-! ### 89.5 Zener-Clamped Steady-State HVDC Regulation, CV vs. CQ Regimes, & Built-In Electrets -/

/-- **Theorem 89.7 (Zener / Rectifier Bus-Clamp Steady-State Continuous DC Power & Dielectric Breakdown Protection)**:
    Once the self-excited Bennet harvester reaches target regulated HVDC bus voltage `0 < V_bus < V_break`
    above the critical swing threshold (`2 * C_min + C_par < C_max`) at vibration period `T_cyc > 0`:
    1. **Dielectric Breakdown Protection**: For ANY unclamped open-circuit excursion `v_unclamped : F`,
       the Zener/bus-clamped capacitor voltage `v_clamped = minF v_unclamped V_bus` satisfies
       `v_clamped ≤ V_bus < V_break` strictly below dielectric breakdown `V_break`,
    2. **Continuous Positive Steady-State DC Current & Power**: In regulated half-bus staging steady state
       (`V_stage = V_bus / 2`), charge pumped per cycle into the regulated bus
       `ΔQ_bus = ((C_max - (2 * C_min + C_par)) / 2) * V_bus > 0`, average DC load current
       `I_dc = ΔQ_bus / T_cyc > 0`, and continuous DC output power `P_dc = V_bus * I_dc > 0` are all
       strictly positive,
    3. **Exact Periodic Steady-State Bus Equilibrium**: With matched DC load conductance
       `G_load = (C_max - (2 * C_min + C_par)) / (2 * T_cyc) > 0`, cycle charge injection balances
       load draw `T_cyc * (G_load * V_bus) = ΔQ_bus` identically! -/
theorem invented_m89_zener_bus_clamp_steady_state_continuous_power_regulation
    [DecidableRel (fun a b : F => a < b)]
    {C_max C_min C_par V_bus V_break T_cyc : F}
    (h_super : m89_bennet_crit_cap C_min C_par < C_max)
    (hVbus : (0 : F) < V_bus) (hVbreak : V_bus < V_break) (hTcyc : (0 : F) < T_cyc) :
    let V_stage := V_bus / 2
    let dQ_bus := (C_max + C_par) * V_stage - (C_min + C_par) * V_bus
    let I_dc := dQ_bus / T_cyc
    let P_dc := V_bus * I_dc
    let G_load := (C_max - m89_bennet_crit_cap C_min C_par) / (2 * T_cyc)
    (∀ v_unclamped : F,
      minF v_unclamped V_bus ≤ V_bus ∧ minF v_unclamped V_bus < V_break) ∧
    (dQ_bus = ((C_max - m89_bennet_crit_cap C_min C_par) / 2) * V_bus ∧
      (0 : F) < dQ_bus ∧ (0 : F) < I_dc ∧ (0 : F) < P_dc) ∧
    ((0 : F) < G_load ∧ T_cyc * (G_load * V_bus) = dQ_bus) := by
  dsimp only
  have h_clamp : ∀ v_unclamped : F,
      minF v_unclamped V_bus ≤ V_bus ∧ minF v_unclamped V_bus < V_break := by
    intro v_unclamped
    have hle : minF v_unclamped V_bus ≤ V_bus := hyst_minF_le_right v_unclamped V_bus
    cases (le_iff_lt_or_eq (minF v_unclamped V_bus) V_bus).mp hle with
    | inl hlt => exact ⟨hle, OrderedField.lt_trans hlt hVbreak⟩
    | inr heq => refine ⟨hle, ?_⟩; rw [heq]; exact hVbreak
  have hdQ_form :
      (C_max + C_par) * (V_bus / 2) - (C_min + C_par) * V_bus =
        ((C_max - m89_bennet_crit_cap C_min C_par) / 2) * V_bus := by
    unfold m89_bennet_crit_cap
    apply eq_of_mul_right_cancel two_ne_zero
    rw [sub_mul, mul_assoc (C_max + C_par) (V_bus / 2) 2, div_mul_cancel V_bus two_ne_zero,
        mul_comm ((C_max - (2 * C_min + C_par)) / 2) V_bus, mul_assoc V_bus _ 2,
        div_mul_cancel _ two_ne_zero, mul_comm V_bus _, mul_comm ((C_min + C_par) * V_bus) 2,
        ← mul_assoc 2 (C_min + C_par) V_bus, ← sub_mul, mul_add 2 C_min C_par, m89_two_mul C_par,
        ← add_assoc (2 * C_min) C_par C_par,
        sub_eq_add_neg (C_max + C_par) ((2 * C_min + C_par) + C_par), neg_add,
        add_add_add_comm C_max C_par (-(2 * C_min + C_par)) (-C_par),
        add_neg_cancel, add_zero, ← sub_eq_add_neg]
  have h_excess_pos : (0 : F) < C_max - m89_bennet_crit_cap C_min C_par := sub_pos_of_lt h_super
  have hdQ_pos : (0 : F) < (C_max + C_par) * (V_bus / 2) - (C_min + C_par) * V_bus := by
    rw [hdQ_form]; exact OrderedField.mul_pos (div_pos h_excess_pos two_pos) hVbus
  have hIdc_pos : (0 : F) < ((C_max + C_par) * (V_bus / 2) - (C_min + C_par) * V_bus) / T_cyc :=
    div_pos hdQ_pos hTcyc
  have h2T_pos : (0 : F) < 2 * T_cyc := OrderedField.mul_pos two_pos hTcyc
  have h_balance :
      T_cyc * (((C_max - m89_bennet_crit_cap C_min C_par) / (2 * T_cyc)) * V_bus) =
        (C_max + C_par) * (V_bus / 2) - (C_min + C_par) * V_bus := by
    rw [hdQ_form, ← mul_assoc T_cyc _ V_bus]
    apply congrArg (fun x => x * V_bus)
    apply eq_of_mul_right_cancel two_ne_zero
    rw [div_mul_cancel _ two_ne_zero, mul_comm T_cyc _, mul_assoc _ T_cyc 2,
        mul_comm T_cyc 2, div_mul_cancel _ (ne_of_gt h2T_pos)]
  exact ⟨h_clamp, ⟨hdQ_form, hdQ_pos, hIdc_pos, OrderedField.mul_pos hVbus hIdc_pos⟩,
         ⟨div_pos h_excess_pos h2T_pos, h_balance⟩⟩
/-- Constant-Voltage (`CV`) parametric cycle net generated energy `((C_max - C_min) * V_bus^2) / 2`. -/
def m89_cv_cycle_energy (C_max C_min V_bus : F) : F := ((C_max - C_min) * sq V_bus) / 2
/-- Unconstrained Constant-Charge (`CQ`) cycle net generated energy pre-charged to `V_0` at `C_max`
    (`Q_0 = C_max * V_0`): `W_CQ = (Q_0^2 / 2) * (1 / C_min - 1 / C_max)`. -/
def m89_cq_unconstrained_energy (C_max C_min V_0 : F) : F := (sq (C_max * V_0) / 2) * ((1 : F) / C_min - (1 : F) / C_max)
/-- Breakdown-Peak-Limited Constant-Charge (`CQ`) cycle net generated energy capped at peak voltage
    `V_peak = V_bus` (`Q_pk = C_min * V_bus`): `W_CQ_pk = (Q_pk^2 / 2) * (1 / C_min - 1 / C_max)`. -/
def m89_cq_peak_limited_energy (C_max C_min V_bus : F) : F := (sq (C_min * V_bus) / 2) * ((1 : F) / C_min - (1 : F) / C_max)

/-- **Theorem 89.8 (Constant-Voltage vs. Constant-Charge Parametric Cycle Energy Comparison & Dominance Regimes)**:
    For any variable capacitor `0 < C_min < C_max` and bus/bias potentials `V_bus > 0, V_0 > 0`:
    1. **Closed-Form Scaling Laws**:
       - `m89_cq_unconstrained_energy C_max C_min V_0 = (C_max / C_min) * m89_cv_cycle_energy C_max C_min V_0`,
       - `m89_cq_peak_limited_energy C_max C_min V_bus = (C_min / C_max) * m89_cv_cycle_energy C_max C_min V_bus`,
    2. **Equal Pre-Charge Bias Regime (`V_0 = V_bus`)**: Unconstrained Constant-Charge strictly dominates
       Constant-Voltage (`W_CV < W_CQ_unconstrained`),
    3. **Equal Peak Breakdown-Limited Regime (`V_peak = V_bus`, Meninger Theorem)**: Constant-Voltage strictly
       dominates Peak-Limited Constant-Charge (`W_CQ_peak_limited < W_CV`),
    4. **Exact General Bias Crossover `iff`**: `W_CV(V_bus) < W_CQ_unconstrained(V_0)` if and only if
       `C_min * sq V_bus < C_max * sq V_0`! -/
theorem invented_m89_constant_voltage_vs_constant_charge_cycle_energy_comparison
    {C_max C_min V_bus V_0 : F}
    (hCmin : (0 : F) < C_min) (h_swing : C_min < C_max) (hVbus : (0 : F) < V_bus) :
    let W_CV := m89_cv_cycle_energy C_max C_min V_bus
    let W_CQ_same_bias := m89_cq_unconstrained_energy C_max C_min V_bus
    let W_CQ_same_peak := m89_cq_peak_limited_energy C_max C_min V_bus
    (m89_cq_unconstrained_energy C_max C_min V_0 =
        (C_max / C_min) * m89_cv_cycle_energy C_max C_min V_0 ∧
      W_CQ_same_peak = (C_min / C_max) * W_CV) ∧
    (W_CV < W_CQ_same_bias) ∧
    (W_CQ_same_peak < W_CV) ∧
    (W_CV < m89_cq_unconstrained_energy C_max C_min V_0 ↔
      C_min * sq V_bus < C_max * sq V_0) := by
  dsimp only
  have hCmax : (0 : F) < C_max := OrderedField.lt_trans hCmin h_swing
  have hCmin_ne : C_min ≠ 0 := ne_of_gt hCmin
  have hCmax_ne : C_max ≠ 0 := ne_of_gt hCmax
  have hCC_ne : C_min * C_max ≠ 0 := mul_ne_zero hCmin_ne hCmax_ne
  have h_uncon_eq : ∀ V : F,
      m89_cq_unconstrained_energy C_max C_min V = (C_max / C_min) * m89_cv_cycle_energy C_max C_min V := by
    intro V
    unfold m89_cq_unconstrained_energy m89_cv_cycle_energy
    rw [m89_inv_sub_inv hCmin_ne hCmax_ne]
    apply eq_of_mul_right_cancel two_ne_zero; apply eq_of_mul_right_cancel hCmin_ne
    rw [mul_comm (sq (C_max * V) / 2) _, mul_assoc _ (sq (C_max * V) / 2) 2,
        div_mul_cancel _ two_ne_zero, mul_comm (C_max / C_min) _,
        mul_assoc _ (C_max / C_min) 2, mul_comm (C_max / C_min) 2,
        ← mul_assoc _ 2 (C_max / C_min), div_mul_cancel _ two_ne_zero,
        mul_assoc _ (C_max / C_min) C_min, div_mul_cancel C_max hCmin_ne]
    apply eq_of_mul_right_cancel hCmax_ne
    rw [mul_comm ((C_max - C_min) / (C_min * C_max)) (sq (C_max * V)),
        mul_assoc (sq (C_max * V)) _ C_min, mul_assoc (sq (C_max * V)) _ C_max,
        mul_assoc ((C_max - C_min) / (C_min * C_max)) C_min C_max, div_mul_cancel _ hCC_ne]
    unfold sq
    calc ((C_max * V) * (C_max * V)) * (C_max - C_min)
      _ = ((C_max - C_min) * (V * V)) * (C_max * C_max) := by
          rw [mul_mul_mul_comm C_max V C_max V, mul_comm (C_max * C_max) (V * V),
              mul_comm ((V * V) * (C_max * C_max)) (C_max - C_min),
              ← mul_assoc (C_max - C_min) (V * V) (C_max * C_max)]
      _ = (((C_max - C_min) * (V * V)) * C_max) * C_max := (mul_assoc _ C_max C_max).symm
  have h_peak_eq :
      m89_cq_peak_limited_energy C_max C_min V_bus =
        (C_min / C_max) * m89_cv_cycle_energy C_max C_min V_bus := by
    unfold m89_cq_peak_limited_energy m89_cv_cycle_energy
    rw [m89_inv_sub_inv hCmin_ne hCmax_ne]
    apply eq_of_mul_right_cancel two_ne_zero; apply eq_of_mul_right_cancel hCmax_ne
    rw [mul_comm (sq (C_min * V_bus) / 2) _, mul_assoc _ (sq (C_min * V_bus) / 2) 2,
        div_mul_cancel _ two_ne_zero, mul_comm (C_min / C_max) _,
        mul_assoc _ (C_min / C_max) 2, mul_comm (C_min / C_max) 2,
        ← mul_assoc _ 2 (C_min / C_max), div_mul_cancel _ two_ne_zero,
        mul_assoc _ (C_min / C_max) C_max, div_mul_cancel C_min hCmax_ne]
    apply eq_of_mul_right_cancel hCmin_ne
    rw [mul_comm ((C_max - C_min) / (C_min * C_max)) (sq (C_min * V_bus)),
        mul_assoc (sq (C_min * V_bus)) _ C_max, mul_assoc (sq (C_min * V_bus)) _ C_min,
        mul_assoc ((C_max - C_min) / (C_min * C_max)) C_max C_min,
        mul_comm C_max C_min, div_mul_cancel _ hCC_ne]
    unfold sq
    calc ((C_min * V_bus) * (C_min * V_bus)) * (C_max - C_min)
      _ = ((C_max - C_min) * (V_bus * V_bus)) * (C_min * C_min) := by
          rw [mul_mul_mul_comm C_min V_bus C_min V_bus, mul_comm (C_min * C_min) (V_bus * V_bus),
              mul_comm ((V_bus * V_bus) * (C_min * C_min)) (C_max - C_min),
              ← mul_assoc (C_max - C_min) (V_bus * V_bus) (C_min * C_min)]
      _ = (((C_max - C_min) * (V_bus * V_bus)) * C_min) * C_min := (mul_assoc _ C_min C_min).symm
  have hWCV_pos : (0 : F) < m89_cv_cycle_energy C_max C_min V_bus :=
    div_pos (OrderedField.mul_pos (sub_pos_of_lt h_swing)
      (sq_pos_of_ne_zero (ne_of_gt hVbus))) two_pos
  have h_same_bias :
      m89_cv_cycle_energy C_max C_min V_bus < m89_cq_unconstrained_energy C_max C_min V_bus := by
    rw [h_uncon_eq V_bus]
    have hm := mul_lt_mul_of_pos_right ((m89_one_lt_div_iff_of_pos hCmin).mpr h_swing) hWCV_pos
    rw [one_mul] at hm; exact hm
  have h_same_peak :
      m89_cq_peak_limited_energy C_max C_min V_bus < m89_cv_cycle_energy C_max C_min V_bus := by
    rw [h_peak_eq]
    have hm := mul_lt_mul_of_pos_right ((m89_div_lt_one_iff_of_pos hCmax).mpr h_swing) hWCV_pos
    rw [one_mul] at hm; exact hm
  have h_crossover :
      m89_cv_cycle_energy C_max C_min V_bus < m89_cq_unconstrained_energy C_max C_min V_0 ↔
        C_min * sq V_bus < C_max * sq V_0 := by
    rw [h_uncon_eq V_0]; unfold m89_cv_cycle_energy
    have hD_pos : (0 : F) < C_max - C_min := sub_pos_of_lt h_swing
    have h2C_pos : (0 : F) < 2 * C_min := OrderedField.mul_pos two_pos hCmin
    have h_lhs_id :
        (((C_max - C_min) * sq V_bus) / 2) * (2 * C_min) = (C_max - C_min) * (C_min * sq V_bus) := by
      calc (((C_max - C_min) * sq V_bus) / 2) * (2 * C_min)
        _ = ((((C_max - C_min) * sq V_bus) / 2) * 2) * C_min := (mul_assoc _ 2 C_min).symm
        _ = (C_max - C_min) * (C_min * sq V_bus) := by
            rw [div_mul_cancel _ two_ne_zero, mul_assoc, mul_comm (sq V_bus) C_min]
    have h_rhs_id :
        ((C_max / C_min) * (((C_max - C_min) * sq V_0) / 2)) * (2 * C_min) =
          (C_max - C_min) * (C_max * sq V_0) := by
      calc ((C_max / C_min) * (((C_max - C_min) * sq V_0) / 2)) * (2 * C_min)
        _ = ((C_max / C_min) * C_min) * ((((C_max - C_min) * sq V_0) / 2) * 2) := by
            rw [mul_comm 2 C_min, mul_mul_mul_comm]
        _ = (C_max - C_min) * (C_max * sq V_0) := by
            rw [div_mul_cancel C_max hCmin_ne, div_mul_cancel _ two_ne_zero,
                ← mul_assoc C_max (C_max - C_min) (sq V_0), mul_comm C_max (C_max - C_min), mul_assoc]
    constructor
    · intro h
      have hm1 := mul_lt_mul_of_pos_right h h2C_pos; rw [h_lhs_id, h_rhs_id] at hm1
      have hm2 := mul_lt_mul_of_pos_left hm1 (inv_pos hD_pos)
      rw [← mul_assoc, inv_mul_cancel (ne_of_gt hD_pos), one_mul,
          ← mul_assoc, inv_mul_cancel (ne_of_gt hD_pos), one_mul] at hm2
      exact hm2
    · intro h
      have hm1 := mul_lt_mul_of_pos_left h hD_pos; rw [← h_lhs_id, ← h_rhs_id] at hm1
      have hm2 := mul_lt_mul_of_pos_right hm1 (inv_pos h2C_pos)
      rw [mul_assoc _ (2 * C_min) _, mul_inv_cancel (ne_of_gt h2C_pos), mul_one,
          mul_assoc _ (2 * C_min) _, mul_inv_cancel (ne_of_gt h2C_pos), mul_one] at hm2
      exact hm2
  exact ⟨⟨h_uncon_eq V_0, h_peak_eq⟩, h_same_bias, h_same_peak, h_crossover⟩
/-- Cycle-1 harvested electrical energy of a zero-battery PTFE electret / bimetallic work-function
    harvester with built-in surface potential `V_electret`:
    `W_electret = ((C_max - C_min) * V_electret^2) / 2`. -/
def m89_electret_cycle_energy (C_max C_min V_electret : F) : F := ((C_max - C_min) * sq V_electret) / 2

/-- **Theorem 89.9 (Built-In Contact-Potential / PTFE Electret Zero-Battery Cycle-1 Harvester)**:
    A magnet-free variable capacitor `0 < C_min < C_max` coated with a permanent PTFE electret or
    dissimilar-metal work-function offset `V_electret ≠ 0` (`V_ext = 0`, zero external battery!):
    1. Pumps non-zero induced charge `ΔQ_ind = (C_max - C_min) * V_electret ≠ 0` from Cycle 1,
    2. Delivers strictly positive electrical energy `W_electret = ((C_max - C_min) * sq V_electret) / 2 > 0`
       and continuous vibration power `P_electret = f_vib * W_electret > 0` at any frequency `f_vib > 0`,
    3. Exhibits exact polarity invariance (`W_electret(-V_electret) = W_electret(V_electret)`) and
       delivers strictly positive capacitive-divider transfer `(sq ΔQ_ind) / (2 * (C_min + C_load)) > 0`
       into any output reservoir `C_load > 0` from the very first mechanical stroke! -/
theorem invented_m89_electret_work_function_builtin_bias_zero_battery_harvester
    {C_max C_min V_electret f_vib C_load : F}
    (hCmin : (0 : F) < C_min) (h_swing : C_min < C_max)
    (hVe : V_electret ≠ 0) (hf : (0 : F) < f_vib) (hCload : (0 : F) < C_load) :
    let dQ_ind := (C_max - C_min) * V_electret
    let W_elec := m89_electret_cycle_energy C_max C_min V_electret
    let P_elec := f_vib * W_elec
    let E_divider := sq dQ_ind / (2 * (C_min + C_load))
    (dQ_ind ≠ 0) ∧
    ((0 : F) < W_elec ∧ (0 : F) < P_elec) ∧
    (m89_electret_cycle_energy C_max C_min (-V_electret) = W_elec) ∧
    ((0 : F) < E_divider) := by
  dsimp only
  have h_swing_pos : (0 : F) < C_max - C_min := sub_pos_of_lt h_swing
  have hdQ_ne : (C_max - C_min) * V_electret ≠ 0 := mul_ne_zero (ne_of_gt h_swing_pos) hVe
  have hW_pos : (0 : F) < m89_electret_cycle_energy C_max C_min V_electret :=
    div_pos (OrderedField.mul_pos h_swing_pos (sq_pos_of_ne_zero hVe)) two_pos
  have h_parity :
      m89_electret_cycle_energy C_max C_min (-V_electret) =
        m89_electret_cycle_energy C_max C_min V_electret := by
    unfold m89_electret_cycle_energy; rw [m89_sq_neg]
  exact ⟨hdQ_ne, ⟨hW_pos, OrderedField.mul_pos hf hW_pos⟩, h_parity,
         div_pos (sq_pos_of_ne_zero hdQ_ne) (OrderedField.mul_pos two_pos (add_pos hCmin hCload))⟩

/-! ### 89.6 Parasitic Leakage & Diode-Drop Clausius Second Law, Comb Scaling, & 4x MEMS Witness -/
/-- Total cycle parasitic dissipation `Q_diss` across switch resistance `R_sw ≥ 0`, pad leakage
    conductance `G_leak ≥ 0`, and two drift-diffusion rectifying diodes `i_D` over step/period `dt`:
    `Q_diss = dt * (R_sw * i_sw^2 + G_leak * v_cap^2 + (v_D1 * i_D(v_D1) + v_D2 * i_D(v_D2)))`. -/
def m89_cycle_parasitic_dissipation
    (dt R_sw i_sw G_leak v_cap : F) (i_D : F → F) (v_D1 v_D2 : F) : F :=
  dt * (R_sw * sq i_sw + G_leak * sq v_cap + (v_D1 * i_D v_D1 + v_D2 * i_D v_D2))

/-- **Theorem 89.10 (Parasitic Leakage & Diode-Drop Electromechanical First-Law Balance & Clausius Second Law)**:
    In any real electrostatic harvester with switch resistance `R_sw ≥ 0`, pad dielectric leakage
    `G_leak ≥ 0`, drift-diffusion rectifying diodes `hd : IsDriftDiffusionDiode i_D`, step duration
    `dt > 0`, and ambient reservoir temperature `T_amb > 0`:
    1. **Parasitic Dissipation Positivity**: `0 ≤ Q_diss`, with strict dissipation `0 < Q_diss`
       whenever any diode conducts under non-zero bias (`v_D1 ≠ 0`),
    2. **Exact Electromechanical-to-Electrical-Plus-Heat First-Law Balance**: From `W_mech = W_elec_net + Q_diss`
       over any periodic closed cycle (`ΔE_cap = 0`), `W_mech - W_elec_net = Q_diss` and
       `W_elec_net ≤ W_mech` (harvested DC electrical output never exceeds mechanical work input!),
    3. **Coupled Calorimetric & Clausius Second-Law Compliance**: Under discrete thermal evolution
       `C_th * (T_1 - T_0) = Q_diss - dt * (G_th * (T_eff - T_amb))`, calorimetric storage plus ambient
       sink transfer equals `Q_diss`, and universe entropy production `ΔS_univ = Q_diss / T_amb ≥ 0`
       (strictly `0 < ΔS_univ` whenever `v_D1 ≠ 0`)! -/
theorem invented_m89_parasitic_leakage_and_diode_drop_clausius_second_law
    {dt R_sw i_sw G_leak v_cap v_D1 v_D2 T_amb W_mech W_elec_net C_th T_0 T_1 T_eff G_th : F}
    {i_D : F → F}
    (hdt : (0 : F) < dt) (hR : (0 : F) ≤ R_sw) (hG : (0 : F) ≤ G_leak)
    (hd : IsDriftDiffusionDiode i_D) (hTamb : (0 : F) < T_amb)
    (h_first_law : W_mech = W_elec_net + m89_cycle_parasitic_dissipation dt R_sw i_sw G_leak v_cap i_D v_D1 v_D2)
    (h_thermal : C_th * (T_1 - T_0) =
      m89_cycle_parasitic_dissipation dt R_sw i_sw G_leak v_cap i_D v_D1 v_D2 -
        dt * (G_th * (T_eff - T_amb))) :
    let Q_diss := m89_cycle_parasitic_dissipation dt R_sw i_sw G_leak v_cap i_D v_D1 v_D2
    let dS_univ := Q_diss / T_amb
    ((0 : F) ≤ Q_diss ∧ (v_D1 ≠ 0 → (0 : F) < Q_diss)) ∧
    (W_mech - W_elec_net = Q_diss ∧ W_elec_net ≤ W_mech) ∧
    ((uThermal C_th T_1 T_amb - uThermal C_th T_0 T_amb) + qSinkStep dt G_th T_eff T_amb = Q_diss) ∧
    ((0 : F) ≤ dS_univ ∧ (v_D1 ≠ 0 → (0 : F) < dS_univ)) := by
  dsimp only
  have h_ohm_nn : (0 : F) ≤ R_sw * sq i_sw + G_leak * sq v_cap :=
    add_nonneg (mul_nonneg hR (sq_nonneg i_sw)) (mul_nonneg hG (sq_nonneg v_cap))
  have h_d1_nn : (0 : F) ≤ v_D1 * i_D v_D1 := diode_nonneg_power hd v_D1
  have h_d2_nn : (0 : F) ≤ v_D2 * i_D v_D2 := diode_nonneg_power hd v_D2
  have hQ_nn : (0 : F) ≤ m89_cycle_parasitic_dissipation dt R_sw i_sw G_leak v_cap i_D v_D1 v_D2 :=
    mul_nonneg (le_of_lt hdt) (add_nonneg h_ohm_nn (add_nonneg h_d1_nn h_d2_nn))
  have hQ_pos_of_v1 :
      v_D1 ≠ 0 → (0 : F) < m89_cycle_parasitic_dissipation dt R_sw i_sw G_leak v_cap i_D v_D1 v_D2 :=
    fun hv1 => OrderedField.mul_pos hdt
      (add_pos_of_nonneg_of_pos h_ohm_nn (add_pos_of_pos_of_nonneg (diode_strict_pos_power hd hv1) h_d2_nn))
  have h_diff_w :
      W_mech - W_elec_net = m89_cycle_parasitic_dissipation dt R_sw i_sw G_leak v_cap i_D v_D1 v_D2 := by
    rw [h_first_law, add_comm W_elec_net _, add_sub_cancel]
  have h_welec_le : W_elec_net ≤ W_mech := by apply hyst_sub_nonneg_iff.mp; rw [h_diff_w]; exact hQ_nn
  have hdS_nn :
      (0 : F) ≤ m89_cycle_parasitic_dissipation dt R_sw i_sw G_leak v_cap i_D v_D1 v_D2 / T_amb := by
    rw [div_eq_mul_inv]; exact mul_nonneg hQ_nn (le_of_lt (inv_pos hTamb))
  exact ⟨⟨hQ_nn, hQ_pos_of_v1⟩, ⟨h_diff_w, h_welec_le⟩,
         electrothermal_step_energy_balance h_thermal,
         ⟨hdS_nn, fun hv1 => div_pos (hQ_pos_of_v1 hv1) hTamb⟩⟩

/-- **Theorem 89.11 (`N_comb`-Finger Interdigitated MEMS Comb-Drive Linear Area & Power Scaling)**:
    Connecting `N_comb > 0` identical interdigitated MEMS comb-finger variable capacitors `[C_min, C_max]`
    (`0 < C_min < C_max`, per-finger parasitic `C_par ≥ 0`) in parallel:
    1. Multiplies total maximum capacitance `C_max_arr = ∑_{i < N_comb} C_max = N_comb * C_max`,
       minimum capacitance `C_min_arr = N_comb * C_min`, and capacitance swing
       `C_max_arr - C_min_arr = N_comb * (C_max - C_min) > 0` strictly linearly,
    2. Preserves dimensionless Bennet Doubler voltage gain `m89_bennet_plate_gain` AND optimal HV bus
       potential `m89_optimal_hv_bus` invariantly (`V_high_opt(array) = V_high_opt(single finger)`),
    3. Scales 4-stroke rectangular cycle energy, maximum cycle energy, and Constant-Voltage cycle energy
       strictly linearly by `N_comb`! -/
theorem invented_m89_n_finger_interdigitated_comb_drive_linear_area_scaling
    {C_max C_min C_par V_low V_high : F} {N_comb : Nat}
    (hN : 0 < N_comb)
    (hCmin : (0 : F) < C_min) (h_swing : C_min < C_max) (hCpar : (0 : F) ≤ C_par) :
    let Nf : F := m89_natCast N_comb
    let C_max_arr := finSum N_comb (fun _ => C_max)
    let C_min_arr := finSum N_comb (fun _ => C_min)
    let C_par_arr := Nf * C_par
    (C_max_arr = Nf * C_max ∧
      C_min_arr = Nf * C_min ∧
      C_max_arr - C_min_arr = Nf * (C_max - C_min) ∧
      (0 : F) < C_max_arr - C_min_arr) ∧
    (m89_bennet_plate_gain C_max_arr C_min_arr C_par_arr =
        m89_bennet_plate_gain C_max C_min C_par ∧
      m89_optimal_hv_bus C_max_arr C_min_arr V_low =
        m89_optimal_hv_bus C_max C_min V_low) ∧
    (m89_qv_rect_cycle_energy C_max_arr C_min_arr V_low V_high =
        Nf * m89_qv_rect_cycle_energy C_max C_min V_low V_high ∧
      m89_max_qv_cycle_energy C_max_arr C_min_arr V_low =
        Nf * m89_max_qv_cycle_energy C_max C_min V_low ∧
      m89_cv_cycle_energy C_max_arr C_min_arr V_low =
        Nf * m89_cv_cycle_energy C_max C_min V_low) := by
  dsimp only
  let Nf : F := m89_natCast N_comb
  have hNf_pos : (0 : F) < Nf := m89_natCast_pos_of_pos hN
  have h_cmax_arr : finSum N_comb (fun _ => C_max) = Nf * C_max := m89_finSum_const N_comb C_max
  have h_cmin_arr : finSum N_comb (fun _ => C_min) = Nf * C_min := m89_finSum_const N_comb C_min
  have h_swing_arr : finSum N_comb (fun _ => C_max) - finSum N_comb (fun _ => C_min) =
      Nf * (C_max - C_min) := by rw [h_cmax_arr, h_cmin_arr, ← mul_sub]
  have h_swing_arr_pos : (0 : F) < finSum N_comb (fun _ => C_max) - finSum N_comb (fun _ => C_min) := by
    rw [h_swing_arr]; exact OrderedField.mul_pos hNf_pos (sub_pos_of_lt h_swing)
  have hCmin_tot : (0 : F) < C_min + C_par := add_pos_of_pos_of_nonneg hCmin hCpar
  have h_den1 : 2 * (C_min + C_par) ≠ 0 := ne_of_gt (OrderedField.mul_pos two_pos hCmin_tot)
  have h_denN : 2 * (Nf * C_min + Nf * C_par) ≠ 0 := by
    rw [← mul_add Nf C_min C_par]
    exact ne_of_gt (OrderedField.mul_pos two_pos (OrderedField.mul_pos hNf_pos hCmin_tot))
  have h_gain_inv :
      m89_bennet_plate_gain (finSum N_comb (fun _ => C_max))
        (finSum N_comb (fun _ => C_min)) (Nf * C_par) =
      m89_bennet_plate_gain C_max C_min C_par := by
    rw [h_cmax_arr, h_cmin_arr]; unfold m89_bennet_plate_gain
    apply (m89_div_eq_div_iff h_denN h_den1).mpr
    rw [← mul_add Nf C_max C_par, ← mul_add Nf C_min C_par,
        mul_assoc Nf (C_max + C_par) (2 * (C_min + C_par)),
        mul_comm 2 (Nf * (C_min + C_par)), mul_assoc Nf (C_min + C_par) 2,
        ← mul_assoc (C_max + C_par) Nf ((C_min + C_par) * 2), mul_comm (C_max + C_par) Nf,
        mul_assoc Nf (C_max + C_par) ((C_min + C_par) * 2), mul_comm (C_min + C_par) 2]
  have h2C_ne : 2 * C_min ≠ 0 := ne_of_gt (OrderedField.mul_pos two_pos hCmin)
  have h2NC_ne : 2 * (Nf * C_min) ≠ 0 :=
    ne_of_gt (OrderedField.mul_pos two_pos (OrderedField.mul_pos hNf_pos hCmin))
  have h_opt_inv :
      m89_optimal_hv_bus (finSum N_comb (fun _ => C_max)) (finSum N_comb (fun _ => C_min)) V_low =
        m89_optimal_hv_bus C_max C_min V_low := by
    rw [h_cmax_arr, h_cmin_arr]; unfold m89_optimal_hv_bus
    apply congrArg (fun x => x * V_low)
    apply (m89_div_eq_div_iff h2NC_ne h2C_ne).mpr
    rw [← mul_add Nf C_max C_min, mul_assoc Nf (C_max + C_min) (2 * C_min),
        mul_comm 2 (Nf * C_min), mul_assoc Nf C_min 2,
        ← mul_assoc (C_max + C_min) Nf (C_min * 2), mul_comm (C_max + C_min) Nf,
        mul_assoc Nf (C_max + C_min) (C_min * 2), mul_comm C_min 2]
  have h_qv_scale :
      m89_qv_rect_cycle_energy (finSum N_comb (fun _ => C_max))
        (finSum N_comb (fun _ => C_min)) V_low V_high =
      Nf * m89_qv_rect_cycle_energy C_max C_min V_low V_high := by
    rw [h_cmax_arr, h_cmin_arr]; unfold m89_qv_rect_cycle_energy
    rw [mul_assoc Nf C_max V_low, mul_assoc Nf C_min V_high,
        ← mul_sub Nf (C_max * V_low) (C_min * V_high), mul_assoc Nf _ (V_high - V_low)]
  have h4C_ne : 4 * C_min ≠ 0 := ne_of_gt (OrderedField.mul_pos four_pos hCmin)
  have h4NC_ne : 4 * (Nf * C_min) ≠ 0 :=
    ne_of_gt (OrderedField.mul_pos four_pos (OrderedField.mul_pos hNf_pos hCmin))
  have h_max_scale :
      m89_max_qv_cycle_energy (finSum N_comb (fun _ => C_max))
        (finSum N_comb (fun _ => C_min)) V_low =
      Nf * m89_max_qv_cycle_energy C_max C_min V_low := by
    rw [h_cmax_arr, h_cmin_arr]; unfold m89_max_qv_cycle_energy
    rw [← mul_assoc Nf (sq (C_max - C_min) / (4 * C_min)) (sq V_low)]
    apply congrArg (fun x => x * sq V_low)
    rw [← mul_sub Nf C_max C_min, m89_mul_div_assoc Nf (sq (C_max - C_min)) (4 * C_min)]
    apply (m89_div_eq_div_iff h4NC_ne h4C_ne).mpr
    calc sq (Nf * (C_max - C_min)) * (4 * C_min)
      _ = (Nf * Nf) * (sq (C_max - C_min) * (4 * C_min)) := by
          unfold sq
          rw [mul_mul_mul_comm Nf (C_max - C_min) Nf (C_max - C_min), mul_assoc (Nf * Nf)]
      _ = (Nf * sq (C_max - C_min)) * (Nf * (4 * C_min)) :=
          mul_mul_mul_comm Nf Nf (sq (C_max - C_min)) (4 * C_min)
      _ = (Nf * sq (C_max - C_min)) * (4 * (Nf * C_min)) := by
          rw [← mul_assoc Nf 4 C_min, mul_comm Nf 4, mul_assoc 4 Nf C_min]
  have h_cv_scale :
      m89_cv_cycle_energy (finSum N_comb (fun _ => C_max))
        (finSum N_comb (fun _ => C_min)) V_low =
      Nf * m89_cv_cycle_energy C_max C_min V_low := by
    rw [h_cmax_arr, h_cmin_arr]; unfold m89_cv_cycle_energy
    rw [← mul_sub Nf C_max C_min, mul_assoc Nf (C_max - C_min) (sq V_low), m89_mul_div_assoc]
  exact ⟨⟨h_cmax_arr, h_cmin_arr, h_swing_arr, h_swing_arr_pos⟩,
         ⟨h_gain_inv, h_opt_inv⟩, ⟨h_qv_scale, h_max_scale, h_cv_scale⟩⟩

/-- **Theorem 89.12 (Concrete MEMS `4x` Capacitance-Swing Witness: `1 mV` Stray Seed to `> 100 V` HVDC in `17` Cycles)**:
    For a concrete MEMS variable capacitor with `C_max = 4, C_min = 1` (`4x` capacitance swing):
    1. **Exact Voltage Doubling (`C_par = 0`)**: `C_crit = 2 < 4 = C_max` and single-cycle Bennet gain
       `r_gain = m89_bennet_plate_gain 4 1 0 = 2 > 1` (doubles terminal voltage on EVERY cycle!),
    2. **Parasitic-Loaded Robustness (`C_par = 1`)**: Even with `100%` minimum-capacitance stray pad loading
       (`C_par = C_min = 1`), `C_crit = 3 < 4 = C_max` and `r_gain_par = 5 / 4 > 1` STILL self-excites!
    3. **Millivolt-to-Hundred-Volt Bootstrap (`1 mV → 131.072 V > 100 V` in `17` Cycles)**:
       Starting from a `1 mV` stray contact-potential seed `eps_seed = 1 / 1000`, after just `K = 17`
       vibration cycles (`0.17 s` at `100 Hz`), `V_17 = 2^17 * (1 / 1000) > 100` Volts!
    4. **Steady-State HVDC Harvesting at `V_low = 100 V`**: Optimal HV bus is `V_high_opt = 250 V`
       (`(5 / 2) * 100`), generating `W_net_max = (9 / 4) * sq 100 > 0` per cycle! -/
theorem invented_m89_concrete_mems_4x_capacitance_swing_millivolt_to_hundred_volt_witness :
    let ten : F := 4 + 4 + 2; let hundred : F := ten * ten; let thousand : F := ten * hundred
    let eps_1mV : F := (1 : F) / thousand
    let r_ideal := m89_bennet_plate_gain (4 : F) 1 0; let r_par := m89_bennet_plate_gain (4 : F) 1 1
    (r_ideal = 2 ∧ (1 : F) < r_ideal) ∧
    (r_par = (4 + 1) / 4 ∧ (1 : F) < r_par) ∧
    (hundred < m89_bennet_voltage_seq r_ideal eps_1mV 17) ∧
    (m89_optimal_hv_bus (4 : F) 1 hundred = ((4 + 1) / 2) * hundred ∧
      m89_max_qv_cycle_energy (4 : F) 1 hundred = (sq (3 : F) / 4) * sq hundred ∧
      (0 : F) < m89_max_qv_cycle_energy (4 : F) 1 hundred) := by
  dsimp only
  have h01 : (0 : F) < 1 := OrderedField.zero_lt_one
  have h31 : (3 : F) + 1 = 4 := m89_three_add_one
  have h10_pos : (0 : F) < (4 : F) + 4 + 2 := add_pos (add_pos four_pos four_pos) two_pos
  have h100_pos : (0 : F) < ((4 : F) + 4 + 2) * ((4 : F) + 4 + 2) :=
    OrderedField.mul_pos h10_pos h10_pos
  have h1000_pos : (0 : F) < ((4 : F) + 4 + 2) * (((4 : F) + 4 + 2) * ((4 : F) + 4 + 2)) :=
    OrderedField.mul_pos h10_pos h100_pos
  have h_r_ideal : m89_bennet_plate_gain (4 : F) 1 0 = 2 := by
    unfold m89_bennet_plate_gain; rw [add_zero, add_zero, mul_one]
    apply eq_of_mul_right_cancel two_ne_zero; rw [div_mul_cancel _ two_ne_zero, m89_two_mul_two]
  have h_1_lt_2 : (1 : F) < 2 := by
    have h := OrderedField.add_lt_add_left h01 (1 : F); rw [add_zero] at h; exact h
  have h_r_par : m89_bennet_plate_gain (4 : F) 1 1 = (4 + 1) / 4 := by
    unfold m89_bennet_plate_gain
    have h11 : (1 : F) + 1 = 2 := rfl
    rw [h11, m89_two_mul_two]
  have h_r_par_gt1 : (1 : F) < m89_bennet_plate_gain (4 : F) 1 1 := by
    rw [h_r_par]; apply (m89_one_lt_div_iff_of_pos four_pos).mpr
    have h := OrderedField.add_lt_add_left h01 (4 : F); rw [add_zero] at h; exact h
  have h10_eq : ((4 : F) + 4 + 2) = 2 * (4 + 1) := by rw [mul_add 2 4 1, mul_one, m89_two_mul 4]
  have hp2 : m89_pow (2 : F) 2 = 4 := by show (2 : F) * (2 * 1) = 4; rw [mul_one, m89_two_mul_two]
  have h_p3 : m89_pow (2 : F) 3 = 4 + 4 := by
    show (2 : F) * (2 * (2 * 1)) = 4 + 4; rw [mul_one, m89_two_mul_two, m89_two_mul 4]
  have h_p7 : m89_pow (2 : F) 7 = 4 * (4 * (4 + 4)) := by
    have h7 : (7 : Nat) = 2 + (2 + 3) := rfl
    rw [h7, m89_pow_add 2 2 (2 + 3), m89_pow_add 2 2 3, hp2, h_p3]
  have h16 : (4 : F) * 4 = (4 + 3) + (4 + (4 + 1)) := by
    have h4_split : (4 : F) + 4 = 4 + (3 + 1) := congrArg (fun x => (4 : F) + x) h31.symm
    calc (4 : F) * 4
      _ = 4 * 2 + 4 * 2 := mul_add 4 2 2
      _ = (4 + 4) + (4 + 4) := by rw [mul_comm 4 2, m89_two_mul 4]
      _ = (4 + (3 + 1)) + (4 + 4) := congrArg (fun x => x + ((4 : F) + 4)) h4_split
      _ = ((4 + 3) + 1) + (4 + 4) := by rw [← add_assoc 4 3 1]
      _ = (4 + 3) + (1 + (4 + 4)) := add_assoc (4 + 3) 1 (4 + 4)
      _ = (4 + 3) + (4 + (4 + 1)) := by
          rw [← add_assoc 1 4 4, add_comm 1 4, add_assoc 4 1 4, add_comm 1 4]
  have h_32_sub_25 : (4 : F) * (4 + 4) - (4 + 1) * (4 + 1) = 4 + 3 := by
    rw [mul_add 4 4 4, add_mul 4 1 (4 + 1), one_mul, mul_add 4 4 1, mul_one,
        add_assoc (4 * 4) 4 (4 + 1), sub_eq_add_neg (4 * 4 + 4 * 4) ((4 * 4) + (4 + (4 + 1))),
        neg_add, ← add_assoc (4 * 4 + 4 * 4) (-(4 * 4)) _,
        add_assoc (4 * 4) (4 * 4) (-(4 * 4)), add_neg_cancel, add_zero,
        h16, add_assoc (4 + 3) _ _, add_neg_cancel, add_zero]
  have h100_lt_p7 : ((4 : F) + 4 + 2) * ((4 : F) + 4 + 2) < m89_pow (2 : F) 7 := by
    rw [h10_eq, mul_mul_mul_comm 2 (4 + 1) 2 (4 + 1), m89_two_mul_two, h_p7]
    apply mul_lt_mul_of_pos_left _ four_pos
    apply lt_of_sub_pos; rw [h_32_sub_25]; exact add_pos four_pos three_pos
  have h1000_lt_p10 :
      ((4 : F) + 4 + 2) * (((4 : F) + 4 + 2) * ((4 : F) + 4 + 2)) < m89_pow (2 : F) 10 := by
    have h10_split : (10 : Nat) = 3 + 7 := rfl
    rw [h10_split, m89_pow_add 2 3 7, h_p3, h_p7]
    have h1000_fact : ((4 : F) + 4 + 2) * (((4 : F) + 4 + 2) * ((4 : F) + 4 + 2)) =
        (4 + 4) * ((4 + 1) * ((4 + 1) * (4 + 1))) := by
      rw [h10_eq, mul_mul_mul_comm 2 (4 + 1) 2 (4 + 1),
          mul_mul_mul_comm 2 (4 + 1) (2 * 2) ((4 + 1) * (4 + 1)), m89_two_mul_two, m89_two_mul 4]
    rw [h1000_fact]
    apply mul_lt_mul_of_pos_left _ (add_pos four_pos four_pos)
    apply lt_of_sub_pos
    have h32_eq : (4 : F) * (4 + 4) = (4 + 1) * (4 + 1) + (4 + 3) := by
      rw [← h_32_sub_25, add_comm _ (4 * (4 + 4) - _), sub_add_cancel]
    have h28 : (4 : F) * (4 + 3) = 3 + ((4 + 1) * (4 + 1)) := by
      rw [mul_add 4 4 3, add_mul 4 1 (4 + 1), one_mul, mul_add 4 4 1, mul_one,
          add_comm 3 (4 * 4 + 4 + (4 + 1)), add_assoc (4 * 4) 4 (4 + 1),
          add_assoc (4 * 4) (4 + (4 + 1)) 3]
      apply congrArg (fun x => (4 : F) * 4 + x)
      show (4 : F) * (2 + 1) = (4 + (4 + 1)) + 3
      rw [mul_add 4 2 1, mul_one, mul_comm 4 2, m89_two_mul 4]
      have h4_13 : (4 : F) = 1 + 3 := by rw [add_comm 1 3, h31]
      calc (4 : F) + 4 + 4
        _ = (4 + 4) + (1 + 3) := congrArg (fun x => (4 : F) + 4 + x) h4_13
        _ = (4 + (4 + 1)) + 3 := by rw [← add_assoc (4 + 4) 1 3, add_assoc 4 4 1]
    have h128_sub_125 : (4 : F) * (4 * (4 + 4)) - (4 + 1) * ((4 + 1) * (4 + 1)) = 3 := by
      rw [h32_eq, mul_add 4 ((4 + 1) * (4 + 1)) (4 + 3), add_mul 4 1 ((4 + 1) * (4 + 1)),
          one_mul, sub_eq_add_neg, neg_add, add_comm (4 * ((4 + 1) * (4 + 1))) (4 * (4 + 3)),
          ← add_assoc (4 * (4 + 3) + 4 * ((4 + 1) * (4 + 1))) (-(4 * ((4 + 1) * (4 + 1)))) _,
          add_assoc (4 * (4 + 3)) _ _, add_neg_cancel, add_zero,
          h28, add_assoc 3 _ _, add_neg_cancel, add_zero]
    rw [h128_sub_125]; exact three_pos
  have h_bootstrap_17 :
      ((4 : F) + 4 + 2) * ((4 : F) + 4 + 2) <
        m89_bennet_voltage_seq (m89_bennet_plate_gain (4 : F) 1 0)
          ((1 : F) / (((4 : F) + 4 + 2) * (((4 : F) + 4 + 2) * ((4 : F) + 4 + 2)))) 17 := by
    rw [h_r_ideal, m89_bennet_voltage_seq_closed_form]
    let H := ((4 : F) + 4 + 2) * ((4 : F) + 4 + 2)
    let T := ((4 : F) + 4 + 2) * H
    have h_mul_form : m89_pow (2 : F) 17 * ((1 : F) / T) = m89_pow (2 : F) 17 / T := by
      rw [m89_mul_div_assoc, mul_one]
    rw [h_mul_form]; apply (m89_lt_div_iff_of_pos h1000_pos).mpr
    have h17_split : (17 : Nat) = 7 + 10 := rfl
    rw [h17_split, m89_pow_add 2 7 10]
    exact OrderedField.lt_trans
      (mul_lt_mul_of_pos_right h100_lt_p7 h1000_pos)
      (mul_lt_mul_of_pos_left h1000_lt_p10 (m89_pow_pos two_pos 7))
  have h_vopt_100 :
      m89_optimal_hv_bus (4 : F) 1 (((4 : F) + 4 + 2) * ((4 : F) + 4 + 2)) =
        ((4 + 1) / 2) * (((4 : F) + 4 + 2) * ((4 : F) + 4 + 2)) := by
    unfold m89_optimal_hv_bus; rw [mul_one]
  have h4_sub_1 : (4 : F) - 1 = 3 := by rw [← h31, add_sub_cancel]
  have h_wmax_100 :
      m89_max_qv_cycle_energy (4 : F) 1 (((4 : F) + 4 + 2) * ((4 : F) + 4 + 2)) =
        (sq (3 : F) / 4) * sq (((4 : F) + 4 + 2) * ((4 : F) + 4 + 2)) := by
    unfold m89_max_qv_cycle_energy; rw [h4_sub_1, mul_one]
  have h_wmax_pos :
      (0 : F) < m89_max_qv_cycle_energy (4 : F) 1 (((4 : F) + 4 + 2) * ((4 : F) + 4 + 2)) := by
    rw [h_wmax_100]
    exact OrderedField.mul_pos
      (div_pos (sq_pos_of_ne_zero (ne_of_gt three_pos)) four_pos)
      (sq_pos_of_ne_zero (ne_of_gt h100_pos))
  exact ⟨⟨h_r_ideal, by rw [h_r_ideal]; exact h_1_lt_2⟩,
         ⟨h_r_par, h_r_par_gt1⟩, h_bootstrap_17,
         ⟨h_vopt_100, h_wmax_100, h_wmax_pos⟩⟩

end ParametricVariableCapacitanceElectrostaticBennetDoublerHarvesterModule
