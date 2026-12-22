/-! ## Module 125: MHz High-Frequency Proximity & Air-Gap Fringing-Loss Reversal — Adding Copper Increases Loss Paradox, `G`-Micro-Gap `1/G` Loss Collapse, Interleaved `P-S-P-S` MMF Reset, & Transposed Litz Equalization (`Init`-Only, Zero `Classical.choice`) -/

section HighFrequencyProximityFringingReversalAndTransposedLitzModule

variable {F : Type u} [OrderedField F]

/-! ### 125.0 Foundational Natural-Embedding, Square, & Constant-Sum Helpers -/

/-- Canonical embedding of `Nat` into any `OrderedField F` (`0 ↦ 0`, `n + 1 ↦ n_F + 1`). -/
def m125_nat_to_f : Nat → F
  | 0 => 0
  | n + 1 => m125_nat_to_f n + 1

/-- **Theorem 125.1 (`m125_three_ne_zero`)**: `(3 : F) ≠ 0` in any `OrderedField F`. -/
private theorem m125_three_ne_zero : (3 : F) ≠ 0 :=
  ne_of_gt three_pos

/-- **Theorem 125.2 (`m125_nat_to_f_add`)**: Additive and multiplicative semiring homomorphism of `m125_nat_to_f`. -/
theorem m125_nat_to_f_add (a b : Nat) :
    ((m125_nat_to_f (a + b) : F) = m125_nat_to_f a + m125_nat_to_f b) ∧
    ((m125_nat_to_f (a * b) : F) = m125_nat_to_f a * m125_nat_to_f b) := by
  have h_add : ∀ (x y : Nat), (m125_nat_to_f (x + y) : F) = m125_nat_to_f x + m125_nat_to_f y := by
    intro x y
    induction y with
    | zero => exact (add_zero (m125_nat_to_f x)).symm
    | succ k ih =>
      show (m125_nat_to_f (x + k) : F) + 1 = m125_nat_to_f x + (m125_nat_to_f k + 1)
      rw [ih, add_assoc]
  have h_mul : ∀ (y : Nat), (m125_nat_to_f (a * y) : F) = m125_nat_to_f a * m125_nat_to_f y := by
    intro y
    induction y with
    | zero =>
      show (0 : F) = m125_nat_to_f a * 0
      exact (mul_zero _).symm
    | succ k ih =>
      show (m125_nat_to_f (a * k + a) : F) = m125_nat_to_f a * (m125_nat_to_f k + 1)
      rw [h_add (a * k) a, ih, mul_add, mul_one]
  exact ⟨h_add a b, h_mul b⟩

/-- **Theorem 125.3 (`m125_nat_to_f_pos_of_succ`)**: Every positive natural embeds as strictly positive in `F`. -/
theorem m125_nat_to_f_pos_of_succ : ∀ (n : Nat), (0 : F) < m125_nat_to_f (n + 1)
  | 0 => by
    show (0 : F) < 0 + 1
    rw [zero_add]
    exact OrderedField.zero_lt_one
  | n + 1 =>
    add_pos (m125_nat_to_f_pos_of_succ n) OrderedField.zero_lt_one

/-- **Theorem 125.4 (`m125_sq_mul`)**: Multiplicativity of `sq`: `sq (a * b) = sq a * sq b`. -/
private theorem m125_sq_mul (a b : F) : sq (a * b) = sq a * sq b := by
  unfold sq
  exact mul_mul_mul_comm a b a b

/-- **Theorem 125.5 (`m125_sq_div`)**: Quotient rule for `sq`: `sq (a / b) = sq a / sq b` for `b ≠ 0`. -/
private theorem m125_sq_div (a : F) {b : F} (hb : b ≠ 0) : sq (a / b) = sq a / sq b := by
  have hbsq : sq b ≠ 0 := mul_ne_zero hb hb
  apply eq_of_mul_right_cancel hbsq
  rw [div_mul_cancel _ hbsq]
  unfold sq
  rw [mul_mul_mul_comm (a / b) (a / b) b b, div_mul_cancel a hb]

/-- **Theorem 125.6 (`m125_finSum_const`)**: Summing a constant `c` over `Fin M` yields `m125_nat_to_f M * c`. -/
theorem m125_finSum_const : ∀ (M : Nat) (c : F),
    finSum M (fun _ => c) = (m125_nat_to_f M : F) * c
  | 0, c => (zero_mul c).symm
  | n + 1, c => by
    show finSum n (fun _ => c) + c = (m125_nat_to_f n + 1) * c
    rw [m125_finSum_const n c, add_mul, one_mul]

/-! ### 125.1 Dowell Multilayer Proximity-Factor Cubic Explosion (`∝ M³`) -/

/-- Normalized Dowell high-frequency proximity-loss factor `4 k² - 4 k + 1` for `1`-indexed layer `k`
    where boundary MMF builds from `(k - 1) I` to `k I`. -/
def m125_dowell_layer_factor (k : F) : F :=
  (4 * sq k - 4 * k) + 1

/-- Total normalized proximity-loss factor summed across `M_layers` non-interleaved layers (`k = 1, ..., M_layers`). -/
def m125_multilayer_proximity_sum (M_layers : Nat) : F :=
  finSum M_layers (fun i => m125_dowell_layer_factor (m125_nat_to_f (i.val + 1)))

/-- **Theorem 125.7 (`m125_dowell_layer_factor_eq_odd_sq`)**:
    Across layer `k` where MMF rises from `(k - 1) I` to `k I`, `(4 k² - 4 k + 1) = sq (2 k - 1)`,
    and the squared boundary-MMF sum `sq ((k - 1) I + k I)` equals `sq I * m125_dowell_layer_factor k`. -/
theorem m125_dowell_layer_factor_eq_odd_sq (k I : F) :
    (m125_dowell_layer_factor k = sq (2 * k - 1)) ∧
    (sq ((k - 1) * I + k * I) = sq I * m125_dowell_layer_factor k) := by
  have h22 : (2 : F) * 2 = 4 := by
    show ((1 : F) + 1) * 2 = 4
    rw [add_mul, one_mul]
    rfl
  have h_fac : m125_dowell_layer_factor k = sq (2 * k - 1) := by
    unfold m125_dowell_layer_factor sq
    calc (4 * (k * k) - 4 * k) + 1
      _ = ((2 * k) * (2 * k) - (2 * k + 2 * k)) + 1 := by
          have hk4 : 4 * (k * k) = (2 * k) * (2 * k) := by
            rw [mul_mul_mul_comm 2 k 2 k, h22]
          have h2k : 4 * k = 2 * k + 2 * k := by
            show ((2 : F) + 2) * k = 2 * k + 2 * k
            exact add_mul 2 2 k
          rw [hk4, h2k]
      _ = ((2 * k) * (2 * k) - 2 * k) - (2 * k - 1) := by
          rw [sub_eq_add_neg (2 * k * (2 * k)) (2 * k + 2 * k),
              neg_add (2 * k) (2 * k),
              ← add_assoc (2 * k * (2 * k)) (-(2 * k)) (-(2 * k)),
              ← sub_eq_add_neg (2 * k * (2 * k)) (2 * k),
              add_assoc (2 * k * (2 * k) - 2 * k) (-(2 * k)) 1,
              add_comm (-(2 * k)) 1,
              ← sub_eq_add_neg 1 (2 * k),
              ← neg_sub (2 * k) 1,
              ← sub_eq_add_neg]
      _ = (2 * k - 1) * (2 * k - 1) := by
          rw [mul_sub (2 * k - 1) (2 * k) 1,
              sub_mul (2 * k) 1 (2 * k),
              one_mul, mul_one]
  have h_mmf : (k - 1) * I + k * I = I * (2 * k - 1) := by
    rw [← add_mul (k - 1) k I, mul_comm _ I]
    apply congrArg (fun z => I * z)
    rw [sub_eq_add_neg k 1, add_comm k (-1), add_assoc (-1) k k, add_comm (-1) (k + k),
        ← sub_eq_add_neg]
    have hkk : k + k = 2 * k := by
      show k + k = ((1 : F) + 1) * k
      rw [add_mul, one_mul]
    rw [hkk]
  refine ⟨h_fac, ?_⟩
  rw [h_mmf, m125_sq_mul, ← h_fac]

/-- **Theorem 125.8 (`invented_m125_dowell_multilayer_proximity_factor_cubic_sum_explosion_nogo`)**:
    In an `M_layers`-layer non-interleaved transformer winding where MMF builds from `(k - 1) I` to `k I`
    across layer `k`, layer-`k` proximity eddy loss scales with `4 k² - 4 k + 1 = sq (2 k - 1)`, and
    by induction on `M_layers` the total proximity-loss factor across `M_layers` layers equals
    **`M * (4 * sq M - 1) / 3`** (`M = m125_nat_to_f M_layers`), growing cubically `∝ M_layers³` with
    per-layer average `(4 * sq M - 1) / 3` (`21×` per layer at `M_layers = 4`)! -/
theorem invented_m125_dowell_multilayer_proximity_factor_cubic_sum_explosion_nogo
    (M_layers : Nat) :
    let M := (m125_nat_to_f M_layers : F)
    (∀ k : F, m125_dowell_layer_factor k = sq (2 * k - 1)) ∧
    (m125_multilayer_proximity_sum M_layers = (M * (4 * sq M - 1)) / 3) ∧
    (∀ n : Nat,
      let Mn := (m125_nat_to_f (n + 1) : F)
      m125_multilayer_proximity_sum (n + 1) / Mn = (4 * sq Mn - 1) / 3) := by
  dsimp only
  have h22 : (2 : F) * 2 = 4 := by
    show ((1 : F) + 1) * 2 = 4
    rw [add_mul, one_mul]
    rfl
  have h_diff4 : ∀ x : F, 4 * sq x - 1 = (2 * x - 1) * (2 * x + 1) := by
    intro x
    unfold sq
    calc 4 * (x * x) - 1
      _ = (2 * x) * (2 * x) - 1 := by rw [mul_mul_mul_comm 2 x 2 x, h22]
      _ = ((2 * x) * (2 * x) - 2 * x) + (2 * x - 1) := by
          rw [sub_add_sub_cancel ((2 * x) * (2 * x)) (2 * x) 1]
      _ = (2 * x - 1) * (2 * x) + (2 * x - 1) * 1 := by
          rw [sub_mul (2 * x) 1 (2 * x), one_mul, mul_one]
      _ = (2 * x - 1) * (2 * x + 1) := (mul_add (2 * x - 1) (2 * x) 1).symm
  have h_ind : ∀ m : Nat,
      m125_multilayer_proximity_sum m =
      ((m125_nat_to_f m : F) * (4 * sq (m125_nat_to_f m) - 1)) / 3 := by
    intro m
    induction m with
    | zero =>
      show (0 : F) = ((0 : F) * (4 * sq (0 : F) - 1)) / 3
      rw [zero_mul, div_eq_mul_inv, zero_mul]
    | succ n ih =>
      let M : F := m125_nat_to_f n
      have h_step_sum :
          m125_multilayer_proximity_sum (n + 1) =
          m125_multilayer_proximity_sum n + m125_dowell_layer_factor (M + 1) := rfl
      rw [h_step_sum, ih]
      show ((M * (4 * sq M - 1)) / 3) + m125_dowell_layer_factor (M + 1) =
           (((M + 1) * (4 * sq (M + 1) - 1)) / 3)
      rw [(m125_dowell_layer_factor_eq_odd_sq (M + 1) 1).1]
      have h_odd : 2 * (M + 1) - 1 = 2 * M + 1 := by
        have h2_11 : 2 * M + 2 = (2 * M + 1) + 1 := by
          show 2 * M + ((1 : F) + 1) = (2 * M + 1) + 1
          rw [← add_assoc]
        rw [mul_add 2 M 1, mul_one, h2_11, add_sub_cancel]
      have h_odd3 : 2 * (M + 1) + 1 = 2 * M + 3 := by
        rw [mul_add 2 M 1, mul_one, add_assoc (2 * M) 2 1]
        rfl
      rw [h_odd]
      apply eq_of_mul_right_cancel m125_three_ne_zero
      rw [add_mul, div_mul_cancel _ m125_three_ne_zero, div_mul_cancel _ m125_three_ne_zero,
          h_diff4 M, h_diff4 (M + 1), h_odd, h_odd3]
      unfold sq
      have h_quad : M * (2 * M - 1) + (2 * M + 1) * 3 = (M + 1) * (2 * M + 3) := by
        have h2m : 2 * M = M + M := by
          show ((1 : F) + 1) * M = M + M
          rw [add_mul, one_mul]
        have h3_split : M * 3 = 2 * M + M := by
          show M * ((2 : F) + 1) = 2 * M + M
          rw [mul_add, mul_one, mul_comm M 2]
        have h6m : (2 * M) * 3 - M = M * 3 + 2 * M := by
          rw [h2m, add_mul M M 3, ← h2m]
          calc (M * 3 + M * 3) - M
            _ = (M * 3 + (2 * M + M)) - M := by rw [← h3_split]
            _ = ((M * 3 + 2 * M) + M) - M := by rw [← add_assoc (M * 3) (2 * M) M]
            _ = M * 3 + 2 * M := add_sub_cancel _ M
        calc M * (2 * M - 1) + (2 * M + 1) * 3
          _ = (M * (2 * M) - M) + ((2 * M) * 3 + 3) := by
              rw [mul_sub M (2 * M) 1, mul_one, add_mul (2 * M) 1 3, one_mul]
          _ = M * (2 * M) + (((2 * M) * 3 - M) + 3) := by
              rw [sub_eq_add_neg (M * (2 * M)) M,
                  add_assoc (M * (2 * M)) (-M) ((2 * M) * 3 + 3),
                  ← add_assoc (-M) ((2 * M) * 3) 3,
                  add_comm (-M) ((2 * M) * 3),
                  ← sub_eq_add_neg ((2 * M) * 3) M]
          _ = M * (2 * M) + ((M * 3 + 2 * M) + 3) := by rw [h6m]
          _ = (M * (2 * M) + M * 3) + (2 * M + 3) := by
              rw [add_assoc (M * 3) (2 * M) 3,
                  ← add_assoc (M * (2 * M)) (M * 3) (2 * M + 3)]
          _ = (M + 1) * (2 * M + 3) := by
              rw [add_mul M 1 (2 * M + 3), one_mul, mul_add M (2 * M) 3]
      calc M * ((2 * M - 1) * (2 * M + 1)) + ((2 * M + 1) * (2 * M + 1)) * 3
        _ = (2 * M + 1) * (M * (2 * M - 1)) + (2 * M + 1) * ((2 * M + 1) * 3) := by
            rw [← mul_assoc M (2 * M - 1) (2 * M + 1), mul_comm (M * (2 * M - 1)) (2 * M + 1),
                mul_assoc (2 * M + 1) (2 * M + 1) 3]
        _ = (2 * M + 1) * (M * (2 * M - 1) + (2 * M + 1) * 3) :=
            (mul_add (2 * M + 1) _ _).symm
        _ = (2 * M + 1) * ((M + 1) * (2 * M + 3)) := by rw [h_quad]
        _ = (M + 1) * ((2 * M + 1) * (2 * M + 3)) := by
            rw [← mul_assoc (2 * M + 1) (M + 1) (2 * M + 3),
                mul_comm (2 * M + 1) (M + 1),
                mul_assoc (M + 1) (2 * M + 1) (2 * M + 3)]
  refine ⟨fun k => (m125_dowell_layer_factor_eq_odd_sq k 1).1, h_ind M_layers, ?_⟩
  intro n
  let Mn : F := m125_nat_to_f (n + 1)
  have hMn_ne : Mn ≠ 0 := ne_of_gt (m125_nat_to_f_pos_of_succ n)
  rw [h_ind (n + 1)]
  apply eq_of_mul_right_cancel hMn_ne
  rw [div_mul_cancel _ hMn_ne]
  apply eq_of_mul_right_cancel m125_three_ne_zero
  rw [div_mul_cancel _ m125_three_ne_zero,
      mul_comm ((4 * sq Mn - 1) / 3) Mn,
      mul_assoc Mn ((4 * sq Mn - 1) / 3) 3,
      div_mul_cancel _ m125_three_ne_zero]

/-! ### 125.2 The "More Copper Runs Hotter" High-Frequency Thick-Foil Paradox -/

/-- High-frequency planar foil AC resistance model `R_ac(h) = R_0 / h + K_eddy * h³`,
    superposing `1/h` DC resistance and `h³` proximity eddy-current resistance. -/
def m125_foil_ac_resistance (R_0 K_eddy h : F) : F :=
  R_0 / h + K_eddy * (h * sq h)

/-- **Theorem 125.9 (`m125_foil_ac_resistance_doubling_diff`)**:
    Doubling copper foil thickness from `h` to `2 h` (`h ≠ 0`) shifts total AC resistance by the exact identity
    `R_ac(2 h) - R_ac(h) = ((7 * K_eddy * sq (sq h)) - (R_0 / 2)) / h` (`7 = 4 + 3`). -/
theorem m125_foil_ac_resistance_doubling_diff (R_0 K_eddy : F) {h : F} (hh : h ≠ 0) :
    m125_foil_ac_resistance R_0 K_eddy (2 * h) - m125_foil_ac_resistance R_0 K_eddy h =
    (((4 + 3 : F) * K_eddy * sq (sq h)) - (R_0 / 2)) / h := by
  unfold m125_foil_ac_resistance
  apply eq_of_mul_right_cancel hh
  rw [div_mul_cancel _ hh, sub_mul, add_mul, add_mul, div_mul_cancel R_0 hh]
  have h2h_ne : 2 * h ≠ 0 := mul_ne_zero two_ne_zero hh
  have h_dc : (R_0 / (2 * h)) * h = R_0 / 2 := by
    apply eq_of_mul_right_cancel two_ne_zero
    rw [div_mul_cancel _ two_ne_zero, mul_assoc (R_0 / (2 * h)) h 2,
        mul_comm h 2, div_mul_cancel _ h2h_ne]
  have h22 : (2 : F) * 2 = 4 := by
    show ((1 : F) + 1) * 2 = 4
    rw [add_mul, one_mul]
    rfl
  have h31_eq_4 : (3 : F) + 1 = 4 := add_assoc 2 1 1
  have h24 : (2 : F) * 4 = (4 + 3 : F) + 1 := by
    calc (2 : F) * 4
      _ = (4 : F) + 4 := by
          show ((1 : F) + 1) * 4 = 4 + 4
          rw [add_mul, one_mul]
      _ = (4 : F) + (3 + 1) := by rw [← h31_eq_4]
      _ = (4 + 3 : F) + 1 := (add_assoc 4 3 1).symm
  have h_h4 : (h * sq h) * h = sq (sq h) := by
    unfold sq
    rw [← mul_assoc h h h, mul_assoc (h * h) h h]
  have h_cube2 : (2 * h) * sq (2 * h) = ((4 + 3 : F) + 1) * (h * sq h) := by
    rw [m125_sq_mul 2 h]
    unfold sq
    rw [h22, mul_mul_mul_comm 2 h 4 (h * h), h24]
  rw [h_dc, h_cube2,
      ← mul_assoc K_eddy ((4 + 3 : F) + 1) (h * sq h),
      mul_comm K_eddy ((4 + 3 : F) + 1),
      mul_assoc ((4 + 3 : F) + 1) K_eddy (h * sq h),
      mul_assoc ((4 + 3 : F) + 1) (K_eddy * (h * sq h)) h,
      mul_assoc K_eddy (h * sq h) h, h_h4,
      add_mul (4 + 3 : F) 1 (K_eddy * sq (sq h)), one_mul,
      ← mul_assoc (4 + 3 : F) K_eddy (sq (sq h))]
  have hR0 : R_0 = R_0 / 2 + R_0 / 2 := by
    apply eq_of_mul_right_cancel two_ne_zero
    rw [add_mul, div_mul_cancel _ two_ne_zero]
    show R_0 * ((1 : F) + 1) = R_0 + R_0
    rw [mul_add, mul_one]
  let A := ((4 + 3 : F) * K_eddy) * sq (sq h)
  let B := K_eddy * sq (sq h)
  let C := R_0 / 2
  show (C + (A + B)) - (R_0 + B) = A - C
  rw [hR0,
      sub_eq_add_neg (C + (A + B)) ((C + C) + B),
      neg_add (C + C) B, neg_add C C,
      add_add_add_comm C (A + B) (-C + -C) (-B),
      ← add_assoc C (-C) (-C), add_neg_cancel, zero_add,
      add_assoc A B (-B), add_neg_cancel, add_zero,
      add_comm (-C) A, ← sub_eq_add_neg]

/-- **Theorem 125.10 (`m125_foil_optimal_thickness_exact_quartic_sos_global_minimum`)**:
    Calculus-Free Sum-of-Squares Optimal Foil Thickness Theorem: whenever `h_opt > 0` satisfies
    `sq (sq h_opt) = R_0 / (3 * K_eddy)` (`K_eddy > 0`), for EVERY foil thickness `h > 0`:
    `R_ac(h) - R_ac(h_opt) = (K_eddy * sq (h - h_opt) * (sq (h + h_opt) + 2 * sq h_opt)) / h ≥ 0`,
    with strict minimum `R_ac(h_opt) < R_ac(h)` whenever `h ≠ h_opt`! -/
theorem m125_foil_optimal_thickness_exact_quartic_sos_global_minimum
    {R_0 K_eddy h_opt h : F}
    (hK : (0 : F) < K_eddy) (hhopt : (0 : F) < h_opt) (hh : (0 : F) < h)
    (h_opt_eq : sq (sq h_opt) = R_0 / (3 * K_eddy)) :
    let sos_num := K_eddy * (sq (h - h_opt) * (sq (h + h_opt) + 2 * sq h_opt))
    (m125_foil_ac_resistance R_0 K_eddy h - m125_foil_ac_resistance R_0 K_eddy h_opt =
      sos_num / h) ∧
    (m125_foil_ac_resistance R_0 K_eddy h_opt ≤ m125_foil_ac_resistance R_0 K_eddy h) ∧
    (h ≠ h_opt →
      m125_foil_ac_resistance R_0 K_eddy h_opt < m125_foil_ac_resistance R_0 K_eddy h) := by
  dsimp only
  have h3K_ne : 3 * K_eddy ≠ 0 := mul_ne_zero m125_three_ne_zero (ne_of_gt hK)
  have hR0_val : R_0 = (3 * K_eddy) * sq (sq h_opt) := by
    calc R_0
      _ = (R_0 / (3 * K_eddy)) * (3 * K_eddy) := (div_mul_cancel R_0 h3K_ne).symm
      _ = sq (sq h_opt) * (3 * K_eddy) := by rw [← h_opt_eq]
      _ = (3 * K_eddy) * sq (sq h_opt) := mul_comm _ _
  have hh_ne : h ≠ 0 := ne_of_gt hh
  have hhopt_ne : h_opt ≠ 0 := ne_of_gt hhopt
  have h_opt_rac : m125_foil_ac_resistance R_0 K_eddy h_opt = 4 * (K_eddy * (h_opt * sq h_opt)) := by
    unfold m125_foil_ac_resistance
    rw [hR0_val]
    have h_q : sq (sq h_opt) = (h_opt * sq h_opt) * h_opt := by
      unfold sq
      rw [← mul_assoc (h_opt * h_opt) h_opt h_opt, mul_assoc h_opt h_opt h_opt]
    rw [h_q, ← mul_assoc (3 * K_eddy) (h_opt * sq h_opt) h_opt,
        mul_div_cancel_right _ hhopt_ne,
        mul_assoc 3 K_eddy (h_opt * sq h_opt)]
    have h31 : (3 : F) + 1 = 4 := add_assoc 2 1 1
    calc 3 * (K_eddy * (h_opt * sq h_opt)) + K_eddy * (h_opt * sq h_opt)
      _ = (3 + 1) * (K_eddy * (h_opt * sq h_opt)) := by
          rw [add_mul 3 1 _, one_mul]
      _ = 4 * (K_eddy * (h_opt * sq h_opt)) := by rw [h31]
  have h_quartic :
      sq (h - h_opt) * (sq (h + h_opt) + 2 * sq h_opt) =
      (3 * sq (sq h_opt) + sq (sq h)) - 4 * ((h_opt * sq h_opt) * h) := by
    have h_ds : (h - h_opt) * (h + h_opt) = sq h - sq h_opt := by
      unfold sq
      rw [mul_add (h - h_opt) h h_opt, sub_mul h h_opt h, sub_mul h h_opt h_opt,
          mul_comm h_opt h, sub_add_sub_cancel (h * h) (h * h_opt) (h_opt * h_opt)]
    have h_p1 : sq (h - h_opt) * sq (h + h_opt) =
        (sq (sq h) + sq (sq h_opt)) - 2 * (sq h * sq h_opt) := by
      rw [← m125_sq_mul (h - h_opt) (h + h_opt), h_ds]
      unfold sq
      let X := h * h
      let Y := h_opt * h_opt
      show (X - Y) * (X - Y) = (X * X + Y * Y) - 2 * (X * Y)
      rw [mul_sub (X - Y) X Y, sub_mul X Y X, sub_mul X Y Y, mul_comm Y X]
      have h2xy : 2 * (X * Y) = X * Y + X * Y := by
        show ((1 : F) + 1) * (X * Y) = X * Y + X * Y
        rw [add_mul, one_mul]
      rw [h2xy,
          sub_eq_add_neg (X * X - X * Y) (X * Y - Y * Y),
          neg_sub (X * Y) (Y * Y),
          sub_eq_add_neg (X * X) (X * Y),
          sub_eq_add_neg (Y * Y) (X * Y),
          add_add_add_comm (X * X) (-(X * Y)) (Y * Y) (-(X * Y)),
          ← neg_add (X * Y) (X * Y),
          ← sub_eq_add_neg]
    have h_p2 : sq (h - h_opt) * (2 * sq h_opt) =
        (2 * (sq h * sq h_opt) + 2 * sq (sq h_opt)) - 4 * ((h_opt * sq h_opt) * h) := by
      have h_d2 : sq (h - h_opt) = (sq h + sq h_opt) - 2 * (h * h_opt) := by
        unfold sq
        rw [mul_sub (h - h_opt) h h_opt, sub_mul h h_opt h, sub_mul h h_opt h_opt,
            mul_comm h_opt h]
        have h2 : 2 * (h * h_opt) = h * h_opt + h * h_opt := by
          show ((1 : F) + 1) * (h * h_opt) = _
          rw [add_mul, one_mul]
        rw [h2,
            sub_eq_add_neg (h * h - h * h_opt) (h * h_opt - h_opt * h_opt),
            neg_sub (h * h_opt) (h_opt * h_opt),
            sub_eq_add_neg (h * h) (h * h_opt),
            sub_eq_add_neg (h_opt * h_opt) (h * h_opt),
            add_add_add_comm (h * h) (-(h * h_opt)) (h_opt * h_opt) (-(h * h_opt)),
            ← neg_add (h * h_opt) (h * h_opt),
            ← sub_eq_add_neg]
      rw [h_d2, sub_mul (sq h + sq h_opt) (2 * (h * h_opt)) (2 * sq h_opt),
          add_mul (sq h) (sq h_opt) (2 * sq h_opt)]
      have ht1 : sq h * (2 * sq h_opt) = 2 * (sq h * sq h_opt) := by
        rw [← mul_assoc (sq h) 2 (sq h_opt), mul_comm (sq h) 2, mul_assoc 2 (sq h) (sq h_opt)]
      have ht2 : sq h_opt * (2 * sq h_opt) = 2 * sq (sq h_opt) := by
        unfold sq
        rw [← mul_assoc (h_opt * h_opt) 2 (h_opt * h_opt),
            mul_comm (h_opt * h_opt) 2,
            mul_assoc 2 (h_opt * h_opt) (h_opt * h_opt)]
      have h22 : (2 : F) * 2 = 4 := by
        show ((1 : F) + 1) * 2 = 4
        rw [add_mul, one_mul]
        rfl
      have ht3 : (2 * (h * h_opt)) * (2 * sq h_opt) = 4 * ((h_opt * sq h_opt) * h) := by
        rw [mul_mul_mul_comm 2 (h * h_opt) 2 (sq h_opt), h22,
            mul_comm h h_opt, mul_assoc h_opt h (sq h_opt),
            mul_comm h (sq h_opt), ← mul_assoc h_opt (sq h_opt) h]
      rw [ht1, ht2, ht3]
    rw [mul_add (sq (h - h_opt)) (sq (h + h_opt)) (2 * sq h_opt), h_p1, h_p2]
    let A := sq (sq h)
    let B := sq (sq h_opt)
    let M := 2 * (sq h * sq h_opt)
    let C := 4 * ((h_opt * sq h_opt) * h)
    show ((A + B) - M) + ((M + 2 * B) - C) = (3 * B + A) - C
    have h123 : B + 2 * B = 3 * B := by
      calc B + 2 * B
        _ = 2 * B + 1 * B := by rw [add_comm, one_mul]
        _ = ((2 : F) + 1) * B := (add_mul 2 1 B).symm
        _ = 3 * B := rfl
    rw [sub_eq_add_neg (M + 2 * B) C,
        ← add_assoc ((A + B) - M) (M + 2 * B) (-C),
        ← add_assoc ((A + B) - M) M (2 * B),
        sub_add_cancel (A + B) M,
        add_assoc A B (2 * B), h123, add_comm A (3 * B),
        ← sub_eq_add_neg]
  have h_id :
      m125_foil_ac_resistance R_0 K_eddy h - m125_foil_ac_resistance R_0 K_eddy h_opt =
      (K_eddy * (sq (h - h_opt) * (sq (h + h_opt) + 2 * sq h_opt))) / h := by
    rw [h_opt_rac]
    unfold m125_foil_ac_resistance
    apply eq_of_mul_right_cancel hh_ne
    rw [div_mul_cancel _ hh_ne, sub_mul, add_mul, div_mul_cancel R_0 hh_ne, hR0_val, h_quartic]
    have h_h4 : (h * sq h) * h = sq (sq h) := by
      unfold sq
      rw [← mul_assoc h h h, mul_assoc (h * h) h h]
    rw [mul_assoc K_eddy (h * sq h) h, h_h4,
        mul_sub K_eddy (3 * sq (sq h_opt) + sq (sq h)) (4 * ((h_opt * sq h_opt) * h)),
        mul_add K_eddy (3 * sq (sq h_opt)) (sq (sq h)),
        ← mul_assoc K_eddy 3 (sq (sq h_opt)), mul_comm K_eddy 3,
        ← mul_assoc K_eddy 4 ((h_opt * sq h_opt) * h), mul_comm K_eddy 4,
        mul_assoc 4 K_eddy ((h_opt * sq h_opt) * h),
        ← mul_assoc K_eddy (h_opt * sq h_opt) h,
        ← mul_assoc 4 (K_eddy * (h_opt * sq h_opt)) h]
  have h_inner_pos : (0 : F) < sq (h + h_opt) + 2 * sq h_opt := by
    have h2sq : (0 : F) < 2 * sq h_opt :=
      OrderedField.mul_pos two_pos (sq_pos_of_ne_zero hhopt_ne)
    exact add_pos_of_nonneg_of_pos (sq_nonneg (h + h_opt)) h2sq
  have h_le : m125_foil_ac_resistance R_0 K_eddy h_opt ≤ m125_foil_ac_resistance R_0 K_eddy h := by
    apply hyst_sub_nonneg_iff.mp
    rw [h_id, div_eq_mul_inv]
    exact mul_nonneg
      (mul_nonneg (le_of_lt hK)
        (mul_nonneg (sq_nonneg (h - h_opt)) (le_of_lt h_inner_pos)))
      (le_of_lt (inv_pos hh))
  refine ⟨h_id, h_le, ?_⟩
  intro hne
  apply lt_of_sub_pos
  rw [h_id]
  have h_sub_ne : h - h_opt ≠ 0 := fun hz => hne (sub_eq_zero_iff.mp hz)
  exact div_pos
    (OrderedField.mul_pos hK (OrderedField.mul_pos (sq_pos_of_ne_zero h_sub_ne) h_inner_pos))
    hh

/-- **Theorem 125.11 (`invented_m125_more_copper_runs_hotter_thick_foil_high_frequency_paradox`)**:
    For total AC foil resistance `R_ac(h) = R_0 / h + K_eddy * (h * sq h)` (`h > 0, R_0 > 0, K_eddy > 0`),
    doubling copper thickness (`h < 2 * h`) **strictly increases total AC resistance and Joule heat**
    (`R_ac(h) < R_ac(2 * h)` and `sq I * R_ac(h) < sq I * R_ac(2 * h)` for `I ≠ 0`) if and only if
    `R_0 / 2 < 7 * K_eddy * sq (sq h)` — and this condition holds automatically at and above the optimal
    foil thickness `R_0 / (3 * K_eddy) ≤ sq (sq h)`! -/
theorem invented_m125_more_copper_runs_hotter_thick_foil_high_frequency_paradox
    {R_0 K_eddy h : F}
    (hR0 : (0 : F) < R_0) (hK : (0 : F) < K_eddy) (hh : (0 : F) < h) :
    let seven : F := 4 + 3
    (h < 2 * h) ∧
    ((R_0 / 2 < seven * K_eddy * sq (sq h)) ↔
      (m125_foil_ac_resistance R_0 K_eddy h < m125_foil_ac_resistance R_0 K_eddy (2 * h))) ∧
    (∀ I : F, I ≠ 0 → R_0 / 2 < seven * K_eddy * sq (sq h) →
      sq I * m125_foil_ac_resistance R_0 K_eddy h <
        sq I * m125_foil_ac_resistance R_0 K_eddy (2 * h)) ∧
    (R_0 / (3 * K_eddy) ≤ sq (sq h) →
      m125_foil_ac_resistance R_0 K_eddy h < m125_foil_ac_resistance R_0 K_eddy (2 * h)) := by
  dsimp only
  have hh_ne : h ≠ 0 := ne_of_gt hh
  have h_dbl_gt : h < 2 * h := by
    apply lt_of_sub_pos
    have hd : 2 * h - h = h := by
      have h2h : 2 * h = h + h := by
        show ((1 : F) + 1) * h = h + h
        rw [add_mul, one_mul]
      rw [h2h, add_sub_cancel]
    rw [hd]
    exact hh
  have h_diff := m125_foil_ac_resistance_doubling_diff R_0 K_eddy hh_ne
  have h_iff :
      (R_0 / 2 < (4 + 3 : F) * K_eddy * sq (sq h)) ↔
      (m125_foil_ac_resistance R_0 K_eddy h < m125_foil_ac_resistance R_0 K_eddy (2 * h)) := by
    constructor
    · intro hcond
      apply lt_of_sub_pos
      rw [h_diff]
      exact div_pos (sub_pos_of_lt hcond) hh
    · intro hrac
      have hsub : (0 : F) < m125_foil_ac_resistance R_0 K_eddy (2 * h) -
                            m125_foil_ac_resistance R_0 K_eddy h := sub_pos_of_lt hrac
      rw [h_diff] at hsub
      have hnum : (0 : F) < (((4 + 3 : F) * K_eddy * sq (sq h)) - (R_0 / 2)) := by
        have hm := OrderedField.mul_pos hsub hh
        rw [div_mul_cancel _ hh_ne] at hm
        exact hm
      exact lt_of_sub_pos hnum
  refine ⟨h_dbl_gt, h_iff, ?_, ?_⟩
  · intro I hI hcond
    exact mul_lt_mul_of_pos_left (h_iff.mp hcond) (sq_pos_of_ne_zero hI)
  · intro h_above_opt
    apply h_iff.mp
    have h7_pos : (0 : F) < (4 + 3 : F) := add_pos four_pos three_pos
    have h7K_pos : (0 : F) < (4 + 3 : F) * K_eddy := OrderedField.mul_pos h7_pos hK
    have h3K_ne : 3 * K_eddy ≠ 0 := mul_ne_zero m125_three_ne_zero (ne_of_gt hK)
    have h_step1 : ((4 + 3 : F) * K_eddy) * (R_0 / (3 * K_eddy)) ≤
                   ((4 + 3 : F) * K_eddy) * sq (sq h) := by
      apply hyst_sub_nonneg_iff.mp
      rw [← mul_sub]
      exact mul_nonneg (le_of_lt h7K_pos) (hyst_sub_nonneg_iff.mpr h_above_opt)
    have h_simp_lhs : ((4 + 3 : F) * K_eddy) * (R_0 / (3 * K_eddy)) = ((4 + 3 : F) * R_0) / 3 := by
      apply eq_of_mul_right_cancel h3K_ne
      rw [mul_assoc ((4 + 3 : F) * K_eddy) (R_0 / (3 * K_eddy)) (3 * K_eddy),
          div_mul_cancel _ h3K_ne]
      calc ((4 + 3 : F) * K_eddy) * R_0
        _ = ((4 + 3 : F) * R_0) * K_eddy := by
            rw [mul_assoc (4 + 3 : F) K_eddy R_0, mul_comm K_eddy R_0,
                ← mul_assoc (4 + 3 : F) R_0 K_eddy]
        _ = ((((4 + 3 : F) * R_0) / 3) * 3) * K_eddy := by
            rw [div_mul_cancel _ m125_three_ne_zero]
        _ = (((4 + 3 : F) * R_0) / 3) * (3 * K_eddy) := mul_assoc _ 3 K_eddy
    rw [h_simp_lhs] at h_step1
    have h_half_lt : R_0 / 2 < ((4 + 3 : F) * R_0) / 3 := by
      apply lt_of_sub_pos
      have h6_pos : (0 : F) < 2 * 3 := OrderedField.mul_pos two_pos three_pos
      have h6_ne : (2 : F) * 3 ≠ 0 := ne_of_gt h6_pos
      have h_gap : (((4 + 3 : F) * R_0) / 3) - (R_0 / 2) = (((4 + 4 : F) + 3) * R_0) / (2 * 3) := by
        apply eq_of_mul_right_cancel h6_ne
        rw [div_mul_cancel _ h6_ne, sub_mul,
            mul_comm (2 : F) 3,
            ← mul_assoc (((4 + 3 : F) * R_0) / 3) 3 2, div_mul_cancel _ m125_three_ne_zero,
            mul_comm (3 : F) 2,
            ← mul_assoc (R_0 / 2) 2 3, div_mul_cancel _ two_ne_zero]
        have h14 : (((4 + 3 : F) * R_0) * 2) - (R_0 * 3) = (((4 + 4 : F) + 3) * R_0) := by
          rw [mul_comm ((4 + 3 : F) * R_0) 2, ← mul_assoc 2 (4 + 3 : F) R_0,
              mul_comm R_0 3, ← sub_mul (2 * (4 + 3 : F)) 3 R_0]
          apply congrArg (fun z => z * R_0)
          have h27 : (2 : F) * (4 + 3) = ((4 + 4) + 3) + 3 := by
            show ((1 : F) + 1) * (4 + 3) = ((4 + 4) + 3) + 3
            rw [add_mul, one_mul, add_add_add_comm 4 3 4 3, ← add_assoc (4 + 4) 3 3]
          rw [h27, add_sub_cancel]
        exact h14
      rw [h_gap]
      have h11_pos : (0 : F) < (4 + 4 : F) + 3 := add_pos (add_pos four_pos four_pos) three_pos
      exact div_pos (OrderedField.mul_pos h11_pos hR0) h6_pos
    cases (le_iff_lt_or_eq (((4 + 3 : F) * R_0) / 3) (((4 + 3 : F) * K_eddy) * sq (sq h))).mp h_step1 with
    | inl hlt => exact OrderedField.lt_trans h_half_lt hlt
    | inr heq =>
      rw [← heq]
      exact h_half_lt

/-! ### 125.3 Interleaved `P-S-P-S` MMF Reset Eliminating Cubic Proximity Blowup -/

/-- Total normalized proximity-loss factor across `M_layers` interleaved `P-S-P-S` layers
    where MMF resets to `1 * I` across every active layer (`k_eff = 1`). -/
def m125_interleaved_proximity_sum (M_layers : Nat) : F :=
  finSum M_layers (fun _ => m125_dowell_layer_factor (1 : F))

/-- **Theorem 125.12 (`m125_interleaved_proximity_sum_eq`)**:
    In an interleaved `P-S-P-S` stack, each layer has unit Dowell proximity factor `m125_dowell_layer_factor 1 = 1`,
    collapsing total proximity loss across `M_layers` layers to `m125_nat_to_f M_layers`. -/
theorem m125_interleaved_proximity_sum_eq (M_layers : Nat) :
    (m125_dowell_layer_factor (1 : F) = 1) ∧
    (m125_interleaved_proximity_sum M_layers = (m125_nat_to_f M_layers : F)) := by
  have hd1 : m125_dowell_layer_factor (1 : F) = 1 := by
    unfold m125_dowell_layer_factor sq
    rw [mul_one, sub_self, zero_add]
  refine ⟨hd1, ?_⟩
  unfold m125_interleaved_proximity_sum
  rw [finSum_congr (fun _ => hd1), m125_finSum_const M_layers 1, mul_one]

/-- **Theorem 125.13 (`invented_m125_interleaved_primary_secondary_mmf_reset_eliminates_cubic_blowup`)**:
    Alternating `P-S-P-S` interleaving resets net MMF after every `(P, S)` pair (`(0 + I) + (-I) = 0`),
    collapsing `M_layers`-layer proximity loss from `M * (4 * sq M - 1) / 3` down to **`M * 1 = M`** —
    an exact **`(4 * sq M - 1) / 3` loss reduction factor** (`21×` lower at `M_layers = 4`, `85×` lower at `M_layers = 8`)! -/
theorem invented_m125_interleaved_primary_secondary_mmf_reset_eliminates_cubic_blowup
    (I : F) (n : Nat) :
    let M_layers := n + 1
    let M := (m125_nat_to_f M_layers : F)
    (((0 + I) + (-I) = 0) ∧ (m125_interleaved_proximity_sum M_layers = M)) ∧
    (m125_multilayer_proximity_sum M_layers / m125_interleaved_proximity_sum M_layers =
      (4 * sq M - 1) / 3) ∧
    ((m125_multilayer_proximity_sum 4 : F) / m125_interleaved_proximity_sum 4 =
      m125_nat_to_f 21) ∧
    ((m125_multilayer_proximity_sum 8 : F) / m125_interleaved_proximity_sum 8 =
      m125_nat_to_f 85) := by
  dsimp only
  have h_reset : (0 + I) + (-I) = 0 := by
    rw [zero_add, add_neg_cancel]
  have h_int := (m125_interleaved_proximity_sum_eq (F := F) (n + 1)).2
  have h_rat :
      (m125_multilayer_proximity_sum (n + 1) : F) / m125_interleaved_proximity_sum (n + 1) =
      (4 * sq (m125_nat_to_f (n + 1) : F) - 1) / 3 := by
    rw [h_int]
    exact (invented_m125_dowell_multilayer_proximity_factor_cubic_sum_explosion_nogo (F := F) (n + 1)).2.2 n
  have h_n1 : (m125_nat_to_f 1 : F) = 1 := zero_add 1
  have h_n3 : (m125_nat_to_f 3 : F) = 3 := by
    show (((0 : F) + 1) + 1) + 1 = (1 + 1) + 1
    rw [zero_add]
  have h_n4 : (m125_nat_to_f 4 : F) = 4 := by
    show ((((0 : F) + 1) + 1) + 1) + 1 = (1 + 1) + (1 + 1)
    rw [zero_add, add_assoc (1 + 1) 1 1]
  have h_21 : ((4 : F) * sq (m125_nat_to_f 4 : F) - 1) / 3 = m125_nat_to_f 21 := by
    apply eq_of_mul_right_cancel m125_three_ne_zero
    rw [div_mul_cancel _ m125_three_ne_zero]
    apply add_right_cancel (c := (1 : F))
    rw [sub_add_cancel]
    unfold sq
    rw [← h_n4, ← h_n3, ← h_n1,
        ← (m125_nat_to_f_add (F := F) 4 4).2,
        ← (m125_nat_to_f_add (F := F) 4 (4 * 4)).2,
        ← (m125_nat_to_f_add (F := F) 21 3).2,
        ← (m125_nat_to_f_add (F := F) (21 * 3) 1).1]
  have h_85 : ((4 : F) * sq (m125_nat_to_f 8 : F) - 1) / 3 = m125_nat_to_f 85 := by
    apply eq_of_mul_right_cancel m125_three_ne_zero
    rw [div_mul_cancel _ m125_three_ne_zero]
    apply add_right_cancel (c := (1 : F))
    rw [sub_add_cancel]
    unfold sq
    rw [← h_n4, ← h_n3, ← h_n1,
        ← (m125_nat_to_f_add (F := F) 8 8).2,
        ← (m125_nat_to_f_add (F := F) 4 (8 * 8)).2,
        ← (m125_nat_to_f_add (F := F) 85 3).2,
        ← (m125_nat_to_f_add (F := F) (85 * 3) 1).1]
  have h_r4 : (m125_multilayer_proximity_sum 4 : F) / m125_interleaved_proximity_sum 4 =
      m125_nat_to_f 21 := by
    rw [(m125_interleaved_proximity_sum_eq (F := F) 4).2,
        (invented_m125_dowell_multilayer_proximity_factor_cubic_sum_explosion_nogo (F := F) 4).2.2 3,
        h_21]
  have h_r8 : (m125_multilayer_proximity_sum 8 : F) / m125_interleaved_proximity_sum 8 =
      m125_nat_to_f 85 := by
    rw [(m125_interleaved_proximity_sum_eq (F := F) 8).2,
        (invented_m125_dowell_multilayer_proximity_factor_cubic_sum_explosion_nogo (F := F) 8).2.2 7,
        h_85]
  exact ⟨⟨h_reset, h_int⟩, h_rat, h_r4, h_r8⟩

/-! ### 125.4 Split-Primary Sandwich (`P/2 - S - P/2`) Quarter-MMF Proximity Field Collapse -/

/-- **Theorem 125.14 (`m125_split_primary_interface_mmf_profile`)**:
    Across a `P/2 - S - P/2` split-primary sandwich (`+I/2`, `-I`, `+I/2`), the three cumulative interface MMFs
    are `F_1 = I / 2`, `F_2 = -(I / 2)`, and `F_3 = 0` identically. -/
theorem m125_split_primary_interface_mmf_profile (I : F) :
    let F_1 := (0 : F) + I / 2
    let F_2 := F_1 + (-I)
    let F_3 := F_2 + I / 2
    (F_1 = I / 2) ∧ (F_2 = -(I / 2)) ∧ (F_3 = 0) := by
  dsimp only
  have h1 : (0 : F) + I / 2 = I / 2 := zero_add _
  have hI_split : I = I / 2 + I / 2 := by
    apply eq_of_mul_right_cancel two_ne_zero
    rw [add_mul, div_mul_cancel _ two_ne_zero]
    show I * ((1 : F) + 1) = I + I
    rw [mul_add, mul_one]
  have h2 : ((0 : F) + I / 2) + (-I) = -(I / 2) := by
    rw [h1]
    calc I / 2 + (-I)
      _ = I / 2 + (-(I / 2 + I / 2)) := by rw [← hI_split]
      _ = (I / 2 + (-(I / 2))) + (-(I / 2)) := by
          rw [neg_add, ← add_assoc]
      _ = -(I / 2) := by rw [add_neg_cancel, zero_add]
  have h3 : (((0 : F) + I / 2) + (-I)) + I / 2 = 0 := by
    rw [h2, neg_add_cancel]
  exact ⟨h1, h2, h3⟩

/-- **Theorem 125.15 (`invented_m125_half_turn_split_primary_sandwich_quarter_mmf_reduction`)**:
    Splitting a primary winding `I` into two `I / 2` outer halves sandwiching `-I` secondary (`P/2 - S - P/2`)
    halves peak inter-winding magnetic field from `H_orig = I / w_win` to `H_split = (I / 2) / w_win = H_orig / 2`,
    reducing peak proximity field energy `sq H` at both interfaces by an exact **factor of `4`**! -/
theorem invented_m125_half_turn_split_primary_sandwich_quarter_mmf_reduction
    (I : F) {w_win : F} (hw : w_win ≠ 0) :
    let H_orig  := I / w_win
    let H_if1   := ((0 : F) + I / 2) / w_win
    let H_if2   := (((0 : F) + I / 2) + (-I)) / w_win
    (H_if1 = H_orig / 2 ∧ H_if2 = -(H_orig / 2)) ∧
    (sq H_if1 = sq H_orig / 4 ∧ sq H_if2 = sq H_orig / 4) ∧
    (I ≠ 0 → sq H_orig / sq H_if1 = 4) := by
  dsimp only
  have h_prof := m125_split_primary_interface_mmf_profile I
  have h_p1 : (0 : F) + I / 2 = I / 2 := h_prof.1
  have h_p2 : ((0 : F) + I / 2) + (-I) = -(I / 2) := h_prof.2.1
  rw [h_p2, h_p1]
  have h2w_ne : 2 * w_win ≠ 0 := mul_ne_zero two_ne_zero hw
  have h_half : (I / 2) / w_win = (I / w_win) / 2 := by
    apply eq_of_mul_right_cancel h2w_ne
    rw [← mul_assoc ((I / 2) / w_win) 2 w_win,
        mul_comm ((I / 2) / w_win) 2,
        mul_assoc 2 ((I / 2) / w_win) w_win,
        div_mul_cancel _ hw,
        mul_comm 2 (I / 2), div_mul_cancel _ two_ne_zero,
        ← mul_assoc ((I / w_win) / 2) 2 w_win,
        div_mul_cancel _ two_ne_zero,
        div_mul_cancel _ hw]
  have h_neg_half : (-(I / 2)) / w_win = -((I / w_win) / 2) := by
    rw [div_eq_mul_inv (-(I / 2)) w_win, neg_mul, ← div_eq_mul_inv, h_half]
  have h22 : sq (2 : F) = 4 := by
    unfold sq
    show ((1 : F) + 1) * 2 = 4
    rw [add_mul, one_mul]
    rfl
  have h_sq1 : sq ((I / 2) / w_win) = sq (I / w_win) / 4 := by
    rw [h_half, m125_sq_div (I / w_win) two_ne_zero, h22]
  have h_neg_sq : ∀ x : F, sq (-x) = sq x := fun x => neg_mul_neg x x
  have h_sq2 : sq ((-(I / 2)) / w_win) = sq (I / w_win) / 4 := by
    rw [h_neg_half, h_neg_sq, m125_sq_div (I / w_win) two_ne_zero, h22]
  refine ⟨⟨h_half, h_neg_half⟩, ⟨h_sq1, h_sq2⟩, ?_⟩
  intro hI
  have hH_ne : I / w_win ≠ 0 := by
    intro hz
    apply hI
    calc I = (I / w_win) * w_win := (div_mul_cancel I hw).symm
      _ = 0 * w_win := by rw [hz]
      _ = 0 := zero_mul w_win
  have hSq_ne : sq (I / w_win) ≠ 0 := mul_ne_zero hH_ne hH_ne
  have hSq4_ne : sq (I / w_win) / 4 ≠ 0 := by
    intro hz
    apply hSq_ne
    calc sq (I / w_win) = (sq (I / w_win) / 4) * 4 := (div_mul_cancel _ four_ne_zero).symm
      _ = 0 * 4 := by rw [hz]
      _ = 0 := zero_mul 4
  rw [h_sq1]
  apply eq_of_mul_right_cancel hSq4_ne
  rw [div_mul_cancel _ hSq4_ne, mul_comm 4 _, div_mul_cancel _ four_ne_zero]

/-! ### 125.5 Distributed `G`-Micro-Gap Inductance Preservation & `1/G` Fringing-Loss Collapse -/

/-- Core magnetizing inductance `L_mag = (μ_0 * N² * A_c) / ℓ_g` controlled by total series air-gap length `ℓ_g`. -/
def m125_gap_magnetizing_inductance (mu_0 N_turns A_c l_g : F) : F :=
  (mu_0 * sq N_turns * A_c) / l_g

/-- Per-gap fringing-field copper eddy loss `P_fr = K_fr * sq F_gap` driven by individual gap MMF drop `F_gap`. -/
def m125_single_gap_fringing_loss (K_fr F_gap : F) : F :=
  K_fr * sq F_gap

/-- **Theorem 125.16 (`m125_distributed_micro_gaps_finsum_reluctance_and_fringing_accounting`)**:
    Discrete `finSum` verification across `n + 1` equal series micro-gaps (`G = m125_nat_to_f (n + 1)`):
    summing micro-gap lengths yields `ℓ_g`, while summing per-gap fringing eddy losses `K_fr * sq (F_mmf / G)`
    across all `n + 1` micro-gaps yields `(K_fr * sq F_mmf) / G`. -/
theorem m125_distributed_micro_gaps_finsum_reluctance_and_fringing_accounting
    (n : Nat) (l_g K_fr F_mmf : F) :
    let G_nat := n + 1
    let G := (m125_nat_to_f G_nat : F)
    (finSum G_nat (fun _ => l_g / G) = l_g) ∧
    (finSum G_nat (fun _ => m125_single_gap_fringing_loss K_fr (F_mmf / G)) =
      m125_single_gap_fringing_loss K_fr F_mmf / G) := by
  dsimp only
  let G : F := m125_nat_to_f (n + 1)
  have hG_ne : G ≠ 0 := ne_of_gt (m125_nat_to_f_pos_of_succ n)
  have hGsq_ne : sq G ≠ 0 := mul_ne_zero hG_ne hG_ne
  have h_len : finSum (n + 1) (fun _ => l_g / G) = l_g := by
    rw [m125_finSum_const (n + 1) (l_g / G)]
    exact mul_div_cancel_left l_g hG_ne
  have h_fr :
      finSum (n + 1) (fun _ => m125_single_gap_fringing_loss K_fr (F_mmf / G)) =
      m125_single_gap_fringing_loss K_fr F_mmf / G := by
    rw [m125_finSum_const (n + 1)]
    unfold m125_single_gap_fringing_loss
    rw [m125_sq_div F_mmf hG_ne]
    apply eq_of_mul_right_cancel hGsq_ne
    have h_lhs : (G * (K_fr * (sq F_mmf / sq G))) * sq G = G * (K_fr * sq F_mmf) := by
      rw [mul_assoc G (K_fr * (sq F_mmf / sq G)) (sq G),
          mul_assoc K_fr (sq F_mmf / sq G) (sq G),
          div_mul_cancel _ hGsq_ne]
    have h_rhs : ((K_fr * sq F_mmf) / G) * sq G = G * (K_fr * sq F_mmf) := by
      unfold sq
      rw [← mul_assoc ((K_fr * (F_mmf * F_mmf)) / G) G G,
          div_mul_cancel _ hG_ne, mul_comm _ G]
    exact h_lhs.trans h_rhs.symm
  exact ⟨h_len, h_fr⟩

/-- **Theorem 125.17 (`invented_m125_distributed_micro_gaps_preserve_inductance_collapse_fringing_loss_by_one_over_g`)**:
    Splitting one discrete core air gap of length `ℓ_g` into `G > 0` series micro-gaps each of length `ℓ_g / G`:
    1. Preserves total gap length `G * (ℓ_g / G) = ℓ_g` and **leaves magnetizing inductance `L_mag` `100%` unchanged**,
    2. Cuts per-gap fringing loss `K_fr * sq (F_mmf / G)` by `1 / sq G`, AND
    3. Collapses **total fringing loss summed across all `G` gaps `G * (K_fr * sq (F_mmf / G)) = (K_fr * sq F_mmf) / G`**
       by exact factor `1 / G` (`10` micro-gaps ⟹ `10×` lower fringing copper loss)! -/
theorem invented_m125_distributed_micro_gaps_preserve_inductance_collapse_fringing_loss_by_one_over_g
    (mu_0 N_turns A_c l_g K_fr F_mmf : F) {G : F} (hG : (0 : F) < G) :
    let P_fr_single := m125_single_gap_fringing_loss K_fr F_mmf
    let P_fr_each   := m125_single_gap_fringing_loss K_fr (F_mmf / G)
    let P_fr_total  := G * P_fr_each
    (G * (l_g / G) = l_g) ∧
    (m125_gap_magnetizing_inductance mu_0 N_turns A_c (G * (l_g / G)) =
      m125_gap_magnetizing_inductance mu_0 N_turns A_c l_g) ∧
    (P_fr_each = P_fr_single / sq G ∧ P_fr_total = P_fr_single / G) ∧
    ((1 : F) < G → (0 : F) < K_fr → F_mmf ≠ 0 → P_fr_total < P_fr_single) := by
  dsimp only
  have hG_ne : G ≠ 0 := ne_of_gt hG
  have hGsq_ne : sq G ≠ 0 := mul_ne_zero hG_ne hG_ne
  have h_len : G * (l_g / G) = l_g := mul_div_cancel_left l_g hG_ne
  have h_L : m125_gap_magnetizing_inductance mu_0 N_turns A_c (G * (l_g / G)) =
             m125_gap_magnetizing_inductance mu_0 N_turns A_c l_g := by
    rw [h_len]
  have h_each : m125_single_gap_fringing_loss K_fr (F_mmf / G) =
                m125_single_gap_fringing_loss K_fr F_mmf / sq G := by
    unfold m125_single_gap_fringing_loss
    rw [m125_sq_div F_mmf hG_ne]
    apply eq_of_mul_right_cancel hGsq_ne
    rw [mul_assoc K_fr (sq F_mmf / sq G) (sq G), div_mul_cancel _ hGsq_ne,
        div_mul_cancel _ hGsq_ne]
  have h_tot : G * m125_single_gap_fringing_loss K_fr (F_mmf / G) =
               m125_single_gap_fringing_loss K_fr F_mmf / G := by
    rw [h_each]
    apply eq_of_mul_right_cancel hGsq_ne
    have h_l : (G * (m125_single_gap_fringing_loss K_fr F_mmf / sq G)) * sq G =
               G * m125_single_gap_fringing_loss K_fr F_mmf := by
      rw [mul_assoc, div_mul_cancel _ hGsq_ne]
    have h_r : (m125_single_gap_fringing_loss K_fr F_mmf / G) * sq G =
               G * m125_single_gap_fringing_loss K_fr F_mmf := by
      unfold sq
      rw [← mul_assoc _ G G, div_mul_cancel _ hG_ne, mul_comm _ G]
    exact h_l.trans h_r.symm
  refine ⟨h_len, h_L, ⟨h_each, h_tot⟩, ?_⟩
  intro hG1 hK hF
  rw [h_tot]
  have hP_pos : (0 : F) < m125_single_gap_fringing_loss K_fr F_mmf :=
    OrderedField.mul_pos hK (sq_pos_of_ne_zero hF)
  apply lt_of_sub_pos
  have h_diff : m125_single_gap_fringing_loss K_fr F_mmf -
                m125_single_gap_fringing_loss K_fr F_mmf / G =
                (m125_single_gap_fringing_loss K_fr F_mmf * (G - 1)) / G := by
    apply eq_of_mul_right_cancel hG_ne
    rw [div_mul_cancel _ hG_ne, sub_mul, div_mul_cancel _ hG_ne,
        mul_sub _ G 1, mul_one]
  rw [h_diff]
  exact div_pos (OrderedField.mul_pos hP_pos (sub_pos_of_lt hG1)) hG

/-! ### 125.6 Symmetric Dual-Gap Midpoint Saddle Exact Transverse Fringing Cancellation -/

/-- Single-gap axial-offset radial fringing kernel `H_single(u) = -(F_g * u) / (sq r + sq u)`:
    outward (`> 0`) for `u < 0` exiting lower pole face, inward (`< 0`) for `u > 0` re-entering upper pole face. -/
def m125_single_gap_radial_kernel (F_g r u : F) : F :=
  (-(F_g * u)) / (sq r + sq u)

/-- **Theorem 125.18 (`m125_dual_gap_odd_single_gap_kernel_mirror_antisymmetry`)**:
    Placing two identical axial air gaps at `z = +d` (`H_r_top z = H_single (z - d)`) and `z = -d`
    (`H_r_bot z = H_single (z + d)`) automatically induces exact mirror anti-symmetry `H_r_bot z = -H_r_top (-z)`. -/
theorem m125_dual_gap_odd_single_gap_kernel_mirror_antisymmetry
    (F_g r d z : F) :
    let H_r_top := fun w : F => m125_single_gap_radial_kernel F_g r (w - d)
    let H_r_bot := fun w : F => m125_single_gap_radial_kernel F_g r (w + d)
    H_r_bot z = -(H_r_top (-z)) := by
  dsimp only
  unfold m125_single_gap_radial_kernel
  have h_u : -z - d = -(z + d) := by
    rw [sub_eq_add_neg (-z) d, ← neg_add z d]
  have h_sq_neg : sq (-(z + d)) = sq (z + d) := by
    unfold sq
    exact neg_mul_neg (z + d) (z + d)
  rw [h_u, h_sq_neg, mul_neg F_g (z + d), neg_neg,
      div_eq_mul_inv (-(F_g * (z + d))) (sq r + sq (z + d)),
      div_eq_mul_inv (F_g * (z + d)) (sq r + sq (z + d)),
      neg_mul (F_g * (z + d)) (inv (sq r + sq (z + d)))]

/-- **Theorem 125.19 (`invented_m125_symmetric_dual_gap_midpoint_saddle_exact_transverse_fringing_cancellation`)**:
    Between two symmetric air gaps at `z = +d` and `z = -d` whose radial fringing components satisfy
    mirror anti-symmetry `∀ z, H_r_bot z = -H_r_top (-z)`, the net radial fringing field
    `H_r_net z = H_r_top z + H_r_bot z` is strictly odd (`H_r_net (-z) = -H_r_net z`), vanishes identically
    at the mid-plane **`H_r_net 0 = 0`**, and produces **zero transverse fringing eddy loss `K_eddy_r * sq (H_r_net 0) = 0`**! -/
theorem invented_m125_symmetric_dual_gap_midpoint_saddle_exact_transverse_fringing_cancellation
    (H_r_top H_r_bot : F → F)
    (h_symm : ∀ z : F, H_r_bot z = -(H_r_top (-z)))
    (K_eddy_r : F) :
    let H_r_net := fun z : F => H_r_top z + H_r_bot z
    (H_r_net 0 = 0) ∧
    (K_eddy_r * sq (H_r_net 0) = 0) ∧
    (∀ z : F, H_r_net (-z) = -(H_r_net z)) := by
  dsimp only
  have h_zero : H_r_top 0 + H_r_bot 0 = 0 := by
    rw [h_symm 0, neg_zero, add_neg_cancel]
  have h_loss : K_eddy_r * sq (H_r_top 0 + H_r_bot 0) = 0 := by
    rw [h_zero]
    unfold sq
    rw [mul_zero, mul_zero]
  refine ⟨h_zero, h_loss, ?_⟩
  intro z
  rw [h_symm (-z), neg_neg, h_symm z, neg_add (H_r_top z) (-(H_r_top (-z))),
      neg_neg, add_comm]

/-! ### 125.7 Untransposed Parallel Foil Circulating Eddy-Current Loss Penalty -/

/-- **Theorem 125.20 (`m125_parallel_pair_quadratic_decomposition`)**:
    Parallelogram quadratic identity `sq (a + b) + sq (a - b) = 2 * sq a + 2 * sq b` and exact KCL + Faraday
    two-strand current decomposition (`i_1 + i_2 = I_tot`, `R_s * (i_1 - i_2) = dv_emf`). -/
theorem m125_parallel_pair_quadratic_decomposition
    (a b : F) {R_s : F} (hRs : R_s ≠ 0) (I_tot dv_emf : F) :
    let i_circ := dv_emf / (2 * R_s)
    let i_1 := I_tot / 2 + i_circ
    let i_2 := I_tot / 2 - i_circ
    (sq (a + b) + sq (a - b) = 2 * sq a + 2 * sq b) ∧
    (i_1 + i_2 = I_tot ∧ R_s * (i_1 - i_2) = dv_emf) := by
  dsimp only
  have h_para : sq (a + b) + sq (a - b) = 2 * sq a + 2 * sq b := by
    unfold sq
    have hp : (a + b) * (a + b) = (a * a + b * b) + (a * b + b * a) := by
      rw [mul_add (a + b) a b, add_mul a b a, add_mul a b b,
          add_comm (a * b) (b * b),
          add_add_add_comm (a * a) (b * a) (b * b) (a * b),
          add_comm (b * a) (a * b)]
    have hm : (a - b) * (a - b) = (a * a + b * b) - (a * b + b * a) := by
      rw [mul_sub (a - b) a b, sub_mul a b a, sub_mul a b b,
          sub_eq_add_neg (a * a - b * a) (a * b - b * b),
          neg_sub (a * b) (b * b),
          sub_eq_add_neg (a * a) (b * a),
          sub_eq_add_neg (b * b) (a * b),
          add_add_add_comm (a * a) (-(b * a)) (b * b) (-(a * b)),
          ← neg_add (b * a) (a * b),
          add_comm (b * a) (a * b),
          ← sub_eq_add_neg]
    rw [hp, hm, sub_eq_add_neg ((a * a + b * b)) (a * b + b * a),
        add_add_add_comm (a * a + b * b) (a * b + b * a) (a * a + b * b) (-(a * b + b * a)),
        add_neg_cancel, add_zero,
        add_add_add_comm (a * a) (b * b) (a * a) (b * b)]
    have h2 : ∀ x : F, x + x = 2 * x := by
      intro x
      show x + x = ((1 : F) + 1) * x
      rw [add_mul, one_mul]
    rw [h2 (a * a), h2 (b * b)]
  have h_kcl : (I_tot / 2 + dv_emf / (2 * R_s)) + (I_tot / 2 - dv_emf / (2 * R_s)) = I_tot := by
    rw [sub_eq_add_neg (I_tot / 2) (dv_emf / (2 * R_s)),
        add_add_add_comm (I_tot / 2) _ (I_tot / 2) _,
        add_neg_cancel, add_zero]
    apply eq_of_mul_right_cancel two_ne_zero
    rw [add_mul, div_mul_cancel _ two_ne_zero]
    show I_tot + I_tot = I_tot * ((1 : F) + 1)
    rw [mul_add, mul_one]
  have h2Rs_ne : 2 * R_s ≠ 0 := mul_ne_zero two_ne_zero hRs
  have h_far : R_s * ((I_tot / 2 + dv_emf / (2 * R_s)) - (I_tot / 2 - dv_emf / (2 * R_s))) = dv_emf := by
    let c := dv_emf / (2 * R_s)
    have h_diff : (I_tot / 2 + c) - (I_tot / 2 - c) = 2 * c := by
      rw [sub_eq_add_neg (I_tot / 2 + c) (I_tot / 2 - c),
          neg_sub (I_tot / 2) c,
          sub_eq_add_neg c (I_tot / 2),
          add_comm c (-(I_tot / 2)),
          add_add_add_comm (I_tot / 2) c (-(I_tot / 2)) c,
          add_neg_cancel, zero_add]
      show c + c = ((1 : F) + 1) * c
      rw [add_mul, one_mul]
    rw [h_diff, ← mul_assoc R_s 2 c, mul_comm R_s 2]
    exact mul_div_cancel_left dv_emf h2Rs_ne
  exact ⟨h_para, ⟨h_kcl, h_far⟩⟩

/-- **Theorem 125.21 (`invented_m125_untransposed_parallel_foil_circulating_eddy_current_loss_penalty`)**:
    Two parallel untransposed strands (`R_s > 0`) sharing total current `I_tot` under unequal external flux
    linkage (`Δv_emf ≠ 0`) carry non-zero circulating current `i_circ = Δv_emf / (2 * R_s) ≠ 0`, making total
    copper loss `R_s * (sq (I_tot / 2 + i_circ) + sq (I_tot / 2 - i_circ)) = (R_s * sq I_tot) / 2 + (2 * R_s) * sq i_circ`
    **strictly greater than minimum DC loss `(R_s * sq I_tot) / 2`** — and strictly positive (`sq Δv_emf / (2 * R_s) > 0`)
    even at **zero net terminal current `I_tot = 0`**! -/
theorem invented_m125_untransposed_parallel_foil_circulating_eddy_current_loss_penalty
    {R_s : F} (hRs : (0 : F) < R_s) (I_tot : F) {dv_emf : F} (hdv : dv_emf ≠ 0) :
    let i_circ := dv_emf / (2 * R_s)
    let P_tot  := R_s * (sq (I_tot / 2 + i_circ) + sq (I_tot / 2 - i_circ))
    let P_dc   := (R_s * sq I_tot) / 2
    (i_circ ≠ 0) ∧
    (P_tot = P_dc + (2 * R_s) * sq i_circ) ∧
    (P_dc < P_tot) ∧
    ((0 : F) < R_s * (sq ((0 : F) / 2 + i_circ) + sq ((0 : F) / 2 - i_circ))) := by
  dsimp only
  have hRs_ne : R_s ≠ 0 := ne_of_gt hRs
  have h2Rs_pos : (0 : F) < 2 * R_s := OrderedField.mul_pos two_pos hRs
  have h2Rs_ne : 2 * R_s ≠ 0 := ne_of_gt h2Rs_pos
  let i_circ := dv_emf / (2 * R_s)
  have hic_ne : i_circ ≠ 0 := by
    intro hz
    apply hdv
    calc dv_emf = i_circ * (2 * R_s) := (div_mul_cancel dv_emf h2Rs_ne).symm
      _ = 0 * (2 * R_s) := by rw [hz]
      _ = 0 := zero_mul _
  have h_decomp :
      ∀ I : F,
      R_s * (sq (I / 2 + i_circ) + sq (I / 2 - i_circ)) =
      (R_s * sq I) / 2 + (2 * R_s) * sq i_circ := by
    intro I
    rw [(m125_parallel_pair_quadratic_decomposition (I / 2) i_circ hRs_ne I dv_emf).1,
        mul_add R_s (2 * sq (I / 2)) (2 * sq i_circ),
        ← mul_assoc R_s 2 (sq i_circ), mul_comm R_s 2]
    apply congrArg (fun z => z + (2 * R_s) * sq i_circ)
    rw [m125_sq_div I two_ne_zero]
    apply eq_of_mul_right_cancel two_ne_zero
    rw [div_mul_cancel _ two_ne_zero]
    have h22 : sq (2 : F) = 2 * 2 := rfl
    rw [h22, mul_assoc R_s (2 * (sq I / (2 * 2))) 2,
        mul_comm 2 (sq I / (2 * 2)),
        mul_assoc (sq I / (2 * 2)) 2 2,
        div_mul_cancel _ (mul_ne_zero two_ne_zero two_ne_zero)]
  have h_pen_pos : (0 : F) < (2 * R_s) * sq i_circ :=
    OrderedField.mul_pos h2Rs_pos (sq_pos_of_ne_zero hic_ne)
  have h_strict : (R_s * sq I_tot) / 2 <
                  R_s * (sq (I_tot / 2 + i_circ) + sq (I_tot / 2 - i_circ)) := by
    rw [h_decomp I_tot]
    apply lt_of_sub_pos
    rw [add_comm ((R_s * sq I_tot) / 2) ((2 * R_s) * sq i_circ), add_sub_cancel]
    exact h_pen_pos
  have h_zero_I : (0 : F) < R_s * (sq ((0 : F) / 2 + i_circ) + sq ((0 : F) / 2 - i_circ)) := by
    rw [h_decomp 0]
    unfold sq
    rw [mul_zero, mul_zero, div_eq_mul_inv 0 2, zero_mul, zero_add]
    exact h_pen_pos
  exact ⟨hic_ne, h_decomp I_tot, h_strict, h_zero_I⟩

/-! ### 125.8 Cyclic `N`-Section Litz Transposition Exact Flux Equalization & Cauchy–Schwarz Minimum -/

/-- Constructive proof term for `0 < n + 1` (`Nat.le 1 (n + 1)`). -/
def m125_zero_lt_succ_proof : (n : Nat) → Nat.le 1 (n + 1)
  | 0 => Nat.le.refl
  | n + 1 => Nat.le.step (m125_zero_lt_succ_proof n)

/-- Index `0 : Fin (n + 1)` with `.val` definitionally `0`. -/
def m125_zero_fin (n : Nat) : Fin (n + 1) :=
  ⟨0, m125_zero_lt_succ_proof n⟩

/-- Constructive monotonicity `a ≤ b → a + 1 ≤ b + 1` via `Nat.le` recursion. -/
def m125_succ_le_succ_proof {a b : Nat} (h : Nat.le a b) : Nat.le (a + 1) (b + 1) :=
  Nat.le.rec Nat.le.refl (fun _ ih => Nat.le.step ih) h

/-- Shifted index `i + 1 : Fin (n + 1)` for `i : Fin n`. -/
def m125_succ_fin {n : Nat} (i : Fin n) : Fin (n + 1) :=
  ⟨i.val + 1, m125_succ_le_succ_proof i.isLt⟩

/-- Purely structural `1`-step cyclic rotation on `{0, ..., n}` (`0 ↦ 1, ..., n - 1 ↦ n, n ↦ 0`, zero `dite`). -/
def m125_rot1_aux : (n : Nat) → Nat → Fin (n + 1)
  | 0 => fun _ => m125_zero_fin 0
  | m + 1 => fun k =>
    match k with
    | 0 => m125_succ_fin (m125_zero_fin m)
    | j + 1 =>
      match (m125_rot1_aux m j).val with
      | 0 => m125_zero_fin (m + 1)
      | _ + 1 => m125_succ_fin (m125_rot1_aux m j)

/-- Single-step cyclic slot rotation `(k + 1) mod N` on `Fin N`. -/
def m125_rot1 : {N : Nat} → Fin N → Fin N
  | 0, i => i
  | n + 1, k => m125_rot1_aux n k.val

/-- `r`-fold iterated cyclic slot rotation `(k + r) mod N` on `Fin N`. -/
def m125_rot_pow {N : Nat} : Nat → Fin N → Fin N
  | 0, k => k
  | r + 1, k => m125_rot1 (m125_rot_pow r k)

/-- Radial slot occupied by Litz strand `s : Fin N` in axial transposition section `k : Fin N`. -/
def m125_litz_cyclic_slot {N : Nat} (s k : Fin N) : Fin N :=
  m125_rot_pow s.val k

/-- **Theorem 125.22 (`m125_finSum_head_tail`)**:
    Head-plus-tail decomposition `finSum (n + 1) f = f 0 + ∑_{i < n} f (i + 1)`. -/
theorem m125_finSum_head_tail : ∀ (n : Nat) (f : Fin (n + 1) → F),
    finSum (n + 1) f = f (m125_zero_fin n) + finSum n (fun i => f (m125_succ_fin i))
  | 0, f => by
    show (0 : F) + f (lastFin 0) = f (m125_zero_fin 0) + 0
    have hz : lastFin 0 = m125_zero_fin 0 := fin_eq_of_val_eq rfl
    rw [zero_add, add_zero, hz]
  | m + 1, f => by
    show finSum (m + 1) (fun j => f (castSuccFin j)) + f (lastFin (m + 1)) =
         f (m125_zero_fin (m + 1)) +
           (finSum m (fun i => f (m125_succ_fin (castSuccFin i))) + f (m125_succ_fin (lastFin m)))
    rw [m125_finSum_head_tail m (fun j => f (castSuccFin j))]
    have h0 : castSuccFin (m125_zero_fin m) = m125_zero_fin (m + 1) := fin_eq_of_val_eq rfl
    have hs : ∀ i : Fin m, castSuccFin (m125_succ_fin i) = m125_succ_fin (castSuccFin i) :=
      fun _ => fin_eq_of_val_eq rfl
    have hl : lastFin (m + 1) = m125_succ_fin (lastFin m) := fin_eq_of_val_eq rfl
    rw [h0, finSum_congr (fun i => congrArg f (hs i)), hl, add_assoc]

/-- **Theorem 125.23 (`m125_finSum_rot1`)**:
    Invariance of `finSum N` under `1`-step cyclic permutation `m125_rot1` (zero axioms). -/
theorem m125_finSum_rot1 : ∀ (N : Nat) (f : Fin N → F),
    finSum N (fun k => f (m125_rot1 k)) = finSum N f
  | 0, _ => rfl
  | n + 1, f => by
    show finSum n (fun i => f (m125_rot1_aux n i.val)) +
           f (m125_rot1_aux n n) =
         finSum (n + 1) f
    have h_head : ∀ (m : Nat) (i : Fin m), m125_rot1_aux m i.val = m125_succ_fin i := by
      intro m
      induction m with
      | zero =>
        intro i
        exact False.elim (by cases i.isLt)
      | succ p ih =>
        intro i
        cases i with
        | mk iv isLt =>
          cases iv with
          | zero => exact fin_eq_of_val_eq rfl
          | succ j =>
            let i' : Fin p := ⟨j, pred_le_pred isLt⟩
            have hrec : m125_rot1_aux p j = m125_succ_fin i' := ih i'
            have hstep :
                ∀ (x : Fin (p + 1)), x = m125_succ_fin i' →
                  (match x.val with
                   | 0 => m125_zero_fin (p + 1)
                   | _ + 1 => m125_succ_fin x) = m125_succ_fin ⟨j + 1, isLt⟩ := by
              intro x hx
              rw [hx]
              exact fin_eq_of_val_eq rfl
            exact hstep (m125_rot1_aux p j) hrec
    have h_last : ∀ (m : Nat), m125_rot1_aux m m = m125_zero_fin m := by
      intro m
      induction m with
      | zero => rfl
      | succ p ih =>
        have hstep :
            ∀ (x : Fin (p + 1)), x = m125_zero_fin p →
              (match x.val with
               | 0 => m125_zero_fin (p + 1)
               | _ + 1 => m125_succ_fin x) = m125_zero_fin (p + 1) := by
          intro x hx
          rw [hx]
          rfl
        exact hstep (m125_rot1_aux p p) ih
    rw [finSum_congr (fun i => congrArg f (h_head n i)), h_last n, add_comm]
    exact (m125_finSum_head_tail n f).symm

/-- **Theorem 125.24 (`m125_finSum_rot_pow`)**:
    Invariance of `finSum N` under arbitrary `r`-step cyclic shift `m125_rot_pow r`. -/
theorem m125_finSum_rot_pow {N : Nat} : ∀ (r : Nat) (f : Fin N → F),
    finSum N (fun k => f (m125_rot_pow r k)) = finSum N f
  | 0, _ => rfl
  | r + 1, f => by
    show finSum N (fun k => f (m125_rot1 (m125_rot_pow r k))) = finSum N f
    rw [m125_finSum_rot_pow r (fun x => f (m125_rot1 x)), m125_finSum_rot1 N f]

/-- **Theorem 125.25 (`m125_litz_strand_uniform_slot_occupancy`)**:
    In an `N`-section cyclic Litz transposition, every strand `s : Fin N` occupies every radial slot
    `p : Fin N` in **exactly `1` of the `N` axial sections** (`1/N` fractional length in every slot). -/
theorem m125_litz_strand_uniform_slot_occupancy {N : Nat} (s p : Fin N) :
    finSum N (fun k => if p = m125_litz_cyclic_slot s k then (1 : F) else 0) = 1 := by
  unfold m125_litz_cyclic_slot
  rw [m125_finSum_rot_pow s.val (fun x => if p = x then (1 : F) else 0)]
  exact finSum_ite_eq N p (fun _ => (1 : F))

/-- **Theorem 125.26 (`m125_n_strand_copper_loss_variance_decomposition`)**:
    Exact `N`-Strand Cauchy–Schwarz Copper-Loss Variance Identity: for ANY strand current vector
    `i : Fin (n + 1) → F` summing to `finSum (n + 1) i = I_tot` (`N_F = m125_nat_to_f (n + 1)`),
    `∑_s R_s * sq (i s) = (R_s / N_F) * sq I_tot + R_s * ∑_s sq (i s - I_tot / N_F)`. -/
theorem m125_n_strand_copper_loss_variance_decomposition
    (n : Nat) (R_s I_tot : F) (i : Fin (n + 1) → F)
    (h_sum : finSum (n + 1) i = I_tot) :
    let N_nat := n + 1
    let N_F   := (m125_nat_to_f N_nat : F)
    finSum N_nat (fun s => R_s * sq (i s)) =
      (R_s / N_F) * sq I_tot + R_s * finSum N_nat (fun s => sq (i s - I_tot / N_F)) := by
  dsimp only
  let N_nat := n + 1
  let N_F : F := m125_nat_to_f N_nat
  have hN_ne : N_F ≠ 0 := ne_of_gt (m125_nat_to_f_pos_of_succ n)
  let mu := I_tot / N_F
  have h_dev_sum : finSum N_nat (fun s => i s - mu) = 0 := by
    rw [finSum_sub, h_sum, m125_finSum_const N_nat mu,
        mul_div_cancel_left I_tot hN_ne, sub_self]
  have h_sq_split :
      ∀ s : Fin N_nat, sq (i s) = (sq mu + (2 * mu) * (i s - mu)) + sq (i s - mu) := by
    intro s
    have hi : i s = mu + (i s - mu) := by
      rw [add_comm mu (i s - mu), sub_add_cancel]
    let d := i s - mu
    calc sq (i s)
      _ = sq (mu + d) := congrArg sq hi
      _ = (sq mu + (2 * mu) * d) + sq d := by
          unfold sq
          rw [mul_add (mu + d) mu d, add_mul mu d mu, add_mul mu d d,
              mul_comm d mu, add_assoc (mu * mu) (mu * d) (mu * d + d * d),
              ← add_assoc (mu * d) (mu * d) (d * d),
              ← add_assoc (mu * mu) (mu * d + mu * d) (d * d)]
          have h2 : mu * d + mu * d = (2 * mu) * d := by
            show mu * d + mu * d = (((1 : F) + 1) * mu) * d
            rw [add_mul 1 1 mu, one_mul, add_mul mu mu d]
          rw [h2]
  have h_sum_sq :
      finSum N_nat (fun s => sq (i s)) =
      sq I_tot / N_F + finSum N_nat (fun s => sq (i s - mu)) := by
    rw [finSum_congr h_sq_split, finSum_add, finSum_add,
        m125_finSum_const N_nat (sq mu),
        ← mul_finSum N_nat (2 * mu) (fun s => i s - mu),
        h_dev_sum, mul_zero, add_zero]
    apply congrArg (fun z => z + finSum N_nat (fun s => sq (i s - mu)))
    dsimp only [mu]
    rw [m125_sq_div I_tot hN_ne]
    have hNsq_ne : sq N_F ≠ 0 := mul_ne_zero hN_ne hN_ne
    apply eq_of_mul_right_cancel hNsq_ne
    rw [mul_assoc N_F (sq I_tot / sq N_F) (sq N_F), div_mul_cancel _ hNsq_ne]
    unfold sq
    rw [← mul_assoc ((I_tot * I_tot) / N_F) N_F N_F, div_mul_cancel _ hN_ne, mul_comm _ N_F]
  rw [← mul_finSum N_nat R_s (fun s => sq (i s)), h_sum_sq, mul_add]
  apply congrArg (fun z => z + R_s * finSum N_nat (fun s => sq (i s - mu)))
  apply eq_of_mul_right_cancel hN_ne
  rw [mul_assoc R_s (sq I_tot / N_F) N_F, div_mul_cancel _ hN_ne,
      mul_comm (R_s / N_F) (sq I_tot),
      mul_assoc (sq I_tot) (R_s / N_F) N_F, div_mul_cancel _ hN_ne, mul_comm]

/-- **Theorem 125.27 (`invented_m125_cyclic_n_section_litz_transposition_exact_flux_equalization_zero_circulation`)**:
    Cycling `N = n + 1` Litz strands across all `N` radial slots (`1/N` length in each slot via `m125_litz_cyclic_slot`)
    makes every strand's total linked flux equal `(1 / N_F) * finSum N Φ_slot` independent of strand index `s`,
    forcing **`ΔΦ_{s1, s2} = 0`** and **`i_circ = 0`**, and achieving the exact Cauchy–Schwarz global minimum
    copper loss **`(R_s / N_F) * sq I_tot ≤ ∑_s R_s * sq (j s)`** across all admissible current distributions! -/
theorem invented_m125_cyclic_n_section_litz_transposition_exact_flux_equalization_zero_circulation
    (n : Nat) {R_s : F} (hRs : (0 : F) < R_s) (I_tot : F)
    (Phi_slot : Fin (n + 1) → F) :
    let N_nat := n + 1
    let N_F   := (m125_nat_to_f N_nat : F)
    let Phi_strand : Fin N_nat → F :=
      fun s => finSum N_nat (fun k => ((1 : F) / N_F) * Phi_slot (m125_litz_cyclic_slot s k))
    let i_eq : Fin N_nat → F := fun _ => I_tot / N_F
    (∀ s : Fin N_nat, Phi_strand s = ((1 : F) / N_F) * finSum N_nat Phi_slot) ∧
    (∀ s1 s2 : Fin N_nat,
      Phi_strand s1 - Phi_strand s2 = 0 ∧
      (Phi_strand s1 - Phi_strand s2) / (2 * R_s) = 0) ∧
    (finSum N_nat i_eq = I_tot ∧
      finSum N_nat (fun s => R_s * sq (i_eq s)) = (R_s / N_F) * sq I_tot) ∧
    (∀ j : Fin N_nat → F, finSum N_nat j = I_tot →
      (R_s / N_F) * sq I_tot ≤ finSum N_nat (fun s => R_s * sq (j s))) := by
  dsimp only
  let N_nat := n + 1
  let N_F : F := m125_nat_to_f N_nat
  have hN_ne : N_F ≠ 0 := ne_of_gt (m125_nat_to_f_pos_of_succ n)
  have h_flux :
      ∀ s : Fin N_nat,
      finSum N_nat (fun k => ((1 : F) / N_F) * Phi_slot (m125_litz_cyclic_slot s k)) =
      ((1 : F) / N_F) * finSum N_nat Phi_slot := by
    intro s
    rw [← mul_finSum N_nat ((1 : F) / N_F) (fun k => Phi_slot (m125_litz_cyclic_slot s k))]
    unfold m125_litz_cyclic_slot
    rw [m125_finSum_rot_pow s.val Phi_slot]
  have h_pair :
      ∀ s1 s2 : Fin N_nat,
      (finSum N_nat (fun k => ((1 : F) / N_F) * Phi_slot (m125_litz_cyclic_slot s1 k)) -
       finSum N_nat (fun k => ((1 : F) / N_F) * Phi_slot (m125_litz_cyclic_slot s2 k)) = 0) ∧
      ((finSum N_nat (fun k => ((1 : F) / N_F) * Phi_slot (m125_litz_cyclic_slot s1 k)) -
        finSum N_nat (fun k => ((1 : F) / N_F) * Phi_slot (m125_litz_cyclic_slot s2 k))) /
        (2 * R_s) = 0) := by
    intro s1 s2
    rw [h_flux s1, h_flux s2, sub_self, div_eq_mul_inv 0 (2 * R_s), zero_mul]
    exact ⟨rfl, rfl⟩
  have h_ieq_sum : finSum N_nat (fun _ => I_tot / N_F) = I_tot := by
    rw [m125_finSum_const N_nat (I_tot / N_F)]
    exact mul_div_cancel_left I_tot hN_ne
  have h_ieq_loss :
      finSum N_nat (fun _ => R_s * sq (I_tot / N_F)) = (R_s / N_F) * sq I_tot := by
    rw [m125_n_strand_copper_loss_variance_decomposition n R_s I_tot
          (fun _ => I_tot / N_F) h_ieq_sum]
    have h_zero_var : finSum N_nat (fun _ : Fin N_nat => sq (I_tot / N_F - I_tot / N_F)) = 0 := by
      have hz : ∀ _ : Fin N_nat, sq (I_tot / N_F - I_tot / N_F) = 0 := by
        intro _
        rw [sub_self]
        unfold sq
        exact mul_zero 0
      rw [finSum_congr hz, finSum_zero]
    rw [h_zero_var, mul_zero, add_zero]
  refine ⟨h_flux, h_pair, ⟨h_ieq_sum, h_ieq_loss⟩, ?_⟩
  intro j hj
  rw [m125_n_strand_copper_loss_variance_decomposition n R_s I_tot j hj]
  apply hyst_sub_nonneg_iff.mp
  rw [add_comm ((R_s / N_F) * sq I_tot) _, add_sub_cancel]
  exact mul_nonneg (le_of_lt hRs) (finSum_nonneg N_nat _ (fun s => sq_nonneg (j s - I_tot / N_F)))

/-! ### 125.9 Core-Loss vs. Copper-Loss Optimal Flux-Density Balance -/

/-- **Theorem 125.28 (`m125_pos_sq_eq_iff_eq`)**:
    For strictly positive `0 < a` and `0 < b`, `sq a = sq b ↔ a = b`. -/
theorem m125_pos_sq_eq_iff_eq {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b) :
    sq a = sq b ↔ a = b := by
  constructor
  · intro hsq
    have hdiff : (a - b) * (a + b) = 0 := by
      calc (a - b) * (a + b)
        _ = sq a - sq b := by
            unfold sq
            rw [mul_add (a - b) a b, sub_mul a b a, sub_mul a b b,
                mul_comm b a, sub_add_sub_cancel (a * a) (a * b) (b * b)]
        _ = 0 := by rw [hsq, sub_self]
    have hsum_ne : a + b ≠ 0 := ne_of_gt (add_pos ha hb)
    have hsub0 : a - b = 0 := by
      apply eq_of_mul_right_cancel hsum_ne
      rw [hdiff, zero_mul]
    exact sub_eq_zero_iff.mp hsub0
  · intro heq
    rw [heq]

/-- **Theorem 125.29 (`invented_m125_core_loss_vs_copper_loss_equal_exponent_optimal_flux_density_balance`)**:
    When total high-frequency transformer loss is `P_tot(B) = K_cu / sq B + K_fe * sq B` (`K_cu > 0, K_fe > 0`),
    at the equal-loss balance point `sq B_opt * K_fe = K_cu / sq B_opt` (`B_opt > 0`), completing the square
    square-root-free gives **`P_tot(B) - P_tot(B_opt) = (K_fe * sq (sq B - sq B_opt)) / sq B`**, proving
    **`P_tot(B_opt) ≤ P_tot(B)` for ALL `B > 0` with strict inequality whenever `sq B ≠ sq B_opt` (`B ≠ B_opt`)**! -/
theorem invented_m125_core_loss_vs_copper_loss_equal_exponent_optimal_flux_density_balance
    {K_cu K_fe B_opt B : F}
    (hKcu : (0 : F) < K_cu) (hKfe : (0 : F) < K_fe)
    (hBopt : (0 : F) < B_opt) (hB : (0 : F) < B)
    (h_bal : sq B_opt * K_fe = K_cu / sq B_opt) :
    let P_tot := fun x : F => K_cu / sq x + K_fe * sq x
    ((0 : F) < P_tot B_opt ∧ P_tot B_opt = 2 * (K_fe * sq B_opt)) ∧
    (P_tot B - P_tot B_opt = (K_fe * sq (sq B - sq B_opt)) / sq B) ∧
    (P_tot B_opt ≤ P_tot B) ∧
    (sq B ≠ sq B_opt → P_tot B_opt < P_tot B) := by
  dsimp only
  have hB_ne : B ≠ 0 := ne_of_gt hB
  have hBsq_pos : (0 : F) < sq B := sq_pos_of_ne_zero hB_ne
  have hBsq_ne : sq B ≠ 0 := ne_of_gt hBsq_pos
  have hBoptsq_ne : sq B_opt ≠ 0 := ne_of_gt (sq_pos_of_ne_zero (ne_of_gt hBopt))
  have hKcu_eq : K_cu = K_fe * sq (sq B_opt) := by
    calc K_cu
      _ = (K_cu / sq B_opt) * sq B_opt := (div_mul_cancel K_cu hBoptsq_ne).symm
      _ = (sq B_opt * K_fe) * sq B_opt := by rw [← h_bal]
      _ = K_fe * sq (sq B_opt) := by
          unfold sq
          rw [mul_comm (B_opt * B_opt) K_fe, mul_assoc K_fe (B_opt * B_opt) (B_opt * B_opt)]
  have h_popt : K_cu / sq B_opt + K_fe * sq B_opt = 2 * (K_fe * sq B_opt) := by
    rw [← h_bal, mul_comm (sq B_opt) K_fe]
    show K_fe * sq B_opt + K_fe * sq B_opt = ((1 : F) + 1) * (K_fe * sq B_opt)
    rw [add_mul, one_mul]
  have h_popt_pos : (0 : F) < K_cu / sq B_opt + K_fe * sq B_opt :=
    add_pos (div_pos hKcu (sq_pos_of_ne_zero (ne_of_gt hBopt)))
            (OrderedField.mul_pos hKfe (sq_pos_of_ne_zero (ne_of_gt hBopt)))
  have h_comp_sq :
      (K_cu / sq B + K_fe * sq B) - (K_cu / sq B_opt + K_fe * sq B_opt) =
      (K_fe * sq (sq B - sq B_opt)) / sq B := by
    rw [h_popt]
    apply eq_of_mul_right_cancel hBsq_ne
    rw [div_mul_cancel _ hBsq_ne, sub_mul, add_mul, div_mul_cancel _ hBsq_ne, hKcu_eq]
    have h_trinom :
        sq (sq B - sq B_opt) = (sq (sq B_opt) + sq (sq B)) - (2 * sq B_opt) * sq B := by
      unfold sq
      let X := B * B
      let Y := B_opt * B_opt
      show (X - Y) * (X - Y) = (Y * Y + X * X) - (2 * Y) * X
      rw [mul_sub (X - Y) X Y, sub_mul X Y X, sub_mul X Y Y, mul_comm Y X]
      have h2yx : (2 * Y) * X = X * Y + X * Y := by
        show (((1 : F) + 1) * Y) * X = X * Y + X * Y
        rw [add_mul 1 1 Y, one_mul, add_mul Y Y X, mul_comm Y X]
      rw [h2yx, add_comm (Y * Y) (X * X),
          sub_eq_add_neg (X * X - X * Y) (X * Y - Y * Y),
          neg_sub (X * Y) (Y * Y),
          sub_eq_add_neg (X * X) (X * Y),
          sub_eq_add_neg (Y * Y) (X * Y),
          add_add_add_comm (X * X) (-(X * Y)) (Y * Y) (-(X * Y)),
          ← neg_add (X * Y) (X * Y),
          ← sub_eq_add_neg]
    rw [h_trinom, mul_sub K_fe (sq (sq B_opt) + sq (sq B)) ((2 * sq B_opt) * sq B),
        mul_add K_fe (sq (sq B_opt)) (sq (sq B))]
    have h_mid : (2 * (K_fe * sq B_opt)) * sq B = K_fe * ((2 * sq B_opt) * sq B) := by
      rw [← mul_assoc 2 K_fe (sq B_opt), mul_comm 2 K_fe,
          mul_assoc K_fe 2 (sq B_opt), mul_assoc K_fe (2 * sq B_opt) (sq B)]
    have h_b4 : (K_fe * sq B) * sq B = K_fe * sq (sq B) := by
      unfold sq
      rw [mul_assoc K_fe (B * B) (B * B)]
    rw [h_mid, h_b4]
  have h_le : K_cu / sq B_opt + K_fe * sq B_opt ≤ K_cu / sq B + K_fe * sq B := by
    apply hyst_sub_nonneg_iff.mp
    rw [h_comp_sq, div_eq_mul_inv]
    exact mul_nonneg (mul_nonneg (le_of_lt hKfe) (sq_nonneg _)) (le_of_lt (inv_pos hBsq_pos))
  refine ⟨⟨h_popt_pos, h_popt⟩, h_comp_sq, h_le, ?_⟩
  intro hneq
  apply lt_of_sub_pos
  rw [h_comp_sq]
  have h_sub_ne : sq B - sq B_opt ≠ 0 := fun hz => hneq (sub_eq_zero_iff.mp hz)
  exact div_pos (OrderedField.mul_pos hKfe (sq_pos_of_ne_zero h_sub_ne)) hBsq_pos

/-! ### 125.10 Shorted Faraday Flux-Shielding Ring Outside Main Core Flux Path -/

/-- **Theorem 125.30 (`m125_faraday_shield_ring_phasor_flux_solution`)**:
    First-Principles Phasor Faraday-Lenz Balance for a Shorted Copper Shielding Ring (`R_ring, L_ring`)
    at frequency `ω`: the net stray flux phasor `(Phi_re, Phi_im)` satisfies
    `R_ring * Phi_re - (ω * L_ring) * Phi_im = R_ring * Phi_ext` and
    `(ω * L_ring) * Phi_re + R_ring * Phi_im = 0`, with squared residual flux magnitude
    `sq Phi_re + sq Phi_im = (sq R_ring / (sq R_ring + sq (ω * L_ring))) * sq Phi_ext`! -/
theorem m125_faraday_shield_ring_phasor_flux_solution
    (R_ring omega L_ring Phi_ext : F)
    (hD_pos : (0 : F) < sq R_ring + sq (omega * L_ring)) :
    let X_ring := omega * L_ring
    let D := sq R_ring + sq X_ring
    let Phi_re := (sq R_ring * Phi_ext) / D
    let Phi_im := (-((R_ring * X_ring) * Phi_ext)) / D
    (R_ring * Phi_re - X_ring * Phi_im = R_ring * Phi_ext) ∧
    (X_ring * Phi_re + R_ring * Phi_im = 0) ∧
    (sq Phi_re + sq Phi_im = (sq R_ring / D) * sq Phi_ext) := by
  dsimp only
  let X := omega * L_ring
  let D := sq R_ring + sq X
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  have hDsq_ne : sq D ≠ 0 := mul_ne_zero hD_ne hD_ne
  have h_re_eq :
      R_ring * ((sq R_ring * Phi_ext) / D) - X * ((-((R_ring * X) * Phi_ext)) / D) =
      R_ring * Phi_ext := by
    apply eq_of_mul_right_cancel hD_ne
    rw [sub_mul,
        mul_assoc R_ring ((sq R_ring * Phi_ext) / D) D, div_mul_cancel _ hD_ne,
        mul_assoc X ((-((R_ring * X) * Phi_ext)) / D) D, div_mul_cancel _ hD_ne,
        mul_neg, sub_eq_add_neg, neg_neg]
    calc R_ring * (sq R_ring * Phi_ext) + X * ((R_ring * X) * Phi_ext)
      _ = (R_ring * sq R_ring) * Phi_ext + (R_ring * sq X) * Phi_ext := by
          rw [← mul_assoc R_ring (sq R_ring) Phi_ext]
          apply congrArg (fun z => (R_ring * sq R_ring) * Phi_ext + z)
          unfold sq
          rw [← mul_assoc X (R_ring * X) Phi_ext,
              ← mul_assoc X R_ring X, mul_comm X R_ring, mul_assoc R_ring X X]
      _ = (R_ring * Phi_ext) * D := by
          rw [← add_mul, ← mul_add R_ring (sq R_ring) (sq X),
              mul_assoc R_ring D Phi_ext, mul_comm D Phi_ext, ← mul_assoc R_ring Phi_ext D]
  have h_im_eq :
      X * ((sq R_ring * Phi_ext) / D) + R_ring * ((-((R_ring * X) * Phi_ext)) / D) = 0 := by
    apply eq_of_mul_right_cancel hD_ne
    rw [zero_mul, add_mul,
        mul_assoc X ((sq R_ring * Phi_ext) / D) D, div_mul_cancel _ hD_ne,
        mul_assoc R_ring ((-((R_ring * X) * Phi_ext)) / D) D, div_mul_cancel _ hD_ne,
        mul_neg]
    have h_eq_term : X * (sq R_ring * Phi_ext) = R_ring * ((R_ring * X) * Phi_ext) := by
      unfold sq
      rw [← mul_assoc X (R_ring * R_ring) Phi_ext,
          mul_comm X (R_ring * R_ring),
          mul_assoc R_ring R_ring X,
          ← mul_assoc R_ring (R_ring * X) Phi_ext]
    rw [h_eq_term, add_neg_cancel]
  have h_mag :
      sq ((sq R_ring * Phi_ext) / D) + sq ((-((R_ring * X) * Phi_ext)) / D) =
      (sq R_ring / D) * sq Phi_ext := by
    rw [m125_sq_div _ hD_ne, m125_sq_div _ hD_ne]
    apply eq_of_mul_right_cancel hDsq_ne
    rw [add_mul, div_mul_cancel _ hDsq_ne, div_mul_cancel _ hDsq_ne]
    have h_neg_sq : sq (-((R_ring * X) * Phi_ext)) = sq ((R_ring * X) * Phi_ext) := by
      unfold sq
      exact neg_mul_neg _ _
    rw [h_neg_sq, m125_sq_mul (sq R_ring) Phi_ext, m125_sq_mul (R_ring * X) Phi_ext,
        m125_sq_mul R_ring X, ← add_mul]
    have h_num : sq (sq R_ring) + sq R_ring * sq X = sq R_ring * D := by
      have h_rr : sq (sq R_ring) = sq R_ring * sq R_ring := rfl
      rw [h_rr]
      exact (mul_add (sq R_ring) (sq R_ring) (sq X)).symm
    have h_dd : sq D = D * D := rfl
    rw [h_num, h_dd]
    calc (sq R_ring * D) * sq Phi_ext
      _ = (sq R_ring * sq Phi_ext) * D := by
          rw [mul_assoc (sq R_ring) D (sq Phi_ext), mul_comm D (sq Phi_ext),
              ← mul_assoc (sq R_ring) (sq Phi_ext) D]
      _ = (((sq R_ring / D) * D) * sq Phi_ext) * D := by
          rw [div_mul_cancel (sq R_ring) hD_ne]
      _ = ((sq R_ring / D) * sq Phi_ext) * (D * D) := by
          rw [mul_assoc (sq R_ring / D) D (sq Phi_ext),
              mul_comm D (sq Phi_ext),
              ← mul_assoc (sq R_ring / D) (sq Phi_ext) D,
              mul_assoc ((sq R_ring / D) * sq Phi_ext) D D]
  exact ⟨h_re_eq, h_im_eq, h_mag⟩

/-- **Theorem 125.31 (`invented_m125_active_flux_shielding_shorted_faraday_ring_outside_main_flux_path`)**:
    Placing a shorted copper Faraday ring (`R_ring`, `L_ring > 0`, `ω > 0`) in the stray leakage path outside
    the main core window (`M_main = 0`) leaves main core flux `Phi_main + 0 * I_ring = Phi_main` completely
    unattenuated while rejecting stray AC flux energy by exact factor
    **`sq R_ring / (sq R_ring + sq (ω * L_ring)) < 1`** (collapsing to `0` as `R_ring → 0`, and strictly below
    `1 / (1 + sq K_ratio)` whenever `K_ratio * R_ring < ω * L_ring` for `R_ring > 0, K_ratio > 0`)! -/
theorem invented_m125_active_flux_shielding_shorted_faraday_ring_outside_main_flux_path
    (R_ring Phi_main I_ring : F) {omega L_ring : F}
    (hw : (0 : F) < omega) (hL : (0 : F) < L_ring) :
    let X_ring := omega * L_ring
    let atten  := sq R_ring / (sq R_ring + sq X_ring)
    (Phi_main + (0 : F) * I_ring = Phi_main) ∧
    ((0 : F) ≤ atten ∧ atten < 1) ∧
    (R_ring = 0 → atten = 0) ∧
    (∀ K_ratio : F, (0 : F) < R_ring → (0 : F) < K_ratio → K_ratio * R_ring < X_ring →
      atten < (1 : F) / ((1 : F) + sq K_ratio)) := by
  dsimp only
  let X := omega * L_ring
  have hX_pos : (0 : F) < X := OrderedField.mul_pos hw hL
  have hXsq_pos : (0 : F) < sq X := sq_pos_of_ne_zero (ne_of_gt hX_pos)
  have hD_pos : (0 : F) < sq R_ring + sq X :=
    add_pos_of_nonneg_of_pos (sq_nonneg R_ring) hXsq_pos
  have hD_ne : sq R_ring + sq X ≠ 0 := ne_of_gt hD_pos
  have h_main : Phi_main + (0 : F) * I_ring = Phi_main := by
    rw [zero_mul, add_zero]
  have h_nn : (0 : F) ≤ sq R_ring / (sq R_ring + sq X) := by
    rw [div_eq_mul_inv]
    exact mul_nonneg (sq_nonneg R_ring) (le_of_lt (inv_pos hD_pos))
  have h_lt1 : sq R_ring / (sq R_ring + sq X) < 1 := by
    apply lt_of_sub_pos
    have h_gap : (1 : F) - sq R_ring / (sq R_ring + sq X) = sq X / (sq R_ring + sq X) := by
      apply eq_of_mul_right_cancel hD_ne
      rw [sub_mul, one_mul, div_mul_cancel _ hD_ne, div_mul_cancel _ hD_ne,
          add_comm (sq R_ring) (sq X), add_sub_cancel]
    rw [h_gap]
    exact div_pos hXsq_pos hD_pos
  have h_sc : R_ring = 0 → sq R_ring / (sq R_ring + sq X) = 0 := by
    intro h0
    rw [h0]
    unfold sq
    rw [mul_zero, div_eq_mul_inv, zero_mul]
  refine ⟨h_main, ⟨h_nn, h_lt1⟩, h_sc, ?_⟩
  intro K_ratio hRpos hKpos h_large
  have hKR_pos : (0 : F) < K_ratio * R_ring := OrderedField.mul_pos hKpos hRpos
  have h_sq_lt : sq (K_ratio * R_ring) < sq X := by
    unfold sq
    have h1 := mul_lt_mul_of_pos_right h_large hKR_pos
    have h2 := mul_lt_mul_of_pos_left h_large hX_pos
    exact OrderedField.lt_trans h1 h2
  rw [m125_sq_mul K_ratio R_ring] at h_sq_lt
  have h1K_pos : (0 : F) < (1 : F) + sq K_ratio :=
    add_pos OrderedField.zero_lt_one (sq_pos_of_ne_zero (ne_of_gt hKpos))
  have h1K_ne : (1 : F) + sq K_ratio ≠ 0 := ne_of_gt h1K_pos
  have hP_pos : (0 : F) < (sq R_ring + sq X) * ((1 : F) + sq K_ratio) :=
    OrderedField.mul_pos hD_pos h1K_pos
  have hP_ne : (sq R_ring + sq X) * ((1 : F) + sq K_ratio) ≠ 0 := ne_of_gt hP_pos
  apply lt_of_sub_pos
  have h_diff :
      ((1 : F) / ((1 : F) + sq K_ratio)) - (sq R_ring / (sq R_ring + sq X)) =
      (sq X - sq K_ratio * sq R_ring) / ((sq R_ring + sq X) * ((1 : F) + sq K_ratio)) := by
    apply eq_of_mul_right_cancel hP_ne
    rw [div_mul_cancel _ hP_ne, sub_mul,
        mul_comm (sq R_ring + sq X) ((1 : F) + sq K_ratio),
        ← mul_assoc ((1 : F) / ((1 : F) + sq K_ratio)) ((1 : F) + sq K_ratio) (sq R_ring + sq X),
        div_mul_cancel _ h1K_ne, one_mul,
        mul_comm ((1 : F) + sq K_ratio) (sq R_ring + sq X),
        ← mul_assoc (sq R_ring / (sq R_ring + sq X)) (sq R_ring + sq X) ((1 : F) + sq K_ratio),
        div_mul_cancel _ hD_ne,
        mul_add (sq R_ring) 1 (sq K_ratio), mul_one,
        mul_comm (sq R_ring) (sq K_ratio),
        sub_eq_add_neg (sq R_ring + sq X) (sq R_ring + sq K_ratio * sq R_ring),
        neg_add (sq R_ring) (sq K_ratio * sq R_ring),
        add_add_add_comm (sq R_ring) (sq X) (-(sq R_ring)) (-(sq K_ratio * sq R_ring)),
        add_neg_cancel, zero_add, ← sub_eq_add_neg]
  rw [h_diff]
  exact div_pos (sub_pos_of_lt h_sq_lt) hP_pos

/-! ### 125.11 Planar Rogowski / Symmetric Return-Conductor Exterior Magnetic Field Null -/

/-- **Theorem 125.32 (`m125_planar_sandwich_return_internal_confinement_and_exterior_null`)**:
    In a 3-layer planar return sandwich (`-I_fwd / 2` bottom shield, `+I_fwd` center busbar, `-I_fwd / 2` top shield),
    internal gap MMFs are confined to `±(I_fwd / 2)` (`1/4` internal magnetic energy density) while exterior
    enclosed Ampère current above the top shield vanishes identically! -/
theorem m125_planar_sandwich_return_internal_confinement_and_exterior_null (I_fwd : F) :
    let F_gap_bot := -(I_fwd / 2)
    let F_gap_top := F_gap_bot + I_fwd
    let F_ext_top := F_gap_top + (-(I_fwd / 2))
    (F_gap_top = I_fwd / 2) ∧
    (sq F_gap_bot = sq I_fwd / 4 ∧ sq F_gap_top = sq I_fwd / 4) ∧
    (F_ext_top = 0) := by
  dsimp only
  have hI_split : I_fwd = I_fwd / 2 + I_fwd / 2 := by
    apply eq_of_mul_right_cancel two_ne_zero
    rw [add_mul, div_mul_cancel _ two_ne_zero]
    show I_fwd * ((1 : F) + 1) = I_fwd + I_fwd
    rw [mul_add, mul_one]
  have h_top : -(I_fwd / 2) + I_fwd = I_fwd / 2 := by
    calc -(I_fwd / 2) + I_fwd
      _ = (-(I_fwd / 2) + I_fwd / 2) + I_fwd / 2 := by
          rw [add_assoc, ← hI_split]
      _ = I_fwd / 2 := by rw [neg_add_cancel, zero_add]
  have h22 : sq (2 : F) = 4 := by
    unfold sq
    show ((1 : F) + 1) * 2 = 4
    rw [add_mul, one_mul]
    rfl
  have h_sq_t : sq (I_fwd / 2) = sq I_fwd / 4 := by
    rw [m125_sq_div I_fwd two_ne_zero, h22]
  have h_sq_b : sq (-(I_fwd / 2)) = sq I_fwd / 4 := by
    have hn : sq (-(I_fwd / 2)) = sq (I_fwd / 2) := by
      unfold sq
      exact neg_mul_neg _ _
    rw [hn, h_sq_t]
  have h_sq_top_expr : sq (-(I_fwd / 2) + I_fwd) = sq I_fwd / 4 := by
    rw [h_top, h_sq_t]
  have h_ext : (-(I_fwd / 2) + I_fwd) + (-(I_fwd / 2)) = 0 := by
    rw [h_top, add_neg_cancel]
  exact ⟨h_top, ⟨h_sq_b, h_sq_top_expr⟩, h_ext⟩

/-- **Theorem 125.33 (`invented_m125_planar_rogowski_return_conductor_exterior_magnetic_field_null`)**:
    Returning current symmetrically around an inner busbar (`I_fwd + (-I_fwd) = 0`, or via a `K`-filament
    Rogowski/coaxial return cage satisfying `finSum K i_ret = -I_fwd`) encloses zero net Ampère current,
    forcing exterior magnetic field `H_ext = I_enc / l_loop = 0` and exterior proximity eddy loss
    `K_prox_ext * sq H_ext = 0` identically on all neighboring PCB components! -/
theorem invented_m125_planar_rogowski_return_conductor_exterior_magnetic_field_null
    {K : Nat} (I_fwd l_loop K_prox_ext : F) (i_ret : Fin K → F)
    (h_ret : finSum K i_ret = -I_fwd) :
    let I_enc_pair := I_fwd + (-I_fwd)
    let I_enc_cage := I_fwd + finSum K i_ret
    let H_ext_pair := I_enc_pair / l_loop
    let H_ext_cage := I_enc_cage / l_loop
    (I_enc_pair = 0 ∧ I_enc_cage = 0) ∧
    (H_ext_pair = 0 ∧ H_ext_cage = 0) ∧
    (K_prox_ext * sq H_ext_pair = 0 ∧ K_prox_ext * sq H_ext_cage = 0) := by
  dsimp only
  have hp : I_fwd + (-I_fwd) = 0 := add_neg_cancel I_fwd
  have hc : I_fwd + finSum K i_ret = 0 := by
    rw [h_ret, add_neg_cancel]
  have h0_div : (0 : F) / l_loop = 0 := by
    rw [div_eq_mul_inv, zero_mul]
  have h0_loss : K_prox_ext * sq (0 : F) = 0 := by
    unfold sq
    rw [mul_zero, mul_zero]
  rw [hp, hc, h0_div, h0_loss]
  exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-! ### 125.12 Electro-Thermal MHz Winding Temperature Reversal & Concrete Rational Witness -/

/-- **Theorem 125.34 (`m125_electrothermal_mhz_proximity_steady_state_temperature_reversal`)**:
    Coupling high-frequency foil AC resistance `R_ac(h)` to steady-state Fourier ambient heat transfer
    (`G_th > 0`, `T_ss(h) = T_amb + (sq I * R_ac(h)) / G_th`): whenever `R_0 / 2 < 7 * K_eddy * sq (sq h)`
    and `I ≠ 0`, **doubling copper foil thickness strictly raises steady-state winding temperature**
    (`T_ss(h) < T_ss(2 * h)`)! -/
theorem m125_electrothermal_mhz_proximity_steady_state_temperature_reversal
    {R_0 K_eddy h G_th : F} (T_amb : F) {I : F}
    (hR0 : (0 : F) < R_0) (hK : (0 : F) < K_eddy) (hh : (0 : F) < h)
    (hGth : (0 : F) < G_th) (hI : I ≠ 0)
    (h_thick : R_0 / 2 < (4 + 3 : F) * K_eddy * sq (sq h)) :
    let T_ss := fun x : F => T_amb + (sq I * m125_foil_ac_resistance R_0 K_eddy x) / G_th
    T_ss h < T_ss (2 * h) := by
  dsimp only
  have h_joule :=
    (invented_m125_more_copper_runs_hotter_thick_foil_high_frequency_paradox hR0 hK hh).2.2.1
      I hI h_thick
  have h_div :
      (sq I * m125_foil_ac_resistance R_0 K_eddy h) / G_th <
      (sq I * m125_foil_ac_resistance R_0 K_eddy (2 * h)) / G_th := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_lt_mul_of_pos_right h_joule (inv_pos hGth)
  exact OrderedField.add_lt_add_left h_div T_amb

/-- **Theorem 125.35 (`invented_m125_concrete_mhz_interleaving_microgap_and_more_copper_hotter_witness`)**:
    Concrete rational witness over ANY `OrderedField F` simultaneously verifying:
    1. `4`-layer non-interleaved proximity loss `= 84` vs. interleaved `P-S-P-S` `= 4` (`21×` reduction!),
    2. `R_ac(2) = 17 / 2 > 2 = R_ac(1)` at `R_0 = 1, K_eddy = 1` (doubling copper thickness makes AC loss
       `17 / 4 = 4.25×` WORSE!), AND
    3. `8` distributed micro-gaps cut total fringing copper loss to `1 / 8` while preserving `100%` identical
       magnetizing inductance! -/
theorem invented_m125_concrete_mhz_interleaving_microgap_and_more_copper_hotter_witness :
    let eight     := (m125_nat_to_f 8 : F)
    let seventeen := (m125_nat_to_f 17 : F)
    (((m125_multilayer_proximity_sum 4 : F) = m125_nat_to_f 84) ∧
     ((m125_interleaved_proximity_sum 4 : F) = 4) ∧
     ((m125_multilayer_proximity_sum 4 : F) / m125_interleaved_proximity_sum 4 = m125_nat_to_f 21)) ∧
    ((m125_foil_ac_resistance (1 : F) 1 1 = 2) ∧
     (m125_foil_ac_resistance (1 : F) 1 2 = seventeen / 2) ∧
     (m125_foil_ac_resistance (1 : F) 1 1 < m125_foil_ac_resistance (1 : F) 1 2) ∧
     (m125_foil_ac_resistance (1 : F) 1 2 / m125_foil_ac_resistance (1 : F) 1 1 = seventeen / 4)) ∧
    ((m125_gap_magnetizing_inductance (1 : F) 1 1 (eight * ((1 : F) / eight)) =
        m125_gap_magnetizing_inductance (1 : F) 1 1 1) ∧
     (eight * m125_single_gap_fringing_loss (1 : F) ((1 : F) / eight) = (1 : F) / eight) ∧
     (eight * m125_single_gap_fringing_loss (1 : F) ((1 : F) / eight) <
        m125_single_gap_fringing_loss (1 : F) 1)) := by
  dsimp only
  have h01 : (0 : F) < 1 := OrderedField.zero_lt_one
  have h_n1 : (m125_nat_to_f 1 : F) = 1 := zero_add 1
  have h_n2 : (m125_nat_to_f 2 : F) = 2 := by
    show ((0 : F) + 1) + 1 = 1 + 1
    rw [zero_add]
  have h_n4 : (m125_nat_to_f 4 : F) = 4 := by
    show ((((0 : F) + 1) + 1) + 1) + 1 = (1 + 1) + (1 + 1)
    rw [zero_add, add_assoc (1 + 1) 1 1]
  have h_int4 : (m125_interleaved_proximity_sum 4 : F) = 4 := by
    rw [(m125_interleaved_proximity_sum_eq (F := F) 4).2, h_n4]
  have h_rat4 :=
    (invented_m125_interleaved_primary_secondary_mmf_reset_eliminates_cubic_blowup (1 : F) 3).2.2.1
  have h_sum84 : (m125_multilayer_proximity_sum 4 : F) = m125_nat_to_f 84 := by
    calc (m125_multilayer_proximity_sum 4 : F)
      _ = ((m125_multilayer_proximity_sum 4 : F) / m125_interleaved_proximity_sum 4) *
            m125_interleaved_proximity_sum 4 := by
          rw [h_int4]
          exact (div_mul_cancel _ four_ne_zero).symm
      _ = (m125_nat_to_f 21 : F) * m125_nat_to_f 4 := by rw [h_rat4, h_int4, ← h_n4]
      _ = m125_nat_to_f 84 := ((m125_nat_to_f_add (F := F) 21 4).2).symm
  have h_rac1 : m125_foil_ac_resistance (1 : F) 1 1 = 2 := by
    unfold m125_foil_ac_resistance sq
    have h1_ne : (1 : F) ≠ 0 := ne_of_gt h01
    have h11 : (1 : F) / 1 = 1 := by
      apply eq_of_mul_right_cancel h1_ne
      rw [div_mul_cancel _ h1_ne, one_mul]
    rw [h11, mul_one, mul_one, mul_one]
    rfl
  have h_rac2 : m125_foil_ac_resistance (1 : F) 1 2 = (m125_nat_to_f 17 : F) / 2 := by
    unfold m125_foil_ac_resistance sq
    rw [one_mul]
    apply eq_of_mul_right_cancel two_ne_zero
    rw [add_mul, div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero,
        ← h_n1, ← h_n2,
        ← (m125_nat_to_f_add (F := F) 2 2).2,
        ← (m125_nat_to_f_add (F := F) 2 (2 * 2)).2,
        ← (m125_nat_to_f_add (F := F) (2 * (2 * 2)) 2).2,
        ← (m125_nat_to_f_add (F := F) 1 (2 * (2 * 2) * 2)).1]
  have h_rac_lt : m125_foil_ac_resistance (1 : F) 1 1 < m125_foil_ac_resistance (1 : F) 1 2 := by
    rw [h_rac1, h_rac2]
    apply lt_of_sub_pos
    have h_diff13 : ((m125_nat_to_f 17 : F) / 2) - 2 = (m125_nat_to_f 13 : F) / 2 := by
      apply eq_of_mul_right_cancel two_ne_zero
      rw [sub_mul, div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero]
      have h22 : (2 : F) * 2 = m125_nat_to_f 4 := by
        rw [← h_n2, ← (m125_nat_to_f_add (F := F) 2 2).2]
      have h17_split : (m125_nat_to_f 17 : F) = m125_nat_to_f 13 + m125_nat_to_f 4 :=
        (m125_nat_to_f_add (F := F) 13 4).1
      rw [h22, h17_split, add_sub_cancel]
    rw [h_diff13]
    exact div_pos (m125_nat_to_f_pos_of_succ 12) two_pos
  have h_rac_ratio :
      m125_foil_ac_resistance (1 : F) 1 2 / m125_foil_ac_resistance (1 : F) 1 1 =
      (m125_nat_to_f 17 : F) / 4 := by
    rw [h_rac2, h_rac1]
    apply eq_of_mul_right_cancel four_ne_zero
    rw [div_mul_cancel _ four_ne_zero]
    have h4_22 : (4 : F) = 2 * 2 := by
      show (4 : F) = ((1 : F) + 1) * 2
      rw [add_mul, one_mul]
      rfl
    rw [h4_22, ← mul_assoc (((m125_nat_to_f 17 : F) / 2) / 2) 2 2,
        div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero]
  let eight : F := m125_nat_to_f 8
  have h8_pos : (0 : F) < eight := m125_nat_to_f_pos_of_succ 7
  have h8_gt1 : (1 : F) < eight := by
    show (1 : F) < (m125_nat_to_f 7 : F) + 1
    have h7_pos : (0 : F) < m125_nat_to_f 7 := m125_nat_to_f_pos_of_succ 6
    have ha := OrderedField.add_lt_add_left h7_pos (1 : F)
    rw [add_zero, add_comm (1 : F) _] at ha
    exact ha
  have h_mg :=
    invented_m125_distributed_micro_gaps_preserve_inductance_collapse_fringing_loss_by_one_over_g
      (1 : F) 1 1 1 1 1 h8_pos
  have h_fr1 : m125_single_gap_fringing_loss (1 : F) 1 = 1 := by
    unfold m125_single_gap_fringing_loss sq
    rw [mul_one, mul_one]
  have h_mg_tot : eight * m125_single_gap_fringing_loss (1 : F) ((1 : F) / eight) = (1 : F) / eight := by
    rw [h_mg.2.2.1.2, h_fr1]
  have h_mg_lt :
      eight * m125_single_gap_fringing_loss (1 : F) ((1 : F) / eight) <
      m125_single_gap_fringing_loss (1 : F) 1 :=
    h_mg.2.2.2 h8_gt1 h01 (ne_of_gt h01)
  exact ⟨⟨h_sum84, h_int4, h_rat4⟩,
         ⟨h_rac1, h_rac2, h_rac_lt, h_rac_ratio⟩,
         ⟨h_mg.2.1, h_mg_tot, h_mg_lt⟩⟩

end HighFrequencyProximityFringingReversalAndTransposedLitzModule
