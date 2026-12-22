/-! ## Module 28: Emergent Third-Law Absolute-Zero Barrier, Arithmetic-Midpoint Sub-Zero Catastrophe, Exact Clausius 1854 Cyclic State-Function Theorem, & Arbitrary-Graph Inter-Node Fourier Clausius Second Law -/

section ThirdLawAndGraphClausiusModule

variable {F : Type u} [OrderedField F]

/-! ### Local Algebraic & Order Helpers (`m25_*`, `Init`-Only, Zero `Classical.choice`) -/

private theorem m25_two_mul (x : F) : 2 * x = x + x := by
  show (1 + 1) * x = x + x
  rw [add_mul, one_mul]

private theorem m25_mul_two (x : F) : x * 2 = x + x := by
  rw [mul_comm, m25_two_mul]

private theorem m25_half_add_half (x : F) : x / 2 + x / 2 = x := by
  rw [← m25_mul_two (x / 2), div_mul_cancel x two_ne_zero]

private theorem m25_one_ne_zero : (1 : F) ≠ 0 :=
  ne_of_gt OrderedField.zero_lt_one

private theorem m25_neg_ne_zero {x : F} (hx : x ≠ 0) : -x ≠ 0 := by
  intro h0
  exact hx (eq_zero_of_neg_eq_zero h0)

theorem m25_sub_ne_zero_of_ne {a b : F} (h : a ≠ b) : a - b ≠ 0 := by
  intro h0
  exact h (sub_eq_zero_iff.mp h0)

private theorem m25_add_lt_add {a b c d : F} (hab : a < b) (hcd : c < d) : a + c < b + d := by
  have h1 : a + c < b + c := by
    rw [add_comm a c, add_comm b c]
    exact OrderedField.add_lt_add_left hab c
  have h2 : b + c < b + d := OrderedField.add_lt_add_left hcd b
  exact OrderedField.lt_trans h1 h2

private theorem m25_lt_of_mul_pos_right {a b c : F} (h : a * c < b * c) (hc : (0 : F) < c) : a < b := by
  have h1 := mul_lt_mul_of_pos_right h (inv_pos hc)
  rw [← div_eq_mul_inv (a * c) c, ← div_eq_mul_inv (b * c) c,
      mul_div_cancel_right a (ne_of_gt hc), mul_div_cancel_right b (ne_of_gt hc)] at h1
  exact h1

private theorem m25_lt_of_mul_pos_left {a b c : F} (h : c * a < c * b) (hc : (0 : F) < c) : a < b := by
  rw [mul_comm c a, mul_comm c b] at h
  exact m25_lt_of_mul_pos_right h hc

theorem m25_div_lt_zero_iff_of_pos {a b : F} (hb : (0 : F) < b) :
    a / b < 0 ↔ a < 0 := by
  constructor
  · intro h
    have hm := mul_lt_mul_of_pos_right h hb
    rw [div_mul_cancel a (ne_of_gt hb), zero_mul] at hm
    exact hm
  · intro ha
    have hm := mul_lt_mul_of_pos_right ha (inv_pos hb)
    rw [← div_eq_mul_inv, zero_mul] at hm
    exact hm

private theorem m25_lt_div_iff_of_pos {a b c : F} (hc : (0 : F) < c) :
    a < b / c ↔ a * c < b := by
  constructor
  · intro h
    have hm := mul_lt_mul_of_pos_right h hc
    rw [div_mul_cancel b (ne_of_gt hc)] at hm
    exact hm
  · intro h
    have hm := mul_lt_mul_of_pos_right h (inv_pos hc)
    rw [← div_eq_mul_inv (a * c) c, mul_div_cancel_right a (ne_of_gt hc),
        ← div_eq_mul_inv b c] at hm
    exact hm

theorem m25_div_lt_iff_of_pos {a b c : F} (hc : (0 : F) < c) :
    b / c < a ↔ b < a * c := by
  constructor
  · intro h
    have hm := mul_lt_mul_of_pos_right h hc
    rw [div_mul_cancel b (ne_of_gt hc)] at hm
    exact hm
  · intro h
    have hm := mul_lt_mul_of_pos_right h (inv_pos hc)
    rw [← div_eq_mul_inv b c, ← div_eq_mul_inv (a * c) c,
        mul_div_cancel_right a (ne_of_gt hc)] at hm
    exact hm

private theorem m25_neg_div (a b : F) : (-a) / b = -(a / b) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, neg_mul]

private theorem m25_add_div (a b c : F) : (a + b) / c = a / c + b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, add_mul]

private theorem m25_sub_div (a b c : F) : (a - b) / c = a / c - b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, sub_mul]

theorem m25_neg_div_neg {a b : F} (hb : b ≠ 0) : (-a) / (-b) = a / b := by
  apply Eq.symm
  apply (eq_div_iff_mul_eq (m25_neg_ne_zero hb)).mpr
  rw [neg_mul, mul_div_cancel_left a hb]

theorem m25_sub_div_sub_swap {a b c d : F} (hcd : c ≠ d) :
    (a - b) / (c - d) = (b - a) / (d - c) := by
  have hdc : d - c ≠ 0 := m25_sub_ne_zero_of_ne (fun h => hcd h.symm)
  rw [← neg_sub b a, ← neg_sub d c]
  exact m25_neg_div_neg hdc

private theorem m25_finSum_forward_telescope (N : Nat) (f : Nat → F) :
    finSum N (fun k => f (k.val + 1) - f k.val) = f N - f 0 := by
  calc finSum N (fun k => f (k.val + 1) - f k.val)
    _ = finSum N (fun k => -(f k.val - f (k.val + 1))) :=
        finSum_congr (fun k => (neg_sub (f k.val) (f (k.val + 1))).symm)
    _ = -(finSum N (fun k => f k.val - f (k.val + 1))) := finSum_neg N _
    _ = -(f 0 - f N) := by rw [yee2d_finSum_telescope N f]
    _ = f N - f 0 := neg_sub (f 0) (f N)

/-! ### Part 1: Constructive Refutation of Naive Arithmetic-Midpoint Fourier Cooling -/

/-- **Theorem 28.1a (`arithmetic_midpoint_fourier_closed_form`)**:
    Exact closed-form next-step temperature and sub-zero equivalence for naive arithmetic-midpoint
    passive Fourier cooling `C_th * (T1 - T0) = -(dt * (G_th * ((T1 + T0) / 2 - T_amb)))`:
    with `0 < C_th`, `0 ≤ dt`, `0 ≤ G_th`, the denominator `2 * C_th + dt * G_th` is strictly positive,
    `T1 = (2 * C_th * T0 - dt * G_th * (T0 - 2 * T_amb)) / (2 * C_th + dt * G_th)`, and
    `T1 < 0 ↔ 2 * C_th * T0 < dt * G_th * (T0 - 2 * T_amb)`. -/
theorem arithmetic_midpoint_fourier_closed_form
    {C_th T0 T1 T_amb dt G_th : F}
    (hC : (0 : F) < C_th) (hdt : (0 : F) ≤ dt) (hG : (0 : F) ≤ G_th)
    (h_evol : C_th * (T1 - T0) = -(dt * (G_th * ((T1 + T0) / 2 - T_amb)))) :
    (0 : F) < 2 * C_th + dt * G_th ∧
    T1 = (2 * C_th * T0 - dt * G_th * (T0 - 2 * T_amb)) / (2 * C_th + dt * G_th) ∧
    (T1 < 0 ↔ 2 * C_th * T0 < dt * G_th * (T0 - 2 * T_amb)) := by
  have h2C : (0 : F) < 2 * C_th := OrderedField.mul_pos two_pos hC
  have hdtG : (0 : F) ≤ dt * G_th := mul_nonneg hdt hG
  have h_denom_pos : (0 : F) < 2 * C_th + dt * G_th := add_pos_of_pos_of_nonneg h2C hdtG
  have h_denom_ne : 2 * C_th + dt * G_th ≠ 0 := ne_of_gt h_denom_pos
  have h_mul2 : (C_th * (T1 - T0)) * 2 = (-(dt * (G_th * ((T1 + T0) / 2 - T_amb)))) * 2 :=
    congrArg (fun x => x * 2) h_evol
  have h_lhs : (C_th * (T1 - T0)) * 2 = 2 * C_th * T1 - 2 * C_th * T0 := by
    calc (C_th * (T1 - T0)) * 2
      _ = 2 * (C_th * (T1 - T0)) := mul_comm _ 2
      _ = (2 * C_th) * (T1 - T0) := (mul_assoc 2 C_th (T1 - T0)).symm
      _ = 2 * C_th * T1 - 2 * C_th * T0 := mul_sub (2 * C_th) T1 T0
  have h_mid2 : ((T1 + T0) / 2 - T_amb) * 2 = T1 + (T0 - 2 * T_amb) := by
    calc ((T1 + T0) / 2 - T_amb) * 2
      _ = ((T1 + T0) / 2) * 2 - T_amb * 2 := sub_mul _ T_amb 2
      _ = (T1 + T0) - 2 * T_amb := by
          rw [div_mul_cancel (T1 + T0) two_ne_zero, mul_comm T_amb 2]
      _ = T1 + (T0 - 2 * T_amb) := by
          rw [sub_eq_add_neg (T1 + T0) (2 * T_amb), add_assoc, ← sub_eq_add_neg T0 (2 * T_amb)]
  have h_rhs :
      (-(dt * (G_th * ((T1 + T0) / 2 - T_amb)))) * 2 =
        -(dt * G_th * T1) - dt * G_th * (T0 - 2 * T_amb) := by
    calc (-(dt * (G_th * ((T1 + T0) / 2 - T_amb)))) * 2
      _ = -((dt * (G_th * ((T1 + T0) / 2 - T_amb))) * 2) := neg_mul _ 2
      _ = -((dt * G_th) * (((T1 + T0) / 2 - T_amb) * 2)) := by
          rw [← mul_assoc dt G_th _, mul_assoc (dt * G_th) _ 2]
      _ = -((dt * G_th) * (T1 + (T0 - 2 * T_amb))) := by rw [h_mid2]
      _ = -(dt * G_th * T1 + dt * G_th * (T0 - 2 * T_amb)) := by rw [mul_add]
      _ = -(dt * G_th * T1) - dt * G_th * (T0 - 2 * T_amb) := by
          rw [neg_add, ← sub_eq_add_neg]
  have h_lin : (2 * C_th + dt * G_th) * T1 = 2 * C_th * T0 - dt * G_th * (T0 - 2 * T_amb) := by
    rw [h_lhs, h_rhs] at h_mul2
    have h_step1 :
        (2 * C_th * T1 - 2 * C_th * T0) + 2 * C_th * T0 =
          (-(dt * G_th * T1) - dt * G_th * (T0 - 2 * T_amb)) + 2 * C_th * T0 :=
      congrArg (fun x => x + 2 * C_th * T0) h_mul2
    rw [sub_add_cancel] at h_step1
    have h_step2 :
        dt * G_th * T1 + 2 * C_th * T1 =
          dt * G_th * T1 + ((-(dt * G_th * T1) - dt * G_th * (T0 - 2 * T_amb)) + 2 * C_th * T0) :=
      congrArg (fun x => dt * G_th * T1 + x) h_step1
    have h_simp_r :
        dt * G_th * T1 + ((-(dt * G_th * T1) - dt * G_th * (T0 - 2 * T_amb)) + 2 * C_th * T0) =
          2 * C_th * T0 - dt * G_th * (T0 - 2 * T_amb) := by
      calc dt * G_th * T1 + ((-(dt * G_th * T1) - dt * G_th * (T0 - 2 * T_amb)) + 2 * C_th * T0)
        _ = (dt * G_th * T1 + (-(dt * G_th * T1) + (-(dt * G_th * (T0 - 2 * T_amb))))) +
              2 * C_th * T0 := by
            rw [sub_eq_add_neg (-(dt * G_th * T1)) _,
                ← add_assoc (dt * G_th * T1) _ (2 * C_th * T0)]
        _ = ((dt * G_th * T1 + -(dt * G_th * T1)) + (-(dt * G_th * (T0 - 2 * T_amb)))) +
              2 * C_th * T0 := by
            rw [← add_assoc (dt * G_th * T1) (-(dt * G_th * T1)) _]
        _ = (-(dt * G_th * (T0 - 2 * T_amb))) + 2 * C_th * T0 := by
            rw [add_neg_cancel, zero_add]
        _ = 2 * C_th * T0 - dt * G_th * (T0 - 2 * T_amb) := by
            rw [add_comm, ← sub_eq_add_neg]
    rw [h_simp_r, ← add_mul (dt * G_th) (2 * C_th) T1, add_comm (dt * G_th) (2 * C_th)] at h_step2
    exact h_step2
  have h_T1 :
      T1 = (2 * C_th * T0 - dt * G_th * (T0 - 2 * T_amb)) / (2 * C_th + dt * G_th) :=
    (eq_div_iff_mul_eq h_denom_ne).mpr h_lin
  have h_lt_iff : T1 < 0 ↔ 2 * C_th * T0 < dt * G_th * (T0 - 2 * T_amb) := by
    rw [h_T1]
    refine Iff.trans (m25_div_lt_zero_iff_of_pos h_denom_pos) ?_
    constructor
    · intro hneg
      have hpos : (0 : F) < dt * G_th * (T0 - 2 * T_amb) - 2 * C_th * T0 := by
        rw [← neg_sub (2 * C_th * T0) (dt * G_th * (T0 - 2 * T_amb))]
        exact neg_pos_of_neg hneg
      exact lt_of_sub_pos hpos
    · intro hlt
      have hpos : (0 : F) < dt * G_th * (T0 - 2 * T_amb) - 2 * C_th * T0 := sub_pos_of_lt hlt
      have h1 := OrderedField.add_lt_add_left hpos (2 * C_th * T0 - dt * G_th * (T0 - 2 * T_amb))
      rw [add_zero, ← neg_sub (2 * C_th * T0) (dt * G_th * (T0 - 2 * T_amb)), add_neg_cancel] at h1
      exact h1
  exact ⟨h_denom_pos, h_T1, h_lt_iff⟩

/-- **Theorem 28.1b (`arithmetic_midpoint_fourier_subzero_violation`)**:
    Constructive Refutation of Naive Arithmetic-Midpoint Fourier Cooling:
    Whenever `0 < C_th`, `0 ≤ dt`, `0 ≤ G_th`,
    `C_th * (T1 - T0) = -(dt * (G_th * ((T1 + T0) / 2 - T_amb)))`, and
    `2 * C_th * T0 < dt * G_th * (T0 - 2 * T_amb)`, the denominator `2 * C_th + dt * G_th > 0`
    yields the unique closed-form update `T1` and strictly violates the Third-Law absolute-zero
    barrier (`T1 < 0`, unphysical sub-absolute-zero temperature)! -/
theorem arithmetic_midpoint_fourier_subzero_violation
    {C_th T0 T1 T_amb dt G_th : F}
    (hC : (0 : F) < C_th) (hdt : (0 : F) ≤ dt) (hG : (0 : F) ≤ G_th)
    (h_evol : C_th * (T1 - T0) = -(dt * (G_th * ((T1 + T0) / 2 - T_amb))))
    (h_overshoot : 2 * C_th * T0 < dt * G_th * (T0 - 2 * T_amb)) :
    (0 : F) < 2 * C_th + dt * G_th ∧
    T1 = (2 * C_th * T0 - dt * G_th * (T0 - 2 * T_amb)) / (2 * C_th + dt * G_th) ∧
    T1 < 0 := by
  have hc := arithmetic_midpoint_fourier_closed_form hC hdt hG h_evol
  exact ⟨hc.1, hc.2.1, hc.2.2.mpr h_overshoot⟩

/-- **Theorem 28.1c (`arithmetic_midpoint_positive_bath_subzero_witness`)**:
    Universal Positive-Bath Sub-Zero Witness over ANY `OrderedField F`:
    For EVERY `0 < C_th`, `0 < G_th`, and strictly positive ambient bath `0 < T_amb`, starting at
    strictly positive device temperature `T0 = 4 * T_amb > 0` and taking one valid positive time
    step `dt = ((4 + 2) * C_th) / G_th > 0`, naive arithmetic-midpoint passive cooling to the
    positive reservoir `T_amb > 0` drives `T1 = -(T_amb / 2) < 0` across absolute zero! -/
theorem arithmetic_midpoint_positive_bath_subzero_witness
    {C_th G_th T_amb : F}
    (hC : (0 : F) < C_th) (hG : (0 : F) < G_th) (hTamb : (0 : F) < T_amb) :
    let T0 := 4 * T_amb
    let dt := ((4 + 2) * C_th) / G_th
    let T1 := -(T_amb / 2)
    (0 : F) < T0 ∧ (0 : F) < dt ∧
    C_th * (T1 - T0) = -(dt * (G_th * ((T1 + T0) / 2 - T_amb))) ∧
    T1 < 0 := by
  have hT0_pos : (0 : F) < 4 * T_amb := OrderedField.mul_pos four_pos hTamb
  have h6_pos : (0 : F) < 4 + 2 := add_pos four_pos two_pos
  have hdt_pos : (0 : F) < ((4 + 2) * C_th) / G_th :=
    div_pos (OrderedField.mul_pos h6_pos hC) hG
  have hT1_neg : -(T_amb / 2) < 0 := by
    have hp : (0 : F) < T_amb / 2 := div_pos hTamb two_pos
    have h1 := OrderedField.add_lt_add_left hp (-(T_amb / 2))
    rw [add_zero, neg_add_cancel] at h1
    exact h1
  have h4 : (4 : F) = 2 + 2 := rfl
  have h_evol :
      C_th * (-(T_amb / 2) - 4 * T_amb) =
        -((((4 + 2) * C_th) / G_th) * (G_th * ((-(T_amb / 2) + 4 * T_amb) / 2 - T_amb))) := by
    apply eq_of_mul_right_cancel four_ne_zero
    have h4_split : ∀ x : F, x * 4 = (x * 2) * 2 := by
      intro x
      rw [mul_assoc]
      show x * 4 = x * ((1 + 1) * (1 + 1))
      have h22 : ((1 : F) + 1) * (1 + 1) = 4 := by
        rw [mul_add, mul_one]
        rfl
      rw [h22]
    have h_dtG : (((4 + 2) * C_th) / G_th) * G_th = (4 + 2) * C_th :=
      div_mul_cancel ((4 + 2) * C_th) (ne_of_gt hG)
    have h_half4 : (T_amb / 2) * 4 = 2 * T_amb := by
      rw [h4_split (T_amb / 2), div_mul_cancel T_amb two_ne_zero, mul_comm]
    have h_4T_2 : (4 * T_amb) - 2 * T_amb = 2 * T_amb := by
      rw [h4, add_mul, add_sub_cancel]
    have h_lhs4 : (C_th * (-(T_amb / 2) - 4 * T_amb)) * 4 = -(C_th * ((4 * 4 + 2) * T_amb)) := by
      calc (C_th * (-(T_amb / 2) - 4 * T_amb)) * 4
        _ = C_th * ((-(T_amb / 2) - 4 * T_amb) * 4) := mul_assoc C_th _ 4
        _ = C_th * ((-(T_amb / 2)) * 4 - (4 * T_amb) * 4) := by rw [sub_mul]
        _ = C_th * (-(2 * T_amb) - (4 * 4) * T_amb) := by
            rw [neg_mul, h_half4, mul_assoc 4 T_amb 4, mul_comm T_amb 4, ← mul_assoc 4 4 T_amb]
        _ = C_th * (-((4 * 4 + 2) * T_amb)) := by
            rw [sub_eq_add_neg (-(2 * T_amb)) ((4 * 4) * T_amb), ← neg_add,
                add_comm (2 * T_amb) ((4 * 4) * T_amb), ← add_mul]
        _ = -(C_th * ((4 * 4 + 2) * T_amb)) := mul_neg C_th _
    have h_mid4 : ((-(T_amb / 2) + 4 * T_amb) / 2 - T_amb) * 4 = (2 + 1) * T_amb := by
      calc ((-(T_amb / 2) + 4 * T_amb) / 2 - T_amb) * 4
        _ = (((-(T_amb / 2) + 4 * T_amb) / 2 - T_amb) * 2) * 2 := h4_split _
        _ = (((-(T_amb / 2) + 4 * T_amb) / 2) * 2 - T_amb * 2) * 2 := by rw [sub_mul]
        _ = ((-(T_amb / 2) + (4 * T_amb - 2 * T_amb))) * 2 := by
            rw [div_mul_cancel _ two_ne_zero, mul_comm T_amb 2,
                sub_eq_add_neg (-(T_amb / 2) + 4 * T_amb) (2 * T_amb),
                add_assoc, ← sub_eq_add_neg (4 * T_amb) (2 * T_amb)]
        _ = (-(T_amb / 2) + 2 * T_amb) * 2 := by rw [h_4T_2]
        _ = (-(T_amb / 2)) * 2 + (2 * T_amb) * 2 := add_mul _ _ 2
        _ = -T_amb + 4 * T_amb := by
            rw [neg_mul, div_mul_cancel T_amb two_ne_zero,
                mul_assoc 2 T_amb 2, mul_comm T_amb 2, ← mul_assoc 2 2 T_amb]
            have h22 : (2 : F) * 2 = 4 := by
              show ((1 : F) + 1) * (1 + 1) = 4
              rw [mul_add, mul_one]
              rfl
            rw [h22]
        _ = (2 + 1) * T_amb := by
            rw [add_comm (-T_amb) (4 * T_amb), ← sub_eq_add_neg]
            have h4_31 : (4 : F) = (2 + 1) + 1 := by
              show (1 + 1) + (1 + 1) = ((1 + 1) + 1) + 1
              rw [← add_assoc (1 + 1) 1 1]
            rw [h4_31, add_mul, one_mul, add_sub_cancel]
    have h6_3 : ((4 : F) + 2) * (2 + 1) = 4 * 4 + 2 := by
      have h42_2 : ((4 : F) + 2) * 2 = 4 * 2 + 4 := by
        rw [add_mul]
        have h22 : (2 : F) * 2 = 4 := by
          show ((1 : F) + 1) * (1 + 1) = 4
          rw [mul_add, mul_one]
          rfl
        rw [h22]
      calc ((4 : F) + 2) * (2 + 1)
        _ = (4 + 2) * 2 + (4 + 2) * 1 := mul_add (4 + 2) 2 1
        _ = (4 * 2 + 4) + (4 + 2) := by rw [h42_2, mul_one]
        _ = ((4 * 2 + 4) + 4) + 2 := (add_assoc (4 * 2 + 4) 4 2).symm
        _ = (4 * 2 + (4 + 4)) + 2 := by rw [add_assoc (4 * 2) 4 4]
        _ = (4 * 2 + 4 * 2) + 2 := by rw [← m25_mul_two 4]
        _ = 4 * (2 + 2) + 2 := by rw [← mul_add 4 2 2]
        _ = 4 * 4 + 2 := rfl
    have h_rhs4 :
        (-((((4 + 2) * C_th) / G_th) * (G_th * ((-(T_amb / 2) + 4 * T_amb) / 2 - T_amb)))) * 4 =
          -(C_th * ((4 * 4 + 2) * T_amb)) := by
      calc (-((((4 + 2) * C_th) / G_th) * (G_th * ((-(T_amb / 2) + 4 * T_amb) / 2 - T_amb)))) * 4
        _ = -(((((4 + 2) * C_th) / G_th) * G_th) *
              (((-(T_amb / 2) + 4 * T_amb) / 2 - T_amb) * 4)) := by
            rw [neg_mul, ← mul_assoc (((4 + 2) * C_th) / G_th) G_th _,
                mul_assoc ((((4 + 2) * C_th) / G_th) * G_th) _ 4]
        _ = -(((4 + 2) * C_th) * ((2 + 1) * T_amb)) := by rw [h_dtG, h_mid4]
        _ = -(C_th * (((4 + 2) * (2 + 1)) * T_amb)) := by
            rw [mul_comm (4 + 2) C_th, mul_assoc C_th (4 + 2) ((2 + 1) * T_amb),
                ← mul_assoc (4 + 2) (2 + 1) T_amb]
        _ = -(C_th * ((4 * 4 + 2) * T_amb)) := by rw [h6_3]
    exact h_lhs4.trans h_rhs4.symm
  exact ⟨hT0_pos, hdt_pos, h_evol, hT1_neg⟩

/-! ### Part 2: Emergent Boltzmann Positivity from Homomorphism & Third-Law Absolute-Zero Barrier -/

/-- **Theorem 28.2a (`emergent_exp_pos_from_homomorphism`)**:
    Out-of-the-Blue Emergent Exponential Positivity (ZERO positivity or monotonicity axioms!):
    Over ANY `OrderedField F`, ANY map `exp : F → F` satisfying ONLY `exp 0 = 1` and the group
    homomorphism law `exp (x + y) = exp x * exp y` automatically satisfies:
    1. `exp u = sq (exp (u / 2))`,
    2. `exp u * exp (-u) = 1`,
    3. `exp u ≠ 0`, and
    4. `0 < exp u` for ALL `u : F`! -/
theorem emergent_exp_pos_from_homomorphism {exp : F → F}
    (h_zero : exp 0 = 1)
    (h_add : ∀ x y : F, exp (x + y) = exp x * exp y) (u : F) :
    exp u = sq (exp (u / 2)) ∧
    exp u * exp (-u) = 1 ∧
    exp u ≠ 0 ∧
    (0 : F) < exp u := by
  have h_sq : exp u = sq (exp (u / 2)) := by
    unfold sq
    calc exp u
      _ = exp (u / 2 + u / 2) := congrArg exp (m25_half_add_half u).symm
      _ = exp (u / 2) * exp (u / 2) := h_add (u / 2) (u / 2)
  have h_inv : exp u * exp (-u) = 1 := by
    calc exp u * exp (-u)
      _ = exp (u + (-u)) := (h_add u (-u)).symm
      _ = exp 0 := by rw [add_neg_cancel]
      _ = 1 := h_zero
  have h_ne : exp u ≠ 0 := by
    intro h0
    have h10 : (1 : F) = 0 := by
      rw [← h_inv, h0, zero_mul]
    exact m25_one_ne_zero h10
  have h_half_ne : exp (u / 2) ≠ 0 := by
    intro hh0
    apply h_ne
    rw [h_sq]
    unfold sq
    rw [hh0, mul_zero]
  have h_pos : (0 : F) < exp u := by
    rw [h_sq]
    exact sq_pos_of_ne_zero h_half_ne
  exact ⟨h_sq, h_inv, h_ne, h_pos⟩

/-- Operational Boltzmann exponential law extended with the additive-to-multiplicative group law
    `exp (x + y) = exp x * exp y` (positivity `0 < exp u` is NOT assumed — it emerges!). -/
structure HomomorphicBoltzmannExpLaw (exp : F → F) extends BoltzmannExpLaw exp : Prop where
  exp_add : ∀ x y : F, exp (x + y) = exp x * exp y

/-- Convex Boltzmann exponential law extending `HomomorphicBoltzmannExpLaw` with the supporting
    tangent line inequality `1 + x < exp x` for `x ≠ 0`. -/
structure ConvexBoltzmannExpLaw (exp : F → F) extends HomomorphicBoltzmannExpLaw exp : Prop where
  tangent_ineq : ∀ x : F, x ≠ 0 → 1 + x < exp x

/-- **Theorem 28.2b (`emergent_boltzmann_law_from_hom_and_tangent`)**:
    Even `BoltzmannExpLaw.strict_mono` (`x < y → exp x < exp y`) is NOT an independent axiom once
    `exp 0 = 1`, `exp (x + y) = exp x * exp y`, and `∀ x ≠ 0, 1 + x < exp x` hold: strict
    monotonicity and `ConvexBoltzmannExpLaw` emerge purely algebraically! -/
theorem emergent_boltzmann_law_from_hom_and_tangent {exp : F → F}
    (h_zero : exp 0 = 1)
    (h_add : ∀ x y : F, exp (x + y) = exp x * exp y)
    (h_tan : ∀ x : F, x ≠ 0 → 1 + x < exp x) :
    ConvexBoltzmannExpLaw exp := by
  refine ⟨⟨⟨h_zero, ?_⟩, h_add⟩, h_tan⟩
  intro x y hxy
  have hd_pos : (0 : F) < y - x := sub_pos_of_lt hxy
  have hd_ne : y - x ≠ 0 := ne_of_gt hd_pos
  have h1_lt : (1 : F) < 1 + (y - x) := by
    have h0 := OrderedField.add_lt_add_left hd_pos 1
    rw [add_zero] at h0
    exact h0
  have h_gt1 : (1 : F) < exp (y - x) := OrderedField.lt_trans h1_lt (h_tan (y - x) hd_ne)
  have hx_pos : (0 : F) < exp x := (emergent_exp_pos_from_homomorphism h_zero h_add x).2.2.2
  have hm := mul_lt_mul_of_pos_left h_gt1 hx_pos
  have hy_split : x + (y - x) = y := by
    rw [add_comm, sub_add_cancel]
  rw [mul_one, ← h_add x (y - x), hy_split] at hm
  exact hm

/-- Exponential Boltzmann absolute temperature `T(u) = T_ref * exp u` parameterized by dimensionless
    logarithmic entropy coordinate `u = ln(T / T_ref) = (S - S_ref) / C_th`. -/
def tempBoltzmann (T_ref : F) (exp : F → F) (u : F) : F :=
  T_ref * exp u

/-- Cancellation-free discrete logarithmic-mean Boltzmann temperature over step `(u0, u1)`:
    `T_ln(u0, u1) = T(u0)` if `u1 = u0`, else `(T(u1) - T(u0)) / (u1 - u0)`. -/
def logMeanBoltzmann [DecidableEq F] (T_ref : F) (exp : F → F) (u0 u1 : F) : F :=
  if u1 = u0 then tempBoltzmann T_ref exp u0
  else (tempBoltzmann T_ref exp u1 - tempBoltzmann T_ref exp u0) / (u1 - u0)

theorem m25_tempBoltzmann_strict_mono {T_ref : F} {exp : F → F}
    (hexp : BoltzmannExpLaw exp) (hTref : (0 : F) < T_ref) {u0 u1 : F} (h : u0 < u1) :
    tempBoltzmann T_ref exp u0 < tempBoltzmann T_ref exp u1 := by
  unfold tempBoltzmann
  exact mul_lt_mul_of_pos_left (hexp.strict_mono u0 u1 h) hTref

theorem m25_tempBoltzmann_geom_sq {T_ref : F} {exp : F → F}
    (hexp : HomomorphicBoltzmannExpLaw exp) (u0 u1 : F) :
    tempBoltzmann T_ref exp u0 * tempBoltzmann T_ref exp u1 =
      sq (tempBoltzmann T_ref exp ((u0 + u1) / 2)) := by
  unfold tempBoltzmann sq
  calc (T_ref * exp u0) * (T_ref * exp u1)
    _ = (T_ref * T_ref) * (exp u0 * exp u1) := mul_mul_mul_comm T_ref (exp u0) T_ref (exp u1)
    _ = (T_ref * T_ref) * exp (u0 + u1) := by rw [← hexp.exp_add u0 u1]
    _ = (T_ref * T_ref) * exp ((u0 + u1) / 2 + (u0 + u1) / 2) := by
        rw [m25_half_add_half (u0 + u1)]
    _ = (T_ref * T_ref) * (exp ((u0 + u1) / 2) * exp ((u0 + u1) / 2)) := by
        rw [hexp.exp_add]
    _ = (T_ref * exp ((u0 + u1) / 2)) * (T_ref * exp ((u0 + u1) / 2)) :=
        mul_mul_mul_comm T_ref T_ref _ _

theorem m25_am_sq_sub_gm_sq (T0 T1 : F) :
    sq ((T0 + T1) / 2) - T0 * T1 = sq ((T1 - T0) / 2) := by
  apply eq_of_mul_right_cancel four_ne_zero
  have h_sq_div2_4 : ∀ x : F, sq (x / 2) * 4 = sq x := by
    intro x
    unfold sq
    have h4 : (4 : F) = 2 * 2 := by
      show 4 = ((1 : F) + 1) * (1 + 1)
      rw [mul_add, mul_one]
      rfl
    calc ((x / 2) * (x / 2)) * 4
      _ = ((x / 2) * (x / 2)) * (2 * 2) := by rw [h4]
      _ = ((x / 2) * 2) * ((x / 2) * 2) := mul_mul_mul_comm (x / 2) (x / 2) 2 2
      _ = x * x := by rw [div_mul_cancel x two_ne_zero]
  have h_lhs : (sq ((T0 + T1) / 2) - T0 * T1) * 4 = sq (T0 + T1) - (T0 * T1) * 4 := by
    rw [sub_mul, h_sq_div2_4 (T0 + T1)]
  have h_rhs : sq ((T1 - T0) / 2) * 4 = sq (T1 - T0) := h_sq_div2_4 (T1 - T0)
  have h_expand : sq (T0 + T1) - (T0 * T1) * 4 = sq (T1 - T0) := by
    unfold sq
    have h4 : (4 : F) = 2 + 2 := rfl
    have h_sum : (T0 + T1) * (T0 + T1) = (T0 * T0 + T1 * T1) + (T0 * T1) * 2 := by
      calc (T0 + T1) * (T0 + T1)
        _ = (T0 + T1) * T0 + (T0 + T1) * T1 := mul_add (T0 + T1) T0 T1
        _ = (T0 * T0 + T1 * T0) + (T0 * T1 + T1 * T1) := by rw [add_mul, add_mul]
        _ = (T0 * T0 + T0 * T1) + (T1 * T1 + T0 * T1) := by
            rw [mul_comm T1 T0, add_comm (T0 * T1) (T1 * T1)]
        _ = (T0 * T0 + T1 * T1) + (T0 * T1 + T0 * T1) := add_add_add_comm _ _ _ _
        _ = (T0 * T0 + T1 * T1) + (T0 * T1) * 2 := by rw [← m25_mul_two (T0 * T1)]
    have h_diff : (T1 - T0) * (T1 - T0) = (T0 * T0 + T1 * T1) - (T0 * T1) * 2 := by
      calc (T1 - T0) * (T1 - T0)
        _ = (T1 - T0) * T1 - (T1 - T0) * T0 := mul_sub (T1 - T0) T1 T0
        _ = (T1 * T1 - T0 * T1) - (T1 * T0 - T0 * T0) := by rw [sub_mul, sub_mul]
        _ = (T1 * T1 + -(T0 * T1)) + (-(T0 * T1) + T0 * T0) := by
            rw [mul_comm T1 T0, sub_eq_add_neg (T1 * T1) (T0 * T1),
                sub_eq_add_neg (T0 * T1) (T0 * T0),
                sub_eq_add_neg (T1 * T1 + -(T0 * T1)) _,
                neg_add, neg_neg]
        _ = (T1 * T1 + T0 * T0) + (-(T0 * T1) + -(T0 * T1)) := by
            rw [add_comm (-(T0 * T1)) (T0 * T0)]
            exact add_add_add_comm _ _ _ _
        _ = (T0 * T0 + T1 * T1) - (T0 * T1) * 2 := by
            rw [add_comm (T1 * T1) (T0 * T0), ← neg_add, ← m25_mul_two (T0 * T1),
                ← sub_eq_add_neg]
    rw [h_sum, h_diff, h4, mul_add (T0 * T1) 2 2]
    calc ((T0 * T0 + T1 * T1) + (T0 * T1) * 2) - ((T0 * T1) * 2 + (T0 * T1) * 2)
      _ = (((T0 * T0 + T1 * T1) + (T0 * T1) * 2) - (T0 * T1) * 2) - (T0 * T1) * 2 := by
          rw [sub_eq_add_neg _ ((T0 * T1) * 2 + (T0 * T1) * 2), neg_add, ← add_assoc,
              ← sub_eq_add_neg, ← sub_eq_add_neg]
      _ = (T0 * T0 + T1 * T1) - (T0 * T1) * 2 := by rw [add_sub_cancel]
  exact (h_lhs.trans h_expand).trans h_rhs.symm

/-- **Theorem 28.2c (`emergent_boltzmann_third_law_positivity`)**:
    Unconditional Third-Law Absolute-Zero Barrier & Exact Midpoint Geometric-Arithmetic Structure:
    From `HomomorphicBoltzmannExpLaw exp` and `0 < T_ref` ALONE (ZERO Third-Law positivity axioms!),
    for ALL logarithmic entropy coordinates `u, u0, u1 : F`:
    1. `0 < tempBoltzmann T_ref exp u` (strict absolute-zero barrier for all finite entropy states),
    2. `0 < logMeanBoltzmann T_ref exp u0 u1` (strict positivity for all heating, cooling, or stationary steps),
    3. `logMeanBoltzmann T_ref exp u0 u1 = logMeanBoltzmann T_ref exp u1 u0` (exact time-reversal symmetry),
    4. `tempBoltzmann T_ref exp u0 * tempBoltzmann T_ref exp u1 = sq (tempBoltzmann T_ref exp ((u0 + u1) / 2))`,
    5. `tempBoltzmann T_ref exp ((u0 + u1) / 2) ≤ (tempBoltzmann T_ref exp u0 + tempBoltzmann T_ref exp u1) / 2`. -/
theorem emergent_boltzmann_third_law_positivity [DecidableEq F]
    {T_ref : F} {exp : F → F} (hexp : HomomorphicBoltzmannExpLaw exp) (hTref : (0 : F) < T_ref)
    (u u0 u1 : F) :
    (0 : F) < tempBoltzmann T_ref exp u ∧
    (0 : F) < logMeanBoltzmann T_ref exp u0 u1 ∧
    logMeanBoltzmann T_ref exp u0 u1 = logMeanBoltzmann T_ref exp u1 u0 ∧
    tempBoltzmann T_ref exp u0 * tempBoltzmann T_ref exp u1 =
      sq (tempBoltzmann T_ref exp ((u0 + u1) / 2)) ∧
    tempBoltzmann T_ref exp ((u0 + u1) / 2) ≤
      (tempBoltzmann T_ref exp u0 + tempBoltzmann T_ref exp u1) / 2 := by
  have hT_pos : ∀ w : F, (0 : F) < tempBoltzmann T_ref exp w := by
    intro w
    unfold tempBoltzmann
    exact OrderedField.mul_pos hTref
      (emergent_exp_pos_from_homomorphism hexp.exp_zero hexp.exp_add w).2.2.2
  have hL_symm : logMeanBoltzmann T_ref exp u0 u1 = logMeanBoltzmann T_ref exp u1 u0 := by
    unfold logMeanBoltzmann
    cases (inferInstance : Decidable (u1 = u0)) with
    | isTrue heq =>
      have heq' : u0 = u1 := heq.symm
      rw [if_pos heq, if_pos heq', heq]
    | isFalse hne =>
      have hne' : u0 ≠ u1 := fun h => hne h.symm
      rw [if_neg hne, if_neg hne']
      exact m25_sub_div_sub_swap hne
  have hL_pos : (0 : F) < logMeanBoltzmann T_ref exp u0 u1 := by
    unfold logMeanBoltzmann
    cases (inferInstance : Decidable (u1 = u0)) with
    | isTrue heq =>
      rw [if_pos heq]
      exact hT_pos u0
    | isFalse hne =>
      rw [if_neg hne]
      cases OrderedField.lt_trichotomy u0 u1 with
      | inl hlt =>
        have hT_lt := m25_tempBoltzmann_strict_mono hexp.toBoltzmannExpLaw hTref hlt
        exact div_pos (sub_pos_of_lt hT_lt) (sub_pos_of_lt hlt)
      | inr hrest =>
        cases hrest with
        | inl heq => exact False.elim (hne heq.symm)
        | inr hgt =>
          rw [m25_sub_div_sub_swap hne]
          have hT_gt := m25_tempBoltzmann_strict_mono hexp.toBoltzmannExpLaw hTref hgt
          exact div_pos (sub_pos_of_lt hT_gt) (sub_pos_of_lt hgt)
  have h_geom := m25_tempBoltzmann_geom_sq (T_ref := T_ref) hexp u0 u1
  have h_am_gm :
      tempBoltzmann T_ref exp ((u0 + u1) / 2) ≤
        (tempBoltzmann T_ref exp u0 + tempBoltzmann T_ref exp u1) / 2 := by
    let G := tempBoltzmann T_ref exp ((u0 + u1) / 2)
    let A := (tempBoltzmann T_ref exp u0 + tempBoltzmann T_ref exp u1) / 2
    have hG_pos : (0 : F) < G := hT_pos ((u0 + u1) / 2)
    have hA_pos : (0 : F) < A :=
      div_pos (add_pos (hT_pos u0) (hT_pos u1)) two_pos
    have hsum_pos : (0 : F) < A + G := add_pos hA_pos hG_pos
    have h_diff_sq : (A - G) * (A + G) = sq ((tempBoltzmann T_ref exp u1 - tempBoltzmann T_ref exp u0) / 2) := by
      have h1 : (A - G) * (A + G) = sq A - sq G := by
        unfold sq
        calc (A - G) * (A + G)
          _ = (A - G) * A + (A - G) * G := mul_add (A - G) A G
          _ = (A * A - G * A) + (A * G - G * G) := by rw [sub_mul, sub_mul]
          _ = (A * A - A * G) + (A * G - G * G) := by rw [mul_comm G A]
          _ = A * A - G * G := sub_add_sub_cancel (A * A) (A * G) (G * G)
      rw [h1, ← h_geom]
      exact m25_am_sq_sub_gm_sq _ _
    have h_prod_nn : (0 : F) ≤ (A - G) * (A + G) := by
      rw [h_diff_sq]
      exact sq_nonneg _
    apply hyst_sub_nonneg_iff.mp
    have h_quot : A - G = ((A - G) * (A + G)) / (A + G) :=
      (mul_div_cancel_right (A - G) (ne_of_gt hsum_pos)).symm
    rw [h_quot, div_eq_mul_inv]
    exact mul_nonneg h_prod_nn (le_of_lt (inv_pos hsum_pos))
  exact ⟨hT_pos u, hL_pos, hL_symm, h_geom, h_am_gm⟩

/-- **Theorem 28.2d (`emergent_logMean_strict_sandwich`)**:
    Strict Temperature Sandwich of `logMeanBoltzmann` under `ConvexBoltzmannExpLaw`:
    Whenever `u0 < u1`, `tempBoltzmann T_ref exp u0 < logMeanBoltzmann T_ref exp u0 u1` AND
    `logMeanBoltzmann T_ref exp u0 u1 < tempBoltzmann T_ref exp u1`, plus strict AM-GM inequality
    `tempBoltzmann T_ref exp ((u0 + u1) / 2) < (tempBoltzmann T_ref exp u0 + tempBoltzmann T_ref exp u1) / 2`! -/
theorem emergent_logMean_strict_sandwich [DecidableEq F]
    {T_ref : F} {exp : F → F} (hexp : ConvexBoltzmannExpLaw exp) (hTref : (0 : F) < T_ref)
    {u0 u1 : F} (h_lt : u0 < u1) :
    tempBoltzmann T_ref exp u0 < logMeanBoltzmann T_ref exp u0 u1 ∧
    logMeanBoltzmann T_ref exp u0 u1 < tempBoltzmann T_ref exp u1 ∧
    tempBoltzmann T_ref exp ((u0 + u1) / 2) <
      (tempBoltzmann T_ref exp u0 + tempBoltzmann T_ref exp u1) / 2 := by
  have hdu_pos : (0 : F) < u1 - u0 := sub_pos_of_lt h_lt
  have hdu_ne : u1 - u0 ≠ 0 := ne_of_gt hdu_pos
  have hne : u1 ≠ u0 := ne_of_gt h_lt
  have hT0_pos : (0 : F) < tempBoltzmann T_ref exp u0 :=
    (emergent_boltzmann_third_law_positivity hexp.toHomomorphicBoltzmannExpLaw hTref u0 u0 u1).1
  have hT1_pos : (0 : F) < tempBoltzmann T_ref exp u1 :=
    (emergent_boltzmann_third_law_positivity hexp.toHomomorphicBoltzmannExpLaw hTref u1 u0 u1).1
  have h_unfold :
      logMeanBoltzmann T_ref exp u0 u1 =
        (tempBoltzmann T_ref exp u1 - tempBoltzmann T_ref exp u0) / (u1 - u0) := by
    unfold logMeanBoltzmann
    rw [if_neg hne]
  have h_low : tempBoltzmann T_ref exp u0 < logMeanBoltzmann T_ref exp u0 u1 := by
    rw [h_unfold]
    apply (m25_lt_div_iff_of_pos hdu_pos).mpr
    have h_tan_pos : 1 + (u1 - u0) < exp (u1 - u0) := hexp.tangent_ineq (u1 - u0) hdu_ne
    have hm := mul_lt_mul_of_pos_left h_tan_pos hT0_pos
    have h_prod : tempBoltzmann T_ref exp u0 * exp (u1 - u0) = tempBoltzmann T_ref exp u1 := by
      unfold tempBoltzmann
      rw [mul_assoc, ← hexp.exp_add u0 (u1 - u0), add_comm u0 (u1 - u0), sub_add_cancel]
    rw [mul_add, mul_one, h_prod] at hm
    have h1 := OrderedField.add_lt_add_left hm (-(tempBoltzmann T_ref exp u0))
    rw [← add_assoc, neg_add_cancel, zero_add,
        add_comm (-(tempBoltzmann T_ref exp u0)) (tempBoltzmann T_ref exp u1),
        ← sub_eq_add_neg] at h1
    exact h1
  have h_high : logMeanBoltzmann T_ref exp u0 u1 < tempBoltzmann T_ref exp u1 := by
    rw [h_unfold]
    apply (m25_div_lt_iff_of_pos hdu_pos).mpr
    have hndu_ne : u0 - u1 ≠ 0 := by
      rw [← neg_sub u1 u0]
      exact m25_neg_ne_zero hdu_ne
    have h_tan_neg : 1 + (u0 - u1) < exp (u0 - u1) := hexp.tangent_ineq (u0 - u1) hndu_ne
    have hm := mul_lt_mul_of_pos_left h_tan_neg hT1_pos
    have h_prod : tempBoltzmann T_ref exp u1 * exp (u0 - u1) = tempBoltzmann T_ref exp u0 := by
      unfold tempBoltzmann
      rw [mul_assoc, ← hexp.exp_add u1 (u0 - u1), add_comm u1 (u0 - u1), sub_add_cancel]
    rw [mul_add, mul_one, h_prod, ← neg_sub u1 u0, mul_neg, ← sub_eq_add_neg] at hm
    have h1 := OrderedField.add_lt_add_left hm (tempBoltzmann T_ref exp u1 * (u1 - u0))
    rw [add_comm (tempBoltzmann T_ref exp u1 * (u1 - u0))
                 (tempBoltzmann T_ref exp u1 - tempBoltzmann T_ref exp u1 * (u1 - u0)),
        sub_add_cancel] at h1
    have h2 := OrderedField.add_lt_add_left h1 (-(tempBoltzmann T_ref exp u0))
    rw [add_comm (-(tempBoltzmann T_ref exp u0)) (tempBoltzmann T_ref exp u1),
        ← sub_eq_add_neg,
        add_comm (tempBoltzmann T_ref exp u1 * (u1 - u0)) (tempBoltzmann T_ref exp u0),
        ← add_assoc, neg_add_cancel, zero_add] at h2
    exact h2
  have h_am_gm_strict :
      tempBoltzmann T_ref exp ((u0 + u1) / 2) <
        (tempBoltzmann T_ref exp u0 + tempBoltzmann T_ref exp u1) / 2 := by
    let G := tempBoltzmann T_ref exp ((u0 + u1) / 2)
    let A := (tempBoltzmann T_ref exp u0 + tempBoltzmann T_ref exp u1) / 2
    have hG_pos : (0 : F) < G :=
      (emergent_boltzmann_third_law_positivity hexp.toHomomorphicBoltzmannExpLaw hTref ((u0 + u1) / 2) u0 u1).1
    have hA_pos : (0 : F) < A := div_pos (add_pos hT0_pos hT1_pos) two_pos
    have hsum_pos : (0 : F) < A + G := add_pos hA_pos hG_pos
    have hT_lt := m25_tempBoltzmann_strict_mono hexp.toBoltzmannExpLaw hTref h_lt
    have hhalf_pos : (0 : F) < (tempBoltzmann T_ref exp u1 - tempBoltzmann T_ref exp u0) / 2 :=
      div_pos (sub_pos_of_lt hT_lt) two_pos
    have h_diff_sq :
        (A - G) * (A + G) = sq ((tempBoltzmann T_ref exp u1 - tempBoltzmann T_ref exp u0) / 2) := by
      have h1 : (A - G) * (A + G) = sq A - sq G := by
        unfold sq
        calc (A - G) * (A + G)
          _ = (A - G) * A + (A - G) * G := mul_add (A - G) A G
          _ = (A * A - G * A) + (A * G - G * G) := by rw [sub_mul, sub_mul]
          _ = (A * A - A * G) + (A * G - G * G) := by rw [mul_comm G A]
          _ = A * A - G * G := sub_add_sub_cancel (A * A) (A * G) (G * G)
      rw [h1, ← m25_tempBoltzmann_geom_sq hexp.toHomomorphicBoltzmannExpLaw u0 u1]
      exact m25_am_sq_sub_gm_sq _ _
    have h_prod_pos : (0 : F) < (A - G) * (A + G) := by
      rw [h_diff_sq]
      exact sq_pos_of_ne_zero (ne_of_gt hhalf_pos)
    have h_quot : A - G = ((A - G) * (A + G)) / (A + G) :=
      (mul_div_cancel_right (A - G) (ne_of_gt hsum_pos)).symm
    apply lt_of_sub_pos
    rw [h_quot]
    exact div_pos h_prod_pos hsum_pos
  exact ⟨h_low, h_high, h_am_gm_strict⟩

/-- **Theorem 28.2e (`emergent_logMean_minF_maxF_sandwich`)**:
    Symmetric `minF / maxF` Strict Sandwich for ANY `u0 ≠ u1` under `ConvexBoltzmannExpLaw`:
    `minF (T(u0)) (T(u1)) < logMeanBoltzmann u0 u1 < maxF (T(u0)) (T(u1))`. -/
theorem emergent_logMean_minF_maxF_sandwich [DecidableEq F]
    [DecidableRel (fun a b : F => a < b)]
    {T_ref : F} {exp : F → F} (hexp : ConvexBoltzmannExpLaw exp) (hTref : (0 : F) < T_ref)
    {u0 u1 : F} (hne : u0 ≠ u1) :
    minF (tempBoltzmann T_ref exp u0) (tempBoltzmann T_ref exp u1) <
      logMeanBoltzmann T_ref exp u0 u1 ∧
    logMeanBoltzmann T_ref exp u0 u1 <
      maxF (tempBoltzmann T_ref exp u0) (tempBoltzmann T_ref exp u1) := by
  cases OrderedField.lt_trichotomy u0 u1 with
  | inl hlt =>
    have hs := emergent_logMean_strict_sandwich hexp hTref hlt
    have hT_lt := m25_tempBoltzmann_strict_mono hexp.toBoltzmannExpLaw hTref hlt
    have hmin :
        minF (tempBoltzmann T_ref exp u0) (tempBoltzmann T_ref exp u1) =
          tempBoltzmann T_ref exp u0 := by
      unfold minF
      have hnot : ¬ (tempBoltzmann T_ref exp u1 < tempBoltzmann T_ref exp u0) :=
        hyst_not_lt_iff_le.mpr (le_of_lt hT_lt)
      rw [if_neg hnot]
    have hmax :
        maxF (tempBoltzmann T_ref exp u0) (tempBoltzmann T_ref exp u1) =
          tempBoltzmann T_ref exp u1 := by
      unfold maxF
      rw [if_pos hT_lt]
    rw [hmin, hmax]
    exact ⟨hs.1, hs.2.1⟩
  | inr hrest =>
    cases hrest with
    | inl heq => exact False.elim (hne heq)
    | inr hgt =>
      have hs := emergent_logMean_strict_sandwich hexp hTref hgt
      have hsymm :=
        (emergent_boltzmann_third_law_positivity hexp.toHomomorphicBoltzmannExpLaw hTref u0 u1 u0).2.2.1
      have hT_gt := m25_tempBoltzmann_strict_mono hexp.toBoltzmannExpLaw hTref hgt
      have hmin :
          minF (tempBoltzmann T_ref exp u0) (tempBoltzmann T_ref exp u1) =
            tempBoltzmann T_ref exp u1 := by
        unfold minF
        rw [if_pos hT_gt]
      have hmax :
          maxF (tempBoltzmann T_ref exp u0) (tempBoltzmann T_ref exp u1) =
            tempBoltzmann T_ref exp u0 := by
        unfold maxF
        have hnot : ¬ (tempBoltzmann T_ref exp u0 < tempBoltzmann T_ref exp u1) :=
          hyst_not_lt_iff_le.mpr (le_of_lt hT_gt)
        rw [if_neg hnot]
      rw [hmin, hmax, ← hsymm]
      exact ⟨hs.1, hs.2.1⟩

/-- **Theorem 28.2f (`emergent_geometric_logarithmic_mean_inequality`)**:
    Strict Geometric-Logarithmic Mean Inequality (`G < L` and `T(u0) * T(u1) < sq L`) over ANY
    `OrderedField F` from the quadratic exponential lower bound `∀ x > 0, 1 + x + sq x / 2 < exp x`,
    proved via the exact quartic polynomial identity
    `sq (2 + 2 d + sq d) = (4 + 4 d (2 + 2 d + sq d)) + sq (sq d)`! -/
theorem emergent_geometric_logarithmic_mean_inequality [DecidableEq F]
    {T_ref : F} {exp : F → F} (hexp : HomomorphicBoltzmannExpLaw exp) (hTref : (0 : F) < T_ref)
    (h_quad : ∀ x : F, (0 : F) < x → 1 + x + sq x / 2 < exp x)
    {u0 u1 : F} (hne : u0 ≠ u1) :
    tempBoltzmann T_ref exp ((u0 + u1) / 2) < logMeanBoltzmann T_ref exp u0 u1 ∧
    tempBoltzmann T_ref exp u0 * tempBoltzmann T_ref exp u1 <
      sq (logMeanBoltzmann T_ref exp u0 u1) := by
  have h_core :
      ∀ {a b : F}, a < b →
        tempBoltzmann T_ref exp ((a + b) / 2) < logMeanBoltzmann T_ref exp a b := by
    intro a b hab
    let d := (b - a) / 2
    have hba_pos : (0 : F) < b - a := sub_pos_of_lt hab
    have hd_pos : (0 : F) < d := div_pos hba_pos two_pos
    have hd_ne : d ≠ 0 := ne_of_gt hd_pos
    let P := 1 + d + sq d / 2
    have hsqd_pos : (0 : F) < sq d / 2 := div_pos (sq_pos_of_ne_zero hd_ne) two_pos
    have hP_pos : (0 : F) < P :=
      add_pos (add_pos OrderedField.zero_lt_one hd_pos) hsqd_pos
    have hP_lt_exp : P < exp d := h_quad d hd_pos
    have hexp_inv : exp d * exp (-d) = 1 :=
      (emergent_exp_pos_from_homomorphism hexp.exp_zero hexp.exp_add d).2.1
    have hexp_nd_pos : (0 : F) < exp (-d) :=
      (emergent_exp_pos_from_homomorphism hexp.exp_zero hexp.exp_add (-d)).2.2.2
    have h_inv_lt : exp (-d) < inv P := by
      have hm := mul_lt_mul_of_pos_right hP_lt_exp (OrderedField.mul_pos (inv_pos hP_pos) hexp_nd_pos)
      have hl : P * (inv P * exp (-d)) = exp (-d) := by
        rw [← mul_assoc P (inv P) (exp (-d)), mul_inv_cancel (ne_of_gt hP_pos), one_mul]
      have hr : exp d * (inv P * exp (-d)) = inv P := by
        rw [mul_comm (inv P) (exp (-d)), ← mul_assoc (exp d) (exp (-d)) (inv P), hexp_inv, one_mul]
      rw [hl, hr] at hm
      exact hm
    have h_neg_inv : -(inv P) < -(exp (-d)) := by
      have h1 := OrderedField.add_lt_add_left h_inv_lt (-(inv P) + -(exp (-d)))
      have hl : (-(inv P) + -(exp (-d))) + exp (-d) = -(inv P) := by
        rw [add_assoc, neg_add_cancel, add_zero]
      have hr : (-(inv P) + -(exp (-d))) + inv P = -(exp (-d)) := by
        rw [add_comm (-(inv P)) (-(exp (-d))), add_assoc, neg_add_cancel, add_zero]
      rw [hl, hr] at h1
      exact h1
    have h_P_sub_lt : P - inv P < exp d - exp (-d) := by
      rw [sub_eq_add_neg P (inv P), sub_eq_add_neg (exp d) (exp (-d))]
      exact m25_add_lt_add hP_lt_exp h_neg_inv
    have h_quartic : 4 + (4 * d) * (2 * P) < sq (2 * P) := by
      have h2P : 2 * P = (2 + 2 * d) + sq d := by
        unfold P
        calc 2 * ((1 + d) + sq d / 2)
          _ = 2 * (1 + d) + 2 * (sq d / 2) := mul_add 2 (1 + d) (sq d / 2)
          _ = (2 * 1 + 2 * d) + sq d := by
              rw [mul_add 2 1 d, mul_comm 2 (sq d / 2), div_mul_cancel (sq d) two_ne_zero]
          _ = (2 + 2 * d) + sq d := by rw [mul_one]
      have h_id : sq (2 * P) = (4 + (4 * d) * (2 * P)) + sq (sq d) := by
        rw [h2P]
        unfold sq
        let A0 := 2 + 2 * d
        let B0 := d * d
        show (A0 + B0) * (A0 + B0) = (4 + (4 * d) * (A0 + B0)) + B0 * B0
        have h22 : (2 : F) * 2 = 4 := by
          show ((1 : F) + 1) * (1 + 1) = 4
          rw [mul_add, mul_one]
          rfl
        have h_a2 : A0 * A0 = (4 + (4 * d) * 2) + 4 * B0 := by
          unfold A0 B0
          calc (2 + 2 * d) * (2 + 2 * d)
            _ = (2 + 2 * d) * 2 + (2 + 2 * d) * (2 * d) := mul_add (2 + 2 * d) 2 (2 * d)
            _ = (2 * 2 + (2 * d) * 2) + (2 * (2 * d) + (2 * d) * (2 * d)) := by
                rw [add_mul, add_mul]
            _ = (4 + (2 * 2) * d) + ((2 * 2) * d + (2 * 2) * (d * d)) := by
                rw [h22, mul_comm (2 * d) 2, ← mul_assoc 2 2 d,
                    mul_mul_mul_comm 2 d 2 d, h22]
            _ = (4 + (4 * d + 4 * d)) + 4 * (d * d) := by
                rw [h22, add_assoc 4 (4 * d) (4 * d + 4 * (d * d)),
                    ← add_assoc (4 * d) (4 * d) (4 * (d * d)),
                    ← add_assoc 4 (4 * d + 4 * d) (4 * (d * d))]
            _ = (4 + (4 * d) * 2) + 4 * (d * d) := by rw [← m25_mul_two (4 * d)]
        have h_cross : A0 * B0 + B0 * A0 = 4 * B0 + (4 * d) * B0 := by
          unfold A0 B0
          rw [mul_comm (d * d) (2 + 2 * d), ← m25_two_mul ((2 + 2 * d) * (d * d)),
              ← mul_assoc 2 (2 + 2 * d) (d * d), mul_add 2 2 (2 * d), h22,
              ← mul_assoc 2 2 d, h22, add_mul 4 (4 * d) (d * d)]
        have h8 : 4 * B0 + 4 * B0 = (4 * d) * (2 * d) := by
          unfold B0
          calc 4 * (d * d) + 4 * (d * d)
            _ = (4 + 4) * (d * d) := (add_mul 4 4 (d * d)).symm
            _ = (4 * 2) * (d * d) := by rw [← m25_mul_two 4]
            _ = (4 * d) * (2 * d) := mul_mul_mul_comm 4 2 d d
        calc (A0 + B0) * (A0 + B0)
          _ = (A0 + B0) * A0 + (A0 + B0) * B0 := mul_add (A0 + B0) A0 B0
          _ = (A0 * A0 + B0 * A0) + (A0 * B0 + B0 * B0) := by
              rw [add_mul A0 B0 A0, add_mul A0 B0 B0]
          _ = A0 * A0 + ((A0 * B0 + B0 * A0) + B0 * B0) := by
              rw [add_assoc (A0 * A0) (B0 * A0) (A0 * B0 + B0 * B0),
                  ← add_assoc (B0 * A0) (A0 * B0) (B0 * B0),
                  add_comm (B0 * A0) (A0 * B0)]
          _ = ((4 + (4 * d) * 2) + 4 * B0) + ((4 * B0 + (4 * d) * B0) + B0 * B0) := by
              rw [h_a2, h_cross]
          _ = (4 + ((4 * d) * 2 + ((4 * B0 + 4 * B0) + (4 * d) * B0))) + B0 * B0 := by
              rw [← add_assoc ((4 + (4 * d) * 2) + 4 * B0) (4 * B0 + (4 * d) * B0) (B0 * B0),
                  add_assoc (4 + (4 * d) * 2) (4 * B0) (4 * B0 + (4 * d) * B0),
                  ← add_assoc (4 * B0) (4 * B0) ((4 * d) * B0),
                  add_assoc 4 ((4 * d) * 2) _]
          _ = (4 + (4 * d) * (A0 + B0)) + B0 * B0 := by
              rw [h8, ← mul_add (4 * d) (2 * d) B0, ← mul_add (4 * d) 2 (2 * d + B0)]
              unfold A0
              rw [← add_assoc 2 (2 * d) B0]
      have h_d4_pos : (0 : F) < sq (sq d) :=
        sq_pos_of_ne_zero (ne_of_gt (sq_pos_of_ne_zero hd_ne))
      have h1 := OrderedField.add_lt_add_left h_d4_pos (4 + (4 * d) * (2 * P))
      rw [add_zero, ← h_id] at h1
      exact h1
    have h_2d_lt : 2 * d < P - inv P := by
      have h_sq4 : sq (2 * P) = 4 * sq P := by
        unfold sq
        have h22 : (2 : F) * 2 = 4 := by
          show ((1 : F) + 1) * (1 + 1) = 4
          rw [mul_add, mul_one]
          rfl
        rw [mul_mul_mul_comm 2 P 2 P, h22]
      have h_lhs4 : 4 + (4 * d) * (2 * P) = 4 * (1 + (2 * d) * P) := by
        calc 4 + (4 * d) * (2 * P)
          _ = 4 * 1 + (4 * 2) * (d * P) := by
              rw [mul_one, mul_mul_mul_comm 4 d 2 P]
          _ = 4 * 1 + 4 * (2 * (d * P)) := by rw [mul_assoc 4 2 (d * P)]
          _ = 4 * (1 + (2 * d) * P) := by
              rw [← mul_assoc 2 d P, ← mul_add 4 1 ((2 * d) * P)]
      rw [h_sq4, h_lhs4] at h_quartic
      have h_poly : 1 + (2 * d) * P < sq P := m25_lt_of_mul_pos_left h_quartic four_pos
      have hm := mul_lt_mul_of_pos_right h_poly (inv_pos hP_pos)
      unfold sq at hm
      rw [add_mul, one_mul, mul_assoc (2 * d) P (inv P), mul_inv_cancel (ne_of_gt hP_pos),
          mul_one, mul_assoc P P (inv P), mul_inv_cancel (ne_of_gt hP_pos), mul_one] at hm
      have h1 := OrderedField.add_lt_add_left hm (-(inv P))
      rw [← add_assoc, neg_add_cancel, zero_add, add_comm (-(inv P)) P, ← sub_eq_add_neg] at h1
      exact h1
    have h_sinh : 2 * d < exp d - exp (-d) := OrderedField.lt_trans h_2d_lt h_P_sub_lt
    let G := tempBoltzmann T_ref exp ((a + b) / 2)
    have hG_pos : (0 : F) < G :=
      (emergent_boltzmann_third_law_positivity hexp hTref ((a + b) / 2) a b).1
    have hb_eq : (a + b) / 2 + d = b := by
      unfold d
      apply eq_of_mul_right_cancel two_ne_zero
      calc ((a + b) / 2 + (b - a) / 2) * 2
        _ = ((a + b) / 2) * 2 + ((b - a) / 2) * 2 := add_mul _ _ 2
        _ = (b + a) + (b + (-a)) := by
            rw [div_mul_cancel (a + b) two_ne_zero, div_mul_cancel (b - a) two_ne_zero,
                add_comm a b, sub_eq_add_neg b a]
        _ = (b + b) + (a + (-a)) := add_add_add_comm b a b (-a)
        _ = b * 2 := by rw [add_neg_cancel, add_zero, ← m25_mul_two b]
    have ha_eq : (a + b) / 2 + (-d) = a := by
      unfold d
      apply eq_of_mul_right_cancel two_ne_zero
      calc ((a + b) / 2 + -((b - a) / 2)) * 2
        _ = ((a + b) / 2) * 2 + (-((b - a) / 2)) * 2 := add_mul _ _ 2
        _ = (a + b) + (a + (-b)) := by
            rw [div_mul_cancel (a + b) two_ne_zero, neg_mul,
                div_mul_cancel (b - a) two_ne_zero, neg_sub b a, sub_eq_add_neg a b]
        _ = (a + a) + (b + (-b)) := add_add_add_comm a b a (-b)
        _ = a * 2 := by rw [add_neg_cancel, add_zero, ← m25_mul_two a]
    have hTb : tempBoltzmann T_ref exp b = G * exp d := by
      calc tempBoltzmann T_ref exp b
        _ = tempBoltzmann T_ref exp ((a + b) / 2 + d) :=
            congrArg (tempBoltzmann T_ref exp) hb_eq.symm
        _ = T_ref * (exp ((a + b) / 2) * exp d) := by
            unfold tempBoltzmann
            rw [hexp.exp_add]
        _ = G * exp d := (mul_assoc T_ref _ _).symm
    have hTa : tempBoltzmann T_ref exp a = G * exp (-d) := by
      calc tempBoltzmann T_ref exp a
        _ = tempBoltzmann T_ref exp ((a + b) / 2 + (-d)) :=
            congrArg (tempBoltzmann T_ref exp) ha_eq.symm
        _ = T_ref * (exp ((a + b) / 2) * exp (-d)) := by
            unfold tempBoltzmann
            rw [hexp.exp_add]
        _ = G * exp (-d) := (mul_assoc T_ref _ _).symm
    have h2d_eq : b - a = 2 * d := by
      unfold d
      rw [mul_comm 2 ((b - a) / 2), div_mul_cancel (b - a) two_ne_zero]
    have h2d_pos : (0 : F) < 2 * d := by
      rw [← h2d_eq]
      exact hba_pos
    have h_unfold : logMeanBoltzmann T_ref exp a b = (G * (exp d - exp (-d))) / (2 * d) := by
      unfold logMeanBoltzmann
      rw [if_neg (ne_of_gt hab), hTb, hTa, ← mul_sub G (exp d) (exp (-d)), h2d_eq]
    rw [h_unfold]
    apply (m25_lt_div_iff_of_pos h2d_pos).mpr
    exact mul_lt_mul_of_pos_left h_sinh hG_pos
  have hGL : tempBoltzmann T_ref exp ((u0 + u1) / 2) < logMeanBoltzmann T_ref exp u0 u1 := by
    cases OrderedField.lt_trichotomy u0 u1 with
    | inl hlt => exact h_core hlt
    | inr hrest =>
      cases hrest with
      | inl heq => exact False.elim (hne heq)
      | inr hgt =>
        have hs := (emergent_boltzmann_third_law_positivity hexp hTref u0 u0 u1).2.2.1
        rw [hs, add_comm u0 u1]
        exact h_core hgt
  have h_sq_lt :
      tempBoltzmann T_ref exp u0 * tempBoltzmann T_ref exp u1 <
        sq (logMeanBoltzmann T_ref exp u0 u1) := by
    rw [m25_tempBoltzmann_geom_sq hexp u0 u1]
    unfold sq
    have hG_pos :=
      (emergent_boltzmann_third_law_positivity hexp hTref ((u0 + u1) / 2) u0 u1).1
    have hL_pos :=
      (emergent_boltzmann_third_law_positivity hexp hTref u0 u0 u1).2.1
    have h1 := mul_lt_mul_of_pos_right hGL hG_pos
    have h2 := mul_lt_mul_of_pos_left hGL hL_pos
    exact OrderedField.lt_trans h1 h2
  exact ⟨hGL, h_sq_lt⟩

/-- **Theorem 28.2g (`emergent_full_geom_log_arith_mean_hierarchy`)**:
    Complete Strict Geometric < Logarithmic < Arithmetic Mean Hierarchy (`G < L < A`) over ANY
    `OrderedField F` from the quadratic lower bound `1 + x + sq x / 2 < exp x` (`0 < x`) and
    Padé `[1/1]` upper bound `(1 - d) * exp (2 * d) < 1 + d` (`0 < d`)! -/
theorem emergent_full_geom_log_arith_mean_hierarchy [DecidableEq F]
    {T_ref : F} {exp : F → F} (hexp : HomomorphicBoltzmannExpLaw exp) (hTref : (0 : F) < T_ref)
    (h_quad : ∀ x : F, (0 : F) < x → 1 + x + sq x / 2 < exp x)
    (h_pade : ∀ d : F, (0 : F) < d → (1 - d) * exp (2 * d) < 1 + d)
    {u0 u1 : F} (hne : u0 ≠ u1) :
    tempBoltzmann T_ref exp ((u0 + u1) / 2) < logMeanBoltzmann T_ref exp u0 u1 ∧
    tempBoltzmann T_ref exp u0 * tempBoltzmann T_ref exp u1 <
      sq (logMeanBoltzmann T_ref exp u0 u1) ∧
    logMeanBoltzmann T_ref exp u0 u1 <
      (tempBoltzmann T_ref exp u0 + tempBoltzmann T_ref exp u1) / 2 := by
  have hGL := emergent_geometric_logarithmic_mean_inequality hexp hTref h_quad hne
  have hLA_core :
      ∀ {a b : F}, a < b →
        logMeanBoltzmann T_ref exp a b <
          (tempBoltzmann T_ref exp a + tempBoltzmann T_ref exp b) / 2 := by
    intro a b hab
    let d := (b - a) / 2
    have hba_pos : (0 : F) < b - a := sub_pos_of_lt hab
    have hd_pos : (0 : F) < d := div_pos hba_pos two_pos
    have h2d_eq : 2 * d = b - a := by
      unfold d
      rw [mul_comm 2 ((b - a) / 2), div_mul_cancel (b - a) two_ne_zero]
    have h2d_pos : (0 : F) < 2 * d := by
      rw [h2d_eq]
      exact hba_pos
    have hb_eq : a + 2 * d = b := by
      rw [h2d_eq, add_comm, sub_add_cancel]
    let Ta := tempBoltzmann T_ref exp a
    have hTa_pos : (0 : F) < Ta :=
      (emergent_boltzmann_third_law_positivity hexp hTref a a b).1
    have hTb : tempBoltzmann T_ref exp b = Ta * exp (2 * d) := by
      calc tempBoltzmann T_ref exp b
        _ = tempBoltzmann T_ref exp (a + 2 * d) :=
            congrArg (tempBoltzmann T_ref exp) hb_eq.symm
        _ = T_ref * (exp a * exp (2 * d)) := by
            unfold tempBoltzmann
            rw [hexp.exp_add]
        _ = Ta * exp (2 * d) := (mul_assoc T_ref _ _).symm
    have hL_eq : logMeanBoltzmann T_ref exp a b = (Ta * (exp (2 * d) - 1)) / (2 * d) := by
      unfold logMeanBoltzmann
      rw [if_neg (ne_of_gt hab), hTb, ← h2d_eq]
      have h_num : Ta * exp (2 * d) - tempBoltzmann T_ref exp a = Ta * (exp (2 * d) - 1) := by
        show Ta * exp (2 * d) - Ta = Ta * (exp (2 * d) - 1)
        rw [mul_sub, mul_one]
      rw [h_num]
    have hA_eq :
        (tempBoltzmann T_ref exp a + tempBoltzmann T_ref exp b) / 2 =
          (Ta * (1 + exp (2 * d))) / 2 := by
      rw [hTb]
      show (Ta + Ta * exp (2 * d)) / 2 = (Ta * (1 + exp (2 * d))) / 2
      rw [mul_add, mul_one]
    have h_exp_lt : exp (2 * d) - 1 < (1 + exp (2 * d)) * d := by
      have hp := h_pade d hd_pos
      rw [sub_mul, one_mul] at hp
      have h1 := OrderedField.add_lt_add_left hp (d * exp (2 * d))
      rw [add_comm (d * exp (2 * d)) (exp (2 * d) - d * exp (2 * d)), sub_add_cancel] at h1
      have h_rhs : d * exp (2 * d) + (1 + d) = 1 + (1 + exp (2 * d)) * d := by
        calc d * exp (2 * d) + (1 + d)
          _ = 1 + (d + d * exp (2 * d)) := by
              rw [add_comm (d * exp (2 * d)) (1 + d), add_assoc 1 d (d * exp (2 * d))]
          _ = 1 + (1 + exp (2 * d)) * d := by
              rw [add_mul 1 (exp (2 * d)) d, one_mul, mul_comm (exp (2 * d)) d]
      rw [h_rhs] at h1
      have h2 := OrderedField.add_lt_add_left h1 (-1)
      rw [← add_assoc (-1) 1 _, neg_add_cancel, zero_add,
          add_comm (-1) (exp (2 * d)), ← sub_eq_add_neg] at h2
      exact h2
    rw [hL_eq, hA_eq]
    apply (m25_div_lt_iff_of_pos h2d_pos).mpr
    have h_rhs_cancel :
        ((Ta * (1 + exp (2 * d))) / 2) * (2 * d) = Ta * ((1 + exp (2 * d)) * d) := by
      rw [← mul_assoc ((Ta * (1 + exp (2 * d))) / 2) 2 d,
          div_mul_cancel (Ta * (1 + exp (2 * d))) two_ne_zero,
          mul_assoc]
    rw [h_rhs_cancel]
    exact mul_lt_mul_of_pos_left h_exp_lt hTa_pos
  have hLA :
      logMeanBoltzmann T_ref exp u0 u1 <
        (tempBoltzmann T_ref exp u0 + tempBoltzmann T_ref exp u1) / 2 := by
    cases OrderedField.lt_trichotomy u0 u1 with
    | inl hlt => exact hLA_core hlt
    | inr hrest =>
      cases hrest with
      | inl heq => exact False.elim (hne heq)
      | inr hgt =>
        have hs := (emergent_boltzmann_third_law_positivity hexp hTref u0 u0 u1).2.2.1
        rw [hs, add_comm (tempBoltzmann T_ref exp u0) (tempBoltzmann T_ref exp u1)]
        exact hLA_core hgt
  exact ⟨hGL.1, hGL.2, hLA⟩

/-! ### Part 3: Exact Clausius 1854 State-Function & Cyclic Heat Inequality -/

/-- **Theorem 28.3a (`boltzmann_dSDeviceStep_exact_state_diff`)**:
    Zero-Quadrature-Error Discrete Entropy State-Function Identity:
    Evaluating `dSDeviceStep` at `tempBoltzmann` and `logMeanBoltzmann` collapses IDENTICALLY to
    the exact state-function difference `C_th * (u1 - u0)` for ALL `C_th, u0, u1 : F`! -/
theorem boltzmann_dSDeviceStep_exact_state_diff [DecidableEq F]
    {T_ref : F} {exp : F → F} (hexp : HomomorphicBoltzmannExpLaw exp) (hTref : (0 : F) < T_ref)
    (C_th u0 u1 : F) :
    dSDeviceStep C_th
      (tempBoltzmann T_ref exp u0)
      (tempBoltzmann T_ref exp u1)
      (logMeanBoltzmann T_ref exp u0 u1) = C_th * (u1 - u0) := by
  unfold dSDeviceStep logMeanBoltzmann
  cases (inferInstance : Decidable (u1 = u0)) with
  | isTrue heq =>
    rw [if_pos heq, heq, sub_self, mul_zero, div_eq_mul_inv, zero_mul, sub_self, mul_zero]
  | isFalse hne =>
    rw [if_neg hne]
    have hL_pos :
        (0 : F) < (tempBoltzmann T_ref exp u1 - tempBoltzmann T_ref exp u0) / (u1 - u0) := by
      have hp := (emergent_boltzmann_third_law_positivity hexp hTref u0 u0 u1).2.1
      unfold logMeanBoltzmann at hp
      rw [if_neg hne] at hp
      exact hp
    have hdu_ne : u1 - u0 ≠ 0 := m25_sub_ne_zero_of_ne hne
    apply Eq.symm
    apply (eq_div_iff_mul_eq (ne_of_gt hL_pos)).mpr
    calc ((tempBoltzmann T_ref exp u1 - tempBoltzmann T_ref exp u0) / (u1 - u0)) *
           (C_th * (u1 - u0))
      _ = C_th *
            (((tempBoltzmann T_ref exp u1 - tempBoltzmann T_ref exp u0) / (u1 - u0)) *
              (u1 - u0)) := by
          rw [mul_comm _ (C_th * (u1 - u0)), mul_assoc C_th (u1 - u0) _,
              mul_comm (u1 - u0) _]
      _ = C_th * (tempBoltzmann T_ref exp u1 - tempBoltzmann T_ref exp u0) := by
          rw [div_mul_cancel _ hdu_ne]

/-- **Theorem 28.3b (`boltzmann_trajectory_entropy_state_function`)**:
    Path-Independent `N`-Step Entropy State Function:
    Across ANY `N`-step thermal trajectory `u : Nat → F`, cumulative discrete device entropy
    depends ONLY on the initial and final states: `∑_{k < N} dSDeviceStep_k = C_th * (u N - u 0)`. -/
theorem boltzmann_trajectory_entropy_state_function [DecidableEq F]
    {T_ref : F} {exp : F → F} (hexp : HomomorphicBoltzmannExpLaw exp) (hTref : (0 : F) < T_ref)
    (C_th : F) (N : Nat) (u : Nat → F) :
    finSum N (fun k =>
      dSDeviceStep C_th
        (tempBoltzmann T_ref exp (u k.val))
        (tempBoltzmann T_ref exp (u (k.val + 1)))
        (logMeanBoltzmann T_ref exp (u k.val) (u (k.val + 1)))) =
      C_th * (u N - u 0) := by
  calc finSum N (fun k =>
        dSDeviceStep C_th
          (tempBoltzmann T_ref exp (u k.val))
          (tempBoltzmann T_ref exp (u (k.val + 1)))
          (logMeanBoltzmann T_ref exp (u k.val) (u (k.val + 1))))
    _ = finSum N (fun k => C_th * (u (k.val + 1) - u k.val)) :=
        finSum_congr (fun k =>
          boltzmann_dSDeviceStep_exact_state_diff hexp hTref C_th (u k.val) (u (k.val + 1)))
    _ = C_th * finSum N (fun k => u (k.val + 1) - u k.val) := (mul_finSum N C_th _).symm
    _ = C_th * (u N - u 0) := by rw [m25_finSum_forward_telescope N u]

theorem m25_step_clausius_decomp
    {C_th T0 T1 T_ln T_amb dt G_th Q_diss : F}
    (h_evol : C_th * (T1 - T0) = Q_diss - qSinkStep dt G_th T_ln T_amb)
    (hTln : (0 : F) < T_ln) (hTamb : (0 : F) < T_amb) :
    dSDeviceStep C_th T0 T1 T_ln + qSinkStep dt G_th T_ln T_amb / T_amb =
      Q_diss / T_ln + (dt * G_th * sq (T_ln - T_amb)) / (T_ln * T_amb) := by
  unfold dSDeviceStep qSinkStep
  have hTln_ne : T_ln ≠ 0 := ne_of_gt hTln
  have hTamb_ne : T_amb ≠ 0 := ne_of_gt hTamb
  have hProd_ne : T_ln * T_amb ≠ 0 := mul_ne_zero hTln_ne hTamb_ne
  apply eq_of_mul_right_cancel hProd_ne
  let Q_s := dt * (G_th * (T_ln - T_amb))
  have h_evol' : C_th * (T1 - T0) = Q_diss - Q_s := h_evol
  have h_sub_rearrange : ∀ a b c : F, (a - b) + c = a + (c - b) := by
    intro a b c
    rw [sub_eq_add_neg a b, add_assoc a (-b) c, add_comm (-b) c, ← sub_eq_add_neg c b]
  have h_qs_sq : Q_s * (T_ln - T_amb) = dt * G_th * sq (T_ln - T_amb) := by
    unfold sq Q_s
    rw [← mul_assoc dt G_th (T_ln - T_amb),
        mul_assoc (dt * G_th) (T_ln - T_amb) (T_ln - T_amb)]
  have h_lhs :
      ((C_th * (T1 - T0)) / T_ln + Q_s / T_amb) * (T_ln * T_amb) =
        Q_diss * T_amb + dt * G_th * sq (T_ln - T_amb) := by
    calc ((C_th * (T1 - T0)) / T_ln + Q_s / T_amb) * (T_ln * T_amb)
      _ = ((Q_diss - Q_s) / T_ln) * (T_ln * T_amb) + (Q_s / T_amb) * (T_ln * T_amb) := by
          rw [h_evol', add_mul]
      _ = (((Q_diss - Q_s) / T_ln) * T_ln) * T_amb + ((Q_s / T_amb) * T_amb) * T_ln := by
          rw [← mul_assoc ((Q_diss - Q_s) / T_ln) T_ln T_amb,
              mul_comm T_ln T_amb,
              ← mul_assoc (Q_s / T_amb) T_amb T_ln]
      _ = (Q_diss - Q_s) * T_amb + Q_s * T_ln := by
          rw [div_mul_cancel _ hTln_ne, div_mul_cancel _ hTamb_ne]
      _ = (Q_diss * T_amb - Q_s * T_amb) + Q_s * T_ln := by rw [sub_mul]
      _ = Q_diss * T_amb + Q_s * (T_ln - T_amb) := by
          rw [h_sub_rearrange, ← mul_sub]
      _ = Q_diss * T_amb + dt * G_th * sq (T_ln - T_amb) := by rw [h_qs_sq]
  have h_rhs :
      (Q_diss / T_ln + (dt * G_th * sq (T_ln - T_amb)) / (T_ln * T_amb)) * (T_ln * T_amb) =
        Q_diss * T_amb + dt * G_th * sq (T_ln - T_amb) := by
    calc (Q_diss / T_ln + (dt * G_th * sq (T_ln - T_amb)) / (T_ln * T_amb)) * (T_ln * T_amb)
      _ = ((Q_diss / T_ln) * T_ln) * T_amb +
          ((dt * G_th * sq (T_ln - T_amb)) / (T_ln * T_amb)) * (T_ln * T_amb) := by
          rw [add_mul, ← mul_assoc (Q_diss / T_ln) T_ln T_amb]
      _ = Q_diss * T_amb + dt * G_th * sq (T_ln - T_amb) := by
          rw [div_mul_cancel _ hTln_ne, div_mul_cancel _ hProd_ne]
  exact h_lhs.trans h_rhs.symm

/-- **Theorem 28.3c (`emergent_clausius_1854_multi_reservoir_cycle`)**:
    General Multi-Reservoir Clausius 1854 Cyclic Theorem (Time-Varying Bath Temperatures `T_amb k > 0`):
    Over ANY `N`-step closed thermal cycle (`u N = u 0`), exchanging heat
    `Q_in_from_amb k = - qSinkStep (dt k) (G_th k) (T_ln k) (T_amb k)` with external reservoirs at
    arbitrary positive temperatures `T_amb k > 0`, cumulative device entropy vanishes identically,
    `∑_k Q_in_from_amb k / T_amb k ≤ 0`, and strict inequality `< 0` holds whenever any step `k0`
    has active electrical dissipation or non-isothermal reservoir heat conduction! -/
theorem emergent_clausius_1854_multi_reservoir_cycle [DecidableEq F]
    {T_ref C_th : F} {exp : F → F} (hexp : HomomorphicBoltzmannExpLaw exp) (hTref : (0 : F) < T_ref)
    (N : Nat) (u : Nat → F) (h_cycle : u N = u 0)
    (dt G_th T_amb Q_diss Q_in_from_amb : Fin N → F)
    (hdt : ∀ k : Fin N, (0 : F) ≤ dt k)
    (hG : ∀ k : Fin N, (0 : F) ≤ G_th k)
    (hTamb : ∀ k : Fin N, (0 : F) < T_amb k)
    (hQ : ∀ k : Fin N, (0 : F) ≤ Q_diss k)
    (h_evol : ∀ k : Fin N,
      C_th * (tempBoltzmann T_ref exp (u (k.val + 1)) - tempBoltzmann T_ref exp (u k.val)) =
        Q_diss k -
          qSinkStep (dt k) (G_th k)
            (logMeanBoltzmann T_ref exp (u k.val) (u (k.val + 1))) (T_amb k))
    (hQ_in : ∀ k : Fin N,
      Q_in_from_amb k =
        -(qSinkStep (dt k) (G_th k)
            (logMeanBoltzmann T_ref exp (u k.val) (u (k.val + 1))) (T_amb k))) :
    let T_ln := fun k : Fin N => logMeanBoltzmann T_ref exp (u k.val) (u (k.val + 1))
    let sigma_gen := fun k : Fin N =>
      Q_diss k / T_ln k +
        (dt k * G_th k * sq (T_ln k - T_amb k)) / (T_ln k * T_amb k)
    finSum N (fun k =>
      dSDeviceStep C_th
        (tempBoltzmann T_ref exp (u k.val))
        (tempBoltzmann T_ref exp (u (k.val + 1)))
        (T_ln k)) = 0 ∧
    finSum N (fun k => Q_in_from_amb k / T_amb k) = -(finSum N sigma_gen) ∧
    finSum N (fun k => Q_in_from_amb k / T_amb k) ≤ 0 ∧
    (∀ k0 : Fin N,
      ((0 : F) < Q_diss k0 ∨ ((0 : F) < dt k0 ∧ (0 : F) < G_th k0 ∧ T_ln k0 ≠ T_amb k0)) →
      finSum N (fun k => Q_in_from_amb k / T_amb k) < 0) := by
  let T_ln := fun k : Fin N => logMeanBoltzmann T_ref exp (u k.val) (u (k.val + 1))
  let sigma_gen := fun k : Fin N =>
    Q_diss k / T_ln k +
      (dt k * G_th k * sq (T_ln k - T_amb k)) / (T_ln k * T_amb k)
  have hTln_pos : ∀ k : Fin N, (0 : F) < T_ln k :=
    fun k => (emergent_boltzmann_third_law_positivity hexp hTref 0 (u k.val) (u (k.val + 1))).2.1
  have h_dS_zero :
      finSum N (fun k =>
        dSDeviceStep C_th
          (tempBoltzmann T_ref exp (u k.val))
          (tempBoltzmann T_ref exp (u (k.val + 1)))
          (T_ln k)) = 0 := by
    rw [boltzmann_trajectory_entropy_state_function hexp hTref C_th N u, h_cycle, sub_self, mul_zero]
  have h_step_id : ∀ k : Fin N,
      dSDeviceStep C_th
        (tempBoltzmann T_ref exp (u k.val))
        (tempBoltzmann T_ref exp (u (k.val + 1)))
        (T_ln k) - (Q_in_from_amb k / T_amb k) = sigma_gen k := by
    intro k
    rw [hQ_in k, m25_neg_div, sub_eq_add_neg, neg_neg]
    exact m25_step_clausius_decomp (h_evol k) (hTln_pos k) (hTamb k)
  have h_sum_id : finSum N (fun k => Q_in_from_amb k / T_amb k) = -(finSum N sigma_gen) := by
    have h1 :
        finSum N sigma_gen =
          finSum N (fun k =>
            dSDeviceStep C_th
              (tempBoltzmann T_ref exp (u k.val))
              (tempBoltzmann T_ref exp (u (k.val + 1)))
              (T_ln k)) -
            finSum N (fun k => Q_in_from_amb k / T_amb k) := by
      rw [← finSum_sub N]
      exact finSum_congr (fun k => (h_step_id k).symm)
    rw [h_dS_zero, sub_eq_add_neg, zero_add] at h1
    have h2 : -(finSum N sigma_gen) = -(-(finSum N (fun k => Q_in_from_amb k / T_amb k))) :=
      congrArg Neg.neg h1
    rw [neg_neg] at h2
    exact h2.symm
  have h_sigma_nn : ∀ k : Fin N, (0 : F) ≤ sigma_gen k := by
    intro k
    have h1 : (0 : F) ≤ Q_diss k / T_ln k := by
      rw [div_eq_mul_inv]
      exact mul_nonneg (hQ k) (le_of_lt (inv_pos (hTln_pos k)))
    have h2 : (0 : F) ≤ (dt k * G_th k * sq (T_ln k - T_amb k)) / (T_ln k * T_amb k) := by
      rw [div_eq_mul_inv]
      exact mul_nonneg
        (mul_nonneg (mul_nonneg (hdt k) (hG k)) (sq_nonneg _))
        (le_of_lt (inv_pos (OrderedField.mul_pos (hTln_pos k) (hTamb k))))
    exact add_nonneg h1 h2
  have h_clausius_le : finSum N (fun k => Q_in_from_amb k / T_amb k) ≤ 0 := by
    apply nonpos_of_neg_nonneg
    rw [h_sum_id, neg_neg]
    exact finSum_nonneg N sigma_gen h_sigma_nn
  have h_strict :
      ∀ k0 : Fin N,
        ((0 : F) < Q_diss k0 ∨ ((0 : F) < dt k0 ∧ (0 : F) < G_th k0 ∧ T_ln k0 ≠ T_amb k0)) →
        finSum N (fun k => Q_in_from_amb k / T_amb k) < 0 := by
    intro k0 hact
    have h_pos_k0 : (0 : F) < sigma_gen k0 := by
      have h1 : (0 : F) ≤ Q_diss k0 / T_ln k0 := by
        rw [div_eq_mul_inv]
        exact mul_nonneg (hQ k0) (le_of_lt (inv_pos (hTln_pos k0)))
      have h2 : (0 : F) ≤ (dt k0 * G_th k0 * sq (T_ln k0 - T_amb k0)) / (T_ln k0 * T_amb k0) := by
        rw [div_eq_mul_inv]
        exact mul_nonneg
          (mul_nonneg (mul_nonneg (hdt k0) (hG k0)) (sq_nonneg _))
          (le_of_lt (inv_pos (OrderedField.mul_pos (hTln_pos k0) (hTamb k0))))
      cases hact with
      | inl hQp =>
        exact add_pos_of_pos_of_nonneg (div_pos hQp (hTln_pos k0)) h2
      | inr hFp =>
        have h_num : (0 : F) < dt k0 * G_th k0 * sq (T_ln k0 - T_amb k0) :=
          OrderedField.mul_pos (OrderedField.mul_pos hFp.1 hFp.2.1)
            (sq_pos_of_ne_zero (m25_sub_ne_zero_of_ne hFp.2.2))
        exact add_pos_of_nonneg_of_pos h1
          (div_pos h_num (OrderedField.mul_pos (hTln_pos k0) (hTamb k0)))
    have h_sum_pos : (0 : F) < finSum N sigma_gen :=
      finSum_pos_of_pos_at N sigma_gen h_sigma_nn k0 h_pos_k0
    rw [h_sum_id]
    have h1 := OrderedField.add_lt_add_left h_sum_pos (-(finSum N sigma_gen))
    rw [add_zero, neg_add_cancel] at h1
    exact h1
  exact ⟨h_dS_zero, h_sum_id, h_clausius_le, h_strict⟩

/-- **Theorem 28.3d (`emergent_clausius_1854_cyclic_state_function_theorem`)**:
    Exact Clausius 1854 Cyclic State-Function & Cyclic Heat Inequality (`∮ dS_device = 0` and
    `∑_k Q_in_from_amb k / T_amb ≤ 0`):
    1. Step device entropy equals `C_th * (u1 - u0)` identically with zero quadrature error,
    2. Over ANY `N`-step closed thermal cycle (`u N = u 0`), cumulative device entropy vanishes (`= 0`),
    3. Clausius's 1854 cyclic heat integral satisfies `finSum N (fun k => Q_in_from_amb k / T_amb) ≤ 0`
       (and `< 0` whenever any step is strictly irreversible)! -/
theorem emergent_clausius_1854_cyclic_state_function_theorem [DecidableEq F]
    {T_ref C_th T_amb : F} {exp : F → F}
    (hexp : HomomorphicBoltzmannExpLaw exp) (hTref : (0 : F) < T_ref) (hTamb : (0 : F) < T_amb)
    (N : Nat) (u : Nat → F) (h_cycle : u N = u 0)
    (dt G_th Q_diss Q_in_from_amb : Fin N → F)
    (hdt : ∀ k : Fin N, (0 : F) ≤ dt k)
    (hG : ∀ k : Fin N, (0 : F) ≤ G_th k)
    (hQ : ∀ k : Fin N, (0 : F) ≤ Q_diss k)
    (h_evol : ∀ k : Fin N,
      C_th * (tempBoltzmann T_ref exp (u (k.val + 1)) - tempBoltzmann T_ref exp (u k.val)) =
        Q_diss k -
          qSinkStep (dt k) (G_th k)
            (logMeanBoltzmann T_ref exp (u k.val) (u (k.val + 1))) T_amb)
    (hQ_in : ∀ k : Fin N,
      Q_in_from_amb k =
        -(qSinkStep (dt k) (G_th k)
            (logMeanBoltzmann T_ref exp (u k.val) (u (k.val + 1))) T_amb)) :
    (∀ u0 u1 : F,
      dSDeviceStep C_th
        (tempBoltzmann T_ref exp u0)
        (tempBoltzmann T_ref exp u1)
        (logMeanBoltzmann T_ref exp u0 u1) = C_th * (u1 - u0)) ∧
    finSum N (fun k =>
      dSDeviceStep C_th
        (tempBoltzmann T_ref exp (u k.val))
        (tempBoltzmann T_ref exp (u (k.val + 1)))
        (logMeanBoltzmann T_ref exp (u k.val) (u (k.val + 1)))) = 0 ∧
    finSum N (fun k => Q_in_from_amb k / T_amb) ≤ 0 ∧
    (∀ k0 : Fin N,
      ((0 : F) < Q_diss k0 ∨
        ((0 : F) < dt k0 ∧ (0 : F) < G_th k0 ∧
          logMeanBoltzmann T_ref exp (u k0.val) (u (k0.val + 1)) ≠ T_amb)) →
      finSum N (fun k => Q_in_from_amb k / T_amb) < 0) := by
  have hm :=
    emergent_clausius_1854_multi_reservoir_cycle hexp hTref N u h_cycle
      dt G_th (fun _ => T_amb) Q_diss Q_in_from_amb
      hdt hG (fun _ => hTamb) hQ h_evol hQ_in
  exact ⟨boltzmann_dSDeviceStep_exact_state_diff hexp hTref C_th, hm.1, hm.2.2.1, hm.2.2.2⟩

/-! ### Part 4: Arbitrary-Graph Inter-Node Fourier Clausius Second Law via Discrete Green-Gauss -/

theorem m25_inv_potential_edge_entropy {Ts Td dt Ge : F}
    (hTs : Ts ≠ 0) (hTd : Td ≠ 0) :
    ((-(1 / Ts)) - (-(1 / Td))) * (dt * (Ge * (Ts - Td))) =
      (dt * Ge * sq (Ts - Td)) / (Ts * Td) := by
  have hProd : Ts * Td ≠ 0 := mul_ne_zero hTs hTd
  apply (eq_div_iff_mul_eq hProd).mpr
  have h_inv_diff : ((Ts * Td) * ((-(1 / Ts)) - (-(1 / Td)))) = Ts - Td := by
    have h1 : (-(1 / Ts)) - (-(1 / Td)) = inv Td - inv Ts := by
      rw [div_eq_mul_inv 1 Ts, div_eq_mul_inv 1 Td, one_mul, one_mul,
          sub_eq_add_neg (-(inv Ts)) (-(inv Td)), neg_neg, add_comm, ← sub_eq_add_neg]
    rw [h1, mul_sub, mul_assoc Ts Td (inv Td), mul_inv_cancel hTd, mul_one,
        mul_comm Ts Td, mul_assoc Td Ts (inv Ts), mul_inv_cancel hTs, mul_one]
  calc (Ts * Td) * (((-(1 / Ts)) - (-(1 / Td))) * (dt * (Ge * (Ts - Td))))
    _ = ((Ts * Td) * ((-(1 / Ts)) - (-(1 / Td)))) * (dt * (Ge * (Ts - Td))) :=
        (mul_assoc (Ts * Td) _ _).symm
    _ = (Ts - Td) * (dt * (Ge * (Ts - Td))) := by rw [h_inv_diff]
    _ = dt * Ge * sq (Ts - Td) := by
        unfold sq
        rw [mul_comm (Ts - Td) (dt * (Ge * (Ts - Td))),
            ← mul_assoc dt Ge (Ts - Td),
            mul_assoc (dt * Ge) (Ts - Td) (Ts - Td)]

/-- **Theorem 28.4 (`emergent_thermal_graph_fourier_clausius_second_law`)**:
    Arbitrary-Graph Multi-Body Inter-Node Fourier Clausius Second Law (ZERO Second-Law axioms!):
    On ANY directed graph `G_th : CircuitGraph V_th E_th` with node temperatures `∀ v, 0 < T_ln v`,
    edge thermal conductances `∀ e, 0 ≤ G_edge e`, `0 ≤ dt`, Fourier edge heat fluxes
    `q_edge e = dt * (G_edge e * coboundary G_th T_ln e)`, and node calorimetry
    `dU_th v = Q_diss v - divergence G_th q_edge v`:
    1. **First-Law Graph Conservation**: `finSum V_th dU_th = finSum V_th Q_diss`,
    2. **Exact Graph Clausius Identity** (via `discrete_green_gauss` on `phi_inv v := -(1 / T_ln v)`):
       `∑_v dU_th v / T_ln v = ∑_v Q_diss v / T_ln v + ∑_e (dt * G_edge e * (T_src - T_dst)^2) / (T_src * T_dst)`,
    3. **Non-Negativity**: inter-node Fourier entropy production is `≥ 0` unconditionally, and total
       graph entropy change `0 ≤ ∑_v dU_th v / T_ln v` whenever `∀ v, 0 ≤ Q_diss v`,
    4. **Strict Irreversibility**: strictly positive (`0 < ...`) whenever ANY edge `e0` connects
       distinct node temperatures with `0 < dt` and `0 < G_edge e0`! -/
theorem emergent_thermal_graph_fourier_clausius_second_law
    {V_th E_th : Nat}
    (G_th : CircuitGraph V_th E_th)
    (T_ln Q_diss dU_th : Fin V_th → F)
    (G_edge q_edge : Fin E_th → F)
    (dt : F)
    (hT : ∀ v : Fin V_th, (0 : F) < T_ln v)
    (hG : ∀ e : Fin E_th, (0 : F) ≤ G_edge e)
    (hdt : (0 : F) ≤ dt)
    (hq : ∀ e : Fin E_th, q_edge e = dt * (G_edge e * coboundary G_th T_ln e))
    (hdU : ∀ v : Fin V_th, dU_th v = Q_diss v - divergence G_th q_edge v) :
    let edge_entropy := fun e : Fin E_th =>
      (dt * G_edge e * sq (coboundary G_th T_ln e)) /
        (T_ln (G_th.src e) * T_ln (G_th.dst e))
    finSum V_th dU_th = finSum V_th Q_diss ∧
    finSum V_th (fun v => dU_th v / T_ln v) =
      finSum V_th (fun v => Q_diss v / T_ln v) + finSum E_th edge_entropy ∧
    (0 : F) ≤ finSum E_th edge_entropy ∧
    ((∀ v : Fin V_th, (0 : F) ≤ Q_diss v) →
      (0 : F) ≤ finSum V_th (fun v => dU_th v / T_ln v)) ∧
    (∀ e0 : Fin E_th,
      (0 : F) < dt → (0 : F) < G_edge e0 →
      T_ln (G_th.src e0) ≠ T_ln (G_th.dst e0) →
      (0 : F) < finSum E_th edge_entropy ∧
      ((∀ v : Fin V_th, (0 : F) ≤ Q_diss v) →
        (0 : F) < finSum V_th (fun v => dU_th v / T_ln v))) := by
  let edge_entropy := fun e : Fin E_th =>
    (dt * G_edge e * sq (coboundary G_th T_ln e)) /
      (T_ln (G_th.src e) * T_ln (G_th.dst e))
  let phi_inv : Fin V_th → F := fun v => -(1 / T_ln v)
  have h_first_law : finSum V_th dU_th = finSum V_th Q_diss := by
    calc finSum V_th dU_th
      _ = finSum V_th (fun v => Q_diss v - divergence G_th q_edge v) := finSum_congr hdU
      _ = finSum V_th Q_diss - finSum V_th (divergence G_th q_edge) := finSum_sub V_th _ _
      _ = finSum V_th Q_diss := by rw [finSum_divergence_zero G_th q_edge, sub_zero]
  have h_node_split :
      ∀ v : Fin V_th,
        dU_th v / T_ln v = Q_diss v / T_ln v + phi_inv v * divergence G_th q_edge v := by
    intro v
    unfold phi_inv
    rw [hdU v, m25_sub_div, sub_eq_add_neg, div_eq_mul_inv (divergence G_th q_edge v) (T_ln v),
        div_eq_mul_inv 1 (T_ln v), one_mul, neg_mul, mul_comm (inv (T_ln v)) _]
  have h_clausius_id :
      finSum V_th (fun v => dU_th v / T_ln v) =
        finSum V_th (fun v => Q_diss v / T_ln v) + finSum E_th edge_entropy := by
    calc finSum V_th (fun v => dU_th v / T_ln v)
      _ = finSum V_th (fun v => Q_diss v / T_ln v + phi_inv v * divergence G_th q_edge v) :=
          finSum_congr h_node_split
      _ = finSum V_th (fun v => Q_diss v / T_ln v) + dot phi_inv (divergence G_th q_edge) :=
          finSum_add V_th _ _
      _ = finSum V_th (fun v => Q_diss v / T_ln v) + dot (coboundary G_th phi_inv) q_edge := by
          rw [← discrete_green_gauss G_th phi_inv q_edge]
      _ = finSum V_th (fun v => Q_diss v / T_ln v) + finSum E_th edge_entropy := by
          have h_edge_eq : dot (coboundary G_th phi_inv) q_edge = finSum E_th edge_entropy := by
            unfold dot coboundary phi_inv edge_entropy
            apply finSum_congr
            intro e
            rw [hq e]
            exact m25_inv_potential_edge_entropy
              (ne_of_gt (hT (G_th.src e))) (ne_of_gt (hT (G_th.dst e)))
          rw [h_edge_eq]
  have h_edge_nn : ∀ e : Fin E_th, (0 : F) ≤ edge_entropy e := by
    intro e
    unfold edge_entropy
    rw [div_eq_mul_inv]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg hdt (hG e)) (sq_nonneg _))
      (le_of_lt (inv_pos (OrderedField.mul_pos (hT (G_th.src e)) (hT (G_th.dst e)))))
  have h_fourier_nn : (0 : F) ≤ finSum E_th edge_entropy :=
    finSum_nonneg E_th edge_entropy h_edge_nn
  have h_qdiss_nn :
      (∀ v : Fin V_th, (0 : F) ≤ Q_diss v) →
        (0 : F) ≤ finSum V_th (fun v => Q_diss v / T_ln v) := by
    intro hQ
    apply finSum_nonneg V_th
    intro v
    rw [div_eq_mul_inv]
    exact mul_nonneg (hQ v) (le_of_lt (inv_pos (hT v)))
  have h_tot_nn :
      (∀ v : Fin V_th, (0 : F) ≤ Q_diss v) →
        (0 : F) ≤ finSum V_th (fun v => dU_th v / T_ln v) := by
    intro hQ
    rw [h_clausius_id]
    exact add_nonneg (h_qdiss_nn hQ) h_fourier_nn
  have h_strict :
      ∀ e0 : Fin E_th,
        (0 : F) < dt → (0 : F) < G_edge e0 →
        T_ln (G_th.src e0) ≠ T_ln (G_th.dst e0) →
        (0 : F) < finSum E_th edge_entropy ∧
        ((∀ v : Fin V_th, (0 : F) ≤ Q_diss v) →
          (0 : F) < finSum V_th (fun v => dU_th v / T_ln v)) := by
    intro e0 hdt_pos hGe0 hT_ne
    have h_e0_pos : (0 : F) < edge_entropy e0 := by
      unfold edge_entropy coboundary
      have h_num : (0 : F) < dt * G_edge e0 * sq (T_ln (G_th.src e0) - T_ln (G_th.dst e0)) :=
        OrderedField.mul_pos (OrderedField.mul_pos hdt_pos hGe0)
          (sq_pos_of_ne_zero (m25_sub_ne_zero_of_ne hT_ne))
      exact div_pos h_num (OrderedField.mul_pos (hT (G_th.src e0)) (hT (G_th.dst e0)))
    have h_sum_pos : (0 : F) < finSum E_th edge_entropy :=
      finSum_pos_of_pos_at E_th edge_entropy h_edge_nn e0 h_e0_pos
    refine ⟨h_sum_pos, ?_⟩
    intro hQ
    rw [h_clausius_id]
    exact add_pos_of_nonneg_of_pos (h_qdiss_nn hQ) h_sum_pos
  exact ⟨h_first_law, h_clausius_id, h_fourier_nn, h_tot_nn, h_strict⟩

/-- **Theorem 28.5 (`emergent_isolated_boltzmann_graph_arrow_of_time`)**:
    Unified Multi-Body Boltzmann-Graph Conservation, Exact Entropy Growth, & No-Recurrence Arrow of Time:
    On ANY isolated passive multi-body thermal graph (`Q_diss = 0`) whose nodes evolve in Boltzmann
    logarithmic-entropy coordinates `u : Nat → Fin V_th → F` via `logMeanBoltzmann`:
    1. Every node temperature and step logarithmic-mean temperature is strictly above absolute zero
       automatically (zero positivity hypotheses on `T`!),
    2. Total calorimetric internal energy `∑_v C_th v * T(u N v) = ∑_v C_th v * T(u 0 v)` is
       EXACTLY conserved across `N` steps,
    3. Exact Boltzmann graph entropy `S_graph(u) = ∑_v C_th v * u v` satisfies
       `S_graph(u 0) ≤ S_graph(u N)` with ZERO quadrature error, and
    4. **No-Poincaré-Recurrence / Arrow of Time**: if ANY step `k0` and ANY edge `e0` conducts heat
       across distinct effective node temperatures (`0 < dt k0`, `0 < G_edge k0 e0`,
       `T_ln k0 (src e0) ≠ T_ln k0 (dst e0)`), then `S_graph(u 0) < S_graph(u N)` and therefore
       the network can NEVER return to its initial state (`u N ≠ u 0`)! -/
theorem emergent_isolated_boltzmann_graph_arrow_of_time [DecidableEq F]
    {V_th E_th : Nat}
    (G_th : CircuitGraph V_th E_th)
    {T_ref : F} {exp : F → F} (hexp : HomomorphicBoltzmannExpLaw exp) (hTref : (0 : F) < T_ref)
    (C_th : Fin V_th → F)
    (N : Nat) (u : Nat → Fin V_th → F)
    (dt : Fin N → F)
    (G_edge q_edge : Fin N → Fin E_th → F)
    (hdt : ∀ k : Fin N, (0 : F) ≤ dt k)
    (hG : ∀ (k : Fin N) (e : Fin E_th), (0 : F) ≤ G_edge k e)
    (hq : ∀ (k : Fin N) (e : Fin E_th),
      q_edge k e =
        dt k * (G_edge k e *
          coboundary G_th
            (fun v => logMeanBoltzmann T_ref exp (u k.val v) (u (k.val + 1) v)) e))
    (h_evol : ∀ (k : Fin N) (v : Fin V_th),
      C_th v * (tempBoltzmann T_ref exp (u (k.val + 1) v) -
                tempBoltzmann T_ref exp (u k.val v)) =
        -(divergence G_th (q_edge k) v)) :
    let T_node := fun (m : Nat) (v : Fin V_th) => tempBoltzmann T_ref exp (u m v)
    let T_ln := fun (k : Fin N) (v : Fin V_th) =>
      logMeanBoltzmann T_ref exp (u k.val v) (u (k.val + 1) v)
    let S_graph := fun (m : Nat) => finSum V_th (fun v => C_th v * u m v)
    (∀ (m : Nat) (v : Fin V_th), (0 : F) < T_node m v) ∧
    (∀ (k : Fin N) (v : Fin V_th), (0 : F) < T_ln k v) ∧
    finSum V_th (fun v => C_th v * T_node N v) =
      finSum V_th (fun v => C_th v * T_node 0 v) ∧
    S_graph 0 ≤ S_graph N ∧
    (∀ (k0 : Fin N) (e0 : Fin E_th),
      (0 : F) < dt k0 → (0 : F) < G_edge k0 e0 →
      T_ln k0 (G_th.src e0) ≠ T_ln k0 (G_th.dst e0) →
      S_graph 0 < S_graph N ∧ u N ≠ u 0) := by
  let T_node := fun (m : Nat) (v : Fin V_th) => tempBoltzmann T_ref exp (u m v)
  let T_ln := fun (k : Fin N) (v : Fin V_th) =>
    logMeanBoltzmann T_ref exp (u k.val v) (u (k.val + 1) v)
  let S_graph := fun (m : Nat) => finSum V_th (fun v => C_th v * u m v)
  let dU_step := fun (k : Fin N) (v : Fin V_th) =>
    C_th v * (T_node (k.val + 1) v - T_node k.val v)
  let step_fourier_entropy := fun k : Fin N =>
    finSum E_th (fun e =>
      (dt k * G_edge k e * sq (coboundary G_th (T_ln k) e)) /
        (T_ln k (G_th.src e) * T_ln k (G_th.dst e)))
  have hT_node_pos : ∀ (m : Nat) (v : Fin V_th), (0 : F) < T_node m v :=
    fun m v => (emergent_boltzmann_third_law_positivity hexp hTref (u m v) 0 0).1
  have hT_ln_pos : ∀ (k : Fin N) (v : Fin V_th), (0 : F) < T_ln k v :=
    fun k v => (emergent_boltzmann_third_law_positivity hexp hTref 0 (u k.val v) (u (k.val + 1) v)).2.1
  have hdU_eq : ∀ (k : Fin N) (v : Fin V_th),
      dU_step k v = (0 : F) - divergence G_th (q_edge k) v := by
    intro k v
    rw [sub_eq_add_neg 0 _, zero_add]
    exact h_evol k v
  have h_energy_cons :
      finSum V_th (fun v => C_th v * T_node N v) =
        finSum V_th (fun v => C_th v * T_node 0 v) := by
    let E_graph := fun m : Nat => finSum V_th (fun v => C_th v * T_node m v)
    have h_step_E : ∀ k : Fin N, E_graph (k.val + 1) - E_graph k.val = 0 := by
      intro k
      have hg :=
        emergent_thermal_graph_fourier_clausius_second_law
          G_th (T_ln k) (fun _ => (0 : F)) (dU_step k) (G_edge k) (q_edge k) (dt k)
          (hT_ln_pos k) (hG k) (hdt k) (hq k) (hdU_eq k)
      calc E_graph (k.val + 1) - E_graph k.val
        _ = finSum V_th (fun v => C_th v * T_node (k.val + 1) v - C_th v * T_node k.val v) :=
            (finSum_sub V_th _ _).symm
        _ = finSum V_th (dU_step k) :=
            finSum_congr (fun v => (mul_sub (C_th v) _ _).symm)
        _ = finSum V_th (fun _ => (0 : F)) := hg.1
        _ = 0 := finSum_zero V_th
    have h_tel : E_graph N - E_graph 0 = 0 := by
      rw [← m25_finSum_forward_telescope N E_graph]
      calc finSum N (fun k => E_graph (k.val + 1) - E_graph k.val)
        _ = finSum N (fun _ => (0 : F)) := finSum_congr h_step_E
        _ = 0 := finSum_zero N
    exact sub_eq_zero_iff.mp h_tel
  have h_step_S : ∀ k : Fin N, S_graph (k.val + 1) - S_graph k.val = step_fourier_entropy k := by
    intro k
    have hg :=
      emergent_thermal_graph_fourier_clausius_second_law
        G_th (T_ln k) (fun _ => (0 : F)) (dU_step k) (G_edge k) (q_edge k) (dt k)
        (hT_ln_pos k) (hG k) (hdt k) (hq k) (hdU_eq k)
    have h_q0 : finSum V_th (fun v => (0 : F) / T_ln k v) = 0 := by
      calc finSum V_th (fun v => (0 : F) / T_ln k v)
        _ = finSum V_th (fun _ => (0 : F)) :=
            finSum_congr (fun v => by rw [div_eq_mul_inv, zero_mul])
        _ = 0 := finSum_zero V_th
    calc S_graph (k.val + 1) - S_graph k.val
      _ = finSum V_th (fun v => C_th v * u (k.val + 1) v - C_th v * u k.val v) :=
          (finSum_sub V_th _ _).symm
      _ = finSum V_th (fun v => C_th v * (u (k.val + 1) v - u k.val v)) :=
          finSum_congr (fun v => (mul_sub (C_th v) _ _).symm)
      _ = finSum V_th (fun v => dU_step k v / T_ln k v) :=
          finSum_congr (fun v =>
            (boltzmann_dSDeviceStep_exact_state_diff hexp hTref (C_th v) (u k.val v) (u (k.val + 1) v)).symm)
      _ = finSum V_th (fun v => (0 : F) / T_ln k v) + step_fourier_entropy k := hg.2.1
      _ = step_fourier_entropy k := by rw [h_q0, zero_add]
  have h_S_tel : S_graph N - S_graph 0 = finSum N step_fourier_entropy := by
    rw [← m25_finSum_forward_telescope N S_graph]
    exact finSum_congr h_step_S
  have h_step_S_nn : ∀ k : Fin N, (0 : F) ≤ step_fourier_entropy k := by
    intro k
    exact (emergent_thermal_graph_fourier_clausius_second_law
      G_th (T_ln k) (fun _ => (0 : F)) (dU_step k) (G_edge k) (q_edge k) (dt k)
      (hT_ln_pos k) (hG k) (hdt k) (hq k) (hdU_eq k)).2.2.1
  have h_S_mono : S_graph 0 ≤ S_graph N := by
    apply hyst_sub_nonneg_iff.mp
    rw [h_S_tel]
    exact finSum_nonneg N step_fourier_entropy h_step_S_nn
  have h_arrow :
      ∀ (k0 : Fin N) (e0 : Fin E_th),
        (0 : F) < dt k0 → (0 : F) < G_edge k0 e0 →
        T_ln k0 (G_th.src e0) ≠ T_ln k0 (G_th.dst e0) →
        S_graph 0 < S_graph N ∧ u N ≠ u 0 := by
    intro k0 e0 hdt0 hGe0 hTne
    have h_pos_k0 : (0 : F) < step_fourier_entropy k0 :=
      ((emergent_thermal_graph_fourier_clausius_second_law
        G_th (T_ln k0) (fun _ => (0 : F)) (dU_step k0) (G_edge k0) (q_edge k0) (dt k0)
        (hT_ln_pos k0) (hG k0) (hdt k0) (hq k0) (hdU_eq k0)).2.2.2.2 e0 hdt0 hGe0 hTne).1
    have h_diff_pos : (0 : F) < S_graph N - S_graph 0 := by
      rw [h_S_tel]
      exact finSum_pos_of_pos_at N step_fourier_entropy h_step_S_nn k0 h_pos_k0
    have h_lt : S_graph 0 < S_graph N := lt_of_sub_pos h_diff_pos
    have h_no_rec : u N ≠ u 0 := by
      intro heq
      have hS_eq : S_graph N = S_graph 0 :=
        finSum_congr (fun v => by rw [heq])
      rw [hS_eq] at h_lt
      exact OrderedField.lt_irrefl (S_graph 0) h_lt
    exact ⟨h_lt, h_no_rec⟩
  exact ⟨hT_node_pos, hT_ln_pos, h_energy_cons, h_S_mono, h_arrow⟩

end ThirdLawAndGraphClausiusModule
