/-! ## Module 40: Emergent Kron Star-Mesh Network Reduction, Wye-Delta (`Y`-`Δ`) Exact Dissipation Equivalence, & Effective-Resistance Metric Space Triangle Inequality -/

section KronReductionAndResistanceMetricModule

variable {F : Type u} [OrderedField F]

/-! ### 40.1 Algebraic, Quadratic, & Finite-Sum Foundation Helpers (`m40_*`) -/

private theorem m40_eq_of_mul_left_cancel {k a b : F} (hk : k ≠ 0) (h : k * a = k * b) : a = b := by
  apply eq_of_mul_right_cancel hk
  rw [mul_comm a k, h, mul_comm k b]

private theorem m40_two_mul (x : F) : (2 : F) * x = x + x := by
  show ((1 : F) + 1) * x = x + x
  rw [add_mul, one_mul]

private theorem m40_mul_two (x : F) : x * (2 : F) = x + x := by
  rw [mul_comm, m40_two_mul]

private theorem m40_add_div (a b c : F) : (a + b) / c = a / c + b / c := by
  rw [div_eq_mul_inv, add_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]

private theorem m40_sub_div (a b c : F) : (a - b) / c = a / c - b / c := by
  rw [div_eq_mul_inv, sub_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]

private theorem m40_finSum_mul : ∀ (n : Nat) (f : Fin n → F) (c : F),
    finSum n f * c = finSum n (fun i => f i * c)
  | 0, _, c => zero_mul c
  | n + 1, f, c => by
    show (finSum n (fun i => f (castSuccFin i)) + f (lastFin n)) * c =
         finSum n (fun i => f (castSuccFin i) * c) + f (lastFin n) * c
    rw [add_mul, m40_finSum_mul n]

theorem m40_sq_neg_sub (x y : F) : sq (y - x) = sq (x - y) := by
  unfold sq
  rw [← neg_sub x y, neg_mul_neg]

private theorem m40_sq_add_expand (a b : F) :
    sq (a + b) = (sq a + sq b) + (a * b + a * b) := by
  unfold sq
  calc (a + b) * (a + b)
    _ = a * (a + b) + b * (a + b) := add_mul a b (a + b)
    _ = (a * a + a * b) + (b * a + b * b) := by rw [mul_add a a b, mul_add b a b]
    _ = (a * a + a * b) + (a * b + b * b) := by rw [mul_comm b a]
    _ = (a * a + b * b) + (a * b + a * b) := by
        rw [add_comm (a * b) (b * b), add_add_add_comm]

private theorem m40_sq_diff_expand (a b : F) :
    sq b - sq a = sq (b - a) + (a * (b - a) + a * (b - a)) := by
  have h_exp : sq b = (sq (b - a) + (a * (b - a) + a * (b - a))) + sq a := by
    calc sq b
      _ = sq ((b - a) + a) := by rw [sub_add_cancel b a]
      _ = (sq (b - a) + sq a) + ((b - a) * a + (b - a) * a) := m40_sq_add_expand (b - a) a
      _ = (sq (b - a) + sq a) + (a * (b - a) + a * (b - a)) := by rw [mul_comm (b - a) a]
      _ = (sq (b - a) + (a * (b - a) + a * (b - a))) + sq a := by
          rw [add_assoc (sq (b - a)) (sq a) (a * (b - a) + a * (b - a)),
              add_comm (sq a) (a * (b - a) + a * (b - a)),
              ← add_assoc (sq (b - a)) (a * (b - a) + a * (b - a)) (sq a)]
  rw [h_exp, add_sub_cancel]

private theorem m40_weighted_sq_diff (w a b : F) :
    w * sq b - w * sq a =
      w * sq (b - a) + ((w * a) * (b - a) + (w * a) * (b - a)) := by
  calc w * sq b - w * sq a
    _ = w * (sq b - sq a) := (mul_sub w (sq b) (sq a)).symm
    _ = w * (sq (b - a) + (a * (b - a) + a * (b - a))) := by rw [m40_sq_diff_expand a b]
    _ = w * sq (b - a) + w * (a * (b - a) + a * (b - a)) := mul_add w _ _
    _ = w * sq (b - a) + (w * (a * (b - a)) + w * (a * (b - a))) := by rw [mul_add w _ _]
    _ = w * sq (b - a) + ((w * a) * (b - a) + (w * a) * (b - a)) := by
        rw [← mul_assoc w a (b - a)]

private theorem m40_sub_sub_sub_comm (a b c d : F) :
    (a - b) - (c - d) = (a - c) - (b - d) := by
  rw [sub_eq_add_neg (a - b) (c - d), sub_eq_add_neg a b, sub_eq_add_neg c d,
      neg_add c (-d), neg_neg d,
      sub_eq_add_neg (a - c) (b - d), sub_eq_add_neg a c, sub_eq_add_neg b d,
      neg_add b (-d), neg_neg d]
  exact add_add_add_comm a (-b) (-c) d

private theorem m40_neg_sub_neg (a b : F) : (-a) - (-b) = -(a - b) := by
  rw [sub_eq_add_neg (-a) (-b), ← neg_add a (-b), ← sub_eq_add_neg a b]

private theorem m40_lt_of_lt_of_le {a b c : F} (hab : a < b) (hbc : b ≤ c) : a < c := by
  cases (le_iff_lt_or_eq b c).mp hbc with
  | inl hlt => exact OrderedField.lt_trans hab hlt
  | inr heq =>
    rw [← heq]
    exact hab

private theorem m40_add_eq_zero_of_nonneg {a b : F}
    (ha : (0 : F) ≤ a) (hb : (0 : F) ≤ b) (hab : a + b = 0) :
    a = 0 ∧ b = 0 := by
  have ha0 : a = 0 := by
    cases (le_iff_lt_or_eq 0 a).mp ha with
    | inr heq => exact heq.symm
    | inl hap =>
      have hpos : (0 : F) < a + b := add_pos_of_pos_of_nonneg hap hb
      rw [hab] at hpos
      exact False.elim (OrderedField.lt_irrefl 0 hpos)
  have hb0 : b = 0 := by
    rw [ha0, zero_add] at hab
    exact hab
  exact ⟨ha0, hb0⟩

private theorem m40_finSum_eq_zero_of_nonneg {n : Nat} {f : Fin n → F}
    (hf : ∀ i : Fin n, (0 : F) ≤ f i) (hsum : finSum n f = 0) :
    ∀ i : Fin n, f i = 0 := by
  intro i
  cases (le_iff_lt_or_eq 0 (f i)).mp (hf i) with
  | inr heq => exact heq.symm
  | inl hpos =>
    have h_gt : (0 : F) < finSum n f := finSum_pos_of_pos_at n f hf i hpos
    rw [hsum] at h_gt
    exact False.elim (OrderedField.lt_irrefl 0 h_gt)

private theorem m40_eq_zero_of_sq_eq_zero {x : F} (h : sq x = 0) : x = 0 := by
  cases OrderedField.lt_trichotomy x 0 with
  | inl hlt =>
    have hne : x ≠ 0 := fun hx => OrderedField.lt_irrefl 0 (hx ▸ hlt)
    have hpos := sq_pos_of_ne_zero hne
    rw [h] at hpos
    exact False.elim (OrderedField.lt_irrefl 0 hpos)
  | inr hrest =>
    cases hrest with
    | inl heq => exact heq
    | inr hgt =>
      have hpos := sq_pos_of_ne_zero (ne_of_gt hgt)
      rw [h] at hpos
      exact False.elim (OrderedField.lt_irrefl 0 hpos)

/-! ### 40.2 Exact Wye-to-Delta (`Y ↔ Δ`) 3-Terminal Equivalence, Dissipation Invariance, & Inverse Synthesis -/

theorem m40_three_sum_cycle1 (a b c : F) : (b + c) + a = (a + b) + c := by
  calc (b + c) + a
    _ = a + (b + c) := add_comm (b + c) a
    _ = (a + b) + c := (add_assoc a b c).symm

theorem m40_three_sum_cycle2 (a b c : F) : (c + a) + b = (a + b) + c := by
  calc (c + a) + b
    _ = ((a + c) + b) := by rw [add_comm c a]
    _ = a + (c + b) := add_assoc a c b
    _ = a + (b + c) := by rw [add_comm c b]
    _ = (a + b) + c := (add_assoc a b c).symm

theorem m40_wye_kcl_expand (G1 G2 G3 phi0 phi1 phi2 phi3 : F) :
    (G1 * (phi1 - phi0) + G2 * (phi2 - phi0)) + G3 * (phi3 - phi0) =
      ((G1 * phi1 + G2 * phi2) + G3 * phi3) - ((G1 + G2) + G3) * phi0 := by
  calc (G1 * (phi1 - phi0) + G2 * (phi2 - phi0)) + G3 * (phi3 - phi0)
    _ = ((G1 * phi1 - G1 * phi0) + (G2 * phi2 - G2 * phi0)) + (G3 * phi3 - G3 * phi0) := by
        rw [mul_sub, mul_sub, mul_sub]
    _ = ((G1 * phi1 + G2 * phi2) - (G1 * phi0 + G2 * phi0)) + (G3 * phi3 - G3 * phi0) := by
        rw [sub_add_sub_comm]
    _ = ((G1 * phi1 + G2 * phi2) + G3 * phi3) - ((G1 * phi0 + G2 * phi0) + G3 * phi0) :=
        sub_add_sub_comm _ _ _ _
    _ = ((G1 * phi1 + G2 * phi2) + G3 * phi3) - ((G1 + G2) + G3) * phi0 := by
        rw [← add_mul G1 G2 phi0, ← add_mul (G1 + G2) G3 phi0]

theorem m40_wye_port1_poly (G1 G2 G3 phi1 phi2 phi3 : F) :
    G1 * (phi1 * ((G1 + G2) + G3) - ((G1 * phi1 + G2 * phi2) + G3 * phi3)) =
      (G1 * G2) * (phi1 - phi2) + (G3 * G1) * (phi1 - phi3) := by
  have h_inner :
      phi1 * ((G1 + G2) + G3) - ((G1 * phi1 + G2 * phi2) + G3 * phi3) =
        G2 * (phi1 - phi2) + G3 * (phi1 - phi3) := by
    calc phi1 * ((G1 + G2) + G3) - ((G1 * phi1 + G2 * phi2) + G3 * phi3)
      _ = ((phi1 * G1 + phi1 * G2) + phi1 * G3) - ((G1 * phi1 + G2 * phi2) + G3 * phi3) := by
          rw [mul_add phi1 (G1 + G2) G3, mul_add phi1 G1 G2]
      _ = ((G1 * phi1 + G2 * phi1) + G3 * phi1) - ((G1 * phi1 + G2 * phi2) + G3 * phi3) := by
          rw [mul_comm phi1 G1, mul_comm phi1 G2, mul_comm phi1 G3]
      _ = ((G1 * phi1 + G2 * phi1) - (G1 * phi1 + G2 * phi2)) + (G3 * phi1 - G3 * phi3) :=
          (sub_add_sub_comm _ _ _ _).symm
      _ = ((G1 * phi1 - G1 * phi1) + (G2 * phi1 - G2 * phi2)) + (G3 * phi1 - G3 * phi3) := by
          rw [← sub_add_sub_comm (G1 * phi1) (G1 * phi1) (G2 * phi1) (G2 * phi2)]
      _ = (G2 * phi1 - G2 * phi2) + (G3 * phi1 - G3 * phi3) := by
          rw [sub_self (G1 * phi1), zero_add]
      _ = G2 * (phi1 - phi2) + G3 * (phi1 - phi3) := by
          rw [← mul_sub G2 phi1 phi2, ← mul_sub G3 phi1 phi3]
  rw [h_inner, mul_add, ← mul_assoc G1 G2 (phi1 - phi2),
      ← mul_assoc G1 G3 (phi1 - phi3), mul_comm G1 G3]

theorem m40_wye_port1_current {G1 G2 G3 phi0 phi1 phi2 phi3 : F}
    (hG_sum_ne : (G1 + G2) + G3 ≠ 0)
    (h_phi0_mul : ((G1 + G2) + G3) * phi0 = (G1 * phi1 + G2 * phi2) + G3 * phi3) :
    G1 * (phi1 - phi0) =
      ((G1 * G2) / ((G1 + G2) + G3)) * (phi1 - phi2) +
      ((G3 * G1) / ((G1 + G2) + G3)) * (phi1 - phi3) := by
  let G_sum := (G1 + G2) + G3
  apply eq_of_mul_right_cancel hG_sum_ne
  have h_lhs :
      (G1 * (phi1 - phi0)) * G_sum =
        (G1 * G2) * (phi1 - phi2) + (G3 * G1) * (phi1 - phi3) := by
    calc (G1 * (phi1 - phi0)) * G_sum
      _ = G1 * ((phi1 - phi0) * G_sum) := mul_assoc G1 (phi1 - phi0) G_sum
      _ = G1 * (phi1 * G_sum - phi0 * G_sum) := by rw [sub_mul]
      _ = G1 * (phi1 * G_sum - ((G1 * phi1 + G2 * phi2) + G3 * phi3)) := by
          rw [mul_comm phi0 G_sum, h_phi0_mul]
      _ = (G1 * G2) * (phi1 - phi2) + (G3 * G1) * (phi1 - phi3) :=
          m40_wye_port1_poly G1 G2 G3 phi1 phi2 phi3
  have h_rhs :
      (((G1 * G2) / G_sum) * (phi1 - phi2) + ((G3 * G1) / G_sum) * (phi1 - phi3)) * G_sum =
        (G1 * G2) * (phi1 - phi2) + (G3 * G1) * (phi1 - phi3) := by
    calc (((G1 * G2) / G_sum) * (phi1 - phi2) + ((G3 * G1) / G_sum) * (phi1 - phi3)) * G_sum
      _ = (((G1 * G2) / G_sum) * (phi1 - phi2)) * G_sum +
          (((G3 * G1) / G_sum) * (phi1 - phi3)) * G_sum := add_mul _ _ G_sum
      _ = (((G1 * G2) / G_sum) * G_sum) * (phi1 - phi2) +
          (((G3 * G1) / G_sum) * G_sum) * (phi1 - phi3) := by
          rw [mul_assoc ((G1 * G2) / G_sum) (phi1 - phi2) G_sum,
              mul_comm (phi1 - phi2) G_sum,
              ← mul_assoc ((G1 * G2) / G_sum) G_sum (phi1 - phi2),
              mul_assoc ((G3 * G1) / G_sum) (phi1 - phi3) G_sum,
              mul_comm (phi1 - phi3) G_sum,
              ← mul_assoc ((G3 * G1) / G_sum) G_sum (phi1 - phi3)]
      _ = (G1 * G2) * (phi1 - phi2) + (G3 * G1) * (phi1 - phi3) := by
          rw [div_mul_cancel _ hG_sum_ne, div_mul_cancel _ hG_sum_ne]
  exact h_lhs.trans h_rhs.symm

theorem m40_delta_branch_pair (g a b : F) :
    (g * (a - b)) * a + (g * (b - a)) * b = g * sq (a - b) := by
  unfold sq
  calc (g * (a - b)) * a + (g * (b - a)) * b
    _ = g * ((a - b) * a) + g * ((b - a) * b) := by
        rw [mul_assoc g (a - b) a, mul_assoc g (b - a) b]
    _ = g * ((a - b) * a + (-(a - b)) * b) := by
        rw [← neg_sub a b, ← mul_add]
    _ = g * ((a - b) * a - (a - b) * b) := by
        rw [neg_mul (a - b) b, ← sub_eq_add_neg]
    _ = g * ((a - b) * (a - b)) := by
        rw [← mul_sub (a - b) a b]

/-- **Theorem 40.1 (`emergent_wye_delta_exact_equivalence`)**:
    Exact 3-Terminal Wye-to-Delta (`Y ↔ Δ`) Network Equivalence & Lagrange Dissipation Invariance
    purely over `OrderedField F`:
    Given positive star conductances `0 < G1, 0 < G2, 0 < G3` (`G_sum := G1 + G2 + G3 > 0`),
    1. Interior KCL `(G1 * (phi1 - phi0) + G2 * (phi2 - phi0)) + G3 * (phi3 - phi0) = 0` holds
       **if and only if** `phi0 = ((G1 * phi1 + G2 * phi2) + G3 * phi3) / (G1 + G2 + G3)`;
    2. All three reduced `Δ`-mesh conductances `G12 := (G1 * G2) / G_sum`,
       `G23 := (G2 * G3) / G_sum`, `G31 := (G3 * G1) / G_sum` are strictly positive;
    3. **Exact Terminal Current Equivalence** holds at all three ports `k ∈ {1, 2, 3}`;
    4. **Exact Joule Dissipation Invariance**: total 3-branch Wye star Joule power equals
       total 3-edge `Δ`-mesh Joule power identically. -/
theorem emergent_wye_delta_exact_equivalence
    {G1 G2 G3 phi0 phi1 phi2 phi3 : F}
    (hG1 : (0 : F) < G1) (hG2 : (0 : F) < G2) (hG3 : (0 : F) < G3) :
    let G_sum := (G1 + G2) + G3
    let G12 := (G1 * G2) / G_sum
    let G23 := (G2 * G3) / G_sum
    let G31 := (G3 * G1) / G_sum
    ((0 : F) < G_sum ∧ (0 : F) < G12 ∧ (0 : F) < G23 ∧ (0 : F) < G31) ∧
    (((G1 * (phi1 - phi0) + G2 * (phi2 - phi0)) + G3 * (phi3 - phi0) = 0) ↔
      phi0 = ((G1 * phi1 + G2 * phi2) + G3 * phi3) / G_sum) ∧
    (((G1 * (phi1 - phi0) + G2 * (phi2 - phi0)) + G3 * (phi3 - phi0) = 0) →
      (G1 * (phi1 - phi0) = G12 * (phi1 - phi2) + G31 * (phi1 - phi3)) ∧
      (G2 * (phi2 - phi0) = G23 * (phi2 - phi3) + G12 * (phi2 - phi1)) ∧
      (G3 * (phi3 - phi0) = G31 * (phi3 - phi1) + G23 * (phi3 - phi2)) ∧
      ((G1 * sq (phi1 - phi0) + G2 * sq (phi2 - phi0)) + G3 * sq (phi3 - phi0) =
        (G12 * sq (phi1 - phi2) + G23 * sq (phi2 - phi3)) + G31 * sq (phi3 - phi1))) := by
  let G_sum := (G1 + G2) + G3
  let G12 := (G1 * G2) / G_sum
  let G23 := (G2 * G3) / G_sum
  let G31 := (G3 * G1) / G_sum
  have hG_sum_pos : (0 : F) < G_sum := add_pos (add_pos hG1 hG2) hG3
  have hG_sum_ne : G_sum ≠ 0 := ne_of_gt hG_sum_pos
  have hG12_pos : (0 : F) < G12 := div_pos (OrderedField.mul_pos hG1 hG2) hG_sum_pos
  have hG23_pos : (0 : F) < G23 := div_pos (OrderedField.mul_pos hG2 hG3) hG_sum_pos
  have hG31_pos : (0 : F) < G31 := div_pos (OrderedField.mul_pos hG3 hG1) hG_sum_pos
  have h_kcl_iff :
      ((G1 * (phi1 - phi0) + G2 * (phi2 - phi0)) + G3 * (phi3 - phi0) = 0) ↔
        phi0 = ((G1 * phi1 + G2 * phi2) + G3 * phi3) / G_sum := by
    constructor
    · intro h
      rw [m40_wye_kcl_expand G1 G2 G3 phi0 phi1 phi2 phi3] at h
      exact (eq_div_iff_mul_eq hG_sum_ne).mpr (sub_eq_zero_iff.mp h).symm
    · intro h
      rw [m40_wye_kcl_expand G1 G2 G3 phi0 phi1 phi2 phi3]
      exact sub_eq_zero_iff.mpr ((eq_div_iff_mul_eq hG_sum_ne).mp h).symm
  refine ⟨⟨hG_sum_pos, hG12_pos, hG23_pos, hG31_pos⟩, h_kcl_iff, ?_⟩
  intro h_kcl
  have h_phi0_mul : G_sum * phi0 = (G1 * phi1 + G2 * phi2) + G3 * phi3 :=
    (eq_div_iff_mul_eq hG_sum_ne).mp (h_kcl_iff.mp h_kcl)
  have h_i1 : G1 * (phi1 - phi0) = G12 * (phi1 - phi2) + G31 * (phi1 - phi3) :=
    m40_wye_port1_current hG_sum_ne h_phi0_mul
  have h_i2 : G2 * (phi2 - phi0) = G23 * (phi2 - phi3) + G12 * (phi2 - phi1) := by
    have hG_cyc : (G2 + G3) + G1 = G_sum := m40_three_sum_cycle1 G1 G2 G3
    have h_num_cyc : (G2 * phi2 + G3 * phi3) + G1 * phi1 = (G1 * phi1 + G2 * phi2) + G3 * phi3 :=
      m40_three_sum_cycle1 (G1 * phi1) (G2 * phi2) (G3 * phi3)
    have hG_ne2 : (G2 + G3) + G1 ≠ 0 := by
      rw [hG_cyc]
      exact hG_sum_ne
    have h_mul2 : ((G2 + G3) + G1) * phi0 = (G2 * phi2 + G3 * phi3) + G1 * phi1 := by
      rw [hG_cyc, h_num_cyc]
      exact h_phi0_mul
    have h_raw := m40_wye_port1_current hG_ne2 h_mul2
    rw [hG_cyc] at h_raw
    exact h_raw
  have h_i3 : G3 * (phi3 - phi0) = G31 * (phi3 - phi1) + G23 * (phi3 - phi2) := by
    have hG_cyc : (G3 + G1) + G2 = G_sum := m40_three_sum_cycle2 G1 G2 G3
    have h_num_cyc : (G3 * phi3 + G1 * phi1) + G2 * phi2 = (G1 * phi1 + G2 * phi2) + G3 * phi3 :=
      m40_three_sum_cycle2 (G1 * phi1) (G2 * phi2) (G3 * phi3)
    have hG_ne3 : (G3 + G1) + G2 ≠ 0 := by
      rw [hG_cyc]
      exact hG_sum_ne
    have h_mul3 : ((G3 + G1) + G2) * phi0 = (G3 * phi3 + G1 * phi1) + G2 * phi2 := by
      rw [hG_cyc, h_num_cyc]
      exact h_phi0_mul
    have h_raw := m40_wye_port1_current hG_ne3 h_mul3
    rw [hG_cyc] at h_raw
    exact h_raw
  have h_diss :
      (G1 * sq (phi1 - phi0) + G2 * sq (phi2 - phi0)) + G3 * sq (phi3 - phi0) =
        (G12 * sq (phi1 - phi2) + G23 * sq (phi2 - phi3)) + G31 * sq (phi3 - phi1) := by
    have h_star_port :
        (G1 * sq (phi1 - phi0) + G2 * sq (phi2 - phi0)) + G3 * sq (phi3 - phi0) =
          ((G1 * (phi1 - phi0)) * phi1 + (G2 * (phi2 - phi0)) * phi2) +
          (G3 * (phi3 - phi0)) * phi3 := by
      unfold sq
      calc (G1 * ((phi1 - phi0) * (phi1 - phi0)) + G2 * ((phi2 - phi0) * (phi2 - phi0))) +
             G3 * ((phi3 - phi0) * (phi3 - phi0))
        _ = ((G1 * (phi1 - phi0)) * (phi1 - phi0) + (G2 * (phi2 - phi0)) * (phi2 - phi0)) +
            (G3 * (phi3 - phi0)) * (phi3 - phi0) := by
            rw [← mul_assoc G1 (phi1 - phi0) (phi1 - phi0),
                ← mul_assoc G2 (phi2 - phi0) (phi2 - phi0),
                ← mul_assoc G3 (phi3 - phi0) (phi3 - phi0)]
        _ = ((G1 * (phi1 - phi0)) * phi1 + (G2 * (phi2 - phi0)) * phi2) +
            (G3 * (phi3 - phi0)) * phi3 -
            ((G1 * (phi1 - phi0) + G2 * (phi2 - phi0)) + G3 * (phi3 - phi0)) * phi0 :=
            m40_wye_kcl_expand (G1 * (phi1 - phi0)) (G2 * (phi2 - phi0)) (G3 * (phi3 - phi0))
              phi0 phi1 phi2 phi3
        _ = ((G1 * (phi1 - phi0)) * phi1 + (G2 * (phi2 - phi0)) * phi2) +
            (G3 * (phi3 - phi0)) * phi3 := by
            rw [h_kcl, zero_mul, sub_zero]
    rw [h_star_port, h_i1, h_i2, h_i3]
    calc ((G12 * (phi1 - phi2) + G31 * (phi1 - phi3)) * phi1 +
          (G23 * (phi2 - phi3) + G12 * (phi2 - phi1)) * phi2) +
         (G31 * (phi3 - phi1) + G23 * (phi3 - phi2)) * phi3
      _ = (((G12 * (phi1 - phi2)) * phi1 + (G31 * (phi1 - phi3)) * phi1) +
           ((G12 * (phi2 - phi1)) * phi2 + (G23 * (phi2 - phi3)) * phi2)) +
          ((G23 * (phi3 - phi2)) * phi3 + (G31 * (phi3 - phi1)) * phi3) := by
          rw [add_mul (G12 * (phi1 - phi2)) (G31 * (phi1 - phi3)) phi1,
              add_mul (G23 * (phi2 - phi3)) (G12 * (phi2 - phi1)) phi2,
              add_comm ((G23 * (phi2 - phi3)) * phi2) ((G12 * (phi2 - phi1)) * phi2),
              add_mul (G31 * (phi3 - phi1)) (G23 * (phi3 - phi2)) phi3,
              add_comm ((G31 * (phi3 - phi1)) * phi3) ((G23 * (phi3 - phi2)) * phi3)]
      _ = (((G12 * (phi1 - phi2)) * phi1 + (G12 * (phi2 - phi1)) * phi2) +
           ((G31 * (phi1 - phi3)) * phi1 + (G23 * (phi2 - phi3)) * phi2)) +
          ((G23 * (phi3 - phi2)) * phi3 + (G31 * (phi3 - phi1)) * phi3) := by
          rw [add_add_add_comm ((G12 * (phi1 - phi2)) * phi1) ((G31 * (phi1 - phi3)) * phi1)
                ((G12 * (phi2 - phi1)) * phi2) ((G23 * (phi2 - phi3)) * phi2)]
      _ = (G12 * sq (phi1 - phi2) +
           ((G23 * (phi2 - phi3)) * phi2 + (G31 * (phi1 - phi3)) * phi1)) +
          ((G23 * (phi3 - phi2)) * phi3 + (G31 * (phi3 - phi1)) * phi3) := by
          rw [m40_delta_branch_pair G12 phi1 phi2,
              add_comm ((G31 * (phi1 - phi3)) * phi1) ((G23 * (phi2 - phi3)) * phi2)]
      _ = G12 * sq (phi1 - phi2) +
          (((G23 * (phi2 - phi3)) * phi2 + (G23 * (phi3 - phi2)) * phi3) +
           ((G31 * (phi1 - phi3)) * phi1 + (G31 * (phi3 - phi1)) * phi3)) := by
          rw [add_assoc (G12 * sq (phi1 - phi2))
                ((G23 * (phi2 - phi3)) * phi2 + (G31 * (phi1 - phi3)) * phi1)
                ((G23 * (phi3 - phi2)) * phi3 + (G31 * (phi3 - phi1)) * phi3),
              add_add_add_comm ((G23 * (phi2 - phi3)) * phi2) ((G31 * (phi1 - phi3)) * phi1)
                ((G23 * (phi3 - phi2)) * phi3) ((G31 * (phi3 - phi1)) * phi3)]
      _ = (G12 * sq (phi1 - phi2) + G23 * sq (phi2 - phi3)) + G31 * sq (phi3 - phi1) := by
          rw [m40_delta_branch_pair G23 phi2 phi3,
              add_comm ((G31 * (phi1 - phi3)) * phi1) ((G31 * (phi3 - phi1)) * phi3),
              m40_delta_branch_pair G31 phi3 phi1,
              ← add_assoc (G12 * sq (phi1 - phi2)) (G23 * sq (phi2 - phi3)) (G31 * sq (phi3 - phi1))]
  exact ⟨h_i1, h_i2, h_i3, h_diss⟩

/-- **Theorem 40.2 (`emergent_delta_to_wye_resistance_synthesis`)**:
    Inverse Delta-to-Wye (`Δ → Y`) Resistance Synthesis, Bijective Round-Trip Inversion, &
    Two-Terminal Gromov Effective-Resistance Realization:
    Given positive `Δ`-mesh resistances `0 < R12, 0 < R23, 0 < R31` (`R_loop := R12 + R23 + R31 > 0`),
    define the synthesized Wye star resistances
    `R1 := (R12 * R31) / R_loop`, `R2 := (R23 * R12) / R_loop`, `R3 := (R31 * R23) / R_loop`:
    1. `0 < R1 ∧ 0 < R2 ∧ 0 < R3`;
    2. **Exact `Δ → Y → Δ` Conductance Recovery**: setting `G1 := inv R1, G2 := inv R2, G3 := inv R3`,
       `(G1 * G2) / (G1 + G2 + G3) = inv R12`, `(G2 * G3) / (G1 + G2 + G3) = inv R23`, and
       `(G3 * G1) / (G1 + G2 + G3) = inv R31`;
    3. **Exact Dual `Y → Δ` Resistance Recovery**:
       `((R1 * R2 + R2 * R3) + R3 * R1) / R3 = R12`,
       `((R1 * R2 + R2 * R3) + R3 * R1) / R1 = R23`,
       `((R1 * R2 + R2 * R3) + R3 * R1) / R2 = R31`;
    4. **Open-Port Driving-Point Effective-Resistance Equivalence & Gromov Triangle Excess**:
       `R1 + R2 = (R12 * (R23 + R31)) / R_loop`, `R2 + R3 = (R23 * (R31 + R12)) / R_loop`,
       `R3 + R1 = (R31 * (R12 + R23)) / R_loop`, and `((R1 + R2) + (R2 + R3)) - (R3 + R1) = 2 * R2 > 0`. -/
theorem emergent_delta_to_wye_resistance_synthesis
    {R12 R23 R31 : F}
    (hR12 : (0 : F) < R12) (hR23 : (0 : F) < R23) (hR31 : (0 : F) < R31) :
    let R_loop := (R12 + R23) + R31
    let R1 := (R12 * R31) / R_loop
    let R2 := (R23 * R12) / R_loop
    let R3 := (R31 * R23) / R_loop
    let G1 := inv R1
    let G2 := inv R2
    let G3 := inv R3
    let R_prod_sum := (R1 * R2 + R2 * R3) + R3 * R1
    ((0 : F) < R1 ∧ (0 : F) < R2 ∧ (0 : F) < R3) ∧
    (((G1 * G2) / ((G1 + G2) + G3) = inv R12) ∧
     ((G2 * G3) / ((G1 + G2) + G3) = inv R23) ∧
     ((G3 * G1) / ((G1 + G2) + G3) = inv R31)) ∧
    ((R_prod_sum / R3 = R12) ∧ (R_prod_sum / R1 = R23) ∧ (R_prod_sum / R2 = R31)) ∧
    ((R1 + R2 = (R12 * (R23 + R31)) / R_loop) ∧
     (R2 + R3 = (R23 * (R31 + R12)) / R_loop) ∧
     (R3 + R1 = (R31 * (R12 + R23)) / R_loop) ∧
     (((R1 + R2) + (R2 + R3)) - (R3 + R1) = (2 : F) * R2)) := by
  let R_loop := (R12 + R23) + R31
  let R1 := (R12 * R31) / R_loop
  let R2 := (R23 * R12) / R_loop
  let R3 := (R31 * R23) / R_loop
  let G1 := inv R1
  let G2 := inv R2
  let G3 := inv R3
  let P := (R12 * R23) * R31
  have hR_loop_pos : (0 : F) < R_loop := add_pos (add_pos hR12 hR23) hR31
  have hR_loop_ne : R_loop ≠ 0 := ne_of_gt hR_loop_pos
  have hR12_ne : R12 ≠ 0 := ne_of_gt hR12
  have hR23_ne : R23 ≠ 0 := ne_of_gt hR23
  have hR31_ne : R31 ≠ 0 := ne_of_gt hR31
  have hP_pos : (0 : F) < P := OrderedField.mul_pos (OrderedField.mul_pos hR12 hR23) hR31
  have hP_ne : P ≠ 0 := ne_of_gt hP_pos
  have hR1_pos : (0 : F) < R1 := div_pos (OrderedField.mul_pos hR12 hR31) hR_loop_pos
  have hR2_pos : (0 : F) < R2 := div_pos (OrderedField.mul_pos hR23 hR12) hR_loop_pos
  have hR3_pos : (0 : F) < R3 := div_pos (OrderedField.mul_pos hR31 hR23) hR_loop_pos
  have hR1_ne : R1 ≠ 0 := ne_of_gt hR1_pos
  have hR2_ne : R2 ≠ 0 := ne_of_gt hR2_pos
  have hR3_ne : R3 ≠ 0 := ne_of_gt hR3_pos
  have hG_sum_pos : (0 : F) < (G1 + G2) + G3 :=
    add_pos (add_pos (inv_pos hR1_pos) (inv_pos hR2_pos)) (inv_pos hR3_pos)
  have hG_sum_ne : (G1 + G2) + G3 ≠ 0 := ne_of_gt hG_sum_pos
  have hR1_mul : R1 * R_loop = R12 * R31 := div_mul_cancel (R12 * R31) hR_loop_ne
  have hR2_mul : R2 * R_loop = R23 * R12 := div_mul_cancel (R23 * R12) hR_loop_ne
  have hR3_mul : R3 * R_loop = R31 * R23 := div_mul_cancel (R31 * R23) hR_loop_ne
  have hP_alt : (R31 * R23) * R12 = P := by
    show (R31 * R23) * R12 = (R12 * R23) * R31
    rw [mul_comm (R31 * R23) R12, mul_comm R31 R23, ← mul_assoc R12 R23 R31]
  have hG1_P : G1 * P = R_loop * R23 := by
    apply m40_eq_of_mul_left_cancel hR1_ne
    calc R1 * (G1 * P)
      _ = (R1 * G1) * P := (mul_assoc R1 G1 P).symm
      _ = P := by rw [mul_inv_cancel hR1_ne, one_mul]
      _ = (R12 * R31) * R23 := by
          show (R12 * R23) * R31 = (R12 * R31) * R23
          rw [mul_assoc R12 R23 R31, mul_comm R23 R31, ← mul_assoc R12 R31 R23]
      _ = (R1 * R_loop) * R23 := by rw [← hR1_mul]
      _ = R1 * (R_loop * R23) := mul_assoc R1 R_loop R23
  have hG2_P : G2 * P = R_loop * R31 := by
    apply m40_eq_of_mul_left_cancel hR2_ne
    calc R2 * (G2 * P)
      _ = (R2 * G2) * P := (mul_assoc R2 G2 P).symm
      _ = P := by rw [mul_inv_cancel hR2_ne, one_mul]
      _ = (R23 * R12) * R31 := by
          show (R12 * R23) * R31 = (R23 * R12) * R31
          rw [mul_comm R12 R23]
      _ = (R2 * R_loop) * R31 := by rw [← hR2_mul]
      _ = R2 * (R_loop * R31) := mul_assoc R2 R_loop R31
  have hG3_P : G3 * P = R_loop * R12 := by
    apply m40_eq_of_mul_left_cancel hR3_ne
    calc R3 * (G3 * P)
      _ = (R3 * G3) * P := (mul_assoc R3 G3 P).symm
      _ = P := by rw [mul_inv_cancel hR3_ne, one_mul]
      _ = (R31 * R23) * R12 := hP_alt.symm
      _ = (R3 * R_loop) * R12 := by rw [← hR3_mul]
      _ = R3 * (R_loop * R12) := mul_assoc R3 R_loop R12
  have hGsum_P : ((G1 + G2) + G3) * P = R_loop * R_loop := by
    calc ((G1 + G2) + G3) * P
      _ = (G1 * P + G2 * P) + G3 * P := by rw [add_mul (G1 + G2) G3 P, add_mul G1 G2 P]
      _ = (R_loop * R23 + R_loop * R31) + R_loop * R12 := by rw [hG1_P, hG2_P, hG3_P]
      _ = R_loop * ((R23 + R31) + R12) := by rw [← mul_add R_loop R23 R31, ← mul_add R_loop (R23 + R31) R12]
      _ = R_loop * R_loop := by rw [m40_three_sum_cycle1 R12 R23 R31]
  have h_rec12 : (G1 * G2) / ((G1 + G2) + G3) = inv R12 := by
    apply Eq.symm
    apply (eq_div_iff_mul_eq hG_sum_ne).mpr
    apply eq_of_mul_right_cancel hP_ne
    apply eq_of_mul_right_cancel hP_ne
    have h_inv12_P : inv R12 * P = R23 * R31 := by
      show inv R12 * ((R12 * R23) * R31) = R23 * R31
      rw [mul_assoc R12 R23 R31, ← mul_assoc (inv R12) R12 (R23 * R31),
          inv_mul_cancel hR12_ne, one_mul]
    calc ((((G1 + G2) + G3) * inv R12) * P) * P
      _ = (((G1 + G2) + G3) * P) * (inv R12 * P) := by
          rw [mul_assoc (((G1 + G2) + G3) * inv R12) P P,
              mul_mul_mul_comm ((G1 + G2) + G3) (inv R12) P P]
      _ = (R_loop * R_loop) * (R23 * R31) := by rw [hGsum_P, h_inv12_P]
      _ = (R_loop * R23) * (R_loop * R31) := mul_mul_mul_comm R_loop R_loop R23 R31
      _ = (G1 * P) * (G2 * P) := by rw [← hG1_P, ← hG2_P]
      _ = ((G1 * G2) * P) * P := by
          rw [mul_mul_mul_comm G1 P G2 P, ← mul_assoc (G1 * G2) P P]
  have h_rec23 : (G2 * G3) / ((G1 + G2) + G3) = inv R23 := by
    apply Eq.symm
    apply (eq_div_iff_mul_eq hG_sum_ne).mpr
    apply eq_of_mul_right_cancel hP_ne
    apply eq_of_mul_right_cancel hP_ne
    have h_inv23_P : inv R23 * P = R31 * R12 := by
      show inv R23 * ((R12 * R23) * R31) = R31 * R12
      rw [mul_comm R12 R23, mul_assoc R23 R12 R31,
          ← mul_assoc (inv R23) R23 (R12 * R31), inv_mul_cancel hR23_ne, one_mul,
          mul_comm R12 R31]
    calc ((((G1 + G2) + G3) * inv R23) * P) * P
      _ = (((G1 + G2) + G3) * P) * (inv R23 * P) := by
          rw [mul_assoc (((G1 + G2) + G3) * inv R23) P P,
              mul_mul_mul_comm ((G1 + G2) + G3) (inv R23) P P]
      _ = (R_loop * R_loop) * (R31 * R12) := by rw [hGsum_P, h_inv23_P]
      _ = (R_loop * R31) * (R_loop * R12) := mul_mul_mul_comm R_loop R_loop R31 R12
      _ = (G2 * P) * (G3 * P) := by rw [← hG2_P, ← hG3_P]
      _ = ((G2 * G3) * P) * P := by
          rw [mul_mul_mul_comm G2 P G3 P, ← mul_assoc (G2 * G3) P P]
  have h_rec31 : (G3 * G1) / ((G1 + G2) + G3) = inv R31 := by
    apply Eq.symm
    apply (eq_div_iff_mul_eq hG_sum_ne).mpr
    apply eq_of_mul_right_cancel hP_ne
    apply eq_of_mul_right_cancel hP_ne
    have h_inv31_P : inv R31 * P = R12 * R23 := by
      show inv R31 * ((R12 * R23) * R31) = R12 * R23
      rw [mul_comm (R12 * R23) R31, ← mul_assoc (inv R31) R31 (R12 * R23),
          inv_mul_cancel hR31_ne, one_mul]
    calc ((((G1 + G2) + G3) * inv R31) * P) * P
      _ = (((G1 + G2) + G3) * P) * (inv R31 * P) := by
          rw [mul_assoc (((G1 + G2) + G3) * inv R31) P P,
              mul_mul_mul_comm ((G1 + G2) + G3) (inv R31) P P]
      _ = (R_loop * R_loop) * (R12 * R23) := by rw [hGsum_P, h_inv31_P]
      _ = (R_loop * R12) * (R_loop * R23) := mul_mul_mul_comm R_loop R_loop R12 R23
      _ = (G3 * P) * (G1 * P) := by rw [← hG3_P, ← hG1_P]
      _ = ((G3 * G1) * P) * P := by
          rw [mul_mul_mul_comm G3 P G1 P, ← mul_assoc (G3 * G1) P P]
  have h_prod_sum_loop :
      (((R1 * R2 + R2 * R3) + R3 * R1) * R_loop) * R_loop = P * R_loop := by
    have ht12 : (R1 * R2) * (R_loop * R_loop) = P * R12 := by
      calc (R1 * R2) * (R_loop * R_loop)
        _ = (R1 * R_loop) * (R2 * R_loop) := mul_mul_mul_comm R1 R2 R_loop R_loop
        _ = (R12 * R31) * (R23 * R12) := by rw [hR1_mul, hR2_mul]
        _ = R12 * (R31 * (R23 * R12)) := mul_assoc R12 R31 (R23 * R12)
        _ = R12 * ((R23 * R12) * R31) := by rw [mul_comm R31 (R23 * R12)]
        _ = R12 * P := by
            show R12 * ((R23 * R12) * R31) = R12 * ((R12 * R23) * R31)
            rw [mul_comm R23 R12]
        _ = P * R12 := mul_comm R12 P
    have ht23 : (R2 * R3) * (R_loop * R_loop) = P * R23 := by
      calc (R2 * R3) * (R_loop * R_loop)
        _ = (R2 * R_loop) * (R3 * R_loop) := mul_mul_mul_comm R2 R3 R_loop R_loop
        _ = (R23 * R12) * (R31 * R23) := by rw [hR2_mul, hR3_mul]
        _ = (R12 * R23) * (R31 * R23) := by rw [mul_comm R23 R12]
        _ = P * R23 := (mul_assoc (R12 * R23) R31 R23).symm
    have ht31 : (R3 * R1) * (R_loop * R_loop) = P * R31 := by
      calc (R3 * R1) * (R_loop * R_loop)
        _ = (R3 * R_loop) * (R1 * R_loop) := mul_mul_mul_comm R3 R1 R_loop R_loop
        _ = (R31 * R23) * (R12 * R31) := by rw [hR3_mul, hR1_mul]
        _ = ((R31 * R23) * R12) * R31 := (mul_assoc (R31 * R23) R12 R31).symm
        _ = P * R31 := by rw [hP_alt]
    calc (((R1 * R2 + R2 * R3) + R3 * R1) * R_loop) * R_loop
      _ = ((R1 * R2 + R2 * R3) + R3 * R1) * (R_loop * R_loop) := mul_assoc _ R_loop R_loop
      _ = ((R1 * R2) * (R_loop * R_loop) + (R2 * R3) * (R_loop * R_loop)) +
          (R3 * R1) * (R_loop * R_loop) := by
          rw [add_mul (R1 * R2 + R2 * R3) (R3 * R1) (R_loop * R_loop),
              add_mul (R1 * R2) (R2 * R3) (R_loop * R_loop)]
      _ = (P * R12 + P * R23) + P * R31 := by rw [ht12, ht23, ht31]
      _ = P * R_loop := by rw [← mul_add P R12 R23, ← mul_add P (R12 + R23) R31]
  have h_prod_sum : ((R1 * R2 + R2 * R3) + R3 * R1) * R_loop = P :=
    eq_of_mul_right_cancel hR_loop_ne h_prod_sum_loop
  have h_dual12 : ((R1 * R2 + R2 * R3) + R3 * R1) / R3 = R12 := by
    apply Eq.symm
    apply (eq_div_iff_mul_eq hR3_ne).mpr
    apply eq_of_mul_right_cancel hR_loop_ne
    calc (R3 * R12) * R_loop
      _ = (R3 * R_loop) * R12 := by
          rw [mul_assoc R3 R12 R_loop, mul_comm R12 R_loop, ← mul_assoc R3 R_loop R12]
      _ = (R31 * R23) * R12 := by rw [hR3_mul]
      _ = P := hP_alt
      _ = ((R1 * R2 + R2 * R3) + R3 * R1) * R_loop := h_prod_sum.symm
  have h_dual23 : ((R1 * R2 + R2 * R3) + R3 * R1) / R1 = R23 := by
    apply Eq.symm
    apply (eq_div_iff_mul_eq hR1_ne).mpr
    apply eq_of_mul_right_cancel hR_loop_ne
    calc (R1 * R23) * R_loop
      _ = (R1 * R_loop) * R23 := by
          rw [mul_assoc R1 R23 R_loop, mul_comm R23 R_loop, ← mul_assoc R1 R_loop R23]
      _ = (R12 * R31) * R23 := by rw [hR1_mul]
      _ = P := by
          show (R12 * R31) * R23 = (R12 * R23) * R31
          rw [mul_assoc R12 R31 R23, mul_comm R31 R23, ← mul_assoc R12 R23 R31]
      _ = ((R1 * R2 + R2 * R3) + R3 * R1) * R_loop := h_prod_sum.symm
  have h_dual31 : ((R1 * R2 + R2 * R3) + R3 * R1) / R2 = R31 := by
    apply Eq.symm
    apply (eq_div_iff_mul_eq hR2_ne).mpr
    apply eq_of_mul_right_cancel hR_loop_ne
    calc (R2 * R31) * R_loop
      _ = (R2 * R_loop) * R31 := by
          rw [mul_assoc R2 R31 R_loop, mul_comm R31 R_loop, ← mul_assoc R2 R_loop R31]
      _ = (R23 * R12) * R31 := by rw [hR2_mul]
      _ = P := by
          show (R23 * R12) * R31 = (R12 * R23) * R31
          rw [mul_comm R23 R12]
      _ = ((R1 * R2 + R2 * R3) + R3 * R1) * R_loop := h_prod_sum.symm
  have h_reff12 : R1 + R2 = (R12 * (R23 + R31)) / R_loop := by
    calc (R12 * R31) / R_loop + (R23 * R12) / R_loop
      _ = (R12 * R31 + R23 * R12) / R_loop := (m40_add_div _ _ R_loop).symm
      _ = (R12 * (R23 + R31)) / R_loop := by
          rw [mul_comm R23 R12, add_comm (R12 * R31) (R12 * R23), ← mul_add R12 R23 R31]
  have h_reff23 : R2 + R3 = (R23 * (R31 + R12)) / R_loop := by
    calc (R23 * R12) / R_loop + (R31 * R23) / R_loop
      _ = (R23 * R12 + R31 * R23) / R_loop := (m40_add_div _ _ R_loop).symm
      _ = (R23 * (R31 + R12)) / R_loop := by
          rw [mul_comm R31 R23, add_comm (R23 * R12) (R23 * R31), ← mul_add R23 R31 R12]
  have h_reff31 : R3 + R1 = (R31 * (R12 + R23)) / R_loop := by
    calc (R31 * R23) / R_loop + (R12 * R31) / R_loop
      _ = (R31 * R23 + R12 * R31) / R_loop := (m40_add_div _ _ R_loop).symm
      _ = (R31 * (R12 + R23)) / R_loop := by
          rw [mul_comm R12 R31, add_comm (R31 * R23) (R31 * R12), ← mul_add R31 R12 R23]
  have h_gromov : ((R1 + R2) + (R2 + R3)) - (R3 + R1) = (2 : F) * R2 := by
    calc ((R1 + R2) + (R2 + R3)) - (R3 + R1)
      _ = ((R1 + R3) + (R2 + R2)) - (R1 + R3) := by
          rw [add_comm R2 R3, add_add_add_comm R1 R2 R3 R2, add_comm R3 R1]
      _ = R2 + R2 := by
          rw [add_comm (R1 + R3) (R2 + R2), add_sub_cancel]
      _ = (2 : F) * R2 := (m40_two_mul R2).symm
  exact ⟨⟨hR1_pos, hR2_pos, hR3_pos⟩,
         ⟨h_rec12, h_rec23, h_rec31⟩,
         ⟨h_dual12, h_dual23, h_dual31⟩,
         ⟨h_reff12, h_reff23, h_reff31, h_gromov⟩⟩

/-! ### 40.3 General `N`-Terminal Kron Star-Mesh Schur Complement Elimination & Cauchy-Lagrange Identity -/

theorem m40_n_star_kcl_expand (N : Nat) (g phi : Fin N → F) (phi0 : F) :
    finSum N (fun k => g k * (phi k - phi0)) =
      finSum N (fun k => g k * phi k) - (finSum N g) * phi0 := by
  calc finSum N (fun k => g k * (phi k - phi0))
    _ = finSum N (fun k => g k * phi k - g k * phi0) :=
        finSum_congr (fun k => mul_sub (g k) (phi k) phi0)
    _ = finSum N (fun k => g k * phi k) - finSum N (fun k => g k * phi0) :=
        finSum_sub N _ _
    _ = finSum N (fun k => g k * phi k) - (finSum N g) * phi0 := by
        rw [← m40_finSum_mul N g phi0]

/-- **Theorem 40.3 (`emergent_n_port_kron_star_mesh_invariance`)**:
    General `N`-Terminal Kron Star-Mesh Schur Complement Elimination & Cauchy-Lagrange Dissipation Identity:
    For any degree-`N` interior star node `phi0` connected to `N` terminals `phi : Fin N → F` via
    conductances `g : Fin N → F` with `G_sum := finSum N g ≠ 0`:
    1. Interior KCL `finSum N (fun k => g k * (phi k - phi0)) = 0` holds **if and only if**
       `phi0 = finSum N (fun k => g k * phi k) / G_sum`;
    2. **Exact `N`-Port Terminal Current Equivalence**:
       `∀ i : Fin N, g i * (phi i - phi0) = finSum N (fun j => ((g i * g j) / G_sum) * (phi i - phi j))`;
    3. **General `N`-Port Kron Dissipation Invariance (Cauchy-Lagrange Identity)**:
       `finSum N (fun k => g k * sq (phi k - phi0)) =
          (finSum N (fun i => finSum N (fun j => ((g i * g j) / G_sum) * sq (phi i - phi j)))) / 2`. -/
theorem emergent_n_port_kron_star_mesh_invariance
    (N : Nat) (g phi : Fin N → F) (phi0 : F)
    (hG_sum : finSum N g ≠ 0) :
    let G_sum := finSum N g
    ((finSum N (fun k => g k * (phi k - phi0)) = 0) ↔
      phi0 = finSum N (fun k => g k * phi k) / G_sum) ∧
    (finSum N (fun k => g k * (phi k - phi0)) = 0 →
      (∀ i : Fin N,
        g i * (phi i - phi0) =
          finSum N (fun j => ((g i * g j) / G_sum) * (phi i - phi j))) ∧
      (finSum N (fun k => g k * sq (phi k - phi0)) =
        (finSum N (fun i => finSum N (fun j =>
          ((g i * g j) / G_sum) * sq (phi i - phi j)))) / 2)) := by
  let G_sum := finSum N g
  have h_kcl_iff :
      (finSum N (fun k => g k * (phi k - phi0)) = 0) ↔
        phi0 = finSum N (fun k => g k * phi k) / G_sum := by
    constructor
    · intro h
      rw [m40_n_star_kcl_expand N g phi phi0] at h
      exact (eq_div_iff_mul_eq hG_sum).mpr (sub_eq_zero_iff.mp h).symm
    · intro h
      rw [m40_n_star_kcl_expand N g phi phi0]
      exact sub_eq_zero_iff.mpr ((eq_div_iff_mul_eq hG_sum).mp h).symm
  refine ⟨h_kcl_iff, ?_⟩
  intro h_kcl
  have h_phi0_mul : G_sum * phi0 = finSum N (fun k => g k * phi k) :=
    (eq_div_iff_mul_eq hG_sum).mp (h_kcl_iff.mp h_kcl)
  have h_curr :
      ∀ i : Fin N,
        g i * (phi i - phi0) =
          finSum N (fun j => ((g i * g j) / G_sum) * (phi i - phi j)) := by
    intro i
    apply eq_of_mul_right_cancel hG_sum
    have h_lhs :
        (g i * (phi i - phi0)) * G_sum =
          finSum N (fun j => (g i * g j) * (phi i - phi j)) := by
      calc (g i * (phi i - phi0)) * G_sum
        _ = g i * ((phi i - phi0) * G_sum) := mul_assoc (g i) (phi i - phi0) G_sum
        _ = g i * (phi i * G_sum - phi0 * G_sum) := by rw [sub_mul]
        _ = g i * (finSum N (fun j => g j * phi i) - finSum N (fun j => g j * phi j)) := by
            have h_p_g : phi i * G_sum = finSum N (fun j => g j * phi i) := by
              rw [mul_comm (phi i) G_sum]
              exact m40_finSum_mul N g (phi i)
            rw [h_p_g, mul_comm phi0 G_sum, h_phi0_mul]
        _ = g i * finSum N (fun j => g j * (phi i - phi j)) := by
            rw [← finSum_sub N (fun j => g j * phi i) (fun j => g j * phi j)]
            have h_c :
                finSum N (fun j => g j * phi i - g j * phi j) =
                  finSum N (fun j => g j * (phi i - phi j)) :=
              finSum_congr (fun j => (mul_sub (g j) (phi i) (phi j)).symm)
            rw [h_c]
        _ = finSum N (fun j => (g i * g j) * (phi i - phi j)) := by
            rw [mul_finSum N (g i)]
            exact finSum_congr (fun j => (mul_assoc (g i) (g j) (phi i - phi j)).symm)
    have h_rhs :
        (finSum N (fun j => ((g i * g j) / G_sum) * (phi i - phi j))) * G_sum =
          finSum N (fun j => (g i * g j) * (phi i - phi j)) := by
      rw [m40_finSum_mul N _ G_sum]
      apply finSum_congr
      intro j
      calc (((g i * g j) / G_sum) * (phi i - phi j)) * G_sum
        _ = (((g i * g j) / G_sum) * G_sum) * (phi i - phi j) := by
            rw [mul_assoc ((g i * g j) / G_sum) (phi i - phi j) G_sum,
                mul_comm (phi i - phi j) G_sum,
                ← mul_assoc ((g i * g j) / G_sum) G_sum (phi i - phi j)]
        _ = (g i * g j) * (phi i - phi j) := by
            rw [div_mul_cancel (g i * g j) hG_sum]
    exact h_lhs.trans h_rhs.symm
  have h_diss :
      finSum N (fun k => g k * sq (phi k - phi0)) =
        (finSum N (fun i => finSum N (fun j =>
          ((g i * g j) / G_sum) * sq (phi i - phi j)))) / 2 := by
    have h_port_power :
        finSum N (fun k => g k * sq (phi k - phi0)) =
          finSum N (fun i =>
            finSum N (fun j => (((g i * g j) / G_sum) * (phi i - phi j)) * phi i)) := by
      calc finSum N (fun k => g k * sq (phi k - phi0))
        _ = finSum N (fun k => (g k * (phi k - phi0)) * phi k - (g k * (phi k - phi0)) * phi0) := by
            apply finSum_congr
            intro k
            unfold sq
            rw [← mul_assoc (g k) (phi k - phi0) (phi k - phi0), mul_sub]
        _ = finSum N (fun k => (g k * (phi k - phi0)) * phi k) -
            (finSum N (fun k => g k * (phi k - phi0))) * phi0 := by
            rw [finSum_sub N, ← m40_finSum_mul N (fun k => g k * (phi k - phi0)) phi0]
        _ = finSum N (fun i => (g i * (phi i - phi0)) * phi i) := by
            rw [h_kcl, zero_mul, sub_zero]
        _ = finSum N (fun i =>
              finSum N (fun j => (((g i * g j) / G_sum) * (phi i - phi j)) * phi i)) := by
            apply finSum_congr
            intro i
            rw [h_curr i, m40_finSum_mul N _ (phi i)]
    apply (eq_div_iff_mul_eq two_ne_zero).mpr
    rw [mul_comm (2 : F), m40_mul_two, h_port_power]
    calc finSum N (fun i =>
           finSum N (fun j => (((g i * g j) / G_sum) * (phi i - phi j)) * phi i)) +
         finSum N (fun j =>
           finSum N (fun i => (((g j * g i) / G_sum) * (phi j - phi i)) * phi j))
      _ = finSum N (fun i =>
            finSum N (fun j => (((g i * g j) / G_sum) * (phi i - phi j)) * phi i)) +
          finSum N (fun i =>
            finSum N (fun j => (((g j * g i) / G_sum) * (phi j - phi i)) * phi j)) := by
          rw [finSum_comm N N (fun j i => (((g j * g i) / G_sum) * (phi j - phi i)) * phi j)]
      _ = finSum N (fun i =>
            finSum N (fun j =>
              (((g i * g j) / G_sum) * (phi i - phi j)) * phi i +
              (((g j * g i) / G_sum) * (phi j - phi i)) * phi j)) := by
          rw [← finSum_add N]
          exact finSum_congr (fun i => (finSum_add N _ _).symm)
      _ = finSum N (fun i =>
            finSum N (fun j => ((g i * g j) / G_sum) * sq (phi i - phi j))) := by
          apply finSum_congr
          intro i
          apply finSum_congr
          intro j
          rw [mul_comm (g j) (g i)]
          exact m40_delta_branch_pair ((g i * g j) / G_sum) (phi i) (phi j)
  exact ⟨h_curr, h_diss⟩

/-- **Theorem 40.4 (`emergent_n_port_kron_variational_schur_minimum`)**:
    Variational Characterization of `N`-Port Kron Schur Complement Elimination & Port KCL Conservation:
    1. **Exact Star Pythagorean Decomposition**: for ANY trial interior star potential `psi : F`,
       `finSum N (fun k => g k * sq (phi k - psi)) - finSum N (fun k => g k * sq (phi k - phi0)) =
          (finSum N g) * sq (phi0 - psi)`;
    2. **Strict Variational Minimum**: when `0 < finSum N g`, the KCL star potential `phi0` uniquely
       minimizes `psi ↦ finSum N (fun k => g k * sq (phi k - psi))` over all `psi : F`;
    3. **Global KCL Neutrality of Kron-Reduced Mesh Currents**:
       `finSum N (fun i => finSum N (fun j => ((g i * g j) / finSum N g) * (phi i - phi j))) = 0`. -/
theorem emergent_n_port_kron_variational_schur_minimum
    (N : Nat) (g phi : Fin N → F) (phi0 psi : F)
    (h_kcl : finSum N (fun k => g k * (phi k - phi0)) = 0) :
    (finSum N (fun k => g k * sq (phi k - psi)) - finSum N (fun k => g k * sq (phi k - phi0)) =
      (finSum N g) * sq (phi0 - psi)) ∧
    ((0 : F) < finSum N g →
      (finSum N (fun k => g k * sq (phi k - phi0)) ≤ finSum N (fun k => g k * sq (phi k - psi))) ∧
      (psi ≠ phi0 →
        finSum N (fun k => g k * sq (phi k - phi0)) < finSum N (fun k => g k * sq (phi k - psi)))) ∧
    (finSum N g ≠ 0 →
      finSum N (fun i =>
        finSum N (fun j => ((g i * g j) / finSum N g) * (phi i - phi j))) = 0) := by
  have h_pyth :
      finSum N (fun k => g k * sq (phi k - psi)) - finSum N (fun k => g k * sq (phi k - phi0)) =
        (finSum N g) * sq (phi0 - psi) := by
    have h_step :
        ∀ k : Fin N, (phi k - psi) - (phi k - phi0) = phi0 - psi := by
      intro k
      calc (phi k - psi) - (phi k - phi0)
        _ = (phi k - phi k) - (psi - phi0) := m40_sub_sub_sub_comm (phi k) psi (phi k) phi0
        _ = 0 - (psi - phi0) := by rw [sub_self (phi k)]
        _ = phi0 - psi := by rw [sub_eq_add_neg, zero_add, neg_sub]
    calc finSum N (fun k => g k * sq (phi k - psi)) - finSum N (fun k => g k * sq (phi k - phi0))
      _ = finSum N (fun k => g k * sq (phi k - psi) - g k * sq (phi k - phi0)) :=
          (finSum_sub N _ _).symm
      _ = finSum N (fun k =>
            g k * sq (phi0 - psi) +
            ((g k * (phi k - phi0)) * (phi0 - psi) +
             (g k * (phi k - phi0)) * (phi0 - psi))) := by
          apply finSum_congr
          intro k
          rw [m40_weighted_sq_diff (g k) (phi k - phi0) (phi k - psi), h_step k]
      _ = finSum N (fun k => g k * sq (phi0 - psi)) +
          (finSum N (fun k => (g k * (phi k - phi0)) * (phi0 - psi)) +
           finSum N (fun k => (g k * (phi k - phi0)) * (phi0 - psi))) := by
          rw [finSum_add N, finSum_add N]
      _ = (finSum N g) * sq (phi0 - psi) := by
          rw [← m40_finSum_mul N g (sq (phi0 - psi)),
              ← m40_finSum_mul N (fun k => g k * (phi k - phi0)) (phi0 - psi),
              h_kcl, zero_mul, add_zero, add_zero]
  have h_min :
      (0 : F) < finSum N g →
        (finSum N (fun k => g k * sq (phi k - phi0)) ≤ finSum N (fun k => g k * sq (phi k - psi))) ∧
        (psi ≠ phi0 →
          finSum N (fun k => g k * sq (phi k - phi0)) < finSum N (fun k => g k * sq (phi k - psi))) := by
    intro hG_pos
    refine ⟨?_, ?_⟩
    · apply hyst_sub_nonneg_iff.mp
      rw [h_pyth]
      exact mul_nonneg (le_of_lt hG_pos) (sq_nonneg (phi0 - psi))
    · intro hne
      apply lt_of_sub_pos
      rw [h_pyth]
      have hdiff_ne : phi0 - psi ≠ 0 :=
        fun h0 => hne (sub_eq_zero_iff.mp h0).symm
      exact OrderedField.mul_pos hG_pos (sq_pos_of_ne_zero hdiff_ne)
  have h_neutral :
      finSum N g ≠ 0 →
        finSum N (fun i =>
          finSum N (fun j => ((g i * g j) / finSum N g) * (phi i - phi j))) = 0 := by
    intro hG_ne
    have h_curr := (emergent_n_port_kron_star_mesh_invariance N g phi phi0 hG_ne).2 h_kcl
    calc finSum N (fun i =>
           finSum N (fun j => ((g i * g j) / finSum N g) * (phi i - phi j)))
      _ = finSum N (fun i => g i * (phi i - phi0)) :=
          finSum_congr (fun i => (h_curr.1 i).symm)
      _ = 0 := h_kcl
  exact ⟨h_pyth, h_min, h_neutral⟩

/-! ### 40.4 1-Lipschitz Truncation, Effective-Resistance Metric Axioms, & Triangle Inequality -/

/-- Abstract order-clamping relation `fz = max(m, z)` over `OrderedField F`
    (usable both with explicit `maxF` under `[DecidableRel]` and `[DecidableRel]`-free over `Fin V`). -/
def m40_IsClamped (m z fz : F) : Prop :=
  (m ≤ z ∧ fz = z) ∨ (z < m ∧ fz = m)

theorem m40_maxF_is_clamped [DecidableRel (fun a b : F => a < b)] (m z : F) :
    m40_IsClamped m z (maxF m z) := by
  unfold m40_IsClamped maxF
  by_cases h : m < z
  · rw [if_pos h]
    exact Or.inl ⟨le_of_lt h, rfl⟩
  · rw [if_neg h]
    cases (le_iff_lt_or_eq z m).mp (hyst_not_lt_iff_le.mp h) with
    | inl hlt => exact Or.inr ⟨hlt, rfl⟩
    | inr heq =>
      rw [heq]
      exact Or.inl ⟨le_refl m, rfl⟩

theorem m40_clamped_at_self {m fm : F} (h : m40_IsClamped m m fm) : fm = m := by
  cases h with
  | inl hl => exact hl.2
  | inr hr => exact hr.2

theorem m40_clamped_of_le {m z fz : F} (h : m40_IsClamped m z fz) (hle : m ≤ z) : fz = z := by
  cases h with
  | inl hl => exact hl.2
  | inr hr => exact False.elim ((hyst_not_lt_iff_le.mpr hle) hr.1)

theorem m40_le_of_clamped_eq {m z fz : F} (h : m40_IsClamped m z fz) (heq : fz = z) : m ≤ z := by
  cases h with
  | inl hl => exact hl.1
  | inr hr =>
    have hzm : z = m := heq.symm.trans hr.2
    have hlt : z < m := hr.1
    rw [hzm] at hlt
    exact False.elim (OrderedField.lt_irrefl m hlt)

/-- Pointwise co-monotonicity of `(z ↦ max(m, z))` and `(z ↦ z - max(m, z))`:
    `0 ≤ (fx - fy) * ((x - y) - (fx - fy))` for all `x, y, m : F`. -/
theorem m40_clamped_comonotone_prod_nonneg {m x y fx fy : F}
    (hx : m40_IsClamped m x fx) (hy : m40_IsClamped m y fy) :
    (0 : F) ≤ (fx - fy) * ((x - y) - (fx - fy)) := by
  cases hx with
  | inl hx_ge =>
    cases hy with
    | inl hy_ge =>
      rw [hx_ge.2, hy_ge.2, sub_self, mul_zero]
      exact le_refl 0
    | inr hy_lt =>
      rw [hx_ge.2, hy_lt.2]
      have h_id : (x - y) - (x - m) = m - y := by
        calc (x - y) - (x - m)
          _ = (x - x) - (y - m) := m40_sub_sub_sub_comm x y x m
          _ = 0 - (y - m) := by rw [sub_self x]
          _ = m - y := by rw [sub_eq_add_neg, zero_add, neg_sub]
      rw [h_id]
      exact mul_nonneg (hyst_sub_nonneg_iff.mpr hx_ge.1) (le_of_lt (sub_pos_of_lt hy_lt.1))
  | inr hx_lt =>
    cases hy with
    | inl hy_ge =>
      rw [hx_lt.2, hy_ge.2]
      have h_id : (x - y) - (m - y) = x - m := by
        calc (x - y) - (m - y)
          _ = (x - m) - (y - y) := m40_sub_sub_sub_comm x y m y
          _ = x - m := by rw [sub_self y, sub_zero]
      rw [h_id]
      have h_neg : (m - y) * (x - m) = (y - m) * (m - x) := by
        rw [← neg_sub y m, ← neg_sub m x, neg_mul_neg]
      rw [h_neg]
      exact mul_nonneg (hyst_sub_nonneg_iff.mpr hy_ge.1) (le_of_lt (sub_pos_of_lt hx_lt.1))
    | inr hy_lt =>
      rw [hx_lt.2, hy_lt.2, sub_self, zero_mul]
      exact le_refl 0

theorem m40_clamped_sq_diff_decomp {m x y fx fy : F}
    (hx : m40_IsClamped m x fx) (hy : m40_IsClamped m y fy) :
    (sq (x - y) - sq (fx - fy) =
      sq ((x - y) - (fx - fy)) +
      ((fx - fy) * ((x - y) - (fx - fy)) + (fx - fy) * ((x - y) - (fx - fy)))) ∧
    (sq ((x - y) - (fx - fy)) ≤ (x - y) * ((x - y) - (fx - fy))) ∧
    (sq (fx - fy) ≤ sq (x - y)) := by
  let df := fx - fy
  let dh := (x - y) - (fx - fy)
  have h_exp : sq (x - y) - sq df = sq dh + (df * dh + df * dh) :=
    m40_sq_diff_expand df (x - y)
  have h_prod : (0 : F) ≤ df * dh := m40_clamped_comonotone_prod_nonneg hx hy
  have h_dh_bound : sq dh ≤ (x - y) * dh := by
    apply hyst_sub_nonneg_iff.mp
    have h_split : (x - y) * dh - sq dh = df * dh := by
      unfold sq
      calc (x - y) * dh - dh * dh
        _ = ((x - y) - dh) * dh := (sub_mul (x - y) dh dh).symm
        _ = df * dh := by
            have h_sub : (x - y) - ((x - y) - df) = df := by
              calc (x - y) - ((x - y) - df)
                _ = ((x - y) - (x - y)) - (0 - df) := by
                    have h0 : (x - y) = (x - y) - 0 := (sub_zero (x - y)).symm
                    conv => lhs; arg 1; rw [h0]
                    exact m40_sub_sub_sub_comm (x - y) 0 (x - y) df
                _ = df := by rw [sub_self, sub_eq_add_neg 0 df, zero_add, sub_eq_add_neg, zero_add, neg_neg]
            rw [h_sub]
    rw [h_split]
    exact h_prod
  have h_lip : sq df ≤ sq (x - y) := by
    apply hyst_sub_nonneg_iff.mp
    rw [h_exp]
    exact add_nonneg (sq_nonneg dh) (add_nonneg h_prod h_prod)
  exact ⟨h_exp, h_dh_bound, h_lip⟩

/-- **Theorem 40.5 (`emergent_maxF_truncation_one_lipschitz`)**:
    1-Lipschitz Contraction of Potential Truncation `x ↦ maxF m x` over `OrderedField F`:
    1. For ALL `m, x, y : F`, `sq (maxF m x - maxF m y) ≤ sq (x - y)`;
    2. Whenever one endpoint lies strictly below `m` and the other at or above `m`
       (`(x < m ∧ m ≤ y) ∨ (y < m ∧ m ≤ x)`), truncation contracts **strictly**:
       `sq (maxF m x - maxF m y) < sq (x - y)`. -/
theorem emergent_maxF_truncation_one_lipschitz
    [DecidableRel (fun a b : F => a < b)] (m x y : F) :
    (sq (maxF m x - maxF m y) ≤ sq (x - y)) ∧
    (((x < m ∧ m ≤ y) ∨ (y < m ∧ m ≤ x)) →
      sq (maxF m x - maxF m y) < sq (x - y)) := by
  have hx := m40_maxF_is_clamped m x
  have hy := m40_maxF_is_clamped m y
  have h_dec := m40_clamped_sq_diff_decomp hx hy
  refine ⟨h_dec.2.2, ?_⟩
  intro h_cross
  apply lt_of_sub_pos
  rw [h_dec.1]
  have h_prod := m40_clamped_comonotone_prod_nonneg hx hy
  have h_dh_ne : (x - y) - (maxF m x - maxF m y) ≠ 0 := by
    cases h_cross with
    | inl hxy =>
      have hfx : maxF m x = m := by
        unfold maxF
        rw [if_neg (hyst_not_lt_iff_le.mpr (le_of_lt hxy.1))]
      have hfy : maxF m y = y := m40_clamped_of_le hy hxy.2
      rw [hfx, hfy]
      have h_id : (x - y) - (m - y) = x - m := by
        calc (x - y) - (m - y)
          _ = (x - m) - (y - y) := m40_sub_sub_sub_comm x y m y
          _ = x - m := by rw [sub_self y, sub_zero]
      rw [h_id]
      intro h0
      have hxm : x = m := sub_eq_zero_iff.mp h0
      rw [hxm] at hxy
      exact OrderedField.lt_irrefl m hxy.1
    | inr hyx =>
      have hfx : maxF m x = x := m40_clamped_of_le hx hyx.2
      have hfy : maxF m y = m := by
        unfold maxF
        rw [if_neg (hyst_not_lt_iff_le.mpr (le_of_lt hyx.1))]
      rw [hfx, hfy]
      have h_id : (x - y) - (x - m) = m - y := by
        calc (x - y) - (x - m)
          _ = (x - x) - (y - m) := m40_sub_sub_sub_comm x y x m
          _ = m - y := by rw [sub_self x, sub_eq_add_neg 0 (y - m), zero_add, neg_sub]
      rw [h_id]
      exact ne_of_gt (sub_pos_of_lt hyx.1)
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h_dh_ne) (add_nonneg h_prod h_prod)

/-- `[DecidableRel]`-free constructive existence of a clamped vector on `Fin n` (zero `Classical.choice`!). -/
theorem m40_exists_clamped_vec :
    ∀ (n : Nat) (m : F) (phi : Fin n → F),
      ∃ phi_c : Fin n → F, ∀ v : Fin n, m40_IsClamped m (phi v) (phi_c v)
  | 0, _, phi =>
    ⟨phi, fun v => False.elim (by cases v.isLt)⟩
  | n + 1, m, phi => by
    cases m40_exists_clamped_vec n m (fun i => phi (castSuccFin i)) with
    | intro phi_init h_init =>
      cases OrderedField.lt_trichotomy (phi (lastFin n)) m with
      | inl h_lt =>
        refine ⟨fun v => if h : v.val < n then phi_init ⟨v.val, h⟩ else m, ?_⟩
        intro v
        dsimp only
        cases lt_or_eq_of_lt_succ v.isLt with
        | inl hv_lt =>
          let w : Fin n := ⟨v.val, hv_lt⟩
          have h_phi_eq : phi v = phi (castSuccFin w) := congrArg phi (fin_eq_of_val_eq rfl)
          have h_dite : (if h : v.val < n then phi_init ⟨v.val, h⟩ else m) = phi_init w :=
            dif_pos hv_lt
          rw [h_dite, h_phi_eq]
          exact h_init w
        | inr hv_eq_n =>
          have hv_last : v = lastFin n := fin_eq_of_val_eq hv_eq_n
          have h_not_lt : ¬ (v.val < n) := fun h => nat_ne_of_lt h hv_eq_n
          have h_dite : (if h : v.val < n then phi_init ⟨v.val, h⟩ else m) = m :=
            dif_neg h_not_lt
          rw [h_dite, hv_last]
          exact Or.inr ⟨h_lt, rfl⟩
      | inr h_ge_or =>
        have h_le : m ≤ phi (lastFin n) := by
          cases h_ge_or with
          | inl h_eq =>
            rw [h_eq]
            exact le_refl m
          | inr h_gt =>
            exact le_of_lt h_gt
        refine ⟨fun v => if h : v.val < n then phi_init ⟨v.val, h⟩ else phi (lastFin n), ?_⟩
        intro v
        dsimp only
        cases lt_or_eq_of_lt_succ v.isLt with
        | inl hv_lt =>
          let w : Fin n := ⟨v.val, hv_lt⟩
          have h_phi_eq : phi v = phi (castSuccFin w) := congrArg phi (fin_eq_of_val_eq rfl)
          have h_dite :
              (if h : v.val < n then phi_init ⟨v.val, h⟩ else phi (lastFin n)) = phi_init w :=
            dif_pos hv_lt
          rw [h_dite, h_phi_eq]
          exact h_init w
        | inr hv_eq_n =>
          have hv_last : v = lastFin n := fin_eq_of_val_eq hv_eq_n
          have h_not_lt : ¬ (v.val < n) := fun h => nat_ne_of_lt h hv_eq_n
          have h_dite :
              (if h : v.val < n then phi_init ⟨v.val, h⟩ else phi (lastFin n)) =
                phi (lastFin n) :=
            dif_neg h_not_lt
          rw [h_dite, hv_last]
          exact Or.inl ⟨h_le, rfl⟩

/-! ### 40.5 Discrete Green-Gauss Unit-Dipole Algebra & Metric Space Axioms -/

theorem m40_dot_unit_dipole {V : Nat} (psi : Fin V → F) (a b : Fin V) :
    dot psi (fun v => (if a = v then (1 : F) else 0) - (if b = v then (1 : F) else 0)) =
      psi a - psi b := by
  unfold dot
  calc finSum V (fun v =>
         psi v * ((if a = v then (1 : F) else 0) - (if b = v then (1 : F) else 0)))
    _ = finSum V (fun v =>
          (if a = v then psi v else 0) - (if b = v then psi v else 0)) := by
        apply finSum_congr
        intro v
        rw [mul_sub, mul_ite_zero, mul_ite_zero, mul_one]
    _ = finSum V (fun v => if a = v then psi v else 0) -
        finSum V (fun v => if b = v then psi v else 0) := finSum_sub V _ _
    _ = psi a - psi b := by
        rw [finSum_ite_eq V a psi, finSum_ite_eq V b psi]

theorem m40_ite_add (p : Prop) [inst : Decidable p] (a b : F) :
    (if p then a + b else (0 : F)) = (if p then a else 0) + (if p then b else 0) := by
  cases inst with
  | isFalse _ => exact (add_zero (0 : F)).symm
  | isTrue _  => rfl

private theorem m40_ite_sub (p : Prop) [inst : Decidable p] (a b : F) :
    (if p then a - b else (0 : F)) = (if p then a else 0) - (if p then b else 0) := by
  cases inst with
  | isFalse _ => exact (sub_zero (0 : F)).symm
  | isTrue _  => rfl

theorem m40_ite_neg (p : Prop) [inst : Decidable p] (a : F) :
    (if p then -a else (0 : F)) = -(if p then a else 0) := by
  cases inst with
  | isFalse _ => exact (neg_zero (F := F)).symm
  | isTrue _  => rfl

theorem m40_ite_zero (p : Prop) [inst : Decidable p] :
    (if p then (0 : F) else 0) = 0 := by
  cases inst with
  | isFalse _ => rfl
  | isTrue _  => rfl

private theorem m40_divergence_add {V E : Nat}
    (G : CircuitGraph V E) (i1 i2 : Fin E → F) (v : Fin V) :
    divergence G (fun e => i1 e + i2 e) v = divergence G i1 v + divergence G i2 v := by
  unfold divergence
  calc finSum E (fun e =>
          (if G.src e = v then i1 e + i2 e else 0) -
          (if G.dst e = v then i1 e + i2 e else 0))
    _ = finSum E (fun e =>
          ((if G.src e = v then i1 e else 0) - (if G.dst e = v then i1 e else 0)) +
          ((if G.src e = v then i2 e else 0) - (if G.dst e = v then i2 e else 0))) := by
        apply finSum_congr
        intro e
        rw [m40_ite_add (G.src e = v) (i1 e) (i2 e),
            m40_ite_add (G.dst e = v) (i1 e) (i2 e)]
        exact (sub_add_sub_comm _ _ _ _).symm
    _ = divergence G i1 v + divergence G i2 v := finSum_add E _ _

private theorem m40_divergence_sub {V E : Nat}
    (G : CircuitGraph V E) (i1 i2 : Fin E → F) (v : Fin V) :
    divergence G (fun e => i1 e - i2 e) v = divergence G i1 v - divergence G i2 v := by
  unfold divergence
  calc finSum E (fun e =>
          (if G.src e = v then i1 e - i2 e else 0) -
          (if G.dst e = v then i1 e - i2 e else 0))
    _ = finSum E (fun e =>
          ((if G.src e = v then i1 e else 0) - (if G.dst e = v then i1 e else 0)) -
          ((if G.src e = v then i2 e else 0) - (if G.dst e = v then i2 e else 0))) := by
        apply finSum_congr
        intro e
        rw [m40_ite_sub (G.src e = v) (i1 e) (i2 e),
            m40_ite_sub (G.dst e = v) (i1 e) (i2 e)]
        exact m40_sub_sub_sub_comm _ _ _ _
    _ = divergence G i1 v - divergence G i2 v := finSum_sub E _ _

theorem m40_divergence_neg {V E : Nat}
    (G : CircuitGraph V E) (i : Fin E → F) (v : Fin V) :
    divergence G (fun e => -(i e)) v = -(divergence G i v) := by
  unfold divergence
  calc finSum E (fun e =>
          (if G.src e = v then -(i e) else 0) -
          (if G.dst e = v then -(i e) else 0))
    _ = finSum E (fun e =>
          -((if G.src e = v then i e else 0) - (if G.dst e = v then i e else 0))) := by
        apply finSum_congr
        intro e
        rw [m40_ite_neg (G.src e = v) (i e), m40_ite_neg (G.dst e = v) (i e),
            m40_neg_sub_neg]
    _ = -(divergence G i v) := finSum_neg E _

theorem m40_divergence_zero {V E : Nat} (G : CircuitGraph V E) (v : Fin V) :
    divergence G (fun _ => (0 : F)) v = 0 := by
  unfold divergence
  calc finSum E (fun e =>
         (if G.src e = v then (0 : F) else 0) - (if G.dst e = v then (0 : F) else 0))
    _ = finSum E (fun _ => (0 : F)) := by
        apply finSum_congr
        intro e
        rw [m40_ite_zero (G.src e = v), m40_ite_zero (G.dst e = v), sub_self]
    _ = 0 := finSum_zero E

private theorem m40_coboundary_sub {V E : Nat}
    (G : CircuitGraph V E) (phi1 phi2 : Fin V → F) (e : Fin E) :
    coboundary G (fun v => phi1 v - phi2 v) e =
      coboundary G phi1 e - coboundary G phi2 e := by
  unfold coboundary
  exact m40_sub_sub_sub_comm (phi1 (G.src e)) (phi2 (G.src e))
    (phi1 (G.dst e)) (phi2 (G.dst e))

theorem m40_coboundary_neg {V E : Nat}
    (G : CircuitGraph V E) (phi : Fin V → F) (e : Fin E) :
    coboundary G (fun v => -(phi v)) e = -(coboundary G phi e) := by
  unfold coboundary
  exact m40_neg_sub_neg (phi (G.src e)) (phi (G.dst e))

private theorem m40_thomson_pythagorean {V E : Nat}
    (G : CircuitGraph V E) (R i_true i_trial : Fin E → F) (phi : Fin V → F)
    (h_ohm : ∀ e : Fin E, R e * i_true e = coboundary G phi e)
    (h_div_eq : ∀ w : Fin V, divergence G i_trial w = divergence G i_true w) :
    finSum E (fun e => R e * sq (i_trial e)) - finSum E (fun e => R e * sq (i_true e)) =
      finSum E (fun e => R e * sq (i_trial e - i_true e)) := by
  have h_orth : dot (coboundary G phi) (fun e => i_trial e - i_true e) = 0 := by
    rw [discrete_green_gauss]
    apply dot_zero_right
    intro w
    rw [m40_divergence_sub, h_div_eq w, sub_self]
  calc finSum E (fun e => R e * sq (i_trial e)) - finSum E (fun e => R e * sq (i_true e))
    _ = finSum E (fun e => R e * sq (i_trial e) - R e * sq (i_true e)) :=
        (finSum_sub E _ _).symm
    _ = finSum E (fun e =>
          R e * sq (i_trial e - i_true e) +
          (coboundary G phi e * (i_trial e - i_true e) +
           coboundary G phi e * (i_trial e - i_true e))) := by
        apply finSum_congr
        intro e
        rw [m40_weighted_sq_diff (R e) (i_true e) (i_trial e), h_ohm e]
    _ = finSum E (fun e => R e * sq (i_trial e - i_true e)) +
        (dot (coboundary G phi) (fun e => i_trial e - i_true e) +
         dot (coboundary G phi) (fun e => i_trial e - i_true e)) := by
        rw [finSum_add, finSum_add]
        rfl
    _ = finSum E (fun e => R e * sq (i_trial e - i_true e)) := by
        rw [h_orth, add_zero, add_zero]

/-- **Theorem 40.6 (`emergent_effective_resistance_metric_axioms`)**:
    Effective-Resistance Metric Space Foundation Axioms (Energy-Drop Identity, Non-Negativity,
    Gauge/Loop-Flow Invariance, Zero Self-Distance, Strict Separation, & Exact Symmetry)
    proved purely from `discrete_green_gauss`:
    For ANY `G : CircuitGraph V E` with `∀ e, 0 ≤ R e` and unit-dipole Ohm-Kirchhoff state
    `(phi_ab, i_ab)` (`∀ e, R e * i_ab e = coboundary G phi_ab e`,
    `∀ v, divergence G i_ab v = (if a = v then 1 else 0) - (if b = v then 1 else 0)`):
    1. **Energy-Drop Identity & Non-Negativity**:
       `phi_ab a - phi_ab b = finSum E (fun e => R e * sq (i_ab e))` and `0 ≤ phi_ab a - phi_ab b`;
    2. **State/Gauge Uniqueness**: any second unit-dipole Ohm state `(phi_ab', i_ab')` for `(a, b)`
       satisfies `phi_ab' a - phi_ab' b = phi_ab a - phi_ab b`;
    3. **Self-Distance Zero**: if `a = b`, `phi_ab a - phi_ab b = 0` (and `i = 0` is a valid zero-dissipation state);
    4. **Strict Metric Separation (`R_eff(a, b) = 0 ↔ a = b`)**: when `∀ e, 0 < R e`,
       `phi_ab a - phi_ab b = 0 ↔ a = b`;
    5. **Exact Metric Symmetry**: `(-phi_ab, -i_ab)` is a valid unit-dipole Ohm state for `(b, a)`
       with `(-(phi_ab b)) - (-(phi_ab a)) = phi_ab a - phi_ab b`, and EVERY unit-dipole Ohm state
       `(phi_ba, i_ba)` for `(b, a)` satisfies `phi_ba b - phi_ba a = phi_ab a - phi_ab b`. -/
theorem emergent_effective_resistance_metric_axioms {V E : Nat}
    (G : CircuitGraph V E) (R : Fin E → F) (a b : Fin V)
    (phi_ab : Fin V → F) (i_ab : Fin E → F)
    (hR_nonneg : ∀ e : Fin E, (0 : F) ≤ R e)
    (h_ohm_ab : ∀ e : Fin E, R e * i_ab e = coboundary G phi_ab e)
    (h_kcl_ab : ∀ v : Fin V,
      divergence G i_ab v = (if a = v then (1 : F) else 0) - (if b = v then (1 : F) else 0)) :
    (phi_ab a - phi_ab b = finSum E (fun e => R e * sq (i_ab e)) ∧
      (0 : F) ≤ phi_ab a - phi_ab b) ∧
    (∀ (phi_ab' : Fin V → F) (i_ab' : Fin E → F),
      (∀ e : Fin E, R e * i_ab' e = coboundary G phi_ab' e) →
      (∀ v : Fin V,
        divergence G i_ab' v = (if a = v then (1 : F) else 0) - (if b = v then (1 : F) else 0)) →
      phi_ab' a - phi_ab' b = phi_ab a - phi_ab b) ∧
    (a = b →
      phi_ab a - phi_ab b = 0 ∧
      finSum E (fun e => R e * sq (i_ab e)) = 0 ∧
      (∀ v : Fin V,
        divergence G (fun _ => (0 : F)) v =
          (if a = v then (1 : F) else 0) - (if b = v then (1 : F) else 0))) ∧
    ((∀ e : Fin E, (0 : F) < R e) → (phi_ab a - phi_ab b = 0 ↔ a = b)) ∧
    ((∀ e : Fin E, R e * (-(i_ab e)) = coboundary G (fun v => -(phi_ab v)) e) ∧
     (∀ v : Fin V,
       divergence G (fun e => -(i_ab e)) v =
         (if b = v then (1 : F) else 0) - (if a = v then (1 : F) else 0)) ∧
     ((-(phi_ab b)) - (-(phi_ab a)) = phi_ab a - phi_ab b) ∧
     (∀ (phi_ba : Fin V → F) (i_ba : Fin E → F),
       (∀ e : Fin E, R e * i_ba e = coboundary G phi_ba e) →
       (∀ v : Fin V,
         divergence G i_ba v = (if b = v then (1 : F) else 0) - (if a = v then (1 : F) else 0)) →
       phi_ba b - phi_ba a = phi_ab a - phi_ab b)) := by
  have h_energy : phi_ab a - phi_ab b = finSum E (fun e => R e * sq (i_ab e)) := by
    calc phi_ab a - phi_ab b
      _ = dot phi_ab (fun v => (if a = v then (1 : F) else 0) - (if b = v then (1 : F) else 0)) :=
          (m40_dot_unit_dipole phi_ab a b).symm
      _ = dot phi_ab (divergence G i_ab) :=
          finSum_congr (fun v => by rw [h_kcl_ab v])
      _ = dot (coboundary G phi_ab) i_ab := (discrete_green_gauss G phi_ab i_ab).symm
      _ = finSum E (fun e => R e * sq (i_ab e)) := by
          unfold dot sq
          apply finSum_congr
          intro e
          rw [← h_ohm_ab e, mul_assoc]
  have h_nonneg : (0 : F) ≤ phi_ab a - phi_ab b := by
    rw [h_energy]
    exact finSum_nonneg E _ (fun e => mul_nonneg (hR_nonneg e) (sq_nonneg (i_ab e)))
  have h_unique :
      ∀ (phi_ab' : Fin V → F) (i_ab' : Fin E → F),
        (∀ e : Fin E, R e * i_ab' e = coboundary G phi_ab' e) →
        (∀ v : Fin V,
          divergence G i_ab' v = (if a = v then (1 : F) else 0) - (if b = v then (1 : F) else 0)) →
        phi_ab' a - phi_ab' b = phi_ab a - phi_ab b := by
    intro phi_ab' i_ab' h_ohm' h_kcl'
    have h1 : phi_ab' a - phi_ab' b = finSum E (fun e => (R e * i_ab' e) * i_ab e) := by
      calc phi_ab' a - phi_ab' b
        _ = dot phi_ab' (fun v => (if a = v then (1 : F) else 0) - (if b = v then (1 : F) else 0)) :=
            (m40_dot_unit_dipole phi_ab' a b).symm
        _ = dot phi_ab' (divergence G i_ab) := finSum_congr (fun v => by rw [h_kcl_ab v])
        _ = dot (coboundary G phi_ab') i_ab := (discrete_green_gauss G phi_ab' i_ab).symm
        _ = finSum E (fun e => (R e * i_ab' e) * i_ab e) :=
            finSum_congr (fun e => by rw [h_ohm' e])
    have h2 : phi_ab a - phi_ab b = finSum E (fun e => (R e * i_ab e) * i_ab' e) := by
      calc phi_ab a - phi_ab b
        _ = dot phi_ab (fun v => (if a = v then (1 : F) else 0) - (if b = v then (1 : F) else 0)) :=
            (m40_dot_unit_dipole phi_ab a b).symm
        _ = dot phi_ab (divergence G i_ab') := finSum_congr (fun v => by rw [h_kcl' v])
        _ = dot (coboundary G phi_ab) i_ab' := (discrete_green_gauss G phi_ab i_ab').symm
        _ = finSum E (fun e => (R e * i_ab e) * i_ab' e) :=
            finSum_congr (fun e => by rw [h_ohm_ab e])
    rw [h1, h2]
    apply finSum_congr
    intro e
    rw [mul_assoc (R e) (i_ab' e) (i_ab e), mul_comm (i_ab' e) (i_ab e),
        ← mul_assoc (R e) (i_ab e) (i_ab' e)]
  have h_self :
      a = b →
        phi_ab a - phi_ab b = 0 ∧
        finSum E (fun e => R e * sq (i_ab e)) = 0 ∧
        (∀ v : Fin V,
          divergence G (fun _ => (0 : F)) v =
            (if a = v then (1 : F) else 0) - (if b = v then (1 : F) else 0)) := by
    intro hab
    have h_zero_drop : phi_ab a - phi_ab b = 0 := by
      rw [hab, sub_self]
    refine ⟨h_zero_drop, h_energy.symm.trans h_zero_drop, ?_⟩
    intro v
    rw [m40_divergence_zero, hab, sub_self]
  have h_sep :
      (∀ e : Fin E, (0 : F) < R e) → (phi_ab a - phi_ab b = 0 ↔ a = b) := by
    intro hR_pos
    constructor
    · intro h0
      have h_sum0 : finSum E (fun e => R e * sq (i_ab e)) = 0 := h_energy.symm.trans h0
      have h_each0 := m40_finSum_eq_zero_of_nonneg
        (fun e => mul_nonneg (hR_nonneg e) (sq_nonneg (i_ab e))) h_sum0
      have h_i0 : ∀ e : Fin E, i_ab e = 0 := by
        intro e
        have hm := h_each0 e
        have hsq0 : sq (i_ab e) = 0 := by
          apply m40_eq_of_mul_left_cancel (ne_of_gt (hR_pos e))
          rw [hm, mul_zero]
        exact m40_eq_zero_of_sq_eq_zero hsq0
      have h_div_a : divergence G i_ab a = 0 := by
        calc divergence G i_ab a
          _ = divergence G (fun _ => (0 : F)) a := by
              unfold divergence
              apply finSum_congr
              intro e
              rw [h_i0 e]
          _ = 0 := m40_divergence_zero G a
      have h_kcl_a := h_kcl_ab a
      rw [h_div_a, if_pos rfl] at h_kcl_a
      cases (inferInstance : Decidable (b = a)) with
      | isTrue hba => exact hba.symm
      | isFalse hba =>
        rw [if_neg hba, sub_zero] at h_kcl_a
        exact False.elim (ne_of_gt OrderedField.zero_lt_one h_kcl_a.symm)
    · intro hab
      rw [hab, sub_self]
  have h_neg_ohm : ∀ e : Fin E, R e * (-(i_ab e)) = coboundary G (fun v => -(phi_ab v)) e := by
    intro e
    rw [mul_neg, h_ohm_ab e, m40_coboundary_neg]
  have h_neg_kcl :
      ∀ v : Fin V,
        divergence G (fun e => -(i_ab e)) v =
          (if b = v then (1 : F) else 0) - (if a = v then (1 : F) else 0) := by
    intro v
    rw [m40_divergence_neg, h_kcl_ab v, neg_sub]
  have h_neg_drop : (-(phi_ab b)) - (-(phi_ab a)) = phi_ab a - phi_ab b := by
    rw [sub_eq_add_neg (-(phi_ab b)) (-(phi_ab a)), neg_neg, add_comm, ← sub_eq_add_neg]
  have h_symm_all :
      ∀ (phi_ba : Fin V → F) (i_ba : Fin E → F),
        (∀ e : Fin E, R e * i_ba e = coboundary G phi_ba e) →
        (∀ v : Fin V,
          divergence G i_ba v = (if b = v then (1 : F) else 0) - (if a = v then (1 : F) else 0)) →
        phi_ba b - phi_ba a = phi_ab a - phi_ab b := by
    intro phi_ba i_ba h_ohm_ba h_kcl_ba
    have h_ba_eq : phi_ba b - phi_ba a = (-(phi_ab b)) - (-(phi_ab a)) := by
      have h1 : phi_ba b - phi_ba a = finSum E (fun e => (R e * i_ba e) * (-(i_ab e))) := by
        calc phi_ba b - phi_ba a
          _ = dot phi_ba (fun v => (if b = v then (1 : F) else 0) - (if a = v then (1 : F) else 0)) :=
              (m40_dot_unit_dipole phi_ba b a).symm
          _ = dot phi_ba (divergence G (fun e => -(i_ab e))) :=
              finSum_congr (fun v => by rw [h_neg_kcl v])
          _ = dot (coboundary G phi_ba) (fun e => -(i_ab e)) :=
              (discrete_green_gauss G phi_ba (fun e => -(i_ab e))).symm
          _ = finSum E (fun e => (R e * i_ba e) * (-(i_ab e))) :=
              finSum_congr (fun e => by rw [h_ohm_ba e])
      have h2 :
          (-(phi_ab b)) - (-(phi_ab a)) = finSum E (fun e => (R e * (-(i_ab e))) * i_ba e) := by
        calc (-(phi_ab b)) - (-(phi_ab a))
          _ = dot (fun v => -(phi_ab v))
                (fun v => (if b = v then (1 : F) else 0) - (if a = v then (1 : F) else 0)) :=
              (m40_dot_unit_dipole (fun v => -(phi_ab v)) b a).symm
          _ = dot (fun v => -(phi_ab v)) (divergence G i_ba) :=
              finSum_congr (fun v => by rw [h_kcl_ba v])
          _ = dot (coboundary G (fun v => -(phi_ab v))) i_ba :=
              (discrete_green_gauss G (fun v => -(phi_ab v)) i_ba).symm
          _ = finSum E (fun e => (R e * (-(i_ab e))) * i_ba e) :=
              finSum_congr (fun e => by rw [h_neg_ohm e])
      rw [h1, h2]
      apply finSum_congr
      intro e
      rw [mul_assoc (R e) (i_ba e) (-(i_ab e)), mul_comm (i_ba e) (-(i_ab e)),
          ← mul_assoc (R e) (-(i_ab e)) (i_ba e)]
    exact h_ba_eq.trans h_neg_drop
  exact ⟨⟨h_energy, h_nonneg⟩, h_unique, h_self, h_sep,
         ⟨h_neg_ohm, h_neg_kcl, h_neg_drop, h_symm_all⟩⟩

/-! ### 40.6 Cross-Dipole Reciprocity, Thomson Trial Bound, Harmonic Extremum Principle, & Triangle Inequality -/

/-- **Theorem 40.7 (`emergent_cross_dipole_reciprocity_and_thomson_bound`)**:
    Cross-Dipole Reciprocity Identity & Concatenated-Flow Thomson Variational Upper Bound:
    For unit-dipole Ohm states `(phi_ab, i_ab)` (`a → b`), `(phi_bc, i_bc)` (`b → c`), and
    `(phi_ac, i_ac)` (`a → c`) on `(G, R)` with `∀ e, 0 ≤ R e`:
    1. **Cross-Dipole Reciprocity**:
       `finSum E (fun e => R e * (i_ab e * i_bc e)) = phi_ab b - phi_ab c`
       AND `phi_ab b - phi_ab c = phi_bc a - phi_bc b`;
    2. **Intermediate-Node Cancellation**: `i_sum e := i_ab e + i_bc e` satisfies exact `a → c`
       unit-dipole KCL `divergence G i_sum v = (if a = v then 1 else 0) - (if c = v then 1 else 0)`;
    3. **Quadratic Trial Dissipation Expansion**:
       `finSum E (fun e => R e * sq (i_ab e + i_bc e)) =
          ((phi_ab a - phi_ab b) + (phi_bc b - phi_bc c)) + (2 : F) * (phi_ab b - phi_ab c)`;
    4. **Thomson Variational Bound on `R_eff(a, c)`**:
       `phi_ac a - phi_ac c ≤ finSum E (fun e => R e * sq (i_ab e + i_bc e))`. -/
theorem emergent_cross_dipole_reciprocity_and_thomson_bound {V E : Nat}
    (G : CircuitGraph V E) (R : Fin E → F) (a b c : Fin V)
    (phi_ab phi_bc phi_ac : Fin V → F) (i_ab i_bc i_ac : Fin E → F)
    (hR_nonneg : ∀ e : Fin E, (0 : F) ≤ R e)
    (h_ohm_ab : ∀ e : Fin E, R e * i_ab e = coboundary G phi_ab e)
    (h_kcl_ab : ∀ v : Fin V,
      divergence G i_ab v = (if a = v then (1 : F) else 0) - (if b = v then (1 : F) else 0))
    (h_ohm_bc : ∀ e : Fin E, R e * i_bc e = coboundary G phi_bc e)
    (h_kcl_bc : ∀ v : Fin V,
      divergence G i_bc v = (if b = v then (1 : F) else 0) - (if c = v then (1 : F) else 0))
    (h_ohm_ac : ∀ e : Fin E, R e * i_ac e = coboundary G phi_ac e)
    (h_kcl_ac : ∀ v : Fin V,
      divergence G i_ac v = (if a = v then (1 : F) else 0) - (if c = v then (1 : F) else 0)) :
    (finSum E (fun e => R e * (i_ab e * i_bc e)) = phi_ab b - phi_ab c ∧
     phi_ab b - phi_ab c = phi_bc a - phi_bc b) ∧
    (∀ v : Fin V,
      divergence G (fun e => i_ab e + i_bc e) v =
        (if a = v then (1 : F) else 0) - (if c = v then (1 : F) else 0)) ∧
    (finSum E (fun e => R e * sq (i_ab e + i_bc e)) =
      ((phi_ab a - phi_ab b) + (phi_bc b - phi_bc c)) + (2 : F) * (phi_ab b - phi_ab c)) ∧
    (phi_ac a - phi_ac c ≤ finSum E (fun e => R e * sq (i_ab e + i_bc e))) := by
  have h_cross_ab : finSum E (fun e => R e * (i_ab e * i_bc e)) = phi_ab b - phi_ab c := by
    calc finSum E (fun e => R e * (i_ab e * i_bc e))
      _ = finSum E (fun e => (R e * i_ab e) * i_bc e) :=
          finSum_congr (fun e => (mul_assoc (R e) (i_ab e) (i_bc e)).symm)
      _ = dot (coboundary G phi_ab) i_bc :=
          finSum_congr (fun e => by rw [h_ohm_ab e])
      _ = dot phi_ab (divergence G i_bc) := discrete_green_gauss G phi_ab i_bc
      _ = dot phi_ab (fun v => (if b = v then (1 : F) else 0) - (if c = v then (1 : F) else 0)) :=
          finSum_congr (fun v => by rw [h_kcl_bc v])
      _ = phi_ab b - phi_ab c := m40_dot_unit_dipole phi_ab b c
  have h_cross_bc : finSum E (fun e => R e * (i_ab e * i_bc e)) = phi_bc a - phi_bc b := by
    calc finSum E (fun e => R e * (i_ab e * i_bc e))
      _ = finSum E (fun e => (R e * i_bc e) * i_ab e) := by
          apply finSum_congr
          intro e
          rw [mul_comm (i_ab e) (i_bc e), mul_assoc (R e) (i_bc e) (i_ab e)]
      _ = dot (coboundary G phi_bc) i_ab :=
          finSum_congr (fun e => by rw [h_ohm_bc e])
      _ = dot phi_bc (divergence G i_ab) := discrete_green_gauss G phi_bc i_ab
      _ = dot phi_bc (fun v => (if a = v then (1 : F) else 0) - (if b = v then (1 : F) else 0)) :=
          finSum_congr (fun v => by rw [h_kcl_ab v])
      _ = phi_bc a - phi_bc b := m40_dot_unit_dipole phi_bc a b
  have h_div_sum :
      ∀ v : Fin V,
        divergence G (fun e => i_ab e + i_bc e) v =
          (if a = v then (1 : F) else 0) - (if c = v then (1 : F) else 0) := by
    intro v
    rw [m40_divergence_add, h_kcl_ab v, h_kcl_bc v]
    exact sub_add_sub_cancel _ _ _
  have h_rab := (emergent_effective_resistance_metric_axioms G R a b phi_ab i_ab
    hR_nonneg h_ohm_ab h_kcl_ab).1.1
  have h_rbc := (emergent_effective_resistance_metric_axioms G R b c phi_bc i_bc
    hR_nonneg h_ohm_bc h_kcl_bc).1.1
  have h_rac := (emergent_effective_resistance_metric_axioms G R a c phi_ac i_ac
    hR_nonneg h_ohm_ac h_kcl_ac).1.1
  have h_expand_sum :
      finSum E (fun e => R e * sq (i_ab e + i_bc e)) =
        ((phi_ab a - phi_ab b) + (phi_bc b - phi_bc c)) + (2 : F) * (phi_ab b - phi_ab c) := by
    calc finSum E (fun e => R e * sq (i_ab e + i_bc e))
      _ = finSum E (fun e =>
            (R e * sq (i_ab e) + R e * sq (i_bc e)) +
            (R e * (i_ab e * i_bc e) + R e * (i_ab e * i_bc e))) := by
          apply finSum_congr
          intro e
          rw [m40_sq_add_expand (i_ab e) (i_bc e), mul_add, mul_add, mul_add]
      _ = (finSum E (fun e => R e * sq (i_ab e)) + finSum E (fun e => R e * sq (i_bc e))) +
          (finSum E (fun e => R e * (i_ab e * i_bc e)) +
           finSum E (fun e => R e * (i_ab e * i_bc e))) := by
          rw [finSum_add, finSum_add, finSum_add]
      _ = ((phi_ab a - phi_ab b) + (phi_bc b - phi_bc c)) + (2 : F) * (phi_ab b - phi_ab c) := by
          rw [← h_rab, ← h_rbc, h_cross_ab, ← m40_two_mul (phi_ab b - phi_ab c)]
  have h_thom :
      phi_ac a - phi_ac c ≤ finSum E (fun e => R e * sq (i_ab e + i_bc e)) := by
    rw [h_rac]
    apply hyst_sub_nonneg_iff.mp
    rw [m40_thomson_pythagorean G R i_ac (fun e => i_ab e + i_bc e) phi_ac
      h_ohm_ac (fun w => (h_div_sum w).trans (h_kcl_ac w).symm)]
    exact finSum_nonneg E _ (fun e => mul_nonneg (hR_nonneg e) (sq_nonneg _))
  exact ⟨⟨h_cross_ab, h_cross_ab.symm.trans h_cross_bc⟩, h_div_sum, h_expand_sum, h_thom⟩

/-- **Theorem 40.8 (`emergent_unit_dipole_harmonic_potential_bounds`)**:
    Discrete Harmonic No-Undershoot (Sink-Minimum) & No-Overshoot (Source-Maximum) Theorem
    proved purely via 1-Lipschitz potential clamping and `discrete_green_gauss`
    (ZERO graph-connectivity induction, ZERO `[DecidableRel]`, ZERO `Classical.choice`, valid for ALL `0 ≤ R e`!):
    1. **Sink-Minimum Bound (`phi_ab b ≤ phi_ab c`)**: if `(phi_ab, i_ab)` is a unit-dipole Ohm state
       `a → b` and ANY flow `i_bc` carries unit dipole `b → c`, then `phi_ab b ≤ phi_ab c`;
    2. **Source-Maximum Bound (`phi_ab c ≤ phi_ab a`)**: if `(phi_ab, i_ab)` is a unit-dipole Ohm state
       `a → b` and ANY flow `i_ac` carries unit dipole `a → c`, then `phi_ab c ≤ phi_ab a`. -/
theorem emergent_unit_dipole_harmonic_potential_bounds {V E : Nat}
    (G : CircuitGraph V E) (R : Fin E → F) (a b c : Fin V)
    (phi_ab : Fin V → F) (i_ab : Fin E → F)
    (hR_nonneg : ∀ e : Fin E, (0 : F) ≤ R e)
    (h_ohm_ab : ∀ e : Fin E, R e * i_ab e = coboundary G phi_ab e)
    (h_kcl_ab : ∀ v : Fin V,
      divergence G i_ab v = (if a = v then (1 : F) else 0) - (if b = v then (1 : F) else 0)) :
    ((∀ i_bc : Fin E → F,
       (∀ v : Fin V,
         divergence G i_bc v = (if b = v then (1 : F) else 0) - (if c = v then (1 : F) else 0)) →
       phi_ab b ≤ phi_ab c) ∧
     (∀ i_ac : Fin E → F,
       (∀ v : Fin V,
         divergence G i_ac v = (if a = v then (1 : F) else 0) - (if c = v then (1 : F) else 0)) →
       phi_ab c ≤ phi_ab a)) := by
  have h_sink_min :
      ∀ {x y z : Fin V} {phi_xy : Fin V → F} {i_xy i_yz : Fin E → F},
        (∀ e : Fin E, R e * i_xy e = coboundary G phi_xy e) →
        (∀ v : Fin V,
          divergence G i_xy v = (if x = v then (1 : F) else 0) - (if y = v then (1 : F) else 0)) →
        (∀ v : Fin V,
          divergence G i_yz v = (if y = v then (1 : F) else 0) - (if z = v then (1 : F) else 0)) →
        phi_xy y ≤ phi_xy z := by
    intro x y z phi_xy i_xy i_yz h_ohm_xy h_kcl_xy h_kcl_yz
    have h_yx_le : phi_xy y ≤ phi_xy x :=
      hyst_sub_nonneg_iff.mp
        (emergent_effective_resistance_metric_axioms G R x y phi_xy i_xy
          hR_nonneg h_ohm_xy h_kcl_xy).1.2
    cases m40_exists_clamped_vec V (phi_xy y) phi_xy with
    | intro phi_c h_clamp =>
      have h_cy : phi_c y = phi_xy y := m40_clamped_at_self (h_clamp y)
      have h_cx : phi_c x = phi_xy x := m40_clamped_of_le (h_clamp x) h_yx_le
      let dphi : Fin V → F := fun v => phi_xy v - phi_c v
      have h_orth_xy : finSum E (fun e => coboundary G dphi e * i_xy e) = 0 := by
        calc finSum E (fun e => coboundary G dphi e * i_xy e)
          _ = dot (coboundary G dphi) i_xy := rfl
          _ = dot dphi (divergence G i_xy) := discrete_green_gauss G dphi i_xy
          _ = dot dphi (fun v => (if x = v then (1 : F) else 0) - (if y = v then (1 : F) else 0)) :=
              finSum_congr (fun v => by rw [h_kcl_xy v])
          _ = dphi x - dphi y := m40_dot_unit_dipole dphi x y
          _ = 0 := by
              show (phi_xy x - phi_c x) - (phi_xy y - phi_c y) = 0
              rw [h_cx, h_cy, sub_self, sub_self, sub_self]
      have h_edge_bound :
          ∀ e : Fin E,
            sq (coboundary G dphi e) ≤ R e * (coboundary G dphi e * i_xy e) := by
        intro e
        have h_dh_eq :
            coboundary G dphi e =
              (phi_xy (G.src e) - phi_xy (G.dst e)) - (phi_c (G.src e) - phi_c (G.dst e)) :=
          m40_coboundary_sub G phi_xy phi_c e
        have h_dec := (m40_clamped_sq_diff_decomp
          (h_clamp (G.src e)) (h_clamp (G.dst e))).2.1
        rw [← h_dh_eq] at h_dec
        have h_dz : phi_xy (G.src e) - phi_xy (G.dst e) = R e * i_xy e := (h_ohm_xy e).symm
        rw [h_dz, mul_assoc (R e) (i_xy e) (coboundary G dphi e),
            mul_comm (i_xy e) (coboundary G dphi e)] at h_dec
        exact h_dec
      have h_edge_nonneg : ∀ e : Fin E, (0 : F) ≤ coboundary G dphi e * i_xy e := by
        intro e
        cases (le_iff_lt_or_eq 0 (R e)).mp (hR_nonneg e) with
        | inl hR_pos =>
          have h_sq_nn := hyst_le_trans (sq_nonneg (coboundary G dphi e)) (h_edge_bound e)
          have h_inv_nn : (0 : F) ≤ inv (R e) := le_of_lt (inv_pos hR_pos)
          have h_mul := mul_nonneg h_inv_nn h_sq_nn
          rw [← mul_assoc (inv (R e)) (R e) _, inv_mul_cancel (ne_of_gt hR_pos), one_mul] at h_mul
          exact h_mul
        | inr hR0 =>
          have h_eb := h_edge_bound e
          rw [← hR0, zero_mul] at h_eb
          have h_sq0 : sq (coboundary G dphi e) = 0 :=
            hyst_le_antisymm h_eb (sq_nonneg _)
          rw [m40_eq_zero_of_sq_eq_zero h_sq0, zero_mul]
          exact le_refl 0
      have h_each_zero := m40_finSum_eq_zero_of_nonneg h_edge_nonneg h_orth_xy
      have h_cob_zero : ∀ e : Fin E, coboundary G dphi e = 0 := by
        intro e
        have h_eb := h_edge_bound e
        rw [h_each_zero e, mul_zero] at h_eb
        exact m40_eq_zero_of_sq_eq_zero (hyst_le_antisymm h_eb (sq_nonneg _))
      have h_pair_yz : dphi y - dphi z = 0 := by
        calc dphi y - dphi z
          _ = dot dphi (fun v => (if y = v then (1 : F) else 0) - (if z = v then (1 : F) else 0)) :=
              (m40_dot_unit_dipole dphi y z).symm
          _ = dot dphi (divergence G i_yz) := finSum_congr (fun v => by rw [h_kcl_yz v])
          _ = dot (coboundary G dphi) i_yz := (discrete_green_gauss G dphi i_yz).symm
          _ = finSum E (fun _ => (0 : F)) :=
              finSum_congr (fun e => by rw [h_cob_zero e, zero_mul])
          _ = 0 := finSum_zero E
      have h_dz0 : phi_c z = phi_xy z := by
        have h_dy0 : dphi y = 0 := by
          show phi_xy y - phi_c y = 0
          rw [h_cy, sub_self]
        rw [h_dy0, sub_eq_add_neg 0 (dphi z), zero_add] at h_pair_yz
        have h_dphi_z : dphi z = 0 := eq_zero_of_neg_eq_zero h_pair_yz
        exact (sub_eq_zero_iff.mp h_dphi_z).symm
      exact m40_le_of_clamped_eq (h_clamp z) h_dz0
  refine ⟨fun i_bc h_kcl_bc => h_sink_min h_ohm_ab h_kcl_ab h_kcl_bc, ?_⟩
  intro i_ac h_kcl_ac
  have h_sym := (emergent_effective_resistance_metric_axioms G R a b phi_ab i_ab
    hR_nonneg h_ohm_ab h_kcl_ab).2.2.2.2
  have h_neg_le : -(phi_ab a) ≤ -(phi_ab c) :=
    h_sink_min h_sym.1 h_sym.2.1 h_kcl_ac
  have h_pos_le := hyst_neg_le_neg h_neg_le
  rw [neg_neg, neg_neg] at h_pos_le
  exact h_pos_le

/-- **Theorem 40.9 (`emergent_effective_resistance_triangle_inequality`)**:
    Effective-Resistance Metric Space Triangle Inequality & Exact Defect Identity:
    On ANY `G : CircuitGraph V E` with `∀ e, 0 ≤ R e`, for ANY unit-dipole Ohm-Kirchhoff states
    `(phi_ab, i_ab)` (`a → b`), `(phi_bc, i_bc)` (`b → c`), and `(phi_ac, i_ac)` (`a → c`):
    1. **Exact Non-Negative Triangle Defect Decomposition**:
       `((phi_ab a - phi_ab b) + (phi_bc b - phi_bc c)) - (phi_ac a - phi_ac c) =
          finSum E (fun e => R e * sq ((i_ab e + i_bc e) - i_ac e)) + (2 : F) * (phi_ab c - phi_ab b)`;
    2. **Harmonic Potential Sandwich**: `phi_ab b ≤ phi_ab c ∧ phi_ab c ≤ phi_ab a`;
    3. **Exact Effective-Resistance Metric Triangle Inequality**:
       `phi_ac a - phi_ac c ≤ (phi_ab a - phi_ab b) + (phi_bc b - phi_bc c)`! -/
theorem emergent_effective_resistance_triangle_inequality {V E : Nat}
    (G : CircuitGraph V E) (R : Fin E → F) (a b c : Fin V)
    (phi_ab phi_bc phi_ac : Fin V → F) (i_ab i_bc i_ac : Fin E → F)
    (hR_nonneg : ∀ e : Fin E, (0 : F) ≤ R e)
    (h_ohm_ab : ∀ e : Fin E, R e * i_ab e = coboundary G phi_ab e)
    (h_kcl_ab : ∀ v : Fin V,
      divergence G i_ab v = (if a = v then (1 : F) else 0) - (if b = v then (1 : F) else 0))
    (h_ohm_bc : ∀ e : Fin E, R e * i_bc e = coboundary G phi_bc e)
    (h_kcl_bc : ∀ v : Fin V,
      divergence G i_bc v = (if b = v then (1 : F) else 0) - (if c = v then (1 : F) else 0))
    (h_ohm_ac : ∀ e : Fin E, R e * i_ac e = coboundary G phi_ac e)
    (h_kcl_ac : ∀ v : Fin V,
      divergence G i_ac v = (if a = v then (1 : F) else 0) - (if c = v then (1 : F) else 0)) :
    (((phi_ab a - phi_ab b) + (phi_bc b - phi_bc c)) - (phi_ac a - phi_ac c) =
      finSum E (fun e => R e * sq ((i_ab e + i_bc e) - i_ac e)) +
      (2 : F) * (phi_ab c - phi_ab b)) ∧
    (phi_ab b ≤ phi_ab c ∧ phi_ab c ≤ phi_ab a) ∧
    (phi_ac a - phi_ac c ≤ (phi_ab a - phi_ab b) + (phi_bc b - phi_bc c)) := by
  have h_rec := emergent_cross_dipole_reciprocity_and_thomson_bound G R a b c
    phi_ab phi_bc phi_ac i_ab i_bc i_ac hR_nonneg
    h_ohm_ab h_kcl_ab h_ohm_bc h_kcl_bc h_ohm_ac h_kcl_ac
  have h_harm := emergent_unit_dipole_harmonic_potential_bounds G R a b c
    phi_ab i_ab hR_nonneg h_ohm_ab h_kcl_ab
  have h_bc_bound : phi_ab b ≤ phi_ab c := h_harm.1 i_bc h_kcl_bc
  have h_ca_bound : phi_ab c ≤ phi_ab a := h_harm.2 i_ac h_kcl_ac
  have h_rac := (emergent_effective_resistance_metric_axioms G R a c phi_ac i_ac
    hR_nonneg h_ohm_ac h_kcl_ac).1.1
  have h_pyth := m40_thomson_pythagorean G R i_ac (fun e => i_ab e + i_bc e) phi_ac
    h_ohm_ac (fun w => (h_rec.2.1 w).trans (h_kcl_ac w).symm)
  rw [← h_rac, h_rec.2.2.1] at h_pyth
  have h_defect :
      ((phi_ab a - phi_ab b) + (phi_bc b - phi_bc c)) - (phi_ac a - phi_ac c) =
        finSum E (fun e => R e * sq ((i_ab e + i_bc e) - i_ac e)) +
        (2 : F) * (phi_ab c - phi_ab b) := by
    let S := (phi_ab a - phi_ab b) + (phi_bc b - phi_bc c)
    let Rac := phi_ac a - phi_ac c
    let P_err := finSum E (fun e => R e * sq ((i_ab e + i_bc e) - i_ac e))
    have h_neg_two : -((2 : F) * (phi_ab b - phi_ab c)) = (2 : F) * (phi_ab c - phi_ab b) := by
      rw [← mul_neg, neg_sub]
    calc S - Rac
      _ = ((S + (2 : F) * (phi_ab b - phi_ab c)) - Rac) - (2 : F) * (phi_ab b - phi_ab c) := by
          rw [sub_eq_add_neg (S + (2 : F) * (phi_ab b - phi_ab c)) Rac,
              add_assoc S ((2 : F) * (phi_ab b - phi_ab c)) (-Rac),
              add_comm ((2 : F) * (phi_ab b - phi_ab c)) (-Rac),
              ← add_assoc S (-Rac) ((2 : F) * (phi_ab b - phi_ab c)),
              ← sub_eq_add_neg S Rac, add_sub_cancel]
      _ = P_err + (-((2 : F) * (phi_ab b - phi_ab c))) := by
          rw [h_pyth, sub_eq_add_neg]
      _ = P_err + (2 : F) * (phi_ab c - phi_ab b) := by rw [h_neg_two]
  have h_tri : phi_ac a - phi_ac c ≤ (phi_ab a - phi_ab b) + (phi_bc b - phi_bc c) := by
    apply hyst_sub_nonneg_iff.mp
    rw [h_defect]
    apply add_nonneg
    · exact finSum_nonneg E _ (fun e => mul_nonneg (hR_nonneg e) (sq_nonneg _))
    · exact mul_nonneg (le_of_lt two_pos) (hyst_sub_nonneg_iff.mpr h_bc_bound)
  exact ⟨h_defect, ⟨h_bc_bound, h_ca_bound⟩, h_tri⟩

/-- **Theorem 40.10 (`emergent_effective_resistance_series_cut_equality_iff`)**:
    Exact Characterization of Equality in the Effective-Resistance Triangle Inequality
    (Series Cut-Vertex Bottleneck Theorem):
    On a strictly resistive network (`∀ e, 0 < R e`),
    `phi_ac a - phi_ac c = (phi_ab a - phi_ab b) + (phi_bc b - phi_bc c)` holds **if and only if**
    `phi_ab c = phi_ab b` AND `∀ e : Fin E, i_ac e = i_ab e + i_bc e`! -/
theorem emergent_effective_resistance_series_cut_equality_iff {V E : Nat}
    (G : CircuitGraph V E) (R : Fin E → F) (a b c : Fin V)
    (phi_ab phi_bc phi_ac : Fin V → F) (i_ab i_bc i_ac : Fin E → F)
    (hR_pos : ∀ e : Fin E, (0 : F) < R e)
    (h_ohm_ab : ∀ e : Fin E, R e * i_ab e = coboundary G phi_ab e)
    (h_kcl_ab : ∀ v : Fin V,
      divergence G i_ab v = (if a = v then (1 : F) else 0) - (if b = v then (1 : F) else 0))
    (h_ohm_bc : ∀ e : Fin E, R e * i_bc e = coboundary G phi_bc e)
    (h_kcl_bc : ∀ v : Fin V,
      divergence G i_bc v = (if b = v then (1 : F) else 0) - (if c = v then (1 : F) else 0))
    (h_ohm_ac : ∀ e : Fin E, R e * i_ac e = coboundary G phi_ac e)
    (h_kcl_ac : ∀ v : Fin V,
      divergence G i_ac v = (if a = v then (1 : F) else 0) - (if c = v then (1 : F) else 0)) :
    (phi_ac a - phi_ac c = (phi_ab a - phi_ab b) + (phi_bc b - phi_bc c)) ↔
      (phi_ab c = phi_ab b ∧ ∀ e : Fin E, i_ac e = i_ab e + i_bc e) := by
  have hR_nonneg : ∀ e : Fin E, (0 : F) ≤ R e := fun e => le_of_lt (hR_pos e)
  have h_tri := emergent_effective_resistance_triangle_inequality G R a b c
    phi_ab phi_bc phi_ac i_ab i_bc i_ac hR_nonneg
    h_ohm_ab h_kcl_ab h_ohm_bc h_kcl_bc h_ohm_ac h_kcl_ac
  constructor
  · intro h_eq
    have h_def0 :
        finSum E (fun e => R e * sq ((i_ab e + i_bc e) - i_ac e)) +
          (2 : F) * (phi_ab c - phi_ab b) = 0 := by
      rw [← h_tri.1, h_eq, sub_self]
    have h_nn1 : (0 : F) ≤ finSum E (fun e => R e * sq ((i_ab e + i_bc e) - i_ac e)) :=
      finSum_nonneg E _ (fun e => mul_nonneg (hR_nonneg e) (sq_nonneg _))
    have h_nn2 : (0 : F) ≤ (2 : F) * (phi_ab c - phi_ab b) :=
      mul_nonneg (le_of_lt two_pos) (hyst_sub_nonneg_iff.mpr h_tri.2.1.1)
    have h_both := m40_add_eq_zero_of_nonneg h_nn1 h_nn2 h_def0
    have h_phi_eq : phi_ab c = phi_ab b := by
      have h_sub0 : phi_ab c - phi_ab b = 0 := by
        apply m40_eq_of_mul_left_cancel two_ne_zero
        rw [h_both.2, mul_zero]
      exact sub_eq_zero_iff.mp h_sub0
    have h_i_eq : ∀ e : Fin E, i_ac e = i_ab e + i_bc e := by
      have h_each := m40_finSum_eq_zero_of_nonneg
        (fun e => mul_nonneg (hR_nonneg e) (sq_nonneg _)) h_both.1
      intro e
      have h_sq0 : sq ((i_ab e + i_bc e) - i_ac e) = 0 := by
        apply m40_eq_of_mul_left_cancel (ne_of_gt (hR_pos e))
        rw [h_each e, mul_zero]
      exact (sub_eq_zero_iff.mp (m40_eq_zero_of_sq_eq_zero h_sq0)).symm
    exact ⟨h_phi_eq, h_i_eq⟩
  · intro h_cond
    apply Eq.symm
    apply sub_eq_zero_iff.mp
    rw [h_tri.1, h_cond.1, sub_self, mul_zero, add_zero]
    calc finSum E (fun e => R e * sq ((i_ab e + i_bc e) - i_ac e))
      _ = finSum E (fun _ => (0 : F)) := by
          apply finSum_congr
          intro e
          rw [h_cond.2 e, sub_self]
          unfold sq
          rw [mul_zero, mul_zero]
      _ = 0 := finSum_zero E

end KronReductionAndResistanceMetricModule
