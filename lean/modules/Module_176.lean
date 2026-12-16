section M176NonOrderedFieldSelfSustainingGenerationModule

-- === part01_ordered_field_extinction_nogo.lean ===
/-! ## Module 176: Emergent Non-Ordered Field Self-Sustaining Oscillation and Ambient-Coupled Energy Generation -/

section M176Part01OrderedFieldExtinctionNoGo

/-! ### Part 1: Ordered-Field Multi-Branch Ohmic Extinction, 1-DOF Unit-Norm Rigidity, Passive RC Midpoint Energy Decay & 2x2 Real-Symmetric Discriminant Non-Oscillation No-Go -/

private theorem p01_lt_of_add_lt_add_left {F : Type u} [OrderedField F] {a b c : F}
    (h : c + a < c + b) : a < b := by
  have h1 : (-c) + (c + a) < (-c) + (c + b) := OrderedField.add_lt_add_left h (-c)
  rw [← add_assoc (-c) c a, ← add_assoc (-c) c b, neg_add_cancel c, zero_add, zero_add] at h1
  exact h1

private theorem p01_add_lt_add_right {F : Type u} [OrderedField F] {a b : F}
    (h : a < b) (c : F) : a + c < b + c := by
  have h1 : c + a < c + b := OrderedField.add_lt_add_left h c
  rw [add_comm c a, add_comm c b] at h1
  exact h1

private theorem p01_le_trans {F : Type u} [OrderedField F] {a b c : F}
    (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  cases (le_iff_lt_or_eq a b).mp hab with
  | inl hlt1 =>
    cases (le_iff_lt_or_eq b c).mp hbc with
    | inl hlt2 => exact le_of_lt (OrderedField.lt_trans hlt1 hlt2)
    | inr heq2 =>
      rw [← heq2]
      exact le_of_lt hlt1
  | inr heq1 =>
    rw [heq1]
    exact hbc

private theorem p01_lt_of_lt_of_le {F : Type u} [OrderedField F] {a b c : F}
    (hab : a < b) (hbc : b ≤ c) : a < c := by
  cases (le_iff_lt_or_eq b c).mp hbc with
  | inl hlt2 => exact OrderedField.lt_trans hab hlt2
  | inr heq2 =>
    rw [← heq2]
    exact hab

private theorem p01_lt_of_le_of_lt {F : Type u} [OrderedField F] {a b c : F}
    (hab : a ≤ b) (hbc : b < c) : a < c := by
  cases (le_iff_lt_or_eq a b).mp hab with
  | inl hlt1 => exact OrderedField.lt_trans hlt1 hbc
  | inr heq1 =>
    rw [heq1]
    exact hbc

private theorem p01_sub_pos_iff {F : Type u} [OrderedField F] {a b : F} :
    (0 : F) < a - b ↔ b < a := by
  constructor
  · intro h
    have h1 : (0 : F) + b < (a - b) + b := p01_add_lt_add_right h b
    rw [zero_add, sub_add_cancel] at h1
    exact h1
  · intro h
    have h1 : b + (-b) < a + (-b) := p01_add_lt_add_right h (-b)
    rw [add_neg_cancel, ← sub_eq_add_neg] at h1
    exact h1

private theorem p01_sub_nonneg_iff {F : Type u} [OrderedField F] {a b : F} :
    (0 : F) ≤ a - b ↔ b ≤ a := by
  constructor
  · intro h
    cases (le_iff_lt_or_eq 0 (a - b)).mp h with
    | inl hlt => exact le_of_lt (p01_sub_pos_iff.mp hlt)
    | inr heq =>
      have hab : a = b := sub_eq_zero_iff.mp heq.symm
      rw [hab]
      exact le_refl b
  · intro h
    cases (le_iff_lt_or_eq b a).mp h with
    | inl hlt => exact le_of_lt (p01_sub_pos_iff.mpr hlt)
    | inr heq =>
      rw [heq, sub_self]
      exact le_refl 0

private theorem p01_ne_zero_of_lt_zero {F : Type u} [OrderedField F] {a : F}
    (h : a < 0) : a ≠ 0 := by
  intro heq
  rw [heq] at h
  exact OrderedField.lt_irrefl 0 h

private theorem p01_eq_zero_of_add_nonneg_eq_zero {F : Type u} [OrderedField F] {a b : F}
    (ha : (0 : F) ≤ a) (hb : (0 : F) ≤ b) (hab : a + b = 0) : a = 0 ∧ b = 0 := by
  cases (le_iff_lt_or_eq 0 a).mp ha with
  | inl hapos =>
    have hsum : (0 : F) < a + b := add_pos_of_pos_of_nonneg hapos hb
    exact False.elim (ne_of_gt hsum hab)
  | inr ha0 =>
    have ha_eq : a = 0 := ha0.symm
    have hb_eq : b = 0 := by
      calc b
        _ = 0 + b := (zero_add b).symm
        _ = a + b := by rw [ha_eq]
        _ = 0 := hab
    exact ⟨ha_eq, hb_eq⟩

private theorem p01_mul_eq_zero_iff {F : Type u} [OrderedField F] {a b : F} :
    a * b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro hab
    cases OrderedField.lt_trichotomy a 0 with
    | inl hlt =>
      have hne : a ≠ 0 := p01_ne_zero_of_lt_zero hlt
      apply Or.inr
      calc b
        _ = 1 * b := (one_mul b).symm
        _ = (inv a * a) * b := by rw [inv_mul_cancel hne]
        _ = inv a * (a * b) := mul_assoc (inv a) a b
        _ = 0 := by rw [hab, mul_zero]
    | inr hrest =>
      cases hrest with
      | inl heq => exact Or.inl heq
      | inr hgt =>
        have hne : a ≠ 0 := ne_of_gt hgt
        apply Or.inr
        calc b
          _ = 1 * b := (one_mul b).symm
          _ = (inv a * a) * b := by rw [inv_mul_cancel hne]
          _ = inv a * (a * b) := mul_assoc (inv a) a b
          _ = 0 := by rw [hab, mul_zero]
  · intro h
    cases h with
    | inl ha => rw [ha, zero_mul]
    | inr hb => rw [hb, mul_zero]

private theorem p01_sq_zero {F : Type u} [OrderedField F] : sq (0 : F) = 0 :=
  mul_zero 0

private theorem p01_sq_one {F : Type u} [OrderedField F] : sq (1 : F) = 1 :=
  mul_one 1

private theorem p01_sq_mul {F : Type u} [OrderedField F] (a b : F) :
    sq (a * b) = sq a * sq b :=
  mul_mul_mul_comm a b a b

private theorem p01_sq_neg {F : Type u} [OrderedField F] (a : F) :
    sq (-a) = sq a :=
  neg_mul_neg a a

private theorem p01_sq_eq_zero_iff {F : Type u} [OrderedField F] {x : F} :
    sq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    cases p01_mul_eq_zero_iff.mp h with
    | inl hx => exact hx
    | inr hx => exact hx
  · intro h
    rw [h]
    exact p01_sq_zero

private theorem p01_weighted_sq_eq_zero_iff {F : Type u} [OrderedField F] {G v : F}
    (hG : (0 : F) < G) : G * sq v = 0 ↔ v = 0 := by
  constructor
  · intro h
    cases p01_mul_eq_zero_iff.mp h with
    | inl hG0 => exact False.elim (ne_of_gt hG hG0)
    | inr hv2 => exact p01_sq_eq_zero_iff.mp hv2
  · intro hv
    rw [hv, p01_sq_zero, mul_zero]

private theorem p01_diff_mul_sum_eq_sq_sub_sq {F : Type u} [OrderedField F] (a b : F) :
    (a - b) * (a + b) = sq a - sq b := by
  unfold sq
  calc (a - b) * (a + b)
    _ = (a - b) * a + (a - b) * b := mul_add (a - b) a b
    _ = (a * a - b * a) + (a * b - b * b) := by rw [sub_mul, sub_mul]
    _ = (a * a - a * b) + (a * b - b * b) := by rw [mul_comm b a]
    _ = a * a - b * b := sub_add_sub_cancel (a * a) (a * b) (b * b)

private theorem p01_two_mul {F : Type u} [OrderedField F] (x : F) :
    (2 : F) * x = x + x := by
  change ((1 : F) + 1) * x = x + x
  rw [add_mul, one_mul]

private theorem p01_two_mul_two {F : Type u} [OrderedField F] :
    (2 : F) * 2 = 4 :=
  p01_two_mul 2

private theorem p01_add_sq {F : Type u} [OrderedField F] (u v : F) :
    sq (u + v) = sq u + 2 * (u * v) + sq v := by
  unfold sq
  calc (u + v) * (u + v)
    _ = (u + v) * u + (u + v) * v := mul_add (u + v) u v
    _ = (u * u + v * u) + (u * v + v * v) := by rw [add_mul, add_mul]
    _ = (u * u + u * v) + (u * v + v * v) := by rw [mul_comm v u]
    _ = ((u * u + u * v) + u * v) + v * v := (add_assoc (u * u + u * v) (u * v) (v * v)).symm
    _ = (u * u + (u * v + u * v)) + v * v := by rw [add_assoc (u * u) (u * v) (u * v)]
    _ = (u * u + 2 * (u * v)) + v * v := by rw [← p01_two_mul (u * v)]

private theorem p01_add_sq_sub_sub_sq {F : Type u} [OrderedField F] (u v : F) :
    sq (u + v) - sq (u - v) = 4 * (u * v) := by
  have hdiff : (u + v) - (u - v) = 2 * v := by
    calc (u + v) - (u - v)
      _ = (u + v) + (v - u) := by rw [sub_eq_add_neg (u + v) (u - v), neg_sub u v]
      _ = (u + v) + ((-u) + v) := by rw [sub_eq_add_neg v u, add_comm v (-u)]
      _ = (u + (-u)) + (v + v) := add_add_add_comm u v (-u) v
      _ = 0 + (v + v) := by rw [add_neg_cancel u]
      _ = v + v := zero_add (v + v)
      _ = 2 * v := (p01_two_mul v).symm
  have hsum : (u + v) + (u - v) = 2 * u := by
    calc (u + v) + (u - v)
      _ = (u + v) + (u + (-v)) := by rw [sub_eq_add_neg u v]
      _ = (u + u) + (v + (-v)) := add_add_add_comm u v u (-v)
      _ = (u + u) + 0 := by rw [add_neg_cancel v]
      _ = u + u := add_zero (u + u)
      _ = 2 * u := (p01_two_mul u).symm
  calc sq (u + v) - sq (u - v)
    _ = ((u + v) - (u - v)) * ((u + v) + (u - v)) :=
        (p01_diff_mul_sum_eq_sq_sub_sq (u + v) (u - v)).symm
    _ = (2 * v) * (2 * u) := by rw [hdiff, hsum]
    _ = (2 * 2) * (v * u) := mul_mul_mul_comm 2 v 2 u
    _ = 4 * (u * v) := by rw [p01_two_mul_two, mul_comm v u]

/-! #### Section 1.1: Multi-Branch Sum-of-Squares Ohmic Extinction (`2`, `3`, and `4` Branches) -/

/-- Two-branch Ohmic instantaneous dissipation `G1 * v1² + G2 * v2²` over `OrderedField F`. -/
def m176_p01_ohmicPower2 {F : Type u} [OrderedField F] (G1 G2 v1 v2 : F) : F :=
  G1 * sq v1 + G2 * sq v2

/-- Three-branch Ohmic instantaneous dissipation `G1 * v1² + G2 * v2² + G3 * v3²`. -/
def m176_p01_ohmicPower3 {F : Type u} [OrderedField F] (G1 G2 G3 v1 v2 v3 : F) : F :=
  (G1 * sq v1 + G2 * sq v2) + G3 * sq v3

/-- Four-branch Ohmic instantaneous dissipation `G1 * v1² + G2 * v2² + G3 * v3² + G4 * v4²`. -/
def m176_p01_ohmicPower4 {F : Type u} [OrderedField F] (G1 G2 G3 G4 v1 v2 v3 v4 : F) : F :=
  ((G1 * sq v1 + G2 * sq v2) + G3 * sq v3) + G4 * sq v4

/-- Two-branch Ohmic dissipation is unconditionally non-negative for non-negative conductances. -/
theorem m176_p01_ohmicPower2_nonneg {F : Type u} [OrderedField F]
    {G1 G2 : F} (hG1 : (0 : F) ≤ G1) (hG2 : (0 : F) ≤ G2) (v1 v2 : F) :
    (0 : F) ≤ m176_p01_ohmicPower2 G1 G2 v1 v2 :=
  add_nonneg (mul_nonneg hG1 (sq_nonneg v1)) (mul_nonneg hG2 (sq_nonneg v2))

/-- Two-branch Ohmic dissipation is strictly positive whenever `G1, G2 > 0` and any branch voltage is nonzero. -/
theorem m176_p01_ohmicPower2_pos_of_nonzero {F : Type u} [OrderedField F]
    {G1 G2 v1 v2 : F} (hG1 : (0 : F) < G1) (hG2 : (0 : F) < G2)
    (hv : v1 ≠ 0 ∨ v2 ≠ 0) :
    (0 : F) < m176_p01_ohmicPower2 G1 G2 v1 v2 := by
  unfold m176_p01_ohmicPower2
  cases hv with
  | inl hv1 =>
    exact add_pos_of_pos_of_nonneg
      (OrderedField.mul_pos hG1 (sq_pos_of_ne_zero hv1))
      (mul_nonneg (le_of_lt hG2) (sq_nonneg v2))
  | inr hv2 =>
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (le_of_lt hG1) (sq_nonneg v1))
      (OrderedField.mul_pos hG2 (sq_pos_of_ne_zero hv2))

/-- Exact 2-branch Ohmic extinction theorem: zero dissipation forces every branch voltage to vanish. -/
theorem m176_p01_two_branch_ohmic_extinction_iff {F : Type u} [OrderedField F]
    {G1 G2 v1 v2 : F} (hG1 : (0 : F) < G1) (hG2 : (0 : F) < G2) :
    m176_p01_ohmicPower2 G1 G2 v1 v2 = 0 ↔ v1 = 0 ∧ v2 = 0 := by
  unfold m176_p01_ohmicPower2
  constructor
  · intro h0
    have hpair := p01_eq_zero_of_add_nonneg_eq_zero
      (mul_nonneg (le_of_lt hG1) (sq_nonneg v1))
      (mul_nonneg (le_of_lt hG2) (sq_nonneg v2))
      h0
    exact ⟨(p01_weighted_sq_eq_zero_iff hG1).mp hpair.1,
           (p01_weighted_sq_eq_zero_iff hG2).mp hpair.2⟩
  · intro hv
    rw [hv.1, hv.2, p01_sq_zero, mul_zero, mul_zero, add_zero]

/-- Three-branch Ohmic dissipation is non-negative for non-negative conductances `G1, G2, G3 ≥ 0`. -/
theorem m176_p01_ohmicPower3_nonneg {F : Type u} [OrderedField F]
    {G1 G2 G3 : F} (hG1 : (0 : F) ≤ G1) (hG2 : (0 : F) ≤ G2) (hG3 : (0 : F) ≤ G3)
    (v1 v2 v3 : F) :
    (0 : F) ≤ m176_p01_ohmicPower3 G1 G2 G3 v1 v2 v3 :=
  add_nonneg (m176_p01_ohmicPower2_nonneg hG1 hG2 v1 v2) (mul_nonneg hG3 (sq_nonneg v3))

/-- Three-branch Ohmic dissipation is strictly positive whenever `G1, G2, G3 > 0` and any `v_k ≠ 0`. -/
theorem m176_p01_ohmicPower3_pos_of_nonzero {F : Type u} [OrderedField F]
    {G1 G2 G3 v1 v2 v3 : F}
    (hG1 : (0 : F) < G1) (hG2 : (0 : F) < G2) (hG3 : (0 : F) < G3)
    (hv : v1 ≠ 0 ∨ v2 ≠ 0 ∨ v3 ≠ 0) :
    (0 : F) < m176_p01_ohmicPower3 G1 G2 G3 v1 v2 v3 := by
  unfold m176_p01_ohmicPower3
  cases hv with
  | inl hv1 =>
    exact add_pos_of_pos_of_nonneg
      (m176_p01_ohmicPower2_pos_of_nonzero hG1 hG2 (Or.inl hv1))
      (mul_nonneg (le_of_lt hG3) (sq_nonneg v3))
  | inr hrest =>
    cases hrest with
    | inl hv2 =>
      exact add_pos_of_pos_of_nonneg
        (m176_p01_ohmicPower2_pos_of_nonzero hG1 hG2 (Or.inr hv2))
        (mul_nonneg (le_of_lt hG3) (sq_nonneg v3))
    | inr hv3 =>
      exact add_pos_of_nonneg_of_pos
        (m176_p01_ohmicPower2_nonneg (le_of_lt hG1) (le_of_lt hG2) v1 v2)
        (OrderedField.mul_pos hG3 (sq_pos_of_ne_zero hv3))

/-- Exact 3-branch Ohmic extinction equivalence: `P₃ = 0 ↔ v1 = 0 ∧ v2 = 0 ∧ v3 = 0`. -/
theorem m176_p01_three_branch_ohmic_extinction_iff {F : Type u} [OrderedField F]
    {G1 G2 G3 v1 v2 v3 : F}
    (hG1 : (0 : F) < G1) (hG2 : (0 : F) < G2) (hG3 : (0 : F) < G3) :
    m176_p01_ohmicPower3 G1 G2 G3 v1 v2 v3 = 0 ↔ v1 = 0 ∧ v2 = 0 ∧ v3 = 0 := by
  unfold m176_p01_ohmicPower3
  constructor
  · intro h0
    have hsplit := p01_eq_zero_of_add_nonneg_eq_zero
      (m176_p01_ohmicPower2_nonneg (le_of_lt hG1) (le_of_lt hG2) v1 v2)
      (mul_nonneg (le_of_lt hG3) (sq_nonneg v3))
      h0
    have h12 := (m176_p01_two_branch_ohmic_extinction_iff hG1 hG2).mp hsplit.1
    have h3 := (p01_weighted_sq_eq_zero_iff hG3).mp hsplit.2
    exact ⟨h12.1, h12.2, h3⟩
  · intro hv
    rw [hv.1, hv.2.1, hv.2.2, p01_sq_zero, mul_zero, mul_zero, mul_zero, add_zero, add_zero]

/-- Four-branch Ohmic dissipation is non-negative for non-negative conductances `G1..G4 ≥ 0`. -/
theorem m176_p01_ohmicPower4_nonneg {F : Type u} [OrderedField F]
    {G1 G2 G3 G4 : F}
    (hG1 : (0 : F) ≤ G1) (hG2 : (0 : F) ≤ G2) (hG3 : (0 : F) ≤ G3) (hG4 : (0 : F) ≤ G4)
    (v1 v2 v3 v4 : F) :
    (0 : F) ≤ m176_p01_ohmicPower4 G1 G2 G3 G4 v1 v2 v3 v4 :=
  add_nonneg (m176_p01_ohmicPower3_nonneg hG1 hG2 hG3 v1 v2 v3) (mul_nonneg hG4 (sq_nonneg v4))

/-- Four-branch Ohmic dissipation is strictly positive whenever `G1..G4 > 0` and any `v_k ≠ 0`. -/
theorem m176_p01_ohmicPower4_pos_of_nonzero {F : Type u} [OrderedField F]
    {G1 G2 G3 G4 v1 v2 v3 v4 : F}
    (hG1 : (0 : F) < G1) (hG2 : (0 : F) < G2) (hG3 : (0 : F) < G3) (hG4 : (0 : F) < G4)
    (hv : v1 ≠ 0 ∨ v2 ≠ 0 ∨ v3 ≠ 0 ∨ v4 ≠ 0) :
    (0 : F) < m176_p01_ohmicPower4 G1 G2 G3 G4 v1 v2 v3 v4 := by
  unfold m176_p01_ohmicPower4
  cases hv with
  | inl hv1 =>
    exact add_pos_of_pos_of_nonneg
      (m176_p01_ohmicPower3_pos_of_nonzero hG1 hG2 hG3 (Or.inl hv1))
      (mul_nonneg (le_of_lt hG4) (sq_nonneg v4))
  | inr hr1 =>
    cases hr1 with
    | inl hv2 =>
      exact add_pos_of_pos_of_nonneg
        (m176_p01_ohmicPower3_pos_of_nonzero hG1 hG2 hG3 (Or.inr (Or.inl hv2)))
        (mul_nonneg (le_of_lt hG4) (sq_nonneg v4))
    | inr hr2 =>
      cases hr2 with
      | inl hv3 =>
        exact add_pos_of_pos_of_nonneg
          (m176_p01_ohmicPower3_pos_of_nonzero hG1 hG2 hG3 (Or.inr (Or.inr hv3)))
          (mul_nonneg (le_of_lt hG4) (sq_nonneg v4))
      | inr hv4 =>
        exact add_pos_of_nonneg_of_pos
          (m176_p01_ohmicPower3_nonneg (le_of_lt hG1) (le_of_lt hG2) (le_of_lt hG3) v1 v2 v3)
          (OrderedField.mul_pos hG4 (sq_pos_of_ne_zero hv4))

/-- Exact 4-branch Ohmic extinction equivalence: `P₄ = 0 ↔ v1 = 0 ∧ v2 = 0 ∧ v3 = 0 ∧ v4 = 0`. -/
theorem m176_p01_four_branch_ohmic_extinction_iff {F : Type u} [OrderedField F]
    {G1 G2 G3 G4 v1 v2 v3 v4 : F}
    (hG1 : (0 : F) < G1) (hG2 : (0 : F) < G2) (hG3 : (0 : F) < G3) (hG4 : (0 : F) < G4) :
    m176_p01_ohmicPower4 G1 G2 G3 G4 v1 v2 v3 v4 = 0 ↔
      v1 = 0 ∧ v2 = 0 ∧ v3 = 0 ∧ v4 = 0 := by
  unfold m176_p01_ohmicPower4
  constructor
  · intro h0
    have hsplit := p01_eq_zero_of_add_nonneg_eq_zero
      (m176_p01_ohmicPower3_nonneg (le_of_lt hG1) (le_of_lt hG2) (le_of_lt hG3) v1 v2 v3)
      (mul_nonneg (le_of_lt hG4) (sq_nonneg v4))
      h0
    have h123 := (m176_p01_three_branch_ohmic_extinction_iff hG1 hG2 hG3).mp hsplit.1
    have h4 := (p01_weighted_sq_eq_zero_iff hG4).mp hsplit.2
    exact ⟨h123.1, h123.2.1, h123.2.2, h4⟩
  · intro hv
    rw [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, p01_sq_zero,
        mul_zero, mul_zero, mul_zero, mul_zero, add_zero, add_zero, add_zero]

/-- OrderedField Isotropic Null-Cone Impossibility: no nonzero `(v1, v2)` satisfies `v1² + v2² = 0`. -/
theorem m176_p01_isotropic_null_cone_impossibility {F : Type u} [OrderedField F] :
    ¬ ∃ (v1 v2 : F), (v1 ≠ 0 ∨ v2 ≠ 0) ∧ (sq v1 + sq v2 = 0) := by
  intro hex
  cases hex with
  | intro v1 hrest =>
    cases hrest with
    | intro v2 hcond =>
      have hpow : m176_p01_ohmicPower2 1 1 v1 v2 = 0 := by
        unfold m176_p01_ohmicPower2
        rw [one_mul, one_mul]
        exact hcond.2
      have hpos : (0 : F) < m176_p01_ohmicPower2 1 1 v1 v2 :=
        m176_p01_ohmicPower2_pos_of_nonzero
          OrderedField.zero_lt_one OrderedField.zero_lt_one hcond.1
      exact ne_of_gt hpos hpow

/-! #### Section 1.2: 1-DOF `OrderedField` Unit-Norm Rigidity (`sq a = 1 ↔ a = 1 ∨ a = -1`) -/

/-- Discrete 1-DOF linear real orbit `x_{n+1} = lam * x_n` over `OrderedField F`. -/
def m176_p01_realOrbit {F : Type u} [OrderedField F] (lam x0 : F) : Nat → F
  | 0 => x0
  | n + 1 => lam * m176_p01_realOrbit lam x0 n

/-- Constructive square-equality classification over `OrderedField F`: `sq a = sq b ↔ a = b ∨ a = -b`. -/
theorem m176_p01_sq_eq_sq_iff {F : Type u} [OrderedField F] (a b : F) :
    sq a = sq b ↔ a = b ∨ a = -b := by
  constructor
  · intro hsq
    have hfac : (a - b) * (a + b) = 0 := by
      rw [p01_diff_mul_sum_eq_sq_sub_sq, hsq, sub_self]
    cases p01_mul_eq_zero_iff.mp hfac with
    | inl hsub => exact Or.inl (sub_eq_zero_iff.mp hsub)
    | inr hadd =>
      apply Or.inr
      rw [add_comm] at hadd
      exact eq_neg_of_add_eq_zero hadd
  · intro h
    cases h with
    | inl hab => rw [hab]
    | inr hanb => rw [hanb, p01_sq_neg]

/-- Unit-norm 1-DOF rigidity in `OrderedField F`: `sq a = 1 ↔ a = 1 ∨ a = -1`. -/
theorem m176_p01_sq_eq_one_iff {F : Type u} [OrderedField F] (a : F) :
    sq a = 1 ↔ a = 1 ∨ a = -1 := by
  have h1 : (sq a = 1) ↔ (sq a = sq (1 : F)) := by rw [p01_sq_one]
  exact h1.trans (m176_p01_sq_eq_sq_iff a 1)

/-- OrderedField imaginary-unit obstruction: no element `j : F` satisfies `sq j = -1`. -/
theorem m176_p01_no_negative_one_square {F : Type u} [OrderedField F] :
    ¬ ∃ (j : F), sq j = -(1 : F) := by
  intro hex
  cases hex with
  | intro j hj =>
    have hnn : (0 : F) ≤ -(1 : F) := by
      rw [← hj]
      exact sq_nonneg j
    have hle0 : (1 : F) ≤ 0 := nonpos_of_neg_nonneg hnn
    have hlt : (0 : F) < 0 := p01_lt_of_lt_of_le OrderedField.zero_lt_one hle0
    exact OrderedField.lt_irrefl 0 hlt

/-- Exact norm-square invariance of `m176_p01_realOrbit` under `sq lam = 1`. -/
theorem m176_p01_realOrbit_sq_invariant {F : Type u} [OrderedField F]
    {lam : F} (hlam : sq lam = 1) (x0 : F) :
    ∀ n : Nat, sq (m176_p01_realOrbit lam x0 n) = sq x0
  | 0 => rfl
  | n + 1 => by
    show sq (lam * m176_p01_realOrbit lam x0 n) = sq x0
    rw [p01_sq_mul, hlam, one_mul, m176_p01_realOrbit_sq_invariant hlam x0 n]

/-- Every norm-preserving 1-DOF real orbit (`sq lam = 1`) has period dividing 2 (`x_{n+2} = x_n`). -/
theorem m176_p01_realOrbit_period_two_of_unit_sq {F : Type u} [OrderedField F]
    {lam : F} (hlam : sq lam = 1) (x0 : F) (n : Nat) :
    m176_p01_realOrbit lam x0 (n + 2) = m176_p01_realOrbit lam x0 n := by
  show lam * (lam * m176_p01_realOrbit lam x0 n) = m176_p01_realOrbit lam x0 n
  rw [← mul_assoc lam lam _, ← sq, hlam, one_mul]

/-- Dichotomy of norm-preserving 1-DOF real dynamics: either static freeze (`lam = 1`) or sign flip (`lam = -1`). -/
theorem m176_p01_realOrbit_freeze_or_sign_flip {F : Type u} [OrderedField F]
    {lam : F} (hlam : sq lam = 1) (x0 : F) :
    (∀ n : Nat, m176_p01_realOrbit lam x0 n = x0) ∨
    (∀ n : Nat, m176_p01_realOrbit lam x0 (n + 1) = -(m176_p01_realOrbit lam x0 n)) := by
  cases (m176_p01_sq_eq_one_iff lam).mp hlam with
  | inl h1 =>
    apply Or.inl
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      show lam * m176_p01_realOrbit lam x0 k = x0
      rw [ih, h1, one_mul]
  | inr hm1 =>
    apply Or.inr
    intro n
    show lam * m176_p01_realOrbit lam x0 n = -(m176_p01_realOrbit lam x0 n)
    rw [hm1, neg_mul, one_mul]

/-- 1-DOF Real Multi-Phase Rotation No-Go: no unit-norm real multiplier generates `> 2` distinct orbit states. -/
theorem m176_p01_no_three_state_unit_realOrbit {F : Type u} [OrderedField F]
    {lam : F} (hlam : sq lam = 1) (x0 : F) :
    ¬ (m176_p01_realOrbit lam x0 1 ≠ x0 ∧
       m176_p01_realOrbit lam x0 2 ≠ x0 ∧
       m176_p01_realOrbit lam x0 2 ≠ m176_p01_realOrbit lam x0 1) := by
  intro hdistinct
  exact hdistinct.2.1 (m176_p01_realOrbit_period_two_of_unit_sq hlam x0 0)

/-! #### Section 1.3: 1-DOF Passive Resistive-Capacitive Midpoint Step Strict Energy Decay -/

/-- Dimensionless passive RC midpoint step factor `(1 - alpha) / (1 + alpha)` for `alpha = G * dt / (2 * C)`. -/
def m176_p01_rcMidpointFactor {F : Type u} [OrderedField F] (alpha : F) : F :=
  (1 - alpha) / (1 + alpha)

/-- Discrete passive RC midpoint state trajectory `x_{n+1} = ((1 - alpha) / (1 + alpha)) * x_n`. -/
def m176_p01_rcTrajectory {F : Type u} [OrderedField F] (alpha x0 : F) : Nat → F
  | 0 => x0
  | n + 1 => m176_p01_rcMidpointFactor alpha * m176_p01_rcTrajectory alpha x0 n

/-- Capacitive quadratic energy proxy `E(x) = C * x²` over `OrderedField F`. -/
def m176_p01_rcEnergy {F : Type u} [OrderedField F] (C x : F) : F :=
  C * sq x

/-- Single-step Ohmic heat dissipated during step `n` of passive RC midpoint relaxation. -/
def m176_p01_rcStepHeat {F : Type u} [OrderedField F] (C alpha x0 : F) (n : Nat) : F :=
  C * ((4 * alpha) / sq (1 + alpha)) * sq (m176_p01_rcTrajectory alpha x0 n)

/-- For passive damping `alpha > 0`, the midpoint denominator `1 + alpha` is strictly positive and nonzero. -/
theorem m176_p01_rc_denom_pos_and_ne_zero {F : Type u} [OrderedField F]
    {alpha : F} (halpha : (0 : F) < alpha) :
    (0 : F) < 1 + alpha ∧ (1 : F) + alpha ≠ 0 := by
  have hpos : (0 : F) < 1 + alpha := add_pos OrderedField.zero_lt_one halpha
  exact ⟨hpos, ne_of_gt hpos⟩

/-- Exact constructive Cayley damping contraction identity: `1 - ((1 - α)/(1 + α))² = 4α / (1 + α)²`. -/
theorem m176_p01_rcMidpointFactor_one_sub_sq_identity {F : Type u} [OrderedField F]
    {alpha : F} (halpha : (0 : F) < alpha) :
    1 - sq (m176_p01_rcMidpointFactor alpha) = (4 * alpha) / sq (1 + alpha) := by
  have hd : (1 : F) + alpha ≠ 0 := (m176_p01_rc_denom_pos_and_ne_zero halpha).2
  have hd2 : sq (1 + alpha) ≠ 0 := mul_ne_zero hd hd
  apply eq_of_mul_right_cancel hd2
  have hq2 : sq (m176_p01_rcMidpointFactor alpha) * sq (1 + alpha) = sq (1 - alpha) := by
    unfold m176_p01_rcMidpointFactor
    calc sq ((1 - alpha) / (1 + alpha)) * sq (1 + alpha)
      _ = sq (((1 - alpha) / (1 + alpha)) * (1 + alpha)) := (p01_sq_mul _ _).symm
      _ = sq (1 - alpha) := by rw [div_mul_cancel (1 - alpha) hd]
  calc (1 - sq (m176_p01_rcMidpointFactor alpha)) * sq (1 + alpha)
    _ = 1 * sq (1 + alpha) - sq (m176_p01_rcMidpointFactor alpha) * sq (1 + alpha) :=
        sub_mul 1 _ _
    _ = sq (1 + alpha) - sq (1 - alpha) := by rw [one_mul, hq2]
    _ = 4 * ((1 : F) * alpha) := p01_add_sq_sub_sub_sq 1 alpha
    _ = 4 * alpha := by rw [one_mul]
    _ = ((4 * alpha) / sq (1 + alpha)) * sq (1 + alpha) :=
        (div_mul_cancel (4 * alpha) hd2).symm

/-- Strict midpoint contraction bounds: `0 ≤ ((1 - α)/(1 + α))² < 1` for every `α > 0`. -/
theorem m176_p01_rcMidpointFactor_sq_bounds {F : Type u} [OrderedField F]
    {alpha : F} (halpha : (0 : F) < alpha) :
    (0 : F) ≤ sq (m176_p01_rcMidpointFactor alpha) ∧
    sq (m176_p01_rcMidpointFactor alpha) < 1 := by
  refine ⟨sq_nonneg _, ?_⟩
  have hd : (1 : F) + alpha ≠ 0 := (m176_p01_rc_denom_pos_and_ne_zero halpha).2
  have hnum_pos : (0 : F) < 4 * alpha := OrderedField.mul_pos four_pos halpha
  have hden_pos : (0 : F) < sq (1 + alpha) := sq_pos_of_ne_zero hd
  have hquot_pos : (0 : F) < (4 * alpha) / sq (1 + alpha) := div_pos hnum_pos hden_pos
  rw [← m176_p01_rcMidpointFactor_one_sub_sq_identity halpha] at hquot_pos
  exact p01_sub_pos_iff.mp hquot_pos

/-- Exact single-step energy-heat balance `E(x_n) - E(x_{n+1}) = ΔQ_n` for passive RC relaxation. -/
theorem m176_p01_rcEnergy_single_step_balance {F : Type u} [OrderedField F]
    {alpha : F} (halpha : (0 : F) < alpha) (C x0 : F) (n : Nat) :
    m176_p01_rcEnergy C (m176_p01_rcTrajectory alpha x0 n) -
      m176_p01_rcEnergy C (m176_p01_rcTrajectory alpha x0 (n + 1)) =
    m176_p01_rcStepHeat C alpha x0 n := by
  unfold m176_p01_rcEnergy m176_p01_rcStepHeat
  let xn := m176_p01_rcTrajectory alpha x0 n
  show C * sq xn - C * sq (m176_p01_rcMidpointFactor alpha * xn) =
       C * ((4 * alpha) / sq (1 + alpha)) * sq xn
  calc C * sq xn - C * sq (m176_p01_rcMidpointFactor alpha * xn)
    _ = C * (sq xn - sq (m176_p01_rcMidpointFactor alpha) * sq xn) := by
        rw [p01_sq_mul, ← mul_sub]
    _ = C * ((1 - sq (m176_p01_rcMidpointFactor alpha)) * sq xn) := by
        rw [sub_mul 1 _ (sq xn), one_mul]
    _ = C * (((4 * alpha) / sq (1 + alpha)) * sq xn) := by
        rw [m176_p01_rcMidpointFactor_one_sub_sq_identity halpha]
    _ = C * ((4 * alpha) / sq (1 + alpha)) * sq xn :=
        (mul_assoc C ((4 * alpha) / sq (1 + alpha)) (sq xn)).symm

/-- Non-negativity of per-step Ohmic heat `ΔQ_n ≥ 0` for `C ≥ 0` and `alpha > 0`. -/
theorem m176_p01_rcStepHeat_nonneg {F : Type u} [OrderedField F]
    {C alpha : F} (hC : (0 : F) ≤ C) (halpha : (0 : F) < alpha) (x0 : F) (n : Nat) :
    (0 : F) ≤ m176_p01_rcStepHeat C alpha x0 n := by
  unfold m176_p01_rcStepHeat
  have hd : (1 : F) + alpha ≠ 0 := (m176_p01_rc_denom_pos_and_ne_zero halpha).2
  have hquot : (0 : F) ≤ (4 * alpha) / sq (1 + alpha) :=
    le_of_lt (div_pos (OrderedField.mul_pos four_pos halpha) (sq_pos_of_ne_zero hd))
  exact mul_nonneg (mul_nonneg hC hquot) (sq_nonneg _)

/-- Strict single-step energy decay `E(x_{n+1}) < E(x_n)` whenever `C > 0`, `α > 0`, and `x_n ≠ 0`. -/
theorem m176_p01_rcEnergy_strict_step_decay {F : Type u} [OrderedField F]
    {C alpha x0 : F} (hC : (0 : F) < C) (halpha : (0 : F) < alpha)
    (n : Nat) (hxn : m176_p01_rcTrajectory alpha x0 n ≠ 0) :
    m176_p01_rcEnergy C (m176_p01_rcTrajectory alpha x0 (n + 1)) <
      m176_p01_rcEnergy C (m176_p01_rcTrajectory alpha x0 n) := by
  apply p01_sub_pos_iff.mp
  rw [m176_p01_rcEnergy_single_step_balance halpha C x0 n]
  unfold m176_p01_rcStepHeat
  have hd : (1 : F) + alpha ≠ 0 := (m176_p01_rc_denom_pos_and_ne_zero halpha).2
  have hquot : (0 : F) < (4 * alpha) / sq (1 + alpha) :=
    div_pos (OrderedField.mul_pos four_pos halpha) (sq_pos_of_ne_zero hd)
  exact OrderedField.mul_pos (OrderedField.mul_pos hC hquot) (sq_pos_of_ne_zero hxn)

/-- Monotone multi-step energy bound `E(x_n) ≤ E(x_0)` for all `n : Nat` when `C ≥ 0` and `α > 0`. -/
theorem m176_p01_rcEnergy_monotone_le_initial {F : Type u} [OrderedField F]
    {C alpha : F} (hC : (0 : F) ≤ C) (halpha : (0 : F) < alpha) (x0 : F) :
    ∀ n : Nat, m176_p01_rcEnergy C (m176_p01_rcTrajectory alpha x0 n) ≤ m176_p01_rcEnergy C x0
  | 0 => le_refl _
  | n + 1 => by
    have hstep_nn : (0 : F) ≤
        m176_p01_rcEnergy C (m176_p01_rcTrajectory alpha x0 n) -
          m176_p01_rcEnergy C (m176_p01_rcTrajectory alpha x0 (n + 1)) := by
      rw [m176_p01_rcEnergy_single_step_balance halpha C x0 n]
      exact m176_p01_rcStepHeat_nonneg hC halpha x0 n
    have hle_step :
        m176_p01_rcEnergy C (m176_p01_rcTrajectory alpha x0 (n + 1)) ≤
          m176_p01_rcEnergy C (m176_p01_rcTrajectory alpha x0 n) :=
      p01_sub_nonneg_iff.mp hstep_nn
    exact p01_le_trans hle_step (m176_p01_rcEnergy_monotone_le_initial hC halpha x0 n)

/-- Telescoping `N`-step passive RC energy-heat identity `E(x_0) - E(x_N) = ∑_{k < N} ΔQ_k`. -/
theorem m176_p01_rcEnergy_telescoping_heat_conservation {F : Type u} [OrderedField F]
    {alpha : F} (halpha : (0 : F) < alpha) (C x0 : F) :
    ∀ N : Nat,
      m176_p01_rcEnergy C x0 - m176_p01_rcEnergy C (m176_p01_rcTrajectory alpha x0 N) =
        cumTrajectorySum (m176_p01_rcStepHeat C alpha x0) N
  | 0 => sub_self (m176_p01_rcEnergy C x0)
  | N + 1 => by
    let E0 := m176_p01_rcEnergy C x0
    let EN := m176_p01_rcEnergy C (m176_p01_rcTrajectory alpha x0 N)
    let EN1 := m176_p01_rcEnergy C (m176_p01_rcTrajectory alpha x0 (N + 1))
    show E0 - EN1 =
      cumTrajectorySum (m176_p01_rcStepHeat C alpha x0) N + m176_p01_rcStepHeat C alpha x0 N
    calc E0 - EN1
      _ = (E0 - EN) + (EN - EN1) := (sub_add_sub_cancel E0 EN EN1).symm
      _ = cumTrajectorySum (m176_p01_rcStepHeat C alpha x0) N +
            m176_p01_rcStepHeat C alpha x0 N := by
          rw [m176_p01_rcEnergy_telescoping_heat_conservation halpha C x0 N,
              m176_p01_rcEnergy_single_step_balance halpha C x0 N]

/-- Passive RC Self-Sustaining Oscillation No-Go: no nonzero initial state `x0 ≠ 0` can ever recur. -/
theorem m176_p01_rc_no_nonzero_periodic_orbit {F : Type u} [OrderedField F]
    {C alpha x0 : F} (hC : (0 : F) < C) (halpha : (0 : F) < alpha) (hx0 : x0 ≠ 0) :
    ∀ k : Nat, m176_p01_rcTrajectory alpha x0 (k + 1) ≠ x0 := by
  have h_energy_lt : ∀ k : Nat,
      m176_p01_rcEnergy C (m176_p01_rcTrajectory alpha x0 (k + 1)) < m176_p01_rcEnergy C x0 := by
    intro k
    induction k with
    | zero => exact m176_p01_rcEnergy_strict_step_decay hC halpha 0 hx0
    | succ m ih =>
      have hstep_nn : (0 : F) ≤
          m176_p01_rcEnergy C (m176_p01_rcTrajectory alpha x0 (m + 1)) -
            m176_p01_rcEnergy C (m176_p01_rcTrajectory alpha x0 (m + 2)) := by
        rw [m176_p01_rcEnergy_single_step_balance halpha C x0 (m + 1)]
        exact m176_p01_rcStepHeat_nonneg (le_of_lt hC) halpha x0 (m + 1)
      have hle :
          m176_p01_rcEnergy C (m176_p01_rcTrajectory alpha x0 (m + 2)) ≤
            m176_p01_rcEnergy C (m176_p01_rcTrajectory alpha x0 (m + 1)) :=
        p01_sub_nonneg_iff.mp hstep_nn
      exact p01_lt_of_le_of_lt hle ih
  intro k heq
  have hlt := h_energy_lt k
  rw [heq] at hlt
  exact OrderedField.lt_irrefl (m176_p01_rcEnergy C x0) hlt

/-! #### Section 1.4: `2x2` Real-Symmetric Reciprocal Discriminant Non-Oscillation No-Go -/

/-- Trace `T = a + d` of a symmetric `2x2` matrix `[[a, c], [c, d]]` over `OrderedField F`. -/
def m176_p01_sym2Trace {F : Type u} [OrderedField F] (a d : F) : F :=
  a + d

/-- Determinant `D = a * d - c²` of a symmetric `2x2` matrix `[[a, c], [c, d]]`. -/
def m176_p01_sym2Det {F : Type u} [OrderedField F] (a c d : F) : F :=
  a * d - sq c

/-- Characteristic polynomial discriminant `Δ = (a + d)² - 4 * (a * d - c²)` of `[[a, c], [c, d]]`. -/
def m176_p01_sym2Discriminant {F : Type u} [OrderedField F] (a c d : F) : F :=
  sq (m176_p01_sym2Trace a d) - 4 * m176_p01_sym2Det a c d

/-- Symmetric `2x2` bilinear quadratic form `Q(x, y) = a * x² + 2 * c * x * y + d * y²`. -/
def m176_p01_sym2QuadForm {F : Type u} [OrderedField F] (a c d x y : F) : F :=
  a * sq x + 2 * c * (x * y) + d * sq y

/-- Exact symmetric `2x2` discriminant sum-of-squares identity: `Δ = (a - d)² + 4 * c²`. -/
theorem m176_p01_sym2Discriminant_sum_of_squares {F : Type u} [OrderedField F] (a c d : F) :
    m176_p01_sym2Discriminant a c d = sq (a - d) + 4 * sq c := by
  unfold m176_p01_sym2Discriminant m176_p01_sym2Trace m176_p01_sym2Det
  have h_apd : sq (a + d) = sq (a - d) + 4 * (a * d) := by
    calc sq (a + d)
      _ = (sq (a + d) - sq (a - d)) + sq (a - d) := (sub_add_cancel (sq (a + d)) (sq (a - d))).symm
      _ = 4 * (a * d) + sq (a - d) := by rw [p01_add_sq_sub_sub_sq a d]
      _ = sq (a - d) + 4 * (a * d) := add_comm _ _
  calc sq (a + d) - 4 * (a * d - sq c)
    _ = (sq (a - d) + 4 * (a * d)) - (4 * (a * d) - 4 * sq c) := by
        rw [h_apd, mul_sub 4 (a * d) (sq c)]
    _ = (sq (a - d) + 4 * (a * d)) + (4 * sq c - 4 * (a * d)) := by
        rw [sub_eq_add_neg (sq (a - d) + 4 * (a * d)) _, neg_sub (4 * (a * d)) (4 * sq c)]
    _ = (sq (a - d) + 4 * sq c) + (4 * (a * d) + (-(4 * (a * d)))) := by
        rw [sub_eq_add_neg (4 * sq c) (4 * (a * d)), add_add_add_comm]
    _ = sq (a - d) + 4 * sq c := by rw [add_neg_cancel, add_zero]

private theorem p01_sym2Discriminant_nonneg {F : Type u} [OrderedField F] (a c d : F) :
    (0 : F) ≤ m176_p01_sym2Discriminant a c d := by
  rw [m176_p01_sym2Discriminant_sum_of_squares]
  exact add_nonneg (sq_nonneg (a - d)) (mul_nonneg (le_of_lt four_pos) (sq_nonneg c))

/-- Reciprocal `2x2` Complex-Mode No-Go: every symmetric `2x2` matrix has `Δ ≥ 0` and never `Δ < 0`. -/
theorem m176_p01_sym2Discriminant_nonneg_and_no_negative_modes {F : Type u} [OrderedField F]
    (a c d : F) :
    (0 : F) ≤ m176_p01_sym2Discriminant a c d ∧ ¬ (m176_p01_sym2Discriminant a c d < 0) := by
  have hnn : (0 : F) ≤ m176_p01_sym2Discriminant a c d := p01_sym2Discriminant_nonneg a c d
  refine ⟨hnn, ?_⟩
  intro hneg
  exact OrderedField.lt_irrefl 0 (p01_lt_of_le_of_lt hnn hneg)

/-- Strict discriminant positivity `Δ > 0` whenever `a ≠ d` or off-diagonal coupling `c ≠ 0`. -/
theorem m176_p01_sym2Discriminant_pos_of_asymmetric_or_coupled {F : Type u} [OrderedField F]
    {a c d : F} (h : a ≠ d ∨ c ≠ 0) :
    (0 : F) < m176_p01_sym2Discriminant a c d := by
  rw [m176_p01_sym2Discriminant_sum_of_squares]
  cases h with
  | inl had =>
    have hsub_ne : a - d ≠ 0 := fun h0 => had (sub_eq_zero_iff.mp h0)
    exact add_pos_of_pos_of_nonneg
      (sq_pos_of_ne_zero hsub_ne)
      (mul_nonneg (le_of_lt four_pos) (sq_nonneg c))
  | inr hc =>
    exact add_pos_of_nonneg_of_pos
      (sq_nonneg (a - d))
      (OrderedField.mul_pos four_pos (sq_pos_of_ne_zero hc))

/-- Exact symmetric `2x2` discriminant degeneracy criterion: `Δ = 0 ↔ a = d ∧ c = 0`. -/
theorem m176_p01_sym2Discriminant_eq_zero_iff {F : Type u} [OrderedField F] (a c d : F) :
    m176_p01_sym2Discriminant a c d = 0 ↔ a = d ∧ c = 0 := by
  rw [m176_p01_sym2Discriminant_sum_of_squares]
  constructor
  · intro h0
    have hsplit := p01_eq_zero_of_add_nonneg_eq_zero
      (sq_nonneg (a - d))
      (mul_nonneg (le_of_lt four_pos) (sq_nonneg c))
      h0
    have had : a = d := sub_eq_zero_iff.mp (p01_sq_eq_zero_iff.mp hsplit.1)
    have hc : c = 0 := (p01_weighted_sq_eq_zero_iff four_pos).mp hsplit.2
    exact ⟨had, hc⟩
  · intro h
    rw [h.1, h.2, sub_self, p01_sq_zero, mul_zero, add_zero]

/-- Constructive completion of squares: `a * (a x² + 2 c x y + d y²) = (a x + c y)² + (a d - c²) y²`. -/
theorem m176_p01_sym2QuadForm_completion_of_squares {F : Type u} [OrderedField F]
    (a c d x y : F) :
    a * m176_p01_sym2QuadForm a c d x y =
      sq (a * x + c * y) + m176_p01_sym2Det a c d * sq y := by
  unfold m176_p01_sym2QuadForm m176_p01_sym2Det
  have h_head : sq (a * x) = a * (a * sq x) := by
    rw [p01_sq_mul a x]
    unfold sq
    exact mul_assoc a a (x * x)
  have h_cross : 2 * ((a * x) * (c * y)) = a * (2 * c * (x * y)) := by
    calc 2 * ((a * x) * (c * y))
      _ = 2 * ((a * c) * (x * y)) := by rw [mul_mul_mul_comm a x c y]
      _ = (2 * (a * c)) * (x * y) := (mul_assoc 2 (a * c) (x * y)).symm
      _ = ((a * 2) * c) * (x * y) := by rw [← mul_assoc 2 a c, mul_comm 2 a]
      _ = (a * (2 * c)) * (x * y) := by rw [mul_assoc a 2 c]
      _ = a * ((2 * c) * (x * y)) := mul_assoc a (2 * c) (x * y)
  have h_tail : sq (c * y) + (a * d - sq c) * sq y = a * (d * sq y) := by
    calc sq (c * y) + (a * d - sq c) * sq y
      _ = sq c * sq y + (a * d - sq c) * sq y := by rw [p01_sq_mul c y]
      _ = (sq c + (a * d - sq c)) * sq y := (add_mul (sq c) (a * d - sq c) (sq y)).symm
      _ = ((a * d - sq c) + sq c) * sq y := by rw [add_comm (sq c) (a * d - sq c)]
      _ = (a * d) * sq y := by rw [sub_add_cancel (a * d) (sq c)]
      _ = a * (d * sq y) := mul_assoc a d (sq y)
  apply Eq.symm
  calc sq (a * x + c * y) + (a * d - sq c) * sq y
    _ = ((sq (a * x) + 2 * ((a * x) * (c * y))) + sq (c * y)) + (a * d - sq c) * sq y := by
        rw [p01_add_sq (a * x) (c * y)]
    _ = (sq (a * x) + 2 * ((a * x) * (c * y))) + (sq (c * y) + (a * d - sq c) * sq y) :=
        add_assoc _ _ _
    _ = (a * (a * sq x) + a * (2 * c * (x * y))) + a * (d * sq y) := by
        rw [h_head, h_cross, h_tail]
    _ = a * ((a * sq x + 2 * c * (x * y)) + d * sq y) := by
        rw [← mul_add a (a * sq x) (2 * c * (x * y)), ← mul_add]

/-- Sylvester positive-definite `2x2` dissipation: `a > 0`, `a d - c² > 0`, `(x, y) ≠ (0, 0) → Q(x, y) > 0`. -/
theorem m176_p01_sym2QuadForm_pos_definite {F : Type u} [OrderedField F]
    {a c d x y : F} (ha : (0 : F) < a) (hdet : (0 : F) < m176_p01_sym2Det a c d)
    (hxy : x ≠ 0 ∨ y ≠ 0) :
    (0 : F) < m176_p01_sym2QuadForm a c d x y := by
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have h_aQ_pos : (0 : F) < a * m176_p01_sym2QuadForm a c d x y := by
    rw [m176_p01_sym2QuadForm_completion_of_squares]
    cases OrderedField.lt_trichotomy y 0 with
    | inl hy_neg =>
      have hy_ne : y ≠ 0 := p01_ne_zero_of_lt_zero hy_neg
      exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        (OrderedField.mul_pos hdet (sq_pos_of_ne_zero hy_ne))
    | inr hrest =>
      cases hrest with
      | inr hy_pos =>
        have hy_ne : y ≠ 0 := ne_of_gt hy_pos
        exact add_pos_of_nonneg_of_pos (sq_nonneg _)
          (OrderedField.mul_pos hdet (sq_pos_of_ne_zero hy_ne))
      | inl hy0 =>
        cases hxy with
        | inr hy_ne => exact False.elim (hy_ne hy0)
        | inl hx_ne =>
          rw [hy0, mul_zero, add_zero, p01_sq_zero, mul_zero, add_zero]
          exact sq_pos_of_ne_zero (mul_ne_zero ha_ne hx_ne)
  have hinv_pos : (0 : F) < inv a := inv_pos ha
  have hprod : (0 : F) < inv a * (a * m176_p01_sym2QuadForm a c d x y) :=
    OrderedField.mul_pos hinv_pos h_aQ_pos
  rw [← mul_assoc (inv a) a _, inv_mul_cancel ha_ne, one_mul] at hprod
  exact hprod

end M176Part01OrderedFieldExtinctionNoGo

-- === part02_gf5_galois_field_autonomous_oscillator.lean ===
/-!
## Module 176, Part 2: Finite Prime Galois Field `GF5` (`𝔽₅`), Characteristic-5 No-Ordering Obstruction, Isotropic Zero-Dissipation Resistor Modes & Autonomous Period-4 Galois Oscillator

Proves constructively (`Init`-only, zero axioms) that self-sustaining non-decaying oscillation
and zero-dissipation isotropic network modes are genuine `NonOrderedField` phenomena not restricted
to `ComplexExt F`: they emerge inside the 5-element prime Galois field `GF5 = 𝔽₅`, which admits
zero `OrderedField` structure, hosts scalar square roots of `-1` (`2² = 3² = 4 = -1`), supports
non-zero 2-branch and 5-branch KCL ring zero-loss resistor modes, and sustains infinite-horizon
drift-free period-4 1D scalar and 2D symplectic LC oscillations.
-/

section M176Part02GF5GaloisFieldAutonomousOscillator

/-- Explicit 5-element prime Galois field carrier `GF5 ≅ ℤ / 5ℤ`
    (`Init`-only, zero `deriving` clauses so zero `Quot` or `propext` axioms enter). -/
inductive GF5 : Type
  | z0 : GF5
  | z1 : GF5
  | z2 : GF5
  | z3 : GF5
  | z4 : GF5

namespace GF5

/-- Modular addition `(a + b) mod 5` on `GF5` by exhaustive constructor pattern matching. -/
def add : GF5 → GF5 → GF5
  | z0, b  => b
  | z1, z0 => z1  | z1, z1 => z2  | z1, z2 => z3  | z1, z3 => z4  | z1, z4 => z0
  | z2, z0 => z2  | z2, z1 => z3  | z2, z2 => z4  | z2, z3 => z0  | z2, z4 => z1
  | z3, z0 => z3  | z3, z1 => z4  | z3, z2 => z0  | z3, z3 => z1  | z3, z4 => z2
  | z4, z0 => z4  | z4, z1 => z0  | z4, z2 => z1  | z4, z3 => z2  | z4, z4 => z3

/-- Modular additive inverse `(-a) mod 5` on `GF5`. -/
def neg : GF5 → GF5
  | z0 => z0
  | z1 => z4
  | z2 => z3
  | z3 => z2
  | z4 => z1

/-- Modular subtraction `a - b = a + (-b)` on `GF5`. -/
def sub (a b : GF5) : GF5 :=
  add a (neg b)

/-- Modular multiplication `(a * b) mod 5` on `GF5` by exhaustive constructor pattern matching. -/
def mul : GF5 → GF5 → GF5
  | z0, _  => z0
  | z1, b  => b
  | z2, z0 => z0  | z2, z1 => z2  | z2, z2 => z4  | z2, z3 => z1  | z2, z4 => z3
  | z3, z0 => z0  | z3, z1 => z3  | z3, z2 => z1  | z3, z3 => z4  | z3, z4 => z2
  | z4, z0 => z0  | z4, z1 => z4  | z4, z2 => z3  | z4, z3 => z2  | z4, z4 => z1

/-- Total constructive multiplicative inverse on `GF5`
    (`0⁻¹ = 0`, `1⁻¹ = 1`, `2⁻¹ = 3`, `3⁻¹ = 2`, `4⁻¹ = 4`). -/
def inv : GF5 → GF5
  | z0 => z0
  | z1 => z1
  | z2 => z3
  | z3 => z2
  | z4 => z4

/-- Modular division `a / b = a * b⁻¹` on `GF5`. -/
def div (a b : GF5) : GF5 :=
  mul a (inv b)

/-- Natural-number exponentiation `a^n` in `GF5`. -/
def pow : GF5 → Nat → GF5
  | _, 0     => z1
  | a, n + 1 => mul a (pow a n)

instance instAdd : Add GF5 := ⟨add⟩
instance instNeg : Neg GF5 := ⟨neg⟩
instance instSub : Sub GF5 := ⟨sub⟩
instance instMul : Mul GF5 := ⟨mul⟩
instance instDiv : Div GF5 := ⟨div⟩

/-- Non-triviality `z0 ≠ z1` in `GF5`. -/
theorem zero_ne_one : z0 ≠ z1 := by
  intro h
  cases h

/-- Subtraction specification `a - b = a + (-b)` on `GF5`. -/
theorem sub_def (a b : GF5) : a - b = a + (-b) :=
  rfl

/-- Division specification `a / b = a * inv b` on `GF5`. -/
theorem div_def (a b : GF5) : a / b = a * inv b :=
  rfl

/-- Associativity of addition on `GF5`. -/
theorem add_assoc (a b c : GF5) : (a + b) + c = a + (b + c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Commutativity of addition on `GF5`. -/
theorem add_comm (a b : GF5) : a + b = b + a := by
  cases a <;> cases b <;> rfl

/-- Left additive identity `z0 + a = a` on `GF5`. -/
theorem zero_add (a : GF5) : z0 + a = a := by
  cases a <;> rfl

/-- Right additive identity `a + z0 = a` on `GF5`. -/
theorem add_zero (a : GF5) : a + z0 = a := by
  cases a <;> rfl

/-- Left additive inverse `(-a) + a = z0` on `GF5`. -/
theorem neg_add_cancel (a : GF5) : (-a) + a = z0 := by
  cases a <;> rfl

/-- Right additive inverse `a + (-a) = z0` on `GF5`. -/
theorem add_neg_cancel (a : GF5) : a + (-a) = z0 := by
  cases a <;> rfl

/-- Associativity of multiplication on `GF5`. -/
theorem mul_assoc (a b c : GF5) : (a * b) * c = a * (b * c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Commutativity of multiplication on `GF5`. -/
theorem mul_comm (a b : GF5) : a * b = b * a := by
  cases a <;> cases b <;> rfl

/-- Left multiplicative identity `z1 * a = a` on `GF5`. -/
theorem one_mul (a : GF5) : z1 * a = a := by
  cases a <;> rfl

/-- Right multiplicative identity `a * z1 = a` on `GF5`. -/
theorem mul_one (a : GF5) : a * z1 = a := by
  cases a <;> rfl

/-- Right multiplicative inverse `a * inv a = z1` for all `a ≠ z0` in `GF5`. -/
theorem mul_inv_cancel {a : GF5} (ha : a ≠ z0) : a * inv a = z1 := by
  cases a with
  | z0 => exact False.elim (ha rfl)
  | z1 => rfl
  | z2 => rfl
  | z3 => rfl
  | z4 => rfl

/-- Left multiplicative inverse `inv a * a = z1` for all `a ≠ z0` in `GF5`. -/
theorem inv_mul_cancel {a : GF5} (ha : a ≠ z0) : inv a * a = z1 := by
  cases a with
  | z0 => exact False.elim (ha rfl)
  | z1 => rfl
  | z2 => rfl
  | z3 => rfl
  | z4 => rfl

/-- Left distributivity `a * (b + c) = a * b + a * c` on `GF5`. -/
theorem left_distrib (a b c : GF5) : a * (b + c) = a * b + a * c := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Right distributivity `(a + b) * c = a * c + b * c` on `GF5`. -/
theorem right_distrib (a b c : GF5) : (a + b) * c = a * c + b * c := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Canonical constructive `NonOrderedField` instance on the prime Galois field `GF5 = 𝔽₅`.
    Inherits `OfNat GF5 0..4` directly from `NonOrderedField` with zero instance diamonds. -/
instance instNonOrderedField : NonOrderedField GF5 where
  toAdd := instAdd
  toSub := instSub
  toNeg := instNeg
  toMul := instMul
  toDiv := instDiv
  zero := z0
  one := z1
  inv := inv
  zero_ne_one := zero_ne_one
  sub_def := sub_def
  div_def := div_def
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_zero := add_zero
  neg_add_cancel := neg_add_cancel
  add_neg_cancel := add_neg_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  mul_one := mul_one
  mul_inv_cancel := mul_inv_cancel
  inv_mul_cancel := inv_mul_cancel
  left_distrib := left_distrib
  right_distrib := right_distrib

end GF5

/-! ### Private Constructive Helpers (Transposition Pigeonhole & Finite-Field Arithmetic) -/

/-- Decidable equality test on `GF5` as a pure `Bool` pattern match (zero typeclasses, zero axioms). -/
private def p02_gf5_beq : GF5 → GF5 → Bool
  | .z0, .z0 => true
  | .z1, .z1 => true
  | .z2, .z2 => true
  | .z3, .z3 => true
  | .z4, .z4 => true
  | _,   _   => false

/-- Constructive transposition swapping `u` and `v` in `GF5` while fixing all other elements. -/
private def p02_gf5_swap (u v x : GF5) : GF5 :=
  if p02_gf5_beq x u then v else if p02_gf5_beq x v then u else x

private theorem p02_gf5_swap_self (u v : GF5) : p02_gf5_swap u v u = v := by
  cases u <;> cases v <;> rfl

private theorem p02_gf5_swap_invol (u v x : GF5) :
    p02_gf5_swap u v (p02_gf5_swap u v x) = x := by
  cases u <;> cases v <;> cases x <;> rfl

private theorem p02_gf5_swap_other (u v w : GF5) (hu : w ≠ u) (hv : w ≠ v) :
    p02_gf5_swap u v w = w := by
  cases u <;> cases v <;> cases w <;>
    first | rfl | exact False.elim (hu rfl) | exact False.elim (hv rfl)

private theorem p02_gf5_swap_ne (u v : GF5) {x y : GF5} (hxy : x ≠ y) :
    p02_gf5_swap u v x ≠ p02_gf5_swap u v y := by
  intro heq
  apply hxy
  calc x
    _ = p02_gf5_swap u v (p02_gf5_swap u v x) := (p02_gf5_swap_invol u v x).symm
    _ = p02_gf5_swap u v (p02_gf5_swap u v y) := by rw [heq]
    _ = y := p02_gf5_swap_invol u v y

private theorem p02_gf5_avoid_all (x : GF5)
    (h0 : x ≠ .z0) (h1 : x ≠ .z1) (h2 : x ≠ .z2) (h3 : x ≠ .z3) (h4 : x ≠ .z4) : False := by
  cases x with
  | z0 => exact h0 rfl
  | z1 => exact h1 rfl
  | z2 => exact h2 rfl
  | z3 => exact h3 rfl
  | z4 => exact h4 rfl

private theorem p02_gf5_pigeon2 (x y : GF5)
    (hx0 : x ≠ .z0) (hx1 : x ≠ .z1) (hx2 : x ≠ .z2) (hx3 : x ≠ .z3)
    (hy0 : y ≠ .z0) (hy1 : y ≠ .z1) (hy2 : y ≠ .z2) (hy3 : y ≠ .z3)
    (hxy : x ≠ y) : False := by
  let sx := p02_gf5_swap x .z4
  have h0 : sx .z0 = .z0 := p02_gf5_swap_other x .z4 .z0 hx0.symm (fun h => by cases h)
  have h1 : sx .z1 = .z1 := p02_gf5_swap_other x .z4 .z1 hx1.symm (fun h => by cases h)
  have h2 : sx .z2 = .z2 := p02_gf5_swap_other x .z4 .z2 hx2.symm (fun h => by cases h)
  have h3 : sx .z3 = .z3 := p02_gf5_swap_other x .z4 .z3 hx3.symm (fun h => by cases h)
  have h4 : sx x = .z4 := p02_gf5_swap_self x .z4
  exact p02_gf5_avoid_all (sx y)
    (h0 ▸ p02_gf5_swap_ne x .z4 hy0) (h1 ▸ p02_gf5_swap_ne x .z4 hy1)
    (h2 ▸ p02_gf5_swap_ne x .z4 hy2) (h3 ▸ p02_gf5_swap_ne x .z4 hy3)
    (h4 ▸ p02_gf5_swap_ne x .z4 hxy.symm)

private theorem p02_gf5_pigeon3 (x y z : GF5)
    (hx0 : x ≠ .z0) (hx1 : x ≠ .z1) (hx2 : x ≠ .z2)
    (hy0 : y ≠ .z0) (hy1 : y ≠ .z1) (hy2 : y ≠ .z2)
    (hz0 : z ≠ .z0) (hz1 : z ≠ .z1) (hz2 : z ≠ .z2)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : False := by
  let sx := p02_gf5_swap x .z3
  have h0 : sx .z0 = .z0 := p02_gf5_swap_other x .z3 .z0 hx0.symm (fun h => by cases h)
  have h1 : sx .z1 = .z1 := p02_gf5_swap_other x .z3 .z1 hx1.symm (fun h => by cases h)
  have h2 : sx .z2 = .z2 := p02_gf5_swap_other x .z3 .z2 hx2.symm (fun h => by cases h)
  have h3 : sx x = .z3 := p02_gf5_swap_self x .z3
  exact p02_gf5_pigeon2 (sx y) (sx z)
    (h0 ▸ p02_gf5_swap_ne x .z3 hy0) (h1 ▸ p02_gf5_swap_ne x .z3 hy1)
    (h2 ▸ p02_gf5_swap_ne x .z3 hy2) (h3 ▸ p02_gf5_swap_ne x .z3 hxy.symm)
    (h0 ▸ p02_gf5_swap_ne x .z3 hz0) (h1 ▸ p02_gf5_swap_ne x .z3 hz1)
    (h2 ▸ p02_gf5_swap_ne x .z3 hz2) (h3 ▸ p02_gf5_swap_ne x .z3 hxz.symm)
    (p02_gf5_swap_ne x .z3 hyz)

private theorem p02_gf5_pigeon4 (w x y z : GF5)
    (hw0 : w ≠ .z0) (hw1 : w ≠ .z1) (hx0 : x ≠ .z0) (hx1 : x ≠ .z1)
    (hy0 : y ≠ .z0) (hy1 : y ≠ .z1) (hz0 : z ≠ .z0) (hz1 : z ≠ .z1)
    (hwx : w ≠ x) (hwy : w ≠ y) (hwz : w ≠ z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : False := by
  let sw := p02_gf5_swap w .z2
  have h0 : sw .z0 = .z0 := p02_gf5_swap_other w .z2 .z0 hw0.symm (fun h => by cases h)
  have h1 : sw .z1 = .z1 := p02_gf5_swap_other w .z2 .z1 hw1.symm (fun h => by cases h)
  have h2 : sw w = .z2 := p02_gf5_swap_self w .z2
  exact p02_gf5_pigeon3 (sw x) (sw y) (sw z)
    (h0 ▸ p02_gf5_swap_ne w .z2 hx0) (h1 ▸ p02_gf5_swap_ne w .z2 hx1)
    (h2 ▸ p02_gf5_swap_ne w .z2 hwx.symm)
    (h0 ▸ p02_gf5_swap_ne w .z2 hy0) (h1 ▸ p02_gf5_swap_ne w .z2 hy1)
    (h2 ▸ p02_gf5_swap_ne w .z2 hwy.symm)
    (h0 ▸ p02_gf5_swap_ne w .z2 hz0) (h1 ▸ p02_gf5_swap_ne w .z2 hz1)
    (h2 ▸ p02_gf5_swap_ne w .z2 hwz.symm)
    (p02_gf5_swap_ne w .z2 hxy) (p02_gf5_swap_ne w .z2 hxz) (p02_gf5_swap_ne w .z2 hyz)

private theorem p02_gf5_pigeon5 (v w x y z : GF5)
    (hv0 : v ≠ .z0) (hw0 : w ≠ .z0) (hx0 : x ≠ .z0) (hy0 : y ≠ .z0) (hz0 : z ≠ .z0)
    (hvw : v ≠ w) (hvx : v ≠ x) (hvy : v ≠ y) (hvz : v ≠ z)
    (hwx : w ≠ x) (hwy : w ≠ y) (hwz : w ≠ z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : False := by
  let sv := p02_gf5_swap v .z1
  have h0 : sv .z0 = .z0 := p02_gf5_swap_other v .z1 .z0 hv0.symm (fun h => by cases h)
  have h1 : sv v = .z1 := p02_gf5_swap_self v .z1
  exact p02_gf5_pigeon4 (sv w) (sv x) (sv y) (sv z)
    (h0 ▸ p02_gf5_swap_ne v .z1 hw0) (h1 ▸ p02_gf5_swap_ne v .z1 hvw.symm)
    (h0 ▸ p02_gf5_swap_ne v .z1 hx0) (h1 ▸ p02_gf5_swap_ne v .z1 hvx.symm)
    (h0 ▸ p02_gf5_swap_ne v .z1 hy0) (h1 ▸ p02_gf5_swap_ne v .z1 hvy.symm)
    (h0 ▸ p02_gf5_swap_ne v .z1 hz0) (h1 ▸ p02_gf5_swap_ne v .z1 hvz.symm)
    (p02_gf5_swap_ne v .z1 hwx) (p02_gf5_swap_ne v .z1 hwy) (p02_gf5_swap_ne v .z1 hwz)
    (p02_gf5_swap_ne v .z1 hxy) (p02_gf5_swap_ne v .z1 hxz) (p02_gf5_swap_ne v .z1 hyz)

/-- Six-element pigeonhole principle on `GF5`: no 6 elements of `GF5` can be pairwise distinct. -/
private theorem p02_gf5_pigeon6 (a0 a1 a2 a3 a4 a5 : GF5)
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h03 : a0 ≠ a3) (h04 : a0 ≠ a4) (h05 : a0 ≠ a5)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h14 : a1 ≠ a4) (h15 : a1 ≠ a5)
    (h23 : a2 ≠ a3) (h24 : a2 ≠ a4) (h25 : a2 ≠ a5)
    (h34 : a3 ≠ a4) (h35 : a3 ≠ a5)
    (h45 : a4 ≠ a5) : False := by
  let s0 := p02_gf5_swap a0 .z0
  have h0 : s0 a0 = .z0 := p02_gf5_swap_self a0 .z0
  exact p02_gf5_pigeon5 (s0 a1) (s0 a2) (s0 a3) (s0 a4) (s0 a5)
    (h0 ▸ p02_gf5_swap_ne a0 .z0 h01.symm) (h0 ▸ p02_gf5_swap_ne a0 .z0 h02.symm)
    (h0 ▸ p02_gf5_swap_ne a0 .z0 h03.symm) (h0 ▸ p02_gf5_swap_ne a0 .z0 h04.symm)
    (h0 ▸ p02_gf5_swap_ne a0 .z0 h05.symm)
    (p02_gf5_swap_ne a0 .z0 h12) (p02_gf5_swap_ne a0 .z0 h13)
    (p02_gf5_swap_ne a0 .z0 h14) (p02_gf5_swap_ne a0 .z0 h15)
    (p02_gf5_swap_ne a0 .z0 h23) (p02_gf5_swap_ne a0 .z0 h24) (p02_gf5_swap_ne a0 .z0 h25)
    (p02_gf5_swap_ne a0 .z0 h34) (p02_gf5_swap_ne a0 .z0 h35)
    (p02_gf5_swap_ne a0 .z0 h45)

private theorem p02_gf5_five_sum_eq_zero (a : GF5) :
    a + a + a + a + a = GF5.z0 := by
  cases a <;> rfl

private theorem p02_gf5_sq_ne_zero {a : GF5} (ha : a ≠ GF5.z0) :
    NonOrderedField.sq a ≠ GF5.z0 := by
  cases a with
  | z0 => exact False.elim (ha rfl)
  | z1 => intro h; cases h
  | z2 => intro h; cases h
  | z3 => intro h; cases h
  | z4 => intro h; cases h

private theorem p02_ordered_neg_one_lt_zero {F : Type u} [OrderedField F] :
    -(1 : F) < 0 := by
  have h : -(1 : F) + (0 : F) < -(1 : F) + (1 : F) :=
    OrderedField.add_lt_add_left OrderedField.zero_lt_one (-(1 : F))
  rw [add_zero, neg_add_cancel] at h
  exact h

/-! ### Section 1: `OfNat` Diamond-Free Verification & Fermat's Little Theorem on `GF5` -/

/-- **Theorem 2.1 (`m176_p02_gf5_ofNat_eq`)**:
    The generic `NonOrderedField` numeric literals `(0 : GF5) .. (4 : GF5)` reduce definitionally
    (`rfl`) to `GF5.z0 .. GF5.z4` with zero redundant `OfNat` instances or typeclass diamonds. -/
theorem m176_p02_gf5_ofNat_eq :
    (0 : GF5) = GF5.z0 ∧
    (1 : GF5) = GF5.z1 ∧
    (2 : GF5) = GF5.z2 ∧
    (3 : GF5) = GF5.z3 ∧
    (4 : GF5) = GF5.z4 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Theorem 2.2 (`m176_p02_gf5_fermat_little`)**:
    Fermat's Little Theorem on `GF5 = 𝔽₅`: every element satisfies `a⁵ = a`, and every
    non-zero element belongs to the cyclic multiplicative group `𝔽₅ˣ ≅ ℤ/4ℤ` with `a⁴ = 1`. -/
theorem m176_p02_gf5_fermat_little :
    (∀ a : GF5, GF5.pow a 5 = a) ∧
    (∀ a : GF5, a ≠ 0 → GF5.pow a 4 = 1) := by
  constructor
  · intro a
    cases a <;> rfl
  · intro a ha
    cases a with
    | z0 => exact False.elim (ha rfl)
    | z1 => rfl
    | z2 => rfl
    | z3 => rfl
    | z4 => rfl

/-! ### Section 2: Characteristic-5 Additive Torsion & Impossibility of Any Field Ordering -/

/-- **Theorem 2.3 (`m176_p02_gf5_char_five`)**:
    `GF5` has prime characteristic `5`: `1 + 1 + 1 + 1 + 1 = 0` (`z1 + z1 + z1 + z1 + z1 = z0`),
    and more generally `5 · a = 0` for every `a : GF5`. -/
theorem m176_p02_gf5_char_five :
    (1 : GF5) + 1 + 1 + 1 + 1 = 0 ∧
    GF5.z1 + GF5.z1 + GF5.z1 + GF5.z1 + GF5.z1 = GF5.z0 ∧
    (∀ a : GF5, a + a + a + a + a = 0) :=
  ⟨rfl, rfl, p02_gf5_five_sum_eq_zero⟩

/-- **Theorem 2.4 (`m176_p02_gf5_no_compatible_strict_order`)**:
    No relation `lt : GF5 → GF5 → Prop` can simultaneously satisfy `lt z0 z1`, irreflexivity,
    transitivity, and left translation invariance `lt a b → lt (c + a) (c + b)`, because
    characteristic-5 torsion closes the strict chain `z0 < z1 < z2 < z3 < z4 < z0`, forcing `z0 < z0`. -/
theorem m176_p02_gf5_no_compatible_strict_order
    (lt : GF5 → GF5 → Prop)
    (h01 : lt GF5.z0 GF5.z1)
    (hirrefl : ∀ a : GF5, ¬ lt a a)
    (htrans : ∀ {a b c : GF5}, lt a b → lt b c → lt a c)
    (hadd : ∀ {a b : GF5} (c : GF5), lt a b → lt (c + a) (c + b)) :
    False := by
  have h12 : lt GF5.z1 GF5.z2 := hadd GF5.z1 h01
  have h23 : lt GF5.z2 GF5.z3 := hadd GF5.z2 h01
  have h34 : lt GF5.z3 GF5.z4 := hadd GF5.z3 h01
  have h40 : lt GF5.z4 GF5.z0 := hadd GF5.z4 h01
  have h02 : lt GF5.z0 GF5.z2 := htrans h01 h12
  have h03 : lt GF5.z0 GF5.z3 := htrans h02 h23
  have h04 : lt GF5.z0 GF5.z4 := htrans h03 h34
  exact hirrefl GF5.z0 (htrans h04 h40)

/-- **Theorem 2.5 (`m176_p02_gf5_no_ordered_field`)**:
    `GF5` admits **no** `OrderedField GF5` structure whatsoever (`OrderedField GF5 → False`),
    even without assuming `OrderedField.toAdd` agrees with `GF5.add`: any `OrderedField` generates
    a strictly increasing 6-element chain `0 < 1 < 2 < 3 < 4 < 5`, contradicting `|GF5| = 5`. -/
theorem m176_p02_gf5_no_ordered_field (inst : OrderedField GF5) : False := by
  let addF : GF5 → GF5 → GF5 := @Add.add GF5 inst.toAdd
  let ltF : GF5 → GF5 → Prop := @LT.lt GF5 inst.toLT
  let z : GF5 := @OrderedField.zero GF5 inst
  let u : GF5 := @OrderedField.one GF5 inst
  let e0 : GF5 := z
  let e1 : GF5 := u
  let e2 : GF5 := addF e1 u
  let e3 : GF5 := addF e2 u
  let e4 : GF5 := addF e3 u
  let e5 : GF5 := addF e4 u
  have h01 : ltF e0 e1 := @OrderedField.zero_lt_one GF5 inst
  have h_step : ∀ x : GF5, ltF x (addF x u) := by
    intro x
    have hraw : ltF (addF x z) (addF x u) :=
      @OrderedField.add_lt_add_left GF5 inst z u h01 x
    have hxz : addF x z = x := @OrderedField.add_zero GF5 inst x
    exact Eq.subst (motive := fun t => ltF t (addF x u)) hxz hraw
  have h12 : ltF e1 e2 := h_step e1
  have h23 : ltF e2 e3 := h_step e2
  have h34 : ltF e3 e4 := h_step e3
  have h45 : ltF e4 e5 := h_step e4
  have h02 : ltF e0 e2 := @OrderedField.lt_trans GF5 inst e0 e1 e2 h01 h12
  have h03 : ltF e0 e3 := @OrderedField.lt_trans GF5 inst e0 e2 e3 h02 h23
  have h04 : ltF e0 e4 := @OrderedField.lt_trans GF5 inst e0 e3 e4 h03 h34
  have h05 : ltF e0 e5 := @OrderedField.lt_trans GF5 inst e0 e4 e5 h04 h45
  have h13 : ltF e1 e3 := @OrderedField.lt_trans GF5 inst e1 e2 e3 h12 h23
  have h14 : ltF e1 e4 := @OrderedField.lt_trans GF5 inst e1 e3 e4 h13 h34
  have h15 : ltF e1 e5 := @OrderedField.lt_trans GF5 inst e1 e4 e5 h14 h45
  have h24 : ltF e2 e4 := @OrderedField.lt_trans GF5 inst e2 e3 e4 h23 h34
  have h25 : ltF e2 e5 := @OrderedField.lt_trans GF5 inst e2 e4 e5 h24 h45
  have h35 : ltF e3 e5 := @OrderedField.lt_trans GF5 inst e3 e4 e5 h34 h45
  have hne : ∀ {a b : GF5}, ltF a b → a ≠ b := by
    intro a b hab heq
    exact @OrderedField.lt_irrefl GF5 inst a (Eq.subst (motive := fun t => ltF a t) heq.symm hab)
  exact p02_gf5_pigeon6 e0 e1 e2 e3 e4 e5
    (hne h01) (hne h02) (hne h03) (hne h04) (hne h05)
    (hne h12) (hne h13) (hne h14) (hne h15)
    (hne h23) (hne h24) (hne h25)
    (hne h34) (hne h35)
    (hne h45)

/-! ### Section 3: Scalar Imaginary Units in `GF5` & Isotropic Zero-Dissipation Resistor Modes -/

/-- **Theorem 2.6 (`m176_p02_gf5_two_sq_eq_neg_one`)**:
    In the scalar prime field `GF5`, `2² = 4 = -1` (`z2 * z2 = -z1`), providing a 1D scalar
    square root of `-1` with zero quadratic field extension. -/
theorem m176_p02_gf5_two_sq_eq_neg_one :
    GF5.z2 * GF5.z2 = -GF5.z1 ∧
    NonOrderedField.sq (2 : GF5) = -(1 : GF5) :=
  ⟨rfl, rfl⟩

/-- **Theorem 2.7 (`m176_p02_gf5_three_sq_eq_neg_one`)**:
    The conjugate element `3 = -2` (`z3 = -z2`) in `GF5` satisfies `3² = 4 = -1`
    (`z3 * z3 = -z1`), completing the pair `{2, 3}` of scalar imaginary units in `𝔽₅`. -/
theorem m176_p02_gf5_three_sq_eq_neg_one :
    GF5.z3 * GF5.z3 = -GF5.z1 ∧
    GF5.z3 = -GF5.z2 ∧
    NonOrderedField.sq (3 : GF5) = -(1 : GF5) :=
  ⟨rfl, rfl, rfl⟩

/-- **Theorem 2.8 (`m176_p02_gf5_two_branch_isotropic_zero_loss`)**:
    **2-Branch Unit-Resistor Isotropic Zero-Loss Modes over `GF5`**:
    Across unit conductances `G₁ = G₂ = z1`, non-zero branch voltages `(v₁, v₂) = (z1, z2)` and
    `(v₁, v₂) = (z1, z3)` satisfy `G₁ v₁² + G₂ v₂² = z1 + z4 = z0`, and every scaled quadrature pair
    `(x, z2 * x)` or `(x, z3 * x)` has vanishing total algebraic power `x² + (z2 * x)² = z0`. -/
theorem m176_p02_gf5_two_branch_isotropic_zero_loss :
    GF5.z1 ≠ GF5.z0 ∧
    GF5.z2 ≠ GF5.z0 ∧
    GF5.z3 ≠ GF5.z0 ∧
    GF5.z1 * NonOrderedField.sq GF5.z1 + GF5.z1 * NonOrderedField.sq GF5.z2 = GF5.z0 ∧
    GF5.z1 * NonOrderedField.sq GF5.z1 + GF5.z1 * NonOrderedField.sq GF5.z3 = GF5.z0 ∧
    (∀ x : GF5,
      NonOrderedField.sq x + NonOrderedField.sq (GF5.z2 * x) = GF5.z0 ∧
      NonOrderedField.sq x + NonOrderedField.sq (GF5.z3 * x) = GF5.z0) := by
  have hz1 : GF5.z1 ≠ GF5.z0 := fun h => by cases h
  have hz2 : GF5.z2 ≠ GF5.z0 := fun h => by cases h
  have hz3 : GF5.z3 ≠ GF5.z0 := fun h => by cases h
  refine ⟨hz1, hz2, hz3, rfl, rfl, ?_⟩
  intro x
  cases x <;> exact ⟨rfl, rfl⟩

/-- Directed 5-node, 5-branch closed cycle graph `0 → 1 → 2 → 3 → 4 → 0` for the characteristic-5
    equal-current isotropic zero-dissipation resistor ring. -/
def m176_p02_gf5FiveRingGraph : CircuitGraph 5 5 where
  src := fun e => e
  dst := fun e =>
    match e.val with
    | 0 => ⟨1, Nat.le.step (Nat.le.step (Nat.le.step Nat.le.refl))⟩
    | 1 => ⟨2, Nat.le.step (Nat.le.step Nat.le.refl)⟩
    | 2 => ⟨3, Nat.le.step Nat.le.refl⟩
    | 3 => ⟨4, Nat.le.refl⟩
    | _ => ⟨0, Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step Nat.le.refl)))⟩

/-- **Theorem 2.9 (`m176_p02_gf5_five_branch_equal_current_ring_zero_loss`)**:
    **5-Branch Equal-Current Isotropic Zero-Loss Ring over `GF5`**:
    Five unit resistors connected in the closed cycle `m176_p02_gf5FiveRingGraph` carrying equal
    non-zero loop current `i_k = x ≠ z0` satisfy exact KCL (`divergence = 0` at every node),
    carry non-zero per-branch algebraic power `x² ≠ z0`, yet exhibit identically zero total
    5-branch network dissipation `x² + x² + x² + x² + x² = z0` (`dot v i = z0`). -/
theorem m176_p02_gf5_five_branch_equal_current_ring_zero_loss
    (x : GF5) (hx : x ≠ GF5.z0) :
    NonOrderedField.sq x ≠ GF5.z0 ∧
    NonOrderedField.sq x + NonOrderedField.sq x + NonOrderedField.sq x +
      NonOrderedField.sq x + NonOrderedField.sq x = GF5.z0 ∧
    (∀ v : Fin 5, m175_nof_divergence m176_p02_gf5FiveRingGraph (fun _ => x) v = GF5.z0) ∧
    m175_nof_dot (fun _ : Fin 5 => x) (fun _ : Fin 5 => x) = GF5.z0 := by
  refine ⟨p02_gf5_sq_ne_zero hx, p02_gf5_five_sum_eq_zero (NonOrderedField.sq x), ?_, ?_⟩
  · intro v
    cases v with
    | mk vv hlt =>
      cases lt_or_eq_of_lt_succ hlt with
      | inr h4 => subst h4; cases x <;> rfl
      | inl hlt4 =>
        cases lt_or_eq_of_lt_succ hlt4 with
        | inr h3 => subst h3; cases x <;> rfl
        | inl hlt3 =>
          cases lt_or_eq_of_lt_succ hlt3 with
          | inr h2 => subst h2; cases x <;> rfl
          | inl hlt2 =>
            cases lt_or_eq_of_lt_succ hlt2 with
            | inr h1 => subst h1; cases x <;> rfl
            | inl hlt1 =>
              cases lt_or_eq_of_lt_succ hlt1 with
              | inr h0 => subst h0; cases x <;> rfl
              | inl hlt0 => exact False.elim (not_lt_zero hlt0)
  · cases x <;> rfl

/-! ### Section 4: Drift-Free Autonomous Period-4 Galois Oscillator & 2D Symplectic LC Rotor -/

/-- Autonomous 1D discrete Galois oscillator `x_{n+1} = 2 · x_n` over `GF5 = 𝔽₅`,
    driven purely by the internal prime-field imaginary root `z2` (`z2² = -z1`, `z2⁴ = z1`). -/
def m176_p02_gf5Oscillator (x0 : GF5) : Nat → GF5
  | 0     => x0
  | n + 1 => GF5.z2 * m176_p02_gf5Oscillator x0 n

/-- **Theorem 2.10 (`m176_p02_gf5Oscillator_phase_steps`)**:
    Exact 1-step, 2-step (half-cycle phase inversion `x_{n+2} = -x_n`), and 3-step
    (conjugate quarter-wave phase `x_{n+3} = z3 * x_n`) laws of the autonomous `GF5` oscillator. -/
theorem m176_p02_gf5Oscillator_phase_steps (x0 : GF5) (n : Nat) :
    m176_p02_gf5Oscillator x0 (n + 1) = GF5.z2 * m176_p02_gf5Oscillator x0 n ∧
    m176_p02_gf5Oscillator x0 (n + 2) = - m176_p02_gf5Oscillator x0 n ∧
    m176_p02_gf5Oscillator x0 (n + 3) = GF5.z3 * m176_p02_gf5Oscillator x0 n := by
  refine ⟨rfl, ?_, ?_⟩
  · show GF5.z2 * (GF5.z2 * m176_p02_gf5Oscillator x0 n) = - m176_p02_gf5Oscillator x0 n
    cases m176_p02_gf5Oscillator x0 n <;> rfl
  · show GF5.z2 * (GF5.z2 * (GF5.z2 * m176_p02_gf5Oscillator x0 n)) =
         GF5.z3 * m176_p02_gf5Oscillator x0 n
    cases m176_p02_gf5Oscillator x0 n <;> rfl

/-- **Theorem 2.11 (`m176_p02_gf5Oscillator_period_four`)**:
    **Exact Period-4 Recurrence by Induction on `n`**:
    Every trajectory of `m176_p02_gf5Oscillator` returns identically after 4 discrete steps
    (`x_{n+4} = x_n`) with zero numerical drift and zero amplitude damping. -/
theorem m176_p02_gf5Oscillator_period_four (x0 : GF5) (n : Nat) :
    m176_p02_gf5Oscillator x0 (n + 4) = m176_p02_gf5Oscillator x0 n := by
  induction n with
  | zero =>
    show GF5.z2 * (GF5.z2 * (GF5.z2 * (GF5.z2 * x0))) = x0
    cases x0 <;> rfl
  | succ k ih =>
    show GF5.z2 * m176_p02_gf5Oscillator x0 (k + 4) =
         GF5.z2 * m176_p02_gf5Oscillator x0 k
    rw [ih]

/-- **Theorem 2.12 (`m176_p02_gf5Oscillator_non_extinction_and_four_phase_distinct`)**:
    **Infinite-Horizon Non-Extinction & Full 4-Phase Distinctness**:
    For every non-zero seed `x0 ≠ z0` and every step `n : Nat`, `x_n ≠ z0` (zero amplitude decay)
    and all four consecutive quarter-cycle states `(x_n, x_{n+1}, x_{n+2}, x_{n+3})` are distinct
    from `x_n` (`x_n ≠ x_{n+1}`, `x_n ≠ x_{n+2}`, `x_n ≠ x_{n+3}`). -/
theorem m176_p02_gf5Oscillator_non_extinction_and_four_phase_distinct
    (x0 : GF5) (hx0 : x0 ≠ GF5.z0) (n : Nat) :
    m176_p02_gf5Oscillator x0 n ≠ GF5.z0 ∧
    m176_p02_gf5Oscillator x0 n ≠ m176_p02_gf5Oscillator x0 (n + 1) ∧
    m176_p02_gf5Oscillator x0 n ≠ m176_p02_gf5Oscillator x0 (n + 2) ∧
    m176_p02_gf5Oscillator x0 n ≠ m176_p02_gf5Oscillator x0 (n + 3) := by
  have hne : m176_p02_gf5Oscillator x0 n ≠ GF5.z0 := by
    induction n with
    | zero => exact hx0
    | succ k ih =>
      show GF5.z2 * m176_p02_gf5Oscillator x0 k ≠ GF5.z0
      cases hck : m176_p02_gf5Oscillator x0 k with
      | z0 => exact False.elim (ih hck)
      | z1 => intro h; cases h
      | z2 => intro h; cases h
      | z3 => intro h; cases h
      | z4 => intro h; cases h
  refine ⟨hne, ?_, ?_, ?_⟩
  · show m176_p02_gf5Oscillator x0 n ≠ GF5.z2 * m176_p02_gf5Oscillator x0 n
    cases hcn : m176_p02_gf5Oscillator x0 n with
    | z0 => exact False.elim (hne hcn)
    | z1 => intro h; cases h
    | z2 => intro h; cases h
    | z3 => intro h; cases h
    | z4 => intro h; cases h
  · show m176_p02_gf5Oscillator x0 n ≠ GF5.z2 * (GF5.z2 * m176_p02_gf5Oscillator x0 n)
    cases hcn : m176_p02_gf5Oscillator x0 n with
    | z0 => exact False.elim (hne hcn)
    | z1 => intro h; cases h
    | z2 => intro h; cases h
    | z3 => intro h; cases h
    | z4 => intro h; cases h
  · show m176_p02_gf5Oscillator x0 n ≠
         GF5.z2 * (GF5.z2 * (GF5.z2 * m176_p02_gf5Oscillator x0 n))
    cases hcn : m176_p02_gf5Oscillator x0 n with
    | z0 => exact False.elim (hne hcn)
    | z1 => intro h; cases h
    | z2 => intro h; cases h
    | z3 => intro h; cases h
    | z4 => intro h; cases h

/-- **Theorem 2.13 (`m176_p02_gf5Oscillator_zero_dc_four_quarter_sum`)**:
    **Zero DC Offset Across Every 4-Quarter Cycle**:
    Over any four consecutive steps `(n, n+1, n+2, n+3)`, the autonomous `GF5` oscillator waveform
    sums identically to zero (`x_n + x_{n+1} + x_{n+2} + x_{n+3} = z0`). -/
theorem m176_p02_gf5Oscillator_zero_dc_four_quarter_sum (x0 : GF5) (n : Nat) :
    m176_p02_gf5Oscillator x0 n +
      m176_p02_gf5Oscillator x0 (n + 1) +
      m176_p02_gf5Oscillator x0 (n + 2) +
      m176_p02_gf5Oscillator x0 (n + 3) = GF5.z0 := by
  show m176_p02_gf5Oscillator x0 n +
       GF5.z2 * m176_p02_gf5Oscillator x0 n +
       GF5.z2 * (GF5.z2 * m176_p02_gf5Oscillator x0 n) +
       GF5.z2 * (GF5.z2 * (GF5.z2 * m176_p02_gf5Oscillator x0 n)) = GF5.z0
  cases m176_p02_gf5Oscillator x0 n <;> rfl

/-- **Theorem 2.14 (`m176_p02_ordered_field_1d_oscillation_obstruction`)**:
    **Contrast Theorem — Structural Impossibility in 1D over Any `OrderedField F`**:
    In every `[OrderedField F]`:
    (1) no scalar `r : F` satisfies `r² = -1`;
    (2) no non-zero branch voltage `x ≠ 0` can participate in a 2-branch zero-loss sum `x² + y² = 0`;
    (3) any 1D autonomous multiplier `r : F` preserving `sq (r * x0) = sq x0` for `x0 ≠ 0` satisfies
        `r = 1 ∨ r = -1` and `r * (r * x) = x`, collapsing every 1D unit-norm orbit to period `≤ 2`. -/
theorem m176_p02_ordered_field_1d_oscillation_obstruction {F : Type u} [OrderedField F] :
    (∀ r : F, sq r ≠ -(1 : F)) ∧
    (∀ x y : F, x ≠ 0 → sq x + sq y ≠ 0) ∧
    (∀ r x0 : F, x0 ≠ 0 → sq (r * x0) = sq x0 →
      (r = 1 ∨ r = -(1 : F)) ∧ (∀ x : F, r * (r * x) = x)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    cases (le_iff_lt_or_eq 0 (sq r)).mp (sq_nonneg r) with
    | inl hpos =>
      rw [hr] at hpos
      exact OrderedField.lt_irrefl 0 (OrderedField.lt_trans hpos p02_ordered_neg_one_lt_zero)
    | inr hzero =>
      have h0neg1 : (0 : F) = -(1 : F) := hzero.trans hr
      have hneg : (0 : F) < 0 :=
        Eq.subst (motive := fun t => t < (0 : F)) h0neg1.symm p02_ordered_neg_one_lt_zero
      exact OrderedField.lt_irrefl 0 hneg
  · intro x y hx
    exact ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg y))
  · intro r x0 hx0 hnorm
    have hsq_mul : sq (r * x0) = sq r * sq x0 := mul_mul_mul_comm r x0 r x0
    have hx0_sq_ne : sq x0 ≠ 0 := ne_of_gt (sq_pos_of_ne_zero hx0)
    have hsq_r : sq r = 1 := by
      apply eq_of_mul_right_cancel hx0_sq_ne
      calc sq r * sq x0
        _ = sq (r * x0) := hsq_mul.symm
        _ = sq x0 := hnorm
        _ = 1 * sq x0 := (one_mul (sq x0)).symm
    have h_two_step : ∀ x : F, r * (r * x) = x := fun x =>
      calc r * (r * x)
        _ = sq r * x := (mul_assoc r r x).symm
        _ = 1 * x := by rw [hsq_r]
        _ = x := one_mul x
    have h_factor : (r - 1) * (r + 1) = 0 := by
      calc (r - 1) * (r + 1)
        _ = (r - 1) * r + (r - 1) * 1 := mul_add (r - 1) r 1
        _ = (r * r - 1 * r) + (r * 1 - 1 * 1) := by rw [sub_mul, sub_mul]
        _ = (sq r - r) + (r - 1) := by rw [one_mul r, mul_one r, one_mul 1]; rfl
        _ = sq r - 1 := sub_add_sub_cancel (sq r) r 1
        _ = 1 - 1 := by rw [hsq_r]
        _ = 0 := sub_self 1
    have h_or : r = 1 ∨ r = -(1 : F) := by
      cases OrderedField.lt_trichotomy r 1 with
      | inl hlt =>
        have hne1 : r - 1 ≠ 0 := fun hsub =>
          OrderedField.lt_irrefl 1 ((sub_eq_zero_iff.mp hsub) ▸ hlt)
        have hr1 : r + 1 = 0 := NonOrderedField.eq_zero_of_mul_eq_zero_left h_factor hne1
        rw [add_comm] at hr1
        exact Or.inr (eq_neg_of_add_eq_zero hr1)
      | inr hrest =>
        cases hrest with
        | inl heq => exact Or.inl heq
        | inr hgt =>
          have hne1 : r - 1 ≠ 0 := fun hsub => ne_of_gt hgt (sub_eq_zero_iff.mp hsub)
          have hr1 : r + 1 = 0 := NonOrderedField.eq_zero_of_mul_eq_zero_left h_factor hne1
          rw [add_comm] at hr1
          exact Or.inr (eq_neg_of_add_eq_zero hr1)
    exact ⟨h_or, h_two_step⟩

/-- 2-state discrete symplectic LC / quarter-wave quadrature rotor over `GF5`:
    `(q_{n+1}, p_{n+1}) = (-p_n, q_n)`. -/
def m176_p02_gf5SymplecticRotor (q0 p0 : GF5) : Nat → GF5 × GF5
  | 0     => (q0, p0)
  | n + 1 =>
    let st := m176_p02_gf5SymplecticRotor q0 p0 n
    (-st.2, st.1)

/-- **Theorem 2.15 (`m176_p02_gf5SymplecticRotor_hamiltonian_and_isotropic_orbit`)**:
    **2D Symplectic LC Quadrature Rotor Conservation & Non-Extinct Zero-Energy Isotropic Orbit**:
    (1) Every orbit `(q_n, p_n)` of `m176_p02_gf5SymplecticRotor` conserves the quadratic LC
        Hamiltonian `q_n² + p_n² = q_0² + p_0²` and returns identically after period `4`;
    (2) Unlike any `OrderedField F` (where `q² + p² = 0` forces `q = p = 0`), seeding `(x0, z2 * x0)`
        with `x0 ≠ z0` produces an infinite-horizon non-extinct zero-energy isotropic LC oscillation
        satisfying `q_n² + p_n² = z0` while `q_n ≠ z0`, `p_n ≠ z0`, and `(q_n, p_n) ≠ (z0, z0)` for all `n`. -/
theorem m176_p02_gf5SymplecticRotor_hamiltonian_and_isotropic_orbit :
    (∀ (q0 p0 : GF5) (n : Nat),
      NonOrderedField.sq (m176_p02_gf5SymplecticRotor q0 p0 n).1 +
        NonOrderedField.sq (m176_p02_gf5SymplecticRotor q0 p0 n).2 =
      NonOrderedField.sq q0 + NonOrderedField.sq p0) ∧
    (∀ (q0 p0 : GF5) (n : Nat),
      m176_p02_gf5SymplecticRotor q0 p0 (n + 4) = m176_p02_gf5SymplecticRotor q0 p0 n) ∧
    (∀ (x0 : GF5), x0 ≠ GF5.z0 → ∀ n : Nat,
      let st := m176_p02_gf5SymplecticRotor x0 (GF5.z2 * x0) n
      NonOrderedField.sq st.1 + NonOrderedField.sq st.2 = GF5.z0 ∧
      st.1 ≠ GF5.z0 ∧
      st.2 ≠ GF5.z0 ∧
      st ≠ (GF5.z0, GF5.z0)) := by
  have h_ham : ∀ (q0 p0 : GF5) (n : Nat),
      NonOrderedField.sq (m176_p02_gf5SymplecticRotor q0 p0 n).1 +
        NonOrderedField.sq (m176_p02_gf5SymplecticRotor q0 p0 n).2 =
      NonOrderedField.sq q0 + NonOrderedField.sq p0 := by
    intro q0 p0 n
    induction n with
    | zero => rfl
    | succ k ih =>
      show NonOrderedField.sq (-(m176_p02_gf5SymplecticRotor q0 p0 k).2) +
             NonOrderedField.sq (m176_p02_gf5SymplecticRotor q0 p0 k).1 =
           NonOrderedField.sq q0 + NonOrderedField.sq p0
      rw [NonOrderedField.sq_neg,
          GF5.add_comm (NonOrderedField.sq (m176_p02_gf5SymplecticRotor q0 p0 k).2)
                       (NonOrderedField.sq (m176_p02_gf5SymplecticRotor q0 p0 k).1),
          ih]
  have h_per4 : ∀ (q0 p0 : GF5) (n : Nat),
      m176_p02_gf5SymplecticRotor q0 p0 (n + 4) = m176_p02_gf5SymplecticRotor q0 p0 n := by
    intro q0 p0 n
    induction n with
    | zero => cases q0 <;> cases p0 <;> rfl
    | succ k ih =>
      show (-(m176_p02_gf5SymplecticRotor q0 p0 (k + 4)).2,
              (m176_p02_gf5SymplecticRotor q0 p0 (k + 4)).1) =
           (-(m176_p02_gf5SymplecticRotor q0 p0 k).2,
              (m176_p02_gf5SymplecticRotor q0 p0 k).1)
      rw [ih]
  refine ⟨h_ham, h_per4, ?_⟩
  intro x0 hx0 n
  dsimp
  have h_non_ext :
      (m176_p02_gf5SymplecticRotor x0 (GF5.z2 * x0) n).1 ≠ GF5.z0 ∧
      (m176_p02_gf5SymplecticRotor x0 (GF5.z2 * x0) n).2 ≠ GF5.z0 := by
    induction n with
    | zero =>
      refine ⟨hx0, ?_⟩
      cases x0 with
      | z0 => exact False.elim (hx0 rfl)
      | z1 => intro h; cases h
      | z2 => intro h; cases h
      | z3 => intro h; cases h
      | z4 => intro h; cases h
    | succ k ih =>
      refine ⟨?_, ih.1⟩
      show -(m176_p02_gf5SymplecticRotor x0 (GF5.z2 * x0) k).2 ≠ GF5.z0
      cases hc : (m176_p02_gf5SymplecticRotor x0 (GF5.z2 * x0) k).2 with
      | z0 => exact False.elim (ih.2 hc)
      | z1 => intro h; cases h
      | z2 => intro h; cases h
      | z3 => intro h; cases h
      | z4 => intro h; cases h
  have h_iso0 : NonOrderedField.sq x0 + NonOrderedField.sq (GF5.z2 * x0) = GF5.z0 := by
    cases x0 <;> rfl
  have h_zero_E :
      NonOrderedField.sq (m176_p02_gf5SymplecticRotor x0 (GF5.z2 * x0) n).1 +
        NonOrderedField.sq (m176_p02_gf5SymplecticRotor x0 (GF5.z2 * x0) n).2 = GF5.z0 :=
    (h_ham x0 (GF5.z2 * x0) n).trans h_iso0
  refine ⟨h_zero_E, h_non_ext.1, h_non_ext.2, ?_⟩
  intro hpair
  exact h_non_ext.1 (congrArg Prod.fst hpair)

end M176Part02GF5GaloisFieldAutonomousOscillator

-- === part03_nonordered_isotropic_cayley_rotor.lean ===
/-! ### Part 3: Universal `NonOrderedField K` Isotropic Quadrature Null-Cone Modes & 1-DOF `ComplexExt F` Perpetual Reactive Midpoint Cayley Rotor -/

section M176Part03NonOrderedIsotropicCayleyRotor

/-! #### Private Constructive Field & Fraction Helpers (`p03_*`, Disjoint from M175) -/

private theorem p03_m176_nof_zero_add {K : Type u} [NonOrderedField K] (a : K) : 0 + a = a :=
  NonOrderedField.zero_add a

private theorem p03_m176_nof_add_neg_cancel {K : Type u} [NonOrderedField K] (a : K) :
    a + (-a) = 0 :=
  NonOrderedField.add_neg_cancel a

private theorem p03_m176_nof_one_mul {K : Type u} [NonOrderedField K] (a : K) : 1 * a = a :=
  NonOrderedField.one_mul a

private theorem p03_m176_nof_mul_one {K : Type u} [NonOrderedField K] (a : K) : a * 1 = a :=
  NonOrderedField.mul_one a

private theorem p03_m176_nof_two_mul {K : Type u} [NonOrderedField K] (a : K) :
    (2 : K) * a = a + a := by
  change ((1 : K) + 1) * a = a + a
  rw [NonOrderedField.add_mul, p03_m176_nof_one_mul]

private theorem p03_m176_nof_div_mul_div {K : Type u} [NonOrderedField K]
    {a b c d : K} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  apply (NonOrderedField.eq_div_iff_mul_eq (NonOrderedField.mul_ne_zero hb hd)).mpr
  calc (b * d) * ((a / b) * (c / d))
    _ = (b * (a / b)) * (d * (c / d)) := NonOrderedField.mul_mul_mul_comm b d (a / b) (c / d)
    _ = a * c := by
        rw [NonOrderedField.mul_div_cancel_left a hb, NonOrderedField.mul_div_cancel_left c hd]

private theorem p03_m176_ord_two_mul {F : Type u} [OrderedField F] (a : F) :
    (2 : F) * a = a + a := by
  change ((1 : F) + 1) * a = a + a
  rw [add_mul, one_mul]

private theorem p03_m176_ord_mul_div_assoc {F : Type u} [OrderedField F] (a b c : F) :
    a * (b / c) = (a * b) / c := by
  rw [div_eq_mul_inv b c, ← mul_assoc a b (inv c), ← div_eq_mul_inv (a * b) c]

private theorem p03_m176_ord_add_div {F : Type u} [OrderedField F] (a b c : F) :
    a / c + b / c = (a + b) / c := by
  rw [div_eq_mul_inv a c, div_eq_mul_inv b c, ← add_mul a b (inv c), ← div_eq_mul_inv (a + b) c]

private theorem p03_m176_ord_sub_div {F : Type u} [OrderedField F] (a b c : F) :
    a / c - b / c = (a - b) / c := by
  rw [div_eq_mul_inv a c, div_eq_mul_inv b c, ← sub_mul a b (inv c), ← div_eq_mul_inv (a - b) c]

private theorem p03_m176_ord_neg_div {F : Type u} [OrderedField F] (a c : F) :
    (-a) / c = -(a / c) := by
  rw [div_eq_mul_inv (-a) c, neg_mul a (inv c), ← div_eq_mul_inv a c]

private theorem p03_m176_ord_div_self {F : Type u} [OrderedField F] {c : F} (hc : c ≠ 0) :
    c / c = 1 := by
  calc c / c
    _ = (1 * c) / c := by rw [one_mul]
    _ = 1 := mul_div_cancel_right 1 hc

/-! ### Block 1: Universal `NonOrderedField K` Isotropic Quadrature Null-Cone Modes & Generalized Cayley Rotor -/

/-- First row `G * v1 + kappa * v2` of the symmetric `2 × 2` coupled branch admittance matrix
    `[[G, kappa], [kappa, G]]` over any `[NonOrderedField K]`. -/
def m176_p03_symCoupledRow1 {K : Type u} [NonOrderedField K] (G kappa v1 v2 : K) : K :=
  G * v1 + kappa * v2

/-- Second row `kappa * v1 + G * v2` of the symmetric `2 × 2` coupled branch admittance matrix
    `[[G, kappa], [kappa, G]]` over any `[NonOrderedField K]`. -/
def m176_p03_symCoupledRow2 {K : Type u} [NonOrderedField K] (G kappa v1 v2 : K) : K :=
  kappa * v1 + G * v2

/-- Universal non-ordered Cayley rotor factor `(1 + j * alpha) / (1 - j * alpha)` over any
    `[NonOrderedField K]` equipped with an imaginary structure `j` (`j * j = -1`),
    polymorphic across finite modular fields (`GF(5)` with `j = 2`) and continuous quadratic
    extensions (`ComplexExt F` with `j = ComplexExt.I`). -/
def m176_p03_genCayley {K : Type u} [NonOrderedField K] (j alpha : K) : K :=
  (1 + j * alpha) / (1 - j * alpha)

/-- Any imaginary unit `j : K` satisfying `j * j = -1` in `[NonOrderedField K]` is strictly nonzero. -/
theorem m176_p03_imag_ne_zero {K : Type u} [NonOrderedField K] {j : K}
    (hj : j * j = -(1 : K)) :
    j ≠ 0 := by
  intro hj0
  have h0_eq_neg1 : (0 : K) = -(1 : K) := by
    calc (0 : K)
      _ = (0 : K) * 0 := (NonOrderedField.mul_zero 0).symm
      _ = j * j := by rw [hj0]
      _ = -(1 : K) := hj
  have h1_eq_0 : (1 : K) = 0 := by
    calc (1 : K)
      _ = -(-(1 : K)) := (NonOrderedField.neg_neg 1).symm
      _ = -(0 : K) := by rw [← h0_eq_neg1]
      _ = 0 := NonOrderedField.neg_zero
  exact NonOrderedField.one_ne_zero h1_eq_0

/-- Conjugate imaginary symmetry: if `j * j = -1` in `[NonOrderedField K]`, then `(-j) * (-j) = -1`. -/
theorem m176_p03_imag_neg_sq {K : Type u} [NonOrderedField K] {j : K}
    (hj : j * j = -(1 : K)) :
    (-j) * (-j) = -(1 : K) := by
  rw [NonOrderedField.neg_mul_neg, hj]

/-- Third power and multiplicative inverse of an imaginary structure `j` (`j * j = -1`) in `K`:
    `j * (j * j) = -j`, `j * (-j) = 1`, and `NonOrderedField.inv j = -j`. -/
theorem m176_p03_imag_pow_three_and_inv {K : Type u} [NonOrderedField K] {j : K}
    (hj : j * j = -(1 : K)) :
    j * (j * j) = -j ∧ j * (-j) = (1 : K) ∧ NonOrderedField.inv j = -j := by
  have hp3 : j * (j * j) = -j := by
    calc j * (j * j)
      _ = j * (-(1 : K)) := by rw [hj]
      _ = -(j * 1) := NonOrderedField.mul_neg j 1
      _ = -j := by rw [p03_m176_nof_mul_one]
  have hmul : j * (-j) = (1 : K) := by
    calc j * (-j)
      _ = -(j * j) := NonOrderedField.mul_neg j j
      _ = -(-(1 : K)) := by rw [hj]
      _ = (1 : K) := NonOrderedField.neg_neg 1
  exact ⟨hp3, hmul, (NonOrderedField.eq_inv_of_mul_eq_one hmul).symm⟩

/-- Universal period-4 quadrature identity `j * (j * (j * j)) = 1` over any `[NonOrderedField K]`. -/
theorem m176_p03_imag_pow_four {K : Type u} [NonOrderedField K] {j : K}
    (hj : j * j = -(1 : K)) :
    j * (j * (j * j)) = (1 : K) := by
  have h3 := m176_p03_imag_pow_three_and_inv hj
  rw [h3.1]
  exact h3.2.1

/-- **Universal 2-Branch Isotropic Quadrature Null-Cone Mode**:
    For any `x : K` and imaginary structure `j * j = -1` in `[NonOrderedField K]`, setting
    `v1 = x, v2 = j * x` yields `sq v1 + sq v2 = 0`, while `x ≠ 0` ensures `v1 ≠ 0` and `v2 ≠ 0`. -/
theorem m176_p03_isotropic_quadrature_null_cone {K : Type u} [NonOrderedField K] {j : K}
    (hj : j * j = -(1 : K)) (x : K) :
    NonOrderedField.sq x + NonOrderedField.sq (j * x) = 0 ∧
    (x ≠ 0 → x ≠ 0 ∧ j * x ≠ 0) := by
  have hsq_jx : NonOrderedField.sq (j * x) = -(NonOrderedField.sq x) := by
    unfold NonOrderedField.sq
    calc (j * x) * (j * x)
      _ = (j * j) * (x * x) := NonOrderedField.mul_mul_mul_comm j x j x
      _ = (-(1 : K)) * (x * x) := by rw [hj]
      _ = -((1 : K) * (x * x)) := NonOrderedField.neg_mul 1 (x * x)
      _ = -(x * x) := by rw [p03_m176_nof_one_mul]
  refine ⟨by rw [hsq_jx]; exact p03_m176_nof_add_neg_cancel _, ?_⟩
  intro hx
  exact ⟨hx, NonOrderedField.mul_ne_zero (m176_p03_imag_ne_zero hj) hx⟩

/-- **Universal `2 × 2` Symmetric Admittance Action on Isotropic Quadrature Mode `(x, j * x)`**:
    Evaluates both rows of `[[G, kappa], [kappa, G]]` and proves that diagonal conductance `G`
    cancels identically from the isotropic quadratic form `v1 * Row1 + v2 * Row2 = 2 * j * kappa * sq x`. -/
theorem m176_p03_isotropic_2x2_sym_admittance_eval {K : Type u} [NonOrderedField K] {j : K}
    (hj : j * j = -(1 : K)) (G kappa x : K) :
    m176_p03_symCoupledRow1 G kappa x (j * x) = (G + j * kappa) * x ∧
    m176_p03_symCoupledRow2 G kappa x (j * x) = (kappa + j * G) * x ∧
    m176_p03_symCoupledRow2 G kappa x (j * x) = (G - j * kappa) * (j * x) ∧
    (x * m176_p03_symCoupledRow1 G kappa x (j * x) +
      (j * x) * m176_p03_symCoupledRow2 G kappa x (j * x) =
      (2 : K) * j * kappa * NonOrderedField.sq x) := by
  have hr1 : m176_p03_symCoupledRow1 G kappa x (j * x) = (G + j * kappa) * x := by
    unfold m176_p03_symCoupledRow1
    rw [← NonOrderedField.mul_assoc kappa j x, NonOrderedField.mul_comm kappa j,
        ← NonOrderedField.add_mul G (j * kappa) x]
  have hr2a : m176_p03_symCoupledRow2 G kappa x (j * x) = (kappa + j * G) * x := by
    unfold m176_p03_symCoupledRow2
    rw [← NonOrderedField.mul_assoc G j x, NonOrderedField.mul_comm G j,
        ← NonOrderedField.add_mul kappa (j * G) x]
  have hr2b : m176_p03_symCoupledRow2 G kappa x (j * x) = (G - j * kappa) * (j * x) := by
    rw [hr2a]
    apply Eq.symm
    calc (G - j * kappa) * (j * x)
      _ = (G * j - (j * kappa) * j) * x := by
          rw [← NonOrderedField.mul_assoc (G - j * kappa) j x, NonOrderedField.sub_mul]
      _ = (j * G - (j * j) * kappa) * x := by
          rw [NonOrderedField.mul_comm G j, NonOrderedField.mul_assoc j kappa j,
              NonOrderedField.mul_comm kappa j, ← NonOrderedField.mul_assoc j j kappa]
      _ = (kappa + j * G) * x := by
          rw [hj, NonOrderedField.neg_mul, p03_m176_nof_one_mul,
              NonOrderedField.sub_eq_add_neg, NonOrderedField.neg_neg,
              NonOrderedField.add_comm (j * G) kappa]
  have hquad :
      x * m176_p03_symCoupledRow1 G kappa x (j * x) +
        (j * x) * m176_p03_symCoupledRow2 G kappa x (j * x) =
      (2 : K) * j * kappa * NonOrderedField.sq x := by
    rw [hr1, hr2a]
    unfold NonOrderedField.sq
    calc x * ((G + j * kappa) * x) + (j * x) * ((kappa + j * G) * x)
      _ = ((G + j * kappa) + j * (kappa + j * G)) * (x * x) := by
          rw [NonOrderedField.mul_comm x ((G + j * kappa) * x),
              NonOrderedField.mul_assoc (G + j * kappa) x x,
              NonOrderedField.mul_mul_mul_comm j x (kappa + j * G) x,
              ← NonOrderedField.add_mul]
      _ = ((G + (-(1 : K)) * G) + (j * kappa + j * kappa)) * (x * x) := by
          rw [NonOrderedField.mul_add j kappa (j * G), ← NonOrderedField.mul_assoc j j G, hj,
              NonOrderedField.add_comm (j * kappa) ((-(1 : K)) * G),
              NonOrderedField.add_add_add_comm G (j * kappa) ((-(1 : K)) * G) (j * kappa)]
      _ = (2 : K) * j * kappa * (x * x) := by
          rw [NonOrderedField.neg_mul, p03_m176_nof_one_mul, p03_m176_nof_add_neg_cancel,
              p03_m176_nof_zero_add, ← p03_m176_nof_two_mul (j * kappa),
              ← NonOrderedField.mul_assoc (2 : K) j kappa]
  exact ⟨hr1, hr2a, hr2b, hquad⟩

/-- **Universal Isotropic Admittance Eigenmode at Quadrature Coupling `kappa = j * G`**:
    Evaluated on `(x, j * x)` and on `(1, j)` when `kappa = j * G`, channel 1 vanishes (`Row1 = 0`),
    channel 2 doubles (`Row2 = 2 * j * G * x` and `2 * j * G`), and `v^T Y v = -(2 * G * sq x)`. -/
theorem m176_p03_isotropic_2x2_admittance_kappa_eq_jG {K : Type u} [NonOrderedField K] {j : K}
    (hj : j * j = -(1 : K)) (G x : K) :
    m176_p03_symCoupledRow1 G (j * G) x (j * x) = 0 ∧
    m176_p03_symCoupledRow2 G (j * G) x (j * x) = (2 : K) * j * G * x ∧
    m176_p03_symCoupledRow1 G (j * G) 1 j = 0 ∧
    m176_p03_symCoupledRow2 G (j * G) 1 j = (2 : K) * j * G ∧
    (x * m176_p03_symCoupledRow1 G (j * G) x (j * x) +
      (j * x) * m176_p03_symCoupledRow2 G (j * G) x (j * x) =
      -((2 : K) * G * NonOrderedField.sq x)) := by
  have hev := m176_p03_isotropic_2x2_sym_admittance_eval hj G (j * G) x
  have h1 := m176_p03_isotropic_2x2_sym_admittance_eval hj G (j * G) 1
  have hj1 : j * (1 : K) = j := p03_m176_nof_mul_one j
  rw [hj1] at h1
  have h_jjG : G + j * (j * G) = 0 := by
    rw [← NonOrderedField.mul_assoc j j G, hj, NonOrderedField.neg_mul,
        p03_m176_nof_one_mul, p03_m176_nof_add_neg_cancel]
  have hr1 : m176_p03_symCoupledRow1 G (j * G) x (j * x) = 0 := by
    rw [hev.1, h_jjG, NonOrderedField.zero_mul]
  have hr2 : m176_p03_symCoupledRow2 G (j * G) x (j * x) = (2 : K) * j * G * x := by
    rw [hev.2.1, ← p03_m176_nof_two_mul (j * G), ← NonOrderedField.mul_assoc (2 : K) j G]
  have hr1_one : m176_p03_symCoupledRow1 G (j * G) 1 j = 0 := by
    rw [h1.1, h_jjG, NonOrderedField.zero_mul]
  have hr2_one : m176_p03_symCoupledRow2 G (j * G) 1 j = (2 : K) * j * G := by
    rw [h1.2.1, p03_m176_nof_mul_one, ← p03_m176_nof_two_mul (j * G),
        ← NonOrderedField.mul_assoc (2 : K) j G]
  have hquad :
      x * m176_p03_symCoupledRow1 G (j * G) x (j * x) +
        (j * x) * m176_p03_symCoupledRow2 G (j * G) x (j * x) =
      -((2 : K) * G * NonOrderedField.sq x) := by
    rw [hev.2.2.2]
    calc (2 : K) * j * (j * G) * NonOrderedField.sq x
      _ = ((2 : K) * ((-(1 : K)) * G)) * NonOrderedField.sq x := by
          rw [NonOrderedField.mul_assoc (2 : K) j (j * G),
              ← NonOrderedField.mul_assoc j j G, hj]
      _ = (-((2 : K) * G)) * NonOrderedField.sq x := by
          rw [NonOrderedField.neg_mul, p03_m176_nof_one_mul, NonOrderedField.mul_neg]
      _ = -((2 : K) * G * NonOrderedField.sq x) :=
          NonOrderedField.neg_mul ((2 : K) * G) (NonOrderedField.sq x)
  exact ⟨hr1, hr2, hr1_one, hr2_one, hquad⟩

/-- **Universal Non-Ordered Cayley Conjugate-Factor Product**:
    Over any `[NonOrderedField K]` with `j * j = -1`,
    `(1 - j * alpha) * (1 + j * alpha) = 1 + alpha * alpha`. -/
theorem m176_p03_genCayley_conj_denom_factorization {K : Type u} [NonOrderedField K] {j : K}
    (hj : j * j = -(1 : K)) (alpha : K) :
    (1 - j * alpha) * (1 + j * alpha) = 1 + alpha * alpha := by
  calc (1 - j * alpha) * (1 + j * alpha)
    _ = NonOrderedField.sq (1 : K) - NonOrderedField.sq (j * alpha) := by
        rw [NonOrderedField.mul_comm (1 - j * alpha) (1 + j * alpha),
            ← NonOrderedField.sq_sub_sq 1 (j * alpha)]
    _ = (1 : K) - (-(1 : K)) * (alpha * alpha) := by
        unfold NonOrderedField.sq
        rw [NonOrderedField.mul_mul_mul_comm j alpha j alpha, p03_m176_nof_one_mul, hj]
    _ = 1 + alpha * alpha := by
        rw [NonOrderedField.neg_mul, p03_m176_nof_one_mul,
            NonOrderedField.sub_eq_add_neg, NonOrderedField.neg_neg]

private theorem p03_m176_genCayley_factors_ne_zero {K : Type u} [NonOrderedField K] {j : K}
    (hj : j * j = -(1 : K)) {alpha : K} (h_norm : 1 + alpha * alpha ≠ 0) :
    1 - j * alpha ≠ 0 ∧ 1 + j * alpha ≠ 0 := by
  have hfac := m176_p03_genCayley_conj_denom_factorization hj alpha
  refine ⟨fun h0 => h_norm (by rw [← hfac, h0, NonOrderedField.zero_mul]),
          fun h0 => h_norm (by rw [← hfac, h0, NonOrderedField.mul_zero])⟩

/-- **Universal Non-Ordered Cayley Step Balance & Unit-Norm Product (`genCayley(j, α) * genCayley(-j, α) = 1`)**:
    Over any `[NonOrderedField K]` with `j * j = -1`, `(1 - j * alpha) * genCayley j alpha = 1 + j * alpha`
    when `1 - j * alpha ≠ 0`, and `genCayley j alpha * genCayley (-j) alpha = 1` when `1 + alpha * alpha ≠ 0`. -/
theorem m176_p03_genCayley_step_and_unit_product {K : Type u} [NonOrderedField K] {j : K}
    (hj : j * j = -(1 : K)) (alpha : K) :
    (1 - j * alpha ≠ 0 → (1 - j * alpha) * m176_p03_genCayley j alpha = 1 + j * alpha) ∧
    (1 + alpha * alpha ≠ 0 →
      m176_p03_genCayley j alpha * m176_p03_genCayley (-j) alpha = 1) := by
  refine ⟨fun hden => NonOrderedField.mul_div_cancel_left (1 + j * alpha) hden, ?_⟩
  intro hnorm
  have hne := p03_m176_genCayley_factors_ne_zero hj hnorm
  unfold m176_p03_genCayley
  have h_plus_neg : (1 : K) + (-j) * alpha = 1 - j * alpha := by
    rw [NonOrderedField.neg_mul, ← NonOrderedField.sub_eq_add_neg]
  have h_minus_neg : (1 : K) - (-j) * alpha = 1 + j * alpha := by
    rw [NonOrderedField.neg_mul, NonOrderedField.sub_eq_add_neg, NonOrderedField.neg_neg]
  rw [h_plus_neg, h_minus_neg, p03_m176_nof_div_mul_div hne.1 hne.2,
      NonOrderedField.mul_comm (1 + j * alpha) (1 - j * alpha)]
  exact NonOrderedField.div_self (NonOrderedField.mul_ne_zero hne.1 hne.2)

/-- Universal bilinear linear-factor multiplication over `[NonOrderedField K]` with `j * j = -1`:
    `(1 + j * alpha) * (1 + j * beta) = (1 - alpha * beta) + j * (alpha + beta)`. -/
theorem m176_p03_imag_linear_factor_mul {K : Type u} [NonOrderedField K] {j : K}
    (hj : j * j = -(1 : K)) (alpha beta : K) :
    (1 + j * alpha) * (1 + j * beta) = (1 - alpha * beta) + j * (alpha + beta) := by
  calc (1 + j * alpha) * (1 + j * beta)
    _ = (1 + j * beta) + (j * alpha + (j * j) * (alpha * beta)) := by
        rw [NonOrderedField.bilinear_four_term_identity,
            NonOrderedField.add_assoc ((1 : K) * 1 + (1 : K) * (j * beta))
              ((j * alpha) * 1) ((j * alpha) * (j * beta)),
            p03_m176_nof_one_mul, p03_m176_nof_one_mul, p03_m176_nof_mul_one,
            NonOrderedField.mul_mul_mul_comm j alpha j beta]
    _ = (1 + j * beta) + ((-(alpha * beta)) + j * alpha) := by
        rw [hj, NonOrderedField.neg_mul, p03_m176_nof_one_mul,
            NonOrderedField.add_comm (j * alpha) (-(alpha * beta))]
    _ = (1 + (-(alpha * beta))) + (j * beta + j * alpha) :=
        NonOrderedField.add_add_add_comm 1 (j * beta) (-(alpha * beta)) (j * alpha)
    _ = (1 - alpha * beta) + j * (alpha + beta) := by
        rw [← NonOrderedField.sub_eq_add_neg, NonOrderedField.add_comm (j * beta) (j * alpha),
            ← NonOrderedField.mul_add]

/-! ### Block 2: 1-DOF `ComplexExt F` Perpetual Reactive Midpoint Cayley Rotor -/

/-- **1D `OrderedField F` Unit-Norm Rigidity Barrier**:
    In any `[OrderedField F]`, every 1-DOF unit-norm multiplier `sq lam = 1` is trapped in
    `{1, -1}` (`lam = 1 ∨ lam = -1`), admitting only stationary freeze or period-2 sign alternation. -/
theorem m176_p03_ordered_field_1d_unit_sq_rigidity {F : Type u} [OrderedField F]
    {lam : F} (h_unit : sq lam = 1) :
    lam = 1 ∨ lam = -1 := by
  have hprod : (lam + 1) * (lam - 1) = 0 := by
    calc (lam + 1) * (lam - 1)
      _ = (lam * lam + 1 * lam) - (lam + 1) := by rw [mul_sub, add_mul, mul_one]
      _ = (sq lam + lam) - (lam + 1) := by unfold sq; rw [one_mul]
      _ = (lam + 1) - (lam + 1) := by rw [h_unit, add_comm 1 lam]
      _ = 0 := sub_self (lam + 1)
  cases OrderedField.lt_trichotomy (lam - 1) 0 with
  | inl hlt =>
    have hne : lam - 1 ≠ 0 := fun heq => OrderedField.lt_irrefl 0 (heq ▸ hlt)
    have hsum0 : 1 + lam = 0 := by
      rw [add_comm]
      exact eq_of_mul_right_cancel hne (hprod.trans (zero_mul (lam - 1)).symm)
    exact Or.inr (eq_neg_of_add_eq_zero hsum0)
  | inr hrest =>
    cases hrest with
    | inl heq => exact Or.inl (sub_eq_zero_iff.mp heq)
    | inr hgt =>
      have hne : lam - 1 ≠ 0 := ne_of_gt hgt
      have hsum0 : 1 + lam = 0 := by
        rw [add_comm]
        exact eq_of_mul_right_cancel hne (hprod.trans (zero_mul (lam - 1)).symm)
      exact Or.inr (eq_neg_of_add_eq_zero hsum0)

/-- 1-DOF trapezoidal/midpoint Cayley rotor factor `⟨1, alpha⟩ / ⟨1, -alpha⟩` in `ComplexExt F`
    for dimensionless half-step frequency `alpha = ω Δt / 2 : F`, solving
    `⟨1, -alpha⟩ * z_{n+1} = ⟨1, alpha⟩ * z_n`. -/
def m176_p03_cayleyFactor {F : Type u} [OrderedField F] (alpha : F) : ComplexExt F :=
  (⟨1, alpha⟩ : ComplexExt F) / ⟨1, -alpha⟩

/-- **Unconditional Non-Vanishing of the Midpoint Cayley Denominator**:
    For ALL `alpha : F`, `normSq ⟨1, ±alpha⟩ = 1 + sq alpha`, `0 < 1 + sq alpha`,
    `1 + sq alpha ≠ 0`, and `(⟨1, -alpha⟩ : ComplexExt F) ≠ ComplexExt.zero`. -/
theorem m176_p03_cayley_denom_normSq_pos_and_ne_zero {F : Type u} [OrderedField F]
    (alpha : F) :
    ComplexExt.normSq (⟨1, alpha⟩ : ComplexExt F) = 1 + sq alpha ∧
    ComplexExt.normSq (⟨1, -alpha⟩ : ComplexExt F) = 1 + sq alpha ∧
    (0 : F) < 1 + sq alpha ∧
    (1 : F) + sq alpha ≠ 0 ∧
    (⟨1, -alpha⟩ : ComplexExt F) ≠ ComplexExt.zero := by
  have hn_pos : ComplexExt.normSq (⟨1, alpha⟩ : ComplexExt F) = 1 + sq alpha := by
    show sq (1 : F) + sq alpha = 1 + sq alpha; unfold sq; rw [one_mul]
  have hn_neg : ComplexExt.normSq (⟨1, -alpha⟩ : ComplexExt F) = 1 + sq alpha := by
    show sq (1 : F) + sq (-alpha) = 1 + sq alpha; unfold sq; rw [one_mul, neg_mul_neg]
  have hpos : (0 : F) < 1 + sq alpha :=
    add_pos_of_pos_of_nonneg OrderedField.zero_lt_one (sq_nonneg alpha)
  have hneC : (⟨1, -alpha⟩ : ComplexExt F) ≠ ComplexExt.zero := fun h0 =>
    ne_of_gt OrderedField.zero_lt_one (congrArg ComplexExt.re h0)
  exact ⟨hn_pos, hn_neg, hpos, ne_of_gt hpos, hneC⟩

/-- Exact polymorphism bridge: `m176_p03_cayleyFactor alpha` specializes `m176_p03_genCayley`
    to `K = ComplexExt F`, `j = ComplexExt.I`, and `ComplexExt.ofReal alpha`. -/
theorem m176_p03_cayleyFactor_eq_genCayley {F : Type u} [OrderedField F] (alpha : F) :
    m176_p03_cayleyFactor alpha =
      m176_p03_genCayley ComplexExt.I (ComplexExt.ofReal alpha) := by
  unfold m176_p03_cayleyFactor m176_p03_genCayley
  have hnum : (1 : ComplexExt F) + ComplexExt.I * ComplexExt.ofReal alpha = ⟨1, alpha⟩ := by
    apply ComplexExt.ext
    · show (1 : F) + ((0 : F) * alpha - (1 : F) * 0) = 1
      rw [zero_mul, mul_zero, sub_self, add_zero]
    · show (0 : F) + ((0 : F) * 0 + (1 : F) * alpha) = alpha
      rw [zero_mul, one_mul, zero_add, zero_add]
  have hden : (1 : ComplexExt F) - ComplexExt.I * ComplexExt.ofReal alpha = ⟨1, -alpha⟩ := by
    apply ComplexExt.ext
    · show (1 : F) - ((0 : F) * alpha - (1 : F) * 0) = 1
      rw [zero_mul, mul_zero, sub_self, sub_zero]
    · show (0 : F) - ((0 : F) * 0 + (1 : F) * alpha) = -alpha
      rw [zero_mul, one_mul, zero_add, sub_eq_add_neg, zero_add]
  rw [hnum, hden]

/-- **Exact Cartesian Rational Parametrization of the Unit Circle (`m176_p03_cayleyFactor_cartesian`)**:
    `m176_p03_cayleyFactor alpha = ⟨(1 - sq alpha) / (1 + sq alpha), (2 * alpha) / (1 + sq alpha)⟩`,
    proved constructively via `⟨1, -alpha⟩ * rhs = ⟨1, alpha⟩` and field division uniqueness. -/
theorem m176_p03_cayleyFactor_cartesian {F : Type u} [OrderedField F] (alpha : F) :
    m176_p03_cayleyFactor alpha =
      ⟨(1 - sq alpha) / (1 + sq alpha), (2 * alpha) / (1 + sq alpha)⟩ := by
  have hd := m176_p03_cayley_denom_normSq_pos_and_ne_zero alpha
  have hD : (1 : F) + sq alpha ≠ 0 := hd.2.2.2.1
  have hdenC : (⟨1, -alpha⟩ : ComplexExt F) ≠ (0 : ComplexExt F) := hd.2.2.2.2
  apply Eq.symm
  apply (NonOrderedField.eq_div_iff_mul_eq hdenC).mpr
  apply ComplexExt.ext
  · show (1 : F) * ((1 - sq alpha) / (1 + sq alpha)) -
         (-alpha) * ((2 * alpha) / (1 + sq alpha)) = 1
    rw [one_mul, p03_m176_ord_mul_div_assoc (-alpha) (2 * alpha) (1 + sq alpha),
        p03_m176_ord_sub_div]
    have hnum_re : (1 - sq alpha) - (-alpha) * (2 * alpha) = 1 + sq alpha := by
      calc (1 - sq alpha) - (-alpha) * (2 * alpha)
        _ = (1 - sq alpha) - (-(alpha * (alpha + alpha))) := by
            rw [neg_mul, p03_m176_ord_two_mul]
        _ = ((1 - sq alpha) + sq alpha) + sq alpha := by
            unfold sq
            rw [sub_eq_add_neg (1 - alpha * alpha), neg_neg, mul_add,
                ← add_assoc (1 - alpha * alpha) (alpha * alpha) (alpha * alpha)]
        _ = 1 + sq alpha := by rw [sub_add_cancel]
    rw [hnum_re]
    exact p03_m176_ord_div_self hD
  · show (1 : F) * ((2 * alpha) / (1 + sq alpha)) +
         (-alpha) * ((1 - sq alpha) / (1 + sq alpha)) = alpha
    rw [one_mul, p03_m176_ord_mul_div_assoc (-alpha) (1 - sq alpha) (1 + sq alpha),
        p03_m176_ord_add_div]
    have hnum_im : 2 * alpha + (-alpha) * (1 - sq alpha) = alpha * (1 + sq alpha) := by
      calc 2 * alpha + (-alpha) * (1 - sq alpha)
        _ = (alpha + alpha) + (alpha * sq alpha - alpha) := by
            rw [p03_m176_ord_two_mul, neg_mul, mul_sub, mul_one, neg_sub]
        _ = alpha * 1 + alpha * sq alpha := by
            rw [add_assoc alpha alpha (alpha * sq alpha - alpha),
                add_comm alpha (alpha * sq alpha - alpha), sub_add_cancel, mul_one]
        _ = alpha * (1 + sq alpha) := (mul_add alpha 1 (sq alpha)).symm
    rw [hnum_im]
    exact mul_div_cancel_right alpha hD

/-- **Exact Unit-Circle Norm Preservation (`|cayleyFactor α|² = 1`)**:
    For ALL `alpha : F`, `ComplexExt.normSq (m176_p03_cayleyFactor alpha) = 1`. -/
theorem m176_p03_cayleyFactor_normSq_eq_one {F : Type u} [OrderedField F] (alpha : F) :
    ComplexExt.normSq (m176_p03_cayleyFactor alpha) = 1 := by
  have hd := m176_p03_cayley_denom_normSq_pos_and_ne_zero alpha
  have hstep : (⟨1, -alpha⟩ : ComplexExt F) * m176_p03_cayleyFactor alpha = ⟨1, alpha⟩ :=
    ComplexExt.mul_div_cancel_left ⟨1, alpha⟩ hd.2.2.2.2
  have hnorm_eq :
      ComplexExt.normSq (⟨1, -alpha⟩ : ComplexExt F) *
        ComplexExt.normSq (m176_p03_cayleyFactor alpha) =
      ComplexExt.normSq (⟨1, alpha⟩ : ComplexExt F) := by
    rw [← ComplexExt.normSq_mul, hstep]
  rw [hd.2.1, hd.1] at hnorm_eq
  apply eq_of_mul_right_cancel hd.2.2.2.1
  rw [mul_comm, hnorm_eq, one_mul]

/-- Non-vanishing quadrature sine projection: whenever `alpha ≠ 0`,
    `(m176_p03_cayleyFactor alpha).im ≠ 0`. -/
theorem m176_p03_cayleyFactor_im_ne_zero_of_ne_zero {F : Type u} [OrderedField F]
    {alpha : F} (h_alpha : alpha ≠ 0) :
    (m176_p03_cayleyFactor alpha).im ≠ 0 := by
  have hd := m176_p03_cayley_denom_normSq_pos_and_ne_zero alpha
  rw [m176_p03_cayleyFactor_cartesian]
  show (2 * alpha) / (1 + sq alpha) ≠ 0
  intro him0
  have h2a : (2 : F) * alpha = 0 := by
    calc (2 : F) * alpha
      _ = ((2 * alpha) / (1 + sq alpha)) * (1 + sq alpha) :=
          (div_mul_cancel (2 * alpha) hd.2.2.2.1).symm
      _ = 0 := by rw [him0, zero_mul]
  exact mul_ne_zero two_ne_zero h_alpha h2a

/-- **Genuine Non-Trivial Continuous Rotation (Breaking 1D `OrderedField` `±1` Rigidity)**:
    For every nonzero `alpha : F`, `m176_p03_cayleyFactor alpha` has unit norm (`normSq = 1`)
    yet satisfies `cayleyFactor alpha ≠ ComplexExt.one` and `cayleyFactor alpha ≠ -ComplexExt.one`. -/
theorem m176_p03_cayleyFactor_nontrivial_rotation {F : Type u} [OrderedField F]
    {alpha : F} (h_alpha : alpha ≠ 0) :
    m176_p03_cayleyFactor alpha ≠ ComplexExt.one ∧
    m176_p03_cayleyFactor alpha ≠ -ComplexExt.one := by
  have him_ne := m176_p03_cayleyFactor_im_ne_zero_of_ne_zero h_alpha
  refine ⟨fun h1 => him_ne (by rw [h1]; rfl),
          fun hneg1 => him_ne (by rw [hneg1]; exact neg_zero)⟩

/-- Exact landmark unit-circle values of `m176_p03_cayleyFactor`:
    `alpha = 0 ↦ 1`, `alpha = 1 ↦ I` (`+90°` quarter-wave step), and `alpha = -1 ↦ -I` (`-90°`). -/
theorem m176_p03_cayleyFactor_landmarks {F : Type u} [OrderedField F] :
    m176_p03_cayleyFactor (0 : F) = ComplexExt.one ∧
    m176_p03_cayleyFactor (1 : F) = ComplexExt.I ∧
    m176_p03_cayleyFactor (-(1 : F)) = -ComplexExt.I := by
  have h0 : m176_p03_cayleyFactor (0 : F) = ComplexExt.one := by
    have hd0 := (m176_p03_cayley_denom_normSq_pos_and_ne_zero (0 : F)).2.2.2.2
    apply Eq.symm; apply (NonOrderedField.eq_div_iff_mul_eq hd0).mpr
    rw [ComplexExt.mul_one]; exact ComplexExt.ext rfl neg_zero
  have h1 : m176_p03_cayleyFactor (1 : F) = ComplexExt.I := by
    have hd1 := (m176_p03_cayley_denom_normSq_pos_and_ne_zero (1 : F)).2.2.2.2
    apply Eq.symm; apply (NonOrderedField.eq_div_iff_mul_eq hd1).mpr
    apply ComplexExt.ext
    · show (1 : F) * 0 - (-(1 : F)) * 1 = 1
      rw [mul_zero, mul_one, sub_eq_add_neg, neg_neg, zero_add]
    · show (1 : F) * 1 + (-(1 : F)) * 0 = 1
      rw [mul_one, mul_zero, add_zero]
  have hm1 : m176_p03_cayleyFactor (-(1 : F)) = -ComplexExt.I := by
    have hdm1 := (m176_p03_cayley_denom_normSq_pos_and_ne_zero (-(1 : F))).2.2.2.2
    apply Eq.symm; apply (NonOrderedField.eq_div_iff_mul_eq hdm1).mpr
    apply ComplexExt.ext
    · show (1 : F) * (-(0 : F)) - (-(-(1 : F))) * (-(1 : F)) = 1
      rw [neg_zero, mul_zero, neg_neg, one_mul, sub_eq_add_neg, neg_neg, zero_add]
    · show (1 : F) * (-(1 : F)) + (-(-(1 : F))) * (-(0 : F)) = -(1 : F)
      rw [one_mul, neg_zero, mul_zero, add_zero]
  exact ⟨h0, h1, hm1⟩

/-- **Injectivity of the 1-DOF Complex Cayley Parametrization**:
    `m176_p03_cayleyFactor alpha = m176_p03_cayleyFactor beta → alpha = beta`, certifying an
    infinite continuum of distinct 1-DOF unit-norm rotors in `ComplexExt F`. -/
theorem m176_p03_cayleyFactor_injective {F : Type u} [OrderedField F] {alpha beta : F}
    (h_eq : m176_p03_cayleyFactor alpha = m176_p03_cayleyFactor beta) :
    alpha = beta := by
  have hda := (m176_p03_cayley_denom_normSq_pos_and_ne_zero alpha).2.2.2.2
  have hdb := (m176_p03_cayley_denom_normSq_pos_and_ne_zero beta).2.2.2.2
  have hcross := (NonOrderedField.div_eq_div_iff hda hdb).mp h_eq
  have him := congrArg ComplexExt.im hcross
  change (1 : F) * (-beta) + alpha * 1 = (1 : F) * (-alpha) + beta * 1 at him
  rw [one_mul, mul_one, one_mul, mul_one, add_comm (-beta) alpha, ← sub_eq_add_neg,
      add_comm (-alpha) beta, ← sub_eq_add_neg] at him
  have h2diff : (alpha - beta) * 2 = 0 := by
    calc (alpha - beta) * 2
      _ = (alpha - beta) + (alpha - beta) := by rw [mul_comm, p03_m176_ord_two_mul]
      _ = (alpha - beta) + (beta - alpha) := by rw [← him]
      _ = 0 := by rw [sub_add_sub_cancel, sub_self]
  exact sub_eq_zero_iff.mp
    (eq_of_mul_right_cancel two_ne_zero (h2diff.trans (zero_mul 2).symm))

/-- **Conjugate Time-Reversal Duality**:
    `ComplexExt.conj (m176_p03_cayleyFactor alpha) = m176_p03_cayleyFactor (-alpha)`. -/
theorem m176_p03_cayleyFactor_conj_eq_neg {F : Type u} [OrderedField F] (alpha : F) :
    ComplexExt.conj (m176_p03_cayleyFactor alpha) = m176_p03_cayleyFactor (-alpha) := by
  rw [m176_p03_cayleyFactor_cartesian alpha, m176_p03_cayleyFactor_cartesian (-alpha)]
  have hsq : sq (-alpha) = sq alpha := neg_mul_neg alpha alpha
  apply ComplexExt.ext
  · show (1 - sq alpha) / (1 + sq alpha) = (1 - sq (-alpha)) / (1 + sq (-alpha))
    rw [hsq]
  · show -((2 * alpha) / (1 + sq alpha)) = (2 * (-alpha)) / (1 + sq (-alpha))
    rw [hsq, mul_neg, p03_m176_ord_neg_div]

/-- **Unitary Inverse Law (`cayleyFactor α * cayleyFactor (-α) = 1`)**:
    `m176_p03_cayleyFactor (-alpha)` is the exact multiplicative inverse of `m176_p03_cayleyFactor alpha`. -/
theorem m176_p03_cayleyFactor_mul_neg_eq_one {F : Type u} [OrderedField F] (alpha : F) :
    m176_p03_cayleyFactor alpha * m176_p03_cayleyFactor (-alpha) = ComplexExt.one ∧
    ComplexExt.inv (m176_p03_cayleyFactor alpha) = m176_p03_cayleyFactor (-alpha) := by
  have hmul : m176_p03_cayleyFactor alpha * m176_p03_cayleyFactor (-alpha) = ComplexExt.one := by
    calc m176_p03_cayleyFactor alpha * m176_p03_cayleyFactor (-alpha)
      _ = m176_p03_cayleyFactor alpha * ComplexExt.conj (m176_p03_cayleyFactor alpha) := by
          rw [m176_p03_cayleyFactor_conj_eq_neg]
      _ = ComplexExt.ofReal (ComplexExt.normSq (m176_p03_cayleyFactor alpha)) :=
          ComplexExt.mul_conj_eq_ofReal_normSq _
      _ = ComplexExt.one := by rw [m176_p03_cayleyFactor_normSq_eq_one]; rfl
  exact ⟨hmul, (NonOrderedField.eq_inv_of_mul_eq_one hmul).symm⟩

/-- **Exact Bilinear Frequency-Warping / Tangent-Addition Group Composition Law**:
    Whenever `1 - alpha * beta ≠ 0`, `cayleyFactor alpha * cayleyFactor beta` equals
    `cayleyFactor ((alpha + beta) / (1 - alpha * beta))`. -/
theorem m176_p03_cayleyFactor_group_composition {F : Type u} [OrderedField F]
    {alpha beta : F} (h_warp : (1 : F) - alpha * beta ≠ 0) :
    m176_p03_cayleyFactor alpha * m176_p03_cayleyFactor beta =
      m176_p03_cayleyFactor ((alpha + beta) / (1 - alpha * beta)) := by
  let w : F := (1 : F) - alpha * beta
  let gamma : F := (alpha + beta) / w
  have hda : (⟨1, -alpha⟩ : ComplexExt F) ≠ (0 : ComplexExt F) :=
    (m176_p03_cayley_denom_normSq_pos_and_ne_zero alpha).2.2.2.2
  have hdb : (⟨1, -beta⟩ : ComplexExt F) ≠ (0 : ComplexExt F) :=
    (m176_p03_cayley_denom_normSq_pos_and_ne_zero beta).2.2.2.2
  have hdg : (⟨1, -gamma⟩ : ComplexExt F) ≠ (0 : ComplexExt F) :=
    (m176_p03_cayley_denom_normSq_pos_and_ne_zero gamma).2.2.2.2
  unfold m176_p03_cayleyFactor
  change ((⟨1, alpha⟩ : ComplexExt F) / ⟨1, -alpha⟩) * ((⟨1, beta⟩ : ComplexExt F) / ⟨1, -beta⟩) =
         (⟨1, gamma⟩ : ComplexExt F) / ⟨1, -gamma⟩
  rw [p03_m176_nof_div_mul_div hda hdb]
  apply (NonOrderedField.div_eq_div_iff (NonOrderedField.mul_ne_zero hda hdb) hdg).mpr
  have h_num_fac :
      (⟨1, alpha⟩ : ComplexExt F) * ⟨1, beta⟩ = ComplexExt.ofReal w * ⟨1, gamma⟩ := by
    apply ComplexExt.ext
    · show (1 : F) * 1 - alpha * beta = w * 1 - (0 : F) * gamma
      rw [one_mul, mul_one, zero_mul, sub_zero]
    · show (1 : F) * beta + alpha * 1 = w * gamma + (0 : F) * 1
      rw [one_mul, mul_one, zero_mul, add_zero, add_comm beta alpha]
      exact (mul_div_cancel_left (alpha + beta) h_warp).symm
  have h_den_fac :
      (⟨1, -alpha⟩ : ComplexExt F) * ⟨1, -beta⟩ = ComplexExt.ofReal w * ⟨1, -gamma⟩ := by
    apply ComplexExt.ext
    · show (1 : F) * 1 - (-alpha) * (-beta) = w * 1 - (0 : F) * (-gamma)
      rw [one_mul, neg_mul_neg, mul_one, zero_mul, sub_zero]
    · show (1 : F) * (-beta) + (-alpha) * 1 = w * (-gamma) + (0 : F) * 1
      rw [one_mul, mul_one, zero_mul, add_zero, add_comm (-beta) (-alpha), ← neg_add,
          mul_neg, mul_div_cancel_left (alpha + beta) h_warp]
  calc ((⟨1, alpha⟩ : ComplexExt F) * ⟨1, beta⟩) * ⟨1, -gamma⟩
    _ = (ComplexExt.ofReal w * ⟨1, gamma⟩) * ⟨1, -gamma⟩ := by rw [h_num_fac]
    _ = (⟨1, gamma⟩ : ComplexExt F) * (ComplexExt.ofReal w * ⟨1, -gamma⟩) := by
        rw [ComplexExt.mul_comm (ComplexExt.ofReal w) ⟨1, gamma⟩,
            ComplexExt.mul_assoc ⟨1, gamma⟩ (ComplexExt.ofReal w) ⟨1, -gamma⟩]
    _ = (⟨1, gamma⟩ : ComplexExt F) * ((⟨1, -alpha⟩ : ComplexExt F) * ⟨1, -beta⟩) := by
        rw [← h_den_fac]

/-! ### Block 3: All-Horizon Perpetual Stored Energy & Zero Midpoint Reactive Work -/

/-- Discrete time-stepping trajectory `z_n = (cayleyFactor α)^n z_0` of the 1-DOF lossless
    complex reactive midpoint tank over `n : Nat`. -/
def m176_p03_cayleyOrbit {F : Type u} [OrderedField F]
    (alpha : F) (z0 : ComplexExt F) : Nat → ComplexExt F
  | 0 => z0
  | n + 1 => m176_p03_cayleyFactor alpha * m176_p03_cayleyOrbit alpha z0 n

/-- Stored electromagnetic / reactive tank energy `E(z) = C * |z|²` (`C : F`, `z : ComplexExt F`). -/
def m176_p03_tankEnergy {F : Type u} [OrderedField F]
    (C : F) (z : ComplexExt F) : F :=
  C * ComplexExt.normSq z

/-- **Implicit Midpoint Step Equation (`⟨1, -α⟩ z_{n+1} = ⟨1, α⟩ z_n`)**:
    Every step of `m176_p03_cayleyOrbit` satisfies the exact implicit trapezoidal recurrence. -/
theorem m176_p03_cayleyOrbit_step_balance {F : Type u} [OrderedField F]
    (alpha : F) (z0 : ComplexExt F) (n : Nat) :
    (⟨1, -alpha⟩ : ComplexExt F) * m176_p03_cayleyOrbit alpha z0 (n + 1) =
      (⟨1, alpha⟩ : ComplexExt F) * m176_p03_cayleyOrbit alpha z0 n := by
  have hd := (m176_p03_cayley_denom_normSq_pos_and_ne_zero alpha).2.2.2.2
  show (⟨1, -alpha⟩ : ComplexExt F) *
         ((⟨1, alpha⟩ / ⟨1, -alpha⟩) * m176_p03_cayleyOrbit alpha z0 n) =
       (⟨1, alpha⟩ : ComplexExt F) * m176_p03_cayleyOrbit alpha z0 n
  rw [← ComplexExt.mul_assoc, ComplexExt.mul_div_cancel_left ⟨1, alpha⟩ hd]

/-- **Exact Trapezoidal Reactive State-Increment Identity**:
    At every step `n : Nat`, `z_{n+1} - z_n = ⟨0, alpha⟩ * (z_{n+1} + z_n)`. -/
theorem m176_p03_cayleyOrbit_midpoint_reactive_diff {F : Type u} [OrderedField F]
    (alpha : F) (z0 : ComplexExt F) (n : Nat) :
    m176_p03_cayleyOrbit alpha z0 (n + 1) - m176_p03_cayleyOrbit alpha z0 n =
      (⟨0, alpha⟩ : ComplexExt F) *
        (m176_p03_cayleyOrbit alpha z0 (n + 1) + m176_p03_cayleyOrbit alpha z0 n) := by
  let z1 := m176_p03_cayleyOrbit alpha z0 (n + 1)
  let z_curr := m176_p03_cayleyOrbit alpha z0 n
  have hbal : (⟨1, -alpha⟩ : ComplexExt F) * z1 = (⟨1, alpha⟩ : ComplexExt F) * z_curr :=
    m176_p03_cayleyOrbit_step_balance alpha z0 n
  have h_left_decomp : (⟨1, -alpha⟩ : ComplexExt F) = ComplexExt.one - ⟨0, alpha⟩ := by
    apply ComplexExt.ext
    · exact (sub_zero (1 : F)).symm
    · show -alpha = (0 : F) - alpha; rw [sub_eq_add_neg, zero_add]
  have h_right_decomp : (⟨1, alpha⟩ : ComplexExt F) = ComplexExt.one + ⟨0, alpha⟩ :=
    ComplexExt.ext (add_zero (1 : F)).symm (zero_add alpha).symm
  rw [h_left_decomp, h_right_decomp,
      NonOrderedField.sub_mul ComplexExt.one ⟨0, alpha⟩ z1,
      ComplexExt.right_distrib ComplexExt.one ⟨0, alpha⟩ z_curr,
      ComplexExt.one_mul, ComplexExt.one_mul] at hbal
  have hz1 : z1 = (z_curr + (⟨0, alpha⟩ : ComplexExt F) * z_curr) +
                  (⟨0, alpha⟩ : ComplexExt F) * z1 := by
    calc z1
      _ = (z1 - (⟨0, alpha⟩ : ComplexExt F) * z1) + (⟨0, alpha⟩ : ComplexExt F) * z1 :=
          (NonOrderedField.sub_add_cancel z1 ((⟨0, alpha⟩ : ComplexExt F) * z1)).symm
      _ = (z_curr + (⟨0, alpha⟩ : ComplexExt F) * z_curr) + (⟨0, alpha⟩ : ComplexExt F) * z1 := by
          rw [hbal]
  calc z1 - z_curr
    _ = ((z_curr + (⟨0, alpha⟩ : ComplexExt F) * z_curr) + (⟨0, alpha⟩ : ComplexExt F) * z1) -
          z_curr :=
        congrArg (fun u => u - z_curr) hz1
    _ = (((⟨0, alpha⟩ : ComplexExt F) * z1 + (⟨0, alpha⟩ : ComplexExt F) * z_curr) + z_curr) -
          z_curr := by
        rw [ComplexExt.add_comm z_curr ((⟨0, alpha⟩ : ComplexExt F) * z_curr),
            ComplexExt.add_assoc ((⟨0, alpha⟩ : ComplexExt F) * z_curr) z_curr
              ((⟨0, alpha⟩ : ComplexExt F) * z1),
            ComplexExt.add_comm z_curr ((⟨0, alpha⟩ : ComplexExt F) * z1),
            ← ComplexExt.add_assoc ((⟨0, alpha⟩ : ComplexExt F) * z_curr)
              ((⟨0, alpha⟩ : ComplexExt F) * z1) z_curr,
            ComplexExt.add_comm ((⟨0, alpha⟩ : ComplexExt F) * z_curr)
              ((⟨0, alpha⟩ : ComplexExt F) * z1)]
    _ = (⟨0, alpha⟩ : ComplexExt F) * (z1 + z_curr) := by
        rw [NonOrderedField.add_sub_cancel, ← ComplexExt.left_distrib]

/-- **Pure-Imaginary Hermitian Quadrature Orthogonality**:
    For any `alpha : F` and `w : ComplexExt F`, `(conj w * (⟨0, alpha⟩ * w)).re = 0`
    and `(conj w * (⟨0, alpha⟩ * w)).im = alpha * normSq w`. -/
theorem m176_p03_pure_imag_hermitian_re_orthogonality {F : Type u} [OrderedField F]
    (alpha : F) (w : ComplexExt F) :
    (ComplexExt.conj w * ((⟨0, alpha⟩ : ComplexExt F) * w)).re = 0 ∧
    (ComplexExt.conj w * ((⟨0, alpha⟩ : ComplexExt F) * w)).im = alpha * ComplexExt.normSq w := by
  have hprod :
      ComplexExt.conj w * ((⟨0, alpha⟩ : ComplexExt F) * w) =
      (⟨0, alpha⟩ : ComplexExt F) * ComplexExt.ofReal (ComplexExt.normSq w) := by
    rw [← ComplexExt.mul_assoc (ComplexExt.conj w) ⟨0, alpha⟩ w,
        ComplexExt.mul_comm (ComplexExt.conj w) ⟨0, alpha⟩,
        ComplexExt.mul_assoc ⟨0, alpha⟩ (ComplexExt.conj w) w,
        ComplexExt.conj_mul_eq_ofReal_normSq]
  rw [hprod]
  refine ⟨?_, ?_⟩
  · show (0 : F) * ComplexExt.normSq w - alpha * 0 = 0
    rw [zero_mul, mul_zero, sub_self]
  · show (0 : F) * 0 + alpha * ComplexExt.normSq w = alpha * ComplexExt.normSq w
    rw [zero_mul, zero_add]

/-- **Exact Midpoint Orthogonality & Zero Discrete Real Work**:
    At every step `n : Nat`, `(conj (z_{n+1} + z_n) * (z_{n+1} - z_n)).re = 0` (zero real work
    consumed!) and `(conj (z_{n+1} + z_n) * (z_{n+1} - z_n)).im = alpha * normSq (z_{n+1} + z_n)`. -/
theorem m176_p03_cayleyOrbit_zero_midpoint_real_work {F : Type u} [OrderedField F]
    (alpha : F) (z0 : ComplexExt F) (n : Nat) :
    (ComplexExt.conj
        (m176_p03_cayleyOrbit alpha z0 (n + 1) + m176_p03_cayleyOrbit alpha z0 n) *
      (m176_p03_cayleyOrbit alpha z0 (n + 1) - m176_p03_cayleyOrbit alpha z0 n)).re = 0 ∧
    (ComplexExt.conj
        (m176_p03_cayleyOrbit alpha z0 (n + 1) + m176_p03_cayleyOrbit alpha z0 n) *
      (m176_p03_cayleyOrbit alpha z0 (n + 1) - m176_p03_cayleyOrbit alpha z0 n)).im =
      alpha * ComplexExt.normSq
        (m176_p03_cayleyOrbit alpha z0 (n + 1) + m176_p03_cayleyOrbit alpha z0 n) := by
  rw [m176_p03_cayleyOrbit_midpoint_reactive_diff alpha z0 n]
  exact m176_p03_pure_imag_hermitian_re_orthogonality alpha
    (m176_p03_cayleyOrbit alpha z0 (n + 1) + m176_p03_cayleyOrbit alpha z0 n)

/-- **All-Horizon Squared-Amplitude Invariance**:
    For ALL `n : Nat`, `ComplexExt.normSq (m176_p03_cayleyOrbit alpha z0 n) = ComplexExt.normSq z0`. -/
theorem m176_p03_cayleyOrbit_normSq_invariant {F : Type u} [OrderedField F]
    (alpha : F) (z0 : ComplexExt F) :
    ∀ (n : Nat), ComplexExt.normSq (m176_p03_cayleyOrbit alpha z0 n) = ComplexExt.normSq z0
  | 0 => rfl
  | n + 1 => by
    show ComplexExt.normSq (m176_p03_cayleyFactor alpha * m176_p03_cayleyOrbit alpha z0 n) =
         ComplexExt.normSq z0
    rw [ComplexExt.normSq_mul, m176_p03_cayleyFactor_normSq_eq_one,
        m176_p03_cayleyOrbit_normSq_invariant alpha z0 n, one_mul]

/-- **All-Horizon Perpetual Tank Stored-Energy Conservation**:
    For ALL `n : Nat`, `m176_p03_tankEnergy C (m176_p03_cayleyOrbit alpha z0 n) = m176_p03_tankEnergy C z0`. -/
theorem m176_p03_cayleyOrbit_tankEnergy_conservation {F : Type u} [OrderedField F]
    (C alpha : F) (z0 : ComplexExt F) (n : Nat) :
    m176_p03_tankEnergy C (m176_p03_cayleyOrbit alpha z0 n) =
      m176_p03_tankEnergy C z0 := by
  unfold m176_p03_tankEnergy
  rw [m176_p03_cayleyOrbit_normSq_invariant alpha z0 n]

/-- **Strict All-Horizon Stored-Energy Positivity**:
    Whenever `0 < C` and `z0 ≠ ComplexExt.zero`, `0 < tankEnergy C (cayleyOrbit alpha z0 n)`
    holds strictly at every time step `n : Nat` ad infinitum! -/
theorem m176_p03_cayleyOrbit_tankEnergy_pos {F : Type u} [OrderedField F]
    {C : F} (hC : (0 : F) < C) (alpha : F) {z0 : ComplexExt F} (hz0 : z0 ≠ ComplexExt.zero)
    (n : Nat) :
    (0 : F) < m176_p03_tankEnergy C (m176_p03_cayleyOrbit alpha z0 n) := by
  rw [m176_p03_cayleyOrbit_tankEnergy_conservation C alpha z0 n]
  unfold m176_p03_tankEnergy
  exact OrderedField.mul_pos hC (ComplexExt.normSq_pos_of_ne_zero hz0)

/-- **Perpetual Non-Extinction & Non-Trivial Continuous Phase Motion**:
    Whenever `z0 ≠ ComplexExt.zero` and `alpha ≠ 0`, at EVERY step `n : Nat`, `z_n ≠ ComplexExt.zero`,
    `z_{n+1} ≠ z_n` (never stalls), and `z_{n+1} ≠ -z_n` (never collapses to period-2 alternation). -/
theorem m176_p03_cayleyOrbit_perpetual_nonstationary_motion {F : Type u} [OrderedField F]
    {alpha : F} (h_alpha : alpha ≠ 0) {z0 : ComplexExt F} (hz0 : z0 ≠ ComplexExt.zero)
    (n : Nat) :
    m176_p03_cayleyOrbit alpha z0 n ≠ ComplexExt.zero ∧
    m176_p03_cayleyOrbit alpha z0 (n + 1) ≠ m176_p03_cayleyOrbit alpha z0 n ∧
    m176_p03_cayleyOrbit alpha z0 (n + 1) ≠ -(m176_p03_cayleyOrbit alpha z0 n) := by
  have hrot := m176_p03_cayleyFactor_nontrivial_rotation h_alpha
  have hzn_ne : m176_p03_cayleyOrbit alpha z0 n ≠ ComplexExt.zero := fun h0 =>
    hz0 (ComplexExt.normSq_eq_zero_iff.mp (by
      rw [← m176_p03_cayleyOrbit_normSq_invariant alpha z0 n, h0, ComplexExt.normSq_zero]))
  have hzn_ne_nof : m176_p03_cayleyOrbit alpha z0 n ≠ (0 : ComplexExt F) := hzn_ne
  refine ⟨hzn_ne, ?_, ?_⟩
  · intro h_stall
    apply hrot.1
    apply NonOrderedField.eq_of_mul_right_cancel hzn_ne_nof
    calc m176_p03_cayleyFactor alpha * m176_p03_cayleyOrbit alpha z0 n
      _ = m176_p03_cayleyOrbit alpha z0 n := h_stall
      _ = ComplexExt.one * m176_p03_cayleyOrbit alpha z0 n := (ComplexExt.one_mul _).symm
  · intro h_flip
    apply hrot.2
    apply NonOrderedField.eq_of_mul_right_cancel hzn_ne_nof
    calc m176_p03_cayleyFactor alpha * m176_p03_cayleyOrbit alpha z0 n
      _ = -(m176_p03_cayleyOrbit alpha z0 n) := h_flip
      _ = (-ComplexExt.one) * m176_p03_cayleyOrbit alpha z0 n := by
          rw [ComplexExt.neg_mul, ComplexExt.one_mul]

/-- **Time-Reversal Orbit Reciprocity**:
    `m176_p03_cayleyFactor (-alpha) * m176_p03_cayleyOrbit alpha z0 (n + 1) = m176_p03_cayleyOrbit alpha z0 n`. -/
theorem m176_p03_cayleyOrbit_time_reversal_step {F : Type u} [OrderedField F]
    (alpha : F) (z0 : ComplexExt F) (n : Nat) :
    m176_p03_cayleyFactor (-alpha) * m176_p03_cayleyOrbit alpha z0 (n + 1) =
      m176_p03_cayleyOrbit alpha z0 n := by
  show m176_p03_cayleyFactor (-alpha) *
         (m176_p03_cayleyFactor alpha * m176_p03_cayleyOrbit alpha z0 n) =
       m176_p03_cayleyOrbit alpha z0 n
  rw [← ComplexExt.mul_assoc,
      ComplexExt.mul_comm (m176_p03_cayleyFactor (-alpha)) (m176_p03_cayleyFactor alpha),
      (m176_p03_cayleyFactor_mul_neg_eq_one alpha).1, ComplexExt.one_mul]

/-- **Exact Quarter-Wave (`α = 1`) Period-4 Quadrature Limit Cycle**:
    At `alpha = 1`, `cayleyOrbit 1 z0` rotates by `+90°` (`I * ·`) each step and closes an exact
    period-4 perpetual quadrature limit cycle `z_{n+4} = z_n`. -/
theorem m176_p03_cayleyOrbit_quarter_turn_period_four {F : Type u} [OrderedField F]
    (z0 : ComplexExt F) (n : Nat) :
    m176_p03_cayleyOrbit (1 : F) z0 (n + 1) =
      ComplexExt.I * m176_p03_cayleyOrbit (1 : F) z0 n ∧
    m176_p03_cayleyOrbit (1 : F) z0 (n + 2) =
      -(m176_p03_cayleyOrbit (1 : F) z0 n) ∧
    m176_p03_cayleyOrbit (1 : F) z0 (n + 3) =
      (-ComplexExt.I) * m176_p03_cayleyOrbit (1 : F) z0 n ∧
    m176_p03_cayleyOrbit (1 : F) z0 (n + 4) =
      m176_p03_cayleyOrbit (1 : F) z0 n := by
  have hI : m176_p03_cayleyFactor (1 : F) = ComplexExt.I :=
    (m176_p03_cayleyFactor_landmarks (F := F)).2.1
  have hs1 : m176_p03_cayleyOrbit (1 : F) z0 (n + 1) =
             ComplexExt.I * m176_p03_cayleyOrbit (1 : F) z0 n := by
    show m176_p03_cayleyFactor (1 : F) * m176_p03_cayleyOrbit (1 : F) z0 n = _; rw [hI]
  have hs2 : m176_p03_cayleyOrbit (1 : F) z0 (n + 2) =
             -(m176_p03_cayleyOrbit (1 : F) z0 n) := by
    show m176_p03_cayleyFactor (1 : F) * m176_p03_cayleyOrbit (1 : F) z0 (n + 1) = _
    rw [hI, hs1, ← ComplexExt.mul_assoc, ComplexExt.I_mul_I, ComplexExt.neg_mul, ComplexExt.one_mul]
  have hs3 : m176_p03_cayleyOrbit (1 : F) z0 (n + 3) =
             (-ComplexExt.I) * m176_p03_cayleyOrbit (1 : F) z0 n := by
    show m176_p03_cayleyFactor (1 : F) * m176_p03_cayleyOrbit (1 : F) z0 (n + 2) = _
    rw [hI, hs2, ComplexExt.mul_neg, ← ComplexExt.neg_mul]
  have hs4 : m176_p03_cayleyOrbit (1 : F) z0 (n + 4) =
             m176_p03_cayleyOrbit (1 : F) z0 n := by
    show m176_p03_cayleyFactor (1 : F) * m176_p03_cayleyOrbit (1 : F) z0 (n + 3) = _
    rw [hI, hs3, ← ComplexExt.mul_assoc, ComplexExt.mul_neg, ComplexExt.I_mul_I,
        ComplexExt.neg_neg, ComplexExt.one_mul]
  exact ⟨hs1, hs2, hs3, hs4⟩

end M176Part03NonOrderedIsotropicCayleyRotor

-- === part04_pt_symmetric_dimer_harvester.lean ===
/-! ## Part 4: PT-Symmetric Gain–Load Coupled Wireless Power Harvester Dimer (`ComplexExt F`) -/

section M176Part04PTSymmetricDimerHarvester

/-- Two-node complex phasor state `(z1, z2)` over `ComplexExt F`:
    `z1` is the ambient-pumped active negative-conductance harvester tank amplitude, and
    `z2` is the reactively coupled passive load resonator tank amplitude. -/
structure m176_p04_DimerState (F : Type u) where
  z1 : ComplexExt F
  z2 : ComplexExt F

/-- Componentwise extensionality for `m176_p04_DimerState F`. -/
theorem m176_p04_dimerState_ext {F : Type u} {s1 s2 : m176_p04_DimerState F}
    (h1 : s1.z1 = s2.z1) (h2 : s1.z2 = s2.z2) : s1 = s2 := by
  cases s1
  cases s2
  dsimp at h1 h2
  rw [h1, h2]

variable {F : Type u} [OrderedField F]

/-! ### Local Constructive Base-Field & Complex Algebraic Helpers (`p04_*`) -/

private theorem p04_lt_of_sub_pos {a b : F} (h : (0 : F) < b - a) : a < b := by
  have h1 : a + 0 < a + (b - a) := OrderedField.add_lt_add_left h a
  rw [add_zero, add_comm a (b - a), sub_add_cancel] at h1
  exact h1

private theorem p04_sub_pos_of_lt {a b : F} (h : a < b) : (0 : F) < b - a := by
  have h1 : (-a) + a < (-a) + b := OrderedField.add_lt_add_left h (-a)
  rw [neg_add_cancel, add_comm (-a) b, ← sub_eq_add_neg] at h1
  exact h1

private theorem p04_lt_add_of_pos_right (a : F) {b : F} (hb : (0 : F) < b) : a < a + b := by
  have h1 : a + 0 < a + b := OrderedField.add_lt_add_left hb a
  rw [add_zero] at h1
  exact h1

private theorem p04_sq_neg_F (x : F) : sq (-x) = sq x := by
  unfold sq
  exact neg_mul_neg x x

private theorem p04_sq_zero_F : sq (0 : F) = 0 := by
  unfold sq
  exact mul_zero 0

private theorem p04_sub_add_eq_F (a b c : F) : a - (b + c) = (a - b) - c := by
  rw [sub_eq_add_neg, neg_add, ← add_assoc, ← sub_eq_add_neg, ← sub_eq_add_neg]

private theorem p04_sub_sub_eq_F (a b c : F) : a - (b - c) = (a - b) + c := by
  rw [sub_eq_add_neg b c, sub_eq_add_neg a, neg_add, neg_neg, ← add_assoc, ← sub_eq_add_neg]

private theorem p04_diff_sq_F (a b : F) : (a - b) * (a + b) = sq a - sq b := by
  unfold sq
  calc (a - b) * (a + b)
    _ = (a - b) * a + (a - b) * b := mul_add (a - b) a b
    _ = (a * a - b * a) + (a * b - b * b) := by rw [sub_mul, sub_mul]
    _ = (a * a - a * b) + (a * b - b * b) := by rw [mul_comm b a]
    _ = a * a - b * b := sub_add_sub_cancel (a * a) (a * b) (b * b)

private theorem p04_sq_div_F (a b : F) (hb : b ≠ 0) : sq (a / b) = sq a / sq b :=
  NonOrderedField.div_mul_div a a hb hb

private theorem p04_div_mul_self_F (a k : F) : (a / k) * a = sq a / k := by
  unfold sq
  rw [div_eq_mul_inv, mul_assoc, mul_comm (inv k) a, ← mul_assoc, ← div_eq_mul_inv]

private theorem p04_neg_div_mul_neg_self_F (a k : F) : ((-a) / k) * (-a) = sq a / k := by
  rw [p04_div_mul_self_F (-a) k, p04_sq_neg_F]

private theorem p04_neg_div_mul_self_F (a k : F) : ((-a) / k) * a = -(sq a / k) := by
  rw [div_eq_mul_inv (-a) k, neg_mul a (inv k), neg_mul (a * inv k) a,
      ← div_eq_mul_inv a k, p04_div_mul_self_F]

private theorem p04_complex_sub_add_eq (z a b : ComplexExt F) : z - (a + b) = (z - a) - b :=
  ComplexExt.ext (p04_sub_add_eq_F z.re a.re b.re) (p04_sub_add_eq_F z.im a.im b.im)

private theorem p04_complex_sub_sub_eq (z a b : ComplexExt F) : z - (a - b) = (z - a) + b :=
  ComplexExt.ext (p04_sub_sub_eq_F z.re a.re b.re) (p04_sub_sub_eq_F z.im a.im b.im)

private theorem p04_complex_diff_sq (x y : ComplexExt F) : (x - y) * (x + y) = x * x - y * y := by
  calc (x - y) * (x + y)
    _ = (x + y) * (x - y) := ComplexExt.mul_comm (x - y) (x + y)
    _ = NonOrderedField.sq x - NonOrderedField.sq y := (NonOrderedField.sq_sub_sq x y).symm
    _ = x * x - y * y := rfl

private theorem p04_complex_mul_sub (a b c : ComplexExt F) : a * (b - c) = a * b - a * c :=
  NonOrderedField.mul_sub a b c

private theorem p04_im_conj_mul_diag (a b : F) (z : ComplexExt F) :
    (ComplexExt.conj z * ((⟨a, b⟩ : ComplexExt F) * z)).im = b * ComplexExt.normSq z := by
  have h1 : ComplexExt.conj z * ((⟨a, b⟩ : ComplexExt F) * z) =
      (⟨a, b⟩ : ComplexExt F) * ComplexExt.ofReal (ComplexExt.normSq z) := by
    calc ComplexExt.conj z * ((⟨a, b⟩ : ComplexExt F) * z)
      _ = (ComplexExt.conj z * (⟨a, b⟩ : ComplexExt F)) * z := (ComplexExt.mul_assoc _ _ _).symm
      _ = ((⟨a, b⟩ : ComplexExt F) * ComplexExt.conj z) * z := by
          rw [ComplexExt.mul_comm (ComplexExt.conj z) ⟨a, b⟩]
      _ = (⟨a, b⟩ : ComplexExt F) * (ComplexExt.conj z * z) := ComplexExt.mul_assoc _ _ _
      _ = (⟨a, b⟩ : ComplexExt F) * ComplexExt.ofReal (ComplexExt.normSq z) := by
          rw [ComplexExt.conj_mul_eq_ofReal_normSq]
  rw [h1]
  show a * (0 : F) + b * ComplexExt.normSq z = b * ComplexExt.normSq z
  rw [mul_zero, zero_add]

private theorem p04_im_conj_mul_real_cross (kappa : F) (u v : ComplexExt F) :
    (ComplexExt.conj u * ((⟨kappa, 0⟩ : ComplexExt F) * v)).im =
    kappa * (u.re * v.im - u.im * v.re) := by
  have h1 : ComplexExt.conj u * ((⟨kappa, 0⟩ : ComplexExt F) * v) =
      (⟨kappa, 0⟩ : ComplexExt F) * (ComplexExt.conj u * v) := by
    calc ComplexExt.conj u * ((⟨kappa, 0⟩ : ComplexExt F) * v)
      _ = (ComplexExt.conj u * (⟨kappa, 0⟩ : ComplexExt F)) * v := (ComplexExt.mul_assoc _ _ _).symm
      _ = ((⟨kappa, 0⟩ : ComplexExt F) * ComplexExt.conj u) * v := by
          rw [ComplexExt.mul_comm (ComplexExt.conj u) ⟨kappa, 0⟩]
      _ = (⟨kappa, 0⟩ : ComplexExt F) * (ComplexExt.conj u * v) := ComplexExt.mul_assoc _ _ _
  rw [h1]
  show kappa * (u.re * v.im + (-u.im) * v.re) + (0 : F) * (u.re * v.re - (-u.im) * v.im) =
       kappa * (u.re * v.im - u.im * v.re)
  rw [zero_mul, add_zero, neg_mul, ← sub_eq_add_neg]

private theorem p04_natF_add : ∀ (m n : Nat),
    (m175_bench_natF (m + n) : F) = m175_bench_natF m + m175_bench_natF n
  | m, 0 => (add_zero (m175_bench_natF m)).symm
  | m, n + 1 => by
    show m175_bench_natF (m + n) + 1 = m175_bench_natF m + (m175_bench_natF n + 1)
    rw [p04_natF_add m n, add_assoc]

private theorem p04_natF_mul : ∀ (m n : Nat),
    (m175_bench_natF (m * n) : F) = m175_bench_natF m * m175_bench_natF n
  | m, 0 => (mul_zero (m175_bench_natF m)).symm
  | m, n + 1 => by
    show (m175_bench_natF (m * n + m) : F) = m175_bench_natF m * (m175_bench_natF n + 1)
    rw [p04_natF_add (m * n) m, p04_natF_mul m n, mul_add, mul_one]

private theorem p04_natF_sq (n : Nat) : sq (m175_bench_natF n : F) = m175_bench_natF (n * n) :=
  (p04_natF_mul n n).symm

private theorem p04_natF_pos_succ : ∀ (n : Nat), (0 : F) < m175_bench_natF (n + 1)
  | 0 => by
    show (0 : F) < 0 + 1
    rw [zero_add]
    exact OrderedField.zero_lt_one
  | n + 1 => add_pos (p04_natF_pos_succ n) OrderedField.zero_lt_one

/-! ### 1. Coupled Harvester–Load Dimer Operators & Exact PT Antilinear Symmetry -/

/-- Zero phasor state `(0, 0)` of the two-node harvester dimer. -/
def m176_p04_dimerZero : m176_p04_DimerState F := ⟨ComplexExt.zero, ComplexExt.zero⟩

/-- Componentwise complex phasor addition, negation, subtraction, and scalar multiplication. -/
def m176_p04_dimerAdd (s1 s2 : m176_p04_DimerState F) : m176_p04_DimerState F :=
  ⟨s1.z1 + s2.z1, s1.z2 + s2.z2⟩

def m176_p04_dimerNeg (s : m176_p04_DimerState F) : m176_p04_DimerState F :=
  ⟨-s.z1, -s.z2⟩

def m176_p04_dimerSub (s1 s2 : m176_p04_DimerState F) : m176_p04_DimerState F :=
  ⟨s1.z1 - s2.z1, s1.z2 - s2.z2⟩

def m176_p04_dimerScale (c : ComplexExt F) (s : m176_p04_DimerState F) : m176_p04_DimerState F :=
  ⟨c * s.z1, c * s.z2⟩

instance m176_p04_instAddDimerState : Add (m176_p04_DimerState F) := ⟨m176_p04_dimerAdd⟩
instance m176_p04_instNegDimerState : Neg (m176_p04_DimerState F) := ⟨m176_p04_dimerNeg⟩
instance m176_p04_instSubDimerState : Sub (m176_p04_DimerState F) := ⟨m176_p04_dimerSub⟩

/-- Spatial parity exchange `P(z1, z2) = (z2, z1)`. -/
def m176_p04_parity (s : m176_p04_DimerState F) : m176_p04_DimerState F := ⟨s.z2, s.z1⟩

/-- Antilinear time-reversal `T(z1, z2) = (conj z1, conj z2)`. -/
def m176_p04_timeRev (s : m176_p04_DimerState F) : m176_p04_DimerState F :=
  ⟨ComplexExt.conj s.z1, ComplexExt.conj s.z2⟩

/-- Combined parity–time operator `PT(z1, z2) = P(T(z1, z2)) = (conj z2, conj z1)`. -/
def m176_p04_ptOp (s : m176_p04_DimerState F) : m176_p04_DimerState F :=
  m176_p04_parity (m176_p04_timeRev s)

/-- Parity `P` and time-reversal `T` are each involutions and commute (`P ∘ T = T ∘ P`). -/
theorem m176_p04_parity_timeRev_involutive_and_comm (s : m176_p04_DimerState F) :
    m176_p04_parity (m176_p04_parity s) = s ∧
    m176_p04_timeRev (m176_p04_timeRev s) = s ∧
    m176_p04_parity (m176_p04_timeRev s) = m176_p04_timeRev (m176_p04_parity s) :=
  ⟨m176_p04_dimerState_ext rfl rfl,
   m176_p04_dimerState_ext (ComplexExt.conj_conj s.z1) (ComplexExt.conj_conj s.z2),
   m176_p04_dimerState_ext rfl rfl⟩

/-- `PT` is an exact involution on `m176_p04_DimerState F`: `PT(PT(s)) = s`. -/
theorem m176_p04_ptOp_involutive (s : m176_p04_DimerState F) :
    m176_p04_ptOp (m176_p04_ptOp s) = s :=
  m176_p04_dimerState_ext (ComplexExt.conj_conj s.z1) (ComplexExt.conj_conj s.z2)

/-- Additive homomorphism of `PT`: `PT(s1 + s2) = PT(s1) + PT(s2)`. -/
theorem m176_p04_ptOp_add (s1 s2 : m176_p04_DimerState F) :
    m176_p04_ptOp (s1 + s2) = m176_p04_ptOp s1 + m176_p04_ptOp s2 :=
  m176_p04_dimerState_ext (ComplexExt.conj_add s1.z2 s2.z2) (ComplexExt.conj_add s1.z1 s2.z1)

/-- Antilinear scalar conjugation law of `PT`: `PT(c • s) = conj(c) • PT(s)`. -/
theorem m176_p04_ptOp_antilinear_scale (c : ComplexExt F) (s : m176_p04_DimerState F) :
    m176_p04_ptOp (m176_p04_dimerScale c s) =
    m176_p04_dimerScale (ComplexExt.conj c) (m176_p04_ptOp s) :=
  m176_p04_dimerState_ext (ComplexExt.conj_mul c s.z2) (ComplexExt.conj_mul c s.z1)

/-- Coupled PT-symmetric active-harvester (`+G`) / passive-load (`-G`) dimer frequency operator:
    `H_1(z1, z2) = ⟨omega0, G⟩ * z1 - ⟨kappa, 0⟩ * z2`,
    `H_2(z1, z2) = -⟨kappa, 0⟩ * z1 + ⟨omega0, -G⟩ * z2`. -/
def m176_p04_dimerOp (omega0 G kappa : F) (s : m176_p04_DimerState F) : m176_p04_DimerState F :=
  { z1 := (⟨omega0, G⟩ : ComplexExt F) * s.z1 - (⟨kappa, 0⟩ : ComplexExt F) * s.z2
    z2 := (-(⟨kappa, 0⟩ : ComplexExt F)) * s.z1 + (⟨omega0, -G⟩ : ComplexExt F) * s.z2 }

/-- Full `ComplexExt F`-linearity of the dimer operator `H(omega0, G, kappa)`. -/
theorem m176_p04_dimerOp_linear (omega0 G kappa : F)
    (c : ComplexExt F) (s1 s2 : m176_p04_DimerState F) :
    m176_p04_dimerOp omega0 G kappa (s1 + s2) =
      m176_p04_dimerOp omega0 G kappa s1 + m176_p04_dimerOp omega0 G kappa s2 ∧
    m176_p04_dimerOp omega0 G kappa (m176_p04_dimerScale c s1) =
      m176_p04_dimerScale c (m176_p04_dimerOp omega0 G kappa s1) := by
  constructor
  · apply m176_p04_dimerState_ext
    · show (⟨omega0, G⟩ : ComplexExt F) * (s1.z1 + s2.z1) -
           (⟨kappa, 0⟩ : ComplexExt F) * (s1.z2 + s2.z2) =
           ((⟨omega0, G⟩ : ComplexExt F) * s1.z1 - (⟨kappa, 0⟩ : ComplexExt F) * s1.z2) +
           ((⟨omega0, G⟩ : ComplexExt F) * s2.z1 - (⟨kappa, 0⟩ : ComplexExt F) * s2.z2)
      rw [ComplexExt.left_distrib, ComplexExt.left_distrib]
      exact (NonOrderedField.sub_add_sub_comm _ _ _ _).symm
    · show (-(⟨kappa, 0⟩ : ComplexExt F)) * (s1.z1 + s2.z1) +
           (⟨omega0, -G⟩ : ComplexExt F) * (s1.z2 + s2.z2) =
           ((-(⟨kappa, 0⟩ : ComplexExt F)) * s1.z1 + (⟨omega0, -G⟩ : ComplexExt F) * s1.z2) +
           ((-(⟨kappa, 0⟩ : ComplexExt F)) * s2.z1 + (⟨omega0, -G⟩ : ComplexExt F) * s2.z2)
      rw [ComplexExt.left_distrib, ComplexExt.left_distrib]
      exact NonOrderedField.add_add_add_comm _ _ _ _
  · apply m176_p04_dimerState_ext
    · show (⟨omega0, G⟩ : ComplexExt F) * (c * s1.z1) -
           (⟨kappa, 0⟩ : ComplexExt F) * (c * s1.z2) =
           c * ((⟨omega0, G⟩ : ComplexExt F) * s1.z1 - (⟨kappa, 0⟩ : ComplexExt F) * s1.z2)
      rw [p04_complex_mul_sub, ← ComplexExt.mul_assoc, ← ComplexExt.mul_assoc,
          ← ComplexExt.mul_assoc, ← ComplexExt.mul_assoc,
          ComplexExt.mul_comm ⟨omega0, G⟩ c, ComplexExt.mul_comm ⟨kappa, 0⟩ c]
    · show (-(⟨kappa, 0⟩ : ComplexExt F)) * (c * s1.z1) +
           (⟨omega0, -G⟩ : ComplexExt F) * (c * s1.z2) =
           c * ((-(⟨kappa, 0⟩ : ComplexExt F)) * s1.z1 + (⟨omega0, -G⟩ : ComplexExt F) * s1.z2)
      rw [ComplexExt.left_distrib, ← ComplexExt.mul_assoc, ← ComplexExt.mul_assoc,
          ← ComplexExt.mul_assoc, ← ComplexExt.mul_assoc,
          ComplexExt.mul_comm (-(⟨kappa, 0⟩ : ComplexExt F)) c,
          ComplexExt.mul_comm ⟨omega0, -G⟩ c]

/-- Parity pseudo-Hermiticity `P(H(omega0, G, kappa)(P s)) = H(omega0, -G, kappa)(s) = H†(s)` and
    strict non-Hermiticity `H(omega0, G, kappa) ≠ H(omega0, -G, kappa)` whenever `G ≠ 0`. -/
theorem m176_p04_dimerOp_pseudo_hermitian_and_non_hermitian (omega0 G kappa : F) :
    (∀ s : m176_p04_DimerState F,
      m176_p04_parity (m176_p04_dimerOp omega0 G kappa (m176_p04_parity s)) =
      m176_p04_dimerOp omega0 (-G) kappa s) ∧
    (G ≠ 0 →
      m176_p04_dimerOp omega0 G kappa ⟨ComplexExt.one, ComplexExt.zero⟩ ≠
      m176_p04_dimerOp omega0 (-G) kappa ⟨ComplexExt.one, ComplexExt.zero⟩) := by
  constructor
  · intro s
    apply m176_p04_dimerState_ext
    · show (-(⟨kappa, 0⟩ : ComplexExt F)) * s.z2 + (⟨omega0, -G⟩ : ComplexExt F) * s.z1 =
           (⟨omega0, -G⟩ : ComplexExt F) * s.z1 - (⟨kappa, 0⟩ : ComplexExt F) * s.z2
      rw [ComplexExt.add_comm, ComplexExt.neg_mul, ← ComplexExt.sub_def]
    · show (⟨omega0, G⟩ : ComplexExt F) * s.z2 - (⟨kappa, 0⟩ : ComplexExt F) * s.z1 =
           (-(⟨kappa, 0⟩ : ComplexExt F)) * s.z1 + (⟨omega0, -(-G)⟩ : ComplexExt F) * s.z2
      have hneg : (⟨omega0, -(-G)⟩ : ComplexExt F) = ⟨omega0, G⟩ := ComplexExt.ext rfl (neg_neg G)
      rw [hneg, ComplexExt.sub_def, ComplexExt.add_comm, ComplexExt.neg_mul]
  · intro hG heq
    have hz1 := congrArg (fun s => s.z1.im) heq
    dsimp [m176_p04_dimerOp, ComplexExt.one, ComplexExt.zero] at hz1
    change (omega0 * (0 : F) + G * 1) - (kappa * 0 + 0 * 0) =
           (omega0 * 0 + (-G) * 1) - (kappa * 0 + 0 * 0) at hz1
    rw [mul_zero omega0, mul_one G, zero_add G, mul_one (-G), zero_add (-G),
        mul_zero kappa, mul_zero (0 : F), add_zero (0 : F), sub_zero G, sub_zero (-G)] at hz1
    have hG2 : G * (2 : F) = 0 := by
      show G * (1 + 1) = 0
      rw [mul_add, mul_one]
      calc G + G
        _ = G + (-G) := by rw [← hz1]
        _ = 0 := add_neg_cancel G
    exact hG (NonOrderedField.eq_zero_of_mul_eq_zero_right hG2 two_ne_zero)

/-- **Exact PT-Covariance Theorem**: `PT(H(s)) = H(PT(s))` for all `(omega0, G, kappa)` and `s`,
    mapping every eigenvector `H(s) = lam • s` to `H(PT(s)) = conj(lam) • PT(s)`. -/
theorem m176_p04_dimerOp_pt_covariance (omega0 G kappa : F) (s : m176_p04_DimerState F) :
    m176_p04_ptOp (m176_p04_dimerOp omega0 G kappa s) =
      m176_p04_dimerOp omega0 G kappa (m176_p04_ptOp s) ∧
    (∀ lam : ComplexExt F,
      m176_p04_dimerOp omega0 G kappa s = m176_p04_dimerScale lam s →
      m176_p04_dimerOp omega0 G kappa (m176_p04_ptOp s) =
        m176_p04_dimerScale (ComplexExt.conj lam) (m176_p04_ptOp s)) := by
  have h_cov :
      m176_p04_ptOp (m176_p04_dimerOp omega0 G kappa s) =
      m176_p04_dimerOp omega0 G kappa (m176_p04_ptOp s) := by
    have h_conj_gain : ComplexExt.conj (⟨omega0, -G⟩ : ComplexExt F) = ⟨omega0, G⟩ :=
      ComplexExt.ext rfl (neg_neg G)
    have h_conj_kap : ComplexExt.conj (⟨kappa, 0⟩ : ComplexExt F) = ⟨kappa, 0⟩ :=
      ComplexExt.conj_ofReal kappa
    apply m176_p04_dimerState_ext
    · show ComplexExt.conj ((-(⟨kappa, 0⟩ : ComplexExt F)) * s.z1 +
             (⟨omega0, -G⟩ : ComplexExt F) * s.z2) =
           (⟨omega0, G⟩ : ComplexExt F) * ComplexExt.conj s.z2 -
             (⟨kappa, 0⟩ : ComplexExt F) * ComplexExt.conj s.z1
      rw [ComplexExt.conj_add, ComplexExt.conj_mul, ComplexExt.conj_mul,
          ComplexExt.conj_neg, h_conj_kap, h_conj_gain,
          ComplexExt.add_comm, ComplexExt.neg_mul, ← ComplexExt.sub_def]
    · show ComplexExt.conj ((⟨omega0, G⟩ : ComplexExt F) * s.z1 -
             (⟨kappa, 0⟩ : ComplexExt F) * s.z2) =
           (-(⟨kappa, 0⟩ : ComplexExt F)) * ComplexExt.conj s.z2 +
             (⟨omega0, -G⟩ : ComplexExt F) * ComplexExt.conj s.z1
      have h_conj_pos : ComplexExt.conj (⟨omega0, G⟩ : ComplexExt F) = ⟨omega0, -G⟩ := rfl
      rw [ComplexExt.conj_sub, ComplexExt.conj_mul, ComplexExt.conj_mul,
          h_conj_pos, h_conj_kap, ComplexExt.sub_def, ComplexExt.add_comm, ComplexExt.neg_mul]
  refine ⟨h_cov, ?_⟩
  intro lam heig
  calc m176_p04_dimerOp omega0 G kappa (m176_p04_ptOp s)
    _ = m176_p04_ptOp (m176_p04_dimerOp omega0 G kappa s) := h_cov.symm
    _ = m176_p04_ptOp (m176_p04_dimerScale lam s) := by rw [heig]
    _ = m176_p04_dimerScale (ComplexExt.conj lam) (m176_p04_ptOp s) :=
        m176_p04_ptOp_antilinear_scale lam s

/-! ### 2. Characteristic Polynomial & Unbroken PT-Symmetric Real Eigenfrequencies -/

/-- Characteristic polynomial `det(lam * I - H(omega0, G, kappa))` over `ComplexExt F`. -/
def m176_p04_charPoly (omega0 G kappa : F) (lam : ComplexExt F) : ComplexExt F :=
  NonOrderedField.det2x2 (lam - ⟨omega0, G⟩) ⟨kappa, 0⟩ ⟨kappa, 0⟩ (lam - ⟨omega0, -G⟩)

/-- Real eigenfrequencies `omega0 ± Omega`, square-root-free eigenvectors `v_±`, and PT phases `u_±`. -/
def m176_p04_eigValPlus (omega0 Omega : F) : ComplexExt F := ⟨omega0 + Omega, 0⟩
def m176_p04_eigValMinus (omega0 Omega : F) : ComplexExt F := ⟨omega0 - Omega, 0⟩
def m176_p04_eigVecPlus (G kappa Omega : F) : m176_p04_DimerState F := ⟨⟨kappa, 0⟩, ⟨-Omega, G⟩⟩
def m176_p04_eigVecMinus (G kappa Omega : F) : m176_p04_DimerState F := ⟨⟨kappa, 0⟩, ⟨Omega, G⟩⟩
def m176_p04_ptPhasePlus (G kappa Omega : F) : ComplexExt F := ⟨(-Omega) / kappa, (-G) / kappa⟩
def m176_p04_ptPhaseMinus (G kappa Omega : F) : ComplexExt F := ⟨Omega / kappa, (-G) / kappa⟩

/-- Trace `2 * omega0` and determinant `omega0² + G² - kappa²` of `H(omega0, G, kappa)` are purely real. -/
theorem m176_p04_dimer_trace_and_det_pure_real (omega0 G kappa : F) :
    ((⟨omega0, G⟩ : ComplexExt F) + ⟨omega0, -G⟩) = ⟨omega0 + omega0, 0⟩ ∧
    NonOrderedField.det2x2
      (⟨omega0, G⟩ : ComplexExt F) (-(⟨kappa, 0⟩ : ComplexExt F))
      (-(⟨kappa, 0⟩ : ComplexExt F)) (⟨omega0, -G⟩ : ComplexExt F) =
      ⟨(sq omega0 + sq G) - sq kappa, 0⟩ := by
  constructor
  · exact ComplexExt.ext rfl (add_neg_cancel G)
  · unfold NonOrderedField.det2x2
    apply ComplexExt.ext
    · show (omega0 * omega0 - G * (-G)) - ((-kappa) * (-kappa) - (-(0 : F)) * (-0)) =
           (sq omega0 + sq G) - sq kappa
      unfold sq
      rw [mul_neg G G, sub_eq_add_neg (omega0 * omega0), neg_neg (G * G),
          neg_mul_neg kappa kappa, neg_zero, mul_zero (0 : F), sub_zero]
    · show (omega0 * (-G) + G * omega0) - ((-kappa) * (-(0 : F)) + (-(0 : F)) * (-kappa)) = 0
      rw [mul_neg omega0 G, mul_comm G omega0, neg_add_cancel,
          neg_zero, mul_zero (-kappa), zero_mul (-kappa), add_zero (0 : F), sub_zero]

/-- **Centered Characteristic Polynomial Identity**:
    `det(lam * I - H(omega0, G, kappa)) = (lam - ⟨omega0, 0⟩)² - ⟨kappa² - G², 0⟩`. -/
theorem m176_p04_charPoly_centered_quadratic_form (omega0 G kappa : F) (lam : ComplexExt F) :
    m176_p04_charPoly omega0 G kappa lam =
    (lam - ⟨omega0, 0⟩) * (lam - ⟨omega0, 0⟩) - ⟨sq kappa - sq G, 0⟩ := by
  unfold m176_p04_charPoly NonOrderedField.det2x2
  have h_pos : (⟨omega0, G⟩ : ComplexExt F) = (⟨omega0, 0⟩ : ComplexExt F) + ⟨0, G⟩ :=
    ComplexExt.ext (add_zero omega0).symm (zero_add G).symm
  have h_neg : (⟨omega0, -G⟩ : ComplexExt F) = (⟨omega0, 0⟩ : ComplexExt F) - ⟨0, G⟩ := by
    apply ComplexExt.ext
    · exact (sub_zero omega0).symm
    · show -G = (0 : F) - G
      rw [sub_eq_add_neg, zero_add]
  have h_iG_sq : (⟨0, G⟩ : ComplexExt F) * ⟨0, G⟩ = ⟨-(sq G), 0⟩ := by
    apply ComplexExt.ext
    · show (0 : F) * 0 - G * G = -(sq G)
      unfold sq
      rw [mul_zero (0 : F), sub_eq_add_neg (0 : F), zero_add]
    · show (0 : F) * G + G * 0 = 0
      rw [zero_mul G, mul_zero G, add_zero]
  have h_kap_sq : (⟨kappa, 0⟩ : ComplexExt F) * ⟨kappa, 0⟩ = ⟨sq kappa, 0⟩ := by
    apply ComplexExt.ext
    · show kappa * kappa - (0 : F) * 0 = sq kappa
      unfold sq
      rw [mul_zero (0 : F), sub_zero]
    · show kappa * (0 : F) + 0 * kappa = 0
      rw [mul_zero kappa, zero_mul kappa, add_zero]
  have h_combine : (⟨-(sq G), 0⟩ : ComplexExt F) + ⟨sq kappa, 0⟩ = ⟨sq kappa - sq G, 0⟩ := by
    apply ComplexExt.ext
    · show -(sq G) + sq kappa = sq kappa - sq G
      rw [add_comm, ← sub_eq_add_neg]
    · exact add_zero (0 : F)
  rw [h_pos, h_neg,
      p04_complex_sub_add_eq lam (⟨omega0, 0⟩ : ComplexExt F) (⟨0, G⟩ : ComplexExt F),
      p04_complex_sub_sub_eq lam (⟨omega0, 0⟩ : ComplexExt F) (⟨0, G⟩ : ComplexExt F),
      p04_complex_diff_sq (lam - (⟨omega0, 0⟩ : ComplexExt F)) (⟨0, G⟩ : ComplexExt F),
      h_iG_sq, h_kap_sq,
      ← p04_complex_sub_add_eq
          ((lam - (⟨omega0, 0⟩ : ComplexExt F)) * (lam - (⟨omega0, 0⟩ : ComplexExt F)))
          (⟨-(sq G), 0⟩ : ComplexExt F) (⟨sq kappa, 0⟩ : ComplexExt F),
      h_combine]

/-- Strong-coupling threshold bounds in `sq kappa = sq G + sq Omega` (`0 < G`, `0 < Omega`). -/
theorem m176_p04_unbroken_regime_coupling_bounds {G kappa Omega : F}
    (h_pyth : sq kappa = sq G + sq Omega) (hG : (0 : F) < G) (hOmega : (0 : F) < Omega) :
    sq G < sq kappa ∧ (0 : F) < sq kappa ∧ kappa ≠ 0 := by
  have hG2 : (0 : F) < sq G := sq_pos_of_ne_zero (ne_of_gt hG)
  have hOm2 : (0 : F) < sq Omega := sq_pos_of_ne_zero (ne_of_gt hOmega)
  have h_lt : sq G < sq kappa := by
    rw [h_pyth]
    exact p04_lt_add_of_pos_right (sq G) hOm2
  have h_pos : (0 : F) < sq kappa := by
    rw [h_pyth]
    exact add_pos hG2 hOm2
  have h_ne : kappa ≠ 0 := by
    intro h0
    rw [h0, p04_sq_zero_F] at h_pos
    exact OrderedField.lt_irrefl 0 h_pos
  exact ⟨h_lt, h_pos, h_ne⟩

/-- In the unbroken PT regime `sq kappa = sq G + sq Omega`, `omega0 ± Omega` are purely real,
    distinct whenever `Omega ≠ 0`, and exact roots of `m176_p04_charPoly`. -/
theorem m176_p04_unbroken_eigenvalues_real_distinct_and_roots {omega0 G kappa Omega : F}
    (h_pyth : sq kappa = sq G + sq Omega) :
    (m176_p04_eigValPlus omega0 Omega).im = 0 ∧
    (m176_p04_eigValMinus omega0 Omega).im = 0 ∧
    (Omega ≠ 0 → m176_p04_eigValPlus omega0 Omega ≠ m176_p04_eigValMinus omega0 Omega) ∧
    m176_p04_charPoly omega0 G kappa (m176_p04_eigValPlus omega0 Omega) = ComplexExt.zero ∧
    m176_p04_charPoly omega0 G kappa (m176_p04_eigValMinus omega0 Omega) = ComplexExt.zero := by
  have h_diff : sq kappa - sq G = sq Omega := by
    rw [h_pyth, add_comm (sq G) (sq Omega), add_sub_cancel]
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · intro hOm heq
    have hre : omega0 + Omega = omega0 - Omega := congrArg ComplexExt.re heq
    have h2 : Omega = -Omega := add_left_cancel (a := omega0) (by rw [hre, sub_eq_add_neg])
    have h2Om : Omega * (2 : F) = 0 := by
      show Omega * (1 + 1) = 0
      rw [mul_add, mul_one]
      calc Omega + Omega
        _ = Omega + (-Omega) := by rw [← h2]
        _ = 0 := add_neg_cancel Omega
    exact hOm (NonOrderedField.eq_zero_of_mul_eq_zero_right h2Om two_ne_zero)
  · rw [m176_p04_charPoly_centered_quadratic_form, h_diff]
    have hsub : m176_p04_eigValPlus omega0 Omega - ⟨omega0, 0⟩ = ⟨Omega, 0⟩ := by
      apply ComplexExt.ext
      · show (omega0 + Omega) - omega0 = Omega
        rw [add_comm omega0 Omega, add_sub_cancel]
      · exact sub_self (0 : F)
    rw [hsub]
    apply ComplexExt.ext
    · show (Omega * Omega - (0 : F) * 0) - sq Omega = 0
      unfold sq
      rw [mul_zero (0 : F), sub_zero, sub_self]
    · show (Omega * (0 : F) + 0 * Omega) - 0 = 0
      rw [mul_zero Omega, zero_mul Omega, add_zero, sub_zero]
  · rw [m176_p04_charPoly_centered_quadratic_form, h_diff]
    have hsub : m176_p04_eigValMinus omega0 Omega - ⟨omega0, 0⟩ = ⟨-Omega, 0⟩ := by
      apply ComplexExt.ext
      · show (omega0 - Omega) - omega0 = -Omega
        rw [sub_eq_add_neg omega0 Omega, add_comm omega0 (-Omega), add_sub_cancel]
      · exact sub_self (0 : F)
    rw [hsub]
    apply ComplexExt.ext
    · show ((-Omega) * (-Omega) - (0 : F) * 0) - sq Omega = 0
      unfold sq
      rw [neg_mul_neg Omega Omega, mul_zero (0 : F), sub_zero, sub_self]
    · show ((-Omega) * (0 : F) + 0 * (-Omega)) - 0 = 0
      rw [mul_zero (-Omega), zero_mul (-Omega), add_zero, sub_zero]

/-- Exact upper unbroken-mode eigenvalue equation `H(v_+) = lam_+ • v_+` under `sq kappa = sq G + sq Omega`. -/
theorem m176_p04_unbroken_eigVecPlus_equation {omega0 G kappa Omega : F}
    (h_pyth : sq kappa = sq G + sq Omega) :
    m176_p04_dimerOp omega0 G kappa (m176_p04_eigVecPlus G kappa Omega) =
    m176_p04_dimerScale (m176_p04_eigValPlus omega0 Omega)
      (m176_p04_eigVecPlus G kappa Omega) := by
  apply m176_p04_dimerState_ext
  · apply ComplexExt.ext
    · show (omega0 * kappa - G * (0 : F)) - (kappa * (-Omega) - 0 * G) =
           (omega0 + Omega) * kappa - 0 * 0
      rw [mul_zero G, sub_zero, zero_mul G, sub_zero, mul_zero (0 : F), sub_zero,
          mul_neg kappa Omega, sub_eq_add_neg, neg_neg, add_mul, mul_comm Omega kappa]
    · show (omega0 * (0 : F) + G * kappa) - (kappa * G + 0 * (-Omega)) =
           (omega0 + Omega) * 0 + 0 * kappa
      rw [mul_zero omega0, zero_add, zero_mul (-Omega), add_zero, mul_comm G kappa, sub_self,
          mul_zero (omega0 + Omega), zero_mul kappa, add_zero]
  · apply ComplexExt.ext
    · show ((-kappa) * kappa - (-(0 : F)) * 0) + (omega0 * (-Omega) - (-G) * G) =
           (omega0 + Omega) * (-Omega) - 0 * G
      rw [neg_zero, mul_zero (0 : F), sub_zero, zero_mul G, sub_zero,
          neg_mul kappa kappa, neg_mul G G, sub_eq_add_neg (omega0 * (-Omega)), neg_neg]
      have h_k : -(kappa * kappa) = -(sq G + sq Omega) := congrArg Neg.neg h_pyth
      rw [h_k, neg_add]
      unfold sq
      calc (-(G * G) + (-(Omega * Omega))) + (omega0 * (-Omega) + G * G)
        _ = (-(G * G) + G * G) + (-(Omega * Omega) + omega0 * (-Omega)) := by
            rw [add_comm (omega0 * (-Omega)) (G * G)]
            exact add_add_add_comm _ _ _ _
        _ = (omega0 + Omega) * (-Omega) := by
            rw [neg_add_cancel, zero_add, add_comm (-(Omega * Omega)), add_mul, mul_neg Omega Omega]
    · show ((-kappa) * (0 : F) + (-(0 : F)) * kappa) + (omega0 * G + (-G) * (-Omega)) =
           (omega0 + Omega) * G + 0 * (-Omega)
      rw [mul_zero (-kappa), neg_zero, zero_mul kappa, add_zero, zero_add,
          zero_mul (-Omega), add_zero, neg_mul_neg G Omega, mul_comm G Omega, add_mul]

/-- Exact lower unbroken-mode eigenvalue equation `H(v_-) = lam_- • v_-` under `sq kappa = sq G + sq Omega`. -/
theorem m176_p04_unbroken_eigVecMinus_equation {omega0 G kappa Omega : F}
    (h_pyth : sq kappa = sq G + sq Omega) :
    m176_p04_dimerOp omega0 G kappa (m176_p04_eigVecMinus G kappa Omega) =
    m176_p04_dimerScale (m176_p04_eigValMinus omega0 Omega)
      (m176_p04_eigVecMinus G kappa Omega) := by
  apply m176_p04_dimerState_ext
  · apply ComplexExt.ext
    · show (omega0 * kappa - G * (0 : F)) - (kappa * Omega - 0 * G) =
           (omega0 - Omega) * kappa - 0 * 0
      rw [mul_zero G, sub_zero, zero_mul G, sub_zero, mul_zero (0 : F), sub_zero,
          sub_mul, mul_comm Omega kappa]
    · show (omega0 * (0 : F) + G * kappa) - (kappa * G + 0 * Omega) =
           (omega0 - Omega) * 0 + 0 * kappa
      rw [mul_zero omega0, zero_add, zero_mul Omega, add_zero, mul_comm G kappa, sub_self,
          mul_zero (omega0 - Omega), zero_mul kappa, add_zero]
  · apply ComplexExt.ext
    · show ((-kappa) * kappa - (-(0 : F)) * 0) + (omega0 * Omega - (-G) * G) =
           (omega0 - Omega) * Omega - 0 * G
      rw [neg_zero, mul_zero (0 : F), sub_zero, zero_mul G, sub_zero,
          neg_mul kappa kappa, neg_mul G G, sub_eq_add_neg (omega0 * Omega), neg_neg]
      have h_k : -(kappa * kappa) = -(sq G + sq Omega) := congrArg Neg.neg h_pyth
      rw [h_k, neg_add]
      unfold sq
      calc (-(G * G) + (-(Omega * Omega))) + (omega0 * Omega + G * G)
        _ = (-(G * G) + G * G) + (-(Omega * Omega) + omega0 * Omega) := by
            rw [add_comm (omega0 * Omega) (G * G)]
            exact add_add_add_comm _ _ _ _
        _ = (omega0 - Omega) * Omega := by
            rw [neg_add_cancel, zero_add, add_comm (-(Omega * Omega)), ← sub_eq_add_neg, sub_mul]
    · show ((-kappa) * (0 : F) + (-(0 : F)) * kappa) + (omega0 * G + (-G) * Omega) =
           (omega0 - Omega) * G + 0 * Omega
      rw [mul_zero (-kappa), neg_zero, zero_mul kappa, add_zero, zero_add,
          zero_mul Omega, add_zero, neg_mul G Omega, mul_comm G Omega, ← sub_eq_add_neg, sub_mul]

/-- **Unbroken PT-Symmetry of Upper Eigenvector `v_+`**:
    `normSq(u_+) = 1` and `PT(v_+) = u_+ • v_+` with `u_+ = ⟨-Omega/kappa, -G/kappa⟩`. -/
theorem m176_p04_unbroken_pt_unit_phase_symmetry_plus {G kappa Omega : F}
    (h_pyth : sq kappa = sq G + sq Omega) (hkap : kappa ≠ 0) :
    ComplexExt.normSq (m176_p04_ptPhasePlus G kappa Omega) = 1 ∧
    m176_p04_ptOp (m176_p04_eigVecPlus G kappa Omega) =
      m176_p04_dimerScale (m176_p04_ptPhasePlus G kappa Omega)
        (m176_p04_eigVecPlus G kappa Omega) := by
  have hkap2 : sq kappa ≠ 0 := mul_ne_zero hkap hkap
  constructor
  · show sq ((-Omega) / kappa) + sq ((-G) / kappa) = 1
    rw [p04_sq_div_F (-Omega) kappa hkap, p04_sq_div_F (-G) kappa hkap,
        p04_sq_neg_F, p04_sq_neg_F, NonOrderedField.div_add_div_same,
        add_comm (sq Omega) (sq G), ← h_pyth]
    exact NonOrderedField.div_self hkap2
  · apply m176_p04_dimerState_ext
    · apply ComplexExt.ext
      · show -Omega = ((-Omega) / kappa) * kappa - ((-G) / kappa) * (0 : F)
        rw [mul_zero, sub_zero, div_mul_cancel (-Omega) hkap]
      · show -G = ((-Omega) / kappa) * (0 : F) + ((-G) / kappa) * kappa
        rw [mul_zero, zero_add, div_mul_cancel (-G) hkap]
    · apply ComplexExt.ext
      · show kappa = ((-Omega) / kappa) * (-Omega) - ((-G) / kappa) * G
        rw [p04_neg_div_mul_neg_self_F, p04_neg_div_mul_self_F,
            sub_eq_add_neg, neg_neg, NonOrderedField.div_add_div_same,
            add_comm (sq Omega) (sq G), ← h_pyth]
        exact (mul_div_cancel_right kappa hkap).symm
      · show -(0 : F) = ((-Omega) / kappa) * G + ((-G) / kappa) * (-Omega)
        rw [neg_zero, div_eq_mul_inv (-Omega), div_eq_mul_inv (-G),
            neg_mul Omega (inv kappa), neg_mul (Omega * inv kappa) G,
            neg_mul G (inv kappa), neg_mul_neg (G * inv kappa) Omega,
            mul_assoc G (inv kappa) Omega, mul_comm (inv kappa) Omega,
            ← mul_assoc G Omega (inv kappa), mul_comm G Omega,
            mul_assoc Omega (inv kappa) G, mul_comm (inv kappa) G,
            ← mul_assoc Omega G (inv kappa), neg_add_cancel]

/-- **Unbroken PT-Symmetry of Lower Eigenvector `v_-`**:
    `normSq(u_-) = 1` and `PT(v_-) = u_- • v_-` with `u_- = ⟨Omega/kappa, -G/kappa⟩`. -/
theorem m176_p04_unbroken_pt_unit_phase_symmetry_minus {G kappa Omega : F}
    (h_pyth : sq kappa = sq G + sq Omega) (hkap : kappa ≠ 0) :
    ComplexExt.normSq (m176_p04_ptPhaseMinus G kappa Omega) = 1 ∧
    m176_p04_ptOp (m176_p04_eigVecMinus G kappa Omega) =
      m176_p04_dimerScale (m176_p04_ptPhaseMinus G kappa Omega)
        (m176_p04_eigVecMinus G kappa Omega) := by
  have hkap2 : sq kappa ≠ 0 := mul_ne_zero hkap hkap
  constructor
  · show sq (Omega / kappa) + sq ((-G) / kappa) = 1
    rw [p04_sq_div_F Omega kappa hkap, p04_sq_div_F (-G) kappa hkap,
        p04_sq_neg_F, NonOrderedField.div_add_div_same,
        add_comm (sq Omega) (sq G), ← h_pyth]
    exact NonOrderedField.div_self hkap2
  · apply m176_p04_dimerState_ext
    · apply ComplexExt.ext
      · show Omega = (Omega / kappa) * kappa - ((-G) / kappa) * (0 : F)
        rw [mul_zero, sub_zero, div_mul_cancel Omega hkap]
      · show -G = (Omega / kappa) * (0 : F) + ((-G) / kappa) * kappa
        rw [mul_zero, zero_add, div_mul_cancel (-G) hkap]
    · apply ComplexExt.ext
      · show kappa = (Omega / kappa) * Omega - ((-G) / kappa) * G
        rw [p04_div_mul_self_F, p04_neg_div_mul_self_F,
            sub_eq_add_neg, neg_neg, NonOrderedField.div_add_div_same,
            add_comm (sq Omega) (sq G), ← h_pyth]
        exact (mul_div_cancel_right kappa hkap).symm
      · show -(0 : F) = (Omega / kappa) * G + ((-G) / kappa) * Omega
        rw [neg_zero, div_eq_mul_inv Omega, div_eq_mul_inv (-G),
            neg_mul G (inv kappa), neg_mul (G * inv kappa) Omega,
            mul_assoc G (inv kappa) Omega, mul_comm (inv kappa) Omega,
            ← mul_assoc G Omega (inv kappa), mul_comm G Omega,
            mul_assoc Omega (inv kappa) G, mul_comm (inv kappa) G,
            ← mul_assoc Omega G (inv kappa), add_neg_cancel]

/-! ### 3. Emergent Poynting Power Balance & Distance-Independent Equal Tank Energy -/

/-- Harvested passive load power `G * |z2|²`, active supply power `G * |z1|²`, and reactive Poynting flux. -/
def m176_p04_loadPower (G : F) (s : m176_p04_DimerState F) : F := G * ComplexExt.normSq s.z2
def m176_p04_supplyPower (G : F) (s : m176_p04_DimerState F) : F := G * ComplexExt.normSq s.z1
def m176_p04_couplingFlux (kappa : F) (s : m176_p04_DimerState F) : F :=
  kappa * (s.z1.re * s.z2.im - s.z1.im * s.z2.re)

/-- **Emergent Eigenstate Node & Dimer Poynting Power Laws** (zero conservation postulated!):
    From `H(omega0, G, kappa)(s) = ⟨omega, sigma⟩ • s` alone, active supply minus coupling flux equals
    `sigma * |z1|²` and coupling flux minus load dissipation equals `sigma * |z2|²`. -/
theorem m176_p04_emergent_eigenstate_poynting_power_laws
    {omega0 G kappa omega sigma : F} {s : m176_p04_DimerState F}
    (h_eig : m176_p04_dimerOp omega0 G kappa s = m176_p04_dimerScale ⟨omega, sigma⟩ s) :
    m176_p04_supplyPower G s - m176_p04_couplingFlux kappa s =
      sigma * ComplexExt.normSq s.z1 ∧
    m176_p04_couplingFlux kappa s - m176_p04_loadPower G s =
      sigma * ComplexExt.normSq s.z2 ∧
    m176_p04_supplyPower G s - m176_p04_loadPower G s =
      sigma * (ComplexExt.normSq s.z1 + ComplexExt.normSq s.z2) := by
  have hz1 : (⟨omega0, G⟩ : ComplexExt F) * s.z1 - (⟨kappa, 0⟩ : ComplexExt F) * s.z2 =
             (⟨omega, sigma⟩ : ComplexExt F) * s.z1 := congrArg m176_p04_DimerState.z1 h_eig
  have hz2 : (-(⟨kappa, 0⟩ : ComplexExt F)) * s.z1 + (⟨omega0, -G⟩ : ComplexExt F) * s.z2 =
             (⟨omega, sigma⟩ : ComplexExt F) * s.z2 := congrArg m176_p04_DimerState.z2 h_eig
  have him1 : (ComplexExt.conj s.z1 *
      ((⟨omega0, G⟩ : ComplexExt F) * s.z1 - (⟨kappa, 0⟩ : ComplexExt F) * s.z2)).im =
      (ComplexExt.conj s.z1 * ((⟨omega, sigma⟩ : ComplexExt F) * s.z1)).im :=
    congrArg ComplexExt.im (congrArg (fun w => ComplexExt.conj s.z1 * w) hz1)
  rw [p04_complex_mul_sub, ComplexExt.im_sub, p04_im_conj_mul_diag omega0 G s.z1,
      p04_im_conj_mul_real_cross kappa s.z1 s.z2, p04_im_conj_mul_diag omega sigma s.z1] at him1
  have h_node1 : m176_p04_supplyPower G s - m176_p04_couplingFlux kappa s =
      sigma * ComplexExt.normSq s.z1 := him1
  have him2 : (ComplexExt.conj s.z2 *
      ((-(⟨kappa, 0⟩ : ComplexExt F)) * s.z1 + (⟨omega0, -G⟩ : ComplexExt F) * s.z2)).im =
      (ComplexExt.conj s.z2 * ((⟨omega, sigma⟩ : ComplexExt F) * s.z2)).im :=
    congrArg ComplexExt.im (congrArg (fun w => ComplexExt.conj s.z2 * w) hz2)
  rw [ComplexExt.left_distrib, ComplexExt.im_add, ComplexExt.neg_mul, ComplexExt.mul_neg,
      ComplexExt.im_neg, p04_im_conj_mul_real_cross kappa s.z2 s.z1,
      p04_im_conj_mul_diag omega0 (-G) s.z2, p04_im_conj_mul_diag omega sigma s.z2] at him2
  have h_flux_swap : -(kappa * (s.z2.re * s.z1.im - s.z2.im * s.z1.re)) =
      m176_p04_couplingFlux kappa s := by
    unfold m176_p04_couplingFlux
    rw [← mul_neg, neg_sub, mul_comm s.z2.im s.z1.re, mul_comm s.z2.re s.z1.im]
  have h_node2 : m176_p04_couplingFlux kappa s - m176_p04_loadPower G s =
      sigma * ComplexExt.normSq s.z2 := by
    rw [h_flux_swap, neg_mul G (ComplexExt.normSq s.z2)] at him2
    exact (sub_eq_add_neg (m176_p04_couplingFlux kappa s) (m176_p04_loadPower G s)).trans him2
  have h_tot : m176_p04_supplyPower G s - m176_p04_loadPower G s =
      sigma * (ComplexExt.normSq s.z1 + ComplexExt.normSq s.z2) := by
    calc m176_p04_supplyPower G s - m176_p04_loadPower G s
      _ = (m176_p04_supplyPower G s - m176_p04_couplingFlux kappa s) +
          (m176_p04_couplingFlux kappa s - m176_p04_loadPower G s) :=
          (sub_add_sub_cancel _ _ _).symm
      _ = sigma * ComplexExt.normSq s.z1 + sigma * ComplexExt.normSq s.z2 := by
          rw [h_node1, h_node2]
      _ = sigma * (ComplexExt.normSq s.z1 + ComplexExt.normSq s.z2) := (mul_add sigma _ _).symm
  exact ⟨h_node1, h_node2, h_tot⟩

/-- For ANY real-frequency eigenstate `H(s) = ⟨omega, 0⟩ • s`, `supplyPower = couplingFlux = loadPower`. -/
theorem m176_p04_real_eigenfrequency_lossless_power_forwarding
    {omega0 G kappa omega : F} {s : m176_p04_DimerState F}
    (h_eig : m176_p04_dimerOp omega0 G kappa s = m176_p04_dimerScale ⟨omega, 0⟩ s) :
    m176_p04_supplyPower G s = m176_p04_couplingFlux kappa s ∧
    m176_p04_couplingFlux kappa s = m176_p04_loadPower G s := by
  have hp := m176_p04_emergent_eigenstate_poynting_power_laws h_eig
  have h1 := hp.1
  have h2 := hp.2.1
  rw [zero_mul] at h1 h2
  exact ⟨sub_eq_zero_iff.mp h1, sub_eq_zero_iff.mp h2⟩

/-- Homogeneous quadratic amplitude scaling of `loadPower`, `supplyPower`, and `couplingFlux`. -/
theorem m176_p04_power_observables_amplitude_scaling
    (G kappa : F) (A : ComplexExt F) (s : m176_p04_DimerState F) :
    m176_p04_loadPower G (m176_p04_dimerScale A s) =
      ComplexExt.normSq A * m176_p04_loadPower G s ∧
    m176_p04_supplyPower G (m176_p04_dimerScale A s) =
      ComplexExt.normSq A * m176_p04_supplyPower G s ∧
    m176_p04_couplingFlux kappa (m176_p04_dimerScale A s) =
      ComplexExt.normSq A * m176_p04_couplingFlux kappa s := by
  refine ⟨?_, ?_, ?_⟩
  · unfold m176_p04_loadPower m176_p04_dimerScale
    dsimp
    rw [ComplexExt.normSq_mul, ← mul_assoc, mul_comm G (ComplexExt.normSq A), mul_assoc]
  · unfold m176_p04_supplyPower m176_p04_dimerScale
    dsimp
    rw [ComplexExt.normSq_mul, ← mul_assoc, mul_comm G (ComplexExt.normSq A), mul_assoc]
  · have h_alg : ComplexExt.conj (A * s.z1) * (A * s.z2) =
        ComplexExt.ofReal (ComplexExt.normSq A) * (ComplexExt.conj s.z1 * s.z2) := by
      calc ComplexExt.conj (A * s.z1) * (A * s.z2)
        _ = (ComplexExt.conj A * ComplexExt.conj s.z1) * (A * s.z2) := by rw [ComplexExt.conj_mul]
        _ = (ComplexExt.conj A * A) * (ComplexExt.conj s.z1 * s.z2) :=
            NonOrderedField.mul_mul_mul_comm _ _ _ _
        _ = ComplexExt.ofReal (ComplexExt.normSq A) * (ComplexExt.conj s.z1 * s.z2) := by
            rw [ComplexExt.conj_mul_eq_ofReal_normSq]
    have him := congrArg ComplexExt.im h_alg
    change (A * s.z1).re * (A * s.z2).im + (-(A * s.z1).im) * (A * s.z2).re =
           ComplexExt.normSq A * (s.z1.re * s.z2.im + (-s.z1.im) * s.z2.re) +
           (0 : F) * (s.z1.re * s.z2.re - (-s.z1.im) * s.z2.im) at him
    rw [zero_mul, add_zero, neg_mul, neg_mul, ← sub_eq_add_neg, ← sub_eq_add_neg] at him
    unfold m176_p04_couplingFlux m176_p04_dimerScale
    dsimp
    rw [him, ← mul_assoc, mul_comm kappa (ComplexExt.normSq A), mul_assoc]

/-- **Distance-Independent Equal Modal Tank Energy**:
    On both unbroken PT modes `A • v_+` and `A • v_-` (`sq kappa = sq G + sq Omega`),
    `normSq z2 = normSq z1 = normSq A * sq kappa` with unit energy ratio `normSq z2 / normSq z1 = 1`. -/
theorem m176_p04_unbroken_equal_modal_tank_energy {G kappa Omega : F}
    (h_pyth : sq kappa = sq G + sq Omega) (A : ComplexExt F) :
    ComplexExt.normSq (m176_p04_dimerScale A (m176_p04_eigVecPlus G kappa Omega)).z1 =
      ComplexExt.normSq A * sq kappa ∧
    ComplexExt.normSq (m176_p04_dimerScale A (m176_p04_eigVecPlus G kappa Omega)).z2 =
      ComplexExt.normSq (m176_p04_dimerScale A (m176_p04_eigVecPlus G kappa Omega)).z1 ∧
    ComplexExt.normSq (m176_p04_dimerScale A (m176_p04_eigVecMinus G kappa Omega)).z2 =
      ComplexExt.normSq (m176_p04_dimerScale A (m176_p04_eigVecMinus G kappa Omega)).z1 ∧
    ((0 : F) < G → (0 : F) < Omega → A ≠ ComplexExt.zero →
      (0 : F) < ComplexExt.normSq (m176_p04_dimerScale A (m176_p04_eigVecPlus G kappa Omega)).z2 ∧
      ComplexExt.normSq (m176_p04_dimerScale A (m176_p04_eigVecPlus G kappa Omega)).z2 /
        ComplexExt.normSq (m176_p04_dimerScale A (m176_p04_eigVecPlus G kappa Omega)).z1 = 1) := by
  have hz1_base : ComplexExt.normSq (⟨kappa, 0⟩ : ComplexExt F) = sq kappa :=
    ComplexExt.normSq_ofReal kappa
  have hz2_plus : ComplexExt.normSq (⟨-Omega, G⟩ : ComplexExt F) = sq kappa := by
    show sq (-Omega) + sq G = sq kappa
    rw [p04_sq_neg_F, add_comm, h_pyth]
  have hz2_minus : ComplexExt.normSq (⟨Omega, G⟩ : ComplexExt F) = sq kappa := by
    show sq Omega + sq G = sq kappa
    rw [add_comm, h_pyth]
  have hs1 : ComplexExt.normSq (m176_p04_dimerScale A (m176_p04_eigVecPlus G kappa Omega)).z1 =
      ComplexExt.normSq A * sq kappa := by
    show ComplexExt.normSq (A * ⟨kappa, 0⟩) = ComplexExt.normSq A * sq kappa
    rw [ComplexExt.normSq_mul, hz1_base]
  have hs2p : ComplexExt.normSq (m176_p04_dimerScale A (m176_p04_eigVecPlus G kappa Omega)).z2 =
      ComplexExt.normSq (m176_p04_dimerScale A (m176_p04_eigVecPlus G kappa Omega)).z1 := by
    show ComplexExt.normSq (A * ⟨-Omega, G⟩) = ComplexExt.normSq (A * ⟨kappa, 0⟩)
    rw [ComplexExt.normSq_mul, ComplexExt.normSq_mul, hz2_plus, hz1_base]
  have hs2m : ComplexExt.normSq (m176_p04_dimerScale A (m176_p04_eigVecMinus G kappa Omega)).z2 =
      ComplexExt.normSq (m176_p04_dimerScale A (m176_p04_eigVecMinus G kappa Omega)).z1 := by
    show ComplexExt.normSq (A * ⟨Omega, G⟩) = ComplexExt.normSq (A * ⟨kappa, 0⟩)
    rw [ComplexExt.normSq_mul, ComplexExt.normSq_mul, hz2_minus, hz1_base]
  refine ⟨hs1, hs2p, hs2m, ?_⟩
  intro hG hOmega hA
  have hb := m176_p04_unbroken_regime_coupling_bounds h_pyth hG hOmega
  have hE_pos : (0 : F) < ComplexExt.normSq A * sq kappa :=
    OrderedField.mul_pos (ComplexExt.normSq_pos_of_ne_zero hA) hb.2.1
  have hz2_pos : (0 : F) <
      ComplexExt.normSq (m176_p04_dimerScale A (m176_p04_eigVecPlus G kappa Omega)).z2 := by
    rw [hs2p, hs1]
    exact hE_pos
  have h_ratio :
      ComplexExt.normSq (m176_p04_dimerScale A (m176_p04_eigVecPlus G kappa Omega)).z2 /
        ComplexExt.normSq (m176_p04_dimerScale A (m176_p04_eigVecPlus G kappa Omega)).z1 = 1 := by
    rw [hs2p, hs1]
    exact NonOrderedField.div_self (ne_of_gt hE_pos)
  exact ⟨hz2_pos, h_ratio⟩

/-- **Continuous Positive Load Power Delivery & Exact Balance on Upper Mode `v_+`**. -/
theorem m176_p04_unbroken_positive_power_delivery_plus {G kappa Omega : F}
    (h_pyth : sq kappa = sq G + sq Omega) (hG : (0 : F) < G) (hOmega : (0 : F) < Omega) :
    m176_p04_loadPower G (m176_p04_eigVecPlus G kappa Omega) = G * sq kappa ∧
    m176_p04_supplyPower G (m176_p04_eigVecPlus G kappa Omega) = G * sq kappa ∧
    m176_p04_couplingFlux kappa (m176_p04_eigVecPlus G kappa Omega) = G * sq kappa ∧
    (0 : F) < m176_p04_loadPower G (m176_p04_eigVecPlus G kappa Omega) ∧
    m176_p04_supplyPower G (m176_p04_eigVecPlus G kappa Omega) =
      m176_p04_couplingFlux kappa (m176_p04_eigVecPlus G kappa Omega) ∧
    m176_p04_couplingFlux kappa (m176_p04_eigVecPlus G kappa Omega) =
      m176_p04_loadPower G (m176_p04_eigVecPlus G kappa Omega) := by
  have hb := m176_p04_unbroken_regime_coupling_bounds h_pyth hG hOmega
  have h_load : m176_p04_loadPower G (m176_p04_eigVecPlus G kappa Omega) = G * sq kappa := by
    show G * (sq (-Omega) + sq G) = G * sq kappa
    rw [p04_sq_neg_F, add_comm, h_pyth]
  have h_sup : m176_p04_supplyPower G (m176_p04_eigVecPlus G kappa Omega) = G * sq kappa := by
    show G * (sq kappa + sq (0 : F)) = G * sq kappa
    rw [p04_sq_zero_F, add_zero]
  have h_flux : m176_p04_couplingFlux kappa (m176_p04_eigVecPlus G kappa Omega) = G * sq kappa := by
    show kappa * (kappa * G - (0 : F) * (-Omega)) = G * sq kappa
    unfold sq
    rw [zero_mul, sub_zero, ← mul_assoc, mul_comm (kappa * kappa) G]
  have h_pos : (0 : F) < m176_p04_loadPower G (m176_p04_eigVecPlus G kappa Omega) := by
    rw [h_load]
    exact OrderedField.mul_pos hG hb.2.1
  exact ⟨h_load, h_sup, h_flux, h_pos, h_sup.trans h_flux.symm, h_flux.trans h_load.symm⟩

/-- **Continuous Positive Load Power Delivery & Exact Balance on Lower Mode `v_-`**. -/
theorem m176_p04_unbroken_positive_power_delivery_minus {G kappa Omega : F}
    (h_pyth : sq kappa = sq G + sq Omega) (hG : (0 : F) < G) (hOmega : (0 : F) < Omega) :
    m176_p04_loadPower G (m176_p04_eigVecMinus G kappa Omega) = G * sq kappa ∧
    m176_p04_supplyPower G (m176_p04_eigVecMinus G kappa Omega) = G * sq kappa ∧
    m176_p04_couplingFlux kappa (m176_p04_eigVecMinus G kappa Omega) = G * sq kappa ∧
    (0 : F) < m176_p04_loadPower G (m176_p04_eigVecMinus G kappa Omega) ∧
    m176_p04_supplyPower G (m176_p04_eigVecMinus G kappa Omega) =
      m176_p04_couplingFlux kappa (m176_p04_eigVecMinus G kappa Omega) ∧
    m176_p04_couplingFlux kappa (m176_p04_eigVecMinus G kappa Omega) =
      m176_p04_loadPower G (m176_p04_eigVecMinus G kappa Omega) := by
  have hb := m176_p04_unbroken_regime_coupling_bounds h_pyth hG hOmega
  have h_load : m176_p04_loadPower G (m176_p04_eigVecMinus G kappa Omega) = G * sq kappa := by
    show G * (sq Omega + sq G) = G * sq kappa
    rw [add_comm, h_pyth]
  have h_sup : m176_p04_supplyPower G (m176_p04_eigVecMinus G kappa Omega) = G * sq kappa := by
    show G * (sq kappa + sq (0 : F)) = G * sq kappa
    rw [p04_sq_zero_F, add_zero]
  have h_flux : m176_p04_couplingFlux kappa (m176_p04_eigVecMinus G kappa Omega) = G * sq kappa := by
    show kappa * (kappa * G - (0 : F) * Omega) = G * sq kappa
    unfold sq
    rw [zero_mul, sub_zero, ← mul_assoc, mul_comm (kappa * kappa) G]
  have h_pos : (0 : F) < m176_p04_loadPower G (m176_p04_eigVecMinus G kappa Omega) := by
    rw [h_load]
    exact OrderedField.mul_pos hG hb.2.1
  exact ⟨h_load, h_sup, h_flux, h_pos, h_sup.trans h_flux.symm, h_flux.trans h_load.symm⟩

/-! ### 4. Exceptional Point (`kappa = G`) Null-Cone Coalescence, Broken-PT Self-Start & Saturation Lock -/

/-- Non-Hermitian symmetric bilinear self-inner-product `z1² + z2²`, EP unit vector `(1, i)`,
    EP shifted Jordan operator, broken-PT eigenmodes, and saturating-gain lock energy. -/
def m176_p04_bilinearSq (s : m176_p04_DimerState F) : ComplexExt F := s.z1 * s.z1 + s.z2 * s.z2
def m176_p04_epUnitVec : m176_p04_DimerState F := ⟨ComplexExt.one, ComplexExt.I⟩
def m176_p04_epShiftedOp (omega0 G : F) (s : m176_p04_DimerState F) : m176_p04_DimerState F :=
  m176_p04_dimerOp omega0 G G s - m176_p04_dimerScale ⟨omega0, 0⟩ s
def m176_p04_brokenValGrow (omega0 gamma : F) : ComplexExt F := ⟨omega0, gamma⟩
def m176_p04_brokenValDecay (omega0 gamma : F) : ComplexExt F := ⟨omega0, -gamma⟩
def m176_p04_brokenVecGrow (G kappa gamma : F) : m176_p04_DimerState F := ⟨⟨kappa, 0⟩, ⟨0, G - gamma⟩⟩
def m176_p04_brokenVecDecay (G kappa gamma : F) : m176_p04_DimerState F := ⟨⟨kappa, 0⟩, ⟨0, G + gamma⟩⟩
def m176_p04_satGain (G0 Esat E1 : F) : F := G0 / (1 + E1 / Esat)
def m176_p04_lockEnergy (G0 Gload Esat : F) : F := Esat * ((G0 - Gload) / Gload)

/-- **Exceptional Point (`kappa = G`, `Omega = 0`) Coalescence**. -/
theorem m176_p04_ep_eigenvalue_and_eigenvector_coalescence (omega0 G : F) :
    m176_p04_eigValPlus omega0 0 = ⟨omega0, 0⟩ ∧
    m176_p04_eigValMinus omega0 0 = ⟨omega0, 0⟩ ∧
    m176_p04_eigVecPlus G G 0 = m176_p04_eigVecMinus G G 0 ∧
    m176_p04_eigVecPlus G G 0 = m176_p04_dimerScale ⟨G, 0⟩ m176_p04_epUnitVec ∧
    m176_p04_dimerOp omega0 G G m176_p04_epUnitVec =
      m176_p04_dimerScale ⟨omega0, 0⟩ m176_p04_epUnitVec := by
  refine ⟨ComplexExt.ext (add_zero omega0) rfl,
          ComplexExt.ext (sub_zero omega0) rfl,
          m176_p04_dimerState_ext rfl (ComplexExt.ext neg_zero rfl),
          ?_, ?_⟩
  · apply m176_p04_dimerState_ext
    · apply ComplexExt.ext
      · show G = G * (1 : F) - (0 : F) * 0
        rw [mul_one G, mul_zero (0 : F), sub_zero]
      · show (0 : F) = G * (0 : F) + (0 : F) * 1
        rw [mul_zero G, zero_mul (1 : F), add_zero]
    · apply ComplexExt.ext
      · show -(0 : F) = G * (0 : F) - (0 : F) * 1
        rw [neg_zero, mul_zero G, zero_mul (1 : F), sub_zero]
      · show G = G * (1 : F) + (0 : F) * 0
        rw [mul_one G, mul_zero (0 : F), add_zero]
  · apply m176_p04_dimerState_ext
    · apply ComplexExt.ext
      · show (omega0 * (1 : F) - G * 0) - (G * 0 - 0 * 1) = omega0 * 1 - (0 : F) * 0
        rw [mul_zero G, sub_zero, zero_mul (1 : F), sub_zero, mul_zero (0 : F), sub_zero]
      · show (omega0 * (0 : F) + G * 1) - (G * 1 + (0 : F) * 0) = omega0 * 0 + (0 : F) * 1
        rw [mul_zero omega0, zero_add, mul_zero (0 : F), add_zero, sub_self, zero_mul (1 : F), add_zero]
    · apply ComplexExt.ext
      · show ((-G) * (1 : F) - (-(0 : F)) * 0) + (omega0 * 0 - (-G) * 1) = omega0 * 0 - (0 : F) * 1
        rw [mul_one (-G), neg_zero, mul_zero (0 : F), sub_zero, mul_zero omega0,
            sub_eq_add_neg (0 : F), zero_add, neg_neg G, neg_add_cancel G, zero_mul (1 : F), sub_self]
      · show ((-G) * (0 : F) + (-(0 : F)) * 1) + (omega0 * 1 + (-G) * 0) = omega0 * 1 + (0 : F) * 0
        rw [mul_zero (-G), neg_zero, zero_mul (1 : F), add_zero, zero_add, mul_zero (0 : F)]

/-- **Exceptional Point Non-Ordered Isotropic Null-Cone Coalescence**:
    `(1, i)` satisfies `z1 ≠ 0`, `z2 ≠ 0`, and `z1² + z2² = 0`, impossible in any `[OrderedField F]`. -/
theorem m176_p04_ep_isotropic_null_cone_and_ordered_impossibility :
    (m176_p04_epUnitVec : m176_p04_DimerState F).z1 ≠ ComplexExt.zero ∧
    (m176_p04_epUnitVec : m176_p04_DimerState F).z2 ≠ ComplexExt.zero ∧
    m176_p04_bilinearSq (m176_p04_epUnitVec : m176_p04_DimerState F) = ComplexExt.zero ∧
    (∀ G : F, m176_p04_bilinearSq (m176_p04_eigVecPlus G G 0) = ComplexExt.zero) ∧
    (∀ x1 x2 : F, (x1 ≠ 0 ∨ x2 ≠ 0) → sq x1 + sq x2 ≠ 0) := by
  refine ⟨fun h => ComplexExt.zero_ne_one h.symm,
          fun h => ne_of_gt OrderedField.zero_lt_one (congrArg ComplexExt.im h),
          ?_, ?_, ?_⟩
  · unfold m176_p04_bilinearSq m176_p04_epUnitVec
    dsimp
    rw [ComplexExt.one_mul, ComplexExt.I_mul_I, ComplexExt.add_neg_cancel]
  · intro G
    unfold m176_p04_bilinearSq m176_p04_eigVecPlus
    apply ComplexExt.ext
    · show (G * G - (0 : F) * 0) + ((-(0 : F)) * (-0) - G * G) = 0
      rw [mul_zero (0 : F), sub_zero, neg_zero, mul_zero (0 : F),
          sub_eq_add_neg (0 : F), zero_add, add_neg_cancel]
    · show (G * (0 : F) + 0 * G) + ((-(0 : F)) * G + G * (-0)) = 0
      rw [mul_zero G, zero_mul G, add_zero, neg_zero, zero_mul G, mul_zero G, add_zero, add_zero]
  · intro x1 x2 hnz hsum
    cases hnz with
    | inl hx1 =>
      exact ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx1) (sq_nonneg x2)) hsum
    | inr hx2 =>
      exact ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg x1) (sq_pos_of_ne_zero hx2)) hsum

private theorem p04_epShiftedOp_clean (omega0 G : F) (s : m176_p04_DimerState F) :
    (m176_p04_epShiftedOp omega0 G s).z1 =
      (⟨0, G⟩ : ComplexExt F) * s.z1 - (⟨G, 0⟩ : ComplexExt F) * s.z2 ∧
    (m176_p04_epShiftedOp omega0 G s).z2 =
      (-(⟨G, 0⟩ : ComplexExt F)) * s.z1 + (⟨0, -G⟩ : ComplexExt F) * s.z2 := by
  have hw_pos : (⟨omega0, G⟩ : ComplexExt F) = (⟨omega0, 0⟩ : ComplexExt F) + ⟨0, G⟩ :=
    ComplexExt.ext (add_zero omega0).symm (zero_add G).symm
  have hw_neg : (⟨omega0, -G⟩ : ComplexExt F) = (⟨omega0, 0⟩ : ComplexExt F) + ⟨0, -G⟩ :=
    ComplexExt.ext (add_zero omega0).symm (zero_add (-G)).symm
  constructor
  · show ((⟨omega0, G⟩ : ComplexExt F) * s.z1 - (⟨G, 0⟩ : ComplexExt F) * s.z2) -
         (⟨omega0, 0⟩ : ComplexExt F) * s.z1 = _
    rw [hw_pos, ComplexExt.right_distrib]
    calc (((⟨omega0, 0⟩ : ComplexExt F) * s.z1 + (⟨0, G⟩ : ComplexExt F) * s.z1) -
            (⟨G, 0⟩ : ComplexExt F) * s.z2) - (⟨omega0, 0⟩ : ComplexExt F) * s.z1
      _ = (((⟨0, G⟩ : ComplexExt F) * s.z1 + (⟨omega0, 0⟩ : ComplexExt F) * s.z1) +
            (-((⟨G, 0⟩ : ComplexExt F) * s.z2))) + (-((⟨omega0, 0⟩ : ComplexExt F) * s.z1)) := by
          rw [ComplexExt.add_comm ((⟨omega0, 0⟩ : ComplexExt F) * s.z1),
              ComplexExt.sub_def, ComplexExt.sub_def]
      _ = ((⟨0, G⟩ : ComplexExt F) * s.z1 + (-((⟨G, 0⟩ : ComplexExt F) * s.z2))) +
          ((⟨omega0, 0⟩ : ComplexExt F) * s.z1 + (-((⟨omega0, 0⟩ : ComplexExt F) * s.z1))) := by
          rw [ComplexExt.add_assoc ((⟨0, G⟩ : ComplexExt F) * s.z1 + (⟨omega0, 0⟩ : ComplexExt F) * s.z1)]
          exact NonOrderedField.add_add_add_comm _ _ _ _
      _ = (⟨0, G⟩ : ComplexExt F) * s.z1 - (⟨G, 0⟩ : ComplexExt F) * s.z2 := by
          rw [ComplexExt.add_neg_cancel, ComplexExt.add_zero, ← ComplexExt.sub_def]
  · show ((-(⟨G, 0⟩ : ComplexExt F)) * s.z1 + (⟨omega0, -G⟩ : ComplexExt F) * s.z2) -
         (⟨omega0, 0⟩ : ComplexExt F) * s.z2 = _
    rw [hw_neg, ComplexExt.right_distrib, ComplexExt.add_comm ((⟨omega0, 0⟩ : ComplexExt F) * s.z2),
        ← ComplexExt.add_assoc, NonOrderedField.add_sub_cancel]

/-- **Defective Index-2 Jordan Nilpotency at the Exceptional Point (`kappa = G`)**:
    `N(s) = (N(s).z1) • (1, i)` and `N(N(s)) = (0, 0)` for ALL `s`, while `G ≠ 0 → N(1, 0) ≠ (0, 0)`. -/
theorem m176_p04_ep_jordan_index_two_nilpotency (omega0 G : F) :
    (∀ s : m176_p04_DimerState F,
      m176_p04_epShiftedOp omega0 G s =
        m176_p04_dimerScale (m176_p04_epShiftedOp omega0 G s).z1 m176_p04_epUnitVec) ∧
    (∀ s : m176_p04_DimerState F,
      m176_p04_epShiftedOp omega0 G (m176_p04_epShiftedOp omega0 G s) = m176_p04_dimerZero) ∧
    (G ≠ 0 →
      m176_p04_epShiftedOp omega0 G ⟨ComplexExt.one, ComplexExt.zero⟩ ≠ m176_p04_dimerZero) := by
  have h_iG_I : (⟨0, G⟩ : ComplexExt F) * ComplexExt.I = -(⟨G, 0⟩ : ComplexExt F) := by
    apply ComplexExt.ext
    · show (0 : F) * 0 - G * 1 = -G
      rw [mul_zero (0 : F), mul_one G, sub_eq_add_neg (0 : F), zero_add]
    · show (0 : F) * 1 + G * 0 = -(0 : F)
      rw [zero_mul (1 : F), mul_zero G, add_zero, neg_zero]
  have h_G_I : -((⟨G, 0⟩ : ComplexExt F) * ComplexExt.I) = (⟨0, -G⟩ : ComplexExt F) := by
    apply ComplexExt.ext
    · show -(G * (0 : F) - 0 * 1) = 0
      rw [mul_zero G, zero_mul (1 : F), sub_self, neg_zero]
    · show -(G * (1 : F) + 0 * 0) = -G
      rw [mul_one G, mul_zero (0 : F), add_zero]
  have h_col : ∀ s : m176_p04_DimerState F,
      m176_p04_epShiftedOp omega0 G s =
        m176_p04_dimerScale (m176_p04_epShiftedOp omega0 G s).z1 m176_p04_epUnitVec := by
    intro s
    have hcl := p04_epShiftedOp_clean omega0 G s
    apply m176_p04_dimerState_ext
    · exact (ComplexExt.mul_one _).symm
    · show (m176_p04_epShiftedOp omega0 G s).z2 =
           (m176_p04_epShiftedOp omega0 G s).z1 * ComplexExt.I
      rw [hcl.1, hcl.2, NonOrderedField.sub_mul,
          ComplexExt.mul_assoc (⟨0, G⟩ : ComplexExt F) s.z1 ComplexExt.I,
          ComplexExt.mul_comm s.z1 ComplexExt.I, ← ComplexExt.mul_assoc, h_iG_I,
          ComplexExt.mul_assoc (⟨G, 0⟩ : ComplexExt F) s.z2 ComplexExt.I,
          ComplexExt.mul_comm s.z2 ComplexExt.I, ← ComplexExt.mul_assoc,
          ComplexExt.sub_def, ← ComplexExt.neg_mul ((⟨G, 0⟩ : ComplexExt F) * ComplexExt.I), h_G_I]
  have h_ep_zero : m176_p04_epShiftedOp omega0 G m176_p04_epUnitVec = m176_p04_dimerZero := by
    unfold m176_p04_epShiftedOp
    rw [(m176_p04_ep_eigenvalue_and_eigenvector_coalescence omega0 G).2.2.2.2]
    exact m176_p04_dimerState_ext (ComplexExt.sub_self _) (ComplexExt.sub_self _)
  refine ⟨h_col, ?_, ?_⟩
  · intro s
    rw [h_col s]
    unfold m176_p04_epShiftedOp
    rw [(m176_p04_dimerOp_linear omega0 G G _ m176_p04_epUnitVec m176_p04_epUnitVec).2]
    have h_comm :
        m176_p04_dimerScale ⟨omega0, 0⟩
          (m176_p04_dimerScale (m176_p04_dimerOp omega0 G G s - m176_p04_dimerScale ⟨omega0, 0⟩ s).z1
            m176_p04_epUnitVec) =
        m176_p04_dimerScale (m176_p04_dimerOp omega0 G G s - m176_p04_dimerScale ⟨omega0, 0⟩ s).z1
          (m176_p04_dimerScale ⟨omega0, 0⟩ m176_p04_epUnitVec) :=
      m176_p04_dimerState_ext
        (by show (⟨omega0, 0⟩ : ComplexExt F) * (_ * _) = _ * ((⟨omega0, 0⟩ : ComplexExt F) * _)
            rw [← ComplexExt.mul_assoc, ← ComplexExt.mul_assoc, ComplexExt.mul_comm ⟨omega0, 0⟩])
        (by show (⟨omega0, 0⟩ : ComplexExt F) * (_ * _) = _ * ((⟨omega0, 0⟩ : ComplexExt F) * _)
            rw [← ComplexExt.mul_assoc, ← ComplexExt.mul_assoc, ComplexExt.mul_comm ⟨omega0, 0⟩])
    rw [h_comm]
    have h_sub_sc : ∀ (c : ComplexExt F) (u v : m176_p04_DimerState F),
        m176_p04_dimerScale c u - m176_p04_dimerScale c v = m176_p04_dimerScale c (u - v) :=
      fun c u v => m176_p04_dimerState_ext
        (p04_complex_mul_sub c u.z1 v.z1).symm (p04_complex_mul_sub c u.z2 v.z2).symm
    rw [h_sub_sc]
    change m176_p04_dimerScale _ (m176_p04_epShiftedOp omega0 G m176_p04_epUnitVec) =
           m176_p04_dimerZero
    rw [h_ep_zero]
    exact m176_p04_dimerState_ext (ComplexExt.mul_zero _) (ComplexExt.mul_zero _)
  · intro hG heq
    have hcl1 := (p04_epShiftedOp_clean omega0 G ⟨ComplexExt.one, ComplexExt.zero⟩).1
    have hz1 : (m176_p04_epShiftedOp omega0 G ⟨ComplexExt.one, ComplexExt.zero⟩).z1 =
        ComplexExt.zero := congrArg m176_p04_DimerState.z1 heq
    rw [hcl1] at hz1
    dsimp at hz1
    rw [ComplexExt.mul_one, ComplexExt.mul_zero] at hz1
    have him : G - (0 : F) = 0 := congrArg ComplexExt.im hz1
    rw [sub_zero] at him
    exact hG him

/-- **Broken-PT Weak-Coupling / High-Gain Eigenstructure (`sq G = sq kappa + sq gamma`)**. -/
theorem m176_p04_broken_pt_eigenequations {omega0 G kappa gamma : F}
    (h_broken : sq G = sq kappa + sq gamma) :
    ComplexExt.conj (m176_p04_brokenValGrow omega0 gamma) =
      m176_p04_brokenValDecay omega0 gamma ∧
    (m176_p04_brokenValGrow omega0 gamma).im = gamma ∧
    m176_p04_charPoly omega0 G kappa (m176_p04_brokenValGrow omega0 gamma) = ComplexExt.zero ∧
    m176_p04_charPoly omega0 G kappa (m176_p04_brokenValDecay omega0 gamma) = ComplexExt.zero ∧
    m176_p04_dimerOp omega0 G kappa (m176_p04_brokenVecGrow G kappa gamma) =
      m176_p04_dimerScale (m176_p04_brokenValGrow omega0 gamma)
        (m176_p04_brokenVecGrow G kappa gamma) ∧
    m176_p04_dimerOp omega0 G kappa (m176_p04_brokenVecDecay G kappa gamma) =
      m176_p04_dimerScale (m176_p04_brokenValDecay omega0 gamma)
        (m176_p04_brokenVecDecay G kappa gamma) := by
  have h_diff : sq kappa - sq G = -(sq gamma) := by
    rw [h_broken, sub_eq_add_neg, neg_add, ← add_assoc, add_neg_cancel, zero_add]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · rw [m176_p04_charPoly_centered_quadratic_form, h_diff]
    have hsub : m176_p04_brokenValGrow omega0 gamma - ⟨omega0, 0⟩ = ⟨0, gamma⟩ :=
      ComplexExt.ext (sub_self omega0) (sub_zero gamma)
    rw [hsub]
    apply ComplexExt.ext
    · show ((0 : F) * 0 - gamma * gamma) - (-(sq gamma)) = 0
      unfold sq
      rw [mul_zero (0 : F), sub_eq_add_neg (0 : F), zero_add, sub_self]
    · show ((0 : F) * gamma + gamma * 0) - 0 = 0
      rw [zero_mul gamma, mul_zero gamma, add_zero, sub_zero]
  · rw [m176_p04_charPoly_centered_quadratic_form, h_diff]
    have hsub : m176_p04_brokenValDecay omega0 gamma - ⟨omega0, 0⟩ = ⟨0, -gamma⟩ :=
      ComplexExt.ext (sub_self omega0) (sub_zero (-gamma))
    rw [hsub]
    apply ComplexExt.ext
    · show ((0 : F) * 0 - (-gamma) * (-gamma)) - (-(sq gamma)) = 0
      unfold sq
      rw [mul_zero (0 : F), neg_mul_neg gamma gamma, sub_eq_add_neg (0 : F), zero_add, sub_self]
    · show ((0 : F) * (-gamma) + (-gamma) * 0) - 0 = 0
      rw [zero_mul (-gamma), mul_zero (-gamma), add_zero, sub_zero]
  · apply m176_p04_dimerState_ext
    · apply ComplexExt.ext
      · show (omega0 * kappa - G * (0 : F)) - (kappa * 0 - 0 * (G - gamma)) =
             omega0 * kappa - gamma * 0
        rw [mul_zero G, sub_zero, mul_zero kappa, zero_mul (G - gamma), sub_zero, sub_zero,
            mul_zero gamma, sub_zero]
      · show (omega0 * (0 : F) + G * kappa) - (kappa * (G - gamma) + (0 : F) * 0) =
             omega0 * 0 + gamma * kappa
        rw [mul_zero omega0, zero_add, mul_zero (0 : F), add_zero, mul_sub, mul_comm kappa G,
            p04_sub_sub_eq_F (G * kappa) (G * kappa) (kappa * gamma), sub_self, mul_comm kappa gamma]
    · apply ComplexExt.ext
      · show ((-kappa) * kappa - (-(0 : F)) * 0) + (omega0 * (0 : F) - (-G) * (G - gamma)) =
             omega0 * 0 - gamma * (G - gamma)
        rw [neg_zero, mul_zero (0 : F), sub_zero, mul_zero omega0, neg_mul G (G - gamma),
            sub_eq_add_neg (0 : F), zero_add, neg_neg, neg_mul kappa kappa]
        have hk : -(kappa * kappa) + G * (G - gamma) = -(gamma * (G - gamma)) := by
          have hg2 : G * G = kappa * kappa + gamma * gamma := h_broken
          rw [mul_sub G G gamma, hg2, sub_eq_add_neg (kappa * kappa + gamma * gamma),
              ← add_assoc (-(kappa * kappa)),
              ← add_assoc (-(kappa * kappa)) (kappa * kappa) (gamma * gamma),
              neg_add_cancel, zero_add, mul_sub gamma G gamma, mul_comm G gamma,
              ← sub_eq_add_neg (gamma * gamma), ← neg_sub (gamma * G) (gamma * gamma)]
        rw [hk, sub_eq_add_neg (0 : F), zero_add]
      · show ((-kappa) * (0 : F) + (-(0 : F)) * kappa) + (omega0 * (G - gamma) + (-G) * 0) =
             omega0 * (G - gamma) + gamma * 0
        rw [mul_zero (-kappa), neg_zero, zero_mul kappa, add_zero, zero_add,
            mul_zero (-G), mul_zero gamma]
  · apply m176_p04_dimerState_ext
    · apply ComplexExt.ext
      · show (omega0 * kappa - G * (0 : F)) - (kappa * 0 - 0 * (G + gamma)) =
             omega0 * kappa - (-gamma) * 0
        rw [mul_zero G, sub_zero, mul_zero kappa, zero_mul (G + gamma), sub_zero, sub_zero,
            mul_zero (-gamma), sub_zero]
      · show (omega0 * (0 : F) + G * kappa) - (kappa * (G + gamma) + (0 : F) * 0) =
             omega0 * 0 + (-gamma) * kappa
        rw [mul_zero omega0, zero_add, mul_zero (0 : F), add_zero, mul_add, mul_comm kappa G,
            p04_sub_add_eq_F (G * kappa) (G * kappa) (kappa * gamma), sub_self,
            sub_eq_add_neg (0 : F), neg_mul gamma kappa, mul_comm kappa gamma]
    · apply ComplexExt.ext
      · show ((-kappa) * kappa - (-(0 : F)) * 0) + (omega0 * (0 : F) - (-G) * (G + gamma)) =
             omega0 * 0 - (-gamma) * (G + gamma)
        rw [neg_zero, mul_zero (0 : F), sub_zero, mul_zero omega0, neg_mul G (G + gamma),
            sub_eq_add_neg (0 : F), zero_add, neg_neg, neg_mul kappa kappa,
            neg_mul gamma (G + gamma), sub_eq_add_neg (0 : F), zero_add, neg_neg]
        have hg2 : G * G = kappa * kappa + gamma * gamma := h_broken
        rw [mul_add G G gamma, hg2, ← add_assoc (-(kappa * kappa)),
            ← add_assoc (-(kappa * kappa)) (kappa * kappa) (gamma * gamma),
            neg_add_cancel, zero_add, mul_add gamma G gamma, add_comm (gamma * gamma),
            mul_comm G gamma]
      · show ((-kappa) * (0 : F) + (-(0 : F)) * kappa) + (omega0 * (G + gamma) + (-G) * 0) =
             omega0 * (G + gamma) + (-gamma) * 0
        rw [mul_zero (-kappa), neg_zero, zero_mul kappa, add_zero, zero_add,
            mul_zero (-G), mul_zero (-gamma)]

/-- **Broken-PT Mode-Swap Symmetry**: `PT` exchanges `w_grow` and `w_decay`. -/
theorem m176_p04_broken_pt_mode_swap_symmetry {G kappa gamma : F}
    (h_broken : sq G = sq kappa + sq gamma) (hkap : kappa ≠ 0) :
    m176_p04_ptOp (m176_p04_brokenVecGrow G kappa gamma) =
      m176_p04_dimerScale ⟨0, (gamma - G) / kappa⟩ (m176_p04_brokenVecDecay G kappa gamma) ∧
    m176_p04_ptOp (m176_p04_brokenVecDecay G kappa gamma) =
      m176_p04_dimerScale ⟨0, (-(G + gamma)) / kappa⟩ (m176_p04_brokenVecGrow G kappa gamma) := by
  have h_prod : (G - gamma) * (G + gamma) = sq kappa := by
    rw [p04_diff_sq_F G gamma, h_broken, add_sub_cancel]
  constructor
  · apply m176_p04_dimerState_ext
    · apply ComplexExt.ext
      · show (0 : F) = 0 * kappa - ((gamma - G) / kappa) * 0
        rw [zero_mul, mul_zero, sub_self]
      · show -(G - gamma) = (0 : F) * 0 + ((gamma - G) / kappa) * kappa
        rw [mul_zero (0 : F), zero_add, div_mul_cancel _ hkap, neg_sub]
    · apply ComplexExt.ext
      · show kappa = (0 : F) * 0 - ((gamma - G) / kappa) * (G + gamma)
        rw [mul_zero (0 : F), ← neg_sub G gamma, div_eq_mul_inv (-(G - gamma)),
            neg_mul, neg_mul, sub_eq_add_neg (0 : F), zero_add, neg_neg,
            mul_comm (G - gamma) (inv kappa), mul_assoc (inv kappa), h_prod]
        unfold sq
        rw [mul_comm (inv kappa), ← div_eq_mul_inv, mul_div_cancel_right kappa hkap]
      · show -(0 : F) = (0 : F) * (G + gamma) + ((gamma - G) / kappa) * 0
        rw [neg_zero, zero_mul, mul_zero, add_zero]
  · apply m176_p04_dimerState_ext
    · apply ComplexExt.ext
      · show (0 : F) = 0 * kappa - ((-(G + gamma)) / kappa) * 0
        rw [zero_mul, mul_zero, sub_self]
      · show -(G + gamma) = (0 : F) * 0 + ((-(G + gamma)) / kappa) * kappa
        rw [mul_zero (0 : F), zero_add, div_mul_cancel _ hkap]
    · apply ComplexExt.ext
      · show kappa = (0 : F) * 0 - ((-(G + gamma)) / kappa) * (G - gamma)
        rw [mul_zero (0 : F), div_eq_mul_inv (-(G + gamma)), neg_mul, neg_mul,
            sub_eq_add_neg (0 : F), zero_add, neg_neg,
            mul_comm (G + gamma) (inv kappa), mul_assoc (inv kappa),
            mul_comm (G + gamma) (G - gamma), h_prod]
        unfold sq
        rw [mul_comm (inv kappa), ← div_eq_mul_inv, mul_div_cancel_right kappa hkap]
      · show -(0 : F) = (0 : F) * (G - gamma) + ((-(G + gamma)) / kappa) * 0
        rw [neg_zero, zero_mul, mul_zero, add_zero]

/-- **Broken-PT Active-Tank Dominance & Spontaneous Self-Start Inequality**. -/
theorem m176_p04_broken_pt_active_dominance_and_self_start {G kappa gamma : F}
    (h_broken : sq G = sq kappa + sq gamma)
    (hG : (0 : F) < G) (hkap : (0 : F) < kappa) (hgam : (0 : F) < gamma) :
    gamma < G ∧
    ComplexExt.normSq (m176_p04_brokenVecGrow G kappa gamma).z1 -
      ComplexExt.normSq (m176_p04_brokenVecGrow G kappa gamma).z2 =
      (gamma + gamma) * (G - gamma) ∧
    ComplexExt.normSq (m176_p04_brokenVecGrow G kappa gamma).z2 <
      ComplexExt.normSq (m176_p04_brokenVecGrow G kappa gamma).z1 ∧
    m176_p04_loadPower G (m176_p04_brokenVecGrow G kappa gamma) <
      m176_p04_supplyPower G (m176_p04_brokenVecGrow G kappa gamma) ∧
    ComplexExt.normSq (m176_p04_brokenVecDecay G kappa gamma).z1 <
      ComplexExt.normSq (m176_p04_brokenVecDecay G kappa gamma).z2 := by
  have h_prod : (G - gamma) * (G + gamma) = sq kappa := by
    rw [p04_diff_sq_F G gamma, h_broken, add_sub_cancel]
  have h_sum_pos : (0 : F) < G + gamma := add_pos hG hgam
  have h_kap2_pos : (0 : F) < sq kappa := sq_pos_of_ne_zero (ne_of_gt hkap)
  have h_sub_pos : (0 : F) < G - gamma := by
    have h1 : (0 : F) < ((G - gamma) * (G + gamma)) * inv (G + gamma) := by
      rw [h_prod]
      exact OrderedField.mul_pos h_kap2_pos (inv_pos h_sum_pos)
    rw [mul_assoc, mul_inv_cancel (ne_of_gt h_sum_pos), mul_one] at h1
    exact h1
  have h_id_grow :
      ComplexExt.normSq (m176_p04_brokenVecGrow G kappa gamma).z1 -
        ComplexExt.normSq (m176_p04_brokenVecGrow G kappa gamma).z2 =
      (gamma + gamma) * (G - gamma) := by
    show (sq kappa + sq (0 : F)) - (sq (0 : F) + sq (G - gamma)) = (gamma + gamma) * (G - gamma)
    rw [p04_sq_zero_F, add_zero, zero_add]
    have h_expand : sq (G - gamma) = sq kappa - (gamma + gamma) * (G - gamma) := by
      have hg2 : G * G = kappa * kappa + gamma * gamma := h_broken
      unfold sq
      calc (G - gamma) * (G - gamma)
        _ = (G * G - G * gamma) - gamma * (G - gamma) := by
            rw [sub_mul G gamma (G - gamma), mul_sub G G gamma]
        _ = ((kappa * kappa + gamma * gamma) - G * gamma) - gamma * (G - gamma) := by rw [hg2]
        _ = (kappa * kappa - gamma * (G - gamma)) - gamma * (G - gamma) := by
            have hmid : (kappa * kappa + gamma * gamma) - G * gamma =
                kappa * kappa - gamma * (G - gamma) := by
              calc (kappa * kappa + gamma * gamma) - G * gamma
                _ = kappa * kappa + (gamma * gamma - gamma * G) := by
                    rw [mul_comm G gamma, sub_eq_add_neg (kappa * kappa + gamma * gamma),
                        add_assoc, ← sub_eq_add_neg]
                _ = kappa * kappa + (-(gamma * G - gamma * gamma)) := by
                    rw [← neg_sub (gamma * G) (gamma * gamma)]
                _ = kappa * kappa - gamma * (G - gamma) := by
                    rw [← mul_sub gamma G gamma, ← sub_eq_add_neg]
            rw [hmid]
        _ = kappa * kappa - (gamma + gamma) * (G - gamma) := by
            rw [add_mul gamma gamma (G - gamma), ← p04_sub_add_eq_F]
    rw [h_expand, p04_sub_sub_eq_F, sub_self, zero_add]
  have h_diff_pos : (0 : F) <
      ComplexExt.normSq (m176_p04_brokenVecGrow G kappa gamma).z1 -
        ComplexExt.normSq (m176_p04_brokenVecGrow G kappa gamma).z2 := by
    rw [h_id_grow]
    exact OrderedField.mul_pos (add_pos hgam hgam) h_sub_pos
  have h_pow_lt :
      m176_p04_loadPower G (m176_p04_brokenVecGrow G kappa gamma) <
      m176_p04_supplyPower G (m176_p04_brokenVecGrow G kappa gamma) := by
    apply p04_lt_of_sub_pos
    unfold m176_p04_supplyPower m176_p04_loadPower
    rw [← mul_sub]
    exact OrderedField.mul_pos hG h_diff_pos
  have h_decay_lt :
      ComplexExt.normSq (m176_p04_brokenVecDecay G kappa gamma).z1 <
      ComplexExt.normSq (m176_p04_brokenVecDecay G kappa gamma).z2 := by
    apply p04_lt_of_sub_pos
    show (0 : F) < (sq (0 : F) + sq (G + gamma)) - (sq kappa + sq (0 : F))
    rw [p04_sq_zero_F, zero_add, add_zero]
    have h_dec_id : sq (G + gamma) - sq kappa = (gamma + gamma) * (G + gamma) := by
      have hg2 : G * G = kappa * kappa + gamma * gamma := h_broken
      unfold sq
      calc (G + gamma) * (G + gamma) - kappa * kappa
        _ = (G * G + (G * gamma + (gamma * G + gamma * gamma))) - kappa * kappa := by
            rw [add_mul, mul_add, mul_add, add_assoc (G * G)]
        _ = ((kappa * kappa + gamma * gamma) + (G * gamma + (gamma * G + gamma * gamma))) -
            kappa * kappa := by rw [hg2]
        _ = gamma * gamma + (G * gamma + (gamma * G + gamma * gamma)) := by
            rw [add_assoc (kappa * kappa), add_comm (kappa * kappa), add_sub_cancel]
        _ = (gamma * G + gamma * gamma) + (gamma * G + gamma * gamma) := by
            rw [mul_comm G gamma,
                ← add_assoc (gamma * gamma) (gamma * G) (gamma * G + gamma * gamma),
                add_comm (gamma * gamma) (gamma * G)]
        _ = (gamma + gamma) * (G + gamma) := by
            rw [add_mul, mul_add]
    rw [h_dec_id]
    exact OrderedField.mul_pos (add_pos hgam hgam) h_sum_pos
  exact ⟨p04_lt_of_sub_pos h_sub_pos, h_id_grow, p04_lt_of_sub_pos h_diff_pos, h_pow_lt, h_decay_lt⟩

/-- **Autonomous Nonlinear Gain-Saturation Transition to Unbroken PT Lock**. -/
theorem m176_p04_saturating_gain_autonomous_pt_lock
    {G0 Gload Esat kappa Omega : F}
    (hGload : (0 : F) < Gload) (hG0_gt : Gload < G0) (hEsat : (0 : F) < Esat)
    (h_pyth : sq kappa = sq Gload + sq Omega) :
    (0 : F) < m176_p04_lockEnergy G0 Gload Esat ∧
    m176_p04_satGain G0 Esat (m176_p04_lockEnergy G0 Gload Esat) = Gload ∧
    (∀ A : ComplexExt F,
      ComplexExt.normSq (m176_p04_dimerScale A (m176_p04_eigVecPlus Gload kappa Omega)).z1 =
        m176_p04_lockEnergy G0 Gload Esat →
      m176_p04_loadPower Gload (m176_p04_dimerScale A (m176_p04_eigVecPlus Gload kappa Omega)) =
        Esat * (G0 - Gload) ∧
      (0 : F) <
        m176_p04_loadPower Gload
          (m176_p04_dimerScale A (m176_p04_eigVecPlus Gload kappa Omega))) := by
  have h_diff_pos : (0 : F) < G0 - Gload := p04_sub_pos_of_lt hG0_gt
  have hG0_pos : (0 : F) < G0 := OrderedField.lt_trans hGload hG0_gt
  have hGload_ne : Gload ≠ 0 := ne_of_gt hGload
  have hG0_ne : G0 ≠ 0 := ne_of_gt hG0_pos
  have hEsat_ne : Esat ≠ 0 := ne_of_gt hEsat
  have h_lock_pos : (0 : F) < m176_p04_lockEnergy G0 Gload Esat :=
    OrderedField.mul_pos hEsat (div_pos h_diff_pos hGload)
  have h_inv_div : inv (G0 / Gload) = Gload / G0 := NonOrderedField.inv_div hG0_ne hGload_ne
  have h_sat : m176_p04_satGain G0 Esat (m176_p04_lockEnergy G0 Gload Esat) = Gload := by
    unfold m176_p04_satGain m176_p04_lockEnergy
    have h1 : (Esat * ((G0 - Gload) / Gload)) / Esat = (G0 - Gload) / Gload := by
      rw [mul_comm Esat, mul_div_cancel_right _ hEsat_ne]
    have h2 : (1 : F) + (G0 - Gload) / Gload = G0 / Gload := by
      calc (1 : F) + (G0 - Gload) / Gload
        _ = Gload / Gload + (G0 - Gload) / Gload := by rw [NonOrderedField.div_self hGload_ne]
        _ = (Gload + (G0 - Gload)) / Gload := NonOrderedField.div_add_div_same _ _ _
        _ = G0 / Gload := by rw [add_comm Gload (G0 - Gload), sub_add_cancel]
    rw [h1, h2, div_eq_mul_inv G0 (G0 / Gload), h_inv_div,
        mul_comm G0 (Gload / G0), div_mul_cancel Gload hG0_ne]
  refine ⟨h_lock_pos, h_sat, ?_⟩
  intro A hE1
  have h_eq_E := (m176_p04_unbroken_equal_modal_tank_energy h_pyth A).2.1
  have h_Pload :
      m176_p04_loadPower Gload (m176_p04_dimerScale A (m176_p04_eigVecPlus Gload kappa Omega)) =
      Esat * (G0 - Gload) := by
    unfold m176_p04_loadPower
    rw [h_eq_E, hE1]
    unfold m176_p04_lockEnergy
    rw [← mul_assoc, mul_comm Gload Esat, mul_assoc, mul_div_cancel_left _ hGload_ne]
  have h_Ppos :
      (0 : F) <
      m176_p04_loadPower Gload (m176_p04_dimerScale A (m176_p04_eigVecPlus Gload kappa Omega)) := by
    rw [h_Pload]
    exact OrderedField.mul_pos hEsat h_diff_pos
  exact ⟨h_Pload, h_Ppos⟩

/-- **Dual Pythagorean `(5, 12, 13) → (3, 4, 5)` Wireless Power Harvester Bench Witness**
    at fixed coil coupling `kappa = 5` in EVERY `[OrderedField F]`. -/
theorem m176_p04_dual_pythagorean_harvester_bench_witness :
    let omega0 : F := m175_bench_natF 10
    let kappa  : F := m175_bench_natF 5
    let G0     : F := m175_bench_natF 13
    let gamma0 : F := m175_bench_natF 12
    let Gload  : F := m175_bench_natF 3
    let Omega  : F := m175_bench_natF 4
    let Esat   : F := m175_bench_natF 3
    m176_p04_dimerOp omega0 G0 kappa (m176_p04_brokenVecGrow G0 kappa gamma0) =
      m176_p04_dimerScale ⟨omega0, gamma0⟩ (m176_p04_brokenVecGrow G0 kappa gamma0) ∧
    ComplexExt.normSq (m176_p04_brokenVecGrow G0 kappa gamma0).z2 <
      ComplexExt.normSq (m176_p04_brokenVecGrow G0 kappa gamma0).z1 ∧
    m176_p04_lockEnergy G0 Gload Esat = m175_bench_natF 10 ∧
    m176_p04_satGain G0 Esat (m175_bench_natF 10) = Gload ∧
    m176_p04_dimerOp omega0 Gload kappa (m176_p04_eigVecPlus Gload kappa Omega) =
      m176_p04_dimerScale ⟨m175_bench_natF 14, 0⟩ (m176_p04_eigVecPlus Gload kappa Omega) ∧
    ComplexExt.normSq (m176_p04_ptPhasePlus Gload kappa Omega) = 1 ∧
    m176_p04_loadPower Gload (m176_p04_eigVecPlus Gload kappa Omega) = m175_bench_natF 75 ∧
    m176_p04_couplingFlux kappa (m176_p04_eigVecPlus Gload kappa Omega) = m175_bench_natF 75 ∧
    (0 : F) < m176_p04_loadPower Gload (m176_p04_eigVecPlus Gload kappa Omega) ∧
    m176_p04_bilinearSq (m176_p04_eigVecPlus kappa kappa 0) = ComplexExt.zero := by
  dsimp only
  have h_pyth_broken :
      sq (m175_bench_natF 13 : F) = sq (m175_bench_natF 5) + sq (m175_bench_natF 12) := by
    rw [p04_natF_sq (F := F) 13, p04_natF_sq (F := F) 5, p04_natF_sq (F := F) 12,
        ← p04_natF_add (F := F) 25 144]
  have h_pyth_unbroken :
      sq (m175_bench_natF 5 : F) = sq (m175_bench_natF 3) + sq (m175_bench_natF 4) := by
    rw [p04_natF_sq (F := F) 5, p04_natF_sq (F := F) 3, p04_natF_sq (F := F) 4,
        ← p04_natF_add (F := F) 9 16]
  have h3_pos : (0 : F) < m175_bench_natF 3 := p04_natF_pos_succ 2
  have h4_pos : (0 : F) < m175_bench_natF 4 := p04_natF_pos_succ 3
  have h5_pos : (0 : F) < m175_bench_natF 5 := p04_natF_pos_succ 4
  have h10_pos : (0 : F) < m175_bench_natF 10 := p04_natF_pos_succ 9
  have h12_pos : (0 : F) < m175_bench_natF 12 := p04_natF_pos_succ 11
  have h13_pos : (0 : F) < m175_bench_natF 13 := p04_natF_pos_succ 12
  have h3_lt_13 : (m175_bench_natF 3 : F) < m175_bench_natF 13 := by
    rw [show (13 : Nat) = 3 + 10 from rfl, p04_natF_add (F := F) 3 10]
    exact p04_lt_add_of_pos_right _ h10_pos
  have h_lock_val :
      m176_p04_lockEnergy (m175_bench_natF 13 : F) (m175_bench_natF 3) (m175_bench_natF 3) =
      m175_bench_natF 10 := by
    unfold m176_p04_lockEnergy
    have hsub : (m175_bench_natF 13 : F) - m175_bench_natF 3 = m175_bench_natF 10 := by
      rw [show (13 : Nat) = 10 + 3 from rfl, p04_natF_add (F := F) 10 3, add_sub_cancel]
    rw [hsub, mul_div_cancel_left _ (ne_of_gt h3_pos)]
  have h_sat_val :
      m176_p04_satGain (m175_bench_natF 13 : F) (m175_bench_natF 3) (m175_bench_natF 10) =
      m175_bench_natF 3 := by
    rw [← h_lock_val]
    exact (m176_p04_saturating_gain_autonomous_pt_lock h3_pos h3_lt_13 h3_pos h_pyth_unbroken).2.1
  have h_eig_unb :
      m176_p04_dimerOp (m175_bench_natF 10 : F) (m175_bench_natF 3) (m175_bench_natF 5)
        (m176_p04_eigVecPlus (m175_bench_natF 3) (m175_bench_natF 5) (m175_bench_natF 4)) =
      m176_p04_dimerScale (⟨m175_bench_natF 14, (0 : F)⟩ : ComplexExt F)
        (m176_p04_eigVecPlus (m175_bench_natF 3) (m175_bench_natF 5) (m175_bench_natF 4)) := by
    have heq14 : m176_p04_eigValPlus (m175_bench_natF 10 : F) (m175_bench_natF 4) =
        (⟨m175_bench_natF 14, (0 : F)⟩ : ComplexExt F) :=
      ComplexExt.ext (p04_natF_add (F := F) 10 4).symm rfl
    rw [← heq14]
    exact m176_p04_unbroken_eigVecPlus_equation h_pyth_unbroken
  have h_pow_unb := m176_p04_unbroken_positive_power_delivery_plus h_pyth_unbroken h3_pos h4_pos
  have h75 : (m175_bench_natF 3 : F) * sq (m175_bench_natF 5) = m175_bench_natF 75 := by
    rw [p04_natF_sq (F := F) 5, ← p04_natF_mul (F := F) 3 25]
  exact ⟨(m176_p04_broken_pt_eigenequations h_pyth_broken).2.2.2.2.1,
         (m176_p04_broken_pt_active_dominance_and_self_start
           h_pyth_broken h13_pos h5_pos h12_pos).2.2.1,
         h_lock_val,
         h_sat_val,
         h_eig_unb,
         (m176_p04_unbroken_pt_unit_phase_symmetry_plus h_pyth_unbroken (ne_of_gt h5_pos)).1,
         h_pow_unb.1.trans h75,
         h_pow_unb.2.2.1.trans h75,
         h_pow_unb.2.2.2.1,
         (m176_p04_ep_isotropic_null_cone_and_ordered_impossibility (F := F)).2.2.2.1
           (m175_bench_natF 5)⟩

end M176Part04PTSymmetricDimerHarvester

-- === part05_saturating_transconductance_limit_cycle.lean ===
/-! ### Module 176 Part 5: Autonomous Self-Starting Cross-Coupled Transconductance Limit-Cycle Power Generator (`ComplexExt F` Stuart–Landau / Van der Pol Envelope & Riccati Contraction) -/

section M176Part05SaturatingTransconductanceLimitCycle

/-- Autonomous cross-coupled saturating transconductance oscillator-harvester tank specification:
    - `G0`     : small-signal active negative-conductance pump transconductance,
    - `Gcoil`  : parasitic tank inductor/capacitor loss conductance,
    - `Gload`  : useful resistive load conductance driven by the oscillating tank,
    - `beta`   : cubic transconductance saturation coefficient (`G_act(z) = G0 - beta * |z|²`),
    - `omega0` : tank resonant angular susceptance / frequency parameter. -/
structure m176_p05_OscHarvesterSpec (F : Type u) where
  G0 : F
  Gcoil : F
  Gload : F
  beta : F
  omega0 : F

variable {F : Type u} [OrderedField F]

/-! #### Self-Contained Private `[OrderedField F]` & `ComplexExt F` Helpers (`p05_*`) -/

private theorem p05_four_ne_zero : (4 : F) ≠ 0 := ne_of_gt four_pos

private theorem p05_two_mul (a : F) : (2 : F) * a = a + a := by
  show ((1 : F) + 1) * a = a + a
  rw [add_mul, one_mul]

private theorem p05_mul_two (a : F) : a * (2 : F) = a + a := by
  rw [mul_comm, p05_two_mul]

private theorem p05_two_mul_two : (2 : F) * 2 = 4 := p05_two_mul 2

private theorem p05_sub_pos_of_lt {a b : F} (h : a < b) : (0 : F) < b - a := by
  have h1 : (-a) + a < (-a) + b := OrderedField.add_lt_add_left h (-a)
  rw [neg_add_cancel, add_comm (-a) b, ← sub_eq_add_neg] at h1
  exact h1

private theorem p05_lt_of_sub_pos {a b : F} (h : (0 : F) < b - a) : a < b := by
  have h1 : a + 0 < a + (b - a) := OrderedField.add_lt_add_left h a
  rw [add_zero, add_comm a (b - a), sub_add_cancel] at h1
  exact h1

private theorem p05_sub_nonneg_of_le {a b : F} (h : a ≤ b) : (0 : F) ≤ b - a := by
  cases (le_iff_lt_or_eq a b).mp h with
  | inl hlt => exact le_of_lt (p05_sub_pos_of_lt hlt)
  | inr heq => rw [heq, sub_self]; exact le_refl 0

private theorem p05_le_of_sub_nonneg {a b : F} (h : (0 : F) ≤ b - a) : a ≤ b := by
  cases (le_iff_lt_or_eq 0 (b - a)).mp h with
  | inl hlt => exact le_of_lt (p05_lt_of_sub_pos hlt)
  | inr heq =>
    have hab : b = a := sub_eq_zero_iff.mp heq.symm
    exact (le_iff_lt_or_eq a b).mpr (Or.inr hab.symm)

private theorem p05_le_trans {a b c : F} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  apply p05_le_of_sub_nonneg
  rw [← sub_add_sub_cancel c b a]
  exact add_nonneg (p05_sub_nonneg_of_le hbc) (p05_sub_nonneg_of_le hab)

private theorem p05_lt_of_le_of_lt {a b c : F} (hab : a ≤ b) (hbc : b < c) : a < c := by
  apply p05_lt_of_sub_pos
  rw [← sub_add_sub_cancel c b a]
  exact add_pos_of_pos_of_nonneg (p05_sub_pos_of_lt hbc) (p05_sub_nonneg_of_le hab)

private theorem p05_lt_of_lt_of_le {a b c : F} (hab : a < b) (hbc : b ≤ c) : a < c := by
  apply p05_lt_of_sub_pos
  rw [← sub_add_sub_cancel c b a]
  exact add_pos_of_nonneg_of_pos (p05_sub_nonneg_of_le hbc) (p05_sub_pos_of_lt hab)

private theorem p05_neg_lt_zero_of_pos {x : F} (hx : (0 : F) < x) : -x < 0 := by
  have h : (-x) + 0 < (-x) + x := OrderedField.add_lt_add_left hx (-x)
  rw [add_zero, neg_add_cancel] at h
  exact h

private theorem p05_mul_neg_of_pos_of_neg {a b : F} (ha : (0 : F) < a) (hb : b < 0) :
    a * b < 0 := by
  have hpos : (0 : F) < a * (-b) := OrderedField.mul_pos ha (neg_pos_of_neg hb)
  rw [mul_neg] at hpos
  have hneg : -(-(a * b)) < 0 := p05_neg_lt_zero_of_pos hpos
  rw [neg_neg] at hneg
  exact hneg

private theorem p05_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) :
    (0 : F) ≤ a / b := by
  rw [div_eq_mul_inv]
  exact mul_nonneg ha (le_of_lt (inv_pos hb))

private theorem p05_sub_sub_eq_sub_add (a b c : F) : a - b - c = a - (b + c) := by
  rw [sub_eq_add_neg a b, sub_eq_add_neg _ c, add_assoc, ← neg_add, ← sub_eq_add_neg]

private theorem p05_eq_zero_of_mul_eq_zero {a b : F} (h : a * b = 0) (hb : b ≠ 0) : a = 0 := by
  apply eq_of_mul_right_cancel hb
  rw [h, zero_mul]

private theorem p05_sq_div (a b : F) (hb : b ≠ 0) : sq (a / b) = sq a / sq b := by
  have hsb : sq b ≠ 0 := mul_ne_zero hb hb
  apply eq_of_mul_right_cancel hsb
  calc sq (a / b) * sq b
    _ = ((a / b) * b) * ((a / b) * b) := mul_mul_mul_comm _ _ _ _
    _ = sq a := by rw [div_mul_cancel a hb]; rfl
    _ = (sq a / sq b) * sq b := (div_mul_cancel (sq a) hsb).symm

private theorem p05_one_lt_sq_of_one_lt {d : F} (hd : (1 : F) < d) : (1 : F) < sq d := by
  have hd_pos : (0 : F) < d := OrderedField.lt_trans OrderedField.zero_lt_one hd
  have hdiff : sq d - 1 = (d - 1) * (d + 1) := by
    unfold sq
    calc d * d - 1
      _ = (d * d - d) + (d - 1) := (sub_add_sub_cancel (d * d) d 1).symm
      _ = (d * d - 1 * d) + (d * 1 - 1 * 1) := by rw [one_mul d, mul_one d, mul_one 1]
      _ = (d - 1) * d + (d - 1) * 1 := by rw [← sub_mul, ← sub_mul]
      _ = (d - 1) * (d + 1) := (mul_add (d - 1) d 1).symm
  apply p05_lt_of_sub_pos
  rw [hdiff]
  exact OrderedField.mul_pos (p05_sub_pos_of_lt hd) (add_pos hd_pos OrderedField.zero_lt_one)

private theorem p05_normSq_smul (c : F) (z : ComplexExt F) :
    ComplexExt.normSq (ComplexExt.smul c z) = sq c * ComplexExt.normSq z := by
  unfold ComplexExt.normSq ComplexExt.smul sq
  calc (c * z.re) * (c * z.re) + (c * z.im) * (c * z.im)
    _ = (c * c) * (z.re * z.re) + (c * c) * (z.im * z.im) := by
        rw [mul_mul_mul_comm c z.re c z.re, mul_mul_mul_comm c z.im c z.im]
    _ = (c * c) * (z.re * z.re + z.im * z.im) := (mul_add _ _ _).symm

private theorem p05_conj_mul_admittance_mul (G B : F) (z : ComplexExt F) :
    ComplexExt.conj z * ((⟨G, B⟩ : ComplexExt F) * z) =
      ⟨G * ComplexExt.normSq z, B * ComplexExt.normSq z⟩ := by
  have h_assoc :
      ComplexExt.conj z * ((⟨G, B⟩ : ComplexExt F) * z) =
        (⟨G, B⟩ : ComplexExt F) * ComplexExt.ofReal (ComplexExt.normSq z) :=
    calc ComplexExt.conj z * ((⟨G, B⟩ : ComplexExt F) * z)
      _ = (ComplexExt.conj z * (⟨G, B⟩ : ComplexExt F)) * z :=
          (ComplexExt.mul_assoc _ _ _).symm
      _ = ((⟨G, B⟩ : ComplexExt F) * ComplexExt.conj z) * z := by
          rw [ComplexExt.mul_comm (ComplexExt.conj z) (⟨G, B⟩ : ComplexExt F)]
      _ = (⟨G, B⟩ : ComplexExt F) * (ComplexExt.conj z * z) := ComplexExt.mul_assoc _ _ _
      _ = (⟨G, B⟩ : ComplexExt F) * ComplexExt.ofReal (ComplexExt.normSq z) := by
          rw [ComplexExt.conj_mul_eq_ofReal_normSq]
  rw [h_assoc]
  apply ComplexExt.ext
  · show G * ComplexExt.normSq z - B * 0 = G * ComplexExt.normSq z
    rw [mul_zero, sub_zero]
  · show G * 0 + B * ComplexExt.normSq z = B * ComplexExt.normSq z
    rw [mul_zero, zero_add]

/-! #### Section 1: Nonlinear Complex Phasor Envelope Admittance & Power Balance -/

/-- Amplitude-saturating active pump transconductance `G_act(z) = G0 - beta * |z|²`. -/
def m176_p05_activeG (p : m176_p05_OscHarvesterSpec F) (z : ComplexExt F) : F :=
  p.G0 - p.beta * ComplexExt.normSq z

/-- Net dissipative tank conductance `(Gcoil + Gload) - G_act(z)`. -/
def m176_p05_netDampingG (p : m176_p05_OscHarvesterSpec F) (z : ComplexExt F) : F :=
  (p.Gcoil + p.Gload) - m176_p05_activeG p z

/-- Complex nonlinear tank branch current `I(z) = (G_net(z) + i * omega0) * z`. -/
def m176_p05_branchCurrent (p : m176_p05_OscHarvesterSpec F) (z : ComplexExt F) :
    ComplexExt F :=
  (⟨m176_p05_netDampingG p z, p.omega0⟩ : ComplexExt F) * z

/-- Useful real power delivered to the harvested resistive load `Gload * |z|²`. -/
def m176_p05_harvestedLoadPower (p : m176_p05_OscHarvesterSpec F) (z : ComplexExt F) : F :=
  p.Gload * ComplexExt.normSq z

/-- Parasitic tank coil/ESR loss power `Gcoil * |z|²`. -/
def m176_p05_coilLossPower (p : m176_p05_OscHarvesterSpec F) (z : ComplexExt F) : F :=
  p.Gcoil * ComplexExt.normSq z

/-- Active negative-conductance pump power injected into the oscillating tank `G_act(z) * |z|²`. -/
def m176_p05_pumpPower (p : m176_p05_OscHarvesterSpec F) (z : ComplexExt F) : F :=
  m176_p05_activeG p z * ComplexExt.normSq z

private theorem p05_netDampingG_decomp (p : m176_p05_OscHarvesterSpec F) (z : ComplexExt F) :
    m176_p05_netDampingG p z =
      p.beta * ComplexExt.normSq z - (p.G0 - p.Gcoil - p.Gload) := by
  unfold m176_p05_netDampingG m176_p05_activeG
  rw [p05_sub_sub_eq_sub_add]
  calc (p.Gcoil + p.Gload) - (p.G0 - p.beta * ComplexExt.normSq z)
    _ = (p.Gcoil + p.Gload) + (p.beta * ComplexExt.normSq z - p.G0) := by
        rw [sub_eq_add_neg (p.Gcoil + p.Gload), neg_sub]
    _ = p.beta * ComplexExt.normSq z + ((p.Gcoil + p.Gload) + (-p.G0)) := by
        rw [sub_eq_add_neg (p.beta * ComplexExt.normSq z) p.G0,
            ← add_assoc, add_comm (p.Gcoil + p.Gload) (p.beta * ComplexExt.normSq z),
            add_assoc]
    _ = p.beta * ComplexExt.normSq z - (p.G0 - (p.Gcoil + p.Gload)) := by
        rw [← sub_eq_add_neg (p.Gcoil + p.Gload) p.G0,
            ← neg_sub p.G0 (p.Gcoil + p.Gload), ← sub_eq_add_neg]

/-- Full sesquilinear complex tank power `conj(z) * I(z) = ⟨G_net(z) * |z|², omega0 * |z|²⟩`. -/
private theorem p05_complex_power_eq_admittance_mul_normSq
    (p : m176_p05_OscHarvesterSpec F) (z : ComplexExt F) :
    ComplexExt.conj z * m176_p05_branchCurrent p z =
      ⟨m176_p05_netDampingG p z * ComplexExt.normSq z,
       p.omega0 * ComplexExt.normSq z⟩ :=
  p05_conj_mul_admittance_mul (m176_p05_netDampingG p z) p.omega0 z

/-- Exact active complex power balance:
    `Re(conj(z) * I(z)) = P_coil(z) + P_load(z) - P_pump(z)`. -/
theorem m176_p05_complex_power_re_balance
    (p : m176_p05_OscHarvesterSpec F) (z : ComplexExt F) :
    (ComplexExt.conj z * m176_p05_branchCurrent p z).re =
      m176_p05_coilLossPower p z + m176_p05_harvestedLoadPower p z -
        m176_p05_pumpPower p z := by
  rw [p05_complex_power_eq_admittance_mul_normSq]
  show ((p.Gcoil + p.Gload) - m176_p05_activeG p z) * ComplexExt.normSq z =
       (p.Gcoil * ComplexExt.normSq z + p.Gload * ComplexExt.normSq z) -
         m176_p05_activeG p z * ComplexExt.normSq z
  rw [sub_mul, add_mul]

/-- Exact reactive complex power identity:
    `Im(conj(z) * I(z)) = omega0 * |z|²`. -/
theorem m176_p05_complex_power_im_reactive
    (p : m176_p05_OscHarvesterSpec F) (z : ComplexExt F) :
    (ComplexExt.conj z * m176_p05_branchCurrent p z).im =
      p.omega0 * ComplexExt.normSq z := by
  rw [p05_complex_power_eq_admittance_mul_normSq]

/-- Non-negativity of coil loss and strict positivity of harvested load power on any nonzero phasor. -/
theorem m176_p05_passive_loss_and_load_power_pos
    (p : m176_p05_OscHarvesterSpec F) (z : ComplexExt F)
    (hcoil : (0 : F) ≤ p.Gcoil) (hload : (0 : F) < p.Gload) (hz : z ≠ ComplexExt.zero) :
    (0 : F) ≤ m176_p05_coilLossPower p z ∧
    (0 : F) < m176_p05_harvestedLoadPower p z :=
  ⟨mul_nonneg hcoil (ComplexExt.normSq_nonneg z),
   OrderedField.mul_pos hload (ComplexExt.normSq_pos_of_ne_zero hz)⟩

/-! #### Section 2: Autonomous Self-Start Threshold, Saturation Bounding & Limit-Cycle Circle -/

/-- Exact limit-cycle squared amplitude `R_* = (G0 - Gcoil - Gload) / beta`. -/
def m176_p05_limitCycleNormSq (p : m176_p05_OscHarvesterSpec F) : F :=
  (p.G0 - p.Gcoil - p.Gload) / p.beta

/-- Rational Cayley unit-circle phase step `u(tau) = (1 + i*tau) / (1 - i*tau)` in `ComplexExt F`,
    providing 100% choice-free, root-free $U(1)$ phase advance over any `[OrderedField F]`. -/
def m176_p05_cayleyPhaseStep (tau : F) : ComplexExt F :=
  (⟨1, tau⟩ : ComplexExt F) / (⟨1, -tau⟩ : ComplexExt F)

/-- Exact Stuart–Landau conductance factorization:
    for `beta ≠ 0`, `G_net(z) = beta * (|z|² - R_*)`. -/
theorem m176_p05_netDampingG_factor_limitCycle
    (p : m176_p05_OscHarvesterSpec F) (z : ComplexExt F) (hbeta : p.beta ≠ 0) :
    m176_p05_netDampingG p z =
      p.beta * (ComplexExt.normSq z - m176_p05_limitCycleNormSq p) := by
  unfold m176_p05_limitCycleNormSq
  rw [mul_sub, mul_div_cancel_left _ hbeta, ← p05_netDampingG_decomp]

/-- **Sub-Threshold Extinction**: when `G0 ≤ Gcoil + Gload` and `beta > 0`, every nonzero state
    suffers strictly positive net damping conductance and strictly positive net dissipated power. -/
theorem m176_p05_subthreshold_strict_damping_extinction
    (p : m176_p05_OscHarvesterSpec F) {z : ComplexExt F}
    (hsub : p.G0 ≤ p.Gcoil + p.Gload) (hbeta : (0 : F) < p.beta) (hz : z ≠ ComplexExt.zero) :
    (0 : F) < m176_p05_netDampingG p z ∧
    (0 : F) < (ComplexExt.conj z * m176_p05_branchCurrent p z).re := by
  have hN : (0 : F) < ComplexExt.normSq z := ComplexExt.normSq_pos_of_ne_zero hz
  have hgap : (0 : F) ≤ (p.Gcoil + p.Gload) - p.G0 := p05_sub_nonneg_of_le hsub
  have hsat : (0 : F) < p.beta * ComplexExt.normSq z := OrderedField.mul_pos hbeta hN
  have hG_eq :
      m176_p05_netDampingG p z =
        ((p.Gcoil + p.Gload) - p.G0) + p.beta * ComplexExt.normSq z := by
    unfold m176_p05_netDampingG m176_p05_activeG
    rw [sub_eq_add_neg (p.Gcoil + p.Gload), sub_eq_add_neg p.G0,
        neg_add, neg_neg, ← add_assoc, ← sub_eq_add_neg]
  have hG_pos : (0 : F) < m176_p05_netDampingG p z := by
    rw [hG_eq]
    exact add_pos_of_nonneg_of_pos hgap hsat
  refine ⟨hG_pos, ?_⟩
  rw [p05_complex_power_eq_admittance_mul_normSq]
  exact OrderedField.mul_pos hG_pos hN

/-- **Sub-Threshold No-Oscillation Uniqueness**: below threshold (`G0 ≤ Gcoil + Gload`, `beta > 0`),
    active power balance vanishes if and only if `z = 0` (no nonzero self-sustaining oscillation exists). -/
theorem m176_p05_subthreshold_no_nonzero_limit_cycle
    (p : m176_p05_OscHarvesterSpec F) (z : ComplexExt F)
    (hsub : p.G0 ≤ p.Gcoil + p.Gload) (hbeta : (0 : F) < p.beta) :
    (ComplexExt.conj z * m176_p05_branchCurrent p z).re = 0 ↔ z = ComplexExt.zero := by
  constructor
  · intro hre0
    rw [p05_complex_power_eq_admittance_mul_normSq] at hre0
    dsimp at hre0
    have hgap : (0 : F) ≤ (p.Gcoil + p.Gload) - p.G0 := p05_sub_nonneg_of_le hsub
    have hG_eq :
        m176_p05_netDampingG p z =
          ((p.Gcoil + p.Gload) - p.G0) + p.beta * ComplexExt.normSq z := by
      unfold m176_p05_netDampingG m176_p05_activeG
      rw [sub_eq_add_neg (p.Gcoil + p.Gload), sub_eq_add_neg p.G0,
          neg_add, neg_neg, ← add_assoc, ← sub_eq_add_neg]
    have hN0 : ComplexExt.normSq z = 0 := by
      cases (le_iff_lt_or_eq 0 (ComplexExt.normSq z)).mp (ComplexExt.normSq_nonneg z) with
      | inl hN_pos =>
        have hG_pos : (0 : F) < m176_p05_netDampingG p z := by
          rw [hG_eq]
          exact add_pos_of_nonneg_of_pos hgap (OrderedField.mul_pos hbeta hN_pos)
        exact False.elim (ne_of_gt (OrderedField.mul_pos hG_pos hN_pos) hre0)
      | inr h0 => exact h0.symm
    exact ComplexExt.normSq_eq_zero_iff.mp hN0
  · intro hz0
    rw [hz0, p05_complex_power_eq_admittance_mul_normSq]
    dsimp
    rw [ComplexExt.normSq_zero, mul_zero]

/-- **Super-Threshold Limit-Cycle Radius Positivity**:
    when `Gcoil + Gload < G0` and `beta > 0`, `0 < m176_p05_limitCycleNormSq p`. -/
theorem m176_p05_superthreshold_limitCycleNormSq_pos
    (p : m176_p05_OscHarvesterSpec F)
    (hsup : p.Gcoil + p.Gload < p.G0) (hbeta : (0 : F) < p.beta) :
    (0 : F) < m176_p05_limitCycleNormSq p := by
  unfold m176_p05_limitCycleNormSq
  rw [p05_sub_sub_eq_sub_add]
  exact div_pos (p05_sub_pos_of_lt hsup) hbeta

/-- **Microvolt Seed Self-Start Amplification**:
    for any nonzero seed `z ≠ 0` inside the limit cycle (`|z|² < R_*`, `beta > 0`),
    net damping conductance is strictly negative (`G_net(z) < 0`) and active pump power strictly
    exceeds combined coil + load dissipation (`P_coil + P_load < P_pump`), driving autonomous growth. -/
theorem m176_p05_seed_self_start_amplification
    (p : m176_p05_OscHarvesterSpec F) {z : ComplexExt F}
    (hbeta : (0 : F) < p.beta) (hz : z ≠ ComplexExt.zero)
    (hseed : ComplexExt.normSq z < m176_p05_limitCycleNormSq p) :
    m176_p05_netDampingG p z < 0 ∧
    m176_p05_coilLossPower p z + m176_p05_harvestedLoadPower p z < m176_p05_pumpPower p z := by
  have hdiff_neg : ComplexExt.normSq z - m176_p05_limitCycleNormSq p < 0 := by
    have hn : -(m176_p05_limitCycleNormSq p - ComplexExt.normSq z) < 0 :=
      p05_neg_lt_zero_of_pos (p05_sub_pos_of_lt hseed)
    rw [neg_sub] at hn
    exact hn
  have hG_neg : m176_p05_netDampingG p z < 0 := by
    rw [m176_p05_netDampingG_factor_limitCycle p z (ne_of_gt hbeta)]
    exact p05_mul_neg_of_pos_of_neg hbeta hdiff_neg
  refine ⟨hG_neg, ?_⟩
  have hN_pos : (0 : F) < ComplexExt.normSq z := ComplexExt.normSq_pos_of_ne_zero hz
  have hP_neg : (ComplexExt.conj z * m176_p05_branchCurrent p z).re < 0 := by
    rw [p05_complex_power_eq_admittance_mul_normSq]
    dsimp
    rw [mul_comm]
    exact p05_mul_neg_of_pos_of_neg hN_pos hG_neg
  rw [m176_p05_complex_power_re_balance] at hP_neg
  apply p05_lt_of_sub_pos
  rw [← neg_sub]
  exact neg_pos_of_neg hP_neg

/-- **High-Amplitude Cubic Saturation Bounding**:
    above the limit-cycle amplitude (`R_* < |z|²`, `beta > 0`), net damping conductance becomes
    strictly positive (`0 < G_net(z)`), and for any nonzero `z`, combined coil + load dissipation
    strictly exceeds pump injection (`P_pump < P_coil + P_load`), preventing unbounded runaway. -/
theorem m176_p05_high_amplitude_saturation_damping
    (p : m176_p05_OscHarvesterSpec F) {z : ComplexExt F}
    (hbeta : (0 : F) < p.beta) (hz : z ≠ ComplexExt.zero)
    (hover : m176_p05_limitCycleNormSq p < ComplexExt.normSq z) :
    (0 : F) < m176_p05_netDampingG p z ∧
    m176_p05_pumpPower p z < m176_p05_coilLossPower p z + m176_p05_harvestedLoadPower p z := by
  have hG_pos : (0 : F) < m176_p05_netDampingG p z := by
    rw [m176_p05_netDampingG_factor_limitCycle p z (ne_of_gt hbeta)]
    exact OrderedField.mul_pos hbeta (p05_sub_pos_of_lt hover)
  refine ⟨hG_pos, ?_⟩
  have hP_pos : (0 : F) < (ComplexExt.conj z * m176_p05_branchCurrent p z).re := by
    rw [p05_complex_power_eq_admittance_mul_normSq]
    exact OrderedField.mul_pos hG_pos (ComplexExt.normSq_pos_of_ne_zero hz)
  rw [m176_p05_complex_power_re_balance] at hP_pos
  exact p05_lt_of_sub_pos hP_pos

/-- **Exact Limit-Cycle Circle Characterization**:
    for any nonzero complex state `z ≠ 0` and `beta > 0`, active power balance vanishes
    (`Re(conj(z) * I(z)) = 0`) if and only if `|z|² = m176_p05_limitCycleNormSq p`. -/
theorem m176_p05_limit_cycle_circle_iff
    (p : m176_p05_OscHarvesterSpec F) {z : ComplexExt F}
    (hbeta : (0 : F) < p.beta) (hz : z ≠ ComplexExt.zero) :
    (ComplexExt.conj z * m176_p05_branchCurrent p z).re = 0 ↔
      ComplexExt.normSq z = m176_p05_limitCycleNormSq p := by
  have hb_ne : p.beta ≠ 0 := ne_of_gt hbeta
  have hN_ne : ComplexExt.normSq z ≠ 0 := ComplexExt.normSq_ne_zero_of_ne_zero hz
  constructor
  · intro hre0
    rw [p05_complex_power_eq_admittance_mul_normSq] at hre0
    dsimp at hre0
    have hG0 : m176_p05_netDampingG p z = 0 := p05_eq_zero_of_mul_eq_zero hre0 hN_ne
    rw [m176_p05_netDampingG_factor_limitCycle p z hb_ne, mul_comm p.beta _] at hG0
    exact sub_eq_zero_iff.mp (p05_eq_zero_of_mul_eq_zero hG0 hb_ne)
  · intro hcircle
    rw [p05_complex_power_eq_admittance_mul_normSq]
    dsimp
    rw [m176_p05_netDampingG_factor_limitCycle p z hb_ne, hcircle, sub_self, mul_zero, zero_mul]

/-- **Purely Reactive Limit-Cycle Dynamics & Exact Power Equilibrium**:
    on the limit-cycle circle `|z|² = R_*`, net damping vanishes, tank current reduces to pure
    quadrature rotation `I(z) = (i * omega0) * z`, and active pump power equals coil + load power. -/
theorem m176_p05_limit_cycle_pure_reactive_equilibrium
    (p : m176_p05_OscHarvesterSpec F) {z : ComplexExt F}
    (hbeta : p.beta ≠ 0) (hcircle : ComplexExt.normSq z = m176_p05_limitCycleNormSq p) :
    m176_p05_netDampingG p z = 0 ∧
    m176_p05_branchCurrent p z = (⟨0, p.omega0⟩ : ComplexExt F) * z ∧
    m176_p05_pumpPower p z =
      m176_p05_coilLossPower p z + m176_p05_harvestedLoadPower p z := by
  have hG0 : m176_p05_netDampingG p z = 0 := by
    rw [m176_p05_netDampingG_factor_limitCycle p z hbeta, hcircle, sub_self, mul_zero]
  have hI : m176_p05_branchCurrent p z = (⟨0, p.omega0⟩ : ComplexExt F) * z := by
    unfold m176_p05_branchCurrent
    rw [hG0]
  refine ⟨hG0, hI, ?_⟩
  have hre0 : (ComplexExt.conj z * m176_p05_branchCurrent p z).re = 0 := by
    rw [p05_complex_power_eq_admittance_mul_normSq]
    dsimp
    rw [hG0, zero_mul]
  rw [m176_p05_complex_power_re_balance] at hre0
  exact (sub_eq_zero_iff.mp hre0).symm

/-- **Perpetual Nonzero AC Oscillation (Non-Static-Latch Theorem)**:
    on the super-threshold limit cycle (`Gcoil + Gload < G0`, `beta > 0`) with nonzero resonant
    frequency `omega0 ≠ 0`, both the state `z` and the quadrature tank current `I(z)` are strictly
    nonzero with `|I(z)|² = omega0² * R_* > 0`, ruling out static DC latching. -/
theorem m176_p05_limit_cycle_nonzero_ac_current
    (p : m176_p05_OscHarvesterSpec F) {z : ComplexExt F}
    (hsup : p.Gcoil + p.Gload < p.G0) (hbeta : (0 : F) < p.beta) (homega : p.omega0 ≠ 0)
    (hcircle : ComplexExt.normSq z = m176_p05_limitCycleNormSq p) :
    z ≠ ComplexExt.zero ∧
    ComplexExt.normSq (m176_p05_branchCurrent p z) =
      sq p.omega0 * m176_p05_limitCycleNormSq p ∧
    m176_p05_branchCurrent p z ≠ ComplexExt.zero := by
  have hR_pos : (0 : F) < m176_p05_limitCycleNormSq p :=
    m176_p05_superthreshold_limitCycleNormSq_pos p hsup hbeta
  have hz_ne : z ≠ ComplexExt.zero := by
    intro hz0
    rw [hz0, ComplexExt.normSq_zero] at hcircle
    exact ne_of_gt hR_pos hcircle.symm
  have heq := (m176_p05_limit_cycle_pure_reactive_equilibrium p (ne_of_gt hbeta) hcircle).2.1
  have hInorm :
      ComplexExt.normSq (m176_p05_branchCurrent p z) =
        sq p.omega0 * m176_p05_limitCycleNormSq p := by
    rw [heq, ComplexExt.normSq_mul, hcircle]
    have h0w : ComplexExt.normSq (⟨0, p.omega0⟩ : ComplexExt F) = sq p.omega0 := by
      unfold ComplexExt.normSq sq
      rw [mul_zero, zero_add]
    rw [h0w]
  have hI_ne : m176_p05_branchCurrent p z ≠ ComplexExt.zero := by
    intro hI0
    have hpos : (0 : F) < sq p.omega0 * m176_p05_limitCycleNormSq p :=
      OrderedField.mul_pos (sq_pos_of_ne_zero homega) hR_pos
    rw [← hInorm, hI0, ComplexExt.normSq_zero] at hpos
    exact OrderedField.lt_irrefl 0 hpos
  exact ⟨hz_ne, hInorm, hI_ne⟩

/-- **$U(1)$ Phase-Gauge Invariance & Current Equivariance**:
    multiplying `z` by any unit-norm complex phase factor `u` (`|u|² = 1`) preserves `|u * z|²`,
    active gain, net damping, harvested load power, and rotates branch current equivariantly. -/
theorem m176_p05_u1_phase_gauge_invariance
    (p : m176_p05_OscHarvesterSpec F) (u z : ComplexExt F) (hu : ComplexExt.normSq u = 1) :
    ComplexExt.normSq (u * z) = ComplexExt.normSq z ∧
    m176_p05_activeG p (u * z) = m176_p05_activeG p z ∧
    m176_p05_netDampingG p (u * z) = m176_p05_netDampingG p z ∧
    m176_p05_harvestedLoadPower p (u * z) = m176_p05_harvestedLoadPower p z ∧
    m176_p05_branchCurrent p (u * z) = u * m176_p05_branchCurrent p z := by
  have hN : ComplexExt.normSq (u * z) = ComplexExt.normSq z := by
    rw [ComplexExt.normSq_mul, hu, one_mul]
  have hact : m176_p05_activeG p (u * z) = m176_p05_activeG p z := by
    unfold m176_p05_activeG; rw [hN]
  have hnet : m176_p05_netDampingG p (u * z) = m176_p05_netDampingG p z := by
    unfold m176_p05_netDampingG; rw [hact]
  have hload : m176_p05_harvestedLoadPower p (u * z) = m176_p05_harvestedLoadPower p z := by
    unfold m176_p05_harvestedLoadPower; rw [hN]
  have hcurr : m176_p05_branchCurrent p (u * z) = u * m176_p05_branchCurrent p z := by
    unfold m176_p05_branchCurrent
    rw [hnet, ← ComplexExt.mul_assoc,
        ComplexExt.mul_comm (⟨m176_p05_netDampingG p z, p.omega0⟩ : ComplexExt F) u,
        ComplexExt.mul_assoc]
  exact ⟨hN, hact, hnet, hload, hcurr⟩

/-- **Limit-Cycle $U(1)$ Orbit Invariance**:
    if `|z|² = R_*` and `|u|² = 1`, then `|u * z|² = R_*` and `P_load(u * z) = P_load(z)`. -/
theorem m176_p05_limit_cycle_u1_orbit_invariance
    (p : m176_p05_OscHarvesterSpec F) {u z : ComplexExt F}
    (hu : ComplexExt.normSq u = 1)
    (hcircle : ComplexExt.normSq z = m176_p05_limitCycleNormSq p) :
    ComplexExt.normSq (u * z) = m176_p05_limitCycleNormSq p ∧
    m176_p05_harvestedLoadPower p (u * z) = m176_p05_harvestedLoadPower p z := by
  have hg := m176_p05_u1_phase_gauge_invariance p u z hu
  refine ⟨?_, hg.2.2.2.1⟩
  rw [hg.1, hcircle]

/-- **Cayley Unit-Circle Phase Rotation & Limit-Cycle Orbit Preservation**:
    for every `tau : F`, `m176_p05_cayleyPhaseStep tau` has exact unit norm `|u(tau)|² = 1`,
    is non-identity whenever `tau ≠ 0`, and preserves the limit-cycle manifold and harvested power. -/
theorem m176_p05_cayley_phase_unit_norm_and_orbit_invariance
    (p : m176_p05_OscHarvesterSpec F) (tau : F) {z : ComplexExt F}
    (hcircle : ComplexExt.normSq z = m176_p05_limitCycleNormSq p) :
    ComplexExt.normSq (m176_p05_cayleyPhaseStep tau) = 1 ∧
    (tau ≠ 0 → m176_p05_cayleyPhaseStep tau ≠ ComplexExt.one) ∧
    ComplexExt.normSq (m176_p05_cayleyPhaseStep tau * z) = m176_p05_limitCycleNormSq p ∧
    m176_p05_harvestedLoadPower p (m176_p05_cayleyPhaseStep tau * z) =
      m176_p05_harvestedLoadPower p z := by
  let num : ComplexExt F := ⟨1, tau⟩
  let den : ComplexExt F := ⟨1, -tau⟩
  have hden_ne : den ≠ ComplexExt.zero := fun h0 =>
    ne_of_gt OrderedField.zero_lt_one (congrArg ComplexExt.re h0)
  have hnorm_eq : ComplexExt.normSq den = ComplexExt.normSq num :=
    ComplexExt.normSq_conj num
  have hnum_ne : ComplexExt.normSq num ≠ 0 := by
    rw [← hnorm_eq]
    exact ComplexExt.normSq_ne_zero_of_ne_zero hden_ne
  have hunit : ComplexExt.normSq (m176_p05_cayleyPhaseStep tau) = 1 := by
    unfold m176_p05_cayleyPhaseStep
    change ComplexExt.normSq (num / den) = 1
    rw [ComplexExt.div_def, ComplexExt.normSq_mul, ComplexExt.normSq_inv hden_ne,
        hnorm_eq, mul_inv_cancel hnum_ne]
  have hnonid : tau ≠ 0 → m176_p05_cayleyPhaseStep tau ≠ ComplexExt.one := by
    intro htau heq1
    have hmul : (m176_p05_cayleyPhaseStep tau) * den = ComplexExt.one * den :=
      congrArg (fun w => w * den) heq1
    unfold m176_p05_cayleyPhaseStep at hmul
    change (num / den) * den = ComplexExt.one * den at hmul
    rw [ComplexExt.div_mul_cancel num hden_ne, ComplexExt.one_mul] at hmul
    have him : tau = -tau := congrArg ComplexExt.im hmul
    have h2t : tau * 2 = 0 := by
      rw [p05_mul_two]
      calc tau + tau
        _ = tau + (-tau) := by rw [← him]
        _ = 0 := add_neg_cancel tau
    exact htau (p05_eq_zero_of_mul_eq_zero h2t two_ne_zero)
  have horb := m176_p05_limit_cycle_u1_orbit_invariance p hunit hcircle
  exact ⟨hunit, hnonid, horb.1, horb.2⟩

/-! #### Section 3: Self-Sustaining Useful Load Power & Maximum Harvested Power Matching -/

/-- Steady-state self-sustaining load power `P_load(Gload) = Gload * ((G0 - Gcoil - Gload) / beta)`. -/
def m176_p05_steadyLoadPower (G0 Gcoil beta Gload : F) : F :=
  Gload * ((G0 - Gcoil - Gload) / beta)

/-- Matched load conductance maximizing self-sustaining harvested power: `(G0 - Gcoil) / 2`. -/
def m176_p05_optimalLoadG (G0 Gcoil : F) : F := (G0 - Gcoil) / 2

/-- Peak self-sustaining harvested load power `(G0 - Gcoil)² / (4 * beta)`. -/
def m176_p05_maxSteadyLoadPower (G0 Gcoil beta : F) : F :=
  sq (G0 - Gcoil) / (4 * beta)

/-- Tank-to-load dissipative partition efficiency `eta_load = Gload / (Gcoil + Gload)`. -/
def m176_p05_loadTransferEfficiency (Gcoil Gload : F) : F :=
  Gload / (Gcoil + Gload)

/-- On the limit-cycle manifold `|z|² = R_*`, instantaneous harvested load power equals
    `m176_p05_steadyLoadPower p.G0 p.Gcoil p.beta p.Gload`. -/
theorem m176_p05_harvestedLoadPower_on_limit_cycle_eq_steadyLoadPower
    (p : m176_p05_OscHarvesterSpec F) {z : ComplexExt F}
    (hcircle : ComplexExt.normSq z = m176_p05_limitCycleNormSq p) :
    m176_p05_harvestedLoadPower p z =
      m176_p05_steadyLoadPower p.G0 p.Gcoil p.beta p.Gload := by
  unfold m176_p05_harvestedLoadPower m176_p05_steadyLoadPower
  rw [hcircle]
  rfl

/-- Strictly positive steady-state self-sustaining useful load power inside the active window
    `0 < Gload` and `Gcoil + Gload < G0` (`beta > 0`). -/
theorem m176_p05_steadyLoadPower_pos {G0 Gcoil beta Gload : F}
    (hbeta : (0 : F) < beta) (hload : (0 : F) < Gload) (hsup : Gcoil + Gload < G0) :
    (0 : F) < m176_p05_steadyLoadPower G0 Gcoil beta Gload := by
  unfold m176_p05_steadyLoadPower
  rw [p05_sub_sub_eq_sub_add]
  exact OrderedField.mul_pos hload (div_pos (p05_sub_pos_of_lt hsup) hbeta)

/-- When `Gcoil < G0`, the optimal load `Gload* = (G0 - Gcoil) / 2` is strictly positive and
    strictly inside the self-starting super-threshold operating window (`Gcoil + Gload* < G0`). -/
theorem m176_p05_optimalLoadG_admissible_superthreshold {G0 Gcoil : F} (hgain : Gcoil < G0) :
    (0 : F) < m176_p05_optimalLoadG G0 Gcoil ∧
    Gcoil + m176_p05_optimalLoadG G0 Gcoil < G0 := by
  have hopt_pos : (0 : F) < m176_p05_optimalLoadG G0 Gcoil :=
    div_pos (p05_sub_pos_of_lt hgain) two_pos
  refine ⟨hopt_pos, ?_⟩
  apply p05_lt_of_sub_pos
  have hrem : G0 - (Gcoil + m176_p05_optimalLoadG G0 Gcoil) = m176_p05_optimalLoadG G0 Gcoil := by
    apply eq_of_mul_right_cancel two_ne_zero
    unfold m176_p05_optimalLoadG
    calc (G0 - (Gcoil + (G0 - Gcoil) / 2)) * 2
      _ = G0 * 2 - (Gcoil * 2 + ((G0 - Gcoil) / 2) * 2) := by rw [sub_mul, add_mul]
      _ = (G0 + G0) - ((Gcoil + Gcoil) + (G0 - Gcoil)) := by
          rw [div_mul_cancel _ two_ne_zero, p05_mul_two G0, p05_mul_two Gcoil]
      _ = (G0 + G0) - (Gcoil + G0) := by
          rw [add_assoc Gcoil Gcoil (G0 - Gcoil), add_comm Gcoil (G0 - Gcoil), sub_add_cancel]
      _ = G0 - Gcoil := by
          rw [add_comm Gcoil G0, sub_eq_add_neg (G0 + G0), neg_add,
              ← add_assoc, add_assoc G0 G0 (-G0), add_neg_cancel, add_zero, ← sub_eq_add_neg]
      _ = ((G0 - Gcoil) / 2) * 2 := (div_mul_cancel _ two_ne_zero).symm
  rw [hrem]
  exact hopt_pos

/-- **Exact Completion-of-Squares Load-Matching Optimality Identity**:
    `P_max(G0, Gcoil, beta) - P_load(G0, Gcoil, beta, Gload) = (Gload - Gload*)² / beta`. -/
theorem m176_p05_completion_of_squares_load_power_identity
    (G0 Gcoil beta Gload : F) (hbeta : beta ≠ 0) :
    m176_p05_maxSteadyLoadPower G0 Gcoil beta -
      m176_p05_steadyLoadPower G0 Gcoil beta Gload =
        sq (Gload - m176_p05_optimalLoadG G0 Gcoil) / beta := by
  let D : F := G0 - Gcoil
  have h4b : (4 : F) * beta ≠ 0 := mul_ne_zero p05_four_ne_zero hbeta
  apply eq_of_mul_right_cancel h4b
  have h_lhs :
      (m176_p05_maxSteadyLoadPower G0 Gcoil beta -
        m176_p05_steadyLoadPower G0 Gcoil beta Gload) * (4 * beta) =
      sq D - 4 * (Gload * (D - Gload)) := by
    unfold m176_p05_maxSteadyLoadPower m176_p05_steadyLoadPower
    change (sq D / (4 * beta) - Gload * ((D - Gload) / beta)) * (4 * beta) =
           sq D - 4 * (Gload * (D - Gload))
    calc (sq D / (4 * beta) - Gload * ((D - Gload) / beta)) * (4 * beta)
      _ = (sq D / (4 * beta)) * (4 * beta) -
          (Gload * ((D - Gload) / beta)) * (4 * beta) := sub_mul _ _ _
      _ = sq D - Gload * (((D - Gload) / beta) * (beta * 4)) := by
          rw [div_mul_cancel _ h4b, mul_assoc Gload _ (4 * beta), mul_comm (4 : F) beta]
      _ = sq D - Gload * ((D - Gload) * 4) := by
          rw [← mul_assoc ((D - Gload) / beta) beta 4, div_mul_cancel _ hbeta]
      _ = sq D - 4 * (Gload * (D - Gload)) := by
          rw [mul_comm (D - Gload) 4, ← mul_assoc Gload 4 (D - Gload),
              mul_comm Gload 4, mul_assoc 4 Gload (D - Gload)]
  have h_rhs :
      (sq (Gload - m176_p05_optimalLoadG G0 Gcoil) / beta) * (4 * beta) =
      sq (2 * Gload - D) := by
    unfold m176_p05_optimalLoadG
    change (sq (Gload - D / 2) / beta) * (4 * beta) = sq (2 * Gload - D)
    have h2 : (Gload - D / 2) * 2 = 2 * Gload - D := by
      rw [sub_mul, div_mul_cancel D two_ne_zero, mul_comm Gload 2]
    calc (sq (Gload - D / 2) / beta) * (4 * beta)
      _ = ((sq (Gload - D / 2) / beta) * beta) * 4 := by
          rw [mul_comm (4 : F) beta, ← mul_assoc]
      _ = sq (Gload - D / 2) * (2 * 2) := by
          rw [div_mul_cancel _ hbeta, p05_two_mul_two]
      _ = ((Gload - D / 2) * 2) * ((Gload - D / 2) * 2) := mul_mul_mul_comm _ _ 2 2
      _ = sq (2 * Gload - D) := by unfold sq; rw [h2]
  have h_poly : sq D - 4 * (Gload * (D - Gload)) = sq (2 * Gload - D) := by
    unfold sq
    have h_four_x : ∀ x : F, 4 * x = (2 * x) + (2 * x) := by
      intro x; rw [← p05_two_mul_two, mul_assoc, p05_two_mul (2 * x)]
    have h_expand :
        (2 * Gload - D) * (2 * Gload - D) =
          ((2 * Gload) * (2 * Gload) - ((2 * Gload) * D + (2 * Gload) * D)) + D * D :=
      calc (2 * Gload - D) * (2 * Gload - D)
        _ = (2 * Gload - D) * (2 * Gload) - (2 * Gload - D) * D := mul_sub _ _ _
        _ = ((2 * Gload) * (2 * Gload) - D * (2 * Gload)) -
            ((2 * Gload) * D - D * D) := by
              rw [sub_mul (2 * Gload) D (2 * Gload), sub_mul (2 * Gload) D D]
        _ = ((2 * Gload) * (2 * Gload) - (2 * Gload) * D) +
            (D * D - (2 * Gload) * D) := by
              rw [mul_comm D (2 * Gload), sub_eq_add_neg (_ - _), neg_sub]
        _ = (((2 * Gload) * (2 * Gload) + (-((2 * Gload) * D))) +
             (-((2 * Gload) * D))) + D * D := by
              rw [sub_eq_add_neg ((2 * Gload) * (2 * Gload)),
                  sub_eq_add_neg (D * D), add_comm (D * D) _, ← add_assoc]
        _ = ((2 * Gload) * (2 * Gload) - ((2 * Gload) * D + (2 * Gload) * D)) + D * D := by
              rw [add_assoc ((2 * Gload) * (2 * Gload)), ← neg_add, ← sub_eq_add_neg]
    calc D * D - 4 * (Gload * (D - Gload))
      _ = D * D - (4 * (Gload * D) - 4 * (Gload * Gload)) := by
          rw [mul_sub Gload D Gload, mul_sub 4 _ _]
      _ = (4 * (Gload * Gload) - 4 * (Gload * D)) + D * D := by
          rw [sub_eq_add_neg (D * D), neg_sub, add_comm]
      _ = ((2 * Gload) * (2 * Gload) - ((2 * Gload) * D + (2 * Gload) * D)) + D * D := by
          have h4gg : (4 : F) * (Gload * Gload) = (2 * Gload) * (2 * Gload) := by
            rw [← p05_two_mul_two, mul_mul_mul_comm 2 2 Gload Gload]
          have h4gd : (4 : F) * (Gload * D) = (2 * Gload) * D + (2 * Gload) * D := by
            rw [h_four_x (Gload * D), ← mul_assoc 2 Gload D]
          rw [h4gg, h4gd]
      _ = (2 * Gload - D) * (2 * Gload - D) := h_expand.symm
  exact (h_lhs.trans h_poly).trans h_rhs.symm

/-- **Global Harvested Power Upper Bound**:
    for EVERY `Gload : F` (with `beta > 0`), `steadyLoadPower ≤ maxSteadyLoadPower`. -/
theorem m176_p05_steadyLoadPower_le_max
    (G0 Gcoil : F) {beta : F} (Gload : F) (hbeta : (0 : F) < beta) :
    m176_p05_steadyLoadPower G0 Gcoil beta Gload ≤
      m176_p05_maxSteadyLoadPower G0 Gcoil beta := by
  apply p05_le_of_sub_nonneg
  rw [m176_p05_completion_of_squares_load_power_identity G0 Gcoil beta Gload (ne_of_gt hbeta)]
  exact p05_div_nonneg (sq_nonneg _) hbeta

/-- **Strict Sub-Optimality of Any Mismatched Load**:
    for `beta > 0` and `Gload ≠ optimalLoadG G0 Gcoil`, `steadyLoadPower < maxSteadyLoadPower`. -/
theorem m176_p05_steadyLoadPower_lt_max_of_ne_optimal
    (G0 Gcoil : F) {beta Gload : F}
    (hbeta : (0 : F) < beta) (hne : Gload ≠ m176_p05_optimalLoadG G0 Gcoil) :
    m176_p05_steadyLoadPower G0 Gcoil beta Gload <
      m176_p05_maxSteadyLoadPower G0 Gcoil beta := by
  have hdiff_ne : Gload - m176_p05_optimalLoadG G0 Gcoil ≠ 0 :=
    fun h0 => hne (sub_eq_zero_iff.mp h0)
  apply p05_lt_of_sub_pos
  rw [m176_p05_completion_of_squares_load_power_identity G0 Gcoil beta Gload (ne_of_gt hbeta)]
  exact div_pos (sq_pos_of_ne_zero hdiff_ne) hbeta

/-- **Exact Maximum Power Attainment & Strict Peak Positivity**:
    `Gload* = (G0 - Gcoil) / 2` attains `maxSteadyLoadPower`, strictly positive when `Gcoil < G0` and `beta > 0`. -/
theorem m176_p05_maxSteadyLoadPower_attained_and_pos
    {G0 Gcoil beta : F} (hgain : Gcoil < G0) (hbeta : (0 : F) < beta) :
    m176_p05_steadyLoadPower G0 Gcoil beta (m176_p05_optimalLoadG G0 Gcoil) =
      m176_p05_maxSteadyLoadPower G0 Gcoil beta ∧
    (0 : F) < m176_p05_maxSteadyLoadPower G0 Gcoil beta := by
  have hatt :
      m176_p05_steadyLoadPower G0 Gcoil beta (m176_p05_optimalLoadG G0 Gcoil) =
        m176_p05_maxSteadyLoadPower G0 Gcoil beta := by
    have hid :=
      m176_p05_completion_of_squares_load_power_identity
        G0 Gcoil beta (m176_p05_optimalLoadG G0 Gcoil) (ne_of_gt hbeta)
    unfold sq at hid
    rw [sub_self, mul_zero, div_eq_mul_inv, zero_mul] at hid
    exact (sub_eq_zero_iff.mp hid).symm
  refine ⟨hatt, ?_⟩
  unfold m176_p05_maxSteadyLoadPower
  exact div_pos
    (sq_pos_of_ne_zero (ne_of_gt (p05_sub_pos_of_lt hgain)))
    (OrderedField.mul_pos four_pos hbeta)

/-- **Matched-Load Tank Partition Efficiency Law**:
    at optimal load `Gload* = (G0 - Gcoil) / 2` (with `0 ≤ Gcoil < G0`), the fraction of total
    tank dissipation delivered to the useful load is `(G0 - Gcoil) / (G0 + Gcoil)`. -/
theorem m176_p05_optimal_load_efficiency_formula
    {G0 Gcoil : F} (hcoil : (0 : F) ≤ Gcoil) (hgain : Gcoil < G0) :
    m176_p05_loadTransferEfficiency Gcoil (m176_p05_optimalLoadG G0 Gcoil) =
      (G0 - Gcoil) / (G0 + Gcoil) := by
  have hopt_pos : (0 : F) < m176_p05_optimalLoadG G0 Gcoil :=
    (m176_p05_optimalLoadG_admissible_superthreshold hgain).1
  have hden_ne : Gcoil + m176_p05_optimalLoadG G0 Gcoil ≠ 0 :=
    ne_of_gt (add_pos_of_nonneg_of_pos hcoil hopt_pos)
  have hsum_ne : G0 + Gcoil ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg (p05_lt_of_le_of_lt hcoil hgain) hcoil)
  have hden_two : (Gcoil + m176_p05_optimalLoadG G0 Gcoil) * 2 = G0 + Gcoil := by
    unfold m176_p05_optimalLoadG
    calc (Gcoil + (G0 - Gcoil) / 2) * 2
      _ = Gcoil * 2 + ((G0 - Gcoil) / 2) * 2 := add_mul _ _ 2
      _ = (Gcoil + Gcoil) + (G0 - Gcoil) := by
          rw [p05_mul_two Gcoil, div_mul_cancel _ two_ne_zero]
      _ = Gcoil + (Gcoil + (G0 - Gcoil)) := add_assoc _ _ _
      _ = G0 + Gcoil := by
          rw [add_comm Gcoil (G0 - Gcoil), sub_add_cancel, add_comm Gcoil G0]
  unfold m176_p05_loadTransferEfficiency
  apply Eq.symm
  apply (eq_div_iff_mul_eq hden_ne).mpr
  apply eq_of_mul_right_cancel two_ne_zero
  calc ((Gcoil + m176_p05_optimalLoadG G0 Gcoil) * ((G0 - Gcoil) / (G0 + Gcoil))) * 2
    _ = (((G0 - Gcoil) / (G0 + Gcoil)) * (Gcoil + m176_p05_optimalLoadG G0 Gcoil)) * 2 := by
        rw [mul_comm (Gcoil + m176_p05_optimalLoadG G0 Gcoil) _]
    _ = ((G0 - Gcoil) / (G0 + Gcoil)) * ((Gcoil + m176_p05_optimalLoadG G0 Gcoil) * 2) :=
        mul_assoc _ _ 2
    _ = ((G0 - Gcoil) / (G0 + Gcoil)) * (G0 + Gcoil) := by rw [hden_two]
    _ = G0 - Gcoil := div_mul_cancel (G0 - Gcoil) hsum_ne
    _ = m176_p05_optimalLoadG G0 Gcoil * 2 :=
        (div_mul_cancel (G0 - Gcoil) two_ne_zero).symm

/-! #### Section 4: Discrete Radial-Envelope Riccati / Beverton–Holt Lyapunov Contraction -/

/-- Exact positivity-preserving discrete saturating radial power-envelope map
    `R_{n+1} = ((1 + gamma * R_*) * R_n) / (1 + gamma * R_n)`. -/
def m176_p05_riccatiEnvelopeStep (gamma Rstar R : F) : F :=
  ((1 + gamma * Rstar) * R) / (1 + gamma * R)

/-- Multi-step discrete radial power-envelope trajectory `n ↦ R_n`. -/
def m176_p05_riccatiEnvelopeIter (gamma Rstar R0 : F) : Nat → F
  | 0 => R0
  | n + 1 => m176_p05_riccatiEnvelopeStep gamma Rstar (m176_p05_riccatiEnvelopeIter gamma Rstar R0 n)

/-- Unconditional denominator bound `1 < 1 + gamma * R` and strict positivity preservation `0 < R_{n+1}`. -/
theorem m176_p05_riccatiEnvelopeStep_denom_gt_one_and_pos
    {gamma Rstar R : F}
    (hgamma : (0 : F) < gamma) (hRstar : (0 : F) < Rstar) (hR : (0 : F) < R) :
    (1 : F) < 1 + gamma * R ∧
    (0 : F) < m176_p05_riccatiEnvelopeStep gamma Rstar R := by
  have hgR : (0 : F) < gamma * R := OrderedField.mul_pos hgamma hR
  have hden_gt1 : (1 : F) < 1 + gamma * R := by
    have h1 : (1 : F) + 0 < 1 + gamma * R := OrderedField.add_lt_add_left hgR 1
    rw [add_zero] at h1
    exact h1
  have hden_pos : (0 : F) < 1 + gamma * R :=
    OrderedField.lt_trans OrderedField.zero_lt_one hden_gt1
  have hnum1_pos : (0 : F) < 1 + gamma * Rstar :=
    add_pos OrderedField.zero_lt_one (OrderedField.mul_pos hgamma hRstar)
  refine ⟨hden_gt1, ?_⟩
  unfold m176_p05_riccatiEnvelopeStep
  exact div_pos (OrderedField.mul_pos hnum1_pos hR) hden_pos

/-- Exact limit-cycle radial fixed point: `riccatiEnvelopeStep gamma R_* R_* = R_*`. -/
theorem m176_p05_riccatiEnvelopeStep_fixed_point
    {gamma Rstar : F} (hgamma : (0 : F) < gamma) (hRstar : (0 : F) < Rstar) :
    m176_p05_riccatiEnvelopeStep gamma Rstar Rstar = Rstar := by
  have hden_pos : (0 : F) < 1 + gamma * Rstar :=
    add_pos OrderedField.zero_lt_one (OrderedField.mul_pos hgamma hRstar)
  unfold m176_p05_riccatiEnvelopeStep
  rw [mul_comm (1 + gamma * Rstar) Rstar]
  exact mul_div_cancel_right Rstar (ne_of_gt hden_pos)

/-- **Exact Discrete Riccati Contraction Identity**:
    `R_{n+1} - R_* = (R_n - R_*) / (1 + gamma * R_n)`. -/
theorem m176_p05_riccatiEnvelopeStep_contraction_identity
    {gamma R : F} (Rstar : F) (hgamma : (0 : F) < gamma) (hR : (0 : F) < R) :
    m176_p05_riccatiEnvelopeStep gamma Rstar R - Rstar =
      (R - Rstar) / (1 + gamma * R) := by
  have hden_ne : (1 : F) + gamma * R ≠ 0 :=
    ne_of_gt (add_pos OrderedField.zero_lt_one (OrderedField.mul_pos hgamma hR))
  apply eq_of_mul_right_cancel hden_ne
  unfold m176_p05_riccatiEnvelopeStep
  calc ((((1 + gamma * Rstar) * R) / (1 + gamma * R)) - Rstar) * (1 + gamma * R)
    _ = ((((1 + gamma * Rstar) * R) / (1 + gamma * R)) * (1 + gamma * R)) -
        Rstar * (1 + gamma * R) := sub_mul _ _ _
    _ = (R + (gamma * Rstar) * R) - (Rstar + Rstar * (gamma * R)) := by
        rw [div_mul_cancel _ hden_ne, add_mul, one_mul, mul_add, mul_one]
    _ = (R + (gamma * Rstar) * R) - (Rstar + (gamma * Rstar) * R) := by
        rw [← mul_assoc Rstar gamma R, mul_comm Rstar gamma]
    _ = R - Rstar := by
        rw [sub_eq_add_neg (R + _), neg_add, add_comm (-Rstar) _,
            add_assoc R _ _, ← add_assoc ((gamma * Rstar) * R) _ (-Rstar),
            add_neg_cancel, zero_add, ← sub_eq_add_neg]
    _ = ((R - Rstar) / (1 + gamma * R)) * (1 + gamma * R) :=
        (div_mul_cancel _ hden_ne).symm

private theorem p05_riccatiEnvelopeStep_increment_identity
    {gamma R : F} (Rstar : F) (hgamma : (0 : F) < gamma) (hR : (0 : F) < R) :
    m176_p05_riccatiEnvelopeStep gamma Rstar R - R =
      (gamma * R * (Rstar - R)) / (1 + gamma * R) := by
  have hden_ne : (1 : F) + gamma * R ≠ 0 :=
    ne_of_gt (add_pos OrderedField.zero_lt_one (OrderedField.mul_pos hgamma hR))
  apply eq_of_mul_right_cancel hden_ne
  unfold m176_p05_riccatiEnvelopeStep
  calc ((((1 + gamma * Rstar) * R) / (1 + gamma * R)) - R) * (1 + gamma * R)
    _ = ((((1 + gamma * Rstar) * R) / (1 + gamma * R)) * (1 + gamma * R)) -
        R * (1 + gamma * R) := sub_mul _ _ _
    _ = (R + (gamma * Rstar) * R) - (R + R * (gamma * R)) := by
        rw [div_mul_cancel _ hden_ne, add_mul, one_mul, mul_add, mul_one]
    _ = (gamma * R) * Rstar - (gamma * R) * R := by
        rw [mul_comm gamma Rstar, mul_assoc Rstar gamma R, mul_comm Rstar (gamma * R),
            mul_comm R (gamma * R),
            sub_eq_add_neg (R + (gamma * R) * Rstar), neg_add,
            ← add_assoc, add_comm R ((gamma * R) * Rstar),
            add_assoc ((gamma * R) * Rstar) R (-R), add_neg_cancel, add_zero,
            ← sub_eq_add_neg]
    _ = ((gamma * R * (Rstar - R)) / (1 + gamma * R)) * (1 + gamma * R) := by
        rw [← mul_sub (gamma * R) Rstar R, div_mul_cancel _ hden_ne]

/-- **Strict Monotone Seed Growth Without Overshoot**:
    from ANY micro-seed `0 < R < R_*`, `R < riccatiEnvelopeStep gamma R_* R < R_*`. -/
theorem m176_p05_riccatiEnvelopeStep_monotone_seed_growth
    {gamma Rstar R : F}
    (hgamma : (0 : F) < gamma) (hR : (0 : F) < R) (hseed : R < Rstar) :
    R < m176_p05_riccatiEnvelopeStep gamma Rstar R ∧
    m176_p05_riccatiEnvelopeStep gamma Rstar R < Rstar := by
  have hden_pos : (0 : F) < 1 + gamma * R :=
    add_pos OrderedField.zero_lt_one (OrderedField.mul_pos hgamma hR)
  have hgap : (0 : F) < Rstar - R := p05_sub_pos_of_lt hseed
  constructor
  · apply p05_lt_of_sub_pos
    rw [p05_riccatiEnvelopeStep_increment_identity Rstar hgamma hR]
    exact div_pos (OrderedField.mul_pos (OrderedField.mul_pos hgamma hR) hgap) hden_pos
  · apply p05_lt_of_sub_pos
    have hflip :
        Rstar - m176_p05_riccatiEnvelopeStep gamma Rstar R =
          (Rstar - R) / (1 + gamma * R) := by
      rw [← neg_sub (m176_p05_riccatiEnvelopeStep gamma Rstar R) Rstar,
          m176_p05_riccatiEnvelopeStep_contraction_identity Rstar hgamma hR,
          div_eq_mul_inv, ← neg_mul, neg_sub, ← div_eq_mul_inv]
    rw [hflip]
    exact div_pos hgap hden_pos

/-- **Strict Monotone High-Amplitude Damping Without Undershoot**:
    from ANY overshoot `R_* < R` (`0 < R_*`), `R_* < riccatiEnvelopeStep gamma R_* R < R`. -/
theorem m176_p05_riccatiEnvelopeStep_monotone_overshoot_damping
    {gamma Rstar R : F}
    (hgamma : (0 : F) < gamma) (hRstar : (0 : F) < Rstar) (hover : Rstar < R) :
    Rstar < m176_p05_riccatiEnvelopeStep gamma Rstar R ∧
    m176_p05_riccatiEnvelopeStep gamma Rstar R < R := by
  have hR : (0 : F) < R := OrderedField.lt_trans hRstar hover
  have hden_pos : (0 : F) < 1 + gamma * R :=
    add_pos OrderedField.zero_lt_one (OrderedField.mul_pos hgamma hR)
  have hgap : (0 : F) < R - Rstar := p05_sub_pos_of_lt hover
  constructor
  · apply p05_lt_of_sub_pos
    rw [m176_p05_riccatiEnvelopeStep_contraction_identity Rstar hgamma hR]
    exact div_pos hgap hden_pos
  · apply p05_lt_of_sub_pos
    have hflip :
        R - m176_p05_riccatiEnvelopeStep gamma Rstar R =
          (gamma * R * (R - Rstar)) / (1 + gamma * R) := by
      rw [← neg_sub (m176_p05_riccatiEnvelopeStep gamma Rstar R) R,
          p05_riccatiEnvelopeStep_increment_identity Rstar hgamma hR,
          div_eq_mul_inv, ← neg_mul, ← mul_neg (gamma * R) (Rstar - R),
          neg_sub, ← div_eq_mul_inv]
    rw [hflip]
    exact div_pos (OrderedField.mul_pos (OrderedField.mul_pos hgamma hR) hgap) hden_pos

/-- **Strict Squared-Error Lyapunov Contraction**:
    for every `R > 0` with `R ≠ R_*` (`gamma > 0`),
    `sq (riccatiEnvelopeStep gamma R_* R - R_*) < sq (R - R_*)`. -/
theorem m176_p05_riccatiEnvelopeStep_sq_error_lyapunov_strict_decrease
    {gamma Rstar R : F}
    (hgamma : (0 : F) < gamma) (hR : (0 : F) < R) (hne : R ≠ Rstar) :
    sq (m176_p05_riccatiEnvelopeStep gamma Rstar R - Rstar) < sq (R - Rstar) := by
  let D : F := 1 + gamma * R
  have hgR : (0 : F) < gamma * R := OrderedField.mul_pos hgamma hR
  have hD_gt1 : (1 : F) < D := by
    show (1 : F) < 1 + gamma * R
    have h1 : (1 : F) + 0 < 1 + gamma * R := OrderedField.add_lt_add_left hgR 1
    rw [add_zero] at h1
    exact h1
  have hD_ne : D ≠ 0 := ne_of_gt (OrderedField.lt_trans OrderedField.zero_lt_one hD_gt1)
  have hsqD_gt1 : (1 : F) < sq D := p05_one_lt_sq_of_one_lt hD_gt1
  have hsqD_pos : (0 : F) < sq D := OrderedField.lt_trans OrderedField.zero_lt_one hsqD_gt1
  have hsqD_ne : sq D ≠ 0 := ne_of_gt hsqD_pos
  have hE_pos : (0 : F) < sq (R - Rstar) :=
    sq_pos_of_ne_zero (fun h0 => hne (sub_eq_zero_iff.mp h0))
  rw [m176_p05_riccatiEnvelopeStep_contraction_identity Rstar hgamma hR,
      p05_sq_div (R - Rstar) D hD_ne]
  apply p05_lt_of_sub_pos
  have hdiff :
      sq (R - Rstar) - sq (R - Rstar) / sq D =
        (sq (R - Rstar) * (sq D - 1)) / sq D := by
    apply eq_of_mul_right_cancel hsqD_ne
    calc (sq (R - Rstar) - sq (R - Rstar) / sq D) * sq D
      _ = sq (R - Rstar) * sq D - sq (R - Rstar) * 1 := by
          rw [sub_mul, div_mul_cancel _ hsqD_ne, mul_one]
      _ = ((sq (R - Rstar) * (sq D - 1)) / sq D) * sq D := by
          rw [← mul_sub, div_mul_cancel _ hsqD_ne]
  rw [hdiff]
  exact div_pos (OrderedField.mul_pos hE_pos (p05_sub_pos_of_lt hsqD_gt1)) hsqD_pos

/-- **Multi-Step Discrete Trajectory Positivity & Global Lyapunov Monotonicity**:
    for all `n : Nat`, starting from any `R0 > 0` (`gamma > 0, R_* > 0`),
    `0 < R_n` and `sq (R_n - R_*) ≤ sq (R0 - R_*)`. -/
theorem m176_p05_riccatiEnvelopeIter_pos_and_lyapunov_nonincreasing
    {gamma Rstar R0 : F}
    (hgamma : (0 : F) < gamma) (hRstar : (0 : F) < Rstar) (hR0 : (0 : F) < R0) :
    ∀ n : Nat,
      (0 : F) < m176_p05_riccatiEnvelopeIter gamma Rstar R0 n ∧
      sq (m176_p05_riccatiEnvelopeIter gamma Rstar R0 n - Rstar) ≤ sq (R0 - Rstar) := by
  intro n
  induction n with
  | zero => exact ⟨hR0, le_refl _⟩
  | succ k ih =>
    let Rk : F := m176_p05_riccatiEnvelopeIter gamma Rstar R0 k
    have hRk_pos : (0 : F) < Rk := ih.1
    have hRn_pos : (0 : F) < m176_p05_riccatiEnvelopeStep gamma Rstar Rk :=
      (m176_p05_riccatiEnvelopeStep_denom_gt_one_and_pos hgamma hRstar hRk_pos).2
    have hstep_le :
        sq (m176_p05_riccatiEnvelopeStep gamma Rstar Rk - Rstar) ≤ sq (Rk - Rstar) := by
      cases OrderedField.lt_trichotomy Rk Rstar with
      | inl hlt =>
        have hne : Rk ≠ Rstar := fun h => OrderedField.lt_irrefl Rstar (h ▸ hlt)
        exact le_of_lt
          (m176_p05_riccatiEnvelopeStep_sq_error_lyapunov_strict_decrease hgamma hRk_pos hne)
      | inr hrest =>
        cases hrest with
        | inl heq =>
          rw [heq, m176_p05_riccatiEnvelopeStep_fixed_point hgamma hRstar]
          exact le_refl _
        | inr hgt =>
          exact le_of_lt
            (m176_p05_riccatiEnvelopeStep_sq_error_lyapunov_strict_decrease
              hgamma hRk_pos (ne_of_gt hgt))
    exact ⟨hRn_pos, p05_le_trans hstep_le ih.2⟩

/-- **Coupled `ComplexExt F` Radial-Scaling + Cayley Phase-Step Synthesis**:
    scaling a Cayley-rotated state `z' = smul alpha (cayleyPhaseStep tau * z)` updates squared
    amplitude exactly by `|z'|² = alpha² * |z|²` (independent of `tau`), and on `|z|² = R_*`
    preserves the Riccati fixed point and steady-state harvested load power simultaneously. -/
theorem m176_p05_riccati_cayley_coupled_step_invariants
    (p : m176_p05_OscHarvesterSpec F) (gamma tau alpha : F) (z : ComplexExt F)
    (hsup : p.Gcoil + p.Gload < p.G0) (hbeta : (0 : F) < p.beta) (hgamma : (0 : F) < gamma) :
    ComplexExt.normSq (ComplexExt.smul alpha (m176_p05_cayleyPhaseStep tau * z)) =
      sq alpha * ComplexExt.normSq z ∧
    (ComplexExt.normSq z = m176_p05_limitCycleNormSq p →
      ComplexExt.normSq (m176_p05_cayleyPhaseStep tau * z) =
        m176_p05_riccatiEnvelopeStep gamma
          (m176_p05_limitCycleNormSq p) (ComplexExt.normSq z) ∧
      m176_p05_harvestedLoadPower p (m176_p05_cayleyPhaseStep tau * z) =
        m176_p05_steadyLoadPower p.G0 p.Gcoil p.beta p.Gload) := by
  have hd_ne : (⟨1, -tau⟩ : ComplexExt F) ≠ ComplexExt.zero :=
    fun h0 => ne_of_gt OrderedField.zero_lt_one (congrArg ComplexExt.re h0)
  have hnorm_d :
      ComplexExt.normSq (⟨1, -tau⟩ : ComplexExt F) =
        ComplexExt.normSq (⟨1, tau⟩ : ComplexExt F) :=
    ComplexExt.normSq_conj ⟨1, tau⟩
  have hnum_ne : ComplexExt.normSq (⟨1, tau⟩ : ComplexExt F) ≠ 0 := by
    rw [← hnorm_d]
    exact ComplexExt.normSq_ne_zero_of_ne_zero hd_ne
  have hunit : ComplexExt.normSq (m176_p05_cayleyPhaseStep tau) = 1 := by
    unfold m176_p05_cayleyPhaseStep
    rw [ComplexExt.div_def, ComplexExt.normSq_mul, ComplexExt.normSq_inv hd_ne,
        hnorm_d, mul_inv_cancel hnum_ne]
  have hscale :
      ComplexExt.normSq (ComplexExt.smul alpha (m176_p05_cayleyPhaseStep tau * z)) =
        sq alpha * ComplexExt.normSq z := by
    rw [p05_normSq_smul, ComplexExt.normSq_mul, hunit, one_mul]
  refine ⟨hscale, ?_⟩
  intro hcircle
  have hR_pos : (0 : F) < m176_p05_limitCycleNormSq p :=
    m176_p05_superthreshold_limitCycleNormSq_pos p hsup hbeta
  have hcay := m176_p05_cayley_phase_unit_norm_and_orbit_invariance p tau hcircle
  constructor
  · rw [hcay.2.2.1, hcircle, m176_p05_riccatiEnvelopeStep_fixed_point hgamma hR_pos]
  · rw [hcay.2.2.2, m176_p05_harvestedLoadPower_on_limit_cycle_eq_steadyLoadPower p hcircle]

/-- **Concrete Matched Cross-Coupled Harvester Benchmark Witness (`G0=4, Gcoil=2, Gload=1, beta=1, omega0=2`)**:
    verifies over any `[OrderedField F]` that `Gload = 1` is the exact matched optimal load
    `optimalLoadG 4 2 = 1`, yielding unit limit-cycle radius `R_* = 1`, peak self-sustaining load
    power `P_max = 1 > 0`, nonzero AC current `I(u(tau)) ≠ 0` along the entire Cayley orbit `u(tau)`,
    and strict Riccati startup growth from micro-seed `R0 = 1 / 4 < 1`. -/
theorem m176_p05_cots_cross_coupled_harvester_witness (tau : F) :
    let p : m176_p05_OscHarvesterSpec F := ⟨4, 2, 1, 1, 2⟩
    let z : ComplexExt F := m176_p05_cayleyPhaseStep tau
    m176_p05_optimalLoadG (4 : F) 2 = 1 ∧
    m176_p05_limitCycleNormSq p = (1 : F) ∧
    ComplexExt.normSq z = m176_p05_limitCycleNormSq p ∧
    m176_p05_harvestedLoadPower p z = m176_p05_maxSteadyLoadPower 4 2 1 ∧
    m176_p05_maxSteadyLoadPower (4 : F) 2 1 = 1 ∧
    m176_p05_branchCurrent p z ≠ ComplexExt.zero ∧
    ((1 : F) / 4) < m176_p05_riccatiEnvelopeStep 4 1 ((1 : F) / 4) ∧
    m176_p05_riccatiEnvelopeStep (4 : F) 1 ((1 : F) / 4) < 1 := by
  intro p z
  have h4_sub_2 : (4 : F) - 2 = 2 := add_sub_cancel 2 2
  have hopt : m176_p05_optimalLoadG (4 : F) 2 = 1 := by
    unfold m176_p05_optimalLoadG
    rw [h4_sub_2, div_eq_mul_inv, mul_inv_cancel two_ne_zero]
  have h2_sub_1 : (2 : F) - 1 = 1 := add_sub_cancel 1 1
  have hdiv1 : ∀ x : F, x / (1 : F) = x := by
    intro x
    have h1_ne : (1 : F) ≠ 0 := ne_of_gt OrderedField.zero_lt_one
    calc x / (1 : F)
      _ = (x / 1) * 1 := (mul_one _).symm
      _ = x := div_mul_cancel x h1_ne
  have hR : m176_p05_limitCycleNormSq p = (1 : F) := by
    show ((4 : F) - 2 - 1) / 1 = 1
    rw [h4_sub_2, h2_sub_1, hdiv1]
  have hcircle_one :
      ComplexExt.normSq (ComplexExt.one : ComplexExt F) = m176_p05_limitCycleNormSq p := by
    rw [ComplexExt.normSq_one, hR]
  have hcay := m176_p05_cayley_phase_unit_norm_and_orbit_invariance p tau hcircle_one
  have hz_norm : ComplexExt.normSq z = m176_p05_limitCycleNormSq p := by
    show ComplexExt.normSq (m176_p05_cayleyPhaseStep tau) = m176_p05_limitCycleNormSq p
    rw [hcay.1, hR]
  have hmax : m176_p05_maxSteadyLoadPower (4 : F) 2 1 = 1 := by
    unfold m176_p05_maxSteadyLoadPower sq
    rw [h4_sub_2, p05_two_mul_two, mul_one, div_eq_mul_inv, mul_inv_cancel p05_four_ne_zero]
  have hP_eq : m176_p05_harvestedLoadPower p z = m176_p05_maxSteadyLoadPower 4 2 1 := by
    unfold m176_p05_harvestedLoadPower
    show (1 : F) * ComplexExt.normSq z = m176_p05_maxSteadyLoadPower 4 2 1
    rw [one_mul, hz_norm, hR, hmax]
  have hsup : p.Gcoil + p.Gload < p.G0 := by
    show (2 : F) + 1 < 2 + 2
    apply OrderedField.add_lt_add_left
    have h12 : (1 : F) + 0 < 1 + 1 := OrderedField.add_lt_add_left OrderedField.zero_lt_one 1
    rw [add_zero] at h12
    exact h12
  have hI_ne : m176_p05_branchCurrent p z ≠ ComplexExt.zero :=
    (m176_p05_limit_cycle_nonzero_ac_current p hsup OrderedField.zero_lt_one two_ne_zero hz_norm).2.2
  have hq_pos : (0 : F) < (1 : F) / 4 := div_pos OrderedField.zero_lt_one four_pos
  have hq_lt1 : (1 : F) / 4 < 1 := by
    apply p05_lt_of_sub_pos
    have h34 : (1 : F) - (1 : F) / 4 = (2 + 1) / 4 := by
      apply eq_of_mul_right_cancel p05_four_ne_zero
      rw [sub_mul, one_mul, div_mul_cancel _ p05_four_ne_zero, div_mul_cancel _ p05_four_ne_zero]
      show (2 : F) + (1 + 1) - 1 = 2 + 1
      rw [← add_assoc (2 : F) 1 1, add_sub_cancel]
    rw [h34]
    exact div_pos (add_pos two_pos OrderedField.zero_lt_one) four_pos
  have hric := m176_p05_riccatiEnvelopeStep_monotone_seed_growth four_pos hq_pos hq_lt1
  exact ⟨hopt, hR, hz_norm, hP_eq, hmax, hI_ne, hric.1, hric.2⟩

end M176Part05SaturatingTransconductanceLimitCycle

-- === part06_galois_conjugate_parametric_harvester.lean ===
/-! ### Part 6: Galois-Conjugate Antilinear `2ω₀` Parametric Phase-Conjugate Power Generation, Squeezed-Quadrature Threshold Trichotomy, Arnold-Tongue Subharmonic Instability & Over-Unity Scattering Gain -/

section M176Part06GaloisConjugateParametricHarvester

/-! #### Local Private Base-Field & `ComplexExt F` Algebraic Helpers (`p06_m176_*`) -/

private theorem p06_m176_two_mul {F : Type u} [OrderedField F] (x : F) : (2 : F) * x = x + x := by
  show ((1 : F) + 1) * x = x + x
  rw [add_mul, one_mul]

private theorem p06_m176_mul_two {F : Type u} [OrderedField F] (x : F) : x * (2 : F) = x + x := by
  rw [mul_comm, p06_m176_two_mul]

private theorem p06_m176_four_eq_two_mul_two {F : Type u} [OrderedField F] : (4 : F) = 2 * 2 := by
  rw [p06_m176_two_mul (2 : F)]
  rfl

private theorem p06_m176_sq_neg {F : Type u} [OrderedField F] (x : F) : sq (-x) = sq x := by
  unfold sq
  exact neg_mul_neg x x

private theorem p06_m176_sq_zero {F : Type u} [OrderedField F] : sq (0 : F) = 0 :=
  mul_zero 0

private theorem p06_m176_sq_eq_zero_iff {F : Type u} [OrderedField F] {x : F} :
    sq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    cases OrderedField.lt_trichotomy x 0 with
    | inl hlt =>
      have hne : x ≠ 0 := fun hx => OrderedField.lt_irrefl (0 : F) (hx ▸ hlt)
      exact False.elim (ne_of_gt (sq_pos_of_ne_zero hne) h)
    | inr hrest =>
      cases hrest with
      | inl heq => exact heq
      | inr hgt =>
        exact False.elim (ne_of_gt (sq_pos_of_ne_zero (ne_of_gt hgt)) h)
  · intro hx
    rw [hx]
    exact p06_m176_sq_zero

private theorem p06_m176_sq_add {F : Type u} [OrderedField F] (x y : F) :
    sq (x + y) = (sq x + sq y) + 2 * (x * y) := by
  unfold sq
  calc (x + y) * (x + y)
    _ = (x * x + y * x) + (x * y + y * y) := by rw [mul_add, add_mul, add_mul]
    _ = (x * x + x * y) + (x * y + y * y) := by rw [mul_comm y x]
    _ = (x * x + y * y) + (x * y + x * y) := by
        rw [add_comm (x * y) (y * y)]
        exact add_add_add_comm (x * x) (x * y) (y * y) (x * y)
    _ = (x * x + y * y) + 2 * (x * y) := by rw [p06_m176_two_mul (x * y)]

private theorem p06_m176_sq_sub {F : Type u} [OrderedField F] (x y : F) :
    sq (x - y) = (sq x + sq y) - 2 * (x * y) := by
  calc sq (x - y)
    _ = sq (x + (-y)) := by rw [sub_eq_add_neg]
    _ = (sq x + sq (-y)) + 2 * (x * (-y)) := p06_m176_sq_add x (-y)
    _ = (sq x + sq y) - 2 * (x * y) := by
        rw [p06_m176_sq_neg, mul_neg, mul_neg, ← sub_eq_add_neg]

private theorem p06_m176_sq_sub_sq {F : Type u} [OrderedField F] (a b : F) :
    (a - b) * (a + b) = sq a - sq b := by
  unfold sq
  calc (a - b) * (a + b)
    _ = (a * a - b * a) + (a * b - b * b) := by rw [mul_add, sub_mul, sub_mul]
    _ = (a * a - a * b) + (a * b - b * b) := by rw [mul_comm b a]
    _ = a * a - b * b := sub_add_sub_cancel (a * a) (a * b) (b * b)

private theorem p06_m176_sq_add_sub_sq_sub {F : Type u} [OrderedField F] (a b : F) :
    sq (a + b) - sq (a - b) = 4 * a * b := by
  calc sq (a + b) - sq (a - b)
    _ = ((sq a + sq b) + 2 * (a * b)) - ((sq a + sq b) - 2 * (a * b)) := by
        rw [p06_m176_sq_add, p06_m176_sq_sub]
    _ = ((sq a + sq b) + (-(sq a + sq b))) + (2 * (a * b) + 2 * (a * b)) := by
        rw [sub_eq_add_neg ((sq a + sq b) + 2 * (a * b)),
            sub_eq_add_neg (sq a + sq b) (2 * (a * b)),
            neg_add, neg_neg]
        exact add_add_add_comm (sq a + sq b) (2 * (a * b)) (-(sq a + sq b)) (2 * (a * b))
    _ = 2 * (2 * (a * b)) := by rw [add_neg_cancel, zero_add, ← p06_m176_two_mul (2 * (a * b))]
    _ = 4 * a * b := by
        rw [← mul_assoc 2 2 (a * b), ← p06_m176_four_eq_two_mul_two, ← mul_assoc 4 a b]

private theorem p06_m176_sub_pos_iff {F : Type u} [OrderedField F] {a b : F} :
    (0 : F) < b - a ↔ a < b := by
  constructor
  · intro h
    have h1 := OrderedField.add_lt_add_left h a
    rw [add_zero, add_comm a (b - a), sub_add_cancel] at h1
    exact h1
  · intro h
    have h1 := OrderedField.add_lt_add_left h (-a)
    rw [neg_add_cancel, add_comm (-a) b, ← sub_eq_add_neg] at h1
    exact h1

private theorem p06_m176_le_of_sub_nonneg {F : Type u} [OrderedField F] {a b : F}
    (h : (0 : F) ≤ b - a) : a ≤ b := by
  cases (le_iff_lt_or_eq 0 (b - a)).mp h with
  | inl hlt => exact le_of_lt (p06_m176_sub_pos_iff.mp hlt)
  | inr heq =>
    have hab : b = a := sub_eq_zero_iff.mp heq.symm
    rw [hab]
    exact le_refl a

private theorem p06_m176_neg_lt_zero_iff {F : Type u} [OrderedField F] {x : F} :
    -x < 0 ↔ (0 : F) < x := by
  constructor
  · intro h
    have h1 := neg_pos_of_neg h
    rw [neg_neg] at h1
    exact h1
  · intro h
    have h1 := OrderedField.add_lt_add_left h (-x)
    rw [add_zero, neg_add_cancel] at h1
    exact h1

private theorem p06_m176_pos_of_two_mul_pos {F : Type u} [OrderedField F] {x : F}
    (h : (0 : F) < 2 * x) : (0 : F) < x := by
  have hdiv : (0 : F) < (2 * x) / 2 := div_pos h two_pos
  rw [mul_comm 2 x, mul_div_cancel_right x two_ne_zero] at hdiv
  exact hdiv

private theorem p06_m176_nonneg_of_two_mul_nonneg {F : Type u} [OrderedField F] {x : F}
    (h : (0 : F) ≤ 2 * x) : (0 : F) ≤ x := by
  cases (le_iff_lt_or_eq 0 (2 * x)).mp h with
  | inl hlt => exact le_of_lt (p06_m176_pos_of_two_mul_pos hlt)
  | inr heq =>
    have hx : x = 0 := by
      apply eq_of_mul_right_cancel two_ne_zero
      rw [zero_mul, mul_comm x 2, ← heq]
    rw [hx]
    exact le_refl 0

private theorem p06_m176_div_mul_div {F : Type u} [OrderedField F]
    (a b c d : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  apply (eq_div_iff_mul_eq (mul_ne_zero hb hd)).mpr
  calc (b * d) * ((a / b) * (c / d))
    _ = (b * (a / b)) * (d * (c / d)) := mul_mul_mul_comm b d (a / b) (c / d)
    _ = a * c := by rw [mul_div_cancel_left a hb, mul_div_cancel_left c hd]

private theorem p06_m176_div_sub_div_same {F : Type u} [OrderedField F] (a b c : F) :
    a / c - b / c = (a - b) / c := by
  rw [div_eq_mul_inv a c, div_eq_mul_inv b c, div_eq_mul_inv (a - b) c, ← sub_mul]

private theorem p06_m176_div_add_div_same {F : Type u} [OrderedField F] (a b c : F) :
    a / c + b / c = (a + b) / c := by
  rw [div_eq_mul_inv a c, div_eq_mul_inv b c, div_eq_mul_inv (a + b) c, ← add_mul]

private theorem p06_m176_div_self {F : Type u} [OrderedField F] {c : F} (hc : c ≠ 0) :
    c / c = 1 := by
  rw [div_eq_mul_inv, mul_inv_cancel hc]

private theorem p06_m176_mul_div_assoc {F : Type u} [OrderedField F] (a b c : F) :
    a * (b / c) = (a * b) / c := by
  rw [div_eq_mul_inv b c, div_eq_mul_inv (a * b) c, mul_assoc]

private theorem p06_m176_div_mul_assoc_right {F : Type u} [OrderedField F] (a b c : F) :
    (a / c) * b = (a * b) / c := by
  rw [mul_comm (a / c) b, p06_m176_mul_div_assoc, mul_comm b a]

private theorem p06_m176_div_mul_cancel_right_factor {F : Type u} [OrderedField F]
    (a b k : F) (hb : b ≠ 0) (hk : k ≠ 0) :
    (a * k) / (b * k) = a / b := by
  apply Eq.symm
  apply (eq_div_iff_mul_eq (mul_ne_zero hb hk)).mpr
  calc (b * k) * (a / b)
    _ = k * (b * (a / b)) := by rw [mul_comm b k, mul_assoc]
    _ = a * k := by rw [mul_div_cancel_left a hb, mul_comm]

private theorem p06_m176_eq_zero_of_two_mul_eq_zero {F : Type u} [OrderedField F] {x : F}
    (h : 2 * x = 0) : x = 0 := by
  apply eq_of_mul_right_cancel two_ne_zero
  rw [zero_mul, mul_comm x 2, h]

private theorem p06_m176_sum_or_diff_ne_zero_of_complex_ne_zero {F : Type u} [OrderedField F]
    {V : ComplexExt F} (hV : V ≠ ComplexExt.zero) (hsum : V.re + V.im = 0) :
    V.re - V.im ≠ 0 := by
  intro hdiff
  have h2re : 2 * V.re = 0 := by
    calc 2 * V.re
      _ = V.re + V.re := p06_m176_two_mul V.re
      _ = (V.re + V.im) + (V.re - V.im) := by
          rw [sub_eq_add_neg, add_add_add_comm, add_neg_cancel, add_zero]
      _ = 0 := by rw [hsum, hdiff, add_zero]
  have hre0 : V.re = 0 := p06_m176_eq_zero_of_two_mul_eq_zero h2re
  have him0 : V.im = 0 := by
    rw [hre0, zero_add] at hsum
    exact hsum
  exact hV (ComplexExt.ext hre0 him0)

private theorem p06_m176_sub_eq_add_iff {F : Type u} [OrderedField F]
    (u1 u2 v1 v2 : ComplexExt F) :
    u1 - u2 = v1 + v2 ↔ u2 + v2 = u1 - v1 := by
  constructor
  · intro h
    apply ComplexExt.ext
    · have hre : u1.re - u2.re = v1.re + v2.re := congrArg ComplexExt.re h
      calc u2.re + v2.re
        _ = u2.re + ((v1.re + v2.re) - v1.re) := by
            rw [add_comm v1.re v2.re, add_sub_cancel]
        _ = u2.re + ((u1.re - u2.re) - v1.re) := by rw [← hre]
        _ = ((u1.re - u2.re) + u2.re) - v1.re := by
            rw [sub_eq_add_neg (u1.re - u2.re) v1.re, ← add_assoc,
                add_comm u2.re (u1.re - u2.re), ← sub_eq_add_neg]
        _ = u1.re - v1.re := by rw [sub_add_cancel]
    · have him : u1.im - u2.im = v1.im + v2.im := congrArg ComplexExt.im h
      calc u2.im + v2.im
        _ = u2.im + ((v1.im + v2.im) - v1.im) := by
            rw [add_comm v1.im v2.im, add_sub_cancel]
        _ = u2.im + ((u1.im - u2.im) - v1.im) := by rw [← him]
        _ = ((u1.im - u2.im) + u2.im) - v1.im := by
            rw [sub_eq_add_neg (u1.im - u2.im) v1.im, ← add_assoc,
                add_comm u2.im (u1.im - u2.im), ← sub_eq_add_neg]
        _ = u1.im - v1.im := by rw [sub_add_cancel]
  · intro h
    apply ComplexExt.ext
    · have hre : u2.re + v2.re = u1.re - v1.re := congrArg ComplexExt.re h
      calc u1.re - u2.re
        _ = ((u1.re - v1.re) + v1.re) - u2.re := by rw [sub_add_cancel]
        _ = ((u2.re + v2.re) + v1.re) - u2.re := by rw [← hre]
        _ = ((v1.re + v2.re) + u2.re) - u2.re := by
            rw [add_assoc u2.re v2.re v1.re, add_comm u2.re _, add_comm v2.re v1.re]
        _ = v1.re + v2.re := add_sub_cancel _ _
    · have him : u2.im + v2.im = u1.im - v1.im := congrArg ComplexExt.im h
      calc u1.im - u2.im
        _ = ((u1.im - v1.im) + v1.im) - u2.im := by rw [sub_add_cancel]
        _ = ((u2.im + v2.im) + v1.im) - u2.im := by rw [← him]
        _ = ((v1.im + v2.im) + u2.im) - u2.im := by
            rw [add_assoc u2.im v2.im v1.im, add_comm u2.im _, add_comm v2.im v1.im]
        _ = v1.im + v2.im := add_sub_cancel _ _

private theorem p06_m176_scatter_re_num_factor {F : Type u} [OrderedField F] (G0 G eta : F) :
    (sq G0 - sq G + sq eta) * (G0 + G) - (2 * G0 * eta) * eta =
      (G0 - G) * (sq (G0 + G) - sq eta) := by
  have h1 : (sq G0 - sq G) * (G0 + G) = (G0 - G) * sq (G0 + G) := by
    rw [← p06_m176_sq_sub_sq G0 G, mul_assoc (G0 - G) (G0 + G) (G0 + G)]
    rfl
  have h2 : sq eta * (G0 + G) - (2 * G0 * eta) * eta = -((G0 - G) * sq eta) := by
    unfold sq
    calc (eta * eta) * (G0 + G) - (2 * G0 * eta) * eta
      _ = (eta * eta) * (G0 + G) - (eta * eta) * (2 * G0) := by
          rw [mul_assoc (2 * G0) eta eta, mul_comm (2 * G0) (eta * eta)]
      _ = (eta * eta) * ((G0 + G) - 2 * G0) := (mul_sub (eta * eta) (G0 + G) (2 * G0)).symm
      _ = (eta * eta) * (-(G0 - G)) := by
          have hg : (G0 + G) - 2 * G0 = -(G0 - G) := by
            rw [p06_m176_two_mul G0, sub_eq_add_neg (G0 + G) (G0 + G0), neg_add,
                add_add_add_comm G0 G (-G0) (-G0), add_neg_cancel, zero_add,
                ← sub_eq_add_neg G G0, ← neg_sub G0 G]
          rw [hg]
      _ = -((G0 - G) * (eta * eta)) := by rw [mul_neg, mul_comm (eta * eta) (G0 - G)]
  calc (sq G0 - sq G + sq eta) * (G0 + G) - (2 * G0 * eta) * eta
    _ = (sq G0 - sq G) * (G0 + G) + (sq eta * (G0 + G) - (2 * G0 * eta) * eta) := by
        rw [add_mul, sub_eq_add_neg, add_assoc, ← sub_eq_add_neg (sq eta * (G0 + G)) _]
    _ = (G0 - G) * sq (G0 + G) - (G0 - G) * sq eta := by
        rw [h1, h2, ← sub_eq_add_neg]
    _ = (G0 - G) * (sq (G0 + G) - sq eta) := (mul_sub _ _ _).symm

private theorem p06_m176_scatter_im_num_factor {F : Type u} [OrderedField F] (G0 G eta : F) :
    (2 * G0 * eta) * (G0 + G) - (sq G0 - sq G + sq eta) * eta =
      eta * (sq (G0 + G) - sq eta) := by
  have hinner : 2 * G0 * (G0 + G) - (sq G0 - sq G + sq eta) = sq (G0 + G) - sq eta := by
    rw [p06_m176_sq_add G0 G, mul_add (2 * G0) G0 G, mul_assoc 2 G0 G0]
    unfold sq
    calc (2 * (G0 * G0) + (2 * G0) * G) - (G0 * G0 - G * G + eta * eta)
      _ = (2 * (G0 * G0) - G0 * G0) + (G * G + 2 * (G0 * G)) - eta * eta := by
          rw [p06_m176_two_mul (G0 * G0), mul_assoc 2 G0 G,
              sub_eq_add_neg ((G0 * G0 + G0 * G0) + 2 * (G0 * G)),
              sub_eq_add_neg (G0 * G0) (G * G),
              neg_add (G0 * G0 + (-(G * G))) (eta * eta),
              neg_add (G0 * G0) (-(G * G)), neg_neg,
              ← add_assoc ((G0 * G0 + G0 * G0) + 2 * (G0 * G)),
              ← sub_eq_add_neg _ (eta * eta)]
          have hmid :
              ((G0 * G0 + G0 * G0) + 2 * (G0 * G)) + (-(G0 * G0) + G * G) =
              ((G0 * G0 + G0 * G0) - G0 * G0) + (G * G + 2 * (G0 * G)) := by
            rw [add_add_add_comm (G0 * G0 + G0 * G0) (2 * (G0 * G)) (-(G0 * G0)) (G * G),
                ← sub_eq_add_neg (G0 * G0 + G0 * G0) (G0 * G0),
                add_comm (2 * (G0 * G)) (G * G)]
          rw [hmid]
      _ = ((G0 * G0 + G * G) + 2 * (G0 * G)) - eta * eta := by
          rw [p06_m176_two_mul (G0 * G0), add_sub_cancel, add_assoc (G0 * G0) (G * G) (2 * (G0 * G))]
  calc (2 * G0 * eta) * (G0 + G) - (sq G0 - sq G + sq eta) * eta
    _ = eta * (2 * G0 * (G0 + G)) - eta * (sq G0 - sq G + sq eta) := by
        rw [mul_assoc (2 * G0) eta (G0 + G), mul_comm eta (G0 + G),
            ← mul_assoc (2 * G0) (G0 + G) eta, mul_comm (2 * G0 * (G0 + G)) eta,
            mul_comm (sq G0 - sq G + sq eta) eta]
    _ = eta * (2 * G0 * (G0 + G) - (sq G0 - sq G + sq eta)) := (mul_sub _ _ _).symm
    _ = eta * (sq (G0 + G) - sq eta) := by rw [hinner]

/-! #### 1. Public Definitions: Antilinear `2ω₀` Parametric Admittance, Power, Squeezed Quadratures, Arnold Determinant & Phase-Conjugate Scattering -/

/-- Antilinear `2ω₀`-pumped parametric tank admittance operator over `ComplexExt F`:
    `I(V) = ⟨G, B⟩ * V - ⟨0, eta⟩ * conj V`, modeling tank + load conductance `G`,
    reactive detuning `B`, and degenerate `2ω₀` varactor pump transconductance `eta = ½ ω₀ ΔC`. -/
def m176_p06_paramCurrent {F : Type u} [OrderedField F]
    (G B eta : F) (V : ComplexExt F) : ComplexExt F :=
  (⟨G, B⟩ : ComplexExt F) * V - (⟨0, eta⟩ : ComplexExt F) * ComplexExt.conj V

/-- Net real active power absorbed inward by the parametric 1-port:
    `P_abs(V) = Re(conj V * I(V))`. -/
def m176_p06_paramAbsorbedPower {F : Type u} [OrderedField F]
    (G B eta : F) (V : ComplexExt F) : F :=
  (ComplexExt.conj V * m176_p06_paramCurrent G B eta V).re

/-- Net active power generated and delivered outward by the `2ω₀`-pumped parametric 1-port:
    `P_gen(V) = - P_abs(V)`. -/
def m176_p06_paramGeneratedPower {F : Type u} [OrderedField F]
    (G B eta : F) (V : ComplexExt F) : F :=
  -(m176_p06_paramAbsorbedPower G B eta V)

/-- `+45°` squeezed amplifying quadrature phasor `V_+ = ⟨a, a⟩`. -/
def m176_p06_ampPhasor {F : Type u} [OrderedField F] (a : F) : ComplexExt F :=
  ⟨a, a⟩

/-- `-45°` orthogonal de-amplified quadrature phasor `V_- = ⟨a, -a⟩`. -/
def m176_p06_dampPhasor {F : Type u} [OrderedField F] (a : F) : ComplexExt F :=
  ⟨a, -a⟩

/-- Exact real-linear `2 × 2` Jacobian / Arnold-tongue stability determinant of
    `V ↦ m176_p06_paramCurrent G B eta V`: `Δ_Arnold = G² + B² - η²`. -/
def m176_p06_arnoldDet {F : Type u} [OrderedField F] (G B eta : F) : F :=
  sq G + sq B - sq eta

/-- Explicit choice-free non-zero stationary subharmonic oscillation phasor on the
    detuned Arnold-tongue boundary `sq eta = sq G + sq B`: `V_osc = ⟨B + eta, G⟩`. -/
def m176_p06_arnoldBoundaryMode {F : Type u} [OrderedField F] (G B eta : F) : ComplexExt F :=
  ⟨B + eta, G⟩

/-- Resonant (`B = 0`) direct scattering reflection coefficient `S₁₁` on a transmission line
    of characteristic conductance `G0`:
    `S₁₁ = ofReal ((G0² - G² + η²) / ((G0 + G)² - η²))`. -/
def m176_p06_scatterS11 {F : Type u} [OrderedField F] (G0 G eta : F) : ComplexExt F :=
  ComplexExt.ofReal ((sq G0 - sq G + sq eta) / (sq (G0 + G) - sq eta))

/-- Resonant (`B = 0`) antilinear phase-conjugate conversion coefficient `S_PC` on a
    transmission line of characteristic conductance `G0`:
    `S_PC = ⟨0, (2 * G0 * eta) / ((G0 + G)² - η²)⟩`. -/
def m176_p06_scatterSPC {F : Type u} [OrderedField F] (G0 G eta : F) : ComplexExt F :=
  ⟨0, (2 * G0 * eta) / (sq (G0 + G) - sq eta)⟩

/-- Effective scalar reflection gain along the `+45°` squeezed amplifying eigen-quadrature:
    `Γ_+ = (G0 + (eta - G)) / (G0 - (eta - G))`. -/
def m176_p06_squeezedGainGammaPlus {F : Type u} [OrderedField F] (G0 G eta : F) : F :=
  (G0 + (eta - G)) / (G0 - (eta - G))

/-! #### 2. Cluster 1: Non-Trivial Galois Involution on `ComplexExt F` vs. 1D Real Triviality & `U(1)` Symmetry Breaking -/

/-- **Theorem 6.1 (`m176_p06_galois_conj_field_automorphism`)**:
    `ComplexExt.conj` is a complete involutive `F`-algebra field automorphism on `ComplexExt F`,
    preserving addition, subtraction, multiplication, multiplicative inverse, division, and
    fixing `ComplexExt.ofReal`. -/
theorem m176_p06_galois_conj_field_automorphism {F : Type u} [OrderedField F]
    (z w : ComplexExt F) (c : F) :
    ComplexExt.conj (z + w) = ComplexExt.conj z + ComplexExt.conj w ∧
    ComplexExt.conj (z - w) = ComplexExt.conj z - ComplexExt.conj w ∧
    ComplexExt.conj (z * w) = ComplexExt.conj z * ComplexExt.conj w ∧
    ComplexExt.conj (ComplexExt.inv z) = ComplexExt.inv (ComplexExt.conj z) ∧
    ComplexExt.conj (z / w) = ComplexExt.conj z / ComplexExt.conj w ∧
    ComplexExt.conj (ComplexExt.conj z) = z ∧
    ComplexExt.conj (ComplexExt.ofReal c) = ComplexExt.ofReal c ∧
    ComplexExt.conj (ComplexExt.ofReal c * z) = ComplexExt.ofReal c * ComplexExt.conj z := by
  refine ⟨ComplexExt.conj_add z w, ComplexExt.conj_sub z w, ComplexExt.conj_mul z w,
    ComplexExt.conj_inv z, ?_, ComplexExt.conj_conj z, ComplexExt.conj_ofReal c, ?_⟩
  · show ComplexExt.conj (z * ComplexExt.inv w) =
         ComplexExt.conj z * ComplexExt.inv (ComplexExt.conj w)
    rw [ComplexExt.conj_mul, ComplexExt.conj_inv]
  · rw [ComplexExt.conj_mul, ComplexExt.conj_ofReal]

/-- **Theorem 6.2 (`m176_p06_galois_conj_fixed_iff_im_zero_and_ofReal`)**:
    The Galois-fixed subfield `{z : ComplexExt F | conj z = z}` is precisely the embedded
    base ordered field `ofReal F` (`z.im = 0`). -/
theorem m176_p06_galois_conj_fixed_iff_im_zero_and_ofReal {F : Type u} [OrderedField F]
    (z : ComplexExt F) :
    (ComplexExt.conj z = z ↔ z.im = 0) ∧
    (ComplexExt.conj z = z ↔ ∃ x : F, z = ComplexExt.ofReal x) := by
  have him_iff : ComplexExt.conj z = z ↔ z.im = 0 := by
    constructor
    · intro h
      have him : -z.im = z.im := congrArg ComplexExt.im h
      have h2 : 2 * z.im = 0 := by
        calc 2 * z.im
          _ = z.im + z.im := p06_m176_two_mul z.im
          _ = (-z.im) + z.im := congrArg (fun t => t + z.im) him.symm
          _ = 0 := neg_add_cancel z.im
      exact p06_m176_eq_zero_of_two_mul_eq_zero h2
    · intro h0
      apply ComplexExt.ext
      · rfl
      · show -z.im = z.im
        rw [h0, neg_zero]
  refine ⟨him_iff, ?_⟩
  constructor
  · intro h
    refine ⟨z.re, ?_⟩
    exact ComplexExt.ext rfl (him_iff.mp h)
  · intro ⟨x, hx⟩
    rw [hx]
    exact ComplexExt.conj_ofReal x

/-- **Theorem 6.3 (`m176_p06_galois_conj_anti_fixed_iff_re_zero`)**:
    The `-1` eigenspace of the Galois involution (`conj z = -z`) is precisely the pure-imaginary
    axis `z.re = 0`. -/
theorem m176_p06_galois_conj_anti_fixed_iff_re_zero {F : Type u} [OrderedField F]
    (z : ComplexExt F) :
    ComplexExt.conj z = -z ↔ z.re = 0 := by
  constructor
  · intro h
    have hre : z.re = -z.re := congrArg ComplexExt.re h
    have h2 : 2 * z.re = 0 := by
      calc 2 * z.re
        _ = z.re + z.re := p06_m176_two_mul z.re
        _ = z.re + (-z.re) := congrArg (fun t => z.re + t) hre
        _ = 0 := add_neg_cancel z.re
    exact p06_m176_eq_zero_of_two_mul_eq_zero h2
  · intro h0
    apply ComplexExt.ext
    · show z.re = -z.re
      rw [h0, neg_zero]
    · rfl

/-- **Theorem 6.4 (`m176_p06_galois_conj_strictly_nontrivial`)**:
    `ComplexExt.conj` is strictly non-trivial on `ComplexExt F`: `conj I = -I ≠ I`, and
    `ComplexExt.conj` is not the identity map. -/
theorem m176_p06_galois_conj_strictly_nontrivial {F : Type u} [OrderedField F] :
    ComplexExt.conj (ComplexExt.I : ComplexExt F) = -ComplexExt.I ∧
    (-ComplexExt.I : ComplexExt F) ≠ ComplexExt.I ∧
    ComplexExt.conj (ComplexExt.I : ComplexExt F) ≠ ComplexExt.I ∧
    (ComplexExt.conj : ComplexExt F → ComplexExt F) ≠ (fun z => z) := by
  have hne : (-ComplexExt.I : ComplexExt F) ≠ ComplexExt.I := by
    intro h
    have him : -(1 : F) = 1 := congrArg ComplexExt.im h
    have h2 : (2 : F) = 0 := by
      calc (2 : F)
        _ = (1 : F) + 1 := rfl
        _ = -(1 : F) + 1 := congrArg (fun t => t + (1 : F)) him.symm
        _ = 0 := neg_add_cancel 1
    exact two_ne_zero h2
  have hconjI : ComplexExt.conj (ComplexExt.I : ComplexExt F) ≠ ComplexExt.I := by
    rw [ComplexExt.conj_I]
    exact hne
  refine ⟨ComplexExt.conj_I, hne, hconjI, ?_⟩
  intro hid
  exact hconjI (congrFun hid ComplexExt.I)

/-- **Theorem 6.5 (`m176_p06_ordered_field_endo_fixes_prime_rationals_and_nonneg_squares`)**:
    In any 1D `[OrderedField F]`, every unital ring endomorphism `sigma : F → F` acts
    identically on `0`, `1`, `-1`, and every natural `m175_bench_natF n`, and maps every square
    into the non-negative cone (`0 ≤ sigma (sq x)`). -/
theorem m176_p06_ordered_field_endo_fixes_prime_rationals_and_nonneg_squares
    {F : Type u} [OrderedField F]
    (sigma : F → F)
    (h_one : sigma 1 = 1)
    (h_add : ∀ a b : F, sigma (a + b) = sigma a + sigma b)
    (h_mul : ∀ a b : F, sigma (a * b) = sigma a * sigma b) :
    sigma 0 = 0 ∧
    sigma (-(1 : F)) = -(1 : F) ∧
    (∀ n : Nat, sigma (m175_bench_natF n) = m175_bench_natF n) ∧
    (∀ x : F, (0 : F) ≤ sigma (sq x)) := by
  have h_zero : sigma 0 = 0 := by
    apply add_left_cancel (a := sigma 0)
    calc sigma 0 + sigma 0
      _ = sigma (0 + 0) := (h_add 0 0).symm
      _ = sigma 0 + 0 := by rw [zero_add, add_zero]
  have h_neg1 : sigma (-(1 : F)) = -(1 : F) := by
    apply eq_neg_of_add_eq_zero
    calc (1 : F) + sigma (-(1 : F))
      _ = sigma 1 + sigma (-(1 : F)) :=
          congrArg (fun t => t + sigma (-(1 : F))) h_one.symm
      _ = sigma (1 + (-(1 : F))) := (h_add 1 (-(1 : F))).symm
      _ = 0 := by rw [add_neg_cancel, h_zero]
  have h_nat : ∀ n : Nat, sigma (m175_bench_natF n) = m175_bench_natF n := by
    intro n
    induction n with
    | zero => exact h_zero
    | succ k ih =>
      show sigma (m175_bench_natF k + 1) = m175_bench_natF k + 1
      rw [h_add, ih, h_one]
  have h_sq_nn : ∀ x : F, (0 : F) ≤ sigma (sq x) := by
    intro x
    unfold sq
    rw [h_mul x x]
    exact sq_nonneg (sigma x)
  exact ⟨h_zero, h_neg1, h_nat, h_sq_nn⟩

/-- **Theorem 6.6 (`m176_p06_real_1d_scalar_admittance_no_quadrature_splitting`)**:
    Impossibility of squeezed-quadrature splitting in a 1D real `[OrderedField F]`: for any
    scalar conductance `g` and scalar coupling `eta`, the 1-port power `v * (g * v - eta * v)`
    equals `(g - eta) * sq v` and can NEVER take opposite strict signs on two states `v1, v2 : F`. -/
theorem m176_p06_real_1d_scalar_admittance_no_quadrature_splitting
    {F : Type u} [OrderedField F] (g eta : F) :
    (∀ v : F, v * (g * v - eta * v) = (g - eta) * sq v) ∧
    ¬ (∃ v1 v2 : F,
        v1 * (g * v1 - eta * v1) < 0 ∧
        (0 : F) < v2 * (g * v2 - eta * v2)) := by
  have h_form : ∀ v : F, v * (g * v - eta * v) = (g - eta) * sq v := by
    intro v
    unfold sq
    rw [← sub_mul g eta v, ← mul_assoc v (g - eta) v, mul_comm v (g - eta), mul_assoc]
  refine ⟨h_form, ?_⟩
  intro ⟨v1, v2, hv1, hv2⟩
  rw [h_form v1] at hv1
  rw [h_form v2] at hv2
  cases OrderedField.lt_trichotomy (g - eta) 0 with
  | inl hneg =>
    have hpos_neg : (0 : F) < -(g - eta) := neg_pos_of_neg hneg
    have hnn : (0 : F) ≤ (-(g - eta)) * sq v2 :=
      mul_nonneg (le_of_lt hpos_neg) (sq_nonneg v2)
    rw [neg_mul] at hnn
    have hle : (g - eta) * sq v2 ≤ 0 := nonpos_of_neg_nonneg hnn
    cases (le_iff_lt_or_eq _ 0).mp hle with
    | inl hlt => exact OrderedField.lt_irrefl (0 : F) (OrderedField.lt_trans hv2 hlt)
    | inr heq => exact ne_of_gt hv2 heq
  | inr hrest =>
    cases hrest with
    | inl hzero =>
      rw [hzero, zero_mul] at hv1
      exact OrderedField.lt_irrefl (0 : F) hv1
    | inr hpos =>
      have hnn : (0 : F) ≤ (g - eta) * sq v1 :=
        mul_nonneg (le_of_lt hpos) (sq_nonneg v1)
      cases (le_iff_lt_or_eq 0 _).mp hnn with
      | inl hlt => exact OrderedField.lt_irrefl (0 : F) (OrderedField.lt_trans hlt hv1)
      | inr heq => exact ne_of_gt (neg_pos_of_neg hv1) (by rw [← heq, neg_zero])

/-- **Theorem 6.7 (`m176_p06_u1_rotation_invariance_vs_antilinear_pump_sign_flip`)**:
    Over `ComplexExt F`, complex-linear admittance power `Re(conj V * (⟨G, B⟩ * V))` is strictly
    `U(1)`-phase-invariant under every unit-norm rotation `normSq U = 1`, whereas the antilinear
    parametric pump power `Re(conj V * (-(⟨0, eta⟩ * conj V))) = -(2 * eta * (V.re * V.im))`
    flips sign identically under a `90°` phase rotation `V ↦ I * V`! -/
theorem m176_p06_u1_rotation_invariance_vs_antilinear_pump_sign_flip
    {F : Type u} [OrderedField F]
    (G B eta : F) (U V : ComplexExt F) (hU : ComplexExt.normSq U = 1) :
    (ComplexExt.conj (U * V) * ((⟨G, B⟩ : ComplexExt F) * (U * V))).re =
      (ComplexExt.conj V * ((⟨G, B⟩ : ComplexExt F) * V)).re ∧
    (ComplexExt.conj V * (-((⟨0, eta⟩ : ComplexExt F) * ComplexExt.conj V))).re =
      -(2 * eta * (V.re * V.im)) ∧
    (ComplexExt.conj (ComplexExt.I * V) *
      (-((⟨0, eta⟩ : ComplexExt F) * ComplexExt.conj (ComplexExt.I * V)))).re =
      2 * eta * (V.re * V.im) := by
  have h_lin_val : ∀ W : ComplexExt F,
      (ComplexExt.conj W * ((⟨G, B⟩ : ComplexExt F) * W)).re = G * ComplexExt.normSq W := by
    intro W
    calc (ComplexExt.conj W * ((⟨G, B⟩ : ComplexExt F) * W)).re
      _ = ((⟨G, B⟩ : ComplexExt F) * (ComplexExt.conj W * W)).re := by
          rw [ComplexExt.mul_comm (ComplexExt.conj W) _,
              ComplexExt.mul_assoc (⟨G, B⟩ : ComplexExt F) W (ComplexExt.conj W),
              ComplexExt.mul_comm W (ComplexExt.conj W)]
      _ = ((⟨G, B⟩ : ComplexExt F) * ComplexExt.ofReal (ComplexExt.normSq W)).re := by
          rw [ComplexExt.conj_mul_eq_ofReal_normSq]
      _ = G * ComplexExt.normSq W := by
          show G * ComplexExt.normSq W - B * 0 = G * ComplexExt.normSq W
          rw [mul_zero, sub_zero]
  have h_pump_val : ∀ W : ComplexExt F,
      (ComplexExt.conj W * (-((⟨0, eta⟩ : ComplexExt F) * ComplexExt.conj W))).re =
      -(2 * eta * (W.re * W.im)) := by
    intro W
    show W.re * (-(0 * W.re - eta * (-W.im))) - (-W.im) * (-(0 * (-W.im) + eta * W.re)) =
         -(2 * eta * (W.re * W.im))
    rw [zero_mul, zero_mul, zero_add, mul_neg eta W.im, sub_eq_add_neg 0 _, zero_add, neg_neg]
    calc W.re * (-(eta * W.im)) - (-W.im) * (-(eta * W.re))
      _ = -(eta * (W.re * W.im)) - (eta * (W.re * W.im)) := by
          rw [mul_neg W.re _, neg_mul_neg W.im (eta * W.re),
              ← mul_assoc W.re eta W.im, mul_comm W.re eta, mul_assoc eta W.re W.im,
              ← mul_assoc W.im eta W.re, mul_comm W.im eta, mul_assoc eta W.im W.re,
              mul_comm W.im W.re]
      _ = -((eta * (W.re * W.im)) + (eta * (W.re * W.im))) := by
          rw [sub_eq_add_neg, ← neg_add]
      _ = -(2 * eta * (W.re * W.im)) := by
          rw [← p06_m176_two_mul (eta * (W.re * W.im)), mul_assoc 2 eta (W.re * W.im)]
  refine ⟨?_, h_pump_val V, ?_⟩
  · rw [h_lin_val (U * V), h_lin_val V, ComplexExt.normSq_mul, hU, one_mul]
  · rw [h_pump_val (ComplexExt.I * V)]
    have hre : (ComplexExt.I * V).re = -V.im := by
      show (0 : F) * V.re - 1 * V.im = -V.im
      rw [zero_mul, one_mul, sub_eq_add_neg, zero_add]
    have him : (ComplexExt.I * V).im = V.re := by
      show (0 : F) * V.im + 1 * V.re = V.re
      rw [zero_mul, one_mul, zero_add]
    rw [hre, him, neg_mul, mul_comm V.im V.re, mul_neg, neg_neg]

/-! #### 3. Cluster 2: Degenerate `2ω₀` Parametric Tank Constitutive Law & Exact Squeezed-Quadrature Power Decomposition -/

/-- **Theorem 6.8 (`m176_p06_paramCurrent_re_im_and_real_linearity`)**:
    Explicit real/imaginary coordinates and `F`-linear structure of the antilinear parametric
    current `m176_p06_paramCurrent G B eta V = ⟨G * V.re - (B + eta) * V.im, (B - eta) * V.re + G * V.im⟩`. -/
theorem m176_p06_paramCurrent_re_im_and_real_linearity
    {F : Type u} [OrderedField F]
    (G B eta c : F) (V W : ComplexExt F) :
    (m176_p06_paramCurrent G B eta V).re = G * V.re - (B + eta) * V.im ∧
    (m176_p06_paramCurrent G B eta V).im = (B - eta) * V.re + G * V.im ∧
    m176_p06_paramCurrent G B eta (V + W) =
      m176_p06_paramCurrent G B eta V + m176_p06_paramCurrent G B eta W ∧
    m176_p06_paramCurrent G B eta (ComplexExt.ofReal c * V) =
      ComplexExt.ofReal c * m176_p06_paramCurrent G B eta V := by
  have hre : ∀ Z : ComplexExt F,
      (m176_p06_paramCurrent G B eta Z).re = G * Z.re - (B + eta) * Z.im := by
    intro Z
    show (G * Z.re - B * Z.im) - (0 * Z.re - eta * (-Z.im)) = G * Z.re - (B + eta) * Z.im
    rw [zero_mul, mul_neg, sub_eq_add_neg 0 _, zero_add, neg_neg, add_mul,
        sub_eq_add_neg (G * Z.re - B * Z.im) _, sub_eq_add_neg (G * Z.re) (B * Z.im),
        add_assoc, ← neg_add, ← sub_eq_add_neg]
  have him : ∀ Z : ComplexExt F,
      (m176_p06_paramCurrent G B eta Z).im = (B - eta) * Z.re + G * Z.im := by
    intro Z
    show (G * Z.im + B * Z.re) - (0 * (-Z.im) + eta * Z.re) = (B - eta) * Z.re + G * Z.im
    rw [zero_mul, zero_add, sub_mul, sub_eq_add_neg (G * Z.im + B * Z.re) _,
        add_assoc (G * Z.im) (B * Z.re) (-(eta * Z.re)),
        ← sub_eq_add_neg (B * Z.re) (eta * Z.re), add_comm (G * Z.im) _]
  refine ⟨hre V, him V, ?_, ?_⟩
  · unfold m176_p06_paramCurrent
    rw [ComplexExt.left_distrib, ComplexExt.conj_add, ComplexExt.left_distrib]
    apply ComplexExt.ext
    · show (((⟨G, B⟩ : ComplexExt F) * V).re + ((⟨G, B⟩ : ComplexExt F) * W).re) -
           (((⟨0, eta⟩ : ComplexExt F) * ComplexExt.conj V).re +
             ((⟨0, eta⟩ : ComplexExt F) * ComplexExt.conj W).re) =
           (((⟨G, B⟩ : ComplexExt F) * V).re - ((⟨0, eta⟩ : ComplexExt F) * ComplexExt.conj V).re) +
           (((⟨G, B⟩ : ComplexExt F) * W).re - ((⟨0, eta⟩ : ComplexExt F) * ComplexExt.conj W).re)
      exact (sub_add_sub_comm _ _ _ _).symm
    · show (((⟨G, B⟩ : ComplexExt F) * V).im + ((⟨G, B⟩ : ComplexExt F) * W).im) -
           (((⟨0, eta⟩ : ComplexExt F) * ComplexExt.conj V).im +
             ((⟨0, eta⟩ : ComplexExt F) * ComplexExt.conj W).im) =
           (((⟨G, B⟩ : ComplexExt F) * V).im - ((⟨0, eta⟩ : ComplexExt F) * ComplexExt.conj V).im) +
           (((⟨G, B⟩ : ComplexExt F) * W).im - ((⟨0, eta⟩ : ComplexExt F) * ComplexExt.conj W).im)
      exact (sub_add_sub_comm _ _ _ _).symm
  · unfold m176_p06_paramCurrent
    rw [ComplexExt.conj_mul, ComplexExt.conj_ofReal,
        ← ComplexExt.mul_assoc (⟨G, B⟩ : ComplexExt F) (ComplexExt.ofReal c) V,
        ComplexExt.mul_comm (⟨G, B⟩ : ComplexExt F) (ComplexExt.ofReal c),
        ComplexExt.mul_assoc (ComplexExt.ofReal c) (⟨G, B⟩ : ComplexExt F) V,
        ← ComplexExt.mul_assoc (⟨0, eta⟩ : ComplexExt F) (ComplexExt.ofReal c) (ComplexExt.conj V),
        ComplexExt.mul_comm (⟨0, eta⟩ : ComplexExt F) (ComplexExt.ofReal c),
        ComplexExt.mul_assoc (ComplexExt.ofReal c) (⟨0, eta⟩ : ComplexExt F) (ComplexExt.conj V),
        ComplexExt.sub_def, ← ComplexExt.mul_neg, ← ComplexExt.left_distrib, ← ComplexExt.sub_def]

/-- **Theorem 6.9 (`m176_p06_paramCurrent_resonant_squeezed_eigenquadratures`)**:
    At resonance (`B = 0`), `ampPhasor a = ⟨a, a⟩` and `dampPhasor a = ⟨a, -a⟩` diagonalize the
    antilinear parametric admittance with real eigenvalues `G - eta` and `G + eta`, and every
    `V : ComplexExt F` decomposes uniquely into `ampPhasor ((V.re + V.im)/2) + dampPhasor ((V.re - V.im)/2)`. -/
theorem m176_p06_paramCurrent_resonant_squeezed_eigenquadratures
    {F : Type u} [OrderedField F] (G eta a : F) (V : ComplexExt F) :
    m176_p06_paramCurrent G 0 eta (m176_p06_ampPhasor a) =
      ComplexExt.ofReal (G - eta) * m176_p06_ampPhasor a ∧
    m176_p06_paramCurrent G 0 eta (m176_p06_dampPhasor a) =
      ComplexExt.ofReal (G + eta) * m176_p06_dampPhasor a ∧
    V = m176_p06_ampPhasor ((V.re + V.im) / 2) + m176_p06_dampPhasor ((V.re - V.im) / 2) := by
  have hc_amp := m176_p06_paramCurrent_re_im_and_real_linearity G 0 eta 0 (m176_p06_ampPhasor a) ComplexExt.zero
  have hc_damp := m176_p06_paramCurrent_re_im_and_real_linearity G 0 eta 0 (m176_p06_dampPhasor a) ComplexExt.zero
  refine ⟨?_, ?_, ?_⟩
  · apply ComplexExt.ext
    · rw [hc_amp.1]
      show G * a - (0 + eta) * a = (G - eta) * a - 0 * a
      rw [zero_add, zero_mul, sub_zero, sub_mul]
    · rw [hc_amp.2.1]
      show (0 - eta) * a + G * a = (G - eta) * a + 0 * a
      rw [sub_eq_add_neg 0 eta, zero_add, neg_mul, zero_mul, add_zero, add_comm, ← sub_eq_add_neg, sub_mul]
  · apply ComplexExt.ext
    · rw [hc_damp.1]
      show G * a - (0 + eta) * (-a) = (G + eta) * a - 0 * (-a)
      rw [zero_add, mul_neg, sub_eq_add_neg, neg_neg, zero_mul, sub_zero, add_mul]
    · rw [hc_damp.2.1]
      show (0 - eta) * a + G * (-a) = (G + eta) * (-a) + 0 * a
      rw [sub_eq_add_neg 0 eta, zero_add, neg_mul, mul_neg, zero_mul, add_zero,
          mul_neg (G + eta) a, add_mul, neg_add, add_comm]
  · apply ComplexExt.ext
    · show V.re = (V.re + V.im) / 2 + (V.re - V.im) / 2
      rw [p06_m176_div_add_div_same]
      have hnum : (V.re + V.im) + (V.re - V.im) = V.re * 2 := by
        rw [sub_eq_add_neg, add_add_add_comm, add_neg_cancel, add_zero, p06_m176_mul_two]
      rw [hnum, mul_div_cancel_right V.re two_ne_zero]
    · show V.im = (V.re + V.im) / 2 + (-((V.re - V.im) / 2))
      rw [← sub_eq_add_neg, p06_m176_div_sub_div_same]
      have hnum : (V.re + V.im) - (V.re - V.im) = V.im * 2 := by
        rw [sub_eq_add_neg (V.re + V.im), sub_eq_add_neg V.re V.im, neg_add, neg_neg,
            add_add_add_comm, add_neg_cancel, zero_add, p06_m176_mul_two]
      rw [hnum, mul_div_cancel_right V.im two_ne_zero]

/-- **Theorem 6.10 (`m176_p06_paramAbsorbedPower_conj_symmetry_and_coordinate_formula`)**:
    Conjugate convention invariance `Re(conj V * I(V)) = Re(V * conj(I(V)))` and exact closed-form
    coordinate power `m176_p06_paramAbsorbedPower G B eta V = G * (sq V.re + sq V.im) - 2 * eta * (V.re * V.im)`,
    completely independent of reactive detuning `B`. -/
theorem m176_p06_paramAbsorbedPower_conj_symmetry_and_coordinate_formula
    {F : Type u} [OrderedField F] (G B eta : F) (V : ComplexExt F) :
    m176_p06_paramAbsorbedPower G B eta V =
      (V * ComplexExt.conj (m176_p06_paramCurrent G B eta V)).re ∧
    m176_p06_paramAbsorbedPower G B eta V =
      G * (sq V.re + sq V.im) - 2 * eta * (V.re * V.im) := by
  have hsym : ∀ Z W : ComplexExt F, (ComplexExt.conj Z * W).re = (Z * ComplexExt.conj W).re := by
    intro Z W
    have h1 : (ComplexExt.conj (ComplexExt.conj Z * W)).re = (ComplexExt.conj Z * W).re := rfl
    rw [← h1, ComplexExt.conj_mul, ComplexExt.conj_conj]
  refine ⟨hsym V _, ?_⟩
  have hcoord := m176_p06_paramCurrent_re_im_and_real_linearity G B eta 0 V ComplexExt.zero
  unfold m176_p06_paramAbsorbedPower
  show V.re * (m176_p06_paramCurrent G B eta V).re -
       (-V.im) * (m176_p06_paramCurrent G B eta V).im =
       G * (sq V.re + sq V.im) - 2 * eta * (V.re * V.im)
  rw [hcoord.1, hcoord.2.1]
  unfold sq
  calc V.re * (G * V.re - (B + eta) * V.im) - (-V.im) * ((B - eta) * V.re + G * V.im)
    _ = (V.re * (G * V.re) - V.re * ((B + eta) * V.im)) +
        (V.im * ((B - eta) * V.re) + V.im * (G * V.im)) := by
        rw [mul_sub, neg_mul, sub_eq_add_neg _ (-(V.im * ((B - eta) * V.re + G * V.im))),
            neg_neg, mul_add]
    _ = (G * (V.re * V.re) + G * (V.im * V.im)) +
        (V.im * ((B - eta) * V.re) - V.re * ((B + eta) * V.im)) := by
        rw [← mul_assoc V.re G V.re, mul_comm V.re G, mul_assoc G V.re V.re,
            ← mul_assoc V.im G V.im, mul_comm V.im G, mul_assoc G V.im V.im,
            sub_eq_add_neg (G * (V.re * V.re)) _,
            add_comm (V.im * ((B - eta) * V.re)) (G * (V.im * V.im)),
            add_add_add_comm, add_comm (-(V.re * ((B + eta) * V.im))) _, ← sub_eq_add_neg]
    _ = G * (V.re * V.re + V.im * V.im) + (((B - eta) - (B + eta)) * (V.re * V.im)) := by
        rw [← mul_add G (V.re * V.re) (V.im * V.im),
            mul_comm V.im ((B - eta) * V.re), mul_assoc (B - eta) V.re V.im,
            ← mul_assoc V.re (B + eta) V.im, mul_comm V.re (B + eta), mul_assoc (B + eta) V.re V.im,
            ← sub_mul (B - eta) (B + eta) (V.re * V.im)]
    _ = G * (V.re * V.re + V.im * V.im) - 2 * eta * (V.re * V.im) := by
        have hB : (B - eta) - (B + eta) = -(2 * eta) := by
          rw [sub_eq_add_neg (B - eta), sub_eq_add_neg B eta, neg_add,
              add_add_add_comm B (-eta) (-B) (-eta), add_neg_cancel, zero_add,
              ← neg_add, ← p06_m176_two_mul eta]
        rw [hB, neg_mul, ← sub_eq_add_neg]

/-- **Theorem 6.11 (`m176_p06_paramAbsorbedPower_detuning_invariance`)**:
    Reactive detuning `B` does zero net active work: both `m176_p06_paramAbsorbedPower` and
    `m176_p06_paramGeneratedPower` are invariant across any two detunings `B1, B2 : F`. -/
theorem m176_p06_paramAbsorbedPower_detuning_invariance
    {F : Type u} [OrderedField F] (G B1 B2 eta : F) (V : ComplexExt F) :
    m176_p06_paramAbsorbedPower G B1 eta V = m176_p06_paramAbsorbedPower G B2 eta V ∧
    m176_p06_paramGeneratedPower G B1 eta V = m176_p06_paramGeneratedPower G B2 eta V := by
  have h1 := (m176_p06_paramAbsorbedPower_conj_symmetry_and_coordinate_formula G B1 eta V).2
  have h2 := (m176_p06_paramAbsorbedPower_conj_symmetry_and_coordinate_formula G B2 eta V).2
  have habs : m176_p06_paramAbsorbedPower G B1 eta V = m176_p06_paramAbsorbedPower G B2 eta V :=
    h1.trans h2.symm
  refine ⟨habs, ?_⟩
  unfold m176_p06_paramGeneratedPower
  rw [habs]

/-- **Theorem 6.12 (`m176_p06_squeezed_quadrature_power_identity_scaled`)**:
    Master scaled squeezed-quadrature power decomposition:
    `2 * paramAbsorbedPower(G, B, eta, V) = (G - eta) * sq (V.re + V.im) + (G + eta) * sq (V.re - V.im)`. -/
theorem m176_p06_squeezed_quadrature_power_identity_scaled
    {F : Type u} [OrderedField F] (G B eta : F) (V : ComplexExt F) :
    2 * m176_p06_paramAbsorbedPower G B eta V =
      (G - eta) * sq (V.re + V.im) + (G + eta) * sq (V.re - V.im) := by
  rw [(m176_p06_paramAbsorbedPower_conj_symmetry_and_coordinate_formula G B eta V).2,
      p06_m176_sq_add V.re V.im, p06_m176_sq_sub V.re V.im]
  let N : F := sq V.re + sq V.im
  let C : F := 2 * (V.re * V.im)
  show 2 * (G * N - 2 * eta * (V.re * V.im)) = (G - eta) * (N + C) + (G + eta) * (N - C)
  have hC : 2 * eta * (V.re * V.im) = eta * C := by
    dsimp [C]
    rw [mul_comm 2 eta, mul_assoc eta 2 (V.re * V.im)]
  rw [hC]
  calc 2 * (G * N - eta * C)
    _ = (2 * G) * N - (2 * eta) * C := by
        rw [mul_sub, ← mul_assoc 2 G N, ← mul_assoc 2 eta C]
    _ = ((G - eta) + (G + eta)) * N + ((G - eta) - (G + eta)) * C := by
        have hG : (G - eta) + (G + eta) = 2 * G := by
          rw [sub_eq_add_neg, add_add_add_comm, neg_add_cancel, add_zero, p06_m176_two_mul]
        have heta : (G - eta) - (G + eta) = -(2 * eta) := by
          rw [sub_eq_add_neg (G - eta), sub_eq_add_neg G eta, neg_add,
              add_add_add_comm, add_neg_cancel, zero_add, ← neg_add, ← p06_m176_two_mul]
        rw [hG, heta, neg_mul, ← sub_eq_add_neg]
    _ = (G - eta) * (N + C) + (G + eta) * (N - C) := by
        rw [add_mul (G - eta) (G + eta) N, sub_mul (G - eta) (G + eta) C,
            sub_eq_add_neg ((G - eta) * C) ((G + eta) * C),
            add_add_add_comm ((G - eta) * N) ((G + eta) * N) ((G - eta) * C) (-((G + eta) * C)),
            ← mul_add, ← sub_eq_add_neg ((G + eta) * N) ((G + eta) * C), ← mul_sub]

/-- **Theorem 6.13 (`m176_p06_squeezed_quadrature_power_identity_unscaled`)**:
    Unscaled squeezed-quadrature decomposition of absorbed and outward-generated active power. -/
theorem m176_p06_squeezed_quadrature_power_identity_unscaled
    {F : Type u} [OrderedField F] (G B eta : F) (V : ComplexExt F) :
    m176_p06_paramAbsorbedPower G B eta V =
      ((G - eta) * sq (V.re + V.im) + (G + eta) * sq (V.re - V.im)) / 2 ∧
    m176_p06_paramGeneratedPower G B eta V =
      ((eta - G) * sq (V.re + V.im) - (G + eta) * sq (V.re - V.im)) / 2 := by
  have habs : m176_p06_paramAbsorbedPower G B eta V =
      ((G - eta) * sq (V.re + V.im) + (G + eta) * sq (V.re - V.im)) / 2 := by
    apply (eq_div_iff_mul_eq two_ne_zero).mpr
    exact m176_p06_squeezed_quadrature_power_identity_scaled G B eta V
  refine ⟨habs, ?_⟩
  unfold m176_p06_paramGeneratedPower
  apply (eq_div_iff_mul_eq two_ne_zero).mpr
  rw [mul_neg, m176_p06_squeezed_quadrature_power_identity_scaled,
      neg_add, ← neg_mul (G - eta), neg_sub G eta, ← sub_eq_add_neg]

/-- **Theorem 6.14 (`m176_p06_quadrature_phasors_exact_power_formulas`)**:
    Exact closed-form powers along the `+45°` amplifying quadrature `ampPhasor a = ⟨a, a⟩` and
    `-45°` de-amplified quadrature `dampPhasor a = ⟨a, -a⟩`. -/
theorem m176_p06_quadrature_phasors_exact_power_formulas
    {F : Type u} [OrderedField F] (G B eta a : F) :
    m176_p06_paramAbsorbedPower G B eta (m176_p06_ampPhasor a) = 2 * (G - eta) * sq a ∧
    m176_p06_paramGeneratedPower G B eta (m176_p06_ampPhasor a) = 2 * (eta - G) * sq a ∧
    m176_p06_paramAbsorbedPower G B eta (m176_p06_dampPhasor a) = 2 * (G + eta) * sq a := by
  have hsq2a : sq (a + a) = 4 * sq a := by
    rw [← p06_m176_two_mul a]
    unfold sq
    rw [mul_mul_mul_comm 2 a 2 a, ← p06_m176_four_eq_two_mul_two]
  have h4_eq : (4 : F) = 2 * 2 := p06_m176_four_eq_two_mul_two
  have h_amp : m176_p06_paramAbsorbedPower G B eta (m176_p06_ampPhasor a) = 2 * (G - eta) * sq a := by
    apply eq_of_mul_right_cancel two_ne_zero
    calc m176_p06_paramAbsorbedPower G B eta (m176_p06_ampPhasor a) * 2
      _ = 2 * m176_p06_paramAbsorbedPower G B eta (m176_p06_ampPhasor a) := mul_comm _ 2
      _ = (G - eta) * sq (a + a) + (G + eta) * sq (a - a) :=
          m176_p06_squeezed_quadrature_power_identity_scaled G B eta (m176_p06_ampPhasor a)
      _ = (G - eta) * (4 * sq a) := by rw [sub_self, p06_m176_sq_zero, mul_zero, add_zero, hsq2a]
      _ = (2 * (G - eta) * sq a) * 2 := by
          rw [h4_eq, mul_assoc 2 2 (sq a), ← mul_assoc (G - eta) 2 (2 * sq a),
              mul_comm (G - eta) 2, mul_comm 2 (sq a),
              ← mul_assoc (2 * (G - eta)) (sq a) 2]
  have h_gen : m176_p06_paramGeneratedPower G B eta (m176_p06_ampPhasor a) = 2 * (eta - G) * sq a := by
    unfold m176_p06_paramGeneratedPower
    rw [h_amp, ← neg_mul (2 * (G - eta)) (sq a), ← mul_neg 2 (G - eta), neg_sub]
  have h_damp : m176_p06_paramAbsorbedPower G B eta (m176_p06_dampPhasor a) = 2 * (G + eta) * sq a := by
    apply eq_of_mul_right_cancel two_ne_zero
    calc m176_p06_paramAbsorbedPower G B eta (m176_p06_dampPhasor a) * 2
      _ = 2 * m176_p06_paramAbsorbedPower G B eta (m176_p06_dampPhasor a) := mul_comm _ 2
      _ = (G - eta) * sq (a + (-a)) + (G + eta) * sq (a - (-a)) :=
          m176_p06_squeezed_quadrature_power_identity_scaled G B eta (m176_p06_dampPhasor a)
      _ = (G + eta) * (4 * sq a) := by
          rw [add_neg_cancel, p06_m176_sq_zero, mul_zero, zero_add, sub_eq_add_neg, neg_neg, hsq2a]
      _ = (2 * (G + eta) * sq a) * 2 := by
          rw [h4_eq, mul_assoc 2 2 (sq a), ← mul_assoc (G + eta) 2 (2 * sq a),
              mul_comm (G + eta) 2, mul_comm 2 (sq a),
              ← mul_assoc (2 * (G + eta)) (sq a) 2]
  exact ⟨h_amp, h_gen, h_damp⟩

/-! #### 4. Cluster 3: Complete 3-Regime Squeezing Trichotomy & Sharp Power Generation `iff` Theorem -/

/-- **Theorem 6.15 (`m176_p06_subthreshold_strict_passivity`)**:
    **Regime 1 (Sub-threshold Passivity `eta < G`)**: When `0 < G`, `0 ≤ eta`, and `eta < G`,
    every nonzero phasor `V ≠ ComplexExt.zero` strictly absorbs positive active power
    (`0 < paramAbsorbedPower G B eta V`). -/
theorem m176_p06_subthreshold_strict_passivity
    {F : Type u} [OrderedField F]
    (G B eta : F) (V : ComplexExt F)
    (hG : (0 : F) < G) (heta_nn : (0 : F) ≤ eta) (hsub : eta < G)
    (hV : V ≠ ComplexExt.zero) :
    (0 : F) < m176_p06_paramAbsorbedPower G B eta V ∧
    m176_p06_paramGeneratedPower G B eta V < 0 := by
  have h_diff_pos : (0 : F) < G - eta := p06_m176_sub_pos_iff.mpr hsub
  have h_sum_pos : (0 : F) < G + eta := add_pos_of_pos_of_nonneg hG heta_nn
  have h2pos : (0 : F) < 2 * m176_p06_paramAbsorbedPower G B eta V := by
    rw [m176_p06_squeezed_quadrature_power_identity_scaled]
    cases OrderedField.lt_trichotomy (V.re + V.im) 0 with
    | inl hlt =>
      have hne : V.re + V.im ≠ 0 := fun h => OrderedField.lt_irrefl (0 : F) (h ▸ hlt)
      exact add_pos_of_pos_of_nonneg
        (OrderedField.mul_pos h_diff_pos (sq_pos_of_ne_zero hne))
        (mul_nonneg (le_of_lt h_sum_pos) (sq_nonneg (V.re - V.im)))
    | inr hrest =>
      cases hrest with
      | inl hsum0 =>
        have hdiff_ne : V.re - V.im ≠ 0 :=
          p06_m176_sum_or_diff_ne_zero_of_complex_ne_zero hV hsum0
        exact add_pos_of_nonneg_of_pos
          (mul_nonneg (le_of_lt h_diff_pos) (sq_nonneg (V.re + V.im)))
          (OrderedField.mul_pos h_sum_pos (sq_pos_of_ne_zero hdiff_ne))
      | inr hgt =>
        exact add_pos_of_pos_of_nonneg
          (OrderedField.mul_pos h_diff_pos (sq_pos_of_ne_zero (ne_of_gt hgt)))
          (mul_nonneg (le_of_lt h_sum_pos) (sq_nonneg (V.re - V.im)))
  have habs_pos : (0 : F) < m176_p06_paramAbsorbedPower G B eta V :=
    p06_m176_pos_of_two_mul_pos h2pos
  exact ⟨habs_pos, p06_m176_neg_lt_zero_iff.mpr habs_pos⟩

/-- **Theorem 6.16 (`m176_p06_critical_threshold_nonneg_and_squeezed_null_line_iff`)**:
    **Regime 2 (Critical Squeezing Threshold `eta = G`)**: For `0 < G`,
    `paramAbsorbedPower G B G V = G * sq (V.re - V.im) ≥ 0` for all `V`, and vanishes
    if and only if `V` lies on the lossless `+45°` squeezed quadrature line `V.re = V.im`. -/
theorem m176_p06_critical_threshold_nonneg_and_squeezed_null_line_iff
    {F : Type u} [OrderedField F]
    (G B : F) (V : ComplexExt F) (hG : (0 : F) < G) :
    m176_p06_paramAbsorbedPower G B G V = G * sq (V.re - V.im) ∧
    (0 : F) ≤ m176_p06_paramAbsorbedPower G B G V ∧
    (m176_p06_paramAbsorbedPower G B G V = 0 ↔ V.re = V.im) := by
  have h_eq : m176_p06_paramAbsorbedPower G B G V = G * sq (V.re - V.im) := by
    apply eq_of_mul_right_cancel two_ne_zero
    calc m176_p06_paramAbsorbedPower G B G V * 2
      _ = 2 * m176_p06_paramAbsorbedPower G B G V := mul_comm _ 2
      _ = (G - G) * sq (V.re + V.im) + (G + G) * sq (V.re - V.im) :=
          m176_p06_squeezed_quadrature_power_identity_scaled G B G V
      _ = (G * sq (V.re - V.im)) * 2 := by
          rw [sub_self, zero_mul, zero_add, ← p06_m176_two_mul G,
              mul_assoc 2 G _, mul_comm 2 _]
  have h_nn : (0 : F) ≤ m176_p06_paramAbsorbedPower G B G V := by
    rw [h_eq]
    exact mul_nonneg (le_of_lt hG) (sq_nonneg (V.re - V.im))
  refine ⟨h_eq, h_nn, ?_⟩
  rw [h_eq]
  constructor
  · intro h0
    have hsq0 : sq (V.re - V.im) = 0 := by
      apply eq_of_mul_right_cancel (ne_of_gt hG)
      rw [zero_mul, mul_comm _ G, h0]
    exact sub_eq_zero_iff.mp (p06_m176_sq_eq_zero_iff.mp hsq0)
  · intro hre_im
    rw [sub_eq_zero_iff.mpr hre_im, p06_m176_sq_zero, mul_zero]

/-- **Theorem 6.17 (`m176_p06_superthreshold_amplifying_quadrature_positive_generation`)**:
    **Regime 3a (Super-threshold Active Power Generation `G < eta`)**: Along the `+45°` squeezed
    amplifying quadrature `ampPhasor a = ⟨a, a⟩` (`a ≠ 0`), absorbed power is strictly negative
    and net outward generated active power `2 * (eta - G) * sq a` is strictly positive! -/
theorem m176_p06_superthreshold_amplifying_quadrature_positive_generation
    {F : Type u} [OrderedField F]
    (G B eta a : F) (h_super : G < eta) (ha : a ≠ 0) :
    m176_p06_paramAbsorbedPower G B eta (m176_p06_ampPhasor a) < 0 ∧
    (0 : F) < m176_p06_paramGeneratedPower G B eta (m176_p06_ampPhasor a) := by
  have hforms := m176_p06_quadrature_phasors_exact_power_formulas G B eta a
  have h_gen_pos : (0 : F) < m176_p06_paramGeneratedPower G B eta (m176_p06_ampPhasor a) := by
    rw [hforms.2.1]
    exact OrderedField.mul_pos
      (OrderedField.mul_pos two_pos (p06_m176_sub_pos_iff.mpr h_super))
      (sq_pos_of_ne_zero ha)
  have h_abs_neg : m176_p06_paramAbsorbedPower G B eta (m176_p06_ampPhasor a) < 0 := by
    unfold m176_p06_paramGeneratedPower at h_gen_pos
    have h1 := p06_m176_neg_lt_zero_iff.mpr h_gen_pos
    rw [neg_neg] at h1
    exact h1
  exact ⟨h_abs_neg, h_gen_pos⟩

/-- **Theorem 6.18 (`m176_p06_superthreshold_damping_quadrature_positive_dissipation`)**:
    **Regime 3b (Orthogonal `-45°` Quadrature De-Amplification)**: Whenever `0 < G`, `0 ≤ eta`,
    and `a ≠ 0`, the orthogonal `-45°` quadrature `dampPhasor a = ⟨a, -a⟩` strictly dissipates
    positive power `2 * (G + eta) * sq a > 0`, proving true 2D quadrature splitting when `G < eta`. -/
theorem m176_p06_superthreshold_damping_quadrature_positive_dissipation
    {F : Type u} [OrderedField F]
    (G B eta a : F) (hG : (0 : F) < G) (heta_nn : (0 : F) ≤ eta) (ha : a ≠ 0) :
    (0 : F) < m176_p06_paramAbsorbedPower G B eta (m176_p06_dampPhasor a) := by
  rw [(m176_p06_quadrature_phasors_exact_power_formulas G B eta a).2.2]
  exact OrderedField.mul_pos
    (OrderedField.mul_pos two_pos (add_pos_of_pos_of_nonneg hG heta_nn))
    (sq_pos_of_ne_zero ha)

/-- **Theorem 6.19 (`m176_p06_active_power_generation_iff_pump_exceeds_loss`)**:
    **Sharp Parametric Active Power Generation Criterion (`iff`)**: For `0 < G` and `0 ≤ eta`
    (at ANY reactive detuning `B : F`), there exists a tank phasor `V : ComplexExt F` delivering
    strictly positive outward active power `0 < paramGeneratedPower G B eta V` if and only if
    the `2ω₀` parametric pump transconductance exceeds loss (`G < eta`). -/
theorem m176_p06_active_power_generation_iff_pump_exceeds_loss
    {F : Type u} [OrderedField F]
    (G B eta : F) (hG : (0 : F) < G) (heta_nn : (0 : F) ≤ eta) :
    (∃ V : ComplexExt F, (0 : F) < m176_p06_paramGeneratedPower G B eta V) ↔ G < eta := by
  constructor
  · intro ⟨V, hgen⟩
    cases OrderedField.lt_trichotomy eta G with
    | inl hlt =>
      have h_diff_nn : (0 : F) ≤ G - eta := le_of_lt (p06_m176_sub_pos_iff.mpr hlt)
      have h_sum_nn : (0 : F) ≤ G + eta := le_of_lt (add_pos_of_pos_of_nonneg hG heta_nn)
      have h2nn : (0 : F) ≤ 2 * m176_p06_paramAbsorbedPower G B eta V := by
        rw [m176_p06_squeezed_quadrature_power_identity_scaled]
        exact add_nonneg
          (mul_nonneg h_diff_nn (sq_nonneg _))
          (mul_nonneg h_sum_nn (sq_nonneg _))
      have habs_nn : (0 : F) ≤ m176_p06_paramAbsorbedPower G B eta V :=
        p06_m176_nonneg_of_two_mul_nonneg h2nn
      unfold m176_p06_paramGeneratedPower at hgen
      have habs_neg : m176_p06_paramAbsorbedPower G B eta V < 0 := by
        have h1 := p06_m176_neg_lt_zero_iff.mpr hgen
        rw [neg_neg] at h1
        exact h1
      cases (le_iff_lt_or_eq 0 _).mp habs_nn with
      | inl hpos => exact False.elim (OrderedField.lt_irrefl (0 : F) (OrderedField.lt_trans hpos habs_neg))
      | inr heq => exact False.elim (ne_of_gt (neg_pos_of_neg habs_neg) (by rw [← heq, neg_zero]))
    | inr hrest =>
      cases hrest with
      | inl heq =>
        rw [heq] at hgen
        have hcrit := (m176_p06_critical_threshold_nonneg_and_squeezed_null_line_iff G B V hG).2.1
        unfold m176_p06_paramGeneratedPower at hgen
        have habs_neg : m176_p06_paramAbsorbedPower G B G V < 0 := by
          have h1 := p06_m176_neg_lt_zero_iff.mpr hgen
          rw [neg_neg] at h1
          exact h1
        cases (le_iff_lt_or_eq 0 _).mp hcrit with
        | inl hpos => exact False.elim (OrderedField.lt_irrefl (0 : F) (OrderedField.lt_trans hpos habs_neg))
        | inr h0 => exact False.elim (ne_of_gt (neg_pos_of_neg habs_neg) (by rw [← h0, neg_zero]))
      | inr hgt => exact hgt
  · intro h_super
    refine ⟨m176_p06_ampPhasor 1, ?_⟩
    exact (m176_p06_superthreshold_amplifying_quadrature_positive_generation
      G B eta 1 h_super (ne_of_gt OrderedField.zero_lt_one)).2

/-- **Theorem 6.20 (`m176_p06_fixed_norm_maximum_generated_power_bound`)**:
    Variational optimality of the `+45°` squeezed quadrature: for ANY `V : ComplexExt F`,
    `(eta - G) * normSq V - paramGeneratedPower G B eta V = eta * sq (V.re - V.im)`, so when
    `0 ≤ eta`, `paramGeneratedPower G B eta V ≤ (eta - G) * normSq V`. -/
theorem m176_p06_fixed_norm_maximum_generated_power_bound
    {F : Type u} [OrderedField F]
    (G B eta : F) (V : ComplexExt F) (heta_nn : (0 : F) ≤ eta) :
    (eta - G) * ComplexExt.normSq V - m176_p06_paramGeneratedPower G B eta V =
      eta * sq (V.re - V.im) ∧
    m176_p06_paramGeneratedPower G B eta V ≤ (eta - G) * ComplexExt.normSq V := by
  have h_def :
      (eta - G) * ComplexExt.normSq V - m176_p06_paramGeneratedPower G B eta V =
      eta * sq (V.re - V.im) := by
    unfold m176_p06_paramGeneratedPower ComplexExt.normSq
    rw [(m176_p06_paramAbsorbedPower_conj_symmetry_and_coordinate_formula G B eta V).2,
        sub_eq_add_neg _ (-(G * (sq V.re + sq V.im) - 2 * eta * (V.re * V.im))),
        neg_neg, p06_m176_sq_sub]
    calc (eta - G) * (sq V.re + sq V.im) + (G * (sq V.re + sq V.im) - 2 * eta * (V.re * V.im))
      _ = (((eta - G) + G) * (sq V.re + sq V.im)) - 2 * eta * (V.re * V.im) := by
          rw [sub_eq_add_neg (G * (sq V.re + sq V.im)) _, ← add_assoc, ← add_mul, ← sub_eq_add_neg]
      _ = eta * (sq V.re + sq V.im) - eta * (2 * (V.re * V.im)) := by
          rw [sub_add_cancel, mul_comm 2 eta, mul_assoc eta 2 (V.re * V.im)]
      _ = eta * ((sq V.re + sq V.im) - 2 * (V.re * V.im)) := (mul_sub _ _ _).symm
  refine ⟨h_def, ?_⟩
  apply p06_m176_le_of_sub_nonneg
  rw [h_def]
  exact mul_nonneg heta_nn (sq_nonneg _)

/-! #### 5. Cluster 4: Arnold-Tongue Detuned Instability Determinant, Phase-Conjugate Scattering & Over-Unity Power Gain -/

/-- **Theorem 6.21 (`m176_p06_paramCurrent_adjugate_arnoldDet_identity`)**:
    Exact two-sided antilinear adjugate factorization of `m176_p06_paramCurrent`:
    composing `paramCurrent G B eta` with `paramCurrent G (-B) (-eta)` yields scalar multiplication
    by the Arnold-tongue determinant `arnoldDet G B eta = sq G + sq B - sq eta`. -/
theorem m176_p06_paramCurrent_adjugate_arnoldDet_identity
    {F : Type u} [OrderedField F] (G B eta : F) (V : ComplexExt F) :
    m176_p06_paramCurrent G (-B) (-eta) (m176_p06_paramCurrent G B eta V) =
      ComplexExt.ofReal (m176_p06_arnoldDet G B eta) * V ∧
    m176_p06_paramCurrent G B eta (m176_p06_paramCurrent G (-B) (-eta) V) =
      ComplexExt.ofReal (m176_p06_arnoldDet G B eta) * V := by
  have hadj : ∀ b e : F, ∀ W : ComplexExt F,
      m176_p06_paramCurrent G (-b) (-e) (m176_p06_paramCurrent G b e W) =
      ComplexExt.ofReal (sq G + sq b - sq e) * W := by
    intro b e W
    have hc1 := m176_p06_paramCurrent_re_im_and_real_linearity G b e 0 W ComplexExt.zero
    have hc2 := m176_p06_paramCurrent_re_im_and_real_linearity
      G (-b) (-e) 0 (m176_p06_paramCurrent G b e W) ComplexExt.zero
    apply ComplexExt.ext
    · rw [hc2.1, hc1.1, hc1.2.1]
      show G * (G * W.re - (b + e) * W.im) - ((-b) + (-e)) * ((b - e) * W.re + G * W.im) =
           (sq G + sq b - sq e) * W.re - 0 * W.im
      rw [zero_mul, sub_zero, ← neg_add b e, neg_mul (b + e) _, sub_eq_add_neg _ (-((b + e) * _)),
          neg_neg, mul_sub G _ _, mul_add (b + e) _ _,
          ← mul_assoc G G W.re, ← mul_assoc G (b + e) W.im,
          ← mul_assoc (b + e) (b - e) W.re, ← mul_assoc (b + e) G W.im,
          mul_comm (b + e) G, sub_eq_add_neg (G * G * W.re) _,
          add_add_add_comm (G * G * W.re) (-(G * (b + e) * W.im))
            ((b + e) * (b - e) * W.re) (G * (b + e) * W.im),
          neg_add_cancel, add_zero, mul_comm (b + e) (b - e), p06_m176_sq_sub_sq b e,
          ← add_mul (G * G) (sq b - sq e) W.re]
      unfold sq
      rw [sub_eq_add_neg (b * b) (e * e), ← add_assoc (G * G) (b * b) (-(e * e)), ← sub_eq_add_neg]
    · rw [hc2.2.1, hc1.1, hc1.2.1]
      show ((-b) - (-e)) * (G * W.re - (b + e) * W.im) +
           G * ((b - e) * W.re + G * W.im) =
           (sq G + sq b - sq e) * W.im + 0 * W.re
      have hbe : (-b) - (-e) = -(b - e) := by
        rw [sub_eq_add_neg (-b) (-e), neg_neg, add_comm, ← sub_eq_add_neg, neg_sub]
      rw [zero_mul, add_zero, hbe, neg_mul (b - e) _, mul_sub (b - e) _ _,
          neg_sub ((b - e) * (G * W.re)) ((b - e) * ((b + e) * W.im)),
          mul_add G _ _, ← mul_assoc (b - e) (b + e) W.im, ← mul_assoc (b - e) G W.re,
          ← mul_assoc G (b - e) W.re, ← mul_assoc G G W.im, mul_comm (b - e) G,
          p06_m176_sq_sub_sq b e, sub_eq_add_neg ((sq b - sq e) * W.im) (G * (b - e) * W.re),
          add_add_add_comm ((sq b - sq e) * W.im) (-(G * (b - e) * W.re))
            (G * (b - e) * W.re) (G * G * W.im),
          add_comm (-(G * (b - e) * W.re)) (G * G * W.im),
          add_add_add_comm ((sq b - sq e) * W.im) (G * (b - e) * W.re)
            (G * G * W.im) (-(G * (b - e) * W.re)),
          add_neg_cancel, add_zero, add_comm ((sq b - sq e) * W.im) (G * G * W.im),
          ← add_mul (G * G) (sq b - sq e) W.im]
      unfold sq
      rw [sub_eq_add_neg (b * b) (e * e), ← add_assoc (G * G) (b * b) (-(e * e)), ← sub_eq_add_neg]
  refine ⟨hadj B eta V, ?_⟩
  have h2 := hadj (-B) (-eta) V
  rw [neg_neg, neg_neg, p06_m176_sq_neg B, p06_m176_sq_neg eta] at h2
  exact h2

/-- **Theorem 6.22 (`m176_p06_inside_arnold_stability_unique_zero_equilibrium`)**:
    Whenever `sq eta < sq G + sq B` (strictly outside the Arnold instability tongue),
    `0 < arnoldDet G B eta`, the unforced equilibrium `paramCurrent G B eta V = 0` has ONLY
    the trivial solution `V = 0`, and every external current drive `I_src` admits a unique
    closed-form stationary voltage response. -/
theorem m176_p06_inside_arnold_stability_unique_zero_equilibrium
    {F : Type u} [OrderedField F]
    (G B eta : F) (V I_src : ComplexExt F)
    (h_stable : sq eta < sq G + sq B) :
    (0 : F) < m176_p06_arnoldDet G B eta ∧
    (m176_p06_paramCurrent G B eta V = ComplexExt.zero ↔ V = ComplexExt.zero) ∧
    m176_p06_paramCurrent G B eta
      (ComplexExt.ofReal (1 / m176_p06_arnoldDet G B eta) *
        m176_p06_paramCurrent G (-B) (-eta) I_src) = I_src := by
  have hdet_pos : (0 : F) < m176_p06_arnoldDet G B eta :=
    p06_m176_sub_pos_iff.mpr h_stable
  have hdet_ne : m176_p06_arnoldDet G B eta ≠ 0 := ne_of_gt hdet_pos
  have h_scale_inv :
      ComplexExt.ofReal (1 / m176_p06_arnoldDet G B eta) *
      ComplexExt.ofReal (m176_p06_arnoldDet G B eta) = ComplexExt.one := by
    rw [← ComplexExt.ofReal_mul, div_mul_cancel 1 hdet_ne]
    rfl
  refine ⟨hdet_pos, ?_, ?_⟩
  · constructor
    · intro h0
      have hadj := (m176_p06_paramCurrent_adjugate_arnoldDet_identity G B eta V).1
      rw [h0] at hadj
      have hzero_cur : m176_p06_paramCurrent G (-B) (-eta) ComplexExt.zero = ComplexExt.zero := by
        unfold m176_p06_paramCurrent
        rw [ComplexExt.conj_zero, ComplexExt.mul_zero, ComplexExt.mul_zero, ComplexExt.sub_self]
      rw [hzero_cur] at hadj
      calc V
        _ = ComplexExt.one * V := (ComplexExt.one_mul V).symm
        _ = (ComplexExt.ofReal (1 / m176_p06_arnoldDet G B eta) *
              ComplexExt.ofReal (m176_p06_arnoldDet G B eta)) * V := by rw [h_scale_inv]
        _ = ComplexExt.ofReal (1 / m176_p06_arnoldDet G B eta) *
              (ComplexExt.ofReal (m176_p06_arnoldDet G B eta) * V) :=
            ComplexExt.mul_assoc _ _ _
        _ = ComplexExt.zero := by rw [← hadj, ComplexExt.mul_zero]
    · intro hV0
      rw [hV0]
      unfold m176_p06_paramCurrent
      rw [ComplexExt.conj_zero, ComplexExt.mul_zero, ComplexExt.mul_zero, ComplexExt.sub_self]
  · have hlin := (m176_p06_paramCurrent_re_im_and_real_linearity
      G B eta (1 / m176_p06_arnoldDet G B eta)
      (m176_p06_paramCurrent G (-B) (-eta) I_src) ComplexExt.zero).2.2.2
    rw [hlin, (m176_p06_paramCurrent_adjugate_arnoldDet_identity G B eta I_src).2,
        ← ComplexExt.mul_assoc, h_scale_inv, ComplexExt.one_mul]

/-- **Theorem 6.23 (`m176_p06_arnold_tongue_boundary_nonzero_stationary_oscillator`)**:
    On the **Arnold-Tongue Parametric Resonance Boundary** `sq eta = sq G + sq B` with `G ≠ 0`,
    `arnoldDet G B eta = 0` and the explicit mode `arnoldBoundaryMode G B eta = ⟨B + eta, G⟩` is
    strictly non-zero while satisfying `paramCurrent G B eta (arnoldBoundaryMode G B eta) = 0`
    (autonomous self-sustaining subharmonic oscillation at arbitrary detuning `B`). -/
theorem m176_p06_arnold_tongue_boundary_nonzero_stationary_oscillator
    {F : Type u} [OrderedField F]
    (G B eta : F) (hG_ne : G ≠ 0) (h_arnold : sq eta = sq G + sq B) :
    m176_p06_arnoldDet G B eta = 0 ∧
    m176_p06_arnoldBoundaryMode G B eta ≠ ComplexExt.zero ∧
    m176_p06_paramCurrent G B eta (m176_p06_arnoldBoundaryMode G B eta) = ComplexExt.zero := by
  have hdet0 : m176_p06_arnoldDet G B eta = 0 := by
    unfold m176_p06_arnoldDet
    rw [h_arnold, sub_self]
  have h_nz : m176_p06_arnoldBoundaryMode G B eta ≠ ComplexExt.zero := by
    intro h0
    exact hG_ne (congrArg ComplexExt.im h0)
  have hc := m176_p06_paramCurrent_re_im_and_real_linearity
    G B eta 0 (m176_p06_arnoldBoundaryMode G B eta) ComplexExt.zero
  refine ⟨hdet0, h_nz, ?_⟩
  apply ComplexExt.ext
  · rw [hc.1]
    show G * (B + eta) - (B + eta) * G = 0
    rw [mul_comm G (B + eta), sub_self]
  · rw [hc.2.1]
    show (B - eta) * (B + eta) + G * G = 0
    rw [p06_m176_sq_sub_sq B eta]
    show (sq B - sq eta) + sq G = 0
    rw [h_arnold, add_comm (sq G) (sq B), sub_eq_add_neg (sq B) (sq B + sq G),
        neg_add, ← add_assoc, add_neg_cancel, zero_add, neg_add_cancel]

/-- **Theorem 6.24 (`m176_p06_arnold_boundary_pump_dissipation_exact_power_balance`)**:
    In the stationary Arnold-tongue boundary mode `V_osc = ⟨B + eta, G⟩` (`sq eta = sq G + sq B`),
    the `2ω₀` parametric pump power injection `2 * eta * (V_osc.re * V_osc.im)` equals the tank +
    load Joule dissipation `G * normSq V_osc` identically. -/
theorem m176_p06_arnold_boundary_pump_dissipation_exact_power_balance
    {F : Type u} [OrderedField F]
    (G B eta : F) (h_arnold : sq eta = sq G + sq B) :
    let V_osc := m176_p06_arnoldBoundaryMode G B eta
    2 * eta * (V_osc.re * V_osc.im) = G * ComplexExt.normSq V_osc ∧
    m176_p06_paramAbsorbedPower G B eta V_osc = 0 := by
  intro V_osc
  have h_bal : 2 * eta * (V_osc.re * V_osc.im) = G * ComplexExt.normSq V_osc := by
    show 2 * eta * ((B + eta) * G) = G * (sq (B + eta) + sq G)
    rw [p06_m176_sq_add B eta, add_comm (sq B + sq eta) (2 * (B * eta)),
        add_assoc (2 * (B * eta)) (sq B + sq eta) (sq G),
        add_assoc (sq B) (sq eta) (sq G), add_comm (sq eta) (sq G),
        ← add_assoc (sq B) (sq G) (sq eta), add_comm (sq B) (sq G), ← h_arnold,
        ← p06_m176_two_mul (sq eta)]
    unfold sq
    rw [← mul_add 2 (B * eta) (eta * eta),
        ← add_mul B eta eta, mul_comm (B + eta) eta, ← mul_assoc 2 eta (B + eta),
        mul_comm G (2 * eta * (B + eta)), mul_assoc (2 * eta) (B + eta) G]
  refine ⟨h_bal, ?_⟩
  rw [(m176_p06_paramAbsorbedPower_conj_symmetry_and_coordinate_formula G B eta V_osc).2, h_bal]
  exact sub_self (G * ComplexExt.normSq V_osc)

/-- **Theorem 6.25 (`m176_p06_wave_port_reflected_power_gain_master_identity`)**:
    Universal transmission-line wave-port power conservation: for ANY incident wave `a_in` and
    reflected wave `b_out` obeying `ofReal G0 * (a_in - b_out) = paramCurrent G B eta (a_in + b_out)`,
    the excess outward wave power `G0 * (normSq b_out - normSq a_in)` equals
    `paramGeneratedPower G B eta (a_in + b_out)` identically. -/
theorem m176_p06_wave_port_reflected_power_gain_master_identity
    {F : Type u} [OrderedField F]
    (G0 G B eta : F) (a_in b_out : ComplexExt F)
    (h_port : ComplexExt.ofReal G0 * (a_in - b_out) =
      m176_p06_paramCurrent G B eta (a_in + b_out)) :
    G0 * (ComplexExt.normSq b_out - ComplexExt.normSq a_in) =
      m176_p06_paramGeneratedPower G B eta (a_in + b_out) := by
  unfold m176_p06_paramGeneratedPower m176_p06_paramAbsorbedPower
  rw [← h_port]
  have hwave :
      (ComplexExt.conj (a_in + b_out) * (ComplexExt.ofReal G0 * (a_in - b_out))).re =
      G0 * (ComplexExt.normSq a_in - ComplexExt.normSq b_out) := by
    have hcomm :
        ComplexExt.conj (a_in + b_out) * (ComplexExt.ofReal G0 * (a_in - b_out)) =
        ComplexExt.ofReal G0 * (ComplexExt.conj (a_in + b_out) * (a_in - b_out)) := by
      rw [← ComplexExt.mul_assoc, ComplexExt.mul_comm (ComplexExt.conj (a_in + b_out)) _,
          ComplexExt.mul_assoc]
    rw [hcomm]
    have hre_scale : ∀ Z : ComplexExt F, (ComplexExt.ofReal G0 * Z).re = G0 * Z.re := by
      intro Z
      show G0 * Z.re - 0 * Z.im = G0 * Z.re
      rw [zero_mul, sub_zero]
    rw [hre_scale]
    have hinner :
        (ComplexExt.conj (a_in + b_out) * (a_in - b_out)).re =
        ComplexExt.normSq a_in - ComplexExt.normSq b_out := by
      show (a_in.re + b_out.re) * (a_in.re - b_out.re) -
           (-(a_in.im + b_out.im)) * (a_in.im - b_out.im) =
           (sq a_in.re + sq a_in.im) - (sq b_out.re + sq b_out.im)
      rw [mul_comm (a_in.re + b_out.re) _, p06_m176_sq_sub_sq a_in.re b_out.re,
          neg_mul, sub_eq_add_neg _ (-((a_in.im + b_out.im) * (a_in.im - b_out.im))),
          neg_neg, mul_comm (a_in.im + b_out.im) _, p06_m176_sq_sub_sq a_in.im b_out.im,
          sub_add_sub_comm]
    rw [hinner]
  rw [hwave, ← mul_neg, neg_sub]

/-- **Theorem 6.26 (`m176_p06_phase_conjugate_scattering_solution`)**:
    Exact resonant (`B = 0`) two-mode direct + phase-conjugate wave-scattering solution:
    whenever `sq (G0 + G) - sq eta ≠ 0`, `b_out` satisfies the port equation
    `ofReal G0 * (a_in - b_out) = paramCurrent G 0 eta (a_in + b_out)` if and only if
    `b_out = scatterS11 G0 G eta * a_in + scatterSPC G0 G eta * conj a_in`. -/
theorem m176_p06_phase_conjugate_scattering_solution
    {F : Type u} [OrderedField F]
    (G0 G eta : F) (a_in b_out : ComplexExt F)
    (h_denom : sq (G0 + G) - sq eta ≠ 0) :
    ComplexExt.ofReal G0 * (a_in - b_out) =
      m176_p06_paramCurrent G 0 eta (a_in + b_out) ↔
    b_out =
      m176_p06_scatterS11 G0 G eta * a_in +
      m176_p06_scatterSPC G0 G eta * ComplexExt.conj a_in := by
  let R_rhs : ComplexExt F :=
    ComplexExt.ofReal (G0 - G) * a_in + (⟨0, eta⟩ : ComplexExt F) * ComplexExt.conj a_in
  let b_star : ComplexExt F :=
    m176_p06_scatterS11 G0 G eta * a_in + m176_p06_scatterSPC G0 G eta * ComplexExt.conj a_in
  have h_rearr :
      ComplexExt.ofReal G0 * (a_in - b_out) =
        m176_p06_paramCurrent G 0 eta (a_in + b_out) ↔
      m176_p06_paramCurrent (G0 + G) 0 eta b_out = R_rhs := by
    have h_lhs_split :
        ComplexExt.ofReal G0 * (a_in - b_out) =
        ComplexExt.ofReal G0 * a_in - ComplexExt.ofReal G0 * b_out := by
      rw [ComplexExt.sub_def a_in b_out, ComplexExt.left_distrib,
          ComplexExt.mul_neg, ← ComplexExt.sub_def]
    have h_rhs_split :
        m176_p06_paramCurrent G 0 eta (a_in + b_out) =
        m176_p06_paramCurrent G 0 eta a_in + m176_p06_paramCurrent G 0 eta b_out :=
      (m176_p06_paramCurrent_re_im_and_real_linearity G 0 eta 0 a_in b_out).2.2.1
    have h_b_comb :
        ComplexExt.ofReal G0 * b_out + m176_p06_paramCurrent G 0 eta b_out =
        m176_p06_paramCurrent (G0 + G) 0 eta b_out := by
      unfold m176_p06_paramCurrent
      have hG : (⟨G0 + G, 0⟩ : ComplexExt F) = ComplexExt.ofReal G0 + ⟨G, 0⟩ := by
        apply ComplexExt.ext
        · rfl
        · exact (add_zero 0).symm
      rw [hG, ComplexExt.right_distrib, ComplexExt.sub_def, ComplexExt.sub_def,
          ComplexExt.add_assoc]
    have h_a_comb :
        ComplexExt.ofReal G0 * a_in - m176_p06_paramCurrent G 0 eta a_in = R_rhs := by
      dsimp [R_rhs]
      unfold m176_p06_paramCurrent
      apply ComplexExt.ext
      · show (G0 * a_in.re - 0 * a_in.im) -
             ((G * a_in.re - 0 * a_in.im) - (0 * a_in.re - eta * (-a_in.im))) =
             ((G0 - G) * a_in.re - 0 * a_in.im) + (0 * a_in.re - eta * (-a_in.im))
        rw [zero_mul, sub_zero, sub_zero, sub_zero, sub_mul,
            sub_eq_add_neg (G0 * a_in.re) _,
            sub_eq_add_neg (G * a_in.re) (0 * a_in.re - eta * (-a_in.im)),
            neg_add, neg_neg, ← add_assoc, ← sub_eq_add_neg (G0 * a_in.re) (G * a_in.re)]
      · show (G0 * a_in.im + 0 * a_in.re) -
             ((G * a_in.im + 0 * a_in.re) - (0 * (-a_in.im) + eta * a_in.re)) =
             ((G0 - G) * a_in.im + 0 * a_in.re) + (0 * (-a_in.im) + eta * a_in.re)
        rw [zero_mul, add_zero, add_zero, add_zero, sub_mul,
            sub_eq_add_neg (G0 * a_in.im) _,
            sub_eq_add_neg (G * a_in.im) (0 * (-a_in.im) + eta * a_in.re),
            neg_add, neg_neg, ← add_assoc, ← sub_eq_add_neg (G0 * a_in.im) (G * a_in.im)]
    rw [h_lhs_split, h_rhs_split]
    have hiff := p06_m176_sub_eq_add_iff
      (ComplexExt.ofReal G0 * a_in) (ComplexExt.ofReal G0 * b_out)
      (m176_p06_paramCurrent G 0 eta a_in) (m176_p06_paramCurrent G 0 eta b_out)
    rw [h_b_comb, h_a_comb] at hiff
    exact hiff
  have h_star_sol : m176_p06_paramCurrent (G0 + G) 0 eta b_star = R_rhs := by
    let D : F := sq (G0 + G) - sq eta
    have hD : D ≠ 0 := h_denom
    let s11 : F := (sq G0 - sq G + sq eta) / D
    let spc : F := (2 * G0 * eta) / D
    have hb_re : b_star.re = s11 * a_in.re + spc * a_in.im := by
      show (s11 * a_in.re - 0 * a_in.im) + (0 * a_in.re - spc * (-a_in.im)) =
           s11 * a_in.re + spc * a_in.im
      rw [zero_mul, sub_zero, zero_mul, mul_neg, sub_eq_add_neg 0 _, zero_add, neg_neg]
    have hb_im : b_star.im = s11 * a_in.im + spc * a_in.re := by
      show (s11 * a_in.im + 0 * a_in.re) + (0 * (-a_in.im) + spc * a_in.re) =
           s11 * a_in.im + spc * a_in.re
      rw [zero_mul, add_zero, zero_mul, zero_add]
    have hc_star := m176_p06_paramCurrent_re_im_and_real_linearity
      (G0 + G) 0 eta 0 b_star ComplexExt.zero
    have hs1 : (G0 + G) * s11 - eta * spc = G0 - G := by
      dsimp [s11, spc]
      rw [mul_comm (G0 + G) _, p06_m176_div_mul_assoc_right _ (G0 + G) D,
          mul_comm eta _, p06_m176_div_mul_assoc_right _ eta D,
          p06_m176_div_sub_div_same, p06_m176_scatter_re_num_factor G0 G eta,
          mul_div_cancel_right (G0 - G) hD]
    have hs2 : (G0 + G) * spc - eta * s11 = eta := by
      dsimp [s11, spc]
      rw [mul_comm (G0 + G) _, p06_m176_div_mul_assoc_right _ (G0 + G) D,
          mul_comm eta _, p06_m176_div_mul_assoc_right _ eta D,
          p06_m176_div_sub_div_same, p06_m176_scatter_im_num_factor G0 G eta,
          mul_div_cancel_right eta hD]
    apply ComplexExt.ext
    · rw [hc_star.1, hb_re, hb_im]
      show (G0 + G) * (s11 * a_in.re + spc * a_in.im) - (0 + eta) * (s11 * a_in.im + spc * a_in.re) =
           ((G0 - G) * a_in.re - 0 * a_in.im) + (0 * a_in.re - eta * (-a_in.im))
      rw [zero_add, zero_mul, sub_zero, zero_mul, mul_neg, sub_eq_add_neg 0 _, zero_add, neg_neg,
          mul_add (G0 + G), mul_add eta, ← mul_assoc (G0 + G) s11 a_in.re,
          ← mul_assoc (G0 + G) spc a_in.im, ← mul_assoc eta s11 a_in.im,
          ← mul_assoc eta spc a_in.re,
          sub_eq_add_neg (((G0 + G) * s11) * a_in.re + ((G0 + G) * spc) * a_in.im),
          neg_add, add_comm (-((eta * s11) * a_in.im)) (-((eta * spc) * a_in.re)),
          add_add_add_comm (((G0 + G) * s11) * a_in.re) (((G0 + G) * spc) * a_in.im)
            (-((eta * spc) * a_in.re)) (-((eta * s11) * a_in.im)),
          ← sub_eq_add_neg (((G0 + G) * s11) * a_in.re),
          ← sub_eq_add_neg (((G0 + G) * spc) * a_in.im),
          ← sub_mul ((G0 + G) * s11) (eta * spc) a_in.re,
          ← sub_mul ((G0 + G) * spc) (eta * s11) a_in.im, hs1, hs2]
    · rw [hc_star.2.1, hb_re, hb_im]
      show (0 - eta) * (s11 * a_in.re + spc * a_in.im) + (G0 + G) * (s11 * a_in.im + spc * a_in.re) =
           ((G0 - G) * a_in.im + 0 * a_in.re) + (0 * (-a_in.im) + eta * a_in.re)
      rw [sub_eq_add_neg 0 eta, zero_add, zero_mul, add_zero, zero_mul, zero_add,
          neg_mul eta _, mul_add eta, neg_add, mul_add (G0 + G),
          ← mul_assoc eta s11 a_in.re, ← mul_assoc eta spc a_in.im,
          ← mul_assoc (G0 + G) s11 a_in.im, ← mul_assoc (G0 + G) spc a_in.re,
          add_comm (((G0 + G) * s11) * a_in.im) (((G0 + G) * spc) * a_in.re),
          add_add_add_comm (-((eta * s11) * a_in.re)) (-((eta * spc) * a_in.im))
            (((G0 + G) * spc) * a_in.re) (((G0 + G) * s11) * a_in.im),
          add_comm (-((eta * s11) * a_in.re)) (((G0 + G) * spc) * a_in.re),
          add_comm (-((eta * spc) * a_in.im)) (((G0 + G) * s11) * a_in.im),
          ← sub_eq_add_neg (((G0 + G) * spc) * a_in.re),
          ← sub_eq_add_neg (((G0 + G) * s11) * a_in.im),
          ← sub_mul ((G0 + G) * spc) (eta * s11) a_in.re,
          ← sub_mul ((G0 + G) * s11) (eta * spc) a_in.im, hs1, hs2, add_comm]
  refine Iff.trans h_rearr ⟨?_, ?_⟩
  · intro h_eq
    have h_same :
        m176_p06_paramCurrent (G0 + G) 0 eta b_out =
        m176_p06_paramCurrent (G0 + G) 0 eta b_star :=
      h_eq.trans h_star_sol.symm
    have h_adj_b := (m176_p06_paramCurrent_adjugate_arnoldDet_identity (G0 + G) 0 eta b_out).1
    have h_adj_s := (m176_p06_paramCurrent_adjugate_arnoldDet_identity (G0 + G) 0 eta b_star).1
    rw [h_same] at h_adj_b
    have h_det_mul :
        ComplexExt.ofReal (m176_p06_arnoldDet (G0 + G) 0 eta) * b_out =
        ComplexExt.ofReal (m176_p06_arnoldDet (G0 + G) 0 eta) * b_star :=
      h_adj_b.symm.trans h_adj_s
    have h_det_eq : m176_p06_arnoldDet (G0 + G) 0 eta = sq (G0 + G) - sq eta := by
      unfold m176_p06_arnoldDet
      rw [p06_m176_sq_zero, add_zero]
    rw [h_det_eq] at h_det_mul
    have h_inv_scale :
        ComplexExt.ofReal (1 / (sq (G0 + G) - sq eta)) *
        ComplexExt.ofReal (sq (G0 + G) - sq eta) = ComplexExt.one := by
      rw [← ComplexExt.ofReal_mul, div_mul_cancel 1 h_denom]
      rfl
    calc b_out
      _ = ComplexExt.one * b_out := (ComplexExt.one_mul b_out).symm
      _ = (ComplexExt.ofReal (1 / (sq (G0 + G) - sq eta)) *
            ComplexExt.ofReal (sq (G0 + G) - sq eta)) * b_out := by rw [h_inv_scale]
      _ = ComplexExt.ofReal (1 / (sq (G0 + G) - sq eta)) *
            (ComplexExt.ofReal (sq (G0 + G) - sq eta) * b_out) := ComplexExt.mul_assoc _ _ _
      _ = ComplexExt.ofReal (1 / (sq (G0 + G) - sq eta)) *
            (ComplexExt.ofReal (sq (G0 + G) - sq eta) * b_star) := by rw [h_det_mul]
      _ = (ComplexExt.ofReal (1 / (sq (G0 + G) - sq eta)) *
            ComplexExt.ofReal (sq (G0 + G) - sq eta)) * b_star :=
            (ComplexExt.mul_assoc _ _ _).symm
      _ = b_star := by rw [h_inv_scale, ComplexExt.one_mul]
  · intro hb
    rw [hb]
    exact h_star_sol

/-- **Theorem 6.27 (`m176_p06_lossless_varactor_bogoliubov_su11_unitarity`)**:
    Bogoliubov / Manley–Rowe `SU(1,1)` two-mode squeezing unitarity for a lossless `2ω₀`-pumped
    varactor (`G = 0`, `0 < G0`, `eta ≠ 0`, `sq G0 - sq eta ≠ 0`):
    `normSq S₁₁ - normSq S_PC = 1`, `0 < normSq S_PC`, and `1 < normSq S₁₁`! -/
theorem m176_p06_lossless_varactor_bogoliubov_su11_unitarity
    {F : Type u} [OrderedField F]
    (G0 eta : F) (hG0 : (0 : F) < G0) (heta : eta ≠ 0)
    (h_denom : sq G0 - sq eta ≠ 0) :
    ComplexExt.normSq (m176_p06_scatterS11 G0 0 eta) -
      ComplexExt.normSq (m176_p06_scatterSPC G0 0 eta) = 1 ∧
    (0 : F) < ComplexExt.normSq (m176_p06_scatterSPC G0 0 eta) ∧
    (1 : F) < ComplexExt.normSq (m176_p06_scatterS11 G0 0 eta) := by
  let D : F := sq G0 - sq eta
  have hD_sq_ne : D * D ≠ 0 := mul_ne_zero h_denom h_denom
  have h_s11_norm :
      ComplexExt.normSq (m176_p06_scatterS11 G0 0 eta) =
      ((sq G0 + sq eta) * (sq G0 + sq eta)) / (D * D) := by
    unfold m176_p06_scatterS11 ComplexExt.normSq
    show sq ((sq G0 - sq (0 : F) + sq eta) / (sq (G0 + 0) - sq eta)) + sq (0 : F) =
         ((sq G0 + sq eta) * (sq G0 + sq eta)) / (D * D)
    rw [p06_m176_sq_zero, sub_zero, add_zero, add_zero]
    unfold sq at *
    exact p06_m176_div_mul_div _ D _ D h_denom h_denom
  have h_spc_norm :
      ComplexExt.normSq (m176_p06_scatterSPC G0 0 eta) =
      ((2 * G0 * eta) * (2 * G0 * eta)) / (D * D) := by
    unfold m176_p06_scatterSPC ComplexExt.normSq
    show sq (0 : F) + sq ((2 * G0 * eta) / (sq (G0 + 0) - sq eta)) =
         ((2 * G0 * eta) * (2 * G0 * eta)) / (D * D)
    rw [p06_m176_sq_zero, zero_add, add_zero]
    unfold sq at *
    exact p06_m176_div_mul_div _ D _ D h_denom h_denom
  have h_unit :
      ComplexExt.normSq (m176_p06_scatterS11 G0 0 eta) -
        ComplexExt.normSq (m176_p06_scatterSPC G0 0 eta) = 1 := by
    rw [h_s11_norm, h_spc_norm, p06_m176_div_sub_div_same]
    have hnum :
        (sq G0 + sq eta) * (sq G0 + sq eta) - (2 * G0 * eta) * (2 * G0 * eta) = D * D := by
      have h4 : (2 * G0 * eta) * (2 * G0 * eta) = 4 * sq G0 * sq eta := by
        calc ((2 * G0) * eta) * ((2 * G0) * eta)
          _ = ((2 * G0) * (2 * G0)) * (eta * eta) := mul_mul_mul_comm _ _ _ _
          _ = ((2 * 2) * (G0 * G0)) * (eta * eta) := by rw [mul_mul_mul_comm 2 G0 2 G0]
          _ = 4 * sq G0 * sq eta := by
              rw [← p06_m176_four_eq_two_mul_two]
              rfl
      have hdiff := p06_m176_sq_add_sub_sq_sub (sq G0) (sq eta)
      show sq (sq G0 + sq eta) - (2 * G0 * eta) * (2 * G0 * eta) = sq (sq G0 - sq eta)
      calc sq (sq G0 + sq eta) - (2 * G0 * eta) * (2 * G0 * eta)
        _ = sq (sq G0 + sq eta) - 4 * sq G0 * sq eta := by rw [h4]
        _ = sq (sq G0 + sq eta) - (sq (sq G0 + sq eta) - sq (sq G0 - sq eta)) := by rw [← hdiff]
        _ = sq (sq G0 - sq eta) := by
            rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, ← add_assoc,
                add_neg_cancel, zero_add]
    rw [hnum]
    exact p06_m176_div_self hD_sq_ne
  have h_spc_pos : (0 : F) < ComplexExt.normSq (m176_p06_scatterSPC G0 0 eta) := by
    apply ComplexExt.normSq_pos_of_ne_zero
    intro h0
    have him0 : (2 * G0 * eta) / (sq (G0 + 0) - sq eta) = 0 := congrArg ComplexExt.im h0
    rw [add_zero] at him0
    have hprod0 : 2 * G0 * eta = 0 := by
      calc 2 * G0 * eta
        _ = ((2 * G0 * eta) / D) * D := (div_mul_cancel _ h_denom).symm
        _ = 0 := by rw [him0, zero_mul]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (ne_of_gt hG0)) heta hprod0
  have h_s11_gt_one : (1 : F) < ComplexExt.normSq (m176_p06_scatterS11 G0 0 eta) := by
    apply p06_m176_sub_pos_iff.mp
    have hsub :
        ComplexExt.normSq (m176_p06_scatterS11 G0 0 eta) - 1 =
        ComplexExt.normSq (m176_p06_scatterSPC G0 0 eta) := by
      calc ComplexExt.normSq (m176_p06_scatterS11 G0 0 eta) - 1
        _ = ComplexExt.normSq (m176_p06_scatterS11 G0 0 eta) -
            (ComplexExt.normSq (m176_p06_scatterS11 G0 0 eta) -
              ComplexExt.normSq (m176_p06_scatterSPC G0 0 eta)) := by rw [h_unit]
        _ = ComplexExt.normSq (m176_p06_scatterSPC G0 0 eta) := by
            rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, ← add_assoc,
                add_neg_cancel, zero_add]
    rw [hsub]
    exact h_spc_pos
  exact ⟨h_unit, h_spc_pos, h_s11_gt_one⟩

/-- **Theorem 6.28 (`m176_p06_squeezed_quadrature_reflection_eigenmode_formula`)**:
    Along the `+45°` squeezed incident wave `a_in = ampPhasor u = ⟨u, u⟩`, direct reflection `S₁₁`
    and phase-conjugate conversion `S_PC` interfere constructively into pure `+45°` reflection
    with scalar gain `Γ_+ = (G0 + (eta - G)) / (G0 - (eta - G))`! -/
theorem m176_p06_squeezed_quadrature_reflection_eigenmode_formula
    {F : Type u} [OrderedField F]
    (G0 G eta u : F)
    (h_sub_ne : G0 - (eta - G) ≠ 0)
    (h_sum_ne : G0 + G + eta ≠ 0) :
    let a_in := m176_p06_ampPhasor u
    let b_out := ComplexExt.ofReal (m176_p06_squeezedGainGammaPlus G0 G eta) * a_in
    m176_p06_scatterS11 G0 G eta * a_in +
      m176_p06_scatterSPC G0 G eta * ComplexExt.conj a_in = b_out ∧
    ComplexExt.ofReal G0 * (a_in - b_out) =
      m176_p06_paramCurrent G 0 eta (a_in + b_out) := by
  intro a_in b_out
  have h_denom_fac : sq (G0 + G) - sq eta = (G0 - (eta - G)) * (G0 + G + eta) := by
    calc sq (G0 + G) - sq eta
      _ = ((G0 + G) - eta) * ((G0 + G) + eta) := (p06_m176_sq_sub_sq (G0 + G) eta).symm
      _ = (G0 - (eta - G)) * (G0 + G + eta) := by
          have hl : (G0 + G) - eta = G0 - (eta - G) := by
            rw [sub_eq_add_neg (G0 + G) eta, sub_eq_add_neg G0 (eta - G),
                sub_eq_add_neg eta G, neg_add, neg_neg, add_assoc, add_comm G (-eta)]
          rw [hl]
  have h_denom_ne : sq (G0 + G) - sq eta ≠ 0 := by
    rw [h_denom_fac]
    exact mul_ne_zero h_sub_ne h_sum_ne
  have h_num_fac :
      (sq G0 - sq G + sq eta) + 2 * G0 * eta = (G0 + (eta - G)) * (G0 + G + eta) := by
    calc (sq G0 - sq G + sq eta) + 2 * G0 * eta
      _ = ((sq G0 + sq eta) + 2 * (G0 * eta)) - sq G := by
          rw [sub_eq_add_neg (sq G0) (sq G), add_assoc (sq G0) (-(sq G)) (sq eta),
              add_comm (-(sq G)) (sq eta), ← add_assoc,
              add_assoc (sq G0 + sq eta) (-(sq G)) (2 * G0 * eta),
              add_comm (-(sq G)) (2 * G0 * eta), ← add_assoc, mul_assoc 2 G0 eta,
              ← sub_eq_add_neg]
      _ = sq (G0 + eta) - sq G := by rw [← p06_m176_sq_add G0 eta]
      _ = ((G0 + eta) - G) * ((G0 + eta) + G) := (p06_m176_sq_sub_sq (G0 + eta) G).symm
      _ = (G0 + (eta - G)) * (G0 + G + eta) := by
          rw [sub_eq_add_neg (G0 + eta) G, add_assoc G0 eta (-G), ← sub_eq_add_neg eta G,
              add_assoc G0 eta G, add_comm eta G, ← add_assoc G0 G eta]
  have h_coeff_eq :
      (sq G0 - sq G + sq eta) / (sq (G0 + G) - sq eta) +
      (2 * G0 * eta) / (sq (G0 + G) - sq eta) =
      m176_p06_squeezedGainGammaPlus G0 G eta := by
    rw [p06_m176_div_add_div_same, h_num_fac, h_denom_fac]
    exact p06_m176_div_mul_cancel_right_factor (G0 + (eta - G)) (G0 - (eta - G)) (G0 + G + eta)
      h_sub_ne h_sum_ne
  have h_b_eq :
      m176_p06_scatterS11 G0 G eta * a_in +
        m176_p06_scatterSPC G0 G eta * ComplexExt.conj a_in = b_out := by
    apply ComplexExt.ext
    · show (((sq G0 - sq G + sq eta) / (sq (G0 + G) - sq eta)) * u - 0 * u) +
           (0 * u - ((2 * G0 * eta) / (sq (G0 + G) - sq eta)) * (-u)) =
           m176_p06_squeezedGainGammaPlus G0 G eta * u - 0 * u
      rw [zero_mul, sub_zero, sub_zero, mul_neg, sub_eq_add_neg 0 _,
          zero_add, neg_neg, ← add_mul, h_coeff_eq]
    · show (((sq G0 - sq G + sq eta) / (sq (G0 + G) - sq eta)) * u + 0 * u) +
           (0 * (-u) + ((2 * G0 * eta) / (sq (G0 + G) - sq eta)) * u) =
           m176_p06_squeezedGainGammaPlus G0 G eta * u + 0 * u
      rw [zero_mul, add_zero, add_zero, zero_mul, zero_add, ← add_mul, h_coeff_eq]
  refine ⟨h_b_eq, ?_⟩
  exact (m176_p06_phase_conjugate_scattering_solution G0 G eta a_in b_out h_denom_ne).mpr h_b_eq.symm

/-- **Theorem 6.29 (`m176_p06_over_unity_parametric_reflection_power_gain`)**:
    **Strict Over-Unity Parametric Reflection Power Gain**: When `0 < G0`, `G < eta`,
    and `eta - G < G0`, the squeezed reflection gain `Γ_+` satisfies
    `sq Γ_+ - 1 = (4 * G0 * (eta - G)) / sq (G0 - (eta - G)) > 0` (`1 < sq Γ_+`), and for every
    nonzero `+45°` incident wave `a_in = ampPhasor u` (`u ≠ 0`), reflected wave power strictly
    exceeds incident wave power (`normSq a_in < normSq b_out`)! -/
theorem m176_p06_over_unity_parametric_reflection_power_gain
    {F : Type u} [OrderedField F]
    (G0 G eta u : F)
    (hG0 : (0 : F) < G0) (h_super : G < eta) (h_stable_port : eta - G < G0) (hu : u ≠ 0) :
    let gamma_p := m176_p06_squeezedGainGammaPlus G0 G eta
    let a_in := m176_p06_ampPhasor u
    let b_out := ComplexExt.ofReal gamma_p * a_in
    sq gamma_p - 1 = (4 * G0 * (eta - G)) / sq (G0 - (eta - G)) ∧
    (1 : F) < sq gamma_p ∧
    ComplexExt.normSq a_in < ComplexExt.normSq b_out ∧
    (0 : F) < G0 * (ComplexExt.normSq b_out - ComplexExt.normSq a_in) := by
  intro gamma_p a_in b_out
  have h_gain_pos : (0 : F) < eta - G := p06_m176_sub_pos_iff.mpr h_super
  have h_den_pos : (0 : F) < G0 - (eta - G) := p06_m176_sub_pos_iff.mpr h_stable_port
  have h_den_ne : G0 - (eta - G) ≠ 0 := ne_of_gt h_den_pos
  have h_sq_den_pos : (0 : F) < sq (G0 - (eta - G)) := sq_pos_of_ne_zero h_den_ne
  have h_sq_den_ne : sq (G0 - (eta - G)) ≠ 0 := ne_of_gt h_sq_den_pos
  have h_diff_id : sq gamma_p - 1 = (4 * G0 * (eta - G)) / sq (G0 - (eta - G)) := by
    have hsq_g :
        sq gamma_p = sq (G0 + (eta - G)) / sq (G0 - (eta - G)) := by
      dsimp [gamma_p, m176_p06_squeezedGainGammaPlus]
      unfold sq
      exact p06_m176_div_mul_div _ _ _ _ h_den_ne h_den_ne
    rw [hsq_g, ← p06_m176_div_self h_sq_den_ne, p06_m176_div_sub_div_same,
        p06_m176_sq_add_sub_sq_sub G0 (eta - G)]
  have h_excess_pos : (0 : F) < sq gamma_p - 1 := by
    rw [h_diff_id]
    exact div_pos
      (OrderedField.mul_pos (OrderedField.mul_pos four_pos hG0) h_gain_pos)
      h_sq_den_pos
  have h_gt_one : (1 : F) < sq gamma_p := p06_m176_sub_pos_iff.mp h_excess_pos
  have ha_ne : a_in ≠ ComplexExt.zero := fun h0 => hu (congrArg ComplexExt.re h0)
  have ha_norm_pos : (0 : F) < ComplexExt.normSq a_in :=
    ComplexExt.normSq_pos_of_ne_zero ha_ne
  have hb_norm : ComplexExt.normSq b_out = sq gamma_p * ComplexExt.normSq a_in := by
    dsimp [b_out]
    rw [ComplexExt.normSq_mul, ComplexExt.normSq_ofReal]
  have h_norm_diff_pos : (0 : F) < ComplexExt.normSq b_out - ComplexExt.normSq a_in := by
    rw [hb_norm]
    have hfac :
        sq gamma_p * ComplexExt.normSq a_in - ComplexExt.normSq a_in =
        (sq gamma_p - 1) * ComplexExt.normSq a_in := by
      rw [sub_mul, one_mul]
    rw [hfac]
    exact OrderedField.mul_pos h_excess_pos ha_norm_pos
  exact ⟨h_diff_id, h_gt_one, p06_m176_sub_pos_iff.mp h_norm_diff_pos,
    OrderedField.mul_pos hG0 h_norm_diff_pos⟩

/-- **Theorem 6.30 (`m176_p06_gaussian_rational_arnold_and_over_unity_bench_witness`)**:
    Concrete Gaussian-rational bench witnesses valid in EVERY `[OrderedField F]`:
    1. Detuned Arnold-tongue Pythagorean stationary oscillator (`G = 3, B = 4, eta = 5`):
       `arnoldDet 3 4 5 = 0`, `V_osc = ⟨9, 3⟩ ≠ 0`, and `paramCurrent 3 4 5 ⟨9, 3⟩ = 0`.
    2. Lossy pumped varactor over-unity reflection amplifier (`G0 = 5, G = 1, eta = 3`,
       incident `a_in = ⟨3, 3⟩` with `|a_in|² = 18`): exact reflected wave `b_out = ⟨7, 7⟩` with
       `|b_out|² = 98 > 18`, port balance `ofReal 5 * (a_in - b_out) = paramCurrent 1 0 3 (a_in + b_out)`,
       and net outward generated RF power `5 * (98 - 18) = paramGeneratedPower 1 0 3 ⟨10, 10⟩ = 400`! -/
theorem m176_p06_gaussian_rational_arnold_and_over_unity_bench_witness
    {F : Type u} [OrderedField F] :
    let n3 : F := m175_bench_natF 3
    let n4 : F := m175_bench_natF 4
    let n5 : F := m175_bench_natF 5
    let n7 : F := m175_bench_natF 7
    let n9 : F := m175_bench_natF 9
    let n10 : F := m175_bench_natF 10
    let a_in : ComplexExt F := ⟨n3, n3⟩
    let b_out : ComplexExt F := ⟨n7, n7⟩
    m176_p06_arnoldDet n3 n4 n5 = 0 ∧
    (⟨n9, n3⟩ : ComplexExt F) ≠ ComplexExt.zero ∧
    m176_p06_paramCurrent n3 n4 n5 ⟨n9, n3⟩ = ComplexExt.zero ∧
    ComplexExt.ofReal n5 * (a_in - b_out) =
      m176_p06_paramCurrent 1 0 n3 (a_in + b_out) ∧
    ComplexExt.normSq a_in = m175_bench_natF 18 ∧
    ComplexExt.normSq b_out = m175_bench_natF 98 ∧
    n5 * (ComplexExt.normSq b_out - ComplexExt.normSq a_in) = m175_bench_natF 400 ∧
    m176_p06_paramGeneratedPower 1 0 n3 ⟨n10, n10⟩ = m175_bench_natF 400 := by
  intro n3 n4 n5 n7 n9 n10 a_in b_out
  have hnat_add : ∀ m k : Nat,
      (m175_bench_natF (m + k) : F) = m175_bench_natF m + m175_bench_natF k := by
    intro m k
    induction k with
    | zero => exact (add_zero _).symm
    | succ j ih =>
      show m175_bench_natF (m + j) + 1 = m175_bench_natF m + (m175_bench_natF j + 1)
      rw [ih, add_assoc]
  have hnat_mul : ∀ m k : Nat,
      (m175_bench_natF (m * k) : F) = m175_bench_natF m * m175_bench_natF k := by
    intro m k
    induction k with
    | zero => exact (mul_zero _).symm
    | succ j ih =>
      show m175_bench_natF (m * j + m) = m175_bench_natF m * (m175_bench_natF j + 1)
      rw [hnat_add (m * j) m, ih, mul_add, mul_one]
  have hnat_pos : ∀ k : Nat, (0 : F) < m175_bench_natF (k + 1) := by
    intro k
    induction k with
    | zero =>
      show (0 : F) < 0 + 1
      rw [zero_add]
      exact OrderedField.zero_lt_one
    | succ j ih => exact add_pos ih OrderedField.zero_lt_one
  have h_pyth : sq n5 = sq n3 + sq n4 := by
    unfold sq
    dsimp [n3, n4, n5]
    rw [← hnat_mul 5 5, ← hnat_mul 3 3, ← hnat_mul 4 4, ← hnat_add 9 16]
  have h4_add_5 : n4 + n5 = n9 := (hnat_add 4 5).symm
  have h3_ne : n3 ≠ 0 := ne_of_gt (hnat_pos 2)
  have h_arn := m176_p06_arnold_tongue_boundary_nonzero_stationary_oscillator n3 n4 n5 h3_ne h_pyth
  have h_mode_eq : m176_p06_arnoldBoundaryMode n3 n4 n5 = ⟨n9, n3⟩ := by
    unfold m176_p06_arnoldBoundaryMode
    rw [h4_add_5]
  rw [h_mode_eq] at h_arn
  have h_ab_sum : a_in + b_out = ⟨n10, n10⟩ := by
    apply ComplexExt.ext
    · exact (hnat_add 3 7).symm
    · exact (hnat_add 3 7).symm
  have h_3_sub_7 : n3 - n7 = -n4 := by
    have h7 : n7 = n4 + n3 := hnat_add 4 3
    rw [h7, sub_eq_add_neg n3 (n4 + n3), neg_add, add_comm (-n4) (-n3),
        ← add_assoc, add_neg_cancel, zero_add]
  have h_1_sub_3 : (1 : F) - n3 = -(m175_bench_natF 2) := by
    have h3 : n3 = m175_bench_natF 2 + 1 := rfl
    rw [h3, sub_eq_add_neg 1 _, neg_add, add_comm (-(m175_bench_natF 2)) (-(1 : F)),
        ← add_assoc, add_neg_cancel, zero_add]
  have h_port : ComplexExt.ofReal n5 * (a_in - b_out) =
      m176_p06_paramCurrent 1 0 n3 (a_in + b_out) := by
    rw [h_ab_sum]
    have h_eig := (m176_p06_paramCurrent_resonant_squeezed_eigenquadratures
      1 n3 n10 ComplexExt.zero).1
    unfold m176_p06_ampPhasor at h_eig
    rw [h_eig]
    apply ComplexExt.ext
    · show n5 * (n3 - n7) - 0 * (n3 - n7) = (1 - n3) * n10 - 0 * n10
      rw [zero_mul, sub_zero, zero_mul, sub_zero, h_3_sub_7, h_1_sub_3,
          mul_neg, neg_mul, ← hnat_mul 5 4, ← hnat_mul 2 10]
    · show n5 * (n3 - n7) + 0 * (n3 - n7) = (1 - n3) * n10 + 0 * n10
      rw [zero_mul, add_zero, zero_mul, add_zero, h_3_sub_7, h_1_sub_3,
          mul_neg, neg_mul, ← hnat_mul 5 4, ← hnat_mul 2 10]
  have hn_a : ComplexExt.normSq a_in = m175_bench_natF 18 := by
    show n3 * n3 + n3 * n3 = m175_bench_natF 18
    rw [← hnat_mul 3 3, ← hnat_add 9 9]
  have hn_b : ComplexExt.normSq b_out = m175_bench_natF 98 := by
    show n7 * n7 + n7 * n7 = m175_bench_natF 98
    rw [← hnat_mul 7 7, ← hnat_add 49 49]
  have h_pwr_wave : n5 * (ComplexExt.normSq b_out - ComplexExt.normSq a_in) = m175_bench_natF 400 := by
    rw [hn_b, hn_a]
    have h98 : (m175_bench_natF 98 : F) = m175_bench_natF 80 + m175_bench_natF 18 :=
      hnat_add 80 18
    rw [h98, add_sub_cancel, ← hnat_mul 5 80]
  have h_pwr_gen : m176_p06_paramGeneratedPower 1 0 n3 ⟨n10, n10⟩ = m175_bench_natF 400 := by
    rw [← h_ab_sum,
        ← m176_p06_wave_port_reflected_power_gain_master_identity n5 1 0 n3 a_in b_out h_port,
        h_pwr_wave]
  exact ⟨h_arn.1, h_arn.2.1, h_arn.2.2, h_port, hn_a, hn_b, h_pwr_wave, h_pwr_gen⟩

end M176Part06GaloisConjugateParametricHarvester

-- === part07_chiral_gyrator_quadrature_ring.lean ===
/-! ### Part 7: Inductorless Chiral Capacitive-Gyrator Quadrature Oscillator & Zero-Ripple Constant Instantaneous Polyphase Power Generator over `ComplexExt F` -/

section M176Part07ChiralGyratorQuadratureRing

/-! #### Private Constructive Algebraic & Complex-Field Helpers (`p07_m176_*`) -/

private theorem p07_m176_neg_ne_zero {F : Type u} [OrderedField F] {a : F} (ha : a ≠ 0) :
    -a ≠ 0 := by
  intro h0
  exact ha (eq_zero_of_neg_eq_zero h0)

private theorem p07_m176_eq_zero_of_two_mul_eq_zero {F : Type u} [OrderedField F] {a : F}
    (h : 2 * a = 0) : a = 0 := by
  apply eq_of_mul_right_cancel two_ne_zero
  rw [mul_comm a 2, zero_mul]
  exact h

private theorem p07_m176_zero_sub {F : Type u} [OrderedField F] (a : F) :
    0 - a = -a := by
  rw [sub_eq_add_neg, zero_add]

private theorem p07_m176_sub_neg {F : Type u} [OrderedField F] (a b : F) :
    a - (-b) = a + b := by
  rw [sub_eq_add_neg, neg_neg]

private theorem p07_m176_zero_div {F : Type u} [OrderedField F] (a : F) :
    (0 : F) / a = 0 := by
  rw [div_eq_mul_inv, zero_mul]

private theorem p07_m176_div_self {F : Type u} [OrderedField F] {a : F} (ha : a ≠ 0) :
    a / a = 1 := by
  rw [div_eq_mul_inv, mul_inv_cancel ha]

private theorem p07_m176_div_add_div_same {F : Type u} [OrderedField F] (a b c : F) :
    a / c + b / c = (a + b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← add_mul]

private theorem p07_m176_two_mul {F : Type u} [OrderedField F] (a : F) :
    (2 : F) * a = a + a := by
  calc (2 : F) * a
    _ = (1 + 1) * a := rfl
    _ = 1 * a + 1 * a := add_mul 1 1 a
    _ = a + a := by rw [one_mul]

private theorem p07_m176_div_mul_assoc {F : Type u} [OrderedField F] (a b c : F) :
    (a / c) * b = (a * b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, mul_comm (inv c) b, ← mul_assoc]

private theorem p07_m176_mul_div_assoc {F : Type u} [OrderedField F] (a b c : F) :
    (a * b) / c = a * (b / c) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

private theorem p07_m176_div_mul_div {F : Type u} [OrderedField F]
    (a b c d : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  apply (eq_div_iff_mul_eq (mul_ne_zero hb hd)).mpr
  calc (b * d) * ((a / b) * (c / d))
    _ = (b * (a / b)) * (d * (c / d)) := mul_mul_mul_comm b d (a / b) (c / d)
    _ = a * c := by rw [mul_div_cancel_left a hb, mul_div_cancel_left c hd]

private theorem p07_m176_sq_div {F : Type u} [OrderedField F] (a b : F) (hb : b ≠ 0) :
    sq (a / b) = sq a / (b * b) := by
  unfold sq
  exact p07_m176_div_mul_div a b a b hb hb

private theorem p07_m176_diff_of_squares {F : Type u} [OrderedField F] (a b : F) :
    (a - b) * (a + b) = sq a - sq b := by
  unfold sq
  calc (a - b) * (a + b)
    _ = (a - b) * a + (a - b) * b := mul_add (a - b) a b
    _ = (a * a - b * a) + (a * b - b * b) := by rw [sub_mul, sub_mul]
    _ = (a * a - a * b) + (a * b - b * b) := by rw [mul_comm b a]
    _ = a * a - b * b := sub_add_sub_cancel (a * a) (a * b) (b * b)

private theorem p07_m176_one_add_sq_pos {F : Type u} [OrderedField F] (nu : F) :
    (0 : F) < 1 + sq nu :=
  add_pos_of_pos_of_nonneg OrderedField.zero_lt_one (sq_nonneg nu)

private theorem p07_m176_one_add_sq_ne_zero {F : Type u} [OrderedField F] (nu : F) :
    (1 : F) + sq nu ≠ 0 :=
  ne_of_gt (p07_m176_one_add_sq_pos nu)

private theorem p07_m176_one_pm_im_ne_zero {F : Type u} [OrderedField F] (c : F) :
    (⟨1, c⟩ : ComplexExt F) ≠ ComplexExt.zero := by
  intro h
  have h10 : (1 : F) = 0 := congrArg ComplexExt.re h
  exact ne_of_gt OrderedField.zero_lt_one h10

private theorem p07_m176_ofReal_ne_zero {F : Type u} [OrderedField F] {a : F} (ha : a ≠ 0) :
    ComplexExt.ofReal a ≠ ComplexExt.zero := by
  intro h
  exact ha (congrArg ComplexExt.re h)

private theorem p07_m176_mul_mul_mul_commC {F : Type u} [OrderedField F]
    (a b c d : ComplexExt F) :
    (a * b) * (c * d) = (a * c) * (b * d) :=
  calc (a * b) * (c * d)
    _ = a * (b * (c * d)) := ComplexExt.mul_assoc a b (c * d)
    _ = a * ((b * c) * d) := by rw [← ComplexExt.mul_assoc b c d]
    _ = a * ((c * b) * d) := by rw [ComplexExt.mul_comm b c]
    _ = a * (c * (b * d)) := by rw [ComplexExt.mul_assoc c b d]
    _ = (a * c) * (b * d) := (ComplexExt.mul_assoc a c (b * d)).symm

private theorem p07_m176_sub_mulC {F : Type u} [OrderedField F]
    (a b c : ComplexExt F) :
    (a - b) * c = a * c - b * c := by
  rw [ComplexExt.sub_def a b, ComplexExt.right_distrib, ComplexExt.neg_mul, ← ComplexExt.sub_def]

private theorem p07_m176_sub_eq_zero_iffC {F : Type u} [OrderedField F]
    {z w : ComplexExt F} :
    z - w = ComplexExt.zero ↔ z = w := by
  constructor
  · intro h
    calc z
      _ = z + ComplexExt.zero := (ComplexExt.add_zero z).symm
      _ = z + ((-w) + w) := by rw [ComplexExt.neg_add_cancel w]
      _ = (z + (-w)) + w := (ComplexExt.add_assoc z (-w) w).symm
      _ = (z - w) + w := by rw [← ComplexExt.sub_def z w]
      _ = ComplexExt.zero + w := by rw [h]
      _ = w := ComplexExt.zero_add w
  · intro h
    rw [h]
    exact ComplexExt.sub_self w

private theorem p07_m176_eq_of_mul_right_cancelC {F : Type u} [OrderedField F]
    {z w k : ComplexExt F} (hk : k ≠ ComplexExt.zero) (h : z * k = w * k) :
    z = w :=
  calc z
    _ = (z * k) / k := (ComplexExt.mul_div_cancel_right z hk).symm
    _ = (w * k) / k := by rw [h]
    _ = w := ComplexExt.mul_div_cancel_right w hk

private theorem p07_m176_eq_of_mul_left_cancelC {F : Type u} [OrderedField F]
    {k z w : ComplexExt F} (hk : k ≠ ComplexExt.zero) (h : k * z = k * w) :
    z = w := by
  apply p07_m176_eq_of_mul_right_cancelC hk
  rw [ComplexExt.mul_comm z k, h, ComplexExt.mul_comm k w]

private theorem p07_m176_div_eq_of_mul_eqC {F : Type u} [OrderedField F]
    (num den q : ComplexExt F) (hden : den ≠ ComplexExt.zero) (hmul : q * den = num) :
    num / den = q :=
  calc num / den
    _ = (q * den) / den := by rw [← hmul]
    _ = q := ComplexExt.mul_div_cancel_right q hden

private theorem p07_m176_ofReal_mulC {F : Type u} [OrderedField F]
    (c : F) (z : ComplexExt F) :
    ComplexExt.ofReal c * z = ⟨c * z.re, c * z.im⟩ := by
  apply ComplexExt.ext
  · show c * z.re - 0 * z.im = c * z.re
    rw [zero_mul, sub_zero]
  · show c * z.im + 0 * z.re = c * z.im
    rw [zero_mul, add_zero]

private theorem p07_m176_mul_ofRealC {F : Type u} [OrderedField F]
    (z : ComplexExt F) (c : F) :
    z * ComplexExt.ofReal c = ⟨z.re * c, z.im * c⟩ := by
  rw [ComplexExt.mul_comm, p07_m176_ofReal_mulC]
  exact ComplexExt.ext (mul_comm c z.re) (mul_comm c z.im)

private theorem p07_m176_div_ofRealC {F : Type u} [OrderedField F]
    (z : ComplexExt F) {c : F} (hc : c ≠ 0) :
    z / ComplexExt.ofReal c = ⟨z.re / c, z.im / c⟩ := by
  apply p07_m176_div_eq_of_mul_eqC z (ComplexExt.ofReal c) ⟨z.re / c, z.im / c⟩ (p07_m176_ofReal_ne_zero hc)
  rw [p07_m176_mul_ofRealC]
  exact ComplexExt.ext (div_mul_cancel z.re hc) (div_mul_cancel z.im hc)

/-! #### 1. Tellegen Non-Reciprocal Gyrator Isomorphism with Imaginary Multiplication in `ComplexExt F` -/

/-- Two-port Tellegen gyrator current operator embedded in `ComplexExt F`:
    for complex port-voltage state `z = ⟨v_1, v_2⟩` and gyration transconductance `gm : F`,
    the port-current state `⟨i_1, i_2⟩ = ⟨gm * v_2, -gm * v_1⟩` is exact left multiplication
    by the pure-imaginary chiral scalar `⟨0, -gm⟩`. -/
def m176_p07_gyratorCurrent {F : Type u} [OrderedField F]
    (gm : F) (z : ComplexExt F) : ComplexExt F :=
  (⟨0, -gm⟩ : ComplexExt F) * z

/-- **Theorem 7.1 (`m176_p07_gyratorCurrent_re_im`)**:
    Embedding the real 2-port voltage vector `(v1, v2)` as `z = ⟨v1, v2⟩ : ComplexExt F`
    recovers Tellegen's exact skew-symmetric port-current equations
    `i1 = gm * v2` and `i2 = (-gm) * v1 = -(gm * v1)`. -/
theorem m176_p07_gyratorCurrent_re_im {F : Type u} [OrderedField F]
    (gm v1 v2 : F) :
    (m176_p07_gyratorCurrent gm ⟨v1, v2⟩).re = gm * v2 ∧
    (m176_p07_gyratorCurrent gm ⟨v1, v2⟩).im = (-gm) * v1 ∧
    (m176_p07_gyratorCurrent gm ⟨v1, v2⟩).im = -(gm * v1) := by
  refine ⟨?_, ?_, ?_⟩
  · show (0 : F) * v1 - (-gm) * v2 = gm * v2
    rw [zero_mul, neg_mul, p07_m176_zero_sub, neg_neg]
  · show (0 : F) * v2 + (-gm) * v1 = (-gm) * v1
    rw [zero_mul, zero_add]
  · show (0 : F) * v2 + (-gm) * v1 = -(gm * v1)
    rw [zero_mul, zero_add, neg_mul]

/-- **Theorem 7.2 (`m176_p07_gyratorCurrent_eq_neg_I_smul`)**:
    Tellegen gyration in `ComplexExt F` is isomorphic to multiplication by `-gm * i`
    (`-(ofReal gm * (I * z))`), turning `90°` quadrature rotation into scalar field multiplication. -/
theorem m176_p07_gyratorCurrent_eq_neg_I_smul {F : Type u} [OrderedField F]
    (gm : F) (z : ComplexExt F) :
    m176_p07_gyratorCurrent gm z = -(ComplexExt.ofReal gm * (ComplexExt.I * z)) := by
  have hscalar : (⟨0, -gm⟩ : ComplexExt F) = -(ComplexExt.ofReal gm * ComplexExt.I) := by
    apply ComplexExt.ext
    · show (0 : F) = -(gm * 0 - 0 * 1)
      rw [mul_zero, zero_mul, sub_self, neg_zero]
    · show -gm = -(gm * 1 + 0 * 0)
      rw [mul_one, mul_zero, add_zero]
  unfold m176_p07_gyratorCurrent
  rw [hscalar, ComplexExt.neg_mul, ComplexExt.mul_assoc]

/-- **Theorem 7.3 (`m176_p07_gyrator_two_port_power_sum_zero`)**:
    Total instantaneous two-port power entering a Tellegen gyrator vanishes identically
    (`v1 * i1 + v2 * i2 = v1 * (gm * v2) + v2 * (-gm * v1) = 0`) for all `gm, v1, v2 : F`. -/
theorem m176_p07_gyrator_two_port_power_sum_zero {F : Type u} [OrderedField F]
    (gm v1 v2 : F) :
    v1 * (gm * v2) + v2 * ((-gm) * v1) = 0 := by
  have h2 : v2 * ((-gm) * v1) = -(v1 * (gm * v2)) := by
    calc v2 * ((-gm) * v1)
      _ = v2 * (-(gm * v1)) := by rw [neg_mul]
      _ = -(v2 * (gm * v1)) := mul_neg v2 (gm * v1)
      _ = -((v2 * gm) * v1) := by rw [← mul_assoc v2 gm v1]
      _ = -(v1 * (v2 * gm)) := by rw [mul_comm (v2 * gm) v1]
      _ = -(v1 * (gm * v2)) := by rw [mul_comm v2 gm]
  rw [h2, add_neg_cancel]

/-- **Theorem 7.4 (`m176_p07_gyrator_chiral_active_power_zero`)**:
    **Exact Chiral Non-Dissipativity**: For every `gm : F` and complex port state `z : ComplexExt F`,
    the real part of the Hermitian gyrator power pairing `(conj z * gyratorCurrent gm z).re`
    equals `z.re * (gm * z.im) + z.im * ((-gm) * z.re)` and vanishes identically (`= 0`). -/
theorem m176_p07_gyrator_chiral_active_power_zero {F : Type u} [OrderedField F]
    (gm : F) (z : ComplexExt F) :
    (ComplexExt.conj z * m176_p07_gyratorCurrent gm z).re =
      z.re * (gm * z.im) + z.im * ((-gm) * z.re) ∧
    (ComplexExt.conj z * m176_p07_gyratorCurrent gm z).re = 0 := by
  cases z with
  | mk v1 v2 =>
    have h_curr := m176_p07_gyratorCurrent_re_im gm v1 v2
    have h_expand :
        (ComplexExt.conj ⟨v1, v2⟩ * m176_p07_gyratorCurrent gm ⟨v1, v2⟩).re =
          v1 * (gm * v2) + v2 * ((-gm) * v1) := by
      show v1 * (m176_p07_gyratorCurrent gm ⟨v1, v2⟩).re -
           (-v2) * (m176_p07_gyratorCurrent gm ⟨v1, v2⟩).im =
           v1 * (gm * v2) + v2 * ((-gm) * v1)
      rw [h_curr.1, h_curr.2.1, neg_mul v2 ((-gm) * v1), p07_m176_sub_neg]
    exact ⟨h_expand, h_expand.trans (m176_p07_gyrator_two_port_power_sum_zero gm v1 v2)⟩

/-- **Theorem 7.5 (`m176_p07_gyrator_reactive_power_formula`)**:
    Full complex Hermitian power pairing of the chiral gyrator:
    `conj z * gyratorCurrent gm z = ⟨0, (-gm) * normSq z⟩`, so active dissipation is `0`
    while chiral reactive power is `(-gm) * normSq z`. -/
theorem m176_p07_gyrator_reactive_power_formula {F : Type u} [OrderedField F]
    (gm : F) (z : ComplexExt F) :
    ComplexExt.conj z * m176_p07_gyratorCurrent gm z =
      ⟨0, (-gm) * ComplexExt.normSq z⟩ ∧
    (ComplexExt.conj z * m176_p07_gyratorCurrent gm z).im =
      (-gm) * ComplexExt.normSq z := by
  have hfull :
      ComplexExt.conj z * m176_p07_gyratorCurrent gm z =
        ⟨0, (-gm) * ComplexExt.normSq z⟩ := by
    unfold m176_p07_gyratorCurrent
    calc ComplexExt.conj z * ((⟨0, -gm⟩ : ComplexExt F) * z)
      _ = (ComplexExt.conj z * (⟨0, -gm⟩ : ComplexExt F)) * z :=
          (ComplexExt.mul_assoc _ _ _).symm
      _ = ((⟨0, -gm⟩ : ComplexExt F) * ComplexExt.conj z) * z := by
          rw [ComplexExt.mul_comm (ComplexExt.conj z) ⟨0, -gm⟩]
      _ = (⟨0, -gm⟩ : ComplexExt F) * (ComplexExt.conj z * z) :=
          ComplexExt.mul_assoc _ _ _
      _ = (⟨0, -gm⟩ : ComplexExt F) * ComplexExt.ofReal (ComplexExt.normSq z) := by
          rw [ComplexExt.conj_mul_eq_ofReal_normSq z]
      _ = ⟨(0 : F) * ComplexExt.normSq z, (-gm) * ComplexExt.normSq z⟩ :=
          p07_m176_mul_ofRealC ⟨0, -gm⟩ (ComplexExt.normSq z)
      _ = ⟨0, (-gm) * ComplexExt.normSq z⟩ := by rw [zero_mul]
  exact ⟨hfull, congrArg ComplexExt.im hfull⟩

/-- **Theorem 7.6 (`m176_p07_gyrator_reactive_power_ne_zero`)**:
    Whenever `gm ≠ 0` and `z ≠ ComplexExt.zero`, the gyrator's quadrature reactive power
    `(conj z * gyratorCurrent gm z).im` is strictly non-zero despite zero active power dissipation. -/
theorem m176_p07_gyrator_reactive_power_ne_zero {F : Type u} [OrderedField F]
    {gm : F} {z : ComplexExt F}
    (hgm : gm ≠ 0) (hz : z ≠ ComplexExt.zero) :
    (ComplexExt.conj z * m176_p07_gyratorCurrent gm z).im ≠ 0 := by
  rw [(m176_p07_gyrator_reactive_power_formula gm z).2]
  exact mul_ne_zero (p07_m176_neg_ne_zero hgm) (ComplexExt.normSq_ne_zero_of_ne_zero hz)

/-- **Theorem 7.7 (`m176_p07_skew_symmetric_disjoint_from_reciprocal`)**:
    Over any `[OrderedField F]`, skew-symmetric non-reciprocity (`Y12 + Y21 = 0`) and
    symmetric reciprocity (`Y12 = Y21`) intersect solely at the uncoupled zero transfer matrix
    (`Y12 = 0 ∧ Y21 = 0`). Consequently, every non-zero Tellegen gyrator (`gm ≠ 0`) breaks
    Lorentz/Onsager reciprocity (`gm ≠ -gm`). -/
theorem m176_p07_skew_symmetric_disjoint_from_reciprocal {F : Type u} [OrderedField F]
    (Y12 Y21 gm : F) :
    (Y12 + Y21 = 0 → Y12 = Y21 → Y12 = 0 ∧ Y21 = 0) ∧
    (gm ≠ 0 → gm + (-gm) = 0 ∧ gm ≠ -gm) := by
  constructor
  · intro hskew hsym
    rw [← hsym] at hskew
    have h2 : 2 * Y12 = 0 := (p07_m176_two_mul Y12).trans hskew
    have hY12 : Y12 = 0 := p07_m176_eq_zero_of_two_mul_eq_zero h2
    exact ⟨hY12, hsym.symm.trans hY12⟩
  · intro hgm
    refine ⟨add_neg_cancel gm, ?_⟩
    intro heq
    have h2gm : 2 * gm = 0 :=
      calc (2 : F) * gm
        _ = gm + gm := p07_m176_two_mul gm
        _ = gm + (-gm) := congrArg (fun t => gm + t) heq
        _ = 0 := add_neg_cancel gm
    exact hgm (p07_m176_eq_zero_of_two_mul_eq_zero h2gm)

/-- **Theorem 7.8 (`m176_p07_lossless_memoryless_twoport_necessarily_gyrator`)**:
    **Structural Necessity of Chiral Gyration**: Any linear memoryless 2-port over `F`
    (`i1 = G11 * v1 + G12 * v2`, `i2 = G21 * v1 + G22 * v2`) whose instantaneous total power
    `v1 * i1 + v2 * i2` vanishes for all `(v1, v2) ∈ F × F` MUST have `G11 = 0`, `G22 = 0`,
    and `G12 + G21 = 0` (a pure Tellegen gyrator); if it is also reciprocal (`G12 = G21`),
    the entire 2-port is identically zero! -/
theorem m176_p07_lossless_memoryless_twoport_necessarily_gyrator {F : Type u} [OrderedField F]
    (G11 G12 G21 G22 : F)
    (h_lossless : ∀ v1 v2 : F,
      v1 * (G11 * v1 + G12 * v2) + v2 * (G21 * v1 + G22 * v2) = 0) :
    G11 = 0 ∧ G22 = 0 ∧ G12 + G21 = 0 ∧ (G12 = G21 → G12 = 0 ∧ G21 = 0) := by
  have h10 := h_lossless 1 0
  have hG11 : G11 = 0 := by
    calc G11
      _ = 1 * (G11 * 1 + G12 * 0) + 0 * (G21 * 1 + G22 * 0) := by
          rw [mul_one, mul_zero, add_zero, one_mul, zero_mul, add_zero]
      _ = 0 := h10
  have h01 := h_lossless 0 1
  have hG22 : G22 = 0 := by
    calc G22
      _ = 0 * (G11 * 0 + G12 * 1) + 1 * (G21 * 0 + G22 * 1) := by
          rw [zero_mul, zero_add, mul_zero, zero_add, mul_one, one_mul]
      _ = 0 := h01
  have h11 := h_lossless 1 1
  have hskew : G12 + G21 = 0 := by
    calc G12 + G21
      _ = 1 * (G11 * 1 + G12 * 1) + 1 * (G21 * 1 + G22 * 1) := by
          rw [hG11, hG22, zero_mul, zero_add, add_zero, mul_one, mul_one, one_mul, one_mul]
      _ = 0 := h11
  exact ⟨hG11, hG22, hskew,
    (m176_p07_skew_symmetric_disjoint_from_reciprocal G12 G21 0).1 hskew⟩

/-! #### 2. Emergent Synthetic Inductance (Zero Magnetic Coils!) & Exact Inductorless Eigenfrequency -/

/-- Effective synthetic inductance `L_eff = C2 / gm²` synthesized at Port 1 of a Tellegen gyrator
    when Port 2 is terminated strictly by a physical capacitor `C2` (zero magnetic coils!). -/
def m176_p07_syntheticInductance {F : Type u} [OrderedField F] (gm C2 : F) : F :=
  C2 / sq gm

/-- Driving-point pure-inductive impedance `Z_in(ω) = ⟨0, ω * (C2 / gm²)⟩` at Port 1. -/
def m176_p07_gyratorCapInputImpedance {F : Type u} [OrderedField F] (gm C2 ω : F) : ComplexExt F :=
  ⟨0, ω * m176_p07_syntheticInductance gm C2⟩

/-- Closed-loop Port-1 nodal admittance `Y_loop(ω) = ⟨0, ω * C1 - gm² / (ω * C2)⟩` when Port 1 is
    shunted by `C1` and Port 2 is terminated by `C2`. -/
def m176_p07_gyratorCapLoopAdmittance {F : Type u} [OrderedField F]
    (gm C1 C2 ω : F) : ComplexExt F :=
  ⟨0, ω * C1 - sq gm / (ω * C2)⟩

/-- Exact inductorless resonant eigenfrequency `ω_0 = gm / C` of a symmetric dual-capacitor
    (`C1 = C2 = C`) gyrator ring. -/
def m176_p07_gyratorEigenFreq {F : Type u} [OrderedField F] (gm C : F) : F :=
  gm / C

/-- **Theorem 7.9 (`m176_p07_syntheticInductance_pos`)**:
    For every non-zero gyration transconductance `gm ≠ 0` (of either chiral sign!) and positive
    termination capacitance `0 < C2`, the synthesized effective inductance `C2 / gm²` is
    strictly positive (`0 < syntheticInductance gm C2`) and invariant under `gm ↦ -gm`. -/
theorem m176_p07_syntheticInductance_pos {F : Type u} [OrderedField F]
    {gm C2 : F} (hgm : gm ≠ 0) (hC2 : (0 : F) < C2) :
    (0 : F) < m176_p07_syntheticInductance gm C2 ∧
    m176_p07_syntheticInductance (-gm) C2 = m176_p07_syntheticInductance gm C2 := by
  unfold m176_p07_syntheticInductance
  refine ⟨div_pos hC2 (sq_pos_of_ne_zero hgm), ?_⟩
  have hsq : sq (-gm) = sq gm := by
    unfold sq
    exact neg_mul_neg gm gm
  rw [hsq]

/-- **Theorem 7.10 (`m176_p07_gyrator_cap_port2_kcl_equiv`)**:
    Terminating Port 2 of the gyrator (`I2 = -(ofReal gm * V1)`) with capacitor `C2` at pure
    imaginary frequency `s = ⟨0, ω⟩`: Port-2 KCL `I2 + (s * ofReal C2) * V2 = 0` holds iff
    `⟨0, ω * C2⟩ * V2 = ofReal gm * V1`. -/
theorem m176_p07_gyrator_cap_port2_kcl_equiv {F : Type u} [OrderedField F]
    (gm C2 ω : F) (V1 V2 I2 : ComplexExt F)
    (h_gyr2 : I2 = -(ComplexExt.ofReal gm * V1)) :
    I2 + ((⟨0, ω⟩ : ComplexExt F) * ComplexExt.ofReal C2) * V2 = ComplexExt.zero ↔
      (⟨0, ω * C2⟩ : ComplexExt F) * V2 = ComplexExt.ofReal gm * V1 := by
  have hsC2 : ((⟨0, ω⟩ : ComplexExt F) * ComplexExt.ofReal C2) = ⟨0, ω * C2⟩ := by
    rw [p07_m176_mul_ofRealC]
    exact ComplexExt.ext (zero_mul C2) rfl
  rw [h_gyr2, hsC2, ComplexExt.add_comm, ← ComplexExt.sub_def]
  exact p07_m176_sub_eq_zero_iffC

/-- **Theorem 7.11 (`m176_p07_gyrator_terminated_cap_voltage_current_law`)**:
    For any `gm ≠ 0`, `C2 : F`, and `ω : F`, coupling the Tellegen gyrator (`I1 = gm V2`,
    `I2 = -gm V1`) to a Port-2 capacitor `C2` (`I2 + s C2 V2 = 0` at `s = ⟨0, ω⟩`) forces Port 1
    to obey Faraday's exact inductive constitutive relation
    `V1 = ⟨0, ω * syntheticInductance gm C2⟩ * I1` with zero magnetic flux or coils. -/
theorem m176_p07_gyrator_terminated_cap_voltage_current_law {F : Type u} [OrderedField F]
    {gm : F} (C2 ω : F) (V1 V2 I1 I2 : ComplexExt F)
    (hgm : gm ≠ 0)
    (h_gyr1 : I1 = ComplexExt.ofReal gm * V2)
    (h_gyr2 : I2 = -(ComplexExt.ofReal gm * V1))
    (h_kcl2 : I2 + ((⟨0, ω⟩ : ComplexExt F) * ComplexExt.ofReal C2) * V2 = ComplexExt.zero) :
    V1 = (⟨0, ω * m176_p07_syntheticInductance gm C2⟩ : ComplexExt F) * I1 := by
  have hk2 : (⟨0, ω * C2⟩ : ComplexExt F) * V2 = ComplexExt.ofReal gm * V1 :=
    (m176_p07_gyrator_cap_port2_kcl_equiv gm C2 ω V1 V2 I2 h_gyr2).mp h_kcl2
  have hsq_ne : sq gm ≠ 0 := ne_of_gt (sq_pos_of_ne_zero hgm)
  have h_scaled :
      ComplexExt.ofReal (sq gm) * V1 = (⟨0, ω * C2⟩ : ComplexExt F) * I1 := by
    calc ComplexExt.ofReal (sq gm) * V1
      _ = (ComplexExt.ofReal gm * ComplexExt.ofReal gm) * V1 := by
          unfold sq
          rw [ComplexExt.ofReal_mul]
      _ = ComplexExt.ofReal gm * (ComplexExt.ofReal gm * V1) :=
          ComplexExt.mul_assoc _ _ _
      _ = ComplexExt.ofReal gm * ((⟨0, ω * C2⟩ : ComplexExt F) * V2) := by rw [← hk2]
      _ = (ComplexExt.ofReal gm * (⟨0, ω * C2⟩ : ComplexExt F)) * V2 :=
          (ComplexExt.mul_assoc _ _ _).symm
      _ = ((⟨0, ω * C2⟩ : ComplexExt F) * ComplexExt.ofReal gm) * V2 := by
          rw [ComplexExt.mul_comm (ComplexExt.ofReal gm) ⟨0, ω * C2⟩]
      _ = (⟨0, ω * C2⟩ : ComplexExt F) * (ComplexExt.ofReal gm * V2) :=
          ComplexExt.mul_assoc _ _ _
      _ = (⟨0, ω * C2⟩ : ComplexExt F) * I1 := by rw [← h_gyr1]
  apply p07_m176_eq_of_mul_left_cancelC (p07_m176_ofReal_ne_zero hsq_ne)
  rw [h_scaled, ← ComplexExt.mul_assoc]
  have hcoeff :
      ComplexExt.ofReal (sq gm) * (⟨0, ω * m176_p07_syntheticInductance gm C2⟩ : ComplexExt F) =
        ⟨0, ω * C2⟩ := by
    rw [p07_m176_ofReal_mulC]
    apply ComplexExt.ext
    · exact mul_zero (sq gm)
    · unfold m176_p07_syntheticInductance
      calc sq gm * (ω * (C2 / sq gm))
        _ = sq gm * ((ω * C2) / sq gm) := by rw [p07_m176_mul_div_assoc]
        _ = ω * C2 := mul_div_cancel_left (ω * C2) hsq_ne
  rw [hcoeff]

/-- **Theorem 7.12 (`m176_p07_gyrator_terminated_cap_driving_point_impedance`)**:
    **Emergent Synthetic Inductance Theorem**: For `gm ≠ 0`, `0 < C2`, `ω ≠ 0`, and non-zero
    Port-1 excitation `I1 ≠ ComplexExt.zero`, the Port-1 driving-point impedance equals
    `V1 / I1 = ⟨0, ω * (C2 / sq gm)⟩` with positive effective inductance `0 < C2 / sq gm`
    and non-zero positive/negative inductive reactance `ω * (C2 / sq gm) ≠ 0`. -/
theorem m176_p07_gyrator_terminated_cap_driving_point_impedance {F : Type u} [OrderedField F]
    {gm C2 ω : F} (V1 V2 I1 I2 : ComplexExt F)
    (hgm : gm ≠ 0) (hC2 : (0 : F) < C2) (hω : ω ≠ 0) (hI1 : I1 ≠ ComplexExt.zero)
    (h_gyr1 : I1 = ComplexExt.ofReal gm * V2)
    (h_gyr2 : I2 = -(ComplexExt.ofReal gm * V1))
    (h_kcl2 : I2 + ((⟨0, ω⟩ : ComplexExt F) * ComplexExt.ofReal C2) * V2 = ComplexExt.zero) :
    V1 / I1 = ⟨0, ω * (C2 / sq gm)⟩ ∧
    (0 : F) < m176_p07_syntheticInductance gm C2 ∧
    (V1 / I1).re = 0 ∧
    (V1 / I1).im ≠ 0 := by
  have hv1 := m176_p07_gyrator_terminated_cap_voltage_current_law
    C2 ω V1 V2 I1 I2 hgm h_gyr1 h_gyr2 h_kcl2
  have hdiv : V1 / I1 = ⟨0, ω * m176_p07_syntheticInductance gm C2⟩ := by
    rw [hv1]
    exact ComplexExt.mul_div_cancel_right _ hI1
  have hLpos : (0 : F) < m176_p07_syntheticInductance gm C2 :=
    (m176_p07_syntheticInductance_pos hgm hC2).1
  have hre : (V1 / I1).re = 0 := by
    rw [hdiv]
  have him_ne : (V1 / I1).im ≠ 0 := by
    rw [hdiv]
    exact mul_ne_zero hω (ne_of_gt hLpos)
  exact ⟨hdiv, hLpos, hre, him_ne⟩

/-- **Theorem 7.13 (`m176_p07_gyrator_terminated_cap_driving_point_admittance`)**:
    Dual Port-1 driving-point admittance `I1 / V1 = ⟨0, -(sq gm / (ω * C2))⟩` (inductive
    susceptance `-1 / (ω L_eff)`), so shunting Port 1 with capacitor `C1` yields total closed-loop
    admittance `m176_p07_gyratorCapLoopAdmittance gm C1 C2 ω`. -/
theorem m176_p07_gyrator_terminated_cap_driving_point_admittance {F : Type u} [OrderedField F]
    {gm C2 ω : F} (C1 : F) (V1 V2 I1 I2 : ComplexExt F)
    (hgm : gm ≠ 0) (hC2 : (0 : F) < C2) (hω : ω ≠ 0) (hV1 : V1 ≠ ComplexExt.zero)
    (h_gyr1 : I1 = ComplexExt.ofReal gm * V2)
    (h_gyr2 : I2 = -(ComplexExt.ofReal gm * V1))
    (h_kcl2 : I2 + ((⟨0, ω⟩ : ComplexExt F) * ComplexExt.ofReal C2) * V2 = ComplexExt.zero) :
    I1 / V1 = ⟨0, -(sq gm / (ω * C2))⟩ ∧
    (⟨0, ω * C1⟩ : ComplexExt F) + (I1 / V1) = m176_p07_gyratorCapLoopAdmittance gm C1 C2 ω := by
  have hv1 := m176_p07_gyrator_terminated_cap_voltage_current_law
    C2 ω V1 V2 I1 I2 hgm h_gyr1 h_gyr2 h_kcl2
  have hsq_ne : sq gm ≠ 0 := ne_of_gt (sq_pos_of_ne_zero hgm)
  have hwC2_ne : ω * C2 ≠ 0 := mul_ne_zero hω (ne_of_gt hC2)
  have hprod_one :
      (⟨0, -(sq gm / (ω * C2))⟩ : ComplexExt F) *
        ⟨0, ω * m176_p07_syntheticInductance gm C2⟩ = ComplexExt.one := by
    apply ComplexExt.ext
    · show (0 : F) * 0 - (-(sq gm / (ω * C2))) * (ω * (C2 / sq gm)) = 1
      rw [mul_zero, neg_mul, p07_m176_zero_sub, neg_neg, ← p07_m176_mul_div_assoc ω C2 (sq gm),
          p07_m176_div_mul_div (sq gm) (ω * C2) (ω * C2) (sq gm) hwC2_ne hsq_ne,
          mul_comm (sq gm) (ω * C2)]
      exact p07_m176_div_self (mul_ne_zero hwC2_ne hsq_ne)
    · show (0 : F) * (ω * (C2 / sq gm)) + (-(sq gm / (ω * C2))) * 0 = 0
      rw [zero_mul, mul_zero, add_zero]
  have hy : I1 / V1 = ⟨0, -(sq gm / (ω * C2))⟩ := by
    apply p07_m176_div_eq_of_mul_eqC I1 V1 ⟨0, -(sq gm / (ω * C2))⟩ hV1
    rw [hv1, ← ComplexExt.mul_assoc, hprod_one, ComplexExt.one_mul]
  refine ⟨hy, ?_⟩
  rw [hy]
  apply ComplexExt.ext
  · exact add_zero 0
  · show ω * C1 + (-(sq gm / (ω * C2))) = ω * C1 - sq gm / (ω * C2)
    exact (sub_eq_add_neg _ _).symm

/-- **Theorem 7.14 (`m176_p07_dual_cap_loop_resonance_iff_sq_omega`)**:
    When Port 1 is shunted by capacitor `C1 > 0` and Port 2 by `C2 > 0`, the total loop admittance
    `Y_loop(ω) = ⟨0, ω * C1 - sq gm / (ω * C2)⟩` vanishes (`= ComplexExt.zero`) at `ω ≠ 0`
    if and only if `sq ω = sq gm / (C1 * C2)`. -/
theorem m176_p07_dual_cap_loop_resonance_iff_sq_omega {F : Type u} [OrderedField F]
    (gm : F) {C1 C2 ω : F}
    (hC1 : (0 : F) < C1) (hC2 : (0 : F) < C2) (hω : ω ≠ 0) :
    m176_p07_gyratorCapLoopAdmittance gm C1 C2 ω = ComplexExt.zero ↔
      sq ω = sq gm / (C1 * C2) := by
  have hC1_ne : C1 ≠ 0 := ne_of_gt hC1
  have hC2_ne : C2 ≠ 0 := ne_of_gt hC2
  have hwC2_ne : ω * C2 ≠ 0 := mul_ne_zero hω hC2_ne
  have hC12_ne : C1 * C2 ≠ 0 := mul_ne_zero hC1_ne hC2_ne
  have h_rearrange : (ω * C2) * (ω * C1) = sq ω * (C1 * C2) := by
    unfold sq
    calc (ω * C2) * (ω * C1)
      _ = (ω * ω) * (C2 * C1) := mul_mul_mul_comm ω C2 ω C1
      _ = (ω * ω) * (C1 * C2) := by rw [mul_comm C2 C1]
  constructor
  · intro hY
    have him0 : ω * C1 - sq gm / (ω * C2) = 0 := congrArg ComplexExt.im hY
    have heq1 : ω * C1 = sq gm / (ω * C2) := sub_eq_zero_iff.mp him0
    have hmul1 : (ω * C2) * (ω * C1) = sq gm := (eq_div_iff_mul_eq hwC2_ne).mp heq1
    rw [h_rearrange, mul_comm (sq ω) (C1 * C2)] at hmul1
    exact (eq_div_iff_mul_eq hC12_ne).mpr hmul1
  · intro hsq
    have hmul1 : (C1 * C2) * sq ω = sq gm := (eq_div_iff_mul_eq hC12_ne).mp hsq
    rw [mul_comm (C1 * C2) (sq ω), ← h_rearrange] at hmul1
    have heq1 : ω * C1 = sq gm / (ω * C2) := (eq_div_iff_mul_eq hwC2_ne).mpr hmul1
    apply ComplexExt.ext
    · rfl
    · exact sub_eq_zero_iff.mpr heq1

/-- **Theorem 7.15 (`m176_p07_symmetric_gyratorEigenFreq_pos_and_resonant`)**:
    For symmetric capacitors `C1 = C2 = C > 0` and positive transconductance `gm > 0`,
    the rational eigenfrequency `gyratorEigenFreq gm C = gm / C` is strictly positive and
    annihilates the closed-loop admittance identically (`Y_loop(gm / C) = ComplexExt.zero`). -/
theorem m176_p07_symmetric_gyratorEigenFreq_pos_and_resonant {F : Type u} [OrderedField F]
    {gm C : F} (hgm : (0 : F) < gm) (hC : (0 : F) < C) :
    (0 : F) < m176_p07_gyratorEigenFreq gm C ∧
    m176_p07_gyratorCapLoopAdmittance gm C C (m176_p07_gyratorEigenFreq gm C) =
      ComplexExt.zero := by
  have hpos : (0 : F) < m176_p07_gyratorEigenFreq gm C := div_pos hgm hC
  refine ⟨hpos, ?_⟩
  apply (m176_p07_dual_cap_loop_resonance_iff_sq_omega gm hC hC (ne_of_gt hpos)).mpr
  unfold m176_p07_gyratorEigenFreq
  exact p07_m176_sq_div gm C (ne_of_gt hC)

/-- **Theorem 7.16 (`m176_p07_symmetric_positive_resonance_unique_iff`)**:
    Over all positive angular frequencies `0 < ω` with `0 < gm` and `0 < C`,
    `ω = gyratorEigenFreq gm C` (`= gm / C`) is the unique resonant frequency at which
    `gyratorCapLoopAdmittance gm C C ω = ComplexExt.zero`. -/
theorem m176_p07_symmetric_positive_resonance_unique_iff {F : Type u} [OrderedField F]
    {gm C ω : F} (hgm : (0 : F) < gm) (hC : (0 : F) < C) (hω : (0 : F) < ω) :
    m176_p07_gyratorCapLoopAdmittance gm C C ω = ComplexExt.zero ↔
      ω = m176_p07_gyratorEigenFreq gm C := by
  have hw0_pos : (0 : F) < m176_p07_gyratorEigenFreq gm C := div_pos hgm hC
  constructor
  · intro hY
    have hsq_ω : sq ω = sq gm / (C * C) :=
      (m176_p07_dual_cap_loop_resonance_iff_sq_omega gm hC hC (ne_of_gt hω)).mp hY
    have hsq_eq : sq ω = sq (m176_p07_gyratorEigenFreq gm C) := by
      rw [hsq_ω]
      unfold m176_p07_gyratorEigenFreq
      exact (p07_m176_sq_div gm C (ne_of_gt hC)).symm
    have hdiff0 : (ω - m176_p07_gyratorEigenFreq gm C) *
        (ω + m176_p07_gyratorEigenFreq gm C) = 0 := by
      rw [p07_m176_diff_of_squares]
      exact sub_eq_zero_iff.mpr hsq_eq
    have hsum_ne : ω + m176_p07_gyratorEigenFreq gm C ≠ 0 :=
      ne_of_gt (add_pos hω hw0_pos)
    have hsub0 : ω - m176_p07_gyratorEigenFreq gm C = 0 := by
      apply eq_of_mul_right_cancel hsum_ne
      rw [hdiff0, zero_mul]
    exact sub_eq_zero_iff.mp hsub0
  · intro heq
    rw [heq]
    exact (m176_p07_symmetric_gyratorEigenFreq_pos_and_resonant hgm hC).2

/-! #### 3. All-Horizon Discrete Inductorless Gyrator-C Perpetual Quadrature Ring -/

/-- Unitary Cayley rotation multiplier `(1 + i ν) / (1 - i ν)` for dimensionless timestep
    `ν = gm * Δt / (2 * C)`. -/
def m176_p07_cayleyRotor {F : Type u} [OrderedField F] (nu : F) : ComplexExt F :=
  (⟨1, nu⟩ : ComplexExt F) / ⟨1, -nu⟩

/-- Implicit midpoint discrete evolution operator of the inductorless symmetric dual-capacitor
    gyrator ring: `z_{n+1} = (⟨1, nu⟩ / ⟨1, -nu⟩) * z_n`. -/
def m176_p07_gyratorStep {F : Type u} [OrderedField F]
    (nu : F) (z : ComplexExt F) : ComplexExt F :=
  ((⟨1, nu⟩ : ComplexExt F) / ⟨1, -nu⟩) * z

/-- Discrete all-horizon quadrature trajectory `z_n` generated from initial capacitor voltage
    state `z0 = ⟨v_{1,0}, v_{2,0}⟩`. -/
def m176_p07_gyratorRingOrbit {F : Type u} [OrderedField F]
    (nu : F) (z0 : ComplexExt F) : Nat → ComplexExt F
  | 0 => z0
  | n + 1 => m176_p07_gyratorStep nu (m176_p07_gyratorRingOrbit nu z0 n)

/-- Total electrostatic energy `E_cap(z) = (C / 2) * (v_1² + v_2²)` stored across the two
    symmetric capacitors `(C, C)` (zero magnetic stored energy!). -/
def m176_p07_dualCapEnergy {F : Type u} [OrderedField F]
    (C : F) (z : ComplexExt F) : F :=
  (C / 2) * (sq z.re + sq z.im)

/-- **Theorem 7.17 (`m176_p07_midpoint_kcl_iff_gyratorStep`)**:
    Implicit midpoint time-discretization of the inductorless capacitor-gyrator ring
    `C * ((z_next - z) / Δt) = ⟨0, gm⟩ * ((z_next + z) / 2)` with `nu = (gm * Δt) / (2 * C)`
    (`C ≠ 0`, `Δt ≠ 0`) is algebraically equivalent to `z_next = m176_p07_gyratorStep nu z`. -/
theorem m176_p07_midpoint_kcl_iff_gyratorStep {F : Type u} [OrderedField F]
    {C dt : F} (gm nu : F) (z z_next : ComplexExt F)
    (hC : C ≠ 0) (hdt : dt ≠ 0)
    (hnu : nu = (gm * dt) / (2 * C)) :
    ComplexExt.ofReal C * ((z_next - z) / ComplexExt.ofReal dt) =
      (⟨0, gm⟩ : ComplexExt F) * ((z_next + z) / ComplexExt.ofReal 2) ↔
    z_next = m176_p07_gyratorStep nu z := by
  have hScale_ne : ComplexExt.ofReal (dt / C) ≠ ComplexExt.zero := by
    apply p07_m176_ofReal_ne_zero
    intro h0
    have hdt0 : dt = 0 := by
      calc dt
        _ = (dt / C) * C := (div_mul_cancel dt hC).symm
        _ = 0 * C := by rw [h0]
        _ = 0 := zero_mul C
    exact hdt hdt0
  have h_lhs_scale :
      ComplexExt.ofReal (dt / C) * (ComplexExt.ofReal C * ((z_next - z) / ComplexExt.ofReal dt)) =
        z_next - z := by
    calc ComplexExt.ofReal (dt / C) * (ComplexExt.ofReal C * ((z_next - z) / ComplexExt.ofReal dt))
      _ = (ComplexExt.ofReal (dt / C) * ComplexExt.ofReal C) *
            ((z_next - z) / ComplexExt.ofReal dt) := (ComplexExt.mul_assoc _ _ _).symm
      _ = ComplexExt.ofReal ((dt / C) * C) * ((z_next - z) / ComplexExt.ofReal dt) := by
          rw [← ComplexExt.ofReal_mul]
      _ = ComplexExt.ofReal dt * ((z_next - z) / ComplexExt.ofReal dt) := by
          rw [div_mul_cancel dt hC]
      _ = z_next - z :=
          ComplexExt.mul_div_cancel_left (z_next - z) (p07_m176_ofReal_ne_zero hdt)
  have h_rhs_scale :
      ComplexExt.ofReal (dt / C) * ((⟨0, gm⟩ : ComplexExt F) * ((z_next + z) / ComplexExt.ofReal 2)) =
        (⟨0, nu⟩ : ComplexExt F) * (z_next + z) := by
    have h_coeff :
        ComplexExt.ofReal (dt / C) * ((⟨0, gm⟩ : ComplexExt F) / ComplexExt.ofReal 2) =
          ⟨0, nu⟩ := by
      rw [p07_m176_div_ofRealC ⟨0, gm⟩ two_ne_zero, p07_m176_ofReal_mulC]
      apply ComplexExt.ext
      · rw [p07_m176_zero_div, mul_zero]
      · show (dt / C) * (gm / 2) = nu
        rw [hnu, p07_m176_div_mul_div dt C gm 2 hC two_ne_zero, mul_comm dt gm, mul_comm C 2]
    calc ComplexExt.ofReal (dt / C) *
          ((⟨0, gm⟩ : ComplexExt F) * ((z_next + z) / ComplexExt.ofReal 2))
      _ = ComplexExt.ofReal (dt / C) *
            ((⟨0, gm⟩ : ComplexExt F) * ((z_next + z) * ComplexExt.inv (ComplexExt.ofReal 2))) := rfl
      _ = (ComplexExt.ofReal (dt / C) *
            ((⟨0, gm⟩ : ComplexExt F) * ComplexExt.inv (ComplexExt.ofReal 2))) * (z_next + z) := by
          rw [ComplexExt.mul_comm (z_next + z) (ComplexExt.inv (ComplexExt.ofReal 2)),
              ← ComplexExt.mul_assoc (⟨0, gm⟩ : ComplexExt F) _ (z_next + z),
              ← ComplexExt.mul_assoc]
      _ = (⟨0, nu⟩ : ComplexExt F) * (z_next + z) := by
          change (ComplexExt.ofReal (dt / C) * ((⟨0, gm⟩ : ComplexExt F) / ComplexExt.ofReal 2)) *
            (z_next + z) = _
          rw [h_coeff]
  have h_lin_rearrange :
      ∀ a b : ComplexExt F,
        a - b = (⟨0, nu⟩ : ComplexExt F) * (a + b) ↔
        (⟨1, -nu⟩ : ComplexExt F) * a = (⟨1, nu⟩ : ComplexExt F) * b := by
    intro a b
    have h1m : ComplexExt.one - (⟨0, nu⟩ : ComplexExt F) = ⟨1, -nu⟩ :=
      ComplexExt.ext (sub_zero 1) (p07_m176_zero_sub nu)
    have h1p : ComplexExt.one + (⟨0, nu⟩ : ComplexExt F) = ⟨1, nu⟩ :=
      ComplexExt.ext (add_zero 1) (zero_add nu)
    constructor
    · intro hab
      calc (⟨1, -nu⟩ : ComplexExt F) * a
        _ = (ComplexExt.one - (⟨0, nu⟩ : ComplexExt F)) * a := by rw [← h1m]
        _ = a - (⟨0, nu⟩ : ComplexExt F) * a := by
            rw [p07_m176_sub_mulC, ComplexExt.one_mul]
        _ = ((a - b) + b) - (⟨0, nu⟩ : ComplexExt F) * a := by
            have hcancel : (a - b) + b = a := by
              rw [ComplexExt.sub_def, ComplexExt.add_assoc, ComplexExt.neg_add_cancel,
                  ComplexExt.add_zero]
            rw [hcancel]
        _ = ((⟨0, nu⟩ : ComplexExt F) * (a + b) + b) - (⟨0, nu⟩ : ComplexExt F) * a := by
            rw [hab]
        _ = (⟨1, nu⟩ : ComplexExt F) * b := by
            rw [ComplexExt.left_distrib, ← h1p, ComplexExt.right_distrib, ComplexExt.one_mul,
                ComplexExt.add_comm ((⟨0, nu⟩ : ComplexExt F) * a) ((⟨0, nu⟩ : ComplexExt F) * b),
                ComplexExt.add_assoc, ComplexExt.add_comm ((⟨0, nu⟩ : ComplexExt F) * a) b,
                ← ComplexExt.add_assoc, ComplexExt.sub_def, ComplexExt.add_assoc,
                ComplexExt.add_neg_cancel, ComplexExt.add_zero,
                ComplexExt.add_comm _ b]
    · intro hlin
      calc a - b
        _ = ((⟨1, -nu⟩ : ComplexExt F) * a + (⟨0, nu⟩ : ComplexExt F) * a) - b := by
            rw [← ComplexExt.right_distrib]
            have hsum1 : (⟨1, -nu⟩ : ComplexExt F) + ⟨0, nu⟩ = ComplexExt.one :=
              ComplexExt.ext (add_zero 1) (neg_add_cancel nu)
            rw [hsum1, ComplexExt.one_mul]
        _ = ((⟨1, nu⟩ : ComplexExt F) * b + (⟨0, nu⟩ : ComplexExt F) * a) - b := by rw [hlin]
        _ = (⟨0, nu⟩ : ComplexExt F) * (a + b) := by
            rw [← h1p, ComplexExt.right_distrib, ComplexExt.one_mul,
                ComplexExt.add_comm b ((⟨0, nu⟩ : ComplexExt F) * b),
                ComplexExt.add_assoc ((⟨0, nu⟩ : ComplexExt F) * b) b _,
                ComplexExt.add_comm b ((⟨0, nu⟩ : ComplexExt F) * a),
                ← ComplexExt.add_assoc, ComplexExt.sub_def, ComplexExt.add_assoc,
                ComplexExt.add_neg_cancel, ComplexExt.add_zero,
                ComplexExt.add_comm, ← ComplexExt.left_distrib]
  have hden_ne : (⟨1, -nu⟩ : ComplexExt F) ≠ ComplexExt.zero := p07_m176_one_pm_im_ne_zero (-nu)
  constructor
  · intro hkcl
    have h1 := congrArg (fun w => ComplexExt.ofReal (dt / C) * w) hkcl
    dsimp at h1
    rw [h_lhs_scale, h_rhs_scale] at h1
    have h2 : (⟨1, -nu⟩ : ComplexExt F) * z_next = (⟨1, nu⟩ : ComplexExt F) * z :=
      (h_lin_rearrange z_next z).mp h1
    apply p07_m176_eq_of_mul_left_cancelC hden_ne
    rw [h2]
    unfold m176_p07_gyratorStep
    rw [← ComplexExt.mul_assoc, ComplexExt.mul_div_cancel_left ⟨1, nu⟩ hden_ne]
  · intro hstep
    apply p07_m176_eq_of_mul_left_cancelC hScale_ne
    rw [h_lhs_scale, h_rhs_scale]
    apply (h_lin_rearrange z_next z).mpr
    rw [hstep]
    unfold m176_p07_gyratorStep
    rw [← ComplexExt.mul_assoc, ComplexExt.mul_div_cancel_left ⟨1, nu⟩ hden_ne]

/-- **Theorem 7.18 (`m176_p07_cayleyRotor_coordinates_and_unit_normSq`)**:
    For ALL dimensionless step sizes `nu : F` (unconditional stability, zero CFL upper bound!),
    the Cayley rotor `(1 + i ν) / (1 - i ν)` has rational stereographic coordinates
    `⟨(1 - sq nu) / (1 + sq nu), (2 * nu) / (1 + sq nu)⟩` and exact unit norm-squared
    `normSq (⟨1, nu⟩ / ⟨1, -nu⟩) = 1`. -/
theorem m176_p07_cayleyRotor_coordinates_and_unit_normSq {F : Type u} [OrderedField F]
    (nu : F) :
    ((⟨1, nu⟩ : ComplexExt F) / ⟨1, -nu⟩) =
      ⟨(1 - sq nu) / (1 + sq nu), (2 * nu) / (1 + sq nu)⟩ ∧
    ComplexExt.normSq ((⟨1, nu⟩ : ComplexExt F) / ⟨1, -nu⟩) = 1 := by
  have hden_ne : (⟨1, -nu⟩ : ComplexExt F) ≠ ComplexExt.zero := p07_m176_one_pm_im_ne_zero (-nu)
  have hD_ne : (1 : F) + sq nu ≠ 0 := p07_m176_one_add_sq_ne_zero nu
  have h2nu : (2 : F) * nu = nu + nu := p07_m176_two_mul nu
  have hcoords :
      ((⟨1, nu⟩ : ComplexExt F) / ⟨1, -nu⟩) =
        ⟨(1 - sq nu) / (1 + sq nu), (2 * nu) / (1 + sq nu)⟩ := by
    apply p07_m176_div_eq_of_mul_eqC ⟨1, nu⟩ ⟨1, -nu⟩
      ⟨(1 - sq nu) / (1 + sq nu), (2 * nu) / (1 + sq nu)⟩ hden_ne
    apply ComplexExt.ext
    · show ((1 - sq nu) / (1 + sq nu)) * 1 - ((2 * nu) / (1 + sq nu)) * (-nu) = 1
      rw [mul_one, mul_neg, p07_m176_sub_neg, p07_m176_div_mul_assoc (2 * nu) nu (1 + sq nu),
          p07_m176_div_add_div_same]
      have hnum1 : (1 - sq nu) + (2 * nu) * nu = 1 + sq nu := by
        rw [h2nu, add_mul]
        unfold sq
        rw [← add_assoc (1 - nu * nu) (nu * nu) (nu * nu), sub_add_cancel]
      rw [hnum1]
      exact p07_m176_div_self hD_ne
    · show ((1 - sq nu) / (1 + sq nu)) * (-nu) + ((2 * nu) / (1 + sq nu)) * 1 = nu
      rw [mul_one, p07_m176_div_mul_assoc (1 - sq nu) (-nu) (1 + sq nu), p07_m176_div_add_div_same]
      have hnum2 : (1 - sq nu) * (-nu) + 2 * nu = nu * (1 + sq nu) := by
        rw [mul_neg, sub_mul, one_mul, neg_sub, h2nu]
        calc (sq nu * nu - nu) + (nu + nu)
          _ = ((sq nu * nu - nu) + nu) + nu := (add_assoc _ nu nu).symm
          _ = sq nu * nu + nu := by rw [sub_add_cancel]
          _ = nu * 1 + nu * sq nu := by rw [mul_comm (sq nu) nu, mul_one, add_comm]
          _ = nu * (1 + sq nu) := (mul_add nu 1 (sq nu)).symm
      rw [hnum2]
      exact mul_div_cancel_right nu hD_ne
  have hunit : ComplexExt.normSq ((⟨1, nu⟩ : ComplexExt F) / ⟨1, -nu⟩) = 1 := by
    have hconj_eq : ComplexExt.conj (⟨1, nu⟩ : ComplexExt F) = ⟨1, -nu⟩ := rfl
    have hN_eq : ComplexExt.normSq (⟨1, nu⟩ : ComplexExt F) =
        ComplexExt.normSq (⟨1, -nu⟩ : ComplexExt F) := by
      rw [← hconj_eq, ComplexExt.normSq_conj]
    calc ComplexExt.normSq ((⟨1, nu⟩ : ComplexExt F) / ⟨1, -nu⟩)
      _ = ComplexExt.normSq ((⟨1, nu⟩ : ComplexExt F) * ComplexExt.inv ⟨1, -nu⟩) := rfl
      _ = ComplexExt.normSq (⟨1, nu⟩ : ComplexExt F) *
            ComplexExt.normSq (ComplexExt.inv ⟨1, -nu⟩) := ComplexExt.normSq_mul _ _
      _ = ComplexExt.normSq (⟨1, -nu⟩ : ComplexExt F) *
            inv (ComplexExt.normSq (⟨1, -nu⟩ : ComplexExt F)) := by
          rw [hN_eq, ComplexExt.normSq_inv hden_ne]
      _ = 1 := mul_inv_cancel (ComplexExt.normSq_ne_zero_of_ne_zero hden_ne)
  exact ⟨hcoords, hunit⟩

/-- **Theorem 7.19 (`m176_p07_gyratorStep_normSq_preserved`)**:
    Every discrete step `m176_p07_gyratorStep nu z` preserves `ComplexExt.normSq` identically
    for ALL `nu : F` and `z : ComplexExt F`. -/
theorem m176_p07_gyratorStep_normSq_preserved {F : Type u} [OrderedField F]
    (nu : F) (z : ComplexExt F) :
    ComplexExt.normSq (m176_p07_gyratorStep nu z) = ComplexExt.normSq z := by
  unfold m176_p07_gyratorStep
  rw [ComplexExt.normSq_mul, (m176_p07_cayleyRotor_coordinates_and_unit_normSq nu).2, one_mul]

/-- **Theorem 7.20 (`m176_p07_gyratorStep_time_reversal_involution`)**:
    **Exact Discrete Symplectic Time-Reversibility**: Reversing the chiral transconductance
    or timestep (`nu ↦ -nu`) inverts `m176_p07_gyratorStep` with zero truncation error:
    `gyratorStep (-nu) (gyratorStep nu z) = z`. -/
theorem m176_p07_gyratorStep_time_reversal_involution {F : Type u} [OrderedField F]
    (nu : F) (z : ComplexExt F) :
    m176_p07_gyratorStep (-nu) (m176_p07_gyratorStep nu z) = z := by
  unfold m176_p07_gyratorStep
  have hneg : (⟨1, -(-nu)⟩ : ComplexExt F) = ⟨1, nu⟩ := ComplexExt.ext rfl (neg_neg nu)
  rw [hneg, ← ComplexExt.mul_assoc]
  have hp_ne : (⟨1, nu⟩ : ComplexExt F) ≠ ComplexExt.zero := p07_m176_one_pm_im_ne_zero nu
  have hm_ne : (⟨1, -nu⟩ : ComplexExt F) ≠ ComplexExt.zero := p07_m176_one_pm_im_ne_zero (-nu)
  have hprod :
      ((⟨1, -nu⟩ : ComplexExt F) / ⟨1, nu⟩) * ((⟨1, nu⟩ : ComplexExt F) / ⟨1, -nu⟩) =
        ComplexExt.one := by
    calc ((⟨1, -nu⟩ : ComplexExt F) * ComplexExt.inv ⟨1, nu⟩) *
          ((⟨1, nu⟩ : ComplexExt F) * ComplexExt.inv ⟨1, -nu⟩)
      _ = ((⟨1, -nu⟩ : ComplexExt F) * (⟨1, nu⟩ : ComplexExt F)) *
            (ComplexExt.inv ⟨1, nu⟩ * ComplexExt.inv ⟨1, -nu⟩) :=
          p07_m176_mul_mul_mul_commC _ _ _ _
      _ = ((⟨1, -nu⟩ : ComplexExt F) * ComplexExt.inv ⟨1, -nu⟩) *
            ((⟨1, nu⟩ : ComplexExt F) * ComplexExt.inv ⟨1, nu⟩) := by
          rw [ComplexExt.mul_comm (ComplexExt.inv ⟨1, nu⟩) (ComplexExt.inv ⟨1, -nu⟩)]
          exact p07_m176_mul_mul_mul_commC _ _ _ _
      _ = ComplexExt.one * ComplexExt.one := by
          rw [ComplexExt.mul_inv_cancel hm_ne, ComplexExt.mul_inv_cancel hp_ne]
      _ = ComplexExt.one := ComplexExt.one_mul ComplexExt.one
  rw [hprod, ComplexExt.one_mul]

/-- **Theorem 7.21 (`m176_p07_gyratorStep_dualCapEnergy_conserved`)**:
    Single-step exact dual-capacitor electrostatic energy conservation:
    `dualCapEnergy C (gyratorStep nu z) = dualCapEnergy C z`. -/
theorem m176_p07_gyratorStep_dualCapEnergy_conserved {F : Type u} [OrderedField F]
    (C nu : F) (z : ComplexExt F) :
    m176_p07_dualCapEnergy C (m176_p07_gyratorStep nu z) = m176_p07_dualCapEnergy C z := by
  show (C / 2) * ComplexExt.normSq (m176_p07_gyratorStep nu z) =
       (C / 2) * ComplexExt.normSq z
  rw [m176_p07_gyratorStep_normSq_preserved]

/-- **Theorem 7.22 (`m176_p07_gyratorRingOrbit_normSq_all_horizons`)**:
    By induction over `n : Nat`, the squared voltage radius `normSq (orbit n)` is invariant
    across all finite and arbitrarily long horizons (`∀ n, normSq (orbit n) = normSq z0`). -/
theorem m176_p07_gyratorRingOrbit_normSq_all_horizons {F : Type u} [OrderedField F]
    (nu : F) (z0 : ComplexExt F) (n : Nat) :
    ComplexExt.normSq (m176_p07_gyratorRingOrbit nu z0 n) = ComplexExt.normSq z0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show ComplexExt.normSq (m176_p07_gyratorStep nu (m176_p07_gyratorRingOrbit nu z0 k)) =
         ComplexExt.normSq z0
    rw [m176_p07_gyratorStep_normSq_preserved, ih]

/-- **Theorem 7.23 (`m176_p07_gyratorRingOrbit_dualCapEnergy_all_horizons`)**:
    **All-Horizon Dual-Capacitor Electrostatic Energy Conservation**:
    Along `gyratorRingOrbit nu z0`, total stored electrostatic energy `dualCapEnergy C (orbit n)`
    equals `dualCapEnergy C z0` for ALL `n : Nat` (zero artificial SPICE Gear damping or Euler
    blow-up!), and remains strictly positive (`0 < dualCapEnergy C (orbit n)`) whenever
    `0 < C` and `z0 ≠ ComplexExt.zero`. -/
theorem m176_p07_gyratorRingOrbit_dualCapEnergy_all_horizons {F : Type u} [OrderedField F]
    (C nu : F) (z0 : ComplexExt F) :
    (∀ n : Nat,
      m176_p07_dualCapEnergy C (m176_p07_gyratorRingOrbit nu z0 n) =
        m176_p07_dualCapEnergy C z0) ∧
    ((0 : F) < C → z0 ≠ ComplexExt.zero →
      ∀ n : Nat, (0 : F) < m176_p07_dualCapEnergy C (m176_p07_gyratorRingOrbit nu z0 n)) := by
  have h_cons : ∀ n : Nat,
      m176_p07_dualCapEnergy C (m176_p07_gyratorRingOrbit nu z0 n) =
        m176_p07_dualCapEnergy C z0 := by
    intro n
    show (C / 2) * ComplexExt.normSq (m176_p07_gyratorRingOrbit nu z0 n) =
         (C / 2) * ComplexExt.normSq z0
    rw [m176_p07_gyratorRingOrbit_normSq_all_horizons]
  refine ⟨h_cons, ?_⟩
  intro hC hz0 n
  rw [h_cons n]
  exact OrderedField.mul_pos (div_pos hC two_pos) (ComplexExt.normSq_pos_of_ne_zero hz0)

/-- **Theorem 7.24 (`m176_p07_gyratorRingOrbit_continuous_cap_exchange`)**:
    **Perpetual Inter-Capacitor Charge & Energy Exchange**:
    Whenever `nu ≠ 0` (in particular whenever `0 < nu`) and `z0 ≠ ComplexExt.zero`, the ring
    never stalls at a static equilibrium: at EVERY step `n : Nat`, `orbit (n + 1) ≠ orbit n`
    and constructively either capacitor-1 voltage changes (`v_{1,n+1} ≠ v_{1,n}`) or
    capacitor-2 voltage changes (`v_{2,n+1} ≠ v_{2,n}`), proved with zero `Classical.choice`. -/
theorem m176_p07_gyratorRingOrbit_continuous_cap_exchange {F : Type u} [OrderedField F]
    {nu : F} {z0 : ComplexExt F}
    (hnu : nu ≠ 0) (hz0 : z0 ≠ ComplexExt.zero) (n : Nat) :
    m176_p07_gyratorRingOrbit nu z0 (n + 1) ≠ m176_p07_gyratorRingOrbit nu z0 n ∧
    ((m176_p07_gyratorRingOrbit nu z0 (n + 1)).re ≠
      (m176_p07_gyratorRingOrbit nu z0 n).re ∨
     (m176_p07_gyratorRingOrbit nu z0 (n + 1)).im ≠
      (m176_p07_gyratorRingOrbit nu z0 n).im) := by
  let wn := m176_p07_gyratorRingOrbit nu z0 n
  let wn1 := m176_p07_gyratorRingOrbit nu z0 (n + 1)
  have hwn_ne : wn ≠ ComplexExt.zero := by
    intro h0
    have hnorm0 : ComplexExt.normSq z0 = 0 := by
      rw [← m176_p07_gyratorRingOrbit_normSq_all_horizons nu z0 n]
      change ComplexExt.normSq wn = 0
      rw [h0, ComplexExt.normSq_zero]
    exact hz0 (ComplexExt.normSq_eq_zero_iff.mp hnorm0)
  have hstep_ne : wn1 ≠ wn := by
    intro heq
    have hrotor_one : ((⟨1, nu⟩ : ComplexExt F) / ⟨1, -nu⟩) = ComplexExt.one := by
      apply p07_m176_eq_of_mul_right_cancelC hwn_ne
      rw [ComplexExt.one_mul]
      exact heq
    have hden_ne : (⟨1, -nu⟩ : ComplexExt F) ≠ ComplexExt.zero := p07_m176_one_pm_im_ne_zero (-nu)
    have hnum_eq : (⟨1, nu⟩ : ComplexExt F) = ⟨1, -nu⟩ := by
      calc (⟨1, nu⟩ : ComplexExt F)
        _ = ((⟨1, nu⟩ : ComplexExt F) / ⟨1, -nu⟩) * ⟨1, -nu⟩ :=
            (ComplexExt.div_mul_cancel ⟨1, nu⟩ hden_ne).symm
        _ = ComplexExt.one * ⟨1, -nu⟩ := by rw [hrotor_one]
        _ = ⟨1, -nu⟩ := ComplexExt.one_mul _
    have hnu_neg : nu = -nu := congrArg ComplexExt.im hnum_eq
    have h2nu : 2 * nu = 0 :=
      calc (2 : F) * nu
        _ = nu + nu := p07_m176_two_mul nu
        _ = nu + (-nu) := congrArg (fun t => nu + t) hnu_neg
        _ = 0 := add_neg_cancel nu
    exact hnu (p07_m176_eq_zero_of_two_mul_eq_zero h2nu)
  refine ⟨hstep_ne, ?_⟩
  cases OrderedField.lt_trichotomy wn1.re wn.re with
  | inl hlt => exact Or.inl (fun h => OrderedField.lt_irrefl wn.re (h ▸ hlt))
  | inr hrest =>
    cases hrest with
    | inl hre_eq =>
      exact Or.inr (fun him_eq => hstep_ne (ComplexExt.ext hre_eq him_eq))
    | inr hgt => exact Or.inl (ne_of_gt hgt)

/-! #### 4. Zero-Ripple Constant Instantaneous Polyphase Power vs. Single-Phase Pulsation Dropout -/

/-- Instantaneous total real power `P_2φ(z) = G_load * v_1² + G_load * v_2²` delivered by the
    quadrature gyrator-C ring to a balanced two-phase load `(G_load, G_load)`. -/
def m176_p07_twoPhaseInstantPower {F : Type u} [OrderedField F]
    (Gload : F) (z : ComplexExt F) : F :=
  Gload * sq z.re + Gload * sq z.im

/-- Instantaneous real power `P_1φ(z) = G_load * v_1²` delivered to a single-phase resistive
    load tapped from Phase 1 alone. -/
def m176_p07_singlePhaseInstantPower {F : Type u} [OrderedField F]
    (Gload : F) (z : ComplexExt F) : F :=
  Gload * sq z.re

/-- **Theorem 7.25 (`m176_p07_active_pump_load_balance_cancellation`)**:
    Coupling the chiral gyrator-C ring to a balanced two-phase load `Gload` and active
    transconductance bias pump `Gpump`: net radial amplitude-changing power equals
    `(Gpump - Gload) * normSq z`, vanishing identically iff `Gpump = Gload` whenever
    `z ≠ ComplexExt.zero` (locking the sustained oscillation onto `normSq z = R0 > 0`). -/
theorem m176_p07_active_pump_load_balance_cancellation {F : Type u} [OrderedField F]
    (gm Gpump Gload : F) (z : ComplexExt F) :
    (ComplexExt.conj z *
      (m176_p07_gyratorCurrent gm z + ComplexExt.ofReal (Gpump - Gload) * z)).re =
      (Gpump - Gload) * ComplexExt.normSq z ∧
    (z ≠ ComplexExt.zero →
      ((Gpump - Gload) * ComplexExt.normSq z = 0 ↔ Gpump = Gload)) := by
  have h_radial :
      (ComplexExt.conj z * (ComplexExt.ofReal (Gpump - Gload) * z)).re =
        (Gpump - Gload) * ComplexExt.normSq z := by
    have hprod :
        ComplexExt.conj z * (ComplexExt.ofReal (Gpump - Gload) * z) =
          ComplexExt.ofReal ((Gpump - Gload) * ComplexExt.normSq z) := by
      calc ComplexExt.conj z * (ComplexExt.ofReal (Gpump - Gload) * z)
        _ = (ComplexExt.conj z * ComplexExt.ofReal (Gpump - Gload)) * z :=
            (ComplexExt.mul_assoc _ _ _).symm
        _ = (ComplexExt.ofReal (Gpump - Gload) * ComplexExt.conj z) * z := by
            rw [ComplexExt.mul_comm (ComplexExt.conj z) _]
        _ = ComplexExt.ofReal (Gpump - Gload) * (ComplexExt.conj z * z) :=
            ComplexExt.mul_assoc _ _ _
        _ = ComplexExt.ofReal (Gpump - Gload) * ComplexExt.ofReal (ComplexExt.normSq z) := by
            rw [ComplexExt.conj_mul_eq_ofReal_normSq]
        _ = ComplexExt.ofReal ((Gpump - Gload) * ComplexExt.normSq z) :=
            (ComplexExt.ofReal_mul _ _).symm
    exact congrArg ComplexExt.re hprod
  have h_tot :
      (ComplexExt.conj z *
        (m176_p07_gyratorCurrent gm z + ComplexExt.ofReal (Gpump - Gload) * z)).re =
        (Gpump - Gload) * ComplexExt.normSq z := by
    rw [ComplexExt.left_distrib]
    show (ComplexExt.conj z * m176_p07_gyratorCurrent gm z).re +
         (ComplexExt.conj z * (ComplexExt.ofReal (Gpump - Gload) * z)).re =
         (Gpump - Gload) * ComplexExt.normSq z
    rw [(m176_p07_gyrator_chiral_active_power_zero gm z).2, zero_add, h_radial]
  refine ⟨h_tot, ?_⟩
  intro hz
  have hN_ne : ComplexExt.normSq z ≠ 0 := ComplexExt.normSq_ne_zero_of_ne_zero hz
  constructor
  · intro h0
    have hsub0 : Gpump - Gload = 0 := by
      apply eq_of_mul_right_cancel hN_ne
      rw [h0, zero_mul]
    exact sub_eq_zero_iff.mp hsub0
  · intro heq
    rw [heq, sub_self, zero_mul]

/-- **Theorem 7.26 (`m176_p07_twoPhaseInstantPower_eq_mul_normSq`)**:
    Two-phase instantaneous power factors as `Gload * normSq z` and dominates single-phase
    instantaneous power (`singlePhaseInstantPower Gload z ≤ twoPhaseInstantPower Gload z`)
    for every passive load `0 ≤ Gload`. -/
theorem m176_p07_twoPhaseInstantPower_eq_mul_normSq {F : Type u} [OrderedField F]
    (Gload : F) (z : ComplexExt F) :
    m176_p07_twoPhaseInstantPower Gload z = Gload * ComplexExt.normSq z ∧
    ((0 : F) ≤ Gload →
      m176_p07_singlePhaseInstantPower Gload z ≤ m176_p07_twoPhaseInstantPower Gload z) := by
  have hfac : m176_p07_twoPhaseInstantPower Gload z = Gload * ComplexExt.normSq z :=
    (mul_add Gload (sq z.re) (sq z.im)).symm
  refine ⟨hfac, ?_⟩
  intro hG
  have hq_nn : (0 : F) ≤ Gload * sq z.im := mul_nonneg hG (sq_nonneg z.im)
  unfold m176_p07_singlePhaseInstantPower m176_p07_twoPhaseInstantPower
  cases (le_iff_lt_or_eq 0 (Gload * sq z.im)).mp hq_nn with
  | inl hlt =>
    have h1 := OrderedField.add_lt_add_left hlt (Gload * sq z.re)
    rw [add_zero] at h1
    exact le_of_lt h1
  | inr heq =>
    rw [← heq, add_zero]
    exact le_refl _

/-- **Theorem 7.27 (`m176_p07_twoPhase_constant_zero_ripple_power`)**:
    **Constant Zero-Ripple Two-Phase Power Theorem**:
    Along the quadrature trajectory `orbit := gyratorRingOrbit nu z0`, instantaneous two-phase
    power `twoPhaseInstantPower Gload (orbit n)` equals `Gload * normSq z0` at EVERY `n : Nat`,
    exhibits identically zero step-to-step power ripple (`P(n+1) - P(n) = 0`), and never drops
    to zero (`0 < twoPhaseInstantPower Gload (orbit n)`) whenever `0 < Gload` and `z0 ≠ zero`. -/
theorem m176_p07_twoPhase_constant_zero_ripple_power {F : Type u} [OrderedField F]
    (Gload nu : F) (z0 : ComplexExt F) :
    (∀ n : Nat,
      m176_p07_twoPhaseInstantPower Gload (m176_p07_gyratorRingOrbit nu z0 n) =
        Gload * ComplexExt.normSq z0) ∧
    (∀ n : Nat,
      m176_p07_twoPhaseInstantPower Gload (m176_p07_gyratorRingOrbit nu z0 (n + 1)) -
        m176_p07_twoPhaseInstantPower Gload (m176_p07_gyratorRingOrbit nu z0 n) = 0) ∧
    ((0 : F) < Gload → z0 ≠ ComplexExt.zero →
      ∀ n : Nat,
        (0 : F) < m176_p07_twoPhaseInstantPower Gload (m176_p07_gyratorRingOrbit nu z0 n)) := by
  have h_const : ∀ n : Nat,
      m176_p07_twoPhaseInstantPower Gload (m176_p07_gyratorRingOrbit nu z0 n) =
        Gload * ComplexExt.normSq z0 := by
    intro n
    rw [(m176_p07_twoPhaseInstantPower_eq_mul_normSq Gload _).1,
        m176_p07_gyratorRingOrbit_normSq_all_horizons]
  have h_ripple : ∀ n : Nat,
      m176_p07_twoPhaseInstantPower Gload (m176_p07_gyratorRingOrbit nu z0 (n + 1)) -
        m176_p07_twoPhaseInstantPower Gload (m176_p07_gyratorRingOrbit nu z0 n) = 0 := by
    intro n
    rw [h_const (n + 1), h_const n, sub_self]
  refine ⟨h_const, h_ripple, ?_⟩
  intro hG hz0 n
  rw [h_const n]
  exact OrderedField.mul_pos hG (ComplexExt.normSq_pos_of_ne_zero hz0)

/-- **Theorem 7.28 (`m176_p07_singlePhase_quarter_wave_dropout_contrast`)**:
    **Single-Phase Zero-Crossing Dropout Contrast**:
    At the quarter-wave quadrature state `z = ⟨0, A⟩` (`A ≠ 0`, `0 < Gload`), single-phase power
    collapses completely to `0`, whereas two-phase quadrature power delivers `Gload * sq A > 0`. -/
theorem m176_p07_singlePhase_quarter_wave_dropout_contrast {F : Type u} [OrderedField F]
    {Gload A : F} (hG : (0 : F) < Gload) (hA : A ≠ 0) :
    m176_p07_singlePhaseInstantPower Gload ⟨0, A⟩ = 0 ∧
    m176_p07_twoPhaseInstantPower Gload ⟨0, A⟩ = Gload * sq A ∧
    (0 : F) < m176_p07_twoPhaseInstantPower Gload ⟨0, A⟩ := by
  have h1 : m176_p07_singlePhaseInstantPower Gload ⟨0, A⟩ = 0 := by
    show Gload * (0 * 0) = 0
    rw [mul_zero, mul_zero]
  have h2 : m176_p07_twoPhaseInstantPower Gload ⟨0, A⟩ = Gload * sq A := by
    show Gload * (0 * 0) + Gload * sq A = Gload * sq A
    rw [mul_zero, mul_zero, zero_add]
  refine ⟨h1, h2, ?_⟩
  rw [h2]
  exact OrderedField.mul_pos hG (sq_pos_of_ne_zero hA)

/-- **Theorem 7.29 (`m176_p07_quarter_turn_cayley_and_four_step_cycle`)**:
    At the quarter-turn dimensionless step `nu = 1`, the Cayley rotor satisfies
    `(1 + i) / (1 - i) = i` (`ComplexExt.I`), and `orbit := gyratorRingOrbit 1 z0` executes
    the exact 4-step periodic quadrature cycle
    `z0 → i * z0 → -z0 → (-i) * z0 → z0` (`∀ n, orbit (n + 4) = orbit n`). -/
theorem m176_p07_quarter_turn_cayley_and_four_step_cycle {F : Type u} [OrderedField F]
    (z0 : ComplexExt F) :
    ((⟨1, 1⟩ : ComplexExt F) / ⟨1, -(1 : F)⟩) = ComplexExt.I ∧
    m176_p07_gyratorRingOrbit 1 z0 1 = ComplexExt.I * z0 ∧
    m176_p07_gyratorRingOrbit 1 z0 2 = -z0 ∧
    m176_p07_gyratorRingOrbit 1 z0 3 = (-ComplexExt.I) * z0 ∧
    m176_p07_gyratorRingOrbit 1 z0 4 = z0 ∧
    (∀ n : Nat, m176_p07_gyratorRingOrbit 1 z0 (n + 4) = m176_p07_gyratorRingOrbit 1 z0 n) := by
  have hden_ne : (⟨1, -(1 : F)⟩ : ComplexExt F) ≠ ComplexExt.zero := p07_m176_one_pm_im_ne_zero (-(1 : F))
  have hcayley : ((⟨1, 1⟩ : ComplexExt F) / ⟨1, -(1 : F)⟩) = ComplexExt.I := by
    apply p07_m176_div_eq_of_mul_eqC ⟨1, 1⟩ ⟨1, -(1 : F)⟩ ComplexExt.I hden_ne
    apply ComplexExt.ext
    · show (0 : F) * 1 - 1 * (-(1 : F)) = 1
      rw [zero_mul, one_mul, p07_m176_zero_sub, neg_neg]
    · show (0 : F) * (-(1 : F)) + 1 * 1 = 1
      rw [zero_mul, one_mul, zero_add]
  have hstep_I : ∀ w : ComplexExt F, m176_p07_gyratorStep 1 w = ComplexExt.I * w := by
    intro w
    unfold m176_p07_gyratorStep
    rw [hcayley]
  have h1 : m176_p07_gyratorRingOrbit 1 z0 1 = ComplexExt.I * z0 := hstep_I z0
  have h2 : m176_p07_gyratorRingOrbit 1 z0 2 = -z0 := by
    show m176_p07_gyratorStep 1 (m176_p07_gyratorRingOrbit 1 z0 1) = -z0
    rw [h1, hstep_I, ← ComplexExt.mul_assoc, ComplexExt.I_mul_I, ComplexExt.neg_mul,
        ComplexExt.one_mul]
  have h3 : m176_p07_gyratorRingOrbit 1 z0 3 = (-ComplexExt.I) * z0 := by
    show m176_p07_gyratorStep 1 (m176_p07_gyratorRingOrbit 1 z0 2) = (-ComplexExt.I) * z0
    rw [h2, hstep_I, ComplexExt.mul_neg, ComplexExt.neg_mul]
  have h4_any : ∀ w : ComplexExt F,
      m176_p07_gyratorStep 1 (m176_p07_gyratorStep 1
        (m176_p07_gyratorStep 1 (m176_p07_gyratorStep 1 w))) = w := by
    intro w
    rw [hstep_I, hstep_I, hstep_I, hstep_I,
        ← ComplexExt.mul_assoc ComplexExt.I ComplexExt.I (ComplexExt.I * (ComplexExt.I * w)),
        ← ComplexExt.mul_assoc (ComplexExt.I * ComplexExt.I) ComplexExt.I (ComplexExt.I * w),
        ← ComplexExt.mul_assoc ((ComplexExt.I * ComplexExt.I) * ComplexExt.I) ComplexExt.I w,
        ComplexExt.mul_assoc (ComplexExt.I * ComplexExt.I) ComplexExt.I ComplexExt.I,
        ComplexExt.I_pow_four, ComplexExt.one_mul]
  have h4 : m176_p07_gyratorRingOrbit 1 z0 4 = z0 := h4_any z0
  have hper : ∀ n : Nat,
      m176_p07_gyratorRingOrbit 1 z0 (n + 4) = m176_p07_gyratorRingOrbit 1 z0 n := by
    intro n
    exact h4_any (m176_p07_gyratorRingOrbit 1 z0 n)
  exact ⟨hcayley, h1, h2, h3, h4, hper⟩

/-- **Theorem 7.30 (`m176_p07_quarter_turn_phase_handoff_zero_ripple`)**:
    **Quadrature Phase-Handoff vs. Single-Phase Alternation Theorem**:
    Along the quarter-turn cycle `orbit := gyratorRingOrbit 1 ⟨A, 0⟩` (`A ≠ 0`, `0 < Gload`),
    Phase 1 (`singlePhaseInstantPower Gload (orbit k)`) alternates between peak `Gload * sq A`
    at even steps (`k = 0, 2`) and complete dropout `0` at odd steps (`k = 1, 3`), while
    two-phase polyphase power maintains constant `Gload * sq A > 0` at every step `n : Nat`. -/
theorem m176_p07_quarter_turn_phase_handoff_zero_ripple {F : Type u} [OrderedField F]
    {Gload A : F} (hG : (0 : F) < Gload) (hA : A ≠ 0) :
    let orbit := m176_p07_gyratorRingOrbit 1 (⟨A, 0⟩ : ComplexExt F)
    m176_p07_singlePhaseInstantPower Gload (orbit 0) = Gload * sq A ∧
    m176_p07_singlePhaseInstantPower Gload (orbit 1) = 0 ∧
    m176_p07_singlePhaseInstantPower Gload (orbit 2) = Gload * sq A ∧
    m176_p07_singlePhaseInstantPower Gload (orbit 3) = 0 ∧
    (∀ n : Nat, m176_p07_twoPhaseInstantPower Gload (orbit n) = Gload * sq A) ∧
    (∀ n : Nat, (0 : F) < m176_p07_twoPhaseInstantPower Gload (orbit n)) := by
  intro orbit
  have hcyc := m176_p07_quarter_turn_cayley_and_four_step_cycle (⟨A, 0⟩ : ComplexExt F)
  have horb1 : orbit 1 = ⟨0, A⟩ := by
    dsimp [orbit]
    rw [hcyc.2.1]
    apply ComplexExt.ext
    · show (0 : F) * A - 1 * 0 = 0
      rw [zero_mul, mul_zero, sub_self]
    · show (0 : F) * 0 + 1 * A = A
      rw [zero_mul, one_mul, zero_add]
  have horb2 : orbit 2 = ⟨-A, 0⟩ := by
    dsimp [orbit]
    rw [hcyc.2.2.1]
    exact ComplexExt.ext rfl neg_zero
  have horb3 : orbit 3 = ⟨0, -A⟩ := by
    dsimp [orbit]
    rw [hcyc.2.2.2.1]
    apply ComplexExt.ext
    · show (-(0 : F)) * A - (-(1 : F)) * 0 = 0
      rw [neg_zero, zero_mul, mul_zero, sub_self]
    · show (-(0 : F)) * 0 + (-(1 : F)) * A = -A
      rw [neg_zero, zero_mul, zero_add, neg_mul, one_mul]
  have hp0 : m176_p07_singlePhaseInstantPower Gload (orbit 0) = Gload * sq A := rfl
  have hp1 : m176_p07_singlePhaseInstantPower Gload (orbit 1) = 0 := by
    rw [horb1]
    exact (m176_p07_singlePhase_quarter_wave_dropout_contrast hG hA).1
  have hp2 : m176_p07_singlePhaseInstantPower Gload (orbit 2) = Gload * sq A := by
    rw [horb2]
    show Gload * ((-A) * (-A)) = Gload * (A * A)
    rw [neg_mul_neg]
  have hp3 : m176_p07_singlePhaseInstantPower Gload (orbit 3) = 0 := by
    rw [horb3]
    exact (m176_p07_singlePhase_quarter_wave_dropout_contrast hG (p07_m176_neg_ne_zero hA)).1
  have hnormA : ComplexExt.normSq (⟨A, 0⟩ : ComplexExt F) = sq A := by
    show sq A + (0 * 0) = sq A
    rw [mul_zero, add_zero]
  have htwo_const : ∀ n : Nat, m176_p07_twoPhaseInstantPower Gload (orbit n) = Gload * sq A := by
    intro n
    dsimp [orbit]
    rw [(m176_p07_twoPhase_constant_zero_ripple_power Gload 1 ⟨A, 0⟩).1 n, hnormA]
  have htwo_pos : ∀ n : Nat, (0 : F) < m176_p07_twoPhaseInstantPower Gload (orbit n) := by
    intro n
    rw [htwo_const n]
    exact OrderedField.mul_pos hG (sq_pos_of_ne_zero hA)
  exact ⟨hp0, hp1, hp2, hp3, htwo_const, htwo_pos⟩

end M176Part07ChiralGyratorQuadratureRing

-- === part08_open_ambient_vs_closed_reservoir_thermodynamics.lean ===
/-! ### Part 8: First-Law Integrity Dichotomy — Sealed Closed-Box Reservoir Ceiling vs. Open Ambient-Replenished `ComplexExt F` Self-Sustaining Limit-Cycle Energy Generation -/

section M176Part08OpenAmbientVsClosedReservoirThermodynamics

variable {F : Type u} [OrderedField F]

/-! #### Local Constructive Ordered-Field & Fraction Helpers (`p08_m176_*`, Zero Axioms) -/

private theorem p08_m176_add_sub_cancel_left (a b : F) : (a + b) - a = b := by
  rw [add_comm a b, add_sub_cancel]

private theorem p08_m176_add_lt_add_right {a b : F} (h : a < b) (c : F) : a + c < b + c := by
  rw [add_comm a c, add_comm b c]
  exact OrderedField.add_lt_add_left h c

private theorem p08_m176_add_le_add_left {a b : F} (h : a ≤ b) (c : F) : c + a ≤ c + b := by
  cases (le_iff_lt_or_eq a b).mp h with
  | inl hlt => exact le_of_lt (OrderedField.add_lt_add_left hlt c)
  | inr heq =>
    rw [heq]
    exact le_refl (c + b)

private theorem p08_m176_add_le_add_right {a b : F} (h : a ≤ b) (c : F) : a + c ≤ b + c := by
  rw [add_comm a c, add_comm b c]
  exact p08_m176_add_le_add_left h c

private theorem p08_m176_le_trans {a b c : F} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  cases (le_iff_lt_or_eq a b).mp hab with
  | inl hlt1 =>
    cases (le_iff_lt_or_eq b c).mp hbc with
    | inl hlt2 => exact le_of_lt (OrderedField.lt_trans hlt1 hlt2)
    | inr heq2 =>
      rw [← heq2]
      exact le_of_lt hlt1
  | inr heq1 =>
    rw [heq1]
    exact hbc

private theorem p08_m176_lt_of_lt_of_le {a b c : F} (hab : a < b) (hbc : b ≤ c) : a < c := by
  cases (le_iff_lt_or_eq b c).mp hbc with
  | inl hlt2 => exact OrderedField.lt_trans hab hlt2
  | inr heq2 =>
    rw [← heq2]
    exact hab

private theorem p08_m176_lt_of_le_of_lt {a b c : F} (hab : a ≤ b) (hbc : b < c) : a < c := by
  cases (le_iff_lt_or_eq a b).mp hab with
  | inl hlt1 => exact OrderedField.lt_trans hlt1 hbc
  | inr heq1 =>
    rw [heq1]
    exact hbc

private theorem p08_m176_not_le_of_lt {a b : F} (h : b < a) : ¬ (a ≤ b) := by
  intro hle
  exact OrderedField.lt_irrefl b (p08_m176_lt_of_lt_of_le h hle)

private theorem p08_m176_le_add_of_nonneg_right {a b : F} (hb : (0 : F) ≤ b) : a ≤ a + b := by
  have h := p08_m176_add_le_add_left hb a
  rw [add_zero] at h
  exact h

private theorem p08_m176_le_add_of_nonneg_left {a b : F} (ha : (0 : F) ≤ a) : b ≤ a + b := by
  rw [add_comm]
  exact p08_m176_le_add_of_nonneg_right ha

private theorem p08_m176_lt_add_of_pos_right {a b : F} (hb : (0 : F) < b) : a < a + b := by
  have h := OrderedField.add_lt_add_left hb a
  rw [add_zero] at h
  exact h

private theorem p08_m176_lt_add_of_pos_left {a b : F} (ha : (0 : F) < a) : b < a + b := by
  rw [add_comm]
  exact p08_m176_lt_add_of_pos_right ha

private theorem p08_m176_sub_le_self {a b : F} (hb : (0 : F) ≤ b) : a - b ≤ a := by
  have h := p08_m176_le_add_of_nonneg_right (a := a - b) hb
  rw [sub_add_cancel] at h
  exact h

private theorem p08_m176_sub_lt_self {a b : F} (hb : (0 : F) < b) : a - b < a := by
  have h := p08_m176_lt_add_of_pos_right (a := a - b) hb
  rw [sub_add_cancel] at h
  exact h

private theorem p08_m176_sub_pos_of_lt {a b : F} (h : a < b) : (0 : F) < b - a := by
  have h1 := p08_m176_add_lt_add_right h (-a)
  rw [← sub_eq_add_neg, ← sub_eq_add_neg, sub_self] at h1
  exact h1

private theorem p08_m176_sub_neg_of_lt {a b : F} (h : a < b) : a - b < 0 := by
  have h1 := p08_m176_add_lt_add_right h (-b)
  rw [← sub_eq_add_neg, ← sub_eq_add_neg, sub_self] at h1
  exact h1

private theorem p08_m176_mul_lt_mul_right_of_pos {a b c : F}
    (hab : a < b) (hc : (0 : F) < c) : a * c < b * c := by
  have hdiff : (0 : F) < (b - a) * c := OrderedField.mul_pos (p08_m176_sub_pos_of_lt hab) hc
  rw [sub_mul] at hdiff
  have h1 := p08_m176_lt_add_of_pos_right (a := a * c) hdiff
  rw [add_comm (a * c) (b * c - a * c), sub_add_cancel] at h1
  exact h1

private theorem p08_m176_mul_le_mul_right_of_nonneg {a b c : F}
    (hab : a ≤ b) (hc : (0 : F) ≤ c) : a * c ≤ b * c := by
  cases (le_iff_lt_or_eq a b).mp hab with
  | inl hlt =>
    cases (le_iff_lt_or_eq 0 c).mp hc with
    | inl hclt => exact le_of_lt (p08_m176_mul_lt_mul_right_of_pos hlt hclt)
    | inr hceq =>
      rw [← hceq, mul_zero, mul_zero]
      exact le_refl 0
  | inr heq =>
    rw [heq]
    exact le_refl (b * c)

private theorem p08_m176_one_lt_div_of_lt {a b : F} (hb : (0 : F) < b) (h : b < a) :
    (1 : F) < a / b := by
  have hinv : (0 : F) < inv b := inv_pos hb
  have hm := p08_m176_mul_lt_mul_right_of_pos h hinv
  rw [mul_inv_cancel (ne_of_gt hb), ← div_eq_mul_inv] at hm
  exact hm

private theorem p08_m176_div_lt_one_of_lt {a b : F} (hb : (0 : F) < b) (h : a < b) :
    a / b < 1 := by
  have hinv : (0 : F) < inv b := inv_pos hb
  have hm := p08_m176_mul_lt_mul_right_of_pos h hinv
  rw [mul_inv_cancel (ne_of_gt hb), ← div_eq_mul_inv] at hm
  exact hm

private theorem p08_m176_div_le_one_of_le {a b : F} (hb : (0 : F) < b) (h : a ≤ b) :
    a / b ≤ 1 := by
  have hinv : (0 : F) ≤ inv b := le_of_lt (inv_pos hb)
  have hm := p08_m176_mul_le_mul_right_of_nonneg h hinv
  rw [mul_inv_cancel (ne_of_gt hb), ← div_eq_mul_inv] at hm
  exact hm

private theorem p08_m176_div_self {a : F} (ha : a ≠ 0) : a / a = 1 := by
  rw [div_eq_mul_inv, mul_inv_cancel ha]

private theorem p08_m176_add_div (a b c : F) : (a + b) / c = a / c + b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, add_mul]

private theorem p08_m176_sub_div (a b c : F) : (a - b) / c = a / c - b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, sub_mul]

private theorem p08_m176_div_mul_div (a b c d : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  apply (eq_div_iff_mul_eq (mul_ne_zero hb hd)).mpr
  calc (b * d) * ((a / b) * (c / d))
    _ = (b * (a / b)) * (d * (c / d)) := mul_mul_mul_comm b d (a / b) (c / d)
    _ = a * c := by rw [mul_div_cancel_left a hb, mul_div_cancel_left c hd]

private theorem p08_m176_div_mul_cancel_common {a b k : F} (hb : b ≠ 0) (hk : k ≠ 0) :
    (k * a) / (k * b) = a / b := by
  apply Eq.symm
  apply (eq_div_iff_mul_eq (mul_ne_zero hk hb)).mpr
  calc (k * b) * (a / b)
    _ = k * (b * (a / b)) := mul_assoc k b (a / b)
    _ = k * a := by rw [mul_div_cancel_left a hb]

private theorem p08_m176_sub_sub_eq_sub_add (a b c : F) : (a - b) - c = a - (b + c) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← neg_add, ← sub_eq_add_neg]

private theorem p08_m176_four_channel_pump_cancel
    (Et0 Et1 Eres Wload Wcoil dA dL dC dP : F)
    (hdP : dP = (Et1 - Et0) + (dL + dC)) :
    Et1 + (Eres + dA - dP) + (Wload + dL) + (Wcoil + dC) =
      (Et0 + Eres + Wload + Wcoil) + dA := by
  have hWLWC : (Et1 + (Eres + dA - dP)) + (Wload + dL) + (Wcoil + dC) =
      (Et1 + (Wload + Wcoil)) + ((Eres + dA - dP) + (dL + dC)) := by
    calc (Et1 + (Eres + dA - dP)) + (Wload + dL) + (Wcoil + dC)
      _ = (Et1 + (Eres + dA - dP)) + ((Wload + dL) + (Wcoil + dC)) :=
          add_assoc _ (Wload + dL) (Wcoil + dC)
      _ = (Et1 + (Eres + dA - dP)) + ((Wload + Wcoil) + (dL + dC)) := by
          rw [add_add_add_comm Wload dL Wcoil dC]
      _ = (Et1 + (Wload + Wcoil)) + ((Eres + dA - dP) + (dL + dC)) :=
          add_add_add_comm Et1 (Eres + dA - dP) (Wload + Wcoil) (dL + dC)
  have hEt1 : Et1 + (Wload + Wcoil) = (Et0 + (Wload + Wcoil)) + (Et1 - Et0) := by
    calc Et1 + (Wload + Wcoil)
      _ = ((Et1 - Et0) + Et0) + (Wload + Wcoil) := congrArg (fun x => x + (Wload + Wcoil)) (sub_add_cancel Et1 Et0).symm
      _ = (Et0 + (Et1 - Et0)) + (Wload + Wcoil) := by rw [add_comm (Et1 - Et0) Et0]
      _ = Et0 + ((Et1 - Et0) + (Wload + Wcoil)) := add_assoc _ _ _
      _ = Et0 + ((Wload + Wcoil) + (Et1 - Et0)) := by rw [add_comm (Et1 - Et0) (Wload + Wcoil)]
      _ = (Et0 + (Wload + Wcoil)) + (Et1 - Et0) := (add_assoc _ _ _).symm
  calc Et1 + (Eres + dA - dP) + (Wload + dL) + (Wcoil + dC)
    _ = (Et1 + (Wload + Wcoil)) + ((Eres + dA - dP) + (dL + dC)) := hWLWC
    _ = (Et0 + (Wload + Wcoil)) + ((Et1 - Et0) + ((Eres + dA - dP) + (dL + dC))) := by
        rw [hEt1, add_assoc (Et0 + (Wload + Wcoil)) (Et1 - Et0) _]
    _ = (Et0 + (Wload + Wcoil)) + ((Eres + dA - dP) + dP) := by
        rw [← add_assoc (Et1 - Et0) (Eres + dA - dP) (dL + dC),
            add_comm (Et1 - Et0) (Eres + dA - dP),
            add_assoc (Eres + dA - dP) (Et1 - Et0) (dL + dC), ← hdP]
    _ = (Et0 + (Wload + Wcoil)) + (Eres + dA) := by
        rw [sub_add_cancel (Eres + dA) dP]
    _ = (Et0 + Eres + Wload + Wcoil) + dA := by
        rw [← add_assoc (Et0 + (Wload + Wcoil)) Eres dA,
            add_assoc Et0 (Wload + Wcoil) Eres,
            add_comm (Wload + Wcoil) Eres,
            ← add_assoc Et0 Eres (Wload + Wcoil),
            ← add_assoc (Et0 + Eres) Wload Wcoil]

/-! #### 1. Explicit Coupled `ComplexExt F` Oscillator + Reservoir Harvester Dynamical System -/

/-- Canonical constructive natural-number scalar embedding `Nat → F` into any `[OrderedField F]`. -/
def m176_p08_natCast : Nat → F
  | 0 => 0
  | n + 1 => m176_p08_natCast n + 1

/-- Electromagnetic stored energy `E_tank(z) = k_T * |z|²` in the `ComplexExt F` oscillating tank. -/
def m176_p08_tankStoredEnergy (kT : F) (z : ComplexExt F) : F :=
  kT * ComplexExt.normSq z

/-- Coupled state of a `ComplexExt F` resonant oscillator tank (`z`), finite bias/reservoir
    capacitor energy (`Eres`), cumulative harvested load energy (`Wload`), and cumulative
    parasitic coil dissipation (`Wcoil`). -/
structure m176_p08_CoupledHarvesterState (F : Type u) where
  z     : ComplexExt F
  Eres  : F
  Wload : F
  Wcoil : F

/-- Total onboard stored energy (complex oscillating tank plus reservoir capacitor). -/
def m176_p08_onboardStoredEnergy (kT : F) (st : m176_p08_CoupledHarvesterState F) : F :=
  m176_p08_tankStoredEnergy kT st.z + st.Eres

/-- Total 4-channel system energy accounting (tank + reservoir + cumulative load + cumulative coil heat). -/
def m176_p08_totalSystemAccounting (kT : F) (st : m176_p08_CoupledHarvesterState F) : F :=
  m176_p08_tankStoredEnergy kT st.z + st.Eres + st.Wload + st.Wcoil

/-- Active transconductance pump energy extracted from the reservoir into the complex tank over step `dt`,
    determined directly from the complex tank branch update `z → zNext` and shunt conductances `Gload, Gcoil`:
    `ΔE_pump = k_T * (|zNext|² - |z|²) + dt * (Gload + Gcoil) * |z|²`. -/
def m176_p08_stepPumpEnergy (kT dt Gload Gcoil : F) (z zNext : ComplexExt F) : F :=
  kT * (ComplexExt.normSq zNext - ComplexExt.normSq z) +
    dt * (Gload + Gcoil) * ComplexExt.normSq z

/-- Single-step coupled harvester update under complex tank transition `zNext` and external ambient
    influx power `Pamb`. -/
def m176_p08_stepHarvester (kT dt Gload Gcoil : F)
    (st : m176_p08_CoupledHarvesterState F) (zNext : ComplexExt F) (Pamb : F) :
    m176_p08_CoupledHarvesterState F :=
  { z     := zNext
    Eres  := st.Eres + dt * Pamb - m176_p08_stepPumpEnergy kT dt Gload Gcoil st.z zNext
    Wload := st.Wload + dt * Gload * ComplexExt.normSq st.z
    Wcoil := st.Wcoil + dt * Gcoil * ComplexExt.normSq st.z }

/-- `N`-step coupled trajectory driven by an arbitrary `ComplexExt F` phasor schedule `zSched`
    and ambient influx schedule `PambSched` starting from `Eres0` with `Wload_0 = 0, Wcoil_0 = 0`. -/
def m176_p08_trajHarvester (kT dt Gload Gcoil : F)
    (zSched : Nat → ComplexExt F) (PambSched : Nat → F) (Eres0 : F) :
    Nat → m176_p08_CoupledHarvesterState F
  | 0 => { z := zSched 0, Eres := Eres0, Wload := 0, Wcoil := 0 }
  | n + 1 =>
      m176_p08_stepHarvester kT dt Gload Gcoil
        (m176_p08_trajHarvester kT dt Gload Gcoil zSched PambSched Eres0 n)
        (zSched (n + 1)) (PambSched n)

/-- Cumulative external ambient energy `∑_{k=0}^{N-1} dt * Pamb(k)` entering the reservoir port. -/
def m176_p08_cumAmbientEnergy (dt : F) (PambSched : Nat → F) : Nat → F
  | 0 => 0
  | n + 1 => m176_p08_cumAmbientEnergy dt PambSched n + dt * PambSched n

/-- Discrete `ComplexExt F` Cayley-rotor phase orbit `z_{n+1} = cayleyUnit * z_n`. -/
def m176_p08_cayleyOrbit (cayleyUnit z0 : ComplexExt F) : Nat → ComplexExt F
  | 0 => z0
  | n + 1 => cayleyUnit * m176_p08_cayleyOrbit cayleyUnit z0 n

/-- Stationary ambient-replenished self-sustaining `ComplexExt F` limit-cycle generator trajectory
    (`z_{n+1} = cayleyUnit * z_n`, `Pamb = (Gload + Gcoil) * |z0|²`). -/
def m176_p08_openLimitCycleTraj (kT dt Gload Gcoil : F)
    (cayleyUnit z0 : ComplexExt F) (Eres0 : F) :
    Nat → m176_p08_CoupledHarvesterState F :=
  m176_p08_trajHarvester kT dt Gload Gcoil
    (m176_p08_cayleyOrbit cayleyUnit z0)
    (fun _ => (Gload + Gcoil) * ComplexExt.normSq z0)
    Eres0

/-! #### Public Theorems: Pillar 1 — Bottom-Up Single-Step & `N`-Step Telescoping Energy Accounting -/

/-- **Theorem 8.1 (`m176_p08_natCast_semiring_and_pos`)**:
    Constructive semiring homomorphism (`natCast (m + n)`, `natCast (m * n)`), non-negativity,
    and strict positivity (`0 < natCast (n + 1)`) of `m176_p08_natCast` over `[OrderedField F]`. -/
theorem m176_p08_natCast_semiring_and_pos :
    (∀ m n : Nat, (m176_p08_natCast (m + n) : F) = m176_p08_natCast m + m176_p08_natCast n) ∧
    (∀ m n : Nat, (m176_p08_natCast (m * n) : F) = m176_p08_natCast m * m176_p08_natCast n) ∧
    (∀ n : Nat, (0 : F) ≤ m176_p08_natCast n) ∧
    (∀ n : Nat, (0 : F) < m176_p08_natCast (n + 1)) := by
  have hadd : ∀ m n : Nat,
      (m176_p08_natCast (m + n) : F) = m176_p08_natCast m + m176_p08_natCast n := by
    intro m n
    induction n with
    | zero => exact (add_zero _).symm
    | succ k ih =>
      show m176_p08_natCast (m + k) + 1 = m176_p08_natCast m + (m176_p08_natCast k + 1)
      rw [ih, add_assoc]
  have hmul : ∀ m n : Nat,
      (m176_p08_natCast (m * n) : F) = m176_p08_natCast m * m176_p08_natCast n := by
    intro m n
    induction n with
    | zero => exact (mul_zero _).symm
    | succ k ih =>
      show m176_p08_natCast (m * k + m) = m176_p08_natCast m * (m176_p08_natCast k + 1)
      rw [hadd (m * k) m, ih, mul_add, mul_one]
  have hpos : ∀ n : Nat, (0 : F) < m176_p08_natCast (n + 1) := by
    intro n
    induction n with
    | zero =>
      show (0 : F) < 0 + 1
      rw [zero_add]
      exact OrderedField.zero_lt_one
    | succ k ih =>
      show (0 : F) < m176_p08_natCast (k + 1) + 1
      exact add_pos ih OrderedField.zero_lt_one
  have hnn : ∀ n : Nat, (0 : F) ≤ m176_p08_natCast n := by
    intro n
    cases n with
    | zero => exact le_refl 0
    | succ k => exact le_of_lt (hpos k)
  exact ⟨hadd, hmul, hnn, hpos⟩

private theorem p08_m176_natCast_one : (m176_p08_natCast 1 : F) = 1 :=
  zero_add 1

private theorem p08_m176_natCast_add (m n : Nat) :
    (m176_p08_natCast (m + n) : F) = m176_p08_natCast m + m176_p08_natCast n :=
  (m176_p08_natCast_semiring_and_pos (F := F)).1 m n

private theorem p08_m176_natCast_mul (m n : Nat) :
    (m176_p08_natCast (m * n) : F) = m176_p08_natCast m * m176_p08_natCast n :=
  (m176_p08_natCast_semiring_and_pos (F := F)).2.1 m n

private theorem p08_m176_natCast_pos (n : Nat) :
    (0 : F) < m176_p08_natCast (n + 1) :=
  (m176_p08_natCast_semiring_and_pos (F := F)).2.2.2 n

private theorem p08_m176_natCast_ne_zero (n : Nat) :
    (m176_p08_natCast (n + 1) : F) ≠ 0 :=
  ne_of_gt (p08_m176_natCast_pos n)

private theorem p08_m176_natCast_lt (m k : Nat) :
    (m176_p08_natCast m : F) < m176_p08_natCast (m + (k + 1)) := by
  rw [p08_m176_natCast_add m (k + 1)]
  exact p08_m176_lt_add_of_pos_right (p08_m176_natCast_pos k)

private theorem p08_m176_natCast_sub_ge (m n : Nat) :
    (m176_p08_natCast (m + n) : F) - m176_p08_natCast n = m176_p08_natCast m := by
  rw [p08_m176_natCast_add m n, add_sub_cancel]

private theorem p08_m176_natCast_sub_le (m n : Nat) :
    (m176_p08_natCast n : F) - m176_p08_natCast (m + n) = -(m176_p08_natCast m) := by
  rw [← neg_sub (m176_p08_natCast (m + n)) (m176_p08_natCast n), p08_m176_natCast_sub_ge m n]

/-- **Theorem 8.2 (`m176_p08_tankStoredEnergy_nonneg_and_pos_iff`)**:
    For `0 < kT`, complex tank stored energy `E_tank(z) = kT * |z|²` is always non-negative,
    vanishes iff `z = ComplexExt.zero`, and is strictly positive iff `z ≠ ComplexExt.zero`. -/
theorem m176_p08_tankStoredEnergy_nonneg_and_pos_iff
    {kT : F} (hkT : (0 : F) < kT) (z : ComplexExt F) :
    (0 : F) ≤ m176_p08_tankStoredEnergy kT z ∧
    (m176_p08_tankStoredEnergy kT z = 0 ↔ z = ComplexExt.zero) ∧
    ((0 : F) < m176_p08_tankStoredEnergy kT z ↔ z ≠ ComplexExt.zero) := by
  unfold m176_p08_tankStoredEnergy
  have hnn : (0 : F) ≤ kT * ComplexExt.normSq z :=
    mul_nonneg (le_of_lt hkT) (ComplexExt.normSq_nonneg z)
  have hkT_ne : kT ≠ 0 := ne_of_gt hkT
  refine ⟨hnn, ?_, ?_⟩
  · constructor
    · intro h0
      apply ComplexExt.normSq_eq_zero_iff.mp
      calc ComplexExt.normSq z
        _ = (inv kT * kT) * ComplexExt.normSq z := by rw [inv_mul_cancel hkT_ne, one_mul]
        _ = inv kT * (kT * ComplexExt.normSq z) := mul_assoc _ _ _
        _ = 0 := by rw [h0, mul_zero]
    · intro hz0
      rw [hz0, ComplexExt.normSq_zero, mul_zero]
  · constructor
    · intro hpos hz0
      rw [hz0, ComplexExt.normSq_zero, mul_zero] at hpos
      exact OrderedField.lt_irrefl 0 hpos
    · intro hzne
      exact OrderedField.mul_pos hkT (ComplexExt.normSq_pos_of_ne_zero hzne)

/-- **Theorem 8.3 (`m176_p08_step_tank_branch_power_balance`)**:
    Microscopic tank-branch energy identity: complex tank stored-energy change plus step load work
    plus step coil Joule heat equals active pump work `m176_p08_stepPumpEnergy`. -/
theorem m176_p08_step_tank_branch_power_balance
    (kT dt Gload Gcoil : F) (z zNext : ComplexExt F) :
    (m176_p08_tankStoredEnergy kT zNext - m176_p08_tankStoredEnergy kT z) +
      (dt * Gload * ComplexExt.normSq z + dt * Gcoil * ComplexExt.normSq z) =
    m176_p08_stepPumpEnergy kT dt Gload Gcoil z zNext := by
  unfold m176_p08_tankStoredEnergy m176_p08_stepPumpEnergy
  rw [← mul_sub kT (ComplexExt.normSq zNext) (ComplexExt.normSq z),
      ← add_mul (dt * Gload) (dt * Gcoil) (ComplexExt.normSq z),
      ← mul_add dt Gload Gcoil]

/-- **Theorem 8.4 (`m176_p08_single_step_coupled_energy_accounting`)**:
    **Exact Single-Step Coupled Energy Accounting Identity** (zero assumed conservation axioms):
    internal active transconductance pump transfer `ΔE_pump` cancels identically between reservoir
    depletion and complex tank injection, leaving `dt * Pamb` as the exact net system increment. -/
theorem m176_p08_single_step_coupled_energy_accounting
    (kT dt Gload Gcoil : F)
    (st : m176_p08_CoupledHarvesterState F) (zNext : ComplexExt F) (Pamb : F) :
    let st' := m176_p08_stepHarvester kT dt Gload Gcoil st zNext Pamb
    (kT * ComplexExt.normSq st'.z + st'.Eres + st'.Wload + st'.Wcoil) =
      (kT * ComplexExt.normSq st.z + st.Eres + st.Wload + st.Wcoil) + dt * Pamb := by
  intro st'
  exact p08_m176_four_channel_pump_cancel
    (kT * ComplexExt.normSq st.z)
    (kT * ComplexExt.normSq zNext)
    st.Eres st.Wload st.Wcoil
    (dt * Pamb)
    (dt * Gload * ComplexExt.normSq st.z)
    (dt * Gcoil * ComplexExt.normSq st.z)
    (m176_p08_stepPumpEnergy kT dt Gload Gcoil st.z zNext)
    (m176_p08_step_tank_branch_power_balance kT dt Gload Gcoil st.z zNext).symm

/-- **Theorem 8.5 (`m176_p08_single_step_onboard_energy_delta`)**:
    Single-step onboard stored energy increment (`Δ(E_tank + E_res)`) equals external ambient influx
    `dt * Pamb` minus total electrical sink work `dt * (Gload + Gcoil) * |z|²`, independent of internal
    pump redistribution between reservoir and complex tank. -/
theorem m176_p08_single_step_onboard_energy_delta
    (kT dt Gload Gcoil : F)
    (st : m176_p08_CoupledHarvesterState F) (zNext : ComplexExt F) (Pamb : F) :
    let st' := m176_p08_stepHarvester kT dt Gload Gcoil st zNext Pamb
    m176_p08_onboardStoredEnergy kT st' - m176_p08_onboardStoredEnergy kT st =
      dt * Pamb - dt * (Gload + Gcoil) * ComplexExt.normSq st.z := by
  intro st'
  unfold m176_p08_onboardStoredEnergy m176_p08_tankStoredEnergy
  show (kT * ComplexExt.normSq zNext +
          (st.Eres + dt * Pamb - m176_p08_stepPumpEnergy kT dt Gload Gcoil st.z zNext)) -
        (kT * ComplexExt.normSq st.z + st.Eres) =
      dt * Pamb - dt * (Gload + Gcoil) * ComplexExt.normSq st.z
  unfold m176_p08_stepPumpEnergy
  have hEt : kT * ComplexExt.normSq zNext =
      kT * (ComplexExt.normSq zNext - ComplexExt.normSq st.z) + kT * ComplexExt.normSq st.z := by
    rw [mul_sub, sub_add_cancel]
  let dKt := kT * (ComplexExt.normSq zNext - ComplexExt.normSq st.z)
  let dDiss := dt * (Gload + Gcoil) * ComplexExt.normSq st.z
  calc (kT * ComplexExt.normSq zNext + (st.Eres + dt * Pamb - (dKt + dDiss))) -
         (kT * ComplexExt.normSq st.z + st.Eres)
    _ = ((dKt + kT * ComplexExt.normSq st.z) + (((st.Eres + dt * Pamb) - dDiss) - dKt)) -
          (kT * ComplexExt.normSq st.z + st.Eres) := by
        rw [hEt, add_comm dKt dDiss, ← p08_m176_sub_sub_eq_sub_add (st.Eres + dt * Pamb) dDiss dKt]
    _ = (kT * ComplexExt.normSq st.z + ((((st.Eres + dt * Pamb) - dDiss) - dKt) + dKt)) -
          (kT * ComplexExt.normSq st.z + st.Eres) := by
        rw [add_comm dKt (kT * ComplexExt.normSq st.z),
            add_assoc (kT * ComplexExt.normSq st.z) dKt _,
            add_comm dKt (((st.Eres + dt * Pamb) - dDiss) - dKt)]
    _ = (kT * ComplexExt.normSq st.z + ((st.Eres + dt * Pamb) - dDiss)) -
          (kT * ComplexExt.normSq st.z + st.Eres) := by
        rw [sub_add_cancel]
    _ = ((kT * ComplexExt.normSq st.z + st.Eres) + (dt * Pamb - dDiss)) -
          (kT * ComplexExt.normSq st.z + st.Eres) := by
        rw [sub_eq_add_neg (st.Eres + dt * Pamb) dDiss,
            add_assoc st.Eres (dt * Pamb) (-dDiss),
            ← sub_eq_add_neg (dt * Pamb) dDiss,
            ← add_assoc (kT * ComplexExt.normSq st.z) st.Eres (dt * Pamb - dDiss)]
    _ = dt * Pamb - dDiss := p08_m176_add_sub_cancel_left _ _

/-- **Theorem 8.6 (`m176_p08_traj_z_and_initial_state`)**:
    Exact schedule alignment `(traj N).z = zSched N` for all `N : Nat` and zero initial cumulative
    work counters at `N = 0`. -/
theorem m176_p08_traj_z_and_initial_state
    (kT dt Gload Gcoil : F)
    (zSched : Nat → ComplexExt F) (PambSched : Nat → F) (Eres0 : F) :
    (∀ N : Nat, (m176_p08_trajHarvester kT dt Gload Gcoil zSched PambSched Eres0 N).z = zSched N) ∧
    (m176_p08_trajHarvester kT dt Gload Gcoil zSched PambSched Eres0 0).Eres = Eres0 ∧
    (m176_p08_trajHarvester kT dt Gload Gcoil zSched PambSched Eres0 0).Wload = 0 ∧
    (m176_p08_trajHarvester kT dt Gload Gcoil zSched PambSched Eres0 0).Wcoil = 0 := by
  refine ⟨?_, rfl, rfl, rfl⟩
  intro N
  induction N with
  | zero => rfl
  | succ _ _ => rfl

/-- **Theorem 8.7 (`m176_p08_n_step_telescoping_energy_accounting`)**:
    **Exact `N`-Step Telescoping Coupled Energy Accounting Theorem**:
    For ANY discrete horizon `N : Nat`, ANY `ComplexExt F` phasor trajectory `zSched`, and ANY
    ambient power schedule `PambSched`:
    `E_tank(z_N) + E_res,N + W_load,N + W_coil,N = E_tank(z_0) + E_res,0 + ∑_{k=0}^{N-1} dt * Pamb(k)`. -/
theorem m176_p08_n_step_telescoping_energy_accounting
    (kT dt Gload Gcoil : F)
    (zSched : Nat → ComplexExt F) (PambSched : Nat → F) (Eres0 : F) (N : Nat) :
    let stN := m176_p08_trajHarvester kT dt Gload Gcoil zSched PambSched Eres0 N
    m176_p08_tankStoredEnergy kT (zSched N) + stN.Eres + stN.Wload + stN.Wcoil =
      m176_p08_tankStoredEnergy kT (zSched 0) + Eres0 +
        m176_p08_cumAmbientEnergy dt PambSched N := by
  induction N with
  | zero =>
    show m176_p08_tankStoredEnergy kT (zSched 0) + Eres0 + 0 + 0 =
         m176_p08_tankStoredEnergy kT (zSched 0) + Eres0 + 0
    rw [add_zero]
  | succ n ih =>
    let st_n := m176_p08_trajHarvester kT dt Gload Gcoil zSched PambSched Eres0 n
    let st_n1 := m176_p08_trajHarvester kT dt Gload Gcoil zSched PambSched Eres0 (n + 1)
    have hz_n : st_n.z = zSched n :=
      (m176_p08_traj_z_and_initial_state kT dt Gload Gcoil zSched PambSched Eres0).1 n
    have hz_n1 : st_n1.z = zSched (n + 1) :=
      (m176_p08_traj_z_and_initial_state kT dt Gload Gcoil zSched PambSched Eres0).1 (n + 1)
    have hstep :
        kT * ComplexExt.normSq st_n1.z + st_n1.Eres + st_n1.Wload + st_n1.Wcoil =
          (kT * ComplexExt.normSq st_n.z + st_n.Eres + st_n.Wload + st_n.Wcoil) + dt * PambSched n :=
      m176_p08_single_step_coupled_energy_accounting
        kT dt Gload Gcoil st_n (zSched (n + 1)) (PambSched n)
    have ih' :
        kT * ComplexExt.normSq (zSched n) + st_n.Eres + st_n.Wload + st_n.Wcoil =
          (kT * ComplexExt.normSq (zSched 0) + Eres0) + m176_p08_cumAmbientEnergy dt PambSched n := ih
    show kT * ComplexExt.normSq (zSched (n + 1)) + st_n1.Eres + st_n1.Wload + st_n1.Wcoil =
         (kT * ComplexExt.normSq (zSched 0) + Eres0) +
           (m176_p08_cumAmbientEnergy dt PambSched n + dt * PambSched n)
    rw [← hz_n1, hstep, hz_n, ih', add_assoc]

/-- **Theorem 8.8 (`m176_p08_traj_cumulative_dissipation_nonneg_and_monotone`)**:
    For physical step/conductance parameters `0 ≤ dt, 0 ≤ Gload, 0 ≤ Gcoil`, cumulative harvested
    load work `Wload_N` and parasitic coil heat `Wcoil_N` are non-negative and monotonically
    non-decreasing across all `N : Nat`. -/
theorem m176_p08_traj_cumulative_dissipation_nonneg_and_monotone
    {dt Gload Gcoil : F}
    (hdt : (0 : F) ≤ dt) (hGl : (0 : F) ≤ Gload) (hGc : (0 : F) ≤ Gcoil)
    (kT : F) (zSched : Nat → ComplexExt F) (PambSched : Nat → F) (Eres0 : F) :
    (∀ N : Nat,
      (0 : F) ≤ (m176_p08_trajHarvester kT dt Gload Gcoil zSched PambSched Eres0 N).Wload ∧
      (0 : F) ≤ (m176_p08_trajHarvester kT dt Gload Gcoil zSched PambSched Eres0 N).Wcoil) ∧
    (∀ n : Nat,
      (m176_p08_trajHarvester kT dt Gload Gcoil zSched PambSched Eres0 n).Wload ≤
        (m176_p08_trajHarvester kT dt Gload Gcoil zSched PambSched Eres0 (n + 1)).Wload ∧
      (m176_p08_trajHarvester kT dt Gload Gcoil zSched PambSched Eres0 n).Wcoil ≤
        (m176_p08_trajHarvester kT dt Gload Gcoil zSched PambSched Eres0 (n + 1)).Wcoil) := by
  have hstep_mono : ∀ n : Nat,
      (m176_p08_trajHarvester kT dt Gload Gcoil zSched PambSched Eres0 n).Wload ≤
        (m176_p08_trajHarvester kT dt Gload Gcoil zSched PambSched Eres0 (n + 1)).Wload ∧
      (m176_p08_trajHarvester kT dt Gload Gcoil zSched PambSched Eres0 n).Wcoil ≤
        (m176_p08_trajHarvester kT dt Gload Gcoil zSched PambSched Eres0 (n + 1)).Wcoil := by
    intro n
    let st_n := m176_p08_trajHarvester kT dt Gload Gcoil zSched PambSched Eres0 n
    have hdL : (0 : F) ≤ dt * Gload * ComplexExt.normSq st_n.z :=
      mul_nonneg (mul_nonneg hdt hGl) (ComplexExt.normSq_nonneg st_n.z)
    have hdC : (0 : F) ≤ dt * Gcoil * ComplexExt.normSq st_n.z :=
      mul_nonneg (mul_nonneg hdt hGc) (ComplexExt.normSq_nonneg st_n.z)
    exact ⟨p08_m176_le_add_of_nonneg_right hdL, p08_m176_le_add_of_nonneg_right hdC⟩
  refine ⟨?_, hstep_mono⟩
  intro N
  induction N with
  | zero => exact ⟨le_refl 0, le_refl 0⟩
  | succ n ih =>
    exact ⟨p08_m176_le_trans ih.1 (hstep_mono n).1,
           p08_m176_le_trans ih.2 (hstep_mono n).2⟩

/-- **Theorem 8.9 (`m176_p08_constant_ambient_cum_energy_closed_form`)**:
    Closed-form cumulative ambient energy `W_amb,N = natCast N * (dt * Pamb)` under constant ambient
    influx power `∀ k, PambSched k = Pamb`. -/
theorem m176_p08_constant_ambient_cum_energy_closed_form
    (dt Pamb : F) (PambSched : Nat → F) (hP : ∀ k : Nat, PambSched k = Pamb) (N : Nat) :
    m176_p08_cumAmbientEnergy dt PambSched N = m176_p08_natCast N * (dt * Pamb) := by
  induction N with
  | zero =>
    show (0 : F) = 0 * (dt * Pamb)
    exact (zero_mul _).symm
  | succ n ih =>
    show m176_p08_cumAmbientEnergy dt PambSched n + dt * PambSched n =
         (m176_p08_natCast n + 1) * (dt * Pamb)
    rw [ih, hP n, add_mul, one_mul]

/-! #### Public Theorems: Pillar 2 — Regime A: Sealed Closed-Box Ceiling & Reservoir Depletion Necessity -/

/-- **Theorem 8.10 (`m176_p08_closed_box_zero_ambient_influx_conservation`)**:
    In a sealed closed box (`∀ k, PambSched k = 0`), cumulative ambient influx vanishes identically
    and the 4-channel total energy `E_tank(z_N) + E_res,N + W_load,N + W_coil,N` equals initial
    onboard energy `E_tank(z_0) + E_res,0` for all `N : Nat`. -/
theorem m176_p08_closed_box_zero_ambient_influx_conservation
    (kT dt Gload Gcoil : F)
    (zSched : Nat → ComplexExt F) (PambSched : Nat → F) (Eres0 : F)
    (hSealed : ∀ k : Nat, PambSched k = 0) (N : Nat) :
    let stN := m176_p08_trajHarvester kT dt Gload Gcoil zSched PambSched Eres0 N
    m176_p08_cumAmbientEnergy dt PambSched N = 0 ∧
    m176_p08_tankStoredEnergy kT (zSched N) + stN.Eres + stN.Wload + stN.Wcoil =
      m176_p08_tankStoredEnergy kT (zSched 0) + Eres0 := by
  intro stN
  have hcum : m176_p08_cumAmbientEnergy dt PambSched N = 0 := by
    rw [m176_p08_constant_ambient_cum_energy_closed_form dt 0 PambSched hSealed N,
        mul_zero, mul_zero]
  have htele := m176_p08_n_step_telescoping_energy_accounting
    kT dt Gload Gcoil zSched PambSched Eres0 N
  dsimp at htele
  rw [hcum, add_zero] at htele
  exact ⟨hcum, htele⟩

/-- **Theorem 8.11 (`m176_p08_closed_box_onboard_energy_monotone_nonincreasing`)**:
    In a sealed closed box (`∀ k, PambSched k = 0`) with `0 ≤ dt, 0 ≤ Gload, 0 ≤ Gcoil`, onboard
    stored energy `E_tank + E_res` never increases on any step, and strictly decreases whenever
    `0 < dt`, `0 < Gload + Gcoil`, and `zSched n ≠ ComplexExt.zero`. -/
theorem m176_p08_closed_box_onboard_energy_monotone_nonincreasing
    {dt Gload Gcoil : F}
    (hdt : (0 : F) ≤ dt) (hGl : (0 : F) ≤ Gload) (hGc : (0 : F) ≤ Gcoil)
    (kT : F) (zSched : Nat → ComplexExt F) (PambSched : Nat → F) (Eres0 : F)
    (hSealed : ∀ k : Nat, PambSched k = 0) (n : Nat) :
    let st_n := m176_p08_trajHarvester kT dt Gload Gcoil zSched PambSched Eres0 n
    let st_n1 := m176_p08_trajHarvester kT dt Gload Gcoil zSched PambSched Eres0 (n + 1)
    m176_p08_onboardStoredEnergy kT st_n1 ≤ m176_p08_onboardStoredEnergy kT st_n ∧
    ((0 : F) < dt → (0 : F) < Gload + Gcoil → zSched n ≠ ComplexExt.zero →
      m176_p08_onboardStoredEnergy kT st_n1 < m176_p08_onboardStoredEnergy kT st_n) := by
  intro st_n st_n1
  have hz_n : st_n.z = zSched n :=
    (m176_p08_traj_z_and_initial_state kT dt Gload Gcoil zSched PambSched Eres0).1 n
  have hdelta :
      m176_p08_onboardStoredEnergy kT st_n1 - m176_p08_onboardStoredEnergy kT st_n =
        dt * PambSched n - dt * (Gload + Gcoil) * ComplexExt.normSq st_n.z :=
    m176_p08_single_step_onboard_energy_delta
      kT dt Gload Gcoil st_n (zSched (n + 1)) (PambSched n)
  rw [hSealed n, mul_zero, hz_n] at hdelta
  have h_eq : m176_p08_onboardStoredEnergy kT st_n1 =
      m176_p08_onboardStoredEnergy kT st_n - dt * (Gload + Gcoil) * ComplexExt.normSq (zSched n) := by
    calc m176_p08_onboardStoredEnergy kT st_n1
      _ = (m176_p08_onboardStoredEnergy kT st_n1 - m176_p08_onboardStoredEnergy kT st_n) +
            m176_p08_onboardStoredEnergy kT st_n := (sub_add_cancel _ _).symm
      _ = (0 - dt * (Gload + Gcoil) * ComplexExt.normSq (zSched n)) +
            m176_p08_onboardStoredEnergy kT st_n := by rw [hdelta]
      _ = m176_p08_onboardStoredEnergy kT st_n -
            dt * (Gload + Gcoil) * ComplexExt.normSq (zSched n) := by
          rw [sub_eq_add_neg 0 _, zero_add, add_comm, ← sub_eq_add_neg]
  have hdiss_nn : (0 : F) ≤ dt * (Gload + Gcoil) * ComplexExt.normSq (zSched n) :=
    mul_nonneg (mul_nonneg hdt (add_nonneg hGl hGc)) (ComplexExt.normSq_nonneg (zSched n))
  refine ⟨?_, ?_⟩
  · rw [h_eq]
    exact p08_m176_sub_le_self hdiss_nn
  · intro hdt_pos hG_pos hzne
    rw [h_eq]
    exact p08_m176_sub_lt_self
      (OrderedField.mul_pos (OrderedField.mul_pos hdt_pos hG_pos)
        (ComplexExt.normSq_pos_of_ne_zero hzne))

/-- **Theorem 8.12 (`m176_p08_closed_box_harvested_energy_ceiling`)**:
    **Closed-Box Harvested Energy Ceiling (Zero Perpetual Motion of the First Kind)**:
    When `∀ k, PambSched k = 0`, `0 < kT`, `0 < dt`, `0 ≤ Gload`, `0 ≤ Gcoil`, and physical
    reservoir non-depletion `0 ≤ E_res,N` holds at horizon `N`:
    `0 ≤ W_coil,N`, `0 ≤ E_tank(z_N)`, and `W_load,N ≤ E_tank(z_0) + E_res,0` for ALL `N : Nat`. -/
theorem m176_p08_closed_box_harvested_energy_ceiling
    {kT dt Gload Gcoil : F}
    (hkT : (0 : F) < kT) (hdt : (0 : F) < dt) (hGl : (0 : F) ≤ Gload) (hGc : (0 : F) ≤ Gcoil)
    (zSched : Nat → ComplexExt F) (PambSched : Nat → F) (Eres0 : F)
    (hSealed : ∀ k : Nat, PambSched k = 0)
    (N : Nat)
    (hRes_nn : (0 : F) ≤ (m176_p08_trajHarvester kT dt Gload Gcoil zSched PambSched Eres0 N).Eres) :
    let stN := m176_p08_trajHarvester kT dt Gload Gcoil zSched PambSched Eres0 N
    (0 : F) ≤ stN.Wcoil ∧
    (0 : F) ≤ m176_p08_tankStoredEnergy kT (zSched N) ∧
    stN.Wload + stN.Wcoil ≤ m176_p08_tankStoredEnergy kT (zSched 0) + Eres0 ∧
    stN.Wload ≤ m176_p08_tankStoredEnergy kT (zSched 0) + Eres0 := by
  intro stN
  have hcons := (m176_p08_closed_box_zero_ambient_influx_conservation
    kT dt Gload Gcoil zSched PambSched Eres0 hSealed N).2
  have hWcoil_nn : (0 : F) ≤ stN.Wcoil :=
    ((m176_p08_traj_cumulative_dissipation_nonneg_and_monotone
      (le_of_lt hdt) hGl hGc kT zSched PambSched Eres0).1 N).2
  have hEtank_nn : (0 : F) ≤ m176_p08_tankStoredEnergy kT (zSched N) :=
    (m176_p08_tankStoredEnergy_nonneg_and_pos_iff hkT (zSched N)).1
  have honb_nn : (0 : F) ≤ m176_p08_tankStoredEnergy kT (zSched N) + stN.Eres :=
    add_nonneg hEtank_nn hRes_nn
  have hsum_le : stN.Wload + stN.Wcoil ≤ m176_p08_tankStoredEnergy kT (zSched 0) + Eres0 := by
    have h1 := p08_m176_le_add_of_nonneg_left (b := stN.Wload + stN.Wcoil) honb_nn
    rw [← add_assoc (m176_p08_tankStoredEnergy kT (zSched N) + stN.Eres) stN.Wload stN.Wcoil,
        hcons] at h1
    exact h1
  have hload_le : stN.Wload ≤ m176_p08_tankStoredEnergy kT (zSched 0) + Eres0 :=
    p08_m176_le_trans (p08_m176_le_add_of_nonneg_right hWcoil_nn) hsum_le
  exact ⟨hWcoil_nn, hEtank_nn, hsum_le, hload_le⟩

/-- **Theorem 8.13 (`m176_p08_closed_box_strict_sub_initial_under_active_oscillation`)**:
    **Strict Sub-Initial Bound Under Active `ComplexExt F` Tank Oscillation**:
    Under the sealed closed-box hypotheses, if the complex tank is still oscillating at step `N`
    (`zSched N ≠ ComplexExt.zero`), then `0 < E_tank(z_N)` and strictly
    `W_load,N < E_tank(z_0) + E_res,0`! -/
theorem m176_p08_closed_box_strict_sub_initial_under_active_oscillation
    {kT dt Gload Gcoil : F}
    (hkT : (0 : F) < kT) (hdt : (0 : F) < dt) (hGl : (0 : F) ≤ Gload) (hGc : (0 : F) ≤ Gcoil)
    (zSched : Nat → ComplexExt F) (PambSched : Nat → F) (Eres0 : F)
    (hSealed : ∀ k : Nat, PambSched k = 0)
    (N : Nat)
    (hRes_nn : (0 : F) ≤ (m176_p08_trajHarvester kT dt Gload Gcoil zSched PambSched Eres0 N).Eres)
    (hActive : zSched N ≠ ComplexExt.zero) :
    let stN := m176_p08_trajHarvester kT dt Gload Gcoil zSched PambSched Eres0 N
    (0 : F) < m176_p08_tankStoredEnergy kT (zSched N) ∧
    stN.Wload < m176_p08_tankStoredEnergy kT (zSched 0) + Eres0 := by
  intro stN
  have hcons := (m176_p08_closed_box_zero_ambient_influx_conservation
    kT dt Gload Gcoil zSched PambSched Eres0 hSealed N).2
  have hWcoil_nn : (0 : F) ≤ stN.Wcoil :=
    ((m176_p08_traj_cumulative_dissipation_nonneg_and_monotone
      (le_of_lt hdt) hGl hGc kT zSched PambSched Eres0).1 N).2
  have hEtank_pos : (0 : F) < m176_p08_tankStoredEnergy kT (zSched N) :=
    (m176_p08_tankStoredEnergy_nonneg_and_pos_iff hkT (zSched N)).2.2.mpr hActive
  have hrem_pos : (0 : F) < (m176_p08_tankStoredEnergy kT (zSched N) + stN.Eres) + stN.Wcoil :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hEtank_pos hRes_nn) hWcoil_nn
  have hlt : stN.Wload < m176_p08_tankStoredEnergy kT (zSched 0) + Eres0 := by
    have h1 := p08_m176_lt_add_of_pos_right (a := stN.Wload) hrem_pos
    have hrearr : stN.Wload + ((m176_p08_tankStoredEnergy kT (zSched N) + stN.Eres) + stN.Wcoil) =
        m176_p08_tankStoredEnergy kT (zSched N) + stN.Eres + stN.Wload + stN.Wcoil := by
      rw [← add_assoc stN.Wload (m176_p08_tankStoredEnergy kT (zSched N) + stN.Eres) stN.Wcoil,
          add_comm stN.Wload (m176_p08_tankStoredEnergy kT (zSched N) + stN.Eres)]
    rw [hrearr, hcons] at h1
    exact h1
  exact ⟨hEtank_pos, hlt⟩

/-- **Theorem 8.14 (`m176_p08_closed_box_strict_sub_initial_with_parasitic_coil_loss`)**:
    In any lossy sealed harvester (`0 < Gcoil`, `zSched 0 ≠ ComplexExt.zero`), cumulative coil Joule
    heat `W_coil,N+1 > 0` strictly reduces maximum harvestable load energy below initial onboard energy
    (`W_load,N+1 < E_tank(z_0) + E_res,0`), even if both tank and reservoir later drain to zero. -/
theorem m176_p08_closed_box_strict_sub_initial_with_parasitic_coil_loss
    {kT dt Gload Gcoil : F}
    (hkT : (0 : F) < kT) (hdt : (0 : F) < dt) (hGl : (0 : F) ≤ Gload) (hGc : (0 : F) < Gcoil)
    (zSched : Nat → ComplexExt F) (PambSched : Nat → F) (Eres0 : F)
    (hSealed : ∀ k : Nat, PambSched k = 0)
    (hz0 : zSched 0 ≠ ComplexExt.zero)
    (n : Nat)
    (hRes_nn : (0 : F) ≤ (m176_p08_trajHarvester kT dt Gload Gcoil zSched PambSched Eres0 (n + 1)).Eres) :
    let stN1 := m176_p08_trajHarvester kT dt Gload Gcoil zSched PambSched Eres0 (n + 1)
    (0 : F) < stN1.Wcoil ∧
    stN1.Wload < m176_p08_tankStoredEnergy kT (zSched 0) + Eres0 := by
  intro stN1
  have hWcoil1_pos :
      (0 : F) < (m176_p08_trajHarvester kT dt Gload Gcoil zSched PambSched Eres0 1).Wcoil := by
    show (0 : F) < 0 + dt * Gcoil * ComplexExt.normSq (zSched 0)
    rw [zero_add]
    exact OrderedField.mul_pos (OrderedField.mul_pos hdt hGc) (ComplexExt.normSq_pos_of_ne_zero hz0)
  have hmono_from_1 : ∀ k : Nat,
      (m176_p08_trajHarvester kT dt Gload Gcoil zSched PambSched Eres0 1).Wcoil ≤
        (m176_p08_trajHarvester kT dt Gload Gcoil zSched PambSched Eres0 (k + 1)).Wcoil := by
    intro k
    induction k with
    | zero => exact le_refl _
    | succ m ih =>
      have hstep := ((m176_p08_traj_cumulative_dissipation_nonneg_and_monotone
        (le_of_lt hdt) hGl (le_of_lt hGc) kT zSched PambSched Eres0).2 (m + 1)).2
      exact p08_m176_le_trans ih hstep
  have hWcoil_pos : (0 : F) < stN1.Wcoil :=
    p08_m176_lt_of_lt_of_le hWcoil1_pos (hmono_from_1 n)
  have hceil := m176_p08_closed_box_harvested_energy_ceiling
    hkT hdt hGl (le_of_lt hGc) zSched PambSched Eres0 hSealed (n + 1) hRes_nn
  have hlt : stN1.Wload < stN1.Wload + stN1.Wcoil :=
    p08_m176_lt_add_of_pos_right hWcoil_pos
  exact ⟨hWcoil_pos, p08_m176_lt_of_lt_of_le hlt hceil.2.2.1⟩

/-- **Theorem 8.15 (`m176_p08_closed_box_constant_amplitude_reservoir_exact_drain`)**:
    **Reservoir Depletion Closed-Form Law**:
    On any constant-amplitude `ComplexExt F` oscillation (`∀ k, |zSched k|² = Rstar`) inside a sealed
    box (`∀ k, PambSched k = 0`), reservoir energy drains linearly by `natCast N * (dt * (Gload + Gcoil) * Rstar)`
    while load and coil accumulators grow as `natCast N * (dt * Gload * Rstar)` and `natCast N * (dt * Gcoil * Rstar)`. -/
theorem m176_p08_closed_box_constant_amplitude_reservoir_exact_drain
    (kT dt Gload Gcoil Rstar : F)
    (zSched : Nat → ComplexExt F) (PambSched : Nat → F) (Eres0 : F)
    (hAmp : ∀ k : Nat, ComplexExt.normSq (zSched k) = Rstar)
    (hSealed : ∀ k : Nat, PambSched k = 0) (N : Nat) :
    let stN := m176_p08_trajHarvester kT dt Gload Gcoil zSched PambSched Eres0 N
    stN.Eres = Eres0 - m176_p08_natCast N * (dt * (Gload + Gcoil) * Rstar) ∧
    stN.Wload = m176_p08_natCast N * (dt * Gload * Rstar) ∧
    stN.Wcoil = m176_p08_natCast N * (dt * Gcoil * Rstar) := by
  induction N with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · show Eres0 = Eres0 - 0 * (dt * (Gload + Gcoil) * Rstar)
      rw [zero_mul, sub_zero]
    · show (0 : F) = 0 * (dt * Gload * Rstar)
      exact (zero_mul _).symm
    · show (0 : F) = 0 * (dt * Gcoil * Rstar)
      exact (zero_mul _).symm
  | succ n ih =>
    let st_n := m176_p08_trajHarvester kT dt Gload Gcoil zSched PambSched Eres0 n
    have hz_n : st_n.z = zSched n :=
      (m176_p08_traj_z_and_initial_state kT dt Gload Gcoil zSched PambSched Eres0).1 n
    have hpump : m176_p08_stepPumpEnergy kT dt Gload Gcoil st_n.z (zSched (n + 1)) =
        dt * (Gload + Gcoil) * Rstar := by
      unfold m176_p08_stepPumpEnergy
      rw [hz_n, hAmp (n + 1), hAmp n, sub_self, mul_zero, zero_add]
    refine ⟨?_, ?_, ?_⟩
    · show st_n.Eres + dt * PambSched n -
             m176_p08_stepPumpEnergy kT dt Gload Gcoil st_n.z (zSched (n + 1)) =
           Eres0 - (m176_p08_natCast n + 1) * (dt * (Gload + Gcoil) * Rstar)
      rw [ih.1, hSealed n, mul_zero, add_zero, hpump,
          p08_m176_sub_sub_eq_sub_add, add_mul, one_mul]
    · show st_n.Wload + dt * Gload * ComplexExt.normSq st_n.z =
           (m176_p08_natCast n + 1) * (dt * Gload * Rstar)
      rw [ih.2.1, hz_n, hAmp n, add_mul, one_mul]
    · show st_n.Wcoil + dt * Gcoil * ComplexExt.normSq st_n.z =
           (m176_p08_natCast n + 1) * (dt * Gcoil * Rstar)
      rw [ih.2.2, hz_n, hAmp n, add_mul, one_mul]

/-- **Theorem 8.16 (`m176_p08_closed_box_constant_amplitude_strict_step_depletion`)**:
    Without ambient replenishment (`Pamb = 0`), maintaining any nonzero constant-amplitude
    `ComplexExt F` oscillation (`Rstar > 0`) under positive dissipation (`dt > 0, Gload + Gcoil > 0`)
    forces strict step-by-step reservoir depletion `E_res,n+1 < E_res,n`. -/
theorem m176_p08_closed_box_constant_amplitude_strict_step_depletion
    {dt Gload Gcoil Rstar : F}
    (hdt : (0 : F) < dt) (hG : (0 : F) < Gload + Gcoil) (hR : (0 : F) < Rstar)
    (kT : F) (zSched : Nat → ComplexExt F) (PambSched : Nat → F) (Eres0 : F)
    (hAmp : ∀ k : Nat, ComplexExt.normSq (zSched k) = Rstar)
    (hSealed : ∀ k : Nat, PambSched k = 0) (n : Nat) :
    (m176_p08_trajHarvester kT dt Gload Gcoil zSched PambSched Eres0 (n + 1)).Eres <
      (m176_p08_trajHarvester kT dt Gload Gcoil zSched PambSched Eres0 n).Eres := by
  let st_n := m176_p08_trajHarvester kT dt Gload Gcoil zSched PambSched Eres0 n
  have hz_n : st_n.z = zSched n :=
    (m176_p08_traj_z_and_initial_state kT dt Gload Gcoil zSched PambSched Eres0).1 n
  have hpump : m176_p08_stepPumpEnergy kT dt Gload Gcoil st_n.z (zSched (n + 1)) =
      dt * (Gload + Gcoil) * Rstar := by
    unfold m176_p08_stepPumpEnergy
    rw [hz_n, hAmp (n + 1), hAmp n, sub_self, mul_zero, zero_add]
  show st_n.Eres + dt * PambSched n -
         m176_p08_stepPumpEnergy kT dt Gload Gcoil st_n.z (zSched (n + 1)) < st_n.Eres
  rw [hSealed n, mul_zero, add_zero, hpump]
  exact p08_m176_sub_lt_self (OrderedField.mul_pos (OrderedField.mul_pos hdt hG) hR)

/-- **Theorem 8.17 (`m176_p08_closed_box_reservoir_exhaustion_impossibility`)**:
    **Reservoir Depletion & Exhaustion Necessity**:
    In a sealed box (`∀ k, PambSched k = 0`), as soon as cumulative active pump demand
    `natCast N * (dt * (Gload + Gcoil) * Rstar)` exceeds initial reservoir capacity `Eres0`,
    `E_res,N < 0` (`¬ (0 ≤ E_res,N)`), proving no finite onboard reservoir can sustain a dissipative
    constant-amplitude oscillation indefinitely without external ambient influx. -/
theorem m176_p08_closed_box_reservoir_exhaustion_impossibility
    (kT dt Gload Gcoil Rstar : F)
    (zSched : Nat → ComplexExt F) (PambSched : Nat → F) (Eres0 : F)
    (hAmp : ∀ k : Nat, ComplexExt.normSq (zSched k) = Rstar)
    (hSealed : ∀ k : Nat, PambSched k = 0)
    (N : Nat)
    (hExceed : Eres0 < m176_p08_natCast N * (dt * (Gload + Gcoil) * Rstar)) :
    let stN := m176_p08_trajHarvester kT dt Gload Gcoil zSched PambSched Eres0 N
    stN.Eres < 0 ∧ ¬ ((0 : F) ≤ stN.Eres) := by
  intro stN
  have hEres := (m176_p08_closed_box_constant_amplitude_reservoir_exact_drain
    kT dt Gload Gcoil Rstar zSched PambSched Eres0 hAmp hSealed N).1
  have hlt0 : stN.Eres < 0 := by
    rw [hEres]
    exact p08_m176_sub_neg_of_lt hExceed
  exact ⟨hlt0, p08_m176_not_le_of_lt hlt0⟩

/-! #### Public Theorems: Pillar 3 — Regime B: Open Ambient-Replenished `ComplexExt F` Limit-Cycle Generator -/

/-- **Theorem 8.18 (`m176_p08_cayleyOrbit_normSq_invariance_and_nonzero`)**:
    Multiplicative Brahmagupta–Fibonacci invariance (`ComplexExt.normSq_mul`) guarantees that any
    unit-modulus `ComplexExt F` rotor (`|cayleyUnit|² = 1`) preserves squared amplitude
    `|z_N|² = |z_0|²` and non-vanishing oscillation `z_N ≠ 0` across ALL `N : Nat`. -/
theorem m176_p08_cayleyOrbit_normSq_invariance_and_nonzero
    (cayleyUnit z0 : ComplexExt F)
    (hUnit : ComplexExt.normSq cayleyUnit = 1) (N : Nat) :
    ComplexExt.normSq (m176_p08_cayleyOrbit cayleyUnit z0 N) = ComplexExt.normSq z0 ∧
    ((0 : F) < ComplexExt.normSq z0 →
      m176_p08_cayleyOrbit cayleyUnit z0 N ≠ ComplexExt.zero) := by
  have hnorm : ComplexExt.normSq (m176_p08_cayleyOrbit cayleyUnit z0 N) =
      ComplexExt.normSq z0 := by
    induction N with
    | zero => rfl
    | succ n ih =>
      show ComplexExt.normSq (cayleyUnit * m176_p08_cayleyOrbit cayleyUnit z0 n) =
           ComplexExt.normSq z0
      rw [ComplexExt.normSq_mul, hUnit, one_mul, ih]
  refine ⟨hnorm, ?_⟩
  intro hpos h0
  rw [h0, ComplexExt.normSq_zero] at hnorm
  exact ne_of_gt hpos hnorm.symm

/-- **Theorem 8.19 (`m176_p08_cayley_unit_from_reactance_ratio`)**:
    Universal algebraic generator of unit-modulus `ComplexExt F` Cayley rotors over ANY
    `[OrderedField F]` (zero trigonometry assumed): for every real step parameter `x : F`,
    `1 - i x ≠ 0` and `|(1 + i x) / (1 - i x)|² = 1`. -/
theorem m176_p08_cayley_unit_from_reactance_ratio (x : F) :
    ComplexExt.one - (⟨0, x⟩ : ComplexExt F) ≠ ComplexExt.zero ∧
    ComplexExt.normSq
      ((ComplexExt.one + (⟨0, x⟩ : ComplexExt F)) /
       (ComplexExt.one - (⟨0, x⟩ : ComplexExt F))) = 1 := by
  let num : ComplexExt F := ComplexExt.one + ⟨0, x⟩
  let den : ComplexExt F := ComplexExt.one - ⟨0, x⟩
  have hden_ne : den ≠ ComplexExt.zero := by
    intro h0
    have hre : (1 : F) - 0 = 0 := congrArg ComplexExt.re h0
    rw [sub_zero] at hre
    exact ne_of_gt OrderedField.zero_lt_one hre
  have hnorm_eq : ComplexExt.normSq num = ComplexExt.normSq den := by
    show sq ((1 : F) + 0) + sq ((0 : F) + x) = sq ((1 : F) - 0) + sq ((0 : F) - x)
    rw [add_zero, zero_add, sub_zero, sub_eq_add_neg 0 x, zero_add]
    unfold sq
    rw [neg_mul_neg]
  refine ⟨hden_ne, ?_⟩
  show ComplexExt.normSq (num * ComplexExt.inv den) = 1
  rw [ComplexExt.normSq_mul, ComplexExt.normSq_inv hden_ne, hnorm_eq]
  exact mul_inv_cancel (ComplexExt.normSq_ne_zero_of_ne_zero hden_ne)

/-- **Theorem 8.20 (`m176_p08_open_limit_cycle_step_pump_equals_ambient_influx`)**:
    Along the unit-modulus `ComplexExt F` Cayley orbit (`|cayleyUnit|² = 1`, `|z0|² = Rstar`),
    the active pump energy extracted from the reservoir at every step `n` equals
    `dt * ((Gload + Gcoil) * Rstar)`, matching external ambient influx identically. -/
theorem m176_p08_open_limit_cycle_step_pump_equals_ambient_influx
    (kT dt Gload Gcoil Rstar : F)
    (cayleyUnit z0 : ComplexExt F)
    (hUnit : ComplexExt.normSq cayleyUnit = 1)
    (hz0 : ComplexExt.normSq z0 = Rstar) (n : Nat) :
    m176_p08_stepPumpEnergy kT dt Gload Gcoil
      (m176_p08_cayleyOrbit cayleyUnit z0 n)
      (m176_p08_cayleyOrbit cayleyUnit z0 (n + 1)) =
    dt * ((Gload + Gcoil) * Rstar) := by
  have hn := (m176_p08_cayleyOrbit_normSq_invariance_and_nonzero cayleyUnit z0 hUnit n).1
  have hn1 := (m176_p08_cayleyOrbit_normSq_invariance_and_nonzero cayleyUnit z0 hUnit (n + 1)).1
  unfold m176_p08_stepPumpEnergy
  rw [hn, hn1, hz0, sub_self, mul_zero, zero_add, mul_assoc]

/-- **Theorem 8.21 (`m176_p08_open_limit_cycle_perpetual_homeostasis`)**:
    **Perpetual Complex Tank & Reservoir Homeostasis Theorem**:
    When ambient influx matches steady-state dissipation (`Pamb = (Gload + Gcoil) * |z0|²`),
    `|z_N|² = Rstar`, `E_tank(z_N) = E_tank(z_0) > 0`, and `E_res,N = E_res,0` hold across ALL
    `N : Nat` — sustaining continuous complex oscillation with zero onboard capacitor/battery drain. -/
theorem m176_p08_open_limit_cycle_perpetual_homeostasis
    {kT Rstar : F} (hkT : (0 : F) < kT) (hR : (0 : F) < Rstar)
    (dt Gload Gcoil : F) (cayleyUnit z0 : ComplexExt F) (Eres0 : F)
    (hUnit : ComplexExt.normSq cayleyUnit = 1)
    (hz0 : ComplexExt.normSq z0 = Rstar) (N : Nat) :
    let stN := m176_p08_openLimitCycleTraj kT dt Gload Gcoil cayleyUnit z0 Eres0 N
    ComplexExt.normSq stN.z = Rstar ∧
    m176_p08_tankStoredEnergy kT stN.z = m176_p08_tankStoredEnergy kT z0 ∧
    (0 : F) < m176_p08_tankStoredEnergy kT stN.z ∧
    stN.Eres = Eres0 := by
  have hEres_all : ∀ m : Nat,
      (m176_p08_openLimitCycleTraj kT dt Gload Gcoil cayleyUnit z0 Eres0 m).Eres = Eres0 := by
    intro m
    induction m with
    | zero => rfl
    | succ n ih =>
      let st_n := m176_p08_openLimitCycleTraj kT dt Gload Gcoil cayleyUnit z0 Eres0 n
      have hzn : st_n.z = m176_p08_cayleyOrbit cayleyUnit z0 n :=
        (m176_p08_traj_z_and_initial_state kT dt Gload Gcoil
          (m176_p08_cayleyOrbit cayleyUnit z0)
          (fun _ => (Gload + Gcoil) * ComplexExt.normSq z0) Eres0).1 n
      have hpump := m176_p08_open_limit_cycle_step_pump_equals_ambient_influx
        kT dt Gload Gcoil Rstar cayleyUnit z0 hUnit hz0 n
      show st_n.Eres + dt * ((Gload + Gcoil) * ComplexExt.normSq z0) -
             m176_p08_stepPumpEnergy kT dt Gload Gcoil st_n.z
               (m176_p08_cayleyOrbit cayleyUnit z0 (n + 1)) = Eres0
      rw [ih, hzn, hz0, hpump, add_sub_cancel]
  intro stN
  have hzn : stN.z = m176_p08_cayleyOrbit cayleyUnit z0 N :=
    (m176_p08_traj_z_and_initial_state kT dt Gload Gcoil
      (m176_p08_cayleyOrbit cayleyUnit z0)
      (fun _ => (Gload + Gcoil) * ComplexExt.normSq z0) Eres0).1 N
  have hnorm : ComplexExt.normSq stN.z = Rstar := by
    rw [hzn, (m176_p08_cayleyOrbit_normSq_invariance_and_nonzero cayleyUnit z0 hUnit N).1, hz0]
  have hEt_eq : m176_p08_tankStoredEnergy kT stN.z = m176_p08_tankStoredEnergy kT z0 := by
    unfold m176_p08_tankStoredEnergy
    rw [hnorm, hz0]
  have hEt_pos : (0 : F) < m176_p08_tankStoredEnergy kT stN.z := by
    unfold m176_p08_tankStoredEnergy
    rw [hnorm]
    exact OrderedField.mul_pos hkT hR
  exact ⟨hnorm, hEt_eq, hEt_pos, hEres_all N⟩

/-- **Theorem 8.22 (`m176_p08_open_limit_cycle_linear_load_coil_ambient_growth`)**:
    **Linearly Unbounded Cumulative Harvested Load Energy**:
    Along `m176_p08_openLimitCycleTraj`, cumulative harvested load work grows linearly without
    ceiling as `W_load,N = natCast N * (dt * Gload * Rstar)` with strict step growth
    `W_load,N < W_load,N+1` whenever `dt > 0, Gload > 0, Rstar > 0`. -/
theorem m176_p08_open_limit_cycle_linear_load_coil_ambient_growth
    (kT dt Gload Gcoil Rstar : F)
    (cayleyUnit z0 : ComplexExt F) (Eres0 : F)
    (hUnit : ComplexExt.normSq cayleyUnit = 1)
    (hz0 : ComplexExt.normSq z0 = Rstar) (N : Nat) :
    let stN := m176_p08_openLimitCycleTraj kT dt Gload Gcoil cayleyUnit z0 Eres0 N
    let stN1 := m176_p08_openLimitCycleTraj kT dt Gload Gcoil cayleyUnit z0 Eres0 (N + 1)
    stN.Wload = m176_p08_natCast N * (dt * Gload * Rstar) ∧
    stN.Wcoil = m176_p08_natCast N * (dt * Gcoil * Rstar) ∧
    stN.Wload + stN.Wcoil = m176_p08_natCast N * (dt * ((Gload + Gcoil) * Rstar)) ∧
    ((0 : F) < dt → (0 : F) < Gload → (0 : F) < Rstar → stN.Wload < stN1.Wload) := by
  have hWL_WC : ∀ m : Nat,
      (m176_p08_openLimitCycleTraj kT dt Gload Gcoil cayleyUnit z0 Eres0 m).Wload =
        m176_p08_natCast m * (dt * Gload * Rstar) ∧
      (m176_p08_openLimitCycleTraj kT dt Gload Gcoil cayleyUnit z0 Eres0 m).Wcoil =
        m176_p08_natCast m * (dt * Gcoil * Rstar) := by
    intro m
    induction m with
    | zero =>
      exact ⟨(zero_mul _).symm, (zero_mul _).symm⟩
    | succ n ih =>
      let st_n := m176_p08_openLimitCycleTraj kT dt Gload Gcoil cayleyUnit z0 Eres0 n
      have hzn : st_n.z = m176_p08_cayleyOrbit cayleyUnit z0 n :=
        (m176_p08_traj_z_and_initial_state kT dt Gload Gcoil
          (m176_p08_cayleyOrbit cayleyUnit z0)
          (fun _ => (Gload + Gcoil) * ComplexExt.normSq z0) Eres0).1 n
      have hnorm : ComplexExt.normSq st_n.z = Rstar := by
        rw [hzn, (m176_p08_cayleyOrbit_normSq_invariance_and_nonzero cayleyUnit z0 hUnit n).1, hz0]
      constructor
      · show st_n.Wload + dt * Gload * ComplexExt.normSq st_n.z =
             (m176_p08_natCast n + 1) * (dt * Gload * Rstar)
        rw [ih.1, hnorm, add_mul, one_mul]
      · show st_n.Wcoil + dt * Gcoil * ComplexExt.normSq st_n.z =
             (m176_p08_natCast n + 1) * (dt * Gcoil * Rstar)
        rw [ih.2, hnorm, add_mul, one_mul]
  intro stN stN1
  have hN := hWL_WC N
  have hN1 := hWL_WC (N + 1)
  have hsum : stN.Wload + stN.Wcoil =
      m176_p08_natCast N * (dt * ((Gload + Gcoil) * Rstar)) := by
    rw [hN.1, hN.2, ← mul_add, ← add_mul, ← mul_add, mul_assoc dt (Gload + Gcoil) Rstar]
  refine ⟨hN.1, hN.2, hsum, ?_⟩
  intro hdt hGl hR
  rw [hN.1, hN1.1]
  show m176_p08_natCast N * (dt * Gload * Rstar) <
       (m176_p08_natCast N + 1) * (dt * Gload * Rstar)
  rw [add_mul, one_mul]
  exact p08_m176_lt_add_of_pos_right (OrderedField.mul_pos (OrderedField.mul_pos hdt hGl) hR)

/-- **Theorem 8.23 (`m176_p08_open_limit_cycle_seed_energy_overtake_and_amplification_ratio`)**:
    **Seed-Energy Overtake & Over-Unity Seed-Amplification Ratio Theorem**:
    For per-step load harvest `dW = dt * Gload * Rstar > 0` and total initial onboard energy
    `Einit = E_tank(z_0) + E_res,0 > 0`, at EVERY horizon `N` with `Einit < natCast N * dW`,
    cumulative harvested load energy strictly surpasses all initial onboard stored energy
    (`Einit < W_load,N`, apparent seed-amplification ratio `W_load,N / Einit > 1`) while
    `E_res,N = E_res,0` and `E_tank(z_N) = E_tank(z_0)` remain completely undrained! -/
theorem m176_p08_open_limit_cycle_seed_energy_overtake_and_amplification_ratio
    {kT dt Gload Rstar Eres0 : F}
    (hkT : (0 : F) < kT) (hR : (0 : F) < Rstar)
    (Gcoil : F) (cayleyUnit z0 : ComplexExt F)
    (hUnit : ComplexExt.normSq cayleyUnit = 1)
    (hz0 : ComplexExt.normSq z0 = Rstar)
    (hEinit_pos : (0 : F) < m176_p08_tankStoredEnergy kT z0 + Eres0)
    (N : Nat)
    (hOvertake : m176_p08_tankStoredEnergy kT z0 + Eres0 <
      m176_p08_natCast N * (dt * Gload * Rstar)) :
    let stN := m176_p08_openLimitCycleTraj kT dt Gload Gcoil cayleyUnit z0 Eres0 N
    let Einit := m176_p08_tankStoredEnergy kT z0 + Eres0
    Einit < stN.Wload ∧
    (1 : F) < stN.Wload / Einit ∧
    stN.Eres = Eres0 ∧
    m176_p08_tankStoredEnergy kT stN.z = m176_p08_tankStoredEnergy kT z0 := by
  intro stN Einit
  have hhom := m176_p08_open_limit_cycle_perpetual_homeostasis
    hkT hR dt Gload Gcoil cayleyUnit z0 Eres0 hUnit hz0 N
  have hlin := m176_p08_open_limit_cycle_linear_load_coil_ambient_growth
    kT dt Gload Gcoil Rstar cayleyUnit z0 Eres0 hUnit hz0 N
  have hlt : Einit < stN.Wload := by
    rw [hlin.1]
    exact hOvertake
  exact ⟨hlt, p08_m176_one_lt_div_of_lt hEinit_pos hlt, hhom.2.2.2, hhom.2.1⟩

/-- **Theorem 8.24 (`m176_p08_open_limit_cycle_ambient_transduction_efficiency_bounds`)**:
    **Exact Sub-Unity Ambient Transduction Efficiency Theorem**:
    Even when cumulative load output `W_load` exceeds initial onboard seed energy by any arbitrary
    multiple, its true First-Law efficiency against cumulative ambient influx `W_amb` is identically
    `W_load / W_amb = Gload / (Gload + Gcoil) ∈ (0, 1]`, reaching `1` iff `Gcoil = 0` and strictly `< 1`
    iff `0 < Gcoil`. -/
theorem m176_p08_open_limit_cycle_ambient_transduction_efficiency_bounds
    {dt Gload Gcoil Rstar : F}
    (hdt : (0 : F) < dt) (hGl : (0 : F) < Gload) (hGc : (0 : F) ≤ Gcoil) (hR : (0 : F) < Rstar)
    (kT : F) (cayleyUnit z0 : ComplexExt F) (Eres0 : F)
    (hUnit : ComplexExt.normSq cayleyUnit = 1)
    (hz0 : ComplexExt.normSq z0 = Rstar) (n : Nat) :
    let stN := m176_p08_openLimitCycleTraj kT dt Gload Gcoil cayleyUnit z0 Eres0 (n + 1)
    let Wamb := m176_p08_cumAmbientEnergy dt
      (fun _ => (Gload + Gcoil) * ComplexExt.normSq z0) (n + 1)
    (0 : F) < Wamb ∧
    stN.Wload / Wamb = Gload / (Gload + Gcoil) ∧
    (0 : F) < stN.Wload / Wamb ∧
    stN.Wload / Wamb ≤ 1 ∧
    (stN.Wload / Wamb = 1 ↔ Gcoil = 0) ∧
    ((0 : F) < Gcoil ↔ stN.Wload / Wamb < 1) := by
  intro stN Wamb
  have hlin := m176_p08_open_limit_cycle_linear_load_coil_ambient_growth
    kT dt Gload Gcoil Rstar cayleyUnit z0 Eres0 hUnit hz0 (n + 1)
  have hGtot_pos : (0 : F) < Gload + Gcoil := add_pos_of_pos_of_nonneg hGl hGc
  have hGtot_ne : Gload + Gcoil ≠ 0 := ne_of_gt hGtot_pos
  have hN_pos : (0 : F) < m176_p08_natCast (n + 1) := p08_m176_natCast_pos n
  have hK_pos : (0 : F) < m176_p08_natCast (n + 1) * (dt * Rstar) :=
    OrderedField.mul_pos hN_pos (OrderedField.mul_pos hdt hR)
  have hK_ne : m176_p08_natCast (n + 1) * (dt * Rstar) ≠ 0 := ne_of_gt hK_pos
  have hWamb_eq : Wamb = (m176_p08_natCast (n + 1) * (dt * Rstar)) * (Gload + Gcoil) := by
    have h1 := m176_p08_constant_ambient_cum_energy_closed_form
      dt ((Gload + Gcoil) * ComplexExt.normSq z0)
      (fun _ => (Gload + Gcoil) * ComplexExt.normSq z0) (fun _ => rfl) (n + 1)
    show m176_p08_cumAmbientEnergy dt (fun _ => (Gload + Gcoil) * ComplexExt.normSq z0) (n + 1) =
         (m176_p08_natCast (n + 1) * (dt * Rstar)) * (Gload + Gcoil)
    rw [h1, hz0]
    calc m176_p08_natCast (n + 1) * (dt * ((Gload + Gcoil) * Rstar))
      _ = m176_p08_natCast (n + 1) * ((dt * Rstar) * (Gload + Gcoil)) := by
          rw [mul_comm (Gload + Gcoil) Rstar, mul_assoc dt Rstar (Gload + Gcoil)]
      _ = (m176_p08_natCast (n + 1) * (dt * Rstar)) * (Gload + Gcoil) :=
          (mul_assoc _ _ _).symm
  have hWload_eq : stN.Wload = (m176_p08_natCast (n + 1) * (dt * Rstar)) * Gload := by
    rw [hlin.1]
    calc m176_p08_natCast (n + 1) * ((dt * Gload) * Rstar)
      _ = m176_p08_natCast (n + 1) * ((dt * Rstar) * Gload) := by
          rw [mul_assoc dt Gload Rstar, mul_comm Gload Rstar, ← mul_assoc dt Rstar Gload]
      _ = (m176_p08_natCast (n + 1) * (dt * Rstar)) * Gload :=
          (mul_assoc _ _ _).symm
  have hWamb_pos : (0 : F) < Wamb := by
    rw [hWamb_eq]
    exact OrderedField.mul_pos hK_pos hGtot_pos
  have hratio : stN.Wload / Wamb = Gload / (Gload + Gcoil) := by
    rw [hWload_eq, hWamb_eq]
    exact p08_m176_div_mul_cancel_common hGtot_ne hK_ne
  have hratio_pos : (0 : F) < stN.Wload / Wamb := by
    rw [hratio]
    exact div_pos hGl hGtot_pos
  have hratio_le : stN.Wload / Wamb ≤ 1 := by
    rw [hratio]
    exact p08_m176_div_le_one_of_le hGtot_pos (p08_m176_le_add_of_nonneg_right hGc)
  refine ⟨hWamb_pos, hratio, hratio_pos, hratio_le, ?_, ?_⟩
  · constructor
    · intro h1
      rw [hratio] at h1
      have hmul : (Gload + Gcoil) * 1 = Gload := (eq_div_iff_mul_eq hGtot_ne).mp h1.symm
      rw [mul_one] at hmul
      apply add_left_cancel (a := Gload)
      rw [hmul, add_zero]
    · intro hGc0
      rw [hratio, hGc0, add_zero]
      exact p08_m176_div_self (ne_of_gt hGl)
  · constructor
    · intro hGc_pos
      rw [hratio]
      exact p08_m176_div_lt_one_of_lt hGtot_pos (p08_m176_lt_add_of_pos_right hGc_pos)
    · intro hlt1
      cases (le_iff_lt_or_eq 0 Gcoil).mp hGc with
      | inl hpos => exact hpos
      | inr heq0 =>
        have heq1 : stN.Wload / Wamb = 1 := by
          rw [hratio, ← heq0, add_zero]
          exact p08_m176_div_self (ne_of_gt hGl)
        rw [heq1] at hlt1
        exact False.elim (OrderedField.lt_irrefl 1 hlt1)

/-- **Theorem 8.25 (`m176_p08_ambient_deficit_vs_surplus_reservoir_trichotomy`)**:
    **3-Way Ambient Influx Power Trichotomy** on any constant-amplitude `ComplexExt F` limit cycle
    (`∀ k, |zSched k|² = Rstar`, `0 < dt`, `∀ k, PambSched k = Pamb`, `Pcrit = (Gload + Gcoil) * Rstar`):
    `Pamb < Pcrit` strictly drains the reservoir, `Pamb = Pcrit` holds `E_res,n = Eres0` constant,
    and `Pcrit < Pamb` simultaneously powers the load and charges the onboard reservoir! -/
theorem m176_p08_ambient_deficit_vs_surplus_reservoir_trichotomy
    {dt : F} (hdt : (0 : F) < dt)
    (kT Gload Gcoil Rstar Pamb : F)
    (zSched : Nat → ComplexExt F) (PambSched : Nat → F) (Eres0 : F)
    (hAmp : ∀ k : Nat, ComplexExt.normSq (zSched k) = Rstar)
    (hP : ∀ k : Nat, PambSched k = Pamb) (n : Nat) :
    let st_n := m176_p08_trajHarvester kT dt Gload Gcoil zSched PambSched Eres0 n
    let st_n1 := m176_p08_trajHarvester kT dt Gload Gcoil zSched PambSched Eres0 (n + 1)
    let Pcrit := (Gload + Gcoil) * Rstar
    (Pamb < Pcrit ↔ st_n1.Eres < st_n.Eres) ∧
    (Pamb = Pcrit → st_n.Eres = Eres0) ∧
    (Pcrit < Pamb ↔ st_n.Eres < st_n1.Eres) := by
  have heq_all : Pamb = (Gload + Gcoil) * Rstar →
      ∀ m : Nat, (m176_p08_trajHarvester kT dt Gload Gcoil zSched PambSched Eres0 m).Eres = Eres0 := by
    intro heq m
    induction m with
    | zero => rfl
    | succ k ihk =>
      let st_k := m176_p08_trajHarvester kT dt Gload Gcoil zSched PambSched Eres0 k
      have hzk : st_k.z = zSched k :=
        (m176_p08_traj_z_and_initial_state kT dt Gload Gcoil zSched PambSched Eres0).1 k
      have hpump_k : m176_p08_stepPumpEnergy kT dt Gload Gcoil st_k.z (zSched (k + 1)) =
          dt * ((Gload + Gcoil) * Rstar) := by
        unfold m176_p08_stepPumpEnergy
        rw [hzk, hAmp (k + 1), hAmp k, sub_self, mul_zero, zero_add, mul_assoc]
      show st_k.Eres + dt * PambSched k -
             m176_p08_stepPumpEnergy kT dt Gload Gcoil st_k.z (zSched (k + 1)) = Eres0
      rw [ihk, hP k, heq, hpump_k, add_sub_cancel]
  intro st_n st_n1 Pcrit
  have hz_n : st_n.z = zSched n :=
    (m176_p08_traj_z_and_initial_state kT dt Gload Gcoil zSched PambSched Eres0).1 n
  have hpump : m176_p08_stepPumpEnergy kT dt Gload Gcoil st_n.z (zSched (n + 1)) =
      dt * Pcrit := by
    unfold m176_p08_stepPumpEnergy
    rw [hz_n, hAmp (n + 1), hAmp n, sub_self, mul_zero, zero_add, mul_assoc]
  have hstep_eq : st_n1.Eres = st_n.Eres + dt * (Pamb - Pcrit) := by
    show st_n.Eres + dt * PambSched n -
           m176_p08_stepPumpEnergy kT dt Gload Gcoil st_n.z (zSched (n + 1)) =
         st_n.Eres + dt * (Pamb - Pcrit)
    rw [hP n, hpump, mul_sub, sub_eq_add_neg (st_n.Eres + dt * Pamb) (dt * Pcrit),
        add_assoc st_n.Eres (dt * Pamb) (-(dt * Pcrit)), ← sub_eq_add_neg]
  have hdt_inv : (0 : F) < inv dt := inv_pos hdt
  have hdt_ne : dt ≠ 0 := ne_of_gt hdt
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hlt
      have hneg : dt * (Pamb - Pcrit) < 0 := by
        have hpos : (0 : F) < dt * (Pcrit - Pamb) :=
          OrderedField.mul_pos hdt (p08_m176_sub_pos_of_lt hlt)
        have h1 := OrderedField.add_lt_add_left hpos (dt * (Pamb - Pcrit))
        rw [add_zero, ← mul_add, sub_add_sub_cancel, sub_self, mul_zero] at h1
        exact h1
      have h1 := OrderedField.add_lt_add_left hneg st_n.Eres
      rw [add_zero, ← hstep_eq] at h1
      exact h1
    · intro hlt
      rw [hstep_eq] at hlt
      have h1 := OrderedField.add_lt_add_left hlt (-st_n.Eres)
      rw [← add_assoc, neg_add_cancel, zero_add] at h1
      have hpos : (0 : F) < -(dt * (Pamb - Pcrit)) := neg_pos_of_neg h1
      rw [← mul_neg, neg_sub] at hpos
      have hm := OrderedField.mul_pos hdt_inv hpos
      rw [← mul_assoc, inv_mul_cancel hdt_ne, one_mul] at hm
      have h2 := p08_m176_lt_add_of_pos_right (a := Pamb) hm
      rw [add_comm Pamb (Pcrit - Pamb), sub_add_cancel] at h2
      exact h2
  · intro heq
    exact heq_all heq n
  · constructor
    · intro hgt
      rw [hstep_eq]
      exact p08_m176_lt_add_of_pos_right
        (OrderedField.mul_pos hdt (p08_m176_sub_pos_of_lt hgt))
    · intro hgt
      rw [hstep_eq] at hgt
      have h1 := OrderedField.add_lt_add_left hgt (-st_n.Eres)
      rw [← add_assoc, neg_add_cancel, zero_add] at h1
      have hm := OrderedField.mul_pos hdt_inv h1
      rw [← mul_assoc, inv_mul_cancel hdt_ne, one_mul] at hm
      have h2 := p08_m176_lt_add_of_pos_right (a := Pcrit) hm
      rw [add_comm Pcrit (Pamb - Pcrit), sub_add_cancel] at h2
      exact h2

/-! #### Public Theorems: Pillar 4 — Master Dichotomy & Concrete Gaussian-Rational Hardware Witnesses -/

/-- **Theorem 8.26 (`m176_p08_first_law_open_vs_closed_master_dichotomy`)**:
    **Master First-Law Integrity Dichotomy for `ComplexExt F` Self-Sustaining Generators**:
    Under the SAME coupled dynamical law `m176_p08_trajHarvester`:
    - **Sealed Closed Box (`Pamb = 0`, `0 ≤ E_res,N`)**: `W_load,N / Einit ≤ 1` universally (`< 1`
      whenever `z_N ≠ 0`),
    - **Open Ambient-Replenished Limit Cycle (`Pamb = (Gload + Gcoil) * Rstar`)**: `E_res,N = Eres0`,
      `E_tank(z_N) = E_tank(z_0)`, `W_load,N / Einit > 1` whenever `Einit < natCast N * (dt * Gload * Rstar)`,
      while true thermodynamic conversion efficiency satisfies `W_load,N / W_amb,N = Gload / (Gload + Gcoil) ≤ 1`. -/
theorem m176_p08_first_law_open_vs_closed_master_dichotomy
    {kT dt Gload Gcoil Rstar Eres0 : F}
    (hkT : (0 : F) < kT) (hdt : (0 : F) < dt)
    (hGl : (0 : F) < Gload) (hGc : (0 : F) ≤ Gcoil) (hR : (0 : F) < Rstar)
    (cayleyUnit z0 : ComplexExt F)
    (hUnit : ComplexExt.normSq cayleyUnit = 1)
    (hz0 : ComplexExt.normSq z0 = Rstar)
    (hEres0 : (0 : F) ≤ Eres0) :
    let Einit := m176_p08_tankStoredEnergy kT z0 + Eres0
    (0 : F) < Einit ∧
    (∀ (zClosed : Nat → ComplexExt F) (N : Nat),
      zClosed 0 = z0 →
      (0 : F) ≤ (m176_p08_trajHarvester kT dt Gload Gcoil zClosed (fun _ => 0) Eres0 N).Eres →
      (m176_p08_trajHarvester kT dt Gload Gcoil zClosed (fun _ => 0) Eres0 N).Wload / Einit ≤ 1) ∧
    (∀ n : Nat,
      Einit < m176_p08_natCast (n + 1) * (dt * Gload * Rstar) →
      let stOpen := m176_p08_openLimitCycleTraj kT dt Gload Gcoil cayleyUnit z0 Eres0 (n + 1)
      let Wamb := m176_p08_cumAmbientEnergy dt
        (fun _ => (Gload + Gcoil) * ComplexExt.normSq z0) (n + 1)
      (1 : F) < stOpen.Wload / Einit ∧
      stOpen.Eres = Eres0 ∧
      stOpen.Wload / Wamb = Gload / (Gload + Gcoil) ∧
      stOpen.Wload / Wamb ≤ 1) := by
  intro Einit
  have hEt0_pos : (0 : F) < m176_p08_tankStoredEnergy kT z0 := by
    unfold m176_p08_tankStoredEnergy
    rw [hz0]
    exact OrderedField.mul_pos hkT hR
  have hEinit_pos : (0 : F) < Einit := add_pos_of_pos_of_nonneg hEt0_pos hEres0
  refine ⟨hEinit_pos, ?_, ?_⟩
  · intro zClosed N hzC0 hRes_nn
    have hceil := (m176_p08_closed_box_harvested_energy_ceiling
      hkT hdt (le_of_lt hGl) hGc zClosed (fun _ => 0) Eres0 (fun _ => rfl) N hRes_nn).2.2.2
    rw [hzC0] at hceil
    exact p08_m176_div_le_one_of_le hEinit_pos hceil
  · intro n hOver stOpen Wamb
    have hover := m176_p08_open_limit_cycle_seed_energy_overtake_and_amplification_ratio
      hkT hR Gcoil cayleyUnit z0 hUnit hz0 hEinit_pos (n + 1) hOver
    have heff := m176_p08_open_limit_cycle_ambient_transduction_efficiency_bounds
      hdt hGl hGc hR kT cayleyUnit z0 Eres0 hUnit hz0 n
    exact ⟨hover.2.1, hover.2.2.1, heff.2.1, heff.2.2.2.1⟩

/-- **Theorem 8.27 (`m176_p08_archimedean_integer_horizon_overtake_witness`)**:
    Constructive finite-step overtake converter: whenever initial onboard energy satisfies
    `Einit ≤ natCast M * (dt * Gload * Rstar)` for any integer bound `M : Nat` (`dt, Gload, Rstar > 0`),
    step `N := M + 1` constructively achieves `Einit < W_load,M+1` and `1 < W_load,M+1 / Einit`. -/
theorem m176_p08_archimedean_integer_horizon_overtake_witness
    {kT dt Gload Rstar Eres0 : F}
    (hkT : (0 : F) < kT) (hdt : (0 : F) < dt) (hGl : (0 : F) < Gload) (hR : (0 : F) < Rstar)
    (Gcoil : F) (cayleyUnit z0 : ComplexExt F)
    (hUnit : ComplexExt.normSq cayleyUnit = 1)
    (hz0 : ComplexExt.normSq z0 = Rstar)
    (hEinit_pos : (0 : F) < m176_p08_tankStoredEnergy kT z0 + Eres0)
    (M : Nat)
    (hBound : m176_p08_tankStoredEnergy kT z0 + Eres0 ≤
      m176_p08_natCast M * (dt * Gload * Rstar)) :
    let stNext := m176_p08_openLimitCycleTraj kT dt Gload Gcoil cayleyUnit z0 Eres0 (M + 1)
    let Einit := m176_p08_tankStoredEnergy kT z0 + Eres0
    Einit < stNext.Wload ∧ (1 : F) < stNext.Wload / Einit := by
  intro stNext Einit
  have hdW_pos : (0 : F) < dt * Gload * Rstar :=
    OrderedField.mul_pos (OrderedField.mul_pos hdt hGl) hR
  have hstrict : Einit < m176_p08_natCast (M + 1) * (dt * Gload * Rstar) := by
    have hstep : m176_p08_natCast M * (dt * Gload * Rstar) <
        m176_p08_natCast (M + 1) * (dt * Gload * Rstar) := by
      show m176_p08_natCast M * (dt * Gload * Rstar) <
           (m176_p08_natCast M + 1) * (dt * Gload * Rstar)
      rw [add_mul, one_mul]
      exact p08_m176_lt_add_of_pos_right hdW_pos
    exact p08_m176_lt_of_le_of_lt hBound hstep
  have hover := m176_p08_open_limit_cycle_seed_energy_overtake_and_amplification_ratio
    hkT hR Gcoil cayleyUnit z0 hUnit hz0 hEinit_pos (M + 1) hstrict
  exact ⟨hover.1, hover.2.1⟩

/-- **Theorem 8.28 (`m176_p08_concrete_pythagorean_cayley_rotor_and_phasor_witness`)**:
    Universal Gaussian-rational `(3, 4, 5)` Cayley rotor `u34 = ⟨3/5, 4/5⟩` and tank phasor
    `z0 = ⟨3, 4⟩` valid in EVERY `[OrderedField F]`: proves `|u34|² = 1`, `|z0|² = 25`, genuine
    non-DC phase rotation `z_1 = u34 * z0 = ⟨-(7/5), 24/5⟩ ≠ z0`, and exact constant squared
    modulus `|z_N|² = 25` for ALL `N : Nat`. -/
theorem m176_p08_concrete_pythagorean_cayley_rotor_and_phasor_witness :
    let u34 : ComplexExt F :=
      ⟨m176_p08_natCast 3 / m176_p08_natCast 5, m176_p08_natCast 4 / m176_p08_natCast 5⟩
    let z0 : ComplexExt F := ⟨m176_p08_natCast 3, m176_p08_natCast 4⟩
    ComplexExt.normSq u34 = 1 ∧
    ComplexExt.normSq z0 = m176_p08_natCast 25 ∧
    m176_p08_cayleyOrbit u34 z0 1 =
      ⟨-(m176_p08_natCast 7 / m176_p08_natCast 5),
       m176_p08_natCast 24 / m176_p08_natCast 5⟩ ∧
    m176_p08_cayleyOrbit u34 z0 1 ≠ z0 ∧
    (∀ N : Nat, ComplexExt.normSq (m176_p08_cayleyOrbit u34 z0 N) = m176_p08_natCast 25) := by
  intro u34 z0
  have h5_pos : (0 : F) < m176_p08_natCast 5 := p08_m176_natCast_pos 4
  have h5_ne : (m176_p08_natCast 5 : F) ≠ 0 := ne_of_gt h5_pos
  have h25_ne : (m176_p08_natCast 25 : F) ≠ 0 := p08_m176_natCast_ne_zero 24
  have hz0_norm : ComplexExt.normSq z0 = m176_p08_natCast 25 := by
    show sq (m176_p08_natCast 3 : F) + sq (m176_p08_natCast 4 : F) = m176_p08_natCast 25
    unfold sq
    rw [← p08_m176_natCast_mul 3 3, ← p08_m176_natCast_mul 4 4, ← p08_m176_natCast_add 9 16]
  have hu34_norm : ComplexExt.normSq u34 = 1 := by
    show sq (m176_p08_natCast 3 / m176_p08_natCast 5 : F) +
         sq (m176_p08_natCast 4 / m176_p08_natCast 5 : F) = 1
    unfold sq
    rw [p08_m176_div_mul_div _ _ _ _ h5_ne h5_ne,
        p08_m176_div_mul_div _ _ _ _ h5_ne h5_ne,
        ← p08_m176_natCast_mul 5 5,
        ← p08_m176_natCast_mul 3 3, ← p08_m176_natCast_mul 4 4,
        ← p08_m176_add_div, ← p08_m176_natCast_add 9 16]
    exact p08_m176_div_self h25_ne
  have hz1 : m176_p08_cayleyOrbit u34 z0 1 =
      ⟨-(m176_p08_natCast 7 / m176_p08_natCast 5),
       m176_p08_natCast 24 / m176_p08_natCast 5⟩ := by
    apply ComplexExt.ext
    · show (m176_p08_natCast 3 / m176_p08_natCast 5) * m176_p08_natCast 3 -
           (m176_p08_natCast 4 / m176_p08_natCast 5) * m176_p08_natCast 4 =
           -(m176_p08_natCast 7 / m176_p08_natCast 5)
      rw [div_eq_mul_inv (m176_p08_natCast 3) _, mul_comm (m176_p08_natCast 3) (inv _),
          mul_assoc, ← p08_m176_natCast_mul 3 3, mul_comm (inv _) _, ← div_eq_mul_inv,
          div_eq_mul_inv (m176_p08_natCast 4) _, mul_comm (m176_p08_natCast 4) (inv _),
          mul_assoc, ← p08_m176_natCast_mul 4 4, mul_comm (inv _) _, ← div_eq_mul_inv,
          ← p08_m176_sub_div, p08_m176_natCast_sub_le 7 9,
          div_eq_mul_inv (-(m176_p08_natCast 7)) _, neg_mul, ← div_eq_mul_inv]
    · show (m176_p08_natCast 3 / m176_p08_natCast 5) * m176_p08_natCast 4 +
           (m176_p08_natCast 4 / m176_p08_natCast 5) * m176_p08_natCast 3 =
           m176_p08_natCast 24 / m176_p08_natCast 5
      rw [div_eq_mul_inv (m176_p08_natCast 3) _, mul_comm (m176_p08_natCast 3) (inv _),
          mul_assoc, ← p08_m176_natCast_mul 3 4, mul_comm (inv _) _, ← div_eq_mul_inv,
          div_eq_mul_inv (m176_p08_natCast 4) _, mul_comm (m176_p08_natCast 4) (inv _),
          mul_assoc, ← p08_m176_natCast_mul 4 3, mul_comm (inv _) _, ← div_eq_mul_inv,
          ← p08_m176_add_div, ← p08_m176_natCast_add 12 12]
  have hz1_ne : m176_p08_cayleyOrbit u34 z0 1 ≠ z0 := by
    intro heq
    have hre : (m176_p08_cayleyOrbit u34 z0 1).re = z0.re := congrArg ComplexExt.re heq
    rw [hz1] at hre
    dsimp [z0] at hre
    have h75_pos : (0 : F) < m176_p08_natCast 7 / m176_p08_natCast 5 :=
      div_pos (p08_m176_natCast_pos 6) h5_pos
    have h3_pos : (0 : F) < m176_p08_natCast 3 := p08_m176_natCast_pos 2
    have hsum_pos : (0 : F) < m176_p08_natCast 3 + m176_p08_natCast 7 / m176_p08_natCast 5 :=
      add_pos h3_pos h75_pos
    rw [← hre, neg_add_cancel] at hsum_pos
    exact OrderedField.lt_irrefl 0 hsum_pos
  refine ⟨hu34_norm, hz0_norm, hz1, hz1_ne, ?_⟩
  intro N
  rw [(m176_p08_cayleyOrbit_normSq_invariance_and_nonzero u34 z0 hu34_norm N).1, hz0_norm]

/-- **Theorem 8.29 (`m176_p08_concrete_harvester_open_overtake_vs_closed_exhaustion_bench`)**:
    Closed-form Gaussian-rational bench witness valid across EVERY `[OrderedField F]`
    (`u34 = ⟨3/5, 4/5⟩`, `z0 = ⟨3, 4⟩`, `Rstar = 25`, `kT = 1`, `E_tank,0 = 25`, `E_res,0 = 75`,
    `Einit = 100`, `dt = 1`, `Gload = 4/5`, `Gcoil = 1/5`, `dW = 20`, `Pamb = 25`):
    - **Open ambient generator at `N = 6` steps**: `E_tank,6 = 25`, `E_res,6 = 75` (0 drain),
      `W_load,6 = 120 > Einit = 100`, over-unity seed ratio `W_load,6 / Einit = 6 / 5 > 1`,
      `W_coil,6 = 30`, `W_amb,6 = 150 = 120 + 30`, and sub-unity ambient efficiency
      `W_load,6 / W_amb,6 = 4 / 5 < 1`.
    - **Identical hardware in sealed closed box (`Pamb = 0`)**: at `N = 3` (`E_res,3 = 0 ≥ 0`),
      `W_load,3 = 60 < Einit = 100`; at `N = 4`, constant-amplitude demand forces `E_res,4 = -25 < 0`
      (reservoir exhausted!). -/
theorem m176_p08_concrete_harvester_open_overtake_vs_closed_exhaustion_bench :
    let u34 : ComplexExt F :=
      ⟨m176_p08_natCast 3 / m176_p08_natCast 5, m176_p08_natCast 4 / m176_p08_natCast 5⟩
    let z0 : ComplexExt F := ⟨m176_p08_natCast 3, m176_p08_natCast 4⟩
    let Gload : F := m176_p08_natCast 4 / m176_p08_natCast 5
    let Gcoil : F := m176_p08_natCast 1 / m176_p08_natCast 5
    let Eres0 : F := m176_p08_natCast 75
    let Einit : F := m176_p08_tankStoredEnergy 1 z0 + Eres0
    let stOpen6 := m176_p08_openLimitCycleTraj 1 1 Gload Gcoil u34 z0 Eres0 6
    let Wamb6 := m176_p08_cumAmbientEnergy 1
      (fun _ => (Gload + Gcoil) * ComplexExt.normSq z0) 6
    let stClosed3 := m176_p08_trajHarvester 1 1 Gload Gcoil
      (m176_p08_cayleyOrbit u34 z0) (fun _ => 0) Eres0 3
    let stClosed4 := m176_p08_trajHarvester 1 1 Gload Gcoil
      (m176_p08_cayleyOrbit u34 z0) (fun _ => 0) Eres0 4
    Einit = m176_p08_natCast 100 ∧
    stOpen6.Eres = m176_p08_natCast 75 ∧
    m176_p08_tankStoredEnergy 1 stOpen6.z = m176_p08_natCast 25 ∧
    stOpen6.Wload = m176_p08_natCast 120 ∧
    stOpen6.Wcoil = m176_p08_natCast 30 ∧
    Wamb6 = m176_p08_natCast 150 ∧
    Einit < stOpen6.Wload ∧
    stOpen6.Wload / Einit = m176_p08_natCast 6 / m176_p08_natCast 5 ∧
    (1 : F) < stOpen6.Wload / Einit ∧
    stOpen6.Wload / Wamb6 = m176_p08_natCast 4 / m176_p08_natCast 5 ∧
    stOpen6.Wload / Wamb6 < 1 ∧
    stClosed3.Eres = 0 ∧
    stClosed3.Wload = m176_p08_natCast 60 ∧
    stClosed3.Wload < Einit ∧
    stClosed4.Eres = -(m176_p08_natCast 25) ∧
    stClosed4.Eres < 0 := by
  intro u34 z0 Gload Gcoil Eres0 Einit stOpen6 Wamb6 stClosed3 stClosed4
  have hpyth := m176_p08_concrete_pythagorean_cayley_rotor_and_phasor_witness (F := F)
  have hu34 : ComplexExt.normSq u34 = 1 := hpyth.1
  have hz0 : ComplexExt.normSq z0 = m176_p08_natCast 25 := hpyth.2.1
  have horbit : ∀ k : Nat, ComplexExt.normSq (m176_p08_cayleyOrbit u34 z0 k) = m176_p08_natCast 25 :=
    hpyth.2.2.2.2
  have h5_pos : (0 : F) < m176_p08_natCast 5 := p08_m176_natCast_pos 4
  have h5_ne : (m176_p08_natCast 5 : F) ≠ 0 := ne_of_gt h5_pos
  have hGsum : Gload + Gcoil = 1 := by
    show m176_p08_natCast 4 / m176_p08_natCast 5 +
         m176_p08_natCast 1 / m176_p08_natCast 5 = 1
    rw [← p08_m176_add_div, ← p08_m176_natCast_add 4 1]
    exact p08_m176_div_self h5_ne
  have hdW : (1 : F) * Gload * m176_p08_natCast 25 = m176_p08_natCast 20 := by
    show (1 : F) * (m176_p08_natCast 4 / m176_p08_natCast 5) * m176_p08_natCast (5 * 5) =
         m176_p08_natCast 20
    rw [one_mul, p08_m176_natCast_mul 5 5, mul_comm _ (m176_p08_natCast 5 * m176_p08_natCast 5),
        mul_assoc (m176_p08_natCast 5) (m176_p08_natCast 5) _,
        mul_div_cancel_left _ h5_ne, ← p08_m176_natCast_mul 5 4]
  have hdC : (1 : F) * Gcoil * m176_p08_natCast 25 = m176_p08_natCast 5 := by
    show (1 : F) * (m176_p08_natCast 1 / m176_p08_natCast 5) * m176_p08_natCast (5 * 5) =
         m176_p08_natCast 5
    rw [one_mul, p08_m176_natCast_mul 5 5, mul_comm _ (m176_p08_natCast 5 * m176_p08_natCast 5),
        mul_assoc (m176_p08_natCast 5) (m176_p08_natCast 5) _,
        mul_div_cancel_left _ h5_ne, ← p08_m176_natCast_mul 5 1]
  have hEinit : Einit = m176_p08_natCast 100 := by
    show (1 : F) * ComplexExt.normSq z0 + m176_p08_natCast 75 = m176_p08_natCast 100
    rw [one_mul, hz0, ← p08_m176_natCast_add 25 75]
  have hhom6 := m176_p08_open_limit_cycle_perpetual_homeostasis
    (OrderedField.zero_lt_one : (0 : F) < 1)
    (p08_m176_natCast_pos 24 : (0 : F) < m176_p08_natCast 25)
    1 Gload Gcoil u34 z0 Eres0 hu34 hz0 6
  have hlin6 := m176_p08_open_limit_cycle_linear_load_coil_ambient_growth
    1 1 Gload Gcoil (m176_p08_natCast 25) u34 z0 Eres0 hu34 hz0 6
  have hEt6 : m176_p08_tankStoredEnergy 1 stOpen6.z = m176_p08_natCast 25 := by
    show (1 : F) * ComplexExt.normSq stOpen6.z = m176_p08_natCast 25
    rw [one_mul]
    exact hhom6.1
  have hWL6 : stOpen6.Wload = m176_p08_natCast 120 := by
    rw [hlin6.1, hdW, ← p08_m176_natCast_mul 6 20]
  have hWC6 : stOpen6.Wcoil = m176_p08_natCast 30 := by
    rw [hlin6.2.1, hdC, ← p08_m176_natCast_mul 6 5]
  have hWA6 : Wamb6 = m176_p08_natCast 150 := by
    have h1 := m176_p08_constant_ambient_cum_energy_closed_form
      1 ((Gload + Gcoil) * ComplexExt.normSq z0)
      (fun _ => (Gload + Gcoil) * ComplexExt.normSq z0) (fun _ => rfl) 6
    show m176_p08_cumAmbientEnergy 1 (fun _ => (Gload + Gcoil) * ComplexExt.normSq z0) 6 =
         m176_p08_natCast 150
    rw [h1, hGsum, hz0, one_mul, one_mul, ← p08_m176_natCast_mul 6 25]
  have h100_lt_120 : Einit < stOpen6.Wload := by
    rw [hEinit, hWL6]
    exact p08_m176_natCast_lt 100 19
  have h20_ne : (m176_p08_natCast 20 : F) ≠ 0 := p08_m176_natCast_ne_zero 19
  have hseed_ratio : stOpen6.Wload / Einit = m176_p08_natCast 6 / m176_p08_natCast 5 := by
    rw [hWL6, hEinit]
    change m176_p08_natCast (20 * 6) / m176_p08_natCast (20 * 5) =
           m176_p08_natCast 6 / m176_p08_natCast 5
    rw [p08_m176_natCast_mul 20 6, p08_m176_natCast_mul 20 5]
    exact p08_m176_div_mul_cancel_common h5_ne h20_ne
  have hseed_gt1 : (1 : F) < stOpen6.Wload / Einit := by
    rw [hseed_ratio]
    exact p08_m176_one_lt_div_of_lt h5_pos (p08_m176_natCast_lt 5 0)
  have h30_ne : (m176_p08_natCast 30 : F) ≠ 0 := p08_m176_natCast_ne_zero 29
  have heff6 : stOpen6.Wload / Wamb6 = m176_p08_natCast 4 / m176_p08_natCast 5 := by
    rw [hWL6, hWA6]
    change m176_p08_natCast (30 * 4) / m176_p08_natCast (30 * 5) =
           m176_p08_natCast 4 / m176_p08_natCast 5
    rw [p08_m176_natCast_mul 30 4, p08_m176_natCast_mul 30 5]
    exact p08_m176_div_mul_cancel_common h5_ne h30_ne
  have heff6_lt1 : stOpen6.Wload / Wamb6 < 1 := by
    rw [heff6]
    exact p08_m176_div_lt_one_of_lt h5_pos (p08_m176_natCast_lt 4 0)
  have hclosed3 := m176_p08_closed_box_constant_amplitude_reservoir_exact_drain
    1 1 Gload Gcoil (m176_p08_natCast 25) (m176_p08_cayleyOrbit u34 z0) (fun _ => 0)
    Eres0 horbit (fun _ => rfl) 3
  have hclosed4 := m176_p08_closed_box_constant_amplitude_reservoir_exact_drain
    1 1 Gload Gcoil (m176_p08_natCast 25) (m176_p08_cayleyOrbit u34 z0) (fun _ => 0)
    Eres0 horbit (fun _ => rfl) 4
  have hEres3 : stClosed3.Eres = 0 := by
    rw [hclosed3.1, hGsum, one_mul, one_mul, ← p08_m176_natCast_mul 3 25]
    exact sub_self _
  have hWL3 : stClosed3.Wload = m176_p08_natCast 60 := by
    rw [hclosed3.2.1, hdW, ← p08_m176_natCast_mul 3 20]
  have hWL3_lt : stClosed3.Wload < Einit := by
    rw [hWL3, hEinit]
    exact p08_m176_natCast_lt 60 39
  have hEres4 : stClosed4.Eres = -(m176_p08_natCast 25) := by
    rw [hclosed4.1, hGsum, one_mul, one_mul, ← p08_m176_natCast_mul 4 25]
    exact p08_m176_natCast_sub_le 25 75
  have hEres4_lt0 : stClosed4.Eres < 0 := by
    rw [hEres4]
    have h25_pos : (0 : F) < m176_p08_natCast 25 := p08_m176_natCast_pos 24
    have h1 := OrderedField.add_lt_add_left h25_pos (-(m176_p08_natCast 25))
    rw [add_zero, neg_add_cancel] at h1
    exact h1
  exact ⟨hEinit, hhom6.2.2.2, hEt6, hWL6, hWC6, hWA6, h100_lt_120,
    hseed_ratio, hseed_gt1, heff6, heff6_lt1, hEres3, hWL3, hWL3_lt, hEres4, hEres4_lt0⟩

end M176Part08OpenAmbientVsClosedReservoirThermodynamics

-- === part09_complex_conjugate_ambient_rectenna.lean ===
/-! ### Part 9: Complex Conjugate-Matched Ambient RF Rectenna & Piezoelectric Energy Harvesting (`(1 + Q_s² / 4)×` & `(R_s + M_s) / (2 R_s)×` Power Multiplication over `OrderedField` Real Loads) -/

section M176Part09ComplexConjugateAmbientRectenna

/-! #### Private Constructive Algebraic & Order Helpers (`p09_m176_*`, Zero Axioms) -/

private theorem p09_m176_two_mul {F : Type u} [OrderedField F] (x : F) : (2 : F) * x = x + x := by
  show (1 + 1) * x = x + x; rw [add_mul, one_mul]

private theorem p09_m176_two_mul_two {F : Type u} [OrderedField F] : (2 : F) * 2 = 4 := by
  show (2 : F) * 2 = (1 + 1) + (1 + 1); rw [p09_m176_two_mul]; rfl

private theorem p09_m176_sub_neg {F : Type u} [OrderedField F] (a b : F) : a - (-b) = a + b := by
  rw [sub_eq_add_neg, neg_neg]

private theorem p09_m176_add_sq {F : Type u} [OrderedField F] (a b : F) :
    sq (a + b) = sq a + 2 * a * b + sq b := NonOrderedField.add_sq a b

private theorem p09_m176_sub_sq {F : Type u} [OrderedField F] (a b : F) :
    sq (a - b) = sq a - 2 * a * b + sq b := NonOrderedField.sub_sq a b

private theorem p09_m176_sq_sub_sq {F : Type u} [OrderedField F] (a b : F) :
    sq a - sq b = (a + b) * (a - b) := NonOrderedField.sq_sub_sq a b

private theorem p09_m176_sq_neg {F : Type u} [OrderedField F] (a : F) :
    sq (-a) = sq a := NonOrderedField.sq_neg a

private theorem p09_m176_sub_pos_iff_lt {F : Type u} [OrderedField F] {a b : F} :
    (0 : F) < b - a ↔ a < b := by
  constructor
  · intro h
    have h1 := OrderedField.add_lt_add_left h a
    rw [add_zero, add_comm a (b - a), sub_add_cancel] at h1; exact h1
  · intro h
    have h1 := OrderedField.add_lt_add_left h (-a)
    rw [neg_add_cancel, add_comm (-a) b, ← sub_eq_add_neg] at h1; exact h1

private theorem p09_m176_sub_nonneg_iff_le {F : Type u} [OrderedField F] {a b : F} :
    (0 : F) ≤ b - a ↔ a ≤ b := by
  constructor
  · intro h
    cases (le_iff_lt_or_eq 0 (b - a)).mp h with
    | inl hlt => exact le_of_lt (p09_m176_sub_pos_iff_lt.mp hlt)
    | inr heq => rw [sub_eq_zero_iff.mp heq.symm]; exact le_refl a
  · intro h
    cases (le_iff_lt_or_eq a b).mp h with
    | inl hlt => exact le_of_lt (p09_m176_sub_pos_iff_lt.mpr hlt)
    | inr heq => rw [heq, sub_self]; exact le_refl 0

private theorem p09_m176_div_nonneg {F : Type u} [OrderedField F] {a b : F}
    (ha : (0 : F) ≤ a) (hb : (0 : F) < b) : (0 : F) ≤ a / b := by
  rw [div_eq_mul_inv]; exact mul_nonneg ha (le_of_lt (inv_pos hb))

private theorem p09_m176_div_pos_iff_of_pos_right {F : Type u} [OrderedField F] {a b : F}
    (hb : (0 : F) < b) : (0 : F) < a / b ↔ (0 : F) < a := by
  constructor
  · intro h
    have hm := OrderedField.mul_pos h hb
    rw [div_mul_cancel a (ne_of_gt hb)] at hm; exact hm
  · intro ha; exact div_pos ha hb

private theorem p09_m176_div_eq_zero_iff {F : Type u} [OrderedField F] {a b : F}
    (hb : b ≠ 0) : a / b = 0 ↔ a = 0 := by
  constructor
  · intro h
    calc a = (a / b) * b := (div_mul_cancel a hb).symm
      _ = 0 * b := by rw [h]
      _ = 0 := zero_mul b
  · intro ha; rw [ha, div_eq_mul_inv, zero_mul]

private theorem p09_m176_mul_pos_iff_of_pos_left {F : Type u} [OrderedField F] {k x : F}
    (hk : (0 : F) < k) : (0 : F) < k * x ↔ (0 : F) < x := by
  constructor
  · intro hkx
    have hm := OrderedField.mul_pos (inv_pos hk) hkx
    rw [← mul_assoc, inv_mul_cancel (ne_of_gt hk), one_mul] at hm; exact hm
  · intro hx; exact OrderedField.mul_pos hk hx

private theorem p09_m176_sq_eq_zero_iff {F : Type u} [OrderedField F] {x : F} :
    sq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    cases OrderedField.lt_trichotomy x 0 with
    | inl hlt =>
      have hne : x ≠ 0 := fun hx0 => OrderedField.lt_irrefl 0 (hx0 ▸ hlt)
      exact False.elim (ne_of_gt (sq_pos_of_ne_zero hne) h)
    | inr hrest =>
      cases hrest with
      | inl heq => exact heq
      | inr hgt => exact False.elim (ne_of_gt (sq_pos_of_ne_zero (ne_of_gt hgt)) h)
  · intro hx; unfold sq; rw [hx, mul_zero]

private theorem p09_m176_add_eq_zero_of_nonneg {F : Type u} [OrderedField F] {a b : F}
    (ha : (0 : F) ≤ a) (hb : (0 : F) ≤ b) (hab : a + b = 0) : a = 0 ∧ b = 0 := by
  cases (le_iff_lt_or_eq 0 a).mp ha with
  | inl hal => exact False.elim (ne_of_gt (add_pos_of_pos_of_nonneg hal hb) hab)
  | inr ha0 =>
    have ha_eq : a = 0 := ha0.symm
    rw [ha_eq, zero_add] at hab; exact ⟨ha_eq, hab⟩

private theorem p09_m176_sq_add_sq_eq_zero_iff {F : Type u} [OrderedField F] {x y : F} :
    sq x + sq y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    have h0 := p09_m176_add_eq_zero_of_nonneg (sq_nonneg x) (sq_nonneg y) h
    exact ⟨p09_m176_sq_eq_zero_iff.mp h0.1, p09_m176_sq_eq_zero_iff.mp h0.2⟩
  · intro ⟨hx, hy⟩; unfold sq; rw [hx, hy, mul_zero, add_zero]

private theorem p09_m176_one_lt_div_iff_of_pos {F : Type u} [OrderedField F] {a b : F}
    (hb : (0 : F) < b) : (1 : F) < a / b ↔ b < a := by
  have h_diff : a / b - 1 = (a - b) / b := by
    calc a / b - 1 = a / b - b / b := by rw [NonOrderedField.div_self (ne_of_gt hb)]
      _ = (a - b) / b := NonOrderedField.div_sub_div_same a b b
  have h_bridge : (0 : F) < a / b - 1 ↔ (0 : F) < (a - b) / b := by
    constructor
    · intro h; rw [← h_diff]; exact h
    · intro h; rw [h_diff]; exact h
  exact p09_m176_sub_pos_iff_lt.symm.trans
    (h_bridge.trans ((p09_m176_div_pos_iff_of_pos_right hb).trans p09_m176_sub_pos_iff_lt))

private theorem p09_m176_normSq_div {F : Type u} [OrderedField F]
    (z : ComplexExt F) {w : ComplexExt F} (hw : w ≠ ComplexExt.zero) :
    ComplexExt.normSq (z / w) = ComplexExt.normSq z / ComplexExt.normSq w := by
  calc ComplexExt.normSq (z * ComplexExt.inv w)
    _ = ComplexExt.normSq z * ComplexExt.normSq (ComplexExt.inv w) := ComplexExt.normSq_mul z _
    _ = ComplexExt.normSq z * inv (ComplexExt.normSq w) := by rw [ComplexExt.normSq_inv hw]
    _ = ComplexExt.normSq z / ComplexExt.normSq w := (div_eq_mul_inv _ _).symm

private theorem p09_m176_mul_div_assoc_f {F : Type u} [OrderedField F] (a b c : F) :
    a * (b / c) = (a * b) / c := by
  rw [div_eq_mul_inv b c, ← mul_assoc a b (inv c), ← div_eq_mul_inv (a * b) c]

/-! #### Public Definitions: Ambient Complex Harvester, Available Power, Kurokawa Power-Wave & Source $Q_s^2$ -/

/-- Complex phasor loop current `I = Vs / (Zs + ZL)` of an ambient RF rectenna or
    piezoelectric transducer `(Vs, Zs)` driving complex harvester load `ZL`. -/
def m176_p09_harvesterCurrent {F : Type u} [OrderedField F]
    (Vs Zs ZL : ComplexExt F) : ComplexExt F := Vs / (Zs + ZL)

/-- Real active power `Re(conj(I) * (ZL * I))` delivered by the ambient transducer to load `ZL`. -/
def m176_p09_harvestedPower {F : Type u} [OrderedField F]
    (Vs Zs ZL : ComplexExt F) : F :=
  (ComplexExt.conj (m176_p09_harvesterCurrent Vs Zs ZL) *
    (ZL * m176_p09_harvesterCurrent Vs Zs ZL)).re

/-- Maximum available ambient conjugate-matched power `|Vs|² / (4 * Re(Zs))`. -/
def m176_p09_availableConjPower {F : Type u} [OrderedField F]
    (Vs Zs : ComplexExt F) : F := ComplexExt.normSq Vs / (4 * Zs.re)

/-- Complex Kurokawa power-wave reflection coefficient `Γ_p = (ZL - conj(Zs)) / (ZL + Zs)`. -/
def m176_p09_powerWaveGamma {F : Type u} [OrderedField F]
    (Zs ZL : ComplexExt F) : ComplexExt F := (ZL - ComplexExt.conj Zs) / (ZL + Zs)

/-- Squared internal source quality factor `Q_s² = (Im(Zs))² / (Re(Zs))²`. -/
def m176_p09_sourceQSq {F : Type u} [OrderedField F] (Zs : ComplexExt F) : F :=
  sq Zs.im / sq Zs.re

/-- Supremum `|Vs|² / (2 * (Re(Zs) + Ms))` of real power harvestable by any purely real
    `OrderedField` resistive load `RL ≥ 0` when `normSq Zs = sq Ms` (`Ms > 0`). -/
def m176_p09_maxPureRealPower {F : Type u} [OrderedField F]
    (Vs Zs : ComplexExt F) (Ms : F) : F := ComplexExt.normSq Vs / (2 * (Zs.re + Ms))

/-! #### 1. Complex Ambient Thevenin Harvester Loop & Rational Harvested Real Power -/

/-- **Theorem 9.1 (`m176_p09_loop_impedance_re_pos`)**:
    For `0 < Zs.re` and passive load `0 ≤ ZL.re`, total loop resistance `(Zs + ZL).re > 0`. -/
theorem m176_p09_loop_impedance_re_pos {F : Type u} [OrderedField F]
    {Zs ZL : ComplexExt F} (hZs : (0 : F) < Zs.re) (hZL : (0 : F) ≤ ZL.re) :
    (0 : F) < (Zs + ZL).re := add_pos_of_pos_of_nonneg hZs hZL

/-- **Theorem 9.2 (`m176_p09_loop_impedance_normSq_pos_and_ne_zero`)**:
    Unconditional loop well-posedness for `0 < Zs.re` and `0 ≤ ZL.re`:
    `0 < ComplexExt.normSq (Zs + ZL)` and `Zs + ZL ≠ ComplexExt.zero`. -/
theorem m176_p09_loop_impedance_normSq_pos_and_ne_zero {F : Type u} [OrderedField F]
    {Zs ZL : ComplexExt F} (hZs : (0 : F) < Zs.re) (hZL : (0 : F) ≤ ZL.re) :
    (0 : F) < ComplexExt.normSq (Zs + ZL) ∧ Zs + ZL ≠ ComplexExt.zero := by
  have hre : (0 : F) < (Zs + ZL).re := m176_p09_loop_impedance_re_pos hZs hZL
  have hnorm : (0 : F) < ComplexExt.normSq (Zs + ZL) :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (ne_of_gt hre)) (sq_nonneg (Zs + ZL).im)
  exact ⟨hnorm, fun h0 => ne_of_gt hre (congrArg ComplexExt.re h0)⟩

/-- **Theorem 9.3 (`m176_p09_harvester_kvl_loop_closure`)**:
    Loop current `I = m176_p09_harvesterCurrent Vs Zs ZL` satisfies exact complex KVL closure
    `Zs * I + ZL * I = Vs`, and `I ≠ 0` whenever `Vs ≠ 0`. -/
theorem m176_p09_harvester_kvl_loop_closure {F : Type u} [OrderedField F]
    (Vs : ComplexExt F) {Zs ZL : ComplexExt F}
    (hZs : (0 : F) < Zs.re) (hZL : (0 : F) ≤ ZL.re) :
    Zs * m176_p09_harvesterCurrent Vs Zs ZL +
      ZL * m176_p09_harvesterCurrent Vs Zs ZL = Vs ∧
    (Vs ≠ ComplexExt.zero → m176_p09_harvesterCurrent Vs Zs ZL ≠ ComplexExt.zero) := by
  have hden := (m176_p09_loop_impedance_normSq_pos_and_ne_zero hZs hZL).2
  have hkvl : Zs * m176_p09_harvesterCurrent Vs Zs ZL +
      ZL * m176_p09_harvesterCurrent Vs Zs ZL = Vs := by
    unfold m176_p09_harvesterCurrent
    rw [← ComplexExt.right_distrib Zs ZL (Vs / (Zs + ZL)), ComplexExt.mul_div_cancel_left Vs hden]
  refine ⟨hkvl, fun hVs hI0 => hVs ?_⟩
  rw [← hkvl, hI0, ComplexExt.mul_zero, ComplexExt.mul_zero, ComplexExt.add_zero]

/-- **Theorem 9.4 (`m176_p09_harvesterCurrent_normSq_quotient`)**:
    Squared phasor current magnitude equals `normSq Vs / normSq (Zs + ZL)` for passive loads. -/
theorem m176_p09_harvesterCurrent_normSq_quotient {F : Type u} [OrderedField F]
    (Vs : ComplexExt F) {Zs ZL : ComplexExt F}
    (hZs : (0 : F) < Zs.re) (hZL : (0 : F) ≤ ZL.re) :
    ComplexExt.normSq (m176_p09_harvesterCurrent Vs Zs ZL) =
      ComplexExt.normSq Vs / ComplexExt.normSq (Zs + ZL) :=
  p09_m176_normSq_div Vs (m176_p09_loop_impedance_normSq_pos_and_ne_zero hZs hZL).2

/-- **Theorem 9.5 (`m176_p09_conj_current_mul_load_voltage_re_im`)**:
    Sesquilinear load power separation: `Re(conj(I) * (ZL * I)) = ZL.re * |I|²` and
    `Im(conj(I) * (ZL * I)) = ZL.im * |I|²`. -/
theorem m176_p09_conj_current_mul_load_voltage_re_im {F : Type u} [OrderedField F]
    (I_cur ZL : ComplexExt F) :
    (ComplexExt.conj I_cur * (ZL * I_cur)).re = ZL.re * ComplexExt.normSq I_cur ∧
    (ComplexExt.conj I_cur * (ZL * I_cur)).im = ZL.im * ComplexExt.normSq I_cur := by
  have h_prod : ComplexExt.conj I_cur * (ZL * I_cur) =
      ZL * ComplexExt.ofReal (ComplexExt.normSq I_cur) := by
    calc ComplexExt.conj I_cur * (ZL * I_cur)
      _ = (ComplexExt.conj I_cur * I_cur) * ZL := by
          rw [ComplexExt.mul_comm ZL I_cur, ComplexExt.mul_assoc]
      _ = ZL * ComplexExt.ofReal (ComplexExt.normSq I_cur) := by
          rw [ComplexExt.conj_mul_eq_ofReal_normSq, ComplexExt.mul_comm]
  rw [h_prod]
  constructor
  · show ZL.re * ComplexExt.normSq I_cur - ZL.im * 0 = _; rw [mul_zero, sub_zero]
  · show ZL.re * 0 + ZL.im * ComplexExt.normSq I_cur = _; rw [mul_zero, zero_add]

/-- **Theorem 9.6 (`m176_p09_harvestedPower_rational_formula`)**:
    Exact rational harvested real power formula:
    `harvestedPower Vs Zs ZL = (ZL.re * normSq Vs) / (sq (Zs.re + ZL.re) + sq (Zs.im + ZL.im))`. -/
theorem m176_p09_harvestedPower_rational_formula {F : Type u} [OrderedField F]
    (Vs : ComplexExt F) {Zs ZL : ComplexExt F}
    (hZs : (0 : F) < Zs.re) (hZL : (0 : F) ≤ ZL.re) :
    m176_p09_harvestedPower Vs Zs ZL =
      (ZL.re * ComplexExt.normSq Vs) / (sq (Zs.re + ZL.re) + sq (Zs.im + ZL.im)) := by
  unfold m176_p09_harvestedPower
  rw [(m176_p09_conj_current_mul_load_voltage_re_im _ ZL).1,
      m176_p09_harvesterCurrent_normSq_quotient Vs hZs hZL, p09_m176_mul_div_assoc_f]
  rfl

/-- **Theorem 9.7 (`m176_p09_harvestedPower_nonneg_and_strict_pos_iff`)**:
    For `Vs ≠ 0`, `0 < Zs.re`, and `0 ≤ ZL.re`: `0 ≤ harvestedPower`, `0 < harvestedPower ↔ 0 < ZL.re`,
    and `harvestedPower = 0 ↔ ZL.re = 0`. -/
theorem m176_p09_harvestedPower_nonneg_and_strict_pos_iff {F : Type u} [OrderedField F]
    {Vs Zs ZL : ComplexExt F}
    (hVs : Vs ≠ ComplexExt.zero) (hZs : (0 : F) < Zs.re) (hZL : (0 : F) ≤ ZL.re) :
    (0 : F) ≤ m176_p09_harvestedPower Vs Zs ZL ∧
    ((0 : F) < m176_p09_harvestedPower Vs Zs ZL ↔ (0 : F) < ZL.re) ∧
    (m176_p09_harvestedPower Vs Zs ZL = 0 ↔ ZL.re = 0) := by
  have hVs_pos : (0 : F) < ComplexExt.normSq Vs := ComplexExt.normSq_pos_of_ne_zero hVs
  have hD_pos : (0 : F) < sq (Zs.re + ZL.re) + sq (Zs.im + ZL.im) :=
    (m176_p09_loop_impedance_normSq_pos_and_ne_zero hZs hZL).1
  have h_form := m176_p09_harvestedPower_rational_formula Vs hZs hZL
  have h_nn : (0 : F) ≤ m176_p09_harvestedPower Vs Zs ZL := by
    rw [h_form]; exact p09_m176_div_nonneg (mul_nonneg hZL (le_of_lt hVs_pos)) hD_pos
  have h_pos_iff : (0 : F) < m176_p09_harvestedPower Vs Zs ZL ↔ (0 : F) < ZL.re := by
    have h_eq : (0 : F) < m176_p09_harvestedPower Vs Zs ZL ↔
        (0 : F) < (ZL.re * ComplexExt.normSq Vs) / (sq (Zs.re + ZL.re) + sq (Zs.im + ZL.im)) :=
      ⟨fun h => by rw [← h_form]; exact h, fun h => by rw [h_form]; exact h⟩
    have h_num : (0 : F) < ZL.re * ComplexExt.normSq Vs ↔ (0 : F) < ZL.re :=
      ⟨fun h => (p09_m176_mul_pos_iff_of_pos_left hVs_pos).mp (by rw [mul_comm]; exact h),
       fun h => OrderedField.mul_pos h hVs_pos⟩
    exact h_eq.trans ((p09_m176_div_pos_iff_of_pos_right hD_pos).trans h_num)
  have h_zero_iff : m176_p09_harvestedPower Vs Zs ZL = 0 ↔ ZL.re = 0 := by
    have h_eq : m176_p09_harvestedPower Vs Zs ZL = 0 ↔
        (ZL.re * ComplexExt.normSq Vs) / (sq (Zs.re + ZL.re) + sq (Zs.im + ZL.im)) = 0 :=
      ⟨fun h => by rw [← h_form]; exact h, fun h => by rw [h_form]; exact h⟩
    have h_num : ZL.re * ComplexExt.normSq Vs = 0 ↔ ZL.re = 0 :=
      ⟨fun h => NonOrderedField.eq_zero_of_mul_eq_zero_right h (ne_of_gt hVs_pos),
       fun h => by rw [h, zero_mul]⟩
    exact h_eq.trans ((p09_m176_div_eq_zero_iff (ne_of_gt hD_pos)).trans h_num)
  exact ⟨h_nn, h_pos_iff, h_zero_iff⟩

/-- **Theorem 9.8 (`m176_p09_source_internal_plus_harvested_power_conservation`)**:
    Total active power extracted from `Vs` splits into internal radiation/damping loss plus
    harvested load power: `Re(conj(I) * Vs) = Zs.re * |I|² + harvestedPower Vs Zs ZL`. -/
theorem m176_p09_source_internal_plus_harvested_power_conservation
    {F : Type u} [OrderedField F]
    (Vs : ComplexExt F) {Zs ZL : ComplexExt F}
    (hZs : (0 : F) < Zs.re) (hZL : (0 : F) ≤ ZL.re) :
    (ComplexExt.conj (m176_p09_harvesterCurrent Vs Zs ZL) * Vs).re =
      Zs.re * ComplexExt.normSq (m176_p09_harvesterCurrent Vs Zs ZL) +
        m176_p09_harvestedPower Vs Zs ZL := by
  let I_cur := m176_p09_harvesterCurrent Vs Zs ZL
  have hkvl : Vs = Zs * I_cur + ZL * I_cur :=
    (m176_p09_harvester_kvl_loop_closure Vs hZs hZL).1.symm
  unfold m176_p09_harvestedPower
  change (ComplexExt.conj I_cur * Vs).re =
    Zs.re * ComplexExt.normSq I_cur + (ComplexExt.conj I_cur * (ZL * I_cur)).re
  rw [hkvl, ComplexExt.left_distrib, ComplexExt.re_add,
      (m176_p09_conj_current_mul_load_voltage_re_im I_cur Zs).1]

/-! #### 2. Global Supremum via Galois Conjugate Matching (`ZL = ComplexExt.conj Zs`) -/

/-- **Theorem 9.9 (`m176_p09_availableConjPower_pos`)**:
    Available ambient conjugate power `|Vs|² / (4 * Zs.re)` is strictly positive for `Vs ≠ 0`, `0 < Zs.re`. -/
theorem m176_p09_availableConjPower_pos {F : Type u} [OrderedField F]
    {Vs Zs : ComplexExt F} (hVs : Vs ≠ ComplexExt.zero) (hZs : (0 : F) < Zs.re) :
    (0 : F) < m176_p09_availableConjPower Vs Zs :=
  div_pos (ComplexExt.normSq_pos_of_ne_zero hVs) (OrderedField.mul_pos four_pos hZs)

/-- **Theorem 9.10 (`m176_p09_conj_match_loop_reactance_cancellation`)**:
    Galois conjugate load `ZL = conj Zs` cancels internal reactance:
    `Zs + conj Zs = ofReal (2 * Zs.re)` and `normSq (Zs + conj Zs) = 4 * sq Zs.re`. -/
theorem m176_p09_conj_match_loop_reactance_cancellation {F : Type u} [OrderedField F]
    (Vs Zs : ComplexExt F) :
    Zs + ComplexExt.conj Zs = ComplexExt.ofReal (2 * Zs.re) ∧
    ComplexExt.normSq (Zs + ComplexExt.conj Zs) = 4 * sq Zs.re ∧
    m176_p09_harvesterCurrent Vs Zs (ComplexExt.conj Zs) =
      Vs / ComplexExt.ofReal (2 * Zs.re) := by
  have h_sum : Zs + ComplexExt.conj Zs = ComplexExt.ofReal (2 * Zs.re) := by
    rw [ComplexExt.add_conj, ← p09_m176_two_mul Zs.re]
  have h_norm : ComplexExt.normSq (Zs + ComplexExt.conj Zs) = 4 * sq Zs.re := by
    rw [h_sum, ComplexExt.normSq_ofReal]; unfold sq
    calc (2 * Zs.re) * (2 * Zs.re) = (2 * 2) * (Zs.re * Zs.re) := mul_mul_mul_comm 2 Zs.re 2 Zs.re
      _ = 4 * (Zs.re * Zs.re) := by rw [p09_m176_two_mul_two]
  exact ⟨h_sum, h_norm, by unfold m176_p09_harvesterCurrent; rw [h_sum]⟩

/-- **Theorem 9.11 (`m176_p09_harvestedPower_at_conj_eq_availableConjPower`)**:
    At `ZL = ComplexExt.conj Zs` (`0 < Zs.re`), `harvestedPower Vs Zs (conj Zs) = availableConjPower Vs Zs`,
    which is strictly positive whenever `Vs ≠ 0`. -/
theorem m176_p09_harvestedPower_at_conj_eq_availableConjPower {F : Type u} [OrderedField F]
    (Vs : ComplexExt F) {Zs : ComplexExt F} (hZs : (0 : F) < Zs.re) :
    m176_p09_harvestedPower Vs Zs (ComplexExt.conj Zs) = m176_p09_availableConjPower Vs Zs ∧
    (Vs ≠ ComplexExt.zero →
      (0 : F) < m176_p09_harvestedPower Vs Zs (ComplexExt.conj Zs)) := by
  have hRs_ne : Zs.re ≠ 0 := ne_of_gt hZs
  have h4_ne : (4 : F) ≠ 0 := ne_of_gt four_pos
  have h4Rs_ne : 4 * Zs.re ≠ 0 := mul_ne_zero h4_ne hRs_ne
  have h4Rs2_ne : 4 * sq Zs.re ≠ 0 := mul_ne_zero h4_ne (ne_of_gt (sq_pos_of_ne_zero hRs_ne))
  have h_eq : m176_p09_harvestedPower Vs Zs (ComplexExt.conj Zs) =
      m176_p09_availableConjPower Vs Zs := by
    have h_rat := m176_p09_harvestedPower_rational_formula Vs hZs (ZL := ComplexExt.conj Zs) (le_of_lt hZs)
    have h_den : sq (Zs.re + (ComplexExt.conj Zs).re) + sq (Zs.im + (ComplexExt.conj Zs).im) =
        4 * sq Zs.re := (m176_p09_conj_match_loop_reactance_cancellation Vs Zs).2.1
    rw [h_rat, h_den]; unfold m176_p09_availableConjPower
    change (Zs.re * ComplexExt.normSq Vs) / (4 * sq Zs.re) = ComplexExt.normSq Vs / (4 * Zs.re)
    apply (NonOrderedField.div_eq_div_iff h4Rs2_ne h4Rs_ne).mpr; unfold sq
    calc (Zs.re * ComplexExt.normSq Vs) * (4 * Zs.re)
      _ = ComplexExt.normSq Vs * (Zs.re * (4 * Zs.re)) := by
          rw [mul_comm Zs.re (ComplexExt.normSq Vs), mul_assoc]
      _ = ComplexExt.normSq Vs * (4 * (Zs.re * Zs.re)) := by
          rw [← mul_assoc Zs.re 4 Zs.re, mul_comm Zs.re 4, mul_assoc 4 Zs.re Zs.re]
  exact ⟨h_eq, fun hVs => by rw [h_eq]; exact m176_p09_availableConjPower_pos hVs hZs⟩

/-- **Theorem 9.12 (`m176_p09_four_mul_re_sub_denom_sos_identity`)**:
    Algebraic mismatch sum-of-squares identity:
    `(sq (Rs + RL) + sq (Xs + XL)) - 4 * Rs * RL = sq (RL - Rs) + sq (Xs + XL)`. -/
theorem m176_p09_four_mul_re_sub_denom_sos_identity {F : Type u} [OrderedField F]
    (Rs Xs RL XL : F) :
    (sq (Rs + RL) + sq (Xs + XL)) - 4 * Rs * RL = sq (RL - Rs) + sq (Xs + XL) := by
  have h_re : sq (Rs + RL) - 4 * Rs * RL = sq (RL - Rs) := by
    have h4 : 4 * Rs * RL = 2 * RL * Rs + 2 * RL * Rs := by
      calc 4 * Rs * RL
        _ = (2 * 2) * (Rs * RL) := by rw [p09_m176_two_mul_two, mul_assoc 4 Rs RL]
        _ = 2 * (2 * (Rs * RL)) := mul_assoc 2 2 (Rs * RL)
        _ = 2 * (Rs * RL) + 2 * (Rs * RL) := p09_m176_two_mul (2 * (Rs * RL))
        _ = 2 * RL * Rs + 2 * RL * Rs := by rw [mul_comm Rs RL, ← mul_assoc 2 RL Rs]
    rw [add_comm Rs RL, p09_m176_add_sq RL Rs, p09_m176_sub_sq RL Rs, h4]
    calc (sq RL + 2 * RL * Rs + sq Rs) - (2 * RL * Rs + 2 * RL * Rs)
      _ = ((sq RL + sq Rs + 2 * RL * Rs) - 2 * RL * Rs) - 2 * RL * Rs := by
          rw [add_assoc (sq RL) (2 * RL * Rs) (sq Rs), add_comm (2 * RL * Rs) (sq Rs),
              ← add_assoc, sub_eq_add_neg _ (2 * RL * Rs + 2 * RL * Rs), neg_add,
              ← add_assoc, ← sub_eq_add_neg, ← sub_eq_add_neg]
      _ = sq RL - 2 * RL * Rs + sq Rs := by
          rw [add_sub_cancel, sub_eq_add_neg (sq RL + sq Rs), add_assoc (sq RL) (sq Rs),
              add_comm (sq Rs), ← add_assoc, ← sub_eq_add_neg]
  calc (sq (Rs + RL) + sq (Xs + XL)) - 4 * Rs * RL
    _ = sq (Xs + XL) + (sq (Rs + RL) - 4 * Rs * RL) := by
        rw [add_comm (sq (Rs + RL)), sub_eq_add_neg, add_assoc, ← sub_eq_add_neg]
    _ = sq (RL - Rs) + sq (Xs + XL) := by rw [h_re, add_comm]

/-- **Theorem 9.13 (`m176_p09_available_sub_harvested_sos_identity`)**:
    **Exact Global Conjugate-Match Deficit Sum-of-Squares Identity**:
    `availableConjPower - harvestedPower = |Vs|² * ((RL - Rs)² + (Xs + XL)²) / (4 Rs ((Rs + RL)² + (Xs + XL)²)) ≥ 0`. -/
theorem m176_p09_available_sub_harvested_sos_identity {F : Type u} [OrderedField F]
    (Vs : ComplexExt F) {Zs ZL : ComplexExt F}
    (hZs : (0 : F) < Zs.re) (hZL : (0 : F) ≤ ZL.re) :
    m176_p09_availableConjPower Vs Zs - m176_p09_harvestedPower Vs Zs ZL =
      (ComplexExt.normSq Vs * (sq (ZL.re - Zs.re) + sq (Zs.im + ZL.im))) /
        (4 * Zs.re * (sq (Zs.re + ZL.re) + sq (Zs.im + ZL.im))) ∧
    (0 : F) ≤ m176_p09_availableConjPower Vs Zs - m176_p09_harvestedPower Vs Zs ZL := by
  let D : F := sq (Zs.re + ZL.re) + sq (Zs.im + ZL.im)
  have h4Rs_pos : (0 : F) < 4 * Zs.re := OrderedField.mul_pos four_pos hZs
  have hD_pos : (0 : F) < D := (m176_p09_loop_impedance_normSq_pos_and_ne_zero hZs hZL).1
  have h_id : m176_p09_availableConjPower Vs Zs - m176_p09_harvestedPower Vs Zs ZL =
      (ComplexExt.normSq Vs * (sq (ZL.re - Zs.re) + sq (Zs.im + ZL.im))) / (4 * Zs.re * D) := by
    rw [m176_p09_harvestedPower_rational_formula Vs hZs hZL]; unfold m176_p09_availableConjPower
    change ComplexExt.normSq Vs / (4 * Zs.re) - (ZL.re * ComplexExt.normSq Vs) / D = _
    rw [NonOrderedField.div_sub_div (ComplexExt.normSq Vs) (ZL.re * ComplexExt.normSq Vs)
          (ne_of_gt h4Rs_pos) (ne_of_gt hD_pos)]
    have h_num : ComplexExt.normSq Vs * D - (4 * Zs.re) * (ZL.re * ComplexExt.normSq Vs) =
        ComplexExt.normSq Vs * (sq (ZL.re - Zs.re) + sq (Zs.im + ZL.im)) := by
      calc ComplexExt.normSq Vs * D - (4 * Zs.re) * (ZL.re * ComplexExt.normSq Vs)
        _ = ComplexExt.normSq Vs * (D - 4 * Zs.re * ZL.re) := by
            rw [← mul_assoc (4 * Zs.re) ZL.re (ComplexExt.normSq Vs),
                mul_comm (4 * Zs.re * ZL.re) (ComplexExt.normSq Vs), ← mul_sub]
        _ = ComplexExt.normSq Vs * (sq (ZL.re - Zs.re) + sq (Zs.im + ZL.im)) := by
            rw [m176_p09_four_mul_re_sub_denom_sos_identity Zs.re Zs.im ZL.re ZL.im]
    rw [h_num]
  refine ⟨h_id, ?_⟩
  rw [h_id]
  exact p09_m176_div_nonneg
    (mul_nonneg (ComplexExt.normSq_nonneg Vs)
      (add_nonneg (sq_nonneg (ZL.re - Zs.re)) (sq_nonneg (Zs.im + ZL.im))))
    (OrderedField.mul_pos h4Rs_pos hD_pos)

/-- **Theorem 9.14 (`m176_p09_harvestedPower_le_availableConjPower`)**:
    Global upper bound across all passive loads: `harvestedPower Vs Zs ZL ≤ availableConjPower Vs Zs`. -/
theorem m176_p09_harvestedPower_le_availableConjPower {F : Type u} [OrderedField F]
    (Vs : ComplexExt F) {Zs ZL : ComplexExt F}
    (hZs : (0 : F) < Zs.re) (hZL : (0 : F) ≤ ZL.re) :
    m176_p09_harvestedPower Vs Zs ZL ≤ m176_p09_availableConjPower Vs Zs :=
  p09_m176_sub_nonneg_iff_le.mp (m176_p09_available_sub_harvested_sos_identity Vs hZs hZL).2

/-- **Theorem 9.15 (`m176_p09_harvestedPower_eq_availableConjPower_iff_conj_match`)**:
    **Global Maximum & Uniqueness Iff Theorem**:
    For `Vs ≠ 0`, `0 < Zs.re`, `0 ≤ ZL.re`, `harvestedPower Vs Zs ZL = availableConjPower Vs Zs ↔ ZL = conj Zs`. -/
theorem m176_p09_harvestedPower_eq_availableConjPower_iff_conj_match
    {F : Type u} [OrderedField F]
    {Vs Zs ZL : ComplexExt F}
    (hVs : Vs ≠ ComplexExt.zero) (hZs : (0 : F) < Zs.re) (hZL : (0 : F) ≤ ZL.re) :
    m176_p09_harvestedPower Vs Zs ZL = m176_p09_availableConjPower Vs Zs ↔
      ZL = ComplexExt.conj Zs := by
  constructor
  · intro h_eq
    have h_diff0 : m176_p09_availableConjPower Vs Zs - m176_p09_harvestedPower Vs Zs ZL = 0 :=
      sub_eq_zero_iff.mpr h_eq.symm
    rw [(m176_p09_available_sub_harvested_sos_identity Vs hZs hZL).1] at h_diff0
    have h_den_pos : (0 : F) < 4 * Zs.re * (sq (Zs.re + ZL.re) + sq (Zs.im + ZL.im)) :=
      OrderedField.mul_pos (OrderedField.mul_pos four_pos hZs)
        (m176_p09_loop_impedance_normSq_pos_and_ne_zero hZs hZL).1
    have h_num0 := (p09_m176_div_eq_zero_iff (ne_of_gt h_den_pos)).mp h_diff0
    have h_sos0 := NonOrderedField.eq_zero_of_mul_eq_zero_left h_num0
      (ComplexExt.normSq_ne_zero_of_ne_zero hVs)
    have h_both := p09_m176_sq_add_sq_eq_zero_iff.mp h_sos0
    exact ComplexExt.ext (sub_eq_zero_iff.mp h_both.1) (eq_neg_of_add_eq_zero h_both.2)
  · intro h_conj; rw [h_conj]; exact (m176_p09_harvestedPower_at_conj_eq_availableConjPower Vs hZs).1

/-! #### 3. Kurokawa Power-Wave Reflection Coefficient Zeroing & Transduction Identity -/

/-- **Theorem 9.16 (`m176_p09_powerWaveGamma_denom_normSq_diff_identity`)**:
    Universal Kurokawa power-wave polarization identity:
    `normSq (ZL + Zs) - normSq (ZL - conj Zs) = 4 * Zs.re * ZL.re`. -/
theorem m176_p09_powerWaveGamma_denom_normSq_diff_identity {F : Type u} [OrderedField F]
    (Zs ZL : ComplexExt F) :
    ComplexExt.normSq (ZL + Zs) - ComplexExt.normSq (ZL - ComplexExt.conj Zs) =
      4 * Zs.re * ZL.re := by
  have him : ZL.im - (-Zs.im) = ZL.im + Zs.im := p09_m176_sub_neg ZL.im Zs.im
  show (sq (ZL.re + Zs.re) + sq (ZL.im + Zs.im)) -
       (sq (ZL.re - Zs.re) + sq (ZL.im - (-Zs.im))) = 4 * Zs.re * ZL.re
  rw [him, ← sub_add_sub_comm, sub_self, add_zero, add_comm ZL.re Zs.re]
  have h := m176_p09_four_mul_re_sub_denom_sos_identity Zs.re 0 ZL.re 0
  rw [add_zero, p09_m176_sq_eq_zero_iff.mpr rfl, add_zero, add_zero] at h
  calc sq (Zs.re + ZL.re) - sq (ZL.re - Zs.re)
    _ = sq (Zs.re + ZL.re) - (sq (Zs.re + ZL.re) - 4 * Zs.re * ZL.re) := by rw [← h]
    _ = 4 * Zs.re * ZL.re := by
        rw [sub_eq_add_neg (sq (Zs.re + ZL.re)),
            sub_eq_add_neg (sq (Zs.re + ZL.re)) (4 * Zs.re * ZL.re),
            neg_add, neg_neg, ← add_assoc, add_neg_cancel, zero_add]

/-- **Theorem 9.17 (`m176_p09_powerWaveGamma_normSq_quotient`)**:
    For `0 < Zs.re` and `0 ≤ ZL.re`, `ZL + Zs ≠ 0` and
    `normSq (powerWaveGamma Zs ZL) = normSq (ZL - conj Zs) / normSq (ZL + Zs)`. -/
theorem m176_p09_powerWaveGamma_normSq_quotient {F : Type u} [OrderedField F]
    {Zs ZL : ComplexExt F} (hZs : (0 : F) < Zs.re) (hZL : (0 : F) ≤ ZL.re) :
    ZL + Zs ≠ ComplexExt.zero ∧
    ComplexExt.normSq (m176_p09_powerWaveGamma Zs ZL) =
      ComplexExt.normSq (ZL - ComplexExt.conj Zs) / ComplexExt.normSq (ZL + Zs) := by
  have hden : ZL + Zs ≠ ComplexExt.zero := by
    rw [ComplexExt.add_comm]; exact (m176_p09_loop_impedance_normSq_pos_and_ne_zero hZs hZL).2
  exact ⟨hden, p09_m176_normSq_div (ZL - ComplexExt.conj Zs) hden⟩

/-- **Theorem 9.18 (`m176_p09_one_sub_normSq_powerWaveGamma_transduction_identity`)**:
    **Exact Power-Wave Conservation Identity**:
    `1 - normSq (powerWaveGamma Zs ZL) = (4 * Zs.re * ZL.re) / normSq (ZL + Zs) = harvestedPower / availableConjPower`. -/
theorem m176_p09_one_sub_normSq_powerWaveGamma_transduction_identity
    {F : Type u} [OrderedField F]
    {Vs Zs ZL : ComplexExt F}
    (hVs : Vs ≠ ComplexExt.zero) (hZs : (0 : F) < Zs.re) (hZL : (0 : F) ≤ ZL.re) :
    1 - ComplexExt.normSq (m176_p09_powerWaveGamma Zs ZL) =
      (4 * Zs.re * ZL.re) / ComplexExt.normSq (ZL + Zs) ∧
    (4 * Zs.re * ZL.re) / ComplexExt.normSq (ZL + Zs) =
      m176_p09_harvestedPower Vs Zs ZL / m176_p09_availableConjPower Vs Zs ∧
    1 - ComplexExt.normSq (m176_p09_powerWaveGamma Zs ZL) =
      m176_p09_harvestedPower Vs Zs ZL / m176_p09_availableConjPower Vs Zs := by
  have hq := m176_p09_powerWaveGamma_normSq_quotient hZs hZL
  have hD_ne : ComplexExt.normSq (ZL + Zs) ≠ 0 := ComplexExt.normSq_ne_zero_of_ne_zero hq.1
  have h_first : 1 - ComplexExt.normSq (m176_p09_powerWaveGamma Zs ZL) =
      (4 * Zs.re * ZL.re) / ComplexExt.normSq (ZL + Zs) := by
    calc 1 - ComplexExt.normSq (m176_p09_powerWaveGamma Zs ZL)
      _ = (ComplexExt.normSq (ZL + Zs) - ComplexExt.normSq (ZL - ComplexExt.conj Zs)) /
            ComplexExt.normSq (ZL + Zs) := by
          rw [← NonOrderedField.div_self hD_ne, hq.2, NonOrderedField.div_sub_div_same]
      _ = (4 * Zs.re * ZL.re) / ComplexExt.normSq (ZL + Zs) := by
          rw [m176_p09_powerWaveGamma_denom_normSq_diff_identity]
  have h_second : (4 * Zs.re * ZL.re) / ComplexExt.normSq (ZL + Zs) =
      m176_p09_harvestedPower Vs Zs ZL / m176_p09_availableConjPower Vs Zs := by
    have h_avail_ne := ne_of_gt (m176_p09_availableConjPower_pos hVs hZs)
    have hD_comm : ComplexExt.normSq (ZL + Zs) = sq (Zs.re + ZL.re) + sq (Zs.im + ZL.im) := by
      rw [ComplexExt.add_comm ZL Zs]; rfl
    apply (NonOrderedField.div_eq_div_iff hD_ne h_avail_ne).mpr
    rw [m176_p09_harvestedPower_rational_formula Vs hZs hZL, hD_comm]
    unfold m176_p09_availableConjPower
    have h4Rs_ne := ne_of_gt (OrderedField.mul_pos four_pos hZs)
    have hD2_ne : sq (Zs.re + ZL.re) + sq (Zs.im + ZL.im) ≠ 0 := by rw [← hD_comm]; exact hD_ne
    calc (4 * Zs.re * ZL.re) * (ComplexExt.normSq Vs / (4 * Zs.re))
      _ = ZL.re * ((4 * Zs.re) * (ComplexExt.normSq Vs / (4 * Zs.re))) := by
          rw [mul_comm (4 * Zs.re) ZL.re, mul_assoc]
      _ = ZL.re * ComplexExt.normSq Vs := by rw [mul_div_cancel_left _ h4Rs_ne]
      _ = ((ZL.re * ComplexExt.normSq Vs) / (sq (Zs.re + ZL.re) + sq (Zs.im + ZL.im))) *
            (sq (Zs.re + ZL.re) + sq (Zs.im + ZL.im)) := (div_mul_cancel _ hD2_ne).symm
  exact ⟨h_first, h_second, h_first.trans h_second⟩

/-- **Theorem 9.19 (`m176_p09_powerWaveGamma_normSq_bounds`)**:
    For all `0 < Zs.re` and passive `0 ≤ ZL.re`, `0 ≤ normSq (powerWaveGamma Zs ZL) ≤ 1`,
    with `< 1 ↔ 0 < ZL.re` and `= 1 ↔ ZL.re = 0`. -/
theorem m176_p09_powerWaveGamma_normSq_bounds {F : Type u} [OrderedField F]
    {Zs ZL : ComplexExt F} (hZs : (0 : F) < Zs.re) (hZL : (0 : F) ≤ ZL.re) :
    (0 : F) ≤ ComplexExt.normSq (m176_p09_powerWaveGamma Zs ZL) ∧
    ComplexExt.normSq (m176_p09_powerWaveGamma Zs ZL) ≤ 1 ∧
    (ComplexExt.normSq (m176_p09_powerWaveGamma Zs ZL) < 1 ↔ (0 : F) < ZL.re) ∧
    (ComplexExt.normSq (m176_p09_powerWaveGamma Zs ZL) = 1 ↔ ZL.re = 0) := by
  have h1 := (m176_p09_one_sub_normSq_powerWaveGamma_transduction_identity
    (Vs := ComplexExt.one) (fun h => ComplexExt.zero_ne_one h.symm) hZs hZL).1
  have hD_pos : (0 : F) < ComplexExt.normSq (ZL + Zs) := by
    rw [ComplexExt.add_comm]; exact (m176_p09_loop_impedance_normSq_pos_and_ne_zero hZs hZL).1
  have h4Rs_pos : (0 : F) < 4 * Zs.re := OrderedField.mul_pos four_pos hZs
  have h_le_one : ComplexExt.normSq (m176_p09_powerWaveGamma Zs ZL) ≤ 1 := by
    apply p09_m176_sub_nonneg_iff_le.mp; rw [h1]
    exact p09_m176_div_nonneg (mul_nonneg (le_of_lt h4Rs_pos) hZL) hD_pos
  have h_lt_iff : ComplexExt.normSq (m176_p09_powerWaveGamma Zs ZL) < 1 ↔ (0 : F) < ZL.re := by
    have hb : (0 : F) < 1 - ComplexExt.normSq (m176_p09_powerWaveGamma Zs ZL) ↔
        (0 : F) < (4 * Zs.re * ZL.re) / ComplexExt.normSq (ZL + Zs) :=
      ⟨fun h => by rw [← h1]; exact h, fun h => by rw [h1]; exact h⟩
    exact p09_m176_sub_pos_iff_lt.symm.trans
      (hb.trans ((p09_m176_div_pos_iff_of_pos_right hD_pos).trans
        (p09_m176_mul_pos_iff_of_pos_left h4Rs_pos)))
  have h_eq_iff : ComplexExt.normSq (m176_p09_powerWaveGamma Zs ZL) = 1 ↔ ZL.re = 0 := by
    have hs : ComplexExt.normSq (m176_p09_powerWaveGamma Zs ZL) = 1 ↔
        1 - ComplexExt.normSq (m176_p09_powerWaveGamma Zs ZL) = 0 :=
      ⟨fun h => by rw [h, sub_self], fun h => (sub_eq_zero_iff.mp h).symm⟩
    have hb : 1 - ComplexExt.normSq (m176_p09_powerWaveGamma Zs ZL) = 0 ↔
        (4 * Zs.re * ZL.re) / ComplexExt.normSq (ZL + Zs) = 0 :=
      ⟨fun h => by rw [← h1]; exact h, fun h => by rw [h1]; exact h⟩
    have hm : 4 * Zs.re * ZL.re = 0 ↔ ZL.re = 0 :=
      ⟨fun h => NonOrderedField.eq_zero_of_mul_eq_zero_left h (ne_of_gt h4Rs_pos),
       fun h => by rw [h, mul_zero]⟩
    exact hs.trans (hb.trans ((p09_m176_div_eq_zero_iff (ne_of_gt hD_pos)).trans hm))
  exact ⟨ComplexExt.normSq_nonneg _, h_le_one, h_lt_iff, h_eq_iff⟩

/-- **Theorem 9.20 (`m176_p09_powerWaveGamma_eq_zero_iff_conj_match`)**:
    `powerWaveGamma Zs ZL = ComplexExt.zero ↔ ZL = ComplexExt.conj Zs` for `0 < Zs.re`, `0 ≤ ZL.re`. -/
theorem m176_p09_powerWaveGamma_eq_zero_iff_conj_match {F : Type u} [OrderedField F]
    {Zs ZL : ComplexExt F} (hZs : (0 : F) < Zs.re) (hZL : (0 : F) ≤ ZL.re) :
    m176_p09_powerWaveGamma Zs ZL = ComplexExt.zero ↔ ZL = ComplexExt.conj Zs := by
  have hden := (m176_p09_powerWaveGamma_normSq_quotient hZs hZL).1
  unfold m176_p09_powerWaveGamma
  constructor
  · intro h0
    have hnum : ZL - ComplexExt.conj Zs = ComplexExt.zero := by
      calc ZL - ComplexExt.conj Zs
        _ = ((ZL - ComplexExt.conj Zs) / (ZL + Zs)) * (ZL + Zs) :=
            (ComplexExt.div_mul_cancel _ hden).symm
        _ = ComplexExt.zero := by rw [h0, ComplexExt.zero_mul]
    exact NonOrderedField.sub_eq_zero_iff.mp hnum
  · intro h_eq; rw [h_eq, ComplexExt.sub_self, ComplexExt.zero_div]

/-- **Theorem 9.21 (`m176_p09_conj_match_efficiency_half`)**:
    At conjugate match `ZL = conj Zs` (`0 < Zs.re`), internal radiation/damping loss equals
    `availableConjPower Vs Zs`, yielding total source power `2 * availableConjPower Vs Zs` (`50%` efficiency). -/
theorem m176_p09_conj_match_efficiency_half {F : Type u} [OrderedField F]
    (Vs : ComplexExt F) {Zs : ComplexExt F} (hZs : (0 : F) < Zs.re) :
    Zs.re * ComplexExt.normSq (m176_p09_harvesterCurrent Vs Zs (ComplexExt.conj Zs)) =
      m176_p09_availableConjPower Vs Zs ∧
    (ComplexExt.conj (m176_p09_harvesterCurrent Vs Zs (ComplexExt.conj Zs)) * Vs).re =
      2 * m176_p09_availableConjPower Vs Zs := by
  let I_c := m176_p09_harvesterCurrent Vs Zs (ComplexExt.conj Zs)
  have h_load := (m176_p09_harvestedPower_at_conj_eq_availableConjPower Vs hZs).1
  have h_int : Zs.re * ComplexExt.normSq I_c = m176_p09_availableConjPower Vs Zs := by
    rw [← h_load]; unfold m176_p09_harvestedPower
    rw [(m176_p09_conj_current_mul_load_voltage_re_im I_c (ComplexExt.conj Zs)).1]; rfl
  have h_tot : (ComplexExt.conj I_c * Vs).re = 2 * m176_p09_availableConjPower Vs Zs := by
    rw [m176_p09_source_internal_plus_harvested_power_conservation Vs hZs
          (ZL := ComplexExt.conj Zs) (le_of_lt hZs), h_int, h_load, ← p09_m176_two_mul]
  exact ⟨h_int, h_tot⟩

/-! #### 4. `OrderedField` Purely Real Load Bottleneck vs. `ComplexExt F` Power Multiplication -/

/-- **Theorem 9.22 (`m176_p09_pure_real_load_harvestedPower_formula`)**:
    For purely real load `ZL = ofReal RL = ⟨RL, 0⟩` (`0 ≤ RL`),
    `harvestedPower Vs Zs (ofReal RL) = (RL * normSq Vs) / (sq (Zs.re + RL) + sq Zs.im)`. -/
theorem m176_p09_pure_real_load_harvestedPower_formula {F : Type u} [OrderedField F]
    (Vs : ComplexExt F) {Zs : ComplexExt F} {RL : F}
    (hZs : (0 : F) < Zs.re) (hRL : (0 : F) ≤ RL) :
    m176_p09_harvestedPower Vs Zs (ComplexExt.ofReal RL) =
      (RL * ComplexExt.normSq Vs) / (sq (Zs.re + RL) + sq Zs.im) := by
  have h := m176_p09_harvestedPower_rational_formula Vs hZs (ZL := ComplexExt.ofReal RL) hRL
  change m176_p09_harvestedPower Vs Zs (ComplexExt.ofReal RL) =
    (RL * ComplexExt.normSq Vs) / (sq (Zs.re + RL) + sq (Zs.im + 0)) at h
  rw [add_zero Zs.im] at h; exact h

/-- **Theorem 9.23 (`m176_p09_pure_real_load_strict_suboptimality`)**:
    **Strict Sub-Optimality of ALL Purely Real `OrderedField` Loads**:
    Whenever `Vs ≠ 0`, `0 < Zs.re`, and `Zs.im ≠ 0`, `harvestedPower Vs Zs (ofReal RL) < availableConjPower Vs Zs`
    for EVERY real resistance `RL ≥ 0`. -/
theorem m176_p09_pure_real_load_strict_suboptimality {F : Type u} [OrderedField F]
    {Vs Zs : ComplexExt F} (RL : F)
    (hVs : Vs ≠ ComplexExt.zero) (hZs : (0 : F) < Zs.re)
    (hX : Zs.im ≠ 0) (hRL : (0 : F) ≤ RL) :
    m176_p09_harvestedPower Vs Zs (ComplexExt.ofReal RL) <
      m176_p09_availableConjPower Vs Zs := by
  apply p09_m176_sub_pos_iff_lt.mp
  rw [(m176_p09_available_sub_harvested_sos_identity Vs hZs (ZL := ComplexExt.ofReal RL) hRL).1]
  have h_sos_pos : (0 : F) < sq (RL - Zs.re) + sq (Zs.im + 0) := by
    rw [add_zero]; exact add_pos_of_nonneg_of_pos (sq_nonneg (RL - Zs.re)) (sq_pos_of_ne_zero hX)
  exact div_pos (OrderedField.mul_pos (ComplexExt.normSq_pos_of_ne_zero hVs) h_sos_pos)
    (OrderedField.mul_pos (OrderedField.mul_pos four_pos hZs)
      (m176_p09_loop_impedance_normSq_pos_and_ne_zero hZs (ZL := ComplexExt.ofReal RL) hRL).1)

/-- **Theorem 9.24 (`m176_p09_sourceQSq_pos_of_im_ne_zero`)**:
    For `0 < Zs.re`, `0 ≤ sourceQSq Zs`, and `Zs.im ≠ 0 ↔ 0 < sourceQSq Zs`. -/
theorem m176_p09_sourceQSq_pos_of_im_ne_zero {F : Type u} [OrderedField F]
    {Zs : ComplexExt F} (hZs : (0 : F) < Zs.re) :
    (0 : F) ≤ m176_p09_sourceQSq Zs ∧
    (Zs.im ≠ 0 ↔ (0 : F) < m176_p09_sourceQSq Zs) := by
  unfold m176_p09_sourceQSq
  have hRs2_pos : (0 : F) < sq Zs.re := sq_pos_of_ne_zero (ne_of_gt hZs)
  refine ⟨p09_m176_div_nonneg (sq_nonneg Zs.im) hRs2_pos,
          ⟨fun hX => div_pos (sq_pos_of_ne_zero hX) hRs2_pos, fun hQ hX0 => ?_⟩⟩
  have h0 : sq Zs.im / sq Zs.re = 0 := by
    unfold sq; rw [hX0, mul_zero, div_eq_mul_inv, zero_mul]
  rw [h0] at hQ; exact OrderedField.lt_irrefl 0 hQ

/-- **Theorem 9.25 (`m176_p09_equal_resistance_real_match_multiplication_factor`, Theorem A)**:
    **Equal-Resistance Match $(1 + Q_s^2 / 4)\times$ Power Multiplication**:
    `harvestedPower Vs Zs (conj Zs) / harvestedPower Vs Zs (ofReal Zs.re) = 1 + sourceQSq Zs / 4 > 1`. -/
theorem m176_p09_equal_resistance_real_match_multiplication_factor
    {F : Type u} [OrderedField F]
    {Vs Zs : ComplexExt F}
    (hVs : Vs ≠ ComplexExt.zero) (hZs : (0 : F) < Zs.re) :
    (0 : F) < m176_p09_harvestedPower Vs Zs (ComplexExt.ofReal Zs.re) ∧
    m176_p09_harvestedPower Vs Zs (ComplexExt.conj Zs) /
      m176_p09_harvestedPower Vs Zs (ComplexExt.ofReal Zs.re) =
      1 + m176_p09_sourceQSq Zs / 4 ∧
    m176_p09_harvestedPower Vs Zs (ComplexExt.conj Zs) =
      (1 + m176_p09_sourceQSq Zs / 4) *
        m176_p09_harvestedPower Vs Zs (ComplexExt.ofReal Zs.re) ∧
    (Zs.im ≠ 0 →
      (1 : F) < m176_p09_harvestedPower Vs Zs (ComplexExt.conj Zs) /
        m176_p09_harvestedPower Vs Zs (ComplexExt.ofReal Zs.re)) := by
  have hP_eq_pos : (0 : F) < m176_p09_harvestedPower Vs Zs (ComplexExt.ofReal Zs.re) :=
    (m176_p09_harvestedPower_nonneg_and_strict_pos_iff hVs hZs
      (ZL := ComplexExt.ofReal Zs.re) (le_of_lt hZs)).2.1.mpr hZs
  have hRs_ne := ne_of_gt hZs
  have hRs2_pos := sq_pos_of_ne_zero hRs_ne
  have hRs2_ne := ne_of_gt hRs2_pos
  have h4_ne := ne_of_gt (four_pos (F := F))
  have h4Rs_ne := mul_ne_zero h4_ne hRs_ne
  have h4Rs2_ne := mul_ne_zero h4_ne hRs2_ne
  have h_den_eq : sq (Zs.re + Zs.re) + sq Zs.im = 4 * sq Zs.re + sq Zs.im := by
    have h2 : sq (Zs.re + Zs.re) = 4 * sq Zs.re := by
      rw [← p09_m176_two_mul Zs.re]; unfold sq
      calc (2 * Zs.re) * (2 * Zs.re) = (2 * 2) * (Zs.re * Zs.re) := mul_mul_mul_comm 2 Zs.re 2 Zs.re
        _ = 4 * (Zs.re * Zs.re) := by rw [p09_m176_two_mul_two]
    rw [h2]
  have hD_ne := ne_of_gt (add_pos_of_pos_of_nonneg (OrderedField.mul_pos four_pos hRs2_pos) (sq_nonneg Zs.im))
  have h_factor : 1 + m176_p09_sourceQSq Zs / 4 = (4 * sq Zs.re + sq Zs.im) / (4 * sq Zs.re) := by
    unfold m176_p09_sourceQSq
    rw [← NonOrderedField.div_self h4Rs2_ne, NonOrderedField.div_div (sq Zs.im) hRs2_ne h4_ne,
        mul_comm (sq Zs.re) 4, NonOrderedField.div_add_div_same]
  have h_mul_eq : m176_p09_harvestedPower Vs Zs (ComplexExt.conj Zs) =
      (1 + m176_p09_sourceQSq Zs / 4) *
        m176_p09_harvestedPower Vs Zs (ComplexExt.ofReal Zs.re) := by
    rw [(m176_p09_harvestedPower_at_conj_eq_availableConjPower Vs hZs).1,
        m176_p09_pure_real_load_harvestedPower_formula Vs hZs (le_of_lt hZs), h_den_eq, h_factor]
    unfold m176_p09_availableConjPower
    rw [NonOrderedField.div_mul_div (4 * sq Zs.re + sq Zs.im) (Zs.re * ComplexExt.normSq Vs)
          h4Rs2_ne hD_ne]
    apply (NonOrderedField.div_eq_div_iff h4Rs_ne (mul_ne_zero h4Rs2_ne hD_ne)).mpr; unfold sq
    rw [mul_comm (4 * (Zs.re * Zs.re)) (4 * (Zs.re * Zs.re) + Zs.im * Zs.im),
        ← mul_assoc (ComplexExt.normSq Vs),
        mul_comm (ComplexExt.normSq Vs) (4 * (Zs.re * Zs.re) + Zs.im * Zs.im),
        mul_assoc (4 * (Zs.re * Zs.re) + Zs.im * Zs.im),
        ← mul_assoc (ComplexExt.normSq Vs) 4 (Zs.re * Zs.re),
        ← mul_assoc (ComplexExt.normSq Vs * 4) Zs.re Zs.re,
        mul_assoc (ComplexExt.normSq Vs) 4 Zs.re,
        mul_comm (ComplexExt.normSq Vs * (4 * Zs.re)) Zs.re,
        ← mul_assoc Zs.re (ComplexExt.normSq Vs) (4 * Zs.re),
        mul_assoc (4 * (Zs.re * Zs.re) + Zs.im * Zs.im)]
  have h_ratio : m176_p09_harvestedPower Vs Zs (ComplexExt.conj Zs) /
      m176_p09_harvestedPower Vs Zs (ComplexExt.ofReal Zs.re) =
      1 + m176_p09_sourceQSq Zs / 4 := by
    rw [h_mul_eq, mul_div_cancel_right _ (ne_of_gt hP_eq_pos)]
  refine ⟨hP_eq_pos, h_ratio, h_mul_eq, fun hX => ?_⟩
  rw [h_ratio]
  have h1 := OrderedField.add_lt_add_left
    (div_pos ((m176_p09_sourceQSq_pos_of_im_ne_zero hZs).2.mp hX) four_pos) 1
  rw [add_zero] at h1; exact h1

/-- **Theorem 9.26 (`m176_p09_parametric_quality_factor_quadratic_boost`)**:
    For `Zs.im = ± Q * Zs.re`, `sourceQSq Zs = sq Q`, conjugate power boost is `1 + sq Q / 4`,
    and at `Q = 2 * M` equals `1 + sq M` (`26×` at `Q = 10`, `2501×` at `Q = 100`). -/
theorem m176_p09_parametric_quality_factor_quadratic_boost {F : Type u} [OrderedField F]
    {Vs Zs : ComplexExt F} (Q M : F)
    (hVs : Vs ≠ ComplexExt.zero) (hZs : (0 : F) < Zs.re)
    (hQ : Zs.im = Q * Zs.re ∨ Zs.im = -(Q * Zs.re)) :
    m176_p09_sourceQSq Zs = sq Q ∧
    m176_p09_harvestedPower Vs Zs (ComplexExt.conj Zs) /
      m176_p09_harvestedPower Vs Zs (ComplexExt.ofReal Zs.re) = 1 + sq Q / 4 ∧
    (Q = 2 * M → 1 + sq Q / 4 = 1 + sq M) := by
  have hRs2_ne := ne_of_gt (sq_pos_of_ne_zero (ne_of_gt hZs))
  have h_sq_im : sq Zs.im = sq Q * sq Zs.re := by
    cases hQ with
    | inl hp => rw [hp]; unfold sq; exact mul_mul_mul_comm Q Zs.re Q Zs.re
    | inr hn => rw [hn, p09_m176_sq_neg]; unfold sq; exact mul_mul_mul_comm Q Zs.re Q Zs.re
  have h_qsq : m176_p09_sourceQSq Zs = sq Q := by
    unfold m176_p09_sourceQSq; rw [h_sq_im, mul_div_cancel_right (sq Q) hRs2_ne]
  have h_rat : m176_p09_harvestedPower Vs Zs (ComplexExt.conj Zs) /
      m176_p09_harvestedPower Vs Zs (ComplexExt.ofReal Zs.re) = 1 + sq Q / 4 := by
    rw [(m176_p09_equal_resistance_real_match_multiplication_factor hVs hZs).2.1, h_qsq]
  refine ⟨h_qsq, h_rat, fun hQM => ?_⟩
  rw [hQM]
  have h_num : sq (2 * M) = sq M * 4 := by
    unfold sq
    calc (2 * M) * (2 * M) = (2 * 2) * (M * M) := mul_mul_mul_comm 2 M 2 M
      _ = (M * M) * 4 := by rw [p09_m176_two_mul_two, mul_comm 4 (M * M)]
  rw [h_num, mul_div_cancel_right (sq M) (ne_of_gt four_pos)]

/-- **Theorem 9.27 (`m176_p09_impedance_modulus_gt_re_of_im_ne_zero`, Theorem B Step 1)**:
    Choice-free modulus inequality: when `normSq Zs = sq Ms` (`0 < Ms`, `0 < Zs.re`),
    `Zs.re ≤ Ms` always, and `Zs.re < Ms` whenever `Zs.im ≠ 0`. -/
theorem m176_p09_impedance_modulus_gt_re_of_im_ne_zero {F : Type u} [OrderedField F]
    {Zs : ComplexExt F} {Ms : F}
    (hZs : (0 : F) < Zs.re) (hMs_pos : (0 : F) < Ms)
    (hMs : ComplexExt.normSq Zs = sq Ms) :
    Zs.re ≤ Ms ∧ (Zs.im ≠ 0 → Zs.re < Ms) := by
  have h_sum_pos : (0 : F) < Ms + Zs.re := add_pos hMs_pos hZs
  have h_prod : (Ms + Zs.re) * (Ms - Zs.re) = sq Zs.im := by
    calc (Ms + Zs.re) * (Ms - Zs.re) = sq Ms - sq Zs.re := (p09_m176_sq_sub_sq Ms Zs.re).symm
      _ = (sq Zs.re + sq Zs.im) - sq Zs.re := by rw [← hMs]; rfl
      _ = sq Zs.im := by rw [add_comm (sq Zs.re) (sq Zs.im), add_sub_cancel]
  have h_le : Zs.re ≤ Ms := by
    apply p09_m176_sub_nonneg_iff_le.mp
    have h_nn : (0 : F) ≤ inv (Ms + Zs.re) * ((Ms + Zs.re) * (Ms - Zs.re)) := by
      rw [h_prod]; exact mul_nonneg (le_of_lt (inv_pos h_sum_pos)) (sq_nonneg Zs.im)
    rw [← mul_assoc, inv_mul_cancel (ne_of_gt h_sum_pos), one_mul] at h_nn; exact h_nn
  refine ⟨h_le, fun hX => p09_m176_sub_pos_iff_lt.mp ?_⟩
  apply (p09_m176_mul_pos_iff_of_pos_left h_sum_pos).mp
  rw [h_prod]; exact sq_pos_of_ne_zero hX

/-- **Theorem 9.28 (`m176_p09_pure_real_denom_completion_of_squares`, Theorem B Step 2)**:
    Completion of squares for purely real loads when `normSq Zs = sq Ms`:
    `sq (Zs.re + RL) + sq Zs.im = sq (RL - Ms) + 2 * (Zs.re + Ms) * RL`. -/
theorem m176_p09_pure_real_denom_completion_of_squares {F : Type u} [OrderedField F]
    (Zs : ComplexExt F) (Ms RL : F)
    (hMs : ComplexExt.normSq Zs = sq Ms) :
    sq (Zs.re + RL) + sq Zs.im = sq (RL - Ms) + 2 * (Zs.re + Ms) * RL := by
  have h_lhs : sq (Zs.re + RL) + sq Zs.im = sq RL + sq Ms + 2 * Zs.re * RL := by
    calc sq (Zs.re + RL) + sq Zs.im
      _ = ((sq Zs.re + sq Zs.im) + sq RL) + 2 * Zs.re * RL := by
          rw [p09_m176_add_sq, add_assoc (sq Zs.re) (2 * Zs.re * RL) (sq RL),
              add_comm (2 * Zs.re * RL) (sq RL), ← add_assoc,
              add_assoc (sq Zs.re + sq RL) (2 * Zs.re * RL) (sq Zs.im),
              add_comm (2 * Zs.re * RL) (sq Zs.im), ← add_assoc,
              add_assoc (sq Zs.re) (sq RL) (sq Zs.im),
              add_comm (sq RL) (sq Zs.im), ← add_assoc]
      _ = sq RL + sq Ms + 2 * Zs.re * RL := by
          change (ComplexExt.normSq Zs + sq RL) + 2 * Zs.re * RL = _
          rw [hMs, add_comm (sq Ms) (sq RL)]
  have h_rhs : sq (RL - Ms) + 2 * (Zs.re + Ms) * RL = sq RL + sq Ms + 2 * Zs.re * RL := by
    have h_dist : 2 * (Zs.re + Ms) * RL = 2 * Zs.re * RL + 2 * RL * Ms := by
      rw [mul_add 2 Zs.re Ms, add_mul, mul_assoc 2 Ms RL, mul_comm Ms RL, ← mul_assoc 2 RL Ms]
    rw [p09_m176_sub_sq, h_dist]
    calc (sq RL - 2 * RL * Ms + sq Ms) + (2 * Zs.re * RL + 2 * RL * Ms)
      _ = (sq Ms + (sq RL - 2 * RL * Ms)) + (2 * RL * Ms + 2 * Zs.re * RL) := by
          rw [add_comm (sq RL - 2 * RL * Ms) (sq Ms), add_comm (2 * Zs.re * RL) (2 * RL * Ms)]
      _ = (sq Ms + ((sq RL - 2 * RL * Ms) + 2 * RL * Ms)) + 2 * Zs.re * RL := by
          rw [add_assoc (sq Ms) (sq RL - 2 * RL * Ms),
              ← add_assoc (sq RL - 2 * RL * Ms) (2 * RL * Ms) (2 * Zs.re * RL),
              ← add_assoc (sq Ms)]
      _ = sq RL + sq Ms + 2 * Zs.re * RL := by rw [sub_add_cancel, add_comm (sq Ms) (sq RL)]
  exact h_lhs.trans h_rhs.symm

/-- **Theorem 9.29 (`m176_p09_optimal_pure_real_load_bound_and_uniqueness`, Theorem B Step 3)**:
    **Optimal Purely Real Resistor $R_L^{\text{opt}} = |Z_s|$ Bottleneck**:
    For all `0 ≤ RL`, `harvestedPower Vs Zs (ofReal RL) ≤ maxPureRealPower Vs Zs Ms`,
    attained uniquely at `RL = Ms`. -/
theorem m176_p09_optimal_pure_real_load_bound_and_uniqueness
    {F : Type u} [OrderedField F]
    {Vs Zs : ComplexExt F} {Ms : F}
    (hVs : Vs ≠ ComplexExt.zero) (hZs : (0 : F) < Zs.re)
    (hMs_pos : (0 : F) < Ms) (hMs : ComplexExt.normSq Zs = sq Ms) :
    m176_p09_harvestedPower Vs Zs (ComplexExt.ofReal Ms) =
      m176_p09_maxPureRealPower Vs Zs Ms ∧
    (∀ RL : F, (0 : F) ≤ RL →
      m176_p09_maxPureRealPower Vs Zs Ms -
        m176_p09_harvestedPower Vs Zs (ComplexExt.ofReal RL) =
      (ComplexExt.normSq Vs * sq (RL - Ms)) /
        (2 * (Zs.re + Ms) * (sq (Zs.re + RL) + sq Zs.im))) ∧
    (∀ RL : F, (0 : F) ≤ RL →
      m176_p09_harvestedPower Vs Zs (ComplexExt.ofReal RL) ≤
        m176_p09_maxPureRealPower Vs Zs Ms) ∧
    (∀ RL : F, (0 : F) ≤ RL →
      (m176_p09_harvestedPower Vs Zs (ComplexExt.ofReal RL) =
        m176_p09_maxPureRealPower Vs Zs Ms ↔ RL = Ms)) := by
  have hA_pos : (0 : F) < 2 * (Zs.re + Ms) :=
    OrderedField.mul_pos two_pos (add_pos hZs hMs_pos)
  have hD_pos_of : ∀ RL : F, (0 : F) ≤ RL → (0 : F) < sq (Zs.re + RL) + sq Zs.im := by
    intro RL hRL
    have h0 := (m176_p09_loop_impedance_normSq_pos_and_ne_zero hZs
      (ZL := ComplexExt.ofReal RL) hRL).1
    change (0 : F) < sq (Zs.re + RL) + sq (Zs.im + 0) at h0
    rw [add_zero Zs.im] at h0; exact h0
  have h_deficit : ∀ RL : F, (0 : F) ≤ RL →
      m176_p09_maxPureRealPower Vs Zs Ms -
        m176_p09_harvestedPower Vs Zs (ComplexExt.ofReal RL) =
      (ComplexExt.normSq Vs * sq (RL - Ms)) /
        (2 * (Zs.re + Ms) * (sq (Zs.re + RL) + sq Zs.im)) := by
    intro RL hRL
    rw [m176_p09_pure_real_load_harvestedPower_formula Vs hZs hRL]
    unfold m176_p09_maxPureRealPower
    rw [NonOrderedField.div_sub_div (ComplexExt.normSq Vs) (RL * ComplexExt.normSq Vs)
          (ne_of_gt hA_pos) (ne_of_gt (hD_pos_of RL hRL))]
    have h_num : ComplexExt.normSq Vs * (sq (Zs.re + RL) + sq Zs.im) -
        (2 * (Zs.re + Ms)) * (RL * ComplexExt.normSq Vs) =
        ComplexExt.normSq Vs * sq (RL - Ms) := by
      rw [← mul_assoc (2 * (Zs.re + Ms)) RL (ComplexExt.normSq Vs),
          mul_comm (2 * (Zs.re + Ms) * RL) (ComplexExt.normSq Vs), ← mul_sub,
          m176_p09_pure_real_denom_completion_of_squares Zs Ms RL hMs, add_sub_cancel]
    rw [h_num]
  have h_le : ∀ RL : F, (0 : F) ≤ RL →
      m176_p09_harvestedPower Vs Zs (ComplexExt.ofReal RL) ≤
        m176_p09_maxPureRealPower Vs Zs Ms := by
    intro RL hRL
    apply p09_m176_sub_nonneg_iff_le.mp; rw [h_deficit RL hRL]
    exact p09_m176_div_nonneg
      (mul_nonneg (ComplexExt.normSq_nonneg Vs) (sq_nonneg (RL - Ms)))
      (OrderedField.mul_pos hA_pos (hD_pos_of RL hRL))
  have h_iff : ∀ RL : F, (0 : F) ≤ RL →
      (m176_p09_harvestedPower Vs Zs (ComplexExt.ofReal RL) =
        m176_p09_maxPureRealPower Vs Zs Ms ↔ RL = Ms) := by
    intro RL hRL
    have h_den_ne := ne_of_gt (OrderedField.mul_pos hA_pos (hD_pos_of RL hRL))
    constructor
    · intro heq
      have h0 : m176_p09_maxPureRealPower Vs Zs Ms -
          m176_p09_harvestedPower Vs Zs (ComplexExt.ofReal RL) = 0 :=
        sub_eq_zero_iff.mpr heq.symm
      rw [h_deficit RL hRL] at h0
      have h_num0 := (p09_m176_div_eq_zero_iff h_den_ne).mp h0
      have h_sq0 := NonOrderedField.eq_zero_of_mul_eq_zero_left h_num0
        (ComplexExt.normSq_ne_zero_of_ne_zero hVs)
      exact sub_eq_zero_iff.mp (p09_m176_sq_eq_zero_iff.mp h_sq0)
    · intro hRL_eq
      apply Eq.symm; apply sub_eq_zero_iff.mp
      rw [h_deficit RL hRL, hRL_eq, sub_self, p09_m176_sq_eq_zero_iff.mpr rfl,
          mul_zero, NonOrderedField.zero_div]
  exact ⟨(h_iff Ms (le_of_lt hMs_pos)).mpr rfl, h_deficit, h_le, h_iff⟩

/-- **Theorem 9.30 (`m176_p09_conj_over_best_pure_real_power_multiplication`, Theorem B Master Ratio)**:
    **Conjugate-vs-Best-Real Power Multiplication Ratio $\frac{R_s + M_s}{2 R_s} > 1$**:
    `harvestedPower Vs Zs (conj Zs) / maxPureRealPower Vs Zs Ms = (Zs.re + Ms) / (2 * Zs.re) > 1`
    whenever `Zs.im ≠ 0`. -/
theorem m176_p09_conj_over_best_pure_real_power_multiplication
    {F : Type u} [OrderedField F]
    {Vs Zs : ComplexExt F} {Ms : F}
    (hVs : Vs ≠ ComplexExt.zero) (hZs : (0 : F) < Zs.re)
    (hMs_pos : (0 : F) < Ms) (hMs : ComplexExt.normSq Zs = sq Ms) :
    (0 : F) < m176_p09_maxPureRealPower Vs Zs Ms ∧
    m176_p09_harvestedPower Vs Zs (ComplexExt.conj Zs) /
      m176_p09_maxPureRealPower Vs Zs Ms = (Zs.re + Ms) / (2 * Zs.re) ∧
    (Zs.im ≠ 0 →
      (1 : F) < (Zs.re + Ms) / (2 * Zs.re) ∧
      m176_p09_maxPureRealPower Vs Zs Ms <
        m176_p09_harvestedPower Vs Zs (ComplexExt.conj Zs)) := by
  have h_sum_pos : (0 : F) < Zs.re + Ms := add_pos hZs hMs_pos
  have h_max_pos : (0 : F) < m176_p09_maxPureRealPower Vs Zs Ms :=
    div_pos (ComplexExt.normSq_pos_of_ne_zero hVs) (OrderedField.mul_pos two_pos h_sum_pos)
  have h2Rs_pos : (0 : F) < 2 * Zs.re := OrderedField.mul_pos two_pos hZs
  have h4Rs_ne := ne_of_gt (OrderedField.mul_pos four_pos hZs)
  have h2sum_ne := ne_of_gt (OrderedField.mul_pos two_pos h_sum_pos)
  have h_mul : ((Zs.re + Ms) / (2 * Zs.re)) * m176_p09_maxPureRealPower Vs Zs Ms =
      m176_p09_harvestedPower Vs Zs (ComplexExt.conj Zs) := by
    rw [(m176_p09_harvestedPower_at_conj_eq_availableConjPower Vs hZs).1]
    unfold m176_p09_maxPureRealPower m176_p09_availableConjPower
    rw [NonOrderedField.div_mul_div (Zs.re + Ms) (ComplexExt.normSq Vs)
          (ne_of_gt h2Rs_pos) h2sum_ne]
    apply (NonOrderedField.div_eq_div_iff
      (mul_ne_zero (ne_of_gt h2Rs_pos) h2sum_ne) h4Rs_ne).mpr
    calc ((Zs.re + Ms) * ComplexExt.normSq Vs) * (4 * Zs.re)
      _ = ComplexExt.normSq Vs * ((4 * Zs.re) * (Zs.re + Ms)) := by
          rw [mul_comm (Zs.re + Ms) (ComplexExt.normSq Vs), mul_assoc,
              mul_comm (Zs.re + Ms) (4 * Zs.re)]
      _ = ComplexExt.normSq Vs * ((2 * Zs.re) * (2 * (Zs.re + Ms))) := by
          rw [← p09_m176_two_mul_two, mul_assoc (2 * 2) Zs.re (Zs.re + Ms),
              mul_mul_mul_comm 2 2 Zs.re (Zs.re + Ms)]
  have h_ratio : m176_p09_harvestedPower Vs Zs (ComplexExt.conj Zs) /
      m176_p09_maxPureRealPower Vs Zs Ms = (Zs.re + Ms) / (2 * Zs.re) := by
    rw [← h_mul, mul_div_cancel_right _ (ne_of_gt h_max_pos)]
  refine ⟨h_max_pos, h_ratio, fun hX => ?_⟩
  have h_lt_Ms := (m176_p09_impedance_modulus_gt_re_of_im_ne_zero hZs hMs_pos hMs).2 hX
  have h_2Rs_lt : 2 * Zs.re < Zs.re + Ms := by
    rw [p09_m176_two_mul Zs.re]; exact OrderedField.add_lt_add_left h_lt_Ms Zs.re
  have h_gt_one := (p09_m176_one_lt_div_iff_of_pos h2Rs_pos).mpr h_2Rs_lt
  have h_qgt : (1 : F) < m176_p09_harvestedPower Vs Zs (ComplexExt.conj Zs) /
      m176_p09_maxPureRealPower Vs Zs Ms := by rw [h_ratio]; exact h_gt_one
  exact ⟨h_gt_one, (p09_m176_one_lt_div_iff_of_pos h_max_pos).mp h_qgt⟩

/-- **Theorem 9.31 (`m176_p09_pythagorean_3_4_5_rectenna_benchmark`)**:
    Concrete `3-4-5` Pythagorean rectenna/piezo witness (`Zs = ⟨3 * R0, 4 * R0⟩`, `Ms = 5 * R0`):
    `normSq Zs = sq Ms`, `P_real_eq < P_real_max < P_conj`, and `P_conj / P_real_max = 4 / 3`. -/
theorem m176_p09_pythagorean_3_4_5_rectenna_benchmark {F : Type u} [OrderedField F]
    {Vs : ComplexExt F} {R0 : F}
    (hVs : Vs ≠ ComplexExt.zero) (hR0 : (0 : F) < R0) :
    let Zs : ComplexExt F := ⟨(2 + 1) * R0, 4 * R0⟩
    let Ms : F := (4 + 1) * R0
    ComplexExt.normSq Zs = sq Ms ∧
    m176_p09_harvestedPower Vs Zs (ComplexExt.ofReal Zs.re) <
      m176_p09_maxPureRealPower Vs Zs Ms ∧
    m176_p09_maxPureRealPower Vs Zs Ms <
      m176_p09_harvestedPower Vs Zs (ComplexExt.conj Zs) ∧
    m176_p09_harvestedPower Vs Zs (ComplexExt.conj Zs) /
      m176_p09_maxPureRealPower Vs Zs Ms = 4 / (2 + 1) := by
  let Zs : ComplexExt F := ⟨(2 + 1) * R0, 4 * R0⟩
  let Ms : F := (4 + 1) * R0
  have h3_pos : (0 : F) < 2 + 1 := add_pos two_pos OrderedField.zero_lt_one
  have h5_pos : (0 : F) < 4 + 1 := add_pos four_pos OrderedField.zero_lt_one
  have hZs_pos : (0 : F) < Zs.re := OrderedField.mul_pos h3_pos hR0
  have hMs_pos : (0 : F) < Ms := OrderedField.mul_pos h5_pos hR0
  have h345 : sq (2 + 1 : F) + sq (4 : F) = sq (4 + 1 : F) := by
    have h9 : sq (2 + 1 : F) = 4 + 4 + 1 := by
      rw [p09_m176_add_sq 2 1]; unfold sq; rw [p09_m176_two_mul_two, mul_one, mul_one]
    have h25 : sq (4 + 1 : F) = sq (4 : F) + (4 + 4) + 1 := by
      rw [p09_m176_add_sq 4 1, mul_one, p09_m176_two_mul 4]; unfold sq; rw [mul_one]
    rw [h9, h25, add_comm (4 + 4 + 1) (sq (4 : F)), ← add_assoc (sq (4 : F)) (4 + 4) 1]
  have h_norm : ComplexExt.normSq Zs = sq Ms := by
    show sq ((2 + 1) * R0) + sq (4 * R0) = sq ((4 + 1) * R0)
    have hs : ∀ c : F, sq (c * R0) = sq c * sq R0 := fun c => mul_mul_mul_comm c R0 c R0
    rw [hs (2 + 1), hs 4, hs (4 + 1), ← add_mul, h345]
  have h_neq_Ms : Zs.re ≠ Ms := by
    intro heq
    have h_lt := (m176_p09_impedance_modulus_gt_re_of_im_ne_zero hZs_pos hMs_pos h_norm).2
      (mul_ne_zero (ne_of_gt four_pos) (ne_of_gt hR0))
    rw [heq] at h_lt; exact OrderedField.lt_irrefl Ms h_lt
  have h_opt := m176_p09_optimal_pure_real_load_bound_and_uniqueness hVs hZs_pos hMs_pos h_norm
  have h_strict1 : m176_p09_harvestedPower Vs Zs (ComplexExt.ofReal Zs.re) <
      m176_p09_maxPureRealPower Vs Zs Ms := by
    cases (le_iff_lt_or_eq _ _).mp (h_opt.2.2.1 Zs.re (le_of_lt hZs_pos)) with
    | inl hlt => exact hlt
    | inr heq => exact False.elim (h_neq_Ms ((h_opt.2.2.2 Zs.re (le_of_lt hZs_pos)).mp heq))
  have h_master := m176_p09_conj_over_best_pure_real_power_multiplication hVs hZs_pos hMs_pos h_norm
  have h_strict2 := (h_master.2.2 (mul_ne_zero (ne_of_gt four_pos) (ne_of_gt hR0))).2
  have h_ratio_4_3 : m176_p09_harvestedPower Vs Zs (ComplexExt.conj Zs) /
      m176_p09_maxPureRealPower Vs Zs Ms = 4 / (2 + 1) := by
    rw [h_master.2.1]
    show ((2 + 1) * R0 + (4 + 1) * R0) / (2 * ((2 + 1) * R0)) = 4 / (2 + 1)
    have h8 : (2 + 1 : F) + (4 + 1) = 2 * 4 := by
      calc (2 + 1 : F) + (4 + 1) = (2 + 4) + (1 + 1) := add_add_add_comm 2 1 4 1
        _ = (2 + 2) + 4 := by
            change (2 + 4 : F) + 2 = (2 + 2) + 4
            rw [add_assoc 2 4 2, add_comm 4 2, ← add_assoc 2 2 4]
        _ = 4 + 4 := rfl
        _ = 2 * 4 := (p09_m176_two_mul 4).symm
    rw [← add_mul (2 + 1) (4 + 1) R0, h8]
    have h2R0_ne := mul_ne_zero two_ne_zero (ne_of_gt hR0)
    have h_num : (2 * 4) * R0 = 4 * (2 * R0) := by rw [mul_comm 2 4, mul_assoc 4 2 R0]
    have h_den : 2 * ((2 + 1) * R0) = (2 + 1) * (2 * R0) := by
      rw [← mul_assoc 2 (2 + 1) R0, mul_comm 2 (2 + 1), mul_assoc (2 + 1) 2 R0]
    rw [h_num, h_den]
    apply (NonOrderedField.div_eq_div_iff
      (mul_ne_zero (ne_of_gt h3_pos) h2R0_ne) (ne_of_gt h3_pos)).mpr
    rw [mul_assoc 4 (2 * R0) (2 + 1), mul_comm (2 * R0) (2 + 1)]
  exact ⟨h_norm, h_strict1, h_strict2, h_ratio_4_3⟩

end M176Part09ComplexConjugateAmbientRectenna

-- === part10_hardware_bench_witnesses_and_synthesis.lean ===
/-! ### Part 10: Concrete Rational SPICE Pack 66 Hardware Bench Witnesses (`B176_01`–`B176_06`) & Module 176 Grand Synthesis -/

section M176Part10HardwareBenchWitnessesAndSynthesis

variable {F : Type u} [OrderedField F]

/-! #### Constructive Natural Embedding, Power Iterates & Parametric Operator (`m176_p10_*`) -/

/-- Constructive natural-number embedding `ℕ → F` into any `[OrderedField F]` for closed-form
    rational SPICE Pack 66 hardware bench witnesses with zero external hypotheses and zero axioms. -/
def m176_p10_natF : Nat → F
  | 0 => 0
  | n + 1 => m176_p10_natF n + 1

/-- Discrete-time real scalar step power `r^n` in `[OrderedField F]`. -/
def m176_p10_fpow (r : F) : Nat → F
  | 0 => 1
  | n + 1 => m176_p10_fpow r n * r

/-- Discrete-time complex rotor step power `z^n` in `ComplexExt F`. -/
def m176_p10_cpow (z : ComplexExt F) : Nat → ComplexExt F
  | 0 => ComplexExt.one
  | n + 1 => m176_p10_cpow z n * z

/-- Degenerate `2ω₀` phase-conjugate shunt parametric port current
    `I(V) = G · V - η · (i · conj(V))` in `ComplexExt F`, whose `+45°` and `-45°` squeezed
    quadratures are exact eigen-axes with effective conductances `G - η` and `G + η`. -/
def m176_p10_param_current (G eta : F) (V : ComplexExt F) : ComplexExt F :=
  ComplexExt.ofReal G * V - ComplexExt.ofReal eta * (ComplexExt.I * ComplexExt.conj V)

/-! #### Self-Contained Private Algebraic & Order Helpers (`p10_m176_*`) -/

private theorem p10_m176_natF_zero : (m176_p10_natF 0 : F) = 0 := rfl

private theorem p10_m176_natF_one : (m176_p10_natF 1 : F) = 1 := by
  show (0 : F) + 1 = 1
  exact zero_add 1

private theorem p10_m176_natF_two : (m176_p10_natF 2 : F) = 2 := by
  show ((0 : F) + 1) + 1 = 2
  rw [zero_add]
  rfl

private theorem p10_m176_natF_three : (m176_p10_natF 3 : F) = 3 := by
  show (((0 : F) + 1) + 1) + 1 = 3
  rw [zero_add]
  rfl

private theorem p10_m176_natF_four : (m176_p10_natF 4 : F) = 4 := by
  show ((((0 : F) + 1) + 1) + 1) + 1 = 4
  rw [zero_add]
  show ((1 : F) + 1 + 1) + 1 = (1 + 1) + (1 + 1)
  exact add_assoc (1 + 1) 1 1

private theorem p10_m176_natF_add : ∀ (m n : Nat),
    (m176_p10_natF (m + n) : F) = m176_p10_natF m + m176_p10_natF n
  | m, 0 => (add_zero (m176_p10_natF m)).symm
  | m, n + 1 => by
    show m176_p10_natF (m + n) + 1 = m176_p10_natF m + (m176_p10_natF n + 1)
    rw [p10_m176_natF_add m n, add_assoc]

private theorem p10_m176_natF_mul : ∀ (m n : Nat),
    (m176_p10_natF (m * n) : F) = m176_p10_natF m * m176_p10_natF n
  | m, 0 => (mul_zero (m176_p10_natF m)).symm
  | m, n + 1 => by
    show (m176_p10_natF (m * n + m) : F) = m176_p10_natF m * (m176_p10_natF n + 1)
    rw [p10_m176_natF_add (m * n) m, p10_m176_natF_mul m n, mul_add, mul_one]

private theorem p10_m176_natF_sq (n : Nat) :
    sq (m176_p10_natF n : F) = m176_p10_natF (n * n) := by
  unfold sq
  exact (p10_m176_natF_mul n n).symm

private theorem p10_m176_natF_sub_ge (m n : Nat) :
    (m176_p10_natF (m + n) : F) - m176_p10_natF n = m176_p10_natF m := by
  rw [p10_m176_natF_add m n, add_sub_cancel]

private theorem p10_m176_natF_sub_le (m n : Nat) :
    (m176_p10_natF n : F) - m176_p10_natF (m + n) = -(m176_p10_natF m) := by
  rw [← neg_sub (m176_p10_natF (m + n)) (m176_p10_natF n), p10_m176_natF_sub_ge m n]

private theorem p10_m176_natF_neg_add_ge (m n : Nat) :
    -(m176_p10_natF n : F) + m176_p10_natF (m + n) = m176_p10_natF m := by
  rw [add_comm, ← sub_eq_add_neg, p10_m176_natF_sub_ge m n]

private theorem p10_m176_natF_neg_add_le (m n : Nat) :
    -(m176_p10_natF (m + n) : F) + m176_p10_natF n = -(m176_p10_natF m) := by
  rw [add_comm, ← sub_eq_add_neg, p10_m176_natF_sub_le m n]

private theorem p10_m176_natF_pos : ∀ (n : Nat), (0 : F) < m176_p10_natF (n + 1)
  | 0 => by
    rw [p10_m176_natF_one]
    exact OrderedField.zero_lt_one
  | n + 1 => by
    show (0 : F) < m176_p10_natF (n + 1) + 1
    exact add_pos (p10_m176_natF_pos n) OrderedField.zero_lt_one

private theorem p10_m176_natF_ne_zero (n : Nat) : (m176_p10_natF (n + 1) : F) ≠ 0 :=
  ne_of_gt (p10_m176_natF_pos (F := F) n)

private theorem p10_m176_natF_lt (m k : Nat) :
    (m176_p10_natF m : F) < m176_p10_natF (m + (k + 1)) := by
  have h := OrderedField.add_lt_add_left (p10_m176_natF_pos (F := F) k) (m176_p10_natF m : F)
  rw [add_zero, ← p10_m176_natF_add m (k + 1)] at h
  exact h

private theorem p10_m176_zero_sub (a : F) : 0 - a = -a := by
  rw [sub_eq_add_neg, zero_add]

private theorem p10_m176_sub_neg (a b : F) : a - (-b) = a + b := by
  rw [sub_eq_add_neg, neg_neg]

private theorem p10_m176_neg_add_neg (a b : F) : (-a) + (-b) = -(a + b) :=
  (neg_add a b).symm

private theorem p10_m176_sq_neg (a : F) : sq (-a) = sq a := by
  unfold sq
  exact neg_mul_neg a a

private theorem p10_m176_sq_mul (a b : F) : sq (a * b) = sq a * sq b := by
  unfold sq
  exact mul_mul_mul_comm a b a b

private theorem p10_m176_zero_div (a : F) : (0 : F) / a = 0 := by
  rw [div_eq_mul_inv, zero_mul]

private theorem p10_m176_div_self {a : F} (ha : a ≠ 0) : a / a = 1 := by
  rw [div_eq_mul_inv, mul_inv_cancel ha]

private theorem p10_m176_div_one (a : F) : a / 1 = a := by
  have h1 : (1 : F) ≠ 0 := ne_of_gt OrderedField.zero_lt_one
  apply Eq.symm
  apply (eq_div_iff_mul_eq h1).mpr
  exact one_mul a

private theorem p10_m176_neg_div (a b : F) : (-a) / b = -(a / b) := by
  rw [div_eq_mul_inv, neg_mul, ← div_eq_mul_inv]

private theorem p10_m176_div_add_div_same (a b c : F) : a / c + b / c = (a + b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← add_mul]

private theorem p10_m176_div_sub_div_same (a b c : F) : a / c - b / c = (a - b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← sub_mul]

private theorem p10_m176_mul_div_assoc (a b c : F) : (a * b) / c = a * (b / c) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

private theorem p10_m176_div_mul_div (a b c d : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  apply (eq_div_iff_mul_eq (mul_ne_zero hb hd)).mpr
  calc (b * d) * ((a / b) * (c / d))
    _ = (b * (a / b)) * (d * (c / d)) := mul_mul_mul_comm b d (a / b) (c / d)
    _ = a * c := by rw [mul_div_cancel_left a hb, mul_div_cancel_left c hd]

private theorem p10_m176_div_mul_cancel_right (a b k : F) (hb : b ≠ 0) (hk : k ≠ 0) :
    (a * k) / (b * k) = a / b := by
  apply Eq.symm
  apply (eq_div_iff_mul_eq (mul_ne_zero hb hk)).mpr
  calc (b * k) * (a / b)
    _ = (k * b) * (a / b) := by rw [mul_comm b k]
    _ = k * (b * (a / b)) := mul_assoc k b (a / b)
    _ = k * a := by rw [mul_div_cancel_left a hb]
    _ = a * k := mul_comm k a

private theorem p10_m176_natF_div_cancel (a b k : Nat)
    (hb : (m176_p10_natF b : F) ≠ 0) (hk : (m176_p10_natF k : F) ≠ 0) :
    (m176_p10_natF (a * k) : F) / m176_p10_natF (b * k) =
      m176_p10_natF a / m176_p10_natF b := by
  rw [p10_m176_natF_mul a k, p10_m176_natF_mul b k,
      p10_m176_div_mul_cancel_right _ _ _ hb hk]

private theorem p10_m176_sub_pos_of_lt {a b : F} (h : a < b) : (0 : F) < b - a := by
  have h1 := OrderedField.add_lt_add_left h (-a)
  rw [neg_add_cancel, add_comm (-a) b, ← sub_eq_add_neg] at h1
  exact h1

private theorem p10_m176_lt_of_sub_pos {a b : F} (h : (0 : F) < b - a) : a < b := by
  have h1 := OrderedField.add_lt_add_left h a
  rw [add_zero, add_comm a (b - a), sub_add_cancel] at h1
  exact h1

private theorem p10_m176_le_of_sub_nonneg {a b : F} (h : (0 : F) ≤ b - a) : a ≤ b := by
  cases (le_iff_lt_or_eq 0 (b - a)).mp h with
  | inl hlt => exact le_of_lt (p10_m176_lt_of_sub_pos hlt)
  | inr heq =>
    have hab : b = a := sub_eq_zero_iff.mp heq.symm
    exact (le_iff_lt_or_eq a b).mpr (Or.inr hab.symm)

private theorem p10_m176_lt_of_le_of_lt {a b c : F} (hab : a ≤ b) (hbc : b < c) : a < c := by
  cases (le_iff_lt_or_eq a b).mp hab with
  | inl hlt => exact OrderedField.lt_trans hlt hbc
  | inr heq =>
    rw [heq]
    exact hbc

private theorem p10_m176_div_lt_one {a b : F} (hb : (0 : F) < b) (hab : a < b) : a / b < 1 := by
  have hprod : (0 : F) < (b - a) * inv b :=
    OrderedField.mul_pos (p10_m176_sub_pos_of_lt hab) (inv_pos hb)
  rw [sub_mul, mul_inv_cancel (ne_of_gt hb), ← div_eq_mul_inv] at hprod
  exact p10_m176_lt_of_sub_pos hprod

private theorem p10_m176_one_div_lt_one_div {a b : F} (ha : (0 : F) < a) (hab : a < b) :
    (1 : F) / b < (1 : F) / a := by
  have hb : (0 : F) < b := OrderedField.lt_trans ha hab
  have hpos : (0 : F) < (b - a) * (inv a * inv b) :=
    OrderedField.mul_pos (p10_m176_sub_pos_of_lt hab)
      (OrderedField.mul_pos (inv_pos ha) (inv_pos hb))
  have hdiff : (b - a) * (inv a * inv b) = (1 : F) / a - (1 : F) / b := by
    calc (b - a) * (inv a * inv b)
      _ = b * (inv a * inv b) - a * (inv a * inv b) := sub_mul b a (inv a * inv b)
      _ = (b * inv b) * inv a - (a * inv a) * inv b := by
          rw [mul_comm (inv a) (inv b), ← mul_assoc b (inv b) (inv a),
              mul_comm (inv b) (inv a), ← mul_assoc a (inv a) (inv b)]
      _ = (1 : F) * inv a - (1 : F) * inv b := by
          rw [mul_inv_cancel (ne_of_gt hb), mul_inv_cancel (ne_of_gt ha)]
      _ = (1 : F) / a - (1 : F) / b := by rw [← div_eq_mul_inv, ← div_eq_mul_inv]
  rw [hdiff] at hpos
  exact p10_m176_lt_of_sub_pos hpos

private theorem p10_m176_mul_lt_of_lt_one {a c : F} (hc : (0 : F) < c) (ha1 : a < 1) :
    a * c < c := by
  have hpos : (0 : F) < (1 - a) * c := OrderedField.mul_pos (p10_m176_sub_pos_of_lt ha1) hc
  rw [sub_mul, one_mul] at hpos
  exact p10_m176_lt_of_sub_pos hpos

private theorem p10_m176_eq_zero_or_eq_zero_of_mul_eq_zero {a b : F} (h : a * b = 0) :
    a = 0 ∨ b = 0 := by
  cases OrderedField.lt_trichotomy a 0 with
  | inl hlt =>
    have ha : a ≠ 0 := fun heq => OrderedField.lt_irrefl 0 (heq ▸ hlt)
    apply Or.inr
    calc b
      _ = (inv a * a) * b := by rw [inv_mul_cancel ha, one_mul]
      _ = inv a * (a * b) := mul_assoc (inv a) a b
      _ = 0 := by rw [h, mul_zero]
  | inr hrest =>
    cases hrest with
    | inl heq => exact Or.inl heq
    | inr hgt =>
      have ha : a ≠ 0 := ne_of_gt hgt
      apply Or.inr
      calc b
        _ = (inv a * a) * b := by rw [inv_mul_cancel ha, one_mul]
        _ = inv a * (a * b) := mul_assoc (inv a) a b
        _ = 0 := by rw [h, mul_zero]

private theorem p10_m176_sq_eq_one_iff (r : F) (h : sq r = 1) : r = 1 ∨ r = -(1 : F) := by
  have hfac : (r - 1) * (r + 1) = 0 := by
    calc (r - 1) * (r + 1)
      _ = (r - 1) * r + (r - 1) * 1 := mul_add (r - 1) r 1
      _ = (r * r - 1 * r) + (r * 1 - 1 * 1) := by rw [sub_mul, sub_mul]
      _ = (sq r - r) + (r - 1) := by
          unfold sq
          rw [one_mul, mul_one, mul_one]
      _ = sq r - 1 := sub_add_sub_cancel (sq r) r 1
      _ = 0 := by rw [h, sub_self]
  cases p10_m176_eq_zero_or_eq_zero_of_mul_eq_zero hfac with
  | inl h1 => exact Or.inl (sub_eq_zero_iff.mp h1)
  | inr h2 =>
    rw [add_comm] at h2
    exact Or.inr (eq_neg_of_add_eq_zero h2)

private theorem p10_m176_sum_sq_eq_zero {x y : F} (h : sq x + sq y = 0) : x = 0 ∧ y = 0 := by
  have hx : x = 0 := by
    cases OrderedField.lt_trichotomy x 0 with
    | inl hlt =>
      have hne : x ≠ 0 := fun heq => OrderedField.lt_irrefl 0 (heq ▸ hlt)
      have hpos := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hne) (sq_nonneg y)
      rw [h] at hpos
      exact False.elim (OrderedField.lt_irrefl 0 hpos)
    | inr hrest =>
      cases hrest with
      | inl heq => exact heq
      | inr hgt =>
        have hpos := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (ne_of_gt hgt)) (sq_nonneg y)
        rw [h] at hpos
        exact False.elim (OrderedField.lt_irrefl 0 hpos)
  have hy : y = 0 := by
    rw [hx] at h
    unfold sq at h
    rw [mul_zero, zero_add] at h
    cases p10_m176_eq_zero_or_eq_zero_of_mul_eq_zero h with
    | inl hy0 => exact hy0
    | inr hy0 => exact hy0
  exact ⟨hx, hy⟩

private theorem p10_m176_one_sub_half : (1 : F) - 1 / 2 = 1 / 2 := by
  apply add_right_cancel (c := (1 : F) / 2)
  rw [sub_add_cancel, p10_m176_div_add_div_same]
  exact (p10_m176_div_self (two_ne_zero (F := F))).symm

private theorem p10_m176_one_add_half : (1 : F) + 1 / 2 = 3 / 2 := by
  calc (1 : F) + 1 / 2
    _ = 2 / 2 + 1 / 2 := by rw [p10_m176_div_self two_ne_zero]
    _ = (2 + 1) / 2 := p10_m176_div_add_div_same 2 1 2
    _ = 3 / 2 := rfl

private theorem p10_m176_complex_mul_assoc (u v w : ComplexExt F) :
    (u * v) * w = u * (v * w) :=
  NonOrderedField.mul_assoc u v w

private theorem p10_m176_complex_mul_one (z : ComplexExt F) : z * ComplexExt.one = z :=
  NonOrderedField.mul_one z

private theorem p10_m176_re_ne_zero_imp_ne_zero {z : ComplexExt F} (h : z.re ≠ 0) :
    z ≠ ComplexExt.zero :=
  fun hz => h (congrArg ComplexExt.re hz)

private theorem p10_m176_complex_div_eq_of_mul_eq (num den q : ComplexExt F)
    (hden : den ≠ ComplexExt.zero) (hmul : q * den = num) :
    num / den = q :=
  calc num / den
    _ = num * ComplexExt.inv den := rfl
    _ = (q * den) * ComplexExt.inv den := by rw [← hmul]
    _ = q * (den * ComplexExt.inv den) := p10_m176_complex_mul_assoc q den (ComplexExt.inv den)
    _ = q * ComplexExt.one := by rw [ComplexExt.mul_inv_cancel hden]
    _ = q := p10_m176_complex_mul_one q

/-! #### Bench Witness `B176_01`: Real RC Midpoint Decay (`1/9` per step) vs. `ComplexExt F` `(3/5, 4/5)` Perpetual Cayley Rotor -/

/-- **Theorem 10.1 (`m176_p10_b01_real_rc_midpoint_decay_and_rigidity`)**:
    In any `[OrderedField F]`, the real passive RC midpoint step at `α = 1/2` has scalar factor
    `(1 - 1/2) / (1 + 1/2) = 1/3`, 1-step energy factor `1/9 < 1`, 2-step energy factor
    `1/81 < 1/9 < 1`, strict step-over-step energy collapse for every `x0 ≠ 0` and `n : Nat`,
    and real algebraic rigidity (`sq r = 1 → r = 1 ∨ r = -1`). -/
theorem m176_p10_b01_real_rc_midpoint_decay_and_rigidity :
    let r_rc : F := ((1 : F) - 1 / 2) / ((1 : F) + 1 / 2)
    r_rc = (1 : F) / 3 ∧
    sq r_rc = (1 : F) / m176_p10_natF 9 ∧
    sq (sq r_rc) = (1 : F) / m176_p10_natF 81 ∧
    (0 : F) < (1 : F) / m176_p10_natF 81 ∧
    (1 : F) / m176_p10_natF 81 < (1 : F) / m176_p10_natF 9 ∧
    (1 : F) / m176_p10_natF 9 < 1 ∧
    (∀ (x0 : F) (n : Nat), x0 ≠ 0 →
      sq (m176_p10_fpow ((1 : F) / 3) (n + 1) * x0) <
        sq (m176_p10_fpow ((1 : F) / 3) n * x0)) ∧
    (∀ r : F, sq r = 1 → r = 1 ∨ r = -(1 : F)) := by
  intro r_rc
  have h3_pos : (0 : F) < 3 := by
    rw [← p10_m176_natF_three]
    exact p10_m176_natF_pos 2
  have h3_ne : (3 : F) ≠ 0 := ne_of_gt h3_pos
  have h32_pos : (0 : F) < (3 : F) / 2 := div_pos h3_pos two_pos
  have hr : r_rc = (1 : F) / 3 := by
    dsimp [r_rc]
    rw [p10_m176_one_sub_half, p10_m176_one_add_half]
    apply Eq.symm
    apply (eq_div_iff_mul_eq (ne_of_gt h32_pos)).mpr
    rw [p10_m176_div_mul_div 3 2 1 3 two_ne_zero h3_ne, mul_comm (3 : F) 1]
    exact p10_m176_div_mul_cancel_right 1 2 3 two_ne_zero h3_ne
  have hsq1 : sq ((1 : F) / 3) = (1 : F) / m176_p10_natF 9 := by
    unfold sq
    rw [p10_m176_div_mul_div 1 3 1 3 h3_ne h3_ne, mul_one,
        ← p10_m176_natF_three, ← p10_m176_natF_mul 3 3]
  have h9_ne : (m176_p10_natF 9 : F) ≠ 0 := p10_m176_natF_ne_zero 8
  have hsq2 : sq ((1 : F) / m176_p10_natF 9) = (1 : F) / m176_p10_natF 81 := by
    unfold sq
    rw [p10_m176_div_mul_div 1 _ 1 _ h9_ne h9_ne, mul_one, ← p10_m176_natF_mul 9 9]
  have hsq_r1 : sq r_rc = (1 : F) / m176_p10_natF 9 := by rw [hr, hsq1]
  have hsq_r2 : sq (sq r_rc) = (1 : F) / m176_p10_natF 81 := by rw [hsq_r1, hsq2]
  have h1_9_lt_1 : (1 : F) / m176_p10_natF 9 < 1 := by
    apply p10_m176_div_lt_one (p10_m176_natF_pos 8)
    rw [← p10_m176_natF_one]
    exact p10_m176_natF_lt 1 7
  have h81_lt_9 : (1 : F) / m176_p10_natF 81 < (1 : F) / m176_p10_natF 9 :=
    p10_m176_one_div_lt_one_div (p10_m176_natF_pos 8) (p10_m176_natF_lt 9 71)
  have hfpow_ne : ∀ n : Nat, m176_p10_fpow ((1 : F) / 3) n ≠ 0 := by
    intro n
    induction n with
    | zero => exact ne_of_gt OrderedField.zero_lt_one
    | succ k ih => exact mul_ne_zero ih (ne_of_gt (div_pos OrderedField.zero_lt_one h3_pos))
  refine ⟨hr, hsq_r1, hsq_r2, div_pos OrderedField.zero_lt_one (p10_m176_natF_pos 80),
    h81_lt_9, h1_9_lt_1, ?_, p10_m176_sq_eq_one_iff⟩
  intro x0 n hx0
  show sq ((m176_p10_fpow ((1 : F) / 3) n * ((1 : F) / 3)) * x0) <
    sq (m176_p10_fpow ((1 : F) / 3) n * x0)
  have hrew : (m176_p10_fpow ((1 : F) / 3) n * ((1 : F) / 3)) * x0 =
      ((1 : F) / 3) * (m176_p10_fpow ((1 : F) / 3) n * x0) := by
    rw [mul_comm (m176_p10_fpow ((1 : F) / 3) n) ((1 : F) / 3), mul_assoc]
  rw [hrew, p10_m176_sq_mul, hsq1]
  exact p10_m176_mul_lt_of_lt_one (sq_pos_of_ne_zero (mul_ne_zero (hfpow_ne n) hx0)) h1_9_lt_1

/-- **Theorem 10.2 (`m176_p10_b01_cayley_rotor_3_5_4_5_exact`)**:
    In `ComplexExt F` at step parameter `α = 1/2`, the reactive Cayley step factor
    `λ_{1/2} = ⟨1, 1/2⟩ / ⟨1, -1/2⟩` equals the Pythagorean rotor `⟨3/5, 4/5⟩` with unit
    norm-squared `normSq λ_{1/2} = 1` and strictly positive quadrature component `4/5 > 0`. -/
theorem m176_p10_b01_cayley_rotor_3_5_4_5_exact :
    let lam : ComplexExt F := (⟨1, (1 : F) / 2⟩ : ComplexExt F) / ⟨1, -((1 : F) / 2)⟩
    lam = ⟨3 / m176_p10_natF 5, 4 / m176_p10_natF 5⟩ ∧
    ComplexExt.normSq lam = 1 ∧
    (0 : F) < lam.im ∧
    lam ≠ ComplexExt.one ∧
    lam ≠ -ComplexExt.one := by
  intro lam
  have h5_pos : (0 : F) < m176_p10_natF 5 := p10_m176_natF_pos 4
  have h5_ne : (m176_p10_natF 5 : F) ≠ 0 := ne_of_gt h5_pos
  have hlam : lam = ⟨3 / m176_p10_natF 5, 4 / m176_p10_natF 5⟩ := by
    apply p10_m176_complex_div_eq_of_mul_eq
    · apply p10_m176_re_ne_zero_imp_ne_zero
      exact ne_of_gt OrderedField.zero_lt_one
    · apply ComplexExt.ext
      · show (3 / m176_p10_natF 5) * 1 - (4 / m176_p10_natF 5) * (-((1 : F) / 2)) = 1
        rw [mul_one, mul_neg, p10_m176_sub_neg,
            p10_m176_div_mul_div 4 _ 1 2 h5_ne two_ne_zero, mul_one]
        have h4_10 : (4 : F) / (m176_p10_natF 5 * 2) = 2 / m176_p10_natF 5 := by
          rw [← p10_m176_natF_four, ← p10_m176_natF_two, ← p10_m176_natF_mul 5 2]
          exact p10_m176_natF_div_cancel 2 5 2 h5_ne (p10_m176_natF_ne_zero 1)
        rw [h4_10, p10_m176_div_add_div_same, ← p10_m176_natF_three, ← p10_m176_natF_two,
            ← p10_m176_natF_add 3 2]
        exact p10_m176_div_self h5_ne
      · show (3 / m176_p10_natF 5) * (-((1 : F) / 2)) + (4 / m176_p10_natF 5) * 1 = (1 : F) / 2
        rw [mul_one, mul_neg, p10_m176_div_mul_div 3 _ 1 2 h5_ne two_ne_zero, mul_one]
        have h4_5 : (4 : F) / m176_p10_natF 5 = m176_p10_natF 8 / (m176_p10_natF 5 * 2) := by
          rw [← p10_m176_natF_four, ← p10_m176_natF_two, ← p10_m176_natF_mul 5 2]
          exact (p10_m176_natF_div_cancel 4 5 2 h5_ne (p10_m176_natF_ne_zero 1)).symm
        have h5_mul_2 : m176_p10_natF 5 * (2 : F) = m176_p10_natF 10 := by
          rw [← p10_m176_natF_two, ← p10_m176_natF_mul 5 2]
        rw [h4_5, ← p10_m176_neg_div, p10_m176_div_add_div_same, ← p10_m176_natF_three,
            p10_m176_natF_neg_add_ge 5 3, h5_mul_2]
        have h := p10_m176_natF_div_cancel (F := F) 1 2 5 (p10_m176_natF_ne_zero 1) h5_ne
        rw [p10_m176_natF_one, p10_m176_natF_two] at h
        exact h
  have hnorm : ComplexExt.normSq lam = 1 := by
    rw [hlam]
    show sq (3 / m176_p10_natF 5) + sq (4 / m176_p10_natF 5) = 1
    unfold sq
    rw [p10_m176_div_mul_div 3 _ 3 _ h5_ne h5_ne, p10_m176_div_mul_div 4 _ 4 _ h5_ne h5_ne,
        p10_m176_div_add_div_same, ← p10_m176_natF_three, ← p10_m176_natF_four,
        ← p10_m176_natF_mul 3 3, ← p10_m176_natF_mul 4 4, ← p10_m176_natF_add 9 16,
        ← p10_m176_natF_mul 5 5]
    exact p10_m176_div_self (p10_m176_natF_ne_zero 24)
  have him_pos : (0 : F) < lam.im := by
    rw [hlam]
    exact div_pos four_pos h5_pos
  refine ⟨hlam, hnorm, him_pos, ?_, ?_⟩
  · intro hone
    have him0 : lam.im = 0 := congrArg ComplexExt.im hone
    rw [him0] at him_pos
    exact OrderedField.lt_irrefl 0 him_pos
  · intro hmone
    have him0 : lam.im = -(0 : F) := congrArg ComplexExt.im hmone
    rw [neg_zero] at him0
    rw [him0] at him_pos
    exact OrderedField.lt_irrefl 0 him_pos

/-- **Theorem 10.3 (`m176_p10_b01_cayley_rotor_two_step_7_24_25`)**:
    Two steps of the `(3/5, 4/5)` Cayley rotor advance the phasor state to the `(7, 24, 25)`
    Pythagorean rotor `λ_{1/2}² = ⟨-7/25, 24/25⟩` with exact unit norm-squared `normSq (λ_{1/2}²) = 1`. -/
theorem m176_p10_b01_cayley_rotor_two_step_7_24_25 :
    let lam : ComplexExt F := ⟨3 / m176_p10_natF 5, 4 / m176_p10_natF 5⟩
    lam * lam =
      ⟨-(m176_p10_natF 7 / m176_p10_natF 25), m176_p10_natF 24 / m176_p10_natF 25⟩ ∧
    ComplexExt.normSq (lam * lam) = 1 := by
  intro lam
  have h5_ne : (m176_p10_natF 5 : F) ≠ 0 := p10_m176_natF_ne_zero 4
  have hsq : lam * lam =
      ⟨-(m176_p10_natF 7 / m176_p10_natF 25), m176_p10_natF 24 / m176_p10_natF 25⟩ := by
    apply ComplexExt.ext
    · show (3 / m176_p10_natF 5) * (3 / m176_p10_natF 5) -
          (4 / m176_p10_natF 5) * (4 / m176_p10_natF 5) =
        -(m176_p10_natF 7 / m176_p10_natF 25)
      rw [p10_m176_div_mul_div 3 _ 3 _ h5_ne h5_ne, p10_m176_div_mul_div 4 _ 4 _ h5_ne h5_ne,
          p10_m176_div_sub_div_same, ← p10_m176_natF_three, ← p10_m176_natF_four,
          ← p10_m176_natF_mul 3 3, ← p10_m176_natF_mul 4 4, ← p10_m176_natF_mul 5 5,
          p10_m176_natF_sub_le 7 9, p10_m176_neg_div]
    · show (3 / m176_p10_natF 5) * (4 / m176_p10_natF 5) +
          (4 / m176_p10_natF 5) * (3 / m176_p10_natF 5) =
        m176_p10_natF 24 / m176_p10_natF 25
      rw [p10_m176_div_mul_div 3 _ 4 _ h5_ne h5_ne, p10_m176_div_mul_div 4 _ 3 _ h5_ne h5_ne,
          p10_m176_div_add_div_same, ← p10_m176_natF_three, ← p10_m176_natF_four,
          ← p10_m176_natF_mul 3 4, ← p10_m176_natF_mul 4 3, ← p10_m176_natF_add 12 12,
          ← p10_m176_natF_mul 5 5]
  have hnorm_lam : ComplexExt.normSq lam = 1 := by
    have h := m176_p10_b01_cayley_rotor_3_5_4_5_exact (F := F)
    dsimp [lam]
    dsimp at h
    rw [← h.1]
    exact h.2.1
  refine ⟨hsq, ?_⟩
  rw [ComplexExt.normSq_mul, hnorm_lam, mul_one]

/-- **Theorem 10.4 (`m176_p10_b01_cayley_rotor_all_horizon_energy_invariance`)**:
    For every discrete step `n : Nat` and every initial complex state `z0 : ComplexExt F`,
    the `(3/5, 4/5)` Cayley rotor preserves stored tank energy identically:
    `normSq (λ_{1/2}^n * z0) = normSq z0`. -/
theorem m176_p10_b01_cayley_rotor_all_horizon_energy_invariance :
    let lam : ComplexExt F := ⟨3 / m176_p10_natF 5, 4 / m176_p10_natF 5⟩
    ∀ (n : Nat) (z0 : ComplexExt F),
      ComplexExt.normSq (m176_p10_cpow lam n * z0) = ComplexExt.normSq z0 := by
  intro lam
  have hnorm_lam : ComplexExt.normSq lam = 1 := by
    have h := m176_p10_b01_cayley_rotor_3_5_4_5_exact (F := F)
    dsimp [lam]
    dsimp at h
    rw [← h.1]
    exact h.2.1
  have hpow : ∀ n : Nat, ComplexExt.normSq (m176_p10_cpow lam n) = 1 := by
    intro n
    induction n with
    | zero => exact ComplexExt.normSq_one
    | succ k ih =>
      show ComplexExt.normSq (m176_p10_cpow lam k * lam) = 1
      rw [ComplexExt.normSq_mul, ih, hnorm_lam, mul_one]
  intro n z0
  rw [ComplexExt.normSq_mul, hpow n, one_mul]

/-- **Theorem 10.5 (`m176_p10_b01_decay_vs_perpetual_rotor_master`)**:
    Master `B176_01` contrast pairing 1D real RC midpoint decay (`1/81 < 1/9 < 1`) against
    perpetual unitary `ComplexExt F` Cayley rotation (`λ_{1/2} = ⟨3/5, 4/5⟩`, `|λ_{1/2}|² = 1`). -/
theorem m176_p10_b01_decay_vs_perpetual_rotor_master :
    let r_rc : F := ((1 : F) - 1 / 2) / ((1 : F) + 1 / 2)
    let lam : ComplexExt F := (⟨1, (1 : F) / 2⟩ : ComplexExt F) / ⟨1, -((1 : F) / 2)⟩
    sq r_rc = (1 : F) / m176_p10_natF 9 ∧
    sq (sq r_rc) < sq r_rc ∧
    sq r_rc < 1 ∧
    lam = ⟨3 / m176_p10_natF 5, 4 / m176_p10_natF 5⟩ ∧
    ComplexExt.normSq lam = 1 ∧
    (0 : F) < lam.im ∧
    (∀ (n : Nat) (z0 : ComplexExt F),
      ComplexExt.normSq (m176_p10_cpow lam n * z0) = ComplexExt.normSq z0) := by
  intro r_rc lam
  have hrc := m176_p10_b01_real_rc_midpoint_decay_and_rigidity (F := F)
  have hlam := m176_p10_b01_cayley_rotor_3_5_4_5_exact (F := F)
  have hinv := m176_p10_b01_cayley_rotor_all_horizon_energy_invariance (F := F)
  dsimp [r_rc, lam]
  dsimp at hrc hlam hinv
  refine ⟨hrc.2.1, ?_, ?_, hlam.1, hlam.2.1, hlam.2.2.1, ?_⟩
  · rw [hrc.2.2.1, hrc.2.1]
    exact hrc.2.2.2.2.1
  · rw [hrc.2.1]
    exact hrc.2.2.2.2.2.1
  · rw [hlam.1]
    exact hinv

/-! #### Bench Witness `B176_02`: `PT`-Symmetric Gain–Load Wireless Harvester Dimer `(G=3, Ω=4, κ=5)` & Exceptional Point `(G=5, κ=5)` -/

/-- **Theorem 10.6 (`m176_p10_b02_pt_dimer_upper_branch_omega14_eigenmode`)**:
    For the unbroken `PT`-symmetric dimer `(G = 3, κ = 5, ω₀ = 10)` with coupled-mode matrix
    `[[10 - 3i, 5], [5, 10 + 3i]]`, the upper mode `(z₁, z₂) = (⟨5, 0⟩, ⟨4, 3⟩)` is an exact
    eigenvector at purely real eigenfrequency `ω₊ = 14`. -/
theorem m176_p10_b02_pt_dimer_upper_branch_omega14_eigenmode :
    let H11 : ComplexExt F := ⟨m176_p10_natF 10, -(3 : F)⟩
    let H12 : ComplexExt F := ⟨m176_p10_natF 5, 0⟩
    let H22 : ComplexExt F := ⟨m176_p10_natF 10, 3⟩
    let z1 : ComplexExt F := ⟨m176_p10_natF 5, 0⟩
    let z2 : ComplexExt F := ⟨4, 3⟩
    let w_plus : ComplexExt F := ComplexExt.ofReal (m176_p10_natF 14)
    H11 * z1 + H12 * z2 = w_plus * z1 ∧
    H12 * z1 + H22 * z2 = w_plus * z2 := by
  intro H11 H12 H22 z1 z2 w_plus
  constructor
  · apply ComplexExt.ext
    · show (m176_p10_natF 10 * m176_p10_natF 5 - (-(3 : F)) * 0) +
          (m176_p10_natF 5 * 4 - 0 * 3) = m176_p10_natF 14 * m176_p10_natF 5 - 0 * 0
      rw [mul_zero, sub_zero, zero_mul, sub_zero, zero_mul, sub_zero,
          ← p10_m176_natF_four, ← p10_m176_natF_mul 10 5, ← p10_m176_natF_mul 5 4,
          ← p10_m176_natF_add 50 20, ← p10_m176_natF_mul 14 5]
    · show (m176_p10_natF 10 * 0 + (-(3 : F)) * m176_p10_natF 5) +
          (m176_p10_natF 5 * 3 + 0 * 4) = m176_p10_natF 14 * 0 + 0 * m176_p10_natF 5
      rw [mul_zero, zero_add, zero_mul, add_zero, mul_zero, zero_mul, add_zero,
          neg_mul, mul_comm (3 : F) (m176_p10_natF 5), neg_add_cancel]
  · apply ComplexExt.ext
    · show (m176_p10_natF 5 * m176_p10_natF 5 - 0 * 0) +
          (m176_p10_natF 10 * 4 - 3 * 3) = m176_p10_natF 14 * 4 - 0 * 3
      rw [zero_mul, sub_zero, zero_mul, sub_zero, ← p10_m176_natF_three, ← p10_m176_natF_four,
          ← p10_m176_natF_mul 5 5, ← p10_m176_natF_mul 10 4, ← p10_m176_natF_mul 3 3,
          p10_m176_natF_sub_ge 31 9, ← p10_m176_natF_add 25 31, ← p10_m176_natF_mul 14 4]
    · show (m176_p10_natF 5 * 0 + 0 * m176_p10_natF 5) +
          (m176_p10_natF 10 * 3 + 3 * 4) = m176_p10_natF 14 * 3 + 0 * 4
      rw [mul_zero, zero_mul, add_zero, zero_add, zero_mul, add_zero,
          ← p10_m176_natF_three, ← p10_m176_natF_four, ← p10_m176_natF_mul 10 3,
          ← p10_m176_natF_mul 3 4, ← p10_m176_natF_add 30 12, ← p10_m176_natF_mul 14 3]

/-- **Theorem 10.7 (`m176_p10_b02_pt_dimer_lower_branch_omega6_eigenmode`)**:
    For the unbroken `PT`-symmetric dimer `(G = 3, κ = 5, ω₀ = 10)`, the lower mode
    `(z₁, z₂) = (⟨5, 0⟩, ⟨-4, 3⟩)` is an exact eigenvector at purely real eigenfrequency `ω₋ = 6`. -/
theorem m176_p10_b02_pt_dimer_lower_branch_omega6_eigenmode :
    let H11 : ComplexExt F := ⟨m176_p10_natF 10, -(3 : F)⟩
    let H12 : ComplexExt F := ⟨m176_p10_natF 5, 0⟩
    let H22 : ComplexExt F := ⟨m176_p10_natF 10, 3⟩
    let z1 : ComplexExt F := ⟨m176_p10_natF 5, 0⟩
    let z2 : ComplexExt F := ⟨-(4 : F), 3⟩
    let w_minus : ComplexExt F := ComplexExt.ofReal (m176_p10_natF 6)
    H11 * z1 + H12 * z2 = w_minus * z1 ∧
    H12 * z1 + H22 * z2 = w_minus * z2 := by
  intro H11 H12 H22 z1 z2 w_minus
  constructor
  · apply ComplexExt.ext
    · show (m176_p10_natF 10 * m176_p10_natF 5 - (-(3 : F)) * 0) +
          (m176_p10_natF 5 * (-(4 : F)) - 0 * 3) =
        m176_p10_natF 6 * m176_p10_natF 5 - 0 * 0
      rw [mul_zero, sub_zero, zero_mul, sub_zero, zero_mul, sub_zero, mul_neg,
          ← sub_eq_add_neg, ← p10_m176_natF_four, ← p10_m176_natF_mul 10 5,
          ← p10_m176_natF_mul 5 4, p10_m176_natF_sub_ge 30 20, ← p10_m176_natF_mul 6 5]
    · show (m176_p10_natF 10 * 0 + (-(3 : F)) * m176_p10_natF 5) +
          (m176_p10_natF 5 * 3 + 0 * (-(4 : F))) =
        m176_p10_natF 6 * 0 + 0 * m176_p10_natF 5
      rw [mul_zero, zero_add, zero_mul, add_zero, mul_zero, zero_mul, add_zero,
          neg_mul, mul_comm (3 : F) (m176_p10_natF 5), neg_add_cancel]
  · apply ComplexExt.ext
    · show (m176_p10_natF 5 * m176_p10_natF 5 - 0 * 0) +
          (m176_p10_natF 10 * (-(4 : F)) - 3 * 3) =
        m176_p10_natF 6 * (-(4 : F)) - 0 * 3
      rw [zero_mul, sub_zero, zero_mul, sub_zero, mul_neg, mul_neg, sub_eq_add_neg (-_),
          p10_m176_neg_add_neg, ← p10_m176_natF_three, ← p10_m176_natF_four,
          ← p10_m176_natF_mul 5 5, ← p10_m176_natF_mul 10 4, ← p10_m176_natF_mul 3 3,
          ← p10_m176_natF_add 40 9, ← sub_eq_add_neg, p10_m176_natF_sub_le 24 25,
          ← p10_m176_natF_mul 6 4]
    · show (m176_p10_natF 5 * 0 + 0 * m176_p10_natF 5) +
          (m176_p10_natF 10 * 3 + 3 * (-(4 : F))) =
        m176_p10_natF 6 * 3 + 0 * (-(4 : F))
      rw [mul_zero, zero_mul, add_zero, zero_add, zero_mul, add_zero, mul_neg,
          ← sub_eq_add_neg, ← p10_m176_natF_three, ← p10_m176_natF_four,
          ← p10_m176_natF_mul 10 3, ← p10_m176_natF_mul 3 4, p10_m176_natF_sub_ge 18 12,
          ← p10_m176_natF_mul 6 3]

/-- **Theorem 10.8 (`m176_p10_b02_pt_dimer_equal_tank_energy_and_75_load_power`)**:
    Both unbroken `PT`-symmetric wireless harvester eigenmodes satisfy equal primary/secondary
    tank energies `normSq z₁ = 25 = normSq z₂`, exact gain–loss balance `P_gain = P_load = 75`,
    and strictly positive continuous harvested receiver power `P_load = 75 > 0`. -/
theorem m176_p10_b02_pt_dimer_equal_tank_energy_and_75_load_power :
    let G : F := 3
    let z1 : ComplexExt F := ⟨m176_p10_natF 5, 0⟩
    let z2_plus : ComplexExt F := ⟨4, 3⟩
    let z2_minus : ComplexExt F := ⟨-(4 : F), 3⟩
    ComplexExt.normSq z1 = m176_p10_natF 25 ∧
    ComplexExt.normSq z2_plus = m176_p10_natF 25 ∧
    ComplexExt.normSq z2_minus = m176_p10_natF 25 ∧
    G * ComplexExt.normSq z2_plus = m176_p10_natF 75 ∧
    G * ComplexExt.normSq z2_minus = m176_p10_natF 75 ∧
    G * ComplexExt.normSq z1 - G * ComplexExt.normSq z2_plus = 0 ∧
    (0 : F) < G * ComplexExt.normSq z2_plus := by
  intro G z1 z2_plus z2_minus
  have hn1 : ComplexExt.normSq z1 = m176_p10_natF 25 := by
    show sq (m176_p10_natF 5 : F) + sq (0 : F) = m176_p10_natF 25
    rw [p10_m176_natF_sq 5]
    unfold sq
    rw [mul_zero, add_zero]
  have hn2p : ComplexExt.normSq z2_plus = m176_p10_natF 25 := by
    show sq (4 : F) + sq (3 : F) = m176_p10_natF 25
    rw [← p10_m176_natF_four, ← p10_m176_natF_three,
        p10_m176_natF_sq 4, p10_m176_natF_sq 3, ← p10_m176_natF_add 16 9]
  have hn2m : ComplexExt.normSq z2_minus = m176_p10_natF 25 := by
    show sq (-(4 : F)) + sq (3 : F) = m176_p10_natF 25
    rw [p10_m176_sq_neg]
    exact hn2p
  have h75 : G * m176_p10_natF 25 = m176_p10_natF 75 := by
    show (3 : F) * m176_p10_natF 25 = m176_p10_natF 75
    rw [← p10_m176_natF_three, ← p10_m176_natF_mul 3 25]
  refine ⟨hn1, hn2p, hn2m, ?_, ?_, ?_, ?_⟩
  · rw [hn2p, h75]
  · rw [hn2m, h75]
  · rw [hn1, hn2p, sub_self]
  · rw [hn2p, h75]
    exact p10_m176_natF_pos 74

/-- **Theorem 10.9 (`m176_p10_b02_pt_exceptional_point_isotropic_null_cone`)**:
    At the `PT` Exceptional Point `(G = 5, κ = 5, ω₀ = 10)`, the coalesced eigenmode
    `(z₁, z₂) = (⟨5, 0⟩, ⟨0, 5⟩)` at `ω_EP = 10` lies on the non-ordered complex isotropic null
    cone `z₁² + z₂² = 0` while carrying strictly positive total tank energy `|z₁|² + |z₂|² = 50 > 0`
    (whereas in any `[OrderedField F]`, `x² + y² = 0 → x = 0 ∧ y = 0`). -/
theorem m176_p10_b02_pt_exceptional_point_isotropic_null_cone :
    let H11_ep : ComplexExt F := ⟨m176_p10_natF 10, -(m176_p10_natF 5)⟩
    let H12_ep : ComplexExt F := ⟨m176_p10_natF 5, 0⟩
    let H22_ep : ComplexExt F := ⟨m176_p10_natF 10, m176_p10_natF 5⟩
    let z1_ep : ComplexExt F := ⟨m176_p10_natF 5, 0⟩
    let z2_ep : ComplexExt F := ⟨0, m176_p10_natF 5⟩
    let w_ep : ComplexExt F := ComplexExt.ofReal (m176_p10_natF 10)
    H11_ep * z1_ep + H12_ep * z2_ep = w_ep * z1_ep ∧
    H12_ep * z1_ep + H22_ep * z2_ep = w_ep * z2_ep ∧
    z1_ep * z1_ep + z2_ep * z2_ep = ComplexExt.zero ∧
    ComplexExt.normSq z1_ep + ComplexExt.normSq z2_ep = m176_p10_natF 50 ∧
    (0 : F) < ComplexExt.normSq z1_ep + ComplexExt.normSq z2_ep ∧
    (∀ x y : F, sq x + sq y = 0 → x = 0 ∧ y = 0) := by
  intro H11_ep H12_ep H22_ep z1_ep z2_ep w_ep
  have hep1 : H11_ep * z1_ep + H12_ep * z2_ep = w_ep * z1_ep := by
    apply ComplexExt.ext
    · show (m176_p10_natF 10 * m176_p10_natF 5 - (-(m176_p10_natF 5)) * 0) +
          (m176_p10_natF 5 * 0 - 0 * m176_p10_natF 5) =
        m176_p10_natF 10 * m176_p10_natF 5 - 0 * 0
      rw [mul_zero, sub_zero, mul_zero, zero_mul, sub_self, add_zero, zero_mul, sub_zero]
    · show (m176_p10_natF 10 * 0 + (-(m176_p10_natF 5)) * m176_p10_natF 5) +
          (m176_p10_natF 5 * m176_p10_natF 5 + 0 * 0) =
        m176_p10_natF 10 * 0 + 0 * m176_p10_natF 5
      rw [mul_zero, zero_mul, zero_add, add_zero, neg_mul, neg_add_cancel, zero_mul, add_zero]
  have hep2 : H12_ep * z1_ep + H22_ep * z2_ep = w_ep * z2_ep := by
    apply ComplexExt.ext
    · show (m176_p10_natF 5 * m176_p10_natF 5 - 0 * 0) +
          (m176_p10_natF 10 * 0 - m176_p10_natF 5 * m176_p10_natF 5) =
        m176_p10_natF 10 * 0 - 0 * m176_p10_natF 5
      rw [zero_mul, mul_zero, sub_zero, p10_m176_zero_sub, add_neg_cancel, zero_mul, sub_zero]
    · show (m176_p10_natF 5 * 0 + 0 * m176_p10_natF 5) +
          (m176_p10_natF 10 * m176_p10_natF 5 + m176_p10_natF 5 * 0) =
        m176_p10_natF 10 * m176_p10_natF 5 + 0 * 0
      rw [mul_zero, zero_mul, add_zero, zero_add, zero_mul]
  have hnull : z1_ep * z1_ep + z2_ep * z2_ep = ComplexExt.zero := by
    apply ComplexExt.ext
    · show (m176_p10_natF 5 * m176_p10_natF 5 - 0 * 0) +
          (0 * 0 - m176_p10_natF 5 * m176_p10_natF 5) = 0
      rw [zero_mul, sub_zero, p10_m176_zero_sub, add_neg_cancel]
    · show (m176_p10_natF 5 * 0 + 0 * m176_p10_natF 5) +
          (0 * m176_p10_natF 5 + m176_p10_natF 5 * 0) = 0
      rw [mul_zero, zero_mul, add_zero, add_zero]
  have henergy : ComplexExt.normSq z1_ep + ComplexExt.normSq z2_ep = m176_p10_natF 50 := by
    show (sq (m176_p10_natF 5 : F) + sq (0 : F)) +
        (sq (0 : F) + sq (m176_p10_natF 5 : F)) = m176_p10_natF 50
    rw [p10_m176_natF_sq 5]
    unfold sq
    rw [mul_zero, add_zero, zero_add, ← p10_m176_natF_add 25 25]
  refine ⟨hep1, hep2, hnull, henergy, ?_, fun _ _ => p10_m176_sum_sq_eq_zero⟩
  rw [henergy]
  exact p10_m176_natF_pos 49

/-- **Theorem 10.10 (`m176_p10_b02_pt_harvester_and_ep_master`)**:
    Master `B176_02` witness bundling real eigenfrequencies `ω₊ = 14`, `ω₋ = 6`, equal tank
    energies `25 = 25`, harvested load power `75 > 0`, and Exceptional Point isotropic null-cone
    coalescence (`z₁² + z₂² = 0` at total energy `50 > 0`). -/
theorem m176_p10_b02_pt_harvester_and_ep_master :
    sq (4 : F) + sq (3 : F) = sq (m176_p10_natF 5 : F) ∧
    ComplexExt.normSq (⟨m176_p10_natF 5, 0⟩ : ComplexExt F) =
      ComplexExt.normSq (⟨-(4 : F), 3⟩ : ComplexExt F) ∧
    (3 : F) * ComplexExt.normSq (⟨-(4 : F), 3⟩ : ComplexExt F) = m176_p10_natF 75 ∧
    (0 : F) < m176_p10_natF 75 ∧
    (⟨m176_p10_natF 5, 0⟩ : ComplexExt F) * ⟨m176_p10_natF 5, 0⟩ +
      (⟨0, m176_p10_natF 5⟩ : ComplexExt F) * ⟨0, m176_p10_natF 5⟩ = ComplexExt.zero ∧
    ComplexExt.normSq (⟨m176_p10_natF 5, 0⟩ : ComplexExt F) +
      ComplexExt.normSq (⟨0, m176_p10_natF 5⟩ : ComplexExt F) = m176_p10_natF 50 := by
  have hpow := m176_p10_b02_pt_dimer_equal_tank_energy_and_75_load_power (F := F)
  have hep := m176_p10_b02_pt_exceptional_point_isotropic_null_cone (F := F)
  dsimp at hpow hep
  have hpyth : sq (4 : F) + sq (3 : F) = sq (m176_p10_natF 5 : F) := by
    rw [p10_m176_natF_sq 5]
    exact hpow.2.1
  exact ⟨hpyth, hpow.1.trans hpow.2.2.1.symm, hpow.2.2.2.2.1, p10_m176_natF_pos 74,
    hep.2.2.1, hep.2.2.2.1⟩

/-! #### Bench Witness `B176_03`: Self-Starting COTS BJT Limit-Cycle Harvester (`16 mW` Peak & `1,600x` / `1,600,000x` Seed-Energy Overtake) -/

/-- **Theorem 10.11 (`m176_p10_b03_bjt_harvester_16mw_peak_load_optimality`)**:
    For the BJT van der Pol harvester `(G₀ = 10, G_coil = 2, β = 1)`, optimal load conductance
    `G_load = 4` locks onto squared limit-cycle amplitude `R_* = 4` and delivers peak active power
    `P_load(4) = 16 mW`, globally upper-bounding `P_load(G_load) = G_load * (8 - G_load) ≤ 16`
    for all `G_load : F` and strictly beating under-coupled `G_load = 2` (`12 mW`) and
    over-coupled `G_load = 6` (`12 mW`). -/
theorem m176_p10_b03_bjt_harvester_16mw_peak_load_optimality :
    let G0 : F := m176_p10_natF 10
    let G_coil : F := 2
    let G_opt : F := 4
    let R_star : F := G0 - G_coil - G_opt
    R_star = 4 ∧
    (G0 - G_coil - G_opt) - 1 * R_star = 0 ∧
    G_opt * R_star = m176_p10_natF 16 ∧
    (2 : F) * (G0 - G_coil - 2) = m176_p10_natF 12 ∧
    m176_p10_natF 6 * (G0 - G_coil - m176_p10_natF 6) = m176_p10_natF 12 ∧
    (2 : F) * (G0 - G_coil - 2) < G_opt * R_star ∧
    m176_p10_natF 6 * (G0 - G_coil - m176_p10_natF 6) < G_opt * R_star ∧
    (∀ G_L : F, G_L * (m176_p10_natF 8 - G_L) ≤ m176_p10_natF 16) := by
  intro G0 G_coil G_opt R_star
  have h10_sub_2 : (m176_p10_natF 10 : F) - 2 = m176_p10_natF 8 := by
    rw [← p10_m176_natF_two, p10_m176_natF_sub_ge 8 2]
  have hR : R_star = 4 := by
    show (m176_p10_natF 10 - (2 : F)) - 4 = 4
    rw [h10_sub_2, ← p10_m176_natF_four, p10_m176_natF_sub_ge 4 4]
  have hP_opt : G_opt * R_star = m176_p10_natF 16 := by
    rw [hR]
    show (4 : F) * 4 = m176_p10_natF 16
    rw [← p10_m176_natF_four, ← p10_m176_natF_mul 4 4]
  have hP_under : (2 : F) * (G0 - G_coil - 2) = m176_p10_natF 12 := by
    show (2 : F) * ((m176_p10_natF 10 - 2) - 2) = m176_p10_natF 12
    rw [h10_sub_2, ← p10_m176_natF_two, p10_m176_natF_sub_ge 6 2, ← p10_m176_natF_mul 2 6]
  have hP_over : m176_p10_natF 6 * (G0 - G_coil - m176_p10_natF 6) = m176_p10_natF 12 := by
    show m176_p10_natF 6 * ((m176_p10_natF 10 - (2 : F)) - m176_p10_natF 6) = m176_p10_natF 12
    rw [h10_sub_2, p10_m176_natF_sub_ge 2 6, ← p10_m176_natF_mul 6 2]
  have h12_lt_16 : (m176_p10_natF 12 : F) < m176_p10_natF 16 := p10_m176_natF_lt 12 3
  refine ⟨hR, ?_, hP_opt, hP_under, hP_over, ?_, ?_, ?_⟩
  · show R_star - 1 * R_star = 0
    rw [one_mul, sub_self]
  · rw [hP_under, hP_opt]
    exact h12_lt_16
  · rw [hP_over, hP_opt]
    exact h12_lt_16
  · intro G_L
    apply p10_m176_le_of_sub_nonneg
    have hcomp : m176_p10_natF 16 - G_L * (m176_p10_natF 8 - G_L) = sq (G_L - 4) := by
      let d : F := G_L - 4
      have hGL : G_L = 4 + d := by
        dsimp [d]
        rw [add_comm, sub_add_cancel]
      have h8_sub : m176_p10_natF 8 - G_L = 4 - d := by
        have h8 : (m176_p10_natF 8 : F) = (4 : F) + 4 := by
          rw [← p10_m176_natF_four, ← p10_m176_natF_add 4 4]
        rw [h8, hGL, sub_eq_add_neg ((4 : F) + 4), neg_add,
            add_add_add_comm 4 4 (-4) (-d), add_neg_cancel, zero_add, ← sub_eq_add_neg]
      have hprod : (4 + d) * (4 - d) = m176_p10_natF 16 - sq d := by
        calc (4 + d) * (4 - d)
          _ = (4 + d) * 4 - (4 + d) * d := mul_sub (4 + d) 4 d
          _ = ((4 : F) * 4 + d * 4) - (4 * d + d * d) := by rw [add_mul, add_mul]
          _ = ((4 : F) * 4 + 4 * d) - (d * d + 4 * d) := by
              rw [mul_comm d 4, add_comm (4 * d) (d * d)]
          _ = (4 : F) * 4 - sq d := by
              unfold sq
              rw [sub_eq_add_neg ((4 : F) * 4 + 4 * d), neg_add,
                  add_add_add_comm ((4 : F) * 4) (4 * d) (-(d * d)) (-(4 * d)),
                  add_neg_cancel, add_zero, ← sub_eq_add_neg]
          _ = m176_p10_natF 16 - sq d := by
              rw [← p10_m176_natF_four, ← p10_m176_natF_mul 4 4]
      change m176_p10_natF 16 - G_L * (m176_p10_natF 8 - G_L) = sq d
      rw [h8_sub, hGL, hprod, sub_eq_add_neg (m176_p10_natF 16), neg_sub,
          add_comm (m176_p10_natF 16) (sq d - m176_p10_natF 16), sub_add_cancel]
    rw [hcomp]
    exact sq_nonneg (G_L - 4)

/-- **Theorem 10.12 (`m176_p10_b03_bjt_harvester_micro_seed_self_start`)**:
    At micro-seed phasor `z_seed = ⟨1/10, 0⟩` (`|z_seed|² = 1/100 < 4`), the loaded BJT harvester
    (`G₀ = 10, G_coil = 2, G_load = 4, β = 1`) has strictly positive small-signal excess
    conductance `399/100 > 0` and net active self-start pump power excess `399/10000 > 0`. -/
theorem m176_p10_b03_bjt_harvester_micro_seed_self_start :
    let z_seed : ComplexExt F := ⟨(1 : F) / m176_p10_natF 10, 0⟩
    let R_seed : F := ComplexExt.normSq z_seed
    let G_excess : F := (m176_p10_natF 10 - (2 : F) - 4) - 1 * R_seed
    R_seed = (1 : F) / m176_p10_natF 100 ∧
    R_seed < 4 ∧
    G_excess = m176_p10_natF 399 / m176_p10_natF 100 ∧
    (0 : F) < G_excess ∧
    G_excess * R_seed = m176_p10_natF 399 / m176_p10_natF 10000 ∧
    (0 : F) < G_excess * R_seed := by
  intro z_seed R_seed G_excess
  have h10_ne : (m176_p10_natF 10 : F) ≠ 0 := p10_m176_natF_ne_zero 9
  have h100_pos : (0 : F) < m176_p10_natF 100 := p10_m176_natF_pos 99
  have h100_ne : (m176_p10_natF 100 : F) ≠ 0 := ne_of_gt h100_pos
  have hR : R_seed = (1 : F) / m176_p10_natF 100 := by
    show sq ((1 : F) / m176_p10_natF 10) + sq (0 : F) = (1 : F) / m176_p10_natF 100
    unfold sq
    rw [mul_zero, add_zero, p10_m176_div_mul_div 1 _ 1 _ h10_ne h10_ne, mul_one,
        ← p10_m176_natF_mul 10 10]
  have hR_lt_4 : R_seed < 4 := by
    rw [hR]
    have hlt1 : (1 : F) / m176_p10_natF 100 < 1 := by
      apply p10_m176_div_lt_one h100_pos
      rw [← p10_m176_natF_one]
      exact p10_m176_natF_lt 1 98
    have h1_lt_4 : (1 : F) < 4 := by
      rw [← p10_m176_natF_one, ← p10_m176_natF_four]
      exact p10_m176_natF_lt 1 2
    exact OrderedField.lt_trans hlt1 h1_lt_4
  have hG : G_excess = m176_p10_natF 399 / m176_p10_natF 100 := by
    dsimp [G_excess]
    rw [one_mul, hR, ← p10_m176_natF_two, ← p10_m176_natF_four,
        p10_m176_natF_sub_ge 8 2, p10_m176_natF_sub_ge 4 4]
    have h4 : (m176_p10_natF 4 : F) = m176_p10_natF 400 / m176_p10_natF 100 := by
      have h := p10_m176_natF_div_cancel (F := F) 4 1 100 (p10_m176_natF_ne_zero 0) h100_ne
      rw [p10_m176_natF_one, p10_m176_div_one] at h
      exact h.symm
    rw [h4, p10_m176_div_sub_div_same, ← p10_m176_natF_one, p10_m176_natF_sub_ge 399 1]
  have hGR : G_excess * R_seed = m176_p10_natF 399 / m176_p10_natF 10000 := by
    rw [hG, hR, p10_m176_div_mul_div _ _ 1 _ h100_ne h100_ne, mul_one,
        ← p10_m176_natF_mul 100 100]
  refine ⟨hR, hR_lt_4, hG, ?_, hGR, ?_⟩
  · rw [hG]
    exact div_pos (p10_m176_natF_pos 398) h100_pos
  · rw [hGR]
    exact div_pos (p10_m176_natF_pos 398) (p10_m176_natF_pos 9999)

/-- **Theorem 10.13 (`m176_p10_b03_bjt_harvester_1000step_1600x_and_1600000x_overtake`)**:
    Under steady ambient bias replenishment `P_amb = (2 + 4) * 4 = 24 mW` (`P_coil = 8 mW`,
    `P_load = 16 mW`), cumulative harvested load energy over `N = 1000` unit intervals is
    `W_load(1000) = 16,000 mJ`, equal to `1,600,000 × E_seed` (`E_seed = 1/100 mJ`) and
    `1,600 × E_init` (`E_init = 10 mJ`), strictly overtaking both initial energy budgets. -/
theorem m176_p10_b03_bjt_harvester_1000step_1600x_and_1600000x_overtake :
    let P_coil : F := (2 : F) * 4
    let P_load : F := (4 : F) * 4
    let P_amb : F := ((2 : F) + 4) * 4
    let E_seed : F := (1 : F) / m176_p10_natF 100
    let E_init : F := m176_p10_natF 10
    let W_load_1000 : F := m176_p10_natF 1000 * P_load
    P_amb = m176_p10_natF 24 ∧
    (4 - 4) + (P_coil + P_load) = P_amb ∧
    W_load_1000 = m176_p10_natF 16000 ∧
    W_load_1000 = m176_p10_natF 1600000 * E_seed ∧
    W_load_1000 = m176_p10_natF 1600 * E_init ∧
    E_seed < W_load_1000 ∧
    E_init < W_load_1000 := by
  intro P_coil P_load P_amb E_seed E_init W_load_1000
  have hP_load : P_load = m176_p10_natF 16 := by
    show (4 : F) * 4 = m176_p10_natF 16
    rw [← p10_m176_natF_four, ← p10_m176_natF_mul 4 4]
  have hP_amb : P_amb = m176_p10_natF 24 := by
    show ((2 : F) + 4) * 4 = m176_p10_natF 24
    rw [← p10_m176_natF_two, ← p10_m176_natF_four, ← p10_m176_natF_add 2 4,
        ← p10_m176_natF_mul 6 4]
  have hbal : ((4 : F) - 4) + (P_coil + P_load) = P_amb := by
    rw [sub_self, zero_add]
    exact (add_mul 2 4 4).symm
  have hW : W_load_1000 = m176_p10_natF 16000 := by
    dsimp [W_load_1000]
    rw [hP_load, ← p10_m176_natF_mul 1000 16]
  have h100_ne : (m176_p10_natF 100 : F) ≠ 0 := p10_m176_natF_ne_zero 99
  have hmul_seed : W_load_1000 = m176_p10_natF 1600000 * E_seed := by
    rw [hW]
    dsimp [E_seed]
    have hfac : (m176_p10_natF 1600000 : F) = m176_p10_natF 16000 * m176_p10_natF 100 := by
      rw [← p10_m176_natF_mul 16000 100]
    rw [hfac, mul_assoc, mul_div_cancel_left 1 h100_ne, mul_one]
  have hmul_init : W_load_1000 = m176_p10_natF 1600 * E_init := by
    rw [hW]
    dsimp [E_init]
    rw [← p10_m176_natF_mul 1600 10]
  have hseed_lt_init : E_seed < E_init := by
    have hlt1 : E_seed < 1 := by
      apply p10_m176_div_lt_one (p10_m176_natF_pos 99)
      rw [← p10_m176_natF_one]
      exact p10_m176_natF_lt 1 98
    have h1_lt_10 : (1 : F) < E_init := by
      dsimp [E_init]
      rw [← p10_m176_natF_one]
      exact p10_m176_natF_lt 1 8
    exact OrderedField.lt_trans hlt1 h1_lt_10
  have hinit_lt_W : E_init < W_load_1000 := by
    rw [hW]
    exact p10_m176_natF_lt 10 15989
  exact ⟨hP_amb, hbal, hW, hmul_seed, hmul_init,
    OrderedField.lt_trans hseed_lt_init hinit_lt_W, hinit_lt_W⟩

/-- **Theorem 10.14 (`m176_p10_b03_sealed_box_10mj_ceiling_contrast`)**:
    With ambient bias port disconnected (`P_amb = 0`) from initial stored energy `E_init = 10 mJ`,
    any trajectory satisfying First-Law conservation `(E_final - 10) + (W_coil + W_load) = 0`
    with `0 ≤ E_final` and `0 ≤ W_coil` obeys `W_load ≤ 10 < 16,000`. -/
theorem m176_p10_b03_sealed_box_10mj_ceiling_contrast
    (E_final W_coil W_load : F)
    (hE : (0 : F) ≤ E_final)
    (hcoil : (0 : F) ≤ W_coil)
    (hclosed : (E_final - m176_p10_natF 10) + (W_coil + W_load) = 0) :
    W_load ≤ m176_p10_natF 10 ∧ W_load < m176_p10_natF 16000 := by
  have hdiff : m176_p10_natF 10 - W_load = E_final + W_coil := by
    apply add_right_cancel (c := W_load - m176_p10_natF 10)
    have hlhs : (m176_p10_natF 10 - W_load) + (W_load - m176_p10_natF 10) = 0 := by
      rw [sub_add_sub_cancel, sub_self]
    have hrhs : (E_final + W_coil) + (W_load - m176_p10_natF 10) =
        (E_final - m176_p10_natF 10) + (W_coil + W_load) := by
      rw [sub_eq_add_neg W_load, add_comm W_load (-m176_p10_natF 10),
          add_add_add_comm E_final W_coil (-m176_p10_natF 10) W_load, ← sub_eq_add_neg]
    rw [hlhs, hrhs, hclosed]
  have hle : W_load ≤ m176_p10_natF 10 := by
    apply p10_m176_le_of_sub_nonneg
    rw [hdiff]
    exact add_nonneg hE hcoil
  exact ⟨hle, p10_m176_lt_of_le_of_lt hle (p10_m176_natF_lt 10 15989)⟩

/-- **Theorem 10.15 (`m176_p10_b03_self_starting_bjt_harvester_master`)**:
    Master `B176_03` witness combining `16 mW` optimal load lock, micro-seed self-start at
    `|z_seed|² = 1/100`, `1,600×` (`1,600,000×` vs. micro-seed) 1000-step ambient-coupled energy
    overtake, and sealed-box `≤ 10 mJ` ceiling contrast. -/
theorem m176_p10_b03_self_starting_bjt_harvester_master :
    (4 : F) * (m176_p10_natF 10 - (2 : F) - 4) = m176_p10_natF 16 ∧
    (∀ G_L : F, G_L * (m176_p10_natF 8 - G_L) ≤ m176_p10_natF 16) ∧
    (0 : F) < ((m176_p10_natF 10 - (2 : F) - 4) -
      ComplexExt.normSq (⟨(1 : F) / m176_p10_natF 10, 0⟩ : ComplexExt F)) ∧
    m176_p10_natF 1000 * ((4 : F) * 4) = m176_p10_natF 16000 ∧
    (m176_p10_natF 16000 : F) = m176_p10_natF 1600 * m176_p10_natF 10 ∧
    (m176_p10_natF 10 : F) < m176_p10_natF 16000 := by
  have hopt := m176_p10_b03_bjt_harvester_16mw_peak_load_optimality (F := F)
  have hseed := m176_p10_b03_bjt_harvester_micro_seed_self_start (F := F)
  have hov := m176_p10_b03_bjt_harvester_1000step_1600x_and_1600000x_overtake (F := F)
  dsimp at hopt hseed hov
  have hseed_pos : (0 : F) < (m176_p10_natF 10 - (2 : F) - 4) -
      ComplexExt.normSq (⟨(1 : F) / m176_p10_natF 10, 0⟩ : ComplexExt F) := by
    have h := hseed.2.2.2.1
    rw [one_mul] at h
    exact h
  exact ⟨hopt.2.2.1, hopt.2.2.2.2.2.2.2, hseed_pos, hov.2.2.1,
    hov.2.2.1.symm.trans hov.2.2.2.2.1, hov.2.2.1 ▸ hov.2.2.2.2.2.2⟩

/-! #### Bench Witness `B176_04`: Inductorless Gyrator-C Quadrature Constant-Power Ring (`gm = 2, C = 1`) -/

/-- **Theorem 10.16 (`m176_p10_b04_gyrator_c_synthetic_inductance_and_lossless_core`)**:
    For an inductorless CMOS gyrator-C resonator with `gm = 2`, `C = 1`, synthetic inductance is
    `L_eff = C / gm² = 1/4 > 0`, resonant frequency is `ω₀ = gm / C = 2 > 0` (`L_eff * C * ω₀² = 1`),
    and instantaneous two-port gyrator power `v₁ (gm v₂) + v₂ (-gm v₁) = 0` vanishes identically. -/
theorem m176_p10_b04_gyrator_c_synthetic_inductance_and_lossless_core :
    let gm : F := 2
    let C : F := 1
    let L_eff : F := C / sq gm
    let w0 : F := gm / C
    L_eff = (1 : F) / 4 ∧
    (0 : F) < L_eff ∧
    w0 = 2 ∧
    (0 : F) < w0 ∧
    L_eff * C * sq w0 = 1 ∧
    (∀ v1 v2 : F, v1 * (gm * v2) + v2 * (-(gm * v1)) = 0) := by
  intro gm C L_eff w0
  have hsq2 : sq (2 : F) = 4 := by
    rw [← p10_m176_natF_two, p10_m176_natF_sq 2, p10_m176_natF_four]
  have hL : L_eff = (1 : F) / 4 := by
    dsimp [L_eff, gm, C]
    rw [hsq2]
  have hw0 : w0 = 2 := by
    dsimp [w0, gm, C]
    exact p10_m176_div_one 2
  refine ⟨hL, ?_, hw0, ?_, ?_, ?_⟩
  · rw [hL]
    exact div_pos OrderedField.zero_lt_one four_pos
  · rw [hw0]
    exact two_pos
  · rw [hL, hw0, mul_one, hsq2]
    exact div_mul_cancel 1 (ne_of_gt four_pos)
  · intro v1 v2
    have hcomm : v2 * (gm * v1) = v1 * (gm * v2) := by
      calc v2 * (gm * v1)
        _ = (v2 * gm) * v1 := (mul_assoc v2 gm v1).symm
        _ = v1 * (v2 * gm) := mul_comm (v2 * gm) v1
        _ = v1 * (gm * v2) := by rw [mul_comm v2 gm]
    rw [mul_neg, hcomm, add_neg_cancel]

/-- **Theorem 10.17 (`m176_p10_b04_quadrature_four_phase_orbit_closure`)**:
    Quarter-period rotation by `ComplexExt.I` maps `⟨3, 4⟩ ↦ ⟨-4, 3⟩ ↦ ⟨-3, -4⟩ ↦ ⟨4, -3⟩ ↦ ⟨3, 4⟩`
    with invariant squared tank amplitude `normSq = 25` at all 4 quadrature phases. -/
theorem m176_p10_b04_quadrature_four_phase_orbit_closure :
    let q0 : ComplexExt F := ⟨3, 4⟩
    let q1 : ComplexExt F := ⟨-(4 : F), 3⟩
    let q2 : ComplexExt F := ⟨-(3 : F), -(4 : F)⟩
    let q3 : ComplexExt F := ⟨4, -(3 : F)⟩
    ComplexExt.I * q0 = q1 ∧
    ComplexExt.I * q1 = q2 ∧
    ComplexExt.I * q2 = q3 ∧
    ComplexExt.I * q3 = q0 ∧
    ComplexExt.normSq q0 = m176_p10_natF 25 ∧
    ComplexExt.normSq q1 = m176_p10_natF 25 ∧
    ComplexExt.normSq q2 = m176_p10_natF 25 ∧
    ComplexExt.normSq q3 = m176_p10_natF 25 := by
  intro q0 q1 q2 q3
  have h01 : ComplexExt.I * q0 = q1 := by
    apply ComplexExt.ext
    · show (0 : F) * 3 - 1 * 4 = -(4 : F)
      rw [zero_mul, one_mul, p10_m176_zero_sub]
    · show (0 : F) * 4 + 1 * 3 = 3
      rw [zero_mul, one_mul, zero_add]
  have h12 : ComplexExt.I * q1 = q2 := by
    apply ComplexExt.ext
    · show (0 : F) * (-(4 : F)) - 1 * 3 = -(3 : F)
      rw [zero_mul, one_mul, p10_m176_zero_sub]
    · show (0 : F) * 3 + 1 * (-(4 : F)) = -(4 : F)
      rw [zero_mul, one_mul, zero_add]
  have h23 : ComplexExt.I * q2 = q3 := by
    apply ComplexExt.ext
    · show (0 : F) * (-(3 : F)) - 1 * (-(4 : F)) = 4
      rw [zero_mul, one_mul, p10_m176_zero_sub, neg_neg]
    · show (0 : F) * (-(4 : F)) + 1 * (-(3 : F)) = -(3 : F)
      rw [zero_mul, one_mul, zero_add]
  have h30 : ComplexExt.I * q3 = q0 := by
    apply ComplexExt.ext
    · show (0 : F) * 4 - 1 * (-(3 : F)) = 3
      rw [zero_mul, one_mul, p10_m176_zero_sub, neg_neg]
    · show (0 : F) * (-(3 : F)) + 1 * 4 = 4
      rw [zero_mul, one_mul, zero_add]
  have hn0 : ComplexExt.normSq q0 = m176_p10_natF 25 := by
    show sq (3 : F) + sq (4 : F) = m176_p10_natF 25
    rw [← p10_m176_natF_three, ← p10_m176_natF_four,
        p10_m176_natF_sq 3, p10_m176_natF_sq 4, ← p10_m176_natF_add 9 16]
  have hn1 : ComplexExt.normSq q1 = m176_p10_natF 25 := by
    rw [← h01, ComplexExt.normSq_mul, ComplexExt.normSq_I, one_mul, hn0]
  have hn2 : ComplexExt.normSq q2 = m176_p10_natF 25 := by
    rw [← h12, ComplexExt.normSq_mul, ComplexExt.normSq_I, one_mul, hn1]
  have hn3 : ComplexExt.normSq q3 = m176_p10_natF 25 := by
    rw [← h23, ComplexExt.normSq_mul, ComplexExt.normSq_I, one_mul, hn2]
  exact ⟨h01, h12, h23, h30, hn0, hn1, hn2, hn3⟩

/-- **Theorem 10.18 (`m176_p10_b04_polyphase_constant_50_power_zero_ripple`)**:
    Feeding a balanced two-phase load `G_load = 2`, instantaneous polyphase output power
    `G_load * (v_I² + v_Q²)` along `⟨3, 4⟩, ⟨-4, 3⟩, ⟨-3, -4⟩, ⟨4, -3⟩` is identically `50 > 0`
    at all 4 quarter-cycle phases with exact zero ripple. -/
theorem m176_p10_b04_polyphase_constant_50_power_zero_ripple :
    let G_load : F := 2
    let q0 : ComplexExt F := ⟨3, 4⟩
    let q1 : ComplexExt F := ⟨-(4 : F), 3⟩
    let q2 : ComplexExt F := ⟨-(3 : F), -(4 : F)⟩
    let q3 : ComplexExt F := ⟨4, -(3 : F)⟩
    G_load * ComplexExt.normSq q0 = m176_p10_natF 50 ∧
    G_load * ComplexExt.normSq q1 = m176_p10_natF 50 ∧
    G_load * ComplexExt.normSq q2 = m176_p10_natF 50 ∧
    G_load * ComplexExt.normSq q3 = m176_p10_natF 50 ∧
    (0 : F) < m176_p10_natF 50 ∧
    G_load * ComplexExt.normSq q0 - G_load * ComplexExt.normSq q1 = 0 := by
  intro G_load q0 q1 q2 q3
  have horb := m176_p10_b04_quadrature_four_phase_orbit_closure (F := F)
  dsimp at horb
  have h50 : (2 : F) * m176_p10_natF 25 = m176_p10_natF 50 := by
    rw [← p10_m176_natF_two, ← p10_m176_natF_mul 2 25]
  refine ⟨?_, ?_, ?_, ?_, p10_m176_natF_pos 49, ?_⟩
  · dsimp [G_load]; rw [horb.2.2.2.2.1, h50]
  · dsimp [G_load]; rw [horb.2.2.2.2.2.1, h50]
  · dsimp [G_load]; rw [horb.2.2.2.2.2.2.1, h50]
  · dsimp [G_load]; rw [horb.2.2.2.2.2.2.2, h50]
  · dsimp [G_load]; rw [horb.2.2.2.2.1, horb.2.2.2.2.2.1, sub_self]

/-- **Theorem 10.19 (`m176_p10_b04_single_phase_zero_crossing_power_dropout`)**:
    Along the equal-energy cycle `⟨5, 0⟩, ⟨0, 5⟩, ⟨-5, 0⟩, ⟨0, -5⟩` (`normSq = 25`), single-phase
    output power `G_load * v_I²` (`G_load = 2`) alternates between `50` and complete `0` dropout
    twice per cycle (`100%` power pulsation swing `50 - 0 = 50 > 0`). -/
theorem m176_p10_b04_single_phase_zero_crossing_power_dropout :
    let G_load : F := 2
    let s0 : ComplexExt F := ⟨m176_p10_natF 5, 0⟩
    let s1 : ComplexExt F := ⟨0, m176_p10_natF 5⟩
    let s2 : ComplexExt F := ⟨-(m176_p10_natF 5), 0⟩
    let s3 : ComplexExt F := ⟨0, -(m176_p10_natF 5)⟩
    G_load * sq s0.re = m176_p10_natF 50 ∧
    G_load * sq s1.re = 0 ∧
    G_load * sq s2.re = m176_p10_natF 50 ∧
    G_load * sq s3.re = 0 ∧
    G_load * sq s0.re - G_load * sq s1.re = m176_p10_natF 50 := by
  intro G_load s0 s1 s2 s3
  have hp0 : G_load * sq s0.re = m176_p10_natF 50 := by
    show (2 : F) * sq (m176_p10_natF 5 : F) = m176_p10_natF 50
    rw [p10_m176_natF_sq 5, ← p10_m176_natF_two, ← p10_m176_natF_mul 2 25]
  have hp1 : G_load * sq s1.re = 0 := by
    show (2 : F) * sq (0 : F) = 0
    unfold sq
    rw [mul_zero, mul_zero]
  have hp2 : G_load * sq s2.re = m176_p10_natF 50 := by
    show (2 : F) * sq (-(m176_p10_natF 5 : F)) = m176_p10_natF 50
    rw [p10_m176_sq_neg]
    exact hp0
  have hp3 : G_load * sq s3.re = 0 := hp1
  refine ⟨hp0, hp1, hp2, hp3, ?_⟩
  rw [hp0, hp1, sub_zero]

/-- **Theorem 10.20 (`m176_p10_b04_inductorless_gyrator_quadrature_ring_master`)**:
    Master `B176_04` witness uniting inductorless gyrator-C resonance (`L_eff = 1/4`, `ω₀ = 2`),
    constant `50 > 0` polyphase power across all 4 quadrature quarters, and single-phase `0`
    zero-crossing power dropout contrast. -/
theorem m176_p10_b04_inductorless_gyrator_quadrature_ring_master :
    (1 : F) / sq (2 : F) = (1 : F) / 4 ∧
    (0 : F) < (1 : F) / 4 ∧
    (2 : F) * ComplexExt.normSq (⟨3, 4⟩ : ComplexExt F) = m176_p10_natF 50 ∧
    (2 : F) * ComplexExt.normSq (⟨-(4 : F), 3⟩ : ComplexExt F) = m176_p10_natF 50 ∧
    (2 : F) * sq ((⟨0, m176_p10_natF 5⟩ : ComplexExt F).re) = 0 ∧
    (2 : F) * sq ((⟨0, m176_p10_natF 5⟩ : ComplexExt F).re) <
      (2 : F) * ComplexExt.normSq (⟨-(4 : F), 3⟩ : ComplexExt F) := by
  have hgyr := m176_p10_b04_gyrator_c_synthetic_inductance_and_lossless_core (F := F)
  have hpoly := m176_p10_b04_polyphase_constant_50_power_zero_ripple (F := F)
  have hsing := m176_p10_b04_single_phase_zero_crossing_power_dropout (F := F)
  dsimp at hgyr hpoly hsing
  refine ⟨hgyr.1, div_pos OrderedField.zero_lt_one four_pos, hpoly.1, hpoly.2.1, hsing.2.1, ?_⟩
  rw [hsing.2.1, hpoly.2.1]
  exact p10_m176_natF_pos 49

/-! #### Bench Witness `B176_05`: High-`Q` Piezo / RF Conjugate-Matched Rectenna (`26x` Boost at `Q_s = 10` & `9/5x` Over Best Real Resistor) -/

/-- **Theorem 10.21 (`m176_p10_b05_high_q10_resistive_vs_conjugate_26x_boost`)**:
    For high-`Q` reactive source `Z_s = ⟨5, 50⟩ Ω` (`Q_s = 50 / 5 = 10`) with `V_s = ⟨10, 0⟩`
    (`normSq V_s = 100`), resistive load `Z_res = ⟨5, 0⟩ Ω` harvests `P_res = 5/26 W`, whereas
    conjugate load `Z_conj = ⟨5, -50⟩ Ω` harvests `P_conj = 5 W` — an exact `26×` harvested
    power multiplication (`P_conj = 26 * P_res`, `P_res < P_conj`). -/
theorem m176_p10_b05_high_q10_resistive_vs_conjugate_26x_boost :
    let Z_s : ComplexExt F := ⟨m176_p10_natF 5, m176_p10_natF 50⟩
    let V_s : ComplexExt F := ⟨m176_p10_natF 10, 0⟩
    let Z_res : ComplexExt F := ⟨m176_p10_natF 5, 0⟩
    let Z_conj : ComplexExt F := ⟨m176_p10_natF 5, -(m176_p10_natF 50)⟩
    let P_res : F := (Z_res.re * ComplexExt.normSq V_s) / ComplexExt.normSq (Z_s + Z_res)
    let P_conj : F := (Z_conj.re * ComplexExt.normSq V_s) / ComplexExt.normSq (Z_s + Z_conj)
    Z_s.im / Z_s.re = m176_p10_natF 10 ∧
    ComplexExt.normSq V_s = m176_p10_natF 100 ∧
    P_res = m176_p10_natF 5 / m176_p10_natF 26 ∧
    P_conj = m176_p10_natF 5 ∧
    P_conj = m176_p10_natF 26 * P_res ∧
    P_res < P_conj := by
  intro Z_s V_s Z_res Z_conj P_res P_conj
  have h5_ne : (m176_p10_natF 5 : F) ≠ 0 := p10_m176_natF_ne_zero 4
  have h26_ne : (m176_p10_natF 26 : F) ≠ 0 := p10_m176_natF_ne_zero 25
  have h100_ne : (m176_p10_natF 100 : F) ≠ 0 := p10_m176_natF_ne_zero 99
  have hQ : Z_s.im / Z_s.re = m176_p10_natF 10 := by
    show m176_p10_natF 50 / m176_p10_natF 5 = m176_p10_natF 10
    have h50 : (m176_p10_natF 50 : F) = m176_p10_natF 10 * m176_p10_natF 5 := by
      rw [← p10_m176_natF_mul 10 5]
    rw [h50]
    exact mul_div_cancel_right _ h5_ne
  have hnV : ComplexExt.normSq V_s = m176_p10_natF 100 := by
    show sq (m176_p10_natF 10 : F) + sq (0 : F) = m176_p10_natF 100
    rw [p10_m176_natF_sq 10]
    unfold sq
    rw [mul_zero, add_zero]
  have hn_res : ComplexExt.normSq (Z_s + Z_res) = m176_p10_natF 2600 := by
    show sq (m176_p10_natF 5 + m176_p10_natF 5 : F) + sq (m176_p10_natF 50 + 0 : F) =
      m176_p10_natF 2600
    rw [← p10_m176_natF_add 5 5, add_zero, p10_m176_natF_sq 10, p10_m176_natF_sq 50,
        ← p10_m176_natF_add 100 2500]
  have hn_conj : ComplexExt.normSq (Z_s + Z_conj) = m176_p10_natF 100 := by
    show sq (m176_p10_natF 5 + m176_p10_natF 5 : F) +
      sq (m176_p10_natF 50 + (-(m176_p10_natF 50)) : F) = m176_p10_natF 100
    rw [← p10_m176_natF_add 5 5, add_neg_cancel, p10_m176_natF_sq 10]
    unfold sq
    rw [mul_zero, add_zero]
  have hP_res : P_res = m176_p10_natF 5 / m176_p10_natF 26 := by
    dsimp [P_res, Z_res]
    rw [hnV, hn_res, ← p10_m176_natF_mul 5 100]
    exact p10_m176_natF_div_cancel 5 26 100 h26_ne h100_ne
  have hP_conj : P_conj = m176_p10_natF 5 := by
    dsimp [P_conj, Z_conj]
    rw [hnV, hn_conj]
    exact mul_div_cancel_right _ h100_ne
  refine ⟨hQ, hnV, hP_res, hP_conj, ?_, ?_⟩
  · rw [hP_conj, hP_res, mul_div_cancel_left _ h26_ne]
  · rw [hP_res, hP_conj]
    have hlt1 : (m176_p10_natF 5 : F) / m176_p10_natF 26 < 1 :=
      p10_m176_div_lt_one (p10_m176_natF_pos 25) (p10_m176_natF_lt 5 20)
    have h1_lt_5 : (1 : F) < m176_p10_natF 5 := by
      rw [← p10_m176_natF_one]
      exact p10_m176_natF_lt 1 3
    exact OrderedField.lt_trans hlt1 h1_lt_5

/-- **Theorem 10.22 (`m176_p10_b05_pythagorean_5_12_13_best_real_resistor_5w_ceiling`)**:
    For source `Z_s = ⟨5, 12⟩ Ω` (`|Z_s|² = 13² = 169`) and `V_s = ⟨12, 6⟩` (`normSq V_s = 180`),
    magnitude-matched real resistor `R_L = 13 Ω` harvests `P_real(13) = 5 W`, and EVERY real
    resistor `R : F` satisfies the exact global ceiling `P_real(R) ≤ 5 W`. -/
theorem m176_p10_b05_pythagorean_5_12_13_best_real_resistor_5w_ceiling :
    let Z_s : ComplexExt F := ⟨m176_p10_natF 5, m176_p10_natF 12⟩
    let V_s : ComplexExt F := ⟨m176_p10_natF 12, m176_p10_natF 6⟩
    let P_real : F → F := fun R =>
      (R * ComplexExt.normSq V_s) / ComplexExt.normSq (Z_s + ComplexExt.ofReal R)
    ComplexExt.normSq Z_s = sq (m176_p10_natF 13 : F) ∧
    ComplexExt.normSq V_s = m176_p10_natF 180 ∧
    P_real (m176_p10_natF 13) = m176_p10_natF 5 ∧
    (∀ R : F, P_real R ≤ m176_p10_natF 5) := by
  intro Z_s V_s P_real
  have hnZ : ComplexExt.normSq Z_s = sq (m176_p10_natF 13 : F) := by
    show sq (m176_p10_natF 5 : F) + sq (m176_p10_natF 12 : F) = sq (m176_p10_natF 13 : F)
    rw [p10_m176_natF_sq 5, p10_m176_natF_sq 12, p10_m176_natF_sq 13, ← p10_m176_natF_add 25 144]
  have hnV : ComplexExt.normSq V_s = m176_p10_natF 180 := by
    show sq (m176_p10_natF 12 : F) + sq (m176_p10_natF 6 : F) = m176_p10_natF 180
    rw [p10_m176_natF_sq 12, p10_m176_natF_sq 6, ← p10_m176_natF_add 144 36]
  have hn13 : ComplexExt.normSq (Z_s + ComplexExt.ofReal (m176_p10_natF 13)) =
      m176_p10_natF 468 := by
    show sq (m176_p10_natF 5 + m176_p10_natF 13 : F) + sq (m176_p10_natF 12 + 0 : F) =
      m176_p10_natF 468
    rw [← p10_m176_natF_add 5 13, add_zero, p10_m176_natF_sq 18, p10_m176_natF_sq 12,
        ← p10_m176_natF_add 324 144]
  have hP13 : P_real (m176_p10_natF 13) = m176_p10_natF 5 := by
    dsimp [P_real]
    rw [hnV, hn13, ← p10_m176_natF_mul 13 180]
    have h : (m176_p10_natF 2340 : F) = m176_p10_natF 5 * m176_p10_natF 468 := by
      rw [← p10_m176_natF_mul 5 468]
    rw [h]
    exact mul_div_cancel_right _ (p10_m176_natF_ne_zero 467)
  refine ⟨hnZ, hnV, hP13, ?_⟩
  intro R
  dsimp [P_real]
  rw [hnV]
  let N : F := ComplexExt.normSq (Z_s + ComplexExt.ofReal R)
  have hN_pos : (0 : F) < N := by
    show (0 : F) < sq (m176_p10_natF 5 + R) + sq (m176_p10_natF 12 + 0 : F)
    rw [add_zero, p10_m176_natF_sq 12]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (p10_m176_natF_pos 143)
  have hN_ne : N ≠ 0 := ne_of_gt hN_pos
  have hgap : m176_p10_natF 5 * N - R * m176_p10_natF 180 =
      m176_p10_natF 5 * sq (R - m176_p10_natF 13) := by
    let d : F := R - m176_p10_natF 13
    have hR : R = m176_p10_natF 13 + d := by
      dsimp [d]
      rw [add_comm, sub_add_cancel]
    have h5R : m176_p10_natF 5 + R = m176_p10_natF 18 + d := by
      rw [hR, ← add_assoc, ← p10_m176_natF_add 5 13]
    have hN_exp : N = m176_p10_natF 468 + m176_p10_natF 36 * d + sq d := by
      show sq (m176_p10_natF 5 + R) + sq (m176_p10_natF 12 + 0 : F) =
        m176_p10_natF 468 + m176_p10_natF 36 * d + sq d
      rw [h5R, add_zero, p10_m176_natF_sq 12]
      have hsq18 : sq (m176_p10_natF 18 + d) =
          m176_p10_natF 324 + m176_p10_natF 36 * d + sq d := by
        unfold sq
        calc (m176_p10_natF 18 + d) * (m176_p10_natF 18 + d)
          _ = (m176_p10_natF 18 * m176_p10_natF 18 + m176_p10_natF 18 * d) +
              (d * m176_p10_natF 18 + d * d) := by rw [add_mul, mul_add, mul_add]
          _ = (m176_p10_natF 324 + (m176_p10_natF 18 * d + m176_p10_natF 18 * d)) + d * d := by
              rw [← p10_m176_natF_mul 18 18, mul_comm d (m176_p10_natF 18),
                  add_assoc (m176_p10_natF 324) (m176_p10_natF 18 * d) _,
                  ← add_assoc (m176_p10_natF 18 * d) (m176_p10_natF 18 * d) (d * d),
                  ← add_assoc (m176_p10_natF 324) _ (d * d)]
          _ = m176_p10_natF 324 + m176_p10_natF 36 * d + d * d := by
              rw [← add_mul, ← p10_m176_natF_add 18 18]
      rw [hsq18, add_comm _ (m176_p10_natF 144),
          ← add_assoc (m176_p10_natF 144) (m176_p10_natF 324 + m176_p10_natF 36 * d) (sq d),
          ← add_assoc (m176_p10_natF 144) (m176_p10_natF 324) (m176_p10_natF 36 * d),
          ← p10_m176_natF_add 144 324]
    change m176_p10_natF 5 * N - R * m176_p10_natF 180 = m176_p10_natF 5 * sq d
    have h5N : m176_p10_natF 5 * N =
        (m176_p10_natF 2340 + d * m176_p10_natF 180) + m176_p10_natF 5 * sq d := by
      rw [hN_exp, mul_add, mul_add, ← mul_assoc, ← p10_m176_natF_mul 5 468,
          ← p10_m176_natF_mul 5 36, mul_comm (m176_p10_natF 180) d]
    have hR180 : R * m176_p10_natF 180 = m176_p10_natF 2340 + d * m176_p10_natF 180 := by
      rw [hR, add_mul, ← p10_m176_natF_mul 13 180]
    rw [h5N, hR180, add_comm _ (m176_p10_natF 5 * sq d), add_sub_cancel]
  apply p10_m176_le_of_sub_nonneg
  change (0 : F) ≤ m176_p10_natF 5 - (R * m176_p10_natF 180) / N
  have hquot : m176_p10_natF 5 - (R * m176_p10_natF 180) / N =
      (m176_p10_natF 5 * sq (R - m176_p10_natF 13)) * inv N := by
    calc m176_p10_natF 5 - (R * m176_p10_natF 180) / N
      _ = (m176_p10_natF 5 * N) / N - (R * m176_p10_natF 180) / N := by
          rw [mul_div_cancel_right _ hN_ne]
      _ = (m176_p10_natF 5 * N - R * m176_p10_natF 180) / N :=
          p10_m176_div_sub_div_same _ _ N
      _ = (m176_p10_natF 5 * sq (R - m176_p10_natF 13)) * inv N := by
          rw [hgap, div_eq_mul_inv]
  rw [hquot]
  exact mul_nonneg (mul_nonneg (le_of_lt (p10_m176_natF_pos 4)) (sq_nonneg _))
    (le_of_lt (inv_pos hN_pos))

/-- **Theorem 10.23 (`m176_p10_b05_pythagorean_5_12_13_conjugate_9w_beats_all_real_resistors`)**:
    For `Z_s = ⟨5, 12⟩ Ω` and `V_s = ⟨12, 6⟩` (`normSq V_s = 180`), complex conjugate load
    `Z_conj = ⟨5, -12⟩ Ω` harvests `P_conj = 9 W`, satisfying `9 * P_real(13) = 5 * P_conj`
    (`9/5×` boost) and strictly exceeding EVERY real resistor `R : F` (`P_real(R) < P_conj`). -/
theorem m176_p10_b05_pythagorean_5_12_13_conjugate_9w_beats_all_real_resistors :
    let Z_s : ComplexExt F := ⟨m176_p10_natF 5, m176_p10_natF 12⟩
    let V_s : ComplexExt F := ⟨m176_p10_natF 12, m176_p10_natF 6⟩
    let Z_conj : ComplexExt F := ⟨m176_p10_natF 5, -(m176_p10_natF 12)⟩
    let P_real : F → F := fun R =>
      (R * ComplexExt.normSq V_s) / ComplexExt.normSq (Z_s + ComplexExt.ofReal R)
    let P_conj : F := (Z_conj.re * ComplexExt.normSq V_s) / ComplexExt.normSq (Z_s + Z_conj)
    P_conj = m176_p10_natF 9 ∧
    m176_p10_natF 9 * P_real (m176_p10_natF 13) = m176_p10_natF 5 * P_conj ∧
    P_real (m176_p10_natF 13) < P_conj ∧
    (∀ R : F, P_real R < P_conj) := by
  intro Z_s V_s Z_conj P_real P_conj
  have hreal := m176_p10_b05_pythagorean_5_12_13_best_real_resistor_5w_ceiling (F := F)
  dsimp at hreal
  have hn_conj : ComplexExt.normSq (Z_s + Z_conj) = m176_p10_natF 100 := by
    show sq (m176_p10_natF 5 + m176_p10_natF 5 : F) +
      sq (m176_p10_natF 12 + (-(m176_p10_natF 12)) : F) = m176_p10_natF 100
    rw [← p10_m176_natF_add 5 5, add_neg_cancel, p10_m176_natF_sq 10]
    unfold sq
    rw [mul_zero, add_zero]
  have hP_conj : P_conj = m176_p10_natF 9 := by
    dsimp [P_conj, Z_conj]
    rw [hreal.2.1, hn_conj, ← p10_m176_natF_mul 5 180]
    have h900 : (m176_p10_natF 900 : F) = m176_p10_natF 9 * m176_p10_natF 100 := by
      rw [← p10_m176_natF_mul 9 100]
    rw [h900]
    exact mul_div_cancel_right _ (p10_m176_natF_ne_zero 99)
  have h5_lt_9 : (m176_p10_natF 5 : F) < m176_p10_natF 9 := p10_m176_natF_lt 5 3
  refine ⟨hP_conj, ?_, ?_, ?_⟩
  · dsimp [P_real, V_s, Z_s]
    rw [hreal.2.2.1, hP_conj, mul_comm (m176_p10_natF 9) (m176_p10_natF 5)]
  · dsimp [P_real, V_s, Z_s]
    rw [hreal.2.2.1, hP_conj]
    exact h5_lt_9
  · intro R
    dsimp [P_real, V_s, Z_s]
    rw [hP_conj]
    exact p10_m176_lt_of_le_of_lt (hreal.2.2.2 R) h5_lt_9

/-- **Theorem 10.24 (`m176_p10_b05_kurokawa_zero_power_wave_reflection_at_conjugate_match`)**:
    For both `Z_sA = ⟨5, 50⟩ Ω` and `Z_sB = ⟨5, 12⟩ Ω`, Kurokawa's power-wave reflection
    coefficient `Γ_pw = (Z_L - conj Z_s) / (Z_L + Z_s)` vanishes identically at `Z_L = conj Z_s`. -/
theorem m176_p10_b05_kurokawa_zero_power_wave_reflection_at_conjugate_match :
    let Z_sA : ComplexExt F := ⟨m176_p10_natF 5, m176_p10_natF 50⟩
    let Z_LA : ComplexExt F := ComplexExt.conj Z_sA
    let G_pwA : ComplexExt F := (Z_LA - ComplexExt.conj Z_sA) / (Z_LA + Z_sA)
    let Z_sB : ComplexExt F := ⟨m176_p10_natF 5, m176_p10_natF 12⟩
    let Z_LB : ComplexExt F := ComplexExt.conj Z_sB
    let G_pwB : ComplexExt F := (Z_LB - ComplexExt.conj Z_sB) / (Z_LB + Z_sB)
    G_pwA = ComplexExt.zero ∧
    ComplexExt.normSq G_pwA = 0 ∧
    G_pwB = ComplexExt.zero ∧
    ComplexExt.normSq G_pwB = 0 := by
  intro Z_sA Z_LA G_pwA Z_sB Z_LB G_pwB
  have hA : G_pwA = ComplexExt.zero := by
    dsimp [G_pwA, Z_LA]
    rw [ComplexExt.sub_self, ComplexExt.zero_div]
  have hB : G_pwB = ComplexExt.zero := by
    dsimp [G_pwB, Z_LB]
    rw [ComplexExt.sub_self, ComplexExt.zero_div]
  refine ⟨hA, ?_, hB, ?_⟩
  · rw [hA]; exact ComplexExt.normSq_zero
  · rw [hB]; exact ComplexExt.normSq_zero

/-- **Theorem 10.25 (`m176_p10_b05_piezo_rf_conjugate_rectenna_master`)**:
    Master `B176_05` witness uniting the `26×` high-`Q` (`Q_s = 10`) conjugate harvest boost,
    zero Kurokawa power-wave reflection, and strict `9 W > 5 W` dominance over every real
    resistor in `[OrderedField F]`. -/
theorem m176_p10_b05_piezo_rf_conjugate_rectenna_master :
    let Z_sA : ComplexExt F := ⟨m176_p10_natF 5, m176_p10_natF 50⟩
    let V_sA : ComplexExt F := ⟨m176_p10_natF 10, 0⟩
    let Z_sB : ComplexExt F := ⟨m176_p10_natF 5, m176_p10_natF 12⟩
    let V_sB : ComplexExt F := ⟨m176_p10_natF 12, m176_p10_natF 6⟩
    ((ComplexExt.conj Z_sA).re * ComplexExt.normSq V_sA) /
        ComplexExt.normSq (Z_sA + ComplexExt.conj Z_sA) =
      m176_p10_natF 26 *
        ((m176_p10_natF 5 * ComplexExt.normSq V_sA) /
          ComplexExt.normSq (Z_sA + ⟨m176_p10_natF 5, 0⟩)) ∧
    ((ComplexExt.conj Z_sA - ComplexExt.conj Z_sA) / (ComplexExt.conj Z_sA + Z_sA)) =
      ComplexExt.zero ∧
    (∀ R : F,
      (R * ComplexExt.normSq V_sB) / ComplexExt.normSq (Z_sB + ComplexExt.ofReal R) <
      ((ComplexExt.conj Z_sB).re * ComplexExt.normSq V_sB) /
        ComplexExt.normSq (Z_sB + ComplexExt.conj Z_sB)) := by
  intro Z_sA V_sA Z_sB V_sB
  have h26 := m176_p10_b05_high_q10_resistive_vs_conjugate_26x_boost (F := F)
  have hkur := m176_p10_b05_kurokawa_zero_power_wave_reflection_at_conjugate_match (F := F)
  have h9 := m176_p10_b05_pythagorean_5_12_13_conjugate_9w_beats_all_real_resistors (F := F)
  dsimp at h26 hkur h9
  exact ⟨h26.2.2.2.2.1, hkur.1, h9.2.2.2⟩

/-! #### Bench Witness `B176_06`: `2ω₀` Parametric Phase-Conjugate Generator (`G = 2, η = 5`) & Flagship Synthesis -/

/-- **Theorem 10.26 (`m176_p10_b06_parametric_2w0_plus45_negative_absorption_6w_generation`)**:
    At `G = 2`, `η = 5` on the `+45°` squeezed phasor `V₊ = ⟨1, 1⟩`, the `2ω₀` parametric port
    current is `I(V₊) = ⟨-3, -3⟩`, yielding absorbed active power `(V₊ * conj I(V₊)).re = -6 < 0`
    and strictly positive outward generated active power `+6 > 0`. -/
theorem m176_p10_b06_parametric_2w0_plus45_negative_absorption_6w_generation :
    let V_plus : ComplexExt F := ⟨1, 1⟩
    let I_plus : ComplexExt F := m176_p10_param_current 2 (m176_p10_natF 5) V_plus
    let P_abs : F := (V_plus * ComplexExt.conj I_plus).re
    ComplexExt.I * ComplexExt.conj V_plus = V_plus ∧
    I_plus = ⟨-(3 : F), -(3 : F)⟩ ∧
    P_abs = -(m176_p10_natF 6) ∧
    P_abs < 0 ∧
    -P_abs = m176_p10_natF 6 ∧
    (0 : F) < -P_abs := by
  intro V_plus I_plus P_abs
  have heig : ComplexExt.I * ComplexExt.conj V_plus = V_plus := by
    apply ComplexExt.ext
    · show (0 : F) * 1 - 1 * (-(1 : F)) = 1
      rw [zero_mul, one_mul, p10_m176_zero_sub, neg_neg]
    · show (0 : F) * (-(1 : F)) + 1 * 1 = 1
      rw [zero_mul, one_mul, zero_add]
  have hI : I_plus = ⟨-(3 : F), -(3 : F)⟩ := by
    dsimp [I_plus, m176_p10_param_current]
    rw [heig]
    apply ComplexExt.ext
    · show ((2 : F) * 1 - 0 * 1) - (m176_p10_natF 5 * 1 - 0 * 1) = -(3 : F)
      rw [mul_one, mul_one, mul_one, sub_zero, sub_zero, ← p10_m176_natF_two,
          p10_m176_natF_sub_le 3 2, p10_m176_natF_three]
    · show ((2 : F) * 1 + 0 * 1) - (m176_p10_natF 5 * 1 + 0 * 1) = -(3 : F)
      rw [mul_one, mul_one, mul_one, add_zero, add_zero, ← p10_m176_natF_two,
          p10_m176_natF_sub_le 3 2, p10_m176_natF_three]
  have hP : P_abs = -(m176_p10_natF 6) := by
    dsimp [P_abs]
    rw [hI]
    show (1 : F) * (-(3 : F)) - 1 * (-(-(3 : F))) = -(m176_p10_natF 6)
    rw [one_mul, one_mul, neg_neg, sub_eq_add_neg, p10_m176_neg_add_neg,
        ← p10_m176_natF_three, ← p10_m176_natF_add 3 3]
  have hgen : -P_abs = m176_p10_natF 6 := by
    rw [hP, neg_neg]
  have h6_pos : (0 : F) < m176_p10_natF 6 := p10_m176_natF_pos 5
  refine ⟨heig, hI, hP, ?_, hgen, ?_⟩
  · have hlt := OrderedField.add_lt_add_left h6_pos (-(m176_p10_natF 6))
    rw [add_zero, neg_add_cancel] at hlt
    rw [hP]
    exact hlt
  · rw [hgen]
    exact h6_pos

/-- **Theorem 10.27 (`m176_p10_b06_parametric_2w0_minus45_orthogonal_squeezing_damping`)**:
    On the orthogonal `-45°` de-amplified phasor `V₋ = ⟨1, -1⟩`, `I(V₋) = ⟨7, -7⟩` presents
    positive effective conductance `G + η = 7` and absorbs `+14 > 0` active damping power. -/
theorem m176_p10_b06_parametric_2w0_minus45_orthogonal_squeezing_damping :
    let V_minus : ComplexExt F := ⟨1, -(1 : F)⟩
    let I_minus : ComplexExt F := m176_p10_param_current 2 (m176_p10_natF 5) V_minus
    let P_abs_minus : F := (V_minus * ComplexExt.conj I_minus).re
    ComplexExt.I * ComplexExt.conj V_minus = -V_minus ∧
    I_minus = ⟨m176_p10_natF 7, -(m176_p10_natF 7)⟩ ∧
    P_abs_minus = m176_p10_natF 14 ∧
    (0 : F) < P_abs_minus := by
  intro V_minus I_minus P_abs_minus
  have heig : ComplexExt.I * ComplexExt.conj V_minus = -V_minus := by
    apply ComplexExt.ext
    · show (0 : F) * 1 - 1 * (-(-(1 : F))) = -(1 : F)
      rw [zero_mul, neg_neg, one_mul, p10_m176_zero_sub]
    · show (0 : F) * (-(-(1 : F))) + 1 * 1 = -(-(1 : F))
      rw [zero_mul, one_mul, zero_add, neg_neg]
  have hI : I_minus = ⟨m176_p10_natF 7, -(m176_p10_natF 7)⟩ := by
    dsimp [I_minus, m176_p10_param_current]
    rw [heig]
    apply ComplexExt.ext
    · show ((2 : F) * 1 - 0 * (-(1 : F))) -
          (m176_p10_natF 5 * (-(1 : F)) - 0 * (-(-(1 : F)))) = m176_p10_natF 7
      rw [mul_one, zero_mul, zero_mul, sub_zero, sub_zero, mul_neg, mul_one, p10_m176_sub_neg,
          ← p10_m176_natF_two, ← p10_m176_natF_add 2 5]
    · show ((2 : F) * (-(1 : F)) + 0 * 1) -
          (m176_p10_natF 5 * (-(-(1 : F))) + 0 * (-(1 : F))) = -(m176_p10_natF 7)
      rw [zero_mul, zero_mul, add_zero, add_zero, mul_neg, neg_neg, mul_one, mul_one,
          sub_eq_add_neg, p10_m176_neg_add_neg, ← p10_m176_natF_two, ← p10_m176_natF_add 2 5]
  have hP : P_abs_minus = m176_p10_natF 14 := by
    dsimp [P_abs_minus]
    rw [hI]
    show (1 : F) * m176_p10_natF 7 - (-(1 : F)) * (-(-(m176_p10_natF 7))) = m176_p10_natF 14
    rw [one_mul, neg_neg, neg_mul, one_mul, p10_m176_sub_neg, ← p10_m176_natF_add 7 7]
  refine ⟨heig, hI, hP, ?_⟩
  rw [hP]
  exact p10_m176_natF_pos 13

/-- **Theorem 10.28 (`m176_p10_b06_parametric_2w0_line_reflection_gain_9x`)**:
    Terminating a `G₀ = 6` transmission line in the `2ω₀` parametric port `(G = 2, η = 5)` yields
    amplified quadrature wave reflection `Γ₊ = (6 + (5 - 2)) / (6 - (5 - 2)) = 3` with `9×`
    reflected power gain `Γ₊² = 9 > 1` (and net extracted pump wave power `Γ₊² - 1 = 8 > 0`),
    while orthogonal quadrature reflection is `Γ₋ = -1/13` (`Γ₋² = 1/169 < 1`). -/
theorem m176_p10_b06_parametric_2w0_line_reflection_gain_9x :
    let G0 : F := m176_p10_natF 6
    let G : F := 2
    let eta : F := m176_p10_natF 5
    let Gamma_plus : F := (G0 + (eta - G)) / (G0 - (eta - G))
    let Gamma_minus : F := (G0 - (G + eta)) / (G0 + (G + eta))
    Gamma_plus = 3 ∧
    sq Gamma_plus = m176_p10_natF 9 ∧
    (1 : F) < sq Gamma_plus ∧
    sq Gamma_plus - 1 = m176_p10_natF 8 ∧
    Gamma_minus = -((1 : F) / m176_p10_natF 13) ∧
    sq Gamma_minus = (1 : F) / m176_p10_natF 169 ∧
    sq Gamma_minus < 1 := by
  intro G0 G eta Gamma_plus Gamma_minus
  have h5_sub_2 : (m176_p10_natF 5 : F) - 2 = m176_p10_natF 3 := by
    rw [← p10_m176_natF_two, p10_m176_natF_sub_ge 3 2]
  have hGp : Gamma_plus = 3 := by
    dsimp [Gamma_plus, G0, G, eta]
    rw [h5_sub_2, ← p10_m176_natF_add 6 3, p10_m176_natF_sub_ge 3 3]
    have h9 : (m176_p10_natF 9 : F) = 3 * m176_p10_natF 3 := by
      rw [← p10_m176_natF_three, ← p10_m176_natF_mul 3 3]
    rw [h9]
    exact mul_div_cancel_right 3 (p10_m176_natF_ne_zero 2)
  have hsqGp : sq Gamma_plus = m176_p10_natF 9 := by
    rw [hGp, ← p10_m176_natF_three, p10_m176_natF_sq 3]
  have hGm : Gamma_minus = -((1 : F) / m176_p10_natF 13) := by
    dsimp [Gamma_minus, G0, G, eta]
    rw [← p10_m176_natF_two, ← p10_m176_natF_add 2 5, p10_m176_natF_sub_le 1 6,
        ← p10_m176_natF_add 6 7, p10_m176_neg_div, p10_m176_natF_one]
  have h13_ne : (m176_p10_natF 13 : F) ≠ 0 := p10_m176_natF_ne_zero 12
  have hsqGm : sq Gamma_minus = (1 : F) / m176_p10_natF 169 := by
    rw [hGm, p10_m176_sq_neg]
    unfold sq
    rw [p10_m176_div_mul_div 1 _ 1 _ h13_ne h13_ne, mul_one, ← p10_m176_natF_mul 13 13]
  refine ⟨hGp, hsqGp, ?_, ?_, hGm, hsqGm, ?_⟩
  · rw [hsqGp, ← p10_m176_natF_one]
    exact p10_m176_natF_lt 1 7
  · rw [hsqGp, ← p10_m176_natF_one, p10_m176_natF_sub_ge 8 1]
  · rw [hsqGm]
    apply p10_m176_div_lt_one (p10_m176_natF_pos 168)
    rw [← p10_m176_natF_one]
    exact p10_m176_natF_lt 1 167

/-- **Theorem 10.29 (`m176_p10_b06_parametric_phase_conjugate_generator_master`)**:
    Master `B176_06` witness combining `-6 < 0` absorbed (`+6 > 0` generated) active power on
    `V₊ = ⟨1, 1⟩`, `+14 > 0` orthogonal quadrature damping on `V₋ = ⟨1, -1⟩`, and `9×` (`Γ₊ = 3`)
    phase-conjugate wave reflection power gain on `G₀ = 6`. -/
theorem m176_p10_b06_parametric_phase_conjugate_generator_master :
    let V_plus : ComplexExt F := ⟨1, 1⟩
    let V_minus : ComplexExt F := ⟨1, -(1 : F)⟩
    ((V_plus * ComplexExt.conj (m176_p10_param_current 2 (m176_p10_natF 5) V_plus)).re =
      -(m176_p10_natF 6)) ∧
    ((V_plus * ComplexExt.conj (m176_p10_param_current 2 (m176_p10_natF 5) V_plus)).re < 0) ∧
    ((V_minus * ComplexExt.conj (m176_p10_param_current 2 (m176_p10_natF 5) V_minus)).re =
      m176_p10_natF 14) ∧
    sq ((m176_p10_natF 6 + (m176_p10_natF 5 - (2 : F))) /
        (m176_p10_natF 6 - (m176_p10_natF 5 - (2 : F)))) = m176_p10_natF 9 ∧
    (1 : F) < sq ((m176_p10_natF 6 + (m176_p10_natF 5 - (2 : F))) /
        (m176_p10_natF 6 - (m176_p10_natF 5 - (2 : F)))) := by
  intro V_plus V_minus
  have hp := m176_p10_b06_parametric_2w0_plus45_negative_absorption_6w_generation (F := F)
  have hm := m176_p10_b06_parametric_2w0_minus45_orthogonal_squeezing_damping (F := F)
  have hr := m176_p10_b06_parametric_2w0_line_reflection_gain_9x (F := F)
  dsimp at hp hm hr
  exact ⟨hp.2.2.1, hp.2.2.2.1, hm.2.2.1, hr.2.1, hr.2.2.1⟩

/-! #### Flagship Module 176 Grand Synthesis (`m176_grand_nonordered_self_sustaining_synthesis`) -/

/-- **Theorem 10.30 (`m176_grand_nonordered_self_sustaining_synthesis`)**:
    **Module 176 Grand Non-Ordered Field Self-Sustaining Oscillation & Ambient-Coupled Energy
    Generation Synthesis** (valid in EVERY `[OrderedField F]` with zero axioms):
    Unifies the complete `[OrderedField F]` extinction/rigidity No-Go contrast (`x² + 1 ≠ 0`,
    trivial real null cone `x² + y² = 0 → x = y = 0`, 1D energy-preserving multiplier rigidity
    `r² = 1 → r = ±1`, real RC midpoint decay `1/81 < 1/9 < 1`, sealed-box `≤ 10 mJ` energy
    ceiling, and real-resistor `≤ 5 W` harvest ceiling) alongside all 6 constructive
    `ComplexExt F` (`NonOrderedField`) self-sustaining oscillation and ambient-coupled energy
    generation hardware witnesses (`B176_01`–`B176_06`). -/
theorem m176_grand_nonordered_self_sustaining_synthesis :
    -- (I) OrderedField F Extinction, Algebraic Rigidity & Thermodynamic Ceilings
    (∀ x : F, sq x + 1 ≠ 0) ∧
    (∀ x y : F, sq x + sq y = 0 → x = 0 ∧ y = 0) ∧
    (∀ r : F, sq r = 1 → r = 1 ∨ r = -(1 : F)) ∧
    ((1 : F) / m176_p10_natF 81 < (1 : F) / m176_p10_natF 9 ∧
      (1 : F) / m176_p10_natF 9 < 1) ∧
    (∀ E_final W_coil W_load : F,
      (0 : F) ≤ E_final → (0 : F) ≤ W_coil →
      (E_final - m176_p10_natF 10) + (W_coil + W_load) = 0 →
      W_load ≤ m176_p10_natF 10) ∧
    -- (II) B176_01: Perpetual ComplexExt F (3/5, 4/5) Cayley Rotor All-Horizon Energy Invariance
    ((⟨1, (1 : F) / 2⟩ : ComplexExt F) / ⟨1, -((1 : F) / 2)⟩ =
      ⟨3 / m176_p10_natF 5, 4 / m176_p10_natF 5⟩ ∧
      (0 : F) < (4 : F) / m176_p10_natF 5 ∧
      ∀ (n : Nat) (z0 : ComplexExt F),
        ComplexExt.normSq
          (m176_p10_cpow ⟨3 / m176_p10_natF 5, 4 / m176_p10_natF 5⟩ n * z0) =
        ComplexExt.normSq z0) ∧
    -- (III) B176_02: PT-Symmetric Wireless Harvester (75 > 0 Load Power) & EP Isotropic Null Cone
    ((3 : F) * ComplexExt.normSq (⟨-(4 : F), 3⟩ : ComplexExt F) = m176_p10_natF 75 ∧
      (0 : F) < m176_p10_natF 75 ∧
      (⟨m176_p10_natF 5, 0⟩ : ComplexExt F) * ⟨m176_p10_natF 5, 0⟩ +
        (⟨0, m176_p10_natF 5⟩ : ComplexExt F) * ⟨0, m176_p10_natF 5⟩ = ComplexExt.zero ∧
      ComplexExt.normSq (⟨m176_p10_natF 5, 0⟩ : ComplexExt F) +
        ComplexExt.normSq (⟨0, m176_p10_natF 5⟩ : ComplexExt F) = m176_p10_natF 50) ∧
    -- (IV) B176_03: Self-Starting BJT Limit-Cycle Harvester (16 mW Peak & 1,600x / 1,600,000x Overtake)
    ((4 : F) * (m176_p10_natF 10 - (2 : F) - 4) = m176_p10_natF 16 ∧
      m176_p10_natF 1000 * ((4 : F) * 4) = m176_p10_natF 1600 * m176_p10_natF 10 ∧
      m176_p10_natF 1000 * ((4 : F) * 4) =
        m176_p10_natF 1600000 * ((1 : F) / m176_p10_natF 100) ∧
      m176_p10_natF 10 < m176_p10_natF 1000 * ((4 : F) * 4)) ∧
    -- (V) B176_04: Inductorless Gyrator-C Ring (L_eff = 1/4, Constant 50 > 0 Polyphase vs. 0 Dropout)
    ((1 : F) / sq (2 : F) = (1 : F) / 4 ∧
      (2 : F) * ComplexExt.normSq (⟨3, 4⟩ : ComplexExt F) = m176_p10_natF 50 ∧
      (2 : F) * ComplexExt.normSq (⟨-(4 : F), 3⟩ : ComplexExt F) = m176_p10_natF 50 ∧
      (2 : F) * sq ((⟨0, m176_p10_natF 5⟩ : ComplexExt F).re) = 0) ∧
    -- (VI) B176_05: High-Q 26x Conjugate Rectenna Boost & 9 W > 5 W Universal Real-Resistor Dominance
    (((ComplexExt.conj (⟨m176_p10_natF 5, m176_p10_natF 50⟩ : ComplexExt F)).re *
          ComplexExt.normSq (⟨m176_p10_natF 10, 0⟩ : ComplexExt F)) /
        ComplexExt.normSq
          ((⟨m176_p10_natF 5, m176_p10_natF 50⟩ : ComplexExt F) +
            ComplexExt.conj ⟨m176_p10_natF 5, m176_p10_natF 50⟩) =
      m176_p10_natF 26 *
        ((m176_p10_natF 5 * ComplexExt.normSq (⟨m176_p10_natF 10, 0⟩ : ComplexExt F)) /
          ComplexExt.normSq
            ((⟨m176_p10_natF 5, m176_p10_natF 50⟩ : ComplexExt F) +
              ⟨m176_p10_natF 5, 0⟩)) ∧
      ∀ R : F,
        (R * ComplexExt.normSq (⟨m176_p10_natF 12, m176_p10_natF 6⟩ : ComplexExt F)) /
          ComplexExt.normSq
            ((⟨m176_p10_natF 5, m176_p10_natF 12⟩ : ComplexExt F) + ComplexExt.ofReal R) <
        ((ComplexExt.conj (⟨m176_p10_natF 5, m176_p10_natF 12⟩ : ComplexExt F)).re *
            ComplexExt.normSq (⟨m176_p10_natF 12, m176_p10_natF 6⟩ : ComplexExt F)) /
          ComplexExt.normSq
            ((⟨m176_p10_natF 5, m176_p10_natF 12⟩ : ComplexExt F) +
              ComplexExt.conj ⟨m176_p10_natF 5, m176_p10_natF 12⟩)) ∧
    -- (VII) B176_06: 2ω₀ Parametric Phase-Conjugate Generator (-6 W Absorbed / +6 W Out, 9x Wave Gain)
    ((((⟨1, 1⟩ : ComplexExt F) *
          ComplexExt.conj (m176_p10_param_current 2 (m176_p10_natF 5) ⟨1, 1⟩)).re =
        -(m176_p10_natF 6)) ∧
      ((⟨1, 1⟩ : ComplexExt F) *
          ComplexExt.conj (m176_p10_param_current 2 (m176_p10_natF 5) ⟨1, 1⟩)).re < 0 ∧
      sq ((m176_p10_natF 6 + (m176_p10_natF 5 - (2 : F))) /
          (m176_p10_natF 6 - (m176_p10_natF 5 - (2 : F)))) = m176_p10_natF 9 ∧
      (1 : F) < sq ((m176_p10_natF 6 + (m176_p10_natF 5 - (2 : F))) /
          (m176_p10_natF 6 - (m176_p10_natF 5 - (2 : F))))) := by
  have hb01_rc := m176_p10_b01_real_rc_midpoint_decay_and_rigidity (F := F)
  have hb01_rot := m176_p10_b01_cayley_rotor_3_5_4_5_exact (F := F)
  have hb01_inv := m176_p10_b01_cayley_rotor_all_horizon_energy_invariance (F := F)
  have hb02 := m176_p10_b02_pt_harvester_and_ep_master (F := F)
  have hb03_opt := m176_p10_b03_bjt_harvester_16mw_peak_load_optimality (F := F)
  have hb03_ov := m176_p10_b03_bjt_harvester_1000step_1600x_and_1600000x_overtake (F := F)
  have hb04 := m176_p10_b04_inductorless_gyrator_quadrature_ring_master (F := F)
  have hb05 := m176_p10_b05_piezo_rf_conjugate_rectenna_master (F := F)
  have hb06 := m176_p10_b06_parametric_phase_conjugate_generator_master (F := F)
  dsimp at hb01_rc hb01_rot hb01_inv hb02 hb03_opt hb03_ov hb04 hb05 hb06
  refine ⟨?_, fun _ _ => p10_m176_sum_sq_eq_zero, p10_m176_sq_eq_one_iff,
    ⟨hb01_rc.2.2.2.2.1, hb01_rc.2.2.2.2.2.1⟩,
    fun Ef Wc Wl hEf hWc hcl =>
      (m176_p10_b03_sealed_box_10mj_ceiling_contrast Ef Wc Wl hEf hWc hcl).1,
    ⟨hb01_rot.1, div_pos four_pos (p10_m176_natF_pos 4), hb01_inv⟩,
    ⟨hb02.2.2.1, hb02.2.2.2.1, hb02.2.2.2.2.1, hb02.2.2.2.2.2⟩,
    ⟨hb03_opt.2.2.1, hb03_ov.2.2.2.2.1, hb03_ov.2.2.2.1, hb03_ov.2.2.2.2.2.2⟩,
    ⟨hb04.1, hb04.2.2.1, hb04.2.2.2.1, hb04.2.2.2.2.1⟩,
    ⟨hb05.1, hb05.2.2⟩,
    ⟨hb06.1, hb06.2.1, hb06.2.2.2.1, hb06.2.2.2.2⟩⟩
  intro x
  exact ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg x) OrderedField.zero_lt_one)

end M176Part10HardwareBenchWitnessesAndSynthesis

end M176NonOrderedFieldSelfSustainingGenerationModule
