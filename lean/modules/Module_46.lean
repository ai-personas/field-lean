/-! ## Module 46: Emergent Symplectic `SL(2, F)` Structure of ABCD 2-Port Transfer Matrices, Double-Gyrator Ideal-Transformer Synthesis, & Periodic LC Bloch-Floquet Metamaterial Bragg Cutoff (`ω_c² = 4 / (L C)`) -/

section SymplecticABCDAndBlochFloquetModule

variable {F : Type u} [OrderedField F]

/-! ### 46.0 Pure `OrderedField F` Algebraic & Order Helpers (`m46_` Prefixed) -/

private theorem m46_one_ne_zero : (1 : F) ≠ 0 :=
  ne_of_gt OrderedField.zero_lt_one

theorem m46_one_ne_neg_one : (1 : F) ≠ -1 := by
  intro h
  have h2 : (2 : F) = 0 := by
    show (1 : F) + 1 = 0
    calc (1 : F) + 1
      _ = 1 + (-1) := by rw [← h]
      _ = 0 := add_neg_cancel 1
  exact two_ne_zero h2

theorem m46_neg_one_ne_zero : (-1 : F) ≠ 0 := by
  intro h
  exact m46_one_ne_zero (eq_zero_of_neg_eq_zero h)

private theorem m46_neg_lt_zero_of_pos {x : F} (hx : (0 : F) < x) : -x < 0 := by
  have h := OrderedField.add_lt_add_left hx (-x)
  rw [add_zero, neg_add_cancel] at h
  exact h

private theorem m46_two_mul (a : F) : (2 : F) * a = a + a := by
  show (1 + 1) * a = a + a
  rw [add_mul, one_mul]

private theorem m46_mul_two (a : F) : a * (2 : F) = a + a := by
  rw [mul_comm, m46_two_mul]

private theorem m46_two_mul_two : (2 : F) * 2 = 4 := by
  rw [m46_two_mul 2]
  rfl

private theorem m46_div_self {a : F} (ha : a ≠ 0) : a / a = 1 := by
  rw [div_eq_mul_inv, mul_inv_cancel ha]

private theorem m46_div_one (a : F) : a / (1 : F) = a := by
  calc a / (1 : F)
    _ = (a * 1) / 1 := by rw [mul_one]
    _ = a := mul_div_cancel_right a m46_one_ne_zero

private theorem m46_div_mul_right (a b c : F) : (a / b) * c = (a * c) / b := by
  rw [div_eq_mul_inv, mul_assoc a (inv b) c, mul_comm (inv b) c,
      ← mul_assoc a c (inv b), ← div_eq_mul_inv]

private theorem m46_mul_div_assoc (a b c : F) : (a * b) / c = a * (b / c) := by
  rw [div_eq_mul_inv, mul_assoc a b (inv c), ← div_eq_mul_inv]

private theorem m46_inv_ne_zero {a : F} (ha : a ≠ 0) : inv a ≠ 0 := by
  intro hinv
  have h1 : (1 : F) = 0 := by
    rw [← mul_inv_cancel ha, hinv, mul_zero]
  exact m46_one_ne_zero h1

private theorem m46_div_ne_zero {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : a / b ≠ 0 := by
  rw [div_eq_mul_inv]
  exact mul_ne_zero ha (m46_inv_ne_zero hb)

private theorem m46_inv_mul {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    inv (a * b) = inv a * inv b := by
  apply eq_of_mul_right_cancel (mul_ne_zero ha hb)
  rw [inv_mul_cancel (mul_ne_zero ha hb)]
  apply Eq.symm
  calc (inv a * inv b) * (a * b)
    _ = (inv a * a) * (inv b * b) := mul_mul_mul_comm (inv a) (inv b) a b
    _ = 1 * 1 := by rw [inv_mul_cancel ha, inv_mul_cancel hb]
    _ = 1 := one_mul 1

private theorem m46_div_mul_div {a b c d : F} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  rw [div_eq_mul_inv a b, div_eq_mul_inv c d, div_eq_mul_inv (a * c) (b * d),
      m46_inv_mul hb hd]
  exact mul_mul_mul_comm a (inv b) c (inv d)

private theorem m46_one_div_div {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    (1 : F) / (a / b) = b / a := by
  apply eq_of_mul_right_cancel (m46_div_ne_zero ha hb)
  rw [div_mul_cancel 1 (m46_div_ne_zero ha hb),
      m46_div_mul_div ha hb, mul_comm b a, m46_div_self (mul_ne_zero ha hb)]

private theorem m46_neg_div (a b : F) : (-a) / b = -(a / b) := by
  rw [div_eq_mul_inv, neg_mul, ← div_eq_mul_inv]

private theorem m46_div_neg {a b : F} (hb : b ≠ 0) : a / (-b) = -(a / b) := by
  have hnb : -b ≠ 0 := fun h => hb (eq_zero_of_neg_eq_zero h)
  apply eq_of_mul_right_cancel hnb
  rw [div_mul_cancel a hnb, neg_mul_neg, div_mul_cancel a hb]

private theorem m46_add_div (a b c : F) : (a + b) / c = a / c + b / c := by
  rw [div_eq_mul_inv, add_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]

private theorem m46_sub_div (a b c : F) : (a - b) / c = a / c - b / c := by
  rw [div_eq_mul_inv, sub_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]

private theorem m46_half_add_half (a : F) : a / 2 + a / 2 = a := by
  rw [← m46_add_div, ← m46_mul_two, mul_div_cancel_right a two_ne_zero]

theorem m46_four_div_two : (4 : F) / 2 = 2 := by
  rw [← m46_two_mul_two, mul_div_cancel_right 2 two_ne_zero]

theorem m46_one_sub_two : (1 : F) - 2 = -1 := by
  apply add_right_cancel (c := 2)
  rw [sub_add_cancel]
  show (1 : F) = (-1) + (1 + 1)
  rw [← add_assoc (-1) 1 1, neg_add_cancel, zero_add]

theorem m46_two_sub_four : (2 : F) - 4 = -2 := by
  apply add_right_cancel (c := 4)
  rw [sub_add_cancel]
  calc (2 : F)
    _ = 0 + 2 := (zero_add 2).symm
    _ = ((-2) + 2) + 2 := by rw [neg_add_cancel 2]
    _ = (-2) + (2 + 2) := add_assoc (-2) 2 2
    _ = (-2) + 4 := rfl

private theorem m46_sub_sub_self (a b : F) : a - (a - b) = b := by
  rw [sub_eq_add_neg a (a - b), neg_sub, add_comm a (b - a), sub_add_cancel]

private theorem m46_add_sub_add_left (x u1 u2 : F) : (x + u1) - (x + u2) = u1 - u2 := by
  calc (x + u1) - (x + u2)
    _ = (x - x) + (u1 - u2) := (sub_add_sub_comm x x u1 u2).symm
    _ = 0 + (u1 - u2) := by rw [sub_self]
    _ = u1 - u2 := zero_add (u1 - u2)

private theorem m46_add_sub_add_right (v1 v2 y : F) : (v1 + y) - (v2 + y) = v1 - v2 := by
  rw [add_comm v1 y, add_comm v2 y]
  exact m46_add_sub_add_left y v1 v2

theorem m46_two_sub_sq_sub_four (u : F) : (2 - u) * (2 - u) - 4 = u * (u - 4) := by
  calc (2 - u) * (2 - u) - 4
    _ = ((4 - u * 2) - (2 * u - u * u)) - 4 := by
        rw [mul_sub, sub_mul, sub_mul, m46_two_mul_two]
    _ = ((4 - 2 * u) + (u * u - 2 * u)) - 4 := by
        rw [mul_comm u 2, sub_eq_add_neg (4 - 2 * u), neg_sub]
    _ = ((4 + u * u) - (2 * u + 2 * u)) - 4 := by
        rw [sub_add_sub_comm 4 (2 * u) (u * u) (2 * u)]
    _ = ((u * u + 4) - 4 * u) - 4 := by
        rw [add_comm 4 (u * u), ← m46_two_mul (2 * u), ← mul_assoc 2 2 u, m46_two_mul_two]
    _ = u * u - 4 * u := by
        rw [sub_eq_add_neg ((u * u + 4) - 4 * u) 4, sub_eq_add_neg (u * u + 4) (4 * u),
            add_assoc (u * u + 4) (-(4 * u)) (-4), add_comm (-(4 * u)) (-4),
            ← add_assoc (u * u + 4) (-4) (-(4 * u)), ← sub_eq_add_neg (u * u + 4) 4,
            add_sub_cancel (u * u) 4, ← sub_eq_add_neg (u * u) (4 * u)]
    _ = u * (u - 4) := by
        rw [mul_comm 4 u, ← mul_sub u u 4]

theorem m46_one_sub_half_discriminant (u : F) :
    sq (1 - u / 2) - 1 = (u / 4) * (u - 4) := by
  apply eq_of_mul_right_cancel four_ne_zero
  have h_rhs : ((u / 4) * (u - 4)) * 4 = u * (u - 4) := by
    rw [mul_assoc (u / 4) (u - 4) 4, mul_comm (u - 4) 4, ← mul_assoc (u / 4) 4 (u - 4),
        div_mul_cancel u four_ne_zero]
  have h_two_sub : (1 - u / 2) * 2 = 2 - u := by
    rw [sub_mul, one_mul, div_mul_cancel u two_ne_zero]
  have h_sq4 : sq (1 - u / 2) * 4 = (2 - u) * (2 - u) := by
    unfold sq
    rw [← m46_two_mul_two, mul_mul_mul_comm (1 - u / 2) (1 - u / 2) 2 2, h_two_sub]
  rw [sub_mul, one_mul, h_sq4, m46_two_sub_sq_sub_four, h_rhs]

private theorem m46_lt_of_mul_pos_right {a b c : F} (h : a * c < b * c) (hc : (0 : F) < c) :
    a < b := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have h1 : (a * c) * inv c < (b * c) * inv c := mul_lt_mul_of_pos_right h (inv_pos hc)
  rw [← div_eq_mul_inv (a * c) c, ← div_eq_mul_inv (b * c) c,
      mul_div_cancel_right a hc_ne, mul_div_cancel_right b hc_ne] at h1
  exact h1

private theorem m46_lt_div_iff_of_pos {a b c : F} (hc : (0 : F) < c) :
    a < b / c ↔ a * c < b := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right h hc
    rw [div_mul_cancel b hc_ne] at h1
    exact h1
  · intro h
    apply m46_lt_of_mul_pos_right _ hc
    rw [div_mul_cancel b hc_ne]
    exact h

private theorem m46_div_lt_iff_of_pos {a b c : F} (hc : (0 : F) < c) :
    a / c < b ↔ a < b * c := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right h hc
    rw [div_mul_cancel a hc_ne] at h1
    exact h1
  · intro h
    apply m46_lt_of_mul_pos_right _ hc
    rw [div_mul_cancel a hc_ne]
    exact h

private theorem m46_mul_neg_of_pos_of_neg {a b : F} (ha : (0 : F) < a) (hb : b < 0) :
    a * b < 0 := by
  have hpos : (0 : F) < a * (-b) := OrderedField.mul_pos ha (neg_pos_of_neg hb)
  rw [mul_neg] at hpos
  have hneg := m46_neg_lt_zero_of_pos hpos
  rw [neg_neg] at hneg
  exact hneg

/-! ### 46.1 ABCD 2-Port Transfer Matrix Algebra & Symplectic `SL(2, F)` Reciprocity -/

/-- 2-port transmission (ABCD / chain) matrix over `OrderedField F` mapping load-side port-2
    observables `(v2, i2)` (with `i2` exiting port 2 into the downstream stage/load) to
    source-side port-1 observables `(v1, i1)` (with `i1` entering port 1):
      `v1 = A * v2 + B * i2`,   `i1 = C * v2 + D * i2`. -/
structure ABCDMatrix (F : Type u) where
  A : F
  B : F
  C : F
  D : F

omit [OrderedField F] in
theorem m46_abcd_ext {T1 T2 : ABCDMatrix F}
    (hA : T1.A = T2.A) (hB : T1.B = T2.B) (hC : T1.C = T2.C) (hD : T1.D = T2.D) :
    T1 = T2 := by
  cases T1
  cases T2
  cases hA
  cases hB
  cases hC
  cases hD
  rfl

/-- Identity 2-port ABCD matrix (direct lossless through-connection `v1 = v2`, `i1 = i2`). -/
def abcdId : ABCDMatrix F :=
  ⟨1, 0, 0, 1⟩

/-- Cascade matrix product `T1 · T2` of two series-cascaded 2-port networks. -/
def abcdMul (T1 T2 : ABCDMatrix F) : ABCDMatrix F :=
  ⟨T1.A * T2.A + T1.B * T2.C,
   T1.A * T2.B + T1.B * T2.D,
   T1.C * T2.A + T1.D * T2.C,
   T1.C * T2.B + T1.D * T2.D⟩

/-- 2x2 determinant `det(T) = A * D - B * C` measuring phase-space symplectic area scaling. -/
def abcdDet (T : ABCDMatrix F) : F :=
  T.A * T.D - T.B * T.C

/-- 2x2 trace `tr(T) = A + D` governing the Bloch-Floquet eigenvalue dispersion relation
    `λ + λ⁻¹ = tr(T)` when `det(T) = 1`. -/
def abcdTrace (T : ABCDMatrix F) : F :=
  T.A + T.D

/-- Adjugate / symplectic inverse matrix `J⁻¹ Tᵀ J = [[D, -B], [-C, A]]` (exact group inverse
    whenever `T ∈ SL(2, F)`, i.e. `abcdDet T = 1`). -/
def abcdSymplecticInv (T : ABCDMatrix F) : ABCDMatrix F :=
  ⟨T.D, -T.B, -T.C, T.A⟩

/-- Port-1 voltage `v1 = A * v2 + B * i2` induced by port-2 state `(v2, i2)`. -/
def abcdApplyV (T : ABCDMatrix F) (v2 i2 : F) : F :=
  T.A * v2 + T.B * i2

/-- Port-1 current `i1 = C * v2 + D * i2` induced by port-2 state `(v2, i2)`. -/
def abcdApplyI (T : ABCDMatrix F) (v2 i2 : F) : F :=
  T.C * v2 + T.D * i2

/-- Canonical 2D voltage-current symplectic area 2-form
    `ω((v_A, i_A), (v_B, i_B)) = v_A * i_B - v_B * i_A`. -/
def abcdSymplecticForm (vA iA vB iB : F) : F :=
  vA * iB - vB * iA

/-- `N`-stage cascaded 2-port chain `stage 0 · stage 1 · ... · stage (N - 1)`. -/
def abcdCascade : (N : Nat) → (Nat → ABCDMatrix F) → ABCDMatrix F
  | 0, _ => abcdId
  | k + 1, stage => abcdMul (abcdCascade k stage) (stage k)

/-- **Theorem 46.1 (`emergent_abcd_monoid_and_chain_action`)**:
    ABCD 2-port transfer matrices form a non-commutative associative monoid whose matrix product
    `abcdMul T1 T2` exactly implements physical port-to-port cascade composition
    `(v3, i3) ↦ (v_mid, i_mid) ↦ (v1, i1)`. -/
theorem emergent_abcd_monoid_and_chain_action (T T1 T2 T3 : ABCDMatrix F) (v3 i3 : F) :
    abcdMul abcdId T = T ∧
    abcdMul T abcdId = T ∧
    abcdMul (abcdMul T1 T2) T3 = abcdMul T1 (abcdMul T2 T3) ∧
    (abcdApplyV T1 (abcdApplyV T2 v3 i3) (abcdApplyI T2 v3 i3) =
      abcdApplyV (abcdMul T1 T2) v3 i3) ∧
    (abcdApplyI T1 (abcdApplyV T2 v3 i3) (abcdApplyI T2 v3 i3) =
      abcdApplyI (abcdMul T1 T2) v3 i3) := by
  have h_id_l : abcdMul abcdId T = T := by
    apply m46_abcd_ext
    · show 1 * T.A + 0 * T.C = T.A
      rw [one_mul, zero_mul, add_zero]
    · show 1 * T.B + 0 * T.D = T.B
      rw [one_mul, zero_mul, add_zero]
    · show 0 * T.A + 1 * T.C = T.C
      rw [zero_mul, one_mul, zero_add]
    · show 0 * T.B + 1 * T.D = T.D
      rw [zero_mul, one_mul, zero_add]
  have h_id_r : abcdMul T abcdId = T := by
    apply m46_abcd_ext
    · show T.A * 1 + T.B * 0 = T.A
      rw [mul_one, mul_zero, add_zero]
    · show T.A * 0 + T.B * 1 = T.B
      rw [mul_zero, mul_one, zero_add]
    · show T.C * 1 + T.D * 0 = T.C
      rw [mul_one, mul_zero, add_zero]
    · show T.C * 0 + T.D * 1 = T.D
      rw [mul_zero, mul_one, zero_add]
  have h_assoc : abcdMul (abcdMul T1 T2) T3 = abcdMul T1 (abcdMul T2 T3) := by
    apply m46_abcd_ext
    · show (T1.A * T2.A + T1.B * T2.C) * T3.A + (T1.A * T2.B + T1.B * T2.D) * T3.C =
           T1.A * (T2.A * T3.A + T2.B * T3.C) + T1.B * (T2.C * T3.A + T2.D * T3.C)
      rw [add_mul, add_mul, mul_add, mul_add,
          mul_assoc T1.A T2.A T3.A, mul_assoc T1.B T2.C T3.A,
          mul_assoc T1.A T2.B T3.C, mul_assoc T1.B T2.D T3.C,
          add_add_add_comm]
    · show (T1.A * T2.A + T1.B * T2.C) * T3.B + (T1.A * T2.B + T1.B * T2.D) * T3.D =
           T1.A * (T2.A * T3.B + T2.B * T3.D) + T1.B * (T2.C * T3.B + T2.D * T3.D)
      rw [add_mul, add_mul, mul_add, mul_add,
          mul_assoc T1.A T2.A T3.B, mul_assoc T1.B T2.C T3.B,
          mul_assoc T1.A T2.B T3.D, mul_assoc T1.B T2.D T3.D,
          add_add_add_comm]
    · show (T1.C * T2.A + T1.D * T2.C) * T3.A + (T1.C * T2.B + T1.D * T2.D) * T3.C =
           T1.C * (T2.A * T3.A + T2.B * T3.C) + T1.D * (T2.C * T3.A + T2.D * T3.C)
      rw [add_mul, add_mul, mul_add, mul_add,
          mul_assoc T1.C T2.A T3.A, mul_assoc T1.D T2.C T3.A,
          mul_assoc T1.C T2.B T3.C, mul_assoc T1.D T2.D T3.C,
          add_add_add_comm]
    · show (T1.C * T2.A + T1.D * T2.C) * T3.B + (T1.C * T2.B + T1.D * T2.D) * T3.D =
           T1.C * (T2.A * T3.B + T2.B * T3.D) + T1.D * (T2.C * T3.B + T2.D * T3.D)
      rw [add_mul, add_mul, mul_add, mul_add,
          mul_assoc T1.C T2.A T3.B, mul_assoc T1.D T2.C T3.B,
          mul_assoc T1.C T2.B T3.D, mul_assoc T1.D T2.D T3.D,
          add_add_add_comm]
  have h_act_v :
      abcdApplyV T1 (abcdApplyV T2 v3 i3) (abcdApplyI T2 v3 i3) =
        abcdApplyV (abcdMul T1 T2) v3 i3 := by
    unfold abcdApplyV abcdApplyI abcdMul
    show T1.A * (T2.A * v3 + T2.B * i3) + T1.B * (T2.C * v3 + T2.D * i3) =
         (T1.A * T2.A + T1.B * T2.C) * v3 + (T1.A * T2.B + T1.B * T2.D) * i3
    rw [mul_add, mul_add, add_mul, add_mul,
        ← mul_assoc T1.A T2.A v3, ← mul_assoc T1.A T2.B i3,
        ← mul_assoc T1.B T2.C v3, ← mul_assoc T1.B T2.D i3,
        add_add_add_comm]
  have h_act_i :
      abcdApplyI T1 (abcdApplyV T2 v3 i3) (abcdApplyI T2 v3 i3) =
        abcdApplyI (abcdMul T1 T2) v3 i3 := by
    unfold abcdApplyV abcdApplyI abcdMul
    show T1.C * (T2.A * v3 + T2.B * i3) + T1.D * (T2.C * v3 + T2.D * i3) =
         (T1.C * T2.A + T1.D * T2.C) * v3 + (T1.C * T2.B + T1.D * T2.D) * i3
    rw [mul_add, mul_add, add_mul, add_mul,
        ← mul_assoc T1.C T2.A v3, ← mul_assoc T1.C T2.B i3,
        ← mul_assoc T1.D T2.C v3, ← mul_assoc T1.D T2.D i3,
        add_add_add_comm]
  exact ⟨h_id_l, h_id_r, h_assoc, h_act_v, h_act_i⟩

/-- **Theorem 46.2 (`abcdDet_mul`)**:
    Multiplicative 2x2 Determinant Homomorphism `det(T1 · T2) = det(T1) · det(T2)` over `OrderedField F`. -/
theorem abcdDet_mul (T1 T2 : ABCDMatrix F) :
    abcdDet (abcdMul T1 T2) = abcdDet T1 * abcdDet T2 := by
  unfold abcdDet abcdMul
  show (T1.A * T2.A + T1.B * T2.C) * (T1.C * T2.B + T1.D * T2.D) -
         (T1.A * T2.B + T1.B * T2.D) * (T1.C * T2.A + T1.D * T2.C) =
       (T1.A * T1.D - T1.B * T1.C) * (T2.A * T2.D - T2.B * T2.C)
  have h_p1 :
      (T1.A * T2.A + T1.B * T2.C) * (T1.C * T2.B + T1.D * T2.D) =
        ((T1.A * T1.C) * (T2.A * T2.B) + (T1.A * T1.D) * (T2.A * T2.D)) +
        ((T1.B * T1.C) * (T2.B * T2.C) + (T1.B * T1.D) * (T2.C * T2.D)) := by
    rw [add_mul, mul_add, mul_add,
        mul_mul_mul_comm T1.A T2.A T1.C T2.B,
        mul_mul_mul_comm T1.A T2.A T1.D T2.D,
        mul_mul_mul_comm T1.B T2.C T1.C T2.B,
        mul_comm T2.C T2.B,
        mul_mul_mul_comm T1.B T2.C T1.D T2.D]
  have h_p2 :
      (T1.A * T2.B + T1.B * T2.D) * (T1.C * T2.A + T1.D * T2.C) =
        ((T1.A * T1.C) * (T2.A * T2.B) + (T1.A * T1.D) * (T2.B * T2.C)) +
        ((T1.B * T1.C) * (T2.A * T2.D) + (T1.B * T1.D) * (T2.C * T2.D)) := by
    rw [add_mul, mul_add, mul_add,
        mul_mul_mul_comm T1.A T2.B T1.C T2.A,
        mul_comm T2.B T2.A,
        mul_mul_mul_comm T1.A T2.B T1.D T2.C,
        mul_mul_mul_comm T1.B T2.D T1.C T2.A,
        mul_comm T2.D T2.A,
        mul_mul_mul_comm T1.B T2.D T1.D T2.C,
        mul_comm T2.D T2.C]
  rw [h_p1, h_p2, ← sub_add_sub_comm,
      m46_add_sub_add_left, m46_add_sub_add_right,
      ← mul_sub (T1.A * T1.D) (T2.A * T2.D) (T2.B * T2.C),
      ← mul_sub (T1.B * T1.C) (T2.B * T2.C) (T2.A * T2.D),
      ← neg_sub (T2.A * T2.D) (T2.B * T2.C),
      mul_neg, ← sub_eq_add_neg,
      ← sub_mul (T1.A * T1.D) (T1.B * T1.C) (T2.A * T2.D - T2.B * T2.C)]

/-- **Theorem 46.3 (`emergent_abcd_sl2_group_structure`)**:
    **`SL(2, F)` Lie-Group Structure of Reciprocal 2-Ports**:
    1. `abcdDet abcdId = 1`,
    2. `abcdDet T1 = 1 → abcdDet T2 = 1 → abcdDet (abcdMul T1 T2) = 1`,
    3. `abcdDet T = 1 → abcdDet (abcdSymplecticInv T) = 1 ∧ abcdMul T (abcdSymplecticInv T) = abcdId ∧ abcdMul (abcdSymplecticInv T) T = abcdId`. -/
theorem emergent_abcd_sl2_group_structure (T T1 T2 : ABCDMatrix F) :
    abcdDet (abcdId (F := F)) = 1 ∧
    (abcdDet T1 = 1 → abcdDet T2 = 1 → abcdDet (abcdMul T1 T2) = 1) ∧
    (abcdDet T = 1 →
      abcdDet (abcdSymplecticInv T) = 1 ∧
      abcdMul T (abcdSymplecticInv T) = abcdId ∧
      abcdMul (abcdSymplecticInv T) T = abcdId) := by
  have h_id : abcdDet (abcdId (F := F)) = 1 := by
    show (1 : F) * 1 - 0 * 0 = 1
    rw [mul_one, mul_zero, sub_zero]
  have h_mul : abcdDet T1 = 1 → abcdDet T2 = 1 → abcdDet (abcdMul T1 T2) = 1 := by
    intro h1 h2
    rw [abcdDet_mul, h1, h2, mul_one]
  refine ⟨h_id, h_mul, ?_⟩
  intro hT
  have h_inv_det : abcdDet (abcdSymplecticInv T) = 1 := by
    unfold abcdDet abcdSymplecticInv
    show T.D * T.A - (-T.B) * (-T.C) = 1
    rw [mul_comm T.D T.A, neg_mul_neg]
    exact hT
  have h_mul_r : abcdMul T (abcdSymplecticInv T) = abcdId := by
    apply m46_abcd_ext
    · show T.A * T.D + T.B * (-T.C) = 1
      rw [mul_neg, ← sub_eq_add_neg]
      exact hT
    · show T.A * (-T.B) + T.B * T.A = 0
      rw [mul_neg, mul_comm T.B T.A, neg_add_cancel]
    · show T.C * T.D + T.D * (-T.C) = 0
      rw [mul_neg, mul_comm T.D T.C, add_neg_cancel]
    · show T.C * (-T.B) + T.D * T.A = 1
      rw [mul_neg, add_comm, mul_comm T.D T.A, mul_comm T.C T.B, ← sub_eq_add_neg]
      exact hT
  have h_mul_l : abcdMul (abcdSymplecticInv T) T = abcdId := by
    apply m46_abcd_ext
    · show T.D * T.A + (-T.B) * T.C = 1
      rw [mul_comm T.D T.A, neg_mul, ← sub_eq_add_neg]
      exact hT
    · show T.D * T.B + (-T.B) * T.D = 0
      rw [neg_mul, mul_comm T.B T.D, add_neg_cancel]
    · show (-T.C) * T.A + T.A * T.C = 0
      rw [neg_mul, mul_comm T.A T.C, neg_add_cancel]
    · show (-T.C) * T.B + T.A * T.D = 1
      rw [neg_mul, add_comm, mul_comm T.C T.B, ← sub_eq_add_neg]
      exact hT
  exact ⟨h_inv_det, h_mul_r, h_mul_l⟩

/-- **Theorem 46.4 (`emergent_abcd_cascade_sl2_closure`)**:
    **`N`-Stage Cascade `SL(2, F)` Closure**:
    Any finite cascade of `N` reciprocal 2-port stages (`abcdDet (stage k) = 1` for `k < N`)
    has unit determinant `abcdDet (abcdCascade N stage) = 1` (and hence is itself reciprocal). -/
theorem emergent_abcd_cascade_sl2_closure (N : Nat) (stage : Nat → ABCDMatrix F)
    (h_stages : ∀ k : Nat, k < N → abcdDet (stage k) = 1) :
    abcdDet (abcdCascade N stage) = 1 := by
  induction N with
  | zero =>
    exact (emergent_abcd_sl2_group_structure (abcdId (F := F)) abcdId abcdId).1
  | succ k ih =>
    show abcdDet (abcdMul (abcdCascade k stage) (stage k)) = 1
    rw [abcdDet_mul, ih (fun j hj => h_stages j (Nat.le.step hj)),
        h_stages k Nat.le.refl, mul_one]

/-- Unbounded-index corollary of `emergent_abcd_cascade_sl2_closure` (`∀ k, abcdDet (stage k) = 1`). -/
theorem emergent_abcd_cascade_det_one (N : Nat) (stage : Nat → ABCDMatrix F)
    (h_stages : ∀ k : Nat, abcdDet (stage k) = 1) :
    abcdDet (abcdCascade N stage) = 1 :=
  emergent_abcd_cascade_sl2_closure N stage (fun k _ => h_stages k)

/-- **Theorem 46.5 (`emergent_abcd_symplectic_reciprocity_identity`)**:
    **Universal Symplectic Phase-Space Area Pullback & Rayleigh-Carson Reciprocity Defect Identity**:
    For ANY 2-port transfer matrix `T : ABCDMatrix F` and ANY two experimental states `(v2_A, i2_A)`
    and `(v2_B, i2_B)` with port-1 observables `(v1_A, i1_A)` and `(v1_B, i1_B)`:
    1. **Symplectic 2-Form Pullback**:
       `ω((v1_A, i1_A), (v1_B, i1_B)) = abcdDet T * ω((v2_A, i2_A), (v2_B, i2_B))`,
    2. **Exact Rayleigh-Carson 2-Port Cross-Work Defect** (where `-i2` is the current *entering* port 2):
       `(v1_A * i1_B + v2_A * (-i2_B)) - (v1_B * i1_A + v2_B * (-i2_A)) = (abcdDet T - 1) * (v2_A * i2_B - v2_B * i2_A)`
       and equivalently
       `(v1_A * i1_B - v2_A * i2_B) - (v1_B * i1_A - v2_B * i2_A) = (abcdDet T - 1) * (v2_A * i2_B - v2_B * i2_A)`. -/
theorem emergent_abcd_symplectic_reciprocity_identity
    (T : ABCDMatrix F) (v2_A i2_A v2_B i2_B : F) :
    let v1_A := abcdApplyV T v2_A i2_A
    let i1_A := abcdApplyI T v2_A i2_A
    let v1_B := abcdApplyV T v2_B i2_B
    let i1_B := abcdApplyI T v2_B i2_B
    (abcdSymplecticForm v1_A i1_A v1_B i1_B =
      abcdDet T * abcdSymplecticForm v2_A i2_A v2_B i2_B) ∧
    ((v1_A * i1_B - v2_A * i2_B) - (v1_B * i1_A - v2_B * i2_A) =
      (abcdDet T - 1) * (v2_A * i2_B - v2_B * i2_A)) ∧
    ((v1_A * i1_B + v2_A * (-i2_B)) - (v1_B * i1_A + v2_B * (-i2_A)) =
      (abcdDet T - 1) * (v2_A * i2_B - v2_B * i2_A)) := by
  intro v1_A i1_A v1_B i1_B
  let M : ABCDMatrix F := ⟨v2_A, v2_B, i2_A, i2_B⟩
  have h_pullback :
      abcdSymplecticForm v1_A i1_A v1_B i1_B =
        abcdDet T * abcdSymplecticForm v2_A i2_A v2_B i2_B :=
    abcdDet_mul T M
  have h_rearr :
      (v1_A * i1_B - v2_A * i2_B) - (v1_B * i1_A - v2_B * i2_A) =
        abcdSymplecticForm v1_A i1_A v1_B i1_B - abcdSymplecticForm v2_A i2_A v2_B i2_B := by
    unfold abcdSymplecticForm
    calc (v1_A * i1_B - v2_A * i2_B) - (v1_B * i1_A - v2_B * i2_A)
      _ = (v1_A * i1_B + (-(v2_A * i2_B))) + ((-(v1_B * i1_A)) + v2_B * i2_A) := by
          rw [sub_eq_add_neg, sub_eq_add_neg (v1_A * i1_B), sub_eq_add_neg (v1_B * i1_A),
              neg_add, neg_neg]
      _ = (v1_A * i1_B + (-(v1_B * i1_A))) + ((-(v2_A * i2_B)) + v2_B * i2_A) :=
          add_add_add_comm _ _ _ _
      _ = (v1_A * i1_B - v1_B * i1_A) - (v2_A * i2_B - v2_B * i2_A) := by
          rw [← sub_eq_add_neg (v1_A * i1_B),
              add_comm (-(v2_A * i2_B)) (v2_B * i2_A),
              ← sub_eq_add_neg (v2_B * i2_A) (v2_A * i2_B),
              ← neg_sub (v2_A * i2_B) (v2_B * i2_A),
              ← sub_eq_add_neg]
  have h_defect :
      (v1_A * i1_B - v2_A * i2_B) - (v1_B * i1_A - v2_B * i2_A) =
        (abcdDet T - 1) * (v2_A * i2_B - v2_B * i2_A) := by
    rw [h_rearr, h_pullback]
    unfold abcdSymplecticForm
    rw [sub_mul, one_mul]
  have h_port_enter :
      (v1_A * i1_B + v2_A * (-i2_B)) - (v1_B * i1_A + v2_B * (-i2_A)) =
        (abcdDet T - 1) * (v2_A * i2_B - v2_B * i2_A) := by
    rw [mul_neg v2_A i2_B, mul_neg v2_B i2_A, ← sub_eq_add_neg, ← sub_eq_add_neg]
    exact h_defect
  exact ⟨h_pullback, h_defect, h_port_enter⟩

/-- **Theorem 46.6 (`emergent_abcd_det_one_iff_reciprocity`)**:
    **Rayleigh-Carson 2-Port Reciprocity IS Symplecticity (`Sp(2, F) = SL(2, F)`)**:
    A 2-port ABCD matrix `T` satisfies Rayleigh-Carson port reciprocity
      `v1_A * i1_B + v2_A * (-i2_B) = v1_B * i1_A + v2_B * (-i2_A)`
    (equivalently, preserves the 2D symplectic form `ω((v1_A, i1_A), (v1_B, i1_B)) = ω((v2_A, i2_A), (v2_B, i2_B))`)
    across all two-state experiments IF AND ONLY IF `abcdDet T = 1`! -/
theorem emergent_abcd_det_one_iff_reciprocity (T : ABCDMatrix F) :
    abcdDet T = 1 ↔
      (∀ v2_A i2_A v2_B i2_B : F,
        abcdApplyV T v2_A i2_A * abcdApplyI T v2_B i2_B + v2_A * (-i2_B) =
        abcdApplyV T v2_B i2_B * abcdApplyI T v2_A i2_A + v2_B * (-i2_A)) := by
  constructor
  · intro h_det v2_A i2_A v2_B i2_B
    have h_id := (emergent_abcd_symplectic_reciprocity_identity T v2_A i2_A v2_B i2_B).2.2
    rw [h_det, sub_self, zero_mul] at h_id
    exact sub_eq_zero_iff.mp h_id
  · intro h_recip
    have h_test := h_recip 1 0 0 1
    have h_id := (emergent_abcd_symplectic_reciprocity_identity T 1 0 0 1).2.2
    have h_lhs_zero :
        (abcdApplyV T 1 0 * abcdApplyI T 0 1 + (1 : F) * (-(1 : F))) -
          (abcdApplyV T 0 1 * abcdApplyI T 1 0 + (0 : F) * (-(0 : F))) = 0 :=
      sub_eq_zero_iff.mpr h_test
    rw [h_lhs_zero, mul_one, mul_zero, sub_zero, mul_one] at h_id
    exact sub_eq_zero_iff.mp h_id.symm

/-- **Theorem 46.7 (`emergent_abcd_open_and_short_circuit_reciprocity`)**:
    **Bench-Measurement Short-Circuit (`Y₁₂ = Y₂₁`) & Open-Circuit (`Z₁₂ = Z₂₁`) Reciprocity**:
    Whenever `abcdDet T = 1`:
    1. **Short-Circuit Transfer Admittance Reciprocity** (`v2_A = 0` at port 2 vs. `v1_B = 0` at port 1):
       `v1_A * i1_B = v2_B * (-i2_A)` (port-1 current per unit port-2 voltage equals port-2 entering
       current `-i2_A` per unit port-1 voltage),
    2. **Open-Circuit Transfer Impedance Reciprocity** (`i2_A = 0` at port 2 vs. `i1_B = 0` at port 1):
       `v2_A * (-i2_B) = v1_B * i1_A` (port-2 open-circuit voltage per unit port-1 current equals
       port-1 open-circuit voltage per unit port-2 entering current `-i2_B`). -/
theorem emergent_abcd_open_and_short_circuit_reciprocity
    (T : ABCDMatrix F) (h_det : abcdDet T = 1)
    (v2_A i2_A v2_B i2_B : F) :
    let v1_A := abcdApplyV T v2_A i2_A
    let i1_A := abcdApplyI T v2_A i2_A
    let v1_B := abcdApplyV T v2_B i2_B
    let i1_B := abcdApplyI T v2_B i2_B
    (v2_A = 0 → v1_B = 0 → v1_A * i1_B = v2_B * (-i2_A)) ∧
    (i2_A = 0 → i1_B = 0 → v2_A * (-i2_B) = v1_B * i1_A) := by
  intro v1_A i1_A v1_B i1_B
  have h_rec := (emergent_abcd_det_one_iff_reciprocity T).mp h_det v2_A i2_A v2_B i2_B
  refine ⟨?_, ?_⟩
  · intro hv2A hv1B
    have h1 : v1_A * i1_B + v2_A * (-i2_B) = v1_B * i1_A + v2_B * (-i2_A) := h_rec
    rw [hv2A, hv1B, zero_mul, add_zero, zero_mul, zero_add] at h1
    exact h1
  · intro hi2A hi1B
    have h1 : v1_A * i1_B + v2_A * (-i2_B) = v1_B * i1_A + v2_B * (-i2_A) := h_rec
    rw [hi2A, hi1B, mul_zero, zero_add, neg_zero, mul_zero, add_zero] at h1
    exact h1

/-! ### 46.2 Double-Gyrator Synthesis of an Ideal Transformer & T / Pi Symplectic Cells -/

/-- Series-impedance 2-port primitive (`v1 = v2 + Z * i2`, `i1 = i2`). -/
def abcdSeries (Z : F) : ABCDMatrix F :=
  ⟨1, Z, 0, 1⟩

/-- Shunt-admittance 2-port primitive (`v1 = v2`, `i1 = Y * v2 + i2`). -/
def abcdShunt (Y : F) : ABCDMatrix F :=
  ⟨1, 0, Y, 1⟩

/-- Ideal transformer of turns ratio `n : 1` (`v1 = n * v2`, `i1 = (1 / n) * i2`). -/
def abcdTransformer (n : F) : ABCDMatrix F :=
  ⟨n, 0, 0, 1 / n⟩

/-- Lossless Tellegen / Lorentz-Hall gyrator of gyration resistance `r`
    (`v1 = r * i2`, `i1 = (1 / r) * v2`, so with entering port-2 current `i2_in = -i2`,
    `v1 = -r * i2_in` and `v2 = r * i1`). -/
def abcdGyrator (r : F) : ABCDMatrix F :=
  ⟨0, r, 1 / r, 0⟩

/-- Three-element T-section 2-port (`Series Z1 — Shunt Y — Series Z2`). -/
def abcdTSection (Z1 Y Z2 : F) : ABCDMatrix F :=
  abcdMul (abcdSeries Z1) (abcdMul (abcdShunt Y) (abcdSeries Z2))

/-- Three-element Pi-section 2-port (`Shunt Y1 — Series Z — Shunt Y2`). -/
def abcdPiSection (Y1 Z Y2 : F) : ABCDMatrix F :=
  abcdMul (abcdShunt Y1) (abcdMul (abcdSeries Z) (abcdShunt Y2))

/-- **Theorem 46.8 (`emergent_abcd_primitives_symplectic_and_gyrator_antisymplectic`)**:
    Series impedances, shunt admittances, and ideal transformers lie in `SL(2, F)` (`det = 1`),
    whereas a single Tellegen/Hall gyrator (`r ≠ 0`) is **anti-symplectic** (`det = -1`),
    reversing the orientation of 2D voltage-current phase space! -/
theorem emergent_abcd_primitives_symplectic_and_gyrator_antisymplectic
    (Z Y n r : F) (hn : n ≠ 0) (hr : r ≠ 0) :
    abcdDet (abcdSeries Z) = 1 ∧
    abcdDet (abcdShunt Y) = 1 ∧
    abcdDet (abcdTransformer n) = 1 ∧
    abcdDet (abcdGyrator r) = -1 ∧
    (∀ v2_A i2_A v2_B i2_B : F,
      abcdSymplecticForm (abcdApplyV (abcdGyrator r) v2_A i2_A)
                         (abcdApplyI (abcdGyrator r) v2_A i2_A)
                         (abcdApplyV (abcdGyrator r) v2_B i2_B)
                         (abcdApplyI (abcdGyrator r) v2_B i2_B) =
        -(abcdSymplecticForm v2_A i2_A v2_B i2_B)) := by
  have h_ser : abcdDet (abcdSeries Z) = 1 := by
    unfold abcdDet abcdSeries
    show (1 : F) * 1 - Z * 0 = 1
    rw [mul_one, mul_zero, sub_zero]
  have h_shu : abcdDet (abcdShunt Y) = 1 := by
    unfold abcdDet abcdShunt
    show (1 : F) * 1 - 0 * Y = 1
    rw [mul_one, zero_mul, sub_zero]
  have h_tx : abcdDet (abcdTransformer n) = 1 := by
    unfold abcdDet abcdTransformer
    show n * (1 / n) - 0 * 0 = 1
    rw [mul_div_cancel_left 1 hn, mul_zero, sub_zero]
  have h_gyr : abcdDet (abcdGyrator r) = -1 := by
    unfold abcdDet abcdGyrator
    show (0 : F) * 0 - r * (1 / r) = -1
    rw [mul_zero, mul_div_cancel_left 1 hr, sub_eq_add_neg, zero_add]
  refine ⟨h_ser, h_shu, h_tx, h_gyr, ?_⟩
  intro v2_A i2_A v2_B i2_B
  have h_pb := (emergent_abcd_symplectic_reciprocity_identity (abcdGyrator r) v2_A i2_A v2_B i2_B).1
  rw [h_gyr, neg_mul, one_mul] at h_pb
  exact h_pb

/-- **Theorem 46.9 (`emergent_two_gyrators_cascade_to_ideal_transformer`)**:
    **Out-of-the-Blue Double-Gyrator Synthesis of an Ideal Transformer**:
    Cascading **two anti-symplectic gyrators** of gyration resistances `r1 ≠ 0` and `r2 ≠ 0`
    annihilates their individual anti-reciprocity (`(-1) * (-1) = +1`) and synthesizes an exact,
    DC-capable **ideal transformer** of turns ratio `n = r1 / r2`:
      `abcdMul (abcdGyrator r1) (abcdGyrator r2) = abcdTransformer (r1 / r2)`,
    with restored symplectic determinant `abcdDet = 1` and exact lossless instantaneous power
    invariance `v1 * i1 = v2 * i2`! -/
theorem emergent_two_gyrators_cascade_to_ideal_transformer
    {r1 r2 : F} (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0) (v2 i2 : F) :
    abcdMul (abcdGyrator r1) (abcdGyrator r2) = abcdTransformer (r1 / r2) ∧
    abcdDet (abcdMul (abcdGyrator r1) (abcdGyrator r2)) = 1 ∧
    abcdApplyV (abcdMul (abcdGyrator r1) (abcdGyrator r2)) v2 i2 = (r1 / r2) * v2 ∧
    abcdApplyI (abcdMul (abcdGyrator r1) (abcdGyrator r2)) v2 i2 = (r2 / r1) * i2 ∧
    (abcdApplyV (abcdMul (abcdGyrator r1) (abcdGyrator r2)) v2 i2 *
      abcdApplyI (abcdMul (abcdGyrator r1) (abcdGyrator r2)) v2 i2 = v2 * i2) := by
  have h_eq : abcdMul (abcdGyrator r1) (abcdGyrator r2) = abcdTransformer (r1 / r2) := by
    apply m46_abcd_ext
    · show (0 : F) * 0 + r1 * (1 / r2) = r1 / r2
      rw [mul_zero, zero_add, div_eq_mul_inv 1 r2, one_mul, ← div_eq_mul_inv]
    · show (0 : F) * r2 + r1 * 0 = 0
      rw [zero_mul, mul_zero, add_zero]
    · show (1 / r1) * 0 + (0 : F) * (1 / r2) = 0
      rw [mul_zero, zero_mul, add_zero]
    · show (1 / r1) * r2 + (0 : F) * 0 = 1 / (r1 / r2)
      rw [mul_zero, add_zero, div_eq_mul_inv 1 r1, one_mul, mul_comm (inv r1) r2,
          ← div_eq_mul_inv r2 r1, m46_one_div_div hr1 hr2]
  have h_det : abcdDet (abcdMul (abcdGyrator r1) (abcdGyrator r2)) = 1 := by
    rw [h_eq]
    exact (emergent_abcd_primitives_symplectic_and_gyrator_antisymplectic
            0 0 (r1 / r2) r1 (m46_div_ne_zero hr1 hr2) hr1).2.2.1
  have h_v :
      abcdApplyV (abcdMul (abcdGyrator r1) (abcdGyrator r2)) v2 i2 = (r1 / r2) * v2 := by
    rw [h_eq]
    unfold abcdApplyV abcdTransformer
    show (r1 / r2) * v2 + 0 * i2 = (r1 / r2) * v2
    rw [zero_mul, add_zero]
  have h_i :
      abcdApplyI (abcdMul (abcdGyrator r1) (abcdGyrator r2)) v2 i2 = (r2 / r1) * i2 := by
    rw [h_eq]
    unfold abcdApplyI abcdTransformer
    show 0 * v2 + (1 / (r1 / r2)) * i2 = (r2 / r1) * i2
    rw [zero_mul, zero_add, m46_one_div_div hr1 hr2]
  have h_pwr :
      abcdApplyV (abcdMul (abcdGyrator r1) (abcdGyrator r2)) v2 i2 *
        abcdApplyI (abcdMul (abcdGyrator r1) (abcdGyrator r2)) v2 i2 = v2 * i2 := by
    rw [h_v, h_i, mul_mul_mul_comm (r1 / r2) v2 (r2 / r1) i2,
        m46_div_mul_div hr2 hr1, mul_comm r2 r1, m46_div_self (mul_ne_zero hr1 hr2),
        one_mul]
  exact ⟨h_eq, h_det, h_v, h_i, h_pwr⟩

/-- **Theorem 46.10 (`emergent_gyrator_impossible_from_reciprocal_cascade`)**:
    **Topological No-Go Theorem for Single-Gyrator Synthesis**:
    No finite `N`-stage cascade of reciprocal `SL(2, F)` 2-ports (resistors, inductors, capacitors,
    mutual transformers, transmission lines) can EVER realize a single gyrator `abcdGyrator r` (`r ≠ 0`),
    because `abcdDet (abcdCascade N stage) = 1 ≠ -1 = abcdDet (abcdGyrator r)`! -/
theorem emergent_gyrator_impossible_from_reciprocal_cascade
    (N : Nat) (stage : Nat → ABCDMatrix F) {r : F} (hr : r ≠ 0)
    (h_recip : ∀ k : Nat, k < N → abcdDet (stage k) = 1) :
    abcdCascade N stage ≠ abcdGyrator r := by
  intro h_eq
  have h_det1 : abcdDet (abcdCascade N stage) = 1 :=
    emergent_abcd_cascade_sl2_closure N stage h_recip
  have h_det_neg1 : abcdDet (abcdGyrator r) = -1 :=
    (emergent_abcd_primitives_symplectic_and_gyrator_antisymplectic 0 0 1 r m46_one_ne_zero hr).2.2.2.1
  rw [h_eq, h_det_neg1] at h_det1
  exact m46_one_ne_neg_one h_det1.symm

/-- **Theorem 46.11 (`emergent_abcd_t_and_pi_section_symplectic`)**:
    **Closed-Form T-Section and Pi-Section Transfer Matrices & Automatic `SL(2, F)` Reciprocity**:
    Every 3-element T-network and Pi-network has `abcdDet = 1` and satisfies `A = D` whenever
    structurally left-right symmetric (`Z1 = Z2` or `Y1 = Y2`). -/
theorem emergent_abcd_t_and_pi_section_symplectic (Z1 Y Z2 Y1 Z Y2 : F) :
    abcdTSection Z1 Y Z2 = ⟨1 + Z1 * Y, Z1 + Z2 + (Z1 * Y) * Z2, Y, 1 + Y * Z2⟩ ∧
    abcdDet (abcdTSection Z1 Y Z2) = 1 ∧
    (Z1 = Z2 → (abcdTSection Z1 Y Z2).A = (abcdTSection Z1 Y Z2).D) ∧
    abcdPiSection Y1 Z Y2 = ⟨1 + Z * Y2, Z, Y1 + Y2 + (Y1 * Z) * Y2, 1 + Y1 * Z⟩ ∧
    abcdDet (abcdPiSection Y1 Z Y2) = 1 ∧
    (Y1 = Y2 → (abcdPiSection Y1 Z Y2).A = (abcdPiSection Y1 Z Y2).D) := by
  have h_t_form :
      abcdTSection Z1 Y Z2 = ⟨1 + Z1 * Y, Z1 + Z2 + (Z1 * Y) * Z2, Y, 1 + Y * Z2⟩ := by
    unfold abcdTSection abcdMul abcdSeries abcdShunt
    apply m46_abcd_ext
    · show 1 * (1 * 1 + 0 * 0) + Z1 * (Y * 1 + 1 * 0) = 1 + Z1 * Y
      rw [mul_one, mul_zero, add_zero, one_mul, mul_one, mul_zero, add_zero]
    · show 1 * (1 * Z2 + 0 * 1) + Z1 * (Y * Z2 + 1 * 1) = Z1 + Z2 + (Z1 * Y) * Z2
      rw [one_mul, zero_mul, add_zero, one_mul, mul_one,
          mul_add Z1 (Y * Z2) 1, mul_one, ← mul_assoc Z1 Y Z2,
          add_comm (Z1 * Y * Z2) Z1, ← add_assoc Z2 Z1 ((Z1 * Y) * Z2), add_comm Z2 Z1]
    · show 0 * (1 * 1 + 0 * 0) + 1 * (Y * 1 + 1 * 0) = Y
      rw [zero_mul, zero_add, one_mul, mul_one, mul_zero, add_zero]
    · show 0 * (1 * Z2 + 0 * 1) + 1 * (Y * Z2 + 1 * 1) = 1 + Y * Z2
      rw [zero_mul, zero_add, one_mul, mul_one, add_comm]
  have h_t_det : abcdDet (abcdTSection Z1 Y Z2) = 1 := by
    unfold abcdTSection
    have hp1 := (emergent_abcd_primitives_symplectic_and_gyrator_antisymplectic
                  Z1 Y 1 1 m46_one_ne_zero m46_one_ne_zero)
    have hp2 := (emergent_abcd_primitives_symplectic_and_gyrator_antisymplectic
                  Z2 Y 1 1 m46_one_ne_zero m46_one_ne_zero)
    rw [abcdDet_mul, abcdDet_mul, hp1.1, hp1.2.1, hp2.1, mul_one, mul_one]
  have h_t_sym : Z1 = Z2 → (abcdTSection Z1 Y Z2).A = (abcdTSection Z1 Y Z2).D := by
    intro hZ
    rw [h_t_form, hZ, mul_comm Z2 Y]
  have h_pi_form :
      abcdPiSection Y1 Z Y2 = ⟨1 + Z * Y2, Z, Y1 + Y2 + (Y1 * Z) * Y2, 1 + Y1 * Z⟩ := by
    unfold abcdPiSection abcdMul abcdSeries abcdShunt
    apply m46_abcd_ext
    · show 1 * (1 * 1 + Z * Y2) + 0 * (0 * 1 + 1 * Y2) = 1 + Z * Y2
      rw [one_mul, mul_one, zero_mul, add_zero]
    · show 1 * (1 * 0 + Z * 1) + 0 * (0 * 0 + 1 * 1) = Z
      rw [one_mul, mul_zero, zero_add, mul_one, zero_mul, add_zero]
    · show Y1 * (1 * 1 + Z * Y2) + 1 * (0 * 1 + 1 * Y2) = Y1 + Y2 + (Y1 * Z) * Y2
      rw [mul_one, mul_add Y1 1 (Z * Y2), mul_one, ← mul_assoc Y1 Z Y2,
          one_mul, zero_mul, zero_add, one_mul,
          add_assoc Y1 ((Y1 * Z) * Y2) Y2, add_comm ((Y1 * Z) * Y2) Y2, ← add_assoc]
    · show Y1 * (1 * 0 + Z * 1) + 1 * (0 * 0 + 1 * 1) = 1 + Y1 * Z
      rw [mul_zero, zero_add, mul_one, one_mul, mul_zero, zero_add, mul_one, add_comm]
  have h_pi_det : abcdDet (abcdPiSection Y1 Z Y2) = 1 := by
    unfold abcdPiSection
    have hp1 := (emergent_abcd_primitives_symplectic_and_gyrator_antisymplectic
                  Z Y1 1 1 m46_one_ne_zero m46_one_ne_zero)
    have hp2 := (emergent_abcd_primitives_symplectic_and_gyrator_antisymplectic
                  Z Y2 1 1 m46_one_ne_zero m46_one_ne_zero)
    rw [abcdDet_mul, abcdDet_mul, hp1.2.1, hp1.1, hp2.2.1, mul_one, mul_one]
  have h_pi_sym : Y1 = Y2 → (abcdPiSection Y1 Z Y2).A = (abcdPiSection Y1 Z Y2).D := by
    intro hY
    rw [h_pi_form, hY, mul_comm Z Y2]
  exact ⟨h_t_form, h_t_det, h_t_sym, h_pi_form, h_pi_det, h_pi_sym⟩

/-! ### 46.3 Periodic LC Ladder Bloch-Floquet Band Structure & Bragg Cutoff (`ω_c² = 4 / (L C)`) -/

/-- Real quadrature ABCD transfer matrix of a symmetric periodic LC low-pass metamaterial /
    delay-line T-section unit cell (`L/2 — shunt C — L/2`) at angular frequency `w`
    in lossless phasor quadrature coordinates `(v_r, i_im)` (`V = v_r`, `I = j · i_im`):
    - Half-inductor `L/2`: `v_in = v_out - ((w * L) / 2) * i_im` → `abcdSeries (-((w * L) / 2))`,
    - Shunt capacitor `C`: `i_in = (w * C) * v_mid + i_out`      → `abcdShunt (w * C)`. -/
def abcdLCCell (w L C : F) : ABCDMatrix F :=
  abcdTSection (-((w * L) / 2)) (w * C) (-((w * L) / 2))

/-- Dual left-handed / high-pass C-L metamaterial T-section unit cell
    (`series 2C — shunt L — series 2C`) at angular frequency `w` in the same real quadrature
    basis `(v_r, i_im)`:
    - Half-arm capacitor `2C`: `v_in = v_out + (1 / (2 * (w * C))) * i_im`,
    - Shunt inductor `L`:      `i_in = -(1 / (w * L)) * v_mid + i_out`. -/
def abcdCLHighPassCell (w L C : F) : ABCDMatrix F :=
  abcdTSection (1 / (2 * (w * C))) (-(1 / (w * L))) (1 / (2 * (w * C)))

/-- Squared characteristic Bloch wave impedance `Z_B² = -B / C` of a symmetric lossless
    reactive quadrature ABCD unit cell `T`. -/
def abcdBlochImpedanceSq (T : ABCDMatrix F) : F :=
  -(T.B / T.C)

/-- **Theorem 46.12 (`emergent_lc_cell_closed_form_and_discriminant`)**:
    **Exact Closed-Form Symplectic Entries, Characteristic Bloch Impedance, & Discriminant Factorization**
    of the periodic LC unit cell `T_LC = abcdLCCell w L C` in terms of the dimensionless
    normalized squared frequency `s = sq w * L * C`:
    1. `abcdDet T_LC = 1`, `T_LC.A = 1 - s / 2`, `T_LC.D = 1 - s / 2`, `abcdTrace T_LC = 2 - s`,
    2. `T_LC.B = -(w * L) * (1 - s / 4)` and `T_LC.C = w * C`,
    3. **Bloch-Floquet Discriminant Factorization**:
       `sq ((T_LC.A + T_LC.D) / 2) - 1 = sq T_LC.A - 1 = (s / 4) * (s - 4)`
       and `1 - sq T_LC.A = (s / 4) * (4 - s)`,
    4. **Characteristic Bloch Wave Impedance & Telegrapher Continuum Dispersion**:
       For `w ≠ 0` and `C ≠ 0`,
       `abcdBlochImpedanceSq T_LC = (L / C) * (1 - s / 4) = L / C - sq (w * L) / 4`. -/
theorem emergent_lc_cell_closed_form_and_discriminant (w L C : F) :
    let s := sq w * L * C
    let T_LC := abcdLCCell w L C
    abcdDet T_LC = 1 ∧
    T_LC.A = 1 - s / 2 ∧
    T_LC.D = 1 - s / 2 ∧
    abcdTrace T_LC = 2 - s ∧
    (T_LC.A + T_LC.D) / 2 = 1 - s / 2 ∧
    T_LC.B = -(w * L) * (1 - s / 4) ∧
    T_LC.C = w * C ∧
    sq ((T_LC.A + T_LC.D) / 2) - 1 = (s / 4) * (s - 4) ∧
    sq T_LC.A - 1 = (s / 4) * (s - 4) ∧
    1 - sq T_LC.A = (s / 4) * (4 - s) ∧
    (w ≠ 0 → C ≠ 0 →
      abcdBlochImpedanceSq T_LC = (L / C) * (1 - s / 4) ∧
      abcdBlochImpedanceSq T_LC = L / C - sq (w * L) / 4) := by
  intro s T_LC
  have h_t := emergent_abcd_t_and_pi_section_symplectic
                (-((w * L) / 2)) (w * C) (-((w * L) / 2)) 0 0 0
  have h_det : abcdDet T_LC = 1 := h_t.2.1
  have h_wl_wc : (w * L) * (w * C) = s := by
    show (w * L) * (w * C) = ((w * w) * L) * C
    rw [mul_mul_mul_comm w L w C, mul_assoc (w * w) L C]
  have h_zy : (-((w * L) / 2)) * (w * C) = -(s / 2) := by
    rw [neg_mul, m46_div_mul_right, h_wl_wc]
  have h_A : T_LC.A = 1 - s / 2 := by
    show (abcdTSection (-((w * L) / 2)) (w * C) (-((w * L) / 2))).A = 1 - s / 2
    rw [h_t.1]
    show 1 + (-((w * L) / 2)) * (w * C) = 1 - s / 2
    rw [h_zy, ← sub_eq_add_neg]
  have h_D : T_LC.D = 1 - s / 2 := by
    show (abcdTSection (-((w * L) / 2)) (w * C) (-((w * L) / 2))).D = 1 - s / 2
    rw [← h_t.2.2.1 rfl]
    exact h_A
  have h_tr : abcdTrace T_LC = 2 - s := by
    unfold abcdTrace
    rw [h_A, h_D, sub_add_sub_comm, m46_half_add_half]
    rfl
  have h_half_tr : (T_LC.A + T_LC.D) / 2 = 1 - s / 2 := by
    rw [h_A, h_D, ← m46_mul_two (1 - s / 2), mul_div_cancel_right _ two_ne_zero]
  have h_B : T_LC.B = -(w * L) * (1 - s / 4) := by
    show (abcdTSection (-((w * L) / 2)) (w * C) (-((w * L) / 2))).B = -(w * L) * (1 - s / 4)
    rw [h_t.1]
    show (-((w * L) / 2)) + (-((w * L) / 2)) +
           ((-((w * L) / 2)) * (w * C)) * (-((w * L) / 2)) = -(w * L) * (1 - s / 4)
    have h_sum : (-((w * L) / 2)) + (-((w * L) / 2)) = -(w * L) := by
      rw [← neg_add, m46_half_add_half]
    have h_prod : ((-((w * L) / 2)) * (w * C)) * (-((w * L) / 2)) = (w * L) * (s / 4) := by
      rw [h_zy, neg_mul_neg, m46_div_mul_div two_ne_zero two_ne_zero, m46_two_mul_two,
          mul_comm s (w * L), m46_mul_div_assoc]
    rw [h_sum, h_prod, neg_mul, mul_sub, mul_one, neg_sub, sub_eq_add_neg, add_comm]
  have h_C : T_LC.C = w * C := by
    show (abcdTSection (-((w * L) / 2)) (w * C) (-((w * L) / 2))).C = w * C
    rw [h_t.1]
  have h_disc_A : sq (1 - s / 2) - 1 = (s / 4) * (s - 4) :=
    m46_one_sub_half_discriminant s
  have h_disc_tr : sq ((T_LC.A + T_LC.D) / 2) - 1 = (s / 4) * (s - 4) := by
    rw [h_half_tr]
    exact h_disc_A
  have h_disc_A_eq : sq T_LC.A - 1 = (s / 4) * (s - 4) := by
    rw [h_A]
    exact h_disc_A
  have h_one_sub_sq : 1 - sq T_LC.A = (s / 4) * (4 - s) := by
    rw [← neg_sub (sq T_LC.A) 1, h_disc_A_eq, ← mul_neg, neg_sub]
  refine ⟨h_det, h_A, h_D, h_tr, h_half_tr, h_B, h_C, h_disc_tr, h_disc_A_eq, h_one_sub_sq, ?_⟩
  intro hw hC
  have h_zb : abcdBlochImpedanceSq T_LC = (L / C) * (1 - s / 4) := by
    unfold abcdBlochImpedanceSq
    rw [h_B, h_C, neg_mul, m46_neg_div, neg_neg,
        ← m46_div_mul_right (w * L) (w * C) (1 - s / 4),
        ← m46_div_mul_div hw hC, m46_div_self hw, one_mul]
  have h_zb_disp : abcdBlochImpedanceSq T_LC = L / C - sq (w * L) / 4 := by
    rw [h_zb, mul_sub, mul_one]
    apply congrArg (fun x => L / C - x)
    have h_ls : L * s = C * sq (w * L) := by
      unfold sq
      calc L * (((w * w) * L) * C)
        _ = (L * ((w * w) * L)) * C := (mul_assoc L ((w * w) * L) C).symm
        _ = C * (L * ((w * w) * L)) := mul_comm _ C
        _ = C * (((w * w) * L) * L) := by rw [mul_comm L ((w * w) * L)]
        _ = C * ((w * w) * (L * L)) := by rw [mul_assoc (w * w) L L]
        _ = C * ((w * L) * (w * L)) := by rw [mul_mul_mul_comm w w L L]
    calc (L / C) * (s / 4)
      _ = (L * s) / (C * 4) := m46_div_mul_div hC four_ne_zero
      _ = (C * sq (w * L)) / (C * 4) := by rw [h_ls]
      _ = (C / C) * (sq (w * L) / 4) := (m46_div_mul_div hC four_ne_zero).symm
      _ = sq (w * L) / 4 := by rw [m46_div_self hC, one_mul]
  exact ⟨h_zb, h_zb_disp⟩

/-- **Theorem 46.13 (`emergent_bloch_floquet_bragg_passband_stopband`)**:
    **Periodic LC Ladder Bloch-Floquet Metamaterial Band-Structure & Bragg Cutoff (`ω_c² = 4 / (L C)`)**:
    For any periodic lossless LC ladder with `0 < L`, `0 < C`, `0 < w`, normalized parameter
    `s = sq w * L * C`, unit-cell matrix `T_LC = abcdLCCell w L C`, and squared characteristic
    Bloch impedance `Z_Bloch_sq = abcdBlochImpedanceSq T_LC`:
    1. **Propagating Bloch Passband (`sq w < 4 / (L * C)` ↔ `s < 4`)**:
       `-1 < T_LC.A ∧ T_LC.A < 1`, `sq T_LC.A < 1` (oscillatory unit-circle Bloch eigenvalues!),
       and `0 < Z_Bloch_sq ∧ Z_Bloch_sq < L / C` (real positive characteristic Bloch wave impedance)!
    2. **Exact Bragg Cutoff (`sq w = 4 / (L * C)` ↔ `s = 4`)**:
       `T_LC.A = -1`, `T_LC.D = -1`, `abcdTrace T_LC = -2`, `sq T_LC.A - 1 = 0`, `T_LC.B = 0`,
       `Z_Bloch_sq = 0`, AND the 2-cell supercell forms a secular band-edge Jordan block
       `abcdMul T_LC T_LC = ⟨1, 0, -(2 * (w * C)), 1⟩`!
    3. **Evanescent Bragg Stopband (`4 / (L * C) < sq w` ↔ `4 < s`)**:
       `T_LC.A < -1`, `abcdTrace T_LC < -2`, `0 < sq T_LC.A - 1` (real hyperbolic evanescent spatial
       decay!), and `Z_Bloch_sq < 0` (purely reactive stopband impedance — zero real wave propagation)! -/
theorem emergent_bloch_floquet_bragg_passband_stopband
    {w L C : F} (hw : (0 : F) < w) (hL : (0 : F) < L) (hC : (0 : F) < C) :
    let s := sq w * L * C
    let T_LC := abcdLCCell w L C
    let Z_Bloch_sq := abcdBlochImpedanceSq T_LC
    ((sq w < 4 / (L * C) ↔ s < 4) ∧
     (sq w = 4 / (L * C) ↔ s = 4) ∧
     (4 / (L * C) < sq w ↔ 4 < s)) ∧
    (sq w < 4 / (L * C) →
      (-1 : F) < T_LC.A ∧ T_LC.A < 1 ∧ sq T_LC.A < 1 ∧
      (0 : F) < Z_Bloch_sq ∧ Z_Bloch_sq < L / C) ∧
    (sq w = 4 / (L * C) →
      T_LC.A = -1 ∧ T_LC.D = -1 ∧ abcdTrace T_LC = -2 ∧
      sq T_LC.A - 1 = 0 ∧ T_LC.B = 0 ∧ Z_Bloch_sq = 0 ∧
      abcdMul T_LC T_LC = ⟨1, 0, -(2 * (w * C)), 1⟩) ∧
    (4 / (L * C) < sq w →
      T_LC.A < -1 ∧ abcdTrace T_LC < -2 ∧
      (0 : F) < sq T_LC.A - 1 ∧ Z_Bloch_sq < 0) := by
  intro s T_LC Z_Bloch_sq
  have hw_ne : w ≠ 0 := ne_of_gt hw
  have hC_ne : C ≠ 0 := ne_of_gt hC
  have hLC_pos : (0 : F) < L * C := OrderedField.mul_pos hL hC
  have hLC_ne : L * C ≠ 0 := ne_of_gt hLC_pos
  have hs_assoc : sq w * (L * C) = s := (mul_assoc (sq w) L C).symm
  have hs_pos : (0 : F) < s := by
    rw [← hs_assoc]
    exact OrderedField.mul_pos (sq_pos_of_ne_zero hw_ne) hLC_pos
  have hs4_pos : (0 : F) < s / 4 := div_pos hs_pos four_pos
  have hs2_pos : (0 : F) < s / 2 := div_pos hs_pos two_pos
  have hL_div_C_pos : (0 : F) < L / C := div_pos hL hC
  have h_cell := emergent_lc_cell_closed_form_and_discriminant w L C
  have h_A : T_LC.A = 1 - s / 2 := h_cell.2.1
  have h_D : T_LC.D = 1 - s / 2 := h_cell.2.2.1
  have h_tr : abcdTrace T_LC = 2 - s := h_cell.2.2.2.1
  have h_B : T_LC.B = -(w * L) * (1 - s / 4) := h_cell.2.2.2.2.2.1
  have h_C : T_LC.C = w * C := h_cell.2.2.2.2.2.2.1
  have h_disc : sq T_LC.A - 1 = (s / 4) * (s - 4) := h_cell.2.2.2.2.2.2.2.2.1
  have h_one_sub_sq : 1 - sq T_LC.A = (s / 4) * (4 - s) := h_cell.2.2.2.2.2.2.2.2.2.1
  have h_zb : Z_Bloch_sq = (L / C) * (1 - s / 4) := (h_cell.2.2.2.2.2.2.2.2.2.2 hw_ne hC_ne).1
  have h_iff_lt : sq w < 4 / (L * C) ↔ s < 4 := by
    constructor
    · intro h
      have h1 := (m46_lt_div_iff_of_pos hLC_pos).mp h
      rw [hs_assoc] at h1
      exact h1
    · intro h
      apply (m46_lt_div_iff_of_pos hLC_pos).mpr
      rw [hs_assoc]
      exact h
  have h_iff_eq : sq w = 4 / (L * C) ↔ s = 4 := by
    constructor
    · intro h
      have h1 := (eq_div_iff_mul_eq hLC_ne).mp h
      rw [mul_comm (L * C) (sq w), hs_assoc] at h1
      exact h1
    · intro h
      apply (eq_div_iff_mul_eq hLC_ne).mpr
      rw [mul_comm (L * C) (sq w), hs_assoc]
      exact h
  have h_iff_gt : 4 / (L * C) < sq w ↔ 4 < s := by
    constructor
    · intro h
      have h1 := (m46_div_lt_iff_of_pos hLC_pos).mp h
      rw [hs_assoc] at h1
      exact h1
    · intro h
      apply (m46_div_lt_iff_of_pos hLC_pos).mpr
      rw [hs_assoc]
      exact h
  have h_one_sub_s4 : 1 - s / 4 = (4 - s) / 4 := by
    rw [m46_sub_div, m46_div_self four_ne_zero]
  have h_A_add_one : T_LC.A - (-1) = (4 - s) / 2 := by
    rw [h_A, m46_sub_div, m46_four_div_two]
    calc (1 - s / 2) - (-1)
      _ = (1 + (-(s / 2))) + 1 := by rw [sub_eq_add_neg, sub_eq_add_neg, neg_neg]
      _ = (1 + 1) + (-(s / 2)) := by
          rw [add_assoc 1 (-(s / 2)) 1, add_comm (-(s / 2)) 1, ← add_assoc 1 1 (-(s / 2))]
      _ = 2 - s / 2 := (sub_eq_add_neg 2 (s / 2)).symm
  refine ⟨⟨h_iff_lt, h_iff_eq, h_iff_gt⟩, ?_, ?_, ?_⟩
  · intro h_pass_w
    have hs_lt_4 : s < 4 := h_iff_lt.mp h_pass_w
    have h4_sub_s_pos : (0 : F) < 4 - s := sub_pos_of_lt hs_lt_4
    have h_gt_neg1 : (-1 : F) < T_LC.A := by
      apply lt_of_sub_pos
      rw [h_A_add_one]
      exact div_pos h4_sub_s_pos two_pos
    have h_lt_1 : T_LC.A < 1 := by
      apply lt_of_sub_pos
      rw [h_A, m46_sub_sub_self]
      exact hs2_pos
    have h_sq_lt_1 : sq T_LC.A < 1 := by
      apply lt_of_sub_pos
      rw [h_one_sub_sq]
      exact OrderedField.mul_pos hs4_pos h4_sub_s_pos
    have h_zb_pos : (0 : F) < Z_Bloch_sq := by
      rw [h_zb, h_one_sub_s4]
      exact OrderedField.mul_pos hL_div_C_pos (div_pos h4_sub_s_pos four_pos)
    have h_zb_lt : Z_Bloch_sq < L / C := by
      apply lt_of_sub_pos
      rw [h_zb, mul_sub, mul_one, m46_sub_sub_self]
      exact OrderedField.mul_pos hL_div_C_pos hs4_pos
    exact ⟨h_gt_neg1, h_lt_1, h_sq_lt_1, h_zb_pos, h_zb_lt⟩
  · intro h_bragg_w
    have hs_eq_4 : s = 4 := h_iff_eq.mp h_bragg_w
    have hA_bragg : T_LC.A = -1 := by
      rw [h_A, hs_eq_4, m46_four_div_two, m46_one_sub_two]
    have hD_bragg : T_LC.D = -1 := by
      rw [h_D, hs_eq_4, m46_four_div_two, m46_one_sub_two]
    have htr_bragg : abcdTrace T_LC = -2 := by
      rw [h_tr, hs_eq_4, m46_two_sub_four]
    have hdisc_bragg : sq T_LC.A - 1 = 0 := by
      rw [h_disc, hs_eq_4, sub_self, mul_zero]
    have hB_bragg : T_LC.B = 0 := by
      rw [h_B, hs_eq_4, m46_div_self four_ne_zero, sub_self, mul_zero]
    have hzb_bragg : Z_Bloch_sq = 0 := by
      rw [h_zb, hs_eq_4, m46_div_self four_ne_zero, sub_self, mul_zero]
    have h_super : abcdMul T_LC T_LC = ⟨1, 0, -(2 * (w * C)), 1⟩ := by
      apply m46_abcd_ext
      · show T_LC.A * T_LC.A + T_LC.B * T_LC.C = 1
        rw [hA_bragg, hB_bragg, zero_mul, add_zero, neg_mul_neg, mul_one]
      · show T_LC.A * T_LC.B + T_LC.B * T_LC.D = 0
        rw [hB_bragg, mul_zero, zero_mul, add_zero]
      · show T_LC.C * T_LC.A + T_LC.D * T_LC.C = -(2 * (w * C))
        rw [hA_bragg, hD_bragg, h_C, mul_neg, mul_one, neg_mul, one_mul,
            ← neg_add, m46_two_mul]
      · show T_LC.C * T_LC.B + T_LC.D * T_LC.D = 1
        rw [hB_bragg, hD_bragg, mul_zero, zero_add, neg_mul_neg, mul_one]
    exact ⟨hA_bragg, hD_bragg, htr_bragg, hdisc_bragg, hB_bragg, hzb_bragg, h_super⟩
  · intro h_stop_w
    have h4_lt_s : 4 < s := h_iff_gt.mp h_stop_w
    have hs_sub_4_pos : (0 : F) < s - 4 := sub_pos_of_lt h4_lt_s
    have hA_lt_neg1 : T_LC.A < -1 := by
      apply lt_of_sub_pos
      have h_neg : (-1 : F) - T_LC.A = (s - 4) / 2 := by
        rw [← neg_sub T_LC.A (-1), h_A_add_one, ← m46_neg_div, neg_sub]
      rw [h_neg]
      exact div_pos hs_sub_4_pos two_pos
    have htr_lt_neg2 : abcdTrace T_LC < -2 := by
      apply lt_of_sub_pos
      have h_diff : (-2 : F) - abcdTrace T_LC = s - 4 := by
        rw [h_tr, ← m46_two_sub_four,
            sub_eq_add_neg (2 - 4) (2 - s),
            sub_eq_add_neg 2 4, sub_eq_add_neg 2 s,
            neg_add, neg_neg, add_add_add_comm 2 (-4) (-2) s,
            add_neg_cancel, zero_add, add_comm (-4) s, ← sub_eq_add_neg]
      rw [h_diff]
      exact hs_sub_4_pos
    have hdisc_pos : (0 : F) < sq T_LC.A - 1 := by
      rw [h_disc]
      exact OrderedField.mul_pos hs4_pos hs_sub_4_pos
    have hzb_neg : Z_Bloch_sq < 0 := by
      rw [h_zb, h_one_sub_s4]
      have h_factor_neg : (4 - s) / 4 < 0 := by
        rw [← neg_sub s 4, m46_neg_div]
        exact m46_neg_lt_zero_of_pos (div_pos hs_sub_4_pos four_pos)
      exact m46_mul_neg_of_pos_of_neg hL_div_C_pos h_factor_neg
    exact ⟨hA_lt_neg1, htr_lt_neg2, hdisc_pos, hzb_neg⟩

/-- **Theorem 46.14 (`emergent_abcd_cayley_hamilton_and_stopband_evanescence`)**:
    **2x2 Symplectic Cayley-Hamilton Theorem & Stopband Eigenvalue Reciprocal Decay**:
    1. Every `T : ABCDMatrix F` satisfies its 2x2 Cayley-Hamilton matrix equation
       `T² = tr(T) · T - det(T) · I`,
    2. For any symplectic `T` (`abcdDet T = 1`), any Bloch eigenvalue `lam` solving
       `sq lam - abcdTrace T * lam + 1 = 0` satisfies `lam ≠ 0`, `(1 / lam)` is ALSO a Bloch
       eigenvalue (`sq (1 / lam) - abcdTrace T * (1 / lam) + 1 = 0`), and `lam + 1 / lam = abcdTrace T`,
    3. In any Bragg stopband (`abcdTrace T < -2`, such as `4 / (L * C) < sq w`), NO unit-amplitude
       real wave `lam = 1` or `lam = -1` can solve the Bloch equation (`lam ≠ 1 ∧ lam ≠ -1`),
       forcing reciprocal spatial attenuation (`|lam| ≠ 1`)! -/
theorem emergent_abcd_cayley_hamilton_and_stopband_evanescence
    (T : ABCDMatrix F) :
    (abcdMul T T =
      ⟨abcdTrace T * T.A - abcdDet T,
       abcdTrace T * T.B,
       abcdTrace T * T.C,
       abcdTrace T * T.D - abcdDet T⟩) ∧
    (abcdDet T = 1 → ∀ lam : F, sq lam - abcdTrace T * lam + 1 = 0 →
      ∃ _ : lam ≠ 0,
        lam + 1 / lam = abcdTrace T ∧
        sq (1 / lam) - abcdTrace T * (1 / lam) + 1 = 0 ∧
        (abcdTrace T < -2 → lam ≠ 1 ∧ lam ≠ -1)) := by
  have h_ch :
      abcdMul T T =
        ⟨abcdTrace T * T.A - abcdDet T,
         abcdTrace T * T.B,
         abcdTrace T * T.C,
         abcdTrace T * T.D - abcdDet T⟩ := by
    unfold abcdMul abcdTrace abcdDet
    apply m46_abcd_ext
    · show T.A * T.A + T.B * T.C = (T.A + T.D) * T.A - (T.A * T.D - T.B * T.C)
      rw [add_mul, mul_comm T.D T.A,
          sub_eq_add_neg ((T.A * T.A) + (T.A * T.D)),
          sub_eq_add_neg (T.A * T.D) (T.B * T.C),
          neg_add, neg_neg,
          add_assoc (T.A * T.A) (T.A * T.D) (-(T.A * T.D) + T.B * T.C),
          ← add_assoc (T.A * T.D) (-(T.A * T.D)) (T.B * T.C),
          add_neg_cancel, zero_add]
    · show T.A * T.B + T.B * T.D = (T.A + T.D) * T.B
      rw [add_mul, mul_comm T.D T.B]
    · show T.C * T.A + T.D * T.C = (T.A + T.D) * T.C
      rw [add_mul, mul_comm T.C T.A]
    · show T.C * T.B + T.D * T.D = (T.A + T.D) * T.D - (T.A * T.D - T.B * T.C)
      rw [add_mul, add_comm (T.A * T.D) (T.D * T.D),
          sub_eq_add_neg ((T.D * T.D) + (T.A * T.D)),
          sub_eq_add_neg (T.A * T.D) (T.B * T.C),
          neg_add, neg_neg,
          add_assoc (T.D * T.D) (T.A * T.D) (-(T.A * T.D) + T.B * T.C),
          ← add_assoc (T.A * T.D) (-(T.A * T.D)) (T.B * T.C),
          add_neg_cancel, zero_add, add_comm (T.D * T.D) (T.B * T.C), mul_comm T.B T.C]
  refine ⟨h_ch, ?_⟩
  intro _ lam h_char
  have h_ne : lam ≠ 0 := by
    intro h0
    unfold sq at h_char
    rw [h0, mul_zero, mul_zero, sub_zero, zero_add] at h_char
    exact m46_one_ne_zero h_char
  refine ⟨h_ne, ?_⟩
  have h_sum_mul : (lam + 1 / lam) * lam = abcdTrace T * lam := by
    rw [add_mul, div_mul_cancel 1 h_ne]
    apply add_right_cancel (c := -(abcdTrace T * lam))
    rw [add_neg_cancel]
    calc (lam * lam + 1) + (-(abcdTrace T * lam))
      _ = (lam * lam + (-(abcdTrace T * lam))) + 1 := by
          rw [add_assoc (lam * lam) 1 (-(abcdTrace T * lam)),
              add_comm 1 (-(abcdTrace T * lam)),
              ← add_assoc (lam * lam) (-(abcdTrace T * lam)) 1]
      _ = sq lam - abcdTrace T * lam + 1 := by rw [← sub_eq_add_neg]; rfl
      _ = 0 := h_char
  have h_sum : lam + 1 / lam = abcdTrace T :=
    eq_of_mul_right_cancel h_ne h_sum_mul
  have h_inv_char : sq (1 / lam) - abcdTrace T * (1 / lam) + 1 = 0 := by
    apply eq_of_mul_right_cancel h_ne
    rw [zero_mul]
    apply eq_of_mul_right_cancel h_ne
    rw [zero_mul, add_mul, sub_mul, one_mul, add_mul, sub_mul]
    have h_t1 : ((sq (1 / lam)) * lam) * lam = 1 := by
      unfold sq
      rw [mul_assoc (1 / lam) (1 / lam) lam, div_mul_cancel 1 h_ne, mul_one,
          div_mul_cancel 1 h_ne]
    have h_t2 : ((abcdTrace T * (1 / lam)) * lam) * lam = abcdTrace T * lam := by
      rw [mul_assoc (abcdTrace T) (1 / lam) lam, div_mul_cancel 1 h_ne, mul_one]
    rw [h_t1, h_t2]
    calc (1 - abcdTrace T * lam) + lam * lam
      _ = lam * lam + (1 + (-(abcdTrace T * lam))) := by
          rw [add_comm, sub_eq_add_neg]
      _ = lam * lam + ((-(abcdTrace T * lam)) + 1) := by
          rw [add_comm 1 (-(abcdTrace T * lam))]
      _ = (lam * lam - abcdTrace T * lam) + 1 := by
          rw [← add_assoc, ← sub_eq_add_neg]
      _ = sq lam - abcdTrace T * lam + 1 := rfl
      _ = 0 := h_char
  refine ⟨h_sum, h_inv_char, ?_⟩
  intro h_stop
  refine ⟨?_, ?_⟩
  · intro h1
    rw [h1, m46_div_self m46_one_ne_zero] at h_sum
    have h_tr_2 : abcdTrace T = 2 := h_sum.symm
    rw [h_tr_2] at h_stop
    have h_neg2_lt_0 : (-2 : F) < 0 := m46_neg_lt_zero_of_pos two_pos
    exact OrderedField.lt_irrefl 0
      (OrderedField.lt_trans two_pos (OrderedField.lt_trans h_stop h_neg2_lt_0))
  · intro hneg1
    have h_div_neg1 : (1 : F) / (-1) = -1 := by
      apply eq_of_mul_right_cancel m46_neg_one_ne_zero
      rw [div_mul_cancel 1 m46_neg_one_ne_zero, neg_mul_neg, mul_one]
    rw [hneg1, h_div_neg1, ← neg_add] at h_sum
    have h_tr_neg2 : abcdTrace T = -2 := h_sum.symm
    rw [h_tr_neg2] at h_stop
    exact OrderedField.lt_irrefl (-2) h_stop

/-- **Theorem 46.15 (`emergent_dual_cl_highpass_metamaterial_band_inversion`)**:
    **Caloz-Itoh Left-Handed High-Pass C-L Metamaterial Band Inversion (`ω_{c,LH}² = 1 / (4 L C)`)**:
    Replacing series inductors and shunt capacitors by series capacitors (`2 C`) and shunt inductors (`L`)
    in `T_CL = abcdCLHighPassCell w L C` (`0 < w`, `0 < L`, `0 < C`, `s = sq w * L * C`) sends
    `s ↦ 1 / s` (`T_CL.A = 1 - (1 / s) / 2`) with reciprocal Bragg cutoff product
    `(4 / (L * C)) * (1 / (4 * (L * C))) = 1 / sq (L * C)` and **inverts** passband and stopband:
    1. **Low-Frequency Evanescent Stopband (`sq w < 1 / (4 * (L * C))`)**:
       `T_CL.A < -1`, `0 < sq T_CL.A - 1`, and `abcdBlochImpedanceSq T_CL < 0`!
    2. **Exact Left-Handed Bragg Cutoff (`sq w = 1 / (4 * (L * C))`)**:
       `T_CL.A = -1`, `sq T_CL.A - 1 = 0`, and `abcdBlochImpedanceSq T_CL = 0`!
    3. **High-Frequency Propagating Left-Handed Passband (`1 / (4 * (L * C)) < sq w`)**:
       `-1 < T_CL.A ∧ T_CL.A < 1`, `sq T_CL.A < 1`, and `0 < abcdBlochImpedanceSq T_CL`! -/
theorem emergent_dual_cl_highpass_metamaterial_band_inversion
    {w L C : F} (hw : (0 : F) < w) (hL : (0 : F) < L) (hC : (0 : F) < C) :
    let s := sq w * L * C
    let u := (1 : F) / s
    let T_CL := abcdCLHighPassCell w L C
    let Z_CL_sq := abcdBlochImpedanceSq T_CL
    abcdDet T_CL = 1 ∧
    T_CL.A = 1 - u / 2 ∧
    T_CL.D = 1 - u / 2 ∧
    Z_CL_sq = (L / C) * (1 - u / 4) ∧
    (4 / (L * C)) * (1 / (4 * (L * C))) = 1 / sq (L * C) ∧
    (sq w < 1 / (4 * (L * C)) →
      T_CL.A < -1 ∧ (0 : F) < sq T_CL.A - 1 ∧ Z_CL_sq < 0) ∧
    (sq w = 1 / (4 * (L * C)) →
      T_CL.A = -1 ∧ sq T_CL.A - 1 = 0 ∧ Z_CL_sq = 0) ∧
    (1 / (4 * (L * C)) < sq w →
      (-1 : F) < T_CL.A ∧ T_CL.A < 1 ∧ sq T_CL.A < 1 ∧ (0 : F) < Z_CL_sq) := by
  intro s u T_CL Z_CL_sq
  have hw_ne : w ≠ 0 := ne_of_gt hw
  have hL_ne : L ≠ 0 := ne_of_gt hL
  have hC_ne : C ≠ 0 := ne_of_gt hC
  have hwC_ne : w * C ≠ 0 := mul_ne_zero hw_ne hC_ne
  have hwL_ne : w * L ≠ 0 := mul_ne_zero hw_ne hL_ne
  have h2wC_ne : 2 * (w * C) ≠ 0 := mul_ne_zero two_ne_zero hwC_ne
  have hLC_pos : (0 : F) < L * C := OrderedField.mul_pos hL hC
  have hLC_ne : L * C ≠ 0 := ne_of_gt hLC_pos
  have h4LC_pos : (0 : F) < 4 * (L * C) := OrderedField.mul_pos four_pos hLC_pos
  have h4LC_ne : 4 * (L * C) ≠ 0 := ne_of_gt h4LC_pos
  have hs_assoc : sq w * (L * C) = s := (mul_assoc (sq w) L C).symm
  have hs_pos : (0 : F) < s := by
    rw [← hs_assoc]
    exact OrderedField.mul_pos (sq_pos_of_ne_zero hw_ne) hLC_pos
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hu_pos : (0 : F) < u := div_pos OrderedField.zero_lt_one hs_pos
  have hu2_pos : (0 : F) < u / 2 := div_pos hu_pos two_pos
  have hu4_pos : (0 : F) < u / 4 := div_pos hu_pos four_pos
  have hL_div_C_pos : (0 : F) < L / C := div_pos hL hC
  have h_t := emergent_abcd_t_and_pi_section_symplectic
                (1 / (2 * (w * C))) (-(1 / (w * L))) (1 / (2 * (w * C))) 0 0 0
  have h_det : abcdDet T_CL = 1 := h_t.2.1
  have h_wc_wl : (w * C) * (w * L) = s := by
    show (w * C) * (w * L) = ((w * w) * L) * C
    rw [mul_comm (w * C) (w * L), mul_mul_mul_comm w L w C, mul_assoc (w * w) L C]
  have h_zy : (1 / (2 * (w * C))) * (-(1 / (w * L))) = -(u / 2) := by
    rw [mul_neg]
    apply congrArg Neg.neg
    calc (1 / (2 * (w * C))) * (1 / (w * L))
      _ = (1 * 1) / ((2 * (w * C)) * (w * L)) := m46_div_mul_div h2wC_ne hwL_ne
      _ = (1 * 1) / (s * 2) := by
          rw [mul_assoc 2 (w * C) (w * L), h_wc_wl, mul_comm 2 s]
      _ = (1 / s) * (1 / 2) := (m46_div_mul_div hs_ne two_ne_zero).symm
      _ = u / 2 := by
          show u * (1 / 2) = u / 2
          rw [div_eq_mul_inv 1 2, one_mul, ← div_eq_mul_inv]
  have h_A : T_CL.A = 1 - u / 2 := by
    show (abcdTSection (1 / (2 * (w * C))) (-(1 / (w * L))) (1 / (2 * (w * C)))).A = 1 - u / 2
    rw [h_t.1]
    show 1 + (1 / (2 * (w * C))) * (-(1 / (w * L))) = 1 - u / 2
    rw [h_zy, ← sub_eq_add_neg]
  have h_D : T_CL.D = 1 - u / 2 := by
    show (abcdTSection (1 / (2 * (w * C))) (-(1 / (w * L))) (1 / (2 * (w * C)))).D = 1 - u / 2
    rw [← h_t.2.2.1 rfl]
    exact h_A
  have h_two_half_cap : 1 / (2 * (w * C)) + 1 / (2 * (w * C)) = 1 / (w * C) := by
    calc 1 / (2 * (w * C)) + 1 / (2 * (w * C))
      _ = (1 + 1) / (2 * (w * C)) := (m46_add_div 1 1 (2 * (w * C))).symm
      _ = (2 * 1) / (2 * (w * C)) := by show 2 / (2 * (w * C)) = (2 * 1) / (2 * (w * C)); rw [mul_one]
      _ = (2 / 2) * (1 / (w * C)) := (m46_div_mul_div two_ne_zero hwC_ne).symm
      _ = 1 / (w * C) := by rw [m46_div_self two_ne_zero, one_mul]
  have h_B : T_CL.B = (1 / (w * C)) * (1 - u / 4) := by
    show (abcdTSection (1 / (2 * (w * C))) (-(1 / (w * L))) (1 / (2 * (w * C)))).B =
         (1 / (w * C)) * (1 - u / 4)
    rw [h_t.1]
    show (1 / (2 * (w * C))) + (1 / (2 * (w * C))) +
           ((1 / (2 * (w * C))) * (-(1 / (w * L)))) * (1 / (2 * (w * C))) =
         (1 / (w * C)) * (1 - u / 4)
    have h_half_cap : (1 : F) / (2 * (w * C)) = (1 / (w * C)) * (1 / 2) := by
      rw [m46_div_mul_div hwC_ne two_ne_zero, mul_one, mul_comm (w * C) 2]
    have h_prod :
        ((1 / (2 * (w * C))) * (-(1 / (w * L)))) * (1 / (2 * (w * C))) =
          -((1 / (w * C)) * (u / 4)) := by
      rw [h_zy, neg_mul, h_half_cap]
      apply congrArg Neg.neg
      calc (u / 2) * ((1 / (w * C)) * (1 / 2))
        _ = (1 / (w * C)) * ((u / 2) * (1 / 2)) := by
            rw [← mul_assoc (u / 2) (1 / (w * C)) (1 / 2),
                mul_comm (u / 2) (1 / (w * C)),
                mul_assoc (1 / (w * C)) (u / 2) (1 / 2)]
        _ = (1 / (w * C)) * (u / 4) := by
            rw [m46_div_mul_div two_ne_zero two_ne_zero, mul_one, m46_two_mul_two]
    rw [h_two_half_cap, h_prod, ← sub_eq_add_neg, mul_sub, mul_one]
  have h_C : T_CL.C = -(1 / (w * L)) := by
    show (abcdTSection (1 / (2 * (w * C))) (-(1 / (w * L))) (1 / (2 * (w * C)))).C = -(1 / (w * L))
    rw [h_t.1]
  have h_zb : Z_CL_sq = (L / C) * (1 - u / 4) := by
    show -(T_CL.B / T_CL.C) = (L / C) * (1 - u / 4)
    have h_inv_wL_ne : (1 : F) / (w * L) ≠ 0 := m46_div_ne_zero m46_one_ne_zero hwL_ne
    rw [h_B, h_C, m46_div_neg h_inv_wL_ne, neg_neg,
        ← m46_div_mul_right (1 / (w * C)) (1 / (w * L)) (1 - u / 4)]
    have h_ratio : (1 / (w * C)) / (1 / (w * L)) = L / C := by
      calc (1 / (w * C)) / (1 / (w * L))
        _ = (1 / (w * C)) * ((1 : F) / (1 / (w * L))) := by
            rw [div_eq_mul_inv (1 / (w * C)) (1 / (w * L)),
                div_eq_mul_inv (1 : F) (1 / (w * L)), one_mul]
        _ = (1 / (w * C)) * ((w * L) / 1) := by rw [m46_one_div_div m46_one_ne_zero hwL_ne]
        _ = (1 * (w * L)) / ((w * C) * 1) := m46_div_mul_div hwC_ne m46_one_ne_zero
        _ = (w * L) / (w * C) := by rw [one_mul, mul_one]
        _ = (w / w) * (L / C) := (m46_div_mul_div hw_ne hC_ne).symm
        _ = L / C := by rw [m46_div_self hw_ne, one_mul]
    rw [h_ratio]
  have h_cutoff_prod : (4 / (L * C)) * (1 / (4 * (L * C))) = 1 / sq (L * C) := by
    unfold sq
    calc (4 / (L * C)) * (1 / (4 * (L * C)))
      _ = (4 * 1) / ((L * C) * (4 * (L * C))) := m46_div_mul_div hLC_ne h4LC_ne
      _ = (4 * 1) / (4 * ((L * C) * (L * C))) := by
          rw [← mul_assoc (L * C) 4 (L * C), mul_comm (L * C) 4,
              mul_assoc 4 (L * C) (L * C)]
      _ = (4 / 4) * (1 / ((L * C) * (L * C))) :=
          (m46_div_mul_div four_ne_zero (mul_ne_zero hLC_ne hLC_ne)).symm
      _ = 1 / ((L * C) * (L * C)) := by rw [m46_div_self four_ne_zero, one_mul]
  have h_disc : sq T_CL.A - 1 = (u / 4) * (u - 4) := by
    rw [h_A]
    exact m46_one_sub_half_discriminant u
  have h_one_sub_sq : 1 - sq T_CL.A = (u / 4) * (4 - u) := by
    rw [← neg_sub (sq T_CL.A) 1, h_disc, ← mul_neg, neg_sub]
  have h_one_sub_u4 : 1 - u / 4 = (4 - u) / 4 := by
    rw [m46_sub_div, m46_div_self four_ne_zero]
  have h_A_add_one : T_CL.A - (-1) = (4 - u) / 2 := by
    rw [h_A, m46_sub_div, m46_four_div_two]
    calc (1 - u / 2) - (-1)
      _ = (1 + (-(u / 2))) + 1 := by rw [sub_eq_add_neg, sub_eq_add_neg, neg_neg]
      _ = (1 + 1) + (-(u / 2)) := by
          rw [add_assoc 1 (-(u / 2)) 1, add_comm (-(u / 2)) 1, ← add_assoc 1 1 (-(u / 2))]
      _ = 2 - u / 2 := (sub_eq_add_neg 2 (u / 2)).symm
  refine ⟨h_det, h_A, h_D, h_zb, h_cutoff_prod, ?_, ?_, ?_⟩
  · intro h_low_w
    have h_4s_lt_1 : 4 * s < 1 := by
      have h1 : sq w * (4 * (L * C)) < 1 := (m46_lt_div_iff_of_pos h4LC_pos).mp h_low_w
      have h_re : sq w * (4 * (L * C)) = 4 * s := by
        rw [← mul_assoc (sq w) 4 (L * C), mul_comm (sq w) 4, mul_assoc 4 (sq w) (L * C), hs_assoc]
      rw [← h_re]
      exact h1
    have h4_lt_u : 4 < u := (m46_lt_div_iff_of_pos hs_pos).mpr h_4s_lt_1
    have hu_sub_4_pos : (0 : F) < u - 4 := sub_pos_of_lt h4_lt_u
    have hA_lt_neg1 : T_CL.A < -1 := by
      apply lt_of_sub_pos
      have h_neg : (-1 : F) - T_CL.A = (u - 4) / 2 := by
        rw [← neg_sub T_CL.A (-1), h_A_add_one, ← m46_neg_div, neg_sub]
      rw [h_neg]
      exact div_pos hu_sub_4_pos two_pos
    have hdisc_pos : (0 : F) < sq T_CL.A - 1 := by
      rw [h_disc]
      exact OrderedField.mul_pos hu4_pos hu_sub_4_pos
    have hzb_neg : Z_CL_sq < 0 := by
      rw [h_zb, h_one_sub_u4]
      have h_fac_neg : (4 - u) / 4 < 0 := by
        rw [← neg_sub u 4, m46_neg_div]
        exact m46_neg_lt_zero_of_pos (div_pos hu_sub_4_pos four_pos)
      exact m46_mul_neg_of_pos_of_neg hL_div_C_pos h_fac_neg
    exact ⟨hA_lt_neg1, hdisc_pos, hzb_neg⟩
  · intro h_cut_w
    have h_4s_eq_1 : 4 * s = 1 := by
      have h1 : (4 * (L * C)) * sq w = 1 := (eq_div_iff_mul_eq h4LC_ne).mp h_cut_w
      calc 4 * s
        _ = 4 * (sq w * (L * C)) := by rw [hs_assoc]
        _ = (4 * (L * C)) * sq w := by
            rw [mul_comm (sq w) (L * C), ← mul_assoc 4 (L * C) (sq w)]
        _ = 1 := h1
    have hu_eq_4 : u = 4 := ((eq_div_iff_mul_eq hs_ne).mpr (by rw [mul_comm s 4]; exact h_4s_eq_1)).symm
    have hA_cut : T_CL.A = -1 := by
      rw [h_A, hu_eq_4, m46_four_div_two, m46_one_sub_two]
    have hdisc_cut : sq T_CL.A - 1 = 0 := by
      rw [h_disc, hu_eq_4, sub_self, mul_zero]
    have hzb_cut : Z_CL_sq = 0 := by
      rw [h_zb, hu_eq_4, m46_div_self four_ne_zero, sub_self, mul_zero]
    exact ⟨hA_cut, hdisc_cut, hzb_cut⟩
  · intro h_high_w
    have h_1_lt_4s : 1 < 4 * s := by
      have h1 : 1 < sq w * (4 * (L * C)) := (m46_div_lt_iff_of_pos h4LC_pos).mp h_high_w
      have h_re : sq w * (4 * (L * C)) = 4 * s := by
        rw [← mul_assoc (sq w) 4 (L * C), mul_comm (sq w) 4, mul_assoc 4 (sq w) (L * C), hs_assoc]
      rw [← h_re]
      exact h1
    have hu_lt_4 : u < 4 := (m46_div_lt_iff_of_pos hs_pos).mpr h_1_lt_4s
    have h4_sub_u_pos : (0 : F) < 4 - u := sub_pos_of_lt hu_lt_4
    have h_gt_neg1 : (-1 : F) < T_CL.A := by
      apply lt_of_sub_pos
      rw [h_A_add_one]
      exact div_pos h4_sub_u_pos two_pos
    have h_lt_1 : T_CL.A < 1 := by
      apply lt_of_sub_pos
      rw [h_A, m46_sub_sub_self]
      exact hu2_pos
    have h_sq_lt_1 : sq T_CL.A < 1 := by
      apply lt_of_sub_pos
      rw [h_one_sub_sq]
      exact OrderedField.mul_pos hu4_pos h4_sub_u_pos
    have h_zb_pos : (0 : F) < Z_CL_sq := by
      rw [h_zb, h_one_sub_u4]
      exact OrderedField.mul_pos hL_div_C_pos (div_pos h4_sub_u_pos four_pos)
    exact ⟨h_gt_neg1, h_lt_1, h_sq_lt_1, h_zb_pos⟩

end SymplecticABCDAndBlochFloquetModule
