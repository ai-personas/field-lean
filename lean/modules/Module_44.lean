/-! ## Module 44: Emergent `√3`-Free Clarke-Park Three-Phase Power Invariance, Ferraris-Tesla Constant Instantaneous Polyphase Power, Neutral-Wire Elimination, & Synchronous `dq0` Rotating-Field Motor Conservation -/

section PolyphaseClarkeParkAndRotatingFieldModule

variable {F : Type u} [OrderedField F]

/-! ### 44.1 `√3`-Free Field Arithmetic & Eisenstein-Clarke Bilinear Factorization Helpers -/

private theorem m44_one_ne_zero : (1 : F) ≠ 0 :=
  ne_of_gt OrderedField.zero_lt_one

private theorem m44_three_ne_zero : (3 : F) ≠ 0 :=
  ne_of_gt three_pos

private theorem m44_eq_of_mul_left_cancel {k a b : F} (hk : k ≠ 0) (h : k * a = k * b) : a = b := by
  apply eq_of_mul_right_cancel hk
  rw [mul_comm a k, h, mul_comm k b]

private theorem m44_two_mul (a : F) : (2 : F) * a = a + a := by
  show (1 + 1) * a = a + a
  rw [add_mul, one_mul]

private theorem m44_mul_two (a : F) : a * (2 : F) = a + a := by
  rw [mul_comm, m44_two_mul]

private theorem m44_three_mul (a : F) : (3 : F) * a = (a + a) + a := by
  show ((1 + 1) + 1) * a = (a + a) + a
  rw [add_mul, add_mul, one_mul]

theorem m44_mul_three (a : F) : a * (3 : F) = (a + a) + a := by
  rw [mul_comm, m44_three_mul]

private theorem m44_two_mul_two : (2 : F) * 2 = 4 := by
  show (2 : F) * (1 + 1) = (1 + 1) + (1 + 1)
  rw [mul_add, mul_one]
  rfl

private theorem m44_one_add_three : (1 : F) + 3 = 4 := by
  show (1 : F) + ((1 + 1) + 1) = (1 + 1) + (1 + 1)
  rw [← add_assoc (1 : F) (1 + 1) 1, add_comm (1 : F) (1 + 1), add_assoc (1 + 1 : F) 1 1]

theorem m44_three_halves_mul_three : ((3 : F) / 2) * 3 = (3 * 3) / 2 := by
  apply eq_of_mul_right_cancel two_ne_zero
  rw [div_mul_cancel _ two_ne_zero,
      mul_assoc ((3 : F) / 2) 3 2, mul_comm (3 : F) 2,
      ← mul_assoc ((3 : F) / 2) 2 3, div_mul_cancel (3 : F) two_ne_zero]

private theorem m44_add_div (a b c : F) : a / c + b / c = (a + b) / c := by
  rw [div_eq_mul_inv a c, div_eq_mul_inv b c, ← add_mul, ← div_eq_mul_inv]

private theorem m44_sub_div (a b c : F) : a / c - b / c = (a - b) / c := by
  rw [div_eq_mul_inv a c, div_eq_mul_inv b c, ← sub_mul, ← div_eq_mul_inv]

private theorem m44_neg_div (a c : F) : -(a / c) = (-a) / c := by
  rw [div_eq_mul_inv, ← neg_mul, ← div_eq_mul_inv]

private theorem m44_div_self {c : F} (hc : c ≠ 0) : c / c = 1 := by
  rw [div_eq_mul_inv, mul_inv_cancel hc]

private theorem m44_zero_div (c : F) : (0 : F) / c = 0 := by
  rw [div_eq_mul_inv, zero_mul]

private theorem m44_div_one (a : F) : a / (1 : F) = a := by
  apply eq_of_mul_right_cancel m44_one_ne_zero
  rw [div_mul_cancel a m44_one_ne_zero, mul_one]

private theorem m44_inv_mul {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    inv (a * b) = inv a * inv b := by
  apply m44_eq_of_mul_left_cancel (mul_ne_zero ha hb)
  rw [mul_inv_cancel (mul_ne_zero ha hb)]
  apply Eq.symm
  calc (a * b) * (inv a * inv b)
    _ = (a * inv a) * (b * inv b) := mul_mul_mul_comm a b (inv a) (inv b)
    _ = 1 * 1 := by rw [mul_inv_cancel ha, mul_inv_cancel hb]
    _ = 1 := one_mul 1

private theorem m44_div_mul_div {a b c d : F} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  rw [div_eq_mul_inv a b, div_eq_mul_inv c d, mul_mul_mul_comm a (inv b) c (inv d),
      ← m44_inv_mul hb hd, ← div_eq_mul_inv]

private theorem m44_sq_div {a b : F} (hb : b ≠ 0) :
    sq (a / b) = sq a / sq b := by
  unfold sq
  exact m44_div_mul_div hb hb

private theorem m44_sq_mul (a b : F) : sq (a * b) = sq a * sq b := by
  unfold sq
  exact mul_mul_mul_comm a b a b

private theorem m44_sq_neg (a : F) : sq (-a) = sq a := by
  unfold sq
  exact neg_mul_neg a a

private theorem m44_sq_one : sq (1 : F) = 1 := by
  unfold sq
  exact one_mul 1

private theorem m44_sq_zero : sq (0 : F) = 0 := by
  unfold sq
  exact zero_mul 0

private theorem m44_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) :
    (0 : F) ≤ a / b := by
  rw [div_eq_mul_inv]
  exact mul_nonneg ha (le_of_lt (inv_pos hb))

private theorem m44_add_right_comm (a b c : F) : (a + b) + c = (a + c) + b := by
  rw [add_assoc, add_comm b c, ← add_assoc]

private theorem m44_add_left_comm (a b c : F) : a + (b + c) = b + (a + c) := by
  rw [← add_assoc, add_comm a b, add_assoc]

theorem m44_sub_sub_eq_sub_add (a b c : F) : (a - b) - c = a - (b + c) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← neg_add, ← sub_eq_add_neg]

theorem m44_add_sub_assoc (a b c : F) : a + (b - c) = (a + b) - c := by
  rw [sub_eq_add_neg, ← add_assoc, ← sub_eq_add_neg]

theorem m44_sub_add_eq_add_sub (a b c : F) : (a - b) + c = (a + c) - b := by
  rw [sub_eq_add_neg, m44_add_right_comm, ← sub_eq_add_neg]

theorem m44_sub_sub_neg (a b c : F) : a - (b - c) = (a - b) + c := by
  calc a - (b - c)
    _ = a + (c - b) := by rw [sub_eq_add_neg a (b - c), neg_sub]
    _ = (a + c) - b := m44_add_sub_assoc a c b
    _ = (a - b) + c := (m44_sub_add_eq_add_sub a b c).symm

private theorem m44_add_add_sub_cancel (a b : F) : (a + b) + (a - b) = 2 * a := by
  calc (a + b) + (a - b)
    _ = a + (b + (a - b)) := add_assoc a b (a - b)
    _ = a + ((a - b) + b) := by rw [add_comm b (a - b)]
    _ = a + a := by rw [sub_add_cancel]
    _ = 2 * a := (m44_two_mul a).symm

private theorem m44_add_sub_sub_cancel (a b : F) : (a + b) - (a - b) = 2 * b := by
  calc (a + b) - (a - b)
    _ = ((b + a) - a) + b := by rw [m44_sub_sub_neg, add_comm a b]
    _ = b + b := by rw [add_sub_cancel]
    _ = 2 * b := (m44_two_mul b).symm

theorem m44_three_diff_decomp (a1 a0 b1 b0 c1 c0 : F) :
    ((a1 + b1) + c1) - ((a0 + b0) + c0) = ((a1 - a0) + (b1 - b0)) + (c1 - c0) := by
  rw [← sub_add_sub_comm (a1 + b1) (a0 + b0) c1 c0,
      ← sub_add_sub_comm a1 a0 b1 b0]

private theorem m44_binom_add_mul_add (u1 v1 u2 v2 : F) :
    (u1 + v1) * (u2 + v2) = (u1 * u2 + v1 * v2) + (u1 * v2 + v1 * u2) := by
  calc (u1 + v1) * (u2 + v2)
    _ = (u1 * u2 + v1 * u2) + (u1 * v2 + v1 * v2) := by
        rw [mul_add, add_mul, add_mul]
    _ = (u1 * u2 + v1 * u2) + (v1 * v2 + u1 * v2) := by
        rw [add_comm (u1 * v2) (v1 * v2)]
    _ = (u1 * u2 + v1 * v2) + (v1 * u2 + u1 * v2) :=
        add_add_add_comm (u1 * u2) (v1 * u2) (v1 * v2) (u1 * v2)
    _ = (u1 * u2 + v1 * v2) + (u1 * v2 + v1 * u2) := by
        rw [add_comm (v1 * u2) (u1 * v2)]

private theorem m44_binom_sub_mul_sub (u1 v1 u2 v2 : F) :
    (u1 - v1) * (u2 - v2) = (u1 * u2 + v1 * v2) - (u1 * v2 + v1 * u2) := by
  calc (u1 - v1) * (u2 - v2)
    _ = (u1 * u2 - v1 * u2) - (u1 * v2 - v1 * v2) := by
        rw [mul_sub, sub_mul, sub_mul]
    _ = ((u1 * u2 - v1 * u2) - u1 * v2) + v1 * v2 :=
        m44_sub_sub_neg (u1 * u2 - v1 * u2) (u1 * v2) (v1 * v2)
    _ = (u1 * u2 - (v1 * u2 + u1 * v2)) + v1 * v2 := by
        rw [m44_sub_sub_eq_sub_add]
    _ = (u1 * u2 + v1 * v2) - (u1 * v2 + v1 * u2) := by
        rw [m44_sub_add_eq_add_sub, add_comm (v1 * u2) (u1 * v2)]

theorem m44_bilinear_symm_pair (m1 d1 m2 d2 : F) :
    (m1 + d1) * (m2 + d2) + (m1 - d1) * (m2 - d2) = 2 * (m1 * m2 + d1 * d2) := by
  rw [m44_binom_add_mul_add, m44_binom_sub_mul_sub]
  exact m44_add_add_sub_cancel (m1 * m2 + d1 * d2) (m1 * d2 + d1 * m2)

theorem m44_clarke_zero_alpha_bilinear (v0 vA i0 iA : F) :
    4 * ((v0 + vA) * (i0 + iA)) + 2 * ((2 * v0 - vA) * (2 * i0 - iA)) =
      (4 * 3) * (v0 * i0) + (2 * 3) * (vA * iA) := by
  let P0 := v0 * i0
  let PA := vA * iA
  let C := v0 * iA + vA * i0
  have h1 : (v0 + vA) * (i0 + iA) = (P0 + PA) + C :=
    m44_binom_add_mul_add v0 vA i0 iA
  have h_2v0_2i0 : (2 * v0) * (2 * i0) = 4 * P0 := by
    calc (2 * v0) * (2 * i0)
      _ = (2 * 2) * (v0 * i0) := mul_mul_mul_comm 2 v0 2 i0
      _ = 4 * P0 := by rw [m44_two_mul_two]
  have h_cross2 : (2 * v0) * iA + vA * (2 * i0) = 2 * C := by
    calc (2 * v0) * iA + vA * (2 * i0)
      _ = 2 * (v0 * iA) + 2 * (vA * i0) := by
          rw [mul_assoc 2 v0 iA, ← mul_assoc vA 2 i0, mul_comm vA 2, mul_assoc 2 vA i0]
      _ = 2 * C := (mul_add 2 (v0 * iA) (vA * i0)).symm
  have h2 : (2 * v0 - vA) * (2 * i0 - iA) = (4 * P0 + PA) - 2 * C := by
    rw [m44_binom_sub_mul_sub, h_2v0_2i0, h_cross2]
  have h_2_mul_2C : 2 * (2 * C) = 4 * C := by
    rw [← mul_assoc 2 2 C, m44_two_mul_two]
  have h_sum_no_cross :
      4 * ((P0 + PA) + C) + 2 * ((4 * P0 + PA) - 2 * C) =
        4 * (P0 + PA) + 2 * (4 * P0 + PA) := by
    rw [mul_add 4 (P0 + PA) C, mul_sub 2 (4 * P0 + PA) (2 * C), h_2_mul_2C,
        add_assoc (4 * (P0 + PA)) (4 * C) (2 * (4 * P0 + PA) - 4 * C),
        add_comm (4 * C) (2 * (4 * P0 + PA) - 4 * C), sub_add_cancel]
  have h_collect :
      4 * (P0 + PA) + 2 * (4 * P0 + PA) = (4 * 3) * P0 + (2 * 3) * PA := by
    have h_p0 : 4 * P0 + 2 * (4 * P0) = (4 * 3) * P0 := by
      calc 4 * P0 + 2 * (4 * P0)
        _ = 4 * P0 + (4 * P0 + 4 * P0) := by rw [m44_two_mul]
        _ = ((4 * P0 + 4 * P0) + 4 * P0) := add_comm (4 * P0) (4 * P0 + 4 * P0)
        _ = 3 * (4 * P0) := (m44_three_mul (4 * P0)).symm
        _ = (4 * 3) * P0 := by rw [← mul_assoc 3 4 P0, mul_comm 3 4]
    have h_pa : 4 * PA + 2 * PA = (2 * 3) * PA := by
      calc 4 * PA + 2 * PA
        _ = (2 * 2) * PA + (2 * 1) * PA := by rw [m44_two_mul_two, mul_one]
        _ = (2 * 2 + 2 * 1) * PA := (add_mul (2 * 2) (2 * 1) PA).symm
        _ = (2 * (2 + 1)) * PA := by rw [← mul_add 2 2 1]
        _ = (2 * 3) * PA := rfl
    rw [mul_add 4 P0 PA, mul_add 2 (4 * P0) PA, add_add_add_comm, h_p0, h_pa]
  rw [h1, h2, h_sum_no_cross, h_collect]

/-- **Universal Eisenstein-Park $\mathbb{Q}(\sqrt{-3})$ Bilinear Composition Identity**:
    Without requiring `√3 ∈ F`, the `(1, 3)`-weighted bilinear form `x1 * x2 + 3 * (y1 * y2)` is
    multiplicatively scaled by `sq a + 3 * sq b` under the rational Eisenstein rotation
    `(x, y) ↦ (a * x + 3 * b * y, -(b * x) + a * y)`. -/
theorem m44_eisenstein_park_bilinear (a b x1 y1 x2 y2 : F) :
    (a * x1 + 3 * b * y1) * (a * x2 + 3 * b * y2) +
      3 * ((-(b * x1) + a * y1) * (-(b * x2) + a * y2)) =
    (sq a + 3 * sq b) * (x1 * x2 + 3 * (y1 * y2)) := by
  let C := (a * b) * (x1 * y2 + y1 * x2)
  have h_d_prod :
      (a * x1 + 3 * b * y1) * (a * x2 + 3 * b * y2) =
        (sq a * (x1 * x2) + (3 * sq b) * (3 * (y1 * y2))) + 3 * C := by
    have h_ax : (a * x1) * (a * x2) = sq a * (x1 * x2) :=
      mul_mul_mul_comm a x1 a x2
    have h_by : (3 * b * y1) * (3 * b * y2) = (3 * sq b) * (3 * (y1 * y2)) := by
      have h_3b : (3 * b) * (3 * b) = (3 * sq b) * 3 := by
        unfold sq
        calc (3 * b) * (3 * b)
          _ = (3 * 3) * (b * b) := mul_mul_mul_comm 3 b 3 b
          _ = 3 * (3 * (b * b)) := mul_assoc 3 3 (b * b)
          _ = 3 * ((b * b) * 3) := by rw [mul_comm 3 (b * b)]
          _ = (3 * (b * b)) * 3 := (mul_assoc 3 (b * b) 3).symm
      calc (3 * b * y1) * (3 * b * y2)
        _ = ((3 * b) * (3 * b)) * (y1 * y2) := mul_mul_mul_comm (3 * b) y1 (3 * b) y2
        _ = ((3 * sq b) * 3) * (y1 * y2) := by rw [h_3b]
        _ = (3 * sq b) * (3 * (y1 * y2)) := mul_assoc (3 * sq b) 3 (y1 * y2)
    have h_cr1 : (a * x1) * (3 * b * y2) = 3 * ((a * b) * (x1 * y2)) := by
      calc (a * x1) * (3 * b * y2)
        _ = (a * (3 * b)) * (x1 * y2) := mul_mul_mul_comm a x1 (3 * b) y2
        _ = (3 * (a * b)) * (x1 * y2) := by
            rw [← mul_assoc a 3 b, mul_comm a 3, mul_assoc 3 a b]
        _ = 3 * ((a * b) * (x1 * y2)) := mul_assoc 3 (a * b) (x1 * y2)
    have h_cr2 : (3 * b * y1) * (a * x2) = 3 * ((a * b) * (y1 * x2)) := by
      calc (3 * b * y1) * (a * x2)
        _ = ((3 * b) * a) * (y1 * x2) := mul_mul_mul_comm (3 * b) y1 a x2
        _ = (3 * (a * b)) * (y1 * x2) := by
            rw [mul_assoc 3 b a, mul_comm b a]
        _ = 3 * ((a * b) * (y1 * x2)) := mul_assoc 3 (a * b) (y1 * x2)
    rw [m44_binom_add_mul_add, h_ax, h_by, h_cr1, h_cr2,
        ← mul_add 3 ((a * b) * (x1 * y2)) ((a * b) * (y1 * x2)),
        ← mul_add (a * b) (x1 * y2) (y1 * x2)]
  have h_q_rewrite : ∀ u v : F, -(u) + v = v - u := by
    intro u v
    rw [add_comm, ← sub_eq_add_neg]
  have h_q_prod :
      3 * ((-(b * x1) + a * y1) * (-(b * x2) + a * y2)) =
        (sq a * (3 * (y1 * y2)) + (3 * sq b) * (x1 * x2)) - 3 * C := by
    have h_ay : (a * y1) * (a * y2) = sq a * (y1 * y2) :=
      mul_mul_mul_comm a y1 a y2
    have h_bx : (b * x1) * (b * x2) = sq b * (x1 * x2) :=
      mul_mul_mul_comm b x1 b x2
    have h_cr : (a * y1) * (b * x2) + (b * x1) * (a * y2) = C := by
      have hc1 : (a * y1) * (b * x2) = (a * b) * (y1 * x2) :=
        mul_mul_mul_comm a y1 b x2
      have hc2 : (b * x1) * (a * y2) = (a * b) * (x1 * y2) := by
        rw [mul_mul_mul_comm b x1 a y2, mul_comm b a]
      rw [hc1, hc2, add_comm ((a * b) * (y1 * x2)) ((a * b) * (x1 * y2)),
          ← mul_add (a * b) (x1 * y2) (y1 * x2)]
    rw [h_q_rewrite (b * x1) (a * y1), h_q_rewrite (b * x2) (a * y2),
        m44_binom_sub_mul_sub, h_ay, h_bx, h_cr,
        mul_sub 3 (sq a * (y1 * y2) + sq b * (x1 * x2)) C,
        mul_add 3 (sq a * (y1 * y2)) (sq b * (x1 * x2)),
        ← mul_assoc 3 (sq a) (y1 * y2), mul_comm 3 (sq a), mul_assoc (sq a) 3 (y1 * y2),
        ← mul_assoc 3 (sq b) (x1 * x2)]
  rw [h_d_prod, h_q_prod,
      add_assoc (sq a * (x1 * x2) + (3 * sq b) * (3 * (y1 * y2))) (3 * C) _,
      add_comm (3 * C) ((sq a * (3 * (y1 * y2)) + (3 * sq b) * (x1 * x2)) - 3 * C),
      sub_add_cancel]
  calc (sq a * (x1 * x2) + (3 * sq b) * (3 * (y1 * y2))) +
        (sq a * (3 * (y1 * y2)) + (3 * sq b) * (x1 * x2))
    _ = (sq a * (x1 * x2) + (3 * sq b) * (3 * (y1 * y2))) +
        ((3 * sq b) * (x1 * x2) + sq a * (3 * (y1 * y2))) := by
        rw [add_comm (sq a * (3 * (y1 * y2))) ((3 * sq b) * (x1 * x2))]
    _ = (sq a * (x1 * x2) + (3 * sq b) * (x1 * x2)) +
        ((3 * sq b) * (3 * (y1 * y2)) + sq a * (3 * (y1 * y2))) :=
        add_add_add_comm _ _ _ _
    _ = (sq a + 3 * sq b) * (x1 * x2) + (sq a + 3 * sq b) * (3 * (y1 * y2)) := by
        rw [← add_mul (sq a) (3 * sq b) (x1 * x2),
            add_comm ((3 * sq b) * (3 * (y1 * y2))) (sq a * (3 * (y1 * y2))),
            ← add_mul (sq a) (3 * sq b) (3 * (y1 * y2))]
    _ = (sq a + 3 * sq b) * (x1 * x2 + 3 * (y1 * y2)) :=
        (mul_add (sq a + 3 * sq b) (x1 * x2) (3 * (y1 * y2))).symm

/-- Companion skew-bilinear Eisenstein-Park identity for quadrature reactive cross-power:
    `vq_scaled * id - vd * iq_scaled = (sq a + 3 * sq b) * (y1 * x2 - x1 * y2)`. -/
theorem m44_eisenstein_park_skew (a b x1 y1 x2 y2 : F) :
    (-(b * x1) + a * y1) * (a * x2 + 3 * b * y2) -
      (a * x1 + 3 * b * y1) * (-(b * x2) + a * y2) =
    (sq a + 3 * sq b) * (y1 * x2 - x1 * y2) := by
  have h_q_rewrite : ∀ u v : F, -(u) + v = v - u := by
    intro u v
    rw [add_comm, ← sub_eq_add_neg]
  rw [h_q_rewrite (b * x1) (a * y1), h_q_rewrite (b * x2) (a * y2)]
  have h_first :
      (a * y1 - b * x1) * (a * x2 + 3 * b * y2) =
        (sq a * (y1 * x2) - (3 * sq b) * (x1 * y2)) +
        ((a * b) * (3 * (y1 * y2)) - (a * b) * (x1 * x2)) := by
    have p1 : (a * y1) * (a * x2) = sq a * (y1 * x2) := mul_mul_mul_comm a y1 a x2
    have p2 : (b * x1) * (3 * b * y2) = (3 * sq b) * (x1 * y2) := by
      calc (b * x1) * (3 * b * y2)
        _ = (b * (3 * b)) * (x1 * y2) := mul_mul_mul_comm b x1 (3 * b) y2
        _ = (3 * sq b) * (x1 * y2) := by
            unfold sq
            rw [← mul_assoc b 3 b, mul_comm b 3, mul_assoc 3 b b]
    have p3 : (a * y1) * (3 * b * y2) = (a * b) * (3 * (y1 * y2)) := by
      calc (a * y1) * (3 * b * y2)
        _ = (a * (3 * b)) * (y1 * y2) := mul_mul_mul_comm a y1 (3 * b) y2
        _ = ((a * b) * 3) * (y1 * y2) := by
            rw [← mul_assoc a 3 b, mul_comm a 3, mul_assoc 3 a b, mul_comm 3 (a * b)]
        _ = (a * b) * (3 * (y1 * y2)) := mul_assoc (a * b) 3 (y1 * y2)
    have p4 : (b * x1) * (a * x2) = (a * b) * (x1 * x2) := by
      rw [mul_mul_mul_comm b x1 a x2, mul_comm b a]
    calc (a * y1 - b * x1) * (a * x2 + 3 * b * y2)
      _ = ((a * y1) * (a * x2) - (b * x1) * (a * x2)) +
          ((a * y1) * (3 * b * y2) - (b * x1) * (3 * b * y2)) := by
          rw [mul_add, sub_mul, sub_mul]
      _ = (sq a * (y1 * x2) - (a * b) * (x1 * x2)) +
          ((a * b) * (3 * (y1 * y2)) - (3 * sq b) * (x1 * y2)) := by
          rw [p1, p2, p3, p4]
      _ = (sq a * (y1 * x2) + (a * b) * (3 * (y1 * y2))) -
          ((a * b) * (x1 * x2) + (3 * sq b) * (x1 * y2)) :=
          sub_add_sub_comm _ _ _ _
      _ = (sq a * (y1 * x2) + (a * b) * (3 * (y1 * y2))) -
          ((3 * sq b) * (x1 * y2) + (a * b) * (x1 * x2)) := by
          rw [add_comm ((a * b) * (x1 * x2)) ((3 * sq b) * (x1 * y2))]
      _ = (sq a * (y1 * x2) - (3 * sq b) * (x1 * y2)) +
          ((a * b) * (3 * (y1 * y2)) - (a * b) * (x1 * x2)) :=
          (sub_add_sub_comm _ _ _ _).symm
  have h_second :
      (a * x1 + 3 * b * y1) * (a * y2 - b * x2) =
        (sq a * (x1 * y2) - (3 * sq b) * (y1 * x2)) +
        ((a * b) * (3 * (y1 * y2)) - (a * b) * (x1 * x2)) := by
    have q1 : (a * x1) * (a * y2) = sq a * (x1 * y2) := mul_mul_mul_comm a x1 a y2
    have q2 : (3 * b * y1) * (b * x2) = (3 * sq b) * (y1 * x2) := by
      calc (3 * b * y1) * (b * x2)
        _ = ((3 * b) * b) * (y1 * x2) := mul_mul_mul_comm (3 * b) y1 b x2
        _ = (3 * sq b) * (y1 * x2) := by
            unfold sq
            rw [mul_assoc 3 b b]
    have q3 : (3 * b * y1) * (a * y2) = (a * b) * (3 * (y1 * y2)) := by
      calc (3 * b * y1) * (a * y2)
        _ = ((3 * b) * a) * (y1 * y2) := mul_mul_mul_comm (3 * b) y1 a y2
        _ = ((a * b) * 3) * (y1 * y2) := by
            rw [mul_assoc 3 b a, mul_comm b a, mul_comm 3 (a * b)]
        _ = (a * b) * (3 * (y1 * y2)) := mul_assoc (a * b) 3 (y1 * y2)
    have q4 : (a * x1) * (b * x2) = (a * b) * (x1 * x2) := mul_mul_mul_comm a x1 b x2
    calc (a * x1 + 3 * b * y1) * (a * y2 - b * x2)
      _ = ((a * x1) * (a * y2) + (3 * b * y1) * (a * y2)) -
          ((a * x1) * (b * x2) + (3 * b * y1) * (b * x2)) := by
          rw [mul_sub, add_mul, add_mul]
      _ = (sq a * (x1 * y2) + (a * b) * (3 * (y1 * y2))) -
          ((3 * sq b) * (y1 * x2) + (a * b) * (x1 * x2)) := by
          rw [q1, q2, q3, q4, add_comm ((a * b) * (x1 * x2)) ((3 * sq b) * (y1 * x2))]
      _ = (sq a * (x1 * y2) - (3 * sq b) * (y1 * x2)) +
          ((a * b) * (3 * (y1 * y2)) - (a * b) * (x1 * x2)) :=
          (sub_add_sub_comm _ _ _ _).symm
  have h_cancel_common : ∀ u v c : F, (u + c) - (v + c) = u - v := by
    intro u v c
    calc (u + c) - (v + c)
      _ = (u - v) + (c - c) := (sub_add_sub_comm u v c c).symm
      _ = u - v := by rw [sub_self, add_zero]
  rw [h_first, h_second, h_cancel_common]
  calc (sq a * (y1 * x2) - (3 * sq b) * (x1 * y2)) -
        (sq a * (x1 * y2) - (3 * sq b) * (y1 * x2))
    _ = ((sq a * (y1 * x2) - (3 * sq b) * (x1 * y2)) - sq a * (x1 * y2)) +
          (3 * sq b) * (y1 * x2) :=
        m44_sub_sub_neg _ _ _
    _ = (sq a * (y1 * x2) - ((3 * sq b) * (x1 * y2) + sq a * (x1 * y2))) +
          (3 * sq b) * (y1 * x2) := by
        rw [m44_sub_sub_eq_sub_add]
    _ = (sq a * (y1 * x2) + (3 * sq b) * (y1 * x2)) -
          (sq a * (x1 * y2) + (3 * sq b) * (x1 * y2)) := by
        rw [m44_sub_add_eq_add_sub, add_comm ((3 * sq b) * (x1 * y2)) (sq a * (x1 * y2))]
    _ = (sq a + 3 * sq b) * (y1 * x2) - (sq a + 3 * sq b) * (x1 * y2) := by
        rw [← add_mul (sq a) (3 * sq b) (y1 * x2), ← add_mul (sq a) (3 * sq b) (x1 * y2)]
    _ = (sq a + 3 * sq b) * (y1 * x2 - x1 * y2) :=
        (mul_sub (sq a + 3 * sq b) (y1 * x2) (x1 * y2)).symm

/-- Universal weighted discrete inductor / shaft energy-work step lemma (`i_bar = (i1 + i0) / 2`):
    `((k * L) * sq i1) / 2 - ((k * L) * sq i0) / 2 + dt * (k * (R * sq i_bar)) =
       dt * (k * (v_bar * i_bar)) + dt * (k * (e_mot * i_bar))`. -/
theorem m44_weighted_ind_axis_step
    {k L R dt v_bar e_mot i0 i1 i_bar : F}
    (h_mid : i_bar = (i1 + i0) / 2)
    (h_evol : L * (i1 - i0) = dt * ((v_bar - R * i_bar) + e_mot)) :
    (((k * L) * sq i1) / 2 - ((k * L) * sq i0) / 2) + dt * (k * (R * sq i_bar)) =
      dt * (k * (v_bar * i_bar)) + dt * (k * (e_mot * i_bar)) := by
  have h_quad :
      ((k * L) * sq i1) / 2 - ((k * L) * sq i0) / 2 =
        k * ((dt * ((v_bar - R * i_bar) + e_mot)) * i_bar) := by
    rw [midpoint_quadratic_diff (k * L) i1 i0, ← h_mid,
        mul_assoc k L (i1 - i0), h_evol, mul_assoc k (dt * ((v_bar - R * i_bar) + e_mot)) i_bar]
  have h_expand :
      k * ((dt * ((v_bar - R * i_bar) + e_mot)) * i_bar) =
        (dt * (k * (v_bar * i_bar)) - dt * (k * (R * sq i_bar))) + dt * (k * (e_mot * i_bar)) := by
    have h_dt_swap : ∀ x : F, k * ((dt * x) * i_bar) = dt * (k * (x * i_bar)) := by
      intro x
      calc k * ((dt * x) * i_bar)
        _ = k * (dt * (x * i_bar)) := by rw [mul_assoc dt x i_bar]
        _ = (k * dt) * (x * i_bar) := (mul_assoc k dt (x * i_bar)).symm
        _ = (dt * k) * (x * i_bar) := by rw [mul_comm k dt]
        _ = dt * (k * (x * i_bar)) := mul_assoc dt k (x * i_bar)
    rw [h_dt_swap ((v_bar - R * i_bar) + e_mot),
        add_mul (v_bar - R * i_bar) e_mot i_bar,
        sub_mul v_bar (R * i_bar) i_bar,
        mul_assoc R i_bar i_bar,
        mul_add k (v_bar * i_bar - R * (i_bar * i_bar)) (e_mot * i_bar),
        mul_sub k (v_bar * i_bar) (R * (i_bar * i_bar)),
        mul_add dt (k * (v_bar * i_bar) - k * (R * (i_bar * i_bar))) (k * (e_mot * i_bar)),
        mul_sub dt (k * (v_bar * i_bar)) (k * (R * (i_bar * i_bar)))]
    rfl
  rw [h_quad, h_expand,
      m44_add_right_comm
        (dt * (k * (v_bar * i_bar)) - dt * (k * (R * sq i_bar)))
        (dt * (k * (e_mot * i_bar)))
        (dt * (k * (R * sq i_bar))),
      sub_add_cancel]

/-! ### 44.2 Out-of-the-Blue `√3`-Free Rational Clarke (`αβ0`) Transformation, Exact Reconstruction, Bilinear Power Invariance, & Neutral-Wire Elimination -/

/-- Homopolar zero-sequence rational Clarke coordinate:
    `x₀ = ((x_a + x_b) + x_c) / 3`. -/
def clarkeZero (xa xb xc : F) : F :=
  ((xa + xb) + xc) / 3

/-- Direct stationary-axis (`α`) rational Clarke coordinate:
    `x_α = ((2 * x_a - x_b) - x_c) / 3`. -/
def clarkeAlpha (xa xb xc : F) : F :=
  ((2 * xa - xb) - xc) / 3

/-- `√3`-free scaled quadrature stationary-axis (`β / √3`) rational Clarke coordinate:
    `x_{β,sc} = (x_b - x_c) / 3` (purely rational over ANY `OrderedField F` without `√3`!). -/
def clarkeBetaScaled (_xa xb xc : F) : F :=
  (xb - xc) / 3

/-- Inverse Clarke phase-`a` reconstruction `x_a = x₀ + x_α`. -/
def invClarkeA (x0 x_alpha : F) : F :=
  x0 + x_alpha

/-- Inverse Clarke phase-`b` reconstruction `x_b = (x₀ - x_α / 2) + (3 / 2) * x_{β,sc}`. -/
def invClarkeB (x0 x_alpha x_beta_scaled : F) : F :=
  (x0 - x_alpha / 2) + (3 / 2) * x_beta_scaled

/-- Inverse Clarke phase-`c` reconstruction `x_c = (x₀ - x_α / 2) - (3 / 2) * x_{β,sc}`. -/
def invClarkeC (x0 x_alpha x_beta_scaled : F) : F :=
  (x0 - x_alpha / 2) - (3 / 2) * x_beta_scaled

/-- Three-phase neutral return-wire current `i_N = (i_a + i_b) + i_c`. -/
def neutralCurrent (ia ib ic : F) : F :=
  (ia + ib) + ic

/-- Total 4-wire three-phase line Ohmic copper dissipation with phase-wire resistance `R_ph`
    and neutral return-wire resistance `R_N`. -/
def fourWireCopperLoss (R_ph R_N ia ib ic : F) : F :=
  R_ph * ((sq ia + sq ib) + sq ic) + R_N * sq (neutralCurrent ia ib ic)

/-- Purely balanced 3-wire `(α, β)` line Ohmic copper dissipation with zero homopolar current. -/
def balancedThreeWireCopperLoss (R_ph i_alpha i_beta_scaled : F) : F :=
  ((3 / 2) * R_ph) * (sq i_alpha + 3 * sq i_beta_scaled)

theorem m44_clarke_mid_sum_bc (xa xb xc : F) :
    (clarkeZero xa xb xc - clarkeAlpha xa xb xc / 2) * 2 = xb + xc := by
  apply eq_of_mul_right_cancel m44_three_ne_zero
  have h1 : (clarkeZero xa xb xc * 2) * 3 = 2 * xa + 2 * (xb + xc) := by
    unfold clarkeZero
    calc ((((xa + xb) + xc) / 3) * 2) * 3
      _ = ((((xa + xb) + xc) / 3) * 3) * 2 := by
          rw [mul_assoc, mul_comm 2 3, ← mul_assoc]
      _ = ((xa + xb) + xc) * 2 := by rw [div_mul_cancel _ m44_three_ne_zero]
      _ = 2 * (xa + (xb + xc)) := by rw [mul_comm, add_assoc]
      _ = 2 * xa + 2 * (xb + xc) := mul_add 2 xa (xb + xc)
  have h2 : ((clarkeAlpha xa xb xc / 2) * 2) * 3 = 2 * xa - (xb + xc) := by
    rw [div_mul_cancel _ two_ne_zero]
    unfold clarkeAlpha
    rw [div_mul_cancel _ m44_three_ne_zero, m44_sub_sub_eq_sub_add]
  rw [sub_mul (clarkeZero xa xb xc) (clarkeAlpha xa xb xc / 2) 2, sub_mul, h1, h2]
  calc (2 * xa + 2 * (xb + xc)) - (2 * xa - (xb + xc))
    _ = ((2 * xa + 2 * (xb + xc)) - 2 * xa) + (xb + xc) :=
        m44_sub_sub_neg _ _ _
    _ = 2 * (xb + xc) + (xb + xc) := by
        rw [add_comm (2 * xa) (2 * (xb + xc)), add_sub_cancel]
    _ = ((xb + xc) + (xb + xc)) + (xb + xc) := by rw [m44_two_mul]
    _ = (xb + xc) * 3 := (m44_mul_three (xb + xc)).symm

theorem m44_clarke_diff_bc (_xa xb xc : F) :
    ((3 / 2) * clarkeBetaScaled _xa xb xc) * 2 = xb - xc := by
  unfold clarkeBetaScaled
  calc ((3 / 2) * ((xb - xc) / 3)) * 2
    _ = ((3 / 2) * 2) * ((xb - xc) / 3) := by
        rw [mul_assoc (3 / 2) ((xb - xc) / 3) 2, mul_comm ((xb - xc) / 3) 2,
            ← mul_assoc (3 / 2) 2 ((xb - xc) / 3)]
    _ = 3 * ((xb - xc) / 3) := by rw [div_mul_cancel 3 two_ne_zero]
    _ = xb - xc := mul_div_cancel_left (xb - xc) m44_three_ne_zero

/-- **Theorem 44.1 (`emergent_rational_clarke_reconstruction`)**:
    **Exact `√3`-Free Rational Clarke (`αβ0`) Inverse Reconstruction**:
    Over ANY `OrderedField F` (without `√3 ∈ F`), every arbitrary 3-phase vector `(xa, xb, xc : F)`
    is reconstructed identically from `(clarkeZero, clarkeAlpha, clarkeBetaScaled)`:
    - `xa = clarkeZero xa xb xc + clarkeAlpha xa xb xc`,
    - `xb = (clarkeZero xa xb xc - clarkeAlpha xa xb xc / 2) + (3 / 2) * clarkeBetaScaled xa xb xc`,
    - `xc = (clarkeZero xa xb xc - clarkeAlpha xa xb xc / 2) - (3 / 2) * clarkeBetaScaled xa xb xc`. -/
theorem emergent_rational_clarke_reconstruction (xa xb xc : F) :
    xa = clarkeZero xa xb xc + clarkeAlpha xa xb xc ∧
    xb = (clarkeZero xa xb xc - clarkeAlpha xa xb xc / 2) + (3 / 2) * clarkeBetaScaled xa xb xc ∧
    xc = (clarkeZero xa xb xc - clarkeAlpha xa xb xc / 2) - (3 / 2) * clarkeBetaScaled xa xb xc := by
  have h_xa : xa = clarkeZero xa xb xc + clarkeAlpha xa xb xc := by
    apply eq_of_mul_right_cancel m44_three_ne_zero
    unfold clarkeZero clarkeAlpha
    rw [m44_add_div, div_mul_cancel _ m44_three_ne_zero,
        add_assoc xa xb xc, m44_sub_sub_eq_sub_add,
        add_assoc xa (xb + xc) (2 * xa - (xb + xc)),
        add_comm (xb + xc) (2 * xa - (xb + xc)),
        sub_add_cancel, m44_two_mul, add_comm xa (xa + xa)]
    exact m44_mul_three xa
  have h_xb :
      xb = (clarkeZero xa xb xc - clarkeAlpha xa xb xc / 2) +
           (3 / 2) * clarkeBetaScaled xa xb xc := by
    apply eq_of_mul_right_cancel two_ne_zero
    rw [add_mul, m44_clarke_mid_sum_bc, m44_clarke_diff_bc,
        m44_add_add_sub_cancel, mul_comm xb 2]
  have h_xc :
      xc = (clarkeZero xa xb xc - clarkeAlpha xa xb xc / 2) -
           (3 / 2) * clarkeBetaScaled xa xb xc := by
    apply eq_of_mul_right_cancel two_ne_zero
    rw [sub_mul, m44_clarke_mid_sum_bc, m44_clarke_diff_bc,
        m44_add_sub_sub_cancel, mul_comm xc 2]
  exact ⟨h_xa, h_xb, h_xc⟩

/-- **Theorem 44.2 (`emergent_rational_clarke_inverse_bijection`)**:
    **Exact Two-Sided Rational Clarke Isomorphism (`F³ ≃ F³`)**:
    Synthesizing `(xa, xb, xc) := (invClarkeA x0 xA, invClarkeB x0 xA xB, invClarkeC x0 xA xB)`
    recovers `(clarkeZero, clarkeAlpha, clarkeBetaScaled) = (x0, xA, xB)` identically over ANY
    `OrderedField F`. -/
theorem emergent_rational_clarke_inverse_bijection (x0 x_alpha x_beta_scaled : F) :
    let xa := invClarkeA x0 x_alpha
    let xb := invClarkeB x0 x_alpha x_beta_scaled
    let xc := invClarkeC x0 x_alpha x_beta_scaled
    clarkeZero xa xb xc = x0 ∧
    clarkeAlpha xa xb xc = x_alpha ∧
    clarkeBetaScaled xa xb xc = x_beta_scaled := by
  intro xa xb xc
  have h_sum_bc : xb + xc = 2 * x0 - x_alpha := by
    unfold xb xc invClarkeB invClarkeC
    calc ((x0 - x_alpha / 2) + (3 / 2) * x_beta_scaled) +
          ((x0 - x_alpha / 2) - (3 / 2) * x_beta_scaled)
      _ = 2 * (x0 - x_alpha / 2) := m44_add_add_sub_cancel _ _
      _ = 2 * x0 - 2 * (x_alpha / 2) := mul_sub 2 x0 (x_alpha / 2)
      _ = 2 * x0 - x_alpha := by rw [mul_div_cancel_left x_alpha two_ne_zero]
  have h_diff_bc : xb - xc = 3 * x_beta_scaled := by
    unfold xb xc invClarkeB invClarkeC
    calc ((x0 - x_alpha / 2) + (3 / 2) * x_beta_scaled) -
          ((x0 - x_alpha / 2) - (3 / 2) * x_beta_scaled)
      _ = 2 * ((3 / 2) * x_beta_scaled) := m44_add_sub_sub_cancel _ _
      _ = (2 * (3 / 2)) * x_beta_scaled := (mul_assoc 2 (3 / 2) x_beta_scaled).symm
      _ = 3 * x_beta_scaled := by rw [mul_div_cancel_left 3 two_ne_zero]
  have h_z : clarkeZero xa xb xc = x0 := by
    apply eq_of_mul_right_cancel m44_three_ne_zero
    unfold clarkeZero
    rw [div_mul_cancel _ m44_three_ne_zero, add_assoc xa xb xc, h_sum_bc]
    unfold xa invClarkeA
    rw [add_comm x0 x_alpha, add_assoc x_alpha x0 (2 * x0 - x_alpha),
        m44_add_sub_assoc x0 (2 * x0) x_alpha,
        add_comm x_alpha ((x0 + 2 * x0) - x_alpha), sub_add_cancel,
        m44_two_mul, add_comm x0 (x0 + x0), ← m44_mul_three]
  have h_a : clarkeAlpha xa xb xc = x_alpha := by
    apply eq_of_mul_right_cancel m44_three_ne_zero
    unfold clarkeAlpha
    rw [div_mul_cancel _ m44_three_ne_zero, m44_sub_sub_eq_sub_add, h_sum_bc]
    unfold xa invClarkeA
    calc (2 * (x0 + x_alpha)) - (2 * x0 - x_alpha)
      _ = ((2 * x_alpha + 2 * x0) - 2 * x0) + x_alpha := by
          rw [mul_add, add_comm (2 * x0) (2 * x_alpha), m44_sub_sub_neg]
      _ = (x_alpha + x_alpha) + x_alpha := by rw [add_sub_cancel, m44_two_mul]
      _ = x_alpha * 3 := (m44_mul_three x_alpha).symm
  have h_b : clarkeBetaScaled xa xb xc = x_beta_scaled := by
    apply eq_of_mul_right_cancel m44_three_ne_zero
    unfold clarkeBetaScaled
    rw [div_mul_cancel _ m44_three_ne_zero, h_diff_bc, mul_comm 3 x_beta_scaled]
  exact ⟨h_z, h_a, h_b⟩

/-- **Theorem 44.3 (`emergent_rational_clarke_power_invariance`)**:
    **Out-of-the-Blue `√3`-Free Bilinear Instantaneous Three-Phase Power Invariance**:
    For ANY arbitrary unbalanced or harmonically distorted 3-phase voltages `(va, vb, vc : F)`
    and currents `(ia, ib, ic : F)` over ANY `OrderedField F`:
      `(va * ia + vb * ib) + vc * ic =
         3 * (clarkeZero va vb vc * clarkeZero ia ib ic) +
         (3 / 2) * (clarkeAlpha va vb vc * clarkeAlpha ia ib ic +
                    3 * (clarkeBetaScaled va vb vc * clarkeBetaScaled ia ib ic))`! -/
theorem emergent_rational_clarke_power_invariance (va vb vc ia ib ic : F) :
    (va * ia + vb * ib) + vc * ic =
      3 * (clarkeZero va vb vc * clarkeZero ia ib ic) +
      (3 / 2) * (clarkeAlpha va vb vc * clarkeAlpha ia ib ic +
                 3 * (clarkeBetaScaled va vb vc * clarkeBetaScaled ia ib ic)) := by
  let v0 := clarkeZero va vb vc
  let vA := clarkeAlpha va vb vc
  let vB := clarkeBetaScaled va vb vc
  let i0 := clarkeZero ia ib ic
  let iA := clarkeAlpha ia ib ic
  let iB := clarkeBetaScaled ia ib ic
  have hv := emergent_rational_clarke_reconstruction va vb vc
  have hi := emergent_rational_clarke_reconstruction ia ib ic
  have h_2mid : ∀ z a : F, (z - a / 2) * 2 = 2 * z - a := by
    intro z a
    rw [sub_mul, div_mul_cancel a two_ne_zero, mul_comm z 2]
  have h_2beta : ∀ b : F, ((3 / 2) * b) * 2 = 3 * b := by
    intro b
    rw [mul_assoc (3 / 2) b 2, mul_comm b 2, ← mul_assoc (3 / 2) 2 b,
        div_mul_cancel 3 two_ne_zero]
  have h_2vb : vb * 2 = (2 * v0 - vA) + 3 * vB := by
    calc vb * 2
      _ = ((v0 - vA / 2) + (3 / 2) * vB) * 2 := by rw [← hv.2.1]
      _ = (v0 - vA / 2) * 2 + ((3 / 2) * vB) * 2 := add_mul _ _ 2
      _ = (2 * v0 - vA) + 3 * vB := by rw [h_2mid, h_2beta]
  have h_2vc : vc * 2 = (2 * v0 - vA) - 3 * vB := by
    calc vc * 2
      _ = ((v0 - vA / 2) - (3 / 2) * vB) * 2 := by rw [← hv.2.2]
      _ = (v0 - vA / 2) * 2 - ((3 / 2) * vB) * 2 := sub_mul _ _ 2
      _ = (2 * v0 - vA) - 3 * vB := by rw [h_2mid, h_2beta]
  have h_2ib : ib * 2 = (2 * i0 - iA) + 3 * iB := by
    calc ib * 2
      _ = ((i0 - iA / 2) + (3 / 2) * iB) * 2 := by rw [← hi.2.1]
      _ = (i0 - iA / 2) * 2 + ((3 / 2) * iB) * 2 := add_mul _ _ 2
      _ = (2 * i0 - iA) + 3 * iB := by rw [h_2mid, h_2beta]
  have h_2ic : ic * 2 = (2 * i0 - iA) - 3 * iB := by
    calc ic * 2
      _ = ((i0 - iA / 2) - (3 / 2) * iB) * 2 := by rw [← hi.2.2]
      _ = (i0 - iA / 2) * 2 - ((3 / 2) * iB) * 2 := sub_mul _ _ 2
      _ = (2 * i0 - iA) - 3 * iB := by rw [h_2mid, h_2beta]
  have h_mul4_pair : ∀ x y : F, 4 * (x * y) = (x * 2) * (y * 2) := by
    intro x y
    calc 4 * (x * y)
      _ = (2 * 2) * (x * y) := by rw [← m44_two_mul_two]
      _ = (2 * x) * (2 * y) := mul_mul_mul_comm 2 2 x y
      _ = (x * 2) * (y * 2) := by rw [mul_comm 2 x, mul_comm 2 y]
  apply m44_eq_of_mul_left_cancel four_ne_zero
  have h_bc4 :
      4 * (vb * ib + vc * ic) =
        2 * ((2 * v0 - vA) * (2 * i0 - iA)) + (2 * 3) * (3 * (vB * iB)) := by
    have h_3vB_3iB : 2 * ((3 * vB) * (3 * iB)) = (2 * 3) * (3 * (vB * iB)) := by
      calc 2 * ((3 * vB) * (3 * iB))
        _ = 2 * ((3 * 3) * (vB * iB)) := by rw [mul_mul_mul_comm 3 vB 3 iB]
        _ = 2 * (3 * (3 * (vB * iB))) := by rw [mul_assoc 3 3 (vB * iB)]
        _ = (2 * 3) * (3 * (vB * iB)) := (mul_assoc 2 3 (3 * (vB * iB))).symm
    calc 4 * (vb * ib + vc * ic)
      _ = 4 * (vb * ib) + 4 * (vc * ic) := mul_add 4 (vb * ib) (vc * ic)
      _ = (vb * 2) * (ib * 2) + (vc * 2) * (ic * 2) := by
          rw [h_mul4_pair vb ib, h_mul4_pair vc ic]
      _ = ((2 * v0 - vA) + 3 * vB) * ((2 * i0 - iA) + 3 * iB) +
          ((2 * v0 - vA) - 3 * vB) * ((2 * i0 - iA) - 3 * iB) := by
          rw [h_2vb, h_2ib, h_2vc, h_2ic]
      _ = 2 * ((2 * v0 - vA) * (2 * i0 - iA) + (3 * vB) * (3 * iB)) :=
          m44_bilinear_symm_pair _ _ _ _
      _ = 2 * ((2 * v0 - vA) * (2 * i0 - iA)) + 2 * ((3 * vB) * (3 * iB)) :=
          mul_add 2 _ _
      _ = 2 * ((2 * v0 - vA) * (2 * i0 - iA)) + (2 * 3) * (3 * (vB * iB)) := by
          rw [h_3vB_3iB]
  have h_lhs4 :
      4 * ((va * ia + vb * ib) + vc * ic) =
        (4 * 3) * (v0 * i0) + (2 * 3) * (vA * iA + 3 * (vB * iB)) := by
    have h_va_eq : va = v0 + vA := hv.1
    have h_ia_eq : ia = i0 + iA := hi.1
    calc 4 * ((va * ia + vb * ib) + vc * ic)
      _ = 4 * (va * ia) + 4 * (vb * ib + vc * ic) := by
          rw [add_assoc (va * ia) (vb * ib) (vc * ic), mul_add]
      _ = 4 * ((v0 + vA) * (i0 + iA)) +
          (2 * ((2 * v0 - vA) * (2 * i0 - iA)) + (2 * 3) * (3 * (vB * iB))) := by
          rw [h_va_eq, h_ia_eq, h_bc4]
      _ = (4 * ((v0 + vA) * (i0 + iA)) + 2 * ((2 * v0 - vA) * (2 * i0 - iA))) +
          (2 * 3) * (3 * (vB * iB)) := (add_assoc _ _ _).symm
      _ = ((4 * 3) * (v0 * i0) + (2 * 3) * (vA * iA)) +
          (2 * 3) * (3 * (vB * iB)) := by
          rw [m44_clarke_zero_alpha_bilinear]
      _ = (4 * 3) * (v0 * i0) + (2 * 3) * (vA * iA + 3 * (vB * iB)) := by
          rw [add_assoc, ← mul_add (2 * 3) (vA * iA) (3 * (vB * iB))]
  have h_rhs4 :
      4 * (3 * (v0 * i0) + (3 / 2) * (vA * iA + 3 * (vB * iB))) =
        (4 * 3) * (v0 * i0) + (2 * 3) * (vA * iA + 3 * (vB * iB)) := by
    have h_4_32 : (4 : F) * (3 / 2) = 2 * 3 := by
      calc (4 : F) * (3 / 2)
        _ = ((2 : F) * 2) * (3 / 2) := by rw [← m44_two_mul_two]
        _ = (2 : F) * (2 * (3 / 2)) := mul_assoc (2 : F) 2 (3 / 2)
        _ = (2 : F) * 3 := by rw [mul_div_cancel_left (3 : F) two_ne_zero]
    rw [mul_add, ← mul_assoc 4 3 (v0 * i0), ← mul_assoc 4 (3 / 2) _, h_4_32]
  exact h_lhs4.trans h_rhs4.symm

/-- **Theorem 44.4 (`emergent_rational_clarke_norm_invariance`)**:
    **Exact Quadratic `√3`-Free Clarke `L²` Norm & Phase-Sum Square Identity**:
    For ANY 3-phase vector `(xa, xb, xc : F)`:
      `(sq xa + sq xb) + sq xc =
         3 * sq (clarkeZero xa xb xc) +
         (3 / 2) * (sq (clarkeAlpha xa xb xc) + 3 * sq (clarkeBetaScaled xa xb xc))`. -/
theorem emergent_rational_clarke_norm_invariance (xa xb xc : F) :
    (sq xa + sq xb) + sq xc =
      3 * sq (clarkeZero xa xb xc) +
      (3 / 2) * (sq (clarkeAlpha xa xb xc) + 3 * sq (clarkeBetaScaled xa xb xc)) :=
  emergent_rational_clarke_power_invariance xa xb xc xa xb xc

/-- **Theorem 44.5 (`emergent_three_phase_neutral_elimination_and_copper_saving`)**:
    **Balanced Zero-Neutral-Current Elimination & Minimum Copper-Loss Theorem**:
    For any 3-phase currents `(ia, ib, ic : F)`, voltages `(va, vb, vc : F)`, phase-wire
    resistance `R_ph`, and neutral return-wire resistance `R_N`:
    1. Return neutral current satisfies `neutralCurrent ia ib ic = 3 * clarkeZero ia ib ic`
       and vanishes identically (`neutralCurrent ia ib ic = 0`) **if and only if**
       `clarkeZero ia ib ic = 0`!
    2. Total 4-wire Ohmic copper loss decomposes orthogonally into balanced 3-wire `(α, β)` loss
       plus the homopolar zero-sequence penalty `(3 * R_ph + (3 * 3) * R_N) * sq (clarkeZero ia ib ic)`:
         `fourWireCopperLoss R_ph R_N ia ib ic =
            balancedThreeWireCopperLoss R_ph (clarkeAlpha ia ib ic) (clarkeBetaScaled ia ib ic) +
            (3 * R_ph + (3 * 3) * R_N) * sq (clarkeZero ia ib ic)`.
    3. Against ANY balanced 3-phase voltage (`clarkeZero va vb vc = 0`), homopolar current
       `clarkeZero ia ib ic` transfers **zero instantaneous electrical power**:
         `(va * ia + vb * ib) + vc * ic =
            (3 / 2) * (clarkeAlpha va vb vc * clarkeAlpha ia ib ic +
                       3 * (clarkeBetaScaled va vb vc * clarkeBetaScaled ia ib ic))`.
    4. Whenever `0 < R_ph`, `0 < R_N`, and `clarkeZero ia ib ic ≠ 0`, the homopolar copper-loss
       excess `(3 * R_ph + (3 * 3) * R_N) * sq (clarkeZero ia ib ic)` is **strictly positive**
       (`> 0`), strictly increasing total line loss over the neutral-free balanced 3-wire optimum! -/
theorem emergent_three_phase_neutral_elimination_and_copper_saving
    (R_ph R_N va vb vc ia ib ic : F) :
    let i0 := clarkeZero ia ib ic
    let iA := clarkeAlpha ia ib ic
    let iB := clarkeBetaScaled ia ib ic
    neutralCurrent ia ib ic = 3 * i0 ∧
    (neutralCurrent ia ib ic = 0 ↔ i0 = 0) ∧
    fourWireCopperLoss R_ph R_N ia ib ic =
      balancedThreeWireCopperLoss R_ph iA iB + (3 * R_ph + (3 * 3) * R_N) * sq i0 ∧
    (clarkeZero va vb vc = 0 →
      (va * ia + vb * ib) + vc * ic =
        (3 / 2) * (clarkeAlpha va vb vc * iA + 3 * (clarkeBetaScaled va vb vc * iB))) ∧
    ((0 : F) < R_ph → (0 : F) < R_N → i0 ≠ 0 →
      (0 : F) < (3 * R_ph + (3 * 3) * R_N) * sq i0 ∧
      balancedThreeWireCopperLoss R_ph iA iB < fourWireCopperLoss R_ph R_N ia ib ic) := by
  intro i0 iA iB
  have h_iN : neutralCurrent ia ib ic = 3 * i0 := by
    unfold neutralCurrent i0 clarkeZero
    exact (mul_div_cancel_left ((ia + ib) + ic) m44_three_ne_zero).symm
  have h_iff : neutralCurrent ia ib ic = 0 ↔ i0 = 0 := by
    rw [h_iN]
    constructor
    · intro h3
      apply m44_eq_of_mul_left_cancel m44_three_ne_zero
      rw [h3, mul_zero]
    · intro h0
      rw [h0, mul_zero]
  have h_loss :
      fourWireCopperLoss R_ph R_N ia ib ic =
        balancedThreeWireCopperLoss R_ph iA iB + (3 * R_ph + (3 * 3) * R_N) * sq i0 := by
    unfold fourWireCopperLoss balancedThreeWireCopperLoss
    have h_norm : (sq ia + sq ib) + sq ic = 3 * sq i0 + (3 / 2) * (sq iA + 3 * sq iB) :=
      emergent_rational_clarke_norm_invariance ia ib ic
    have h_sq_iN : sq (neutralCurrent ia ib ic) = (3 * 3) * sq i0 := by
      rw [h_iN, m44_sq_mul]
      rfl
    have h_rph :
        R_ph * (3 * sq i0 + (3 / 2) * (sq iA + 3 * sq iB)) =
          (3 * R_ph) * sq i0 + ((3 / 2) * R_ph) * (sq iA + 3 * sq iB) := by
      rw [mul_add, ← mul_assoc R_ph 3 (sq i0), mul_comm R_ph 3,
          ← mul_assoc R_ph (3 / 2) (sq iA + 3 * sq iB), mul_comm R_ph (3 / 2)]
    have h_rn :
        R_N * ((3 * 3) * sq i0) = ((3 * 3) * R_N) * sq i0 := by
      rw [← mul_assoc R_N (3 * 3) (sq i0), mul_comm R_N (3 * 3)]
    rw [h_norm, h_sq_iN, h_rph, h_rn,
        add_comm ((3 * R_ph) * sq i0) (((3 / 2) * R_ph) * (sq iA + 3 * sq iB)),
        add_assoc, ← add_mul (3 * R_ph) ((3 * 3) * R_N) (sq i0)]
  have h_bal_pow :
      clarkeZero va vb vc = 0 →
        (va * ia + vb * ib) + vc * ic =
          (3 / 2) * (clarkeAlpha va vb vc * iA + 3 * (clarkeBetaScaled va vb vc * iB)) := by
    intro hv0
    rw [emergent_rational_clarke_power_invariance va vb vc ia ib ic,
        hv0, zero_mul, mul_zero, zero_add]
  refine ⟨h_iN, h_iff, h_loss, h_bal_pow, ?_⟩
  intro hRph hRN hi0
  have h_coeff_pos : (0 : F) < 3 * R_ph + (3 * 3) * R_N :=
    add_pos (OrderedField.mul_pos three_pos hRph)
      (OrderedField.mul_pos (OrderedField.mul_pos three_pos three_pos) hRN)
  have h_excess_pos : (0 : F) < (3 * R_ph + (3 * 3) * R_N) * sq i0 :=
    OrderedField.mul_pos h_coeff_pos (sq_pos_of_ne_zero hi0)
  have h_strict_lt :
      balancedThreeWireCopperLoss R_ph iA iB < fourWireCopperLoss R_ph R_N ia ib ic := by
    apply lt_of_sub_pos
    rw [h_loss, add_comm, add_sub_cancel]
    exact h_excess_pos
  exact ⟨h_excess_pos, h_strict_lt⟩

/-! ### 44.3 Ferraris-Tesla (1888) Constant Instantaneous Three-Phase Power Theorem vs. Single-Phase $2\omega$ Pulsation -/

/-- **Theorem 44.6 (`emergent_single_phase_power_pulsation_contrast`)**:
    **Why Single-Phase AC Suffers $100\%$ Double-Frequency ($2\omega$) Power Pulsation**:
    For any quadrature oscillator state `(c, s : F)` on `sq c + sq s = 1` driving a single-phase
    admittance load `v_1ph = V_pk * c`, `i_1ph = G_load * (V_pk * c) - B_load * (V_pk * s)`:
    1. Instantaneous power decomposes into mean `(G_load * sq V_pk) / 2` PLUS an unavoidable
       double-frequency ($2\omega$) ripple `((G_load * (sq c - sq s) - 2 * B_load * (c * s)) * sq V_pk) / 2`,
    2. Instantaneous power spikes to `G_load * sq V_pk` at peak `(c = 1, s = 0)` and collapses to `0`
       at every voltage zero-crossing `(c = 0, s = 1)`. -/
theorem emergent_single_phase_power_pulsation_contrast
    (V_pk G_load B_load c s : F)
    (h_unit : sq c + sq s = 1) :
    let v_1ph := V_pk * c
    let i_1ph := G_load * (V_pk * c) - B_load * (V_pk * s)
    v_1ph * i_1ph =
      (G_load * sq V_pk) / 2 +
      ((G_load * (sq c - sq s) - 2 * B_load * (c * s)) * sq V_pk) / 2 ∧
    (V_pk * 1) * (G_load * (V_pk * 1) - B_load * (V_pk * 0)) = G_load * sq V_pk ∧
    (V_pk * 0) * (G_load * (V_pk * 0) - B_load * (V_pk * 1)) = 0 := by
  intro v_1ph i_1ph
  have h_decomp :
      v_1ph * i_1ph =
        (G_load * sq V_pk) / 2 +
        ((G_load * (sq c - sq s) - 2 * B_load * (c * s)) * sq V_pk) / 2 := by
    apply eq_of_mul_right_cancel two_ne_zero
    rw [m44_add_div, div_mul_cancel _ two_ne_zero]
    have h_2sqc : 2 * sq c = 1 + (sq c - sq s) := by
      rw [← m44_add_add_sub_cancel (sq c) (sq s), h_unit]
    have h_vi :
        v_1ph * i_1ph = (G_load * sq c - B_load * (c * s)) * sq V_pk := by
      unfold v_1ph i_1ph
      have h_vc : (V_pk * c) * (G_load * (V_pk * c)) = (G_load * sq c) * sq V_pk := by
        unfold sq
        calc (V_pk * c) * (G_load * (V_pk * c))
          _ = G_load * ((V_pk * c) * (V_pk * c)) := by
              rw [← mul_assoc (V_pk * c) G_load (V_pk * c),
                  mul_comm (V_pk * c) G_load, mul_assoc G_load (V_pk * c) (V_pk * c)]
          _ = G_load * ((c * c) * (V_pk * V_pk)) := by
              rw [mul_mul_mul_comm V_pk c V_pk c, mul_comm (V_pk * V_pk) (c * c)]
          _ = (G_load * (c * c)) * (V_pk * V_pk) := (mul_assoc _ _ _).symm
      have h_vs : (V_pk * c) * (B_load * (V_pk * s)) = (B_load * (c * s)) * sq V_pk := by
        unfold sq
        calc (V_pk * c) * (B_load * (V_pk * s))
          _ = B_load * ((V_pk * c) * (V_pk * s)) := by
              rw [← mul_assoc (V_pk * c) B_load (V_pk * s),
                  mul_comm (V_pk * c) B_load, mul_assoc B_load (V_pk * c) (V_pk * s)]
          _ = B_load * ((c * s) * (V_pk * V_pk)) := by
              rw [mul_mul_mul_comm V_pk c V_pk s, mul_comm (V_pk * V_pk) (c * s)]
          _ = (B_load * (c * s)) * (V_pk * V_pk) := (mul_assoc _ _ _).symm
      rw [mul_sub, h_vc, h_vs, ← sub_mul]
    calc (v_1ph * i_1ph) * 2
      _ = (2 * (G_load * sq c - B_load * (c * s))) * sq V_pk := by
          rw [h_vi, mul_comm _ 2, ← mul_assoc 2 _ (sq V_pk)]
      _ = (G_load * (2 * sq c) - (2 * B_load) * (c * s)) * sq V_pk := by
          rw [mul_sub 2 (G_load * sq c) (B_load * (c * s)),
              ← mul_assoc 2 G_load (sq c), mul_comm 2 G_load, mul_assoc G_load 2 (sq c),
              ← mul_assoc 2 B_load (c * s)]
      _ = ((G_load + G_load * (sq c - sq s)) - 2 * B_load * (c * s)) * sq V_pk := by
          rw [h_2sqc, mul_add G_load 1 (sq c - sq s), mul_one]
      _ = (G_load + (G_load * (sq c - sq s) - 2 * B_load * (c * s))) * sq V_pk := by
          rw [← m44_add_sub_assoc]
      _ = G_load * sq V_pk + (G_load * (sq c - sq s) - 2 * B_load * (c * s)) * sq V_pk :=
          add_mul _ _ (sq V_pk)
  have h_peak :
      (V_pk * 1) * (G_load * (V_pk * 1) - B_load * (V_pk * 0)) = G_load * sq V_pk := by
    rw [mul_one, mul_zero, mul_zero, sub_zero,
        ← mul_assoc V_pk G_load V_pk, mul_comm V_pk G_load, mul_assoc G_load V_pk V_pk]
    rfl
  have h_zero :
      (V_pk * 0) * (G_load * (V_pk * 0) - B_load * (V_pk * 1)) = 0 := by
    rw [mul_zero, zero_mul]
  exact ⟨h_decomp, h_peak, h_zero⟩

/-- **Theorem 44.7 (`emergent_ferraris_tesla_constant_instantaneous_power`)**:
    **Ferraris-Tesla (1888) Constant Instantaneous Three-Phase Power Theorem (`√3`-Free)**:
    Over ANY `OrderedField F` (without `√3 ∈ F`), for ANY balanced 3-phase supply `(va, vb, vc)`
    with `clarkeZero va vb vc = 0` and Clarke circle envelope
      `sq (clarkeAlpha va vb vc) + 3 * sq (clarkeBetaScaled va vb vc) = sq V_pk`
    driving a general reactive admittance load `(G_load, B_load)` with balanced phase-lagged
    currents `(ia, ib, ic)` (`clarkeZero ia ib ic = 0`):
      `clarkeAlpha ia ib ic = G_load * clarkeAlpha va vb vc - 3 * B_load * clarkeBetaScaled va vb vc`,
      `clarkeBetaScaled ia ib ic = B_load * clarkeAlpha va vb vc + G_load * clarkeBetaScaled va vb vc`:
    1. **Current Envelope Circle Invariance**:
         `sq (clarkeAlpha ia ib ic) + 3 * sq (clarkeBetaScaled ia ib ic) =
            (sq G_load + 3 * sq B_load) * sq V_pk`,
    2. **Zero Neutral Return Current**: `neutralCurrent ia ib ic = 0`,
    3. **Constant Sum of Squared Phase Voltages & Constant Instantaneous Line Copper Loss**:
         `(sq va + sq vb) + sq vc = (3 / 2) * sq V_pk` and
         `(sq ia + sq ib) + sq ic = (3 / 2) * ((sq G_load + 3 * sq B_load) * sq V_pk)`,
    4. **Ferraris-Tesla Constant Instantaneous Power (Zero $2\omega$ Ripple, Zero `B_load` Ripple)**:
         `(va * ia + vb * ib) + vc * ic = (3 / 2) * G_load * sq V_pk` **IDENTICALLY**,
       100% independent of instantaneous rotor/grid phase AND reactive susceptance `B_load`!
    5. **Akagi Constant Instantaneous Quadrature Reactive Power Invariant**:
         `clarkeBetaScaled va vb vc * clarkeAlpha ia ib ic -
            clarkeAlpha va vb vc * clarkeBetaScaled ia ib ic = -(B_load * sq V_pk)`. -/
theorem emergent_ferraris_tesla_constant_instantaneous_power
    {va vb vc ia ib ic V_pk G_load B_load : F}
    (hv0 : clarkeZero va vb vc = 0)
    (h_v_circle : sq (clarkeAlpha va vb vc) + 3 * sq (clarkeBetaScaled va vb vc) = sq V_pk)
    (hi0 : clarkeZero ia ib ic = 0)
    (hiA : clarkeAlpha ia ib ic =
             G_load * clarkeAlpha va vb vc - 3 * B_load * clarkeBetaScaled va vb vc)
    (hiB : clarkeBetaScaled ia ib ic =
             B_load * clarkeAlpha va vb vc + G_load * clarkeBetaScaled va vb vc) :
    sq (clarkeAlpha ia ib ic) + 3 * sq (clarkeBetaScaled ia ib ic) =
      (sq G_load + 3 * sq B_load) * sq V_pk ∧
    neutralCurrent ia ib ic = 0 ∧
    (sq va + sq vb) + sq vc = (3 / 2) * sq V_pk ∧
    (sq ia + sq ib) + sq ic = (3 / 2) * ((sq G_load + 3 * sq B_load) * sq V_pk) ∧
    (va * ia + vb * ib) + vc * ic = (3 / 2) * G_load * sq V_pk ∧
    clarkeBetaScaled va vb vc * clarkeAlpha ia ib ic -
      clarkeAlpha va vb vc * clarkeBetaScaled ia ib ic = -(B_load * sq V_pk) := by
  let vA := clarkeAlpha va vb vc
  let vB := clarkeBetaScaled va vb vc
  let iA := clarkeAlpha ia ib ic
  let iB := clarkeBetaScaled ia ib ic
  have h_i_circle : sq iA + 3 * sq iB = (sq G_load + 3 * sq B_load) * sq V_pk := by
    have h_iA_rot : iA = G_load * vA + 3 * (-B_load) * vB := by
      unfold iA
      rw [hiA, mul_neg 3 B_load, neg_mul (3 * B_load) vB, ← sub_eq_add_neg]
    have h_iB_rot : iB = -((-B_load) * vA) + G_load * vB := by
      unfold iB
      rw [hiB, neg_mul B_load vA, neg_neg]
    unfold sq
    calc iA * iA + 3 * (iB * iB)
      _ = (G_load * vA + 3 * (-B_load) * vB) * (G_load * vA + 3 * (-B_load) * vB) +
          3 * ((-((-B_load) * vA) + G_load * vB) * (-((-B_load) * vA) + G_load * vB)) := by
          rw [← h_iA_rot, ← h_iB_rot]
      _ = (sq G_load + 3 * sq (-B_load)) * (vA * vA + 3 * (vB * vB)) :=
          m44_eisenstein_park_bilinear G_load (-B_load) vA vB vA vB
      _ = (sq G_load + 3 * sq B_load) * sq V_pk := by
          rw [m44_sq_neg B_load]
          show (sq G_load + 3 * sq B_load) * (sq vA + 3 * sq vB) =
               (sq G_load + 3 * sq B_load) * sq V_pk
          rw [h_v_circle]
  have h_iN_zero : neutralCurrent ia ib ic = 0 :=
    (emergent_three_phase_neutral_elimination_and_copper_saving 1 1 va vb vc ia ib ic).2.1.mpr hi0
  have h_v_norm : (sq va + sq vb) + sq vc = (3 / 2) * sq V_pk := by
    rw [emergent_rational_clarke_norm_invariance va vb vc, hv0, m44_sq_zero,
        mul_zero, zero_add, h_v_circle]
  have h_i_norm : (sq ia + sq ib) + sq ic = (3 / 2) * ((sq G_load + 3 * sq B_load) * sq V_pk) := by
    rw [emergent_rational_clarke_norm_invariance ia ib ic, hi0, m44_sq_zero,
        mul_zero, zero_add, h_i_circle]
  have h_real_clarke : vA * iA + 3 * (vB * iB) = G_load * sq V_pk := by
    have pA : vA * iA = G_load * sq vA - (3 * B_load) * (vA * vB) := by
      rw [show iA = G_load * vA - 3 * B_load * vB from hiA, mul_sub]
      have p1 : vA * (G_load * vA) = G_load * sq vA := by
        unfold sq
        rw [← mul_assoc vA G_load vA, mul_comm vA G_load, mul_assoc G_load vA vA]
      have p2 : vA * (3 * B_load * vB) = (3 * B_load) * (vA * vB) := by
        rw [← mul_assoc vA (3 * B_load) vB, mul_comm vA (3 * B_load),
            mul_assoc (3 * B_load) vA vB]
      rw [p1, p2]
    have pB : 3 * (vB * iB) = (3 * B_load) * (vA * vB) + G_load * (3 * sq vB) := by
      rw [show iB = B_load * vA + G_load * vB from hiB, mul_add vB (B_load * vA) (G_load * vB),
          mul_add 3 (vB * (B_load * vA)) (vB * (G_load * vB))]
      have q1 : 3 * (vB * (B_load * vA)) = (3 * B_load) * (vA * vB) := by
        calc 3 * (vB * (B_load * vA))
          _ = 3 * (B_load * (vA * vB)) := by
              rw [mul_comm vB (B_load * vA), mul_assoc B_load vA vB]
          _ = (3 * B_load) * (vA * vB) := (mul_assoc 3 B_load (vA * vB)).symm
      have q2 : 3 * (vB * (G_load * vB)) = G_load * (3 * sq vB) := by
        unfold sq
        calc 3 * (vB * (G_load * vB))
          _ = 3 * (G_load * (vB * vB)) := by
              rw [← mul_assoc vB G_load vB, mul_comm vB G_load, mul_assoc G_load vB vB]
          _ = G_load * (3 * (vB * vB)) := by
              rw [← mul_assoc 3 G_load (vB * vB), mul_comm 3 G_load,
                  mul_assoc G_load 3 (vB * vB)]
      rw [q1, q2]
    rw [pA, pB,
        ← add_assoc (G_load * sq vA - (3 * B_load) * (vA * vB))
          ((3 * B_load) * (vA * vB)) (G_load * (3 * sq vB)),
        sub_add_cancel, ← mul_add G_load (sq vA) (3 * sq vB), h_v_circle]
  have h_power : (va * ia + vb * ib) + vc * ic = (3 / 2) * G_load * sq V_pk := by
    rw [emergent_rational_clarke_power_invariance va vb vc ia ib ic,
        hv0, zero_mul, mul_zero, zero_add, h_real_clarke,
        ← mul_assoc (3 / 2) G_load (sq V_pk)]
  have h_reactive : vB * iA - vA * iB = -(B_load * sq V_pk) := by
    have r1 : vB * iA = G_load * (vA * vB) - B_load * (3 * sq vB) := by
      rw [show iA = G_load * vA - 3 * B_load * vB from hiA, mul_sub]
      have s1 : vB * (G_load * vA) = G_load * (vA * vB) := by
        rw [mul_comm vB (G_load * vA), mul_assoc G_load vA vB]
      have s2 : vB * (3 * B_load * vB) = B_load * (3 * sq vB) := by
        unfold sq
        calc vB * ((3 * B_load) * vB)
          _ = (3 * B_load) * (vB * vB) := by
              rw [← mul_assoc vB (3 * B_load) vB, mul_comm vB (3 * B_load),
                  mul_assoc (3 * B_load) vB vB]
          _ = B_load * (3 * (vB * vB)) := by
              rw [mul_comm 3 B_load, mul_assoc B_load 3 (vB * vB)]
      rw [s1, s2]
    have r2 : vA * iB = G_load * (vA * vB) + B_load * sq vA := by
      rw [show iB = B_load * vA + G_load * vB from hiB, mul_add]
      have t1 : vA * (B_load * vA) = B_load * sq vA := by
        unfold sq
        rw [← mul_assoc vA B_load vA, mul_comm vA B_load, mul_assoc B_load vA vA]
      have t2 : vA * (G_load * vB) = G_load * (vA * vB) := by
        rw [← mul_assoc vA G_load vB, mul_comm vA G_load, mul_assoc G_load vA vB]
      rw [t1, t2, add_comm]
    rw [r1, r2, ← m44_sub_sub_eq_sub_add]
    have h_first_cancel :
        (G_load * (vA * vB) - B_load * (3 * sq vB)) - G_load * (vA * vB) =
          -(B_load * (3 * sq vB)) := by
      rw [sub_eq_add_neg (G_load * (vA * vB)) (B_load * (3 * sq vB)),
          add_comm (G_load * (vA * vB)) (-(B_load * (3 * sq vB))),
          add_sub_cancel]
    rw [h_first_cancel, sub_eq_add_neg, ← neg_add,
        add_comm (B_load * (3 * sq vB)) (B_load * sq vA),
        ← mul_add B_load (sq vA) (3 * sq vB), h_v_circle]
  exact ⟨h_i_circle, h_iN_zero, h_v_norm, h_i_norm, h_power, h_reactive⟩

/-! ### 44.4 `√3`-Free Synchronous Park (`dq`) Transformation, Rational Rotor Circle Parametrization, $120^\circ$ Rational Phase-Permutation Symmetry, & Synchronous Machine Conservation -/

/-- Strictly positive rational Eisenstein-Weierstrass denominator `1 + 3 * t²` for `sq cr + 3 * sq sr = 1`. -/
def parkDenom (t : F) : F :=
  1 + 3 * sq t

/-- Exact rational rotor cosine `cr(t) = (1 - 3 * t²) / (1 + 3 * t²)`. -/
def parkCosR (t : F) : F :=
  (1 - 3 * sq t) / parkDenom t

/-- Exact `√3`-free scaled rotor sine `sr(t) = (2 * t) / (1 + 3 * t²)` (representing `sin θ / √3`!). -/
def parkSinRScaled (t : F) : F :=
  (2 * t) / parkDenom t

/-- Direct-axis (`d`) `√3`-free synchronous rotor Park coordinate:
    `x_d = cr * x_α + 3 * sr * x_{β,sc}`. -/
def parkD (cr sr x_alpha x_beta_scaled : F) : F :=
  cr * x_alpha + 3 * sr * x_beta_scaled

/-- Scaled quadrature-axis (`q / √3`) `√3`-free synchronous rotor Park coordinate:
    `x_{q,sc} = -(sr * x_α) + cr * x_{β,sc}`. -/
def parkQScaled (cr sr x_alpha x_beta_scaled : F) : F :=
  -(sr * x_alpha) + cr * x_beta_scaled

/-- Inverse Park stationary `α`-axis reconstruction:
    `x_α = cr * x_d - 3 * sr * x_{q,sc}`. -/
def invParkAlpha (cr sr xd xq_scaled : F) : F :=
  cr * xd - 3 * sr * xq_scaled

/-- Inverse Park stationary scaled `β`-axis reconstruction:
    `x_{β,sc} = sr * x_d + cr * x_{q,sc}`. -/
def invParkBetaScaled (cr sr xd xq_scaled : F) : F :=
  sr * xd + cr * xq_scaled

/-- **Theorem 44.8 (`emergent_rational_park_circle_parametrization`)**:
    **Universal `√3`-Free Rational Rotor Circle Parametrization & Exact $120^\circ$ $C_3$ Symmetry**:
    Over ANY `OrderedField F` (including `ℚ`, with zero square roots or trig axioms!):
    1. For every `t : F`, `0 < parkDenom t`, `parkDenom t ≠ 0`, and `(parkCosR t, parkSinRScaled t)`
       lies identically on the Clarke-normalized synchronous rotor circle:
         `sq (parkCosR t) + 3 * sq (parkSinRScaled t) = 1`!
    2. The exact three-phase $120^\circ$ symmetry group `{0°, +120°, -120°}` lives at rational
       parameters `t ∈ {0, 1, -1}`:
       - `t = 0`: `(parkCosR 0, parkSinRScaled 0) = (1, 0)`,
       - `t = 1`: `(parkCosR 1, parkSinRScaled 1) = (-(1 / 2), 1 / 2)`,
       - `t = -1`: `(parkCosR (-1), parkSinRScaled (-1)) = (-(1 / 2), -(1 / 2))`! -/
theorem emergent_rational_park_circle_parametrization (t : F) :
    (0 : F) < parkDenom t ∧
    parkDenom t ≠ 0 ∧
    sq (parkCosR t) + 3 * sq (parkSinRScaled t) = 1 ∧
    (parkCosR (0 : F) = 1 ∧ parkSinRScaled (0 : F) = 0) ∧
    (parkCosR (1 : F) = -((1 : F) / 2) ∧ parkSinRScaled (1 : F) = (1 : F) / 2) ∧
    (parkCosR (-(1 : F)) = -((1 : F) / 2) ∧ parkSinRScaled (-(1 : F)) = -((1 : F) / 2)) := by
  have hD_pos : (0 : F) < parkDenom t :=
    add_pos_of_pos_of_nonneg OrderedField.zero_lt_one
      (mul_nonneg (le_of_lt three_pos) (sq_nonneg t))
  have hD_ne : parkDenom t ≠ 0 := ne_of_gt hD_pos
  have h_num_id : sq (1 - 3 * sq t) + 3 * sq (2 * t) = sq (parkDenom t) := by
    have h_d : (1 : F) * 1 + 3 * (-t) * t = 1 - 3 * (t * t) := by
      rw [one_mul, mul_neg 3 t, neg_mul (3 * t) t, mul_assoc 3 t t, ← sub_eq_add_neg]
    have h_q : -((-t) * (1 : F)) + (1 : F) * t = 2 * t := by
      rw [mul_one, neg_neg, one_mul, m44_two_mul]
    unfold sq parkDenom
    calc (1 - 3 * (t * t)) * (1 - 3 * (t * t)) + 3 * ((2 * t) * (2 * t))
      _ = ((1 : F) * 1 + 3 * (-t) * t) * ((1 : F) * 1 + 3 * (-t) * t) +
          3 * ((-((-t) * (1 : F)) + (1 : F) * t) * (-((-t) * (1 : F)) + (1 : F) * t)) := by
          rw [h_d, h_q]
      _ = (sq (1 : F) + 3 * sq (-t)) * ((1 : F) * 1 + 3 * (t * t)) :=
          m44_eisenstein_park_bilinear (1 : F) (-t) (1 : F) t (1 : F) t
      _ = (1 + 3 * (t * t)) * (1 + 3 * (t * t)) := by
          rw [m44_sq_one, m44_sq_neg, one_mul]
          rfl
  have h_circle : sq (parkCosR t) + 3 * sq (parkSinRScaled t) = 1 := by
    unfold parkCosR parkSinRScaled
    have h_sqD_ne : sq (parkDenom t) ≠ 0 := mul_ne_zero hD_ne hD_ne
    have h3_div :
        3 * (sq (2 * t) / sq (parkDenom t)) = (3 * sq (2 * t)) / sq (parkDenom t) := by
      rw [div_eq_mul_inv, ← mul_assoc 3 (sq (2 * t)) _, ← div_eq_mul_inv]
    rw [m44_sq_div hD_ne, m44_sq_div hD_ne, h3_div,
        m44_add_div, h_num_id, m44_div_self h_sqD_ne]
  have h_t0 : parkCosR (0 : F) = 1 ∧ parkSinRScaled (0 : F) = 0 := by
    unfold parkCosR parkSinRScaled parkDenom
    rw [m44_sq_zero, mul_zero, sub_zero, add_zero, mul_zero, m44_div_one, m44_zero_div]
    exact ⟨rfl, rfl⟩
  have h_denom1 : parkDenom (1 : F) = 4 := by
    unfold parkDenom
    rw [m44_sq_one, mul_one, m44_one_add_three]
  have h_1_sub_3_div_4 : ((1 : F) - 3) / 4 = -((1 : F) / 2) := by
    apply eq_of_mul_right_cancel four_ne_zero
    rw [div_mul_cancel _ four_ne_zero]
    have h_lhs : (1 : F) - 3 = -2 := by
      apply add_right_cancel (c := (3 : F))
      rw [sub_add_cancel]
      show (1 : F) = (-2) + (2 + 1)
      rw [← add_assoc (-2 : F) 2 1, neg_add_cancel, zero_add]
    have h_rhs : (-((1 : F) / 2)) * 4 = -2 := by
      calc (-((1 : F) / 2)) * 4
        _ = -(((1 : F) / 2) * (2 * 2)) := by rw [neg_mul, ← m44_two_mul_two]
        _ = -((((1 : F) / 2) * 2) * 2) := by rw [← mul_assoc ((1 : F) / 2) 2 2]
        _ = -2 := by rw [div_mul_cancel (1 : F) two_ne_zero, one_mul]
    exact h_lhs.trans h_rhs.symm
  have h_2_div_4 : (2 : F) / 4 = (1 : F) / 2 := by
    apply eq_of_mul_right_cancel four_ne_zero
    rw [div_mul_cancel _ four_ne_zero]
    calc (2 : F)
      _ = 1 * 2 := (one_mul 2).symm
      _ = (((1 : F) / 2) * 2) * 2 := by rw [div_mul_cancel (1 : F) two_ne_zero]
      _ = ((1 : F) / 2) * 4 := by rw [mul_assoc ((1 : F) / 2) 2 2, m44_two_mul_two]
  have h_t1 : parkCosR (1 : F) = -((1 : F) / 2) ∧ parkSinRScaled (1 : F) = (1 : F) / 2 := by
    constructor
    · unfold parkCosR
      rw [h_denom1, m44_sq_one, mul_one, h_1_sub_3_div_4]
    · unfold parkSinRScaled
      rw [h_denom1, mul_one, h_2_div_4]
  have h_tm1 :
      parkCosR (-(1 : F)) = -((1 : F) / 2) ∧ parkSinRScaled (-(1 : F)) = -((1 : F) / 2) := by
    have h_dm1 : parkDenom (-(1 : F)) = 4 := by
      unfold parkDenom
      rw [m44_sq_neg, m44_sq_one, mul_one, m44_one_add_three]
    constructor
    · unfold parkCosR
      rw [h_dm1, m44_sq_neg, m44_sq_one, mul_one, h_1_sub_3_div_4]
    · unfold parkSinRScaled
      rw [h_dm1, mul_neg 2 (1 : F), mul_one, ← m44_neg_div, h_2_div_4]
  exact ⟨hD_pos, hD_ne, h_circle, h_t0, h_t1, h_tm1⟩

/-- **Theorem 44.9 (`emergent_ferraris_tesla_constructive_waveform_synthesis`)**:
    **Purely Rational Constructive 3-Phase Balanced Waveform Synthesis over ANY `OrderedField F`**:
    For ANY rational rotor parameter `t : F`, amplitude `V_pk : F`, and reactive admittance load
    `(G_load, B_load : F)`, synthesizing balanced 3-phase voltages and currents via
    `(parkCosR t, parkSinRScaled t)` and `(invClarkeA, invClarkeB, invClarkeC)` produces exact
    neutral-free waveforms delivering constant instantaneous power `(3 / 2) * G_load * sq V_pk`! -/
theorem emergent_ferraris_tesla_constructive_waveform_synthesis
    (V_pk G_load B_load t : F) :
    let vA := V_pk * parkCosR t
    let vB := V_pk * parkSinRScaled t
    let va := invClarkeA 0 vA
    let vb := invClarkeB 0 vA vB
    let vc := invClarkeC 0 vA vB
    let iA := G_load * vA - 3 * B_load * vB
    let iB := B_load * vA + G_load * vB
    let ia := invClarkeA 0 iA
    let ib := invClarkeB 0 iA iB
    let ic := invClarkeC 0 iA iB
    neutralCurrent va vb vc = 0 ∧
    neutralCurrent ia ib ic = 0 ∧
    (sq va + sq vb) + sq vc = (3 / 2) * sq V_pk ∧
    (va * ia + vb * ib) + vc * ic = (3 / 2) * G_load * sq V_pk := by
  intro vA vB va vb vc iA iB ia ib ic
  have hv_bij := emergent_rational_clarke_inverse_bijection 0 vA vB
  have hi_bij := emergent_rational_clarke_inverse_bijection 0 iA iB
  have h_rot := (emergent_rational_park_circle_parametrization t).2.2.1
  have h_v_circle :
      sq (clarkeAlpha va vb vc) + 3 * sq (clarkeBetaScaled va vb vc) = sq V_pk := by
    rw [hv_bij.2.1, hv_bij.2.2]
    unfold vA vB
    rw [m44_sq_mul, m44_sq_mul,
        ← mul_assoc 3 (sq V_pk) (sq (parkSinRScaled t)),
        mul_comm 3 (sq V_pk), mul_assoc (sq V_pk) 3 (sq (parkSinRScaled t)),
        ← mul_add (sq V_pk) (sq (parkCosR t)) (3 * sq (parkSinRScaled t)),
        h_rot, mul_one]
  have hiA_eq :
      clarkeAlpha ia ib ic =
        G_load * clarkeAlpha va vb vc - 3 * B_load * clarkeBetaScaled va vb vc := by
    rw [hi_bij.2.1, hv_bij.2.1, hv_bij.2.2]
  have hiB_eq :
      clarkeBetaScaled ia ib ic =
        B_load * clarkeAlpha va vb vc + G_load * clarkeBetaScaled va vb vc := by
    rw [hi_bij.2.2, hv_bij.2.1, hv_bij.2.2]
  have h_ft :=
    emergent_ferraris_tesla_constant_instantaneous_power
      hv_bij.1 h_v_circle hi_bij.1 hiA_eq hiB_eq
  have hv_N : neutralCurrent va vb vc = 0 :=
    (emergent_three_phase_neutral_elimination_and_copper_saving 1 1 va vb vc va vb vc).2.1.mpr
      hv_bij.1
  exact ⟨hv_N, h_ft.2.1, h_ft.2.2.1, h_ft.2.2.2.2.1⟩

/-- **Theorem 44.10 (`emergent_park_dq_power_invariance`)**:
    **`√3`-Free Synchronous Rotor Park (`dq`) Exact Bijection, Bilinear Power Invariance,
    Quadratic Norm Invariance, & Skew Reactive Power Invariance**:
    For ANY rotor angle state `(cr, sr : F)` satisfying `sq cr + 3 * sq sr = 1` and ANY stationary
    Clarke vectors `(v_alpha, v_beta_scaled)` and `(i_alpha, i_beta_scaled)`:
    1. Inverse reconstruction: `invParkAlpha cr sr vd vq_scaled = v_alpha` and
       `invParkBetaScaled cr sr vd vq_scaled = v_beta_scaled`,
    2. Bilinear real power invariance:
         `v_alpha * i_alpha + 3 * (v_beta_scaled * i_beta_scaled) =
            vd * id + 3 * (vq_scaled * iq_scaled)`,
    3. Quadratic norm invariance:
         `sq vd + 3 * sq vq_scaled = sq v_alpha + 3 * sq v_beta_scaled`,
    4. Skew reactive cross-power invariance:
         `v_beta_scaled * i_alpha - v_alpha * i_beta_scaled =
            vq_scaled * id - vd * iq_scaled`. -/
theorem emergent_park_dq_power_invariance
    {cr sr : F} (v_alpha v_beta_scaled i_alpha i_beta_scaled : F)
    (h_circle : sq cr + 3 * sq sr = 1) :
    let vd := parkD cr sr v_alpha v_beta_scaled
    let vq_scaled := parkQScaled cr sr v_alpha v_beta_scaled
    let id := parkD cr sr i_alpha i_beta_scaled
    let iq_scaled := parkQScaled cr sr i_alpha i_beta_scaled
    invParkAlpha cr sr vd vq_scaled = v_alpha ∧
    invParkBetaScaled cr sr vd vq_scaled = v_beta_scaled ∧
    v_alpha * i_alpha + 3 * (v_beta_scaled * i_beta_scaled) =
      vd * id + 3 * (vq_scaled * iq_scaled) ∧
    sq vd + 3 * sq vq_scaled = sq v_alpha + 3 * sq v_beta_scaled ∧
    v_beta_scaled * i_alpha - v_alpha * i_beta_scaled =
      vq_scaled * id - vd * iq_scaled := by
  intro vd vq_scaled id iq_scaled
  have h_inv_a : invParkAlpha cr sr vd vq_scaled = v_alpha := by
    unfold invParkAlpha vd vq_scaled parkD parkQScaled
    have p1 :
        cr * (cr * v_alpha + 3 * sr * v_beta_scaled) =
          sq cr * v_alpha + (3 * (cr * sr)) * v_beta_scaled := by
      unfold sq
      rw [mul_add, ← mul_assoc cr cr v_alpha,
          ← mul_assoc cr (3 * sr) v_beta_scaled]
      have h_c3s : cr * (3 * sr) = 3 * (cr * sr) := by
        rw [← mul_assoc cr 3 sr, mul_comm cr 3, mul_assoc 3 cr sr]
      rw [h_c3s]
    have p2 :
        (3 * sr) * (-(sr * v_alpha) + cr * v_beta_scaled) =
          -((3 * sq sr) * v_alpha) + (3 * (cr * sr)) * v_beta_scaled := by
      unfold sq
      rw [mul_add, mul_neg, ← mul_assoc (3 * sr) sr v_alpha,
          mul_assoc 3 sr sr, ← mul_assoc (3 * sr) cr v_beta_scaled,
          mul_assoc 3 sr cr, mul_comm sr cr]
    rw [p1, p2, sub_eq_add_neg, neg_add, neg_neg,
        add_add_add_comm (sq cr * v_alpha) ((3 * (cr * sr)) * v_beta_scaled)
          ((3 * sq sr) * v_alpha) (-((3 * (cr * sr)) * v_beta_scaled)),
        add_neg_cancel, add_zero, ← add_mul (sq cr) (3 * sq sr) v_alpha,
        h_circle, one_mul]
  have h_inv_b : invParkBetaScaled cr sr vd vq_scaled = v_beta_scaled := by
    unfold invParkBetaScaled vd vq_scaled parkD parkQScaled
    have q1 :
        sr * (cr * v_alpha + 3 * sr * v_beta_scaled) =
          (cr * sr) * v_alpha + (3 * sq sr) * v_beta_scaled := by
      unfold sq
      rw [mul_add, ← mul_assoc sr cr v_alpha, mul_comm sr cr,
          ← mul_assoc sr (3 * sr) v_beta_scaled,
          ← mul_assoc sr 3 sr, mul_comm sr 3, mul_assoc 3 sr sr]
    have q2 :
        cr * (-(sr * v_alpha) + cr * v_beta_scaled) =
          -((cr * sr) * v_alpha) + sq cr * v_beta_scaled := by
      unfold sq
      rw [mul_add, mul_neg, ← mul_assoc cr sr v_alpha, ← mul_assoc cr cr v_beta_scaled]
    rw [q1, q2,
        add_add_add_comm ((cr * sr) * v_alpha) ((3 * sq sr) * v_beta_scaled)
          (-((cr * sr) * v_alpha)) (sq cr * v_beta_scaled),
        add_neg_cancel, zero_add,
        add_comm ((3 * sq sr) * v_beta_scaled) (sq cr * v_beta_scaled),
        ← add_mul (sq cr) (3 * sq sr) v_beta_scaled, h_circle, one_mul]
  have h_bilin :
      v_alpha * i_alpha + 3 * (v_beta_scaled * i_beta_scaled) =
        vd * id + 3 * (vq_scaled * iq_scaled) := by
    apply Eq.symm
    unfold vd vq_scaled id iq_scaled parkD parkQScaled
    rw [m44_eisenstein_park_bilinear cr sr v_alpha v_beta_scaled i_alpha i_beta_scaled,
        h_circle, one_mul]
  have h_norm : sq vd + 3 * sq vq_scaled = sq v_alpha + 3 * sq v_beta_scaled := by
    unfold sq vd vq_scaled parkD parkQScaled
    rw [m44_eisenstein_park_bilinear cr sr v_alpha v_beta_scaled v_alpha v_beta_scaled,
        h_circle, one_mul]
  have h_skew :
      v_beta_scaled * i_alpha - v_alpha * i_beta_scaled =
        vq_scaled * id - vd * iq_scaled := by
    apply Eq.symm
    unfold vd vq_scaled id iq_scaled parkD parkQScaled
    rw [m44_eisenstein_park_skew cr sr v_alpha v_beta_scaled i_alpha i_beta_scaled,
        h_circle, one_mul]
  exact ⟨h_inv_a, h_inv_b, h_bilin, h_norm, h_skew⟩

/-- **Theorem 44.11 (`emergent_full_clarke_park_abc_to_dq0_power_invariance`)**:
    **Composite `abc → αβ0 → dq0` Three-Phase Bilinear Power & Quadratic Norm Invariance**:
    For ANY arbitrary unbalanced 3-phase waveforms `(va, vb, vc)`, `(ia, ib, ic)` and ANY rotor
    electrical angle `(cr, sr)` on `sq cr + 3 * sq sr = 1`:
      `(va * ia + vb * ib) + vc * ic =
         3 * (clarkeZero va vb vc * clarkeZero ia ib ic) +
         (3 / 2) * (vd * id + 3 * (vq_scaled * iq_scaled))`
    and `(sq ia + sq ib) + sq ic = 3 * sq i0 + (3 / 2) * (sq id + 3 * sq iq_scaled)`. -/
theorem emergent_full_clarke_park_abc_to_dq0_power_invariance
    {cr sr : F} (va vb vc ia ib ic : F)
    (h_circle : sq cr + 3 * sq sr = 1) :
    let v0 := clarkeZero va vb vc
    let i0 := clarkeZero ia ib ic
    let vd := parkD cr sr (clarkeAlpha va vb vc) (clarkeBetaScaled va vb vc)
    let vq_scaled := parkQScaled cr sr (clarkeAlpha va vb vc) (clarkeBetaScaled va vb vc)
    let id := parkD cr sr (clarkeAlpha ia ib ic) (clarkeBetaScaled ia ib ic)
    let iq_scaled := parkQScaled cr sr (clarkeAlpha ia ib ic) (clarkeBetaScaled ia ib ic)
    (va * ia + vb * ib) + vc * ic =
      3 * (v0 * i0) + (3 / 2) * (vd * id + 3 * (vq_scaled * iq_scaled)) ∧
    (sq ia + sq ib) + sq ic =
      3 * sq i0 + (3 / 2) * (sq id + 3 * sq iq_scaled) := by
  intro v0 i0 vd vq_scaled id iq_scaled
  have h_pk :=
    emergent_park_dq_power_invariance
      (clarkeAlpha va vb vc) (clarkeBetaScaled va vb vc)
      (clarkeAlpha ia ib ic) (clarkeBetaScaled ia ib ic) h_circle
  have h_pk_i :=
    emergent_park_dq_power_invariance
      (clarkeAlpha ia ib ic) (clarkeBetaScaled ia ib ic)
      (clarkeAlpha ia ib ic) (clarkeBetaScaled ia ib ic) h_circle
  constructor
  · rw [emergent_rational_clarke_power_invariance va vb vc ia ib ic, h_pk.2.2.1]
  · rw [emergent_rational_clarke_norm_invariance ia ib ic, ← h_pk_i.2.2.2.1]

/-- **Theorem 44.12 (`emergent_park_120deg_rational_cyclic_phase_shift`)**:
    **Out-of-the-Blue Rational $120^\circ$ ($C_3$) Cyclic Stator Phase-Permutation Theorem**:
    In standard `(cos θ, sin θ)` coordinates, a $120^\circ$ rotation requires irrational `√3 / 2 ∉ ℚ`.
    In `√3`-free Clarke-Park coordinates, the exact rational parameter `t = 1`
    (`cr = parkCosR 1 = -(1 / 2)`, `sr = parkSinRScaled 1 = 1 / 2`) acts on ANY 3-phase vector
    `(xa, xb, xc : F)` over ANY `OrderedField F` as the **exact cyclic phase permutation**
    `(xa, xb, xc) ↦ (xb, xc, xa)`! -/
theorem emergent_park_120deg_rational_cyclic_phase_shift (xa xb xc : F) :
    clarkeZero xb xc xa = clarkeZero xa xb xc ∧
    clarkeAlpha xb xc xa =
      parkD (parkCosR (1 : F)) (parkSinRScaled (1 : F))
        (clarkeAlpha xa xb xc) (clarkeBetaScaled xa xb xc) ∧
    clarkeBetaScaled xb xc xa =
      parkQScaled (parkCosR (1 : F)) (parkSinRScaled (1 : F))
        (clarkeAlpha xa xb xc) (clarkeBetaScaled xa xb xc) := by
  have h_t1 := (emergent_rational_park_circle_parametrization (1 : F)).2.2.2.2.1
  have h_z : clarkeZero xb xc xa = clarkeZero xa xb xc := by
    unfold clarkeZero
    rw [add_comm (xb + xc) xa, ← add_assoc xa xb xc]
  have h_a :
      clarkeAlpha xb xc xa =
        parkD (parkCosR (1 : F)) (parkSinRScaled (1 : F))
          (clarkeAlpha xa xb xc) (clarkeBetaScaled xa xb xc) := by
    rw [h_t1.1, h_t1.2]
    apply eq_of_mul_right_cancel two_ne_zero
    apply eq_of_mul_right_cancel m44_three_ne_zero
    unfold parkD clarkeAlpha clarkeBetaScaled
    have h_lhs : ((((2 * xb - xc) - xa) / 3) * 2) * 3 = ((2 * xb - xc) - xa) * 2 := by
      rw [mul_assoc, mul_comm 2 3, ← mul_assoc, div_mul_cancel _ m44_three_ne_zero]
    have h_rhs1 :
        (((-((1 : F) / 2)) * (((2 * xa - xb) - xc) / 3)) * 2) * 3 = -((2 * xa - xb) - xc) := by
      calc (((-((1 : F) / 2)) * (((2 * xa - xb) - xc) / 3)) * 2) * 3
        _ = (((-((1 : F) / 2)) * 2) * (((2 * xa - xb) - xc) / 3)) * 3 := by
            rw [mul_assoc (-((1 : F) / 2)) _ 2, mul_comm _ 2,
                ← mul_assoc (-((1 : F) / 2)) 2 _]
        _ = (-1) * ((((2 * xa - xb) - xc) / 3) * 3) := by
            rw [neg_mul ((1 : F) / 2) 2, div_mul_cancel (1 : F) two_ne_zero, mul_assoc]
        _ = -((2 * xa - xb) - xc) := by
            rw [div_mul_cancel _ m44_three_ne_zero, neg_mul, one_mul]
    have h_rhs2 :
        (((3 * ((1 : F) / 2)) * ((xb - xc) / 3)) * 2) * 3 = 3 * (xb - xc) := by
      calc (((3 * ((1 : F) / 2)) * ((xb - xc) / 3)) * 2) * 3
        _ = ((3 * (((1 : F) / 2) * 2)) * ((xb - xc) / 3)) * 3 := by
            rw [mul_assoc (3 * ((1 : F) / 2)) _ 2, mul_comm ((xb - xc) / 3) 2,
                ← mul_assoc (3 * ((1 : F) / 2)) 2 _, mul_assoc 3 ((1 : F) / 2) 2]
        _ = 3 * (((xb - xc) / 3) * 3) := by
            rw [div_mul_cancel (1 : F) two_ne_zero, mul_one, mul_assoc]
        _ = 3 * (xb - xc) := by rw [div_mul_cancel _ m44_three_ne_zero]
    rw [add_mul, add_mul, h_lhs, h_rhs1, h_rhs2]
    apply Eq.symm
    have h_part1 : -((2 * xa - xb) - xc) = (xb + xc) - 2 * xa := by
      rw [neg_sub (2 * xa - xb) xc, m44_sub_sub_neg xc (2 * xa) xb,
          m44_sub_add_eq_add_sub xc (2 * xa) xb, add_comm xc xb]
    have h_part2 : 3 * (xb - xc) = (2 * (2 * xb) - 2 * xc) - (xb + xc) := by
      have h3b : 3 * xb = 2 * (2 * xb) - xb := by
        calc 3 * xb
          _ = ((xb + xb) + xb) + (xb - xb) := by rw [m44_three_mul, sub_self, add_zero]
          _ = (((xb + xb) + xb) + xb) - xb := m44_add_sub_assoc _ xb xb
          _ = ((xb + xb) + (xb + xb)) - xb := by rw [add_assoc (xb + xb) xb xb]
          _ = 2 * (2 * xb) - xb := by rw [← m44_two_mul (xb + xb), ← m44_two_mul xb]
      have h3c : 3 * xc = 2 * xc + xc := by
        rw [m44_three_mul, m44_two_mul]
      calc 3 * (xb - xc)
        _ = (2 * (2 * xb) - xb) - (2 * xc + xc) := by rw [mul_sub 3 xb xc, h3b, h3c]
        _ = ((2 * (2 * xb) - xb) - 2 * xc) - xc :=
            (m44_sub_sub_eq_sub_add (2 * (2 * xb) - xb) (2 * xc) xc).symm
        _ = (2 * (2 * xb) - (xb + 2 * xc)) - xc := by rw [m44_sub_sub_eq_sub_add (2 * (2 * xb)) xb (2 * xc)]
        _ = 2 * (2 * xb) - ((2 * xc + xb) + xc) := by
            rw [add_comm xb (2 * xc), m44_sub_sub_eq_sub_add]
        _ = (2 * (2 * xb) - 2 * xc) - (xb + xc) := by
            rw [add_assoc (2 * xc) xb xc, ← m44_sub_sub_eq_sub_add]
    rw [h_part1, h_part2,
        add_comm ((xb + xc) - 2 * xa) ((2 * (2 * xb) - 2 * xc) - (xb + xc)),
        sub_add_sub_cancel (2 * (2 * xb) - 2 * xc) (xb + xc) (2 * xa),
        ← mul_sub 2 (2 * xb) xc, ← mul_sub 2 (2 * xb - xc) xa, mul_comm 2 _]
  have h_b :
      clarkeBetaScaled xb xc xa =
        parkQScaled (parkCosR (1 : F)) (parkSinRScaled (1 : F))
          (clarkeAlpha xa xb xc) (clarkeBetaScaled xa xb xc) := by
    rw [h_t1.1, h_t1.2]
    apply eq_of_mul_right_cancel two_ne_zero
    apply eq_of_mul_right_cancel m44_three_ne_zero
    unfold parkQScaled clarkeAlpha clarkeBetaScaled
    have h_lhs : (((xc - xa) / 3) * 2) * 3 = (xc - xa) * 2 := by
      rw [mul_assoc, mul_comm 2 3, ← mul_assoc, div_mul_cancel _ m44_three_ne_zero]
    have h_rhs1 :
        ((-(((1 : F) / 2) * (((2 * xa - xb) - xc) / 3))) * 2) * 3 = -((2 * xa - xb) - xc) := by
      calc ((-(((1 : F) / 2) * (((2 * xa - xb) - xc) / 3))) * 2) * 3
        _ = ((-((((1 : F) / 2) * 2) * (((2 * xa - xb) - xc) / 3)))) * 3 := by
            rw [neg_mul, mul_assoc ((1 : F) / 2) _ 2, mul_comm _ 2,
                ← mul_assoc ((1 : F) / 2) 2 _]
        _ = -((((2 * xa - xb) - xc) / 3) * 3) := by
            rw [div_mul_cancel (1 : F) two_ne_zero, one_mul, neg_mul]
        _ = -((2 * xa - xb) - xc) := by rw [div_mul_cancel _ m44_three_ne_zero]
    have h_rhs2 :
        (((-((1 : F) / 2)) * ((xb - xc) / 3)) * 2) * 3 = -(xb - xc) := by
      calc (((-((1 : F) / 2)) * ((xb - xc) / 3)) * 2) * 3
        _ = (((-((1 : F) / 2)) * 2) * ((xb - xc) / 3)) * 3 := by
            rw [mul_assoc (-((1 : F) / 2)) _ 2, mul_comm _ 2,
                ← mul_assoc (-((1 : F) / 2)) 2 _]
        _ = (-1) * (((xb - xc) / 3) * 3) := by
            rw [neg_mul ((1 : F) / 2) 2, div_mul_cancel (1 : F) two_ne_zero, mul_assoc]
        _ = -(xb - xc) := by rw [div_mul_cancel _ m44_three_ne_zero, neg_mul, one_mul]
    rw [add_mul, add_mul, h_lhs, h_rhs1, h_rhs2]
    apply Eq.symm
    calc -((2 * xa - xb) - xc) + (-(xb - xc))
      _ = ((xc - 2 * xa) + xb) + (xc - xb) := by
          rw [neg_sub (2 * xa - xb) xc, m44_sub_sub_neg xc (2 * xa) xb, neg_sub xb xc]
      _ = (xc - 2 * xa) + (xb + (xc - xb)) := add_assoc _ xb (xc - xb)
      _ = (xc - 2 * xa) + xc := by rw [add_comm xb (xc - xb), sub_add_cancel]
      _ = 2 * xc - 2 * xa := by rw [m44_sub_add_eq_add_sub, ← m44_two_mul xc]
      _ = (xc - xa) * 2 := by rw [← mul_sub 2 xc xa, mul_comm 2 (xc - xa)]
  exact ⟨h_z, h_a, h_b⟩

/-! ### 44.5 Synchronous `dq0` Permanent-Magnet & Salient-Pole Reluctance Motor Electromechanical Conservation -/

/-- Stored 3-phase stator magnetic energy in the `√3`-free synchronous `(d, q, 0)` rotor frame:
    `E_mag = (3 * L_0 * i_0²) / 2 + (((3 / 2) * L_d) * i_d²) / 2 + (((3 / 2) * (3 * L_q)) * i_{q,sc}²) / 2`. -/
def syncMagEnergyDQ0 (L_0 L_d L_q i0 id iq_scaled : F) : F :=
  (((3 * L_0) * sq i0) / 2 + (((3 / 2) * L_d) * sq id) / 2) +
  ((((3 / 2) * (3 * L_q)) * sq iq_scaled) / 2)

/-- Stored mechanical rotational kinetic energy of the synchronous rotor shaft:
    `E_kin = (J_rot * ω²) / 2`. -/
def syncRotorKinEnergy (J_rot omega : F) : F :=
  (J_rot * sq omega) / 2

/-- Emergent `√3`-free electromagnetic air-gap torque combining Permanent-Magnet Lorentz alignment
    torque `(((3 * 3) / 2) * k_pole) * (psi_pm * iq_sc_bar)` and Salient-Pole anisotropy reluctance
    torque `(((3 * 3) / 2) * k_pole) * ((L_d - L_q) * (id_bar * iq_sc_bar))`: -/
def syncAirGapTorque (k_pole psi_pm L_d L_q id_bar iq_sc_bar : F) : F :=
  (((3 * 3) / 2) * k_pole) * (psi_pm * iq_sc_bar + (L_d - L_q) * (id_bar * iq_sc_bar))

/-- Operational discrete-step state and physical parameters of a 3-phase Permanent-Magnet &
    Salient-Pole Reluctance Synchronous Machine (`PMSM / SynRM`) coupled to physical `(a, b, c)`
    stator terminals and a rotating mechanical shaft over any `OrderedField F` (zero `√3` required). -/
structure ThreePhaseSyncMachineStep (F : Type u) [OrderedField F] where
  dt        : F
  va_bar    : F
  vb_bar    : F
  vc_bar    : F
  ia_bar    : F
  ib_bar    : F
  ic_bar    : F
  cr        : F
  sr        : F
  L_0       : F
  L_d       : F
  L_q       : F
  R_s       : F
  k_pole    : F
  psi_pm    : F
  J_rot     : F
  B_wind    : F
  tau_shaft : F
  i0_0      : F
  i0_1      : F
  id_0      : F
  id_1      : F
  iq_sc_0   : F
  iq_sc_1   : F
  omega_0   : F
  omega_1   : F
  omega_bar : F
  h_circle  : sq cr + 3 * sq sr = 1
  h_i0_mid  : clarkeZero ia_bar ib_bar ic_bar = (i0_1 + i0_0) / 2
  h_id_mid  : parkD cr sr (clarkeAlpha ia_bar ib_bar ic_bar) (clarkeBetaScaled ia_bar ib_bar ic_bar) =
                (id_1 + id_0) / 2
  h_iq_mid  : parkQScaled cr sr (clarkeAlpha ia_bar ib_bar ic_bar) (clarkeBetaScaled ia_bar ib_bar ic_bar) =
                (iq_sc_1 + iq_sc_0) / 2
  h_om_mid  : omega_bar = (omega_1 + omega_0) / 2
  h_zero_eq : L_0 * (i0_1 - i0_0) =
                dt * (clarkeZero va_bar vb_bar vc_bar - R_s * clarkeZero ia_bar ib_bar ic_bar)
  h_d_eq    : L_d * (id_1 - id_0) =
                dt * ((parkD cr sr (clarkeAlpha va_bar vb_bar vc_bar) (clarkeBetaScaled va_bar vb_bar vc_bar) -
                       R_s * parkD cr sr (clarkeAlpha ia_bar ib_bar ic_bar) (clarkeBetaScaled ia_bar ib_bar ic_bar)) +
                      3 * (k_pole * omega_bar) *
                        (L_q * parkQScaled cr sr (clarkeAlpha ia_bar ib_bar ic_bar)
                                 (clarkeBetaScaled ia_bar ib_bar ic_bar)))
  h_q_eq    : L_q * (iq_sc_1 - iq_sc_0) =
                dt * ((parkQScaled cr sr (clarkeAlpha va_bar vb_bar vc_bar) (clarkeBetaScaled va_bar vb_bar vc_bar) -
                       R_s * parkQScaled cr sr (clarkeAlpha ia_bar ib_bar ic_bar) (clarkeBetaScaled ia_bar ib_bar ic_bar)) -
                      (k_pole * omega_bar) *
                        (L_d * parkD cr sr (clarkeAlpha ia_bar ib_bar ic_bar)
                                 (clarkeBetaScaled ia_bar ib_bar ic_bar) + psi_pm))
  h_rotor   : J_rot * (omega_1 - omega_0) =
                dt * ((syncAirGapTorque k_pole psi_pm L_d L_q
                         (parkD cr sr (clarkeAlpha ia_bar ib_bar ic_bar) (clarkeBetaScaled ia_bar ib_bar ic_bar))
                         (parkQScaled cr sr (clarkeAlpha ia_bar ib_bar ic_bar) (clarkeBetaScaled ia_bar ib_bar ic_bar)) +
                       tau_shaft) - B_wind * omega_bar)

theorem m44_sync_motional_back_emf_balance
    (k_pole omega_bar psi_pm L_d L_q id_bar iq_sc_bar : F) :
    ((3 : F) / 2) * (((3 * (k_pole * omega_bar)) * (L_q * iq_sc_bar)) * id_bar) +
      (((3 : F) / 2) * 3) * ((-((k_pole * omega_bar) * (L_d * id_bar + psi_pm))) * iq_sc_bar) =
    -(syncAirGapTorque k_pole psi_pm L_d L_q id_bar iq_sc_bar * omega_bar) := by
  let K := (((3 * 3 : F) / 2) * k_pole) * omega_bar
  have h_d_mot :
      ((3 : F) / 2) * (((3 * (k_pole * omega_bar)) * (L_q * iq_sc_bar)) * id_bar) =
        K * (L_q * (id_bar * iq_sc_bar)) := by
    calc ((3 : F) / 2) * (((3 * (k_pole * omega_bar)) * (L_q * iq_sc_bar)) * id_bar)
      _ = (((3 : F) / 2) * (3 * (k_pole * omega_bar))) * ((L_q * iq_sc_bar) * id_bar) := by
          rw [mul_assoc (3 * (k_pole * omega_bar)) (L_q * iq_sc_bar) id_bar,
              ← mul_assoc ((3 : F) / 2) (3 * (k_pole * omega_bar)) _]
      _ = ((((3 : F) / 2) * 3) * (k_pole * omega_bar)) * (L_q * (id_bar * iq_sc_bar)) := by
          rw [← mul_assoc ((3 : F) / 2) 3 (k_pole * omega_bar),
              mul_assoc L_q iq_sc_bar id_bar, mul_comm iq_sc_bar id_bar]
      _ = K * (L_q * (id_bar * iq_sc_bar)) := by
          unfold K
          rw [m44_three_halves_mul_three, mul_assoc (((3 * 3 : F) / 2)) k_pole omega_bar]
  have h_q_mot :
      (((3 : F) / 2) * 3) * ((-((k_pole * omega_bar) * (L_d * id_bar + psi_pm))) * iq_sc_bar) =
        -(K * (psi_pm * iq_sc_bar + L_d * (id_bar * iq_sc_bar))) := by
    have h_inner :
        (L_d * id_bar + psi_pm) * iq_sc_bar =
          psi_pm * iq_sc_bar + L_d * (id_bar * iq_sc_bar) := by
      rw [add_mul, mul_assoc L_d id_bar iq_sc_bar, add_comm]
    calc (((3 : F) / 2) * 3) * ((-((k_pole * omega_bar) * (L_d * id_bar + psi_pm))) * iq_sc_bar)
      _ = -((((3 : F) / 2) * 3) * (((k_pole * omega_bar) * (L_d * id_bar + psi_pm)) * iq_sc_bar)) := by
          rw [neg_mul, mul_neg]
      _ = -(((((3 : F) / 2) * 3) * (k_pole * omega_bar)) * ((L_d * id_bar + psi_pm) * iq_sc_bar)) := by
          rw [mul_assoc (k_pole * omega_bar) (L_d * id_bar + psi_pm) iq_sc_bar,
              ← mul_assoc (((3 : F) / 2) * 3) (k_pole * omega_bar) _]
      _ = -(K * (psi_pm * iq_sc_bar + L_d * (id_bar * iq_sc_bar))) := by
          unfold K
          rw [m44_three_halves_mul_three, mul_assoc (((3 * 3 : F) / 2)) k_pole omega_bar, h_inner]
  have h_tau :
      syncAirGapTorque k_pole psi_pm L_d L_q id_bar iq_sc_bar * omega_bar =
        K * ((psi_pm * iq_sc_bar + L_d * (id_bar * iq_sc_bar)) - L_q * (id_bar * iq_sc_bar)) := by
    unfold syncAirGapTorque K
    rw [mul_comm ((((3 * 3 : F) / 2) * k_pole) * _) omega_bar,
        ← mul_assoc omega_bar (((3 * 3 : F) / 2) * k_pole) _,
        mul_comm omega_bar (((3 * 3 : F) / 2) * k_pole),
        sub_mul L_d L_q (id_bar * iq_sc_bar),
        m44_add_sub_assoc (psi_pm * iq_sc_bar) (L_d * (id_bar * iq_sc_bar))
          (L_q * (id_bar * iq_sc_bar))]
  rw [h_d_mot, h_q_mot, h_tau,
      mul_sub K (psi_pm * iq_sc_bar + L_d * (id_bar * iq_sc_bar)) (L_q * (id_bar * iq_sc_bar)),
      neg_sub, ← sub_eq_add_neg]

/-- **Theorem 44.13 (`emergent_three_phase_synchronous_machine_conservation`)**:
    **Exact First-Law Electromechanical Energy Conservation of a 3-Phase Permanent-Magnet &
    Salient-Pole Reluctance Synchronous Machine (`PMSM / SynRM`) over ANY `OrderedField F`**:
    Without `√3` or calculus, across ANY discrete step `S : ThreePhaseSyncMachineStep F`:
    1. **Stator Electromagnetic Balance**: `dE_mag_dq + Q_stator_copper = W_3phase_elec - dt * (tau_em * omega_bar)`,
    2. **Rotor Shaft Mechanical Balance**: `dE_rotor_kin + Q_rotor_windage = dt * (tau_em * omega_bar) + W_shaft`,
    3. **Global Electromechanical Conservation**:
         `dE_mag_dq + dE_rotor_kin + Q_stator_copper + Q_rotor_windage = W_3phase_elec + W_shaft`! -/
theorem emergent_three_phase_synchronous_machine_conservation
    (S : ThreePhaseSyncMachineStep F) :
    let dE_mag_dq :=
      syncMagEnergyDQ0 S.L_0 S.L_d S.L_q S.i0_1 S.id_1 S.iq_sc_1 -
      syncMagEnergyDQ0 S.L_0 S.L_d S.L_q S.i0_0 S.id_0 S.iq_sc_0
    let dE_rotor_kin :=
      syncRotorKinEnergy S.J_rot S.omega_1 - syncRotorKinEnergy S.J_rot S.omega_0
    let Q_stator_copper :=
      S.dt * (S.R_s * ((sq S.ia_bar + sq S.ib_bar) + sq S.ic_bar))
    let Q_rotor_windage :=
      S.dt * (S.B_wind * sq S.omega_bar)
    let W_3phase_elec :=
      S.dt * ((S.va_bar * S.ia_bar + S.vb_bar * S.ib_bar) + S.vc_bar * S.ic_bar)
    let W_shaft :=
      S.dt * (S.tau_shaft * S.omega_bar)
    let tau_em :=
      syncAirGapTorque S.k_pole S.psi_pm S.L_d S.L_q
        (parkD S.cr S.sr (clarkeAlpha S.ia_bar S.ib_bar S.ic_bar)
           (clarkeBetaScaled S.ia_bar S.ib_bar S.ic_bar))
        (parkQScaled S.cr S.sr (clarkeAlpha S.ia_bar S.ib_bar S.ic_bar)
           (clarkeBetaScaled S.ia_bar S.ib_bar S.ic_bar))
    dE_mag_dq + Q_stator_copper = W_3phase_elec - S.dt * (tau_em * S.omega_bar) ∧
    dE_rotor_kin + Q_rotor_windage = S.dt * (tau_em * S.omega_bar) + W_shaft ∧
    dE_mag_dq + dE_rotor_kin + Q_stator_copper + Q_rotor_windage = W_3phase_elec + W_shaft := by
  intro dE_mag_dq dE_rotor_kin Q_stator_copper Q_rotor_windage W_3phase_elec W_shaft tau_em
  let v0_bar := clarkeZero S.va_bar S.vb_bar S.vc_bar
  let i0_bar := clarkeZero S.ia_bar S.ib_bar S.ic_bar
  let vd_bar := parkD S.cr S.sr (clarkeAlpha S.va_bar S.vb_bar S.vc_bar)
                  (clarkeBetaScaled S.va_bar S.vb_bar S.vc_bar)
  let vq_bar := parkQScaled S.cr S.sr (clarkeAlpha S.va_bar S.vb_bar S.vc_bar)
                  (clarkeBetaScaled S.va_bar S.vb_bar S.vc_bar)
  let id_bar := parkD S.cr S.sr (clarkeAlpha S.ia_bar S.ib_bar S.ic_bar)
                  (clarkeBetaScaled S.ia_bar S.ib_bar S.ic_bar)
  let iq_bar := parkQScaled S.cr S.sr (clarkeAlpha S.ia_bar S.ib_bar S.ic_bar)
                  (clarkeBetaScaled S.ia_bar S.ib_bar S.ic_bar)
  have h_zero_evol :
      S.L_0 * (S.i0_1 - S.i0_0) = S.dt * ((v0_bar - S.R_s * i0_bar) + 0) := by
    rw [add_zero]
    exact S.h_zero_eq
  have h_step0 :=
    m44_weighted_ind_axis_step (k := (3 : F)) S.h_i0_mid h_zero_evol
  have h_step_d :=
    m44_weighted_ind_axis_step (k := (3 : F) / 2) S.h_id_mid S.h_d_eq
  have h_q_evol :
      S.L_q * (S.iq_sc_1 - S.iq_sc_0) =
        S.dt * ((vq_bar - S.R_s * iq_bar) + (-((S.k_pole * S.omega_bar) * (S.L_d * id_bar + S.psi_pm)))) := by
    rw [← sub_eq_add_neg]
    exact S.h_q_eq
  have h_step_q :=
    m44_weighted_ind_axis_step (k := ((3 : F) / 2) * 3) S.h_iq_mid h_q_evol
  have h_abc_dq :=
    emergent_full_clarke_park_abc_to_dq0_power_invariance
      S.va_bar S.vb_bar S.vc_bar S.ia_bar S.ib_bar S.ic_bar S.h_circle
  have h_stator :
      dE_mag_dq + Q_stator_copper = W_3phase_elec - S.dt * (tau_em * S.omega_bar) := by
    let dE0 := ((3 * S.L_0) * sq S.i0_1) / 2 - ((3 * S.L_0) * sq S.i0_0) / 2
    let dEd := (((3 / 2) * S.L_d) * sq S.id_1) / 2 - (((3 / 2) * S.L_d) * sq S.id_0) / 2
    let dEq := ((((3 / 2) * (3 * S.L_q)) * sq S.iq_sc_1) / 2) -
               ((((3 / 2) * (3 * S.L_q)) * sq S.iq_sc_0) / 2)
    have h_dE_split : dE_mag_dq = (dE0 + dEd) + dEq := by
      unfold dE_mag_dq syncMagEnergyDQ0
      exact m44_three_diff_decomp _ _ _ _ _ _
    have h_dEq_assoc :
        ((((3 / 2) * 3) * S.L_q) * sq S.iq_sc_1) / 2 -
        ((((3 / 2) * 3) * S.L_q) * sq S.iq_sc_0) / 2 = dEq := by
      unfold dEq
      rw [mul_assoc ((3 : F) / 2) 3 S.L_q]
    rw [h_dEq_assoc] at h_step_q
    have h_Q_split :
        Q_stator_copper =
          (S.dt * (3 * (S.R_s * sq i0_bar)) + S.dt * ((3 / 2) * (S.R_s * sq id_bar))) +
          S.dt * (((3 / 2) * 3) * (S.R_s * sq iq_bar)) := by
      unfold Q_stator_copper
      rw [h_abc_dq.2]
      have h_rs :
          S.R_s * (3 * sq i0_bar + (3 / 2) * (sq id_bar + 3 * sq iq_bar)) =
            (3 * (S.R_s * sq i0_bar) + (3 / 2) * (S.R_s * sq id_bar)) +
            ((3 / 2) * 3) * (S.R_s * sq iq_bar) := by
        rw [mul_add S.R_s (3 * sq i0_bar) _,
            mul_add (3 / 2) (sq id_bar) (3 * sq iq_bar),
            mul_add S.R_s ((3 / 2) * sq id_bar) ((3 / 2) * (3 * sq iq_bar)),
            ← mul_assoc S.R_s 3 (sq i0_bar), mul_comm S.R_s 3, mul_assoc 3 S.R_s (sq i0_bar),
            ← mul_assoc S.R_s (3 / 2) (sq id_bar), mul_comm S.R_s (3 / 2),
            mul_assoc (3 / 2) S.R_s (sq id_bar),
            ← mul_assoc (3 / 2) 3 (sq iq_bar),
            ← mul_assoc S.R_s ((3 / 2) * 3) (sq iq_bar),
            mul_comm S.R_s ((3 / 2) * 3), mul_assoc ((3 / 2) * 3) S.R_s (sq iq_bar),
            add_assoc]
      rw [h_rs, mul_add S.dt _ _, mul_add S.dt _ _]
    have h_W_split :
        (S.dt * (3 * (v0_bar * i0_bar)) + S.dt * ((3 / 2) * (vd_bar * id_bar))) +
          S.dt * (((3 / 2) * 3) * (vq_bar * iq_bar)) = W_3phase_elec := by
      unfold W_3phase_elec
      rw [h_abc_dq.1, mul_add (3 / 2) (vd_bar * id_bar) (3 * (vq_bar * iq_bar)),
          ← mul_assoc (3 / 2) 3 (vq_bar * iq_bar),
          ← add_assoc (3 * (v0_bar * i0_bar)) _ _,
          mul_add S.dt _ _, mul_add S.dt _ _]
    rw [h_dE_split, h_Q_split,
        add_add_add_comm (dE0 + dEd) dEq _ _,
        add_add_add_comm dE0 dEd _ _,
        h_step0, h_step_d, h_step_q,
        zero_mul, mul_zero, mul_zero, add_zero,
        add_assoc (S.dt * (3 * (v0_bar * i0_bar)))
          (S.dt * ((3 / 2) * (vd_bar * id_bar)) + _) _,
        add_add_add_comm
          (S.dt * ((3 / 2) * (vd_bar * id_bar)))
          _
          (S.dt * (((3 / 2) * 3) * (vq_bar * iq_bar)))
          _,
        ← add_assoc (S.dt * (3 * (v0_bar * i0_bar)))
          (S.dt * ((3 / 2) * (vd_bar * id_bar)) + S.dt * (((3 / 2) * 3) * (vq_bar * iq_bar)))
          _,
        ← add_assoc (S.dt * (3 * (v0_bar * i0_bar)))
          (S.dt * ((3 / 2) * (vd_bar * id_bar)))
          (S.dt * (((3 / 2) * 3) * (vq_bar * iq_bar))),
        h_W_split, ← mul_add S.dt _ _,
        m44_sync_motional_back_emf_balance, mul_neg, ← sub_eq_add_neg]
  have h_rotor :
      dE_rotor_kin + Q_rotor_windage = S.dt * (tau_em * S.omega_bar) + W_shaft := by
    have h_rot_evol :
        S.J_rot * (S.omega_1 - S.omega_0) =
          S.dt * ((S.tau_shaft - S.B_wind * S.omega_bar) + tau_em) := by
      have h_rearr :
          (tau_em + S.tau_shaft) - S.B_wind * S.omega_bar =
            (S.tau_shaft - S.B_wind * S.omega_bar) + tau_em := by
        rw [add_comm tau_em S.tau_shaft, ← m44_sub_add_eq_add_sub]
      rw [← h_rearr]
      exact S.h_rotor
    have h_step_r :=
      m44_weighted_ind_axis_step (k := (1 : F)) S.h_om_mid h_rot_evol
    rw [one_mul, one_mul, one_mul, one_mul] at h_step_r
    unfold dE_rotor_kin syncRotorKinEnergy Q_rotor_windage W_shaft
    rw [h_step_r, add_comm]
  have h_global :
      dE_mag_dq + dE_rotor_kin + Q_stator_copper + Q_rotor_windage = W_3phase_elec + W_shaft := by
    calc ((dE_mag_dq + dE_rotor_kin) + Q_stator_copper) + Q_rotor_windage
      _ = (dE_mag_dq + dE_rotor_kin) + (Q_stator_copper + Q_rotor_windage) :=
          add_assoc _ _ _
      _ = (dE_mag_dq + Q_stator_copper) + (dE_rotor_kin + Q_rotor_windage) :=
          add_add_add_comm dE_mag_dq dE_rotor_kin Q_stator_copper Q_rotor_windage
      _ = (W_3phase_elec - S.dt * (tau_em * S.omega_bar)) +
          (S.dt * (tau_em * S.omega_bar) + W_shaft) := by
          rw [h_stator, h_rotor]
      _ = ((W_3phase_elec - S.dt * (tau_em * S.omega_bar)) + S.dt * (tau_em * S.omega_bar)) +
          W_shaft := (add_assoc _ _ _).symm
      _ = W_3phase_elec + W_shaft := by rw [sub_add_cancel]
  exact ⟨h_stator, h_rotor, h_global⟩

/-- **Theorem 44.14 (`emergent_synchronous_machine_passive_decay`)**:
    **Unforced Shorted-Stator / Free-Shaft Lyapunov Coast-Down Energy Decay**:
    When all three stator terminals are shorted (`va_bar = vb_bar = vc_bar = 0`) and external
    shaft torque vanishes (`tau_shaft = 0`) with `0 ≤ dt`, `0 ≤ R_s`, `0 ≤ B_wind`:
    1. Total stored magnetic + rotor kinetic energy is unconditionally nonincreasing
       (`E_total_1 ≤ E_total_0`) despite nonlinear speed-coupled `dq` motional back-EMF,
    2. Whenever `0 < dt` and either stator current flows (`0 < R_s` and `ia_bar ≠ 0`) or the
       rotor spins (`0 < B_wind` and `omega_bar ≠ 0`), total stored energy **strictly decreases**
       (`E_total_1 < E_total_0`)! -/
theorem emergent_synchronous_machine_passive_decay
    (S : ThreePhaseSyncMachineStep F)
    (hva : S.va_bar = 0) (hvb : S.vb_bar = 0) (hvc : S.vc_bar = 0)
    (htau : S.tau_shaft = 0)
    (hdt : (0 : F) ≤ S.dt) (hRs : (0 : F) ≤ S.R_s) (hBw : (0 : F) ≤ S.B_wind) :
    let E0 := syncMagEnergyDQ0 S.L_0 S.L_d S.L_q S.i0_0 S.id_0 S.iq_sc_0 +
              syncRotorKinEnergy S.J_rot S.omega_0
    let E1 := syncMagEnergyDQ0 S.L_0 S.L_d S.L_q S.i0_1 S.id_1 S.iq_sc_1 +
              syncRotorKinEnergy S.J_rot S.omega_1
    E1 ≤ E0 ∧
    ((0 : F) < S.dt →
      (((0 : F) < S.R_s ∧ S.ia_bar ≠ 0) ∨ ((0 : F) < S.B_wind ∧ S.omega_bar ≠ 0)) →
      E1 < E0) := by
  intro E0 E1
  have h_cons := (emergent_three_phase_synchronous_machine_conservation S).2.2
  have h_w_zero :
      S.dt * ((S.va_bar * S.ia_bar + S.vb_bar * S.ib_bar) + S.vc_bar * S.ic_bar) +
        S.dt * (S.tau_shaft * S.omega_bar) = 0 := by
    rw [hva, hvb, hvc, htau, zero_mul, zero_mul, zero_mul, zero_mul,
        add_zero, add_zero, mul_zero, add_zero]
  let Q_cu := S.dt * (S.R_s * ((sq S.ia_bar + sq S.ib_bar) + sq S.ic_bar))
  let Q_wi := S.dt * (S.B_wind * sq S.omega_bar)
  have h_diff_eq : E0 - E1 = Q_cu + Q_wi := by
    have h_e_diff :
        (syncMagEnergyDQ0 S.L_0 S.L_d S.L_q S.i0_1 S.id_1 S.iq_sc_1 -
         syncMagEnergyDQ0 S.L_0 S.L_d S.L_q S.i0_0 S.id_0 S.iq_sc_0) +
        (syncRotorKinEnergy S.J_rot S.omega_1 - syncRotorKinEnergy S.J_rot S.omega_0) =
          E1 - E0 :=
      sub_add_sub_comm _ _ _ _
    have h_zero_sum : (E1 - E0) + (Q_cu + Q_wi) = 0 := by
      calc (E1 - E0) + (Q_cu + Q_wi)
        _ = ((E1 - E0) + Q_cu) + Q_wi := (add_assoc _ _ _).symm
        _ = 0 := by rw [← h_e_diff, h_cons, h_w_zero]
    have h_neg : Q_cu + Q_wi = -(E1 - E0) := eq_neg_of_add_eq_zero h_zero_sum
    rw [h_neg, neg_sub]
  have h_i_sq_nn : (0 : F) ≤ (sq S.ia_bar + sq S.ib_bar) + sq S.ic_bar :=
    add_nonneg (add_nonneg (sq_nonneg S.ia_bar) (sq_nonneg S.ib_bar)) (sq_nonneg S.ic_bar)
  have h_Qcu_nn : (0 : F) ≤ Q_cu :=
    mul_nonneg hdt (mul_nonneg hRs h_i_sq_nn)
  have h_Qwi_nn : (0 : F) ≤ Q_wi :=
    mul_nonneg hdt (mul_nonneg hBw (sq_nonneg S.omega_bar))
  have h_le : E1 ≤ E0 := by
    apply hyst_sub_nonneg_iff.mp
    rw [h_diff_eq]
    exact add_nonneg h_Qcu_nn h_Qwi_nn
  refine ⟨h_le, ?_⟩
  intro hdt_pos h_active
  apply lt_of_sub_pos
  rw [h_diff_eq]
  cases h_active with
  | inl h_cu =>
    have h_i_pos : (0 : F) < (sq S.ia_bar + sq S.ib_bar) + sq S.ic_bar :=
      add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h_cu.2) (sq_nonneg S.ib_bar))
        (sq_nonneg S.ic_bar)
    exact add_pos_of_pos_of_nonneg
      (OrderedField.mul_pos hdt_pos (OrderedField.mul_pos h_cu.1 h_i_pos))
      h_Qwi_nn
  | inr h_wi =>
    exact add_pos_of_nonneg_of_pos
      h_Qcu_nn
      (OrderedField.mul_pos hdt_pos (OrderedField.mul_pos h_wi.1 (sq_pos_of_ne_zero h_wi.2)))

/-- **Theorem 44.15 (`emergent_pure_reluctance_motor_torque`)**:
    **Magnet-Free Synchronous Reluctance Motor (`SynRM`) Anisotropy Torque Law**:
    With zero permanent magnets (`psi_pm = 0`), electromagnetic air-gap torque reduces purely to
    `(((3 * 3) / 2) * k_pole) * ((L_d - L_q) * (id_bar * iq_sc_bar))`, vanishing for isotropic
    cylindrical rotors (`L_d = L_q`) and generating **strictly positive shaft torque** whenever
    `0 < k_pole`, `L_q < L_d` (salient d-axis rotor), and `0 < id_bar * iq_sc_bar`! -/
theorem emergent_pure_reluctance_motor_torque
    (k_pole L_d L_q id_bar iq_sc_bar : F) :
    syncAirGapTorque k_pole 0 L_d L_q id_bar iq_sc_bar =
      (((3 * 3) / 2) * k_pole) * ((L_d - L_q) * (id_bar * iq_sc_bar)) ∧
    (L_d = L_q → syncAirGapTorque k_pole 0 L_d L_q id_bar iq_sc_bar = 0) ∧
    ((0 : F) < k_pole → L_q < L_d → (0 : F) < id_bar * iq_sc_bar →
      (0 : F) < syncAirGapTorque k_pole 0 L_d L_q id_bar iq_sc_bar) := by
  have h_eq :
      syncAirGapTorque k_pole 0 L_d L_q id_bar iq_sc_bar =
        (((3 * 3) / 2) * k_pole) * ((L_d - L_q) * (id_bar * iq_sc_bar)) := by
    unfold syncAirGapTorque
    rw [zero_mul, zero_add]
  refine ⟨h_eq, ?_, ?_⟩
  · intro h_iso
    rw [h_eq, h_iso, sub_self, zero_mul, mul_zero]
  · intro hk hsal hprod
    rw [h_eq]
    have h_92_pos : (0 : F) < (3 * 3) / 2 :=
      div_pos (OrderedField.mul_pos three_pos three_pos) two_pos
    exact OrderedField.mul_pos
      (OrderedField.mul_pos h_92_pos hk)
      (OrderedField.mul_pos (sub_pos_of_lt hsal) hprod)

/-- **Theorem 44.16 (`emergent_synchronous_machine_trajectory_conservation`)**:
    **`K`-Step Variable-`dt` Synchronous Rotating-Field Trajectory Conservation**:
    Across `K : Nat` consecutive discrete steps `S : Nat → ThreePhaseSyncMachineStep F` with
    continuous state handoff (`i0_0 (k+1) = i0_1 k`, `id_0 (k+1) = id_1 k`, `iq_sc_0 (k+1) = iq_sc_1 k`,
    `omega_0 (k+1) = omega_1 k`) and constant machine parameters `(L_0, L_d, L_q, J_rot)` — even as
    the rotor electrical angle `(cr k, sr k)` rotates arbitrarily along `sq (cr k) + 3 * sq (sr k) = 1`
    at every step — total end-to-end magnetic + rotor kinetic energy change plus cumulative 3-phase
    stator copper and rotor windage dissipation equals cumulative 3-phase electrical + shaft work! -/
theorem emergent_synchronous_machine_trajectory_conservation
    (K : Nat) (L_0 L_d L_q J_rot : F)
    (S : Nat → ThreePhaseSyncMachineStep F)
    (h_params : ∀ k : Nat,
      (S k).L_0 = L_0 ∧ (S k).L_d = L_d ∧ (S k).L_q = L_q ∧ (S k).J_rot = J_rot)
    (h_handoff : ∀ k : Nat,
      (S (k + 1)).i0_0 = (S k).i0_1 ∧
      (S (k + 1)).id_0 = (S k).id_1 ∧
      (S (k + 1)).iq_sc_0 = (S k).iq_sc_1 ∧
      (S (k + 1)).omega_0 = (S k).omega_1) :
    let U := fun k : Nat =>
      syncMagEnergyDQ0 L_0 L_d L_q (S k).i0_0 (S k).id_0 (S k).iq_sc_0 +
      syncRotorKinEnergy J_rot (S k).omega_0
    let dJ := fun k : Nat =>
      (S k).dt * ((S k).R_s * ((sq (S k).ia_bar + sq (S k).ib_bar) + sq (S k).ic_bar)) +
      (S k).dt * ((S k).B_wind * sq (S k).omega_bar)
    let dW := fun k : Nat =>
      (S k).dt * (((S k).va_bar * (S k).ia_bar + (S k).vb_bar * (S k).ib_bar) +
                  (S k).vc_bar * (S k).ic_bar) +
      (S k).dt * ((S k).tau_shaft * (S k).omega_bar)
    (U K - U 0) + cumTrajectorySum dJ K = cumTrajectorySum dW K := by
  intro U dJ dW
  apply simulator_trajectory_conservation K U dJ dW
  intro k
  have hp := h_params k
  have hh := h_handoff k
  have h_step := (emergent_three_phase_synchronous_machine_conservation (S k)).2.2
  have h_u_diff :
      U (k + 1) - U k =
        (syncMagEnergyDQ0 (S k).L_0 (S k).L_d (S k).L_q (S k).i0_1 (S k).id_1 (S k).iq_sc_1 -
         syncMagEnergyDQ0 (S k).L_0 (S k).L_d (S k).L_q (S k).i0_0 (S k).id_0 (S k).iq_sc_0) +
        (syncRotorKinEnergy (S k).J_rot (S k).omega_1 -
         syncRotorKinEnergy (S k).J_rot (S k).omega_0) := by
    unfold U
    rw [hh.1, hh.2.1, hh.2.2.1, hh.2.2.2, ← hp.1, ← hp.2.1, ← hp.2.2.1, ← hp.2.2.2]
    exact (sub_add_sub_comm _ _ _ _).symm
  rw [h_u_diff]
  unfold dJ dW
  rw [← add_assoc _
        ((S k).dt * ((S k).R_s * ((sq (S k).ia_bar + sq (S k).ib_bar) + sq (S k).ic_bar)))
        ((S k).dt * ((S k).B_wind * sq (S k).omega_bar))]
  exact h_step

end PolyphaseClarkeParkAndRotatingFieldModule
