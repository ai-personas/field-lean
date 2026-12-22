/-! ## Module 68: Shattering Wave Phase-Lag, Stopband Cutoffs, & Evanescent Sub-Wavelength Decay via Gapless `CRLH` Negative-Index Metamaterials & Pendry's Discrete `SL(2, F)` Flat Superlens -/

section SubWavelengthMetamaterialNegativeIndexSuperlensModule

variable {F : Type u} [OrderedField F]

/-! ### `m68_` Algebraic Sign, Quotient, & Polynomial Factorization Helpers over `OrderedField F` -/

private theorem m68_ne_of_lt {a b : F} (h : a < b) : a ≠ b :=
  fun heq => ne_of_gt h heq.symm

private theorem m68_eq_of_mul_left_cancel {k a b : F} (hk : k ≠ 0) (h : k * a = k * b) : a = b := by
  apply eq_of_mul_right_cancel hk
  rw [mul_comm a k, h, mul_comm k b]

private theorem m68_mul_eq_zero_iff {a b : F} : a * b = 0 ↔ (a = 0 ∨ b = 0) := by
  constructor
  · intro hab
    cases OrderedField.lt_trichotomy a 0 with
    | inl hlt =>
      have ha : a ≠ 0 := m68_ne_of_lt hlt
      have hb : b = 0 := by
        calc b
          _ = (inv a * a) * b := by rw [inv_mul_cancel ha, one_mul]
          _ = inv a * (a * b) := mul_assoc (inv a) a b
          _ = 0 := by rw [hab, mul_zero]
      exact Or.inr hb
    | inr hrest =>
      cases hrest with
      | inl ha0 => exact Or.inl ha0
      | inr hgt =>
        have ha : a ≠ 0 := ne_of_gt hgt
        have hb : b = 0 := by
          calc b
            _ = (inv a * a) * b := by rw [inv_mul_cancel ha, one_mul]
            _ = inv a * (a * b) := mul_assoc (inv a) a b
            _ = 0 := by rw [hab, mul_zero]
        exact Or.inr hb
  · intro hor
    cases hor with
    | inl ha0 => rw [ha0, zero_mul]
    | inr hb0 => rw [hb0, mul_zero]

private theorem m68_neg_of_neg_pos {x : F} (h : (0 : F) < -x) : x < 0 := by
  have h1 := OrderedField.add_lt_add_left h x
  rw [add_zero, add_neg_cancel] at h1
  exact h1

private theorem m68_mul_neg_of_pos_of_neg {a b : F} (ha : (0 : F) < a) (hb : b < 0) : a * b < 0 := by
  apply m68_neg_of_neg_pos
  rw [← mul_neg]
  exact OrderedField.mul_pos ha (neg_pos_of_neg hb)

private theorem m68_mul_neg_of_neg_of_pos {a b : F} (ha : a < 0) (hb : (0 : F) < b) : a * b < 0 := by
  rw [mul_comm]
  exact m68_mul_neg_of_pos_of_neg hb ha

theorem m68_mul_pos_of_neg_of_neg {a b : F} (ha : a < 0) (hb : b < 0) : (0 : F) < a * b := by
  have h := OrderedField.mul_pos (neg_pos_of_neg ha) (neg_pos_of_neg hb)
  rw [neg_mul_neg] at h
  exact h

private theorem m68_inv_ne_zero {a : F} (ha : a ≠ 0) : inv a ≠ 0 := by
  intro h0
  have h1 : (1 : F) = 0 := by
    rw [← mul_inv_cancel ha, h0, mul_zero]
  exact ne_of_gt OrderedField.zero_lt_one h1

theorem m68_inv_neg_of_neg {a : F} (ha : a < 0) : inv a < 0 := by
  have hna_pos : (0 : F) < -a := neg_pos_of_neg ha
  have hna_ne : -a ≠ 0 := ne_of_gt hna_pos
  have ha_ne : a ≠ 0 := m68_ne_of_lt ha
  have heq : inv (-a) = -(inv a) := by
    apply m68_eq_of_mul_left_cancel hna_ne
    calc (-a) * inv (-a)
      _ = 1 := mul_inv_cancel hna_ne
      _ = a * inv a := (mul_inv_cancel ha_ne).symm
      _ = (-a) * (-(inv a)) := (neg_mul_neg a (inv a)).symm
  have hpos : (0 : F) < -(inv a) := by
    rw [← heq]
    exact inv_pos hna_pos
  exact m68_neg_of_neg_pos hpos

theorem m68_div_neg_of_pos_of_neg {a b : F} (ha : (0 : F) < a) (hb : b < 0) : a / b < 0 := by
  rw [div_eq_mul_inv]
  exact m68_mul_neg_of_pos_of_neg ha (m68_inv_neg_of_neg hb)

private theorem m68_div_neg_of_neg_of_pos {a b : F} (ha : a < 0) (hb : (0 : F) < b) : a / b < 0 := by
  rw [div_eq_mul_inv]
  exact m68_mul_neg_of_neg_of_pos ha (inv_pos hb)

theorem m68_div_pos_of_neg_of_neg {a b : F} (ha : a < 0) (hb : b < 0) : (0 : F) < a / b := by
  rw [div_eq_mul_inv]
  exact m68_mul_pos_of_neg_of_neg ha (m68_inv_neg_of_neg hb)

private theorem m68_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) : (0 : F) ≤ a / b := by
  rw [div_eq_mul_inv]
  exact mul_nonneg ha (le_of_lt (inv_pos hb))

private theorem m68_inv_mul {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    inv (a * b) = inv a * inv b := by
  apply m68_eq_of_mul_left_cancel (mul_ne_zero ha hb)
  calc (a * b) * inv (a * b)
    _ = 1 := mul_inv_cancel (mul_ne_zero ha hb)
    _ = 1 * 1 := (mul_one 1).symm
    _ = (a * inv a) * (b * inv b) := by rw [mul_inv_cancel ha, mul_inv_cancel hb]
    _ = (a * b) * (inv a * inv b) := mul_mul_mul_comm a (inv a) b (inv b)

private theorem m68_div_mul_div (a c : F) {b d : F} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  rw [div_eq_mul_inv a b, div_eq_mul_inv c d, div_eq_mul_inv (a * c) (b * d),
      mul_mul_mul_comm a (inv b) c (inv d), m68_inv_mul hb hd]

private theorem m68_div_mul_num (a b c : F) : (a / b) * c = (a * c) / b := by
  rw [div_eq_mul_inv a b, mul_assoc a (inv b) c, mul_comm (inv b) c,
      ← mul_assoc a c (inv b), ← div_eq_mul_inv (a * c) b]

private theorem m68_div_eq_div_iff {a b c d : F} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b = c / d ↔ a * d = c * b := by
  have hbd : b * d ≠ 0 := mul_ne_zero hb hd
  have hl : (a / b) * (b * d) = a * d := by
    rw [← mul_assoc, div_mul_cancel a hb]
  have hr : (c / d) * (b * d) = c * b := by
    rw [mul_comm b d, ← mul_assoc, div_mul_cancel c hd]
  constructor
  · intro h
    rw [← hl, h, hr]
  · intro h
    apply eq_of_mul_right_cancel hbd
    rw [hl, h, hr]

private theorem m68_add_div_same (a b c : F) : a / c + b / c = (a + b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← add_mul]

private theorem m68_sub_div_same (a b c : F) : a / c - b / c = (a - b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← sub_mul]

theorem m68_sub_one_div (x : F) {y : F} (hy : y ≠ 0) :
    x - 1 / y = (x * y - 1) / y := by
  rw [← m68_sub_div_same (x * y) 1 y, mul_div_cancel_right x hy]

private theorem m68_neg_div (a b : F) : (-a) / b = -(a / b) := by
  rw [div_eq_mul_inv, neg_mul, ← div_eq_mul_inv]

private theorem m68_div_neg (a : F) {b : F} (hb : b ≠ 0) : a / (-b) = -(a / b) := by
  have hnb : -b ≠ 0 := by
    intro h0
    exact hb (eq_zero_of_neg_eq_zero h0)
  apply eq_of_mul_right_cancel hnb
  calc (a / (-b)) * (-b)
    _ = a := div_mul_cancel a hnb
    _ = (a / b) * b := (div_mul_cancel a hb).symm
    _ = (-(a / b)) * (-b) := (neg_mul_neg (a / b) b).symm

private theorem m68_div_ne_zero {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : a / b ≠ 0 := by
  rw [div_eq_mul_inv]
  exact mul_ne_zero ha (m68_inv_ne_zero hb)

private theorem m68_sq_mul (a b : F) : sq (a * b) = sq a * sq b := by
  unfold sq
  exact mul_mul_mul_comm a b a b

private theorem m68_sq_div (a : F) {b : F} (hb : b ≠ 0) : sq (a / b) = sq a / sq b := by
  unfold sq
  exact m68_div_mul_div a a hb hb

/-! ### `m68_` Composite Right/Left-Handed (`CRLH`) Dispersion & Bloch Definitions -/

/-- Series reactance of a `CRLH` unit cell (`L_R` in series with `C_L`) at angular frequency `w`:
    `X_ser(w) = w * L_R - 1 / (w * C_L)`. -/
def m68_crlhSeriesReactance (L_R C_L w : F) : F :=
  w * L_R - 1 / (w * C_L)

/-- Shunt susceptance of a `CRLH` unit cell (`C_R` in parallel with `L_L`) at angular frequency `w`:
    `B_sh(w) = w * C_R - 1 / (w * L_L)`. -/
def m68_crlhShuntSusceptance (C_R L_L w : F) : F :=
  w * C_R - 1 / (w * L_L)

/-- Squared-frequency Bloch dispersion product `X_ser * B_sh` parameterized directly by `w_sq = w^2`:
    `((w_sq * (L_R * C_L) - 1) * (w_sq * (L_L * C_R) - 1)) / (w_sq * (C_L * L_L))`.
    Positive in passbands (LH and RH); strictly negative in an unbalanced evanescent stopband. -/
def m68_crlhDispersionProductSq (L_R C_L C_R L_L w_sq : F) : F :=
  ((w_sq * (L_R * C_L) - 1) * (w_sq * (L_L * C_R) - 1)) / (w_sq * (C_L * L_L))

/-- Signed balanced `CRLH` Bloch wavenumber `β_bal(w) = X_ser(w) / Z_0`:
    strictly negative (`β < 0`, backward wave) below transition, zero (`β = 0`, infinite wavelength)
    at the Dirac transition, and strictly positive (`β > 0`, forward wave) above transition. -/
def m68_crlhBalancedWavenumber (L_R C_L Z_0 w : F) : F :=
  m68_crlhSeriesReactance L_R C_L w / Z_0

theorem m68_crlhSeriesReactance_factor {L_R C_L w : F} (hw : w ≠ 0) (hCL : C_L ≠ 0) :
    m68_crlhSeriesReactance L_R C_L w = (sq w * (L_R * C_L) - 1) / (w * C_L) := by
  unfold m68_crlhSeriesReactance sq
  rw [m68_sub_one_div (w * L_R) (mul_ne_zero hw hCL), mul_mul_mul_comm w L_R w C_L]

theorem m68_crlhShuntSusceptance_factor {C_R L_L w : F} (hw : w ≠ 0) (hLL : L_L ≠ 0) :
    m68_crlhShuntSusceptance C_R L_L w = (sq w * (L_L * C_R) - 1) / (w * L_L) := by
  unfold m68_crlhShuntSusceptance sq
  rw [m68_sub_one_div (w * C_R) (mul_ne_zero hw hLL), mul_mul_mul_comm w C_R w L_L,
      mul_comm C_R L_L]

theorem m68_crlhReactanceSusceptance_eq_dispSq {L_R C_L C_R L_L w : F}
    (hw : w ≠ 0) (hCL : C_L ≠ 0) (hLL : L_L ≠ 0) :
    m68_crlhSeriesReactance L_R C_L w * m68_crlhShuntSusceptance C_R L_L w =
      m68_crlhDispersionProductSq L_R C_L C_R L_L (sq w) := by
  unfold m68_crlhDispersionProductSq
  rw [m68_crlhSeriesReactance_factor hw hCL, m68_crlhShuntSusceptance_factor hw hLL,
      m68_div_mul_div _ _ (mul_ne_zero hw hCL) (mul_ne_zero hw hLL)]
  unfold sq
  rw [mul_mul_mul_comm w C_L w L_L]

theorem m68_balanced_dispSq_eq_nonneg_square {L_R C_L C_R L_L w_sq : F}
    (hCL : (0 : F) < C_L) (hLL : (0 : F) < L_L) (hw_sq : (0 : F) < w_sq)
    (h_bal : L_R * C_L = L_L * C_R) :
    (0 : F) ≤ m68_crlhDispersionProductSq L_R C_L C_R L_L w_sq := by
  unfold m68_crlhDispersionProductSq
  rw [← h_bal]
  have h_num : (0 : F) ≤ sq (w_sq * (L_R * C_L) - 1) := sq_nonneg _
  have h_den : (0 : F) < w_sq * (C_L * L_L) :=
    OrderedField.mul_pos hw_sq (OrderedField.mul_pos hCL hLL)
  exact m68_div_nonneg h_num h_den

theorem m68_unbalanced_midpoint_dispSq_neg {L_R C_L C_R L_L : F}
    (hLR : (0 : F) < L_R) (hCL : (0 : F) < C_L) (hCR : (0 : F) < C_R) (hLL : (0 : F) < L_L)
    (h_unbal : L_R * C_L ≠ L_L * C_R) :
    let w_se_sq := 1 / (L_R * C_L)
    let w_sh_sq := 1 / (L_L * C_R)
    let w_mid_sq := (w_se_sq + w_sh_sq) / 2
    (0 : F) < w_mid_sq ∧ m68_crlhDispersionProductSq L_R C_L C_R L_L w_mid_sq < 0 := by
  let A := L_R * C_L
  let B := L_L * C_R
  have hA_pos : (0 : F) < A := OrderedField.mul_pos hLR hCL
  have hB_pos : (0 : F) < B := OrderedField.mul_pos hLL hCR
  have hA_ne : A ≠ 0 := ne_of_gt hA_pos
  have hB_ne : B ≠ 0 := ne_of_gt hB_pos
  let w_se_sq := 1 / A
  let w_sh_sq := 1 / B
  let w_mid_sq := (w_se_sq + w_sh_sq) / 2
  have hw_se_pos : (0 : F) < w_se_sq := div_pos OrderedField.zero_lt_one hA_pos
  have hw_sh_pos : (0 : F) < w_sh_sq := div_pos OrderedField.zero_lt_one hB_pos
  have hw_mid_pos : (0 : F) < w_mid_sq :=
    div_pos (add_pos hw_se_pos hw_sh_pos) two_pos
  have h_fA : (w_mid_sq * A - 1) * 2 = (A - B) / B := by
    calc (w_mid_sq * A - 1) * 2
      _ = (w_mid_sq * A) * 2 - 1 * 2 := sub_mul (w_mid_sq * A) 1 2
      _ = (w_mid_sq * 2) * A - 2 := by
          rw [mul_assoc w_mid_sq A 2, mul_comm A 2, ← mul_assoc w_mid_sq 2 A, one_mul]
      _ = (1 / A + 1 / B) * A - 2 := by rw [div_mul_cancel (w_se_sq + w_sh_sq) two_ne_zero]
      _ = ((1 / A) * A + (1 / B) * A) - (1 + 1) := by
          rw [add_mul (1 / A) (1 / B) A]
          rfl
      _ = (1 + A / B) - (1 + 1) := by
          rw [div_mul_cancel 1 hA_ne, div_eq_mul_inv 1 B, one_mul, mul_comm (inv B) A,
              ← div_eq_mul_inv A B]
      _ = (1 - 1) + (A / B - 1) := (sub_add_sub_comm 1 1 (A / B) 1).symm
      _ = A / B - 1 := by rw [sub_self, zero_add]
      _ = A / B - B / B := by
          have hBB : B / B = 1 := by
            rw [div_eq_mul_inv, mul_inv_cancel hB_ne]
          rw [hBB]
      _ = (A - B) / B := m68_sub_div_same A B B
  have h_fB : (w_mid_sq * B - 1) * 2 = (B - A) / A := by
    calc (w_mid_sq * B - 1) * 2
      _ = (w_mid_sq * B) * 2 - 1 * 2 := sub_mul (w_mid_sq * B) 1 2
      _ = (w_mid_sq * 2) * B - 2 := by
          rw [mul_assoc w_mid_sq B 2, mul_comm B 2, ← mul_assoc w_mid_sq 2 B, one_mul]
      _ = (1 / A + 1 / B) * B - 2 := by rw [div_mul_cancel (w_se_sq + w_sh_sq) two_ne_zero]
      _ = ((1 / A) * B + (1 / B) * B) - (1 + 1) := by
          rw [add_mul (1 / A) (1 / B) B]
          rfl
      _ = (B / A + 1) - (1 + 1) := by
          rw [div_mul_cancel 1 hB_ne, div_eq_mul_inv 1 A, one_mul, mul_comm (inv A) B,
              ← div_eq_mul_inv B A]
      _ = (1 + B / A) - (1 + 1) := by rw [add_comm (B / A) 1]
      _ = (1 - 1) + (B / A - 1) := (sub_add_sub_comm 1 1 (B / A) 1).symm
      _ = B / A - 1 := by rw [sub_self, zero_add]
      _ = B / A - A / A := by
          have hAA : A / A = 1 := by
            rw [div_eq_mul_inv, mul_inv_cancel hA_ne]
          rw [hAA]
      _ = (B - A) / A := m68_sub_div_same B A A
  have h_two_two : (2 : F) * 2 = 4 := by
    show (1 + 1) * (1 + 1) = (1 + 1) + (1 + 1)
    rw [mul_add, mul_one]
  have h_prod4 :
      ((w_mid_sq * A - 1) * (w_mid_sq * B - 1)) * 4 = -(sq (A - B) / (B * A)) := by
    calc ((w_mid_sq * A - 1) * (w_mid_sq * B - 1)) * 4
      _ = ((w_mid_sq * A - 1) * (w_mid_sq * B - 1)) * (2 * 2) := by rw [h_two_two]
      _ = ((w_mid_sq * A - 1) * 2) * ((w_mid_sq * B - 1) * 2) :=
          mul_mul_mul_comm (w_mid_sq * A - 1) (w_mid_sq * B - 1) 2 2
      _ = ((A - B) / B) * ((B - A) / A) := by rw [h_fA, h_fB]
      _ = ((A - B) * (B - A)) / (B * A) := m68_div_mul_div (A - B) (B - A) hB_ne hA_ne
      _ = ((A - B) * (-(A - B))) / (B * A) := by rw [neg_sub A B]
      _ = (-(sq (A - B))) / (B * A) := by
          unfold sq
          rw [mul_neg]
      _ = -(sq (A - B) / (B * A)) := m68_neg_div _ _
  have hAB_sub_ne : A - B ≠ 0 := fun h0 => h_unbal (sub_eq_zero_iff.mp h0)
  have h_sq_div_pos : (0 : F) < sq (A - B) / (B * A) :=
    div_pos (sq_pos_of_ne_zero hAB_sub_ne) (OrderedField.mul_pos hB_pos hA_pos)
  have h_prod4_neg : ((w_mid_sq * A - 1) * (w_mid_sq * B - 1)) * 4 < 0 := by
    rw [h_prod4]
    apply m68_neg_of_neg_pos
    rw [neg_neg]
    exact h_sq_div_pos
  have h_num_neg : (w_mid_sq * A - 1) * (w_mid_sq * B - 1) < 0 := by
    have hm := mul_lt_mul_of_pos_right h_prod4_neg (inv_pos four_pos)
    rw [zero_mul, mul_assoc, mul_inv_cancel four_ne_zero, mul_one] at hm
    exact hm
  have h_den_pos : (0 : F) < w_mid_sq * (C_L * L_L) :=
    OrderedField.mul_pos hw_mid_pos (OrderedField.mul_pos hCL hLL)
  exact ⟨hw_mid_pos, m68_div_neg_of_neg_of_pos h_num_neg h_den_pos⟩

/-! ### Flagship Theorem 1: Unbalanced Stopband Opening vs. Balanced Dirac-Cone Gapless Closure -/

/-- **Flagship Theorem 1 (`invented_crlh_metamaterial_dirac_gapless_band_closure_iff`)**:
    For a `CRLH` metamaterial with series `(L_R, C_L)` and shunt `(C_R, L_L)` (`L_R, C_L, C_R, L_L > 0`),
    series resonance `w_se_sq = 1 / (L_R * C_L)` and shunt resonance `w_sh_sq = 1 / (L_L * C_R)`:
    1. Whenever `L_R * C_L ≠ L_L * C_R`, `w_se_sq ≠ w_sh_sq`, an evanescent stopband (`X_ser * B_sh < 0`)
       opens strictly at every frequency `w ≠ 0` between `w_se_sq` and `w_sh_sq` (and explicitly at
       `w_mid_sq = (w_se_sq + w_sh_sq) / 2 > 0`);
    2. The stopband gap `w_se_sq - w_sh_sq` closes identically to zero AND evanescent stopband attenuation
       (`disp < 0`) is eliminated across ALL `w_sq > 0` **iff** the balanced matching condition
       `L_R * C_L = L_L * C_R` holds! -/
theorem invented_crlh_metamaterial_dirac_gapless_band_closure_iff
    {L_R C_L C_R L_L : F}
    (hLR : (0 : F) < L_R) (hCL : (0 : F) < C_L) (hCR : (0 : F) < C_R) (hLL : (0 : F) < L_L) :
    let w_se_sq := 1 / (L_R * C_L)
    let w_sh_sq := 1 / (L_L * C_R)
    ((L_R * C_L ≠ L_L * C_R →
        w_se_sq ≠ w_sh_sq ∧
        m68_crlhDispersionProductSq L_R C_L C_R L_L ((w_se_sq + w_sh_sq) / 2) < 0 ∧
        (∀ w : F, w ≠ 0 →
          ((w_se_sq < sq w ∧ sq w < w_sh_sq) ∨ (w_sh_sq < sq w ∧ sq w < w_se_sq)) →
          m68_crlhSeriesReactance L_R C_L w * m68_crlhShuntSusceptance C_R L_L w < 0))) ∧
    ((w_se_sq - w_sh_sq = 0 ∧
      ∀ w_sq : F, (0 : F) < w_sq → (0 : F) ≤ m68_crlhDispersionProductSq L_R C_L C_R L_L w_sq) ↔
      L_R * C_L = L_L * C_R) := by
  have hA_pos : (0 : F) < L_R * C_L := OrderedField.mul_pos hLR hCL
  have hB_pos : (0 : F) < L_L * C_R := OrderedField.mul_pos hLL hCR
  have hA_ne : L_R * C_L ≠ 0 := ne_of_gt hA_pos
  have hB_ne : L_L * C_R ≠ 0 := ne_of_gt hB_pos
  refine ⟨?_, ?_⟩
  · intro h_unbal
    have h_res_ne : 1 / (L_R * C_L) ≠ 1 / (L_L * C_R) := by
      intro heq
      have hcross := (m68_div_eq_div_iff hA_ne hB_ne).mp heq
      rw [one_mul, one_mul] at hcross
      exact h_unbal hcross.symm
    have h_mid := m68_unbalanced_midpoint_dispSq_neg hLR hCL hCR hLL h_unbal
    refine ⟨h_res_ne, h_mid.2, ?_⟩
    intro w hw h_between
    rw [m68_crlhReactanceSusceptance_eq_dispSq hw (ne_of_gt hCL) (ne_of_gt hLL)]
    unfold m68_crlhDispersionProductSq
    have h_den_pos : (0 : F) < sq w * (C_L * L_L) :=
      OrderedField.mul_pos (sq_pos_of_ne_zero hw) (OrderedField.mul_pos hCL hLL)
    cases h_between with
    | inl h1 =>
      have h_left_pos : (0 : F) < sq w * (L_R * C_L) - 1 := by
        have hm := mul_lt_mul_of_pos_right h1.1 hA_pos
        rw [div_mul_cancel 1 hA_ne] at hm
        exact sub_pos_of_lt hm
      have h_right_neg : sq w * (L_L * C_R) - 1 < 0 := by
        have hm := mul_lt_mul_of_pos_right h1.2 hB_pos
        rw [div_mul_cancel 1 hB_ne] at hm
        have hsub := sub_pos_of_lt hm
        apply m68_neg_of_neg_pos
        rw [neg_sub]
        exact hsub
      exact m68_div_neg_of_neg_of_pos
        (m68_mul_neg_of_pos_of_neg h_left_pos h_right_neg) h_den_pos
    | inr h2 =>
      have h_left_neg : sq w * (L_R * C_L) - 1 < 0 := by
        have hm := mul_lt_mul_of_pos_right h2.2 hA_pos
        rw [div_mul_cancel 1 hA_ne] at hm
        have hsub := sub_pos_of_lt hm
        apply m68_neg_of_neg_pos
        rw [neg_sub]
        exact hsub
      have h_right_pos : (0 : F) < sq w * (L_L * C_R) - 1 := by
        have hm := mul_lt_mul_of_pos_right h2.1 hB_pos
        rw [div_mul_cancel 1 hB_ne] at hm
        exact sub_pos_of_lt hm
      exact m68_div_neg_of_neg_of_pos
        (m68_mul_neg_of_neg_of_pos h_left_neg h_right_pos) h_den_pos
  · constructor
    · intro h_closed
      have h_res_eq : 1 / (L_R * C_L) = 1 / (L_L * C_R) := sub_eq_zero_iff.mp h_closed.1
      have hcross := (m68_div_eq_div_iff hA_ne hB_ne).mp h_res_eq
      rw [one_mul, one_mul] at hcross
      exact hcross.symm
    · intro h_bal
      refine ⟨?_, ?_⟩
      · rw [h_bal, sub_self]
      · intro w_sq hw_sq
        exact m68_balanced_dispSq_eq_nonneg_square hCL hLL hw_sq h_bal

/-! ### Flagship Theorem 2: Frequency-Independent Balanced Bloch Impedance & Dirac-Cone Group Velocity -/

/-- **Flagship Theorem 2 (`invented_balanced_crlh_frequency_independent_bloch_impedance_and_dirac_slope`)**:
    Under the balanced matching condition `L_R * C_L = L_L * C_R` (`L_R, C_L, C_R, L_L > 0`) with
    characteristic impedance `Z_0 > 0` satisfying `sq Z_0 = L_R / C_R`:
    1. Right-handed and left-handed characteristic impedances coincide (`sq Z_0 = L_L / C_L`);
    2. For EVERY non-transition frequency `w ≠ 0` (`B_sh(w) ≠ 0`), the squared Bloch impedance ratio
       `X_ser(w) / B_sh(w) = sq Z_0` is strictly independent of frequency across both LH and RH bands;
    3. The signed balanced wavenumber `β(w) = X_ser(w) / Z_0` satisfies `sq (β(w)) = X_ser(w) * B_sh(w)`,
       and its secant group velocity across ANY `0 < w1, w2` (`w1 ≠ w2`) is strictly positive:
       `(w2 - w1) / (β(w2) - β(w1)) = Z_0 / (L_R + 1 / (w1 * w2 * C_L)) > 0` — non-vanishing even right
       across the gapless Dirac transition! -/
theorem invented_balanced_crlh_frequency_independent_bloch_impedance_and_dirac_slope
    {L_R C_L C_R L_L Z_0 : F}
    (hLR : (0 : F) < L_R) (hCL : (0 : F) < C_L) (hCR : (0 : F) < C_R) (hLL : (0 : F) < L_L)
    (hZ0 : (0 : F) < Z_0)
    (h_bal : L_R * C_L = L_L * C_R)
    (hZ0_sq : sq Z_0 = L_R / C_R) :
    sq Z_0 = L_L / C_L ∧
    (∀ w : F, w ≠ 0 → m68_crlhShuntSusceptance C_R L_L w ≠ 0 →
      m68_crlhSeriesReactance L_R C_L w / m68_crlhShuntSusceptance C_R L_L w = sq Z_0) ∧
    (∀ w : F, w ≠ 0 →
      sq (m68_crlhBalancedWavenumber L_R C_L Z_0 w) =
        m68_crlhSeriesReactance L_R C_L w * m68_crlhShuntSusceptance C_R L_L w) ∧
    (∀ w1 w2 : F, (0 : F) < w1 → (0 : F) < w2 → w1 ≠ w2 →
      let k1 := m68_crlhBalancedWavenumber L_R C_L Z_0 w1
      let k2 := m68_crlhBalancedWavenumber L_R C_L Z_0 w2
      k2 - k1 ≠ 0 ∧
      (w2 - w1) / (k2 - k1) = Z_0 / (L_R + 1 / (w1 * w2 * C_L)) ∧
      (0 : F) < (w2 - w1) / (k2 - k1)) := by
  have hCL_ne : C_L ≠ 0 := ne_of_gt hCL
  have hCR_ne : C_R ≠ 0 := ne_of_gt hCR
  have hLL_ne : L_L ≠ 0 := ne_of_gt hLL
  have hZ0_ne : Z_0 ≠ 0 := ne_of_gt hZ0
  have h_dual_Z0 : sq Z_0 = L_L / C_L := by
    rw [hZ0_sq]
    exact (m68_div_eq_div_iff hCR_ne hCL_ne).mpr h_bal
  have h_XB_prop : ∀ w : F, w ≠ 0 →
      m68_crlhShuntSusceptance C_R L_L w * L_R = m68_crlhSeriesReactance L_R C_L w * C_R := by
    intro w hw
    rw [m68_crlhSeriesReactance_factor hw hCL_ne, m68_crlhShuntSusceptance_factor hw hLL_ne,
        ← h_bal, m68_div_mul_num, m68_div_mul_num]
    apply (m68_div_eq_div_iff (mul_ne_zero hw hLL_ne) (mul_ne_zero hw hCL_ne)).mpr
    let num := sq w * (L_R * C_L) - 1
    show (num * L_R) * (w * C_L) = (num * C_R) * (w * L_L)
    calc (num * L_R) * (w * C_L)
      _ = num * (w * (L_R * C_L)) := by
          rw [mul_assoc num L_R (w * C_L), ← mul_assoc L_R w C_L, mul_comm L_R w,
              mul_assoc w L_R C_L]
      _ = num * (w * (L_L * C_R)) := by rw [h_bal]
      _ = num * (C_R * (w * L_L)) := by
          rw [← mul_assoc w L_L C_R, mul_comm (w * L_L) C_R]
      _ = (num * C_R) * (w * L_L) := (mul_assoc num C_R (w * L_L)).symm
  refine ⟨h_dual_Z0, ?_, ?_, ?_⟩
  · intro w hw hB_ne
    rw [hZ0_sq]
    apply (m68_div_eq_div_iff hB_ne hCR_ne).mpr
    rw [← h_XB_prop w hw, mul_comm]
  · intro w hw
    unfold m68_crlhBalancedWavenumber
    have hZ0_sq_ne : sq Z_0 ≠ 0 := ne_of_gt (sq_pos_of_ne_zero hZ0_ne)
    rw [m68_sq_div _ hZ0_ne]
    apply Eq.symm
    apply (eq_div_iff_mul_eq hZ0_sq_ne).mpr
    rw [hZ0_sq]
    apply m68_eq_of_mul_left_cancel hCR_ne
    calc C_R * ((L_R / C_R) * (m68_crlhSeriesReactance L_R C_L w * m68_crlhShuntSusceptance C_R L_L w))
      _ = (C_R * (L_R / C_R)) * (m68_crlhSeriesReactance L_R C_L w * m68_crlhShuntSusceptance C_R L_L w) :=
          (mul_assoc _ _ _).symm
      _ = L_R * (m68_crlhSeriesReactance L_R C_L w * m68_crlhShuntSusceptance C_R L_L w) := by
          rw [mul_div_cancel_left L_R hCR_ne]
      _ = m68_crlhSeriesReactance L_R C_L w * (m68_crlhShuntSusceptance C_R L_L w * L_R) := by
          rw [← mul_assoc, mul_comm L_R (m68_crlhSeriesReactance L_R C_L w), mul_assoc,
              mul_comm L_R (m68_crlhShuntSusceptance C_R L_L w)]
      _ = m68_crlhSeriesReactance L_R C_L w * (m68_crlhSeriesReactance L_R C_L w * C_R) := by
          rw [h_XB_prop w hw]
      _ = C_R * sq (m68_crlhSeriesReactance L_R C_L w) := by
          unfold sq
          rw [← mul_assoc, mul_comm _ C_R]
  · intro w1 w2 hw1 hw2 hw_ne
    have hw1_ne : w1 ≠ 0 := ne_of_gt hw1
    have hw2_ne : w2 ≠ 0 := ne_of_gt hw2
    have h_diff_ne : w2 - w1 ≠ 0 := fun h0 => hw_ne (sub_eq_zero_iff.mp h0).symm
    have hw12_pos : (0 : F) < w1 * w2 * C_L :=
      OrderedField.mul_pos (OrderedField.mul_pos hw1 hw2) hCL
    have hw12_ne : w1 * w2 * C_L ≠ 0 := ne_of_gt hw12_pos
    let S := L_R + 1 / (w1 * w2 * C_L)
    have hS_pos : (0 : F) < S := add_pos hLR (div_pos OrderedField.zero_lt_one hw12_pos)
    have hS_ne : S ≠ 0 := ne_of_gt hS_pos
    have h_inv_diff :
        1 / (w1 * C_L) - 1 / (w2 * C_L) = (w2 - w1) / (w1 * w2 * C_L) := by
      apply eq_of_mul_right_cancel hw12_ne
      calc (1 / (w1 * C_L) - 1 / (w2 * C_L)) * (w1 * w2 * C_L)
        _ = (1 / (w1 * C_L)) * ((w1 * C_L) * w2) - (1 / (w2 * C_L)) * ((w2 * C_L) * w1) := by
            have p1 : w1 * w2 * C_L = (w1 * C_L) * w2 := by
              rw [mul_assoc w1 w2 C_L, mul_comm w2 C_L, ← mul_assoc w1 C_L w2]
            have p2 : w1 * w2 * C_L = (w2 * C_L) * w1 := by
              rw [mul_comm w1 w2, mul_assoc w2 w1 C_L, mul_comm w1 C_L, ← mul_assoc w2 C_L w1]
            rw [sub_mul]
            have q1 : (1 / (w1 * C_L)) * (w1 * w2 * C_L) = (1 / (w1 * C_L)) * ((w1 * C_L) * w2) :=
              congrArg (fun z => (1 / (w1 * C_L)) * z) p1
            have q2 : (1 / (w2 * C_L)) * (w1 * w2 * C_L) = (1 / (w2 * C_L)) * ((w2 * C_L) * w1) :=
              congrArg (fun z => (1 / (w2 * C_L)) * z) p2
            rw [q1, q2]
        _ = w2 - w1 := by
            rw [← mul_assoc (1 / (w1 * C_L)) (w1 * C_L) w2,
                div_mul_cancel 1 (mul_ne_zero hw1_ne hCL_ne), one_mul,
                ← mul_assoc (1 / (w2 * C_L)) (w2 * C_L) w1,
                div_mul_cancel 1 (mul_ne_zero hw2_ne hCL_ne), one_mul]
        _ = ((w2 - w1) / (w1 * w2 * C_L)) * (w1 * w2 * C_L) :=
            (div_mul_cancel (w2 - w1) hw12_ne).symm
    have hX_diff :
        m68_crlhSeriesReactance L_R C_L w2 - m68_crlhSeriesReactance L_R C_L w1 =
          (w2 - w1) * S := by
      unfold m68_crlhSeriesReactance
      calc (w2 * L_R - 1 / (w2 * C_L)) - (w1 * L_R - 1 / (w1 * C_L))
        _ = (w2 * L_R - w1 * L_R) + (1 / (w1 * C_L) - 1 / (w2 * C_L)) := by
            rw [sub_eq_add_neg (w2 * L_R - 1 / (w2 * C_L)) (w1 * L_R - 1 / (w1 * C_L)),
                neg_sub (w1 * L_R) (1 / (w1 * C_L)),
                sub_add_sub_comm (w2 * L_R) (1 / (w2 * C_L)) (1 / (w1 * C_L)) (w1 * L_R),
                add_comm (1 / (w2 * C_L)) (w1 * L_R),
                ← sub_add_sub_comm (w2 * L_R) (w1 * L_R) (1 / (w1 * C_L)) (1 / (w2 * C_L))]
        _ = (w2 - w1) * L_R + (w2 - w1) * (1 / (w1 * w2 * C_L)) := by
            rw [← sub_mul w2 w1 L_R, h_inv_diff, div_eq_mul_inv (w2 - w1) (w1 * w2 * C_L),
                div_eq_mul_inv 1 (w1 * w2 * C_L), one_mul]
        _ = (w2 - w1) * S := (mul_add (w2 - w1) L_R (1 / (w1 * w2 * C_L))).symm
    have hk_diff :
        m68_crlhBalancedWavenumber L_R C_L Z_0 w2 -
          m68_crlhBalancedWavenumber L_R C_L Z_0 w1 = ((w2 - w1) * S) / Z_0 := by
      unfold m68_crlhBalancedWavenumber
      rw [m68_sub_div_same, hX_diff]
    have hk_ne :
        m68_crlhBalancedWavenumber L_R C_L Z_0 w2 -
          m68_crlhBalancedWavenumber L_R C_L Z_0 w1 ≠ 0 := by
      rw [hk_diff]
      exact m68_div_ne_zero (mul_ne_zero h_diff_ne hS_ne) hZ0_ne
    have h_vg_eq :
        (w2 - w1) /
          (m68_crlhBalancedWavenumber L_R C_L Z_0 w2 -
            m68_crlhBalancedWavenumber L_R C_L Z_0 w1) = Z_0 / S := by
      apply Eq.symm
      apply (eq_div_iff_mul_eq hk_ne).mpr
      rw [hk_diff]
      calc (((w2 - w1) * S) / Z_0) * (Z_0 / S)
        _ = (((w2 - w1) * S) * Z_0) / (Z_0 * S) :=
            m68_div_mul_div ((w2 - w1) * S) Z_0 hZ0_ne hS_ne
        _ = ((w2 - w1) * (Z_0 * S)) / (Z_0 * S) := by
            rw [mul_assoc (w2 - w1) S Z_0, mul_comm S Z_0]
        _ = w2 - w1 := mul_div_cancel_right (w2 - w1) (mul_ne_zero hZ0_ne hS_ne)
    refine ⟨hk_ne, h_vg_eq, ?_⟩
    rw [h_vg_eq]
    exact div_pos hZ0 hS_pos

/-! ### Flagship Theorem 3: Backward-Wave Negative Refractive Index (`v_ph * v_g < 0`) -/

/-- **Flagship Theorem 3 (`invented_left_handed_backward_wave_antiparallel_phase_and_group_velocity`)**:
    1. **Pure Left-Handed `C_L - L_L` Ladder**: For `L_L, C_L > 0` and any two distinct positive
       frequencies `0 < w1, w2` (`w1 ≠ w2`) satisfying the Left-Handed hyperbolic dispersion
       `sq w1 * sq k1 = 1 / (L_L * C_L)` and `sq w2 * sq k2 = 1 / (L_L * C_L)` on the negative-index
       branch (`w1 * k1 < 0` and `w2 * k2 < 0`), phase velocity is strictly negative (`w1 / k1 < 0`),
       secant group velocity equals `-(w2 / k1) > 0`, and phase & group velocities have **strictly
       opposite signs**: `(w1 / k1) * ((w2 - w1) / (k2 - k1)) < 0`!
    2. **Composite `CRLH` Left-Handed Band (`0 < sq w1 < 1 / (L_R * C_L)`)**: Under balanced matching
       `L_R * C_L = L_L * C_R` (`Z_0 > 0`, `sq Z_0 = L_R / C_R`), `k_bal(w1) < 0`, phase velocity
       `w1 / k_bal(w1) < 0`, secant group velocity `(w2 - w1) / (k_bal(w2) - k_bal(w1)) > 0`, and
       `(w1 / k_bal(w1)) * ((w2 - w1) / (k_bal(w2) - k_bal(w1))) < 0`! -/
theorem invented_left_handed_backward_wave_antiparallel_phase_and_group_velocity
    {L_L C_L : F} (hLL : (0 : F) < L_L) (hCL : (0 : F) < C_L) :
    (∀ w1 w2 k1 k2 : F,
      (0 : F) < w1 → (0 : F) < w2 → w1 ≠ w2 →
      sq w1 * sq k1 = 1 / (L_L * C_L) →
      sq w2 * sq k2 = 1 / (L_L * C_L) →
      w1 * k1 < 0 → w2 * k2 < 0 →
      k1 ≠ 0 ∧ k2 - k1 ≠ 0 ∧
      w1 / k1 < 0 ∧
      (w2 - w1) / (k2 - k1) = -(w2 / k1) ∧
      (0 : F) < (w2 - w1) / (k2 - k1) ∧
      (w1 / k1) * ((w2 - w1) / (k2 - k1)) < 0) ∧
    (∀ L_R C_R Z_0 w1 w2 : F,
      (0 : F) < L_R → (0 : F) < C_R → (0 : F) < Z_0 →
      L_R * C_L = L_L * C_R → sq Z_0 = L_R / C_R →
      (0 : F) < w1 → (0 : F) < w2 → w1 ≠ w2 →
      sq w1 < 1 / (L_R * C_L) →
      let kb1 := m68_crlhBalancedWavenumber L_R C_L Z_0 w1
      let kb2 := m68_crlhBalancedWavenumber L_R C_L Z_0 w2
      kb1 < 0 ∧ w1 / kb1 < 0 ∧
      (0 : F) < (w2 - w1) / (kb2 - kb1) ∧
      (w1 / kb1) * ((w2 - w1) / (kb2 - kb1)) < 0) := by
  refine ⟨?_, ?_⟩
  · intro w1 w2 k1 k2 hw1 hw2 hw_ne hdisp1 hdisp2 hbr1 hbr2
    have h_sq_eq : sq (w1 * k1) = sq (w2 * k2) := by
      rw [m68_sq_mul w1 k1, m68_sq_mul w2 k2, hdisp1, hdisp2]
    have h_diff_prod : ((w1 * k1) - (w2 * k2)) * ((w1 * k1) + (w2 * k2)) = 0 := by
      have h_expand :
          ((w1 * k1) - (w2 * k2)) * ((w1 * k1) + (w2 * k2)) =
            sq (w1 * k1) - sq (w2 * k2) := by
        unfold sq
        calc ((w1 * k1) - (w2 * k2)) * ((w1 * k1) + (w2 * k2))
          _ = ((w1 * k1) - (w2 * k2)) * (w1 * k1) +
              ((w1 * k1) - (w2 * k2)) * (w2 * k2) := mul_add _ _ _
          _ = ((w1 * k1) * (w1 * k1) - (w2 * k2) * (w1 * k1)) +
              ((w1 * k1) * (w2 * k2) - (w2 * k2) * (w2 * k2)) := by rw [sub_mul, sub_mul]
          _ = ((w1 * k1) * (w1 * k1) - (w1 * k1) * (w2 * k2)) +
              ((w1 * k1) * (w2 * k2) - (w2 * k2) * (w2 * k2)) := by
              rw [mul_comm (w2 * k2) (w1 * k1)]
          _ = (w1 * k1) * (w1 * k1) - (w2 * k2) * (w2 * k2) :=
              sub_add_sub_cancel _ _ _
      rw [h_expand, h_sq_eq, sub_self]
    have h_sum_neg : (w1 * k1) + (w2 * k2) < 0 := by
      apply m68_neg_of_neg_pos
      rw [neg_add]
      exact add_pos (neg_pos_of_neg hbr1) (neg_pos_of_neg hbr2)
    have h_sum_ne : (w1 * k1) + (w2 * k2) ≠ 0 := m68_ne_of_lt h_sum_neg
    have h_wk_eq : w1 * k1 = w2 * k2 := by
      cases m68_mul_eq_zero_iff.mp h_diff_prod with
      | inl h0 => exact sub_eq_zero_iff.mp h0
      | inr hsum0 => exact False.elim (h_sum_ne hsum0)
    have hk1_neg : k1 < 0 := by
      have hm := mul_lt_mul_of_pos_left hbr1 (inv_pos hw1)
      rw [mul_zero, ← mul_assoc, inv_mul_cancel (ne_of_gt hw1), one_mul] at hm
      exact hm
    have hk1_ne : k1 ≠ 0 := m68_ne_of_lt hk1_neg
    have h_rel : w2 * (k2 - k1) = (-(w2 - w1)) * k1 := by
      calc w2 * (k2 - k1)
        _ = w2 * k2 - w2 * k1 := mul_sub w2 k2 k1
        _ = w1 * k1 - w2 * k1 := by rw [← h_wk_eq]
        _ = (w1 - w2) * k1 := (sub_mul w1 w2 k1).symm
        _ = (-(w2 - w1)) * k1 := by rw [neg_sub w2 w1]
    have hk_diff_ne : k2 - k1 ≠ 0 := by
      intro hk0
      have h_rhs0 : (-(w2 - w1)) * k1 = 0 := by
        rw [← h_rel, hk0, mul_zero]
      cases m68_mul_eq_zero_iff.mp h_rhs0 with
      | inl hnw =>
        have hw0 : w2 - w1 = 0 := eq_zero_of_neg_eq_zero hnw
        exact hw_ne (sub_eq_zero_iff.mp hw0).symm
      | inr hk10 => exact hk1_ne hk10
    have h_vph_neg : w1 / k1 < 0 := m68_div_neg_of_pos_of_neg hw1 hk1_neg
    have h_vg_eq : (w2 - w1) / (k2 - k1) = -(w2 / k1) := by
      apply Eq.symm
      apply (eq_div_iff_mul_eq hk_diff_ne).mpr
      apply m68_eq_of_mul_left_cancel hk1_ne
      calc k1 * ((k2 - k1) * (-(w2 / k1)))
        _ = (k2 - k1) * (k1 * (-(w2 / k1))) := by
            rw [← mul_assoc, mul_comm k1 (k2 - k1), mul_assoc]
        _ = (k2 - k1) * (-w2) := by
            rw [mul_neg, mul_div_cancel_left w2 hk1_ne]
        _ = -(w2 * (k2 - k1)) := by
            rw [mul_neg, mul_comm (k2 - k1) w2]
        _ = -((-(w2 - w1)) * k1) := by rw [h_rel]
        _ = k1 * (w2 - w1) := by
            rw [neg_mul, neg_neg, mul_comm]
    have h_vg_pos : (0 : F) < (w2 - w1) / (k2 - k1) := by
      rw [h_vg_eq]
      exact neg_pos_of_neg (m68_div_neg_of_pos_of_neg hw2 hk1_neg)
    exact ⟨hk1_ne, hk_diff_ne, h_vph_neg, h_vg_eq, h_vg_pos,
           m68_mul_neg_of_neg_of_pos h_vph_neg h_vg_pos⟩
  · intro L_R C_R Z_0 w1 w2 hLR hCR hZ0 h_bal hZ0_sq hw1 hw2 hw_ne h_lh_band
    have h_dirac :=
      invented_balanced_crlh_frequency_independent_bloch_impedance_and_dirac_slope
        hLR hCL hCR hLL hZ0 h_bal hZ0_sq
    have h_vg_pos : (0 : F) <
        (w2 - w1) /
          (m68_crlhBalancedWavenumber L_R C_L Z_0 w2 -
            m68_crlhBalancedWavenumber L_R C_L Z_0 w1) :=
      (h_dirac.2.2.2 w1 w2 hw1 hw2 hw_ne).2.2
    have hA_pos : (0 : F) < L_R * C_L := OrderedField.mul_pos hLR hCL
    have h_num_neg : sq w1 * (L_R * C_L) - 1 < 0 := by
      have hm := mul_lt_mul_of_pos_right h_lh_band hA_pos
      rw [div_mul_cancel 1 (ne_of_gt hA_pos)] at hm
      apply m68_neg_of_neg_pos
      rw [neg_sub]
      exact sub_pos_of_lt hm
    have hX1_neg : m68_crlhSeriesReactance L_R C_L w1 < 0 := by
      rw [m68_crlhSeriesReactance_factor (ne_of_gt hw1) (ne_of_gt hCL)]
      exact m68_div_neg_of_neg_of_pos h_num_neg (OrderedField.mul_pos hw1 hCL)
    have hkb1_neg : m68_crlhBalancedWavenumber L_R C_L Z_0 w1 < 0 := by
      unfold m68_crlhBalancedWavenumber
      exact m68_div_neg_of_neg_of_pos hX1_neg hZ0
    have hvph_neg : w1 / m68_crlhBalancedWavenumber L_R C_L Z_0 w1 < 0 :=
      m68_div_neg_of_pos_of_neg hw1 hkb1_neg
    exact ⟨hkb1_neg, hvph_neg, h_vg_pos, m68_mul_neg_of_neg_of_pos hvph_neg h_vg_pos⟩

/-! ### Flagship Theorem 4: Backward Phase Velocity + Forward Matched Poynting Power Delivery -/

/-- **Flagship Theorem 4 (`invented_crlh_left_handed_negative_index_forward_poynting_power_delivery`)**:
    In the Left-Handed negative-index passband (`0 < w`, `sq w < 1 / (L_R * C_L)`) of a balanced `CRLH`
    metamaterial (`L_R * C_L = L_L * C_R`, `Z_0 > 0`, `sq Z_0 = L_R / C_R`), a matched traveling wave
    (`R_load = Z_0`, `V_amp ≠ 0`, `I_amp = V_amp / R_load`) simultaneously exhibits:
    1. **Backward negative phase velocity** (`β(w) < 0` and `w / β(w) < 0`, phase crests recede toward source),
    2. **Zero load reflection** (`Γ = (R_load - Z_0) / (R_load + Z_0) = 0`), and
    3. **Strictly positive forward Poynting power** (`P_poynting = (V_amp * I_amp) / 2 = sq V_amp / (2 * Z_0) > 0`)
       delivered into the load! -/
theorem invented_crlh_left_handed_negative_index_forward_poynting_power_delivery
    {L_R C_L Z_0 R_load w V_amp : F}
    (hLR : (0 : F) < L_R) (hCL : (0 : F) < C_L) (hZ0 : (0 : F) < Z_0)
    (hw : (0 : F) < w) (h_lh : sq w < 1 / (L_R * C_L))
    (h_match : R_load = Z_0) (hV : V_amp ≠ 0) :
    let beta := m68_crlhBalancedWavenumber L_R C_L Z_0 w
    let Gamma := (R_load - Z_0) / (R_load + Z_0)
    let I_amp := V_amp / R_load
    let P_poynting := (V_amp * I_amp) / 2
    beta < 0 ∧ w / beta < 0 ∧ Gamma = 0 ∧
    P_poynting = sq V_amp / (2 * Z_0) ∧ (0 : F) < P_poynting := by
  have hA_pos : (0 : F) < L_R * C_L := OrderedField.mul_pos hLR hCL
  have h_num_neg : sq w * (L_R * C_L) - 1 < 0 := by
    have hm := mul_lt_mul_of_pos_right h_lh hA_pos
    rw [div_mul_cancel 1 (ne_of_gt hA_pos)] at hm
    apply m68_neg_of_neg_pos
    rw [neg_sub]
    exact sub_pos_of_lt hm
  have hX_neg : m68_crlhSeriesReactance L_R C_L w < 0 := by
    rw [m68_crlhSeriesReactance_factor (ne_of_gt hw) (ne_of_gt hCL)]
    exact m68_div_neg_of_neg_of_pos h_num_neg (OrderedField.mul_pos hw hCL)
  have hbeta_neg : m68_crlhBalancedWavenumber L_R C_L Z_0 w < 0 :=
    m68_div_neg_of_neg_of_pos hX_neg hZ0
  have hvph_neg : w / m68_crlhBalancedWavenumber L_R C_L Z_0 w < 0 :=
    m68_div_neg_of_pos_of_neg hw hbeta_neg
  have hGamma : (R_load - Z_0) / (R_load + Z_0) = 0 := by
    rw [h_match, sub_self, div_eq_mul_inv, zero_mul]
  have hZ0_ne : Z_0 ≠ 0 := ne_of_gt hZ0
  have hP_eq : (V_amp * (V_amp / R_load)) / 2 = sq V_amp / (2 * Z_0) := by
    rw [h_match, mul_comm V_amp (V_amp / Z_0), m68_div_mul_num]
    calc ((V_amp * V_amp) / Z_0) / 2
      _ = sq V_amp / (2 * Z_0) := by
          unfold sq
          rw [div_eq_mul_inv ((V_amp * V_amp) / Z_0) 2,
              div_eq_mul_inv (V_amp * V_amp) Z_0,
              mul_assoc (V_amp * V_amp) (inv Z_0) (inv 2),
              mul_comm (inv Z_0) (inv 2),
              ← m68_inv_mul two_ne_zero hZ0_ne,
              ← div_eq_mul_inv]
  have hP_pos : (0 : F) < (V_amp * (V_amp / R_load)) / 2 := by
    rw [hP_eq]
    exact div_pos (sq_pos_of_ne_zero hV) (OrderedField.mul_pos two_pos hZ0)
  exact ⟨hbeta_neg, hvph_neg, hGamma, hP_eq, hP_pos⟩

/-! ### `m68_` `SL(2, F)` ABCD Transfer Matrices, `CRLH` Cascades, & Pendry Superlens Operators -/

/-- `2 × 2` two-port ABCD transfer matrix over `OrderedField F`. -/
structure m68_ABCDMatrix (F : Type u) where
  A : F
  B : F
  C : F
  D : F

/-- Two-port voltage/current state `(v, i)`. -/
structure m68_PortState (F : Type u) where
  v : F
  i : F

def m68_abcdId : m68_ABCDMatrix F :=
  ⟨1, 0, 0, 1⟩

def m68_abcdMul (M1 M2 : m68_ABCDMatrix F) : m68_ABCDMatrix F :=
  ⟨M1.A * M2.A + M1.B * M2.C,
   M1.A * M2.B + M1.B * M2.D,
   M1.C * M2.A + M1.D * M2.C,
   M1.C * M2.B + M1.D * M2.D⟩

def m68_abcdApply (M : m68_ABCDMatrix F) (s : m68_PortState F) : m68_PortState F :=
  ⟨M.A * s.v + M.B * s.i, M.C * s.v + M.D * s.i⟩

def m68_scaleState (c : F) (s : m68_PortState F) : m68_PortState F :=
  ⟨c * s.v, c * s.i⟩

def m68_abcdDet (M : m68_ABCDMatrix F) : F :=
  M.A * M.D - M.B * M.C

def m68_abcdTrace (M : m68_ABCDMatrix F) : F :=
  M.A + M.D

def m68_abcdPow (M : m68_ABCDMatrix F) : Nat → m68_ABCDMatrix F
  | 0 => m68_abcdId
  | k + 1 => m68_abcdMul M (m68_abcdPow M k)

def m68_powF (x : F) : Nat → F
  | 0 => 1
  | k + 1 => x * m68_powF x k

/-- Right-Handed discrete unit-cell transfer matrix `T_RH(X, B) = [[1 + X * B, X], [B, 1]]`
    (cascade of series impedance `[[1, X], [0, 1]]` and shunt admittance `[[1, 0], [B, 1]]`). -/
def m68_pendryRHCell (X B : F) : m68_ABCDMatrix F :=
  ⟨1 + X * B, X, B, 1⟩

/-- Mirror phase-conjugate Left-Handed discrete unit-cell transfer matrix
    `T_LH(X, B) = [[1, -X], [-B, 1 + X * B]]`
    (cascade of dual shunt `[[1, 0], [-B, 1]]` and dual series `[[1, -X], [0, 1]]`). -/
def m68_pendryLHCell (X B : F) : m68_ABCDMatrix F :=
  ⟨1, -X, -B, 1 + X * B⟩

/-- Lossless `CRLH` L-section unit-cell transfer matrix parameterized by `(X_ser, B_sh)`:
    `[[1 - X_ser * B_sh, X_ser], [-B_sh, 1]]` (`det = 1`, reduces to `I_2` when `X_ser = 0 ∧ B_sh = 0`). -/
def m68_crlhUnitCellABCD (L_R C_L C_R L_L w : F) : m68_ABCDMatrix F :=
  let X := m68_crlhSeriesReactance L_R C_L w
  let B := m68_crlhShuntSusceptance C_R L_L w
  ⟨1 - X * B, X, -B, 1⟩

omit [OrderedField F] in
theorem m68_abcd_ext {M1 M2 : m68_ABCDMatrix F}
    (hA : M1.A = M2.A) (hB : M1.B = M2.B) (hC : M1.C = M2.C) (hD : M1.D = M2.D) :
    M1 = M2 := by
  cases M1
  cases M2
  cases hA
  cases hB
  cases hC
  cases hD
  rfl

omit [OrderedField F] in
theorem m68_portState_ext {s1 s2 : m68_PortState F}
    (hv : s1.v = s2.v) (hi : s1.i = s2.i) : s1 = s2 := by
  cases s1
  cases s2
  cases hv
  cases hi
  rfl

theorem m68_abcdMul_id_left (M : m68_ABCDMatrix F) :
    m68_abcdMul m68_abcdId M = M := by
  apply m68_abcd_ext
  · show 1 * M.A + 0 * M.C = M.A
    rw [one_mul, zero_mul, add_zero]
  · show 1 * M.B + 0 * M.D = M.B
    rw [one_mul, zero_mul, add_zero]
  · show 0 * M.A + 1 * M.C = M.C
    rw [zero_mul, one_mul, zero_add]
  · show 0 * M.B + 1 * M.D = M.D
    rw [zero_mul, one_mul, zero_add]

theorem m68_abcdMul_id_right (M : m68_ABCDMatrix F) :
    m68_abcdMul M m68_abcdId = M := by
  apply m68_abcd_ext
  · show M.A * 1 + M.B * 0 = M.A
    rw [mul_one, mul_zero, add_zero]
  · show M.A * 0 + M.B * 1 = M.B
    rw [mul_zero, mul_one, zero_add]
  · show M.C * 1 + M.D * 0 = M.C
    rw [mul_one, mul_zero, add_zero]
  · show M.C * 0 + M.D * 1 = M.D
    rw [mul_zero, mul_one, zero_add]

theorem m68_abcdMul_assoc (M1 M2 M3 : m68_ABCDMatrix F) :
    m68_abcdMul (m68_abcdMul M1 M2) M3 = m68_abcdMul M1 (m68_abcdMul M2 M3) := by
  apply m68_abcd_ext
  · show (M1.A * M2.A + M1.B * M2.C) * M3.A + (M1.A * M2.B + M1.B * M2.D) * M3.C =
         M1.A * (M2.A * M3.A + M2.B * M3.C) + M1.B * (M2.C * M3.A + M2.D * M3.C)
    rw [add_mul, add_mul, mul_add, mul_add,
        mul_assoc M1.A M2.A M3.A, mul_assoc M1.B M2.C M3.A,
        mul_assoc M1.A M2.B M3.C, mul_assoc M1.B M2.D M3.C,
        add_add_add_comm]
  · show (M1.A * M2.A + M1.B * M2.C) * M3.B + (M1.A * M2.B + M1.B * M2.D) * M3.D =
         M1.A * (M2.A * M3.B + M2.B * M3.D) + M1.B * (M2.C * M3.B + M2.D * M3.D)
    rw [add_mul, add_mul, mul_add, mul_add,
        mul_assoc M1.A M2.A M3.B, mul_assoc M1.B M2.C M3.B,
        mul_assoc M1.A M2.B M3.D, mul_assoc M1.B M2.D M3.D,
        add_add_add_comm]
  · show (M1.C * M2.A + M1.D * M2.C) * M3.A + (M1.C * M2.B + M1.D * M2.D) * M3.C =
         M1.C * (M2.A * M3.A + M2.B * M3.C) + M1.D * (M2.C * M3.A + M2.D * M3.C)
    rw [add_mul, add_mul, mul_add, mul_add,
        mul_assoc M1.C M2.A M3.A, mul_assoc M1.D M2.C M3.A,
        mul_assoc M1.C M2.B M3.C, mul_assoc M1.D M2.D M3.C,
        add_add_add_comm]
  · show (M1.C * M2.A + M1.D * M2.C) * M3.B + (M1.C * M2.B + M1.D * M2.D) * M3.D =
         M1.C * (M2.A * M3.B + M2.B * M3.D) + M1.D * (M2.C * M3.B + M2.D * M3.D)
    rw [add_mul, add_mul, mul_add, mul_add,
        mul_assoc M1.C M2.A M3.B, mul_assoc M1.D M2.C M3.B,
        mul_assoc M1.C M2.B M3.D, mul_assoc M1.D M2.D M3.D,
        add_add_add_comm]

theorem m68_abcdApply_id (s : m68_PortState F) :
    m68_abcdApply m68_abcdId s = s := by
  apply m68_portState_ext
  · show 1 * s.v + 0 * s.i = s.v
    rw [one_mul, zero_mul, add_zero]
  · show 0 * s.v + 1 * s.i = s.i
    rw [zero_mul, one_mul, zero_add]

theorem m68_abcdApply_mul (M1 M2 : m68_ABCDMatrix F) (s : m68_PortState F) :
    m68_abcdApply (m68_abcdMul M1 M2) s = m68_abcdApply M1 (m68_abcdApply M2 s) := by
  apply m68_portState_ext
  · show (M1.A * M2.A + M1.B * M2.C) * s.v + (M1.A * M2.B + M1.B * M2.D) * s.i =
         M1.A * (M2.A * s.v + M2.B * s.i) + M1.B * (M2.C * s.v + M2.D * s.i)
    rw [add_mul, add_mul, mul_add, mul_add,
        mul_assoc M1.A M2.A s.v, mul_assoc M1.B M2.C s.v,
        mul_assoc M1.A M2.B s.i, mul_assoc M1.B M2.D s.i,
        add_add_add_comm]
  · show (M1.C * M2.A + M1.D * M2.C) * s.v + (M1.C * M2.B + M1.D * M2.D) * s.i =
         M1.C * (M2.A * s.v + M2.B * s.i) + M1.D * (M2.C * s.v + M2.D * s.i)
    rw [add_mul, add_mul, mul_add, mul_add,
        mul_assoc M1.C M2.A s.v, mul_assoc M1.D M2.C s.v,
        mul_assoc M1.C M2.B s.i, mul_assoc M1.D M2.D s.i,
        add_add_add_comm]

theorem m68_abcdApply_scale (M : m68_ABCDMatrix F) (c : F) (s : m68_PortState F) :
    m68_abcdApply M (m68_scaleState c s) = m68_scaleState c (m68_abcdApply M s) := by
  apply m68_portState_ext
  · show M.A * (c * s.v) + M.B * (c * s.i) = c * (M.A * s.v + M.B * s.i)
    rw [← mul_assoc M.A c s.v, mul_comm M.A c, mul_assoc c M.A s.v,
        ← mul_assoc M.B c s.i, mul_comm M.B c, mul_assoc c M.B s.i,
        ← mul_add]
  · show M.C * (c * s.v) + M.D * (c * s.i) = c * (M.C * s.v + M.D * s.i)
    rw [← mul_assoc M.C c s.v, mul_comm M.C c, mul_assoc c M.C s.v,
        ← mul_assoc M.D c s.i, mul_comm M.D c, mul_assoc c M.D s.i,
        ← mul_add]

theorem m68_scaleState_mul (a b : F) (s : m68_PortState F) :
    m68_scaleState a (m68_scaleState b s) = m68_scaleState (a * b) s := by
  apply m68_portState_ext
  · exact (mul_assoc a b s.v).symm
  · exact (mul_assoc a b s.i).symm

theorem m68_scaleState_one (s : m68_PortState F) :
    m68_scaleState 1 s = s := by
  apply m68_portState_ext
  · exact one_mul s.v
  · exact one_mul s.i

theorem m68_abcdPow_id : ∀ (N : Nat), m68_abcdPow (m68_abcdId (F := F)) N = m68_abcdId
  | 0 => rfl
  | n + 1 => by
    show m68_abcdMul m68_abcdId (m68_abcdPow m68_abcdId n) = m68_abcdId
    rw [m68_abcdPow_id n, m68_abcdMul_id_left]

theorem m68_abcdPow_succ_right (M : m68_ABCDMatrix F) :
    ∀ (K : Nat), m68_abcdPow M (K + 1) = m68_abcdMul (m68_abcdPow M K) M
  | 0 => by
    show m68_abcdMul M m68_abcdId = m68_abcdMul m68_abcdId M
    rw [m68_abcdMul_id_right, m68_abcdMul_id_left]
  | k + 1 => by
    show m68_abcdMul M (m68_abcdPow M (k + 1)) =
         m68_abcdMul (m68_abcdMul M (m68_abcdPow M k)) M
    rw [m68_abcdPow_succ_right M k, m68_abcdMul_assoc]

theorem m68_abcdPow_add (M : m68_ABCDMatrix F) :
    ∀ (K1 K2 : Nat), m68_abcdPow M (K1 + K2) = m68_abcdMul (m68_abcdPow M K1) (m68_abcdPow M K2)
  | K1, 0 => by
    show m68_abcdPow M K1 = m68_abcdMul (m68_abcdPow M K1) m68_abcdId
    exact (m68_abcdMul_id_right _).symm
  | K1, k2 + 1 => by
    have h_add : K1 + (k2 + 1) = (K1 + k2) + 1 := rfl
    rw [h_add, m68_abcdPow_succ_right M (K1 + k2), m68_abcdPow_add M K1 k2,
        m68_abcdMul_assoc, ← m68_abcdPow_succ_right M k2]

theorem m68_abcdDet_mul (M1 M2 : m68_ABCDMatrix F) :
    m68_abcdDet (m68_abcdMul M1 M2) = m68_abcdDet M1 * m68_abcdDet M2 := by
  unfold m68_abcdDet m68_abcdMul
  show (M1.A * M2.A + M1.B * M2.C) * (M1.C * M2.B + M1.D * M2.D) -
         (M1.A * M2.B + M1.B * M2.D) * (M1.C * M2.A + M1.D * M2.C) =
       (M1.A * M1.D - M1.B * M1.C) * (M2.A * M2.D - M2.B * M2.C)
  let tAA := (M1.A * M2.A) * (M1.C * M2.B)
  let tAD := (M1.A * M2.A) * (M1.D * M2.D)
  let tBC := (M1.B * M2.C) * (M1.C * M2.B)
  let tBD := (M1.B * M2.C) * (M1.D * M2.D)
  have hAA : (M1.A * M2.B) * (M1.C * M2.A) = tAA := by
    show (M1.A * M2.B) * (M1.C * M2.A) = (M1.A * M2.A) * (M1.C * M2.B)
    rw [mul_mul_mul_comm M1.A M2.B M1.C M2.A, mul_comm M2.B M2.A,
        ← mul_mul_mul_comm M1.A M2.A M1.C M2.B]
  have hBD : (M1.B * M2.D) * (M1.D * M2.C) = tBD := by
    show (M1.B * M2.D) * (M1.D * M2.C) = (M1.B * M2.C) * (M1.D * M2.D)
    rw [mul_mul_mul_comm M1.B M2.D M1.D M2.C, mul_comm M2.D M2.C,
        ← mul_mul_mul_comm M1.B M2.C M1.D M2.D]
  let uAD_BC := (M1.A * M2.B) * (M1.D * M2.C)
  let uBC_AD := (M1.B * M2.D) * (M1.C * M2.A)
  have h1 :
      (M1.A * M2.A + M1.B * M2.C) * (M1.C * M2.B + M1.D * M2.D) =
        (tAA + tBD) + (tAD + tBC) := by
    calc (M1.A * M2.A + M1.B * M2.C) * (M1.C * M2.B + M1.D * M2.D)
      _ = (tAA + tAD) + (tBC + tBD) := by rw [add_mul, mul_add, mul_add]
      _ = (tAA + tAD) + (tBD + tBC) := by rw [add_comm tBC tBD]
      _ = (tAA + tBD) + (tAD + tBC) := add_add_add_comm tAA tAD tBD tBC
  have h2 :
      (M1.A * M2.B + M1.B * M2.D) * (M1.C * M2.A + M1.D * M2.C) =
        (tAA + tBD) + (uAD_BC + uBC_AD) := by
    calc (M1.A * M2.B + M1.B * M2.D) * (M1.C * M2.A + M1.D * M2.C)
      _ = (tAA + uAD_BC) + (uBC_AD + tBD) := by rw [add_mul, mul_add, mul_add, hAA, hBD]
      _ = (tAA + uAD_BC) + (tBD + uBC_AD) := by rw [add_comm uBC_AD tBD]
      _ = (tAA + tBD) + (uAD_BC + uBC_AD) := add_add_add_comm tAA uAD_BC tBD uBC_AD
  rw [h1, h2, ← sub_add_sub_comm (tAA + tBD) (tAA + tBD) (tAD + tBC) (uAD_BC + uBC_AD),
      sub_self, zero_add, ← sub_add_sub_comm tAD uAD_BC tBC uBC_AD]
  have p1 : tAD - uAD_BC = (M1.A * M1.D) * (M2.A * M2.D - M2.B * M2.C) := by
    show (M1.A * M2.A) * (M1.D * M2.D) - (M1.A * M2.B) * (M1.D * M2.C) =
         (M1.A * M1.D) * (M2.A * M2.D - M2.B * M2.C)
    rw [mul_mul_mul_comm M1.A M2.A M1.D M2.D,
        mul_mul_mul_comm M1.A M2.B M1.D M2.C,
        ← mul_sub]
  have p2 : tBC - uBC_AD = -((M1.B * M1.C) * (M2.A * M2.D - M2.B * M2.C)) := by
    show (M1.B * M2.C) * (M1.C * M2.B) - (M1.B * M2.D) * (M1.C * M2.A) =
         -((M1.B * M1.C) * (M2.A * M2.D - M2.B * M2.C))
    rw [mul_mul_mul_comm M1.B M2.C M1.C M2.B, mul_comm M2.C M2.B,
        mul_mul_mul_comm M1.B M2.D M1.C M2.A, mul_comm M2.D M2.A,
        ← mul_sub, ← mul_neg, neg_sub]
  rw [p1, p2, ← sub_eq_add_neg, ← sub_mul]

theorem m68_abcdDet_pow_one {M : m68_ABCDMatrix F} (hdet : m68_abcdDet M = 1) :
    ∀ (K : Nat), m68_abcdDet (m68_abcdPow M K) = 1
  | 0 => by
    unfold m68_abcdPow m68_abcdId m68_abcdDet
    show (1 : F) * 1 - 0 * 0 = 1
    rw [mul_one, mul_zero, sub_zero]
  | k + 1 => by
    show m68_abcdDet (m68_abcdMul M (m68_abcdPow M k)) = 1
    rw [m68_abcdDet_mul, hdet, m68_abcdDet_pow_one hdet k, mul_one]

theorem m68_abcdPow_eigenstate {M : m68_ABCDMatrix F} {s : m68_PortState F} {lam : F}
    (heig : m68_abcdApply M s = m68_scaleState lam s) :
    ∀ (K : Nat), m68_abcdApply (m68_abcdPow M K) s = m68_scaleState (m68_powF lam K) s
  | 0 => by
    show m68_abcdApply m68_abcdId s = m68_scaleState 1 s
    rw [m68_abcdApply_id, m68_scaleState_one]
  | k + 1 => by
    show m68_abcdApply (m68_abcdMul M (m68_abcdPow M k)) s =
         m68_scaleState (lam * m68_powF lam k) s
    rw [m68_abcdApply_mul, m68_abcdPow_eigenstate heig k, m68_abcdApply_scale,
        heig, m68_scaleState_mul, mul_comm (m68_powF lam k) lam]

/-! ### Flagship Theorem 5: Zeroth-Order Infinite-Wavelength (`β = 0`) Matched Wave Propagation -/

/-- **Flagship Theorem 5 (`invented_crlh_zeroth_order_infinite_wavelength_matched_transmission`)**:
    At the balanced Dirac transition frequency `w0 ≠ 0` (`sq w0 = 1 / (L_R * C_L)` with
    `L_R * C_L = L_L * C_R`, `L_R, C_L, C_R, L_L > 0`):
    1. Series reactance AND shunt susceptance vanish simultaneously (`X_ser(w0) = 0 ∧ B_sh(w0) = 0`),
       so guided wavenumber `β(w0) = 0` (infinite guided wavelength `λ_g → ∞`);
    2. Across an arbitrarily long `N`-cell `CRLH` waveguide (`∀ N : Nat`), `(T_CRLH(w0))^N = I_2`,
       so `v_cell(N) = v_in` and `i_cell(N) = i_in` with **zero spatial phase shift across all `N` cells**;
    3. When driven by a Thevenin generator `(V_src, Z_0)` (`V_src ≠ 0`, `Z_0 > 0`, `sq Z_0 = L_R / C_R`)
       into matched load `R_load = Z_0`, `sq Z_0 = L_L / C_L`, reflection vanishes (`Γ = 0`), and the
       `N`-cell `β = 0` waveguide delivers **100% matched available source power**
       `P_load = v_out * i_out = sq V_src / (4 * Z_0) > 0`! -/
theorem invented_crlh_zeroth_order_infinite_wavelength_matched_transmission
    {L_R C_L C_R L_L Z_0 R_load w0 V_src : F}
    (hLR : (0 : F) < L_R) (hCL : (0 : F) < C_L) (hCR : (0 : F) < C_R) (hLL : (0 : F) < L_L)
    (hZ0 : (0 : F) < Z_0) (hw0 : w0 ≠ 0)
    (h_bal : L_R * C_L = L_L * C_R)
    (hw0_sq : sq w0 = 1 / (L_R * C_L))
    (hZ0_sq : sq Z_0 = L_R / C_R)
    (h_match : R_load = Z_0) (hV_src : V_src ≠ 0) :
    m68_crlhSeriesReactance L_R C_L w0 = 0 ∧
    m68_crlhShuntSusceptance C_R L_L w0 = 0 ∧
    m68_crlhBalancedWavenumber L_R C_L Z_0 w0 = 0 ∧
    sq Z_0 = L_L / C_L ∧
    (∀ (N : Nat) (s_in : m68_PortState F),
      m68_abcdPow (m68_crlhUnitCellABCD L_R C_L C_R L_L w0) N = m68_abcdId ∧
      m68_abcdApply (m68_abcdPow (m68_crlhUnitCellABCD L_R C_L C_R L_L w0) N) s_in = s_in) ∧
    (∀ (N : Nat),
      let s_in : m68_PortState F := ⟨V_src / 2, V_src / (2 * Z_0)⟩
      let s_out := m68_abcdApply (m68_abcdPow (m68_crlhUnitCellABCD L_R C_L C_R L_L w0) N) s_in
      V_src = Z_0 * s_in.i + s_in.v ∧
      s_out.v = R_load * s_out.i ∧
      (R_load - Z_0) / (R_load + Z_0) = 0 ∧
      s_out.v * s_out.i = sq V_src / (4 * Z_0) ∧
      (0 : F) < s_out.v * s_out.i) := by
  have hA_ne : L_R * C_L ≠ 0 := ne_of_gt (OrderedField.mul_pos hLR hCL)
  have hB_ne : L_L * C_R ≠ 0 := ne_of_gt (OrderedField.mul_pos hLL hCR)
  have hX0 : m68_crlhSeriesReactance L_R C_L w0 = 0 := by
    rw [m68_crlhSeriesReactance_factor hw0 (ne_of_gt hCL), hw0_sq,
        div_mul_cancel 1 hA_ne, sub_self, div_eq_mul_inv, zero_mul]
  have hB0 : m68_crlhShuntSusceptance C_R L_L w0 = 0 := by
    rw [m68_crlhShuntSusceptance_factor hw0 (ne_of_gt hLL), hw0_sq, h_bal,
        div_mul_cancel 1 hB_ne, sub_self, div_eq_mul_inv, zero_mul]
  have hbeta0 : m68_crlhBalancedWavenumber L_R C_L Z_0 w0 = 0 := by
    unfold m68_crlhBalancedWavenumber
    rw [hX0, div_eq_mul_inv, zero_mul]
  have h_dual_Z0 : sq Z_0 = L_L / C_L := by
    rw [hZ0_sq]
    exact (m68_div_eq_div_iff (ne_of_gt hCR) (ne_of_gt hCL)).mpr h_bal
  have h_cell_id : m68_crlhUnitCellABCD L_R C_L C_R L_L w0 = m68_abcdId := by
    apply m68_abcd_ext
    · show 1 - m68_crlhSeriesReactance L_R C_L w0 * m68_crlhShuntSusceptance C_R L_L w0 = 1
      rw [hX0, zero_mul, sub_zero]
    · exact hX0
    · show -(m68_crlhShuntSusceptance C_R L_L w0) = 0
      rw [hB0, neg_zero]
    · rfl
  refine ⟨hX0, hB0, hbeta0, h_dual_Z0, ?_, ?_⟩
  · intro N s_in
    rw [h_cell_id, m68_abcdPow_id N]
    exact ⟨rfl, m68_abcdApply_id s_in⟩
  · intro N
    have hZ0_ne : Z_0 ≠ 0 := ne_of_gt hZ0
    have h2Z0_ne : 2 * Z_0 ≠ 0 := mul_ne_zero two_ne_zero hZ0_ne
    have h_pow : m68_abcdPow (m68_crlhUnitCellABCD L_R C_L C_R L_L w0) N = m68_abcdId := by
      rw [h_cell_id, m68_abcdPow_id N]
    have h_thev : V_src = Z_0 * (V_src / (2 * Z_0)) + V_src / 2 := by
      have hz_cancel : Z_0 * (V_src / (2 * Z_0)) = V_src / 2 := by
        apply eq_of_mul_right_cancel two_ne_zero
        calc (Z_0 * (V_src / (2 * Z_0))) * 2
          _ = (V_src / (2 * Z_0)) * (2 * Z_0) := by
              rw [mul_comm Z_0 (V_src / (2 * Z_0)), mul_assoc, mul_comm Z_0 2]
          _ = V_src := div_mul_cancel V_src h2Z0_ne
          _ = (V_src / 2) * 2 := (div_mul_cancel V_src two_ne_zero).symm
      rw [hz_cancel, m68_add_div_same]
      have hv2 : V_src + V_src = V_src * 2 := by
        show V_src + V_src = V_src * (1 + 1)
        rw [mul_add, mul_one]
      rw [hv2, mul_div_cancel_right V_src two_ne_zero]
    have h_load : V_src / 2 = R_load * (V_src / (2 * Z_0)) := by
      rw [h_match]
      apply eq_of_mul_right_cancel two_ne_zero
      calc (V_src / 2) * 2
        _ = V_src := div_mul_cancel V_src two_ne_zero
        _ = (V_src / (2 * Z_0)) * (2 * Z_0) := (div_mul_cancel V_src h2Z0_ne).symm
        _ = (Z_0 * (V_src / (2 * Z_0))) * 2 := by
            rw [mul_comm Z_0 (V_src / (2 * Z_0)), mul_assoc, mul_comm 2 Z_0]
    have h_gamma : (R_load - Z_0) / (R_load + Z_0) = 0 := by
      rw [h_match, sub_self, div_eq_mul_inv, zero_mul]
    have h_two_two : (2 : F) * 2 = 4 := by
      show (1 + 1) * (1 + 1) = (1 + 1) + (1 + 1)
      rw [mul_add, mul_one]
    have h_pwr : (V_src / 2) * (V_src / (2 * Z_0)) = sq V_src / (4 * Z_0) := by
      rw [m68_div_mul_div V_src V_src two_ne_zero h2Z0_ne, ← mul_assoc 2 2 Z_0, h_two_two]
      rfl
    have h_pwr_pos : (0 : F) < sq V_src / (4 * Z_0) :=
      div_pos (sq_pos_of_ne_zero hV_src) (OrderedField.mul_pos four_pos hZ0)
    show V_src = Z_0 * (V_src / (2 * Z_0)) + V_src / 2 ∧
         (m68_abcdApply (m68_abcdPow (m68_crlhUnitCellABCD L_R C_L C_R L_L w0) N)
            ⟨V_src / 2, V_src / (2 * Z_0)⟩).v =
           R_load *
             (m68_abcdApply (m68_abcdPow (m68_crlhUnitCellABCD L_R C_L C_R L_L w0) N)
                ⟨V_src / 2, V_src / (2 * Z_0)⟩).i ∧
         (R_load - Z_0) / (R_load + Z_0) = 0 ∧
         (m68_abcdApply (m68_abcdPow (m68_crlhUnitCellABCD L_R C_L C_R L_L w0) N)
            ⟨V_src / 2, V_src / (2 * Z_0)⟩).v *
           (m68_abcdApply (m68_abcdPow (m68_crlhUnitCellABCD L_R C_L C_R L_L w0) N)
              ⟨V_src / 2, V_src / (2 * Z_0)⟩).i = sq V_src / (4 * Z_0) ∧
         (0 : F) <
           (m68_abcdApply (m68_abcdPow (m68_crlhUnitCellABCD L_R C_L C_R L_L w0) N)
              ⟨V_src / 2, V_src / (2 * Z_0)⟩).v *
             (m68_abcdApply (m68_abcdPow (m68_crlhUnitCellABCD L_R C_L C_R L_L w0) N)
                ⟨V_src / 2, V_src / (2 * Z_0)⟩).i
    rw [h_pow, m68_abcdApply_id]
    refine ⟨h_thev, h_load, h_gamma, h_pwr, ?_⟩
    rw [h_pwr]
    exact h_pwr_pos

/-! ### Flagship Theorem 6: Zeroth-Order Resonator (ZOR) Size-Independent Antenna Eigenmode -/

/-- **Flagship Theorem 6 (`invented_crlh_zeroth_order_resonator_length_independent_eigenmode`)**:
    In classical half-wavelength cavities (`L = λ / 2`), fundamental resonance depends inversely on
    physical size `N`. At the balanced `CRLH` Dirac transition `sq w0 = 1 / (L_R * C_L)`
    (`L_R * C_L = L_L * C_R`), an open-circuited (`i_in = 0`) `N`-cell `CRLH` Zeroth-Order Resonator
    satisfies the open-circuit output boundary condition (`i_cell(N) = 0`) with a spatially uniform
    non-zero electric potential `v_cell(m) = V_0 ≠ 0` at EVERY cell `m : Nat` — completely independent
    of physical resonator cell count `N`! -/
theorem invented_crlh_zeroth_order_resonator_length_independent_eigenmode
    {L_R C_L C_R L_L w0 V_0 : F}
    (hLR : (0 : F) < L_R) (hCL : (0 : F) < C_L) (hCR : (0 : F) < C_R) (hLL : (0 : F) < L_L)
    (hw0 : w0 ≠ 0) (h_bal : L_R * C_L = L_L * C_R) (hw0_sq : sq w0 = 1 / (L_R * C_L))
    (hV0 : V_0 ≠ 0) :
    ∀ (N : Nat),
      let s_open : m68_PortState F := ⟨V_0, 0⟩
      let s_N := m68_abcdApply (m68_abcdPow (m68_crlhUnitCellABCD L_R C_L C_R L_L w0) N) s_open
      s_N.i = 0 ∧ s_N.v = V_0 ∧ s_N.v ≠ 0 := by
  have hA_ne : L_R * C_L ≠ 0 := ne_of_gt (OrderedField.mul_pos hLR hCL)
  have hB_ne : L_L * C_R ≠ 0 := ne_of_gt (OrderedField.mul_pos hLL hCR)
  have hX0 : m68_crlhSeriesReactance L_R C_L w0 = 0 := by
    rw [m68_crlhSeriesReactance_factor hw0 (ne_of_gt hCL), hw0_sq,
        div_mul_cancel 1 hA_ne, sub_self, div_eq_mul_inv, zero_mul]
  have hB0 : m68_crlhShuntSusceptance C_R L_L w0 = 0 := by
    rw [m68_crlhShuntSusceptance_factor hw0 (ne_of_gt hLL), hw0_sq, h_bal,
        div_mul_cancel 1 hB_ne, sub_self, div_eq_mul_inv, zero_mul]
  have h_cell_id : m68_crlhUnitCellABCD L_R C_L C_R L_L w0 = m68_abcdId := by
    apply m68_abcd_ext
    · show 1 - m68_crlhSeriesReactance L_R C_L w0 * m68_crlhShuntSusceptance C_R L_L w0 = 1
      rw [hX0, zero_mul, sub_zero]
    · exact hX0
    · show -(m68_crlhShuntSusceptance C_R L_L w0) = 0
      rw [hB0, neg_zero]
    · rfl
  intro N
  show (m68_abcdApply (m68_abcdPow (m68_crlhUnitCellABCD L_R C_L C_R L_L w0) N) ⟨V_0, 0⟩).i = 0 ∧
       (m68_abcdApply (m68_abcdPow (m68_crlhUnitCellABCD L_R C_L C_R L_L w0) N) ⟨V_0, 0⟩).v = V_0 ∧
       (m68_abcdApply (m68_abcdPow (m68_crlhUnitCellABCD L_R C_L C_R L_L w0) N) ⟨V_0, 0⟩).v ≠ 0
  rw [h_cell_id, m68_abcdPow_id N, m68_abcdApply_id]
  exact ⟨rfl, rfl, hV0⟩

/-! ### Flagship Theorem 7: Pendry's Discrete Flat Superlens — Exact `SL(2, F)` ABCD Identity -/

/-- **Flagship Theorem 7 (`invented_pendry_discrete_flat_superlens_abcd_identity`)**:
    For ANY Right-Handed discrete cell `T_RH(X, B) = [[1 + X * B, X], [B, 1]]` paired with Pendry's
    mirror phase-conjugate Left-Handed cell `T_LH(X, B) = [[1, -X], [-B, 1 + X * B]]`:
    1. Both cells are unimodular passive reciprocal `SL(2, F)` operators (`det(T_RH) = 1`, `det(T_LH) = 1`);
    2. `T_RH(X, B) * T_LH(X, B) = I_2` AND `T_LH(X, B) * T_RH(X, B) = I_2` identically for **ALL**
       `(X, B : F)` — covering both propagating modes and sub-wavelength evanescent modes (`|2 + X * B| > 2`);
    3. Every object-plane port state `(v_in, i_in)` is reconstructed identically (`v_out = v_in`, `i_out = i_in`)! -/
theorem invented_pendry_discrete_flat_superlens_abcd_identity (X B : F) :
    m68_abcdDet (m68_pendryRHCell X B) = 1 ∧
    m68_abcdDet (m68_pendryLHCell X B) = 1 ∧
    m68_abcdMul (m68_pendryRHCell X B) (m68_pendryLHCell X B) = m68_abcdId ∧
    m68_abcdMul (m68_pendryLHCell X B) (m68_pendryRHCell X B) = m68_abcdId ∧
    (∀ s : m68_PortState F,
      m68_abcdApply (m68_pendryLHCell X B) (m68_abcdApply (m68_pendryRHCell X B) s) = s ∧
      m68_abcdApply (m68_pendryRHCell X B) (m68_abcdApply (m68_pendryLHCell X B) s) = s) := by
  have hdet_rh : m68_abcdDet (m68_pendryRHCell X B) = 1 := by
    unfold m68_abcdDet m68_pendryRHCell
    show (1 + X * B) * 1 - X * B = 1
    rw [mul_one, add_sub_cancel]
  have hdet_lh : m68_abcdDet (m68_pendryLHCell X B) = 1 := by
    unfold m68_abcdDet m68_pendryLHCell
    show 1 * (1 + X * B) - (-X) * (-B) = 1
    rw [one_mul, neg_mul_neg, add_sub_cancel]
  have h_rh_lh : m68_abcdMul (m68_pendryRHCell X B) (m68_pendryLHCell X B) = m68_abcdId := by
    apply m68_abcd_ext
    · show (1 + X * B) * 1 + X * (-B) = 1
      rw [mul_one, mul_neg, ← sub_eq_add_neg, add_sub_cancel]
    · show (1 + X * B) * (-X) + X * (1 + X * B) = 0
      rw [mul_neg, mul_comm (1 + X * B) X, neg_add_cancel]
    · show B * 1 + 1 * (-B) = 0
      rw [mul_one, one_mul, add_neg_cancel]
    · show B * (-X) + 1 * (1 + X * B) = 1
      rw [mul_neg, mul_comm B X, one_mul, add_comm (-(X * B)) (1 + X * B),
          ← sub_eq_add_neg, add_sub_cancel]
  have h_lh_rh : m68_abcdMul (m68_pendryLHCell X B) (m68_pendryRHCell X B) = m68_abcdId := by
    apply m68_abcd_ext
    · show 1 * (1 + X * B) + (-X) * B = 1
      rw [one_mul, neg_mul, ← sub_eq_add_neg, add_sub_cancel]
    · show 1 * X + (-X) * 1 = 0
      rw [one_mul, mul_one, add_neg_cancel]
    · show (-B) * (1 + X * B) + (1 + X * B) * B = 0
      rw [neg_mul, mul_comm B (1 + X * B), neg_add_cancel]
    · show (-B) * X + (1 + X * B) * 1 = 1
      rw [neg_mul, mul_comm B X, mul_one, add_comm (-(X * B)) (1 + X * B),
          ← sub_eq_add_neg, add_sub_cancel]
  refine ⟨hdet_rh, hdet_lh, h_rh_lh, h_lh_rh, ?_⟩
  intro s
  refine ⟨?_, ?_⟩
  · rw [← m68_abcdApply_mul, h_lh_rh, m68_abcdApply_id]
  · rw [← m68_abcdApply_mul, h_rh_lh, m68_abcdApply_id]

/-! ### Flagship Theorem 8: Strict Necessity & Uniqueness of Pendry's Phase-Conjugate Matching -/

/-- **Flagship Theorem 8 (`invented_pendry_superlens_phase_conjugate_uniqueness_iff`)**:
    A candidate Left-Handed metamaterial cell `T_LH(X', B')` annihilates the Right-Handed transfer
    matrix `T_RH(X, B)` (`T_RH(X, B) * T_LH(X', B') = I_2`) **if and only if** exact negative-parameter
    matching `X' = X` AND `B' = B` holds (`ε_LH = -ε_RH`, `μ_LH = -μ_RH`)! -/
theorem invented_pendry_superlens_phase_conjugate_uniqueness_iff (X B X' B' : F) :
    m68_abcdMul (m68_pendryRHCell X B) (m68_pendryLHCell X' B') = m68_abcdId ↔
      (X' = X ∧ B' = B) := by
  constructor
  · intro h_prod
    have h_id := invented_pendry_discrete_flat_superlens_abcd_identity X B
    have h_eq : m68_pendryLHCell X' B' = m68_pendryLHCell X B := by
      calc m68_pendryLHCell X' B'
        _ = m68_abcdMul m68_abcdId (m68_pendryLHCell X' B') :=
            (m68_abcdMul_id_left _).symm
        _ = m68_abcdMul (m68_abcdMul (m68_pendryLHCell X B) (m68_pendryRHCell X B))
              (m68_pendryLHCell X' B') := by rw [h_id.2.2.2.1]
        _ = m68_abcdMul (m68_pendryLHCell X B)
              (m68_abcdMul (m68_pendryRHCell X B) (m68_pendryLHCell X' B')) :=
            m68_abcdMul_assoc _ _ _
        _ = m68_abcdMul (m68_pendryLHCell X B) m68_abcdId := by rw [h_prod]
        _ = m68_pendryLHCell X B := m68_abcdMul_id_right _
    have hnegX : -X' = -X := congrArg m68_ABCDMatrix.B h_eq
    have hnegB : -B' = -B := congrArg m68_ABCDMatrix.C h_eq
    have hX : X' = X := by
      calc X'
        _ = -(-X') := (neg_neg X').symm
        _ = -(-X) := by rw [hnegX]
        _ = X := neg_neg X
    have hB : B' = B := by
      calc B'
        _ = -(-B') := (neg_neg B').symm
        _ = -(-B) := by rw [hnegB]
        _ = B := neg_neg B
    exact ⟨hX, hB⟩
  · intro h_match
    rw [h_match.1, h_match.2]
    exact (invented_pendry_discrete_flat_superlens_abcd_identity X B).2.2.1

/-! ### Flagship Theorem 9: Multi-Cell `2K`-Layer Cascade Superlens Reconstruction -/

/-- **Flagship Theorem 9 (`invented_pendry_multicell_cascade_evanescent_reconstruction`)**:
    By induction over arbitrary slab thickness `K : Nat` layers and for ALL `(X, B : F)`:
    1. Both `K`-layer slabs remain unimodular in `SL(2, F)`: `det((T_RH)^K) = 1` and `det((T_LH)^K) = 1`;
    2. `(T_RH(X, B))^K * (T_LH(X, B))^K = I_2` AND `(T_LH(X, B))^K * (T_RH(X, B))^K = I_2`;
    3. Every propagating and sub-wavelength evanescent near-field state `s` passing through `K` Right-Handed
       layers followed by `K` Left-Handed metamaterial layers is reconstructed without distortion:
       `v_out = s.v` and `i_out = s.i`! -/
theorem invented_pendry_multicell_cascade_evanescent_reconstruction (X B : F) (K : Nat) :
    m68_abcdDet (m68_abcdPow (m68_pendryRHCell X B) K) = 1 ∧
    m68_abcdDet (m68_abcdPow (m68_pendryLHCell X B) K) = 1 ∧
    m68_abcdMul (m68_abcdPow (m68_pendryRHCell X B) K)
      (m68_abcdPow (m68_pendryLHCell X B) K) = m68_abcdId ∧
    m68_abcdMul (m68_abcdPow (m68_pendryLHCell X B) K)
      (m68_abcdPow (m68_pendryRHCell X B) K) = m68_abcdId ∧
    (∀ s : m68_PortState F,
      m68_abcdApply (m68_abcdPow (m68_pendryLHCell X B) K)
        (m68_abcdApply (m68_abcdPow (m68_pendryRHCell X B) K) s) = s ∧
      m68_abcdApply (m68_abcdPow (m68_pendryRHCell X B) K)
        (m68_abcdApply (m68_abcdPow (m68_pendryLHCell X B) K) s) = s) := by
  have h1 := invented_pendry_discrete_flat_superlens_abcd_identity X B
  have hdet_rhK : m68_abcdDet (m68_abcdPow (m68_pendryRHCell X B) K) = 1 :=
    m68_abcdDet_pow_one h1.1 K
  have hdet_lhK : m68_abcdDet (m68_abcdPow (m68_pendryLHCell X B) K) = 1 :=
    m68_abcdDet_pow_one h1.2.1 K
  have h_rh_lh_K :
      ∀ n : Nat,
        m68_abcdMul (m68_abcdPow (m68_pendryRHCell X B) n)
          (m68_abcdPow (m68_pendryLHCell X B) n) = m68_abcdId := by
    intro n
    induction n with
    | zero => exact m68_abcdMul_id_left m68_abcdId
    | succ k ih =>
      rw [m68_abcdPow_succ_right (m68_pendryRHCell X B) k]
      show m68_abcdMul
             (m68_abcdMul (m68_abcdPow (m68_pendryRHCell X B) k) (m68_pendryRHCell X B))
             (m68_abcdMul (m68_pendryLHCell X B) (m68_abcdPow (m68_pendryLHCell X B) k)) =
           m68_abcdId
      rw [m68_abcdMul_assoc (m68_abcdPow (m68_pendryRHCell X B) k) (m68_pendryRHCell X B),
          ← m68_abcdMul_assoc (m68_pendryRHCell X B) (m68_pendryLHCell X B),
          h1.2.2.1, m68_abcdMul_id_left, ih]
  have h_lh_rh_K :
      ∀ n : Nat,
        m68_abcdMul (m68_abcdPow (m68_pendryLHCell X B) n)
          (m68_abcdPow (m68_pendryRHCell X B) n) = m68_abcdId := by
    intro n
    induction n with
    | zero => exact m68_abcdMul_id_left m68_abcdId
    | succ k ih =>
      rw [m68_abcdPow_succ_right (m68_pendryLHCell X B) k]
      show m68_abcdMul
             (m68_abcdMul (m68_abcdPow (m68_pendryLHCell X B) k) (m68_pendryLHCell X B))
             (m68_abcdMul (m68_pendryRHCell X B) (m68_abcdPow (m68_pendryRHCell X B) k)) =
           m68_abcdId
      rw [m68_abcdMul_assoc (m68_abcdPow (m68_pendryLHCell X B) k) (m68_pendryLHCell X B),
          ← m68_abcdMul_assoc (m68_pendryLHCell X B) (m68_pendryRHCell X B),
          h1.2.2.2.1, m68_abcdMul_id_left, ih]
  refine ⟨hdet_rhK, hdet_lhK, h_rh_lh_K K, h_lh_rh_K K, ?_⟩
  intro s
  refine ⟨?_, ?_⟩
  · rw [← m68_abcdApply_mul, h_lh_rh_K K, m68_abcdApply_id]
  · rw [← m68_abcdApply_mul, h_rh_lh_K K, m68_abcdApply_id]

/-! ### Flagship Theorem 10: Explicit Evanescent Decay (`μ^K < 1`) & Passive LH Growth (`(1/μ)^K > 1`) -/

theorem m68_powF_pos {x : F} (hx : (0 : F) < x) : ∀ (K : Nat), (0 : F) < m68_powF x K
  | 0 => OrderedField.zero_lt_one
  | k + 1 => OrderedField.mul_pos hx (m68_powF_pos hx k)

theorem m68_powF_lt_one_succ {mu : F} (hpos : (0 : F) < mu) (hlt1 : mu < 1) :
    ∀ (K : Nat), m68_powF mu (K + 1) < 1
  | 0 => by
    show mu * 1 < 1
    rw [mul_one]
    exact hlt1
  | k + 1 => by
    show mu * m68_powF mu (k + 1) < 1
    have hstep : mu * m68_powF mu (k + 1) < 1 * m68_powF mu (k + 1) :=
      mul_lt_mul_of_pos_right hlt1 (m68_powF_pos hpos (k + 1))
    rw [one_mul] at hstep
    exact OrderedField.lt_trans hstep (m68_powF_lt_one_succ hpos hlt1 k)

/-- **Flagship Theorem 10 (`invented_pendry_evanescent_decay_and_passive_lh_amplification_theorem`)**:
    Explicit sub-wavelength evanescent near-field decay & passive Left-Handed resonant amplification:
    For ANY spatial decay factor `0 < mu < 1`, impedance scale `Z_ev > 0`, thickness `K : Nat`, and
    non-zero object field `v0 ≠ 0`, with `X = Z_ev * (1 - mu) > 0` and `B = (1 - mu) / (mu * Z_ev) > 0`:
    1. **Strictly Evanescent Stopband (`|trace(T_RH)| > 2`)**: `m68_abcdTrace (T_RH) = 2 + sq (1 - mu) / mu > 2`
       (and `2 < absF (m68_abcdTrace T_RH)`);
    2. **Exponential Near-Field Decay Across `K + 1` RH Cells**: On the evanescent eigenmode
       `s0 = ⟨v0, -(v0 / (mu * Z_ev))⟩`, `(T_RH)^(K + 1) s0 = μ^(K + 1) · s0` with `0 < μ^(K + 1) < 1`
       and strict monotonic step decay `μ^(K + 1) < μ^K`;
    3. **Passive Left-Handed Interface Amplification (`1 / μ > 1`) & Exact Restoration**: Each LH step
       amplifies `s0` by `1 / mu > 1` (`T_LH s0 = (1 / mu) · s0`), and cascading `(T_LH)^(K + 1)` onto the
       exponentially decayed state `(T_RH)^(K + 1) s0` restores `s0` (`v_img = v0`, `i_img = s0.i`) identically! -/
theorem invented_pendry_evanescent_decay_and_passive_lh_amplification_theorem
    [DecidableRel (fun a b : F => a < b)]
    {mu Z_ev v0 : F}
    (hmu_pos : (0 : F) < mu) (hmu_lt1 : mu < 1) (hZ : (0 : F) < Z_ev) (hv0 : v0 ≠ 0)
    (K : Nat) :
    let X := Z_ev * (1 - mu)
    let B := (1 - mu) / (mu * Z_ev)
    let s0 : m68_PortState F := ⟨v0, -(v0 / (mu * Z_ev))⟩
    let s_decayed := m68_abcdApply (m68_abcdPow (m68_pendryRHCell X B) (K + 1)) s0
    (2 : F) < absF (m68_abcdTrace (m68_pendryRHCell X B)) ∧
    s_decayed = m68_scaleState (m68_powF mu (K + 1)) s0 ∧
    (0 : F) < m68_powF mu (K + 1) ∧
    m68_powF mu (K + 1) < m68_powF mu K ∧
    m68_powF mu (K + 1) < 1 ∧
    (1 : F) < 1 / mu ∧
    m68_abcdApply (m68_pendryLHCell X B) s0 = m68_scaleState (1 / mu) s0 ∧
    m68_abcdApply (m68_abcdPow (m68_pendryLHCell X B) (K + 1)) s_decayed = s0 ∧
    (0 : F) < sq v0 := by
  have h1m_pos : (0 : F) < 1 - mu := sub_pos_of_lt hmu_lt1
  have hmu_ne : mu ≠ 0 := ne_of_gt hmu_pos
  have hZ_ne : Z_ev ≠ 0 := ne_of_gt hZ
  have hmuZ_ne : mu * Z_ev ≠ 0 := mul_ne_zero hmu_ne hZ_ne
  let X := Z_ev * (1 - mu)
  let B := (1 - mu) / (mu * Z_ev)
  let s0 : m68_PortState F := ⟨v0, -(v0 / (mu * Z_ev))⟩
  have hXB : X * B = sq (1 - mu) / mu := by
    show (Z_ev * (1 - mu)) * ((1 - mu) / (mu * Z_ev)) = sq (1 - mu) / mu
    apply (eq_div_iff_mul_eq hmu_ne).mpr
    apply eq_of_mul_right_cancel hZ_ne
    calc (mu * ((Z_ev * (1 - mu)) * ((1 - mu) / (mu * Z_ev)))) * Z_ev
      _ = (Z_ev * (1 - mu)) * (((1 - mu) / (mu * Z_ev)) * (mu * Z_ev)) := by
          rw [← mul_assoc mu (Z_ev * (1 - mu)), mul_comm mu (Z_ev * (1 - mu)),
              mul_assoc (Z_ev * (1 - mu)) mu, mul_comm mu ((1 - mu) / (mu * Z_ev)),
              mul_assoc (Z_ev * (1 - mu)), mul_assoc ((1 - mu) / (mu * Z_ev)) mu Z_ev]
      _ = (Z_ev * (1 - mu)) * (1 - mu) := by
          rw [div_mul_cancel (1 - mu) hmuZ_ne]
      _ = sq (1 - mu) * Z_ev := by
          unfold sq
          rw [mul_assoc Z_ev (1 - mu) (1 - mu), mul_comm Z_ev ((1 - mu) * (1 - mu))]
  have hXB_pos : (0 : F) < X * B := by
    rw [hXB]
    exact div_pos (sq_pos_of_ne_zero (ne_of_gt h1m_pos)) hmu_pos
  have h_trace_gt2 : (2 : F) < m68_abcdTrace (m68_pendryRHCell X B) := by
    unfold m68_abcdTrace m68_pendryRHCell
    show (1 + 1 : F) < (1 + X * B) + 1
    have h1 := OrderedField.add_lt_add_left hXB_pos 1
    rw [add_zero] at h1
    have h2 := OrderedField.add_lt_add_left h1 1
    rw [add_comm 1 (1 + X * B)] at h2
    exact h2
  have h_trace_pos : (0 : F) < m68_abcdTrace (m68_pendryRHCell X B) :=
    OrderedField.lt_trans two_pos h_trace_gt2
  have h_abs_trace : (2 : F) < absF (m68_abcdTrace (m68_pendryRHCell X B)) := by
    rw [absF_of_nonneg (le_of_lt h_trace_pos)]
    exact h_trace_gt2
  have h_rh_eig : m68_abcdApply (m68_pendryRHCell X B) s0 = m68_scaleState mu s0 := by
    apply m68_portState_ext
    · show (1 + X * B) * v0 + X * (-(v0 / (mu * Z_ev))) = mu * v0
      have hXi : X * (-(v0 / (mu * Z_ev))) = -(((1 - mu) / mu) * v0) := by
        rw [mul_neg]
        apply congrArg Neg.neg
        apply eq_of_mul_right_cancel hmuZ_ne
        calc ((Z_ev * (1 - mu)) * (v0 / (mu * Z_ev))) * (mu * Z_ev)
          _ = (Z_ev * (1 - mu)) * ((v0 / (mu * Z_ev)) * (mu * Z_ev)) := mul_assoc _ _ _
          _ = (Z_ev * (1 - mu)) * v0 := by rw [div_mul_cancel v0 hmuZ_ne]
          _ = (1 - mu) * (v0 * Z_ev) := by
              rw [mul_comm Z_ev (1 - mu), mul_assoc (1 - mu) Z_ev v0, mul_comm Z_ev v0]
          _ = (((1 - mu) / mu) * mu) * (v0 * Z_ev) := by
              rw [div_mul_cancel (1 - mu) hmu_ne]
          _ = (((1 - mu) / mu) * v0) * (mu * Z_ev) :=
              mul_mul_mul_comm ((1 - mu) / mu) mu v0 Z_ev
      rw [hXB, hXi, ← sub_eq_add_neg, ← sub_mul]
      have h_coeff : (1 + sq (1 - mu) / mu) - (1 - mu) / mu = mu := by
        apply eq_of_mul_right_cancel hmu_ne
        calc ((1 + sq (1 - mu) / mu) - (1 - mu) / mu) * mu
          _ = (1 * mu + (sq (1 - mu) / mu) * mu) - ((1 - mu) / mu) * mu := by
              rw [sub_mul, add_mul]
          _ = (mu + sq (1 - mu)) - (1 - mu) := by
              rw [one_mul, div_mul_cancel _ hmu_ne, div_mul_cancel _ hmu_ne]
          _ = mu * mu := by
              unfold sq
              have h_exp : (1 - mu) * (1 - mu) = (1 - mu) - (mu - mu * mu) := by
                rw [mul_sub (1 - mu) 1 mu, mul_one, sub_mul 1 mu mu, one_mul]
              calc (mu + (1 - mu) * (1 - mu)) - (1 - mu)
                _ = (mu + ((1 - mu) - (mu - mu * mu))) - (1 - mu) := by rw [h_exp]
                _ = (((1 - mu) + mu) - (mu - mu * mu)) - (1 - mu) := by
                    rw [add_comm mu ((1 - mu) - (mu - mu * mu)),
                        sub_eq_add_neg (1 - mu) (mu - mu * mu),
                        add_assoc (1 - mu) (-(mu - mu * mu)) mu,
                        add_comm (-(mu - mu * mu)) mu,
                        ← add_assoc (1 - mu) mu (-(mu - mu * mu)),
                        ← sub_eq_add_neg]
                _ = (1 - (mu - mu * mu)) - (1 - mu) := by rw [sub_add_cancel 1 mu]
                _ = (1 + (mu * mu - mu)) + (mu - 1) := by
                    rw [sub_eq_add_neg (1 - (mu - mu * mu)) (1 - mu),
                        neg_sub 1 mu,
                        sub_eq_add_neg 1 (mu - mu * mu),
                        neg_sub mu (mu * mu)]
                _ = ((mu * mu - mu) + mu) + (1 - 1) := by
                    rw [add_comm 1 (mu * mu - mu),
                        sub_eq_add_neg mu 1,
                        add_add_add_comm (mu * mu - mu) 1 mu (-1),
                        ← sub_eq_add_neg 1 1]
                _ = mu * mu := by rw [sub_add_cancel (mu * mu) mu, sub_self, add_zero]
      rw [h_coeff]
    · show B * v0 + 1 * (-(v0 / (mu * Z_ev))) = mu * (-(v0 / (mu * Z_ev)))
      rw [one_mul, mul_neg]
      apply eq_of_mul_right_cancel hmuZ_ne
      calc (((1 - mu) / (mu * Z_ev)) * v0 + (-(v0 / (mu * Z_ev)))) * (mu * Z_ev)
        _ = (((1 - mu) / (mu * Z_ev)) * (mu * Z_ev)) * v0 -
            (v0 / (mu * Z_ev)) * (mu * Z_ev) := by
            rw [← sub_eq_add_neg, sub_mul, mul_assoc ((1 - mu) / (mu * Z_ev)) v0 (mu * Z_ev),
                mul_comm v0 (mu * Z_ev), ← mul_assoc ((1 - mu) / (mu * Z_ev)) (mu * Z_ev) v0]
        _ = (1 - mu) * v0 - v0 := by
            rw [div_mul_cancel (1 - mu) hmuZ_ne, div_mul_cancel v0 hmuZ_ne]
        _ = -(mu * v0) := by
            rw [sub_mul 1 mu v0, one_mul, sub_eq_add_neg (v0 - mu * v0) v0,
                sub_eq_add_neg v0 (mu * v0), add_assoc, add_comm (-(mu * v0)) (-v0),
                ← add_assoc, add_neg_cancel, zero_add]
        _ = (-(mu * (v0 / (mu * Z_ev)))) * (mu * Z_ev) := by
            rw [neg_mul, mul_assoc mu (v0 / (mu * Z_ev)) (mu * Z_ev),
                div_mul_cancel v0 hmuZ_ne]
  have h_decayed :
      m68_abcdApply (m68_abcdPow (m68_pendryRHCell X B) (K + 1)) s0 =
        m68_scaleState (m68_powF mu (K + 1)) s0 :=
    m68_abcdPow_eigenstate h_rh_eig (K + 1)
  have h_pow_pos : (0 : F) < m68_powF mu (K + 1) := m68_powF_pos hmu_pos (K + 1)
  have h_pow_mono : m68_powF mu (K + 1) < m68_powF mu K := by
    show mu * m68_powF mu K < m68_powF mu K
    have hm := mul_lt_mul_of_pos_right hmu_lt1 (m68_powF_pos hmu_pos K)
    rw [one_mul] at hm
    exact hm
  have h_pow_lt1 : m68_powF mu (K + 1) < 1 := m68_powF_lt_one_succ hmu_pos hmu_lt1 K
  have h_inv_gt1 : (1 : F) < 1 / mu := by
    have hm := mul_lt_mul_of_pos_right hmu_lt1 (inv_pos hmu_pos)
    rw [mul_inv_cancel hmu_ne, ← div_eq_mul_inv] at hm
    exact hm
  have h_id1 := invented_pendry_discrete_flat_superlens_abcd_identity X B
  have h_lh_eig : m68_abcdApply (m68_pendryLHCell X B) s0 = m68_scaleState (1 / mu) s0 := by
    have h_step : m68_scaleState mu (m68_abcdApply (m68_pendryLHCell X B) s0) = s0 := by
      rw [← m68_abcdApply_scale, ← h_rh_eig]
      exact (h_id1.2.2.2.2 s0).1
    calc m68_abcdApply (m68_pendryLHCell X B) s0
      _ = m68_scaleState 1 (m68_abcdApply (m68_pendryLHCell X B) s0) :=
          (m68_scaleState_one _).symm
      _ = m68_scaleState ((1 / mu) * mu) (m68_abcdApply (m68_pendryLHCell X B) s0) := by
          rw [div_mul_cancel 1 hmu_ne]
      _ = m68_scaleState (1 / mu) (m68_scaleState mu (m68_abcdApply (m68_pendryLHCell X B) s0)) :=
          (m68_scaleState_mul (1 / mu) mu _).symm
      _ = m68_scaleState (1 / mu) s0 := by rw [h_step]
  have h_restore :
      m68_abcdApply (m68_abcdPow (m68_pendryLHCell X B) (K + 1))
        (m68_abcdApply (m68_abcdPow (m68_pendryRHCell X B) (K + 1)) s0) = s0 :=
    ((invented_pendry_multicell_cascade_evanescent_reconstruction X B (K + 1)).2.2.2.2 s0).1
  exact ⟨h_abs_trace, h_decayed, h_pow_pos, h_pow_mono, h_pow_lt1, h_inv_gt1, h_lh_eig, h_restore,
    sq_pos_of_ne_zero hv0⟩

/-! ### Flagship Theorem 11: Veselago-Pendry Split-Slab Internal + External Double-Focus Law -/

/-- **Flagship Theorem 11 (`invented_pendry_veselago_split_slab_double_focus_theorem`)**:
    For an object placed `K1 : Nat` Right-Handed layers in front of a Left-Handed negative-index slab
    of thickness `K1 + K2` layers followed by `K2 : Nat` Right-Handed layers on the exit side:
    1. **Internal Focus Inside the Negative-Index Slab**: At depth `K1` inside the LH slab,
       `(T_LH)^{K1} ((T_RH)^{K1} s_obj) = s_obj` reconstructs an exact real internal focus;
    2. **External Flat-Lens Focus Outside the Slab**: Across the full `(K1, K1 + K2, K2)` three-region
       stack, `(T_RH)^{K2} * (T_LH)^{K1 + K2} * (T_RH)^{K1} = I_2`, reconstructing `s_ext = s_obj` at
       total working distance `2 * (K1 + K2)` independent of the object standoff partition `(K1, K2)`! -/
theorem invented_pendry_veselago_split_slab_double_focus_theorem
    (X B : F) (K1 K2 : Nat) :
    (∀ s_obj : m68_PortState F,
      m68_abcdApply (m68_abcdPow (m68_pendryLHCell X B) K1)
        (m68_abcdApply (m68_abcdPow (m68_pendryRHCell X B) K1) s_obj) = s_obj) ∧
    m68_abcdMul (m68_abcdPow (m68_pendryRHCell X B) K2)
      (m68_abcdMul (m68_abcdPow (m68_pendryLHCell X B) (K1 + K2))
        (m68_abcdPow (m68_pendryRHCell X B) K1)) = m68_abcdId ∧
    (∀ s_obj : m68_PortState F,
      m68_abcdApply (m68_abcdPow (m68_pendryRHCell X B) K2)
        (m68_abcdApply (m68_abcdPow (m68_pendryLHCell X B) (K1 + K2))
          (m68_abcdApply (m68_abcdPow (m68_pendryRHCell X B) K1) s_obj)) = s_obj) := by
  have hK1 := invented_pendry_multicell_cascade_evanescent_reconstruction X B K1
  have hK2 := invented_pendry_multicell_cascade_evanescent_reconstruction X B K2
  have h_split_id :
      m68_abcdMul (m68_abcdPow (m68_pendryRHCell X B) K2)
        (m68_abcdMul (m68_abcdPow (m68_pendryLHCell X B) (K1 + K2))
          (m68_abcdPow (m68_pendryRHCell X B) K1)) = m68_abcdId := by
    have h_comm_add : K1 + K2 = K2 + K1 := Nat.add_comm K1 K2
    rw [h_comm_add, m68_abcdPow_add (m68_pendryLHCell X B) K2 K1,
        m68_abcdMul_assoc (m68_abcdPow (m68_pendryLHCell X B) K2),
        hK1.2.2.2.1, m68_abcdMul_id_right, hK2.2.2.1]
  refine ⟨fun s_obj => (hK1.2.2.2.2 s_obj).1, h_split_id, ?_⟩
  intro s_obj
  rw [← m68_abcdApply_mul, ← m68_abcdApply_mul, m68_abcdMul_assoc, h_split_id, m68_abcdApply_id]

/-! ### Flagship Theorem 12: Time-Domain Symplectic Energy Conservation & Causal Zero-Phase Interconnects -/

/-- Total 4-element stored electromagnetic energy of a `CRLH` unit cell:
    `E_CRLH = (L_R * i_LR^2) / 2 + (C_L * v_CL^2) / 2 + (C_R * v_CR^2) / 2 + (L_L * i_LL^2) / 2`. -/
def m68_crlhCellEnergy (L_R C_L C_R L_L i_LR v_CL v_CR i_LL : F) : F :=
  ((L_R * sq i_LR) / 2 + (C_L * sq v_CL) / 2) +
  ((C_R * sq v_CR) / 2 + (L_L * sq i_LL) / 2)

theorem m68_crlhCellEnergy_nonneg {L_R C_L C_R L_L : F}
    (hLR : (0 : F) ≤ L_R) (hCL : (0 : F) ≤ C_L) (hCR : (0 : F) ≤ C_R) (hLL : (0 : F) ≤ L_L)
    (i_LR v_CL v_CR i_LL : F) :
    (0 : F) ≤ m68_crlhCellEnergy L_R C_L C_R L_L i_LR v_CL v_CR i_LL := by
  unfold m68_crlhCellEnergy
  exact add_nonneg
    (add_nonneg
      (m68_div_nonneg (mul_nonneg hLR (sq_nonneg i_LR)) two_pos)
      (m68_div_nonneg (mul_nonneg hCL (sq_nonneg v_CL)) two_pos))
    (add_nonneg
      (m68_div_nonneg (mul_nonneg hCR (sq_nonneg v_CR)) two_pos)
      (m68_div_nonneg (mul_nonneg hLL (sq_nonneg i_LL)) two_pos))

theorem m68_crlh_single_cell_midpoint_step_balance
    {L_R C_L C_R L_L R_ser G_sh dt
     i_LR0 i_LR1 v_CL0 v_CL1 v_CR0 v_CR1 i_LL0 i_LL1
     v_in_mid i_in_mid v_out_mid i_out_mid v_LR_mid i_CR_mid : F}
    (h_i_ser_mid : (i_LR1 + i_LR0) / 2 = i_in_mid)
    (h_v_sh_mid  : (v_CR1 + v_CR0) / 2 = v_out_mid)
    (h_LR_evol   : L_R * (i_LR1 - i_LR0) = dt * v_LR_mid)
    (h_CL_evol   : C_L * (v_CL1 - v_CL0) = dt * i_in_mid)
    (h_CR_evol   : C_R * (v_CR1 - v_CR0) = dt * i_CR_mid)
    (h_LL_evol   : L_L * (i_LL1 - i_LL0) = dt * v_out_mid)
    (h_kvl_ser   : v_in_mid - v_out_mid =
                     (v_LR_mid + (v_CL1 + v_CL0) / 2) + R_ser * i_in_mid)
    (h_kcl_sh    : i_in_mid - i_out_mid =
                     (i_CR_mid + (i_LL1 + i_LL0) / 2) + G_sh * v_out_mid) :
    (m68_crlhCellEnergy L_R C_L C_R L_L i_LR1 v_CL1 v_CR1 i_LL1 -
     m68_crlhCellEnergy L_R C_L C_R L_L i_LR0 v_CL0 v_CR0 i_LL0) +
      dt * (R_ser * sq i_in_mid + G_sh * sq v_out_mid) =
      dt * (v_in_mid * i_in_mid - v_out_mid * i_out_mid) := by
  let v_CL_mid := (v_CL1 + v_CL0) / 2
  let i_LL_mid := (i_LL1 + i_LL0) / 2
  have dE_LR :
      (L_R * sq i_LR1) / 2 - (L_R * sq i_LR0) / 2 = dt * (v_LR_mid * i_in_mid) := by
    rw [midpoint_quadratic_diff L_R i_LR1 i_LR0, h_i_ser_mid, h_LR_evol, mul_assoc]
  have dE_CL :
      (C_L * sq v_CL1) / 2 - (C_L * sq v_CL0) / 2 = dt * (v_CL_mid * i_in_mid) := by
    rw [midpoint_quadratic_diff C_L v_CL1 v_CL0, h_CL_evol, mul_assoc, mul_comm i_in_mid v_CL_mid]
  have dE_CR :
      (C_R * sq v_CR1) / 2 - (C_R * sq v_CR0) / 2 = dt * (v_out_mid * i_CR_mid) := by
    rw [midpoint_quadratic_diff C_R v_CR1 v_CR0, h_v_sh_mid, h_CR_evol, mul_assoc,
        mul_comm i_CR_mid v_out_mid]
  have dE_LL :
      (L_L * sq i_LL1) / 2 - (L_L * sq i_LL0) / 2 = dt * (v_out_mid * i_LL_mid) := by
    rw [midpoint_quadratic_diff L_L i_LL1 i_LL0, h_LL_evol, mul_assoc]
  have dE_all :
      m68_crlhCellEnergy L_R C_L C_R L_L i_LR1 v_CL1 v_CR1 i_LL1 -
        m68_crlhCellEnergy L_R C_L C_R L_L i_LR0 v_CL0 v_CR0 i_LL0 =
      (dt * (v_LR_mid * i_in_mid) + dt * (v_CL_mid * i_in_mid)) +
      (dt * (v_out_mid * i_CR_mid) + dt * (v_out_mid * i_LL_mid)) := by
    unfold m68_crlhCellEnergy
    rw [← sub_add_sub_comm
          ((L_R * sq i_LR1) / 2 + (C_L * sq v_CL1) / 2)
          ((L_R * sq i_LR0) / 2 + (C_L * sq v_CL0) / 2)
          ((C_R * sq v_CR1) / 2 + (L_L * sq i_LL1) / 2)
          ((C_R * sq v_CR0) / 2 + (L_L * sq i_LL0) / 2),
        ← sub_add_sub_comm ((L_R * sq i_LR1) / 2) ((L_R * sq i_LR0) / 2)
          ((C_L * sq v_CL1) / 2) ((C_L * sq v_CL0) / 2),
        ← sub_add_sub_comm ((C_R * sq v_CR1) / 2) ((C_R * sq v_CR0) / 2)
          ((L_L * sq i_LL1) / 2) ((L_L * sq i_LL0) / 2),
        dE_LR, dE_CL, dE_CR, dE_LL]
  rw [dE_all, ← mul_add dt (v_LR_mid * i_in_mid) (v_CL_mid * i_in_mid),
      ← mul_add dt (v_out_mid * i_CR_mid) (v_out_mid * i_LL_mid),
      mul_add dt (R_ser * sq i_in_mid) (G_sh * sq v_out_mid),
      add_add_add_comm,
      ← mul_add dt (v_LR_mid * i_in_mid + v_CL_mid * i_in_mid) (R_ser * sq i_in_mid),
      ← mul_add dt (v_out_mid * i_CR_mid + v_out_mid * i_LL_mid) (G_sh * sq v_out_mid),
      ← mul_add dt]
  apply congrArg (fun z => dt * z)
  have h_ser_sum :
      (v_LR_mid * i_in_mid + v_CL_mid * i_in_mid) + R_ser * sq i_in_mid =
        v_in_mid * i_in_mid - v_out_mid * i_in_mid := by
    unfold sq
    rw [← mul_assoc R_ser i_in_mid i_in_mid, ← add_mul v_LR_mid v_CL_mid i_in_mid,
        ← add_mul (v_LR_mid + v_CL_mid) (R_ser * i_in_mid) i_in_mid,
        ← h_kvl_ser, sub_mul]
  have h_sh_sum :
      (v_out_mid * i_CR_mid + v_out_mid * i_LL_mid) + G_sh * sq v_out_mid =
        v_out_mid * i_in_mid - v_out_mid * i_out_mid := by
    unfold sq
    have hG : G_sh * (v_out_mid * v_out_mid) = v_out_mid * (G_sh * v_out_mid) :=
      calc G_sh * (v_out_mid * v_out_mid)
        _ = (G_sh * v_out_mid) * v_out_mid := (mul_assoc G_sh v_out_mid v_out_mid).symm
        _ = v_out_mid * (G_sh * v_out_mid) := mul_comm (G_sh * v_out_mid) v_out_mid
    rw [hG, ← mul_add v_out_mid i_CR_mid i_LL_mid,
        ← mul_add v_out_mid (i_CR_mid + i_LL_mid) (G_sh * v_out_mid),
        ← h_kcl_sh, mul_sub]
  rw [h_ser_sum, h_sh_sum, sub_add_sub_cancel]

/-- **Flagship Theorem 12 (`invented_rh_lh_zero_phase_interconnect_exact_power_conservation`)**:
    First-principles thermodynamic & relativistic-causality consistency of `CRLH` negative-index cells
    and broadband zero-phase-delay `RH + LH` composite interconnects:
    1. **Exact Discrete Implicit-Midpoint `CRLH` Cell Energy Conservation**: Every passive 4-element
       `CRLH` cell (`L_R, C_L, C_R, L_L ≥ 0`, `E_CRLH ≥ 0`) satisfies exact step energy conservation
       `(E_CRLH_1 - E_CRLH_0) + dt * (R_ser * i_in_mid^2 + G_sh * v_out_mid^2) = dt * (v_in_mid * i_in_mid - v_out_mid * i_out_mid)`
       (collapsing to exact port power balance `E_CRLH_1 - E_CRLH_0 = dt * (P_in - P_out)` when lossless);
    2. **Multi-Cell (`N` Cells) × Multi-Step (`K` Variable-`dt` Steps) Global Interconnect Conservation**:
       Spatial port-flux telescoping across `N` cascaded cells + temporal trajectory telescoping across `K`
       steps gives `(E_net(K) - E_net(0)) + cumTrajectorySum Q_net K = cumTrajectorySum (fun k => dt k * (P_port k 0 - P_port k N)) K`;
    3. **Causal Positive Group Delay Under Zero End-to-End Phase Skew**: Cascading a Right-Handed line
       (`d_RH > 0`, `k_RH > 0`, `v_g_RH > 0`) with a Left-Handed line (`d_LH > 0`, `k_LH < 0`, `v_g_LH > 0`)
       matched for zero total phase lag (`d_RH * k_RH + d_LH * k_LH = 0`) achieves **zero phase skew across
       positive physical length `0 < d_RH + d_LH`** while maintaining **strictly positive causal group delay**
       `0 < d_RH / v_g_RH + d_LH / v_g_LH`! -/
theorem invented_rh_lh_zero_phase_interconnect_exact_power_conservation :
    (∀ {L_R C_L C_R L_L R_ser G_sh dt
        i_LR0 i_LR1 v_CL0 v_CL1 v_CR0 v_CR1 i_LL0 i_LL1
        v_in_mid i_in_mid v_out_mid i_out_mid v_LR_mid i_CR_mid : F},
      (0 : F) ≤ L_R → (0 : F) ≤ C_L → (0 : F) ≤ C_R → (0 : F) ≤ L_L →
      (i_LR1 + i_LR0) / 2 = i_in_mid →
      (v_CR1 + v_CR0) / 2 = v_out_mid →
      L_R * (i_LR1 - i_LR0) = dt * v_LR_mid →
      C_L * (v_CL1 - v_CL0) = dt * i_in_mid →
      C_R * (v_CR1 - v_CR0) = dt * i_CR_mid →
      L_L * (i_LL1 - i_LL0) = dt * v_out_mid →
      v_in_mid - v_out_mid = (v_LR_mid + (v_CL1 + v_CL0) / 2) + R_ser * i_in_mid →
      i_in_mid - i_out_mid = (i_CR_mid + (i_LL1 + i_LL0) / 2) + G_sh * v_out_mid →
      (0 : F) ≤ m68_crlhCellEnergy L_R C_L C_R L_L i_LR1 v_CL1 v_CR1 i_LL1 ∧
      (m68_crlhCellEnergy L_R C_L C_R L_L i_LR1 v_CL1 v_CR1 i_LL1 -
       m68_crlhCellEnergy L_R C_L C_R L_L i_LR0 v_CL0 v_CR0 i_LL0) +
        dt * (R_ser * sq i_in_mid + G_sh * sq v_out_mid) =
        dt * (v_in_mid * i_in_mid - v_out_mid * i_out_mid)) ∧
    (∀ (N K : Nat) (dt : Nat → F)
       (E_cell : Nat → Fin N → F) (q_cell : Nat → Fin N → F) (P_port : Nat → Nat → F),
      (∀ (k : Nat) (m : Fin N),
        (E_cell (k + 1) m - E_cell k m) + q_cell k m =
          dt k * (P_port k m.val - P_port k (m.val + 1))) →
      let E_net := fun k => finSum N (E_cell k)
      let Q_net := fun k => finSum N (q_cell k)
      let W_bnd := fun k => dt k * (P_port k 0 - P_port k N)
      (E_net K - E_net 0) + cumTrajectorySum Q_net K = cumTrajectorySum W_bnd K) ∧
    (∀ {d_RH d_LH k_RH k_LH v_g_RH v_g_LH : F},
      (0 : F) < d_RH → (0 : F) < d_LH →
      (0 : F) < k_RH → k_LH < 0 →
      (0 : F) < v_g_RH → (0 : F) < v_g_LH →
      d_RH * k_RH + d_LH * k_LH = 0 →
      (0 : F) < d_RH + d_LH ∧
      d_RH * k_RH = d_LH * (-k_LH) ∧
      (0 : F) < d_RH / v_g_RH + d_LH / v_g_LH ∧
      (0 : F) < d_RH * k_RH ∧
      d_LH * k_LH < 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro L_R C_L C_R L_L R_ser G_sh dt
          i_LR0 i_LR1 v_CL0 v_CL1 v_CR0 v_CR1 i_LL0 i_LL1
          v_in_mid i_in_mid v_out_mid i_out_mid v_LR_mid i_CR_mid
          hLR hCL hCR hLL hi_ser hv_sh hLR_ev hCL_ev hCR_ev hLL_ev hkvl hkcl
    exact ⟨m68_crlhCellEnergy_nonneg hLR hCL hCR hLL i_LR1 v_CL1 v_CR1 i_LL1,
           m68_crlh_single_cell_midpoint_step_balance
             hi_ser hv_sh hLR_ev hCL_ev hCR_ev hLL_ev hkvl hkcl⟩
  · intro N K dt E_cell q_cell P_port h_cell
    apply simulator_trajectory_conservation K
      (fun k => finSum N (E_cell k))
      (fun k => finSum N (q_cell k))
      (fun k => dt k * (P_port k 0 - P_port k N))
    intro k
    calc (finSum N (E_cell (k + 1)) - finSum N (E_cell k)) + finSum N (q_cell k)
      _ = finSum N (fun m => (E_cell (k + 1) m - E_cell k m) + q_cell k m) := by
          rw [← finSum_sub N (E_cell (k + 1)) (E_cell k), ← finSum_add N]
      _ = finSum N (fun m => dt k * (P_port k m.val - P_port k (m.val + 1))) :=
          finSum_congr (fun m => h_cell k m)
      _ = dt k * finSum N (fun m => P_port k m.val - P_port k (m.val + 1)) :=
          (mul_finSum N (dt k) _).symm
      _ = dt k * (P_port k 0 - P_port k N) := by
          rw [yee2d_finSum_telescope N (P_port k)]
  · intro d_RH d_LH k_RH k_LH v_g_RH v_g_LH
          hd_RH hd_LH hk_RH hk_LH hvg_RH hvg_LH h_zero_phase
    have h_len_pos : (0 : F) < d_RH + d_LH := add_pos hd_RH hd_LH
    have h_cancel_mag : d_RH * k_RH = d_LH * (-k_LH) := by
      have hneg := eq_neg_of_add_eq_zero (add_comm (d_RH * k_RH) (d_LH * k_LH) ▸ h_zero_phase)
      rw [hneg, mul_neg]
    have h_delay_pos : (0 : F) < d_RH / v_g_RH + d_LH / v_g_LH :=
      add_pos (div_pos hd_RH hvg_RH) (div_pos hd_LH hvg_LH)
    have h_rh_phase_pos : (0 : F) < d_RH * k_RH := OrderedField.mul_pos hd_RH hk_RH
    have h_lh_phase_neg : d_LH * k_LH < 0 := by
      have hneg : (0 : F) < -(d_LH * k_LH) := by
        have hm := OrderedField.mul_pos hd_LH (neg_pos_of_neg hk_LH)
        rw [mul_neg] at hm
        exact hm
      have h1 : d_LH * k_LH + 0 < d_LH * k_LH + -(d_LH * k_LH) :=
        OrderedField.add_lt_add_left hneg (d_LH * k_LH)
      rw [add_zero, add_neg_cancel] at h1
      exact h1
    exact ⟨h_len_pos, h_cancel_mag, h_delay_pos, h_rh_phase_pos, h_lh_phase_neg⟩


omit [OrderedField F] in
private theorem m68_nof_neg_neg {K : Type u} [NonOrderedField K] (a : K) : -(-a) = a := by
  have h1 : (-a) + (-(-a)) = NonOrderedField.zero := NonOrderedField.add_neg_cancel (-a)
  have h2 : (-a) + a = NonOrderedField.zero := NonOrderedField.neg_add_cancel a
  have h3 : a + ((-a) + (-(-a))) = a + ((-a) + a) := by rw [h1, h2]
  rw [← NonOrderedField.add_assoc, ← NonOrderedField.add_assoc,
      NonOrderedField.add_neg_cancel, NonOrderedField.zero_add, NonOrderedField.zero_add] at h3
  exact h3

omit [OrderedField F] in
private theorem m68_nof_zero_mul {K : Type u} [NonOrderedField K] (a : K) :
    NonOrderedField.zero * a = NonOrderedField.zero := by
  have h : NonOrderedField.zero * a + NonOrderedField.zero * a =
      NonOrderedField.zero * a + NonOrderedField.zero := by
    rw [← NonOrderedField.right_distrib, NonOrderedField.zero_add, NonOrderedField.add_zero]
  have h2 := congrArg (fun x => (-(NonOrderedField.zero * a)) + x) h
  dsimp only at h2
  rw [← NonOrderedField.add_assoc, ← NonOrderedField.add_assoc,
      NonOrderedField.neg_add_cancel, NonOrderedField.zero_add, NonOrderedField.zero_add] at h2
  exact h2

omit [OrderedField F] in
private theorem m68_nof_neg_mul {K : Type u} [NonOrderedField K] (a b : K) :
    (-a) * b = -(a * b) := by
  have h : a * b + (-a) * b = NonOrderedField.zero := by
    rw [← NonOrderedField.right_distrib, NonOrderedField.add_neg_cancel, m68_nof_zero_mul]
  have h2 : a * b + (-(a * b)) = NonOrderedField.zero := NonOrderedField.add_neg_cancel _
  have h3 := congrArg (fun x => (-(a * b)) + x) (h.trans h2.symm)
  dsimp only at h3
  rw [← NonOrderedField.add_assoc, ← NonOrderedField.add_assoc,
      NonOrderedField.neg_add_cancel, NonOrderedField.zero_add, NonOrderedField.zero_add] at h3
  exact h3

omit [OrderedField F] in
private theorem m68_nof_mul_neg {K : Type u} [NonOrderedField K] (a b : K) :
    a * (-b) = -(a * b) := by
  rw [NonOrderedField.mul_comm, m68_nof_neg_mul, NonOrderedField.mul_comm]

omit [OrderedField F] in
private theorem m68_nof_neg_mul_neg {K : Type u} [NonOrderedField K] (a b : K) :
    (-a) * (-b) = a * b := by
  rw [m68_nof_neg_mul, m68_nof_mul_neg, m68_nof_neg_neg]

omit [OrderedField F] in
/-- Pendry RH * LH = I_2 and SL(2, K) determinant preservation lifted to arbitrary `NonOrderedField K`. -/
theorem m68_pendry_rh_lh_inverse_sl2_nof
    {K : Type u} [NonOrderedField K] (X B : K) :
    let z : K := NonOrderedField.zero
    let o : K := NonOrderedField.one
    let rh : m68_ABCDMatrix K := ⟨o + X * B, X, B, o⟩
    let lh : m68_ABCDMatrix K := ⟨o, -X, -B, o + X * B⟩
    let det (M : m68_ABCDMatrix K) := M.A * M.D - M.B * M.C
    det rh = o ∧ det lh = o ∧
    (⟨rh.A * lh.A + rh.B * lh.C,
      rh.A * lh.B + rh.B * lh.D,
      rh.C * lh.A + rh.D * lh.C,
      rh.C * lh.B + rh.D * lh.D⟩ : m68_ABCDMatrix K) = ⟨o, z, z, o⟩ := by
  dsimp only
  have h_det_rh : (NonOrderedField.one + X * B) * NonOrderedField.one - X * B =
      NonOrderedField.one := by
    rw [NonOrderedField.mul_one, NonOrderedField.sub_def, NonOrderedField.add_assoc,
        NonOrderedField.add_neg_cancel, NonOrderedField.add_zero]
  have h_det_lh : NonOrderedField.one * (NonOrderedField.one + X * B) - (-X) * (-B) =
      NonOrderedField.one := by
    rw [NonOrderedField.one_mul, m68_nof_neg_mul_neg, NonOrderedField.sub_def,
        NonOrderedField.add_assoc, NonOrderedField.add_neg_cancel, NonOrderedField.add_zero]
  have h11 : (NonOrderedField.one + X * B) * NonOrderedField.one + X * (-B) =
      NonOrderedField.one := by
    rw [NonOrderedField.mul_one, m68_nof_mul_neg, NonOrderedField.add_assoc,
        NonOrderedField.add_neg_cancel, NonOrderedField.add_zero]
  have h12 : (NonOrderedField.one + X * B) * (-X) + X * (NonOrderedField.one + X * B) =
      NonOrderedField.zero := by
    rw [m68_nof_mul_neg, NonOrderedField.mul_comm X (NonOrderedField.one + X * B), NonOrderedField.neg_add_cancel]
  have h21 : B * NonOrderedField.one + NonOrderedField.one * (-B) =
      NonOrderedField.zero := by
    rw [NonOrderedField.mul_one, NonOrderedField.one_mul, NonOrderedField.add_neg_cancel]
  have h22 : B * (-X) + NonOrderedField.one * (NonOrderedField.one + X * B) =
      NonOrderedField.one := by
    rw [NonOrderedField.one_mul, m68_nof_mul_neg, NonOrderedField.mul_comm B X,
        NonOrderedField.add_comm (-(X * B)) _, NonOrderedField.add_assoc,
        NonOrderedField.add_neg_cancel, NonOrderedField.add_zero]
  exact ⟨h_det_rh, h_det_lh, by rw [h11, h12, h21, h22]⟩

#print axioms m68_pendry_rh_lh_inverse_sl2_nof

end SubWavelengthMetamaterialNegativeIndexSuperlensModule
