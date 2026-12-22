/-! ## Module 37: Emergent Foster's Reactance Theorem, Stored-Energy Reactance-Slope Lower Bound, & Complex-Free Quadrature Brune Positive-Real Graph Admittance -/

section FosterReactanceAndBrunePositiveRealModule

variable {F : Type u} [OrderedField F]

/-- Single lossless parallel LC tank Foster partial-fraction reactance at real radian frequency `w`:
    `X_k(w) = (2 * alpha * w) / (w_res_sq - w^2)`. -/
def fosterTankReactance (alpha w_res_sq w : F) : F :=
  (2 * alpha * w) / (w_res_sq - sq w)

/-- Canonical `N`-tank Foster partial-fraction driving-point lossless reactance:
    `X(w) = (L0 * w - C0_inv / w) + ∑_{k < N} (2 * alpha_k * w) / (w_res_sq_k - w^2)`. -/
def fosterTotalReactance (N : Nat) (L0 C0_inv : F) (alpha w_res_sq : Fin N → F) (w : F) : F :=
  (L0 * w - C0_inv / w) +
    finSum N (fun k => fosterTankReactance (alpha k) (w_res_sq k) w)

/-- Diagonal (`w1 = w2 = w`) calculus-free Foster reactance slope functional:
    `dX/dw(w) = (L0 + C0_inv / w^2) + ∑_{k < N} (2 * alpha_k * (w_res_sq_k + w^2)) / (w_res_sq_k - w^2)^2`. -/
def fosterReactanceSlope (N : Nat) (L0 C0_inv : F) (alpha w_res_sq : Fin N → F) (w : F) : F :=
  (L0 + C0_inv / sq w) +
    finSum N (fun k => (2 * alpha k * (w_res_sq k + sq w)) / sq (w_res_sq k - sq w))

/-- Cycle-averaged magnetic energy stored across all inverse-inductance branches `Gamma_L e`
    under cosine/sine quadrature branch voltages `(v_c, v_s)` at frequency `w`:
    `W_mag_avg = ∑_{e < E} ((Gamma_L e / w^2) * (v_c(e)^2 + v_s(e)^2)) / 4`. -/
def bruneQuadratureAvgMagEnergy {E : Nat} (Gamma_L v_c v_s : Fin E → F) (w : F) : F :=
  finSum E (fun e => ((Gamma_L e / sq w) * (sq (v_c e) + sq (v_s e))) / 4)

/-- Cycle-averaged electric energy stored across all capacitive branches `C_e e`
    under cosine/sine quadrature branch voltages `(v_c, v_s)`:
    `W_elec_avg = ∑_{e < E} (C_e e * (v_c(e)^2 + v_s(e)^2)) / 4`. -/
def bruneQuadratureAvgElecEnergy {E : Nat} (C_e v_c v_s : Fin E → F) : F :=
  finSum E (fun e => (C_e e * (sq (v_c e) + sq (v_s e))) / 4)

/-- Helper (`m37_two_mul`): `(2 : F) * a = a + a`. -/
private theorem m37_two_mul (a : F) : (2 : F) * a = a + a := by
  show (1 + 1) * a = a + a
  rw [add_mul, one_mul]

/-- Helper (`m37_two_mul_two`): `(2 : F) * 2 = 4`. -/
private theorem m37_two_mul_two : (2 : F) * 2 = 4 := by
  show (2 : F) * (1 + 1) = (1 + 1) + (1 + 1)
  rw [mul_add, mul_one]
  rfl

/-- Helper (`m37_inv_mul`): `inv (a * b) = inv a * inv b` for `a ≠ 0`, `b ≠ 0`. -/
private theorem m37_inv_mul {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    inv (a * b) = inv a * inv b := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  apply eq_of_mul_right_cancel hab
  calc inv (a * b) * (a * b)
    _ = 1 := inv_mul_cancel hab
    _ = 1 * 1 := (mul_one 1).symm
    _ = (inv a * a) * (inv b * b) := by rw [inv_mul_cancel ha, inv_mul_cancel hb]
    _ = (inv a * inv b) * (a * b) := mul_mul_mul_comm (inv a) a (inv b) b

/-- Helper (`m37_add_div`): `a / c + b / c = (a + b) / c`. -/
private theorem m37_add_div (a b c : F) : a / c + b / c = (a + b) / c := by
  rw [div_eq_mul_inv a c, div_eq_mul_inv b c, ← add_mul, ← div_eq_mul_inv]

/-- Helper (`m37_sub_div`): `a / c - b / c = (a - b) / c`. -/
private theorem m37_sub_div (a b c : F) : a / c - b / c = (a - b) / c := by
  rw [div_eq_mul_inv a c, div_eq_mul_inv b c, ← sub_mul, ← div_eq_mul_inv]

/-- Helper (`m37_finSum_div`): `(∑_i f i) / c = ∑_i (f i / c)`. -/
theorem m37_finSum_div : ∀ (n : Nat) (f : Fin n → F) (c : F),
    finSum n f / c = finSum n (fun i => f i / c)
  | 0, _, c => by
    show (0 : F) / c = 0
    rw [div_eq_mul_inv, zero_mul]
  | n + 1, f, c => by
    show (finSum n (fun i => f (castSuccFin i)) + f (lastFin n)) / c =
         finSum n (fun i => f (castSuccFin i) / c) + f (lastFin n) / c
    rw [← m37_add_div, m37_finSum_div n]

/-- Helper (`m37_div_mul_div`): `(a / b) * (c / d) = (a * c) / (b * d)` for `b ≠ 0`, `d ≠ 0`. -/
private theorem m37_div_mul_div (a b c d : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  rw [div_eq_mul_inv a b, div_eq_mul_inv c d,
      mul_mul_mul_comm a (inv b) c (inv d), ← m37_inv_mul hb hd, ← div_eq_mul_inv]

/-- Helper (`m37_div_self`): `a / a = 1` for `a ≠ 0`. -/
private theorem m37_div_self {a : F} (ha : a ≠ 0) : a / a = 1 := by
  rw [div_eq_mul_inv, mul_inv_cancel ha]

/-- Helper (`m37_div_nonneg`): `0 ≤ a / b` for `0 ≤ a` and `0 < b`. -/
private theorem m37_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) :
    (0 : F) ≤ a / b := by
  rw [div_eq_mul_inv]
  exact mul_nonneg ha (le_of_lt (inv_pos hb))

/-- Helper (`m37_ne_zero_of_mul_pos`): `0 < a * b` forces both `a ≠ 0` and `b ≠ 0`. -/
theorem m37_ne_zero_of_mul_pos {a b : F} (h : (0 : F) < a * b) : a ≠ 0 ∧ b ≠ 0 := by
  refine ⟨?_, ?_⟩
  · intro ha
    rw [ha, zero_mul] at h
    exact OrderedField.lt_irrefl 0 h
  · intro hb
    rw [hb, mul_zero] at h
    exact OrderedField.lt_irrefl 0 h

/-- Helper (`m37_sub_sub_eq_sub_add_sub`): `(a - d) - (b - c) = (a - b) + (c - d)`. -/
private theorem m37_sub_sub_eq_sub_add_sub (a d b c : F) :
    (a - d) - (b - c) = (a - b) + (c - d) := by
  calc (a - d) - (b - c)
    _ = (a + (-d)) + (-(b + (-c))) := by
        rw [sub_eq_add_neg (a - d) (b - c), sub_eq_add_neg a d, sub_eq_add_neg b c]
    _ = (a + (-d)) + ((-b) + c) := by rw [neg_add, neg_neg]
    _ = (a + (-b)) + ((-d) + c) := add_add_add_comm a (-d) (-b) c
    _ = (a - b) + (c - d) := by
        rw [add_comm (-d) c, ← sub_eq_add_neg a b, ← sub_eq_add_neg c d]

/-- Helper (`m37_sum_add_diff`): `(a + b) + (a - b) = 2 * a`. -/
private theorem m37_sum_add_diff (a b : F) : (a + b) + (a - b) = 2 * a := by
  calc (a + b) + (a - b)
    _ = (a + b) + (a + (-b)) := by rw [sub_eq_add_neg]
    _ = (a + a) + (b + (-b)) := add_add_add_comm a b a (-b)
    _ = (a + a) + 0 := by rw [add_neg_cancel]
    _ = a + a := add_zero (a + a)
    _ = 2 * a := (m37_two_mul a).symm

/-- Helper (`m37_sum_sub_diff`): `(a + b) - (a - b) = 2 * b`. -/
private theorem m37_sum_sub_diff (a b : F) : (a + b) - (a - b) = 2 * b := by
  calc (a + b) - (a - b)
    _ = (a + b) + (-(a + (-b))) := by rw [sub_eq_add_neg, sub_eq_add_neg]
    _ = (a + b) + ((-a) + b) := by rw [neg_add, neg_neg]
    _ = (a + (-a)) + (b + b) := add_add_add_comm a b (-a) b
    _ = 0 + (b + b) := by rw [add_neg_cancel]
    _ = b + b := zero_add (b + b)
    _ = 2 * b := (m37_two_mul b).symm

/-- Helper (`m37_foster_series_secant_diff`): Exact secant difference for the series `(L0 * w - C0_inv / w)` branch. -/
theorem m37_foster_series_secant_diff
    (L0 C0_inv : F) {w1 w2 : F} (hw1 : w1 ≠ 0) (hw2 : w2 ≠ 0) :
    (L0 * w2 - C0_inv / w2) - (L0 * w1 - C0_inv / w1) =
      (w2 - w1) * (L0 + C0_inv / (w1 * w2)) := by
  have hw12 : w1 * w2 ≠ 0 := mul_ne_zero hw1 hw2
  have h_cap : C0_inv / w1 - C0_inv / w2 = (w2 - w1) * (C0_inv / (w1 * w2)) := by
    apply eq_of_mul_right_cancel hw12
    have h_lhs : (C0_inv / w1 - C0_inv / w2) * (w1 * w2) = (w2 - w1) * C0_inv := by
      calc (C0_inv / w1 - C0_inv / w2) * (w1 * w2)
        _ = (C0_inv / w1) * (w1 * w2) - (C0_inv / w2) * (w1 * w2) := sub_mul _ _ _
        _ = ((C0_inv / w1) * w1) * w2 - ((C0_inv / w2) * w2) * w1 := by
            rw [← mul_assoc (C0_inv / w1) w1 w2,
                mul_comm w1 w2, ← mul_assoc (C0_inv / w2) w2 w1]
        _ = C0_inv * w2 - C0_inv * w1 := by
            rw [div_mul_cancel _ hw1, div_mul_cancel _ hw2]
        _ = w2 * C0_inv - w1 * C0_inv := by
            rw [mul_comm C0_inv w2, mul_comm C0_inv w1]
        _ = (w2 - w1) * C0_inv := (sub_mul w2 w1 C0_inv).symm
    have h_rhs : ((w2 - w1) * (C0_inv / (w1 * w2))) * (w1 * w2) = (w2 - w1) * C0_inv := by
      rw [mul_assoc (w2 - w1) (C0_inv / (w1 * w2)) (w1 * w2), div_mul_cancel _ hw12]
    exact h_lhs.trans h_rhs.symm
  have h_ind : L0 * w2 - L0 * w1 = (w2 - w1) * L0 := by
    rw [mul_comm L0 w2, mul_comm L0 w1, ← sub_mul]
  calc (L0 * w2 - C0_inv / w2) - (L0 * w1 - C0_inv / w1)
    _ = (L0 * w2 - L0 * w1) + (C0_inv / w1 - C0_inv / w2) :=
        m37_sub_sub_eq_sub_add_sub _ _ _ _
    _ = (w2 - w1) * L0 + (w2 - w1) * (C0_inv / (w1 * w2)) := by rw [h_ind, h_cap]
    _ = (w2 - w1) * (L0 + C0_inv / (w1 * w2)) := (mul_add (w2 - w1) L0 _).symm

/-- Helper (`m37_foster_tank_secant_diff`): Exact secant difference for a single Foster parallel LC tank. -/
theorem m37_foster_tank_secant_diff
    (alpha w_res_sq : F) {w1 w2 : F}
    (hp1 : w_res_sq - sq w1 ≠ 0) (hp2 : w_res_sq - sq w2 ≠ 0) :
    fosterTankReactance alpha w_res_sq w2 - fosterTankReactance alpha w_res_sq w1 =
      (w2 - w1) * ((2 * alpha * (w_res_sq + w1 * w2)) /
        ((w_res_sq - sq w1) * (w_res_sq - sq w2))) := by
  unfold fosterTankReactance
  let D1 := w_res_sq - sq w1
  let D2 := w_res_sq - sq w2
  have hD : D1 * D2 ≠ 0 := mul_ne_zero hp1 hp2
  apply eq_of_mul_right_cancel hD
  have hw12 : w1 * sq w2 = w2 * (w1 * w2) := by
    unfold sq
    rw [← mul_assoc w1 w2 w2, mul_comm (w1 * w2) w2]
  have hw21 : w2 * sq w1 = w1 * (w1 * w2) := by
    unfold sq
    rw [mul_comm w2 (w1 * w1), mul_assoc w1 w1 w2]
  have h_core : w2 * D1 - w1 * D2 = (w2 - w1) * (w_res_sq + w1 * w2) := by
    calc w2 * (w_res_sq - sq w1) - w1 * (w_res_sq - sq w2)
      _ = (w2 * w_res_sq - w2 * sq w1) - (w1 * w_res_sq - w1 * sq w2) := by
          rw [mul_sub, mul_sub]
      _ = (w2 * w_res_sq - w1 * w_res_sq) + (w1 * sq w2 - w2 * sq w1) :=
          m37_sub_sub_eq_sub_add_sub _ _ _ _
      _ = (w2 - w1) * w_res_sq + (w2 * (w1 * w2) - w1 * (w1 * w2)) := by
          rw [← sub_mul w2 w1 w_res_sq, hw12, hw21]
      _ = (w2 - w1) * w_res_sq + (w2 - w1) * (w1 * w2) := by
          rw [← sub_mul w2 w1 (w1 * w2)]
      _ = (w2 - w1) * (w_res_sq + w1 * w2) := (mul_add (w2 - w1) w_res_sq (w1 * w2)).symm
  have h_lhs :
      ((2 * alpha * w2) / D2 - (2 * alpha * w1) / D1) * (D1 * D2) =
        (2 * alpha) * ((w2 - w1) * (w_res_sq + w1 * w2)) := by
    calc ((2 * alpha * w2) / D2 - (2 * alpha * w1) / D1) * (D1 * D2)
      _ = ((2 * alpha * w2) / D2) * (D1 * D2) - ((2 * alpha * w1) / D1) * (D1 * D2) :=
          sub_mul _ _ _
      _ = (((2 * alpha * w2) / D2) * D2) * D1 - (((2 * alpha * w1) / D1) * D1) * D2 := by
          rw [mul_comm D1 D2, ← mul_assoc ((2 * alpha * w2) / D2) D2 D1,
              mul_comm D2 D1, ← mul_assoc ((2 * alpha * w1) / D1) D1 D2]
      _ = (2 * alpha * w2) * D1 - (2 * alpha * w1) * D2 := by
          rw [div_mul_cancel _ hp2, div_mul_cancel _ hp1]
      _ = (2 * alpha) * (w2 * D1) - (2 * alpha) * (w1 * D2) := by
          rw [mul_assoc (2 * alpha) w2 D1, mul_assoc (2 * alpha) w1 D2]
      _ = (2 * alpha) * (w2 * D1 - w1 * D2) := (mul_sub (2 * alpha) _ _).symm
      _ = (2 * alpha) * ((w2 - w1) * (w_res_sq + w1 * w2)) := by rw [h_core]
  have h_rhs :
      ((w2 - w1) * ((2 * alpha * (w_res_sq + w1 * w2)) / (D1 * D2))) * (D1 * D2) =
        (2 * alpha) * ((w2 - w1) * (w_res_sq + w1 * w2)) := by
    calc ((w2 - w1) * ((2 * alpha * (w_res_sq + w1 * w2)) / (D1 * D2))) * (D1 * D2)
      _ = (w2 - w1) * (((2 * alpha * (w_res_sq + w1 * w2)) / (D1 * D2)) * (D1 * D2)) :=
          mul_assoc _ _ (D1 * D2)
      _ = (w2 - w1) * ((2 * alpha) * (w_res_sq + w1 * w2)) := by
          rw [div_mul_cancel _ hD]
      _ = (2 * alpha) * ((w2 - w1) * (w_res_sq + w1 * w2)) := by
          rw [← mul_assoc (w2 - w1) (2 * alpha) (w_res_sq + w1 * w2),
              mul_comm (w2 - w1) (2 * alpha),
              mul_assoc (2 * alpha) (w2 - w1) (w_res_sq + w1 * w2)]
  exact h_lhs.trans h_rhs.symm

/-- **Theorem 37.1 (`emergent_foster_secant_slope_identity`)**:
    **Exact Calculus-Free Foster Secant-Slope Identity**:
    For ANY non-zero frequencies `w1 ≠ 0`, `w2 ≠ 0` and pole-free tanks (`w_res_sq k - sq w1 ≠ 0`,
    `w_res_sq k - sq w2 ≠ 0`) over any `OrderedField F`, the finite difference of the `N`-tank
    Foster lossless reactance factors identically into `(w2 - w1)` times a symmetric rational sum:
      `X(w2) - X(w1) = (w2 - w1) * ((L0 + C0_inv / (w1 * w2)) + ∑_k (2 * alpha_k * (w_res_sq_k + w1 * w2)) / ((w_res_sq_k - w1^2) * (w_res_sq_k - w2^2)))`. -/
theorem emergent_foster_secant_slope_identity
    (N : Nat) (L0 C0_inv : F) (alpha w_res_sq : Fin N → F) {w1 w2 : F}
    (hw1 : w1 ≠ 0) (hw2 : w2 ≠ 0)
    (hp1 : ∀ k : Fin N, w_res_sq k - sq w1 ≠ 0)
    (hp2 : ∀ k : Fin N, w_res_sq k - sq w2 ≠ 0) :
    fosterTotalReactance N L0 C0_inv alpha w_res_sq w2 -
      fosterTotalReactance N L0 C0_inv alpha w_res_sq w1 =
    (w2 - w1) * ((L0 + C0_inv / (w1 * w2)) +
      finSum N (fun k =>
        (2 * alpha k * (w_res_sq k + w1 * w2)) /
          ((w_res_sq k - sq w1) * (w_res_sq k - sq w2)))) := by
  unfold fosterTotalReactance
  have h_tanks :
      finSum N (fun k => fosterTankReactance (alpha k) (w_res_sq k) w2) -
        finSum N (fun k => fosterTankReactance (alpha k) (w_res_sq k) w1) =
      (w2 - w1) * finSum N (fun k =>
        (2 * alpha k * (w_res_sq k + w1 * w2)) /
          ((w_res_sq k - sq w1) * (w_res_sq k - sq w2))) := by
    calc finSum N (fun k => fosterTankReactance (alpha k) (w_res_sq k) w2) -
           finSum N (fun k => fosterTankReactance (alpha k) (w_res_sq k) w1)
      _ = finSum N (fun k =>
            fosterTankReactance (alpha k) (w_res_sq k) w2 -
              fosterTankReactance (alpha k) (w_res_sq k) w1) :=
          (finSum_sub N _ _).symm
      _ = finSum N (fun k =>
            (w2 - w1) * ((2 * alpha k * (w_res_sq k + w1 * w2)) /
              ((w_res_sq k - sq w1) * (w_res_sq k - sq w2)))) :=
          finSum_congr (fun k => m37_foster_tank_secant_diff (alpha k) (w_res_sq k) (hp1 k) (hp2 k))
      _ = (w2 - w1) * finSum N (fun k =>
            (2 * alpha k * (w_res_sq k + w1 * w2)) /
              ((w_res_sq k - sq w1) * (w_res_sq k - sq w2))) :=
          (mul_finSum N (w2 - w1) _).symm
  calc ((L0 * w2 - C0_inv / w2) +
          finSum N (fun k => fosterTankReactance (alpha k) (w_res_sq k) w2)) -
         ((L0 * w1 - C0_inv / w1) +
          finSum N (fun k => fosterTankReactance (alpha k) (w_res_sq k) w1))
    _ = ((L0 * w2 - C0_inv / w2) - (L0 * w1 - C0_inv / w1)) +
        (finSum N (fun k => fosterTankReactance (alpha k) (w_res_sq k) w2) -
          finSum N (fun k => fosterTankReactance (alpha k) (w_res_sq k) w1)) :=
        (sub_add_sub_comm _ _ _ _).symm
    _ = (w2 - w1) * (L0 + C0_inv / (w1 * w2)) +
        (w2 - w1) * finSum N (fun k =>
          (2 * alpha k * (w_res_sq k + w1 * w2)) /
            ((w_res_sq k - sq w1) * (w_res_sq k - sq w2))) := by
        rw [m37_foster_series_secant_diff L0 C0_inv hw1 hw2, h_tanks]
    _ = (w2 - w1) * ((L0 + C0_inv / (w1 * w2)) +
          finSum N (fun k =>
            (2 * alpha k * (w_res_sq k + w1 * w2)) /
              ((w_res_sq k - sq w1) * (w_res_sq k - sq w2)))) :=
        (mul_add (w2 - w1) _ _).symm

/-- **Theorem 37.2 (`emergent_foster_reactance_strict_increasing`)**:
    **Foster's 1924 Reactance Theorem (Purely Algebraic over `OrderedField F`)**:
    On ANY pole-free positive frequency interval (`0 < w1`, `w1 < w2`, and for every tank `k`,
    `0 < (w_res_sq k - sq w1) * (w_res_sq k - sq w2)`), any passive non-trivial Foster lossless
    reactance (`0 ≤ L0`, `0 ≤ C0_inv`, `∀ k, 0 ≤ alpha k`, `∀ k, 0 < w_res_sq k`, and
    `0 < L0 ∨ 0 < C0_inv ∨ ∃ k0, 0 < alpha k0`) is **strictly monotonically increasing**:
      `fosterTotalReactance N L0 C0_inv alpha w_res_sq w1 < fosterTotalReactance N L0 C0_inv alpha w_res_sq w2`! -/
theorem emergent_foster_reactance_strict_increasing
    (N : Nat) (L0 C0_inv : F) (alpha w_res_sq : Fin N → F) {w1 w2 : F}
    (hw1 : (0 : F) < w1)
    (h12 : w1 < w2)
    (hpole : ∀ k : Fin N, (0 : F) < (w_res_sq k - sq w1) * (w_res_sq k - sq w2))
    (hL0 : (0 : F) ≤ L0)
    (hC0 : (0 : F) ≤ C0_inv)
    (halpha : ∀ k : Fin N, (0 : F) ≤ alpha k)
    (hw_res : ∀ k : Fin N, (0 : F) < w_res_sq k)
    (h_active : (0 : F) < L0 ∨ (0 : F) < C0_inv ∨ ∃ k0 : Fin N, (0 : F) < alpha k0) :
    fosterTotalReactance N L0 C0_inv alpha w_res_sq w1 <
      fosterTotalReactance N L0 C0_inv alpha w_res_sq w2 := by
  have hw2 : (0 : F) < w2 := OrderedField.lt_trans hw1 h12
  have hw1_ne : w1 ≠ 0 := ne_of_gt hw1
  have hw2_ne : w2 ≠ 0 := ne_of_gt hw2
  have hw12_pos : (0 : F) < w1 * w2 := OrderedField.mul_pos hw1 hw2
  have hp1 : ∀ k : Fin N, w_res_sq k - sq w1 ≠ 0 :=
    fun k => (m37_ne_zero_of_mul_pos (hpole k)).1
  have hp2 : ∀ k : Fin N, w_res_sq k - sq w2 ≠ 0 :=
    fun k => (m37_ne_zero_of_mul_pos (hpole k)).2
  apply lt_of_sub_pos
  rw [emergent_foster_secant_slope_identity N L0 C0_inv alpha w_res_sq hw1_ne hw2_ne hp1 hp2]
  apply OrderedField.mul_pos (sub_pos_of_lt h12)
  have hC_nn : (0 : F) ≤ C0_inv / (w1 * w2) := m37_div_nonneg hC0 hw12_pos
  have h_series_nn : (0 : F) ≤ L0 + C0_inv / (w1 * w2) := add_nonneg hL0 hC_nn
  let tankTerm : Fin N → F := fun k =>
    (2 * alpha k * (w_res_sq k + w1 * w2)) /
      ((w_res_sq k - sq w1) * (w_res_sq k - sq w2))
  have h_tank_nn : ∀ k : Fin N, (0 : F) ≤ tankTerm k := by
    intro k
    have h2a_nn : (0 : F) ≤ 2 * alpha k := mul_nonneg (le_of_lt two_pos) (halpha k)
    have hfreq_pos : (0 : F) < w_res_sq k + w1 * w2 := add_pos (hw_res k) hw12_pos
    exact m37_div_nonneg (mul_nonneg h2a_nn (le_of_lt hfreq_pos)) (hpole k)
  have h_sum_nn : (0 : F) ≤ finSum N tankTerm := finSum_nonneg N tankTerm h_tank_nn
  cases h_active with
  | inl hL_pos =>
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hL_pos hC_nn) h_sum_nn
  | inr h_rest =>
    cases h_rest with
    | inl hC_pos =>
      exact add_pos_of_pos_of_nonneg
        (add_pos_of_nonneg_of_pos hL0 (div_pos hC_pos hw12_pos)) h_sum_nn
    | inr h_tank_act =>
      cases h_tank_act with
      | intro k0 hk0 =>
        have hk0_pos : (0 : F) < tankTerm k0 := by
          have h2a_pos : (0 : F) < 2 * alpha k0 := OrderedField.mul_pos two_pos hk0
          have hfreq_pos : (0 : F) < w_res_sq k0 + w1 * w2 := add_pos (hw_res k0) hw12_pos
          exact div_pos (OrderedField.mul_pos h2a_pos hfreq_pos) (hpole k0)
        exact add_pos_of_nonneg_of_pos h_series_nn
          (finSum_pos_of_pos_at N tankTerm h_tank_nn k0 hk0_pos)

/-- Helper (`m37_sq_lt_sq`): `0 < a` and `a < b` imply `sq a < sq b`. -/
private theorem m37_sq_lt_sq {a b : F} (ha : (0 : F) < a) (hab : a < b) : sq a < sq b := by
  unfold sq
  have hb : (0 : F) < b := OrderedField.lt_trans ha hab
  exact OrderedField.lt_trans
    (mul_lt_mul_of_pos_left hab ha)
    (mul_lt_mul_of_pos_right hab hb)

/-- Helper (`m37_between_of_mul_sub_nonpos`): If `x < y`, `(p - x) * (p - y) ≤ 0`, `p - x ≠ 0`,
    and `p - y ≠ 0`, then `p` lies strictly between `x` and `y` (`x < p ∧ p < y`). -/
theorem m37_between_of_mul_sub_nonpos {p x y : F}
    (hxy : x < y)
    (hprod : (p - x) * (p - y) ≤ 0)
    (hpx : p - x ≠ 0)
    (hpy : p - y ≠ 0) :
    x < p ∧ p < y := by
  have hnot_pos : ¬ ((0 : F) < (p - x) * (p - y)) := hyst_not_lt_iff_le.mpr hprod
  refine ⟨?_, ?_⟩
  · cases OrderedField.lt_trichotomy x p with
    | inl hlt => exact hlt
    | inr hrest =>
      cases hrest with
      | inl heq => exact False.elim (hpx (sub_eq_zero_iff.mpr heq.symm))
      | inr hgt =>
        have hpy_lt : p < y := OrderedField.lt_trans hgt hxy
        have h1 : (0 : F) < -(p - x) := by
          rw [neg_sub]
          exact sub_pos_of_lt hgt
        have h2 : (0 : F) < -(p - y) := by
          rw [neg_sub]
          exact sub_pos_of_lt hpy_lt
        have hm : (0 : F) < (-(p - x)) * (-(p - y)) := OrderedField.mul_pos h1 h2
        rw [neg_mul_neg] at hm
        exact False.elim (hnot_pos hm)
  · cases OrderedField.lt_trichotomy p y with
    | inl hlt => exact hlt
    | inr hrest =>
      cases hrest with
      | inl heq => exact False.elim (hpy (sub_eq_zero_iff.mpr heq))
      | inr hgt =>
        have hxp_lt : x < p := OrderedField.lt_trans hxy hgt
        have hm : (0 : F) < (p - x) * (p - y) :=
          OrderedField.mul_pos (sub_pos_of_lt hxp_lt) (sub_pos_of_lt hgt)
        exact False.elim (hnot_pos hm)

/-- Helper (`m37_fin_all_pos_or_exists_nonpos`): Purely constructive `Fin n` dichotomy using
    `OrderedField.lt_trichotomy` (zero `Classical.choice`, zero `DecidableRel`). -/
theorem m37_fin_all_pos_or_exists_nonpos :
    ∀ (n : Nat) (f : Fin n → F),
      (∀ k : Fin n, (0 : F) < f k) ∨ (∃ k0 : Fin n, f k0 ≤ 0)
  | 0, _ => Or.inl (fun k => False.elim (by cases k.isLt))
  | n + 1, f => by
    cases m37_fin_all_pos_or_exists_nonpos n (fun i => f (castSuccFin i)) with
    | inr hex =>
      cases hex with
      | intro w hw => exact Or.inr ⟨castSuccFin w, hw⟩
    | inl hall =>
      cases OrderedField.lt_trichotomy 0 (f (lastFin n)) with
      | inl hpos =>
        apply Or.inl
        intro k
        cases lt_or_eq_of_lt_succ k.isLt with
        | inl hlt =>
          let w : Fin n := ⟨k.val, hlt⟩
          have hk : k = castSuccFin w := fin_eq_of_val_eq rfl
          rw [hk]
          exact hall w
        | inr heq =>
          have hk : k = lastFin n := fin_eq_of_val_eq heq
          rw [hk]
          exact hpos
      | inr hrest =>
        cases hrest with
        | inl heq =>
          apply Or.inr
          refine ⟨lastFin n, ?_⟩
          rw [← heq]
          exact le_refl 0
        | inr hneg =>
          exact Or.inr ⟨lastFin n, le_of_lt hneg⟩

/-- **Theorem 37.3 (`emergent_foster_pole_zero_alternation`)**:
    **Constructive Foster Pole-Zero Uniqueness & Strict Interleaving Theorem**:
    For any passive non-trivial Foster lossless reactance (`0 ≤ L0`, `0 ≤ C0_inv`,
    `∀ k, 0 ≤ alpha k`, `∀ k, 0 < w_res_sq k`, `0 < L0 ∨ 0 < C0_inv ∨ ∃ k0, 0 < alpha k0`):
    1. **At Most One Zero Between Poles**: On any pole-free positive interval
       (`∀ k, 0 < (w_res_sq k - sq z1) * (w_res_sq k - sq z2)`), `X(z1) = 0` and `X(z2) = 0`
       (`0 < z1`, `0 < z2`) imply `z1 = z2`.
    2. **Strict Resonant Pole Between Any Two Positive Zeros**: Between ANY two distinct positive
       zeros `0 < z1 < z2` (`X(z1) = 0`, `X(z2) = 0`, away from poles `w_res_sq k - sq z1 ≠ 0`,
       `w_res_sq k - sq z2 ≠ 0`), there constructively exists a resonant tank `k0 : Fin N`
       strictly separating the two zeros: `sq z1 < w_res_sq k0 ∧ w_res_sq k0 < sq z2`! -/
theorem emergent_foster_pole_zero_alternation
    (N : Nat) (L0 C0_inv : F) (alpha w_res_sq : Fin N → F)
    (hL0 : (0 : F) ≤ L0)
    (hC0 : (0 : F) ≤ C0_inv)
    (halpha : ∀ k : Fin N, (0 : F) ≤ alpha k)
    (hw_res : ∀ k : Fin N, (0 : F) < w_res_sq k)
    (h_active : (0 : F) < L0 ∨ (0 : F) < C0_inv ∨ ∃ k0 : Fin N, (0 : F) < alpha k0) :
    (∀ z1 z2 : F,
      (0 : F) < z1 → (0 : F) < z2 →
      (∀ k : Fin N, (0 : F) < (w_res_sq k - sq z1) * (w_res_sq k - sq z2)) →
      fosterTotalReactance N L0 C0_inv alpha w_res_sq z1 = 0 →
      fosterTotalReactance N L0 C0_inv alpha w_res_sq z2 = 0 →
      z1 = z2) ∧
    (∀ z1 z2 : F,
      (0 : F) < z1 → z1 < z2 →
      (∀ k : Fin N, w_res_sq k - sq z1 ≠ 0) →
      (∀ k : Fin N, w_res_sq k - sq z2 ≠ 0) →
      fosterTotalReactance N L0 C0_inv alpha w_res_sq z1 = 0 →
      fosterTotalReactance N L0 C0_inv alpha w_res_sq z2 = 0 →
      ∃ k0 : Fin N, sq z1 < w_res_sq k0 ∧ w_res_sq k0 < sq z2) := by
  refine ⟨?_, ?_⟩
  · intro z1 z2 hz1 hz2 hpole hXz1 hXz2
    cases OrderedField.lt_trichotomy z1 z2 with
    | inl h12 =>
      have hlt := emergent_foster_reactance_strict_increasing
        N L0 C0_inv alpha w_res_sq hz1 h12 hpole hL0 hC0 halpha hw_res h_active
      rw [hXz1, hXz2] at hlt
      exact False.elim (OrderedField.lt_irrefl 0 hlt)
    | inr hrest =>
      cases hrest with
      | inl heq => exact heq
      | inr h21 =>
        have hpole_symm : ∀ k : Fin N, (0 : F) < (w_res_sq k - sq z2) * (w_res_sq k - sq z1) := by
          intro k
          rw [mul_comm]
          exact hpole k
        have hlt := emergent_foster_reactance_strict_increasing
          N L0 C0_inv alpha w_res_sq hz2 h21 hpole_symm hL0 hC0 halpha hw_res h_active
        rw [hXz2, hXz1] at hlt
        exact False.elim (OrderedField.lt_irrefl 0 hlt)
  · intro z1 z2 hz1 h12 hp1 hp2 hXz1 hXz2
    cases m37_fin_all_pos_or_exists_nonpos N
        (fun k => (w_res_sq k - sq z1) * (w_res_sq k - sq z2)) with
    | inl hall_pos =>
      have hlt := emergent_foster_reactance_strict_increasing
        N L0 C0_inv alpha w_res_sq hz1 h12 hall_pos hL0 hC0 halpha hw_res h_active
      rw [hXz1, hXz2] at hlt
      exact False.elim (OrderedField.lt_irrefl 0 hlt)
    | inr hex_nonpos =>
      cases hex_nonpos with
      | intro k0 hk0_np =>
        exact ⟨k0, m37_between_of_mul_sub_nonpos (m37_sq_lt_sq hz1 h12) hk0_np (hp1 k0) (hp2 k0)⟩

/-- Helper (`m37_foster_series_div_freq`): `(L0 * w - C0_inv / w) / w = L0 - C0_inv / sq w` for `w ≠ 0`. -/
theorem m37_foster_series_div_freq (L0 C0_inv : F) {w : F} (hw : w ≠ 0) :
    (L0 * w - C0_inv / w) / w = L0 - C0_inv / sq w := by
  have h_cap : (C0_inv / w) / w = C0_inv / sq w := by
    unfold sq
    rw [div_eq_mul_inv C0_inv w, div_eq_mul_inv _ w,
        mul_assoc C0_inv (inv w) (inv w), ← m37_inv_mul hw hw, ← div_eq_mul_inv]
  rw [← m37_sub_div, mul_div_cancel_right L0 hw, h_cap]

/-- Helper (`m37_foster_tank_div_freq`): `fosterTankReactance alpha w_res_sq w / w =
    (2 * alpha * (w_res_sq - sq w)) / sq (w_res_sq - sq w)` for `w ≠ 0` and `w_res_sq - sq w ≠ 0`. -/
theorem m37_foster_tank_div_freq (alpha w_res_sq : F) {w : F}
    (hw : w ≠ 0) (hp : w_res_sq - sq w ≠ 0) :
    fosterTankReactance alpha w_res_sq w / w =
      (2 * alpha * (w_res_sq - sq w)) / sq (w_res_sq - sq w) := by
  unfold fosterTankReactance
  let D := w_res_sq - sq w
  have hsqD : sq D ≠ 0 := mul_ne_zero hp hp
  have hdenom : w * sq D ≠ 0 := mul_ne_zero hw hsqD
  apply eq_of_mul_right_cancel hdenom
  have h_lhs : (((2 * alpha * w) / D) / w) * (w * sq D) = (2 * alpha * w) * D := by
    calc (((2 * alpha * w) / D) / w) * (w * sq D)
      _ = ((((2 * alpha * w) / D) / w) * w) * (D * D) := by
          unfold sq
          rw [← mul_assoc (((2 * alpha * w) / D) / w) w (D * D)]
      _ = (((2 * alpha * w) / D) * D) * D := by
          rw [div_mul_cancel _ hw, ← mul_assoc ((2 * alpha * w) / D) D D]
      _ = (2 * alpha * w) * D := by rw [div_mul_cancel _ hp]
  have h_rhs : ((2 * alpha * D) / sq D) * (w * sq D) = (2 * alpha * w) * D := by
    calc ((2 * alpha * D) / sq D) * (w * sq D)
      _ = (((2 * alpha * D) / sq D) * sq D) * w := by
          rw [mul_comm w (sq D), ← mul_assoc ((2 * alpha * D) / sq D) (sq D) w]
      _ = (2 * alpha * D) * w := by rw [div_mul_cancel _ hsqD]
      _ = (2 * alpha * w) * D := by
          rw [mul_assoc (2 * alpha) D w, mul_comm D w, ← mul_assoc (2 * alpha) w D]
  exact h_lhs.trans h_rhs.symm

/-- **Theorem 37.4 (`emergent_foster_slope_exceeds_abs_secant`)**:
    **Out-of-the-Blue Stronger Stored-Energy Reactance-Slope Theorem (`|X(w) / w| ≤ dX/dw`)**:
    Evaluating the diagonal slope functional at `w1 = w2 = w > 0`,
      `dX_dw := (L0 + C0_inv / sq w) + ∑_k (2 * alpha_k * (w_res_sq_k + sq w)) / sq (w_res_sq_k - sq w)`,
    over ANY `OrderedField F` (ZERO derivatives, ZERO complex numbers!):
    1. **Exact Electric Stored-Energy Identity (`dX/dw - X(w)/w ∝ W_elec`)**:
       `dX_dw - X(w) / w = 2 * (C0_inv / sq w) + ∑_k (4 * alpha_k * sq w) / sq (w_res_sq_k - sq w)`,
    2. **Exact Magnetic Stored-Energy Identity (`dX/dw + X(w)/w ∝ W_mag`)**:
       `dX_dw + X(w) / w = 2 * L0 + ∑_k (4 * alpha_k * w_res_sq_k) / sq (w_res_sq_k - sq w)`,
    3. **Universal Energy-Slope Bounds**:
       `0 ≤ dX_dw - X(w) / w` AND `0 ≤ dX_dw + X(w) / w` (equivalently `-dX_dw ≤ X(w) / w ≤ dX_dw`),
    4. **Strict Energy-Slope Dominance (`|X(w) / w| < dX/dw`)**:
       Whenever BOTH inductive storage (`0 < L0 ∨ ∃ k0, 0 < alpha k0 ∧ 0 < w_res_sq k0`) AND
       capacitive storage (`0 < C0_inv ∨ ∃ k1, 0 < alpha k1`) are active, BOTH
       `0 < dX_dw - X(w) / w` AND `0 < dX_dw + X(w) / w` (`-dX_dw < X(w) / w < dX_dw`) hold strictly! -/
theorem emergent_foster_slope_exceeds_abs_secant
    (N : Nat) (L0 C0_inv : F) (alpha w_res_sq : Fin N → F) {w : F}
    (hw : (0 : F) < w)
    (hp : ∀ k : Fin N, w_res_sq k - sq w ≠ 0)
    (hL0 : (0 : F) ≤ L0)
    (hC0 : (0 : F) ≤ C0_inv)
    (halpha : ∀ k : Fin N, (0 : F) ≤ alpha k)
    (hw_res : ∀ k : Fin N, (0 : F) ≤ w_res_sq k) :
    let dX_dw :=
      (L0 + C0_inv / sq w) +
        finSum N (fun k => (2 * alpha k * (w_res_sq k + sq w)) / sq (w_res_sq k - sq w))
    let X_w := fosterTotalReactance N L0 C0_inv alpha w_res_sq w
    (dX_dw - X_w / w =
      2 * (C0_inv / sq w) +
        finSum N (fun k => (4 * alpha k * sq w) / sq (w_res_sq k - sq w))) ∧
    (dX_dw + X_w / w =
      2 * L0 +
        finSum N (fun k => (4 * alpha k * w_res_sq k) / sq (w_res_sq k - sq w))) ∧
    ((0 : F) ≤ dX_dw - X_w / w) ∧
    ((0 : F) ≤ dX_dw + X_w / w) ∧
    (-dX_dw ≤ X_w / w ∧ X_w / w ≤ dX_dw) ∧
    ((((0 : F) < L0 ∨ ∃ k0 : Fin N, (0 : F) < alpha k0 ∧ (0 : F) < w_res_sq k0) ∧
      ((0 : F) < C0_inv ∨ ∃ k1 : Fin N, (0 : F) < alpha k1)) →
      ((0 : F) < dX_dw - X_w / w ∧
       (0 : F) < dX_dw + X_w / w ∧
       -dX_dw < X_w / w ∧
       X_w / w < dX_dw)) := by
  intro dX_dw X_w
  have hw_ne : w ≠ 0 := ne_of_gt hw
  have hsqw_pos : (0 : F) < sq w := sq_pos_of_ne_zero hw_ne
  have h_Xw_div :
      X_w / w =
        (L0 - C0_inv / sq w) +
          finSum N (fun k => (2 * alpha k * (w_res_sq k - sq w)) / sq (w_res_sq k - sq w)) := by
    unfold X_w fosterTotalReactance
    rw [← m37_add_div, m37_foster_series_div_freq L0 C0_inv hw_ne, m37_finSum_div]
    have h_tanks_div :
        finSum N (fun k => fosterTankReactance (alpha k) (w_res_sq k) w / w) =
          finSum N (fun k => (2 * alpha k * (w_res_sq k - sq w)) / sq (w_res_sq k - sq w)) :=
      finSum_congr (fun k => m37_foster_tank_div_freq (alpha k) (w_res_sq k) hw_ne (hp k))
    rw [h_tanks_div]
  have h_4a : ∀ a b : F, (2 * a) * (2 * b) = 4 * a * b := by
    intro a b
    calc (2 * a) * (2 * b)
      _ = (2 * 2) * (a * b) := mul_mul_mul_comm 2 a 2 b
      _ = 4 * (a * b) := by rw [m37_two_mul_two]
      _ = 4 * a * b := (mul_assoc 4 a b).symm
  have h_diff_id :
      dX_dw - X_w / w =
        2 * (C0_inv / sq w) +
          finSum N (fun k => (4 * alpha k * sq w) / sq (w_res_sq k - sq w)) := by
    unfold dX_dw
    rw [h_Xw_div, ← sub_add_sub_comm, m37_sum_sub_diff L0 (C0_inv / sq w), ← finSum_sub]
    have h_tank_diff :
        finSum N (fun k =>
          (2 * alpha k * (w_res_sq k + sq w)) / sq (w_res_sq k - sq w) -
          (2 * alpha k * (w_res_sq k - sq w)) / sq (w_res_sq k - sq w)) =
        finSum N (fun k => (4 * alpha k * sq w) / sq (w_res_sq k - sq w)) := by
      apply finSum_congr
      intro k
      rw [m37_sub_div, ← mul_sub (2 * alpha k), m37_sum_sub_diff (w_res_sq k) (sq w),
          h_4a (alpha k) (sq w)]
    rw [h_tank_diff]
  have h_sum_id :
      dX_dw + X_w / w =
        2 * L0 +
          finSum N (fun k => (4 * alpha k * w_res_sq k) / sq (w_res_sq k - sq w)) := by
    unfold dX_dw
    rw [h_Xw_div, add_add_add_comm, m37_sum_add_diff L0 (C0_inv / sq w), ← finSum_add]
    have h_tank_sum :
        finSum N (fun k =>
          (2 * alpha k * (w_res_sq k + sq w)) / sq (w_res_sq k - sq w) +
          (2 * alpha k * (w_res_sq k - sq w)) / sq (w_res_sq k - sq w)) =
        finSum N (fun k => (4 * alpha k * w_res_sq k) / sq (w_res_sq k - sq w)) := by
      apply finSum_congr
      intro k
      rw [m37_add_div, ← mul_add (2 * alpha k), m37_sum_add_diff (w_res_sq k) (sq w),
          h_4a (alpha k) (w_res_sq k)]
    rw [h_tank_sum]
  let elecTank : Fin N → F := fun k => (4 * alpha k * sq w) / sq (w_res_sq k - sq w)
  let magTank : Fin N → F := fun k => (4 * alpha k * w_res_sq k) / sq (w_res_sq k - sq w)
  have h_elec_tank_nn : ∀ k : Fin N, (0 : F) ≤ elecTank k := by
    intro k
    exact m37_div_nonneg
      (mul_nonneg (mul_nonneg (le_of_lt four_pos) (halpha k)) (le_of_lt hsqw_pos))
      (sq_pos_of_ne_zero (hp k))
  have h_mag_tank_nn : ∀ k : Fin N, (0 : F) ≤ magTank k := by
    intro k
    exact m37_div_nonneg
      (mul_nonneg (mul_nonneg (le_of_lt four_pos) (halpha k)) (hw_res k))
      (sq_pos_of_ne_zero (hp k))
  have h_diff_nn : (0 : F) ≤ dX_dw - X_w / w := by
    rw [h_diff_id]
    exact add_nonneg
      (mul_nonneg (le_of_lt two_pos) (m37_div_nonneg hC0 hsqw_pos))
      (finSum_nonneg N elecTank h_elec_tank_nn)
  have h_sum_nn : (0 : F) ≤ dX_dw + X_w / w := by
    rw [h_sum_id]
    exact add_nonneg
      (mul_nonneg (le_of_lt two_pos) hL0)
      (finSum_nonneg N magTank h_mag_tank_nn)
  have h_sub_neg_eq : (X_w / w) - (-dX_dw) = dX_dw + X_w / w := by
    rw [sub_eq_add_neg, neg_neg, add_comm]
  have h_low_le : -dX_dw ≤ X_w / w := by
    apply hyst_sub_nonneg_iff.mp
    rw [h_sub_neg_eq]
    exact h_sum_nn
  have h_up_le : X_w / w ≤ dX_dw := hyst_sub_nonneg_iff.mp h_diff_nn
  refine ⟨h_diff_id, h_sum_id, h_diff_nn, h_sum_nn, ⟨h_low_le, h_up_le⟩, ?_⟩
  intro h_both
  have h_sum_pos : (0 : F) < dX_dw + X_w / w := by
    rw [h_sum_id]
    cases h_both.1 with
    | inl hL_pos =>
      exact add_pos_of_pos_of_nonneg
        (OrderedField.mul_pos two_pos hL_pos)
        (finSum_nonneg N magTank h_mag_tank_nn)
    | inr h_mag_k =>
      cases h_mag_k with
      | intro k0 hk0 =>
        have hk0_pos : (0 : F) < magTank k0 :=
          div_pos
            (OrderedField.mul_pos (OrderedField.mul_pos four_pos hk0.1) hk0.2)
            (sq_pos_of_ne_zero (hp k0))
        exact add_pos_of_nonneg_of_pos
          (mul_nonneg (le_of_lt two_pos) hL0)
          (finSum_pos_of_pos_at N magTank h_mag_tank_nn k0 hk0_pos)
  have h_diff_pos : (0 : F) < dX_dw - X_w / w := by
    rw [h_diff_id]
    cases h_both.2 with
    | inl hC_pos =>
      exact add_pos_of_pos_of_nonneg
        (OrderedField.mul_pos two_pos (div_pos hC_pos hsqw_pos))
        (finSum_nonneg N elecTank h_elec_tank_nn)
    | inr h_elec_k =>
      cases h_elec_k with
      | intro k1 hk1 =>
        have hk1_pos : (0 : F) < elecTank k1 :=
          div_pos
            (OrderedField.mul_pos (OrderedField.mul_pos four_pos hk1) hsqw_pos)
            (sq_pos_of_ne_zero (hp k1))
        exact add_pos_of_nonneg_of_pos
          (mul_nonneg (le_of_lt two_pos) (m37_div_nonneg hC0 hsqw_pos))
          (finSum_pos_of_pos_at N elecTank h_elec_tank_nn k1 hk1_pos)
  have h_low_lt : -dX_dw < X_w / w := by
    apply lt_of_sub_pos
    rw [h_sub_neg_eq]
    exact h_sum_pos
  have h_up_lt : X_w / w < dX_dw := lt_of_sub_pos h_diff_pos
  exact ⟨h_diff_pos, h_sum_pos, h_low_lt, h_up_lt⟩

/-- Helper (`m37_absF_lt_iff`): `absF x < c ↔ (-c < x ∧ x < c)` constructively via `[DecidableRel]`. -/
private theorem m37_absF_lt_iff [DecidableRel (fun a b : F => a < b)] (x c : F) :
    absF x < c ↔ (-c < x ∧ x < c) := by
  constructor
  · intro h
    unfold absF at h
    by_cases hlt : x < 0
    · rw [if_pos hlt] at h
      have h_low : -c < x := by
        apply lt_of_sub_pos
        have hid : x - (-c) = c - (-x) := by
          rw [sub_eq_add_neg x (-c), neg_neg, add_comm x c,
              sub_eq_add_neg c (-x), neg_neg]
        rw [hid]
        exact sub_pos_of_lt h
      have hc_pos : (0 : F) < c := OrderedField.lt_trans (neg_pos_of_neg hlt) h
      exact ⟨h_low, OrderedField.lt_trans hlt hc_pos⟩
    · rw [if_neg hlt] at h
      have hx_nn : (0 : F) ≤ x := hyst_not_lt_iff_le.mp hlt
      have hc_pos : (0 : F) < c := by
        cases (le_iff_lt_or_eq 0 x).mp hx_nn with
        | inl hx_pos => exact OrderedField.lt_trans hx_pos h
        | inr hx_zero =>
          rw [← hx_zero] at h
          exact h
      have h_nc_neg : -c < 0 := by
        apply lt_of_sub_pos
        rw [sub_eq_add_neg 0 (-c), zero_add, neg_neg]
        exact hc_pos
      have h_low : -c < x := by
        cases (le_iff_lt_or_eq 0 x).mp hx_nn with
        | inl hx_pos => exact OrderedField.lt_trans h_nc_neg hx_pos
        | inr hx_zero =>
          rw [← hx_zero]
          exact h_nc_neg
      exact ⟨h_low, h⟩
  · intro h
    unfold absF
    by_cases hlt : x < 0
    · rw [if_pos hlt]
      apply lt_of_sub_pos
      have hid : c - (-x) = x - (-c) := by
        rw [sub_eq_add_neg c (-x), neg_neg, add_comm c x,
            sub_eq_add_neg x (-c), neg_neg]
      rw [hid]
      exact sub_pos_of_lt h.1
    · rw [if_neg hlt]
      exact h.2

/-- **Theorem 37.5 (`emergent_foster_absF_reactance_over_freq_le_slope`)**:
    Constructive `absF` Stored-Energy Reactance-Slope Bound (`|X(w) / w| ≤ dX/dw`, and strict
    `|X(w) / w| < dX/dw` whenever both inductive and capacitive energy storage are active). -/
theorem emergent_foster_absF_reactance_over_freq_le_slope
    [DecidableRel (fun a b : F => a < b)]
    (N : Nat) (L0 C0_inv : F) (alpha w_res_sq : Fin N → F) {w : F}
    (hw : (0 : F) < w)
    (hp : ∀ k : Fin N, w_res_sq k - sq w ≠ 0)
    (hL0 : (0 : F) ≤ L0)
    (hC0 : (0 : F) ≤ C0_inv)
    (halpha : ∀ k : Fin N, (0 : F) ≤ alpha k)
    (hw_res : ∀ k : Fin N, (0 : F) ≤ w_res_sq k) :
    let dX_dw := fosterReactanceSlope N L0 C0_inv alpha w_res_sq w
    let X_w := fosterTotalReactance N L0 C0_inv alpha w_res_sq w
    absF (X_w / w) ≤ dX_dw ∧
    ((((0 : F) < L0 ∨ ∃ k0 : Fin N, (0 : F) < alpha k0 ∧ (0 : F) < w_res_sq k0) ∧
      ((0 : F) < C0_inv ∨ ∃ k1 : Fin N, (0 : F) < alpha k1)) →
      absF (X_w / w) < dX_dw) := by
  intro dX_dw X_w
  unfold dX_dw fosterReactanceSlope X_w
  have h_core := emergent_foster_slope_exceeds_abs_secant
    N L0 C0_inv alpha w_res_sq hw hp hL0 hC0 halpha hw_res
  refine ⟨(absF_le_iff _ _).mpr h_core.2.2.2.2.1, ?_⟩
  intro h_both
  have h_str := h_core.2.2.2.2.2 h_both
  exact (m37_absF_lt_iff _ _).mpr ⟨h_str.2.2.1, h_str.2.2.2⟩

/-- Helper (`m37_brune_branch_real_power`): Exact quadrature branch dissipation cancellation:
    `vc * (g * vc - bc * vs + bl * vs) + vs * (g * vs + bc * vc - bl * vc) = g * (sq vc + sq vs)`. -/
theorem m37_brune_branch_real_power (g bc bl vc vs : F) :
    vc * (g * vc - bc * vs + bl * vs) + vs * (g * vs + bc * vc - bl * vc) =
      g * (sq vc + sq vs) := by
  have h_ic : g * vc - bc * vs + bl * vs = g * vc + (bl - bc) * vs := by
    calc (g * vc - bc * vs) + bl * vs
      _ = (g * vc + (-(bc * vs))) + bl * vs := by rw [sub_eq_add_neg]
      _ = g * vc + ((-(bc * vs)) + bl * vs) := add_assoc (g * vc) (-(bc * vs)) (bl * vs)
      _ = g * vc + (bl * vs - bc * vs) := by
          rw [add_comm (-(bc * vs)) (bl * vs), ← sub_eq_add_neg]
      _ = g * vc + (bl - bc) * vs := by rw [← sub_mul]
  have h_is : g * vs + bc * vc - bl * vc = g * vs - (bl - bc) * vc := by
    calc (g * vs + bc * vc) - bl * vc
      _ = (g * vs + bc * vc) + (-(bl * vc)) := sub_eq_add_neg _ _
      _ = g * vs + (bc * vc - bl * vc) := by
          rw [add_assoc (g * vs) (bc * vc) (-(bl * vc)), ← sub_eq_add_neg]
      _ = g * vs + (-(bl * vc - bc * vc)) := by rw [neg_sub]
      _ = g * vs - (bl - bc) * vc := by rw [← sub_mul, ← sub_eq_add_neg]
  let b := bl - bc
  have h_cross : vc * (b * vs) = vs * (b * vc) := by
    calc vc * (b * vs)
      _ = (vc * b) * vs := (mul_assoc vc b vs).symm
      _ = vs * (vc * b) := mul_comm (vc * b) vs
      _ = vs * (b * vc) := by rw [mul_comm vc b]
  have h_gc : vc * (g * vc) = g * sq vc := by
    unfold sq
    rw [← mul_assoc vc g vc, mul_comm vc g, mul_assoc g vc vc]
  have h_gs : vs * (g * vs) = g * sq vs := by
    unfold sq
    rw [← mul_assoc vs g vs, mul_comm vs g, mul_assoc g vs vs]
  rw [h_ic, h_is]
  calc vc * (g * vc + b * vs) + vs * (g * vs - b * vc)
    _ = (vc * (g * vc) + vc * (b * vs)) + (vs * (g * vs) - vs * (b * vc)) := by
        rw [mul_add, mul_sub]
    _ = (g * sq vc + vs * (b * vc)) + (g * sq vs + (-(vs * (b * vc)))) := by
        rw [h_gc, h_gs, h_cross, sub_eq_add_neg]
    _ = (g * sq vc + g * sq vs) + (vs * (b * vc) + (-(vs * (b * vc)))) :=
        add_add_add_comm _ _ _ _
    _ = (g * sq vc + g * sq vs) + 0 := by rw [add_neg_cancel]
    _ = g * sq vc + g * sq vs := add_zero _
    _ = g * (sq vc + sq vs) := (mul_add g (sq vc) (sq vs)).symm

/-- Helper (`m37_brune_branch_reactive_power`): Exact quadrature branch reactive power decomposition:
    `vs * (g * vc - bc * vs + bl * vs) - vc * (g * vs + bc * vc - bl * vc) =
      bl * (sq vc + sq vs) - bc * (sq vc + sq vs)`. -/
theorem m37_brune_branch_reactive_power (g bc bl vc vs : F) :
    vs * (g * vc - bc * vs + bl * vs) - vc * (g * vs + bc * vc - bl * vc) =
      bl * (sq vc + sq vs) - bc * (sq vc + sq vs) := by
  have h_ic : g * vc - bc * vs + bl * vs = g * vc + (bl - bc) * vs := by
    calc (g * vc - bc * vs) + bl * vs
      _ = (g * vc + (-(bc * vs))) + bl * vs := by rw [sub_eq_add_neg]
      _ = g * vc + ((-(bc * vs)) + bl * vs) := add_assoc (g * vc) (-(bc * vs)) (bl * vs)
      _ = g * vc + (bl * vs - bc * vs) := by
          rw [add_comm (-(bc * vs)) (bl * vs), ← sub_eq_add_neg]
      _ = g * vc + (bl - bc) * vs := by rw [← sub_mul]
  have h_is : g * vs + bc * vc - bl * vc = g * vs - (bl - bc) * vc := by
    calc (g * vs + bc * vc) - bl * vc
      _ = (g * vs + bc * vc) + (-(bl * vc)) := sub_eq_add_neg _ _
      _ = g * vs + (bc * vc - bl * vc) := by
          rw [add_assoc (g * vs) (bc * vc) (-(bl * vc)), ← sub_eq_add_neg]
      _ = g * vs + (-(bl * vc - bc * vc)) := by rw [neg_sub]
      _ = g * vs - (bl - bc) * vc := by rw [← sub_mul, ← sub_eq_add_neg]
  let b := bl - bc
  have h_cross : vs * (g * vc) = vc * (g * vs) := by
    calc vs * (g * vc)
      _ = (vs * g) * vc := (mul_assoc vs g vc).symm
      _ = vc * (vs * g) := mul_comm (vs * g) vc
      _ = vc * (g * vs) := by rw [mul_comm vs g]
  have h_bs : vs * (b * vs) = b * sq vs := by
    unfold sq
    rw [← mul_assoc vs b vs, mul_comm vs b, mul_assoc b vs vs]
  have h_bc : vc * (b * vc) = b * sq vc := by
    unfold sq
    rw [← mul_assoc vc b vc, mul_comm vc b, mul_assoc b vc vc]
  rw [h_ic, h_is]
  calc vs * (g * vc + b * vs) - vc * (g * vs - b * vc)
    _ = (vs * (g * vc) + vs * (b * vs)) - (vc * (g * vs) - vc * (b * vc)) := by
        rw [mul_add, mul_sub]
    _ = (vc * (g * vs) + b * sq vs) + (-(vc * (g * vs) + (-(b * sq vc)))) := by
        rw [h_cross, h_bs, h_bc, sub_eq_add_neg, sub_eq_add_neg]
    _ = (vc * (g * vs) + b * sq vs) + ((-(vc * (g * vs))) + b * sq vc) := by
        rw [neg_add, neg_neg]
    _ = (vc * (g * vs) + (-(vc * (g * vs)))) + (b * sq vs + b * sq vc) :=
        add_add_add_comm _ _ _ _
    _ = 0 + (b * sq vc + b * sq vs) := by
        rw [add_neg_cancel, add_comm (b * sq vs) (b * sq vc)]
    _ = b * (sq vc + sq vs) := by rw [zero_add, ← mul_add]
    _ = bl * (sq vc + sq vs) - bc * (sq vc + sq vs) := sub_mul bl bc (sq vc + sq vs)

/-- **Theorem 37.6 (`emergent_brune_quadrature_positive_real_network`)**:
    **Emergent Complex-Free Quadrature Brune Positive-Real Graph Admittance & Poynting Theorem**:
    On ANY directed graph `G : CircuitGraph V E` at real radian frequency `w ≠ 0`, representing
    sinusoidal steady-state via real cosine/sine quadrature potentials `(phi_c, phi_s : Fin V → F)`
    and branch currents `(i_c, i_s : Fin E → F)` with parallel branch laws
      `i_c e = G_e e * v_c e - w * C_e e * v_s e + (Gamma_L e / w) * v_s e`
      `i_s e = G_e e * v_s e + w * C_e e * v_c e - (Gamma_L e / w) * v_c e`
    (`v_c = coboundary G phi_c`, `v_s = coboundary G phi_s`, `G_e e ≥ 0`, `C_e e ≥ 0`, `Gamma_L e ≥ 0`)
    and port current excitations `divergence G i_c = J_port_c`, `divergence G i_s = J_port_s`,
    using `discrete_green_gauss` ONLY (ZERO complex numbers, ZERO energy axioms!):
    1. **Exact Real Port Power Identity**:
       `dot phi_c J_port_c + dot phi_s J_port_s = finSum E (fun e => G_e e * (sq (v_c e) + sq (v_s e)))`,
    2. **Brune Positive-Real Port Power Positivity**:
       `0 ≤ dot phi_c J_port_c + dot phi_s J_port_s`,
    3. **Reactive Quadrature Power Identity (Complex Poynting Theorem on Graphs)**:
       `dot phi_s J_port_c - dot phi_c J_port_s = finSum E (fun e => (Gamma_L e / w) * (sq (v_c e) + sq (v_s e)) - (w * C_e e) * (sq (v_c e) + sq (v_s e)))`,
    4. **Stored-Energy Scaling & Natural Resonance Equipartition (`W_mag_avg = W_elec_avg`)**:
       `dot phi_s J_port_c - dot phi_c J_port_s = (4 * w) * (W_mag_avg - W_elec_avg)`,
       `0 ≤ W_mag_avg`, `0 ≤ W_elec_avg`, and at vanishing reactive quadrature power,
       `dot phi_s J_port_c - dot phi_c J_port_s = 0 ↔ W_mag_avg = W_elec_avg`! -/
theorem emergent_brune_quadrature_positive_real_network
    {V E : Nat} (G : CircuitGraph V E)
    (phi_c phi_s J_port_c J_port_s : Fin V → F)
    (v_c v_s i_c i_s G_e C_e Gamma_L : Fin E → F)
    {w : F} (hw : w ≠ 0)
    (hG_nn : ∀ e : Fin E, (0 : F) ≤ G_e e)
    (hC_nn : ∀ e : Fin E, (0 : F) ≤ C_e e)
    (hL_nn : ∀ e : Fin E, (0 : F) ≤ Gamma_L e)
    (h_vc : ∀ e : Fin E, v_c e = coboundary G phi_c e)
    (h_vs : ∀ e : Fin E, v_s e = coboundary G phi_s e)
    (h_ic : ∀ e : Fin E, i_c e = G_e e * v_c e - w * C_e e * v_s e + (Gamma_L e / w) * v_s e)
    (h_is : ∀ e : Fin E, i_s e = G_e e * v_s e + w * C_e e * v_c e - (Gamma_L e / w) * v_c e)
    (h_kcl_c : ∀ v : Fin V, divergence G i_c v = J_port_c v)
    (h_kcl_s : ∀ v : Fin V, divergence G i_s v = J_port_s v) :
    let W_mag_avg := bruneQuadratureAvgMagEnergy Gamma_L v_c v_s w
    let W_elec_avg := bruneQuadratureAvgElecEnergy C_e v_c v_s
    (dot phi_c J_port_c + dot phi_s J_port_s =
      finSum E (fun e => G_e e * (sq (v_c e) + sq (v_s e)))) ∧
    ((0 : F) ≤ dot phi_c J_port_c + dot phi_s J_port_s) ∧
    (dot phi_s J_port_c - dot phi_c J_port_s =
      finSum E (fun e =>
        (Gamma_L e / w) * (sq (v_c e) + sq (v_s e)) -
        (w * C_e e) * (sq (v_c e) + sq (v_s e)))) ∧
    (dot phi_s J_port_c - dot phi_c J_port_s = (4 * w) * (W_mag_avg - W_elec_avg)) ∧
    ((0 : F) ≤ W_mag_avg ∧ (0 : F) ≤ W_elec_avg) ∧
    (dot phi_s J_port_c - dot phi_c J_port_s = 0 ↔ W_mag_avg = W_elec_avg) := by
  intro W_mag_avg W_elec_avg
  have h_dot_cc : dot phi_c J_port_c = dot v_c i_c := by
    calc dot phi_c J_port_c
      _ = dot phi_c (divergence G i_c) :=
          finSum_congr (fun v => by rw [h_kcl_c v])
      _ = dot (coboundary G phi_c) i_c := (discrete_green_gauss G phi_c i_c).symm
      _ = dot v_c i_c := finSum_congr (fun e => by rw [h_vc e])
  have h_dot_ss : dot phi_s J_port_s = dot v_s i_s := by
    calc dot phi_s J_port_s
      _ = dot phi_s (divergence G i_s) :=
          finSum_congr (fun v => by rw [h_kcl_s v])
      _ = dot (coboundary G phi_s) i_s := (discrete_green_gauss G phi_s i_s).symm
      _ = dot v_s i_s := finSum_congr (fun e => by rw [h_vs e])
  have h_dot_sc : dot phi_s J_port_c = dot v_s i_c := by
    calc dot phi_s J_port_c
      _ = dot phi_s (divergence G i_c) :=
          finSum_congr (fun v => by rw [h_kcl_c v])
      _ = dot (coboundary G phi_s) i_c := (discrete_green_gauss G phi_s i_c).symm
      _ = dot v_s i_c := finSum_congr (fun e => by rw [h_vs e])
  have h_dot_cs : dot phi_c J_port_s = dot v_c i_s := by
    calc dot phi_c J_port_s
      _ = dot phi_c (divergence G i_s) :=
          finSum_congr (fun v => by rw [h_kcl_s v])
      _ = dot (coboundary G phi_c) i_s := (discrete_green_gauss G phi_c i_s).symm
      _ = dot v_c i_s := finSum_congr (fun e => by rw [h_vc e])
  have h_real_id :
      dot phi_c J_port_c + dot phi_s J_port_s =
        finSum E (fun e => G_e e * (sq (v_c e) + sq (v_s e))) := by
    rw [h_dot_cc, h_dot_ss]
    unfold dot
    rw [← finSum_add]
    apply finSum_congr
    intro e
    rw [h_ic e, h_is e]
    exact m37_brune_branch_real_power (G_e e) (w * C_e e) (Gamma_L e / w) (v_c e) (v_s e)
  have h_real_nn : (0 : F) ≤ dot phi_c J_port_c + dot phi_s J_port_s := by
    rw [h_real_id]
    apply finSum_nonneg
    intro e
    exact mul_nonneg (hG_nn e) (add_nonneg (sq_nonneg (v_c e)) (sq_nonneg (v_s e)))
  have h_reac_id :
      dot phi_s J_port_c - dot phi_c J_port_s =
        finSum E (fun e =>
          (Gamma_L e / w) * (sq (v_c e) + sq (v_s e)) -
          (w * C_e e) * (sq (v_c e) + sq (v_s e))) := by
    rw [h_dot_sc, h_dot_cs]
    unfold dot
    rw [← finSum_sub]
    apply finSum_congr
    intro e
    rw [h_ic e, h_is e]
    exact m37_brune_branch_reactive_power (G_e e) (w * C_e e) (Gamma_L e / w) (v_c e) (v_s e)
  have h_4w_ne : 4 * w ≠ 0 := mul_ne_zero four_ne_zero hw
  have h_energy_scale :
      dot phi_s J_port_c - dot phi_c J_port_s = (4 * w) * (W_mag_avg - W_elec_avg) := by
    rw [h_reac_id]
    unfold W_mag_avg W_elec_avg bruneQuadratureAvgMagEnergy bruneQuadratureAvgElecEnergy
    rw [← finSum_sub, mul_finSum E (4 * w)]
    apply finSum_congr
    intro e
    let A := sq (v_c e) + sq (v_s e)
    have h_mag_term : (4 * w) * (((Gamma_L e / sq w) * A) / 4) = (Gamma_L e / w) * A := by
      have hw_gam : w * (Gamma_L e / sq w) = Gamma_L e / w := by
        apply eq_of_mul_right_cancel hw
        calc (w * (Gamma_L e / sq w)) * w
          _ = (Gamma_L e / sq w) * (w * w) := by
              rw [mul_comm w (Gamma_L e / sq w), mul_assoc (Gamma_L e / sq w) w w]
          _ = Gamma_L e := div_mul_cancel (Gamma_L e) (mul_ne_zero hw hw)
          _ = (Gamma_L e / w) * w := (div_mul_cancel (Gamma_L e) hw).symm
      calc (4 * w) * (((Gamma_L e / sq w) * A) / 4)
        _ = w * (4 * (((Gamma_L e / sq w) * A) / 4)) := by
            rw [mul_comm 4 w, mul_assoc w 4 _]
        _ = w * ((Gamma_L e / sq w) * A) := by rw [mul_div_cancel_left _ four_ne_zero]
        _ = (w * (Gamma_L e / sq w)) * A := (mul_assoc w (Gamma_L e / sq w) A).symm
        _ = (Gamma_L e / w) * A := by rw [hw_gam]
    have h_elec_term : (4 * w) * ((C_e e * A) / 4) = (w * C_e e) * A := by
      calc (4 * w) * ((C_e e * A) / 4)
        _ = w * (4 * ((C_e e * A) / 4)) := by rw [mul_comm 4 w, mul_assoc w 4 _]
        _ = w * (C_e e * A) := by rw [mul_div_cancel_left _ four_ne_zero]
        _ = (w * C_e e) * A := (mul_assoc w (C_e e) A).symm
    rw [mul_sub (4 * w), h_mag_term, h_elec_term]
  have hsqw_pos : (0 : F) < sq w := sq_pos_of_ne_zero hw
  have h_Wmag_nn : (0 : F) ≤ W_mag_avg := by
    unfold W_mag_avg bruneQuadratureAvgMagEnergy
    apply finSum_nonneg
    intro e
    exact m37_div_nonneg
      (mul_nonneg (m37_div_nonneg (hL_nn e) hsqw_pos)
        (add_nonneg (sq_nonneg (v_c e)) (sq_nonneg (v_s e))))
      four_pos
  have h_Welec_nn : (0 : F) ≤ W_elec_avg := by
    unfold W_elec_avg bruneQuadratureAvgElecEnergy
    apply finSum_nonneg
    intro e
    exact m37_div_nonneg
      (mul_nonneg (hC_nn e) (add_nonneg (sq_nonneg (v_c e)) (sq_nonneg (v_s e))))
      four_pos
  have h_res_iff : dot phi_s J_port_c - dot phi_c J_port_s = 0 ↔ W_mag_avg = W_elec_avg := by
    rw [h_energy_scale]
    constructor
    · intro h0
      apply sub_eq_zero_iff.mp
      apply eq_of_mul_right_cancel h_4w_ne
      rw [mul_comm (W_mag_avg - W_elec_avg) (4 * w), h0, zero_mul]
    · intro heq
      rw [heq, sub_self, mul_zero]
  exact ⟨h_real_id, h_real_nn, h_reac_id, h_energy_scale, ⟨h_Wmag_nn, h_Welec_nn⟩, h_res_iff⟩

/-- **Theorem 37.7 (`emergent_brune_resonance_rayleigh_quotient`)**:
    **Emergent Rayleigh Electromagnetic Resonance Frequency Quotient on Arbitrary Graphs**:
    At any natural or zero-reactive-power resonance (`dot phi_s J_port_c - dot phi_c J_port_s = 0`,
    `w ≠ 0`), squared resonant frequency `sq w` satisfies the exact Rayleigh energy balance
      `sq w * ∑_e C_e(e) * (v_c(e)^2 + v_s(e)^2) = ∑_e Gamma_L(e) * (v_c(e)^2 + v_s(e)^2)`,
    and whenever any capacitive branch `e0` (`0 < C_e e0`) carries non-zero quadrature voltage
    (`v_c e0 ≠ 0 ∨ v_s e0 ≠ 0`), `sq w` is uniquely given by the Rayleigh quotient! -/
theorem emergent_brune_resonance_rayleigh_quotient
    {V E : Nat} (G : CircuitGraph V E)
    (phi_c phi_s J_port_c J_port_s : Fin V → F)
    (v_c v_s i_c i_s G_e C_e Gamma_L : Fin E → F)
    {w : F} (hw : w ≠ 0)
    (hG_nn : ∀ e : Fin E, (0 : F) ≤ G_e e)
    (hC_nn : ∀ e : Fin E, (0 : F) ≤ C_e e)
    (hL_nn : ∀ e : Fin E, (0 : F) ≤ Gamma_L e)
    (h_vc : ∀ e : Fin E, v_c e = coboundary G phi_c e)
    (h_vs : ∀ e : Fin E, v_s e = coboundary G phi_s e)
    (h_ic : ∀ e : Fin E, i_c e = G_e e * v_c e - w * C_e e * v_s e + (Gamma_L e / w) * v_s e)
    (h_is : ∀ e : Fin E, i_s e = G_e e * v_s e + w * C_e e * v_c e - (Gamma_L e / w) * v_c e)
    (h_kcl_c : ∀ v : Fin V, divergence G i_c v = J_port_c v)
    (h_kcl_s : ∀ v : Fin V, divergence G i_s v = J_port_s v)
    (h_res : dot phi_s J_port_c - dot phi_c J_port_s = 0) :
    let sum_C := finSum E (fun e => C_e e * (sq (v_c e) + sq (v_s e)))
    let sum_L := finSum E (fun e => Gamma_L e * (sq (v_c e) + sq (v_s e)))
    sq w * sum_C = sum_L ∧
    ((∃ e0 : Fin E, (0 : F) < C_e e0 ∧ (v_c e0 ≠ 0 ∨ v_s e0 ≠ 0)) →
      sq w = sum_L / sum_C) := by
  intro sum_C sum_L
  have h_net := emergent_brune_quadrature_positive_real_network
    G phi_c phi_s J_port_c J_port_s v_c v_s i_c i_s G_e C_e Gamma_L
    hw hG_nn hC_nn hL_nn h_vc h_vs h_ic h_is h_kcl_c h_kcl_s
  have h_reac0 :
      finSum E (fun e =>
        (Gamma_L e / w) * (sq (v_c e) + sq (v_s e)) -
        (w * C_e e) * (sq (v_c e) + sq (v_s e))) = 0 :=
    h_net.2.2.1.symm.trans h_res
  have h_mul_w : sum_L - sq w * sum_C = 0 := by
    calc sum_L - sq w * sum_C
      _ = finSum E (fun e => Gamma_L e * (sq (v_c e) + sq (v_s e))) -
          finSum E (fun e => sq w * (C_e e * (sq (v_c e) + sq (v_s e)))) := by
          rw [mul_finSum E (sq w)]
      _ = finSum E (fun e =>
            Gamma_L e * (sq (v_c e) + sq (v_s e)) -
            sq w * (C_e e * (sq (v_c e) + sq (v_s e)))) :=
          (finSum_sub E _ _).symm
      _ = finSum E (fun e =>
            w * ((Gamma_L e / w) * (sq (v_c e) + sq (v_s e)) -
                 (w * C_e e) * (sq (v_c e) + sq (v_s e)))) := by
          apply finSum_congr
          intro e
          let A := sq (v_c e) + sq (v_s e)
          have h1 : w * ((Gamma_L e / w) * A) = Gamma_L e * A := by
            rw [← mul_assoc w (Gamma_L e / w) A, mul_div_cancel_left _ hw]
          have h2 : w * ((w * C_e e) * A) = sq w * (C_e e * A) := by
            unfold sq
            rw [← mul_assoc w (w * C_e e) A, ← mul_assoc w w (C_e e), mul_assoc (w * w) (C_e e) A]
          rw [mul_sub w, h1, h2]
      _ = w * finSum E (fun e =>
            (Gamma_L e / w) * (sq (v_c e) + sq (v_s e)) -
            (w * C_e e) * (sq (v_c e) + sq (v_s e))) :=
          (mul_finSum E w _).symm
      _ = 0 := by rw [h_reac0, mul_zero]
  have h_bal : sq w * sum_C = sum_L := (sub_eq_zero_iff.mp h_mul_w).symm
  refine ⟨h_bal, ?_⟩
  intro h_act
  cases h_act with
  | intro e0 he0 =>
    have hA_pos : (0 : F) < sq (v_c e0) + sq (v_s e0) := by
      cases he0.2 with
      | inl hvc => exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hvc) (sq_nonneg (v_s e0))
      | inr hvs => exact add_pos_of_nonneg_of_pos (sq_nonneg (v_c e0)) (sq_pos_of_ne_zero hvs)
    let capTerm : Fin E → F := fun e => C_e e * (sq (v_c e) + sq (v_s e))
    have h_cap_nn : ∀ e : Fin E, (0 : F) ≤ capTerm e :=
      fun e => mul_nonneg (hC_nn e) (add_nonneg (sq_nonneg (v_c e)) (sq_nonneg (v_s e)))
    have he0_pos : (0 : F) < capTerm e0 := OrderedField.mul_pos he0.1 hA_pos
    have h_sumC_pos : (0 : F) < sum_C := finSum_pos_of_pos_at E capTerm h_cap_nn e0 he0_pos
    exact (eq_div_iff_mul_eq (ne_of_gt h_sumC_pos)).mpr (by rw [mul_comm sum_C (sq w), h_bal])

/-- Helper (`m37_one_port_dot_excitation`): Dot product of node potentials `phi` against a dipole
    1-port current injection `(v_plus, v_minus)` collapses to `(phi v_plus - phi v_minus) * I`. -/
theorem m37_one_port_dot_excitation {V : Nat}
    (phi J : Fin V → F) (v_plus v_minus : Fin V) (I : F)
    (hJ : ∀ v : Fin V, J v = (if v_plus = v then I else 0) - (if v_minus = v then I else 0)) :
    dot phi J = (phi v_plus - phi v_minus) * I := by
  unfold dot
  calc finSum V (fun v => phi v * J v)
    _ = finSum V (fun v =>
          phi v * ((if v_plus = v then I else 0) - (if v_minus = v then I else 0))) :=
        finSum_congr (fun v => by rw [hJ v])
    _ = finSum V (fun v =>
          (if v_plus = v then phi v * I else 0) - (if v_minus = v then phi v * I else 0)) :=
        finSum_congr (fun v => by rw [mul_sub, mul_ite_zero, mul_ite_zero])
    _ = finSum V (fun v => if v_plus = v then phi v * I else 0) -
          finSum V (fun v => if v_minus = v then phi v * I else 0) :=
        finSum_sub V _ _
    _ = phi v_plus * I - phi v_minus * I := by
        rw [finSum_ite_eq V v_plus, finSum_ite_eq V v_minus]
    _ = (phi v_plus - phi v_minus) * I := (sub_mul (phi v_plus) (phi v_minus) I).symm

/-- **Theorem 37.8 (`emergent_brune_one_port_driving_point_admittance`)**:
    **Brune's 1931 One-Port Driving-Point Positive-Real Conductance & Susceptance Theorem**:
    When an arbitrary passive RLC graph `G` is driven across any two port nodes `(v_plus, v_minus)`
    by quadrature port current `(I_c, I_s)` realizing driving-point admittance `(G_in, B_in)`
      `I_c = G_in * V_port_c - B_in * V_port_s`,  `I_s = G_in * V_port_s + B_in * V_port_c`
    with `V_port_c = phi_c v_plus - phi_c v_minus`, `V_port_s = phi_s v_plus - phi_s v_minus`,
    and non-zero port excitation (`V_port_c ≠ 0 ∨ V_port_s ≠ 0`):
    1. **Positive-Real Driving-Point Conductance**: `0 ≤ G_in`,
    2. **Exact Energy Quotient Formulas**:
       `G_in = (∑_e G_e(e) * (v_c(e)^2 + v_s(e)^2)) / (V_port_c^2 + V_port_s^2)` and
       `B_in = ((4 * w) * (W_elec_avg - W_mag_avg)) / (V_port_c^2 + V_port_s^2)`! -/
theorem emergent_brune_one_port_driving_point_admittance
    {V E : Nat} (G : CircuitGraph V E)
    (phi_c phi_s J_port_c J_port_s : Fin V → F)
    (v_c v_s i_c i_s G_e C_e Gamma_L : Fin E → F)
    (v_plus v_minus : Fin V) (I_c I_s G_in B_in : F)
    {w : F} (hw : w ≠ 0)
    (hG_nn : ∀ e : Fin E, (0 : F) ≤ G_e e)
    (hC_nn : ∀ e : Fin E, (0 : F) ≤ C_e e)
    (hL_nn : ∀ e : Fin E, (0 : F) ≤ Gamma_L e)
    (h_vc : ∀ e : Fin E, v_c e = coboundary G phi_c e)
    (h_vs : ∀ e : Fin E, v_s e = coboundary G phi_s e)
    (h_ic : ∀ e : Fin E, i_c e = G_e e * v_c e - w * C_e e * v_s e + (Gamma_L e / w) * v_s e)
    (h_is : ∀ e : Fin E, i_s e = G_e e * v_s e + w * C_e e * v_c e - (Gamma_L e / w) * v_c e)
    (h_kcl_c : ∀ v : Fin V, divergence G i_c v = J_port_c v)
    (h_kcl_s : ∀ v : Fin V, divergence G i_s v = J_port_s v)
    (hJc : ∀ v : Fin V, J_port_c v = (if v_plus = v then I_c else 0) - (if v_minus = v then I_c else 0))
    (hJs : ∀ v : Fin V, J_port_s v = (if v_plus = v then I_s else 0) - (if v_minus = v then I_s else 0))
    (h_adm_c : I_c = G_in * (phi_c v_plus - phi_c v_minus) - B_in * (phi_s v_plus - phi_s v_minus))
    (h_adm_s : I_s = G_in * (phi_s v_plus - phi_s v_minus) + B_in * (phi_c v_plus - phi_c v_minus))
    (h_port_nz : (phi_c v_plus - phi_c v_minus) ≠ 0 ∨ (phi_s v_plus - phi_s v_minus) ≠ 0) :
    let V_port_c := phi_c v_plus - phi_c v_minus
    let V_port_s := phi_s v_plus - phi_s v_minus
    let W_mag_avg := bruneQuadratureAvgMagEnergy Gamma_L v_c v_s w
    let W_elec_avg := bruneQuadratureAvgElecEnergy C_e v_c v_s
    (0 : F) ≤ G_in ∧
    G_in = finSum E (fun e => G_e e * (sq (v_c e) + sq (v_s e))) / (sq V_port_c + sq V_port_s) ∧
    B_in = ((4 * w) * (W_elec_avg - W_mag_avg)) / (sq V_port_c + sq V_port_s) := by
  intro V_port_c V_port_s W_mag_avg W_elec_avg
  have h_net := emergent_brune_quadrature_positive_real_network
    G phi_c phi_s J_port_c J_port_s v_c v_s i_c i_s G_e C_e Gamma_L
    hw hG_nn hC_nn hL_nn h_vc h_vs h_ic h_is h_kcl_c h_kcl_s
  have hVsq_pos : (0 : F) < sq V_port_c + sq V_port_s := by
    cases h_port_nz with
    | inl hvc => exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hvc) (sq_nonneg V_port_s)
    | inr hvs => exact add_pos_of_nonneg_of_pos (sq_nonneg V_port_c) (sq_pos_of_ne_zero hvs)
  have hVsq_ne : sq V_port_c + sq V_port_s ≠ 0 := ne_of_gt hVsq_pos
  have h_ic_0 : I_c = G_in * V_port_c - B_in * V_port_s + 0 * V_port_s := by
    rw [zero_mul, add_zero]
    exact h_adm_c
  have h_is_0 : I_s = G_in * V_port_s + B_in * V_port_c - 0 * V_port_c := by
    rw [zero_mul, sub_zero]
    exact h_adm_s
  have h_port_real :
      dot phi_c J_port_c + dot phi_s J_port_s = G_in * (sq V_port_c + sq V_port_s) := by
    rw [m37_one_port_dot_excitation phi_c J_port_c v_plus v_minus I_c hJc,
        m37_one_port_dot_excitation phi_s J_port_s v_plus v_minus I_s hJs]
    show V_port_c * I_c + V_port_s * I_s = G_in * (sq V_port_c + sq V_port_s)
    rw [h_ic_0, h_is_0]
    exact m37_brune_branch_real_power G_in B_in 0 V_port_c V_port_s
  have h_port_reac :
      dot phi_s J_port_c - dot phi_c J_port_s = -(B_in * (sq V_port_c + sq V_port_s)) := by
    rw [m37_one_port_dot_excitation phi_s J_port_c v_plus v_minus I_c hJc,
        m37_one_port_dot_excitation phi_c J_port_s v_plus v_minus I_s hJs]
    show V_port_s * I_c - V_port_c * I_s = -(B_in * (sq V_port_c + sq V_port_s))
    rw [h_ic_0, h_is_0, m37_brune_branch_reactive_power G_in B_in 0 V_port_c V_port_s,
        zero_mul, sub_eq_add_neg, zero_add]
  have hG_eq :
      G_in = finSum E (fun e => G_e e * (sq (v_c e) + sq (v_s e))) / (sq V_port_c + sq V_port_s) := by
    apply (eq_div_iff_mul_eq hVsq_ne).mpr
    rw [mul_comm (sq V_port_c + sq V_port_s) G_in, ← h_port_real]
    exact h_net.1
  have hG_in_nn : (0 : F) ≤ G_in := by
    rw [hG_eq]
    rw [← h_net.1]
    exact m37_div_nonneg h_net.2.1 hVsq_pos
  have hB_eq :
      B_in = ((4 * w) * (W_elec_avg - W_mag_avg)) / (sq V_port_c + sq V_port_s) := by
    apply (eq_div_iff_mul_eq hVsq_ne).mpr
    rw [mul_comm (sq V_port_c + sq V_port_s) B_in]
    have h_neg_eq :
        -(B_in * (sq V_port_c + sq V_port_s)) = -((4 * w) * (W_elec_avg - W_mag_avg)) := by
      rw [← h_port_reac, h_net.2.2.2.1, ← mul_neg (4 * w), neg_sub]
    calc B_in * (sq V_port_c + sq V_port_s)
      _ = -(-(B_in * (sq V_port_c + sq V_port_s))) := (neg_neg _).symm
      _ = -(-((4 * w) * (W_elec_avg - W_mag_avg))) := by rw [h_neg_eq]
      _ = (4 * w) * (W_elec_avg - W_mag_avg) := neg_neg _
  exact ⟨hG_in_nn, hG_eq, hB_eq⟩

/-- **Theorem 37.9 (`emergent_quadrature_parallel_lc_tank_synthesizes_foster`)**:
    **Exact Quadrature-to-Foster Tank Synthesis Bridge**:
    Inverting the real cosine/sine quadrature admittance equations of a lossless (`G_tank = 0`)
    parallel `(C_tank, Gamma_L_tank)` branch (`C_tank ≠ 0`, `w ≠ 0`,
    `Gamma_L_tank / C_tank - sq w ≠ 0`) yields the exact Foster partial-fraction tank reactance
    `X_tank = fosterTankReactance (1 / (2 * C_tank)) (Gamma_L_tank / C_tank) w`
    with quadrature impedance equations `v_c = -(X_tank * i_s)` and `v_s = X_tank * i_c`! -/
theorem emergent_quadrature_parallel_lc_tank_synthesizes_foster
    {C_tank Gamma_L_tank w v_c v_s i_c i_s : F}
    (hC : C_tank ≠ 0) (hw : w ≠ 0)
    (hpole : Gamma_L_tank / C_tank - sq w ≠ 0)
    (h_ic : i_c = (0 : F) * v_c - w * C_tank * v_s + (Gamma_L_tank / w) * v_s)
    (h_is : i_s = (0 : F) * v_s + w * C_tank * v_c - (Gamma_L_tank / w) * v_c) :
    let alpha := (1 : F) / (2 * C_tank)
    let w_res_sq := Gamma_L_tank / C_tank
    let X_tank := fosterTankReactance alpha w_res_sq w
    v_c = -(X_tank * i_s) ∧ v_s = X_tank * i_c := by
  intro alpha w_res_sq X_tank
  have h2C_ne : 2 * C_tank ≠ 0 := mul_ne_zero two_ne_zero hC
  let B_net := (Gamma_L_tank / w) - (w * C_tank)
  have h_ic_b : i_c = B_net * v_s := by
    rw [h_ic, zero_mul, sub_eq_add_neg 0 _, zero_add,
        add_comm (-(w * C_tank * v_s)) ((Gamma_L_tank / w) * v_s),
        ← sub_eq_add_neg, ← sub_mul]
  have h_is_b : i_s = -(B_net * v_c) := by
    rw [h_is, zero_mul, zero_add,
        ← neg_sub ((Gamma_L_tank / w) * v_c) ((w * C_tank) * v_c), ← sub_mul]
  have h_BX_one : X_tank * B_net = 1 := by
    unfold X_tank fosterTankReactance alpha w_res_sq B_net
    have h2alpha : 2 * ((1 : F) / (2 * C_tank)) = (1 : F) / C_tank := by
      apply (eq_div_iff_mul_eq hC).mpr
      calc C_tank * (2 * ((1 : F) / (2 * C_tank)))
        _ = (2 * C_tank) * ((1 : F) / (2 * C_tank)) := by
            rw [← mul_assoc C_tank 2 _, mul_comm C_tank 2]
        _ = 1 := mul_div_cancel_left 1 h2C_ne
    have hB_frac : (Gamma_L_tank / w) - (w * C_tank) =
        (C_tank * (Gamma_L_tank / C_tank - sq w)) / w := by
      apply (eq_div_iff_mul_eq hw).mpr
      calc w * ((Gamma_L_tank / w) - (w * C_tank))
        _ = w * (Gamma_L_tank / w) - w * (w * C_tank) := mul_sub w _ _
        _ = Gamma_L_tank - C_tank * sq w := by
            unfold sq
            rw [mul_div_cancel_left _ hw, ← mul_assoc w w C_tank, mul_comm (w * w) C_tank]
        _ = C_tank * (Gamma_L_tank / C_tank) - C_tank * sq w := by
            rw [mul_div_cancel_left _ hC]
        _ = C_tank * (Gamma_L_tank / C_tank - sq w) := (mul_sub C_tank _ _).symm
    let D := Gamma_L_tank / C_tank - sq w
    have h_num : (((1 : F) / C_tank) * w) * (C_tank * D) = D * w := by
      calc (((1 : F) / C_tank) * w) * (C_tank * D)
        _ = (((1 : F) / C_tank) * C_tank) * (w * D) :=
            mul_mul_mul_comm ((1 : F) / C_tank) w C_tank D
        _ = 1 * (D * w) := by rw [div_mul_cancel 1 hC, mul_comm w D]
        _ = D * w := one_mul (D * w)
    rw [h2alpha, hB_frac, m37_div_mul_div _ D _ w hpole hw, h_num]
    exact m37_div_self (mul_ne_zero hpole hw)
  refine ⟨?_, ?_⟩
  · calc v_c
      _ = 1 * v_c := (one_mul v_c).symm
      _ = (X_tank * B_net) * v_c := by rw [h_BX_one]
      _ = X_tank * (B_net * v_c) := mul_assoc X_tank B_net v_c
      _ = -(X_tank * (-(B_net * v_c))) := by rw [mul_neg, neg_neg]
      _ = -(X_tank * i_s) := by rw [← h_is_b]
  · calc v_s
      _ = 1 * v_s := (one_mul v_s).symm
      _ = (X_tank * B_net) * v_s := by rw [h_BX_one]
      _ = X_tank * (B_net * v_s) := mul_assoc X_tank B_net v_s
      _ = X_tank * i_c := by rw [← h_ic_b]

end FosterReactanceAndBrunePositiveRealModule
