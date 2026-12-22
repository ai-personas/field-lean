/-! ## Module 33: Emergent Time-Reversal-Breaking Lorentz Hall Effect, Lossless Non-Reciprocal Tellegen Gyrator, Capacitor-to-Inductor Dual Synthesis, & 3-Port Chiral Circulator Unidirectionality -/

section NonReciprocalHallGyratorCirculatorModule

variable {F : Type u} [OrderedField F]

/-- Local algebraic helper: `2 * x = x + x` over any `OrderedField F`. -/
private theorem m30_two_mul (x : F) : 2 * x = x + x := by
  show (1 + 1) * x = x + x
  rw [add_mul, one_mul]

/-- Local algebraic helper: left-cancellation of `(2 : F)` in `OrderedField F`. -/
theorem m30_eq_of_two_mul_eq {a b : F} (h : 2 * a = 2 * b) : a = b := by
  apply eq_of_mul_right_cancel two_ne_zero
  rw [mul_comm a 2, h, mul_comm 2 b]

/-- Local algebraic helper: `sq (a * b) = sq a * sq b`. -/
private theorem m30_sq_mul (a b : F) : sq (a * b) = sq a * sq b :=
  mul_mul_mul_comm a b a b

/-- Local algebraic helper: `(s + d) - (s - d) = 2 * d`. -/
private theorem m30_add_sub_sub_cancel (s d : F) : (s + d) - (s - d) = 2 * d := by
  calc (s + d) - (s - d)
    _ = (s + d) + (-(s + (-d))) := by rw [sub_eq_add_neg (s + d) (s - d), sub_eq_add_neg s d]
    _ = (s + d) + ((-s) + d) := by rw [neg_add, neg_neg]
    _ = (s + (-s)) + (d + d) := add_add_add_comm s d (-s) d
    _ = 0 + (d + d) := by rw [add_neg_cancel]
    _ = d + d := zero_add (d + d)
    _ = 2 * d := (m30_two_mul d).symm

/-- Local algebraic helper: `(g * x) / g = x` for `g ≠ 0`. -/
private theorem m30_mul_div_cancel_left_ne (x : F) {g : F} (hg : g ≠ 0) : (g * x) / g = x := by
  rw [mul_comm g x, mul_div_cancel_right x hg]

/-- Local algebraic helper: cyclic 3-port wave numerator identity `y - (z - x) = x + (y - z)`. -/
theorem m30_cyclic_wave_id (x y z : F) : y - (z - x) = x + (y - z) := by
  calc y - (z - x)
    _ = y + (-(z - x)) := sub_eq_add_neg y (z - x)
    _ = y + (x - z) := by rw [neg_sub]
    _ = y + (x + (-z)) := by rw [sub_eq_add_neg x z]
    _ = (y + x) + (-z) := (add_assoc y x (-z)).symm
    _ = (x + y) + (-z) := by rw [add_comm y x]
    _ = x + (y + (-z)) := add_assoc x y (-z)
    _ = x + (y - z) := by rw [← sub_eq_add_neg y z]

/-- Local bilinear Lorentz-Drude Hall reaction decomposition:
    `Ex_A * Jx_B + Ey_A * Jy_B = eta * (Jx_A * Jx_B + Jy_A * Jy_B) + (R_H * B_ext) * (Jx_A * Jy_B - Jy_A * Jx_B)`
    separating the symmetric longitudinal Ohmic dot product from the skew-symmetric 2D magnetic
    cross-product area `J_A × J_B`. -/
theorem m30_hall_bilinear_expand {eta R_H B_ext Jx_A Jy_A Jx_B Jy_B Ex_A Ey_A : F}
    (hEx : Ex_A = eta * Jx_A - R_H * B_ext * Jy_A)
    (hEy : Ey_A = R_H * B_ext * Jx_A + eta * Jy_A) :
    Ex_A * Jx_B + Ey_A * Jy_B =
      eta * (Jx_A * Jx_B + Jy_A * Jy_B) +
        (R_H * B_ext) * (Jx_A * Jy_B - Jy_A * Jx_B) := by
  let K := R_H * B_ext
  have p1 : Ex_A * Jx_B = eta * (Jx_A * Jx_B) + (-(K * (Jy_A * Jx_B))) := by
    rw [hEx, sub_mul, mul_assoc eta Jx_A Jx_B, mul_assoc K Jy_A Jx_B, sub_eq_add_neg]
  have p2 : Ey_A * Jy_B = eta * (Jy_A * Jy_B) + K * (Jx_A * Jy_B) := by
    rw [hEy, add_mul, add_comm, mul_assoc eta Jy_A Jy_B, mul_assoc K Jx_A Jy_B]
  calc Ex_A * Jx_B + Ey_A * Jy_B
    _ = (eta * (Jx_A * Jx_B) + (-(K * (Jy_A * Jx_B)))) +
          (eta * (Jy_A * Jy_B) + K * (Jx_A * Jy_B)) := by rw [p1, p2]
    _ = (eta * (Jx_A * Jx_B) + eta * (Jy_A * Jy_B)) +
          ((-(K * (Jy_A * Jx_B))) + K * (Jx_A * Jy_B)) :=
        add_add_add_comm _ _ _ _
    _ = eta * (Jx_A * Jx_B + Jy_A * Jy_B) +
          (K * (Jx_A * Jy_B) - K * (Jy_A * Jx_B)) := by
        rw [← mul_add, add_comm (-(K * (Jy_A * Jx_B))) (K * (Jx_A * Jy_B)), ← sub_eq_add_neg]
    _ = eta * (Jx_A * Jx_B + Jy_A * Jy_B) + K * (Jx_A * Jy_B - Jy_A * Jx_B) := by
        rw [← mul_sub]

/-- **Theorem 33.1 (`emergent_lorentz_hall_zero_magnetic_work`)**:
    From the raw 2D Lorentz-Drude magnetoresistivity / Hall force law
    `Ex = eta * Jx - R_H * B_ext * Jy` and `Ey = R_H * B_ext * Jx + eta * Jy` ALONE:
    1. The transverse Lorentz-Hall magnetic force performs **identically ZERO work**:
       `Ex * Jx + Ey * Jy = eta * (sq Jx + sq Jy)` completely independent of `R_H` and `B_ext`;
    2. Passive thermodynamic Joule nonnegativity (`0 ≤ Ex * Jx + Ey * Jy`) holds for `0 ≤ eta`
       under arbitrarily strong magnetic fields `B_ext`; and
    3. Strict Joule dissipation (`0 < Ex * Jx + Ey * Jy`) holds whenever `0 < eta` and `(Jx, Jy) ≠ (0, 0)`. -/
theorem emergent_lorentz_hall_zero_magnetic_work {eta R_H B_ext Jx Jy Ex Ey : F}
    (hEx : Ex = eta * Jx - R_H * B_ext * Jy)
    (hEy : Ey = R_H * B_ext * Jx + eta * Jy) :
    (Ex * Jx + Ey * Jy = eta * (sq Jx + sq Jy)) ∧
    ((0 : F) ≤ eta → (0 : F) ≤ Ex * Jx + Ey * Jy) ∧
    ((0 : F) < eta → (Jx ≠ 0 ∨ Jy ≠ 0) → (0 : F) < Ex * Jx + Ey * Jy) := by
  have h_work : Ex * Jx + Ey * Jy = eta * (sq Jx + sq Jy) := by
    calc Ex * Jx + Ey * Jy
      _ = eta * (Jx * Jx + Jy * Jy) + (R_H * B_ext) * (Jx * Jy - Jy * Jx) :=
          m30_hall_bilinear_expand hEx hEy
      _ = eta * (sq Jx + sq Jy) + (R_H * B_ext) * 0 := by
          unfold sq
          rw [mul_comm Jy Jx, sub_self]
      _ = eta * (sq Jx + sq Jy) := by rw [mul_zero, add_zero]
  refine ⟨h_work, ?_, ?_⟩
  · intro heta
    rw [h_work]
    exact mul_nonneg heta (add_nonneg (sq_nonneg Jx) (sq_nonneg Jy))
  · intro heta_pos hJ_ne
    rw [h_work]
    have h_norm_pos : (0 : F) < sq Jx + sq Jy := by
      cases hJ_ne with
      | inl hJx => exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hJx) (sq_nonneg Jy)
      | inr hJy => exact add_pos_of_nonneg_of_pos (sq_nonneg Jx) (sq_pos_of_ne_zero hJy)
    exact OrderedField.mul_pos heta_pos h_norm_pos

/-- **Theorem 33.2 (`emergent_hall_reciprocity_breaking_exact`)**:
    **Strict Violation of Rayleigh-Carson Reciprocity in a Fixed Magnetic Field**:
    Comparing two transport states `A` and `B` of the same 2D Hall bar at fixed `B_ext`:
    1. The reciprocal reaction defect equals twice the Hall gyrotropy times the signed 2D current
       parallelogram area:
       `(Ex_A * Jx_B + Ey_A * Jy_B) - (Ex_B * Jx_A + Ey_B * Jy_A) = 2 * (R_H * B_ext) * (Jx_A * Jy_B - Jy_A * Jx_B)`;
    2. Whenever `R_H ≠ 0`, `B_ext ≠ 0`, and `(Jx_A, Jy_A)` and `(Jx_B, Jy_B)` span a non-zero area
       (`Jx_A * Jy_B - Jy_A * Jx_B ≠ 0`), Rayleigh-Carson reciprocity is **strictly violated**:
       `(Ex_A * Jx_B + Ey_A * Jy_B) - (Ex_B * Jx_A + Ey_B * Jy_A) ≠ 0` and
       `Ex_A * Jx_B + Ey_A * Jy_B ≠ Ex_B * Jx_A + Ey_B * Jy_A`. -/
theorem emergent_hall_reciprocity_breaking_exact
    {eta R_H B_ext Jx_A Jy_A Ex_A Ey_A Jx_B Jy_B Ex_B Ey_B : F}
    (hEx_A : Ex_A = eta * Jx_A - R_H * B_ext * Jy_A)
    (hEy_A : Ey_A = R_H * B_ext * Jx_A + eta * Jy_A)
    (hEx_B : Ex_B = eta * Jx_B - R_H * B_ext * Jy_B)
    (hEy_B : Ey_B = R_H * B_ext * Jx_B + eta * Jy_B) :
    ((Ex_A * Jx_B + Ey_A * Jy_B) - (Ex_B * Jx_A + Ey_B * Jy_A) =
      2 * (R_H * B_ext) * (Jx_A * Jy_B - Jy_A * Jx_B)) ∧
    (R_H ≠ 0 → B_ext ≠ 0 → Jx_A * Jy_B - Jy_A * Jx_B ≠ 0 →
      ((Ex_A * Jx_B + Ey_A * Jy_B) - (Ex_B * Jx_A + Ey_B * Jy_A) ≠ 0 ∧
       Ex_A * Jx_B + Ey_A * Jy_B ≠ Ex_B * Jx_A + Ey_B * Jy_A)) := by
  let S := eta * (Jx_A * Jx_B + Jy_A * Jy_B)
  let D := (R_H * B_ext) * (Jx_A * Jy_B - Jy_A * Jx_B)
  have hAB : Ex_A * Jx_B + Ey_A * Jy_B = S + D :=
    m30_hall_bilinear_expand hEx_A hEy_A
  have h_area_swap : Jx_B * Jy_A - Jy_B * Jx_A = -(Jx_A * Jy_B - Jy_A * Jx_B) := by
    rw [mul_comm Jx_B Jy_A, mul_comm Jy_B Jx_A, ← neg_sub (Jx_A * Jy_B) (Jy_A * Jx_B)]
  have hBA : Ex_B * Jx_A + Ey_B * Jy_A = S - D := by
    calc Ex_B * Jx_A + Ey_B * Jy_A
      _ = eta * (Jx_B * Jx_A + Jy_B * Jy_A) + (R_H * B_ext) * (Jx_B * Jy_A - Jy_B * Jx_A) :=
          m30_hall_bilinear_expand hEx_B hEy_B
      _ = S + (R_H * B_ext) * (-(Jx_A * Jy_B - Jy_A * Jx_B)) := by
          rw [mul_comm Jx_B Jx_A, mul_comm Jy_B Jy_A, h_area_swap]
      _ = S - D := by rw [mul_neg, ← sub_eq_add_neg]
  have h_defect :
      (Ex_A * Jx_B + Ey_A * Jy_B) - (Ex_B * Jx_A + Ey_B * Jy_A) =
        2 * (R_H * B_ext) * (Jx_A * Jy_B - Jy_A * Jx_B) := by
    calc (Ex_A * Jx_B + Ey_A * Jy_B) - (Ex_B * Jx_A + Ey_B * Jy_A)
      _ = (S + D) - (S - D) := by rw [hAB, hBA]
      _ = 2 * D := m30_add_sub_sub_cancel S D
      _ = 2 * (R_H * B_ext) * (Jx_A * Jy_B - Jy_A * Jx_B) :=
          (mul_assoc 2 (R_H * B_ext) (Jx_A * Jy_B - Jy_A * Jx_B)).symm
  refine ⟨h_defect, ?_⟩
  intro hRH hB h_area
  have h_rhs_ne : 2 * (R_H * B_ext) * (Jx_A * Jy_B - Jy_A * Jx_B) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero hRH hB)) h_area
  have h_diff_ne : (Ex_A * Jx_B + Ey_A * Jy_B) - (Ex_B * Jx_A + Ey_B * Jy_A) ≠ 0 := by
    rw [h_defect]
    exact h_rhs_ne
  refine ⟨h_diff_ne, ?_⟩
  intro heq
  apply h_diff_ne
  rw [heq, sub_self]

/-- **Theorem 33.3 (`emergent_onsager_casimir_field_reversal_reciprocity`)**:
    **Emergent Onsager-Casimir Magnetic-Field-Reversal Reciprocity**:
    Comparing experiment `A` in external magnetic field `+B_ext` against experiment `B` in the
    time-reversed magnetic field `-B_ext` restores **exact** microscopic reciprocity:
    `Ex_A(+B_ext) * Jx_B + Ey_A(+B_ext) * Jy_B = Ex_B(-B_ext) * Jx_A + Ey_B(-B_ext) * Jy_A`. -/
theorem emergent_onsager_casimir_field_reversal_reciprocity
    {eta R_H B_ext Jx_A Jy_A Ex_A Ey_A Jx_B Jy_B Ex_B_rev Ey_B_rev : F}
    (hEx_A : Ex_A = eta * Jx_A - R_H * B_ext * Jy_A)
    (hEy_A : Ey_A = R_H * B_ext * Jx_A + eta * Jy_A)
    (hEx_B_rev : Ex_B_rev = eta * Jx_B - R_H * (-B_ext) * Jy_B)
    (hEy_B_rev : Ey_B_rev = R_H * (-B_ext) * Jx_B + eta * Jy_B) :
    Ex_A * Jx_B + Ey_A * Jy_B = Ex_B_rev * Jx_A + Ey_B_rev * Jy_A := by
  have hAB := m30_hall_bilinear_expand (Jx_B := Jx_B) (Jy_B := Jy_B) hEx_A hEy_A
  have hBA_rev := m30_hall_bilinear_expand (Jx_B := Jx_A) (Jy_B := Jy_A) hEx_B_rev hEy_B_rev
  have h_area_swap : Jx_B * Jy_A - Jy_B * Jx_A = -(Jx_A * Jy_B - Jy_A * Jx_B) := by
    rw [mul_comm Jx_B Jy_A, mul_comm Jy_B Jx_A, ← neg_sub (Jx_A * Jy_B) (Jy_A * Jx_B)]
  calc Ex_A * Jx_B + Ey_A * Jy_B
    _ = eta * (Jx_A * Jx_B + Jy_A * Jy_B) +
          (R_H * B_ext) * (Jx_A * Jy_B - Jy_A * Jx_B) := hAB
    _ = eta * (Jx_B * Jx_A + Jy_B * Jy_A) +
          (-(R_H * B_ext)) * (-(Jx_A * Jy_B - Jy_A * Jx_B)) := by
        rw [mul_comm Jx_A Jx_B, mul_comm Jy_A Jy_B, neg_mul_neg]
    _ = eta * (Jx_B * Jx_A + Jy_B * Jy_A) +
          (R_H * (-B_ext)) * (Jx_B * Jy_A - Jy_B * Jx_A) := by
        rw [mul_neg R_H B_ext, h_area_swap]
    _ = Ex_B_rev * Jx_A + Ey_B_rev * Jy_A := hBA_rev.symm

/-- **Theorem 33.4 (`emergent_hall_bar_vs_corbino_geometric_magnetoresistance`)**:
    **Boundary-Topology Duality — Open Hall Bar (`Jy = 0`) vs. Closed Corbino Disk (`Ey = 0`)**:
    From the SAME local 2D Lorentz-Drude law `E = eta * J + R_H * (B_ext × J)` (`0 < eta`):
    1. In an insulating-edge **Hall bar** (`Jy = 0`), transverse charge accumulation builds up the
       Hall field `Ey_bar = R_H * B_ext * Jx` to cancel Lorentz deflection, leaving longitudinal
       resistivity completely unchanged (`Ex_bar = eta * Jx`, zero classical longitudinal magnetoresistance);
    2. In an annular **Corbino disk** (`Ey = 0`), the shorted azimuthal loop permits circulating Hall
       current `Jy_corb = (-(R_H * B_ext * Jx)) / eta`, inflating the radial electric field to
       `Ex_corb = (eta + sq (R_H * B_ext) / eta) * Jx` with **strictly positive geometric magnetoresistance**
       `0 < Ex_corb * Jx - Ex_bar * Jx` whenever `R_H ≠ 0`, `B_ext ≠ 0`, and `Jx ≠ 0`. -/
theorem emergent_hall_bar_vs_corbino_geometric_magnetoresistance
    {eta R_H B_ext Jx Ex_bar Ey_bar Jy_corb Ex_corb : F}
    (heta : (0 : F) < eta)
    (hEx_bar : Ex_bar = eta * Jx - R_H * B_ext * 0)
    (hEy_bar : Ey_bar = R_H * B_ext * Jx + eta * 0)
    (hEx_corb : Ex_corb = eta * Jx - R_H * B_ext * Jy_corb)
    (hEy_corb : (0 : F) = R_H * B_ext * Jx + eta * Jy_corb) :
    (Ex_bar = eta * Jx ∧ Ey_bar = R_H * B_ext * Jx) ∧
    (Jy_corb = (-(R_H * B_ext * Jx)) / eta ∧
     Ex_corb = (eta + sq (R_H * B_ext) / eta) * Jx ∧
     Ex_corb * Jx - Ex_bar * Jx = (sq (R_H * B_ext) / eta) * sq Jx) ∧
    (R_H ≠ 0 → B_ext ≠ 0 → Jx ≠ 0 → (0 : F) < Ex_corb * Jx - Ex_bar * Jx) := by
  have heta_ne : eta ≠ 0 := ne_of_gt heta
  have h_bar_x : Ex_bar = eta * Jx := by
    rw [hEx_bar, mul_zero, sub_zero]
  have h_bar_y : Ey_bar = R_H * B_ext * Jx := by
    rw [hEy_bar, mul_zero, add_zero]
  have h_eta_Jy : eta * Jy_corb = -(R_H * B_ext * Jx) :=
    eq_neg_of_add_eq_zero hEy_corb.symm
  have h_Jy_corb : Jy_corb = (-(R_H * B_ext * Jx)) / eta :=
    (eq_div_iff_mul_eq heta_ne).mpr h_eta_Jy
  have h_Ex_corb : Ex_corb = (eta + sq (R_H * B_ext) / eta) * Jx := by
    apply eq_of_mul_right_cancel heta_ne
    have h_lhs : Ex_corb * eta = (sq eta + sq (R_H * B_ext)) * Jx := by
      calc Ex_corb * eta
        _ = (eta * Jx) * eta - ((R_H * B_ext) * Jy_corb) * eta := by
            rw [hEx_corb, sub_mul]
        _ = (eta * eta) * Jx - (R_H * B_ext) * (eta * Jy_corb) := by
            rw [mul_assoc eta Jx eta, mul_comm Jx eta, ← mul_assoc eta eta Jx,
                mul_assoc (R_H * B_ext) Jy_corb eta, mul_comm Jy_corb eta]
        _ = sq eta * Jx - (R_H * B_ext) * (-((R_H * B_ext) * Jx)) := by
            unfold sq
            rw [h_eta_Jy]
        _ = sq eta * Jx + ((R_H * B_ext) * (R_H * B_ext)) * Jx := by
            rw [mul_neg, sub_eq_add_neg, neg_neg, ← mul_assoc (R_H * B_ext) (R_H * B_ext) Jx]
        _ = (sq eta + sq (R_H * B_ext)) * Jx := by
            unfold sq
            rw [← add_mul]
    have h_rhs : ((eta + sq (R_H * B_ext) / eta) * Jx) * eta =
        (sq eta + sq (R_H * B_ext)) * Jx := by
      calc ((eta + sq (R_H * B_ext) / eta) * Jx) * eta
        _ = ((eta + sq (R_H * B_ext) / eta) * eta) * Jx := by
            rw [mul_assoc _ Jx eta, mul_comm Jx eta, ← mul_assoc]
        _ = (eta * eta + (sq (R_H * B_ext) / eta) * eta) * Jx := by rw [add_mul]
        _ = (sq eta + sq (R_H * B_ext)) * Jx := by
            unfold sq
            rw [div_mul_cancel _ heta_ne]
    exact h_lhs.trans h_rhs.symm
  have h_excess : Ex_corb * Jx - Ex_bar * Jx = (sq (R_H * B_ext) / eta) * sq Jx := by
    calc Ex_corb * Jx - Ex_bar * Jx
      _ = ((eta + sq (R_H * B_ext) / eta) * Jx) * Jx - (eta * Jx) * Jx := by
          rw [h_Ex_corb, h_bar_x]
      _ = (eta + sq (R_H * B_ext) / eta) * sq Jx - eta * sq Jx := by
          rw [mul_assoc (eta + sq (R_H * B_ext) / eta) Jx Jx, mul_assoc eta Jx Jx]
          rfl
      _ = ((eta + sq (R_H * B_ext) / eta) - eta) * sq Jx := (sub_mul _ _ _).symm
      _ = (sq (R_H * B_ext) / eta) * sq Jx := by
          rw [add_comm eta (sq (R_H * B_ext) / eta), add_sub_cancel]
  refine ⟨⟨h_bar_x, h_bar_y⟩, ⟨h_Jy_corb, h_Ex_corb, h_excess⟩, ?_⟩
  intro hRH hB hJx
  rw [h_excess]
  exact OrderedField.mul_pos
    (div_pos (sq_pos_of_ne_zero (mul_ne_zero hRH hB)) heta)
    (sq_pos_of_ne_zero hJx)

/-- **Theorem 33.5 (`emergent_gyrator_lossless_passivity`)**:
    **Tellegen's 2-Port Hall Gyrator Instantaneous Losslessness**:
    For any 2-port Hall gyrator `i1 = g_H * v2`, `i2 = -(g_H * v1)`, total instantaneous 2-port
    power vanishes identically (`v1 * i1 + v2 * i2 = 0`) for all `(g_H, v1, v2)`. -/
theorem emergent_gyrator_lossless_passivity {g_H v1 v2 i1 i2 : F}
    (hi1 : i1 = g_H * v2)
    (hi2 : i2 = -(g_H * v1)) :
    v1 * i1 + v2 * i2 = 0 := by
  have h_swap : v2 * (g_H * v1) = v1 * (g_H * v2) := by
    calc v2 * (g_H * v1)
      _ = (v2 * g_H) * v1 := (mul_assoc v2 g_H v1).symm
      _ = v1 * (v2 * g_H) := mul_comm (v2 * g_H) v1
      _ = v1 * (g_H * v2) := by rw [mul_comm v2 g_H]
  rw [hi1, hi2, mul_neg, h_swap, add_neg_cancel]

/-- **Theorem 33.6 (`emergent_gyrator_antireciprocity_and_inversion`)**:
    **Gyrator Skew-Adjoint Anti-Reciprocity & Ohmic Impedance Inversion**:
    1. Any 2-port Hall gyrator is strictly anti-reciprocal:
       `(v1_A * i1_B + v2_A * i2_B) + (v1_B * i1_A + v2_B * i2_A) = 0`;
    2. Terminating port 2 in an Ohmic resistor `v2 = R_L * (-i2)` synthesizes exact dual input
       conductance `i1 = (sq g_H * R_L) * v1` at port 1, strictly positive (`0 < sq g_H * R_L`)
       whenever `g_H ≠ 0` and `0 < R_L`. -/
theorem emergent_gyrator_antireciprocity_and_inversion
    {g_H v1_A v2_A i1_A i2_A v1_B v2_B i1_B i2_B R_L : F}
    (hi1_A : i1_A = g_H * v2_A)
    (hi2_A : i2_A = -(g_H * v1_A))
    (hi1_B : i1_B = g_H * v2_B)
    (hi2_B : i2_B = -(g_H * v1_B)) :
    ((v1_A * i1_B + v2_A * i2_B) + (v1_B * i1_A + v2_B * i2_A) = 0) ∧
    (v2_A = R_L * (-i2_A) → i1_A = (sq g_H * R_L) * v1_A) ∧
    (g_H ≠ 0 → (0 : F) < R_L → (0 : F) < sq g_H * R_L) := by
  have h_pair1 : v1_A * (g_H * v2_B) + v2_B * (-(g_H * v1_A)) = 0 :=
    emergent_gyrator_lossless_passivity rfl rfl
  have h_pair2 : v1_B * (g_H * v2_A) + v2_A * (-(g_H * v1_B)) = 0 :=
    emergent_gyrator_lossless_passivity rfl rfl
  have h_anti : (v1_A * i1_B + v2_A * i2_B) + (v1_B * i1_A + v2_B * i2_A) = 0 := by
    rw [hi1_A, hi2_A, hi1_B, hi2_B]
    calc (v1_A * (g_H * v2_B) + v2_A * (-(g_H * v1_B))) +
           (v1_B * (g_H * v2_A) + v2_B * (-(g_H * v1_A)))
      _ = (v1_A * (g_H * v2_B) + v1_B * (g_H * v2_A)) +
            (v2_A * (-(g_H * v1_B)) + v2_B * (-(g_H * v1_A))) :=
          add_add_add_comm _ _ _ _
      _ = (v1_A * (g_H * v2_B) + v1_B * (g_H * v2_A)) +
            (v2_B * (-(g_H * v1_A)) + v2_A * (-(g_H * v1_B))) := by
          rw [add_comm (v2_A * (-(g_H * v1_B))) (v2_B * (-(g_H * v1_A)))]
      _ = (v1_A * (g_H * v2_B) + v2_B * (-(g_H * v1_A))) +
            (v1_B * (g_H * v2_A) + v2_A * (-(g_H * v1_B))) :=
          add_add_add_comm _ _ _ _
      _ = 0 := by rw [h_pair1, h_pair2, add_zero]
  refine ⟨h_anti, ?_, ?_⟩
  · intro h_load
    calc i1_A
      _ = g_H * (R_L * (-(-(g_H * v1_A)))) := by rw [hi1_A, h_load, hi2_A]
      _ = g_H * (R_L * (g_H * v1_A)) := by rw [neg_neg]
      _ = g_H * ((R_L * g_H) * v1_A) := by rw [← mul_assoc R_L g_H v1_A]
      _ = (g_H * (g_H * R_L)) * v1_A := by rw [mul_comm R_L g_H, ← mul_assoc]
      _ = (sq g_H * R_L) * v1_A := by
          unfold sq
          rw [← mul_assoc g_H g_H R_L]
  · intro hg hRL
    exact OrderedField.mul_pos (sq_pos_of_ne_zero hg) hRL

/-- **Theorem 33.7 (`emergent_gyrator_capacitor_synthesizes_inductor`)**:
    **Emergent Capacitor-to-Inductor Dual Synthesis via Tellegen's Hall Gyrator**:
    When port 2 of a lossless Hall gyrator (`i1 = g_H * v2`, `i2 = -(g_H * v1)`, `g_H ≠ 0`)
    terminates into a pure electrostatic capacitor `C * (v2_1 - v2_0) = dt * (-i2_bar)` (`0 < C`):
    1. Port 1 obeys **Faraday's exact discrete inductor law** `(C / sq g_H) * (i1_1 - i1_0) = dt * v1_bar`
       with synthesized effective inductance `L_eq = C / sq g_H`;
    2. The synthesized inductance is strictly positive (`0 < C / sq g_H`);
    3. Synthesized magnetic inductor energy at port 1 equals electrostatic capacitor energy at port 2
       identically (`((C / sq g_H) * sq i1) / 2 = (C * sq v2) / 2` at both step endpoints); and
    4. Discrete midpoint inductor energy increment equals exact port-1 electrical work
       `dt * (v1_bar * ((i1_1 + i1_0) / 2))`. -/
theorem emergent_gyrator_capacitor_synthesizes_inductor
    {g_H C dt v1_bar v2_0 v2_1 i1_0 i1_1 i2_bar : F}
    (hg : g_H ≠ 0)
    (hC : (0 : F) < C)
    (hi1_0 : i1_0 = g_H * v2_0)
    (hi1_1 : i1_1 = g_H * v2_1)
    (hi2_bar : i2_bar = -(g_H * v1_bar))
    (h_cap : C * (v2_1 - v2_0) = dt * (-i2_bar)) :
    ((C / sq g_H) * (i1_1 - i1_0) = dt * v1_bar) ∧
    ((0 : F) < C / sq g_H) ∧
    (((C / sq g_H) * sq i1_0) / 2 = (C * sq v2_0) / 2) ∧
    (((C / sq g_H) * sq i1_1) / 2 = (C * sq v2_1) / 2) ∧
    (((C / sq g_H) * sq i1_1) / 2 - ((C / sq g_H) * sq i1_0) / 2 =
      dt * (v1_bar * ((i1_1 + i1_0) / 2))) := by
  have h_sq_pos : (0 : F) < sq g_H := sq_pos_of_ne_zero hg
  have h_sq_ne : sq g_H ≠ 0 := ne_of_gt h_sq_pos
  have hL_pos : (0 : F) < C / sq g_H := div_pos hC h_sq_pos
  have h_faraday : (C / sq g_H) * (i1_1 - i1_0) = dt * v1_bar := by
    apply eq_of_mul_right_cancel hg
    calc ((C / sq g_H) * (i1_1 - i1_0)) * g_H
      _ = ((C / sq g_H) * (g_H * (v2_1 - v2_0))) * g_H := by
          rw [hi1_1, hi1_0, ← mul_sub]
      _ = (C / sq g_H) * ((g_H * (v2_1 - v2_0)) * g_H) :=
          mul_assoc (C / sq g_H) _ g_H
      _ = (C / sq g_H) * (sq g_H * (v2_1 - v2_0)) := by
          unfold sq
          rw [mul_assoc g_H (v2_1 - v2_0) g_H, mul_comm (v2_1 - v2_0) g_H,
              ← mul_assoc g_H g_H (v2_1 - v2_0)]
      _ = ((C / sq g_H) * sq g_H) * (v2_1 - v2_0) :=
          (mul_assoc (C / sq g_H) (sq g_H) (v2_1 - v2_0)).symm
      _ = C * (v2_1 - v2_0) := by rw [div_mul_cancel C h_sq_ne]
      _ = dt * (-(-(g_H * v1_bar))) := by rw [h_cap, hi2_bar]
      _ = dt * (v1_bar * g_H) := by rw [neg_neg, mul_comm g_H v1_bar]
      _ = (dt * v1_bar) * g_H := (mul_assoc dt v1_bar g_H).symm
  have h_energy0 : ((C / sq g_H) * sq i1_0) / 2 = (C * sq v2_0) / 2 := by
    rw [hi1_0, m30_sq_mul, ← mul_assoc (C / sq g_H) (sq g_H) (sq v2_0),
        div_mul_cancel C h_sq_ne]
  have h_energy1 : ((C / sq g_H) * sq i1_1) / 2 = (C * sq v2_1) / 2 := by
    rw [hi1_1, m30_sq_mul, ← mul_assoc (C / sq g_H) (sq g_H) (sq v2_1),
        div_mul_cancel C h_sq_ne]
  have h_step_work :
      ((C / sq g_H) * sq i1_1) / 2 - ((C / sq g_H) * sq i1_0) / 2 =
        dt * (v1_bar * ((i1_1 + i1_0) / 2)) := by
    calc ((C / sq g_H) * sq i1_1) / 2 - ((C / sq g_H) * sq i1_0) / 2
      _ = (C / sq g_H) * (i1_1 - i1_0) * ((i1_1 + i1_0) / 2) :=
          midpoint_quadratic_diff (C / sq g_H) i1_1 i1_0
      _ = (dt * v1_bar) * ((i1_1 + i1_0) / 2) := by rw [h_faraday]
      _ = dt * (v1_bar * ((i1_1 + i1_0) / 2)) := mul_assoc dt v1_bar _
  exact ⟨h_faraday, hL_pos, h_energy0, h_energy1, h_step_work⟩

/-- **Theorem 33.8 (`emergent_gyrator_coilless_lc_resonator_conservation`)**:
    **Coil-Less Two-Capacitor + Hall-Gyrator Harmonic Oscillator Conservation**:
    While any passive RC or switched-capacitor network of capacitors strictly dissipates Bregman
    electrostatic energy, shunting port 1 of a gyrator-capacitor synthesized inductor (`C2`, `g_H ≠ 0`)
    across a primary capacitor `C1` (`C1 * (v1_1 - v1_0) = dt * (-i1_bar)` under midpoint variables
    `v1_bar = (v1_1 + v1_0) / 2`, `i1_bar = (i1_1 + i1_0) / 2`) yields an **exact energy-conserving
    coil-less `LC` resonator** over every discrete time step `dt`:
    `(C1 * sq v1_1) / 2 + (C2 * sq v2_1) / 2 = (C1 * sq v1_0) / 2 + (C2 * sq v2_0) / 2`. -/
theorem emergent_gyrator_coilless_lc_resonator_conservation
    {g_H C1 C2 dt v1_0 v1_1 v2_0 v2_1 i1_0 i1_1 i2_bar : F}
    (hg : g_H ≠ 0)
    (hC2 : (0 : F) < C2)
    (hi1_0 : i1_0 = g_H * v2_0)
    (hi1_1 : i1_1 = g_H * v2_1)
    (hi2_bar : i2_bar = -(g_H * ((v1_1 + v1_0) / 2)))
    (h_cap1 : C1 * (v1_1 - v1_0) = dt * (-((i1_1 + i1_0) / 2)))
    (h_cap2 : C2 * (v2_1 - v2_0) = dt * (-i2_bar)) :
    (C1 * sq v1_1) / 2 + (C2 * sq v2_1) / 2 =
      (C1 * sq v1_0) / 2 + (C2 * sq v2_0) / 2 := by
  let v1_bar := (v1_1 + v1_0) / 2
  let i1_bar := (i1_1 + i1_0) / 2
  have h_synth :=
    emergent_gyrator_capacitor_synthesizes_inductor hg hC2 hi1_0 hi1_1 hi2_bar h_cap2
  have h_dE1 : (C1 * sq v1_1) / 2 - (C1 * sq v1_0) / 2 = -(dt * (v1_bar * i1_bar)) := by
    calc (C1 * sq v1_1) / 2 - (C1 * sq v1_0) / 2
      _ = C1 * (v1_1 - v1_0) * v1_bar := midpoint_quadratic_diff C1 v1_1 v1_0
      _ = (dt * (-i1_bar)) * v1_bar := by rw [h_cap1]
      _ = (-(dt * i1_bar)) * v1_bar := by rw [mul_neg]
      _ = -((dt * i1_bar) * v1_bar) := neg_mul (dt * i1_bar) v1_bar
      _ = -(dt * (v1_bar * i1_bar)) := by rw [mul_assoc dt i1_bar v1_bar, mul_comm i1_bar v1_bar]
  have h_dE2 : (C2 * sq v2_1) / 2 - (C2 * sq v2_0) / 2 = dt * (v1_bar * i1_bar) := by
    rw [← h_synth.2.2.1, ← h_synth.2.2.2.1]
    exact h_synth.2.2.2.2
  apply sub_eq_zero_iff.mp
  calc ((C1 * sq v1_1) / 2 + (C2 * sq v2_1) / 2) -
         ((C1 * sq v1_0) / 2 + (C2 * sq v2_0) / 2)
    _ = ((C1 * sq v1_1) / 2 - (C1 * sq v1_0) / 2) +
          ((C2 * sq v2_1) / 2 - (C2 * sq v2_0) / 2) :=
        (sub_add_sub_comm _ _ _ _).symm
    _ = -(dt * (v1_bar * i1_bar)) + dt * (v1_bar * i1_bar) := by rw [h_dE1, h_dE2]
    _ = 0 := neg_add_cancel _

/-- **Theorem 33.9 (`emergent_three_gyrator_ring_synthesizes_circulator`)**:
    **Topological Synthesis of a 3-Port Chiral Circulator from a Cyclic Ring of 2-Port Hall Gyrators**:
    Coupling three nodes `(1, 2, 3)` in a directed triangle `(1 → 2), (2 → 3), (3 → 1)` of identical
    2-port Hall gyrators of gyration conductance `g` produces, by KCL at each port, the exact
    3-port skew-symmetric Hall circulator admittance law
    `i1 = g * (v2 - v3)`, `i2 = g * (v3 - v1)`, `i3 = g * (v1 - v2)`. -/
theorem emergent_three_gyrator_ring_synthesizes_circulator
    {g v1 v2 v3 i12_1 i12_2 i23_2 i23_3 i31_3 i31_1 i1 i2 i3 : F}
    (h12_1 : i12_1 = g * v2) (h12_2 : i12_2 = -(g * v1))
    (h23_2 : i23_2 = g * v3) (h23_3 : i23_3 = -(g * v2))
    (h31_3 : i31_3 = g * v1) (h31_1 : i31_1 = -(g * v3))
    (hkcl1 : i1 = i12_1 + i31_1)
    (hkcl2 : i2 = i23_2 + i12_2)
    (hkcl3 : i3 = i31_3 + i23_3) :
    (i1 = g * (v2 - v3)) ∧ (i2 = g * (v3 - v1)) ∧ (i3 = g * (v1 - v2)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hkcl1, h12_1, h31_1, ← sub_eq_add_neg, ← mul_sub]
  · rw [hkcl2, h23_2, h12_2, ← sub_eq_add_neg, ← mul_sub]
  · rw [hkcl3, h31_3, h23_3, ← sub_eq_add_neg, ← mul_sub]

/-- **Theorem 33.10 (`emergent_three_port_circulator_kcl_and_lossless`)**:
    **Exact 3-Terminal KCL & Zero-Dissipation Losslessness of the 3-Port Skew-Symmetric Hall Ring**:
    For any 3-port skew-symmetric Hall circulator `i1 = g * (v2 - v3)`, `i2 = g * (v3 - v1)`,
    `i3 = g * (v1 - v2)`:
    1. Exact 3-terminal Kirchhoff current conservation `i1 + i2 + i3 = 0` holds for all `(v1, v2, v3)`;
    2. Total instantaneous 3-port electrical dissipation `(v1 * i1 + v2 * i2) + v3 * i3 = 0` vanishes
       identically for all `(v1, v2, v3)`. -/
theorem emergent_three_port_circulator_kcl_and_lossless
    {g v1 v2 v3 i1 i2 i3 : F}
    (hi1 : i1 = g * (v2 - v3))
    (hi2 : i2 = g * (v3 - v1))
    (hi3 : i3 = g * (v1 - v2)) :
    (i1 + i2 + i3 = 0) ∧ ((v1 * i1 + v2 * i2) + v3 * i3 = 0) := by
  have h_kcl : i1 + i2 + i3 = 0 := by
    calc (i1 + i2) + i3
      _ = (g * (v2 - v3) + g * (v3 - v1)) + g * (v1 - v2) := by rw [hi1, hi2, hi3]
      _ = g * ((v2 - v3) + (v3 - v1)) + g * (v1 - v2) := by rw [← mul_add]
      _ = g * (v2 - v1) + g * (v1 - v2) := by rw [sub_add_sub_cancel v2 v3 v1]
      _ = g * ((v2 - v1) + (v1 - v2)) := by rw [← mul_add]
      _ = g * (v2 - v2) := by rw [sub_add_sub_cancel v2 v1 v2]
      _ = 0 := by rw [sub_self, mul_zero]
  have h_p1 : v1 * i1 = g * (v1 * v2 - v1 * v3) := by
    rw [hi1, ← mul_assoc v1 g (v2 - v3), mul_comm v1 g, mul_assoc g v1 (v2 - v3), mul_sub]
  have h_p2 : v2 * i2 = g * (v2 * v3 - v1 * v2) := by
    rw [hi2, ← mul_assoc v2 g (v3 - v1), mul_comm v2 g, mul_assoc g v2 (v3 - v1),
        mul_sub, mul_comm v2 v1]
  have h_p3 : v3 * i3 = g * (v1 * v3 - v2 * v3) := by
    rw [hi3, ← mul_assoc v3 g (v1 - v2), mul_comm v3 g, mul_assoc g v3 (v1 - v2),
        mul_sub, mul_comm v3 v1, mul_comm v3 v2]
  have h_lossless : (v1 * i1 + v2 * i2) + v3 * i3 = 0 := by
    calc (v1 * i1 + v2 * i2) + v3 * i3
      _ = (g * (v1 * v2 - v1 * v3) + g * (v2 * v3 - v1 * v2)) +
            g * (v1 * v3 - v2 * v3) := by rw [h_p1, h_p2, h_p3]
      _ = g * ((v2 * v3 - v1 * v2) + (v1 * v2 - v1 * v3)) +
            g * (v1 * v3 - v2 * v3) := by
          rw [← mul_add, add_comm (v1 * v2 - v1 * v3) (v2 * v3 - v1 * v2)]
      _ = g * (v2 * v3 - v1 * v3) + g * (v1 * v3 - v2 * v3) := by
          rw [sub_add_sub_cancel (v2 * v3) (v1 * v2) (v1 * v3)]
      _ = g * ((v2 * v3 - v1 * v3) + (v1 * v3 - v2 * v3)) := by rw [← mul_add]
      _ = g * (v2 * v3 - v2 * v3) := by
          rw [sub_add_sub_cancel (v2 * v3) (v1 * v3) (v2 * v3)]
      _ = 0 := by rw [sub_self, mul_zero]
  exact ⟨h_kcl, h_lossless⟩

/-- **Theorem 33.11 (`emergent_three_port_circulator_perfect_chiral_isolation`)**:
    **Exact Matched-Load Unidirectional Signal Routing & 100% Port Isolation**:
    When ports 2 and 3 of the 3-port skew-symmetric Hall circulator (`0 < g`) are terminated in
    matched resistive loads `G_L = g` (`i2 = -(g * v2)`, `i3 = -(g * v3)`), over ANY `OrderedField F`
    (requiring zero square roots!):
    1. **100% Port-3 Isolation**: `v3 = 0` and `i3 = 0` identically;
    2. **100% Forward Port-1 → Port-2 Transmission**: `v2 = v1` and `v2 * (-i2) = v1 * i1`;
    3. **Zero-Reflection Matched Input Conductance at Port 1**: `i1 = g * v1` (with strict input power
       `0 < v1 * i1` for `v1 ≠ 0`). -/
theorem emergent_three_port_circulator_perfect_chiral_isolation
    {g v1 v2 v3 i1 i2 i3 : F}
    (hg : (0 : F) < g)
    (hi1 : i1 = g * (v2 - v3))
    (hi2 : i2 = g * (v3 - v1))
    (hi3 : i3 = g * (v1 - v2))
    (h_load2 : i2 = -(g * v2))
    (h_load3 : i3 = -(g * v3)) :
    (v3 = 0 ∧ i3 = 0) ∧
    (v2 = v1 ∧ v2 * (-i2) = v1 * i1) ∧
    (i1 = g * v1 ∧ (v1 ≠ 0 → (0 : F) < v1 * i1)) := by
  have hg_ne : g ≠ 0 := ne_of_gt hg
  have h_eq2 : v3 - v1 = -v2 := by
    apply eq_of_mul_right_cancel hg_ne
    calc (v3 - v1) * g
      _ = g * (v3 - v1) := mul_comm (v3 - v1) g
      _ = -(g * v2) := hi2.symm.trans h_load2
      _ = g * (-v2) := (mul_neg g v2).symm
      _ = (-v2) * g := mul_comm g (-v2)
  have h_eq3 : v1 - v2 = -v3 := by
    apply eq_of_mul_right_cancel hg_ne
    calc (v1 - v2) * g
      _ = g * (v1 - v2) := mul_comm (v1 - v2) g
      _ = -(g * v3) := hi3.symm.trans h_load3
      _ = g * (-v3) := (mul_neg g v3).symm
      _ = (-v3) * g := mul_comm g (-v3)
  have hv3_eq_diff : v3 = v1 - v2 := by
    calc v3
      _ = (v3 - v1) + v1 := (sub_add_cancel v3 v1).symm
      _ = (-v2) + v1 := by rw [h_eq2]
      _ = v1 - v2 := by rw [add_comm (-v2) v1, ← sub_eq_add_neg v1 v2]
  have hv3_self_neg : v3 = -v3 := hv3_eq_diff.trans h_eq3
  have hv3 : v3 = 0 := by
    apply m30_eq_of_two_mul_eq
    calc 2 * v3
      _ = v3 + v3 := m30_two_mul v3
      _ = (-v3) + v3 := congrArg (fun x => x + v3) hv3_self_neg
      _ = 0 := neg_add_cancel v3
      _ = 2 * 0 := (mul_zero 2).symm
  have hi3_zero : i3 = 0 := by
    rw [h_load3, hv3, mul_zero, neg_zero]
  have hv2 : v2 = v1 := by
    have h_diff0 : v1 - v2 = 0 := by
      rw [h_eq3, hv3, neg_zero]
    exact (sub_eq_zero_iff.mp h_diff0).symm
  have hi1_match : i1 = g * v1 := by
    rw [hi1, hv2, hv3, sub_zero]
  have h_pwr : v2 * (-i2) = v1 * i1 := by
    rw [h_load2, neg_neg, hv2, ← hi1_match]
  refine ⟨⟨hv3, hi3_zero⟩, ⟨hv2, h_pwr⟩, ⟨hi1_match, ?_⟩⟩
  intro hv1
  have h_v1_i1 : v1 * i1 = g * sq v1 := by
    unfold sq
    rw [hi1_match, ← mul_assoc v1 g v1, mul_comm v1 g, mul_assoc g v1 v1]
  rw [h_v1_i1]
  exact OrderedField.mul_pos hg (sq_pos_of_ne_zero hv1)

/-- **Theorem 33.12 (`emergent_three_port_circulator_chiral_wave_routing`)**:
    **Exact 3×3 Chiral Scattering-Wave Permutation & Unitary Power Conservation**:
    Decomposing arbitrary port states `(v_k, i_k)` (`k = 1, 2, 3`) of the 3-port skew-symmetric Hall
    circulator (`0 < g`) into normalized incident waves `a_k = (v_k + i_k / g) / 2` and reflected /
    outgoing waves `b_k = (v_k - i_k / g) / 2` at characteristic conductance `g`:
    1. Outgoing waves are an **exact chiral cyclic permutation (`1 → 2 → 3 → 1`)** of incident waves:
       `b2 = a1`, `b3 = a2`, and `b1 = a3` (zero self-reflection, zero reverse transmission!);
    2. Total outgoing wave power equals total incident wave power identically (unitary `S`-matrix):
       `(sq b1 + sq b2) + sq b3 = (sq a1 + sq a2) + sq a3`. -/
theorem emergent_three_port_circulator_chiral_wave_routing
    {g v1 v2 v3 i1 i2 i3 a1 a2 a3 b1 b2 b3 : F}
    (hg : (0 : F) < g)
    (hi1 : i1 = g * (v2 - v3))
    (hi2 : i2 = g * (v3 - v1))
    (hi3 : i3 = g * (v1 - v2))
    (ha1 : a1 = (v1 + i1 / g) / 2)
    (ha2 : a2 = (v2 + i2 / g) / 2)
    (ha3 : a3 = (v3 + i3 / g) / 2)
    (hb1 : b1 = (v1 - i1 / g) / 2)
    (hb2 : b2 = (v2 - i2 / g) / 2)
    (hb3 : b3 = (v3 - i3 / g) / 2) :
    (b2 = a1 ∧ b3 = a2 ∧ b1 = a3) ∧
    ((sq b1 + sq b2) + sq b3 = (sq a1 + sq a2) + sq a3) := by
  have hg_ne : g ≠ 0 := ne_of_gt hg
  have h_div1 : i1 / g = v2 - v3 := by
    rw [hi1, m30_mul_div_cancel_left_ne (v2 - v3) hg_ne]
  have h_div2 : i2 / g = v3 - v1 := by
    rw [hi2, m30_mul_div_cancel_left_ne (v3 - v1) hg_ne]
  have h_div3 : i3 / g = v1 - v2 := by
    rw [hi3, m30_mul_div_cancel_left_ne (v1 - v2) hg_ne]
  have hb2_eq : b2 = a1 := by
    rw [hb2, ha1, h_div2, h_div1, m30_cyclic_wave_id v1 v2 v3]
  have hb3_eq : b3 = a2 := by
    rw [hb3, ha2, h_div3, h_div2, m30_cyclic_wave_id v2 v3 v1]
  have hb1_eq : b1 = a3 := by
    rw [hb1, ha3, h_div1, h_div3, m30_cyclic_wave_id v3 v1 v2]
  have h_unitary : (sq b1 + sq b2) + sq b3 = (sq a1 + sq a2) + sq a3 := by
    rw [hb1_eq, hb2_eq, hb3_eq, add_comm (sq a3) (sq a1),
        add_assoc (sq a1) (sq a3) (sq a2), add_comm (sq a3) (sq a2), ← add_assoc]
  exact ⟨⟨hb2_eq, hb3_eq, hb1_eq⟩, h_unitary⟩

/-- **Theorem 33.13 (`emergent_three_port_circulator_field_reversal_chirality_flip`)**:
    **Onsager-Casimir Chirality Reversal of the 3-Port Circulator**:
    Reversing the perpendicular magnetic bias (`g ↦ -g`, so `i1 = (-g) * (v2 - v3)`,
    `i2 = (-g) * (v3 - v1)`, `i3 = (-g) * (v1 - v2)` at reference conductance `0 < g`)
    inverts the scattering matrix into the **opposite chiral permutation (`1 → 3 → 2 → 1`)**:
    `b3 = a1`, `b1 = a2`, and `b2 = a3`. -/
theorem emergent_three_port_circulator_field_reversal_chirality_flip
    {g v1 v2 v3 i1 i2 i3 a1 a2 a3 b1 b2 b3 : F}
    (hg : (0 : F) < g)
    (hi1 : i1 = (-g) * (v2 - v3))
    (hi2 : i2 = (-g) * (v3 - v1))
    (hi3 : i3 = (-g) * (v1 - v2))
    (ha1 : a1 = (v1 + i1 / g) / 2)
    (ha2 : a2 = (v2 + i2 / g) / 2)
    (ha3 : a3 = (v3 + i3 / g) / 2)
    (hb1 : b1 = (v1 - i1 / g) / 2)
    (hb2 : b2 = (v2 - i2 / g) / 2)
    (hb3 : b3 = (v3 - i3 / g) / 2) :
    b3 = a1 ∧ b1 = a2 ∧ b2 = a3 := by
  have hi1' : i1 = g * (v3 - v2) := by
    rw [hi1, neg_mul, ← mul_neg, neg_sub]
  have hi3' : i3 = g * (v2 - v1) := by
    rw [hi3, neg_mul, ← mul_neg, neg_sub]
  have hi2' : i2 = g * (v1 - v3) := by
    rw [hi2, neg_mul, ← mul_neg, neg_sub]
  have h_rev :=
    (emergent_three_port_circulator_chiral_wave_routing
      hg hi1' hi3' hi2' ha1 ha3 ha2 hb1 hb3 hb2).1
  exact ⟨h_rev.1, h_rev.2.2, h_rev.2.1⟩

end NonReciprocalHallGyratorCirculatorModule
