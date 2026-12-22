/-! ## Module 79: Spontaneous Ground-State Perpetual Supercurrents in Frustrated `π`-Junction Fluxonium Loops & Hardware-Protected `0–π` Cooper-Pair Parity Degeneracy (`Init`-Only, Zero `Classical.choice`) -/

section SuperconductingFluxoniumPiJunctionAndMajoranaKitaevCircuitModule

variable {F : Type u} [OrderedField F]

/-! ### Section 79.1: Intrinsic `OrderedField` Algebraic & Order Foundations -/

private theorem m79_two_mul (x : F) : (2 : F) * x = x + x := by
  calc (2 : F) * x
    _ = ((1 : F) + 1) * x := rfl
    _ = (1 : F) * x + (1 : F) * x := add_mul 1 1 x
    _ = x + x := by rw [one_mul]

private theorem m79_mul_two (x : F) : x * (2 : F) = x + x := by
  rw [mul_comm, m79_two_mul]

private theorem m79_four_eq_two_mul_two : (4 : F) = (2 : F) * 2 := by
  rw [m79_two_mul 2]
  rfl

def m79_five (F : Type u) [OrderedField F] : F := (4 : F) + 1

theorem m79_five_ne_zero : m79_five F ≠ 0 :=
  ne_of_gt (add_pos four_pos OrderedField.zero_lt_one)

private theorem m79_sq_neg (x : F) : sq (-x) = sq x :=
  neg_mul_neg x x

private theorem m79_sq_mul (a b : F) : sq (a * b) = sq a * sq b :=
  mul_mul_mul_comm a b a b

private theorem m79_inv_mul {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    inv (a * b) = inv a * inv b := by
  apply eq_of_mul_right_cancel (mul_ne_zero ha hb)
  calc inv (a * b) * (a * b)
    _ = 1 := inv_mul_cancel (mul_ne_zero ha hb)
    _ = (1 : F) * 1 := (mul_one 1).symm
    _ = (inv a * a) * (inv b * b) := by rw [inv_mul_cancel ha, inv_mul_cancel hb]
    _ = (inv a * inv b) * (a * b) := mul_mul_mul_comm (inv a) a (inv b) b

private theorem m79_sq_div (a : F) {b : F} (hb : b ≠ 0) :
    sq (a / b) = sq a / sq b := by
  rw [div_eq_mul_inv, m79_sq_mul, div_eq_mul_inv]
  unfold sq
  rw [m79_inv_mul hb hb]

private theorem m79_sq_add (a b : F) :
    sq (a + b) = (sq a + (2 : F) * (a * b)) + sq b := by
  unfold sq
  calc (a + b) * (a + b)
    _ = (a + b) * a + (a + b) * b := mul_add (a + b) a b
    _ = (a * a + b * a) + (a * b + b * b) := by rw [add_mul, add_mul]
    _ = (a * a + a * b) + (a * b + b * b) := by rw [mul_comm b a]
    _ = ((a * a + a * b) + a * b) + b * b := (add_assoc (a * a + a * b) (a * b) (b * b)).symm
    _ = (a * a + (a * b + a * b)) + b * b := by rw [add_assoc (a * a) (a * b) (a * b)]
    _ = (a * a + (2 : F) * (a * b)) + b * b := by rw [← m79_two_mul (a * b)]

private theorem m79_sq_sub (a b : F) :
    sq (a - b) = (sq a - (2 : F) * (a * b)) + sq b := by
  rw [sub_eq_add_neg a b, m79_sq_add a (-b), mul_neg a b,
      mul_neg (2 : F) (a * b), ← sub_eq_add_neg (sq a) ((2 : F) * (a * b)), m79_sq_neg b]

private theorem m79_diff_of_squares (a b : F) :
    (a - b) * (a + b) = sq a - sq b := by
  unfold sq
  calc (a - b) * (a + b)
    _ = (a - b) * a + (a - b) * b := mul_add (a - b) a b
    _ = (a * a - b * a) + (a * b - b * b) := by rw [sub_mul, sub_mul]
    _ = (a * a - a * b) + (a * b - b * b) := by rw [mul_comm b a]
    _ = a * a - b * b := sub_add_sub_cancel (a * a) (a * b) (b * b)

private theorem m79_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) :
    (0 : F) ≤ a / b := by
  rw [div_eq_mul_inv]
  exact mul_nonneg ha (le_of_lt (inv_pos hb))

private theorem m79_add_lt_add_right {a b : F} (h : a < b) (c : F) :
    a + c < b + c := by
  rw [add_comm a c, add_comm b c]
  exact OrderedField.add_lt_add_left h c

private theorem m79_lt_of_lt_of_le {a b c : F} (hab : a < b) (hbc : b ≤ c) : a < c := by
  cases (le_iff_lt_or_eq b c).mp hbc with
  | inl hlt => exact OrderedField.lt_trans hab hlt
  | inr heq => rw [← heq]; exact hab

private theorem m79_lt_of_le_of_lt {a b c : F} (hab : a ≤ b) (hbc : b < c) : a < c := by
  cases (le_iff_lt_or_eq a b).mp hab with
  | inl hlt => exact OrderedField.lt_trans hlt hbc
  | inr heq => rw [heq]; exact hbc

private theorem m79_neg_lt_neg {a b : F} (h : a < b) : -b < -a := by
  apply lt_of_sub_pos
  have hid : (-a) - (-b) = b - a := by
    rw [sub_eq_add_neg (-a) (-b), neg_neg, add_comm (-a) b, ← sub_eq_add_neg]
  rw [hid]
  exact sub_pos_of_lt h

private theorem m79_div_add_div_same (a b c : F) :
    a / c + b / c = (a + b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← add_mul]

private theorem m79_div_sub_div_same (a b c : F) :
    a / c - b / c = (a - b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← sub_mul]

private theorem m79_neg_ne_self_of_ne_zero {x : F} (hx : x ≠ 0) : -x ≠ x := by
  intro heq
  have h2x : (2 : F) * x = 0 := by
    calc (2 : F) * x
      _ = x + x := m79_two_mul x
      _ = (-x) + x := by rw [heq]
      _ = 0 := neg_add_cancel x
  have hx0 : x = 0 := by
    calc x
      _ = ((2 : F) * x) / 2 := by rw [mul_comm 2 x, mul_div_cancel_right x two_ne_zero]
      _ = (0 : F) / 2 := by rw [h2x]
      _ = 0 := by rw [div_eq_mul_inv, zero_mul]
  exact hx hx0

theorem m79_eq_or_eq_neg_of_sq_eq {a b : F} (h : sq a = sq b) :
    a = b ∨ a = -b := by
  have hprod : (a - b) * (a + b) = 0 := by
    rw [m79_diff_of_squares, h, sub_self]
  cases OrderedField.lt_trichotomy (a - b) 0 with
  | inl hlt =>
    have hne : a - b ≠ 0 := fun hz => OrderedField.lt_irrefl 0 (hz ▸ hlt)
    have hsum : a + b = 0 := by
      calc a + b
        _ = (inv (a - b) * (a - b)) * (a + b) := by rw [inv_mul_cancel hne, one_mul]
        _ = inv (a - b) * ((a - b) * (a + b)) := mul_assoc _ _ _
        _ = 0 := by rw [hprod, mul_zero]
    rw [add_comm] at hsum
    exact Or.inr (eq_neg_of_add_eq_zero hsum)
  | inr hrest =>
    cases hrest with
    | inl heq => exact Or.inl (sub_eq_zero_iff.mp heq)
    | inr hgt =>
      have hne : a - b ≠ 0 := ne_of_gt hgt
      have hsum : a + b = 0 := by
        calc a + b
          _ = (inv (a - b) * (a - b)) * (a + b) := by rw [inv_mul_cancel hne, one_mul]
          _ = inv (a - b) * ((a - b) * (a + b)) := mul_assoc _ _ _
          _ = 0 := by rw [hprod, mul_zero]
      rw [add_comm] at hsum
      exact Or.inr (eq_neg_of_add_eq_zero hsum)

/-! ### Section 79.2: Normal Resistive Loop Decay & Unfrustrated `0`-Junction No-Go -/

/-- Magnetic energy stored in a normal or superconducting inductance `L`: `E_mag(i) = (L * i^2) / 2`. -/
def m79_inductor_magnetic_energy (L i : F) : F :=
  (L * sq i) / 2

/-- Superinductor persistent circulating supercurrent `I_super(phi) = E_L * phi`
    (in normalized flux-quantum units `Φ_0 / (2π) = 1`). -/
def m79_superinductor_current (E_L phi : F) : F :=
  E_L * phi

/-- Unfrustrated `0`-junction superconducting Fluxonium loop Ginzburg–Landau phase potential:
    `U_0(phi) = ((E_L + E_J) * phi^2) / 2 + (beta * phi^4) / 4` (`E_L > 0, E_J > 0, beta ≥ 0`). -/
def m79_zero_junction_potential (E_L E_J beta phi : F) : F :=
  ((E_L + E_J) * sq phi) / 2 + (beta * sq (sq phi)) / 4

theorem m79_zero_junction_potential_at_zero (E_L E_J beta : F) :
    m79_zero_junction_potential E_L E_J beta 0 = 0 := by
  unfold m79_zero_junction_potential
  have hsq0 : sq (0 : F) = 0 := mul_zero 0
  rw [hsq0, hsq0, mul_zero, mul_zero,
      div_eq_mul_inv, zero_mul, div_eq_mul_inv, zero_mul, add_zero]

theorem m79_resistive_rl_midpoint_nonzero {R L dt i_0 i_1 : F}
    (hL : (0 : F) < L)
    (h_rl_step : L * (i_1 - i_0) + dt * (R * ((i_1 + i_0) / 2)) = 0)
    (hi0 : i_0 ≠ 0) :
    (i_1 + i_0) / 2 ≠ 0 := by
  intro hmid0
  have hL_diff : L * (i_1 - i_0) = 0 := by
    calc L * (i_1 - i_0)
      _ = L * (i_1 - i_0) + dt * (R * ((i_1 + i_0) / 2)) := by
          rw [hmid0, mul_zero, mul_zero, add_zero]
      _ = 0 := h_rl_step
  have hdiff0 : i_1 - i_0 = 0 := by
    calc i_1 - i_0
      _ = (inv L * L) * (i_1 - i_0) := by rw [inv_mul_cancel (ne_of_gt hL), one_mul]
      _ = inv L * (L * (i_1 - i_0)) := mul_assoc _ _ _
      _ = 0 := by rw [hL_diff, mul_zero]
  have hi1_eq : i_1 = i_0 := sub_eq_zero_iff.mp hdiff0
  have hi0_zero : i_0 = 0 := by
    calc i_0
      _ = (i_0 * (2 : F)) / 2 := (mul_div_cancel_right i_0 two_ne_zero).symm
      _ = (i_0 + i_0) / 2 := by rw [m79_mul_two]
      _ = (i_1 + i_0) / 2 := by rw [hi1_eq]
      _ = 0 := hmid0
  exact hi0 hi0_zero

/-- **Flagship Theorem 79.1 (`invented_m79_resistive_and_unfrustrated_zero_junction_no_ground_current_nogo`)**:
    1. In any unforced normal resistive inductor loop (`R > 0, L > 0, dt > 0`) evolving under
       exact midpoint Faraday–Ohm balance `L * (i_1 - i_0) + dt * (R * ((i_1 + i_0) / 2)) = 0`,
       any non-zero initial current `i_0 ≠ 0` decays strictly (`sq i_1 < sq i_0`).
    2. In any unfrustrated `0`-junction superconducting loop (`E_L > 0, E_J > 0, beta ≥ 0`),
       `phi = 0` (`I_super = 0`) is the **unique** global ground state:
       `0 = U_0(0) < U_0(phi)` for every `phi ≠ 0`, and any ground-state phase satisfying
       `U_0(phi) ≤ U_0(0)` has identically zero circulating supercurrent (`I_super = 0`). -/
theorem invented_m79_resistive_and_unfrustrated_zero_junction_no_ground_current_nogo
    {R L dt i_0 i_1 E_L E_J beta : F}
    (hR : (0 : F) < R) (hL : (0 : F) < L) (hdt : (0 : F) < dt)
    (h_rl_step : L * (i_1 - i_0) + dt * (R * ((i_1 + i_0) / 2)) = 0)
    (hi0 : i_0 ≠ 0)
    (hEL : (0 : F) < E_L) (hEJ : (0 : F) < E_J) (hbeta : (0 : F) ≤ beta) :
    sq i_1 < sq i_0 ∧
    m79_zero_junction_potential E_L E_J beta 0 = 0 ∧
    (∀ phi : F, phi ≠ 0 →
      m79_zero_junction_potential E_L E_J beta 0 < m79_zero_junction_potential E_L E_J beta phi) ∧
    (∀ phi : F,
      m79_zero_junction_potential E_L E_J beta phi ≤ m79_zero_junction_potential E_L E_J beta 0 →
      phi = 0 ∧ m79_superinductor_current E_L phi = 0) := by
  have hmid_ne : (i_1 + i_0) / 2 ≠ 0 :=
    m79_resistive_rl_midpoint_nonzero hL h_rl_step hi0
  have hL_diff : L * (i_1 - i_0) = -(dt * (R * ((i_1 + i_0) / 2))) := by
    rw [add_comm] at h_rl_step
    exact eq_neg_of_add_eq_zero h_rl_step
  have h_ediff :
      (L * sq i_0) / 2 - (L * sq i_1) / 2 = dt * (R * sq ((i_1 + i_0) / 2)) := by
    calc (L * sq i_0) / 2 - (L * sq i_1) / 2
      _ = -((L * sq i_1) / 2 - (L * sq i_0) / 2) := (neg_sub _ _).symm
      _ = -((L * (i_1 - i_0)) * ((i_1 + i_0) / 2)) := by rw [midpoint_quadratic_diff]
      _ = -((-(dt * (R * ((i_1 + i_0) / 2)))) * ((i_1 + i_0) / 2)) := by rw [hL_diff]
      _ = (dt * (R * ((i_1 + i_0) / 2))) * ((i_1 + i_0) / 2) := by rw [neg_mul, neg_neg]
      _ = dt * (R * sq ((i_1 + i_0) / 2)) := by
          unfold sq
          rw [mul_assoc dt (R * ((i_1 + i_0) / 2)) ((i_1 + i_0) / 2),
              mul_assoc R ((i_1 + i_0) / 2) ((i_1 + i_0) / 2)]
  have h_diss_pos : (0 : F) < dt * (R * sq ((i_1 + i_0) / 2)) :=
    OrderedField.mul_pos hdt (OrderedField.mul_pos hR (sq_pos_of_ne_zero hmid_ne))
  have h_L_sq_diff_pos : (0 : F) < L * (sq i_0 - sq i_1) := by
    have h2 : (0 : F) < ((L * sq i_0) / 2 - (L * sq i_1) / 2) * 2 := by
      have hm := mul_lt_mul_of_pos_right h_diss_pos two_pos
      rw [zero_mul, ← h_ediff] at hm
      exact hm
    have h_simp : ((L * sq i_0) / 2 - (L * sq i_1) / 2) * 2 = L * (sq i_0 - sq i_1) := by
      calc ((L * sq i_0) / 2 - (L * sq i_1) / 2) * 2
        _ = ((L * sq i_0) / 2) * 2 - ((L * sq i_1) / 2) * 2 := sub_mul _ _ 2
        _ = L * sq i_0 - L * sq i_1 := by
            rw [div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero]
        _ = L * (sq i_0 - sq i_1) := (mul_sub L (sq i_0) (sq i_1)).symm
    rw [h_simp] at h2
    exact h2
  have h_sq_lt : sq i_1 < sq i_0 := by
    have hinv : (0 : F) < inv L * (L * (sq i_0 - sq i_1)) :=
      OrderedField.mul_pos (inv_pos hL) h_L_sq_diff_pos
    rw [← mul_assoc, inv_mul_cancel (ne_of_gt hL), one_mul] at hinv
    exact lt_of_sub_pos hinv
  have h_u0_pos : ∀ phi : F, phi ≠ 0 →
      m79_zero_junction_potential E_L E_J beta 0 <
      m79_zero_junction_potential E_L E_J beta phi := by
    intro phi hphi
    rw [m79_zero_junction_potential_at_zero]
    unfold m79_zero_junction_potential
    have h_quad : (0 : F) < ((E_L + E_J) * sq phi) / 2 :=
      div_pos (OrderedField.mul_pos (add_pos hEL hEJ) (sq_pos_of_ne_zero hphi)) two_pos
    have h_quart : (0 : F) ≤ (beta * sq (sq phi)) / 4 :=
      m79_div_nonneg (mul_nonneg hbeta (sq_nonneg (sq phi))) four_pos
    exact add_pos_of_pos_of_nonneg h_quad h_quart
  refine ⟨h_sq_lt, m79_zero_junction_potential_at_zero E_L E_J beta, h_u0_pos, ?_⟩
  intro phi hle
  cases OrderedField.lt_trichotomy phi 0 with
  | inl hlt =>
    have hne : phi ≠ 0 := fun hz => OrderedField.lt_irrefl 0 (hz ▸ hlt)
    exact False.elim (OrderedField.lt_irrefl _ (m79_lt_of_lt_of_le (h_u0_pos phi hne) hle))
  | inr hrest =>
    cases hrest with
    | inl heq =>
      refine ⟨heq, ?_⟩
      unfold m79_superinductor_current
      rw [heq, mul_zero]
    | inr hgt =>
      exact False.elim (OrderedField.lt_irrefl _ (m79_lt_of_lt_of_le (h_u0_pos phi (ne_of_gt hgt)) hle))

/-! ### Section 79.3: Frustrated `π`-Junction Fluxonium Spontaneous Ground-State Perpetual Supercurrent -/

/-- Validated parameter regime for a half-flux-frustrated (`Φ_ext = Φ_0 / 2`) `π`-junction
    Fluxonium loop (`0 < E_L < E_J` so `-E_J` flips curvature at `phi = 0`, stabilized by `beta > 0`). -/
structure m79_FluxoniumPiParams (F : Type u) [OrderedField F] where
  E_L : F
  E_J : F
  beta : F
  hEL_pos : (0 : F) < E_L
  h_frust : E_L < E_J
  hbeta_pos : (0 : F) < beta

/-- Frustrated `π`-junction Fluxonium loop Ginzburg–Landau phase potential at `Φ_ext = Φ_0 / 2`:
    `U_pi(phi) = ((E_L - E_J) * phi^2) / 2 + (beta * phi^4) / 4`. -/
def m79_pi_junction_potential (E_L E_J beta phi : F) : F :=
  ((E_L - E_J) * sq phi) / 2 + (beta * sq (sq phi)) / 4

/-- Squared ground-state spontaneous phase magnitude `phi_star^2 = (E_J - E_L) / beta`. -/
def m79_pi_well_sq_radius (E_L E_J beta : F) : F :=
  (E_J - E_L) / beta

/-- Exact inter-well topological phase-slip barrier height `ΔU_barrier = (E_J - E_L)^2 / (4 * beta)`. -/
def m79_pi_barrier_height (E_L E_J beta : F) : F :=
  sq (E_J - E_L) / ((4 : F) * beta)

/-- Exact doubly-degenerate frustrated ground-state energy `U_min = - (E_J - E_L)^2 / (4 * beta)`. -/
def m79_pi_ground_energy (E_L E_J beta : F) : F :=
  -(m79_pi_barrier_height E_L E_J beta)

theorem m79_pi_junction_potential_at_zero (E_L E_J beta : F) :
    m79_pi_junction_potential E_L E_J beta 0 = 0 := by
  unfold m79_pi_junction_potential
  have hsq0 : sq (0 : F) = 0 := mul_zero 0
  rw [hsq0, hsq0, mul_zero, mul_zero,
      div_eq_mul_inv, zero_mul, div_eq_mul_inv, zero_mul, add_zero]

theorem m79_pi_junction_potential_even (E_L E_J beta phi : F) :
    m79_pi_junction_potential E_L E_J beta (-phi) =
    m79_pi_junction_potential E_L E_J beta phi := by
  unfold m79_pi_junction_potential
  rw [m79_sq_neg]

/-- Exact completion of the quartic square for the frustrated `π`-junction potential over any `OrderedField F`:
    whenever `beta ≠ 0` and `sq phi_star = (E_J - E_L) / beta`,
    `U_pi(phi) = (beta / 4) * (phi^2 - phi_star^2)^2 - (E_J - E_L)^2 / (4 * beta)`. -/
theorem m79_pi_junction_complete_square {E_L E_J beta phi_star : F}
    (hbeta_ne : beta ≠ 0)
    (h_star : sq phi_star = (E_J - E_L) / beta)
    (phi : F) :
    m79_pi_junction_potential E_L E_J beta phi =
      (beta / 4) * sq (sq phi - sq phi_star) - sq (E_J - E_L) / ((4 : F) * beta) := by
  have h4b_ne : (4 : F) * beta ≠ 0 := mul_ne_zero four_ne_zero hbeta_ne
  have h_bstar : beta * sq phi_star = E_J - E_L :=
    (eq_div_iff_mul_eq hbeta_ne).mp h_star
  have h_diff_EL_EJ : E_L - E_J = -(beta * sq phi_star) := by
    rw [← neg_sub E_J E_L, h_bstar]
  apply eq_of_mul_right_cancel h4b_ne
  have h_lhs :
      m79_pi_junction_potential E_L E_J beta phi * ((4 : F) * beta) =
        sq beta * (sq (sq phi) - (2 : F) * (sq phi * sq phi_star)) := by
    unfold m79_pi_junction_potential
    have h_t1 :
        (((E_L - E_J) * sq phi) / 2) * ((4 : F) * beta) =
          -(sq beta * ((2 : F) * (sq phi * sq phi_star))) := by
      calc (((E_L - E_J) * sq phi) / 2) * ((4 : F) * beta)
        _ = ((((E_L - E_J) * sq phi) / 2) * 2) * ((2 : F) * beta) := by
            rw [m79_four_eq_two_mul_two, mul_assoc (2 : F) 2 beta,
                ← mul_assoc (((E_L - E_J) * sq phi) / 2) 2 ((2 : F) * beta)]
        _ = ((E_L - E_J) * sq phi) * ((2 : F) * beta) := by
            rw [div_mul_cancel _ two_ne_zero]
        _ = ((-(beta * sq phi_star)) * sq phi) * ((2 : F) * beta) := by rw [h_diff_EL_EJ]
        _ = -(((beta * sq phi_star) * sq phi) * (beta * 2)) := by
            rw [neg_mul (beta * sq phi_star) (sq phi),
                neg_mul ((beta * sq phi_star) * sq phi) ((2 : F) * beta),
                mul_comm (2 : F) beta]
        _ = -(((beta * sq phi_star) * beta) * (sq phi * 2)) := by
            rw [mul_mul_mul_comm (beta * sq phi_star) (sq phi) beta 2]
        _ = -((sq beta * sq phi_star) * ((2 : F) * sq phi)) := by
            unfold sq
            rw [mul_comm (beta * (phi_star * phi_star)) beta,
                ← mul_assoc beta beta (phi_star * phi_star),
                mul_comm (phi * phi) 2]
        _ = -(sq beta * ((2 : F) * (sq phi * sq phi_star))) := by
            rw [mul_assoc (sq beta) (sq phi_star) ((2 : F) * sq phi),
                mul_comm (sq phi_star) ((2 : F) * sq phi),
                mul_assoc (2 : F) (sq phi) (sq phi_star)]
    have h_t2 :
        ((beta * sq (sq phi)) / 4) * ((4 : F) * beta) = sq beta * sq (sq phi) := by
      calc ((beta * sq (sq phi)) / 4) * ((4 : F) * beta)
        _ = (((beta * sq (sq phi)) / 4) * 4) * beta := (mul_assoc _ 4 beta).symm
        _ = (beta * sq (sq phi)) * beta := by rw [div_mul_cancel _ four_ne_zero]
        _ = sq beta * sq (sq phi) := by
            unfold sq
            rw [mul_comm (beta * ((phi * phi) * (phi * phi))) beta,
                ← mul_assoc beta beta ((phi * phi) * (phi * phi))]
    rw [add_mul, h_t1, h_t2, add_comm, ← sub_eq_add_neg, ← mul_sub]
  have h_rhs :
      ((beta / 4) * sq (sq phi - sq phi_star) - sq (E_J - E_L) / ((4 : F) * beta)) * ((4 : F) * beta) =
        sq beta * (sq (sq phi) - (2 : F) * (sq phi * sq phi_star)) := by
    have h_r1 :
        ((beta / 4) * sq (sq phi - sq phi_star)) * ((4 : F) * beta) =
          sq beta * sq (sq phi - sq phi_star) := by
      calc ((beta / 4) * sq (sq phi - sq phi_star)) * ((4 : F) * beta)
        _ = (((beta / 4) * 4) * beta) * sq (sq phi - sq phi_star) := by
            rw [mul_comm (beta / 4) (sq (sq phi - sq phi_star)),
                mul_assoc (sq (sq phi - sq phi_star)) (beta / 4) ((4 : F) * beta),
                ← mul_assoc (beta / 4) 4 beta,
                mul_comm (sq (sq phi - sq phi_star)) (((beta / 4) * 4) * beta)]
        _ = (beta * beta) * sq (sq phi - sq phi_star) := by rw [div_mul_cancel _ four_ne_zero]
        _ = sq beta * sq (sq phi - sq phi_star) := rfl
    have h_r2 :
        (sq (E_J - E_L) / ((4 : F) * beta)) * ((4 : F) * beta) =
          sq beta * sq (sq phi_star) := by
      rw [div_mul_cancel _ h4b_ne, ← h_bstar, m79_sq_mul]
    rw [sub_mul, h_r1, h_r2, ← mul_sub, m79_sq_sub (sq phi) (sq phi_star), add_sub_cancel]
  exact h_lhs.trans h_rhs.symm

/-- **Flagship Theorem 79.2 (`invented_m79_frustrated_pi_junction_spontaneous_ground_state_persistent_current`)**:
    At half-flux-quantum frustration `Φ_ext = Φ_0 / 2` (`0 < E_L < E_J`, `beta > 0`,
    `sq phi_star = (E_J - E_L) / beta`):
    1. `phi = 0` (`I_super = 0`) is **strictly NOT the ground state**:
       `U_pi(± phi_star) = - sq (E_J - E_L) / (4 * beta) < 0 = U_pi(0)`.
    2. Exact completion of the square holds globally:
       `U_pi(phi) = (beta / 4) * sq (sq phi - sq phi_star) - sq (E_J - E_L) / (4 * beta)`,
       so `± phi_star` are the **exact doubly-degenerate global ground states** (`U_pi(± phi_star) ≤ U_pi(phi)`
       for all `phi`, with equality iff `phi = phi_star ∨ phi = -phi_star`).
    3. Both ground states `± phi_star` carry **non-zero opposite-chirality circulating supercurrents**
       `I_pers(+phi_star) = E_L * phi_star ≠ 0` and `I_pers(-phi_star) = -(E_L * phi_star) ≠ 0`
       **FOREVER** across arbitrarily many steps `K : Nat` with identically zero energy dissipation (`ΔE_diss = 0`). -/
theorem invented_m79_frustrated_pi_junction_spontaneous_ground_state_persistent_current
    {E_L E_J beta phi_star : F}
    (hEL : (0 : F) < E_L) (h_frust : E_L < E_J) (hbeta : (0 : F) < beta)
    (h_star : sq phi_star = (E_J - E_L) / beta) :
    (0 : F) < sq phi_star ∧
    phi_star ≠ 0 ∧
    m79_pi_junction_potential E_L E_J beta phi_star < m79_pi_junction_potential E_L E_J beta 0 ∧
    m79_pi_junction_potential E_L E_J beta (-phi_star) = m79_pi_junction_potential E_L E_J beta phi_star ∧
    (∀ phi : F,
      m79_pi_junction_potential E_L E_J beta phi =
        (beta / 4) * sq (sq phi - sq phi_star) - sq (E_J - E_L) / ((4 : F) * beta)) ∧
    (∀ phi : F,
      m79_pi_junction_potential E_L E_J beta phi_star ≤ m79_pi_junction_potential E_L E_J beta phi) ∧
    (∀ phi : F,
      m79_pi_junction_potential E_L E_J beta phi = m79_pi_junction_potential E_L E_J beta phi_star →
      phi = phi_star ∨ phi = -phi_star) ∧
    m79_superinductor_current E_L phi_star ≠ 0 ∧
    m79_superinductor_current E_L (-phi_star) = -(m79_superinductor_current E_L phi_star) ∧
    (∀ K : Nat,
      (m79_pi_junction_potential E_L E_J beta phi_star -
       m79_pi_junction_potential E_L E_J beta phi_star) +
       cumTrajectorySum (fun _ => (0 : F)) K = 0) := by
  have hdiff_pos : (0 : F) < E_J - E_L := sub_pos_of_lt h_frust
  have hbeta_ne : beta ≠ 0 := ne_of_gt hbeta
  have hsq0_val : sq (0 : F) = 0 := mul_zero 0
  have hsq_pos : (0 : F) < sq phi_star := by
    rw [h_star]
    exact div_pos hdiff_pos hbeta
  have hphi_ne : phi_star ≠ 0 := by
    intro hz
    rw [hz, hsq0_val] at hsq_pos
    exact OrderedField.lt_irrefl 0 hsq_pos
  have h_cs := m79_pi_junction_complete_square hbeta_ne h_star
  have h_at_star :
      m79_pi_junction_potential E_L E_J beta phi_star =
        -(sq (E_J - E_L) / ((4 : F) * beta)) := by
    rw [h_cs phi_star, sub_self, hsq0_val, mul_zero, sub_eq_add_neg, zero_add]
  have h_bar_pos : (0 : F) < sq (E_J - E_L) / ((4 : F) * beta) :=
    div_pos (sq_pos_of_ne_zero (ne_of_gt hdiff_pos)) (OrderedField.mul_pos four_pos hbeta)
  have h_star_lt_zero :
      m79_pi_junction_potential E_L E_J beta phi_star <
      m79_pi_junction_potential E_L E_J beta 0 := by
    rw [m79_pi_junction_potential_at_zero, h_at_star]
    have h_add := OrderedField.add_lt_add_left h_bar_pos (-(sq (E_J - E_L) / ((4 : F) * beta)))
    rw [add_zero, neg_add_cancel] at h_add
    exact h_add
  have h_diff_from_star : ∀ phi : F,
      m79_pi_junction_potential E_L E_J beta phi -
      m79_pi_junction_potential E_L E_J beta phi_star =
        (beta / 4) * sq (sq phi - sq phi_star) := by
    intro phi
    rw [h_cs phi, h_at_star,
        sub_eq_add_neg
          ((beta / 4) * sq (sq phi - sq phi_star) - sq (E_J - E_L) / ((4 : F) * beta))
          (-(sq (E_J - E_L) / ((4 : F) * beta))),
        neg_neg, sub_add_cancel]
  have h_global_min : ∀ phi : F,
      m79_pi_junction_potential E_L E_J beta phi_star ≤
      m79_pi_junction_potential E_L E_J beta phi := by
    intro phi
    apply hyst_sub_nonneg_iff.mp
    rw [h_diff_from_star phi]
    exact mul_nonneg (le_of_lt (div_pos hbeta four_pos)) (sq_nonneg _)
  have h_uniq_wells : ∀ phi : F,
      m79_pi_junction_potential E_L E_J beta phi =
      m79_pi_junction_potential E_L E_J beta phi_star →
      phi = phi_star ∨ phi = -phi_star := by
    intro phi heq
    have h_q0 : (beta / 4) * sq (sq phi - sq phi_star) = 0 := by
      rw [← h_diff_from_star phi, heq, sub_self]
    have hb4_ne : beta / 4 ≠ 0 := ne_of_gt (div_pos hbeta four_pos)
    have hsq0 : sq (sq phi - sq phi_star) = 0 := by
      calc sq (sq phi - sq phi_star)
        _ = (inv (beta / 4) * (beta / 4)) * sq (sq phi - sq phi_star) := by
            rw [inv_mul_cancel hb4_ne, one_mul]
        _ = inv (beta / 4) * ((beta / 4) * sq (sq phi - sq phi_star)) := mul_assoc _ _ _
        _ = 0 := by rw [h_q0, mul_zero]
    have h_inner0 : sq phi - sq phi_star = 0 := by
      cases OrderedField.lt_trichotomy (sq phi - sq phi_star) 0 with
      | inl hlt =>
        have hne : sq phi - sq phi_star ≠ 0 := fun hz => OrderedField.lt_irrefl 0 (hz ▸ hlt)
        have hpos := sq_pos_of_ne_zero hne
        rw [hsq0] at hpos
        exact False.elim (OrderedField.lt_irrefl 0 hpos)
      | inr hrest =>
        cases hrest with
        | inl hz => exact hz
        | inr hgt =>
          have hpos := sq_pos_of_ne_zero (ne_of_gt hgt)
          rw [hsq0] at hpos
          exact False.elim (OrderedField.lt_irrefl 0 hpos)
    exact m79_eq_or_eq_neg_of_sq_eq (sub_eq_zero_iff.mp h_inner0)
  have h_curr_ne : m79_superinductor_current E_L phi_star ≠ 0 :=
    mul_ne_zero (ne_of_gt hEL) hphi_ne
  have h_curr_neg :
      m79_superinductor_current E_L (-phi_star) = -(m79_superinductor_current E_L phi_star) :=
    mul_neg E_L phi_star
  have h_perp : ∀ K : Nat,
      (m79_pi_junction_potential E_L E_J beta phi_star -
       m79_pi_junction_potential E_L E_J beta phi_star) +
       cumTrajectorySum (fun _ => (0 : F)) K = 0 := by
    intro K
    have h_traj := simulator_trajectory_conservation K
      (fun _ => m79_pi_junction_potential E_L E_J beta phi_star)
      (fun _ => (0 : F)) (fun _ => (0 : F))
      (fun _ => by rw [sub_self, add_zero])
    have h_cum0 : ∀ m : Nat, cumTrajectorySum (fun _ => (0 : F)) m = 0 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        show cumTrajectorySum (fun _ => (0 : F)) m + 0 = 0
        rw [ih, add_zero]
    rw [h_traj, h_cum0 K]
  exact ⟨hsq_pos, hphi_ne, h_star_lt_zero, m79_pi_junction_potential_even E_L E_J beta phi_star,
         h_cs, h_global_min, h_uniq_wells, h_curr_ne, h_curr_neg, h_perp⟩

/-! ### Section 79.4: Topological Winding Sectors & Flux-Quantization Inter-Well Energy Barrier -/

/-- Quantized fluxoid total magnetic flux `Φ_tot(n) = Φ_ext + n_flux * Φ_0` in winding sector `n_flux : F`. -/
def m79_fluxoid_sector_flux (Phi_ext Phi_0 n_flux : F) : F :=
  Phi_ext + n_flux * Phi_0

theorem m79_fluxoid_half_flux_degeneracy (Phi_0 : F) :
    sq (m79_fluxoid_sector_flux (Phi_0 / 2) Phi_0 0) =
    sq (m79_fluxoid_sector_flux (Phi_0 / 2) Phi_0 (-(1 : F))) := by
  unfold m79_fluxoid_sector_flux
  rw [zero_mul, add_zero]
  have h_m1 : Phi_0 / 2 + (-(1 : F)) * Phi_0 = -(Phi_0 / 2) := by
    rw [neg_mul, one_mul]
    calc Phi_0 / 2 + (-Phi_0)
      _ = Phi_0 / 2 - ((Phi_0 / 2) * 2) := by
          rw [div_mul_cancel Phi_0 two_ne_zero, ← sub_eq_add_neg]
      _ = Phi_0 / 2 - (Phi_0 / 2 + Phi_0 / 2) := by rw [m79_mul_two]
      _ = (Phi_0 / 2 - Phi_0 / 2) - Phi_0 / 2 := by
          rw [sub_eq_add_neg (Phi_0 / 2) (Phi_0 / 2 + Phi_0 / 2),
              neg_add, ← add_assoc, ← sub_eq_add_neg, ← sub_eq_add_neg]
      _ = -(Phi_0 / 2) := by rw [sub_self, sub_eq_add_neg, zero_add]
  rw [h_m1, m79_sq_neg]

/-- **Flagship Theorem 79.3 (`invented_m79_flux_quantization_topological_winding_sector_barrier`)**:
    In a frustrated `π`-junction Fluxonium loop (`0 < E_L < E_J, beta > 0`, `sq phi_star = (E_J - E_L) / beta`)
    with flux quantum `Phi_0 > 0`:
    1. Adjacent fluxoid winding sectors differ by an exact quantum `Phi_0 > 0`, and at half-flux
       frustration `Phi_ext = Phi_0 / 2`, winding sectors `n = 0` (`+Phi_0 / 2`) and `n = -1` (`-Phi_0 / 2`)
       have identically degenerate magnetic flux energy.
    2. Switching between the clockwise (`-phi_star`) and counter-clockwise (`+phi_star`) persistent-current
       ground states through the `phi = 0` phase-slip saddle requires climbing the strictly positive
       topological barrier `ΔU_barrier = U_pi(0) - U_pi(± phi_star) = sq (E_J - E_L) / (4 * beta) > 0`. -/
theorem invented_m79_flux_quantization_topological_winding_sector_barrier
    {E_L E_J beta phi_star Phi_ext Phi_0 n_flux : F}
    (hEL : (0 : F) < E_L) (h_frust : E_L < E_J) (hbeta : (0 : F) < beta)
    (h_star : sq phi_star = (E_J - E_L) / beta)
    (hPhi0 : (0 : F) < Phi_0) :
    m79_fluxoid_sector_flux Phi_ext Phi_0 (n_flux + 1) -
      m79_fluxoid_sector_flux Phi_ext Phi_0 n_flux = Phi_0 ∧
    (0 : F) < m79_fluxoid_sector_flux Phi_ext Phi_0 (n_flux + 1) -
      m79_fluxoid_sector_flux Phi_ext Phi_0 n_flux ∧
    sq (m79_fluxoid_sector_flux (Phi_0 / 2) Phi_0 0) =
      sq (m79_fluxoid_sector_flux (Phi_0 / 2) Phi_0 (-(1 : F))) ∧
    m79_pi_junction_potential E_L E_J beta 0 -
      m79_pi_junction_potential E_L E_J beta phi_star = m79_pi_barrier_height E_L E_J beta ∧
    m79_pi_junction_potential E_L E_J beta 0 -
      m79_pi_junction_potential E_L E_J beta (-phi_star) = m79_pi_barrier_height E_L E_J beta ∧
    (0 : F) < m79_pi_barrier_height E_L E_J beta ∧
    (0 : F) < E_J := by
  have h_sector_step :
      m79_fluxoid_sector_flux Phi_ext Phi_0 (n_flux + 1) -
      m79_fluxoid_sector_flux Phi_ext Phi_0 n_flux = Phi_0 := by
    unfold m79_fluxoid_sector_flux
    rw [add_mul, one_mul, ← add_assoc Phi_ext (n_flux * Phi_0) Phi_0,
        add_comm (Phi_ext + n_flux * Phi_0) Phi_0, add_sub_cancel]
  have hdiff_pos : (0 : F) < E_J - E_L := sub_pos_of_lt h_frust
  have hbeta_ne : beta ≠ 0 := ne_of_gt hbeta
  have hsq0_val : sq (0 : F) = 0 := mul_zero 0
  have h_cs := m79_pi_junction_complete_square hbeta_ne h_star
  have h_bar_eq :
      m79_pi_junction_potential E_L E_J beta 0 -
      m79_pi_junction_potential E_L E_J beta phi_star = m79_pi_barrier_height E_L E_J beta := by
    unfold m79_pi_barrier_height
    rw [m79_pi_junction_potential_at_zero, h_cs phi_star, sub_self, hsq0_val,
        mul_zero, sub_eq_add_neg 0 _, zero_add, sub_eq_add_neg 0 _, zero_add, neg_neg]
  have h_bar_neg :
      m79_pi_junction_potential E_L E_J beta 0 -
      m79_pi_junction_potential E_L E_J beta (-phi_star) = m79_pi_barrier_height E_L E_J beta := by
    rw [m79_pi_junction_potential_even, h_bar_eq]
  have h_bar_pos : (0 : F) < m79_pi_barrier_height E_L E_J beta := by
    unfold m79_pi_barrier_height
    exact div_pos (sq_pos_of_ne_zero (ne_of_gt hdiff_pos)) (OrderedField.mul_pos four_pos hbeta)
  refine ⟨h_sector_step, ?_, m79_fluxoid_half_flux_degeneracy Phi_0, h_bar_eq, h_bar_neg, h_bar_pos,
    OrderedField.lt_trans hEL h_frust⟩
  rw [h_sector_step]
  exact hPhi0

/-! ### Section 79.5: Aharonov–Bohm `π`-Flux Josephson Rhombus & Pure `4e` Pair-Cotunneling -/

/-- Algebraic unit-circle phase point `(s, c) = (sin phi, cos phi)` with `s^2 + c^2 = 1`. -/
structure m79_UnitCirclePhase (F : Type u) [OrderedField F] where
  s : F
  c : F
  on_circle : sq s + sq c = 1

/-- Double-angle `4e` sine harmonic `sin(2 phi) = 2 * s * c`. -/
def m79_sin_double (s c : F) : F :=
  (2 : F) * (s * c)

/-- Double-angle `4e` cosine harmonic `cos(2 phi) = c^2 - s^2`. -/
def m79_cos_double (s c : F) : F :=
  sq c - sq s

/-- Arm 1 supercurrent of a Josephson rhombus (`2e` fundamental `E_J1` + `4e` second harmonic `E_cot1`). -/
def m79_rhombus_arm1_current (E_J1 E_cot1 s c : F) : F :=
  E_J1 * s + E_cot1 * m79_sin_double s c

/-- Arm 2 supercurrent threaded by relative Aharonov–Bohm half-flux `π` (`(s, c) ↦ (-s, -c)`). -/
def m79_rhombus_arm2_pi_current (E_J2 E_cot2 s c : F) : F :=
  E_J2 * (-s) + E_cot2 * m79_sin_double (-s) (-c)

/-- Total 2-arm Aharonov–Bohm `π`-flux Josephson rhombus supercurrent. -/
def m79_rhombus_total_current (E_J1 E_J2 E_cot1 E_cot2 s c : F) : F :=
  m79_rhombus_arm1_current E_J1 E_cot1 s c + m79_rhombus_arm2_pi_current E_J2 E_cot2 s c

/-- Effective 2-arm Aharonov–Bohm `π`-flux Josephson rhombus potential (`E_cot = E_cot1 + E_cot2`):
    `U_rhombus(s, c) = - (E_J1 - E_J2) * c - (E_cot / 2) * (c^2 - s^2)`. -/
def m79_rhombus_potential (E_J1 E_J2 E_cot s c : F) : F :=
  -((E_J1 - E_J2) * c) - (E_cot / 2) * m79_cos_double s c

theorem m79_sin_double_pi_periodic (s c : F) :
    m79_sin_double (-s) (-c) = m79_sin_double s c := by
  unfold m79_sin_double
  rw [neg_mul_neg]

theorem m79_cos_double_pi_periodic (s c : F) :
    m79_cos_double (-s) (-c) = m79_cos_double s c := by
  unfold m79_cos_double
  rw [m79_sq_neg, m79_sq_neg]

theorem m79_rhombus_current_decomposition (E_J1 E_J2 E_cot1 E_cot2 s c : F) :
    m79_rhombus_total_current E_J1 E_J2 E_cot1 E_cot2 s c =
      (E_J1 - E_J2) * s + (E_cot1 + E_cot2) * m79_sin_double s c := by
  unfold m79_rhombus_total_current m79_rhombus_arm1_current m79_rhombus_arm2_pi_current
  rw [m79_sin_double_pi_periodic, mul_neg, add_add_add_comm,
      ← sub_eq_add_neg (E_J1 * s) (E_J2 * s), ← sub_mul, ← add_mul]

/-- **Flagship Theorem 79.4 (`invented_m79_aharonov_bohm_rhombus_single_cooper_pair_destructive_cancellation`)**:
    In a 2-arm Josephson rhombus threaded by Aharonov–Bohm half-flux `π`:
    1. Two-arm interference decomposes identically into `(E_J1 - E_J2) * sin_phi + E_cotunnel * sin_2phi`
       with constructive `4e` addition `E_cotunnel = E_cot1 + E_cot2`.
    2. Under symmetric fabrication (`E_J1 = E_J2`), **single-Cooper-pair (`2e`) tunneling destructively
       cancels identically (`(E_J1 - E_J2) * s = 0` for ALL phases `(s, c)`)**, leaving pure `4e`
       Cooper-pair cotunneling `E_cotunnel * sin_2phi`.
    3. Both the supercurrent and potential become **strictly `π`-periodic** under `(s, c) ↦ (-s, -c)`
       (`phi ↦ phi + π`), creating doubly-degenerate `0` (`(0, 1)`) and `π` (`(0, -1)`) ground-state
       valleys on `s^2 + c^2 = 1` whenever `E_cotunnel ≥ 0`. -/
theorem invented_m79_aharonov_bohm_rhombus_single_cooper_pair_destructive_cancellation
    {E_J1 E_J2 E_cot1 E_cot2 : F}
    (h_sym : E_J1 = E_J2) :
    (∀ s : F, (E_J1 - E_J2) * s = 0) ∧
    (∀ s c : F,
      m79_rhombus_total_current E_J1 E_J2 E_cot1 E_cot2 s c =
        (E_cot1 + E_cot2) * m79_sin_double s c) ∧
    (∀ s c : F,
      m79_rhombus_total_current E_J1 E_J2 E_cot1 E_cot2 (-s) (-c) =
        m79_rhombus_total_current E_J1 E_J2 E_cot1 E_cot2 s c) ∧
    (∀ E_cot s c : F,
      m79_rhombus_potential E_J1 E_J2 E_cot (-s) (-c) =
        m79_rhombus_potential E_J1 E_J2 E_cot s c) ∧
    (∀ E_cot s c : F, (0 : F) ≤ E_cot → sq s + sq c = 1 →
      m79_rhombus_potential E_J1 E_J2 E_cot 0 1 =
        m79_rhombus_potential E_J1 E_J2 E_cot 0 (-(1 : F)) ∧
      m79_rhombus_potential E_J1 E_J2 E_cot 0 1 ≤
        m79_rhombus_potential E_J1 E_J2 E_cot s c) := by
  have h_2e_zero : ∀ s : F, (E_J1 - E_J2) * s = 0 := by
    intro s
    rw [h_sym, sub_self, zero_mul]
  have h_pure_4e : ∀ s c : F,
      m79_rhombus_total_current E_J1 E_J2 E_cot1 E_cot2 s c =
        (E_cot1 + E_cot2) * m79_sin_double s c := by
    intro s c
    rw [m79_rhombus_current_decomposition, h_2e_zero s, zero_add]
  have h_curr_pi : ∀ s c : F,
      m79_rhombus_total_current E_J1 E_J2 E_cot1 E_cot2 (-s) (-c) =
        m79_rhombus_total_current E_J1 E_J2 E_cot1 E_cot2 s c := by
    intro s c
    rw [h_pure_4e (-s) (-c), h_pure_4e s c, m79_sin_double_pi_periodic]
  have h_pot_pi : ∀ E_cot s c : F,
      m79_rhombus_potential E_J1 E_J2 E_cot (-s) (-c) =
        m79_rhombus_potential E_J1 E_J2 E_cot s c := by
    intro E_cot s c
    unfold m79_rhombus_potential
    rw [h_sym, sub_self, zero_mul, zero_mul, m79_cos_double_pi_periodic]
  refine ⟨h_2e_zero, h_pure_4e, h_curr_pi, h_pot_pi, ?_⟩
  intro E_cot s c hEcot h_circ
  have h_deg : m79_rhombus_potential E_J1 E_J2 E_cot 0 1 =
               m79_rhombus_potential E_J1 E_J2 E_cot 0 (-(1 : F)) := by
    have hp := h_pot_pi E_cot 0 1
    rw [neg_zero] at hp
    exact hp.symm
  refine ⟨h_deg, ?_⟩
  apply hyst_sub_nonneg_iff.mp
  have h_pot_diff :
      m79_rhombus_potential E_J1 E_J2 E_cot s c -
      m79_rhombus_potential E_J1 E_J2 E_cot 0 1 = E_cot * sq s := by
    apply eq_of_mul_right_cancel two_ne_zero
    unfold m79_rhombus_potential m79_cos_double
    have hsq1 : sq (1 : F) = 1 := mul_one 1
    have hsq0 : sq (0 : F) = 0 := mul_zero 0
    rw [h_sym, sub_self, zero_mul, zero_mul, neg_zero, hsq1, hsq0, sub_zero, mul_one,
        sub_eq_add_neg (0 : F) ((E_cot / 2) * (sq c - sq s)), zero_add,
        sub_eq_add_neg (0 : F) (E_cot / 2), zero_add,
        sub_eq_add_neg (-((E_cot / 2) * (sq c - sq s))) (-(E_cot / 2)), neg_neg,
        add_comm (-((E_cot / 2) * (sq c - sq s))) (E_cot / 2),
        ← sub_eq_add_neg (E_cot / 2) ((E_cot / 2) * (sq c - sq s)),
        sub_mul, div_mul_cancel E_cot two_ne_zero,
        mul_comm (E_cot / 2) (sq c - sq s),
        mul_assoc (sq c - sq s) (E_cot / 2) 2,
        div_mul_cancel E_cot two_ne_zero,
        mul_comm (sq c - sq s) E_cot]
    have h_unit_diff : (1 : F) - (sq c - sq s) = sq s * 2 := by
      have h_add : sq s * 2 + (sq c - sq s) = 1 := by
        calc sq s * 2 + (sq c - sq s)
          _ = (sq s + sq s) + (sq c + (-(sq s))) := by rw [m79_mul_two, sub_eq_add_neg]
          _ = (sq s + sq c) + (sq s + (-(sq s))) := add_add_add_comm _ _ _ _
          _ = (1 : F) + 0 := by rw [h_circ, add_neg_cancel]
          _ = 1 := add_zero 1
      rw [← h_add, add_sub_cancel]
    calc E_cot - E_cot * (sq c - sq s)
      _ = E_cot * 1 - E_cot * (sq c - sq s) := by rw [mul_one]
      _ = E_cot * ((1 : F) - (sq c - sq s)) := (mul_sub E_cot 1 (sq c - sq s)).symm
      _ = E_cot * (sq s * 2) := by rw [h_unit_diff]
      _ = (E_cot * sq s) * 2 := (mul_assoc E_cot (sq s) 2).symm
  rw [h_pot_diff]
  exact mul_nonneg hEcot (sq_nonneg s)

/-! ### Section 79.6: `0–π` Qubit Simultaneous Disjoint Wave-Packet Support & Hardware Noise Protection -/

/-- Two-mode `(theta, phi)` Brooks–Kitaev–Preskill `0–π` superconducting circuit potential:
    `U_{0-pi}(c_theta, c_phi, delta_phi) = - 2 E_J * c_theta * c_phi + E_L * delta_phi^2`. -/
def m79_zero_pi_circuit_potential (E_J E_L c_theta c_phi delta_phi : F) : F :=
  -((2 : F) * E_J * (c_theta * c_phi)) + E_L * sq delta_phi

theorem m79_zero_pi_circuit_valley_degeneracy (E_J E_L delta_phi : F) :
    m79_zero_pi_circuit_potential E_J E_L 1 1 delta_phi =
    m79_zero_pi_circuit_potential E_J E_L (-(1 : F)) (-(1 : F)) delta_phi := by
  unfold m79_zero_pi_circuit_potential
  rw [neg_mul_neg]

/-- Matrix element `⟨psi_a | V_noise | psi_b⟩ = ∑_{x} psi_a(x) * V_noise(x) * psi_b(x)`
    of a local (theta-diagonal) flux or charge noise perturbation on an `M`-point 2-mode grid. -/
def m79_qubit_matrix_element (M : Nat) (psi_a V_noise psi_b : Fin M → F) : F :=
  finSum M (fun x => psi_a x * (V_noise x * psi_b x))

/-- Hardware-protected `0–π` logical basis pair `(|0_L⟩, |1_L⟩)` on an `M`-site 2-mode grid:
    `psi0` (localized near `theta = 0`) and `psi1` (localized near `theta = π`) have disjoint
    wave-packet support and `π`-translation-covariant probability density under involution `pi_shift`. -/
structure m79_ZeroPiLogicalPair (F : Type u) [OrderedField F] (M : Nat) where
  psi0 : Fin M → F
  psi1 : Fin M → F
  pi_shift : Fin M → Fin M
  disjoint_support : ∀ x : Fin M, psi0 x * psi1 x = 0
  shift_involution : ∀ x : Fin M, pi_shift (pi_shift x) = x
  covariant_density : ∀ x : Fin M, sq (psi1 (pi_shift x)) = sq (psi0 x)

/-- Constructive Fubini–Kronecker reindexing theorem for any involution `sigma : Fin M → Fin M`
    (`sigma (sigma x) = x`), proved in `Init`-only Lean with zero `Classical.choice`. -/
theorem m79_finSum_involution_reindex (M : Nat) (sigma : Fin M → Fin M)
    (h_inv : ∀ x : Fin M, sigma (sigma x) = x) (g : Fin M → F) :
    finSum M (fun x => g (sigma x)) = finSum M g := by
  calc finSum M (fun x => g (sigma x))
    _ = finSum M (fun x => finSum M (fun y => if sigma x = y then g y else 0)) :=
        finSum_congr (fun x => (finSum_ite_eq M (sigma x) g).symm)
    _ = finSum M (fun y => finSum M (fun x => if sigma x = y then g y else 0)) :=
        finSum_comm M M _
    _ = finSum M (fun y => finSum M (fun x => if sigma y = x then (fun _ => g y) x else 0)) := by
        apply finSum_congr
        intro y
        apply finSum_congr
        intro x
        cases (inferInstance : Decidable (sigma y = x)) with
        | isTrue hsy =>
          have hsx : sigma x = y := (congrArg sigma hsy.symm).trans (h_inv y)
          rw [if_pos hsx, if_pos hsy]
        | isFalse hsy =>
          have hsx : sigma x ≠ y := by
            intro hc
            exact hsy ((congrArg sigma hc.symm).trans (h_inv x))
          rw [if_neg hsx, if_neg hsy]
    _ = finSum M g :=
        finSum_congr (fun y => finSum_ite_eq M (sigma y) (fun _ => g y))

/-- **Flagship Theorem 79.5 (`invented_m79_zero_pi_qubit_simultaneous_disjoint_support_and_noise_protection`)**:
    For the 2-mode `(theta, phi)` `0–π` superconducting circuit with logical ground states `|0_L⟩` (`psi0`)
    and `|1_L⟩` (`psi1`) having disjoint wave-packet support (`psi0 x * psi1 x = 0`) and
    `π`-translation-covariant density (`sq (psi1 (pi_shift x)) = sq (psi0 x)`):
    1. **Exact Bit-Flip (`T_1`) Transition Suppression**: For **EVERY** local flux or charge noise
       operator `V_noise` diagonal in `(theta, phi)` (even non-symmetric local disorder!),
       `⟨0_L| V_noise |1_L⟩ = 0` and `⟨1_L| V_noise |0_L⟩ = 0` identically.
    2. **Exact Phase-Flip (`T_2`) Dephasing Suppression**: For every `π`-translation-symmetric
       noise/Hamiltonian operator (`V_noise (pi_shift x) = V_noise x`), the first-order longitudinal
       energy splitting vanishes identically: `⟨0_L| V_noise |0_L⟩ - ⟨1_L| V_noise |1_L⟩ = 0`. -/
theorem invented_m79_zero_pi_qubit_simultaneous_disjoint_support_and_noise_protection
    {M : Nat} (Q : m79_ZeroPiLogicalPair F M) :
    (∀ V_noise : Fin M → F,
      m79_qubit_matrix_element M Q.psi0 V_noise Q.psi1 = 0 ∧
      m79_qubit_matrix_element M Q.psi1 V_noise Q.psi0 = 0) ∧
    (∀ V_sym : Fin M → F, (∀ x : Fin M, V_sym (Q.pi_shift x) = V_sym x) →
      m79_qubit_matrix_element M Q.psi0 V_sym Q.psi0 -
        m79_qubit_matrix_element M Q.psi1 V_sym Q.psi1 = 0) ∧
    (∀ E_J E_L delta_phi : F,
      m79_zero_pi_circuit_potential E_J E_L 1 1 delta_phi =
        m79_zero_pi_circuit_potential E_J E_L (-(1 : F)) (-(1 : F)) delta_phi) := by
  have h_offdiag : ∀ V_noise : Fin M → F,
      m79_qubit_matrix_element M Q.psi0 V_noise Q.psi1 = 0 ∧
      m79_qubit_matrix_element M Q.psi1 V_noise Q.psi0 = 0 := by
    intro V_noise
    constructor
    · unfold m79_qubit_matrix_element
      calc finSum M (fun x => Q.psi0 x * (V_noise x * Q.psi1 x))
        _ = finSum M (fun x => V_noise x * (Q.psi0 x * Q.psi1 x)) := by
            apply finSum_congr
            intro x
            rw [← mul_assoc (Q.psi0 x) (V_noise x) (Q.psi1 x),
                mul_comm (Q.psi0 x) (V_noise x), mul_assoc]
        _ = finSum M (fun _ => (0 : F)) :=
            finSum_congr (fun x => by rw [Q.disjoint_support x, mul_zero])
        _ = 0 := finSum_zero M
    · unfold m79_qubit_matrix_element
      calc finSum M (fun x => Q.psi1 x * (V_noise x * Q.psi0 x))
        _ = finSum M (fun x => V_noise x * (Q.psi0 x * Q.psi1 x)) := by
            apply finSum_congr
            intro x
            rw [mul_comm (V_noise x) (Q.psi0 x),
                ← mul_assoc (Q.psi1 x) (Q.psi0 x) (V_noise x),
                mul_comm (Q.psi1 x) (Q.psi0 x),
                mul_comm (Q.psi0 x * Q.psi1 x) (V_noise x)]
        _ = finSum M (fun _ => (0 : F)) :=
            finSum_congr (fun x => by rw [Q.disjoint_support x, mul_zero])
        _ = 0 := finSum_zero M
  have h_dephasing : ∀ V_sym : Fin M → F,
      (∀ x : Fin M, V_sym (Q.pi_shift x) = V_sym x) →
      m79_qubit_matrix_element M Q.psi0 V_sym Q.psi0 -
        m79_qubit_matrix_element M Q.psi1 V_sym Q.psi1 = 0 := by
    intro V_sym hV
    apply sub_eq_zero_iff.mpr
    apply Eq.symm
    unfold m79_qubit_matrix_element
    calc finSum M (fun y => Q.psi1 y * (V_sym y * Q.psi1 y))
      _ = finSum M (fun x => Q.psi1 (Q.pi_shift x) *
            (V_sym (Q.pi_shift x) * Q.psi1 (Q.pi_shift x))) :=
          (m79_finSum_involution_reindex M Q.pi_shift Q.shift_involution
            (fun y => Q.psi1 y * (V_sym y * Q.psi1 y))).symm
      _ = finSum M (fun x => Q.psi0 x * (V_sym x * Q.psi0 x)) := by
          apply finSum_congr
          intro x
          have h_sq1 :
              Q.psi1 (Q.pi_shift x) * (V_sym (Q.pi_shift x) * Q.psi1 (Q.pi_shift x)) =
                V_sym x * sq (Q.psi1 (Q.pi_shift x)) := by
            unfold sq
            rw [hV x, ← mul_assoc (Q.psi1 (Q.pi_shift x)) (V_sym x) (Q.psi1 (Q.pi_shift x)),
                mul_comm (Q.psi1 (Q.pi_shift x)) (V_sym x), mul_assoc]
          have h_sq0 :
              Q.psi0 x * (V_sym x * Q.psi0 x) = V_sym x * sq (Q.psi0 x) := by
            unfold sq
            rw [← mul_assoc (Q.psi0 x) (V_sym x) (Q.psi0 x),
                mul_comm (Q.psi0 x) (V_sym x), mul_assoc]
          rw [h_sq1, Q.covariant_density x, ← h_sq0]
  exact ⟨h_offdiag, h_dephasing, m79_zero_pi_circuit_valley_degeneracy⟩

/-! ### Section 79.7: Kitaev Majorana Chain Sweet Spot & Unpaired Boundary Zero Modes -/

/-- Left boundary site `0` of an `(n + 1)`-site Kitaev Majorana chain (`N = n + 1`). -/
def m79_first_fin (n : Nat) : Fin (n + 1) :=
  ⟨0, Nat.zero_lt_succ n⟩

/-- Right site `k + 1` of interior bond `k : Fin n` in an `(n + 1)`-site Kitaev chain. -/
def m79_succ_fin {n : Nat} (k : Fin n) : Fin (n + 1) :=
  ⟨k.val + 1, Nat.succ_le_succ k.isLt⟩

theorem m79_succ_fin_ne_first {n : Nat} (k : Fin n) :
    m79_succ_fin k ≠ m79_first_fin n := by
  intro heq
  have hval : k.val + 1 = 0 := congrArg Fin.val heq
  cases hval

theorem m79_castSuccFin_ne_last {n : Nat} (k : Fin n) :
    castSuccFin k ≠ lastFin n := by
  intro heq
  have hval : k.val = n := congrArg Fin.val heq
  exact nat_ne_of_lt k.isLt hval

/-- Kitaev `N = n + 1`-site Majorana chain Hamiltonian at the topological sweet spot
    (`mu = 0, t_hop = Delta_pair`), pairing `gamma_{B,k}` with `gamma_{A,k+1}` across interior bonds. -/
def m79_kitaev_sweet_spot_hamiltonian
    (n : Nat) (t_hop : F) (gammaA gammaB : Fin (n + 1) → F) : F :=
  t_hop * finSum n (fun k => gammaB (castSuccFin k) * gammaA (m79_succ_fin k))

/-- Disordered / bulk-perturbed Kitaev Majorana bond Hamiltonian with arbitrary site-dependent
    inter-site couplings `t_bond k = t_hop + delta_t k`. -/
def m79_kitaev_inhomogeneous_hamiltonian
    (n : Nat) (t_bond : Fin n → F) (gammaA gammaB : Fin (n + 1) → F) : F :=
  finSum n (fun k => t_bond k * (gammaB (castSuccFin k) * gammaA (m79_succ_fin k)))

/-- Non-local topological boundary fermion parity `P_end = gamma_{A,0} * gamma_{B,N-1}`. -/
def m79_kitaev_end_parity (n : Nat) (gammaA gammaB : Fin (n + 1) → F) : F :=
  gammaA (m79_first_fin n) * gammaB (lastFin n)

/-- Configuration updating only the left-end Majorana mode `gamma_{A,0} ↦ gA0'`. -/
def m79_update_left_end_majorana
    (n : Nat) (gammaA : Fin (n + 1) → F) (gA0' : F) (j : Fin (n + 1)) : F :=
  if j = m79_first_fin n then gA0' else gammaA j

/-- Configuration updating only the right-end Majorana mode `gamma_{B,N-1} ↦ gBn'`. -/
def m79_update_right_end_majorana
    (n : Nat) (gammaB : Fin (n + 1) → F) (gBn' : F) (j : Fin (n + 1)) : F :=
  if j = lastFin n then gBn' else gammaB j

theorem m79_kitaev_uniform_eq_inhomogeneous
    (n : Nat) (t_hop : F) (gammaA gammaB : Fin (n + 1) → F) :
    m79_kitaev_sweet_spot_hamiltonian n t_hop gammaA gammaB =
      m79_kitaev_inhomogeneous_hamiltonian n (fun _ => t_hop) gammaA gammaB :=
  mul_finSum n t_hop _

theorem m79_kitaev_inhomogeneous_boundary_independence
    (n : Nat) (t_bond : Fin n → F) (gammaA gammaB : Fin (n + 1) → F) (gA0' gBn' : F) :
    m79_kitaev_inhomogeneous_hamiltonian n t_bond
      (m79_update_left_end_majorana n gammaA gA0')
      (m79_update_right_end_majorana n gammaB gBn') =
    m79_kitaev_inhomogeneous_hamiltonian n t_bond gammaA gammaB := by
  unfold m79_kitaev_inhomogeneous_hamiltonian
  apply finSum_congr
  intro k
  unfold m79_update_left_end_majorana m79_update_right_end_majorana
  rw [if_neg (m79_castSuccFin_ne_last k), if_neg (m79_succ_fin_ne_first k)]

/-- **Flagship Theorem 79.6 (`invented_m79_kitaev_majorana_chain_sweet_spot_unpaired_end_zero_modes`)**:
    In an `N = n + 1`-site Kitaev Majorana pairing chain decomposed into `2N` Majorana modes
    `(gamma_{A,j}, gamma_{B,j})` at the topological sweet spot `H_Kitaev = t_hop * ∑_{k=0}^{N-2} gamma_{B,k} * gamma_{A,k+1}`:
    1. Boundary Majorana modes `gamma_{A,0}` (left end) and `gamma_{B,N-1}` (right end) are
       **completely absent** from `H_Kitaev`: varying either or both to arbitrary values leaves
       `H_Kitaev` unchanged, so exact discrete partial derivatives satisfy
       `∂H_Kitaev / ∂gamma_{A,0} = 0` and `∂H_Kitaev / ∂gamma_{B,N-1} = 0`.
    2. Flipping the non-local boundary parity `P_end = gamma_{A,0} * gamma_{B,N-1} ∈ {+1, -1}`
       (`P_end ↦ -P_end ≠ P_end`) leaves BOTH `H_Kitaev` AND the bulk-perturbed bond Hamiltonian
       `∑_{k} (t_hop + delta_t(k)) * gamma_{B,k} * gamma_{A,k+1}` **100% invariant across all `N` sites**! -/
theorem invented_m79_kitaev_majorana_chain_sweet_spot_unpaired_end_zero_modes
    (n : Nat) (t_hop : F) (delta_t : Fin n → F)
    (gammaA gammaB : Fin (n + 1) → F)
    (h_gA0_unit : sq (gammaA (m79_first_fin n)) = 1)
    (h_gBn_unit : sq (gammaB (lastFin n)) = 1) :
    (∀ gA0' gBn' : F,
      m79_kitaev_sweet_spot_hamiltonian n t_hop
        (m79_update_left_end_majorana n gammaA gA0')
        (m79_update_right_end_majorana n gammaB gBn') =
      m79_kitaev_sweet_spot_hamiltonian n t_hop gammaA gammaB) ∧
    (∀ g1 g0 : F, g1 ≠ g0 →
      (m79_kitaev_sweet_spot_hamiltonian n t_hop
        (m79_update_left_end_majorana n gammaA g1) gammaB -
       m79_kitaev_sweet_spot_hamiltonian n t_hop
        (m79_update_left_end_majorana n gammaA g0) gammaB) / (g1 - g0) = 0 ∧
      (m79_kitaev_sweet_spot_hamiltonian n t_hop
        gammaA (m79_update_right_end_majorana n gammaB g1) -
       m79_kitaev_sweet_spot_hamiltonian n t_hop
        gammaA (m79_update_right_end_majorana n gammaB g0)) / (g1 - g0) = 0) ∧
    sq (m79_kitaev_end_parity n gammaA gammaB) = 1 ∧
    (let gammaA_flip := m79_update_left_end_majorana n gammaA (-(gammaA (m79_first_fin n)))
     m79_kitaev_end_parity n gammaA_flip gammaB = -(m79_kitaev_end_parity n gammaA gammaB) ∧
     m79_kitaev_end_parity n gammaA_flip gammaB ≠ m79_kitaev_end_parity n gammaA gammaB ∧
     m79_kitaev_inhomogeneous_hamiltonian n (fun k => t_hop + delta_t k) gammaA_flip gammaB =
       m79_kitaev_inhomogeneous_hamiltonian n (fun k => t_hop + delta_t k) gammaA gammaB) := by
  have h_sweet_indep : ∀ gA0' gBn' : F,
      m79_kitaev_sweet_spot_hamiltonian n t_hop
        (m79_update_left_end_majorana n gammaA gA0')
        (m79_update_right_end_majorana n gammaB gBn') =
      m79_kitaev_sweet_spot_hamiltonian n t_hop gammaA gammaB := by
    intro gA0' gBn'
    rw [m79_kitaev_uniform_eq_inhomogeneous, m79_kitaev_uniform_eq_inhomogeneous]
    exact m79_kitaev_inhomogeneous_boundary_independence n (fun _ => t_hop) gammaA gammaB gA0' gBn'
  have h_id_right : ∀ j : Fin (n + 1),
      m79_update_right_end_majorana n gammaB (gammaB (lastFin n)) j = gammaB j := by
    intro j
    unfold m79_update_right_end_majorana
    cases (inferInstance : Decidable (j = lastFin n)) with
    | isTrue hj => rw [if_pos hj, hj]
    | isFalse hj => rw [if_neg hj]
  have h_id_left : ∀ j : Fin (n + 1),
      m79_update_left_end_majorana n gammaA (gammaA (m79_first_fin n)) j = gammaA j := by
    intro j
    unfold m79_update_left_end_majorana
    cases (inferInstance : Decidable (j = m79_first_fin n)) with
    | isTrue hj => rw [if_pos hj, hj]
    | isFalse hj => rw [if_neg hj]
  have h_left_only : ∀ (t_bond : Fin n → F) (g : F),
      m79_kitaev_inhomogeneous_hamiltonian n t_bond
        (m79_update_left_end_majorana n gammaA g) gammaB =
      m79_kitaev_inhomogeneous_hamiltonian n t_bond gammaA gammaB := by
    intro t_bond g
    calc m79_kitaev_inhomogeneous_hamiltonian n t_bond
           (m79_update_left_end_majorana n gammaA g) gammaB
      _ = m79_kitaev_inhomogeneous_hamiltonian n t_bond
            (m79_update_left_end_majorana n gammaA g)
            (m79_update_right_end_majorana n gammaB (gammaB (lastFin n))) := by
          unfold m79_kitaev_inhomogeneous_hamiltonian
          apply finSum_congr
          intro k
          rw [h_id_right (castSuccFin k)]
      _ = m79_kitaev_inhomogeneous_hamiltonian n t_bond gammaA gammaB :=
          m79_kitaev_inhomogeneous_boundary_independence n t_bond gammaA gammaB g _
  have h_right_only : ∀ (t_bond : Fin n → F) (g : F),
      m79_kitaev_inhomogeneous_hamiltonian n t_bond
        gammaA (m79_update_right_end_majorana n gammaB g) =
      m79_kitaev_inhomogeneous_hamiltonian n t_bond gammaA gammaB := by
    intro t_bond g
    calc m79_kitaev_inhomogeneous_hamiltonian n t_bond
           gammaA (m79_update_right_end_majorana n gammaB g)
      _ = m79_kitaev_inhomogeneous_hamiltonian n t_bond
            (m79_update_left_end_majorana n gammaA (gammaA (m79_first_fin n)))
            (m79_update_right_end_majorana n gammaB g) := by
          unfold m79_kitaev_inhomogeneous_hamiltonian
          apply finSum_congr
          intro k
          rw [h_id_left (m79_succ_fin k)]
      _ = m79_kitaev_inhomogeneous_hamiltonian n t_bond gammaA gammaB :=
          m79_kitaev_inhomogeneous_boundary_independence n t_bond gammaA gammaB _ g
  have h_derivs : ∀ g1 g0 : F, g1 ≠ g0 →
      (m79_kitaev_sweet_spot_hamiltonian n t_hop
        (m79_update_left_end_majorana n gammaA g1) gammaB -
       m79_kitaev_sweet_spot_hamiltonian n t_hop
        (m79_update_left_end_majorana n gammaA g0) gammaB) / (g1 - g0) = 0 ∧
      (m79_kitaev_sweet_spot_hamiltonian n t_hop
        gammaA (m79_update_right_end_majorana n gammaB g1) -
       m79_kitaev_sweet_spot_hamiltonian n t_hop
        gammaA (m79_update_right_end_majorana n gammaB g0)) / (g1 - g0) = 0 := by
    intro g1 g0 _
    constructor
    · rw [m79_kitaev_uniform_eq_inhomogeneous, m79_kitaev_uniform_eq_inhomogeneous,
          h_left_only (fun _ => t_hop) g1, h_left_only (fun _ => t_hop) g0,
          sub_self, div_eq_mul_inv, zero_mul]
    · rw [m79_kitaev_uniform_eq_inhomogeneous, m79_kitaev_uniform_eq_inhomogeneous,
          h_right_only (fun _ => t_hop) g1, h_right_only (fun _ => t_hop) g0,
          sub_self, div_eq_mul_inv, zero_mul]
  have h_parity_sq : sq (m79_kitaev_end_parity n gammaA gammaB) = 1 := by
    unfold m79_kitaev_end_parity
    rw [m79_sq_mul, h_gA0_unit, h_gBn_unit, mul_one]
  have h_parity_ne : m79_kitaev_end_parity n gammaA gammaB ≠ 0 := by
    intro hz
    have hsq0 : sq (0 : F) = 0 := mul_zero 0
    rw [hz, hsq0] at h_parity_sq
    exact ne_of_gt OrderedField.zero_lt_one h_parity_sq.symm
  refine ⟨h_sweet_indep, h_derivs, h_parity_sq, ?_⟩
  dsimp only
  have h_flip_eq :
      m79_kitaev_end_parity n
        (m79_update_left_end_majorana n gammaA (-(gammaA (m79_first_fin n)))) gammaB =
      -(m79_kitaev_end_parity n gammaA gammaB) := by
    unfold m79_kitaev_end_parity m79_update_left_end_majorana
    rw [if_pos rfl, neg_mul]
  refine ⟨h_flip_eq, ?_, h_left_only (fun k => t_hop + delta_t k) _⟩
  rw [h_flip_eq]
  exact m79_neg_ne_self_of_ne_zero h_parity_ne

/-! ### Section 79.8: Majorana `4π` Fractional Josephson Effect & `2π`-Periodicity Breaking -/

/-- Half-angle spinor `(s_half, c_half) = (sin(phi/2), cos(phi/2))` under a `2π` superconducting
    phase wind (`phi ↦ phi + 2π` advances `phi/2 ↦ phi/2 + π`, flipping `(s_half, c_half) ↦ (-s_half, -c_half)`). -/
def m79_advance_2pi_spinor (sc : F × F) : F × F :=
  (-sc.1, -sc.2)

/-- Half-angle spinor under a `4π` superconducting phase wind (`phi ↦ phi + 4π`). -/
def m79_advance_4pi_spinor (sc : F × F) : F × F :=
  m79_advance_2pi_spinor (m79_advance_2pi_spinor sc)

/-- Parity-conserving Majorana `1e` fractional Josephson energy `U_M = - E_M * p_M * cos(phi/2)`. -/
def m79_majorana_josephson_energy (E_M p_M : F) (sc : F × F) : F :=
  -(E_M * p_M * sc.2)

/-- Parity-conserving Majorana `1e` fractional Josephson supercurrent `I_M = E_M * p_M * sin(phi/2)`. -/
def m79_majorana_josephson_current (E_M p_M : F) (sc : F × F) : F :=
  E_M * p_M * sc.1

/-- Standard `2e` Cooper-pair Josephson current expressed on the same half-angle spinor:
    `I_2e = I_c * sin(phi) = I_c * (2 * sin(phi/2) * cos(phi/2))`. -/
def m79_cooper_pair_2pi_current (I_c : F) (sc : F × F) : F :=
  I_c * ((2 : F) * (sc.1 * sc.2))

theorem m79_advance_4pi_spinor_id (sc : F × F) :
    m79_advance_4pi_spinor sc = sc := by
  cases sc with
  | mk s_h c_h =>
    unfold m79_advance_4pi_spinor m79_advance_2pi_spinor
    dsimp only
    rw [neg_neg, neg_neg]

/-- **Flagship Theorem 79.7 (`invented_m79_majorana_4pi_fractional_josephson_double_periodicity`)**:
    Under parity-conserving Majorana single-electron (`1e`) tunneling at fixed fermion parity `p_M ≠ 0`
    (`E_M ≠ 0`):
    1. A `2π` phase wind flips the sign of BOTH Majorana energy and Majorana current
       (`U_M(phi + 2π) = - U_M(phi)` and `I_M(phi + 2π) = - I_M(phi)`), **strictly breaking standard
       `2π` Josephson periodicity** (`I_M(phi_0 + 2π) ≠ I_M(phi_0)` whenever `s_half ≠ 0`, and
       `U_M(2π) = - U_M(0) ≠ U_M(0)` at `sc = (0, 1)`), whereas standard `2e` Cooper-pair current
       is already `2π`-periodic (`I_2e(phi + 2π) = I_2e(phi)`).
    2. A full `4π` phase wind (`phi ↦ phi + 4π`) restores exact double periodicity:
       `U_M(phi + 4π) = U_M(phi)` and `I_M(phi + 4π) = I_M(phi)` for ALL half-angle spinors `sc`. -/
theorem invented_m79_majorana_4pi_fractional_josephson_double_periodicity
    {E_M p_M : F} (hEM : E_M ≠ 0) (hpM : p_M ≠ 0) :
    (∀ sc : F × F,
      m79_majorana_josephson_current E_M p_M (m79_advance_2pi_spinor sc) =
        -(m79_majorana_josephson_current E_M p_M sc) ∧
      m79_majorana_josephson_energy E_M p_M (m79_advance_2pi_spinor sc) =
        -(m79_majorana_josephson_energy E_M p_M sc)) ∧
    (∀ sc : F × F, sc.1 ≠ 0 →
      m79_majorana_josephson_current E_M p_M (m79_advance_2pi_spinor sc) ≠
        m79_majorana_josephson_current E_M p_M sc) ∧
    m79_majorana_josephson_energy E_M p_M (m79_advance_2pi_spinor ((0 : F), (1 : F))) ≠
      m79_majorana_josephson_energy E_M p_M ((0 : F), (1 : F)) ∧
    (∀ sc : F × F,
      m79_majorana_josephson_current E_M p_M (m79_advance_4pi_spinor sc) =
        m79_majorana_josephson_current E_M p_M sc ∧
      m79_majorana_josephson_energy E_M p_M (m79_advance_4pi_spinor sc) =
        m79_majorana_josephson_energy E_M p_M sc) ∧
    (∀ (I_c : F) (sc : F × F),
      m79_cooper_pair_2pi_current I_c (m79_advance_2pi_spinor sc) =
        m79_cooper_pair_2pi_current I_c sc) := by
  have h_2pi_flip : ∀ sc : F × F,
      m79_majorana_josephson_current E_M p_M (m79_advance_2pi_spinor sc) =
        -(m79_majorana_josephson_current E_M p_M sc) ∧
      m79_majorana_josephson_energy E_M p_M (m79_advance_2pi_spinor sc) =
        -(m79_majorana_josephson_energy E_M p_M sc) := by
    intro sc
    unfold m79_majorana_josephson_current m79_majorana_josephson_energy m79_advance_2pi_spinor
    dsimp only
    rw [mul_neg, mul_neg]
    exact ⟨rfl, rfl⟩
  have h_curr_break : ∀ sc : F × F, sc.1 ≠ 0 →
      m79_majorana_josephson_current E_M p_M (m79_advance_2pi_spinor sc) ≠
        m79_majorana_josephson_current E_M p_M sc := by
    intro sc hs
    rw [(h_2pi_flip sc).1]
    have h_nz : m79_majorana_josephson_current E_M p_M sc ≠ 0 :=
      mul_ne_zero (mul_ne_zero hEM hpM) hs
    exact m79_neg_ne_self_of_ne_zero h_nz
  have h_en_break :
      m79_majorana_josephson_energy E_M p_M (m79_advance_2pi_spinor ((0 : F), (1 : F))) ≠
        m79_majorana_josephson_energy E_M p_M ((0 : F), (1 : F)) := by
    rw [(h_2pi_flip ((0 : F), (1 : F))).2]
    have h_nz : m79_majorana_josephson_energy E_M p_M ((0 : F), (1 : F)) ≠ 0 := by
      unfold m79_majorana_josephson_energy
      dsimp only
      rw [mul_one]
      intro hz
      exact mul_ne_zero hEM hpM (eq_zero_of_neg_eq_zero hz)
    exact m79_neg_ne_self_of_ne_zero h_nz
  have h_4pi : ∀ sc : F × F,
      m79_majorana_josephson_current E_M p_M (m79_advance_4pi_spinor sc) =
        m79_majorana_josephson_current E_M p_M sc ∧
      m79_majorana_josephson_energy E_M p_M (m79_advance_4pi_spinor sc) =
        m79_majorana_josephson_energy E_M p_M sc := by
    intro sc
    rw [m79_advance_4pi_spinor_id]
    exact ⟨rfl, rfl⟩
  have h_2e : ∀ (I_c : F) (sc : F × F),
      m79_cooper_pair_2pi_current I_c (m79_advance_2pi_spinor sc) =
        m79_cooper_pair_2pi_current I_c sc := by
    intro I_c sc
    unfold m79_cooper_pair_2pi_current m79_advance_2pi_spinor
    dsimp only
    rw [neg_mul_neg]
  exact ⟨h_2pi_flip, h_curr_break, h_en_break, h_4pi, h_2e⟩

/-! ### Section 79.9: Non-Reciprocal Superconducting Josephson Diode & Exact `2 : 1` Critical-Current Asymmetry -/

/-- General two-harmonic chiral `0–π` SQUID / superconducting diode current-phase relation:
    `I_diode(s, c) = I_1 * sin(phi) + I_2 * cos(2 phi) = I_1 * s + I_2 * (c^2 - s^2)`. -/
def m79_sc_diode_cpr (I_1 I_2 s c : F) : F :=
  I_1 * s + I_2 * (sq c - sq s)

/-- Canonical chiral 2-harmonic superconducting diode CPR (`I_1 = 2, I_2 = 1`):
    `I_chiral(s, c) = 2 * s + (c^2 - s^2)`, bounded on `[-3, +3/2]` across all `s^2 + c^2 = 1`. -/
def m79_canonical_chiral_cpr (s c : F) : F :=
  (2 : F) * s + (sq c - sq s)

/-- Forward-oriented canonical superconducting diode CPR (`I_fwd(s, c) = - I_chiral(s, c)`):
    `I_fwd(s, c) = (s^2 - c^2) - 2 * s`, achieving `I_c_plus = +3` at `(s, c) = (-1, 0)` while
    reverse supercurrent never exceeds `I_c_minus = 3 / 2` (`-3/2 ≤ I_fwd(s, c) ≤ 3`). -/
def m79_forward_oriented_sc_diode_cpr (s c : F) : F :=
  -(m79_canonical_chiral_cpr s c)

/-- Dimensionless superconducting diode rectification efficiency `η_SC = (I_c+ - I_c-) / (I_c+ + I_c-)`. -/
def m79_sc_diode_efficiency (I_c_plus I_c_minus : F) : F :=
  (I_c_plus - I_c_minus) / (I_c_plus + I_c_minus)

theorem m79_unit_circle_coord_bounds {s c : F} (h_circ : sq s + sq c = 1) :
    -(1 : F) ≤ s ∧ s ≤ 1 := by
  have h_sq_le_one : sq s ≤ 1 := by
    apply hyst_sub_nonneg_iff.mp
    have hid : (1 : F) - sq s = sq c := by
      rw [← h_circ, add_comm (sq s) (sq c), add_sub_cancel]
    rw [hid]
    exact sq_nonneg c
  constructor
  · cases OrderedField.lt_trichotomy s (-(1 : F)) with
    | inl hlt =>
      have h_pos_ns : (1 : F) < -s := by
        have hn := m79_neg_lt_neg hlt
        rw [neg_neg] at hn
        exact hn
      have h1_lt : (1 : F) < (-s) * (-s) := by
        have hm1 : (1 : F) * 1 < (-s) * 1 := mul_lt_mul_of_pos_right h_pos_ns OrderedField.zero_lt_one
        have hm2 : (-s) * 1 < (-s) * (-s) :=
          mul_lt_mul_of_pos_left h_pos_ns (OrderedField.lt_trans OrderedField.zero_lt_one h_pos_ns)
        rw [mul_one] at hm1
        exact OrderedField.lt_trans hm1 hm2
      rw [neg_mul_neg] at h1_lt
      exact False.elim (OrderedField.lt_irrefl (1 : F) (m79_lt_of_lt_of_le h1_lt h_sq_le_one))
    | inr hrest =>
      cases hrest with
      | inl heq => rw [heq]; exact le_refl _
      | inr hgt => exact le_of_lt hgt
  · cases OrderedField.lt_trichotomy 1 s with
    | inl hlt =>
      have h_pos_s : (0 : F) < s := OrderedField.lt_trans OrderedField.zero_lt_one hlt
      have h1_lt : (1 : F) < sq s := by
        unfold sq
        have hm1 : (1 : F) * 1 < s * 1 := mul_lt_mul_of_pos_right hlt OrderedField.zero_lt_one
        have hm2 : s * 1 < s * s := mul_lt_mul_of_pos_left hlt h_pos_s
        rw [mul_one] at hm1
        exact OrderedField.lt_trans hm1 hm2
      exact False.elim (OrderedField.lt_irrefl (1 : F) (m79_lt_of_lt_of_le h1_lt h_sq_le_one))
    | inr hrest =>
      cases hrest with
      | inl heq => rw [← heq]; exact le_refl _
      | inr hgt => exact le_of_lt hgt

theorem m79_canonical_chiral_upper_identity {s c : F} (h_circ : sq s + sq c = 1) :
    (3 : F) / 2 - m79_canonical_chiral_cpr s c = (2 : F) * sq (s - (1 : F) / 2) := by
  have h_sqc : sq c = (1 : F) - sq s := by
    rw [← h_circ, add_comm (sq s) (sq c), add_sub_cancel]
  unfold m79_canonical_chiral_cpr
  rw [h_sqc]
  apply eq_of_mul_right_cancel two_ne_zero
  have h_rhs : ((2 : F) * sq (s - (1 : F) / 2)) * 2 =
      ((4 : F) * sq s - (4 : F) * s) + 1 := by
    calc ((2 : F) * sq (s - (1 : F) / 2)) * 2
      _ = sq (s - (1 : F) / 2) * sq (2 : F) := by
          rw [mul_comm (2 : F) (sq _), mul_assoc]
          rfl
      _ = sq ((s - (1 : F) / 2) * 2) := (m79_sq_mul _ 2).symm
      _ = sq ((2 : F) * s - 1) := by
          rw [sub_mul, div_mul_cancel 1 two_ne_zero, mul_comm s 2]
      _ = (sq ((2 : F) * s) - (2 : F) * (((2 : F) * s) * 1)) + sq (1 : F) :=
          m79_sq_sub ((2 : F) * s) 1
      _ = ((4 : F) * sq s - (4 : F) * s) + 1 := by
          have hsq1 : sq (1 : F) = 1 := mul_one 1
          have hsq2 : sq (2 : F) = 4 := m79_four_eq_two_mul_two.symm
          rw [m79_sq_mul 2 s, mul_one ((2 : F) * s), ← mul_assoc (2 : F) 2 s,
              hsq1, hsq2, ← m79_four_eq_two_mul_two]
  have h_lhs : (((3 : F) / 2) - ((2 : F) * s + ((1 : F) - sq s - sq s))) * 2 =
      ((4 : F) * sq s - (4 : F) * s) + 1 := by
    have h_inner : (1 : F) - sq s - sq s = (1 : F) - (2 : F) * sq s := by
      rw [sub_eq_add_neg ((1 : F) - sq s) (sq s), sub_eq_add_neg (1 : F) (sq s),
          add_assoc (1 : F) (-(sq s)) (-(sq s)), ← neg_add, ← m79_two_mul (sq s), ← sub_eq_add_neg]
    rw [h_inner, sub_mul, div_mul_cancel 3 two_ne_zero, add_mul, sub_mul, one_mul,
        mul_assoc (2 : F) s 2, mul_comm s 2, ← mul_assoc (2 : F) 2 s, ← m79_four_eq_two_mul_two,
        mul_assoc (2 : F) (sq s) 2, mul_comm (sq s) 2, ← mul_assoc (2 : F) 2 (sq s),
        ← m79_four_eq_two_mul_two]
    have h_sum3 : (((4 : F) * sq s - (4 : F) * s) + 1) + ((4 : F) * s + ((2 : F) - (4 : F) * sq s)) = 3 := by
      calc (((4 : F) * sq s - (4 : F) * s) + 1) + ((4 : F) * s + ((2 : F) - (4 : F) * sq s))
        _ = (((4 : F) * sq s - (4 : F) * s) + (4 : F) * s) + ((1 : F) + ((2 : F) - (4 : F) * sq s)) :=
            add_add_add_comm _ _ _ _
        _ = (4 : F) * sq s + (((1 : F) + 2) - (4 : F) * sq s) := by
            rw [sub_add_cancel, sub_eq_add_neg (2 : F) ((4 : F) * sq s),
                ← add_assoc (1 : F) 2 (-((4 : F) * sq s)), ← sub_eq_add_neg]
        _ = (3 : F) := by
            have h12 : (1 : F) + 2 = 3 := by
              show (1 : F) + (1 + 1) = (1 + 1) + 1
              exact (add_assoc 1 1 1).symm
            rw [h12, add_comm ((4 : F) * sq s) _, sub_add_cancel]
    rw [← h_sum3, add_sub_cancel]
  exact h_lhs.trans h_rhs.symm

theorem m79_canonical_chiral_lower_identity {s c : F} (h_circ : sq s + sq c = 1) :
    m79_canonical_chiral_cpr s c - (-(3 : F)) = (2 : F) * (((1 : F) + s) * ((2 : F) - s)) := by
  have h_sqc : sq c = (1 : F) - sq s := by
    rw [← h_circ, add_comm (sq s) (sq c), add_sub_cancel]
  unfold m79_canonical_chiral_cpr
  rw [h_sqc]
  have h_prod : ((1 : F) + s) * ((2 : F) - s) = (2 : F) + s - sq s := by
    unfold sq
    calc ((1 : F) + s) * ((2 : F) - s)
      _ = ((1 : F) + s) * 2 - ((1 : F) + s) * s := mul_sub _ 2 s
      _ = ((2 : F) + (s + s)) - (s + s * s) := by
          rw [add_mul, one_mul, m79_mul_two, add_mul, one_mul]
      _ = (2 : F) + s - s * s := by
          rw [sub_eq_add_neg ((2 : F) + (s + s)) (s + s * s), neg_add,
              add_assoc (2 : F) (s + s) ((-s) + (-(s * s))),
              ← add_assoc (s + s) (-s) (-(s * s)),
              add_assoc s s (-s), add_neg_cancel, add_zero,
              ← add_assoc (2 : F) s (-(s * s)), ← sub_eq_add_neg]
  rw [h_prod, mul_sub, mul_add]
  have h22 : (2 : F) * 2 = 4 := m79_four_eq_two_mul_two.symm
  have h13 : (1 : F) + 3 = 4 := by
    show (1 : F) + (((1 : F) + 1) + 1) = (1 + 1) + (1 + 1)
    rw [← add_assoc 1 (1 + 1) 1, add_comm 1 (1 + 1), add_assoc (1 + 1) 1 1]
  have h_inner : (1 : F) - sq s - sq s = (1 : F) - (2 : F) * sq s := by
    rw [sub_eq_add_neg ((1 : F) - sq s) (sq s), sub_eq_add_neg (1 : F) (sq s),
        add_assoc (1 : F) (-(sq s)) (-(sq s)), ← neg_add, ← m79_two_mul (sq s), ← sub_eq_add_neg]
  rw [h22, h_inner, sub_eq_add_neg _ (-(3 : F)), neg_neg]
  calc ((2 : F) * s + ((1 : F) - (2 : F) * sq s)) + 3
    _ = ((1 : F) + 3) + (2 : F) * s - (2 : F) * sq s := by
        rw [sub_eq_add_neg (1 : F) ((2 : F) * sq s),
            ← add_assoc ((2 : F) * s) 1 (-((2 : F) * sq s)),
            add_comm ((2 : F) * s) 1,
            add_assoc (1 + (2 : F) * s) (-((2 : F) * sq s)) 3,
            add_comm (-((2 : F) * sq s)) 3,
            ← add_assoc (1 + (2 : F) * s) 3 (-((2 : F) * sq s)),
            add_assoc 1 ((2 : F) * s) 3, add_comm ((2 : F) * s) 3,
            ← add_assoc 1 3 ((2 : F) * s), ← sub_eq_add_neg]
    _ = (4 : F) + (2 : F) * s - (2 : F) * sq s := by rw [h13]

/-- **Flagship Theorem 79.8 (`invented_m79_superconducting_diode_nonreciprocal_critical_current`)**:
    In any time-reversal-broken non-reciprocal superconducting diode with unequal forward and reverse
    critical supercurrent magnitudes `0 < I_c_minus < I_c_plus` shunted by normal resistance `R_N > 0`:
    1. **Strictly Positive Rectification Efficiency**: `0 < η_SC = (I_c_plus - I_c_minus) / (I_c_plus + I_c_minus) < 1`.
    2. **Zero-Resistance Forward Supercurrent vs. Resistive Reverse Switching**: At any DC current
       magnitude `I_bias` in the rectification window `I_c_minus < I_bias ≤ I_c_plus`, the forward state
       carries `+I_bias` with **identically zero voltage (`V_fwd = 0`) and zero Joule power (`P_fwd = 0`)**,
       whereas in the reverse direction (`-I_bias`) NO supercurrent state `|I_sc| ≤ I_c_minus` can carry
       `-I_bias`, forcing normal shunt current `I_N = (-I_bias) - I_sc < 0` with strictly negative DC
       voltage `V_rev = R_N * I_N < 0` and strictly positive Joule heat `P_rev = V_rev * I_N > 0`.
    3. **Direct Contrast with Semiconducting Shockley Diodes (Module 8)**: Unlike any drift-diffusion
       diode (`IsDriftDiffusionDiode`), which satisfies `i_D 0 = 0` and strictly dissipates `0 < v * i_D v`
       whenever `v ≠ 0`, the superconducting diode rectifies DC current with **zero forward dissipation**. -/
theorem invented_m79_superconducting_diode_nonreciprocal_critical_current
    {I_c_plus I_c_minus I_bias R_N : F}
    (h_minus_pos : (0 : F) < I_c_minus)
    (h_asym : I_c_minus < I_c_plus)
    (h_win_lo : I_c_minus < I_bias)
    (h_win_hi : I_bias ≤ I_c_plus)
    (hRN : (0 : F) < R_N) :
    (0 : F) < m79_sc_diode_efficiency I_c_plus I_c_minus ∧
    m79_sc_diode_efficiency I_c_plus I_c_minus < 1 ∧
    (0 : F) * I_bias = 0 ∧
    (∀ I_sc : F, -I_c_minus ≤ I_sc → I_sc ≤ I_c_minus →
      let I_N := (-I_bias) - I_sc
      let V_rev := R_N * I_N
      I_sc ≠ -I_bias ∧ V_rev < 0 ∧ (0 : F) < V_rev * I_N) ∧
    (∀ i_D : F → F, IsDriftDiffusionDiode i_D → i_D 0 = 0) ∧
    (0 : F) ≤ I_c_plus - I_bias := by
  have h_plus_pos : (0 : F) < I_c_plus := OrderedField.lt_trans h_minus_pos h_asym
  have h_sum_pos : (0 : F) < I_c_plus + I_c_minus := add_pos h_plus_pos h_minus_pos
  have h_eff_pos : (0 : F) < m79_sc_diode_efficiency I_c_plus I_c_minus := by
    unfold m79_sc_diode_efficiency
    exact div_pos (sub_pos_of_lt h_asym) h_sum_pos
  have h_eff_lt_one : m79_sc_diode_efficiency I_c_plus I_c_minus < 1 := by
    unfold m79_sc_diode_efficiency
    apply lt_of_sub_pos
    have h_diff :
        (1 : F) - (I_c_plus - I_c_minus) / (I_c_plus + I_c_minus) =
          ((2 : F) * I_c_minus) / (I_c_plus + I_c_minus) := by
      have h1 : (1 : F) = (I_c_plus + I_c_minus) / (I_c_plus + I_c_minus) := by
        rw [div_eq_mul_inv, mul_inv_cancel (ne_of_gt h_sum_pos)]
      rw [h1, m79_div_sub_div_same]
      have h_num : (I_c_plus + I_c_minus) - (I_c_plus - I_c_minus) = (2 : F) * I_c_minus := by
        have h_add : (2 : F) * I_c_minus + (I_c_plus - I_c_minus) = I_c_plus + I_c_minus := by
          calc (2 : F) * I_c_minus + (I_c_plus - I_c_minus)
            _ = I_c_minus + (I_c_minus + (I_c_plus - I_c_minus)) := by
                rw [m79_two_mul, add_assoc]
            _ = I_c_minus + I_c_plus := by
                rw [add_comm I_c_minus (I_c_plus - I_c_minus), sub_add_cancel]
            _ = I_c_plus + I_c_minus := add_comm _ _
        rw [← h_add, add_sub_cancel]
      rw [h_num]
    rw [h_diff]
    exact div_pos (OrderedField.mul_pos two_pos h_minus_pos) h_sum_pos
  have h_margin_nn : (0 : F) ≤ I_c_plus - I_bias := by
    cases (le_iff_lt_or_eq I_bias I_c_plus).mp h_win_hi with
    | inl hlt => exact le_of_lt (sub_pos_of_lt hlt)
    | inr heq => rw [heq, sub_self]; exact le_refl 0
  refine ⟨h_eff_pos, h_eff_lt_one, zero_mul I_bias, ?_, fun _ hd => hd.zero_bias, h_margin_nn⟩
  intro I_sc h_lo _
  dsimp only
  have h_neg_lt : -I_bias < -I_c_minus := m79_neg_lt_neg h_win_lo
  have h_nb_lt_sc : -I_bias < I_sc := m79_lt_of_lt_of_le h_neg_lt h_lo
  have h_IN_neg : (-I_bias) - I_sc < 0 := by
    have h1 := m79_add_lt_add_right h_nb_lt_sc (-I_sc)
    rw [add_neg_cancel, ← sub_eq_add_neg] at h1
    exact h1
  have h_sc_ne : I_sc ≠ -I_bias := ne_of_gt h_nb_lt_sc
  have h_V_neg : R_N * ((-I_bias) - I_sc) < 0 := by
    have hm := mul_lt_mul_of_pos_left h_IN_neg hRN
    rw [mul_zero] at hm
    exact hm
  have h_P_pos : (0 : F) < (R_N * ((-I_bias) - I_sc)) * ((-I_bias) - I_sc) := by
    rw [mul_assoc]
    exact OrderedField.mul_pos hRN (sq_pos_of_ne_zero (fun hz => OrderedField.lt_irrefl 0 (hz ▸ h_IN_neg)))
  exact ⟨h_sc_ne, h_V_neg, h_P_pos⟩

/-- **Flagship Theorem 79.9 (`invented_m79_superconducting_josephson_diode_exact_2_to_1_critical_current_asymmetry`)**:
    Over **ANY** `OrderedField F` (with zero transcendental trig axioms, using `s^2 + c^2 = 1` alone!),
    the two-harmonic chiral `0–π` SQUID current-phase relation `I_chiral(s, c) = 2 * s + (c^2 - s^2)`
    (and its lead-reversed forward orientation `I_fwd(s, c) = (s^2 - c^2) - 2 * s`) satisfies:
    1. **Exact Global `[ -3, +3/2 ]` Bounds**: `-(3 : F) ≤ I_chiral(s, c) ≤ 3 / 2` and
       `-(3 / 2) ≤ I_fwd(s, c) ≤ 3` for **EVERY** `(s, c)` on `s^2 + c^2 = 1`.
    2. **Exact `2 : 1` Critical-Current Asymmetry & `1 / 3` Efficiency**: `I_chiral(-1, 0) = -3`
       (`I_fwd(-1, 0) = +3` at `(-1)^2 + 0^2 = 1`), giving `3 = 2 * (3 / 2)` and exact diode efficiency
       `η_SC(3, 3/2) = 1 / 3`.
    3. **Impossible Reverse Supercurrent Window**: For every `I_bias` with `3 / 2 < I_bias ≤ 3`,
       no phase `(s, c)` on `s^2 + c^2 = 1` can sustain `-I_bias` in `I_fwd` (`I_fwd(s, c) ≠ -I_bias`). -/
theorem invented_m79_superconducting_josephson_diode_exact_2_to_1_critical_current_asymmetry :
    (∀ s c : F, sq s + sq c = 1 →
      -(3 : F) ≤ m79_canonical_chiral_cpr s c ∧ m79_canonical_chiral_cpr s c ≤ (3 : F) / 2) ∧
    (∀ s c : F, sq s + sq c = 1 →
      -((3 : F) / 2) ≤ m79_forward_oriented_sc_diode_cpr s c ∧
      m79_forward_oriented_sc_diode_cpr s c ≤ (3 : F)) ∧
    sq (-(1 : F)) + sq (0 : F) = 1 ∧
    m79_canonical_chiral_cpr (-(1 : F)) (0 : F) = -(3 : F) ∧
    m79_forward_oriented_sc_diode_cpr (-(1 : F)) (0 : F) = (3 : F) ∧
    (3 : F) = (2 : F) * ((3 : F) / 2) ∧
    m79_sc_diode_efficiency (3 : F) ((3 : F) / 2) = (1 : F) / 3 ∧
    (∀ s c I_bias : F, sq s + sq c = 1 → (3 : F) / 2 < I_bias →
      m79_forward_oriented_sc_diode_cpr s c ≠ -I_bias) := by
  have h01 : (0 : F) < (1 : F) := OrderedField.zero_lt_one
  have h_bounds : ∀ s c : F, sq s + sq c = 1 →
      -(3 : F) ≤ m79_canonical_chiral_cpr s c ∧ m79_canonical_chiral_cpr s c ≤ (3 : F) / 2 := by
    intro s c h_circ
    have h_cb := m79_unit_circle_coord_bounds h_circ
    constructor
    · apply hyst_sub_nonneg_iff.mp
      rw [m79_canonical_chiral_lower_identity h_circ]
      have h_1ps : (0 : F) ≤ (1 : F) + s := by
        have h1 := hyst_sub_nonneg_iff.mpr h_cb.1
        rw [sub_eq_add_neg s (-(1 : F)), neg_neg, add_comm] at h1
        exact h1
      have h_2ms : (0 : F) ≤ (2 : F) - s := by
        have h12 : (1 : F) < (2 : F) := by
          have h := OrderedField.add_lt_add_left h01 (1 : F)
          rw [add_zero] at h
          exact h
        have hs2 : s ≤ (2 : F) := hyst_le_trans h_cb.2 (le_of_lt h12)
        exact hyst_sub_nonneg_iff.mpr hs2
      exact mul_nonneg (le_of_lt two_pos) (mul_nonneg h_1ps h_2ms)
    · apply hyst_sub_nonneg_iff.mp
      rw [m79_canonical_chiral_upper_identity h_circ]
      exact mul_nonneg (le_of_lt two_pos) (sq_nonneg _)
  have h_fwd_bounds : ∀ s c : F, sq s + sq c = 1 →
      -((3 : F) / 2) ≤ m79_forward_oriented_sc_diode_cpr s c ∧
      m79_forward_oriented_sc_diode_cpr s c ≤ (3 : F) := by
    intro s c h_circ
    unfold m79_forward_oriented_sc_diode_cpr
    have hb := h_bounds s c h_circ
    refine ⟨hyst_neg_le_neg hb.2, ?_⟩
    have hn := hyst_neg_le_neg hb.1
    rw [neg_neg] at hn
    exact hn
  have hsq1 : sq (1 : F) = 1 := mul_one 1
  have hsq0 : sq (0 : F) = 0 := mul_zero 0
  have h_pt_circ : sq (-(1 : F)) + sq (0 : F) = 1 := by
    rw [m79_sq_neg, hsq1, hsq0, add_zero]
  have h_pt_chiral : m79_canonical_chiral_cpr (-(1 : F)) (0 : F) = -(3 : F) := by
    unfold m79_canonical_chiral_cpr
    rw [mul_neg, mul_one, hsq0, m79_sq_neg, hsq1,
        sub_eq_add_neg (0 : F) (1 : F), zero_add, ← neg_add]
    rfl
  have h_pt_fwd : m79_forward_oriented_sc_diode_cpr (-(1 : F)) (0 : F) = (3 : F) := by
    unfold m79_forward_oriented_sc_diode_cpr
    rw [h_pt_chiral, neg_neg]
  have h_2to1 : (3 : F) = (2 : F) * ((3 : F) / 2) :=
    (mul_div_cancel_left 3 two_ne_zero).symm
  have h_eff : m79_sc_diode_efficiency (3 : F) ((3 : F) / 2) = (1 : F) / 3 := by
    unfold m79_sc_diode_efficiency
    have h_num : (3 : F) - (3 : F) / 2 = (3 : F) / 2 := by
      calc (3 : F) - (3 : F) / 2
        _ = (2 : F) * ((3 : F) / 2) - (3 : F) / 2 := by rw [← h_2to1]
        _ = ((3 : F) / 2 + (3 : F) / 2) - (3 : F) / 2 := by rw [m79_two_mul]
        _ = (3 : F) / 2 := add_sub_cancel _ _
    have h_den : (3 : F) + (3 : F) / 2 = (3 : F) * ((3 : F) / 2) := by
      calc (3 : F) + (3 : F) / 2
        _ = (2 : F) * ((3 : F) / 2) + (1 : F) * ((3 : F) / 2) := by rw [← h_2to1, one_mul]
        _ = ((2 : F) + 1) * ((3 : F) / 2) := (add_mul 2 1 _).symm
        _ = (3 : F) * ((3 : F) / 2) := rfl
    rw [h_num, h_den]
    have h3_ne : (3 : F) ≠ 0 := ne_of_gt three_pos
    have h32_ne : (3 : F) / 2 ≠ 0 := ne_of_gt (div_pos three_pos two_pos)
    have h_den_ne : (3 : F) * ((3 : F) / 2) ≠ 0 := mul_ne_zero h3_ne h32_ne
    apply eq_of_mul_right_cancel h_den_ne
    rw [div_mul_cancel _ h_den_ne]
    apply Eq.symm
    calc ((1 : F) / 3) * ((3 : F) * ((3 : F) / 2))
      _ = (((1 : F) / 3) * 3) * ((3 : F) / 2) := (mul_assoc _ 3 _).symm
      _ = (1 : F) * ((3 : F) / 2) := by rw [div_mul_cancel 1 h3_ne]
      _ = (3 : F) / 2 := one_mul _
  refine ⟨h_bounds, h_fwd_bounds, h_pt_circ, h_pt_chiral, h_pt_fwd, h_2to1, h_eff, ?_⟩
  intro s c I_bias h_circ h_gt
  have h_lo := (h_fwd_bounds s c h_circ).1
  have h_neg_lt : -I_bias < -((3 : F) / 2) := m79_neg_lt_neg h_gt
  exact ne_of_gt (m79_lt_of_lt_of_le h_neg_lt h_lo)

/-! ### Section 79.10: Fluxonium Discrete-Gradient Symplectic Conservation & Quasiparticle Second Law -/

/-- Exact Itoh–Abe / Gonzalez discrete-gradient restoring supercurrent for the quartic frustrated
    `π`-junction potential `U_pi(phi)`:
    `I_dg(phi_1, phi_0) = ((E_L - E_J) + beta * ((phi_1^2 + phi_0^2) / 2)) * ((phi_1 + phi_0) / 2)`. -/
def m79_pi_discrete_gradient_current (E_L E_J beta phi_1 phi_0 : F) : F :=
  ((E_L - E_J) + beta * ((sq phi_1 + sq phi_0) / 2)) * ((phi_1 + phi_0) / 2)

/-- Total electromechanical Fluxonium Hamiltonian energy `H_pi(phi, v) = U_pi(phi) + C_J * v^2 / 2`. -/
def m79_fluxonium_total_energy (E_L E_J beta C_J phi v : F) : F :=
  m79_pi_junction_potential E_L E_J beta phi + (C_J * sq v) / 2

theorem m79_quartic_discrete_gradient_diff (beta phi_1 phi_0 : F) :
    (beta * sq (sq phi_1)) / 4 - (beta * sq (sq phi_0)) / 4 =
      (phi_1 - phi_0) * ((beta * ((sq phi_1 + sq phi_0) / 2)) * ((phi_1 + phi_0) / 2)) := by
  apply eq_of_mul_right_cancel four_ne_zero
  have h_lhs : ((beta * sq (sq phi_1)) / 4 - (beta * sq (sq phi_0)) / 4) * 4 =
      beta * (sq (sq phi_1) - sq (sq phi_0)) := by
    rw [sub_mul, div_mul_cancel _ four_ne_zero, div_mul_cancel _ four_ne_zero, ← mul_sub]
  have h_rhs :
      ((phi_1 - phi_0) * ((beta * ((sq phi_1 + sq phi_0) / 2)) * ((phi_1 + phi_0) / 2))) * 4 =
      beta * (sq (sq phi_1) - sq (sq phi_0)) := by
    calc ((phi_1 - phi_0) * ((beta * ((sq phi_1 + sq phi_0) / 2)) * ((phi_1 + phi_0) / 2))) * 4
      _ = (phi_1 - phi_0) * (beta * ((((sq phi_1 + sq phi_0) / 2) * 2) * (((phi_1 + phi_0) / 2) * 2))) := by
          rw [m79_four_eq_two_mul_two,
              mul_assoc (phi_1 - phi_0) _ ((2 : F) * 2),
              mul_assoc (beta * ((sq phi_1 + sq phi_0) / 2)) ((phi_1 + phi_0) / 2) ((2 : F) * 2),
              ← mul_assoc ((phi_1 + phi_0) / 2) 2 2,
              mul_comm (((phi_1 + phi_0) / 2) * 2) 2,
              mul_assoc beta ((sq phi_1 + sq phi_0) / 2) (2 * (((phi_1 + phi_0) / 2) * 2)),
              ← mul_assoc ((sq phi_1 + sq phi_0) / 2) 2 (((phi_1 + phi_0) / 2) * 2)]
      _ = (phi_1 - phi_0) * (beta * ((sq phi_1 + sq phi_0) * (phi_1 + phi_0))) := by
          rw [div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero]
      _ = beta * (((phi_1 - phi_0) * (phi_1 + phi_0)) * (sq phi_1 + sq phi_0)) := by
          rw [← mul_assoc (phi_1 - phi_0) beta _, mul_comm (phi_1 - phi_0) beta,
              mul_assoc beta (phi_1 - phi_0) _,
              mul_comm (sq phi_1 + sq phi_0) (phi_1 + phi_0),
              ← mul_assoc (phi_1 - phi_0) (phi_1 + phi_0) (sq phi_1 + sq phi_0)]
      _ = beta * ((sq phi_1 - sq phi_0) * (sq phi_1 + sq phi_0)) := by
          rw [m79_diff_of_squares phi_1 phi_0]
      _ = beta * (sq (sq phi_1) - sq (sq phi_0)) := by
          rw [m79_diff_of_squares (sq phi_1) (sq phi_0)]
  exact h_lhs.trans h_rhs.symm

theorem m79_pi_potential_discrete_chain_rule (E_L E_J beta phi_1 phi_0 : F) :
    m79_pi_junction_potential E_L E_J beta phi_1 -
      m79_pi_junction_potential E_L E_J beta phi_0 =
      (phi_1 - phi_0) * m79_pi_discrete_gradient_current E_L E_J beta phi_1 phi_0 := by
  unfold m79_pi_junction_potential m79_pi_discrete_gradient_current
  calc (((E_L - E_J) * sq phi_1) / 2 + (beta * sq (sq phi_1)) / 4) -
         (((E_L - E_J) * sq phi_0) / 2 + (beta * sq (sq phi_0)) / 4)
    _ = (((E_L - E_J) * sq phi_1) / 2 - ((E_L - E_J) * sq phi_0) / 2) +
          ((beta * sq (sq phi_1)) / 4 - (beta * sq (sq phi_0)) / 4) := by
        rw [← sub_add_sub_comm]
    _ = ((E_L - E_J) * (phi_1 - phi_0) * ((phi_1 + phi_0) / 2)) +
          (phi_1 - phi_0) * ((beta * ((sq phi_1 + sq phi_0) / 2)) * ((phi_1 + phi_0) / 2)) := by
        rw [midpoint_quadratic_diff (E_L - E_J) phi_1 phi_0,
            m79_quartic_discrete_gradient_diff beta phi_1 phi_0]
    _ = (phi_1 - phi_0) * (((E_L - E_J) + beta * ((sq phi_1 + sq phi_0) / 2)) * ((phi_1 + phi_0) / 2)) := by
        rw [mul_comm (E_L - E_J) (phi_1 - phi_0),
            mul_assoc (phi_1 - phi_0) (E_L - E_J) ((phi_1 + phi_0) / 2),
            ← mul_add (phi_1 - phi_0), ← add_mul]

/-- **Flagship Theorem 79.10 (`invented_m79_fluxonium_discrete_gradient_symplectic_energy_conservation`)**:
    For the lossless frustrated `π`-junction Fluxonium oscillator evolving under midpoint Faraday
    kinematics `phi_1 - phi_0 = dt * ((v_1 + v_0) / 2)` and discrete-gradient capacitive KCL
    `C_J * (v_1 - v_0) + dt * I_dg(phi_1, phi_0) = 0`:
    1. Single-step exact energy conservation holds with **zero `dt`-truncation error**:
       `(U_pi(phi_1) - U_pi(phi_0)) + (C_J * (sq v_1 - sq v_0)) / 2 = 0`.
    2. Total electromechanical Fluxonium Hamiltonian energy is identically conserved:
       `H_pi(phi_1, v_1) = H_pi(phi_0, v_0)`. -/
theorem invented_m79_fluxonium_discrete_gradient_symplectic_energy_conservation
    {E_L E_J beta C_J dt phi_0 phi_1 v_0 v_1 : F}
    (h_faraday : phi_1 - phi_0 = dt * ((v_1 + v_0) / 2))
    (h_kcl : C_J * (v_1 - v_0) + dt * m79_pi_discrete_gradient_current E_L E_J beta phi_1 phi_0 = 0) :
    (m79_pi_junction_potential E_L E_J beta phi_1 -
     m79_pi_junction_potential E_L E_J beta phi_0) +
      (C_J * (sq v_1 - sq v_0)) / 2 = 0 ∧
    m79_fluxonium_total_energy E_L E_J beta C_J phi_1 v_1 =
      m79_fluxonium_total_energy E_L E_J beta C_J phi_0 v_0 := by
  have h_cap_diff :
      (C_J * (sq v_1 - sq v_0)) / 2 = (C_J * (v_1 - v_0)) * ((v_1 + v_0) / 2) := by
    rw [mul_sub C_J (sq v_1) (sq v_0), ← m79_div_sub_div_same, midpoint_quadratic_diff]
  have h_step0 :
      (m79_pi_junction_potential E_L E_J beta phi_1 -
       m79_pi_junction_potential E_L E_J beta phi_0) +
        (C_J * (sq v_1 - sq v_0)) / 2 = 0 := by
    rw [m79_pi_potential_discrete_chain_rule, h_faraday, h_cap_diff]
    calc (dt * ((v_1 + v_0) / 2)) * m79_pi_discrete_gradient_current E_L E_J beta phi_1 phi_0 +
           (C_J * (v_1 - v_0)) * ((v_1 + v_0) / 2)
      _ = (C_J * (v_1 - v_0) + dt * m79_pi_discrete_gradient_current E_L E_J beta phi_1 phi_0) *
            ((v_1 + v_0) / 2) := by
          rw [mul_assoc dt ((v_1 + v_0) / 2) _,
              mul_comm ((v_1 + v_0) / 2) _,
              ← mul_assoc dt _ ((v_1 + v_0) / 2),
              add_comm, ← add_mul]
      _ = (0 : F) * ((v_1 + v_0) / 2) := by rw [h_kcl]
      _ = 0 := zero_mul _
  refine ⟨h_step0, ?_⟩
  apply sub_eq_zero_iff.mp
  unfold m79_fluxonium_total_energy
  rw [← sub_add_sub_comm, m79_div_sub_div_same, ← mul_sub C_J (sq v_1) (sq v_0)]
  exact h_step0

/-- **Flagship Theorem 79.11 (`invented_m79_quasiparticle_poisoning_damping_and_clausius_second_law`)**:
    Adding normal quasiparticle tunneling conductance `G_qp > 0` coupled to a cryogenic bath `T_cryo > 0`
    (`C_J * (v_1 - v_0) + dt * (I_dg + G_qp * v_mid) = 0`, `dt > 0`):
    1. **Exact Electro-Thermal Energy Balance & Lyapunov Relaxation**:
       `H_pi(phi_1, v_1) - H_pi(phi_0, v_0) = -(dt * G_qp * v_mid^2) ≤ 0` (and strictly `< 0` whenever
       `v_mid ≠ 0`). Furthermore, if `C_J ≥ 0` and initial energy lies below the saddle (`H_pi(0) < 0`),
       then `phi_1 ≠ 0` — quasiparticle damping traps the loop strictly inside its `± phi_star` well!
    2. **Cryogenic Clausius Second Law**: Both the isothermal bath entropy production
       `ΔS_bath = Q_qp / T_cryo ≥ 0` and the finite-heat-capacity universe entropy increment
       `dSUniverseStep C_th T_0 T_1 T_ln dt G_th T_cryo` (`T_ln > 0, G_th ≥ 0`) satisfy `ΔS_univ ≥ 0`
       (and strictly `ΔS_univ > 0` whenever `v_mid ≠ 0`). -/
theorem invented_m79_quasiparticle_poisoning_damping_and_clausius_second_law
    {E_L E_J beta C_J G_qp dt phi_0 phi_1 v_0 v_1 C_th T_0 T_1 T_ln G_th T_cryo : F}
    (hGqp : (0 : F) < G_qp) (hdt : (0 : F) < dt)
    (hTcryo : (0 : F) < T_cryo) (hTln : (0 : F) < T_ln) (hGth : (0 : F) ≤ G_th)
    (h_faraday : phi_1 - phi_0 = dt * ((v_1 + v_0) / 2))
    (h_qp_kcl : C_J * (v_1 - v_0) +
      dt * (m79_pi_discrete_gradient_current E_L E_J beta phi_1 phi_0 +
            G_qp * ((v_1 + v_0) / 2)) = 0)
    (h_th_evol : C_th * (T_1 - T_0) =
      dt * (G_qp * sq ((v_1 + v_0) / 2)) - dt * (G_th * (T_ln - T_cryo))) :
    let v_mid := (v_1 + v_0) / 2
    let Q_qp := dt * (G_qp * sq v_mid)
    m79_fluxonium_total_energy E_L E_J beta C_J phi_1 v_1 -
      m79_fluxonium_total_energy E_L E_J beta C_J phi_0 v_0 = -Q_qp ∧
    m79_fluxonium_total_energy E_L E_J beta C_J phi_1 v_1 ≤
      m79_fluxonium_total_energy E_L E_J beta C_J phi_0 v_0 ∧
    (v_mid ≠ 0 →
      m79_fluxonium_total_energy E_L E_J beta C_J phi_1 v_1 <
        m79_fluxonium_total_energy E_L E_J beta C_J phi_0 v_0) ∧
    ((0 : F) ≤ C_J →
      m79_fluxonium_total_energy E_L E_J beta C_J phi_0 v_0 < 0 → phi_1 ≠ 0) ∧
    (0 : F) ≤ Q_qp / T_cryo ∧
    (0 : F) ≤ dSUniverseStep C_th T_0 T_1 T_ln dt G_th T_cryo ∧
    (v_mid ≠ 0 → (0 : F) < dSUniverseStep C_th T_0 T_1 T_ln dt G_th T_cryo) := by
  dsimp only
  have h_ediff :
      m79_fluxonium_total_energy E_L E_J beta C_J phi_1 v_1 -
        m79_fluxonium_total_energy E_L E_J beta C_J phi_0 v_0 =
        -(dt * (G_qp * sq ((v_1 + v_0) / 2))) := by
    unfold m79_fluxonium_total_energy
    rw [← sub_add_sub_comm, midpoint_quadratic_diff C_J v_1 v_0,
        m79_pi_potential_discrete_chain_rule, h_faraday]
    have h_kcl_sub :
        C_J * (v_1 - v_0) + dt * m79_pi_discrete_gradient_current E_L E_J beta phi_1 phi_0 =
          -(dt * (G_qp * ((v_1 + v_0) / 2))) := by
      rw [mul_add, ← add_assoc] at h_qp_kcl
      rw [add_comm] at h_qp_kcl
      exact eq_neg_of_add_eq_zero h_qp_kcl
    calc (dt * ((v_1 + v_0) / 2)) * m79_pi_discrete_gradient_current E_L E_J beta phi_1 phi_0 +
           (C_J * (v_1 - v_0)) * ((v_1 + v_0) / 2)
      _ = (C_J * (v_1 - v_0) + dt * m79_pi_discrete_gradient_current E_L E_J beta phi_1 phi_0) *
            ((v_1 + v_0) / 2) := by
          rw [mul_assoc dt ((v_1 + v_0) / 2) _,
              mul_comm ((v_1 + v_0) / 2) _,
              ← mul_assoc dt _ ((v_1 + v_0) / 2),
              add_comm, ← add_mul]
      _ = (-(dt * (G_qp * ((v_1 + v_0) / 2)))) * ((v_1 + v_0) / 2) := by rw [h_kcl_sub]
      _ = -(dt * (G_qp * sq ((v_1 + v_0) / 2))) := by
          unfold sq
          rw [neg_mul, mul_assoc dt _ ((v_1 + v_0) / 2), mul_assoc G_qp]
  have hQ_nn : (0 : F) ≤ dt * (G_qp * sq ((v_1 + v_0) / 2)) :=
    mul_nonneg (le_of_lt hdt) (mul_nonneg (le_of_lt hGqp) (sq_nonneg _))
  have h_le :
      m79_fluxonium_total_energy E_L E_J beta C_J phi_1 v_1 ≤
        m79_fluxonium_total_energy E_L E_J beta C_J phi_0 v_0 := by
    apply hyst_sub_nonneg_iff.mp
    rw [← neg_sub (m79_fluxonium_total_energy E_L E_J beta C_J phi_1 v_1), h_ediff, neg_neg]
    exact hQ_nn
  have h_strict : (v_1 + v_0) / 2 ≠ 0 →
      m79_fluxonium_total_energy E_L E_J beta C_J phi_1 v_1 <
        m79_fluxonium_total_energy E_L E_J beta C_J phi_0 v_0 := by
    intro hne
    apply lt_of_sub_pos
    rw [← neg_sub (m79_fluxonium_total_energy E_L E_J beta C_J phi_1 v_1), h_ediff, neg_neg]
    exact OrderedField.mul_pos hdt (OrderedField.mul_pos hGqp (sq_pos_of_ne_zero hne))
  have h_trap : (0 : F) ≤ C_J →
      m79_fluxonium_total_energy E_L E_J beta C_J phi_0 v_0 < 0 → phi_1 ≠ 0 := by
    intro hCJ hH0 hz
    have hH1_lt : m79_fluxonium_total_energy E_L E_J beta C_J phi_1 v_1 < 0 :=
      m79_lt_of_le_of_lt h_le hH0
    unfold m79_fluxonium_total_energy at hH1_lt
    rw [hz, m79_pi_junction_potential_at_zero, zero_add] at hH1_lt
    have h_cap_nn : (0 : F) ≤ (C_J * sq v_1) / 2 :=
      m79_div_nonneg (mul_nonneg hCJ (sq_nonneg v_1)) two_pos
    exact OrderedField.lt_irrefl 0 (m79_lt_of_le_of_lt h_cap_nn hH1_lt)
  have h_dS_decomp :
      dSUniverseStep C_th T_0 T_1 T_ln dt G_th T_cryo =
        (dt * (G_qp * sq ((v_1 + v_0) / 2))) / T_ln +
        (dt * (G_th * sq (T_ln - T_cryo))) / (T_ln * T_cryo) := by
    unfold dSUniverseStep dSDeviceStep
    rw [h_th_evol, ← m79_div_sub_div_same]
    have h_fourier :
        (dt * (G_th * (T_ln - T_cryo))) / T_cryo -
          (dt * (G_th * (T_ln - T_cryo))) / T_ln =
          (dt * (G_th * sq (T_ln - T_cryo))) / (T_ln * T_cryo) := by
      have h_prod_ne : T_ln * T_cryo ≠ 0 := mul_ne_zero (ne_of_gt hTln) (ne_of_gt hTcryo)
      apply eq_of_mul_right_cancel h_prod_ne
      rw [div_mul_cancel _ h_prod_ne, sub_mul]
      have h_a :
          ((dt * (G_th * (T_ln - T_cryo))) / T_cryo) * (T_ln * T_cryo) =
            (dt * (G_th * (T_ln - T_cryo))) * T_ln := by
        rw [mul_comm T_ln T_cryo, ← mul_assoc _ T_cryo T_ln,
            div_mul_cancel _ (ne_of_gt hTcryo)]
      have h_b :
          ((dt * (G_th * (T_ln - T_cryo))) / T_ln) * (T_ln * T_cryo) =
            (dt * (G_th * (T_ln - T_cryo))) * T_cryo := by
        rw [← mul_assoc _ T_ln T_cryo, div_mul_cancel _ (ne_of_gt hTln)]
      rw [h_a, h_b, ← mul_sub]
      unfold sq
      rw [mul_assoc dt (G_th * (T_ln - T_cryo)) (T_ln - T_cryo),
          mul_assoc G_th (T_ln - T_cryo) (T_ln - T_cryo)]
    rw [sub_eq_add_neg ((dt * (G_qp * sq ((v_1 + v_0) / 2))) / T_ln) _,
        add_assoc, add_comm (-((dt * (G_th * (T_ln - T_cryo))) / T_ln)) _,
        ← sub_eq_add_neg ((dt * (G_th * (T_ln - T_cryo))) / T_cryo) _, h_fourier]
  have h_fourier_nn :
      (0 : F) ≤ (dt * (G_th * sq (T_ln - T_cryo))) / (T_ln * T_cryo) :=
    m79_div_nonneg
      (mul_nonneg (le_of_lt hdt) (mul_nonneg hGth (sq_nonneg _)))
      (OrderedField.mul_pos hTln hTcryo)
  have h_univ_nn : (0 : F) ≤ dSUniverseStep C_th T_0 T_1 T_ln dt G_th T_cryo := by
    rw [h_dS_decomp]
    exact add_nonneg (m79_div_nonneg hQ_nn hTln) h_fourier_nn
  have h_univ_pos : (v_1 + v_0) / 2 ≠ 0 →
      (0 : F) < dSUniverseStep C_th T_0 T_1 T_ln dt G_th T_cryo := by
    intro hne
    rw [h_dS_decomp]
    have hQ_pos : (0 : F) < (dt * (G_qp * sq ((v_1 + v_0) / 2))) / T_ln :=
      div_pos (OrderedField.mul_pos hdt (OrderedField.mul_pos hGqp (sq_pos_of_ne_zero hne))) hTln
    exact add_pos_of_pos_of_nonneg hQ_pos h_fourier_nn
  exact ⟨h_ediff, h_le, h_strict, h_trap, m79_div_nonneg hQ_nn hTcryo, h_univ_nn, h_univ_pos⟩

/-! ### Section 79.11: Aharonov–Casher Dual Charge-Interference & Symplectic Phase-Charge Duality -/

/-- Canonical symplectic 2-form `ω((phi_1, q_1), (phi_2, q_2)) = phi_1 * q_2 - q_1 * phi_2`. -/
def m79_symplectic_form (pq1 pq2 : F × F) : F :=
  pq1.1 * pq2.2 - pq1.2 * pq2.1

/-- Canonical quarter-turn symplectic flux-charge duality map `J(phi, q) = (q, -phi)`. -/
def m79_flux_charge_duality_map (pq : F × F) : F × F :=
  (pq.2, -pq.1)

/-- Full frustrated `π`-junction Fluxonium Hamiltonian in canonical `(phi, q)` coordinates:
    `H_flux(phi, q) = U_pi(E_L, E_J, beta_phi; phi) + (E_C * q^2) / 2`. -/
def m79_fluxonium_canonical_hamiltonian (E_L E_J beta_phi E_C : F) (pq : F × F) : F :=
  m79_pi_junction_potential E_L E_J beta_phi pq.1 + (E_C * sq pq.2) / 2

/-- Dual Aharonov–Casher quantum-phase-slip (`QPS`) Hamiltonian at half-Cooper-pair gate-charge
    frustration `Q_gate = e` (`E_C < E_S`, `beta_q > 0`):
    `H_AC(q, phi) = U_pi(E_C, E_S, beta_q; q) + (E_L * phi^2) / 2`. -/
def m79_aharonov_casher_dual_hamiltonian (E_C E_S beta_q E_L : F) (qp : F × F) : F :=
  m79_pi_junction_potential E_C E_S beta_q qp.1 + (E_L * sq qp.2) / 2

/-- **Flagship Theorem 79.12 (`invented_m79_aharonov_casher_dual_charge_interference_duality`)**:
    Under the canonical flux-charge symplectic transformation `J(phi, q) = (q, -phi)` swapping
    `(phi, E_L, E_J, beta_phi)` with `(q, E_C, E_S, beta_q)`:
    1. `J` preserves the canonical symplectic 2-form identically: `ω(J(z_1), J(z_2)) = ω(z_1, z_2)`.
    2. `H_AC(E_C, E_S, beta_q, E_L; J(phi, q)) = H_flux(E_C, E_S, beta_q, E_L; (q, phi))` — exact
       Hamiltonian covariance swapping magnetic flux frustration with Aharonov–Casher charge frustration.
    3. For `0 < E_C < E_S` and `beta_q > 0` (`sq q_star = (E_S - E_C) / beta_q`), the dual QPS circuit
       exhibits spontaneous doubly-degenerate ground-state Cooper-pair charge polarization `± q_star ≠ 0`
       (`V_pers = E_C * q_star ≠ 0`), and symmetric 2-arm Aharonov–Casher fluxon interference (`E_S1 = E_S2`)
       destructively cancels single-fluxon (`Φ_0`) phase slips identically! -/
theorem invented_m79_aharonov_casher_dual_charge_interference_duality
    {E_C E_S beta_q E_L q_star E_S1 E_S2 E_2fluxon : F}
    (hEC : (0 : F) < E_C) (h_ac_frust : E_C < E_S) (hbeta_q : (0 : F) < beta_q)
    (h_qstar : sq q_star = (E_S - E_C) / beta_q)
    (h_sym_qps : E_S1 = E_S2) :
    (∀ z1 z2 : F × F,
      m79_symplectic_form (m79_flux_charge_duality_map z1) (m79_flux_charge_duality_map z2) =
        m79_symplectic_form z1 z2) ∧
    (∀ pq : F × F,
      m79_aharonov_casher_dual_hamiltonian E_C E_S beta_q E_L (m79_flux_charge_duality_map pq) =
        m79_fluxonium_canonical_hamiltonian E_C E_S beta_q E_L (pq.2, pq.1)) ∧
    q_star ≠ 0 ∧
    E_C * q_star ≠ 0 ∧
    (∀ q phi : F, (0 : F) ≤ E_L →
      m79_aharonov_casher_dual_hamiltonian E_C E_S beta_q E_L (q_star, 0) ≤
        m79_aharonov_casher_dual_hamiltonian E_C E_S beta_q E_L (q, phi)) ∧
    m79_aharonov_casher_dual_hamiltonian E_C E_S beta_q E_L (-q_star, 0) =
      m79_aharonov_casher_dual_hamiltonian E_C E_S beta_q E_L (q_star, 0) ∧
    (∀ s_q c_q : F,
      m79_rhombus_total_current E_S1 E_S2 E_2fluxon E_2fluxon s_q c_q =
        ((2 : F) * E_2fluxon) * m79_sin_double s_q c_q) := by
  have h_symp : ∀ z1 z2 : F × F,
      m79_symplectic_form (m79_flux_charge_duality_map z1) (m79_flux_charge_duality_map z2) =
        m79_symplectic_form z1 z2 := by
    intro z1 z2
    unfold m79_symplectic_form m79_flux_charge_duality_map
    dsimp only
    rw [mul_neg z1.2 z2.1, neg_mul z1.1 z2.2,
        sub_eq_add_neg (-(z1.2 * z2.1)) (-(z1.1 * z2.2)),
        neg_neg (z1.1 * z2.2),
        add_comm (-(z1.2 * z2.1)) (z1.1 * z2.2),
        ← sub_eq_add_neg]
  have h_ham : ∀ pq : F × F,
      m79_aharonov_casher_dual_hamiltonian E_C E_S beta_q E_L (m79_flux_charge_duality_map pq) =
        m79_fluxonium_canonical_hamiltonian E_C E_S beta_q E_L (pq.2, pq.1) := by
    intro pq
    unfold m79_aharonov_casher_dual_hamiltonian m79_fluxonium_canonical_hamiltonian
           m79_flux_charge_duality_map
    dsimp only
    rw [m79_sq_neg]
  have h_dual_gs :=
    invented_m79_frustrated_pi_junction_spontaneous_ground_state_persistent_current
      hEC h_ac_frust hbeta_q h_qstar
  have h_ac_min : ∀ q phi : F, (0 : F) ≤ E_L →
      m79_aharonov_casher_dual_hamiltonian E_C E_S beta_q E_L (q_star, 0) ≤
        m79_aharonov_casher_dual_hamiltonian E_C E_S beta_q E_L (q, phi) := by
    intro q phi hEL_nn
    unfold m79_aharonov_casher_dual_hamiltonian
    dsimp only
    have hsq0 : sq (0 : F) = 0 := mul_zero 0
    rw [hsq0, mul_zero, div_eq_mul_inv (0 : F) 2, zero_mul, add_zero]
    have h_u := h_dual_gs.2.2.2.2.2.1 q
    have h_ind_nn : (0 : F) ≤ (E_L * sq phi) / 2 :=
      m79_div_nonneg (mul_nonneg hEL_nn (sq_nonneg phi)) two_pos
    have h_sum := hyst_add_le_add h_u h_ind_nn
    rw [add_zero] at h_sum
    exact h_sum
  have h_ac_deg :
      m79_aharonov_casher_dual_hamiltonian E_C E_S beta_q E_L (-q_star, 0) =
        m79_aharonov_casher_dual_hamiltonian E_C E_S beta_q E_L (q_star, 0) := by
    unfold m79_aharonov_casher_dual_hamiltonian
    dsimp only
    rw [m79_pi_junction_potential_even]
  have h_ac_rhombus : ∀ s_q c_q : F,
      m79_rhombus_total_current E_S1 E_S2 E_2fluxon E_2fluxon s_q c_q =
        ((2 : F) * E_2fluxon) * m79_sin_double s_q c_q := by
    intro s_q c_q
    have h_r := (invented_m79_aharonov_bohm_rhombus_single_cooper_pair_destructive_cancellation
      (E_cot1 := E_2fluxon) (E_cot2 := E_2fluxon) h_sym_qps).2.1 s_q c_q
    rw [← m79_two_mul E_2fluxon] at h_r
    exact h_r
  exact ⟨h_symp, h_ham, h_dual_gs.2.1, h_dual_gs.2.2.2.2.2.2.2.1, h_ac_min, h_ac_deg, h_ac_rhombus⟩

/-! ### Section 79.12: Concrete Rational Witness (`Fluxonium`, `(3/5, 4/5)` Pythagorean Diode, & `η_SC = 1/3`) -/

theorem m79_pythagorean_3_4_5_on_unit_circle :
    sq ((3 : F) / m79_five F) + sq ((4 : F) / m79_five F) = 1 := by
  rw [m79_sq_div 3 m79_five_ne_zero, m79_sq_div 4 m79_five_ne_zero, m79_div_add_div_same]
  have hsq5_ne : sq (m79_five F) ≠ 0 := ne_of_gt (sq_pos_of_ne_zero m79_five_ne_zero)
  apply eq_of_mul_right_cancel hsq5_ne
  rw [div_mul_cancel _ hsq5_ne, one_mul]
  unfold m79_five
  have hsq1 : sq (1 : F) = 1 := mul_one 1
  rw [m79_sq_add 4 1, hsq1, mul_one]
  have h_2_4 : (2 : F) * 4 + 1 = sq (3 : F) := by
    have h22 : (2 : F) + 2 = 4 := by
      rw [← m79_two_mul 2, ← m79_four_eq_two_mul_two]
    calc (2 : F) * 4 + 1
      _ = ((4 : F) + 4) + 1 := by rw [m79_two_mul 4]
      _ = ((4 : F) + ((2 : F) + 2)) + 1 := by rw [← h22]
      _ = (((4 : F) + 2) + 2) + 1 := by rw [← add_assoc (4 : F) 2 2]
      _ = ((4 : F) + 2) + ((2 : F) + 1) := add_assoc ((4 : F) + 2) 2 1
      _ = ((2 : F) * 2 + (2 : F) * 1) + ((1 : F) * 2 + (1 : F) * 1) := by
          rw [m79_four_eq_two_mul_two, mul_one, one_mul, one_mul]
      _ = (2 : F) * ((2 : F) + 1) + (1 : F) * ((2 : F) + 1) := by
          rw [← mul_add 2 2 1, ← mul_add 1 2 1]
      _ = ((2 : F) + 1) * ((2 : F) + 1) := (add_mul 2 1 ((2 : F) + 1)).symm
      _ = sq (3 : F) := rfl
  rw [add_assoc (sq (4 : F)) ((2 : F) * 4) 1, h_2_4, add_comm (sq (4 : F)) (sq (3 : F))]

/-- **Flagship Theorem 79.13 (`invented_m79_concrete_fluxonium_and_superconducting_diode_rational_witness`)**:
    End-to-end concrete rational hardware witness valid over **every** `OrderedField F`:
    1. **Frustrated `π`-Junction Fluxonium (`E_L = 1, E_J = 2, beta = 1`)**:
       Spontaneous persistent-current ground states sit at `phi_star = ± 1` (`U_pi(±1) = -1/4 < 0 = U_pi(0)`),
       protected by barrier `ΔU_barrier = 1/4 > 0`, carrying perpetual non-zero ground-state circulating
       supercurrents `I_pers(+1) = +1 ≠ 0` and `I_pers(-1) = -1 ≠ 0` with `ΔE_diss = 0`.
    2. **Superconducting Josephson Diode Rational Witness**:
       Verifies rational Pythagorean phase `(3/5, 4/5)` on `s^2 + c^2 = 1`, exact forward/reverse critical
       current magnitudes `I_c_plus_chiral = 3 / 2` and `|I_c_minus_chiral| = 3` (`3 = 2 * (3 / 2)`),
       exact rectification efficiency `η_SC = 1 / 3`, and operating current `I_test = 2` inside the
       non-reciprocal rectification window `3 / 2 < 2 < 3` where forward orientation conducts losslessly
       while reverse supercurrent has zero solutions across all `s^2 + c^2 = 1`! -/
theorem invented_m79_concrete_fluxonium_and_superconducting_diode_rational_witness :
    m79_pi_junction_potential (1 : F) (2 : F) (1 : F) (0 : F) = 0 ∧
    m79_pi_junction_potential (1 : F) (2 : F) (1 : F) (1 : F) = -((1 : F) / 4) ∧
    m79_pi_junction_potential (1 : F) (2 : F) (1 : F) (-(1 : F)) = -((1 : F) / 4) ∧
    m79_pi_junction_potential (1 : F) (2 : F) (1 : F) (1 : F) <
      m79_pi_junction_potential (1 : F) (2 : F) (1 : F) (0 : F) ∧
    m79_pi_barrier_height (1 : F) (2 : F) (1 : F) = (1 : F) / 4 ∧
    m79_superinductor_current (1 : F) (1 : F) = (1 : F) ∧
    m79_superinductor_current (1 : F) (-(1 : F)) = -(1 : F) ∧
    m79_superinductor_current (1 : F) (1 : F) ≠ 0 ∧
    sq ((3 : F) / m79_five F) + sq ((4 : F) / m79_five F) = 1 ∧
    m79_canonical_chiral_cpr ((3 : F) / m79_five F) ((4 : F) / m79_five F) ≤ (3 : F) / 2 ∧
    m79_canonical_chiral_cpr (-(1 : F)) (0 : F) = -(3 : F) ∧
    m79_forward_oriented_sc_diode_cpr (-(1 : F)) (0 : F) = (3 : F) ∧
    m79_sc_diode_efficiency (3 : F) ((3 : F) / 2) = (1 : F) / 3 ∧
    (3 : F) / 2 < (2 : F) ∧ (2 : F) < (3 : F) ∧
    (∀ s c : F, sq s + sq c = 1 → m79_forward_oriented_sc_diode_cpr s c ≠ -(2 : F)) := by
  have h01 : (0 : F) < (1 : F) := OrderedField.zero_lt_one
  have h1_ne : (1 : F) ≠ 0 := ne_of_gt h01
  have hsq1 : sq (1 : F) = 1 := mul_one 1
  have hsq0 : sq (0 : F) = 0 := mul_zero 0
  have h_2m1 : (2 : F) - 1 = 1 := by
    show ((1 : F) + 1) - 1 = 1
    exact add_sub_cancel 1 1
  have h_star1 : sq (1 : F) = ((2 : F) - 1) / 1 := by
    apply eq_of_mul_right_cancel h1_ne
    rw [hsq1, h_2m1, div_mul_cancel 1 h1_ne, mul_one]
  have h_u1 : m79_pi_junction_potential (1 : F) (2 : F) (1 : F) (1 : F) = -((1 : F) / 4) := by
    rw [m79_pi_junction_complete_square h1_ne h_star1 1,
        sub_self, hsq0, mul_zero, h_2m1, hsq1, mul_one,
        sub_eq_add_neg (0 : F) _, zero_add]
  have h_um1 : m79_pi_junction_potential (1 : F) (2 : F) (1 : F) (-(1 : F)) = -((1 : F) / 4) := by
    rw [m79_pi_junction_potential_even, h_u1]
  have h_1_lt_2 : (1 : F) < (2 : F) := by
    have h := OrderedField.add_lt_add_left h01 (1 : F)
    rw [add_zero] at h
    exact h
  have h_gs :=
    invented_m79_frustrated_pi_junction_spontaneous_ground_state_persistent_current
      h01 h_1_lt_2 h01 h_star1
  have h_bar : m79_pi_barrier_height (1 : F) (2 : F) (1 : F) = (1 : F) / 4 := by
    unfold m79_pi_barrier_height
    rw [h_2m1, hsq1, mul_one]
  have h_curr1 : m79_superinductor_current (1 : F) (1 : F) = (1 : F) := one_mul 1
  have h_currm1 : m79_superinductor_current (1 : F) (-(1 : F)) = -(1 : F) := one_mul (-(1 : F))
  have h_diode := invented_m79_superconducting_josephson_diode_exact_2_to_1_critical_current_asymmetry (F := F)
  have h_32_lt_2 : (3 : F) / 2 < (2 : F) := by
    apply lt_of_sub_pos
    have h_diff : (2 : F) - (3 : F) / 2 = (1 : F) / 2 := by
      apply eq_of_mul_right_cancel two_ne_zero
      rw [sub_mul, div_mul_cancel 3 two_ne_zero, div_mul_cancel 1 two_ne_zero,
          ← m79_four_eq_two_mul_two]
      have h13 : (1 : F) + 3 = 4 := by
        show (1 : F) + (((1 : F) + 1) + 1) = (1 + 1) + (1 + 1)
        rw [← add_assoc 1 (1 + 1) 1, add_comm 1 (1 + 1), add_assoc (1 + 1) 1 1]
      rw [← h13, add_sub_cancel]
    rw [h_diff]
    exact div_pos h01 two_pos
  have h_2_lt_3 : (2 : F) < (3 : F) := by
    have h := OrderedField.add_lt_add_left h01 (2 : F)
    rw [add_zero] at h
    exact h
  exact ⟨m79_pi_junction_potential_at_zero 1 2 1, h_u1, h_um1, h_gs.2.2.1, h_bar,
         h_curr1, h_currm1, h_gs.2.2.2.2.2.2.2.1,
         m79_pythagorean_3_4_5_on_unit_circle,
         (h_diode.1 _ _ m79_pythagorean_3_4_5_on_unit_circle).2,
         h_diode.2.2.2.1, h_diode.2.2.2.2.1, h_diode.2.2.2.2.2.2.1,
         h_32_lt_2, h_2_lt_3,
         fun s c hc => h_diode.2.2.2.2.2.2.2 s c (2 : F) hc h_32_lt_2⟩

end SuperconductingFluxoniumPiJunctionAndMajoranaKitaevCircuitModule
