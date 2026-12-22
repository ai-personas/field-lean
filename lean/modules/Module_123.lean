/-! ## Module 123: Breaking the Ripple-vs-Transient-Slew Inductance Trade-Off via Inverse-Coupled Multi-Phase Interleaved Power Inductors (AI GPU VRMs & EV Inverters) -/

section InverseCoupledMultiPhaseVrmInductorRippleSlewBreakthroughModule

/-- Constructive natural-number scalar embedding `Nat → F` over any `OrderedField F`. -/
def m123_natCast {F : Type u} [OrderedField F] : Nat → F
  | 0 => 0
  | n + 1 => m123_natCast n + 1

/-- Uncoupled steady-state peak-to-peak switching current ripple `ΔI_rip = Λ_on / L`. -/
def m123_uncoupled_ripple {F : Type u} [OrderedField F] (Lam_on L : F) : F :=
  Lam_on / L

/-- Uncoupled load-step transient current slew rate `S_tr = V_tr / L`. -/
def m123_uncoupled_slew {F : Type u} [OrderedField F] (V_tr L : F) : F :=
  V_tr / L

/-- Two-phase symmetric coupled-inductor determinant `det([[L, ∓m], [∓m, L]]) = L² - m²`. -/
def m123_ind_det {F : Type u} [OrderedField F] (L m : F) : F :=
  sq L - sq m

/-- Two-phase inverse-coupled quadratic form `iᵀ [[L, -m], [-m, L]] i = L i₁² - 2 m i₁ i₂ + L i₂²`. -/
def m123_two_phase_quadratic_form {F : Type u} [OrderedField F] (L m i1 i2 : F) : F :=
  L * sq i1 - 2 * m * i1 * i2 + L * sq i2

/-- Stored magnetic co-energy `W_mag = (1/2) (L i₁² - 2 m i₁ i₂ + L i₂²)` of an inverse-coupled pair. -/
def m123_two_phase_magnetic_energy {F : Type u} [OrderedField F] (L m i1 i2 : F) : F :=
  (L * sq i1) / 2 - m * (i1 * i2) + (L * sq i2) / 2

/-- Magnetic coupling coefficient magnitude `k = m / L` (`M = -m = -k L` for inverse coupling). -/
def m123_coupling_coeff {F : Type u} [OrderedField F] (L m : F) : F :=
  m / L

/-- Two-phase inverse-coupled common-mode per-phase transient inductance `L_trans = L - m`. -/
def m123_L_trans {F : Type u} [OrderedField F] (L m : F) : F :=
  L - m

/-- Two-phase direct positive-coupled common-mode per-phase transient inductance `L_trans_pos = L + m`. -/
def m123_L_trans_pos {F : Type u} [OrderedField F] (L m : F) : F :=
  L + m

/-- Equivalent steady-state per-phase ripple inductance of a two-phase interleaved inverse-coupled VRM:
    `L_ss(L, m, D) = (L² - m²) / (L - (D / (1 - D)) m)`. -/
def m123_L_ss {F : Type u} [OrderedField F] (L m D : F) : F :=
  (sq L - sq m) / (L - (D / (1 - D)) * m)

/-- Ripple-to-Transient Inductance Figure of Merit `FOM = L_ss / L_trans`. -/
def m123_fom {F : Type u} [OrderedField F] (L_ss L_trans : F) : F :=
  L_ss / L_trans

/-- Net per-leg DC magnetic flux linkage `(L - m) I_dc` under balanced inverse-coupled DC bias. -/
def m123_coupled_dc_flux {F : Type u} [OrderedField F] (L m I_dc : F) : F :=
  (L - m) * I_dc

/-- Uncoupled per-leg DC magnetic flux linkage `L I_dc`. -/
def m123_uncoupled_dc_flux {F : Type u} [OrderedField F] (L I_dc : F) : F :=
  L * I_dc

/-- Direct positive-coupled per-leg DC magnetic flux linkage `(L + m) I_dc`. -/
def m123_pos_coupled_dc_flux {F : Type u} [OrderedField F] (L m I_dc : F) : F :=
  (L + m) * I_dc

/-- Per-phase DC saturation current limit `I_sat = B_sat_flux / (L - m)` with inverse coupling. -/
def m123_I_sat_coupled {F : Type u} [OrderedField F] (B_sat_flux L m : F) : F :=
  B_sat_flux / (L - m)

/-- Per-phase DC saturation current limit `I_sat = B_sat_flux / L` for an uncoupled inductor. -/
def m123_I_sat_uncoupled {F : Type u} [OrderedField F] (B_sat_flux L : F) : F :=
  B_sat_flux / L

/-- Per-phase DC saturation current limit `I_sat = B_sat_flux / (L + m)` with direct positive coupling. -/
def m123_I_sat_pos_coupled {F : Type u} [OrderedField F] (B_sat_flux L m : F) : F :=
  B_sat_flux / (L + m)

/-- `N`-phase symmetric all-to-all inverse-coupled inductance matrix entry (`L` on diagonal, `-m` off-diagonal). -/
def m123_nphase_ind_entry {F : Type u} [OrderedField F] {N : Nat} (L m : F) (i j : Fin N) : F :=
  if i = j then L else -m

/-- `N`-phase terminal voltage vector action `v_i = ∑_j L_{ij} di_j`. -/
def m123_nphase_voltage {F : Type u} [OrderedField F] (N : Nat) (L m : F)
    (di : Fin N → F) (i : Fin N) : F :=
  finSum N (fun j => m123_nphase_ind_entry L m i j * di j)

/-- `N`-phase common-mode transient inductance eigenvalue `L_trans_N = L - (N - 1) m`. -/
def m123_nphase_L_trans {F : Type u} [OrderedField F] (N : Nat) (L m : F) : F :=
  L - (m123_natCast N - 1) * m

/-- `N`-phase zero-sum differential ripple inductance eigenvalue `L_diff_N = L + m`. -/
def m123_nphase_L_diff {F : Type u} [OrderedField F] (L m : F) : F :=
  L + m

/-- Self-inductance `L` of a symmetric 2-phase magnetic ladder core with outer-leg reluctance `R_leg`
    and differential shunt-rung reluctance `R_rung` (`N_t` turns per phase). -/
def m123_ladder_L {F : Type u} [OrderedField F] (N_t R_leg R_rung : F) : F :=
  (sq N_t * (R_leg + 2 * R_rung)) / (2 * (R_leg * R_rung))

/-- Mutual inductance magnitude `m` of a symmetric 2-phase magnetic ladder core. -/
def m123_ladder_m {F : Type u} [OrderedField F] (N_t R_leg R_rung : F) : F :=
  (sq N_t * R_leg) / (2 * (R_leg * R_rung))

/-- Peak VRM load-step / unloading voltage excursion `ΔV_peak = (ΔI_step² · L_eff) / (2 C_out)`. -/
def m123_peak_voltage_excursion {F : Type u} [OrderedField F] (dI_step L_eff C_out : F) : F :=
  (sq dI_step * L_eff) / (2 * C_out)

/-- Minimum required VRM output filter capacitance `C_out = (ΔI_step² · L_eff) / (2 ΔV_max)`. -/
def m123_required_C_out {F : Type u} [OrderedField F] (dI_step L_eff dV_max : F) : F :=
  (sq dI_step * L_eff) / (2 * dV_max)

/-- Exact field constant `5 = 4 + 1`. -/
def m123_five {F : Type u} [OrderedField F] : F := (4 : F) + 1

/-- Exact field constant `9 = 5 + 4`. -/
def m123_nine {F : Type u} [OrderedField F] : F := m123_five + 4

/-- Exact field constant `11 = 9 + 2`. -/
def m123_eleven {F : Type u} [OrderedField F] : F := m123_nine + 2

/-- Exact field constant `27 = 9 * 3`. -/
def m123_twenty_seven {F : Type u} [OrderedField F] : F := m123_nine * 3

/-! ### Part 1: Algebraic, Order, Modal, & Magnetic Reluctance Structural Lemmas -/

/-- **Lemma 123.1 (`m123_div_self`)**: Exact self-division identity `a / a = 1` for `a ≠ 0`. -/
private theorem m123_div_self {F : Type u} [OrderedField F] {a : F} (ha : a ≠ 0) :
    a / a = 1 := by
  rw [div_eq_mul_inv, mul_inv_cancel ha]

/-- **Lemma 123.2 (`m123_div_eq_of_mul_eq`)**: Direct quotient verification `a / b = c` from `b * c = a` (`b ≠ 0`). -/
theorem m123_div_eq_of_mul_eq {F : Type u} [OrderedField F] {a b c : F}
    (hb : b ≠ 0) (h : b * c = a) :
    a / b = c :=
  ((eq_div_iff_mul_eq hb).mpr h).symm

/-- **Lemma 123.3 (`m123_sub_lt_self`)**: Subtracting a strictly positive quantity strictly lowers `a`: `a - b < a`. -/
private theorem m123_sub_lt_self {F : Type u} [OrderedField F] (a : F) {b : F} (hb : (0 : F) < b) :
    a - b < a := by
  apply lt_of_sub_pos
  rw [sub_eq_add_neg a (a - b), neg_sub, add_comm a (b - a), sub_add_cancel]
  exact hb

/-- **Lemma 123.4 (`m123_div_mul_eq_mul_div`)**: Associativity of division with multiplication `(a / c) * b = (a * b) / c`. -/
private theorem m123_div_mul_eq_mul_div_priv {F : Type u} [OrderedField F] (a b c : F) :
    (a / c) * b = (a * b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, mul_comm (inv c) b, ← mul_assoc]

abbrev m123_div_mul_eq_mul_div {F : Type u} [OrderedField F] (a b c : F) :
    (a / c) * b = (a * b) / c :=
  m123_div_mul_eq_mul_div_priv a b c

/-- **Lemma 123.5 (`m123_div_div_cancel_right`)**: Common-denominator cancellation `(a / c) / (b / c) = a / b`
    for `b ≠ 0` and `c ≠ 0`. -/
private theorem m123_div_div_cancel_right {F : Type u} [OrderedField F] (a : F) {b c : F}
    (hb : b ≠ 0) (hc : c ≠ 0) :
    (a / c) / (b / c) = a / b := by
  have hbc_ne : b / c ≠ 0 := by
    intro h0
    have hmul : (b / c) * c = 0 * c := congrArg (fun x => x * c) h0
    rw [div_mul_cancel b hc, zero_mul] at hmul
    exact hb hmul
  apply m123_div_eq_of_mul_eq hbc_ne
  apply eq_of_mul_right_cancel hc
  calc ((b / c) * (a / b)) * c
    _ = (a / b) * ((b / c) * c) := by
        rw [mul_comm (b / c) (a / b), mul_assoc]
    _ = (a / b) * b := by rw [div_mul_cancel b hc]
    _ = a := div_mul_cancel a hb
    _ = (a / c) * c := (div_mul_cancel a hc).symm

/-- **Lemma 123.6 (`m123_lt_div_iff_mul_lt`)**: Positive-denominator lower bound equivalence `a < b / c ↔ a * c < b`. -/
private theorem m123_lt_div_iff_mul_lt {F : Type u} [OrderedField F] {a b c : F} (hc : (0 : F) < c) :
    a < b / c ↔ a * c < b := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  constructor
  · intro h
    have hm := mul_lt_mul_of_pos_right h hc
    rw [div_mul_cancel b hc_ne] at hm
    exact hm
  · intro h
    have hm := mul_lt_mul_of_pos_right h (inv_pos hc)
    rw [mul_assoc, mul_inv_cancel hc_ne, mul_one, ← div_eq_mul_inv] at hm
    exact hm

/-- **Lemma 123.7 (`m123_div_lt_iff_lt_mul`)**: Positive-denominator upper bound equivalence `a / c < b ↔ a < b * c`. -/
private theorem m123_div_lt_iff_lt_mul {F : Type u} [OrderedField F] {a b c : F} (hc : (0 : F) < c) :
    a / c < b ↔ a < b * c := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  constructor
  · intro h
    have hm := mul_lt_mul_of_pos_right h hc
    rw [div_mul_cancel a hc_ne] at hm
    exact hm
  · intro h
    have hm := mul_lt_mul_of_pos_right h (inv_pos hc)
    rw [← div_eq_mul_inv, mul_assoc, mul_inv_cancel hc_ne, mul_one] at hm
    exact hm

/-- **Lemma 123.8 (`m123_div_lt_div_of_pos_left`)**: Strict order-reversal of reciprocals/quotients:
    for `0 < c` and `0 < a < b`, `c / b < c / a`. -/
private theorem m123_div_lt_div_of_pos_left {F : Type u} [OrderedField F] {c a b : F}
    (hc : (0 : F) < c) (ha : (0 : F) < a) (hab : a < b) :
    c / b < c / a := by
  have hb : (0 : F) < b := OrderedField.lt_trans ha hab
  apply (m123_div_lt_iff_lt_mul hb).mpr
  rw [m123_div_mul_eq_mul_div]
  apply (m123_lt_div_iff_mul_lt ha).mpr
  exact mul_lt_mul_of_pos_left hab hc

/-- **Lemma 123.9 (`m123_diff_of_squares`)**: Algebraic difference-of-squares factorization `L² - m² = (L - m)(L + m)`. -/
private theorem m123_diff_of_squares {F : Type u} [OrderedField F] (a b : F) :
    sq a - sq b = (a - b) * (a + b) := by
  unfold sq
  apply Eq.symm
  calc (a - b) * (a + b)
    _ = (a - b) * a + (a - b) * b := mul_add (a - b) a b
    _ = (a * a - b * a) + (a * b - b * b) := by rw [sub_mul, sub_mul]
    _ = (a * a - a * b) + (a * b - b * b) := by rw [mul_comm b a]
    _ = a * a - b * b := sub_add_sub_cancel (a * a) (a * b) (b * b)

/-- **Lemma 123.10 (`m123_two_phase_quadratic_sum_of_squares`)**:
    Exact sum-of-squares completion of the inverse-coupled quadratic form:
    `L i₁² - 2 m i₁ i₂ + L i₂² = (L - m)(i₁² + i₂²) + m (i₁ - i₂)²`. -/
theorem m123_two_phase_quadratic_sum_of_squares {F : Type u} [OrderedField F]
    (L m i1 i2 : F) :
    m123_two_phase_quadratic_form L m i1 i2 =
      (L - m) * (sq i1 + sq i2) + m * sq (i1 - i2) := by
  unfold m123_two_phase_quadratic_form
  have h2 : ∀ x : F, (2 : F) * x = x + x := by
    intro x
    show (1 + 1) * x = x + x
    rw [add_mul, one_mul]
  apply add_right_cancel (c := 2 * m * i1 * i2)
  have h_lhs : (L * sq i1 - 2 * m * i1 * i2 + L * sq i2) + 2 * m * i1 * i2 =
      L * (sq i1 + sq i2) := by
    calc (L * sq i1 - 2 * m * i1 * i2 + L * sq i2) + 2 * m * i1 * i2
      _ = (L * sq i1 - 2 * m * i1 * i2) + (L * sq i2 + 2 * m * i1 * i2) :=
          add_assoc _ (L * sq i2) _
      _ = (L * sq i1 - 2 * m * i1 * i2) + (2 * m * i1 * i2 + L * sq i2) := by
          rw [add_comm (L * sq i2) (2 * m * i1 * i2)]
      _ = ((L * sq i1 - 2 * m * i1 * i2) + 2 * m * i1 * i2) + L * sq i2 :=
          (add_assoc _ (2 * m * i1 * i2) (L * sq i2)).symm
      _ = L * sq i1 + L * sq i2 := by rw [sub_add_cancel]
      _ = L * (sq i1 + sq i2) := (mul_add L (sq i1) (sq i2)).symm
  have h_sq_id : sq (i1 - i2) + 2 * (i1 * i2) = sq i1 + sq i2 := by
    let d : F := i1 - i2
    have hi1 : d + i2 = i1 := sub_add_cancel i1 i2
    have hexp1 : sq i1 = (sq d + 2 * (d * i2)) + sq i2 := by
      rw [← hi1]
      unfold sq
      calc (d + i2) * (d + i2)
        _ = (d + i2) * d + (d + i2) * i2 := mul_add (d + i2) d i2
        _ = (d * d + i2 * d) + (d * i2 + i2 * i2) := by rw [add_mul, add_mul]
        _ = (d * d + d * i2) + (d * i2 + i2 * i2) := by rw [mul_comm i2 d]
        _ = ((d * d + d * i2) + d * i2) + i2 * i2 :=
            (add_assoc (d * d + d * i2) (d * i2) (i2 * i2)).symm
        _ = (d * d + (d * i2 + d * i2)) + i2 * i2 := by rw [add_assoc (d * d) (d * i2) (d * i2)]
        _ = (d * d + 2 * (d * i2)) + i2 * i2 := by rw [← h2 (d * i2)]
    have hexp2 : 2 * (i1 * i2) = 2 * (d * i2) + (sq i2 + sq i2) := by
      rw [← hi1]
      unfold sq
      rw [add_mul d i2 i2, mul_add 2 (d * i2) (i2 * i2), h2 (i2 * i2)]
    calc sq d + 2 * (i1 * i2)
      _ = sq d + (2 * (d * i2) + (sq i2 + sq i2)) := by rw [hexp2]
      _ = (sq d + 2 * (d * i2)) + (sq i2 + sq i2) :=
          (add_assoc (sq d) (2 * (d * i2)) (sq i2 + sq i2)).symm
      _ = ((sq d + 2 * (d * i2)) + sq i2) + sq i2 :=
          (add_assoc (sq d + 2 * (d * i2)) (sq i2) (sq i2)).symm
      _ = sq i1 + sq i2 := by rw [← hexp1]
  have h_term : 2 * m * i1 * i2 = m * (2 * (i1 * i2)) := by
    calc ((2 * m) * i1) * i2
      _ = (m * 2) * (i1 * i2) := by rw [mul_comm 2 m, mul_assoc (m * 2) i1 i2]
      _ = m * (2 * (i1 * i2)) := mul_assoc m 2 (i1 * i2)
  have h_rhs : ((L - m) * (sq i1 + sq i2) + m * sq (i1 - i2)) + 2 * m * i1 * i2 =
      L * (sq i1 + sq i2) := by
    calc ((L - m) * (sq i1 + sq i2) + m * sq (i1 - i2)) + 2 * m * i1 * i2
      _ = (L - m) * (sq i1 + sq i2) + (m * sq (i1 - i2) + m * (2 * (i1 * i2))) := by
          rw [h_term, add_assoc]
      _ = (L - m) * (sq i1 + sq i2) + m * (sq (i1 - i2) + 2 * (i1 * i2)) := by
          rw [← mul_add]
      _ = (L - m) * (sq i1 + sq i2) + m * (sq i1 + sq i2) := by rw [h_sq_id]
      _ = ((L - m) + m) * (sq i1 + sq i2) := (add_mul (L - m) m (sq i1 + sq i2)).symm
      _ = L * (sq i1 + sq i2) := by rw [sub_add_cancel]
  exact h_lhs.trans h_rhs.symm

/-- **Lemma 123.11 (`m123_two_phase_cramer_solution`)**:
    Exact Cramer-rule matrix inversion of the two-phase inverse-coupled terminal equations
    `L di₁ - m di₂ = v₁` and `-m di₁ + L di₂ = v₂` whenever `L² - m² ≠ 0`. -/
theorem m123_two_phase_cramer_solution {F : Type u} [OrderedField F]
    {L m di1 di2 v1 v2 : F}
    (hdet : sq L - sq m ≠ 0)
    (hv1 : L * di1 - m * di2 = v1)
    (hv2 : -m * di1 + L * di2 = v2) :
    di1 = inv (sq L - sq m) * (L * v1 + m * v2) ∧
      di2 = inv (sq L - sq m) * (m * v1 + L * v2) := by
  have h_lin1 : (sq L - sq m) * di1 = L * v1 + m * v2 := by
    rw [← hv1, ← hv2]
    unfold sq
    calc (L * L - m * m) * di1
      _ = (L * L) * di1 - (m * m) * di1 := sub_mul (L * L) (m * m) di1
      _ = ((L * L) * di1 - (L * m) * di2) + ((L * m) * di2 - (m * m) * di1) :=
          (sub_add_sub_cancel ((L * L) * di1) ((L * m) * di2) ((m * m) * di1)).symm
      _ = L * (L * di1 - m * di2) + m * (-m * di1 + L * di2) := by
          rw [mul_sub L (L * di1) (m * di2), ← mul_assoc L L di1, ← mul_assoc L m di2,
              mul_add m (-m * di1) (L * di2), ← mul_assoc m (-m) di1, mul_neg m m,
              neg_mul (m * m) di1, ← mul_assoc m L di2, mul_comm m L,
              add_comm (-((m * m) * di1)) ((L * m) * di2), ← sub_eq_add_neg]
  have h_lin2 : (sq L - sq m) * di2 = m * v1 + L * v2 := by
    rw [← hv1, ← hv2]
    unfold sq
    calc (L * L - m * m) * di2
      _ = (L * L) * di2 - (m * m) * di2 := sub_mul (L * L) (m * m) di2
      _ = ((L * L) * di2 - (m * L) * di1) + ((m * L) * di1 - (m * m) * di2) :=
          (sub_add_sub_cancel ((L * L) * di2) ((m * L) * di1) ((m * m) * di2)).symm
      _ = L * (-m * di1 + L * di2) + m * (L * di1 - m * di2) := by
          rw [mul_add L (-m * di1) (L * di2), ← mul_assoc L (-m) di1, mul_neg L m,
              mul_comm L m, neg_mul (m * L) di1, ← mul_assoc L L di2,
              add_comm (-((m * L) * di1)) ((L * L) * di2), ← sub_eq_add_neg,
              mul_sub m (L * di1) (m * di2), ← mul_assoc m L di1, ← mul_assoc m m di2]
      _ = m * (L * di1 - m * di2) + L * (-m * di1 + L * di2) := add_comm _ _
  constructor
  · calc di1
      _ = 1 * di1 := (one_mul di1).symm
      _ = (inv (sq L - sq m) * (sq L - sq m)) * di1 := by rw [inv_mul_cancel hdet]
      _ = inv (sq L - sq m) * ((sq L - sq m) * di1) := mul_assoc _ _ di1
      _ = inv (sq L - sq m) * (L * v1 + m * v2) := by rw [h_lin1]
  · calc di2
      _ = 1 * di2 := (one_mul di2).symm
      _ = (inv (sq L - sq m) * (sq L - sq m)) * di2 := by rw [inv_mul_cancel hdet]
      _ = inv (sq L - sq m) * ((sq L - sq m) * di2) := mul_assoc _ _ di2
      _ = inv (sq L - sq m) * (m * v1 + L * v2) := by rw [h_lin2]

/-- **Lemma 123.12 (`m123_two_phase_sum_diff_modal_decoupling`)**:
    Exact common-mode / differential-mode diagonalization of two-phase inverse-coupled magnetics:
    `(L - m)(di₁ + di₂) = v₁ + v₂` and `(L + m)(di₁ - di₂) = v₁ - v₂`. -/
theorem m123_two_phase_sum_diff_modal_decoupling {F : Type u} [OrderedField F]
    {L m di1 di2 v1 v2 : F}
    (hv1 : L * di1 - m * di2 = v1)
    (hv2 : -m * di1 + L * di2 = v2) :
    (L - m) * (di1 + di2) = v1 + v2 ∧
      (L + m) * (di1 - di2) = v1 - v2 := by
  have hv2' : L * di2 - m * di1 = v2 := by
    rw [← hv2, neg_mul, add_comm (-(m * di1)) (L * di2), ← sub_eq_add_neg]
  constructor
  · rw [← hv1, ← hv2', sub_add_sub_comm (L * di1) (m * di2) (L * di2) (m * di1),
        ← mul_add L di1 di2, add_comm (m * di2) (m * di1), ← mul_add m di1 di2,
        ← sub_mul L m (di1 + di2)]
  · apply add_right_cancel (c := v2)
    rw [sub_add_cancel, ← hv1, ← hv2']
    calc (L + m) * (di1 - di2) + (L * di2 - m * di1)
      _ = (L * (di1 - di2) + m * (di1 - di2)) + (L * di2 - m * di1) := by
          rw [add_mul L m (di1 - di2)]
      _ = ((L * di1 - L * di2) + (L * di2 - m * di1)) + (m * di1 - m * di2) := by
          rw [mul_sub L di1 di2, mul_sub m di1 di2,
              add_assoc (L * di1 - L * di2) (m * di1 - m * di2) (L * di2 - m * di1),
              add_comm (m * di1 - m * di2) (L * di2 - m * di1),
              ← add_assoc (L * di1 - L * di2) (L * di2 - m * di1) (m * di1 - m * di2)]
      _ = (L * di1 - m * di1) + (m * di1 - m * di2) := by
          rw [sub_add_sub_cancel (L * di1) (L * di2) (m * di1)]
      _ = L * di1 - m * di2 := sub_add_sub_cancel (L * di1) (m * di1) (m * di2)

/-- **Lemma 123.13 (`m123_coupling_coeff_bounds_and_complement`)**:
    For `0 < m < L`, the coupling coefficient `k = m / L` satisfies `0 < k < 1`,
    `(1 - k) L = L - m`, and `(1 + k) L = L + m`. -/
theorem m123_coupling_coeff_bounds_and_complement {F : Type u} [OrderedField F]
    {L m : F} (hm : (0 : F) < m) (hmL : m < L) :
    (0 : F) < m123_coupling_coeff L m ∧
      m123_coupling_coeff L m < 1 ∧
      (1 - m123_coupling_coeff L m) * L = L - m ∧
      (1 + m123_coupling_coeff L m) * L = L + m := by
  have hL : (0 : F) < L := OrderedField.lt_trans hm hmL
  have hL_ne : L ≠ 0 := ne_of_gt hL
  unfold m123_coupling_coeff
  refine ⟨div_pos hm hL, ?_, ?_, ?_⟩
  · apply (m123_div_lt_iff_lt_mul hL).mpr
    rw [one_mul]
    exact hmL
  · rw [sub_mul, one_mul, div_mul_cancel m hL_ne]
  · rw [add_mul, one_mul, div_mul_cancel m hL_ne]

/-- **Lemma 123.14 (`m123_half_duty_ratio_eq_one`)**:
    At symmetric `50%` duty cycle `D = 1 / 2`, `1 - D = 1 / 2`, `D / (1 - D) = 1`, and `1 - 2 D = 0`. -/
theorem m123_half_duty_ratio_eq_one {F : Type u} [OrderedField F] :
    (1 : F) - ((1 : F) / 2) = (1 : F) / 2 ∧
      ((1 : F) / 2) / ((1 : F) - ((1 : F) / 2)) = 1 ∧
      (1 : F) - (2 : F) * ((1 : F) / 2) = 0 := by
  have h01 : (0 : F) < 1 := OrderedField.zero_lt_one
  have h_two_half : (2 : F) * ((1 : F) / 2) = 1 := mul_div_cancel_left 1 two_ne_zero
  have h_half_add : ((1 : F) / 2) + ((1 : F) / 2) = 1 := by
    calc ((1 : F) / 2) + ((1 : F) / 2)
      _ = 1 * ((1 : F) / 2) + 1 * ((1 : F) / 2) := by rw [one_mul]
      _ = (2 : F) * ((1 : F) / 2) := (add_mul 1 1 ((1 : F) / 2)).symm
      _ = 1 := h_two_half
  have h_sub : (1 : F) - ((1 : F) / 2) = (1 : F) / 2 := by
    apply add_right_cancel (c := (1 : F) / 2)
    rw [sub_add_cancel, h_half_add]
  have h_half_pos : (0 : F) < (1 : F) / 2 := div_pos h01 two_pos
  refine ⟨h_sub, ?_, ?_⟩
  · rw [h_sub]
    exact m123_div_self (ne_of_gt h_half_pos)
  · rw [h_two_half, sub_self]

/-- **Lemma 123.15 (`m123_sub_half_duty_denom_pos`)**:
    Across the entire non-overlapping interleaved regime `0 < D ≤ 1 / 2` with `0 < m < L`,
    `0 < 1 - D`, `0 < D / (1 - D) ≤ 1`, and `0 < L - (D / (1 - D)) m` hold unconditionally. -/
theorem m123_sub_half_duty_denom_pos {F : Type u} [OrderedField F]
    {L m D : F} (hm : (0 : F) < m) (hmL : m < L)
    (hD_pos : (0 : F) < D) (hD_half : D ≤ (1 : F) / 2) :
    (0 : F) < 1 - D ∧
      (0 : F) < D / (1 - D) ∧
      D / (1 - D) ≤ 1 ∧
      (0 : F) < L - (D / (1 - D)) * m := by
  have h01 : (0 : F) < 1 := OrderedField.zero_lt_one
  have h_half_lt_one : (1 : F) / 2 < 1 := by
    apply (m123_div_lt_iff_lt_mul two_pos).mpr
    rw [one_mul]
    show (1 : F) < 1 + 1
    have h := OrderedField.add_lt_add_left h01 (1 : F)
    rw [add_zero] at h
    exact h
  have hD_lt_one : D < 1 := by
    cases (le_iff_lt_or_eq D ((1 : F) / 2)).mp hD_half with
    | inl hlt => exact OrderedField.lt_trans hlt h_half_lt_one
    | inr heq =>
      rw [heq]
      exact h_half_lt_one
  have h1D_pos : (0 : F) < 1 - D := sub_pos_of_lt hD_lt_one
  have hD_le_1D : D ≤ 1 - D := by
    have h1 : D + D ≤ ((1 : F) / 2) + ((1 : F) / 2) := hyst_add_le_add hD_half hD_half
    have h_two_half : ((1 : F) / 2) + ((1 : F) / 2) = 1 := by
      calc ((1 : F) / 2) + ((1 : F) / 2)
        _ = 1 * ((1 : F) / 2) + 1 * ((1 : F) / 2) := by rw [one_mul]
        _ = (2 : F) * ((1 : F) / 2) := (add_mul 1 1 ((1 : F) / 2)).symm
        _ = 1 := mul_div_cancel_left 1 two_ne_zero
    rw [h_two_half] at h1
    have h2 : (D + D) + (-D) ≤ 1 + (-D) := hyst_add_le_add h1 (le_refl (-D))
    rw [add_assoc, add_neg_cancel, add_zero, ← sub_eq_add_neg] at h2
    exact h2
  have h_ratio_le : D / (1 - D) ≤ 1 := by
    cases (le_iff_lt_or_eq D (1 - D)).mp hD_le_1D with
    | inl hlt =>
      apply le_of_lt
      apply (m123_div_lt_iff_lt_mul h1D_pos).mpr
      rw [one_mul]
      exact hlt
    | inr heq =>
      have hdiv : D / (1 - D) = (1 - D) / (1 - D) := congrArg (fun x => x / (1 - D)) heq
      rw [hdiv, m123_div_self (ne_of_gt h1D_pos)]
      exact le_refl 1
  have h_prod_lt_L : (D / (1 - D)) * m < L := by
    cases (le_iff_lt_or_eq (D / (1 - D)) 1).mp h_ratio_le with
    | inl hlt =>
      have hm1 : (D / (1 - D)) * m < 1 * m := mul_lt_mul_of_pos_right hlt hm
      rw [one_mul] at hm1
      exact OrderedField.lt_trans hm1 hmL
    | inr heq =>
      rw [heq, one_mul]
      exact hmL
  exact ⟨h1D_pos, div_pos hD_pos h1D_pos, h_ratio_le, sub_pos_of_lt h_prod_lt_L⟩

/-- **Lemma 123.16 (`m123_L_ss_at_half_duty`)**:
    At `D = 1 / 2`, equivalent steady-state ripple inductance collapses to `L_ss(L, m, 1/2) = L + m > L`. -/
theorem m123_L_ss_at_half_duty {F : Type u} [OrderedField F]
    {L m : F} (hm : (0 : F) < m) (hmL : m < L) :
    m123_L_ss L m ((1 : F) / 2) = L + m ∧
      L < m123_L_ss L m ((1 : F) / 2) := by
  have hLm_pos : (0 : F) < L - m := sub_pos_of_lt hmL
  have h_eval : m123_L_ss L m ((1 : F) / 2) = L + m := by
    unfold m123_L_ss
    rw [m123_half_duty_ratio_eq_one.2.1, one_mul, m123_diff_of_squares,
        mul_comm (L - m) (L + m), mul_div_cancel_right (L + m) (ne_of_gt hLm_pos)]
  refine ⟨h_eval, ?_⟩
  rw [h_eval]
  have h := OrderedField.add_lt_add_left hm L
  rw [add_zero] at h
  exact h

/-- **Lemma 123.17 (`m123_two_phase_discrete_magnetic_energy_balance`)**:
    Exact midpoint discrete-gradient energy conservation for a two-phase inverse-coupled inductor
    over any time step `(i₁₀, i₂₀) → (i₁₁, i₂₁)` (zero numerical energy drift, zero calculus postulated). -/
theorem m123_two_phase_discrete_magnetic_energy_balance {F : Type u} [OrderedField F]
    {L m i1_0 i1_1 i2_0 i2_1 v1 v2 : F}
    (hv1 : v1 = L * (i1_1 - i1_0) - m * (i2_1 - i2_0))
    (hv2 : v2 = -m * (i1_1 - i1_0) + L * (i2_1 - i2_0)) :
    m123_two_phase_magnetic_energy L m i1_1 i2_1 -
      m123_two_phase_magnetic_energy L m i1_0 i2_0 =
      v1 * ((i1_1 + i1_0) / 2) + v2 * ((i2_1 + i2_0) / 2) := by
  unfold m123_two_phase_magnetic_energy
  let m1 : F := (i1_1 + i1_0) / 2
  let m2 : F := (i2_1 + i2_0) / 2
  let d1 : F := i1_1 - i1_0
  let d2 : F := i2_1 - i2_0
  have hq1 : (L * sq i1_1) / 2 - (L * sq i1_0) / 2 = L * d1 * m1 :=
    midpoint_quadratic_diff L i1_1 i1_0
  have hq2 : (L * sq i2_1) / 2 - (L * sq i2_0) / 2 = L * d2 * m2 :=
    midpoint_quadratic_diff L i2_1 i2_0
  have hbi : m * (i1_1 * i2_1) - m * (i1_0 * i2_0) =
      (m * d2) * m1 + (m * d1) * m2 := by
    rw [← mul_sub m (i1_1 * i2_1) (i1_0 * i2_0),
        bilinear_midpoint_diff i1_0 i1_1 i2_0 i2_1]
    show m * (m1 * d2 + d1 * m2) = (m * d2) * m1 + (m * d1) * m2
    rw [mul_add, mul_comm m1 d2, ← mul_assoc m d2 m1, ← mul_assoc m d1 m2]
  have h_sub_sub_comm : ∀ a b c d : F, (a - b) - (c - d) = (a - c) - (b - d) := by
    intro a b c d
    rw [sub_eq_add_neg a b, sub_eq_add_neg c d, sub_eq_add_neg (a + (-b)),
        neg_add c (-d), neg_neg, add_add_add_comm,
        ← sub_eq_add_neg a c, add_comm (-b) d, ← sub_eq_add_neg d b,
        ← neg_sub b d, ← sub_eq_add_neg (a - c) (b - d)]
  have h_add_sub_comm : ∀ a b c d : F, (a + b) - (c + d) = (a - c) + (b - d) := by
    intro a b c d
    exact (sub_add_sub_comm a c b d).symm
  calc ((L * sq i1_1) / 2 - m * (i1_1 * i2_1) + (L * sq i2_1) / 2) -
         ((L * sq i1_0) / 2 - m * (i1_0 * i2_0) + (L * sq i2_0) / 2)
    _ = (((L * sq i1_1) / 2 - (L * sq i1_0) / 2) -
           (m * (i1_1 * i2_1) - m * (i1_0 * i2_0))) +
          ((L * sq i2_1) / 2 - (L * sq i2_0) / 2) := by
        rw [h_add_sub_comm, h_sub_sub_comm]
    _ = ((L * d1 * m1) - ((m * d2) * m1 + (m * d1) * m2)) + (L * d2 * m2) := by
        rw [hq1, hq2, hbi]
    _ = ((L * d1 - m * d2) * m1) + ((-m * d1 + L * d2) * m2) := by
        rw [sub_eq_add_neg (L * d1 * m1), neg_add ((m * d2) * m1) ((m * d1) * m2),
            ← add_assoc (L * d1 * m1) (-((m * d2) * m1)) (-((m * d1) * m2)),
            ← sub_eq_add_neg (L * d1 * m1) ((m * d2) * m1),
            ← sub_mul (L * d1) (m * d2) m1,
            add_assoc ((L * d1 - m * d2) * m1),
            ← neg_mul (m * d1) m2, ← neg_mul m d1,
            ← add_mul (-m * d1) (L * d2) m2]
    _ = v1 * m1 + v2 * m2 := by rw [← hv1, ← hv2]

/-- **Lemma 123.18 (`m123_finSum_const`)**:
    Summing a constant `c` over `Fin N` evaluates to `m123_natCast N * c`. -/
theorem m123_finSum_const {F : Type u} [OrderedField F] :
    ∀ (N : Nat) (c : F), finSum N (fun _ => c) = m123_natCast N * c
  | 0, c => (zero_mul c).symm
  | n + 1, c => by
    show finSum n (fun _ => c) + c = (m123_natCast n + 1) * c
    rw [m123_finSum_const n c, add_mul, one_mul]

/-- **Lemma 123.19 (`m123_nphase_voltage_closed_form`)**:
    Closed-form action of the `N`-phase symmetric all-to-all inverse-coupled inductance matrix:
    `v_i = (L + m) di_i - m (∑_j di_j)` for every phase `i : Fin N` and arbitrary current slew vector `di`. -/
theorem m123_nphase_voltage_closed_form {F : Type u} [OrderedField F]
    (N : Nat) (L m : F) (di : Fin N → F) (i : Fin N) :
    m123_nphase_voltage N L m di i = (L + m) * di i - m * finSum N di := by
  unfold m123_nphase_voltage m123_nphase_ind_entry
  have h_pt : ∀ j : Fin N,
      (if i = j then L else -m) * di j =
        (if i = j then (L + m) * di j else 0) - m * di j := by
    intro j
    cases (inferInstance : Decidable (i = j)) with
    | isTrue hij =>
      rw [if_pos hij, if_pos hij, ← sub_mul, add_sub_cancel]
    | isFalse hij =>
      rw [if_neg hij, if_neg hij, neg_mul, sub_eq_add_neg, zero_add]
  calc finSum N (fun j => (if i = j then L else -m) * di j)
    _ = finSum N (fun j => (if i = j then (L + m) * di j else 0) - m * di j) :=
        finSum_congr h_pt
    _ = finSum N (fun j => if i = j then (L + m) * di j else 0) -
          finSum N (fun j => m * di j) := finSum_sub N _ _
    _ = (L + m) * di i - m * finSum N di := by
        rw [finSum_ite_eq N i (fun j => (L + m) * di j), ← mul_finSum N m di]

/-- **Lemma 123.20 (`m123_ladder_core_passive_rung_synthesis`)**:
    Exact passive synthesis of any target coupling coefficient `0 < k_target < 1` on a ladder magnetic core
    with outer-leg reluctance `R_leg > 0` by gapping the center leakage rung to
    `R_rung = (R_leg (1 - k_target)) / (2 k_target) > 0`. -/
theorem m123_ladder_core_passive_rung_synthesis {F : Type u} [OrderedField F]
    {R_leg k_target : F} (hR_leg : (0 : F) < R_leg)
    (hk_pos : (0 : F) < k_target) (hk_lt1 : k_target < 1) :
    let R_rung := (R_leg * (1 - k_target)) / (2 * k_target)
    (0 : F) < R_rung ∧ R_leg / (R_leg + 2 * R_rung) = k_target := by
  have h1k_pos : (0 : F) < 1 - k_target := sub_pos_of_lt hk_lt1
  have h2k_pos : (0 : F) < 2 * k_target := OrderedField.mul_pos two_pos hk_pos
  have hk_ne : k_target ≠ 0 := ne_of_gt hk_pos
  have hR_pos : (0 : F) < (R_leg * (1 - k_target)) / (2 * k_target) :=
    div_pos (OrderedField.mul_pos hR_leg h1k_pos) h2k_pos
  refine ⟨hR_pos, ?_⟩
  have h_two_rung :
      2 * ((R_leg * (1 - k_target)) / (2 * k_target)) =
        (R_leg * (1 - k_target)) / k_target := by
    apply (eq_div_iff_mul_eq hk_ne).mpr
    calc k_target * (2 * ((R_leg * (1 - k_target)) / (2 * k_target)))
      _ = (2 * k_target) * ((R_leg * (1 - k_target)) / (2 * k_target)) := by
          rw [← mul_assoc, mul_comm k_target 2]
      _ = R_leg * (1 - k_target) :=
          mul_div_cancel_left (R_leg * (1 - k_target)) (ne_of_gt h2k_pos)
  have h_denom : R_leg + (R_leg * (1 - k_target)) / k_target = R_leg / k_target := by
    apply eq_of_mul_right_cancel hk_ne
    rw [add_mul, div_mul_cancel _ hk_ne, div_mul_cancel _ hk_ne,
        mul_sub R_leg 1 k_target, mul_one, add_comm (R_leg * k_target), sub_add_cancel]
  rw [h_two_rung, h_denom]
  have hRk_ne : R_leg / k_target ≠ 0 := ne_of_gt (div_pos hR_leg hk_pos)
  apply m123_div_eq_of_mul_eq hRk_ne
  rw [mul_comm (R_leg / k_target) k_target]
  exact mul_div_cancel_left R_leg hk_ne

/-- **Lemma 123.21 (`m123_rational_witness_arithmetic`)**:
    Exact rational-field identities for the `(L = 5, m = 4, D = 1/2, D = 1/4)` AI GPU VRM witness
    over any `OrderedField F`. -/
theorem m123_rational_witness_arithmetic (F : Type u) [OrderedField F] :
    (0 : F) < m123_five ∧
      (4 : F) < m123_five ∧
      m123_five - (4 : F) = 1 ∧
      ((1 : F) / 4) / ((1 : F) - ((1 : F) / 4)) = (1 : F) / 3 ∧
      (m123_five - ((1 : F) / 3) * (4 : F)) * 3 = m123_eleven ∧
      (m123_eleven : F) < m123_twenty_seven := by
  have h01 : (0 : F) < 1 := OrderedField.zero_lt_one
  have h5_pos : (0 : F) < m123_five := add_pos four_pos h01
  have h4_lt_5 : (4 : F) < m123_five := by
    unfold m123_five
    have h := OrderedField.add_lt_add_left h01 (4 : F)
    rw [add_zero] at h
    exact h
  have h5_sub_4 : m123_five - (4 : F) = 1 := by
    unfold m123_five
    rw [add_comm (4 : F) 1, add_sub_cancel]
  have h3_add_1 : (3 : F) + 1 = 4 := by
    show ((OrderedField.one + OrderedField.one) + OrderedField.one) + OrderedField.one =
         (OrderedField.one + OrderedField.one) + (OrderedField.one + OrderedField.one)
    exact add_assoc (OrderedField.one + OrderedField.one) OrderedField.one OrderedField.one
  have h1_sub_q : (1 : F) - ((1 : F) / 4) = (3 : F) / 4 := by
    apply eq_of_mul_right_cancel four_ne_zero
    rw [sub_mul, one_mul, div_mul_cancel 1 four_ne_zero, div_mul_cancel 3 four_ne_zero,
        ← h3_add_1, add_sub_cancel]
  have h3_ne : (3 : F) ≠ 0 := ne_of_gt three_pos
  have h_quarter_ratio : ((1 : F) / 4) / ((1 : F) - ((1 : F) / 4)) = (1 : F) / 3 := by
    rw [h1_sub_q]
    exact m123_div_div_cancel_right 1 h3_ne four_ne_zero
  have h_five_mul_3 : (m123_five - ((1 : F) / 3) * (4 : F)) * 3 = m123_eleven := by
    rw [sub_mul, m123_div_mul_eq_mul_div 1 4 3, one_mul, div_mul_cancel 4 h3_ne]
    let five : F := m123_five
    have h3_eq : (3 : F) = (1 + 1) + 1 := rfl
    calc five * (3 : F) - (4 : F)
      _ = ((five + five) + five) - (4 : F) := by
          rw [h3_eq, mul_add five (1 + 1) 1, mul_add five 1 1, mul_one]
      _ = ((five + five) + ((4 : F) + 1)) - (4 : F) := rfl
      _ = (((five + five) + (1 : F)) + (4 : F)) - (4 : F) := by
          rw [add_comm (4 : F) 1, ← add_assoc (five + five) (1 : F) (4 : F)]
      _ = (five + five) + (1 : F) := add_sub_cancel ((five + five) + (1 : F)) (4 : F)
      _ = (five + ((4 : F) + 1)) + (1 : F) := rfl
      _ = (five + (4 : F)) + ((1 : F) + 1) := by
          rw [← add_assoc five (4 : F) 1, add_assoc (five + (4 : F)) (1 : F) 1]
      _ = (m123_eleven : F) := rfl
  have h9_pos : (0 : F) < m123_nine := add_pos h5_pos four_pos
  have h11_lt_27 : (m123_eleven : F) < m123_twenty_seven := by
    have h2_pos : (0 : F) < 2 := two_pos
    have h2_lt_9 : (2 : F) < m123_nine := by
      have h2_lt_4 : (2 : F) < 4 := by
        show (2 : F) < 2 + 2
        have h := OrderedField.add_lt_add_left h2_pos (2 : F)
        rw [add_zero] at h
        exact h
      have h4_lt_9 : (4 : F) < m123_nine := by
        unfold m123_nine
        rw [add_comm m123_five 4]
        have h := OrderedField.add_lt_add_left h5_pos (4 : F)
        rw [add_zero] at h
        exact h
      exact OrderedField.lt_trans h2_lt_4 h4_lt_9
    have h11_lt_18 : (m123_eleven : F) < m123_nine + m123_nine :=
      OrderedField.add_lt_add_left h2_lt_9 m123_nine
    have h18_lt_27 : (m123_nine : F) + m123_nine < m123_twenty_seven := by
      unfold m123_twenty_seven
      have h3_eq : (3 : F) = (1 + 1) + 1 := rfl
      rw [h3_eq, mul_add m123_nine (1 + 1) 1, mul_add m123_nine 1 1, mul_one]
      have h := OrderedField.add_lt_add_left h9_pos (m123_nine + m123_nine)
      rw [add_zero] at h
      exact h
    exact OrderedField.lt_trans h11_lt_18 h18_lt_27
  exact ⟨h5_pos, h4_lt_5, h5_sub_4, h_quarter_ratio, h_five_mul_3, h11_lt_27⟩

/-! ### Part 2: Twelve Flagship `invented_m123_*` Breakthrough Theorems -/

/-- **Flagship Theorem 123.1 (`invented_m123_uncoupled_inductor_ripple_vs_transient_slew_product_invariance_nogo`)**:
    **Uncoupled Ripple-vs-Transient-Slew Lock-In No-Go Theorem**:
    For any uncoupled power inductor `L > 0` under fixed switching volt-seconds `Λ_on > 0` and
    load-step transient voltage `V_tr > 0`, steady-state ripple `ΔI_rip = Λ_on / L` and transient
    slew rate `S_tr = V_tr / L` are trapped in the `L`-invariant constant ratio `S_tr / ΔI_rip = V_tr / Λ_on`;
    reducing steady-state ripple via any `L₂ > L₁` inevitably slows transient slew by the exact same factor. -/
theorem invented_m123_uncoupled_inductor_ripple_vs_transient_slew_product_invariance_nogo
    {F : Type u} [OrderedField F]
    {L L1 L2 Lam_on V_tr : F}
    (hL : (0 : F) < L) (hL1 : (0 : F) < L1) (hL12 : L1 < L2)
    (hLam : (0 : F) < Lam_on) (hVtr : (0 : F) < V_tr) :
    (m123_uncoupled_slew V_tr L) / (m123_uncoupled_ripple Lam_on L) = V_tr / Lam_on ∧
      (m123_uncoupled_slew V_tr L1) / (m123_uncoupled_ripple Lam_on L1) =
        (m123_uncoupled_slew V_tr L2) / (m123_uncoupled_ripple Lam_on L2) ∧
      m123_uncoupled_ripple Lam_on L2 < m123_uncoupled_ripple Lam_on L1 ∧
      m123_uncoupled_slew V_tr L2 < m123_uncoupled_slew V_tr L1 := by
  have hL2 : (0 : F) < L2 := OrderedField.lt_trans hL1 hL12
  unfold m123_uncoupled_slew m123_uncoupled_ripple
  have h_ratio_L : (V_tr / L) / (Lam_on / L) = V_tr / Lam_on :=
    m123_div_div_cancel_right V_tr (ne_of_gt hLam) (ne_of_gt hL)
  have h_ratio_L1 : (V_tr / L1) / (Lam_on / L1) = V_tr / Lam_on :=
    m123_div_div_cancel_right V_tr (ne_of_gt hLam) (ne_of_gt hL1)
  have h_ratio_L2 : (V_tr / L2) / (Lam_on / L2) = V_tr / Lam_on :=
    m123_div_div_cancel_right V_tr (ne_of_gt hLam) (ne_of_gt hL2)
  exact ⟨h_ratio_L, h_ratio_L1.trans h_ratio_L2.symm,
    m123_div_lt_div_of_pos_left hLam hL1 hL12,
    m123_div_lt_div_of_pos_left hVtr hL1 hL12⟩

/-- **Flagship Theorem 123.2 (`invented_m123_inverse_coupled_two_phase_inductance_matrix_strict_positive_definiteness`)**:
    **Strict Positive-Definiteness & Passive Magnetic Core Realizability**:
    For a symmetric two-phase inverse-coupled inductor `[[L, -m], [-m, L]]` with `0 < m < L`,
    `det = L² - m² = (L - m)(L + m) > 0` and `0 < L i₁² - 2 m i₁ i₂ + L i₂²` strictly for every
    non-zero current state `(i₁, i₂) ≠ (0, 0)`. -/
theorem invented_m123_inverse_coupled_two_phase_inductance_matrix_strict_positive_definiteness
    {F : Type u} [OrderedField F]
    {L m i1 i2 : F}
    (hm : (0 : F) < m) (hmL : m < L)
    (h_nz : (i1, i2) ≠ ((0 : F), (0 : F))) :
    m123_ind_det L m = (L - m) * (L + m) ∧
      (0 : F) < m123_ind_det L m ∧
      (0 : F) < L * sq i1 - 2 * m * i1 * i2 + L * sq i2 := by
  have hLm_pos : (0 : F) < L - m := sub_pos_of_lt hmL
  have hL_pos : (0 : F) < L := OrderedField.lt_trans hm hmL
  have hLpM_pos : (0 : F) < L + m := add_pos hL_pos hm
  have h_det_fac : m123_ind_det L m = (L - m) * (L + m) := m123_diff_of_squares L m
  have h_det_pos : (0 : F) < m123_ind_det L m := by
    rw [h_det_fac]
    exact OrderedField.mul_pos hLm_pos hLpM_pos
  have h_sum_sq_pos : (0 : F) < sq i1 + sq i2 := by
    cases OrderedField.lt_trichotomy i1 0 with
    | inl hi1_lt =>
      have hi1_ne : i1 ≠ 0 := fun h => OrderedField.lt_irrefl 0 (h ▸ hi1_lt)
      exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hi1_ne) (sq_nonneg i2)
    | inr hrest1 =>
      cases hrest1 with
      | inr hi1_gt =>
        exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (ne_of_gt hi1_gt)) (sq_nonneg i2)
      | inl hi1_eq =>
        cases OrderedField.lt_trichotomy i2 0 with
        | inl hi2_lt =>
          have hi2_ne : i2 ≠ 0 := fun h => OrderedField.lt_irrefl 0 (h ▸ hi2_lt)
          exact add_pos_of_nonneg_of_pos (sq_nonneg i1) (sq_pos_of_ne_zero hi2_ne)
        | inr hrest2 =>
          cases hrest2 with
          | inr hi2_gt =>
            exact add_pos_of_nonneg_of_pos (sq_nonneg i1) (sq_pos_of_ne_zero (ne_of_gt hi2_gt))
          | inl hi2_eq =>
            exfalso
            apply h_nz
            rw [hi1_eq, hi2_eq]
  have h_q_pos : (0 : F) < m123_two_phase_quadratic_form L m i1 i2 := by
    rw [m123_two_phase_quadratic_sum_of_squares L m i1 i2]
    exact add_pos_of_pos_of_nonneg
      (OrderedField.mul_pos hLm_pos h_sum_sq_pos)
      (mul_nonneg (le_of_lt hm) (sq_nonneg (i1 - i2)))
  exact ⟨h_det_fac, h_det_pos, h_q_pos⟩

/-- **Flagship Theorem 123.3 (`invented_m123_common_mode_load_step_transient_inductance_reduction`)**:
    **Common-Mode Load-Step Transient Inductance Reduction & Slew Acceleration**:
    Under a simultaneous load-step transient (`di₁ = di₂ = di_cm`, `v₁ = v₂ = V_tr > 0`) with `0 < m < L`,
    both phases exhibit effective transient inductance `L_trans = L - m < L`, accelerating transient
    slew rate `di_cm = V_tr / (L - m) > V_tr / L` by exact factor `L / (L - m) = 1 / (1 - k)`. -/
theorem invented_m123_common_mode_load_step_transient_inductance_reduction
    {F : Type u} [OrderedField F]
    {L m di_cm V_tr : F}
    (hm : (0 : F) < m) (hmL : m < L) (hVtr : (0 : F) < V_tr)
    (hv1 : L * di_cm - m * di_cm = V_tr) :
    m123_L_trans L m * di_cm = V_tr ∧
      (0 : F) < m123_L_trans L m ∧
      m123_L_trans L m < L ∧
      di_cm = V_tr / m123_L_trans L m ∧
      V_tr / L < di_cm ∧
      di_cm / (V_tr / L) = L / (L - m) ∧
      L / (L - m) = (1 : F) / (1 - m123_coupling_coeff L m) := by
  unfold m123_L_trans
  have hLm_pos : (0 : F) < L - m := sub_pos_of_lt hmL
  have hL_pos : (0 : F) < L := OrderedField.lt_trans hm hmL
  have hLm_lt_L : L - m < L := m123_sub_lt_self L hm
  have h_cm_eq : (L - m) * di_cm = V_tr := by
    rw [sub_mul]
    exact hv1
  have h_dicm : di_cm = V_tr / (L - m) :=
    (eq_div_iff_mul_eq (ne_of_gt hLm_pos)).mpr h_cm_eq
  have h_slew_gt : V_tr / L < di_cm := by
    rw [h_dicm]
    exact m123_div_lt_div_of_pos_left hVtr hLm_pos hLm_lt_L
  have h_ratio : di_cm / (V_tr / L) = L / (L - m) := by
    rw [h_dicm]
    have hVL_ne : V_tr / L ≠ 0 := ne_of_gt (div_pos hVtr hL_pos)
    apply m123_div_eq_of_mul_eq hVL_ne
    calc (V_tr / L) * (L / (L - m))
      _ = ((V_tr / L) * L) / (L - m) := by
          rw [div_eq_mul_inv L (L - m), ← mul_assoc, ← div_eq_mul_inv]
      _ = V_tr / (L - m) := by rw [div_mul_cancel V_tr (ne_of_gt hL_pos)]
  have h_k_form : L / (L - m) = (1 : F) / (1 - m123_coupling_coeff L m) := by
    have hk := m123_coupling_coeff_bounds_and_complement hm hmL
    have h1k_pos : (0 : F) < 1 - m123_coupling_coeff L m := sub_pos_of_lt hk.2.1
    apply m123_div_eq_of_mul_eq (ne_of_gt hLm_pos)
    rw [← hk.2.2.1]
    calc ((1 - m123_coupling_coeff L m) * L) * ((1 : F) / (1 - m123_coupling_coeff L m))
      _ = L * ((1 - m123_coupling_coeff L m) * ((1 : F) / (1 - m123_coupling_coeff L m))) := by
          rw [mul_comm (1 - m123_coupling_coeff L m) L, mul_assoc]
      _ = L := by rw [mul_div_cancel_left 1 (ne_of_gt h1k_pos), mul_one]
  exact ⟨h_cm_eq, hLm_pos, hLm_lt_L, h_dicm, h_slew_gt, h_ratio, h_k_form⟩

/-- **Flagship Theorem 123.4 (`invented_m123_steady_state_interleaved_equivalent_ripple_inductance_formula`)**:
    **Steady-State Interleaved Equivalent Ripple Inductance Formula**:
    From `L di₁ - m di₂ = v₁` and `-m di₁ + L di₂ = v₂` during Phase-1 ON
    (`v₁ = (1 - D) V_in`, `v₂ = -D V_in`, `0 < D < 1`, `0 < m < L`, `0 < V_in`),
    `di₁ = (L² - m²)⁻¹ (L v₁ + m v₂) = v₁ / L_ss` with
    `L_ss = (L² - m²) / (L - (D / (1 - D)) m)` whenever `L - (D / (1 - D)) m > 0`;
    across `0 < D ≤ 1 / 2`, `L - (D / (1 - D)) m > 0` and `L_trans < L_ss` hold unconditionally,
    and `L < L_ss` holds strictly iff `m < (D / (1 - D)) L` (including unconditionally at `D = 1 / 2`
    and for all `1 / 2 ≤ D < 1` with positive denominator). -/
theorem invented_m123_steady_state_interleaved_equivalent_ripple_inductance_formula
    {F : Type u} [OrderedField F]
    {L m D V_in di1 di2 v1 v2 : F}
    (hm : (0 : F) < m) (hmL : m < L)
    (hD0 : (0 : F) < D) (hD1 : D < 1) (hVin : (0 : F) < V_in)
    (hv1_val : v1 = (1 - D) * V_in) (hv2_val : v2 = -(D * V_in))
    (hv1_eq : L * di1 - m * di2 = v1) (hv2_eq : -m * di1 + L * di2 = v2) :
    di1 = inv (sq L - sq m) * (L * v1 + m * v2) ∧
      ((0 : F) < v1) ∧
      ((0 : F) < L - (D / (1 - D)) * m → di1 = v1 / m123_L_ss L m D) ∧
      (D ≤ (1 : F) / 2 →
        (0 : F) < L - (D / (1 - D)) * m ∧ m123_L_trans L m < m123_L_ss L m D) ∧
      ((0 : F) < L - (D / (1 - D)) * m →
        (L < m123_L_ss L m D ↔ m < (D / (1 - D)) * L)) := by
  have hLm_pos : (0 : F) < L - m := sub_pos_of_lt hmL
  have hL_pos : (0 : F) < L := OrderedField.lt_trans hm hmL
  have hLpM_pos : (0 : F) < L + m := add_pos hL_pos hm
  have hdet_pos : (0 : F) < sq L - sq m := by
    rw [m123_diff_of_squares]
    exact OrderedField.mul_pos hLm_pos hLpM_pos
  have hdet_ne : sq L - sq m ≠ 0 := ne_of_gt hdet_pos
  have hcramer := (m123_two_phase_cramer_solution hdet_ne hv1_eq hv2_eq).1
  have h1D_pos : (0 : F) < 1 - D := sub_pos_of_lt hD1
  have h1D_ne : 1 - D ≠ 0 := ne_of_gt h1D_pos
  have hv1_pos : (0 : F) < v1 := by
    rw [hv1_val]
    exact OrderedField.mul_pos h1D_pos hVin
  have hv2_rel : v2 = -((D / (1 - D)) * v1) := by
    rw [hv2_val, hv1_val, ← mul_assoc, div_mul_cancel D h1D_ne]
  have h_num : L * v1 + m * v2 = (L - (D / (1 - D)) * m) * v1 := by
    rw [hv2_rel, mul_neg, ← mul_assoc m (D / (1 - D)) v1, mul_comm m (D / (1 - D)),
        ← sub_eq_add_neg, ← sub_mul]
  refine ⟨hcramer, hv1_pos, ?_, ?_, ?_⟩
  · intro h_denom
    have h_denom_ne : L - (D / (1 - D)) * m ≠ 0 := ne_of_gt h_denom
    have hLss_pos : (0 : F) < m123_L_ss L m D := div_pos hdet_pos h_denom
    apply (eq_div_iff_mul_eq (ne_of_gt hLss_pos)).mpr
    rw [hcramer, h_num]
    unfold m123_L_ss
    calc ((sq L - sq m) / (L - (D / (1 - D)) * m)) *
           (inv (sq L - sq m) * ((L - (D / (1 - D)) * m) * v1))
      _ = (((sq L - sq m) * inv (L - (D / (1 - D)) * m)) * inv (sq L - sq m)) *
            ((L - (D / (1 - D)) * m) * v1) := by
          rw [div_eq_mul_inv, ← mul_assoc]
      _ = (((sq L - sq m) * inv (sq L - sq m)) * inv (L - (D / (1 - D)) * m)) *
            ((L - (D / (1 - D)) * m) * v1) := by
          rw [mul_assoc (sq L - sq m) _ (inv (sq L - sq m)),
              mul_comm (inv (L - (D / (1 - D)) * m)) (inv (sq L - sq m)),
              ← mul_assoc (sq L - sq m) (inv (sq L - sq m)) _]
      _ = (inv (L - (D / (1 - D)) * m) * (L - (D / (1 - D)) * m)) * v1 := by
          rw [mul_inv_cancel hdet_ne, one_mul,
              ← mul_assoc (inv (L - (D / (1 - D)) * m)) _ v1]
      _ = v1 := by rw [inv_mul_cancel h_denom_ne, one_mul]
  · intro hD_half
    have h_sub := m123_sub_half_duty_denom_pos hm hmL hD0 hD_half
    refine ⟨h_sub.2.2.2, ?_⟩
    unfold m123_L_trans m123_L_ss
    apply (m123_lt_div_iff_mul_lt h_sub.2.2.2).mpr
    rw [m123_diff_of_squares]
    apply mul_lt_mul_of_pos_left _ hLm_pos
    have h_dm_pos : (0 : F) < (D / (1 - D)) * m :=
      OrderedField.mul_pos (div_pos hD0 h1D_pos) hm
    have h_lt_L : L - (D / (1 - D)) * m < L := m123_sub_lt_self L h_dm_pos
    have h_L_lt_LpM : L < L + m := by
      have h := OrderedField.add_lt_add_left hm L
      rw [add_zero] at h
      exact h
    exact OrderedField.lt_trans h_lt_L h_L_lt_LpM
  · intro h_denom
    unfold m123_L_ss
    have h_step1 : L < (sq L - sq m) / (L - (D / (1 - D)) * m) ↔
        L * (L - (D / (1 - D)) * m) < sq L - sq m :=
      m123_lt_div_iff_mul_lt h_denom
    have h_expand : L * (L - (D / (1 - D)) * m) = sq L - ((D / (1 - D)) * L) * m := by
      unfold sq
      rw [mul_sub, ← mul_assoc L (D / (1 - D)) m, mul_comm L (D / (1 - D))]
    constructor
    · intro hL_lt
      have hm1 : sq L - ((D / (1 - D)) * L) * m < sq L - sq m := by
        rw [← h_expand]
        exact h_step1.mp hL_lt
      have hdiff : (0 : F) < (sq L - sq m) - (sq L - ((D / (1 - D)) * L) * m) :=
        sub_pos_of_lt hm1
      have hsimp : (sq L - sq m) - (sq L - ((D / (1 - D)) * L) * m) =
          (((D / (1 - D)) * L) - m) * m := by
        unfold sq
        rw [sub_eq_add_neg (L * L - m * m), neg_sub, add_comm (L * L - m * m),
            sub_add_sub_cancel, ← sub_mul]
      rw [hsimp] at hdiff
      have h_pos_factor : (0 : F) < (((D / (1 - D)) * L - m) * m) * inv m :=
        OrderedField.mul_pos hdiff (inv_pos hm)
      rw [mul_assoc, mul_inv_cancel (ne_of_gt hm), mul_one] at h_pos_factor
      exact lt_of_sub_pos h_pos_factor
    · intro hm_lt
      apply h_step1.mpr
      rw [h_expand]
      apply lt_of_sub_pos
      have hsimp : (sq L - sq m) - (sq L - ((D / (1 - D)) * L) * m) =
          (((D / (1 - D)) * L) - m) * m := by
        unfold sq
        rw [sub_eq_add_neg (L * L - m * m), neg_sub, add_comm (L * L - m * m),
            sub_add_sub_cancel, ← sub_mul]
      rw [hsimp]
      exact OrderedField.mul_pos (sub_pos_of_lt hm_lt) hm

/-- **Flagship Theorem 123.5 (`invented_m123_inverse_coupling_figure_of_merit_breaks_uncoupled_unity_ceiling`)**:
    **Ripple-to-Transient Figure of Merit (`FOM = L_ss / L_trans`) Breaks the Uncoupled Unity Ceiling**:
    Every uncoupled inductor `L_u > 0` is locked at `FOM = 1`, whereas inverse coupling (`0 < m < L`,
    `0 < D < 1`, `L - (D / (1 - D)) m > 0`) achieves
    `FOM = (L + m) / (L - (D / (1 - D)) m) > (L + m) / L > 1`, reaching
    `FOM = (L + m) / (L - m) = (1 + k) / (1 - k) > 1` at `D = 1 / 2`. -/
theorem invented_m123_inverse_coupling_figure_of_merit_breaks_uncoupled_unity_ceiling
    {F : Type u} [OrderedField F]
    {L_u L m D : F}
    (hLu : (0 : F) < L_u) (hm : (0 : F) < m) (hmL : m < L)
    (hD0 : (0 : F) < D) (hD1 : D < 1)
    (h_denom : (0 : F) < L - (D / (1 - D)) * m) :
    m123_fom L_u L_u = 1 ∧
      m123_fom (m123_L_ss L m D) (m123_L_trans L m) =
        (L + m) / (L - (D / (1 - D)) * m) ∧
      (1 : F) < (L + m) / L ∧
      (L + m) / L < m123_fom (m123_L_ss L m D) (m123_L_trans L m) ∧
      m123_fom (m123_L_ss L m ((1 : F) / 2)) (m123_L_trans L m) = (L + m) / (L - m) ∧
      (L + m) / (L - m) =
        (1 + m123_coupling_coeff L m) / (1 - m123_coupling_coeff L m) ∧
      (1 : F) < (L + m) / (L - m) := by
  have hLm_pos : (0 : F) < L - m := sub_pos_of_lt hmL
  have hL_pos : (0 : F) < L := OrderedField.lt_trans hm hmL
  have hLpM_pos : (0 : F) < L + m := add_pos hL_pos hm
  have h_uncoupled : m123_fom L_u L_u = 1 := m123_div_self (ne_of_gt hLu)
  have h_fom_closed : m123_fom (m123_L_ss L m D) (m123_L_trans L m) =
      (L + m) / (L - (D / (1 - D)) * m) := by
    unfold m123_fom m123_L_ss m123_L_trans
    apply m123_div_eq_of_mul_eq (ne_of_gt hLm_pos)
    rw [m123_diff_of_squares, mul_comm (L - m) ((L + m) / _),
        m123_div_mul_eq_mul_div, mul_comm (L + m) (L - m)]
  have h_one_lt_LpM_L : (1 : F) < (L + m) / L := by
    apply (m123_lt_div_iff_mul_lt hL_pos).mpr
    rw [one_mul]
    have h := OrderedField.add_lt_add_left hm L
    rw [add_zero] at h
    exact h
  have h_denom_lt_L : L - (D / (1 - D)) * m < L :=
    m123_sub_lt_self L (OrderedField.mul_pos (div_pos hD0 (sub_pos_of_lt hD1)) hm)
  have h_gt_LpM_L : (L + m) / L < m123_fom (m123_L_ss L m D) (m123_L_trans L m) := by
    rw [h_fom_closed]
    exact m123_div_lt_div_of_pos_left hLpM_pos h_denom h_denom_lt_L
  have h_half_fom : m123_fom (m123_L_ss L m ((1 : F) / 2)) (m123_L_trans L m) =
      (L + m) / (L - m) := by
    unfold m123_fom m123_L_trans
    rw [(m123_L_ss_at_half_duty hm hmL).1]
  have h_k_ratio : (L + m) / (L - m) =
      (1 + m123_coupling_coeff L m) / (1 - m123_coupling_coeff L m) := by
    have hk := m123_coupling_coeff_bounds_and_complement hm hmL
    have h1k_ne : 1 - m123_coupling_coeff L m ≠ 0 := ne_of_gt (sub_pos_of_lt hk.2.1)
    apply m123_div_eq_of_mul_eq (ne_of_gt hLm_pos)
    rw [← hk.2.2.1, ← hk.2.2.2]
    calc ((1 - m123_coupling_coeff L m) * L) *
           ((1 + m123_coupling_coeff L m) / (1 - m123_coupling_coeff L m))
      _ = L * ((1 - m123_coupling_coeff L m) *
            ((1 + m123_coupling_coeff L m) / (1 - m123_coupling_coeff L m))) := by
          rw [mul_comm (1 - m123_coupling_coeff L m) L, mul_assoc]
      _ = L * (1 + m123_coupling_coeff L m) := by
          rw [mul_div_cancel_left _ h1k_ne]
      _ = (1 + m123_coupling_coeff L m) * L := mul_comm L _
  have h_one_lt_half : (1 : F) < (L + m) / (L - m) := by
    apply (m123_lt_div_iff_mul_lt hLm_pos).mpr
    rw [one_mul]
    have hLm_lt_L : L - m < L := m123_sub_lt_self L hm
    have hL_lt_LpM : L < L + m := by
      have h := OrderedField.add_lt_add_left hm L
      rw [add_zero] at h
      exact h
    exact OrderedField.lt_trans hLm_lt_L hL_lt_LpM
  exact ⟨h_uncoupled, h_fom_closed, h_one_lt_LpM_L, h_gt_LpM_L,
    h_half_fom, h_k_ratio, h_one_lt_half⟩

/-- **Flagship Theorem 123.6 (`invented_m123_total_output_current_ripple_cancellation_at_half_duty`)**:
    **Exact Total Output Current Ripple Cancellation at `D = 1 / 2`**:
    Summed two-phase output current slew satisfies `di₁ + di₂ = (v₁ + v₂) / (L - m) = ((1 - 2 D) V_in) / (L - m)`,
    vanishing identically (`di₁ + di₂ = 0`) at `D = 1 / 2` regardless of how small `L_trans = L - m` is made! -/
theorem invented_m123_total_output_current_ripple_cancellation_at_half_duty
    {F : Type u} [OrderedField F]
    {L m D V_in di1 di2 v1 v2 : F}
    (hmL : m < L)
    (hv1_val : v1 = (1 - D) * V_in) (hv2_val : v2 = -(D * V_in))
    (hv1_eq : L * di1 - m * di2 = v1) (hv2_eq : -m * di1 + L * di2 = v2) :
    di1 + di2 = (v1 + v2) / (L - m) ∧
      v1 + v2 = (1 - 2 * D) * V_in ∧
      (D = (1 : F) / 2 → v1 + v2 = 0 ∧ di1 + di2 = 0) := by
  have hLm_ne : L - m ≠ 0 := ne_of_gt (sub_pos_of_lt hmL)
  have h_sum_mode := (m123_two_phase_sum_diff_modal_decoupling hv1_eq hv2_eq).1
  have h_sum_slew : di1 + di2 = (v1 + v2) / (L - m) :=
    (eq_div_iff_mul_eq hLm_ne).mpr h_sum_mode
  have h_vsum : v1 + v2 = (1 - 2 * D) * V_in := by
    rw [hv1_val, hv2_val, ← sub_eq_add_neg, ← sub_mul]
    have h12 : (1 - D) - D = 1 - 2 * D := by
      show (1 - D) - D = 1 - (1 + 1) * D
      rw [add_mul, one_mul, sub_eq_add_neg (1 - D) D, sub_eq_add_neg 1 D,
          add_assoc, ← neg_add, ← sub_eq_add_neg]
    rw [h12]
  refine ⟨h_sum_slew, h_vsum, ?_⟩
  intro hD_half
  have hv0 : v1 + v2 = 0 := by
    rw [h_vsum, hD_half, m123_half_duty_ratio_eq_one.2.2, zero_mul]
  have hdi0 : di1 + di2 = 0 := by
    rw [h_sum_slew, hv0, div_eq_mul_inv, zero_mul]
  exact ⟨hv0, hdi0⟩

/-- **Flagship Theorem 123.7 (`invented_m123_dc_bias_core_flux_cancellation_saturation_headroom_gain`)**:
    **DC Bias Core Flux Cancellation & Saturation Current Headroom Gain**:
    Under balanced DC phase currents `I₁ = I₂ = I_dc > 0` and core saturation flux limit `B_sat_flux > 0`,
    inverse coupling cancels mutual DC flux (`Φ_core = (L - m) I_dc < L I_dc`), strictly increasing
    per-phase DC saturation current capability `I_sat_coupled = B_sat_flux / (L - m) > B_sat_flux / L`
    by exact factor `L / (L - m) = 1 / (1 - k)`. -/
theorem invented_m123_dc_bias_core_flux_cancellation_saturation_headroom_gain
    {F : Type u} [OrderedField F]
    {L m I_dc B_sat_flux : F}
    (hm : (0 : F) < m) (hmL : m < L)
    (hIdc : (0 : F) < I_dc) (hBsat : (0 : F) < B_sat_flux) :
    L * I_dc - m * I_dc = m123_coupled_dc_flux L m I_dc ∧
      m123_coupled_dc_flux L m I_dc < m123_uncoupled_dc_flux L I_dc ∧
      m123_I_sat_uncoupled B_sat_flux L < m123_I_sat_coupled B_sat_flux L m ∧
      (m123_I_sat_coupled B_sat_flux L m) / (m123_I_sat_uncoupled B_sat_flux L) = L / (L - m) ∧
      L / (L - m) = (1 : F) / (1 - m123_coupling_coeff L m) := by
  unfold m123_coupled_dc_flux m123_uncoupled_dc_flux m123_I_sat_coupled m123_I_sat_uncoupled
  have hLm_pos : (0 : F) < L - m := sub_pos_of_lt hmL
  have hLm_lt_L : L - m < L := m123_sub_lt_self L hm
  have h_flux_lt : (L - m) * I_dc < L * I_dc :=
    mul_lt_mul_of_pos_right hLm_lt_L hIdc
  have h_isat_gt : B_sat_flux / L < B_sat_flux / (L - m) :=
    m123_div_lt_div_of_pos_left hBsat hLm_pos hLm_lt_L
  have h_tr := invented_m123_common_mode_load_step_transient_inductance_reduction
    (di_cm := B_sat_flux / (L - m)) hm hmL hBsat
    (by rw [← sub_mul, mul_div_cancel_left B_sat_flux (ne_of_gt hLm_pos)])
  exact ⟨(sub_mul L m I_dc).symm, h_flux_lt, h_isat_gt, h_tr.2.2.2.2.2.1, h_tr.2.2.2.2.2.2⟩

/-- **Flagship Theorem 123.8 (`invented_m123_direct_positive_coupling_degrades_transient_or_saturates_core_contrast`)**:
    **Polarity Contrast Theorem — Why Direct Positive Coupling (`+m > 0`) Fails**:
    Direct positive coupling (`M = +m > 0`) inflates common-mode transient inductance
    `L_trans_pos = L + m > L > L - m` (slowing load-step transient slew `V_tr / (L + m) < V_tr / L < V_tr / (L - m)`)
    AND adds DC core flux `(L + m) I_dc > L I_dc > (L - m) I_dc` (degrading DC saturation current
    `B_sat_flux / (L + m) < B_sat_flux / L < B_sat_flux / (L - m)`), establishing inverse coupling (`-m`)
    as the uniquely optimal industrial magnetic polarity. -/
theorem invented_m123_direct_positive_coupling_degrades_transient_or_saturates_core_contrast
    {F : Type u} [OrderedField F]
    {L m V_tr I_dc B_sat_flux : F}
    (hm : (0 : F) < m) (hmL : m < L)
    (hVtr : (0 : F) < V_tr) (hIdc : (0 : F) < I_dc) (hBsat : (0 : F) < B_sat_flux) :
    m123_L_trans L m < L ∧
      L < m123_L_trans_pos L m ∧
      V_tr / m123_L_trans_pos L m < V_tr / L ∧
      V_tr / L < V_tr / m123_L_trans L m ∧
      m123_uncoupled_dc_flux L I_dc < m123_pos_coupled_dc_flux L m I_dc ∧
      m123_I_sat_pos_coupled B_sat_flux L m < m123_I_sat_uncoupled B_sat_flux L ∧
      m123_I_sat_uncoupled B_sat_flux L < m123_I_sat_coupled B_sat_flux L m := by
  unfold m123_L_trans m123_L_trans_pos m123_uncoupled_dc_flux m123_pos_coupled_dc_flux
    m123_I_sat_pos_coupled m123_I_sat_uncoupled m123_I_sat_coupled
  have hLm_pos : (0 : F) < L - m := sub_pos_of_lt hmL
  have hL_pos : (0 : F) < L := OrderedField.lt_trans hm hmL
  have hLm_lt_L : L - m < L := m123_sub_lt_self L hm
  have hL_lt_LpM : L < L + m := by
    have h := OrderedField.add_lt_add_left hm L
    rw [add_zero] at h
    exact h
  exact ⟨hLm_lt_L, hL_lt_LpM,
    m123_div_lt_div_of_pos_left hVtr hL_pos hL_lt_LpM,
    m123_div_lt_div_of_pos_left hVtr hLm_pos hLm_lt_L,
    mul_lt_mul_of_pos_right hL_lt_LpM hIdc,
    m123_div_lt_div_of_pos_left hBsat hL_pos hL_lt_LpM,
    m123_div_lt_div_of_pos_left hBsat hLm_pos hLm_lt_L⟩

/-- **Flagship Theorem 123.9 (`invented_m123_general_n_phase_cyclic_inverse_coupled_inductor_decoupling`)**:
    **General `N`-Phase All-to-All Inverse-Coupled Modal Eigenvalue Theorem**:
    For an `N`-phase (`N ≥ 2`) symmetric all-to-all inverse-coupled array (`L_{ii} = L`, `L_{ij} = -m`
    for `i ≠ j`) with `0 < m` and `(N - 1) m < L`:
    1. Common-mode load-step slew (`di_j = di_cm`) sees exact transient eigenvalue `L_trans_N = L - (N - 1) m < L`;
    2. Every zero-sum differential ripple mode (`∑_j di_j = 0`) sees exact ripple eigenvalue `L_diff_N = L + m > L`;
    3. The `N`-phase differential-to-transient inductance ratio satisfies
       `L_diff_N / L_trans_N = (L + m) / (L - (N - 1) m) > 1`. -/
theorem invented_m123_general_n_phase_cyclic_inverse_coupled_inductor_decoupling
    {F : Type u} [OrderedField F]
    (N : Nat) {L m di_cm : F} {di_diff : Fin N → F}
    (hN_gt1 : (1 : F) < m123_natCast N)
    (hm : (0 : F) < m)
    (h_stab : (m123_natCast N - 1) * m < L)
    (h_zero_sum : finSum N di_diff = 0) :
    (∀ i : Fin N,
      m123_nphase_voltage N L m (fun _ => di_cm) i = m123_nphase_L_trans N L m * di_cm) ∧
    (∀ i : Fin N,
      m123_nphase_voltage N L m di_diff i = m123_nphase_L_diff L m * di_diff i) ∧
    (0 : F) < m123_nphase_L_trans N L m ∧
    m123_nphase_L_trans N L m < L ∧
    L < m123_nphase_L_diff L m ∧
    (1 : F) < m123_nphase_L_diff L m / m123_nphase_L_trans N L m := by
  unfold m123_nphase_L_trans m123_nphase_L_diff
  have hN1_pos : (0 : F) < m123_natCast N - 1 := sub_pos_of_lt hN_gt1
  have hN1m_pos : (0 : F) < (m123_natCast N - 1) * m := OrderedField.mul_pos hN1_pos hm
  have hLtr_pos : (0 : F) < L - (m123_natCast N - 1) * m := sub_pos_of_lt h_stab
  have hLtr_lt_L : L - (m123_natCast N - 1) * m < L := m123_sub_lt_self L hN1m_pos
  have hL_lt_Ldiff : L < L + m := by
    have h := OrderedField.add_lt_add_left hm L
    rw [add_zero] at h
    exact h
  have h_cm : ∀ i : Fin N,
      m123_nphase_voltage N L m (fun _ => di_cm) i =
        (L - (m123_natCast N - 1) * m) * di_cm := by
    intro i
    rw [m123_nphase_voltage_closed_form, m123_finSum_const,
        ← mul_assoc m (m123_natCast N) di_cm, mul_comm m (m123_natCast N),
        ← sub_mul (L + m) (m123_natCast N * m) di_cm]
    have h_coeff : (L + m) - m123_natCast N * m = L - (m123_natCast N - 1) * m := by
      apply add_right_cancel (c := m123_natCast N * m)
      rw [sub_add_cancel]
      have hNm : m123_natCast N * m = (m123_natCast N - 1) * m + m := by
        calc m123_natCast N * m
          _ = ((m123_natCast N - 1) + 1) * m := by rw [sub_add_cancel]
          _ = (m123_natCast N - 1) * m + m := by rw [add_mul, one_mul]
      rw [hNm, ← add_assoc, sub_add_cancel]
    rw [h_coeff]
  have h_diff : ∀ i : Fin N,
      m123_nphase_voltage N L m di_diff i = (L + m) * di_diff i := by
    intro i
    rw [m123_nphase_voltage_closed_form, h_zero_sum, mul_zero, sub_zero]
  have h_ratio_gt1 : (1 : F) < (L + m) / (L - (m123_natCast N - 1) * m) := by
    apply (m123_lt_div_iff_mul_lt hLtr_pos).mpr
    rw [one_mul]
    exact OrderedField.lt_trans hLtr_lt_L hL_lt_Ldiff
  exact ⟨h_cm, h_diff, hLtr_pos, hLtr_lt_L, hL_lt_Ldiff, h_ratio_gt1⟩

/-- **Flagship Theorem 123.10 (`invented_m123_ladder_magnetic_core_leakage_rung_reluctance_tuning`)**:
    **Ladder Magnetic Core Reluctance Realization & Center-Rung Air-Gap Tuning**:
    Expressing `(L, m)` from physical outer-leg reluctance `R_leg > 0` and leakage-rung reluctance
    `R_rung > 0` (`N_t ≠ 0` turns) yields modal inductances `L - m = N_t² / R_leg` and
    `L + m = (N_t² (R_leg + R_rung)) / (R_leg R_rung)`, coupling coefficient
    `0 < k = m / L = R_leg / (R_leg + 2 R_rung) < 1`, and passive realizability of every target
    `0 < k_target < 1` via center-rung gap tuning! -/
theorem invented_m123_ladder_magnetic_core_leakage_rung_reluctance_tuning
    {F : Type u} [OrderedField F]
    {N_t R_leg R_rung k_target : F}
    (hNt : N_t ≠ 0) (hR_leg : (0 : F) < R_leg) (hR_rung : (0 : F) < R_rung)
    (hk_pos : (0 : F) < k_target) (hk_lt1 : k_target < 1) :
    m123_ladder_L N_t R_leg R_rung - m123_ladder_m N_t R_leg R_rung = sq N_t / R_leg ∧
      m123_ladder_L N_t R_leg R_rung + m123_ladder_m N_t R_leg R_rung =
        (sq N_t * (R_leg + R_rung)) / (R_leg * R_rung) ∧
      m123_coupling_coeff (m123_ladder_L N_t R_leg R_rung) (m123_ladder_m N_t R_leg R_rung) =
        R_leg / (R_leg + 2 * R_rung) ∧
      (0 : F) < R_leg / (R_leg + 2 * R_rung) ∧
      R_leg / (R_leg + 2 * R_rung) < 1 ∧
      (0 : F) < (R_leg * (1 - k_target)) / (2 * k_target) ∧
      R_leg / (R_leg + 2 * ((R_leg * (1 - k_target)) / (2 * k_target))) = k_target := by
  unfold m123_ladder_L m123_ladder_m m123_coupling_coeff
  have hNt2_pos : (0 : F) < sq N_t := sq_pos_of_ne_zero hNt
  have hRR_pos : (0 : F) < R_leg * R_rung := OrderedField.mul_pos hR_leg hR_rung
  have h2RR_pos : (0 : F) < 2 * (R_leg * R_rung) := OrderedField.mul_pos two_pos hRR_pos
  have h2RR_ne : 2 * (R_leg * R_rung) ≠ 0 := ne_of_gt h2RR_pos
  have h2Rr_pos : (0 : F) < 2 * R_rung := OrderedField.mul_pos two_pos hR_rung
  have hsum_pos : (0 : F) < R_leg + 2 * R_rung := add_pos hR_leg h2Rr_pos
  have h_diff : (sq N_t * (R_leg + 2 * R_rung)) / (2 * (R_leg * R_rung)) -
      (sq N_t * R_leg) / (2 * (R_leg * R_rung)) = sq N_t / R_leg := by
    apply eq_of_mul_right_cancel h2RR_ne
    rw [sub_mul, div_mul_cancel _ h2RR_ne, div_mul_cancel _ h2RR_ne,
        ← mul_sub (sq N_t) (R_leg + 2 * R_rung) R_leg,
        add_comm R_leg (2 * R_rung), add_sub_cancel]
    calc sq N_t * (2 * R_rung)
      _ = ((sq N_t / R_leg) * R_leg) * (2 * R_rung) := by
          rw [div_mul_cancel (sq N_t) (ne_of_gt hR_leg)]
      _ = (sq N_t / R_leg) * (2 * (R_leg * R_rung)) := by
          rw [mul_assoc, mul_comm R_leg (2 * R_rung), mul_assoc 2 R_rung R_leg,
              mul_comm R_rung R_leg]
  have h_sum : (sq N_t * (R_leg + 2 * R_rung)) / (2 * (R_leg * R_rung)) +
      (sq N_t * R_leg) / (2 * (R_leg * R_rung)) =
      (sq N_t * (R_leg + R_rung)) / (R_leg * R_rung) := by
    apply eq_of_mul_right_cancel h2RR_ne
    rw [add_mul, div_mul_cancel _ h2RR_ne, div_mul_cancel _ h2RR_ne,
        ← mul_add (sq N_t) (R_leg + 2 * R_rung) R_leg]
    have h_lin : (R_leg + 2 * R_rung) + R_leg = (R_leg + R_rung) * 2 := by
      show (R_leg + (1 + 1) * R_rung) + R_leg = (R_leg + R_rung) * (1 + 1)
      rw [add_mul 1 1 R_rung, one_mul, mul_add (R_leg + R_rung) 1 1, mul_one,
          ← add_assoc R_leg R_rung R_rung,
          add_assoc (R_leg + R_rung) R_rung R_leg, add_comm R_rung R_leg]
    rw [h_lin, mul_comm 2 (R_leg * R_rung), ← mul_assoc _ (R_leg * R_rung) 2,
        div_mul_cancel _ (ne_of_gt hRR_pos), mul_assoc]
  have h_k : ((sq N_t * R_leg) / (2 * (R_leg * R_rung))) /
      ((sq N_t * (R_leg + 2 * R_rung)) / (2 * (R_leg * R_rung))) =
      R_leg / (R_leg + 2 * R_rung) := by
    have hnum_ne : sq N_t * (R_leg + 2 * R_rung) ≠ 0 :=
      ne_of_gt (OrderedField.mul_pos hNt2_pos hsum_pos)
    rw [m123_div_div_cancel_right _ hnum_ne h2RR_ne]
    apply m123_div_eq_of_mul_eq hnum_ne
    calc (sq N_t * (R_leg + 2 * R_rung)) * (R_leg / (R_leg + 2 * R_rung))
      _ = sq N_t * ((R_leg + 2 * R_rung) * (R_leg / (R_leg + 2 * R_rung))) := mul_assoc _ _ _
      _ = sq N_t * R_leg := by rw [mul_div_cancel_left R_leg (ne_of_gt hsum_pos)]
  have hk_gt0 : (0 : F) < R_leg / (R_leg + 2 * R_rung) := div_pos hR_leg hsum_pos
  have hk_lt_one : R_leg / (R_leg + 2 * R_rung) < 1 := by
    apply (m123_div_lt_iff_lt_mul hsum_pos).mpr
    rw [one_mul]
    have h := OrderedField.add_lt_add_left h2Rr_pos R_leg
    rw [add_zero] at h
    exact h
  have h_synth := m123_ladder_core_passive_rung_synthesis hR_leg hk_pos hk_lt1
  exact ⟨h_diff, h_sum, h_k, hk_gt0, hk_lt_one, h_synth.1, h_synth.2⟩

/-- **Flagship Theorem 123.11 (`invented_m123_output_filter_capacitance_reduction_under_load_step_overshoot_spec`)**:
    **Proportional VRM Output Filter Capacitance Reduction under Load-Step Droop/Overshoot Spec**:
    Under peak voltage excursion spec `ΔV_max = (ΔI_step² · L_eff) / (2 C_out)` (`ΔI_step ≠ 0`,
    `ΔV_max > 0`, `0 < m < L`), shrinking transient inductance from `L` to `L_trans = L - m = (1 - k) L`
    scales minimum required VRM output filter capacitance proportionally by `1 - k < 1`:
    `C_out_coupled = (1 - k) C_out_uncoupled < C_out_uncoupled`! -/
theorem invented_m123_output_filter_capacitance_reduction_under_load_step_overshoot_spec
    {F : Type u} [OrderedField F]
    {L m dI_step dV_max : F}
    (hm : (0 : F) < m) (hmL : m < L)
    (hdI : dI_step ≠ 0) (hdV : (0 : F) < dV_max) :
    m123_peak_voltage_excursion dI_step (m123_L_trans L m)
        (m123_required_C_out dI_step (m123_L_trans L m) dV_max) = dV_max ∧
      m123_required_C_out dI_step (m123_L_trans L m) dV_max =
        (1 - m123_coupling_coeff L m) * m123_required_C_out dI_step L dV_max ∧
      m123_required_C_out dI_step (m123_L_trans L m) dV_max <
        m123_required_C_out dI_step L dV_max ∧
      (m123_required_C_out dI_step L dV_max) /
          (m123_required_C_out dI_step (m123_L_trans L m) dV_max) =
        (1 : F) / (1 - m123_coupling_coeff L m) := by
  unfold m123_peak_voltage_excursion m123_required_C_out m123_L_trans
  have hLm_pos : (0 : F) < L - m := sub_pos_of_lt hmL
  have hL_pos : (0 : F) < L := OrderedField.lt_trans hm hmL
  have hdI2_pos : (0 : F) < sq dI_step := sq_pos_of_ne_zero hdI
  have h2dV_pos : (0 : F) < 2 * dV_max := OrderedField.mul_pos two_pos hdV
  have h2dV_ne : 2 * dV_max ≠ 0 := ne_of_gt h2dV_pos
  have hk := m123_coupling_coeff_bounds_and_complement hm hmL
  have h1k_pos : (0 : F) < 1 - m123_coupling_coeff L m := sub_pos_of_lt hk.2.1
  have hC_coupled_pos : (0 : F) < (sq dI_step * (L - m)) / (2 * dV_max) :=
    div_pos (OrderedField.mul_pos hdI2_pos hLm_pos) h2dV_pos
  have hC_uncoupled_pos : (0 : F) < (sq dI_step * L) / (2 * dV_max) :=
    div_pos (OrderedField.mul_pos hdI2_pos hL_pos) h2dV_pos
  have h_spec : (sq dI_step * (L - m)) / (2 * ((sq dI_step * (L - m)) / (2 * dV_max))) = dV_max := by
    have h2C_ne : 2 * ((sq dI_step * (L - m)) / (2 * dV_max)) ≠ 0 :=
      ne_of_gt (OrderedField.mul_pos two_pos hC_coupled_pos)
    apply m123_div_eq_of_mul_eq h2C_ne
    calc (2 * ((sq dI_step * (L - m)) / (2 * dV_max))) * dV_max
      _ = ((sq dI_step * (L - m)) / (2 * dV_max)) * (2 * dV_max) := by
          rw [mul_comm 2 _, mul_assoc]
      _ = sq dI_step * (L - m) := div_mul_cancel _ h2dV_ne
  have h_scale : (sq dI_step * (L - m)) / (2 * dV_max) =
      (1 - m123_coupling_coeff L m) * ((sq dI_step * L) / (2 * dV_max)) := by
    apply eq_of_mul_right_cancel h2dV_ne
    rw [div_mul_cancel _ h2dV_ne, mul_assoc, div_mul_cancel _ h2dV_ne,
        ← hk.2.2.1, ← mul_assoc (sq dI_step), mul_comm (sq dI_step) _,
        mul_assoc (1 - m123_coupling_coeff L m) (sq dI_step) L]
  have h_lt : (sq dI_step * (L - m)) / (2 * dV_max) < (sq dI_step * L) / (2 * dV_max) := by
    rw [h_scale]
    have h1k_lt1 : 1 - m123_coupling_coeff L m < 1 := m123_sub_lt_self 1 hk.1
    have h := mul_lt_mul_of_pos_right h1k_lt1 hC_uncoupled_pos
    rw [one_mul] at h
    exact h
  have h_ratio : ((sq dI_step * L) / (2 * dV_max)) /
      ((sq dI_step * (L - m)) / (2 * dV_max)) =
      (1 : F) / (1 - m123_coupling_coeff L m) := by
    apply m123_div_eq_of_mul_eq (ne_of_gt hC_coupled_pos)
    rw [h_scale]
    calc ((1 - m123_coupling_coeff L m) * ((sq dI_step * L) / (2 * dV_max))) *
           ((1 : F) / (1 - m123_coupling_coeff L m))
      _ = ((sq dI_step * L) / (2 * dV_max)) *
            ((1 - m123_coupling_coeff L m) * ((1 : F) / (1 - m123_coupling_coeff L m))) := by
          rw [mul_comm (1 - m123_coupling_coeff L m) _, mul_assoc]
      _ = (sq dI_step * L) / (2 * dV_max) := by
          rw [mul_div_cancel_left 1 (ne_of_gt h1k_pos), mul_one]
  exact ⟨h_spec, h_scale, h_lt, h_ratio⟩

/-- **Flagship Theorem 123.12 (`invented_m123_concrete_inverse_coupled_gpu_vrm_ninefold_fom_rational_witness`)**:
    **Concrete AI GPU VRM Rational Witness (`L = 5, m = 4, k = 4/5`) over ANY `OrderedField F`**:
    Verifies strict positive-definiteness `det = 9 > 0`, `L_trans = 1`, `L_ss(D = 1/2) = 9` (`9×` FOM!),
    `L_ss(D = 1/4) = 27 / 11 > 1 = L_trans`, `5×` DC saturation current gain, and `5×` output filter
    capacitance reduction! -/
theorem invented_m123_concrete_inverse_coupled_gpu_vrm_ninefold_fom_rational_witness
    {F : Type u} [OrderedField F]
    {B_sat_flux dI_step dV_max : F}
    (hBsat : (0 : F) < B_sat_flux) (hdI : dI_step ≠ 0) (hdV : (0 : F) < dV_max) :
    m123_coupling_coeff (m123_five (F := F)) 4 = (4 : F) / m123_five ∧
      m123_ind_det (m123_five (F := F)) 4 = m123_nine ∧
      (0 : F) < m123_ind_det (m123_five (F := F)) 4 ∧
      m123_L_trans (m123_five (F := F)) 4 = 1 ∧
      m123_L_ss (m123_five (F := F)) 4 ((1 : F) / 2) = m123_nine ∧
      m123_fom (m123_L_ss (m123_five (F := F)) 4 ((1 : F) / 2))
        (m123_L_trans (m123_five (F := F)) 4) = m123_nine ∧
      m123_L_ss (m123_five (F := F)) 4 ((1 : F) / 4) = m123_twenty_seven / m123_eleven ∧
      m123_L_trans (m123_five (F := F)) 4 < m123_L_ss (m123_five (F := F)) 4 ((1 : F) / 4) ∧
      (m123_I_sat_coupled B_sat_flux m123_five 4) /
        (m123_I_sat_uncoupled B_sat_flux m123_five) = m123_five ∧
      (m123_required_C_out dI_step m123_five dV_max) /
        (m123_required_C_out dI_step (m123_L_trans m123_five 4) dV_max) = m123_five := by
  have h01 : (0 : F) < 1 := OrderedField.zero_lt_one
  have hw := m123_rational_witness_arithmetic F
  have h5_pos := hw.1
  have h4_lt_5 := hw.2.1
  have h5_sub_4 := hw.2.2.1
  have h_q_ratio := hw.2.2.2.1
  have h_denom_mul3 := hw.2.2.2.2.1
  have h11_lt_27 := hw.2.2.2.2.2
  have h9_pos : (0 : F) < m123_nine := add_pos h5_pos four_pos
  have h11_pos : (0 : F) < m123_eleven := add_pos h9_pos two_pos
  have h1_inv : inv (1 : F) = 1 := by
    rw [← one_mul (inv (1 : F)), mul_inv_cancel (ne_of_gt h01)]
  have h_div_one : ∀ x : F, x / 1 = x := by
    intro x
    rw [div_eq_mul_inv, h1_inv, mul_one]
  have h_det : m123_ind_det (m123_five (F := F)) 4 = m123_nine := by
    unfold m123_ind_det
    rw [m123_diff_of_squares, h5_sub_4, one_mul]
    rfl
  have h_det_pos : (0 : F) < m123_ind_det (m123_five (F := F)) 4 := by
    rw [h_det]
    exact h9_pos
  have h_Ltr : m123_L_trans (m123_five (F := F)) 4 = 1 := h5_sub_4
  have h_Lss_half : m123_L_ss (m123_five (F := F)) 4 ((1 : F) / 2) = m123_nine :=
    (m123_L_ss_at_half_duty four_pos h4_lt_5).1
  have h_fom_half : m123_fom (m123_L_ss (m123_five (F := F)) 4 ((1 : F) / 2))
      (m123_L_trans (m123_five (F := F)) 4) = m123_nine := by
    unfold m123_fom
    rw [h_Lss_half, h_Ltr, h_div_one]
  have h_Lss_quarter : m123_L_ss (m123_five (F := F)) 4 ((1 : F) / 4) =
      m123_twenty_seven / m123_eleven := by
    unfold m123_L_ss
    have hdet_eq : sq (m123_five (F := F)) - sq (4 : F) = m123_nine := h_det
    rw [hdet_eq, h_q_ratio]
    have h3_ne : (3 : F) ≠ 0 := ne_of_gt three_pos
    have h_denom_pos : (0 : F) < m123_five - ((1 : F) / 3) * 4 := by
      have hp : (0 : F) < ((m123_five - ((1 : F) / 3) * 4) * 3) * inv 3 := by
        rw [h_denom_mul3]
        exact OrderedField.mul_pos h11_pos (inv_pos three_pos)
      rw [mul_assoc, mul_inv_cancel h3_ne, mul_one] at hp
      exact hp
    apply m123_div_eq_of_mul_eq (ne_of_gt h_denom_pos)
    apply eq_of_mul_right_cancel h3_ne
    calc ((m123_five - ((1 : F) / 3) * 4) * (m123_twenty_seven / m123_eleven)) * 3
      _ = (m123_twenty_seven / m123_eleven) * ((m123_five - ((1 : F) / 3) * 4) * 3) := by
          rw [mul_comm (m123_five - ((1 : F) / 3) * 4) _, mul_assoc]
      _ = (m123_twenty_seven / m123_eleven) * m123_eleven := by rw [h_denom_mul3]
      _ = m123_nine * 3 := div_mul_cancel m123_twenty_seven (ne_of_gt h11_pos)
  have h_Ltr_lt_quarter :
      m123_L_trans (m123_five (F := F)) 4 <
        m123_L_ss (m123_five (F := F)) 4 ((1 : F) / 4) := by
    rw [h_Ltr, h_Lss_quarter]
    apply (m123_lt_div_iff_mul_lt h11_pos).mpr
    rw [one_mul]
    exact h11_lt_27
  have h_isat_gain :
      (m123_I_sat_coupled B_sat_flux m123_five 4) /
        (m123_I_sat_uncoupled B_sat_flux m123_five) = m123_five := by
    have h7 := invented_m123_dc_bias_core_flux_cancellation_saturation_headroom_gain
      four_pos h4_lt_5 h01 hBsat
    rw [h7.2.2.2.1, h5_sub_4, h_div_one]
  have h_cap_gain :
      (m123_required_C_out dI_step m123_five dV_max) /
        (m123_required_C_out dI_step (m123_L_trans m123_five 4) dV_max) = m123_five := by
    have h11 := invented_m123_output_filter_capacitance_reduction_under_load_step_overshoot_spec
      four_pos h4_lt_5 hdI hdV
    have h7 := invented_m123_dc_bias_core_flux_cancellation_saturation_headroom_gain
      four_pos h4_lt_5 h01 hBsat
    rw [h11.2.2.2, ← h7.2.2.2.2, h5_sub_4, h_div_one]
  exact ⟨rfl, h_det, h_det_pos, h_Ltr, h_Lss_half, h_fom_half,
    h_Lss_quarter, h_Ltr_lt_quarter, h_isat_gain, h_cap_gain⟩

end InverseCoupledMultiPhaseVrmInductorRippleSlewBreakthroughModule
