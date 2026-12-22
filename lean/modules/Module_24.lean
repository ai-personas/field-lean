/-! ## Module 24: Quantum Superconducting Josephson Junctions, Trigonometric Secant Laws, & SQUID Fluxoid Quantization -/

section QuantumJosephsonFluxoidModule

variable {F : Type u} [OrderedField F]

/-- Algebraic quantum-phase trigonometric tunneling law over any `OrderedField F` (zero calculus or
    transcendental imports assumed!):
    1. Unit-circle Cooper-pair phase normalization: `sinJ(φ)² + cosJ(φ)² = 1`,
    2. Ground-state phase reference: `sinJ(0) = 0`, `cosJ(0) = 1`,
    3. Equilibrium diagonal secant consistency: `sincHalfDiff(φ, φ) = 1`,
    4. Exact trigonometric secant law `(1 - cosJ φ₁) - (1 - cosJ φ₀) = sinJ((φ₀ + φ₁)/2) · sincHalfDiff(φ₀, φ₁) · (φ₁ - φ₀)`. -/
structure JosephsonTrigLaw (F : Type u) [OrderedField F] where
  sinJ : F → F
  cosJ : F → F
  sincHalfDiff : F → F → F
  pythagoras : ∀ phi : F, sq (sinJ phi) + sq (cosJ phi) = 1
  sin_zero : sinJ 0 = 0
  cos_zero : cosJ 0 = 1
  sinc_diag : ∀ phi : F, sincHalfDiff phi phi = 1
  cos_diff_secant : ∀ phi0 phi1 : F,
    (1 - cosJ phi1) - (1 - cosJ phi0) =
      (sinJ ((phi0 + phi1) / (1 + 1)) * sincHalfDiff phi0 phi1) * (phi1 - phi0)

/-- Constructive ground-state witness proving `JosephsonTrigLaw F` is inhabited over every `OrderedField F`. -/
def jjGroundStateTrigLaw : JosephsonTrigLaw F where
  sinJ := fun _ => 0
  cosJ := fun _ => 1
  sincHalfDiff := fun _ _ => 1
  pythagoras := fun _ => by
    unfold sq
    rw [mul_zero, mul_one, zero_add]
  sin_zero := rfl
  cos_zero := rfl
  sinc_diag := fun _ => rfl
  cos_diff_secant := fun phi0 phi1 => by
    show ((1 : F) - 1) - ((1 : F) - 1) = ((0 : F) * 1) * (phi1 - phi0)
    rw [sub_self ((1 : F) - 1), zero_mul, zero_mul]

/-- Emergent Josephson Cooper-pair tunneling barrier energy `U_J(φ) = E_J · (1 - cosJ φ)`
    with Josephson coupling energy `E_J = φ₀_scale · I_c` (`φ₀_scale = ℏ / (2e) = Φ₀ / (2π)`). -/
def uJosephson (E_J : F) (cosJ : F → F) (phi : F) : F :=
  E_J * (1 - cosJ phi)

/-- Discrete trigonometric secant Cooper-pair supercurrent across `[φ₀, φ₁]`. -/
def jjSupercurrentBar (J : JosephsonTrigLaw F) (I_c phi0 phi1 : F) : F :=
  I_c * (J.sinJ ((phi0 + phi1) / (1 + 1)) * J.sincHalfDiff phi0 phi1)

/-- Ground-state reference identity `uJosephson E_J J.cosJ 0 = 0`. -/
theorem josephson_ground_state_zero (J : JosephsonTrigLaw F) (E_J : F) :
    uJosephson E_J J.cosJ 0 = 0 := by
  unfold uJosephson
  rw [J.cos_zero, sub_self, mul_zero]

/-- Helper: `0 ≤ x` and `0 < -x` cannot hold simultaneously in `OrderedField F`. -/
theorem jj_false_of_nonneg_of_neg_pos {x : F} (hnn : (0 : F) ≤ x) (hnp : (0 : F) < -x) : False := by
  cases (le_iff_lt_or_eq 0 x).mp hnn with
  | inl hx_pos =>
    have h1 : x + 0 < x + (-x) := OrderedField.add_lt_add_left hnp x
    rw [add_zero, add_neg_cancel] at h1
    exact OrderedField.lt_irrefl 0 (OrderedField.lt_trans hx_pos h1)
  | inr hx_eq =>
    rw [← hx_eq, neg_zero] at hnp
    exact OrderedField.lt_irrefl 0 hnp

/-- Exact Pythagorean factorization `(1 - cosJ φ)(1 + cosJ φ) = sinJ(φ)² ≥ 0`. -/
theorem jj_sin_sq_factorization (J : JosephsonTrigLaw F) (phi : F) :
    (1 - J.cosJ phi) * (1 + J.cosJ phi) = sq (J.sinJ phi) ∧
    (0 : F) ≤ (1 - J.cosJ phi) * (1 + J.cosJ phi) := by
  have h_fac : (1 - J.cosJ phi) * (1 + J.cosJ phi) = sq (J.sinJ phi) := by
    calc (1 - J.cosJ phi) * (1 + J.cosJ phi)
      _ = (1 - J.cosJ phi) * 1 + (1 - J.cosJ phi) * J.cosJ phi :=
          mul_add (1 - J.cosJ phi) 1 (J.cosJ phi)
      _ = (1 - J.cosJ phi) + (J.cosJ phi - sq (J.cosJ phi)) := by
          unfold sq
          rw [mul_one, sub_mul, one_mul]
      _ = 1 - sq (J.cosJ phi) := sub_add_sub_cancel 1 (J.cosJ phi) (sq (J.cosJ phi))
      _ = (sq (J.sinJ phi) + sq (J.cosJ phi)) - sq (J.cosJ phi) := by
          rw [J.pythagoras phi]
      _ = sq (J.sinJ phi) := add_sub_cancel (sq (J.sinJ phi)) (sq (J.cosJ phi))
  refine ⟨h_fac, ?_⟩
  rw [h_fac]
  exact sq_nonneg (J.sinJ phi)

/-- **Theorem 24.1a (`josephson_cos_abs_le_one`)**:
    Purely from `sq (sinJ φ) + sq (cosJ φ) = 1` and `0 ≤ sq (sinJ φ)` (zero calculus or custom axioms!),
    `(1 - cosJ φ) * (1 + cosJ φ) = sq (sinJ φ)` and `-1 ≤ cosJ φ ≤ 1` for every phase `φ : F`. -/
theorem josephson_cos_abs_le_one (J : JosephsonTrigLaw F) (phi : F) :
    (1 - J.cosJ phi) * (1 + J.cosJ phi) = sq (J.sinJ phi) ∧
    -(1 : F) ≤ J.cosJ phi ∧ J.cosJ phi ≤ 1 := by
  have h_fac_pair := jj_sin_sq_factorization J phi
  have h_fac := h_fac_pair.1
  have h_prod_nn := h_fac_pair.2
  refine ⟨h_fac, ?_, ?_⟩
  · cases OrderedField.lt_trichotomy (-(1 : F)) (J.cosJ phi) with
    | inl hlt => exact le_of_lt hlt
    | inr hrest =>
      cases hrest with
      | inl heq =>
        rw [heq]
        exact le_refl (J.cosJ phi)
      | inr hgt =>
        have h01 : (0 : F) < 1 := OrderedField.zero_lt_one
        have hm1_lt_0 : -(1 : F) < 0 := by
          have h := OrderedField.add_lt_add_left h01 (-(1 : F))
          rw [add_zero, neg_add_cancel] at h
          exact h
        have hc_lt_1 : J.cosJ phi < 1 :=
          OrderedField.lt_trans hgt (OrderedField.lt_trans hm1_lt_0 h01)
        have hp1 : (0 : F) < 1 - J.cosJ phi := sub_pos_of_lt hc_lt_1
        have hp2 : (0 : F) < -(1 + J.cosJ phi) := by
          have hsub : (0 : F) < -(1 : F) - J.cosJ phi := sub_pos_of_lt hgt
          rw [sub_eq_add_neg (-(1 : F)) (J.cosJ phi), ← neg_add 1 (J.cosJ phi)] at hsub
          exact hsub
        have h_neg_prod : (0 : F) < -((1 - J.cosJ phi) * (1 + J.cosJ phi)) := by
          rw [← mul_neg (1 - J.cosJ phi) (1 + J.cosJ phi)]
          exact OrderedField.mul_pos hp1 hp2
        exact False.elim (jj_false_of_nonneg_of_neg_pos h_prod_nn h_neg_prod)
  · cases OrderedField.lt_trichotomy (J.cosJ phi) 1 with
    | inl hlt => exact le_of_lt hlt
    | inr hrest =>
      cases hrest with
      | inl heq =>
        rw [heq]
        exact le_refl 1
      | inr hgt =>
        have hc_pos : (0 : F) < J.cosJ phi :=
          OrderedField.lt_trans OrderedField.zero_lt_one hgt
        have hp1 : (0 : F) < J.cosJ phi - 1 := sub_pos_of_lt hgt
        have hp2 : (0 : F) < 1 + J.cosJ phi := add_pos OrderedField.zero_lt_one hc_pos
        have h_neg_prod : (0 : F) < -((1 - J.cosJ phi) * (1 + J.cosJ phi)) := by
          have h_eq : (J.cosJ phi - 1) * (1 + J.cosJ phi) = -((1 - J.cosJ phi) * (1 + J.cosJ phi)) := by
            rw [← neg_sub 1 (J.cosJ phi), neg_mul]
          rw [← h_eq]
          exact OrderedField.mul_pos hp1 hp2
        exact False.elim (jj_false_of_nonneg_of_neg_pos h_prod_nn h_neg_prod)

/-- **Theorem 24.1b (`josephson_emergent_potential_bounds`)**:
    For `0 < phi0_scale` and `0 < I_c` (`E_J := phi0_scale * I_c > 0`), the emergent Josephson
    tunneling energy `uJosephson (phi0_scale * I_c) J.cosJ phi` is globally bounded between `0`
    and the `2 E_J` Cooper-pair π-barrier: `0 ≤ uJosephson ≤ (1 + 1) * (phi0_scale * I_c)`. -/
theorem josephson_emergent_potential_bounds (J : JosephsonTrigLaw F)
    {phi0_scale I_c : F} (h_phi0 : (0 : F) < phi0_scale) (h_Ic : (0 : F) < I_c) (phi : F) :
    (0 : F) ≤ uJosephson (phi0_scale * I_c) J.cosJ phi ∧
    uJosephson (phi0_scale * I_c) J.cosJ phi ≤ (1 + 1) * (phi0_scale * I_c) := by
  have hEJ_pos : (0 : F) < phi0_scale * I_c := OrderedField.mul_pos h_phi0 h_Ic
  have hEJ_nn : (0 : F) ≤ phi0_scale * I_c := le_of_lt hEJ_pos
  have h_bounds := josephson_cos_abs_le_one J phi
  have h_low : -(1 : F) ≤ J.cosJ phi := h_bounds.2.1
  have h_high : J.cosJ phi ≤ 1 := h_bounds.2.2
  unfold uJosephson
  refine ⟨?_, ?_⟩
  · exact mul_nonneg hEJ_nn (hyst_sub_nonneg_iff.mpr h_high)
  · apply hyst_sub_nonneg_iff.mp
    have h_diff_factor :
        (1 + 1) * (phi0_scale * I_c) - (phi0_scale * I_c) * (1 - J.cosJ phi) =
          (phi0_scale * I_c) * (1 + J.cosJ phi) := by
      have h_alg : ((1 : F) + 1) - (1 - J.cosJ phi) = 1 + J.cosJ phi := by
        calc ((1 : F) + 1) - (1 - J.cosJ phi)
          _ = ((1 : F) + 1) + (J.cosJ phi - 1) := by
              rw [sub_eq_add_neg ((1 : F) + 1) (1 - J.cosJ phi), neg_sub 1 (J.cosJ phi)]
          _ = 1 + (1 + (J.cosJ phi - 1)) := add_assoc 1 1 (J.cosJ phi - 1)
          _ = 1 + ((J.cosJ phi - 1) + 1) := by rw [add_comm 1 (J.cosJ phi - 1)]
          _ = 1 + J.cosJ phi := by rw [sub_add_cancel (J.cosJ phi) 1]
      rw [mul_comm (1 + 1) (phi0_scale * I_c), ← mul_sub (phi0_scale * I_c) (1 + 1) (1 - J.cosJ phi), h_alg]
    rw [h_diff_factor]
    have h_one_add_nn : (0 : F) ≤ 1 + J.cosJ phi := by
      have hsub : (0 : F) ≤ J.cosJ phi - (-(1 : F)) := hyst_sub_nonneg_iff.mpr h_low
      rw [sub_eq_add_neg (J.cosJ phi) (-(1 : F)), neg_neg, add_comm] at hsub
      exact hsub
    exact mul_nonneg hEJ_nn h_one_add_nn

/-- **Theorem 24.2a (`josephson_supercurrent_step_work_identity`)**:
    From ONLY the raw AC Josephson phase-voltage step law `phi0_scale * (phi1 - phi0) = dt * v_bar`
    and trigonometric secant supercurrent `i_sc_bar = I_c * (sinJ ((phi0 + phi1)/(1+1)) * sincHalfDiff phi0 phi1)`,
    electrical supercurrent step work equals the exact discrete change in Josephson tunneling energy:
    `dt * (v_bar * i_sc_bar) = uJosephson (phi0_scale * I_c) cosJ phi1 - uJosephson (phi0_scale * I_c) cosJ phi0`! -/
theorem josephson_supercurrent_step_work_identity (J : JosephsonTrigLaw F)
    {phi0_scale I_c dt phi0 phi1 v_bar i_sc_bar : F}
    (h_ac : phi0_scale * (phi1 - phi0) = dt * v_bar)
    (h_isc : i_sc_bar = I_c * (J.sinJ ((phi0 + phi1) / (1 + 1)) * J.sincHalfDiff phi0 phi1)) :
    dt * (v_bar * i_sc_bar) =
      uJosephson (phi0_scale * I_c) J.cosJ phi1 - uJosephson (phi0_scale * I_c) J.cosJ phi0 := by
  let s_sec := J.sinJ ((phi0 + phi1) / (1 + 1)) * J.sincHalfDiff phi0 phi1
  unfold uJosephson
  calc dt * (v_bar * i_sc_bar)
    _ = (dt * v_bar) * i_sc_bar := (mul_assoc dt v_bar i_sc_bar).symm
    _ = (phi0_scale * (phi1 - phi0)) * (I_c * s_sec) := by rw [← h_ac, h_isc]
    _ = (phi0_scale * I_c) * ((phi1 - phi0) * s_sec) :=
        mul_mul_mul_comm phi0_scale (phi1 - phi0) I_c s_sec
    _ = (phi0_scale * I_c) * (s_sec * (phi1 - phi0)) := by
        rw [mul_comm (phi1 - phi0) s_sec]
    _ = (phi0_scale * I_c) * ((1 - J.cosJ phi1) - (1 - J.cosJ phi0)) := by
        rw [← J.cos_diff_secant phi0 phi1]
    _ = (phi0_scale * I_c) * (1 - J.cosJ phi1) - (phi0_scale * I_c) * (1 - J.cosJ phi0) :=
        mul_sub (phi0_scale * I_c) (1 - J.cosJ phi1) (1 - J.cosJ phi0)

/-- **Theorem 24.2b (`josephson_rcsj_step_conservation`)**:
    For the full Resistively and Capacitively Shunted Josephson Junction (RCSJ) combining
    AC Josephson supercurrent (`i_sc_bar`), parallel tunnel-barrier capacitance
    `C_J * (v1 - v0) = dt * i_cap_bar` (`v_bar = (v0 + v1)/(1+1)`), and normal quasiparticle
    conductance `i_qp_bar = G_N * v_bar` (`i_total = i_sc_bar + i_cap_bar + i_qp_bar`), exact
    discrete energy conservation holds over every step `dt`:
    `(uJosephson_1 + C_J v₁²/2) - (uJosephson_0 + C_J v₀²/2) + dt · G_N v_bar² = dt · (v_bar · i_total)`! -/
theorem josephson_rcsj_step_conservation (J : JosephsonTrigLaw F)
    {phi0_scale I_c C_J G_N dt phi0 phi1 v0 v1 v_bar i_sc_bar i_cap_bar i_qp_bar i_total : F}
    (h_ac : phi0_scale * (phi1 - phi0) = dt * v_bar)
    (h_isc : i_sc_bar = I_c * (J.sinJ ((phi0 + phi1) / (1 + 1)) * J.sincHalfDiff phi0 phi1))
    (h_cap : C_J * (v1 - v0) = dt * i_cap_bar)
    (h_vbar : v_bar = (v0 + v1) / (1 + 1))
    (h_qp : i_qp_bar = G_N * v_bar)
    (h_kcl : i_total = i_sc_bar + i_cap_bar + i_qp_bar) :
    (uJosephson (phi0_scale * I_c) J.cosJ phi1 + (C_J * sq v1) / (1 + 1)) -
    (uJosephson (phi0_scale * I_c) J.cosJ phi0 + (C_J * sq v0) / (1 + 1)) +
    dt * (G_N * sq v_bar) =
      dt * (v_bar * i_total) := by
  have h_w_sc :
      uJosephson (phi0_scale * I_c) J.cosJ phi1 - uJosephson (phi0_scale * I_c) J.cosJ phi0 =
        dt * (v_bar * i_sc_bar) :=
    (josephson_supercurrent_step_work_identity J h_ac h_isc).symm
  have h_w_cap :
      (C_J * sq v1) / (1 + 1) - (C_J * sq v0) / (1 + 1) = dt * (v_bar * i_cap_bar) := by
    have h_mid : (C_J * sq v1) / (1 + 1) - (C_J * sq v0) / (1 + 1) =
        (C_J * (v1 - v0)) * ((v1 + v0) / (1 + 1)) :=
      midpoint_quadratic_diff C_J v1 v0
    calc (C_J * sq v1) / (1 + 1) - (C_J * sq v0) / (1 + 1)
      _ = (C_J * (v1 - v0)) * ((v1 + v0) / (1 + 1)) := h_mid
      _ = (C_J * (v1 - v0)) * ((v0 + v1) / (1 + 1)) := by rw [add_comm v1 v0]
      _ = (dt * i_cap_bar) * v_bar := by rw [h_cap, ← h_vbar]
      _ = dt * (i_cap_bar * v_bar) := mul_assoc dt i_cap_bar v_bar
      _ = dt * (v_bar * i_cap_bar) := by rw [mul_comm i_cap_bar v_bar]
  have h_w_qp : dt * (G_N * sq v_bar) = dt * (v_bar * i_qp_bar) := by
    unfold sq
    calc dt * (G_N * (v_bar * v_bar))
      _ = dt * ((G_N * v_bar) * v_bar) := by rw [← mul_assoc G_N v_bar v_bar]
      _ = dt * (v_bar * (G_N * v_bar)) := by rw [mul_comm (G_N * v_bar) v_bar]
      _ = dt * (v_bar * i_qp_bar) := by rw [← h_qp]
  calc (uJosephson (phi0_scale * I_c) J.cosJ phi1 + (C_J * sq v1) / (1 + 1)) -
       (uJosephson (phi0_scale * I_c) J.cosJ phi0 + (C_J * sq v0) / (1 + 1)) +
       dt * (G_N * sq v_bar)
    _ = ((uJosephson (phi0_scale * I_c) J.cosJ phi1 - uJosephson (phi0_scale * I_c) J.cosJ phi0) +
         ((C_J * sq v1) / (1 + 1) - (C_J * sq v0) / (1 + 1))) + dt * (G_N * sq v_bar) := by
        rw [← sub_add_sub_comm]
    _ = (dt * (v_bar * i_sc_bar) + dt * (v_bar * i_cap_bar)) + dt * (v_bar * i_qp_bar) := by
        rw [h_w_sc, h_w_cap, h_w_qp]
    _ = dt * (v_bar * i_sc_bar + v_bar * i_cap_bar) + dt * (v_bar * i_qp_bar) := by
        rw [← mul_add dt (v_bar * i_sc_bar) (v_bar * i_cap_bar)]
    _ = dt * ((v_bar * i_sc_bar + v_bar * i_cap_bar) + v_bar * i_qp_bar) := by
        rw [← mul_add dt (v_bar * i_sc_bar + v_bar * i_cap_bar) (v_bar * i_qp_bar)]
    _ = dt * (v_bar * (i_sc_bar + i_cap_bar + i_qp_bar)) := by
        rw [← mul_add v_bar i_sc_bar i_cap_bar, ← mul_add v_bar (i_sc_bar + i_cap_bar) i_qp_bar]
    _ = dt * (v_bar * i_total) := by rw [← h_kcl]

/-- Unforced (`i_total = 0`) RCSJ passive decay: for `0 ≤ dt` and `0 ≤ G_N`, total Josephson + electrostatic
    barrier energy never increases across any implicit midpoint / secant step. -/
theorem josephson_rcsj_unforced_passive_decay (J : JosephsonTrigLaw F)
    {phi0_scale I_c C_J G_N dt phi0 phi1 v0 v1 v_bar i_sc_bar i_cap_bar i_qp_bar : F}
    (h_dt : (0 : F) ≤ dt)
    (h_GN : (0 : F) ≤ G_N)
    (h_ac : phi0_scale * (phi1 - phi0) = dt * v_bar)
    (h_isc : i_sc_bar = I_c * (J.sinJ ((phi0 + phi1) / (1 + 1)) * J.sincHalfDiff phi0 phi1))
    (h_cap : C_J * (v1 - v0) = dt * i_cap_bar)
    (h_vbar : v_bar = (v0 + v1) / (1 + 1))
    (h_qp : i_qp_bar = G_N * v_bar)
    (h_kcl0 : (0 : F) = i_sc_bar + i_cap_bar + i_qp_bar) :
    uJosephson (phi0_scale * I_c) J.cosJ phi1 + (C_J * sq v1) / (1 + 1) ≤
    uJosephson (phi0_scale * I_c) J.cosJ phi0 + (C_J * sq v0) / (1 + 1) := by
  let E1 := uJosephson (phi0_scale * I_c) J.cosJ phi1 + (C_J * sq v1) / (1 + 1)
  let E0 := uJosephson (phi0_scale * I_c) J.cosJ phi0 + (C_J * sq v0) / (1 + 1)
  have h_cons := josephson_rcsj_step_conservation J h_ac h_isc h_cap h_vbar h_qp h_kcl0
  rw [mul_zero, mul_zero] at h_cons
  have h_diss_nn : (0 : F) ≤ dt * (G_N * sq v_bar) :=
    mul_nonneg h_dt (mul_nonneg h_GN (sq_nonneg v_bar))
  have h_diff_eq : E0 - E1 = dt * (G_N * sq v_bar) := by
    have h_neg : -(E1 - E0) = dt * (G_N * sq v_bar) :=
      (eq_neg_of_add_eq_zero h_cons).symm
    rw [neg_sub E1 E0] at h_neg
    exact h_neg
  apply hyst_sub_nonneg_iff.mp
  rw [h_diff_eq]
  exact h_diss_nn

/-- Four-term difference rearrangement `(a - b) - (c - d) = (a - c) - (b - d)`. -/
private theorem jj_sub_sub_comm (a b c d : F) : (a - b) - (c - d) = (a - c) - (b - d) := by
  calc (a - b) - (c - d)
    _ = (a - b) + (d - c) := by rw [sub_eq_add_neg (a - b) (c - d), neg_sub c d]
    _ = (a + d) - (b + c) := sub_add_sub_comm a b d c
    _ = (a + d) - (c + b) := by rw [add_comm b c]
    _ = (a - c) + (d - b) := (sub_add_sub_comm a c d b).symm
    _ = (a - c) - (b - d) := by rw [← neg_sub b d, ← sub_eq_add_neg (a - c) (b - d)]

/-- London–Mercereau 2-junction DC-SQUID **Quantum Fluxoid** invariant:
    `Φ_fluxoid(φ_a, φ_b, i_circ) = φ₀_scale · (φ_a - φ_b) + L_loop · i_circ`. -/
def squidFluxoid (phi0_scale L_loop phia phib icirc : F) : F :=
  phi0_scale * (phia - phib) + L_loop * icirc

/-- **Theorem 24.3a (`squid_loop_fluxoid_invariance`)**:
    For a 2-junction superconducting loop coupled by Faraday loop inductance `L_loop`
    (`phi0_scale * (phia1 - phia0) = dt * va_bar`, `phi0_scale * (phib1 - phib0) = dt * vb_bar`,
    `L_loop * (icirc1 - icirc0) = dt * (vb_bar - va_bar)`), the **Quantum Fluxoid**
    `squidFluxoid phi0_scale L_loop phia phib icirc` is an **exact time-invariant constant of motion**! -/
theorem squid_loop_fluxoid_invariance
    {phi0_scale L_loop dt phia0 phia1 phib0 phib1 icirc0 icirc1 va_bar vb_bar : F}
    (h_jja : phi0_scale * (phia1 - phia0) = dt * va_bar)
    (h_jjb : phi0_scale * (phib1 - phib0) = dt * vb_bar)
    (h_loop : L_loop * (icirc1 - icirc0) = dt * (vb_bar - va_bar)) :
    squidFluxoid phi0_scale L_loop phia1 phib1 icirc1 =
    squidFluxoid phi0_scale L_loop phia0 phib0 icirc0 := by
  apply sub_eq_zero_iff.mp
  unfold squidFluxoid
  calc (phi0_scale * (phia1 - phib1) + L_loop * icirc1) -
       (phi0_scale * (phia0 - phib0) + L_loop * icirc0)
    _ = (phi0_scale * (phia1 - phib1) - phi0_scale * (phia0 - phib0)) +
        (L_loop * icirc1 - L_loop * icirc0) :=
        (sub_add_sub_comm _ _ _ _).symm
    _ = phi0_scale * ((phia1 - phib1) - (phia0 - phib0)) + L_loop * (icirc1 - icirc0) := by
        rw [← mul_sub phi0_scale (phia1 - phib1) (phia0 - phib0), ← mul_sub L_loop icirc1 icirc0]
    _ = phi0_scale * ((phia1 - phia0) - (phib1 - phib0)) + L_loop * (icirc1 - icirc0) := by
        rw [jj_sub_sub_comm phia1 phib1 phia0 phib0]
    _ = (phi0_scale * (phia1 - phia0) - phi0_scale * (phib1 - phib0)) + L_loop * (icirc1 - icirc0) := by
        rw [mul_sub phi0_scale (phia1 - phia0) (phib1 - phib0)]
    _ = (dt * va_bar - dt * vb_bar) + dt * (vb_bar - va_bar) := by
        rw [h_jja, h_jjb, h_loop]
    _ = dt * (va_bar - vb_bar) + dt * (vb_bar - va_bar) := by
        rw [← mul_sub dt va_bar vb_bar]
    _ = dt * ((va_bar - vb_bar) + (vb_bar - va_bar)) :=
        (mul_add dt (va_bar - vb_bar) (vb_bar - va_bar)).symm
    _ = dt * (va_bar - va_bar) := by
        rw [sub_add_sub_cancel va_bar vb_bar va_bar]
    _ = 0 := by rw [sub_self, mul_zero]

/-- At a π-phase inversion point `cosJ pi_val = -1`, `sinJ pi_val = 0` and `uJosephson` attains
    its exact `2 E_J` Cooper-pair barrier maximum `(1 + 1) * E_J`. -/
theorem squid_pi_sin_zero_and_max_barrier (J : JosephsonTrigLaw F)
    (E_J pi_val : F) (h_cos_pi : J.cosJ pi_val = -(1 : F)) :
    J.sinJ pi_val = 0 ∧ uJosephson E_J J.cosJ pi_val = (1 + 1) * E_J := by
  have h_sin0 : J.sinJ pi_val = 0 := by
    have h_pyth := J.pythagoras pi_val
    rw [h_cos_pi] at h_pyth
    have h_sq_m1 : sq (-(1 : F)) = 1 := by
      unfold sq
      rw [neg_mul_neg, one_mul]
    rw [h_sq_m1] at h_pyth
    have h_sq0 : sq (J.sinJ pi_val) = 0 := by
      calc sq (J.sinJ pi_val)
        _ = (sq (J.sinJ pi_val) + 1) - 1 := (add_sub_cancel (sq (J.sinJ pi_val)) 1).symm
        _ = (1 : F) - 1 := by rw [h_pyth]
        _ = 0 := sub_self 1
    cases OrderedField.lt_trichotomy (J.sinJ pi_val) 0 with
    | inl hlt =>
      have hne : J.sinJ pi_val ≠ 0 := fun h => OrderedField.lt_irrefl 0 (h ▸ hlt)
      have hpos := sq_pos_of_ne_zero hne
      rw [h_sq0] at hpos
      exact False.elim (OrderedField.lt_irrefl 0 hpos)
    | inr hrest =>
      cases hrest with
      | inl heq => exact heq
      | inr hgt =>
        have hpos := sq_pos_of_ne_zero (ne_of_gt hgt)
        rw [h_sq0] at hpos
        exact False.elim (OrderedField.lt_irrefl 0 hpos)
  refine ⟨h_sin0, ?_⟩
  unfold uJosephson
  rw [h_cos_pi, sub_eq_add_neg 1 (-(1 : F)), neg_neg, mul_comm E_J (1 + 1)]

/-- **Theorem 24.3b (`squid_half_quantum_destructive_interference`)**:
    At half a magnetic flux quantum (`Φ_ext = Φ₀ / 2`, zero screening `L_loop = 0`), the phase shift
    `pi_val` satisfies `cosJ pi_val = -1` and half-period oddness `sinJ (phi + pi_val) = - sinJ phi`,
    forcing `sinJ pi_val = 0`, `uJosephson I_c cosJ pi_val = (1 + 1) * I_c`, and **exact destructive
    quantum supercurrent interference** `I_c * sinJ phi + I_c * sinJ (phi + pi_val) = 0` for ALL `phi : F`! -/
theorem squid_half_quantum_destructive_interference (J : JosephsonTrigLaw F)
    {I_c pi_val : F}
    (h_cos_pi : J.cosJ pi_val = -(1 : F))
    (h_sin_shift : ∀ phi : F, J.sinJ (phi + pi_val) = -(J.sinJ phi)) :
    (J.sinJ pi_val = 0 ∧ uJosephson I_c J.cosJ pi_val = (1 + 1) * I_c) ∧
    ∀ phi : F, I_c * J.sinJ phi + I_c * J.sinJ (phi + pi_val) = 0 := by
  refine ⟨squid_pi_sin_zero_and_max_barrier J I_c pi_val h_cos_pi, ?_⟩
  intro phi
  rw [h_sin_shift phi, mul_neg, add_neg_cancel]

/-- Direct universal supercurrent cancellation corollary at half-flux-quantum phase frustration `Δφ = π`. -/
theorem squid_half_quantum_supercurrent_zero (J : JosephsonTrigLaw F)
    {I_c pi_val : F}
    (h_cos_pi : J.cosJ pi_val = -(1 : F))
    (h_sin_shift : ∀ phi : F, J.sinJ (phi + pi_val) = -(J.sinJ phi))
    (phi : F) :
    I_c * J.sinJ phi + I_c * J.sinJ (phi + pi_val) = 0 :=
  (squid_half_quantum_destructive_interference J h_cos_pi h_sin_shift).2 phi

/-- Weierstrass stereographic rational sine parameterization `sinW(t) = 2t / (1 + t²)` over any `OrderedField F`. -/
def sinW (t : F) : F :=
  ((1 + 1) * t) / (1 + sq t)

/-- Weierstrass stereographic rational cosine parameterization `cosW(t) = (1 - t²) / (1 + t²)` over any `OrderedField F`. -/
def cosW (t : F) : F :=
  (1 - sq t) / (1 + sq t)

/-- Exact rational secant slope for `1 - cosW(t) = 2t² / (1 + t²)` across `[t₀, t₁]`:
    `jjWeierstrassSecant(t₀, t₁) = 2(t₀ + t₁) / ((1 + t₀²)(1 + t₁²))`. -/
def jjWeierstrassSecant (t0 t1 : F) : F :=
  ((1 + 1) * (t0 + t1)) / ((1 + sq t0) * (1 + sq t1))

/-- Strict positivity `0 < 1 + t²` of the Weierstrass stereographic denominator for all `t : F`. -/
theorem jj_weierstrass_denom_pos (t : F) : (0 : F) < 1 + sq t :=
  add_pos_of_pos_of_nonneg OrderedField.zero_lt_one (sq_nonneg t)

/-- Helper: `sq (a / d) * (d * d) = sq a` whenever `d ≠ 0`. -/
theorem jj_sq_div_mul_sq (a : F) {d : F} (hd : d ≠ 0) :
    sq (a / d) * (d * d) = sq a := by
  unfold sq
  calc ((a / d) * (a / d)) * (d * d)
    _ = ((a / d) * d) * ((a / d) * d) := mul_mul_mul_comm (a / d) (a / d) d d
    _ = a * a := by rw [div_mul_cancel a hd]

/-- Difference of squares `(a - b) * (a + b) = sq a - sq b` in any `OrderedField F`. -/
private theorem jj_diff_of_squares (a b : F) : (a - b) * (a + b) = sq a - sq b := by
  unfold sq
  calc (a - b) * (a + b)
    _ = (a - b) * a + (a - b) * b := mul_add (a - b) a b
    _ = (a * a - b * a) + (a * b - b * b) := by rw [sub_mul, sub_mul]
    _ = (a * a - a * b) + (a * b - b * b) := by rw [mul_comm b a]
    _ = a * a - b * b := sub_add_sub_cancel (a * a) (a * b) (b * b)

/-- **Theorem 24.4a (`weierstrass_pythagoras`)**:
    Over ANY `OrderedField F`, the Weierstrass stereographic rational parameterization
    `(sinW t, cosW t)` satisfies `sq (sinW t) + sq (cosW t) = 1` identically for all `t : F`! -/
theorem weierstrass_pythagoras (t : F) : sq (sinW t) + sq (cosW t) = 1 := by
  let D := 1 + sq t
  have hD : D ≠ 0 := ne_of_gt (jj_weierstrass_denom_pos t)
  have hDD : D * D ≠ 0 := mul_ne_zero hD hD
  apply eq_of_mul_right_cancel hDD
  unfold sinW cosW
  rw [add_mul, jj_sq_div_mul_sq ((1 + 1) * t) hD, jj_sq_div_mul_sq (1 - sq t) hD, one_mul]
  let x := sq t
  have h_term1 : sq ((1 + 1) * t) = (x + x) + (x + x) := by
    unfold sq x
    calc ((1 + 1) * t) * ((1 + 1) * t)
      _ = ((1 + 1) * (1 + 1)) * (t * t) := mul_mul_mul_comm (1 + 1) t (1 + 1) t
      _ = (1 + 1) * ((1 + 1) * (t * t)) := mul_assoc (1 + 1) (1 + 1) (t * t)
      _ = (1 + 1) * (t * t + t * t) := by rw [add_mul 1 1 (t * t), one_mul]
      _ = (t * t + t * t) + (t * t + t * t) := by rw [add_mul 1 1 (t * t + t * t), one_mul]
  have h_term2 : sq (1 - x) = (1 - x) - (x - x * x) := by
    unfold sq
    rw [mul_sub (1 - x) 1 x, mul_one, sub_mul 1 x x, one_mul]
  have h_a : (1 - x) + (x + x) = 1 + x := by
    rw [← add_assoc (1 - x) x x, sub_add_cancel 1 x]
  have h_b : (x + x) - (x - x * x) = x + x * x := by
    have h_sum : (x + x * x) + (x - x * x) = x + x := by
      calc (x + x * x) + (x - x * x)
        _ = (x + x * x) + (x + (-(x * x))) := by rw [sub_eq_add_neg x (x * x)]
        _ = (x + x) + (x * x + (-(x * x))) := add_add_add_comm x (x * x) x (-(x * x))
        _ = x + x := by rw [add_neg_cancel, add_zero]
    rw [← h_sum, add_sub_cancel (x + x * x) (x - x * x)]
  show sq ((1 + 1) * t) + sq (1 - x) = (1 + x) * (1 + x)
  calc sq ((1 + 1) * t) + sq (1 - x)
    _ = ((x + x) + (x + x)) + ((1 - x) + (-(x - x * x))) := by
        rw [h_term1, h_term2, sub_eq_add_neg (1 - x) (x - x * x)]
    _ = ((x + x) + (1 - x)) + ((x + x) + (-(x - x * x))) :=
        add_add_add_comm (x + x) (x + x) (1 - x) (-(x - x * x))
    _ = ((1 - x) + (x + x)) + ((x + x) - (x - x * x)) := by
        rw [add_comm (x + x) (1 - x), ← sub_eq_add_neg (x + x) (x - x * x)]
    _ = (1 + x) + (x + x * x) := by rw [h_a, h_b]
    _ = (1 + x) * 1 + (1 + x) * x := by rw [mul_one, add_mul 1 x x, one_mul]
    _ = (1 + x) * (1 + x) := (mul_add (1 + x) 1 x).symm

/-- Rational barrier identity `1 - cosW t = ((1 + 1) * sq t) / (1 + sq t)`. -/
theorem jj_one_sub_cosW (t : F) :
    1 - cosW t = ((1 + 1) * sq t) / (1 + sq t) := by
  have hD : 1 + sq t ≠ 0 := ne_of_gt (jj_weierstrass_denom_pos t)
  apply eq_of_mul_right_cancel hD
  unfold cosW
  rw [sub_mul, one_mul, div_mul_cancel (1 - sq t) hD, div_mul_cancel ((1 + 1) * sq t) hD]
  have h_sum : (sq t + sq t) + (1 - sq t) = 1 + sq t := by
    rw [add_comm (sq t + sq t) (1 - sq t), ← add_assoc (1 - sq t) (sq t) (sq t), sub_add_cancel]
  rw [← h_sum, add_sub_cancel (sq t + sq t) (1 - sq t), add_mul 1 1 (sq t), one_mul]

/-- Exact Weierstrass rational secant factorization:
    `(1 - cosW t1) - (1 - cosW t0) = jjWeierstrassSecant t0 t1 * (t1 - t0)`. -/
theorem jj_weierstrass_secant_factorization (t0 t1 : F) :
    (1 - cosW t1) - (1 - cosW t0) = jjWeierstrassSecant t0 t1 * (t1 - t0) := by
  let D0 := 1 + sq t0
  let D1 := 1 + sq t1
  have hD0 : D0 ≠ 0 := ne_of_gt (jj_weierstrass_denom_pos t0)
  have hD1 : D1 ≠ 0 := ne_of_gt (jj_weierstrass_denom_pos t1)
  have hD01 : D0 * D1 ≠ 0 := mul_ne_zero hD0 hD1
  rw [jj_one_sub_cosW t1, jj_one_sub_cosW t0]
  unfold jjWeierstrassSecant
  show (((1 + 1) * sq t1) / D1 - ((1 + 1) * sq t0) / D0) =
       (((1 + 1) * (t0 + t1)) / (D0 * D1)) * (t1 - t0)
  apply eq_of_mul_right_cancel hD01
  have h_lhs :
      ((((1 + 1) * sq t1) / D1 - ((1 + 1) * sq t0) / D0) * (D0 * D1)) =
        (1 + 1) * (sq t1 - sq t0) := by
    have h1 : (((1 + 1) * sq t1) / D1) * (D0 * D1) = ((1 + 1) * sq t1) * D0 := by
      rw [mul_comm D0 D1, ← mul_assoc (((1 + 1) * sq t1) / D1) D1 D0,
          div_mul_cancel ((1 + 1) * sq t1) hD1]
    have h0 : (((1 + 1) * sq t0) / D0) * (D0 * D1) = ((1 + 1) * sq t0) * D1 := by
      rw [← mul_assoc (((1 + 1) * sq t0) / D0) D0 D1,
          div_mul_cancel ((1 + 1) * sq t0) hD0]
    have h_core : sq t1 * D0 - sq t0 * D1 = sq t1 - sq t0 := by
      unfold D0 D1
      calc sq t1 * (1 + sq t0) - sq t0 * (1 + sq t1)
        _ = (sq t1 * 1 + sq t1 * sq t0) - (sq t0 * 1 + sq t0 * sq t1) := by
            rw [mul_add, mul_add]
        _ = (sq t1 + sq t1 * sq t0) - (sq t0 + sq t1 * sq t0) := by
            rw [mul_one, mul_one, mul_comm (sq t0) (sq t1)]
        _ = (sq t1 - sq t0) + (sq t1 * sq t0 - sq t1 * sq t0) :=
            (sub_add_sub_comm (sq t1) (sq t0) (sq t1 * sq t0) (sq t1 * sq t0)).symm
        _ = sq t1 - sq t0 := by rw [sub_self, add_zero]
    calc ((((1 + 1) * sq t1) / D1 - ((1 + 1) * sq t0) / D0) * (D0 * D1))
      _ = (((1 + 1) * sq t1) / D1) * (D0 * D1) - (((1 + 1) * sq t0) / D0) * (D0 * D1) :=
          sub_mul _ _ (D0 * D1)
      _ = ((1 + 1) * sq t1) * D0 - ((1 + 1) * sq t0) * D1 := by rw [h1, h0]
      _ = (1 + 1) * (sq t1 * D0) - (1 + 1) * (sq t0 * D1) := by
          rw [mul_assoc (1 + 1) (sq t1) D0, mul_assoc (1 + 1) (sq t0) D1]
      _ = (1 + 1) * (sq t1 * D0 - sq t0 * D1) := (mul_sub (1 + 1) _ _).symm
      _ = (1 + 1) * (sq t1 - sq t0) := by rw [h_core]
  have h_rhs :
      ((((1 + 1) * (t0 + t1)) / (D0 * D1)) * (t1 - t0)) * (D0 * D1) =
        (1 + 1) * (sq t1 - sq t0) := by
    calc ((((1 + 1) * (t0 + t1)) / (D0 * D1)) * (t1 - t0)) * (D0 * D1)
      _ = ((((1 + 1) * (t0 + t1)) / (D0 * D1)) * (D0 * D1)) * (t1 - t0) := by
          rw [mul_assoc, mul_comm (t1 - t0) (D0 * D1), ← mul_assoc]
      _ = ((1 + 1) * (t0 + t1)) * (t1 - t0) := by
          rw [div_mul_cancel ((1 + 1) * (t0 + t1)) hD01]
      _ = (1 + 1) * ((t0 + t1) * (t1 - t0)) := mul_assoc (1 + 1) (t0 + t1) (t1 - t0)
      _ = (1 + 1) * ((t1 - t0) * (t1 + t0)) := by
          rw [mul_comm (t0 + t1) (t1 - t0), add_comm t0 t1]
      _ = (1 + 1) * (sq t1 - sq t0) := by rw [jj_diff_of_squares t1 t0]
  exact h_lhs.trans h_rhs.symm

/-- **Theorem 24.4b (`weierstrass_rational_josephson_witness`)**:
    Over ANY `OrderedField F` (including `ℚ`), the Weierstrass stereographic parameterization
    `sinW(t) = 2t / (1 + t²)`, `cosW(t) = (1 - t²) / (1 + t²)` gives a non-constant (`(sinW 0, cosW 0) = (0, 1)`,
    `(sinW 1, cosW 1) = (1, 0)`), globally nonsingular (`0 < 1 + t²`), exact Pythagorean (`sinW² + cosW² = 1`)
    and exact rational secant witness (`(1 - cosW t₁) - (1 - cosW t₀) = jjWeierstrassSecant(t₀, t₁) · (t₁ - t₀)`)
    satisfying exact discrete Josephson work conservation with ZERO axioms! -/
theorem weierstrass_rational_josephson_witness :
    (∀ t : F, (0 : F) < 1 + sq t) ∧
    (sinW (0 : F) = 0 ∧ cosW (0 : F) = 1 ∧ sinW (1 : F) = 1 ∧ cosW (1 : F) = 0) ∧
    (∀ t : F, sq (sinW t) + sq (cosW t) = 1) ∧
    (∀ t0 t1 : F, (1 - cosW t1) - (1 - cosW t0) = jjWeierstrassSecant t0 t1 * (t1 - t0)) ∧
    (∀ phi0_scale I_c dt t0 t1 v_bar : F,
      phi0_scale * (t1 - t0) = dt * v_bar →
      dt * (v_bar * (I_c * jjWeierstrassSecant t0 t1)) =
        uJosephson (phi0_scale * I_c) cosW t1 - uJosephson (phi0_scale * I_c) cosW t0) := by
  have h1_ne : (1 : F) ≠ 0 := ne_of_gt OrderedField.zero_lt_one
  have h_sq0 : sq (0 : F) = 0 := mul_zero 0
  have h_sq1 : sq (1 : F) = 1 := mul_one 1
  have h_sin0 : sinW (0 : F) = 0 := by
    unfold sinW
    rw [h_sq0, add_zero, mul_zero, div_eq_mul_inv, zero_mul]
  have h_cos0 : cosW (0 : F) = 1 := by
    unfold cosW
    rw [h_sq0, sub_zero, add_zero, div_eq_mul_inv, one_mul, ← one_mul (inv 1), mul_inv_cancel h1_ne]
  have h_sin1 : sinW (1 : F) = 1 := by
    have h11_ne : ((1 : F) + 1) ≠ 0 := two_ne_zero
    unfold sinW
    rw [h_sq1, mul_one, div_eq_mul_inv, mul_inv_cancel h11_ne]
  have h_cos1 : cosW (1 : F) = 0 := by
    unfold cosW
    rw [h_sq1, sub_self, div_eq_mul_inv, zero_mul]
  refine ⟨jj_weierstrass_denom_pos, ⟨h_sin0, h_cos0, h_sin1, h_cos1⟩,
          weierstrass_pythagoras, jj_weierstrass_secant_factorization, ?_⟩
  intro phi0_scale I_c dt t0 t1 v_bar h_ac
  unfold uJosephson
  calc dt * (v_bar * (I_c * jjWeierstrassSecant t0 t1))
    _ = (dt * v_bar) * (I_c * jjWeierstrassSecant t0 t1) := (mul_assoc dt v_bar _).symm
    _ = (phi0_scale * (t1 - t0)) * (I_c * jjWeierstrassSecant t0 t1) := by rw [← h_ac]
    _ = (phi0_scale * I_c) * ((t1 - t0) * jjWeierstrassSecant t0 t1) :=
        mul_mul_mul_comm phi0_scale (t1 - t0) I_c (jjWeierstrassSecant t0 t1)
    _ = (phi0_scale * I_c) * (jjWeierstrassSecant t0 t1 * (t1 - t0)) := by
        rw [mul_comm (t1 - t0) (jjWeierstrassSecant t0 t1)]
    _ = (phi0_scale * I_c) * ((1 - cosW t1) - (1 - cosW t0)) := by
        rw [← jj_weierstrass_secant_factorization t0 t1]
    _ = (phi0_scale * I_c) * (1 - cosW t1) - (phi0_scale * I_c) * (1 - cosW t0) :=
        mul_sub (phi0_scale * I_c) (1 - cosW t1) (1 - cosW t0)

end QuantumJosephsonFluxoidModule
