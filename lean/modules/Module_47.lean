/-! ## Module 47: Emergent Drude-Langmuir Plasma Oscillations, Superconducting London-Meissner Spatial Flux Screening, & Relativistic Einstein-Sommerfeld Waveguide Dispersion Law (`v_ph * v_g = c₀²`, `v_g² < c₀² < v_ph²`) -/

section PlasmaLondonMeissnerAndRelativisticDispersionModule

variable {F : Type u} [OrderedField F]

/-- Local London carrier inertia parameter `Λ = m_e / (n_e · e_chg²)` derived from electron mass
    `m_e`, carrier density `n_e`, and carrier charge `e_chg` (matching Module 3's `RawWireExperiment`). -/
def londonInertiaParam (m_e n_e e_chg : F) : F :=
  m_e / (n_e * sq e_chg)

/-- Squared Langmuir cold-plasma angular frequency `ω_p² = (n_e · e_chg²) / (ε₀ · m_e)`. -/
def plasmaFreqSq (eps0 m_e n_e e_chg : F) : F :=
  (n_e * sq e_chg) / (eps0 * m_e)

/-- Squared London superconducting magnetic penetration depth `λ_L² = m_e / (μ₀ · (n_s · e_chg²))`. -/
def londonDepthSq (mu0 m_e n_s e_chg : F) : F :=
  m_e / (mu0 * (n_s * sq e_chg))

private theorem m47_inv_ne_zero {b : F} (hb : b ≠ 0) : inv b ≠ 0 := by
  intro h0
  have h1 : b * inv b = 1 := mul_inv_cancel hb
  rw [h0, mul_zero] at h1
  exact (ne_of_gt OrderedField.zero_lt_one) h1.symm

private theorem m47_inv_div {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    (1 : F) / (a / b) = b / a := by
  have h_ab_ne : a / b ≠ 0 := by
    rw [div_eq_mul_inv]
    exact mul_ne_zero ha (m47_inv_ne_zero hb)
  apply eq_of_mul_right_cancel h_ab_ne
  rw [div_mul_cancel (1 : F) h_ab_ne]
  apply eq_of_mul_right_cancel hb
  calc (1 : F) * b
    _ = b := one_mul b
    _ = (b / a) * a := (div_mul_cancel b ha).symm
    _ = (b / a) * ((a / b) * b) := by rw [div_mul_cancel a hb]
    _ = ((b / a) * (a / b)) * b := (mul_assoc (b / a) (a / b) b).symm

private theorem m47_div_mul_div {a b c d : F} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  have hbd : b * d ≠ 0 := mul_ne_zero hb hd
  apply eq_of_mul_right_cancel hbd
  rw [div_mul_cancel (a * c) hbd]
  calc ((a / b) * (c / d)) * (b * d)
    _ = ((a / b) * b) * ((c / d) * d) := mul_mul_mul_comm (a / b) (c / d) b d
    _ = a * c := by rw [div_mul_cancel a hb, div_mul_cancel c hd]

private theorem m47_sq_div {a b : F} (hb : b ≠ 0) :
    sq (a / b) = sq a / sq b := by
  unfold sq
  exact m47_div_mul_div hb hb

private theorem m47_diff_of_squares (a b : F) :
    (a + b) * (a - b) = sq a - sq b := by
  unfold sq
  calc (a + b) * (a - b)
    _ = a * (a - b) + b * (a - b) := add_mul a b (a - b)
    _ = (a * a - a * b) + (b * a - b * b) := by rw [mul_sub, mul_sub]
    _ = (a * a - a * b) + (a * b - b * b) := by rw [mul_comm b a]
    _ = a * a - b * b := sub_add_sub_cancel (a * a) (a * b) (b * b)

private theorem m47_lt_of_mul_pos_right {a b c : F} (hc : (0 : F) < c) (h : a * c < b * c) :
    a < b := by
  have h_sub : (0 : F) < (b - a) * c := by
    rw [sub_mul]
    exact sub_pos_of_lt h
  have h_cinv : (0 : F) < inv c := inv_pos hc
  have h_pos : (0 : F) < ((b - a) * c) * inv c := OrderedField.mul_pos h_sub h_cinv
  rw [mul_assoc (b - a) c (inv c), mul_inv_cancel (ne_of_gt hc), mul_one] at h_pos
  exact lt_of_sub_pos h_pos

/-- **Theorem 47.1a (`emergent_plasma_and_london_parameters_pos`)**:
    From raw carrier constants `0 < eps0`, `0 < mu0`, `0 < m_e`, `0 < n_e`, `e_chg ≠ 0`,
    London inertia `Λ > 0`, Langmuir plasma frequency squared `ω_p² > 0`, and London penetration
    depth squared `λ_L² > 0` emerge strictly positive, satisfying `1 / (ε₀ Λ) = ω_p²` and the
    exact Weber-Kohlrausch plasma-Meissner product identity `ω_p² · λ_L² = 1 / (μ₀ · ε₀) = c₀²`! -/
theorem emergent_plasma_and_london_parameters_pos
    {eps0 mu0 m_e n_e e_chg : F}
    (heps : (0 : F) < eps0) (hmu : (0 : F) < mu0)
    (hme : (0 : F) < m_e) (hne : (0 : F) < n_e) (he : e_chg ≠ 0) :
    (0 : F) < londonInertiaParam m_e n_e e_chg ∧
    (0 : F) < plasmaFreqSq eps0 m_e n_e e_chg ∧
    (0 : F) < londonDepthSq mu0 m_e n_e e_chg ∧
    (1 : F) / (eps0 * londonInertiaParam m_e n_e e_chg) = plasmaFreqSq eps0 m_e n_e e_chg ∧
    plasmaFreqSq eps0 m_e n_e e_chg * londonDepthSq mu0 m_e n_e e_chg = (1 : F) / (mu0 * eps0) := by
  have h_ne_e2 : (0 : F) < n_e * sq e_chg :=
    OrderedField.mul_pos hne (sq_pos_of_ne_zero he)
  have h_lam : (0 : F) < londonInertiaParam m_e n_e e_chg :=
    div_pos hme h_ne_e2
  have h_wp : (0 : F) < plasmaFreqSq eps0 m_e n_e e_chg :=
    div_pos h_ne_e2 (OrderedField.mul_pos heps hme)
  have h_lon : (0 : F) < londonDepthSq mu0 m_e n_e e_chg :=
    div_pos hme (OrderedField.mul_pos hmu h_ne_e2)
  have h_ne_e2_nz : n_e * sq e_chg ≠ 0 := ne_of_gt h_ne_e2
  have heps_nz : eps0 ≠ 0 := ne_of_gt heps
  have hmu_nz : mu0 ≠ 0 := ne_of_gt hmu
  have hme_nz : m_e ≠ 0 := ne_of_gt hme
  have h_eps_me_nz : eps0 * m_e ≠ 0 := mul_ne_zero heps_nz hme_nz
  have h_mu_ne_nz : mu0 * (n_e * sq e_chg) ≠ 0 := mul_ne_zero hmu_nz h_ne_e2_nz
  have h_mu_eps_nz : mu0 * eps0 ≠ 0 := mul_ne_zero hmu_nz heps_nz
  have h_eps_lam :
      eps0 * londonInertiaParam m_e n_e e_chg = (eps0 * m_e) / (n_e * sq e_chg) := by
    unfold londonInertiaParam
    apply eq_of_mul_right_cancel h_ne_e2_nz
    rw [div_mul_cancel (eps0 * m_e) h_ne_e2_nz,
        mul_assoc eps0 (m_e / (n_e * sq e_chg)) (n_e * sq e_chg),
        div_mul_cancel m_e h_ne_e2_nz]
  have h_inv_lam :
      (1 : F) / (eps0 * londonInertiaParam m_e n_e e_chg) = plasmaFreqSq eps0 m_e n_e e_chg := by
    rw [h_eps_lam]
    unfold plasmaFreqSq
    exact m47_inv_div h_eps_me_nz h_ne_e2_nz
  have h_prod :
      plasmaFreqSq eps0 m_e n_e e_chg * londonDepthSq mu0 m_e n_e e_chg =
        (1 : F) / (mu0 * eps0) := by
    unfold plasmaFreqSq londonDepthSq
    rw [m47_div_mul_div h_eps_me_nz h_mu_ne_nz]
    have h_big_nz : (eps0 * m_e) * (mu0 * (n_e * sq e_chg)) ≠ 0 :=
      mul_ne_zero h_eps_me_nz h_mu_ne_nz
    apply eq_of_mul_right_cancel h_big_nz
    rw [div_mul_cancel ((n_e * sq e_chg) * m_e) h_big_nz]
    have h_den_rearr :
        (eps0 * m_e) * (mu0 * (n_e * sq e_chg)) =
          (mu0 * eps0) * ((n_e * sq e_chg) * m_e) := by
      calc (eps0 * m_e) * (mu0 * (n_e * sq e_chg))
        _ = (eps0 * mu0) * (m_e * (n_e * sq e_chg)) := mul_mul_mul_comm eps0 m_e mu0 _
        _ = (mu0 * eps0) * ((n_e * sq e_chg) * m_e) := by
            rw [mul_comm eps0 mu0, mul_comm m_e (n_e * sq e_chg)]
    rw [h_den_rearr, ← mul_assoc ((1 : F) / (mu0 * eps0)) (mu0 * eps0) _,
        div_mul_cancel (1 : F) h_mu_eps_nz, one_mul]
  exact ⟨h_lam, h_wp, h_lon, h_inv_lam, h_prod⟩

/-- **Theorem 47.1b (`emergent_langmuir_plasma_oscillator_conservation`)**:
    In a zero-magnetic-field (`curl* H = 0`) electron gas obeying Implicit-Midpoint Ampère-Maxwell
    displacement-current balance `eps0 * (E1 - E0) = -(dt * J_bar)` and Drude-London carrier inertia
    `Lambda * (J1 - J0) = dt * (E_bar - eta * J_bar)` (`E_bar = (E1 + E0) / 2`, `J_bar = (J1 + J0) / 2`),
    combined electrostatic + carrier-kinetic energy plus Drude collisional heat vanishes identically:
    `(((eps0 * sq E1) / 2 + (Lambda * sq J1) / 2) - ((eps0 * sq E0) / 2 + (Lambda * sq J0) / 2)) + dt * (eta * sq J_bar) = 0`! -/
theorem emergent_langmuir_plasma_oscillator_conservation
    (eps0 Lambda eta dt E0 E1 J0 J1 E_bar J_bar : F)
    (h_E_bar : E_bar = (E1 + E0) / 2)
    (h_J_bar : J_bar = (J1 + J0) / 2)
    (h_ampere_zero_B : eps0 * (E1 - E0) = -(dt * J_bar))
    (h_drude_london : Lambda * (J1 - J0) = dt * (E_bar - eta * J_bar)) :
    (((eps0 * sq E1) / 2 + (Lambda * sq J1) / 2) -
     ((eps0 * sq E0) / 2 + (Lambda * sq J0) / 2)) +
      dt * (eta * sq J_bar) = 0 := by
  have h_elec :
      (eps0 * sq E1) / 2 - (eps0 * sq E0) / 2 = -(dt * (E_bar * J_bar)) := by
    rw [midpoint_quadratic_diff eps0 E1 E0, ← h_E_bar, h_ampere_zero_B,
        neg_mul (dt * J_bar) E_bar, mul_assoc dt J_bar E_bar, mul_comm J_bar E_bar]
  have h_kin :
      (Lambda * sq J1) / 2 - (Lambda * sq J0) / 2 =
        dt * (E_bar * J_bar) - dt * (eta * sq J_bar) := by
    rw [midpoint_quadratic_diff Lambda J1 J0, ← h_J_bar, h_drude_london,
        mul_assoc dt (E_bar - eta * J_bar) J_bar,
        sub_mul E_bar (eta * J_bar) J_bar,
        mul_assoc eta J_bar J_bar,
        mul_sub dt (E_bar * J_bar) (eta * (J_bar * J_bar))]
    rfl
  have h_split :
      ((eps0 * sq E1) / 2 + (Lambda * sq J1) / 2) -
      ((eps0 * sq E0) / 2 + (Lambda * sq J0) / 2) =
        ((eps0 * sq E1) / 2 - (eps0 * sq E0) / 2) +
        ((Lambda * sq J1) / 2 - (Lambda * sq J0) / 2) :=
    (sub_add_sub_comm _ _ _ _).symm
  rw [h_split, h_elec, h_kin]
  let P := dt * (E_bar * J_bar)
  let Q := dt * (eta * sq J_bar)
  show ((-P) + (P - Q)) + Q = 0
  rw [sub_eq_add_neg P Q, ← add_assoc (-P) P (-Q), neg_add_cancel P, zero_add, neg_add_cancel Q]

/-- **Theorem 47.1c (`emergent_langmuir_collisionless_exact_invariance`)**:
    In a collisionless plasma (`eta = 0`), electrostatic + electron kinetic energy is conserved
    identically (`U_plasma_1 = U_plasma_0`) at every discrete step `dt`, while for `0 ≤ dt`, `0 ≤ eta`,
    plasma energy decays monotonically (`U_plasma_1 ≤ U_plasma_0`). -/
theorem emergent_langmuir_collisionless_exact_invariance
    (eps0 Lambda eta dt E0 E1 J0 J1 E_bar J_bar : F)
    (h_E_bar : E_bar = (E1 + E0) / 2)
    (h_J_bar : J_bar = (J1 + J0) / 2)
    (h_ampere_zero_B : eps0 * (E1 - E0) = -(dt * J_bar))
    (h_drude_london : Lambda * (J1 - J0) = dt * (E_bar - eta * J_bar)) :
    (eta = 0 →
      (eps0 * sq E1) / 2 + (Lambda * sq J1) / 2 =
        (eps0 * sq E0) / 2 + (Lambda * sq J0) / 2) ∧
    ((0 : F) ≤ dt → (0 : F) ≤ eta →
      (eps0 * sq E1) / 2 + (Lambda * sq J1) / 2 ≤
        (eps0 * sq E0) / 2 + (Lambda * sq J0) / 2) := by
  have h_cons :=
    emergent_langmuir_plasma_oscillator_conservation
      eps0 Lambda eta dt E0 E1 J0 J1 E_bar J_bar h_E_bar h_J_bar h_ampere_zero_B h_drude_london
  let U1 := (eps0 * sq E1) / 2 + (Lambda * sq J1) / 2
  let U0 := (eps0 * sq E0) / 2 + (Lambda * sq J0) / 2
  let Q  := dt * (eta * sq J_bar)
  refine ⟨?_, ?_⟩
  · intro heta0
    have h0 : U1 - U0 = 0 := by
      have hc : (U1 - U0) + Q = 0 := h_cons
      unfold Q at hc
      rw [heta0, zero_mul, mul_zero, add_zero] at hc
      exact hc
    exact sub_eq_zero_iff.mp h0
  · intro hdt heta
    apply hyst_sub_nonneg_iff.mp
    have h_diff : U0 - U1 = Q := by
      have h_neg : Q = -(U1 - U0) := eq_neg_of_add_eq_zero h_cons
      rw [← neg_sub U1 U0]
      exact h_neg.symm
    rw [h_diff]
    exact mul_nonneg hdt (mul_nonneg heta (sq_nonneg J_bar))

/-- **Theorem 47.2a (`emergent_meissner_no_positive_interior_maximum`)**:
    In a collisionless superconductor (`eta = 0`, spatial step `0 < dx`, `0 < london_sq`) obeying
    the discrete London-Ampère-Faraday screening law `(B (k + 1) - B k) - (B k - B (k - 1)) = (sq dx / london_sq) * B k`,
    at any interior slab where `0 < B k`, `2 * B k < B (k + 1) + B (k - 1)` holds strictly—proving
    that magnetic flux density `B` is strictly convex and can NEVER attain a positive interior local
    maximum (`¬ (B (k - 1) ≤ B k ∧ B (k + 1) ≤ B k)`) inside a superconductor! -/
theorem emergent_meissner_no_positive_interior_maximum
    {dx london_sq B_prev B_curr B_next : F}
    (hdx : (0 : F) < dx) (hlon : (0 : F) < london_sq)
    (h_london_cell : (B_next - B_curr) - (B_curr - B_prev) = (sq dx / london_sq) * B_curr)
    (hB_pos : (0 : F) < B_curr) :
    (2 : F) * B_curr < B_next + B_prev ∧
    ¬ (B_prev ≤ B_curr ∧ B_next ≤ B_curr) := by
  have h_ratio_pos : (0 : F) < (sq dx / london_sq) * B_curr :=
    OrderedField.mul_pos (div_pos (sq_pos_of_ne_zero (ne_of_gt hdx)) hlon) hB_pos
  have h_lhs_id : (B_next - B_curr) - (B_curr - B_prev) = (B_next + B_prev) - (2 : F) * B_curr := by
    have h2 : (2 : F) * B_curr = B_curr + B_curr := by
      show (1 + 1) * B_curr = B_curr + B_curr
      rw [add_mul, one_mul]
    rw [h2, sub_eq_add_neg (B_next - B_curr) (B_curr - B_prev),
        neg_sub B_curr B_prev, sub_eq_add_neg B_next B_curr,
        sub_eq_add_neg B_prev B_curr,
        add_add_add_comm B_next (-B_curr) B_prev (-B_curr),
        ← neg_add B_curr B_curr, ← sub_eq_add_neg (B_next + B_prev) (B_curr + B_curr)]
  rw [h_lhs_id] at h_london_cell
  rw [← h_london_cell] at h_ratio_pos
  have h_strict : (2 : F) * B_curr < B_next + B_prev := lt_of_sub_pos h_ratio_pos
  refine ⟨h_strict, ?_⟩
  intro h_max
  have h_le : B_next + B_prev ≤ (2 : F) * B_curr := by
    have h2 : (2 : F) * B_curr = B_curr + B_curr := by
      show (1 + 1) * B_curr = B_curr + B_curr
      rw [add_mul, one_mul]
    rw [h2]
    exact hyst_add_le_add h_max.2 h_max.1
  exact (hyst_not_lt_iff_le.mpr h_le) h_strict

/-- **Theorem 47.2b (`emergent_london_meissner_thin_film_symmetric_expulsion`)**:
    For a symmetric superconducting slab exposed on both outer faces (`k = 0` and `k = 2`) to an
    external magnetic field `0 < B_ext` and obeying the discrete London-Ampère-Faraday equation at the
    interior midplane `k = 1`: `(B_ext - B_mid) - (B_mid - B_ext) = (sq dx / london_sq) * B_mid`,
    the interior magnetic field is uniquely determined as `B_mid = (2 * B_ext) / (2 + sq dx / london_sq)`
    and satisfies **`0 < B_mid ∧ B_mid < B_ext`**—deriving Meissner magnetic flux expulsion from the
    interior of a superconductor purely from finite electron mass `m_e > 0` + Ampère + Faraday! -/
theorem emergent_london_meissner_thin_film_symmetric_expulsion
    {dx london_sq B_ext B_mid : F}
    (hdx : (0 : F) < dx) (hlon : (0 : F) < london_sq) (hB : (0 : F) < B_ext)
    (h_london_mid : (B_ext - B_mid) - (B_mid - B_ext) = (sq dx / london_sq) * B_mid) :
    let alpha := sq dx / london_sq
    B_mid = ((2 : F) * B_ext) / ((2 : F) + alpha) ∧
    (0 : F) < B_mid ∧
    B_mid < B_ext := by
  intro alpha
  have h_alpha_pos : (0 : F) < alpha := div_pos (sq_pos_of_ne_zero (ne_of_gt hdx)) hlon
  have h_den_pos : (0 : F) < (2 : F) + alpha := add_pos two_pos h_alpha_pos
  have h_den_nz : (2 : F) + alpha ≠ 0 := ne_of_gt h_den_pos
  have h_lin : B_mid * ((2 : F) + alpha) = (2 : F) * B_ext := by
    have h_lhs_id : (B_ext - B_mid) - (B_mid - B_ext) = (2 : F) * B_ext - (2 : F) * B_mid := by
      have h2e : (2 : F) * B_ext = B_ext + B_ext := by
        show (1 + 1) * B_ext = B_ext + B_ext
        rw [add_mul, one_mul]
      have h2m : (2 : F) * B_mid = B_mid + B_mid := by
        show (1 + 1) * B_mid = B_mid + B_mid
        rw [add_mul, one_mul]
      rw [h2e, h2m, sub_eq_add_neg (B_ext - B_mid) (B_mid - B_ext),
          neg_sub B_mid B_ext, sub_eq_add_neg B_ext B_mid,
          add_add_add_comm B_ext (-B_mid) B_ext (-B_mid),
          ← neg_add B_mid B_mid, ← sub_eq_add_neg (B_ext + B_ext) (B_mid + B_mid)]
    have h_eq1 : (2 : F) * B_ext - (2 : F) * B_mid = alpha * B_mid := by
      rw [← h_lhs_id]
      exact h_london_mid
    calc B_mid * ((2 : F) + alpha)
      _ = (2 : F) * B_mid + alpha * B_mid := by
          rw [mul_add, mul_comm B_mid (2 : F), mul_comm B_mid alpha]
      _ = (2 : F) * B_mid + ((2 : F) * B_ext - (2 : F) * B_mid) := by rw [← h_eq1]
      _ = (2 : F) * B_ext := by
          rw [add_comm ((2 : F) * B_mid) _, sub_add_cancel]
  have h_sol : B_mid = ((2 : F) * B_ext) / ((2 : F) + alpha) := by
    apply eq_of_mul_right_cancel h_den_nz
    rw [h_lin, div_mul_cancel _ h_den_nz]
  have h_bmid_pos : (0 : F) < B_mid := by
    rw [h_sol]
    exact div_pos (OrderedField.mul_pos two_pos hB) h_den_pos
  have h_bmid_lt : B_mid < B_ext := by
    apply m47_lt_of_mul_pos_right h_den_pos
    rw [h_lin, mul_add B_ext (2 : F) alpha, mul_comm B_ext (2 : F)]
    have h_eb_pos : (0 : F) < B_ext * alpha := OrderedField.mul_pos hB h_alpha_pos
    have h_lt := OrderedField.add_lt_add_left h_eb_pos ((2 : F) * B_ext)
    rw [add_zero] at h_lt
    exact h_lt
  exact ⟨h_sol, h_bmid_pos, h_bmid_lt⟩

/-- **Theorem 47.2c (`emergent_london_meissner_halfspace_clamped_screening`)**:
    In a semi-infinite / deep-clamped superconducting boundary layer (`B 0 = B_surf > 0`, `B 2 = 0`),
    the subsurface slab field `B 1 = B_surf / (2 + sq dx / london_sq)` is strictly smaller than half
    the vacuum boundary field (`0 < B 1 ∧ B 1 < B_surf / 2`)! -/
theorem emergent_london_meissner_halfspace_clamped_screening
    {dx london_sq B_surf B_sub : F}
    (hdx : (0 : F) < dx) (hlon : (0 : F) < london_sq) (hB : (0 : F) < B_surf)
    (h_london_sub : (0 - B_sub) - (B_sub - B_surf) = (sq dx / london_sq) * B_sub) :
    let alpha := sq dx / london_sq
    B_sub = B_surf / ((2 : F) + alpha) ∧
    (0 : F) < B_sub ∧
    B_sub < B_surf / (2 : F) := by
  intro alpha
  have h_alpha_pos : (0 : F) < alpha := div_pos (sq_pos_of_ne_zero (ne_of_gt hdx)) hlon
  have h_den_pos : (0 : F) < (2 : F) + alpha := add_pos two_pos h_alpha_pos
  have h_den_nz : (2 : F) + alpha ≠ 0 := ne_of_gt h_den_pos
  have h_lin : B_sub * ((2 : F) + alpha) = B_surf := by
    have h_lhs_id : (0 - B_sub) - (B_sub - B_surf) = B_surf - (2 : F) * B_sub := by
      have h2m : (2 : F) * B_sub = B_sub + B_sub := by
        show (1 + 1) * B_sub = B_sub + B_sub
        rw [add_mul, one_mul]
      rw [h2m, sub_eq_add_neg (0 - B_sub) (B_sub - B_surf),
          neg_sub B_sub B_surf, sub_eq_add_neg 0 B_sub, zero_add,
          sub_eq_add_neg B_surf B_sub,
          add_comm (-B_sub) (B_surf + (-B_sub)),
          add_assoc B_surf (-B_sub) (-B_sub),
          ← neg_add B_sub B_sub, ← sub_eq_add_neg B_surf (B_sub + B_sub)]
    have h_eq1 : B_surf - (2 : F) * B_sub = alpha * B_sub := by
      rw [← h_lhs_id]
      exact h_london_sub
    calc B_sub * ((2 : F) + alpha)
      _ = (2 : F) * B_sub + alpha * B_sub := by
          rw [mul_add, mul_comm B_sub (2 : F), mul_comm B_sub alpha]
      _ = (2 : F) * B_sub + (B_surf - (2 : F) * B_sub) := by rw [← h_eq1]
      _ = B_surf := by rw [add_comm ((2 : F) * B_sub) _, sub_add_cancel]
  have h_sol : B_sub = B_surf / ((2 : F) + alpha) := by
    apply eq_of_mul_right_cancel h_den_nz
    rw [h_lin, div_mul_cancel _ h_den_nz]
  have h_pos : (0 : F) < B_sub := by
    rw [h_sol]
    exact div_pos hB h_den_pos
  have h_lt_half : B_sub < B_surf / (2 : F) := by
    apply m47_lt_of_mul_pos_right h_den_pos
    rw [h_lin]
    apply m47_lt_of_mul_pos_right two_pos
    have h_rhs : ((B_surf / (2 : F)) * ((2 : F) + alpha)) * (2 : F) =
        B_surf * (2 : F) + B_surf * alpha := by
      calc ((B_surf / (2 : F)) * ((2 : F) + alpha)) * (2 : F)
        _ = ((B_surf / (2 : F)) * (2 : F)) * ((2 : F) + alpha) := by
            rw [mul_assoc (B_surf / (2 : F)) ((2 : F) + alpha) (2 : F),
                mul_comm ((2 : F) + alpha) (2 : F),
                ← mul_assoc (B_surf / (2 : F)) (2 : F) ((2 : F) + alpha)]
        _ = B_surf * ((2 : F) + alpha) := by rw [div_mul_cancel B_surf two_ne_zero]
        _ = B_surf * (2 : F) + B_surf * alpha := mul_add B_surf (2 : F) alpha
    rw [h_rhs]
    have h_ba : (0 : F) < B_surf * alpha := OrderedField.mul_pos hB h_alpha_pos
    have h_lt := OrderedField.add_lt_add_left h_ba (B_surf * (2 : F))
    rw [add_zero] at h_lt
    exact h_lt
  exact ⟨h_sol, h_pos, h_lt_half⟩

/-- **Theorem 47.3 (`emergent_relativistic_plasma_waveguide_dispersion_laws`)**:
    For any electromagnetic wave mode in a collisionless Drude plasma or hollow metallic waveguide
    with positive squared cutoff/plasma frequency `0 < w_p_sq` and vacuum speed-of-light squared
    `0 < c0_sq` obeying `sq w = w_p_sq + c0_sq * sq k` (`0 < w`, `0 < k`), define phase velocity
    `v_ph := w / k` and differential group velocity `v_g := (c0_sq * k) / w`. Then WITHOUT calculus
    or square roots:
    1. **Strictly Superluminal Phase Velocity**: `sq v_ph = c0_sq + w_p_sq / sq k` and `c0_sq < sq v_ph`,
    2. **Strictly Subluminal Causal Group Velocity**: `0 < v_g` and `sq v_g < c0_sq` (Einstein signal bound!),
    3. **Exact Einstein-Sommerfeld Invariant Product**: `v_ph * v_g = c0_sq`,
    4. **Exact Two-Mode Finite-Secant Product**: For ANY second mode `(w2, k2)` obeying
       `sq w2 = w_p_sq + c0_sq * sq k2` (`k2 ≠ k`, `k2 + k ≠ 0`), the secant phase velocity times
       secant group velocity satisfies `((w2 + w) / (k2 + k)) * ((w2 - w) / (k2 - k)) = c0_sq`! -/
theorem emergent_relativistic_plasma_waveguide_dispersion_laws
    {w_p_sq c0_sq w k : F}
    (hwp : (0 : F) < w_p_sq) (hc0 : (0 : F) < c0_sq)
    (hw : (0 : F) < w) (hk : (0 : F) < k)
    (h_disp : sq w = w_p_sq + c0_sq * sq k) :
    let v_ph := w / k
    let v_g  := (c0_sq * k) / w
    (sq v_ph = c0_sq + w_p_sq / sq k ∧ c0_sq < sq v_ph) ∧
    ((0 : F) < v_g ∧ sq v_g < c0_sq) ∧
    (v_ph * v_g = c0_sq) ∧
    (∀ w2 k2 : F,
      sq w2 = w_p_sq + c0_sq * sq k2 →
      k2 - k ≠ 0 →
      k2 + k ≠ 0 →
      ((w2 + w) / (k2 + k)) * ((w2 - w) / (k2 - k)) = c0_sq) := by
  intro v_ph v_g
  have hw_nz : w ≠ 0 := ne_of_gt hw
  have hk_nz : k ≠ 0 := ne_of_gt hk
  have hk2_pos : (0 : F) < sq k := sq_pos_of_ne_zero hk_nz
  have hk2_nz : sq k ≠ 0 := ne_of_gt hk2_pos
  have hw2_pos : (0 : F) < sq w := sq_pos_of_ne_zero hw_nz
  have hw2_nz : sq w ≠ 0 := ne_of_gt hw2_pos
  have h_vph_eq : sq v_ph = c0_sq + w_p_sq / sq k := by
    show sq (w / k) = c0_sq + w_p_sq / sq k
    rw [m47_sq_div hk_nz, h_disp]
    apply eq_of_mul_right_cancel hk2_nz
    rw [div_mul_cancel (w_p_sq + c0_sq * sq k) hk2_nz,
        add_mul c0_sq (w_p_sq / sq k) (sq k),
        div_mul_cancel w_p_sq hk2_nz,
        add_comm (c0_sq * sq k) w_p_sq]
  have h_vph_gt : c0_sq < sq v_ph := by
    rw [h_vph_eq]
    have h_q_pos : (0 : F) < w_p_sq / sq k := div_pos hwp hk2_pos
    have h_lt := OrderedField.add_lt_add_left h_q_pos c0_sq
    rw [add_zero] at h_lt
    exact h_lt
  have h_vg_pos : (0 : F) < v_g := div_pos (OrderedField.mul_pos hc0 hk) hw
  have h_vg_lt : sq v_g < c0_sq := by
    apply m47_lt_of_mul_pos_right hw2_pos
    have h_lhs : sq v_g * sq w = sq c0_sq * sq k := by
      show sq ((c0_sq * k) / w) * sq w = sq c0_sq * sq k
      rw [m47_sq_div hw_nz, div_mul_cancel (sq (c0_sq * k)) hw2_nz]
      unfold sq
      exact mul_mul_mul_comm c0_sq k c0_sq k
    rw [h_lhs, h_disp, mul_add c0_sq w_p_sq (c0_sq * sq k)]
    have h_rhs_term : c0_sq * (c0_sq * sq k) = sq c0_sq * sq k := by
      unfold sq
      exact (mul_assoc c0_sq c0_sq (k * k)).symm
    rw [h_rhs_term, add_comm (c0_sq * w_p_sq) (sq c0_sq * sq k)]
    have h_cwp : (0 : F) < c0_sq * w_p_sq := OrderedField.mul_pos hc0 hwp
    have h_lt := OrderedField.add_lt_add_left h_cwp (sq c0_sq * sq k)
    rw [add_zero] at h_lt
    exact h_lt
  have h_prod : v_ph * v_g = c0_sq := by
    show (w / k) * ((c0_sq * k) / w) = c0_sq
    rw [m47_div_mul_div hk_nz hw_nz]
    apply eq_of_mul_right_cancel (mul_ne_zero hk_nz hw_nz)
    rw [div_mul_cancel _ (mul_ne_zero hk_nz hw_nz)]
    calc w * (c0_sq * k)
      _ = c0_sq * (w * k) := by
          rw [← mul_assoc w c0_sq k, mul_comm w c0_sq, mul_assoc c0_sq w k]
      _ = c0_sq * (k * w) := by rw [mul_comm w k]
  refine ⟨⟨h_vph_eq, h_vph_gt⟩, ⟨h_vg_pos, h_vg_lt⟩, h_prod, ?_⟩
  intro w2 k2 h_disp2 hk_sub_nz hk_add_nz
  rw [m47_div_mul_div hk_add_nz hk_sub_nz,
      m47_diff_of_squares w2 w,
      m47_diff_of_squares k2 k]
  have h_k2_diff_nz : sq k2 - sq k ≠ 0 := by
    rw [← m47_diff_of_squares k2 k]
    exact mul_ne_zero hk_add_nz hk_sub_nz
  apply eq_of_mul_right_cancel h_k2_diff_nz
  rw [div_mul_cancel (sq w2 - sq w) h_k2_diff_nz, h_disp2, h_disp]
  calc (w_p_sq + c0_sq * sq k2) - (w_p_sq + c0_sq * sq k)
    _ = (w_p_sq - w_p_sq) + (c0_sq * sq k2 - c0_sq * sq k) :=
        (sub_add_sub_comm w_p_sq w_p_sq (c0_sq * sq k2) (c0_sq * sq k)).symm
    _ = c0_sq * (sq k2 - sq k) := by
        rw [sub_self w_p_sq, zero_add, ← mul_sub c0_sq (sq k2) (sq k)]

end PlasmaLondonMeissnerAndRelativisticDispersionModule
