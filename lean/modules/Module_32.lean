/-! ## Module 32: Emergent Electrochemical Intercalation Batteries, Nernst-Gibbs Open-Circuit Potential, Butler-Volmer Reaction Overpotential Passivity, & Two-Battery State-of-Charge Equalization Bregman Mixing Loss -/

section ElectrochemicalBatteryAndBregmanMixingModule

variable {F : Type u} [OrderedField F]

private theorem m29_neg_lt_neg {a b : F} (h : a < b) : -b < -a := by
  apply lt_of_sub_pos
  have hid : (-a) - (-b) = b - a := by
    rw [sub_eq_add_neg (-a) (-b), neg_neg, add_comm (-a) b, ← sub_eq_add_neg]
  rw [hid]
  exact sub_pos_of_lt h

private theorem m29_add_lt_add {a b c d : F} (hab : a < b) (hcd : c < d) :
    a + c < b + d := by
  apply lt_of_sub_pos
  rw [← sub_add_sub_comm b a d c]
  exact add_pos (sub_pos_of_lt hab) (sub_pos_of_lt hcd)

private theorem m29_two_mul (x : F) : 2 * x = x + x := by
  show (1 + 1) * x = x + x
  rw [add_mul, one_mul]

private theorem m29_two_mul_two : (2 : F) * 2 = 4 := by
  show (1 + 1) * (1 + 1) = (1 + 1) + (1 + 1)
  rw [mul_add, add_mul, one_mul]

private theorem m29_diff_sq (a b : F) : (a - b) * (a + b) = sq a - sq b := by
  unfold sq
  calc (a - b) * (a + b)
    _ = (a - b) * a + (a - b) * b := mul_add (a - b) a b
    _ = (a * a - b * a) + (a * b - b * b) := by rw [sub_mul, sub_mul]
    _ = (a * a - a * b) + (a * b - b * b) := by rw [mul_comm b a]
    _ = a * a - b * b := sub_add_sub_cancel (a * a) (a * b) (b * b)

private theorem m29_quad_secant_nonneg (q0 q1 : F) :
    (0 : F) ≤ (sq q1 + q1 * q0) + sq q0 := by
  have h4_id : 4 * ((sq q1 + q1 * q0) + sq q0) = sq (2 * q1 + q0) + 3 * sq q0 := by
    unfold sq
    have h3 : (3 : F) = (1 + 1) + 1 := rfl
    have h4 : (4 : F) = (1 + 1) + (1 + 1) := rfl
    have h_two_q1 : (2 * q1) * (2 * q1) = 4 * (q1 * q1) := by
      calc (2 * q1) * (2 * q1)
        _ = (2 * 2) * (q1 * q1) := mul_mul_mul_comm 2 q1 2 q1
        _ = 4 * (q1 * q1) := by rw [m29_two_mul_two]
    have h_cross : (2 * q1) * q0 + q0 * (2 * q1) = 4 * (q1 * q0) := by
      have hc1 : (2 * q1) * q0 = 2 * (q1 * q0) := mul_assoc 2 q1 q0
      have hc2 : q0 * (2 * q1) = 2 * (q1 * q0) := by
        rw [mul_comm q0 (2 * q1), mul_assoc 2 q1 q0]
      rw [hc1, hc2, ← add_mul]
      rfl
    have h_q0_sum : (q0 * q0) + 3 * (q0 * q0) = 4 * (q0 * q0) := by
      calc (q0 * q0) + 3 * (q0 * q0)
        _ = 1 * (q0 * q0) + 3 * (q0 * q0) := by rw [one_mul]
        _ = (1 + 3) * (q0 * q0) := (add_mul 1 3 (q0 * q0)).symm
        _ = 4 * (q0 * q0) := by
            have h13 : (1 : F) + 3 = 4 := by
              rw [h3, h4, add_comm 1 ((1 + 1) + 1), add_assoc (1 + 1) 1 1]
            rw [h13]
    calc 4 * ((q1 * q1 + q1 * q0) + q0 * q0)
      _ = (4 * (q1 * q1) + 4 * (q1 * q0)) + 4 * (q0 * q0) := by rw [mul_add, mul_add]
      _ = (((2 * q1) * (2 * q1) + ((2 * q1) * q0 + q0 * (2 * q1))) + (q0 * q0)) + 3 * (q0 * q0) := by
          rw [← h_two_q1, ← h_cross, ← h_q0_sum, ← add_assoc]
      _ = (2 * q1 + q0) * (2 * q1 + q0) + 3 * (q0 * q0) := by
          have hexp : (2 * q1 + q0) * (2 * q1 + q0) =
              ((2 * q1) * (2 * q1) + ((2 * q1) * q0 + q0 * (2 * q1))) + (q0 * q0) := by
            rw [add_mul, mul_add, mul_add, ← add_assoc,
                add_assoc ((2 * q1) * (2 * q1)) ((2 * q1) * q0) (q0 * (2 * q1))]
          rw [hexp]
  have h_rhs_nn : (0 : F) ≤ sq (2 * q1 + q0) + 3 * sq q0 :=
    add_nonneg (sq_nonneg _) (mul_nonneg (le_of_lt three_pos) (sq_nonneg q0))
  rw [← h4_id] at h_rhs_nn
  have hm := mul_nonneg (le_of_lt (inv_pos four_pos)) h_rhs_nn
  rw [← mul_assoc (inv 4) 4 _, inv_mul_cancel four_ne_zero, one_mul] at hm
  exact hm

private theorem m29_quartic_bregman_sos (q qf : F) :
    (sq (sq q) - sq (sq qf)) - 4 * ((qf * sq qf) * (q - qf)) =
      sq (q - qf) * (sq (q + qf) + 2 * sq qf) := by
  have h_q4 : sq (sq q) - sq (sq qf) = (q - qf) * ((q + qf) * (sq q + sq qf)) := by
    calc sq (sq q) - sq (sq qf)
      _ = (sq q - sq qf) * (sq q + sq qf) := (m29_diff_sq (sq q) (sq qf)).symm
      _ = ((q - qf) * (q + qf)) * (sq q + sq qf) := by rw [m29_diff_sq q qf]
      _ = (q - qf) * ((q + qf) * (sq q + sq qf)) := mul_assoc (q - qf) (q + qf) _
  have h_4qf3 : 4 * ((qf * sq qf) * (q - qf)) = (q - qf) * ((2 * qf) * (2 * sq qf)) := by
    calc 4 * ((qf * sq qf) * (q - qf))
      _ = (q - qf) * (4 * (qf * sq qf)) := by
          rw [mul_comm (qf * sq qf) (q - qf), ← mul_assoc 4 (q - qf) _,
              mul_comm 4 (q - qf), mul_assoc (q - qf) 4 _]
      _ = (q - qf) * ((2 * 2) * (qf * sq qf)) := by rw [m29_two_mul_two]
      _ = (q - qf) * ((2 * qf) * (2 * sq qf)) := by rw [mul_mul_mul_comm 2 2 qf (sq qf)]
  have h_sum_sq : sq q + sq qf = (sq q - sq qf) + 2 * sq qf := by
    rw [m29_two_mul (sq qf), ← add_assoc (sq q - sq qf) (sq qf) (sq qf),
        sub_add_cancel (sq q) (sq qf)]
  have h_sub_2qf : (q + qf) - 2 * qf = q - qf := by
    rw [m29_two_mul qf, ← sub_add_sub_comm q qf qf qf, sub_self, add_zero]
  have h_cubic :
      (q + qf) * (sq q + sq qf) - (2 * qf) * (2 * sq qf) =
        (q - qf) * (sq (q + qf) + 2 * sq qf) := by
    calc (q + qf) * (sq q + sq qf) - (2 * qf) * (2 * sq qf)
      _ = ((q + qf) * (sq q - sq qf) + (q + qf) * (2 * sq qf)) - (2 * qf) * (2 * sq qf) := by
          rw [h_sum_sq, mul_add (q + qf) (sq q - sq qf) (2 * sq qf)]
      _ = (q + qf) * (sq q - sq qf) + ((q + qf) * (2 * sq qf) - (2 * qf) * (2 * sq qf)) := by
          rw [sub_eq_add_neg, add_assoc, ← sub_eq_add_neg]
      _ = (q - qf) * sq (q + qf) + (q - qf) * (2 * sq qf) := by
          have h1 : (q + qf) * (sq q - sq qf) = (q - qf) * sq (q + qf) := by
            rw [← m29_diff_sq q qf, mul_comm (q + qf) ((q - qf) * (q + qf)),
                mul_assoc (q - qf) (q + qf) (q + qf)]
            rfl
          have h2 : (q + qf) * (2 * sq qf) - (2 * qf) * (2 * sq qf) = (q - qf) * (2 * sq qf) := by
            rw [← sub_mul (q + qf) (2 * qf) (2 * sq qf), h_sub_2qf]
          rw [h1, h2]
      _ = (q - qf) * (sq (q + qf) + 2 * sq qf) := (mul_add _ _ _).symm
  rw [h_q4, h_4qf3, ← mul_sub (q - qf), h_cubic, ← mul_assoc (q - qf) (q - qf)]
  rfl

private theorem m29_finSum_telescope_fwd : ∀ (K : Nat) (f : Nat → F),
    finSum K (fun k => f (k.val + 1) - f k.val) = f K - f 0
  | 0, f => (sub_self (f 0)).symm
  | n + 1, f => by
    show finSum n (fun k => f ((castSuccFin k).val + 1) - f (castSuccFin k).val) +
           (f ((lastFin n).val + 1) - f (lastFin n).val) = f (n + 1) - f 0
    have h_head :
        finSum n (fun k => f ((castSuccFin k).val + 1) - f (castSuccFin k).val) =
        finSum n (fun k => f (k.val + 1) - f k.val) := rfl
    rw [h_head, m29_finSum_telescope_fwd n f, add_comm]
    exact sub_add_sub_cancel (f (n + 1)) (f n) (f 0)

private theorem m29_maxF_pos_neg_decomp [DecidableRel (fun a b : F => a < b)] (w : F) :
    maxF w 0 - maxF (-w) 0 = w := by
  unfold maxF
  cases OrderedField.lt_trichotomy w 0 with
  | inl hlt =>
    have h_nw_pos : (0 : F) < -w := neg_pos_of_neg hlt
    have h_not_nw_lt : ¬ (-w < 0) := hyst_not_lt_iff_le.mpr (le_of_lt h_nw_pos)
    rw [if_pos hlt, if_neg h_not_nw_lt, sub_eq_add_neg, zero_add, neg_neg]
  | inr hrest =>
    cases hrest with
    | inl heq =>
      rw [heq, neg_zero, sub_self]
    | inr hgt =>
      have h_not_w_lt : ¬ (w < 0) := hyst_not_lt_iff_le.mpr (le_of_lt hgt)
      have h_nw_lt : -w < 0 := by
        have hn := m29_neg_lt_neg hgt
        rw [neg_zero] at hn
        exact hn
      rw [if_neg h_not_w_lt, if_pos h_nw_lt, sub_zero]

/-! ### 32.1 Butler-Volmer Interfacial Reaction Overpotential Kinetics -/

/-- Operational experimental definition of a current-driven electrochemical reaction overpotential
    `eta_BV(i)`:
    1. Detailed-balance exchange equilibrium: zero overpotential at zero net reaction current (`eta_BV 0 = 0`),
    2. Strict monotonicity of activation overpotential with reaction current (`i1 < i2 → eta_BV i1 < eta_BV i2`). -/
structure IsButlerVolmerOverpotential (eta_BV : F → F) : Prop where
  zero_current : eta_BV 0 = 0
  strict_mono  : ∀ i1 i2 : F, i1 < i2 → eta_BV i1 < eta_BV i2

/-- Asymmetric **Butler-Volmer anodic-minus-cathodic reaction current**:
    `i_BV(η) = I_0 · (exp(α_a · η) - exp(-α_c · η))`,
    built directly from operational Boltzmann activation laws (`BoltzmannExpLaw exp`). -/
def butlerVolmerCurrent (I_0 alpha_a alpha_c : F) (exp : F → F) (eta : F) : F :=
  I_0 * (exp (alpha_a * eta) - exp (-(alpha_c * eta)))

/-- Symmetric single-electron-barrier (`α_a = α_c = α`) hyperbolic-sine Butler-Volmer law:
    `i_BV,sym(η) = I_0 · (exp(α · η) - exp(-α · η)) = 2 I_0 sinh(α η)`. -/
def symmetricSinhBVCurrent (I_0 alpha : F) (exp : F → F) (eta : F) : F :=
  I_0 * (exp (alpha * eta) - exp (-(alpha * eta)))

/-- **Theorem 32.1 (`overpotential_law_strict_pos_heat`)**:
    Any current-driven overpotential law `IsButlerVolmerOverpotential eta_BV` strictly dissipates
    positive interfacial reaction heat `0 < eta_BV i * i` for every non-zero current `i ≠ 0`. -/
theorem overpotential_law_strict_pos_heat {eta_BV : F → F}
    (hbv : IsButlerVolmerOverpotential eta_BV) {i : F} (hi : i ≠ 0) :
    (0 : F) < eta_BV i * i := by
  have hd : IsDriftDiffusionDiode eta_BV := ⟨hbv.zero_current, hbv.strict_mono⟩
  rw [mul_comm]
  exact diode_strict_pos_power hd hi

/-- **Theorem 32.2 (`overpotential_law_nonneg_heat`)**:
    For every reaction current `i : F`, `0 ≤ eta_BV i * i`. -/
theorem overpotential_law_nonneg_heat {eta_BV : F → F}
    (hbv : IsButlerVolmerOverpotential eta_BV) (i : F) :
    (0 : F) ≤ eta_BV i * i := by
  have hd : IsDriftDiffusionDiode eta_BV := ⟨hbv.zero_current, hbv.strict_mono⟩
  rw [mul_comm]
  exact diode_nonneg_power hd i

/-- **Theorem 32.3 (`butler_volmer_is_drift_diffusion_diode`)**:
    For exchange current `0 < I_0` and anodic/cathodic charge-transfer coefficients
    `0 < alpha_a`, `0 < alpha_c`, the asymmetric Butler-Volmer current law
    `butlerVolmerCurrent I_0 alpha_a alpha_c exp` satisfies `IsDriftDiffusionDiode`
    (detailed-balance zero current at `η = 0` and strict monotonicity across ALL anodic and
    cathodic overpotentials). -/
theorem butler_volmer_is_drift_diffusion_diode {I_0 alpha_a alpha_c : F} {exp : F → F}
    (hI0 : (0 : F) < I_0) (haa : (0 : F) < alpha_a) (hac : (0 : F) < alpha_c)
    (hexp : BoltzmannExpLaw exp) :
    IsDriftDiffusionDiode (butlerVolmerCurrent I_0 alpha_a alpha_c exp) := by
  refine ⟨?_, ?_⟩
  · unfold butlerVolmerCurrent
    rw [mul_zero, mul_zero, neg_zero, hexp.exp_zero, sub_self, mul_zero]
  · intro eta1 eta2 hlt
    unfold butlerVolmerCurrent
    have h_anod_arg : alpha_a * eta1 < alpha_a * eta2 := mul_lt_mul_of_pos_left hlt haa
    have h_anod_exp : exp (alpha_a * eta1) < exp (alpha_a * eta2) :=
      hexp.strict_mono _ _ h_anod_arg
    have h_cath_arg : -(alpha_c * eta2) < -(alpha_c * eta1) :=
      m29_neg_lt_neg (mul_lt_mul_of_pos_left hlt hac)
    have h_cath_exp : exp (-(alpha_c * eta2)) < exp (-(alpha_c * eta1)) :=
      hexp.strict_mono _ _ h_cath_arg
    have h_neg_cath : -(exp (-(alpha_c * eta1))) < -(exp (-(alpha_c * eta2))) :=
      m29_neg_lt_neg h_cath_exp
    have h_diff :
        exp (alpha_a * eta1) - exp (-(alpha_c * eta1)) <
          exp (alpha_a * eta2) - exp (-(alpha_c * eta2)) := by
      rw [sub_eq_add_neg, sub_eq_add_neg]
      exact m29_add_lt_add h_anod_exp h_neg_cath
    exact mul_lt_mul_of_pos_left h_diff hI0

/-- **Theorem 32.4 (`butler_volmer_strict_pos_overpotential_heat`)**:
    Asymmetric Butler-Volmer electrode kinetics strictly dissipates positive interfacial reaction
    heat `0 < eta * butlerVolmerCurrent I_0 alpha_a alpha_c exp eta` for every non-zero anodic
    OR cathodic overpotential `eta ≠ 0`! -/
theorem butler_volmer_strict_pos_overpotential_heat {I_0 alpha_a alpha_c : F} {exp : F → F}
    (hI0 : (0 : F) < I_0) (haa : (0 : F) < alpha_a) (hac : (0 : F) < alpha_c)
    (hexp : BoltzmannExpLaw exp) {eta : F} (heta : eta ≠ 0) :
    (0 : F) < eta * butlerVolmerCurrent I_0 alpha_a alpha_c exp eta :=
  diode_strict_pos_power (butler_volmer_is_drift_diffusion_diode hI0 haa hac hexp) heta

/-- **Theorem 32.5 (`butler_volmer_nonneg_overpotential_heat`)**:
    For all overpotentials `eta : F`, `0 ≤ eta * butlerVolmerCurrent I_0 alpha_a alpha_c exp eta`. -/
theorem butler_volmer_nonneg_overpotential_heat {I_0 alpha_a alpha_c : F} {exp : F → F}
    (hI0 : (0 : F) < I_0) (haa : (0 : F) < alpha_a) (hac : (0 : F) < alpha_c)
    (hexp : BoltzmannExpLaw exp) (eta : F) :
    (0 : F) ≤ eta * butlerVolmerCurrent I_0 alpha_a alpha_c exp eta :=
  diode_nonneg_power (butler_volmer_is_drift_diffusion_diode hI0 haa hac hexp) eta

/-- **Theorem 32.6 (`butler_volmer_anodic_cathodic_reciprocity`)**:
    Reversing overpotential polarity swaps anodic and cathodic transfer coefficients and negates
    net Faradaic current (`i_BV(I_0, α_a, α_c; -η) = - i_BV(I_0, α_c, α_a; η)`) purely algebraically
    without assuming `exp(x + y) = exp(x) exp(y)`. -/
theorem butler_volmer_anodic_cathodic_reciprocity
    (I_0 alpha_a alpha_c : F) (exp : F → F) (eta : F) :
    butlerVolmerCurrent I_0 alpha_a alpha_c exp (-eta) =
      -(butlerVolmerCurrent I_0 alpha_c alpha_a exp eta) := by
  unfold butlerVolmerCurrent
  rw [mul_neg alpha_a eta, mul_neg alpha_c eta, neg_neg, ← neg_sub, mul_neg]

/-- **Theorem 32.7 (`symmetric_sinh_bv_is_butler_volmer`)**:
    The symmetric hyperbolic-sine Butler-Volmer law (`α_a = α_c = α > 0`) coincides with
    `butlerVolmerCurrent I_0 alpha alpha exp`, satisfies both `IsDriftDiffusionDiode` and
    `IsButlerVolmerOverpotential`, is strictly odd (`i_sym(-η) = -i_sym(η)`), and strictly
    dissipates positive reaction heat for all `η ≠ 0`. -/
theorem symmetric_sinh_bv_is_butler_volmer {I_0 alpha : F} {exp : F → F}
    (hI0 : (0 : F) < I_0) (ha : (0 : F) < alpha) (hexp : BoltzmannExpLaw exp) :
    (∀ eta : F, symmetricSinhBVCurrent I_0 alpha exp eta =
      butlerVolmerCurrent I_0 alpha alpha exp eta) ∧
    IsDriftDiffusionDiode (symmetricSinhBVCurrent I_0 alpha exp) ∧
    IsButlerVolmerOverpotential (symmetricSinhBVCurrent I_0 alpha exp) ∧
    (∀ eta : F, symmetricSinhBVCurrent I_0 alpha exp (-eta) =
      -(symmetricSinhBVCurrent I_0 alpha exp eta)) ∧
    (∀ eta : F, eta ≠ 0 → (0 : F) < eta * symmetricSinhBVCurrent I_0 alpha exp eta) := by
  have hd : IsDriftDiffusionDiode (symmetricSinhBVCurrent I_0 alpha exp) :=
    butler_volmer_is_drift_diffusion_diode hI0 ha ha hexp
  refine ⟨fun _ => rfl, hd, ⟨hd.zero_bias, hd.strict_mono⟩, ?_, ?_⟩
  · intro eta
    exact butler_volmer_anodic_cathodic_reciprocity I_0 alpha alpha exp eta
  · intro eta heta
    exact diode_strict_pos_power hd heta

/-! ### 32.2 Nernst-Gibbs Intercalation Cell & Round-Trip Charge/Discharge Hysteresis Loss -/

/-- Operational thermodynamic discrete-gradient law for an electrochemical intercalation electrode
    with open-circuit Nernst chemical potential `mu_ocv(q)`, stored chemical Gibbs free energy
    `G_chem(q)`, and division-free secant chemical potential `mu_sec(q0, q1)`:
    1. Equilibrium consistency: `mu_sec q q = mu_ocv q`,
    2. Strict thermodynamic stability / monotonicity: `q1 < q2 → mu_ocv q1 < mu_ocv q2`,
    3. Exact discrete Gibbs work identity: `(q1 - q0) * mu_sec q0 q1 = G_chem q1 - G_chem q0`. -/
structure IntercalationGibbsLaw (mu_ocv G_chem : F → F) (mu_sec : F → F → F) : Prop where
  diag_eq     : ∀ q : F, mu_sec q q = mu_ocv q
  strict_mono : ∀ q1 q2 : F, q1 < q2 → mu_ocv q1 < mu_ocv q2
  secant_eq   : ∀ q0 q1 : F, (q1 - q0) * mu_sec q0 q1 = G_chem q1 - G_chem q0

/-- Cubic intercalation open-circuit chemical potential around plateau voltage `E0`:
    `μ_ocv(q) = E0 + k1 · q + k3 · q³` (`0 < k1`, `0 ≤ k3`). -/
def muIntercalation (E0 k1 k3 q : F) : F :=
  E0 + k1 * q + k3 * (q * sq q)

/-- Exact polynomial (division-by-variable-free!) secant chemical potential `μ_sec(q0, q1)`:
    `μ_sec(q0, q1) = E0 + (k1 · (q1 + q0)) / 2 + ((k3 · (q1 + q0)) · (q1² + q0²)) / 4`. -/
def muSecIntercalation (E0 k1 k3 q0 q1 : F) : F :=
  E0 + (k1 * (q1 + q0)) / 2 + ((k3 * (q1 + q0)) * (sq q1 + sq q0)) / 4

/-- Stored chemical Gibbs free energy of intercalation:
    `G_chem(q) = E0 · q + (1/2) k1 · q² + (1/4) k3 · q⁴`. -/
def gIntercalation (E0 k1 k3 q : F) : F :=
  E0 * q + (k1 * sq q) / 2 + (k3 * sq (sq q)) / 4

private theorem m29_muIntercalation_diff_factor (E0 k1 k3 q0 q1 : F) :
    muIntercalation E0 k1 k3 q1 - muIntercalation E0 k1 k3 q0 =
      (q1 - q0) * (k1 + k3 * ((sq q1 + q1 * q0) + sq q0)) := by
  unfold muIntercalation sq
  have h_e0_cancel :
      ((E0 + k1 * q1) + k3 * (q1 * (q1 * q1))) - ((E0 + k1 * q0) + k3 * (q0 * (q0 * q0))) =
        (k1 * q1 - k1 * q0) + (k3 * (q1 * (q1 * q1)) - k3 * (q0 * (q0 * q0))) := by
    rw [← sub_add_sub_comm (E0 + k1 * q1) (E0 + k1 * q0),
        ← sub_add_sub_comm E0 E0 (k1 * q1) (k1 * q0), sub_self, zero_add]
  have h_cube : q1 * (q1 * q1) - q0 * (q0 * q0) =
      (q1 - q0) * ((q1 * q1 + q1 * q0) + q0 * q0) := by
    calc q1 * (q1 * q1) - q0 * (q0 * q0)
      _ = ((q1 * (q1 * q1) - q0 * (q1 * q1)) + (q1 * (q1 * q0) - q0 * (q1 * q0))) +
          (q1 * (q0 * q0) - q0 * (q0 * q0)) := by
          have m1 : q0 * (q1 * q1) = q1 * (q1 * q0) := by
            rw [← mul_assoc q0 q1 q1, mul_comm q0 q1, mul_assoc q1 q0 q1, mul_comm q0 q1]
          have m2 : q0 * (q1 * q0) = q1 * (q0 * q0) := by
            rw [← mul_assoc q0 q1 q0, mul_comm q0 q1, mul_assoc q1 q0 q0]
          rw [m1, m2, sub_add_sub_cancel, sub_add_sub_cancel]
      _ = ((q1 - q0) * (q1 * q1) + (q1 - q0) * (q1 * q0)) + (q1 - q0) * (q0 * q0) := by
          rw [← sub_mul, ← sub_mul, ← sub_mul]
      _ = (q1 - q0) * ((q1 * q1 + q1 * q0) + q0 * q0) := by rw [← mul_add, ← mul_add]
  rw [h_e0_cancel, ← mul_sub k1 q1 q0, ← mul_sub k3, h_cube,
      mul_comm k1 (q1 - q0), ← mul_assoc k3 (q1 - q0) _,
      mul_comm k3 (q1 - q0), mul_assoc (q1 - q0) k3 _, ← mul_add (q1 - q0)]

/-- **Theorem 32.8 (`muIntercalation_strict_mono`)**:
    For any Nernst plateau `E0 : F`, linear slope `0 < k1`, and cubic phase-steepening `0 ≤ k3`,
    `muIntercalation E0 k1 k3` is strictly increasing with intercalated charge `q`. -/
theorem muIntercalation_strict_mono (E0 : F) {k1 k3 : F}
    (hk1 : (0 : F) < k1) (hk3 : (0 : F) ≤ k3) :
    ∀ q1 q2 : F, q1 < q2 → muIntercalation E0 k1 k3 q1 < muIntercalation E0 k1 k3 q2 := by
  intro q1 q2 hlt
  apply lt_of_sub_pos
  rw [m29_muIntercalation_diff_factor]
  have h_fac_pos : (0 : F) < k1 + k3 * ((sq q2 + q2 * q1) + sq q1) :=
    add_pos_of_pos_of_nonneg hk1 (mul_nonneg hk3 (m29_quad_secant_nonneg q1 q2))
  exact OrderedField.mul_pos (sub_pos_of_lt hlt) h_fac_pos

/-- **Theorem 32.9 (`cubic_intercalation_satisfies_gibbs_law`)**:
    `muIntercalation`, `gIntercalation`, and `muSecIntercalation` satisfy `IntercalationGibbsLaw`
    exactly with zero division-by-variable singularity. -/
theorem cubic_intercalation_satisfies_gibbs_law (E0 : F) {k1 k3 : F}
    (hk1 : (0 : F) < k1) (hk3 : (0 : F) ≤ k3) :
    IntercalationGibbsLaw
      (muIntercalation E0 k1 k3)
      (gIntercalation E0 k1 k3)
      (muSecIntercalation E0 k1 k3) := by
  refine ⟨?_, muIntercalation_strict_mono E0 hk1 hk3, ?_⟩
  · intro q
    unfold muSecIntercalation muIntercalation
    have h_t1 : (k1 * (q + q)) / 2 = k1 * q := by
      rw [← m29_two_mul q, ← mul_assoc k1 2 q, mul_comm k1 2, mul_assoc 2 k1 q,
          mul_comm 2 (k1 * q), mul_div_cancel_right _ two_ne_zero]
    have h_t2 : ((k3 * (q + q)) * (sq q + sq q)) / 4 = k3 * (q * sq q) := by
      apply eq_of_mul_right_cancel four_ne_zero
      rw [div_mul_cancel _ four_ne_zero, ← m29_two_mul q, ← m29_two_mul (sq q)]
      calc (k3 * (2 * q)) * (2 * sq q)
        _ = (k3 * q) * ((2 * 2) * sq q) := by
            rw [mul_comm 2 q, ← mul_assoc k3 q 2, mul_assoc (k3 * q) 2 (2 * sq q),
                ← mul_assoc 2 2 (sq q)]
        _ = (k3 * (q * sq q)) * 4 := by
            rw [m29_two_mul_two, mul_comm 4 (sq q), ← mul_assoc (k3 * q) (sq q) 4,
                mul_assoc k3 q (sq q)]
    rw [h_t1, h_t2]
  · intro q0 q1
    unfold muSecIntercalation gIntercalation
    apply eq_of_mul_right_cancel four_ne_zero
    have h_half4 : ∀ X : F, (X / 2) * 4 = X * 2 := by
      intro X
      rw [← m29_two_mul_two, ← mul_assoc (X / 2) 2 2, div_mul_cancel X two_ne_zero]
    have h_diff4 : (q1 - q0) * ((q1 + q0) * (sq q1 + sq q0)) = sq (sq q1) - sq (sq q0) := by
      calc (q1 - q0) * ((q1 + q0) * (sq q1 + sq q0))
        _ = ((q1 - q0) * (q1 + q0)) * (sq q1 + sq q0) := (mul_assoc _ _ _).symm
        _ = (sq q1 - sq q0) * (sq q1 + sq q0) := by rw [m29_diff_sq q1 q0]
        _ = sq (sq q1) - sq (sq q0) := m29_diff_sq (sq q1) (sq q0)
    have h_lhs :
        ((q1 - q0) * (E0 + (k1 * (q1 + q0)) / 2 + ((k3 * (q1 + q0)) * (sq q1 + sq q0)) / 4)) * 4 =
          ((E0 * (q1 - q0)) * 4 + (k1 * (sq q1 - sq q0)) * 2) + k3 * (sq (sq q1) - sq (sq q0)) := by
      have p1 : ((q1 - q0) * E0) * 4 = (E0 * (q1 - q0)) * 4 := by rw [mul_comm (q1 - q0) E0]
      have p2 : ((q1 - q0) * ((k1 * (q1 + q0)) / 2)) * 4 = (k1 * (sq q1 - sq q0)) * 2 := by
        calc ((q1 - q0) * ((k1 * (q1 + q0)) / 2)) * 4
          _ = (q1 - q0) * (((k1 * (q1 + q0)) / 2) * 4) := mul_assoc _ _ 4
          _ = (q1 - q0) * ((k1 * (q1 + q0)) * 2) := by rw [h_half4]
          _ = ((q1 - q0) * (k1 * (q1 + q0))) * 2 := (mul_assoc _ _ 2).symm
          _ = (k1 * ((q1 - q0) * (q1 + q0))) * 2 := by
              rw [← mul_assoc (q1 - q0) k1 (q1 + q0), mul_comm (q1 - q0) k1,
                  mul_assoc k1 (q1 - q0) (q1 + q0)]
          _ = (k1 * (sq q1 - sq q0)) * 2 := by rw [m29_diff_sq q1 q0]
      have p3 : ((q1 - q0) * (((k3 * (q1 + q0)) * (sq q1 + sq q0)) / 4)) * 4 =
          k3 * (sq (sq q1) - sq (sq q0)) := by
        calc ((q1 - q0) * (((k3 * (q1 + q0)) * (sq q1 + sq q0)) / 4)) * 4
          _ = (q1 - q0) * ((((k3 * (q1 + q0)) * (sq q1 + sq q0)) / 4) * 4) := mul_assoc _ _ 4
          _ = (q1 - q0) * (k3 * ((q1 + q0) * (sq q1 + sq q0))) := by
              rw [div_mul_cancel _ four_ne_zero, mul_assoc k3 (q1 + q0) (sq q1 + sq q0)]
          _ = k3 * ((q1 - q0) * ((q1 + q0) * (sq q1 + sq q0))) := by
              rw [← mul_assoc (q1 - q0) k3 _, mul_comm (q1 - q0) k3, mul_assoc k3 (q1 - q0) _]
          _ = k3 * (sq (sq q1) - sq (sq q0)) := by rw [h_diff4]
      rw [mul_add (q1 - q0), mul_add (q1 - q0), add_mul, add_mul, p1, p2, p3]
    have h_rhs :
        (((E0 * q1 + (k1 * sq q1) / 2 + (k3 * sq (sq q1)) / 4) -
          (E0 * q0 + (k1 * sq q0) / 2 + (k3 * sq (sq q0)) / 4))) * 4 =
          ((E0 * (q1 - q0)) * 4 + (k1 * (sq q1 - sq q0)) * 2) + k3 * (sq (sq q1) - sq (sq q0)) := by
      rw [← sub_add_sub_comm (E0 * q1 + (k1 * sq q1) / 2) _ _ _,
          ← sub_add_sub_comm (E0 * q1) (E0 * q0) _ _,
          add_mul, add_mul, sub_mul, sub_mul, sub_mul,
          h_half4, h_half4, div_mul_cancel _ four_ne_zero, div_mul_cancel _ four_ne_zero,
          ← sub_mul (E0 * q1) (E0 * q0) 4, ← mul_sub E0 q1 q0,
          ← sub_mul (k1 * sq q1) (k1 * sq q0) 2, ← mul_sub k1 (sq q1) (sq q0),
          ← mul_sub k3 (sq (sq q1)) (sq (sq q0))]
    exact h_lhs.trans h_rhs.symm

/-- **Theorem 32.10 (`emergent_battery_step_energy_balance`)**:
    Exact discrete First-Law energy balance for an intercalation battery step with Faraday
    charge continuity `q1 - q0 = dt * i_cell` and terminal voltage
    `v_term = mu_sec q0 q1 + R_el * i_cell + eta_BV`:
    stored chemical Gibbs energy increment plus electrolyte Joule heat and Butler-Volmer
    overpotential reaction heat equals terminal electrical work identically! -/
theorem emergent_battery_step_energy_balance
    {mu_ocv G_chem : F → F} {mu_sec : F → F → F}
    (h_gibbs : IntercalationGibbsLaw mu_ocv G_chem mu_sec)
    {q0 q1 dt i_cell R_el eta_BV v_term : F}
    (h_faraday : q1 - q0 = dt * i_cell)
    (h_vterm : v_term = mu_sec q0 q1 + R_el * i_cell + eta_BV) :
    (G_chem q1 - G_chem q0) + dt * (R_el * sq i_cell + eta_BV * i_cell) =
      dt * (v_term * i_cell) := by
  calc (G_chem q1 - G_chem q0) + dt * (R_el * sq i_cell + eta_BV * i_cell)
    _ = (q1 - q0) * mu_sec q0 q1 + dt * (R_el * sq i_cell + eta_BV * i_cell) := by
        rw [← h_gibbs.secant_eq q0 q1]
    _ = dt * (mu_sec q0 q1 * i_cell) + dt * (R_el * sq i_cell + eta_BV * i_cell) := by
        rw [h_faraday, mul_assoc dt i_cell (mu_sec q0 q1), mul_comm i_cell (mu_sec q0 q1)]
    _ = dt * (mu_sec q0 q1 * i_cell + (R_el * sq i_cell + eta_BV * i_cell)) :=
        (mul_add dt _ _).symm
    _ = dt * (v_term * i_cell) := by
        have hv : v_term * i_cell =
            mu_sec q0 q1 * i_cell + (R_el * sq i_cell + eta_BV * i_cell) := by
          unfold sq
          rw [h_vterm, add_mul, add_mul, add_assoc, mul_assoc R_el i_cell i_cell]
        rw [hv]

/-- **Theorem 32.11 (`emergent_battery_step_first_and_second_law`)**:
    Combined Electrochemical Step First & Second Law:
    1. Exact First-Law work-Gibbs-heat balance:
       `(G_chem q1 - G_chem q0) + dt * (R_el * sq i_cell + eta_BV * i_cell) = dt * (v_term * i_cell)`,
    2. Second-Law passivity (`0 ≤ dt`, `0 ≤ R_el`, `0 ≤ eta_BV * i_cell`):
       step irreversible electrolyte + Butler-Volmer dissipation is non-negative, and strictly
       positive whenever `0 < dt`, `i_cell ≠ 0`, and `0 < R_el ∨ 0 < eta_BV * i_cell`. -/
theorem emergent_battery_step_first_and_second_law
    {mu_ocv G_chem : F → F} {mu_sec : F → F → F}
    (h_gibbs : IntercalationGibbsLaw mu_ocv G_chem mu_sec)
    {q0 q1 dt i_cell R_el eta_BV v_term : F}
    (h_faraday : q1 - q0 = dt * i_cell)
    (h_vterm : v_term = mu_sec q0 q1 + R_el * i_cell + eta_BV)
    (hdt : (0 : F) ≤ dt) (hR : (0 : F) ≤ R_el) (hbv : (0 : F) ≤ eta_BV * i_cell) :
    ((G_chem q1 - G_chem q0) + dt * (R_el * sq i_cell + eta_BV * i_cell) =
      dt * (v_term * i_cell)) ∧
    ((0 : F) ≤ dt * (R_el * sq i_cell + eta_BV * i_cell)) := by
  refine ⟨emergent_battery_step_energy_balance h_gibbs h_faraday h_vterm, ?_⟩
  exact mul_nonneg hdt (add_nonneg (mul_nonneg hR (sq_nonneg i_cell)) hbv)

/-- **Theorem 32.12 (`emergent_battery_roundtrip_efficiency_loss`)**:
    Closed-Cycle Charge/Discharge Round-Trip Hysteresis Loss Theorem:
    Over ANY `K`-step electrochemical cycle returning to its initial State-of-Charge (`q K = q 0`)
    with `0 ≤ R_el`, `0 ≤ dt k`, passive Butler-Volmer kinetics (`0 ≤ eta_BV k * i_cell k` and
    `eta_BV k ≠ 0 → 0 < eta_BV k * i_cell k`), and at least one active step `k0 : Fin K` with
    `0 < dt k0`, `i_cell k0 ≠ 0`, and `0 < R_el ∨ eta_BV k0 ≠ 0`:
    1. Stored chemical Gibbs energy cancels around the cycle, so cumulative net electrical work
       equals cumulative electrolyte Joule + Butler-Volmer reaction heat identically, and
    2. Net electrical work lost to heat around the closed cycle is STRICTLY POSITIVE (`0 < W_cycle`)! -/
theorem emergent_battery_roundtrip_efficiency_loss
    {K : Nat} {mu_ocv G_chem : F → F} {mu_sec : F → F → F}
    (h_gibbs : IntercalationGibbsLaw mu_ocv G_chem mu_sec)
    {q : Nat → F} {dt i_cell eta_BV v_term : Fin K → F} {R_el : F}
    (h_faraday : ∀ k : Fin K, q (k.val + 1) - q k.val = dt k * i_cell k)
    (h_vterm : ∀ k : Fin K,
      v_term k = mu_sec (q k.val) (q (k.val + 1)) + R_el * i_cell k + eta_BV k)
    (h_closed : q K = q 0)
    (hR : (0 : F) ≤ R_el)
    (hdt : ∀ k : Fin K, (0 : F) ≤ dt k)
    (hbv_nn : ∀ k : Fin K, (0 : F) ≤ eta_BV k * i_cell k)
    (hbv_pos : ∀ k : Fin K, eta_BV k ≠ 0 → (0 : F) < eta_BV k * i_cell k)
    (k0 : Fin K) (hdt0 : (0 : F) < dt k0) (hi0 : i_cell k0 ≠ 0)
    (h_active : (0 : F) < R_el ∨ eta_BV k0 ≠ 0) :
    let Q_loss := finSum K (fun k => dt k * (R_el * sq (i_cell k) + eta_BV k * i_cell k))
    let W_net  := finSum K (fun k => dt k * (v_term k * i_cell k))
    W_net = Q_loss ∧ (0 : F) < W_net := by
  intro Q_loss W_net
  have h_sum_eq :
      finSum K (fun k => G_chem (q (k.val + 1)) - G_chem (q k.val)) + Q_loss = W_net := by
    show finSum K (fun k => G_chem (q (k.val + 1)) - G_chem (q k.val)) +
           finSum K (fun k => dt k * (R_el * sq (i_cell k) + eta_BV k * i_cell k)) =
         finSum K (fun k => dt k * (v_term k * i_cell k))
    rw [← finSum_add]
    exact finSum_congr (fun k =>
      emergent_battery_step_energy_balance h_gibbs (h_faraday k) (h_vterm k))
  have h_tele :
      finSum K (fun k => G_chem (q (k.val + 1)) - G_chem (q k.val)) = 0 := by
    rw [m29_finSum_telescope_fwd K (fun n => G_chem (q n)), h_closed, sub_self]
  have h_w_eq_q : W_net = Q_loss := by
    rw [h_tele, zero_add] at h_sum_eq
    exact h_sum_eq.symm
  have h_term_nn : ∀ k : Fin K,
      (0 : F) ≤ dt k * (R_el * sq (i_cell k) + eta_BV k * i_cell k) :=
    fun k => mul_nonneg (hdt k)
      (add_nonneg (mul_nonneg hR (sq_nonneg (i_cell k))) (hbv_nn k))
  have h_k0_pos :
      (0 : F) < dt k0 * (R_el * sq (i_cell k0) + eta_BV k0 * i_cell k0) := by
    have h_inner_pos : (0 : F) < R_el * sq (i_cell k0) + eta_BV k0 * i_cell k0 := by
      cases h_active with
      | inl hR_pos =>
        exact add_pos_of_pos_of_nonneg
          (OrderedField.mul_pos hR_pos (sq_pos_of_ne_zero hi0))
          (hbv_nn k0)
      | inr heta_ne =>
        exact add_pos_of_nonneg_of_pos
          (mul_nonneg hR (sq_nonneg (i_cell k0)))
          (hbv_pos k0 heta_ne)
    exact OrderedField.mul_pos hdt0 h_inner_pos
  have h_q_pos : (0 : F) < Q_loss :=
    finSum_pos_of_pos_at K _ h_term_nn k0 h_k0_pos
  exact ⟨h_w_eq_q, h_w_eq_q.symm ▸ h_q_pos⟩

/-- **Theorem 32.13 (`emergent_battery_roundtrip_work_in_gt_work_out`)**:
    Splitting closed-cycle electrical work into charging work input
    `W_in = ∑_k max(dt_k · v_k · i_k, 0) ≥ 0` and discharging work recovered
    `W_out = ∑_k max(-(dt_k · v_k · i_k), 0) ≥ 0` proves that over any active closed SoC cycle,
    charging electrical work input exceeds recovered discharging work by strictly positive
    overpotential + electrolyte heat (`W_in - W_out = Q_loss > 0`, hence `W_out < W_in`)! -/
theorem emergent_battery_roundtrip_work_in_gt_work_out
    [DecidableRel (fun a b : F => a < b)]
    {K : Nat} {mu_ocv G_chem : F → F} {mu_sec : F → F → F}
    (h_gibbs : IntercalationGibbsLaw mu_ocv G_chem mu_sec)
    {q : Nat → F} {dt i_cell eta_BV v_term : Fin K → F} {R_el : F}
    (h_faraday : ∀ k : Fin K, q (k.val + 1) - q k.val = dt k * i_cell k)
    (h_vterm : ∀ k : Fin K,
      v_term k = mu_sec (q k.val) (q (k.val + 1)) + R_el * i_cell k + eta_BV k)
    (h_closed : q K = q 0)
    (hR : (0 : F) ≤ R_el)
    (hdt : ∀ k : Fin K, (0 : F) ≤ dt k)
    (hbv_nn : ∀ k : Fin K, (0 : F) ≤ eta_BV k * i_cell k)
    (hbv_pos : ∀ k : Fin K, eta_BV k ≠ 0 → (0 : F) < eta_BV k * i_cell k)
    (k0 : Fin K) (hdt0 : (0 : F) < dt k0) (hi0 : i_cell k0 ≠ 0)
    (h_active : (0 : F) < R_el ∨ eta_BV k0 ≠ 0) :
    let W_in   := finSum K (fun k => maxF (dt k * (v_term k * i_cell k)) 0)
    let W_out  := finSum K (fun k => maxF (-(dt k * (v_term k * i_cell k))) 0)
    let Q_loss := finSum K (fun k => dt k * (R_el * sq (i_cell k) + eta_BV k * i_cell k))
    W_in - W_out = Q_loss ∧ W_out < W_in := by
  intro W_in W_out Q_loss
  have h_rt := emergent_battery_roundtrip_efficiency_loss
    h_gibbs h_faraday h_vterm h_closed hR hdt hbv_nn hbv_pos k0 hdt0 hi0 h_active
  have h_split :
      W_in - W_out = finSum K (fun k => dt k * (v_term k * i_cell k)) := by
    show finSum K (fun k => maxF (dt k * (v_term k * i_cell k)) 0) -
           finSum K (fun k => maxF (-(dt k * (v_term k * i_cell k))) 0) =
         finSum K (fun k => dt k * (v_term k * i_cell k))
    rw [← finSum_sub]
    exact finSum_congr (fun k => m29_maxF_pos_neg_decomp (dt k * (v_term k * i_cell k)))
  have h_diff_eq : W_in - W_out = Q_loss := h_split.trans h_rt.1
  have h_pos : (0 : F) < W_in - W_out := by
    rw [h_split]
    exact h_rt.2
  exact ⟨h_diff_eq, lt_of_sub_pos h_pos⟩

/-- **Theorem 32.14 (`emergent_battery_two_step_charge_discharge_hysteresis`)**:
    Axiom-Free Two-Step Charge (`q0 → q1`, `i_chg ≠ 0`) & Discharge (`q1 → q0`, load discharge
    current `i_dis`, cell current `-i_dis`) Round-Trip Voltage Hysteresis Theorem:
    Electrical energy `W_chg = dt_chg * (v_chg * i_chg)` supplied during charging exceeds
    electrical energy `W_dis = dt_dis * (v_dis * i_dis)` recovered during discharging by exact
    two-leg electrolyte + Butler-Volmer overpotential heat (`W_dis < W_chg`)! -/
theorem emergent_battery_two_step_charge_discharge_hysteresis
    {mu_ocv G_chem : F → F} {mu_sec : F → F → F}
    (h_gibbs : IntercalationGibbsLaw mu_ocv G_chem mu_sec)
    {q0 q1 dt_chg i_chg eta_chg v_chg dt_dis i_dis eta_dis v_dis R_el : F}
    (h_far_chg : q1 - q0 = dt_chg * i_chg)
    (h_far_dis : q0 - q1 = dt_dis * (-i_dis))
    (h_v_chg : v_chg = mu_sec q0 q1 + R_el * i_chg + eta_chg)
    (h_v_dis : v_dis = mu_sec q1 q0 + R_el * (-i_dis) + eta_dis)
    (hR : (0 : F) ≤ R_el)
    (hdt_chg : (0 : F) < dt_chg) (hdt_dis : (0 : F) ≤ dt_dis)
    (hi_chg : i_chg ≠ 0)
    (hbv_chg : (0 : F) ≤ eta_chg * i_chg)
    (hbv_dis : (0 : F) ≤ eta_dis * (-i_dis))
    (h_active : (0 : F) < R_el ∨ (0 : F) < eta_chg * i_chg) :
    let W_chg := dt_chg * (v_chg * i_chg)
    let W_dis := dt_dis * (v_dis * i_dis)
    let Q_tot := dt_chg * (R_el * sq i_chg + eta_chg * i_chg) +
                 dt_dis * (R_el * sq (-i_dis) + eta_dis * (-i_dis))
    W_chg - W_dis = Q_tot ∧ W_dis < W_chg := by
  intro W_chg W_dis Q_tot
  have h1 := emergent_battery_step_energy_balance h_gibbs h_far_chg h_v_chg
  have h2 := emergent_battery_step_energy_balance h_gibbs h_far_dis h_v_dis
  have h2_neg : dt_dis * (v_dis * (-i_dis)) = -W_dis := by
    unfold W_dis
    rw [mul_neg v_dis i_dis, mul_neg]
  rw [h2_neg] at h2
  have h_combine :
      W_chg - W_dis = Q_tot := by
    unfold W_chg Q_tot
    calc dt_chg * (v_chg * i_chg) - W_dis
      _ = ((G_chem q1 - G_chem q0) + dt_chg * (R_el * sq i_chg + eta_chg * i_chg)) +
          ((G_chem q0 - G_chem q1) + dt_dis * (R_el * sq (-i_dis) + eta_dis * (-i_dis))) := by
          rw [sub_eq_add_neg, ← h1, ← h2]
      _ = ((G_chem q1 - G_chem q0) + (G_chem q0 - G_chem q1)) +
          (dt_chg * (R_el * sq i_chg + eta_chg * i_chg) +
           dt_dis * (R_el * sq (-i_dis) + eta_dis * (-i_dis))) := add_add_add_comm _ _ _ _
      _ = dt_chg * (R_el * sq i_chg + eta_chg * i_chg) +
          dt_dis * (R_el * sq (-i_dis) + eta_dis * (-i_dis)) := by
          rw [sub_add_sub_cancel (G_chem q1) (G_chem q0) (G_chem q1), sub_self, zero_add]
  have h_qchg_pos : (0 : F) < dt_chg * (R_el * sq i_chg + eta_chg * i_chg) := by
    have h_in : (0 : F) < R_el * sq i_chg + eta_chg * i_chg := by
      cases h_active with
      | inl hR_pos =>
        exact add_pos_of_pos_of_nonneg
          (OrderedField.mul_pos hR_pos (sq_pos_of_ne_zero hi_chg))
          hbv_chg
      | inr hbv_pos =>
        exact add_pos_of_nonneg_of_pos (mul_nonneg hR (sq_nonneg i_chg)) hbv_pos
    exact OrderedField.mul_pos hdt_chg h_in
  have h_qdis_nn : (0 : F) ≤ dt_dis * (R_el * sq (-i_dis) + eta_dis * (-i_dis)) :=
    mul_nonneg hdt_dis (add_nonneg (mul_nonneg hR (sq_nonneg (-i_dis))) hbv_dis)
  have h_qtot_pos : (0 : F) < W_chg - W_dis := by
    rw [h_combine]
    exact add_pos_of_pos_of_nonneg h_qchg_pos h_qdis_nn
  exact ⟨h_combine, lt_of_sub_pos h_qtot_pos⟩

/-! ### 32.3 Two-Battery State-of-Charge (SoC) Equalization Chemical-Mixing Bregman Theorem -/

/-- Electrochemical Gibbs Bregman divergence of intercalation state `q` relative to reference
    state `qf`:
    `D_G(q ‖ qf) = (G_chem(q) - G_chem(qf)) - μ_ocv(qf) · (q - qf)`. -/
def bregmanIntercalation (E0 k1 k3 q qf : F) : F :=
  (gIntercalation E0 k1 k3 q - gIntercalation E0 k1 k3 qf) -
    muIntercalation E0 k1 k3 qf * (q - qf)

/-- **Theorem 32.15 (`bregmanIntercalation_plateau_invariance`)**:
    The constant Nernst open-circuit voltage plateau `E0` cancels IDENTICALLY out of the
    Gibbs Bregman divergence: `bregmanIntercalation E0 k1 k3 q qf = bregmanIntercalation 0 k1 k3 q qf`. -/
theorem bregmanIntercalation_plateau_invariance (E0 k1 k3 q qf : F) :
    bregmanIntercalation E0 k1 k3 q qf = bregmanIntercalation 0 k1 k3 q qf := by
  unfold bregmanIntercalation gIntercalation muIntercalation
  have h_g0 :
      0 * q + (k1 * sq q) / 2 + (k3 * sq (sq q)) / 4 =
        (k1 * sq q) / 2 + (k3 * sq (sq q)) / 4 := by
    rw [zero_mul, zero_add]
  have h_gf0 :
      0 * qf + (k1 * sq qf) / 2 + (k3 * sq (sq qf)) / 4 =
        (k1 * sq qf) / 2 + (k3 * sq (sq qf)) / 4 := by
    rw [zero_mul, zero_add]
  have h_mu0 :
      (0 + k1 * qf + k3 * (qf * sq qf)) = k1 * qf + k3 * (qf * sq qf) := by
    rw [zero_add]
  rw [h_g0, h_gf0, h_mu0,
      add_assoc (E0 * q) ((k1 * sq q) / 2) ((k3 * sq (sq q)) / 4),
      add_assoc (E0 * qf) ((k1 * sq qf) / 2) ((k3 * sq (sq qf)) / 4),
      add_assoc E0 (k1 * qf) (k3 * (qf * sq qf))]
  let Nq  := (k1 * sq q) / 2 + (k3 * sq (sq q)) / 4
  let Nqf := (k1 * sq qf) / 2 + (k3 * sq (sq qf)) / 4
  let Mqf := k1 * qf + k3 * (qf * sq qf)
  show ((E0 * q + Nq) - (E0 * qf + Nqf)) - (E0 + Mqf) * (q - qf) =
       (Nq - Nqf) - Mqf * (q - qf)
  have h_g_split : (E0 * q + Nq) - (E0 * qf + Nqf) = E0 * (q - qf) + (Nq - Nqf) := by
    rw [← sub_add_sub_comm (E0 * q) (E0 * qf) Nq Nqf, ← mul_sub E0 q qf]
  have h_m_split : (E0 + Mqf) * (q - qf) = E0 * (q - qf) + Mqf * (q - qf) :=
    add_mul E0 Mqf (q - qf)
  rw [h_g_split, h_m_split, ← sub_add_sub_comm (E0 * (q - qf)) (E0 * (q - qf)),
      sub_self, zero_add]

/-- **Theorem 32.16 (`bregmanIntercalation_four_mul_sos`)**:
    Exact polynomial sum-of-squares decomposition of the intercalation Gibbs Bregman divergence:
    `4 · D_G(q ‖ qf) = (2 k1)(q - qf)² + k3 (q - qf)² ((q + qf)² + 2 qf²)`. -/
theorem bregmanIntercalation_four_mul_sos (E0 k1 k3 q qf : F) :
    4 * bregmanIntercalation E0 k1 k3 q qf =
      (2 * k1) * sq (q - qf) + k3 * (sq (q - qf) * (sq (q + qf) + 2 * sq qf)) := by
  rw [bregmanIntercalation_plateau_invariance E0 k1 k3 q qf]
  unfold bregmanIntercalation gIntercalation muIntercalation
  rw [zero_mul, zero_mul, zero_add, zero_add, zero_add]
  have h_4half : ∀ X : F, 4 * (X / 2) = 2 * X := by
    intro X
    rw [mul_comm 4 (X / 2), ← m29_two_mul_two, ← mul_assoc (X / 2) 2 2,
        div_mul_cancel X two_ne_zero, mul_comm X 2]
  have h_4quart : ∀ X : F, 4 * (X / 4) = X := fun X => mul_div_cancel_left X four_ne_zero
  have h_k1_part :
      (2 * (k1 * sq q) - 2 * (k1 * sq qf)) - 4 * ((k1 * qf) * (q - qf)) =
        (2 * k1) * sq (q - qf) := by
    have p1 : 2 * (k1 * sq q) - 2 * (k1 * sq qf) = (2 * k1) * (sq q - sq qf) := by
      rw [← mul_assoc 2 k1 (sq q), ← mul_assoc 2 k1 (sq qf), ← mul_sub (2 * k1)]
    have p2 : 4 * ((k1 * qf) * (q - qf)) = (2 * k1) * ((2 * qf) * (q - qf)) := by
      calc 4 * ((k1 * qf) * (q - qf))
        _ = (4 * (k1 * qf)) * (q - qf) := (mul_assoc 4 (k1 * qf) (q - qf)).symm
        _ = ((2 * 2) * (k1 * qf)) * (q - qf) := by rw [m29_two_mul_two]
        _ = ((2 * k1) * (2 * qf)) * (q - qf) := by rw [mul_mul_mul_comm 2 2 k1 qf]
        _ = (2 * k1) * ((2 * qf) * (q - qf)) := mul_assoc (2 * k1) (2 * qf) (q - qf)
    have p3 : (sq q - sq qf) - (2 * qf) * (q - qf) = sq (q - qf) := by
      rw [← m29_diff_sq q qf, mul_comm (2 * qf) (q - qf), ← mul_sub (q - qf) (q + qf) (2 * qf)]
      have h_sub : (q + qf) - 2 * qf = q - qf := by
        rw [m29_two_mul qf, ← sub_add_sub_comm q qf qf qf, sub_self, add_zero]
      rw [h_sub]
      rfl
    rw [p1, p2, ← mul_sub (2 * k1), p3]
  have h_k3_part :
      (k3 * sq (sq q) - k3 * sq (sq qf)) - 4 * ((k3 * (qf * sq qf)) * (q - qf)) =
        k3 * (sq (q - qf) * (sq (q + qf) + 2 * sq qf)) := by
    have q1 : k3 * sq (sq q) - k3 * sq (sq qf) = k3 * (sq (sq q) - sq (sq qf)) :=
      (mul_sub k3 _ _).symm
    have q2 : 4 * ((k3 * (qf * sq qf)) * (q - qf)) = k3 * (4 * ((qf * sq qf) * (q - qf))) := by
      rw [mul_assoc k3 (qf * sq qf) (q - qf), ← mul_assoc 4 k3 _,
          mul_comm 4 k3, mul_assoc k3 4 _]
    rw [q1, q2, ← mul_sub k3, m29_quartic_bregman_sos q qf]
  rw [mul_sub 4, ← sub_add_sub_comm ((k1 * sq q) / 2) _ _ _, mul_add 4,
      mul_sub 4, mul_sub 4, h_4half, h_4half, h_4quart, h_4quart,
      add_mul (k1 * qf) _ (q - qf), mul_add 4,
      ← sub_add_sub_comm (2 * (k1 * sq q) - 2 * (k1 * sq qf)),
      h_k1_part, h_k3_part]

/-- **Theorem 32.17 (`bregmanIntercalation_pos`)**:
    Strict convexity of intercalation Gibbs free energy: for any `E0 : F`, `0 < k1`, `0 ≤ k3`,
    and distinct states of charge `q ≠ qf`, `0 < bregmanIntercalation E0 k1 k3 q qf`! -/
theorem bregmanIntercalation_pos (E0 : F) {k1 k3 : F}
    (hk1 : (0 : F) < k1) (hk3 : (0 : F) ≤ k3) {q qf : F} (hne : q ≠ qf) :
    (0 : F) < bregmanIntercalation E0 k1 k3 q qf := by
  have h_qne : q - qf ≠ 0 := fun h0 => hne (sub_eq_zero_iff.mp h0)
  have h_t1 : (0 : F) < (2 * k1) * sq (q - qf) :=
    OrderedField.mul_pos (OrderedField.mul_pos two_pos hk1) (sq_pos_of_ne_zero h_qne)
  have h_t2 : (0 : F) ≤ k3 * (sq (q - qf) * (sq (q + qf) + 2 * sq qf)) :=
    mul_nonneg hk3
      (mul_nonneg (sq_nonneg _)
        (add_nonneg (sq_nonneg (q + qf)) (mul_nonneg (le_of_lt two_pos) (sq_nonneg qf))))
  have h4_pos : (0 : F) < 4 * bregmanIntercalation E0 k1 k3 q qf := by
    rw [bregmanIntercalation_four_mul_sos]
    exact add_pos_of_pos_of_nonneg h_t1 h_t2
  have hm := OrderedField.mul_pos (inv_pos four_pos) h4_pos
  rw [← mul_assoc (inv 4) 4 _, inv_mul_cancel four_ne_zero, one_mul] at hm
  exact hm

/-- **Theorem 32.18 (`bregmanIntercalation_nonneg`)**:
    Non-negativity of `bregmanIntercalation E0 k1 k3 q qf` for all `q, qf : F` (`0 < k1, 0 ≤ k3`). -/
theorem bregmanIntercalation_nonneg (E0 : F) {k1 k3 : F}
    (hk1 : (0 : F) < k1) (hk3 : (0 : F) ≤ k3) (q qf : F) :
    (0 : F) ≤ bregmanIntercalation E0 k1 k3 q qf := by
  cases OrderedField.lt_trichotomy q qf with
  | inl hlt =>
    have hne : q ≠ qf := fun h => OrderedField.lt_irrefl qf (h ▸ hlt)
    exact le_of_lt (bregmanIntercalation_pos E0 hk1 hk3 hne)
  | inr hrest =>
    cases hrest with
    | inl heq =>
      unfold bregmanIntercalation
      rw [heq, sub_self, sub_self, mul_zero, sub_zero]
      exact le_refl 0
    | inr hgt =>
      exact le_of_lt (bregmanIntercalation_pos E0 hk1 hk3 (ne_of_gt hgt))

/-- **Theorem 32.19 (`emergent_two_battery_soc_equalization_bregman_gap`)**:
    Out-of-the-Blue Two-Battery State-of-Charge (SoC) Equalization Chemical-Mixing Theorem:
    When two identical nonlinear intercalation batteries (`E0 : F`, `0 < k1`, `0 ≤ k3`) initially
    at distinct states of charge `q1_0 ≠ q2_0` are connected in parallel without external sources
    (`q1_f + q2_f = q1_0 + q2_0`) and equilibrate to equal open-circuit chemical potential
    (`muIntercalation E0 k1 k3 q1_f = muIntercalation E0 k1 k3 q2_f`):
    1. Strict Nernst monotonicity forces equal final SoC:
       `q1_f = q2_f`, `q1_f = (q1_0 + q2_0) / 2`, and `q2_f = (q1_0 + q2_0) / 2`;
    2. The constant Nernst plateau `E0` cancels completely:
       `E0 * q1_0 + E0 * q2_0 = E0 * q_f + E0 * q_f`;
    3. The chemical Gibbs free-energy drop equals the sum of individual Gibbs Bregman divergences
       around `q_f = (q1_0 + q2_0) / 2`, BOTH divergences are strictly positive, and hence
       electrochemical SoC mixing strictly dissipates positive free energy (`ΔG_mix > 0`)
       independently of interconnect/electrolyte resistance! -/
theorem emergent_two_battery_soc_equalization_bregman_gap
    (E0 : F) {k1 k3 q1_0 q2_0 q1_f q2_f : F}
    (hk1 : (0 : F) < k1) (hk3 : (0 : F) ≤ k3)
    (h_distinct : q1_0 ≠ q2_0)
    (h_charge : q1_f + q2_f = q1_0 + q2_0)
    (h_ocv_eq : muIntercalation E0 k1 k3 q1_f = muIntercalation E0 k1 k3 q2_f) :
    let q_f := (q1_0 + q2_0) / 2
    (q1_f = q2_f ∧ q1_f = q_f ∧ q2_f = q_f) ∧
    (E0 * q1_0 + E0 * q2_0 = E0 * q_f + E0 * q_f) ∧
    ((gIntercalation E0 k1 k3 q1_0 + gIntercalation E0 k1 k3 q2_0) -
      (gIntercalation E0 k1 k3 q_f + gIntercalation E0 k1 k3 q_f) =
        bregmanIntercalation E0 k1 k3 q1_0 q_f + bregmanIntercalation E0 k1 k3 q2_0 q_f) ∧
    ((0 : F) < bregmanIntercalation E0 k1 k3 q1_0 q_f ∧
     (0 : F) < bregmanIntercalation E0 k1 k3 q2_0 q_f ∧
     (0 : F) < (gIntercalation E0 k1 k3 q1_0 + gIntercalation E0 k1 k3 q2_0) -
       (gIntercalation E0 k1 k3 q1_f + gIntercalation E0 k1 k3 q2_f)) := by
  intro q_f
  have h_q12_eq : q1_f = q2_f := by
    cases OrderedField.lt_trichotomy q1_f q2_f with
    | inl hlt =>
      have hmu := muIntercalation_strict_mono E0 hk1 hk3 q1_f q2_f hlt
      rw [h_ocv_eq] at hmu
      exact False.elim (OrderedField.lt_irrefl _ hmu)
    | inr hrest =>
      cases hrest with
      | inl heq => exact heq
      | inr hgt =>
        have hmu := muIntercalation_strict_mono E0 hk1 hk3 q2_f q1_f hgt
        rw [h_ocv_eq] at hmu
        exact False.elim (OrderedField.lt_irrefl _ hmu)
  have h_q1_eq_qf : q1_f = q_f := by
    unfold q_f
    apply (eq_div_iff_mul_eq two_ne_zero).mpr
    rw [m29_two_mul q1_f]
    calc q1_f + q1_f
      _ = q1_f + q2_f := by rw [h_q12_eq]
      _ = q1_0 + q2_0 := h_charge
  have h_q2_eq_qf : q2_f = q_f := h_q12_eq.symm.trans h_q1_eq_qf
  have h_qf_sum : q_f + q_f = q1_0 + q2_0 := by
    calc q_f + q_f
      _ = q1_f + q2_f := by rw [h_q1_eq_qf, h_q2_eq_qf]
      _ = q1_0 + q2_0 := h_charge
  have h_plateau_cancel : E0 * q1_0 + E0 * q2_0 = E0 * q_f + E0 * q_f := by
    rw [← mul_add E0 q1_0 q2_0, ← mul_add E0 q_f q_f, h_qf_sum]
  have h_qdiff_zero : (q1_0 - q_f) + (q2_0 - q_f) = 0 := by
    rw [sub_add_sub_comm q1_0 q_f q2_0 q_f, h_qf_sum, sub_self]
  have h_breg_decomp :
      (gIntercalation E0 k1 k3 q1_0 + gIntercalation E0 k1 k3 q2_0) -
        (gIntercalation E0 k1 k3 q_f + gIntercalation E0 k1 k3 q_f) =
        bregmanIntercalation E0 k1 k3 q1_0 q_f + bregmanIntercalation E0 k1 k3 q2_0 q_f := by
    unfold bregmanIntercalation
    let DG1 := gIntercalation E0 k1 k3 q1_0 - gIntercalation E0 k1 k3 q_f
    let DG2 := gIntercalation E0 k1 k3 q2_0 - gIntercalation E0 k1 k3 q_f
    let DQ1 := q1_0 - q_f
    let DQ2 := q2_0 - q_f
    let MU  := muIntercalation E0 k1 k3 q_f
    show (gIntercalation E0 k1 k3 q1_0 + gIntercalation E0 k1 k3 q2_0) -
           (gIntercalation E0 k1 k3 q_f + gIntercalation E0 k1 k3 q_f) =
         (DG1 - MU * DQ1) + (DG2 - MU * DQ2)
    calc (gIntercalation E0 k1 k3 q1_0 + gIntercalation E0 k1 k3 q2_0) -
           (gIntercalation E0 k1 k3 q_f + gIntercalation E0 k1 k3 q_f)
      _ = (DG1 + DG2) - 0 := by rw [sub_zero, ← sub_add_sub_comm]
      _ = (DG1 + DG2) - MU * (DQ1 + DQ2) := by rw [h_qdiff_zero, mul_zero]
      _ = (DG1 + DG2) - (MU * DQ1 + MU * DQ2) := by rw [mul_add MU DQ1 DQ2]
      _ = (DG1 - MU * DQ1) + (DG2 - MU * DQ2) :=
          (sub_add_sub_comm DG1 (MU * DQ1) DG2 (MU * DQ2)).symm
  have h_q10_ne_qf : q1_0 ≠ q_f := by
    intro heq1
    apply h_distinct
    apply add_left_cancel (a := q1_0)
    calc q1_0 + q1_0
      _ = q_f + q_f := by rw [heq1]
      _ = q1_0 + q2_0 := h_qf_sum
  have h_q20_ne_qf : q2_0 ≠ q_f := by
    intro heq2
    apply h_distinct
    apply add_right_cancel (c := q2_0)
    calc q1_0 + q2_0
      _ = q_f + q_f := h_qf_sum.symm
      _ = q2_0 + q2_0 := by rw [heq2]
  have hb1 : (0 : F) < bregmanIntercalation E0 k1 k3 q1_0 q_f :=
    bregmanIntercalation_pos E0 hk1 hk3 h_q10_ne_qf
  have hb2 : (0 : F) < bregmanIntercalation E0 k1 k3 q2_0 q_f :=
    bregmanIntercalation_pos E0 hk1 hk3 h_q20_ne_qf
  have h_drop_pos :
      (0 : F) < (gIntercalation E0 k1 k3 q1_0 + gIntercalation E0 k1 k3 q2_0) -
        (gIntercalation E0 k1 k3 q1_f + gIntercalation E0 k1 k3 q2_f) := by
    rw [h_q1_eq_qf, h_q2_eq_qf, h_breg_decomp]
    exact add_pos hb1 hb2
  exact ⟨⟨h_q12_eq, h_q1_eq_qf, h_q2_eq_qf⟩, h_plateau_cancel, h_breg_decomp, ⟨hb1, hb2, h_drop_pos⟩⟩

/-- **Theorem 32.20 (`emergent_two_battery_linear_nernst_quarter_gap`)**:
    Exact Pseudocapacitive Reduction (`k3 = 0`, arbitrary Nernst plateau `E0`):
    For two batteries with linear Nernst slope `μ_ocv(q) = E0 + k1 · q`, the exact Gibbs Bregman
    mixing loss around `q_f = (q1_0 + q2_0) / 2` evaluates in closed form to `(k1 · (q1_0 - q2_0)²) / 4`
    (independent of `E0`), recovering the electrochemical dual of the Two-Capacitor Paradox! -/
theorem emergent_two_battery_linear_nernst_quarter_gap
    (E0 k1 q1_0 q2_0 : F) :
    let q_f := (q1_0 + q2_0) / 2
    (gIntercalation E0 k1 0 q1_0 + gIntercalation E0 k1 0 q2_0) -
      (gIntercalation E0 k1 0 q_f + gIntercalation E0 k1 0 q_f) =
      (k1 * sq (q1_0 - q2_0)) / 4 := by
  intro q_f
  have h_qf_sum : q_f + q_f = q1_0 + q2_0 := by
    unfold q_f
    rw [← m29_two_mul ((q1_0 + q2_0) / 2), mul_div_cancel_left _ two_ne_zero]
  have h_qdiff_zero : (q1_0 - q_f) + (q2_0 - q_f) = 0 := by
    rw [sub_add_sub_comm q1_0 q_f q2_0 q_f, h_qf_sum, sub_self]
  have h_breg :
      (gIntercalation E0 k1 0 q1_0 + gIntercalation E0 k1 0 q2_0) -
        (gIntercalation E0 k1 0 q_f + gIntercalation E0 k1 0 q_f) =
        bregmanIntercalation E0 k1 0 q1_0 q_f + bregmanIntercalation E0 k1 0 q2_0 q_f := by
    unfold bregmanIntercalation
    let DG1 := gIntercalation E0 k1 0 q1_0 - gIntercalation E0 k1 0 q_f
    let DG2 := gIntercalation E0 k1 0 q2_0 - gIntercalation E0 k1 0 q_f
    let DQ1 := q1_0 - q_f
    let DQ2 := q2_0 - q_f
    let MU  := muIntercalation E0 k1 0 q_f
    calc (gIntercalation E0 k1 0 q1_0 + gIntercalation E0 k1 0 q2_0) -
           (gIntercalation E0 k1 0 q_f + gIntercalation E0 k1 0 q_f)
      _ = (DG1 + DG2) - 0 := by rw [sub_zero, ← sub_add_sub_comm]
      _ = (DG1 + DG2) - MU * (DQ1 + DQ2) := by rw [h_qdiff_zero, mul_zero]
      _ = (DG1 + DG2) - (MU * DQ1 + MU * DQ2) := by rw [mul_add MU DQ1 DQ2]
      _ = (DG1 - MU * DQ1) + (DG2 - MU * DQ2) :=
          (sub_add_sub_comm DG1 (MU * DQ1) DG2 (MU * DQ2)).symm
  rw [h_breg]
  apply eq_of_mul_right_cancel four_ne_zero
  rw [div_mul_cancel _ four_ne_zero, mul_comm _ 4, mul_add 4,
      bregmanIntercalation_four_mul_sos, bregmanIntercalation_four_mul_sos,
      zero_mul, zero_mul, add_zero, add_zero]
  have h_d1 : 2 * (q1_0 - q_f) = q1_0 - q2_0 := by
    rw [m29_two_mul (q1_0 - q_f), sub_add_sub_comm q1_0 q_f q1_0 q_f, h_qf_sum,
        sub_eq_add_neg (q1_0 + q1_0), neg_add, add_assoc q1_0 q1_0,
        ← add_assoc q1_0 (-q1_0) (-q2_0), add_neg_cancel, zero_add, ← sub_eq_add_neg]
  have h_d2_neg : q2_0 - q_f = -(q1_0 - q_f) := eq_neg_of_add_eq_zero h_qdiff_zero
  have h_4sq1 : 4 * sq (q1_0 - q_f) = sq (q1_0 - q2_0) := by
    unfold sq
    rw [← m29_two_mul_two, mul_mul_mul_comm 2 2 (q1_0 - q_f) (q1_0 - q_f), h_d1]
  have h_sq_eq : sq (q2_0 - q_f) = sq (q1_0 - q_f) := by
    unfold sq
    rw [h_d2_neg, neg_mul_neg]
  apply eq_of_mul_right_cancel two_ne_zero
  calc ((2 * k1) * sq (q1_0 - q_f) + (2 * k1) * sq (q2_0 - q_f)) * 2
    _ = ((2 * k1) * (sq (q1_0 - q_f) + sq (q1_0 - q_f))) * 2 := by
        rw [h_sq_eq, ← mul_add (2 * k1)]
    _ = k1 * (4 * (sq (q1_0 - q_f) + sq (q1_0 - q_f))) := by
        rw [mul_comm _ 2, ← mul_assoc 2 (2 * k1) _, ← mul_assoc 2 2 k1,
            m29_two_mul_two, mul_comm 4 k1, mul_assoc k1 4 _]
    _ = k1 * (sq (q1_0 - q2_0) + sq (q1_0 - q2_0)) := by
        rw [mul_add 4, h_4sq1]
    _ = (k1 * sq (q1_0 - q2_0)) * 2 := by
        rw [← m29_two_mul (sq (q1_0 - q2_0)), ← mul_assoc k1 2 _,
            mul_comm k1 2, mul_assoc 2 k1 _, mul_comm 2 (k1 * sq (q1_0 - q2_0))]

/-- **Theorem 32.21 (`emergent_two_battery_parallel_trajectory_dissipation_invariance`)**:
    Path- & Resistance-Independent Parallel Equalization Heat Theorem:
    Connect two identical nonlinear intercalation batteries (`E0 : F`, `0 < k1`, `0 ≤ k3`)
    initially at `q1 0 ≠ q2 0` in parallel across total loop resistance `R_loop`
    (`R_loop = R_el1 + R_wire + R_el2`, `R_loop` may EVEN vanish `R_loop = 0`!) and interfacial
    overpotentials `eta_1 k` (at current `-i_loop k`) and `eta_2 k` (at current `+i_loop k`):
    - `q1 (k + 1) - q1 k = -(dt k * i_loop k)` (Battery 1 discharges into loop),
    - `q2 (k + 1) - q2 k = dt k * i_loop k` (Battery 2 charges from loop),
    - Loop voltage law:
      `muSecIntercalation E0 k1 k3 (q1 k) (q1 (k + 1)) -
       muSecIntercalation E0 k1 k3 (q2 k) (q2 (k + 1)) =
       R_loop * i_loop k + eta_2 k - eta_1 k`.
    If at step `K` the two batteries reach open-circuit chemical-potential equilibrium
    `muIntercalation E0 k1 k3 (q1 K) = muIntercalation E0 k1 k3 (q2 K)`, then cumulative
    total ohmic + dual Butler-Volmer reaction heat equals the exact Bregman mixing loss
    `bregmanIntercalation E0 k1 k3 (q1 0) q_f + bregmanIntercalation E0 k1 k3 (q2 0) q_f > 0`
    (`q_f = (q1 0 + q2 0) / 2`), completely independent of `R_loop`, `dt`, and `K`! -/
theorem emergent_two_battery_parallel_trajectory_dissipation_invariance
    {K : Nat} (E0 : F) {k1 k3 R_loop : F}
    (hk1 : (0 : F) < k1) (hk3 : (0 : F) ≤ k3)
    {q1 q2 : Nat → F} {dt i_loop eta_1 eta_2 : Fin K → F}
    (h_distinct : q1 0 ≠ q2 0)
    (h_faraday1 : ∀ k : Fin K, q1 (k.val + 1) - q1 k.val = -(dt k * i_loop k))
    (h_faraday2 : ∀ k : Fin K, q2 (k.val + 1) - q2 k.val = dt k * i_loop k)
    (h_kvl : ∀ k : Fin K,
      muSecIntercalation E0 k1 k3 (q1 k.val) (q1 (k.val + 1)) -
        muSecIntercalation E0 k1 k3 (q2 k.val) (q2 (k.val + 1)) =
        R_loop * i_loop k + eta_2 k - eta_1 k)
    (h_ocv_eq : muIntercalation E0 k1 k3 (q1 K) = muIntercalation E0 k1 k3 (q2 K)) :
    let q_f := (q1 0 + q2 0) / 2
    let Q_total := finSum K (fun k =>
      dt k * (R_loop * sq (i_loop k) + (eta_2 k * i_loop k + eta_1 k * (-(i_loop k)))))
    Q_total =
      bregmanIntercalation E0 k1 k3 (q1 0) q_f + bregmanIntercalation E0 k1 k3 (q2 0) q_f ∧
    (0 : F) < Q_total := by
  intro q_f Q_total
  have h_gibbs := cubic_intercalation_satisfies_gibbs_law E0 hk1 hk3
  have h_step_sum : ∀ k : Fin K,
      ((gIntercalation E0 k1 k3 (q1 (k.val + 1)) + gIntercalation E0 k1 k3 (q2 (k.val + 1))) -
       (gIntercalation E0 k1 k3 (q1 k.val) + gIntercalation E0 k1 k3 (q2 k.val))) +
      dt k * (R_loop * sq (i_loop k) + (eta_2 k * i_loop k + eta_1 k * (-(i_loop k)))) = 0 := by
    intro k
    let mu1 := muSecIntercalation E0 k1 k3 (q1 k.val) (q1 (k.val + 1))
    let mu2 := muSecIntercalation E0 k1 k3 (q2 k.val) (q2 (k.val + 1))
    have hg1 : gIntercalation E0 k1 k3 (q1 (k.val + 1)) - gIntercalation E0 k1 k3 (q1 k.val) =
        -(dt k * (mu1 * i_loop k)) := by
      rw [← h_gibbs.secant_eq (q1 k.val) (q1 (k.val + 1)), h_faraday1 k, neg_mul,
          mul_assoc (dt k) (i_loop k) mu1, mul_comm (i_loop k) mu1]
    have hg2 : gIntercalation E0 k1 k3 (q2 (k.val + 1)) - gIntercalation E0 k1 k3 (q2 k.val) =
        dt k * (mu2 * i_loop k) := by
      rw [← h_gibbs.secant_eq (q2 k.val) (q2 (k.val + 1)), h_faraday2 k,
          mul_assoc (dt k) (i_loop k) mu2, mul_comm (i_loop k) mu2]
    have h_dg :
        (gIntercalation E0 k1 k3 (q1 (k.val + 1)) + gIntercalation E0 k1 k3 (q2 (k.val + 1))) -
          (gIntercalation E0 k1 k3 (q1 k.val) + gIntercalation E0 k1 k3 (q2 k.val)) =
          -(dt k * ((mu1 - mu2) * i_loop k)) := by
      calc (gIntercalation E0 k1 k3 (q1 (k.val + 1)) + gIntercalation E0 k1 k3 (q2 (k.val + 1))) -
             (gIntercalation E0 k1 k3 (q1 k.val) + gIntercalation E0 k1 k3 (q2 k.val))
        _ = (-(dt k * (mu1 * i_loop k))) + dt k * (mu2 * i_loop k) := by
            rw [← sub_add_sub_comm, hg1, hg2]
        _ = dt k * (mu2 * i_loop k) - dt k * (mu1 * i_loop k) := by
            rw [add_comm, ← sub_eq_add_neg]
        _ = -(dt k * (mu1 * i_loop k) - dt k * (mu2 * i_loop k)) := (neg_sub _ _).symm
        _ = -(dt k * ((mu1 - mu2) * i_loop k)) := by
            rw [← mul_sub (dt k), ← sub_mul mu1 mu2 (i_loop k)]
    have h_diss :
        (mu1 - mu2) * i_loop k =
          R_loop * sq (i_loop k) + (eta_2 k * i_loop k + eta_1 k * (-(i_loop k))) := by
      unfold mu1 mu2 sq
      rw [h_kvl k, sub_mul, add_mul, mul_assoc R_loop (i_loop k) (i_loop k),
          mul_neg (eta_1 k) (i_loop k), sub_eq_add_neg, add_assoc]
    rw [h_dg, h_diss, neg_add_cancel]
  have h_charge_inv : q1 K + q2 K = q1 0 + q2 0 := by
    have h_dsum_zero :
        finSum K (fun k => (q1 (k.val + 1) + q2 (k.val + 1)) - (q1 k.val + q2 k.val)) = 0 := by
      calc finSum K (fun k => (q1 (k.val + 1) + q2 (k.val + 1)) - (q1 k.val + q2 k.val))
        _ = finSum K (fun _ => (0 : F)) := by
            apply finSum_congr
            intro k
            rw [← sub_add_sub_comm, h_faraday1 k, h_faraday2 k, neg_add_cancel]
        _ = 0 := finSum_zero K
    rw [m29_finSum_telescope_fwd K (fun n => q1 n + q2 n)] at h_dsum_zero
    exact sub_eq_zero_iff.mp h_dsum_zero
  have h_tele_g :
      ((gIntercalation E0 k1 k3 (q1 K) + gIntercalation E0 k1 k3 (q2 K)) -
       (gIntercalation E0 k1 k3 (q1 0) + gIntercalation E0 k1 k3 (q2 0))) + Q_total = 0 := by
    show ((gIntercalation E0 k1 k3 (q1 K) + gIntercalation E0 k1 k3 (q2 K)) -
          (gIntercalation E0 k1 k3 (q1 0) + gIntercalation E0 k1 k3 (q2 0))) +
         finSum K (fun k =>
           dt k * (R_loop * sq (i_loop k) + (eta_2 k * i_loop k + eta_1 k * (-(i_loop k))))) = 0
    rw [← m29_finSum_telescope_fwd K
          (fun n => gIntercalation E0 k1 k3 (q1 n) + gIntercalation E0 k1 k3 (q2 n)),
        ← finSum_add]
    calc finSum K (fun k =>
          ((gIntercalation E0 k1 k3 (q1 (k.val + 1)) + gIntercalation E0 k1 k3 (q2 (k.val + 1))) -
           (gIntercalation E0 k1 k3 (q1 k.val) + gIntercalation E0 k1 k3 (q2 k.val))) +
          dt k * (R_loop * sq (i_loop k) + (eta_2 k * i_loop k + eta_1 k * (-(i_loop k)))))
      _ = finSum K (fun _ => (0 : F)) := finSum_congr h_step_sum
      _ = 0 := finSum_zero K
  have h_q_eq_drop :
      Q_total =
        (gIntercalation E0 k1 k3 (q1 0) + gIntercalation E0 k1 k3 (q2 0)) -
        (gIntercalation E0 k1 k3 (q1 K) + gIntercalation E0 k1 k3 (q2 K)) := by
    have hn := eq_neg_of_add_eq_zero h_tele_g
    rw [neg_sub] at hn
    exact hn
  have h_eq := emergent_two_battery_soc_equalization_bregman_gap
    E0 hk1 hk3 h_distinct h_charge_inv h_ocv_eq
  rcases h_eq with ⟨⟨_, hq1K, hq2K⟩, _, h_breg_eq, ⟨_, _, h_pos⟩⟩
  have h_q_breg :
      Q_total =
        bregmanIntercalation E0 k1 k3 (q1 0) q_f + bregmanIntercalation E0 k1 k3 (q2 0) q_f := by
    rw [h_q_eq_drop, hq1K, hq2K]
    exact h_breg_eq
  have h_q_pos : (0 : F) < Q_total := by
    rw [h_q_eq_drop]
    exact h_pos
  exact ⟨h_q_breg, h_q_pos⟩

end ElectrochemicalBatteryAndBregmanMixingModule
