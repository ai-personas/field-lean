/-! ## Module 91: Shattering the Passive Piezoelectric `C_p V_oc^2 / 2` Clamping Power Ceiling via Synchronized Switch Harvesting on Inductor (`SSHI`) Nonlinear Phase-Flip `10×+` Power Multiplication (`Init`-Only, Zero `Classical.choice`) -/

section SynchronizedSwitchHarvestingOnInductorSSHIOver900PercentPiezoBoostModule

variable {F : Type u} [OrderedField F]
/-! ### 91.1 Constructive `OrderedField` Rational, Inequality, & Master Quadratic Helpers -/

/-- Constructive rational constant `5 = 4 + 1` over any `OrderedField F`. -/
def m91_five : F := (4 : F) + 1
/-- Constructive rational constant `9 = (4 + 4) + 1` over any `OrderedField F`. -/
def m91_nine : F := ((4 : F) + 4) + 1
/-- Constructive rational constant `10 = (4 + 4) + 2` over any `OrderedField F`. -/
def m91_ten : F := ((4 : F) + 4) + 2
/-- Typed unit positivity `(0 : F) < (1 : F)` over `OrderedField F`. -/
private theorem m91_one_pos : (0 : F) < (1 : F) := OrderedField.zero_lt_one
/-- Adding a strictly positive quantity strictly increases any element (`0 < b → a < a + b`). -/
private theorem m91_lt_add_of_pos_right (a : F) {b : F} (hb : (0 : F) < b) : a < a + b := by
  have h := OrderedField.add_lt_add_left hb a; rw [add_zero] at h; exact h
/-- Doubling identity `2 * x = x + x` over `OrderedField F`. -/
private theorem m91_two_mul (x : F) : (2 : F) * x = x + x := by show ((1 : F) + 1) * x = x + x; rw [add_mul, one_mul]
/-- Right-doubling identity `x * 2 = x + x` over `OrderedField F`. -/
private theorem m91_mul_two (x : F) : x * (2 : F) = x + x := by rw [mul_comm, m91_two_mul]
/-- Arithmetic identity `2 * 2 = 4` over `OrderedField F`. -/
private theorem m91_two_mul_two : (2 : F) * 2 = 4 := by rw [m91_two_mul]; rfl
/-- Difference-of-squares factorization `1 - sq g = (1 - g) * (1 + g)`. -/
theorem m91_one_sub_sq_factor (g : F) : (1 : F) - sq g = ((1 : F) - g) * ((1 : F) + g) := by
  unfold sq; apply Eq.symm
  calc ((1 : F) - g) * ((1 : F) + g)
    _ = ((1 : F) - g) * 1 + ((1 : F) - g) * g := mul_add ((1 : F) - g) 1 g
    _ = ((1 : F) - g) + (g - g * g) := by rw [mul_one, sub_mul, one_mul]
    _ = (1 : F) - g * g := sub_add_sub_cancel (1 : F) g (g * g)
/-- Square-of-difference expansion `sq (a - b) = (sq a + sq b) - 2 * (a * b)`. -/
private theorem m91_sq_sub (a b : F) : sq (a - b) = (sq a + sq b) - (2 : F) * (a * b) := by
  unfold sq
  calc (a - b) * (a - b)
    _ = (a - b) * a - (a - b) * b := mul_sub (a - b) a b
    _ = (a * a - b * a) - (a * b - b * b) := by rw [sub_mul, sub_mul]
    _ = (a * a - a * b) + (-(a * b - b * b)) := by rw [mul_comm b a, sub_eq_add_neg (a * a - a * b) (a * b - b * b)]
    _ = (a * a - a * b) + (b * b - a * b) := by rw [neg_sub]
    _ = (a * a + b * b) - (a * b + a * b) := sub_add_sub_comm (a * a) (a * b) (b * b) (a * b)
    _ = (a * a + b * b) - (2 : F) * (a * b) := by rw [m91_two_mul]
/-- Constructive division upper-bound equivalence `a < b / c ↔ a * c < b` for `0 < c`. -/
private theorem m91_lt_div_iff_mul_lt {a b c : F} (hc : (0 : F) < c) : a < b / c ↔ a * c < b := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  constructor
  · intro h; have hm := mul_lt_mul_of_pos_right h hc; rw [div_mul_cancel b hc_ne] at hm; exact hm
  · intro h
    have hm := mul_lt_mul_of_pos_right h (inv_pos hc); rw [mul_assoc, mul_inv_cancel hc_ne, mul_one, ← div_eq_mul_inv] at hm; exact hm
/-- Constructive division lower-bound equivalence `a / c < b ↔ a < b * c` for `0 < c`. -/
private theorem m91_div_lt_iff_lt_mul {a b c : F} (hc : (0 : F) < c) : a / c < b ↔ a < b * c := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  constructor
  · intro h; have hm := mul_lt_mul_of_pos_right h hc; rw [div_mul_cancel a hc_ne] at hm; exact hm
  · intro h
    have hm := mul_lt_mul_of_pos_right h (inv_pos hc); rw [mul_assoc, mul_inv_cancel hc_ne, mul_one, ← div_eq_mul_inv] at hm; exact hm
/-- Strict anti-monotonicity of positive-numerator division in the denominator: `0 < a → 0 < b → b < c → a / c < a / b`. -/
private theorem m91_div_lt_div_of_pos_denom_lt {a b c : F} (ha : (0 : F) < a) (hb : (0 : F) < b) (hbc : b < c) : a / c < a / b := by
  have hc : (0 : F) < c := OrderedField.lt_trans hb hbc; have hb_ne : b ≠ 0 := ne_of_gt hb
  have h1 : a < (a / b) * c := by
    calc a
      _ = (a / b) * b := (div_mul_cancel a hb_ne).symm
      _ < (a / b) * c := mul_lt_mul_of_pos_left hbc (div_pos ha hb)
  exact (m91_div_lt_iff_lt_mul hc).mpr h1
/-- **Master Concave Quadratic Completion-of-the-Square Identity**: For every `A ≠ 0` and `B, x : F`, `(sq B) / (4 * A) - (B * x - A * sq x) = A * sq (x - B / (2 * A))`. -/
theorem m91_quadratic_completing_square (A B x : F) (hA : A ≠ 0) : (sq B) / ((4 : F) * A) - (B * x - A * sq x) = A * sq (x - B / ((2 : F) *
    A)) := by
  have h2A : (2 : F) * A ≠ 0 := mul_ne_zero two_ne_zero hA; have h4A : (4 : F) * A ≠ 0 := mul_ne_zero four_ne_zero hA
  apply eq_of_mul_right_cancel h4A
  have h_scale : ∀ u : F, (A * sq u) * ((4 : F) * A) = sq (((2 : F) * A) * u) := by
    intro u; unfold sq
    calc (A * (u * u)) * ((4 : F) * A)
      _ = ((4 : F) * A) * (A * (u * u)) := mul_comm _ _
      _ = (((4 : F) * A) * A) * (u * u) := (mul_assoc ((4 : F) * A) A (u * u)).symm
      _ = ((4 : F) * (A * A)) * (u * u) := by rw [mul_assoc (4 : F) A A]
      _ = (((2 : F) * 2) * (A * A)) * (u * u) := by rw [m91_two_mul_two]
      _ = (((2 : F) * A) * ((2 : F) * A)) * (u * u) := by rw [mul_mul_mul_comm (2 : F) 2 A A]
      _ = (((2 : F) * A) * u) * (((2 : F) * A) * u) := mul_mul_mul_comm ((2 : F) * A) ((2 : F) * A) u u
  have h_rhs : (A * sq (x - B / ((2 : F) * A))) * ((4 : F) * A) = (sq (((2 : F) * A) * x) + sq B) - (2 : F) * ((((2 : F) * A) * x) * B) :=
    by
    rw [h_scale (x - B / ((2 : F) * A))]
    have h_inner : ((2 : F) * A) * (x - B / ((2 : F) * A)) = ((2 : F) * A) * x - B := by rw [mul_sub, mul_div_cancel_left B h2A]
    rw [h_inner]; exact m91_sq_sub (((2 : F) * A) * x) B
  have h_cross : (B * x) * ((4 : F) * A) = (2 : F) * ((((2 : F) * A) * x) * B) := by
    calc (B * x) * ((4 : F) * A)
      _ = (B * x) * (((2 : F) * 2) * A) := by rw [m91_two_mul_two]
      _ = (B * x) * ((2 : F) * ((2 : F) * A)) := by rw [mul_assoc (2 : F) 2 A]
      _ = (2 : F) * ((B * x) * ((2 : F) * A)) := by
          rw [mul_comm (B * x) ((2 : F) * ((2 : F) * A)), mul_assoc (2 : F) ((2 : F) * A) (B * x), mul_comm ((2 : F) * A) (B * x)]
      _ = (2 : F) * ((((2 : F) * A) * x) * B) := by
          have h_perm : (B * x) * ((2 : F) * A) = (((2 : F) * A) * x) * B := by
            calc (B * x) * ((2 : F) * A)
              _ = ((2 : F) * A) * (B * x) := mul_comm _ _
              _ = ((2 : F) * A) * (x * B) := by rw [mul_comm B x]
              _ = (((2 : F) * A) * x) * B := (mul_assoc ((2 : F) * A) x B).symm
          rw [h_perm]
  have h_lhs : ((sq B) / ((4 : F) * A) - (B * x - A * sq x)) * ((4 : F) * A) = (sq (((2 : F) * A) * x) + sq B) - (2 : F) * ((((2 : F) * A) *
    x) * B) := by
    calc ((sq B) / ((4 : F) * A) - (B * x - A * sq x)) * ((4 : F) * A)
      _ = ((sq B) / ((4 : F) * A)) * ((4 : F) * A) -
            (B * x - A * sq x) * ((4 : F) * A) := sub_mul _ _ _
      _ = sq B - ((B * x) * ((4 : F) * A) - (A * sq x) * ((4 : F) * A)) := by rw [div_mul_cancel (sq B) h4A, sub_mul]
      _ = sq B + ((A * sq x) * ((4 : F) * A) - (B * x) * ((4 : F) * A)) := by rw [sub_eq_add_neg (sq B), neg_sub]
      _ = (sq B + sq (((2 : F) * A) * x)) - (2 : F) * ((((2 : F) * A) * x) * B) := by
          rw [h_scale x, h_cross, sub_eq_add_neg (sq (((2 : F) * A) * x)), ← add_assoc, ← sub_eq_add_neg]
      _ = (sq (((2 : F) * A) * x) + sq B) - (2 : F) * ((((2 : F) * A) * x) * B) := by rw [add_comm (sq B)]
  exact h_lhs.trans h_rhs.symm
/-- **Master Concave Quadratic Global Maximum & Uniqueness Theorem**: For `0 < A`, `B * x - A * sq x` is bounded above by `(sq B) / (4 * A)` for all `x`, attains `(sq B)
    / (4 * A)` at `x = B / (2 * A)`, and is strictly smaller whenever `x ≠ B / (2 * A)`. -/
theorem m91_quadratic_unique_global_max {A : F} (hA : (0 : F) < A) (B : F) : (∀ x : F, B * x - A * sq x ≤ (sq B) / ((4 : F) * A)) ∧ (B * (B
    / ((2 : F) * A)) - A * sq (B / ((2 : F) * A)) = (sq B) / ((4 : F) * A)) ∧ (∀ x : F, x ≠ B / ((2 : F) * A) → B * x - A * sq x < (sq B) /
    ((4 : F) * A)) := by
  have hA_ne : A ≠ 0 := ne_of_gt hA
  refine ⟨?_, ?_, ?_⟩
  · intro x; apply hyst_sub_nonneg_iff.mp; rw [m91_quadratic_completing_square A B x hA_ne]; exact mul_nonneg (le_of_lt hA) (sq_nonneg _)
  · apply Eq.symm
    apply sub_eq_zero_iff.mp; rw [m91_quadratic_completing_square A B (B / ((2 : F) * A)) hA_ne, sub_self]
    unfold sq; rw [mul_zero, mul_zero]
  · intro x hx_ne
    apply lt_of_sub_pos; rw [m91_quadratic_completing_square A B x hA_ne]
    have h_diff_ne : x - B / ((2 : F) * A) ≠ 0 := fun hz => hx_ne (sub_eq_zero_iff.mp hz)
    exact OrderedField.mul_pos hA (sq_pos_of_ne_zero h_diff_ne)

/-! ### 91.2 Standard Passive 4-Diode Full-Bridge Piezoelectric Clamping Ceiling (Flagship 1) -/

/-- Piezoelectric transducer & vibration stroke parameters: clamped capacitance `C_p`, half-cycle open-circuit voltage amplitude `V_oc` (half-cycle open-circuit swing `2
    * V_oc`), force factor `alpha_piezo`, and mechanical displacement amplitude `u_max`. -/
structure m91_PiezoHarvesterSpec (F : Type u) where
  C_p         : F
  V_oc        : F
  alpha_piezo : F
  u_max       : F
/-- Total piezoelectric polarization stroke charge displaced over a half-cycle `[-u_max, +u_max]`: `Q_stroke = 2 * C_p * V_oc`. -/
def m91_q_stroke (C_p V_oc : F) : F := (2 : F) * C_p * V_oc
/-- Mechanical-domain piezoelectric stroke charge over `[-u_max, +u_max]`: `Q_stroke_mech = 2 * alpha_piezo * u_max`. -/
def m91_q_stroke_mech (alpha_piezo u_max : F) : F := (2 : F) * alpha_piezo * u_max
/-- Charge wasted internally slewing `C_p` from `-V_dc` to `+V_dc` in a standard passive 4-diode full-bridge rectifier: `Q_slew_std = C_p * (V_dc - (-V_dc)) = 2 * C_p *
    V_dc`. -/
def m91_q_slew_std (C_p V_dc : F) : F := C_p * (V_dc - (-V_dc))
/-- Active-regime net charge delivered to DC bus `V_dc` by a standard passive 4-diode bridge when `V_dc ≤ V_oc`: `Q_out_std_active = 2 * C_p * (V_oc - V_dc)`. -/
def m91_q_out_std_active (C_p V_oc V_dc : F) : F := (2 : F) * C_p * (V_oc - V_dc)
/-- Constructive piecewise net charge delivered by a standard passive 4-diode bridge across ALL bus voltages `V_dc ≥ 0` (capturing total clamping blackout `0` when `V_oc
    ≤ V_dc`). -/
def m91_q_out_std_clamped [DecidableRel (fun a b : F => a < b)] (C_p V_oc V_dc : F) : F :=
  if V_dc < V_oc then (2 : F) * C_p * (V_oc - V_dc) else 0
/-- Active-regime harvested half-cycle DC energy for a standard passive 4-diode bridge: `E_std_active(V_dc) = 2 * C_p * V_dc * (V_oc - V_dc)`. -/
def m91_e_std_active (C_p V_oc V_dc : F) : F := ((2 : F) * C_p * V_dc) * (V_oc - V_dc)
/-- Constructive piecewise harvested half-cycle DC energy for a standard passive 4-diode bridge. -/
def m91_e_std_clamped [DecidableRel (fun a b : F => a < b)] (C_p V_oc V_dc : F) : F := V_dc * m91_q_out_std_clamped C_p V_oc V_dc
/-- Universal passive 4-diode full-bridge harvested half-cycle energy ceiling: `E_std_max = (C_p * sq V_oc) / 2` (attained at `V_dc = V_oc / 2`). -/
def m91_e_std_max (C_p V_oc : F) : F := (C_p * sq V_oc) / (2 : F)
/-- Positivity of half-cycle piezoelectric stroke charge and consistency between electrical (`2 * C_p * V_oc`) and electromechanical (`2 * alpha_piezo * u_max`)
    representations. -/
theorem m91_piezo_stroke_charge_pos {C_p V_oc alpha_piezo u_max : F} (hCp : (0 : F) < C_p) (hVoc : (0 : F) < V_oc) (h_link : V_oc =
    (alpha_piezo * u_max) / C_p) : (0 : F) < m91_q_stroke C_p V_oc ∧ m91_q_stroke C_p V_oc = m91_q_stroke_mech alpha_piezo u_max := by
  unfold m91_q_stroke m91_q_stroke_mech
  refine ⟨?_, ?_⟩
  · exact OrderedField.mul_pos (OrderedField.mul_pos two_pos hCp) hVoc
  · rw [h_link, mul_assoc (2 : F) C_p, mul_div_cancel_left (alpha_piezo * u_max) (ne_of_gt hCp),
        ← mul_assoc]
/-- Exact passive bridge charge-accounting lemma: 1. Internal slew charge `C_p * (V_dc - (-V_dc)) = 2 * C_p * V_dc`, 2. Remaining active charge `Q_stroke - Q_slew_std = 2
    * C_p * (V_oc - V_dc)`, 3. Piecewise charge matches `2 * C_p * (V_oc - V_dc)` for `V_dc ≤ V_oc` and vanishes (`= 0`) for `V_oc ≤ V_dc` (total clamping blackout). -/
theorem m91_std_rectifier_slew_charge_loss [DecidableRel (fun a b : F => a < b)] (C_p V_oc V_dc : F) : m91_q_slew_std C_p V_dc = (2 : F) *
    C_p * V_dc ∧ m91_q_stroke C_p V_oc - m91_q_slew_std C_p V_dc = m91_q_out_std_active C_p V_oc V_dc ∧ (V_dc ≤ V_oc → m91_q_out_std_clamped
    C_p V_oc V_dc = m91_q_out_std_active C_p V_oc V_dc) ∧ (V_oc ≤ V_dc → m91_q_out_std_clamped C_p V_oc V_dc = 0) := by
  have h_slew : m91_q_slew_std C_p V_dc = (2 : F) * C_p * V_dc := by
    unfold m91_q_slew_std; rw [sub_eq_add_neg V_dc (-V_dc), neg_neg, ← m91_two_mul V_dc, ← mul_assoc, mul_comm C_p (2 : F)]
  refine ⟨h_slew, ?_, ?_, ?_⟩
  · unfold m91_q_stroke m91_q_out_std_active; rw [h_slew, ← mul_sub ((2 : F) * C_p) V_oc V_dc]
  · intro h_le
    unfold m91_q_out_std_clamped m91_q_out_std_active
    cases (le_iff_lt_or_eq V_dc V_oc).mp h_le with
    | inl hlt => rw [if_pos hlt]
    | inr heq =>
      rw [heq, if_neg (OrderedField.lt_irrefl V_oc), sub_self, mul_zero]
  · intro h_ge; unfold m91_q_out_std_clamped; rw [if_neg (hyst_not_lt_iff_le.mpr h_ge)]
/-- Exact completion-of-the-square identity for the standard passive 4-diode bridge: `(C_p * sq V_oc) / 2 - (2 * C_p * V_dc) * (V_oc - V_dc) = 2 * C_p * sq (V_dc - V_oc /
    2)`. -/
theorem m91_std_rectifier_completion_of_square (C_p V_oc V_dc : F) (hCp : C_p ≠ 0) : (C_p * sq V_oc) / (2 : F) - ((2 : F) * C_p * V_dc) *
    (V_oc - V_dc) = ((2 : F) * C_p) * sq (V_dc - V_oc / (2 : F)) := by
  have h2Cp : (2 : F) * C_p ≠ 0 := mul_ne_zero two_ne_zero hCp
  have h_quad := m91_quadratic_completing_square ((2 : F) * C_p) ((2 : F) * C_p * V_oc) V_dc h2Cp
  have h_opt : ((2 : F) * C_p * V_oc) / ((2 : F) * ((2 : F) * C_p)) = V_oc / (2 : F) := by
    apply Eq.symm; apply (eq_div_iff_mul_eq (mul_ne_zero two_ne_zero h2Cp)).mpr
    calc ((2 : F) * ((2 : F) * C_p)) * (V_oc / (2 : F))
      _ = ((2 : F) * C_p) * ((2 : F) * (V_oc / (2 : F))) := by rw [mul_comm (2 : F) ((2 : F) * C_p), mul_assoc ((2 : F) * C_p) (2 : F)]
      _ = ((2 : F) * C_p) * V_oc := by rw [mul_div_cancel_left V_oc two_ne_zero]
  have h_max : (sq ((2 : F) * C_p * V_oc)) / ((4 : F) * ((2 : F) * C_p)) = (C_p * sq V_oc) / (2 : F) := by
    apply Eq.symm; apply (eq_div_iff_mul_eq (mul_ne_zero four_ne_zero h2Cp)).mpr; unfold sq
    calc ((4 : F) * ((2 : F) * C_p)) * ((C_p * (V_oc * V_oc)) / (2 : F))
      _ = ((4 : F) * C_p) * ((2 : F) * ((C_p * (V_oc * V_oc)) / (2 : F))) := by
          rw [← mul_assoc (4 : F) (2 : F) C_p, mul_comm ((4 : F) * (2 : F)) C_p, ← mul_assoc C_p (4 : F) (2 : F), mul_comm C_p (4 : F),
              mul_assoc ((4 : F) * C_p) (2 : F)]
      _ = ((4 : F) * C_p) * (C_p * (V_oc * V_oc)) := by rw [mul_div_cancel_left _ two_ne_zero]
      _ = (((2 : F) * 2) * (C_p * C_p)) * (V_oc * V_oc) := by
          rw [← m91_two_mul_two, ← mul_assoc (((2 : F) * 2) * C_p) C_p (V_oc * V_oc), mul_assoc ((2 : F) * 2) C_p C_p]
      _ = (((2 : F) * C_p) * ((2 : F) * C_p)) * (V_oc * V_oc) := by rw [mul_mul_mul_comm (2 : F) 2 C_p C_p]
      _ = (((2 : F) * C_p) * V_oc) * (((2 : F) * C_p) * V_oc) := mul_mul_mul_comm ((2 : F) * C_p) ((2 : F) * C_p) V_oc V_oc
  have h_poly : ((2 : F) * C_p * V_dc) * (V_oc - V_dc) = ((2 : F) * C_p * V_oc) * V_dc - ((2 : F) * C_p) * sq V_dc := by
    unfold sq; rw [mul_sub]
    have h1 : ((2 : F) * C_p * V_dc) * V_oc = ((2 : F) * C_p * V_oc) * V_dc := by
      rw [mul_assoc ((2 : F) * C_p) V_dc V_oc, mul_comm V_dc V_oc, ← mul_assoc ((2 : F) * C_p) V_oc V_dc]
    have h2 : ((2 : F) * C_p * V_dc) * V_dc = ((2 : F) * C_p) * (V_dc * V_dc) := mul_assoc ((2 : F) * C_p) V_dc V_dc; rw [h1, h2]
  rw [h_poly, ← h_max, h_quad, h_opt]

/-- **Flagship Theorem 1 (`invented_m91_standard_full_bridge_piezo_clamping_power_ceiling_nogo`)**: For a vibrating piezoelectric transducer (`C_p > 0`, half-cycle
    open-circuit swing `2 * V_oc > 0`, total stroke charge `Q_stroke = 2 * C_p * V_oc > 0`) feeding a standard passive 4-diode full-bridge rectifier into DC bus `V_dc ≥
    0`: 1. Internal slew from `-V_dc` to `+V_dc` wastes `2 * C_p * V_dc`, leaving `Q_out_std = 2 * C_p * (V_oc - V_dc)` when `V_dc ≤ V_oc` and **`0` output whenever `V_oc
    ≤ V_dc` (total clamping blackout!)**; 2. Completion of the square `(C_p * sq V_oc) / 2 - (2 * C_p * V_dc) * (V_oc - V_dc) = 2 * C_p * sq (V_dc - V_oc / 2) ≥ 0` proves
    that harvested half-cycle energy can **NEVER** exceed `E_std_max = (C_p * sq V_oc) / 2`, uniquely attained at `V_dc = V_oc / 2`. -/
theorem invented_m91_standard_full_bridge_piezo_clamping_power_ceiling_nogo [DecidableRel (fun a b : F => a < b)] {C_p V_oc : F} (hCp : (0 :
    F) < C_p) (hVoc : (0 : F) < V_oc) : (0 : F) < m91_q_stroke C_p V_oc ∧ (∀ V_dc : F, V_dc ≤ V_oc → m91_q_out_std_clamped C_p V_oc V_dc =
    (2 : F) * C_p * (V_oc - V_dc)) ∧ (∀ V_dc : F, V_oc ≤ V_dc → m91_q_out_std_clamped C_p V_oc V_dc = 0 ∧ m91_e_std_clamped C_p V_oc V_dc =
    0) ∧ (∀ V_dc : F, m91_e_std_max C_p V_oc - m91_e_std_active C_p V_oc V_dc = ((2 : F) * C_p) * sq (V_dc - V_oc / (2 : F)) ∧ (0 : F) ≤ ((2
    : F) * C_p) * sq (V_dc - V_oc / (2 : F))) ∧ (∀ V_dc : F, (0 : F) ≤ V_dc → m91_e_std_clamped C_p V_oc V_dc ≤ m91_e_std_max C_p V_oc) ∧
    m91_e_std_clamped C_p V_oc (V_oc / (2 : F)) = m91_e_std_max C_p V_oc ∧ (∀ V_dc : F, V_dc ≠ V_oc / (2 : F) → m91_e_std_active C_p V_oc
    V_dc < m91_e_std_max C_p V_oc) := by
  have hCp_ne : C_p ≠ 0 := ne_of_gt hCp; have h2Cp_pos : (0 : F) < (2 : F) * C_p := OrderedField.mul_pos two_pos hCp
  have h_emax_pos : (0 : F) < m91_e_std_max C_p V_oc := by
    unfold m91_e_std_max; exact div_pos (OrderedField.mul_pos hCp (sq_pos_of_ne_zero (ne_of_gt hVoc))) two_pos
  refine ⟨OrderedField.mul_pos h2Cp_pos hVoc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro V_dc hle; exact (m91_std_rectifier_slew_charge_loss C_p V_oc V_dc).2.2.1 hle
  · intro V_dc hge
    have hq0 := (m91_std_rectifier_slew_charge_loss C_p V_oc V_dc).2.2.2 hge
    refine ⟨hq0, ?_⟩
    unfold m91_e_std_clamped; rw [hq0, mul_zero]
  · intro V_dc
    unfold m91_e_std_max m91_e_std_active
    exact ⟨m91_std_rectifier_completion_of_square C_p V_oc V_dc hCp_ne,
           mul_nonneg (le_of_lt h2Cp_pos) (sq_nonneg _)⟩
  · intro V_dc _
    unfold m91_e_std_clamped m91_q_out_std_clamped
    by_cases hlt : V_dc < V_oc
    · rw [if_pos hlt]
      have h_eq : V_dc * ((2 : F) * C_p * (V_oc - V_dc)) = m91_e_std_active C_p V_oc V_dc := by
        unfold m91_e_std_active; rw [← mul_assoc V_dc ((2 : F) * C_p), mul_comm V_dc ((2 : F) * C_p)]
      rw [h_eq]; apply hyst_sub_nonneg_iff.mp
      unfold m91_e_std_max m91_e_std_active; rw [m91_std_rectifier_completion_of_square C_p V_oc V_dc hCp_ne]
      exact mul_nonneg (le_of_lt h2Cp_pos) (sq_nonneg _)
    · rw [if_neg hlt, mul_zero]; exact le_of_lt h_emax_pos
  · have h_half_lt : V_oc / (2 : F) < V_oc := by
      apply (m91_div_lt_iff_lt_mul two_pos).mpr; rw [m91_mul_two]; exact m91_lt_add_of_pos_right V_oc hVoc
    unfold m91_e_std_clamped m91_q_out_std_clamped; rw [if_pos h_half_lt]
    have h_eq : (V_oc / (2 : F)) * ((2 : F) * C_p * (V_oc - V_oc / (2 : F))) = m91_e_std_active C_p V_oc (V_oc / (2 : F)) := by
      unfold m91_e_std_active; rw [← mul_assoc (V_oc / (2 : F)) ((2 : F) * C_p), mul_comm (V_oc / (2 : F)) ((2 : F) * C_p)]
    rw [h_eq]; apply Eq.symm; apply sub_eq_zero_iff.mp; unfold m91_e_std_max m91_e_std_active
    rw [m91_std_rectifier_completion_of_square C_p V_oc (V_oc / (2 : F)) hCp_ne, sub_self]; unfold sq; rw [mul_zero, mul_zero]
  · intro V_dc hne
    apply lt_of_sub_pos; unfold m91_e_std_max m91_e_std_active; rw [m91_std_rectifier_completion_of_square C_p V_oc V_dc hCp_ne]
    exact OrderedField.mul_pos h2Cp_pos
      (sq_pos_of_ne_zero (fun hz => hne (sub_eq_zero_iff.mp hz)))

/-! ### 91.3 Parallel-SSHI (`P-SSHI`) Inductive Voltage-Flip & Unbounded `2 / (1 - gamma)` Boost (Flagships 2 & 3) -/

/-- Post-flip voltage across `C_p` after a P-SSHI half-period resonant inductive inversion from `-V_dc` with passive inversion factor `gamma`: `v_post = +gamma * V_dc`. -/
def m91_v_post_psshi (gamma V_dc : F) : F := gamma * V_dc
/-- Remaining mechanical stroke charge needed to slew `C_p` from `+gamma * V_dc` up to `+V_dc`: `Q_slew_psshi = C_p * (V_dc - gamma * V_dc) = (1 - gamma) * C_p * V_dc`. -/
def m91_q_slew_psshi (C_p gamma V_dc : F) : F := C_p * (V_dc - m91_v_post_psshi gamma V_dc)
/-- Net charge delivered to DC bus `V_dc` per half-cycle in Parallel-SSHI (`P-SSHI`): `Q_out_psshi = 2 * C_p * V_oc - (1 - gamma) * C_p * V_dc`. -/
def m91_q_out_psshi (C_p V_oc gamma V_dc : F) : F := (2 : F) * C_p * V_oc - ((1 : F) - gamma) * C_p * V_dc
/-- Harvested half-cycle DC energy in Parallel-SSHI (`P-SSHI`): `E_psshi(V_dc) = V_dc * (2 * C_p * V_oc - (1 - gamma) * C_p * V_dc)`. -/
def m91_e_psshi (C_p V_oc gamma V_dc : F) : F := V_dc * ((2 : F) * C_p * V_oc - ((1 : F) - gamma) * C_p * V_dc)
/-- Extended P-SSHI upper cutoff DC bus voltage `V_dc_cutoff = (2 / (1 - gamma)) * V_oc`. -/
def m91_v_dc_psshi_cutoff (V_oc gamma : F) : F := ((2 : F) / ((1 : F) - gamma)) * V_oc
/-- Optimal P-SSHI DC bus voltage `V_dc_opt = V_oc / (1 - gamma)`. -/
def m91_v_dc_psshi_opt (V_oc gamma : F) : F := V_oc / ((1 : F) - gamma)
/-- Maximum harvested half-cycle DC energy in Parallel-SSHI: `E_psshi_max = (C_p * sq V_oc) / (1 - gamma)`. -/
def m91_e_psshi_max (C_p V_oc gamma : F) : F := (C_p * sq V_oc) / ((1 : F) - gamma)
/-- Exact P-SSHI slew-charge reduction and recovered charge `(1 + gamma) * C_p * V_dc > C_p * V_dc`. -/
theorem m91_psshi_post_flip_slew_reduction {C_p gamma V_dc : F} (hCp : (0 : F) < C_p) (hg0 : (0 : F) < gamma) (hVdc : (0 : F) < V_dc) :
    m91_q_slew_psshi C_p gamma V_dc = ((1 : F) - gamma) * C_p * V_dc ∧ m91_q_slew_std C_p V_dc - m91_q_slew_psshi C_p gamma V_dc = ((1 : F)
    + gamma) * C_p * V_dc ∧ C_p * V_dc < m91_q_slew_std C_p V_dc - m91_q_slew_psshi C_p gamma V_dc := by
  have h_slew_p : m91_q_slew_psshi C_p gamma V_dc = ((1 : F) - gamma) * C_p * V_dc := by
    unfold m91_q_slew_psshi m91_v_post_psshi
    calc C_p * (V_dc - gamma * V_dc)
      _ = C_p * (((1 : F) - gamma) * V_dc) := by rw [sub_mul, one_mul]
      _ = (C_p * ((1 : F) - gamma)) * V_dc := (mul_assoc C_p ((1 : F) - gamma) V_dc).symm
      _ = (((1 : F) - gamma) * C_p) * V_dc := by rw [mul_comm C_p ((1 : F) - gamma)]
  have h_slew_s : m91_q_slew_std C_p V_dc = (2 : F) * C_p * V_dc := by
    unfold m91_q_slew_std; rw [sub_eq_add_neg V_dc (-V_dc), neg_neg, ← m91_two_mul V_dc, ← mul_assoc, mul_comm C_p (2 : F)]
  have h_saved : m91_q_slew_std C_p V_dc - m91_q_slew_psshi C_p gamma V_dc = ((1 : F) + gamma) * C_p * V_dc := by
    rw [h_slew_s, h_slew_p, mul_assoc (2 : F) C_p V_dc, mul_assoc ((1 : F) - gamma) C_p V_dc,
        ← sub_mul (2 : F) ((1 : F) - gamma) (C_p * V_dc), ← mul_assoc]
    have h2 : (2 : F) - ((1 : F) - gamma) = (1 : F) + gamma := by
      show ((1 : F) + 1) - ((1 : F) - gamma) = (1 : F) + gamma
      rw [sub_eq_add_neg ((1 : F) + 1), neg_sub, add_assoc (1 : F) 1 (gamma - 1), add_comm (1 : F) (gamma - 1), sub_add_cancel, add_comm]
    rw [h2]
  refine ⟨h_slew_p, h_saved, ?_⟩
  rw [h_saved]; apply lt_of_sub_pos
  have h_diff : ((1 : F) + gamma) * C_p * V_dc - C_p * V_dc = gamma * (C_p * V_dc) := by
    calc ((1 : F) + gamma) * C_p * V_dc - C_p * V_dc
      _ = ((1 : F) + gamma) * (C_p * V_dc) - (1 : F) * (C_p * V_dc) := by rw [mul_assoc ((1 : F) + gamma) C_p V_dc, one_mul]
      _ = (((1 : F) + gamma) - 1) * (C_p * V_dc) := (sub_mul _ _ _).symm
      _ = gamma * (C_p * V_dc) := by rw [add_comm (1 : F) gamma, add_sub_cancel]
  rw [h_diff]; exact OrderedField.mul_pos hg0 (OrderedField.mul_pos hCp hVdc)
/-- P-SSHI shatters the `V_dc = V_oc` passive clamping blackout: `(2 / (1 - gamma)) * V_oc > 2 * V_oc > V_oc`, and right at `V_dc = V_oc` (where standard bridge power is
    `0`), `E_psshi(V_oc) = (1 + gamma) * C_p * sq V_oc > 0`. -/
theorem m91_psshi_cutoff_voltage_exceeds_two_voc {C_p V_oc gamma : F} (hCp : (0 : F) < C_p) (hVoc : (0 : F) < V_oc) (hg0 : (0 : F) < gamma)
    (hg1 : gamma < 1) : V_oc < (2 : F) * V_oc ∧ (2 : F) * V_oc < m91_v_dc_psshi_cutoff V_oc gamma ∧ m91_e_psshi C_p V_oc gamma V_oc = ((1 :
    F) + gamma) * C_p * sq V_oc ∧ (0 : F) < m91_e_psshi C_p V_oc gamma V_oc := by
  have h1mg : (0 : F) < (1 : F) - gamma := sub_pos_of_lt hg1
  have h_voc_lt_2voc : V_oc < (2 : F) * V_oc := by rw [m91_two_mul]; exact m91_lt_add_of_pos_right V_oc hVoc
  have h_2_lt : (2 : F) < (2 : F) / ((1 : F) - gamma) := by
    apply (m91_lt_div_iff_mul_lt h1mg).mpr; rw [mul_sub, mul_one]
    have hpos : (0 : F) < (2 : F) * gamma := OrderedField.mul_pos two_pos hg0; apply lt_of_sub_pos
    rw [sub_eq_add_neg (2 : F), neg_sub, add_comm (2 : F), sub_add_cancel]; exact hpos
  have h_val : m91_e_psshi C_p V_oc gamma V_oc = ((1 : F) + gamma) * C_p * sq V_oc := by
    unfold m91_e_psshi sq
    rw [mul_assoc (2 : F) C_p V_oc, mul_assoc ((1 : F) - gamma) C_p V_oc, ← sub_mul (2 : F) ((1 : F) - gamma) (C_p * V_oc)]
    have h2 : (2 : F) - ((1 : F) - gamma) = (1 : F) + gamma := by
      show ((1 : F) + 1) - ((1 : F) - gamma) = (1 : F) + gamma
      rw [sub_eq_add_neg ((1 : F) + 1), neg_sub, add_assoc (1 : F) 1 (gamma - 1), add_comm (1 : F) (gamma - 1), sub_add_cancel, add_comm]
    rw [h2, ← mul_assoc ((1 : F) + gamma) C_p V_oc, mul_comm V_oc (((1 : F) + gamma) * C_p * V_oc),
        mul_assoc (((1 : F) + gamma) * C_p) V_oc V_oc]
  refine ⟨h_voc_lt_2voc, mul_lt_mul_of_pos_right h_2_lt hVoc, h_val, ?_⟩
  rw [h_val]
  exact OrderedField.mul_pos
    (OrderedField.mul_pos (add_pos m91_one_pos hg0) hCp)
    (sq_pos_of_ne_zero (ne_of_gt hVoc))

/-- **Flagship Theorem 2 (`invented_m91_parallel_sshi_inductive_voltage_flip_charge_recovery`)**: Briefly closing a resonant switch inductor `L_sw > 0` across `C_p > 0`
    at each displacement extremum (`sq dt_flip = 4 * L_sw * C_p`, passive inversion factor `0 < gamma < 1` so `-V_dc` flips automatically to `+gamma * V_dc` before the
    new mechanical stroke starts): 1. Only `(1 - gamma) * C_p * V_dc` of mechanical stroke charge is needed to reach `+V_dc`, 2. Harvested half-cycle DC energy equals
    `E_psshi(V_dc) = V_dc * (2 * C_p * V_oc - (1 - gamma) * C_p * V_dc)`, 3. `E_psshi(V_dc) > 0` stays **strictly positive all the way up to `V_dc < (2 / (1 - gamma)) *
    V_oc`** (with `(2 / (1 - gamma)) * V_oc > 2 * V_oc > V_oc` and `0 < sq dt_flip`), shattering the `V_dc ≥ V_oc` passive clamping blackout! -/
theorem invented_m91_parallel_sshi_inductive_voltage_flip_charge_recovery {C_p L_sw dt_flip V_oc gamma : F} (hCp : (0 : F) < C_p) (hLsw : (0
    : F) < L_sw) (h_flip_res : sq dt_flip = (4 : F) * L_sw * C_p) (hVoc : (0 : F) < V_oc) (hg0 : (0 : F) < gamma) (hg1 : gamma < 1) : (0 :
    F) < sq dt_flip ∧ (∀ V_dc : F, m91_q_slew_psshi C_p gamma V_dc = ((1 : F) - gamma) * C_p * V_dc ∧ m91_q_stroke C_p V_oc -
    m91_q_slew_psshi C_p gamma V_dc = m91_q_out_psshi C_p V_oc gamma V_dc ∧ V_dc * m91_q_out_psshi C_p V_oc gamma V_dc = m91_e_psshi C_p
    V_oc gamma V_dc) ∧ (2 : F) * V_oc < m91_v_dc_psshi_cutoff V_oc gamma ∧ (∀ V_dc : F, (0 : F) < V_dc → V_dc < m91_v_dc_psshi_cutoff V_oc
    gamma → (0 : F) < m91_e_psshi C_p V_oc gamma V_dc) := by
  have h1mg : (0 : F) < (1 : F) - gamma := sub_pos_of_lt hg1
  have h_dt_sq_pos : (0 : F) < sq dt_flip := by rw [h_flip_res]; exact OrderedField.mul_pos (OrderedField.mul_pos four_pos hLsw) hCp
  refine ⟨h_dt_sq_pos, ?_, (m91_psshi_cutoff_voltage_exceeds_two_voc hCp hVoc hg0 hg1).2.1, ?_⟩
  · intro V_dc
    have h_slew : m91_q_slew_psshi C_p gamma V_dc = ((1 : F) - gamma) * C_p * V_dc := by
      unfold m91_q_slew_psshi m91_v_post_psshi
      calc C_p * (V_dc - gamma * V_dc)
        _ = C_p * (((1 : F) - gamma) * V_dc) := by rw [sub_mul, one_mul]
        _ = (C_p * ((1 : F) - gamma)) * V_dc := (mul_assoc C_p ((1 : F) - gamma) V_dc).symm
        _ = (((1 : F) - gamma) * C_p) * V_dc := by rw [mul_comm C_p ((1 : F) - gamma)]
    refine ⟨h_slew, ?_, rfl⟩
    unfold m91_q_stroke m91_q_out_psshi; rw [h_slew]
  · intro V_dc hVdc_pos hVdc_lt
    unfold m91_e_psshi; apply OrderedField.mul_pos hVdc_pos; unfold m91_v_dc_psshi_cutoff at hVdc_lt
    have h_rewrite : ((2 : F) / ((1 : F) - gamma)) * V_oc = ((2 : F) * V_oc) / ((1 : F) - gamma) := by
      rw [div_eq_mul_inv (2 : F), mul_assoc (2 : F) (inv ((1 : F) - gamma)) V_oc, mul_comm (inv ((1 : F) - gamma)) V_oc, ← mul_assoc,
          ← div_eq_mul_inv]
    rw [h_rewrite] at hVdc_lt; have h_mul : V_dc * ((1 : F) - gamma) < (2 : F) * V_oc := (m91_lt_div_iff_mul_lt h1mg).mp hVdc_lt
    have h_factor : (2 : F) * C_p * V_oc - ((1 : F) - gamma) * C_p * V_dc = C_p * ((2 : F) * V_oc - V_dc * ((1 : F) - gamma)) := by
      rw [mul_sub, ← mul_assoc C_p (2 : F) V_oc, mul_comm C_p (2 : F), mul_comm V_dc ((1 : F) - gamma),
          ← mul_assoc C_p ((1 : F) - gamma) V_dc, mul_comm C_p ((1 : F) - gamma)]
    rw [h_factor]; exact OrderedField.mul_pos hCp (sub_pos_of_lt h_mul)
/-- Exact completion-of-the-square identity for Parallel-SSHI harvested half-cycle energy: `E_psshi_max - E_psshi(V_dc) = ((1 - gamma) * C_p) * sq (V_dc - V_oc / (1 -
    gamma))`. -/
theorem m91_psshi_completion_of_square {C_p V_oc gamma : F} (hCp : C_p ≠ 0) (h1mg : ((1 : F) - gamma) ≠ 0) (V_dc : F) : m91_e_psshi_max C_p
    V_oc gamma - m91_e_psshi C_p V_oc gamma V_dc = (((1 : F) - gamma) * C_p) * sq (V_dc - m91_v_dc_psshi_opt V_oc gamma) := by
  have hA : ((1 : F) - gamma) * C_p ≠ 0 := mul_ne_zero h1mg hCp
  have h_quad := m91_quadratic_completing_square (((1 : F) - gamma) * C_p) ((2 : F) * C_p * V_oc) V_dc hA
  have h_opt : ((2 : F) * C_p * V_oc) / ((2 : F) * (((1 : F) - gamma) * C_p)) = m91_v_dc_psshi_opt V_oc gamma := by
    unfold m91_v_dc_psshi_opt; apply Eq.symm; apply (eq_div_iff_mul_eq (mul_ne_zero two_ne_zero hA)).mpr
    calc ((2 : F) * (((1 : F) - gamma) * C_p)) * (V_oc / ((1 : F) - gamma))
      _ = ((2 : F) * C_p) * (((1 : F) - gamma) * (V_oc / ((1 : F) - gamma))) := by
          rw [mul_comm ((1 : F) - gamma) C_p, ← mul_assoc (2 : F) C_p ((1 : F) - gamma), mul_assoc ((2 : F) * C_p) ((1 : F) - gamma)]
      _ = ((2 : F) * C_p) * V_oc := by rw [mul_div_cancel_left V_oc h1mg]
  have h_max : (sq ((2 : F) * C_p * V_oc)) / ((4 : F) * (((1 : F) - gamma) * C_p)) = m91_e_psshi_max C_p V_oc gamma := by
    unfold m91_e_psshi_max; apply Eq.symm; apply (eq_div_iff_mul_eq (mul_ne_zero four_ne_zero hA)).mpr; unfold sq
    calc ((4 : F) * (((1 : F) - gamma) * C_p)) * ((C_p * (V_oc * V_oc)) / ((1 : F) - gamma))
      _ = ((4 : F) * C_p) * (((1 : F) - gamma) * ((C_p * (V_oc * V_oc)) / ((1 : F) - gamma))) := by
          rw [mul_comm ((1 : F) - gamma) C_p, ← mul_assoc (4 : F) C_p ((1 : F) - gamma), mul_assoc ((4 : F) * C_p) ((1 : F) - gamma)]
      _ = ((4 : F) * C_p) * (C_p * (V_oc * V_oc)) := by rw [mul_div_cancel_left _ h1mg]
      _ = (((2 : F) * 2) * (C_p * C_p)) * (V_oc * V_oc) := by
          rw [← m91_two_mul_two, ← mul_assoc (((2 : F) * 2) * C_p) C_p (V_oc * V_oc), mul_assoc ((2 : F) * 2) C_p C_p]
      _ = (((2 : F) * C_p) * ((2 : F) * C_p)) * (V_oc * V_oc) := by rw [mul_mul_mul_comm (2 : F) 2 C_p C_p]
      _ = (((2 : F) * C_p) * V_oc) * (((2 : F) * C_p) * V_oc) := mul_mul_mul_comm ((2 : F) * C_p) ((2 : F) * C_p) V_oc V_oc
  have h_poly : m91_e_psshi C_p V_oc gamma V_dc = ((2 : F) * C_p * V_oc) * V_dc - (((1 : F) - gamma) * C_p) * sq V_dc := by
    unfold m91_e_psshi sq
    rw [mul_sub, mul_comm V_dc ((2 : F) * C_p * V_oc), mul_comm V_dc (((1 : F) - gamma) * C_p * V_dc),
        mul_assoc (((1 : F) - gamma) * C_p) V_dc V_dc]
  rw [h_poly, ← h_max, h_quad, h_opt]
/-- Constructive existence of passive inversion factors `gamma ∈ (1 - 2 / M, 1) ⊂ (0, 1)` for any target power multiplication `M > 2` (witnessed explicitly by `gamma_M =
    1 - 1 / M`). -/
theorem m91_psshi_threshold_interval_nonempty {M : F} (hM : (2 : F) < M) : (0 : F) < (1 : F) - (2 : F) / M ∧ (1 : F) - (2 : F) / M < (1 : F)
    - (1 : F) / M ∧ (1 : F) - (1 : F) / M < 1 := by
  have hM_pos : (0 : F) < M := OrderedField.lt_trans two_pos hM
  have h2M_lt_1 : (2 : F) / M < 1 := by apply (m91_div_lt_iff_lt_mul hM_pos).mpr; rw [one_mul]; exact hM
  have h1M_pos : (0 : F) < (1 : F) / M := div_pos m91_one_pos hM_pos
  refine ⟨sub_pos_of_lt h2M_lt_1, ?_, ?_⟩
  · apply lt_of_sub_pos
    have h_diff : ((1 : F) - (1 : F) / M) - ((1 : F) - (2 : F) / M) = (1 : F) / M := by
      rw [sub_eq_add_neg ((1 : F) - (1 : F) / M), neg_sub, add_comm ((1 : F) - (1 : F) / M), sub_add_sub_cancel]
      apply eq_of_mul_right_cancel (ne_of_gt hM_pos); rw [sub_mul, div_mul_cancel _ (ne_of_gt hM_pos), div_mul_cancel _ (ne_of_gt hM_pos)]
      show ((1 : F) + 1) - 1 = 1; rw [add_sub_cancel]
    rw [h_diff]; exact h1M_pos
  · apply lt_of_sub_pos
    have h_diff : (1 : F) - ((1 : F) - (1 : F) / M) = (1 : F) / M := by
      rw [sub_eq_add_neg (1 : F), neg_sub, add_comm (1 : F), sub_add_cancel]
    rw [h_diff]; exact h1M_pos

/-- **Flagship Theorem 3 (`invented_m91_parallel_sshi_unbounded_power_gain_over_standard_rectifier`)**: **Out-of-This-World `2 / (1 - gamma)` Power Multiplication
    Theorem!** For `C_p > 0`, `V_oc > 0`, and passive inversion factor `0 < gamma < 1`: 1. Completing the square proves `V_dc_opt = V_oc / (1 - gamma)` uniquely maximizes
    `P-SSHI` harvested half-cycle energy at `E_psshi_max = (C_p * sq V_oc) / (1 - gamma)`; 2. `E_psshi_max = (2 / (1 - gamma)) * E_std_max` (and `E_psshi_max / E_std_max
    = 2 / (1 - gamma)`); 3. For **ANY arbitrarily large power-multiplication factor `M > 2`**, whenever `1 - 2 / M < gamma < 1`, we have `M < E_psshi_max / E_std_max`! -/
theorem invented_m91_parallel_sshi_unbounded_power_gain_over_standard_rectifier {C_p V_oc gamma : F} (hCp : (0 : F) < C_p) (hVoc : (0 : F) <
    V_oc) (hg0 : (0 : F) < gamma) (hg1 : gamma < 1) : (∀ V_dc : F, m91_e_psshi C_p V_oc gamma V_dc ≤ m91_e_psshi_max C_p V_oc gamma) ∧
    m91_e_psshi C_p V_oc gamma (m91_v_dc_psshi_opt V_oc gamma) = m91_e_psshi_max C_p V_oc gamma ∧ (∀ V_dc : F, V_dc ≠ m91_v_dc_psshi_opt
    V_oc gamma → m91_e_psshi C_p V_oc gamma V_dc < m91_e_psshi_max C_p V_oc gamma) ∧ m91_e_psshi_max C_p V_oc gamma = ((2 : F) / ((1 : F) -
    gamma)) * m91_e_std_max C_p V_oc ∧ m91_e_psshi_max C_p V_oc gamma / m91_e_std_max C_p V_oc = (2 : F) / ((1 : F) - gamma) ∧ (∀ M : F, (2
    : F) < M → (1 : F) - (2 : F) / M < gamma → M < m91_e_psshi_max C_p V_oc gamma / m91_e_std_max C_p V_oc) ∧ (2 : F) < (2 : F) / ((1 : F) - gamma) := by
  have hCp_ne : C_p ≠ 0 := ne_of_gt hCp; have h1mg_pos : (0 : F) < (1 : F) - gamma := sub_pos_of_lt hg1
  have h1mg_ne : ((1 : F) - gamma) ≠ 0 := ne_of_gt h1mg_pos
  have hA_pos : (0 : F) < ((1 : F) - gamma) * C_p := OrderedField.mul_pos h1mg_pos hCp
  have h_std_pos : (0 : F) < m91_e_std_max C_p V_oc := by
    unfold m91_e_std_max; exact div_pos (OrderedField.mul_pos hCp (sq_pos_of_ne_zero (ne_of_gt hVoc))) two_pos
  have h_gain_eq : m91_e_psshi_max C_p V_oc gamma = ((2 : F) / ((1 : F) - gamma)) * m91_e_std_max C_p V_oc := by
    unfold m91_e_psshi_max m91_e_std_max; apply eq_of_mul_right_cancel h1mg_ne; rw [div_mul_cancel _ h1mg_ne]; apply Eq.symm
    calc (((2 : F) / ((1 : F) - gamma)) * ((C_p * sq V_oc) / (2 : F))) * ((1 : F) - gamma)
      _ = (((2 : F) / ((1 : F) - gamma)) * ((1 : F) - gamma)) * ((C_p * sq V_oc) / (2 : F)) := by
          rw [mul_assoc, mul_comm ((C_p * sq V_oc) / (2 : F)) ((1 : F) - gamma), ← mul_assoc]
      _ = (2 : F) * ((C_p * sq V_oc) / (2 : F)) := by rw [div_mul_cancel (2 : F) h1mg_ne]
      _ = C_p * sq V_oc := mul_div_cancel_left _ two_ne_zero
  have h_ratio_eq : m91_e_psshi_max C_p V_oc gamma / m91_e_std_max C_p V_oc = (2 : F) / ((1 : F) - gamma) := by
    rw [h_gain_eq, mul_div_cancel_right _ (ne_of_gt h_std_pos)]
  have h_gt2 : (2 : F) < (2 : F) / ((1 : F) - gamma) := by
    apply (m91_lt_div_iff_mul_lt h1mg_pos).mpr
    have h1mg_lt1 : (1 : F) - gamma < 1 := by
      have hneg : -gamma < 0 := by
        have h0 := OrderedField.add_lt_add_left hg0 (-gamma)
        rw [add_zero, neg_add_cancel] at h0; exact h0
      have h1 := OrderedField.add_lt_add_left hneg (1 : F)
      rw [add_zero, ← sub_eq_add_neg] at h1; exact h1
    have hm := mul_lt_mul_of_pos_left h1mg_lt1 two_pos
    rw [mul_one] at hm; exact hm
  refine ⟨?_, ?_, ?_, h_gain_eq, h_ratio_eq, ?_, h_gt2⟩
  · intro V_dc
    apply hyst_sub_nonneg_iff.mp; rw [m91_psshi_completion_of_square hCp_ne h1mg_ne V_dc]; exact mul_nonneg (le_of_lt hA_pos) (sq_nonneg _)
  · apply Eq.symm
    apply sub_eq_zero_iff.mp; rw [m91_psshi_completion_of_square hCp_ne h1mg_ne (m91_v_dc_psshi_opt V_oc gamma), sub_self]
    unfold sq; rw [mul_zero, mul_zero]
  · intro V_dc hne
    apply lt_of_sub_pos; rw [m91_psshi_completion_of_square hCp_ne h1mg_ne V_dc]
    exact OrderedField.mul_pos hA_pos
      (sq_pos_of_ne_zero (fun hz => hne (sub_eq_zero_iff.mp hz)))
  · intro M hM h_gamma_lb
    rw [h_ratio_eq]; have hM_pos : (0 : F) < M := OrderedField.lt_trans two_pos hM; apply (m91_lt_div_iff_mul_lt h1mg_pos).mpr
    have h_1mg_lt : (1 : F) - gamma < (2 : F) / M := by
      apply lt_of_sub_pos
      have h_sub : (2 : F) / M - ((1 : F) - gamma) = gamma - ((1 : F) - (2 : F) / M) := by
        rw [sub_eq_add_neg ((2 : F) / M) ((1 : F) - gamma), neg_sub (1 : F) gamma, sub_eq_add_neg gamma ((1 : F) - (2 : F) / M),
            neg_sub (1 : F) ((2 : F) / M), sub_eq_add_neg gamma 1, sub_eq_add_neg ((2 : F) / M) 1, add_comm ((2 : F) / M) (gamma + (-1)),
            add_assoc gamma (-1) ((2 : F) / M), add_comm (-(1 : F)) ((2 : F) / M)]
      rw [h_sub]; exact sub_pos_of_lt h_gamma_lb
    have hm := mul_lt_mul_of_pos_left h_1mg_lt hM_pos; rw [mul_div_cancel_left (2 : F) (ne_of_gt hM_pos)] at hm; exact hm
/-! ### 91.4 First-Law Electromechanical Damping Resolution — Why `10×` Piezo Power Is Not Perpetual Motion (Flagship 4) -/

/-- Energy dissipated per inductive voltage flip from `-V_dc` to `+gamma * V_dc`: `Q_flip_loss = (C_p * sq V_dc * (1 - sq gamma)) / 2`. -/
def m91_q_flip_loss (C_p V_dc gamma : F) : F := (C_p * sq V_dc * ((1 : F) - sq gamma)) / (2 : F)
/-- Mechanical work done by the vibrating host against backward piezoelectric force `alpha * v_p` during the open-circuit slew phase from `+gamma * V_dc` to `+V_dc`
    (exact trapezoidal midpoint integral `alpha * Δu_slew * ((gamma * V_dc + V_dc) / 2)` where `alpha * Δu_slew = (1 - gamma) * C_p * V_dc`). -/
def m91_w_mech_psshi_slew (C_p gamma V_dc : F) : F := (((1 : F) - gamma) * C_p * V_dc) * ((gamma * V_dc + V_dc) / (2 : F))
/-- Mechanical work done by the vibrating host against backward piezoelectric force `alpha * V_dc` during the DC-clamped conduction phase (`alpha * Δu_clamp = 2 * alpha *
    u_max - (1 - gamma) * C_p * V_dc`). -/
def m91_w_mech_psshi_clamp (C_p alpha_piezo u_max gamma V_dc : F) : F :=
  ((2 : F) * alpha_piezo * u_max - ((1 : F) - gamma) * C_p * V_dc) * V_dc
/-- Total half-cycle mechanical work extracted from the vibrating host in Parallel-SSHI. -/
def m91_w_mech_psshi_total (C_p alpha_piezo u_max gamma V_dc : F) : F :=
  m91_w_mech_psshi_slew C_p gamma V_dc +
    m91_w_mech_psshi_clamp C_p alpha_piezo u_max gamma V_dc
/-- Mechanical work during the open-circuit slew phase of a standard passive bridge from `-V_dc` to `+V_dc` (`(2 * C_p * V_dc) * ((-V_dc + V_dc) / 2) = 0`!). -/
def m91_w_mech_std_slew (C_p V_dc : F) : F := ((2 : F) * C_p * V_dc) * (((-V_dc) + V_dc) / (2 : F))
/-- Exact open-circuit slew work lemma: In a passive bridge, slewing `-V_dc → +V_dc` performs **zero** net mechanical braking work (`W_mech_std_slew = 0`), whereas P-SSHI
    phase-flipping to `+gamma * V_dc` before the stroke performs positive mechanical work `W_mech_psshi_slew = Q_flip_loss` rebuilding `C_p`! -/
theorem m91_electromechanical_slew_work_equals_flip_loss (C_p gamma V_dc : F) : m91_w_mech_std_slew C_p V_dc = 0 ∧ m91_w_mech_psshi_slew C_p
    gamma V_dc = m91_q_flip_loss C_p V_dc gamma := by
  refine ⟨?_, ?_⟩
  · unfold m91_w_mech_std_slew; rw [neg_add_cancel, div_eq_mul_inv (0 : F), zero_mul, mul_zero]
  · unfold m91_w_mech_psshi_slew m91_q_flip_loss
    apply eq_of_mul_right_cancel two_ne_zero
    rw [div_mul_cancel _ two_ne_zero, mul_assoc (((1 : F) - gamma) * C_p * V_dc), div_mul_cancel _ two_ne_zero]
    have h_sum : gamma * V_dc + V_dc = ((1 : F) + gamma) * V_dc := by rw [add_mul, one_mul, add_comm]
    rw [h_sum, m91_one_sub_sq_factor gamma]; unfold sq
    calc (((1 : F) - gamma) * C_p * V_dc) * (((1 : F) + gamma) * V_dc)
      _ = (C_p * (((1 : F) - gamma) * V_dc)) * (((1 : F) + gamma) * V_dc) := by
          rw [mul_comm ((1 : F) - gamma) C_p, mul_assoc C_p ((1 : F) - gamma) V_dc]
      _ = C_p * ((((1 : F) - gamma) * V_dc) * (((1 : F) + gamma) * V_dc)) := mul_assoc C_p _ _
      _ = C_p * ((((1 : F) - gamma) * ((1 : F) + gamma)) * (V_dc * V_dc)) := by
          rw [mul_mul_mul_comm ((1 : F) - gamma) V_dc ((1 : F) + gamma) V_dc]
      _ = (C_p * (V_dc * V_dc)) * (((1 : F) - gamma) * ((1 : F) + gamma)) := by
          rw [mul_comm (((1 : F) - gamma) * ((1 : F) + gamma)) (V_dc * V_dc), ← mul_assoc C_p (V_dc * V_dc)]

/-- **Flagship Theorem 4 (`invented_m91_first_law_resolution_why_10x_piezo_power_is_not_perpetual_motion`)**: **First-Law Electromechanical Damping Proof!** Extracting
    `10×` or `20×` more electrical power from the SAME mechanical displacement stroke `±u_max` (`alpha_piezo * u_max = C_p * V_oc`) does **NOT** violate conservation of
    energy: 1. Over every periodic half-cycle (`-V_dc → +V_dc`, so `ΔU_Cp = 0`), total mechanical work extracted from the vibrating host equals harvested electrical
    energy plus inductive flip dissipation **identically**: `W_mech_psshi(V_dc) = E_psshi(V_dc) + Q_flip_loss(V_dc)`! 2. Holding `v_p` at `V_dc_opt = V_oc / (1 - gamma)`
    amplifies backward piezoelectric braking force `alpha_piezo * V_dc_opt` by `2 / (1 - gamma)` over the passive optimal braking force `alpha_piezo * (V_oc / 2)`; 3. At
    `V_dc_opt`, `Q_flip_loss = ((1 + gamma) / (1 - gamma)) * E_std_max` and total mechanical work drawn from the vibration source is `W_mech_psshi(V_dc_opt) = ((3 +
    gamma) / (1 - gamma)) * E_std_max > E_psshi_max > E_std_max`! -/
theorem invented_m91_first_law_resolution_why_10x_piezo_power_is_not_perpetual_motion {C_p V_oc alpha_piezo u_max gamma : F} (hCp : (0 : F)
    < C_p) (hVoc : (0 : F) < V_oc) (h_piezo_link : alpha_piezo * u_max = C_p * V_oc) (hg0 : (0 : F) < gamma) (hg1 : gamma < 1) : (∀ V_dc :
    F, (C_p * sq V_dc) / (2 : F) - (C_p * sq (-V_dc)) / (2 : F) = 0 ∧ m91_w_mech_psshi_total C_p alpha_piezo u_max gamma V_dc = m91_e_psshi
    C_p V_oc gamma V_dc + m91_q_flip_loss C_p V_dc gamma) ∧ alpha_piezo * m91_v_dc_psshi_opt V_oc gamma = ((2 : F) / ((1 : F) - gamma)) *
    (alpha_piezo * (V_oc / (2 : F))) ∧ m91_q_flip_loss C_p (m91_v_dc_psshi_opt V_oc gamma) gamma = (((1 : F) + gamma) / ((1 : F) - gamma)) *
    m91_e_std_max C_p V_oc ∧ m91_w_mech_psshi_total C_p alpha_piezo u_max gamma (m91_v_dc_psshi_opt V_oc gamma) = (((3 : F) + gamma) / ((1 :
    F) - gamma)) * m91_e_std_max C_p V_oc ∧ m91_e_std_max C_p V_oc < m91_e_psshi_max C_p V_oc gamma ∧ m91_e_psshi_max C_p V_oc gamma <
    m91_w_mech_psshi_total C_p alpha_piezo u_max gamma (m91_v_dc_psshi_opt V_oc gamma) := by
  have h1mg_pos : (0 : F) < (1 : F) - gamma := sub_pos_of_lt hg1; have h1mg_ne : ((1 : F) - gamma) ≠ 0 := ne_of_gt h1mg_pos
  have h_std_pos : (0 : F) < m91_e_std_max C_p V_oc := by
    unfold m91_e_std_max; exact div_pos (OrderedField.mul_pos hCp (sq_pos_of_ne_zero (ne_of_gt hVoc))) two_pos
  have h_first_law : ∀ V_dc : F, (C_p * sq V_dc) / (2 : F) - (C_p * sq (-V_dc)) / (2 : F) = 0 ∧ m91_w_mech_psshi_total C_p alpha_piezo u_max
    gamma V_dc = m91_e_psshi C_p V_oc gamma V_dc + m91_q_flip_loss C_p V_dc gamma := by
    intro V_dc
    refine ⟨?_, ?_⟩
    · unfold sq; rw [neg_mul_neg, sub_self]
    · unfold m91_w_mech_psshi_total
      rw [(m91_electromechanical_slew_work_equals_flip_loss C_p gamma V_dc).2, add_comm]
      have h_clamp : m91_w_mech_psshi_clamp C_p alpha_piezo u_max gamma V_dc = m91_e_psshi C_p V_oc gamma V_dc := by
        unfold m91_w_mech_psshi_clamp m91_e_psshi
        rw [mul_assoc (2 : F) alpha_piezo u_max, h_piezo_link, ← mul_assoc (2 : F) C_p V_oc, mul_comm _ V_dc]
      rw [h_clamp]
  have h_force : alpha_piezo * m91_v_dc_psshi_opt V_oc gamma = ((2 : F) / ((1 : F) - gamma)) * (alpha_piezo * (V_oc / (2 : F))) := by
    unfold m91_v_dc_psshi_opt; apply eq_of_mul_right_cancel h1mg_ne
    calc (alpha_piezo * (V_oc / ((1 : F) - gamma))) * ((1 : F) - gamma)
      _ = alpha_piezo * ((V_oc / ((1 : F) - gamma)) * ((1 : F) - gamma)) := mul_assoc _ _ _
      _ = alpha_piezo * V_oc := by rw [div_mul_cancel V_oc h1mg_ne]
      _ = alpha_piezo * ((2 : F) * (V_oc / (2 : F))) := by rw [mul_div_cancel_left V_oc two_ne_zero]
      _ = (2 : F) * (alpha_piezo * (V_oc / (2 : F))) := by rw [← mul_assoc alpha_piezo (2 : F), mul_comm alpha_piezo (2 : F), mul_assoc]
      _ = (((2 : F) / ((1 : F) - gamma)) * ((1 : F) - gamma)) *
            (alpha_piezo * (V_oc / (2 : F))) := by
          rw [div_mul_cancel (2 : F) h1mg_ne]
      _ = (((2 : F) / ((1 : F) - gamma)) * (alpha_piezo * (V_oc / (2 : F)))) *
            ((1 : F) - gamma) := by
          rw [mul_assoc ((2 : F) / ((1 : F) - gamma)) ((1 : F) - gamma), mul_comm ((1 : F) - gamma) (alpha_piezo * (V_oc / (2 : F))),
              ← mul_assoc]
  have h_flip_opt : m91_q_flip_loss C_p (m91_v_dc_psshi_opt V_oc gamma) gamma = (((1 : F) + gamma) / ((1 : F) - gamma)) * m91_e_std_max C_p
    V_oc := by
    unfold m91_q_flip_loss m91_v_dc_psshi_opt m91_e_std_max; rw [m91_one_sub_sq_factor gamma]
    apply eq_of_mul_right_cancel two_ne_zero; rw [div_mul_cancel _ two_ne_zero]
    have h_rhs2 : ((((1 : F) + gamma) / ((1 : F) - gamma)) * ((C_p * sq V_oc) / (2 : F))) * (2 : F) = (((1 : F) + gamma) / ((1 : F) -
      gamma)) * (C_p * sq V_oc) := by
      rw [mul_assoc, div_mul_cancel _ two_ne_zero]
    rw [h_rhs2]; apply eq_of_mul_right_cancel h1mg_ne
    have h_sq_div : sq (V_oc / ((1 : F) - gamma)) * (((1 : F) - gamma) * ((1 : F) - gamma)) = sq V_oc := by
      unfold sq; rw [mul_mul_mul_comm (V_oc / ((1 : F) - gamma)) (V_oc / ((1 : F) - gamma)), div_mul_cancel V_oc h1mg_ne]
    calc ((C_p * sq (V_oc / ((1 : F) - gamma)) *
            (((1 : F) - gamma) * ((1 : F) + gamma))) * ((1 : F) - gamma))
      _ = C_p * ((sq (V_oc / ((1 : F) - gamma)) *
            (((1 : F) - gamma) * ((1 : F) - gamma))) * ((1 : F) + gamma)) := by
          rw [mul_assoc (C_p * sq (V_oc / ((1 : F) - gamma))), mul_assoc C_p (sq (V_oc / ((1 : F) - gamma))),
              mul_assoc ((1 : F) - gamma) ((1 : F) + gamma) ((1 : F) - gamma), mul_comm ((1 : F) + gamma) ((1 : F) - gamma),
              ← mul_assoc ((1 : F) - gamma) ((1 : F) - gamma) ((1 : F) + gamma), ← mul_assoc (sq (V_oc / ((1 : F) - gamma)))]
      _ = ((1 : F) + gamma) * (C_p * sq V_oc) := by
          rw [h_sq_div, mul_comm (sq V_oc) ((1 : F) + gamma), ← mul_assoc C_p ((1 : F) + gamma), mul_comm C_p ((1 : F) + gamma), mul_assoc]
      _ = ((((1 : F) + gamma) / ((1 : F) - gamma)) * ((1 : F) - gamma)) * (C_p * sq V_oc) := by rw [div_mul_cancel _ h1mg_ne]
      _ = ((((1 : F) + gamma) / ((1 : F) - gamma)) * (C_p * sq V_oc)) * ((1 : F) - gamma) := by
          rw [mul_assoc (((1 : F) + gamma) / ((1 : F) - gamma)) ((1 : F) - gamma), mul_comm ((1 : F) - gamma) (C_p * sq V_oc), ← mul_assoc]
  have h_gain := invented_m91_parallel_sshi_unbounded_power_gain_over_standard_rectifier hCp hVoc hg0 hg1
  have h_w_opt : m91_w_mech_psshi_total C_p alpha_piezo u_max gamma (m91_v_dc_psshi_opt V_oc gamma) = (((3 : F) + gamma) / ((1 : F) -
    gamma)) * m91_e_std_max C_p V_oc := by
    rw [(h_first_law (m91_v_dc_psshi_opt V_oc gamma)).2, h_gain.2.1, h_gain.2.2.2.1, h_flip_opt, ← add_mul]
    have h_frac : (2 : F) / ((1 : F) - gamma) + ((1 : F) + gamma) / ((1 : F) - gamma) = ((3 : F) + gamma) / ((1 : F) - gamma) := by
      apply eq_of_mul_right_cancel h1mg_ne
      rw [add_mul, div_mul_cancel _ h1mg_ne, div_mul_cancel _ h1mg_ne, div_mul_cancel _ h1mg_ne, ← add_assoc (2 : F) 1 gamma]; rfl
    rw [h_frac]
  refine ⟨h_first_law, h_force, h_flip_opt, h_w_opt, ?_, ?_⟩
  · rw [h_gain.2.2.2.1]
    have h_gt1 : (1 : F) < (2 : F) / ((1 : F) - gamma) := by
      apply (m91_lt_div_iff_mul_lt h1mg_pos).mpr; rw [one_mul]
      have h1 : (1 : F) - gamma < 1 := by
        apply lt_of_sub_pos; rw [sub_eq_add_neg (1 : F), neg_sub, add_comm (1 : F), sub_add_cancel]; exact hg0
      have h12 : (1 : F) < 2 := m91_lt_add_of_pos_right (1 : F) m91_one_pos; exact OrderedField.lt_trans h1 h12
    have hm := mul_lt_mul_of_pos_right h_gt1 h_std_pos; rw [one_mul] at hm; exact hm
  · rw [(h_first_law (m91_v_dc_psshi_opt V_oc gamma)).2, h_gain.2.1]
    have h_q_pos : (0 : F) < m91_q_flip_loss C_p (m91_v_dc_psshi_opt V_oc gamma) gamma := by
      rw [h_flip_opt]
      exact OrderedField.mul_pos
        (div_pos (add_pos m91_one_pos hg0) h1mg_pos) h_std_pos
    exact m91_lt_add_of_pos_right (m91_e_psshi_max C_p V_oc gamma) h_q_pos

/-! ### 91.5 Series-SSHI (`S-SSHI`) Direct Inductive Charge Shot onto DC Bus (Flagship 5) -/

/-- Periodic steady-state pre-switch peak voltage across `C_p` in Series-SSHI (`S-SSHI`): `v_init = (2 * V_oc - (1 + gamma) * V_dc) / (1 - gamma)`. -/
def m91_v_ssshi_init (V_oc gamma V_dc : F) : F := ((2 : F) * V_oc - ((1 : F) + gamma) * V_dc) / ((1 : F) - gamma)
/-- Periodic steady-state post-switch voltage across `C_p` in Series-SSHI (`S-SSHI`): `v_final = ((1 + gamma) * V_dc - 2 * gamma * V_oc) / (1 - gamma)`. -/
def m91_v_ssshi_final (V_oc gamma V_dc : F) : F := (((1 : F) + gamma) * V_dc - (2 : F) * gamma * V_oc) / ((1 : F) - gamma)
/-- Charge shot directly onto the DC storage bus `V_dc` during the S-SSHI resonant flip: `Q_ssshi = C_p * (v_init - v_final)`. -/
def m91_q_ssshi_shot (C_p V_oc gamma V_dc : F) : F := C_p * (m91_v_ssshi_init V_oc gamma V_dc - m91_v_ssshi_final V_oc gamma V_dc)
/-- Harvested half-cycle DC energy in Series-SSHI (`S-SSHI`): `E_ssshi(V_dc) = V_dc * Q_ssshi`. -/
def m91_e_ssshi (C_p V_oc gamma V_dc : F) : F := V_dc * m91_q_ssshi_shot C_p V_oc gamma V_dc
/-- Optimal Series-SSHI DC bus voltage `V_dc_ssshi_opt = V_oc / 2`. -/
def m91_v_dc_ssshi_opt (V_oc : F) : F := V_oc / (2 : F)
/-- Maximum Series-SSHI harvested half-cycle DC energy: `E_ssshi_max = ((1 + gamma) / (1 - gamma)) * ((C_p * sq V_oc) / 2)`. -/
def m91_e_ssshi_max (C_p V_oc gamma : F) : F := (((1 : F) + gamma) / ((1 : F) - gamma)) * m91_e_std_max C_p V_oc
/-- Exact periodic steady-state S-SSHI voltage solution and charge-shot derivation: `v_init` and `v_final` satisfy both periodic open-circuit stroke antisymmetry `v_init
    + v_final = 2 * V_oc` and series inductive inversion around `+V_dc` (`v_final - V_dc = -gamma * (v_init - V_dc)`), yielding `Q_ssshi = ((1 + gamma) / (1 - gamma)) *
    (2 * C_p * (V_oc - V_dc))`. -/
theorem m91_ssshi_periodic_voltage_extremum_solution (C_p V_oc gamma V_dc : F) (h1mg : ((1 : F) - gamma) ≠ 0) : m91_v_ssshi_init V_oc gamma
    V_dc + m91_v_ssshi_final V_oc gamma V_dc = (2 : F) * V_oc ∧ m91_v_ssshi_final V_oc gamma V_dc - V_dc = -(gamma * (m91_v_ssshi_init V_oc
    gamma V_dc - V_dc)) ∧ m91_q_ssshi_shot C_p V_oc gamma V_dc = (((1 : F) + gamma) / ((1 : F) - gamma)) * ((2 : F) * C_p * (V_oc - V_dc))
    := by
  have h_sum : m91_v_ssshi_init V_oc gamma V_dc + m91_v_ssshi_final V_oc gamma V_dc = (2 : F) * V_oc := by
    unfold m91_v_ssshi_init m91_v_ssshi_final; apply eq_of_mul_right_cancel h1mg
    rw [add_mul, div_mul_cancel _ h1mg, div_mul_cancel _ h1mg,
        sub_add_sub_cancel ((2 : F) * V_oc) (((1 : F) + gamma) * V_dc) ((2 : F) * gamma * V_oc)]
    calc (2 : F) * V_oc - (2 : F) * gamma * V_oc
      _ = ((2 : F) * V_oc) * 1 - ((2 : F) * V_oc) * gamma := by
          rw [mul_one, mul_assoc (2 : F) gamma V_oc, mul_comm gamma V_oc, ← mul_assoc (2 : F) V_oc gamma]
      _ = ((2 : F) * V_oc) * ((1 : F) - gamma) := (mul_sub _ _ _).symm
  have h_init_sub : m91_v_ssshi_init V_oc gamma V_dc - V_dc = ((2 : F) * (V_oc - V_dc)) / ((1 : F) - gamma) := by
    unfold m91_v_ssshi_init; apply eq_of_mul_right_cancel h1mg; rw [sub_mul, div_mul_cancel _ h1mg, div_mul_cancel _ h1mg]
    have h_v : ((1 : F) + gamma) * V_dc + V_dc * ((1 : F) - gamma) = (2 : F) * V_dc := by
      rw [mul_comm V_dc ((1 : F) - gamma), ← add_mul ((1 : F) + gamma) ((1 : F) - gamma) V_dc, sub_eq_add_neg (1 : F) gamma,
          add_add_add_comm (1 : F) gamma 1 (-gamma), add_neg_cancel, add_zero]
      rfl
    rw [sub_eq_add_neg (((2 : F) * V_oc) - (((1 : F) + gamma) * V_dc)), sub_eq_add_neg ((2 : F) * V_oc) (((1 : F) + gamma) * V_dc),
        add_assoc ((2 : F) * V_oc), ← neg_add, h_v, ← sub_eq_add_neg, ← mul_sub]
  have h_final_sub : m91_v_ssshi_final V_oc gamma V_dc - V_dc = -((2 : F) * gamma * (V_oc - V_dc)) / ((1 : F) - gamma) := by
    unfold m91_v_ssshi_final; apply eq_of_mul_right_cancel h1mg; rw [sub_mul, div_mul_cancel _ h1mg, div_mul_cancel _ h1mg]
    have h_v : ((1 : F) + gamma) * V_dc - V_dc * ((1 : F) - gamma) = (2 : F) * gamma * V_dc := by
      rw [mul_comm V_dc ((1 : F) - gamma), ← sub_mul ((1 : F) + gamma) ((1 : F) - gamma) V_dc]
      have h2g : ((1 : F) + gamma) - ((1 : F) - gamma) = (2 : F) * gamma := by
        rw [sub_eq_add_neg ((1 : F) + gamma), neg_sub, add_comm (1 : F) gamma, add_assoc gamma 1 (gamma - 1), add_comm (1 : F) (gamma - 1),
            sub_add_cancel, ← m91_two_mul]
      rw [h2g]
    calc (((1 : F) + gamma) * V_dc - (2 : F) * gamma * V_oc) - V_dc * ((1 : F) - gamma)
      _ = (((1 : F) + gamma) * V_dc - V_dc * ((1 : F) - gamma)) - (2 : F) * gamma * V_oc := by
          rw [sub_eq_add_neg, sub_eq_add_neg (((1 : F) + gamma) * V_dc), add_assoc (((1 : F) + gamma) * V_dc),
              add_comm (-((2 : F) * gamma * V_oc)) (-(V_dc * ((1 : F) - gamma))), ← add_assoc, ← sub_eq_add_neg, ← sub_eq_add_neg]
      _ = (2 : F) * gamma * V_dc - (2 : F) * gamma * V_oc := by rw [h_v]
      _ = -((2 : F) * gamma * (V_oc - V_dc)) := by rw [← mul_sub ((2 : F) * gamma) V_dc V_oc, ← neg_sub V_oc V_dc, mul_neg]
  have h_inv : m91_v_ssshi_final V_oc gamma V_dc - V_dc = -(gamma * (m91_v_ssshi_init V_oc gamma V_dc - V_dc)) := by
    rw [h_init_sub, h_final_sub]; apply eq_of_mul_right_cancel h1mg
    rw [div_mul_cancel _ h1mg, neg_mul, mul_assoc gamma, div_mul_cancel _ h1mg, ← mul_assoc gamma (2 : F), mul_comm gamma (2 : F)]
  refine ⟨h_sum, h_inv, ?_⟩
  unfold m91_q_ssshi_shot
  have h_diff_v : m91_v_ssshi_init V_oc gamma V_dc - m91_v_ssshi_final V_oc gamma V_dc = (((1 : F) + gamma) / ((1 : F) - gamma)) * ((2 : F)
    * (V_oc - V_dc)) := by
    calc m91_v_ssshi_init V_oc gamma V_dc - m91_v_ssshi_final V_oc gamma V_dc
      _ = (m91_v_ssshi_init V_oc gamma V_dc - V_dc) -
            (m91_v_ssshi_final V_oc gamma V_dc - V_dc) := by
          rw [sub_eq_add_neg (m91_v_ssshi_init V_oc gamma V_dc - V_dc), neg_sub, sub_add_sub_cancel]
      _ = (m91_v_ssshi_init V_oc gamma V_dc - V_dc) +
            gamma * (m91_v_ssshi_init V_oc gamma V_dc - V_dc) := by
          rw [h_inv, sub_eq_add_neg, neg_neg]
      _ = ((1 : F) + gamma) * (m91_v_ssshi_init V_oc gamma V_dc - V_dc) := by rw [add_mul, one_mul]
      _ = ((1 : F) + gamma) * (((2 : F) * (V_oc - V_dc)) / ((1 : F) - gamma)) := by rw [h_init_sub]
      _ = (((1 : F) + gamma) / ((1 : F) - gamma)) * ((2 : F) * (V_oc - V_dc)) := by
          rw [div_eq_mul_inv ((2 : F) * (V_oc - V_dc)), ← mul_assoc ((1 : F) + gamma) ((2 : F) * (V_oc - V_dc)),
              mul_comm (((1 : F) + gamma) * ((2 : F) * (V_oc - V_dc))), ← mul_assoc, mul_comm (inv ((1 : F) - gamma)) ((1 : F) + gamma),
              ← div_eq_mul_inv]
  rw [h_diff_v, ← mul_assoc C_p (((1 : F) + gamma) / ((1 : F) - gamma)), mul_comm C_p (((1 : F) + gamma) / ((1 : F) - gamma)),
      mul_assoc (((1 : F) + gamma) / ((1 : F) - gamma)) C_p, ← mul_assoc C_p (2 : F), mul_comm C_p (2 : F)]

/-- **Flagship Theorem 5 (`invented_m91_series_sshi_direct_inductive_charge_shot_onto_dc_bus`)**: In **Series-SSHI (`S-SSHI`)**, where `C_p` remains open-circuit
    throughout the mechanical stroke (`v_init + v_final = 2 * V_oc`) and discharges through `L_sw` in series with DC bus `V_dc` at the displacement extrema (`v_final -
    V_dc = -gamma * (v_init - V_dc)`): 1. Harvested half-cycle charge-shot energy equals `E_ssshi(V_dc) = ((1 + gamma) / (1 - gamma)) * ((2 * C_p * V_dc) * (V_oc -
    V_dc))`; 2. `V_dc_ssshi_opt = V_oc / 2` uniquely maximizes `E_ssshi(V_dc)` at `E_ssshi_max = ((1 + gamma) / (1 - gamma)) * ((C_p * sq V_oc) / 2)`; 3. `E_ssshi_max >
    E_std_max` for all `0 < gamma < 1` (with exact parallel-vs-series gap `E_psshi_max - E_ssshi_max = E_std_max > 0`)! -/
theorem invented_m91_series_sshi_direct_inductive_charge_shot_onto_dc_bus {C_p V_oc gamma : F} (hCp : (0 : F) < C_p) (hVoc : (0 : F) < V_oc)
    (hg0 : (0 : F) < gamma) (hg1 : gamma < 1) : (∀ V_dc : F, m91_v_ssshi_final V_oc gamma V_dc - V_dc = -(gamma * (m91_v_ssshi_init V_oc
    gamma V_dc - V_dc)) ∧ m91_e_ssshi C_p V_oc gamma V_dc = (((1 : F) + gamma) / ((1 : F) - gamma)) * m91_e_std_active C_p V_oc V_dc) ∧ (∀
    V_dc : F, m91_e_ssshi C_p V_oc gamma V_dc ≤ m91_e_ssshi_max C_p V_oc gamma) ∧ m91_e_ssshi C_p V_oc gamma (m91_v_dc_ssshi_opt V_oc) =
    m91_e_ssshi_max C_p V_oc gamma ∧ (∀ V_dc : F, V_dc ≠ m91_v_dc_ssshi_opt V_oc → m91_e_ssshi C_p V_oc gamma V_dc < m91_e_ssshi_max C_p
    V_oc gamma) ∧ m91_e_std_max C_p V_oc < m91_e_ssshi_max C_p V_oc gamma ∧ m91_e_psshi_max C_p V_oc gamma - m91_e_ssshi_max C_p V_oc gamma
    = m91_e_std_max C_p V_oc := by
  have hCp_ne : C_p ≠ 0 := ne_of_gt hCp; have h1mg_pos : (0 : F) < (1 : F) - gamma := sub_pos_of_lt hg1
  have h1mg_ne : ((1 : F) - gamma) ≠ 0 := ne_of_gt h1mg_pos
  have h_gain_pos : (0 : F) < ((1 : F) + gamma) / ((1 : F) - gamma) := div_pos (add_pos m91_one_pos hg0) h1mg_pos
  have h2Cp_pos : (0 : F) < (2 : F) * C_p := OrderedField.mul_pos two_pos hCp
  have h_std_pos : (0 : F) < m91_e_std_max C_p V_oc := by
    unfold m91_e_std_max; exact div_pos (OrderedField.mul_pos hCp (sq_pos_of_ne_zero (ne_of_gt hVoc))) two_pos
  have h_e_form : ∀ V_dc : F, m91_e_ssshi C_p V_oc gamma V_dc = (((1 : F) + gamma) / ((1 : F) - gamma)) * m91_e_std_active C_p V_oc V_dc :=
    by
    intro V_dc; unfold m91_e_ssshi m91_e_std_active
    rw [(m91_ssshi_periodic_voltage_extremum_solution C_p V_oc gamma V_dc h1mg_ne).2.2,
        ← mul_assoc V_dc (((1 : F) + gamma) / ((1 : F) - gamma)), mul_comm V_dc (((1 : F) + gamma) / ((1 : F) - gamma)),
        mul_assoc (((1 : F) + gamma) / ((1 : F) - gamma)) V_dc, ← mul_assoc V_dc ((2 : F) * C_p), mul_comm V_dc ((2 : F) * C_p)]
  refine ⟨fun V_dc =>
            ⟨(m91_ssshi_periodic_voltage_extremum_solution C_p V_oc gamma V_dc h1mg_ne).2.1,
             h_e_form V_dc⟩,
          ?_, ?_, ?_, ?_, ?_⟩
  · intro V_dc
    rw [h_e_form V_dc]; unfold m91_e_ssshi_max; apply hyst_sub_nonneg_iff.mp; rw [← mul_sub (((1 : F) + gamma) / ((1 : F) - gamma))]
    unfold m91_e_std_max m91_e_std_active; rw [m91_std_rectifier_completion_of_square C_p V_oc V_dc hCp_ne]
    exact mul_nonneg (le_of_lt h_gain_pos) (mul_nonneg (le_of_lt h2Cp_pos) (sq_nonneg _))
  · rw [h_e_form (m91_v_dc_ssshi_opt V_oc)]
    unfold m91_e_ssshi_max m91_v_dc_ssshi_opt
    have h_eq : m91_e_std_active C_p V_oc (V_oc / (2 : F)) = m91_e_std_max C_p V_oc := by
      apply Eq.symm; apply sub_eq_zero_iff.mp
      unfold m91_e_std_max m91_e_std_active; rw [m91_std_rectifier_completion_of_square C_p V_oc (V_oc / (2 : F)) hCp_ne, sub_self]
      unfold sq; rw [mul_zero, mul_zero]
    rw [h_eq]
  · intro V_dc hne
    rw [h_e_form V_dc]; unfold m91_e_ssshi_max; apply mul_lt_mul_of_pos_left _ h_gain_pos; apply lt_of_sub_pos
    unfold m91_e_std_max m91_e_std_active; rw [m91_std_rectifier_completion_of_square C_p V_oc V_dc hCp_ne]
    exact OrderedField.mul_pos h2Cp_pos
      (sq_pos_of_ne_zero (fun hz => hne (sub_eq_zero_iff.mp hz)))
  · unfold m91_e_ssshi_max
    have h_gt1 : (1 : F) < ((1 : F) + gamma) / ((1 : F) - gamma) := by
      apply (m91_lt_div_iff_mul_lt h1mg_pos).mpr; rw [one_mul]; apply lt_of_sub_pos
      have h_diff : ((1 : F) + gamma) - ((1 : F) - gamma) = (2 : F) * gamma := by
        rw [sub_eq_add_neg ((1 : F) + gamma), neg_sub, add_comm (1 : F) gamma, add_assoc gamma 1 (gamma - 1), add_comm (1 : F) (gamma - 1),
            sub_add_cancel, ← m91_two_mul]
      rw [h_diff]; exact OrderedField.mul_pos two_pos hg0
    have hm := mul_lt_mul_of_pos_right h_gt1 h_std_pos; rw [one_mul] at hm; exact hm
  · have h_p :=
      (invented_m91_parallel_sshi_unbounded_power_gain_over_standard_rectifier
        hCp hVoc hg0 hg1).2.2.2.1
    rw [h_p]; unfold m91_e_ssshi_max; rw [← sub_mul]
    have h_one : (2 : F) / ((1 : F) - gamma) - ((1 : F) + gamma) / ((1 : F) - gamma) = 1 := by
      apply eq_of_mul_right_cancel h1mg_ne; rw [sub_mul, div_mul_cancel _ h1mg_ne, div_mul_cancel _ h1mg_ne, one_mul]
      show ((1 : F) + 1) - ((1 : F) + gamma) = (1 : F) - gamma
      rw [sub_eq_add_neg ((1 : F) + 1), neg_add, add_add_add_comm (1 : F) 1 (-1) (-gamma), add_neg_cancel, zero_add, ← sub_eq_add_neg]
    rw [h_one, one_mul]

/-! ### 91.6 Synchronous Electric Charge Extraction (`SECE`) `4×` Load-Independent Power (Flagship 6) -/

/-- Peak electrostatic energy accumulated on open-circuit `C_p` over a full mechanical half-cycle stroke from `0` to `2 * V_oc`: `U_sece_peak = (C_p * sq (2 * V_oc)) /
    2`. -/
def m91_u_sece_peak (C_p V_oc : F) : F := (C_p * sq ((2 : F) * V_oc)) / (2 : F)
/-- Flyback freewheeling duration over which `L_sw` discharges linearly from `i_peak` to `0` into DC bus voltage `V_dc > 0`: `dt_fw = (L_sw * i_peak) / V_dc`. -/
def m91_dt_sece_freewheel (L_sw i_peak V_dc : F) : F := (L_sw * i_peak) / V_dc
/-- Charge delivered to DC load `(V_dc, R_load)` during SECE flyback freewheeling at average current `i_peak / 2`: `Q_sece = dt_fw * (i_peak / 2)`. -/
def m91_q_sece_delivered (L_sw i_peak V_dc _R_load : F) : F := m91_dt_sece_freewheel L_sw i_peak V_dc * (i_peak / (2 : F))
/-- Harvested half-cycle DC energy delivered by SECE to load `(V_dc, R_load)`. -/
def m91_e_sece_harvested (L_sw i_peak V_dc R_load : F) : F := V_dc * m91_q_sece_delivered L_sw i_peak V_dc R_load
/-- Exact fourfold electrostatic storage identity: `(C_p * sq (2 * V_oc)) / 2 = 2 * C_p * sq V_oc = 4 * E_std_max`. -/
theorem m91_sece_peak_open_circuit_energy_fourfold (C_p V_oc : F) : m91_u_sece_peak C_p V_oc = (2 : F) * C_p * sq V_oc ∧ m91_u_sece_peak C_p
    V_oc = (4 : F) * m91_e_std_max C_p V_oc := by
  unfold m91_u_sece_peak m91_e_std_max sq
  have h4 : ((2 : F) * V_oc) * ((2 : F) * V_oc) = (4 : F) * (V_oc * V_oc) := by rw [mul_mul_mul_comm (2 : F) V_oc 2 V_oc, m91_two_mul_two]
  have h1 : (C_p * (((2 : F) * V_oc) * ((2 : F) * V_oc))) / (2 : F) = (2 : F) * C_p * (V_oc * V_oc) := by
    rw [h4]; apply eq_of_mul_right_cancel two_ne_zero; rw [div_mul_cancel _ two_ne_zero]
    calc C_p * ((4 : F) * (V_oc * V_oc))
      _ = (C_p * ((2 : F) * 2)) * (V_oc * V_oc) := by rw [← m91_two_mul_two, mul_assoc C_p ((2 : F) * 2)]
      _ = ((2 : F) * ((2 : F) * C_p)) * (V_oc * V_oc) := by rw [mul_comm C_p ((2 : F) * 2), mul_assoc (2 : F) 2 C_p]
      _ = (((2 : F) * C_p) * (V_oc * V_oc)) * (2 : F) := by rw [mul_assoc (2 : F) ((2 : F) * C_p) (V_oc * V_oc), mul_comm (2 : F)]
  refine ⟨h1, ?_⟩
  rw [h1]; apply eq_of_mul_right_cancel two_ne_zero
  calc (((2 : F) * C_p) * (V_oc * V_oc)) * (2 : F)
    _ = (2 : F) * (((2 : F) * C_p) * (V_oc * V_oc)) := mul_comm _ _
    _ = ((2 : F) * 2) * (C_p * (V_oc * V_oc)) := by rw [mul_assoc (2 : F) C_p (V_oc * V_oc), ← mul_assoc (2 : F) 2 (C_p * (V_oc * V_oc))]
    _ = (4 : F) * (C_p * (V_oc * V_oc)) := by rw [m91_two_mul_two]
    _ = ((4 : F) * ((C_p * (V_oc * V_oc)) / (2 : F))) * (2 : F) := by rw [mul_assoc (4 : F), div_mul_cancel _ two_ne_zero]

/-- **Flagship Theorem 6 (`invented_m91_synchronous_electric_charge_extraction_sece_load_independent_power`)**: In **Synchronous Electric Charge Extraction (`SECE`)**: 1.
    At displacement extremum, `C_p` transfers `100%` of its peak electrostatic energy `(C_p * sq (2 * V_oc)) / 2 = 2 * C_p * sq V_oc` into `L_sw` at quarter-period
    `i_peak` (`(L_sw * sq i_peak) / 2 = (C_p * sq (2 * V_oc)) / 2`), resetting `v_p = 0`; 2. `L_sw` freewheels `100%` of that magnetic energy into **ANY** arbitrary DC
    load voltage `V_dc > 0` and resistance `R_load > 0`, harvesting **`4 * E_std_max` (`400%` power!)**; 3. Harvested SECE energy is **100% independent of both `V_dc` and
    `R_load`**! -/
theorem invented_m91_synchronous_electric_charge_extraction_sece_load_independent_power {C_p L_sw V_oc i_peak : F} (h_quarter_transfer :
    (L_sw * sq i_peak) / (2 : F) = m91_u_sece_peak C_p V_oc) : m91_u_sece_peak C_p V_oc = (2 : F) * C_p * sq V_oc ∧ (∀ V_dc R_load : F, (0 :
    F) < V_dc → (0 : F) < R_load → m91_e_sece_harvested L_sw i_peak V_dc R_load = (4 : F) * m91_e_std_max C_p V_oc) ∧ (∀ V_dc1 R_load1 V_dc2
    R_load2 : F, (0 : F) < V_dc1 → (0 : F) < R_load1 → (0 : F) < V_dc2 → (0 : F) < R_load2 → m91_e_sece_harvested L_sw i_peak V_dc1 R_load1
    = m91_e_sece_harvested L_sw i_peak V_dc2 R_load2) := by
  have h_four := m91_sece_peak_open_circuit_energy_fourfold C_p V_oc
  have h_eval : ∀ V_dc R_load : F, (0 : F) < V_dc → (0 : F) < R_load → m91_e_sece_harvested L_sw i_peak V_dc R_load = (4 : F) *
    m91_e_std_max C_p V_oc := by
    intro V_dc R_load hVdc _; unfold m91_e_sece_harvested m91_q_sece_delivered m91_dt_sece_freewheel
    rw [← mul_assoc V_dc ((L_sw * i_peak) / V_dc), mul_div_cancel_left (L_sw * i_peak) (ne_of_gt hVdc)]
    have h_mag : (L_sw * i_peak) * (i_peak / (2 : F)) = (L_sw * sq i_peak) / (2 : F) := by
      unfold sq; rw [div_eq_mul_inv i_peak (2 : F), ← mul_assoc (L_sw * i_peak) i_peak, mul_assoc L_sw i_peak i_peak, ← div_eq_mul_inv]
    rw [h_mag, h_quarter_transfer, h_four.2]
  refine ⟨h_four.1, h_eval, ?_⟩
  intro V_dc1 R_load1 V_dc2 R_load2 hV1 hR1 hV2 hR2; rw [h_eval V_dc1 R_load1 hV1 hR1, h_eval V_dc2 R_load2 hV2 hR2]

/-! ### 91.7 Implicit-Midpoint `R_sw - L_sw - C_p` Derivation of Passive Inversion Factor `gamma` (Flagship 7) -/

/-- Exact passive SSHI voltage-inversion factor emerging from the 2-substep implicit-midpoint `R_sw - L_sw - C_p` commutator at `sq dt_sub = 4 * L_sw * C_p`: `gamma =
    (dt_sub - R_sw * C_p) / (dt_sub + R_sw * C_p)`. -/
def m91_gamma_midpoint_esr (dt_sub R_sw C_p : F) : F := (dt_sub - R_sw * C_p) / (dt_sub + R_sw * C_p)
/-- Quarter-period midpoint peak inductor current `i_1 = (2 * C_p * v_0) / (dt_sub + R_sw * C_p)`. -/
def m91_rlc_midpoint_i1 (dt_sub R_sw C_p v_0 : F) : F := ((2 : F) * C_p * v_0) / (dt_sub + R_sw * C_p)
/-- Quarter-period residual capacitor voltage `v_1 = ((R_sw * C_p) / (dt_sub + R_sw * C_p)) * v_0`. -/
def m91_rlc_midpoint_v1 (dt_sub R_sw C_p v_0 : F) : F := ((R_sw * C_p) / (dt_sub + R_sw * C_p)) * v_0
/-- Half-period post-flip capacitor voltage `v_2 = -(gamma * v_0)`. -/
def m91_rlc_midpoint_v2 (dt_sub R_sw C_p v_0 : F) : F := -(m91_gamma_midpoint_esr dt_sub R_sw C_p * v_0)
/-- Predicate stating that `(v_a, i_a) → (v_b, i_b)` satisfies the implicit-midpoint discrete `R_sw - L_sw - C_p` capacitor continuity and Faraday-Ohm loop equations over
    step `dt_sub`. -/
def m91_is_implicit_midpoint_rlc_step
    (dt_sub R_sw L_sw C_p v_a i_a v_b i_b : F) : Prop :=
  C_p * (v_b - v_a) = -(dt_sub * ((i_b + i_a) / (2 : F))) ∧
  L_sw * (i_b - i_a) =
    dt_sub * ((v_b + v_a) / (2 : F) - R_sw * ((i_b + i_a) / (2 : F)))
/-- Substep-1 exact verification for implicit-midpoint `R_sw - L_sw - C_p` starting from `(v_0, 0)` at natural resonant half-period tuning `sq dt_sub = 4 * L_sw * C_p`. -/
theorem m91_implicit_midpoint_rlc_substep1 {dt_sub R_sw L_sw C_p : F} (h_dt : (0 : F) < dt_sub) (h_R : (0 : F) < R_sw) (h_C : (0 : F) < C_p)
    (h_res : sq dt_sub = (4 : F) * L_sw * C_p) (v_0 : F) : m91_is_implicit_midpoint_rlc_step dt_sub R_sw L_sw C_p v_0 0 (m91_rlc_midpoint_v1
    dt_sub R_sw C_p v_0) (m91_rlc_midpoint_i1 dt_sub R_sw C_p v_0) := by
  have hD_pos : (0 : F) < dt_sub + R_sw * C_p := add_pos h_dt (OrderedField.mul_pos h_R h_C)
  have hD_ne : dt_sub + R_sw * C_p ≠ 0 := ne_of_gt hD_pos; have hC_ne : C_p ≠ 0 := ne_of_gt h_C
  have h_v1_sub : m91_rlc_midpoint_v1 dt_sub R_sw C_p v_0 - v_0 = -((dt_sub / (dt_sub + R_sw * C_p)) * v_0) := by
    unfold m91_rlc_midpoint_v1; apply eq_of_mul_right_cancel hD_ne
    rw [sub_mul, neg_mul, mul_comm ((R_sw * C_p) / (dt_sub + R_sw * C_p)) v_0, mul_assoc v_0, div_mul_cancel _ hD_ne,
        mul_comm (dt_sub / (dt_sub + R_sw * C_p)) v_0, mul_assoc v_0, div_mul_cancel _ hD_ne,
        ← mul_sub v_0 (R_sw * C_p) (dt_sub + R_sw * C_p)]
    have h_s : R_sw * C_p - (dt_sub + R_sw * C_p) = -dt_sub := by
      rw [sub_eq_add_neg, neg_add, add_comm (-dt_sub) (-(R_sw * C_p)), ← add_assoc, add_neg_cancel, zero_add]
    rw [h_s, mul_neg]
  have h_i1_half : (m91_rlc_midpoint_i1 dt_sub R_sw C_p v_0 + 0) / (2 : F) = (C_p * v_0) / (dt_sub + R_sw * C_p) := by
    rw [add_zero]; unfold m91_rlc_midpoint_i1; apply eq_of_mul_right_cancel two_ne_zero; rw [div_mul_cancel _ two_ne_zero]
    apply eq_of_mul_right_cancel hD_ne
    rw [div_mul_cancel _ hD_ne, mul_assoc (((C_p * v_0) / (dt_sub + R_sw * C_p))) 2, mul_comm (2 : F) (dt_sub + R_sw * C_p), ← mul_assoc,
        div_mul_cancel _ hD_ne, mul_comm (C_p * v_0) (2 : F), ← mul_assoc]
  have h_cap : C_p * (m91_rlc_midpoint_v1 dt_sub R_sw C_p v_0 - v_0) = -(dt_sub * ((m91_rlc_midpoint_i1 dt_sub R_sw C_p v_0 + 0) / (2 : F)))
    := by
    rw [h_v1_sub, h_i1_half, mul_neg]; apply congrArg Neg.neg; apply eq_of_mul_right_cancel hD_ne
    rw [mul_assoc C_p, mul_comm (dt_sub / (dt_sub + R_sw * C_p)) v_0, mul_assoc v_0, div_mul_cancel _ hD_ne, mul_assoc dt_sub,
        div_mul_cancel _ hD_ne, ← mul_assoc C_p v_0 dt_sub, mul_comm (C_p * v_0) dt_sub]
  refine ⟨h_cap, ?_⟩
  rw [sub_zero]
  have h_r_cancel : R_sw * ((m91_rlc_midpoint_i1 dt_sub R_sw C_p v_0 + 0) / (2 : F)) = m91_rlc_midpoint_v1 dt_sub R_sw C_p v_0 := by
    rw [h_i1_half]; unfold m91_rlc_midpoint_v1; apply eq_of_mul_right_cancel hD_ne
    rw [mul_assoc R_sw, div_mul_cancel _ hD_ne, mul_comm ((R_sw * C_p) / (dt_sub + R_sw * C_p)) v_0, mul_assoc v_0, div_mul_cancel _ hD_ne,
        ← mul_assoc R_sw C_p v_0, mul_comm (R_sw * C_p) v_0]
  rw [h_r_cancel]
  have h_vmid : (m91_rlc_midpoint_v1 dt_sub R_sw C_p v_0 + v_0) / (2 : F) - m91_rlc_midpoint_v1 dt_sub R_sw C_p v_0 = (v_0 -
    m91_rlc_midpoint_v1 dt_sub R_sw C_p v_0) / (2 : F) := by
    apply eq_of_mul_right_cancel two_ne_zero
    rw [sub_mul, div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero, m91_mul_two,
        add_comm (m91_rlc_midpoint_v1 dt_sub R_sw C_p v_0) v_0, sub_eq_add_neg (v_0 + m91_rlc_midpoint_v1 dt_sub R_sw C_p v_0), neg_add,
        add_assoc v_0, ← add_assoc (m91_rlc_midpoint_v1 dt_sub R_sw C_p v_0), add_neg_cancel, zero_add, ← sub_eq_add_neg]
  rw [h_vmid]; apply eq_of_mul_right_cancel (mul_ne_zero four_ne_zero hC_ne)
  have h_lhs : (L_sw * m91_rlc_midpoint_i1 dt_sub R_sw C_p v_0) * ((4 : F) * C_p) = (sq dt_sub) * m91_rlc_midpoint_i1 dt_sub R_sw C_p v_0 :=
    by
    rw [h_res]
    calc (L_sw * m91_rlc_midpoint_i1 dt_sub R_sw C_p v_0) * ((4 : F) * C_p)
      _ = ((4 : F) * C_p) * (L_sw * m91_rlc_midpoint_i1 dt_sub R_sw C_p v_0) := mul_comm _ _
      _ = (((4 : F) * C_p) * L_sw) * m91_rlc_midpoint_i1 dt_sub R_sw C_p v_0 := (mul_assoc _ _ _).symm
      _ = ((4 : F) * L_sw * C_p) * m91_rlc_midpoint_i1 dt_sub R_sw C_p v_0 := by
          rw [mul_assoc (4 : F) C_p L_sw, mul_comm C_p L_sw, ← mul_assoc (4 : F) L_sw C_p]
  rw [h_lhs]
  have h_cap_pos : C_p * (v_0 - m91_rlc_midpoint_v1 dt_sub R_sw C_p v_0) = (dt_sub * m91_rlc_midpoint_i1 dt_sub R_sw C_p v_0) / (2 : F) :=
    by
    have h_neg := congrArg Neg.neg h_cap; rw [neg_neg, ← mul_neg, neg_sub, add_zero] at h_neg
    rw [h_neg, div_eq_mul_inv (m91_rlc_midpoint_i1 dt_sub R_sw C_p v_0), ← mul_assoc dt_sub, ← div_eq_mul_inv]
  calc (sq dt_sub) * m91_rlc_midpoint_i1 dt_sub R_sw C_p v_0
    _ = dt_sub * (dt_sub * m91_rlc_midpoint_i1 dt_sub R_sw C_p v_0) := by
        unfold sq; exact mul_assoc _ _ _
    _ = dt_sub * (((dt_sub * m91_rlc_midpoint_i1 dt_sub R_sw C_p v_0) / (2 : F)) * (2 : F)) := by rw [div_mul_cancel _ two_ne_zero]
    _ = dt_sub * ((C_p * (v_0 - m91_rlc_midpoint_v1 dt_sub R_sw C_p v_0)) * (2 : F)) := by rw [← h_cap_pos]
    _ = (dt_sub * ((v_0 - m91_rlc_midpoint_v1 dt_sub R_sw C_p v_0) / (2 : F))) *
          ((4 : F) * C_p) := by
        have h_mid2 : (C_p * (v_0 - m91_rlc_midpoint_v1 dt_sub R_sw C_p v_0)) * (2 : F) = ((v_0 - m91_rlc_midpoint_v1 dt_sub R_sw C_p v_0) /
          (2 : F)) * ((4 : F) * C_p) := by
          rw [← m91_two_mul_two, mul_assoc (2 : F) 2 C_p, ← mul_assoc ((v_0 - m91_rlc_midpoint_v1 dt_sub R_sw C_p v_0) / (2 : F)) 2,
              div_mul_cancel _ two_ne_zero, mul_comm (v_0 - _) ((2 : F) * C_p), mul_comm (2 : F) C_p, mul_assoc C_p (2 : F),
              mul_comm (2 : F), ← mul_assoc]
        rw [h_mid2, mul_assoc]
/-- Substep-2 exact zero-current turn-off (`i_2 = 0`) and symplectic energy balance for implicit-midpoint `R_sw - L_sw - C_p` at `sq dt_sub = 4 * L_sw * C_p`. -/
theorem m91_implicit_midpoint_rlc_substep2_zero_current_turnoff {dt_sub R_sw L_sw C_p : F} (h_dt : (0 : F) < dt_sub) (h_R : (0 : F) < R_sw)
    (h_C : (0 : F) < C_p) (h_res : sq dt_sub = (4 : F) * L_sw * C_p) (v_0 : F) : m91_is_implicit_midpoint_rlc_step dt_sub R_sw L_sw C_p
    (m91_rlc_midpoint_v1 dt_sub R_sw C_p v_0) (m91_rlc_midpoint_i1 dt_sub R_sw C_p v_0) (m91_rlc_midpoint_v2 dt_sub R_sw C_p v_0) 0 ∧ dt_sub
    * R_sw * sq ((m91_rlc_midpoint_i1 dt_sub R_sw C_p v_0 + 0) / (2 : F)) + dt_sub * R_sw * sq ((0 + m91_rlc_midpoint_i1 dt_sub R_sw C_p
    v_0) / (2 : F)) = (C_p * sq v_0) / (2 : F) - (C_p * sq (m91_rlc_midpoint_v2 dt_sub R_sw C_p v_0)) / (2 : F) := by
  have h_sub1 := m91_implicit_midpoint_rlc_substep1 h_dt h_R h_C h_res v_0
  have hD_ne : dt_sub + R_sw * C_p ≠ 0 := ne_of_gt (add_pos h_dt (OrderedField.mul_pos h_R h_C))
  have h_step_equal : m91_rlc_midpoint_v2 dt_sub R_sw C_p v_0 - m91_rlc_midpoint_v1 dt_sub R_sw C_p v_0 = m91_rlc_midpoint_v1 dt_sub R_sw
    C_p v_0 - v_0 := by
    unfold m91_rlc_midpoint_v2 m91_rlc_midpoint_v1 m91_gamma_midpoint_esr; apply eq_of_mul_right_cancel hD_ne
    rw [sub_mul, sub_mul, neg_mul, mul_comm ((dt_sub - R_sw * C_p) / (dt_sub + R_sw * C_p)) v_0, mul_assoc v_0, div_mul_cancel _ hD_ne,
        mul_comm ((R_sw * C_p) / (dt_sub + R_sw * C_p)) v_0, mul_assoc v_0, div_mul_cancel _ hD_ne]
    have h_l : -(v_0 * (dt_sub - R_sw * C_p)) - v_0 * (R_sw * C_p) = -(v_0 * dt_sub) := by
      rw [← mul_neg, neg_sub, sub_eq_add_neg (v_0 * (R_sw * C_p - dt_sub)), ← mul_neg, ← mul_add, sub_eq_add_neg (R_sw * C_p) dt_sub,
          add_assoc (R_sw * C_p) (-dt_sub) (-(R_sw * C_p)), add_comm (-dt_sub) (-(R_sw * C_p)), ← add_assoc, add_neg_cancel, zero_add,
          mul_neg]
    have h_r : v_0 * (R_sw * C_p) - v_0 * (dt_sub + R_sw * C_p) = -(v_0 * dt_sub) := by
      rw [← mul_sub, sub_eq_add_neg (R_sw * C_p), neg_add, add_comm (-dt_sub) (-(R_sw * C_p)), ← add_assoc, add_neg_cancel, zero_add,
          mul_neg]
    exact h_l.trans h_r.symm
  have h_cap2 : C_p * (m91_rlc_midpoint_v2 dt_sub R_sw C_p v_0 - m91_rlc_midpoint_v1 dt_sub R_sw C_p v_0) = -(dt_sub * ((0 +
    m91_rlc_midpoint_i1 dt_sub R_sw C_p v_0) / (2 : F))) := by
    rw [h_step_equal, zero_add, ← add_zero (m91_rlc_midpoint_i1 dt_sub R_sw C_p v_0)]; exact h_sub1.1
  have h_r_bare : R_sw * (m91_rlc_midpoint_i1 dt_sub R_sw C_p v_0 / (2 : F)) = m91_rlc_midpoint_v1 dt_sub R_sw C_p v_0 := by
    unfold m91_rlc_midpoint_i1 m91_rlc_midpoint_v1; apply eq_of_mul_right_cancel two_ne_zero
    rw [mul_assoc R_sw, div_mul_cancel _ two_ne_zero]; apply eq_of_mul_right_cancel hD_ne; rw [mul_assoc R_sw, div_mul_cancel _ hD_ne]
    calc R_sw * ((2 : F) * C_p * v_0)
      _ = (2 : F) * (R_sw * (C_p * v_0)) := by rw [mul_assoc (2 : F) C_p v_0, ← mul_assoc R_sw (2 : F), mul_comm R_sw (2 : F), mul_assoc]
      _ = ((R_sw * C_p) * v_0) * (2 : F) := by rw [mul_comm (2 : F), mul_assoc R_sw C_p v_0]
      _ = ((((R_sw * C_p) / (dt_sub + R_sw * C_p)) * (dt_sub + R_sw * C_p)) * v_0) * (2 : F) := by rw [div_mul_cancel _ hD_ne]
      _ = ((((R_sw * C_p) / (dt_sub + R_sw * C_p)) * v_0) * (2 : F)) *
            (dt_sub + R_sw * C_p) := by
          rw [mul_assoc ((R_sw * C_p) / (dt_sub + R_sw * C_p)) (dt_sub + R_sw * C_p) v_0, mul_comm (dt_sub + R_sw * C_p) v_0,
              ← mul_assoc ((R_sw * C_p) / (dt_sub + R_sw * C_p)) v_0,
              mul_assoc (((R_sw * C_p) / (dt_sub + R_sw * C_p)) * v_0) (dt_sub + R_sw * C_p) 2, mul_comm (dt_sub + R_sw * C_p) (2 : F),
              ← mul_assoc]
  have h_ind2 : L_sw * (0 - m91_rlc_midpoint_i1 dt_sub R_sw C_p v_0) = dt_sub * ((m91_rlc_midpoint_v2 dt_sub R_sw C_p v_0 +
    m91_rlc_midpoint_v1 dt_sub R_sw C_p v_0) / (2 : F) - R_sw * ((0 + m91_rlc_midpoint_i1 dt_sub R_sw C_p v_0) / (2 : F))) := by
    have h_ind1 := h_sub1.2; rw [sub_zero, add_zero] at h_ind1
    rw [sub_eq_add_neg (0 : F), zero_add, mul_neg, h_ind1, zero_add, ← mul_neg]; apply congrArg (fun z => dt_sub * z)
    rw [h_r_bare]; apply eq_of_mul_right_cancel two_ne_zero
    rw [neg_sub, sub_mul, sub_mul, div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero,
        m91_mul_two (m91_rlc_midpoint_v1 dt_sub R_sw C_p v_0)]
    calc (m91_rlc_midpoint_v1 dt_sub R_sw C_p v_0 + m91_rlc_midpoint_v1 dt_sub R_sw C_p v_0) -
          (m91_rlc_midpoint_v1 dt_sub R_sw C_p v_0 + v_0)
      _ = m91_rlc_midpoint_v1 dt_sub R_sw C_p v_0 - v_0 := by
          rw [sub_eq_add_neg, neg_add, add_add_add_comm (m91_rlc_midpoint_v1 dt_sub R_sw C_p v_0) _ _ (-v_0), add_neg_cancel, zero_add,
              ← sub_eq_add_neg]
      _ = m91_rlc_midpoint_v2 dt_sub R_sw C_p v_0 -
            m91_rlc_midpoint_v1 dt_sub R_sw C_p v_0 := h_step_equal.symm
      _ = (m91_rlc_midpoint_v2 dt_sub R_sw C_p v_0 +
            m91_rlc_midpoint_v1 dt_sub R_sw C_p v_0) -
            (m91_rlc_midpoint_v1 dt_sub R_sw C_p v_0 +
              m91_rlc_midpoint_v1 dt_sub R_sw C_p v_0) := by
          rw [sub_eq_add_neg (m91_rlc_midpoint_v2 dt_sub R_sw C_p v_0 + _), neg_add, add_assoc (m91_rlc_midpoint_v2 dt_sub R_sw C_p v_0),
              ← add_assoc (m91_rlc_midpoint_v1 dt_sub R_sw C_p v_0), add_neg_cancel, zero_add, ← sub_eq_add_neg]
  have h_step2 : m91_is_implicit_midpoint_rlc_step dt_sub R_sw L_sw C_p
      (m91_rlc_midpoint_v1 dt_sub R_sw C_p v_0)
      (m91_rlc_midpoint_i1 dt_sub R_sw C_p v_0)
      (m91_rlc_midpoint_v2 dt_sub R_sw C_p v_0) 0 := ⟨h_cap2, h_ind2⟩
  refine ⟨h_step2, ?_⟩
  have h_one_step_energy : ∀ v_a i_a v_b i_b : F, m91_is_implicit_midpoint_rlc_step dt_sub R_sw L_sw C_p v_a i_a v_b i_b → dt_sub * R_sw *
    sq ((i_b + i_a) / (2 : F)) = ((C_p * sq v_a) / (2 : F) - (C_p * sq v_b) / (2 : F)) + ((L_sw * sq i_a) / (2 : F) - (L_sw * sq i_b) / (2 :
    F)) := by
    intro v_a i_a v_b i_b hst
    have h_dc : (C_p * sq v_a) / (2 : F) - (C_p * sq v_b) / (2 : F) = (dt_sub * ((i_b + i_a) / (2 : F))) * ((v_b + v_a) / (2 : F)) := by
      rw [← neg_sub ((C_p * sq v_b) / (2 : F)), midpoint_quadratic_diff C_p v_b v_a, hst.1, neg_mul, neg_neg]
    have h_dl : (L_sw * sq i_a) / (2 : F) - (L_sw * sq i_b) / (2 : F) = dt_sub * R_sw * sq ((i_b + i_a) / (2 : F)) - (dt_sub * ((i_b + i_a)
      / (2 : F))) * ((v_b + v_a) / (2 : F)) := by
      rw [← neg_sub ((L_sw * sq i_b) / (2 : F)), midpoint_quadratic_diff L_sw i_b i_a, hst.2, mul_sub, sub_mul, neg_sub]; unfold sq
      have hp1 : (dt_sub * (R_sw * ((i_b + i_a) / (2 : F)))) * ((i_b + i_a) / (2 : F)) = (dt_sub * R_sw) * (((i_b + i_a) / (2 : F)) * ((i_b
        + i_a) / (2 : F))) := by
        rw [← mul_assoc dt_sub R_sw, mul_assoc (dt_sub * R_sw)]
      have hp2 : (dt_sub * ((v_b + v_a) / (2 : F))) * ((i_b + i_a) / (2 : F)) = (dt_sub * ((i_b + i_a) / (2 : F))) * ((v_b + v_a) / (2 : F))
        := by
        rw [mul_assoc, mul_comm ((v_b + v_a) / (2 : F)), ← mul_assoc]
      rw [hp1, hp2]
    rw [h_dc, h_dl, add_comm ((dt_sub * ((i_b + i_a) / (2 : F))) * ((v_b + v_a) / (2 : F))), sub_add_cancel]
  rw [h_one_step_energy _ _ _ _ h_sub1, h_one_step_energy _ _ _ _ h_step2]
  have h_l0 : (L_sw * sq (0 : F)) / (2 : F) = 0 := by unfold sq; rw [mul_zero, mul_zero, div_eq_mul_inv, zero_mul]
  rw [h_l0, add_add_add_comm, sub_add_sub_cancel ((C_p * sq v_0) / (2 : F)) _ _, sub_add_sub_cancel (0 : F) _ 0, sub_self, add_zero]

/-- **Flagship Theorem 7 (`invented_m91_esr_inversion_factor_derived_from_implicit_midpoint_lc`)**: Connecting `gamma = (dt_sub - R_sw * C_p) / (dt_sub + R_sw * C_p)`
    directly to the 2-substep implicit-midpoint `R_sw - L_sw - C_p` discrete commutator at resonant half-period tuning `sq dt_sub = 4 * L_sw * C_p`: 1. Under `0 < R_sw *
    C_p < dt_sub`, `0 < gamma < 1` holds strictly; 2. Starting from `(v_0, i_0 = 0)`, the 2-substep implicit-midpoint evolution terminates at **exact zero inductor
    current `i_2 = 0`** (natural series-diode zero-current turn-off!) and inverted capacitor voltage `v_2 = -(gamma * v_0)`; 3. Total 2-substep `R_sw` Joule heat equals
    `(C_p * sq v_0 * (1 - sq gamma)) / 2` identically! -/
theorem invented_m91_esr_inversion_factor_derived_from_implicit_midpoint_lc {dt_sub R_sw L_sw C_p : F} (h_R : (0 : F) < R_sw) (h_C : (0 : F)
    < C_p) (h_underdamped : R_sw * C_p < dt_sub) (h_res : sq dt_sub = (4 : F) * L_sw * C_p) : (0 : F) < m91_gamma_midpoint_esr dt_sub R_sw
    C_p ∧ m91_gamma_midpoint_esr dt_sub R_sw C_p < 1 ∧ (∀ v_0 : F, m91_is_implicit_midpoint_rlc_step dt_sub R_sw L_sw C_p v_0 0
    (m91_rlc_midpoint_v1 dt_sub R_sw C_p v_0) (m91_rlc_midpoint_i1 dt_sub R_sw C_p v_0) ∧ m91_is_implicit_midpoint_rlc_step dt_sub R_sw L_sw
    C_p (m91_rlc_midpoint_v1 dt_sub R_sw C_p v_0) (m91_rlc_midpoint_i1 dt_sub R_sw C_p v_0) (-(m91_gamma_midpoint_esr dt_sub R_sw C_p *
    v_0)) 0 ∧ dt_sub * R_sw * sq ((m91_rlc_midpoint_i1 dt_sub R_sw C_p v_0 + 0) / (2 : F)) + dt_sub * R_sw * sq ((0 + m91_rlc_midpoint_i1
    dt_sub R_sw C_p v_0) / (2 : F)) = (C_p * sq v_0 * ((1 : F) - sq (m91_gamma_midpoint_esr dt_sub R_sw C_p))) / (2 : F)) := by
  have hRC_pos : (0 : F) < R_sw * C_p := OrderedField.mul_pos h_R h_C
  have h_dt : (0 : F) < dt_sub := OrderedField.lt_trans hRC_pos h_underdamped
  have hD_pos : (0 : F) < dt_sub + R_sw * C_p := add_pos h_dt hRC_pos
  have hg_pos : (0 : F) < m91_gamma_midpoint_esr dt_sub R_sw C_p := by
    unfold m91_gamma_midpoint_esr; exact div_pos (sub_pos_of_lt h_underdamped) hD_pos
  have hg_lt1 : m91_gamma_midpoint_esr dt_sub R_sw C_p < 1 := by
    unfold m91_gamma_midpoint_esr; apply (m91_div_lt_iff_lt_mul hD_pos).mpr; rw [one_mul]; apply lt_of_sub_pos
    have h_diff : (dt_sub + R_sw * C_p) - (dt_sub - R_sw * C_p) = (2 : F) * (R_sw * C_p) := by
      rw [sub_eq_add_neg (dt_sub + R_sw * C_p), neg_sub, add_comm dt_sub (R_sw * C_p), add_assoc (R_sw * C_p) dt_sub,
          add_comm dt_sub (R_sw * C_p - dt_sub), sub_add_cancel, ← m91_two_mul]
    rw [h_diff]; exact OrderedField.mul_pos two_pos hRC_pos
  refine ⟨hg_pos, hg_lt1, ?_⟩
  intro v_0; have h1 := m91_implicit_midpoint_rlc_substep1 h_dt h_R h_C h_res v_0
  have h2 := m91_implicit_midpoint_rlc_substep2_zero_current_turnoff h_dt h_R h_C h_res v_0
  refine ⟨h1, h2.1, ?_⟩
  rw [h2.2]; unfold m91_rlc_midpoint_v2; apply eq_of_mul_right_cancel two_ne_zero
  rw [sub_mul, div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero]; unfold sq
  rw [neg_mul_neg, mul_mul_mul_comm (m91_gamma_midpoint_esr dt_sub R_sw C_p) v_0 (m91_gamma_midpoint_esr dt_sub R_sw C_p) v_0,
      mul_comm ((m91_gamma_midpoint_esr dt_sub R_sw C_p) * _) (v_0 * v_0), ← mul_assoc C_p (v_0 * v_0)]
  calc C_p * (v_0 * v_0) -
        (C_p * (v_0 * v_0)) *
          (m91_gamma_midpoint_esr dt_sub R_sw C_p * m91_gamma_midpoint_esr dt_sub R_sw C_p)
    _ = (C_p * (v_0 * v_0)) * 1 -
          (C_p * (v_0 * v_0)) *
            (m91_gamma_midpoint_esr dt_sub R_sw C_p * m91_gamma_midpoint_esr dt_sub R_sw C_p) := by
        rw [mul_one]
    _ = (C_p * (v_0 * v_0)) *
          ((1 : F) -
            m91_gamma_midpoint_esr dt_sub R_sw C_p * m91_gamma_midpoint_esr dt_sub R_sw C_p) :=
        (mul_sub _ _ _).symm

/-! ### 91.8 Self-Powered Analog Envelope Peak-Detector Net Energy Margin (Flagship 8) -/

/-- Net self-powered P-SSHI half-cycle harvested energy after subtracting passive analog peak-detector switch gate-drive overhead `E_gate`: `E_psshi_net = E_psshi_max -
    E_gate`. -/
def m91_e_psshi_self_powered_net (C_p V_oc gamma E_gate : F) : F := m91_e_psshi_max C_p V_oc gamma - E_gate
/-- Passive analog envelope-detector trigger overhead stored on sampling capacitor `C_env`: `E_gate_env = (C_env * sq V_oc) / 2`. -/
def m91_e_gate_envelope_cap (C_env V_oc : F) : F := (C_env * sq V_oc) / (2 : F)
/-- Exact raw P-SSHI boost surplus over the passive 4-diode bridge ceiling: `E_psshi_max - E_std_max = ((1 + gamma) / (1 - gamma)) * E_std_max > 0`. -/
theorem m91_psshi_boost_surplus_identity {C_p V_oc gamma : F} (hCp : (0 : F) < C_p) (hVoc : (0 : F) < V_oc) (hg0 : (0 : F) < gamma) (hg1 :
    gamma < 1) : m91_e_psshi_max C_p V_oc gamma - m91_e_std_max C_p V_oc = (((1 : F) + gamma) / ((1 : F) - gamma)) * m91_e_std_max C_p V_oc
    ∧ (0 : F) < m91_e_psshi_max C_p V_oc gamma - m91_e_std_max C_p V_oc := by
  have h1mg_pos : (0 : F) < (1 : F) - gamma := sub_pos_of_lt hg1; have h1mg_ne : ((1 : F) - gamma) ≠ 0 := ne_of_gt h1mg_pos
  have h_std_pos : (0 : F) < m91_e_std_max C_p V_oc := by
    unfold m91_e_std_max; exact div_pos (OrderedField.mul_pos hCp (sq_pos_of_ne_zero (ne_of_gt hVoc))) two_pos
  have h_gain :=
    (invented_m91_parallel_sshi_unbounded_power_gain_over_standard_rectifier
      hCp hVoc hg0 hg1).2.2.2.1
  have h_id : m91_e_psshi_max C_p V_oc gamma - m91_e_std_max C_p V_oc = (((1 : F) + gamma) / ((1 : F) - gamma)) * m91_e_std_max C_p V_oc :=
    by
    calc m91_e_psshi_max C_p V_oc gamma - m91_e_std_max C_p V_oc
      _ = ((2 : F) / ((1 : F) - gamma)) * m91_e_std_max C_p V_oc -
            (1 : F) * m91_e_std_max C_p V_oc := by rw [h_gain, one_mul]
      _ = ((2 : F) / ((1 : F) - gamma) - 1) * m91_e_std_max C_p V_oc := (sub_mul _ _ _).symm
      _ = (((1 : F) + gamma) / ((1 : F) - gamma)) * m91_e_std_max C_p V_oc := by
          have h_f : (2 : F) / ((1 : F) - gamma) - 1 = ((1 : F) + gamma) / ((1 : F) - gamma) := by
            apply eq_of_mul_right_cancel h1mg_ne; rw [sub_mul, div_mul_cancel _ h1mg_ne, one_mul, div_mul_cancel _ h1mg_ne]
            show ((1 : F) + 1) - ((1 : F) - gamma) = (1 : F) + gamma
            rw [sub_eq_add_neg ((1 : F) + 1), neg_sub, add_assoc (1 : F) 1 (gamma - 1), add_comm (1 : F) (gamma - 1), sub_add_cancel,
                add_comm]
          rw [h_f]
  refine ⟨h_id, ?_⟩
  rw [h_id]
  exact OrderedField.mul_pos
    (div_pos (add_pos m91_one_pos hg0) h1mg_pos) h_std_pos

/-- **Flagship Theorem 8 (`invented_m91_self_powered_envelope_peak_detector_zero_external_mcu_overhead`)**: Self-powered passive analog envelope peak-detector SSHI
    (requiring zero external MCU or battery): 1. Raw P-SSHI gain margin over passive rectification is strictly positive: `E_psshi_max - E_std_max = ((1 + gamma) / (1 -
    gamma)) * E_std_max > 0`; 2. Whenever passive gate-drive overhead satisfies `E_gate < E_psshi_max - E_std_max`, net self-powered harvested energy strictly beats the
    passive ceiling (`0 < E_std_max < E_psshi_max - E_gate`); 3. For a passive envelope-detector capacitor `C_env` with `0 < C_env < ((1 + gamma) / (1 - gamma)) * C_p`,
    `E_gate_env < E_psshi_max - E_std_max` holds automatically! -/
theorem invented_m91_self_powered_envelope_peak_detector_zero_external_mcu_overhead {C_p V_oc gamma : F} (hCp : (0 : F) < C_p) (hVoc : (0 :
    F) < V_oc) (hg0 : (0 : F) < gamma) (hg1 : gamma < 1) : (0 : F) < m91_e_psshi_max C_p V_oc gamma - m91_e_std_max C_p V_oc ∧ (∀ E_gate :
    F, E_gate < m91_e_psshi_max C_p V_oc gamma - m91_e_std_max C_p V_oc → m91_e_std_max C_p V_oc < m91_e_psshi_self_powered_net C_p V_oc
    gamma E_gate ∧ (0 : F) < m91_e_psshi_self_powered_net C_p V_oc gamma E_gate) ∧ (∀ C_env : F, C_env < (((1 : F) + gamma) / ((1 : F) -
    gamma)) * C_p → m91_e_gate_envelope_cap C_env V_oc < m91_e_psshi_max C_p V_oc gamma - m91_e_std_max C_p V_oc) := by
  have h_surplus := m91_psshi_boost_surplus_identity hCp hVoc hg0 hg1
  have h_std_pos : (0 : F) < m91_e_std_max C_p V_oc := by
    unfold m91_e_std_max; exact div_pos (OrderedField.mul_pos hCp (sq_pos_of_ne_zero (ne_of_gt hVoc))) two_pos
  refine ⟨h_surplus.2, ?_, ?_⟩
  · intro E_gate h_gate_lt
    unfold m91_e_psshi_self_powered_net
    have h_gt : m91_e_std_max C_p V_oc < m91_e_psshi_max C_p V_oc gamma - E_gate := by
      apply lt_of_sub_pos
      have h_s : (m91_e_psshi_max C_p V_oc gamma - E_gate) - m91_e_std_max C_p V_oc = (m91_e_psshi_max C_p V_oc gamma - m91_e_std_max C_p
        V_oc) - E_gate := by
        rw [sub_eq_add_neg, sub_eq_add_neg (m91_e_psshi_max C_p V_oc gamma) E_gate, add_assoc,
            add_comm (-E_gate) (-(m91_e_std_max C_p V_oc)), ← add_assoc, ← sub_eq_add_neg, ← sub_eq_add_neg]
      rw [h_s]; exact sub_pos_of_lt h_gate_lt
    exact ⟨h_gt, OrderedField.lt_trans h_std_pos h_gt⟩
  · intro C_env h_cenv
    rw [h_surplus.1]; unfold m91_e_gate_envelope_cap m91_e_std_max
    have h_sq_half_pos : (0 : F) < sq V_oc / (2 : F) := div_pos (sq_pos_of_ne_zero (ne_of_gt hVoc)) two_pos
    have h_l : (C_env * sq V_oc) / (2 : F) = C_env * (sq V_oc / (2 : F)) := by rw [div_eq_mul_inv, mul_assoc, ← div_eq_mul_inv]
    have h_r : (((1 : F) + gamma) / ((1 : F) - gamma)) * ((C_p * sq V_oc) / (2 : F)) = ((((1 : F) + gamma) / ((1 : F) - gamma)) * C_p) * (sq
      V_oc / (2 : F)) := by
      rw [div_eq_mul_inv (C_p * sq V_oc), mul_assoc C_p (sq V_oc), ← div_eq_mul_inv (sq V_oc), ← mul_assoc]
    rw [h_l, h_r]; exact mul_lt_mul_of_pos_right h_cenv h_sq_half_pos

/-! ### 91.9 Strong Electromechanical Coupling Damping Feedback & Finite-Shaker Saturation (Flagship 9) -/

/-- Self-consistent damped mechanical displacement amplitude `u_max(V_dc)` of a resonant vibration source (`F_drive > 0`, mechanical damping stiffness `K_damp > 0`) under
    backward piezoelectric braking force `alpha_piezo * V_dc` (`K_damp * u_max + alpha_piezo * V_dc = F_drive`): `u_max(V_dc) = (F_drive - alpha_piezo * V_dc) / K_damp`. -/
def m91_u_max_coupled (F_drive K_damp alpha_piezo V_dc : F) : F := (F_drive - alpha_piezo * V_dc) / K_damp
/-- Self-consistent coupled P-SSHI harvested half-cycle energy on a finite-force shaker: `E_coupled(V_dc) = V_dc * (2 * alpha_piezo * u_max(V_dc) - (1 - gamma) * C_p *
    V_dc)`. -/
def m91_e_psshi_coupled (F_drive K_damp alpha_piezo C_p gamma V_dc : F) : F :=
  V_dc * ((2 : F) * alpha_piezo * m91_u_max_coupled F_drive K_damp alpha_piezo V_dc -
    ((1 : F) - gamma) * C_p * V_dc)
/-- Optimal coupled P-SSHI DC bus voltage under strong electromechanical damping feedback: `V_dc_coupled_opt = (alpha_piezo * F_drive) / (2 * sq alpha_piezo + (1 - gamma)
    * C_p * K_damp)`. -/
def m91_v_dc_coupled_opt (F_drive K_damp alpha_piezo C_p gamma : F) : F :=
  (alpha_piezo * F_drive) / ((2 : F) * sq alpha_piezo + ((1 : F) - gamma) * C_p * K_damp)
/-- Exact maximum coupled P-SSHI harvested half-cycle energy on a finite-force shaker: `E_coupled_max = (sq alpha_piezo * sq F_drive) / (K_damp * (2 * sq alpha_piezo + (1
    - gamma) * C_p * K_damp))`. -/
def m91_e_psshi_coupled_max (F_drive K_damp alpha_piezo C_p gamma : F) : F :=
  (sq alpha_piezo * sq F_drive) /
    (K_damp * ((2 : F) * sq alpha_piezo + ((1 : F) - gamma) * C_p * K_damp))
/-- Universal `gamma`-independent finite-shaker available mechanical half-cycle energy ceiling: `E_shaker_avail_ceiling = (sq F_drive) / (2 * K_damp)`. -/
def m91_e_shaker_avail_ceiling (F_drive K_damp : F) : F := (sq F_drive) / ((2 : F) * K_damp)
/-- Exact force-balance verification and non-stalling proof at optimal coupled bus voltage: `K_damp * u_max(V_dc) + alpha_piezo * V_dc = F_drive`, and at
    `V_dc_coupled_opt`, `u_max(V_dc_coupled_opt) > F_drive / (2 * K_damp) > 0`. -/
theorem m91_coupled_shaker_damped_amplitude_pos {F_drive K_damp alpha_piezo C_p gamma : F} (hF : (0 : F) < F_drive) (hK : (0 : F) < K_damp)
    (hAlpha : (0 : F) < alpha_piezo) (hCp : (0 : F) < C_p) (hg1 : gamma < 1) : (∀ V_dc : F, K_damp * m91_u_max_coupled F_drive K_damp
    alpha_piezo V_dc + alpha_piezo * V_dc = F_drive) ∧ F_drive / ((2 : F) * K_damp) < m91_u_max_coupled F_drive K_damp alpha_piezo
    (m91_v_dc_coupled_opt F_drive K_damp alpha_piezo C_p gamma) ∧ (0 : F) < m91_u_max_coupled F_drive K_damp alpha_piezo
    (m91_v_dc_coupled_opt F_drive K_damp alpha_piezo C_p gamma) := by
  have hK_ne : K_damp ≠ 0 := ne_of_gt hK; have h1mg : (0 : F) < (1 : F) - gamma := sub_pos_of_lt hg1
  have hSqA : (0 : F) < sq alpha_piezo := sq_pos_of_ne_zero (ne_of_gt hAlpha)
  have hExtra : (0 : F) < ((1 : F) - gamma) * C_p * K_damp := OrderedField.mul_pos (OrderedField.mul_pos h1mg hCp) hK
  have hDenom_pos : (0 : F) < (2 : F) * sq alpha_piezo + ((1 : F) - gamma) * C_p * K_damp :=
    add_pos (OrderedField.mul_pos two_pos hSqA) hExtra
  have h_bal : ∀ V_dc : F, K_damp * m91_u_max_coupled F_drive K_damp alpha_piezo V_dc + alpha_piezo * V_dc = F_drive := by
    intro V_dc; unfold m91_u_max_coupled; rw [mul_div_cancel_left _ hK_ne, sub_add_cancel]
  have h_gt_half : F_drive / ((2 : F) * K_damp) < m91_u_max_coupled F_drive K_damp alpha_piezo (m91_v_dc_coupled_opt F_drive K_damp
    alpha_piezo C_p gamma) := by
    unfold m91_u_max_coupled m91_v_dc_coupled_opt
    have h_f_half : F_drive / ((2 : F) * K_damp) = (F_drive / (2 : F)) / K_damp := by
      apply eq_of_mul_right_cancel (mul_ne_zero two_ne_zero hK_ne)
      rw [div_mul_cancel _ (mul_ne_zero two_ne_zero hK_ne), mul_comm (2 : F) K_damp, ← mul_assoc ((F_drive / (2 : F)) / K_damp) K_damp 2,
          div_mul_cancel _ hK_ne, div_mul_cancel _ two_ne_zero]
    rw [h_f_half, div_eq_mul_inv (F_drive / (2 : F)), div_eq_mul_inv (F_drive - _)]; apply mul_lt_mul_of_pos_right _ (inv_pos hK)
    have h_braking_lt_half : alpha_piezo * ((alpha_piezo * F_drive) / ((2 : F) * sq alpha_piezo + ((1 : F) - gamma) * C_p * K_damp)) <
      F_drive / (2 : F) := by
      have h_num : alpha_piezo * ((alpha_piezo * F_drive) / ((2 : F) * sq alpha_piezo + ((1 : F) - gamma) * C_p * K_damp)) = (sq alpha_piezo
        * F_drive) / ((2 : F) * sq alpha_piezo + ((1 : F) - gamma) * C_p * K_damp) := by
        unfold sq
        rw [div_eq_mul_inv, ← mul_assoc alpha_piezo (alpha_piezo * F_drive), ← mul_assoc alpha_piezo alpha_piezo F_drive, ← div_eq_mul_inv]
      rw [h_num]; apply (m91_div_lt_iff_lt_mul hDenom_pos).mpr
      have h_expand : (F_drive / (2 : F)) * ((2 : F) * sq alpha_piezo + ((1 : F) - gamma) * C_p * K_damp) = sq alpha_piezo * F_drive +
        (F_drive / (2 : F)) * (((1 : F) - gamma) * C_p * K_damp) := by
        rw [mul_add]
        have h_first : (F_drive / (2 : F)) * ((2 : F) * sq alpha_piezo) = sq alpha_piezo * F_drive := by
          rw [← mul_assoc (F_drive / (2 : F)) 2, div_mul_cancel _ two_ne_zero, mul_comm]
        rw [h_first]
      rw [h_expand]
      exact m91_lt_add_of_pos_right (sq alpha_piezo * F_drive)
        (OrderedField.mul_pos (div_pos hF two_pos) hExtra)
    apply lt_of_sub_pos
    have h_diff_half : (F_drive - alpha_piezo * ((alpha_piezo * F_drive) / ((2 : F) * sq alpha_piezo + ((1 : F) - gamma) * C_p * K_damp))) -
      F_drive / (2 : F) = F_drive / (2 : F) - alpha_piezo * ((alpha_piezo * F_drive) / ((2 : F) * sq alpha_piezo + ((1 : F) - gamma) * C_p *
      K_damp)) := by
      have h_f2 : F_drive - F_drive / (2 : F) = F_drive / (2 : F) := by
        apply eq_of_mul_right_cancel two_ne_zero; rw [sub_mul, div_mul_cancel _ two_ne_zero, m91_mul_two, add_sub_cancel]
      rw [sub_eq_add_neg, sub_eq_add_neg F_drive, add_assoc F_drive, add_comm (-(alpha_piezo * _)) (-(F_drive / (2 : F))), ← add_assoc,
          ← sub_eq_add_neg F_drive (F_drive / (2 : F)), h_f2, ← sub_eq_add_neg]
    rw [h_diff_half]; exact sub_pos_of_lt h_braking_lt_half
  exact ⟨h_bal, h_gt_half,
         OrderedField.lt_trans (div_pos hF (OrderedField.mul_pos two_pos hK)) h_gt_half⟩

/-- **Flagship Theorem 9 (`invented_m91_strong_electromechanical_coupling_damping_feedback_saturation`)**: On a finite-force resonant mechanical shaker (`K_damp *
    u_max(V_dc) + alpha_piezo * V_dc = F_drive`): 1. Self-consistent piezoelectric damping reduces vibration amplitude to `u_max(V_dc) = (F_drive - alpha_piezo * V_dc) /
    K_damp` (staying strictly positive at optimum); 2. `V_dc_coupled_opt` uniquely maximizes coupled P-SSHI harvested half-cycle energy at `E_coupled_max(gamma) = (sq
    alpha_piezo * sq F_drive) / (K_damp * (2 * sq alpha_piezo + (1 - gamma) * C_p * K_damp))`; 3. For **EVERY** `0 < gamma < 1` (even as `gamma → 1⁻`!), harvested energy
    is strictly bounded above by the `gamma`-independent finite-shaker available-power ceiling: `E_coupled(V_dc) ≤ E_coupled_max(gamma) < (sq F_drive) / (2 * K_damp)`,
    completely preventing infinite-power divergence! -/
theorem invented_m91_strong_electromechanical_coupling_damping_feedback_saturation {F_drive K_damp alpha_piezo C_p gamma : F} (hF : (0 : F)
    < F_drive) (hK : (0 : F) < K_damp) (hAlpha : (0 : F) < alpha_piezo) (hCp : (0 : F) < C_p) (hg0 : (0 : F) < gamma) (hg1 : gamma < 1) :
    (0 : F) < m91_u_max_coupled F_drive K_damp alpha_piezo (m91_v_dc_coupled_opt F_drive K_damp alpha_piezo C_p gamma) ∧ (∀ V_dc : F,
    m91_e_psshi_coupled F_drive K_damp alpha_piezo C_p gamma V_dc ≤ m91_e_psshi_coupled_max F_drive K_damp alpha_piezo C_p gamma) ∧
    m91_e_psshi_coupled F_drive K_damp alpha_piezo C_p gamma (m91_v_dc_coupled_opt F_drive K_damp alpha_piezo C_p gamma) =
    m91_e_psshi_coupled_max F_drive K_damp alpha_piezo C_p gamma ∧ (∀ V_dc : F, V_dc ≠ m91_v_dc_coupled_opt F_drive K_damp alpha_piezo C_p
    gamma → m91_e_psshi_coupled F_drive K_damp alpha_piezo C_p gamma V_dc < m91_e_psshi_coupled_max F_drive K_damp alpha_piezo C_p gamma) ∧
    m91_e_psshi_coupled_max F_drive K_damp alpha_piezo C_p gamma < m91_e_shaker_avail_ceiling F_drive K_damp ∧
    ((1 : F) - gamma) * C_p * K_damp < C_p * K_damp := by
  have hK_ne : K_damp ≠ 0 := ne_of_gt hK; have h1mg : (0 : F) < (1 : F) - gamma := sub_pos_of_lt hg1
  have hSqA : (0 : F) < sq alpha_piezo := sq_pos_of_ne_zero (ne_of_gt hAlpha)
  have hSqF : (0 : F) < sq F_drive := sq_pos_of_ne_zero (ne_of_gt hF)
  have hDen_pos : (0 : F) < (2 : F) * sq alpha_piezo + ((1 : F) - gamma) * C_p * K_damp :=
    add_pos (OrderedField.mul_pos two_pos hSqA)
      (OrderedField.mul_pos (OrderedField.mul_pos h1mg hCp) hK)
  have hDen_ne : ((2 : F) * sq alpha_piezo + ((1 : F) - gamma) * C_p * K_damp) ≠ 0 := ne_of_gt hDen_pos
  let A_c : F := ((2 : F) * sq alpha_piezo + ((1 : F) - gamma) * C_p * K_damp) / K_damp
  let B_c : F := ((2 : F) * alpha_piezo * F_drive) / K_damp
  have hAc_pos : (0 : F) < A_c := div_pos hDen_pos hK
  have h_quad_form : ∀ V_dc : F, m91_e_psshi_coupled F_drive K_damp alpha_piezo C_p gamma V_dc = B_c * V_dc - A_c * sq V_dc := by
    intro V_dc; unfold m91_e_psshi_coupled m91_u_max_coupled sq; apply eq_of_mul_right_cancel hK_ne
    have h_b : (B_c * V_dc) * K_damp = ((2 : F) * alpha_piezo * F_drive) * V_dc := by
      show ((((2 : F) * alpha_piezo * F_drive) / K_damp) * V_dc) * K_damp = _
      rw [mul_assoc, mul_comm V_dc K_damp, ← mul_assoc, div_mul_cancel _ hK_ne]
    have h_a : (A_c * (V_dc * V_dc)) * K_damp = ((2 : F) * (alpha_piezo * alpha_piezo) + ((1 : F) - gamma) * C_p * K_damp) * (V_dc * V_dc)
      := by
      show (((((2 : F) * sq alpha_piezo + ((1 : F) - gamma) * C_p * K_damp) / K_damp) *
        (V_dc * V_dc)) * K_damp) = _
      unfold sq; rw [mul_assoc, mul_comm (V_dc * V_dc) K_damp, ← mul_assoc, div_mul_cancel _ hK_ne]
    rw [sub_mul (B_c * V_dc) (A_c * (V_dc * V_dc)) K_damp, h_b, h_a, mul_assoc V_dc _ K_damp,
        sub_mul ((2 : F) * alpha_piezo * ((F_drive - alpha_piezo * V_dc) / K_damp)) (((1 : F) - gamma) * C_p * V_dc) K_damp,
        mul_assoc ((2 : F) * alpha_piezo) _ K_damp, div_mul_cancel _ hK_ne, mul_sub ((2 : F) * alpha_piezo) F_drive (alpha_piezo * V_dc),
        mul_sub V_dc]
    have h_t1 :
        V_dc * (((2 : F) * alpha_piezo) * F_drive) =
          ((2 : F) * alpha_piezo * F_drive) * V_dc := mul_comm _ _
    have h_t2 : V_dc * (((2 : F) * alpha_piezo) * (alpha_piezo * V_dc)) + V_dc * ((((1 : F) - gamma) * C_p * V_dc) * K_damp) = ((2 : F) *
      (alpha_piezo * alpha_piezo) + ((1 : F) - gamma) * C_p * K_damp) * (V_dc * V_dc) := by
      rw [add_mul]
      have p1 : V_dc * (((2 : F) * alpha_piezo) * (alpha_piezo * V_dc)) = ((2 : F) * (alpha_piezo * alpha_piezo)) * (V_dc * V_dc) := by
        calc V_dc * (((2 : F) * alpha_piezo) * (alpha_piezo * V_dc))
          _ = (((2 : F) * alpha_piezo) * (alpha_piezo * V_dc)) * V_dc := mul_comm _ _
          _ = ((2 : F) * (alpha_piezo * alpha_piezo)) * (V_dc * V_dc) := by
              rw [← mul_assoc ((2 : F) * alpha_piezo) alpha_piezo V_dc, mul_assoc (((2 : F) * alpha_piezo) * alpha_piezo) V_dc V_dc,
                  mul_assoc (2 : F) alpha_piezo alpha_piezo]
      have p2 : V_dc * ((((1 : F) - gamma) * C_p * V_dc) * K_damp) = (((1 : F) - gamma) * C_p * K_damp) * (V_dc * V_dc) := by
        calc V_dc * ((((1 : F) - gamma) * C_p * V_dc) * K_damp)
          _ = ((((1 : F) - gamma) * C_p * V_dc) * K_damp) * V_dc := mul_comm _ _
          _ = (((1 : F) - gamma) * C_p * K_damp) * (V_dc * V_dc) := by
              rw [mul_assoc (((1 : F) - gamma) * C_p) V_dc K_damp, mul_comm V_dc K_damp, ← mul_assoc (((1 : F) - gamma) * C_p) K_damp V_dc,
                  mul_assoc (((1 : F) - gamma) * C_p * K_damp) V_dc V_dc]
      rw [p1, p2]
    rw [mul_sub V_dc (((2 : F) * alpha_piezo) * F_drive), h_t1, ← h_t2, sub_eq_add_neg (((2 : F) * alpha_piezo * F_drive) * V_dc - _),
        sub_eq_add_neg (((2 : F) * alpha_piezo * F_drive) * V_dc), add_assoc, ← neg_add, ← sub_eq_add_neg]
  have h_opt_eq : B_c / ((2 : F) * A_c) = m91_v_dc_coupled_opt F_drive K_damp alpha_piezo C_p gamma := by
    unfold m91_v_dc_coupled_opt; apply Eq.symm
    apply (eq_div_iff_mul_eq (mul_ne_zero two_ne_zero (ne_of_gt hAc_pos))).mpr; apply eq_of_mul_right_cancel hK_ne
    have h_r : B_c * K_damp = (2 : F) * alpha_piezo * F_drive := div_mul_cancel _ hK_ne; rw [h_r]
    calc (((2 : F) * A_c) * ((alpha_piezo * F_drive) /
            ((2 : F) * sq alpha_piezo + ((1 : F) - gamma) * C_p * K_damp))) * K_damp
      _ = ((2 : F) * (A_c * K_damp)) * ((alpha_piezo * F_drive) /
            ((2 : F) * sq alpha_piezo + ((1 : F) - gamma) * C_p * K_damp)) := by
          rw [mul_assoc ((2 : F) * A_c), mul_comm ((alpha_piezo * F_drive) / _) K_damp, ← mul_assoc ((2 : F) * A_c) K_damp,
              mul_assoc (2 : F) A_c K_damp]
      _ = ((2 : F) * ((2 : F) * sq alpha_piezo + ((1 : F) - gamma) * C_p * K_damp)) *
            ((alpha_piezo * F_drive) /
              ((2 : F) * sq alpha_piezo + ((1 : F) - gamma) * C_p * K_damp)) := by
          have h_ak : A_c * K_damp = (2 : F) * sq alpha_piezo + ((1 : F) - gamma) * C_p * K_damp := div_mul_cancel _ hK_ne; rw [h_ak]
      _ = (2 : F) * (alpha_piezo * F_drive) := by rw [mul_assoc (2 : F), mul_div_cancel_left _ hDen_ne]
      _ = (2 : F) * alpha_piezo * F_drive := (mul_assoc _ _ _).symm
  have h_max_eq : (sq B_c) / ((4 : F) * A_c) = m91_e_psshi_coupled_max F_drive K_damp alpha_piezo C_p gamma := by
    unfold m91_e_psshi_coupled_max; apply Eq.symm
    apply (eq_div_iff_mul_eq (mul_ne_zero four_ne_zero (ne_of_gt hAc_pos))).mpr; apply eq_of_mul_right_cancel (mul_ne_zero hK_ne hK_ne)
    have h_bk : sq B_c * (K_damp * K_damp) = (4 : F) * (sq alpha_piezo * sq F_drive) := by
      unfold sq; rw [mul_mul_mul_comm B_c B_c K_damp K_damp]
      have h_b1 : B_c * K_damp = (2 : F) * alpha_piezo * F_drive := div_mul_cancel _ hK_ne
      rw [h_b1, mul_assoc (2 : F) alpha_piezo F_drive, mul_mul_mul_comm (2 : F) (alpha_piezo * F_drive) 2 (alpha_piezo * F_drive),
          m91_two_mul_two, mul_mul_mul_comm alpha_piezo F_drive alpha_piezo F_drive]
    rw [h_bk]; have h_ak : A_c * K_damp = (2 : F) * sq alpha_piezo + ((1 : F) - gamma) * C_p * K_damp := div_mul_cancel _ hK_ne
    calc (((4 : F) * A_c) * ((sq alpha_piezo * sq F_drive) /
            (K_damp * ((2 : F) * sq alpha_piezo + ((1 : F) - gamma) * C_p * K_damp)))) *
          (K_damp * K_damp)
      _ = (4 : F) * (((sq alpha_piezo * sq F_drive) /
            (K_damp * ((2 : F) * sq alpha_piezo + ((1 : F) - gamma) * C_p * K_damp))) *
            (K_damp * (A_c * K_damp))) := by
          rw [mul_assoc (4 : F) A_c, mul_assoc (4 : F), mul_assoc A_c _ (K_damp * K_damp), mul_comm _ (K_damp * K_damp),
              ← mul_assoc A_c (K_damp * K_damp), ← mul_assoc A_c K_damp K_damp, mul_comm (A_c * K_damp) K_damp,
              mul_comm (K_damp * (A_c * K_damp))]
      _ = (4 : F) * (sq alpha_piezo * sq F_drive) := by rw [h_ak, div_mul_cancel _ (mul_ne_zero hK_ne hDen_ne)]
  have h_qmax := m91_quadratic_unique_global_max hAc_pos B_c
  have h_cap_red : ((1 : F) - gamma) * C_p * K_damp < C_p * K_damp := by
    have h1mg_lt1 : (1 : F) - gamma < 1 := by
      have hneg : -gamma < 0 := by
        have h0 := OrderedField.add_lt_add_left hg0 (-gamma)
        rw [add_zero, neg_add_cancel] at h0; exact h0
      have h1 := OrderedField.add_lt_add_left hneg (1 : F)
      rw [add_zero, ← sub_eq_add_neg] at h1; exact h1
    have hm := mul_lt_mul_of_pos_right h1mg_lt1 (OrderedField.mul_pos hCp hK)
    rw [one_mul, ← mul_assoc] at hm; exact hm
  refine ⟨(m91_coupled_shaker_damped_amplitude_pos hF hK hAlpha hCp hg1).2.2,
          ?_, ?_, ?_, ?_, h_cap_red⟩
  · intro V_dc; rw [h_quad_form V_dc, ← h_max_eq]; exact h_qmax.1 V_dc
  · rw [h_quad_form, ← h_opt_eq, ← h_max_eq]; exact h_qmax.2.1
  · intro V_dc hne; rw [h_quad_form V_dc, ← h_max_eq]; apply h_qmax.2.2 V_dc; rw [h_opt_eq]; exact hne
  · unfold m91_e_psshi_coupled_max m91_e_shaker_avail_ceiling
    have h_rewrite_ceil : (sq F_drive) / ((2 : F) * K_damp) = (sq alpha_piezo * sq F_drive) / (K_damp * ((2 : F) * sq alpha_piezo)) := by
      apply Eq.symm; apply (eq_div_iff_mul_eq (mul_ne_zero two_ne_zero hK_ne)).mpr; apply eq_of_mul_right_cancel (ne_of_gt hSqA)
      calc (((2 : F) * K_damp) * ((sq alpha_piezo * sq F_drive) /
              (K_damp * ((2 : F) * sq alpha_piezo)))) * sq alpha_piezo
        _ = ((sq alpha_piezo * sq F_drive) / (K_damp * ((2 : F) * sq alpha_piezo))) *
              (K_damp * ((2 : F) * sq alpha_piezo)) := by
            rw [mul_comm ((2 : F) * K_damp), mul_assoc, mul_comm (2 : F) K_damp, mul_assoc K_damp (2 : F) (sq alpha_piezo)]
        _ = sq F_drive * sq alpha_piezo := by
            rw [div_mul_cancel _ (mul_ne_zero hK_ne (ne_of_gt (OrderedField.mul_pos two_pos hSqA))), mul_comm]
    rw [h_rewrite_ceil]
    apply m91_div_lt_div_of_pos_denom_lt (OrderedField.mul_pos hSqA hSqF)
      (OrderedField.mul_pos hK (OrderedField.mul_pos two_pos hSqA))
    apply mul_lt_mul_of_pos_left _ hK
    exact m91_lt_add_of_pos_right ((2 : F) * sq alpha_piezo)
      (OrderedField.mul_pos (OrderedField.mul_pos h1mg hCp) hK)
/-! ### 91.10 Clausius Second-Law Switch-ESR Entropy Positivity (Flagship 10) -/

/-- Isothermal ambient reservoir universe entropy increment per SSHI inductive voltage flip: `ΔS_univ = Q_flip_loss / T_amb`. -/
def m91_ds_univ_sshi_flip (C_p V_dc gamma T_amb : F) : F := m91_q_flip_loss C_p V_dc gamma / T_amb

/-- **Flagship Theorem 10 (`invented_m91_sshi_clausius_second_law_switch_esr_entropy_positivity`)**: For every real passive SSHI inductive voltage flip (`C_p > 0`, `V_dc
    > 0`, `0 < gamma < 1`) rejecting switch/inductor ESR heat into an ambient reservoir at `T_amb > 0`: 1. Exact electrostatic energy drop across the flip equals `(C_p *
    sq (-V_dc)) / 2 - (C_p * sq (gamma * V_dc)) / 2 = (C_p * sq V_dc * (1 - sq gamma)) / 2`; 2. `0 < Q_flip_loss` strictly; 3. Clausius universe entropy production
    satisfies `0 < ΔS_univ = Q_flip_loss / T_amb` strictly! -/
theorem invented_m91_sshi_clausius_second_law_switch_esr_entropy_positivity {C_p V_dc gamma T_amb : F} (hCp : (0 : F) < C_p) (hVdc : (0 : F)
    < V_dc) (hg0 : (0 : F) < gamma) (hg1 : gamma < 1) (hTamb : (0 : F) < T_amb) : (C_p * sq (-V_dc)) / (2 : F) - (C_p * sq (gamma * V_dc)) /
    (2 : F) = m91_q_flip_loss C_p V_dc gamma ∧ (0 : F) < m91_q_flip_loss C_p V_dc gamma ∧ (0 : F) < m91_ds_univ_sshi_flip C_p V_dc gamma
    T_amb := by
  have h_id : (C_p * sq (-V_dc)) / (2 : F) - (C_p * sq (gamma * V_dc)) / (2 : F) = m91_q_flip_loss C_p V_dc gamma := by
    unfold m91_q_flip_loss; apply eq_of_mul_right_cancel two_ne_zero
    rw [sub_mul, div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero]; unfold sq
    rw [neg_mul_neg, mul_mul_mul_comm gamma V_dc gamma V_dc, mul_comm (gamma * gamma) (V_dc * V_dc), ← mul_assoc C_p (V_dc * V_dc)]
    calc C_p * (V_dc * V_dc) - (C_p * (V_dc * V_dc)) * (gamma * gamma)
      _ = (C_p * (V_dc * V_dc)) * 1 - (C_p * (V_dc * V_dc)) * (gamma * gamma) := by rw [mul_one]
      _ = (C_p * (V_dc * V_dc)) * ((1 : F) - gamma * gamma) := (mul_sub _ _ _).symm
  have h_q_pos : (0 : F) < m91_q_flip_loss C_p V_dc gamma := by
    unfold m91_q_flip_loss; rw [m91_one_sub_sq_factor gamma]
    exact div_pos
      (OrderedField.mul_pos
        (OrderedField.mul_pos hCp (sq_pos_of_ne_zero (ne_of_gt hVdc)))
        (OrderedField.mul_pos (sub_pos_of_lt hg1) (add_pos m91_one_pos hg0)))
      two_pos
  exact ⟨h_id, h_q_pos, div_pos h_q_pos hTamb⟩

/-! ### 91.11 Subthreshold Low-Vibration Cold-Start Diode-Drop Rescue (Flagship 11) -/

/-- Minimum open-circuit vibration amplitude `V_oc` required for conduction in a passive 4-diode Graetz bridge with diode forward drop `V_d > 0`: `V_oc_min_std = V_dc + 2
    * V_d`. -/
def m91_voc_min_std_diode (V_dc V_d : F) : F := V_dc + (2 : F) * V_d
/-- Minimum open-circuit vibration amplitude `V_oc` required for conduction in Parallel-SSHI (MOSFET switch across `C_p` upstream of the 4-diode bridge with diode drop
    `V_d > 0`): `V_oc_min_psshi = ((1 - gamma) / 2) * (V_dc + 2 * V_d)`. -/
def m91_voc_min_psshi_diode (V_dc V_d gamma : F) : F := (((1 : F) - gamma) / (2 : F)) * (V_dc + (2 : F) * V_d)
/-- Constructive clamped net output charge of a passive 4-diode bridge with forward drop `V_d`. -/
def m91_q_out_std_diode_clamped [DecidableRel (fun a b : F => a < b)]
    (C_p V_oc V_dc V_d : F) : F :=
  if V_dc + (2 : F) * V_d < V_oc then
    (2 : F) * C_p * (V_oc - (V_dc + (2 : F) * V_d))
  else
    0
/-- Net output charge delivered to `V_dc` per half-cycle by Parallel-SSHI with bridge diode drop `V_d`: `Q_out_psshi_diode = 2 * C_p * V_oc - (1 - gamma) * C_p * (V_dc +
    2 * V_d)`. -/
def m91_q_out_psshi_diode (C_p V_oc V_dc V_d gamma : F) : F := (2 : F) * C_p * V_oc - ((1 : F) - gamma) * C_p * (V_dc + (2 : F) * V_d)
/-- Harvested DC bus energy per half-cycle by Parallel-SSHI with bridge diode drop `V_d`: `E_psshi_diode = V_dc * Q_out_psshi_diode`. -/
def m91_e_psshi_diode (C_p V_oc V_dc V_d gamma : F) : F := V_dc * m91_q_out_psshi_diode C_p V_oc V_dc V_d gamma
/-- Strict separation of cold-start vibration thresholds with nonzero diode forward drop `V_d > 0`: `0 < V_oc_min_psshi < (V_dc + 2 * V_d) / 2 < V_oc_min_std`. -/
theorem m91_diode_drop_threshold_ratio_bound {V_dc V_d gamma : F} (hVdc : (0 : F) ≤ V_dc) (hVd : (0 : F) < V_d) (hg0 : (0 : F) < gamma) (hg1
    : gamma < 1) : (0 : F) < m91_voc_min_psshi_diode V_dc V_d gamma ∧ m91_voc_min_psshi_diode V_dc V_d gamma < (V_dc + (2 : F) * V_d) / (2 :
    F) ∧ (V_dc + (2 : F) * V_d) / (2 : F) < m91_voc_min_std_diode V_dc V_d := by
  have h1mg : (0 : F) < (1 : F) - gamma := sub_pos_of_lt hg1
  have hClamp : (0 : F) < V_dc + (2 : F) * V_d := add_pos_of_nonneg_of_pos hVdc (OrderedField.mul_pos two_pos hVd)
  unfold m91_voc_min_psshi_diode m91_voc_min_std_diode
  refine ⟨OrderedField.mul_pos (div_pos h1mg two_pos) hClamp, ?_, ?_⟩
  · have h_1mg_lt_1 : (1 : F) - gamma < 1 := by
      apply lt_of_sub_pos; rw [sub_eq_add_neg (1 : F), neg_sub, add_comm (1 : F), sub_add_cancel]; exact hg0
    have h_half_lt : ((1 : F) - gamma) / (2 : F) < (1 : F) / (2 : F) := by
      rw [div_eq_mul_inv ((1 : F) - gamma), div_eq_mul_inv (1 : F)]; exact mul_lt_mul_of_pos_right h_1mg_lt_1 (inv_pos two_pos)
    have hm := mul_lt_mul_of_pos_right h_half_lt hClamp
    have h_r : ((1 : F) / (2 : F)) * (V_dc + (2 : F) * V_d) = (V_dc + (2 : F) * V_d) / (2 : F) := by
      rw [div_eq_mul_inv (1 : F), one_mul, mul_comm, ← div_eq_mul_inv]
    rw [h_r] at hm; exact hm
  · apply (m91_div_lt_iff_lt_mul two_pos).mpr; rw [m91_mul_two]; exact m91_lt_add_of_pos_right (V_dc + (2 : F) * V_d) hClamp

/-- **Flagship Theorem 11 (`invented_m91_subthreshold_low_vibration_cold_start_diode_drop_rescue`)**: Including nonzero bridge diode forward drop `V_d > 0` (`V_clamp =
    V_dc + 2 * V_d`): 1. The minimum harvestable vibration threshold of Parallel-SSHI is strictly less than half the passive Graetz cutoff (`V_oc_min_psshi < (V_dc + 2 *
    V_d) / 2 < V_dc + 2 * V_d`); 2. Throughout the entire subthreshold dead-zone window `((1 - gamma) / 2) * (V_dc + 2 * V_d) < V_oc ≤ V_dc + 2 * V_d`, the standard
    passive 4-diode bridge harvests **`0` charge (`total cold-start blackout`)**, while Parallel-SSHI delivers **strictly positive charge `Q_out_psshi_diode > 0`** and
    (for `V_dc > 0`) **strictly positive harvested DC energy `E_psshi_diode > 0`**! -/
theorem invented_m91_subthreshold_low_vibration_cold_start_diode_drop_rescue [DecidableRel (fun a b : F => a < b)] {C_p V_dc V_d gamma : F}
    (hCp : (0 : F) < C_p) (hVdc : (0 : F) < V_dc) (hVd : (0 : F) < V_d) (hg0 : (0 : F) < gamma) (hg1 : gamma < 1) : m91_voc_min_psshi_diode
    V_dc V_d gamma < m91_voc_min_std_diode V_dc V_d ∧ (∀ V_oc : F, m91_voc_min_psshi_diode V_dc V_d gamma < V_oc → V_oc ≤
    m91_voc_min_std_diode V_dc V_d → m91_q_out_std_diode_clamped C_p V_oc V_dc V_d = 0 ∧ (0 : F) < m91_q_out_psshi_diode C_p V_oc V_dc V_d
    gamma ∧ (0 : F) < m91_e_psshi_diode C_p V_oc V_dc V_d gamma) := by
  have h_bounds := m91_diode_drop_threshold_ratio_bound (le_of_lt hVdc) hVd hg0 hg1
  refine ⟨OrderedField.lt_trans h_bounds.2.1 h_bounds.2.2, ?_⟩
  intro V_oc h_above_sshi h_below_std
  have h_std_zero : m91_q_out_std_diode_clamped C_p V_oc V_dc V_d = 0 := by
    unfold m91_q_out_std_diode_clamped; unfold m91_voc_min_std_diode at h_below_std; rw [if_neg (hyst_not_lt_iff_le.mpr h_below_std)]
  have h_q_pos : (0 : F) < m91_q_out_psshi_diode C_p V_oc V_dc V_d gamma := by
    unfold m91_q_out_psshi_diode; unfold m91_voc_min_psshi_diode at h_above_sshi; have h2_lt := mul_lt_mul_of_pos_left h_above_sshi two_pos
    have h_lhs_simp : (2 : F) * ((((1 : F) - gamma) / (2 : F)) * (V_dc + (2 : F) * V_d)) = ((1 : F) - gamma) * (V_dc + (2 : F) * V_d) := by
      rw [← mul_assoc (2 : F), mul_div_cancel_left _ two_ne_zero]
    rw [h_lhs_simp] at h2_lt
    have h_factor : (2 : F) * C_p * V_oc - ((1 : F) - gamma) * C_p * (V_dc + (2 : F) * V_d) = C_p * ((2 : F) * V_oc - ((1 : F) - gamma) *
      (V_dc + (2 : F) * V_d)) := by
      rw [mul_sub, ← mul_assoc C_p (2 : F) V_oc, mul_comm C_p (2 : F), ← mul_assoc C_p ((1 : F) - gamma), mul_comm C_p ((1 : F) - gamma)]
    rw [h_factor]; exact OrderedField.mul_pos hCp (sub_pos_of_lt h2_lt)
  exact ⟨h_std_zero, h_q_pos, OrderedField.mul_pos hVdc h_q_pos⟩

/-! ### 91.12 Concrete `gamma = 4/5` (`0.8`) Tenfold (`1,000%`, `+900%` Boost) Rational Witness (Flagship 12) -/

/-- Exact rational arithmetic identities for `m91_five = 5`, `m91_nine = 9`, `m91_ten = 10` and passive inversion factor `gamma = 4 / 5` over any `OrderedField F`. -/
theorem m91_rational_arithmetic_five_nine_ten_identities : (0 : F) < m91_five ∧ (0 : F) < m91_nine ∧ (0 : F) < m91_ten ∧ (0 : F) < (4 : F) /
    m91_five ∧ (4 : F) / m91_five < 1 ∧ (1 : F) - (4 : F) / m91_five = (1 : F) / m91_five ∧ (2 : F) / ((1 : F) - (4 : F) / m91_five) =
    m91_ten ∧ ((1 : F) + (4 : F) / m91_five) / ((1 : F) - (4 : F) / m91_five) = m91_nine ∧ m91_gamma_midpoint_esr m91_nine 1 1 = (4 : F) /
    m91_five := by
  have h5_pos : (0 : F) < m91_five := add_pos four_pos m91_one_pos; have h8_pos : (0 : F) < (4 : F) + 4 := add_pos four_pos four_pos
  have h9_pos : (0 : F) < m91_nine := add_pos h8_pos m91_one_pos; have h10_pos : (0 : F) < m91_ten := add_pos h8_pos two_pos
  have h5_ne : m91_five ≠ (0 : F) := ne_of_gt h5_pos; have h45_pos : (0 : F) < (4 : F) / m91_five := div_pos four_pos h5_pos
  have h1_sub : (1 : F) - (4 : F) / m91_five = (1 : F) / m91_five := by
    apply eq_of_mul_right_cancel h5_ne; rw [sub_mul, one_mul, div_mul_cancel _ h5_ne, div_mul_cancel _ h5_ne]
    unfold m91_five; rw [add_comm (4 : F) 1, add_sub_cancel]
  have h45_lt1 : (4 : F) / m91_five < 1 := by apply lt_of_sub_pos; rw [h1_sub]; exact div_pos m91_one_pos h5_pos
  have h15_ne : ((1 : F) / m91_five) ≠ (0 : F) := ne_of_gt (div_pos m91_one_pos h5_pos)
  have h_2_5_10 : (2 : F) * m91_five = m91_ten := by unfold m91_five m91_ten; rw [m91_two_mul, add_add_add_comm (4 : F) 1 4 1]; rfl
  have h_gain_10 : (2 : F) / ((1 : F) - (4 : F) / m91_five) = m91_ten := by
    rw [h1_sub]; apply Eq.symm; apply (eq_div_iff_mul_eq h15_ne).mpr; apply eq_of_mul_right_cancel h5_ne
    rw [mul_assoc ((1 : F) / m91_five) m91_ten m91_five, mul_comm m91_ten m91_five, ← mul_assoc, div_mul_cancel _ h5_ne, one_mul, h_2_5_10]
  have h1_add : (1 : F) + (4 : F) / m91_five = m91_nine / m91_five := by
    apply eq_of_mul_right_cancel h5_ne; rw [add_mul, one_mul, div_mul_cancel _ h5_ne, div_mul_cancel _ h5_ne]
    unfold m91_five m91_nine; rw [add_comm (4 : F) 1, add_assoc (1 : F) 4 4, add_comm (1 : F) (4 + 4)]
  have h_gain_9 : ((1 : F) + (4 : F) / m91_five) / ((1 : F) - (4 : F) / m91_five) = m91_nine := by
    rw [h1_sub, h1_add]; apply Eq.symm; apply (eq_div_iff_mul_eq h15_ne).mpr; apply eq_of_mul_right_cancel h5_ne
    rw [mul_assoc ((1 : F) / m91_five) m91_nine m91_five, mul_comm m91_nine m91_five, ← mul_assoc, div_mul_cancel _ h5_ne, one_mul,
        div_mul_cancel _ h5_ne]
  have h_esr : m91_gamma_midpoint_esr m91_nine 1 1 = (4 : F) / m91_five := by
    unfold m91_gamma_midpoint_esr; rw [mul_one]
    have h_num : m91_nine - (1 : F) = (4 : F) + 4 := by unfold m91_nine; exact add_sub_cancel ((4 : F) + 4) (1 : F)
    have h_den : m91_nine + (1 : F) = m91_ten := by unfold m91_nine m91_ten; exact add_assoc ((4 : F) + 4) (1 : F) (1 : F)
    rw [h_num, h_den]; apply Eq.symm; apply (eq_div_iff_mul_eq (ne_of_gt h10_pos)).mpr; apply eq_of_mul_right_cancel h5_ne
    rw [mul_assoc m91_ten ((4 : F) / m91_five) m91_five, div_mul_cancel _ h5_ne, ← h_2_5_10, mul_comm ((2 : F) * m91_five) (4 : F),
        ← mul_assoc (4 : F) (2 : F) m91_five, mul_comm (4 : F) (2 : F), m91_two_mul (4 : F)]
  exact ⟨h5_pos, h9_pos, h10_pos, h45_pos, h45_lt1, h1_sub, h_gain_10, h_gain_9, h_esr⟩

/-- **Flagship Theorem 12 (`invented_m91_concrete_gamma_0p8_tenfold_1000_percent_piezo_power_witness`)**: **Concrete Constructive Rational Witness (`gamma = 4/5 = 0.8` →
    `10×` = `1,000%` Piezo Power!)**: Over **ANY** `OrderedField F`, at `gamma = 4 / m91_five` (realized physically by the 2-substep implicit-midpoint `R_sw - L_sw - C_p`
    resonator at `dt_sub = 9, R_sw = 1, C_p = 1`): 1. `0 < 4 / 5 < 1` and `m91_gamma_midpoint_esr 9 1 1 = 4 / 5`; 2. For **EVERY** `C_p > 0, V_oc > 0`: - **Parallel-SSHI
    (`P-SSHI`)** achieves **`10 × E_std_max`** (`1,000%` power = `+900%` boost!), - **Series-SSHI (`S-SSHI`)** achieves **`9 × E_std_max`** (`900%` power = `+800%`
    boost!), - **SECE** achieves **`4 × E_std_max`** (`400%` load-independent power = `+300%` boost!), - Strict power-architecture hierarchy holds: `E_std_max < E_sece <
    E_ssshi_max < E_psshi_max`; 3. At concrete transducer parameters `C_p = 1, V_oc = 2`: `E_std_max = 2`, `E_sece = 8`, `E_ssshi_max = 18`, and `E_psshi_max = 20 = 10 *
    2`! -/
theorem invented_m91_concrete_gamma_0p8_tenfold_1000_percent_piezo_power_witness : (0 : F) < (4 : F) / m91_five ∧ (4 : F) / m91_five < 1 ∧
    m91_gamma_midpoint_esr m91_nine 1 1 = (4 : F) / m91_five ∧ (∀ C_p V_oc : F, (0 : F) < C_p → (0 : F) < V_oc → m91_e_psshi_max C_p V_oc
    ((4 : F) / m91_five) = m91_ten * m91_e_std_max C_p V_oc ∧ m91_e_ssshi_max C_p V_oc ((4 : F) / m91_five) = m91_nine * m91_e_std_max C_p
    V_oc ∧ m91_u_sece_peak C_p V_oc = (4 : F) * m91_e_std_max C_p V_oc ∧ m91_e_std_max C_p V_oc < m91_u_sece_peak C_p V_oc ∧ m91_u_sece_peak
    C_p V_oc < m91_e_ssshi_max C_p V_oc ((4 : F) / m91_five) ∧ m91_e_ssshi_max C_p V_oc ((4 : F) / m91_five) < m91_e_psshi_max C_p V_oc ((4
    : F) / m91_five)) ∧ m91_e_std_max 1 2 = (2 : F) ∧ m91_u_sece_peak 1 2 = (4 : F) + 4 ∧ m91_e_ssshi_max 1 2 ((4 : F) / m91_five) =
    m91_nine * (2 : F) ∧ m91_e_psshi_max 1 2 ((4 : F) / m91_five) = m91_ten * (2 : F) := by
  have h_id := m91_rational_arithmetic_five_nine_ten_identities (F := F)
  have h_std2 : m91_e_std_max (1 : F) (2 : F) = (2 : F) := by
    unfold m91_e_std_max sq; rw [one_mul, mul_div_cancel_right (2 : F) two_ne_zero]
  refine ⟨h_id.2.2.2.1, h_id.2.2.2.2.1, h_id.2.2.2.2.2.2.2.2, ?_, h_std2, ?_, ?_, ?_⟩
  · intro C_p V_oc hCp hVoc
    have h_std_pos : (0 : F) < m91_e_std_max C_p V_oc := by
      unfold m91_e_std_max; exact div_pos (OrderedField.mul_pos hCp (sq_pos_of_ne_zero (ne_of_gt hVoc))) two_pos
    have h_p : m91_e_psshi_max C_p V_oc ((4 : F) / m91_five) = m91_ten * m91_e_std_max C_p V_oc := by
      rw [(invented_m91_parallel_sshi_unbounded_power_gain_over_standard_rectifier hCp hVoc h_id.2.2.2.1 h_id.2.2.2.2.1).2.2.2.1,
          h_id.2.2.2.2.2.2.1]
    have h_s : m91_e_ssshi_max C_p V_oc ((4 : F) / m91_five) = m91_nine * m91_e_std_max C_p V_oc := by
      unfold m91_e_ssshi_max; rw [h_id.2.2.2.2.2.2.2.1]
    have h_sece : m91_u_sece_peak C_p V_oc = (4 : F) * m91_e_std_max C_p V_oc := (m91_sece_peak_open_circuit_energy_fourfold C_p V_oc).2
    have h_1_lt_4 : (1 : F) < 4 := by
      apply lt_of_sub_pos
      have hs : (4 : F) - 1 = 3 := by
        show ((1 : F) + 1) + (1 + 1) - 1 = ((1 : F) + 1) + 1; rw [← add_assoc ((1 : F) + 1) 1 1, add_sub_cancel]
      rw [hs]; exact (three_pos (F := F))
    have h_4_lt_9 : (4 : F) < m91_nine := by unfold m91_nine; rw [add_assoc (4 : F) 4 1]; exact m91_lt_add_of_pos_right (4 : F) h_id.1
    have h_9_lt_10 : (m91_nine : F) < m91_ten := by
      unfold m91_nine m91_ten; show ((4 : F) + 4) + 1 < ((4 : F) + 4) + ((1 : F) + 1)
      rw [← add_assoc ((4 : F) + 4) (1 : F) (1 : F)]; exact m91_lt_add_of_pos_right (((4 : F) + 4) + (1 : F)) m91_one_pos
    refine ⟨h_p, h_s, h_sece, ?_, ?_, ?_⟩
    · rw [h_sece]; have hm := mul_lt_mul_of_pos_right h_1_lt_4 h_std_pos; rw [one_mul] at hm; exact hm
    · rw [h_sece, h_s]; exact mul_lt_mul_of_pos_right h_4_lt_9 h_std_pos
    · rw [h_s, h_p]; exact mul_lt_mul_of_pos_right h_9_lt_10 h_std_pos
  · rw [(m91_sece_peak_open_circuit_energy_fourfold (1 : F) 2).2, h_std2, m91_mul_two 4]
  · unfold m91_e_ssshi_max; rw [h_id.2.2.2.2.2.2.2.1, h_std2]
  · rw [(invented_m91_parallel_sshi_unbounded_power_gain_over_standard_rectifier
          m91_one_pos (two_pos (F := F)) h_id.2.2.2.1 h_id.2.2.2.2.1).2.2.2.1,
        h_id.2.2.2.2.2.2.1, h_std2]

end SynchronizedSwitchHarvestingOnInductorSSHIOver900PercentPiezoBoostModule
