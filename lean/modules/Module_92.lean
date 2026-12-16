/-! ## Module 92: Shattering the "`50%` Maximum-Power-Transfer Efficiency Trap" Dogma in Electrical Generators via Over-Coupled Reactive Conjugate Cancellation, Lossless `DC-DC` Impedance Decoupling, & Pulsed Burst Extraction (`Init`-Only, Zero `Classical.choice`) -/

section ShatteringFiftyPercentMaximumPowerTransferEfficiencyDogmaModule

variable {F : Type u} [OrderedField F]

/-! ### Section 92.1: Physical Generator, Reactive Load, Converter, & Electro-Thermal Structures -/

/-- Practical electrical Thévenin generator `(V_oc, R_s, X_s)` with open-circuit EMF `V_oc`,
    winding resistance `R_s`, and internal series reactance `X_s` (`+ω L_s` or `-1/(ω C_s)`). -/
structure m92_ReactiveGenerator (F : Type u) where
  V_oc : F
  R_s  : F
  X_s  : F

/-- Series reactive load `(R_L + j X_L)` connected across a generator port. -/
structure m92_ReactiveLoad (F : Type u) where
  R_L : F
  X_L : F

/-- Discrete electro-reactive-thermal generator step ledger coupling EMF work, reactive field storage,
    winding calorimetry, Fourier ambient heat rejection at `T_amb`, and exported load power. -/
structure m92_ElectroThermalGenStep (F : Type u) where
  U_react_0 : F
  U_react_1 : F
  C_th      : F
  T_0       : F
  T_1       : F
  T_eff     : F
  T_amb     : F
  G_th      : F
  dt        : F
  P_load    : F
  P_heat    : F
  W_emf     : F

/-- Constructive natural-number embedding into `OrderedField F` (`0 ↦ 0`, `n + 1 ↦ n + 1`). -/
def m92_nat : Nat → F
  | 0 => 0
  | n + 1 => m92_nat n + 1

/-- Rational constants `9, 10, 12, 19, 20, 26, 100, 234` in `OrderedField F`. -/
def m92_nine : F := (4 + 4) + 1
def m92_ten : F := (4 + 4) + 2
def m92_twelve : F := (4 + 4) + 4
def m92_nineteen : F := (4 * 4) + 3
def m92_twenty : F := (4 * 4) + 4
def m92_twentysix : F := 2 * ((4 * 3) + 1)
def m92_hundred : F := ((4 + 4) + 2) * ((4 + 4) + 2)
def m92_two_thirty_four : F := ((4 + 4) + 1) * (2 * ((4 * 3) + 1))
/-- Resistive Thévenin loop current `I = V_oc / (R_s + R_L)`. -/
def m92_resistive_current (V_oc R_s R_L : F) : F := V_oc / (R_s + R_L)

/-- Useful electrical power delivered to resistive load `R_L`: `P_L = R_L * (V_oc / (R_s + R_L))^2`. -/
def m92_resistive_load_power (V_oc R_s R_L : F) : F := R_L * sq (V_oc / (R_s + R_L))
/-- Internal Joule heat dissipated inside generator winding `R_s`: `P_heat = R_s * (V_oc / (R_s + R_L))^2`. -/
def m92_resistive_heat_power (V_oc R_s R_L : F) : F := R_s * sq (V_oc / (R_s + R_L))

/-- Total electromagnetic source power `P_src = V_oc * (V_oc / (R_s + R_L))`. -/
def m92_resistive_source_power (V_oc R_s R_L : F) : F := V_oc * (V_oc / (R_s + R_L))
/-- Generator electrical conversion efficiency `η = R_L / (R_s + R_L)`. -/
def m92_resistive_efficiency (R_s R_L : F) : F := R_L / (R_s + R_L)

/-- Classical Jacobi resistive maximum power ceiling `P_max = V_oc^2 / (4 * R_s)`. -/
def m92_jacobi_pmax (V_oc R_s : F) : F := sq V_oc / (4 * R_s)
/-- Active real power delivered to reactive load `(R_L, X_L)` by reactive generator `(V_oc, R_s, X_s)`. -/
def m92_reactive_load_power (V_oc R_s X_s R_L X_L : F) : F := (R_L * sq V_oc) / (sq (R_s + R_L) + sq (X_s + X_L))

/-- Active real power delivered to an uncompensated resistive load `R_L` (`X_L = 0`). -/
def m92_uncomp_load_power (V_oc R_s X_s R_L : F) : F := (R_L * sq V_oc) / (sq (R_s + R_L) + sq X_s)
/-- Virtual input port resistance `R_in = m^2 * R_fixed` of an ideal lossless `DC-DC` stage. -/
def m92_dcdc_virtual_impedance (m R_fixed : F) : F := sq m * R_fixed

/-- Net electrical output power of a prime-mover alternator `P_elec = P_prime - R_s * I^2`. -/
def m92_prime_mover_elec_power (P_prime R_s I : F) : F := P_prime - R_s * sq I
/-- Shaft-to-electrical efficiency of a prime-mover alternator `η_alt = (P_prime - R_s * I^2) / P_prime`. -/
def m92_prime_mover_efficiency (P_prime R_s I : F) : F := (P_prime - R_s * sq I) / P_prime

/-- Active-pulse instantaneous burst power `P_burst = P_harv / D` over duty ratio `D`. -/
def m92_pulsed_burst_power (P_harv D : F) : F := P_harv / D
/-- Passive full-wave diode-bridge DC output power `(V_gen - R_s * I - 2 * V_d) * I`. -/
def m92_diode_bridge_load_power (V_gen R_s V_d I : F) : F := (V_gen - R_s * I - 2 * V_d) * I

/-- Active synchronous MOSFET bridge DC output power `(V_gen - (R_s + 2 * R_mos) * I) * I`. -/
def m92_sync_bridge_load_power (V_gen R_s R_mos I : F) : F := (V_gen - (R_s + 2 * R_mos) * I) * I
/-- Passive full-wave diode-bridge efficiency `(V_gen - R_s * I - 2 * V_d) / V_gen`. -/
def m92_diode_bridge_efficiency (V_gen R_s V_d I : F) : F := (V_gen - R_s * I - 2 * V_d) / V_gen

/-- Active synchronous MOSFET bridge efficiency `(V_gen - (R_s + 2 * R_mos) * I) / V_gen`. -/
def m92_sync_bridge_efficiency (V_gen R_s R_mos I : F) : F := (V_gen - (R_s + 2 * R_mos) * I) / V_gen
/-- Isothermal Clausius ambient universe entropy production rate `ΔS_dot = P_heat / T_amb`. -/
def m92_clausius_entropy_rate (P_heat T_amb : F) : F := P_heat / T_amb

/-! ### Section 92.2: Exact OrderedField Rational, Quadratic, & Fraction Helpers -/

/-- Doubling identity `2 * x = x + x` and `x * 2 = x + x`. -/
theorem m92_two_mul (x : F) : (2 : F) * x = x + x ∧ x * 2 = x + x := by
  have h1 : (2 : F) * x = x + x := by
    show ((1 : F) + 1) * x = x + x
    rw [add_mul 1 1 x, one_mul]
  exact ⟨h1, (mul_comm x 2).trans h1⟩

/-- Exact identity `2 * 2 = 4` and `4 * x = 2 * (2 * x)`. -/
theorem m92_four_eq_two_mul_two (x : F) : (2 : F) * 2 = 4 ∧ (4 : F) * x = 2 * (2 * x) := by
  have h22 : (2 : F) * 2 = 4 := (m92_two_mul (2 : F)).1
  refine ⟨h22, ?_⟩
  rw [← h22, mul_assoc]

/-- Square of a quotient: `sq (a / b) = sq a / sq b` for `b ≠ 0`. -/
theorem m92_sq_div {a b : F} (hb : b ≠ 0) : sq (a / b) = sq a / sq b := by
  have hsqb : sq b ≠ 0 := mul_ne_zero hb hb
  apply eq_of_mul_right_cancel hsqb
  rw [div_mul_cancel _ hsqb]; unfold sq; rw [mul_mul_mul_comm (a / b) (a / b) b b, div_mul_cancel a hb]

/-- Cross-multiplication characterization of fraction equality `a / b = c / d ↔ a * d = c * b`. -/
theorem m92_div_eq_div_iff {a b c d : F} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b = c / d ↔ a * d = c * b := by
  constructor
  · intro h
    calc a * d
      _ = ((a / b) * b) * d := by rw [div_mul_cancel a hb]
      _ = ((c / d) * d) * b := by rw [h, mul_assoc (c / d) b d, mul_comm b d, ← mul_assoc]
      _ = c * b := by rw [div_mul_cancel c hd]
  · intro h
    apply eq_of_mul_right_cancel (mul_ne_zero hb hd)
    rw [← mul_assoc (a / b) b d, div_mul_cancel a hb, h, mul_comm b d, ← mul_assoc (c / d) d b, div_mul_cancel c hd]

/-- Exact difference of two fractions `(a / b) - (c / d) = (a * d - c * b) / (b * d)`. -/
theorem m92_div_sub_div {a b c d : F} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) - (c / d) = (a * d - c * b) / (b * d) := by
  have hbd : b * d ≠ 0 := mul_ne_zero hb hd
  apply eq_of_mul_right_cancel hbd
  rw [div_mul_cancel _ hbd, sub_mul, ← mul_assoc (a / b) b d, div_mul_cancel a hb,
      mul_comm b d, ← mul_assoc (c / d) d b, div_mul_cancel c hd]

/-- Cross-multiplication characterization of strict fraction inequality `a / b < c / d ↔ a * d < c * b`. -/
theorem m92_div_lt_div_iff {a b c d : F} (hb : (0 : F) < b) (hd : (0 : F) < d) :
    a / b < c / d ↔ a * d < c * b := by
  have hb_ne : b ≠ 0 := ne_of_gt hb
  have hd_ne : d ≠ 0 := ne_of_gt hd
  have hdb_pos : (0 : F) < d * b := OrderedField.mul_pos hd hb
  constructor
  · intro hlt
    have hsub : (0 : F) < (c / d) - (a / b) := sub_pos_of_lt hlt
    rw [m92_div_sub_div hd_ne hb_ne] at hsub
    have hmul := mul_lt_mul_of_pos_right hsub hdb_pos
    rw [zero_mul, div_mul_cancel _ (ne_of_gt hdb_pos)] at hmul; exact lt_of_sub_pos hmul
  · intro hmul
    have hq : (0 : F) < (c * b - a * d) / (d * b) := div_pos (sub_pos_of_lt hmul) hdb_pos
    rw [← m92_div_sub_div hd_ne hb_ne] at hq; exact lt_of_sub_pos hq

/-- Cross-multiplication characterization of non-strict fraction inequality `a / b ≤ c / d ↔ a * d ≤ c * b`. -/
theorem m92_div_le_div_iff {a b c d : F} (hb : (0 : F) < b) (hd : (0 : F) < d) :
    a / b ≤ c / d ↔ a * d ≤ c * b := by
  constructor
  · intro hle
    cases (le_iff_lt_or_eq (a / b) (c / d)).mp hle with
    | inl hlt => exact le_of_lt ((m92_div_lt_div_iff hb hd).mp hlt)
    | inr heq =>
      exact (le_iff_lt_or_eq _ _).mpr (Or.inr ((m92_div_eq_div_iff (ne_of_gt hb) (ne_of_gt hd)).mp heq))
  · intro hle
    cases (le_iff_lt_or_eq (a * d) (c * b)).mp hle with
    | inl hlt => exact le_of_lt ((m92_div_lt_div_iff hb hd).mpr hlt)
    | inr heq =>
      exact (le_iff_lt_or_eq _ _).mpr (Or.inr ((m92_div_eq_div_iff (ne_of_gt hb) (ne_of_gt hd)).mpr heq))

/-- Binomial square identities `sq (a + b)`, `sq (a - b)`, and `(a - b) * (a + b) = sq a - sq b`. -/
theorem m92_binomial_sq_identities (a b : F) :
    sq (a + b) = (sq a + 2 * (a * b)) + sq b ∧ sq (a - b) = (sq a - 2 * (a * b)) + sq b ∧
    (a - b) * (a + b) = sq a - sq b := by
  have h2ab : 2 * (a * b) = a * b + a * b := (m92_two_mul (a * b)).1
  have h_add : sq (a + b) = (sq a + 2 * (a * b)) + sq b := by
    unfold sq
    rw [mul_add (a + b) a b, add_mul, add_mul, mul_comm b a, ← add_assoc (a * a + a * b) (a * b) (b * b),
        add_assoc (a * a) (a * b) (a * b), ← h2ab]
  have h_sub : sq (a - b) = (sq a - 2 * (a * b)) + sq b := by
    unfold sq
    rw [mul_sub (a - b) a b, sub_mul, sub_mul, mul_comm b a, sub_eq_add_neg (a * a - a * b) (a * b - b * b), neg_sub,
        sub_eq_add_neg (a * a) (a * b), sub_eq_add_neg (b * b) (a * b),
        add_add_add_comm (a * a) (-(a * b)) (b * b) (-(a * b)), add_assoc (a * a) (b * b) _, add_comm (b * b) _,
        ← add_assoc (a * a) _ (b * b), ← neg_add (a * b) (a * b), ← sub_eq_add_neg, ← h2ab]
  have h_diff : (a - b) * (a + b) = sq a - sq b := by
    unfold sq; rw [mul_add (a - b) a b, sub_mul, sub_mul, mul_comm b a, sub_add_sub_cancel (a * a) (a * b) (b * b)]
  exact ⟨h_add, h_sub, h_diff⟩

/-- Exact Jacobi quadratic completion identity `sq (R_s + R_L) - 4 * (R_s * R_L) = sq (R_L - R_s)`. -/
theorem m92_sq_add_sub_four_mul (R_s R_L : F) :
    sq (R_s + R_L) - 4 * (R_s * R_L) = sq (R_L - R_s) := by
  rw [(m92_binomial_sq_identities R_s R_L).1, (m92_binomial_sq_identities R_L R_s).2.1,
      mul_comm R_L R_s, (m92_four_eq_two_mul_two (R_s * R_L)).2, (m92_two_mul (2 * (R_s * R_L))).1]
  let X := 2 * (R_s * R_L)
  show ((sq R_s + X) + sq R_L) - (X + X) = (sq R_L - X) + sq R_s
  rw [add_comm (sq R_s) X, add_assoc X (sq R_s) (sq R_L), add_comm (sq R_s) (sq R_L),
      add_comm X (sq R_L + sq R_s), sub_eq_add_neg, neg_add, add_assoc (sq R_L + sq R_s) X ((-X) + (-X)),
      ← add_assoc X (-X) (-X), add_neg_cancel, zero_add, add_assoc (sq R_L) (sq R_s) (-X), add_comm (sq R_s) (-X),
      ← add_assoc (sq R_L) (-X) (sq R_s), ← sub_eq_add_neg]

/-- Positive square-ordering monotonicity: for `0 ≤ a` and `0 < b`,
    `(sq a < sq b → a < b)` and `(sq a ≤ sq b → a ≤ b)`. -/
theorem m92_order_of_sq_order {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) :
    (sq a < sq b → a < b) ∧ (sq a ≤ sq b → a ≤ b) := by
  have hsum_pos : (0 : F) < b + a := add_pos_of_pos_of_nonneg hb ha
  have hsum_inv : (0 : F) < inv (b + a) := inv_pos hsum_pos
  have hsum_ne : b + a ≠ 0 := ne_of_gt hsum_pos
  have hdiff_id : (b - a) * (b + a) = sq b - sq a := (m92_binomial_sq_identities b a).2.2
  refine ⟨?_, ?_⟩
  · intro hlt
    have hsq_pos : (0 : F) < sq b - sq a := sub_pos_of_lt hlt
    rw [← hdiff_id] at hsq_pos
    have hm := mul_lt_mul_of_pos_right hsq_pos hsum_inv
    rw [zero_mul, mul_assoc, mul_inv_cancel hsum_ne, mul_one] at hm; exact lt_of_sub_pos hm
  · intro hle
    cases (le_iff_lt_or_eq (sq a) (sq b)).mp hle with
    | inl hlt =>
      have hsq_pos : (0 : F) < sq b - sq a := sub_pos_of_lt hlt
      rw [← hdiff_id] at hsq_pos
      have hm := mul_lt_mul_of_pos_right hsq_pos hsum_inv
      rw [zero_mul, mul_assoc, mul_inv_cancel hsum_ne, mul_one] at hm; exact le_of_lt (lt_of_sub_pos hm)
    | inr heq =>
      have hz : (b - a) * (b + a) = 0 := by rw [hdiff_id, heq, sub_self]
      have hba0 : b - a = 0 := by
        calc b - a = ((b - a) * (b + a)) * inv (b + a) := by
              rw [mul_assoc, mul_inv_cancel hsum_ne, mul_one]
          _ = 0 := by rw [hz, zero_mul]
      rw [sub_eq_zero_iff.mp hba0]; exact le_refl a

/-- Constructive square-magnitude witness (`Zero Classical.choice`): for `X_s ≠ 0`, `∃ c > 0, sq c = sq X_s`. -/
theorem m92_abs_sq_witness_of_ne_zero {X_s : F} (hX : X_s ≠ 0) :
    ∃ c : F, (0 : F) < c ∧ sq c = sq X_s := by
  cases OrderedField.lt_trichotomy 0 X_s with
  | inl hpos => exact ⟨X_s, hpos, rfl⟩
  | inr hrest =>
    cases hrest with
    | inl heq => exact False.elim (hX heq.symm)
    | inr hneg => exact ⟨-X_s, neg_pos_of_neg hneg, neg_mul_neg X_s X_s⟩

/-- Rational quotient form `m92_resistive_load_power V_oc R_s R_L = (R_L * sq V_oc) / sq (R_s + R_L)`. -/
theorem m92_resistive_load_power_alt {V_oc R_s R_L : F} (hden : R_s + R_L ≠ 0) :
    m92_resistive_load_power V_oc R_s R_L = (R_L * sq V_oc) / sq (R_s + R_L) := by
  unfold m92_resistive_load_power
  rw [m92_sq_div hden, div_eq_mul_inv (sq V_oc) (sq (R_s + R_L)), ← mul_assoc R_L (sq V_oc) _, ← div_eq_mul_inv]

/-- Efficiency complement identity `1 - η = R_s / (R_s + R_L)` for `R_s + R_L ≠ 0`. -/
theorem m92_efficiency_complement {R_s R_L : F} (hden : R_s + R_L ≠ 0) :
    1 - m92_resistive_efficiency R_s R_L = R_s / (R_s + R_L) := by
  unfold m92_resistive_efficiency; apply eq_of_mul_right_cancel hden
  rw [sub_mul, one_mul, div_mul_cancel _ hden, div_mul_cancel _ hden, add_sub_cancel]

/-- Exact efficiency of an over-matched load `R_L = k * R_s`: `η = k / (k + 1)`. -/
theorem m92_efficiency_overmatched_formula {R_s k : F} (hRs : R_s ≠ 0) (hk1 : k + 1 ≠ 0) :
    m92_resistive_efficiency R_s (k * R_s) = k / (k + 1) := by
  unfold m92_resistive_efficiency
  have hsum : R_s + k * R_s = (k + 1) * R_s := by rw [add_mul, one_mul, add_comm]
  rw [hsum]; apply (m92_div_eq_div_iff (mul_ne_zero hk1 hRs) hk1).mpr
  rw [mul_comm (k * R_s) (k + 1), ← mul_assoc (k + 1) k R_s, mul_comm (k + 1) k, mul_assoc]

/-- Exact load power of an over-matched load `R_L = k * R_s`:
    `m92_resistive_load_power V_oc R_s (k * R_s) = (k / sq (k + 1)) * (sq V_oc / R_s)`. -/
theorem m92_comp_power_overmatched_formula {V_oc R_s k : F} (hRs : R_s ≠ 0) (hk1 : k + 1 ≠ 0) :
    m92_resistive_load_power V_oc R_s (k * R_s) = (k / sq (k + 1)) * (sq V_oc / R_s) := by
  have hsum : R_s + k * R_s = (k + 1) * R_s := by rw [add_mul, one_mul, add_comm]
  have hden : R_s + k * R_s ≠ 0 := by rw [hsum]; exact mul_ne_zero hk1 hRs
  rw [m92_resistive_load_power_alt hden, hsum]
  have hsq_k1 : sq (k + 1) ≠ 0 := mul_ne_zero hk1 hk1
  have hsq_den : sq ((k + 1) * R_s) ≠ 0 := mul_ne_zero (mul_ne_zero hk1 hRs) (mul_ne_zero hk1 hRs)
  have h_rhs : (k / sq (k + 1)) * (sq V_oc / R_s) = (k * sq V_oc) / (sq (k + 1) * R_s) := by
    apply eq_of_mul_right_cancel (mul_ne_zero hsq_k1 hRs)
    rw [div_mul_cancel _ (mul_ne_zero hsq_k1 hRs), mul_mul_mul_comm (k / sq (k + 1)) (sq V_oc / R_s) (sq (k + 1)) R_s,
        div_mul_cancel _ hsq_k1, div_mul_cancel _ hRs]
  rw [h_rhs]; apply (m92_div_eq_div_iff hsq_den (mul_ne_zero hsq_k1 hRs)).mpr
  unfold sq; rw [mul_assoc k R_s (V_oc * V_oc), mul_comm R_s (V_oc * V_oc), ← mul_assoc k (V_oc * V_oc) R_s,
      mul_assoc (k * (V_oc * V_oc)) R_s (((k + 1) * (k + 1)) * R_s),
      mul_comm ((k + 1) * (k + 1)) R_s, ← mul_assoc R_s R_s ((k + 1) * (k + 1)), mul_comm (R_s * R_s) ((k + 1) * (k + 1)),
      mul_mul_mul_comm (k + 1) (k + 1) R_s R_s]

/-- Over-matched efficiency bounds: for `1 < k`, `1 / 2 < k / (k + 1) < 1`, and
    `(1 - eps) / eps < k → 1 - eps < k / (k + 1)` for all `0 < eps`. -/
theorem m92_overmatched_efficiency_bounds {k : F} (hk : (1 : F) < k) :
    ((1 : F) / 2 < k / (k + 1) ∧ k / (k + 1) < 1) ∧
    (∀ eps : F, (0 : F) < eps → (1 - eps) / eps < k → 1 - eps < k / (k + 1)) := by
  have h01 : (0 : F) < 1 := OrderedField.zero_lt_one
  have hk_pos : (0 : F) < k := OrderedField.lt_trans h01 hk
  have hk1_pos : (0 : F) < k + 1 := add_pos hk_pos h01
  have hk1_ne : k + 1 ≠ 0 := ne_of_gt hk1_pos
  have h_gt_half : (1 : F) / 2 < k / (k + 1) := by
    apply (m92_div_lt_div_iff two_pos hk1_pos).mpr; rw [one_mul, (m92_two_mul k).2]; exact OrderedField.add_lt_add_left hk k
  have h_lt_one : k / (k + 1) < 1 := by
    have h_k_lt : k < k + 1 := by
      have h0 := OrderedField.add_lt_add_left h01 k
      rw [add_zero] at h0; exact h0
    have hm := mul_lt_mul_of_pos_right h_k_lt (inv_pos hk1_pos)
    rw [mul_inv_cancel hk1_ne, ← div_eq_mul_inv] at hm; exact hm
  refine ⟨⟨h_gt_half, h_lt_one⟩, ?_⟩
  intro eps heps hk_eps
  have h1 : 1 - eps < k * eps := by
    have hm := mul_lt_mul_of_pos_right hk_eps heps
    rw [div_mul_cancel _ (ne_of_gt heps)] at hm; exact hm
  have h2 : (1 : F) < (k + 1) * eps := by
    have ha := OrderedField.add_lt_add_left h1 eps
    rw [add_comm eps (1 - eps), sub_add_cancel, add_comm eps (k * eps)] at ha; rw [add_mul k 1 eps, one_mul]; exact ha
  have h3 : (1 - eps) * (k + 1) < k := by
    apply lt_of_sub_pos
    have hdiff : k - (1 - eps) * (k + 1) = (k + 1) * eps - 1 := by
      rw [sub_mul 1 eps (k + 1), one_mul, mul_comm eps (k + 1), sub_eq_add_neg k ((k + 1) - (k + 1) * eps), neg_sub,
          sub_eq_add_neg ((k + 1) * eps) (k + 1), ← add_assoc k ((k + 1) * eps) (-(k + 1)),
          add_comm k ((k + 1) * eps), neg_add, add_assoc ((k + 1) * eps) k ((-k) + (-1)),
          ← add_assoc k (-k) (-1), add_neg_cancel, zero_add, ← sub_eq_add_neg]
    rw [hdiff]; exact sub_pos_of_lt h2
  have hm := mul_lt_mul_of_pos_right h3 (inv_pos hk1_pos)
  rw [mul_assoc, mul_inv_cancel hk1_ne, mul_one, ← div_eq_mul_inv] at hm; exact hm

/-- Exact reactive conjugate cancellation (`X_L = - X_s`) reduces active load power to pure resistive power. -/
theorem m92_reactive_conjugate_cancellation_reduces_to_resistive
    {V_oc R_s X_s R_L : F} (hden : R_s + R_L ≠ 0) :
    m92_reactive_load_power V_oc R_s X_s R_L (-X_s) = m92_resistive_load_power V_oc R_s R_L := by
  unfold m92_reactive_load_power
  have hsq0 : sq (0 : F) = 0 := mul_zero 0
  rw [add_neg_cancel, hsq0, add_zero, m92_resistive_load_power_alt hden]

/-- **Universal Square-Root-Free Uncompensated Denominator AM-GM Decomposition**:
    `sq (R_s + R_L) + sq X_s = ((2 * (R_s + c)) * R_L + sq (R_L - c)) + ((sq R_s + sq X_s) - sq c)`. -/
theorem m92_uncomp_denominator_amgm_decomposition (R_s X_s R_L c : F) :
    sq (R_s + R_L) + sq X_s = ((2 * (R_s + c)) * R_L + sq (R_L - c)) + ((sq R_s + sq X_s) - sq c) := by
  rw [(m92_binomial_sq_identities R_s R_L).1, (m92_binomial_sq_identities R_L c).2.1]
  have h_lin : (2 * (R_s + c)) * R_L + (sq R_L - 2 * (R_L * c)) = 2 * (R_s * R_L) + sq R_L := by
    rw [mul_add 2 R_s c, add_mul, mul_assoc 2 R_s R_L, mul_assoc 2 c R_L, mul_comm c R_L,
        sub_eq_add_neg, add_assoc (2 * (R_s * R_L)) (2 * (R_L * c)) _, add_comm (sq R_L) (-(2 * (R_L * c))),
        ← add_assoc (2 * (R_L * c)) (-(2 * (R_L * c))) (sq R_L), add_neg_cancel, zero_add]
  calc ((sq R_s + 2 * (R_s * R_L)) + sq R_L) + sq X_s
    _ = (2 * (R_s * R_L) + sq R_L) + (sq R_s + sq X_s) := by
        rw [add_comm (sq R_s) (2 * (R_s * R_L)), add_assoc (2 * (R_s * R_L)) (sq R_s) (sq R_L),
            add_comm (sq R_s) (sq R_L), ← add_assoc (2 * (R_s * R_L)) (sq R_L) (sq R_s),
            add_assoc (2 * (R_s * R_L) + sq R_L) (sq R_s) (sq X_s)]
    _ = ((2 * (R_s + c)) * R_L + (sq R_L - 2 * (R_L * c))) + (sq c + ((sq R_s + sq X_s) - sq c)) := by
        rw [← h_lin, add_comm (sq c) ((sq R_s + sq X_s) - sq c), sub_add_cancel]
    _ = ((2 * (R_s + c)) * R_L + ((sq R_L - 2 * (R_L * c)) + sq c)) + ((sq R_s + sq X_s) - sq c) := by
        rw [← add_assoc ((2 * (R_s + c)) * R_L + (sq R_L - 2 * (R_L * c))) (sq c) _,
            add_assoc ((2 * (R_s + c)) * R_L) (sq R_L - 2 * (R_L * c)) (sq c)]

/-- **Universal Dual-Load Cross-Power Factorization Identity**:
    `R_1 * sq (R_s + R_2) - R_2 * sq (R_s + R_1) = (R_1 - R_2) * (sq R_s - R_1 * R_2)`. -/
theorem m92_load_power_cross_diff_factorization (R_s R_1 R_2 : F) :
    R_1 * sq (R_s + R_2) - R_2 * sq (R_s + R_1) = (R_1 - R_2) * (sq R_s - R_1 * R_2) := by
  rw [(m92_binomial_sq_identities R_s R_2).1, (m92_binomial_sq_identities R_s R_1).1]
  have hmid : R_1 * (2 * (R_s * R_2)) = R_2 * (2 * (R_s * R_1)) := by
    rw [← mul_assoc R_1 2 (R_s * R_2), mul_comm R_1 2, mul_assoc 2 R_1 (R_s * R_2),
        ← mul_assoc R_2 2 (R_s * R_1), mul_comm R_2 2, mul_assoc 2 R_2 (R_s * R_1),
        ← mul_assoc R_1 R_s R_2, mul_comm R_1 R_s, mul_assoc R_s R_1 R_2,
        mul_comm R_1 R_2, ← mul_assoc R_2 R_s R_1, mul_comm R_2 R_s, mul_assoc R_s R_2 R_1]
  have hlhs :
      R_1 * ((sq R_s + 2 * (R_s * R_2)) + sq R_2) - R_2 * ((sq R_s + 2 * (R_s * R_1)) + sq R_1) =
        (R_1 * sq R_s - R_2 * sq R_s) + (R_1 * sq R_2 - R_2 * sq R_1) := by
    rw [mul_add R_1 _ (sq R_2), mul_add R_1 (sq R_s) _, mul_add R_2 _ (sq R_1), mul_add R_2 (sq R_s) _, hmid,
        ← sub_add_sub_comm (R_1 * sq R_s + R_2 * (2 * (R_s * R_1))) _ (R_1 * sq R_2) _,
        ← sub_add_sub_comm (R_1 * sq R_s) (R_2 * sq R_s) _ _, sub_self, add_zero]
  have hrhs :
      (R_1 - R_2) * (sq R_s - R_1 * R_2) = (R_1 * sq R_s - R_2 * sq R_s) + (R_1 * sq R_2 - R_2 * sq R_1) := by
    rw [mul_sub (R_1 - R_2) (sq R_s) (R_1 * R_2), sub_mul R_1 R_2 (sq R_s), sub_mul R_1 R_2 (R_1 * R_2)]
    have h1 : R_1 * (R_1 * R_2) = R_2 * sq R_1 := by unfold sq; rw [← mul_assoc R_1 R_1 R_2, mul_comm (R_1 * R_1) R_2]
    have h2 : R_2 * (R_1 * R_2) = R_1 * sq R_2 := by
      unfold sq; rw [mul_comm R_1 R_2, ← mul_assoc R_2 R_2 R_1, mul_comm (R_2 * R_2) R_1]
    rw [h1, h2, sub_eq_add_neg (R_1 * sq R_s - R_2 * sq R_s) _, neg_sub]
  exact hlhs.trans hrhs.symm

/-- Ideal lossless `DC-DC` / transformer port kinematics conserves power and synthesizes `m^2 * R_fixed`. -/
theorem m92_dcdc_lossless_power_invariance
    (R_fixed : F) {m V_in V_load I_in I_load : F} (hV : V_in = m * V_load) (hI : I_load = m * I_in) :
    V_in * I_in = V_load * I_load ∧ (V_load = R_fixed * I_load → V_in = m92_dcdc_virtual_impedance m R_fixed * I_in) := by
  refine ⟨?_, ?_⟩
  · rw [hV, hI, mul_assoc m V_load I_in, mul_comm V_load I_in,
        ← mul_assoc m I_in V_load, mul_comm (m * I_in) V_load]
  · intro hOhm
    unfold m92_dcdc_virtual_impedance sq
    rw [hV, hOhm, hI, ← mul_assoc R_fixed m I_in, ← mul_assoc m (R_fixed * m) I_in, mul_comm R_fixed m, ← mul_assoc m m R_fixed]

/-- Semiring homomorphism & positivity properties of `m92_nat : Nat → F`. -/
theorem m92_nat_algebra :
    (∀ n : Nat, (0 : F) ≤ m92_nat n ∧ (0 : F) < m92_nat (n + 1)) ∧
    (∀ a b : Nat, (m92_nat (a + b) : F) = m92_nat a + m92_nat b) ∧
    (∀ a b : Nat, (m92_nat (a * b) : F) = m92_nat a * m92_nat b) := by
  have h01 : (0 : F) < 1 := OrderedField.zero_lt_one
  have h_pos : ∀ n : Nat, (0 : F) ≤ m92_nat n ∧ (0 : F) < m92_nat (n + 1) := by
    intro n
    induction n with
    | zero =>
      show (0 : F) ≤ 0 ∧ (0 : F) < (0 : F) + 1
      rw [zero_add]; exact ⟨le_refl 0, h01⟩
    | succ k ih =>
      refine ⟨le_of_lt ih.2, ?_⟩
      show (0 : F) < m92_nat (k + 1) + 1
      exact add_pos ih.2 h01
  have h_add : ∀ a b : Nat, (m92_nat (a + b) : F) = m92_nat a + m92_nat b := by
    intro a b
    induction b with
    | zero => show (m92_nat a : F) = m92_nat a + 0; exact (add_zero _).symm
    | succ k ih =>
      show (m92_nat (a + k) : F) + 1 = m92_nat a + (m92_nat k + 1)
      rw [ih, add_assoc]
  have h_mul : ∀ a b : Nat, (m92_nat (a * b) : F) = m92_nat a * m92_nat b := by
    intro a b
    induction b with
    | zero => show (0 : F) = m92_nat a * 0; exact (mul_zero _).symm
    | succ k ih =>
      rw [Nat.mul_succ a k, h_add (a * k) a, ih]
      show (m92_nat a : F) * m92_nat k + m92_nat a = m92_nat a * (m92_nat k + 1)
      rw [mul_add, mul_one]
  exact ⟨h_pos, h_add, h_mul⟩

/-- Finite-sum of a constant array `finSum N (fun _ => c) = m92_nat N * c`. -/
theorem m92_finSum_const : ∀ (N : Nat) (c : F), finSum N (fun _ => c) = m92_nat N * c
  | 0, c => (zero_mul c).symm
  | n + 1, c => by
    show finSum n (fun _ => c) + c = (m92_nat n + 1) * c
    rw [m92_finSum_const n c, add_mul, one_mul]

/-- Exact generator heat-to-load ratio `P_heat = ((1 - η) / η) * P_L` and `(1 - η) / η = R_s / R_L`. -/
theorem m92_heat_to_load_ratio_identity {V_oc R_s R_L : F}
    (hRs : (0 : F) < R_s) (hRL : (0 : F) < R_L) :
    let eta := m92_resistive_efficiency R_s R_L
    (1 - eta) / eta = R_s / R_L ∧
    m92_resistive_heat_power V_oc R_s R_L = ((1 - eta) / eta) * m92_resistive_load_power V_oc R_s R_L := by
  dsimp only
  have hden_pos : (0 : F) < R_s + R_L := add_pos hRs hRL
  have hden_ne : R_s + R_L ≠ 0 := ne_of_gt hden_pos
  have hRL_ne : R_L ≠ 0 := ne_of_gt hRL
  have heta_ne : m92_resistive_efficiency R_s R_L ≠ 0 := ne_of_gt (div_pos hRL hden_pos)
  have h_ratio : (1 - m92_resistive_efficiency R_s R_L) / m92_resistive_efficiency R_s R_L = R_s / R_L := by
    rw [m92_efficiency_complement hden_ne]; apply (m92_div_eq_div_iff heta_ne hRL_ne).mpr; unfold m92_resistive_efficiency
    rw [div_eq_mul_inv R_s (R_s + R_L), div_eq_mul_inv R_L (R_s + R_L), mul_comm (R_s * inv (R_s + R_L)) R_L,
        ← mul_assoc R_L R_s _, ← mul_assoc R_s R_L _, mul_comm R_L R_s]
  refine ⟨h_ratio, ?_⟩
  rw [h_ratio]; unfold m92_resistive_heat_power m92_resistive_load_power
  rw [← mul_assoc (R_s / R_L) R_L _, div_mul_cancel _ hRL_ne]

/-- Exact Thévenin loop First-Law power conservation `P_load + P_heat = P_source`. -/
theorem m92_resistive_kvl_power_conservation {V_oc R_s R_L : F} (hden : R_s + R_L ≠ 0) :
    m92_resistive_load_power V_oc R_s R_L + m92_resistive_heat_power V_oc R_s R_L = m92_resistive_source_power V_oc R_s R_L := by
  unfold m92_resistive_load_power m92_resistive_heat_power m92_resistive_source_power sq
  rw [← add_mul R_L R_s _, add_comm R_L R_s, ← mul_assoc (R_s + R_L) (V_oc / (R_s + R_L)) _,
      mul_comm (R_s + R_L) (V_oc / (R_s + R_L)), div_mul_cancel _ hden]

/-- Machine-checked rational arithmetic identities for the concrete `R_s = 1, X_s = 12, R_L = 9`
    and `95%` (`19 / 20`) supercapacitor burst witnesses over any `OrderedField F`. -/
theorem m92_witness_arithmetic_identities (F : Type u) [OrderedField F] :
    (0 : F) < m92_nine ∧ (0 : F) < m92_ten ∧ (0 : F) < m92_twelve ∧ (0 : F) < m92_nineteen ∧ (0 : F) < m92_twenty ∧
    (0 : F) < m92_twentysix ∧ (0 : F) < m92_hundred ∧ (1 : F) < m92_nine ∧ (m92_nine : F) + 1 = m92_ten ∧
    sq (m92_ten : F) = m92_hundred ∧ (2 : F) * ((1 : F) + m92_twelve) = m92_twentysix ∧
    (m92_nine : F) * m92_twentysix = m92_two_thirty_four ∧ (m92_nineteen : F) + 1 = m92_twenty ∧
    sq (m92_twenty : F) = (4 : F) * m92_hundred := by
  have h01 : (0 : F) < 1 := OrderedField.zero_lt_one
  have h8_pos : (0 : F) < (4 : F) + 4 := add_pos four_pos four_pos
  have h9_pos : (0 : F) < m92_nine := add_pos h8_pos h01
  have h10_pos : (0 : F) < m92_ten := add_pos h8_pos two_pos
  have h12_pos : (0 : F) < m92_twelve := add_pos h8_pos four_pos
  have h16_pos : (0 : F) < (4 : F) * 4 := OrderedField.mul_pos four_pos four_pos
  have h19_pos : (0 : F) < m92_nineteen := add_pos h16_pos three_pos
  have h20_pos : (0 : F) < m92_twenty := add_pos h16_pos four_pos
  have h13_pos : (0 : F) < (4 * 3 : F) + 1 := add_pos (OrderedField.mul_pos four_pos three_pos) h01
  have h26_pos : (0 : F) < m92_twentysix := OrderedField.mul_pos two_pos h13_pos
  have h100_pos : (0 : F) < m92_hundred := OrderedField.mul_pos h10_pos h10_pos
  have h1_lt_9 : (1 : F) < m92_nine := by
    unfold m92_nine
    have h0 := OrderedField.add_lt_add_left h8_pos (1 : F)
    rw [add_zero, add_comm (1 : F) ((4 : F) + 4)] at h0; exact h0
  have h9_1_10 : (m92_nine : F) + 1 = m92_ten := by
    unfold m92_nine m92_ten
    show (((4 : F) + 4) + 1) + 1 = ((4 : F) + 4) + (1 + 1)
    exact add_assoc ((4 : F) + 4) 1 1
  have h43_12 : (4 : F) * 3 = m92_twelve := by
    unfold m92_twelve
    show (4 : F) * (2 + 1) = ((4 : F) + 4) + 4
    rw [mul_add (4 : F) 2 1, mul_one, (m92_two_mul (4 : F)).2]
  have h26_id : (2 : F) * ((1 : F) + m92_twelve) = m92_twentysix := by
    unfold m92_twentysix; rw [h43_12, add_comm (1 : F) m92_twelve]
  have h19_1_20 : (m92_nineteen : F) + 1 = m92_twenty := by
    unfold m92_nineteen m92_twenty
    show (((4 : F) * 4) + ((1 + 1) + 1)) + 1 = ((4 : F) * 4) + ((1 + 1) + (1 + 1))
    rw [add_assoc ((4 : F) * 4) ((1 + 1) + 1) 1, add_assoc ((1 : F) + 1) 1 1]
  have h20_eq : (m92_twenty : F) = 2 * m92_ten := by
    unfold m92_twenty m92_ten; rw [(m92_two_mul (((4 : F) + 4) + 2)).1]
    have h44 : (4 : F) * 4 = ((4 : F) + 4) + (4 + 4) := by
      show (4 : F) * (2 + 2) = ((4 : F) + 4) + (4 + 4)
      rw [mul_add (4 : F) 2 2, (m92_two_mul (4 : F)).2]
    rw [h44, add_add_add_comm ((4 : F) + 4) 2 (4 + 4) 2]
    rfl
  have hsq20 : sq (m92_twenty : F) = (4 : F) * m92_hundred := by
    rw [h20_eq]; unfold sq m92_hundred m92_ten
    rw [mul_mul_mul_comm (2 : F) (((4 : F) + 4) + 2) 2 (((4 : F) + 4) + 2), (m92_four_eq_two_mul_two ((1 : F))).1]
  exact ⟨h9_pos, h10_pos, h12_pos, h19_pos, h20_pos, h26_pos, h100_pos, h1_lt_9, h9_1_10, rfl, h26_id, rfl, h19_1_20, hsq20⟩

/-! ### Section 92.3: The 12 Flagship Theorems Shattering the `50%` Generator Efficiency Dogma -/

/-- **Theorem 92.1 (`invented_m92_resistive_jacobi_maximum_power_fifty_percent_efficiency_trap`)**:
    **The Classical Resistive Jacobi `50%` Maximum-Power-Transfer Efficiency Trap & Exact Pareto Parabola.**
    For any resistive Thévenin generator `(V_oc ≠ 0, R_s > 0)` loaded by `R_L > 0`:
    1. `P_L ≤ P_max = sq V_oc / (4 * R_s)` with `P_L = P_max ↔ R_L = R_s` (unique peak),
    2. At `R_L = R_s`, generator efficiency is trapped at **`η = 1 / 2` (`50%`)** (`P_heat = P_L`), and
    3. Across EVERY load `R_L > 0`, **`P_L / P_max = 4 * η * (1 - η)`** (Universal Pareto Parabola)! -/
theorem invented_m92_resistive_jacobi_maximum_power_fifty_percent_efficiency_trap
    {V_oc R_s R_L : F} (hVoc : V_oc ≠ 0) (hRs : (0 : F) < R_s) (hRL : (0 : F) < R_L) :
    let P_L := m92_resistive_load_power V_oc R_s R_L
    let P_max := m92_jacobi_pmax V_oc R_s
    let eta := m92_resistive_efficiency R_s R_L
    (P_max - P_L = (sq V_oc * sq (R_L - R_s)) / ((4 * R_s) * sq (R_s + R_L))) ∧ (P_L ≤ P_max ∧ (P_L = P_max ↔ R_L = R_s)) ∧
    (m92_resistive_efficiency R_s R_s = (1 : F) / 2 ∧
      m92_resistive_heat_power V_oc R_s R_s = m92_resistive_load_power V_oc R_s R_s) ∧
    (P_L / P_max = 4 * eta * (1 - eta)) := by
  dsimp only
  have hVoc_sq_pos : (0 : F) < sq V_oc := sq_pos_of_ne_zero hVoc
  have h4Rs_pos : (0 : F) < 4 * R_s := OrderedField.mul_pos four_pos hRs
  have h4Rs_ne : 4 * R_s ≠ 0 := ne_of_gt h4Rs_pos
  have hsum_pos : (0 : F) < R_s + R_L := add_pos hRs hRL
  have hsum_ne : R_s + R_L ≠ 0 := ne_of_gt hsum_pos
  have hsq_sum_pos : (0 : F) < sq (R_s + R_L) := sq_pos_of_ne_zero hsum_ne
  have hsq_sum_ne : sq (R_s + R_L) ≠ 0 := ne_of_gt hsq_sum_pos
  have hden_pos : (0 : F) < (4 * R_s) * sq (R_s + R_L) := OrderedField.mul_pos h4Rs_pos hsq_sum_pos
  have h_deficit :
      m92_jacobi_pmax V_oc R_s - m92_resistive_load_power V_oc R_s R_L =
        (sq V_oc * sq (R_L - R_s)) / ((4 * R_s) * sq (R_s + R_L)) := by
    unfold m92_jacobi_pmax; rw [m92_resistive_load_power_alt hsum_ne, m92_div_sub_div h4Rs_ne hsq_sum_ne]
    have h4 : (R_L * sq V_oc) * (4 * R_s) = sq V_oc * (4 * (R_s * R_L)) := by
      rw [mul_comm R_L (sq V_oc), mul_assoc (sq V_oc) R_L (4 * R_s), mul_comm R_L (4 * R_s), mul_assoc 4 R_s R_L]
    rw [h4, ← mul_sub (sq V_oc) (sq (R_s + R_L)) (4 * (R_s * R_L)), m92_sq_add_sub_four_mul R_s R_L]
  have h_le : m92_resistive_load_power V_oc R_s R_L ≤ m92_jacobi_pmax V_oc R_s := by
    apply hyst_sub_nonneg_iff.mp
    rw [h_deficit, div_eq_mul_inv]; exact mul_nonneg (mul_nonneg (le_of_lt hVoc_sq_pos) (sq_nonneg (R_L - R_s)))
      (le_of_lt (inv_pos hden_pos))
  have h_uniq : m92_resistive_load_power V_oc R_s R_L = m92_jacobi_pmax V_oc R_s ↔ R_L = R_s := by
    constructor
    · intro heq
      have hz : (sq V_oc * sq (R_L - R_s)) / ((4 * R_s) * sq (R_s + R_L)) = 0 := by rw [← h_deficit, heq, sub_self]
      have hnum0 : sq V_oc * sq (R_L - R_s) = 0 := by
        have hm := congrArg (fun x => x * ((4 * R_s) * sq (R_s + R_L))) hz
        dsimp only at hm; rw [div_mul_cancel _ (ne_of_gt hden_pos), zero_mul] at hm; exact hm
      cases OrderedField.lt_trichotomy (R_L - R_s) 0 with
      | inl hlt =>
        have hne : R_L - R_s ≠ 0 := fun h0 => OrderedField.lt_irrefl 0 (h0 ▸ hlt)
        exact False.elim (ne_of_gt (OrderedField.mul_pos hVoc_sq_pos (sq_pos_of_ne_zero hne)) hnum0)
      | inr hrest =>
        cases hrest with
        | inl h0 => exact sub_eq_zero_iff.mp h0
        | inr hgt =>
          exact False.elim
            (ne_of_gt (OrderedField.mul_pos hVoc_sq_pos (sq_pos_of_ne_zero (ne_of_gt hgt))) hnum0)
    · intro hRL_eq
      have h0 : m92_jacobi_pmax V_oc R_s - m92_resistive_load_power V_oc R_s R_L = 0 := by
        rw [h_deficit, hRL_eq, sub_self]; unfold sq; rw [mul_zero (0 : F), mul_zero, div_eq_mul_inv, zero_mul]
      exact (sub_eq_zero_iff.mp h0).symm
  have h_trap_50 :
      m92_resistive_efficiency R_s R_s = (1 : F) / 2 ∧
        m92_resistive_heat_power V_oc R_s R_s = m92_resistive_load_power V_oc R_s R_s := by
    refine ⟨?_, rfl⟩
    unfold m92_resistive_efficiency; apply (m92_div_eq_div_iff (ne_of_gt (add_pos hRs hRs)) two_ne_zero).mpr
    rw [one_mul, (m92_two_mul R_s).2]
  have h_pareto :
      m92_resistive_load_power V_oc R_s R_L / m92_jacobi_pmax V_oc R_s =
        4 * m92_resistive_efficiency R_s R_L * (1 - m92_resistive_efficiency R_s R_L) := by
    have hpmax_ne : m92_jacobi_pmax V_oc R_s ≠ 0 := ne_of_gt (div_pos hVoc_sq_pos h4Rs_pos)
    apply eq_of_mul_right_cancel hpmax_ne; rw [div_mul_cancel _ hpmax_ne, m92_efficiency_complement hsum_ne]
    unfold m92_resistive_efficiency m92_jacobi_pmax; rw [m92_resistive_load_power_alt hsum_ne]
    apply eq_of_mul_right_cancel hsq_sum_ne; rw [div_mul_cancel _ hsq_sum_ne]; apply Eq.symm; unfold sq
    calc (((4 * (R_L / (R_s + R_L))) * (R_s / (R_s + R_L))) * ((V_oc * V_oc) / (4 * R_s))) *
          ((R_s + R_L) * (R_s + R_L))
      _ = ((4 * ((R_L / (R_s + R_L)) * (R_s + R_L))) * ((R_s / (R_s + R_L)) * (R_s + R_L))) * ((V_oc * V_oc) / (4 * R_s)) := by
          rw [mul_assoc ((4 * (R_L / (R_s + R_L))) * (R_s / (R_s + R_L))) _ _,
              mul_comm ((V_oc * V_oc) / (4 * R_s)) ((R_s + R_L) * (R_s + R_L)),
              ← mul_assoc ((4 * (R_L / (R_s + R_L))) * (R_s / (R_s + R_L))) _ _,
              mul_mul_mul_comm (4 * (R_L / (R_s + R_L))) (R_s / (R_s + R_L)) (R_s + R_L) (R_s + R_L),
              mul_assoc 4 (R_L / (R_s + R_L)) (R_s + R_L)]
      _ = R_L * ((4 * R_s) * ((V_oc * V_oc) / (4 * R_s))) := by
          rw [div_mul_cancel _ hsum_ne, div_mul_cancel _ hsum_ne, mul_assoc 4 R_L R_s, mul_comm R_L R_s, ← mul_assoc 4 R_s R_L,
              mul_assoc (4 * R_s) R_L _, mul_comm R_L _, ← mul_assoc (4 * R_s) _ R_L, mul_comm _ R_L]
      _ = R_L * (V_oc * V_oc) := by rw [mul_div_cancel_left _ h4Rs_ne]
  exact ⟨h_deficit, ⟨h_le, h_uniq⟩, h_trap_50, h_pareto⟩

/-- **Theorem 92.2 (`invented_m92_reactive_generator_uncompensated_resistive_load_severe_power_collapse_nogo`)**:
    **Severe Uncompensated Resistive-Load Power Collapse in Practical Reactive Generators (`X_s ≠ 0`).**
    Even at the optimal pure resistor `R_L_mag > 0` (`sq R_L_mag = sq R_s + sq X_s`, `R_s < R_L_mag`),
    uncompensated output power is strictly capped at
    `P_uncomp_max = sq V_oc / (2 * (R_s + R_L_mag)) < sq V_oc / (4 * R_s)` and collapses strictly
    below `sq V_oc / (2 * X_mag)` (`sq X_mag = sq X_s`, `X_mag > 0`) as `|X_s| >> R_s`! -/
theorem invented_m92_reactive_generator_uncompensated_resistive_load_severe_power_collapse_nogo
    {V_oc R_s X_s R_L_mag : F}
    (hVoc : V_oc ≠ 0) (hRs : (0 : F) < R_s) (hXs : X_s ≠ 0)
    (hRmag_pos : (0 : F) < R_L_mag) (hRmag_sq : sq R_L_mag = sq R_s + sq X_s) :
    let P_uncomp_max := sq V_oc / (2 * (R_s + R_L_mag))
    (R_s < R_L_mag) ∧ (m92_uncomp_load_power V_oc R_s X_s R_L_mag = P_uncomp_max) ∧
    (∀ R_L : F, (0 : F) < R_L → m92_uncomp_load_power V_oc R_s X_s R_L ≤ P_uncomp_max ∧
      (m92_uncomp_load_power V_oc R_s X_s R_L = P_uncomp_max ↔ R_L = R_L_mag)) ∧
    (P_uncomp_max < m92_jacobi_pmax V_oc R_s) ∧
    (∀ X_mag : F, (0 : F) < X_mag → sq X_mag = sq X_s → P_uncomp_max < sq V_oc / (2 * X_mag)) := by
  dsimp only
  have hVoc_sq_pos : (0 : F) < sq V_oc := sq_pos_of_ne_zero hVoc
  have hXs_sq_pos : (0 : F) < sq X_s := sq_pos_of_ne_zero hXs
  have hRs_lt_mag : R_s < R_L_mag := by
    apply (m92_order_of_sq_order (le_of_lt hRs) hRmag_pos).1; rw [hRmag_sq]
    have h0 := OrderedField.add_lt_add_left hXs_sq_pos (sq R_s)
    rw [add_zero] at h0; exact h0
  have h2sum_pos : (0 : F) < 2 * (R_s + R_L_mag) := OrderedField.mul_pos two_pos (add_pos hRs hRmag_pos)
  have h2sum_ne : 2 * (R_s + R_L_mag) ≠ 0 := ne_of_gt h2sum_pos
  have h_at_mag : m92_uncomp_load_power V_oc R_s X_s R_L_mag = sq V_oc / (2 * (R_s + R_L_mag)) := by
    unfold m92_uncomp_load_power
    have hsq0 : sq (0 : F) = 0 := mul_zero 0
    have hden_id : sq (R_s + R_L_mag) + sq X_s = (2 * (R_s + R_L_mag)) * R_L_mag := by
      rw [m92_uncomp_denominator_amgm_decomposition R_s X_s R_L_mag R_L_mag, hRmag_sq, sub_self, sub_self, hsq0, add_zero, add_zero]
    rw [hden_id]; apply (m92_div_eq_div_iff (mul_ne_zero h2sum_ne (ne_of_gt hRmag_pos)) h2sum_ne).mpr
    rw [mul_comm (R_L_mag * sq V_oc) (2 * (R_s + R_L_mag)), ← mul_assoc (2 * (R_s + R_L_mag)) R_L_mag (sq V_oc),
        mul_comm ((2 * (R_s + R_L_mag)) * R_L_mag) (sq V_oc)]
  have h_global_opt :
      ∀ R_L : F, (0 : F) < R_L → m92_uncomp_load_power V_oc R_s X_s R_L ≤ sq V_oc / (2 * (R_s + R_L_mag)) ∧
        (m92_uncomp_load_power V_oc R_s X_s R_L = sq V_oc / (2 * (R_s + R_L_mag)) ↔ R_L = R_L_mag) := by
    intro R_L hRL
    have hden_RL_id : sq (R_s + R_L) + sq X_s = (2 * (R_s + R_L_mag)) * R_L + sq (R_L - R_L_mag) := by
      rw [m92_uncomp_denominator_amgm_decomposition R_s X_s R_L R_L_mag, hRmag_sq, sub_self, add_zero]
    have hden_RL_pos : (0 : F) < sq (R_s + R_L) + sq X_s := add_pos (sq_pos_of_ne_zero (ne_of_gt (add_pos hRs hRL))) hXs_sq_pos
    unfold m92_uncomp_load_power
    have hbase : (R_L * sq V_oc) * (2 * (R_s + R_L_mag)) = sq V_oc * ((2 * (R_s + R_L_mag)) * R_L) := by
      rw [mul_comm R_L (sq V_oc), mul_assoc (sq V_oc) R_L _, mul_comm R_L _]
    have h_le : (R_L * sq V_oc) / (sq (R_s + R_L) + sq X_s) ≤ sq V_oc / (2 * (R_s + R_L_mag)) := by
      apply (m92_div_le_div_iff hden_RL_pos h2sum_pos).mpr
      rw [hden_RL_id, mul_add (sq V_oc) _ (sq (R_L - R_L_mag)), hbase]; apply hyst_sub_nonneg_iff.mp
      rw [add_comm (sq V_oc * ((2 * (R_s + R_L_mag)) * R_L)) _, add_sub_cancel]
      exact mul_nonneg (le_of_lt hVoc_sq_pos) (sq_nonneg (R_L - R_L_mag))
    refine ⟨h_le, ?_⟩
    constructor
    · intro heq
      have hmul := (m92_div_eq_div_iff (ne_of_gt hden_RL_pos) h2sum_ne).mp heq
      rw [hden_RL_id, mul_add (sq V_oc) _ (sq (R_L - R_L_mag)), hbase] at hmul
      have hsq0 : sq V_oc * sq (R_L - R_L_mag) = 0 := by
        apply add_left_cancel (a := sq V_oc * ((2 * (R_s + R_L_mag)) * R_L))
        rw [add_zero]; exact hmul.symm
      cases OrderedField.lt_trichotomy (R_L - R_L_mag) 0 with
      | inl hlt =>
        have hne : R_L - R_L_mag ≠ 0 := fun h => OrderedField.lt_irrefl 0 (h ▸ hlt)
        exact False.elim (ne_of_gt (OrderedField.mul_pos hVoc_sq_pos (sq_pos_of_ne_zero hne)) hsq0)
      | inr hrest =>
        cases hrest with
        | inl h0 => exact sub_eq_zero_iff.mp h0
        | inr hgt =>
          exact False.elim
            (ne_of_gt (OrderedField.mul_pos hVoc_sq_pos (sq_pos_of_ne_zero (ne_of_gt hgt))) hsq0)
    · intro hEq; rw [hEq]; exact h_at_mag
  have h_lt_jacobi : sq V_oc / (2 * (R_s + R_L_mag)) < m92_jacobi_pmax V_oc R_s := by
    unfold m92_jacobi_pmax; apply (m92_div_lt_div_iff h2sum_pos (OrderedField.mul_pos four_pos hRs)).mpr
    apply mul_lt_mul_of_pos_left _ hVoc_sq_pos
    rw [(m92_four_eq_two_mul_two R_s).2, (m92_two_mul R_s).1]
    exact mul_lt_mul_of_pos_left (OrderedField.add_lt_add_left hRs_lt_mag R_s) two_pos
  have h_lt_xcap :
      ∀ X_mag : F, (0 : F) < X_mag → sq X_mag = sq X_s → sq V_oc / (2 * (R_s + R_L_mag)) < sq V_oc / (2 * X_mag) := by
    intro X_mag hXmag_pos hXmag_sq
    have hX_lt_mag : X_mag < R_L_mag := by
      apply (m92_order_of_sq_order (le_of_lt hXmag_pos) hRmag_pos).1; rw [hRmag_sq, hXmag_sq, add_comm (sq R_s) (sq X_s)]
      have h0 := OrderedField.add_lt_add_left (sq_pos_of_ne_zero (ne_of_gt hRs)) (sq X_s)
      rw [add_zero] at h0; exact h0
    have hX_lt_sum : X_mag < R_s + R_L_mag := by
      have h0 := OrderedField.add_lt_add_left hRs R_L_mag
      rw [add_zero, add_comm R_L_mag R_s] at h0; exact OrderedField.lt_trans hX_lt_mag h0
    apply (m92_div_lt_div_iff h2sum_pos (OrderedField.mul_pos two_pos hXmag_pos)).mpr
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hX_lt_sum two_pos) hVoc_sq_pos
  exact ⟨hRs_lt_mag, h_at_mag, h_global_opt, h_lt_jacobi, h_lt_xcap⟩

/-- **Theorem 92.3 (`invented_m92_square_root_free_universal_uncompensated_power_upper_bound`)**:
    **Square-Root-Free 100%-Rational Universal Upper Bound on Uncompensated Reactive Generator Power.**
    For ANY `(V_oc, R_s > 0, X_s)` and ANY `c > 0` over any `OrderedField F` (zero square roots!):
    1. `sq c ≤ sq R_s + sq X_s → ∀ R_L > 0, m92_uncomp_load_power V_oc R_s X_s R_L ≤ sq V_oc / (2 * (R_s + c))`,
    2. `V_oc ≠ 0 → sq c < sq R_s + sq X_s → ∀ R_L > 0, m92_uncomp_load_power V_oc R_s X_s R_L < sq V_oc / (2 * (R_s + c))`! -/
theorem invented_m92_square_root_free_universal_uncompensated_power_upper_bound
    {V_oc R_s X_s c : F} (hRs : (0 : F) < R_s) (hc : (0 : F) < c) :
    (sq c ≤ sq R_s + sq X_s → ∀ R_L : F, (0 : F) < R_L → m92_uncomp_load_power V_oc R_s X_s R_L ≤ sq V_oc / (2 * (R_s + c))) ∧
    (V_oc ≠ 0 → sq c < sq R_s + sq X_s → ∀ R_L : F, (0 : F) < R_L →
        m92_uncomp_load_power V_oc R_s X_s R_L < sq V_oc / (2 * (R_s + c))) := by
  have h2sum_pos : (0 : F) < 2 * (R_s + c) := OrderedField.mul_pos two_pos (add_pos hRs hc)
  refine ⟨?_, ?_⟩
  · intro h_sq_le R_L hRL
    unfold m92_uncomp_load_power
    have hden_pos : (0 : F) < sq (R_s + R_L) + sq X_s :=
      add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (ne_of_gt (add_pos hRs hRL))) (sq_nonneg X_s)
    apply (m92_div_le_div_iff hden_pos h2sum_pos).mpr
    rw [m92_uncomp_denominator_amgm_decomposition R_s X_s R_L c, add_assoc ((2 * (R_s + c)) * R_L) (sq (R_L - c)) _,
        mul_add (sq V_oc) ((2 * (R_s + c)) * R_L) _,
        mul_comm R_L (sq V_oc), mul_assoc (sq V_oc) R_L _, mul_comm R_L (2 * (R_s + c))]
    apply hyst_sub_nonneg_iff.mp
    rw [add_comm (sq V_oc * ((2 * (R_s + c)) * R_L)) _, add_sub_cancel]; exact mul_nonneg (sq_nonneg V_oc)
      (add_nonneg (sq_nonneg (R_L - c)) (hyst_sub_nonneg_iff.mpr h_sq_le))
  · intro hVoc h_sq_lt R_L hRL
    unfold m92_uncomp_load_power
    have hden_pos : (0 : F) < sq (R_s + R_L) + sq X_s :=
      add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (ne_of_gt (add_pos hRs hRL))) (sq_nonneg X_s)
    apply (m92_div_lt_div_iff hden_pos h2sum_pos).mpr
    rw [m92_uncomp_denominator_amgm_decomposition R_s X_s R_L c, add_assoc ((2 * (R_s + c)) * R_L) (sq (R_L - c)) _,
        mul_add (sq V_oc) ((2 * (R_s + c)) * R_L) _,
        mul_comm R_L (sq V_oc), mul_assoc (sq V_oc) R_L _, mul_comm R_L (2 * (R_s + c))]
    apply lt_of_sub_pos; rw [add_comm (sq V_oc * ((2 * (R_s + c)) * R_L)) _, add_sub_cancel]
    exact OrderedField.mul_pos (sq_pos_of_ne_zero hVoc)
      (add_pos_of_nonneg_of_pos (sq_nonneg (R_L - c)) (sub_pos_of_lt h_sq_lt))

/-- **Theorem 92.4 (`invented_m92_overcoupled_reactive_cancellation_simultaneously_beats_power_and_90pct_efficiency`)**:
    **Shattering Both Sides of the Dogma Simultaneously via Over-Coupled Reactive Conjugate Cancellation.**
    Cancel generator reactance `X_L = - X_s` and load by `R_L = k * R_s` (`k > 1`):
    1. Generator efficiency reaches `η_comp = k / (k + 1) > 1 / 2`, exceeding ANY target `1 - eps < η_comp < 1`
    (e.g. `90%`, `99%`!) whenever `(1 - eps) / eps < k`, and
    2. Under EITHER `sq (k + 1) * R_s < 2 * k * (R_s + c)` (`sq c ≤ sq R_s + sq X_s`, including `c = R_L_mag`)
    OR the pure square-root-free `Q_s` threshold `sq ((sq k + 1) * R_s) ≤ 4 * sq k * sq X_s`,
    the `> 90%`-efficient generator delivers **STRICTLY MORE ABSOLUTE WATTS than EVERY uncompensated
    resistor `R_u > 0`** (`P_uncomp(R_u) < P_comp(k * R_s)`)! -/
theorem invented_m92_overcoupled_reactive_cancellation_simultaneously_beats_power_and_90pct_efficiency
    {V_oc R_s X_s k : F} (hVoc : V_oc ≠ 0) (hRs : (0 : F) < R_s) (hXs : X_s ≠ 0) (hk : (1 : F) < k) :
    let eta_comp := m92_resistive_efficiency R_s (k * R_s)
    let P_comp := m92_reactive_load_power V_oc R_s X_s (k * R_s) (-X_s)
    (eta_comp = k / (k + 1) ∧ (1 : F) / 2 < eta_comp ∧ eta_comp < 1) ∧
    (∀ eps : F, (0 : F) < eps → (1 - eps) / eps < k → 1 - eps < eta_comp) ∧
    (∀ c : F, (0 : F) < c → sq c ≤ sq R_s + sq X_s → sq (k + 1) * R_s < 2 * k * (R_s + c) →
      ∀ R_u : F, (0 : F) < R_u → m92_uncomp_load_power V_oc R_s X_s R_u < P_comp) ∧
    (sq ((sq k + 1) * R_s) ≤ 4 * sq k * sq X_s → ∀ R_u : F, (0 : F) < R_u → m92_uncomp_load_power V_oc R_s X_s R_u < P_comp) := by
  dsimp only
  have h01 : (0 : F) < 1 := OrderedField.zero_lt_one
  have hk_pos : (0 : F) < k := OrderedField.lt_trans h01 hk
  have hk1_pos : (0 : F) < k + 1 := add_pos hk_pos h01
  have hk1_ne : k + 1 ≠ 0 := ne_of_gt hk1_pos
  have hRs_ne : R_s ≠ 0 := ne_of_gt hRs
  have hsum_ne : R_s + k * R_s ≠ 0 := ne_of_gt (add_pos hRs (OrderedField.mul_pos hk_pos hRs))
  have heta_eq : m92_resistive_efficiency R_s (k * R_s) = k / (k + 1) := m92_efficiency_overmatched_formula hRs_ne hk1_ne
  have hbnds := m92_overmatched_efficiency_bounds hk
  have hVoc_sq_pos : (0 : F) < sq V_oc := sq_pos_of_ne_zero hVoc
  have hPcomp_eq :
      m92_reactive_load_power V_oc R_s X_s (k * R_s) (-X_s) = (k * sq V_oc) / (sq (k + 1) * R_s) := by
    rw [m92_reactive_conjugate_cancellation_reduces_to_resistive hsum_ne, m92_comp_power_overmatched_formula hRs_ne hk1_ne]
    have hsq_k1_ne : sq (k + 1) ≠ 0 := ne_of_gt (sq_pos_of_ne_zero hk1_ne)
    apply eq_of_mul_right_cancel (mul_ne_zero hsq_k1_ne hRs_ne)
    rw [div_mul_cancel _ (mul_ne_zero hsq_k1_ne hRs_ne), mul_mul_mul_comm (k / sq (k + 1)) (sq V_oc / R_s) (sq (k + 1)) R_s,
        div_mul_cancel _ hsq_k1_ne, div_mul_cancel _ hRs_ne]
  have hsqk1_Rs_pos : (0 : F) < sq (k + 1) * R_s := OrderedField.mul_pos (sq_pos_of_ne_zero hk1_ne) hRs
  refine ⟨⟨heta_eq, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [heta_eq]; exact hbnds.1.1
  · rw [heta_eq]; exact hbnds.1.2
  · intro eps heps hk_eps; rw [heta_eq]; exact hbnds.2 eps heps hk_eps
  · intro c hc h_c_sq h_dom R_u hRu
    have h_ub := (invented_m92_square_root_free_universal_uncompensated_power_upper_bound
      (V_oc := V_oc) hRs hc).1 h_c_sq R_u hRu
    have h2sum_c_pos : (0 : F) < 2 * (R_s + c) := OrderedField.mul_pos two_pos (add_pos hRs hc)
    have h_cap_lt_comp :
        sq V_oc / (2 * (R_s + c)) < m92_reactive_load_power V_oc R_s X_s (k * R_s) (-X_s) := by
      rw [hPcomp_eq]; apply (m92_div_lt_div_iff h2sum_c_pos hsqk1_Rs_pos).mpr
      have hm := mul_lt_mul_of_pos_left h_dom hVoc_sq_pos
      have hr : sq V_oc * ((2 * k) * (R_s + c)) = (k * sq V_oc) * (2 * (R_s + c)) := by
        rw [mul_comm (2 * k) (R_s + c), ← mul_assoc (R_s + c) 2 k, mul_comm (R_s + c) 2,
            mul_comm (2 * (R_s + c)) k, ← mul_assoc (sq V_oc) k (2 * (R_s + c)), mul_comm (sq V_oc) k]
      rw [hr] at hm; exact hm
    cases (le_iff_lt_or_eq _ _).mp h_ub with
    | inl hlt => exact OrderedField.lt_trans hlt h_cap_lt_comp
    | inr heq => rw [heq]; exact h_cap_lt_comp
  · intro h_q_cond R_u hRu
    cases m92_abs_sq_witness_of_ne_zero hXs with
    | intro c hc_pair =>
      have hc_pos : (0 : F) < c := hc_pair.1
      have hc_sq : sq c = sq X_s := hc_pair.2
      have hc_sq_lt : sq c < sq R_s + sq X_s := by
        rw [hc_sq, add_comm (sq R_s) (sq X_s)]
        have h0 := OrderedField.add_lt_add_left (sq_pos_of_ne_zero hRs_ne) (sq X_s)
        rw [add_zero] at h0; exact h0
      have h_strict_ub := (invented_m92_square_root_free_universal_uncompensated_power_upper_bound
        (V_oc := V_oc) hRs hc_pos).2 hVoc hc_sq_lt R_u hRu
      have h2kc_pos : (0 : F) < (2 * k) * c := OrderedField.mul_pos (OrderedField.mul_pos two_pos hk_pos) hc_pos
      have hA_nn : (0 : F) ≤ (sq k + 1) * R_s :=
        le_of_lt (OrderedField.mul_pos (add_pos (sq_pos_of_ne_zero (ne_of_gt hk_pos)) h01) hRs)
      have hsq_2kc : sq ((2 * k) * c) = (4 * sq k) * sq X_s := by
        rw [← hc_sq]; unfold sq
        rw [mul_mul_mul_comm (2 * k) c (2 * k) c, mul_mul_mul_comm 2 k 2 k, (m92_four_eq_two_mul_two (1 : F)).1]
      have h_lin_le : (sq k + 1) * R_s ≤ (2 * k) * c := by
        apply (m92_order_of_sq_order hA_nn h2kc_pos).2; rw [hsq_2kc]; exact h_q_cond
      have h_k1_le : sq (k + 1) * R_s ≤ (2 * k) * (R_s + c) := by
        have hk1_expand : sq (k + 1) * R_s = (sq k + 1) * R_s + (2 * k) * R_s := by
          rw [(m92_binomial_sq_identities k 1).1, mul_one k]
          unfold sq; rw [mul_one (1 : F), add_assoc (k * k) (2 * k) 1, add_comm (2 * k) 1, ← add_assoc (k * k) 1 (2 * k), add_mul]
        rw [hk1_expand, mul_add (2 * k) R_s c, add_comm ((2 * k) * R_s) ((2 * k) * c)]
        exact hyst_add_le_add h_lin_le (le_refl ((2 * k) * R_s))
      have h2sum_c_pos : (0 : F) < 2 * (R_s + c) := OrderedField.mul_pos two_pos (add_pos hRs hc_pos)
      have h_cap_le_comp :
          sq V_oc / (2 * (R_s + c)) ≤ m92_reactive_load_power V_oc R_s X_s (k * R_s) (-X_s) := by
        rw [hPcomp_eq]; apply (m92_div_le_div_iff h2sum_c_pos hsqk1_Rs_pos).mpr
        have hr : sq V_oc * ((2 * k) * (R_s + c)) = (k * sq V_oc) * (2 * (R_s + c)) := by
          rw [mul_comm (2 * k) (R_s + c), ← mul_assoc (R_s + c) 2 k, mul_comm (R_s + c) 2,
              mul_comm (2 * (R_s + c)) k, ← mul_assoc (sq V_oc) k (2 * (R_s + c)), mul_comm (sq V_oc) k]
        rw [← hr]
        cases (le_iff_lt_or_eq _ _).mp h_k1_le with
        | inl hlt => exact le_of_lt (mul_lt_mul_of_pos_left hlt hVoc_sq_pos)
        | inr heq => rw [heq]; exact le_refl _
      cases (le_iff_lt_or_eq _ _).mp h_cap_le_comp with
      | inl hlt => exact OrderedField.lt_trans h_strict_ub hlt
      | inr heq => rw [← heq]; exact h_strict_ub

/-- **Theorem 92.5 (`invented_m92_lossless_buck_boost_virtual_impedance_decoupling_any_efficiency`)**:
    **Lossless Switched-Mode `DC-DC` Virtual Impedance Decoupling Into Mismatched Fixed Loads.**
    Interposing an ideal converter (`V_in = m * V_load, I_load = m * I_in`) with `sq m = (k * R_s) / R_fixed`
    (`k > 1`) synthesizes virtual input port resistance `k * R_s`, achieves arbitrary efficiency
    `η = k / (k + 1) → 1`, and for under-matched fixed loads `R_fixed < R_s / k` beats direct connection
    in **BOTH efficiency AND absolute delivered wattage simultaneously**! -/
theorem invented_m92_lossless_buck_boost_virtual_impedance_decoupling_any_efficiency
    {V_oc R_s R_fixed m k : F}
    (hVoc : V_oc ≠ 0) (hRs : (0 : F) < R_s) (hRf : (0 : F) < R_fixed)
    (hk : (1 : F) < k) (hm_sq : sq m = (k * R_s) / R_fixed) :
    (m92_dcdc_virtual_impedance m R_fixed = k * R_s) ∧
    (∀ V_in V_load I_in I_load : F, V_in = m * V_load → I_load = m * I_in → V_load = R_fixed * I_load → V_oc = R_s * I_in + V_in →
      V_load * I_load = m92_resistive_load_power V_oc R_s (k * R_s) ∧ (V_load * I_load) / (V_oc * I_in) = k / (k + 1)) ∧
    ((1 : F) / 2 < k / (k + 1) ∧ k / (k + 1) < 1 ∧ (∀ eps : F, (0 : F) < eps → (1 - eps) / eps < k → 1 - eps < k / (k + 1))) ∧
    (R_fixed < R_s / k → m92_resistive_efficiency R_s R_fixed < (1 : F) / 2 ∧ m92_resistive_load_power V_oc R_s R_fixed <
        m92_resistive_load_power V_oc R_s (k * R_s)) := by
  have hk_pos : (0 : F) < k := OrderedField.lt_trans OrderedField.zero_lt_one hk
  have hk1_ne : k + 1 ≠ 0 := ne_of_gt (add_pos hk_pos OrderedField.zero_lt_one)
  have hRf_ne : R_fixed ≠ 0 := ne_of_gt hRf
  have h_virt : m92_dcdc_virtual_impedance m R_fixed = k * R_s := by
    unfold m92_dcdc_virtual_impedance; rw [hm_sq, div_mul_cancel _ hRf_ne]
  have hsum_k_pos : (0 : F) < R_s + k * R_s := add_pos hRs (OrderedField.mul_pos hk_pos hRs)
  have hsum_k_ne : R_s + k * R_s ≠ 0 := ne_of_gt hsum_k_pos
  have hbnds := m92_overmatched_efficiency_bounds hk
  refine ⟨h_virt, ?_, ⟨hbnds.1.1, hbnds.1.2, hbnds.2⟩, ?_⟩
  · intro V_in V_load I_in I_load hV hI hOhm hKVL
    have hport := m92_dcdc_lossless_power_invariance R_fixed hV hI
    have hVin_eq : V_in = (k * R_s) * I_in := by rw [hport.2 hOhm, h_virt]
    have hKVL2 : V_oc = (R_s + k * R_s) * I_in := by rw [hKVL, hVin_eq, ← add_mul]
    have hIin_eq : I_in = V_oc / (R_s + k * R_s) := by
      apply eq_of_mul_right_cancel hsum_k_ne; rw [div_mul_cancel _ hsum_k_ne, mul_comm I_in (R_s + k * R_s)]; exact hKVL2.symm
    have hPload : V_load * I_load = m92_resistive_load_power V_oc R_s (k * R_s) := by
      rw [← hport.1, hVin_eq, hIin_eq]; unfold m92_resistive_load_power sq; rw [mul_assoc (k * R_s) _ _]
    refine ⟨hPload, ?_⟩
    have hIin_ne : I_in ≠ 0 := by
      rw [hIin_eq]
      intro hz
      have hm := congrArg (fun x => x * (R_s + k * R_s)) hz
      dsimp only at hm; rw [div_mul_cancel _ hsum_k_ne, zero_mul] at hm; exact hVoc hm
    have hPsrc_ne : V_oc * I_in ≠ 0 := mul_ne_zero hVoc hIin_ne
    rw [← hport.1, hVin_eq]; apply (m92_div_eq_div_iff hPsrc_ne hk1_ne).mpr
    have hsum_f : R_s + k * R_s = (k + 1) * R_s := by rw [add_mul, one_mul, add_comm]
    rw [hKVL2, hsum_f, mul_comm (((k * R_s) * I_in) * I_in) (k + 1),
        ← mul_assoc (k + 1) ((k * R_s) * I_in) I_in, ← mul_assoc (k + 1) (k * R_s) I_in,
        ← mul_assoc (k + 1) k R_s, mul_comm (k + 1) k, mul_assoc k (k + 1) R_s, mul_assoc k ((k + 1) * R_s) I_in,
        mul_assoc k (((k + 1) * R_s) * I_in) I_in]
  · intro hRf_small
    have hRf_lt_Rs : R_fixed < R_s := by
      have hm := mul_lt_mul_of_pos_left hk hRs
      rw [mul_one] at hm
      have hm2 := mul_lt_mul_of_pos_right hm (inv_pos hk_pos)
      rw [mul_assoc, mul_inv_cancel (ne_of_gt hk_pos), mul_one, ← div_eq_mul_inv] at hm2
      exact OrderedField.lt_trans hRf_small hm2
    have hRs_lt_kRs : R_s < k * R_s := by
      have hm := mul_lt_mul_of_pos_right hk hRs
      rw [one_mul] at hm; exact hm
    have hsum_f_pos : (0 : F) < R_s + R_fixed := add_pos hRs hRf
    have heta_lt_half : m92_resistive_efficiency R_s R_fixed < (1 : F) / 2 := by
      unfold m92_resistive_efficiency; apply (m92_div_lt_div_iff hsum_f_pos two_pos).mpr
      rw [one_mul, (m92_two_mul R_fixed).2, add_comm R_s R_fixed]; exact OrderedField.add_lt_add_left hRf_lt_Rs R_fixed
    refine ⟨heta_lt_half, ?_⟩
    rw [m92_resistive_load_power_alt (ne_of_gt hsum_f_pos), m92_resistive_load_power_alt hsum_k_ne]; apply (m92_div_lt_div_iff
      (sq_pos_of_ne_zero (ne_of_gt hsum_f_pos))
      (sq_pos_of_ne_zero hsum_k_ne)).mpr
    have hprod_lt : (k * R_s) * R_fixed < sq R_s := by
      have hm := mul_lt_mul_of_pos_left hRf_small (OrderedField.mul_pos hk_pos hRs)
      have hr : (k * R_s) * (R_s / k) = sq R_s := by
        unfold sq; rw [mul_comm k R_s, mul_assoc R_s k (R_s / k), mul_div_cancel_left _ (ne_of_gt hk_pos)]
      rw [hr] at hm; exact hm
    have hdiff_voc :
        ((k * R_s) * sq V_oc) * sq (R_s + R_fixed) - (R_fixed * sq V_oc) * sq (R_s + k * R_s) =
          sq V_oc * ((k * R_s) * sq (R_s + R_fixed) - R_fixed * sq (R_s + k * R_s)) := by
      rw [mul_sub, mul_comm (k * R_s) (sq V_oc), mul_assoc (sq V_oc) (k * R_s) _,
          mul_comm R_fixed (sq V_oc), mul_assoc (sq V_oc) R_fixed _]
    apply lt_of_sub_pos; rw [hdiff_voc, m92_load_power_cross_diff_factorization R_s (k * R_s) R_fixed]
    exact OrderedField.mul_pos (sq_pos_of_ne_zero hVoc)
      (OrderedField.mul_pos (sub_pos_of_lt (OrderedField.lt_trans hRf_lt_Rs hRs_lt_kRs))
        (sub_pos_of_lt hprod_lt))

/-- **Theorem 92.6 (`invented_m92_constant_flux_prime_mover_speed_torque_boost_breaks_fixed_voc_ceiling`)**:
    **Refutation of the `50%` Power-Plant Fallacy for Prime-Mover-Driven Constant-Flux Alternators.**
    Under constant mechanical shaft power `P_prime > 0` (`V_oc(w) = K_e * w`, `P_prime = (K_e * w) * I`):
    increasing `R_L` (`0 < R_L1 < R_L2`, even past `R_s`!) spins rotor speed `w` up (`sq w1 < sq w2`),
    cuts armature current (`sq I2 < sq I1`), and strictly INCREASES `P_elec = P_prime - R_s * sq I`
    monotonically toward `100%` of `P_prime` (`1 - eps < η < 1` AND `(1 - eps) * P_prime < P_elec < P_prime`)! -/
theorem invented_m92_constant_flux_prime_mover_speed_torque_boost_breaks_fixed_voc_ceiling
    {P_prime K_e R_s : F} (hP : (0 : F) < P_prime) (hKe : (0 : F) < K_e) (hRs : (0 : F) < R_s) :
    (∀ R_L w I : F, (0 : F) < R_L → K_e * w = (R_s + R_L) * I → P_prime = (K_e * w) * I →
      R_L * sq I = m92_prime_mover_elec_power P_prime R_s I ∧
      m92_prime_mover_elec_power P_prime R_s I = (R_L / (R_s + R_L)) * P_prime ∧
      m92_prime_mover_efficiency P_prime R_s I = R_L / (R_s + R_L)) ∧
    (∀ R_L1 R_L2 w1 w2 I1 I2 : F, (0 : F) < R_L1 → R_L1 < R_L2 → K_e * w1 = (R_s + R_L1) * I1 → P_prime = (K_e * w1) * I1 →
      K_e * w2 = (R_s + R_L2) * I2 → P_prime = (K_e * w2) * I2 → sq I2 < sq I1 ∧ sq w1 < sq w2 ∧
      m92_prime_mover_elec_power P_prime R_s I1 <
        m92_prime_mover_elec_power P_prime R_s I2) ∧
    (∀ I eps : F, I ≠ 0 → (0 : F) < eps → R_s * sq I < eps * P_prime → 1 - eps < m92_prime_mover_efficiency P_prime R_s I ∧
      m92_prime_mover_efficiency P_prime R_s I < 1 ∧ (1 - eps) * P_prime < m92_prime_mover_elec_power P_prime R_s I ∧
      m92_prime_mover_elec_power P_prime R_s I < P_prime) := by
  have hP_ne : P_prime ≠ 0 := ne_of_gt hP
  have hKe_sq_pos : (0 : F) < sq K_e := sq_pos_of_ne_zero (ne_of_gt hKe)
  refine ⟨?_, ?_, ?_⟩
  · intro R_L w I hRL hKVL hShaft
    have hP_I : P_prime = (R_s + R_L) * sq I := by rw [hShaft, hKVL]; unfold sq; exact mul_assoc (R_s + R_L) I I
    have hsum_ne : R_s + R_L ≠ 0 := ne_of_gt (add_pos hRs hRL)
    have h_elec1 : R_L * sq I = m92_prime_mover_elec_power P_prime R_s I := by
      unfold m92_prime_mover_elec_power; rw [hP_I, add_mul R_s R_L (sq I), add_comm (R_s * sq I) (R_L * sq I), add_sub_cancel]
    have hsqI_eq : sq I = P_prime / (R_s + R_L) := by
      apply eq_of_mul_right_cancel hsum_ne; rw [div_mul_cancel _ hsum_ne, mul_comm (sq I) (R_s + R_L)]; exact hP_I.symm
    have h_elec2 : m92_prime_mover_elec_power P_prime R_s I = (R_L / (R_s + R_L)) * P_prime := by
      rw [← h_elec1, hsqI_eq, div_eq_mul_inv P_prime _, div_eq_mul_inv R_L _, ← mul_assoc R_L P_prime _, mul_comm R_L P_prime,
          mul_assoc P_prime R_L _, mul_comm P_prime _]
    have h_eff : m92_prime_mover_efficiency P_prime R_s I = R_L / (R_s + R_L) := by
      unfold m92_prime_mover_efficiency; change m92_prime_mover_elec_power P_prime R_s I / P_prime = R_L / (R_s + R_L)
      rw [h_elec2, mul_div_cancel_right _ hP_ne]
    exact ⟨h_elec1, h_elec2, h_eff⟩
  · intro R_L1 R_L2 w1 w2 I1 I2 hRL1 h12 hKVL1 hS1 hKVL2 hS2
    have hsum1_pos : (0 : F) < R_s + R_L1 := add_pos hRs hRL1
    have hsum2_pos : (0 : F) < R_s + R_L2 := add_pos hRs (OrderedField.lt_trans hRL1 h12)
    have hsum_lt : R_s + R_L1 < R_s + R_L2 := OrderedField.add_lt_add_left h12 R_s
    have hP1 : P_prime = (R_s + R_L1) * sq I1 := by rw [hS1, hKVL1]; unfold sq; exact mul_assoc _ _ _
    have hP2 : P_prime = (R_s + R_L2) * sq I2 := by rw [hS2, hKVL2]; unfold sq; exact mul_assoc _ _ _
    have hsqI1 : sq I1 = P_prime / (R_s + R_L1) := by
      apply eq_of_mul_right_cancel (ne_of_gt hsum1_pos); rw [div_mul_cancel _ (ne_of_gt hsum1_pos), mul_comm]; exact hP1.symm
    have hsqI2 : sq I2 = P_prime / (R_s + R_L2) := by
      apply eq_of_mul_right_cancel (ne_of_gt hsum2_pos); rw [div_mul_cancel _ (ne_of_gt hsum2_pos), mul_comm]; exact hP2.symm
    have hI_drop : sq I2 < sq I1 := by
      rw [hsqI2, hsqI1]; exact (m92_div_lt_div_iff hsum2_pos hsum1_pos).mpr (mul_lt_mul_of_pos_left hsum_lt hP)
    have h_kw_id : ∀ R_L w I : F, K_e * w = (R_s + R_L) * I → P_prime = (R_s + R_L) * sq I →
        sq K_e * sq w = (R_s + R_L) * P_prime := by
      intro R_L w I hK hPI
      have h1 : sq (K_e * w) = sq K_e * sq w := mul_mul_mul_comm K_e w K_e w
      rw [← h1, hK, hPI]; unfold sq
      rw [mul_mul_mul_comm (R_s + R_L) I (R_s + R_L) I, mul_assoc (R_s + R_L) (R_s + R_L) (I * I)]
    have hw_up : sq w1 < sq w2 := by
      have hkew_lt : sq K_e * sq w1 < sq K_e * sq w2 := by
        rw [h_kw_id R_L1 w1 I1 hKVL1 hP1, h_kw_id R_L2 w2 I2 hKVL2 hP2]; exact mul_lt_mul_of_pos_right hsum_lt hP
      have hm := mul_lt_mul_of_pos_left hkew_lt (inv_pos hKe_sq_pos)
      rw [← mul_assoc (inv (sq K_e)) (sq K_e) (sq w1), ← mul_assoc (inv (sq K_e)) (sq K_e) (sq w2),
          inv_mul_cancel (ne_of_gt hKe_sq_pos), one_mul, one_mul] at hm
      exact hm
    have hP_up : m92_prime_mover_elec_power P_prime R_s I1 < m92_prime_mover_elec_power P_prime R_s I2 := by
      unfold m92_prime_mover_elec_power; apply lt_of_sub_pos
      rw [sub_eq_add_neg (P_prime - R_s * sq I2) _, neg_sub, add_comm (P_prime - R_s * sq I2) (R_s * sq I1 - P_prime),
          sub_add_sub_cancel (R_s * sq I1) P_prime (R_s * sq I2), ← mul_sub]
      exact OrderedField.mul_pos hRs (sub_pos_of_lt hI_drop)
    exact ⟨hI_drop, hw_up, hP_up⟩
  · intro I eps hI_ne _ hloss_small
    have hPelec_lt : m92_prime_mover_elec_power P_prime R_s I < P_prime := by
      unfold m92_prime_mover_elec_power; apply lt_of_sub_pos
      rw [sub_eq_add_neg P_prime (P_prime - R_s * sq I), neg_sub, add_comm P_prime (R_s * sq I - P_prime), sub_add_cancel]
      exact OrderedField.mul_pos hRs (sq_pos_of_ne_zero hI_ne)
    have hPelec_gt : (1 - eps) * P_prime < m92_prime_mover_elec_power P_prime R_s I := by
      unfold m92_prime_mover_elec_power; rw [sub_mul 1 eps P_prime, one_mul]; apply lt_of_sub_pos
      rw [sub_eq_add_neg (P_prime - R_s * sq I) _, neg_sub,
          add_comm (P_prime - R_s * sq I) (eps * P_prime - P_prime), sub_add_sub_cancel]
      exact sub_pos_of_lt hloss_small
    have heff_gt : 1 - eps < m92_prime_mover_efficiency P_prime R_s I := by
      unfold m92_prime_mover_efficiency
      have hm := mul_lt_mul_of_pos_right hPelec_gt (inv_pos hP)
      rw [mul_assoc, mul_inv_cancel hP_ne, mul_one, ← div_eq_mul_inv] at hm; exact hm
    have heff_lt : m92_prime_mover_efficiency P_prime R_s I < 1 := by
      unfold m92_prime_mover_efficiency
      have hm := mul_lt_mul_of_pos_right hPelec_lt (inv_pos hP)
      rw [mul_inv_cancel hP_ne, ← div_eq_mul_inv] at hm; exact hm
    exact ⟨heff_gt, heff_lt, hPelec_gt, hPelec_lt⟩

/-- **Theorem 92.7 (`invented_m92_pulsed_duty_cycled_supercapacitor_source_high_efficiency_peak_burst`)**:
    **`95%`-Efficient Continuous Supercapacitor Buffer Harvesting + High-Peak Duty-Cycled Burst Extraction.**
    Harvesting continuously from `(V_oc ≠ 0, R_s > 0)` at `R_in = 19 * R_s` achieves `19 / 20` (`95%`)
    harvesting AND end-to-end cycle efficiency across any duty cycle `0 < D < 1`, while delivering
    instantaneous burst power `P_burst = P_harv / D > M_mult * P_max` whenever `D * M_mult < 19 / 100`! -/
theorem invented_m92_pulsed_duty_cycled_supercapacitor_source_high_efficiency_peak_burst
    {V_oc R_s T_cycle D M_mult : F}
    (hVoc : V_oc ≠ 0) (hRs : (0 : F) < R_s) (hT : (0 : F) < T_cycle) (hD_pos : (0 : F) < D) (hM_pos : (0 : F) < M_mult) :
    let R_in := m92_nineteen * R_s
    let P_harv := m92_resistive_load_power V_oc R_s R_in
    let P_src := m92_resistive_source_power V_oc R_s R_in
    let P_burst := m92_pulsed_burst_power P_harv D
    (m92_resistive_efficiency R_s R_in = m92_nineteen / m92_twenty) ∧
    (P_harv = (m92_nineteen / m92_hundred) * m92_jacobi_pmax V_oc R_s) ∧
    ((P_burst * (D * T_cycle)) / (P_src * T_cycle) = m92_nineteen / m92_twenty) ∧
    (D * M_mult < m92_nineteen / m92_hundred → M_mult * m92_jacobi_pmax V_oc R_s < P_burst) := by
  dsimp only
  have hw := m92_witness_arithmetic_identities F
  have h19_pos : (0 : F) < m92_nineteen := hw.2.2.2.1
  have h20_pos : (0 : F) < m92_twenty := hw.2.2.2.2.1
  have h100_pos : (0 : F) < m92_hundred := hw.2.2.2.2.2.2.1
  have h19_1_20 : (m92_nineteen : F) + 1 = m92_twenty := hw.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsq20 : sq (m92_twenty : F) = (4 : F) * m92_hundred := hw.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hRs_ne : R_s ≠ 0 := ne_of_gt hRs
  have h20_ne : (m92_twenty : F) ≠ 0 := ne_of_gt h20_pos
  have h100_ne : (m92_hundred : F) ≠ 0 := ne_of_gt h100_pos
  have h19_1_ne : (m92_nineteen : F) + 1 ≠ 0 := by rw [h19_1_20]; exact h20_ne
  have _ := hM_pos
  have h_eff : m92_resistive_efficiency R_s (m92_nineteen * R_s) = m92_nineteen / m92_twenty := by
    rw [m92_efficiency_overmatched_formula hRs_ne h19_1_ne, h19_1_20]
  have h_pharv :
      m92_resistive_load_power V_oc R_s (m92_nineteen * R_s) = (m92_nineteen / m92_hundred) * m92_jacobi_pmax V_oc R_s := by
    rw [m92_comp_power_overmatched_formula hRs_ne h19_1_ne, h19_1_20, hsq20]; unfold m92_jacobi_pmax
    apply eq_of_mul_right_cancel (mul_ne_zero (mul_ne_zero four_ne_zero h100_ne) hRs_ne)
    rw [mul_mul_mul_comm (m92_nineteen / ((4 : F) * m92_hundred)) (sq V_oc / R_s)
          ((4 : F) * m92_hundred) R_s,
        div_mul_cancel _ (mul_ne_zero four_ne_zero h100_ne), div_mul_cancel _ hRs_ne,
        mul_comm (4 : F) m92_hundred, mul_assoc (m92_hundred : F) 4 R_s,
        mul_mul_mul_comm (m92_nineteen / m92_hundred) (sq V_oc / (4 * R_s)) m92_hundred (4 * R_s),
        div_mul_cancel _ h100_ne, div_mul_cancel _ (mul_ne_zero four_ne_zero hRs_ne)]
  have h_cycle_eff :
      (m92_pulsed_burst_power (m92_resistive_load_power V_oc R_s (m92_nineteen * R_s)) D * (D * T_cycle)) /
        (m92_resistive_source_power V_oc R_s (m92_nineteen * R_s) * T_cycle) = m92_nineteen / m92_twenty := by
    unfold m92_pulsed_burst_power; rw [← mul_assoc _ D T_cycle, div_mul_cancel _ (ne_of_gt hD_pos)]
    have hsum_pos : (0 : F) < R_s + m92_nineteen * R_s := add_pos hRs (OrderedField.mul_pos h19_pos hRs)
    have hsum_ne : R_s + m92_nineteen * R_s ≠ 0 := ne_of_gt hsum_pos
    have hPsrc_eq : m92_resistive_source_power V_oc R_s (m92_nineteen * R_s) = sq V_oc / (R_s + m92_nineteen * R_s) := by
      unfold m92_resistive_source_power sq; rw [div_eq_mul_inv V_oc _, ← mul_assoc V_oc V_oc _, ← div_eq_mul_inv]
    have hPsrc_ne : m92_resistive_source_power V_oc R_s (m92_nineteen * R_s) ≠ 0 := by
      rw [hPsrc_eq]; exact ne_of_gt (div_pos (sq_pos_of_ne_zero hVoc) hsum_pos)
    rw [← h_eff]; unfold m92_resistive_efficiency; apply (m92_div_eq_div_iff (mul_ne_zero hPsrc_ne (ne_of_gt hT)) hsum_ne).mpr
    rw [m92_resistive_load_power_alt hsum_ne, hPsrc_eq]
    have hc :
        (((m92_nineteen * R_s) * sq V_oc) / sq (R_s + m92_nineteen * R_s)) * (R_s + m92_nineteen * R_s) =
        (m92_nineteen * R_s) * (sq V_oc / (R_s + m92_nineteen * R_s)) := by
      apply eq_of_mul_right_cancel hsum_ne
      unfold sq; rw [mul_assoc _ (R_s + m92_nineteen * R_s) (R_s + m92_nineteen * R_s),
          div_mul_cancel _ (mul_ne_zero hsum_ne hsum_ne), mul_assoc (m92_nineteen * R_s) _ _, div_mul_cancel _ hsum_ne]
    rw [mul_assoc _ T_cycle (R_s + m92_nineteen * R_s), mul_comm T_cycle (R_s + m92_nineteen * R_s), ← mul_assoc, hc, mul_assoc]
  refine ⟨h_eff, h_pharv, h_cycle_eff, ?_⟩
  intro hDM_lt
  unfold m92_pulsed_burst_power; rw [h_pharv]
  have hpmax_pos : (0 : F) < m92_jacobi_pmax V_oc R_s := div_pos (sq_pos_of_ne_zero hVoc) (OrderedField.mul_pos four_pos hRs)
  have hm := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hDM_lt hpmax_pos) (inv_pos hD_pos)
  rw [mul_assoc D M_mult _, mul_comm D (M_mult * m92_jacobi_pmax V_oc R_s), mul_assoc (M_mult * m92_jacobi_pmax V_oc R_s) D (inv D),
      mul_inv_cancel (ne_of_gt hD_pos), mul_one, ← div_eq_mul_inv] at hm
  exact hm

/-- **Theorem 92.8 (`invented_m92_n_source_series_parallel_reconfiguration_invariance_and_matching`)**:
    **`N`-Sub-Generator Series-Parallel Reconfiguration Power Invariance & High-Efficiency Matching.**
    Across ALL rectangular `(n_ser + 1) × (n_par + 1)` series-parallel configurations of `N` identical
    sub-generators `(v_0 ≠ 0, r_0 > 0)`, total Jacobi power `N * sq v_0 / (4 * r_0)` is strictly
    invariant while reconfiguring `R_arr < R_load` lifts efficiency above `50%` (`η > 1 / 2` and `> 1 - eps`)! -/
theorem invented_m92_n_source_series_parallel_reconfiguration_invariance_and_matching
    {v_0 r_0 R_load : F} (n_ser n_par : Nat) (hv0 : v_0 ≠ 0) (hr0 : (0 : F) < r_0) (hRL : (0 : F) < R_load) :
    let N_ser := n_ser + 1
    let N_par := n_par + 1
    let V_arr := finSum N_ser (fun _ => v_0)
    let R_arr := finSum N_ser (fun _ => r_0) / m92_nat N_par
    (m92_jacobi_pmax V_arr R_arr = m92_nat (N_ser * N_par) * m92_jacobi_pmax v_0 r_0) ∧
    (R_load < r_0 → m92_resistive_efficiency r_0 R_load < (1 : F) / 2) ∧
    (R_arr < R_load → (1 : F) / 2 < m92_resistive_efficiency R_arr R_load ∧ m92_resistive_efficiency R_arr R_load < 1) ∧
    (∀ eps : F, (0 : F) < eps → ((1 - eps) / eps) * R_arr < R_load → 1 - eps < m92_resistive_efficiency R_arr R_load) := by
  dsimp only
  have hnat := m92_nat_algebra (F := F)
  have hNs_pos : (0 : F) < m92_nat (n_ser + 1) := (hnat.1 n_ser).2
  have hNp_pos : (0 : F) < m92_nat (n_par + 1) := (hnat.1 n_par).2
  have hNp_ne : (m92_nat (n_par + 1) : F) ≠ 0 := ne_of_gt hNp_pos
  have _ := hv0
  rw [m92_finSum_const (n_ser + 1) v_0, m92_finSum_const (n_ser + 1) r_0]
  have hRarr_pos : (0 : F) < (m92_nat (n_ser + 1) * r_0) / m92_nat (n_par + 1) := div_pos (OrderedField.mul_pos hNs_pos hr0) hNp_pos
  have hRarr_ne : (m92_nat (n_ser + 1) * r_0) / m92_nat (n_par + 1) ≠ 0 := ne_of_gt hRarr_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold m92_jacobi_pmax
    rw [hnat.2.2 (n_ser + 1) (n_par + 1)]
    have h4r0_pos : (0 : F) < 4 * r_0 := OrderedField.mul_pos four_pos hr0
    have h4Rarr_pos : (0 : F) < 4 * ((m92_nat (n_ser + 1) * r_0) / m92_nat (n_par + 1)) := OrderedField.mul_pos four_pos hRarr_pos
    have h_rhs_div :
        ((m92_nat (n_ser + 1) : F) * m92_nat (n_par + 1)) * (sq v_0 / (4 * r_0)) =
          (((m92_nat (n_ser + 1) : F) * m92_nat (n_par + 1)) * sq v_0) / (4 * r_0) := by
      rw [div_eq_mul_inv (sq v_0) _, ← mul_assoc, ← div_eq_mul_inv]
    rw [h_rhs_div]; apply (m92_div_eq_div_iff (ne_of_gt h4Rarr_pos) (ne_of_gt h4r0_pos)).mpr
    apply eq_of_mul_right_cancel hNp_ne
    have hlhs :
        (sq (m92_nat (n_ser + 1) * v_0) * (4 * r_0)) * m92_nat (n_par + 1) =
          (m92_nat (n_ser + 1) * (m92_nat (n_ser + 1) * m92_nat (n_par + 1))) * (sq v_0 * (4 * r_0)) := by
      unfold sq; rw [mul_mul_mul_comm (m92_nat (n_ser + 1)) v_0 (m92_nat (n_ser + 1)) v_0,
          mul_assoc (m92_nat (n_ser + 1) * m92_nat (n_ser + 1)) (v_0 * v_0) (4 * r_0),
          mul_assoc (m92_nat (n_ser + 1) * m92_nat (n_ser + 1)) ((v_0 * v_0) * (4 * r_0)) _,
          mul_comm ((v_0 * v_0) * (4 * r_0)) (m92_nat (n_par + 1)),
          ← mul_assoc (m92_nat (n_ser + 1) * m92_nat (n_ser + 1)) (m92_nat (n_par + 1)) _,
          mul_assoc (m92_nat (n_ser + 1)) (m92_nat (n_ser + 1)) (m92_nat (n_par + 1))]
    have hrhs :
        ((((m92_nat (n_ser + 1) * m92_nat (n_par + 1)) * sq v_0) *
            (4 * ((m92_nat (n_ser + 1) * r_0) / m92_nat (n_par + 1)))) * m92_nat (n_par + 1)) =
          (m92_nat (n_ser + 1) * (m92_nat (n_ser + 1) * m92_nat (n_par + 1))) * (sq v_0 * (4 * r_0)) := by
      rw [mul_assoc ((m92_nat (n_ser + 1) * m92_nat (n_par + 1)) * sq v_0) _ _,
          mul_assoc (4 : F) _ (m92_nat (n_par + 1)), div_mul_cancel _ hNp_ne, mul_comm (4 : F) (m92_nat (n_ser + 1) * r_0),
          mul_assoc (m92_nat (n_ser + 1)) r_0 4, mul_comm r_0 4,
          ← mul_assoc ((m92_nat (n_ser + 1) * m92_nat (n_par + 1)) * sq v_0)
            (m92_nat (n_ser + 1)) (4 * r_0),
          mul_comm ((m92_nat (n_ser + 1) * m92_nat (n_par + 1)) * sq v_0) (m92_nat (n_ser + 1)),
          ← mul_assoc (m92_nat (n_ser + 1)) (m92_nat (n_ser + 1) * m92_nat (n_par + 1)) (sq v_0),
          mul_assoc (m92_nat (n_ser + 1) * (m92_nat (n_ser + 1) * m92_nat (n_par + 1))) (sq v_0) (4 * r_0)]
    exact hlhs.trans hrhs.symm
  · intro hRL_lt_r0
    unfold m92_resistive_efficiency; apply (m92_div_lt_div_iff (add_pos hr0 hRL) two_pos).mpr
    rw [one_mul, (m92_two_mul R_load).2, add_comm r_0 R_load]; exact OrderedField.add_lt_add_left hRL_lt_r0 R_load
  · intro hRarr_lt
    let k_eff := R_load / ((m92_nat (n_ser + 1) * r_0) / m92_nat (n_par + 1))
    have hk_gt1 : (1 : F) < k_eff := by
      have hm := mul_lt_mul_of_pos_right hRarr_lt (inv_pos hRarr_pos)
      rw [mul_inv_cancel hRarr_ne, ← div_eq_mul_inv] at hm; exact hm
    have hRL_eq : R_load = k_eff * ((m92_nat (n_ser + 1) * r_0) / m92_nat (n_par + 1)) := (div_mul_cancel R_load hRarr_ne).symm
    have hk1_ne : k_eff + 1 ≠ 0 :=
      ne_of_gt (add_pos (OrderedField.lt_trans OrderedField.zero_lt_one hk_gt1) OrderedField.zero_lt_one)
    have heff_eq :
        m92_resistive_efficiency ((m92_nat (n_ser + 1) * r_0) / m92_nat (n_par + 1)) R_load = k_eff / (k_eff + 1) := by
      conv => lhs; rw [hRL_eq]
      exact m92_efficiency_overmatched_formula hRarr_ne hk1_ne
    rw [heff_eq]; exact (m92_overmatched_efficiency_bounds hk_gt1).1
  · intro eps heps hRL_eps
    have hsum_arr_pos : (0 : F) < ((m92_nat (n_ser + 1) * r_0) / m92_nat (n_par + 1)) + R_load := add_pos hRarr_pos hRL
    unfold m92_resistive_efficiency
    have h1 : (1 - eps) * ((m92_nat (n_ser + 1) * r_0) / m92_nat (n_par + 1)) < eps * R_load := by
      have hm := mul_lt_mul_of_pos_left hRL_eps heps
      rw [← mul_assoc eps ((1 - eps) / eps) _, mul_div_cancel_left _ (ne_of_gt heps)] at hm; exact hm
    have h2 : (1 - eps) * (((m92_nat (n_ser + 1) * r_0) / m92_nat (n_par + 1)) + R_load) < R_load := by
      rw [mul_add (1 - eps) _ R_load]
      have ha := OrderedField.add_lt_add_left h1 ((1 - eps) * R_load)
      have hr : (1 - eps) * R_load + eps * R_load = R_load := by rw [← add_mul, sub_add_cancel, one_mul]
      rw [add_comm ((1 - eps) * R_load) _, hr] at ha; exact ha
    have hm := mul_lt_mul_of_pos_right h2 (inv_pos hsum_arr_pos)
    rw [mul_assoc, mul_inv_cancel (ne_of_gt hsum_arr_pos), mul_one, ← div_eq_mul_inv] at hm; exact hm

/-- **Theorem 92.9 (`invented_m92_active_regenerative_synchronous_rectifier_vs_diode_drop_efficiency`)**:
    **Low-Voltage Micro-Generator Efficiency Rescue via Active Synchronous MOSFET Rectification.**
    Eliminating the `2 * V_d` passive diode-bridge conduction drop rescues low-voltage micro-generators
    from the `V_gen ≤ 2 * V_d` dead-zone, recovers exact power `2 * (V_d - R_mos * I) * I > 0`,
    and achieves `η_sync = k / (k + 1) > 1 / 2` even inside `0 < V_gen ≤ 2 * V_d`! -/
theorem invented_m92_active_regenerative_synchronous_rectifier_vs_diode_drop_efficiency
    {V_gen R_s V_d R_mos k : F}
    (hVg : (0 : F) < V_gen) (hRs : (0 : F) < R_s) (hVd : (0 : F) < V_d) (hRmos : (0 : F) ≤ R_mos) (hk : (1 : F) < k) :
    (V_gen ≤ 2 * V_d → ∀ I : F, (0 : F) < I → m92_diode_bridge_load_power V_gen R_s V_d I < 0) ∧
    (∀ I : F, (0 : F) < I → R_mos * I < V_d → m92_sync_bridge_load_power V_gen R_s R_mos I -
        m92_diode_bridge_load_power V_gen R_s V_d I = (2 * (V_d - R_mos * I)) * I ∧
      (0 : F) < m92_sync_bridge_load_power V_gen R_s R_mos I - m92_diode_bridge_load_power V_gen R_s V_d I ∧
      m92_sync_bridge_efficiency V_gen R_s R_mos I - m92_diode_bridge_efficiency V_gen R_s V_d I = (2 * (V_d - R_mos * I)) / V_gen ∧
      (0 : F) < m92_sync_bridge_efficiency V_gen R_s R_mos I - m92_diode_bridge_efficiency V_gen R_s V_d I) ∧
    (let R_tot := R_s + 2 * R_mos
     let R_L := k * R_tot
     let I_opt := V_gen / (R_tot + R_L)
     (0 : F) < m92_sync_bridge_load_power V_gen R_s R_mos I_opt ∧
     m92_sync_bridge_efficiency V_gen R_s R_mos I_opt = k / (k + 1) ∧
     (1 : F) / 2 < m92_sync_bridge_efficiency V_gen R_s R_mos I_opt) := by
  have _ := hVd
  refine ⟨?_, ?_, ?_⟩
  · intro h_dead I hI
    unfold m92_diode_bridge_load_power
    have hRsI_pos : (0 : F) < R_s * I := OrderedField.mul_pos hRs hI
    have h2Vd_sub_nn : (0 : F) ≤ 2 * V_d - V_gen := hyst_sub_nonneg_iff.mpr h_dead
    have hneg_v : (0 : F) < -((V_gen - R_s * I) - 2 * V_d) := by
      have hid : -((V_gen - R_s * I) - 2 * V_d) = (2 * V_d - V_gen) + R_s * I := by
        rw [neg_sub, sub_eq_add_neg (2 * V_d) (V_gen - R_s * I), neg_sub,
            sub_eq_add_neg (R_s * I) V_gen, add_comm (R_s * I) (-V_gen),
            ← add_assoc (2 * V_d) (-V_gen) (R_s * I), ← sub_eq_add_neg]
      rw [hid]; exact add_pos_of_nonneg_of_pos h2Vd_sub_nn hRsI_pos
    have hm : (0 : F) < (-((V_gen - R_s * I) - 2 * V_d)) * I := OrderedField.mul_pos hneg_v hI
    rw [neg_mul] at hm
    have ha := OrderedField.add_lt_add_left hm (((V_gen - R_s * I) - 2 * V_d) * I)
    rw [add_zero, add_neg_cancel] at ha; exact ha
  · intro I hI hmos_lt
    have hv_diff :
        (V_gen - (R_s + 2 * R_mos) * I) - ((V_gen - R_s * I) - 2 * V_d) = 2 * (V_d - R_mos * I) := by
      calc (V_gen - (R_s + 2 * R_mos) * I) - ((V_gen - R_s * I) - 2 * V_d)
        _ = ((V_gen - R_s * I) - 2 * (R_mos * I)) - ((V_gen - R_s * I) - 2 * V_d) := by
            rw [add_mul R_s (2 * R_mos) I, mul_assoc 2 R_mos I, sub_eq_add_neg V_gen (R_s * I + 2 * (R_mos * I)), neg_add,
                ← add_assoc V_gen (-(R_s * I)) _, ← sub_eq_add_neg V_gen (R_s * I), ← sub_eq_add_neg]
        _ = 2 * (V_d - R_mos * I) := by
            rw [sub_eq_add_neg ((V_gen - R_s * I) - 2 * (R_mos * I)) _, neg_sub (V_gen - R_s * I) (2 * V_d),
                add_comm ((V_gen - R_s * I) - 2 * (R_mos * I)) _,
                sub_add_sub_cancel (2 * V_d) (V_gen - R_s * I) (2 * (R_mos * I)), ← mul_sub 2 V_d (R_mos * I)]
    have h2diff_pos : (0 : F) < 2 * (V_d - R_mos * I) := OrderedField.mul_pos two_pos (sub_pos_of_lt hmos_lt)
    have hP_diff :
        m92_sync_bridge_load_power V_gen R_s R_mos I - m92_diode_bridge_load_power V_gen R_s V_d I =
          (2 * (V_d - R_mos * I)) * I := by
      unfold m92_sync_bridge_load_power m92_diode_bridge_load_power; rw [← sub_mul, hv_diff]
    have hVg_ne : V_gen ≠ 0 := ne_of_gt hVg
    have heta_diff :
        m92_sync_bridge_efficiency V_gen R_s R_mos I - m92_diode_bridge_efficiency V_gen R_s V_d I =
          (2 * (V_d - R_mos * I)) / V_gen := by
      unfold m92_sync_bridge_efficiency m92_diode_bridge_efficiency; apply eq_of_mul_right_cancel hVg_ne
      rw [sub_mul, div_mul_cancel _ hVg_ne, div_mul_cancel _ hVg_ne, div_mul_cancel _ hVg_ne, hv_diff]
    refine ⟨hP_diff, ?_, heta_diff, ?_⟩
    · rw [hP_diff]; exact OrderedField.mul_pos h2diff_pos hI
    · rw [heta_diff]; exact div_pos h2diff_pos hVg
  · dsimp only
    have hk_pos : (0 : F) < k := OrderedField.lt_trans OrderedField.zero_lt_one hk
    have hk1_ne : k + 1 ≠ 0 := ne_of_gt (add_pos hk_pos OrderedField.zero_lt_one)
    have hRtot_pos : (0 : F) < R_s + 2 * R_mos := add_pos_of_pos_of_nonneg hRs (mul_nonneg (le_of_lt two_pos) hRmos)
    have hRL_pos : (0 : F) < k * (R_s + 2 * R_mos) := OrderedField.mul_pos hk_pos hRtot_pos
    have hsum_pos : (0 : F) < (R_s + 2 * R_mos) + k * (R_s + 2 * R_mos) := add_pos hRtot_pos hRL_pos
    have hsum_ne : (R_s + 2 * R_mos) + k * (R_s + 2 * R_mos) ≠ 0 := ne_of_gt hsum_pos
    have hI_pos : (0 : F) < V_gen / ((R_s + 2 * R_mos) + k * (R_s + 2 * R_mos)) := div_pos hVg hsum_pos
    have hv_load_eq :
        V_gen - (R_s + 2 * R_mos) * (V_gen / ((R_s + 2 * R_mos) + k * (R_s + 2 * R_mos))) =
          (k * (R_s + 2 * R_mos)) * (V_gen / ((R_s + 2 * R_mos) + k * (R_s + 2 * R_mos))) := by
      apply add_left_cancel
        (a := (R_s + 2 * R_mos) * (V_gen / ((R_s + 2 * R_mos) + k * (R_s + 2 * R_mos))))
      rw [add_comm ((R_s + 2 * R_mos) * _) (V_gen - _), sub_add_cancel,
          ← add_mul (R_s + 2 * R_mos) (k * (R_s + 2 * R_mos)) _, mul_div_cancel_left _ hsum_ne]
    have hP_pos :
        (0 : F) < m92_sync_bridge_load_power V_gen R_s R_mos
          (V_gen / ((R_s + 2 * R_mos) + k * (R_s + 2 * R_mos))) := by
      unfold m92_sync_bridge_load_power; rw [hv_load_eq]
      exact OrderedField.mul_pos (OrderedField.mul_pos hRL_pos hI_pos) hI_pos
    have heff_k :
        m92_sync_bridge_efficiency V_gen R_s R_mos
          (V_gen / ((R_s + 2 * R_mos) + k * (R_s + 2 * R_mos))) = k / (k + 1) := by
      unfold m92_sync_bridge_efficiency; rw [hv_load_eq]
      have h_cancel_vg :
          ((k * (R_s + 2 * R_mos)) * (V_gen / ((R_s + 2 * R_mos) + k * (R_s + 2 * R_mos)))) / V_gen =
            m92_resistive_efficiency (R_s + 2 * R_mos) (k * (R_s + 2 * R_mos)) := by
        unfold m92_resistive_efficiency; apply (m92_div_eq_div_iff (ne_of_gt hVg) hsum_ne).mpr
        rw [mul_assoc (k * (R_s + 2 * R_mos)) _ _, div_mul_cancel _ hsum_ne]
      rw [h_cancel_vg]; exact m92_efficiency_overmatched_formula (ne_of_gt hRtot_pos) hk1_ne
    refine ⟨hP_pos, heff_k, ?_⟩
    rw [heff_k]; exact (m92_overmatched_efficiency_bounds hk).1.1

/-- **Theorem 92.10 (`invented_m92_generator_thermal_runaway_prevention_above_50pct_boundary`)**:
    **Generator Winding Thermal Runaway Prevention Above `50%` (`(1 / sq r_sym) > 1` / `k^2 ×` Heat Gap!).**
    On `R_s < R_L` (`η > 1/2`), `P_heat = ((1 - η) / η) * P_L < P_L` strictly; whereas for any `0 < r_sym < 1`,
    the current-crowded branch `R_low = r_sym * R_s` delivers the **exact same output watts** as
    `R_high = R_s / r_sym` (`η_low + η_high = 1`) while burning **`(1 / sq r_sym) > 1` (`k^2 ×`) MORE
    internal winding heat**, triggering Fourier thermal runaway (`dT_max ≤ P_heat_low / G_th`)! -/
theorem invented_m92_generator_thermal_runaway_prevention_above_50pct_boundary
    {V_oc R_s r_sym G_th dT_max : F}
    (hVoc : V_oc ≠ 0) (hRs : (0 : F) < R_s) (hr_pos : (0 : F) < r_sym) (hr_lt1 : r_sym < 1) (hGth : (0 : F) < G_th) :
    (∀ R_L : F, R_s < R_L → let eta := m92_resistive_efficiency R_s R_L
      m92_resistive_heat_power V_oc R_s R_L = ((1 - eta) / eta) * m92_resistive_load_power V_oc R_s R_L ∧
      m92_resistive_heat_power V_oc R_s R_L < m92_resistive_load_power V_oc R_s R_L) ∧
    (let R_low := r_sym * R_s
     let R_high := R_s / r_sym
     m92_resistive_load_power V_oc R_s R_low = m92_resistive_load_power V_oc R_s R_high ∧
     m92_resistive_efficiency R_s R_low + m92_resistive_efficiency R_s R_high = 1 ∧ (1 : F) < 1 / sq r_sym ∧
     m92_resistive_heat_power V_oc R_s R_low = (1 / sq r_sym) * m92_resistive_heat_power V_oc R_s R_high ∧
     (m92_resistive_heat_power V_oc R_s R_high < G_th * dT_max → G_th * dT_max ≤ m92_resistive_heat_power V_oc R_s R_low →
      m92_resistive_heat_power V_oc R_s R_high / G_th < dT_max ∧
      dT_max ≤ m92_resistive_heat_power V_oc R_s R_low / G_th)) := by
  have hr_ne : r_sym ≠ 0 := ne_of_gt hr_pos
  refine ⟨?_, ?_⟩
  · intro R_L hRs_lt_RL
    dsimp only
    have hRL_pos : (0 : F) < R_L := OrderedField.lt_trans hRs hRs_lt_RL
    have hrat := m92_heat_to_load_ratio_identity (V_oc := V_oc) hRs hRL_pos
    refine ⟨hrat.2, ?_⟩
    have hsum_pos : (0 : F) < R_s + R_L := add_pos hRs hRL_pos
    have hI_ne : V_oc / (R_s + R_L) ≠ 0 := by
      intro hz
      have hm := congrArg (fun x => x * (R_s + R_L)) hz
      dsimp only at hm; rw [div_mul_cancel _ (ne_of_gt hsum_pos), zero_mul] at hm; exact hVoc hm
    unfold m92_resistive_heat_power m92_resistive_load_power; exact mul_lt_mul_of_pos_right hRs_lt_RL (sq_pos_of_ne_zero hI_ne)
  · dsimp only
    have hRlow_pos : (0 : F) < r_sym * R_s := OrderedField.mul_pos hr_pos hRs
    have hRhigh_pos : (0 : F) < R_s / r_sym := div_pos hRs hr_pos
    have hsum_low_ne : R_s + r_sym * R_s ≠ 0 := ne_of_gt (add_pos hRs hRlow_pos)
    have hsum_high_ne : R_s + R_s / r_sym ≠ 0 := ne_of_gt (add_pos hRs hRhigh_pos)
    have h_iso_power :
        m92_resistive_load_power V_oc R_s (r_sym * R_s) = m92_resistive_load_power V_oc R_s (R_s / r_sym) := by
      rw [m92_resistive_load_power_alt hsum_low_ne, m92_resistive_load_power_alt hsum_high_ne]; apply (m92_div_eq_div_iff
        (ne_of_gt (sq_pos_of_ne_zero hsum_low_ne))
        (ne_of_gt (sq_pos_of_ne_zero hsum_high_ne))).mpr
      apply sub_eq_zero_iff.mp
      have hfactor :
          ((r_sym * R_s) * sq V_oc) * sq (R_s + R_s / r_sym) - ((R_s / r_sym) * sq V_oc) * sq (R_s + r_sym * R_s) =
          sq V_oc * ((r_sym * R_s) * sq (R_s + R_s / r_sym) - (R_s / r_sym) * sq (R_s + r_sym * R_s)) := by
        rw [mul_sub, mul_comm (r_sym * R_s) (sq V_oc), mul_assoc (sq V_oc) (r_sym * R_s) _,
            mul_comm (R_s / r_sym) (sq V_oc), mul_assoc (sq V_oc) (R_s / r_sym) _]
      rw [hfactor, m92_load_power_cross_diff_factorization R_s (r_sym * R_s) (R_s / r_sym)]
      have hprod : (r_sym * R_s) * (R_s / r_sym) = sq R_s := by
        unfold sq; rw [mul_comm r_sym R_s, mul_assoc R_s r_sym (R_s / r_sym), mul_div_cancel_left _ hr_ne]
      rw [hprod, sub_self, mul_zero, mul_zero]
    have h_eff_sum :
        m92_resistive_efficiency R_s (r_sym * R_s) + m92_resistive_efficiency R_s (R_s / r_sym) = 1 := by
      have hr1_ne : r_sym + 1 ≠ 0 := ne_of_gt (add_pos hr_pos OrderedField.zero_lt_one)
      have heff_low : m92_resistive_efficiency R_s (r_sym * R_s) = r_sym / (r_sym + 1) :=
        m92_efficiency_overmatched_formula (ne_of_gt hRs) hr1_ne
      have heff_high : m92_resistive_efficiency R_s (R_s / r_sym) = 1 / (r_sym + 1) := by
        unfold m92_resistive_efficiency; apply (m92_div_eq_div_iff hsum_high_ne hr1_ne).mpr
        rw [one_mul, mul_add (R_s / r_sym) r_sym 1, div_mul_cancel _ hr_ne, mul_one]
      rw [heff_low, heff_high]; apply eq_of_mul_right_cancel hr1_ne
      rw [one_mul, add_mul, div_mul_cancel _ hr1_ne, div_mul_cancel _ hr1_ne]
    have hsq_r_pos : (0 : F) < sq r_sym := sq_pos_of_ne_zero hr_ne
    have hsq_r_ne : sq r_sym ≠ 0 := ne_of_gt hsq_r_pos
    have h_inv_sq_gt1 : (1 : F) < 1 / sq r_sym := by
      have hsq_lt1 : sq r_sym < 1 := by
        unfold sq
        have h1 := mul_lt_mul_of_pos_right hr_lt1 hr_pos
        rw [one_mul] at h1; exact OrderedField.lt_trans h1 hr_lt1
      have hm := mul_lt_mul_of_pos_right hsq_lt1 (inv_pos hsq_r_pos)
      rw [mul_inv_cancel hsq_r_ne, ← div_eq_mul_inv] at hm; exact hm
    have h_heat_ratio :
        m92_resistive_heat_power V_oc R_s (r_sym * R_s) = (1 / sq r_sym) * m92_resistive_heat_power V_oc R_s (R_s / r_sym) := by
      have hrat_low := m92_heat_to_load_ratio_identity (V_oc := V_oc) hRs hRlow_pos
      have hrat_high := m92_heat_to_load_ratio_identity (V_oc := V_oc) hRs hRhigh_pos
      rw [hrat_low.2, hrat_low.1, h_iso_power, hrat_high.2, hrat_high.1]
      have h_low_c : R_s / (r_sym * R_s) = 1 / r_sym := by
        apply (m92_div_eq_div_iff (ne_of_gt hRlow_pos) hr_ne).mpr; rw [one_mul, mul_comm R_s r_sym]
      have h_high_c : R_s / (R_s / r_sym) = r_sym := by
        apply eq_of_mul_right_cancel (ne_of_gt hRhigh_pos)
        rw [div_mul_cancel _ (ne_of_gt hRhigh_pos), mul_comm r_sym (R_s / r_sym), div_mul_cancel _ hr_ne]
      have h_sq_c2 : (1 / sq r_sym) * r_sym = 1 / r_sym := by
        apply eq_of_mul_right_cancel hsq_r_ne
        rw [mul_comm (1 / sq r_sym) r_sym, mul_assoc r_sym (1 / sq r_sym) (sq r_sym), div_mul_cancel _ hsq_r_ne, mul_one]
        unfold sq; rw [← mul_assoc (1 / r_sym) r_sym r_sym, div_mul_cancel _ hr_ne, one_mul]
      rw [h_low_c, h_high_c, ← mul_assoc (1 / sq r_sym) r_sym _, h_sq_c2]
    refine ⟨h_iso_power, h_eff_sum, h_inv_sq_gt1, h_heat_ratio, ?_⟩
    intro h_cool h_hot
    have hGth_inv : (0 : F) < inv G_th := inv_pos hGth
    have hGth_ne : G_th ≠ 0 := ne_of_gt hGth
    have h1 := mul_lt_mul_of_pos_right h_cool hGth_inv
    rw [mul_comm G_th dT_max, mul_assoc dT_max G_th (inv G_th), mul_inv_cancel hGth_ne, mul_one, ← div_eq_mul_inv] at h1
    refine ⟨h1, ?_⟩
    cases (le_iff_lt_or_eq _ _).mp h_hot with
    | inl hlt =>
      have h2 := mul_lt_mul_of_pos_right hlt hGth_inv
      rw [mul_comm G_th dT_max, mul_assoc dT_max G_th (inv G_th), mul_inv_cancel hGth_ne, mul_one, ← div_eq_mul_inv] at h2
      exact le_of_lt h2
    | inr heq =>
      rw [← heq, mul_comm G_th dT_max, mul_div_cancel_right _ hGth_ne]; exact le_refl dT_max

/-- **Theorem 92.11 (`invented_m92_generator_first_and_clausius_second_law_compliance`)**:
    **Exact First-Law Energy Conservation & Strict Clausius Second-Law Positivity (`ΔS_univ > 0`).**
    Proves `P_load + P_heat = P_source`, `0 < η < 1`, exact transient electro-reactive-thermal step
    conservation, strict Clausius positivity `P_heat / T_amb > 0`, and `1 / k` reduction in entropy
    generated per watt of delivered output power on the over-matched branch `R_L = k * R_s` (`k > 1`)! -/
theorem invented_m92_generator_first_and_clausius_second_law_compliance
    {V_oc R_s R_L T_amb k : F} (s : m92_ElectroThermalGenStep F)
    (hVoc : V_oc ≠ 0) (hRs : (0 : F) < R_s) (hRL : (0 : F) < R_L)
    (hTamb : (0 : F) < T_amb) (hk : (1 : F) < k)
    (h_emf_step : s.W_emf = ((s.U_react_1 - s.U_react_0) + s.dt * s.P_load) + s.dt * s.P_heat)
    (h_cal_step : s.C_th * (s.T_1 - s.T_0) = s.dt * s.P_heat - qSinkStep s.dt s.G_th s.T_eff s.T_amb) :
    (m92_resistive_load_power V_oc R_s R_L + m92_resistive_heat_power V_oc R_s R_L = m92_resistive_source_power V_oc R_s R_L ∧
      (0 : F) < m92_resistive_efficiency R_s R_L ∧ m92_resistive_efficiency R_s R_L < 1) ∧
    ((((s.U_react_1 - s.U_react_0) + (uThermal s.C_th s.T_1 s.T_amb - uThermal s.C_th s.T_0 s.T_amb)) +
        qSinkStep s.dt s.G_th s.T_eff s.T_amb) + s.dt * s.P_load = s.W_emf) ∧
    ((0 : F) < m92_clausius_entropy_rate (m92_resistive_heat_power V_oc R_s R_L) T_amb ∧
      m92_clausius_entropy_rate (m92_resistive_heat_power V_oc R_s (k * R_s)) T_amb /
        m92_resistive_load_power V_oc R_s (k * R_s) <
      m92_clausius_entropy_rate (m92_resistive_heat_power V_oc R_s R_s) T_amb /
        m92_resistive_load_power V_oc R_s R_s) := by
  have hsum_pos : (0 : F) < R_s + R_L := add_pos hRs hRL
  have hsum_ne : R_s + R_L ≠ 0 := ne_of_gt hsum_pos
  have heta_pos : (0 : F) < m92_resistive_efficiency R_s R_L := div_pos hRL hsum_pos
  have heta_lt1 : m92_resistive_efficiency R_s R_L < 1 := by
    unfold m92_resistive_efficiency
    have h0 := OrderedField.add_lt_add_left hRs R_L
    rw [add_zero, add_comm R_L R_s] at h0
    have hm := mul_lt_mul_of_pos_right h0 (inv_pos hsum_pos)
    rw [mul_inv_cancel hsum_ne, ← div_eq_mul_inv] at hm; exact hm
  have h_step_law :
      (((s.U_react_1 - s.U_react_0) + (uThermal s.C_th s.T_1 s.T_amb - uThermal s.C_th s.T_0 s.T_amb)) +
        qSinkStep s.dt s.G_th s.T_eff s.T_amb) + s.dt * s.P_load = s.W_emf := by
    have hth :
        (uThermal s.C_th s.T_1 s.T_amb - uThermal s.C_th s.T_0 s.T_amb) +
          qSinkStep s.dt s.G_th s.T_eff s.T_amb = s.dt * s.P_heat := by
      rw [uThermal_diff, h_cal_step, sub_add_cancel]
    rw [add_assoc (s.U_react_1 - s.U_react_0) _ _, hth, add_assoc (s.U_react_1 - s.U_react_0) (s.dt * s.P_heat) (s.dt * s.P_load),
        add_comm (s.dt * s.P_heat) (s.dt * s.P_load),
        ← add_assoc (s.U_react_1 - s.U_react_0) (s.dt * s.P_load) (s.dt * s.P_heat), ← h_emf_step]
  have hI_ne : V_oc / (R_s + R_L) ≠ 0 := by
    intro hz
    have hm := congrArg (fun x => x * (R_s + R_L)) hz
    dsimp only at hm; rw [div_mul_cancel _ hsum_ne, zero_mul] at hm; exact hVoc hm
  have hS_pos : (0 : F) < m92_clausius_entropy_rate (m92_resistive_heat_power V_oc R_s R_L) T_amb :=
    div_pos (OrderedField.mul_pos hRs (sq_pos_of_ne_zero hI_ne)) hTamb
  have hk_pos : (0 : F) < k := OrderedField.lt_trans OrderedField.zero_lt_one hk
  have hkRs_pos : (0 : F) < k * R_s := OrderedField.mul_pos hk_pos hRs
  have hTamb_ne : T_amb ≠ 0 := ne_of_gt hTamb
  have h_spec_S_k :
      m92_clausius_entropy_rate (m92_resistive_heat_power V_oc R_s (k * R_s)) T_amb /
        m92_resistive_load_power V_oc R_s (k * R_s) = 1 / (k * T_amb) := by
    have hsum_k_pos : (0 : F) < R_s + k * R_s := add_pos hRs hkRs_pos
    have hIk_ne : V_oc / (R_s + k * R_s) ≠ 0 := by
      intro hz
      have hm := congrArg (fun x => x * (R_s + k * R_s)) hz
      dsimp only at hm; rw [div_mul_cancel _ (ne_of_gt hsum_k_pos), zero_mul] at hm; exact hVoc hm
    have hPL_k_ne : m92_resistive_load_power V_oc R_s (k * R_s) ≠ 0 :=
      ne_of_gt (OrderedField.mul_pos hkRs_pos (sq_pos_of_ne_zero hIk_ne))
    have hrat_k := m92_heat_to_load_ratio_identity (V_oc := V_oc) hRs hkRs_pos
    unfold m92_clausius_entropy_rate; rw [hrat_k.2, hrat_k.1]
    have h_rk : R_s / (k * R_s) = 1 / k := by
      apply (m92_div_eq_div_iff (ne_of_gt hkRs_pos) (ne_of_gt hk_pos)).mpr; rw [one_mul, mul_comm R_s k]
    rw [h_rk]; apply (m92_div_eq_div_iff hPL_k_ne (mul_ne_zero (ne_of_gt hk_pos) hTamb_ne)).mpr
    rw [one_mul, mul_comm k T_amb, ← mul_assoc (((1 / k) * m92_resistive_load_power V_oc R_s (k * R_s)) / T_amb) T_amb k,
        div_mul_cancel _ hTamb_ne, mul_comm (1 / k) _, mul_assoc _ (1 / k) k, div_mul_cancel _ (ne_of_gt hk_pos), mul_one]
  have h_spec_S_1 :
      m92_clausius_entropy_rate (m92_resistive_heat_power V_oc R_s R_s) T_amb /
        m92_resistive_load_power V_oc R_s R_s = 1 / T_amb := by
    have hsum_1_pos : (0 : F) < R_s + R_s := add_pos hRs hRs
    have hI1_ne : V_oc / (R_s + R_s) ≠ 0 := by
      intro hz
      have hm := congrArg (fun x => x * (R_s + R_s)) hz
      dsimp only at hm; rw [div_mul_cancel _ (ne_of_gt hsum_1_pos), zero_mul] at hm; exact hVoc hm
    have hPL_1_ne : m92_resistive_load_power V_oc R_s R_s ≠ 0 := ne_of_gt (OrderedField.mul_pos hRs (sq_pos_of_ne_zero hI1_ne))
    unfold m92_clausius_entropy_rate
    have hsame : m92_resistive_heat_power V_oc R_s R_s = m92_resistive_load_power V_oc R_s R_s := rfl
    rw [hsame]; apply (m92_div_eq_div_iff hPL_1_ne hTamb_ne).mpr; rw [one_mul, div_mul_cancel _ hTamb_ne]
  have h_spec_lt : 1 / (k * T_amb) < 1 / T_amb := by
    apply (m92_div_lt_div_iff (OrderedField.mul_pos hk_pos hTamb) hTamb).mpr; rw [one_mul, one_mul]
    have hm := mul_lt_mul_of_pos_right hk hTamb
    rw [one_mul] at hm; exact hm
  refine ⟨⟨m92_resistive_kvl_power_conservation hsum_ne, heta_pos, heta_lt1⟩, h_step_law, ⟨hS_pos, ?_⟩⟩
  rw [h_spec_S_k, h_spec_S_1]; exact h_spec_lt

/-- **Theorem 92.12 (`invented_m92_concrete_90pct_efficiency_2p34x_power_dominance_rational_witness`)**:
    **Concrete `100%`-Rational Witness (`R_s = 1, X_s = 12, X_L = -12, R_L = 9`):
    Simultaneous `90%` (`9 / 10`) Efficiency AND `> 2.34 ×` (`234 / 100 ×`) Higher Delivered Power
    Than ANY Possible Uncompensated Resistor `R_u > 0` (With Zero Square Roots!).** -/
theorem invented_m92_concrete_90pct_efficiency_2p34x_power_dominance_rational_witness
    {V_oc : F} (hVoc : V_oc ≠ 0) :
    let eta_90 := m92_resistive_efficiency 1 m92_nine
    let P_comp_90 := m92_reactive_load_power V_oc 1 m92_twelve m92_nine (-m92_twelve)
    (eta_90 = m92_nine / m92_ten ∧ (1 : F) / 2 < eta_90 ∧ eta_90 < 1) ∧ (P_comp_90 = (m92_nine / m92_hundred) * sq V_oc) ∧
    (∀ R_u : F, (0 : F) < R_u → (sq ((1 : F) + R_u) + sq m92_twelve) - m92_twentysix * R_u = sq (R_u - m92_twelve) + 1 ∧
      m92_uncomp_load_power V_oc 1 m92_twelve R_u < (1 / m92_twentysix) * sq V_oc) ∧
    ((m92_nine / m92_hundred) * sq V_oc = (m92_two_thirty_four / m92_hundred) * ((1 / m92_twentysix) * sq V_oc) ∧
      ∀ R_u : F, (0 : F) < R_u → (m92_two_thirty_four / m92_hundred) *
          m92_uncomp_load_power V_oc 1 m92_twelve R_u < P_comp_90) := by
  dsimp only
  have hw := m92_witness_arithmetic_identities F
  have h9_pos : (0 : F) < m92_nine := hw.1
  have h10_pos : (0 : F) < m92_ten := hw.2.1
  have h12_pos : (0 : F) < m92_twelve := hw.2.2.1
  have h26_pos : (0 : F) < m92_twentysix := hw.2.2.2.2.2.1
  have h100_pos : (0 : F) < m92_hundred := hw.2.2.2.2.2.2.1
  have h1_lt_9 : (1 : F) < m92_nine := hw.2.2.2.2.2.2.2.1
  have h9_1_10 : (m92_nine : F) + 1 = m92_ten := hw.2.2.2.2.2.2.2.2.1
  have hsq10 : sq (m92_ten : F) = m92_hundred := hw.2.2.2.2.2.2.2.2.2.1
  have h26_id : (2 : F) * ((1 : F) + m92_twelve) = m92_twentysix := hw.2.2.2.2.2.2.2.2.2.2.1
  have h234_id : (m92_nine : F) * m92_twentysix = m92_two_thirty_four := hw.2.2.2.2.2.2.2.2.2.2.2.1
  have h01 : (0 : F) < 1 := OrderedField.zero_lt_one
  have h1_ne : (1 : F) ≠ 0 := ne_of_gt h01
  have h10_ne : (m92_ten : F) ≠ 0 := ne_of_gt h10_pos
  have h26_ne : (m92_twentysix : F) ≠ 0 := ne_of_gt h26_pos
  have h100_ne : (m92_hundred : F) ≠ 0 := ne_of_gt h100_pos
  have h1_9_10 : (1 : F) + m92_nine = m92_ten := (add_comm (1 : F) m92_nine).trans h9_1_10
  have heta_eq : m92_resistive_efficiency (1 : F) m92_nine = m92_nine / m92_ten := by
    unfold m92_resistive_efficiency; rw [h1_9_10]
  have hbnds := (m92_overmatched_efficiency_bounds h1_lt_9).1
  have heta_gt_half : (1 : F) / 2 < m92_resistive_efficiency (1 : F) m92_nine := by rw [heta_eq, ← h9_1_10]; exact hbnds.1
  have heta_lt_1 : m92_resistive_efficiency (1 : F) m92_nine < 1 := by rw [heta_eq, ← h9_1_10]; exact hbnds.2
  have hPcomp_90 :
      m92_reactive_load_power V_oc 1 m92_twelve m92_nine (-m92_twelve) = (m92_nine / m92_hundred) * sq V_oc := by
    have hsum_ne : (1 : F) + m92_nine ≠ 0 := by rw [h1_9_10]; exact h10_ne
    rw [m92_reactive_conjugate_cancellation_reduces_to_resistive hsum_ne, m92_resistive_load_power_alt hsum_ne, h1_9_10, hsq10,
        div_eq_mul_inv (m92_nine * sq V_oc) m92_hundred, mul_assoc (m92_nine : F) (sq V_oc) (inv m92_hundred),
        mul_comm (sq V_oc) (inv m92_hundred), ← mul_assoc (m92_nine : F) (inv m92_hundred) (sq V_oc), ← div_eq_mul_inv]
  have h_uncomp_cap :
      ∀ R_u : F, (0 : F) < R_u → (sq ((1 : F) + R_u) + sq m92_twelve) - m92_twentysix * R_u = sq (R_u - m92_twelve) + 1 ∧
        m92_uncomp_load_power V_oc 1 m92_twelve R_u < (1 / m92_twentysix) * sq V_oc := by
    intro R_u hRu
    have h_decomp :
        (sq ((1 : F) + R_u) + sq m92_twelve) - m92_twentysix * R_u = sq (R_u - m92_twelve) + 1 := by
      rw [m92_uncomp_denominator_amgm_decomposition (1 : F) m92_twelve R_u m92_twelve, h26_id]
      have hsq1_12 : (sq (1 : F) + sq (m92_twelve : F)) - sq m92_twelve = 1 := by unfold sq; rw [one_mul, add_sub_cancel]
      rw [hsq1_12, add_assoc (m92_twentysix * R_u) (sq (R_u - m92_twelve)) 1, add_comm (m92_twentysix * R_u) _, add_sub_cancel]
    have h_sq12_lt : sq (m92_twelve : F) < sq (1 : F) + sq m92_twelve := by
      rw [add_comm (sq (1 : F)) (sq m92_twelve)]
      have h0 := OrderedField.add_lt_add_left (sq_pos_of_ne_zero h1_ne) (sq (m92_twelve : F))
      rw [add_zero] at h0; exact h0
    have h_ub := (invented_m92_square_root_free_universal_uncompensated_power_upper_bound
      (V_oc := V_oc) h01 h12_pos).2 hVoc h_sq12_lt R_u hRu
    rw [h26_id] at h_ub
    have hrhs_eq : sq V_oc / m92_twentysix = (1 / m92_twentysix) * sq V_oc := by
      rw [div_eq_mul_inv (1 : F) m92_twentysix, one_mul, mul_comm, ← div_eq_mul_inv]
    rw [hrhs_eq] at h_ub; exact ⟨h_decomp, h_ub⟩
  have h_234_ratio :
      (m92_nine / m92_hundred) * sq V_oc = (m92_two_thirty_four / m92_hundred) * ((1 / m92_twentysix) * sq V_oc) := by
    have h_coeff : (m92_nine : F) / m92_hundred = (m92_two_thirty_four / m92_hundred) * (1 / m92_twentysix) := by
      apply eq_of_mul_right_cancel (mul_ne_zero h100_ne h26_ne)
      rw [mul_mul_mul_comm (m92_two_thirty_four / m92_hundred) (1 / m92_twentysix)
            m92_hundred m92_twentysix,
          div_mul_cancel _ h100_ne, div_mul_cancel _ h26_ne, mul_one,
          ← mul_assoc ((m92_nine : F) / m92_hundred) m92_hundred m92_twentysix, div_mul_cancel _ h100_ne, h234_id]
    rw [h_coeff, mul_assoc]
  have h234_pos : (0 : F) < m92_two_thirty_four / m92_hundred := by
    rw [← h234_id]; exact div_pos (OrderedField.mul_pos h9_pos h26_pos) h100_pos
  refine ⟨⟨heta_eq, heta_gt_half, heta_lt_1⟩, hPcomp_90, h_uncomp_cap, ⟨h_234_ratio, ?_⟩⟩
  intro R_u hRu
  have hm := mul_lt_mul_of_pos_left (h_uncomp_cap R_u hRu).2 h234_pos
  rw [← h_234_ratio, ← hPcomp_90] at hm; exact hm

end ShatteringFiftyPercentMaximumPowerTransferEfficiencyDogmaModule

