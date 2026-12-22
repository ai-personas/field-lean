/-! ## Module 88: Resolving Brillouin's Thermal-Diode Paradox & Shattering "Low-Grade Infrared Waste Heat Below Semiconductor Bandgaps Cannot Be Rectified Into DC Electricity" via Two-Temperature THz/IR `MIM` Tunneling Rectennas (`Init`-Only, Zero `Classical.choice`) -/

section BrillouinThermalDiodeParadoxAndNonIsothermalMIMRectennaGeneratorModule

variable {F : Type u} [OrderedField F]

/-! ### Section 88.1: Constructive `Nat → F` Embedding & Exact Ordered-Field Fraction Algebra -/

/-- Canonical constructive embedding of natural numbers into any `OrderedField F` (`0 ↦ 0`, `n + 1 ↦ m88_natCast n + 1`),
    enabling exact rational witnesses (`T_hot = 473 K`, `T_rect = 300 K`) with zero `Classical.choice`. -/
def m88_natCast : Nat → F
  | 0 => 0
  | n + 1 => m88_natCast n + 1

/-- Doubling identity `(2 : F) * x = x + x` and `(4 : F) = 2 * 2` foundation. -/
theorem m88_two_mul_and_four_laws (x : F) :
    (2 : F) * x = x + x ∧ (2 : F) * (2 : F) = 4 ∧ (4 : F) * x = (x + x) + (x + x) := by
  have h2y : ∀ y : F, (2 : F) * y = y + y := by
    intro y
    show ((1 : F) + 1) * y = y + y
    rw [add_mul, one_mul]
  have h22 : (2 : F) * (2 : F) = 4 := h2y 2
  have h4x : (4 : F) * x = (x + x) + (x + x) := by
    rw [← h22, mul_assoc, h2y x, h2y (x + x)]
  exact ⟨h2y x, h22, h4x⟩

/-- Exact homomorphism and positivity laws for `m88_natCast`: addition, multiplication, offset subtraction, and `0 < n`. -/
theorem m88_natCast_ring_and_order_laws :
    (∀ a b : Nat, (m88_natCast (a + b) : F) = m88_natCast a + m88_natCast b) ∧
    (∀ a b : Nat, (m88_natCast (a * b) : F) = m88_natCast a * m88_natCast b) ∧
    (∀ b d : Nat, (m88_natCast (b + d) : F) - m88_natCast b = m88_natCast d) ∧
    (∀ n : Nat, 0 < n → (0 : F) < m88_natCast n) := by
  have h_add : ∀ a b : Nat, (m88_natCast (a + b) : F) = m88_natCast a + m88_natCast b := by
    intro a b
    induction b with
    | zero => exact (add_zero (m88_natCast a)).symm
    | succ b ih =>
      show m88_natCast (a + b) + 1 = m88_natCast a + (m88_natCast b + 1)
      rw [ih, add_assoc]
  have h_mul : ∀ a b : Nat, (m88_natCast (a * b) : F) = m88_natCast a * m88_natCast b := by
    intro a b
    induction b with
    | zero => exact (mul_zero (m88_natCast a)).symm
    | succ b ih =>
      show m88_natCast (a * b + a) = m88_natCast a * (m88_natCast b + 1)
      rw [h_add (a * b) a, ih, mul_add, mul_one]
  have h_sub : ∀ b d : Nat, (m88_natCast (b + d) : F) - m88_natCast b = m88_natCast d := by
    intro b d
    rw [h_add b d, add_comm (m88_natCast b) (m88_natCast d), add_sub_cancel]
  have h_pos : ∀ n : Nat, 0 < n → (0 : F) < m88_natCast n := by
    intro n
    induction n with
    | zero => intro h0; cases h0
    | succ k ih =>
      intro _
      cases k with
      | zero =>
        show (0 : F) < 0 + 1
        rw [zero_add]
        exact OrderedField.zero_lt_one
      | succ m =>
        exact add_pos (ih (Nat.zero_lt_succ m)) OrderedField.zero_lt_one
  exact ⟨h_add, h_mul, h_sub, h_pos⟩

/-- Non-negative multiplication and division monotonicity helpers over `OrderedField F`. -/
theorem m88_nonneg_mul_and_div_mono :
    (∀ {a b c : F}, a ≤ b → (0 : F) ≤ c → c * a ≤ c * b) ∧
    (∀ {a b c : F}, a ≤ b → (0 : F) ≤ c → a * c ≤ b * c) ∧
    (∀ {a b : F}, (0 : F) ≤ a → (0 : F) < b → (0 : F) ≤ a / b) := by
  have h_left : ∀ {a b c : F}, a ≤ b → (0 : F) ≤ c → c * a ≤ c * b := by
    intro a b c hab hc
    apply hyst_sub_nonneg_iff.mp
    rw [← mul_sub]
    exact mul_nonneg hc (hyst_sub_nonneg_iff.mpr hab)
  have h_right : ∀ {a b c : F}, a ≤ b → (0 : F) ≤ c → a * c ≤ b * c := by
    intro a b c hab hc
    rw [mul_comm a c, mul_comm b c]
    exact h_left hab hc
  have h_div : ∀ {a b : F}, (0 : F) ≤ a → (0 : F) < b → (0 : F) ≤ a / b := by
    intro a b ha hb
    rw [div_eq_mul_inv]
    exact mul_nonneg ha (le_of_lt (inv_pos hb))
  exact ⟨h_left, h_right, h_div⟩

/-- Exact fraction linearity and sign laws: `(a + b)/c`, `(a - b)/c`, and `(-a)/c`. -/
theorem m88_fraction_add_sub_neg_laws (a b c : F) :
    (a + b) / c = a / c + b / c ∧ (a - b) / c = a / c - b / c ∧ (-a) / c = -(a / c) := by
  have h_add : ∀ x y : F, (x + y) / c = x / c + y / c := by
    intro x y
    rw [div_eq_mul_inv, add_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]
  have h_neg : ∀ x : F, (-x) / c = -(x / c) := by
    intro x
    rw [div_eq_mul_inv, neg_mul, ← div_eq_mul_inv]
  have h_sub : (a - b) / c = a / c - b / c := by
    rw [sub_eq_add_neg, h_add a (-b), h_neg b, ← sub_eq_add_neg]
  exact ⟨h_add a b, h_sub, h_neg a⟩

/-- Exact multiplicative fraction algebra: `inv (a * b)`, `(a / b) * (c / d)`, `(a / b) / c`, `sq (a / b)`, and `a / b ≠ 0`. -/
theorem m88_fraction_mul_sq_and_nonzero_laws :
    (∀ {a b : F}, a ≠ 0 → b ≠ 0 → inv (a * b) = inv a * inv b) ∧
    (∀ (a : F) {b : F} (c : F) {d : F}, b ≠ 0 → d ≠ 0 → (a / b) * (c / d) = (a * c) / (b * d)) ∧
    (∀ (a : F) {b c : F}, b ≠ 0 → c ≠ 0 → (a / b) / c = a / (b * c)) ∧
    (∀ (a : F) {b : F}, b ≠ 0 → sq (a / b) = sq a / sq b) ∧
    (∀ {a b : F}, a ≠ 0 → b ≠ 0 → a / b ≠ 0) := by
  have h_inv_mul : ∀ {a b : F}, a ≠ 0 → b ≠ 0 → inv (a * b) = inv a * inv b := by
    intro a b ha hb
    have hab : a * b ≠ 0 := mul_ne_zero ha hb
    apply eq_of_mul_right_cancel hab
    calc inv (a * b) * (a * b)
      _ = 1 := inv_mul_cancel hab
      _ = (inv a * a) * (inv b * b) := by rw [inv_mul_cancel ha, inv_mul_cancel hb, one_mul]
      _ = (inv a * inv b) * (a * b) := mul_mul_mul_comm (inv a) a (inv b) b
  have h_div_mul :
      ∀ (a : F) {b : F} (c : F) {d : F}, b ≠ 0 → d ≠ 0 → (a / b) * (c / d) = (a * c) / (b * d) := by
    intro a b c d hb hd
    rw [div_eq_mul_inv a b, div_eq_mul_inv c d, div_eq_mul_inv (a * c) (b * d),
        h_inv_mul hb hd, mul_mul_mul_comm a (inv b) c (inv d)]
  have h_div_div : ∀ (a : F) {b c : F}, b ≠ 0 → c ≠ 0 → (a / b) / c = a / (b * c) := by
    intro a b c hb hc
    rw [div_eq_mul_inv (a / b) c, div_eq_mul_inv a b, mul_assoc, ← h_inv_mul hb hc, ← div_eq_mul_inv]
  have h_sq_div : ∀ (a : F) {b : F}, b ≠ 0 → sq (a / b) = sq a / sq b := by
    intro a b hb
    exact h_div_mul a a hb hb
  have h_ne : ∀ {a b : F}, a ≠ 0 → b ≠ 0 → a / b ≠ 0 := by
    intro a b ha hb h0
    have hmul : (a / b) * b = 0 * b := congrArg (fun z => z * b) h0
    rw [div_mul_cancel a hb, zero_mul] at hmul
    exact ha hmul
  exact ⟨h_inv_mul, h_div_mul, h_div_div, h_sq_div, h_ne⟩

/-- Exact cross-multiplication equality criterion `a / b = c / d ↔ a * d = c * b` (`b ≠ 0, d ≠ 0`). -/
private theorem m88_fraction_cross_mul_eq {a b c d : F} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b = c / d ↔ a * d = c * b := by
  have hbd : b * d ≠ 0 := mul_ne_zero hb hd
  have hl : (a / b) * (b * d) = a * d := by rw [← mul_assoc, div_mul_cancel a hb]
  have hr : (c / d) * (b * d) = c * b := by rw [mul_comm b d, ← mul_assoc, div_mul_cancel c hd]
  constructor
  · intro h
    have hm : (a / b) * (b * d) = (c / d) * (b * d) := congrArg (fun z => z * (b * d)) h
    rw [hl, hr] at hm
    exact hm
  · intro h
    apply eq_of_mul_right_cancel hbd
    rw [hl, hr]
    exact h

/-- Exact cross-multiplication strict inequality criterion `a / b < c / d ↔ a * d < c * b` (`0 < b, 0 < d`). -/
private theorem m88_fraction_cross_mul_lt {a b c d : F} (hb : (0 : F) < b) (hd : (0 : F) < d) :
    a / b < c / d ↔ a * d < c * b := by
  have hb_ne : b ≠ 0 := ne_of_gt hb
  have hd_ne : d ≠ 0 := ne_of_gt hd
  have hbd_pos : (0 : F) < b * d := OrderedField.mul_pos hb hd
  have hl : (a / b) * (b * d) = a * d := by rw [← mul_assoc, div_mul_cancel a hb_ne]
  have hr : (c / d) * (b * d) = c * b := by rw [mul_comm b d, ← mul_assoc, div_mul_cancel c hd_ne]
  constructor
  · intro h
    have hm : (a / b) * (b * d) < (c / d) * (b * d) := mul_lt_mul_of_pos_right h hbd_pos
    rw [hl, hr] at hm
    exact hm
  · intro h
    rw [← hl, ← hr] at h
    have hm := mul_lt_mul_of_pos_right h (inv_pos hbd_pos)
    rw [mul_assoc (a / b), mul_assoc (c / d), mul_inv_cancel (ne_of_gt hbd_pos), mul_one, mul_one] at hm
    exact hm

/-- Fundamental impedance-matching algebraic identity: `4 * (a * b) + sq (a - b) = sq (a + b)`. -/
private theorem m88_am_gm_four_denominator (a b : F) :
    (4 : F) * (a * b) + sq (a - b) = sq (a + b) := by
  have h_diff_sq : ∀ x y : F, (x - y) * (x + y) = sq x - sq y := by
    intro x y
    unfold sq
    calc (x - y) * (x + y)
      _ = (x - y) * x + (x - y) * y := mul_add (x - y) x y
      _ = (x * x - x * y) + (x * y - y * y) := by rw [sub_mul, sub_mul, mul_comm y x]
      _ = x * x - y * y := sub_add_sub_cancel (x * x) (x * y) (y * y)
  have h_sub_pair : (a + b) - (a - b) = (2 : F) * b := by
    calc (a + b) - (a - b)
      _ = (b + a) + (b + (-a)) := by
          rw [sub_eq_add_neg (a + b) (a - b), neg_sub, add_comm a b, sub_eq_add_neg b a]
      _ = b + b := by rw [add_add_add_comm b a b (-a), add_neg_cancel, add_zero]
      _ = (2 : F) * b := ((m88_two_mul_and_four_laws b).1).symm
  have h_add_pair : (a + b) + (a - b) = (2 : F) * a := by
    calc (a + b) + (a - b)
      _ = (a + a) + (b + (-b)) := by rw [sub_eq_add_neg a b, add_add_add_comm a b a (-b)]
      _ = a + a := by rw [add_neg_cancel, add_zero]
      _ = (2 : F) * a := ((m88_two_mul_and_four_laws a).1).symm
  have h4ab : (4 : F) * (a * b) = sq (a + b) - sq (a - b) := by
    calc (4 : F) * (a * b)
      _ = ((2 : F) * b) * ((2 : F) * a) := by
          rw [← (m88_two_mul_and_four_laws a).2.1, mul_comm a b, mul_mul_mul_comm 2 2 b a]
      _ = sq (a + b) - sq (a - b) := by rw [← h_sub_pair, ← h_add_pair, h_diff_sq]
  rw [h4ab, sub_add_cancel]

/-! ### Section 88.2: Resolving Brillouin's Thermal-Diode Paradox (Isothermal Impossibility & Detailed Balance) -/

/-- Thermodynamic two-bath energy ledger for a radiative nano-antenna coupled to bath `T_ant`,
    a nonlinear rectifying junction coupled to substrate bath `T_rect`, and an external DC load. -/
structure m88_RectennaTwoBathLedger (F : Type u) where
  Q_ant_in  : F
  Q_rect_in : F
  P_DC_load : F
  T_ant     : F
  T_rect    : F

/-- Total steady-state Clausius reservoir entropy production rate `ΔS_univ = - Q_ant_in / T_ant - Q_rect_in / T_rect`. -/
def m88_clausiusInflowEntropyRate (Q_ant_in Q_rect_in T_ant T_rect : F) : F :=
  - Q_ant_in / T_ant - Q_rect_in / T_rect

/-- Isothermal Clausius collapse: when `T_ant = T_0` and `T_rect = T_0` under `Q_ant_in + Q_rect_in = P_DC_load`,
    the reservoir entropy rate collapses identically to `-(P_DC_load / T_0)`. -/
theorem m88_isothermal_clausius_collapses_to_neg_power_over_temp
    {Q_ant_in Q_rect_in P_DC_load T_ant T_rect T_0 : F}
    (h_first_law : Q_ant_in + Q_rect_in = P_DC_load) (h_Ta : T_ant = T_0) (h_Tr : T_rect = T_0) :
    - Q_ant_in / T_ant - Q_rect_in / T_rect = -(P_DC_load / T_0) := by
  have hf_ant := m88_fraction_add_sub_neg_laws Q_ant_in Q_rect_in T_0
  calc - Q_ant_in / T_ant - Q_rect_in / T_rect
    _ = (-(Q_ant_in / T_0)) + (-(Q_rect_in / T_0)) := by rw [h_Ta, h_Tr, hf_ant.2.2, sub_eq_add_neg]
    _ = -((Q_ant_in + Q_rect_in) / T_0) := by rw [← neg_add, hf_ant.1]
    _ = -(P_DC_load / T_0) := by rw [h_first_law]

/-- **Flagship Theorem 88.1 (`invented_m88_brillouin_isothermal_thermal_noise_rectification_impossibility_nogo`)**:
    **Brillouin's Second-Law Diode Paradox Resolution!**
    From First-Law energy balance (`Q_ant_in + Q_rect_in = P_DC_load`) and Clausius's Second Law
    (`0 ≤ - Q_ant_in / T_ant - Q_rect_in / T_rect`), **whenever the antenna and nonlinear diode
    rectifier sit at the SAME temperature `T_ant = T_rect = T_0 > 0`, net rectified DC electrical
    power satisfies `P_DC_load ≤ 0`** (and `P_DC_load = 0`, `V_DC = 0` for any passive load `G_load > 0`).
    No nonlinear diode, tunnel junction, or asymmetric ratchet can EVER rectify single-temperature
    Johnson–Nyquist thermal noise into DC electricity! -/
theorem invented_m88_brillouin_isothermal_thermal_noise_rectification_impossibility_nogo
    {Q_ant_in Q_rect_in P_DC_load T_ant T_rect T_0 : F}
    (h_first_law : Q_ant_in + Q_rect_in = P_DC_load)
    (h_clausius : (0 : F) ≤ - Q_ant_in / T_ant - Q_rect_in / T_rect)
    (h_Ta : T_ant = T_0) (h_Tr : T_rect = T_0) (hT0 : (0 : F) < T_0) :
    P_DC_load ≤ 0 ∧
    (∀ (G_load V_DC : F), (0 : F) ≤ G_load → P_DC_load = G_load * sq V_DC →
      P_DC_load = 0 ∧ ((0 : F) < G_load → V_DC = 0)) := by
  have h_collapse := m88_isothermal_clausius_collapses_to_neg_power_over_temp h_first_law h_Ta h_Tr
  rw [h_collapse] at h_clausius
  have h_mul_T0 : (0 : F) * T_0 ≤ (-(P_DC_load / T_0)) * T_0 :=
    ((m88_nonneg_mul_and_div_mono (F := F)).2.1) h_clausius (le_of_lt hT0)
  rw [zero_mul, neg_mul, div_mul_cancel P_DC_load (ne_of_gt hT0)] at h_mul_T0
  have h_nonpos : P_DC_load ≤ 0 := nonpos_of_neg_nonneg h_mul_T0
  refine ⟨h_nonpos, ?_⟩
  intro G_load V_DC hG_nn hP_load
  have h_nonneg : (0 : F) ≤ P_DC_load := by
    rw [hP_load]
    exact mul_nonneg hG_nn (sq_nonneg V_DC)
  have hP_zero : P_DC_load = 0 := hyst_le_antisymm h_nonpos h_nonneg
  refine ⟨hP_zero, ?_⟩
  intro hG_pos
  cases OrderedField.lt_trichotomy V_DC 0 with
  | inl hlt =>
    have hne : V_DC ≠ 0 := fun h => OrderedField.lt_irrefl 0 (h ▸ hlt)
    have hP_pos : (0 : F) < P_DC_load := by
      rw [hP_load]; exact OrderedField.mul_pos hG_pos (sq_pos_of_ne_zero hne)
    rw [hP_zero] at hP_pos
    exact False.elim (OrderedField.lt_irrefl 0 hP_pos)
  | inr hrest =>
    cases hrest with
    | inl heq => exact heq
    | inr hgt =>
      have hP_pos : (0 : F) < P_DC_load := by
        rw [hP_load]; exact OrderedField.mul_pos hG_pos (sq_pos_of_ne_zero (ne_of_gt hgt))
      rw [hP_zero] at hP_pos
      exact False.elim (OrderedField.lt_irrefl 0 hP_pos)

/-- Asymmetric Metal-Insulator-Metal (`MIM`) quantum tunneling diode parameters (`g_1`, `beta_asym`, `alpha_N`). -/
structure m88_MIMTunnelRectifierParams (F : Type u) where
  g_1       : F
  beta_asym : F
  alpha_N   : F

/-- Mean-square Johnson–Nyquist thermal voltage fluctuation variance `Var(T) = alpha_N * T`. -/
def m88_nyquistVariance (alpha_N T : F) : F := alpha_N * T

/-- Detailed-balance asymmetric `MIM` tunnel rectifier current constitutive law:
    `i_rect(v, Var_ant, Var_rect) = g_1 * v + beta_asym * (Var_ant - Var_rect)`. -/
def m88_mimRectifiedCurrent (p : m88_MIMTunnelRectifierParams F) (v Var_ant Var_rect : F) : F :=
  p.g_1 * v + p.beta_asym * (Var_ant - Var_rect)

/-- Short-circuit rectified DC current `I_sc = beta_asym * alpha_N * (T_ant - T_rect)`. -/
def m88_mimIsc (p : m88_MIMTunnelRectifierParams F) (T_ant T_rect : F) : F :=
  p.beta_asym * p.alpha_N * (T_ant - T_rect)

/-- Open-circuit rectified DC terminal voltage `V_oc = I_sc / g_1` (`i_rect(-V_oc, Var_ant, Var_rect) = 0`). -/
def m88_mimVoc (p : m88_MIMTunnelRectifierParams F) (T_ant T_rect : F) : F :=
  m88_mimIsc p T_ant T_rect / p.g_1

/-- Exact equivalence between `m88_mimRectifiedCurrent` at `v = 0` / `v = -V_oc` and `m88_mimIsc` / `m88_mimVoc`. -/
theorem m88_mim_zero_bias_and_open_circuit_identities
    (p : m88_MIMTunnelRectifierParams F) (T_ant T_rect : F) (hg1 : p.g_1 ≠ 0) :
    m88_mimRectifiedCurrent p 0
      (m88_nyquistVariance p.alpha_N T_ant) (m88_nyquistVariance p.alpha_N T_rect) =
      m88_mimIsc p T_ant T_rect ∧
    m88_mimRectifiedCurrent p (-(m88_mimVoc p T_ant T_rect))
      (m88_nyquistVariance p.alpha_N T_ant) (m88_nyquistVariance p.alpha_N T_rect) = 0 := by
  have h_isc :
      m88_mimRectifiedCurrent p 0
        (m88_nyquistVariance p.alpha_N T_ant) (m88_nyquistVariance p.alpha_N T_rect) =
        m88_mimIsc p T_ant T_rect := by
    unfold m88_mimRectifiedCurrent m88_nyquistVariance m88_mimIsc
    rw [mul_zero, zero_add, ← mul_sub, ← mul_assoc]
  have h_voc :
      m88_mimRectifiedCurrent p (-(m88_mimVoc p T_ant T_rect))
        (m88_nyquistVariance p.alpha_N T_ant) (m88_nyquistVariance p.alpha_N T_rect) = 0 := by
    unfold m88_mimRectifiedCurrent m88_nyquistVariance m88_mimVoc m88_mimIsc
    rw [mul_neg, mul_div_cancel_left _ hg1, ← mul_sub p.alpha_N T_ant T_rect,
        ← mul_assoc p.beta_asym p.alpha_N (T_ant - T_rect), neg_add_cancel]
  exact ⟨h_isc, h_voc⟩

/-- **Flagship Theorem 88.2 (`invented_m88_detailed_balance_self_noise_offset_exact_cancellation_at_equilibrium`)**:
    For `i_rect(v, Var_ant, Var_rect) = g_1 * v + beta_asym * (Var_ant - Var_rect)` with
    `Var_ant = alpha_N * T_ant` and `Var_rect = alpha_N * T_rect` (`g_1 > 0, beta_asym ≠ 0, alpha_N > 0`),
    **at `T_ant = T_rect`, short-circuit rectified current `i_rect(0) = 0`, `I_sc = 0`, and open-circuit
    voltage `V_oc = 0` vanish identically**, leaving purely passive dissipation `v * i_rect(v) = g_1 * sq v ≥ 0`! -/
theorem invented_m88_detailed_balance_self_noise_offset_exact_cancellation_at_equilibrium
    (p : m88_MIMTunnelRectifierParams F) {T_ant T_rect : F}
    (hg1 : (0 : F) < p.g_1)
    (h_eq_temp : T_ant = T_rect) :
    m88_mimRectifiedCurrent p 0
      (m88_nyquistVariance p.alpha_N T_ant) (m88_nyquistVariance p.alpha_N T_rect) = 0 ∧
    m88_mimIsc p T_ant T_rect = 0 ∧
    m88_mimVoc p T_ant T_rect = 0 ∧
    (∀ v : F,
      m88_mimRectifiedCurrent p v
        (m88_nyquistVariance p.alpha_N T_ant) (m88_nyquistVariance p.alpha_N T_rect) = p.g_1 * v ∧
      (0 : F) ≤ v * m88_mimRectifiedCurrent p v
        (m88_nyquistVariance p.alpha_N T_ant) (m88_nyquistVariance p.alpha_N T_rect)) := by
  have h_isc0 : m88_mimIsc p T_ant T_rect = 0 := by
    unfold m88_mimIsc; rw [h_eq_temp, sub_self, mul_zero]
  have h_i0 :
      m88_mimRectifiedCurrent p 0
        (m88_nyquistVariance p.alpha_N T_ant) (m88_nyquistVariance p.alpha_N T_rect) = 0 := by
    rw [(m88_mim_zero_bias_and_open_circuit_identities p T_ant T_rect (ne_of_gt hg1)).1, h_isc0]
  have h_voc0 : m88_mimVoc p T_ant T_rect = 0 := by
    unfold m88_mimVoc; rw [h_isc0, div_eq_mul_inv, zero_mul]
  refine ⟨h_i0, h_isc0, h_voc0, ?_⟩
  intro v
  have hv_id :
      m88_mimRectifiedCurrent p v
        (m88_nyquistVariance p.alpha_N T_ant) (m88_nyquistVariance p.alpha_N T_rect) = p.g_1 * v := by
    unfold m88_mimRectifiedCurrent m88_nyquistVariance
    rw [h_eq_temp, sub_self, mul_zero, add_zero]
  refine ⟨hv_id, ?_⟩
  rw [hv_id, mul_comm p.g_1 v, ← mul_assoc]
  exact mul_nonneg (sq_nonneg v) (le_of_lt hg1)

/-! ### Section 88.3: Shattering the Sub-Bandgap Waste-Heat Barrier & Cold-Sky Polarity Reversal -/

/-- Operating DC terminal voltage `V_load = I_sc / (g_1 + G_load)` across external load conductance `G_load`. -/
def m88_mimLoadVoltage (p : m88_MIMTunnelRectifierParams F) (T_ant T_rect G_load : F) : F :=
  m88_mimIsc p T_ant T_rect / (p.g_1 + G_load)

/-- Continuous rectified DC electrical power delivered to load `G_load`: `P_DC = G_load * sq (I_sc / (g_1 + G_load))`. -/
def m88_mimLoadPower (p : m88_MIMTunnelRectifierParams F) (T_ant T_rect G_load : F) : F :=
  G_load * sq (m88_mimIsc p T_ant T_rect / (p.g_1 + G_load))

/-- Exact Norton-load KCL operating point: `i_rect(-V_load) = G_load * V_load` and `V_load * I_load = m88_mimLoadPower`. -/
theorem m88_mim_norton_load_kcl_operating_point
    (p : m88_MIMTunnelRectifierParams F) (T_ant T_rect G_load : F) (h_denom : p.g_1 + G_load ≠ 0) :
    let V_load := m88_mimLoadVoltage p T_ant T_rect G_load
    m88_mimRectifiedCurrent p (-V_load)
      (m88_nyquistVariance p.alpha_N T_ant) (m88_nyquistVariance p.alpha_N T_rect) =
      G_load * V_load ∧
    V_load * (G_load * V_load) = m88_mimLoadPower p T_ant T_rect G_load := by
  dsimp only
  have h_kcl :
      m88_mimRectifiedCurrent p (-(m88_mimLoadVoltage p T_ant T_rect G_load))
        (m88_nyquistVariance p.alpha_N T_ant) (m88_nyquistVariance p.alpha_N T_rect) =
        G_load * m88_mimLoadVoltage p T_ant T_rect G_load := by
    unfold m88_mimRectifiedCurrent m88_nyquistVariance m88_mimLoadVoltage
    have h_var : p.beta_asym * (p.alpha_N * T_ant - p.alpha_N * T_rect) = m88_mimIsc p T_ant T_rect := by
      unfold m88_mimIsc; rw [← mul_sub, ← mul_assoc]
    rw [h_var, mul_neg]
    apply add_left_cancel (a := p.g_1 * (m88_mimIsc p T_ant T_rect / (p.g_1 + G_load)))
    calc p.g_1 * (m88_mimIsc p T_ant T_rect / (p.g_1 + G_load)) +
          (-(p.g_1 * (m88_mimIsc p T_ant T_rect / (p.g_1 + G_load))) + m88_mimIsc p T_ant T_rect)
      _ = m88_mimIsc p T_ant T_rect := by rw [← add_assoc, add_neg_cancel, zero_add]
      _ = (p.g_1 + G_load) * (m88_mimIsc p T_ant T_rect / (p.g_1 + G_load)) :=
          (mul_div_cancel_left _ h_denom).symm
      _ = p.g_1 * (m88_mimIsc p T_ant T_rect / (p.g_1 + G_load)) +
          G_load * (m88_mimIsc p T_ant T_rect / (p.g_1 + G_load)) := add_mul p.g_1 G_load _
  have h_pow :
      m88_mimLoadVoltage p T_ant T_rect G_load * (G_load * m88_mimLoadVoltage p T_ant T_rect G_load) =
        m88_mimLoadPower p T_ant T_rect G_load := by
    unfold m88_mimLoadPower m88_mimLoadVoltage sq
    rw [← mul_assoc, mul_comm _ G_load, mul_assoc]
  exact ⟨h_kcl, h_pow⟩

/-- **Flagship Theorem 88.3 (`invented_m88_two_temperature_subbandgap_infrared_rectenna_positive_dc_generation`)**:
    **Shattering the Sub-Bandgap Waste-Heat Barrier!**
    Whenever a THz/infrared nano-antenna radiatively couples to hot industrial/exhaust waste heat
    `T_hot > T_rect > 0` while the zero-bandgap (`E_gap_mim = 0`) `MIM` tunneling rectifier sits at `T_rect`
    (even when infrared photon energy `E_photon < E_gap_pv` yields `I_pv = 0` in semiconductor PV):
    1. Non-zero short-circuit rectified DC current `I_sc = beta_asym * alpha_N * (T_hot - T_rect) ≠ 0`,
    2. Non-zero open-circuit rectified DC voltage `V_oc = I_sc / g_1 ≠ 0`,
    3. Strictly positive continuous DC load power `P_DC = G_load * sq (I_sc / (g_1 + G_load)) > 0` for all `G_load > 0`! -/
theorem invented_m88_two_temperature_subbandgap_infrared_rectenna_positive_dc_generation
    (p : m88_MIMTunnelRectifierParams F) {T_hot T_rect G_load E_gap_mim E_photon E_gap_pv I_pv : F}
    (hg1 : (0 : F) < p.g_1) (hbeta : p.beta_asym ≠ 0) (halpha : (0 : F) < p.alpha_N)
    (hTrect : (0 : F) < T_rect) (h_hot : T_rect < T_hot) (hG : (0 : F) < G_load)
    (h_zero_gap : E_gap_mim = 0) (h_subbandgap : E_photon < E_gap_pv)
    (h_pv_cutoff : E_photon < E_gap_pv → I_pv = 0) :
    ((0 : F) < T_hot ∧ E_gap_mim + E_photon < E_gap_pv) ∧ I_pv = 0 ∧
    (m88_mimIsc p T_hot T_rect = p.beta_asym * p.alpha_N * (T_hot - T_rect) ∧
      m88_mimIsc p T_hot T_rect ≠ 0) ∧
    (m88_mimVoc p T_hot T_rect = m88_mimIsc p T_hot T_rect / p.g_1 ∧
      m88_mimVoc p T_hot T_rect ≠ 0) ∧
    (0 : F) < m88_mimLoadPower p T_hot T_rect G_load := by
  have fmul := m88_fraction_mul_sq_and_nonzero_laws (F := F)
  have hdT_pos : (0 : F) < T_hot - T_rect := sub_pos_of_lt h_hot
  have h_isc_ne : m88_mimIsc p T_hot T_rect ≠ 0 :=
    mul_ne_zero (mul_ne_zero hbeta (ne_of_gt halpha)) (ne_of_gt hdT_pos)
  have h_voc_ne : m88_mimVoc p T_hot T_rect ≠ 0 := fmul.2.2.2.2 h_isc_ne (ne_of_gt hg1)
  have h_vload_ne : m88_mimIsc p T_hot T_rect / (p.g_1 + G_load) ≠ 0 :=
    fmul.2.2.2.2 h_isc_ne (ne_of_gt (add_pos hg1 hG))
  have h_pdc_pos : (0 : F) < m88_mimLoadPower p T_hot T_rect G_load :=
    OrderedField.mul_pos hG (sq_pos_of_ne_zero h_vload_ne)
  have h_Thot_pos : (0 : F) < T_hot := OrderedField.lt_trans hTrect h_hot
  have h_eg_lt : E_gap_mim + E_photon < E_gap_pv := by rw [h_zero_gap, zero_add]; exact h_subbandgap
  exact ⟨⟨h_Thot_pos, h_eg_lt⟩, h_pv_cutoff h_subbandgap, ⟨rfl, h_isc_ne⟩, ⟨rfl, h_voc_ne⟩, h_pdc_pos⟩

/-- Antisymmetry of rectified current/voltage and invariance of DC load power under `(T_a, T_b) ↔ (T_b, T_a)`. -/
theorem m88_mim_temperature_swap_antisymmetry
    (p : m88_MIMTunnelRectifierParams F) (T_a T_b G_load : F) :
    m88_mimIsc p T_a T_b = -(m88_mimIsc p T_b T_a) ∧
    m88_mimVoc p T_a T_b = -(m88_mimVoc p T_b T_a) ∧
    m88_mimLoadPower p T_a T_b G_load = m88_mimLoadPower p T_b T_a G_load := by
  have h_isc : m88_mimIsc p T_a T_b = -(m88_mimIsc p T_b T_a) := by
    unfold m88_mimIsc; rw [← neg_sub T_b T_a, mul_neg]
  have h_voc : m88_mimVoc p T_a T_b = -(m88_mimVoc p T_b T_a) := by
    unfold m88_mimVoc
    rw [h_isc, (m88_fraction_add_sub_neg_laws (m88_mimIsc p T_b T_a) 0 p.g_1).2.2]
  have h_pow : m88_mimLoadPower p T_a T_b G_load = m88_mimLoadPower p T_b T_a G_load := by
    unfold m88_mimLoadPower sq
    rw [h_isc, (m88_fraction_add_sub_neg_laws (m88_mimIsc p T_b T_a) 0 (p.g_1 + G_load)).2.2, neg_mul_neg]
  exact ⟨h_isc, h_voc, h_pow⟩

/-- **Flagship Theorem 88.4 (`invented_m88_cold_antenna_reverse_polarity_radiative_rectenna_generation`)**:
    **Bidirectional Cold-Sky Radiative Rectenna Generation!**
    When the nano-antenna faces a colder radiative sink `0 < T_cold_sky < T_rect` while the `MIM` diode
    sits at warm ambient `T_rect` (compared against `T_hot_day - T_rect = T_rect - T_cold_sky`):
    rectified current reverses sign (`I_sc_night = - I_sc_day ≠ 0`), open-circuit voltage reverses sign
    (`V_oc_night = - V_oc_day ≠ 0`), and the rectenna **STILL generates strictly positive DC load power `P_DC > 0`**! -/
theorem invented_m88_cold_antenna_reverse_polarity_radiative_rectenna_generation
    (p : m88_MIMTunnelRectifierParams F) {T_cold_sky T_rect T_hot_day G_load : F}
    (hg1 : (0 : F) < p.g_1) (hbeta : p.beta_asym ≠ 0) (halpha : (0 : F) < p.alpha_N)
    (h_cold : T_cold_sky < T_rect)
    (h_sym_day : T_hot_day - T_rect = T_rect - T_cold_sky) (hG : (0 : F) < G_load) :
    m88_mimIsc p T_cold_sky T_rect = -(m88_mimIsc p T_hot_day T_rect) ∧
    m88_mimIsc p T_cold_sky T_rect ≠ 0 ∧
    m88_mimVoc p T_cold_sky T_rect = -(m88_mimVoc p T_hot_day T_rect) ∧
    m88_mimLoadPower p T_cold_sky T_rect G_load = m88_mimLoadPower p T_hot_day T_rect G_load ∧
    (0 : F) < m88_mimLoadPower p T_cold_sky T_rect G_load := by
  have h_day_eq_swap : m88_mimIsc p T_hot_day T_rect = m88_mimIsc p T_rect T_cold_sky := by
    unfold m88_mimIsc; rw [h_sym_day]
  have h_swap := m88_mim_temperature_swap_antisymmetry p T_cold_sky T_rect G_load
  have h_isc_rev : m88_mimIsc p T_cold_sky T_rect = -(m88_mimIsc p T_hot_day T_rect) := by
    rw [h_day_eq_swap]; exact h_swap.1
  have h_voc_rev : m88_mimVoc p T_cold_sky T_rect = -(m88_mimVoc p T_hot_day T_rect) := by
    unfold m88_mimVoc
    rw [h_isc_rev, (m88_fraction_add_sub_neg_laws (m88_mimIsc p T_hot_day T_rect) 0 p.g_1).2.2]
  have h_pow_eq :
      m88_mimLoadPower p T_cold_sky T_rect G_load = m88_mimLoadPower p T_hot_day T_rect G_load := by
    unfold m88_mimLoadPower; rw [h_day_eq_swap]; exact h_swap.2.2
  have h_isc_swap_ne : m88_mimIsc p T_rect T_cold_sky ≠ 0 :=
    mul_ne_zero (mul_ne_zero hbeta (ne_of_gt halpha)) (ne_of_gt (sub_pos_of_lt h_cold))
  have h_isc_night_ne : m88_mimIsc p T_cold_sky T_rect ≠ 0 := by
    rw [h_swap.1]
    exact fun h0 => h_isc_swap_ne (eq_zero_of_neg_eq_zero h0)
  have h_v_ne : m88_mimIsc p T_cold_sky T_rect / (p.g_1 + G_load) ≠ 0 :=
    (m88_fraction_mul_sq_and_nonzero_laws (F := F)).2.2.2.2 h_isc_night_ne (ne_of_gt (add_pos hg1 hG))
  exact ⟨h_isc_rev, h_isc_night_ne, h_voc_rev, h_pow_eq, OrderedField.mul_pos hG (sq_pos_of_ne_zero h_v_ne)⟩

/-! ### Section 88.4: Constructive Two-Point Zero-Mean Fluctuation Quadratic Rectification -/

/-- Constructive 2-point symmetric thermal wave ensemble expectation `⟨f(V)⟩ = (f(+v_rms) + f(-v_rms)) / 2`. -/
def m88_twoPointEnsembleMean (f : F → F) (v_rms : F) : F := (f v_rms + f (-v_rms)) / 2

/-- Linear ohmic resistor current `i_lin(v) = g_1 * v`. -/
def m88_linearConductanceCurrent (g_1 v : F) : F := g_1 * v

/-- Second-order asymmetric tunneling diode curve `i_quad(v) = g_1 * v + g_2 * sq v`. -/
def m88_quadraticTunnelCurrent (g_1 g_2 v : F) : F := g_1 * v + g_2 * sq v

/-- Third-order asymmetric tunneling diode curve `i_cubic(v) = g_1 * v + g_2 * sq v + g_3 * (v * sq v)`. -/
def m88_cubicTunnelCurrent (g_1 g_2 g_3 v : F) : F := g_1 * v + g_2 * sq v + g_3 * (v * sq v)

/-- Odd-parity tunneling terms `g_1 * v + g_3 * v^3` vanish identically over `{+v_rms, -v_rms}`. -/
theorem m88_cubic_odd_fluctuation_zero_ensemble_mean (g_1 g_3 v_rms : F) :
    m88_twoPointEnsembleMean (fun v => g_1 * v + g_3 * (v * sq v)) v_rms = 0 := by
  unfold m88_twoPointEnsembleMean sq
  dsimp only
  rw [neg_mul_neg v_rms v_rms, mul_neg g_1 v_rms, neg_mul v_rms (v_rms * v_rms),
      mul_neg g_3 (v_rms * (v_rms * v_rms)), ← neg_add, add_neg_cancel, div_eq_mul_inv, zero_mul]

/-- **Flagship Theorem 88.5 (`invented_m88_symmetric_two_point_zero_mean_fluctuation_quadratic_rectification`)**:
    Over the constructive 2-point zero-mean thermal wave ensemble `{+v_rms, -v_rms}` (`v_rms ≠ 0`):
    mean voltage `(v_rms + (-v_rms)) / 2 = 0`, mean-square `sq v_rms > 0`, a linear resistor produces
    `0` DC current, while quadratic diode curvature `g_2 * sq v` (`g_2 ≠ 0`) and cubic Taylor tunneling
    `g_1 * v + g_2 * sq v + g_3 * v^3` produce non-zero mean rectified DC current `g_2 * sq v_rms ≠ 0`! -/
theorem invented_m88_symmetric_two_point_zero_mean_fluctuation_quadratic_rectification
    {v_rms g_1 g_2 g_3 : F} (hv : v_rms ≠ 0) (hg2 : g_2 ≠ 0) :
    (v_rms + (-v_rms)) / 2 = 0 ∧
    (m88_twoPointEnsembleMean sq v_rms = sq v_rms ∧ (0 : F) < sq v_rms) ∧
    m88_twoPointEnsembleMean (m88_linearConductanceCurrent g_1) v_rms = 0 ∧
    (m88_twoPointEnsembleMean (m88_quadraticTunnelCurrent g_1 g_2) v_rms = g_2 * sq v_rms ∧
      m88_twoPointEnsembleMean (m88_cubicTunnelCurrent g_1 g_2 g_3) v_rms = g_2 * sq v_rms ∧
      g_2 * sq v_rms ≠ 0) := by
  have h_zero_mean : (v_rms + (-v_rms)) / 2 = 0 := by rw [add_neg_cancel, div_eq_mul_inv, zero_mul]
  have h_sq_neg : sq (-v_rms) = sq v_rms := neg_mul_neg v_rms v_rms
  have h_double_div2 : ∀ x : F, (x + x) / 2 = x := by
    intro x
    rw [← (m88_two_mul_and_four_laws x).1, mul_comm 2 x, mul_div_cancel_right x two_ne_zero]
  have h_var : m88_twoPointEnsembleMean sq v_rms = sq v_rms := by
    unfold m88_twoPointEnsembleMean; rw [h_sq_neg, h_double_div2]
  have h_lin : m88_twoPointEnsembleMean (m88_linearConductanceCurrent g_1) v_rms = 0 := by
    unfold m88_twoPointEnsembleMean m88_linearConductanceCurrent
    rw [mul_neg, add_neg_cancel, div_eq_mul_inv, zero_mul]
  have h_quad :
      m88_twoPointEnsembleMean (m88_quadraticTunnelCurrent g_1 g_2) v_rms = g_2 * sq v_rms := by
    unfold m88_twoPointEnsembleMean m88_quadraticTunnelCurrent
    rw [mul_neg g_1 v_rms, h_sq_neg,
        add_add_add_comm (g_1 * v_rms) (g_2 * sq v_rms) (-(g_1 * v_rms)) (g_2 * sq v_rms),
        add_neg_cancel, zero_add, h_double_div2]
  have h_cubic :
      m88_twoPointEnsembleMean (m88_cubicTunnelCurrent g_1 g_2 g_3) v_rms = g_2 * sq v_rms := by
    have h_odd := m88_cubic_odd_fluctuation_zero_ensemble_mean g_1 g_3 v_rms
    unfold m88_twoPointEnsembleMean at h_odd
    dsimp only at h_odd
    unfold m88_twoPointEnsembleMean m88_cubicTunnelCurrent
    have h_split :
        ((g_1 * v_rms + g_2 * sq v_rms + g_3 * (v_rms * sq v_rms)) +
          (g_1 * (-v_rms) + g_2 * sq (-v_rms) + g_3 * ((-v_rms) * sq (-v_rms)))) =
        ((g_1 * v_rms + g_3 * (v_rms * sq v_rms)) +
          (g_1 * (-v_rms) + g_3 * ((-v_rms) * sq (-v_rms)))) +
        (g_2 * sq v_rms + g_2 * sq v_rms) := by
      rw [add_assoc (g_1 * v_rms) (g_2 * sq v_rms) _,
          add_comm (g_2 * sq v_rms) (g_3 * (v_rms * sq v_rms)),
          ← add_assoc (g_1 * v_rms) (g_3 * (v_rms * sq v_rms)) (g_2 * sq v_rms),
          add_assoc (g_1 * (-v_rms)) (g_2 * sq (-v_rms)) _,
          add_comm (g_2 * sq (-v_rms)) (g_3 * ((-v_rms) * sq (-v_rms))),
          ← add_assoc (g_1 * (-v_rms)) (g_3 * ((-v_rms) * sq (-v_rms))) (g_2 * sq (-v_rms)),
          add_add_add_comm, h_sq_neg]
    rw [h_split, (m88_fraction_add_sub_neg_laws _ _ 2).1, h_odd, zero_add, h_double_div2]
  have h_sq_pos : (0 : F) < sq v_rms := sq_pos_of_ne_zero hv
  exact ⟨h_zero_mean, ⟨h_var, h_sq_pos⟩, h_lin, ⟨h_quad, h_cubic, mul_ne_zero hg2 (ne_of_gt h_sq_pos)⟩⟩

/-! ### Section 88.5: Dual RF Conjugate Antenna Matching & DC Load Conductance Matching -/

/-- Kurokawa RF/THz conjugate impedance power-transfer factor `4 R_rad R_d / ((R_rad + R_d)² + (X_ant + X_d)²)`. -/
def m88_rfConjugateCouplingFactor (R_rad R_diode_rf X_ant X_diode_rf : F) : F :=
  ((4 : F) * (R_rad * R_diode_rf)) / (sq (R_rad + R_diode_rf) + sq (X_ant + X_diode_rf))

/-- Exact RF impedance-mismatch reflection loss identity `1 - η_rf`. -/
theorem m88_rf_conjugate_match_deficit_identity
    (R_rad R_diode_rf X_ant X_diode_rf : F)
    (hR_rad : (0 : F) < R_rad) (hR_d : (0 : F) < R_diode_rf) :
    (1 : F) - m88_rfConjugateCouplingFactor R_rad R_diode_rf X_ant X_diode_rf =
      (sq (R_rad - R_diode_rf) + sq (X_ant + X_diode_rf)) /
      (sq (R_rad + R_diode_rf) + sq (X_ant + X_diode_rf)) := by
  unfold m88_rfConjugateCouplingFactor
  have h_denom_pos : (0 : F) < sq (R_rad + R_diode_rf) + sq (X_ant + X_diode_rf) :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (ne_of_gt (add_pos hR_rad hR_d))) (sq_nonneg _)
  have h_denom_ne : sq (R_rad + R_diode_rf) + sq (X_ant + X_diode_rf) ≠ 0 := ne_of_gt h_denom_pos
  apply eq_of_mul_right_cancel h_denom_ne
  rw [sub_mul, one_mul, div_mul_cancel _ h_denom_ne, div_mul_cancel _ h_denom_ne,
      ← m88_am_gm_four_denominator R_rad R_diode_rf,
      add_assoc ((4 : F) * (R_rad * R_diode_rf)) (sq (R_rad - R_diode_rf)) (sq (X_ant + X_diode_rf)),
      add_comm ((4 : F) * (R_rad * R_diode_rf)) _, add_sub_cancel]

/-- Exact DC load-mismatch deficit identity `sq I_sc / (4 * g_1) - P_DC(G_load)`. -/
theorem m88_dc_load_match_deficit_identity
    (p : m88_MIMTunnelRectifierParams F) (T_ant T_rect G_load : F)
    (hg1 : (0 : F) < p.g_1) (hG : (0 : F) ≤ G_load) :
    let I_sc := m88_mimIsc p T_ant T_rect
    (sq I_sc / ((4 : F) * p.g_1)) - m88_mimLoadPower p T_ant T_rect G_load =
      (sq I_sc * sq (G_load - p.g_1)) / (((4 : F) * p.g_1) * sq (p.g_1 + G_load)) := by
  dsimp only
  unfold m88_mimLoadPower
  let I_sc := m88_mimIsc p T_ant T_rect
  have h4g_ne : (4 : F) * p.g_1 ≠ 0 := ne_of_gt (OrderedField.mul_pos four_pos hg1)
  have h_sum_ne : p.g_1 + G_load ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg hg1 hG)
  have h_sq_sum_ne : sq (p.g_1 + G_load) ≠ 0 := ne_of_gt (sq_pos_of_ne_zero h_sum_ne)
  have h_big_ne : ((4 : F) * p.g_1) * sq (p.g_1 + G_load) ≠ 0 := mul_ne_zero h4g_ne h_sq_sum_ne
  apply eq_of_mul_right_cancel h_big_ne
  rw [sub_mul, div_mul_cancel _ h_big_ne]
  have h_t1 :
      (sq I_sc / ((4 : F) * p.g_1)) * (((4 : F) * p.g_1) * sq (p.g_1 + G_load)) =
      sq I_sc * sq (p.g_1 + G_load) := by rw [← mul_assoc, div_mul_cancel _ h4g_ne]
  have h_t2 :
      (G_load * sq (I_sc / (p.g_1 + G_load))) * (((4 : F) * p.g_1) * sq (p.g_1 + G_load)) =
      sq I_sc * ((4 : F) * (p.g_1 * G_load)) := by
    rw [(m88_fraction_mul_sq_and_nonzero_laws (F := F)).2.2.2.1 I_sc h_sum_ne,
        mul_mul_mul_comm G_load (sq I_sc / sq (p.g_1 + G_load)) ((4 : F) * p.g_1) (sq (p.g_1 + G_load)),
        div_mul_cancel _ h_sq_sum_ne, mul_comm (G_load * ((4 : F) * p.g_1)) (sq I_sc),
        mul_comm G_load ((4 : F) * p.g_1), mul_assoc 4 p.g_1 G_load]
  have h_sq_symm : sq (p.g_1 - G_load) = sq (G_load - p.g_1) := by
    unfold sq; rw [← neg_sub G_load p.g_1, neg_mul_neg]
  rw [h_t1, h_t2, ← mul_sub, ← m88_am_gm_four_denominator p.g_1 G_load,
      h_sq_symm, add_comm ((4 : F) * (p.g_1 * G_load)) (sq (G_load - p.g_1)), add_sub_cancel]

/-- **Flagship Theorem 88.6 (`invented_m88_optimal_rectenna_dc_load_and_rf_conjugate_antenna_matching`)**:
    **Dual RF Conjugate Nano-Antenna Matching & DC Load Conductance Matching Theorem!**
    1. RF radiation resistance matching `R_rad = R_diode_rf` (with `X_ant + X_diode_rf = 0`) achieves
       `η_rf = 1` (`η_rf ≤ 1` always, and `η_rf < 1` whenever `R_rad ≠ R_diode_rf`), maximizing `Var_ant` transfer,
    2. DC load conductance matching `G_load = g_1` uniquely maximizes DC output power at
       `P_DC(g_1) = sq I_sc / (4 * g_1)` (`P_DC(G_load) < sq I_sc / (4 * g_1)` for all `G_load ≠ g_1`)! -/
theorem invented_m88_optimal_rectenna_dc_load_and_rf_conjugate_antenna_matching
    (p : m88_MIMTunnelRectifierParams F) {R_rad R_diode_rf X_ant X_diode_rf T_ant T_rect : F}
    (hR_rad : (0 : F) < R_rad) (hR_d : (0 : F) < R_diode_rf)
    (hg1 : (0 : F) < p.g_1) (h_isc_ne : m88_mimIsc p T_ant T_rect ≠ 0) :
    (m88_rfConjugateCouplingFactor R_rad R_diode_rf X_ant X_diode_rf ≤ 1 ∧
      m88_rfConjugateCouplingFactor R_rad R_rad X_ant (-X_ant) = 1 ∧
      (R_rad ≠ R_diode_rf → m88_rfConjugateCouplingFactor R_rad R_diode_rf X_ant X_diode_rf < 1)) ∧
    (m88_mimLoadPower p T_ant T_rect p.g_1 = sq (m88_mimIsc p T_ant T_rect) / ((4 : F) * p.g_1) ∧
      (∀ G_load : F, (0 : F) ≤ G_load →
        m88_mimLoadPower p T_ant T_rect G_load ≤ sq (m88_mimIsc p T_ant T_rect) / ((4 : F) * p.g_1)) ∧
      (∀ G_load : F, (0 : F) ≤ G_load → G_load ≠ p.g_1 →
        m88_mimLoadPower p T_ant T_rect G_load < sq (m88_mimIsc p T_ant T_rect) / ((4 : F) * p.g_1))) := by
  have mono := m88_nonneg_mul_and_div_mono (F := F)
  have h_rf_def := m88_rf_conjugate_match_deficit_identity R_rad R_diode_rf X_ant X_diode_rf hR_rad hR_d
  have h_rf_denom_pos : (0 : F) < sq (R_rad + R_diode_rf) + sq (X_ant + X_diode_rf) :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (ne_of_gt (add_pos hR_rad hR_d))) (sq_nonneg _)
  have h_rf_le : m88_rfConjugateCouplingFactor R_rad R_diode_rf X_ant X_diode_rf ≤ 1 := by
    apply hyst_sub_nonneg_iff.mp
    rw [h_rf_def]
    exact mono.2.2 (add_nonneg (sq_nonneg _) (sq_nonneg _)) h_rf_denom_pos
  have h_rf_eq1 : m88_rfConjugateCouplingFactor R_rad R_rad X_ant (-X_ant) = 1 := by
    have hd0 := m88_rf_conjugate_match_deficit_identity R_rad R_rad X_ant (-X_ant) hR_rad hR_rad
    unfold sq at hd0
    rw [sub_self, add_neg_cancel, mul_zero, add_zero, div_eq_mul_inv, zero_mul] at hd0
    exact (sub_eq_zero_iff.mp hd0).symm
  have h_rf_lt : R_rad ≠ R_diode_rf →
      m88_rfConjugateCouplingFactor R_rad R_diode_rf X_ant X_diode_rf < 1 := by
    intro hne
    apply lt_of_sub_pos
    rw [h_rf_def]
    have h_r_ne : R_rad - R_diode_rf ≠ 0 := fun hz => hne (sub_eq_zero_iff.mp hz)
    exact div_pos (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h_r_ne) (sq_nonneg _)) h_rf_denom_pos
  have h_dc_at_g1 :
      m88_mimLoadPower p T_ant T_rect p.g_1 = sq (m88_mimIsc p T_ant T_rect) / ((4 : F) * p.g_1) := by
    have hd := m88_dc_load_match_deficit_identity p T_ant T_rect p.g_1 hg1 (le_of_lt hg1)
    dsimp only at hd
    rw [sub_self, show sq (0 : F) = 0 from mul_zero 0, mul_zero, div_eq_mul_inv (0 : F) _, zero_mul] at hd
    exact (sub_eq_zero_iff.mp hd).symm
  have h_dc_le : ∀ G_load : F, (0 : F) ≤ G_load →
      m88_mimLoadPower p T_ant T_rect G_load ≤ sq (m88_mimIsc p T_ant T_rect) / ((4 : F) * p.g_1) := by
    intro G_load hG
    apply hyst_sub_nonneg_iff.mp
    rw [m88_dc_load_match_deficit_identity p T_ant T_rect G_load hg1 hG]
    exact mono.2.2 (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (OrderedField.mul_pos (OrderedField.mul_pos four_pos hg1)
        (sq_pos_of_ne_zero (ne_of_gt (add_pos_of_pos_of_nonneg hg1 hG))))
  have h_dc_lt : ∀ G_load : F, (0 : F) ≤ G_load → G_load ≠ p.g_1 →
      m88_mimLoadPower p T_ant T_rect G_load < sq (m88_mimIsc p T_ant T_rect) / ((4 : F) * p.g_1) := by
    intro G_load hG hne
    apply lt_of_sub_pos
    rw [m88_dc_load_match_deficit_identity p T_ant T_rect G_load hg1 hG]
    have h_diff_ne : G_load - p.g_1 ≠ 0 := fun hz => hne (sub_eq_zero_iff.mp hz)
    exact div_pos
      (OrderedField.mul_pos (sq_pos_of_ne_zero h_isc_ne) (sq_pos_of_ne_zero h_diff_ne))
      (OrderedField.mul_pos (OrderedField.mul_pos four_pos hg1)
        (sq_pos_of_ne_zero (ne_of_gt (add_pos_of_pos_of_nonneg hg1 hG))))
  exact ⟨⟨h_rf_le, h_rf_eq1, h_rf_lt⟩, ⟨h_dc_at_g1, h_dc_le, h_dc_lt⟩⟩

/-! ### Section 88.6: Two-Bath First Law, Clausius Positivity, & Exact Infrared Carnot Ceiling -/

/-- Two-bath heat-engine universe entropy production rate `ΔS_univ = Q_cold_sink / T_rect - Q_hot_rad / T_hot`. -/
def m88_twoBathHeatEngineEntropy (Q_hot_rad Q_cold_sink T_hot T_rect : F) : F :=
  Q_cold_sink / T_rect - Q_hot_rad / T_hot

/-- Reversible Carnot thermal-to-DC efficiency factor `η_Carnot = (T_hot - T_rect) / T_hot`. -/
def m88_carnotEfficiency (T_hot T_rect : F) : F := (T_hot - T_rect) / T_hot

/-- Exact Gouy–Stodola Exergy Identity under `Q_hot_rad = P_DC + Q_cold_sink`:
    `T_rect * (Q_cold_sink / T_rect - Q_hot_rad / T_hot) = Q_hot_rad * ((T_hot - T_rect) / T_hot) - P_DC`. -/
theorem m88_rectenna_gouy_stodola_exergy_identity
    {Q_hot_rad P_DC Q_cold_sink T_hot T_rect : F}
    (h_first : Q_hot_rad = P_DC + Q_cold_sink) (hTh : T_hot ≠ 0) (hTr : T_rect ≠ 0) :
    T_rect * (Q_cold_sink / T_rect - Q_hot_rad / T_hot) =
      Q_hot_rad * ((T_hot - T_rect) / T_hot) - P_DC := by
  have h_qc : Q_cold_sink = Q_hot_rad - P_DC := by
    rw [h_first, add_comm P_DC Q_cold_sink, add_sub_cancel]
  have h_carnot_split : (T_hot - T_rect) / T_hot = (1 : F) - T_rect / T_hot := by
    rw [(m88_fraction_add_sub_neg_laws T_hot T_rect T_hot).2.1, div_eq_mul_inv T_hot T_hot, mul_inv_cancel hTh]
  calc T_rect * (Q_cold_sink / T_rect - Q_hot_rad / T_hot)
    _ = T_rect * (Q_cold_sink / T_rect) - T_rect * (Q_hot_rad / T_hot) := mul_sub _ _ _
    _ = (Q_hot_rad - P_DC) - Q_hot_rad * (T_rect / T_hot) := by
        rw [mul_div_cancel_left Q_cold_sink hTr, h_qc,
            div_eq_mul_inv Q_hot_rad T_hot, div_eq_mul_inv T_rect T_hot,
            ← mul_assoc T_rect Q_hot_rad (inv T_hot), mul_comm T_rect Q_hot_rad,
            mul_assoc Q_hot_rad T_rect (inv T_hot)]
    _ = (Q_hot_rad - Q_hot_rad * (T_rect / T_hot)) - P_DC := by
        rw [sub_eq_add_neg Q_hot_rad P_DC, sub_eq_add_neg _ (Q_hot_rad * (T_rect / T_hot)),
            add_assoc Q_hot_rad (-P_DC) _, add_comm (-P_DC) _, ← add_assoc,
            ← sub_eq_add_neg, ← sub_eq_add_neg]
    _ = Q_hot_rad * ((T_hot - T_rect) / T_hot) - P_DC := by
        rw [h_carnot_split, mul_sub Q_hot_rad 1 (T_rect / T_hot), mul_one]

/-- **Flagship Theorem 88.7 (`invented_m88_rectenna_two_bath_first_law_and_carnot_clausius_compliance`)**:
    **Exact Two-Bath Rectenna First-Law Conservation, Clausius Entropy Positivity, & Carnot Ceiling!**
    From antenna radiative split `Q_hot_rad = Q_coupled + Q_rad_loss`, junction split
    `Q_coupled = P_DC + Q_diode_joule`, cold-sink total `Q_cold_sink = Q_diode_joule + Q_rad_loss`,
    and non-negative exergy dissipation `0 ≤ Q_hot_rad * ((T_hot - T_rect) / T_hot) - P_DC` (`0 < T_rect < T_hot`):
    1. Exact Two-Bath First Law: `Q_hot_rad = P_DC + Q_cold_sink`,
    2. Clausius Second-Law Positivity: `0 ≤ Q_cold_sink / T_rect - Q_hot_rad / T_hot` (strictly `> 0` below Carnot),
    3. Exact Infrared Rectenna Carnot Ceiling: `P_DC ≤ Q_hot_rad * ((T_hot - T_rect) / T_hot)`! -/
theorem invented_m88_rectenna_two_bath_first_law_and_carnot_clausius_compliance
    {Q_hot_rad Q_coupled Q_rad_loss P_DC Q_diode_joule Q_cold_sink T_hot T_rect : F}
    (hTrect : (0 : F) < T_rect) (h_lt : T_rect < T_hot)
    (h_ant_split : Q_hot_rad = Q_coupled + Q_rad_loss)
    (h_junc_split : Q_coupled = P_DC + Q_diode_joule)
    (h_sink_sum : Q_cold_sink = Q_diode_joule + Q_rad_loss)
    (h_exergy_diss : (0 : F) ≤ Q_hot_rad * ((T_hot - T_rect) / T_hot) - P_DC) :
    Q_hot_rad = P_DC + Q_cold_sink ∧
    (0 : F) ≤ Q_cold_sink / T_rect - Q_hot_rad / T_hot ∧
    P_DC ≤ Q_hot_rad * ((T_hot - T_rect) / T_hot) ∧
    ((0 : F) < Q_hot_rad * ((T_hot - T_rect) / T_hot) - P_DC →
      (0 : F) < Q_cold_sink / T_rect - Q_hot_rad / T_hot ∧
      P_DC < Q_hot_rad * ((T_hot - T_rect) / T_hot)) := by
  have hThot : (0 : F) < T_hot := OrderedField.lt_trans hTrect h_lt
  have h_first : Q_hot_rad = P_DC + Q_cold_sink := by
    rw [h_ant_split, h_junc_split, h_sink_sum, add_assoc]
  have h_gs := m88_rectenna_gouy_stodola_exergy_identity h_first (ne_of_gt hThot) (ne_of_gt hTrect)
  have h_ds_eq :
      Q_cold_sink / T_rect - Q_hot_rad / T_hot =
      (Q_hot_rad * ((T_hot - T_rect) / T_hot) - P_DC) / T_rect :=
    (eq_div_iff_mul_eq (ne_of_gt hTrect)).mpr h_gs
  have h_clausius : (0 : F) ≤ Q_cold_sink / T_rect - Q_hot_rad / T_hot := by
    rw [h_ds_eq]
    exact (m88_nonneg_mul_and_div_mono (F := F)).2.2 h_exergy_diss hTrect
  refine ⟨h_first, h_clausius, hyst_sub_nonneg_iff.mp h_exergy_diss, ?_⟩
  intro h_strict
  rw [h_ds_eq]
  exact ⟨div_pos h_strict hTrect, lt_of_sub_pos h_strict⟩

/-! ### Section 88.7: Terahertz `RC` Parasitic Capacitance Roll-Off & Nano-Tip Junction Scaling -/

/-- Two-component harmonic THz/IR AC phasor `(re, im)` over `OrderedField F`. -/
structure m88_Phasor (F : Type u) where
  re : F
  im : F

/-- Squared phasor amplitude `|V|² = V.re² + V.im²`. -/
def m88_phasorNormSq (z : m88_Phasor F) : F := sq z.re + sq z.im

/-- High-frequency KVL source phasor `V_s = V_j + R_s * (j w C_j V_j)`. -/
def m88_rcSourcePhasor (V_j : m88_Phasor F) (w R_s C_j : F) : m88_Phasor F :=
  { re := V_j.re - (w * R_s * C_j) * V_j.im
    im := V_j.im + (w * R_s * C_j) * V_j.re }

/-- Exact high-frequency THz capacitive voltage-squared division factor `1 / (1 + (w R_s C_j)²)`. -/
def m88_rcVoltageDivisionFactor (w R_s C_j : F) : F := (1 : F) / ((1 : F) + sq (w * R_s * C_j))

/-- Brahmagupta–Fibonacci phasor KVL norm identity `|V_s|² = (1 + sq (w * R_s * C_j)) * |V_j|²`. -/
theorem m88_rc_phasor_kvl_norm_identity (V_j : m88_Phasor F) (w R_s C_j : F) :
    m88_phasorNormSq (m88_rcSourcePhasor V_j w R_s C_j) =
      ((1 : F) + sq (w * R_s * C_j)) * m88_phasorNormSq V_j := by
  unfold m88_phasorNormSq m88_rcSourcePhasor
  dsimp only
  let x := w * R_s * C_j
  let p := V_j.re
  let q := V_j.im
  have h_sq_sub : ∀ a b : F, sq (a - b) = (sq a - a * b) + (sq b - a * b) := by
    intro a b
    unfold sq
    calc (a - b) * (a - b)
      _ = (a * a - b * a) - (a * b - b * b) := by rw [mul_sub, sub_mul, sub_mul]
      _ = (a * a - a * b) + (b * b - a * b) := by rw [mul_comm b a, sub_eq_add_neg, neg_sub]
  have h_sq_add : ∀ c d : F, sq (c + d) = (c * d + sq c) + (c * d + sq d) := by
    intro c d
    unfold sq
    calc (c + d) * (c + d)
      _ = (c * c + d * c) + (c * d + d * d) := by rw [mul_add, add_mul, add_mul]
      _ = (c * d + c * c) + (c * d + d * d) := by rw [mul_comm d c, add_comm (c * c) (c * d)]
  have h_cross : q * (x * p) = p * (x * q) :=
    calc q * (x * p)
      _ = (x * q) * p := by rw [← mul_assoc q x p, mul_comm q x]
      _ = p * (x * q) := mul_comm (x * q) p
  have h_cancel : ∀ A B k : F, (A - k) + (k + B) = A + B := by
    intro A B k; rw [← add_assoc (A - k) k B, sub_add_cancel]
  have h_sq_prod : ∀ s t : F, sq (s * t) = sq s * sq t := fun s t => mul_mul_mul_comm s t s t
  calc sq (p - x * q) + sq (q + x * p)
    _ = ((sq p - p * (x * q)) + (p * (x * q) + sq q)) +
        ((sq (x * q) - p * (x * q)) + (p * (x * q) + sq (x * p))) := by
        rw [h_sq_sub p (x * q), h_sq_add q (x * p), h_cross, add_add_add_comm]
    _ = (sq p + sq q) + (sq (x * q) + sq (x * p)) := by
        rw [h_cancel (sq p) (sq q) (p * (x * q)), h_cancel (sq (x * q)) (sq (x * p)) (p * (x * q))]
    _ = ((1 : F) + sq x) * (sq p + sq q) := by
        rw [add_mul 1 (sq x) (sq p + sq q), one_mul, h_sq_prod x q, h_sq_prod x p,
            add_comm (sq x * sq q) (sq x * sq p), ← mul_add (sq x) (sq p) (sq q)]

/-- **Flagship Theorem 88.8 (`invented_m88_rc_cutoff_terahertz_parasitic_capacitance_rolloff_law`)**:
    **Terahertz `RC` Parasitic Capacitance Roll-Off & Sub-Femtofarad Nano-Tip Unlocking Law!**
    For `C_j > 0`, `R_s > 0`, `w > 0`: high-frequency voltage-squared division equals
    `|V_j|² / |V_s|² = 1 / (1 + sq (w * R_s * C_j)) ∈ (0, 1)`, hits `1 / 2` at `-3 dB` cutoff
    `w_c = 1 / (R_s * C_j)`, and shrinking to sub-femtofarad nano-tips `0 < C_nano < C_macro` strictly
    increases coupled THz barrier voltage `1 / (1 + sq (w * R_s * C_macro)) < 1 / (1 + sq (w * R_s * C_nano))`! -/
theorem invented_m88_rc_cutoff_terahertz_parasitic_capacitance_rolloff_law
    (V_j : m88_Phasor F) {w R_s C_j C_nano C_macro : F}
    (hw : (0 : F) < w) (hRs : (0 : F) < R_s) (hCj : (0 : F) < C_j)
    (hVj : (0 : F) < m88_phasorNormSq V_j) (hCnano : (0 : F) < C_nano) (h_shrink : C_nano < C_macro) :
    let V_s := m88_rcSourcePhasor V_j w R_s C_j
    let w_c := (1 : F) / (R_s * C_j)
    m88_phasorNormSq V_j / m88_phasorNormSq V_s = (1 : F) / ((1 : F) + sq (w * R_s * C_j)) ∧
    ((0 : F) < (1 : F) / ((1 : F) + sq (w * R_s * C_j)) ∧
      (1 : F) / ((1 : F) + sq (w * R_s * C_j)) < 1) ∧
    (1 : F) / ((1 : F) + sq (w_c * R_s * C_j)) = (1 : F) / 2 ∧
    (1 : F) / ((1 : F) + sq (w * R_s * C_macro)) < (1 : F) / ((1 : F) + sq (w * R_s * C_nano)) := by
  dsimp only
  have h_kvl := m88_rc_phasor_kvl_norm_identity V_j w R_s C_j
  have h_wrc_pos : (0 : F) < w * R_s * C_j := OrderedField.mul_pos (OrderedField.mul_pos hw hRs) hCj
  have h_den_pos : (0 : F) < (1 : F) + sq (w * R_s * C_j) :=
    add_pos OrderedField.zero_lt_one (sq_pos_of_ne_zero (ne_of_gt h_wrc_pos))
  have h_vs_pos : (0 : F) < m88_phasorNormSq (m88_rcSourcePhasor V_j w R_s C_j) := by
    rw [h_kvl]; exact OrderedField.mul_pos h_den_pos hVj
  have h_ratio :
      m88_phasorNormSq V_j / m88_phasorNormSq (m88_rcSourcePhasor V_j w R_s C_j) =
      (1 : F) / ((1 : F) + sq (w * R_s * C_j)) := by
    apply (m88_fraction_cross_mul_eq (ne_of_gt h_vs_pos) (ne_of_gt h_den_pos)).mpr
    rw [one_mul, h_kvl, mul_comm (m88_phasorNormSq V_j) _]
  have h_div_lt1 : (1 : F) / ((1 : F) + sq (w * R_s * C_j)) < 1 := by
    have h1_lt : (1 : F) < (1 : F) + sq (w * R_s * C_j) := by
      have h0 := OrderedField.add_lt_add_left (sq_pos_of_ne_zero (ne_of_gt h_wrc_pos)) (1 : F)
      rw [add_zero] at h0; exact h0
    have hm := mul_lt_mul_of_pos_right h1_lt (inv_pos h_den_pos)
    rw [mul_inv_cancel (ne_of_gt h_den_pos), ← div_eq_mul_inv] at hm
    exact hm
  have h_3db : (1 : F) / ((1 : F) + sq (((1 : F) / (R_s * C_j)) * R_s * C_j)) = (1 : F) / 2 := by
    have h_rc_ne : R_s * C_j ≠ 0 := ne_of_gt (OrderedField.mul_pos hRs hCj)
    have h_prod1 : ((1 : F) / (R_s * C_j)) * R_s * C_j = 1 := by rw [mul_assoc, div_mul_cancel 1 h_rc_ne]
    rw [h_prod1]; unfold sq; rw [mul_one]; rfl
  have h_nano_boost :
      (1 : F) / ((1 : F) + sq (w * R_s * C_macro)) < (1 : F) / ((1 : F) + sq (w * R_s * C_nano)) := by
    have hCmacro : (0 : F) < C_macro := OrderedField.lt_trans hCnano h_shrink
    have h_wrs : (0 : F) < w * R_s := OrderedField.mul_pos hw hRs
    have h_x_nano_pos : (0 : F) < w * R_s * C_nano := OrderedField.mul_pos h_wrs hCnano
    have h_x_macro_pos : (0 : F) < w * R_s * C_macro := OrderedField.mul_pos h_wrs hCmacro
    have h_x_lt : w * R_s * C_nano < w * R_s * C_macro := mul_lt_mul_of_pos_left h_shrink h_wrs
    have h_sq_lt : sq (w * R_s * C_nano) < sq (w * R_s * C_macro) :=
      OrderedField.lt_trans (mul_lt_mul_of_pos_right h_x_lt h_x_nano_pos)
        (mul_lt_mul_of_pos_left h_x_lt h_x_macro_pos)
    have hd_nano : (0 : F) < (1 : F) + sq (w * R_s * C_nano) :=
      add_pos OrderedField.zero_lt_one (sq_pos_of_ne_zero (ne_of_gt h_x_nano_pos))
    have hd_macro : (0 : F) < (1 : F) + sq (w * R_s * C_macro) :=
      add_pos OrderedField.zero_lt_one (sq_pos_of_ne_zero (ne_of_gt h_x_macro_pos))
    apply (m88_fraction_cross_mul_lt hd_macro hd_nano).mpr
    rw [one_mul, one_mul]
    exact OrderedField.add_lt_add_left h_sq_lt (1 : F)
  exact ⟨h_ratio, ⟨div_pos OrderedField.zero_lt_one h_den_pos, h_div_lt1⟩, h_3db, h_nano_boost⟩

/-! ### Section 88.8: Double-Insulator `MIIM` Resonant Step-Barrier Asymmetry Enhancement -/

/-- Cascaded double-insulator `MIIM` resonant step-barrier parameters comparing `MIM` vs. `MIIM`. -/
structure m88_MIIMStepBarrierParams (F : Type u) where
  g_1_mim        : F
  beta_mim       : F
  tau_step       : F
  delta_beta_res : F
  g_3_miim       : F

/-- Effective zero-bias differential conductance of the cascaded `MIIM` step barrier. -/
def m88_miimConductance (q : m88_MIIMStepBarrierParams F) : F := q.tau_step * q.g_1_mim

/-- Effective second-order barrier asymmetry curvature of the cascaded `MIIM` step barrier. -/
def m88_miimAsymmetry (q : m88_MIIMStepBarrierParams F) : F := q.tau_step * q.beta_mim + q.delta_beta_res

/-- Complete-the-square global isothermal passivity of a cubic-stabilized asymmetric tunnel diode:
    `sq beta < 4 * (g_1 * g_3)` (`g_1 > 0, g_3 > 0`) implies `0 < v * i_cubic(v)` for all `v ≠ 0`! -/
theorem m88_miim_cubic_stabilized_global_passivity
    {g_1 beta g_3 v : F}
    (hg3 : (0 : F) < g_3)
    (h_disc : sq beta < (4 : F) * (g_1 * g_3)) (hv : v ≠ 0) :
    (0 : F) < v * (g_1 * v + beta * sq v + g_3 * (v * sq v)) := by
  have h_factor :
      v * (g_1 * v + beta * sq v + g_3 * (v * sq v)) = sq v * (g_1 + beta * v + g_3 * sq v) := by
    apply Eq.symm
    unfold sq
    have hf1 : (v * v) * g_1 = v * (g_1 * v) := by rw [mul_assoc v v g_1, mul_comm v g_1]
    have hf2 : (v * v) * (beta * v) = v * (beta * (v * v)) := by
      rw [mul_assoc v v (beta * v), ← mul_assoc v beta v, mul_comm v beta, mul_assoc beta v v]
    have hf3 : (v * v) * (g_3 * (v * v)) = v * (g_3 * (v * (v * v))) := by
      rw [mul_assoc v v (g_3 * (v * v)), ← mul_assoc v g_3 (v * v), mul_comm v g_3, mul_assoc g_3 v (v * v)]
    calc (v * v) * (g_1 + beta * v + g_3 * (v * v))
      _ = (v * (g_1 * v) + v * (beta * (v * v))) + v * (g_3 * (v * (v * v))) := by
          rw [mul_add, mul_add, hf1, hf2, hf3]
      _ = v * (g_1 * v + beta * (v * v) + g_3 * (v * (v * v))) := by
          rw [← mul_add v (g_1 * v) (beta * (v * v)),
              ← mul_add v (g_1 * v + beta * (v * v)) (g_3 * (v * (v * v)))]
  have h_csq :
      ((4 : F) * g_3) * (g_1 + beta * v + g_3 * sq v) =
      ((4 : F) * (g_1 * g_3) - sq beta) + sq ((2 : F) * (g_3 * v) + beta) := by
    have h_exp :
        sq ((2 : F) * (g_3 * v) + beta) =
        (((4 : F) * g_3) * (g_3 * sq v) + ((4 : F) * g_3) * (beta * v)) + sq beta := by
      unfold sq
      have h22 := (m88_two_mul_and_four_laws g_3).2.1
      have h_t1 : ((2 : F) * (g_3 * v)) * ((2 : F) * (g_3 * v)) = ((4 : F) * g_3) * (g_3 * (v * v)) := by
        rw [mul_mul_mul_comm 2 (g_3 * v) 2 (g_3 * v), h22,
            mul_mul_mul_comm g_3 v g_3 v, ← mul_assoc 4 (g_3 * g_3) (v * v),
            ← mul_assoc 4 g_3 g_3, mul_assoc (4 * g_3) g_3 (v * v)]
      have h_t2 : ((2 : F) * (g_3 * v)) * beta + beta * ((2 : F) * (g_3 * v)) =
          ((4 : F) * g_3) * (beta * v) := by
        rw [mul_comm beta ((2 : F) * (g_3 * v)),
            ← (m88_two_mul_and_four_laws (((2 : F) * (g_3 * v)) * beta)).1,
            ← mul_assoc 2 ((2 : F) * (g_3 * v)) beta, ← mul_assoc 2 2 (g_3 * v), h22,
            ← mul_assoc 4 g_3 v, mul_assoc (4 * g_3) v beta, mul_comm v beta]
      calc ((2 : F) * (g_3 * v) + beta) * ((2 : F) * (g_3 * v) + beta)
        _ = ((2 : F) * (g_3 * v)) * ((2 : F) * (g_3 * v)) +
            ((((2 : F) * (g_3 * v)) * beta + beta * ((2 : F) * (g_3 * v))) + beta * beta) := by
            rw [add_mul ((2 : F) * (g_3 * v)) beta _, mul_add, mul_add,
                add_assoc (((2 : F) * (g_3 * v)) * ((2 : F) * (g_3 * v))),
                ← add_assoc (((2 : F) * (g_3 * v)) * beta)]
        _ = (((4 : F) * g_3) * (g_3 * (v * v)) + ((4 : F) * g_3) * (beta * v)) + beta * beta := by
            rw [h_t1, h_t2, ← add_assoc]
    rw [h_exp, add_comm (((4 : F) * g_3) * (g_3 * sq v) + ((4 : F) * g_3) * (beta * v)) (sq beta),
        ← add_assoc ((4 : F) * (g_1 * g_3) - sq beta) (sq beta) _, sub_add_cancel,
        mul_comm g_1 g_3, ← mul_assoc 4 g_3 g_1,
        mul_add ((4 : F) * g_3) (g_1 + beta * v) (g_3 * sq v),
        mul_add ((4 : F) * g_3) g_1 (beta * v),
        add_assoc (((4 : F) * g_3) * g_1) (((4 : F) * g_3) * (beta * v)) (((4 : F) * g_3) * (g_3 * sq v)),
        add_comm (((4 : F) * g_3) * (g_3 * sq v)) (((4 : F) * g_3) * (beta * v)), ← add_assoc]
  have h4g3_pos : (0 : F) < (4 : F) * g_3 := OrderedField.mul_pos four_pos hg3
  have h_rhs_pos : (0 : F) < ((4 : F) * g_3) * (g_1 + beta * v + g_3 * sq v) := by
    rw [h_csq]; exact add_pos_of_pos_of_nonneg (sub_pos_of_lt h_disc) (sq_nonneg _)
  have h_quad_pos : (0 : F) < g_1 + beta * v + g_3 * sq v := by
    have hm := OrderedField.mul_pos (inv_pos h4g3_pos) h_rhs_pos
    rw [← mul_assoc, inv_mul_cancel (ne_of_gt h4g3_pos), one_mul] at hm; exact hm
  rw [h_factor]
  exact OrderedField.mul_pos (sq_pos_of_ne_zero hv) h_quad_pos

/-- **Flagship Theorem 88.9 (`invented_m88_double_insulator_miim_resonant_asymmetry_enhancement`)**:
    **Double-Insulator `MIIM` Resonant Step-Barrier Asymmetry Enhancement & Passive Stability!**
    Cascaded `MIIM` resonant step barriers strictly boost curvature responsiveness
    `beta_miim / g_1_miim = beta_mim / g_1_mim + delta_beta_res / (tau_step * g_1_mim) > beta_mim / g_1_mim`
    and two-temperature open-circuit voltage `V_oc_miim > V_oc_mim` while preserving passive zero-bias
    isothermal stability (`i_miim(0) = 0`, `g_1_miim > 0`, and `0 < v * i_miim(v)` for all `v ≠ 0`)! -/
theorem invented_m88_double_insulator_miim_resonant_asymmetry_enhancement
    (q : m88_MIIMStepBarrierParams F) {alpha_N T_hot T_rect : F}
    (hg1 : (0 : F) < q.g_1_mim)
    (htau : (0 : F) < q.tau_step) (hres : (0 : F) < q.delta_beta_res) (hg3 : (0 : F) < q.g_3_miim)
    (h_disc : sq (m88_miimAsymmetry q) < (4 : F) * (m88_miimConductance q * q.g_3_miim))
    (halpha : (0 : F) < alpha_N) (h_hot : T_rect < T_hot) :
    let p_mim : m88_MIMTunnelRectifierParams F :=
      { g_1 := q.g_1_mim, beta_asym := q.beta_mim, alpha_N := alpha_N }
    let p_miim : m88_MIMTunnelRectifierParams F :=
      { g_1 := m88_miimConductance q, beta_asym := m88_miimAsymmetry q, alpha_N := alpha_N }
    let i_miim_iso := fun v : F =>
      m88_cubicTunnelCurrent (m88_miimConductance q) (m88_miimAsymmetry q) q.g_3_miim v
    (m88_miimAsymmetry q / m88_miimConductance q =
      (q.beta_mim / q.g_1_mim) + (q.delta_beta_res / (q.tau_step * q.g_1_mim)) ∧
      q.beta_mim / q.g_1_mim < m88_miimAsymmetry q / m88_miimConductance q) ∧
    m88_mimVoc p_mim T_hot T_rect < m88_mimVoc p_miim T_hot T_rect ∧
    (i_miim_iso 0 = 0 ∧ (0 : F) < m88_miimConductance q ∧ ∀ v : F, v ≠ 0 → (0 : F) < v * i_miim_iso v) := by
  dsimp only
  have hg1_miim_pos : (0 : F) < m88_miimConductance q := OrderedField.mul_pos htau hg1
  have h_scale_cancel : (q.tau_step * q.beta_mim) / (q.tau_step * q.g_1_mim) = q.beta_mim / q.g_1_mim := by
    have htau_g1_pos : (0 : F) < q.tau_step * q.g_1_mim := hg1_miim_pos
    apply (m88_fraction_cross_mul_eq (ne_of_gt htau_g1_pos) (ne_of_gt hg1)).mpr
    rw [mul_assoc q.tau_step q.beta_mim q.g_1_mim, ← mul_assoc q.tau_step q.beta_mim q.g_1_mim,
        mul_comm q.tau_step q.beta_mim, mul_assoc q.beta_mim q.tau_step q.g_1_mim]
  have h_resp_eq :
      m88_miimAsymmetry q / m88_miimConductance q =
      (q.beta_mim / q.g_1_mim) + (q.delta_beta_res / (q.tau_step * q.g_1_mim)) := by
    unfold m88_miimAsymmetry m88_miimConductance
    rw [(m88_fraction_add_sub_neg_laws (q.tau_step * q.beta_mim) q.delta_beta_res (q.tau_step * q.g_1_mim)).1,
        h_scale_cancel]
  have h_resp_lt : q.beta_mim / q.g_1_mim < m88_miimAsymmetry q / m88_miimConductance q := by
    apply lt_of_sub_pos
    rw [h_resp_eq, add_comm (q.beta_mim / q.g_1_mim) _, add_sub_cancel]
    exact div_pos hres hg1_miim_pos
  have h_voc_form : ∀ (b g : F),
      (b * alpha_N * (T_hot - T_rect)) / g = (b / g) * (alpha_N * (T_hot - T_rect)) := by
    intro b g
    rw [div_eq_mul_inv (b * alpha_N * (T_hot - T_rect)) g, div_eq_mul_inv b g,
        mul_assoc b alpha_N (T_hot - T_rect), mul_assoc b (alpha_N * (T_hot - T_rect)) (inv g),
        mul_comm (alpha_N * (T_hot - T_rect)) (inv g), ← mul_assoc b (inv g) (alpha_N * (T_hot - T_rect))]
  have h_voc_lt :
      m88_mimVoc { g_1 := q.g_1_mim, beta_asym := q.beta_mim, alpha_N := alpha_N } T_hot T_rect <
      m88_mimVoc { g_1 := m88_miimConductance q, beta_asym := m88_miimAsymmetry q, alpha_N := alpha_N }
        T_hot T_rect := by
    unfold m88_mimVoc m88_mimIsc
    dsimp only
    rw [h_voc_form q.beta_mim q.g_1_mim, h_voc_form (m88_miimAsymmetry q) (m88_miimConductance q)]
    exact mul_lt_mul_of_pos_right h_resp_lt (OrderedField.mul_pos halpha (sub_pos_of_lt h_hot))
  have hi0 : m88_cubicTunnelCurrent (m88_miimConductance q) (m88_miimAsymmetry q) q.g_3_miim 0 = 0 := by
    unfold m88_cubicTunnelCurrent sq
    rw [mul_zero (0 : F), mul_zero (0 : F), mul_zero (m88_miimConductance q),
        mul_zero (m88_miimAsymmetry q), mul_zero q.g_3_miim, add_zero, add_zero]
  refine ⟨⟨h_resp_eq, h_resp_lt⟩, h_voc_lt, ⟨hi0, hg1_miim_pos, ?_⟩⟩
  intro v hv
  exact m88_miim_cubic_stabilized_global_passivity hg3 h_disc hv

/-! ### Section 88.9: Phased Rectenna Array DC-Combining vs. Coherent RF-Combining on Incoherent Heat -/

/-- Spatially incoherent blackbody covariance matrix `Cov(j, k) = if j = k then Var_1 else 0`. -/
def m88_incoherentSpatialCov {N : Nat} (Var_1 : F) (j k : Fin N) : F :=
  if j = k then Var_1 else 0

/-- Spatially coherent plane-wave covariance matrix `Cov_coh(j, k) = Var_1`. -/
def m88_coherentSpatialCov {N : Nat} (Var_1 : F) (_j _k : Fin N) : F := Var_1

/-- Mean-square RF voltage variance out of a passive `N`-to-`1` RF combiner with weights `w`. -/
def m88_rfCombinedVariance {N : Nat} (w : Fin N → F) (Cov : Fin N → Fin N → F) : F :=
  finSum N (fun j => finSum N (fun k => w j * (w k * Cov j k)))

/-- Kronecker spatial-incoherence collapse: all `j ≠ k` cross-terms cancel, leaving `(∑_j sq (w j)) * Var_1`. -/
theorem m88_incoherent_rf_combiner_kronecker_collapse
    {N : Nat} (w : Fin N → F) (Var_1 : F) :
    m88_rfCombinedVariance w (m88_incoherentSpatialCov Var_1) =
      finSum N (fun j => sq (w j)) * Var_1 := by
  unfold m88_rfCombinedVariance m88_incoherentSpatialCov
  have h_inner : ∀ j : Fin N,
      finSum N (fun k => w j * (w k * (if j = k then Var_1 else 0))) = sq (w j) * Var_1 := by
    intro j
    calc finSum N (fun k => w j * (w k * (if j = k then Var_1 else 0)))
      _ = finSum N (fun k => if j = k then (w j * (w k * Var_1)) else 0) := by
          apply finSum_congr
          intro k
          rw [mul_ite_zero (j = k) (w k) Var_1, mul_ite_zero (j = k) (w j) (w k * Var_1)]
      _ = w j * (w j * Var_1) := finSum_ite_eq N j (fun k => w j * (w k * Var_1))
      _ = sq (w j) * Var_1 := (mul_assoc (w j) (w j) Var_1).symm
  calc finSum N (fun j => finSum N (fun k => w j * (w k * (if j = k then Var_1 else 0))))
    _ = finSum N (fun j => Var_1 * sq (w j)) :=
        finSum_congr (fun j => (h_inner j).trans (mul_comm (sq (w j)) Var_1))
    _ = finSum N (fun j => sq (w j)) * Var_1 := by
        rw [← mul_finSum N Var_1 (fun j => sq (w j)), mul_comm Var_1 _]

/-- Constant finite-sum scaling law `finSum N (fun _ => c) = m88_natCast N * c`. -/
private theorem m88_finSum_const (N : Nat) (c : F) :
    finSum N (fun _ => c) = m88_natCast N * c := by
  induction N with
  | zero => exact (zero_mul c).symm
  | succ n ih =>
    show finSum n (fun _ => c) + c = (m88_natCast n + 1) * c
    rw [ih, add_mul, one_mul]

/-- **Flagship Theorem 88.10 (`invented_m88_phased_rectenna_dc_combining_vs_rf_combining_incoherent_heat`)**:
    **Why Per-Element DC-Combining Strictly Beats Coherent RF-Combining on Incoherent Blackbody Heat!**
    Across `N = n + 2 ≥ 2` sub-apertures on incoherent blackbody radiation (`Cov = Var_1 δ_{jk}`):
    any lossless `N`-to-`1` RF combiner (`∑_j sq (w_j) = 1`) delivers only single-mode variance `Var_1`
    (harvesting `P_1`, vs. `sq (∑_j w_j) * Var_1` on coherent waves), whereas per-element DC-combining
    sums positive rectified energies constructively to `N * P_1 > P_1` (excess `(N - 1) * P_1 > 0`)! -/
theorem invented_m88_phased_rectenna_dc_combining_vs_rf_combining_incoherent_heat
    (n : Nat) (w : Fin (n + 2) → F) {Var_1 P_1 : F}
    (h_lossless_rf : finSum (n + 2) (fun j => sq (w j)) = 1) (hP1 : (0 : F) < P_1) :
    m88_rfCombinedVariance w (m88_incoherentSpatialCov Var_1) = Var_1 ∧
    m88_rfCombinedVariance w (m88_coherentSpatialCov Var_1) = sq (finSum (n + 2) w) * Var_1 ∧
    finSum (n + 2) (fun _ => P_1) = m88_natCast (n + 2) * P_1 ∧
    finSum (n + 2) (fun _ => P_1) - P_1 = m88_natCast (n + 1) * P_1 ∧
    P_1 < finSum (n + 2) (fun _ => P_1) := by
  let N := n + 2
  have h_incoh : m88_rfCombinedVariance w (m88_incoherentSpatialCov Var_1) = Var_1 := by
    rw [m88_incoherent_rf_combiner_kronecker_collapse, h_lossless_rf, one_mul]
  have h_coh : m88_rfCombinedVariance w (m88_coherentSpatialCov Var_1) = sq (finSum N w) * Var_1 := by
    unfold m88_rfCombinedVariance m88_coherentSpatialCov sq
    have h_in : ∀ j : Fin N, finSum N (fun k => w j * (w k * Var_1)) = (Var_1 * finSum N w) * w j := by
      intro j
      rw [mul_comm (Var_1 * finSum N w) (w j), ← mul_finSum N (w j), mul_finSum N Var_1 w]
      exact congrArg (fun z => w j * z) (finSum_congr (fun k => mul_comm (w k) Var_1))
    calc finSum N (fun j => finSum N (fun k => w j * (w k * Var_1)))
      _ = (Var_1 * finSum N w) * finSum N w :=
          (finSum_congr h_in).trans (mul_finSum N (Var_1 * finSum N w) w).symm
      _ = (finSum N w * finSum N w) * Var_1 := by
          rw [mul_assoc Var_1 (finSum N w) (finSum N w), mul_comm Var_1 _]
  have h_dc_sum : finSum (n + 2) (fun _ => P_1) = m88_natCast (n + 2) * P_1 := m88_finSum_const (n + 2) P_1
  have h_excess : finSum (n + 2) (fun _ => P_1) - P_1 = m88_natCast (n + 1) * P_1 := by
    rw [h_dc_sum]
    show (m88_natCast (n + 1) + 1) * P_1 - P_1 = m88_natCast (n + 1) * P_1
    rw [add_mul, one_mul, add_sub_cancel]
  have h_strict : P_1 < finSum (n + 2) (fun _ => P_1) := by
    apply lt_of_sub_pos
    rw [h_excess]
    exact OrderedField.mul_pos ((m88_natCast_ring_and_order_laws (F := F)).2.2.2 (n + 1) (Nat.zero_lt_succ n)) hP1
  exact ⟨h_incoh, h_coh, h_dc_sum, h_excess, h_strict⟩

/-! ### Section 88.10: Multi-Cycle Waste-Heat Rectenna Energy Harvest Trajectory -/

/-- Strict positivity and monotonicity helpers for `cumTrajectorySum` over `K` harvest cycles. -/
theorem m88_cumTrajectorySum_pos_and_mono_laws :
    (∀ (K : Nat) (dE : Nat → F), (∀ k : Nat, (0 : F) < dE k) → (0 : F) ≤ cumTrajectorySum dE K) ∧
    (∀ (k : Nat) (dE : Nat → F), (∀ i : Nat, (0 : F) < dE i) → (0 : F) < cumTrajectorySum dE (k + 1)) ∧
    (∀ (K : Nat) (f g : Nat → F), (∀ k : Nat, f k ≤ g k) → cumTrajectorySum f K ≤ cumTrajectorySum g K) := by
  have h_nn : ∀ (K : Nat) (dE : Nat → F), (∀ k : Nat, (0 : F) < dE k) → (0 : F) ≤ cumTrajectorySum dE K := by
    intro K dE hpos
    induction K with
    | zero => exact le_refl 0
    | succ k ih => exact add_nonneg ih (le_of_lt (hpos k))
  have h_pos : ∀ (k : Nat) (dE : Nat → F), (∀ i : Nat, (0 : F) < dE i) → (0 : F) < cumTrajectorySum dE (k + 1) :=
    fun k dE hpos => add_pos_of_nonneg_of_pos (h_nn k dE hpos) (hpos k)
  have h_mono : ∀ (K : Nat) (f g : Nat → F), (∀ k : Nat, f k ≤ g k) → cumTrajectorySum f K ≤ cumTrajectorySum g K := by
    intro K f g hfg
    induction K with
    | zero => exact le_refl 0
    | succ k ih => exact hyst_add_le_add ih (hfg k)
  exact ⟨h_nn, h_pos, h_mono⟩

/-- **Flagship Theorem 88.11 (`invented_m88_multi_cycle_waste_heat_rectenna_energy_harvest_trajectory`)**:
    **Inductive `K`-Cycle Waste-Heat Rectenna DC Energy Accumulation & Trajectory Conservation!**
    Over `K` cycles with `dt k > 0`, `T_hot k > T_rect k > 0`, `G_load k > 0`, and storage update
    `E_store (k + 1) - E_store k = dt k * m88_mimLoadPower p (T_hot k) (T_rect k) (G_load k)`:
    proves exact `K`-step DC accumulation, global two-bath First-Law conservation, strict stepwise
    & cumulative energy growth (`E_store 0 < E_store (k + 1)`), and cumulative Carnot compliance! -/
theorem invented_m88_multi_cycle_waste_heat_rectenna_energy_harvest_trajectory
    (p : m88_MIMTunnelRectifierParams F) (K : Nat)
    (dt T_hot T_rect G_load E_store dQ_hot dQ_cold : Nat → F)
    (hg1 : (0 : F) < p.g_1) (hbeta : p.beta_asym ≠ 0) (halpha : (0 : F) < p.alpha_N)
    (hdt : ∀ k : Nat, (0 : F) < dt k) (hTrect : ∀ k : Nat, (0 : F) < T_rect k)
    (h_hot : ∀ k : Nat, T_rect k < T_hot k) (hG : ∀ k : Nat, (0 : F) < G_load k)
    (h_store : ∀ k : Nat,
      E_store (k + 1) - E_store k = dt k * m88_mimLoadPower p (T_hot k) (T_rect k) (G_load k))
    (h_bath : ∀ k : Nat, (E_store (k + 1) - E_store k) + dQ_cold k = dQ_hot k)
    (h_carnot_step : ∀ k : Nat,
      dt k * m88_mimLoadPower p (T_hot k) (T_rect k) (G_load k) ≤
        dQ_hot k * m88_carnotEfficiency (T_hot k) (T_rect k)) :
    let dE_dc := fun k : Nat => dt k * m88_mimLoadPower p (T_hot k) (T_rect k) (G_load k)
    E_store K - E_store 0 = cumTrajectorySum dE_dc K ∧
    (E_store K - E_store 0) + cumTrajectorySum dQ_cold K = cumTrajectorySum dQ_hot K ∧
    (∀ k : Nat, E_store k < E_store (k + 1)) ∧
    (∀ k : Nat, E_store 0 < E_store (k + 1)) ∧
    E_store K - E_store 0 ≤
      cumTrajectorySum (fun k => dQ_hot k * m88_carnotEfficiency (T_hot k) (T_rect k)) K := by
  dsimp only
  let dE_dc := fun k : Nat => dt k * m88_mimLoadPower p (T_hot k) (T_rect k) (G_load k)
  have hz : ∀ n : Nat, cumTrajectorySum (fun _ => (0 : F)) n = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih => show cumTrajectorySum (fun _ => (0 : F)) m + 0 = 0; rw [ih, add_zero]
  have h_accum : E_store K - E_store 0 = cumTrajectorySum dE_dc K := by
    have h0 := simulator_trajectory_conservation K E_store (fun _ => (0 : F)) dE_dc
      (fun k => by rw [add_zero]; exact h_store k)
    rw [hz K, add_zero] at h0; exact h0
  have h_step_pos : ∀ k : Nat, (0 : F) < dE_dc k := by
    intro k
    have hp := (invented_m88_two_temperature_subbandgap_infrared_rectenna_positive_dc_generation
      p (T_hot := T_hot k) (T_rect := T_rect k) (G_load := G_load k)
      (E_gap_mim := 0) (E_photon := 0) (E_gap_pv := 1) (I_pv := 0)
      hg1 hbeta halpha (hTrect k) (h_hot k) (hG k) rfl OrderedField.zero_lt_one (fun _ => rfl)).2.2.2.2
    exact OrderedField.mul_pos (hdt k) hp
  have h_inc : ∀ k : Nat, E_store k < E_store (k + 1) := by
    intro k; apply lt_of_sub_pos; rw [h_store k]; exact h_step_pos k
  have h_pos_k1 : ∀ k : Nat, E_store 0 < E_store (k + 1) := by
    intro k
    apply lt_of_sub_pos
    have hk1 := simulator_trajectory_conservation (k + 1) E_store (fun _ => (0 : F)) dE_dc
      (fun i => by rw [add_zero]; exact h_store i)
    rw [hz (k + 1), add_zero] at hk1; rw [hk1]
    exact (m88_cumTrajectorySum_pos_and_mono_laws (F := F)).2.1 k dE_dc h_step_pos
  have h_carnot_cum :
      E_store K - E_store 0 ≤
      cumTrajectorySum (fun k => dQ_hot k * m88_carnotEfficiency (T_hot k) (T_rect k)) K := by
    rw [h_accum]
    exact (m88_cumTrajectorySum_pos_and_mono_laws (F := F)).2.2 K dE_dc _ h_carnot_step
  exact ⟨h_accum, simulator_trajectory_conservation K E_store dQ_cold dQ_hot h_bath,
    h_inc, h_pos_k1, h_carnot_cum⟩

/-! ### Section 88.11: Concrete `200 °C` (`473 K`) Exhaust Infrared `MIM` Rectenna Rational Witness -/

/-- Rational inequality helper for `m88_natCast` fractions via exact `Nat` cross-multiplication `a * d + k = c * b`. -/
theorem m88_natCast_fraction_lt
    {a b c d k : Nat} (hb : 0 < b) (hd : 0 < d) (hk : 0 < k) (h_cross : a * d + k = c * b) :
    (m88_natCast a : F) / m88_natCast b < m88_natCast c / m88_natCast d := by
  have laws := m88_natCast_ring_and_order_laws (F := F)
  apply (m88_fraction_cross_mul_lt (laws.2.2.2 b hb) (laws.2.2.2 d hd)).mpr
  apply lt_of_sub_pos
  rw [← laws.2.1 c b, ← laws.2.1 a d, ← h_cross, laws.2.2.1 (a * d) k]
  exact laws.2.2.2 k hk

/-- **Flagship Theorem 88.12 (`invented_m88_concrete_200c_exhaust_infrared_mim_rectenna_rational_witness`)**:
    **Concrete `200 °C` (`473 K`) Industrial Exhaust Infrared `MIM` Rectenna Rational Witness!**
    At `T_hot = 473 K`, `T_rect = 300 K` (`ΔT = 173 K`), mid-IR photon energy `E_photon = 1/10 eV < 2/10 eV = E_gap_pv`
    produces `0` narrow-gap PV output while the zero-bandgap (`E_gap_mim = 0`) `MIM` rectenna (`g_1 = G_load = 2`,
    `beta_asym = 1`, `alpha_N = 1/200`, `Q_hot_rad = 1`) generates `I_sc = 173/200`, `V_oc = 173/400`, and
    `P_DC = 29929 / 320000 > 0` (`9.35%`) strictly below Carnot `173 / 473` (`36.58%`) with `ΔS_univ > 0`! -/
theorem invented_m88_concrete_200c_exhaust_infrared_mim_rectenna_rational_witness :
    let T_hot : F := m88_natCast 473
    let T_rect : F := m88_natCast 300
    let E_photon : F := m88_natCast 1 / m88_natCast 10
    let E_gap_pv : F := m88_natCast 2 / m88_natCast 10
    let E_gap_mim : F := 0
    let p_wit : m88_MIMTunnelRectifierParams F :=
      { g_1 := m88_natCast 2, beta_asym := m88_natCast 1, alpha_N := (m88_natCast 1 : F) / m88_natCast 200 }
    let G_load : F := m88_natCast 2
    let Q_hot_rad : F := m88_natCast 1
    let P_DC : F := m88_mimLoadPower p_wit T_hot T_rect G_load
    let Q_cold_sink : F := m88_natCast 290071 / m88_natCast 320000
    ((0 : F) < T_rect ∧ T_rect < T_hot ∧ T_hot - T_rect = m88_natCast 173) ∧
    (E_gap_mim < E_photon ∧ E_photon < E_gap_pv) ∧
    (m88_mimIsc p_wit T_hot T_rect = m88_natCast 173 / m88_natCast 200 ∧
      m88_mimVoc p_wit T_hot T_rect = m88_natCast 173 / m88_natCast 400 ∧
      P_DC = m88_natCast 29929 / m88_natCast 320000 ∧ (0 : F) < P_DC) ∧
    (Q_hot_rad = P_DC + Q_cold_sink ∧
      P_DC < Q_hot_rad * m88_carnotEfficiency T_hot T_rect ∧
      (0 : F) < Q_cold_sink / T_rect - Q_hot_rad / T_hot) := by
  dsimp only
  have laws := m88_natCast_ring_and_order_laws (F := F)
  have fmul := m88_fraction_mul_sq_and_nonzero_laws (F := F)
  have h1_eq : (m88_natCast 1 : F) = 1 := zero_add 1
  have h300_pos : (0 : F) < m88_natCast 300 := laws.2.2.2 300 (Nat.zero_lt_succ 299)
  have h_dT : (m88_natCast 473 : F) - m88_natCast 300 = m88_natCast 173 := laws.2.2.1 300 173
  have h_Tr_lt_Th : (m88_natCast 300 : F) < m88_natCast 473 := by
    apply lt_of_sub_pos; rw [h_dT]; exact laws.2.2.2 173 (Nat.zero_lt_succ 172)
  have h_ep_pos : (0 : F) < (m88_natCast 1 : F) / m88_natCast 10 :=
    div_pos (laws.2.2.2 1 (Nat.zero_lt_succ 0)) (laws.2.2.2 10 (Nat.zero_lt_succ 9))
  have h_ep_lt_egap : (m88_natCast 1 : F) / m88_natCast 10 < m88_natCast 2 / m88_natCast 10 :=
    m88_natCast_fraction_lt (k := 10) (Nat.zero_lt_succ 9) (Nat.zero_lt_succ 9) (Nat.zero_lt_succ 9) rfl
  have h2_ne : (m88_natCast 2 : F) ≠ 0 := ne_of_gt (laws.2.2.2 2 (Nat.zero_lt_succ 1))
  have h4_ne : (m88_natCast 4 : F) ≠ 0 := ne_of_gt (laws.2.2.2 4 (Nat.zero_lt_succ 3))
  have h200_ne : (m88_natCast 200 : F) ≠ 0 := ne_of_gt (laws.2.2.2 200 (Nat.zero_lt_succ 199))
  have h800_ne : (m88_natCast 800 : F) ≠ 0 := ne_of_gt (laws.2.2.2 800 (Nat.zero_lt_succ 799))
  have h320k_pos : (0 : F) < m88_natCast 320000 := laws.2.2.2 320000 (Nat.zero_lt_succ 319999)
  have h320k_ne : (m88_natCast 320000 : F) ≠ 0 := ne_of_gt h320k_pos
  have h640k_ne : (m88_natCast 640000 : F) ≠ 0 := ne_of_gt (laws.2.2.2 640000 (Nat.zero_lt_succ 639999))
  let p_wit : m88_MIMTunnelRectifierParams F :=
    { g_1 := m88_natCast 2, beta_asym := m88_natCast 1, alpha_N := (m88_natCast 1 : F) / m88_natCast 200 }
  have h_isc : m88_mimIsc p_wit (m88_natCast 473) (m88_natCast 300) = m88_natCast 173 / m88_natCast 200 := by
    unfold m88_mimIsc
    dsimp only
    rw [h1_eq, one_mul, h_dT, div_eq_mul_inv 1 (m88_natCast 200), one_mul,
        mul_comm (inv (m88_natCast 200)) (m88_natCast 173), ← div_eq_mul_inv]
  have h_voc : m88_mimVoc p_wit (m88_natCast 473) (m88_natCast 300) = m88_natCast 173 / m88_natCast 400 := by
    unfold m88_mimVoc
    rw [h_isc, fmul.2.2.1 (m88_natCast 173) h200_ne h2_ne, ← laws.2.1 200 2]
  have h_pdc :
      m88_mimLoadPower p_wit (m88_natCast 473) (m88_natCast 300) (m88_natCast 2) =
      m88_natCast 29929 / m88_natCast 320000 := by
    unfold m88_mimLoadPower
    rw [h_isc]
    dsimp only
    rw [← laws.1 2 2, fmul.2.2.1 (m88_natCast 173) h200_ne h4_ne, ← laws.2.1 200 4,
        fmul.2.2.2.1 (m88_natCast 173) h800_ne,
        show sq (m88_natCast 173 : F) = m88_natCast 29929 from (laws.2.1 173 173).symm,
        show sq (m88_natCast 800 : F) = m88_natCast 640000 from (laws.2.1 800 800).symm]
    apply (eq_div_iff_mul_eq h320k_ne).mpr
    rw [← mul_assoc (m88_natCast 320000) (m88_natCast 2), ← laws.2.1 320000 2,
        mul_div_cancel_left (m88_natCast 29929) h640k_ne]
  have h_pdc_pos : (0 : F) < m88_natCast 29929 / m88_natCast 320000 :=
    div_pos (laws.2.2.2 29929 (Nat.zero_lt_succ 29928)) h320k_pos
  have h_first :
      (m88_natCast 1 : F) =
      (m88_natCast 29929 / m88_natCast 320000) + (m88_natCast 290071 / m88_natCast 320000) := by
    rw [← (m88_fraction_add_sub_neg_laws (m88_natCast 29929) (m88_natCast 290071) (m88_natCast 320000)).1,
        ← laws.1 29929 290071, div_eq_mul_inv (m88_natCast 320000) (m88_natCast 320000),
        mul_inv_cancel h320k_ne, h1_eq]
  have h_carnot_val :
      (m88_natCast 1 : F) * m88_carnotEfficiency (m88_natCast 473) (m88_natCast 300) =
      m88_natCast 173 / m88_natCast 473 := by
    unfold m88_carnotEfficiency; rw [h1_eq, one_mul, h_dT]
  have h_carnot_lt : (m88_natCast 29929 : F) / m88_natCast 320000 < m88_natCast 173 / m88_natCast 473 :=
    m88_natCast_fraction_lt (k := 41203583)
      (Nat.zero_lt_succ 319999) (Nat.zero_lt_succ 472) (Nat.zero_lt_succ 41203582) rfl
  have h_pdc_eq_first :
      (m88_natCast 1 : F) =
      m88_mimLoadPower p_wit (m88_natCast 473) (m88_natCast 300) (m88_natCast 2) +
      (m88_natCast 290071 / m88_natCast 320000) := by rw [h_pdc]; exact h_first
  have h_pdc_lt_carnot :
      m88_mimLoadPower p_wit (m88_natCast 473) (m88_natCast 300) (m88_natCast 2) <
      (m88_natCast 1 : F) * m88_carnotEfficiency (m88_natCast 473) (m88_natCast 300) := by
    rw [h_pdc, h_carnot_val]; exact h_carnot_lt
  have h_clausius_strict :
      (0 : F) <
      (m88_natCast 290071 / m88_natCast 320000) / m88_natCast 300 - m88_natCast 1 / m88_natCast 473 := by
    have h_exergy_pos :
        (0 : F) <
        (m88_natCast 1 : F) * ((m88_natCast 473 - m88_natCast 300) / m88_natCast 473) -
        m88_mimLoadPower p_wit (m88_natCast 473) (m88_natCast 300) (m88_natCast 2) :=
      sub_pos_of_lt h_pdc_lt_carnot
    exact ((invented_m88_rectenna_two_bath_first_law_and_carnot_clausius_compliance
      (Q_hot_rad := m88_natCast 1) (Q_coupled := m88_natCast 1) (Q_rad_loss := 0)
      (P_DC := m88_mimLoadPower p_wit (m88_natCast 473) (m88_natCast 300) (m88_natCast 2))
      (Q_diode_joule := m88_natCast 290071 / m88_natCast 320000)
      (Q_cold_sink := m88_natCast 290071 / m88_natCast 320000)
      (T_hot := m88_natCast 473) (T_rect := m88_natCast 300)
      h300_pos h_Tr_lt_Th (add_zero _).symm h_pdc_eq_first (add_zero _).symm
      (le_of_lt h_exergy_pos)).2.2.2 h_exergy_pos).1
  refine ⟨⟨h300_pos, h_Tr_lt_Th, h_dT⟩, ⟨h_ep_pos, h_ep_lt_egap⟩,
    ⟨h_isc, h_voc, h_pdc, ?_⟩, ⟨h_pdc_eq_first, h_pdc_lt_carnot, h_clausius_strict⟩⟩
  rw [h_pdc]
  exact h_pdc_pos

end BrillouinThermalDiodeParadoxAndNonIsothermalMIMRectennaGeneratorModule
