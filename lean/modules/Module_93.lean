/-! ## Module 93: Shattering the Single-Junction Shockley–Queisser Sub-Bandgap & Thermalization Loss Ceiling via Back-Mirror Photon-Recycled Thermophotovoltaics (`TPV`), Two-Step Intermediate-Band Up-Conversion, & `K`-Junction Spectral Splitting (`Init`-Only, Zero `Classical.choice`) -/

section ShockleyQueisserSubBandgapAndHotCarrierThermophotovoltaicBreakthroughModule

variable {F : Type u} [OrderedField F]

/-! ### Part 1: Ordered-Field Algebraic, Fractional-Inequality, Natural-Embedding & Carnot Toolkit -/

/-- Doubling identity `(2 : F) * x = x + x` over any `OrderedField F`. -/
private theorem m93_two_mul (x : F) : (2 : F) * x = x + x := by
  calc (2 : F) * x
    _ = ((1 : F) + 1) * x := rfl
    _ = (1 : F) * x + (1 : F) * x := add_mul 1 1 x
    _ = x + x := by rw [one_mul]

/-- Strict right-addition by a positive quantity: `0 < b → a < a + b`. -/
private theorem m93_lt_add_of_pos_right (a : F) {b : F} (hb : (0 : F) < b) : a < a + b := by
  have h0 : a + 0 < a + b := OrderedField.add_lt_add_left hb a
  rw [add_zero] at h0
  exact h0

/-- Mixed `<` and `≤` transitivity: `a < b → b ≤ c → a < c`. -/
private theorem m93_lt_of_lt_of_le {a b c : F} (hab : a < b) (hbc : b ≤ c) : a < c := by
  cases (le_iff_lt_or_eq b c).mp hbc with
  | inl hlt => exact OrderedField.lt_trans hab hlt
  | inr heq => rw [← heq]; exact hab

/-- Mixed `≤` and `<` transitivity: `a ≤ b → b < c → a < c`. -/
private theorem m93_lt_of_le_of_lt {a b c : F} (hab : a ≤ b) (hbc : b < c) : a < c := by
  cases (le_iff_lt_or_eq a b).mp hab with
  | inl hlt => exact OrderedField.lt_trans hlt hbc
  | inr heq => rw [heq]; exact hbc

/-- Pairwise strict addition monotonicity `a < b → c < d → a + c < b + d`. -/
private theorem m93_add_lt_add {a b c d : F} (hab : a < b) (hcd : c < d) : a + c < b + d := by
  have h1 : a + c < b + c := by
    rw [add_comm a c, add_comm b c]
    exact OrderedField.add_lt_add_left hab c
  exact OrderedField.lt_trans h1 (OrderedField.add_lt_add_left hcd b)

/-- Strict-left, weak-right addition monotonicity `a < b → c ≤ d → a + c < b + d`. -/
private theorem m93_add_lt_add_of_lt_of_le {a b c d : F} (hab : a < b) (hcd : c ≤ d) :
    a + c < b + d := by
  cases (le_iff_lt_or_eq c d).mp hcd with
  | inl hlt => exact m93_add_lt_add hab hlt
  | inr heq =>
    rw [heq, add_comm a d, add_comm b d]
    exact OrderedField.add_lt_add_left hab d

/-- Non-negative left multiplication monotonicity `a ≤ b → 0 ≤ c → c * a ≤ c * b`. -/
private theorem m93_mul_le_mul_of_nonneg_left {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) :
    c * a ≤ c * b := by
  apply hyst_sub_nonneg_iff.mp
  rw [← mul_sub]
  exact mul_nonneg hc (hyst_sub_nonneg_iff.mpr hab)

/-- Non-negative right multiplication monotonicity `a ≤ b → 0 ≤ c → a * c ≤ b * c`. -/
private theorem m93_mul_le_mul_of_nonneg_right {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) :
    a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact m93_mul_le_mul_of_nonneg_left hab hc

/-- Non-negativity of division `0 ≤ a → 0 < b → 0 ≤ a / b`. -/
private theorem m93_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) : (0 : F) ≤ a / b := by
  rw [div_eq_mul_inv]
  exact mul_nonneg ha (le_of_lt (inv_pos hb))

/-- Distributivity of division over addition: `(a + b) / c = a / c + b / c`. -/
private theorem m93_add_div (a b c : F) : (a + b) / c = a / c + b / c := by
  rw [div_eq_mul_inv, add_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]

/-- Distributivity of division over subtraction: `(a - b) / c = a / c - b / c`. -/
private theorem m93_sub_div (a b c : F) : (a - b) / c = a / c - b / c := by
  rw [div_eq_mul_inv, sub_mul, ← div_eq_mul_inv, ← div_eq_mul_inv]

/-- Exact common-denominator subtraction `a - b / c = (a * c - b) / c` for `c ≠ 0`. -/
theorem m93_sub_div_self (a b : F) {c : F} (hc : c ≠ 0) : a - b / c = (a * c - b) / c := by
  rw [m93_sub_div, mul_div_cancel_right a hc]

/-- Strict upper bound on quotient with positive denominator: `a / c < b ↔ a < b * c`. -/
private theorem m93_div_lt_iff_of_pos {a b c : F} (hc : (0 : F) < c) : a / c < b ↔ a < b * c := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  constructor
  · intro h
    have hm := mul_lt_mul_of_pos_right h hc
    rw [div_mul_cancel a hc_ne] at hm; exact hm
  · intro h
    have hm := mul_lt_mul_of_pos_right h (inv_pos hc)
    rw [← div_eq_mul_inv, mul_assoc b c (inv c), mul_inv_cancel hc_ne, mul_one] at hm; exact hm

/-- Strict lower bound on quotient with positive denominator: `a < b / c ↔ a * c < b`. -/
private theorem m93_lt_div_iff_of_pos {a b c : F} (hc : (0 : F) < c) : a < b / c ↔ a * c < b := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  constructor
  · intro h
    have hm := mul_lt_mul_of_pos_right h hc
    rw [div_mul_cancel b hc_ne] at hm; exact hm
  · intro h
    have hm := mul_lt_mul_of_pos_right h (inv_pos hc)
    rw [← div_eq_mul_inv b c, mul_assoc a c (inv c), mul_inv_cancel hc_ne, mul_one] at hm; exact hm

/-- Weak upper bound on quotient with positive denominator: `a / c ≤ b ↔ a ≤ b * c`. -/
theorem m93_div_le_iff_of_pos {a b c : F} (hc : (0 : F) < c) : a / c ≤ b ↔ a ≤ b * c := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  constructor
  · intro h
    have hm := m93_mul_le_mul_of_nonneg_right h (le_of_lt hc)
    rw [div_mul_cancel a hc_ne] at hm; exact hm
  · intro h
    have hm := m93_mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))
    rw [← div_eq_mul_inv, mul_assoc b c (inv c), mul_inv_cancel hc_ne, mul_one] at hm; exact hm

/-- Common-factor cancellation `(c * a) / (c * b) = a / b` for `c ≠ 0` and `b ≠ 0`. -/
private theorem m93_mul_div_mul_left (a b : F) {c : F} (hc : c ≠ 0) (hb : b ≠ 0) :
    (c * a) / (c * b) = a / b := by
  apply Eq.symm
  apply (eq_div_iff_mul_eq (mul_ne_zero hc hb)).mpr
  calc (c * b) * (a / b)
    _ = c * (b * (a / b)) := mul_assoc c b (a / b)
    _ = c * a := by rw [mul_div_cancel_left a hb]

/-- Reversible Carnot factor properties for `0 < T_c < T_h`:
    `1 - T_c / T_h = (T_h - T_c) / T_h` and `0 < (T_h - T_c) / T_h < 1`. -/
theorem m93_carnot_factor_properties {T_h T_c : F}
    (hTc : (0 : F) < T_c) (hThc : T_c < T_h) :
    ((1 : F) - T_c / T_h = (T_h - T_c) / T_h) ∧
    (0 : F) < (T_h - T_c) / T_h ∧ (T_h - T_c) / T_h < 1 := by
  have hTh : (0 : F) < T_h := OrderedField.lt_trans hTc hThc
  have h_eq : (1 : F) - T_c / T_h = (T_h - T_c) / T_h := by
    rw [m93_sub_div, div_eq_mul_inv T_h T_h, mul_inv_cancel (ne_of_gt hTh)]
  have h_lt1 : (T_h - T_c) / T_h < 1 := by
    apply (m93_div_lt_iff_of_pos hTh).mpr
    rw [one_mul]
    have h_neg : -T_c < 0 := by
      have h0 : -T_c + 0 < -T_c + T_c := OrderedField.add_lt_add_left hTc (-T_c)
      rw [add_zero, neg_add_cancel] at h0; exact h0
    have h_sub : T_h + (-T_c) < T_h + 0 := OrderedField.add_lt_add_left h_neg T_h
    rw [add_zero, ← sub_eq_add_neg] at h_sub; exact h_sub
  exact ⟨h_eq, div_pos (sub_pos_of_lt hThc) hTh, h_lt1⟩

/-- Canonical natural-number embedding `Nat → F` into any `OrderedField F`. -/
def m93_ofNat : Nat → F
  | 0 => 0
  | n + 1 => m93_ofNat n + 1

/-- Additive homomorphism of `m93_ofNat`: `m93_ofNat (a + b) = m93_ofNat a + m93_ofNat b`. -/
theorem m93_ofNat_add (a : Nat) : ∀ (b : Nat),
    (m93_ofNat (a + b) : F) = m93_ofNat a + m93_ofNat b
  | 0 => (add_zero (m93_ofNat a)).symm
  | b + 1 => by
    show (m93_ofNat (a + b) : F) + 1 = m93_ofNat a + (m93_ofNat b + 1)
    rw [m93_ofNat_add a b, add_assoc]

/-- Multiplicative homomorphism of `m93_ofNat`: `m93_ofNat (a * b) = m93_ofNat a * m93_ofNat b`. -/
theorem m93_ofNat_mul (a : Nat) : ∀ (b : Nat),
    (m93_ofNat (a * b) : F) = m93_ofNat a * m93_ofNat b
  | 0 => (mul_zero (m93_ofNat a)).symm
  | b + 1 => by
    rw [Nat.mul_succ, m93_ofNat_add, m93_ofNat_mul a b]
    show (m93_ofNat a : F) * m93_ofNat b + m93_ofNat a = m93_ofNat a * (m93_ofNat b + 1)
    rw [mul_add, mul_one]

/-- Strict positivity of every nonzero natural-number image `0 < m93_ofNat (n + 1)` in `F`. -/
theorem m93_ofNat_succ_pos : ∀ (n : Nat), (0 : F) < m93_ofNat (n + 1)
  | 0 => by show (0 : F) < 0 + 1; rw [zero_add]; exact OrderedField.zero_lt_one
  | n + 1 => add_pos (m93_ofNat_succ_pos n) OrderedField.zero_lt_one

/-! ### Part 2: Single-Junction Shockley–Queisser Sub-Bandgap & Thermalization Loss Ceiling -/

/-- Operational bichromatic single-junction photovoltaic absorber specification:
    bandgap `E_g`, sub-bandgap flux `Phi_low` at photon energy `E_low`, above-bandgap flux
    `Phi_hi` at photon energy `E_hi`, and extracted chemical potential per carrier `q_V`. -/
structure m93_SingleJunctionBichromaticCell (F : Type u) where
  E_g     : F
  Phi_low : F
  E_low   : F
  Phi_hi  : F
  E_hi    : F
  q_V     : F

/-- Constructive step-function internal quantum yield across semiconductor bandgap `E_g`:
    photons with `E_ph < E_g` pass through unabsorbed (`0`), while `E_g ≤ E_ph` yields `1` pair. -/
def m93_step_quantum_yield [DecidableRel (fun a b : F => a < b)] (E_g E_ph : F) : F :=
  if E_ph < E_g then 0 else 1

/-- Electrical power extracted by a single-bandgap `E_g` absorber at terminal energy `q_V`
    from monochromatic photon flux `Phi` at photon energy `E_ph`. -/
def m93_single_junction_band_elec_power [DecidableRel (fun a b : F => a < b)]
    (E_g q_V Phi E_ph : F) : F :=
  (Phi * m93_step_quantum_yield E_g E_ph) * q_V

/-- Total bichromatic incident optical power `P_inc = Phi_low * E_low + Phi_hi * E_hi`. -/
def m93_single_junction_incident_power (Phi_low E_low Phi_hi E_hi : F) : F :=
  Phi_low * E_low + Phi_hi * E_hi

/-- Above-bandgap ultrafast carrier-cooling phonon thermalization heat `Phi_hi * (E_hi - E_g)`. -/
def m93_single_junction_thermalization_heat (Phi_hi E_hi E_g : F) : F := Phi_hi * (E_hi - E_g)

/-- Exact 4-channel First-Law optical power partition of a single-junction cell (`E_low < E_g < E_hi`):
    incident optical power splits identically into unabsorbed sub-bandgap transmission loss
    `Phi_low * E_low`, above-bandgap phonon thermalization `Phi_hi * (E_hi - E_g)`,
    radiative/entropic voltage deficit `Phi_hi * (E_g - q_V)`, and electrical output `Phi_hi * q_V`. -/
theorem m93_single_junction_energy_partition (E_g Phi_low E_low Phi_hi E_hi q_V : F) :
    m93_single_junction_incident_power Phi_low E_low Phi_hi E_hi =
      (Phi_low * E_low) + m93_single_junction_thermalization_heat Phi_hi E_hi E_g +
      Phi_hi * (E_g - q_V) + Phi_hi * q_V := by
  unfold m93_single_junction_incident_power m93_single_junction_thermalization_heat
  calc Phi_low * E_low + Phi_hi * E_hi
    _ = Phi_low * E_low + Phi_hi * (((E_hi - E_g) + (E_g - q_V)) + q_V) := by
        rw [sub_add_sub_cancel E_hi E_g q_V, sub_add_cancel E_hi q_V]
    _ = Phi_low * E_low + ((Phi_hi * (E_hi - E_g) + Phi_hi * (E_g - q_V)) + Phi_hi * q_V) := by
        rw [mul_add Phi_hi _ q_V, mul_add Phi_hi (E_hi - E_g) (E_g - q_V)]
    _ = (Phi_low * E_low + Phi_hi * (E_hi - E_g)) + Phi_hi * (E_g - q_V) + Phi_hi * q_V := by
        rw [← add_assoc (Phi_low * E_low) _ (Phi_hi * q_V),
            ← add_assoc (Phi_low * E_low) (Phi_hi * (E_hi - E_g)) _]

/-- **Flagship Theorem 93.1 (`invented_m93_single_junction_subbandgap_zero_output_and_thermalization_loss_nogo`)**:
    For a single-bandgap PV absorber (`E_g > 0`) illuminated by sub-bandgap flux
    (`Phi_low > 0` at `0 < E_low < E_g`) and above-bandgap flux (`Phi_hi > 0` at `E_hi > E_g`)
    with zero sub-bandgap absorption and lattice thermalization capping extracted energy per
    absorbed photon at `0 ≤ q_V ≤ E_g`:
    1. Sub-bandgap flux generates `0` electrical output, wasting `100%` of `Phi_low * E_low > 0`;
    2. Above-bandgap thermalization wastes `Phi_hi * (E_hi - E_g) > 0` (and total cell heat
       `Phi_hi * (E_hi - q_V) ≥ Phi_hi * (E_hi - E_g) > 0`), capping single-junction efficiency
       `η_SJ ≤ (Phi_hi * E_g) / (Phi_low * E_low + Phi_hi * E_hi) < 1` (and strictly `<` that ratio
       whenever `q_V < E_g`, so `η_SJ < 1` universally)! -/
theorem invented_m93_single_junction_subbandgap_zero_output_and_thermalization_loss_nogo
    [DecidableRel (fun a b : F => a < b)]
    {E_g Phi_low E_low Phi_hi E_hi q_V : F}
    (hEg : (0 : F) < E_g)
    (hPhi_low : (0 : F) < Phi_low) (hE_low_pos : (0 : F) < E_low) (hE_low_lt : E_low < E_g)
    (hPhi_hi : (0 : F) < Phi_hi) (hE_hi_gt : E_g < E_hi)
    (hqV_nn : (0 : F) ≤ q_V) (hqV_le : q_V ≤ E_g) :
    let P_sub_out := m93_single_junction_band_elec_power E_g q_V Phi_low E_low
    let P_hi_out  := m93_single_junction_band_elec_power E_g q_V Phi_hi E_hi
    let P_elec    := P_sub_out + P_hi_out
    let P_inc     := m93_single_junction_incident_power Phi_low E_low Phi_hi E_hi
    let Q_therm   := m93_single_junction_thermalization_heat Phi_hi E_hi E_g
    (P_sub_out = 0) ∧
    ((0 : F) < Phi_low * E_low ∧ Phi_low * E_low - P_sub_out = Phi_low * E_low) ∧
    ((0 : F) < Q_therm ∧ Q_therm ≤ Phi_hi * (E_hi - q_V)) ∧
    (P_elec = Phi_hi * q_V ∧ (0 : F) ≤ P_elec / P_inc) ∧
    (P_elec / P_inc ≤ (Phi_hi * E_g) / P_inc) ∧
    ((Phi_hi * E_g) / P_inc < 1) ∧
    (P_elec / P_inc < 1) ∧
    (q_V < E_g → P_elec / P_inc < (Phi_hi * E_g) / P_inc) := by
  dsimp only
  have hP_sub : m93_single_junction_band_elec_power E_g q_V Phi_low E_low = 0 := by
    unfold m93_single_junction_band_elec_power m93_step_quantum_yield
    rw [if_pos hE_low_lt, mul_zero, zero_mul]
  have hP_hi : m93_single_junction_band_elec_power E_g q_V Phi_hi E_hi = Phi_hi * q_V := by
    unfold m93_single_junction_band_elec_power m93_step_quantum_yield
    rw [if_neg (hyst_not_lt_iff_le.mpr (le_of_lt hE_hi_gt)), mul_one]
  have h_low_pos : (0 : F) < Phi_low * E_low := OrderedField.mul_pos hPhi_low hE_low_pos
  have h_low_eq : Phi_low * E_low - m93_single_junction_band_elec_power E_g q_V Phi_low E_low =
      Phi_low * E_low := by rw [hP_sub, sub_zero]
  have hQ_therm_pos : (0 : F) < m93_single_junction_thermalization_heat Phi_hi E_hi E_g :=
    OrderedField.mul_pos hPhi_hi (sub_pos_of_lt hE_hi_gt)
  have hQ_therm_le : m93_single_junction_thermalization_heat Phi_hi E_hi E_g ≤
      Phi_hi * (E_hi - q_V) := by
    unfold m93_single_junction_thermalization_heat
    apply m93_mul_le_mul_of_nonneg_left _ (le_of_lt hPhi_hi)
    apply hyst_sub_nonneg_iff.mp
    rw [sub_eq_add_neg (E_hi - q_V) (E_hi - E_g), neg_sub, add_comm (E_hi - q_V) (E_g - E_hi),
        sub_add_sub_cancel E_g E_hi q_V]
    exact hyst_sub_nonneg_iff.mpr hqV_le
  have hP_elec_eq : m93_single_junction_band_elec_power E_g q_V Phi_low E_low +
        m93_single_junction_band_elec_power E_g q_V Phi_hi E_hi = Phi_hi * q_V := by
    rw [hP_sub, hP_hi, zero_add]
  have hP_inc_pos : (0 : F) < m93_single_junction_incident_power Phi_low E_low Phi_hi E_hi :=
    add_pos h_low_pos (OrderedField.mul_pos hPhi_hi (OrderedField.lt_trans hEg hE_hi_gt))
  have h_eta_nn : (0 : F) ≤
      (m93_single_junction_band_elec_power E_g q_V Phi_low E_low +
        m93_single_junction_band_elec_power E_g q_V Phi_hi E_hi) /
      m93_single_junction_incident_power Phi_low E_low Phi_hi E_hi := by
    rw [hP_elec_eq]; exact m93_div_nonneg (mul_nonneg (le_of_lt hPhi_hi) hqV_nn) hP_inc_pos
  have h_eta_le_cap : (m93_single_junction_band_elec_power E_g q_V Phi_low E_low +
        m93_single_junction_band_elec_power E_g q_V Phi_hi E_hi) /
      m93_single_junction_incident_power Phi_low E_low Phi_hi E_hi ≤
      (Phi_hi * E_g) / m93_single_junction_incident_power Phi_low E_low Phi_hi E_hi := by
    rw [hP_elec_eq, div_eq_mul_inv, div_eq_mul_inv]
    exact m93_mul_le_mul_of_nonneg_right
      (m93_mul_le_mul_of_nonneg_left hqV_le (le_of_lt hPhi_hi)) (le_of_lt (inv_pos hP_inc_pos))
  have h_cap_lt_one : (Phi_hi * E_g) / m93_single_junction_incident_power Phi_low E_low Phi_hi E_hi < 1 := by
    apply (m93_div_lt_iff_of_pos hP_inc_pos).mpr
    rw [one_mul]
    unfold m93_single_junction_incident_power
    have h2 : Phi_hi * E_hi < Phi_low * E_low + Phi_hi * E_hi := by
      rw [add_comm (Phi_low * E_low) (Phi_hi * E_hi)]
      exact m93_lt_add_of_pos_right (Phi_hi * E_hi) h_low_pos
    exact OrderedField.lt_trans (mul_lt_mul_of_pos_left hE_hi_gt hPhi_hi) h2
  have h_strict_if_qV : q_V < E_g →
      (m93_single_junction_band_elec_power E_g q_V Phi_low E_low +
        m93_single_junction_band_elec_power E_g q_V Phi_hi E_hi) /
      m93_single_junction_incident_power Phi_low E_low Phi_hi E_hi <
      (Phi_hi * E_g) / m93_single_junction_incident_power Phi_low E_low Phi_hi E_hi := by
    intro hqV_lt
    rw [hP_elec_eq, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hqV_lt hPhi_hi) (inv_pos hP_inc_pos)
  exact ⟨hP_sub, ⟨h_low_pos, h_low_eq⟩, ⟨hQ_therm_pos, hQ_therm_le⟩,
         ⟨hP_elec_eq, h_eta_nn⟩, h_eta_le_cap, h_cap_lt_one,
         m93_lt_of_le_of_lt h_eta_le_cap h_cap_lt_one, h_strict_if_qV⟩

/-! ### Part 3: Back-Surface Mirror Photon-Recycled Thermophotovoltaics (`TPV`) -/

/-- Reversible Carnot thermodynamic efficiency `(T_h - T_c) / T_h`. -/
def m93_carnot_efficiency (T_h T_c : F) : F := (T_h - T_c) / T_h

/-- Sub-bandgap infrared photon power `R_mir * (Phi_low * E_low)` reflected back to re-heat the emitter. -/
def m93_tpv_recycled_subbandgap_power (Phi_low E_low R_mir : F) : F := R_mir * (Phi_low * E_low)

/-- Net steady-state external heat supply required by the `T_h` emitter with back-mirror reflectivity `R_mir`:
    `Q_net(R_mir) = Phi_hi * E_hi + (1 - R_mir) * (Phi_low * E_low)`. -/
def m93_tpv_net_emitter_heat (Phi_hi E_hi Phi_low E_low R_mir : F) : F :=
  Phi_hi * E_hi + (1 - R_mir) * (Phi_low * E_low)

/-- Photon-recycled thermophotovoltaic conversion efficiency `η_TPV(R_mir) = P_elec / Q_net(R_mir)`. -/
def m93_tpv_efficiency (P_elec Phi_hi E_hi Phi_low E_low R_mir : F) : F :=
  P_elec / m93_tpv_net_emitter_heat Phi_hi E_hi Phi_low E_low R_mir

/-- Emitter photon-recycling cavity balance: net supplied fuel heat plus mirror-recycled
    sub-bandgap power equals bare un-mirrored emitter radiation `Q_net(0)` identically. -/
theorem m93_tpv_emitter_heat_conservation (Phi_hi E_hi Phi_low E_low R_mir : F) :
    m93_tpv_net_emitter_heat Phi_hi E_hi Phi_low E_low R_mir +
      m93_tpv_recycled_subbandgap_power Phi_low E_low R_mir =
    m93_tpv_net_emitter_heat Phi_hi E_hi Phi_low E_low 0 := by
  unfold m93_tpv_net_emitter_heat m93_tpv_recycled_subbandgap_power
  rw [sub_zero, one_mul, add_assoc (Phi_hi * E_hi) _ _,
      ← add_mul (1 - R_mir) R_mir (Phi_low * E_low), sub_add_cancel 1 R_mir, one_mul]

/-- Exact algebraic Carnot-gap decomposition for a photon-recycled `TPV` cavity:
    `(T_h - T_c)/T_h - η_TPV(R_mir)` splits into three non-negative physical irreversibility channels:
    (1) above-bandgap spectral excess `E_hi - E_g`,
    (2) parasitic mirror absorption `1 - R_mir` of sub-bandgap radiation `Phi_low * E_low`, and
    (3) open-circuit/operating voltage deficit `E_g * ((T_h - T_c)/T_h) - q_V`. -/
theorem m93_tpv_carnot_deficit_identity
    {T_h T_c E_g Phi_hi E_hi Phi_low E_low R_mir q_V : F}
    (hQ_ne : m93_tpv_net_emitter_heat Phi_hi E_hi Phi_low E_low R_mir ≠ 0) :
    let eta_C := m93_carnot_efficiency T_h T_c
    let Q_net := m93_tpv_net_emitter_heat Phi_hi E_hi Phi_low E_low R_mir
    eta_C - m93_tpv_efficiency (Phi_hi * q_V) Phi_hi E_hi Phi_low E_low R_mir =
      ((eta_C * (Phi_hi * (E_hi - E_g)) +
        eta_C * ((1 - R_mir) * (Phi_low * E_low))) +
        Phi_hi * (E_g * eta_C - q_V)) / Q_net := by
  dsimp only
  unfold m93_tpv_efficiency
  rw [m93_sub_div_self (m93_carnot_efficiency T_h T_c) (Phi_hi * q_V) hQ_ne]
  have h_num : m93_carnot_efficiency T_h T_c *
          m93_tpv_net_emitter_heat Phi_hi E_hi Phi_low E_low R_mir - Phi_hi * q_V =
      (m93_carnot_efficiency T_h T_c * (Phi_hi * (E_hi - E_g)) +
        m93_carnot_efficiency T_h T_c * ((1 - R_mir) * (Phi_low * E_low))) +
        Phi_hi * (E_g * m93_carnot_efficiency T_h T_c - q_V) := by
    unfold m93_tpv_net_emitter_heat
    have hE_hi_split : E_hi = (E_hi - E_g) + E_g := (sub_add_cancel E_hi E_g).symm
    calc m93_carnot_efficiency T_h T_c * (Phi_hi * E_hi + (1 - R_mir) * (Phi_low * E_low)) - Phi_hi * q_V
      _ = (m93_carnot_efficiency T_h T_c * (Phi_hi * ((E_hi - E_g) + E_g)) +
            m93_carnot_efficiency T_h T_c * ((1 - R_mir) * (Phi_low * E_low))) - Phi_hi * q_V := by
          rw [mul_add (m93_carnot_efficiency T_h T_c) (Phi_hi * E_hi) _, ← hE_hi_split]
      _ = ((m93_carnot_efficiency T_h T_c * (Phi_hi * (E_hi - E_g)) +
            m93_carnot_efficiency T_h T_c * (Phi_hi * E_g)) +
            m93_carnot_efficiency T_h T_c * ((1 - R_mir) * (Phi_low * E_low))) - Phi_hi * q_V := by
          rw [mul_add Phi_hi (E_hi - E_g) E_g,
              mul_add (m93_carnot_efficiency T_h T_c) (Phi_hi * (E_hi - E_g)) (Phi_hi * E_g)]
      _ = ((m93_carnot_efficiency T_h T_c * (Phi_hi * (E_hi - E_g)) +
            m93_carnot_efficiency T_h T_c * ((1 - R_mir) * (Phi_low * E_low))) +
            Phi_hi * (E_g * m93_carnot_efficiency T_h T_c)) - Phi_hi * q_V := by
          rw [add_assoc (m93_carnot_efficiency T_h T_c * (Phi_hi * (E_hi - E_g))) _ _,
              add_comm (m93_carnot_efficiency T_h T_c * (Phi_hi * E_g)) _,
              ← add_assoc (m93_carnot_efficiency T_h T_c * (Phi_hi * (E_hi - E_g))) _ _,
              mul_comm (m93_carnot_efficiency T_h T_c) (Phi_hi * E_g),
              mul_assoc Phi_hi E_g (m93_carnot_efficiency T_h T_c)]
      _ = (m93_carnot_efficiency T_h T_c * (Phi_hi * (E_hi - E_g)) +
            m93_carnot_efficiency T_h T_c * ((1 - R_mir) * (Phi_low * E_low))) +
            Phi_hi * (E_g * m93_carnot_efficiency T_h T_c - q_V) := by
          rw [sub_eq_add_neg, add_assoc, ← sub_eq_add_neg, ← mul_sub]
  rw [h_num]

/-- **Flagship Theorem 93.2 (`invented_m93_back_surface_mirror_photon_recycled_tpv_subbandgap_recovery`)**:
    Back-surface infrared reflector (`0 < R_mir < 1`) behind an `E_g` cell facing a hot emitter
    (`0 < T_c < T_h`) recycles `R_mir * (Phi_low * E_low)` of unabsorbed sub-bandgap photon power
    directly back to the emitter so `Q_net(R_mir) = Phi_hi * E_hi + (1 - R_mir) * (Phi_low * E_low)`:
    1. `0 < Q_net(R_mir) < Q_net(0)` and `η_TPV(R_mir) > η_TPV(0)` for any `P_elec > 0`
       (**strict efficiency multiplication from sub-bandgap photon recycling**);
    2. For ANY tolerance `eps > 0`, as `R_mir → 1` (`(1 - R_mir) * (Phi_low * E_low) < (eps / 3) * (Phi_hi * E_g)`),
       narrowband filtering `E_hi → E_g` (`0 ≤ E_hi - E_g < (eps / 3) * E_g`), and open-circuit
       voltage `q_V → E_g * (1 - T_c / T_h)` (`0 ≤ E_g * (1 - T_c / T_h) - q_V < (eps / 3) * E_g`),
       **`η_TPV(R_mir)` approaches `100%` of the reversible Carnot limit `(T_h - T_c) / T_h`**:
       `0 ≤ (T_h - T_c) / T_h - η_TPV(R_mir) < eps`! -/
theorem invented_m93_back_surface_mirror_photon_recycled_tpv_subbandgap_recovery
    {T_h T_c E_g Phi_hi E_hi Phi_low E_low R_mir P_elec : F}
    (hTc : (0 : F) < T_c) (hThc : T_c < T_h)
    (hEg : (0 : F) < E_g) (hPhi_hi : (0 : F) < Phi_hi) (hE_hi_ge : E_g ≤ E_hi)
    (hPhi_low : (0 : F) < Phi_low) (hE_low : (0 : F) < E_low)
    (hR_pos : (0 : F) < R_mir) (hR_lt1 : R_mir < 1)
    (hP_elec : (0 : F) < P_elec) :
    (0 : F) < m93_tpv_net_emitter_heat Phi_hi E_hi Phi_low E_low R_mir ∧
    m93_tpv_net_emitter_heat Phi_hi E_hi Phi_low E_low R_mir <
      m93_tpv_net_emitter_heat Phi_hi E_hi Phi_low E_low 0 ∧
    m93_tpv_efficiency P_elec Phi_hi E_hi Phi_low E_low 0 <
      m93_tpv_efficiency P_elec Phi_hi E_hi Phi_low E_low R_mir ∧
    (∀ (eps q_V : F),
      (0 : F) < eps →
      E_hi - E_g < (eps / 3) * E_g →
      (1 - R_mir) * (Phi_low * E_low) < (eps / 3) * (Phi_hi * E_g) →
      q_V ≤ E_g * (1 - T_c / T_h) →
      E_g * (1 - T_c / T_h) - q_V < (eps / 3) * E_g →
      (0 : F) ≤ (T_h - T_c) / T_h -
          m93_tpv_efficiency (Phi_hi * q_V) Phi_hi E_hi Phi_low E_low R_mir ∧
      (T_h - T_c) / T_h -
          m93_tpv_efficiency (Phi_hi * q_V) Phi_hi E_hi Phi_low E_low R_mir < eps) := by
  have hPhi_Eg_pos : (0 : F) < Phi_hi * E_g := OrderedField.mul_pos hPhi_hi hEg
  have hPhi_Ehi_pos : (0 : F) < Phi_hi * E_hi :=
    OrderedField.mul_pos hPhi_hi (m93_lt_of_lt_of_le hEg hE_hi_ge)
  have hP_low_pos : (0 : F) < Phi_low * E_low := OrderedField.mul_pos hPhi_low hE_low
  have h_tail_pos : (0 : F) < (1 - R_mir) * (Phi_low * E_low) :=
    OrderedField.mul_pos (sub_pos_of_lt hR_lt1) hP_low_pos
  have hQ_R_pos : (0 : F) < m93_tpv_net_emitter_heat Phi_hi E_hi Phi_low E_low R_mir :=
    add_pos hPhi_Ehi_pos h_tail_pos
  have hQ_lt : m93_tpv_net_emitter_heat Phi_hi E_hi Phi_low E_low R_mir <
      m93_tpv_net_emitter_heat Phi_hi E_hi Phi_low E_low 0 := by
    rw [← m93_tpv_emitter_heat_conservation Phi_hi E_hi Phi_low E_low R_mir]
    exact m93_lt_add_of_pos_right _ (OrderedField.mul_pos hR_pos hP_low_pos)
  have h_eff_gt : m93_tpv_efficiency P_elec Phi_hi E_hi Phi_low E_low 0 <
      m93_tpv_efficiency P_elec Phi_hi E_hi Phi_low E_low R_mir := by
    unfold m93_tpv_efficiency
    have hQ0_pos : (0 : F) < m93_tpv_net_emitter_heat Phi_hi E_hi Phi_low E_low 0 :=
      OrderedField.lt_trans hQ_R_pos hQ_lt
    apply (m93_div_lt_iff_of_pos hQ0_pos).mpr
    have h_div := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hQ_lt hP_elec) (inv_pos hQ_R_pos)
    rw [mul_assoc P_elec _ (inv _), mul_inv_cancel (ne_of_gt hQ_R_pos), mul_one,
        mul_comm P_elec _, mul_assoc _ P_elec (inv _), ← div_eq_mul_inv P_elec _,
        mul_comm _ (P_elec / _)] at h_div
    exact h_div
  refine ⟨hQ_R_pos, hQ_lt, h_eff_gt, ?_⟩
  intro eps q_V _heps h_dE h_dR hqV_le h_dqV
  have h_carnot := m93_carnot_factor_properties hTc hThc
  have h_eta_eq : (1 : F) - T_c / T_h = m93_carnot_efficiency T_h T_c := h_carnot.1
  have h_eta_pos : (0 : F) < m93_carnot_efficiency T_h T_c := h_carnot.2.1
  have h_eta_le1 : m93_carnot_efficiency T_h T_c ≤ 1 := le_of_lt h_carnot.2.2
  have h_def := m93_tpv_carnot_deficit_identity
    (T_h := T_h) (T_c := T_c) (E_g := E_g) (q_V := q_V) (ne_of_gt hQ_R_pos)
  dsimp only at h_def
  show (0 : F) ≤ m93_carnot_efficiency T_h T_c -
        m93_tpv_efficiency (Phi_hi * q_V) Phi_hi E_hi Phi_low E_low R_mir ∧
      m93_carnot_efficiency T_h T_c -
        m93_tpv_efficiency (Phi_hi * q_V) Phi_hi E_hi Phi_low E_low R_mir < eps
  rw [h_def]
  rw [h_eta_eq] at hqV_le h_dqV
  have hdE_nn : (0 : F) ≤ E_hi - E_g := hyst_sub_nonneg_iff.mpr hE_hi_ge
  have hdV_nn : (0 : F) ≤ E_g * m93_carnot_efficiency T_h T_c - q_V :=
    hyst_sub_nonneg_iff.mpr hqV_le
  have h_num_nn : (0 : F) ≤ (m93_carnot_efficiency T_h T_c * (Phi_hi * (E_hi - E_g)) +
        m93_carnot_efficiency T_h T_c * ((1 - R_mir) * (Phi_low * E_low))) +
        Phi_hi * (E_g * m93_carnot_efficiency T_h T_c - q_V) :=
    add_nonneg
      (add_nonneg
        (mul_nonneg (le_of_lt h_eta_pos) (mul_nonneg (le_of_lt hPhi_hi) hdE_nn))
        (mul_nonneg (le_of_lt h_eta_pos) (le_of_lt h_tail_pos)))
      (mul_nonneg (le_of_lt hPhi_hi) hdV_nn)
  have hPhi_Eg_le_Q : Phi_hi * E_g ≤ m93_tpv_net_emitter_heat Phi_hi E_hi Phi_low E_low R_mir := by
    unfold m93_tpv_net_emitter_heat
    have h_sum := hyst_add_le_add
      (m93_mul_le_mul_of_nonneg_left hE_hi_ge (le_of_lt hPhi_hi)) (le_of_lt h_tail_pos)
    rw [add_zero] at h_sum; exact h_sum
  have h_step1 : ((m93_carnot_efficiency T_h T_c * (Phi_hi * (E_hi - E_g)) +
        m93_carnot_efficiency T_h T_c * ((1 - R_mir) * (Phi_low * E_low))) +
        Phi_hi * (E_g * m93_carnot_efficiency T_h T_c - q_V)) /
        m93_tpv_net_emitter_heat Phi_hi E_hi Phi_low E_low R_mir ≤
      ((m93_carnot_efficiency T_h T_c * (Phi_hi * (E_hi - E_g)) +
        m93_carnot_efficiency T_h T_c * ((1 - R_mir) * (Phi_low * E_low))) +
        Phi_hi * (E_g * m93_carnot_efficiency T_h T_c - q_V)) / (Phi_hi * E_g) := by
    apply (m93_div_le_iff_of_pos hQ_R_pos).mpr
    have h_div := m93_mul_le_mul_of_nonneg_right
      (m93_mul_le_mul_of_nonneg_left hPhi_Eg_le_Q h_num_nn) (le_of_lt (inv_pos hPhi_Eg_pos))
    rw [mul_assoc _ (Phi_hi * E_g) (inv (Phi_hi * E_g)),
        mul_inv_cancel (ne_of_gt hPhi_Eg_pos), mul_one,
        mul_comm _ (m93_tpv_net_emitter_heat Phi_hi E_hi Phi_low E_low R_mir),
        mul_assoc (m93_tpv_net_emitter_heat Phi_hi E_hi Phi_low E_low R_mir) _ _,
        ← div_eq_mul_inv _ (Phi_hi * E_g),
        mul_comm (m93_tpv_net_emitter_heat Phi_hi E_hi Phi_low E_low R_mir) _] at h_div
    exact h_div
  have ht1_le : m93_carnot_efficiency T_h T_c * (Phi_hi * (E_hi - E_g)) ≤ Phi_hi * (E_hi - E_g) := by
    have hm := m93_mul_le_mul_of_nonneg_right h_eta_le1 (mul_nonneg (le_of_lt hPhi_hi) hdE_nn)
    rw [one_mul] at hm; exact hm
  have ht2_le : m93_carnot_efficiency T_h T_c * ((1 - R_mir) * (Phi_low * E_low)) ≤
      (1 - R_mir) * (Phi_low * E_low) := by
    have hm := m93_mul_le_mul_of_nonneg_right h_eta_le1 (le_of_lt h_tail_pos)
    rw [one_mul] at hm; exact hm
  have h_step2 : ((m93_carnot_efficiency T_h T_c * (Phi_hi * (E_hi - E_g)) +
        m93_carnot_efficiency T_h T_c * ((1 - R_mir) * (Phi_low * E_low))) +
        Phi_hi * (E_g * m93_carnot_efficiency T_h T_c - q_V)) / (Phi_hi * E_g) ≤
      ((Phi_hi * (E_hi - E_g) + (1 - R_mir) * (Phi_low * E_low)) +
        Phi_hi * (E_g * m93_carnot_efficiency T_h T_c - q_V)) / (Phi_hi * E_g) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact m93_mul_le_mul_of_nonneg_right
      (hyst_add_le_add (hyst_add_le_add ht1_le ht2_le) (le_refl _))
      (le_of_lt (inv_pos hPhi_Eg_pos))
  have hPhi_ne : Phi_hi ≠ 0 := ne_of_gt hPhi_hi
  have hEg_ne : E_g ≠ 0 := ne_of_gt hEg
  have hb1 : (Phi_hi * (E_hi - E_g)) / (Phi_hi * E_g) < eps / 3 := by
    rw [m93_mul_div_mul_left (E_hi - E_g) E_g hPhi_ne hEg_ne]
    exact (m93_div_lt_iff_of_pos hEg).mpr h_dE
  have hb2 : ((1 - R_mir) * (Phi_low * E_low)) / (Phi_hi * E_g) < eps / 3 :=
    (m93_div_lt_iff_of_pos hPhi_Eg_pos).mpr h_dR
  have hb3 : (Phi_hi * (E_g * m93_carnot_efficiency T_h T_c - q_V)) / (Phi_hi * E_g) < eps / 3 := by
    rw [m93_mul_div_mul_left _ E_g hPhi_ne hEg_ne]
    exact (m93_div_lt_iff_of_pos hEg).mpr h_dqV
  have h_thirds : (eps / (3 : F) + eps / (3 : F)) + eps / (3 : F) = eps := by
    have h3 : (eps / (3 : F) + eps / (3 : F)) + eps / (3 : F) = (3 : F) * (eps / (3 : F)) := by
      calc (eps / (3 : F) + eps / (3 : F)) + eps / (3 : F)
        _ = (2 : F) * (eps / (3 : F)) + (1 : F) * (eps / (3 : F)) := by rw [m93_two_mul, one_mul]
        _ = ((2 : F) + 1) * (eps / (3 : F)) := (add_mul 2 1 _).symm
        _ = (3 : F) * (eps / (3 : F)) := rfl
    rw [h3, mul_div_cancel_left eps (ne_of_gt three_pos)]
  have h_sum_lt : ((Phi_hi * (E_hi - E_g) + (1 - R_mir) * (Phi_low * E_low)) +
        Phi_hi * (E_g * m93_carnot_efficiency T_h T_c - q_V)) / (Phi_hi * E_g) < eps := by
    rw [m93_add_div, m93_add_div]
    have hlt := m93_add_lt_add (m93_add_lt_add hb1 hb2) hb3
    rw [h_thirds] at hlt; exact hlt
  exact ⟨m93_div_nonneg h_num_nn hQ_R_pos,
         m93_lt_of_le_of_lt (hyst_le_trans h_step1 h_step2) h_sum_lt⟩

/-! ### Part 4: Two-Step Intermediate-Band (`IBSC`) Pure Sub-Bandgap Up-Conversion -/

/-- DC electrical power extracted by an Intermediate-Band Solar Cell (`IBSC`) under
    current-matched two-step sequential sub-bandgap pumping flux `Phi_12` at voltage `q_V`. -/
def m93_ibsc_elec_power (Phi_12 q_V : F) : F := Phi_12 * q_V

/-- Total two-photon sub-bandgap incident optical power `Phi_12 * E_1 + Phi_12 * E_2`. -/
def m93_ibsc_two_photon_input_power (Phi_12 E_1 E_2 : F) : F := Phi_12 * E_1 + Phi_12 * E_2

/-- Complementary mid-gap intermediate-band partition: for `0 < E_1 < E_g` and `E_2 = E_g - E_1`,
    BOTH transition photon energies `E_1` and `E_2` are strictly positive and strictly below `E_g`,
    while summing identically to the main host bandgap `E_1 + E_2 = E_g`. -/
theorem m93_ibsc_subbandgap_energy_split {E_g E_1 E_2 : F}
    (hE1_pos : (0 : F) < E_1) (hE1_lt : E_1 < E_g) (hE2_def : E_2 = E_g - E_1) :
    (0 : F) < E_2 ∧ (0 : F) < E_g ∧ E_2 < E_g ∧ E_1 + E_2 = E_g := by
  have hE2_pos : (0 : F) < E_2 := by rw [hE2_def]; exact sub_pos_of_lt hE1_lt
  have hE2_lt : E_2 < E_g := by
    rw [hE2_def]
    have h_neg : -E_1 < 0 := by
      have h0 : -E_1 + 0 < -E_1 + E_1 := OrderedField.add_lt_add_left hE1_pos (-E_1)
      rw [add_zero, neg_add_cancel] at h0; exact h0
    have h1 : E_g + (-E_1) < E_g + 0 := OrderedField.add_lt_add_left h_neg E_g
    rw [add_zero, ← sub_eq_add_neg] at h1; exact h1
  exact ⟨hE2_pos, OrderedField.lt_trans hE1_pos hE1_lt, hE2_lt, by rw [hE2_def, add_comm E_1 (E_g - E_1), sub_add_cancel]⟩

/-- **Flagship Theorem 93.3 (`invented_m93_two_step_intermediate_band_pure_subbandgap_electricity_generation`)**:
    Electricity from `100%` sub-bandgap light via an isolated mid-gap Intermediate Band
    (`0 < E_1 < E_g`, `E_2 = E_g - E_1`):
    1. Both photon energies `E_1 < E_g` and `0 < E_2 < E_g` lie strictly below `E_g`, so a standard
       single-junction `E_g` absorber generates identically `0` electrical power from the entire
       bichromatic sub-bandgap illumination;
    2. Whenever hot-source temperature satisfies `E_g * (T_c / T_h) < E_1` and `E_g * (T_c / T_h) < E_2`
       (`0 < T_c < T_h`), the reversible Carnot voltage limit `q_V_lim = E_g * (1 - T_c / T_h)`
       strictly up-converts above **BOTH** individual photon energies (`E_1 < q_V_lim` and `E_2 < q_V_lim`),
       and any operating voltage `q_V` (`E_1 < q_V ≤ q_V_lim`, e.g. `q_V = q_V_lim`) generates strictly
       positive DC power `0 < P_IBSC = Phi_12 * q_V` from pure sub-bandgap light;
    3. First-Law two-photon energy is strictly conserved:
       `Phi_12 * E_1 + Phi_12 * E_2 = Phi_12 * E_g` and `P_IBSC < Phi_12 * E_g`! -/
theorem invented_m93_two_step_intermediate_band_pure_subbandgap_electricity_generation
    [DecidableRel (fun a b : F => a < b)]
    {E_g E_1 E_2 Phi_12 T_h T_c q_V : F}
    (hE1_pos : (0 : F) < E_1) (hE1_lt : E_1 < E_g) (hE2_def : E_2 = E_g - E_1)
    (hPhi : (0 : F) < Phi_12)
    (hTc : (0 : F) < T_c) (hThc : T_c < T_h)
    (h_hot1 : E_g * (T_c / T_h) < E_1) (h_hot2 : E_g * (T_c / T_h) < E_2)
    (hqV_gt1 : E_1 < q_V) (hqV_le_lim : q_V ≤ E_g * (1 - T_c / T_h)) :
    let q_V_lim := E_g * (1 - T_c / T_h)
    let P_IBSC  := m93_ibsc_elec_power Phi_12 q_V
    ((0 : F) < E_2 ∧ E_1 < E_g ∧ E_2 < E_g) ∧
    (m93_single_junction_band_elec_power E_g q_V Phi_12 E_1 +
      m93_single_junction_band_elec_power E_g q_V Phi_12 E_2 = 0) ∧
    (E_1 < q_V_lim ∧ E_2 < q_V_lim) ∧
    ((0 : F) < P_IBSC ∧ Phi_12 * E_1 < P_IBSC) ∧
    (m93_ibsc_two_photon_input_power Phi_12 E_1 E_2 = Phi_12 * E_g) ∧
    (P_IBSC < Phi_12 * E_g) := by
  dsimp only
  have h_split := m93_ibsc_subbandgap_energy_split hE1_pos hE1_lt hE2_def
  have hE2_pos : (0 : F) < E_2 := h_split.1
  have hE2_lt : E_2 < E_g := h_split.2.2.1
  have h_sum_Eg : E_1 + E_2 = E_g := h_split.2.2.2
  have hEg_pos : (0 : F) < E_g := OrderedField.lt_trans hE1_pos hE1_lt
  have h_sj_zero : m93_single_junction_band_elec_power E_g q_V Phi_12 E_1 +
        m93_single_junction_band_elec_power E_g q_V Phi_12 E_2 = 0 := by
    unfold m93_single_junction_band_elec_power m93_step_quantum_yield
    rw [if_pos hE1_lt, if_pos hE2_lt, mul_zero, zero_mul, zero_add]
  have h_lim_expand : E_g * (1 - T_c / T_h) = E_g - E_g * (T_c / T_h) := by rw [mul_sub, mul_one]
  have h_E1_lt_lim : E_1 < E_g * (1 - T_c / T_h) := by
    rw [h_lim_expand]
    apply lt_of_sub_pos
    rw [sub_eq_add_neg (E_g - E_g * (T_c / T_h)) E_1,
        sub_eq_add_neg E_g (E_g * (T_c / T_h)),
        add_assoc E_g _ (-E_1), add_comm _ (-E_1),
        ← add_assoc E_g (-E_1) _, ← sub_eq_add_neg E_g E_1, ← hE2_def, ← sub_eq_add_neg]
    exact sub_pos_of_lt h_hot2
  have h_E2_lt_lim : E_2 < E_g * (1 - T_c / T_h) := by
    rw [h_lim_expand]
    apply lt_of_sub_pos
    have h_E1_eq : E_g - E_2 = E_1 := by rw [← h_sum_Eg, add_sub_cancel]
    rw [sub_eq_add_neg (E_g - E_g * (T_c / T_h)) E_2,
        sub_eq_add_neg E_g (E_g * (T_c / T_h)),
        add_assoc E_g _ (-E_2), add_comm _ (-E_2),
        ← add_assoc E_g (-E_2) _, ← sub_eq_add_neg E_g E_2, h_E1_eq, ← sub_eq_add_neg]
    exact sub_pos_of_lt h_hot1
  have h_in_eq : m93_ibsc_two_photon_input_power Phi_12 E_1 E_2 = Phi_12 * E_g := by
    unfold m93_ibsc_two_photon_input_power; rw [← mul_add, h_sum_Eg]
  have h_carnot := m93_carnot_factor_properties hTc hThc
  have h_lim_lt_Eg : E_g * (1 - T_c / T_h) < E_g := by
    rw [h_carnot.1]
    have hm := mul_lt_mul_of_pos_left h_carnot.2.2 hEg_pos
    rw [mul_one] at hm; exact hm
  exact ⟨⟨hE2_pos, hE1_lt, hE2_lt⟩, h_sj_zero, ⟨h_E1_lt_lim, h_E2_lt_lim⟩,
         ⟨OrderedField.mul_pos hPhi (OrderedField.lt_trans hE1_pos hqV_gt1),
          mul_lt_mul_of_pos_left hqV_gt1 hPhi⟩,
         h_in_eq,
         mul_lt_mul_of_pos_left (m93_lt_of_le_of_lt hqV_le_lim h_lim_lt_Eg) hPhi⟩

/-! ### Part 5: Two-Junction Spectral-Splitting Tandem & `K`-Junction Polychromatic Stack -/

/-- Electrical power of a low-bandgap (`E_g = E_1`) single-junction cell under two-color
    illumination `(Phi_1 at E_1, Phi_2 at E_2)`: absorbs both fluxes at thermalized energy `alpha_c * E_1`. -/
def m93_two_color_single_low_power (Phi_1 Phi_2 alpha_c E_1 : F) : F := (Phi_1 + Phi_2) * alpha_c * E_1

/-- Electrical power of a high-bandgap (`E_g = E_2`) single-junction cell under two-color
    illumination: transmits `Phi_1` unabsorbed and extracts `Phi_2 * alpha_c * E_2`. -/
def m93_two_color_single_high_power (Phi_2 alpha_c E_2 : F) : F := Phi_2 * alpha_c * E_2

/-- Electrical power of a 2-junction spectral-splitting tandem (`E_g2 = E_2` top + `E_g1 = E_1` bottom):
    `P_tandem = (Phi_1 * E_1 + Phi_2 * E_2) * alpha_c`. -/
def m93_two_junction_tandem_power (Phi_1 E_1 Phi_2 E_2 alpha_c : F) : F :=
  (Phi_1 * E_1 + Phi_2 * E_2) * alpha_c

/-- **Flagship Theorem 93.4 (`invented_m93_two_junction_tandem_strict_dominance_over_best_single_junction`)**:
    For any two-color spectrum (`Phi_1 > 0` at `E_1`, `Phi_2 > 0` at `E_2` with `0 < E_1 < E_2`
    and voltage factor `alpha_c > 0`):
    1. `P_tandem - P_single_low = Phi_2 * (E_2 - E_1) * alpha_c > 0` (eliminating high-photon thermalization);
    2. `P_tandem - P_single_high = Phi_1 * E_1 * alpha_c > 0` (harvesting transmitted low-energy photons);
    3. Consequently `maxF P_single_low P_single_high < P_tandem` — the 2-junction tandem strictly
       dominates the **best** possible single-junction cell! -/
theorem invented_m93_two_junction_tandem_strict_dominance_over_best_single_junction
    [DecidableRel (fun a b : F => a < b)]
    {Phi_1 Phi_2 E_1 E_2 alpha_c : F}
    (hPhi1 : (0 : F) < Phi_1) (hPhi2 : (0 : F) < Phi_2)
    (hE1 : (0 : F) < E_1) (hE12 : E_1 < E_2) (hAlpha : (0 : F) < alpha_c) :
    let P_low    := m93_two_color_single_low_power Phi_1 Phi_2 alpha_c E_1
    let P_high   := m93_two_color_single_high_power Phi_2 alpha_c E_2
    let P_tandem := m93_two_junction_tandem_power Phi_1 E_1 Phi_2 E_2 alpha_c
    (P_tandem - P_low = Phi_2 * (E_2 - E_1) * alpha_c) ∧
    ((0 : F) < Phi_2 * (E_2 - E_1) * alpha_c ∧ P_low < P_tandem) ∧
    (P_tandem - P_high = Phi_1 * E_1 * alpha_c) ∧
    ((0 : F) < Phi_1 * E_1 * alpha_c ∧ P_high < P_tandem) ∧
    (maxF P_low P_high < P_tandem) := by
  dsimp only
  have h_diff_low : m93_two_junction_tandem_power Phi_1 E_1 Phi_2 E_2 alpha_c -
        m93_two_color_single_low_power Phi_1 Phi_2 alpha_c E_1 =
      Phi_2 * (E_2 - E_1) * alpha_c := by
    unfold m93_two_junction_tandem_power m93_two_color_single_low_power
    have h_low_rew : (Phi_1 + Phi_2) * alpha_c * E_1 = (Phi_1 * E_1 + Phi_2 * E_1) * alpha_c := by
      rw [mul_assoc (Phi_1 + Phi_2) alpha_c E_1, mul_comm alpha_c E_1,
          ← mul_assoc (Phi_1 + Phi_2) E_1 alpha_c, add_mul Phi_1 Phi_2 E_1]
    rw [h_low_rew, ← sub_mul, sub_eq_add_neg (Phi_1 * E_1 + Phi_2 * E_2), neg_add,
        add_add_add_comm (Phi_1 * E_1) (Phi_2 * E_2) (-(Phi_1 * E_1)) (-(Phi_2 * E_1)),
        add_neg_cancel (Phi_1 * E_1), zero_add, ← sub_eq_add_neg, ← mul_sub]
  have h_gain_low_pos : (0 : F) < Phi_2 * (E_2 - E_1) * alpha_c :=
    OrderedField.mul_pos (OrderedField.mul_pos hPhi2 (sub_pos_of_lt hE12)) hAlpha
  have h_lt_low : m93_two_color_single_low_power Phi_1 Phi_2 alpha_c E_1 <
      m93_two_junction_tandem_power Phi_1 E_1 Phi_2 E_2 alpha_c := by
    apply lt_of_sub_pos; rw [h_diff_low]; exact h_gain_low_pos
  have h_diff_high : m93_two_junction_tandem_power Phi_1 E_1 Phi_2 E_2 alpha_c -
        m93_two_color_single_high_power Phi_2 alpha_c E_2 =
      Phi_1 * E_1 * alpha_c := by
    unfold m93_two_junction_tandem_power m93_two_color_single_high_power
    rw [mul_assoc Phi_2 alpha_c E_2, mul_comm alpha_c E_2, ← mul_assoc Phi_2 E_2 alpha_c,
        add_mul (Phi_1 * E_1) (Phi_2 * E_2) alpha_c, add_sub_cancel]
  have h_gain_high_pos : (0 : F) < Phi_1 * E_1 * alpha_c :=
    OrderedField.mul_pos (OrderedField.mul_pos hPhi1 hE1) hAlpha
  have h_lt_high : m93_two_color_single_high_power Phi_2 alpha_c E_2 <
      m93_two_junction_tandem_power Phi_1 E_1 Phi_2 E_2 alpha_c := by
    apply lt_of_sub_pos; rw [h_diff_high]; exact h_gain_high_pos
  have h_max_lt : maxF (m93_two_color_single_low_power Phi_1 Phi_2 alpha_c E_1)
           (m93_two_color_single_high_power Phi_2 alpha_c E_2) <
      m93_two_junction_tandem_power Phi_1 E_1 Phi_2 E_2 alpha_c := by
    unfold maxF
    cases (inferInstance : Decidable
        (m93_two_color_single_low_power Phi_1 Phi_2 alpha_c E_1 <
         m93_two_color_single_high_power Phi_2 alpha_c E_2)) with
    | isTrue h => rw [if_pos h]; exact h_lt_high
    | isFalse h => rw [if_neg h]; exact h_lt_low
  exact ⟨h_diff_low, ⟨h_gain_low_pos, h_lt_low⟩,
         h_diff_high, ⟨h_gain_high_pos, h_lt_high⟩, h_max_lt⟩

/-- Total incident optical power across an `N`-band polychromatic spectrum `(Phi, E_band)`. -/
def m93_polychromatic_incident_power (N : Nat) (Phi E_band : Fin N → F) : F :=
  finSum N (fun k => Phi k * E_band k)

/-- Total inter-band lattice phonon thermalization heat across an `N`-junction stack with subcell
    bandgaps `E_cell_gap k` receiving band photon energies `E_photon k`. -/
def m93_k_junction_thermalization_heat
    (N : Nat) (Phi E_photon E_cell_gap : Fin N → F) : F :=
  finSum N (fun k => Phi k * (E_photon k - E_cell_gap k))

/-- Total electrical power extracted by an `N`-junction stack operating at Carnot voltage factor
    `alpha_Carnot` across subcell bandgaps `E_cell_gap`. -/
def m93_k_junction_extracted_power
    (N : Nat) (alpha_Carnot : F) (Phi E_cell_gap : Fin N → F) : F :=
  finSum N (fun k => Phi k * (alpha_Carnot * E_cell_gap k))

/-- General `N`-band polychromatic First-Law partition into inter-band thermalization heat,
    extracted electrical work, and reversible Carnot ambient cold-sink heat rejection. -/
theorem m93_k_junction_general_power_partition
    (N : Nat) (alpha_Carnot : F) (Phi E_photon E_cell_gap : Fin N → F) :
    m93_polychromatic_incident_power N Phi E_photon =
      m93_k_junction_thermalization_heat N Phi E_photon E_cell_gap +
      m93_k_junction_extracted_power N alpha_Carnot Phi E_cell_gap +
      (1 - alpha_Carnot) * finSum N (fun k => Phi k * E_cell_gap k) := by
  unfold m93_polychromatic_incident_power
    m93_k_junction_thermalization_heat m93_k_junction_extracted_power
  rw [mul_finSum N (1 - alpha_Carnot), ← finSum_add, ← finSum_add]
  apply finSum_congr
  intro k
  have h_gap_split : Phi k * (alpha_Carnot * E_cell_gap k) + (1 - alpha_Carnot) * (Phi k * E_cell_gap k) =
      Phi k * E_cell_gap k := by
    rw [← mul_assoc (Phi k) alpha_Carnot (E_cell_gap k), mul_comm (Phi k) alpha_Carnot,
        mul_assoc alpha_Carnot (Phi k) (E_cell_gap k), ← add_mul,
        add_comm alpha_Carnot (1 - alpha_Carnot), sub_add_cancel 1 alpha_Carnot, one_mul]
  rw [add_assoc (Phi k * (E_photon k - E_cell_gap k)) _ _, h_gap_split,
      ← mul_add (Phi k) (E_photon k - E_cell_gap k) (E_cell_gap k), sub_add_cancel]

/-- **Flagship Theorem 93.5 (`invented_m93_arbitrary_k_junction_polychromatic_zero_thermalization_attainment`)**:
    Inductive `N`-junction polychromatic spectral-splitting breakthrough:
    matching each subcell bandgap `E_cell_gap k = E_band k` across an arbitrary `N`-band spectrum
    (`Phi E_band : Fin N → F`):
    1. Eliminates **`100%` of inter-band thermalization heat**: `Q_therm = 0`;
    2. Extracts `P_stack = alpha_Carnot * finSum N (fun k => Phi k * E_band k)`;
    3. For any active non-negative spectrum (`∀ k, 0 ≤ Phi k * E_band k` and `0 < Phi k0 * E_band k0`
       for at least one band `k0 : Fin N`), achieves exact polychromatic Carnot efficiency
       `P_stack / P_inc = alpha_Carnot`! -/
theorem invented_m93_arbitrary_k_junction_polychromatic_zero_thermalization_attainment
    (N : Nat) (alpha_Carnot : F) (Phi E_band : Fin N → F) :
    (m93_k_junction_thermalization_heat N Phi E_band E_band = 0) ∧
    (m93_k_junction_extracted_power N alpha_Carnot Phi E_band =
      alpha_Carnot * finSum N (fun k => Phi k * E_band k)) ∧
    ((∀ k : Fin N, (0 : F) ≤ Phi k * E_band k) →
      ∀ k0 : Fin N, (0 : F) < Phi k0 * E_band k0 →
      (0 : F) < m93_polychromatic_incident_power N Phi E_band ∧
      m93_k_junction_extracted_power N alpha_Carnot Phi E_band /
        m93_polychromatic_incident_power N Phi E_band = alpha_Carnot) := by
  have h_zero_therm : m93_k_junction_thermalization_heat N Phi E_band E_band = 0 := by
    unfold m93_k_junction_thermalization_heat
    calc finSum N (fun k => Phi k * (E_band k - E_band k))
      _ = finSum N (fun _ => (0 : F)) := finSum_congr (fun k => by rw [sub_self, mul_zero])
      _ = 0 := finSum_zero N
  have h_power : m93_k_junction_extracted_power N alpha_Carnot Phi E_band =
      alpha_Carnot * finSum N (fun k => Phi k * E_band k) := by
    unfold m93_k_junction_extracted_power
    rw [mul_finSum N alpha_Carnot]
    exact finSum_congr (fun k => by
      rw [← mul_assoc (Phi k) alpha_Carnot (E_band k),
          mul_comm (Phi k) alpha_Carnot, mul_assoc alpha_Carnot (Phi k) (E_band k)])
  refine ⟨h_zero_therm, h_power, ?_⟩
  intro h_nn k0 hk0
  unfold m93_polychromatic_incident_power
  have h_inc_pos := finSum_pos_of_pos_at N (fun k => Phi k * E_band k) h_nn k0 hk0
  exact ⟨h_inc_pos, by rw [h_power, mul_div_cancel_right alpha_Carnot (ne_of_gt h_inc_pos)]⟩

/-! ### Part 6: Hot-Carrier Isentropic Contacts, Near-Field Evanescent `TPV`, & `MEG` Carrier Doubling -/

/-- Ross–Nozik isentropic energy-selective contact terminal voltage `q_V_HC` for extracting
    hot carriers at elevated electron temperature `T_hot_e` and quasi-Fermi splitting `mu_hot`
    through a narrow resonant-tunneling barrier at `E_extract` into cold leads at `T_lattice`:
    `q_V_HC = E_extract * ((T_hot_e - T_lattice) / T_hot_e) + mu_hot * (T_lattice / T_hot_e)`. -/
def m93_hot_carrier_isentropic_voltage (E_extract mu_hot T_hot_e T_lattice : F) : F :=
  E_extract * ((T_hot_e - T_lattice) / T_hot_e) + mu_hot * (T_lattice / T_hot_e)

/-- Exact zero-entropy-generation (isentropic) condition across a monoenergetic resonant-tunneling
    contact at energy `E_extract`: hot-gas entropy removed per carrier `(E_extract - mu_hot) / T_hot_e`
    equals cold-contact entropy delivered `(E_extract - q_V_HC) / T_lattice` identically. -/
theorem m93_hot_carrier_contact_zero_entropy_jump
    {E_extract mu_hot T_hot_e T_lattice : F}
    (hTe : T_hot_e ≠ 0) (hTL : T_lattice ≠ 0) :
    (E_extract - m93_hot_carrier_isentropic_voltage E_extract mu_hot T_hot_e T_lattice) /
      T_lattice =
    (E_extract - mu_hot) / T_hot_e := by
  unfold m93_hot_carrier_isentropic_voltage
  have h_carnot_split : (T_hot_e - T_lattice) / T_hot_e = 1 - T_lattice / T_hot_e := by
    rw [m93_sub_div, div_eq_mul_inv T_hot_e T_hot_e, mul_inv_cancel hTe]
  have h_num : E_extract - (E_extract * ((T_hot_e - T_lattice) / T_hot_e) +
        mu_hot * (T_lattice / T_hot_e)) =
      ((E_extract - mu_hot) / T_hot_e) * T_lattice := by
    rw [h_carnot_split, mul_sub E_extract 1 (T_lattice / T_hot_e), mul_one]
    calc E_extract - ((E_extract - E_extract * (T_lattice / T_hot_e)) +
            mu_hot * (T_lattice / T_hot_e))
      _ = (E_extract - (E_extract - E_extract * (T_lattice / T_hot_e))) -
            mu_hot * (T_lattice / T_hot_e) := by
          rw [sub_eq_add_neg, neg_add, ← add_assoc, ← sub_eq_add_neg, ← sub_eq_add_neg]
      _ = (E_extract - mu_hot) * (T_lattice / T_hot_e) := by
          rw [sub_eq_add_neg E_extract (E_extract - E_extract * (T_lattice / T_hot_e)), neg_sub,
              add_comm E_extract (E_extract * (T_lattice / T_hot_e) - E_extract),
              sub_add_cancel, ← sub_mul]
      _ = ((E_extract - mu_hot) / T_hot_e) * T_lattice := by
          rw [div_eq_mul_inv T_lattice T_hot_e,
              ← mul_assoc (E_extract - mu_hot) T_lattice (inv T_hot_e),
              mul_comm (E_extract - mu_hot) T_lattice,
              mul_assoc T_lattice (E_extract - mu_hot) (inv T_hot_e),
              ← div_eq_mul_inv (E_extract - mu_hot) T_hot_e, mul_comm T_lattice _]
  rw [h_num, mul_div_cancel_right _ hTL]

/-- **Flagship Theorem 93.6 (`invented_m93_hot_carrier_energy_selective_contact_isentropic_extraction`)**:
    Extracting unthermalized hot carriers (`0 < T_lattice < T_hot_e`) across narrow energy-selective
    resonant-tunneling contacts at `E_extract > E_g > 0`:
    1. Achieves exact isentropic contact transfer (`Δs_contact = 0`);
    2. Recovers strictly positive excess kinetic energy `(E_extract - E_g) * ((T_hot_e - T_lattice) / T_hot_e) > 0`
       above band-edge extraction `q_V_HC(E_g)` before optical-phonon emission;
    3. Strictly obeys the hot-electron-gas Carnot bound: the incremental kinetic-to-electrical
       conversion ratio `(q_V_HC(E_extract) - q_V_HC(E_g)) / (E_extract - E_g)` equals
       `(T_hot_e - T_lattice) / T_hot_e < 1` (and for `mu_hot ≤ 0`, `q_V_HC(E_extract) / E_extract ≤ (T_hot_e - T_lattice) / T_hot_e`)! -/
theorem invented_m93_hot_carrier_energy_selective_contact_isentropic_extraction
    {E_g E_extract mu_hot T_hot_e T_lattice : F}
    (hEg : (0 : F) < E_g) (hE_ext : E_g < E_extract)
    (hTL : (0 : F) < T_lattice) (hTe_gt : T_lattice < T_hot_e) :
    let q_V_ext  := m93_hot_carrier_isentropic_voltage E_extract mu_hot T_hot_e T_lattice
    let q_V_edge := m93_hot_carrier_isentropic_voltage E_g mu_hot T_hot_e T_lattice
    let eta_hot  := (T_hot_e - T_lattice) / T_hot_e
    ((E_extract - q_V_ext) / T_lattice - (E_extract - mu_hot) / T_hot_e = 0) ∧
    (q_V_ext - q_V_edge = (E_extract - E_g) * eta_hot) ∧
    ((0 : F) < E_extract - E_g ∧ (0 : F) < q_V_ext - q_V_edge ∧ q_V_edge < q_V_ext) ∧
    ((q_V_ext - q_V_edge) / (E_extract - E_g) = eta_hot ∧ (0 : F) < eta_hot ∧ eta_hot < 1) ∧
    (mu_hot ≤ 0 → q_V_ext / E_extract ≤ eta_hot) := by
  dsimp only
  have hTe : (0 : F) < T_hot_e := OrderedField.lt_trans hTL hTe_gt
  have h_isen : (E_extract - m93_hot_carrier_isentropic_voltage E_extract mu_hot T_hot_e T_lattice) /
        T_lattice - (E_extract - mu_hot) / T_hot_e = 0 := by
    rw [m93_hot_carrier_contact_zero_entropy_jump (ne_of_gt hTe) (ne_of_gt hTL), sub_self]
  have h_diff : m93_hot_carrier_isentropic_voltage E_extract mu_hot T_hot_e T_lattice -
        m93_hot_carrier_isentropic_voltage E_g mu_hot T_hot_e T_lattice =
      (E_extract - E_g) * ((T_hot_e - T_lattice) / T_hot_e) := by
    unfold m93_hot_carrier_isentropic_voltage
    rw [sub_eq_add_neg, neg_add,
        add_add_add_comm (E_extract * _) (mu_hot * _) (-(E_g * _)) (-(mu_hot * _)),
        add_neg_cancel (mu_hot * (T_lattice / T_hot_e)), add_zero,
        ← sub_eq_add_neg, ← sub_mul]
  have h_carnot := m93_carnot_factor_properties hTL hTe_gt
  have hdE_pos : (0 : F) < E_extract - E_g := sub_pos_of_lt hE_ext
  have h_gain_pos : (0 : F) < m93_hot_carrier_isentropic_voltage E_extract mu_hot T_hot_e T_lattice -
        m93_hot_carrier_isentropic_voltage E_g mu_hot T_hot_e T_lattice := by
    rw [h_diff]; exact OrderedField.mul_pos hdE_pos h_carnot.2.1
  have h_ratio : (m93_hot_carrier_isentropic_voltage E_extract mu_hot T_hot_e T_lattice -
        m93_hot_carrier_isentropic_voltage E_g mu_hot T_hot_e T_lattice) /
      (E_extract - E_g) = (T_hot_e - T_lattice) / T_hot_e := by
    rw [h_diff, mul_comm (E_extract - E_g) _, mul_div_cancel_right _ (ne_of_gt hdE_pos)]
  have h_mu_bound : mu_hot ≤ 0 →
      m93_hot_carrier_isentropic_voltage E_extract mu_hot T_hot_e T_lattice / E_extract ≤
        (T_hot_e - T_lattice) / T_hot_e := by
    intro hmu_le
    apply (m93_div_le_iff_of_pos (OrderedField.lt_trans hEg hE_ext)).mpr
    rw [mul_comm ((T_hot_e - T_lattice) / T_hot_e) E_extract]
    unfold m93_hot_carrier_isentropic_voltage
    have h_term_np : mu_hot * (T_lattice / T_hot_e) ≤ 0 := by
      have hm := m93_mul_le_mul_of_nonneg_right hmu_le (le_of_lt (div_pos hTL hTe))
      rw [zero_mul] at hm; exact hm
    have h_sum := hyst_add_le_add
      (le_refl (E_extract * ((T_hot_e - T_lattice) / T_hot_e))) h_term_np
    rw [add_zero] at h_sum; exact h_sum
  exact ⟨h_isen, h_diff, ⟨hdE_pos, h_gain_pos, lt_of_sub_pos h_gain_pos⟩,
         ⟨h_ratio, h_carnot.2.1, h_carnot.2.2⟩, h_mu_bound⟩

/-- Far-field Planckian blackbody radiative `TPV` electrical power density `G_rad_0 * delta_planck * alpha_eff`. -/
def m93_far_field_tpv_power (G_rad_0 delta_planck alpha_eff : F) : F := (G_rad_0 * delta_planck) * alpha_eff

/-- Near-field evanescent radiative heat flux across vacuum gap `d` relative to thermal wavelength `lambda_th`:
    enhanced by dielectric evanescent mode density `sq n_eff` when `d < lambda_th`. -/
def m93_near_field_evanescent_heat_flux [DecidableRel (fun a b : F => a < b)]
    (d lambda_th n_eff G_rad_0 delta_planck : F) : F :=
  (if d < lambda_th then sq n_eff else 1) * (G_rad_0 * delta_planck)

/-- Near-field evanescent `TPV` electrical power density at gap `d` and conversion efficiency `alpha_eff`. -/
def m93_near_field_evanescent_tpv_power [DecidableRel (fun a b : F => a < b)]
    (d lambda_th n_eff G_rad_0 delta_planck alpha_eff : F) : F :=
  m93_near_field_evanescent_heat_flux d lambda_th n_eff G_rad_0 delta_planck * alpha_eff

/-- Dielectric refractive-index squaring lemma: `1 < n_eff → 1 < sq n_eff`. -/
private theorem m93_sq_gt_one_of_gt_one {n_eff : F} (hn : (1 : F) < n_eff) : (1 : F) < sq n_eff := by
  unfold sq
  have hn_pos : (0 : F) < n_eff := OrderedField.lt_trans OrderedField.zero_lt_one hn
  have h1 : (1 : F) < n_eff * 1 := by rw [mul_one]; exact hn
  exact OrderedField.lt_trans h1 (mul_lt_mul_of_pos_left hn hn_pos)

/-- **Flagship Theorem 93.7 (`invented_m93_near_field_evanescent_tpv_super_planckian_power_density_multiplication`)**:
    Sub-wavelength near-field evanescent `TPV` (`d < lambda_th`) with high-index dielectric medium
    `n_eff > 1`:
    1. Multiplies radiative transfer and electrical power density by `sq n_eff > 1`:
       `P_near = sq n_eff * P_far > P_far` (with super-Planckian excess `(sq n_eff - 1) * P_far > 0`);
    2. Preserves exact `TPV` conversion efficiency `P_near / Q_near = P_far / Q_far = alpha_eff ≤ (T_h - T_c) / T_h`! -/
theorem invented_m93_near_field_evanescent_tpv_super_planckian_power_density_multiplication
    [DecidableRel (fun a b : F => a < b)]
    {d lambda_th n_eff G_rad_0 delta_planck alpha_eff T_h T_c : F}
    (hd_lt : d < lambda_th) (hn : (1 : F) < n_eff)
    (hG : (0 : F) < G_rad_0) (hDelta : (0 : F) < delta_planck)
    (hAlpha_pos : (0 : F) < alpha_eff)
    (hAlpha_carnot : alpha_eff ≤ (T_h - T_c) / T_h) :
    let P_far  := m93_far_field_tpv_power G_rad_0 delta_planck alpha_eff
    let P_near := m93_near_field_evanescent_tpv_power d lambda_th n_eff G_rad_0 delta_planck alpha_eff
    let Q_far  := G_rad_0 * delta_planck
    let Q_near := m93_near_field_evanescent_heat_flux d lambda_th n_eff G_rad_0 delta_planck
    ((1 : F) < sq n_eff) ∧
    (P_near = sq n_eff * P_far) ∧
    (P_near - P_far = (sq n_eff - 1) * P_far ∧ P_far < P_near) ∧
    (P_near / Q_near = alpha_eff ∧ P_far / Q_far = alpha_eff) ∧
    (P_near / Q_near ≤ (T_h - T_c) / T_h) := by
  dsimp only
  have h_sq_gt1 : (1 : F) < sq n_eff := m93_sq_gt_one_of_gt_one hn
  have h_sq_pos : (0 : F) < sq n_eff := OrderedField.lt_trans OrderedField.zero_lt_one h_sq_gt1
  have hQ_far_pos : (0 : F) < G_rad_0 * delta_planck := OrderedField.mul_pos hG hDelta
  have hQ_far_ne : G_rad_0 * delta_planck ≠ 0 := ne_of_gt hQ_far_pos
  have hP_far_pos : (0 : F) < m93_far_field_tpv_power G_rad_0 delta_planck alpha_eff :=
    OrderedField.mul_pos hQ_far_pos hAlpha_pos
  have hP_scale : m93_near_field_evanescent_tpv_power d lambda_th n_eff G_rad_0 delta_planck alpha_eff =
      sq n_eff * m93_far_field_tpv_power G_rad_0 delta_planck alpha_eff := by
    unfold m93_near_field_evanescent_tpv_power
      m93_near_field_evanescent_heat_flux m93_far_field_tpv_power
    rw [if_pos hd_lt, mul_assoc]
  have h_diff : m93_near_field_evanescent_tpv_power d lambda_th n_eff G_rad_0 delta_planck alpha_eff -
        m93_far_field_tpv_power G_rad_0 delta_planck alpha_eff =
      (sq n_eff - 1) * m93_far_field_tpv_power G_rad_0 delta_planck alpha_eff := by
    rw [hP_scale, sub_mul, one_mul]
  have h_lt : m93_far_field_tpv_power G_rad_0 delta_planck alpha_eff <
      m93_near_field_evanescent_tpv_power d lambda_th n_eff G_rad_0 delta_planck alpha_eff := by
    apply lt_of_sub_pos; rw [h_diff]
    exact OrderedField.mul_pos (sub_pos_of_lt h_sq_gt1) hP_far_pos
  have hQ_near_ne : m93_near_field_evanescent_heat_flux d lambda_th n_eff G_rad_0 delta_planck ≠ 0 := by
    unfold m93_near_field_evanescent_heat_flux
    rw [if_pos hd_lt]; exact mul_ne_zero (ne_of_gt h_sq_pos) hQ_far_ne
  have h_eff_near : m93_near_field_evanescent_tpv_power d lambda_th n_eff G_rad_0 delta_planck alpha_eff /
        m93_near_field_evanescent_heat_flux d lambda_th n_eff G_rad_0 delta_planck = alpha_eff := by
    unfold m93_near_field_evanescent_tpv_power
    rw [mul_comm _ alpha_eff, mul_div_cancel_right alpha_eff hQ_near_ne]
  have h_eff_far : m93_far_field_tpv_power G_rad_0 delta_planck alpha_eff / (G_rad_0 * delta_planck) =
      alpha_eff := by
    unfold m93_far_field_tpv_power
    rw [mul_comm _ alpha_eff, mul_div_cancel_right alpha_eff hQ_far_ne]
  exact ⟨h_sq_gt1, hP_scale, ⟨h_diff, h_lt⟩, ⟨h_eff_near, h_eff_far⟩,
         by rw [h_eff_near]; exact hAlpha_carnot⟩

/-- Single-carrier photocurrent `q_e * Phi_uv` without carrier multiplication. -/
def m93_single_exciton_current (q_e Phi_uv : F) : F := q_e * Phi_uv

/-- Multi-exciton / singlet-fission `2 ×` photocurrent `2 * (q_e * Phi_uv)` for `E_uv ≥ 2 * E_g`. -/
def m93_meg_doubled_current (q_e Phi_uv : F) : F := (2 : F) * (q_e * Phi_uv)

/-- Single-carrier electrical output power `Phi_uv * q_V` under high-energy UV flux `Phi_uv`. -/
def m93_single_exciton_power (Phi_uv q_V : F) : F := Phi_uv * q_V

/-- Multi-exciton (`2`-pair) electrical output power `(2 * Phi_uv) * q_V`. -/
def m93_meg_doubled_power (Phi_uv q_V : F) : F := ((2 : F) * Phi_uv) * q_V

/-- Residual lattice phonon thermalization heat `Phi_uv * (E_uv - 2 * E_g)` after generating `2` excitons. -/
def m93_meg_residual_thermalization_heat (Phi_uv E_uv E_g : F) : F := Phi_uv * (E_uv - (2 : F) * E_g)

/-- **Flagship Theorem 93.8 (`invented_m93_multi_exciton_carrier_multiplication_high_energy_photon_doubling`)**:
    Singlet-fission / impact-ionization Multi-Exciton Generation (`MEG`) for high-energy photons
    `2 * E_g ≤ E_uv` (`E_g > 0`, `Phi_uv > 0`, `q_e > 0`, `0 < q_V ≤ E_g`):
    1. Doubles photocurrent strictly: `I_MEG = 2 * I_1 > I_1`;
    2. Doubles extracted electrical power (`P_MEG - P_1 = Phi_uv * q_V > 0`) while cutting lattice
       phonon thermalization heat by strictly positive `Phi_uv * E_g > 0` down to
       `Phi_uv * (E_uv - 2 * E_g) ≥ 0`;
    3. Strictly respects First-Law photon energy conservation:
       `P_MEG ≤ Phi_uv * (2 * E_g) ≤ Phi_uv * E_uv`! -/
theorem invented_m93_multi_exciton_carrier_multiplication_high_energy_photon_doubling
    {E_g E_uv Phi_uv q_e q_V : F}
    (hEg : (0 : F) < E_g) (hE_uv : (2 : F) * E_g ≤ E_uv)
    (hPhi : (0 : F) < Phi_uv) (hqe : (0 : F) < q_e)
    (hqV_pos : (0 : F) < q_V) (hqV_le : q_V ≤ E_g) :
    let I_1   := m93_single_exciton_current q_e Phi_uv
    let I_MEG := m93_meg_doubled_current q_e Phi_uv
    let P_1   := m93_single_exciton_power Phi_uv q_V
    let P_MEG := m93_meg_doubled_power Phi_uv q_V
    (I_MEG = (2 : F) * I_1 ∧ I_1 < I_MEG) ∧
    (P_MEG - P_1 = Phi_uv * q_V ∧ (0 : F) < P_MEG - P_1 ∧ P_1 < P_MEG) ∧
    ((0 : F) ≤ m93_meg_residual_thermalization_heat Phi_uv E_uv E_g ∧
      m93_single_junction_thermalization_heat Phi_uv E_uv E_g -
        m93_meg_residual_thermalization_heat Phi_uv E_uv E_g = Phi_uv * E_g ∧
      (0 : F) < Phi_uv * E_g) ∧
    ((2 : F) * E_g ≤ E_uv ∧ P_MEG ≤ Phi_uv * ((2 : F) * E_g) ∧ P_MEG ≤ Phi_uv * E_uv) := by
  dsimp only
  have hI_lt : m93_single_exciton_current q_e Phi_uv < m93_meg_doubled_current q_e Phi_uv := by
    unfold m93_meg_doubled_current m93_single_exciton_current
    rw [m93_two_mul]
    exact m93_lt_add_of_pos_right (q_e * Phi_uv) (OrderedField.mul_pos hqe hPhi)
  have hP_diff : m93_meg_doubled_power Phi_uv q_V - m93_single_exciton_power Phi_uv q_V = Phi_uv * q_V := by
    unfold m93_meg_doubled_power m93_single_exciton_power
    rw [m93_two_mul Phi_uv, add_mul Phi_uv Phi_uv q_V, add_sub_cancel]
  have hP_diff_pos : (0 : F) < m93_meg_doubled_power Phi_uv q_V - m93_single_exciton_power Phi_uv q_V := by
    rw [hP_diff]; exact OrderedField.mul_pos hPhi hqV_pos
  have hQ_res_nn : (0 : F) ≤ m93_meg_residual_thermalization_heat Phi_uv E_uv E_g :=
    mul_nonneg (le_of_lt hPhi) (hyst_sub_nonneg_iff.mpr hE_uv)
  have hQ_saved : m93_single_junction_thermalization_heat Phi_uv E_uv E_g -
        m93_meg_residual_thermalization_heat Phi_uv E_uv E_g = Phi_uv * E_g := by
    unfold m93_single_junction_thermalization_heat m93_meg_residual_thermalization_heat
    rw [← mul_sub, sub_eq_add_neg (E_uv - E_g) _, neg_sub,
        add_comm (E_uv - E_g) ((2 : F) * E_g - E_uv),
        sub_add_sub_cancel ((2 : F) * E_g) E_uv E_g,
        m93_two_mul E_g, add_sub_cancel]
  have hP_le_2Eg : m93_meg_doubled_power Phi_uv q_V ≤ Phi_uv * ((2 : F) * E_g) := by
    unfold m93_meg_doubled_power
    rw [← mul_assoc Phi_uv 2 E_g, mul_comm Phi_uv 2]
    exact m93_mul_le_mul_of_nonneg_left hqV_le (le_of_lt (OrderedField.mul_pos two_pos hPhi))
  have hP_le_Euv : m93_meg_doubled_power Phi_uv q_V ≤ Phi_uv * E_uv :=
    hyst_le_trans hP_le_2Eg (m93_mul_le_mul_of_nonneg_left hE_uv (le_of_lt hPhi))
  exact ⟨⟨rfl, hI_lt⟩, ⟨hP_diff, hP_diff_pos, lt_of_sub_pos hP_diff_pos⟩,
         ⟨hQ_res_nn, hQ_saved, OrderedField.mul_pos hPhi hEg⟩,
         ⟨hE_uv, hP_le_2Eg, hP_le_Euv⟩⟩

/-! ### Part 7: `2T` Series vs. `4T` Independent Tandem `MPPT`, `TPV` First/Second Laws, Bifacial Albedo, & `95%`-Mirror `>55%` Rational Witness -/

/-- Two-terminal (`2T`) monolithic series-connected tandem power: current-bottlenecked by
    `minF I_top I_bot` across summed series subcell voltages `V_top + V_bot`. -/
def m93_two_terminal_series_tandem_power [DecidableRel (fun a b : F => a < b)]
    (I_top I_bot V_top V_bot : F) : F :=
  minF I_top I_bot * (V_top + V_bot)

/-- Four-terminal (`4T`) mechanically stacked independent-`MPPT` tandem power:
    `I_top * V_top + I_bot * V_bot`. -/
def m93_four_terminal_independent_tandem_power (I_top I_bot V_top V_bot : F) : F :=
  I_top * V_top + I_bot * V_bot

/-- **Flagship Theorem 93.9 (`invented_m93_series_current_matched_tandem_vs_four_terminal_independent_mppt`)**:
    For any subcell operating voltages `V_top > 0` and `V_bot > 0` and arbitrary subcell currents
    `I_top, I_bot`:
    1. `P_2term_series ≤ P_4term_independent` universally;
    2. `P_2term_series = P_4term_independent ↔ I_top = I_bot` (exact equality iff subcell currents are matched);
    3. Under any spectral current mismatch (`I_top ≠ I_bot`), `P_2term_series < P_4term_independent` strictly! -/
theorem invented_m93_series_current_matched_tandem_vs_four_terminal_independent_mppt
    [DecidableRel (fun a b : F => a < b)]
    {I_top I_bot V_top V_bot : F}
    (hVt : (0 : F) < V_top) (hVb : (0 : F) < V_bot) :
    let P_2T := m93_two_terminal_series_tandem_power I_top I_bot V_top V_bot
    let P_4T := m93_four_terminal_independent_tandem_power I_top I_bot V_top V_bot
    (P_2T ≤ P_4T) ∧
    (P_2T = P_4T ↔ I_top = I_bot) ∧
    (I_top ≠ I_bot → P_2T < P_4T) := by
  dsimp only
  have h_le : m93_two_terminal_series_tandem_power I_top I_bot V_top V_bot ≤
      m93_four_terminal_independent_tandem_power I_top I_bot V_top V_bot := by
    unfold m93_two_terminal_series_tandem_power m93_four_terminal_independent_tandem_power
    rw [mul_add]
    exact hyst_add_le_add
      (m93_mul_le_mul_of_nonneg_right (hyst_minF_le_left I_top I_bot) (le_of_lt hVt))
      (m93_mul_le_mul_of_nonneg_right (hyst_minF_le_right I_top I_bot) (le_of_lt hVb))
  have h_strict_of_ne : I_top ≠ I_bot →
      m93_two_terminal_series_tandem_power I_top I_bot V_top V_bot <
      m93_four_terminal_independent_tandem_power I_top I_bot V_top V_bot := by
    intro hne
    unfold m93_two_terminal_series_tandem_power m93_four_terminal_independent_tandem_power
    rw [mul_add]
    cases OrderedField.lt_trichotomy I_top I_bot with
    | inl h_top_lt =>
      unfold minF
      rw [if_neg (hyst_not_lt_iff_le.mpr (le_of_lt h_top_lt)),
          add_comm (I_top * V_top) (I_top * V_bot), add_comm (I_top * V_top) (I_bot * V_bot)]
      exact m93_add_lt_add_of_lt_of_le
        (mul_lt_mul_of_pos_right h_top_lt hVb) (le_refl (I_top * V_top))
    | inr hrest =>
      cases hrest with
      | inl heq => exact False.elim (hne heq)
      | inr h_bot_lt =>
        unfold minF
        rw [if_pos h_bot_lt]
        exact m93_add_lt_add_of_lt_of_le
          (mul_lt_mul_of_pos_right h_bot_lt hVt) (le_refl (I_bot * V_bot))
  have h_iff : m93_two_terminal_series_tandem_power I_top I_bot V_top V_bot =
        m93_four_terminal_independent_tandem_power I_top I_bot V_top V_bot ↔
      I_top = I_bot := by
    constructor
    · intro heq
      cases OrderedField.lt_trichotomy I_top I_bot with
      | inl hlt =>
        have h_st := h_strict_of_ne (fun h => OrderedField.lt_irrefl I_top (h ▸ hlt))
        rw [heq] at h_st; exact False.elim (OrderedField.lt_irrefl _ h_st)
      | inr hrest =>
        cases hrest with
        | inl h_id => exact h_id
        | inr hgt =>
          have h_st := h_strict_of_ne (ne_of_gt hgt)
          rw [heq] at h_st; exact False.elim (OrderedField.lt_irrefl _ h_st)
    · intro h_eq_I
      unfold m93_two_terminal_series_tandem_power m93_four_terminal_independent_tandem_power
      rw [h_eq_I]; unfold minF
      rw [if_neg (OrderedField.lt_irrefl I_bot), mul_add]
  exact ⟨h_le, h_iff, h_strict_of_ne⟩

/-- Parasitic sub-bandgap infrared heat `(1 - R_mir) * (Phi_low * E_low)` absorbed in the cold mirror/mount. -/
def m93_tpv_parasitic_mirror_heat (Phi_low E_low R_mir : F) : F := (1 - R_mir) * (Phi_low * E_low)

/-- Heat rejected to the cold `T_c` heat sink by the `TPV` cell: `Phi_hi * E_hi - P_elec`. -/
def m93_tpv_cell_rejected_heat (Phi_hi E_hi P_elec : F) : F := Phi_hi * E_hi - P_elec

/-- Steady-state Clausius universe entropy production rate of a photon-recycled `TPV` engine
    operating between hot emitter `T_h` and cold reservoir `T_c`:
    `ΔS_univ = (Q_parasitic_mirror + Q_cell_reject) / T_c - Q_fuel_in / T_h`. -/
def m93_tpv_universe_entropy_production
    (Q_fuel_in Q_parasitic_mirror Q_cell_reject T_h T_c : F) : F :=
  (Q_parasitic_mirror + Q_cell_reject) / T_c - Q_fuel_in / T_h

/-- Gouy–Stodola Carnot-work-deficit identity for `TPV` universe entropy generation:
    under First-Law balance `Q_fuel_in = P_elec + Q_parasitic_mirror + Q_cell_reject`,
    `ΔS_univ = (Q_fuel_in * ((T_h - T_c) / T_h) - P_elec) / T_c`. -/
theorem m93_tpv_clausius_carnot_work_deficit
    {Q_fuel_in P_elec Q_parasitic_mirror Q_cell_reject T_h T_c : F}
    (hTh_ne : T_h ≠ 0) (hTc_ne : T_c ≠ 0)
    (h_first_law : Q_fuel_in = P_elec + Q_parasitic_mirror + Q_cell_reject) :
    m93_tpv_universe_entropy_production Q_fuel_in Q_parasitic_mirror Q_cell_reject T_h T_c =
      (Q_fuel_in * ((T_h - T_c) / T_h) - P_elec) / T_c := by
  unfold m93_tpv_universe_entropy_production
  have h_rej_eq : Q_parasitic_mirror + Q_cell_reject = Q_fuel_in - P_elec := by
    rw [h_first_law, add_assoc P_elec Q_parasitic_mirror Q_cell_reject,
        add_comm P_elec (Q_parasitic_mirror + Q_cell_reject), add_sub_cancel]
  rw [h_rej_eq]
  have h_q_th : Q_fuel_in / T_h = ((Q_fuel_in / T_h) * T_c) / T_c :=
    (mul_div_cancel_right (Q_fuel_in / T_h) hTc_ne).symm
  rw [h_q_th, ← m93_sub_div]
  have h_carnot_split : (T_h - T_c) / T_h = 1 - T_c / T_h := by
    rw [m93_sub_div, div_eq_mul_inv T_h T_h, mul_inv_cancel hTh_ne]
  have h_num : (Q_fuel_in - P_elec) - (Q_fuel_in / T_h) * T_c =
      Q_fuel_in * ((T_h - T_c) / T_h) - P_elec := by
    rw [h_carnot_split, mul_sub Q_fuel_in 1 (T_c / T_h), mul_one]
    have h_prod : (Q_fuel_in / T_h) * T_c = Q_fuel_in * (T_c / T_h) := by
      rw [div_eq_mul_inv Q_fuel_in T_h, div_eq_mul_inv T_c T_h,
          mul_assoc Q_fuel_in (inv T_h) T_c, mul_comm (inv T_h) T_c,
          ← mul_assoc Q_fuel_in T_c (inv T_h)]
    rw [h_prod, sub_eq_add_neg (Q_fuel_in - P_elec) _, sub_eq_add_neg Q_fuel_in P_elec,
        add_assoc Q_fuel_in (-P_elec) _, add_comm (-P_elec) _,
        ← add_assoc Q_fuel_in _ (-P_elec), ← sub_eq_add_neg Q_fuel_in _, ← sub_eq_add_neg]
  rw [h_num]

/-- **Flagship Theorem 93.10 (`invented_m93_tpv_photon_recycling_first_law_and_clausius_second_law`)**:
    Exact First-Law energy conservation and Clausius Second-Law entropy positivity for a
    photon-recycled `TPV` system (`0 < T_c < T_h`, `E_g ≤ E_hi`, `R_mir ≤ 1`,
    `q_V ≤ E_g * ((T_h - T_c) / T_h)`):
    1. Exact First-Law balance: `Q_fuel_in = P_elec + Q_parasitic_mirror + Q_cell_reject`;
    2. Universal Clausius Second-Law positivity: `0 ≤ ΔS_univ` (with exact Gouy–Stodola
       representation `ΔS_univ = (Q_fuel_in * ((T_h - T_c) / T_h) - P_elec) / T_c`);
    3. Strict entropy positivity `0 < ΔS_univ` whenever mirror reflectivity is non-ideal
       (`R_mir < 1` with `Phi_low > 0` and `E_low > 0`)! -/
theorem invented_m93_tpv_photon_recycling_first_law_and_clausius_second_law
    {T_h T_c E_g Phi_hi E_hi Phi_low E_low R_mir q_V : F}
    (hTc : (0 : F) < T_c) (hThc : T_c < T_h)
    (hPhi_hi : (0 : F) ≤ Phi_hi) (hE_hi_ge : E_g ≤ E_hi)
    (hPhi_low : (0 : F) ≤ Phi_low) (hE_low : (0 : F) ≤ E_low)
    (hR_le1 : R_mir ≤ 1)
    (hqV_le : q_V ≤ E_g * ((T_h - T_c) / T_h)) :
    let P_elec             := Phi_hi * q_V
    let Q_fuel_in          := m93_tpv_net_emitter_heat Phi_hi E_hi Phi_low E_low R_mir
    let Q_parasitic_mirror := m93_tpv_parasitic_mirror_heat Phi_low E_low R_mir
    let Q_cell_reject      := m93_tpv_cell_rejected_heat Phi_hi E_hi P_elec
    let dS_univ            := m93_tpv_universe_entropy_production
                                Q_fuel_in Q_parasitic_mirror Q_cell_reject T_h T_c
    (Q_fuel_in = P_elec + Q_parasitic_mirror + Q_cell_reject) ∧
    (dS_univ = (Q_fuel_in * ((T_h - T_c) / T_h) - P_elec) / T_c) ∧
    ((0 : F) ≤ dS_univ) ∧
    (R_mir < 1 → (0 : F) < Phi_low → (0 : F) < E_low → (0 : F) < dS_univ) := by
  dsimp only
  have hTh : (0 : F) < T_h := OrderedField.lt_trans hTc hThc
  have h_first : m93_tpv_net_emitter_heat Phi_hi E_hi Phi_low E_low R_mir =
      Phi_hi * q_V + m93_tpv_parasitic_mirror_heat Phi_low E_low R_mir +
        m93_tpv_cell_rejected_heat Phi_hi E_hi (Phi_hi * q_V) := by
    unfold m93_tpv_net_emitter_heat m93_tpv_parasitic_mirror_heat m93_tpv_cell_rejected_heat
    rw [add_assoc (Phi_hi * q_V) _ _,
        add_comm ((1 - R_mir) * (Phi_low * E_low)) (Phi_hi * E_hi - Phi_hi * q_V),
        ← add_assoc (Phi_hi * q_V) (Phi_hi * E_hi - Phi_hi * q_V) _,
        add_comm (Phi_hi * q_V) (Phi_hi * E_hi - Phi_hi * q_V),
        sub_add_cancel (Phi_hi * E_hi) (Phi_hi * q_V)]
  have h_gouy := m93_tpv_clausius_carnot_work_deficit (ne_of_gt hTh) (ne_of_gt hTc) h_first
  have h_eta_pos : (0 : F) < (T_h - T_c) / T_h := (m93_carnot_factor_properties hTc hThc).2.1
  have h_hi_work_le : Phi_hi * q_V ≤ (Phi_hi * E_hi) * ((T_h - T_c) / T_h) := by
    have h1 : Phi_hi * q_V ≤ Phi_hi * (E_g * ((T_h - T_c) / T_h)) :=
      m93_mul_le_mul_of_nonneg_left hqV_le hPhi_hi
    have h2 : Phi_hi * (E_g * ((T_h - T_c) / T_h)) ≤ (Phi_hi * E_hi) * ((T_h - T_c) / T_h) := by
      rw [← mul_assoc Phi_hi E_g _]
      exact m93_mul_le_mul_of_nonneg_right
        (m93_mul_le_mul_of_nonneg_left hE_hi_ge hPhi_hi) (le_of_lt h_eta_pos)
    exact hyst_le_trans h1 h2
  have h_work_def_split : m93_tpv_net_emitter_heat Phi_hi E_hi Phi_low E_low R_mir * ((T_h - T_c) / T_h) -
        Phi_hi * q_V =
      ((Phi_hi * E_hi) * ((T_h - T_c) / T_h) - Phi_hi * q_V) +
        ((1 - R_mir) * (Phi_low * E_low)) * ((T_h - T_c) / T_h) := by
    unfold m93_tpv_net_emitter_heat
    rw [add_mul (Phi_hi * E_hi) ((1 - R_mir) * (Phi_low * E_low)) ((T_h - T_c) / T_h),
        sub_eq_add_neg, add_assoc,
        add_comm (((1 - R_mir) * (Phi_low * E_low)) * _) (-(Phi_hi * q_V)),
        ← add_assoc, ← sub_eq_add_neg]
  have h_part1 : (0 : F) ≤ (Phi_hi * E_hi) * ((T_h - T_c) / T_h) - Phi_hi * q_V :=
    hyst_sub_nonneg_iff.mpr h_hi_work_le
  have h_dS_nn : (0 : F) ≤ m93_tpv_universe_entropy_production
        (m93_tpv_net_emitter_heat Phi_hi E_hi Phi_low E_low R_mir)
        (m93_tpv_parasitic_mirror_heat Phi_low E_low R_mir)
        (m93_tpv_cell_rejected_heat Phi_hi E_hi (Phi_hi * q_V)) T_h T_c := by
    rw [h_gouy, h_work_def_split]
    exact m93_div_nonneg
      (add_nonneg h_part1
        (mul_nonneg (mul_nonneg (hyst_sub_nonneg_iff.mpr hR_le1) (mul_nonneg hPhi_low hE_low))
          (le_of_lt h_eta_pos))) hTc
  have h_dS_pos_if_lossy : R_mir < 1 → (0 : F) < Phi_low → (0 : F) < E_low →
      (0 : F) < m93_tpv_universe_entropy_production
        (m93_tpv_net_emitter_heat Phi_hi E_hi Phi_low E_low R_mir)
        (m93_tpv_parasitic_mirror_heat Phi_low E_low R_mir)
        (m93_tpv_cell_rejected_heat Phi_hi E_hi (Phi_hi * q_V)) T_h T_c := by
    intro hR_lt1 hPl_pos hEl_pos
    rw [h_gouy, h_work_def_split]
    have h_part2_pos : (0 : F) < ((1 - R_mir) * (Phi_low * E_low)) * ((T_h - T_c) / T_h) :=
      OrderedField.mul_pos
        (OrderedField.mul_pos (sub_pos_of_lt hR_lt1) (OrderedField.mul_pos hPl_pos hEl_pos))
        h_eta_pos
    exact div_pos (add_pos_of_nonneg_of_pos h_part1 h_part2_pos) hTc
  exact ⟨h_first, h_gouy, h_dS_nn, h_dS_pos_if_lossy⟩

/-- Monofacial solar cell electrical power `Phi_front * q_V` per unit front aperture. -/
def m93_monofacial_power (Phi_front q_V : F) : F := Phi_front * q_V

/-- Bifacial solar cell electrical power `(Phi_front + beta_bifacial * Phi_rear) * q_V`
    harvesting both direct front flux `Phi_front` and rear ground-albedo flux `Phi_rear`. -/
def m93_bifacial_power (Phi_front beta_bifacial Phi_rear q_V : F) : F :=
  (Phi_front + beta_bifacial * Phi_rear) * q_V

/-- Dimensionless bifacial albedo boost ratio `(beta_bifacial * Phi_rear) / Phi_front`. -/
def m93_bifacial_gain_ratio (Phi_front beta_bifacial Phi_rear : F) : F :=
  (beta_bifacial * Phi_rear) / Phi_front

/-- **Flagship Theorem 93.11 (`invented_m93_bifacial_albedo_rear_harvesting_additive_power_gain`)**:
    Rear ground-albedo photon harvesting (`Phi_rear > 0`) with rear bifaciality `beta_bifacial > 0`
    and front illumination `Phi_front > 0` (`q_V > 0`):
    1. Produces additive rear power `(beta_bifacial * Phi_rear) * q_V > 0` on top of monofacial output;
    2. Multiplies front-aperture power by `1 + (beta_bifacial * Phi_rear) / Phi_front > 1`;
    3. At the monofacial Shockley–Queisser voltage ceiling `q_V_ceil` (`P_mono_ceil = Phi_front * q_V_ceil`),
       strictly surpasses the monofacial front-aperture power ceiling (`P_mono_ceil < P_bifacial_ceil`)! -/
theorem invented_m93_bifacial_albedo_rear_harvesting_additive_power_gain
    {Phi_front beta_bifacial Phi_rear q_V : F}
    (hFront : (0 : F) < Phi_front) (hBeta : (0 : F) < beta_bifacial)
    (hRear : (0 : F) < Phi_rear) (hqV : (0 : F) < q_V) :
    let P_mono  := m93_monofacial_power Phi_front q_V
    let P_bi    := m93_bifacial_power Phi_front beta_bifacial Phi_rear q_V
    let g_ratio := m93_bifacial_gain_ratio Phi_front beta_bifacial Phi_rear
    (P_bi = P_mono + (beta_bifacial * Phi_rear) * q_V) ∧
    ((0 : F) < (beta_bifacial * Phi_rear) * q_V ∧ P_mono < P_bi) ∧
    ((0 : F) < g_ratio ∧ P_bi = (1 + g_ratio) * P_mono) ∧
    (∀ q_V_ceil : F, (0 : F) < q_V_ceil →
      m93_monofacial_power Phi_front q_V_ceil <
      m93_bifacial_power Phi_front beta_bifacial Phi_rear q_V_ceil) := by
  dsimp only
  have h_add : m93_bifacial_power Phi_front beta_bifacial Phi_rear q_V =
      m93_monofacial_power Phi_front q_V + (beta_bifacial * Phi_rear) * q_V :=
    add_mul Phi_front (beta_bifacial * Phi_rear) q_V
  have h_rear_flux_pos : (0 : F) < beta_bifacial * Phi_rear := OrderedField.mul_pos hBeta hRear
  have h_rear_pow_pos : (0 : F) < (beta_bifacial * Phi_rear) * q_V :=
    OrderedField.mul_pos h_rear_flux_pos hqV
  have h_lt : m93_monofacial_power Phi_front q_V <
      m93_bifacial_power Phi_front beta_bifacial Phi_rear q_V := by
    rw [h_add]; exact m93_lt_add_of_pos_right _ h_rear_pow_pos
  have h_factor : m93_bifacial_power Phi_front beta_bifacial Phi_rear q_V =
      (1 + m93_bifacial_gain_ratio Phi_front beta_bifacial Phi_rear) *
        m93_monofacial_power Phi_front q_V := by
    rw [h_add]
    unfold m93_bifacial_gain_ratio m93_monofacial_power
    rw [add_mul 1 ((beta_bifacial * Phi_rear) / Phi_front) (Phi_front * q_V),
        one_mul, ← mul_assoc ((beta_bifacial * Phi_rear) / Phi_front) Phi_front q_V,
        div_mul_cancel (beta_bifacial * Phi_rear) (ne_of_gt hFront)]
  have h_ceil : ∀ q_V_ceil : F, (0 : F) < q_V_ceil →
      m93_monofacial_power Phi_front q_V_ceil <
      m93_bifacial_power Phi_front beta_bifacial Phi_rear q_V_ceil := by
    intro q_V_ceil hqVc
    unfold m93_bifacial_power m93_monofacial_power
    rw [add_mul]
    exact m93_lt_add_of_pos_right _ (OrderedField.mul_pos h_rear_flux_pos hqVc)
  exact ⟨h_add, ⟨h_rear_pow_pos, h_lt⟩,
         ⟨div_pos h_rear_flux_pos hFront, h_factor⟩, h_ceil⟩

/-- **Flagship Theorem 93.12 (`invented_m93_concrete_95pct_mirror_tpv_60pct_efficiency_rational_witness`)**:
    Concrete polymorphic rational witness over ANY `OrderedField F`:
    - Emitter spectrum with `80%` sub-bandgap infrared tail (`Phi_low * E_low = 80`, `Phi_hi * E_hi = 20`,
      so `Q_net(0) = 100` and sub-bandgap share `80 / 100 = 4 / 5`);
    - Above-bandgap cell electrical extraction `P_elec = 15`, yielding bare un-mirrored `TPV`
      efficiency `η_TPV(0) = 15 / 100 = 3 / 20` (`15%`);
    - Adding a `95%` (`R_mir = 19 / 20`) back-surface gold/photonic-crystal mirror recycles `76` units
      of sub-bandgap infrared power directly back to the emitter, slashing net fuel heat from `100`
      down to `Q_net(19 / 20) = 24`;
    - Boosts `TPV` efficiency to **`η_TPV(19 / 20) = 15 / 24 = 5 / 8 = 62.5%`**, strictly exceeding
      both **`55%` (`11 / 20 < 5 / 8`)** and **`60%` (`3 / 5 < 5 / 8`)** — a **`25 / 6 > 4 ×`**
      efficiency multiplication while strictly respecting the `T_c / T_h = 3 / 20` Carnot ceiling
      `17 / 20 = 85%` (`5 / 8 < 17 / 20`)! -/
theorem invented_m93_concrete_95pct_mirror_tpv_60pct_efficiency_rational_witness :
    let c : Nat → F := m93_ofNat
    let R_mir    := c 19 / c 20
    let eta_bare := m93_tpv_efficiency (c 15) (c 20) 1 (c 80) 1 0
    let eta_rec  := m93_tpv_efficiency (c 15) (c 20) 1 (c 80) 1 R_mir
    ((c 80 * 1) / m93_tpv_net_emitter_heat (c 20) 1 (c 80) 1 0 = c 4 / c 5) ∧
    (eta_bare = c 3 / c 20) ∧
    (m93_tpv_net_emitter_heat (c 20) 1 (c 80) 1 R_mir = c 24) ∧
    (eta_rec = c 5 / c 8) ∧
    (c 11 / c 20 < eta_rec ∧ c 3 / c 5 < eta_rec) ∧
    (eta_rec = (c 25 / c 6) * eta_bare ∧ c 4 * eta_bare < eta_rec) ∧
    (eta_rec < c 17 / c 20) := by
  dsimp only
  have h3_pos : (0 : F) < m93_ofNat 3 := m93_ofNat_succ_pos 2
  have h5_pos : (0 : F) < m93_ofNat 5 := m93_ofNat_succ_pos 4
  have h6_pos : (0 : F) < m93_ofNat 6 := m93_ofNat_succ_pos 5
  have h8_pos : (0 : F) < m93_ofNat 8 := m93_ofNat_succ_pos 7
  have h20_pos : (0 : F) < m93_ofNat 20 := m93_ofNat_succ_pos 19
  have h3_ne : (m93_ofNat 3 : F) ≠ 0 := ne_of_gt h3_pos
  have h5_ne : (m93_ofNat 5 : F) ≠ 0 := ne_of_gt h5_pos
  have h6_ne : (m93_ofNat 6 : F) ≠ 0 := ne_of_gt h6_pos
  have h8_ne : (m93_ofNat 8 : F) ≠ 0 := ne_of_gt h8_pos
  have h20_ne : (m93_ofNat 20 : F) ≠ 0 := ne_of_gt h20_pos
  have h_Q0 : m93_tpv_net_emitter_heat (m93_ofNat 20 : F) 1 (m93_ofNat 80) 1 0 = m93_ofNat 100 := by
    unfold m93_tpv_net_emitter_heat
    rw [sub_zero, one_mul, mul_one, mul_one, ← m93_ofNat_add 20 80]
  have h_tail_80pct : ((m93_ofNat 80 : F) * 1) /
        m93_tpv_net_emitter_heat (m93_ofNat 20 : F) 1 (m93_ofNat 80) 1 0 =
      m93_ofNat 4 / m93_ofNat 5 := by
    rw [h_Q0, mul_one, m93_ofNat_mul 20 4, m93_ofNat_mul 20 5]
    exact m93_mul_div_mul_left (m93_ofNat 4) (m93_ofNat 5) h20_ne h5_ne
  have h_eta_bare : m93_tpv_efficiency (m93_ofNat 15 : F) (m93_ofNat 20) 1 (m93_ofNat 80) 1 0 =
      m93_ofNat 3 / m93_ofNat 20 := by
    unfold m93_tpv_efficiency
    rw [h_Q0, m93_ofNat_mul 5 3, m93_ofNat_mul 5 20]
    exact m93_mul_div_mul_left (m93_ofNat 3) (m93_ofNat 20) h5_ne h20_ne
  have h_QR : m93_tpv_net_emitter_heat (m93_ofNat 20 : F) 1 (m93_ofNat 80) 1
        (m93_ofNat 19 / m93_ofNat 20) = m93_ofNat 24 := by
    unfold m93_tpv_net_emitter_heat
    rw [mul_one, mul_one, m93_sub_div_self 1 (m93_ofNat 19) h20_ne, one_mul]
    have h20_m_19 : (m93_ofNat 20 : F) - m93_ofNat 19 = 1 := by
      show (m93_ofNat 19 : F) + 1 - m93_ofNat 19 = 1
      rw [add_comm (m93_ofNat 19) 1, add_sub_cancel]
    rw [h20_m_19, m93_ofNat_mul 20 4,
        ← mul_assoc (1 / (m93_ofNat 20 : F)) (m93_ofNat 20) (m93_ofNat 4),
        div_mul_cancel 1 h20_ne, one_mul, ← m93_ofNat_add 20 4]
  have h_eta_rec : m93_tpv_efficiency (m93_ofNat 15 : F) (m93_ofNat 20) 1 (m93_ofNat 80) 1
        (m93_ofNat 19 / m93_ofNat 20) = m93_ofNat 5 / m93_ofNat 8 := by
    unfold m93_tpv_efficiency
    rw [h_QR, m93_ofNat_mul 3 5, m93_ofNat_mul 3 8]
    exact m93_mul_div_mul_left (m93_ofNat 5) (m93_ofNat 8) h3_ne h8_ne
  have h_nat_lt : ∀ (a d : Nat), (m93_ofNat a : F) < m93_ofNat (a + (d + 1)) := by
    intro a d
    rw [m93_ofNat_add a (d + 1)]
    exact m93_lt_add_of_pos_right (m93_ofNat a) (m93_ofNat_succ_pos d)
  have h_frac_rearr : ∀ (x y z : F), (x / y) * z = (x * z) / y := by
    intro x y z
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc x (inv y) z,
        mul_comm (inv y) z, ← mul_assoc x z (inv y)]
  have h_gt_55pct : (m93_ofNat 11 : F) / m93_ofNat 20 <
      m93_tpv_efficiency (m93_ofNat 15 : F) (m93_ofNat 20) 1 (m93_ofNat 80) 1
        (m93_ofNat 19 / m93_ofNat 20) := by
    rw [h_eta_rec]
    apply (m93_div_lt_iff_of_pos h20_pos).mpr
    rw [h_frac_rearr]
    apply (m93_lt_div_iff_of_pos h8_pos).mpr
    rw [← m93_ofNat_mul 11 8, ← m93_ofNat_mul 5 20]
    exact h_nat_lt 88 11
  have h_gt_60pct : (m93_ofNat 3 : F) / m93_ofNat 5 <
      m93_tpv_efficiency (m93_ofNat 15 : F) (m93_ofNat 20) 1 (m93_ofNat 80) 1
        (m93_ofNat 19 / m93_ofNat 20) := by
    rw [h_eta_rec]
    apply (m93_div_lt_iff_of_pos h5_pos).mpr
    rw [h_frac_rearr]
    apply (m93_lt_div_iff_of_pos h8_pos).mpr
    rw [← m93_ofNat_mul 3 8, ← m93_ofNat_mul 5 5]
    exact h_nat_lt 24 0
  have h_mult_ratio : m93_tpv_efficiency (m93_ofNat 15 : F) (m93_ofNat 20) 1 (m93_ofNat 80) 1
        (m93_ofNat 19 / m93_ofNat 20) =
      (m93_ofNat 25 / m93_ofNat 6) *
        m93_tpv_efficiency (m93_ofNat 15 : F) (m93_ofNat 20) 1 (m93_ofNat 80) 1 0 := by
    rw [h_eta_rec, h_eta_bare]
    apply Eq.symm
    apply (eq_div_iff_mul_eq h8_ne).mpr
    apply eq_of_mul_right_cancel h6_ne
    apply eq_of_mul_right_cancel h20_ne
    calc ((m93_ofNat 8 : F) * ((m93_ofNat 25 / m93_ofNat 6) *
            (m93_ofNat 3 / m93_ofNat 20))) * m93_ofNat 6 * m93_ofNat 20
      _ = (m93_ofNat 8 : F) * (((m93_ofNat 25 / m93_ofNat 6) * m93_ofNat 6) *
            ((m93_ofNat 3 / m93_ofNat 20) * m93_ofNat 20)) := by
          rw [mul_assoc (m93_ofNat 8 : F) _ (m93_ofNat 6),
              mul_assoc (m93_ofNat 8 : F) _ (m93_ofNat 20),
              mul_assoc ((m93_ofNat 25 : F) / m93_ofNat 6 * (m93_ofNat 3 / m93_ofNat 20))
                (m93_ofNat 6) (m93_ofNat 20),
              mul_mul_mul_comm (m93_ofNat 25 / m93_ofNat 6) (m93_ofNat 3 / m93_ofNat 20)
                (m93_ofNat 6) (m93_ofNat 20)]
      _ = (m93_ofNat 8 : F) * (m93_ofNat 25 * m93_ofNat 3) := by
          rw [div_mul_cancel _ h6_ne, div_mul_cancel _ h20_ne]
      _ = m93_ofNat 600 := by rw [← m93_ofNat_mul 25 3, ← m93_ofNat_mul 8 75]
      _ = ((m93_ofNat 5 : F) * m93_ofNat 6) * m93_ofNat 20 := by
          rw [← m93_ofNat_mul 5 6, ← m93_ofNat_mul 30 20]
  have h_gt_4x : (m93_ofNat 4 : F) *
        m93_tpv_efficiency (m93_ofNat 15 : F) (m93_ofNat 20) 1 (m93_ofNat 80) 1 0 <
      m93_tpv_efficiency (m93_ofNat 15 : F) (m93_ofNat 20) 1 (m93_ofNat 80) 1
        (m93_ofNat 19 / m93_ofNat 20) := by
    rw [h_mult_ratio]
    have h_bare_pos : (0 : F) < m93_tpv_efficiency (m93_ofNat 15 : F) (m93_ofNat 20) 1 (m93_ofNat 80) 1 0 := by
      rw [h_eta_bare]; exact div_pos h3_pos h20_pos
    apply mul_lt_mul_of_pos_right _ h_bare_pos
    apply (m93_lt_div_iff_of_pos h6_pos).mpr
    rw [← m93_ofNat_mul 4 6]
    exact h_nat_lt 24 0
  have h_lt_carnot : m93_tpv_efficiency (m93_ofNat 15 : F) (m93_ofNat 20) 1 (m93_ofNat 80) 1
        (m93_ofNat 19 / m93_ofNat 20) <
      m93_ofNat 17 / m93_ofNat 20 := by
    rw [h_eta_rec]
    apply (m93_div_lt_iff_of_pos h8_pos).mpr
    rw [h_frac_rearr]
    apply (m93_lt_div_iff_of_pos h20_pos).mpr
    rw [← m93_ofNat_mul 5 20, ← m93_ofNat_mul 17 8]
    exact h_nat_lt 100 35
  exact ⟨h_tail_80pct, h_eta_bare, h_QR, h_eta_rec,
         ⟨h_gt_55pct, h_gt_60pct⟩, ⟨h_mult_ratio, h_gt_4x⟩, h_lt_carnot⟩

end ShockleyQueisserSubBandgapAndHotCarrierThermophotovoltaicBreakthroughModule
