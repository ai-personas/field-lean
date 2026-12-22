/-! ## Module 41: Emergent Optoelectronic Photovoltaic p-n Junctions, Dark Zero-Harvesting Passivity vs. Illuminated Power Window, Maximum Power Point Characterization, & Photonic Carnot / Shockley-Queisser Open-Circuit Voltage Bound -/

section OptoelectronicPhotovoltaicAndCarnotModule

variable {F : Type u} [OrderedField F]

/-- Illuminated photovoltaic p-n junction terminal load current delivered out of the positive
    anode terminal at forward voltage `v`, given photocurrent `I_ph`, drift-diffusion dark
    recombination current `i_D v`, and parallel shunt leakage conductance `G_sh`:
    `i_load(v) = I_ph - (i_D(v) + G_sh * v)`. -/
def pvLoadCurrent (i_D : F → F) (G_sh I_ph v : F) : F :=
  I_ph - (i_D v + G_sh * v)

/-- Electrical power harvested by an external load from an illuminated photovoltaic p-n junction
    at terminal bias `v`:
    `P_harv(v) = v * pvLoadCurrent i_D G_sh I_ph v`. -/
def pvHarvestedPower (i_D : F → F) (G_sh I_ph v : F) : F :=
  v * pvLoadCurrent i_D G_sh I_ph v

/-- Dimensionless photovoltaic Fill Factor ratio at operating bias `v` relative to the ideal
    open-circuit / short-circuit power rectangle `I_ph * V_oc`:
    `FF(v) = pvHarvestedPower i_D G_sh I_ph v / (I_ph * V_oc)`. -/
def pvFillFactor (i_D : F → F) (G_sh I_ph V_oc v : F) : F :=
  pvHarvestedPower i_D G_sh I_ph v / (I_ph * V_oc)

/-- Supporting tangent differential conductance of a Shockley drift-diffusion p-n junction
    `shockleyCurrent Is vt_inv exp` at bias `v`:
    `g_D_tan(v) = Is * vt_inv * exp (v * vt_inv)`. -/
def shockleyTangentConductance (Is vt_inv : F) (exp : F → F) (v : F) : F :=
  Is * vt_inv * exp (v * vt_inv)

/-- Total thermalization plus non-radiative recombination heat rejected into the solar cell
    lattice bath at temperature `T_cell` upon net absorption of `dN` photons of energy `E_ph`
    delivering external charge `q_e * dN` at terminal voltage `v`:
    `Q_cell = (E_ph - q_e * v) * dN + Q_nonrad`. -/
def pvOptoCellHeat (E_ph q_e v dN Q_nonrad : F) : F :=
  (E_ph - q_e * v) * dN + Q_nonrad

/-- Total optoelectronic universe entropy production across the cell thermal bath (`T_cell`)
    and solar radiation reservoir (`T_sun`) for net absorption of `dN` photons of energy `E_ph`:
    `dS_opt = Q_cell / T_cell - (E_ph * dN) / T_sun`. -/
def pvOptoEntropyProd (E_ph q_e v dN Q_nonrad T_cell T_sun : F) : F :=
  pvOptoCellHeat E_ph q_e v dN Q_nonrad / T_cell - (E_ph * dN) / T_sun

private theorem m41_zero_sub (a : F) : (0 : F) - a = -a := by
  rw [sub_eq_add_neg, zero_add]

theorem m41_sub_sub_eq_add_sub (a b c : F) : a - (b - c) = (a + c) - b := by
  rw [sub_eq_add_neg a (b - c), neg_sub, sub_eq_add_neg c b, ← add_assoc, ← sub_eq_add_neg]

private theorem m41_sub_sub_sub_cancel_left (a b c : F) : (a - b) - (a - c) = c - b := by
  calc (a - b) - (a - c)
    _ = (a + (-b)) + (-(a + (-c))) := by
        rw [sub_eq_add_neg a b, sub_eq_add_neg a c, sub_eq_add_neg]
    _ = (a + (-b)) + ((-a) + c) := by rw [neg_add, neg_neg]
    _ = (a + (-a)) + ((-b) + c) := add_add_add_comm a (-b) (-a) c
    _ = 0 + (c + (-b)) := by rw [add_neg_cancel a, add_comm (-b) c]
    _ = c - b := by rw [zero_add, ← sub_eq_add_neg]

private theorem m41_add_lt_add_of_lt_of_le {a b c d : F} (hab : a < b) (hcd : c ≤ d) :
    a + c < b + d := by
  have h1 : a + c < b + c := by
    rw [add_comm a c, add_comm b c]
    exact OrderedField.add_lt_add_left hab c
  cases (le_iff_lt_or_eq c d).mp hcd with
  | inl hlt =>
    exact OrderedField.lt_trans h1 (OrderedField.add_lt_add_left hlt b)
  | inr heq =>
    rw [← heq]
    exact h1

private theorem m41_add_lt_add_of_le_of_lt {a b c d : F} (hab : a ≤ b) (hcd : c < d) :
    a + c < b + d := by
  rw [add_comm a c, add_comm b d]
  exact m41_add_lt_add_of_lt_of_le hcd hab

private theorem m41_neg_lt_zero_of_pos {a : F} (ha : (0 : F) < a) : -a < 0 := by
  have h := OrderedField.add_lt_add_left ha (-a)
  rw [add_zero, neg_add_cancel] at h
  exact h

theorem m41_neg_nonpos_of_nonneg {a : F} (ha : (0 : F) ≤ a) : -a ≤ 0 := by
  have h := hyst_neg_le_neg ha
  rw [neg_zero] at h
  exact h

private theorem m41_mul_neg_of_neg_of_pos {a b : F} (ha : a < 0) (hb : (0 : F) < b) :
    a * b < 0 := by
  have hpos : (0 : F) < (-a) * b := OrderedField.mul_pos (neg_pos_of_neg ha) hb
  rw [neg_mul] at hpos
  have hlt := m41_neg_lt_zero_of_pos hpos
  rw [neg_neg] at hlt
  exact hlt

private theorem m41_mul_neg_of_pos_of_neg {a b : F} (ha : (0 : F) < a) (hb : b < 0) :
    a * b < 0 := by
  rw [mul_comm]
  exact m41_mul_neg_of_neg_of_pos hb ha

private theorem m41_mul_le_mul_of_nonneg_left {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) :
    c * a ≤ c * b := by
  apply hyst_sub_nonneg_iff.mp
  rw [← mul_sub]
  exact mul_nonneg hc (hyst_sub_nonneg_iff.mpr hab)

private theorem m41_mul_le_mul_of_nonneg_right {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) :
    a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact m41_mul_le_mul_of_nonneg_left hab hc

private theorem m41_pos_of_mul_pos_left {a b : F} (hab : (0 : F) < a * b) (ha : (0 : F) < a) :
    (0 : F) < b := by
  have hinv : (0 : F) < inv a := inv_pos ha
  have hm : (0 : F) < inv a * (a * b) := OrderedField.mul_pos hinv hab
  rw [← mul_assoc, inv_mul_cancel (ne_of_gt ha), one_mul] at hm
  exact hm

theorem m41_nonneg_of_mul_nonneg_right {a b : F} (hab : (0 : F) ≤ a * b) (hb : (0 : F) < b) :
    (0 : F) ≤ a := by
  have hinv : (0 : F) ≤ inv b := le_of_lt (inv_pos hb)
  have hm : (0 : F) ≤ (a * b) * inv b := mul_nonneg hab hinv
  rw [mul_assoc, mul_inv_cancel (ne_of_gt hb), mul_one] at hm
  exact hm

private theorem m41_le_div_iff_mul_le {a b c : F} (hc : (0 : F) < c) :
    a ≤ b / c ↔ a * c ≤ b := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  constructor
  · intro h
    have hm := m41_mul_le_mul_of_nonneg_right h (le_of_lt hc)
    rw [div_mul_cancel b hc_ne] at hm
    exact hm
  · intro h
    have hm := m41_mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))
    rw [mul_assoc, mul_inv_cancel hc_ne, mul_one, ← div_eq_mul_inv] at hm
    exact hm

private theorem m41_div_lt_iff_lt_mul {a b c : F} (hc : (0 : F) < c) :
    a / c < b ↔ a < b * c := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  constructor
  · intro h
    have hm := mul_lt_mul_of_pos_right h hc
    rw [div_mul_cancel a hc_ne] at hm
    exact hm
  · intro h
    have hm := mul_lt_mul_of_pos_right h (inv_pos hc)
    rw [mul_assoc, mul_inv_cancel hc_ne, mul_one, ← div_eq_mul_inv] at hm
    exact hm

private theorem m41_div_self {a : F} (ha : a ≠ 0) : a / a = 1 := by
  rw [div_eq_mul_inv, mul_inv_cancel ha]

private theorem m41_sub_div (a b c : F) : (a - b) / c = a / c - b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, sub_mul]

private theorem m41_half_add_half (u : F) : u / 2 + u / 2 = u := by
  apply eq_of_mul_right_cancel two_ne_zero
  calc (u / 2 + u / 2) * 2
    _ = (u / 2) * 2 + (u / 2) * 2 := add_mul _ _ 2
    _ = u + u := by rw [div_mul_cancel u two_ne_zero]
    _ = u * 1 + u * 1 := by rw [mul_one]
    _ = u * (1 + 1) := (mul_add u 1 1).symm
    _ = u * 2 := rfl

theorem m41_exp_pos_of_hom {exp : F → F}
    (h_zero : exp 0 = 1) (h_add : ∀ a b : F, exp (a + b) = exp a * exp b) (u : F) :
    (0 : F) < exp u := by
  have h_prod_one : exp (u / 2) * exp (-(u / 2)) = 1 := by
    rw [← h_add (u / 2) (-(u / 2)), add_neg_cancel, h_zero]
  have h_half_ne : exp (u / 2) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h_prod_one
    exact ne_of_gt OrderedField.zero_lt_one h_prod_one.symm
  have h_sq : exp u = sq (exp (u / 2)) := by
    unfold sq
    rw [← h_add (u / 2) (u / 2), m41_half_add_half]
  rw [h_sq]
  exact sq_pos_of_ne_zero h_half_ne

theorem m41_pvLoadCurrent_diff (i_D : F → F) (G_sh I_ph v1 v2 : F) :
    pvLoadCurrent i_D G_sh I_ph v1 - pvLoadCurrent i_D G_sh I_ph v2 =
      (i_D v2 - i_D v1) + G_sh * (v2 - v1) := by
  unfold pvLoadCurrent
  calc (I_ph - (i_D v1 + G_sh * v1)) - (I_ph - (i_D v2 + G_sh * v2))
    _ = (i_D v2 + G_sh * v2) - (i_D v1 + G_sh * v1) :=
        m41_sub_sub_sub_cancel_left I_ph (i_D v1 + G_sh * v1) (i_D v2 + G_sh * v2)
    _ = (i_D v2 - i_D v1) + (G_sh * v2 - G_sh * v1) :=
        (sub_add_sub_comm (i_D v2) (i_D v1) (G_sh * v2) (G_sh * v1)).symm
    _ = (i_D v2 - i_D v1) + G_sh * (v2 - v1) := by rw [← mul_sub]

/-- **Theorem 41.1 (`emergent_dark_photodiode_zero_harvesting`)**:
    **Dark Zero-Harvesting Passivity Theorem**: For any drift-diffusion p-n junction
    `IsDriftDiffusionDiode i_D` with shunt leakage conductance `0 ≤ G_sh`, in the absence of
    illumination (`I_ph = 0`), harvested electrical power vanishes at `v = 0`, satisfies
    `pvHarvestedPower i_D G_sh 0 v ≤ 0` for all `v : F`, and is strictly negative
    (`pvHarvestedPower i_D G_sh 0 v < 0`) for every non-zero bias `v ≠ 0`. No unilluminated
    isothermal p-n junction can ever harvest electrical power. -/
theorem emergent_dark_photodiode_zero_harvesting {i_D : F → F} {G_sh : F}
    (hd : IsDriftDiffusionDiode i_D) (hG : (0 : F) ≤ G_sh) :
    pvHarvestedPower i_D G_sh 0 0 = 0 ∧
    (∀ v : F, pvHarvestedPower i_D G_sh 0 v ≤ 0) ∧
    (∀ v : F, v ≠ 0 → pvHarvestedPower i_D G_sh 0 v < 0) := by
  have h_dark_id : ∀ v : F, pvHarvestedPower i_D G_sh 0 v = -(v * i_D v + G_sh * sq v) := by
    intro v
    unfold pvHarvestedPower pvLoadCurrent sq
    calc v * (0 - (i_D v + G_sh * v))
      _ = v * (-(i_D v + G_sh * v)) := by rw [m41_zero_sub]
      _ = -(v * (i_D v + G_sh * v)) := mul_neg v _
      _ = -(v * i_D v + v * (G_sh * v)) := by rw [mul_add]
      _ = -(v * i_D v + G_sh * (v * v)) := by
          rw [← mul_assoc v G_sh v, mul_comm v G_sh, mul_assoc G_sh v v]
  refine ⟨?_, ?_, ?_⟩
  · unfold pvHarvestedPower
    exact zero_mul _
  · intro v
    rw [h_dark_id v]
    exact m41_neg_nonpos_of_nonneg (add_nonneg (diode_nonneg_power hd v) (mul_nonneg hG (sq_nonneg v)))
  · intro v hv
    rw [h_dark_id v]
    exact m41_neg_lt_zero_of_pos
      (add_pos_of_pos_of_nonneg (diode_strict_pos_power hd hv) (mul_nonneg hG (sq_nonneg v)))

/-- **Theorem 41.2 (`emergent_pv_load_current_strict_anti`)**:
    For any `IsDriftDiffusionDiode i_D` and shunt conductance `0 ≤ G_sh`, the photovoltaic
    terminal load current `pvLoadCurrent i_D G_sh I_ph` is strictly decreasing with voltage
    (`v1 < v2 → pvLoadCurrent i_D G_sh I_ph v2 < pvLoadCurrent i_D G_sh I_ph v1`) and equals
    the photocurrent `I_ph` at short-circuit (`v = 0`). -/
theorem emergent_pv_load_current_strict_anti {i_D : F → F} {G_sh : F}
    (hd : IsDriftDiffusionDiode i_D) (hG : (0 : F) ≤ G_sh) (I_ph : F) :
    pvLoadCurrent i_D G_sh I_ph 0 = I_ph ∧
    (∀ v1 v2 : F, v1 < v2 → pvLoadCurrent i_D G_sh I_ph v2 < pvLoadCurrent i_D G_sh I_ph v1) := by
  refine ⟨?_, ?_⟩
  · unfold pvLoadCurrent
    rw [hd.zero_bias, mul_zero, add_zero, sub_zero]
  · intro v1 v2 hlt
    apply lt_of_sub_pos
    rw [m41_pvLoadCurrent_diff]
    have h_diode : (0 : F) < i_D v2 - i_D v1 := sub_pos_of_lt (hd.strict_mono v1 v2 hlt)
    have h_shunt : (0 : F) ≤ G_sh * (v2 - v1) := mul_nonneg hG (le_of_lt (sub_pos_of_lt hlt))
    exact add_pos_of_pos_of_nonneg h_diode h_shunt

/-- **Theorem 41.3 (`emergent_pv_voc_pos_and_unique`)**:
    **Short-Circuit Current, Strict Monotonicity, & Open-Circuit Voltage Positivity/Uniqueness**:
    For any illuminated drift-diffusion p-n junction (`IsDriftDiffusionDiode i_D`, `0 ≤ G_sh`,
    `0 < I_ph`), short-circuit current satisfies `pvLoadCurrent i_D G_sh I_ph 0 = I_ph > 0`,
    load current is strictly decreasing, and any open-circuit voltage `V_oc` satisfying
    `pvLoadCurrent i_D G_sh I_ph V_oc = 0` is strictly positive (`0 < V_oc`) and globally unique. -/
theorem emergent_pv_voc_pos_and_unique {i_D : F → F} {G_sh I_ph V_oc : F}
    (hd : IsDriftDiffusionDiode i_D) (hG : (0 : F) ≤ G_sh) (hIph : (0 : F) < I_ph)
    (hVoc : pvLoadCurrent i_D G_sh I_ph V_oc = 0) :
    pvLoadCurrent i_D G_sh I_ph 0 = I_ph ∧
    (0 : F) < pvLoadCurrent i_D G_sh I_ph 0 ∧
    (∀ v1 v2 : F, v1 < v2 → pvLoadCurrent i_D G_sh I_ph v2 < pvLoadCurrent i_D G_sh I_ph v1) ∧
    (0 : F) < V_oc ∧
    (∀ V_oc' : F, pvLoadCurrent i_D G_sh I_ph V_oc' = 0 → V_oc' = V_oc) := by
  have h_base := emergent_pv_load_current_strict_anti hd hG I_ph
  have h_sc : pvLoadCurrent i_D G_sh I_ph 0 = I_ph := h_base.1
  have h_anti := h_base.2
  have h_sc_pos : (0 : F) < pvLoadCurrent i_D G_sh I_ph 0 := by
    rw [h_sc]
    exact hIph
  have h_voc_pos : (0 : F) < V_oc := by
    cases OrderedField.lt_trichotomy 0 V_oc with
    | inl hpos => exact hpos
    | inr hrest =>
      cases hrest with
      | inl heq =>
        have h0 : I_ph = 0 :=
          h_sc.symm.trans ((congrArg (pvLoadCurrent i_D G_sh I_ph) heq).trans hVoc)
        rw [h0] at hIph
        exact False.elim (OrderedField.lt_irrefl 0 hIph)
      | inr hneg =>
        have h_lt : pvLoadCurrent i_D G_sh I_ph 0 < pvLoadCurrent i_D G_sh I_ph V_oc :=
          h_anti V_oc 0 hneg
        rw [h_sc, hVoc] at h_lt
        exact False.elim (OrderedField.lt_irrefl 0 (OrderedField.lt_trans hIph h_lt))
  have h_unique : ∀ V_oc' : F, pvLoadCurrent i_D G_sh I_ph V_oc' = 0 → V_oc' = V_oc := by
    intro V_oc' hVoc'
    cases OrderedField.lt_trichotomy V_oc' V_oc with
    | inl hlt =>
      have hc := h_anti V_oc' V_oc hlt
      rw [hVoc, hVoc'] at hc
      exact False.elim (OrderedField.lt_irrefl 0 hc)
    | inr hrest =>
      cases hrest with
      | inl heq => exact heq
      | inr hgt =>
        have hc := h_anti V_oc V_oc' hgt
        rw [hVoc, hVoc'] at hc
        exact False.elim (OrderedField.lt_irrefl 0 hc)
  exact ⟨h_sc, h_sc_pos, h_anti, h_voc_pos, h_unique⟩

/-- **Theorem 41.4 (`emergent_pv_active_power_quadrant_iff`)**:
    **Exact Optoelectronic Three-Regime Operating Quadrant & Active Power Window**:
    Given an illuminated p-n junction (`IsDriftDiffusionDiode i_D`, `0 ≤ G_sh`, `0 < I_ph`) with
    open-circuit voltage `pvLoadCurrent i_D G_sh I_ph V_oc = 0`:
    1. **Active Photovoltaic Power-Harvesting Window**: `0 < pvHarvestedPower i_D G_sh I_ph v`
       holds if and only if `0 < v ∧ v < V_oc`; throughout `0 < v < V_oc`, load current satisfies
       `0 < pvLoadCurrent i_D G_sh I_ph v < I_ph` and harvested power strictly obeys the
       rectangular Fill-Factor `< 1` bound `0 < pvHarvestedPower i_D G_sh I_ph v < I_ph * V_oc`.
    2. **Photodetector (`v < 0`) & Electroluminescent LED (`V_oc < v`) Power-Consuming Regimes**:
       `pvHarvestedPower i_D G_sh I_ph v < 0` holds if and only if `v < 0 ∨ V_oc < v`.
    3. **Short-Circuit / Open-Circuit Zero-Power Boundaries**:
       `pvHarvestedPower i_D G_sh I_ph v = 0` holds if and only if `v = 0 ∨ v = V_oc`. -/
theorem emergent_pv_active_power_quadrant_iff {i_D : F → F} {G_sh I_ph V_oc : F}
    (hd : IsDriftDiffusionDiode i_D) (hG : (0 : F) ≤ G_sh) (hIph : (0 : F) < I_ph)
    (hVoc : pvLoadCurrent i_D G_sh I_ph V_oc = 0) (v : F) :
    ((0 : F) < pvHarvestedPower i_D G_sh I_ph v ↔ ((0 : F) < v ∧ v < V_oc)) ∧
    (((0 : F) < v ∧ v < V_oc) →
      (0 : F) < pvLoadCurrent i_D G_sh I_ph v ∧
      pvLoadCurrent i_D G_sh I_ph v < I_ph ∧
      (0 : F) < pvHarvestedPower i_D G_sh I_ph v ∧
      pvHarvestedPower i_D G_sh I_ph v < I_ph * V_oc) ∧
    (pvHarvestedPower i_D G_sh I_ph v < 0 ↔ (v < 0 ∨ V_oc < v)) ∧
    (pvHarvestedPower i_D G_sh I_ph v = 0 ↔ (v = 0 ∨ v = V_oc)) := by
  have h_voc_info := emergent_pv_voc_pos_and_unique hd hG hIph hVoc
  have h_sc : pvLoadCurrent i_D G_sh I_ph 0 = I_ph := h_voc_info.1
  have h_anti := h_voc_info.2.2.1
  have h_voc_pos : (0 : F) < V_oc := h_voc_info.2.2.2.1
  have h_window :
      ((0 : F) < v ∧ v < V_oc) →
        (0 : F) < pvLoadCurrent i_D G_sh I_ph v ∧
        pvLoadCurrent i_D G_sh I_ph v < I_ph ∧
        (0 : F) < pvHarvestedPower i_D G_sh I_ph v ∧
        pvHarvestedPower i_D G_sh I_ph v < I_ph * V_oc := by
    intro hw
    have hv_pos : (0 : F) < v := hw.1
    have hv_lt : v < V_oc := hw.2
    have hi_pos : (0 : F) < pvLoadCurrent i_D G_sh I_ph v := by
      have h_lt := h_anti v V_oc hv_lt
      rw [hVoc] at h_lt
      exact h_lt
    have hi_lt : pvLoadCurrent i_D G_sh I_ph v < I_ph := by
      have h_lt := h_anti 0 v hv_pos
      rw [h_sc] at h_lt
      exact h_lt
    have hp_pos : (0 : F) < pvHarvestedPower i_D G_sh I_ph v :=
      OrderedField.mul_pos hv_pos hi_pos
    have hp_lt1 : v * pvLoadCurrent i_D G_sh I_ph v < v * I_ph :=
      mul_lt_mul_of_pos_left hi_lt hv_pos
    have hp_lt2 : v * I_ph < V_oc * I_ph :=
      mul_lt_mul_of_pos_right hv_lt hIph
    have hp_rect : pvHarvestedPower i_D G_sh I_ph v < I_ph * V_oc := by
      unfold pvHarvestedPower
      rw [mul_comm I_ph V_oc]
      exact OrderedField.lt_trans hp_lt1 hp_lt2
    exact ⟨hi_pos, hi_lt, hp_pos, hp_rect⟩
  have h_neg_regime : (v < 0 ∨ V_oc < v) → pvHarvestedPower i_D G_sh I_ph v < 0 := by
    intro h_out
    unfold pvHarvestedPower
    cases h_out with
    | inl hv_neg =>
      have hi_gt_sc : I_ph < pvLoadCurrent i_D G_sh I_ph v := by
        have h_lt := h_anti v 0 hv_neg
        rw [h_sc] at h_lt
        exact h_lt
      exact m41_mul_neg_of_neg_of_pos hv_neg (OrderedField.lt_trans hIph hi_gt_sc)
    | inr hv_above =>
      have hi_neg : pvLoadCurrent i_D G_sh I_ph v < 0 := by
        have h_lt := h_anti V_oc v hv_above
        rw [hVoc] at h_lt
        exact h_lt
      exact m41_mul_neg_of_pos_of_neg (OrderedField.lt_trans h_voc_pos hv_above) hi_neg
  have h_zero_regime : (v = 0 ∨ v = V_oc) → pvHarvestedPower i_D G_sh I_ph v = 0 := by
    intro hz
    unfold pvHarvestedPower
    cases hz with
    | inl hv0 =>
      rw [hv0, zero_mul]
    | inr hv_oc =>
      rw [hv_oc, hVoc, mul_zero]
  refine ⟨⟨?_, fun hw => (h_window hw).2.2.1⟩, h_window, ⟨?_, h_neg_regime⟩, ⟨?_, h_zero_regime⟩⟩
  · intro hp_pos
    cases OrderedField.lt_trichotomy 0 v with
    | inl hv_pos =>
      cases OrderedField.lt_trichotomy v V_oc with
      | inl hv_lt => exact ⟨hv_pos, hv_lt⟩
      | inr hrest =>
        cases hrest with
        | inl heq =>
          have hz := h_zero_regime (Or.inr heq)
          rw [hz] at hp_pos
          exact False.elim (OrderedField.lt_irrefl (0 : F) hp_pos)
        | inr hgt =>
          have hn := h_neg_regime (Or.inr hgt)
          exact False.elim (OrderedField.lt_irrefl (0 : F) (OrderedField.lt_trans hp_pos hn))
    | inr hrest =>
      cases hrest with
      | inl heq =>
        have hz := h_zero_regime (Or.inl heq.symm)
        rw [hz] at hp_pos
        exact False.elim (OrderedField.lt_irrefl (0 : F) hp_pos)
      | inr hv_neg =>
        have hn := h_neg_regime (Or.inl hv_neg)
        exact False.elim (OrderedField.lt_irrefl (0 : F) (OrderedField.lt_trans hp_pos hn))
  · intro hp_neg
    cases OrderedField.lt_trichotomy v 0 with
    | inl hv_neg => exact Or.inl hv_neg
    | inr hrest =>
      cases hrest with
      | inl heq =>
        have hz := h_zero_regime (Or.inl heq)
        rw [hz] at hp_neg
        exact False.elim (OrderedField.lt_irrefl (0 : F) hp_neg)
      | inr hv_pos =>
        cases OrderedField.lt_trichotomy V_oc v with
        | inl hv_above => exact Or.inr hv_above
        | inr hrest2 =>
          cases hrest2 with
          | inl heq =>
            have hz := h_zero_regime (Or.inr heq.symm)
            rw [hz] at hp_neg
            exact False.elim (OrderedField.lt_irrefl (0 : F) hp_neg)
          | inr hv_lt =>
            have hp_pos := (h_window ⟨hv_pos, hv_lt⟩).2.2.1
            exact False.elim (OrderedField.lt_irrefl (0 : F) (OrderedField.lt_trans hp_pos hp_neg))
  · intro hp_zero
    cases OrderedField.lt_trichotomy v 0 with
    | inl hv_neg =>
      have hn := h_neg_regime (Or.inl hv_neg)
      rw [hp_zero] at hn
      exact False.elim (OrderedField.lt_irrefl (0 : F) hn)
    | inr hrest =>
      cases hrest with
      | inl heq => exact Or.inl heq
      | inr hv_pos =>
        cases OrderedField.lt_trichotomy v V_oc with
        | inl hv_lt =>
          have hp_pos := (h_window ⟨hv_pos, hv_lt⟩).2.2.1
          rw [hp_zero] at hp_pos
          exact False.elim (OrderedField.lt_irrefl (0 : F) hp_pos)
        | inr hrest2 =>
          cases hrest2 with
          | inl heq => exact Or.inr heq
          | inr hv_above =>
            have hn := h_neg_regime (Or.inr hv_above)
            rw [hp_zero] at hn
            exact False.elim (OrderedField.lt_irrefl (0 : F) hn)

/-- **Theorem 41.5 (`emergent_pv_fill_factor_strictly_lt_one`)**:
    **Universal Strict Fill-Factor `< 1` Bound**: For any illuminated drift-diffusion solar cell
    (`IsDriftDiffusionDiode i_D`, `0 ≤ G_sh`, `0 < I_ph`, `pvLoadCurrent i_D G_sh I_ph V_oc = 0`),
    at **every** terminal bias `v : F` (including any Maximum Power Point `v_mpp`), harvested
    power strictly obeys `pvHarvestedPower i_D G_sh I_ph v < I_ph * V_oc` and the dimensionless
    Fill Factor strictly satisfies `pvFillFactor i_D G_sh I_ph V_oc v < 1` (with `0 < FF(v)`
    iff `0 < v ∧ v < V_oc`). -/
theorem emergent_pv_fill_factor_strictly_lt_one {i_D : F → F} {G_sh I_ph V_oc : F}
    (hd : IsDriftDiffusionDiode i_D) (hG : (0 : F) ≤ G_sh) (hIph : (0 : F) < I_ph)
    (hVoc : pvLoadCurrent i_D G_sh I_ph V_oc = 0) (v : F) :
    pvHarvestedPower i_D G_sh I_ph v < I_ph * V_oc ∧
    pvFillFactor i_D G_sh I_ph V_oc v < 1 ∧
    ((0 : F) < pvFillFactor i_D G_sh I_ph V_oc v ↔ ((0 : F) < v ∧ v < V_oc)) := by
  have h_voc_pos : (0 : F) < V_oc :=
    (emergent_pv_voc_pos_and_unique hd hG hIph hVoc).2.2.2.1
  have h_rect_pos : (0 : F) < I_ph * V_oc := OrderedField.mul_pos hIph h_voc_pos
  have h_quad := emergent_pv_active_power_quadrant_iff hd hG hIph hVoc v
  have hp_lt_rect : pvHarvestedPower i_D G_sh I_ph v < I_ph * V_oc := by
    cases OrderedField.lt_trichotomy 0 (pvHarvestedPower i_D G_sh I_ph v) with
    | inl hp_pos =>
      exact (h_quad.2.1 (h_quad.1.mp hp_pos)).2.2.2
    | inr hrest =>
      cases hrest with
      | inl hp_eq =>
        rw [← hp_eq]
        exact h_rect_pos
      | inr hp_neg =>
        exact OrderedField.lt_trans hp_neg h_rect_pos
  have h_ff_lt : pvFillFactor i_D G_sh I_ph V_oc v < 1 := by
    unfold pvFillFactor
    apply (m41_div_lt_iff_lt_mul h_rect_pos).mpr
    rw [one_mul]
    exact hp_lt_rect
  have h_ff_pos_iff : (0 : F) < pvFillFactor i_D G_sh I_ph V_oc v ↔ ((0 : F) < v ∧ v < V_oc) := by
    constructor
    · intro hff
      unfold pvFillFactor at hff
      have hm := mul_lt_mul_of_pos_right hff h_rect_pos
      rw [zero_mul, div_mul_cancel _ (ne_of_gt h_rect_pos)] at hm
      exact h_quad.1.mp hm
    · intro hw
      unfold pvFillFactor
      exact div_pos (h_quad.1.mpr hw) h_rect_pos
  exact ⟨hp_lt_rect, h_ff_lt, h_ff_pos_iff⟩

/-- **Theorem 41.6 (`emergent_pv_mpp_bregman_quadratic_identity`)**:
    **Exact Non-Calculus MPP Bregman-Quadratic Power Deficit Identity**:
    Whenever a candidate bias `v_mpp` satisfies the Incremental Conductance Law
    `pvLoadCurrent i_D G_sh I_ph v_mpp = v_mpp * (g_D_tan + G_sh)`, the harvested power gap
    against ANY bias `v : F` decomposes identically (zero derivatives assumed!) into an exact
    quadratic ohmic loss plus `v` times the diode tangent-chord excess:
    `P_harv(v_mpp) - P_harv(v) = (g_D_tan + G_sh) * (v - v_mpp)² + v * ((i_D v - i_D v_mpp) - (v - v_mpp) * g_D_tan)`. -/
theorem emergent_pv_mpp_bregman_quadratic_identity
    (i_D : F → F) (G_sh I_ph v_mpp g_D_tan v : F)
    (h_inc_cond : pvLoadCurrent i_D G_sh I_ph v_mpp = v_mpp * (g_D_tan + G_sh)) :
    pvHarvestedPower i_D G_sh I_ph v_mpp - pvHarvestedPower i_D G_sh I_ph v =
      (g_D_tan + G_sh) * sq (v - v_mpp) +
      v * ((i_D v - i_D v_mpp) - (v - v_mpp) * g_D_tan) := by
  have h_diff_split :
      pvLoadCurrent i_D G_sh I_ph v_mpp - pvLoadCurrent i_D G_sh I_ph v =
        ((i_D v - i_D v_mpp) - (v - v_mpp) * g_D_tan) + (v - v_mpp) * (g_D_tan + G_sh) := by
    rw [m41_pvLoadCurrent_diff, mul_add (v - v_mpp) g_D_tan G_sh,
        ← add_assoc ((i_D v - i_D v_mpp) - (v - v_mpp) * g_D_tan),
        sub_add_cancel, mul_comm (v - v_mpp) G_sh]
  have h_quad_combine : ∀ G_tot : F,
      (v_mpp - v) * (v_mpp * G_tot) + v * ((v - v_mpp) * G_tot) = G_tot * sq (v - v_mpp) := by
    intro G_tot
    unfold sq
    calc (v_mpp - v) * (v_mpp * G_tot) + v * ((v - v_mpp) * G_tot)
      _ = (-(v - v_mpp)) * (v_mpp * G_tot) + v * ((v - v_mpp) * G_tot) := by
          rw [neg_sub v v_mpp]
      _ = v * ((v - v_mpp) * G_tot) - (v - v_mpp) * (v_mpp * G_tot) := by
          rw [neg_mul, add_comm, ← sub_eq_add_neg]
      _ = (G_tot * (v - v_mpp)) * v - (G_tot * (v - v_mpp)) * v_mpp := by
          rw [mul_comm (v - v_mpp) G_tot, mul_comm v (G_tot * (v - v_mpp)),
              ← mul_assoc (v - v_mpp) v_mpp G_tot, mul_comm ((v - v_mpp) * v_mpp) G_tot,
              mul_assoc G_tot (v - v_mpp) v_mpp]
      _ = (G_tot * (v - v_mpp)) * (v - v_mpp) := (mul_sub _ v v_mpp).symm
      _ = G_tot * ((v - v_mpp) * (v - v_mpp)) := mul_assoc G_tot _ _
  unfold pvHarvestedPower
  calc v_mpp * pvLoadCurrent i_D G_sh I_ph v_mpp - v * pvLoadCurrent i_D G_sh I_ph v
    _ = (v_mpp * pvLoadCurrent i_D G_sh I_ph v_mpp - v * pvLoadCurrent i_D G_sh I_ph v_mpp) +
          (v * pvLoadCurrent i_D G_sh I_ph v_mpp - v * pvLoadCurrent i_D G_sh I_ph v) :=
        (sub_add_sub_cancel _ _ _).symm
    _ = (v_mpp - v) * pvLoadCurrent i_D G_sh I_ph v_mpp +
          v * (pvLoadCurrent i_D G_sh I_ph v_mpp - pvLoadCurrent i_D G_sh I_ph v) := by
        rw [← sub_mul, ← mul_sub]
    _ = (v_mpp - v) * (v_mpp * (g_D_tan + G_sh)) +
          v * (((i_D v - i_D v_mpp) - (v - v_mpp) * g_D_tan) + (v - v_mpp) * (g_D_tan + G_sh)) := by
        rw [h_diff_split, h_inc_cond]
    _ = (v_mpp - v) * (v_mpp * (g_D_tan + G_sh)) +
          (v * ((v - v_mpp) * (g_D_tan + G_sh)) +
            v * ((i_D v - i_D v_mpp) - (v - v_mpp) * g_D_tan)) := by
        rw [mul_add v ((i_D v - i_D v_mpp) - (v - v_mpp) * g_D_tan) ((v - v_mpp) * (g_D_tan + G_sh)),
            add_comm (v * ((i_D v - i_D v_mpp) - (v - v_mpp) * g_D_tan))]
    _ = ((v_mpp - v) * (v_mpp * (g_D_tan + G_sh)) + v * ((v - v_mpp) * (g_D_tan + G_sh))) +
          v * ((i_D v - i_D v_mpp) - (v - v_mpp) * g_D_tan) :=
        (add_assoc _ _ _).symm
    _ = (g_D_tan + G_sh) * sq (v - v_mpp) +
          v * ((i_D v - i_D v_mpp) - (v - v_mpp) * g_D_tan) := by
        rw [h_quad_combine (g_D_tan + G_sh)]

/-- **Theorem 41.7 (`emergent_pv_mpp_incremental_conductance_bound`)**:
    **Maximum Power Point (MPP) Secant & Incremental Conductance Global Optimality Theorem**:
    For any drift-diffusion p-n junction (`IsDriftDiffusionDiode i_D`) with shunt conductance
    `0 ≤ G_sh`, if `0 < v_mpp` has a supporting convex diode tangent `g_D_tan` satisfying
    `∀ v : F, (v - v_mpp) * g_D_tan ≤ i_D v - i_D v_mpp` and satisfies the classic MPPT
    Incremental Conductance Law `pvLoadCurrent i_D G_sh I_ph v_mpp = v_mpp * (g_D_tan + G_sh)`:
    1. `0 < g_D_tan`, `0 < I_ph`, and `0 < pvHarvestedPower i_D G_sh I_ph v_mpp` emerge automatically;
    2. For **ALL** biases `v : F` (forward AND reverse!),
       `pvHarvestedPower i_D G_sh I_ph v ≤ pvHarvestedPower i_D G_sh I_ph v_mpp`;
    3. For **ALL** `v ≠ v_mpp` in `F`,
       `pvHarvestedPower i_D G_sh I_ph v < pvHarvestedPower i_D G_sh I_ph v_mpp`
       (unique global maximum solar power proved algebraically without calculus!). -/
theorem emergent_pv_mpp_incremental_conductance_bound
    {i_D : F → F} {G_sh I_ph v_mpp g_D_tan : F}
    (hd : IsDriftDiffusionDiode i_D) (hG : (0 : F) ≤ G_sh)
    (h_vmpp_pos : (0 : F) < v_mpp)
    (h_convex_at : ∀ v : F, (v - v_mpp) * g_D_tan ≤ i_D v - i_D v_mpp)
    (h_inc_cond : pvLoadCurrent i_D G_sh I_ph v_mpp = v_mpp * (g_D_tan + G_sh)) :
    (0 : F) < g_D_tan ∧
    (0 : F) < I_ph ∧
    (0 : F) < pvHarvestedPower i_D G_sh I_ph v_mpp ∧
    (∀ v : F, pvHarvestedPower i_D G_sh I_ph v ≤ pvHarvestedPower i_D G_sh I_ph v_mpp) ∧
    (∀ v : F, v ≠ v_mpp → pvHarvestedPower i_D G_sh I_ph v < pvHarvestedPower i_D G_sh I_ph v_mpp) := by
  have h_id_pos : (0 : F) < i_D v_mpp := by
    rw [← hd.zero_bias]
    exact hd.strict_mono 0 v_mpp h_vmpp_pos
  have h_at_zero : (0 - v_mpp) * g_D_tan ≤ i_D 0 - i_D v_mpp := h_convex_at 0
  rw [m41_zero_sub, hd.zero_bias, m41_zero_sub, neg_mul] at h_at_zero
  have h_vg_ge : i_D v_mpp ≤ v_mpp * g_D_tan := by
    have hn := hyst_neg_le_neg h_at_zero
    rw [neg_neg, neg_neg] at hn
    exact hn
  have h_vg_pos : (0 : F) < v_mpp * g_D_tan := by
    cases (le_iff_lt_or_eq (i_D v_mpp) (v_mpp * g_D_tan)).mp h_vg_ge with
    | inl hlt => exact OrderedField.lt_trans h_id_pos hlt
    | inr heq =>
      rw [← heq]
      exact h_id_pos
  have hg_pos : (0 : F) < g_D_tan := m41_pos_of_mul_pos_left h_vg_pos h_vmpp_pos
  have hGtot_pos : (0 : F) < g_D_tan + G_sh := add_pos_of_pos_of_nonneg hg_pos hG
  have him_pos : (0 : F) < pvLoadCurrent i_D G_sh I_ph v_mpp := by
    rw [h_inc_cond]
    exact OrderedField.mul_pos h_vmpp_pos hGtot_pos
  have hPm_pos : (0 : F) < pvHarvestedPower i_D G_sh I_ph v_mpp :=
    OrderedField.mul_pos h_vmpp_pos him_pos
  have hIph_split :
      I_ph = pvLoadCurrent i_D G_sh I_ph v_mpp + (i_D v_mpp + G_sh * v_mpp) := by
    unfold pvLoadCurrent
    exact (sub_add_cancel I_ph (i_D v_mpp + G_sh * v_mpp)).symm
  have hIph_pos : (0 : F) < I_ph := by
    rw [hIph_split]
    exact add_pos him_pos
      (add_pos_of_pos_of_nonneg h_id_pos (mul_nonneg hG (le_of_lt h_vmpp_pos)))
  have h_strict :
      ∀ v : F, v ≠ v_mpp →
        pvHarvestedPower i_D G_sh I_ph v < pvHarvestedPower i_D G_sh I_ph v_mpp := by
    intro v hne
    cases OrderedField.lt_trichotomy v 0 with
    | inl hv_neg =>
      have h_anti := emergent_pv_load_current_strict_anti hd hG I_ph
      have hi_gt : I_ph < pvLoadCurrent i_D G_sh I_ph v := by
        have h_lt := h_anti.2 v 0 hv_neg
        rw [h_anti.1] at h_lt
        exact h_lt
      have hp_neg : pvHarvestedPower i_D G_sh I_ph v < 0 :=
        m41_mul_neg_of_neg_of_pos hv_neg (OrderedField.lt_trans hIph_pos hi_gt)
      exact OrderedField.lt_trans hp_neg hPm_pos
    | inr hrest =>
      have hv_nonneg : (0 : F) ≤ v := by
        cases hrest with
        | inl heq =>
          rw [heq]
          exact le_refl 0
        | inr hgt => exact le_of_lt hgt
      apply lt_of_sub_pos
      rw [emergent_pv_mpp_bregman_quadratic_identity i_D G_sh I_ph v_mpp g_D_tan v h_inc_cond]
      have h_dv_ne : v - v_mpp ≠ 0 := fun h0 => hne (sub_eq_zero_iff.mp h0)
      have h_quad_pos : (0 : F) < (g_D_tan + G_sh) * sq (v - v_mpp) :=
        OrderedField.mul_pos hGtot_pos (sq_pos_of_ne_zero h_dv_ne)
      have h_breg_nn : (0 : F) ≤ v * ((i_D v - i_D v_mpp) - (v - v_mpp) * g_D_tan) :=
        mul_nonneg hv_nonneg (hyst_sub_nonneg_iff.mpr (h_convex_at v))
      exact add_pos_of_pos_of_nonneg h_quad_pos h_breg_nn
  have h_le :
      ∀ v : F, pvHarvestedPower i_D G_sh I_ph v ≤ pvHarvestedPower i_D G_sh I_ph v_mpp := by
    intro v
    cases OrderedField.lt_trichotomy v v_mpp with
    | inl hlt =>
      have hne : v ≠ v_mpp := fun heq => OrderedField.lt_irrefl v_mpp (heq ▸ hlt)
      exact le_of_lt (h_strict v hne)
    | inr hrest =>
      cases hrest with
      | inl heq =>
        rw [heq]
        exact le_refl _
      | inr hgt =>
        exact le_of_lt (h_strict v (ne_of_gt hgt))
  exact ⟨hg_pos, hIph_pos, hPm_pos, h_le, h_strict⟩

/-- **Theorem 41.8 (`emergent_pv_mpp_global_uniqueness`)**:
    Any two positive operating biases `v_mpp1, v_mpp2 > 0` satisfying the Incremental Conductance
    Law with supporting convex diode tangents `g_D1, g_D2` coincide identically (`v_mpp1 = v_mpp2`). -/
theorem emergent_pv_mpp_global_uniqueness
    {i_D : F → F} {G_sh I_ph v_mpp1 v_mpp2 g_D1 g_D2 : F}
    (hd : IsDriftDiffusionDiode i_D) (hG : (0 : F) ≤ G_sh)
    (hv1 : (0 : F) < v_mpp1)
    (hc1 : ∀ v : F, (v - v_mpp1) * g_D1 ≤ i_D v - i_D v_mpp1)
    (hi1 : pvLoadCurrent i_D G_sh I_ph v_mpp1 = v_mpp1 * (g_D1 + G_sh))
    (hv2 : (0 : F) < v_mpp2)
    (hc2 : ∀ v : F, (v - v_mpp2) * g_D2 ≤ i_D v - i_D v_mpp2)
    (hi2 : pvLoadCurrent i_D G_sh I_ph v_mpp2 = v_mpp2 * (g_D2 + G_sh)) :
    v_mpp1 = v_mpp2 := by
  have hm1 := (emergent_pv_mpp_incremental_conductance_bound hd hG hv1 hc1 hi1).2.2.2.2
  have hm2 := (emergent_pv_mpp_incremental_conductance_bound hd hG hv2 hc2 hi2).2.2.2.2
  cases OrderedField.lt_trichotomy v_mpp1 v_mpp2 with
  | inl hlt =>
    have hne12 : v_mpp1 ≠ v_mpp2 := fun heq => OrderedField.lt_irrefl v_mpp2 (heq ▸ hlt)
    have hne21 : v_mpp2 ≠ v_mpp1 := fun heq => hne12 heq.symm
    exact False.elim
      (OrderedField.lt_irrefl _ (OrderedField.lt_trans (hm2 v_mpp1 hne12) (hm1 v_mpp2 hne21)))
  | inr hrest =>
    cases hrest with
    | inl heq => exact heq
    | inr hgt =>
      have hne21 : v_mpp2 ≠ v_mpp1 := fun heq => OrderedField.lt_irrefl v_mpp1 (heq ▸ hgt)
      have hne12 : v_mpp1 ≠ v_mpp2 := fun heq => hne21 heq.symm
      exact False.elim
        (OrderedField.lt_irrefl _ (OrderedField.lt_trans (hm1 v_mpp2 hne21) (hm2 v_mpp1 hne12)))

/-- **Theorem 41.9 (`emergent_shockley_supporting_tangent_inequality`)**:
    From `exp 0 = 1`, additive-to-multiplicative homomorphism `exp (a + b) = exp a * exp b`, and
    tangent convexity `1 + x ≤ exp x`, Shockley's p-n junction law `shockleyCurrent Is vt_inv exp`
    (`0 < Is`) obeys the global supporting tangent inequality
    `(v - v0) * shockleyTangentConductance Is vt_inv exp v0 ≤ shockleyCurrent Is vt_inv exp v - shockleyCurrent Is vt_inv exp v0`
    at every reference bias `v0 : F` and inverse thermal voltage `vt_inv : F`. -/
theorem emergent_shockley_supporting_tangent_inequality
    {Is : F} {exp : F → F}
    (hIs : (0 : F) < Is) (vt_inv : F)
    (h_zero : exp 0 = 1)
    (h_add : ∀ a b : F, exp (a + b) = exp a * exp b)
    (h_tan : ∀ x : F, 1 + x ≤ exp x)
    (v0 v : F) :
    (v - v0) * shockleyTangentConductance Is vt_inv exp v0 ≤
      shockleyCurrent Is vt_inv exp v - shockleyCurrent Is vt_inv exp v0 := by
  have hexp0_pos : (0 : F) < exp (v0 * vt_inv) := m41_exp_pos_of_hom h_zero h_add (v0 * vt_inv)
  have h_scale_pos : (0 : F) < Is * exp (v0 * vt_inv) := OrderedField.mul_pos hIs hexp0_pos
  let x : F := (v - v0) * vt_inv
  have hx_le : x ≤ exp x - 1 := by
    have ht : 1 + x ≤ exp x := h_tan x
    have hsub := hyst_add_le_add ht (le_refl (-1 : F))
    rw [add_comm 1 x, ← sub_eq_add_neg (x + 1) 1, add_sub_cancel, ← sub_eq_add_neg] at hsub
    exact hsub
  have hm := m41_mul_le_mul_of_nonneg_left hx_le (le_of_lt h_scale_pos)
  have h_lhs : (Is * exp (v0 * vt_inv)) * x = (v - v0) * shockleyTangentConductance Is vt_inv exp v0 := by
    unfold shockleyTangentConductance
    show (Is * exp (v0 * vt_inv)) * ((v - v0) * vt_inv) =
      (v - v0) * ((Is * vt_inv) * exp (v0 * vt_inv))
    calc (Is * exp (v0 * vt_inv)) * ((v - v0) * vt_inv)
      _ = (Is * (v - v0)) * (exp (v0 * vt_inv) * vt_inv) :=
          mul_mul_mul_comm Is (exp (v0 * vt_inv)) (v - v0) vt_inv
      _ = ((v - v0) * Is) * (vt_inv * exp (v0 * vt_inv)) := by
          rw [mul_comm Is (v - v0), mul_comm (exp (v0 * vt_inv)) vt_inv]
      _ = (v - v0) * (Is * (vt_inv * exp (v0 * vt_inv))) := mul_assoc (v - v0) Is _
      _ = (v - v0) * ((Is * vt_inv) * exp (v0 * vt_inv)) := by
          rw [mul_assoc Is vt_inv (exp (v0 * vt_inv))]
  have h_arg : v0 * vt_inv + x = v * vt_inv := by
    show v0 * vt_inv + (v - v0) * vt_inv = v * vt_inv
    rw [← add_mul, add_comm v0 (v - v0), sub_add_cancel]
  have h_rhs :
      (Is * exp (v0 * vt_inv)) * (exp x - 1) =
        shockleyCurrent Is vt_inv exp v - shockleyCurrent Is vt_inv exp v0 := by
    unfold shockleyCurrent
    calc (Is * exp (v0 * vt_inv)) * (exp x - 1)
      _ = Is * (exp (v0 * vt_inv) * (exp x - 1)) := mul_assoc Is _ _
      _ = Is * (exp (v0 * vt_inv) * exp x - exp (v0 * vt_inv) * 1) := by rw [mul_sub]
      _ = Is * (exp (v * vt_inv) - exp (v0 * vt_inv)) := by
          rw [← h_add (v0 * vt_inv) x, h_arg, mul_one]
      _ = Is * ((exp (v * vt_inv) - 1) - (exp (v0 * vt_inv) - 1)) := by
          have hc : (exp (v * vt_inv) - 1) - (exp (v0 * vt_inv) - 1) =
              exp (v * vt_inv) - exp (v0 * vt_inv) := by
            calc (exp (v * vt_inv) - 1) - (exp (v0 * vt_inv) - 1)
              _ = ((exp (v * vt_inv) - 1) + 1) - exp (v0 * vt_inv) :=
                  m41_sub_sub_eq_add_sub (exp (v * vt_inv) - 1) (exp (v0 * vt_inv)) 1
              _ = exp (v * vt_inv) - exp (v0 * vt_inv) := by rw [sub_add_cancel]
          rw [hc]
      _ = Is * (exp (v * vt_inv) - 1) - Is * (exp (v0 * vt_inv) - 1) := mul_sub Is _ _
  rw [h_lhs, h_rhs] at hm
  exact hm

/-- **Theorem 41.10 (`emergent_shockley_pv_mpp_global_maximum`)**:
    **Shockley Solar-Cell Global Maximum Power Point Theorem**:
    For an illuminated Shockley photovoltaic cell (`0 < Is`, `0 < vt_inv`, `0 ≤ G_sh`,
    `BoltzmannExpLaw exp`, `exp (a + b) = exp a * exp b`, `1 + x ≤ exp x`), any bias `0 < v_mpp`
    satisfying the Shockley Incremental Conductance condition
    `pvLoadCurrent (shockleyCurrent Is vt_inv exp) G_sh I_ph v_mpp = v_mpp * (shockleyTangentConductance Is vt_inv exp v_mpp + G_sh)`
    achieves the **unique global maximum harvested solar power** across all `v : F`. -/
theorem emergent_shockley_pv_mpp_global_maximum
    {Is vt_inv G_sh I_ph v_mpp : F} {exp : F → F}
    (hIs : (0 : F) < Is) (hvt : (0 : F) < vt_inv) (hG : (0 : F) ≤ G_sh)
    (hexp : BoltzmannExpLaw exp)
    (h_add : ∀ a b : F, exp (a + b) = exp a * exp b)
    (h_tan : ∀ x : F, 1 + x ≤ exp x)
    (h_vmpp_pos : (0 : F) < v_mpp)
    (h_inc_cond :
      pvLoadCurrent (shockleyCurrent Is vt_inv exp) G_sh I_ph v_mpp =
        v_mpp * (shockleyTangentConductance Is vt_inv exp v_mpp + G_sh)) :
    (0 : F) < I_ph ∧
    (0 : F) < pvHarvestedPower (shockleyCurrent Is vt_inv exp) G_sh I_ph v_mpp ∧
    (∀ v : F,
      pvHarvestedPower (shockleyCurrent Is vt_inv exp) G_sh I_ph v ≤
        pvHarvestedPower (shockleyCurrent Is vt_inv exp) G_sh I_ph v_mpp) ∧
    (∀ v : F, v ≠ v_mpp →
      pvHarvestedPower (shockleyCurrent Is vt_inv exp) G_sh I_ph v <
        pvHarvestedPower (shockleyCurrent Is vt_inv exp) G_sh I_ph v_mpp) := by
  have hd : IsDriftDiffusionDiode (shockleyCurrent Is vt_inv exp) :=
    shockley_is_drift_diffusion_diode hIs hvt hexp
  have h_conv : ∀ v : F,
      (v - v_mpp) * shockleyTangentConductance Is vt_inv exp v_mpp ≤
        shockleyCurrent Is vt_inv exp v - shockleyCurrent Is vt_inv exp v_mpp :=
    emergent_shockley_supporting_tangent_inequality hIs vt_inv hexp.exp_zero h_add h_tan v_mpp
  have h_mpp :=
    emergent_pv_mpp_incremental_conductance_bound hd hG h_vmpp_pos h_conv h_inc_cond
  exact ⟨h_mpp.2.1, h_mpp.2.2.1, h_mpp.2.2.2.1, h_mpp.2.2.2.2⟩

/-- **Theorem 41.11 (`emergent_photonic_carnot_gouy_stodola_identity`)**:
    **Exact Optoelectronic Photonic Gouy-Stodola Exergy Identity**:
    For net absorption of `dN` photons of energy `E_ph` from a solar reservoir at `T_sun ≠ 0`
    into a photovoltaic cell at `T_cell ≠ 0`, delivering electrical work `(q_e * v) * dN` and
    rejecting cell heat `Q_cell = (E_ph - q_e * v) * dN + Q_nonrad`:
    1. `T_cell * dS_opt = (((T_sun - T_cell) / T_sun) * E_ph - q_e * v) * dN + Q_nonrad`,
    2. `(q_e * v) * dN + T_cell * dS_opt = (((T_sun - T_cell) / T_sun) * E_ph) * dN + Q_nonrad`. -/
theorem emergent_photonic_carnot_gouy_stodola_identity
    (E_ph q_e v dN Q_nonrad T_cell T_sun : F)
    (hTcell : T_cell ≠ 0) (hTsun : T_sun ≠ 0) :
    T_cell * pvOptoEntropyProd E_ph q_e v dN Q_nonrad T_cell T_sun =
      (((T_sun - T_cell) / T_sun) * E_ph - q_e * v) * dN + Q_nonrad ∧
    (q_e * v) * dN + T_cell * pvOptoEntropyProd E_ph q_e v dN Q_nonrad T_cell T_sun =
      (((T_sun - T_cell) / T_sun) * E_ph) * dN + Q_nonrad := by
  have h_sun_term :
      T_cell * ((E_ph * dN) / T_sun) = ((T_cell / T_sun) * E_ph) * dN := by
    rw [div_eq_mul_inv (E_ph * dN) T_sun, div_eq_mul_inv T_cell T_sun]
    calc T_cell * ((E_ph * dN) * inv T_sun)
      _ = T_cell * (inv T_sun * (E_ph * dN)) := by rw [mul_comm (E_ph * dN) (inv T_sun)]
      _ = (T_cell * inv T_sun) * (E_ph * dN) := (mul_assoc T_cell (inv T_sun) (E_ph * dN)).symm
      _ = ((T_cell * inv T_sun) * E_ph) * dN := (mul_assoc (T_cell * inv T_sun) E_ph dN).symm
  have h_carnot_eph :
      E_ph - (T_cell / T_sun) * E_ph = ((T_sun - T_cell) / T_sun) * E_ph := by
    calc E_ph - (T_cell / T_sun) * E_ph
      _ = 1 * E_ph - (T_cell / T_sun) * E_ph := by rw [one_mul]
      _ = (T_sun / T_sun) * E_ph - (T_cell / T_sun) * E_ph := by rw [m41_div_self hTsun]
      _ = (T_sun / T_sun - T_cell / T_sun) * E_ph := (sub_mul _ _ E_ph).symm
      _ = ((T_sun - T_cell) / T_sun) * E_ph := by rw [m41_sub_div]
  have h_id1 :
      T_cell * pvOptoEntropyProd E_ph q_e v dN Q_nonrad T_cell T_sun =
        (((T_sun - T_cell) / T_sun) * E_ph - q_e * v) * dN + Q_nonrad := by
    unfold pvOptoEntropyProd pvOptoCellHeat
    calc T_cell * (((E_ph - q_e * v) * dN + Q_nonrad) / T_cell - (E_ph * dN) / T_sun)
      _ = T_cell * (((E_ph - q_e * v) * dN + Q_nonrad) / T_cell) -
            T_cell * ((E_ph * dN) / T_sun) := mul_sub T_cell _ _
      _ = ((E_ph - q_e * v) * dN + Q_nonrad) - ((T_cell / T_sun) * E_ph) * dN := by
          rw [mul_div_cancel_left _ hTcell, h_sun_term]
      _ = (((E_ph - q_e * v) * dN) - ((T_cell / T_sun) * E_ph) * dN) + Q_nonrad := by
          rw [sub_eq_add_neg, add_assoc ((E_ph - q_e * v) * dN) Q_nonrad _,
              add_comm Q_nonrad _, ← add_assoc, ← sub_eq_add_neg]
      _ = ((E_ph - q_e * v) - (T_cell / T_sun) * E_ph) * dN + Q_nonrad := by
          rw [← sub_mul]
      _ = ((E_ph - (T_cell / T_sun) * E_ph) - q_e * v) * dN + Q_nonrad := by
          have hswap : (E_ph - q_e * v) - (T_cell / T_sun) * E_ph =
              (E_ph - (T_cell / T_sun) * E_ph) - q_e * v := by
            rw [sub_eq_add_neg E_ph (q_e * v), sub_eq_add_neg _ ((T_cell / T_sun) * E_ph),
                add_assoc, add_comm (-(q_e * v)) (-((T_cell / T_sun) * E_ph)),
                ← add_assoc, ← sub_eq_add_neg E_ph, ← sub_eq_add_neg]
          rw [hswap]
      _ = (((T_sun - T_cell) / T_sun) * E_ph - q_e * v) * dN + Q_nonrad := by
          rw [h_carnot_eph]
  have h_id2 :
      (q_e * v) * dN + T_cell * pvOptoEntropyProd E_ph q_e v dN Q_nonrad T_cell T_sun =
        (((T_sun - T_cell) / T_sun) * E_ph) * dN + Q_nonrad := by
    calc (q_e * v) * dN + T_cell * pvOptoEntropyProd E_ph q_e v dN Q_nonrad T_cell T_sun
      _ = (q_e * v) * dN + ((((T_sun - T_cell) / T_sun) * E_ph - q_e * v) * dN + Q_nonrad) := by
          rw [h_id1]
      _ = ((q_e * v) * dN + (((T_sun - T_cell) / T_sun) * E_ph - q_e * v) * dN) + Q_nonrad :=
          (add_assoc _ _ Q_nonrad).symm
      _ = ((q_e * v) + (((T_sun - T_cell) / T_sun) * E_ph - q_e * v)) * dN + Q_nonrad := by
          rw [← add_mul]
      _ = (((T_sun - T_cell) / T_sun) * E_ph) * dN + Q_nonrad := by
          rw [add_comm (q_e * v), sub_add_cancel]
  exact ⟨h_id1, h_id2⟩

/-- **Theorem 41.12 (`emergent_photonic_carnot_voc_bound`)**:
    **Shockley-Queisser / Ross-Landsberg Photonic Carnot Open-Circuit Voltage Bound**:
    In radiative optoelectronic exchange (`Q_nonrad = 0`, `0 < dN`) between a solar bath at
    `0 < T_sun` and a solar cell at `0 < T_cell` with photon energy `0 < E_ph` and elementary
    charge `0 < q_e`, Second-Law non-negativity `0 ≤ pvOptoEntropyProd E_ph q_e v dN 0 T_cell T_sun`
    forces:
    1. **Photonic Carnot Chemical-Potential Bound**:
       `q_e * v ≤ ((T_sun - T_cell) / T_sun) * E_ph`;
    2. **Strict Sub-Bandgap Thermal Deficit at Finite Cell Temperature (`0 < T_cell`)**:
       `((T_sun - T_cell) / T_sun) * E_ph < E_ph` and hence `q_e * v < E_ph`
       (explaining why open-circuit solar voltage can NEVER reach `E_ph / q_e` at `T_cell > 0`!);
    3. **Terminal Voltage Bounds**:
       `v ≤ (((T_sun - T_cell) / T_sun) * E_ph) / q_e` and `v < E_ph / q_e`;
    4. **Reversible Radiative Carnot Saturation Biconditional**:
       `pvOptoEntropyProd E_ph q_e v dN 0 T_cell T_sun = 0 ↔ q_e * v = ((T_sun - T_cell) / T_sun) * E_ph`. -/
theorem emergent_photonic_carnot_voc_bound
    {E_ph q_e v dN T_cell T_sun : F}
    (hEph : (0 : F) < E_ph) (hq : (0 : F) < q_e) (hdN : (0 : F) < dN)
    (hTcell : (0 : F) < T_cell) (hTsun : (0 : F) < T_sun)
    (h2nd : (0 : F) ≤ pvOptoEntropyProd E_ph q_e v dN 0 T_cell T_sun) :
    q_e * v ≤ ((T_sun - T_cell) / T_sun) * E_ph ∧
    ((T_sun - T_cell) / T_sun) * E_ph < E_ph ∧
    q_e * v < E_ph ∧
    v ≤ (((T_sun - T_cell) / T_sun) * E_ph) / q_e ∧
    v < E_ph / q_e ∧
    (pvOptoEntropyProd E_ph q_e v dN 0 T_cell T_sun = 0 ↔
      q_e * v = ((T_sun - T_cell) / T_sun) * E_ph) := by
  have h_gs :=
    (emergent_photonic_carnot_gouy_stodola_identity
      E_ph q_e v dN 0 T_cell T_sun (ne_of_gt hTcell) (ne_of_gt hTsun)).1
  rw [add_zero] at h_gs
  have h_TdS_nn : (0 : F) ≤ T_cell * pvOptoEntropyProd E_ph q_e v dN 0 T_cell T_sun :=
    mul_nonneg (le_of_lt hTcell) h2nd
  rw [h_gs] at h_TdS_nn
  have h_diff_nn : (0 : F) ≤ ((T_sun - T_cell) / T_sun) * E_ph - q_e * v :=
    m41_nonneg_of_mul_nonneg_right h_TdS_nn hdN
  have h_qv_le : q_e * v ≤ ((T_sun - T_cell) / T_sun) * E_ph :=
    hyst_sub_nonneg_iff.mp h_diff_nn
  have h_carnot_lt_one : (T_sun - T_cell) / T_sun < 1 := by
    apply (m41_div_lt_iff_lt_mul hTsun).mpr
    rw [one_mul, sub_eq_add_neg]
    have hn : -T_cell < 0 := m41_neg_lt_zero_of_pos hTcell
    have hlt := OrderedField.add_lt_add_left hn T_sun
    rw [add_zero] at hlt
    exact hlt
  have h_carnot_lt_eph : ((T_sun - T_cell) / T_sun) * E_ph < E_ph := by
    have hm := mul_lt_mul_of_pos_right h_carnot_lt_one hEph
    rw [one_mul] at hm
    exact hm
  have h_qv_lt_eph : q_e * v < E_ph := by
    cases (le_iff_lt_or_eq (q_e * v) (((T_sun - T_cell) / T_sun) * E_ph)).mp h_qv_le with
    | inl hlt => exact OrderedField.lt_trans hlt h_carnot_lt_eph
    | inr heq =>
      rw [heq]
      exact h_carnot_lt_eph
  have h_v_le : v ≤ (((T_sun - T_cell) / T_sun) * E_ph) / q_e := by
    apply (m41_le_div_iff_mul_le hq).mpr
    rw [mul_comm v q_e]
    exact h_qv_le
  have h_v_lt : v < E_ph / q_e := by
    have hm := mul_lt_mul_of_pos_left h_qv_lt_eph (inv_pos hq)
    rw [← mul_assoc, inv_mul_cancel (ne_of_gt hq), one_mul,
        mul_comm (inv q_e) E_ph, ← div_eq_mul_inv] at hm
    exact hm
  have h_sat_iff :
      pvOptoEntropyProd E_ph q_e v dN 0 T_cell T_sun = 0 ↔
        q_e * v = ((T_sun - T_cell) / T_sun) * E_ph := by
    constructor
    · intro hdS0
      rw [hdS0, mul_zero] at h_gs
      have h_prod0 : (((T_sun - T_cell) / T_sun) * E_ph - q_e * v) * dN = 0 * dN := by
        rw [zero_mul]
        exact h_gs.symm
      have h_sub0 : ((T_sun - T_cell) / T_sun) * E_ph - q_e * v = 0 :=
        eq_of_mul_right_cancel (ne_of_gt hdN) h_prod0
      exact (sub_eq_zero_iff.mp h_sub0).symm
    · intro h_eq
      have h_TdS0 : T_cell * pvOptoEntropyProd E_ph q_e v dN 0 T_cell T_sun = T_cell * 0 := by
        rw [h_gs, h_eq, sub_self, zero_mul, mul_zero]
      have h_comm : pvOptoEntropyProd E_ph q_e v dN 0 T_cell T_sun * T_cell = 0 * T_cell := by
        rw [mul_comm _ T_cell, h_TdS0, mul_zero, zero_mul]
      exact eq_of_mul_right_cancel (ne_of_gt hTcell) h_comm
  exact ⟨h_qv_le, h_carnot_lt_eph, h_qv_lt_eph, h_v_le, h_v_lt, h_sat_iff⟩

/-- **Theorem 41.13 (`emergent_photonic_nonradiative_eqe_power_efficiency_bound`)**:
    **Multi-Photon Radiative + Non-Radiative External Quantum Efficiency (EQE) Carnot Bound**:
    When a solar cell at `0 < T_cell` absorbs `dN_rad + dN_nonrad` total photons (`0 < dN_rad + dN_nonrad`,
    `0 < E_ph`) from the sun at `0 < T_sun`, where `dN_rad` photons drive external electrical work
    `(q_e * v) * dN_rad` (rejecting thermalization heat `(E_ph - q_e * v) * dN_rad` to `T_cell`)
    and `dN_nonrad` photons recombine non-radiatively inside the cell (dumping full photon energy
    `E_ph * dN_nonrad` as heat to `T_cell`):
    1. Exact First-Law Optoelectronic Energy Conservation:
       `(q_e * v) * dN_rad + ((E_ph - q_e * v) * dN_rad + E_ph * dN_nonrad) = E_ph * (dN_rad + dN_nonrad)`;
    2. Second-Law Total Solar Power-Conversion Efficiency Bound:
       `((q_e * v) * dN_rad) / (E_ph * (dN_rad + dN_nonrad)) ≤ (T_sun - T_cell) / T_sun`. -/
theorem emergent_photonic_nonradiative_eqe_power_efficiency_bound
    {E_ph q_e v dN_rad dN_nonrad T_cell T_sun : F}
    (hEph : (0 : F) < E_ph) (hNtot : (0 : F) < dN_rad + dN_nonrad)
    (hTcell : (0 : F) < T_cell) (hTsun : (0 : F) < T_sun)
    (h2nd :
      (0 : F) ≤
        ((E_ph - q_e * v) * dN_rad + E_ph * dN_nonrad) / T_cell -
        (E_ph * (dN_rad + dN_nonrad)) / T_sun) :
    (q_e * v) * dN_rad + ((E_ph - q_e * v) * dN_rad + E_ph * dN_nonrad) =
      E_ph * (dN_rad + dN_nonrad) ∧
    ((q_e * v) * dN_rad) / (E_ph * (dN_rad + dN_nonrad)) ≤ (T_sun - T_cell) / T_sun := by
  let Q_cell : F := (E_ph - q_e * v) * dN_rad + E_ph * dN_nonrad
  let Q_sun  : F := E_ph * (dN_rad + dN_nonrad)
  let W_elec : F := (q_e * v) * dN_rad
  have h1st : W_elec + Q_cell = Q_sun := by
    show (q_e * v) * dN_rad + ((E_ph - q_e * v) * dN_rad + E_ph * dN_nonrad) =
      E_ph * (dN_rad + dN_nonrad)
    calc (q_e * v) * dN_rad + ((E_ph - q_e * v) * dN_rad + E_ph * dN_nonrad)
      _ = ((q_e * v) * dN_rad + (E_ph - q_e * v) * dN_rad) + E_ph * dN_nonrad :=
          (add_assoc _ _ _).symm
      _ = ((q_e * v) + (E_ph - q_e * v)) * dN_rad + E_ph * dN_nonrad := by rw [← add_mul]
      _ = E_ph * dN_rad + E_ph * dN_nonrad := by
          rw [add_comm (q_e * v) (E_ph - q_e * v), sub_add_cancel]
      _ = E_ph * (dN_rad + dN_nonrad) := (mul_add E_ph dN_rad dN_nonrad).symm
  have hQsun_pos : (0 : F) < Q_sun := OrderedField.mul_pos hEph hNtot
  have hTcell_ne : T_cell ≠ 0 := ne_of_gt hTcell
  have hTsun_ne : T_sun ≠ 0 := ne_of_gt hTsun
  have h_TdS_nn : (0 : F) ≤ T_cell * (Q_cell / T_cell - Q_sun / T_sun) :=
    mul_nonneg (le_of_lt hTcell) h2nd
  have h_exergy_id :
      T_cell * (Q_cell / T_cell - Q_sun / T_sun) =
        ((T_sun - T_cell) / T_sun) * Q_sun - W_elec := by
    have hQcell_eq : Q_cell = Q_sun - W_elec := by
      calc Q_cell
        _ = (W_elec + Q_cell) - W_elec := by
            rw [add_comm W_elec Q_cell, add_sub_cancel]
        _ = Q_sun - W_elec := by rw [h1st]
    have h_sun_ratio : T_cell * (Q_sun / T_sun) = (T_cell / T_sun) * Q_sun := by
      rw [div_eq_mul_inv Q_sun T_sun, div_eq_mul_inv T_cell T_sun,
          mul_comm Q_sun (inv T_sun), ← mul_assoc T_cell (inv T_sun) Q_sun]
    have h_carnot_q : Q_sun - (T_cell / T_sun) * Q_sun = ((T_sun - T_cell) / T_sun) * Q_sun := by
      calc Q_sun - (T_cell / T_sun) * Q_sun
        _ = 1 * Q_sun - (T_cell / T_sun) * Q_sun := by rw [one_mul]
        _ = (T_sun / T_sun) * Q_sun - (T_cell / T_sun) * Q_sun := by rw [m41_div_self hTsun_ne]
        _ = (T_sun / T_sun - T_cell / T_sun) * Q_sun := (sub_mul _ _ Q_sun).symm
        _ = ((T_sun - T_cell) / T_sun) * Q_sun := by rw [m41_sub_div]
    calc T_cell * (Q_cell / T_cell - Q_sun / T_sun)
      _ = T_cell * (Q_cell / T_cell) - T_cell * (Q_sun / T_sun) := mul_sub T_cell _ _
      _ = (Q_sun - W_elec) - (T_cell / T_sun) * Q_sun := by
          rw [mul_div_cancel_left Q_cell hTcell_ne, h_sun_ratio, hQcell_eq]
      _ = (Q_sun - (T_cell / T_sun) * Q_sun) - W_elec := by
          rw [sub_eq_add_neg Q_sun W_elec, sub_eq_add_neg _ ((T_cell / T_sun) * Q_sun),
              add_assoc, add_comm (-W_elec) (-((T_cell / T_sun) * Q_sun)),
              ← add_assoc, ← sub_eq_add_neg Q_sun, ← sub_eq_add_neg]
      _ = ((T_sun - T_cell) / T_sun) * Q_sun - W_elec := by rw [h_carnot_q]
  rw [h_exergy_id] at h_TdS_nn
  have hW_le : W_elec ≤ ((T_sun - T_cell) / T_sun) * Q_sun :=
    hyst_sub_nonneg_iff.mp h_TdS_nn
  have h_eff : W_elec / Q_sun ≤ (T_sun - T_cell) / T_sun := by
    have hm := m41_mul_le_mul_of_nonneg_right hW_le (le_of_lt (inv_pos hQsun_pos))
    rw [← div_eq_mul_inv W_elec Q_sun, mul_assoc, mul_inv_cancel (ne_of_gt hQsun_pos), mul_one] at hm
    exact hm
  exact ⟨h1st, h_eff⟩

/-- **Theorem 41.14 (`emergent_electroluminescent_led_cooling_carnot_bound`)**:
    **Dual Weinstein-Berdahl Electroluminescent LED Optical-Refrigeration Carnot Theorem**:
    For a forward-biased electroluminescent LED at cold lattice temperature `0 < T_cell` emitting
    `0 < dN_emit` net photons of energy `E_ph` absorbed by a warmer ambient radiation bath at
    `T_hot` (`T_cell < T_hot`), consuming electrical input work `W_elec` and extracting net Peltier
    optical-refrigeration heat `Q_cool = E_ph * dN_emit - W_elec` from the `T_cell` lattice:
    1. Exact LED Exergy Identity:
       `T_cell * ((E_ph * dN_emit) / T_hot - Q_cool / T_cell) = W_elec - ((T_hot - T_cell) / T_hot) * (E_ph * dN_emit)`;
    2. Second-Law Sub-Bandgap Bias Floor:
       `((T_hot - T_cell) / T_hot) * (E_ph * dN_emit) ≤ W_elec`
       (so for unit quantum efficiency `W_elec = (q_e * v) * dN_emit`, `((T_hot - T_cell) / T_hot) * E_ph ≤ q_e * v`);
    3. Carnot Optical-Refrigeration COP Bound:
       `Q_cool * (T_hot - T_cell) ≤ W_elec * T_cell`. -/
theorem emergent_electroluminescent_led_cooling_carnot_bound
    {E_ph dN_emit W_elec T_cell T_hot : F}
    (hdN : (0 : F) < dN_emit)
    (hTcell : (0 : F) < T_cell) (hThot_gt : T_cell < T_hot)
    (h2nd : (0 : F) ≤ (E_ph * dN_emit) / T_hot - (E_ph * dN_emit - W_elec) / T_cell) :
    T_cell * ((E_ph * dN_emit) / T_hot - (E_ph * dN_emit - W_elec) / T_cell) =
      W_elec - ((T_hot - T_cell) / T_hot) * (E_ph * dN_emit) ∧
    ((T_hot - T_cell) / T_hot) * (E_ph * dN_emit) ≤ W_elec ∧
    (∀ q_e v : F, W_elec = (q_e * v) * dN_emit → ((T_hot - T_cell) / T_hot) * E_ph ≤ q_e * v) ∧
    (E_ph * dN_emit - W_elec) * (T_hot - T_cell) ≤ W_elec * T_cell := by
  have hThot : (0 : F) < T_hot := OrderedField.lt_trans hTcell hThot_gt
  have hTcell_ne : T_cell ≠ 0 := ne_of_gt hTcell
  have hThot_ne : T_hot ≠ 0 := ne_of_gt hThot
  have h_hot_term :
      T_cell * ((E_ph * dN_emit) / T_hot) = (T_cell / T_hot) * (E_ph * dN_emit) := by
    rw [div_eq_mul_inv (E_ph * dN_emit) T_hot, div_eq_mul_inv T_cell T_hot,
        mul_comm (E_ph * dN_emit) (inv T_hot), ← mul_assoc T_cell (inv T_hot) (E_ph * dN_emit)]
  have h_carnot_q :
      (E_ph * dN_emit) - (T_cell / T_hot) * (E_ph * dN_emit) =
        ((T_hot - T_cell) / T_hot) * (E_ph * dN_emit) := by
    calc (E_ph * dN_emit) - (T_cell / T_hot) * (E_ph * dN_emit)
      _ = 1 * (E_ph * dN_emit) - (T_cell / T_hot) * (E_ph * dN_emit) := by rw [one_mul]
      _ = (T_hot / T_hot) * (E_ph * dN_emit) - (T_cell / T_hot) * (E_ph * dN_emit) := by
          rw [m41_div_self hThot_ne]
      _ = (T_hot / T_hot - T_cell / T_hot) * (E_ph * dN_emit) := (sub_mul _ _ _).symm
      _ = ((T_hot - T_cell) / T_hot) * (E_ph * dN_emit) := by rw [m41_sub_div]
  have h_id :
      T_cell * ((E_ph * dN_emit) / T_hot - ((E_ph * dN_emit) - W_elec) / T_cell) =
        W_elec - ((T_hot - T_cell) / T_hot) * (E_ph * dN_emit) := by
    calc T_cell * ((E_ph * dN_emit) / T_hot - ((E_ph * dN_emit) - W_elec) / T_cell)
      _ = T_cell * ((E_ph * dN_emit) / T_hot) -
            T_cell * (((E_ph * dN_emit) - W_elec) / T_cell) := mul_sub T_cell _ _
      _ = (T_cell / T_hot) * (E_ph * dN_emit) - ((E_ph * dN_emit) - W_elec) := by
          rw [h_hot_term, mul_div_cancel_left ((E_ph * dN_emit) - W_elec) hTcell_ne]
      _ = ((T_cell / T_hot) * (E_ph * dN_emit) + W_elec) - (E_ph * dN_emit) :=
          m41_sub_sub_eq_add_sub _ _ _
      _ = W_elec - ((E_ph * dN_emit) - (T_cell / T_hot) * (E_ph * dN_emit)) := by
          rw [add_comm ((T_cell / T_hot) * (E_ph * dN_emit)) W_elec,
              sub_eq_add_neg (W_elec + (T_cell / T_hot) * (E_ph * dN_emit)) (E_ph * dN_emit),
              add_assoc,
              ← sub_eq_add_neg ((T_cell / T_hot) * (E_ph * dN_emit)) (E_ph * dN_emit),
              ← neg_sub (E_ph * dN_emit) ((T_cell / T_hot) * (E_ph * dN_emit)),
              ← sub_eq_add_neg]
      _ = W_elec - ((T_hot - T_cell) / T_hot) * (E_ph * dN_emit) := by rw [h_carnot_q]
  have h_TdS_nn :
      (0 : F) ≤ T_cell * ((E_ph * dN_emit) / T_hot - ((E_ph * dN_emit) - W_elec) / T_cell) :=
    mul_nonneg (le_of_lt hTcell) h2nd
  rw [h_id] at h_TdS_nn
  have hW_ge : ((T_hot - T_cell) / T_hot) * (E_ph * dN_emit) ≤ W_elec :=
    hyst_sub_nonneg_iff.mp h_TdS_nn
  have h_bias :
      ∀ q_e v : F, W_elec = (q_e * v) * dN_emit → ((T_hot - T_cell) / T_hot) * E_ph ≤ q_e * v := by
    intro q_e v hW_eq
    apply hyst_sub_nonneg_iff.mp
    apply m41_nonneg_of_mul_nonneg_right (b := dN_emit) _ hdN
    rw [sub_mul, ← hW_eq, mul_assoc ((T_hot - T_cell) / T_hot) E_ph dN_emit]
    exact h_TdS_nn
  have h_cop : ((E_ph * dN_emit) - W_elec) * (T_hot - T_cell) ≤ W_elec * T_cell := by
    have hm := m41_mul_le_mul_of_nonneg_left hW_ge (le_of_lt hThot)
    have h_lhs_simp :
        T_hot * (((T_hot - T_cell) / T_hot) * (E_ph * dN_emit)) =
          (T_hot - T_cell) * (E_ph * dN_emit) := by
      rw [← mul_assoc, mul_div_cancel_left (T_hot - T_cell) hThot_ne]
    rw [h_lhs_simp] at hm
    apply hyst_sub_nonneg_iff.mp
    have h_cop_id :
        W_elec * T_cell - ((E_ph * dN_emit) - W_elec) * (T_hot - T_cell) =
          T_hot * W_elec - (T_hot - T_cell) * (E_ph * dN_emit) := by
      calc W_elec * T_cell - ((E_ph * dN_emit) - W_elec) * (T_hot - T_cell)
        _ = W_elec * T_cell -
              ((E_ph * dN_emit) * (T_hot - T_cell) - W_elec * (T_hot - T_cell)) := by
            rw [sub_mul (E_ph * dN_emit) W_elec (T_hot - T_cell)]
        _ = (W_elec * T_cell + W_elec * (T_hot - T_cell)) -
              (E_ph * dN_emit) * (T_hot - T_cell) :=
            m41_sub_sub_eq_add_sub _ _ _
        _ = W_elec * (T_cell + (T_hot - T_cell)) -
              (E_ph * dN_emit) * (T_hot - T_cell) := by
            rw [← mul_add W_elec T_cell (T_hot - T_cell)]
        _ = W_elec * T_hot - (E_ph * dN_emit) * (T_hot - T_cell) := by
            rw [add_comm T_cell (T_hot - T_cell), sub_add_cancel]
        _ = T_hot * W_elec - (T_hot - T_cell) * (E_ph * dN_emit) := by
            rw [mul_comm W_elec T_hot, mul_comm (E_ph * dN_emit) (T_hot - T_cell)]
    rw [h_cop_id]
    exact hyst_sub_nonneg_iff.mpr hm
  exact ⟨h_id, hW_ge, h_bias, h_cop⟩

end OptoelectronicPhotovoltaicAndCarnotModule
