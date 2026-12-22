/-! ## Module 56: Time-Domain Zobel–Boucherot Constant-Resistance Diplexer & Negative-Resistance Constant-Power-Load (`CPL`) DC Bus Stabilizer -/

section ConstantInputImpedanceNegativeResistanceStabilizerModule

variable {F : Type u} [OrderedField F]

/-! ### Algebraic & Order Helpers over `OrderedField F` (Constructive, Zero `Classical.choice`) -/

private theorem m56_eq_of_mul_left_cancel {k a b : F} (hk : k ≠ 0) (h : k * a = k * b) : a = b := by
  apply eq_of_mul_right_cancel hk
  rw [mul_comm a k, h, mul_comm k b]

private theorem m56_two_mul (x : F) : 2 * x = x + x := by
  show (1 + 1) * x = x + x
  rw [add_mul, one_mul]

private theorem m56_mul_two (x : F) : x * 2 = x + x := by
  rw [mul_comm, m56_two_mul]

theorem m56_eq_sub_of_eq_add_right {v a b : F} (h : v = a + b) : a = v - b := by
  rw [h, add_sub_cancel]

theorem m56_eq_sub_of_eq_add_left {v a b : F} (h : v = a + b) : b = v - a := by
  rw [h, add_comm a b, add_sub_cancel]

theorem m56_add_eq_mul_two_of_mid_eq {a b c : F} (h : (a + b) / 2 = c) : a + b = c * 2 := by
  rw [← h, div_mul_cancel _ two_ne_zero]

private theorem m56_neg_lt_zero_of_pos {x : F} (hx : (0 : F) < x) : -x < 0 := by
  have h := OrderedField.add_lt_add_left hx (-x)
  rw [add_zero, neg_add_cancel] at h
  exact h

private theorem m56_sub_sub_sub_cancel_right (a b c : F) : (a - c) - (b - c) = a - b := by
  calc (a - c) - (b - c)
    _ = (a - c) + (c - b) := by rw [sub_eq_add_neg (a - c) (b - c), neg_sub]
    _ = a - b := sub_add_sub_cancel a c b

private theorem m56_sub_sub_comm (a b c d : F) : (a - b) - (c - d) = (a - c) - (b - d) := by
  calc (a - b) - (c - d)
    _ = (a - b) + (d - c) := by rw [sub_eq_add_neg (a - b) (c - d), neg_sub]
    _ = (a + d) - (b + c) := sub_add_sub_comm a b d c
    _ = (a + d) - (c + b) := by rw [add_comm b c]
    _ = (a - c) + (d - b) := (sub_add_sub_comm a c d b).symm
    _ = (a - c) - (b - d) := by rw [← neg_sub b d, ← sub_eq_add_neg (a - c) (b - d)]

private theorem m56_add_sub_add_cancel_right (a b c : F) : (a + c) - (b + c) = a - b := by
  calc (a + c) - (b + c)
    _ = (a + c) + ((-b) + (-c)) := by rw [sub_eq_add_neg, neg_add]
    _ = (a + (-b)) + (c + (-c)) := add_add_add_comm a c (-b) (-c)
    _ = a - b := by rw [add_neg_cancel, add_zero, ← sub_eq_add_neg]

theorem m56_bus_kcl_rearrange (IL RP RD I_dc CP : F) :
    (IL + (-RP)) - (RD + (I_dc - CP)) = (((IL - I_dc) - RP) - RD) + CP := by
  calc (IL + (-RP)) - (RD + (I_dc - CP))
    _ = (IL + (-RP)) + ((-RD) + (CP - I_dc)) := by
        rw [sub_eq_add_neg (IL + (-RP)) _, neg_add RD (I_dc - CP), neg_sub I_dc CP]
    _ = (IL + (CP - I_dc)) + ((-RP) + (-RD)) := by
        rw [add_comm (-RD) (CP - I_dc), add_add_add_comm IL (-RP) (CP - I_dc) (-RD)]
    _ = ((CP + (IL - I_dc)) + (-RP)) + (-RD) := by
        rw [sub_eq_add_neg CP I_dc, ← add_assoc IL CP (-I_dc), add_comm IL CP,
            add_assoc CP IL (-I_dc), ← sub_eq_add_neg IL I_dc,
            ← add_assoc (CP + (IL - I_dc)) (-RP) (-RD)]
    _ = (((IL - I_dc) - RP) - RD) + CP := by
        rw [add_comm CP (IL - I_dc), add_assoc (IL - I_dc) CP (-RP),
            add_comm CP (-RP), ← add_assoc (IL - I_dc) (-RP) CP,
            ← sub_eq_add_neg (IL - I_dc) RP,
            add_assoc ((IL - I_dc) - RP) CP (-RD), add_comm CP (-RD),
            ← add_assoc ((IL - I_dc) - RP) (-RD) CP,
            ← sub_eq_add_neg ((IL - I_dc) - RP) RD]

theorem m56_half_sq_nonneg {M : F} (hM : (0 : F) ≤ M) (x : F) : (0 : F) ≤ (M * sq x) / 2 := by
  rw [div_eq_mul_inv]
  exact mul_nonneg (mul_nonneg hM (sq_nonneg x)) (le_of_lt (inv_pos two_pos))

private theorem m56_mul_le_mul_of_nonneg_left {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) :
    c * a ≤ c * b := by
  apply hyst_sub_nonneg_iff.mp
  rw [← mul_sub]
  exact mul_nonneg hc (hyst_sub_nonneg_iff.mpr hab)

private theorem m56_mul_le_mul_of_nonneg_right {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) :
    a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact m56_mul_le_mul_of_nonneg_left hab hc

theorem m56_inv_le_inv_of_pos {a b : F} (ha : (0 : F) < a) (hab : a ≤ b) :
    inv b ≤ inv a := by
  have hb : (0 : F) < b := by
    cases (le_iff_lt_or_eq a b).mp hab with
    | inl hlt => exact OrderedField.lt_trans ha hlt
    | inr heq =>
      rw [← heq]
      exact ha
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have hb_ne : b ≠ 0 := ne_of_gt hb
  have hprod_pos : (0 : F) < inv a * inv b :=
    OrderedField.mul_pos (inv_pos ha) (inv_pos hb)
  have hdiff_nn : (0 : F) ≤ (b - a) * (inv a * inv b) :=
    mul_nonneg (hyst_sub_nonneg_iff.mpr hab) (le_of_lt hprod_pos)
  have hid : (b - a) * (inv a * inv b) = inv a - inv b := by
    calc (b - a) * (inv a * inv b)
      _ = b * (inv a * inv b) - a * (inv a * inv b) := sub_mul b a (inv a * inv b)
      _ = inv a * (b * inv b) - (a * inv a) * inv b := by
          rw [mul_comm (inv a) (inv b), ← mul_assoc b (inv b) (inv a), mul_comm (b * inv b) (inv a),
              mul_comm (inv b) (inv a), ← mul_assoc a (inv a) (inv b)]
      _ = inv a - inv b := by
          rw [mul_inv_cancel hb_ne, mul_one, mul_inv_cancel ha_ne, one_mul]
  rw [hid] at hdiff_nn
  exact hyst_sub_nonneg_iff.mp hdiff_nn

private theorem m56_div_le_div_of_pos_left {p a b : F}
    (hp : (0 : F) ≤ p) (ha : (0 : F) < a) (hab : a ≤ b) :
    p / b ≤ p / a := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact m56_mul_le_mul_of_nonneg_left (m56_inv_le_inv_of_pos ha hab) hp

private theorem m56_sq_le_sq_of_nonneg_le {a b : F} (ha : (0 : F) ≤ a) (hab : a ≤ b) :
    sq a ≤ sq b := by
  unfold sq
  have hb : (0 : F) ≤ b := hyst_le_trans ha hab
  have h1 : a * a ≤ a * b := m56_mul_le_mul_of_nonneg_left hab ha
  have h2 : a * b ≤ b * b := m56_mul_le_mul_of_nonneg_right hab hb
  exact hyst_le_trans h1 h2

private theorem m56_eq_zero_of_add_nonneg_eq_zero {a b : F}
    (ha : (0 : F) ≤ a) (hb : (0 : F) ≤ b) (hab : a + b = 0) :
    a = 0 ∧ b = 0 := by
  cases (le_iff_lt_or_eq 0 a).mp ha with
  | inl ha_pos =>
    have hsum_pos : (0 : F) < a + b := add_pos_of_pos_of_nonneg ha_pos hb
    rw [hab] at hsum_pos
    exact False.elim (OrderedField.lt_irrefl 0 hsum_pos)
  | inr ha0 =>
    have ha_eq : a = 0 := ha0.symm
    have hb_eq : b = 0 := by
      rw [ha_eq, zero_add] at hab
      exact hab
    exact ⟨ha_eq, hb_eq⟩

private theorem m56_eq_zero_of_sq_eq_zero {x : F} (h : sq x = 0) : x = 0 := by
  cases OrderedField.lt_trichotomy x 0 with
  | inl hlt =>
    have hne : x ≠ 0 := fun hx => OrderedField.lt_irrefl 0 (hx ▸ hlt)
    have hpos : (0 : F) < sq x := sq_pos_of_ne_zero hne
    rw [h] at hpos
    exact False.elim (OrderedField.lt_irrefl 0 hpos)
  | inr hrest =>
    cases hrest with
    | inl heq => exact heq
    | inr hgt =>
      have hpos : (0 : F) < sq x := sq_pos_of_ne_zero (ne_of_gt hgt)
      rw [h] at hpos
      exact False.elim (OrderedField.lt_irrefl 0 hpos)

private theorem m56_eq_zero_of_mul_pos_left {c x : F} (hc : (0 : F) < c) (h : c * x = 0) : x = 0 := by
  apply m56_eq_of_mul_left_cancel (ne_of_gt hc)
  rw [h, mul_zero]

/-! ### Part 1: Negative Incremental Conductance & Undamped `LC` Bus Instability of Constant-Power Loads -/

/-- Exact large-signal chord conductance magnitude `G_chord = P_0 / (v1 * v2)` of an ideal
    tightly regulated Constant-Power Load (`v * i = P_0`). -/
def m56_cplChordConductance (P_0 v1 v2 : F) : F :=
  P_0 / (v1 * v2)

/-- **Theorem 56.1 (`invented_cpl_chord_negative_conductance`)**:
    From the exact non-Taylor hyperbolic constant-power law `v1 * i1 = P_0` and `v2 * i2 = P_0`
    (`0 < P_0, 0 < v1, 0 < v2`) ALONE:
    1. The exact large-signal chord current increment obeys
       `i2 - i1 = -(P_0 / (v1 * v2)) * (v2 - v1)`,
    2. The incremental chord conductance `-(P_0 / (v1 * v2))` is strictly negative (`< 0`),
    3. The incremental port power `(v2 - v1) * (i2 - i1)` equals
       `-(P_0 / (v1 * v2)) * sq (v2 - v1)` and is **strictly negative (`< 0`)** for every `v2 ≠ v1`
       (active incremental energy injection into any bus perturbation). -/
theorem invented_cpl_chord_negative_conductance
    {P_0 v1 v2 i1 i2 : F}
    (hP : (0 : F) < P_0) (hv1 : (0 : F) < v1) (hv2 : (0 : F) < v2)
    (hcpl1 : v1 * i1 = P_0) (hcpl2 : v2 * i2 = P_0) :
    i2 - i1 = (-(m56_cplChordConductance P_0 v1 v2)) * (v2 - v1) ∧
    -(m56_cplChordConductance P_0 v1 v2) < 0 ∧
    (v2 - v1) * (i2 - i1) = (-(m56_cplChordConductance P_0 v1 v2)) * sq (v2 - v1) ∧
    (v2 ≠ v1 → (v2 - v1) * (i2 - i1) < 0) := by
  have hv12_pos : (0 : F) < v1 * v2 := OrderedField.mul_pos hv1 hv2
  have hv12_ne : v1 * v2 ≠ 0 := ne_of_gt hv12_pos
  have hG_pos : (0 : F) < m56_cplChordConductance P_0 v1 v2 := by
    unfold m56_cplChordConductance
    exact div_pos hP hv12_pos
  have h_chord : i2 - i1 = (-(m56_cplChordConductance P_0 v1 v2)) * (v2 - v1) := by
    apply m56_eq_of_mul_left_cancel hv12_ne
    have h_lhs : (v1 * v2) * (i2 - i1) = -(P_0 * (v2 - v1)) := by
      calc (v1 * v2) * (i2 - i1)
        _ = (v1 * v2) * i2 - (v1 * v2) * i1 := mul_sub (v1 * v2) i2 i1
        _ = v1 * (v2 * i2) - v2 * (v1 * i1) := by
            rw [mul_assoc v1 v2 i2, mul_comm v1 v2, mul_assoc v2 v1 i1]
        _ = v1 * P_0 - v2 * P_0 := by rw [hcpl2, hcpl1]
        _ = P_0 * v1 - P_0 * v2 := by rw [mul_comm v1 P_0, mul_comm v2 P_0]
        _ = -(P_0 * v2 - P_0 * v1) := (neg_sub (P_0 * v2) (P_0 * v1)).symm
        _ = -(P_0 * (v2 - v1)) := by rw [mul_sub]
    have h_rhs :
        (v1 * v2) * ((-(m56_cplChordConductance P_0 v1 v2)) * (v2 - v1)) =
          -(P_0 * (v2 - v1)) := by
      unfold m56_cplChordConductance
      calc (v1 * v2) * ((-(P_0 / (v1 * v2))) * (v2 - v1))
        _ = (v1 * v2) * (-((P_0 / (v1 * v2)) * (v2 - v1))) := by rw [neg_mul]
        _ = -((v1 * v2) * ((P_0 / (v1 * v2)) * (v2 - v1))) := mul_neg _ _
        _ = -(((v1 * v2) * (P_0 / (v1 * v2))) * (v2 - v1)) := by
            rw [← mul_assoc (v1 * v2) (P_0 / (v1 * v2)) (v2 - v1)]
        _ = -(P_0 * (v2 - v1)) := by rw [mul_div_cancel_left P_0 hv12_ne]
    exact h_lhs.trans h_rhs.symm
  have h_pow :
      (v2 - v1) * (i2 - i1) = (-(m56_cplChordConductance P_0 v1 v2)) * sq (v2 - v1) := by
    rw [h_chord, mul_comm (v2 - v1) _, mul_assoc]
    rfl
  refine ⟨h_chord, m56_neg_lt_zero_of_pos hG_pos, h_pow, ?_⟩
  intro hne
  rw [h_pow, neg_mul]
  have hdv_ne : v2 - v1 ≠ 0 := fun h0 => hne (sub_eq_zero_iff.mp h0)
  exact m56_neg_lt_zero_of_pos (OrderedField.mul_pos hG_pos (sq_pos_of_ne_zero hdv_ne))

/-- Incremental electromagnetic energy stored in a bus `LC` filter (`L_f`, `C_bus`):
    `E_LC(δi, δv) = (L_f · δi²) / 2 + (C_bus · δv²) / 2`. -/
def m56_lcIncrementalEnergy (L_f C_bus di dv : F) : F :=
  (L_f * sq di) / 2 + (C_bus * sq dv) / 2

/-- Implicit-midpoint step of an undamped lossless `LC` bus filter (`L_f`, `C_bus`) coupled
    to an incremental load current perturbation `di_load_mid`. -/
structure m56_UndampedLCCPLStep (L_f C_bus dt : F) where
  di0 : F
  di1 : F
  dv0 : F
  dv1 : F
  di_load_mid : F
  h_ind : L_f * (di1 - di0) = -(dt * ((dv1 + dv0) / 2))
  h_cap : C_bus * (dv1 - dv0) = dt * ((di1 + di0) / 2 - di_load_mid)

/-- **Theorem 56.2 (`invented_undamped_lc_cpl_energy_growth`)**:
    Connecting a negative incremental conductance `-G_cpl < 0` (`di_load_mid = -(G_cpl * δv_mid)`,
    `0 < G_cpl`) across an undamped lossless `LC` bus filter injects positive incremental energy
    `ΔE_LC = dt * (G_cpl * sq δv_mid)` into the reactive tank, causing `E_LC` to **strictly grow**
    (`0 < ΔE_LC`) on every step with non-zero midpoint bus perturbation `δv_mid ≠ 0`. -/
theorem invented_undamped_lc_cpl_energy_growth
    {L_f C_bus dt G_cpl : F}
    (hdt : (0 : F) < dt) (hGcpl : (0 : F) < G_cpl)
    (st : m56_UndampedLCCPLStep L_f C_bus dt)
    (h_neg_cond : st.di_load_mid = -(G_cpl * ((st.dv1 + st.dv0) / 2))) :
    m56_lcIncrementalEnergy L_f C_bus st.di1 st.dv1 -
      m56_lcIncrementalEnergy L_f C_bus st.di0 st.dv0 =
        dt * (G_cpl * sq ((st.dv1 + st.dv0) / 2)) ∧
    (((st.dv1 + st.dv0) / 2) ≠ 0 →
      m56_lcIncrementalEnergy L_f C_bus st.di0 st.dv0 <
        m56_lcIncrementalEnergy L_f C_bus st.di1 st.dv1) := by
  let di_m : F := (st.di1 + st.di0) / 2
  let dv_m : F := (st.dv1 + st.dv0) / 2
  have h_diff :
      m56_lcIncrementalEnergy L_f C_bus st.di1 st.dv1 -
        m56_lcIncrementalEnergy L_f C_bus st.di0 st.dv0 =
          dt * (G_cpl * sq dv_m) := by
    unfold m56_lcIncrementalEnergy
    rw [← sub_add_sub_comm, midpoint_quadratic_diff L_f st.di1 st.di0,
        midpoint_quadratic_diff C_bus st.dv1 st.dv0]
    change (L_f * (st.di1 - st.di0)) * di_m + (C_bus * (st.dv1 - st.dv0)) * dv_m =
      dt * (G_cpl * sq dv_m)
    rw [st.h_ind, st.h_cap, h_neg_cond]
    change (-(dt * dv_m)) * di_m + (dt * (di_m - (-(G_cpl * dv_m)))) * dv_m =
      dt * (G_cpl * sq dv_m)
    rw [sub_eq_add_neg di_m (-(G_cpl * dv_m)), neg_neg]
    calc (-(dt * dv_m)) * di_m + (dt * (di_m + G_cpl * dv_m)) * dv_m
      _ = -(dt * (dv_m * di_m)) + (dt * (di_m * dv_m) + dt * ((G_cpl * dv_m) * dv_m)) := by
          rw [neg_mul, mul_assoc dt dv_m di_m, mul_add dt di_m (G_cpl * dv_m),
              add_mul, mul_assoc dt di_m dv_m, mul_assoc dt (G_cpl * dv_m) dv_m]
      _ = (-(dt * (dv_m * di_m)) + dt * (dv_m * di_m)) + dt * (G_cpl * sq dv_m) := by
          unfold sq
          rw [mul_comm di_m dv_m, mul_assoc G_cpl dv_m dv_m,
              ← add_assoc (-(dt * (dv_m * di_m))) (dt * (dv_m * di_m)) _]
      _ = dt * (G_cpl * sq dv_m) := by rw [neg_add_cancel, zero_add]
  refine ⟨h_diff, ?_⟩
  intro hdv_ne
  apply lt_of_sub_pos
  rw [h_diff]
  exact OrderedField.mul_pos hdt (OrderedField.mul_pos hGcpl (sq_pos_of_ne_zero hdv_ne))

/-- **Theorem 56.3 (`invented_undamped_lc_nonlinear_cpl_destabilization`)**:
    Exact non-Taylor large-signal destabilization theorem for a physical undamped `LC` filter
    (`L_f * (i_Lf1 - i_Lf0) = dt * (V_in - v_bus_mid)`,
     `C_bus * (v_bus1 - v_bus0) = dt * (i_Lf_mid - i_CPL_mid)`) feeding an exact nonlinear
    Constant-Power Load (`v_bus_mid * i_CPL_mid = P_0`, DC equilibrium `V_in * I_dc = P_0`):
    for every positive bus midpoint voltage `0 < v_bus_mid` with `v_bus_mid ≠ V_in`, the
    incremental stored `LC` energy around `(I_dc, V_in)` **strictly grows**:
    `ΔE_LC = dt * ((P_0 / (V_in * v_bus_mid)) * sq (v_bus_mid - V_in)) > 0`. -/
theorem invented_undamped_lc_nonlinear_cpl_destabilization
    {L_f C_bus dt V_in P_0 I_dc i_Lf0 i_Lf1 v_bus0 v_bus1 i_CPL_mid : F}
    (hdt : (0 : F) < dt) (hP : (0 : F) < P_0) (hVin : (0 : F) < V_in)
    (hv_pos : (0 : F) < (v_bus1 + v_bus0) / 2)
    (h_dc : V_in * I_dc = P_0)
    (h_cpl : ((v_bus1 + v_bus0) / 2) * i_CPL_mid = P_0)
    (h_ind : L_f * (i_Lf1 - i_Lf0) = dt * (V_in - (v_bus1 + v_bus0) / 2))
    (h_cap : C_bus * (v_bus1 - v_bus0) = dt * ((i_Lf1 + i_Lf0) / 2 - i_CPL_mid)) :
    m56_lcIncrementalEnergy L_f C_bus (i_Lf1 - I_dc) (v_bus1 - V_in) -
      m56_lcIncrementalEnergy L_f C_bus (i_Lf0 - I_dc) (v_bus0 - V_in) =
        dt * ((m56_cplChordConductance P_0 V_in ((v_bus1 + v_bus0) / 2)) *
          sq (((v_bus1 + v_bus0) / 2) - V_in)) ∧
    (((v_bus1 + v_bus0) / 2) ≠ V_in →
      m56_lcIncrementalEnergy L_f C_bus (i_Lf0 - I_dc) (v_bus0 - V_in) <
        m56_lcIncrementalEnergy L_f C_bus (i_Lf1 - I_dc) (v_bus1 - V_in)) := by
  let v_mid : F := (v_bus1 + v_bus0) / 2
  have h_dv_mid : ((v_bus1 - V_in) + (v_bus0 - V_in)) / 2 = v_mid - V_in := by
    apply eq_of_mul_right_cancel two_ne_zero
    rw [div_mul_cancel _ two_ne_zero, sub_mul, div_mul_cancel _ two_ne_zero,
        m56_mul_two V_in, sub_add_sub_comm]
  have h_di_mid : ((i_Lf1 - I_dc) + (i_Lf0 - I_dc)) / 2 = (i_Lf1 + i_Lf0) / 2 - I_dc := by
    apply eq_of_mul_right_cancel two_ne_zero
    rw [div_mul_cancel _ two_ne_zero, sub_mul, div_mul_cancel _ two_ne_zero,
        m56_mul_two I_dc, sub_add_sub_comm]
  have h_ind_inc :
      L_f * ((i_Lf1 - I_dc) - (i_Lf0 - I_dc)) = -(dt * (((v_bus1 - V_in) + (v_bus0 - V_in)) / 2)) := by
    rw [m56_sub_sub_sub_cancel_right i_Lf1 i_Lf0 I_dc, h_ind, h_dv_mid,
        ← mul_neg dt (v_mid - V_in), neg_sub]
  have h_cap_inc :
      C_bus * ((v_bus1 - V_in) - (v_bus0 - V_in)) =
        dt * ((((i_Lf1 - I_dc) + (i_Lf0 - I_dc)) / 2) - (i_CPL_mid - I_dc)) := by
    rw [m56_sub_sub_sub_cancel_right v_bus1 v_bus0 V_in, h_cap, h_di_mid]
    have h_curr :
        ((i_Lf1 + i_Lf0) / 2 - I_dc) - (i_CPL_mid - I_dc) = (i_Lf1 + i_Lf0) / 2 - i_CPL_mid :=
      m56_sub_sub_sub_cancel_right ((i_Lf1 + i_Lf0) / 2) i_CPL_mid I_dc
    rw [h_curr]
  have h_cpl_chord :=
    invented_cpl_chord_negative_conductance hP hVin hv_pos h_dc h_cpl
  have h_neg_cond :
      i_CPL_mid - I_dc =
        -((m56_cplChordConductance P_0 V_in v_mid) * (((v_bus1 - V_in) + (v_bus0 - V_in)) / 2)) := by
    rw [h_dv_mid, ← neg_mul]
    exact h_cpl_chord.1
  let st_inc : m56_UndampedLCCPLStep L_f C_bus dt :=
    { di0 := i_Lf0 - I_dc
      di1 := i_Lf1 - I_dc
      dv0 := v_bus0 - V_in
      dv1 := v_bus1 - V_in
      di_load_mid := i_CPL_mid - I_dc
      h_ind := h_ind_inc
      h_cap := h_cap_inc }
  have hG_pos : (0 : F) < m56_cplChordConductance P_0 V_in v_mid :=
    div_pos hP (OrderedField.mul_pos hVin hv_pos)
  have h_grow := invented_undamped_lc_cpl_energy_growth hdt hG_pos st_inc h_neg_cond
  refine ⟨?_, ?_⟩
  · have h1 := h_grow.1
    change m56_lcIncrementalEnergy L_f C_bus (i_Lf1 - I_dc) (v_bus1 - V_in) -
        m56_lcIncrementalEnergy L_f C_bus (i_Lf0 - I_dc) (v_bus0 - V_in) =
          dt * ((m56_cplChordConductance P_0 V_in v_mid) *
            sq (((v_bus1 - V_in) + (v_bus0 - V_in)) / 2)) at h1
    rw [h_dv_mid] at h1
    exact h1
  · intro hv_ne
    apply h_grow.2
    show ((v_bus1 - V_in) + (v_bus0 - V_in)) / 2 ≠ 0
    rw [h_dv_mid]
    exact fun h0 => hv_ne (sub_eq_zero_iff.mp h0)

/-! ### Part 2: Invented Circuit 1 — Exact All-Time-Domain Zobel–Boucherot Dual-Complementary Bus Diplexer -/

/-- Implicit-midpoint discrete step of the **Zobel–Boucherot Dual-Complementary Diplexer**:
    series `R_0 - C_d` branch in parallel with series `R_0 - L_d` branch driven by an arbitrary
    midpoint port voltage `v_mid` over step `dt`. -/
structure m56_ZobelDiplexerStep (R_0 C_d L_d dt v_mid : F) where
  v_C0 : F
  v_C1 : F
  i_L0 : F
  i_L1 : F
  i_C_mid : F
  v_L_ind : F
  i_total_mid : F
  h_rc_kvl : v_mid = R_0 * i_C_mid + (v_C1 + v_C0) / 2
  h_cap    : C_d * (v_C1 - v_C0) = dt * i_C_mid
  h_rl_kvl : v_mid = R_0 * ((i_L1 + i_L0) / 2) + v_L_ind
  h_ind    : L_d * (i_L1 - i_L0) = dt * v_L_ind
  h_kcl    : i_total_mid = i_C_mid + (i_L1 + i_L0) / 2

/-- Complementary dual-state residual `s = v_C - R_0 * i_L` of a Zobel–Boucherot diplexer. -/
def m56_zobelResidual (R_0 v_C i_L : F) : F :=
  v_C - R_0 * i_L

/-- Autonomous Lyapunov residual energy `E_s(s) = ((R_0 * C_d) * s²) / 2` governing decay of
    initial Zobel state mismatch `s = v_C - R_0 * i_L`. -/
def m56_zobelResidualEnergy (R_0 C_d s : F) : F :=
  ((R_0 * C_d) * sq s) / 2

/-- Total electromagnetic stored energy of the Zobel–Boucherot diplexer:
    `E_diplexer(v_C, i_L) = (C_d * v_C²) / 2 + (L_d * i_L²) / 2`. -/
def m56_zobelDiplexerEnergy (C_d L_d v_C i_L : F) : F :=
  (C_d * sq v_C) / 2 + (L_d * sq i_L) / 2

/-- **Theorem 56.4 (`invented_zobel_time_domain_residual_decoupling`)**:
    Under Zobel's exact duality balance `L_d = sq R_0 * C_d` (`0 < R_0, 0 < C_d, 0 < dt`), across
    **every arbitrary port waveform `v_mid`**:
    1. The composite port Ohm relation splits cleanly into pure resistance `R_0` minus the
       midpoint residual: `R_0 * i_total_mid = v_mid - (s1 + s0) / 2`,
    2. The driving waveform `v_mid` cancels **identically** from the residual dynamics:
       `(R_0 * C_d) * (s1 - s0) = -(dt * ((s1 + s0) / 2))`,
    3. The residual obeys the exact closed-form bilinear contraction update
       `s1 = ((2 * (R_0 * C_d) - dt) / (2 * (R_0 * C_d) + dt)) * s0`,
    4. The residual Lyapunov energy obeys the input-independent dissipation law
       `E_s(s1) - E_s(s0) = -(dt * sq ((s1 + s0) / 2)) ≤ 0` (strictly `< 0` whenever `(s1 + s0) / 2 ≠ 0`). -/
theorem invented_zobel_time_domain_residual_decoupling
    {R_0 C_d L_d dt v_mid : F}
    (hR0 : (0 : F) < R_0) (hCd : (0 : F) < C_d) (hdt : (0 : F) < dt)
    (h_zobel : L_d = sq R_0 * C_d)
    (st : m56_ZobelDiplexerStep R_0 C_d L_d dt v_mid) :
    let s0 := m56_zobelResidual R_0 st.v_C0 st.i_L0
    let s1 := m56_zobelResidual R_0 st.v_C1 st.i_L1
    R_0 * st.i_total_mid = v_mid - (s1 + s0) / 2 ∧
    (R_0 * C_d) * (s1 - s0) = -(dt * ((s1 + s0) / 2)) ∧
    s1 = ((2 * (R_0 * C_d) - dt) / (2 * (R_0 * C_d) + dt)) * s0 ∧
    m56_zobelResidualEnergy R_0 C_d s1 - m56_zobelResidualEnergy R_0 C_d s0 =
      -(dt * sq ((s1 + s0) / 2)) := by
  let s0 : F := m56_zobelResidual R_0 st.v_C0 st.i_L0
  let s1 : F := m56_zobelResidual R_0 st.v_C1 st.i_L1
  let vC_mid : F := (st.v_C1 + st.v_C0) / 2
  let iL_mid : F := (st.i_L1 + st.i_L0) / 2
  have hs_mid : (s1 + s0) / 2 = vC_mid - R_0 * iL_mid := by
    unfold s0 s1 m56_zobelResidual vC_mid iL_mid
    apply eq_of_mul_right_cancel two_ne_zero
    rw [div_mul_cancel _ two_ne_zero, sub_mul, div_mul_cancel _ two_ne_zero,
        mul_assoc R_0 ((st.i_L1 + st.i_L0) / 2) 2, div_mul_cancel _ two_ne_zero,
        sub_add_sub_comm, ← mul_add R_0 st.i_L1 st.i_L0]
  have h_rc_ohm : R_0 * st.i_C_mid = v_mid - vC_mid :=
    m56_eq_sub_of_eq_add_right st.h_rc_kvl
  have h_port : R_0 * st.i_total_mid = v_mid - (s1 + s0) / 2 := by
    rw [st.h_kcl, mul_add, h_rc_ohm, hs_mid]
    calc (v_mid - vC_mid) + R_0 * iL_mid
      _ = v_mid + ((-vC_mid) + R_0 * iL_mid) := by
          rw [sub_eq_add_neg v_mid vC_mid, add_assoc]
      _ = v_mid - (vC_mid - R_0 * iL_mid) := by
          rw [sub_eq_add_neg v_mid (vC_mid - R_0 * iL_mid), neg_sub,
              add_comm (-(vC_mid)) (R_0 * iL_mid), ← sub_eq_add_neg (R_0 * iL_mid) vC_mid]
  have h_rl_v : st.v_L_ind = v_mid - R_0 * iL_mid :=
    m56_eq_sub_of_eq_add_left st.h_rl_kvl
  have h_cap_scaled : (R_0 * C_d) * (st.v_C1 - st.v_C0) = dt * (v_mid - vC_mid) := by
    calc (R_0 * C_d) * (st.v_C1 - st.v_C0)
      _ = R_0 * (C_d * (st.v_C1 - st.v_C0)) := mul_assoc R_0 C_d _
      _ = R_0 * (dt * st.i_C_mid) := by rw [st.h_cap]
      _ = dt * (R_0 * st.i_C_mid) := by
          rw [← mul_assoc R_0 dt st.i_C_mid, mul_comm R_0 dt, mul_assoc dt R_0 st.i_C_mid]
      _ = dt * (v_mid - vC_mid) := by rw [h_rc_ohm]
  have h_ind_scaled : (R_0 * C_d) * (R_0 * (st.i_L1 - st.i_L0)) = dt * (v_mid - R_0 * iL_mid) := by
    calc (R_0 * C_d) * (R_0 * (st.i_L1 - st.i_L0))
      _ = (sq R_0 * C_d) * (st.i_L1 - st.i_L0) := by
          unfold sq
          rw [← mul_assoc (R_0 * C_d) R_0 _, mul_assoc R_0 C_d R_0,
              mul_comm C_d R_0, ← mul_assoc R_0 R_0 C_d]
      _ = L_d * (st.i_L1 - st.i_L0) := by rw [← h_zobel]
      _ = dt * st.v_L_ind := st.h_ind
      _ = dt * (v_mid - R_0 * iL_mid) := by rw [h_rl_v]
  have hs_diff : s1 - s0 = (st.v_C1 - st.v_C0) - R_0 * (st.i_L1 - st.i_L0) := by
    unfold s1 s0 m56_zobelResidual
    rw [m56_sub_sub_comm, ← mul_sub]
  have h_evol : (R_0 * C_d) * (s1 - s0) = -(dt * ((s1 + s0) / 2)) := by
    rw [hs_diff, mul_sub, h_cap_scaled, h_ind_scaled, ← mul_sub dt (v_mid - vC_mid) _]
    have h_v_cancel : (v_mid - vC_mid) - (v_mid - R_0 * iL_mid) = -((s1 + s0) / 2) := by
      rw [hs_mid]
      calc (v_mid - vC_mid) - (v_mid - R_0 * iL_mid)
        _ = (v_mid - vC_mid) + (R_0 * iL_mid - v_mid) := by
            rw [sub_eq_add_neg (v_mid - vC_mid) _, neg_sub]
        _ = (R_0 * iL_mid - v_mid) + (v_mid - vC_mid) := add_comm _ _
        _ = R_0 * iL_mid - vC_mid := sub_add_sub_cancel (R_0 * iL_mid) v_mid vC_mid
        _ = -(vC_mid - R_0 * iL_mid) := (neg_sub vC_mid (R_0 * iL_mid)).symm
    rw [h_v_cancel, mul_neg]
  have htau_pos : (0 : F) < R_0 * C_d := OrderedField.mul_pos hR0 hCd
  have hden_pos : (0 : F) < 2 * (R_0 * C_d) + dt :=
    add_pos (OrderedField.mul_pos two_pos htau_pos) hdt
  have hden_ne : 2 * (R_0 * C_d) + dt ≠ 0 := ne_of_gt hden_pos
  have h_update : s1 = ((2 * (R_0 * C_d) - dt) / (2 * (R_0 * C_d) + dt)) * s0 := by
    apply m56_eq_of_mul_left_cancel hden_ne
    have h_mul2 : (2 * (R_0 * C_d)) * (s1 - s0) = -(dt * (s1 + s0)) := by
      calc (2 * (R_0 * C_d)) * (s1 - s0)
        _ = ((R_0 * C_d) * (s1 - s0)) * 2 := by
            rw [mul_comm 2 (R_0 * C_d), mul_assoc (R_0 * C_d) 2 (s1 - s0),
                mul_comm 2 (s1 - s0), ← mul_assoc]
        _ = (-(dt * ((s1 + s0) / 2))) * 2 := by rw [h_evol]
        _ = -((dt * ((s1 + s0) / 2)) * 2) := neg_mul _ 2
        _ = -(dt * (((s1 + s0) / 2) * 2)) := by rw [mul_assoc dt _ 2]
        _ = -(dt * (s1 + s0)) := by rw [div_mul_cancel (s1 + s0) two_ne_zero]
    have h_lin : (2 * (R_0 * C_d) + dt) * s1 = (2 * (R_0 * C_d) - dt) * s0 := by
      apply add_right_cancel (c := -((2 * (R_0 * C_d)) * s0) + dt * s0)
      calc (2 * (R_0 * C_d) + dt) * s1 + (-((2 * (R_0 * C_d)) * s0) + dt * s0)
        _ = ((2 * (R_0 * C_d)) * s1 + (-((2 * (R_0 * C_d)) * s0))) + (dt * s1 + dt * s0) := by
            rw [add_mul, add_add_add_comm]
        _ = (2 * (R_0 * C_d)) * (s1 - s0) + dt * (s1 + s0) := by
            rw [← sub_eq_add_neg, ← mul_sub, ← mul_add]
        _ = -(dt * (s1 + s0)) + dt * (s1 + s0) := by rw [h_mul2]
        _ = 0 := neg_add_cancel _
        _ = ((2 * (R_0 * C_d)) * s0 + (-((2 * (R_0 * C_d)) * s0))) + ((-dt) * s0 + dt * s0) := by
            rw [add_neg_cancel, neg_mul, neg_add_cancel, add_zero]
        _ = ((2 * (R_0 * C_d)) * s0 + (-dt) * s0) + (-((2 * (R_0 * C_d)) * s0) + dt * s0) :=
            add_add_add_comm _ _ _ _
        _ = (2 * (R_0 * C_d) - dt) * s0 + (-((2 * (R_0 * C_d)) * s0) + dt * s0) := by
            rw [sub_mul, sub_eq_add_neg ((2 * (R_0 * C_d)) * s0) (dt * s0), neg_mul dt s0]
    calc (2 * (R_0 * C_d) + dt) * s1
      _ = (2 * (R_0 * C_d) - dt) * s0 := h_lin
      _ = ((2 * (R_0 * C_d) + dt) * ((2 * (R_0 * C_d) - dt) / (2 * (R_0 * C_d) + dt))) * s0 := by
          rw [mul_div_cancel_left _ hden_ne]
      _ = (2 * (R_0 * C_d) + dt) * (((2 * (R_0 * C_d) - dt) / (2 * (R_0 * C_d) + dt)) * s0) :=
          mul_assoc _ _ s0
  have h_lyap :
      m56_zobelResidualEnergy R_0 C_d s1 - m56_zobelResidualEnergy R_0 C_d s0 =
        -(dt * sq ((s1 + s0) / 2)) := by
    unfold m56_zobelResidualEnergy
    rw [midpoint_quadratic_diff (R_0 * C_d) s1 s0, h_evol, neg_mul, mul_assoc]
    rfl
  exact ⟨h_port, h_evol, h_update, h_lyap⟩

/-- **Theorem 56.5 (`invented_zobel_arbitrary_waveform_memoryless_resistor`)**:
    **Non-Phasor Arbitrary-Waveform Time-Domain Constant-Resistance Theorem**:
    Across ANY `K`-step trajectory with arbitrary variable step sizes `dt k > 0` and arbitrary
    (transient, pulsed, discontinuous, or chaotic) port voltages `v_mid k`, whenever Zobel's balance
    `L_d = sq R_0 * C_d` holds and the initial state is balanced (`v_C 0 = R_0 * i_L 0`, e.g., any DC
    steady state `v_C 0 = V_dc, i_L 0 = V_dc / R_0` or rest `(0, 0)`):
    1. `v_C k = R_0 * i_L k` (`s_k = 0`) remains an **exact invariant for all `k`**, AND
    2. `i_total_mid k = v_mid k / R_0` holds **identically at every step `k`** — the reactive
       `RLC` diplexer behaves externally as a **pure memoryless resistor `R_0`**! -/
theorem invented_zobel_arbitrary_waveform_memoryless_resistor
    {R_0 C_d L_d : F}
    (hR0 : (0 : F) < R_0) (hCd : (0 : F) < C_d)
    (h_zobel : L_d = sq R_0 * C_d)
    (dt v_mid v_C i_L i_C_mid v_L_ind i_total_mid : Nat → F)
    (hdt : ∀ k : Nat, (0 : F) < dt k)
    (h_step : ∀ k : Nat,
      ∃ st : m56_ZobelDiplexerStep R_0 C_d L_d (dt k) (v_mid k),
        st.v_C0 = v_C k ∧ st.v_C1 = v_C (k + 1) ∧
        st.i_L0 = i_L k ∧ st.i_L1 = i_L (k + 1) ∧
        st.i_C_mid = i_C_mid k ∧ st.v_L_ind = v_L_ind k ∧
        st.i_total_mid = i_total_mid k)
    (h_init_bal : v_C 0 = R_0 * i_L 0) :
    (∀ k : Nat, v_C k = R_0 * i_L k) ∧
    (∀ k : Nat, i_total_mid k = v_mid k / R_0) := by
  have h_inv : ∀ k : Nat, v_C k = R_0 * i_L k := by
    intro k
    induction k with
    | zero => exact h_init_bal
    | succ k ih =>
      cases h_step k with
      | intro st hst =>
        have hdec :=
          invented_zobel_time_domain_residual_decoupling hR0 hCd (hdt k) h_zobel st
        have hs0_zero : m56_zobelResidual R_0 st.v_C0 st.i_L0 = 0 := by
          unfold m56_zobelResidual
          rw [hst.1, hst.2.2.1, ih, sub_self]
        have hs1_zero : m56_zobelResidual R_0 st.v_C1 st.i_L1 = 0 := by
          have hupd := hdec.2.2.1
          change m56_zobelResidual R_0 st.v_C1 st.i_L1 =
            ((2 * (R_0 * C_d) - dt k) / (2 * (R_0 * C_d) + dt k)) *
              m56_zobelResidual R_0 st.v_C0 st.i_L0 at hupd
          rw [hs0_zero, mul_zero] at hupd
          exact hupd
        unfold m56_zobelResidual at hs1_zero
        rw [hst.2.1, hst.2.2.2.1] at hs1_zero
        exact sub_eq_zero_iff.mp hs1_zero
  refine ⟨h_inv, ?_⟩
  intro k
  cases h_step k with
  | intro st hst =>
    have hdec :=
      invented_zobel_time_domain_residual_decoupling hR0 hCd (hdt k) h_zobel st
    have hs0_zero : m56_zobelResidual R_0 st.v_C0 st.i_L0 = 0 := by
      unfold m56_zobelResidual
      rw [hst.1, hst.2.2.1, h_inv k, sub_self]
    have hs1_zero : m56_zobelResidual R_0 st.v_C1 st.i_L1 = 0 := by
      unfold m56_zobelResidual
      rw [hst.2.1, hst.2.2.2.1, h_inv (k + 1), sub_self]
    have hport := hdec.1
    change R_0 * st.i_total_mid =
      v_mid k - (m56_zobelResidual R_0 st.v_C1 st.i_L1 +
        m56_zobelResidual R_0 st.v_C0 st.i_L0) / 2 at hport
    rw [hs1_zero, hs0_zero, add_zero, div_eq_mul_inv 0 2, zero_mul, sub_zero,
        hst.2.2.2.2.2.2] at hport
    exact (eq_div_iff_mul_eq (ne_of_gt hR0)).mpr hport

/-- **Theorem 56.6 (`invented_zobel_diplexer_passive_first_law`)**:
    Exact discrete First-Law energy conservation & passivity identity of the Zobel–Boucherot
    diplexer across ANY step (for general `R_0, C_d, L_d, dt, v_mid` without assuming `L_d = sq R_0 * C_d`):
    `(E_diplexer(1) - E_diplexer(0)) + dt * (R_0 * (sq i_C_mid + sq i_L_mid)) = dt * (v_mid * i_total_mid)`. -/
theorem invented_zobel_diplexer_passive_first_law
    {R_0 C_d L_d dt v_mid : F}
    (st : m56_ZobelDiplexerStep R_0 C_d L_d dt v_mid) :
    (m56_zobelDiplexerEnergy C_d L_d st.v_C1 st.i_L1 -
      m56_zobelDiplexerEnergy C_d L_d st.v_C0 st.i_L0) +
      dt * (R_0 * (sq st.i_C_mid + sq ((st.i_L1 + st.i_L0) / 2))) =
        dt * (v_mid * st.i_total_mid) := by
  let vC_mid : F := (st.v_C1 + st.v_C0) / 2
  let iL_mid : F := (st.i_L1 + st.i_L0) / 2
  have hvC : vC_mid = v_mid - R_0 * st.i_C_mid :=
    m56_eq_sub_of_eq_add_left st.h_rc_kvl
  have hvL : st.v_L_ind = v_mid - R_0 * iL_mid :=
    m56_eq_sub_of_eq_add_left st.h_rl_kvl
  unfold m56_zobelDiplexerEnergy
  rw [← sub_add_sub_comm, midpoint_quadratic_diff C_d st.v_C1 st.v_C0,
      midpoint_quadratic_diff L_d st.i_L1 st.i_L0, st.h_cap, st.h_ind]
  change ((dt * st.i_C_mid) * vC_mid + (dt * st.v_L_ind) * iL_mid) +
      dt * (R_0 * (sq st.i_C_mid + sq iL_mid)) =
    dt * (v_mid * st.i_total_mid)
  rw [hvC, hvL, st.h_kcl]
  change ((dt * st.i_C_mid) * (v_mid - R_0 * st.i_C_mid) +
      (dt * (v_mid - R_0 * iL_mid)) * iL_mid) +
      dt * (R_0 * (sq st.i_C_mid + sq iL_mid)) =
    dt * (v_mid * (st.i_C_mid + iL_mid))
  have h1 :
      (dt * st.i_C_mid) * (v_mid - R_0 * st.i_C_mid) =
        dt * (v_mid * st.i_C_mid) - dt * (R_0 * sq st.i_C_mid) := by
    unfold sq
    rw [mul_assoc dt st.i_C_mid _, mul_sub st.i_C_mid v_mid (R_0 * st.i_C_mid),
        mul_sub dt _ _, mul_comm st.i_C_mid v_mid,
        mul_comm st.i_C_mid (R_0 * st.i_C_mid), mul_assoc R_0 st.i_C_mid st.i_C_mid]
  have h2 :
      (dt * (v_mid - R_0 * iL_mid)) * iL_mid =
        dt * (v_mid * iL_mid) - dt * (R_0 * sq iL_mid) := by
    unfold sq
    rw [mul_assoc dt _ iL_mid, sub_mul v_mid (R_0 * iL_mid) iL_mid,
        mul_sub dt _ _, mul_assoc R_0 iL_mid iL_mid]
  rw [h1, h2, sub_add_sub_comm, ← mul_add dt (v_mid * st.i_C_mid) (v_mid * iL_mid),
      ← mul_add v_mid st.i_C_mid iL_mid,
      ← mul_add dt (R_0 * sq st.i_C_mid) (R_0 * sq iL_mid),
      ← mul_add R_0 (sq st.i_C_mid) (sq iL_mid), sub_add_cancel]

/-- Exact rest-response polynomial factorization of a Zobel–Boucherot diplexer (`v_C0 = 0, i_L0 = 0`):
    `(2 * (R_0 * C_d) + dt) * (2 * L_d + dt * R_0) * (R_0 * i_total_mid - v_mid)
     = (2 * (dt * v_mid)) * (sq R_0 * C_d - L_d)`. -/
theorem m56_zobel_rest_polynomial_identity
    {R_0 C_d L_d dt v_mid : F}
    (st : m56_ZobelDiplexerStep R_0 C_d L_d dt v_mid)
    (hv0 : st.v_C0 = 0) (hi0 : st.i_L0 = 0) :
    ((2 * (R_0 * C_d) + dt) * (2 * L_d + dt * R_0)) * (R_0 * st.i_total_mid - v_mid) =
      (2 * (dt * v_mid)) * (sq R_0 * C_d - L_d) := by
  let A : F := 2 * (R_0 * C_d) + dt
  let B : F := 2 * L_d + dt * R_0
  let iL_mid : F := (st.i_L1 + st.i_L0) / 2
  have h_vC1 : st.v_C1 = (st.v_C1 + st.v_C0) / 2 * 2 := by
    rw [hv0, add_zero, div_mul_cancel _ two_ne_zero]
  have h_iL1 : st.i_L1 = iL_mid * 2 := by
    unfold iL_mid
    rw [hi0, add_zero, div_mul_cancel _ two_ne_zero]
  have h_rc2 : 2 * v_mid = (2 * R_0) * st.i_C_mid + st.v_C1 := by
    have h2 : v_mid * 2 = (R_0 * st.i_C_mid + (st.v_C1 + st.v_C0) / 2) * 2 :=
      congrArg (fun x => x * 2) st.h_rc_kvl
    rw [mul_comm v_mid 2, add_mul, ← h_vC1,
        mul_comm (R_0 * st.i_C_mid) 2, ← mul_assoc 2 R_0 st.i_C_mid] at h2
    exact h2
  have hA_iC : A * st.i_C_mid = (2 * C_d) * v_mid := by
    unfold A
    have hcap0 : C_d * st.v_C1 = dt * st.i_C_mid := by
      have hc := st.h_cap
      rw [hv0, sub_zero] at hc
      exact hc
    calc (2 * (R_0 * C_d) + dt) * st.i_C_mid
      _ = (2 * (R_0 * C_d)) * st.i_C_mid + dt * st.i_C_mid := add_mul _ _ _
      _ = C_d * ((2 * R_0) * st.i_C_mid) + C_d * st.v_C1 := by
          rw [← hcap0, ← mul_assoc 2 R_0 C_d, mul_comm (2 * R_0) C_d, mul_assoc C_d (2 * R_0) st.i_C_mid]
      _ = C_d * ((2 * R_0) * st.i_C_mid + st.v_C1) := (mul_add C_d _ _).symm
      _ = C_d * (2 * v_mid) := by rw [← h_rc2]
      _ = (2 * C_d) * v_mid := by rw [← mul_assoc C_d 2 v_mid, mul_comm C_d 2]
  have hB_iL : B * iL_mid = dt * v_mid := by
    unfold B
    have hind0 : L_d * (iL_mid * 2) = dt * st.v_L_ind := by
      have hi := st.h_ind
      rw [hi0, sub_zero, h_iL1] at hi
      exact hi
    have hrl : st.v_L_ind = v_mid - R_0 * iL_mid :=
      m56_eq_sub_of_eq_add_left st.h_rl_kvl
    calc (2 * L_d + dt * R_0) * iL_mid
      _ = (2 * L_d) * iL_mid + (dt * R_0) * iL_mid := add_mul _ _ _
      _ = L_d * (iL_mid * 2) + dt * (R_0 * iL_mid) := by
          rw [mul_comm 2 L_d, mul_assoc L_d 2 iL_mid, mul_comm 2 iL_mid, mul_assoc dt R_0 iL_mid]
      _ = dt * (v_mid - R_0 * iL_mid) + dt * (R_0 * iL_mid) := by rw [hind0, hrl]
      _ = dt * ((v_mid - R_0 * iL_mid) + R_0 * iL_mid) := (mul_add dt _ _).symm
      _ = dt * v_mid := by rw [sub_add_cancel]
  change (A * B) * (R_0 * st.i_total_mid - v_mid) =
    (2 * (dt * v_mid)) * (sq R_0 * C_d - L_d)
  rw [st.h_kcl]
  change (A * B) * (R_0 * (st.i_C_mid + iL_mid) - v_mid) =
    (2 * (dt * v_mid)) * (sq R_0 * C_d - L_d)
  have h_term1 : (A * B) * (R_0 * st.i_C_mid) = (B * (R_0 * (2 * C_d))) * v_mid := by
    calc (A * B) * (R_0 * st.i_C_mid)
      _ = (B * R_0) * (A * st.i_C_mid) := by
          rw [mul_comm A B, mul_mul_mul_comm B A R_0 st.i_C_mid]
      _ = (B * R_0) * ((2 * C_d) * v_mid) := by rw [hA_iC]
      _ = (B * (R_0 * (2 * C_d))) * v_mid := by
          rw [← mul_assoc (B * R_0) (2 * C_d) v_mid, mul_assoc B R_0 (2 * C_d)]
  have h_term2 : (A * B) * (R_0 * iL_mid) = (A * (R_0 * dt)) * v_mid := by
    calc (A * B) * (R_0 * iL_mid)
      _ = (A * R_0) * (B * iL_mid) := mul_mul_mul_comm A B R_0 iL_mid
      _ = (A * R_0) * (dt * v_mid) := by rw [hB_iL]
      _ = (A * (R_0 * dt)) * v_mid := by
          rw [← mul_assoc (A * R_0) dt v_mid, mul_assoc A R_0 dt]
  rw [mul_add R_0 st.i_C_mid iL_mid, mul_sub (A * B), mul_add (A * B), h_term1, h_term2,
      ← add_mul, ← sub_mul]
  have h_coeff :
      (B * (R_0 * (2 * C_d)) + A * (R_0 * dt)) - A * B =
        (2 * dt) * (sq R_0 * C_d - L_d) := by
    unfold A B sq
    have p1 :
        (2 * L_d + dt * R_0) * (R_0 * (2 * C_d)) =
          (2 * L_d) * (2 * (R_0 * C_d)) + (dt * R_0) * (2 * (R_0 * C_d)) := by
      have hr : R_0 * (2 * C_d) = 2 * (R_0 * C_d) := by
        rw [← mul_assoc R_0 2 C_d, mul_comm R_0 2, mul_assoc 2 R_0 C_d]
      rw [hr, add_mul]
    have p2 :
        (2 * (R_0 * C_d) + dt) * (R_0 * dt) =
          (2 * (R_0 * C_d)) * (dt * R_0) + dt * (dt * R_0) := by
      rw [mul_comm R_0 dt, add_mul]
    have p3 :
        (2 * (R_0 * C_d) + dt) * (2 * L_d + dt * R_0) =
          ((2 * L_d) * (2 * (R_0 * C_d)) + (2 * (R_0 * C_d)) * (dt * R_0)) +
            (dt * (2 * L_d) + dt * (dt * R_0)) := by
      rw [add_mul, mul_add (2 * (R_0 * C_d)), mul_add dt,
          mul_comm (2 * (R_0 * C_d)) (2 * L_d)]
    rw [p1, p2, p3, mul_comm (dt * R_0) (2 * (R_0 * C_d))]
    let X : F := (2 * L_d) * (2 * (R_0 * C_d))
    let Y : F := (2 * (R_0 * C_d)) * (dt * R_0)
    let Z : F := dt * (dt * R_0)
    let W : F := dt * (2 * L_d)
    change ((X + Y) + (Y + Z)) - ((X + Y) + (W + Z)) = (2 * dt) * ((R_0 * R_0) * C_d - L_d)
    have h_cancel : ((X + Y) + (Y + Z)) - ((X + Y) + (W + Z)) = Y - W := by
      calc ((X + Y) + (Y + Z)) - ((X + Y) + (W + Z))
        _ = (Y + Z) - (W + Z) := by
            rw [sub_eq_add_neg, neg_add (X + Y) (W + Z),
                add_add_add_comm (X + Y) (Y + Z) (-(X + Y)) (-(W + Z)),
                add_neg_cancel (X + Y), zero_add, ← sub_eq_add_neg]
        _ = Y - W := m56_add_sub_add_cancel_right Y W Z
    rw [h_cancel]
    unfold Y W
    have hY : (2 * (R_0 * C_d)) * (dt * R_0) = (2 * dt) * ((R_0 * R_0) * C_d) := by
      calc (2 * (R_0 * C_d)) * (dt * R_0)
        _ = (2 * dt) * ((R_0 * C_d) * R_0) := mul_mul_mul_comm 2 (R_0 * C_d) dt R_0
        _ = (2 * dt) * ((R_0 * R_0) * C_d) := by
            rw [mul_assoc R_0 C_d R_0, mul_comm C_d R_0, ← mul_assoc R_0 R_0 C_d]
    have hW : dt * (2 * L_d) = (2 * dt) * L_d := by
      rw [← mul_assoc dt 2 L_d, mul_comm dt 2]
    rw [hY, hW, ← mul_sub]
  rw [h_coeff]
  calc ((2 * dt) * (sq R_0 * C_d - L_d)) * v_mid
    _ = ((2 * dt) * v_mid) * (sq R_0 * C_d - L_d) := by
        rw [mul_assoc (2 * dt) _ v_mid, mul_comm (sq R_0 * C_d - L_d) v_mid, ← mul_assoc]
    _ = (2 * (dt * v_mid)) * (sq R_0 * C_d - L_d) := by rw [mul_assoc 2 dt v_mid]

/-- **Theorem 56.7 (`invented_zobel_time_domain_constant_resistance_iff`)**:
    **Exact Time-Domain Zobel–Boucherot Necessary & Sufficient Condition (`iff`)**:
    Starting from initial rest (`v_C0 = 0, i_L0 = 0`) with `0 < R_0, 0 < C_d, 0 < L_d, 0 < dt`,
    under ANY non-zero voltage excitation `v_mid ≠ 0`, the composite diplexer draws exact
    Ohmic current `i_total_mid = v_mid / R_0` **if and only if** Zobel's exact duality balance
    `L_d = sq R_0 * C_d` holds! -/
theorem invented_zobel_time_domain_constant_resistance_iff
    {R_0 C_d L_d dt v_mid : F}
    (hR0 : (0 : F) < R_0) (hCd : (0 : F) < C_d) (hLd : (0 : F) < L_d) (hdt : (0 : F) < dt)
    (hv_ne : v_mid ≠ 0)
    (st : m56_ZobelDiplexerStep R_0 C_d L_d dt v_mid)
    (hv0 : st.v_C0 = 0) (hi0 : st.i_L0 = 0) :
    st.i_total_mid = v_mid / R_0 ↔ L_d = sq R_0 * C_d := by
  have hR0_ne : R_0 ≠ 0 := ne_of_gt hR0
  have hA_pos : (0 : F) < 2 * (R_0 * C_d) + dt :=
    add_pos (OrderedField.mul_pos two_pos (OrderedField.mul_pos hR0 hCd)) hdt
  have hB_pos : (0 : F) < 2 * L_d + dt * R_0 :=
    add_pos (OrderedField.mul_pos two_pos hLd) (OrderedField.mul_pos hdt hR0)
  have hAB_ne : (2 * (R_0 * C_d) + dt) * (2 * L_d + dt * R_0) ≠ 0 :=
    mul_ne_zero (ne_of_gt hA_pos) (ne_of_gt hB_pos)
  have h2dtv_ne : 2 * (dt * v_mid) ≠ 0 :=
    mul_ne_zero two_ne_zero (mul_ne_zero (ne_of_gt hdt) hv_ne)
  have h_poly := m56_zobel_rest_polynomial_identity st hv0 hi0
  constructor
  · intro h_ohm
    have h_mul : R_0 * st.i_total_mid = v_mid := (eq_div_iff_mul_eq hR0_ne).mp h_ohm
    have h_lhs0 : R_0 * st.i_total_mid - v_mid = 0 := sub_eq_zero_iff.mpr h_mul
    rw [h_lhs0, mul_zero] at h_poly
    have h_diff0 : sq R_0 * C_d - L_d = 0 := by
      apply m56_eq_of_mul_left_cancel h2dtv_ne
      rw [← h_poly, mul_zero]
    exact (sub_eq_zero_iff.mp h_diff0).symm
  · intro h_zobel
    have h_rhs0 : sq R_0 * C_d - L_d = 0 := sub_eq_zero_iff.mpr h_zobel.symm
    rw [h_rhs0, mul_zero] at h_poly
    have h_ohm0 : R_0 * st.i_total_mid - v_mid = 0 := by
      apply m56_eq_of_mul_left_cancel hAB_ne
      rw [h_poly, mul_zero]
    exact (eq_div_iff_mul_eq hR0_ne).mpr (sub_eq_zero_iff.mp h_ohm0)

/-! ### Part 3: Invented Circuit 2 — Zero-DC-Loss Parallel-Damped `L_f || R_p` + AC-Coupled `R_d - C_d` Nonlinear CPL Bus Stabilizer -/

/-- Exact nonlinear implicit-midpoint physical step of **Invented Circuit 2**:
    - DC source `V_in` feeds bus node `v_bus` through filter inductor `L_f` in parallel with
      damping conductance `G_p` (`i_Rp_mid = G_p * (V_in - v_bus_mid)`),
    - Shunt bus node `v_bus` connects to:
      1. Bus capacitor `C_bus`,
      2. AC-blocked series `R_d - C_d` shunt damper (`i_Cd_mid = G_d * (v_bus_mid - v_Cd_mid)`),
      3. Exact nonlinear Constant-Power Load (`v_bus_mid * i_CPL_mid = P_0`),
    with DC operating point `(v_bus = V_in, v_Cd = V_in, i_Lf = I_dc)` where `V_in * I_dc = P_0`. -/
structure m56_ZeroDCLossCPLStabilizerStep
    (L_f C_d C_bus G_p G_d V_in P_0 I_dc dt : F) where
  i_Lf0     : F
  i_Lf1     : F
  v_Cd0     : F
  v_Cd1     : F
  v_bus0    : F
  v_bus1    : F
  i_Rp_mid  : F
  i_Cd_mid  : F
  i_CPL_mid : F
  h_dc_eq    : V_in * I_dc = P_0
  h_cpl      : ((v_bus1 + v_bus0) / 2) * i_CPL_mid = P_0
  h_ind      : L_f * (i_Lf1 - i_Lf0) = dt * (V_in - (v_bus1 + v_bus0) / 2)
  h_rp       : i_Rp_mid = G_p * (V_in - (v_bus1 + v_bus0) / 2)
  h_rc_damp  : i_Cd_mid = G_d * ((v_bus1 + v_bus0) / 2 - (v_Cd1 + v_Cd0) / 2)
  h_cd       : C_d * (v_Cd1 - v_Cd0) = dt * i_Cd_mid
  h_cbus_kcl : C_bus * (v_bus1 - v_bus0) =
                 dt * (((i_Lf1 + i_Lf0) / 2 + i_Rp_mid) - (i_Cd_mid + i_CPL_mid))

/-- Incremental electromagnetic storage Lyapunov function around the DC equilibrium `(I_dc, V_in, V_in)`:
    `V_Lyap = (L_f · (i_Lf - I_dc)²) / 2 + (C_d · (v_Cd - V_in)²) / 2 + (C_bus · (v_bus - V_in)²) / 2`. -/
def m56_stabilizerLyapunov (L_f C_d C_bus I_dc V_in i_Lf v_Cd v_bus : F) : F :=
  (L_f * sq (i_Lf - I_dc)) / 2 +
    ((C_d * sq (v_Cd - V_in)) / 2 + (C_bus * sq (v_bus - V_in)) / 2)

/-- Guaranteed lower-bound net quadratic step dissipation rate for excursions `v_bus_mid ≥ V_min`:
    `D_min = dt * (G_d * sq (v_bus_mid - v_Cd_mid) + (G_p - P_0 / (V_in * V_min)) * sq (v_bus_mid - V_in))`. -/
def m56_stabilizerStepNetDissipation
    (dt G_p G_d P_0 V_in V_min v_Cd_mid v_bus_mid : F) : F :=
  dt * (G_d * sq (v_bus_mid - v_Cd_mid) +
    (G_p - P_0 / (V_in * V_min)) * sq (v_bus_mid - V_in))

/-- **Theorem 56.8 (`invented_zero_dc_loss_cpl_stabilizer_dc_efficiency`)**:
    **100% DC Power Efficiency / Zero Static Damper Dissipation Theorem**:
    1. Every DC operating point `(v_bus = V_in, v_Cd = V_in, i_Lf = I_dc)` with `V_in * I_dc = P_0`
       is an exact steady-state equilibrium solution of `m56_ZeroDCLossCPLStabilizerStep`,
    2. At DC steady state (`v_bus0 = V_in, v_bus1 = V_in, v_Cd0 = V_in, v_Cd1 = V_in`), BOTH
       damping currents vanish identically (`i_Rp_mid = 0` because `L_f` shorts DC across `G_p`,
       and `i_Cd_mid = 0` because `C_d` blocks DC through `G_d`),
    3. Total static Joule power dissipated in BOTH dampers is **identically zero** (`= 0`), and
       DC input power from `V_in` equals load power `P_0` (`100%` DC static efficiency). -/
theorem invented_zero_dc_loss_cpl_stabilizer_dc_efficiency
    (L_f C_d C_bus G_p G_d V_in P_0 I_dc dt : F)
    (h_dc : V_in * I_dc = P_0) :
    (∃ st_eq : m56_ZeroDCLossCPLStabilizerStep L_f C_d C_bus G_p G_d V_in P_0 I_dc dt,
      st_eq.i_Lf0 = I_dc ∧ st_eq.i_Lf1 = I_dc ∧
      st_eq.v_Cd0 = V_in ∧ st_eq.v_Cd1 = V_in ∧
      st_eq.v_bus0 = V_in ∧ st_eq.v_bus1 = V_in ∧
      st_eq.i_Rp_mid = 0 ∧ st_eq.i_Cd_mid = 0 ∧ st_eq.i_CPL_mid = I_dc) ∧
    (∀ st : m56_ZeroDCLossCPLStabilizerStep L_f C_d C_bus G_p G_d V_in P_0 I_dc dt,
      st.v_bus0 = V_in → st.v_bus1 = V_in → st.v_Cd0 = V_in → st.v_Cd1 = V_in →
      st.i_Lf0 = I_dc → st.i_Lf1 = I_dc →
      st.i_Rp_mid = 0 ∧ st.i_Cd_mid = 0 ∧
      G_p * sq (V_in - (st.v_bus1 + st.v_bus0) / 2) +
        G_d * sq ((st.v_bus1 + st.v_bus0) / 2 - (st.v_Cd1 + st.v_Cd0) / 2) = 0 ∧
      V_in * ((st.i_Lf1 + st.i_Lf0) / 2 + st.i_Rp_mid) = P_0) := by
  have hv_half : (V_in + V_in) / 2 = V_in := by
    rw [← m56_mul_two V_in, mul_div_cancel_right V_in two_ne_zero]
  have hi_half : (I_dc + I_dc) / 2 = I_dc := by
    rw [← m56_mul_two I_dc, mul_div_cancel_right I_dc two_ne_zero]
  refine ⟨?_, ?_⟩
  · refine ⟨{
      i_Lf0 := I_dc
      i_Lf1 := I_dc
      v_Cd0 := V_in
      v_Cd1 := V_in
      v_bus0 := V_in
      v_bus1 := V_in
      i_Rp_mid := 0
      i_Cd_mid := 0
      i_CPL_mid := I_dc
      h_dc_eq := h_dc
      h_cpl := by rw [hv_half, h_dc]
      h_ind := by rw [sub_self, mul_zero, hv_half, sub_self, mul_zero]
      h_rp := by rw [hv_half, sub_self, mul_zero]
      h_rc_damp := by rw [hv_half, sub_self, mul_zero]
      h_cd := by rw [sub_self, mul_zero, mul_zero]
      h_cbus_kcl := by rw [sub_self, mul_zero, hi_half, add_zero, zero_add, sub_self, mul_zero]
    }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro st hvb0 hvb1 hvc0 hvc1 hil0 hil1
    have hvb_m : (st.v_bus1 + st.v_bus0) / 2 = V_in := by rw [hvb1, hvb0, hv_half]
    have hvc_m : (st.v_Cd1 + st.v_Cd0) / 2 = V_in := by rw [hvc1, hvc0, hv_half]
    have hil_m : (st.i_Lf1 + st.i_Lf0) / 2 = I_dc := by rw [hil1, hil0, hi_half]
    have hrp0 : st.i_Rp_mid = 0 := by rw [st.h_rp, hvb_m, sub_self, mul_zero]
    have hcd0 : st.i_Cd_mid = 0 := by rw [st.h_rc_damp, hvb_m, hvc_m, sub_self, mul_zero]
    refine ⟨hrp0, hcd0, ?_, ?_⟩
    · unfold sq
      rw [hvb_m, hvc_m, sub_self, mul_zero, mul_zero, mul_zero, add_zero]
    · rw [hil_m, hrp0, add_zero, h_dc]

/-- **Theorem 56.9 (`invented_zero_dc_loss_cpl_bus_lyapunov_stability`)**:
    **Exact Large-Signal Nonlinear CPL Bus Lyapunov Contraction Theorem**:
    For ANY trajectory step of `m56_ZeroDCLossCPLStabilizerStep` (`0 < P_0, 0 < V_in, 0 < V_min,
    0 < dt, 0 < G_d`) keeping midpoint bus voltage `V_min ≤ v_bus_mid`, WITHOUT Taylor
    linearization:
    1. **Exact Non-Taylor Dissipation Law**:
       `V_Lyap(1) - V_Lyap(0) = -(dt * (G_d * sq (v_bus_mid - v_Cd_mid) + (G_p - P_0 / (V_in * v_bus_mid)) * sq (v_bus_mid - V_in)))`,
    2. **Uniform Large-Signal Contraction**: Whenever `P_0 / (V_in * V_min) < G_p`
       (i.e. `R_p < (V_in * V_min) / P_0`),
       `V_Lyap(1) - V_Lyap(0) ≤ -m56_stabilizerStepNetDissipation(...) ≤ 0`,
    3. **Strict Decay on Every Active Voltage/Damper Excursion**:
       Whenever `v_bus_mid ≠ V_in ∨ v_Cd_mid ≠ V_in`, `V_Lyap(1) < V_Lyap(0)` strictly! -/
theorem invented_zero_dc_loss_cpl_bus_lyapunov_stability
    {L_f C_d C_bus G_p G_d V_in P_0 I_dc dt V_min : F}
    (hP : (0 : F) < P_0) (hVin : (0 : F) < V_in) (hVmin : (0 : F) < V_min)
    (hdt : (0 : F) < dt) (hGd : (0 : F) < G_d)
    (h_gain : P_0 / (V_in * V_min) < G_p)
    (st : m56_ZeroDCLossCPLStabilizerStep L_f C_d C_bus G_p G_d V_in P_0 I_dc dt)
    (hv_floor : V_min ≤ (st.v_bus1 + st.v_bus0) / 2) :
    let v_bus_mid := (st.v_bus1 + st.v_bus0) / 2
    let v_Cd_mid  := (st.v_Cd1 + st.v_Cd0) / 2
    let V0 := m56_stabilizerLyapunov L_f C_d C_bus I_dc V_in st.i_Lf0 st.v_Cd0 st.v_bus0
    let V1 := m56_stabilizerLyapunov L_f C_d C_bus I_dc V_in st.i_Lf1 st.v_Cd1 st.v_bus1
    V1 - V0 =
      -(dt * (G_d * sq (v_bus_mid - v_Cd_mid) +
        (G_p - m56_cplChordConductance P_0 V_in v_bus_mid) * sq (v_bus_mid - V_in))) ∧
    V1 - V0 ≤ -(m56_stabilizerStepNetDissipation dt G_p G_d P_0 V_in V_min v_Cd_mid v_bus_mid) ∧
    (0 : F) ≤ m56_stabilizerStepNetDissipation dt G_p G_d P_0 V_in V_min v_Cd_mid v_bus_mid ∧
    ((v_bus_mid ≠ V_in ∨ v_Cd_mid ≠ V_in) → V1 < V0) := by
  let v_bus_mid : F := (st.v_bus1 + st.v_bus0) / 2
  let v_Cd_mid  : F := (st.v_Cd1 + st.v_Cd0) / 2
  let di0 : F := st.i_Lf0 - I_dc
  let di1 : F := st.i_Lf1 - I_dc
  let dvc0 : F := st.v_Cd0 - V_in
  let dvc1 : F := st.v_Cd1 - V_in
  let dv0 : F := st.v_bus0 - V_in
  let dv1 : F := st.v_bus1 - V_in
  let di_m : F := (di1 + di0) / 2
  let dvc_m : F := (dvc1 + dvc0) / 2
  let dv_m : F := (dv1 + dv0) / 2
  have hv_pos : (0 : F) < v_bus_mid := by
    cases (le_iff_lt_or_eq V_min v_bus_mid).mp hv_floor with
    | inl hlt => exact OrderedField.lt_trans hVmin hlt
    | inr heq =>
      rw [← heq]
      exact hVmin
  have hdv_m_eq : dv_m = v_bus_mid - V_in := by
    unfold dv_m dv1 dv0 v_bus_mid
    apply eq_of_mul_right_cancel two_ne_zero
    rw [div_mul_cancel _ two_ne_zero, sub_mul, div_mul_cancel _ two_ne_zero,
        m56_mul_two V_in, sub_add_sub_comm]
  have hdvc_m_eq : dvc_m = v_Cd_mid - V_in := by
    unfold dvc_m dvc1 dvc0 v_Cd_mid
    apply eq_of_mul_right_cancel two_ne_zero
    rw [div_mul_cancel _ two_ne_zero, sub_mul, div_mul_cancel _ two_ne_zero,
        m56_mul_two V_in, sub_add_sub_comm]
  have hdi_m_eq : di_m = (st.i_Lf1 + st.i_Lf0) / 2 - I_dc := by
    unfold di_m di1 di0
    apply eq_of_mul_right_cancel two_ne_zero
    rw [div_mul_cancel _ two_ne_zero, sub_mul, div_mul_cancel _ two_ne_zero,
        m56_mul_two I_dc, sub_add_sub_comm]
  have hdiff_vc : dv_m - dvc_m = v_bus_mid - v_Cd_mid := by
    rw [hdv_m_eq, hdvc_m_eq]
    exact m56_sub_sub_sub_cancel_right v_bus_mid v_Cd_mid V_in
  have h_cpl_chord :=
    (invented_cpl_chord_negative_conductance hP hVin hv_pos st.h_dc_eq st.h_cpl).1
  let Gcpl : F := m56_cplChordConductance P_0 V_in v_bus_mid
  have h_ind_inc : L_f * (di1 - di0) = -(dt * dv_m) := by
    unfold di1 di0
    rw [m56_sub_sub_sub_cancel_right st.i_Lf1 st.i_Lf0 I_dc, st.h_ind, hdv_m_eq,
        ← mul_neg dt (v_bus_mid - V_in), neg_sub]
  have h_cd_inc : C_d * (dvc1 - dvc0) = dt * (G_d * (dv_m - dvc_m)) := by
    unfold dvc1 dvc0
    rw [m56_sub_sub_sub_cancel_right st.v_Cd1 st.v_Cd0 V_in, st.h_cd, st.h_rc_damp, hdiff_vc]
  have h_cbus_inc :
      C_bus * (dv1 - dv0) =
        dt * (di_m - G_p * dv_m - G_d * (dv_m - dvc_m) + Gcpl * dv_m) := by
    unfold dv1 dv0
    rw [m56_sub_sub_sub_cancel_right st.v_bus1 st.v_bus0 V_in, st.h_cbus_kcl]
    apply congrArg (fun x => dt * x)
    rw [st.h_rp, st.h_rc_damp, hdi_m_eq, hdiff_vc, hdv_m_eq]
    change ((st.i_Lf1 + st.i_Lf0) / 2 + G_p * (V_in - v_bus_mid)) -
        (G_d * (v_bus_mid - v_Cd_mid) + st.i_CPL_mid) =
      (((st.i_Lf1 + st.i_Lf0) / 2 - I_dc) - G_p * (v_bus_mid - V_in) -
        G_d * (v_bus_mid - v_Cd_mid)) + Gcpl * (v_bus_mid - V_in)
    have hrp_neg : G_p * (V_in - v_bus_mid) = -(G_p * (v_bus_mid - V_in)) := by
      rw [← mul_neg, neg_sub]
    have hcpl_sub : st.i_CPL_mid = I_dc - Gcpl * (v_bus_mid - V_in) := by
      have h1 : st.i_CPL_mid - I_dc = -(Gcpl * (v_bus_mid - V_in)) := by
        rw [← neg_mul]
        exact h_cpl_chord
      calc st.i_CPL_mid
        _ = (st.i_CPL_mid - I_dc) + I_dc := (sub_add_cancel st.i_CPL_mid I_dc).symm
        _ = (-(Gcpl * (v_bus_mid - V_in))) + I_dc := by rw [h1]
        _ = I_dc - Gcpl * (v_bus_mid - V_in) := by
            rw [add_comm, ← sub_eq_add_neg]
    rw [hrp_neg, hcpl_sub]
    exact m56_bus_kcl_rearrange
      ((st.i_Lf1 + st.i_Lf0) / 2)
      (G_p * (v_bus_mid - V_in))
      (G_d * (v_bus_mid - v_Cd_mid))
      I_dc
      (Gcpl * (v_bus_mid - V_in))
  have h_exact :
      m56_stabilizerLyapunov L_f C_d C_bus I_dc V_in st.i_Lf1 st.v_Cd1 st.v_bus1 -
        m56_stabilizerLyapunov L_f C_d C_bus I_dc V_in st.i_Lf0 st.v_Cd0 st.v_bus0 =
      -(dt * (G_d * sq (v_bus_mid - v_Cd_mid) +
        (G_p - Gcpl) * sq (v_bus_mid - V_in))) := by
    unfold m56_stabilizerLyapunov
    change ((L_f * sq di1) / 2 + ((C_d * sq dvc1) / 2 + (C_bus * sq dv1) / 2)) -
        ((L_f * sq di0) / 2 + ((C_d * sq dvc0) / 2 + (C_bus * sq dv0) / 2)) =
      -(dt * (G_d * sq (v_bus_mid - v_Cd_mid) + (G_p - Gcpl) * sq (v_bus_mid - V_in)))
    rw [← sub_add_sub_comm, ← sub_add_sub_comm ((C_d * sq dvc1) / 2),
        midpoint_quadratic_diff L_f di1 di0,
        midpoint_quadratic_diff C_d dvc1 dvc0,
        midpoint_quadratic_diff C_bus dv1 dv0]
    change (L_f * (di1 - di0)) * di_m +
        ((C_d * (dvc1 - dvc0)) * dvc_m + (C_bus * (dv1 - dv0)) * dv_m) =
      -(dt * (G_d * sq (v_bus_mid - v_Cd_mid) + (G_p - Gcpl) * sq (v_bus_mid - V_in)))
    rw [h_ind_inc, h_cd_inc, h_cbus_inc, ← hdiff_vc, ← hdv_m_eq]
    have hL : (-(dt * dv_m)) * di_m = -(dt * (di_m * dv_m)) := by
      rw [neg_mul, mul_assoc dt dv_m di_m, mul_comm dv_m di_m]
    have hCd_t : (dt * (G_d * (dv_m - dvc_m))) * dvc_m = dt * ((G_d * (dv_m - dvc_m)) * dvc_m) :=
      mul_assoc dt _ dvc_m
    have hCb_t :
        (dt * (di_m - G_p * dv_m - G_d * (dv_m - dvc_m) + Gcpl * dv_m)) * dv_m =
          dt * (di_m * dv_m) +
            dt * (((-(G_p - Gcpl)) * sq dv_m) - (G_d * (dv_m - dvc_m)) * dv_m) := by
      unfold sq
      rw [mul_assoc dt _ dv_m]
      have h_inner :
          (di_m - G_p * dv_m - G_d * (dv_m - dvc_m) + Gcpl * dv_m) * dv_m =
            di_m * dv_m + (((-(G_p - Gcpl)) * (dv_m * dv_m)) - (G_d * (dv_m - dvc_m)) * dv_m) := by
        rw [add_mul, sub_mul, sub_mul]
        have h_gp : (-(G_p - Gcpl)) * (dv_m * dv_m) = Gcpl * dv_m * dv_m - (G_p * dv_m) * dv_m := by
          rw [neg_sub, sub_mul, mul_assoc Gcpl dv_m dv_m, mul_assoc G_p dv_m dv_m]
        rw [h_gp]
        let A1 : F := di_m * dv_m
        let A2 : F := (G_p * dv_m) * dv_m
        let A3 : F := (G_d * (dv_m - dvc_m)) * dv_m
        let A4 : F := (Gcpl * dv_m) * dv_m
        change ((A1 - A2) - A3) + A4 = A1 + ((A4 - A2) - A3)
        rw [sub_eq_add_neg A1 A2, sub_eq_add_neg (A1 + (-A2)) A3,
            sub_eq_add_neg A4 A2, sub_eq_add_neg (A4 + (-A2)) A3,
            add_assoc (A1 + (-A2)) (-A3) A4, add_comm (-A3) A4,
            add_assoc A1 (-A2) (A4 + (-A3)),
            ← add_assoc (-A2) A4 (-A3), add_comm (-A2) A4]
      rw [h_inner, mul_add]
    rw [hL, hCd_t, hCb_t,
        ← add_assoc ((dt * ((G_d * (dv_m - dvc_m)) * dvc_m))) (dt * (di_m * dv_m)) _,
        add_comm (dt * ((G_d * (dv_m - dvc_m)) * dvc_m)) (dt * (di_m * dv_m)),
        add_assoc (dt * (di_m * dv_m)) _ _,
        ← add_assoc (-(dt * (di_m * dv_m))) (dt * (di_m * dv_m)) _,
        neg_add_cancel, zero_add, ← mul_add dt]
    have h_quad :
        (G_d * (dv_m - dvc_m)) * dvc_m +
            ((-(G_p - Gcpl)) * sq dv_m - (G_d * (dv_m - dvc_m)) * dv_m) =
          -(G_d * sq (dv_m - dvc_m) + (G_p - Gcpl) * sq dv_m) := by
      unfold sq
      rw [neg_mul (G_p - Gcpl) (dv_m * dv_m)]
      have h_gd :
          (G_d * (dv_m - dvc_m)) * dvc_m - (G_d * (dv_m - dvc_m)) * dv_m =
            -(G_d * ((dv_m - dvc_m) * (dv_m - dvc_m))) := by
        rw [← mul_sub (G_d * (dv_m - dvc_m)) dvc_m dv_m,
            ← neg_sub dv_m dvc_m, mul_neg, mul_assoc G_d (dv_m - dvc_m) (dv_m - dvc_m)]
      let B1 : F := (G_d * (dv_m - dvc_m)) * dvc_m
      let B2 : F := (G_p - Gcpl) * (dv_m * dv_m)
      let B3 : F := (G_d * (dv_m - dvc_m)) * dv_m
      change B1 + ((-B2) - B3) = -(G_d * ((dv_m - dvc_m) * (dv_m - dvc_m)) + B2)
      calc B1 + ((-B2) - B3)
        _ = (B1 - B3) + (-B2) := by
            rw [sub_eq_add_neg (-B2) B3, add_comm (-B2) (-B3),
                ← add_assoc B1 (-B3) (-B2), ← sub_eq_add_neg B1 B3]
        _ = (-(G_d * ((dv_m - dvc_m) * (dv_m - dvc_m)))) + (-B2) := by rw [h_gd]
        _ = -(G_d * ((dv_m - dvc_m) * (dv_m - dvc_m)) + B2) := (neg_add _ _).symm
    rw [h_quad, mul_neg]
  have hGcpl_le : Gcpl ≤ P_0 / (V_in * V_min) := by
    unfold Gcpl m56_cplChordConductance
    apply m56_div_le_div_of_pos_left (le_of_lt hP) (OrderedField.mul_pos hVin hVmin)
    exact m56_mul_le_mul_of_nonneg_left hv_floor (le_of_lt hVin)
  have hmargin_pos : (0 : F) < G_p - P_0 / (V_in * V_min) := sub_pos_of_lt h_gain
  have hmargin_le : G_p - P_0 / (V_in * V_min) ≤ G_p - Gcpl := by
    rw [sub_eq_add_neg, sub_eq_add_neg]
    exact hyst_add_le_add (le_refl G_p) (hyst_neg_le_neg hGcpl_le)
  have h_diss_le :
      m56_stabilizerStepNetDissipation dt G_p G_d P_0 V_in V_min v_Cd_mid v_bus_mid ≤
        dt * (G_d * sq (v_bus_mid - v_Cd_mid) + (G_p - Gcpl) * sq (v_bus_mid - V_in)) := by
    unfold m56_stabilizerStepNetDissipation
    apply m56_mul_le_mul_of_nonneg_left _ (le_of_lt hdt)
    apply hyst_add_le_add (le_refl _)
    exact m56_mul_le_mul_of_nonneg_right hmargin_le (sq_nonneg (v_bus_mid - V_in))
  have h_bound :
      m56_stabilizerLyapunov L_f C_d C_bus I_dc V_in st.i_Lf1 st.v_Cd1 st.v_bus1 -
        m56_stabilizerLyapunov L_f C_d C_bus I_dc V_in st.i_Lf0 st.v_Cd0 st.v_bus0 ≤
      -(m56_stabilizerStepNetDissipation dt G_p G_d P_0 V_in V_min v_Cd_mid v_bus_mid) := by
    rw [h_exact]
    exact hyst_neg_le_neg h_diss_le
  have h_diss_nn :
      (0 : F) ≤ m56_stabilizerStepNetDissipation dt G_p G_d P_0 V_in V_min v_Cd_mid v_bus_mid := by
    unfold m56_stabilizerStepNetDissipation
    apply mul_nonneg (le_of_lt hdt)
    exact add_nonneg
      (mul_nonneg (le_of_lt hGd) (sq_nonneg _))
      (mul_nonneg (le_of_lt hmargin_pos) (sq_nonneg _))
  refine ⟨h_exact, h_bound, h_diss_nn, ?_⟩
  intro h_active
  have h_diss_pos :
      (0 : F) < m56_stabilizerStepNetDissipation dt G_p G_d P_0 V_in V_min v_Cd_mid v_bus_mid := by
    unfold m56_stabilizerStepNetDissipation
    apply OrderedField.mul_pos hdt
    cases OrderedField.lt_trichotomy v_bus_mid V_in with
    | inl hlt =>
      have hne : v_bus_mid - V_in ≠ 0 := fun h0 =>
        OrderedField.lt_irrefl V_in ((sub_eq_zero_iff.mp h0) ▸ hlt)
      exact add_pos_of_nonneg_of_pos
        (mul_nonneg (le_of_lt hGd) (sq_nonneg _))
        (OrderedField.mul_pos hmargin_pos (sq_pos_of_ne_zero hne))
    | inr hrest =>
      cases hrest with
      | inr hgt =>
        have hne : v_bus_mid - V_in ≠ 0 := fun h0 =>
          OrderedField.lt_irrefl V_in ((sub_eq_zero_iff.mp h0) ▸ hgt)
        exact add_pos_of_nonneg_of_pos
          (mul_nonneg (le_of_lt hGd) (sq_nonneg _))
          (OrderedField.mul_pos hmargin_pos (sq_pos_of_ne_zero hne))
      | inl heq_vb =>
        cases h_active with
        | inl hvb_ne => exact False.elim (hvb_ne heq_vb)
        | inr hvc_ne =>
          have hdiff_ne : v_bus_mid - v_Cd_mid ≠ 0 := by
            rw [heq_vb]
            exact fun h0 => hvc_ne (sub_eq_zero_iff.mp h0).symm
          exact add_pos_of_pos_of_nonneg
            (OrderedField.mul_pos hGd (sq_pos_of_ne_zero hdiff_ne))
            (mul_nonneg (le_of_lt hmargin_pos) (sq_nonneg _))
  have h_sub_pos :
      (0 : F) <
        m56_stabilizerLyapunov L_f C_d C_bus I_dc V_in st.i_Lf0 st.v_Cd0 st.v_bus0 -
          m56_stabilizerLyapunov L_f C_d C_bus I_dc V_in st.i_Lf1 st.v_Cd1 st.v_bus1 := by
    have hn := hyst_neg_le_neg h_bound
    rw [neg_sub, neg_neg] at hn
    cases (le_iff_lt_or_eq _ _).mp hn with
    | inl hlt => exact OrderedField.lt_trans h_diss_pos hlt
    | inr heq =>
      rw [← heq]
      exact h_diss_pos
  exact lt_of_sub_pos h_sub_pos

/-- **Theorem 56.10 (`invented_zero_dc_loss_cpl_two_step_strict_observability`)**:
    **Two-Step Discrete LaSalle No-Hidden-Oscillation Theorem**:
    Across ANY two consecutive nonlinear steps `(0 → 1 → 2)` of `m56_ZeroDCLossCPLStabilizerStep`
    (with equal step size `dt > 0`, `0 < L_f, 0 < C_d, 0 < C_bus, 0 < G_d`, bus floor `V_min ≤ v_bus_mid`
    on both steps, and `P_0 / (V_in * V_min) < G_p`):
    1. `V_Lyap(2) ≤ V_Lyap(0)`,
    2. `V_Lyap(2) = V_Lyap(0)` **if and only if** the initial state is already the exact DC
       equilibrium `(i_Lf0 = I_dc ∧ v_Cd0 = V_in ∧ v_bus0 = V_in)`,
    3. Every non-equilibrium perturbation — including pure inductor-current disturbances with
       zero initial voltage error — **strictly loses Lyapunov energy over two steps (`V_Lyap(2) < V_Lyap(0)`)**! -/
theorem invented_zero_dc_loss_cpl_two_step_strict_observability
    {L_f C_d C_bus G_p G_d V_in P_0 I_dc dt V_min : F}
    (hLf : (0 : F) < L_f) (hCd : (0 : F) < C_d) (hCbus : (0 : F) < C_bus)
    (hP : (0 : F) < P_0) (hVin : (0 : F) < V_in) (hVmin : (0 : F) < V_min)
    (hdt : (0 : F) < dt) (hGd : (0 : F) < G_d)
    (h_gain : P_0 / (V_in * V_min) < G_p)
    (st1 st2 : m56_ZeroDCLossCPLStabilizerStep L_f C_d C_bus G_p G_d V_in P_0 I_dc dt)
    (h_chain_i  : st2.i_Lf0 = st1.i_Lf1)
    (h_chain_vc : st2.v_Cd0 = st1.v_Cd1)
    (h_chain_vb : st2.v_bus0 = st1.v_bus1)
    (hv_floor1 : V_min ≤ (st1.v_bus1 + st1.v_bus0) / 2)
    (hv_floor2 : V_min ≤ (st2.v_bus1 + st2.v_bus0) / 2) :
    let V0 := m56_stabilizerLyapunov L_f C_d C_bus I_dc V_in st1.i_Lf0 st1.v_Cd0 st1.v_bus0
    let V2 := m56_stabilizerLyapunov L_f C_d C_bus I_dc V_in st2.i_Lf1 st2.v_Cd1 st2.v_bus1
    V2 ≤ V0 ∧
    (V2 = V0 ↔ (st1.i_Lf0 = I_dc ∧ st1.v_Cd0 = V_in ∧ st1.v_bus0 = V_in)) ∧
    (¬(st1.i_Lf0 = I_dc ∧ st1.v_Cd0 = V_in ∧ st1.v_bus0 = V_in) → V2 < V0) := by
  let V0 : F := m56_stabilizerLyapunov L_f C_d C_bus I_dc V_in st1.i_Lf0 st1.v_Cd0 st1.v_bus0
  let V1 : F := m56_stabilizerLyapunov L_f C_d C_bus I_dc V_in st1.i_Lf1 st1.v_Cd1 st1.v_bus1
  let V2 : F := m56_stabilizerLyapunov L_f C_d C_bus I_dc V_in st2.i_Lf1 st2.v_Cd1 st2.v_bus1
  have hV1_chain :
      m56_stabilizerLyapunov L_f C_d C_bus I_dc V_in st2.i_Lf0 st2.v_Cd0 st2.v_bus0 = V1 := by
    unfold V1
    rw [h_chain_i, h_chain_vc, h_chain_vb]
  have hs1 :=
    invented_zero_dc_loss_cpl_bus_lyapunov_stability hP hVin hVmin hdt hGd h_gain st1 hv_floor1
  have hs2 :=
    invented_zero_dc_loss_cpl_bus_lyapunov_stability hP hVin hVmin hdt hGd h_gain st2 hv_floor2
  have hV1_le_V0 : V1 ≤ V0 := by
    apply hyst_sub_nonneg_iff.mp
    have hn := hyst_neg_le_neg hs1.2.1
    rw [neg_sub, neg_neg] at hn
    exact hyst_le_trans hs1.2.2.1 hn
  have hV2_le_V1 : V2 ≤ V1 := by
    apply hyst_sub_nonneg_iff.mp
    have h2b := hs2.2.1
    change V2 - m56_stabilizerLyapunov L_f C_d C_bus I_dc V_in st2.i_Lf0 st2.v_Cd0 st2.v_bus0 ≤ _ at h2b
    rw [hV1_chain] at h2b
    have hn := hyst_neg_le_neg h2b
    rw [neg_sub, neg_neg] at hn
    exact hyst_le_trans hs2.2.2.1 hn
  have hV2_le_V0 : V2 ≤ V0 := hyst_le_trans hV2_le_V1 hV1_le_V0
  have h_eq_iff : V2 = V0 ↔ (st1.i_Lf0 = I_dc ∧ st1.v_Cd0 = V_in ∧ st1.v_bus0 = V_in) := by
    constructor
    · intro hV20
      have hV10 : V1 = V0 := by
        apply hyst_le_antisymm hV1_le_V0
        rw [← hV20]
        exact hV2_le_V1
      have hV21 : V2 = V1 := by
        rw [hV20, hV10]
      have hmargin_pos : (0 : F) < G_p - P_0 / (V_in * V_min) := sub_pos_of_lt h_gain
      have hD1_zero :
          m56_stabilizerStepNetDissipation dt G_p G_d P_0 V_in V_min
            ((st1.v_Cd1 + st1.v_Cd0) / 2) ((st1.v_bus1 + st1.v_bus0) / 2) = 0 := by
        have hb1 := hs1.2.1
        change V1 - V0 ≤ _ at hb1
        rw [hV10, sub_self] at hb1
        have hn := hyst_neg_le_neg hb1
        rw [neg_zero, neg_neg] at hn
        exact hyst_le_antisymm hn hs1.2.2.1
      have hD2_zero :
          m56_stabilizerStepNetDissipation dt G_p G_d P_0 V_in V_min
            ((st2.v_Cd1 + st2.v_Cd0) / 2) ((st2.v_bus1 + st2.v_bus0) / 2) = 0 := by
        have hb2 := hs2.2.1
        change V2 - m56_stabilizerLyapunov L_f C_d C_bus I_dc V_in st2.i_Lf0 st2.v_Cd0 st2.v_bus0 ≤ _ at hb2
        rw [hV1_chain, hV21, sub_self] at hb2
        have hn := hyst_neg_le_neg hb2
        rw [neg_zero, neg_neg] at hn
        exact hyst_le_antisymm hn hs2.2.2.1
      unfold m56_stabilizerStepNetDissipation at hD1_zero hD2_zero
      have hsum1 := m56_eq_zero_of_mul_pos_left hdt hD1_zero
      have hparts1 := m56_eq_zero_of_add_nonneg_eq_zero
        (mul_nonneg (le_of_lt hGd) (sq_nonneg _))
        (mul_nonneg (le_of_lt hmargin_pos) (sq_nonneg _)) hsum1
      have hvb_m1 : (st1.v_bus1 + st1.v_bus0) / 2 = V_in :=
        sub_eq_zero_iff.mp (m56_eq_zero_of_sq_eq_zero (m56_eq_zero_of_mul_pos_left hmargin_pos hparts1.2))
      have hvc_m1 : (st1.v_Cd1 + st1.v_Cd0) / 2 = V_in := by
        have hd := sub_eq_zero_iff.mp (m56_eq_zero_of_sq_eq_zero (m56_eq_zero_of_mul_pos_left hGd hparts1.1))
        rw [hvb_m1] at hd
        exact hd.symm
      have hsum2 := m56_eq_zero_of_mul_pos_left hdt hD2_zero
      have hparts2 := m56_eq_zero_of_add_nonneg_eq_zero
        (mul_nonneg (le_of_lt hGd) (sq_nonneg _))
        (mul_nonneg (le_of_lt hmargin_pos) (sq_nonneg _)) hsum2
      have hvb_m2 : (st2.v_bus1 + st2.v_bus0) / 2 = V_in :=
        sub_eq_zero_iff.mp (m56_eq_zero_of_sq_eq_zero (m56_eq_zero_of_mul_pos_left hmargin_pos hparts2.2))
      have hvc_m2 : (st2.v_Cd1 + st2.v_Cd0) / 2 = V_in := by
        have hd := sub_eq_zero_iff.mp (m56_eq_zero_of_sq_eq_zero (m56_eq_zero_of_mul_pos_left hGd hparts2.1))
        rw [hvb_m2] at hd
        exact hd.symm
      have hi1_eq_i0 : st1.i_Lf1 = st1.i_Lf0 := by
        have hind1 := st1.h_ind
        rw [hvb_m1, sub_self, mul_zero] at hind1
        exact sub_eq_zero_iff.mp (m56_eq_zero_of_mul_pos_left hLf hind1)
      have hi2_eq_i1 : st2.i_Lf1 = st2.i_Lf0 := by
        have hind2 := st2.h_ind
        rw [hvb_m2, sub_self, mul_zero] at hind2
        exact sub_eq_zero_iff.mp (m56_eq_zero_of_mul_pos_left hLf hind2)
      have hcd1_zero : st1.i_Cd_mid = 0 := by
        rw [st1.h_rc_damp, hvb_m1, hvc_m1, sub_self, mul_zero]
      have hvc1_eq_vc0 : st1.v_Cd1 = st1.v_Cd0 := by
        have hcd := st1.h_cd
        rw [hcd1_zero, mul_zero] at hcd
        exact sub_eq_zero_iff.mp (m56_eq_zero_of_mul_pos_left hCd hcd)
      have hvc0_eq : st1.v_Cd0 = V_in := by
        have hm := hvc_m1
        rw [hvc1_eq_vc0, ← m56_mul_two st1.v_Cd0, mul_div_cancel_right _ two_ne_zero] at hm
        exact hm
      have hrp1_zero : st1.i_Rp_mid = 0 := by rw [st1.h_rp, hvb_m1, sub_self, mul_zero]
      have hrp2_zero : st2.i_Rp_mid = 0 := by rw [st2.h_rp, hvb_m2, sub_self, mul_zero]
      have hcd2_zero : st2.i_Cd_mid = 0 := by rw [st2.h_rc_damp, hvb_m2, hvc_m2, sub_self, mul_zero]
      have hcpl1_eq : st1.i_CPL_mid = I_dc := by
        apply m56_eq_of_mul_left_cancel (ne_of_gt hVin)
        calc V_in * st1.i_CPL_mid
          _ = ((st1.v_bus1 + st1.v_bus0) / 2) * st1.i_CPL_mid := by rw [hvb_m1]
          _ = P_0 := st1.h_cpl
          _ = V_in * I_dc := st1.h_dc_eq.symm
      have hcpl2_eq : st2.i_CPL_mid = I_dc := by
        apply m56_eq_of_mul_left_cancel (ne_of_gt hVin)
        calc V_in * st2.i_CPL_mid
          _ = ((st2.v_bus1 + st2.v_bus0) / 2) * st2.i_CPL_mid := by rw [hvb_m2]
          _ = P_0 := st2.h_cpl
          _ = V_in * I_dc := st2.h_dc_eq.symm
      have hil_m1 : (st1.i_Lf1 + st1.i_Lf0) / 2 = st1.i_Lf0 := by
        rw [hi1_eq_i0, ← m56_mul_two st1.i_Lf0, mul_div_cancel_right _ two_ne_zero]
      have hil_m2 : (st2.i_Lf1 + st2.i_Lf0) / 2 = st1.i_Lf0 := by
        rw [hi2_eq_i1, h_chain_i, hi1_eq_i0, ← m56_mul_two st1.i_Lf0,
            mul_div_cancel_right _ two_ne_zero]
      have hkcl1 : C_bus * (st1.v_bus1 - st1.v_bus0) = dt * (st1.i_Lf0 - I_dc) := by
        have hk := st1.h_cbus_kcl
        rw [hil_m1, hrp1_zero, add_zero, hcd1_zero, zero_add, hcpl1_eq] at hk
        exact hk
      have hkcl2 : C_bus * (st2.v_bus1 - st2.v_bus0) = dt * (st1.i_Lf0 - I_dc) := by
        have hk := st2.h_cbus_kcl
        rw [hil_m2, hrp2_zero, add_zero, hcd2_zero, zero_add, hcpl2_eq] at hk
        exact hk
      have hdiff_eq : st2.v_bus1 - st1.v_bus1 = st1.v_bus1 - st1.v_bus0 := by
        apply m56_eq_of_mul_left_cancel (ne_of_gt hCbus)
        calc C_bus * (st2.v_bus1 - st1.v_bus1)
          _ = C_bus * (st2.v_bus1 - st2.v_bus0) := by rw [h_chain_vb]
          _ = dt * (st1.i_Lf0 - I_dc) := hkcl2
          _ = C_bus * (st1.v_bus1 - st1.v_bus0) := hkcl1.symm
      have hsum_eq : st2.v_bus1 + st1.v_bus1 = st1.v_bus1 + st1.v_bus0 := by
        have hm1 : st1.v_bus1 + st1.v_bus0 = V_in * 2 :=
          m56_add_eq_mul_two_of_mid_eq hvb_m1
        have hm2_raw : st2.v_bus1 + st2.v_bus0 = V_in * 2 :=
          m56_add_eq_mul_two_of_mid_eq hvb_m2
        have hm2 : st2.v_bus1 + st1.v_bus1 = V_in * 2 := by
          rw [← h_chain_vb]
          exact hm2_raw
        exact hm2.trans hm1.symm
      have h2vb2 : st2.v_bus1 * 2 = st1.v_bus1 * 2 := by
        rw [m56_mul_two st2.v_bus1, m56_mul_two st1.v_bus1]
        calc st2.v_bus1 + st2.v_bus1
          _ = (st2.v_bus1 - st1.v_bus1) + (st2.v_bus1 + st1.v_bus1) := by
              rw [add_comm (st2.v_bus1 - st1.v_bus1) _,
                  sub_eq_add_neg st2.v_bus1 st1.v_bus1,
                  add_add_add_comm st2.v_bus1 st1.v_bus1 st2.v_bus1 (-st1.v_bus1),
                  add_neg_cancel, add_zero]
          _ = (st1.v_bus1 - st1.v_bus0) + (st1.v_bus1 + st1.v_bus0) := by
              rw [hdiff_eq, hsum_eq]
          _ = st1.v_bus1 + st1.v_bus1 := by
              rw [add_comm (st1.v_bus1 - st1.v_bus0) _,
                  sub_eq_add_neg st1.v_bus1 st1.v_bus0,
                  add_add_add_comm st1.v_bus1 st1.v_bus0 st1.v_bus1 (-st1.v_bus0),
                  add_neg_cancel, add_zero]
      have hvb2_eq_vb1 : st2.v_bus1 = st1.v_bus1 :=
        eq_of_mul_right_cancel two_ne_zero h2vb2
      have hvb1_eq : st1.v_bus1 = V_in := by
        have hm2 := hvb_m2
        rw [h_chain_vb, hvb2_eq_vb1, ← m56_mul_two st1.v_bus1,
            mul_div_cancel_right _ two_ne_zero] at hm2
        exact hm2
      have hvb0_eq : st1.v_bus0 = V_in := by
        have hm1 : st1.v_bus1 + st1.v_bus0 = V_in + V_in := by
          rw [← m56_mul_two V_in]
          exact m56_add_eq_mul_two_of_mid_eq hvb_m1
        rw [hvb1_eq] at hm1
        exact add_left_cancel hm1
      have hil0_eq : st1.i_Lf0 = I_dc := by
        rw [hvb1_eq, hvb0_eq, sub_self, mul_zero] at hkcl1
        exact sub_eq_zero_iff.mp (m56_eq_zero_of_mul_pos_left hdt hkcl1.symm)
      exact ⟨hil0_eq, hvc0_eq, hvb0_eq⟩
    · intro heq
      have hV0_zero : V0 = 0 := by
        unfold V0 m56_stabilizerLyapunov sq
        rw [heq.1, heq.2.1, heq.2.2, sub_self I_dc, sub_self V_in,
            mul_zero, mul_zero, mul_zero, mul_zero,
            div_eq_mul_inv 0 2, zero_mul, add_zero, add_zero]
      have hV2_nn : (0 : F) ≤ V2 := by
        unfold V2 m56_stabilizerLyapunov
        exact add_nonneg
          (m56_half_sq_nonneg (le_of_lt hLf) _)
          (add_nonneg
            (m56_half_sq_nonneg (le_of_lt hCd) _)
            (m56_half_sq_nonneg (le_of_lt hCbus) _))
      have hV2_le0 : V2 ≤ 0 := by
        rw [← hV0_zero]
        exact hV2_le_V0
      rw [hV0_zero]
      exact hyst_le_antisymm hV2_le0 hV2_nn
  refine ⟨hV2_le_V0, h_eq_iff, ?_⟩
  intro h_neq
  cases (le_iff_lt_or_eq V2 V0).mp hV2_le_V0 with
  | inl hlt => exact hlt
  | inr heq => exact False.elim (h_neq (h_eq_iff.mp heq))

/-- **Theorem 56.11 (`invented_zero_dc_loss_cpl_trajectory_contraction`)**:
    **`K`-Step Variable-`dt` Trajectory Contraction & Uniform Bus/Inductor Excursion Bound**:
    Over ANY `K : Nat` steps with variable time steps `dt k > 0`, `V_min ≤ v_bus_mid k`, and
    `P_0 / (V_in * V_min) < G_p` (`0 < L_f, 0 < C_d, 0 < C_bus, 0 < G_d`):
    1. Cumulative guaranteed net dissipation obeys
       `V_Lyap(K) + cumTrajectorySum D_min K ≤ V_Lyap(0)`,
    2. `V_Lyap(K) ≤ V_Lyap(0)` (global Lyapunov non-increase across arbitrary variable `dt k`),
    3. Both the bus voltage excursion and filter inductor current excursion remain uniformly bounded:
       `(C_bus * sq (v_bus K - V_in)) / 2 ≤ V_Lyap(0)` and
       `(L_f * sq (i_Lf K - I_dc)) / 2 ≤ V_Lyap(0)`. -/
theorem invented_zero_dc_loss_cpl_trajectory_contraction
    {L_f C_d C_bus G_p G_d V_in P_0 I_dc V_min : F}
    (hLf : (0 : F) < L_f) (hCd : (0 : F) < C_d) (hCbus : (0 : F) < C_bus)
    (hP : (0 : F) < P_0) (hVin : (0 : F) < V_in) (hVmin : (0 : F) < V_min)
    (hGd : (0 : F) < G_d) (h_gain : P_0 / (V_in * V_min) < G_p)
    (K : Nat)
    (dt i_Lf v_Cd v_bus i_Rp_mid i_Cd_mid i_CPL_mid : Nat → F)
    (hdt : ∀ k : Nat, (0 : F) < dt k)
    (h_step : ∀ k : Nat,
      ∃ st : m56_ZeroDCLossCPLStabilizerStep L_f C_d C_bus G_p G_d V_in P_0 I_dc (dt k),
        st.i_Lf0 = i_Lf k ∧ st.i_Lf1 = i_Lf (k + 1) ∧
        st.v_Cd0 = v_Cd k ∧ st.v_Cd1 = v_Cd (k + 1) ∧
        st.v_bus0 = v_bus k ∧ st.v_bus1 = v_bus (k + 1) ∧
        st.i_Rp_mid = i_Rp_mid k ∧ st.i_Cd_mid = i_Cd_mid k ∧
        st.i_CPL_mid = i_CPL_mid k ∧
        V_min ≤ (st.v_bus1 + st.v_bus0) / 2) :
    let V : Nat → F := fun k =>
      m56_stabilizerLyapunov L_f C_d C_bus I_dc V_in (i_Lf k) (v_Cd k) (v_bus k)
    let D_min : Nat → F := fun k =>
      m56_stabilizerStepNetDissipation (dt k) G_p G_d P_0 V_in V_min
        ((v_Cd (k + 1) + v_Cd k) / 2) ((v_bus (k + 1) + v_bus k) / 2)
    V K + cumTrajectorySum D_min K ≤ V 0 ∧
    (0 : F) ≤ cumTrajectorySum D_min K ∧
    V K ≤ V 0 ∧
    (C_bus * sq (v_bus K - V_in)) / 2 ≤ V 0 ∧
    (L_f * sq (i_Lf K - I_dc)) / 2 ≤ V 0 := by
  let V : Nat → F := fun k =>
    m56_stabilizerLyapunov L_f C_d C_bus I_dc V_in (i_Lf k) (v_Cd k) (v_bus k)
  let D_min : Nat → F := fun k =>
    m56_stabilizerStepNetDissipation (dt k) G_p G_d P_0 V_in V_min
      ((v_Cd (k + 1) + v_Cd k) / 2) ((v_bus (k + 1) + v_bus k) / 2)
  have h_ind : ∀ n : Nat, V n + cumTrajectorySum D_min n ≤ V 0 ∧ (0 : F) ≤ cumTrajectorySum D_min n := by
    intro n
    induction n with
    | zero =>
      show V 0 + 0 ≤ V 0 ∧ (0 : F) ≤ 0
      rw [add_zero]
      exact ⟨le_refl (V 0), le_refl 0⟩
    | succ k ih =>
      cases h_step k with
      | intro st hst =>
        have hlyap :=
          invented_zero_dc_loss_cpl_bus_lyapunov_stability
            hP hVin hVmin (hdt k) hGd h_gain st hst.2.2.2.2.2.2.2.2.2
        have hVk1 :
            m56_stabilizerLyapunov L_f C_d C_bus I_dc V_in st.i_Lf1 st.v_Cd1 st.v_bus1 =
              V (k + 1) := by
          unfold V
          rw [hst.2.1, hst.2.2.2.1, hst.2.2.2.2.2.1]
        have hVk0 :
            m56_stabilizerLyapunov L_f C_d C_bus I_dc V_in st.i_Lf0 st.v_Cd0 st.v_bus0 =
              V k := by
          unfold V
          rw [hst.1, hst.2.2.1, hst.2.2.2.2.1]
        have hDk :
            m56_stabilizerStepNetDissipation (dt k) G_p G_d P_0 V_in V_min
              ((st.v_Cd1 + st.v_Cd0) / 2) ((st.v_bus1 + st.v_bus0) / 2) = D_min k := by
          unfold D_min
          rw [hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2.1]
        have hstep_le : V (k + 1) + D_min k ≤ V k := by
          have hb := hlyap.2.1
          change m56_stabilizerLyapunov L_f C_d C_bus I_dc V_in st.i_Lf1 st.v_Cd1 st.v_bus1 -
              m56_stabilizerLyapunov L_f C_d C_bus I_dc V_in st.i_Lf0 st.v_Cd0 st.v_bus0 ≤
            -(m56_stabilizerStepNetDissipation (dt k) G_p G_d P_0 V_in V_min
              ((st.v_Cd1 + st.v_Cd0) / 2) ((st.v_bus1 + st.v_bus0) / 2)) at hb
          rw [hVk1, hVk0, hDk] at hb
          have hadd := hyst_add_le_add hb (le_refl (V k + D_min k))
          have hl : (V (k + 1) - V k) + (V k + D_min k) = V (k + 1) + D_min k := by
            rw [← add_assoc (V (k + 1) - V k) (V k) (D_min k), sub_add_cancel]
          have hr : (-(D_min k)) + (V k + D_min k) = V k := by
            rw [add_comm (V k) (D_min k), ← add_assoc (-(D_min k)) (D_min k) (V k),
                neg_add_cancel, zero_add]
          rw [hl, hr] at hadd
          exact hadd
        have hD_nn : (0 : F) ≤ D_min k := by
          have hnn := hlyap.2.2.1
          rw [hDk] at hnn
          exact hnn
        have h_next : V (k + 1) + cumTrajectorySum D_min (k + 1) ≤ V 0 := by
          show V (k + 1) + (cumTrajectorySum D_min k + D_min k) ≤ V 0
          have h_rearr :
              V (k + 1) + (cumTrajectorySum D_min k + D_min k) =
                (V (k + 1) + D_min k) + cumTrajectorySum D_min k := by
            rw [add_comm (cumTrajectorySum D_min k) (D_min k), ← add_assoc]
          rw [h_rearr]
          exact hyst_le_trans (hyst_add_le_add hstep_le (le_refl _)) ih.1
        exact ⟨h_next, add_nonneg ih.2 hD_nn⟩
  have hK := h_ind K
  have hVK_le : V K ≤ V 0 := by
    have h1 : V K + 0 ≤ V K + cumTrajectorySum D_min K :=
      hyst_add_le_add (le_refl (V K)) hK.2
    rw [add_zero] at h1
    exact hyst_le_trans h1 hK.1
  have hLf_nn : (0 : F) ≤ (L_f * sq (i_Lf K - I_dc)) / 2 :=
    m56_half_sq_nonneg (le_of_lt hLf) _
  have hCd_nn : (0 : F) ≤ (C_d * sq (v_Cd K - V_in)) / 2 :=
    m56_half_sq_nonneg (le_of_lt hCd) _
  have hCb_nn : (0 : F) ≤ (C_bus * sq (v_bus K - V_in)) / 2 :=
    m56_half_sq_nonneg (le_of_lt hCbus) _
  have hCb_le_VK : (C_bus * sq (v_bus K - V_in)) / 2 ≤ V K := by
    unfold V m56_stabilizerLyapunov
    have h0 :
        0 + (0 + (C_bus * sq (v_bus K - V_in)) / 2) ≤
          (L_f * sq (i_Lf K - I_dc)) / 2 +
            ((C_d * sq (v_Cd K - V_in)) / 2 + (C_bus * sq (v_bus K - V_in)) / 2) :=
      hyst_add_le_add hLf_nn (hyst_add_le_add hCd_nn (le_refl _))
    rw [zero_add, zero_add] at h0
    exact h0
  have hLf_le_VK : (L_f * sq (i_Lf K - I_dc)) / 2 ≤ V K := by
    unfold V m56_stabilizerLyapunov
    have h0 :
        (L_f * sq (i_Lf K - I_dc)) / 2 + 0 ≤
          (L_f * sq (i_Lf K - I_dc)) / 2 +
            ((C_d * sq (v_Cd K - V_in)) / 2 + (C_bus * sq (v_bus K - V_in)) / 2) :=
      hyst_add_le_add (le_refl _) (add_nonneg hCd_nn hCb_nn)
    rw [add_zero] at h0
    exact h0
  exact ⟨hK.1, hK.2, hVK_le, hyst_le_trans hCb_le_VK hVK_le, hyst_le_trans hLf_le_VK hVK_le⟩

/-! ### Part 4: Exact Dual Zobel Series-Shunt Impedance Duality & All-Frequency Middlebrook Envelope -/

/-- Real part of the series `L_f || R_0` filter impedance `Z_series(jω) = (jω L_f R_0)/(R_0 + jω L_f)`
    (well-defined for ALL `ω : F`, including `ω = 0`):
    `Re Z_series(ω) = (sq (ω * L_f) * R_0) / (sq R_0 + sq (ω * L_f))`. -/
def m56_seriesParallelRLImpedanceRe (R_0 L_f w : F) : F :=
  (sq (w * L_f) * R_0) / (sq R_0 + sq (w * L_f))

/-- Imaginary part of the series `L_f || R_0` filter impedance `Z_series(jω)`:
    `Im Z_series(ω) = ((w * L_f) * sq R_0) / (sq R_0 + sq (w * L_f))`. -/
def m56_seriesParallelRLImpedanceIm (R_0 L_f w : F) : F :=
  ((w * L_f) * sq R_0) / (sq R_0 + sq (w * L_f))

/-- Real part of the AC-coupled shunt `R_d - C_d` damper admittance `Y_shunt(jω) = jω C_d / (1 + jω R_d C_d)`
    (well-defined for ALL `ω : F`, including `ω = 0`):
    `Re Y_shunt(ω) = (sq (w * C_d) * R_d) / (1 + sq (w * (R_d * C_d)))`. -/
def m56_shuntSeriesRCAdmittanceRe (R_d C_d w : F) : F :=
  (sq (w * C_d) * R_d) / (1 + sq (w * (R_d * C_d)))

/-- Imaginary part of the AC-coupled shunt `R_d - C_d` damper admittance `Y_shunt(jω)`:
    `Im Y_shunt(ω) = (w * C_d) / (1 + sq (w * (R_d * C_d)))`. -/
def m56_shuntSeriesRCAdmittanceIm (R_d C_d w : F) : F :=
  (w * C_d) / (1 + sq (w * (R_d * C_d)))

/-- Real part of total composite DC-bus admittance `Y_bus(jω)` (including parallel `L_f || R_p`,
    shunt `R_d - C_d`, and ANY downstream bus capacitance `C_bus`):
    `Re Y_bus(ω) = (1 / R_p) + Re Y_shunt(ω)`. -/
def m56_stabilizerBusAdmittanceRe (R_p R_d C_d w : F) : F :=
  (1 / R_p) + m56_shuntSeriesRCAdmittanceRe R_d C_d w

/-- Imaginary part of total composite DC-bus admittance `Y_bus(jω)` for `ω ≠ 0`:
    `Im Y_bus(ω) = w * C_bus + Im Y_shunt(ω) - 1 / (w * L_f)`. -/
def m56_stabilizerBusAdmittanceIm (L_f R_d C_d C_bus w : F) : F :=
  (w * C_bus + m56_shuntSeriesRCAdmittanceIm R_d C_d w) - (1 / (w * L_f))

/-- Squared magnitude `|Y_bus(jω)|² = (Re Y_bus)² + (Im Y_bus)²` of composite DC-bus admittance. -/
def m56_stabilizerBusAdmittanceSqMag (R_p L_f R_d C_d C_bus w : F) : F :=
  sq (m56_stabilizerBusAdmittanceRe R_p R_d C_d w) +
    sq (m56_stabilizerBusAdmittanceIm L_f R_d C_d C_bus w)

/-- Squared magnitude `|Z_bus(jω)|² = 1 / |Y_bus(jω)|²` of composite DC-bus output impedance. -/
def m56_stabilizerBusImpedanceSqMag (R_p L_f R_d C_d C_bus w : F) : F :=
  1 / m56_stabilizerBusAdmittanceSqMag R_p L_f R_d C_d C_bus w

/-- **Theorem 56.12 (`invented_dual_zobel_middlebrook_bus_impedance_bound`)**:
    **Exact Dual Zobel Impedance Duality & Unconditional All-Frequency Middlebrook Envelope**:
    1. **Exact `sq R_0`-Duality (`L_f = sq R_0 * C_d`)**: For **every** frequency `w : F` (including
       DC `w = 0`), the series `(L_f || R_0)` impedance and shunt `(R_0 - C_d)` admittance satisfy
       `Z_series(j w) = sq R_0 · Y_shunt(j w)` in both real and imaginary components
       (`Z_series(j w) · Z_shunt(j w) = sq R_0`),
    2. **Brune Passivity Floor & Two-Octave Conductance Window**: Under `R_p = R_0, R_d = R_0`
       (`0 < R_0, 0 < C_d`), `1 / R_0 ≤ Re Y_bus(w) < 2 / R_0` across all `w : F`,
    3. **Unconditional Middlebrook Impedance Bound (`|Z_bus(j w)|² ≤ sq R_p`)**: For ANY general
       positive components `0 < R_p, 0 < R_d, 0 < C_d`, ANY inductance `L_f`, ANY frequency `w`,
       and **ANY arbitrary unknown downstream bus decoupling capacitance `C_bus : F`**,
       `m56_stabilizerBusImpedanceSqMag R_p L_f R_d C_d C_bus w ≤ sq R_p` — eliminating `LC`
       resonant impedance spikes without paying a single microwatt of DC static loss! -/
theorem invented_dual_zobel_middlebrook_bus_impedance_bound
    {R_0 R_p L_f R_d C_d C_bus w : F}
    (hR0 : (0 : F) < R_0) (hRp : (0 : F) < R_p) (hRd : (0 : F) < R_d) (hCd : (0 : F) < C_d) :
    (L_f = sq R_0 * C_d →
      m56_seriesParallelRLImpedanceRe R_0 L_f w = sq R_0 * m56_shuntSeriesRCAdmittanceRe R_0 C_d w ∧
      m56_seriesParallelRLImpedanceIm R_0 L_f w = sq R_0 * m56_shuntSeriesRCAdmittanceIm R_0 C_d w) ∧
    (1 / R_0 ≤ m56_stabilizerBusAdmittanceRe R_0 R_0 C_d w ∧
      (w ≠ 0 → 1 / R_0 < m56_stabilizerBusAdmittanceRe R_0 R_0 C_d w) ∧
      m56_stabilizerBusAdmittanceRe R_0 R_0 C_d w < 2 / R_0) ∧
    m56_stabilizerBusImpedanceSqMag R_p L_f R_d C_d C_bus w ≤ sq R_p := by
  have hR0_ne : R_0 ≠ 0 := ne_of_gt hR0
  have hsqR0_pos : (0 : F) < sq R_0 := sq_pos_of_ne_zero hR0_ne
  have hsqR0_ne : sq R_0 ≠ 0 := ne_of_gt hsqR0_pos
  have hden0_pos : (0 : F) < 1 + sq (w * (R_0 * C_d)) :=
    add_pos_of_pos_of_nonneg OrderedField.zero_lt_one (sq_nonneg _)
  have hden0_ne : 1 + sq (w * (R_0 * C_d)) ≠ 0 := ne_of_gt hden0_pos
  refine ⟨?_, ?_, ?_⟩
  · intro h_zobel
    have hwLf : w * L_f = R_0 * (w * (R_0 * C_d)) := by
      rw [h_zobel]
      unfold sq
      calc w * ((R_0 * R_0) * C_d)
        _ = (w * R_0) * (R_0 * C_d) := by rw [← mul_assoc w (R_0 * R_0) C_d, ← mul_assoc w R_0 R_0, mul_assoc (w * R_0) R_0 C_d]
        _ = (R_0 * w) * (R_0 * C_d) := by rw [mul_comm w R_0]
        _ = R_0 * (w * (R_0 * C_d)) := mul_assoc R_0 w (R_0 * C_d)
    have hsq_wLf : sq (w * L_f) = sq R_0 * sq (w * (R_0 * C_d)) := by
      rw [hwLf]
      unfold sq
      exact mul_mul_mul_comm R_0 (w * (R_0 * C_d)) R_0 (w * (R_0 * C_d))
    have hden_factor : sq R_0 + sq (w * L_f) = sq R_0 * (1 + sq (w * (R_0 * C_d))) := by
      rw [hsq_wLf, mul_add (sq R_0) 1 _, mul_one]
    have hdenL_ne : sq R_0 + sq (w * L_f) ≠ 0 := by
      rw [hden_factor]
      exact mul_ne_zero hsqR0_ne hden0_ne
    constructor
    · unfold m56_seriesParallelRLImpedanceRe m56_shuntSeriesRCAdmittanceRe
      apply Eq.symm
      apply (eq_div_iff_mul_eq hdenL_ne).mpr
      rw [hden_factor]
      calc (sq R_0 * (1 + sq (w * (R_0 * C_d)))) *
            (sq R_0 * ((sq (w * C_d) * R_0) / (1 + sq (w * (R_0 * C_d)))))
        _ = (sq R_0 * sq R_0) *
              ((1 + sq (w * (R_0 * C_d))) * ((sq (w * C_d) * R_0) / (1 + sq (w * (R_0 * C_d))))) :=
            mul_mul_mul_comm _ _ _ _
        _ = (sq R_0 * sq R_0) * (sq (w * C_d) * R_0) := by
            rw [mul_div_cancel_left _ hden0_ne]
        _ = (sq R_0 * (sq R_0 * sq (w * C_d))) * R_0 := by
            rw [← mul_assoc (sq R_0 * sq R_0) (sq (w * C_d)) R_0,
                mul_assoc (sq R_0) (sq R_0) (sq (w * C_d))]
        _ = (sq R_0 * sq (w * (R_0 * C_d))) * R_0 := by
            have hrc_sq : sq R_0 * sq (w * C_d) = sq (w * (R_0 * C_d)) := by
              unfold sq
              calc (R_0 * R_0) * ((w * C_d) * (w * C_d))
                _ = (R_0 * (w * C_d)) * (R_0 * (w * C_d)) := mul_mul_mul_comm _ _ _ _
                _ = (w * (R_0 * C_d)) * (w * (R_0 * C_d)) := by
                    rw [← mul_assoc R_0 w C_d, mul_comm R_0 w, mul_assoc w R_0 C_d]
            rw [hrc_sq]
        _ = sq (w * L_f) * R_0 := by rw [← hsq_wLf]
    · unfold m56_seriesParallelRLImpedanceIm m56_shuntSeriesRCAdmittanceIm
      apply Eq.symm
      apply (eq_div_iff_mul_eq hdenL_ne).mpr
      rw [hden_factor]
      calc (sq R_0 * (1 + sq (w * (R_0 * C_d)))) *
            (sq R_0 * ((w * C_d) / (1 + sq (w * (R_0 * C_d)))))
        _ = (sq R_0 * sq R_0) * ((1 + sq (w * (R_0 * C_d))) * ((w * C_d) / (1 + sq (w * (R_0 * C_d))))) :=
            mul_mul_mul_comm _ _ _ _
        _ = (sq R_0 * sq R_0) * (w * C_d) := by rw [mul_div_cancel_left _ hden0_ne]
        _ = (sq R_0 * (w * C_d)) * sq R_0 := by
            rw [mul_comm (sq R_0 * sq R_0) _, ← mul_assoc (w * C_d) (sq R_0) (sq R_0),
                mul_comm (w * C_d) (sq R_0)]
        _ = (w * L_f) * sq R_0 := by
            rw [h_zobel]
            have hl : sq R_0 * (w * C_d) = w * (sq R_0 * C_d) := by
              rw [← mul_assoc (sq R_0) w C_d, mul_comm (sq R_0) w, mul_assoc w (sq R_0) C_d]
            rw [hl]
  · unfold m56_stabilizerBusAdmittanceRe m56_shuntSeriesRCAdmittanceRe
    have hsh_nn : (0 : F) ≤ (sq (w * C_d) * R_0) / (1 + sq (w * (R_0 * C_d))) := by
      rw [div_eq_mul_inv]
      exact mul_nonneg
        (mul_nonneg (sq_nonneg _) (le_of_lt hR0))
        (le_of_lt (inv_pos hden0_pos))
    have h_low : 1 / R_0 ≤ 1 / R_0 + (sq (w * C_d) * R_0) / (1 + sq (w * (R_0 * C_d))) := by
      have h0 : 1 / R_0 + 0 ≤ 1 / R_0 + (sq (w * C_d) * R_0) / (1 + sq (w * (R_0 * C_d))) :=
        hyst_add_le_add (le_refl _) hsh_nn
      rw [add_zero] at h0
      exact h0
    have h_high : 1 / R_0 + (sq (w * C_d) * R_0) / (1 + sq (w * (R_0 * C_d))) < 2 / R_0 := by
      have h2div : 2 / R_0 = 1 / R_0 + 1 / R_0 := by
        show (1 + 1) / R_0 = 1 / R_0 + 1 / R_0
        rw [div_eq_mul_inv, add_mul, ← div_eq_mul_inv]
      rw [h2div]
      apply OrderedField.add_lt_add_left _ (1 / R_0)
      have h_sub_pos :
          (0 : F) < 1 / R_0 - (sq (w * C_d) * R_0) / (1 + sq (w * (R_0 * C_d))) := by
        have h_id :
            1 / R_0 - (sq (w * C_d) * R_0) / (1 + sq (w * (R_0 * C_d))) =
              1 / (R_0 * (1 + sq (w * (R_0 * C_d)))) := by
          have hRden_pos : (0 : F) < R_0 * (1 + sq (w * (R_0 * C_d))) :=
            OrderedField.mul_pos hR0 hden0_pos
          have hRden_ne : R_0 * (1 + sq (w * (R_0 * C_d))) ≠ 0 := ne_of_gt hRden_pos
          apply (eq_div_iff_mul_eq hRden_ne).mpr
          rw [mul_sub]
          have ht1 : (R_0 * (1 + sq (w * (R_0 * C_d)))) * (1 / R_0) = 1 + sq (w * (R_0 * C_d)) := by
            rw [mul_comm R_0 _, mul_assoc, mul_div_cancel_left 1 hR0_ne, mul_one]
          have ht2 :
              (R_0 * (1 + sq (w * (R_0 * C_d)))) *
                  ((sq (w * C_d) * R_0) / (1 + sq (w * (R_0 * C_d)))) =
                sq (w * (R_0 * C_d)) := by
            rw [mul_assoc R_0 _ _, mul_div_cancel_left _ hden0_ne]
            unfold sq
            calc R_0 * (((w * C_d) * (w * C_d)) * R_0)
              _ = (R_0 * (w * C_d)) * ((w * C_d) * R_0) := by
                  rw [← mul_assoc R_0 ((w * C_d) * (w * C_d)) R_0,
                      ← mul_assoc R_0 (w * C_d) (w * C_d), mul_assoc (R_0 * (w * C_d)) (w * C_d) R_0]
              _ = (w * (R_0 * C_d)) * (w * (R_0 * C_d)) := by
                  rw [mul_comm (w * C_d) R_0, ← mul_assoc R_0 w C_d, mul_comm R_0 w, mul_assoc w R_0 C_d]
          rw [ht1, ht2, add_sub_cancel]
        rw [h_id]
        exact div_pos OrderedField.zero_lt_one (OrderedField.mul_pos hR0 hden0_pos)
      exact lt_of_sub_pos h_sub_pos
    have h_strict :
        w ≠ 0 → 1 / R_0 < 1 / R_0 + (sq (w * C_d) * R_0) / (1 + sq (w * (R_0 * C_d))) := by
      intro hw
      have hwCd_ne : w * C_d ≠ 0 := mul_ne_zero hw (ne_of_gt hCd)
      have hsh_pos : (0 : F) < (sq (w * C_d) * R_0) / (1 + sq (w * (R_0 * C_d))) :=
        div_pos (OrderedField.mul_pos (sq_pos_of_ne_zero hwCd_ne) hR0) hden0_pos
      have h0 := OrderedField.add_lt_add_left hsh_pos (1 / R_0)
      rw [add_zero] at h0
      exact h0
    exact ⟨h_low, h_strict, h_high⟩
  · unfold m56_stabilizerBusImpedanceSqMag m56_stabilizerBusAdmittanceSqMag
      m56_stabilizerBusAdmittanceRe m56_shuntSeriesRCAdmittanceRe
    have hden_d_pos : (0 : F) < 1 + sq (w * (R_d * C_d)) :=
      add_pos_of_pos_of_nonneg OrderedField.zero_lt_one (sq_nonneg _)
    have hsh_d_nn : (0 : F) ≤ (sq (w * C_d) * R_d) / (1 + sq (w * (R_d * C_d))) := by
      rw [div_eq_mul_inv]
      exact mul_nonneg
        (mul_nonneg (sq_nonneg _) (le_of_lt hRd))
        (le_of_lt (inv_pos hden_d_pos))
    have hGp_pos : (0 : F) < 1 / R_p := div_pos OrderedField.zero_lt_one hRp
    have hRe_ge : 1 / R_p ≤ 1 / R_p + (sq (w * C_d) * R_d) / (1 + sq (w * (R_d * C_d))) := by
      have h0 : 1 / R_p + 0 ≤ 1 / R_p + (sq (w * C_d) * R_d) / (1 + sq (w * (R_d * C_d))) :=
        hyst_add_le_add (le_refl _) hsh_d_nn
      rw [add_zero] at h0
      exact h0
    have hsqGp_pos : (0 : F) < sq (1 / R_p) := sq_pos_of_ne_zero (ne_of_gt hGp_pos)
    have hsqRe_ge :
        sq (1 / R_p) ≤ sq (1 / R_p + (sq (w * C_d) * R_d) / (1 + sq (w * (R_d * C_d)))) :=
      m56_sq_le_sq_of_nonneg_le (le_of_lt hGp_pos) hRe_ge
    have hYsq_ge :
        sq (1 / R_p) ≤
          sq (1 / R_p + (sq (w * C_d) * R_d) / (1 + sq (w * (R_d * C_d)))) +
            sq (m56_stabilizerBusAdmittanceIm L_f R_d C_d C_bus w) := by
      have h0 :
          sq (1 / R_p + (sq (w * C_d) * R_d) / (1 + sq (w * (R_d * C_d)))) + 0 ≤
            sq (1 / R_p + (sq (w * C_d) * R_d) / (1 + sq (w * (R_d * C_d)))) +
              sq (m56_stabilizerBusAdmittanceIm L_f R_d C_d C_bus w) :=
        hyst_add_le_add (le_refl _) (sq_nonneg _)
      rw [add_zero] at h0
      exact hyst_le_trans hsqRe_ge h0
    have h_inv_bound :
        1 / (sq (1 / R_p + (sq (w * C_d) * R_d) / (1 + sq (w * (R_d * C_d)))) +
          sq (m56_stabilizerBusAdmittanceIm L_f R_d C_d C_bus w)) ≤
        1 / sq (1 / R_p) :=
      m56_div_le_div_of_pos_left (le_of_lt OrderedField.zero_lt_one) hsqGp_pos hYsq_ge
    have h_recip_sq : 1 / sq (1 / R_p) = sq R_p := by
      apply Eq.symm
      apply (eq_div_iff_mul_eq (ne_of_gt hsqGp_pos)).mpr
      unfold sq
      calc ((1 / R_p) * (1 / R_p)) * (R_p * R_p)
        _ = ((1 / R_p) * R_p) * ((1 / R_p) * R_p) := mul_mul_mul_comm _ _ _ _
        _ = 1 * 1 := by rw [div_mul_cancel 1 (ne_of_gt hRp)]
        _ = 1 := mul_one 1
    rw [h_recip_sq] at h_inv_bound
    exact h_inv_bound

end ConstantInputImpedanceNegativeResistanceStabilizerModule
