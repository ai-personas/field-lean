/-! ## Module 83: Shattering Passive Kelvin Cable Attenuation & Von-Neumann Memory-Compute Separation via Active Nagumo–Hodgkin–Huxley Action-Potential Solitons & One-Shot In-Memory Memristive `STDP` Crossbars (`Init`-Only, Zero `Classical.choice`) -/

section NeuromorphicHodgkinHuxleyActionPotentialSolitonAndMemristiveSTDPModule

variable {F : Type u} [OrderedField F]

private theorem m83_two_mul (x : F) : (2 : F) * x = x + x := by
  calc (2 : F) * x
    _ = ((1 : F) + 1) * x := rfl
    _ = (1 : F) * x + (1 : F) * x := add_mul 1 1 x
    _ = x + x := by rw [one_mul]

private theorem m83_add_le_add_left {a b : F} (h : a ≤ b) (c : F) : c + a ≤ c + b := by
  cases (le_iff_lt_or_eq a b).mp h with
  | inl hlt => exact le_of_lt (OrderedField.add_lt_add_left hlt c)
  | inr heq => rw [heq]; exact le_refl _

/-- Cubic Nagumo / Hodgkin–Huxley active ion-channel membrane current:
    `i_ion(v) = g_ion * (v * ((v - V_th) * (v - V_pk)))`
    with resting state `0`, all-or-none threshold `V_th`, and action-potential peak `V_pk` (`0 < V_th < V_pk`). -/
def m83IonCurrent (g_ion V_th V_pk v : F) : F :=
  g_ion * (v * ((v - V_th) * (v - V_pk)))

/-- Parallel Ohm + KCL column output current of an `R × C` passive memristor crossbar `G`:
    `I_col(c) = ∑_{r < R} G(r, c) * V_row(r)`. -/
def m83CrossbarColCurrent (R C : Nat) (G : Fin R → Fin C → F) (V_row : Fin R → F) (c : Fin C) : F :=
  finSum R (fun r => G r c * V_row r)

/-- Parallel outer-product Hebbian / `STDP` in-memory conductance update:
    `G_new(r, c) = G(r, c) + eta * (u(r) * err(c))`. -/
def m83HebbianUpdate (R C : Nat) (G : Fin R → Fin C → F)
    (eta : F) (u : Fin R → F) (err : Fin C → F) : Fin R → Fin C → F :=
  fun r c => G r c + eta * (u r * err c)

/-- **Theorem 83.1 (Passive Kelvin Leaky Submarine/Axon Cable Strict Spatial Attenuation No-Go)**:
    In any passive leaky cable (`G_s > 0` axial conductance, `G_leak > 0` shunt membrane leak):
    1. At any interior node `v_1` flanked by grounded neighbors (`v_0 = V_in > 0`, `v_2 = 0`),
       KCL `(G_s * (v_1 - V_in)) + (G_s * (v_1 - 0)) + G_leak * v_1 = 0` forces strict voltage drop
       `0 < v_1 = (G_s / (2 * G_s + G_leak)) * V_in < V_in / 2 < V_in`,
    2. Along any decaying spatial cable mode `v (k + 1) = r * v k` (`0 < r < 1`), signal energy
       `sq (v (k + 1)) < sq (v k)` decays strictly at every segment (`v k ≠ 0`) — passive cables
       can NEVER regenerate long-distance action potentials! -/
theorem invented_m83_passive_kelvin_axon_cable_strict_spatial_attenuation_nogo
    {G_s G_leak V_in r : F}
    (hGs : (0 : F) < G_s) (hGl : (0 : F) < G_leak) (hVin : (0 : F) < V_in)
    (hr_pos : (0 : F) < r) (hr_lt1 : r < 1) :
    let v_1 := (G_s / (2 * G_s + G_leak)) * V_in
    (G_s * (v_1 - V_in) + G_s * v_1 + G_leak * v_1 = 0) ∧
    (0 : F) < v_1 ∧
    v_1 < V_in / 2 ∧
    (∀ v_k : F, v_k ≠ 0 → sq (r * v_k) < sq v_k) := by
  dsimp only
  have h2Gs : (0 : F) < 2 * G_s := OrderedField.mul_pos two_pos hGs
  have h_den_pos : (0 : F) < 2 * G_s + G_leak := add_pos h2Gs hGl
  have h_den_ne : 2 * G_s + G_leak ≠ 0 := ne_of_gt h_den_pos
  have h_kcl :
      G_s * (((G_s / (2 * G_s + G_leak)) * V_in) - V_in) +
        G_s * ((G_s / (2 * G_s + G_leak)) * V_in) +
        G_leak * ((G_s / (2 * G_s + G_leak)) * V_in) = 0 := by
    rw [mul_sub G_s _ V_in,
        sub_eq_add_neg (G_s * ((G_s / (2 * G_s + G_leak)) * V_in)) (G_s * V_in),
        add_assoc (G_s * ((G_s / (2 * G_s + G_leak)) * V_in)) (-(G_s * V_in)) _,
        add_comm (-(G_s * V_in)) _,
        ← add_assoc (G_s * ((G_s / (2 * G_s + G_leak)) * V_in)) _ (-(G_s * V_in)),
        ← add_mul G_s G_s _, ← m83_two_mul G_s,
        add_assoc ((2 * G_s) * _) (-(G_s * V_in)) _,
        add_comm (-(G_s * V_in)) _,
        ← add_assoc ((2 * G_s) * _) (G_leak * _) (-(G_s * V_in)),
        ← add_mul (2 * G_s) G_leak _,
        ← mul_assoc (2 * G_s + G_leak) _ V_in,
        mul_comm (2 * G_s + G_leak) (G_s / (2 * G_s + G_leak)),
        div_mul_cancel _ h_den_ne,
        add_neg_cancel]
  have hv1_pos : (0 : F) < (G_s / (2 * G_s + G_leak)) * V_in :=
    OrderedField.mul_pos (div_pos hGs h_den_pos) hVin
  have hv1_lt_half : (G_s / (2 * G_s + G_leak)) * V_in < V_in / 2 := by
    have h_ratio_lt : G_s / (2 * G_s + G_leak) < (1 : F) / 2 := by
      have h1 : G_s * 2 < (2 * G_s + G_leak) * 1 := by
        rw [mul_one, mul_comm G_s 2]
        have h0 := OrderedField.add_lt_add_left hGl (2 * G_s)
        rw [add_zero] at h0
        exact h0
      have h2 : (G_s / (2 * G_s + G_leak)) * ((2 * G_s + G_leak) * 2) <
          ((1 : F) / 2) * ((2 * G_s + G_leak) * 2) := by
        rw [← mul_assoc (G_s / (2 * G_s + G_leak)) _ 2,
            div_mul_cancel _ h_den_ne,
            mul_comm (2 * G_s + G_leak) 2,
            ← mul_assoc ((1 : F) / 2) 2 (2 * G_s + G_leak),
            div_mul_cancel _ two_ne_zero]
        rw [mul_one] at h1
        rw [one_mul]
        exact h1
      have h_prod_pos : (0 : F) < (2 * G_s + G_leak) * 2 := OrderedField.mul_pos h_den_pos two_pos
      have h_prod_ne : (2 * G_s + G_leak) * 2 ≠ 0 := ne_of_gt h_prod_pos
      have h3 := mul_lt_mul_of_pos_right h2 (inv_pos h_prod_pos)
      rw [mul_assoc (G_s / (2 * G_s + G_leak)) _ _, mul_inv_cancel h_prod_ne, mul_one,
          mul_assoc ((1 : F) / 2) _ _, mul_inv_cancel h_prod_ne, mul_one] at h3
      exact h3
    have h4 := mul_lt_mul_of_pos_right h_ratio_lt hVin
    have h_rhs : ((1 : F) / 2) * V_in = V_in / 2 := by
      apply eq_of_mul_right_cancel two_ne_zero
      rw [mul_comm ((1 : F) / 2) V_in, mul_assoc V_in ((1 : F) / 2) 2,
          div_mul_cancel _ two_ne_zero, mul_one, div_mul_cancel _ two_ne_zero]
    rw [h_rhs] at h4
    exact h4
  have h_decay : ∀ v_k : F, v_k ≠ 0 → sq (r * v_k) < sq v_k := by
    intro v_k hvk
    have hr2 : sq r < 1 := by
      unfold sq
      have h1 := mul_lt_mul_of_pos_right hr_lt1 hr_pos
      rw [one_mul] at h1
      exact OrderedField.lt_trans h1 hr_lt1
    have h_mul : sq (r * v_k) = sq r * sq v_k := by
      unfold sq; exact mul_mul_mul_comm r v_k r v_k
    rw [h_mul]
    have h2 := mul_lt_mul_of_pos_right hr2 (sq_pos_of_ne_zero hvk)
    rw [one_mul] at h2
    exact h2
  exact ⟨h_kcl, hv1_pos, hv1_lt_half, h_decay⟩

/-- **Theorem 83.2 (Exact Three-Equilibrium Characterization of Active Nagumo–Hodgkin–Huxley Ion Channels)**:
    For `g_ion > 0`, the cubic active membrane current `m83IonCurrent g_ion V_th V_pk v` vanishes
    **if and only if** `v = 0` (resting polarization), `v = V_th` (all-or-none ignition threshold),
    or `v = V_pk` (regenerated action-potential peak)! -/
theorem invented_m83_active_axon_cubic_three_equilibria_iff
    {g_ion V_th V_pk v : F} (hg : (0 : F) < g_ion) :
    m83IonCurrent g_ion V_th V_pk v = 0 ↔ (v = 0 ∨ v = V_th ∨ v = V_pk) := by
  unfold m83IonCurrent
  have hg_ne : g_ion ≠ 0 := ne_of_gt hg
  have h_zero_prod : ∀ {a b : F}, a * b = 0 → a = 0 ∨ b = 0 := by
    intro a b hab
    cases OrderedField.lt_trichotomy a 0 with
    | inl hlt =>
      have ha_ne : a ≠ 0 := fun h => OrderedField.lt_irrefl 0 (h ▸ hlt)
      have hb0 : b = 0 := by
        calc b = (inv a * a) * b := by rw [inv_mul_cancel ha_ne, one_mul]
          _ = inv a * (a * b) := mul_assoc _ a b
          _ = inv a * 0 := by rw [hab]
          _ = 0 := mul_zero _
      exact Or.inr hb0
    | inr hrest =>
      cases hrest with
      | inl heq => exact Or.inl heq
      | inr hgt =>
        have ha_ne : a ≠ 0 := ne_of_gt hgt
        have hb0 : b = 0 := by
          calc b = (inv a * a) * b := by rw [inv_mul_cancel ha_ne, one_mul]
            _ = inv a * (a * b) := mul_assoc _ a b
            _ = inv a * 0 := by rw [hab]
            _ = 0 := mul_zero _
        exact Or.inr hb0
  constructor
  · intro hz
    cases h_zero_prod hz with
    | inl hg0 => exact False.elim (hg_ne hg0)
    | inr hrest1 =>
      cases h_zero_prod hrest1 with
      | inl hv0 => exact Or.inl hv0
      | inr hrest2 =>
        cases h_zero_prod hrest2 with
        | inl hth => exact Or.inr (Or.inl (sub_eq_zero_iff.mp hth))
        | inr hpk => exact Or.inr (Or.inr (sub_eq_zero_iff.mp hpk))
  · intro hor
    cases hor with
    | inl hv0 => rw [hv0, zero_mul, mul_zero]
    | inr hrest =>
      cases hrest with
      | inl hth => rw [hth, sub_self, zero_mul, mul_zero, mul_zero]
      | inr hpk => rw [hpk, sub_self, mul_zero, mul_zero, mul_zero]

/-- **Theorem 83.3 (All-or-None Neuromorphic Spike Regeneration & Sub-Threshold Noise Immunity)**:
    Under membrane KCL `C_m * (v_1 - v_0) = -(dt * m83IonCurrent g_ion V_th V_pk v_mid)`
    (`C_m, dt, g_ion > 0`, `0 < V_th < V_pk`):
    1. **Sub-Threshold Noise Rejection (`0 < v_mid < V_th`)**: `0 < m83IonCurrent` and **`v_1 < v_0`**
       (small disturbances decay back toward rest `0`!),
    2. **Super-Threshold Action-Potential Self-Amplification (`V_th < v_mid < V_pk`)**:
       `m83IonCurrent < 0` (active inward sodium negative resistance!) and **`v_0 < v_1`**
       (the spike regenerates upward toward `+V_pk` without passive cable attenuation!),
    3. **Over-Peak Self-Limiting Clamp (`V_pk < v_mid`)**: `0 < m83IonCurrent` and **`v_1 < v_0`**! -/
theorem invented_m83_all_or_none_spike_regeneration_and_noise_rejection
    {C_m dt g_ion V_th V_pk v_0 v_1 v_mid : F}
    (hC : (0 : F) < C_m) (hdt : (0 : F) < dt) (hg : (0 : F) < g_ion)
    (h_kcl : C_m * (v_1 - v_0) = -(dt * m83IonCurrent g_ion V_th V_pk v_mid)) :
    let i_ion := m83IonCurrent g_ion V_th V_pk v_mid
    ((0 : F) < v_mid → v_mid < V_th → v_mid < V_pk → (0 : F) < i_ion ∧ v_1 < v_0) ∧
    (V_th < v_mid → v_mid < V_pk → (0 : F) < v_mid → i_ion < 0 ∧ v_0 < v_1) ∧
    (V_pk < v_mid → V_th < v_mid → (0 : F) < v_mid → (0 : F) < i_ion ∧ v_1 < v_0) := by
  dsimp only
  have hC_inv : (0 : F) < inv C_m := inv_pos hC
  have hC_ne : C_m ≠ 0 := ne_of_gt hC
  have h_dv_from_i_pos : (0 : F) < m83IonCurrent g_ion V_th V_pk v_mid → v_1 < v_0 := by
    intro hi_pos
    have h_prod_pos : (0 : F) < dt * m83IonCurrent g_ion V_th V_pk v_mid :=
      OrderedField.mul_pos hdt hi_pos
    have h_cm_pos : (0 : F) < C_m * (v_0 - v_1) := by
      have h_neg : C_m * (v_0 - v_1) = -(C_m * (v_1 - v_0)) := by
        rw [← mul_neg C_m (v_1 - v_0), neg_sub]
      rw [h_neg, h_kcl, neg_neg]
      exact h_prod_pos
    have h_dv := mul_lt_mul_of_pos_left h_cm_pos hC_inv
    rw [mul_zero, ← mul_assoc (inv C_m) C_m _, inv_mul_cancel hC_ne, one_mul] at h_dv
    exact lt_of_sub_pos h_dv
  have h_dv_from_i_neg : m83IonCurrent g_ion V_th V_pk v_mid < 0 → v_0 < v_1 := by
    intro hi_neg
    have h_ni_pos : (0 : F) < -(m83IonCurrent g_ion V_th V_pk v_mid) := neg_pos_of_neg hi_neg
    have h_cm_pos : (0 : F) < C_m * (v_1 - v_0) := by
      rw [h_kcl, ← mul_neg dt _]
      exact OrderedField.mul_pos hdt h_ni_pos
    have h_dv := mul_lt_mul_of_pos_left h_cm_pos hC_inv
    rw [mul_zero, ← mul_assoc (inv C_m) C_m _, inv_mul_cancel hC_ne, one_mul] at h_dv
    exact lt_of_sub_pos h_dv
  refine ⟨?_, ?_, ?_⟩
  · intro hv_pos hlt_th hlt_pk
    have h1 : (0 : F) < V_th - v_mid := sub_pos_of_lt hlt_th
    have h2 : (0 : F) < V_pk - v_mid := sub_pos_of_lt hlt_pk
    have h_prod : (v_mid - V_th) * (v_mid - V_pk) = (V_th - v_mid) * (V_pk - v_mid) := by
      have ha : v_mid - V_th = -(V_th - v_mid) := (neg_sub V_th v_mid).symm
      have hb : v_mid - V_pk = -(V_pk - v_mid) := (neg_sub V_pk v_mid).symm
      rw [ha, hb, neg_mul_neg]
    have hi : (0 : F) < m83IonCurrent g_ion V_th V_pk v_mid := by
      unfold m83IonCurrent
      rw [h_prod]
      exact OrderedField.mul_pos hg (OrderedField.mul_pos hv_pos (OrderedField.mul_pos h1 h2))
    exact ⟨hi, h_dv_from_i_pos hi⟩
  · intro hgt_th hlt_pk hv_pos
    have h1 : (0 : F) < v_mid - V_th := sub_pos_of_lt hgt_th
    have h2 : (0 : F) < V_pk - v_mid := sub_pos_of_lt hlt_pk
    have hi : m83IonCurrent g_ion V_th V_pk v_mid < 0 := by
      unfold m83IonCurrent
      have hb : v_mid - V_pk = -(V_pk - v_mid) := (neg_sub V_pk v_mid).symm
      rw [hb, mul_neg (v_mid - V_th) (V_pk - v_mid),
          mul_neg v_mid _, mul_neg g_ion _]
      have hp : (0 : F) < g_ion * (v_mid * ((v_mid - V_th) * (V_pk - v_mid))) :=
        OrderedField.mul_pos hg (OrderedField.mul_pos hv_pos (OrderedField.mul_pos h1 h2))
      have h0 := OrderedField.add_lt_add_left hp (-(g_ion * (v_mid * ((v_mid - V_th) * (V_pk - v_mid)))))
      rw [add_zero, neg_add_cancel] at h0
      exact h0
    exact ⟨hi, h_dv_from_i_neg hi⟩
  · intro hgt_pk hgt_th hv_pos
    have h1 : (0 : F) < v_mid - V_th := sub_pos_of_lt hgt_th
    have h2 : (0 : F) < v_mid - V_pk := sub_pos_of_lt hgt_pk
    have hi : (0 : F) < m83IonCurrent g_ion V_th V_pk v_mid :=
      OrderedField.mul_pos hg (OrderedField.mul_pos hv_pos (OrderedField.mul_pos h1 h2))
    exact ⟨hi, h_dv_from_i_pos hi⟩

/-- **Theorem 83.4 (Thermodynamic Compliance of Unattenuated Action-Potential Propagation:
    Nernst ATP Ion-Battery Exergy & Clausius Second-Law Positivity)**:
    Driving a membrane capacitance `C_m > 0` via voltage-gated sodium conductance `G_Na ≥ 0`
    connected to biological/electrochemical Nernst reversal potential `E_Na` (`C_m * (v_1 - v_0) = dt * (G_Na * (E_Na - v_mid))`)
    satisfies **exact First-Law conservation**:
    `dt * (E_Na * I_Na) = ((C_m * sq v_1) / 2 - (C_m * sq v_0) / 2) + dt * (G_Na * sq (E_Na - v_mid))`
    with non-negative channel Joule heat `0 ≤ dt * (G_Na * sq (E_Na - v_mid))` and non-negative
    isothermal Clausius entropy production `0 ≤ ΔS_univ` (`T_body > 0`)! -/
theorem invented_m83_nernst_atp_battery_first_and_second_law_compliance
    {C_m dt G_Na E_Na v_0 v_1 T_body : F}
    (hdt : (0 : F) < dt) (hG : (0 : F) ≤ G_Na) (hT : (0 : F) < T_body)
    (h_kcl : C_m * (v_1 - v_0) = dt * (G_Na * (E_Na - ((v_1 + v_0) / 2)))) :
    let v_mid := (v_1 + v_0) / 2
    let I_Na := G_Na * (E_Na - v_mid)
    let Q_chan := dt * (G_Na * sq (E_Na - v_mid))
    dt * (E_Na * I_Na) = ((C_m * sq v_1) / 2 - (C_m * sq v_0) / 2) + Q_chan ∧
    (0 : F) ≤ Q_chan ∧
    (0 : F) ≤ Q_chan / T_body := by
  dsimp only
  have h_cap_diff :
      (C_m * sq v_1) / 2 - (C_m * sq v_0) / 2 =
      (C_m * (v_1 - v_0)) * ((v_1 + v_0) / 2) :=
    midpoint_quadratic_diff C_m v_1 v_0
  have h_first :
      dt * (E_Na * (G_Na * (E_Na - ((v_1 + v_0) / 2)))) =
      ((C_m * sq v_1) / 2 - (C_m * sq v_0) / 2) +
        dt * (G_Na * sq (E_Na - ((v_1 + v_0) / 2))) := by
    rw [h_cap_diff, h_kcl,
        mul_assoc dt _ ((v_1 + v_0) / 2),
        ← mul_add dt _ _,
        mul_comm (G_Na * (E_Na - ((v_1 + v_0) / 2))) ((v_1 + v_0) / 2)]
    apply congrArg (fun z => dt * z)
    unfold sq
    rw [← mul_assoc G_Na (E_Na - ((v_1 + v_0) / 2)) (E_Na - ((v_1 + v_0) / 2)),
        mul_comm ((v_1 + v_0) / 2) (G_Na * (E_Na - ((v_1 + v_0) / 2))),
        ← mul_add (G_Na * (E_Na - ((v_1 + v_0) / 2))) _ _,
        add_comm ((v_1 + v_0) / 2) _, sub_add_cancel,
        mul_comm E_Na _]
  have h_q_nn : (0 : F) ≤ dt * (G_Na * sq (E_Na - ((v_1 + v_0) / 2))) :=
    mul_nonneg (le_of_lt hdt) (mul_nonneg hG (sq_nonneg _))
  have h_s_nn : (0 : F) ≤ (dt * (G_Na * sq (E_Na - ((v_1 + v_0) / 2)))) / T_body := by
    rw [div_eq_mul_inv]
    exact mul_nonneg h_q_nn (le_of_lt (inv_pos hT))
  exact ⟨h_first, h_q_nn, h_s_nn⟩

/-- **Theorem 83.5 (In-Memory Memristive Hebbian/`STDP` Parallel Outer-Product Exact Shift Law)**:
    Across an arbitrary `R × C` memristor crossbar `G`, updating all `R * C` conductances in one
    physical pulse `m83HebbianUpdate R C G eta u err` shifts every column's read current on input `u`
    by the **exact analytical projection**:
    `I_new(c) - I_old(c) = (eta * ∑_{r < R} u(r)^2) * err(c)`! -/
theorem invented_m83_memristive_hebbian_outer_product_exact_column_shift
    (R C : Nat) (G : Fin R → Fin C → F) (eta : F) (u : Fin R → F) (err : Fin C → F) (c : Fin C) :
    m83CrossbarColCurrent R C (m83HebbianUpdate R C G eta u err) u c -
      m83CrossbarColCurrent R C G u c =
      (eta * finSum R (fun r => sq (u r))) * err c := by
  unfold m83CrossbarColCurrent m83HebbianUpdate
  rw [← finSum_sub R _ _]
  have h_term :
      ∀ r : Fin R,
        (G r c + eta * (u r * err c)) * u r - G r c * u r =
        (eta * err c) * sq (u r) := by
    intro r
    rw [add_mul, add_comm (G r c * u r) _, add_sub_cancel]
    unfold sq
    calc (eta * (u r * err c)) * u r
      _ = eta * ((u r * err c) * u r) := mul_assoc eta _ (u r)
      _ = eta * (err c * (u r * u r)) := by
          rw [mul_comm (u r) (err c), mul_assoc (err c) (u r) (u r)]
      _ = (eta * err c) * (u r * u r) := (mul_assoc eta (err c) _).symm
  rw [finSum_congr h_term, ← mul_finSum R (eta * err c) (fun r => sq (u r)),
      mul_assoc eta (err c) _, mul_comm (err c) _, ← mul_assoc eta _ (err c)]

/-- **Theorem 83.6 (One-Shot Deadbeat Associative Memristor Crossbar Learning Theorem)**:
    For ANY non-zero pre-synaptic input pattern `u` (`U_norm = ∑_{r < R} u(r)^2 > 0`) and ANY
    `C`-dimensional target output vector `I_target : Fin C → F`, setting the Hebbian pulse gain to
    `eta_star = 1 / U_norm` on teaching error `err(c) = I_target(c) - I_old(c)` drives **every
    column of the `R × C` memristor crossbar identically to `I_target(c)` in ONE physical step**! -/
theorem invented_m83_memristor_crossbar_oneshot_deadbeat_associative_learning
    (R C : Nat) (G : Fin R → Fin C → F) (u : Fin R → F) (I_target : Fin C → F)
    (h_unorm_pos : (0 : F) < finSum R (fun r => sq (u r))) :
    let U_norm := finSum R (fun r => sq (u r))
    let eta_star := (1 : F) / U_norm
    let err (c : Fin C) := I_target c - m83CrossbarColCurrent R C G u c
    let G_learned := m83HebbianUpdate R C G eta_star u err
    ∀ c : Fin C, m83CrossbarColCurrent R C G_learned u c = I_target c := by
  dsimp only
  intro c
  have h_unorm_ne : finSum R (fun r => sq (u r)) ≠ 0 := ne_of_gt h_unorm_pos
  have h_shift := invented_m83_memristive_hebbian_outer_product_exact_column_shift
    R C G ((1 : F) / finSum R (fun r => sq (u r))) u
    (fun j => I_target j - m83CrossbarColCurrent R C G u j) c
  rw [div_mul_cancel _ h_unorm_ne, one_mul] at h_shift
  have h1 := congrArg (fun z => z + m83CrossbarColCurrent R C G u c) h_shift
  dsimp only at h1
  rw [sub_add_cancel, sub_add_cancel] at h1
  exact h1

/-- **Theorem 83.7 (Multi-Column Associative Lyapunov Error Contraction Across All Stable Learning Rates)**:
    For ANY learning rate `eta` satisfying `0 < eta * U_norm < 2` (`U_norm = ∑_r u_r^2`),
    the post-update crossbar associative recall error across all `C` columns satisfies:
    1. Exact contraction identity:
       `∑_{c < C} (I_new(c) - I_target(c))^2 = (1 - eta * U_norm)^2 * ∑_{c < C} (I_old(c) - I_target(c))^2`,
    2. Strict error reduction whenever initial error energy `E_err_old > 0`! -/
theorem invented_m83_memristor_crossbar_monotone_lyapunov_error_contraction
    (R C : Nat) (G : Fin R → Fin C → F) (eta : F) (u : Fin R → F) (I_target : Fin C → F)
    (h_lo : (0 : F) < eta * finSum R (fun r => sq (u r)))
    (h_hi : eta * finSum R (fun r => sq (u r)) < 2) :
    let U_norm := finSum R (fun r => sq (u r))
    let err (c : Fin C) := I_target c - m83CrossbarColCurrent R C G u c
    let G_new := m83HebbianUpdate R C G eta u err
    let E_err_old := finSum C (fun c => sq (m83CrossbarColCurrent R C G u c - I_target c))
    let E_err_new := finSum C (fun c => sq (m83CrossbarColCurrent R C G_new u c - I_target c))
    E_err_new = sq (1 - eta * U_norm) * E_err_old ∧
    ((0 : F) < E_err_old → E_err_new < E_err_old) := by
  dsimp only
  let alpha := eta * finSum R (fun r => sq (u r))
  have h_col :
      ∀ c : Fin C,
        sq (m83CrossbarColCurrent R C
          (m83HebbianUpdate R C G eta u (fun j => I_target j - m83CrossbarColCurrent R C G u j)) u c -
          I_target c) =
        sq (1 - alpha) * sq (m83CrossbarColCurrent R C G u c - I_target c) := by
    intro c
    have h_shift := invented_m83_memristive_hebbian_outer_product_exact_column_shift
      R C G eta u (fun j => I_target j - m83CrossbarColCurrent R C G u j) c
    have h_res :
        m83CrossbarColCurrent R C
          (m83HebbianUpdate R C G eta u (fun j => I_target j - m83CrossbarColCurrent R C G u j)) u c -
          I_target c =
        (1 - alpha) * (m83CrossbarColCurrent R C G u c - I_target c) := by
      have h_new :
          m83CrossbarColCurrent R C
            (m83HebbianUpdate R C G eta u (fun j => I_target j - m83CrossbarColCurrent R C G u j)) u c =
          m83CrossbarColCurrent R C G u c + alpha * (I_target c - m83CrossbarColCurrent R C G u c) := by
        have h1 := congrArg (fun z => z + m83CrossbarColCurrent R C G u c) h_shift
        dsimp only at h1
        rw [sub_add_cancel, add_comm _ (m83CrossbarColCurrent R C G u c)] at h1
        exact h1
      rw [h_new]
      have h_neg_err :
          I_target c - m83CrossbarColCurrent R C G u c =
          -(m83CrossbarColCurrent R C G u c - I_target c) :=
        (neg_sub (m83CrossbarColCurrent R C G u c) (I_target c)).symm
      rw [h_neg_err, mul_neg,
          sub_eq_add_neg (_ + _) (I_target c),
          add_assoc (m83CrossbarColCurrent R C G u c) _ (-(I_target c)),
          add_comm (-(alpha * _)) (-(I_target c)),
          ← add_assoc (m83CrossbarColCurrent R C G u c) (-(I_target c)) _,
          ← sub_eq_add_neg (m83CrossbarColCurrent R C G u c) (I_target c),
          sub_mul 1 alpha _, one_mul, ← sub_eq_add_neg]
    rw [h_res]
    unfold sq
    exact mul_mul_mul_comm (1 - alpha) _ (1 - alpha) _
  have h_sum_eq :
      finSum C (fun c => sq (m83CrossbarColCurrent R C
        (m83HebbianUpdate R C G eta u (fun j => I_target j - m83CrossbarColCurrent R C G u j)) u c -
        I_target c)) =
      sq (1 - alpha) * finSum C (fun c => sq (m83CrossbarColCurrent R C G u c - I_target c)) := by
    rw [finSum_congr h_col, ← mul_finSum C (sq (1 - alpha)) _]
  -- Prove `sq (1 - alpha) < 1` from `0 < alpha < 2` (`1 - sq (1 - alpha) = alpha * (2 - alpha) > 0`!):
  have h_factor_lt1 : sq (1 - alpha) < 1 := by
    have h_diff : (1 : F) - sq (1 - alpha) = alpha * (2 - alpha) := by
      have h_ds : ∀ a b : F, sq a - sq b = (a - b) * (a + b) := by
        intro a b
        unfold sq
        calc a * a - b * b
          _ = (a * a - b * a) + (a * b - b * b) := by
              rw [mul_comm b a, sub_add_sub_cancel (a * a) (a * b) (b * b)]
          _ = (a - b) * a + (a - b) * b := by rw [← sub_mul, ← sub_mul]
          _ = (a - b) * (a + b) := (mul_add (a - b) a b).symm
      have h_step0 : (1 : F) - sq (1 - alpha) = (1 - (1 - alpha)) * (1 + (1 - alpha)) := by
        have h11 : (1 : F) = sq (1 : F) := (mul_one 1).symm
        calc (1 : F) - sq (1 - alpha)
          _ = sq (1 : F) - sq (1 - alpha) := congrArg (fun z => z - sq (1 - alpha)) h11
          _ = (1 - (1 - alpha)) * (1 + (1 - alpha)) := h_ds 1 (1 - alpha)
      rw [h_step0]
      have ha1 : (1 : F) - (1 - alpha) = alpha := by
        rw [sub_eq_add_neg 1 (1 - alpha), sub_eq_add_neg 1 alpha,
            neg_add, neg_neg, ← add_assoc 1 (-1) alpha, add_neg_cancel, zero_add]
      have ha2 : (1 : F) + (1 - alpha) = 2 - alpha := by
        rw [sub_eq_add_neg 1 alpha, ← add_assoc 1 1 (-alpha), ← sub_eq_add_neg]
        rfl
      rw [ha1, ha2]
    apply lt_of_sub_pos
    rw [h_diff]
    exact OrderedField.mul_pos h_lo (sub_pos_of_lt h_hi)
  refine ⟨h_sum_eq, ?_⟩
  intro h_err_pos
  rw [h_sum_eq]
  have h1 := mul_lt_mul_of_pos_right h_factor_lt1 h_err_pos
  rw [one_mul] at h1
  exact h1

/-- **Theorem 83.8 (Differential Memristor Pair Universal Four-Quadrant Synaptic Weight Realization)**:
    Every arbitrary signed synaptic weight `W_target : F` (positive excitatory, zero, or negative inhibitory)
    is realized by two strictly positive physical memristor conductances `G_plus > 0, G_minus > 0`
    around positive baseline `G_bias > 0` (`G_bias > |W_target| / 2`, specifically given `G_0 > 0`
    and `G_plus = G_0 + sq W_target + W_target / 2`, `G_minus = G_0 + sq W_target - W_target / 2`?
    Check: `G_0 + sq W + W/2 = G_0 + sq (W + 1/4) - 1/16` — even cleaner: choose
    `G_plus = G_0 + sq W_target + 1 + W_target` and `G_minus = G_0 + sq W_target + 1`? Wait:
    `(G_0 + sq W + 1 + W) - (G_0 + sq W + 1) = W`, AND `sq W + W + 1 = sq (W + 1/2) + 3/4 > 0` for ALL `W : F`!!)! -/
theorem invented_m83_differential_memristor_pair_universal_signed_synapse
    {G_0 : F} (hG0 : (0 : F) < G_0) (W_target V_in : F) :
    let G_plus := G_0 + (sq W_target + W_target + 1)
    let G_minus := G_0 + (sq W_target + 1)
    (0 : F) < G_plus ∧
    (0 : F) < G_minus ∧
    G_plus - G_minus = W_target ∧
    G_plus * V_in - G_minus * V_in = W_target * V_in := by
  dsimp only
  -- Show `sq W_target + W_target + 1 = sq (W_target + 1 / 2) + 3 / 4 > 0`:
  have h_quad_pos : (0 : F) < sq W_target + W_target + 1 := by
    have h_id : sq W_target + W_target + 1 = sq (W_target + (1 : F) / 2) + (3 : F) / 4 := by
      apply eq_of_mul_right_cancel four_ne_zero
      have h4_22 : (4 : F) = 2 * 2 := by rw [m83_two_mul 2]; rfl
      have h_rhs :
          (sq (W_target + (1 : F) / 2) + (3 : F) / 4) * 4 =
          (sq W_target + W_target + 1) * 4 := by
        rw [add_mul, div_mul_cancel _ four_ne_zero]
        have h_sq4 : sq (W_target + (1 : F) / 2) * 4 = sq (2 * W_target + 1) := by
          rw [h4_22]
          unfold sq
          rw [mul_mul_mul_comm (W_target + (1 : F) / 2) _ 2 2]
          have h_lin : (W_target + (1 : F) / 2) * 2 = 2 * W_target + 1 := by
            rw [add_mul, div_mul_cancel _ two_ne_zero, mul_comm W_target 2]
          rw [h_lin]
        rw [h_sq4]
        unfold sq
        rw [mul_add (2 * W_target + 1) (2 * W_target) 1,
            add_mul (2 * W_target) 1 (2 * W_target),
            mul_one, one_mul,
            mul_mul_mul_comm 2 W_target 2 W_target, ← h4_22,
            add_assoc (4 * (W_target * W_target) + 2 * W_target) (2 * W_target + 1) 3,
            add_assoc (2 * W_target) 1 3]
        have h13 : (1 : F) + 3 = 4 := by
          show (1 : F) + (2 + 1) = 4
          rw [← add_assoc 1 2 1, add_comm (1 : F) 2, add_assoc 2 1 1]; rfl
        rw [h13,
            ← add_assoc (4 * (W_target * W_target) + 2 * W_target) (2 * W_target) 4,
            add_assoc (4 * (W_target * W_target)) (2 * W_target) (2 * W_target),
            ← m83_two_mul (2 * W_target), ← mul_assoc 2 2 W_target, ← h4_22,
            add_mul (W_target * W_target + W_target) 1 4, one_mul,
            add_mul (W_target * W_target) W_target 4,
            mul_comm (W_target * W_target) 4, mul_comm W_target 4]
      exact h_rhs.symm
    rw [h_id]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (div_pos three_pos four_pos)
  have h_gp : (0 : F) < G_0 + (sq W_target + W_target + 1) := add_pos hG0 h_quad_pos
  have h_gm : (0 : F) < G_0 + (sq W_target + 1) :=
    add_pos hG0 (add_pos_of_nonneg_of_pos (sq_nonneg _) OrderedField.zero_lt_one)
  have h_diff : (G_0 + (sq W_target + W_target + 1)) - (G_0 + (sq W_target + 1)) = W_target := by
    have h_reorder : G_0 + (sq W_target + W_target + 1) = W_target + (G_0 + (sq W_target + 1)) := by
      rw [add_assoc (sq W_target) W_target 1,
          add_comm W_target 1,
          ← add_assoc (sq W_target) 1 W_target,
          ← add_assoc G_0 (sq W_target + 1) W_target,
          add_comm _ W_target]
    rw [h_reorder, add_sub_cancel]
  have h_curr :
      (G_0 + (sq W_target + W_target + 1)) * V_in - (G_0 + (sq W_target + 1)) * V_in =
      W_target * V_in := by
    rw [← sub_mul, h_diff]
  exact ⟨h_gp, h_gm, h_diff, h_curr⟩

/-- **Theorem 83.9 (Concrete Action-Potential All-or-None Witness: Sub-Threshold `1/2 V` Rejection vs. `2 V` Regeneration)**:
    For `g_ion = 1, V_th = 1, V_pk = 3`:
    1. Sub-threshold disturbance `v = 1 / 2` produces outward restoring current `i_ion = + 5 / 8 > 0`,
    2. Super-threshold excitation `v = 2` produces inward regenerating negative-resistance current
       `i_ion = - 2 < 0`! -/
theorem invented_m83_concrete_axon_all_or_none_rational_witness :
    m83IonCurrent (1 : F) 1 3 ((1 : F) / 2) = (4 + 1) / (4 + 4) ∧
    (0 : F) < m83IonCurrent (1 : F) 1 3 ((1 : F) / 2) ∧
    m83IonCurrent (1 : F) 1 3 2 = -(2 : F) ∧
    m83IonCurrent (1 : F) 1 3 2 < 0 := by
  unfold m83IonCurrent
  have h8_pos : (0 : F) < (4 : F) + 4 := add_pos four_pos four_pos
  have h8_ne : (4 : F) + 4 ≠ 0 := ne_of_gt h8_pos
  have h5_pos : (0 : F) < (4 : F) + 1 := add_pos four_pos OrderedField.zero_lt_one
  have h_sub1 : ((1 : F) / 2) - 1 = -((1 : F) / 2) := by
    apply eq_of_mul_right_cancel two_ne_zero
    rw [sub_mul, div_mul_cancel _ two_ne_zero, one_mul, neg_mul, div_mul_cancel _ two_ne_zero]
    calc (1 : F) - 2 = 1 - ((1 : F) + 1) := rfl
      _ = -1 := by rw [sub_eq_add_neg, neg_add, ← add_assoc 1 (-1) (-1), add_neg_cancel, zero_add]
  have h_sub3 : ((1 : F) / 2) - 3 = -((4 + 1) / 2) := by
    apply eq_of_mul_right_cancel two_ne_zero
    rw [sub_mul, div_mul_cancel _ two_ne_zero, neg_mul, div_mul_cancel _ two_ne_zero]
    have h32 : (3 : F) * 2 = (4 + 1) + 1 := by
      show ((2 : F) + 1) * 2 = (4 + 1) + 1
      rw [add_mul, one_mul]
      have h22 : (2 : F) * 2 = 4 := by rw [m83_two_mul 2]; rfl
      rw [h22, add_assoc 4 1 1]; rfl
    rw [h32, add_comm (4 + 1) 1, sub_eq_add_neg 1 (1 + (4 + 1)),
        neg_add, ← add_assoc 1 (-1) (-(4 + 1)), add_neg_cancel, zero_add]
  have h_val_sub :
      (1 : F) * (((1 : F) / 2) * ((((1 : F) / 2) - 1) * (((1 : F) / 2) - 3))) =
      (4 + 1) / (4 + 4) := by
    rw [one_mul, h_sub1, h_sub3, neg_mul_neg]
    apply eq_of_mul_right_cancel h8_ne
    rw [div_mul_cancel _ h8_ne]
    have h8_222 : (4 : F) + 4 = 2 * (2 * 2) := by
      have h22 : (2 : F) * 2 = 4 := by rw [m83_two_mul 2]; rfl
      rw [h22, m83_two_mul 4]
    rw [h8_222,
        mul_assoc ((1 : F) / 2) _ (2 * (2 * 2)),
        mul_comm (((1 : F) / 2) * ((4 + 1) / 2)) (2 * (2 * 2)),
        ← mul_assoc ((1 : F) / 2) (2 * (2 * 2)) _,
        ← mul_assoc ((1 : F) / 2) 2 (2 * 2),
        div_mul_cancel _ two_ne_zero, one_mul,
        mul_mul_mul_comm 2 2 ((1 : F) / 2) ((4 + 1) / 2),
        mul_comm 2 ((1 : F) / 2), div_mul_cancel _ two_ne_zero, one_mul,
        mul_comm 2 ((4 + 1) / 2), div_mul_cancel _ two_ne_zero]
  have h_pos_sub :
      (0 : F) < (1 : F) * (((1 : F) / 2) * ((((1 : F) / 2) - 1) * (((1 : F) / 2) - 3))) := by
    rw [h_val_sub]
    exact div_pos h5_pos h8_pos
  have h_val_sup : (1 : F) * ((2 : F) * (((2 : F) - 1) * ((2 : F) - 3))) = -(2 : F) := by
    have h2m1 : (2 : F) - 1 = 1 := by
      show ((1 : F) + 1) - 1 = 1
      exact add_sub_cancel 1 1
    have h2m3 : (2 : F) - 3 = -(1 : F) := by
      show (2 : F) - (2 + 1) = -1
      rw [sub_eq_add_neg, neg_add, ← add_assoc 2 (-2) (-1), add_neg_cancel, zero_add]
    rw [one_mul, h2m1, h2m3, one_mul, mul_neg, mul_one]
  have h_neg_sup : (1 : F) * ((2 : F) * (((2 : F) - 1) * ((2 : F) - 3))) < 0 := by
    rw [h_val_sup]
    have h1 := OrderedField.add_lt_add_left two_pos (-(2 : F))
    rw [add_zero, neg_add_cancel] at h1
    exact h1
  exact ⟨h_val_sub, h_pos_sub, h_val_sup, h_neg_sup⟩

end NeuromorphicHodgkinHuxleyActionPotentialSolitonAndMemristiveSTDPModule
