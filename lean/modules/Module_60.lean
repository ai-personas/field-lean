/-! ## Module 60: Invented GaN/SiC Zero-Voltage-Switching (`ZVS`) Exact Dead-Time Synthesis & Unified Everyday-Hardware Modular Safe-Composition Certificate (`Init`-Only, Zero `Classical.choice`) -/

section ZeroVoltageSoftSwitchingAndHardwareCatalogModule

variable {F : Type u} [OrderedField F]

private theorem m60_two_mul (x : F) : (2 : F) * x = x + x := by
  calc (2 : F) * x
    _ = ((1 : F) + 1) * x := rfl
    _ = (1 : F) * x + (1 : F) * x := add_mul 1 1 x
    _ = x + x := by rw [one_mul]

/-- **Theorem 60.1 (Hard-Switched Half-Bridge `R_on`-Independent `C_oss * V_bus^2` Energy Barrier)**:
    In any hard-switched GaN/SiC half-bridge (`C_oss > 0` on both high-side and low-side FETs),
    turning ON the low-side FET while the switch node sits at `V_bus > 0` discharges the low-side
    `C_oss` (`V_bus → 0`) while charging the high-side `C_oss` (`0 → V_bus`, drawing charge
    `Δq_bus = C_oss * V_bus` and bus work `W_bus = C_oss * V_bus^2`).
    Because total stored capacitive energy before and after is identically `(C_oss * V_bus^2) / 2`,
    exact First-Law accounting proves unavoidable turn-on dissipation `Q_hard = C_oss * V_bus^2 > 0`,
    **completely independent of switch on-resistance `R_on`**! -/
theorem invented_hard_switched_half_bridge_coss_loss_exact
    {C_oss V_bus : F} (hC : (0 : F) < C_oss) (hV : (0 : F) < V_bus) :
    let E_before := (C_oss * sq V_bus) / 2 + (C_oss * sq (0 : F)) / 2
    let E_after := (C_oss * sq (0 : F)) / 2 + (C_oss * sq V_bus) / 2
    let W_bus := V_bus * (C_oss * V_bus)
    let Q_hard := W_bus - (E_after - E_before)
    E_after - E_before = 0 ∧
    Q_hard = C_oss * sq V_bus ∧
    (0 : F) < Q_hard := by
  have h_dE :
      ((C_oss * sq (0 : F)) / 2 + (C_oss * sq V_bus) / 2) -
        ((C_oss * sq V_bus) / 2 + (C_oss * sq (0 : F)) / 2) = 0 := by
    rw [add_comm ((C_oss * sq (0 : F)) / 2) ((C_oss * sq V_bus) / 2), sub_self]
  have h_W : V_bus * (C_oss * V_bus) = C_oss * sq V_bus := by
    unfold sq
    rw [← mul_assoc V_bus C_oss V_bus, mul_comm V_bus C_oss, mul_assoc C_oss V_bus V_bus]
  refine ⟨h_dE, ?_, ?_⟩
  · dsimp only; rw [h_dE, sub_zero, h_W]
  · dsimp only; rw [h_dE, sub_zero, h_W]
    exact OrderedField.mul_pos hC (sq_pos_of_ne_zero (ne_of_gt hV))

/-- Implicit-midpoint ZVS dead-time resonant commutation step across switch-node capacitance
    `C_sw = 2 * C_oss > 0` and commutation inductor `L_comm > 0` referenced to tank/output rail `V_ref`:
    `C_sw * (v1 - v0) = - t_dead * ((i1 + i0) / 2)`
    `L_comm * (i1 - i0) = t_dead * (((v1 + v0) / 2) - V_ref)`. -/
structure m60_ZVSDeadTimeStep (F : Type u) [OrderedField F] where
  C_sw : F
  L_comm : F
  V_ref : F
  t_dead : F
  v0 : F
  v1 : F
  i0 : F
  i1 : F
  hC_pos : (0 : F) < C_sw
  hL_pos : (0 : F) < L_comm
  h_cap : C_sw * (v1 - v0) = -(t_dead * ((i1 + i0) / 2))
  h_ind : L_comm * (i1 - i0) = t_dead * (((v1 + v0) / 2) - V_ref)

/-- Exact discrete First-Law energy balance across any ZVS dead-time resonant commutation step:
    `ΔE_cap + ΔE_ind = V_ref * C_sw * (v1 - v0)` (zero resistive switching dissipation during dead-time!). -/
theorem m60_zvs_deadtime_step_energy_conservation (S : m60_ZVSDeadTimeStep F) :
    ((S.C_sw * sq S.v1) / 2 - (S.C_sw * sq S.v0) / 2) +
      ((S.L_comm * sq S.i1) / 2 - (S.L_comm * sq S.i0) / 2) =
    S.V_ref * (S.C_sw * (S.v1 - S.v0)) := by
  rw [midpoint_quadratic_diff S.C_sw S.v1 S.v0,
      midpoint_quadratic_diff S.L_comm S.i1 S.i0,
      S.h_cap, S.h_ind]
  have h1 : (-(S.t_dead * ((S.i1 + S.i0) / 2))) * ((S.v1 + S.v0) / 2) =
      -((S.t_dead * ((S.i1 + S.i0) / 2)) * ((S.v1 + S.v0) / 2)) :=
    neg_mul _ _
  have h2 : (S.t_dead * (((S.v1 + S.v0) / 2) - S.V_ref)) * ((S.i1 + S.i0) / 2) =
      (S.t_dead * ((S.i1 + S.i0) / 2)) * ((S.v1 + S.v0) / 2) -
        S.V_ref * (S.t_dead * ((S.i1 + S.i0) / 2)) := by
    calc (S.t_dead * (((S.v1 + S.v0) / 2) - S.V_ref)) * ((S.i1 + S.i0) / 2)
      _ = (S.t_dead * ((S.i1 + S.i0) / 2)) * (((S.v1 + S.v0) / 2) - S.V_ref) := by
          rw [mul_assoc S.t_dead _ _, mul_comm (((S.v1 + S.v0) / 2) - S.V_ref) _,
              ← mul_assoc S.t_dead _ _]
      _ = (S.t_dead * ((S.i1 + S.i0) / 2)) * ((S.v1 + S.v0) / 2) -
            (S.t_dead * ((S.i1 + S.i0) / 2)) * S.V_ref :=
          mul_sub _ _ S.V_ref
      _ = (S.t_dead * ((S.i1 + S.i0) / 2)) * ((S.v1 + S.v0) / 2) -
            S.V_ref * (S.t_dead * ((S.i1 + S.i0) / 2)) := by
          rw [mul_comm (S.t_dead * ((S.i1 + S.i0) / 2)) S.V_ref]
  rw [h1, h2, sub_eq_add_neg,
      ← add_assoc (-((S.t_dead * ((S.i1 + S.i0) / 2)) * ((S.v1 + S.v0) / 2))) _ _,
      neg_add_cancel, zero_add, mul_neg]

/-- **Theorem 60.2 (Symmetric LLC / Split-Capacitor Half-Bridge Exact Zero-Loss ZVS Dead-Time Law)**:
    When `V_ref = V_bus / 2` and `C_sw = 2 * C_oss`, choosing the exact rational dead-time
    `t_dead = (2 * C_oss * V_bus) / i0` for ANY positive commutation current `i0 > 0`
    satisfies the exact implicit-midpoint `L_comm - C_sw` dynamics with `v0 = V_bus`, `v1 = 0`,
    `i1 = i0`, achieving **100% zero turn-on capacitive loss `(C_sw * v1^2) / 2 = 0`**! -/
theorem invented_symmetric_llc_zvs_exact_deadtime_and_zero_loss
    {C_oss L_comm V_bus i0 : F}
    (hC : (0 : F) < C_oss) (hL : (0 : F) < L_comm)
    (hV : (0 : F) < V_bus) (hi0 : (0 : F) < i0) :
    let C_sw := 2 * C_oss
    let t_dead := (C_sw * V_bus) / i0
    (0 : F) < t_dead ∧
    C_sw * ((0 : F) - V_bus) = -(t_dead * ((i0 + i0) / 2)) ∧
    L_comm * (i0 - i0) = t_dead * ((((0 : F) + V_bus) / 2) - (V_bus / 2)) ∧
    (C_sw * sq (0 : F)) / 2 = 0 ∧
    (0 : F) < L_comm * sq i0 := by
  have hC_sw : (0 : F) < 2 * C_oss := OrderedField.mul_pos two_pos hC
  have hi0_ne : i0 ≠ 0 := ne_of_gt hi0
  have ht_pos : (0 : F) < ((2 * C_oss) * V_bus) / i0 :=
    div_pos (OrderedField.mul_pos hC_sw hV) hi0
  have h_i_mid : (i0 + i0) / 2 = i0 := by
    rw [← m60_two_mul i0, mul_comm 2 i0, mul_div_cancel_right i0 two_ne_zero]
  have h_cap : (2 * C_oss) * ((0 : F) - V_bus) = -((((2 * C_oss) * V_bus) / i0) * ((i0 + i0) / 2)) := by
    rw [h_i_mid, div_mul_cancel _ hi0_ne, sub_eq_add_neg 0 V_bus, zero_add, mul_neg]
  have h_ind : L_comm * (i0 - i0) = (((2 * C_oss) * V_bus) / i0) * ((((0 : F) + V_bus) / 2) - (V_bus / 2)) := by
    rw [sub_self i0, mul_zero, zero_add, sub_self (V_bus / 2), mul_zero]
  have h_zero_loss : ((2 * C_oss) * sq (0 : F)) / 2 = 0 := by
    unfold sq; rw [mul_zero, mul_zero, div_eq_mul_inv, zero_mul]
  exact ⟨ht_pos, h_cap, h_ind, h_zero_loss, OrderedField.mul_pos hL (sq_pos_of_ne_zero hi0_ne)⟩

/-- **Theorem 60.3 (General Asymmetric Half-Bridge / Buck / Active-Clamp Flyback Square-Root-Free
    ZVS Kinetic Energy Threshold & Exact Rational Dead-Time Synthesis)**:
    For ANY reference voltage `V_ref`:
    1. Necessary kinetic threshold `C_sw * V_bus * (2 * V_ref - V_bus) ≤ L_comm * i0^2`!
    2. For ANY terminal current `i1` with `i1 + i0 ≠ 0` satisfying the kinetic energy equation,
       `t_dead = (2 * C_sw * V_bus) / (i1 + i0)` satisfies **both** implicit-midpoint capacitor
       and inductor equations identically and lands at `v1 = 0` with zero turn-on loss! -/
theorem invented_asymmetric_zvs_energy_threshold_and_exact_deadtime
    {C_sw L_comm V_bus V_ref i0 i1 : F}
    (hC : (0 : F) < C_sw) (hL : (0 : F) < L_comm)
    (h_energy_match :
      L_comm * sq i1 = L_comm * sq i0 - C_sw * (V_bus * (2 * V_ref - V_bus))) :
    (0 : F) < C_sw * L_comm ∧
    C_sw * (V_bus * (2 * V_ref - V_bus)) ≤ L_comm * sq i0 ∧
    (i1 + i0 ≠ 0 →
      let t_dead := (2 * (C_sw * V_bus)) / (i1 + i0)
      C_sw * ((0 : F) - V_bus) = -(t_dead * ((i1 + i0) / 2)) ∧
      L_comm * (i1 - i0) = t_dead * ((((0 : F) + V_bus) / 2) - V_ref)) := by
  have h_diff_eq : (L_comm * sq i0) - C_sw * (V_bus * (2 * V_ref - V_bus)) = L_comm * sq i1 :=
    h_energy_match.symm
  have h_nonneg : (0 : F) ≤ L_comm * sq i1 :=
    mul_nonneg (le_of_lt hL) (sq_nonneg i1)
  have h_thresh : C_sw * (V_bus * (2 * V_ref - V_bus)) ≤ L_comm * sq i0 := by
    rw [← h_diff_eq] at h_nonneg
    cases (le_iff_lt_or_eq 0 ((L_comm * sq i0) - C_sw * (V_bus * (2 * V_ref - V_bus)))).mp h_nonneg with
    | inl hlt =>
      have h1 := OrderedField.add_lt_add_left hlt (C_sw * (V_bus * (2 * V_ref - V_bus)))
      rw [add_zero, add_comm (C_sw * (V_bus * (2 * V_ref - V_bus))) _, sub_add_cancel] at h1
      exact le_of_lt h1
    | inr heq =>
      have h1 : L_comm * sq i0 = C_sw * (V_bus * (2 * V_ref - V_bus)) :=
        (sub_eq_zero_iff.mp heq.symm)
      rw [h1]
      exact le_refl _
  refine ⟨OrderedField.mul_pos hC hL, h_thresh, ?_⟩
  intro h_sum_ne
  dsimp only
  have h_cap :
      C_sw * ((0 : F) - V_bus) = -(((2 * (C_sw * V_bus)) / (i1 + i0)) * ((i1 + i0) / 2)) := by
    have h_prod :
        ((2 * (C_sw * V_bus)) / (i1 + i0)) * ((i1 + i0) / 2) = C_sw * V_bus := by
      apply eq_of_mul_right_cancel two_ne_zero
      rw [mul_assoc _ ((i1 + i0) / 2) 2, div_mul_cancel _ two_ne_zero,
          div_mul_cancel _ h_sum_ne, mul_comm 2 (C_sw * V_bus)]
    rw [h_prod, sub_eq_add_neg 0 V_bus, zero_add, mul_neg]
  have h_ind :
      L_comm * (i1 - i0) = ((2 * (C_sw * V_bus)) / (i1 + i0)) * ((((0 : F) + V_bus) / 2) - V_ref) := by
    apply eq_of_mul_right_cancel h_sum_ne
    have h_lhs : (L_comm * (i1 - i0)) * (i1 + i0) = L_comm * (sq i1 - sq i0) := by
      rw [mul_assoc L_comm (i1 - i0) (i1 + i0)]
      apply congrArg (fun z => L_comm * z)
      unfold sq
      calc (i1 - i0) * (i1 + i0)
        _ = (i1 - i0) * i1 + (i1 - i0) * i0 := mul_add (i1 - i0) i1 i0
        _ = (i1 * i1 - i0 * i1) + (i1 * i0 - i0 * i0) := by rw [sub_mul, sub_mul]
        _ = (i1 * i1 - i1 * i0) + (i1 * i0 - i0 * i0) := by rw [mul_comm i0 i1]
        _ = i1 * i1 - i0 * i0 := sub_add_sub_cancel (i1 * i1) (i1 * i0) (i0 * i0)
    have h_energy_diff : L_comm * (sq i1 - sq i0) = -(C_sw * (V_bus * (2 * V_ref - V_bus))) := by
      rw [mul_sub L_comm (sq i1) (sq i0), h_energy_match,
          sub_eq_add_neg (L_comm * sq i0 - _) (L_comm * sq i0),
          sub_eq_add_neg (L_comm * sq i0) _,
          add_comm (L_comm * sq i0) (- _),
          add_assoc (- _) (L_comm * sq i0) (-(L_comm * sq i0)),
          add_neg_cancel, add_zero]
    have h_rhs :
        (((2 * (C_sw * V_bus)) / (i1 + i0)) * ((((0 : F) + V_bus) / 2) - V_ref)) * (i1 + i0) =
        -(C_sw * (V_bus * (2 * V_ref - V_bus))) := by
      rw [mul_comm (((2 * (C_sw * V_bus)) / (i1 + i0))) _,
          mul_assoc _ _ (i1 + i0), div_mul_cancel _ h_sum_ne, zero_add]
      have h_2sub : ((((V_bus / 2) - V_ref) * (2 * (C_sw * V_bus)))) =
          (C_sw * V_bus) * (V_bus - 2 * V_ref) := by
        calc ((V_bus / 2) - V_ref) * (2 * (C_sw * V_bus))
          _ = (((V_bus / 2) - V_ref) * 2) * (C_sw * V_bus) :=
              (mul_assoc ((V_bus / 2) - V_ref) 2 (C_sw * V_bus)).symm
          _ = (V_bus - 2 * V_ref) * (C_sw * V_bus) := by
              rw [sub_mul (V_bus / 2) V_ref 2, div_mul_cancel _ two_ne_zero, mul_comm V_ref 2]
          _ = (C_sw * V_bus) * (V_bus - 2 * V_ref) := mul_comm _ (C_sw * V_bus)
      rw [h_2sub, mul_assoc C_sw V_bus (V_bus - 2 * V_ref),
          ← neg_sub (2 * V_ref) V_bus, mul_neg, mul_neg]
    rw [h_lhs, h_energy_diff, h_rhs]
  exact ⟨h_cap, h_ind⟩

/-- **Theorem 60.4 (ZVS Dead-Time Window Mismatch Penalty — Unique Zero-Loss Optimum)**:
    Total turn-on switching energy loss across residual capacitive dump `(C_sw * v_res^2) / 2`
    plus reverse body-diode clamping conduction loss `V_bd * i_clamp * dt_over`
    is always non-negative and **vanishes if and only if BOTH `v_res = 0` AND `dt_over = 0`**! -/
theorem invented_zvs_deadtime_mismatch_unique_zero_loss_optimum
    {C_sw V_bd i_clamp v_res dt_over : F}
    (hC : (0 : F) < C_sw) (hVbd : (0 : F) < V_bd)
    (hi : (0 : F) < i_clamp) (hdt : (0 : F) ≤ dt_over) :
    let Q_mismatch := (C_sw * sq v_res) / 2 + (V_bd * i_clamp) * dt_over
    (0 : F) ≤ Q_mismatch ∧
    (Q_mismatch = 0 ↔ (v_res = 0 ∧ dt_over = 0)) := by
  have h1_nonneg : (0 : F) ≤ (C_sw * sq v_res) / 2 := by
    rw [div_eq_mul_inv]
    exact mul_nonneg (mul_nonneg (le_of_lt hC) (sq_nonneg v_res)) (le_of_lt (inv_pos two_pos))
  have hVi_pos : (0 : F) < V_bd * i_clamp := OrderedField.mul_pos hVbd hi
  have h2_nonneg : (0 : F) ≤ (V_bd * i_clamp) * dt_over :=
    mul_nonneg (le_of_lt hVi_pos) hdt
  refine ⟨add_nonneg h1_nonneg h2_nonneg, ?_⟩
  constructor
  · intro h_zero
    have hv0 : v_res = 0 := by
      cases OrderedField.lt_trichotomy v_res 0 with
      | inl hlt =>
        have hne : v_res ≠ 0 := fun h => OrderedField.lt_irrefl 0 (h ▸ hlt)
        have hp : (0 : F) < (C_sw * sq v_res) / 2 :=
          div_pos (OrderedField.mul_pos hC (sq_pos_of_ne_zero hne)) two_pos
        have hsum_pos : (0 : F) < (C_sw * sq v_res) / 2 + (V_bd * i_clamp) * dt_over :=
          add_pos_of_pos_of_nonneg hp h2_nonneg
        rw [h_zero] at hsum_pos
        exact False.elim (OrderedField.lt_irrefl 0 hsum_pos)
      | inr hrest =>
        cases hrest with
        | inl heq => exact heq
        | inr hgt =>
          have hp : (0 : F) < (C_sw * sq v_res) / 2 :=
            div_pos (OrderedField.mul_pos hC (sq_pos_of_ne_zero (ne_of_gt hgt))) two_pos
          have hsum_pos : (0 : F) < (C_sw * sq v_res) / 2 + (V_bd * i_clamp) * dt_over :=
            add_pos_of_pos_of_nonneg hp h2_nonneg
          rw [h_zero] at hsum_pos
          exact False.elim (OrderedField.lt_irrefl 0 hsum_pos)
    have hdt0 : dt_over = 0 := by
      cases (le_iff_lt_or_eq 0 dt_over).mp hdt with
      | inl hlt =>
        have hp2 : (0 : F) < (V_bd * i_clamp) * dt_over := OrderedField.mul_pos hVi_pos hlt
        have hsum_pos : (0 : F) < (C_sw * sq v_res) / 2 + (V_bd * i_clamp) * dt_over :=
          add_pos_of_nonneg_of_pos h1_nonneg hp2
        rw [h_zero] at hsum_pos
        exact False.elim (OrderedField.lt_irrefl 0 hsum_pos)
      | inr heq => exact heq.symm
    exact ⟨hv0, hdt0⟩
  · intro ⟨hv0, hdt0⟩
    unfold sq
    rw [hv0, hdt0, mul_zero, mul_zero, div_eq_mul_inv, zero_mul, mul_zero, add_zero]

/-- Unified Everyday-Hardware Modular Safe-Composition Step (`m60_EverydayHardwareSystemStep`). -/
structure m60_EverydayHardwareSystemStep (F : Type u) [OrderedField F] where
  dt : F
  hdt_pos : (0 : F) < dt
  V_harv : F
  i_harv : F
  hV_harv_nonneg : (0 : F) ≤ V_harv
  hi_harv_nonneg : (0 : F) ≤ i_harv
  dE_reactive : F
  G_zobel : F
  G_cpl : F
  dv_bus_pert : F
  hG_cpl_pos : (0 : F) < G_cpl
  hG_stab_margin : G_cpl < G_zobel
  C_th : F
  K_th : F
  T_amb : F
  T_cutoff : F
  T0 : F
  T1 : F
  T_ln : F
  Q_elec_diss : F
  hC_th_pos : (0 : F) < C_th
  hK_th_pos : (0 : F) < K_th
  hT_amb_pos : (0 : F) < T_amb
  hT_ln_ge_amb : T_amb ≤ T_ln
  hQ_diss_nonneg : (0 : F) ≤ Q_elec_diss
  W_payload : F
  h_elec_balance : dE_reactive + Q_elec_diss + W_payload = dt * (V_harv * i_harv)
  h_thermal_balance : C_th * (T1 - T0) = Q_elec_diss - dt * (K_th * (T_ln - T_amb))

/-- **Theorem 60.5 (Capstone Unified Everyday-Hardware Modular Safe-Composition Master Theorem)**:
    Simultaneously certifies zero harvester backfeed, exact electro-thermal First-Law conservation,
    strict Zobel-CPL negative-resistance bus damping, and Clausius Second-Law entropy positivity! -/
theorem invented_unified_everyday_hardware_system_conservation_and_safety
    (S : m60_EverydayHardwareSystemStep F) :
    (0 : F) ≤ S.dt * S.i_harv ∧
    (S.dE_reactive + S.C_th * (S.T1 - S.T0)) +
      (S.dt * (S.K_th * (S.T_ln - S.T_amb)) + S.W_payload) =
      S.dt * (S.V_harv * S.i_harv) ∧
    (S.dv_bus_pert ≠ 0 →
      (0 : F) < S.dt * ((S.G_zobel - S.G_cpl) * sq S.dv_bus_pert)) ∧
    (0 : F) ≤ dSUniverseStep S.C_th S.T0 S.T1 S.T_ln S.dt S.K_th S.T_amb := by
  have h_no_backfeed : (0 : F) ≤ S.dt * S.i_harv :=
    mul_nonneg (le_of_lt S.hdt_pos) S.hi_harv_nonneg
  have h_first_law :
      (S.dE_reactive + S.C_th * (S.T1 - S.T0)) +
        (S.dt * (S.K_th * (S.T_ln - S.T_amb)) + S.W_payload) =
      S.dt * (S.V_harv * S.i_harv) := by
    rw [S.h_thermal_balance,
        add_assoc S.dE_reactive _ _,
        ← add_assoc (S.Q_elec_diss - S.dt * (S.K_th * (S.T_ln - S.T_amb)))
          (S.dt * (S.K_th * (S.T_ln - S.T_amb))) S.W_payload,
        sub_add_cancel,
        ← add_assoc S.dE_reactive S.Q_elec_diss S.W_payload,
        S.h_elec_balance]
  have h_cpl_damp : S.dv_bus_pert ≠ 0 →
      (0 : F) < S.dt * ((S.G_zobel - S.G_cpl) * sq S.dv_bus_pert) := by
    intro h_ne
    have h_margin : (0 : F) < S.G_zobel - S.G_cpl := by
      have h1 := OrderedField.add_lt_add_left S.hG_stab_margin (-S.G_cpl)
      rw [neg_add_cancel, add_comm (-S.G_cpl) S.G_zobel, ← sub_eq_add_neg] at h1
      exact h1
    exact OrderedField.mul_pos S.hdt_pos
      (OrderedField.mul_pos h_margin (sq_pos_of_ne_zero h_ne))
  have h_second_law :
      (0 : F) ≤ dSUniverseStep S.C_th S.T0 S.T1 S.T_ln S.dt S.K_th S.T_amb := by
    have hT_ln_pos : (0 : F) < S.T_ln := by
      cases (le_iff_lt_or_eq S.T_amb S.T_ln).mp S.hT_ln_ge_amb with
      | inl hlt => exact OrderedField.lt_trans S.hT_amb_pos hlt
      | inr heq => rw [← heq]; exact S.hT_amb_pos
    have hT_ln_ne : S.T_ln ≠ 0 := ne_of_gt hT_ln_pos
    have hT_amb_ne : S.T_amb ≠ 0 := ne_of_gt S.hT_amb_pos
    unfold dSUniverseStep dSDeviceStep
    rw [S.h_thermal_balance]
    have h_clausius_split :
        (S.Q_elec_diss - S.dt * (S.K_th * (S.T_ln - S.T_amb))) / S.T_ln +
          (S.dt * (S.K_th * (S.T_ln - S.T_amb))) / S.T_amb =
        S.Q_elec_diss / S.T_ln +
          (S.dt * S.K_th * sq (S.T_ln - S.T_amb)) / (S.T_ln * S.T_amb) := by
      have h_prod_ne : S.T_ln * S.T_amb ≠ 0 := mul_ne_zero hT_ln_ne hT_amb_ne
      apply eq_of_mul_right_cancel h_prod_ne
      rw [add_mul, add_mul, div_mul_cancel _ h_prod_ne]
      have ht1 :
          ((S.Q_elec_diss - S.dt * (S.K_th * (S.T_ln - S.T_amb))) / S.T_ln) * (S.T_ln * S.T_amb) =
          (S.Q_elec_diss - S.dt * (S.K_th * (S.T_ln - S.T_amb))) * S.T_amb := by
        rw [← mul_assoc _ S.T_ln S.T_amb, div_mul_cancel _ hT_ln_ne]
      have ht2 :
          ((S.dt * (S.K_th * (S.T_ln - S.T_amb))) / S.T_amb) * (S.T_ln * S.T_amb) =
          (S.dt * (S.K_th * (S.T_ln - S.T_amb))) * S.T_ln := by
        rw [mul_comm S.T_ln S.T_amb, ← mul_assoc _ S.T_amb S.T_ln, div_mul_cancel _ hT_amb_ne]
      have ht3 :
          (S.Q_elec_diss / S.T_ln) * (S.T_ln * S.T_amb) = S.Q_elec_diss * S.T_amb := by
        rw [← mul_assoc _ S.T_ln S.T_amb, div_mul_cancel _ hT_ln_ne]
      rw [ht1, ht2, ht3, sub_mul, sub_eq_add_neg,
          add_assoc (S.Q_elec_diss * S.T_amb) _ _,
          add_comm (- _) ((S.dt * (S.K_th * (S.T_ln - S.T_amb))) * S.T_ln),
          ← sub_eq_add_neg, ← mul_sub (S.dt * (S.K_th * (S.T_ln - S.T_amb))) S.T_ln S.T_amb]
      unfold sq
      rw [← mul_assoc S.dt S.K_th (S.T_ln - S.T_amb),
          mul_assoc (S.dt * S.K_th) (S.T_ln - S.T_amb) (S.T_ln - S.T_amb)]
    rw [h_clausius_split]
    have h_term1 : (0 : F) ≤ S.Q_elec_diss / S.T_ln := by
      rw [div_eq_mul_inv]
      exact mul_nonneg S.hQ_diss_nonneg (le_of_lt (inv_pos hT_ln_pos))
    have h_term2 : (0 : F) ≤ (S.dt * S.K_th * sq (S.T_ln - S.T_amb)) / (S.T_ln * S.T_amb) := by
      rw [div_eq_mul_inv]
      exact mul_nonneg
        (mul_nonneg (le_of_lt (OrderedField.mul_pos S.hdt_pos S.hK_th_pos)) (sq_nonneg _))
        (le_of_lt (inv_pos (OrderedField.mul_pos hT_ln_pos S.hT_amb_pos)))
    exact add_nonneg h_term1 h_term2
  exact ⟨h_no_backfeed, h_first_law, h_cpl_damp, h_second_law⟩

end ZeroVoltageSoftSwitchingAndHardwareCatalogModule
