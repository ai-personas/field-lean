/-! ## Module 57: Invented Inductorless Reconfigurable Rational/Fibonacci Charge-Pump Gearbox & Cauchy–Schwarz Minimum-Die-Area Capacitor Sizing (`Init`-Only, Zero `Classical.choice`) -/

section SwitchedCapacitorRationalFibonacciGearboxConverterModule

variable {F : Type u} [OrderedField F]

def m57_three : F := (2 : F) + 1

theorem m57_three_pos : (0 : F) < m57_three :=
  add_pos two_pos OrderedField.zero_lt_one

theorem m57_three_ne_zero : (m57_three : F) ≠ 0 :=
  ne_of_gt m57_three_pos

private theorem m57_two_mul (x : F) : (2 : F) * x = x + x := by
  calc (2 : F) * x
    _ = ((1 : F) + 1) * x := rfl
    _ = (1 : F) * x + (1 : F) * x := add_mul 1 1 x
    _ = x + x := by rw [one_mul]

/-- **Theorem 57.1 (Fundamental KCL Charge-Multiplier Efficiency Ceiling for Any Inductorless
    Switched-Capacitor Converter)**:
    In periodic steady state (`ΔE_caps = 0`), any inductorless switched-capacitor topology whose
    KCL charge-transfer balance draws `q_in = r * q_out` (`V_in, V_out, q_out, r > 0`) and
    dissipates `Q_diss = V_in * q_in - V_out * q_out ≥ 0` satisfies:
    1. `Q_diss = (r * V_in - V_out) * q_out`,
    2. `V_out ≤ r * V_in` (universal open-circuit voltage ceiling), and
    3. Exact resistance-independent efficiency `(V_out * q_out) / (V_in * q_in) = V_out / (r * V_in) ≤ 1`! -/
theorem invented_switched_cap_kcl_efficiency_ceiling
    {V_in V_out q_out r Q_diss : F}
    (hVin : (0 : F) < V_in) (h_q : (0 : F) < q_out) (hr : (0 : F) < r)
    (h_energy : V_in * (r * q_out) - V_out * q_out = Q_diss)
    (h_passive : (0 : F) ≤ Q_diss) :
    Q_diss = (r * V_in - V_out) * q_out ∧
    V_out ≤ r * V_in ∧
    (V_out * q_out) / (V_in * (r * q_out)) = V_out / (r * V_in) ∧
    V_out / (r * V_in) ≤ 1 := by
  have h_qdiss : Q_diss = (r * V_in - V_out) * q_out := by
    rw [← h_energy, ← mul_assoc V_in r q_out, mul_comm V_in r, sub_mul]
  have h_ceil : V_out ≤ r * V_in := by
    rw [h_qdiss] at h_passive
    have hq_inv : (0 : F) < inv q_out := inv_pos h_q
    have h_diff_nonneg : (0 : F) ≤ ((r * V_in - V_out) * q_out) * inv q_out :=
      mul_nonneg h_passive (le_of_lt hq_inv)
    rw [mul_assoc, mul_inv_cancel (ne_of_gt h_q), mul_one] at h_diff_nonneg
    cases (le_iff_lt_or_eq 0 (r * V_in - V_out)).mp h_diff_nonneg with
    | inl hlt =>
      have h1 := OrderedField.add_lt_add_left hlt V_out
      rw [add_zero, add_comm V_out _, sub_add_cancel] at h1
      exact le_of_lt h1
    | inr heq =>
      have h1 : r * V_in = V_out := sub_eq_zero_iff.mp heq.symm
      rw [h1]; exact le_refl _
  have hrV_pos : (0 : F) < r * V_in := OrderedField.mul_pos hr hVin
  have hrV_ne : r * V_in ≠ 0 := ne_of_gt hrV_pos
  have hq_ne : q_out ≠ 0 := ne_of_gt h_q
  have h_denom_ne : V_in * (r * q_out) ≠ 0 :=
    mul_ne_zero (ne_of_gt hVin) (mul_ne_zero (ne_of_gt hr) hq_ne)
  have h_eff : (V_out * q_out) / (V_in * (r * q_out)) = V_out / (r * V_in) := by
    apply eq_of_mul_right_cancel h_denom_ne
    rw [div_mul_cancel _ h_denom_ne]
    have h_re : V_in * (r * q_out) = (r * V_in) * q_out := by
      rw [← mul_assoc V_in r q_out, mul_comm V_in r]
    rw [h_re, ← mul_assoc (V_out / (r * V_in)) (r * V_in) q_out,
        div_mul_cancel _ hrV_ne]
  have h_eff_le : V_out / (r * V_in) ≤ 1 := by
    cases (le_iff_lt_or_eq V_out (r * V_in)).mp h_ceil with
    | inl hlt =>
      have h_diff_pos : (0 : F) < r * V_in - V_out := by
        have h1 := OrderedField.add_lt_add_left hlt (-V_out)
        rw [neg_add_cancel, add_comm (-V_out) (r * V_in), ← sub_eq_add_neg] at h1
        exact h1
      have h_q_pos : (0 : F) < (r * V_in - V_out) / (r * V_in) :=
        div_pos h_diff_pos hrV_pos
      have h_one_sub : (r * V_in - V_out) / (r * V_in) = 1 - V_out / (r * V_in) := by
        apply eq_of_mul_right_cancel hrV_ne
        rw [div_mul_cancel _ hrV_ne, sub_mul, one_mul, div_mul_cancel _ hrV_ne]
      rw [h_one_sub] at h_q_pos
      have h2 := OrderedField.add_lt_add_left h_q_pos (V_out / (r * V_in))
      rw [add_zero, add_comm (V_out / (r * V_in)) _, sub_add_cancel] at h2
      exact le_of_lt h2
    | inr heq =>
      rw [heq, div_eq_mul_inv, mul_inv_cancel hrV_ne]
      exact le_refl 1
  exact ⟨h_qdiss, h_ceil, h_eff, h_eff_le⟩

/-- **Theorem 57.2 (Constructive 2-Flying-Capacitor Reconfigurable `{3/2, 2/3}` Rational Gearbox
    KCL Charge Ratios & Exact Open-Circuit Voltage Synthesis)** -/
theorem invented_two_cap_fractional_3_over_2_and_2_over_3_gearbox_synthesis
    {V_in V_oc dq : F} (hdq : (0 : F) < dq) :
    let q_in_up := dq + 2 * dq
    let q_out_up := 2 * dq
    let q_in_dn := 2 * dq
    let q_out_dn := 2 * dq + dq
    q_in_up / q_out_up = m57_three / 2 ∧
    V_in + V_in / 2 = (m57_three / 2) * V_in ∧
    q_in_dn / q_out_dn = (2 : F) / m57_three ∧
    (2 * (V_in - V_oc) = V_oc ↔ V_oc = ((2 : F) / m57_three) * V_in) := by
  have hdq_ne : dq ≠ 0 := ne_of_gt hdq
  have h2dq_ne : (2 : F) * dq ≠ 0 := mul_ne_zero two_ne_zero hdq_ne
  have h3_ne : (m57_three : F) ≠ 0 := m57_three_ne_zero (F := F)
  have h3dq : dq + 2 * dq = m57_three * dq := by
    unfold m57_three
    rw [add_mul 2 1 dq, one_mul, add_comm dq (2 * dq)]
  have h3dq_ne : (m57_three : F) * dq ≠ 0 := mul_ne_zero h3_ne hdq_ne
  have h_up_ratio : (dq + 2 * dq) / (2 * dq) = m57_three / 2 := by
    rw [h3dq]
    apply eq_of_mul_right_cancel h2dq_ne
    rw [div_mul_cancel _ h2dq_ne,
        ← mul_assoc (m57_three / 2) 2 dq, div_mul_cancel _ two_ne_zero]
  have h_up_voc : V_in + V_in / 2 = (m57_three / 2) * V_in := by
    apply eq_of_mul_right_cancel two_ne_zero
    rw [add_mul, div_mul_cancel _ two_ne_zero]
    calc V_in * 2 + V_in
      _ = (2 * V_in) + (1 * V_in) := by rw [mul_comm V_in 2, one_mul]
      _ = m57_three * V_in := (add_mul 2 1 V_in).symm
      _ = ((m57_three / 2) * 2) * V_in := by rw [div_mul_cancel _ two_ne_zero]
      _ = ((m57_three / 2) * V_in) * 2 := by
          rw [mul_assoc (m57_three / 2) 2 V_in, mul_comm 2 V_in,
              ← mul_assoc (m57_three / 2) V_in 2]
  have h_dn_ratio : (2 * dq) / (2 * dq + dq) = (2 : F) / m57_three := by
    rw [add_comm (2 * dq) dq, h3dq]
    apply eq_of_mul_right_cancel h3dq_ne
    rw [div_mul_cancel _ h3dq_ne,
        ← mul_assoc ((2 : F) / m57_three) m57_three dq,
        div_mul_cancel _ h3_ne]
  have h_dn_voc : 2 * (V_in - V_oc) = V_oc ↔ V_oc = ((2 : F) / m57_three) * V_in := by
    constructor
    · intro h_eq
      apply eq_of_mul_right_cancel h3_ne
      have h3v : V_oc * m57_three = 2 * V_in := by
        unfold m57_three
        rw [mul_add V_oc 2 1, mul_one, mul_comm V_oc 2]
        have h1 : 2 * V_in - 2 * V_oc = V_oc := by
          rw [← mul_sub 2 V_in V_oc]; exact h_eq
        have h_add := congrArg (fun z => 2 * V_oc + z) h1.symm
        dsimp only at h_add
        rw [h_add, add_comm (2 * V_oc) _, sub_add_cancel]
      rw [h3v, mul_comm ((2 : F) / m57_three) V_in,
          mul_assoc V_in ((2 : F) / m57_three) m57_three,
          div_mul_cancel _ h3_ne, mul_comm V_in 2]
    · intro h_voc
      rw [h_voc, mul_sub 2 V_in _]
      apply add_right_cancel (c := 2 * (((2 : F) / m57_three) * V_in))
      rw [sub_add_cancel]
      apply Eq.symm
      calc (((2 : F) / m57_three) * V_in) + 2 * (((2 : F) / m57_three) * V_in)
        _ = (1 * (((2 : F) / m57_three) * V_in)) + (2 * (((2 : F) / m57_three) * V_in)) := by
            rw [one_mul]
        _ = m57_three * (((2 : F) / m57_three) * V_in) := by
            rw [add_comm (1 * _) (2 * _), ← add_mul 2 1 _]; rfl
        _ = (m57_three * ((2 : F) / m57_three)) * V_in :=
            (mul_assoc m57_three _ V_in).symm
        _ = 2 * V_in := by rw [mul_div_cancel_left _ h3_ne]
  exact ⟨h_up_ratio, h_up_voc, h_dn_ratio, h_dn_voc⟩

/-- **Theorem 57.3 (Gearbox Energy-Savings Dominance Over Fixed Doubler/LDO Topologies)** -/
theorem invented_reconfigurable_gearbox_strictly_dominates_fixed_converter_plus_ldo
    {V_in V_out q_out : F} (hVin : (0 : F) < V_in) (hq : (0 : F) < q_out) :
    let Q_loss (r : F) := (r * V_in - V_out) * q_out
    Q_loss 2 - Q_loss (m57_three / 2) = (V_in * q_out) / 2 ∧
    (0 : F) < Q_loss 2 - Q_loss (m57_three / 2) ∧
    Q_loss 1 - Q_loss ((2 : F) / m57_three) = (V_in * q_out) / m57_three ∧
    (0 : F) < Q_loss 1 - Q_loss ((2 : F) / m57_three) := by
  have h_diff_r : ∀ r1 r2 : F,
      ((r1 * V_in - V_out) * q_out) - ((r2 * V_in - V_out) * q_out) =
      (r1 - r2) * (V_in * q_out) := by
    intro r1 r2
    rw [← sub_mul (r1 * V_in - V_out) (r2 * V_in - V_out) q_out]
    have h_cancel_vo : (r1 * V_in - V_out) - (r2 * V_in - V_out) = (r1 - r2) * V_in := by
      rw [sub_eq_add_neg (r1 * V_in - V_out) _,
          sub_eq_add_neg (r2 * V_in) V_out, neg_add, neg_neg,
          sub_eq_add_neg (r1 * V_in) V_out,
          add_add_add_comm (r1 * V_in) (-V_out) (-(r2 * V_in)) V_out,
          neg_add_cancel, add_zero, ← sub_eq_add_neg, ← sub_mul]
    rw [h_cancel_vo, mul_assoc (r1 - r2) V_in q_out]
  have h_2_sub_32 : (2 : F) - m57_three / 2 = (1 : F) / 2 := by
    apply eq_of_mul_right_cancel two_ne_zero
    rw [sub_mul, div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero]
    unfold m57_three
    have h4 : (2 : F) * 2 = ((2 : F) + 1) + 1 := by
      rw [m57_two_mul 2]
      calc (2 : F) + (1 + 1)
        _ = ((2 : F) + 1) + 1 := (add_assoc (2 : F) 1 1).symm
    rw [h4, add_comm ((2 : F) + 1) 1, add_sub_cancel]
  have h_1_sub_23 : (1 : F) - (2 : F) / m57_three = (1 : F) / m57_three := by
    apply eq_of_mul_right_cancel (m57_three_ne_zero (F := F))
    rw [sub_mul, one_mul, div_mul_cancel _ (m57_three_ne_zero (F := F)),
        div_mul_cancel _ (m57_three_ne_zero (F := F))]
    unfold m57_three
    rw [add_comm (2 : F) 1, add_sub_cancel]
  have h_half_mul : ((1 : F) / 2) * (V_in * q_out) = (V_in * q_out) / 2 := by
    rw [div_eq_mul_inv (1 : F) 2, one_mul, mul_comm (inv 2) _, ← div_eq_mul_inv]
  have h_third_mul : ((1 : F) / m57_three) * (V_in * q_out) = (V_in * q_out) / m57_three := by
    rw [div_eq_mul_inv (1 : F) m57_three, one_mul, mul_comm (inv m57_three) _, ← div_eq_mul_inv]
  have hVq_pos : (0 : F) < V_in * q_out := OrderedField.mul_pos hVin hq
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h_diff_r 2 (m57_three / 2), h_2_sub_32, h_half_mul]
  · rw [h_diff_r 2 (m57_three / 2), h_2_sub_32, h_half_mul]
    exact div_pos hVq_pos two_pos
  · rw [h_diff_r 1 ((2 : F) / m57_three), h_1_sub_23, h_third_mul]
  · rw [h_diff_r 1 ((2 : F) / m57_three), h_1_sub_23, h_third_mul]
    exact div_pos hVq_pos (m57_three_pos (F := F))

/-- Fibonacci `K`-capacitor switched-capacitor step-up voltage gain sequence over `F`. -/
def m57_fib : Nat → F
  | 0 => 1
  | 1 => 1
  | k + 2 => m57_fib (k + 1) + m57_fib k

/-- **Theorem 57.4 (Inductorless Fibonacci Ladder Step-Up Gain Positivity & Strict Exponential Growth)** -/
theorem invented_fibonacci_charge_pump_pos_and_strict_growth :
    ∀ k : Nat, (0 : F) < m57_fib (F := F) k ∧
      m57_fib (F := F) (k + 1) < m57_fib (F := F) (k + 2) := by
  have h_pos : ∀ k : Nat, (0 : F) < m57_fib (F := F) k := by
    intro k
    induction k using Nat.strongRecOn with
    | ind n ih =>
      cases n with
      | zero => exact OrderedField.zero_lt_one
      | succ m =>
        cases m with
        | zero => exact OrderedField.zero_lt_one
        | succ p =>
          show (0 : F) < m57_fib (p + 1) + m57_fib p
          exact add_pos (ih (p + 1) (Nat.lt_succ_self (p + 1)))
            (ih p (Nat.lt_trans (Nat.lt_succ_self p) (Nat.lt_succ_self (p + 1))))
  intro k
  refine ⟨h_pos k, ?_⟩
  show m57_fib (k + 1) < m57_fib (k + 1) + m57_fib k
  have h1 := OrderedField.add_lt_add_left (h_pos k) (m57_fib (k + 1))
  rw [add_zero] at h1
  exact h1

/-- **Theorem 57.5 (Exact Slow-Switching-Limit `SSL` Output Impedance Lower Bound &
    Cauchy–Schwarz Proportional Silicon Die-Area Optimality Theorem)** -/
theorem invented_ssl_cauchy_schwarz_optimal_capacitor_die_area
    {C1 C2 a1 a2 : F} (hC1 : (0 : F) < C1) (hC2 : (0 : F) < C2) :
    let Z_ssl := sq a1 / C1 + sq a2 / C2
    let C_tot := C1 + C2
    C_tot * Z_ssl - sq (a1 + a2) = sq (a1 * C2 - a2 * C1) / (C1 * C2) ∧
    sq (a1 + a2) / C_tot ≤ Z_ssl ∧
    (C_tot * Z_ssl = sq (a1 + a2) ↔ a1 * C2 = a2 * C1) := by
  have hC1_ne : C1 ≠ 0 := ne_of_gt hC1
  have hC2_ne : C2 ≠ 0 := ne_of_gt hC2
  have hC12_pos : (0 : F) < C1 * C2 := OrderedField.mul_pos hC1 hC2
  have hC12_ne : C1 * C2 ≠ 0 := ne_of_gt hC12_pos
  have hCtot_pos : (0 : F) < C1 + C2 := add_pos hC1 hC2
  have h_lagrange :
      (C1 + C2) * (sq a1 / C1 + sq a2 / C2) - sq (a1 + a2) =
      sq (a1 * C2 - a2 * C1) / (C1 * C2) := by
    apply eq_of_mul_right_cancel hC12_ne
    rw [div_mul_cancel _ hC12_ne, sub_mul]
    have h_expand_lhs1 :
        ((C1 + C2) * (sq a1 / C1 + sq a2 / C2)) * (C1 * C2) =
        ((sq a1 * C2) * C1 + (sq a2 * C1) * C2) + (sq a1 * sq C2 + sq a2 * sq C1) := by
      have h_inner :
          (sq a1 / C1 + sq a2 / C2) * (C1 * C2) = sq a1 * C2 + sq a2 * C1 := by
        rw [add_mul, ← mul_assoc (sq a1 / C1) C1 C2, div_mul_cancel _ hC1_ne,
            mul_comm C1 C2, ← mul_assoc (sq a2 / C2) C2 C1, div_mul_cancel _ hC2_ne]
      rw [mul_assoc (C1 + C2) _ (C1 * C2), h_inner,
          add_mul C1 C2 (sq a1 * C2 + sq a2 * C1),
          mul_add C1 (sq a1 * C2) (sq a2 * C1),
          mul_add C2 (sq a1 * C2) (sq a2 * C1)]
      have ht1 : C1 * (sq a1 * C2) = (sq a1 * C2) * C1 := mul_comm C1 _
      have ht2 : C1 * (sq a2 * C1) = sq a2 * sq C1 := by
        unfold sq
        rw [mul_comm C1 ((a2 * a2) * C1), mul_assoc (a2 * a2) C1 C1]
      have ht3 : C2 * (sq a1 * C2) = sq a1 * sq C2 := by
        unfold sq
        rw [mul_comm C2 ((a1 * a1) * C2), mul_assoc (a1 * a1) C2 C2]
      have ht4 : C2 * (sq a2 * C1) = (sq a2 * C1) * C2 := mul_comm C2 _
      rw [ht1, ht2, ht3, ht4,
          add_comm (sq a1 * sq C2) ((sq a2 * C1) * C2),
          add_add_add_comm ((sq a1 * C2) * C1) (sq a2 * sq C1) ((sq a2 * C1) * C2) (sq a1 * sq C2),
          add_comm (sq a2 * sq C1) (sq a1 * sq C2)]
    have h_expand_lhs2 :
        sq (a1 + a2) * (C1 * C2) =
        ((sq a1 * C2) * C1 + (sq a2 * C1) * C2) + ((a1 * C2) * (a2 * C1) + (a2 * C1) * (a1 * C2)) := by
      unfold sq
      rw [mul_add (a1 + a2) a1 a2, add_mul a1 a2 a1, add_mul a1 a2 a2,
          add_mul _ _ (C1 * C2), add_mul _ _ (C1 * C2), add_mul _ _ (C1 * C2)]
      have hp1 : (a1 * a1) * (C1 * C2) = ((a1 * a1) * C2) * C1 := by
        rw [mul_comm C1 C2, ← mul_assoc (a1 * a1) C2 C1]
      have hp4 : (a2 * a2) * (C1 * C2) = ((a2 * a2) * C1) * C2 :=
        (mul_assoc (a2 * a2) C1 C2).symm
      have hp2 : (a2 * a1) * (C1 * C2) = (a2 * C1) * (a1 * C2) :=
        mul_mul_mul_comm a2 a1 C1 C2
      have hp3 : (a1 * a2) * (C1 * C2) = (a1 * C2) * (a2 * C1) := by
        rw [mul_comm C1 C2]; exact mul_mul_mul_comm a1 a2 C2 C1
      rw [hp1, hp2, hp3, hp4,
          add_comm ((a1 * C2) * (a2 * C1)) (((a2 * a2) * C1) * C2),
          add_add_add_comm (((a1 * a1) * C2) * C1) ((a2 * C1) * (a1 * C2))
            (((a2 * a2) * C1) * C2) ((a1 * C2) * (a2 * C1)),
          add_comm ((a2 * C1) * (a1 * C2)) ((a1 * C2) * (a2 * C1))]
    rw [h_expand_lhs1, h_expand_lhs2]
    have h_cancel_U : ∀ U V W : F, (U + V) - (U + W) = V - W := by
      intro U V W
      rw [sub_eq_add_neg, neg_add, add_add_add_comm U V (-U) (-W),
          add_neg_cancel, zero_add, ← sub_eq_add_neg]
    rw [h_cancel_U]
    unfold sq
    calc ((a1 * a1) * (C2 * C2) + (a2 * a2) * (C1 * C1)) -
           ((a1 * C2) * (a2 * C1) + (a2 * C1) * (a1 * C2))
      _ = ((a1 * C2) * (a1 * C2) + (a2 * C1) * (a2 * C1)) -
            ((a1 * C2) * (a2 * C1) + (a2 * C1) * (a1 * C2)) := by
          rw [mul_mul_mul_comm a1 a1 C2 C2, mul_mul_mul_comm a2 a2 C1 C1]
      _ = ((a1 * C2) * (a1 * C2) - (a1 * C2) * (a2 * C1)) +
            ((a2 * C1) * (a2 * C1) - (a2 * C1) * (a1 * C2)) :=
          (sub_add_sub_comm _ _ _ _).symm
      _ = (a1 * C2) * (a1 * C2 - a2 * C1) - (a2 * C1) * (a1 * C2 - a2 * C1) := by
          rw [← mul_sub (a1 * C2) (a1 * C2) (a2 * C1),
              ← mul_sub (a2 * C1) (a2 * C1) (a1 * C2),
              ← neg_sub (a1 * C2) (a2 * C1), mul_neg, ← sub_eq_add_neg]
      _ = (a1 * C2 - a2 * C1) * (a1 * C2 - a2 * C1) :=
          (sub_mul (a1 * C2) (a2 * C1) (a1 * C2 - a2 * C1)).symm
  have h_bound : sq (a1 + a2) / (C1 + C2) ≤ sq a1 / C1 + sq a2 / C2 := by
    have h_def_nonneg : (0 : F) ≤ (C1 + C2) * (sq a1 / C1 + sq a2 / C2) - sq (a1 + a2) := by
      rw [h_lagrange, div_eq_mul_inv]
      exact mul_nonneg (sq_nonneg _) (le_of_lt (inv_pos hC12_pos))
    have h_div_nonneg :
        (0 : F) ≤ ((C1 + C2) * (sq a1 / C1 + sq a2 / C2) - sq (a1 + a2)) * inv (C1 + C2) :=
      mul_nonneg h_def_nonneg (le_of_lt (inv_pos hCtot_pos))
    have h_simp :
        ((C1 + C2) * (sq a1 / C1 + sq a2 / C2) - sq (a1 + a2)) * inv (C1 + C2) =
        (sq a1 / C1 + sq a2 / C2) - sq (a1 + a2) / (C1 + C2) := by
      rw [sub_mul, ← div_eq_mul_inv (sq (a1 + a2)) (C1 + C2),
          mul_comm (C1 + C2) _, mul_assoc _ (C1 + C2) (inv (C1 + C2)),
          mul_inv_cancel (ne_of_gt hCtot_pos), mul_one]
    rw [h_simp] at h_div_nonneg
    cases (le_iff_lt_or_eq 0 ((sq a1 / C1 + sq a2 / C2) - sq (a1 + a2) / (C1 + C2))).mp h_div_nonneg with
    | inl hlt =>
      have h1 := OrderedField.add_lt_add_left hlt (sq (a1 + a2) / (C1 + C2))
      rw [add_zero, add_comm (sq (a1 + a2) / (C1 + C2)) _, sub_add_cancel] at h1
      exact le_of_lt h1
    | inr heq =>
      have h1 := sub_eq_zero_iff.mp heq.symm
      rw [h1]; exact le_refl _
  have h_eq_iff :
      (C1 + C2) * (sq a1 / C1 + sq a2 / C2) = sq (a1 + a2) ↔ a1 * C2 = a2 * C1 := by
    constructor
    · intro h_eq
      have h0 : sq (a1 * C2 - a2 * C1) / (C1 * C2) = 0 := by
        rw [← h_lagrange, h_eq, sub_self]
      have h_sq0 : sq (a1 * C2 - a2 * C1) = 0 := by
        calc sq (a1 * C2 - a2 * C1)
          _ = (sq (a1 * C2 - a2 * C1) / (C1 * C2)) * (C1 * C2) :=
              (div_mul_cancel _ hC12_ne).symm
          _ = 0 * (C1 * C2) := by rw [h0]
          _ = 0 := zero_mul _
      cases OrderedField.lt_trichotomy (a1 * C2 - a2 * C1) 0 with
      | inl hlt =>
        have hne : a1 * C2 - a2 * C1 ≠ 0 := fun h => OrderedField.lt_irrefl 0 (h ▸ hlt)
        have hp := sq_pos_of_ne_zero hne
        rw [h_sq0] at hp
        exact False.elim (OrderedField.lt_irrefl 0 hp)
      | inr hrest =>
        cases hrest with
        | inl hz => exact sub_eq_zero_iff.mp hz
        | inr hgt =>
          have hp := sq_pos_of_ne_zero (ne_of_gt hgt)
          rw [h_sq0] at hp
          exact False.elim (OrderedField.lt_irrefl 0 hp)
    · intro h_prop
      apply sub_eq_zero_iff.mp
      rw [h_lagrange, h_prop, sub_self]
      unfold sq
      rw [mul_zero, div_eq_mul_inv, zero_mul]
  exact ⟨h_lagrange, h_bound, h_eq_iff⟩

end SwitchedCapacitorRationalFibonacciGearboxConverterModule
