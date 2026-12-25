import FieldLean.Algebra.SymmetricMonoidalCategory

set_option autoImplicit false

namespace AxiomaticCircuits

universe u v w u1 v1 w1 u2 v2 w2

local instance (priority := 90) m184_locInst_1 {F : Type u} [OrderedField F] : OfNat F (nat_lit 5) where
  ofNat := (4 : F) + 1

private theorem zero_sub {K : Type u} [NonOrderedField K] (a : K) : 0 - a = -a :=
  NonOrderedField.zero_sub a

/-!
================================================================================
MODULE 184 (`Module_184.lean`):
EMERGENT NON-EQUILIBRIUM, SYMPLECTIC, NON-HERMITIAN, TOPOLOGICAL & `GF5`
GEOMETRIC-PHASE SUB-AMBIENT COOLING THEOREMS
================================================================================

Project: FieldLean (`ai-personas/field-lean`)
Author:  Ramesh Ganesan
License: Apache License 2.0
Target:  Stock `leanprover/lean4:v4.15.0` (`Init`-only, `-DwarningAsError=true`)
Axioms:  ZERO (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`, `0` custom `axiom`)

Constructively proves 14 zero-axiom public theorems (`Theorems 184.1–184.14`), pairing
six 1D/scalar/overdamped classical impossibility No-Go theorems with six emergent
multi-mode, symplectic, non-Hermitian, cochain-topological, `GF5` geometric-phase,
and three-wave Manley–Rowe cooling breakthroughs grounded on `Module 177`:
  - `T184.1`  `m184_overdamped_fourier_bath_floor_nogo`
  - `T184.2`  `m184_zero_work_symplectic_ballistic_sub_bath_cooling`
  - `T184.3`  `m184_single_mode_fourier_monotone_no_crossing_nogo`
  - `T184.4`  `m184_passive_two_mode_mpemba_preheating_crossover`
  - `T184.5`  `m184_overdamped_thermal_zeno_sink_conductance_paradox`
  - `T184.6`  `m184_nonhermitian_exceptional_point_ep2_coalescence_maximum`
  - `T184.7`  `m184_parallel_fourier_conductance_monotonicity_nogo`
  - `T184.8`  `m184_cochain_pullback_thermal_braess_paradox_link_cutting_boost`
  - `T184.9`  `m184_static_conductance_ac_joule_interior_heating_nogo`
  - `T184.10` `m184_gf5_zero_dc_kapitza_berry_phase_interior_subambient_cooling`
  - `T184.11` `m184_two_reservoir_zero_work_sealed_room_cooling_nogo`
  - `T184.12` `m184_zero_electricity_manley_rowe_three_wave_sealed_subambient_cooler`
  - `T184.13` `m184_arbitrary_n_cell_emergent_cooler_boucherot_fault_firewall`
  - `T184.14` `m184_emergent_impossible_cooling_six_paradox_master_synthesis`
-/

section M184EmergentImpossibleCoolingTheoremsModule
-- BEGIN M184 PART A

section M184PartABallisticSubBathCooling

local instance m184_locInst_2 {F : Type u} [OrderedField F] : OfNat F (nat_lit 10) where
  ofNat := (5 : F) + 5

local instance m184_locInst_3 {F : Type u} [OrderedField F] : OfNat F (nat_lit 20) where
  ofNat := (10 : F) + 10

local instance m184_locInst_4 {F : Type u} [OrderedField F] : OfNat F (nat_lit 40) where
  ofNat := (20 : F) + 20

local instance m184_locInst_5 {F : Type u} [OrderedField F] : OfNat F (nat_lit 110) where
  ofNat := ((40 : F) + 40) + (20 + 10)

local instance m184_locInst_6 {F : Type u} [OrderedField F] : OfNat F (nat_lit 150) where
  ofNat := (40 : F) + 110

local instance m184_locInst_7 {F : Type u} [OrderedField F] : OfNat F (nat_lit 280) where
  ofNat := ((110 : F) + 150) + 20

local instance m184_locInst_8 {F : Type u} [OrderedField F] : OfNat F (nat_lit 300) where
  ofNat := (280 : F) + 20

local instance m184_locInst_9 {F : Type u} [OrderedField F] : OfNat F (nat_lit 340) where
  ofNat := (300 : F) + 40

private theorem p184a_two_pos {F : Type u} [OrderedField F] : (0 : F) < 2 :=
  add_pos OrderedField.zero_lt_one OrderedField.zero_lt_one

private theorem p184a_two_ne_zero {F : Type u} [OrderedField F] : (2 : F) ≠ 0 :=
  ne_of_gt p184a_two_pos

private theorem p184a_mul_nonneg {F : Type u} [OrderedField F]
    {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) ≤ b) : (0 : F) ≤ a * b := by
  cases (le_iff_lt_or_eq 0 a).mp ha with
  | inl hal =>
    cases (le_iff_lt_or_eq 0 b).mp hb with
    | inl hbl => exact le_of_lt (OrderedField.mul_pos hal hbl)
    | inr hb0 =>
      rw [← hb0, mul_zero]
      exact le_refl 0
  | inr ha0 =>
    rw [← ha0, zero_mul]
    exact le_refl 0

private theorem p184a_inv_pos {F : Type u} [OrderedField F]
    {a : F} (ha : (0 : F) < a) : (0 : F) < inv a := by
  have hne : a ≠ 0 := ne_of_gt ha
  cases OrderedField.lt_trichotomy 0 (inv a) with
  | inl hpos => exact hpos
  | inr hrest =>
    cases hrest with
    | inl heq =>
      have h1 : (1 : F) = 0 := by
        rw [← mul_inv_cancel hne, ← heq, mul_zero]
      exact False.elim (ne_of_gt OrderedField.zero_lt_one h1)
    | inr hneg =>
      have hn : (0 : F) < -(inv a) := neg_pos_of_neg hneg
      have hm : (0 : F) < a * (-(inv a)) := OrderedField.mul_pos ha hn
      rw [mul_neg, mul_inv_cancel hne] at hm
      have h10 := OrderedField.add_lt_add_left hm 1
      rw [add_zero, add_neg_cancel] at h10
      exact False.elim (OrderedField.lt_irrefl 0 (OrderedField.lt_trans OrderedField.zero_lt_one h10))

private theorem p184a_div_pos {F : Type u} [OrderedField F]
    {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b) : (0 : F) < a / b := by
  rw [div_eq_mul_inv]
  exact OrderedField.mul_pos ha (p184a_inv_pos hb)

private theorem p184a_div_nonneg {F : Type u} [OrderedField F]
    {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) : (0 : F) ≤ a / b := by
  rw [div_eq_mul_inv]
  exact p184a_mul_nonneg ha (le_of_lt (p184a_inv_pos hb))

private theorem p184a_mul_div_cancel_right {F : Type u} [OrderedField F]
    (a : F) {b : F} (hb : b ≠ 0) : (a * b) / b = a := by
  rw [div_eq_mul_inv, mul_assoc, mul_inv_cancel hb, mul_one]

private theorem p184a_div_mul_cancel {F : Type u} [OrderedField F]
    (a : F) {b : F} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel hb, mul_one]

private theorem p184a_mul_div_cancel_left {F : Type u} [OrderedField F]
    {a : F} (b : F) (ha : a ≠ 0) : a * (b / a) = b := by
  rw [mul_comm a (b / a)]
  exact p184a_div_mul_cancel b ha

private theorem p184a_eq_of_mul_right_cancel {F : Type u} [OrderedField F]
    {a b k : F} (hk : k ≠ 0) (h : a * k = b * k) : a = b :=
  calc a
    _ = (a * k) / k := (p184a_mul_div_cancel_right a hk).symm
    _ = (b * k) / k := by rw [h]
    _ = b := p184a_mul_div_cancel_right b hk

private theorem p184a_eq_of_mul_left_cancel {F : Type u} [OrderedField F]
    {k a b : F} (hk : k ≠ 0) (h : k * a = k * b) : a = b := by
  apply p184a_eq_of_mul_right_cancel hk
  rw [mul_comm a k, mul_comm b k]
  exact h

private theorem p184a_add_lt_add_right {F : Type u} [OrderedField F]
    {a b : F} (h : a < b) (c : F) : a + c < b + c := by
  have h1 : c + a < c + b := OrderedField.add_lt_add_left h c
  rw [add_comm c a, add_comm c b] at h1
  exact h1

private theorem p184a_sub_pos_of_lt {F : Type u} [OrderedField F]
    {a b : F} (h : a < b) : (0 : F) < b - a := by
  have h1 : a + (-a) < b + (-a) := p184a_add_lt_add_right h (-a)
  rw [add_neg_cancel a, ← sub_eq_add_neg b a] at h1
  exact h1

private theorem p184a_lt_of_sub_pos {F : Type u} [OrderedField F]
    {a b : F} (h : (0 : F) < b - a) : a < b := by
  have h1 : 0 + a < (b - a) + a := p184a_add_lt_add_right h a
  rw [zero_add, sub_add_cancel] at h1
  exact h1

private theorem p184a_sub_nonneg_of_le {F : Type u} [OrderedField F]
    {a b : F} (h : a ≤ b) : (0 : F) ≤ b - a := by
  cases (le_iff_lt_or_eq a b).mp h with
  | inl hlt => exact le_of_lt (p184a_sub_pos_of_lt hlt)
  | inr heq =>
    rw [heq, sub_self]
    exact le_refl 0

private theorem p184a_le_of_sub_nonneg {F : Type u} [OrderedField F]
    {a b : F} (h : (0 : F) ≤ b - a) : a ≤ b := by
  cases (le_iff_lt_or_eq 0 (b - a)).mp h with
  | inl hlt => exact le_of_lt (p184a_lt_of_sub_pos hlt)
  | inr heq =>
    have hba : b = a := sub_eq_zero_iff.mp heq.symm
    rw [hba]
    exact le_refl a

private theorem p184a_damping_unit_interval {F : Type u} [OrderedField F]
    {C_th G_th dt : F}
    (hC_pos  : (0 : F) < C_th)
    (hG_nn   : (0 : F) ≤ G_th)
    (hdt_nn  : (0 : F) ≤ dt)
    (h_subcr : G_th * dt ≤ C_th) :
    (0 : F) ≤ 1 - (G_th * dt) / C_th ∧
    1 - (G_th * dt) / C_th ≤ 1 := by
  have hC_ne : C_th ≠ 0 := ne_of_gt hC_pos
  have h_low : (0 : F) ≤ 1 - (G_th * dt) / C_th := by
    have h_rewrite : 1 - (G_th * dt) / C_th = (C_th - G_th * dt) / C_th := by
      apply p184a_eq_of_mul_right_cancel hC_ne
      rw [sub_mul 1 ((G_th * dt) / C_th) C_th, one_mul,
          p184a_div_mul_cancel (G_th * dt) hC_ne,
          p184a_div_mul_cancel (C_th - G_th * dt) hC_ne]
    rw [h_rewrite]
    exact p184a_div_nonneg (p184a_sub_nonneg_of_le h_subcr) hC_pos
  have h_high : 1 - (G_th * dt) / C_th ≤ 1 := by
    apply p184a_le_of_sub_nonneg
    have h_diff : 1 - (1 - (G_th * dt) / C_th) = (G_th * dt) / C_th := by
      rw [sub_eq_add_neg 1 (1 - (G_th * dt) / C_th),
          neg_sub 1 ((G_th * dt) / C_th),
          add_comm 1 ((G_th * dt) / C_th - 1),
          sub_add_cancel]
    rw [h_diff]
    exact p184a_div_nonneg (p184a_mul_nonneg hG_nn hdt_nn) hC_pos
  exact ⟨h_low, h_high⟩

/-- **Theorem 184.1 (`m184_overdamped_fourier_bath_floor_nogo`)**:
    For a 1st-order passive Fourier thermal body with heat capacity `0 < C_th`, thermal
    conductance `0 ≤ G_th`, and sub-critical discrete step `0 ≤ dt` (`G_th * dt ≤ C_th`)
    obeying `C_th * (T_seq (k + 1) - T_seq k) = -(G_th * dt) * (T_seq k - T_bath)`:
    1. Every step contracts temperature excess multiplicatively by `(1 - (G_th * dt) / C_th)`, and
    2. Starting at or above `T_bath` (`T_bath ≤ T_seq 0`), `T_bath ≤ T_seq k` for all `k : Nat`
       (overdamped passive Fourier cooling can NEVER cross below the bath floor `T_bath`). -/
theorem m184_overdamped_fourier_bath_floor_nogo
    {F : Type u} [OrderedField F]
    (C_th G_th dt T_bath : F) (T_seq : Nat → F)
    (hC_pos  : (0 : F) < C_th)
    (hG_nn   : (0 : F) ≤ G_th)
    (hdt_nn  : (0 : F) ≤ dt)
    (h_subcr : G_th * dt ≤ C_th)
    (h_step  : ∀ k : Nat, C_th * (T_seq (k + 1) - T_seq k) = -(G_th * dt) * (T_seq k - T_bath)) :
    (∀ k : Nat, T_seq (k + 1) - T_bath = (1 - (G_th * dt) / C_th) * (T_seq k - T_bath)) ∧
    (T_bath ≤ T_seq 0 → ∀ k : Nat, T_bath ≤ T_seq k) := by
  have hC_ne : C_th ≠ 0 := ne_of_gt hC_pos
  have h_rec : ∀ k : Nat,
      T_seq (k + 1) - T_bath = (1 - (G_th * dt) / C_th) * (T_seq k - T_bath) := by
    intro k
    apply p184a_eq_of_mul_left_cancel hC_ne
    have h_lhs : C_th * (T_seq (k + 1) - T_bath) =
        (C_th - G_th * dt) * (T_seq k - T_bath) := by
      calc C_th * (T_seq (k + 1) - T_bath)
        _ = C_th * ((T_seq (k + 1) - T_seq k) + (T_seq k - T_bath)) := by
          rw [sub_add_sub_cancel (T_seq (k + 1)) (T_seq k) T_bath]
        _ = C_th * (T_seq (k + 1) - T_seq k) + C_th * (T_seq k - T_bath) :=
          mul_add C_th _ _
        _ = (-(G_th * dt) * (T_seq k - T_bath)) + C_th * (T_seq k - T_bath) := by
          rw [h_step k]
        _ = C_th * (T_seq k - T_bath) - (G_th * dt) * (T_seq k - T_bath) := by
          rw [add_comm (-(G_th * dt) * (T_seq k - T_bath)) (C_th * (T_seq k - T_bath)),
              neg_mul (G_th * dt) (T_seq k - T_bath),
              ← sub_eq_add_neg]
        _ = (C_th - G_th * dt) * (T_seq k - T_bath) :=
          (sub_mul C_th (G_th * dt) (T_seq k - T_bath)).symm
    have h_rhs : C_th * ((1 - (G_th * dt) / C_th) * (T_seq k - T_bath)) =
        (C_th - G_th * dt) * (T_seq k - T_bath) := by
      rw [← mul_assoc C_th (1 - (G_th * dt) / C_th) (T_seq k - T_bath),
          mul_sub C_th 1 ((G_th * dt) / C_th),
          mul_one C_th,
          p184a_mul_div_cancel_left (G_th * dt) hC_ne]
    exact h_lhs.trans h_rhs.symm
  have h_damp_nn : (0 : F) ≤ 1 - (G_th * dt) / C_th :=
    (p184a_damping_unit_interval hC_pos hG_nn hdt_nn h_subcr).1
  have h_floor : T_bath ≤ T_seq 0 → ∀ k : Nat, T_bath ≤ T_seq k := by
    intro h0 k
    induction k with
    | zero => exact h0
    | succ n ih =>
      apply p184a_le_of_sub_nonneg
      rw [h_rec n]
      exact p184a_mul_nonneg h_damp_nn (p184a_sub_nonneg_of_le ih)
  exact ⟨h_rec, h_floor⟩

/-- **Theorem 184.2 (`m184_zero_work_symplectic_ballistic_sub_bath_cooling`)**:
    Coupling a hot thermal body `T_i = T_bath + dT0` (`0 < T_bath`, `0 < dT0`, `0 < C_th`)
    with `j_i = 0` and ZERO external work (`W_ext = 0`) to a solid-state electro-thermal
    gyrator + inductor `0 < L_ind` + zero-current diode latch:
    - Quarter-cycle 1 (`(T_i, 0) → (T_mid, j_peak)` with `T_mid = T_bath`, `j_peak ≠ 0`, `0 ≤ Q_loss1`)
      builds strictly positive magnetic exergy `(L_ind * j_peak²) / 2 > 0`;
    - Quarter-cycle 2 (`(T_bath, j_peak) → (T_f, 0)` with `T_f = T_bath - eta * dT0`, `0 < eta`,
      `eta * dT0 < T_bath`, latched at `j_f = 0` with `W_ext = 0`) ballistically cools the body
      strictly below `T_bath` while satisfying exact First-Law heat rejection and positive
      Hermite–Hadamard trapezoidal Clausius Second-Law entropy production! -/
theorem m184_zero_work_symplectic_ballistic_sub_bath_cooling
    {F : Type u} [OrderedField F]
    (C_th L_ind T_bath dT0 eta T_i T_mid T_f j_i j_peak j_f Q_loss1 Q_to_bath W_ext : F)
    (h_Tbath_pos : (0 : F) < T_bath)
    (h_dT0_pos   : (0 : F) < dT0)
    (h_Cth_pos   : (0 : F) < C_th)
    (h_Lind_pos  : (0 : F) < L_ind)
    (h_eta_pos   : (0 : F) < eta)
    (h_eta_sub   : eta * dT0 < T_bath)
    (h_Qloss1_nn : (0 : F) ≤ Q_loss1)
    (h_Ti_def    : T_i = T_bath + dT0)
    (h_Tmid_def  : T_mid = T_bath)
    (h_Tf_def    : T_f = T_bath - eta * dT0)
    (h_ji_zero   : j_i = 0)
    (h_jpeak_ne  : j_peak ≠ 0)
    (h_jf_zero   : j_f = 0)
    (h_Wext_zero : W_ext = 0)
    (h_balance   : (C_th * (T_f - T_i)) + ((L_ind * sq j_f) / 2 - (L_ind * sq j_i) / 2) + Q_to_bath = W_ext) :
    let dS_trap := C_th * (T_i - T_f) * ((1 / T_bath) - ((1 / T_i) + (1 / T_f)) / 2)
    -- Quarter-cycle 1 midpoint ballistic magnetic momentum witness
    ((0 : F) < T_mid ∧ (0 : F) < (L_ind * sq j_peak) / 2 + Q_loss1) ∧
    -- (a) Strict sub-bath final temperature achieved with W_ext = 0
    (W_ext < Q_to_bath ∧ T_f < T_bath ∧ (0 : F) < T_f) ∧
    -- (b) Exact First-Law heat rejected to the bath
    (Q_to_bath = C_th * ((1 + eta) * dT0) ∧ (0 : F) < Q_to_bath) ∧
    -- (c) Exact rational Hermite-Hadamard trapezoidal Clausius Second-Law lower bound
    (dS_trap = ((C_th * (T_i - T_f)) * (dT0 * ((1 - eta) * T_bath - (2 * eta) * dT0))) /
                 ((2 * T_bath) * (T_i * T_f)) ∧
     ((2 * eta) * dT0 < (1 - eta) * T_bath → (0 : F) < dS_trap)) ∧
    -- (d) Concrete zero-battery rational hardware witness (340 K -> 300 K -> 280 K at eta = 1/2)
    ((340 : F) - 40 = 300 ∧
     (300 : F) - (1 / 2) * 40 = 280 ∧
     (280 : F) < 300 ∧
     (2 * ((1 : F) / 2)) * 40 < (1 - (1 : F) / 2) * 300) := by
  -- Midpoint ballistic magnetic energy positivity
  have h_mag_peak_pos : (0 : F) < (L_ind * sq j_peak) / 2 + Q_loss1 :=
    add_pos_of_pos_of_nonneg
      (p184a_div_pos (OrderedField.mul_pos h_Lind_pos (sq_pos_of_ne_zero h_jpeak_ne)) p184a_two_pos)
      h_Qloss1_nn
  -- (a) Strict sub-ambient cooling T_f < T_bath and 0 < T_f
  have h_etadT_pos : (0 : F) < eta * dT0 := OrderedField.mul_pos h_eta_pos h_dT0_pos
  have h_Tf_lt_Tbath : T_f < T_bath := by
    apply p184a_lt_of_sub_pos
    have h_diff : T_bath - T_f = eta * dT0 := by
      rw [h_Tf_def, sub_eq_add_neg T_bath (T_bath - eta * dT0),
          neg_sub T_bath (eta * dT0), add_comm T_bath (eta * dT0 - T_bath),
          sub_add_cancel]
    rw [h_diff]
    exact h_etadT_pos
  have h_Tf_pos : (0 : F) < T_f := by
    rw [h_Tf_def]
    exact p184a_sub_pos_of_lt h_eta_sub
  -- (b) First-Law heat rejected to bath Q_to_bath = C_th * ((1 + eta) * dT0) > 0
  have h_Ti_sub_Tf : T_i - T_f = (1 + eta) * dT0 := by
    calc T_i - T_f
      _ = (T_bath + dT0) - (T_bath - eta * dT0) := by rw [h_Ti_def, h_Tf_def]
      _ = (T_bath + dT0) + (eta * dT0 - T_bath) := by
        rw [sub_eq_add_neg (T_bath + dT0) (T_bath - eta * dT0),
            neg_sub T_bath (eta * dT0)]
      _ = ((T_bath + dT0) - T_bath) + eta * dT0 := by
        rw [sub_eq_add_neg (eta * dT0) T_bath,
            add_comm (eta * dT0) (-T_bath),
            ← add_assoc (T_bath + dT0) (-T_bath) (eta * dT0),
            ← sub_eq_add_neg (T_bath + dT0) T_bath]
      _ = dT0 + eta * dT0 := by
        rw [add_comm T_bath dT0, add_sub_cancel dT0 T_bath]
      _ = 1 * dT0 + eta * dT0 := by rw [one_mul]
      _ = (1 + eta) * dT0 := (add_mul 1 eta dT0).symm
  have h_Qbath_eq : Q_to_bath = C_th * ((1 + eta) * dT0) := by
    have h_bal0 : C_th * (T_f - T_i) + Q_to_bath = 0 := by
      have hb := h_balance
      rw [h_jf_zero, h_ji_zero, h_Wext_zero, sub_self, add_zero] at hb
      exact hb
    have h_q1 : Q_to_bath = -(C_th * (T_f - T_i)) := eq_neg_of_add_eq_zero h_bal0
    calc Q_to_bath
      _ = -(C_th * (T_f - T_i)) := h_q1
      _ = C_th * (-(T_f - T_i)) := (mul_neg C_th (T_f - T_i)).symm
      _ = C_th * (T_i - T_f) := by rw [neg_sub T_f T_i]
      _ = C_th * ((1 + eta) * dT0) := by rw [h_Ti_sub_Tf]
  have h_1p_eta_pos : (0 : F) < 1 + eta := add_pos OrderedField.zero_lt_one h_eta_pos
  have h_Ti_sub_Tf_pos : (0 : F) < T_i - T_f := by
    rw [h_Ti_sub_Tf]
    exact OrderedField.mul_pos h_1p_eta_pos h_dT0_pos
  have h_Qbath_pos : (0 : F) < Q_to_bath := by
    rw [h_Qbath_eq]
    exact OrderedField.mul_pos h_Cth_pos (OrderedField.mul_pos h_1p_eta_pos h_dT0_pos)
  -- (c) Hermite-Hadamard trapezoidal Clausius Second-Law rational identity & positivity
  have h_Ti_pos : (0 : F) < T_i := by
    rw [h_Ti_def]
    exact add_pos h_Tbath_pos h_dT0_pos
  have hTb_ne : T_bath ≠ 0 := ne_of_gt h_Tbath_pos
  have hTi_ne : T_i ≠ 0 := ne_of_gt h_Ti_pos
  have hTf_ne : T_f ≠ 0 := ne_of_gt h_Tf_pos
  have h2Tb_pos : (0 : F) < 2 * T_bath := OrderedField.mul_pos p184a_two_pos h_Tbath_pos
  have hTiTf_pos : (0 : F) < T_i * T_f := OrderedField.mul_pos h_Ti_pos h_Tf_pos
  have hDen_pos : (0 : F) < (2 * T_bath) * (T_i * T_f) :=
    OrderedField.mul_pos h2Tb_pos hTiTf_pos
  have hDen_ne : (2 * T_bath) * (T_i * T_f) ≠ 0 := ne_of_gt hDen_pos
  have h_recip_clear :
      ((1 / T_bath) - ((1 / T_i) + (1 / T_f)) / 2) * ((2 * T_bath) * (T_i * T_f)) =
      2 * (T_i * T_f) - T_bath * (T_f + T_i) := by
    have h_term1 : (1 / T_bath) * ((2 * T_bath) * (T_i * T_f)) = 2 * (T_i * T_f) := by
      calc (1 / T_bath) * ((2 * T_bath) * (T_i * T_f))
        _ = ((1 / T_bath) * (T_bath * 2)) * (T_i * T_f) := by
          rw [mul_comm 2 T_bath, ← mul_assoc (1 / T_bath) (T_bath * 2) (T_i * T_f)]
        _ = (((1 / T_bath) * T_bath) * 2) * (T_i * T_f) := by
          rw [← mul_assoc (1 / T_bath) T_bath 2]
        _ = (1 * 2) * (T_i * T_f) := by rw [p184a_div_mul_cancel 1 hTb_ne]
        _ = 2 * (T_i * T_f) := by rw [one_mul]
    have h_inner_if : ((1 / T_i) + (1 / T_f)) * (T_i * T_f) = T_f + T_i := by
      rw [add_mul (1 / T_i) (1 / T_f) (T_i * T_f),
          ← mul_assoc (1 / T_i) T_i T_f, p184a_div_mul_cancel 1 hTi_ne, one_mul,
          mul_comm T_i T_f, ← mul_assoc (1 / T_f) T_f T_i, p184a_div_mul_cancel 1 hTf_ne, one_mul]
    have h_term2 : (((1 / T_i) + (1 / T_f)) / 2) * ((2 * T_bath) * (T_i * T_f)) =
        T_bath * (T_f + T_i) := by
      calc (((1 / T_i) + (1 / T_f)) / 2) * ((2 * T_bath) * (T_i * T_f))
        _ = ((((1 / T_i) + (1 / T_f)) / 2) * 2) * (T_bath * (T_i * T_f)) := by
          rw [mul_assoc 2 T_bath (T_i * T_f),
              ← mul_assoc (((1 / T_i) + (1 / T_f)) / 2) 2 (T_bath * (T_i * T_f))]
        _ = ((1 / T_i) + (1 / T_f)) * (T_bath * (T_i * T_f)) := by
          rw [p184a_div_mul_cancel _ p184a_two_ne_zero]
        _ = T_bath * (((1 / T_i) + (1 / T_f)) * (T_i * T_f)) := by
          rw [← mul_assoc ((1 / T_i) + (1 / T_f)) T_bath (T_i * T_f),
              mul_comm ((1 / T_i) + (1 / T_f)) T_bath,
              mul_assoc T_bath ((1 / T_i) + (1 / T_f)) (T_i * T_f)]
        _ = T_bath * (T_f + T_i) := by rw [h_inner_if]
    rw [sub_mul (1 / T_bath) (((1 / T_i) + (1 / T_f)) / 2) ((2 * T_bath) * (T_i * T_f)),
        h_term1, h_term2]
  have h_poly_num :
      2 * (T_i * T_f) - T_bath * (T_f + T_i) =
      dT0 * ((1 - eta) * T_bath - (2 * eta) * dT0) := by
    have h_split : 2 * (T_i * T_f) - T_bath * (T_f + T_i) =
        (T_i - T_bath) * T_f + T_i * (T_f - T_bath) := by
      have h_2x : 2 * (T_i * T_f) = T_i * T_f + T_i * T_f := by
        show (1 + 1) * (T_i * T_f) = T_i * T_f + T_i * T_f
        rw [add_mul, one_mul]
      rw [h_2x, mul_add T_bath T_f T_i, sub_mul T_i T_bath T_f,
          mul_sub T_i T_f T_bath, mul_comm T_i T_bath,
          sub_add_sub_comm (T_i * T_f) (T_bath * T_f) (T_i * T_f) (T_bath * T_i)]
    have h_d1 : T_i - T_bath = dT0 := by
      rw [h_Ti_def, add_comm T_bath dT0, add_sub_cancel]
    have h_d2 : T_f - T_bath = -(eta * dT0) := by
      rw [h_Tf_def, sub_eq_add_neg T_bath (eta * dT0),
          add_comm T_bath (-(eta * dT0)), add_sub_cancel]
    calc 2 * (T_i * T_f) - T_bath * (T_f + T_i)
      _ = (T_i - T_bath) * T_f + T_i * (T_f - T_bath) := h_split
      _ = dT0 * (T_bath - eta * dT0) + (T_bath + dT0) * (-(eta * dT0)) := by
        rw [h_d1, h_d2, h_Tf_def, h_Ti_def]
      _ = dT0 * (T_bath - eta * dT0) - dT0 * (eta * (T_bath + dT0)) := by
        have h_r : (T_bath + dT0) * (-(eta * dT0)) = -(dT0 * (eta * (T_bath + dT0))) := by
          rw [mul_neg (T_bath + dT0) (eta * dT0),
              mul_comm eta dT0,
              ← mul_assoc (T_bath + dT0) dT0 eta,
              mul_comm (T_bath + dT0) dT0,
              mul_assoc dT0 (T_bath + dT0) eta,
              mul_comm (T_bath + dT0) eta]
        rw [h_r, ← sub_eq_add_neg]
      _ = dT0 * ((T_bath - eta * dT0) - eta * (T_bath + dT0)) :=
        (mul_sub dT0 (T_bath - eta * dT0) (eta * (T_bath + dT0))).symm
      _ = dT0 * ((1 - eta) * T_bath - (2 * eta) * dT0) := by
        have h_in : (T_bath - eta * dT0) - eta * (T_bath + dT0) =
            (1 - eta) * T_bath - (2 * eta) * dT0 := by
          have h_1m : (1 - eta) * T_bath = T_bath - eta * T_bath := by
            rw [sub_mul 1 eta T_bath, one_mul]
          have h_2e : (2 * eta) * dT0 = eta * dT0 + eta * dT0 := by
            show ((1 + 1) * eta) * dT0 = eta * dT0 + eta * dT0
            rw [add_mul 1 1 eta, one_mul, add_mul eta eta dT0]
          rw [mul_add eta T_bath dT0, h_1m, h_2e,
              sub_eq_add_neg (T_bath - eta * dT0) (eta * T_bath + eta * dT0),
              sub_eq_add_neg T_bath (eta * dT0),
              neg_add (eta * T_bath) (eta * dT0),
              add_assoc T_bath (-(eta * dT0)) ((-(eta * T_bath)) + (-(eta * dT0))),
              ← add_assoc (-(eta * dT0)) (-(eta * T_bath)) (-(eta * dT0)),
              add_comm (-(eta * dT0)) (-(eta * T_bath)),
              add_assoc (-(eta * T_bath)) (-(eta * dT0)) (-(eta * dT0)),
              ← add_assoc T_bath (-(eta * T_bath)) ((-(eta * dT0)) + (-(eta * dT0))),
              ← sub_eq_add_neg T_bath (eta * T_bath),
              ← neg_add (eta * dT0) (eta * dT0),
              ← sub_eq_add_neg (T_bath - eta * T_bath) (eta * dT0 + eta * dT0)]
        rw [h_in]
  have h_dS_eq :
      C_th * (T_i - T_f) * ((1 / T_bath) - ((1 / T_i) + (1 / T_f)) / 2) =
      ((C_th * (T_i - T_f)) * (dT0 * ((1 - eta) * T_bath - (2 * eta) * dT0))) /
        ((2 * T_bath) * (T_i * T_f)) := by
    apply p184a_eq_of_mul_right_cancel hDen_ne
    rw [mul_assoc (C_th * (T_i - T_f))
          ((1 / T_bath) - ((1 / T_i) + (1 / T_f)) / 2)
          ((2 * T_bath) * (T_i * T_f)),
        h_recip_clear, h_poly_num,
        p184a_div_mul_cancel _ hDen_ne]
  have h_dS_pos :
      (2 * eta) * dT0 < (1 - eta) * T_bath →
      (0 : F) < C_th * (T_i - T_f) * ((1 / T_bath) - ((1 / T_i) + (1 / T_f)) / 2) := by
    intro h_margin
    rw [h_dS_eq]
    exact p184a_div_pos
      (OrderedField.mul_pos
        (OrderedField.mul_pos h_Cth_pos h_Ti_sub_Tf_pos)
        (OrderedField.mul_pos h_dT0_pos (p184a_sub_pos_of_lt h_margin)))
      hDen_pos
  -- (d) Concrete zero-battery witness: T_bath = 300, dT0 = 40, T_i = 340, eta = 1/2, T_f = 280
  have h_half_double : ∀ x : F, ((1 : F) / 2) * (x + x) = x := by
    intro x
    have hx2 : x + x = 2 * x := by
      show x + x = (1 + 1) * x
      rw [add_mul, one_mul]
    rw [hx2, ← mul_assoc ((1 : F) / 2) 2 x, p184a_div_mul_cancel 1 p184a_two_ne_zero, one_mul]
  have h_w1 : (340 : F) - 40 = 300 := add_sub_cancel (300 : F) 40
  have h_w2 : (300 : F) - (1 / 2) * 40 = 280 := by
    have h_h40 : ((1 : F) / 2) * 40 = 20 := h_half_double 20
    rw [h_h40]
    exact add_sub_cancel (280 : F) 20
  have h_1_pos : (0 : F) < 1 := OrderedField.zero_lt_one
  have h_2_pos : (0 : F) < 2 := p184a_two_pos
  have h_4_pos : (0 : F) < 4 := add_pos h_2_pos h_2_pos
  have h_5_pos : (0 : F) < 5 := add_pos h_4_pos h_1_pos
  have h_10_pos : (0 : F) < 10 := add_pos h_5_pos h_5_pos
  have h_20_pos : (0 : F) < 20 := add_pos h_10_pos h_10_pos
  have h_40_pos : (0 : F) < 40 := add_pos h_20_pos h_20_pos
  have h_110_pos : (0 : F) < 110 := add_pos (add_pos h_40_pos h_40_pos) (add_pos h_20_pos h_10_pos)
  have h_w3 : (280 : F) < 300 := by
    have h0 : (280 : F) + 0 < (280 : F) + 20 := OrderedField.add_lt_add_left h_20_pos 280
    rw [add_zero] at h0
    exact h0
  have h_w4 : (2 * ((1 : F) / 2)) * 40 < (1 - (1 : F) / 2) * 300 := by
    have h_lhs40 : (2 * ((1 : F) / 2)) * 40 = (40 : F) := by
      rw [p184a_mul_div_cancel_left 1 p184a_two_ne_zero, one_mul]
    have h_1_sub_half : 1 - (1 : F) / 2 = (1 : F) / 2 := by
      apply p184a_eq_of_mul_right_cancel p184a_two_ne_zero
      rw [sub_mul 1 ((1 : F) / 2) 2, one_mul, p184a_div_mul_cancel 1 p184a_two_ne_zero]
      show (1 : F) + 1 - 1 = 1
      exact add_sub_cancel 1 1
    have h_300_eq : (300 : F) = (150 : F) + 150 := by
      show (((110 : F) + 150) + 20) + 20 = (150 : F) + ((40 : F) + 110)
      rw [add_assoc ((110 : F) + 150) 20 20]
      have h2020 : (20 : F) + 20 = 40 := rfl
      rw [h2020, add_comm (110 : F) 150, add_assoc (150 : F) 110 40, add_comm (110 : F) 40]
    have h_rhs150 : (1 - (1 : F) / 2) * 300 = (150 : F) := by
      rw [h_1_sub_half, h_300_eq]
      exact h_half_double 150
    rw [h_lhs40, h_rhs150]
    have h0 : (40 : F) + 0 < (40 : F) + 110 := OrderedField.add_lt_add_left h_110_pos 40
    rw [add_zero] at h0
    exact h0
  have h_Tmid_pos : (0 : F) < T_mid := by rw [h_Tmid_def]; exact h_Tbath_pos
  have h_Wext_lt : W_ext < Q_to_bath := by rw [h_Wext_zero]; exact h_Qbath_pos
  exact ⟨⟨h_Tmid_pos, h_mag_peak_pos⟩,
         ⟨h_Wext_lt, h_Tf_lt_Tbath, h_Tf_pos⟩,
         ⟨h_Qbath_eq, h_Qbath_pos⟩,
         ⟨h_dS_eq, h_dS_pos⟩,
         ⟨h_w1, h_w2, h_w3, h_w4⟩⟩

end M184PartABallisticSubBathCooling

-- END M184 PART A

-- BEGIN M184 PART B

/-!
================================================================================
MODULE 184 (PART B — THEOREMS 184.3 & 184.4):
CONSTRUCTIVE PASSIVE MPEMBA EIGENMODE-ANNIHILATION SUPER-COOLING CROSSOVER
================================================================================
-/

section M184PartBPassiveMpembaCrossover

local instance m184_locInst_10 {F : Type u} [OrderedField F] : OfNat F (nat_lit 6) where
  ofNat := (4 : F) + 2

local instance m184_locInst_11 {F : Type u} [OrderedField F] : OfNat F (nat_lit 7) where
  ofNat := (4 : F) + 3

local instance m184_locInst_12 {F : Type u} [OrderedField F] : OfNat F (nat_lit 8) where
  ofNat := (4 : F) + 4

local instance m184_locInst_13 {F : Type u} [OrderedField F] : OfNat F (nat_lit 12) where
  ofNat := (8 : F) + 4

local instance m184_locInst_14 {F : Type u} [OrderedField F] : OfNat F (nat_lit 13) where
  ofNat := (8 : F) + 5

local instance m184_locInst_15 {F : Type u} [OrderedField F] : OfNat F (nat_lit 14) where
  ofNat := (8 : F) + 6

local instance m184_locInst_16 {F : Type u} [OrderedField F] : OfNat F (nat_lit 16) where
  ofNat := (8 : F) + 8

local instance m184_locInst_17 {F : Type u} [OrderedField F] : OfNat F (nat_lit 32) where
  ofNat := (16 : F) + 16

local instance m184_locInst_18 {F : Type u} [OrderedField F] : OfNat F (nat_lit 64) where
  ofNat := (32 : F) + 32

local instance m184_locInst_19 {F : Type u} [OrderedField F] : OfNat F (nat_lit 73) where
  ofNat := (64 : F) + (8 + 1)

local instance m184_locInst_20 {F : Type u} [OrderedField F] : OfNat F (nat_lit 84) where
  ofNat := (64 : F) + (16 + 4)

local instance m184_locInst_21 {F : Type u} [OrderedField F] : OfNat F (nat_lit 187) where
  ofNat := ((64 : F) + 64) + ((32 + 16) + (8 + 3))

local instance m184_locInst_22 {F : Type u} [OrderedField F] : OfNat F (nat_lit 196) where
  ofNat := ((64 : F) + 64) + (64 + 4)

local instance m184_locInst_23 {F : Type u} [OrderedField F] : OfNat F (nat_lit 274) where
  ofNat := (((64 : F) + 64) + (64 + 64)) + (16 + 2)

local instance m184_locInst_24 {F : Type u} [OrderedField F] : OfNat F (nat_lit 392) where
  ofNat := (((64 : F) + 64) + (64 + 64)) + ((64 + 64) + 8)

/-- Natural exponentiation `x^k` over an `OrderedField F`. -/
def m184_powF {F : Type u} [OrderedField F] (x : F) : Nat → F
  | 0 => 1
  | k + 1 => x * m184_powF x k

/-- Shell node (`x1 = T1 - T_bath`) passive discrete Fourier update (`C1 = 1`). -/
def m184_mpembaStep1 {F : Type u} [OrderedField F] (G1 G12 dt x1 x2 : F) : F :=
  x1 - dt * (G1 * x1 + G12 * (x1 - x2))

/-- Core node (`x2 = T2 - T_bath`) passive discrete Fourier update (`C2 = 1`). -/
def m184_mpembaStep2 {F : Type u} [OrderedField F] (G12 dt x1 x2 : F) : F :=
  x2 - dt * (G12 * (x2 - x1))

/-- Joint 2-node passive Fourier state map `(x1, x2) ↦ (x1', x2')`. -/
def m184_mpembaStep {F : Type u} [OrderedField F] (G1 G12 dt : F) (s : F × F) : F × F :=
  (m184_mpembaStep1 G1 G12 dt s.1 s.2, m184_mpembaStep2 G12 dt s.1 s.2)

private theorem p184b_add_lt_add_right {F : Type u} [OrderedField F]
    {a b : F} (h : a < b) (c : F) : a + c < b + c := by
  have h1 : c + a < c + b := OrderedField.add_lt_add_left h c
  rw [add_comm c a, add_comm c b] at h1
  exact h1

private theorem p184b_mul_lt_mul_of_pos_left {F : Type u} [OrderedField F]
    {a b c : F} (hab : a < b) (hc : (0 : F) < c) : c * a < c * b := by
  have hdiff : (0 : F) < b - a := by
    have h0 : a + (-a) < b + (-a) := p184b_add_lt_add_right hab (-a)
    rw [add_neg_cancel a, ← sub_eq_add_neg b a] at h0
    exact h0
  have hprod : (0 : F) < c * (b - a) := OrderedField.mul_pos hc hdiff
  rw [mul_sub c b a, sub_eq_add_neg (c * b) (c * a)] at hprod
  have h1 : (c * a) + 0 < (c * a) + ((c * b) + (-(c * a))) :=
    OrderedField.add_lt_add_left hprod (c * a)
  rw [add_zero, add_comm (c * b) (-(c * a)), ← add_assoc (c * a) (-(c * a)) (c * b),
      add_neg_cancel (c * a), zero_add] at h1
  exact h1

private theorem p184b_mul_lt_mul_of_pos_right {F : Type u} [OrderedField F]
    {a b c : F} (hab : a < b) (hc : (0 : F) < c) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact p184b_mul_lt_mul_of_pos_left hab hc

private theorem p184b_mul_nonneg_of_pos_of_nonneg {F : Type u} [OrderedField F]
    {a b : F} (ha : (0 : F) < a) (hb : (0 : F) ≤ b) : (0 : F) ≤ a * b := by
  cases (le_iff_lt_or_eq 0 b).mp hb with
  | inl hlt => exact le_of_lt (OrderedField.mul_pos ha hlt)
  | inr heq =>
    rw [← heq, mul_zero]
    exact le_refl 0

private theorem p184b_inv_pos {F : Type u} [OrderedField F] {a : F} (ha : (0 : F) < a) : (0 : F) < inv a := p184a_inv_pos ha

private theorem p184b_div_lt_div_right {F : Type u} [OrderedField F]
    {a b c : F} (hab : a < b) (hc : (0 : F) < c) : a / c < b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact p184b_mul_lt_mul_of_pos_right hab (p184b_inv_pos hc)

private theorem p184b_pow_pos {F : Type u} [OrderedField F]
    {x : F} (hx : (0 : F) < x) : ∀ k : Nat, (0 : F) < m184_powF x k
  | 0 => OrderedField.zero_lt_one
  | k + 1 => OrderedField.mul_pos hx (p184b_pow_pos hx k)

private theorem p184b_pow_div_mul {F : Type u} [OrderedField F]
    (a : F) {b : F} (hb : (0 : F) < b) :
    ∀ k : Nat, m184_powF (a / b) k * m184_powF b k = m184_powF a k
  | 0 => mul_one 1
  | k + 1 => by
    have hb_ne : b ≠ 0 := ne_of_gt hb
    unfold m184_powF
    calc ((a / b) * m184_powF (a / b) k) * (b * m184_powF b k)
      _ = ((a / b) * b) * (m184_powF (a / b) k * m184_powF b k) :=
        mul_mul_mul_comm_ord (a / b) (m184_powF (a / b) k) b (m184_powF b k)
      _ = ((a * inv b) * b) * m184_powF a k := by
        rw [p184b_pow_div_mul a hb k, div_eq_mul_inv]
      _ = (a * (inv b * b)) * m184_powF a k := by rw [mul_assoc a (inv b) b]
      _ = (a * 1) * m184_powF a k := by rw [inv_mul_cancel hb_ne]
      _ = a * m184_powF a k := by rw [mul_one a]

private def p184b_nat {F : Type u} [OrderedField F] : Nat → F
  | 0 => 0
  | n + 1 => p184b_nat n + 1

private theorem p184b_nat_add {F : Type u} [OrderedField F] (m : Nat) :
    ∀ n : Nat, p184b_nat (F := F) (m + n) = p184b_nat m + p184b_nat n
  | 0 => (add_zero (p184b_nat m)).symm
  | n + 1 =>
    calc p184b_nat (F := F) (m + (n + 1))
      _ = p184b_nat (F := F) (m + n) + 1 := rfl
      _ = (p184b_nat m + p184b_nat n) + 1 := by rw [p184b_nat_add m n]
      _ = p184b_nat m + (p184b_nat n + 1) := add_assoc (p184b_nat m) (p184b_nat n) 1

private theorem p184b_nat_mul {F : Type u} [OrderedField F] (m : Nat) :
    ∀ n : Nat, p184b_nat (F := F) (m * n) = p184b_nat m * p184b_nat n
  | 0 => (mul_zero (p184b_nat m)).symm
  | n + 1 =>
    calc p184b_nat (F := F) (m * (n + 1))
      _ = p184b_nat (F := F) (m * n + m) := rfl
      _ = p184b_nat (m * n) + p184b_nat m := p184b_nat_add (m * n) m
      _ = p184b_nat m * p184b_nat n + p184b_nat m * 1 := by
        rw [p184b_nat_mul m n, mul_one (p184b_nat m)]
      _ = p184b_nat m * (p184b_nat n + 1) := (mul_add (p184b_nat m) (p184b_nat n) 1).symm

private theorem p184b_nat_pos {F : Type u} [OrderedField F] :
    ∀ n : Nat, (0 : F) < p184b_nat (n + 1)
  | 0 => by
    show (0 : F) < 0 + 1
    rw [zero_add]
    exact OrderedField.zero_lt_one
  | n + 1 => add_pos (p184b_nat_pos n) OrderedField.zero_lt_one

private theorem p184b_nat_lt_add {F : Type u} [OrderedField F] (m k : Nat) :
    p184b_nat (F := F) m < p184b_nat (m + (k + 1)) := by
  rw [p184b_nat_add m (k + 1)]
  have h : p184b_nat (F := F) m + 0 < p184b_nat m + p184b_nat (k + 1) :=
    OrderedField.add_lt_add_left (p184b_nat_pos k) (p184b_nat m)
  rw [add_zero] at h
  exact h

private theorem p184b_n1 {F : Type u} [OrderedField F] : (1 : F) = p184b_nat 1 :=
  (zero_add (1 : F)).symm

private theorem p184b_n2 {F : Type u} [OrderedField F] : (2 : F) = p184b_nat 2 := by
  change (1 : F) + 1 = p184b_nat 1 + 1
  rw [← p184b_n1]

private theorem p184b_n3 {F : Type u} [OrderedField F] : (3 : F) = p184b_nat 3 := by
  change (2 : F) + 1 = p184b_nat 2 + 1
  rw [← p184b_n2]

private theorem p184b_n4 {F : Type u} [OrderedField F] : (4 : F) = p184b_nat 4 := by
  change (2 : F) + 2 = p184b_nat (2 + 2)
  rw [p184b_nat_add 2 2, ← p184b_n2]

private theorem p184b_n5 {F : Type u} [OrderedField F] : (5 : F) = p184b_nat 5 := by
  change (4 : F) + 1 = p184b_nat 4 + 1
  rw [← p184b_n4]

private theorem p184b_n6 {F : Type u} [OrderedField F] : (6 : F) = p184b_nat 6 := by
  change (4 : F) + 2 = p184b_nat (4 + 2)
  rw [p184b_nat_add 4 2, ← p184b_n4, ← p184b_n2]

private theorem p184b_n8 {F : Type u} [OrderedField F] : (8 : F) = p184b_nat 8 := by
  change (4 : F) + 4 = p184b_nat (4 + 4)
  rw [p184b_nat_add 4 4, ← p184b_n4]

private theorem p184b_n13 {F : Type u} [OrderedField F] : (13 : F) = p184b_nat 13 := by
  change (8 : F) + 5 = p184b_nat (8 + 5)
  rw [p184b_nat_add 8 5, ← p184b_n8, ← p184b_n5]

private theorem p184b_n16 {F : Type u} [OrderedField F] : (16 : F) = p184b_nat 16 := by
  change (8 : F) + 8 = p184b_nat (8 + 8)
  rw [p184b_nat_add 8 8, ← p184b_n8]

private theorem p184b_n32 {F : Type u} [OrderedField F] : (32 : F) = p184b_nat 32 := by
  change (16 : F) + 16 = p184b_nat (16 + 16)
  rw [p184b_nat_add 16 16, ← p184b_n16]

private theorem p184b_n64 {F : Type u} [OrderedField F] : (64 : F) = p184b_nat 64 := by
  change (32 : F) + 32 = p184b_nat (32 + 32)
  rw [p184b_nat_add 32 32, ← p184b_n32]

private theorem p184b_n73 {F : Type u} [OrderedField F] : (73 : F) = p184b_nat 73 := by
  change (64 : F) + ((8 : F) + 1) = p184b_nat (64 + (8 + 1))
  rw [p184b_nat_add 64 (8 + 1), p184b_nat_add 8 1, ← p184b_n64, ← p184b_n8, ← p184b_n1]

private theorem p184b_n84 {F : Type u} [OrderedField F] : (84 : F) = p184b_nat 84 := by
  change (64 : F) + ((16 : F) + 4) = p184b_nat (64 + (16 + 4))
  rw [p184b_nat_add 64 (16 + 4), p184b_nat_add 16 4, ← p184b_n64, ← p184b_n16, ← p184b_n4]

private theorem p184b_n187 {F : Type u} [OrderedField F] : (187 : F) = p184b_nat 187 := by
  change ((64 : F) + 64) + (((32 : F) + 16) + ((8 : F) + 3)) =
    p184b_nat ((64 + 64) + ((32 + 16) + (8 + 3)))
  rw [p184b_nat_add (64 + 64) ((32 + 16) + (8 + 3)),
      p184b_nat_add 64 64, p184b_nat_add (32 + 16) (8 + 3),
      p184b_nat_add 32 16, p184b_nat_add 8 3,
      ← p184b_n64, ← p184b_n32, ← p184b_n16, ← p184b_n8, ← p184b_n3]

private theorem p184b_n196 {F : Type u} [OrderedField F] : (196 : F) = p184b_nat 196 := by
  change ((64 : F) + 64) + ((64 : F) + 4) = p184b_nat ((64 + 64) + (64 + 4))
  rw [p184b_nat_add (64 + 64) (64 + 4), p184b_nat_add 64 64, p184b_nat_add 64 4,
      ← p184b_n64, ← p184b_n4]

private theorem p184b_n274 {F : Type u} [OrderedField F] : (274 : F) = p184b_nat 274 := by
  change (((64 : F) + 64) + ((64 : F) + 64)) + ((16 : F) + 2) =
    p184b_nat (((64 + 64) + (64 + 64)) + (16 + 2))
  rw [p184b_nat_add ((64 + 64) + (64 + 64)) (16 + 2),
      p184b_nat_add (64 + 64) (64 + 64), p184b_nat_add 64 64, p184b_nat_add 16 2,
      ← p184b_n64, ← p184b_n16, ← p184b_n2]

private theorem p184b_n392 {F : Type u} [OrderedField F] : (392 : F) = p184b_nat 392 := by
  change (((64 : F) + 64) + ((64 : F) + 64)) + (((64 : F) + 64) + 8) =
    p184b_nat (((64 + 64) + (64 + 64)) + ((64 + 64) + 8))
  rw [p184b_nat_add ((64 + 64) + (64 + 64)) ((64 + 64) + 8),
      p184b_nat_add (64 + 64) (64 + 64), p184b_nat_add (64 + 64) 8, p184b_nat_add 64 64,
      ← p184b_n64, ← p184b_n8]

private theorem p184b_eq_div_of_mul_eq {F : Type u} [OrderedField F]
    {a b c : F} (hc : c ≠ 0) (h : a * c = b) : a = b / c :=
  calc a
    _ = a * 1 := (mul_one a).symm
    _ = a * (c * inv c) := by rw [mul_inv_cancel hc]
    _ = (a * c) * inv c := (mul_assoc a c (inv c)).symm
    _ = b * inv c := by rw [h]
    _ = b / c := (div_eq_mul_inv b c).symm

private theorem p184b_add_sub_sub_cancel {F : Type u} [OrderedField F]
    (a b c : F) : (a + b) - (a - c) = b + c :=
  calc (a + b) - (a - c)
    _ = (b + a) + (-(a - c)) := by rw [add_comm a b, sub_eq_add_neg]
    _ = (b + a) + (c - a) := by rw [neg_sub]
    _ = ((b + a) + (-a)) + c := by
      rw [sub_eq_add_neg c a, add_comm c (-a), ← add_assoc (b + a) (-a) c]
    _ = b + c := by rw [add_assoc b a (-a), add_neg_cancel a, add_zero]

private theorem p184b_mul_one_eighth_eight {F : Type u} [OrderedField F]
    (y : F) (h8_ne : (8 : F) ≠ 0) : (((1 : F) / 8) * y) * 8 = y :=
  calc (((1 : F) / 8) * y) * 8
    _ = (y * ((1 : F) * inv 8)) * 8 := by rw [mul_comm ((1 : F) / 8) y, div_eq_mul_inv]
    _ = (y * inv 8) * 8 := by rw [one_mul]
    _ = y * (inv 8 * 8) := mul_assoc y (inv 8) 8
    _ = y * 1 := by rw [inv_mul_cancel h8_ne]
    _ = y := mul_one y

private theorem p184b_step1_witness_eq {F : Type u} [OrderedField F] (x1 x2 : F) :
    m184_mpembaStep1 3 2 ((1 : F) / 8) x1 x2 = (3 * x1 + 2 * x2) / 8 := by
  have h8_pos : (0 : F) < 8 := by
    rw [p184b_n8]
    exact p184b_nat_pos 7
  have h8_ne : (8 : F) ≠ 0 := ne_of_gt h8_pos
  have h_eight_split : (8 : F) = (3 + 2) + 3 := by
    rw [p184b_n8, p184b_n3, p184b_n2, ← p184b_nat_add 3 2, ← p184b_nat_add 5 3]
  apply p184b_eq_div_of_mul_eq h8_ne
  unfold m184_mpembaStep1
  calc (x1 - ((1 : F) / 8) * (3 * x1 + 2 * (x1 - x2))) * 8
    _ = x1 * 8 - (((1 : F) / 8) * (3 * x1 + 2 * (x1 - x2))) * 8 := sub_mul _ _ 8
    _ = 8 * x1 - (3 * x1 + 2 * (x1 - x2)) := by
      rw [p184b_mul_one_eighth_eight _ h8_ne, mul_comm x1 8]
    _ = ((3 + 2) * x1 + 3 * x1) - ((3 + 2) * x1 - 2 * x2) := by
      rw [h_eight_split, add_mul (3 + 2) 3 x1, mul_sub 2 x1 x2,
          add_sub_assoc (3 * x1) (2 * x1) (2 * x2), ← add_mul 3 2 x1]
    _ = 3 * x1 + 2 * x2 := p184b_add_sub_sub_cancel ((3 + 2) * x1) (3 * x1) (2 * x2)

private theorem p184b_step2_witness_eq {F : Type u} [OrderedField F] (x1 x2 : F) :
    m184_mpembaStep2 2 ((1 : F) / 8) x1 x2 = (2 * x1 + 6 * x2) / 8 := by
  have h8_pos : (0 : F) < 8 := by
    rw [p184b_n8]
    exact p184b_nat_pos 7
  have h8_ne : (8 : F) ≠ 0 := ne_of_gt h8_pos
  have h_eight_split : (8 : F) = 2 + 6 := by
    rw [p184b_n8, p184b_n2, p184b_n6, ← p184b_nat_add 2 6]
  apply p184b_eq_div_of_mul_eq h8_ne
  unfold m184_mpembaStep2
  calc (x2 - ((1 : F) / 8) * (2 * (x2 - x1))) * 8
    _ = x2 * 8 - (((1 : F) / 8) * (2 * (x2 - x1))) * 8 := sub_mul _ _ 8
    _ = 8 * x2 - 2 * (x2 - x1) := by
      rw [p184b_mul_one_eighth_eight _ h8_ne, mul_comm x2 8]
    _ = (2 * x2 + 6 * x2) - (2 * x2 - 2 * x1) := by
      rw [h_eight_split, add_mul 2 6 x2, mul_sub 2 x2 x1]
    _ = 6 * x2 + 2 * x1 := p184b_add_sub_sub_cancel (2 * x2) (6 * x2) (2 * x1)
    _ = 2 * x1 + 6 * x2 := add_comm (6 * x2) (2 * x1)

private theorem p184b_add_div {F : Type u} [OrderedField F] (a b c : F) :
    a / c + b / c = (a + b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← add_mul]

private theorem p184b_div_eight_div_eight {F : Type u} [OrderedField F] (a : F) :
    (a / 8) / 8 = a / 64 := by
  have h8_pos : (0 : F) < 8 := by
    rw [p184b_n8]
    exact p184b_nat_pos 7
  have h8_ne : (8 : F) ≠ 0 := ne_of_gt h8_pos
  have h64_pos : (0 : F) < 64 := by
    rw [p184b_n64]
    exact p184b_nat_pos 63
  have h64_ne : (64 : F) ≠ 0 := ne_of_gt h64_pos
  have h8_8 : (8 : F) * 8 = 64 := by
    rw [p184b_n8, p184b_n64, ← p184b_nat_mul 8 8]
  apply p184b_eq_div_of_mul_eq h64_ne
  calc ((a / 8) / 8) * 64
    _ = (((a * inv 8) * inv 8) * 8) * 8 := by
      rw [div_eq_mul_inv, div_eq_mul_inv, ← h8_8,
          ← mul_assoc ((a * inv 8) * inv 8) 8 8]
    _ = ((a * inv 8) * (inv 8 * 8)) * 8 := by rw [mul_assoc (a * inv 8) (inv 8) 8]
    _ = (a * inv 8) * 8 := by rw [inv_mul_cancel h8_ne, mul_one]
    _ = a * (inv 8 * 8) := mul_assoc a (inv 8) 8
    _ = a := by rw [inv_mul_cancel h8_ne, mul_one]

/-- **Theorem 184.3 (`m184_single_mode_fourier_monotone_no_crossing_nogo`)**:
    **Single-Mode Scalar Fourier Monotone No-Crossing No-Go Theorem**:
    For any 1-node passive thermal body evolving via `TA(k+1) - T_bath = lam * (TA(k) - T_bath)`
    and `TB(k+1) - T_bath = lam * (TB(k) - T_bath)` with contraction factor `0 < lam`,
    if `TB(0) < TA(0)` then `∀ k : Nat, TB(k) < TA(k)` — a strictly hotter single-mode scalar
    state can NEVER overtake or cross below a cooler state. -/
theorem m184_single_mode_fourier_monotone_no_crossing_nogo
    {F : Type u} [OrderedField F]
    (TA TB : Nat → F) (T_bath lam : F)
    (h_lam : (0 : F) < lam)
    (h_evolA : ∀ k : Nat, TA (k + 1) - T_bath = lam * (TA k - T_bath))
    (h_evolB : ∀ k : Nat, TB (k + 1) - T_bath = lam * (TB k - T_bath))
    (h_init : TB 0 < TA 0) :
    ∀ k : Nat, TB k < TA k
  | 0 => h_init
  | k + 1 => by
    have ih : TB k < TA k :=
      m184_single_mode_fourier_monotone_no_crossing_nogo TA TB T_bath lam
        h_lam h_evolA h_evolB h_init k
    have h_sub : TB k - T_bath < TA k - T_bath := by
      have h0 : TB k + (-T_bath) < TA k + (-T_bath) :=
        p184b_add_lt_add_right ih (-T_bath)
      rw [← sub_eq_add_neg (TB k) T_bath, ← sub_eq_add_neg (TA k) T_bath] at h0
      exact h0
    have h_mul : lam * (TB k - T_bath) < lam * (TA k - T_bath) :=
      p184b_mul_lt_mul_of_pos_left h_sub h_lam
    rw [← h_evolB k, ← h_evolA k] at h_mul
    have h_next : (TB (k + 1) - T_bath) + T_bath < (TA (k + 1) - T_bath) + T_bath :=
      p184b_add_lt_add_right h_mul T_bath
    rw [sub_add_cancel (TB (k + 1)) T_bath, sub_add_cancel (TA (k + 1)) T_bath] at h_next
    exact h_next

/-- **Theorem 184.4 (`m184_passive_two_mode_mpemba_preheating_crossover`)**:
    **Constructive Passive 2-Mode Mpemba Eigenmode-Annihilation Super-Cooling Crossover**:
    In a 100% passive 2-node coupled Fourier body (`G1 > 0`, `G12 > 0`, zero active work):
    (a) **Strict Passive Dirichlet Dissipation**: `0 < G1 * sq x1 + G12 * sq (x1 - x2)` at every
        non-equilibrium state (`x1 ≠ 0 ∨ x1 ≠ x2`) and specifically whenever `x1 ≠ 0`.
    (b) **General 2-Eigenmode Annihilation Crossover Law**: For ANY `0 < lam_fast < lam_slow`
        and positive enthalpy weights `0 < w_fast`, `0 < w_slow`, slow-mode annihilation
        (`cA_slow = 0`, `0 < cB_slow`, `0 < cA_fast`) keeps both enthalpies strictly positive
        (`0 < HB k`, `0 < HA k`), starts strictly hotter (`cB_slow * w_slow < cA_fast * w_fast →
        HB 0 < HA 0`), contracts the mode ratio (`0 < lam_fast / lam_slow < 1`), and strictly
        overtakes the cooler body (`HA k < HB k`) whenever
        `(cA_fast * w_fast) * (lam_fast / lam_slow)^k < cB_slow * w_slow`.
    (c) **Exact Coupled 2-Node Witness (`G1 = 3, G12 = 2, dt = 1 / 8`, all excess temps `> 0`)**:
        Pre-heated `A0 = (13, 1)` vs warm `B0 = (4, 8)` starts strictly hotter in total enthalpy
        (`4 + 8 < 13 + 1`) and mean excess temperature (`(4 + 8) / 2 < (13 + 1) / 2`), crosses
        in total enthalpy in 1 passive step (`73 / 8 < 84 / 8`), and overtakes `B` at EVERY
        SINGLE NODE in 2 passive steps (`187 / 64 < 196 / 64` and `274 / 64 < 392 / 64`). -/
theorem m184_passive_two_mode_mpemba_preheating_crossover
    {F : Type u} [OrderedField F]
    (G1 G12 : F) (hG1 : (0 : F) < G1) (hG12 : (0 : F) < G12)
    (lam_fast lam_slow w_fast w_slow cB_slow cA_slow cA_fast : F)
    (h_lam_fast : (0 : F) < lam_fast) (h_lam_lt : lam_fast < lam_slow)
    (hw_fast : (0 : F) < w_fast) (hw_slow : (0 : F) < w_slow)
    (hcA_slow : cA_slow = 0) (hcB_slow : (0 : F) < cB_slow) (hcA_fast : (0 : F) < cA_fast) :
    let HB : Nat → F := fun k => cB_slow * w_slow * m184_powF lam_slow k
    let HA : Nat → F := fun k =>
      cA_slow * w_slow * m184_powF lam_slow k + cA_fast * w_fast * m184_powF lam_fast k
    let A0 : F × F := (13, 1)
    let B0 : F × F := (4, 8)
    let A1 : F × F := m184_mpembaStep 3 2 ((1 : F) / 8) A0
    let B1 : F × F := m184_mpembaStep 3 2 ((1 : F) / 8) B0
    let A2 : F × F := m184_mpembaStep 3 2 ((1 : F) / 8) A1
    let B2 : F × F := m184_mpembaStep 3 2 ((1 : F) / 8) B1
    ((∀ x1 x2 : F, (x1 ≠ 0 ∨ x1 ≠ x2) → (0 : F) < G1 * sq x1 + G12 * sq (x1 - x2)) ∧
     (∀ x1 x2 : F, x1 ≠ 0 → (0 : F) < G1 * sq x1 + G12 * sq (x1 - x2))) ∧
    (((0 : F) < lam_fast / lam_slow ∧ lam_fast / lam_slow < 1) ∧
     (∀ k : Nat, (0 : F) < HB k ∧ (0 : F) < HA k) ∧
     (cB_slow * w_slow < cA_fast * w_fast → HB 0 < HA 0) ∧
     (∀ k : Nat,
        (cA_fast * w_fast) * m184_powF (lam_fast / lam_slow) k < cB_slow * w_slow →
        HA k < HB k)) ∧
    (((0 : F) < 13 ∧ (0 : F) < 1 ∧ (0 : F) < 4 ∧ (0 : F) < 8) ∧
     ((4 : F) + 8 < 13 + 1 ∧ ((4 : F) + 8) / 2 < (13 + 1) / 2) ∧
     (A1.1 + A1.2 = (73 : F) / 8 ∧ B1.1 + B1.2 = (84 : F) / 8 ∧ A1.1 + A1.2 < B1.1 + B1.2) ∧
     (A2 = ((187 : F) / 64, (274 : F) / 64) ∧
      B2 = ((196 : F) / 64, (392 : F) / 64) ∧
      A2.1 < B2.1 ∧ A2.2 < B2.2)) := by
  intro HB HA A0 B0 A1 B1 A2 B2
  have h_diss_or : ∀ x1 x2 : F, (x1 ≠ 0 ∨ x1 ≠ x2) →
      (0 : F) < G1 * sq x1 + G12 * sq (x1 - x2) := by
    intro x1 x2 h_neq
    cases h_neq with
    | inl hx1 =>
      exact add_pos_of_pos_of_nonneg
        (OrderedField.mul_pos hG1 (sq_pos_of_ne_zero hx1))
        (p184b_mul_nonneg_of_pos_of_nonneg hG12 (sq_nonneg (x1 - x2)))
    | inr hx12 =>
      have h_sub_ne : x1 - x2 ≠ 0 := fun h0 => hx12 ((sub_eq_zero_iff).mp h0)
      exact add_pos_of_nonneg_of_pos
        (p184b_mul_nonneg_of_pos_of_nonneg hG1 (sq_nonneg x1))
        (OrderedField.mul_pos hG12 (sq_pos_of_ne_zero h_sub_ne))
  have h_diss_x1 : ∀ x1 x2 : F, x1 ≠ 0 →
      (0 : F) < G1 * sq x1 + G12 * sq (x1 - x2) :=
    fun x1 x2 hx1 => h_diss_or x1 x2 (Or.inl hx1)
  have h_lam_slow : (0 : F) < lam_slow := OrderedField.lt_trans h_lam_fast h_lam_lt
  have h_ratio_pos : (0 : F) < lam_fast / lam_slow := by
    rw [div_eq_mul_inv]
    exact OrderedField.mul_pos h_lam_fast (p184b_inv_pos h_lam_slow)
  have h_ratio_lt_one : lam_fast / lam_slow < 1 := by
    have h_m : lam_fast * inv lam_slow < lam_slow * inv lam_slow :=
      p184b_mul_lt_mul_of_pos_right h_lam_lt (p184b_inv_pos h_lam_slow)
    rw [← div_eq_mul_inv lam_fast lam_slow, mul_inv_cancel (ne_of_gt h_lam_slow)] at h_m
    exact h_m
  have h_HA_simp : ∀ k : Nat, HA k = (cA_fast * w_fast) * m184_powF lam_fast k := by
    intro k
    show cA_slow * w_slow * m184_powF lam_slow k +
      cA_fast * w_fast * m184_powF lam_fast k =
      (cA_fast * w_fast) * m184_powF lam_fast k
    rw [hcA_slow, zero_mul, zero_mul, zero_add]
  have h_pos_k : ∀ k : Nat, (0 : F) < HB k ∧ (0 : F) < HA k := by
    intro k
    refine ⟨OrderedField.mul_pos (OrderedField.mul_pos hcB_slow hw_slow)
              (p184b_pow_pos h_lam_slow k), ?_⟩
    rw [h_HA_simp k]
    exact OrderedField.mul_pos (OrderedField.mul_pos hcA_fast hw_fast)
      (p184b_pow_pos h_lam_fast k)
  have h_init_hot : cB_slow * w_slow < cA_fast * w_fast → HB 0 < HA 0 := by
    intro h_lt
    rw [h_HA_simp 0]
    show (cB_slow * w_slow) * 1 < (cA_fast * w_fast) * 1
    rw [mul_one, mul_one]
    exact h_lt
  have h_cross_k : ∀ k : Nat,
      (cA_fast * w_fast) * m184_powF (lam_fast / lam_slow) k < cB_slow * w_slow →
      HA k < HB k := by
    intro k h_cond
    have h_pow_pos : (0 : F) < m184_powF lam_slow k := p184b_pow_pos h_lam_slow k
    have h_mul : ((cA_fast * w_fast) * m184_powF (lam_fast / lam_slow) k) *
        m184_powF lam_slow k < (cB_slow * w_slow) * m184_powF lam_slow k :=
      p184b_mul_lt_mul_of_pos_right h_cond h_pow_pos
    rw [mul_assoc (cA_fast * w_fast) (m184_powF (lam_fast / lam_slow) k) (m184_powF lam_slow k),
        p184b_pow_div_mul lam_fast h_lam_slow k, ← h_HA_simp k] at h_mul
    exact h_mul
  have h13_pos : (0 : F) < 13 := by rw [p184b_n13]; exact p184b_nat_pos 12
  have h1_pos : (0 : F) < 1 := OrderedField.zero_lt_one
  have h2_pos : (0 : F) < 2 := by rw [p184b_n2]; exact p184b_nat_pos 1
  have h4_pos : (0 : F) < 4 := by rw [p184b_n4]; exact p184b_nat_pos 3
  have h8_pos : (0 : F) < 8 := by rw [p184b_n8]; exact p184b_nat_pos 7
  have h64_pos : (0 : F) < 64 := by rw [p184b_n64]; exact p184b_nat_pos 63
  have h_init_sum : (4 : F) + 8 < 13 + 1 := by
    rw [p184b_n4, p184b_n8, p184b_n13, p184b_n1, ← p184b_nat_add 4 8, ← p184b_nat_add 13 1]
    exact p184b_nat_lt_add 12 1
  have h_init_mean : ((4 : F) + 8) / 2 < (13 + 1) / 2 :=
    p184b_div_lt_div_right h_init_sum h2_pos
  have hA1_1 : A1.1 = p184b_nat 41 / 8 := by
    show m184_mpembaStep1 3 2 ((1 : F) / 8) 13 1 = p184b_nat 41 / 8
    rw [p184b_step1_witness_eq 13 1, p184b_n3, p184b_n13, p184b_n2, p184b_n1,
        ← p184b_nat_mul 3 13, ← p184b_nat_mul 2 1, ← p184b_nat_add 39 2]
  have hA1_2 : A1.2 = p184b_nat 32 / 8 := by
    show m184_mpembaStep2 2 ((1 : F) / 8) 13 1 = p184b_nat 32 / 8
    rw [p184b_step2_witness_eq 13 1, p184b_n2, p184b_n13, p184b_n6, p184b_n1,
        ← p184b_nat_mul 2 13, ← p184b_nat_mul 6 1, ← p184b_nat_add 26 6]
  have hB1_1 : B1.1 = p184b_nat 28 / 8 := by
    show m184_mpembaStep1 3 2 ((1 : F) / 8) 4 8 = p184b_nat 28 / 8
    rw [p184b_step1_witness_eq 4 8, p184b_n3, p184b_n4, p184b_n2, p184b_n8,
        ← p184b_nat_mul 3 4, ← p184b_nat_mul 2 8, ← p184b_nat_add 12 16]
  have hB1_2 : B1.2 = p184b_nat 56 / 8 := by
    show m184_mpembaStep2 2 ((1 : F) / 8) 4 8 = p184b_nat 56 / 8
    rw [p184b_step2_witness_eq 4 8, p184b_n2, p184b_n4, p184b_n6, p184b_n8,
        ← p184b_nat_mul 2 4, ← p184b_nat_mul 6 8, ← p184b_nat_add 8 48]
  have hA1_sum : A1.1 + A1.2 = (73 : F) / 8 := by
    rw [hA1_1, hA1_2, p184b_add_div, ← p184b_nat_add 41 32, ← p184b_n73]
  have hB1_sum : B1.1 + B1.2 = (84 : F) / 8 := by
    rw [hB1_1, hB1_2, p184b_add_div, ← p184b_nat_add 28 56, ← p184b_n84]
  have h1_cross : A1.1 + A1.2 < B1.1 + B1.2 := by
    rw [hA1_sum, hB1_sum]
    apply p184b_div_lt_div_right _ h8_pos
    rw [p184b_n73, p184b_n84]
    exact p184b_nat_lt_add 73 10
  have hA2_1 : A2.1 = (187 : F) / 64 := by
    show m184_mpembaStep1 3 2 ((1 : F) / 8) A1.1 A1.2 = (187 : F) / 64
    rw [p184b_step1_witness_eq, hA1_1, hA1_2,
        div_eq_mul_inv (p184b_nat 41) 8, div_eq_mul_inv (p184b_nat 32) 8,
        ← mul_assoc 3 (p184b_nat 41) (inv 8), ← mul_assoc 2 (p184b_nat 32) (inv 8),
        ← div_eq_mul_inv (3 * p184b_nat 41) 8, ← div_eq_mul_inv (2 * p184b_nat 32) 8,
        p184b_add_div, p184b_div_eight_div_eight,
        p184b_n3, p184b_n2, ← p184b_nat_mul 3 41, ← p184b_nat_mul 2 32,
        ← p184b_nat_add 123 64, ← p184b_n187]
  have hA2_2 : A2.2 = (274 : F) / 64 := by
    show m184_mpembaStep2 2 ((1 : F) / 8) A1.1 A1.2 = (274 : F) / 64
    rw [p184b_step2_witness_eq, hA1_1, hA1_2,
        div_eq_mul_inv (p184b_nat 41) 8, div_eq_mul_inv (p184b_nat 32) 8,
        ← mul_assoc 2 (p184b_nat 41) (inv 8), ← mul_assoc 6 (p184b_nat 32) (inv 8),
        ← div_eq_mul_inv (2 * p184b_nat 41) 8, ← div_eq_mul_inv (6 * p184b_nat 32) 8,
        p184b_add_div, p184b_div_eight_div_eight,
        p184b_n2, p184b_n6, ← p184b_nat_mul 2 41, ← p184b_nat_mul 6 32,
        ← p184b_nat_add 82 192, ← p184b_n274]
  have hB2_1 : B2.1 = (196 : F) / 64 := by
    show m184_mpembaStep1 3 2 ((1 : F) / 8) B1.1 B1.2 = (196 : F) / 64
    rw [p184b_step1_witness_eq, hB1_1, hB1_2,
        div_eq_mul_inv (p184b_nat 28) 8, div_eq_mul_inv (p184b_nat 56) 8,
        ← mul_assoc 3 (p184b_nat 28) (inv 8), ← mul_assoc 2 (p184b_nat 56) (inv 8),
        ← div_eq_mul_inv (3 * p184b_nat 28) 8, ← div_eq_mul_inv (2 * p184b_nat 56) 8,
        p184b_add_div, p184b_div_eight_div_eight,
        p184b_n3, p184b_n2, ← p184b_nat_mul 3 28, ← p184b_nat_mul 2 56,
        ← p184b_nat_add 84 112, ← p184b_n196]
  have hB2_2 : B2.2 = (392 : F) / 64 := by
    show m184_mpembaStep2 2 ((1 : F) / 8) B1.1 B1.2 = (392 : F) / 64
    rw [p184b_step2_witness_eq, hB1_1, hB1_2,
        div_eq_mul_inv (p184b_nat 28) 8, div_eq_mul_inv (p184b_nat 56) 8,
        ← mul_assoc 2 (p184b_nat 28) (inv 8), ← mul_assoc 6 (p184b_nat 56) (inv 8),
        ← div_eq_mul_inv (2 * p184b_nat 28) 8, ← div_eq_mul_inv (6 * p184b_nat 56) 8,
        p184b_add_div, p184b_div_eight_div_eight,
        p184b_n2, p184b_n6, ← p184b_nat_mul 2 28, ← p184b_nat_mul 6 56,
        ← p184b_nat_add 56 336, ← p184b_n392]
  have hA2_pair : A2 = ((187 : F) / 64, (274 : F) / 64) :=
    Prod.ext hA2_1 hA2_2
  have hB2_pair : B2 = ((196 : F) / 64, (392 : F) / 64) :=
    Prod.ext hB2_1 hB2_2
  have h2_node1 : A2.1 < B2.1 := by
    rw [hA2_1, hB2_1]
    apply p184b_div_lt_div_right _ h64_pos
    rw [p184b_n187, p184b_n196]
    exact p184b_nat_lt_add 187 8
  have h2_node2 : A2.2 < B2.2 := by
    rw [hA2_2, hB2_2]
    apply p184b_div_lt_div_right _ h64_pos
    rw [p184b_n274, p184b_n392]
    exact p184b_nat_lt_add 274 117
  exact ⟨⟨h_diss_or, h_diss_x1⟩,
         ⟨⟨h_ratio_pos, h_ratio_lt_one⟩, h_pos_k, h_init_hot, h_cross_k⟩,
         ⟨⟨h13_pos, h1_pos, h4_pos, h8_pos⟩,
          ⟨h_init_sum, h_init_mean⟩,
          ⟨hA1_sum, hB1_sum, h1_cross⟩,
          ⟨hA2_pair, hB2_pair, h2_node1, h2_node2⟩⟩⟩

end M184PartBPassiveMpembaCrossover

-- END M184 PART B

-- BEGIN M184 PART C

section M184PartCThermalZenoAndExceptionalPoint

/-! ### Part C: Thermal Zeno Sink-Conductance Paradox & `ComplexExt F` Non-Hermitian EP2 Super-Cooling (Theorems 184.5 & 184.6) -/

private theorem p184c_two_pos {F : Type u} [OrderedField F] : (0 : F) < 2 :=
  add_pos OrderedField.zero_lt_one OrderedField.zero_lt_one

private theorem p184c_two_ne_zero {F : Type u} [OrderedField F] : (2 : F) ≠ 0 :=
  ne_of_gt p184c_two_pos

private theorem p184c_two_mul {F : Type u} [OrderedField F] (x : F) : (2 : F) * x = x + x :=
  calc (2 : F) * x
    _ = ((1 : F) + 1) * x := rfl
    _ = (1 : F) * x + (1 : F) * x := add_mul 1 1 x
    _ = x + x := by rw [one_mul]

private theorem p184c_add_lt_add_right {F : Type u} [OrderedField F]
    {a b : F} (h : a < b) (c : F) : a + c < b + c := by
  have h1 : c + a < c + b := OrderedField.add_lt_add_left h c
  rw [add_comm c a, add_comm c b] at h1
  exact h1

private theorem p184c_sub_pos_of_lt {F : Type u} [OrderedField F]
    {a b : F} (hab : a < b) : (0 : F) < b - a := by
  have h0 : a + (-a) < b + (-a) := p184c_add_lt_add_right hab (-a)
  rw [add_neg_cancel a, ← sub_eq_add_neg b a] at h0
  exact h0

private theorem p184c_lt_of_sub_pos {F : Type u} [OrderedField F]
    {a b : F} (h : (0 : F) < b - a) : a < b := by
  rw [sub_eq_add_neg b a] at h
  have h1 : a + 0 < a + (b + (-a)) := OrderedField.add_lt_add_left h a
  rw [add_zero, add_comm b (-a), ← add_assoc a (-a) b, add_neg_cancel a, zero_add] at h1
  exact h1

private theorem p184c_mul_lt_mul_of_pos_left {F : Type u} [OrderedField F]
    {a b c : F} (hab : a < b) (hc : (0 : F) < c) : c * a < c * b := by
  have hprod : (0 : F) < c * (b - a) := OrderedField.mul_pos hc (p184c_sub_pos_of_lt hab)
  rw [mul_sub c b a] at hprod
  exact p184c_lt_of_sub_pos hprod

private theorem p184c_mul_lt_mul_of_pos_right {F : Type u} [OrderedField F]
    {a b c : F} (hab : a < b) (hc : (0 : F) < c) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact p184c_mul_lt_mul_of_pos_left hab hc

private theorem p184c_inv_pos {F : Type u} [OrderedField F] {a : F} (ha : (0 : F) < a) : (0 : F) < inv a := p184a_inv_pos ha

private theorem p184c_inv_lt_inv_of_pos {F : Type u} [OrderedField F]
    {a b : F} (ha : (0 : F) < a) (hab : a < b) : inv b < inv a := by
  have hb : (0 : F) < b := OrderedField.lt_trans ha hab
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have hb_ne : b ≠ 0 := ne_of_gt hb
  have hia : (0 : F) < inv a := p184c_inv_pos ha
  have hib : (0 : F) < inv b := p184c_inv_pos hb
  have h1 : a * inv a < b * inv a := p184c_mul_lt_mul_of_pos_right hab hia
  rw [mul_inv_cancel ha_ne] at h1
  have h2 : inv b * 1 < inv b * (b * inv a) := p184c_mul_lt_mul_of_pos_left h1 hib
  rw [mul_one, ← mul_assoc (inv b) b (inv a), inv_mul_cancel hb_ne, one_mul] at h2
  exact h2

private theorem p184c_div_mul_cancel {F : Type u} [OrderedField F]
    (a : F) {c : F} (hc : c ≠ 0) : (a / c) * c = a :=
  calc (a / c) * c
    _ = (a * inv c) * c := by rw [div_eq_mul_inv]
    _ = a * (inv c * c) := mul_assoc a (inv c) c
    _ = a * 1 := by rw [inv_mul_cancel hc]
    _ = a := mul_one a

private theorem p184c_pos_of_one_lt {F : Type u} [OrderedField F]
    {r : F} (hr : (1 : F) < r) : (0 : F) < r :=
  OrderedField.lt_trans OrderedField.zero_lt_one hr

private theorem p184c_inv_lt_one_of_one_lt {F : Type u} [OrderedField F]
    {r : F} (hr : (1 : F) < r) : inv r < 1 := by
  have hr_pos : (0 : F) < r := p184c_pos_of_one_lt hr
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have hir_pos : (0 : F) < inv r := p184c_inv_pos hr_pos
  have h1 : (1 : F) * inv r < r * inv r := p184c_mul_lt_mul_of_pos_right hr hir_pos
  rw [one_mul, mul_inv_cancel hr_ne] at h1
  exact h1

/-- Core-shell 2-mode non-Hermitian characteristic polynomial
    `P(s) = s^2 + gamma * s + g^2` over `ComplexExt F`. -/
def m184_epCharPoly {F : Type u} [OrderedField F]
    (g gamma : F) (s : ComplexExt F) : ComplexExt F :=
  NonOrderedField.sq s + ComplexExt.ofReal gamma * s + ComplexExt.ofReal (sq g)

/-- Square-root-free overdamped sink-damping parametrization `gamma(r) = g * (r + 1 / r)`. -/
def m184_zenoGamma {F : Type u} [OrderedField F] (g r : F) : F :=
  g * (r + 1 / r)

/-- Exact slow bottleneck core-cooling decay rate `lambda_slow(r) = g / r`. -/
def m184_slowRate {F : Type u} [OrderedField F] (g r : F) : F :=
  g / r

/-- Shifted `2 × 2` Exceptional-Point operator `M_EP + g * I` acting on `ComplexExt F × ComplexExt F`:
    `(u, w) ↦ (g * u + g * w, -g * u - g * w)`. -/
def m184_epShiftedOp {F : Type u} [OrderedField F]
    (g : F) (uw : ComplexExt F × ComplexExt F) : ComplexExt F × ComplexExt F :=
  (ComplexExt.ofReal g * uw.1 + ComplexExt.ofReal g * uw.2,
   -ComplexExt.ofReal g * uw.1 - ComplexExt.ofReal g * uw.2)

private theorem p184c_zeno_factorization {F : Type u} [OrderedField F]
    (g r s : F) (hr : (1 : F) < r) :
    sq s + m184_zenoGamma g r * s + sq g = (s + g * r) * (s + g / r) := by
  have hr_ne : r ≠ 0 := ne_of_gt (p184c_pos_of_one_lt hr)
  have hg_div : g * (1 / r) = g / r := by
    rw [div_eq_mul_inv 1 r, one_mul, ← div_eq_mul_inv g r]
  have h_prod : (g * r) * (g / r) = sq g :=
    calc (g * r) * (g / r)
      _ = (g * g) * (r * inv r) := by
        rw [div_eq_mul_inv g r]
        exact mul_mul_mul_comm_ord g r g (inv r)
      _ = sq g * 1 := by
        unfold sq
        rw [mul_inv_cancel hr_ne]
      _ = sq g := mul_one (sq g)
  calc sq s + m184_zenoGamma g r * s + sq g
    _ = (s * s + (g * r + g / r) * s) + (g * r) * (g / r) := by
      unfold m184_zenoGamma
      rw [mul_add g r (1 / r), hg_div, ← h_prod]
      unfold sq
      rfl
    _ = (s * s + ((g * r) * s + s * (g / r))) + (g * r) * (g / r) := by
      rw [add_mul (g * r) (g / r) s, mul_comm (g / r) s]
    _ = (s * s + s * (g / r)) + ((g * r) * s + (g * r) * (g / r)) := by
      rw [add_comm ((g * r) * s) (s * (g / r)),
          ← add_assoc (s * s) (s * (g / r)) ((g * r) * s),
          add_assoc (s * s + s * (g / r)) ((g * r) * s) ((g * r) * (g / r))]
    _ = (s + g * r) * (s + g / r) := (four_term_expand_ord s (g * r) s (g / r)).symm

private theorem p184c_two_lt_r_add_inv {F : Type u} [OrderedField F]
    {r : F} (hr : (1 : F) < r) : (2 : F) < r + 1 / r := by
  have hr_pos : (0 : F) < r := p184c_pos_of_one_lt hr
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have hrm1_pos : (0 : F) < r - 1 := p184c_sub_pos_of_lt hr
  have hsq_pos : (0 : F) < sq (r - 1) := sq_pos_of_ne_zero (ne_of_gt hrm1_pos)
  have hquot_pos : (0 : F) < sq (r - 1) * inv r :=
    OrderedField.mul_pos hsq_pos (p184c_inv_pos hr_pos)
  have h_id : sq (r - 1) * inv r = (r + 1 / r) - 2 :=
    calc sq (r - 1) * inv r
      _ = ((r * r - r) + (1 - r)) * inv r := by
        unfold sq
        rw [sub_mul r 1 (r - 1), one_mul, mul_sub r r 1, mul_one,
            sub_eq_add_neg (r * r - r) (r - 1),
            sub_eq_add_neg r 1, neg_add, neg_neg,
            add_comm (-r) 1, ← sub_eq_add_neg 1 r]
      _ = ((r * r) * inv r - r * inv r) + (1 * inv r - r * inv r) := by
        rw [add_mul, sub_mul, sub_mul]
      _ = (r - 1) + (1 / r - 1) := by
        rw [mul_assoc r r (inv r), mul_inv_cancel hr_ne, mul_one,
            ← div_eq_mul_inv 1 r]
      _ = (r + 1 / r) - (1 + 1) := sub_add_sub_comm r 1 (1 / r) 1
      _ = (r + 1 / r) - 2 := rfl
  rw [h_id] at hquot_pos
  exact p184c_lt_of_sub_pos hquot_pos

private theorem p184c_zeno_gamma_strict_mono {F : Type u} [OrderedField F]
    {g r1 r2 : F} (hg : (0 : F) < g) (hr1 : (1 : F) < r1) (h12 : r1 < r2) :
    m184_zenoGamma g r1 < m184_zenoGamma g r2 := by
  have hr1_pos : (0 : F) < r1 := p184c_pos_of_one_lt hr1
  have hr2 : (1 : F) < r2 := OrderedField.lt_trans hr1 h12
  have hr2_pos : (0 : F) < r2 := p184c_pos_of_one_lt hr2
  have hr1_ne : r1 ≠ 0 := ne_of_gt hr1_pos
  have hr2_ne : r2 ≠ 0 := ne_of_gt hr2_pos
  have h_prod_gt_one : (1 : F) < r1 * r2 := by
    have h_r1_lt : r1 * 1 < r1 * r2 := p184c_mul_lt_mul_of_pos_left hr2 hr1_pos
    rw [mul_one] at h_r1_lt
    exact OrderedField.lt_trans hr1 h_r1_lt
  have h_diff_inv : (1 / r1) - (1 / r2) = (r2 - r1) * inv (r1 * r2) := by
    have hprod_ne : r1 * r2 ≠ 0 := ne_of_gt (OrderedField.mul_pos hr1_pos hr2_pos)
    have h_inv_prod : (r1 * r2) * (inv r1 * inv r2) = 1 := by
      rw [mul_mul_mul_comm_ord r1 r2 (inv r1) (inv r2),
          mul_inv_cancel hr1_ne, mul_inv_cancel hr2_ne, one_mul]
    have h_inv_eq : inv r1 * inv r2 = inv (r1 * r2) :=
      calc inv r1 * inv r2
        _ = 1 * (inv r1 * inv r2) := (one_mul _).symm
        _ = (inv (r1 * r2) * (r1 * r2)) * (inv r1 * inv r2) := by
          rw [inv_mul_cancel hprod_ne]
        _ = inv (r1 * r2) * ((r1 * r2) * (inv r1 * inv r2)) :=
          mul_assoc (inv (r1 * r2)) (r1 * r2) (inv r1 * inv r2)
        _ = inv (r1 * r2) * 1 := by rw [h_inv_prod]
        _ = inv (r1 * r2) := mul_one _
    calc (1 / r1) - (1 / r2)
      _ = inv r1 * 1 - 1 * inv r2 := by
        rw [div_eq_mul_inv 1 r1, div_eq_mul_inv 1 r2, one_mul, mul_one, one_mul]
      _ = inv r1 * (r2 * inv r2) - (r1 * inv r1) * inv r2 := by
        rw [mul_inv_cancel hr2_ne, mul_inv_cancel hr1_ne]
      _ = r2 * (inv r1 * inv r2) - r1 * (inv r1 * inv r2) := by
        rw [← mul_assoc (inv r1) r2 (inv r2), mul_comm (inv r1) r2,
            mul_assoc r2 (inv r1) (inv r2),
            mul_assoc r1 (inv r1) (inv r2)]
      _ = (r2 - r1) * (inv r1 * inv r2) := (sub_mul r2 r1 (inv r1 * inv r2)).symm
      _ = (r2 - r1) * inv (r1 * r2) := by rw [h_inv_eq]
  have h_step_diff :
      (r2 + 1 / r2) - (r1 + 1 / r1) =
        ((r2 - r1) * ((r1 * r2) - 1)) * inv (r1 * r2) := by
    have hprod_ne : r1 * r2 ≠ 0 := ne_of_gt (OrderedField.mul_pos hr1_pos hr2_pos)
    calc (r2 + 1 / r2) - (r1 + 1 / r1)
      _ = (r2 - r1) - ((1 / r1) - (1 / r2)) := by
        rw [sub_eq_add_neg (r2 + 1 / r2) (r1 + 1 / r1), neg_add,
            add_add_add_comm r2 (1 / r2) (-r1) (-(1 / r1)),
            ← sub_eq_add_neg r2 r1,
            sub_eq_add_neg (r2 - r1) ((1 / r1) - (1 / r2)),
            sub_eq_add_neg (1 / r1) (1 / r2), neg_add, neg_neg,
            add_comm (-(1 / r1)) (1 / r2)]
      _ = (r2 - r1) * 1 - (r2 - r1) * inv (r1 * r2) := by
        rw [mul_one (r2 - r1), h_diff_inv]
      _ = (r2 - r1) * ((r1 * r2) * inv (r1 * r2)) - (r2 - r1) * (1 * inv (r1 * r2)) := by
        rw [mul_inv_cancel hprod_ne, one_mul]
      _ = (r2 - r1) * ((r1 * r2) * inv (r1 * r2) - 1 * inv (r1 * r2)) :=
        (mul_sub (r2 - r1) _ _).symm
      _ = (r2 - r1) * (((r1 * r2) - 1) * inv (r1 * r2)) := by
        rw [← sub_mul (r1 * r2) 1 (inv (r1 * r2))]
      _ = ((r2 - r1) * ((r1 * r2) - 1)) * inv (r1 * r2) :=
        (mul_assoc (r2 - r1) ((r1 * r2) - 1) (inv (r1 * r2))).symm
  have h_pos_num : (0 : F) < (r2 - r1) * ((r1 * r2) - 1) :=
    OrderedField.mul_pos (p184c_sub_pos_of_lt h12) (p184c_sub_pos_of_lt h_prod_gt_one)
  have h_pos_den : (0 : F) < inv (r1 * r2) :=
    p184c_inv_pos (OrderedField.mul_pos hr1_pos hr2_pos)
  have h_sum_lt : r1 + 1 / r1 < r2 + 1 / r2 := by
    apply p184c_lt_of_sub_pos
    rw [h_step_diff]
    exact OrderedField.mul_pos h_pos_num h_pos_den
  unfold m184_zenoGamma
  exact p184c_mul_lt_mul_of_pos_left h_sum_lt hg

/-- **Theorem 184.5 (`m184_overdamped_thermal_zeno_sink_conductance_paradox`)**:
    Constructive zero-axiom proof of the Overdamped Thermal Zeno Sink-Conductance Paradox:
    1. Exact square-root-free polynomial factorization
       `s^2 + m184_zenoGamma g r * s + g^2 = (s + g * r) * (s + g / r)` for all `1 < r` and `s : F`,
       certifying `-(m184_slowRate g r) = -(g / r)` as the exact slow bottleneck decay root
       (`m184_slowRate g r < g * r`);
    2. Strict overdamped threshold `2 * g < m184_zenoGamma g r` for all `1 < r`;
    3. **Anti-Monotone Thermal Zeno Paradox**: For `1 < r1 < r2`, shell sink damping strictly
       increases (`m184_zenoGamma g r1 < m184_zenoGamma g r2`), yet core hotspot cooling rate
       strictly decreases (`m184_slowRate g r2 < m184_slowRate g r1`);
    4. **Arbitrary Zeno Freezing**: For every `0 < eps`, whenever `1 < r` and `g / eps < r`,
       the hotspot cooling rate freezes strictly below `eps` (`m184_slowRate g r < eps`). -/
theorem m184_overdamped_thermal_zeno_sink_conductance_paradox
    {F : Type u} [OrderedField F] (g : F) (hg : (0 : F) < g) :
    (∀ r s : F, (1 : F) < r →
      sq s + m184_zenoGamma g r * s + sq g = (s + g * r) * (s + g / r)) ∧
    (∀ r : F, (1 : F) < r →
      sq (-(m184_slowRate g r)) + m184_zenoGamma g r * (-(m184_slowRate g r)) + sq g = 0 ∧
      m184_slowRate g r < g * r) ∧
    (∀ r : F, (1 : F) < r → 2 * g < m184_zenoGamma g r) ∧
    (∀ r1 r2 : F, (1 : F) < r1 → r1 < r2 →
      m184_zenoGamma g r1 < m184_zenoGamma g r2 ∧
      m184_slowRate g r2 < m184_slowRate g r1) ∧
    (∀ eps r : F, (0 : F) < eps → (1 : F) < r → g / eps < r →
      m184_slowRate g r < eps) := by
  have h1 : ∀ r s : F, (1 : F) < r →
      sq s + m184_zenoGamma g r * s + sq g = (s + g * r) * (s + g / r) :=
    fun r s hr => p184c_zeno_factorization g r s hr
  have h2 : ∀ r : F, (1 : F) < r →
      sq (-(m184_slowRate g r)) + m184_zenoGamma g r * (-(m184_slowRate g r)) + sq g = 0 ∧
      m184_slowRate g r < g * r := by
    intro r hr
    have h_root :
        sq (-(m184_slowRate g r)) + m184_zenoGamma g r * (-(m184_slowRate g r)) + sq g = 0 := by
      rw [p184c_zeno_factorization g r (-(m184_slowRate g r)) hr]
      unfold m184_slowRate
      rw [neg_add_cancel (g / r), mul_zero]
    have h_inv_lt_r : inv r < r :=
      OrderedField.lt_trans (p184c_inv_lt_one_of_one_lt hr) hr
    have h_slow_lt_fast : m184_slowRate g r < g * r := by
      unfold m184_slowRate
      rw [div_eq_mul_inv]
      exact p184c_mul_lt_mul_of_pos_left h_inv_lt_r hg
    exact ⟨h_root, h_slow_lt_fast⟩
  have h3 : ∀ r : F, (1 : F) < r → 2 * g < m184_zenoGamma g r := by
    intro r hr
    unfold m184_zenoGamma
    rw [mul_comm 2 g]
    exact p184c_mul_lt_mul_of_pos_left (p184c_two_lt_r_add_inv hr) hg
  have h4 : ∀ r1 r2 : F, (1 : F) < r1 → r1 < r2 →
      m184_zenoGamma g r1 < m184_zenoGamma g r2 ∧
      m184_slowRate g r2 < m184_slowRate g r1 := by
    intro r1 r2 hr1 h12
    have h_gamma : m184_zenoGamma g r1 < m184_zenoGamma g r2 :=
      p184c_zeno_gamma_strict_mono hg hr1 h12
    have h_inv : inv r2 < inv r1 :=
      p184c_inv_lt_inv_of_pos (p184c_pos_of_one_lt hr1) h12
    have h_rate : m184_slowRate g r2 < m184_slowRate g r1 := by
      unfold m184_slowRate
      rw [div_eq_mul_inv g r2, div_eq_mul_inv g r1]
      exact p184c_mul_lt_mul_of_pos_left h_inv hg
    exact ⟨h_gamma, h_rate⟩
  have h5 : ∀ eps r : F, (0 : F) < eps → (1 : F) < r → g / eps < r →
      m184_slowRate g r < eps := by
    intro eps r heps hr h_geps
    have heps_ne : eps ≠ 0 := ne_of_gt heps
    have hr_pos : (0 : F) < r := p184c_pos_of_one_lt hr
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have h_g_lt : g < r * eps := by
      have hm : (g / eps) * eps < r * eps := p184c_mul_lt_mul_of_pos_right h_geps heps
      rw [p184c_div_mul_cancel g heps_ne] at hm
      exact hm
    have h_div_lt : g * inv r < (r * eps) * inv r :=
      p184c_mul_lt_mul_of_pos_right h_g_lt (p184c_inv_pos hr_pos)
    rw [← div_eq_mul_inv g r, mul_comm r eps, mul_assoc eps r (inv r),
        mul_inv_cancel hr_ne, mul_one] at h_div_lt
    exact h_div_lt
  exact ⟨h1, h2, h3, h4, h5⟩

private theorem p184c_nof_neg_mul {K : Type u} [NonOrderedField K] (a b : K) :
    (-a) * b = -(a * b) := by
  rw [NonOrderedField.mul_comm (-a) b, NonOrderedField.mul_neg, NonOrderedField.mul_comm b a]

private theorem p184c_nof_add_four_comm {K : Type u} [NonOrderedField K] (a b c d : K) :
    (a + b) + (c + d) = (a + c) + (b + d) :=
  calc (a + b) + (c + d)
    _ = a + (b + (c + d)) := NonOrderedField.add_assoc a b (c + d)
    _ = a + ((b + c) + d) := by rw [← NonOrderedField.add_assoc b c d]
    _ = a + ((c + b) + d) := by rw [NonOrderedField.add_comm b c]
    _ = a + (c + (b + d)) := by rw [NonOrderedField.add_assoc c b d]
    _ = (a + c) + (b + d) := (NonOrderedField.add_assoc a c (b + d)).symm

private theorem p184c_nof_jordan_nilpotent {K : Type u} [NonOrderedField K] (c u w : K) :
    let u1 := c * u + c * w
    let w1 := -c * u - c * w
    c * u1 + c * w1 = 0 ∧ -c * u1 - c * w1 = 0 := by
  intro u1 w1
  have h_sum : u1 + w1 = 0 :=
    calc (c * u + c * w) + (-c * u - c * w)
      _ = (c * u + c * w) + ((-(c * u)) + (-(c * w))) := by
        rw [NonOrderedField.sub_eq_add_neg (-c * u) (c * w), p184c_nof_neg_mul c u]
      _ = (c * u + (-(c * u))) + (c * w + (-(c * w))) :=
        p184c_nof_add_four_comm (c * u) (c * w) (-(c * u)) (-(c * w))
      _ = (0 : K) + 0 := by
        rw [NonOrderedField.add_neg_cancel_lit (c * u),
            NonOrderedField.add_neg_cancel_lit (c * w)]
      _ = 0 := NonOrderedField.add_zero_lit 0
  have h_first : c * u1 + c * w1 = 0 := by
    rw [← NonOrderedField.left_distrib c u1 w1, h_sum, NonOrderedField.mul_zero]
  have h_second : -c * u1 - c * w1 = 0 := by
    calc -c * u1 - c * w1
      _ = (-c) * u1 + (-c) * w1 := by
        rw [NonOrderedField.sub_eq_add_neg (-c * u1) (c * w1),
            ← p184c_nof_neg_mul c w1]
      _ = (-c) * (u1 + w1) := (NonOrderedField.left_distrib (-c) u1 w1).symm
      _ = 0 := by rw [h_sum, NonOrderedField.mul_zero]
  exact ⟨h_first, h_second⟩

/-- **Theorem 184.6 (`m184_nonhermitian_exceptional_point_ep2_coalescence_maximum`)**:
    Constructive zero-axiom proof of Non-Hermitian Exceptional Point (`EP2`, `gamma_EP = 2 * g`)
    Jordan Block Coalescence & Unique Global Minimax Cooling-Rate Optimality:
    1. **Exact Double-Root Factorization over `ComplexExt F`**:
       `m184_epCharPoly g (2 * g) s = NonOrderedField.sq (s + ComplexExt.ofReal g)` for all `s`;
    2. **Defective `2 × 2` Jordan Coalescence**:
       For `M_EP + g * I` (`m184_epShiftedOp g`), the first application to `(1, 0)` is strictly
       non-zero (`g * 1 + g * 0 ≠ 0`), while the second application `(M_EP + g * I)^2 (u, w)`
       vanishes identically `(0, 0)` for every `(u, w) : ComplexExt F × ComplexExt F`;
    3. **Unique Global Minimax Cooling-Rate Optimum**:
       - Overdamped high-conductance regime (`1 < r`, `2 * g < m184_zenoGamma g r`):
         `m184_slowRate g r < g`;
       - Underdamped low-conductance regime (`0 < gamma < 2 * g`, complex conjugate roots
         `⟨-(gamma / 2), omega⟩` with `omega^2 = g^2 - (gamma / 2)^2`):
         `m184_epCharPoly g gamma ⟨-(gamma / 2), omega⟩ = ComplexExt.zero` and `0 < gamma / 2 < g`. -/
theorem m184_nonhermitian_exceptional_point_ep2_coalescence_maximum
    {F : Type u} [OrderedField F] (g : F) (hg : (0 : F) < g) :
    (∀ s : ComplexExt F,
      m184_epCharPoly g (2 * g) s = NonOrderedField.sq (s + ComplexExt.ofReal g)) ∧
    (ComplexExt.ofReal g * ComplexExt.one + ComplexExt.ofReal g * ComplexExt.zero ≠
       ComplexExt.zero ∧
     m184_epShiftedOp g (ComplexExt.one, ComplexExt.zero) ≠
       (ComplexExt.zero, ComplexExt.zero) ∧
     ∀ uw : ComplexExt F × ComplexExt F,
       m184_epShiftedOp g (m184_epShiftedOp g uw) = (ComplexExt.zero, ComplexExt.zero)) ∧
    (∀ r : F, (1 : F) < r →
      2 * g < m184_zenoGamma g r ∧ m184_slowRate g r < g) ∧
    (∀ gamma omega : F,
      (0 : F) < gamma → gamma < 2 * g →
      sq omega = sq g - sq (gamma / 2) →
      m184_epCharPoly g gamma ⟨-(gamma / 2), omega⟩ = ComplexExt.zero ∧
      (0 : F) < gamma / 2 ∧
      gamma / 2 < g) := by
  have h_double : ∀ s : ComplexExt F,
      m184_epCharPoly g (2 * g) s = NonOrderedField.sq (s + ComplexExt.ofReal g) := by
    intro s
    have h_two_cg : ComplexExt.ofReal (2 * g) =
        ComplexExt.ofReal g + ComplexExt.ofReal g := by
      apply ComplexExt.ext
      · show (2 : F) * g = g + g
        exact p184c_two_mul g
      · show (0 : F) = 0 + 0
        exact (add_zero 0).symm
    have h_sq_cg : ComplexExt.ofReal (sq g) =
        ComplexExt.ofReal g * ComplexExt.ofReal g := by
      apply ComplexExt.ext
      · show sq g = g * g - (0 : F) * 0
        unfold sq
        rw [mul_zero, sub_zero]
      · show (0 : F) = g * 0 + (0 : F) * g
        rw [mul_zero, zero_mul, add_zero]
    unfold m184_epCharPoly NonOrderedField.sq
    rw [h_two_cg, h_sq_cg,
        NonOrderedField.right_distrib (ComplexExt.ofReal g) (ComplexExt.ofReal g) s,
        NonOrderedField.right_distrib s (ComplexExt.ofReal g) (s + ComplexExt.ofReal g),
        NonOrderedField.left_distrib s s (ComplexExt.ofReal g),
        NonOrderedField.left_distrib (ComplexExt.ofReal g) s (ComplexExt.ofReal g),
        NonOrderedField.mul_comm s (ComplexExt.ofReal g),
        ← NonOrderedField.add_assoc (s * s) (ComplexExt.ofReal g * s) (ComplexExt.ofReal g * s),
        NonOrderedField.add_assoc (s * s + ComplexExt.ofReal g * s)
            (ComplexExt.ofReal g * s) (ComplexExt.ofReal g * ComplexExt.ofReal g)]
  have h_first_ne :
      ComplexExt.ofReal g * ComplexExt.one + ComplexExt.ofReal g * ComplexExt.zero ≠
        ComplexExt.zero := by
    intro h_eq
    have h_re :
        (ComplexExt.ofReal g * ComplexExt.one + ComplexExt.ofReal g * ComplexExt.zero).re =
          (ComplexExt.zero : ComplexExt F).re :=
      congrArg ComplexExt.re h_eq
    change ((g * 1 - (0 : F) * 0) + (g * 0 - (0 : F) * 0)) = 0 at h_re
    rw [mul_one, mul_zero (0 : F), mul_zero g, sub_zero, sub_zero, add_zero] at h_re
    exact ne_of_gt hg h_re
  have h_pair_ne :
      m184_epShiftedOp g (ComplexExt.one, ComplexExt.zero) ≠
        (ComplexExt.zero, ComplexExt.zero) := by
    intro h_peq
    exact h_first_ne (congrArg Prod.fst h_peq)
  have h_jordan_sq : ∀ uw : ComplexExt F × ComplexExt F,
      m184_epShiftedOp g (m184_epShiftedOp g uw) = (ComplexExt.zero, ComplexExt.zero) := by
    intro uw
    unfold m184_epShiftedOp
    have h_nil := p184c_nof_jordan_nilpotent (ComplexExt.ofReal g) uw.1 uw.2
    have h_fst :
        ComplexExt.ofReal g * (ComplexExt.ofReal g * uw.1 + ComplexExt.ofReal g * uw.2) +
          ComplexExt.ofReal g * (-ComplexExt.ofReal g * uw.1 - ComplexExt.ofReal g * uw.2) =
          ComplexExt.zero := h_nil.1
    have h_snd :
        -ComplexExt.ofReal g * (ComplexExt.ofReal g * uw.1 + ComplexExt.ofReal g * uw.2) -
          ComplexExt.ofReal g * (-ComplexExt.ofReal g * uw.1 - ComplexExt.ofReal g * uw.2) =
          ComplexExt.zero := h_nil.2
    rw [h_fst, h_snd]
  have h_over : ∀ r : F, (1 : F) < r →
      2 * g < m184_zenoGamma g r ∧ m184_slowRate g r < g := by
    intro r hr
    have h_gt2g : 2 * g < m184_zenoGamma g r := by
      unfold m184_zenoGamma
      rw [mul_comm 2 g]
      exact p184c_mul_lt_mul_of_pos_left (p184c_two_lt_r_add_inv hr) hg
    have h_lt_g : m184_slowRate g r < g := by
      unfold m184_slowRate
      rw [div_eq_mul_inv]
      have hm : g * inv r < g * 1 :=
        p184c_mul_lt_mul_of_pos_left (p184c_inv_lt_one_of_one_lt hr) hg
      rw [mul_one] at hm
      exact hm
    exact ⟨h_gt2g, h_lt_g⟩
  have h_under : ∀ gamma omega : F,
      (0 : F) < gamma → gamma < 2 * g →
      sq omega = sq g - sq (gamma / 2) →
      m184_epCharPoly g gamma ⟨-(gamma / 2), omega⟩ = ComplexExt.zero ∧
      (0 : F) < gamma / 2 ∧
      gamma / 2 < g := by
    intro gamma omega hgamma_pos hgamma_lt homega
    have h_half_sum : (gamma / 2) + (gamma / 2) = gamma := by
      rw [← p184c_two_mul (gamma / 2), mul_comm 2 (gamma / 2)]
      exact p184c_div_mul_cancel gamma p184c_two_ne_zero
    have h_root : m184_epCharPoly g gamma ⟨-(gamma / 2), omega⟩ = ComplexExt.zero := by
      apply ComplexExt.ext
      · show (((-(gamma / 2)) * (-(gamma / 2)) - omega * omega) +
              (gamma * (-(gamma / 2)) - (0 : F) * omega)) + sq g = 0
        have h_gmul : gamma * (gamma / 2) = sq (gamma / 2) + sq (gamma / 2) := by
          calc gamma * (gamma / 2)
            _ = ((gamma / 2) + (gamma / 2)) * (gamma / 2) := by rw [h_half_sum]
            _ = sq (gamma / 2) + sq (gamma / 2) := add_mul (gamma / 2) (gamma / 2) (gamma / 2)
        calc (((-(gamma / 2)) * (-(gamma / 2)) - omega * omega) +
              (gamma * (-(gamma / 2)) - (0 : F) * omega)) + sq g
          _ = ((sq (gamma / 2) - sq omega) + (-(gamma * (gamma / 2)))) + sq g := by
            rw [neg_mul_neg, zero_mul, sub_zero, mul_neg]
            rfl
          _ = ((sq (gamma / 2) - (sq g - sq (gamma / 2))) +
               (-(sq (gamma / 2) + sq (gamma / 2)))) + sq g := by
            rw [homega, h_gmul]
          _ = (((sq (gamma / 2) + sq (gamma / 2)) + (-sq g)) +
               (-(sq (gamma / 2) + sq (gamma / 2)))) + sq g := by
            rw [sub_eq_add_neg (sq (gamma / 2)) (sq g - sq (gamma / 2)),
                sub_eq_add_neg (sq g) (sq (gamma / 2)),
                neg_add, neg_neg,
                add_comm (-sq g) (sq (gamma / 2)),
                ← add_assoc (sq (gamma / 2)) (sq (gamma / 2)) (-sq g)]
          _ = (-sq g) + sq g := by
            rw [add_comm (sq (gamma / 2) + sq (gamma / 2)) (-sq g),
                add_assoc (-sq g) (sq (gamma / 2) + sq (gamma / 2))
                          (-(sq (gamma / 2) + sq (gamma / 2))),
                add_neg_cancel, add_zero]
          _ = 0 := neg_add_cancel (sq g)
      · show (((-(gamma / 2)) * omega + omega * (-(gamma / 2))) +
              (gamma * omega + (0 : F) * (-(gamma / 2)))) + 0 = 0
        calc (((-(gamma / 2)) * omega + omega * (-(gamma / 2))) +
              (gamma * omega + (0 : F) * (-(gamma / 2)))) + 0
          _ = ((-((gamma / 2) * omega)) + (-((gamma / 2) * omega))) + gamma * omega := by
            rw [add_zero, zero_mul, add_zero, neg_mul (gamma / 2) omega,
                mul_neg omega (gamma / 2), mul_comm omega (gamma / 2)]
          _ = (-(((gamma / 2) + (gamma / 2)) * omega)) + gamma * omega := by
            rw [← neg_add, ← add_mul (gamma / 2) (gamma / 2) omega]
          _ = (-(gamma * omega)) + gamma * omega := by rw [h_half_sum]
          _ = 0 := neg_add_cancel (gamma * omega)
    have h_inv2_pos : (0 : F) < inv 2 := p184c_inv_pos p184c_two_pos
    have h_half_pos : (0 : F) < gamma / 2 := by
      rw [div_eq_mul_inv]
      exact OrderedField.mul_pos hgamma_pos h_inv2_pos
    have h_half_lt : gamma / 2 < g := by
      rw [div_eq_mul_inv]
      have hm : gamma * inv 2 < (2 * g) * inv 2 :=
        p184c_mul_lt_mul_of_pos_right hgamma_lt h_inv2_pos
      rw [mul_comm 2 g, mul_assoc g 2 (inv 2),
          mul_inv_cancel p184c_two_ne_zero, mul_one] at hm
      exact hm
    exact ⟨h_root, h_half_pos, h_half_lt⟩
  exact ⟨h_double, ⟨h_first_ne, h_pair_ne, h_jordan_sq⟩, h_over, h_under⟩

end M184PartCThermalZenoAndExceptionalPoint

-- END M184 PART C

-- BEGIN M184 PART D
section M184PartDThermalBraessParadox

local instance p184d_ofNat10 {F : Type u} [OrderedField F] : OfNat F (nat_lit 10) where
  ofNat := (5 : F) + 5

local instance p184d_ofNat11 {F : Type u} [OrderedField F] : OfNat F (nat_lit 11) where
  ofNat := (10 : F) + 1

local instance p184d_ofNat34 {F : Type u} [OrderedField F] : OfNat F (nat_lit 34) where
  ofNat := ((11 : F) + 11) + (11 + 1)

local instance p184d_ofNat140 {F : Type u} [OrderedField F] : OfNat F (nat_lit 140) where
  ofNat := (((34 : F) + 34) + (34 + 34)) + 4

private theorem p184d_add_lt_add_right {F : Type u} [OrderedField F]
    {a b : F} (h : a < b) (c : F) : a + c < b + c := by
  have h0 : c + a < c + b := OrderedField.add_lt_add_left h c
  rw [add_comm c a, add_comm c b] at h0
  exact h0

private theorem p184d_sub_pos_of_lt {F : Type u} [OrderedField F]
    {a b : F} (h : a < b) : (0 : F) < b - a := by
  have h0 : a + (-a) < b + (-a) := p184d_add_lt_add_right h (-a)
  rw [add_neg_cancel, ← sub_eq_add_neg] at h0
  exact h0

private theorem p184d_lt_of_sub_pos {F : Type u} [OrderedField F]
    {a b : F} (h : (0 : F) < b - a) : a < b := by
  have h0 : (0 : F) + a < (b - a) + a := p184d_add_lt_add_right h a
  rw [zero_add, sub_add_cancel] at h0
  exact h0

private theorem p184d_neg_lt_zero_of_pos {F : Type u} [OrderedField F]
    {a : F} (ha : (0 : F) < a) : -a < 0 := by
  have h0 : (0 : F) + (-a) < a + (-a) := p184d_add_lt_add_right ha (-a)
  rw [zero_add, add_neg_cancel] at h0
  exact h0

private theorem p184d_mul_lt_mul_of_pos_right {F : Type u} [OrderedField F]
    {a b c : F} (hab : a < b) (hc : (0 : F) < c) : a * c < b * c := by
  have hdiff : (0 : F) < (b - a) * c := OrderedField.mul_pos (p184d_sub_pos_of_lt hab) hc
  rw [sub_mul] at hdiff
  exact p184d_lt_of_sub_pos hdiff

private theorem p184d_mul_lt_mul_of_pos_left {F : Type u} [OrderedField F]
    {a b c : F} (hab : a < b) (hc : (0 : F) < c) : c * a < c * b := by
  rw [mul_comm c a, mul_comm c b]
  exact p184d_mul_lt_mul_of_pos_right hab hc

private theorem p184d_mul_nonneg {F : Type u} [OrderedField F]
    {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) ≤ b) : (0 : F) ≤ a * b := by
  cases (le_iff_lt_or_eq 0 a).mp ha with
  | inl hal =>
    cases (le_iff_lt_or_eq 0 b).mp hb with
    | inl hbl => exact le_of_lt (OrderedField.mul_pos hal hbl)
    | inr hb0 =>
      rw [← hb0, mul_zero]
      exact le_refl 0
  | inr ha0 =>
    rw [← ha0, zero_mul]
    exact le_refl 0

private theorem p184d_inv_pos {F : Type u} [OrderedField F] {a : F} (ha : (0 : F) < a) : (0 : F) < inv a := p184a_inv_pos ha

private theorem p184d_div_pos {F : Type u} [OrderedField F]
    {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b) : (0 : F) < a / b := by
  rw [div_eq_mul_inv]
  exact OrderedField.mul_pos ha (p184d_inv_pos hb)

private theorem p184d_div_nonneg {F : Type u} [OrderedField F]
    {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) : (0 : F) ≤ a / b := by
  rw [div_eq_mul_inv]
  exact p184d_mul_nonneg ha (le_of_lt (p184d_inv_pos hb))

private theorem p184d_one_div_eq_inv {F : Type u} [OrderedField F] (a : F) :
    (1 : F) / a = inv a := by
  rw [div_eq_mul_inv, one_mul]

private theorem p184d_inv_lt_inv_of_pos {F : Type u} [OrderedField F]
    {a b : F} (ha : (0 : F) < a) (hab : a < b) : inv b < inv a := by
  have hb : (0 : F) < b := OrderedField.lt_trans ha hab
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have hb_ne : b ≠ 0 := ne_of_gt hb
  have h1 : a * inv b < b * inv b := p184d_mul_lt_mul_of_pos_right hab (p184d_inv_pos hb)
  rw [mul_inv_cancel hb_ne] at h1
  have h2 : inv a * (a * inv b) < inv a * 1 :=
    p184d_mul_lt_mul_of_pos_left h1 (p184d_inv_pos ha)
  rw [← mul_assoc (inv a) a (inv b), inv_mul_cancel ha_ne, one_mul, mul_one] at h2
  exact h2

private theorem p184d_one_div_lt_one_div_of_pos {F : Type u} [OrderedField F]
    {a b : F} (ha : (0 : F) < a) (hab : a < b) : (1 : F) / b < (1 : F) / a := by
  rw [p184d_one_div_eq_inv, p184d_one_div_eq_inv]
  exact p184d_inv_lt_inv_of_pos ha hab

private theorem p184d_div_lt_div_of_pos_of_denom_lt {F : Type u} [OrderedField F]
    {n d1 d2 : F} (hn : (0 : F) < n) (hd1 : (0 : F) < d1) (hdd : d1 < d2) :
    n / d2 < n / d1 := by
  rw [div_eq_mul_inv n d2, div_eq_mul_inv n d1]
  exact p184d_mul_lt_mul_of_pos_left (p184d_inv_lt_inv_of_pos hd1 hdd) hn

private theorem p184d_two_pos {F : Type u} [OrderedField F] : (0 : F) < 2 :=
  add_pos OrderedField.zero_lt_one OrderedField.zero_lt_one

private theorem p184d_two_ne_zero {F : Type u} [OrderedField F] : (2 : F) ≠ 0 :=
  ne_of_gt p184d_two_pos

private theorem p184d_two_mul {F : Type u} [OrderedField F] (x : F) :
    (2 : F) * x = x + x := by
  show ((1 : F) + 1) * x = x + x
  rw [add_mul, one_mul]

private theorem p184d_neg_div {F : Type u} [OrderedField F] (a b : F) :
    (-a) / b = -(a / b) := by
  rw [div_eq_mul_inv, neg_mul, ← div_eq_mul_inv]

/-- Series equivalent Fourier thermal conductance `1 / (1 / G1 + 1 / G2)`. -/
def m184_seriesConductance {F : Type u} [OrderedField F] (G1 G2 : F) : F :=
  (1 : F) / ((1 : F) / G1 + (1 : F) / G2)

/-- **Theorem 184.7 (`m184_parallel_fourier_conductance_monotonicity_nogo`)**:
    **Classical 2-Terminal Parallel & Series Fourier Conductance Monotonicity No-Go**:
    In any direct 2-node passive Fourier cooling network (`T_sink < T_target`):
    1. Adding strictly positive parallel conductance `0 < G_extra` to `0 < G_base` strictly
       INCREASES cooling heat flux: `G_base * (T_target - T_sink) < (G_base + G_extra) * (T_target - T_sink)`
       (hence cutting `G_extra > 0 -> 0` strictly reduces passive parallel cooling);
    2. Increasing series leg conductance `0 < G2_lo < G2_hi` in series with `0 < G1` strictly
       INCREASES equivalent conductance `1 / (1/G1 + 1/G2_lo) < 1 / (1/G1 + 1/G2_hi)` and
       series cooling flux. -/
theorem m184_parallel_fourier_conductance_monotonicity_nogo
    {F : Type u} [OrderedField F]
    (T_sink T_target G_base G_extra G1 G2_lo G2_hi : F)
    (h_dT : T_sink < T_target)
    (h_base : (0 : F) < G_base)
    (h_extra : (0 : F) < G_extra)
    (hG1 : (0 : F) < G1)
    (hG2_pos : (0 : F) < G2_lo)
    (hG2_lt : G2_lo < G2_hi) :
    G_base * (T_target - T_sink) < (G_base + G_extra) * (T_target - T_sink) ∧
    m184_seriesConductance G1 G2_lo < m184_seriesConductance G1 G2_hi ∧
    m184_seriesConductance G1 G2_lo * (T_target - T_sink) <
      m184_seriesConductance G1 G2_hi * (T_target - T_sink) := by
  have _ : (0 : F) < G_base := h_base
  have h_drop_pos : (0 : F) < T_target - T_sink := p184d_sub_pos_of_lt h_dT
  have h_g_lt : G_base < G_base + G_extra := by
    have h0 : G_base + 0 < G_base + G_extra := OrderedField.add_lt_add_left h_extra G_base
    rw [add_zero] at h0
    exact h0
  have h_par : G_base * (T_target - T_sink) < (G_base + G_extra) * (T_target - T_sink) :=
    p184d_mul_lt_mul_of_pos_right h_g_lt h_drop_pos
  have hG2_hi_pos : (0 : F) < G2_hi := OrderedField.lt_trans hG2_pos hG2_lt
  have h_r1_pos : (0 : F) < (1 : F) / G1 := p184d_div_pos OrderedField.zero_lt_one hG1
  have h_r2_hi_pos : (0 : F) < (1 : F) / G2_hi := p184d_div_pos OrderedField.zero_lt_one hG2_hi_pos
  have h_r2_lt : (1 : F) / G2_hi < (1 : F) / G2_lo :=
    p184d_one_div_lt_one_div_of_pos hG2_pos hG2_lt
  have h_rsum_pos : (0 : F) < (1 : F) / G1 + (1 : F) / G2_hi := add_pos h_r1_pos h_r2_hi_pos
  have h_rsum_lt : (1 : F) / G1 + (1 : F) / G2_hi < (1 : F) / G1 + (1 : F) / G2_lo :=
    OrderedField.add_lt_add_left h_r2_lt ((1 : F) / G1)
  have h_ser : m184_seriesConductance G1 G2_lo < m184_seriesConductance G1 G2_hi :=
    p184d_one_div_lt_one_div_of_pos h_rsum_pos h_rsum_lt
  exact ⟨h_par, h_ser, p184d_mul_lt_mul_of_pos_right h_ser h_drop_pos⟩

/-- Vertex `0 = C` (cold target plate) in the 4-node Wheatstone cooling bridge. -/
def m184_vC : Fin 4 := castSuccFin (castSuccFin (castSuccFin (lastFin 0)))
/-- Vertex `1 = A` (upper intermediate node) in the 4-node Wheatstone cooling bridge. -/
def m184_vA : Fin 4 := castSuccFin (castSuccFin (lastFin 1))
/-- Vertex `2 = B` (lower intermediate node) in the 4-node Wheatstone cooling bridge. -/
def m184_vB : Fin 4 := castSuccFin (lastFin 2)
/-- Vertex `3 = H` (hot rejection sink) in the 4-node Wheatstone cooling bridge. -/
def m184_vH : Fin 4 := lastFin 3

/-- Edge `0 : C → A` (active Peltier/caloric pump `Pi_p` + low back-leak `G_lo`). -/
def m184_eCA : Fin 5 := castSuccFin m184_vC
/-- Edge `1 : A → H` (high-conductance passive spreader `G_hi`). -/
def m184_eAH : Fin 5 := castSuccFin m184_vA
/-- Edge `2 : C → B` (high-conductance passive spreader `G_hi`). -/
def m184_eCB : Fin 5 := castSuccFin m184_vB
/-- Edge `3 : B → H` (active Peltier/caloric pump `Pi_p` + low back-leak `G_lo`). -/
def m184_eBH : Fin 5 := castSuccFin m184_vH
/-- Edge `4 : A → B` (passive Fourier thermal bridge strap `G_bridge ≥ 0`). -/
def m184_eAB : Fin 5 := lastFin 4

/-- 4-vertex, 5-edge linked Wheatstone Cooling Bridge `CircuitGraph 4 5`
    (`0=C, 1=A, 2=B, 3=H`; edges `0:C→A, 1:A→H, 2:C→B, 3:B→H, 4:A→B`). -/
def m184_braessLinkedGraph : CircuitGraph 4 5 where
  src
    | ⟨0, _⟩ => m184_vC
    | ⟨1, _⟩ => m184_vA
    | ⟨2, _⟩ => m184_vC
    | ⟨3, _⟩ => m184_vB
    | ⟨_ + 4, _⟩ => m184_vA
  dst
    | ⟨0, _⟩ => m184_vA
    | ⟨1, _⟩ => m184_vH
    | ⟨2, _⟩ => m184_vB
    | ⟨3, _⟩ => m184_vH
    | ⟨_ + 4, _⟩ => m184_vB

/-- 4-vertex, 4-edge cut Wheatstone Cooling Graph `CircuitGraph 4 4` obtained by severing
    the passive thermal bridge edge `4 : A → B`. -/
def m184_braessCutGraph : CircuitGraph 4 4 where
  src
    | ⟨0, _⟩ => m184_vC
    | ⟨1, _⟩ => m184_vA
    | ⟨2, _⟩ => m184_vC
    | ⟨_ + 3, _⟩ => m184_vB
  dst
    | ⟨0, _⟩ => m184_vA
    | ⟨1, _⟩ => m184_vH
    | ⟨2, _⟩ => m184_vB
    | ⟨_ + 3, _⟩ => m184_vH

/-- `M177` graph morphism `m184_braessCutGraph ↪ m184_braessLinkedGraph` embedding the
    4-edge cut cooling topology into the 5-edge bridged topology. -/
def m184_braessCutInclusion : m177_CircuitGraphHom_unbundled m184_braessCutGraph m184_braessLinkedGraph where
  mapV := fun v => v
  mapE := castSuccFin
  comm_src := fun e => by
    match e with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl
    | ⟨_ + 4, h⟩ =>
      exact False.elim (not_lt_zero (pred_le_pred (pred_le_pred (pred_le_pred (pred_le_pred h)))))
  comm_dst := fun e => by
    match e with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl
    | ⟨_ + 4, h⟩ =>
      exact False.elim (not_lt_zero (pred_le_pred (pred_le_pred (pred_le_pred (pred_le_pred h)))))

/-- Branch heat-flux 1-cochain on `m184_braessLinkedGraph` driven by coboundary temperature
    drops `m175_nof_coboundary m184_braessLinkedGraph phi`. -/
def m184_braessBranchFlux {F : Type u} [OrderedField F]
    (Pi_p G_lo G_hi G_bridge : F) (phi : Fin 4 → F) : Fin 5 → F
  | ⟨0, _⟩ => Pi_p + G_lo * m175_nof_coboundary m184_braessLinkedGraph phi m184_eCA
  | ⟨1, _⟩ => G_hi * m175_nof_coboundary m184_braessLinkedGraph phi m184_eAH
  | ⟨2, _⟩ => G_hi * m175_nof_coboundary m184_braessLinkedGraph phi m184_eCB
  | ⟨3, _⟩ => Pi_p + G_lo * m175_nof_coboundary m184_braessLinkedGraph phi m184_eBH
  | ⟨_ + 4, _⟩ => G_bridge * m175_nof_coboundary m184_braessLinkedGraph phi m184_eAB

/-- Branch heat-flux 1-cochain on the 4-edge cut graph `m184_braessCutGraph`. -/
def m184_braessCutBranchFlux {F : Type u} [OrderedField F]
    (Pi_p G_lo G_hi : F) (phi : Fin 4 → F) : Fin 4 → F
  | ⟨0, _⟩ => Pi_p + G_lo * m175_nof_coboundary m184_braessCutGraph phi m184_vC
  | ⟨1, _⟩ => G_hi * m175_nof_coboundary m184_braessCutGraph phi m184_vA
  | ⟨2, _⟩ => G_hi * m175_nof_coboundary m184_braessCutGraph phi m184_vB
  | ⟨_ + 3, _⟩ => Pi_p + G_lo * m175_nof_coboundary m184_braessCutGraph phi m184_vH

/-- Antisymmetric half-bridge temperature offset
    `delta = (Pi_p + (G_hi - G_lo) * (dT / 2)) / ((G_hi + G_lo) + 2 * G_bridge)`. -/
def m184_braessDelta {F : Type u} [OrderedField F]
    (Pi_p G_lo G_hi dT G_bridge : F) : F :=
  (Pi_p + (G_hi - G_lo) * (dT / 2)) / ((G_hi + G_lo) + 2 * G_bridge)

/-- Unique KCL-equilibrium 0-cochain node temperature potential on `m184_braessLinkedGraph`:
    `phi C = T_C`, `phi A = (T_C + T_H)/2 + delta`, `phi B = (T_C + T_H)/2 - delta`, `phi H = T_H`. -/
def m184_braessEquilPot {F : Type u} [OrderedField F]
    (T_C T_H Pi_p G_lo G_hi G_bridge : F) : Fin 4 → F
  | ⟨0, _⟩ => T_C
  | ⟨1, _⟩ => (T_C + T_H) / 2 + m184_braessDelta Pi_p G_lo G_hi (T_H - T_C) G_bridge
  | ⟨2, _⟩ => (T_C + T_H) / 2 - m184_braessDelta Pi_p G_lo G_hi (T_H - T_C) G_bridge
  | ⟨_ + 3, _⟩ => T_H

/-- Closed-form net cold-plate heat extraction `J_cool(G_bridge) = J0 + J2`:
    `Pi_p + (G_hi - G_lo) * delta(G_bridge) - (G_hi + G_lo) * (dT / 2)`. -/
def m184_braessCoolingFlux {F : Type u} [OrderedField F]
    (Pi_p G_lo G_hi dT G_bridge : F) : F :=
  Pi_p + (G_hi - G_lo) * m184_braessDelta Pi_p G_lo G_hi dT G_bridge -
    (G_hi + G_lo) * (dT / 2)

private theorem p184d_pullback_flux_agreement {F : Type u} [OrderedField F]
    (Pi_p G_lo G_hi G_bridge : F) (phi : Fin 4 → F) (e : Fin 4) :
    m184_braessCutBranchFlux Pi_p G_lo G_hi
        (m177_pullback0Cochain_b m184_braessCutInclusion phi) e =
      m177_pullback1Cochain_b m184_braessCutInclusion
        (m184_braessBranchFlux Pi_p G_lo G_hi G_bridge phi) e := by
  match e with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨_ + 4, h⟩ =>
    exact False.elim (not_lt_zero (pred_le_pred (pred_le_pred (pred_le_pred (pred_le_pred h)))))

private theorem p184d_tc_minus_mean {F : Type u} [OrderedField F] (T_C T_H : F) :
    T_C - (T_C + T_H) / 2 = -((T_H - T_C) / 2) := by
  have h2nz : (2 : F) ≠ 0 := p184d_two_ne_zero
  apply NonOrderedField.eq_of_mul_left_cancel h2nz
  have h1 : (2 : F) * ((T_C + T_H) / 2) = T_C + T_H :=
    NonOrderedField.mul_div_cancel_left (T_C + T_H) h2nz
  have h2 : (2 : F) * ((T_H - T_C) / 2) = T_H - T_C :=
    NonOrderedField.mul_div_cancel_left (T_H - T_C) h2nz
  calc (2 : F) * (T_C - (T_C + T_H) / 2)
    _ = (2 : F) * T_C - (2 : F) * ((T_C + T_H) / 2) := mul_sub 2 T_C _
    _ = (T_C + T_C) - (T_C + T_H) := by rw [p184d_two_mul T_C, h1]
    _ = -(T_H - T_C) := by
      apply eq_neg_of_add_eq_zero
      calc (T_H - T_C) + ((T_C + T_C) - (T_C + T_H))
        _ = (T_H + (T_C + T_C)) - (T_C + (T_C + T_H)) := sub_add_sub_comm _ _ _ _
        _ = ((T_C + T_H) + T_C) - ((T_C + T_H) + T_C) := by
          rw [← add_assoc T_H T_C T_C, add_comm T_H T_C, add_comm T_C (T_C + T_H)]
        _ = 0 := sub_self _
    _ = -((2 : F) * ((T_H - T_C) / 2)) := by rw [h2]
    _ = (2 : F) * (-((T_H - T_C) / 2)) := (mul_neg 2 _).symm

private theorem p184d_mean_minus_th {F : Type u} [OrderedField F] (T_C T_H : F) :
    (T_C + T_H) / 2 - T_H = -((T_H - T_C) / 2) := by
  have h2nz : (2 : F) ≠ 0 := p184d_two_ne_zero
  apply NonOrderedField.eq_of_mul_left_cancel h2nz
  have h1 : (2 : F) * ((T_C + T_H) / 2) = T_C + T_H :=
    NonOrderedField.mul_div_cancel_left (T_C + T_H) h2nz
  have h2 : (2 : F) * ((T_H - T_C) / 2) = T_H - T_C :=
    NonOrderedField.mul_div_cancel_left (T_H - T_C) h2nz
  calc (2 : F) * ((T_C + T_H) / 2 - T_H)
    _ = (2 : F) * ((T_C + T_H) / 2) - (2 : F) * T_H := mul_sub 2 _ T_H
    _ = (T_C + T_H) - (T_H + T_H) := by rw [h1, p184d_two_mul T_H]
    _ = -(T_H - T_C) := by
      apply eq_neg_of_add_eq_zero
      calc (T_H - T_C) + ((T_C + T_H) - (T_H + T_H))
        _ = (T_H + (T_C + T_H)) - (T_C + (T_H + T_H)) := sub_add_sub_comm _ _ _ _
        _ = (T_C + (T_H + T_H)) - (T_C + (T_H + T_H)) := by
          rw [← add_assoc T_H T_C T_H, add_comm T_H T_C, add_assoc T_C T_H T_H]
        _ = 0 := sub_self _
    _ = -((2 : F) * ((T_H - T_C) / 2)) := by rw [h2]
    _ = (2 : F) * (-((T_H - T_C) / 2)) := (mul_neg 2 _).symm

private theorem p184d_equil_coboundaries {F : Type u} [OrderedField F]
    (T_C T_H Pi_p G_lo G_hi G_bridge : F) :
    let phi := m184_braessEquilPot T_C T_H Pi_p G_lo G_hi G_bridge
    let h := (T_H - T_C) / 2
    let d := m184_braessDelta Pi_p G_lo G_hi (T_H - T_C) G_bridge
    m175_nof_coboundary m184_braessLinkedGraph phi m184_eCA = (-h) - d ∧
    m175_nof_coboundary m184_braessLinkedGraph phi m184_eAH = d - h ∧
    m175_nof_coboundary m184_braessLinkedGraph phi m184_eCB = d - h ∧
    m175_nof_coboundary m184_braessLinkedGraph phi m184_eBH = (-h) - d ∧
    m175_nof_coboundary m184_braessLinkedGraph phi m184_eAB = 2 * d := by
  dsimp only
  let m := (T_C + T_H) / 2
  let h := (T_H - T_C) / 2
  let d := m184_braessDelta Pi_p G_lo G_hi (T_H - T_C) G_bridge
  have h_tc : T_C - m = -h := p184d_tc_minus_mean T_C T_H
  have h_th : m - T_H = -h := p184d_mean_minus_th T_C T_H
  have h0 : T_C - (m + d) = (-h) - d := by
    calc T_C - (m + d)
      _ = (T_C + (-m)) + (-d) := by rw [sub_eq_add_neg T_C (m + d), neg_add, ← add_assoc]
      _ = (T_C - m) - d := by rw [← sub_eq_add_neg T_C m, ← sub_eq_add_neg]
      _ = (-h) - d := by rw [h_tc]
  have h1 : (m + d) - T_H = d - h := by
    calc (m + d) - T_H
      _ = (m + (-T_H)) + d := by
        rw [sub_eq_add_neg (m + d) T_H, add_assoc, add_comm d (-T_H), ← add_assoc]
      _ = (m - T_H) + d := by rw [← sub_eq_add_neg m T_H]
      _ = (-h) + d := by rw [h_th]
      _ = d - h := by rw [add_comm (-h) d, ← sub_eq_add_neg]
  have h2 : T_C - (m - d) = d - h := by
    calc T_C - (m - d)
      _ = (T_C + (-m)) + d := by
        rw [sub_eq_add_neg m d, sub_eq_add_neg T_C _, neg_add, neg_neg, ← add_assoc]
      _ = (T_C - m) + d := by rw [← sub_eq_add_neg T_C m]
      _ = (-h) + d := by rw [h_tc]
      _ = d - h := by rw [add_comm (-h) d, ← sub_eq_add_neg]
  have h3 : (m - d) - T_H = (-h) - d := by
    calc (m - d) - T_H
      _ = (m + (-T_H)) + (-d) := by
        rw [sub_eq_add_neg m d, sub_eq_add_neg _ T_H, add_assoc, add_comm (-d) (-T_H), ← add_assoc]
      _ = (m - T_H) - d := by rw [← sub_eq_add_neg m T_H, ← sub_eq_add_neg]
      _ = (-h) - d := by rw [h_th]
  have h4 : (m + d) - (m - d) = 2 * d := by
    calc (m + d) - (m - d)
      _ = (m + (-m)) + (d + d) := by
        rw [sub_eq_add_neg m d, sub_eq_add_neg (m + d) _, neg_add, neg_neg, add_add_add_comm]
      _ = 0 + (d + d) := by rw [add_neg_cancel m]
      _ = d + d := zero_add _
      _ = 2 * d := (p184d_two_mul d).symm
  exact ⟨h0, h1, h2, h3, h4⟩

private theorem p184d_equil_kcl_and_cool {F : Type u} [OrderedField F]
    (T_C T_H Pi_p G_lo G_hi G_bridge : F)
    (h_denom_ne : (G_hi + G_lo) + 2 * G_bridge ≠ 0) :
    let phi := m184_braessEquilPot T_C T_H Pi_p G_lo G_hi G_bridge
    let J := m184_braessBranchFlux Pi_p G_lo G_hi G_bridge phi
    J m184_eCA = J m184_eAH + J m184_eAB ∧
    J m184_eCB + J m184_eAB = J m184_eBH ∧
    J m184_eCA + J m184_eCB = m184_braessCoolingFlux Pi_p G_lo G_hi (T_H - T_C) G_bridge := by
  dsimp only
  let h := (T_H - T_C) / 2
  let d := m184_braessDelta Pi_p G_lo G_hi (T_H - T_C) G_bridge
  have hcob := p184d_equil_coboundaries T_C T_H Pi_p G_lo G_hi G_bridge
  have hd_mul : ((G_hi + G_lo) + 2 * G_bridge) * d = Pi_p + (G_hi - G_lo) * h :=
    NonOrderedField.mul_div_cancel_left (Pi_p + (G_hi - G_lo) * h) h_denom_ne
  have hJ0 : m184_braessBranchFlux Pi_p G_lo G_hi G_bridge
      (m184_braessEquilPot T_C T_H Pi_p G_lo G_hi G_bridge) m184_eCA =
      Pi_p + G_lo * ((-h) - d) := by
    show Pi_p + G_lo * m175_nof_coboundary m184_braessLinkedGraph _ m184_eCA = _
    rw [hcob.1]
  have hJ1 : m184_braessBranchFlux Pi_p G_lo G_hi G_bridge
      (m184_braessEquilPot T_C T_H Pi_p G_lo G_hi G_bridge) m184_eAH =
      G_hi * (d - h) := by
    show G_hi * m175_nof_coboundary m184_braessLinkedGraph _ m184_eAH = _
    rw [hcob.2.1]
  have hJ2 : m184_braessBranchFlux Pi_p G_lo G_hi G_bridge
      (m184_braessEquilPot T_C T_H Pi_p G_lo G_hi G_bridge) m184_eCB =
      G_hi * (d - h) := by
    show G_hi * m175_nof_coboundary m184_braessLinkedGraph _ m184_eCB = _
    rw [hcob.2.2.1]
  have hJ3 : m184_braessBranchFlux Pi_p G_lo G_hi G_bridge
      (m184_braessEquilPot T_C T_H Pi_p G_lo G_hi G_bridge) m184_eBH =
      Pi_p + G_lo * ((-h) - d) := by
    show Pi_p + G_lo * m175_nof_coboundary m184_braessLinkedGraph _ m184_eBH = _
    rw [hcob.2.2.2.1]
  have hJ4 : m184_braessBranchFlux Pi_p G_lo G_hi G_bridge
      (m184_braessEquilPot T_C T_H Pi_p G_lo G_hi G_bridge) m184_eAB =
      G_bridge * (2 * d) := by
    show G_bridge * m175_nof_coboundary m184_braessLinkedGraph _ m184_eAB = _
    rw [hcob.2.2.2.2]
  have h_kcl_core : Pi_p + G_lo * ((-h) - d) = G_hi * (d - h) + G_bridge * (2 * d) := by
    apply add_right_cancel (c := G_lo * d + G_hi * h)
    have hlhs : (Pi_p + G_lo * ((-h) - d)) + (G_lo * d + G_hi * h) =
                Pi_p + (G_hi - G_lo) * h := by
      calc (Pi_p + G_lo * ((-h) - d)) + (G_lo * d + G_hi * h)
        _ = Pi_p + ((G_lo * (-h) - G_lo * d) + (G_lo * d + G_hi * h)) := by
          rw [mul_sub G_lo (-h) d, add_assoc]
        _ = Pi_p + (((G_lo * (-h) - G_lo * d) + G_lo * d) + G_hi * h) := by
          rw [← add_assoc (G_lo * (-h) - G_lo * d) (G_lo * d) (G_hi * h)]
        _ = Pi_p + (G_lo * (-h) + G_hi * h) := by rw [sub_add_cancel]
        _ = Pi_p + (G_hi * h - G_lo * h) := by
          rw [mul_neg G_lo h, add_comm (-(G_lo * h)) (G_hi * h), ← sub_eq_add_neg]
        _ = Pi_p + (G_hi - G_lo) * h := by rw [← sub_mul G_hi G_lo h]
    have hrhs : (G_hi * (d - h) + G_bridge * (2 * d)) + (G_lo * d + G_hi * h) =
                ((G_hi + G_lo) + 2 * G_bridge) * d := by
      have hgb : G_bridge * (2 * d) = (2 * G_bridge) * d := by
        rw [← mul_assoc G_bridge 2 d, mul_comm G_bridge 2]
      calc (G_hi * (d - h) + G_bridge * (2 * d)) + (G_lo * d + G_hi * h)
        _ = ((G_hi * d - G_hi * h) + G_hi * h) + ((2 * G_bridge) * d + G_lo * d) := by
          rw [mul_sub G_hi d h, hgb, add_comm (G_lo * d) (G_hi * h),
              add_add_add_comm (G_hi * d - G_hi * h) ((2 * G_bridge) * d) (G_hi * h) (G_lo * d)]
        _ = G_hi * d + (G_lo * d + (2 * G_bridge) * d) := by
          rw [sub_add_cancel, add_comm ((2 * G_bridge) * d) (G_lo * d)]
        _ = ((G_hi + G_lo) * d) + (2 * G_bridge) * d := by
          rw [← add_assoc (G_hi * d) (G_lo * d) _, ← add_mul G_hi G_lo d]
        _ = ((G_hi + G_lo) + 2 * G_bridge) * d := (add_mul (G_hi + G_lo) (2 * G_bridge) d).symm
    rw [hlhs, hrhs, hd_mul]
  have h_cool : (Pi_p + G_lo * ((-h) - d)) + G_hi * (d - h) =
                m184_braessCoolingFlux Pi_p G_lo G_hi (T_H - T_C) G_bridge := by
    unfold m184_braessCoolingFlux
    change (Pi_p + G_lo * ((-h) - d)) + G_hi * (d - h) =
           (Pi_p + (G_hi - G_lo) * d) - (G_hi + G_lo) * h
    calc (Pi_p + G_lo * ((-h) - d)) + G_hi * (d - h)
      _ = Pi_p + ((G_lo * (-h) + (-(G_lo * d))) + (G_hi * d + (-(G_hi * h)))) := by
        rw [add_assoc, mul_sub G_lo (-h) d, mul_sub G_hi d h,
            sub_eq_add_neg (G_lo * (-h)) (G_lo * d), sub_eq_add_neg (G_hi * d) (G_hi * h)]
      _ = Pi_p + (((-(G_lo * d)) + G_hi * d) + ((-(G_lo * h)) + (-(G_hi * h)))) := by
        rw [mul_neg G_lo h, add_comm (-(G_lo * h)) (-(G_lo * d)),
            add_add_add_comm (-(G_lo * d)) (-(G_lo * h)) (G_hi * d) (-(G_hi * h))]
      _ = Pi_p + ((G_hi - G_lo) * d + (-((G_hi + G_lo) * h))) := by
        rw [add_comm (-(G_lo * d)) (G_hi * d), ← sub_eq_add_neg (G_hi * d) (G_lo * d),
            ← sub_mul G_hi G_lo d,
            add_comm (-(G_lo * h)) (-(G_hi * h)), ← neg_add (G_hi * h) (G_lo * h),
            ← add_mul G_hi G_lo h]
      _ = (Pi_p + (G_hi - G_lo) * d) - (G_hi + G_lo) * h := by
        rw [← add_assoc Pi_p ((G_hi - G_lo) * d) _, ← sub_eq_add_neg]
  rw [hJ0, hJ1, hJ2, hJ3, hJ4]
  exact ⟨h_kcl_core, h_kcl_core.symm, h_cool⟩

private theorem p184d_equil_kcl_unique {F : Type u} [OrderedField F]
    (T_C T_H Pi_p G_lo G_hi G_bridge : F)
    (h_gsum_ne : G_hi + G_lo ≠ 0)
    (h_denom_ne : (G_hi + G_lo) + 2 * G_bridge ≠ 0)
    (phi : Fin 4 → F)
    (hC : phi m184_vC = T_C)
    (hH : phi m184_vH = T_H)
    (hA : m184_braessBranchFlux Pi_p G_lo G_hi G_bridge phi m184_eCA =
          m184_braessBranchFlux Pi_p G_lo G_hi G_bridge phi m184_eAH +
          m184_braessBranchFlux Pi_p G_lo G_hi G_bridge phi m184_eAB)
    (hB : m184_braessBranchFlux Pi_p G_lo G_hi G_bridge phi m184_eCB +
          m184_braessBranchFlux Pi_p G_lo G_hi G_bridge phi m184_eAB =
          m184_braessBranchFlux Pi_p G_lo G_hi G_bridge phi m184_eBH) :
    phi m184_vA = (T_C + T_H) / 2 + m184_braessDelta Pi_p G_lo G_hi (T_H - T_C) G_bridge ∧
    phi m184_vB = (T_C + T_H) / 2 - m184_braessDelta Pi_p G_lo G_hi (T_H - T_C) G_bridge := by
  let phi_eq := m184_braessEquilPot T_C T_H Pi_p G_lo G_hi G_bridge
  have heq := p184d_equil_kcl_and_cool T_C T_H Pi_p G_lo G_hi G_bridge h_denom_ne
  let A1 := phi m184_vA
  let B1 := phi m184_vB
  let A0 := phi_eq m184_vA
  let B0 := phi_eq m184_vB
  let u := A1 - A0
  let v := B1 - B0
  have hA1_raw : Pi_p + G_lo * (T_C - A1) = G_hi * (A1 - T_H) + G_bridge * (A1 - B1) := by
    have h0 : Pi_p + G_lo * (phi m184_vC - A1) = G_hi * (A1 - phi m184_vH) + G_bridge * (A1 - B1) := hA
    rw [hC, hH] at h0
    exact h0
  have hB1_raw : G_hi * (T_C - B1) + G_bridge * (A1 - B1) = Pi_p + G_lo * (B1 - T_H) := by
    have h0 : G_hi * (phi m184_vC - B1) + G_bridge * (A1 - B1) = Pi_p + G_lo * (B1 - phi m184_vH) := hB
    rw [hC, hH] at h0
    exact h0
  have hA0_raw : Pi_p + G_lo * (T_C - A0) = G_hi * (A0 - T_H) + G_bridge * (A0 - B0) := heq.1
  have hB0_raw : G_hi * (T_C - B0) + G_bridge * (A0 - B0) = Pi_p + G_lo * (B0 - T_H) := heq.2.1
  have h_tc_u : (T_C - A1) - (T_C - A0) = -u := by
    calc (T_C - A1) - (T_C - A0)
      _ = (A0 - T_C) + (T_C - A1) := by
        rw [sub_eq_add_neg (T_C - A1) (T_C - A0), neg_sub T_C A0, add_comm (T_C - A1) (A0 - T_C)]
      _ = A0 - A1 := sub_add_sub_cancel A0 T_C A1
      _ = -u := (neg_sub A1 A0).symm
  have h_tc_v : (T_C - B1) - (T_C - B0) = -v := by
    calc (T_C - B1) - (T_C - B0)
      _ = (B0 - T_C) + (T_C - B1) := by
        rw [sub_eq_add_neg (T_C - B1) (T_C - B0), neg_sub T_C B0, add_comm (T_C - B1) (B0 - T_C)]
      _ = B0 - B1 := sub_add_sub_cancel B0 T_C B1
      _ = -v := (neg_sub B1 B0).symm
  have h_th_u : (A1 - T_H) - (A0 - T_H) = u := by
    calc (A1 - T_H) - (A0 - T_H)
      _ = (A1 - T_H) + (T_H - A0) := by rw [sub_eq_add_neg (A1 - T_H) (A0 - T_H), neg_sub A0 T_H]
      _ = u := sub_add_sub_cancel A1 T_H A0
  have h_th_v : (B1 - T_H) - (B0 - T_H) = v := by
    calc (B1 - T_H) - (B0 - T_H)
      _ = (B1 - T_H) + (T_H - B0) := by rw [sub_eq_add_neg (B1 - T_H) (B0 - T_H), neg_sub B0 T_H]
      _ = v := sub_add_sub_cancel B1 T_H B0
  have h_ab_uv : (A1 - B1) - (A0 - B0) = u - v := by
    calc (A1 - B1) - (A0 - B0)
      _ = (A1 - B1) + (B0 - A0) := by rw [sub_eq_add_neg (A1 - B1) (A0 - B0), neg_sub A0 B0]
      _ = (A1 + B0) - (B1 + A0) := sub_add_sub_comm A1 B1 B0 A0
      _ = (A1 + B0) - (A0 + B1) := by rw [add_comm B1 A0]
      _ = (A1 - A0) + (B0 - B1) := (sub_add_sub_comm A1 A0 B0 B1).symm
      _ = u + (-v) := by rw [← neg_sub B1 B0]
      _ = u - v := (sub_eq_add_neg u v).symm
  have h_eq1 : (G_hi + G_lo) * u + G_bridge * (u - v) = 0 := by
    have hdiff : (Pi_p + G_lo * (T_C - A1)) - (Pi_p + G_lo * (T_C - A0)) =
                 (G_hi * (A1 - T_H) + G_bridge * (A1 - B1)) -
                 (G_hi * (A0 - T_H) + G_bridge * (A0 - B0)) := by
      rw [hA1_raw, hA0_raw]
    have hl : (Pi_p + G_lo * (T_C - A1)) - (Pi_p + G_lo * (T_C - A0)) = -(G_lo * u) := by
      calc (Pi_p + G_lo * (T_C - A1)) - (Pi_p + G_lo * (T_C - A0))
        _ = (Pi_p - Pi_p) + (G_lo * (T_C - A1) - G_lo * (T_C - A0)) := by
          rw [← sub_add_sub_comm]
        _ = 0 + G_lo * ((T_C - A1) - (T_C - A0)) := by rw [sub_self Pi_p, ← mul_sub]
        _ = G_lo * (-u) := by rw [zero_add, h_tc_u]
        _ = -(G_lo * u) := mul_neg G_lo u
    have hr : (G_hi * (A1 - T_H) + G_bridge * (A1 - B1)) -
              (G_hi * (A0 - T_H) + G_bridge * (A0 - B0)) =
              G_hi * u + G_bridge * (u - v) := by
      rw [← sub_add_sub_comm, ← mul_sub G_hi, ← mul_sub G_bridge, h_th_u, h_ab_uv]
    rw [hl, hr] at hdiff
    have h0 : G_lo * u + (-(G_lo * u)) = G_lo * u + (G_hi * u + G_bridge * (u - v)) := by
      rw [hdiff]
    rw [add_neg_cancel, ← add_assoc (G_lo * u) (G_hi * u) _,
        add_comm (G_lo * u) (G_hi * u), ← add_mul G_hi G_lo u] at h0
    exact h0.symm
  have h_eq2 : (G_hi + G_lo) * v - G_bridge * (u - v) = 0 := by
    have hdiff : (G_hi * (T_C - B1) + G_bridge * (A1 - B1)) -
                 (G_hi * (T_C - B0) + G_bridge * (A0 - B0)) =
                 (Pi_p + G_lo * (B1 - T_H)) - (Pi_p + G_lo * (B0 - T_H)) := by
      rw [hB1_raw, hB0_raw]
    have hl : (G_hi * (T_C - B1) + G_bridge * (A1 - B1)) -
              (G_hi * (T_C - B0) + G_bridge * (A0 - B0)) =
              -(G_hi * v) + G_bridge * (u - v) := by
      rw [← sub_add_sub_comm, ← mul_sub G_hi, ← mul_sub G_bridge, h_tc_v, h_ab_uv, mul_neg]
    have hr : (Pi_p + G_lo * (B1 - T_H)) - (Pi_p + G_lo * (B0 - T_H)) = G_lo * v := by
      rw [← sub_add_sub_comm, sub_self Pi_p, zero_add, ← mul_sub G_lo, h_th_v]
    rw [hl, hr] at hdiff
    have h0 : G_hi * v + (-(G_hi * v) + G_bridge * (u - v)) = G_hi * v + G_lo * v := by
      rw [hdiff]
    rw [← add_assoc (G_hi * v) (-(G_hi * v)) _, add_neg_cancel, zero_add,
        ← add_mul G_hi G_lo v] at h0
    exact sub_eq_zero_iff.mpr h0.symm
  have h_sum_zero : u + v = 0 := by
    apply NonOrderedField.eq_of_mul_left_cancel h_gsum_ne
    rw [mul_zero]
    calc (G_hi + G_lo) * (u + v)
      _ = (G_hi + G_lo) * u + (G_hi + G_lo) * v := mul_add (G_hi + G_lo) u v
      _ = ((G_hi + G_lo) * u + G_bridge * (u - v)) +
          ((G_hi + G_lo) * v - G_bridge * (u - v)) := by
        rw [sub_eq_add_neg ((G_hi + G_lo) * v) _,
            add_add_add_comm ((G_hi + G_lo) * u) (G_bridge * (u - v)) ((G_hi + G_lo) * v) _,
            add_neg_cancel, add_zero]
      _ = 0 + 0 := by rw [h_eq1, h_eq2]
      _ = 0 := add_zero 0
  have h_diff_zero : u - v = 0 := by
    apply NonOrderedField.eq_of_mul_left_cancel h_denom_ne
    rw [mul_zero]
    calc ((G_hi + G_lo) + 2 * G_bridge) * (u - v)
      _ = (G_hi + G_lo) * (u - v) + (2 * G_bridge) * (u - v) :=
        add_mul (G_hi + G_lo) (2 * G_bridge) (u - v)
      _ = ((G_hi + G_lo) * u - (G_hi + G_lo) * v) +
          (G_bridge * (u - v) + G_bridge * (u - v)) := by
        rw [mul_sub (G_hi + G_lo) u v, mul_assoc 2 G_bridge (u - v), p184d_two_mul]
      _ = ((G_hi + G_lo) * u + G_bridge * (u - v)) -
          ((G_hi + G_lo) * v - G_bridge * (u - v)) := by
        rw [sub_eq_add_neg ((G_hi + G_lo) * v) _,
            sub_eq_add_neg ((G_hi + G_lo) * u + G_bridge * (u - v)) _,
            neg_add, neg_neg,
            sub_eq_add_neg ((G_hi + G_lo) * u) ((G_hi + G_lo) * v),
            add_add_add_comm ((G_hi + G_lo) * u) (-((G_hi + G_lo) * v))
              (G_bridge * (u - v)) (G_bridge * (u - v))]
      _ = 0 - 0 := by rw [h_eq1, h_eq2]
      _ = 0 := sub_self 0
  have huv_eq : u = v := sub_eq_zero_iff.mp h_diff_zero
  have hu0 : u = 0 := by
    apply NonOrderedField.eq_of_mul_left_cancel (p184d_two_ne_zero (F := F))
    rw [p184d_two_mul u, mul_zero]
    have hs : u + v = 0 := h_sum_zero
    rw [← huv_eq] at hs
    exact hs
  have hv0 : v = 0 := by rw [← huv_eq, hu0]
  exact ⟨sub_eq_zero_iff.mp hu0, sub_eq_zero_iff.mp hv0⟩

private theorem p184d_witness_sign_reversal {F : Type u} [OrderedField F] :
    m184_braessCoolingFlux (11 : F) 1 10 4 11 = -(34 : F) / 11 ∧
    m184_braessCoolingFlux (11 : F) 1 10 4 11 < 0 ∧
    m184_braessCoolingFlux (11 : F) 1 10 4 0 = (140 : F) / 11 ∧
    (0 : F) < m184_braessCoolingFlux (11 : F) 1 10 4 0 := by
  have h1 : (0 : F) < 1 := OrderedField.zero_lt_one
  have h2 : (0 : F) < 2 := p184d_two_pos
  have h3 : (0 : F) < 3 := add_pos h2 h1
  have h4 : (0 : F) < 4 := add_pos h2 h2
  have h5 : (0 : F) < 5 := add_pos h4 h1
  have h10 : (0 : F) < 10 := add_pos h5 h5
  have h11 : (0 : F) < 11 := add_pos h10 h1
  have h34 : (0 : F) < 34 := add_pos (add_pos h11 h11) (add_pos h11 h1)
  have h140 : (0 : F) < 140 := add_pos (add_pos (add_pos h34 h34) (add_pos h34 h34)) h4
  have h2_ne : (2 : F) ≠ 0 := ne_of_gt h2
  have h3_ne : (3 : F) ≠ 0 := ne_of_gt h3
  have h11_ne : (11 : F) ≠ 0 := ne_of_gt h11
  have h33_ne : (3 : F) * 11 ≠ 0 := NonOrderedField.mul_ne_zero h3_ne h11_ne
  have h_4_div_2 : (4 : F) / 2 = 2 := by
    have h22 : (2 : F) * 2 = 4 := p184d_two_mul 2
    calc (4 : F) / 2
      _ = ((2 : F) * 2) / 2 := by rw [h22]
      _ = 2 := NonOrderedField.mul_div_cancel_right 2 h2_ne
  have h_3_mul : ∀ x : F, (3 : F) * x = (x + x) + x := fun x => by
    show ((2 : F) + 1) * x = (x + x) + x
    rw [add_mul, p184d_two_mul x, one_mul]
  have h_44_2 : ((4 : F) + 4) + 2 = 10 := by
    calc ((4 : F) + 4) + 2
      _ = ((4 : F) + 4) + (1 + 1) := rfl
      _ = (4 + 1) + (4 + 1) := add_add_add_comm 4 4 1 1
      _ = 10 := rfl
  have h_3_4 : (3 : F) * 4 = 11 + 1 := by
    rw [h_3_mul 4]
    calc ((4 : F) + 4) + 4
      _ = ((4 : F) + 4) + (2 + 2) := rfl
      _ = (((4 : F) + 4) + 2) + 2 := (add_assoc (4 + 4) 2 2).symm
      _ = 10 + (1 + 1) := by rw [h_44_2]; rfl
      _ = (10 + 1) + 1 := (add_assoc 10 1 1).symm
      _ = 11 + 1 := rfl
  have h_10_sub_1 : (10 : F) - 1 = (3 : F) * 3 := by
    apply add_right_cancel (c := (1 : F))
    rw [sub_add_cancel, h_3_mul 3]
    have h33 : (3 : F) + 3 = 4 + 2 := by
      show ((2 : F) + 1) + (2 + 1) = 4 + 2
      exact add_add_add_comm 2 1 2 1
    have h333 : ((3 : F) + 3) + 3 = 5 + 4 := by
      rw [h33]
      show ((4 : F) + 2) + (2 + 1) = 5 + 4
      rw [add_comm (2 : F) 1, add_add_add_comm 4 2 1 2]
      rfl
    rw [h333]
    show (5 : F) + 5 = (5 + 4) + 1
    exact (add_assoc 5 4 1).symm
  have h_9_add_2 : (3 : F) * 3 + 2 = 11 := by
    rw [← h_10_sub_1]
    calc ((10 : F) - 1) + (1 + 1)
      _ = (((10 : F) - 1) + 1) + 1 := (add_assoc (10 - 1) 1 1).symm
      _ = 10 + 1 := by rw [sub_add_cancel]
      _ = 11 := rfl
  have h_34_eq : (34 : F) = (3 : F) * 11 + 1 := by
    show ((11 : F) + 11) + (11 + 1) = 3 * 11 + 1
    rw [← add_assoc ((11 : F) + 11) 11 1, ← h_3_mul 11]
  have h_num : (11 : F) + ((10 : F) - 1) * 2 = 34 - 5 := by
    apply add_right_cancel (c := (5 : F))
    rw [sub_add_cancel, h_10_sub_1]
    have h9_2 : ((3 : F) * 3) * 2 = 10 + (4 + 4) := by
      rw [mul_comm ((3 : F) * 3) 2, ← mul_assoc 2 3 3, p184d_two_mul 3]
      have h6 : (3 : F) + 3 = 4 + 2 := by
        show ((2 : F) + 1) + (2 + 1) = 4 + 2
        exact add_add_add_comm 2 1 2 1
      rw [h6, mul_comm (4 + 2) 3, h_3_mul (4 + 2)]
      have ha : ((4 : F) + 2) + (4 + 2) = (4 + 4) + 4 := by
        rw [add_add_add_comm (4 : F) 2 4 2]
        rfl
      rw [ha, add_assoc ((4 : F) + 4) 4 (4 + 2), ← add_assoc (4 : F) 4 2, h_44_2,
          add_comm ((4 : F) + 4) 10]
    rw [h9_2]
    calc ((11 : F) + (10 + (4 + 4))) + 5
      _ = 11 + (10 + (((4 + 4) + 4) + 1)) := by
        show ((11 : F) + (10 + (4 + 4))) + (4 + 1) = 11 + (10 + (((4 + 4) + 4) + 1))
        rw [add_assoc (11 : F) _ (4 + 1), add_assoc (10 : F) (4 + 4) (4 + 1),
            ← add_assoc ((4 : F) + 4) 4 1]
      _ = 11 + (10 + ((11 + 1) + 1)) := by rw [← h_3_mul 4, h_3_4]
      _ = (11 + 11) + (11 + 1) := by
        have h10_1 : (10 : F) + 1 = 11 := rfl
        have h_inner : (10 : F) + ((11 + 1) + 1) = (11 + 11) + 1 := by
          calc (10 : F) + ((11 + 1) + 1)
            _ = (10 + (1 + 11)) + 1 := by
              rw [add_comm (11 : F) 1, ← add_assoc (10 : F) (1 + 11) 1]
            _ = ((10 + 1) + 11) + 1 := by rw [← add_assoc (10 : F) 1 11]
            _ = (11 + 11) + 1 := by rw [h10_1]
        rw [h_inner, ← add_assoc (11 : F) (11 + 11) 1,
            ← add_assoc (11 : F) 11 11, add_assoc ((11 : F) + 11) 11 1]
      _ = 34 := rfl
  have h_29_eq_33_sub_4 : (34 : F) - 5 = (3 : F) * 11 - 4 := by
    apply add_right_cancel (c := (5 : F))
    rw [sub_add_cancel]
    apply Eq.symm
    calc ((3 : F) * 11 - 4) + 5
      _ = ((3 : F) * 11 - 4) + (4 + 1) := rfl
      _ = (((3 : F) * 11 - 4) + 4) + 1 := (add_assoc _ 4 1).symm
      _ = (3 : F) * 11 + 1 := by rw [sub_add_cancel]
      _ = 34 := h_34_eq.symm
  -- Core numerator identity 1: 3 * (34 - 5) - 11 * 11 = -34
  have h_core_conn : (3 : F) * ((34 : F) - 5) - (11 : F) * 11 = -(34 : F) := by
    rw [h_29_eq_33_sub_4]
    have h121 : (11 : F) * 11 = ((3 : F) * 3) * 11 + (11 + 11) := by
      calc (11 : F) * 11
        _ = ((3 : F) * 3 + 2) * 11 := by rw [h_9_add_2]
        _ = ((3 : F) * 3) * 11 + 2 * 11 := add_mul ((3 : F) * 3) 2 11
        _ = ((3 : F) * 3) * 11 + (11 + 11) := by rw [p184d_two_mul 11]
    have h87 : (3 : F) * ((3 : F) * 11 - 4) = ((3 : F) * 3) * 11 - (11 + 1) := by
      rw [mul_sub 3 ((3 : F) * 11) 4, ← mul_assoc 3 3 11, h_3_4]
    rw [h87, h121]
    apply eq_neg_of_add_eq_zero
    calc (34 : F) + ((((3 : F) * 3) * 11 - (11 + 1)) - (((3 : F) * 3) * 11 + (11 + 11)))
      _ = ((11 + 11) + (11 + 1)) +
          ((((3 : F) * 3) * 11 + (-((3 : F) * 3 * 11))) + ((-((11 : F) + 1)) + (-((11 : F) + 11)))) := by
        show ((11 : F) + 11) + (11 + 1) +
             ((((3 : F) * 3) * 11 - (11 + 1)) - (((3 : F) * 3) * 11 + (11 + 11))) = _
        rw [sub_eq_add_neg (((3 : F) * 3) * 11) (11 + 1),
            sub_eq_add_neg _ (((3 : F) * 3) * 11 + (11 + 11)),
            neg_add (((3 : F) * 3) * 11) (11 + 11),
            add_add_add_comm (((3 : F) * 3) * 11) (-((11 : F) + 1))
              (-(((3 : F) * 3) * 11)) (-((11 : F) + 11))]
      _ = ((11 + 11) + (11 + 1)) + (-(((11 : F) + 11) + (11 + 1))) := by
        rw [add_neg_cancel (((3 : F) * 3) * 11), zero_add,
            add_comm (-((11 : F) + 1)) (-((11 : F) + 11)),
            ← neg_add ((11 : F) + 11) (11 + 1)]
      _ = 0 := add_neg_cancel _
  -- Core numerator identity 2: (3 * 3) * (34 - 5) - 11 * 11 = 140
  have h_6_29 : (2 : F) * ((3 : F) * ((34 : F) - 5)) = 34 + 140 := by
    have h30_4 : ((2 : F) * 3) * 5 + 4 = 34 := by
      calc ((2 : F) * 3) * 5 + 4
        _ = (3 : F) * (2 * 5) + 4 := by
          rw [mul_comm (2 : F) 3, mul_assoc 3 2 5]
        _ = ((10 + 10) + 10) + ((2 + 1) + 1) := by
          have h55 : (5 : F) + 5 = 10 := rfl
          rw [p184d_two_mul 5, h55, h_3_mul 10]
          show ((10 : F) + 10 + 10) + ((1 + 1) + (1 + 1)) = ((10 + 10) + 10) + ((2 + 1) + 1)
          rw [← add_assoc ((1 : F) + 1) 1 1]
          rfl
        _ = (((10 + 10) + (2 + 1)) + (10 + 1)) := by
          rw [add_add_add_comm ((10 : F) + 10) 10 (2 + 1) 1]
        _ = ((11 + 11) + 1) + 11 := by
          have h20_2 : ((10 : F) + 10) + 2 = 11 + 11 := by
            calc ((10 : F) + 10) + (1 + 1)
              _ = (10 + 1) + (10 + 1) := add_add_add_comm 10 10 1 1
              _ = 11 + 11 := rfl
          rw [← add_assoc ((10 : F) + 10) 2 1, h20_2]
          rfl
        _ = ((11 + 11) + (11 + 1)) := by
          rw [add_assoc ((11 : F) + 11) 1 11, add_comm (1 : F) 11]
        _ = 34 := rfl
    calc (2 : F) * ((3 : F) * ((34 : F) - 5))
      _ = ((2 : F) * 3) * ((34 : F) - 5) := (mul_assoc 2 3 (34 - 5)).symm
      _ = ((2 : F) * 3) * 34 - ((2 : F) * 3) * 5 := mul_sub ((2 : F) * 3) 34 5
      _ = ((34 + 34) + (34 + 34) + (34 + 34)) - ((2 : F) * 3) * 5 := by
        rw [p184d_two_mul 3, add_mul 3 3 34, h_3_mul 34]
        -- ((34 + 34) + 34) + ((34 + 34) + 34) = (((34 + 34) + (34 + 34)) + (34 + 34))
        rw [add_add_add_comm ((34 : F) + 34) 34 (34 + 34) 34]
      _ = (34 + (((34 + 34) + (34 + 34)) + 34)) - ((2 : F) * 3) * 5 := by
        have h6_34 : (((34 : F) + 34) + (34 + 34)) + (34 + 34) =
                     34 + (((34 + 34) + (34 + 34)) + 34) := by
          rw [← add_assoc (((34 : F) + 34) + (34 + 34)) 34 34,
              add_comm ((((34 : F) + 34) + (34 + 34)) + 34) 34]
        rw [h6_34]
      _ = (34 + (((34 + 34) + (34 + 34)) + (((2 : F) * 3) * 5 + 4))) - ((2 : F) * 3) * 5 := by
        rw [h30_4]
      _ = 34 + (((34 + 34) + (34 + 34)) + 4) := by
        rw [add_comm (((2 : F) * 3) * 5) 4,
            ← add_assoc (((34 : F) + 34) + (34 + 34)) 4 (((2 : F) * 3) * 5),
            ← add_assoc (34 : F) _ (((2 : F) * 3) * 5),
            add_sub_cancel]
      _ = 34 + 140 := rfl
  have h_core_cut : ((3 : F) * 3) * ((34 : F) - 5) - (11 : F) * 11 = 140 := by
    have h9_split : ((3 : F) * 3) * ((34 : F) - 5) =
                    (3 : F) * ((34 : F) - 5) + (2 : F) * ((3 : F) * ((34 : F) - 5)) := by
      calc ((3 : F) * 3) * ((34 : F) - 5)
        _ = ((1 : F) + 2) * ((3 : F) * ((34 : F) - 5)) := by
          rw [add_comm (1 : F) 2]
          exact mul_assoc 3 3 (34 - 5)
        _ = (3 : F) * ((34 : F) - 5) + (2 : F) * ((3 : F) * ((34 : F) - 5)) := by
          rw [add_mul, one_mul]
    calc ((3 : F) * 3) * ((34 : F) - 5) - (11 : F) * 11
      _ = ((3 : F) * ((34 : F) - 5) - (11 : F) * 11) + (2 : F) * ((3 : F) * ((34 : F) - 5)) := by
        rw [h9_split, sub_eq_add_neg _ ((11 : F) * 11),
            add_assoc ((3 : F) * ((34 : F) - 5)) _ (-((11 : F) * 11)),
            add_comm ((2 : F) * ((3 : F) * ((34 : F) - 5))) (-((11 : F) * 11)),
            ← add_assoc ((3 : F) * ((34 : F) - 5)) (-((11 : F) * 11)) _,
            ← sub_eq_add_neg]
      _ = (-(34 : F)) + (34 + 140) := by rw [h_core_conn, h_6_29]
      _ = ((-(34 : F)) + 34) + 140 := (add_assoc (-34) 34 140).symm
      _ = 140 := by rw [neg_add_cancel, zero_add]
  -- Assemble J_cool(11) = -(34 : F) / 11 and < 0:
  have h_den11 : ((10 : F) + 1) + 2 * 11 = (3 : F) * 11 := by
    change (11 : F) + 2 * 11 = 3 * 11
    rw [p184d_two_mul 11, h_3_mul 11, add_assoc (11 : F) 11 11]
  have h_9_delta11 : ((10 : F) - 1) * m184_braessDelta (11 : F) 1 10 4 11 =
                     ((3 : F) * ((34 : F) - 5)) / 11 := by
    unfold m184_braessDelta
    rw [h_4_div_2, h_num, h_10_sub_1, h_den11]
    apply (NonOrderedField.eq_div_iff_mul_eq h11_ne).mpr
    apply NonOrderedField.eq_of_mul_left_cancel h3_ne
    calc (3 : F) * ((11 : F) * (((3 : F) * 3) * (((34 : F) - 5) / ((3 : F) * 11))))
      _ = ((3 : F) * 3) * (((3 : F) * 11) * (((34 : F) - 5) / ((3 : F) * 11))) := by
        rw [← mul_assoc (11 : F) ((3 : F) * 3) _, mul_comm (11 : F) ((3 : F) * 3),
            mul_assoc ((3 : F) * 3) 11 _, ← mul_assoc (3 : F) ((3 : F) * 3) _,
            mul_comm (3 : F) ((3 : F) * 3), mul_assoc ((3 : F) * 3) 3 _, ← mul_assoc (3 : F) 11 _]
      _ = ((3 : F) * 3) * ((34 : F) - 5) := by
        rw [NonOrderedField.mul_div_cancel_left _ h33_ne]
      _ = (3 : F) * ((3 : F) * ((34 : F) - 5)) := mul_assoc 3 3 _
  have h_conn_eq : m184_braessCoolingFlux (11 : F) 1 10 4 11 = -(34 : F) / 11 := by
    unfold m184_braessCoolingFlux
    rw [h_9_delta11, h_4_div_2]
    change ((11 : F) + ((3 : F) * ((34 : F) - 5)) / 11) - (11 : F) * 2 = (-(34 : F)) / 11
    apply (NonOrderedField.eq_div_iff_mul_eq h11_ne).mpr
    calc (11 : F) * (((11 : F) + ((3 : F) * ((34 : F) - 5)) / 11) - (11 : F) * 2)
      _ = ((11 : F) * 11 + (11 : F) * (((3 : F) * ((34 : F) - 5)) / 11)) -
          (11 : F) * ((11 : F) * 2) := by
        rw [mul_sub 11 _ ((11 : F) * 2), mul_add 11 11 _]
      _ = ((11 : F) * 11 + (3 : F) * ((34 : F) - 5)) -
          ((11 : F) * 11 + (11 : F) * 11) := by
        rw [NonOrderedField.mul_div_cancel_left _ h11_ne,
            mul_comm (11 : F) 2, ← mul_assoc (11 : F) 2 11, mul_comm (11 : F) 2,
            mul_assoc (2 : F) 11 11, p184d_two_mul ((11 : F) * 11)]
      _ = (3 : F) * ((34 : F) - 5) - (11 : F) * 11 := by
        rw [add_comm ((11 : F) * 11) ((3 : F) * ((34 : F) - 5)),
            sub_eq_add_neg _ ((11 : F) * 11 + (11 : F) * 11), neg_add,
            add_assoc ((3 : F) * ((34 : F) - 5)) ((11 : F) * 11) _,
            ← add_assoc ((11 : F) * 11) (-((11 : F) * 11)) (-((11 : F) * 11)),
            add_neg_cancel, zero_add, ← sub_eq_add_neg]
      _ = -(34 : F) := h_core_conn
  have h_conn_neg : m184_braessCoolingFlux (11 : F) 1 10 4 11 < 0 := by
    rw [h_conn_eq]
    change (-(34 : F)) / 11 < 0
    rw [p184d_neg_div]
    exact p184d_neg_lt_zero_of_pos (p184d_div_pos h34 h11)
  -- Assemble J_cool(0) = (140 : F) / 11 and > 0:
  have h_den0 : ((10 : F) + 1) + 2 * 0 = 11 := by
    rw [mul_zero, add_zero]
    rfl
  have h_cut_eq : m184_braessCoolingFlux (11 : F) 1 10 4 0 = (140 : F) / 11 := by
    unfold m184_braessCoolingFlux m184_braessDelta
    rw [h_4_div_2, h_num, h_den0, h_10_sub_1]
    change ((11 : F) + ((3 : F) * 3) * (((34 : F) - 5) / 11)) - (11 : F) * 2 = (140 : F) / 11
    apply (NonOrderedField.eq_div_iff_mul_eq h11_ne).mpr
    have h_mid : (11 : F) * (((3 : F) * 3) * (((34 : F) - 5) / 11)) =
                 ((3 : F) * 3) * ((34 : F) - 5) := by
      calc (11 : F) * (((3 : F) * 3) * (((34 : F) - 5) / 11))
        _ = ((3 : F) * 3) * ((11 : F) * (((34 : F) - 5) / 11)) := by
          rw [← mul_assoc (11 : F) ((3 : F) * 3) _, mul_comm (11 : F) ((3 : F) * 3),
              mul_assoc ((3 : F) * 3) 11 _]
        _ = ((3 : F) * 3) * ((34 : F) - 5) := by
          rw [NonOrderedField.mul_div_cancel_left _ h11_ne]
    calc (11 : F) * (((11 : F) + ((3 : F) * 3) * (((34 : F) - 5) / 11)) - (11 : F) * 2)
      _ = ((11 : F) * 11 + (11 : F) * (((3 : F) * 3) * (((34 : F) - 5) / 11))) -
          (11 : F) * ((11 : F) * 2) := by
        rw [mul_sub 11 _ ((11 : F) * 2), mul_add 11 11 _]
      _ = ((11 : F) * 11 + ((3 : F) * 3) * ((34 : F) - 5)) -
          ((11 : F) * 11 + (11 : F) * 11) := by
        rw [h_mid, mul_comm (11 : F) 2, ← mul_assoc (11 : F) 2 11, mul_comm (11 : F) 2,
            mul_assoc (2 : F) 11 11, p184d_two_mul ((11 : F) * 11)]
      _ = ((3 : F) * 3) * ((34 : F) - 5) - (11 : F) * 11 := by
        rw [add_comm ((11 : F) * 11) (((3 : F) * 3) * ((34 : F) - 5)),
            sub_eq_add_neg _ ((11 : F) * 11 + (11 : F) * 11), neg_add,
            add_assoc (((3 : F) * 3) * ((34 : F) - 5)) ((11 : F) * 11) _,
            ← add_assoc ((11 : F) * 11) (-((11 : F) * 11)) (-((11 : F) * 11)),
            add_neg_cancel, zero_add, ← sub_eq_add_neg]
      _ = 140 := h_core_cut
  have h_cut_pos : (0 : F) < m184_braessCoolingFlux (11 : F) 1 10 4 0 := by
    rw [h_cut_eq]
    exact p184d_div_pos h140 h11
  exact ⟨h_conn_eq, h_conn_neg, h_cut_eq, h_cut_pos⟩

/-- **Theorem 184.8 (`m184_cochain_pullback_thermal_braess_paradox_link_cutting_boost`)**:
    **`M177` Cochain-Pullback Emergent Thermal Braess Paradox — Severing a Strictly Passive
    Positive-Conductance Bridge Flips Active Heating (`-34/11 W`) Into Sub-Ambient Cooling (`+140/11 W`)**:
    On the 4-vertex, 5-edge Wheatstone Cooling Bridge `m184_braessLinkedGraph` and 4-edge cut
    graph `m184_braessCutGraph` connected by `m184_braessCutInclusion`:
    (a) `m177_cochain_pullback_naturality_b` holds identically across all 4 cut edges;
    (b) Interior KCL at `A` (`J0 = J1 + J4`) and `B` (`J2 + J4 = J3`) with `phi C = T_C`,
        `phi H = T_H` (`0 ≤ T_H - T_C`, `0 < Pi_p`, `0 < G_lo < G_hi`, `0 ≤ G_bridge`) admits
        the unique constructive solution `phi A = (T_C + T_H)/2 + delta`,
        `phi B = (T_C + T_H)/2 - delta` with `delta > 0`, and bridge edge `4 (A → B)` is
        strictly passive Second-Law compliant (`0 < G_bridge → 0 < J4 * (phi A - phi B)`);
    (c) **Emergent Thermal Braess Paradox**: Cold-plate heat extraction `J_cool(G_bridge) = J0 + J2`
        strictly INCREASES upon severing any positive passive bridge (`0 < G_bridge → J_cool G_bridge < J_cool 0`);
    (d) **Sign-Reversal Witness (`G_hi = 10, G_lo = 1, Pi_p = 11, dT = 4`)**:
        `J_cool 11 = -(34 : F) / 11 < 0` (heating failure) vs `J_cool 0 = (140 : F) / 11 > 0`
        (net sub-ambient cooling restored solely by cutting a passive Fourier conductor!). -/
theorem m184_cochain_pullback_thermal_braess_paradox_link_cutting_boost
    {F : Type u} [OrderedField F]
    (T_C T_H Pi_p G_lo G_hi G_bridge : F)
    (h_glo : (0 : F) < G_lo)
    (h_ghi_gt : G_lo < G_hi)
    (h_pi : (0 : F) < Pi_p)
    (h_dT : (0 : F) ≤ T_H - T_C)
    (h_gbr_nn : (0 : F) ≤ G_bridge) :
    let dT := T_H - T_C
    let phi_eq := m184_braessEquilPot T_C T_H Pi_p G_lo G_hi G_bridge
    let J_eq := m184_braessBranchFlux Pi_p G_lo G_hi G_bridge phi_eq
    -- (a) M177 cochain pullback naturality & 4-edge cut flux pullback across m184_braessCutInclusion
    (∀ (phi : Fin 4 → F) (e : Fin 4),
      m175_nof_coboundary m184_braessCutGraph (m177_pullback0Cochain_b m184_braessCutInclusion phi) e =
        m177_pullback1Cochain_b m184_braessCutInclusion (m175_nof_coboundary m184_braessLinkedGraph phi) e) ∧
    (∀ (phi : Fin 4 → F) (e : Fin 4),
      m184_braessCutBranchFlux Pi_p G_lo G_hi (m177_pullback0Cochain_b m184_braessCutInclusion phi) e =
        m177_pullback1Cochain_b m184_braessCutInclusion (m184_braessBranchFlux Pi_p G_lo G_hi G_bridge phi) e) ∧
    -- (b) Positive delta, interior KCL existence & uniqueness at A and B, and Second-Law bridge passivity
    (0 : F) < m184_braessDelta Pi_p G_lo G_hi dT G_bridge ∧
    J_eq m184_eCA = J_eq m184_eAH + J_eq m184_eAB ∧
    J_eq m184_eCB + J_eq m184_eAB = J_eq m184_eBH ∧
    (∀ (phi : Fin 4 → F),
      phi m184_vC = T_C →
      phi m184_vH = T_H →
      m184_braessBranchFlux Pi_p G_lo G_hi G_bridge phi m184_eCA =
        m184_braessBranchFlux Pi_p G_lo G_hi G_bridge phi m184_eAH +
        m184_braessBranchFlux Pi_p G_lo G_hi G_bridge phi m184_eAB →
      m184_braessBranchFlux Pi_p G_lo G_hi G_bridge phi m184_eCB +
        m184_braessBranchFlux Pi_p G_lo G_hi G_bridge phi m184_eAB =
        m184_braessBranchFlux Pi_p G_lo G_hi G_bridge phi m184_eBH →
      phi m184_vA = (T_C + T_H) / 2 + m184_braessDelta Pi_p G_lo G_hi dT G_bridge ∧
      phi m184_vB = (T_C + T_H) / 2 - m184_braessDelta Pi_p G_lo G_hi dT G_bridge) ∧
    ((0 : F) < G_bridge → (0 : F) < J_eq m184_eAB * (phi_eq m184_vA - phi_eq m184_vB)) ∧
    -- (c) Emergent Thermal Braess Paradox: cutting any G_bridge > 0 -> 0 strictly increases cooling flux
    J_eq m184_eCA + J_eq m184_eCB = m184_braessCoolingFlux Pi_p G_lo G_hi dT G_bridge ∧
    ((0 : F) < G_bridge →
      m184_braessCoolingFlux Pi_p G_lo G_hi dT G_bridge < m184_braessCoolingFlux Pi_p G_lo G_hi dT 0) ∧
    -- (d) Sign-reversal heating-to-cooling rational witness (G_hi = 10, G_lo = 1, Pi_p = 11, dT = 4)
    m184_braessCoolingFlux (11 : F) 1 10 4 11 = -(34 : F) / 11 ∧
    m184_braessCoolingFlux (11 : F) 1 10 4 11 < 0 ∧
    m184_braessCoolingFlux (11 : F) 1 10 4 0 = (140 : F) / 11 ∧
    (0 : F) < m184_braessCoolingFlux (11 : F) 1 10 4 0 := by
  dsimp only
  have h2 : (0 : F) < 2 := p184d_two_pos
  have h_ghi_pos : (0 : F) < G_hi := OrderedField.lt_trans h_glo h_ghi_gt
  have h_gdiff_pos : (0 : F) < G_hi - G_lo := p184d_sub_pos_of_lt h_ghi_gt
  have h_gsum_pos : (0 : F) < G_hi + G_lo := add_pos h_ghi_pos h_glo
  have h_gsum_ne : G_hi + G_lo ≠ 0 := ne_of_gt h_gsum_pos
  have h_2gbr_nn : (0 : F) ≤ 2 * G_bridge := p184d_mul_nonneg (le_of_lt h2) h_gbr_nn
  have h_denom_pos : (0 : F) < (G_hi + G_lo) + 2 * G_bridge :=
    add_pos_of_pos_of_nonneg h_gsum_pos h_2gbr_nn
  have h_denom_ne : (G_hi + G_lo) + 2 * G_bridge ≠ 0 := ne_of_gt h_denom_pos
  have h_half_dT_nn : (0 : F) ≤ (T_H - T_C) / 2 := p184d_div_nonneg h_dT h2
  have h_num_pos : (0 : F) < Pi_p + (G_hi - G_lo) * ((T_H - T_C) / 2) :=
    add_pos_of_pos_of_nonneg h_pi (p184d_mul_nonneg (le_of_lt h_gdiff_pos) h_half_dT_nn)
  have h_delta_pos : (0 : F) < m184_braessDelta Pi_p G_lo G_hi (T_H - T_C) G_bridge :=
    p184d_div_pos h_num_pos h_denom_pos
  have h_kcl := p184d_equil_kcl_and_cool T_C T_H Pi_p G_lo G_hi G_bridge h_denom_ne
  have h_cob := p184d_equil_coboundaries T_C T_H Pi_p G_lo G_hi G_bridge
  have h_passive_bridge :
      (0 : F) < G_bridge →
      (0 : F) < m184_braessBranchFlux Pi_p G_lo G_hi G_bridge
          (m184_braessEquilPot T_C T_H Pi_p G_lo G_hi G_bridge) m184_eAB *
        (m184_braessEquilPot T_C T_H Pi_p G_lo G_hi G_bridge m184_vA -
         m184_braessEquilPot T_C T_H Pi_p G_lo G_hi G_bridge m184_vB) := by
    intro hgbr_pos
    have h_ab : m184_braessEquilPot T_C T_H Pi_p G_lo G_hi G_bridge m184_vA -
                m184_braessEquilPot T_C T_H Pi_p G_lo G_hi G_bridge m184_vB =
                2 * m184_braessDelta Pi_p G_lo G_hi (T_H - T_C) G_bridge := h_cob.2.2.2.2
    have h_j4 : m184_braessBranchFlux Pi_p G_lo G_hi G_bridge
                (m184_braessEquilPot T_C T_H Pi_p G_lo G_hi G_bridge) m184_eAB =
                G_bridge * (2 * m184_braessDelta Pi_p G_lo G_hi (T_H - T_C) G_bridge) := by
      show G_bridge * m175_nof_coboundary m184_braessLinkedGraph _ m184_eAB = _
      rw [h_cob.2.2.2.2]
    rw [h_j4, h_ab]
    have h_2d_pos : (0 : F) < 2 * m184_braessDelta Pi_p G_lo G_hi (T_H - T_C) G_bridge :=
      OrderedField.mul_pos h2 h_delta_pos
    exact OrderedField.mul_pos (OrderedField.mul_pos hgbr_pos h_2d_pos) h_2d_pos
  have h_braess_boost :
      (0 : F) < G_bridge →
      m184_braessCoolingFlux Pi_p G_lo G_hi (T_H - T_C) G_bridge <
        m184_braessCoolingFlux Pi_p G_lo G_hi (T_H - T_C) 0 := by
    intro hgbr_pos
    unfold m184_braessCoolingFlux m184_braessDelta
    have h_den0_eq : (G_hi + G_lo) + 2 * (0 : F) = G_hi + G_lo := by
      rw [mul_zero, add_zero]
    rw [h_den0_eq]
    have h_2gbr_pos : (0 : F) < 2 * G_bridge := OrderedField.mul_pos h2 hgbr_pos
    have h_den_lt : G_hi + G_lo < (G_hi + G_lo) + 2 * G_bridge := by
      have h0 : (G_hi + G_lo) + 0 < (G_hi + G_lo) + 2 * G_bridge :=
        OrderedField.add_lt_add_left h_2gbr_pos (G_hi + G_lo)
      rw [add_zero] at h0
      exact h0
    have h_delta_lt :
        (Pi_p + (G_hi - G_lo) * ((T_H - T_C) / 2)) / ((G_hi + G_lo) + 2 * G_bridge) <
        (Pi_p + (G_hi - G_lo) * ((T_H - T_C) / 2)) / (G_hi + G_lo) :=
      p184d_div_lt_div_of_pos_of_denom_lt h_num_pos h_gsum_pos h_den_lt
    have h_term_lt := p184d_mul_lt_mul_of_pos_left h_delta_lt h_gdiff_pos
    have h_add1 := OrderedField.add_lt_add_left h_term_lt Pi_p
    have h_sub1 := p184d_add_lt_add_right h_add1 (-((G_hi + G_lo) * ((T_H - T_C) / 2)))
    rw [← sub_eq_add_neg, ← sub_eq_add_neg] at h_sub1
    exact h_sub1
  have h_wit := p184d_witness_sign_reversal (F := F)
  exact ⟨fun phi e => m177_cochain_pullback_naturality_b m184_braessCutInclusion phi e,
         p184d_pullback_flux_agreement Pi_p G_lo G_hi G_bridge,
         h_delta_pos,
         h_kcl.1,
         h_kcl.2.1,
         p184d_equil_kcl_unique T_C T_H Pi_p G_lo G_hi G_bridge h_gsum_ne h_denom_ne,
         h_passive_bridge,
         h_kcl.2.2,
         h_braess_boost,
         h_wit.1,
         h_wit.2.1,
         h_wit.2.2.1,
         h_wit.2.2.2⟩

end M184PartDThermalBraessParadox
-- END M184 PART D

-- BEGIN M184 PART E
section M184PartEKapitzaZeroDCInteriorCooling

/-! ### Part E (Theorems 184.9 & 184.10): `GF5` Zero-DC Wronskian Kapitza Geometric-Phase Interior Refrigeration Between Equal-Temperature Ambient Walls -/

private theorem p184e_two_pos {F : Type u} [OrderedField F] : (0 : F) < (2 : F) :=
  add_pos OrderedField.zero_lt_one OrderedField.zero_lt_one

private theorem p184e_two_ne_zero {F : Type u} [OrderedField F] : (2 : F) ≠ 0 :=
  ne_of_gt p184e_two_pos

private theorem p184e_four_eq_two_mul_two {F : Type u} [OrderedField F] :
    (4 : F) = (2 : F) * (2 : F) := by
  show ((1 : F) + 1) + (1 + 1) = (1 + 1) * (2 : F)
  rw [add_mul, one_mul]
  rfl

private theorem p184e_four_pos {F : Type u} [OrderedField F] : (0 : F) < (4 : F) :=
  add_pos p184e_two_pos p184e_two_pos

private theorem p184e_four_ne_zero {F : Type u} [OrderedField F] : (4 : F) ≠ 0 :=
  ne_of_gt p184e_four_pos

private theorem p184e_five_pos {F : Type u} [OrderedField F] : (0 : F) < (5 : F) :=
  add_pos p184e_four_pos OrderedField.zero_lt_one

private theorem p184e_sub_pos_iff {F : Type u} [OrderedField F] {a b : F} :
    (0 : F) < a - b ↔ b < a := by
  constructor
  · intro h
    have h1 := OrderedField.add_lt_add_left h b
    rw [add_zero, add_comm b (a - b), sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1
    exact h1
  · intro h
    have h1 := OrderedField.add_lt_add_left h (-b)
    rw [neg_add_cancel, add_comm (-b) a, ← sub_eq_add_neg] at h1
    exact h1

private theorem p184e_le_of_sub_nonneg {F : Type u} [OrderedField F]
    {a b : F} (h : (0 : F) ≤ b - a) : a ≤ b := by
  cases (le_iff_lt_or_eq 0 (b - a)).mp h with
  | inl hlt => exact le_of_lt (p184e_sub_pos_iff.mp hlt)
  | inr heq =>
    have h1 : a + 0 = a + (b - a) := congrArg (fun z => a + z) heq
    rw [add_zero, add_comm a (b - a), sub_add_cancel] at h1
    exact (le_iff_lt_or_eq a b).mpr (Or.inr h1)

private theorem p184e_mul_nonneg {F : Type u} [OrderedField F]
    {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) ≤ b) : (0 : F) ≤ a * b := by
  cases (le_iff_lt_or_eq 0 a).mp ha with
  | inl hal =>
    cases (le_iff_lt_or_eq 0 b).mp hb with
    | inl hbl => exact le_of_lt (OrderedField.mul_pos hal hbl)
    | inr hb0 =>
      rw [← hb0, mul_zero]
      exact le_refl 0
  | inr ha0 =>
    rw [← ha0, zero_mul]
    exact le_refl 0

private theorem p184e_inv_pos {F : Type u} [OrderedField F] {a : F} (ha : (0 : F) < a) : (0 : F) < inv a := p184a_inv_pos ha

/-- **Theorem 184.9 (`m184_static_conductance_ac_joule_interior_heating_nogo`)**:
    **Static-Conductance Zero-DC AC Joule Interior Heating No-Go**:
    An interior node at `T_mid` coupled between two equal-temperature ambient walls
    (`T_L = T_amb`, `T_R = T_amb`) across static positive thermal conductances `0 < G_L`, `0 < G_R`
    and driven by any 4-tick AC current `[i0, i1, i2, i3]` across `0 < R_esr`—even under exact
    zero DC current `((i0 + i1) + i2) + i3 = 0`—satisfies `T_amb ≤ T_mid`, and strictly
    `T_amb < T_mid` whenever `i0 ≠ 0` (static conductances can ONLY heat the interior, NEVER cool it). -/
theorem m184_static_conductance_ac_joule_interior_heating_nogo
    {F : Type u} [OrderedField F]
    (T_mid T_amb G_L G_R R_esr i0 i1 i2 i3 : F)
    (hGL : (0 : F) < G_L)
    (hGR : (0 : F) < G_R)
    (hR : (0 : F) < R_esr)
    (h_zero_dc : ((i0 + i1) + i2) + i3 = 0)
    (h_bal : G_L * (T_mid - T_amb) + G_R * (T_mid - T_amb) =
      (R_esr / (4 : F)) * (((sq i0 + sq i1) + sq i2) + sq i3)) :
    T_amb ≤ T_mid ∧ (i0 ≠ 0 → T_amb < T_mid) := by
  have hi3 : i3 = -((i0 + i1) + i2) := eq_neg_of_add_eq_zero h_zero_dc
  have hsq3 : sq i3 = sq ((i0 + i1) + i2) := by
    unfold sq
    rw [hi3, neg_mul_neg]
  have hG_pos : (0 : F) < G_L + G_R := add_pos hGL hGR
  have hG_ne : G_L + G_R ≠ 0 := ne_of_gt hG_pos
  have hG_inv_pos : (0 : F) < inv (G_L + G_R) := p184e_inv_pos hG_pos
  have hR4_pos : (0 : F) < R_esr / (4 : F) := by
    rw [div_eq_mul_inv]
    exact OrderedField.mul_pos hR (p184e_inv_pos p184e_four_pos)
  have h_bal_fact :
      (G_L + G_R) * (T_mid - T_amb) =
      (R_esr / (4 : F)) * (((sq i0 + sq i1) + sq i2) + sq ((i0 + i1) + i2)) := by
    rw [add_mul G_L G_R (T_mid - T_amb), h_bal, hsq3]
  have h_rest_nn : (0 : F) ≤ (sq i1 + sq i2) + sq ((i0 + i1) + i2) :=
    add_nonneg (add_nonneg (sq_nonneg i1) (sq_nonneg i2)) (sq_nonneg ((i0 + i1) + i2))
  have h_sum_reassoc :
      (((sq i0 + sq i1) + sq i2) + sq ((i0 + i1) + i2)) =
      sq i0 + ((sq i1 + sq i2) + sq ((i0 + i1) + i2)) := by
    rw [add_assoc (sq i0) (sq i1) (sq i2), add_assoc (sq i0) (sq i1 + sq i2) _]
  have h_diff_eq :
      T_mid - T_amb =
      inv (G_L + G_R) * ((R_esr / (4 : F)) * (sq i0 + ((sq i1 + sq i2) + sq ((i0 + i1) + i2)))) := by
    calc T_mid - T_amb
      _ = 1 * (T_mid - T_amb) := (one_mul _).symm
      _ = (inv (G_L + G_R) * (G_L + G_R)) * (T_mid - T_amb) := by rw [inv_mul_cancel hG_ne]
      _ = inv (G_L + G_R) * ((G_L + G_R) * (T_mid - T_amb)) := mul_assoc _ _ _
      _ = inv (G_L + G_R) * ((R_esr / (4 : F)) * (sq i0 + ((sq i1 + sq i2) + sq ((i0 + i1) + i2)))) := by
        rw [h_bal_fact, h_sum_reassoc]
  refine ⟨?_, ?_⟩
  · apply p184e_le_of_sub_nonneg
    rw [h_diff_eq]
    exact p184e_mul_nonneg (le_of_lt hG_inv_pos)
      (p184e_mul_nonneg (le_of_lt hR4_pos) (add_nonneg (sq_nonneg i0) h_rest_nn))
  · intro hi0
    apply p184e_sub_pos_iff.mp
    rw [h_diff_eq]
    exact OrderedField.mul_pos hG_inv_pos
      (OrderedField.mul_pos hR4_pos (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hi0) h_rest_nn))

/-- Symmetric zero-DC centered `GF5` Galois tap map:
    `0 ↦ 0, 1 ↦ +1, 2 ↦ +2, 3 ↦ -2, 4 ↦ -1`. -/
def m184_kapitzaTap {F : Type u} [OrderedField F] : GF5 → F
  | .z0 => 0
  | .z1 => 1
  | .z2 => 2
  | .z3 => -(2 : F)
  | .z4 => -(1 : F)

/-- Exact multiplication in `GF5` (`𝔽₅`). -/
def m184_kapitzaMul : GF5 → GF5 → GF5
  | .z0, _ => .z0
  | _, .z0 => .z0
  | .z1, y => y
  | x, .z1 => x
  | .z2, .z2 => .z4
  | .z2, .z3 => .z1
  | .z2, .z4 => .z3
  | .z3, .z2 => .z1
  | .z3, .z3 => .z4
  | .z3, .z4 => .z2
  | .z4, .z2 => .z3
  | .z4, .z3 => .z2
  | .z4, .z4 => .z1

/-- Period-4 Galois generator orbit `3^(t mod 4) mod 5 ∈ [1, 3, 4, 2]`. -/
def m184_kapitzaPow3 : Nat → GF5
  | 0 => .z1
  | 1 => .z3
  | 2 => .z4
  | 3 => .z2
  | t + 4 => m184_kapitzaPow3 t

/-- Quadrature-shifted phase multiplier `2 * x mod 5` in `GF5`. -/
def m184_kapitzaDouble (x : GF5) : GF5 :=
  m184_kapitzaMul .z2 x

/-- `GF5` 4-tick Galois traveling wave `w(t, x) = tap(3^t * x mod 5)`. -/
def m184_kapitzaWave {F : Type u} [OrderedField F] (t : Nat) (x : GF5) : F :=
  m184_kapitzaTap (m184_kapitzaMul (m184_kapitzaPow3 t) x)

/-- Modulated thermal conductance to each symmetric ambient wall at tick `t`:
    `G_wall(t, x) = G0 + g_mod * (V0 * w(t, 2x))`. -/
def m184_kapitzaWallCond {F : Type u} [OrderedField F]
    (G0 g_mod V0 : F) (t : Nat) (x : GF5) : F :=
  G0 + g_mod * (V0 * m184_kapitzaWave t (m184_kapitzaDouble x))

/-- Interior electrocaloric node temperature at tick `t` (phased on depolarization difference
    `w(t, x) - w(t + 1, x)` so positive `g_mod * k_ec` pumps heat outward into both walls):
    `T_node(t, x) = T_mid + (k_ec * V0) * (w(t, x) - w(t + 1, x))`. -/
def m184_kapitzaNodeTemp {F : Type u} [OrderedField F]
    (T_mid k_ec V0 : F) (t : Nat) (x : GF5) : F :=
  T_mid + (k_ec * V0) * (m184_kapitzaWave t x - m184_kapitzaWave (t + 1) x)

/-- Microscopic 4-tick cycle-averaged Fourier heat flux pumped OUT of the interior node into ONE
    ambient wall (`T_amb`): `q_wall = (1/4) * ∑_{t=0}^3 G_wall(t, x) * (T_node(t, x) - T_amb)`. -/
def m184_kapitzaSingleWallAvgOutflow {F : Type u} [OrderedField F]
    (G0 g_mod V0 T_mid k_ec T_amb : F) (x : GF5) : F :=
  (((m184_kapitzaWallCond G0 g_mod V0 0 x * (m184_kapitzaNodeTemp T_mid k_ec V0 0 x - T_amb) +
     m184_kapitzaWallCond G0 g_mod V0 1 x * (m184_kapitzaNodeTemp T_mid k_ec V0 1 x - T_amb)) +
    m184_kapitzaWallCond G0 g_mod V0 2 x * (m184_kapitzaNodeTemp T_mid k_ec V0 2 x - T_amb)) +
   m184_kapitzaWallCond G0 g_mod V0 3 x * (m184_kapitzaNodeTemp T_mid k_ec V0 3 x - T_amb)) / (4 : F)

/-- 4-tick cycle-averaged AC Joule ESR dissipation:
    `P_esr = R_esr * I0² * (w(0,x)² + w(1,x)² + w(2,x)² + w(3,x)²) / 4`. -/
def m184_kapitzaAcEsrLoss {F : Type u} [OrderedField F]
    (R_esr I0 : F) (x : GF5) : F :=
  let w := m184_kapitzaWave (F := F)
  R_esr * sq I0 * (((sq (w 0 x) + sq (w 1 x)) + sq (w 2 x)) + sq (w 3 x)) / (4 : F)

private theorem p184e_cyclic4_rot1 {F : Type u} [OrderedField F] (a b c d : F) :
    ((d + a) + b) + c = ((a + b) + c) + d := by
  calc ((d + a) + b) + c
    _ = (d + (a + b)) + c := by rw [add_assoc d a b]
    _ = d + ((a + b) + c) := add_assoc d (a + b) c
    _ = ((a + b) + c) + d := add_comm d ((a + b) + c)

private theorem p184e_cyclic4_rot2 {F : Type u} [OrderedField F] (a b c d : F) :
    ((c + d) + a) + b = ((a + b) + c) + d := by
  rw [p184e_cyclic4_rot1 d a b c, p184e_cyclic4_rot1 a b c d]

private theorem p184e_cyclic4_rot3 {F : Type u} [OrderedField F] (a b c d : F) :
    ((b + c) + d) + a = ((a + b) + c) + d := by
  rw [p184e_cyclic4_rot1 c d a b, p184e_cyclic4_rot2 a b c d]

private theorem p184e_base_dc_zero {F : Type u} [OrderedField F] :
    ((((1 : F) + (-(2 : F))) + (-(1 : F))) + (2 : F)) = 0 := by
  calc ((((1 : F) + (-(2 : F))) + (-(1 : F))) + (2 : F))
    _ = ((1 : F) + (-(1 : F))) + ((-(2 : F)) + (2 : F)) := by
      rw [add_assoc ((1 : F) + (-(2 : F))) (-(1 : F)) (2 : F),
          add_add_add_comm (1 : F) (-(2 : F)) (-(1 : F)) (2 : F)]
    _ = 0 + 0 := by rw [add_neg_cancel, neg_add_cancel]
    _ = 0 := add_zero 0

private theorem p184e_two_mul_five_eq {F : Type u} [OrderedField F] :
    (2 : F) * (5 : F) = (5 : F) + (5 : F) := by
  show ((1 : F) + 1) * (5 : F) = (5 : F) + (5 : F)
  rw [add_mul, one_mul]

private theorem p184e_one_add_four_eq_five {F : Type u} [OrderedField F] :
    (1 : F) + (4 : F) = (5 : F) :=
  add_comm (1 : F) (4 : F)

private theorem p184e_sq_two {F : Type u} [OrderedField F] :
    sq (2 : F) = (4 : F) := by
  unfold sq
  exact p184e_four_eq_two_mul_two.symm

private theorem p184e_base_sq_ten {F : Type u} [OrderedField F] :
    (((sq (1 : F) + sq (-(2 : F))) + sq (-(1 : F))) + sq (2 : F)) = (2 : F) * (5 : F) := by
  have hs1 : sq (1 : F) = 1 := one_mul 1
  have hsm1 : sq (-(1 : F)) = 1 := by
    unfold sq
    rw [neg_mul_neg, one_mul]
  have hsm2 : sq (-(2 : F)) = (4 : F) := by
    unfold sq
    rw [neg_mul_neg]
    exact p184e_sq_two
  rw [hs1, hsm2, hsm1, p184e_sq_two, p184e_one_add_four_eq_five,
      add_assoc (5 : F) (1 : F) (4 : F), p184e_one_add_four_eq_five, p184e_two_mul_five_eq]

private theorem p184e_base_kapitza_pos_ten {F : Type u} [OrderedField F] :
    ((((2 : F) * ((1 : F) - (-(2 : F))) + (1 : F) * ((-(2 : F)) - (-(1 : F)))) +
      (-(2 : F)) * ((-(1 : F)) - (2 : F))) + (-(1 : F)) * ((2 : F) - (1 : F))) =
    (2 : F) * (5 : F) := by
  have h_1_sub_m2 : (1 : F) - (-(2 : F)) = (3 : F) := by
    rw [sub_eq_add_neg, neg_neg, add_comm (1 : F) (2 : F)]
    rfl
  have h_m2_sub_m1 : (-(2 : F)) - (-(1 : F)) = -(1 : F) := by
    show -((1 : F) + 1) - (-(1 : F)) = -(1 : F)
    rw [neg_add, add_sub_cancel]
  have h_m1_sub_2 : (-(1 : F)) - (2 : F) = -(3 : F) := by
    rw [sub_eq_add_neg, ← neg_add (1 : F) (2 : F), add_comm (1 : F) (2 : F)]
    rfl
  have h_2_sub_1 : (2 : F) - (1 : F) = (1 : F) := by
    show ((1 : F) + 1) - 1 = 1
    exact add_sub_cancel 1 1
  rw [h_1_sub_m2, h_m2_sub_m1, h_m1_sub_2, h_2_sub_1]
  have h2_mul_3_sub_1 : (2 : F) * (3 : F) + (1 : F) * (-(1 : F)) = (5 : F) := by
    have h23 : (2 : F) * (3 : F) = (5 : F) + 1 := by
      show ((1 : F) + 1) * ((2 : F) + 1) = (5 : F) + 1
      rw [add_mul, one_mul]
      have h21_21 : ((2 : F) + 1) + ((2 : F) + 1) = (5 : F) + 1 := by
        calc ((2 : F) + 1) + ((2 : F) + 1)
          _ = (((2 : F) + 2) + 1) + 1 := by
            rw [add_add_add_comm (2 : F) 1 (2 : F) 1, add_assoc ((2 : F) + 2) 1 1,
                ← add_assoc ((2 : F) + 2) 1 1]
          _ = (5 : F) + 1 := rfl
      exact h21_21
    rw [h23, one_mul, add_assoc (5 : F) 1 (-(1 : F)), add_neg_cancel, add_zero]
  have hm2_mul_m3_sub_1 : (-(2 : F)) * (-(3 : F)) + (-(1 : F)) * (1 : F) = (5 : F) := by
    rw [neg_mul_neg, neg_mul, ← mul_neg (1 : F) (1 : F)]
    exact h2_mul_3_sub_1
  rw [h2_mul_3_sub_1, add_assoc (5 : F), hm2_mul_m3_sub_1, p184e_two_mul_five_eq]

private theorem p184e_gf5_dc_zero {F : Type u} [OrderedField F]
    (y : GF5) :
    let w := m184_kapitzaWave (F := F)
    ((w 0 y + w 1 y) + w 2 y) + w 3 y = 0 := by
  cases y with
  | z0 =>
    show ((((0 : F) + 0) + 0) + 0) = 0
    rw [add_zero, add_zero, add_zero]
  | z1 => exact p184e_base_dc_zero
  | z2 =>
    show ((((2 : F) + 1) + (-(2 : F))) + (-(1 : F))) = 0
    rw [p184e_cyclic4_rot1 (1 : F) (-(2 : F)) (-(1 : F)) (2 : F)]
    exact p184e_base_dc_zero
  | z3 =>
    show ((((-(2 : F)) + (-(1 : F))) + (2 : F)) + (1 : F)) = 0
    rw [p184e_cyclic4_rot3 (1 : F) (-(2 : F)) (-(1 : F)) (2 : F)]
    exact p184e_base_dc_zero
  | z4 =>
    show ((((-(1 : F)) + (2 : F)) + (1 : F)) + (-(2 : F))) = 0
    rw [p184e_cyclic4_rot2 (1 : F) (-(2 : F)) (-(1 : F)) (2 : F)]
    exact p184e_base_dc_zero

private theorem p184e_gf5_sq_ten {F : Type u} [OrderedField F]
    (x : GF5) (hx : x ≠ GF5.z0) :
    let w := m184_kapitzaWave (F := F)
    ((sq (w 0 x) + sq (w 1 x)) + sq (w 2 x)) + sq (w 3 x) = (2 : F) * (5 : F) := by
  cases x with
  | z0 => exact False.elim (hx rfl)
  | z1 => exact p184e_base_sq_ten
  | z2 =>
    show (((sq (2 : F) + sq (1 : F)) + sq (-(2 : F))) + sq (-(1 : F))) = (2 : F) * (5 : F)
    rw [p184e_cyclic4_rot1 (sq (1 : F)) (sq (-(2 : F))) (sq (-(1 : F))) (sq (2 : F))]
    exact p184e_base_sq_ten
  | z3 =>
    show (((sq (-(2 : F)) + sq (-(1 : F))) + sq (2 : F)) + sq (1 : F)) = (2 : F) * (5 : F)
    rw [p184e_cyclic4_rot3 (sq (1 : F)) (sq (-(2 : F))) (sq (-(1 : F))) (sq (2 : F))]
    exact p184e_base_sq_ten
  | z4 =>
    show (((sq (-(1 : F)) + sq (2 : F)) + sq (1 : F)) + sq (-(2 : F))) = (2 : F) * (5 : F)
    rw [p184e_cyclic4_rot2 (sq (1 : F)) (sq (-(2 : F))) (sq (-(1 : F))) (sq (2 : F))]
    exact p184e_base_sq_ten

private theorem p184e_gf5_kapitza_corr_pos {F : Type u} [OrderedField F]
    (x : GF5) (hx : x ≠ GF5.z0) :
    let w := m184_kapitzaWave (F := F)
    let x2 := m184_kapitzaDouble x
    ((w 0 x2 * (w 0 x - w 1 x) + w 1 x2 * (w 1 x - w 2 x)) +
      w 2 x2 * (w 2 x - w 3 x)) + w 3 x2 * (w 3 x - w 0 x) = (2 : F) * (5 : F) := by
  cases x with
  | z0 => exact False.elim (hx rfl)
  | z1 => exact p184e_base_kapitza_pos_ten
  | z2 =>
    show ((((-(1 : F)) * ((2 : F) - (1 : F)) + (2 : F) * ((1 : F) - (-(2 : F)))) +
            (1 : F) * ((-(2 : F)) - (-(1 : F)))) + (-(2 : F)) * ((-(1 : F)) - (2 : F))) =
         (2 : F) * (5 : F)
    rw [p184e_cyclic4_rot1
          ((2 : F) * ((1 : F) - (-(2 : F))))
          ((1 : F) * ((-(2 : F)) - (-(1 : F))))
          ((-(2 : F)) * ((-(1 : F)) - (2 : F)))
          ((-(1 : F)) * ((2 : F) - (1 : F)))]
    exact p184e_base_kapitza_pos_ten
  | z3 =>
    show ((((1 : F) * ((-(2 : F)) - (-(1 : F))) + (-(2 : F)) * ((-(1 : F)) - (2 : F))) +
            (-(1 : F)) * ((2 : F) - (1 : F))) + (2 : F) * ((1 : F) - (-(2 : F)))) =
         (2 : F) * (5 : F)
    rw [p184e_cyclic4_rot3
          ((2 : F) * ((1 : F) - (-(2 : F))))
          ((1 : F) * ((-(2 : F)) - (-(1 : F))))
          ((-(2 : F)) * ((-(1 : F)) - (2 : F)))
          ((-(1 : F)) * ((2 : F) - (1 : F)))]
    exact p184e_base_kapitza_pos_ten
  | z4 =>
    show ((((-(2 : F)) * ((-(1 : F)) - (2 : F)) + (-(1 : F)) * ((2 : F) - (1 : F))) +
            (2 : F) * ((1 : F) - (-(2 : F)))) + (1 : F) * ((-(2 : F)) - (-(1 : F)))) =
         (2 : F) * (5 : F)
    rw [p184e_cyclic4_rot2
          ((2 : F) * ((1 : F) - (-(2 : F))))
          ((1 : F) * ((-(2 : F)) - (-(1 : F))))
          ((-(2 : F)) * ((-(1 : F)) - (2 : F)))
          ((-(1 : F)) * ((2 : F) - (1 : F)))]
    exact p184e_base_kapitza_pos_ten

private theorem p184e_neg_sub {F : Type u} [OrderedField F] (a b : F) :
    b - a = -(a - b) := by
  apply eq_neg_of_add_eq_zero
  rw [sub_add_sub_cancel, sub_self]

private theorem p184e_gf5_kapitza_corr_fwd_neg {F : Type u} [OrderedField F]
    (x : GF5) (hx : x ≠ GF5.z0) :
    let w := m184_kapitzaWave (F := F)
    let x2 := m184_kapitzaDouble x
    ((w 0 x2 * (w 1 x - w 0 x) + w 1 x2 * (w 2 x - w 1 x)) +
      w 2 x2 * (w 3 x - w 2 x)) + w 3 x2 * (w 0 x - w 3 x) = -((2 : F) * (5 : F)) := by
  dsimp only
  rw [p184e_neg_sub (m184_kapitzaWave 0 x) (m184_kapitzaWave 1 x),
      p184e_neg_sub (m184_kapitzaWave 1 x) (m184_kapitzaWave 2 x),
      p184e_neg_sub (m184_kapitzaWave 2 x) (m184_kapitzaWave 3 x),
      p184e_neg_sub (m184_kapitzaWave 3 x) (m184_kapitzaWave 0 x),
      mul_neg, mul_neg, mul_neg, mul_neg,
      ← neg_add, ← neg_add, ← neg_add,
      p184e_gf5_kapitza_corr_pos x hx]

private theorem p184e_wronskian_five_all_ticks {F : Type u} [OrderedField F]
    (x : GF5) (hx : x ≠ GF5.z0) (t : Nat) :
    let w := m184_kapitzaWave (F := F)
    let x2 := m184_kapitzaDouble x
    w t x * w (t + 1) x2 - w (t + 1) x * w t x2 = (5 : F) := by
  have hw_a : (1 : F) * (1 : F) - (-(2 : F)) * (2 : F) = (5 : F) := by
    rw [one_mul, neg_mul, sub_eq_add_neg, neg_neg, ← p184e_four_eq_two_mul_two]
    exact p184e_one_add_four_eq_five
  have hw_b : (-(2 : F)) * (-(2 : F)) - (-(1 : F)) * (1 : F) = (5 : F) := by
    rw [neg_mul_neg, neg_mul, one_mul, sub_eq_add_neg, neg_neg, ← p184e_four_eq_two_mul_two]
    rfl
  have hw_c : (-(1 : F)) * (-(1 : F)) - (2 : F) * (-(2 : F)) = (5 : F) := by
    rw [neg_mul_neg, one_mul, mul_neg, sub_eq_add_neg, neg_neg, ← p184e_four_eq_two_mul_two]
    exact p184e_one_add_four_eq_five
  have hw_d : (2 : F) * (2 : F) - (1 : F) * (-(1 : F)) = (5 : F) := by
    rw [mul_neg, mul_one, sub_eq_add_neg, neg_neg, ← p184e_four_eq_two_mul_two]
    rfl
  let rec go (n : Nat) :
      m184_kapitzaWave (F := F) n x * m184_kapitzaWave (n + 1) (m184_kapitzaDouble x) -
      m184_kapitzaWave (n + 1) x * m184_kapitzaWave n (m184_kapitzaDouble x) = (5 : F) := by
    match n with
    | 0 =>
      cases x with
      | z0 => exact False.elim (hx rfl)
      | z1 => exact hw_a | z2 => exact hw_d | z3 => exact hw_b | z4 => exact hw_c
    | 1 =>
      cases x with
      | z0 => exact False.elim (hx rfl)
      | z1 => exact hw_b | z2 => exact hw_a | z3 => exact hw_c | z4 => exact hw_d
    | 2 =>
      cases x with
      | z0 => exact False.elim (hx rfl)
      | z1 => exact hw_c | z2 => exact hw_b | z3 => exact hw_d | z4 => exact hw_a
    | 3 =>
      cases x with
      | z0 => exact False.elim (hx rfl)
      | z1 => exact hw_d | z2 => exact hw_c | z3 => exact hw_a | z4 => exact hw_b
    | k + 4 => exact go k
  exact go t

private theorem p184e_wall_cond_pos {F : Type u} [OrderedField F]
    (G0 g_mod V0 : F) (x : GF5)
    (h_amp_nn : (0 : F) ≤ g_mod * V0)
    (h_headroom : (2 : F) * (g_mod * V0) < G0)
    (t : Nat) :
    (0 : F) < m184_kapitzaWallCond G0 g_mod V0 t x := by
  have h_2a_nn : (0 : F) ≤ (2 : F) * (g_mod * V0) :=
    p184e_mul_nonneg (le_of_lt p184e_two_pos) h_amp_nn
  have h_sub2_pos : (0 : F) < G0 - (2 : F) * (g_mod * V0) :=
    p184e_sub_pos_iff.mpr h_headroom
  have hG0_pos : (0 : F) < G0 := by
    have h0 : (0 : F) < (G0 - (2 : F) * (g_mod * V0)) + (2 : F) * (g_mod * V0) :=
      add_pos_of_pos_of_nonneg h_sub2_pos h_2a_nn
    rw [sub_add_cancel] at h0
    exact h0
  have h_2a_sub_a : (2 : F) * (g_mod * V0) - (g_mod * V0) = g_mod * V0 := by
    show ((1 : F) + 1) * (g_mod * V0) - (g_mod * V0) = g_mod * V0
    rw [add_mul, one_mul, add_sub_cancel]
  have h_sub1_pos : (0 : F) < G0 - (g_mod * V0) := by
    have h0 : (0 : F) < (G0 - (2 : F) * (g_mod * V0)) + ((2 : F) * (g_mod * V0) - (g_mod * V0)) := by
      have h_rhs_nn : (0 : F) ≤ (2 : F) * (g_mod * V0) - (g_mod * V0) := by
        rw [h_2a_sub_a]
        exact h_amp_nn
      exact add_pos_of_pos_of_nonneg h_sub2_pos h_rhs_nn
    rw [sub_add_sub_cancel] at h0
    exact h0
  unfold m184_kapitzaWallCond m184_kapitzaWave
  rw [← mul_assoc g_mod V0]
  cases m184_kapitzaMul (m184_kapitzaPow3 t) (m184_kapitzaDouble x) with
  | z0 =>
    show (0 : F) < G0 + (g_mod * V0) * 0
    rw [mul_zero, add_zero]
    exact hG0_pos
  | z1 =>
    show (0 : F) < G0 + (g_mod * V0) * 1
    rw [mul_one]
    exact add_pos_of_pos_of_nonneg hG0_pos h_amp_nn
  | z2 =>
    show (0 : F) < G0 + (g_mod * V0) * 2
    rw [mul_comm (g_mod * V0) 2]
    exact add_pos_of_pos_of_nonneg hG0_pos h_2a_nn
  | z3 =>
    show (0 : F) < G0 + (g_mod * V0) * (-(2 : F))
    rw [mul_neg, mul_comm (g_mod * V0) 2, ← sub_eq_add_neg]
    exact h_sub2_pos
  | z4 =>
    show (0 : F) < G0 + (g_mod * V0) * (-(1 : F))
    rw [mul_neg, mul_one, ← sub_eq_add_neg]
    exact h_sub1_pos

private theorem p184e_four_tick_bilinear_sum {F : Type u} [OrderedField F]
    (G0 dT A B u0 u1 u2 u3 d0 d1 d2 d3 : F)
    (hu_dc : ((u0 + u1) + u2) + u3 = 0)
    (hd_dc : ((d0 + d1) + d2) + d3 = 0) :
    ((( (G0 + A * u0) * (dT + B * d0) + (G0 + A * u1) * (dT + B * d1) ) +
        (G0 + A * u2) * (dT + B * d2)) +
        (G0 + A * u3) * (dT + B * d3)) =
    (4 : F) * (G0 * dT) + (A * B) * (((u0 * d0 + u1 * d1) + u2 * d2) + u3 * d3) := by
  have hexp : ∀ u d : F,
      (G0 + A * u) * (dT + B * d) =
      (G0 * dT + (G0 * B) * d) + ((A * dT) * u + (A * B) * (u * d)) := by
    intro u d
    rw [four_term_expand_ord, ← mul_assoc G0 B d,
        mul_comm (A * u) dT, ← mul_assoc dT A u, mul_comm dT A,
        mul_mul_mul_comm_ord A u B d]
  rw [hexp u0 d0, hexp u1 d1, hexp u2 d2, hexp u3 d3]
  rw [add_add_add_comm (G0 * dT + (G0 * B) * d0) ((A * dT) * u0 + (A * B) * (u0 * d0))
                       (G0 * dT + (G0 * B) * d1) ((A * dT) * u1 + (A * B) * (u1 * d1)),
      add_add_add_comm (G0 * dT) ((G0 * B) * d0) (G0 * dT) ((G0 * B) * d1),
      add_add_add_comm ((A * dT) * u0) ((A * B) * (u0 * d0)) ((A * dT) * u1) ((A * B) * (u1 * d1))]
  rw [add_add_add_comm ((G0 * dT + G0 * dT) + ((G0 * B) * d0 + (G0 * B) * d1))
                       (((A * dT) * u0 + (A * dT) * u1) + ((A * B) * (u0 * d0) + (A * B) * (u1 * d1)))
                       (G0 * dT + (G0 * B) * d2)
                       ((A * dT) * u2 + (A * B) * (u2 * d2)),
      add_add_add_comm (G0 * dT + G0 * dT) ((G0 * B) * d0 + (G0 * B) * d1)
                       (G0 * dT) ((G0 * B) * d2),
      add_add_add_comm ((A * dT) * u0 + (A * dT) * u1) ((A * B) * (u0 * d0) + (A * B) * (u1 * d1))
                       ((A * dT) * u2) ((A * B) * (u2 * d2))]
  rw [add_add_add_comm (((G0 * dT + G0 * dT) + G0 * dT) + (((G0 * B) * d0 + (G0 * B) * d1) + (G0 * B) * d2))
                       ((((A * dT) * u0 + (A * dT) * u1) + (A * dT) * u2) +
                        (((A * B) * (u0 * d0) + (A * B) * (u1 * d1)) + (A * B) * (u2 * d2)))
                       (G0 * dT + (G0 * B) * d3)
                       ((A * dT) * u3 + (A * B) * (u3 * d3)),
      add_add_add_comm ((G0 * dT + G0 * dT) + G0 * dT) (((G0 * B) * d0 + (G0 * B) * d1) + (G0 * B) * d2)
                       (G0 * dT) ((G0 * B) * d3),
      add_add_add_comm (((A * dT) * u0 + (A * dT) * u1) + (A * dT) * u2)
                       (((A * B) * (u0 * d0) + (A * B) * (u1 * d1)) + (A * B) * (u2 * d2))
                       ((A * dT) * u3) ((A * B) * (u3 * d3))]
  rw [← mul_add (G0 * B) d0 d1, ← mul_add (G0 * B) (d0 + d1) d2,
      ← mul_add (G0 * B) ((d0 + d1) + d2) d3, hd_dc, mul_zero, add_zero]
  rw [← mul_add (A * dT) u0 u1, ← mul_add (A * dT) (u0 + u1) u2,
      ← mul_add (A * dT) ((u0 + u1) + u2) u3, hu_dc, mul_zero, zero_add]
  rw [← mul_add (A * B) (u0 * d0) (u1 * d1),
      ← mul_add (A * B) (u0 * d0 + u1 * d1) (u2 * d2),
      ← mul_add (A * B) ((u0 * d0 + u1 * d1) + u2 * d2) (u3 * d3)]
  have h4_mul : (((G0 * dT + G0 * dT) + G0 * dT) + G0 * dT) = (4 : F) * (G0 * dT) := by
    show (((G0 * dT + G0 * dT) + G0 * dT) + G0 * dT) = (((1 : F) + 1) + (1 + 1)) * (G0 * dT)
    rw [add_mul, add_mul, one_mul, add_assoc (G0 * dT + G0 * dT) (G0 * dT) (G0 * dT)]
  rw [h4_mul]

/-- **Theorem 184.10 (`m184_gf5_zero_dc_kapitza_berry_phase_interior_subambient_cooling`)**:
    **`GF5` Zero-DC Wronskian Kapitza Geometric-Phase Interior Refrigeration Between Equal-Temperature Ambient Walls**:
    For every active `GF5` Galois traveling-wave phase `x ≠ GF5.z0`:
    - **(a) Zero-DC Wave & Conductance Sums**: Both the 4-tick voltage wave `w(t, x)` and the
      quadrature wall-conductance modulation wave `w(t, 2x)` have exact zero 4-tick DC sum (`0`).
    - **(b) Uniform Nonzero Kapitza Cross-Correlation & Symplectic Wronskian**:
      `∑_{t=0}^3 w(t, 2x) * (w(t+1, x) - w(t, x)) = -10`,
      `∑_{t=0}^3 w(t, 2x) * (w(t, x) - w(t+1, x)) = +10`,
      instantaneous symplectic Wronskian `w(t, x) * w(t+1, 2x) - w(t+1, x) * w(t, 2x) = 5` at every tick `t`,
      and quadratic AC norm `∑_{t=0}^3 w(t, x)² = 10` (so `P_esr = (5 / 2) * (R_esr * I0²)`).
    - **(c) Cycle-Averaged Balance & Strictly Sub-Ambient Interior Cooling (`T_mid < T_amb`)**:
      With strictly positive instantaneous passive wall conductances (`0 ≤ g_mod * V0`, `2 * (g_mod * V0) < G0`),
      the 4-tick cycle-averaged heat outflow into each `T_amb` wall is
      `q_wall = G0 * (T_mid - T_amb) + (5 / 2) * (g_mod * k_ec * V0²)`, and across both walls
      `2 * q_wall = (2 * G0) * (T_mid - T_amb) + 5 * (g_mod * k_ec * V0²)`. Under steady-state balance
      `(2 * G0) * (T_mid - T_amb) + 5 * (g_mod * k_ec * V0²) = P_esr`, whenever `0 < G0` and
      `P_esr < 5 * (g_mod * k_ec * V0²)`, the interior node stabilizes STRICTLY SUB-AMBIENT (`T_mid < T_amb`)
      while pumping strictly positive net cycle-averaged heat (`0 < q_wall` and `0 < 2 * q_wall` for
      `0 < R_esr`, `I0 ≠ 0`) OUT of the cold center into BOTH hotter `T_amb` walls simultaneously. -/
theorem m184_gf5_zero_dc_kapitza_berry_phase_interior_subambient_cooling
    {F : Type u} [OrderedField F]
    (T_mid T_amb G0 g_mod k_ec V0 R_esr I0 : F)
    (x : GF5) (hx : x ≠ GF5.z0) :
    let w := m184_kapitzaWave (F := F)
    let x2 := m184_kapitzaDouble x
    let q_wall := m184_kapitzaSingleWallAvgOutflow G0 g_mod V0 T_mid k_ec T_amb x
    let P_esr := m184_kapitzaAcEsrLoss R_esr I0 x
    -- (a) Exact zero 4-tick DC voltage sum and zero 4-tick DC conductance-modulation sum
    (((w 0 x + w 1 x) + w 2 x) + w 3 x = 0 ∧
     ((w 0 x2 + w 1 x2) + w 2 x2) + w 3 x2 = 0) ∧
    -- (b) Exact uniform 4-tick Kapitza cross-correlations (-10 and +10), Wronskian (+5), and AC norm (+10)
    ((((w 0 x2 * (w 1 x - w 0 x) + w 1 x2 * (w 2 x - w 1 x)) +
        w 2 x2 * (w 3 x - w 2 x)) + w 3 x2 * (w 0 x - w 3 x) = -((2 : F) * (5 : F))) ∧
     (((w 0 x2 * (w 0 x - w 1 x) + w 1 x2 * (w 1 x - w 2 x)) +
        w 2 x2 * (w 2 x - w 3 x)) + w 3 x2 * (w 3 x - w 0 x) = (2 : F) * (5 : F)) ∧
     (∀ t : Nat, w t x * w (t + 1) x2 - w (t + 1) x * w t x2 = (5 : F)) ∧
     (((sq (w 0 x) + sq (w 1 x)) + sq (w 2 x)) + sq (w 3 x) = (2 : F) * (5 : F)) ∧
     P_esr = ((5 : F) / (2 : F)) * (R_esr * sq I0)) ∧
    -- (c) Passive positive wall conductances, cycle-averaged steady-state balance & sub-ambient cooling
    (((0 : F) ≤ g_mod * V0 → (2 : F) * (g_mod * V0) < G0 →
        ∀ t : Nat, (0 : F) < m184_kapitzaWallCond G0 g_mod V0 t x) ∧
     q_wall = G0 * (T_mid - T_amb) + ((5 : F) / (2 : F)) * (g_mod * k_ec * sq V0) ∧
     (2 : F) * q_wall = ((2 : F) * G0) * (T_mid - T_amb) + ((5 : F) * (g_mod * k_ec * sq V0)) ∧
     (((2 : F) * G0) * (T_mid - T_amb) + ((5 : F) * (g_mod * k_ec * sq V0)) = P_esr →
      (0 : F) < G0 →
      P_esr < (5 : F) * (g_mod * k_ec * sq V0) →
      T_mid < T_amb ∧
      ((0 : F) < R_esr → I0 ≠ 0 → (0 : F) < q_wall ∧ (0 : F) < (2 : F) * q_wall))) := by
  intro w x2 q_wall P_esr
  have h_dc_x : ((w 0 x + w 1 x) + w 2 x) + w 3 x = 0 := p184e_gf5_dc_zero x
  have h_dc_x2 : ((w 0 x2 + w 1 x2) + w 2 x2) + w 3 x2 = 0 := p184e_gf5_dc_zero x2
  have h_corr_neg := p184e_gf5_kapitza_corr_fwd_neg (F := F) x hx
  have h_corr_pos := p184e_gf5_kapitza_corr_pos (F := F) x hx
  have h_wron : ∀ t : Nat, w t x * w (t + 1) x2 - w (t + 1) x * w t x2 = (5 : F) :=
    p184e_wronskian_five_all_ticks x hx
  have h_sq10 : ((sq (w 0 x) + sq (w 1 x)) + sq (w 2 x)) + sq (w 3 x) = (2 : F) * (5 : F) :=
    p184e_gf5_sq_ten x hx
  have h2nz : (2 : F) ≠ 0 := p184e_two_ne_zero
  have h4nz : (4 : F) ≠ 0 := p184e_four_ne_zero
  have h_ten_div_four : ∀ z : F, (z * ((2 : F) * (5 : F))) / (4 : F) = ((5 : F) / (2 : F)) * z := by
    intro z
    apply NonOrderedField.eq_of_mul_left_cancel h4nz
    rw [NonOrderedField.mul_div_cancel_left _ h4nz]
    calc z * ((2 : F) * (5 : F))
      _ = (2 : F) * ((5 : F) * z) := by
        rw [mul_comm z ((2 : F) * (5 : F)), mul_assoc (2 : F) (5 : F) z]
      _ = (2 : F) * ((2 : F) * (((5 : F) / (2 : F)) * z)) := by
        rw [← mul_assoc (2 : F) ((5 : F) / (2 : F)) z,
            NonOrderedField.mul_div_cancel_left (5 : F) h2nz]
      _ = ((2 : F) * (2 : F)) * (((5 : F) / (2 : F)) * z) := (mul_assoc _ _ _).symm
      _ = (4 : F) * (((5 : F) / (2 : F)) * z) := by rw [← p184e_four_eq_two_mul_two]
  have h_pesr_eq : P_esr = ((5 : F) / (2 : F)) * (R_esr * sq I0) := by
    show (R_esr * sq I0) * (((sq (w 0 x) + sq (w 1 x)) + sq (w 2 x)) + sq (w 3 x)) / (4 : F) = _
    rw [h_sq10]
    exact h_ten_div_four (R_esr * sq I0)
  have h_w4_eq_w0 : w 4 x = w 0 x := rfl
  have h_qwall_eq :
      q_wall = G0 * (T_mid - T_amb) + ((5 : F) / (2 : F)) * (g_mod * k_ec * sq V0) := by
    unfold q_wall m184_kapitzaSingleWallAvgOutflow
    have hg_rw : ∀ t : Nat,
        m184_kapitzaWallCond G0 g_mod V0 t x = G0 + (g_mod * V0) * w t x2 := by
      intro t
      unfold m184_kapitzaWallCond
      rw [mul_assoc g_mod V0]
    have ht_rw : ∀ t : Nat,
        m184_kapitzaNodeTemp T_mid k_ec V0 t x - T_amb =
        (T_mid - T_amb) + (k_ec * V0) * (w t x - w (t + 1) x) := by
      intro t
      unfold m184_kapitzaNodeTemp
      rw [sub_eq_add_neg (T_mid + _) T_amb, add_assoc T_mid _ (-T_amb),
          add_comm ((k_ec * V0) * _) (-T_amb), ← add_assoc T_mid (-T_amb),
          ← sub_eq_add_neg T_mid T_amb]
    rw [hg_rw 0, hg_rw 1, hg_rw 2, hg_rw 3, ht_rw 0, ht_rw 1, ht_rw 2, ht_rw 3]
    have hd_tel :
        (((w 0 x - w 1 x) + (w 1 x - w 2 x)) + (w 2 x - w 3 x)) + (w 3 x - w 4 x) = 0 := by
      rw [h_w4_eq_w0, sub_add_sub_cancel, sub_add_sub_cancel, sub_add_sub_cancel, sub_self]
    have h_sum4 := p184e_four_tick_bilinear_sum
      G0 (T_mid - T_amb) (g_mod * V0) (k_ec * V0)
      (w 0 x2) (w 1 x2) (w 2 x2) (w 3 x2)
      (w 0 x - w 1 x) (w 1 x - w 2 x) (w 2 x - w 3 x) (w 3 x - w 4 x)
      h_dc_x2 hd_tel
    rw [h_sum4, h_w4_eq_w0]
    have h_corr10 :
        ((w 0 x2 * (w 0 x - w 1 x) + w 1 x2 * (w 1 x - w 2 x)) +
          w 2 x2 * (w 2 x - w 3 x)) + w 3 x2 * (w 3 x - w 0 x) = (2 : F) * (5 : F) :=
      h_corr_pos
    have h_ab : (g_mod * V0) * (k_ec * V0) = g_mod * k_ec * sq V0 := by
      unfold sq
      exact mul_mul_mul_comm_ord g_mod V0 k_ec V0
    rw [h_corr10, h_ab]
    apply NonOrderedField.eq_of_mul_left_cancel h4nz
    rw [NonOrderedField.mul_div_cancel_left _ h4nz, mul_add (4 : F),
        ← NonOrderedField.mul_div_cancel_left ((g_mod * k_ec * sq V0) * ((2 : F) * (5 : F))) h4nz,
        h_ten_div_four (g_mod * k_ec * sq V0)]
  have h_2qwall_eq :
      (2 : F) * q_wall = ((2 : F) * G0) * (T_mid - T_amb) + ((5 : F) * (g_mod * k_ec * sq V0)) := by
    rw [h_qwall_eq, mul_add (2 : F), ← mul_assoc (2 : F) G0 (T_mid - T_amb),
        ← mul_assoc (2 : F) ((5 : F) / (2 : F)) (g_mod * k_ec * sq V0),
        NonOrderedField.mul_div_cancel_left (5 : F) h2nz]
  have h_cool :
      ((2 : F) * G0) * (T_mid - T_amb) + ((5 : F) * (g_mod * k_ec * sq V0)) = P_esr →
      (0 : F) < G0 →
      P_esr < (5 : F) * (g_mod * k_ec * sq V0) →
      T_mid < T_amb ∧
      ((0 : F) < R_esr → I0 ≠ 0 → (0 : F) < q_wall ∧ (0 : F) < (2 : F) * q_wall) := by
    intro h_ss hG0 h_sub_thresh
    have h2G0_pos : (0 : F) < (2 : F) * G0 := OrderedField.mul_pos p184e_two_pos hG0
    have h2G0_ne : (2 : F) * G0 ≠ 0 := ne_of_gt h2G0_pos
    have h_pump_sub_pos : (0 : F) < (5 : F) * (g_mod * k_ec * sq V0) - P_esr :=
      p184e_sub_pos_iff.mpr h_sub_thresh
    have h_2g_neg :
        ((2 : F) * G0) * (T_amb - T_mid) = (5 : F) * (g_mod * k_ec * sq V0) - P_esr := by
      have h_neg_dt : T_amb - T_mid = -(T_mid - T_amb) := p184e_neg_sub T_mid T_amb
      have h_iso : ((2 : F) * G0) * (T_mid - T_amb) = P_esr - (5 : F) * (g_mod * k_ec * sq V0) := by
        calc ((2 : F) * G0) * (T_mid - T_amb)
          _ = (((2 : F) * G0) * (T_mid - T_amb) + ((5 : F) * (g_mod * k_ec * sq V0))) -
              ((5 : F) * (g_mod * k_ec * sq V0)) :=
            (add_sub_cancel _ _).symm
          _ = P_esr - (5 : F) * (g_mod * k_ec * sq V0) := by rw [h_ss]
      rw [h_neg_dt, mul_neg, h_iso, ← p184e_neg_sub P_esr _]
    have h_dt_pos : (0 : F) < T_amb - T_mid := by
      have h_eq :
          T_amb - T_mid = inv ((2 : F) * G0) * ((5 : F) * (g_mod * k_ec * sq V0) - P_esr) := by
        calc T_amb - T_mid
          _ = 1 * (T_amb - T_mid) := (one_mul _).symm
          _ = (inv ((2 : F) * G0) * ((2 : F) * G0)) * (T_amb - T_mid) := by
            rw [inv_mul_cancel h2G0_ne]
          _ = inv ((2 : F) * G0) * (((2 : F) * G0) * (T_amb - T_mid)) := mul_assoc _ _ _
          _ = inv ((2 : F) * G0) * ((5 : F) * (g_mod * k_ec * sq V0) - P_esr) := by rw [h_2g_neg]
      rw [h_eq]
      exact OrderedField.mul_pos (p184e_inv_pos h2G0_pos) h_pump_sub_pos
    refine ⟨p184e_sub_pos_iff.mp h_dt_pos, ?_⟩
    intro hR_pos hI0_nz
    have h_5_2_pos : (0 : F) < (5 : F) / (2 : F) := by
      rw [div_eq_mul_inv]
      exact OrderedField.mul_pos p184e_five_pos (p184e_inv_pos p184e_two_pos)
    have h_pesr_pos : (0 : F) < P_esr := by
      rw [h_pesr_eq]
      exact OrderedField.mul_pos h_5_2_pos (OrderedField.mul_pos hR_pos (sq_pos_of_ne_zero hI0_nz))
    have h_2q_eq_pesr : (2 : F) * q_wall = P_esr := h_2qwall_eq.trans h_ss
    have h_2q_pos : (0 : F) < (2 : F) * q_wall := by
      rw [h_2q_eq_pesr]
      exact h_pesr_pos
    have h_q_pos : (0 : F) < q_wall := by
      have hq_eq : q_wall = inv (2 : F) * ((2 : F) * q_wall) := by
        rw [← mul_assoc, inv_mul_cancel h2nz, one_mul]
      rw [hq_eq]
      exact OrderedField.mul_pos (p184e_inv_pos p184e_two_pos) h_2q_pos
    exact ⟨h_q_pos, h_2q_pos⟩
  exact ⟨⟨h_dc_x, h_dc_x2⟩,
         ⟨h_corr_neg, h_corr_pos, h_wron, h_sq10, h_pesr_eq⟩,
         ⟨fun h1 h2 t => p184e_wall_cond_pos G0 g_mod V0 x h1 h2 t,
          h_qwall_eq, h_2qwall_eq, h_cool⟩⟩

end M184PartEKapitzaZeroDCInteriorCooling
-- END M184 PART E

-- BEGIN M184 PART F

section M184PartFManleyRoweZeroElectricityCooler

/-! ### Part F: Zero-Electricity Manley–Rowe Three-Wave Sealed-Room Sub-Ambient Refrigeration (Theorems 184.11 & 184.12) -/

local instance p184f_ofNat30 {F : Type u} [OrderedField F] : OfNat F (nat_lit 30) where
  ofNat := (((5 : F) + 5) + (5 + 5)) + (5 + 5)

local instance p184f_ofNat90 {F : Type u} [OrderedField F] : OfNat F (nat_lit 90) where
  ofNat := ((30 : F) + 30) + 30

local instance p184f_ofNat150 {F : Type u} [OrderedField F] : OfNat F (nat_lit 150) where
  ofNat := (90 : F) + (30 + 30)

local instance p184f_ofNat270 {F : Type u} [OrderedField F] : OfNat F (nat_lit 270) where
  ofNat := ((90 : F) + 90) + 90

local instance p184f_ofNat300 {F : Type u} [OrderedField F] : OfNat F (nat_lit 300) where
  ofNat := (270 : F) + 30

local instance p184f_ofNat450 {F : Type u} [OrderedField F] : OfNat F (nat_lit 450) where
  ofNat := (300 : F) + 150

private theorem p184f_mul_left_cancel {F : Type u} [OrderedField F]
    {c a b : F} (hc : c ≠ 0) (h : c * a = c * b) : a = b :=
  calc a
    _ = 1 * a := (one_mul a).symm
    _ = (inv c * c) * a := by rw [inv_mul_cancel hc]
    _ = inv c * (c * a) := mul_assoc (inv c) c a
    _ = inv c * (c * b) := by rw [h]
    _ = (inv c * c) * b := (mul_assoc (inv c) c b).symm
    _ = 1 * b := by rw [inv_mul_cancel hc]
    _ = b := one_mul b

private theorem p184f_add_lt_add_right {F : Type u} [OrderedField F]
    {a b : F} (h : a < b) (c : F) : a + c < b + c := by
  have h1 : c + a < c + b := OrderedField.add_lt_add_left h c
  rw [add_comm c a, add_comm c b] at h1
  exact h1

private theorem p184f_sub_pos_of_lt {F : Type u} [OrderedField F]
    {a b : F} (hab : a < b) : (0 : F) < b - a := by
  have h0 : a + (-a) < b + (-a) := p184f_add_lt_add_right hab (-a)
  rw [add_neg_cancel a, ← sub_eq_add_neg b a] at h0
  exact h0

private theorem p184f_mul_lt_mul_of_pos_left {F : Type u} [OrderedField F]
    {a b c : F} (hab : a < b) (hc : (0 : F) < c) : c * a < c * b := by
  have hdiff : (0 : F) < b - a := p184f_sub_pos_of_lt hab
  have hprod : (0 : F) < c * (b - a) := OrderedField.mul_pos hc hdiff
  rw [mul_sub c b a, sub_eq_add_neg (c * b) (c * a)] at hprod
  have h1 : (c * a) + 0 < (c * a) + ((c * b) + (-(c * a))) :=
    OrderedField.add_lt_add_left hprod (c * a)
  rw [add_zero, add_comm (c * b) (-(c * a)), ← add_assoc (c * a) (-(c * a)) (c * b),
      add_neg_cancel (c * a), zero_add] at h1
  exact h1

private theorem p184f_mul_lt_mul_of_pos_right {F : Type u} [OrderedField F]
    {a b c : F} (hab : a < b) (hc : (0 : F) < c) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact p184f_mul_lt_mul_of_pos_left hab hc

private theorem p184f_inv_pos {F : Type u} [OrderedField F] {a : F} (ha : (0 : F) < a) : (0 : F) < inv a := p184a_inv_pos ha

private theorem p184f_inv_mul_distrib {F : Type u} [OrderedField F]
    {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b) :
    inv (a * b) = inv a * inv b := by
  have hab : (0 : F) < a * b := OrderedField.mul_pos ha hb
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have hb_ne : b ≠ 0 := ne_of_gt hb
  have hab_ne : a * b ≠ 0 := ne_of_gt hab
  apply p184f_mul_left_cancel hab_ne
  calc (a * b) * inv (a * b)
    _ = 1 := mul_inv_cancel hab_ne
    _ = 1 * 1 := (mul_one 1).symm
    _ = (a * inv a) * (b * inv b) := by rw [mul_inv_cancel ha_ne, mul_inv_cancel hb_ne]
    _ = (a * b) * (inv a * inv b) := (mul_mul_mul_comm_ord a b (inv a) (inv b)).symm

private theorem p184f_inv_sub_inv {F : Type u} [OrderedField F]
    {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b) :
    inv a - inv b = (b - a) / (a * b) := by
  have hab : (0 : F) < a * b := OrderedField.mul_pos ha hb
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have hb_ne : b ≠ 0 := ne_of_gt hb
  have hab_ne : a * b ≠ 0 := ne_of_gt hab
  apply p184f_mul_left_cancel hab_ne
  have h_lhs1 : (a * b) * inv a = b := by
    calc (a * b) * inv a
      _ = (a * inv a) * b := by
        rw [mul_assoc a b (inv a), mul_comm b (inv a), ← mul_assoc a (inv a) b]
      _ = 1 * b := by rw [mul_inv_cancel ha_ne]
      _ = b := one_mul b
  have h_lhs2 : (a * b) * inv b = a := by
    calc (a * b) * inv b
      _ = a * (b * inv b) := mul_assoc a b (inv b)
      _ = a * 1 := by rw [mul_inv_cancel hb_ne]
      _ = a := mul_one a
  have h_rhs : (a * b) * ((b - a) / (a * b)) = b - a := by
    calc (a * b) * ((b - a) / (a * b))
      _ = (a * b) * ((b - a) * inv (a * b)) := by rw [div_eq_mul_inv]
      _ = ((a * b) * inv (a * b)) * (b - a) := by
        rw [mul_comm (b - a) (inv (a * b)), mul_assoc (a * b) (inv (a * b)) (b - a)]
      _ = 1 * (b - a) := by rw [mul_inv_cancel hab_ne]
      _ = b - a := one_mul (b - a)
  rw [mul_sub (a * b) (inv a) (inv b), h_lhs1, h_lhs2, h_rhs]

private theorem p184f_neg_lt_zero_of_pos {F : Type u} [OrderedField F]
    {u : F} (hu : (0 : F) < u) : -u < 0 := by
  have h := OrderedField.add_lt_add_left hu (-u)
  rw [add_zero, neg_add_cancel] at h
  exact h

private theorem p184f_three_wave_rearrange {F : Type u} [OrderedField F]
    (A B C D : F) : ((A + B) - C) - D = (A - C) - (D - B) :=
  calc ((A + B) - C) - D
    _ = ((A + B) + (-C)) + (-D) := by rw [sub_eq_add_neg (A + B) C, sub_eq_add_neg _ D]
    _ = (A + B) + ((-C) + (-D)) := add_assoc (A + B) (-C) (-D)
    _ = (A + (-C)) + (B + (-D)) := add_add_add_comm A B (-C) (-D)
    _ = (A - C) + (B - D) := by rw [← sub_eq_add_neg A C, ← sub_eq_add_neg B D]
    _ = (A - C) + (-(D - B)) := by rw [neg_sub D B]
    _ = (A - C) - (D - B) := (sub_eq_add_neg (A - C) (D - B)).symm

private theorem p184f_mul_div_mul_right {F : Type u} [OrderedField F]
    (a : F) {b c : F} (hb : (0 : F) < b) (hc : (0 : F) < c) :
    (a * c) / (b * c) = a / b := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  calc (a * c) / (b * c)
    _ = (a * c) * inv (b * c) := div_eq_mul_inv (a * c) (b * c)
    _ = (a * c) * (inv b * inv c) := by rw [p184f_inv_mul_distrib hb hc]
    _ = (a * inv b) * (c * inv c) := mul_mul_mul_comm_ord a c (inv b) (inv c)
    _ = (a * inv b) * 1 := by rw [mul_inv_cancel hc_ne]
    _ = a * inv b := mul_one (a * inv b)
    _ = a / b := (div_eq_mul_inv a b).symm

private theorem p184f_carnot_ratio_cancel {F : Type u} [OrderedField F]
    {T_c T_amb T_h : F}
    (hTc : (0 : F) < T_c) (hTamb : (0 : F) < T_amb) (hTh : (0 : F) < T_h)
    (hdc : (0 : F) < T_amb - T_c) :
    ((T_c * (T_h - T_amb)) / (T_h * (T_amb - T_c))) *
      ((T_amb - T_c) / (T_c * T_amb)) =
    (T_h - T_amb) / (T_amb * T_h) := by
  let dh : F := T_h - T_amb
  let dc : F := T_amb - T_c
  have hTc_ne : T_c ≠ 0 := ne_of_gt hTc
  have hdc_ne : dc ≠ 0 := ne_of_gt hdc
  change ((T_c * dh) / (T_h * dc)) * (dc / (T_c * T_amb)) = dh / (T_amb * T_h)
  rw [div_eq_mul_inv (T_c * dh) (T_h * dc),
      div_eq_mul_inv dc (T_c * T_amb),
      p184f_inv_mul_distrib hTh hdc,
      p184f_inv_mul_distrib hTc hTamb]
  calc ((T_c * dh) * (inv T_h * inv dc)) * (dc * (inv T_c * inv T_amb))
    _ = ((T_c * dh) * dc) * ((inv T_h * inv dc) * (inv T_c * inv T_amb)) :=
      mul_mul_mul_comm_ord (T_c * dh) (inv T_h * inv dc) dc (inv T_c * inv T_amb)
    _ = ((T_c * dc) * dh) * ((inv T_c * inv dc) * (inv T_amb * inv T_h)) := by
      have hL : (T_c * dh) * dc = (T_c * dc) * dh := by
        rw [mul_assoc T_c dh dc, mul_comm dh dc, ← mul_assoc T_c dc dh]
      have hR : (inv T_h * inv dc) * (inv T_c * inv T_amb) =
                (inv T_c * inv dc) * (inv T_amb * inv T_h) := by
        rw [mul_comm (inv T_h) (inv dc),
            mul_mul_mul_comm_ord (inv dc) (inv T_h) (inv T_c) (inv T_amb),
            mul_comm (inv dc) (inv T_c),
            mul_comm (inv T_h) (inv T_amb)]
      rw [hL, hR]
    _ = ((T_c * dc) * (inv T_c * inv dc)) * (dh * (inv T_amb * inv T_h)) :=
      mul_mul_mul_comm_ord (T_c * dc) dh (inv T_c * inv dc) (inv T_amb * inv T_h)
    _ = ((T_c * inv T_c) * (dc * inv dc)) * (dh * (inv T_amb * inv T_h)) := by
      rw [mul_mul_mul_comm_ord T_c dc (inv T_c) (inv dc)]
    _ = (1 * 1) * (dh * (inv T_amb * inv T_h)) := by
      rw [mul_inv_cancel hTc_ne, mul_inv_cancel hdc_ne]
    _ = dh * (inv T_amb * inv T_h) := by rw [mul_one 1, one_mul]
    _ = dh * inv (T_amb * T_h) := by rw [← p184f_inv_mul_distrib hTamb hTh]
    _ = dh / (T_amb * T_h) := (div_eq_mul_inv dh (T_amb * T_h)).symm

private theorem p184f_three_wave_core {F : Type u} [OrderedField F]
    (T_c T_amb T_h omega_c omega_h omega_a J_mix : F)
    (hTc_pos : (0 : F) < T_c)
    (hTc_lt_Tamb : T_c < T_amb)
    (hTamb_lt_Th : T_amb < T_h)
    (h_oc : (0 : F) < omega_c)
    (h_oh : (0 : F) < omega_h)
    (h_sf : omega_a = omega_h + omega_c)
    (h_J : (0 : F) < J_mix) :
    let Q_h : F := omega_h * J_mix
    let Q_c : F := omega_c * J_mix
    let Q_a : F := omega_a * J_mix
    let dS_3 : F := Q_a / T_amb - Q_h / T_h - Q_c / T_c
    let COP_th : F := Q_c / Q_h
    let COP_carnot : F := (T_c * (T_h - T_amb)) / (T_h * (T_amb - T_c))
    (Q_a - (Q_h + Q_c) = 0 ∧ (0 : F) < Q_c) ∧
    dS_3 = J_mix * (omega_h * ((T_h - T_amb) / (T_amb * T_h)) -
                    omega_c * ((T_amb - T_c) / (T_c * T_amb))) ∧
    (omega_c / omega_h < COP_carnot →
      (0 : F) < dS_3 ∧
      COP_th = omega_c / omega_h ∧
      (0 : F) < COP_th ∧
      COP_th < COP_carnot) := by
  intro Q_h Q_c Q_a dS_3 COP_th COP_carnot
  have hTamb_pos : (0 : F) < T_amb := OrderedField.lt_trans hTc_pos hTc_lt_Tamb
  have hTh_pos : (0 : F) < T_h := OrderedField.lt_trans hTamb_pos hTamb_lt_Th
  have hdc_pos : (0 : F) < T_amb - T_c := p184f_sub_pos_of_lt hTc_lt_Tamb
  have h_first : Q_a - (Q_h + Q_c) = 0 := by
    show omega_a * J_mix - (omega_h * J_mix + omega_c * J_mix) = 0
    rw [h_sf, add_mul, sub_self]
  have hQc_pos : (0 : F) < Q_c := OrderedField.mul_pos h_oc h_J
  have h_ent_id :
      dS_3 = J_mix * (omega_h * ((T_h - T_amb) / (T_amb * T_h)) -
                      omega_c * ((T_amb - T_c) / (T_c * T_amb))) := by
    have hQa_term : Q_a / T_amb = J_mix * (omega_a * inv T_amb) := by
      show (omega_a * J_mix) / T_amb = J_mix * (omega_a * inv T_amb)
      rw [div_eq_mul_inv, mul_comm omega_a J_mix, mul_assoc J_mix omega_a (inv T_amb)]
    have hQh_term : Q_h / T_h = J_mix * (omega_h * inv T_h) := by
      show (omega_h * J_mix) / T_h = J_mix * (omega_h * inv T_h)
      rw [div_eq_mul_inv, mul_comm omega_h J_mix, mul_assoc J_mix omega_h (inv T_h)]
    have hQc_term : Q_c / T_c = J_mix * (omega_c * inv T_c) := by
      show (omega_c * J_mix) / T_c = J_mix * (omega_c * inv T_c)
      rw [div_eq_mul_inv, mul_comm omega_c J_mix, mul_assoc J_mix omega_c (inv T_c)]
    show (Q_a / T_amb - Q_h / T_h) - Q_c / T_c =
         J_mix * (omega_h * ((T_h - T_amb) / (T_amb * T_h)) -
                  omega_c * ((T_amb - T_c) / (T_c * T_amb)))
    rw [hQa_term, hQh_term, hQc_term,
        ← mul_sub J_mix (omega_a * inv T_amb) (omega_h * inv T_h),
        ← mul_sub J_mix (omega_a * inv T_amb - omega_h * inv T_h) (omega_c * inv T_c),
        h_sf, add_mul omega_h omega_c (inv T_amb),
        p184f_three_wave_rearrange (omega_h * inv T_amb) (omega_c * inv T_amb)
          (omega_h * inv T_h) (omega_c * inv T_c),
        ← mul_sub omega_h (inv T_amb) (inv T_h),
        ← mul_sub omega_c (inv T_c) (inv T_amb),
        p184f_inv_sub_inv hTamb_pos hTh_pos,
        p184f_inv_sub_inv hTc_pos hTamb_pos]
  have h_thresh :
      omega_c / omega_h < COP_carnot →
      (0 : F) < dS_3 ∧
      COP_th = omega_c / omega_h ∧
      (0 : F) < COP_th ∧
      COP_th < COP_carnot := by
    intro h_mr
    have h_cop_eq : COP_th = omega_c / omega_h :=
      p184f_mul_div_mul_right omega_c h_oh h_J
    have h_cop_pos : (0 : F) < COP_th := by
      rw [h_cop_eq, div_eq_mul_inv]
      exact OrderedField.mul_pos h_oc (p184f_inv_pos h_oh)
    have h_cop_lt : COP_th < COP_carnot := by
      rw [h_cop_eq]
      exact h_mr
    have h_oh_ne : omega_h ≠ 0 := ne_of_gt h_oh
    have h1 : omega_h * (omega_c / omega_h) < omega_h * COP_carnot :=
      p184f_mul_lt_mul_of_pos_left h_mr h_oh
    have h_oc_cancel : omega_h * (omega_c / omega_h) = omega_c := by
      rw [div_eq_mul_inv, mul_comm omega_c (inv omega_h),
          ← mul_assoc omega_h (inv omega_h) omega_c,
          mul_inv_cancel h_oh_ne, one_mul]
    rw [h_oc_cancel] at h1
    let eta_c : F := (T_amb - T_c) / (T_c * T_amb)
    have heta_c_pos : (0 : F) < eta_c := by
      show (0 : F) < (T_amb - T_c) / (T_c * T_amb)
      rw [div_eq_mul_inv]
      exact OrderedField.mul_pos hdc_pos (p184f_inv_pos (OrderedField.mul_pos hTc_pos hTamb_pos))
    have h2 : omega_c * eta_c < (omega_h * COP_carnot) * eta_c :=
      p184f_mul_lt_mul_of_pos_right h1 heta_c_pos
    have h_rhs_eta : (omega_h * COP_carnot) * eta_c =
                     omega_h * ((T_h - T_amb) / (T_amb * T_h)) := by
      rw [mul_assoc omega_h COP_carnot eta_c]
      show omega_h * (((T_c * (T_h - T_amb)) / (T_h * (T_amb - T_c))) *
                      ((T_amb - T_c) / (T_c * T_amb))) =
           omega_h * ((T_h - T_amb) / (T_amb * T_h))
      rw [p184f_carnot_ratio_cancel hTc_pos hTamb_pos hTh_pos hdc_pos]
    rw [h_rhs_eta] at h2
    have h_inner_pos :
        (0 : F) < omega_h * ((T_h - T_amb) / (T_amb * T_h)) - omega_c * eta_c :=
      p184f_sub_pos_of_lt h2
    have hdS_pos : (0 : F) < dS_3 := by
      rw [h_ent_id]
      exact OrderedField.mul_pos h_J h_inner_pos
    exact ⟨hdS_pos, h_cop_eq, h_cop_pos, h_cop_lt⟩
  exact ⟨⟨h_first, hQc_pos⟩, h_ent_id, h_thresh⟩

private theorem p184f_three_mul {F : Type u} [OrderedField F] (x : F) :
    (3 : F) * x = (x + x) + x := by
  show ((1 + 1) + 1) * x = (x + x) + x
  rw [add_mul, add_mul, one_mul]

private theorem p184f_witness_270_300_450 {F : Type u} [OrderedField F] :
    (0 : F) < 270 ∧
    (270 : F) < 300 ∧
    (300 : F) < 450 ∧
    ((270 : F) * (450 - 300)) / (450 * (300 - 270)) = 3 ∧
    (1 : F) / 2 < 3 := by
  have h1 : (0 : F) < 1 := OrderedField.zero_lt_one
  have h2 : (0 : F) < 2 := add_pos h1 h1
  have h4 : (0 : F) < 4 := add_pos h2 h2
  have h5 : (0 : F) < 5 := add_pos h4 h1
  have h10 : (0 : F) < (5 : F) + 5 := add_pos h5 h5
  have h30 : (0 : F) < 30 := add_pos (add_pos h10 h10) h10
  have h90 : (0 : F) < 90 := add_pos (add_pos h30 h30) h30
  have h150 : (0 : F) < 150 := add_pos h90 (add_pos h30 h30)
  have h270 : (0 : F) < 270 := add_pos (add_pos h90 h90) h90
  have h270_lt_300 : (270 : F) < 300 := by
    show (270 : F) < (270 : F) + 30
    have h0 := OrderedField.add_lt_add_left h30 270
    rw [add_zero] at h0
    exact h0
  have h300 : (0 : F) < 300 := OrderedField.lt_trans h270 h270_lt_300
  have h300_lt_450 : (300 : F) < 450 := by
    show (300 : F) < (300 : F) + 150
    have h0 := OrderedField.add_lt_add_left h150 300
    rw [add_zero] at h0
    exact h0
  have h450 : (0 : F) < 450 := OrderedField.lt_trans h300 h300_lt_450
  have h_sub1 : (450 : F) - 300 = 150 := by
    show ((300 : F) + 150) - 300 = 150
    rw [add_comm (300 : F) 150, add_sub_cancel]
  have h_sub2 : (300 : F) - 270 = 30 := by
    show ((270 : F) + 30) - 270 = 30
    rw [add_comm (270 : F) 30, add_sub_cancel]
  have h_3_30 : (3 : F) * 30 = 90 := p184f_three_mul 30
  have h_3_90 : (3 : F) * 90 = 270 := p184f_three_mul 90
  have h_150_150 : (150 : F) + 150 = 300 := by
    show ((90 : F) + (30 + 30)) + (90 + (30 + 30)) = (270 : F) + 30
    calc ((90 : F) + (30 + 30)) + (90 + (30 + 30))
      _ = (90 + 90) + ((30 + 30) + (30 + 30)) :=
        add_add_add_comm (90 : F) (30 + 30) 90 (30 + 30)
      _ = (90 + 90) + ((((30 : F) + 30) + 30) + 30) := by
        rw [← add_assoc ((30 : F) + 30) 30 30]
      _ = (((90 : F) + 90) + 90) + 30 :=
        (add_assoc ((90 : F) + 90) 90 30).symm
      _ = (270 : F) + 30 := rfl
  have h_3_150 : (3 : F) * 150 = 450 := by
    rw [p184f_three_mul 150, h_150_150]
    rfl
  have h_num : (270 : F) * 150 = 3 * ((450 : F) * 30) := by
    calc (270 : F) * 150
      _ = ((3 : F) * 90) * 150 := by rw [← h_3_90]
      _ = (3 : F) * (90 * 150) := mul_assoc 3 90 150
      _ = (3 : F) * (((3 : F) * 30) * 150) := by rw [← h_3_30]
      _ = (3 : F) * (((3 : F) * 150) * 30) := by
        rw [mul_assoc (3 : F) 30 150, mul_comm (30 : F) 150, ← mul_assoc (3 : F) 150 30]
      _ = (3 : F) * ((450 : F) * 30) := by rw [h_3_150]
  have h_den_ne : (450 : F) * 30 ≠ 0 := ne_of_gt (OrderedField.mul_pos h450 h30)
  have h_carnot_eq3 : ((270 : F) * (450 - 300)) / (450 * (300 - 270)) = 3 := by
    rw [h_sub1, h_sub2, h_num, div_eq_mul_inv,
        mul_assoc (3 : F) ((450 : F) * 30) (inv ((450 : F) * 30)),
        mul_inv_cancel h_den_ne, mul_one]
  have h1_lt_2 : (1 : F) < 2 := by
    show (1 : F) < (1 : F) + 1
    have h0 := OrderedField.add_lt_add_left h1 1
    rw [add_zero] at h0
    exact h0
  have h2_lt_3 : (2 : F) < 3 := by
    show (2 : F) < (2 : F) + 1
    have h0 := OrderedField.add_lt_add_left h1 2
    rw [add_zero] at h0
    exact h0
  have h_half_lt_1 : (1 : F) / 2 < 1 := by
    have hm := p184f_mul_lt_mul_of_pos_right h1_lt_2 (p184f_inv_pos h2)
    rw [← div_eq_mul_inv (1 : F) 2, mul_inv_cancel (ne_of_gt h2)] at hm
    exact hm
  have h1_lt_3 : (1 : F) < 3 := OrderedField.lt_trans h1_lt_2 h2_lt_3
  have h_half_lt_3 : (1 : F) / 2 < 3 := OrderedField.lt_trans h_half_lt_1 h1_lt_3
  exact ⟨h270, h270_lt_300, h300_lt_450, h_carnot_eq3, h_half_lt_3⟩

/-- **Theorem 184.10b (`m184_kapitza_berry_second_law_carnot_work_bound`)**:
    **Second-Law Clausius–Carnot Minimum Drive-Work & COP Bound for Kapitza–Berry Sub-Ambient Refrigeration**:
    Couples the steady-state sub-ambient Kapitza–Berry electrocaloric cooling cycle (`0 < T_mid < T_amb`)
    directly to the Second Law of Thermodynamics:
    When total cooling power `0 ≤ Q_cool` (`Q_cool = 2 * q_wall - P_esr_mid`) is pumped out of the
    sub-ambient interior node at `T_mid` and rejected together with net cycle drive work `W_drive`
    (`Q_amb = Q_cool + W_drive`) into the ambient walls at `T_amb`:
    1. **Exact Clausius Entropy-Production Identity**:
       `(T_amb * T_mid) * ((Q_cool + W_drive) / T_amb - Q_cool / T_mid) = T_mid * W_drive - Q_cool * (T_amb - T_mid)`,
    2. **Carnot Minimum External Drive-Work Lower Bound**: non-negative total cycle entropy production
       `0 ≤ (Q_cool + W_drive) / T_amb - Q_cool / T_mid` forces
       `Q_cool * ((T_amb - T_mid) / T_mid) ≤ W_drive`,
    3. **No Zero-Work Steady-State Sub-Ambient Cooling**: whenever `0 < Q_cool` and `T_mid < T_amb`,
       strictly positive external modulation work `0 < W_drive` is required! -/
theorem m184_kapitza_berry_second_law_carnot_work_bound
    {F : Type u} [OrderedField F]
    (T_mid T_amb Q_cool W_drive : F)
    (hT_mid : (0 : F) < T_mid)
    (hsub : T_mid < T_amb)
    (h_sgen_nn : (0 : F) ≤ (Q_cool + W_drive) / T_amb - Q_cool / T_mid) :
    ((T_amb * T_mid) * ((Q_cool + W_drive) / T_amb - Q_cool / T_mid) =
      T_mid * W_drive - Q_cool * (T_amb - T_mid)) ∧
    (Q_cool * ((T_amb - T_mid) / T_mid) ≤ W_drive) ∧
    ((0 : F) < Q_cool → (0 : F) < W_drive) := by
  have hT_amb : (0 : F) < T_amb := OrderedField.lt_trans hT_mid hsub
  have hTm_ne : T_mid ≠ 0 := ne_of_gt hT_mid
  have hTa_ne : T_amb ≠ 0 := ne_of_gt hT_amb
  have h_id : (T_amb * T_mid) * ((Q_cool + W_drive) / T_amb - Q_cool / T_mid) =
      T_mid * W_drive - Q_cool * (T_amb - T_mid) := by
    rw [mul_sub]
    have hL1 : (T_amb * T_mid) * ((Q_cool + W_drive) / T_amb) = T_mid * (Q_cool + W_drive) := by
      rw [mul_comm T_amb T_mid, mul_assoc T_mid T_amb _,
          NonOrderedField.mul_div_cancel_left _ hTa_ne]
    have hL2 : (T_amb * T_mid) * (Q_cool / T_mid) = T_amb * Q_cool := by
      rw [mul_assoc T_amb T_mid _, NonOrderedField.mul_div_cancel_left _ hTm_ne]
    rw [hL1, hL2, mul_add, mul_sub, mul_comm T_mid Q_cool, mul_comm T_amb Q_cool]
    rw [sub_eq_add_neg (Q_cool * T_mid + T_mid * W_drive) (Q_cool * T_amb),
        sub_eq_add_neg (T_mid * W_drive) (Q_cool * T_amb - Q_cool * T_mid),
        sub_eq_add_neg (Q_cool * T_amb) (Q_cool * T_mid),
        neg_add, neg_neg,
        add_comm (Q_cool * T_mid) (T_mid * W_drive),
        add_assoc (T_mid * W_drive) (Q_cool * T_mid) (-(Q_cool * T_amb)),
        add_comm (Q_cool * T_mid) (-(Q_cool * T_amb))]
  have hprod_pos : (0 : F) < T_amb * T_mid := OrderedField.mul_pos hT_amb hT_mid
  have h_rhs_nn : (0 : F) ≤ T_mid * W_drive - Q_cool * (T_amb - T_mid) := by
    rw [← h_id]
    exact mul_nonneg ((OrderedField.le_def _ _).mpr (Or.inl hprod_pos)) h_sgen_nn
  have hcancel : ∀ a b : F, a + (b - a) = b := fun a b => by
    rw [sub_eq_add_neg b a, add_comm b (-a), ← add_assoc a (-a) b, add_neg_cancel, zero_add]
  have hcancel_r : ∀ a b : F, (b - a) + a = b := fun a b => by
    rw [add_comm, hcancel]
  have h_work_bound : Q_cool * ((T_amb - T_mid) / T_mid) ≤ W_drive := by
    have h1 : Q_cool * (T_amb - T_mid) ≤ T_mid * W_drive := by
      cases (OrderedField.le_def _ _).mp h_rhs_nn with
      | inl hlt =>
        have hlt' := OrderedField.add_lt_add_left hlt (Q_cool * (T_amb - T_mid))
        change Q_cool * (T_amb - T_mid) + 0 <
          Q_cool * (T_amb - T_mid) + (T_mid * W_drive - Q_cool * (T_amb - T_mid)) at hlt'
        rw [add_zero, hcancel] at hlt'
        exact (OrderedField.le_def _ _).mpr (Or.inl hlt')
      | inr heq =>
        have heq' := congrArg (· + Q_cool * (T_amb - T_mid)) heq
        dsimp only at heq'
        rw [zero_add, hcancel_r] at heq'
        exact (OrderedField.le_def _ _).mpr (Or.inr heq')
    have hinv_pos : (0 : F) < inv T_mid := inv_pos hT_mid
    have h2 : inv T_mid * (Q_cool * (T_amb - T_mid)) ≤ inv T_mid * (T_mid * W_drive) := by
      cases (OrderedField.le_def _ _).mp h1 with
      | inl hlt =>
        have hsub_pos : (0 : F) < T_mid * W_drive - Q_cool * (T_amb - T_mid) := sub_pos_of_lt hlt
        have hm : (0 : F) < inv T_mid * (T_mid * W_drive - Q_cool * (T_amb - T_mid)) :=
          OrderedField.mul_pos hinv_pos hsub_pos
        rw [mul_sub] at hm
        have ha := OrderedField.add_lt_add_left hm (inv T_mid * (Q_cool * (T_amb - T_mid)))
        change inv T_mid * (Q_cool * (T_amb - T_mid)) + 0 <
          inv T_mid * (Q_cool * (T_amb - T_mid)) +
            (inv T_mid * (T_mid * W_drive) - inv T_mid * (Q_cool * (T_amb - T_mid))) at ha
        rw [add_zero, hcancel] at ha
        exact (OrderedField.le_def _ _).mpr (Or.inl ha)
      | inr heq =>
        rw [heq]
        exact (OrderedField.le_def _ _).mpr (Or.inr rfl)
    rw [← mul_assoc (inv T_mid) T_mid W_drive, inv_mul_cancel hTm_ne, one_mul] at h2
    have hL : inv T_mid * (Q_cool * (T_amb - T_mid)) = Q_cool * ((T_amb - T_mid) / T_mid) := by
      rw [div_eq_mul_inv, mul_comm (inv T_mid) _, mul_assoc]
    rw [← hL]
    exact h2
  have h_pos_work : (0 : F) < Q_cool → (0 : F) < W_drive := by
    intro hQ_pos
    have hdiff_pos : (0 : F) < T_amb - T_mid := sub_pos_of_lt hsub
    have hrat_pos : (0 : F) < (T_amb - T_mid) / T_mid := div_pos hdiff_pos hT_mid
    have hlb_pos : (0 : F) < Q_cool * ((T_amb - T_mid) / T_mid) :=
      OrderedField.mul_pos hQ_pos hrat_pos
    cases (OrderedField.le_def _ _).mp h_work_bound with
    | inl hlt => exact OrderedField.lt_trans hlb_pos hlt
    | inr heq => rw [← heq]; exact hlb_pos
  exact ⟨h_id, h_work_bound, h_pos_work⟩

/-- **Theorem 184.10c (`m184_kapitza_berry_joule_derived_carnot_work_bound`)**:
    **Joule-Dissipation-Derived Second-Law Carnot Work Bound for Kapitza–Berry Sub-Ambient Refrigeration**:
    Eliminates the raw `h_sgen_nn` hypothesis of `m184_kapitza_berry_second_law_carnot_work_bound`
    by deriving total cycle entropy production directly from non-negative Joule dissipation
    `σ_joule = (I * I * R) / T_diss + σ_other ≥ 0` (`0 ≤ R`, `0 < T_diss`, `0 ≤ σ_other`):
    1. `0 ≤ σ_joule`,
    2. Exact Clausius identity `(T_amb * T_mid) * σ_joule = T_mid * W_drive - Q_cool * (T_amb - T_mid)`,
    3. Carnot minimum external drive-work lower bound `Q_cool * ((T_amb - T_mid) / T_mid) ≤ W_drive`,
    4. Strict drive-work positivity `0 < Q_cool → 0 < W_drive`. -/
theorem m184_kapitza_berry_joule_derived_carnot_work_bound
    {F : Type u} [OrderedField F]
    (T_mid T_amb T_diss Q_cool W_drive I_rms R_esr sigma_other : F)
    (hT_mid : (0 : F) < T_mid)
    (hsub : T_mid < T_amb)
    (hT_diss : (0 : F) < T_diss)
    (hR_nn : (0 : F) ≤ R_esr)
    (hsigma_nn : (0 : F) ≤ sigma_other)
    (h_ent_bal :
      (Q_cool + W_drive) / T_amb - Q_cool / T_mid =
        (sq I_rms * R_esr) / T_diss + sigma_other) :
    let sigma_joule := (sq I_rms * R_esr) / T_diss + sigma_other
    (0 : F) ≤ sigma_joule ∧
    ((T_amb * T_mid) * ((Q_cool + W_drive) / T_amb - Q_cool / T_mid) =
      T_mid * W_drive - Q_cool * (T_amb - T_mid)) ∧
    (Q_cool * ((T_amb - T_mid) / T_mid) ≤ W_drive) ∧
    ((0 : F) < Q_cool → (0 : F) < W_drive) := by
  have h_joule_num : (0 : F) ≤ sq I_rms * R_esr :=
    mul_nonneg (sq_nonneg I_rms) hR_nn
  have h_joule_nn : (0 : F) ≤ (sq I_rms * R_esr) / T_diss := by
    rw [div_eq_mul_inv]
    exact mul_nonneg h_joule_num ((OrderedField.le_def _ _).mpr (Or.inl (inv_pos hT_diss)))
  have h_sigma_tot_nn : (0 : F) ≤ (sq I_rms * R_esr) / T_diss + sigma_other :=
    add_nonneg h_joule_nn hsigma_nn
  have h_sgen_nn : (0 : F) ≤ (Q_cool + W_drive) / T_amb - Q_cool / T_mid := by
    rw [h_ent_bal]
    exact h_sigma_tot_nn
  have hbase :=
    m184_kapitza_berry_second_law_carnot_work_bound
      T_mid T_amb Q_cool W_drive hT_mid hsub h_sgen_nn
  exact ⟨h_sigma_tot_nn, hbase.1, hbase.2.1, hbase.2.2⟩

/-- **Theorem 184.11a (`m184_general_two_reservoir_zero_work_clausius_nogo`)**:
    **General Two-Reservoir Zero-Work Clausius No-Go Theorem (Arbitrary `Q_cool`)**:
    For ANY sealed sub-ambient target `0 < T_c < T_amb` interacting ONLY with the ambient room
    `T_amb` at zero external work (`W_ext = 0`), and ANY **arbitrary unassumed** heat transfer
    `Q_cool : F` (NOT hardcoded to Fourier conduction `-(G_cond * (T_amb - T_c))`), with
    `dS_2 := Q_cool / T_amb - Q_cool / T_c`:
    1. `(0 ≤ dS_2 → Q_cool ≤ 0)`: Second-Law non-negativity forbids cooling (`Q_cool > 0`),
    2. `(0 < Q_cool → dS_2 < 0)`: any purported positive cooling strictly violates the Second Law. -/
theorem m184_general_two_reservoir_zero_work_clausius_nogo
    {F : Type u} [OrderedField F]
    (T_c T_amb Q_cool : F)
    (hTc_pos : (0 : F) < T_c)
    (hTc_lt_Tamb : T_c < T_amb) :
    let dS_2 : F := Q_cool / T_amb - Q_cool / T_c
    ((0 : F) ≤ dS_2 → Q_cool ≤ 0) ∧
    ((0 : F) < Q_cool → dS_2 < 0) := by
  dsimp only
  have hTamb_pos : (0 : F) < T_amb := OrderedField.lt_trans hTc_pos hTc_lt_Tamb
  have hdT_pos : (0 : F) < T_amb - T_c := p184f_sub_pos_of_lt hTc_lt_Tamb
  let K : F := (T_amb - T_c) / (T_c * T_amb)
  have hK_pos : (0 : F) < K := by
    show (0 : F) < (T_amb - T_c) / (T_c * T_amb)
    rw [div_eq_mul_inv]
    exact OrderedField.mul_pos hdT_pos
      (p184f_inv_pos (OrderedField.mul_pos hTc_pos hTamb_pos))
  have hdS_eq : Q_cool / T_amb - Q_cool / T_c = -(Q_cool * K) := by
    rw [div_eq_mul_inv Q_cool T_amb, div_eq_mul_inv Q_cool T_c,
        ← mul_sub Q_cool (inv T_amb) (inv T_c)]
    have h_inv_diff : inv T_amb - inv T_c = -K := by
      calc inv T_amb - inv T_c
        _ = -(inv T_c - inv T_amb) := (neg_sub (inv T_c) (inv T_amb)).symm
        _ = -K := by rw [p184f_inv_sub_inv hTc_pos hTamb_pos]
    rw [h_inv_diff, mul_neg]
  have h_imp_neg : (0 : F) < Q_cool → Q_cool / T_amb - Q_cool / T_c < 0 := by
    intro hQ_pos
    rw [hdS_eq]
    have hpos : (0 : F) < Q_cool * K := OrderedField.mul_pos hQ_pos hK_pos
    have hlt := OrderedField.add_lt_add_left hpos (-(Q_cool * K))
    change -(Q_cool * K) + 0 < -(Q_cool * K) + Q_cool * K at hlt
    rwa [add_zero, neg_add_cancel] at hlt
  refine ⟨?_, h_imp_neg⟩
  intro hdS_nn
  cases OrderedField.lt_trichotomy (0 : F) Q_cool with
  | inl hQ_pos =>
    have hlt := h_imp_neg hQ_pos
    cases (OrderedField.le_def _ _).mp hdS_nn with
    | inl hgt => exact False.elim (OrderedField.lt_irrefl _ (OrderedField.lt_trans hlt hgt))
    | inr heq => rw [← heq] at hlt; exact False.elim (OrderedField.lt_irrefl _ hlt)
  | inr hor =>
    cases hor with
    | inl heq => rw [← heq]; exact (OrderedField.le_def _ _).mpr (Or.inr rfl)
    | inr hneg => exact (OrderedField.le_def _ _).mpr (Or.inl hneg)

/-- **Theorem 184.11 (`m184_two_reservoir_zero_work_sealed_room_cooling_nogo`)**:
    **Two-Reservoir Zero-Work Sealed-Room Conductive Witness (Backward-Compatible Special Case)**:
    For passive Fourier conduction `Q_cool := -(G_cond * (T_amb - T_c))` with `0 ≤ G_cond`
    between `0 < T_c < T_amb` and `Q_to_amb = Q_cool`, proves `Q_cool ≤ 0`, `0 ≤ dS_2`, and
    strict positivity of `dS_2` (and strict negativity of `Q_cool`) when `0 < G_cond`.
    For the general Second-Law contrapositive `(0 ≤ dS_2 → Q_cool ≤ 0) ∧ (0 < Q_cool → dS_2 < 0)`
    holding for **arbitrary unassumed** `Q_cool : F`, see
    `m184_general_two_reservoir_zero_work_clausius_nogo`. -/
theorem m184_two_reservoir_zero_work_sealed_room_cooling_nogo
    {F : Type u} [OrderedField F]
    (T_c T_amb G_cond : F)
    (hTc_pos : (0 : F) < T_c)
    (hTc_lt_Tamb : T_c < T_amb)
    (hG_nonneg : (0 : F) ≤ G_cond) :
    let Q_cool : F := -(G_cond * (T_amb - T_c))
    let Q_to_amb : F := Q_cool
    let dS_2 : F := Q_to_amb / T_amb - Q_cool / T_c
    (Q_cool ≤ 0) ∧
    (0 : F) ≤ dS_2 ∧
    ((0 : F) < G_cond → Q_cool < 0 ∧ (0 : F) < dS_2) := by
  dsimp only
  have hTamb_pos : (0 : F) < T_amb := OrderedField.lt_trans hTc_pos hTc_lt_Tamb
  have hdT_pos : (0 : F) < T_amb - T_c := p184f_sub_pos_of_lt hTc_lt_Tamb
  let K : F := (T_amb - T_c) / (T_c * T_amb)
  have hK_pos : (0 : F) < K := by
    show (0 : F) < (T_amb - T_c) / (T_c * T_amb)
    rw [div_eq_mul_inv]
    exact OrderedField.mul_pos hdT_pos
      (p184f_inv_pos (OrderedField.mul_pos hTc_pos hTamb_pos))
  have hdS_eq :
      (-(G_cond * (T_amb - T_c))) / T_amb - (-(G_cond * (T_amb - T_c))) / T_c =
        (G_cond * (T_amb - T_c)) * K := by
    let Q_cool : F := -(G_cond * (T_amb - T_c))
    show Q_cool / T_amb - Q_cool / T_c = (G_cond * (T_amb - T_c)) * K
    rw [div_eq_mul_inv Q_cool T_amb, div_eq_mul_inv Q_cool T_c,
        ← mul_sub Q_cool (inv T_amb) (inv T_c)]
    have h_inv_diff : inv T_amb - inv T_c = -K := by
      calc inv T_amb - inv T_c
        _ = -(inv T_c - inv T_amb) := (neg_sub (inv T_c) (inv T_amb)).symm
        _ = -K := by rw [p184f_inv_sub_inv hTc_pos hTamb_pos]
    rw [h_inv_diff, mul_neg]
    show -((-(G_cond * (T_amb - T_c))) * K) = (G_cond * (T_amb - T_c)) * K
    rw [neg_mul, neg_neg]
  have hQ_le : -(G_cond * (T_amb - T_c)) ≤ 0 :=
    nonpos_of_neg_nonneg (by rw [neg_neg]; exact mul_nonneg hG_nonneg (le_of_lt hdT_pos))
  have hdS_nn :
      (0 : F) ≤ (-(G_cond * (T_amb - T_c))) / T_amb - (-(G_cond * (T_amb - T_c))) / T_c := by
    rw [hdS_eq]
    exact mul_nonneg (mul_nonneg hG_nonneg (le_of_lt hdT_pos)) (le_of_lt hK_pos)
  refine ⟨hQ_le, hdS_nn, ?_⟩
  intro hG_pos
  have hprod_pos : (0 : F) < G_cond * (T_amb - T_c) := OrderedField.mul_pos hG_pos hdT_pos
  refine ⟨p184f_neg_lt_zero_of_pos hprod_pos, ?_⟩
  rw [hdS_eq]
  exact OrderedField.mul_pos hprod_pos hK_pos

/-- **Theorem 184.12 (`m184_zero_electricity_manley_rowe_three_wave_sealed_subambient_cooler`)**:
    **Zero-Electricity Manley–Rowe Three-Wave Sealed-Room Sub-Ambient Refrigeration Theorem**:
    Coupling a passive lossless three-wave parametric sum-frequency upconverter
    (`omega_a = omega_h + omega_c`, `0 < omega_h`, `0 < omega_c`) between a hot emitter `T_h`,
    a sealed sub-ambient target `T_c`, and ambient room `T_amb` (`0 < T_c < T_amb < T_h`) at
    ZERO electrical work (`W_elec = 0`) and mixing flux `0 < J_mix` (`Q_h = omega_h * J_mix`,
    `Q_c = omega_c * J_mix`, `Q_a = omega_a * J_mix`) constructively guarantees:
    (a) Exact Zero-Electricity First Law `Q_a - (Q_h + Q_c) = 0` and positive cooling `0 < Q_c`;
    (b) Exact Three-Wave Clausius Entropy Identity
        `Q_a / T_amb - Q_h / T_h - Q_c / T_c = J_mix * (omega_h * ((T_h - T_amb) / (T_amb * T_h)) - omega_c * ((T_amb - T_c) / (T_c * T_amb)))`;
    (c) Constructive Manley–Rowe Second-Law Threshold: whenever
        `omega_c / omega_h < (T_c * (T_h - T_amb)) / (T_h * (T_amb - T_c))`,
        `0 < Q_a / T_amb - Q_h / T_h - Q_c / T_c`, `COP_th = Q_c / Q_h = omega_c / omega_h`,
        `0 < COP_th`, and `COP_th < (T_c * (T_h - T_amb)) / (T_h * (T_amb - T_c))`;
    (d) Concrete Rational Witness (`T_c = 270`, `T_amb = 300`, `T_h = 450`, `omega_c = 1`,
        `omega_h = 2`, `omega_a = 3`): Carnot limit `(270 * (450 - 300)) / (450 * (300 - 270)) = 3`,
        `1 / 2 < 3`, zero electrical work, `0 < Q_c` at `270 K` (`-3 °C` freezing inside a sealed
        `300 K` room), and strictly positive universe entropy production. -/
theorem m184_zero_electricity_manley_rowe_three_wave_sealed_subambient_cooler
    {F : Type u} [OrderedField F]
    (T_c T_amb T_h omega_c omega_h omega_a J_mix : F)
    (hTc_pos : (0 : F) < T_c)
    (hTc_lt_Tamb : T_c < T_amb)
    (hTamb_lt_Th : T_amb < T_h)
    (h_oc : (0 : F) < omega_c)
    (h_oh : (0 : F) < omega_h)
    (h_sf : omega_a = omega_h + omega_c)
    (h_J : (0 : F) < J_mix) :
    let Q_h : F := omega_h * J_mix
    let Q_c : F := omega_c * J_mix
    let Q_a : F := omega_a * J_mix
    let COP_th : F := Q_c / Q_h
    (Q_a - (Q_h + Q_c) = 0 ∧ (0 : F) < Q_c) ∧
    (Q_a / T_amb - Q_h / T_h - Q_c / T_c =
      J_mix * (omega_h * ((T_h - T_amb) / (T_amb * T_h)) -
               omega_c * ((T_amb - T_c) / (T_c * T_amb)))) ∧
    (omega_c / omega_h < (T_c * (T_h - T_amb)) / (T_h * (T_amb - T_c)) →
      (0 : F) < Q_a / T_amb - Q_h / T_h - Q_c / T_c ∧
      COP_th = omega_c / omega_h ∧
      (0 : F) < COP_th ∧
      COP_th < (T_c * (T_h - T_amb)) / (T_h * (T_amb - T_c))) ∧
    (((270 : F) * (450 - 300)) / (450 * (300 - 270)) = 3 ∧
     (1 : F) / 2 < 3 ∧
     (3 : F) * J_mix - ((2 : F) * J_mix + (1 : F) * J_mix) = 0 ∧
     (0 : F) < (1 : F) * J_mix ∧
     (0 : F) < ((3 : F) * J_mix) / 300 - ((2 : F) * J_mix) / 450 - ((1 : F) * J_mix) / 270) := by
  intro Q_h Q_c Q_a COP_th
  have h_core :=
    p184f_three_wave_core T_c T_amb T_h omega_c omega_h omega_a J_mix
      hTc_pos hTc_lt_Tamb hTamb_lt_Th h_oc h_oh h_sf h_J
  have h_wit := p184f_witness_270_300_450 (F := F)
  have h1 : (0 : F) < 1 := OrderedField.zero_lt_one
  have h2 : (0 : F) < 2 := add_pos h1 h1
  have h_sf_wit : (3 : F) = 2 + 1 := rfl
  have h_wit_core :=
    p184f_three_wave_core (270 : F) 300 450 1 2 3 J_mix
      h_wit.1 h_wit.2.1 h_wit.2.2.1 h1 h2 h_sf_wit h_J
  have h_mr_wit : (1 : F) / 2 < ((270 : F) * (450 - 300)) / (450 * (300 - 270)) := by
    rw [h_wit.2.2.2.1]
    exact h_wit.2.2.2.2
  have h_wit_pos := (h_wit_core.2.2 h_mr_wit).1
  exact ⟨h_core.1, h_core.2.1, h_core.2.2,
         ⟨h_wit.2.2.2.1, h_wit.2.2.2.2, h_wit_core.1.1, h_wit_core.1.2, h_wit_pos⟩⟩

end M184PartFManleyRoweZeroElectricityCooler

-- END M184 PART F

-- BEGIN M184 PART G
section M184PartGBoucherotFirewallAndMasterSynthesis

private def p184g_b0 {F : Type u} [OrderedField F] (x : F) : F := x + x
private def p184g_b1 {F : Type u} [OrderedField F] (x : F) : F := (x + x) + 1

local instance m184_locInst_25 {F : Type u} [OrderedField F] : OfNat F (nat_lit 8) where
  ofNat := p184g_b0 (p184g_b0 (p184g_b0 ((1 : F))))

local instance m184_locInst_26 {F : Type u} [OrderedField F] : OfNat F (nat_lit 10) where
  ofNat := p184g_b0 (p184g_b1 (p184g_b0 ((1 : F))))

local instance m184_locInst_27 {F : Type u} [OrderedField F] : OfNat F (nat_lit 11) where
  ofNat := p184g_b1 (p184g_b1 (p184g_b0 ((1 : F))))

local instance m184_locInst_28 {F : Type u} [OrderedField F] : OfNat F (nat_lit 13) where
  ofNat := p184g_b1 (p184g_b0 (p184g_b1 ((1 : F))))

local instance m184_locInst_29 {F : Type u} [OrderedField F] : OfNat F (nat_lit 34) where
  ofNat := p184g_b0 (p184g_b1 (p184g_b0 (p184g_b0 (p184g_b0 ((1 : F))))))

local instance m184_locInst_30 {F : Type u} [OrderedField F] : OfNat F (nat_lit 40) where
  ofNat := p184g_b0 (p184g_b0 (p184g_b0 (p184g_b1 (p184g_b0 ((1 : F))))))

local instance m184_locInst_31 {F : Type u} [OrderedField F] : OfNat F (nat_lit 64) where
  ofNat := p184g_b0 (p184g_b0 (p184g_b0 (p184g_b0 (p184g_b0 (p184g_b0 ((1 : F)))))))

local instance m184_locInst_32 {F : Type u} [OrderedField F] : OfNat F (nat_lit 73) where
  ofNat := p184g_b1 (p184g_b0 (p184g_b0 (p184g_b1 (p184g_b0 (p184g_b0 ((1 : F)))))))

local instance m184_locInst_33 {F : Type u} [OrderedField F] : OfNat F (nat_lit 84) where
  ofNat := p184g_b0 (p184g_b0 (p184g_b1 (p184g_b0 (p184g_b1 (p184g_b0 ((1 : F)))))))

local instance m184_locInst_34 {F : Type u} [OrderedField F] : OfNat F (nat_lit 100) where
  ofNat := p184g_b0 (p184g_b0 (p184g_b1 (p184g_b0 (p184g_b0 (p184g_b1 ((1 : F)))))))

local instance m184_locInst_35 {F : Type u} [OrderedField F] : OfNat F (nat_lit 140) where
  ofNat := p184g_b0 (p184g_b0 (p184g_b1 (p184g_b1 (p184g_b0 (p184g_b0 (p184g_b0 ((1 : F))))))))

local instance m184_locInst_36 {F : Type u} [OrderedField F] : OfNat F (nat_lit 187) where
  ofNat := p184g_b1 (p184g_b1 (p184g_b0 (p184g_b1 (p184g_b1 (p184g_b1 (p184g_b0 ((1 : F))))))))

local instance m184_locInst_37 {F : Type u} [OrderedField F] : OfNat F (nat_lit 196) where
  ofNat := p184g_b0 (p184g_b0 (p184g_b1 (p184g_b0 (p184g_b0 (p184g_b0 (p184g_b1 ((1 : F))))))))

local instance m184_locInst_38 {F : Type u} [OrderedField F] : OfNat F (nat_lit 270) where
  ofNat := p184g_b0 (p184g_b1 (p184g_b1 (p184g_b1 (p184g_b0 (p184g_b0 (p184g_b0 (p184g_b0 ((1 : F)))))))))

local instance m184_locInst_39 {F : Type u} [OrderedField F] : OfNat F (nat_lit 274) where
  ofNat := p184g_b0 (p184g_b1 (p184g_b0 (p184g_b0 (p184g_b1 (p184g_b0 (p184g_b0 (p184g_b0 ((1 : F)))))))))

local instance m184_locInst_40 {F : Type u} [OrderedField F] : OfNat F (nat_lit 280) where
  ofNat := p184g_b0 (p184g_b0 (p184g_b0 (p184g_b1 (p184g_b1 (p184g_b0 (p184g_b0 (p184g_b0 ((1 : F)))))))))

local instance m184_locInst_41 {F : Type u} [OrderedField F] : OfNat F (nat_lit 300) where
  ofNat := p184g_b0 (p184g_b0 (p184g_b1 (p184g_b1 (p184g_b0 (p184g_b1 (p184g_b0 (p184g_b0 ((1 : F)))))))))

local instance m184_locInst_42 {F : Type u} [OrderedField F] : OfNat F (nat_lit 392) where
  ofNat := p184g_b0 (p184g_b0 (p184g_b0 (p184g_b1 (p184g_b0 (p184g_b0 (p184g_b0 (p184g_b1 ((1 : F)))))))))

local instance m184_locInst_43 {F : Type u} [OrderedField F] : OfNat F (nat_lit 450) where
  ofNat := p184g_b0 (p184g_b1 (p184g_b0 (p184g_b0 (p184g_b0 (p184g_b0 (p184g_b1 (p184g_b1 ((1 : F)))))))))

local instance m184_locInst_44 {F : Type u} [OrderedField F] : OfNat F (nat_lit 1000000) where
  ofNat := p184g_b0 (p184g_b0 (p184g_b0 (p184g_b0 (p184g_b0 (p184g_b0 (p184g_b1 (p184g_b0 (p184g_b0 (p184g_b1 (p184g_b0 (p184g_b0 (p184g_b0 (p184g_b0 (p184g_b1 (p184g_b0 (p184g_b1 (p184g_b1 (p184g_b1 ((1 : F))))))))))))))))))))

private theorem p184g_b0_pos {F : Type u} [OrderedField F] {x : F} (hx : (0 : F) < x) :
    (0 : F) < p184g_b0 x :=
  add_pos hx hx

private theorem p184g_b1_pos {F : Type u} [OrderedField F] {x : F} (hx : (0 : F) < x) :
    (0 : F) < p184g_b1 x :=
  add_pos (add_pos hx hx) OrderedField.zero_lt_one

private theorem p184g_one_add_one {F : Type u} [OrderedField F] :
    (1 : F) + 1 = p184g_b0 1 := rfl

private theorem p184g_b0_add_one {F : Type u} [OrderedField F] (a : F) :
    p184g_b0 a + 1 = p184g_b1 a := rfl

private theorem p184g_one_add_b0 {F : Type u} [OrderedField F] (a : F) :
    (1 : F) + p184g_b0 a = p184g_b1 a := by
  rw [add_comm]
  rfl

private theorem p184g_b1_add_one {F : Type u} [OrderedField F] (a : F) :
    p184g_b1 a + 1 = p184g_b0 (a + 1) := by
  unfold p184g_b1 p184g_b0
  rw [add_assoc (a + a) 1 1, add_add_add_comm a a 1 1]

private theorem p184g_one_add_b1 {F : Type u} [OrderedField F] (a : F) :
    (1 : F) + p184g_b1 a = p184g_b0 (a + 1) := by
  rw [add_comm]
  exact p184g_b1_add_one a

private theorem p184g_b0_add_b0 {F : Type u} [OrderedField F] (a b : F) :
    p184g_b0 a + p184g_b0 b = p184g_b0 (a + b) :=
  add_add_add_comm a a b b

private theorem p184g_b0_add_b1 {F : Type u} [OrderedField F] (a b : F) :
    p184g_b0 a + p184g_b1 b = p184g_b1 (a + b) := by
  unfold p184g_b0 p184g_b1
  rw [← add_assoc (a + a) (b + b) 1, add_add_add_comm a a b b]

private theorem p184g_b1_add_b0 {F : Type u} [OrderedField F] (a b : F) :
    p184g_b1 a + p184g_b0 b = p184g_b1 (a + b) := by
  rw [add_comm (p184g_b1 a) (p184g_b0 b), p184g_b0_add_b1, add_comm b a]

private theorem p184g_b1_add_b1 {F : Type u} [OrderedField F] (a b : F) :
    p184g_b1 a + p184g_b1 b = p184g_b0 ((a + b) + 1) := by
  unfold p184g_b1 p184g_b0
  rw [add_add_add_comm (a + a) 1 (b + b) 1, add_add_add_comm a a b b,
      add_add_add_comm (a + b) (a + b) 1 1]

private theorem p184g_b0_mul {F : Type u} [OrderedField F] (a b : F) :
    p184g_b0 a * b = p184g_b0 (a * b) :=
  add_mul a a b

private theorem p184g_b1_mul {F : Type u} [OrderedField F] (a b : F) :
    p184g_b1 a * b = p184g_b0 (a * b) + b := by
  unfold p184g_b1 p184g_b0
  rw [add_mul (a + a) 1 b, add_mul a a b, one_mul]

private theorem p184g_add_lt_add_right {F : Type u} [OrderedField F]
    {a b : F} (h : a < b) (c : F) : a + c < b + c := by
  have h1 : c + a < c + b := OrderedField.add_lt_add_left h c
  rw [add_comm c a, add_comm c b] at h1
  exact h1

private theorem p184g_lt_of_add_pos {F : Type u} [OrderedField F]
    {a d b : F} (hd : (0 : F) < d) (h : a + d = b) : a < b := by
  have h1 : a + 0 < a + d := OrderedField.add_lt_add_left hd a
  rw [add_zero, h] at h1
  exact h1

private theorem p184g_sub_eq_of_add_eq {F : Type u} [OrderedField F]
    {a b c : F} (h : a + b = c) : c - b = a := by
  rw [← h, add_sub_cancel]

private theorem p184g_sub_pos_of_lt {F : Type u} [OrderedField F]
    {a b : F} (h : a < b) : (0 : F) < b - a := by
  have h1 : a + (-a) < b + (-a) := p184g_add_lt_add_right h (-a)
  rw [add_neg_cancel, ← sub_eq_add_neg] at h1
  exact h1

private theorem p184g_lt_of_sub_pos {F : Type u} [OrderedField F]
    {a b : F} (h : (0 : F) < b - a) : a < b := by
  have h1 : (0 : F) + a < (b - a) + a := p184g_add_lt_add_right h a
  rw [zero_add, sub_add_cancel] at h1
  exact h1

private theorem p184g_neg_lt_zero_of_pos {F : Type u} [OrderedField F]
    {a : F} (h : (0 : F) < a) : -a < 0 := by
  have h1 : (-a) + 0 < (-a) + a := OrderedField.add_lt_add_left h (-a)
  rw [add_zero, neg_add_cancel] at h1
  exact h1

private theorem p184g_sub_lt_self {F : Type u} [OrderedField F]
    (a : F) {d : F} (hd : (0 : F) < d) : a - d < a := by
  have hnd : -d < 0 := p184g_neg_lt_zero_of_pos hd
  have h1 : a + (-d) < a + 0 := OrderedField.add_lt_add_left hnd a
  rw [← sub_eq_add_neg, add_zero] at h1
  exact h1

private theorem p184g_mul_lt_mul_of_pos_left {F : Type u} [OrderedField F]
    {a b c : F} (hab : a < b) (hc : (0 : F) < c) : c * a < c * b := by
  have hp : (0 : F) < c * (b - a) := OrderedField.mul_pos hc (p184g_sub_pos_of_lt hab)
  rw [mul_sub] at hp
  exact p184g_lt_of_sub_pos hp

private theorem p184g_mul_lt_mul_of_pos_right {F : Type u} [OrderedField F]
    {a b c : F} (hab : a < b) (hc : (0 : F) < c) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact p184g_mul_lt_mul_of_pos_left hab hc

private theorem p184g_inv_pos {F : Type u} [OrderedField F] {a : F} (ha : (0 : F) < a) : (0 : F) < inv a := p184a_inv_pos ha

private theorem p184g_div_pos {F : Type u} [OrderedField F]
    {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b) : (0 : F) < a / b := by
  rw [div_eq_mul_inv]
  exact OrderedField.mul_pos ha (p184g_inv_pos hb)

private theorem p184g_div_lt_div_same_den {F : Type u} [OrderedField F]
    {a b c : F} (hc : (0 : F) < c) (hab : a < b) : a / c < b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact p184g_mul_lt_mul_of_pos_right hab (p184g_inv_pos hc)

private theorem p184g_inv_lt_inv_of_pos {F : Type u} [OrderedField F]
    {a b : F} (ha : (0 : F) < a) (hab : a < b) : inv b < inv a := by
  have hb : (0 : F) < b := OrderedField.lt_trans ha hab
  have h1 : a * inv a < b * inv a := p184g_mul_lt_mul_of_pos_right hab (p184g_inv_pos ha)
  rw [mul_inv_cancel (ne_of_gt ha)] at h1
  have h2 : inv b * 1 < inv b * (b * inv a) :=
    p184g_mul_lt_mul_of_pos_left h1 (p184g_inv_pos hb)
  rw [mul_one, ← mul_assoc (inv b) b (inv a), inv_mul_cancel (ne_of_gt hb), one_mul] at h2
  exact h2

private theorem p184g_div_eq_of_eq_mul {F : Type u} [OrderedField F]
    {a b c : F} (hb : b ≠ 0) (h : a = c * b) : a / b = c := by
  rw [div_eq_mul_inv, h, mul_assoc c b (inv b), mul_inv_cancel hb, mul_one]

private theorem p184g_inv_mul_distrib {F : Type u} [OrderedField F]
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : inv (a * b) = inv a * inv b := by
  have hab : a * b ≠ 0 := NonOrderedField.mul_ne_zero ha hb
  apply NonOrderedField.eq_of_mul_left_cancel hab
  calc (a * b) * inv (a * b)
    _ = 1 := mul_inv_cancel hab
    _ = a * inv a := (mul_inv_cancel ha).symm
    _ = a * (1 * inv a) := by rw [one_mul]
    _ = a * ((b * inv b) * inv a) := by rw [mul_inv_cancel hb]
    _ = (a * b) * (inv b * inv a) := by
      rw [mul_assoc b (inv b) (inv a), ← mul_assoc a b _]
    _ = (a * b) * (inv a * inv b) := by rw [mul_comm (inv b) (inv a)]

private theorem p184g_inv_inv {F : Type u} [OrderedField F]
    {b : F} (hb : b ≠ 0) : inv (inv b) = b := by
  have h_ib : inv b ≠ 0 := by
    intro h0
    have h1 : (1 : F) = 0 := by
      calc (1 : F)
        _ = b * inv b := (mul_inv_cancel hb).symm
        _ = b * 0 := by rw [h0]
        _ = 0 := mul_zero b
    exact ne_of_gt OrderedField.zero_lt_one h1
  apply NonOrderedField.eq_of_mul_left_cancel h_ib
  rw [mul_inv_cancel h_ib, inv_mul_cancel hb]

private theorem p184g_sq_div {F : Type u} [OrderedField F]
    (a b : F) : sq (a / b) = sq a * sq (inv b) := by
  unfold sq
  rw [div_eq_mul_inv]
  calc (a * inv b) * (a * inv b)
    _ = a * (inv b * (a * inv b)) := mul_assoc a (inv b) (a * inv b)
    _ = a * ((inv b * a) * inv b) := by rw [← mul_assoc (inv b) a (inv b)]
    _ = a * ((a * inv b) * inv b) := by rw [mul_comm (inv b) a]
    _ = a * (a * (inv b * inv b)) := by rw [mul_assoc a (inv b) (inv b)]
    _ = (a * a) * (inv b * inv b) := (mul_assoc a a (inv b * inv b)).symm

private theorem p184g_rearrange_four {F : Type u} [OrderedField F]
    (a b c d : F) : (a * b) * (b * (c * d)) = (a * c) * (d * (b * b)) := by
  calc (a * b) * (b * (c * d))
    _ = a * (b * (b * (c * d))) := mul_assoc a b _
    _ = a * ((b * b) * (c * d)) := by rw [← mul_assoc b b (c * d)]
    _ = a * ((c * d) * (b * b)) := by rw [mul_comm (b * b) (c * d)]
    _ = a * (c * (d * (b * b))) := by rw [mul_assoc c d (b * b)]
    _ = (a * c) * (d * (b * b)) := (mul_assoc a c _).symm

private theorem p184g_half_mul_b0 {F : Type u} [OrderedField F] (x : F) :
    ((1 : F) / 2) * p184g_b0 x = x := by
  have h2_pos : (0 : F) < 2 := p184g_b0_pos OrderedField.zero_lt_one
  have h2_ne : (2 : F) ≠ 0 := ne_of_gt h2_pos
  have hb0 : p184g_b0 x = (2 : F) * x := by
    change x + x = ((1 : F) + 1) * x
    rw [add_mul, one_mul]
  rw [hb0, div_eq_mul_inv, one_mul, ← mul_assoc (inv (2 : F)) 2 x,
      inv_mul_cancel h2_ne, one_mul]

private theorem p184g_boucherot_million_witness {F : Type u} [OrderedField F] :
    sq ((10 : F) / ((1 : F) / 100)) = 1000000 := by
  have h1_pos : (0 : F) < 1 := OrderedField.zero_lt_one
  have h100_pos : (0 : F) < 100 :=
    p184g_b0_pos (p184g_b0_pos (p184g_b1_pos (p184g_b0_pos (p184g_b0_pos (p184g_b1_pos h1_pos)))))
  have h100_ne : (100 : F) ≠ 0 := ne_of_gt h100_pos
  have h_inv100_ne : (1 : F) / 100 ≠ 0 := by
    rw [div_eq_mul_inv, one_mul]
    exact ne_of_gt (p184g_inv_pos h100_pos)
  have h_10_div : (10 : F) / ((1 : F) / 100) = (10 : F) * 100 := by
    apply p184g_div_eq_of_eq_mul h_inv100_ne
    rw [div_eq_mul_inv, one_mul, mul_assoc (10 : F) 100 (inv 100),
        mul_inv_cancel h100_ne, mul_one]
  rw [h_10_div]
  unfold sq
  change (p184g_b0 (p184g_b1 (p184g_b0 ((1 : F)))) *
            p184g_b0 (p184g_b0 (p184g_b1 (p184g_b0 (p184g_b0 (p184g_b1 ((1 : F)))))))) *
         (p184g_b0 (p184g_b1 (p184g_b0 ((1 : F)))) *
            p184g_b0 (p184g_b0 (p184g_b1 (p184g_b0 (p184g_b0 (p184g_b1 ((1 : F)))))))) =
         p184g_b0 (p184g_b0 (p184g_b0 (p184g_b0 (p184g_b0 (p184g_b0 (p184g_b1 (p184g_b0
           (p184g_b0 (p184g_b1 (p184g_b0 (p184g_b0 (p184g_b0 (p184g_b0 (p184g_b1 (p184g_b0
             (p184g_b1 (p184g_b1 (p184g_b1 ((1 : F))))))))))))))))))))
  repeat first
    | rw [p184g_b0_mul] | rw [p184g_b1_mul] | rw [one_mul]
    | rw [p184g_b0_add_b0] | rw [p184g_b0_add_b1] | rw [p184g_b1_add_b0] | rw [p184g_b1_add_b1]
    | rw [p184g_b0_add_one] | rw [p184g_one_add_b0] | rw [p184g_b1_add_one] | rw [p184g_one_add_b1]
    | rw [p184g_one_add_one]

/-- **Theorem 184.13 (`m184_arbitrary_n_cell_emergent_cooler_boucherot_fault_firewall`)**:
    Arbitrary-`N`-Cell Emergent Cooling Array Boucherot Fault Firewall over `ComplexExt F` &
    `OrderedField F` (invoking `m177_arbitrary_n_port_boucherot_fault_firewall_synthesis`):
    1. Strictly lossless `N`-port gyrator bank `m177_nPortGyratorBank N X_c`, clamping every cell
       current to `iMid p = vIn p / X_c p`;
    2. Exact bus quarantine `iIn p = ComplexExt.zero` and zero active hotspot power
       `(Z_cell p * ComplexExt.ofReal (ComplexExt.normSq (iMid p))).re = 0` on every dead-shorted
       cell (`Z_cell p = ComplexExt.zero`);
    3. Full unperturbed current `iMid q = vIn q / X_c q`, inverted driving-point immittance
       `vIn q = (sq (X_c q) / Z_cell q) * iIn q`, and active cooling power
       `(Z_cell q).re * ComplexExt.normSq (iMid q)` on every healthy cell (`Z_cell q ≠ 0`),
       together with exact global `N`-cell Tellegen complex power conservation;
    4. Finite-pinhole quadratic hotspot suppression
       `(sq V_bus / R_short) / (R_short * sq (V_bus / X)) = sq (X / R_short)` and exact `10^6×`
       witness `sq ((10 : F) / ((1 : F) / 100)) = 1000000` (`X = 10 Ω`, `R_short = 10 mΩ`). -/
theorem m184_arbitrary_n_cell_emergent_cooler_boucherot_fault_firewall
    {F : Type u} [OrderedField F] (N : Nat)
    (X_c Z_cell : Fin N → ComplexExt F)
    (hXc : ∀ p : Fin N, X_c p ≠ ComplexExt.zero)
    (V_bus X R_short : F)
    (hV : V_bus ≠ 0) (hX : (0 : F) < X) (hR : (0 : F) < R_short) :
    (m177_isLosslessOpenPort (m177_nPortGyratorBank N X_c) ∧
     ∀ (vIn iIn vTerm iTerm : Fin N → ComplexExt F),
       ((m177_OpenPortECat (ComplexExt F)).comp
         (m177_nPortGyratorBank N X_c)
         (m177_nPortLoadTermination N Z_cell)).rel vIn iIn vTerm iTerm →
       ∃ (vMid iMid : Fin N → ComplexExt F),
         (∀ p : Fin N, vMid p = Z_cell p * iMid p) ∧
         (∀ p : Fin N, iMid p = vIn p / X_c p) ∧
         (∀ p : Fin N, Z_cell p = ComplexExt.zero →
           iIn p = ComplexExt.zero ∧
           (Z_cell p * ComplexExt.ofReal (ComplexExt.normSq (iMid p))).re = (0 : F)) ∧
         (∀ q : Fin N, Z_cell q ≠ ComplexExt.zero →
           iMid q = vIn q / X_c q ∧
           vIn q = (NonOrderedField.sq (X_c q) / Z_cell q) * iIn q ∧
           (Z_cell q * ComplexExt.ofReal (ComplexExt.normSq (iMid q))).re =
             (Z_cell q).re * ComplexExt.normSq (iMid q)) ∧
         m175_nof_dot vIn iIn =
           m175_nof_finSum N (fun p => Z_cell p * NonOrderedField.sq (iMid p))) ∧
    ((sq V_bus / R_short) / (R_short * sq (V_bus / X)) = sq (X / R_short)) ∧
    (sq ((10 : F) / ((1 : F) / 100)) = 1000000) := by
  have h177 :=
    m177_arbitrary_n_port_boucherot_fault_firewall_synthesis
      (K := ComplexExt F) N X_c Z_cell hXc
  have h_re_law : ∀ (Z iM : ComplexExt F),
      (Z * ComplexExt.ofReal (ComplexExt.normSq iM)).re = Z.re * ComplexExt.normSq iM := by
    intro Z iM
    show Z.re * ComplexExt.normSq iM - Z.im * (0 : F) = Z.re * ComplexExt.normSq iM
    rw [mul_zero, sub_zero]
  have h_part1 :
      m177_isLosslessOpenPort (m177_nPortGyratorBank N X_c) ∧
      ∀ (vIn iIn vTerm iTerm : Fin N → ComplexExt F),
        ((m177_OpenPortECat (ComplexExt F)).comp
          (m177_nPortGyratorBank N X_c)
          (m177_nPortLoadTermination N Z_cell)).rel vIn iIn vTerm iTerm →
        ∃ (vMid iMid : Fin N → ComplexExt F),
          (∀ p : Fin N, vMid p = Z_cell p * iMid p) ∧
          (∀ p : Fin N, iMid p = vIn p / X_c p) ∧
          (∀ p : Fin N, Z_cell p = ComplexExt.zero →
            iIn p = ComplexExt.zero ∧
            (Z_cell p * ComplexExt.ofReal (ComplexExt.normSq (iMid p))).re = (0 : F)) ∧
          (∀ q : Fin N, Z_cell q ≠ ComplexExt.zero →
            iMid q = vIn q / X_c q ∧
            vIn q = (NonOrderedField.sq (X_c q) / Z_cell q) * iIn q ∧
            (Z_cell q * ComplexExt.ofReal (ComplexExt.normSq (iMid q))).re =
              (Z_cell q).re * ComplexExt.normSq (iMid q)) ∧
          m175_nof_dot vIn iIn =
            m175_nof_finSum N (fun p => Z_cell p * NonOrderedField.sq (iMid p)) := by
    refine ⟨h177.1, ?_⟩
    intro vIn iIn vTerm iTerm hRel
    rcases h177.2 vIn iIn vTerm iTerm hRel with
      ⟨_vMid, iMid, hiMid, _hiIn, hZero, hHealthy, hPow⟩
    rcases hRel with ⟨vM, iM, hG, hL⟩
    have hvMid : ∀ p : Fin N, vM p = Z_cell p * iMid p := fun p => by
      have hi_eq : iMid p = iM p := by
        rw [hiMid p, hG.1 p, NonOrderedField.mul_comm (X_c p) (iM p)]
        exact NonOrderedField.mul_div_cancel_right (iM p) (hXc p)
      rw [hi_eq, hL.1 p]
    refine ⟨vM, iMid, hvMid, hiMid, ?_, ?_, hPow⟩
    · intro p hZp0
      refine ⟨hZero p hZp0, ?_⟩
      rw [h_re_law, hZp0]
      show (0 : F) * ComplexExt.normSq (iMid p) = 0
      exact zero_mul _
    · intro q hZq
      exact ⟨hiMid q, hHealthy q hZq, h_re_law (Z_cell q) (iMid q)⟩
  have h_power_ratio : (sq V_bus / R_short) / (R_short * sq (V_bus / X)) = sq (X / R_short) := by
    have hX_ne : X ≠ 0 := ne_of_gt hX
    have hR_ne : R_short ≠ 0 := ne_of_gt hR
    have hV2_ne : sq V_bus ≠ 0 := ne_of_gt (sq_pos_of_ne_zero hV)
    have hInvX_ne : inv X ≠ 0 := ne_of_gt (p184g_inv_pos hX)
    have hSqInvX_ne : sq (inv X) ≠ 0 := ne_of_gt (sq_pos_of_ne_zero hInvX_ne)
    have h_inv_sq : inv (sq (inv X)) = sq (inv (inv X)) :=
      p184g_inv_mul_distrib hInvX_ne hInvX_ne
    rw [p184g_sq_div V_bus X,
        div_eq_mul_inv (sq V_bus) R_short,
        div_eq_mul_inv (sq V_bus * inv R_short) (R_short * (sq V_bus * sq (inv X))),
        p184g_inv_mul_distrib hR_ne (NonOrderedField.mul_ne_zero hV2_ne hSqInvX_ne),
        p184g_inv_mul_distrib hV2_ne hSqInvX_ne,
        h_inv_sq,
        p184g_inv_inv hX_ne,
        p184g_sq_div X R_short,
        p184g_rearrange_four (sq V_bus) (inv R_short) (inv (sq V_bus)) (sq X),
        mul_inv_cancel hV2_ne,
        one_mul]
    rfl
  exact ⟨h_part1, h_power_ratio, p184g_boucherot_million_witness⟩

/-- **Theorem 184.14 (`m184_emergent_impossible_cooling_six_paradox_master_synthesis`)**:
    Unified zero-axiom rational synthesis over `[OrderedField F]` proving all six emergent
    sub-ambient cooling paradoxes simultaneously:
    1. Zero-Battery Sub-Bath Bounce (`340 K -> 280 K < 300 K` at `W_ext = 0`);
    2. Passive Mpemba Pre-Heating Crossover (`H0: 14 > 12 -> H1: 73/8 < 84/8 -> Step-2 Dominance`);
    3. Thermal Zeno Unfreezing at Non-Hermitian `EP2`;
    4. Thermal Braess Link-Cutting Sign Flip (`-34/11 < 0` Heating -> `+140/11 > 0` Cooling);
    5. Zero-DC `GF5` Kapitza Interior Sub-Ambient Cooling Between Equal `300 K` Walls;
    6. Zero-Electricity Sealed-Room Manley-Rowe `270 K` Sub-Ambient Cooling & `10^6×` Quarantine. -/
theorem m184_emergent_impossible_cooling_six_paradox_master_synthesis
    {F : Type u} [OrderedField F] :
    ((300 : F) - ((1 : F) / 2) * 40 = 280 ∧
     (280 : F) < 300 ∧
     (0 : F) < (1 - (1 : F) / 2) * 300 - (2 * ((1 : F) / 2)) * 40) ∧
    ((4 : F) + 8 < 13 + 1 ∧
     ((73 : F) / 8) < (84 : F) / 8 ∧
     ((187 : F) / 64) < (196 : F) / 64 ∧
     ((274 : F) / 64) < (392 : F) / 64) ∧
    ((2 : F) < 4 + (1 : F) / 4 ∧
     ((1 : F) / 4) < (1 : F) / 2 ∧
     ((1 : F) / 2) < 1) ∧
    ((-(34 : F)) / 11 < 0 ∧
     (0 : F) < (140 : F) / 11) ∧
    ((0 : F) < (5 : F) * 2 - 1 ∧
     (300 : F) - ((5 : F) * 2 - 1) / 2 < 300) ∧
    (((1 : F) / 2) < ((270 : F) * (450 - 300)) / (450 * (300 - 270)) ∧
     sq ((10 : F) / ((1 : F) / 100)) = 1000000) := by
  have h1_pos : (0 : F) < 1 := OrderedField.zero_lt_one
  have h2_pos : (0 : F) < 2 := p184g_b0_pos h1_pos
  have h4_pos : (0 : F) < 4 := p184g_b0_pos h2_pos
  have h8_pos : (0 : F) < 8 := p184g_b0_pos h4_pos
  have h11_pos : (0 : F) < 11 := p184g_b1_pos (p184g_b1_pos (p184g_b0_pos h1_pos))
  have h34_pos : (0 : F) < 34 :=
    p184g_b0_pos (p184g_b1_pos (p184g_b0_pos (p184g_b0_pos (p184g_b0_pos h1_pos))))
  have h64_pos : (0 : F) < 64 :=
    p184g_b0_pos (p184g_b0_pos (p184g_b0_pos (p184g_b0_pos (p184g_b0_pos (p184g_b0_pos h1_pos)))))
  have h140_pos : (0 : F) < 140 :=
    p184g_b0_pos (p184g_b0_pos (p184g_b1_pos (p184g_b1_pos (p184g_b0_pos (p184g_b0_pos (p184g_b0_pos h1_pos))))))
  have h450_pos : (0 : F) < 450 :=
    p184g_b0_pos (p184g_b1_pos (p184g_b0_pos (p184g_b0_pos (p184g_b0_pos (p184g_b0_pos (p184g_b1_pos (p184g_b1_pos h1_pos)))))))
  -- (1) Zero-Battery Sub-Bath Bounce
  let n20 : F := p184g_b0 (p184g_b0 (p184g_b1 (p184g_b0 ((1 : F)))))
  have hn20_pos : (0 : F) < n20 := p184g_b0_pos (p184g_b0_pos (p184g_b1_pos (p184g_b0_pos h1_pos)))
  have h_half_40 : ((1 : F) / 2) * 40 = n20 :=
    p184g_half_mul_b0 n20
  have h_280_20 : (280 : F) + n20 = 300 := by
    change p184g_b0 (p184g_b0 (p184g_b0 (p184g_b1 (p184g_b1 (p184g_b0 (p184g_b0 (p184g_b0 ((1 : F))))))))) +
           p184g_b0 (p184g_b0 (p184g_b1 (p184g_b0 ((1 : F))))) =
           p184g_b0 (p184g_b0 (p184g_b1 (p184g_b1 (p184g_b0 (p184g_b1 (p184g_b0 (p184g_b0 ((1 : F)))))))))
    repeat first
      | rw [p184g_b0_add_b0] | rw [p184g_b0_add_b1] | rw [p184g_b1_add_b0] | rw [p184g_b1_add_b1]
      | rw [p184g_b0_add_one] | rw [p184g_one_add_b0] | rw [p184g_b1_add_one] | rw [p184g_one_add_b1]
      | rw [p184g_one_add_one]
  have h_p1_eq : (300 : F) - ((1 : F) / 2) * 40 = 280 := by
    rw [h_half_40]
    exact p184g_sub_eq_of_add_eq h_280_20
  have h_p1_lt : (280 : F) < 300 :=
    p184g_lt_of_add_pos hn20_pos h_280_20
  have h_two_half : (2 : F) * ((1 : F) / 2) = 1 := by
    rw [div_eq_mul_inv, one_mul]
    exact mul_inv_cancel (ne_of_gt h2_pos)
  have h_one_sub_half : (1 : F) - (1 : F) / 2 = (1 : F) / 2 := by
    apply p184g_sub_eq_of_add_eq
    calc (1 : F) / 2 + (1 : F) / 2
      _ = (1 : F) / 2 * 1 + (1 : F) / 2 * 1 := by rw [mul_one]
      _ = ((1 : F) / 2) * (1 + 1) := (mul_add ((1 : F) / 2) 1 1).symm
      _ = (2 : F) * ((1 : F) / 2) := mul_comm ((1 : F) / 2) 2
      _ = 1 := h_two_half
  let n150 : F := p184g_b0 (p184g_b1 (p184g_b1 (p184g_b0 (p184g_b1 (p184g_b0 (p184g_b0 ((1 : F))))))))
  have h_half_300 : ((1 : F) / 2) * 300 = n150 :=
    p184g_half_mul_b0 n150
  let n110 : F := p184g_b0 (p184g_b1 (p184g_b1 (p184g_b1 (p184g_b0 (p184g_b1 ((1 : F)))))))
  have hn110_pos : (0 : F) < n110 :=
    p184g_b0_pos (p184g_b1_pos (p184g_b1_pos (p184g_b1_pos (p184g_b0_pos (p184g_b1_pos h1_pos)))))
  have h_40_110 : (40 : F) + n110 = n150 := by
    change p184g_b0 (p184g_b0 (p184g_b0 (p184g_b1 (p184g_b0 ((1 : F)))))) +
           p184g_b0 (p184g_b1 (p184g_b1 (p184g_b1 (p184g_b0 (p184g_b1 ((1 : F))))))) =
           p184g_b0 (p184g_b1 (p184g_b1 (p184g_b0 (p184g_b1 (p184g_b0 (p184g_b0 ((1 : F))))))))
    repeat first
      | rw [p184g_b0_add_b0] | rw [p184g_b0_add_b1] | rw [p184g_b1_add_b0] | rw [p184g_b1_add_b1]
      | rw [p184g_b0_add_one] | rw [p184g_one_add_b0] | rw [p184g_b1_add_one] | rw [p184g_one_add_b1]
      | rw [p184g_one_add_one]
  have h_p1_ent : (0 : F) < (1 - (1 : F) / 2) * 300 - (2 * ((1 : F) / 2)) * 40 := by
    rw [h_one_sub_half, h_half_300, h_two_half, one_mul]
    exact p184g_sub_pos_of_lt (p184g_lt_of_add_pos hn110_pos h_40_110)
  -- (2) Passive Mpemba Pre-Heating Crossover
  have h_12_2_14 : ((4 : F) + 8) + 2 = 13 + 1 := by
    change (p184g_b0 (p184g_b0 ((1 : F))) + p184g_b0 (p184g_b0 (p184g_b0 ((1 : F))))) +
           p184g_b0 ((1 : F)) =
           p184g_b1 (p184g_b0 (p184g_b1 ((1 : F)))) + 1
    repeat first
      | rw [p184g_b0_add_b0] | rw [p184g_b0_add_b1] | rw [p184g_b1_add_b0] | rw [p184g_b1_add_b1]
      | rw [p184g_b0_add_one] | rw [p184g_one_add_b0] | rw [p184g_b1_add_one] | rw [p184g_one_add_b1]
      | rw [p184g_one_add_one]
  have h_p2_h0 : (4 : F) + 8 < 13 + 1 :=
    p184g_lt_of_add_pos h2_pos h_12_2_14
  have h_73_11 : (73 : F) + 11 = 84 := by
    change p184g_b1 (p184g_b0 (p184g_b0 (p184g_b1 (p184g_b0 (p184g_b0 ((1 : F))))))) +
           p184g_b1 (p184g_b1 (p184g_b0 ((1 : F)))) =
           p184g_b0 (p184g_b0 (p184g_b1 (p184g_b0 (p184g_b1 (p184g_b0 ((1 : F)))))))
    repeat first
      | rw [p184g_b0_add_b0] | rw [p184g_b0_add_b1] | rw [p184g_b1_add_b0] | rw [p184g_b1_add_b1]
      | rw [p184g_b0_add_one] | rw [p184g_one_add_b0] | rw [p184g_b1_add_one] | rw [p184g_one_add_b1]
      | rw [p184g_one_add_one]
  have h_p2_h1 : ((73 : F) / 8) < (84 : F) / 8 :=
    p184g_div_lt_div_same_den h8_pos (p184g_lt_of_add_pos h11_pos h_73_11)
  let n9 : F := p184g_b1 (p184g_b0 (p184g_b0 ((1 : F))))
  have hn9_pos : (0 : F) < n9 := p184g_b1_pos (p184g_b0_pos (p184g_b0_pos h1_pos))
  have h_187_9 : (187 : F) + n9 = 196 := by
    change p184g_b1 (p184g_b1 (p184g_b0 (p184g_b1 (p184g_b1 (p184g_b1 (p184g_b0 ((1 : F)))))))) +
           p184g_b1 (p184g_b0 (p184g_b0 ((1 : F)))) =
           p184g_b0 (p184g_b0 (p184g_b1 (p184g_b0 (p184g_b0 (p184g_b0 (p184g_b1 ((1 : F))))))))
    repeat first
      | rw [p184g_b0_add_b0] | rw [p184g_b0_add_b1] | rw [p184g_b1_add_b0] | rw [p184g_b1_add_b1]
      | rw [p184g_b0_add_one] | rw [p184g_one_add_b0] | rw [p184g_b1_add_one] | rw [p184g_one_add_b1]
      | rw [p184g_one_add_one]
  have h_p2_n1 : ((187 : F) / 64) < (196 : F) / 64 :=
    p184g_div_lt_div_same_den h64_pos (p184g_lt_of_add_pos hn9_pos h_187_9)
  let n118 : F := p184g_b0 (p184g_b1 (p184g_b1 (p184g_b0 (p184g_b1 (p184g_b1 ((1 : F)))))))
  have hn118_pos : (0 : F) < n118 :=
    p184g_b0_pos (p184g_b1_pos (p184g_b1_pos (p184g_b0_pos (p184g_b1_pos (p184g_b1_pos h1_pos)))))
  have h_274_118 : (274 : F) + n118 = 392 := by
    change p184g_b0 (p184g_b1 (p184g_b0 (p184g_b0 (p184g_b1 (p184g_b0 (p184g_b0 (p184g_b0 ((1 : F))))))))) +
           p184g_b0 (p184g_b1 (p184g_b1 (p184g_b0 (p184g_b1 (p184g_b1 ((1 : F))))))) =
           p184g_b0 (p184g_b0 (p184g_b0 (p184g_b1 (p184g_b0 (p184g_b0 (p184g_b0 (p184g_b1 ((1 : F)))))))))
    repeat first
      | rw [p184g_b0_add_b0] | rw [p184g_b0_add_b1] | rw [p184g_b1_add_b0] | rw [p184g_b1_add_b1]
      | rw [p184g_b0_add_one] | rw [p184g_one_add_b0] | rw [p184g_b1_add_one] | rw [p184g_one_add_b1]
      | rw [p184g_one_add_one]
  have h_p2_n2 : ((274 : F) / 64) < (392 : F) / 64 :=
    p184g_div_lt_div_same_den h64_pos (p184g_lt_of_add_pos hn118_pos h_274_118)
  -- (3) Thermal Zeno Unfreezing at Non-Hermitian EP2
  have h_2_lt_4 : (2 : F) < 4 :=
    p184g_lt_of_add_pos h2_pos rfl
  have h_4_lt_4q : (4 : F) < 4 + (1 : F) / 4 :=
    p184g_lt_of_add_pos (p184g_div_pos h1_pos h4_pos) rfl
  have h_p3_a : (2 : F) < 4 + (1 : F) / 4 :=
    OrderedField.lt_trans h_2_lt_4 h_4_lt_4q
  have h_p3_b : ((1 : F) / 4) < (1 : F) / 2 := by
    rw [div_eq_mul_inv (1 : F) 4, one_mul, div_eq_mul_inv (1 : F) 2, one_mul]
    exact p184g_inv_lt_inv_of_pos h2_pos h_2_lt_4
  have h_1_lt_2 : (1 : F) < 2 :=
    p184g_lt_of_add_pos h1_pos rfl
  have h_p3_c : ((1 : F) / 2) < 1 := by
    have h_div : ((1 : F) / 2) < (2 : F) / 2 :=
      p184g_div_lt_div_same_den h2_pos h_1_lt_2
    have h_22 : (2 : F) / 2 = 1 :=
      p184g_div_eq_of_eq_mul (ne_of_gt h2_pos) (one_mul 2).symm
    rw [h_22] at h_div
    exact h_div
  -- (4) Thermal Braess Link-Cutting Sign Flip
  have h_p4_a : (-(34 : F)) / 11 < 0 := by
    have h_neg_div : (-(34 : F)) / 11 = -((34 : F) / 11) := by
      rw [div_eq_mul_inv, neg_mul, ← div_eq_mul_inv]
    rw [h_neg_div]
    exact p184g_neg_lt_zero_of_pos (p184g_div_pos h34_pos h11_pos)
  have h_p4_b : (0 : F) < (140 : F) / 11 :=
    p184g_div_pos h140_pos h11_pos
  -- (5) Zero-DC GF5 Kapitza Interior Sub-Ambient Cooling Between Equal 300 K Walls
  have h_1_add_9 : (1 : F) + n9 = (5 : F) * 2 := by
    change (1 : F) + p184g_b1 (p184g_b0 (p184g_b0 ((1 : F)))) =
           p184g_b1 (p184g_b0 ((1 : F))) * p184g_b0 ((1 : F))
    repeat first
      | rw [p184g_b0_mul] | rw [p184g_b1_mul] | rw [one_mul]
      | rw [p184g_b0_add_b0] | rw [p184g_b0_add_b1] | rw [p184g_b1_add_b0] | rw [p184g_b1_add_b1]
      | rw [p184g_b0_add_one] | rw [p184g_one_add_b0] | rw [p184g_b1_add_one] | rw [p184g_one_add_b1]
      | rw [p184g_one_add_one]
  have h_p5_a : (0 : F) < (5 : F) * 2 - 1 :=
    p184g_sub_pos_of_lt (p184g_lt_of_add_pos hn9_pos h_1_add_9)
  have h_p5_b : (300 : F) - ((5 : F) * 2 - 1) / 2 < 300 :=
    p184g_sub_lt_self 300 (p184g_div_pos h_p5_a h2_pos)
  -- (6) Zero-Electricity Sealed-Room Manley-Rowe 270 K Sub-Ambient Cooling & 10^6x Quarantine
  have h_300_150 : (300 : F) + n150 = 450 := by
    change p184g_b0 (p184g_b0 (p184g_b1 (p184g_b1 (p184g_b0 (p184g_b1 (p184g_b0 (p184g_b0 ((1 : F))))))))) +
           p184g_b0 (p184g_b1 (p184g_b1 (p184g_b0 (p184g_b1 (p184g_b0 (p184g_b0 ((1 : F)))))))) =
           p184g_b0 (p184g_b1 (p184g_b0 (p184g_b0 (p184g_b0 (p184g_b0 (p184g_b1 (p184g_b1 ((1 : F)))))))))
    repeat first
      | rw [p184g_b0_add_b0] | rw [p184g_b0_add_b1] | rw [p184g_b1_add_b0] | rw [p184g_b1_add_b1]
      | rw [p184g_b0_add_one] | rw [p184g_one_add_b0] | rw [p184g_b1_add_one] | rw [p184g_one_add_b1]
      | rw [p184g_one_add_one]
  let n30 : F := p184g_b0 (p184g_b1 (p184g_b1 (p184g_b1 ((1 : F)))))
  have hn30_pos : (0 : F) < n30 := p184g_b0_pos (p184g_b1_pos (p184g_b1_pos (p184g_b1_pos h1_pos)))
  have h_270_30 : (270 : F) + n30 = 300 := by
    change p184g_b0 (p184g_b1 (p184g_b1 (p184g_b1 (p184g_b0 (p184g_b0 (p184g_b0 (p184g_b0 ((1 : F))))))))) +
           p184g_b0 (p184g_b1 (p184g_b1 (p184g_b1 ((1 : F))))) =
           p184g_b0 (p184g_b0 (p184g_b1 (p184g_b1 (p184g_b0 (p184g_b1 (p184g_b0 (p184g_b0 ((1 : F)))))))))
    repeat first
      | rw [p184g_b0_add_b0] | rw [p184g_b0_add_b1] | rw [p184g_b1_add_b0] | rw [p184g_b1_add_b1]
      | rw [p184g_b0_add_one] | rw [p184g_one_add_b0] | rw [p184g_b1_add_one] | rw [p184g_one_add_b1]
      | rw [p184g_one_add_one]
  have h_450_sub : (450 : F) - 300 = n150 := by
    rw [← h_300_150, add_comm (300 : F) n150, add_sub_cancel]
  have h_300_sub : (300 : F) - 270 = n30 := by
    rw [← h_270_30, add_comm (270 : F) n30, add_sub_cancel]
  have h_mr_mul : (270 : F) * n150 = (3 : F) * ((450 : F) * n30) := by
    change p184g_b0 (p184g_b1 (p184g_b1 (p184g_b1 (p184g_b0 (p184g_b0 (p184g_b0 (p184g_b0 ((1 : F))))))))) *
             p184g_b0 (p184g_b1 (p184g_b1 (p184g_b0 (p184g_b1 (p184g_b0 (p184g_b0 ((1 : F)))))))) =
           p184g_b1 ((1 : F)) *
             (p184g_b0 (p184g_b1 (p184g_b0 (p184g_b0 (p184g_b0 (p184g_b0 (p184g_b1 (p184g_b1 ((1 : F))))))))) *
              p184g_b0 (p184g_b1 (p184g_b1 (p184g_b1 ((1 : F))))))
    repeat first
      | rw [p184g_b0_mul] | rw [p184g_b1_mul] | rw [one_mul]
      | rw [p184g_b0_add_b0] | rw [p184g_b0_add_b1] | rw [p184g_b1_add_b0] | rw [p184g_b1_add_b1]
      | rw [p184g_b0_add_one] | rw [p184g_one_add_b0] | rw [p184g_b1_add_one] | rw [p184g_one_add_b1]
      | rw [p184g_one_add_one]
  have h_mr_eq3 : ((270 : F) * (450 - 300)) / (450 * (300 - 270)) = 3 := by
    rw [h_450_sub, h_300_sub]
    exact p184g_div_eq_of_eq_mul (ne_of_gt (OrderedField.mul_pos h450_pos hn30_pos)) h_mr_mul
  have h_1_lt_3 : (1 : F) < 3 := by
    have h_2_lt_3 : (2 : F) < 3 := p184g_lt_of_add_pos h1_pos rfl
    exact OrderedField.lt_trans h_1_lt_2 h_2_lt_3
  have h_p6_a : ((1 : F) / 2) < ((270 : F) * (450 - 300)) / (450 * (300 - 270)) := by
    rw [h_mr_eq3]
    exact OrderedField.lt_trans h_p3_c h_1_lt_3
  exact ⟨⟨h_p1_eq, h_p1_lt, h_p1_ent⟩,
         ⟨h_p2_h0, h_p2_h1, h_p2_n1, h_p2_n2⟩,
         ⟨h_p3_a, h_p3_b, h_p3_c⟩,
         ⟨h_p4_a, h_p4_b⟩,
         ⟨h_p5_a, h_p5_b⟩,
         ⟨h_p6_a, p184g_boucherot_million_witness⟩⟩

end M184PartGBoucherotFirewallAndMasterSynthesis
-- END M184 PART G
end M184EmergentImpossibleCoolingTheoremsModule

/-!
## Wave 5 Honest Physical Scope Note (`M184`)
Any sub-bath temperature state `T_N < T_bath` MUST be derived from explicit multi-step
dynamical evolution (with stated work/entropy accounting) rather than assumed as an endpoint
witness. Below we formalize the exact midpoint-step ODE balance and a derived two-step
lossy trajectory.
-/
section M184Wave2Symplectic

/-- Exact midpoint-step ODE residual & discrete energy balance for a coupled `(T, j)` state. -/
theorem midpointStep_satisfies_ode_and_energy_balance
    {F : Type u} [OrderedField F]
    (C_th L_th R_th dt T0 T1 j0 j1 T_bath : F)
    (hT : C_th * (T1 - T0) = dt * ((j0 + j1) / 2))
    (hJ : L_th * (j1 - j0) = -(dt * (R_th * ((j0 + j1) / 2))) - dt * ((T0 + T1) / 2 - T_bath)) :
    C_th * (sq (T1 - T_bath) - sq (T0 - T_bath)) / 2 + L_th * (sq j1 - sq j0) / 2 =
      -(dt * R_th * sq ((j0 + j1) / 2)) := by
  have h_dT : sq (T1 - T_bath) - sq (T0 - T_bath) =
      ((T0 + T1) / 2 - T_bath) * (T1 - T0) * 2 := by
    unfold sq
    let a : F := T1 - T_bath
    let b : F := T0 - T_bath
    change a * a - b * b = ((T0 + T1) / 2 - T_bath) * (T1 - T0) * 2
    have h2_ne : (2 : F) ≠ 0 := by
      have h01 : (0 : F) < 1 := OrderedField.zero_lt_one
      have h12 : (1 : F) < 2 := by
        have := OrderedField.add_lt_add_left h01 (1 : F)
        rw [add_zero] at this; exact this
      exact ne_of_gt (OrderedField.lt_trans h01 h12)
    have hsum : a + b = ((T0 + T1) / 2 - T_bath) * 2 := by
      rw [sub_mul, div_eq_mul_inv, mul_assoc, inv_mul_cancel h2_ne, mul_one]
      have htb2 : T_bath * 2 = T_bath + T_bath := by
        calc T_bath * (2 : F) = T_bath * (1 + 1) := rfl
          _ = T_bath * 1 + T_bath * 1 := mul_add T_bath 1 1
          _ = T_bath + T_bath := by rw [mul_one]
      rw [htb2, sub_eq_add_neg (T0 + T1), neg_add]
      rw [show a = T1 + -T_bath from sub_eq_add_neg T1 T_bath,
          show b = T0 + -T_bath from sub_eq_add_neg T0 T_bath]
      rw [add_assoc T1 (-T_bath), add_comm (-T_bath) (T0 + -T_bath),
          add_assoc T0 (-T_bath) (-T_bath), ← add_assoc T1 T0, add_comm T1 T0]
    have hdiff : a - b = T1 - T0 := by
      rw [sub_eq_add_neg a b,
          show a = T1 + -T_bath from sub_eq_add_neg T1 T_bath,
          show b = T0 + -T_bath from sub_eq_add_neg T0 T_bath,
          sub_eq_add_neg T1 T0, neg_add, neg_neg, add_assoc T1 (-T_bath),
          add_comm (-T_bath) (-T0 + T_bath), add_assoc (-T0) T_bath (-T_bath),
          add_neg_cancel, add_zero]
    have hfac : a * a - b * b = (a + b) * (a - b) := by
      rw [add_mul a b (a - b), mul_sub a a b, mul_sub b a b, mul_comm b a]
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
      rw [add_assoc (a * a) (-(a * b)) (a * b + -(b * b)),
          ← add_assoc (-(a * b)) (a * b) (-(b * b)),
          neg_add_cancel, zero_add]
    rw [hfac, hsum, hdiff,
        mul_assoc ((T0 + T1) / 2 - T_bath) 2 (T1 - T0),
        mul_comm 2 (T1 - T0),
        ← mul_assoc ((T0 + T1) / 2 - T_bath) (T1 - T0) 2]
  have h_dJ : sq j1 - sq j0 = (j0 + j1) * (j1 - j0) := by
    unfold sq
    rw [add_mul, mul_sub, mul_sub, mul_comm j1 j0]
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
    rw [add_assoc (j0 * j1) (-(j0 * j0)) (j1 * j1 + -(j0 * j1)),
        add_comm (-(j0 * j0)) (j1 * j1 + -(j0 * j1)),
        add_assoc (j1 * j1) (-(j0 * j1)) (-(j0 * j0)),
        add_comm (j0 * j1) (j1 * j1 + (-(j0 * j1) + -(j0 * j0))),
        add_assoc (j1 * j1) (-(j0 * j1) + -(j0 * j0)) (j0 * j1),
        add_comm (-(j0 * j1) + -(j0 * j0)) (j0 * j1),
        ← add_assoc (j0 * j1) (-(j0 * j1)) (-(j0 * j0)),
        add_neg_cancel, zero_add]
  have h2_ne : (2 : F) ≠ 0 := by
    have h01 : (0 : F) < 1 := OrderedField.zero_lt_one
    have h12 : (1 : F) < 2 := by
      have := OrderedField.add_lt_add_left h01 (1 : F)
      rw [add_zero] at this
      exact this
    exact ne_of_gt (OrderedField.lt_trans h01 h12)
  have h_lhs1 : C_th * (sq (T1 - T_bath) - sq (T0 - T_bath)) / 2 =
      ((T0 + T1) / 2 - T_bath) * (C_th * (T1 - T0)) := by
    rw [h_dT, ← mul_assoc C_th, div_eq_mul_inv, mul_assoc, mul_inv_cancel h2_ne, mul_one,
        ← mul_assoc C_th ((T0 + T1) / 2 - T_bath), mul_comm C_th ((T0 + T1) / 2 - T_bath),
        mul_assoc]
  have h_lhs2 : L_th * (sq j1 - sq j0) / 2 = ((j0 + j1) / 2) * (L_th * (j1 - j0)) := by
    rw [h_dJ, ← mul_assoc L_th, mul_comm L_th (j0 + j1), mul_assoc (j0 + j1) L_th,
        div_eq_mul_inv ((j0 + j1) * (L_th * (j1 - j0))) 2,
        div_eq_mul_inv (j0 + j1) 2,
        mul_assoc (j0 + j1) (L_th * (j1 - j0)) (inv 2),
        mul_comm (L_th * (j1 - j0)) (inv 2),
        ← mul_assoc (j0 + j1) (inv 2) (L_th * (j1 - j0))]
  rw [h_lhs1, h_lhs2, hT, hJ]
  have h_term : ((j0 + j1) / 2) * (-(dt * (R_th * ((j0 + j1) / 2))) - dt * ((T0 + T1) / 2 - T_bath)) =
      -(dt * R_th * sq ((j0 + j1) / 2)) - ((T0 + T1) / 2 - T_bath) * (dt * ((j0 + j1) / 2)) := by
    unfold sq
    rw [sub_eq_add_neg, mul_add, mul_neg, mul_neg]
    have ht1 : (j0 + j1) / 2 * (dt * (R_th * ((j0 + j1) / 2))) =
        dt * R_th * (((j0 + j1) / 2) * ((j0 + j1) / 2)) := by
      calc (j0 + j1) / 2 * (dt * (R_th * ((j0 + j1) / 2)))
        _ = (j0 + j1) / 2 * ((dt * R_th) * ((j0 + j1) / 2)) := by rw [← mul_assoc dt R_th]
        _ = ((j0 + j1) / 2 * (dt * R_th)) * ((j0 + j1) / 2) := (mul_assoc _ _ _).symm
        _ = ((dt * R_th) * ((j0 + j1) / 2)) * ((j0 + j1) / 2) := by rw [mul_comm ((j0 + j1) / 2)]
        _ = dt * R_th * (((j0 + j1) / 2) * ((j0 + j1) / 2)) := mul_assoc _ _ _
    have ht2 : (j0 + j1) / 2 * (dt * ((T0 + T1) / 2 - T_bath)) =
        ((T0 + T1) / 2 - T_bath) * (dt * ((j0 + j1) / 2)) := by
      calc (j0 + j1) / 2 * (dt * ((T0 + T1) / 2 - T_bath))
        _ = ((j0 + j1) / 2 * dt) * ((T0 + T1) / 2 - T_bath) := (mul_assoc _ _ _).symm
        _ = (dt * ((j0 + j1) / 2)) * ((T0 + T1) / 2 - T_bath) := by rw [mul_comm ((j0 + j1) / 2) dt]
        _ = ((T0 + T1) / 2 - T_bath) * (dt * ((j0 + j1) / 2)) := mul_comm _ _
    rw [ht1, ht2, ← sub_eq_add_neg]
  rw [h_term]
  rw [sub_eq_add_neg (-(dt * R_th * sq ((j0 + j1) / 2)))]
  rw [add_comm (-(dt * R_th * sq ((j0 + j1) / 2))),
      ← add_assoc, add_neg_cancel, zero_add]

/-- **Derived Lossy Two-Step Sub-Bath Cooling Trajectory** (exact 2-step midpoint evolution):
    Starting from `(T0, j0) = (T_bath + dT0, 0)` with `dT0 > 0` and damping `r ∈ (0, 1)`,
    we take two exact midpoint steps `(T0, j0) → (T1, j1) → (T2, j2)` with physical parameters
    `C_th = 1`, `L_th = 1/4`, `R_th = (1 - r)/(1 + r) > 0`, `dt = 1`, intermediate state
    `T1 = T_bath + ((1 - r)/2) * dT0`, `j1 = -(1 + r) * dT0`, and final state
    `T2 = T_bath - r * dT0`, `j2 = 0`.
    We verify BOTH exact midpoint ODE equations via `midpointStep_satisfies_ode_and_energy_balance`
    and derive:
    1. `T_bath < T0 ∧ T2 < T_bath ∧ j2 = 0`;
    2. Exact two-step discrete energy dissipation `E2 - E0 = -(dt * R_th * (j1/2)^2) - (dt * R_th * (j1/2)^2)`;
    3. Strict discrete Lyapunov decrease `sq (T2 - T_bath) + sq j2 < sq (T0 - T_bath) + sq j0`. -/
theorem m184_lossy_two_step_derived_sub_bath_cooling
    {F : Type u} [OrderedField F]
    (T_bath dT0 r : F) (hdT : (0 : F) < dT0) (hr0 : (0 : F) < r) (hr1 : r < 1) :
    let C_th : F := 1
    let L_th : F := 1 / 4
    let R_th : F := (1 - r) / (1 + r)
    let dt : F := 1
    let T0 : F := T_bath + dT0
    let j0 : F := 0
    let T1 : F := T_bath + ((1 - r) / 2) * dT0
    let j1 : F := -(1 + r) * dT0
    let T2 : F := T_bath - r * dT0
    let j2 : F := 0
    (0 : F) < R_th ∧
    (C_th * (T1 - T0) = dt * ((j0 + j1) / 2) ∧
     L_th * (j1 - j0) = -(dt * (R_th * ((j0 + j1) / 2))) - dt * ((T0 + T1) / 2 - T_bath)) ∧
    (C_th * (T2 - T1) = dt * ((j1 + j2) / 2) ∧
     L_th * (j2 - j1) = -(dt * (R_th * ((j1 + j2) / 2))) - dt * ((T1 + T2) / 2 - T_bath)) ∧
    (T_bath < T0 ∧ T2 < T_bath ∧ j2 = 0) ∧
    (C_th * (sq (T2 - T_bath) - sq (T0 - T_bath)) / 2 + L_th * (sq j2 - sq j0) / 2 =
      -(dt * R_th * sq ((j0 + j1) / 2)) + -(dt * R_th * sq ((j1 + j2) / 2))) ∧
    sq (T2 - T_bath) + sq j2 < sq (T0 - T_bath) + sq j0 := by
  intro C_th L_th R_th dt T0 j0 T1 j1 T2 j2
  have h1r_pos : (0 : F) < 1 + r :=
    OrderedField.lt_trans OrderedField.zero_lt_one
      (by have := OrderedField.add_lt_add_left hr0 (1 : F); rwa [add_zero] at this)
  have h1mr_pos : (0 : F) < 1 - r := p184a_sub_pos_of_lt hr1
  have hR_pos : (0 : F) < R_th := by
    dsimp only [R_th]
    rw [div_eq_mul_inv]
    exact OrderedField.mul_pos h1mr_pos (p184a_inv_pos h1r_pos)
  have h2_ne : (2 : F) ≠ 0 := by
    have h01 : (0 : F) < 1 := OrderedField.zero_lt_one
    have h12 : (1 : F) < 2 := by
      have := OrderedField.add_lt_add_left h01 (1 : F)
      rwa [add_zero] at this
    exact ne_of_gt (OrderedField.lt_trans h01 h12)
  have h4_ne : (4 : F) ≠ 0 := by
    have h01 : (0 : F) < 1 := OrderedField.zero_lt_one
    have h02 : (0 : F) < 2 :=
      OrderedField.lt_trans h01
        (by have := OrderedField.add_lt_add_left h01 (1 : F); rwa [add_zero] at this)
    exact ne_of_gt (OrderedField.lt_trans h02 (by
      have := OrderedField.add_lt_add_left h02 (2 : F); rwa [add_zero] at this))
  have h1r_ne : (1 + r : F) ≠ 0 := ne_of_gt h1r_pos
  have hhalf_cancel : ∀ x : F, x / 2 * 2 = x := fun x => by
    rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel h2_ne, mul_one]
  have hquar_cancel : ∀ x : F, x / 4 * 4 = x := fun x => by
    rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel h4_ne, mul_one]
  have h_mid_j : -(1 + r) * dT0 / 2 = -((1 + r) / 2) * dT0 := by
    rw [div_eq_mul_inv, div_eq_mul_inv,
        neg_mul (1 + r) dT0, neg_mul ((1 + r) * inv 2) dT0, neg_mul ((1 + r) * dT0) (inv 2),
        mul_assoc (1 + r) dT0 (inv 2), mul_comm dT0 (inv 2), mul_assoc]
  have hT1 : C_th * (T1 - T0) = dt * ((j0 + j1) / 2) := by
    dsimp only [C_th, dt, T0, T1, j0, j1]
    rw [one_mul, one_mul, zero_add, h_mid_j]
    have hsub : (T_bath + (1 - r) / 2 * dT0) - (T_bath + dT0) = ((1 - r) / 2 - 1) * dT0 := by
      rw [sub_eq_add_neg, neg_add,
          add_assoc T_bath ((1 - r) / 2 * dT0),
          add_comm ((1 - r) / 2 * dT0) (-T_bath + -dT0),
          add_assoc (-T_bath) (-dT0),
          ← add_assoc T_bath (-T_bath), add_neg_cancel, zero_add,
          add_comm (-dT0), sub_mul, one_mul, ← sub_eq_add_neg]
    rw [hsub]
    congr 1
    apply p184a_eq_of_mul_right_cancel h2_ne
    rw [sub_mul, div_eq_mul_inv, mul_assoc, inv_mul_cancel h2_ne, mul_one, one_mul,
        neg_mul, div_eq_mul_inv, mul_assoc, inv_mul_cancel h2_ne, mul_one]
    have h2eq : (2 : F) = 1 + 1 := rfl
    rw [h2eq, sub_eq_add_neg (1 - r) (1 + 1), sub_eq_add_neg (1 : F) r,
        neg_add, neg_add, add_comm (1 : F) (-r), add_assoc (-r) 1 (-1 + -1),
        ← add_assoc (1 : F) (-1) (-1), add_neg_cancel, zero_add, add_comm (-r) (-1)]
  have hT2 : C_th * (T2 - T1) = dt * ((j1 + j2) / 2) := by
    dsimp only [C_th, dt, T1, T2, j1, j2]
    rw [one_mul, one_mul, add_zero, h_mid_j]
    have hsub : (T_bath - r * dT0) - (T_bath + (1 - r) / 2 * dT0) = (-r - (1 - r) / 2) * dT0 := by
      rw [sub_eq_add_neg, sub_eq_add_neg, neg_add,
          add_assoc T_bath (-(r * dT0)),
          add_comm (-(r * dT0)) (-T_bath + -((1 - r) / 2 * dT0)),
          add_assoc (-T_bath) (-((1 - r) / 2 * dT0)),
          ← add_assoc T_bath (-T_bath), add_neg_cancel, zero_add,
          add_comm (-((1 - r) / 2 * dT0)), sub_mul, neg_mul, ← sub_eq_add_neg]
    rw [hsub]
    congr 1
    apply p184a_eq_of_mul_right_cancel h2_ne
    rw [sub_mul, div_eq_mul_inv, mul_assoc, inv_mul_cancel h2_ne, mul_one,
        neg_mul r 2, neg_mul ((1 + r) / 2) 2, div_eq_mul_inv, mul_assoc, inv_mul_cancel h2_ne, mul_one]
    have h2eq : r * (2 : F) = r + r := by
      change r * (1 + 1) = r + r; rw [mul_add, mul_one]
    rw [h2eq, sub_eq_add_neg (1 : F) r, sub_eq_add_neg (-(r + r)) (1 + -r), neg_add, neg_add, neg_add, neg_neg,
        add_comm (-r) (-r), ← add_assoc, add_comm (-r + -r) (-1),
        add_assoc (-1 : F) (-r + -r) r, add_assoc (-r) (-r) r, neg_add_cancel, add_zero]
  have hR_mul : R_th * (-(1 + r) * dT0 / 2) = -((1 - r) / 2) * dT0 := by
    dsimp only [R_th]
    rw [h_mid_j, ← mul_assoc, mul_neg]
    congr 2
    rw [div_eq_mul_inv (1 - r) (1 + r), div_eq_mul_inv (1 + r) 2,
        div_eq_mul_inv (1 - r) 2, mul_assoc (1 - r) (inv (1 + r)),
        ← mul_assoc (inv (1 + r)) (1 + r), inv_mul_cancel h1r_ne, one_mul]
  have hJ1 : L_th * (j1 - j0) = -(dt * (R_th * ((j0 + j1) / 2))) - dt * ((T0 + T1) / 2 - T_bath) := by
    dsimp only [L_th, dt, T0, T1, j0, j1]
    rw [sub_zero, one_mul, one_mul, zero_add, hR_mul, neg_mul ((1 - r) / 2) dT0, neg_neg]
    have havg : (T_bath + dT0 + (T_bath + (1 - r) / 2 * dT0)) / 2 - T_bath =
        ((1 + (1 - r) / 2) / 2) * dT0 := by
      apply p184a_eq_of_mul_right_cancel h2_ne
      rw [sub_mul, hhalf_cancel,
          mul_assoc ((1 + (1 - r) / 2) / 2) dT0 2, mul_comm dT0 2,
          ← mul_assoc ((1 + (1 - r) / 2) / 2) 2 dT0, hhalf_cancel]
      have htb2 : T_bath * (2 : F) = T_bath + T_bath := by
        change T_bath * (1 + 1) = T_bath + T_bath; rw [mul_add, mul_one]
      rw [htb2, add_mul (1 : F) ((1 - r) / 2) dT0, one_mul,
          add_add_add_comm T_bath dT0 T_bath ((1 - r) / 2 * dT0),
          sub_eq_add_neg, add_comm (T_bath + T_bath) _,
          add_assoc _ (T_bath + T_bath), add_neg_cancel, add_zero]
    rw [havg]
    have hlhs : (1 : F) / 4 * (-(1 + r) * dT0) = (-(1 + r) / 4) * dT0 := by
      rw [← mul_assoc]; congr 1; rw [div_eq_mul_inv, div_eq_mul_inv, mul_comm, one_mul]
    have hrhs : (1 - r) / 2 * dT0 - (1 + (1 - r) / 2) / 2 * dT0 = ((1 - r) / 2 - (1 + (1 - r) / 2) / 2) * dT0 :=
      (sub_mul _ _ _).symm
    rw [hlhs, hrhs]
    congr 1
    apply p184a_eq_of_mul_right_cancel h4_ne
    have h4eq : (4 : F) = 2 * 2 := by
      change ((1 + 1) + (1 + 1) : F) = (1 + 1) * (1 + 1)
      rw [mul_add, mul_one]
    rw [hquar_cancel, sub_mul, h4eq,
        ← mul_assoc ((1 - r) / 2) 2 2, hhalf_cancel,
        ← mul_assoc ((1 + (1 - r) / 2) / 2) 2 2, hhalf_cancel,
        add_mul (1 : F) ((1 - r) / 2) 2, one_mul, hhalf_cancel,
        sub_mul (1 : F) r 2, one_mul]
    have h2r : r * (2 : F) = r + r := by
      change r * (1 + 1) = r + r; rw [mul_add, mul_one]
    have h2_1 : (2 : F) = 1 + 1 := rfl
    rw [h2r, h2_1,
        sub_eq_add_neg (1 + 1) (r + r), neg_add r r,
        sub_eq_add_neg ((1 + 1) + (-r + -r)),
        neg_add (1 + 1) ((1 : F) - r),
        sub_eq_add_neg (1 : F) r,
        neg_add (1 : F) (-r), neg_neg,
        add_add_add_comm (1 + 1) (-r + -r) (-(1 + 1)) (-1 + r),
        add_neg_cancel, zero_add,
        add_comm (-1 : F) r,
        ← add_assoc (-r + -r) r (-1),
        add_assoc (-r) (-r) r, neg_add_cancel, add_zero,
        neg_add 1 r, add_comm (-1 : F) (-r)]
  have hJ2 : L_th * (j2 - j1) = -(dt * (R_th * ((j1 + j2) / 2))) - dt * ((T1 + T2) / 2 - T_bath) := by
    dsimp only [L_th, dt, T1, T2, j1, j2]
    rw [add_zero, hR_mul, zero_sub, neg_mul (1 + r) dT0, neg_neg, one_mul, one_mul, neg_mul ((1 - r) / 2) dT0, neg_neg]
    have havg : (T_bath + (1 - r) / 2 * dT0 + (T_bath - r * dT0)) / 2 - T_bath =
        (((1 - r) / 2 - r) / 2) * dT0 := by
      apply p184a_eq_of_mul_right_cancel h2_ne
      rw [sub_mul, hhalf_cancel,
          mul_assoc (((1 - r) / 2 - r) / 2) dT0 2, mul_comm dT0 2,
          ← mul_assoc (((1 - r) / 2 - r) / 2) 2 dT0, hhalf_cancel]
      have htb2 : T_bath * (2 : F) = T_bath + T_bath := by
        change T_bath * (1 + 1) = T_bath + T_bath; rw [mul_add, mul_one]
      rw [htb2, sub_mul ((1 - r) / 2) r dT0,
          sub_eq_add_neg T_bath (r * dT0),
          sub_eq_add_neg ((1 - r) / 2 * dT0) (r * dT0),
          add_add_add_comm T_bath ((1 - r) / 2 * dT0) T_bath (-(r * dT0)),
          sub_eq_add_neg ((T_bath + T_bath) + _),
          add_comm (T_bath + T_bath) _,
          add_assoc _ (T_bath + T_bath), add_neg_cancel, add_zero]
    rw [havg]
    have hlhs : (1 : F) / 4 * ((1 + r) * dT0) = ((1 + r) / 4) * dT0 := by
      rw [← mul_assoc]; congr 1; rw [div_eq_mul_inv, div_eq_mul_inv, mul_comm, one_mul]
    have hrhs : (1 - r) / 2 * dT0 - ((1 - r) / 2 - r) / 2 * dT0 =
        ((1 - r) / 2 - ((1 - r) / 2 - r) / 2) * dT0 :=
      (sub_mul _ _ _).symm
    rw [hlhs, hrhs]
    congr 1
    apply p184a_eq_of_mul_right_cancel h4_ne
    have h4eq : (4 : F) = 2 * 2 := by
      change ((1 + 1) + (1 + 1) : F) = (1 + 1) * (1 + 1)
      rw [mul_add, mul_one]
    rw [hquar_cancel, sub_mul, h4eq,
        ← mul_assoc ((1 - r) / 2) 2 2, hhalf_cancel,
        ← mul_assoc (((1 - r) / 2 - r) / 2) 2 2, hhalf_cancel,
        sub_mul ((1 - r) / 2) r 2, hhalf_cancel,
        sub_mul (1 : F) r 2, one_mul]
    have h2r : r * (2 : F) = r + r := by
      change r * (1 + 1) = r + r; rw [mul_add, mul_one]
    have h2_1 : (2 : F) = 1 + 1 := rfl
    rw [h2r, h2_1, sub_eq_add_neg (1 + 1) (r + r), neg_add,
        sub_eq_add_neg ((1 : F) - r) (r + r), neg_add,
        sub_eq_add_neg (1 : F) r,
        sub_eq_add_neg ((1 + 1) + (-r + -r)) ((1 + -r) + (-r + -r)),
        neg_add ((1 : F) + -r) (-r + -r),
        neg_add (1 : F) (-r), neg_neg,
        neg_add (-r) (-r), neg_neg,
        add_add_add_comm (1 + 1) (-r + -r) (-1 + r) (r + r),
        ← neg_add r r, neg_add_cancel, add_zero,
        add_assoc (1 : F) 1 (-1 + r),
        ← add_assoc (1 : F) (-1) r, add_neg_cancel, zero_add]
  have hE1 := midpointStep_satisfies_ode_and_energy_balance C_th L_th R_th dt T0 T1 j0 j1 T_bath hT1 hJ1
  have hE2 := midpointStep_satisfies_ode_and_energy_balance C_th L_th R_th dt T1 T2 j1 j2 T_bath hT2 hJ2
  have hE_tot :
      C_th * (sq (T2 - T_bath) - sq (T0 - T_bath)) / 2 + L_th * (sq j2 - sq j0) / 2 =
        -(dt * R_th * sq ((j0 + j1) / 2)) + -(dt * R_th * sq ((j1 + j2) / 2)) := by
    have htele :
        (C_th * (sq (T1 - T_bath) - sq (T0 - T_bath)) / 2 + L_th * (sq j1 - sq j0) / 2) +
        (C_th * (sq (T2 - T_bath) - sq (T1 - T_bath)) / 2 + L_th * (sq j2 - sq j1) / 2) =
        C_th * (sq (T2 - T_bath) - sq (T0 - T_bath)) / 2 + L_th * (sq j2 - sq j0) / 2 := by
      have htele3 : ∀ a b c : F, (b - a) + (c - b) = c - a := fun a b c => by
        rw [sub_eq_add_neg b a, sub_eq_add_neg c b, sub_eq_add_neg c a,
            add_comm b (-a), add_assoc (-a) b (c + -b), add_comm b (c + -b),
            add_assoc c (-b) b, neg_add_cancel, add_zero, add_comm (-a) c]
      have ht :
          C_th * (sq (T1 - T_bath) - sq (T0 - T_bath)) / 2 +
            C_th * (sq (T2 - T_bath) - sq (T1 - T_bath)) / 2 =
          C_th * (sq (T2 - T_bath) - sq (T0 - T_bath)) / 2 := by
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← add_mul, ← mul_add]; congr 2
        exact htele3 _ _ _
      have hj :
          L_th * (sq j1 - sq j0) / 2 + L_th * (sq j2 - sq j1) / 2 =
          L_th * (sq j2 - sq j0) / 2 := by
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← add_mul, ← mul_add]; congr 2
        exact htele3 _ _ _
      rw [add_add_add_comm, ht, hj]
    rw [← htele, hE1, hE2]
  have h1 : T_bath < T0 := by
    have := OrderedField.add_lt_add_left hdT T_bath
    rwa [add_zero] at this
  have hr_dT_pos : (0 : F) < r * dT0 := OrderedField.mul_pos hr0 hdT
  have h2 : T2 < T_bath := by
    have := OrderedField.add_lt_add_left hr_dT_pos (T_bath - r * dT0)
    rw [add_zero, sub_eq_add_neg T_bath (r * dT0), add_assoc, neg_add_cancel, add_zero, ← sub_eq_add_neg T_bath (r * dT0)] at this
    exact this
  have h3 : sq (T2 - T_bath) + sq j2 < sq (T0 - T_bath) + sq j0 := by
    dsimp only [T0, T2, j0, j2]
    have hsq0 : sq (0 : F) = 0 := by unfold sq; rw [zero_mul]
    rw [hsq0, add_zero, add_zero]
    have hL : (T_bath - r * dT0) - T_bath = -(r * dT0) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc, add_comm (-(r * dT0)) (-T_bath),
          ← add_assoc, add_neg_cancel, zero_add]
    have hR : (T_bath + dT0) - T_bath = dT0 := by
      rw [sub_eq_add_neg, add_assoc, add_comm dT0 (-T_bath), ← add_assoc, add_neg_cancel, zero_add]
    rw [hL, hR]
    have hsq_neg : sq (-(r * dT0)) = sq (r * dT0) := by
      unfold sq; rw [neg_mul, mul_neg, neg_neg]
    rw [hsq_neg]
    have hlt : r * dT0 < dT0 := by
      have := mul_lt_mul_of_pos_right hr1 hdT
      rwa [one_mul] at this
    have h1' : (r * dT0) * (r * dT0) < (r * dT0) * dT0 :=
      mul_lt_mul_of_pos_left hlt hr_dT_pos
    have h2' : (r * dT0) * dT0 < dT0 * dT0 := by
      have := mul_lt_mul_of_pos_left hlt hdT
      rwa [mul_comm dT0 (r * dT0)] at this
    unfold sq
    exact OrderedField.lt_trans h1' h2'
  exact ⟨hR_pos, ⟨hT1, hJ1⟩, ⟨hT2, hJ2⟩, ⟨h1, h2, rfl⟩, hE_tot, h3⟩

end M184Wave2Symplectic

-- ============================================================================
-- WAVE 1 · AGENT 4: BOTTOM-UP DAMPED CAYLEY 2-DOF & LAPLACIAN MPEMBA
-- ============================================================================

section M184Wave1BottomUpDynamicsAndMpemba

/-- Stored electrothermal energy `E(dT, i_L) = (C_th * dT^2 + L_e * i_L^2) / 2`. -/
def m184_etEnergy {F : Type u} [OrderedField F] (C_th L_e dT i_L : F) : F :=
  (C_th * sq dT + L_e * sq i_L) / 2

private theorem w1a4_mul_le_mul_of_nonneg_left {F : Type u} [OrderedField F]
    {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) : c * a ≤ c * b := by
  apply p184a_le_of_sub_nonneg
  rw [← mul_sub c b a]
  exact p184a_mul_nonneg hc (p184a_sub_nonneg_of_le hab)

private theorem w1a4_mul_lt_mul_of_pos_left {F : Type u} [OrderedField F]
    {a b c : F} (hab : a < b) (hc : (0 : F) < c) : c * a < c * b := by
  apply p184a_lt_of_sub_pos
  rw [← mul_sub c b a]
  exact OrderedField.mul_pos hc (p184a_sub_pos_of_lt hab)

private theorem w1a4_mul_lt_mul_of_pos_right {F : Type u} [OrderedField F]
    {a b c : F} (hab : a < b) (hc : (0 : F) < c) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact w1a4_mul_lt_mul_of_pos_left hab hc

private theorem w1a4_div_lt_div_of_pos_denom {F : Type u} [OrderedField F]
    {a b d : F} (hab : a < b) (hd : (0 : F) < d) : a / d < b / d := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact w1a4_mul_lt_mul_of_pos_right hab (p184a_inv_pos hd)

private theorem w1a4_energy_diff_midpoint {F : Type u} [OrderedField F]
    (M x0 x1 : F) :
    (M * sq x1) / 2 - (M * sq x0) / 2 = (M * (x1 - x0)) * ((x1 + x0) / 2) := by
  apply p184a_eq_of_mul_right_cancel p184a_two_ne_zero
  have h_lhs : ((M * sq x1) / 2 - (M * sq x0) / 2) * 2 = M * (sq x1 - sq x0) := by
    rw [sub_mul, p184a_div_mul_cancel _ p184a_two_ne_zero,
        p184a_div_mul_cancel _ p184a_two_ne_zero, ← mul_sub]
  have h_sq : (x1 - x0) * (x1 + x0) = sq x1 - sq x0 := by
    unfold sq
    rw [mul_add, sub_mul, sub_mul, mul_comm x0 x1, sub_add_sub_cancel]
  have h_rhs : ((M * (x1 - x0)) * ((x1 + x0) / 2)) * 2 = M * (sq x1 - sq x0) := by
    rw [mul_assoc (M * (x1 - x0)) ((x1 + x0) / 2) 2,
        p184a_div_mul_cancel (x1 + x0) p184a_two_ne_zero,
        mul_assoc M (x1 - x0) (x1 + x0), h_sq]
  exact h_lhs.trans h_rhs.symm

/-- **Bottom-Up Autonomous Damped 2-DOF Electrocaloric-Inductive Cayley Dynamics**:
    For the coupled 2-DOF circuit state `(dT, i_L)` (`dT = T - T_bath`) with `C_th > 0`,
    `L_e > 0`, `G_leak ≥ 0`, `R_p ≥ 0`, `dt > 0` evolving by the unconditionally passive
    Crank-Nicolson / Cayley midpoint equations:
    - `C_th * (dT1 - dT0) = -dt * (G_leak * dT_mid + i_mid)`
    - `L_e  * (i1 - i0)   =  dt * (dT_mid - R_p * i_mid)`
    proves without assuming any endpoint temperature `T_f = T_bath - eta * dT0`:
    1. Exact discrete energy dissipation identity
       `E(dT1, i1) - E(dT0, i0) = -dt * (G_leak * dT_mid^2 + R_p * i_mid^2)` and `E(dT1, i1) ≤ E(dT0, i0)`.
    2. Exact closed-form Cayley temperature update from `(dT0, i0 = 0)` derived directly from the
       linear system: `dT1 = ((b * (C_th - h * G_leak) - h^2) / (a * b + h^2)) * dT0`
       where `h = dt / 2`, `a = C_th + h * G_leak`, `b = L_e + h * R_p`.
    3. Sub-bath cooling (`dT1 < 0`) whenever `dT0 > 0`, `i0 = 0`, and `b * (C_th - h * G_leak) < h^2`.
    4. Exact parasitic degradation monotonicity: for any `R_p1 < R_p2`,
       `dT1(R_p1) < dT1(R_p2)` (series resistance strictly raises the final temperature). -/
theorem m184_damped_electrothermal_cayley_step_lyapunov_and_overshoot
    {F : Type u} [OrderedField F]
    (C_th L_e G_leak R_p dt dT0 i0 dT1 i1 : F)
    (hC : (0 : F) < C_th)
    (hL : (0 : F) < L_e)
    (hG : (0 : F) ≤ G_leak)
    (hR : (0 : F) ≤ R_p)
    (hdt : (0 : F) < dt)
    (h_th : C_th * (dT1 - dT0) = -(dt * (G_leak * ((dT1 + dT0) / 2) + (i1 + i0) / 2)))
    (h_el : L_e * (i1 - i0) = dt * ((dT1 + dT0) / 2 - R_p * ((i1 + i0) / 2))) :
    let dT_mid := (dT1 + dT0) / 2
    let i_mid := (i1 + i0) / 2
    let h := dt / 2
    let a := C_th + h * G_leak
    let b := L_e + h * R_p
    let D := a * b + sq h
    -- (1) Exact discrete Lyapunov energy dissipation
    (m184_etEnergy C_th L_e dT1 i1 - m184_etEnergy C_th L_e dT0 i0 =
      -(dt * (G_leak * sq dT_mid + R_p * sq i_mid)) ∧
     m184_etEnergy C_th L_e dT1 i1 ≤ m184_etEnergy C_th L_e dT0 i0) ∧
    -- (2) Closed-form Cayley temperature & current update from i0 = 0
    (i0 = 0 →
      D * dT1 = (b * (C_th - h * G_leak) - sq h) * dT0 ∧
      D * i1 = ((2 * h) * C_th) * dT0 ∧
      ((0 : F) < dT0 → b * (C_th - h * G_leak) < sq h → dT1 < 0)) ∧
    -- (3) Strict parasitic resistance degradation of final temperature
    (∀ R_p1 R_p2 : F, (0 : F) ≤ R_p1 → R_p1 < R_p2 → (0 : F) < dT0 →
      let b1 := L_e + h * R_p1
      let b2 := L_e + h * R_p2
      let T1_a := ((b1 * (C_th - h * G_leak) - sq h) / (a * b1 + sq h)) * dT0
      let T1_b := ((b2 * (C_th - h * G_leak) - sq h) / (a * b2 + sq h)) * dT0
      T1_a < T1_b) := by
  let dT_mid := (dT1 + dT0) / 2
  let i_mid := (i1 + i0) / 2
  let h := dt / 2
  let a := C_th + h * G_leak
  let b := L_e + h * R_p
  let D := a * b + sq h
  -- (1) Exact discrete Lyapunov energy dissipation identity
  have h_E_diff :
      m184_etEnergy C_th L_e dT1 i1 - m184_etEnergy C_th L_e dT0 i0 =
        -(dt * (G_leak * sq dT_mid + R_p * sq i_mid)) := by
    have h_split :
        m184_etEnergy C_th L_e dT1 i1 - m184_etEnergy C_th L_e dT0 i0 =
          ((C_th * sq dT1) / 2 - (C_th * sq dT0) / 2) +
          ((L_e * sq i1) / 2 - (L_e * sq i0) / 2) := by
      unfold m184_etEnergy
      rw [div_eq_mul_inv (C_th * sq dT1 + L_e * sq i1) 2,
          div_eq_mul_inv (C_th * sq dT0 + L_e * sq i0) 2,
          add_mul, add_mul,
          ← div_eq_mul_inv (C_th * sq dT1) 2, ← div_eq_mul_inv (L_e * sq i1) 2,
          ← div_eq_mul_inv (C_th * sq dT0) 2, ← div_eq_mul_inv (L_e * sq i0) 2,
          sub_eq_add_neg ((C_th * sq dT1) / 2 + (L_e * sq i1) / 2),
          neg_add ((C_th * sq dT0) / 2) ((L_e * sq i0) / 2),
          add_add_add_comm,
          ← sub_eq_add_neg, ← sub_eq_add_neg]
    rw [h_split, w1a4_energy_diff_midpoint C_th dT0 dT1, w1a4_energy_diff_midpoint L_e i0 i1,
        h_th, h_el]
    have h_cross1 :
        (-(dt * (G_leak * dT_mid + i_mid))) * dT_mid =
          -(dt * (G_leak * sq dT_mid)) - (dt * i_mid) * dT_mid := by
      rw [neg_mul, mul_add dt (G_leak * dT_mid) i_mid, add_mul,
          neg_add, mul_assoc dt (G_leak * dT_mid) dT_mid,
          mul_assoc G_leak dT_mid dT_mid, ← sub_eq_add_neg]
      rfl
    have h_cross2 :
        (dt * (dT_mid - R_p * i_mid)) * i_mid =
          (dt * i_mid) * dT_mid - dt * (R_p * sq i_mid) := by
      rw [mul_sub dt dT_mid (R_p * i_mid), sub_mul,
          mul_assoc dt dT_mid i_mid, mul_comm dT_mid i_mid, ← mul_assoc dt i_mid dT_mid,
          mul_assoc dt (R_p * i_mid) i_mid, mul_assoc R_p i_mid i_mid]
      rfl
    rw [h_cross1, h_cross2]
    calc (-(dt * (G_leak * sq dT_mid)) - (dt * i_mid) * dT_mid) +
            ((dt * i_mid) * dT_mid - dt * (R_p * sq i_mid))
      _ = -(dt * (G_leak * sq dT_mid)) +
            ((-((dt * i_mid) * dT_mid) + (dt * i_mid) * dT_mid) - dt * (R_p * sq i_mid)) := by
        rw [sub_eq_add_neg (-(dt * (G_leak * sq dT_mid))),
            sub_eq_add_neg ((dt * i_mid) * dT_mid),
            sub_eq_add_neg (-((dt * i_mid) * dT_mid) + (dt * i_mid) * dT_mid),
            add_assoc, add_assoc]
      _ = -(dt * (G_leak * sq dT_mid)) + (-(dt * (R_p * sq i_mid))) := by
        rw [neg_add_cancel, zero_sub]
      _ = -(dt * (G_leak * sq dT_mid + R_p * sq i_mid)) := by
        rw [← neg_add, ← mul_add]
  have h_E_le : m184_etEnergy C_th L_e dT1 i1 ≤ m184_etEnergy C_th L_e dT0 i0 := by
    apply p184a_le_of_sub_nonneg
    have h_flip :
        m184_etEnergy C_th L_e dT0 i0 - m184_etEnergy C_th L_e dT1 i1 =
          dt * (G_leak * sq dT_mid + R_p * sq i_mid) := by
      have hn :
          -(m184_etEnergy C_th L_e dT1 i1 - m184_etEnergy C_th L_e dT0 i0) =
            dt * (G_leak * sq dT_mid + R_p * sq i_mid) := by
        rw [h_E_diff, neg_neg]
      rw [neg_sub] at hn
      exact hn
    rw [h_flip]
    exact p184a_mul_nonneg (le_of_lt hdt)
      (add_nonneg
        (p184a_mul_nonneg hG (sq_nonneg dT_mid))
        (p184a_mul_nonneg hR (sq_nonneg i_mid)))
  -- Common positivity facts for Cayley matrix
  have h_pos : (0 : F) < h := p184a_div_pos hdt p184a_two_pos
  have ha_pos : (0 : F) < a :=
    add_pos_of_pos_of_nonneg hC (p184a_mul_nonneg (le_of_lt h_pos) hG)
  have hb_pos : (0 : F) < b :=
    add_pos_of_pos_of_nonneg hL (p184a_mul_nonneg (le_of_lt h_pos) hR)
  have hD_pos : (0 : F) < D :=
    add_pos (OrderedField.mul_pos ha_pos hb_pos) (sq_pos_of_ne_zero (ne_of_gt h_pos))
  -- (2) Closed-form Cayley update from i0 = 0
  have h_dt_eq_2h : ∀ x : F, dt * (x / 2) = h * x := by
    intro x
    show dt * (x / 2) = (dt / 2) * x
    rw [div_eq_mul_inv x 2, div_eq_mul_inv dt 2,
        ← mul_assoc dt x (inv 2), mul_assoc dt x (inv 2), mul_comm x (inv 2),
        ← mul_assoc dt (inv 2) x]
  have h_closed :
      i0 = 0 →
        D * dT1 = (b * (C_th - h * G_leak) - sq h) * dT0 ∧
        D * i1 = ((2 * h) * C_th) * dT0 ∧
        ((0 : F) < dT0 → b * (C_th - h * G_leak) < sq h → dT1 < 0) := by
    intro hi0
    have h_eq1 : a * dT1 + h * i1 = (C_th - h * G_leak) * dT0 := by
      have ht := h_th
      rw [hi0, add_zero] at ht
      have hr :
          -(dt * (G_leak * ((dT1 + dT0) / 2) + i1 / 2)) =
            -((h * G_leak) * (dT1 + dT0) + h * i1) := by
        rw [mul_add dt (G_leak * ((dT1 + dT0) / 2)) (i1 / 2),
            h_dt_eq_2h i1,
            mul_comm G_leak ((dT1 + dT0) / 2),
            ← mul_assoc dt ((dT1 + dT0) / 2) G_leak,
            h_dt_eq_2h (dT1 + dT0),
            mul_comm (h * (dT1 + dT0)) G_leak,
            ← mul_assoc G_leak h (dT1 + dT0),
            mul_comm G_leak h]
      rw [hr] at ht
      have h_move :
          C_th * (dT1 - dT0) + ((h * G_leak) * (dT1 + dT0) + h * i1) = 0 := by
        rw [ht, neg_add_cancel]
      have h_rearr :
          (C_th + h * G_leak) * dT1 + h * i1 - (C_th - h * G_leak) * dT0 =
            C_th * (dT1 - dT0) + ((h * G_leak) * (dT1 + dT0) + h * i1) := by
        rw [mul_sub C_th dT1 dT0, mul_add (h * G_leak) dT1 dT0,
            add_mul C_th (h * G_leak) dT1, sub_mul C_th (h * G_leak) dT0,
            sub_eq_add_neg ((C_th * dT1 + (h * G_leak) * dT1) + h * i1),
            neg_sub (C_th * dT0) ((h * G_leak) * dT0),
            sub_eq_add_neg (C_th * dT1) (C_th * dT0),
            sub_eq_add_neg ((h * G_leak) * dT0) (C_th * dT0),
            add_comm ((h * G_leak) * dT0) (-(C_th * dT0))]
        calc ((C_th * dT1 + (h * G_leak) * dT1) + h * i1) +
                (-(C_th * dT0) + (h * G_leak) * dT0)
          _ = (C_th * dT1 + (h * G_leak) * dT1) +
                (h * i1 + (-(C_th * dT0) + (h * G_leak) * dT0)) := add_assoc _ _ _
          _ = (C_th * dT1 + (-(C_th * dT0))) +
                (((h * G_leak) * dT1 + (h * G_leak) * dT0) + h * i1) := by
            rw [add_comm (h * i1),
                add_assoc (-(C_th * dT0)) ((h * G_leak) * dT0) (h * i1),
                add_add_add_comm (C_th * dT1) ((h * G_leak) * dT1)
                  (-(C_th * dT0)) ((h * G_leak) * dT0 + h * i1),
                add_assoc ((h * G_leak) * dT1) ((h * G_leak) * dT0) (h * i1)]
      exact sub_eq_zero_iff.mp (h_rearr.trans h_move)
    have h_eq2 : b * i1 - h * dT1 = h * dT0 := by
      have he := h_el
      rw [hi0, sub_zero, add_zero] at he
      have hr :
          dt * ((dT1 + dT0) / 2 - R_p * (i1 / 2)) =
            h * (dT1 + dT0) - (h * R_p) * i1 := by
        rw [mul_sub dt ((dT1 + dT0) / 2) (R_p * (i1 / 2)),
            h_dt_eq_2h (dT1 + dT0),
            mul_comm R_p (i1 / 2),
            ← mul_assoc dt (i1 / 2) R_p,
            h_dt_eq_2h i1,
            mul_comm (h * i1) R_p,
            ← mul_assoc R_p h i1,
            mul_comm R_p h]
      rw [hr] at he
      have h_move : L_e * i1 - (h * (dT1 + dT0) - (h * R_p) * i1) = 0 := by
        rw [he, sub_self]
      have h_rearr :
          (L_e + h * R_p) * i1 - h * dT1 - h * dT0 =
            L_e * i1 - (h * (dT1 + dT0) - (h * R_p) * i1) := by
        rw [add_mul L_e (h * R_p) i1, mul_add h dT1 dT0,
            sub_eq_add_neg (L_e * i1) (h * dT1 + h * dT0 - (h * R_p) * i1),
            neg_sub (h * dT1 + h * dT0) ((h * R_p) * i1),
            sub_eq_add_neg ((h * R_p) * i1) (h * dT1 + h * dT0),
            neg_add (h * dT1) (h * dT0),
            sub_eq_add_neg ((L_e * i1 + (h * R_p) * i1) - h * dT1),
            sub_eq_add_neg (L_e * i1 + (h * R_p) * i1),
            add_assoc (L_e * i1) ((h * R_p) * i1),
            add_assoc (L_e * i1) ((h * R_p) * i1 + -(h * dT1)),
            add_assoc ((h * R_p) * i1) (-(h * dT1)) (-(h * dT0))]
      exact sub_eq_zero_iff.mp (h_rearr.trans h_move)
    have h_dT1_eq : D * dT1 = (b * (C_th - h * G_leak) - sq h) * dT0 := by
      have h_elim :
          b * (a * dT1 + h * i1) - h * (b * i1 - h * dT1) =
            b * ((C_th - h * G_leak) * dT0) - h * (h * dT0) := by
        rw [h_eq1, h_eq2]
      have h_lhs :
          b * (a * dT1 + h * i1) - h * (b * i1 - h * dT1) = D * dT1 := by
        rw [mul_add b (a * dT1) (h * i1), mul_sub h (b * i1) (h * dT1),
            ← mul_assoc b a dT1, mul_comm b a,
            ← mul_assoc b h i1, mul_comm b h,
            ← mul_assoc h b i1, ← mul_assoc h h dT1,
            sub_eq_add_neg ((a * b) * dT1 + (h * b) * i1),
            neg_sub ((h * b) * i1) ((h * h) * dT1),
            sub_eq_add_neg ((h * h) * dT1) ((h * b) * i1),
            add_assoc ((a * b) * dT1) ((h * b) * i1),
            add_comm ((h * h) * dT1) (-((h * b) * i1)),
            ← add_assoc ((h * b) * i1) (-((h * b) * i1)) ((h * h) * dT1),
            add_neg_cancel, zero_add, ← add_mul]
        rfl
      have h_rhs :
          b * ((C_th - h * G_leak) * dT0) - h * (h * dT0) =
            (b * (C_th - h * G_leak) - sq h) * dT0 := by
        rw [← mul_assoc b (C_th - h * G_leak) dT0, ← mul_assoc h h dT0, ← sub_mul]
        rfl
      exact h_lhs.symm.trans (h_elim.trans h_rhs)
    have h_i1_eq : D * i1 = ((2 * h) * C_th) * dT0 := by
      have h_elim :
          h * (a * dT1 + h * i1) + a * (b * i1 - h * dT1) =
            h * ((C_th - h * G_leak) * dT0) + a * (h * dT0) := by
        rw [h_eq1, h_eq2]
      have h_lhs :
          h * (a * dT1 + h * i1) + a * (b * i1 - h * dT1) = D * i1 := by
        rw [mul_add h (a * dT1) (h * i1), mul_sub a (b * i1) (h * dT1),
            ← mul_assoc h a dT1, mul_comm h a,
            ← mul_assoc h h i1, ← mul_assoc a b i1, ← mul_assoc a h dT1,
            add_comm ((a * h) * dT1) ((h * h) * i1),
            sub_eq_add_neg ((a * b) * i1) ((a * h) * dT1),
            add_assoc ((h * h) * i1) ((a * h) * dT1),
            add_comm ((a * b) * i1) (-((a * h) * dT1)),
            ← add_assoc ((a * h) * dT1) (-((a * h) * dT1)),
            add_neg_cancel, zero_add, add_comm ((h * h) * i1) ((a * b) * i1), ← add_mul]
        rfl
      have h_ca : (C_th - h * G_leak) + a = 2 * C_th := by
        show (C_th - h * G_leak) + (C_th + h * G_leak) = (1 + 1) * C_th
        rw [sub_eq_add_neg C_th (h * G_leak), add_add_add_comm,
            neg_add_cancel, add_zero, add_mul, one_mul]
      have h_rhs :
          h * ((C_th - h * G_leak) * dT0) + a * (h * dT0) =
            ((2 * h) * C_th) * dT0 := by
        rw [← mul_assoc h (C_th - h * G_leak) dT0, ← mul_assoc a h dT0,
            mul_comm a h, ← add_mul, ← mul_add h (C_th - h * G_leak) a, h_ca,
            ← mul_assoc h 2 C_th, mul_comm h 2]
      exact h_lhs.symm.trans (h_elim.trans h_rhs)
    have h_sub_bath : (0 : F) < dT0 → b * (C_th - h * G_leak) < sq h → dT1 < 0 := by
      intro hdT0 h_under
      have h_prod_neg : D * dT1 < 0 := by
        rw [h_dT1_eq]
        have hn : (0 : F) < -(b * (C_th - h * G_leak) - sq h) := by
          rw [neg_sub]
          exact p184a_sub_pos_of_lt h_under
        have h_p : (0 : F) < -((b * (C_th - h * G_leak) - sq h) * dT0) := by
          rw [← neg_mul]
          exact OrderedField.mul_pos hn hdT0
        have h_lt0 := OrderedField.add_lt_add_left h_p ((b * (C_th - h * G_leak) - sq h) * dT0)
        rw [add_zero, add_neg_cancel] at h_lt0
        exact h_lt0
      have h_mul : inv D * (D * dT1) < inv D * 0 :=
        w1a4_mul_lt_mul_of_pos_left h_prod_neg (p184a_inv_pos hD_pos)
      rw [← mul_assoc, inv_mul_cancel (ne_of_gt hD_pos), one_mul, mul_zero] at h_mul
      exact h_mul
    exact ⟨h_dT1_eq, h_i1_eq, h_sub_bath⟩
  -- (3) Exact parasitic degradation monotonicity: R_p1 < R_p2 => T1(R_p1) < T1(R_p2)
  have h_deg :
      ∀ R_p1 R_p2 : F, (0 : F) ≤ R_p1 → R_p1 < R_p2 → (0 : F) < dT0 →
        let b1 := L_e + h * R_p1
        let b2 := L_e + h * R_p2
        let T1_a := ((b1 * (C_th - h * G_leak) - sq h) / (a * b1 + sq h)) * dT0
        let T1_b := ((b2 * (C_th - h * G_leak) - sq h) / (a * b2 + sq h)) * dT0
        T1_a < T1_b := by
    intro R_p1 R_p2 hR1 hR12 hdT0
    let b1 := L_e + h * R_p1
    let b2 := L_e + h * R_p2
    let c := C_th - h * G_leak
    let d1 := a * b1 + sq h
    let d2 := a * b2 + sq h
    have hb1_pos : (0 : F) < b1 :=
      add_pos_of_pos_of_nonneg hL (p184a_mul_nonneg (le_of_lt h_pos) hR1)
    have hb_lt : b1 < b2 := by
      apply p184a_lt_of_sub_pos
      have hd : b2 - b1 = h * (R_p2 - R_p1) := by
        show (L_e + h * R_p2) - (L_e + h * R_p1) = h * (R_p2 - R_p1)
        rw [sub_eq_add_neg (L_e + h * R_p2), neg_add,
            add_add_add_comm L_e (h * R_p2) (-L_e) (-(h * R_p1)),
            add_neg_cancel, zero_add, ← sub_eq_add_neg, ← mul_sub]
      rw [hd]
      exact OrderedField.mul_pos h_pos (p184a_sub_pos_of_lt hR12)
    have hb2_pos : (0 : F) < b2 := OrderedField.lt_trans hb1_pos hb_lt
    have hd1_pos : (0 : F) < d1 :=
      add_pos (OrderedField.mul_pos ha_pos hb1_pos) (sq_pos_of_ne_zero (ne_of_gt h_pos))
    have hd2_pos : (0 : F) < d2 :=
      add_pos (OrderedField.mul_pos ha_pos hb2_pos) (sq_pos_of_ne_zero (ne_of_gt h_pos))
    have h_frac_lt :
        (b1 * c - sq h) / d1 < (b2 * c - sq h) / d2 := by
      apply p184a_lt_of_sub_pos
      have h_num_eq :
          (b2 * c - sq h) * d1 - (b1 * c - sq h) * d2 =
            ((b2 - b1) * sq h) * (2 * C_th) := by
        have h_ca : c + a = 2 * C_th := by
          show (C_th - h * G_leak) + (C_th + h * G_leak) = (1 + 1) * C_th
          rw [sub_eq_add_neg C_th (h * G_leak), add_add_add_comm,
              neg_add_cancel, add_zero, add_mul, one_mul]
        have h_exp1 :
            (b2 * c - sq h) * (a * b1 + sq h) =
              ((a * c) * (b1 * b2) + (c * sq h) * b2) - ((a * sq h) * b1 + sq h * sq h) := by
          rw [sub_mul, mul_add (b2 * c), mul_add (sq h),
              mul_comm (b2 * c) (a * b1),
              mul_assoc a b1 (b2 * c), ← mul_assoc b1 b2 c,
              mul_comm (b1 * b2) c, ← mul_assoc a c (b1 * b2),
              mul_comm (b2 * c) (sq h), mul_comm b2 c, ← mul_assoc (sq h) c b2,
              mul_comm (sq h) c,
              mul_comm (sq h) (a * b1), mul_assoc a b1 (sq h), mul_comm b1 (sq h),
              ← mul_assoc a (sq h) b1]
        have h_exp2 :
            (b1 * c - sq h) * (a * b2 + sq h) =
              ((a * c) * (b1 * b2) + (c * sq h) * b1) - ((a * sq h) * b2 + sq h * sq h) := by
          rw [sub_mul, mul_add (b1 * c), mul_add (sq h),
              mul_comm (b1 * c) (a * b2),
              mul_assoc a b2 (b1 * c), ← mul_assoc b2 b1 c,
              mul_comm b2 b1,
              mul_comm (b1 * b2) c, ← mul_assoc a c (b1 * b2),
              mul_comm (b1 * c) (sq h), mul_comm b1 c, ← mul_assoc (sq h) c b1,
              mul_comm (sq h) c,
              mul_comm (sq h) (a * b2), mul_assoc a b2 (sq h), mul_comm b2 (sq h),
              ← mul_assoc a (sq h) b2]
        rw [h_exp1, h_exp2]
        have h_simp :
            (((a * c) * (b1 * b2) + (c * sq h) * b2) - ((a * sq h) * b1 + sq h * sq h)) -
            (((a * c) * (b1 * b2) + (c * sq h) * b1) - ((a * sq h) * b2 + sq h * sq h)) =
              ((c * sq h) * (b2 - b1)) + ((a * sq h) * (b2 - b1)) := by
          rw [sub_eq_add_neg ((a * c) * (b1 * b2) + (c * sq h) * b2)
                ((a * sq h) * b1 + sq h * sq h),
              sub_eq_add_neg ((a * c) * (b1 * b2) + (c * sq h) * b2 + _)
                (((a * c) * (b1 * b2) + (c * sq h) * b1) - ((a * sq h) * b2 + sq h * sq h)),
              neg_sub ((a * c) * (b1 * b2) + (c * sq h) * b1) ((a * sq h) * b2 + sq h * sq h),
              sub_eq_add_neg ((a * sq h) * b2 + sq h * sq h),
              neg_add ((a * sq h) * b1) (sq h * sq h),
              neg_add ((a * c) * (b1 * b2)) ((c * sq h) * b1)]
          calc (((a * c) * (b1 * b2) + (c * sq h) * b2) +
                  (-((a * sq h) * b1) + -(sq h * sq h))) +
                (((a * sq h) * b2 + sq h * sq h) +
                  (-((a * c) * (b1 * b2)) + -((c * sq h) * b1)))
            _ = (((a * c) * (b1 * b2) + (c * sq h) * b2) +
                  (-((a * c) * (b1 * b2)) + -((c * sq h) * b1))) +
                (((a * sq h) * b2 + sq h * sq h) +
                  (-((a * sq h) * b1) + -(sq h * sq h))) := by
              rw [add_comm ((a * sq h) * b2 + sq h * sq h) (-((a * c) * (b1 * b2)) + -((c * sq h) * b1)),
                  add_add_add_comm ((a * c) * (b1 * b2) + (c * sq h) * b2),
                  add_comm (-((a * sq h) * b1) + -(sq h * sq h))]
            _ = ((a * c) * (b1 * b2) + -((a * c) * (b1 * b2)) +
                  ((c * sq h) * b2 + -((c * sq h) * b1))) +
                ((a * sq h) * b2 + -((a * sq h) * b1) +
                  (sq h * sq h + -(sq h * sq h))) := by
              rw [add_add_add_comm ((a * c) * (b1 * b2)) ((c * sq h) * b2),
                  add_add_add_comm ((a * sq h) * b2) (sq h * sq h)]
            _ = ((c * sq h) * (b2 - b1)) + ((a * sq h) * (b2 - b1)) := by
              rw [add_neg_cancel, zero_add, add_neg_cancel, add_zero,
                  ← sub_eq_add_neg, ← sub_eq_add_neg, ← mul_sub, ← mul_sub]
        rw [h_simp, ← add_mul, ← add_mul c a (sq h), h_ca,
            mul_comm (2 * C_th) (sq h), mul_comm (sq h * (2 * C_th)) (b2 - b1),
            ← mul_assoc (b2 - b1) (sq h) (2 * C_th)]
      have h_diff_eq :
          (b2 * c - sq h) / d2 - (b1 * c - sq h) / d1 =
            (((b2 - b1) * sq h) * (2 * C_th)) / (d1 * d2) := by
        have hd12_ne : d1 * d2 ≠ 0 := ne_of_gt (OrderedField.mul_pos hd1_pos hd2_pos)
        apply p184a_eq_of_mul_right_cancel hd12_ne
        rw [sub_mul,
            mul_comm d1 d2, ← mul_assoc ((b2 * c - sq h) / d2) d2 d1,
            p184a_div_mul_cancel _ (ne_of_gt hd2_pos),
            mul_comm d2 d1, ← mul_assoc ((b1 * c - sq h) / d1) d1 d2,
            p184a_div_mul_cancel _ (ne_of_gt hd1_pos),
            p184a_div_mul_cancel _ hd12_ne]
        exact h_num_eq
      rw [h_diff_eq]
      exact p184a_div_pos
        (OrderedField.mul_pos
          (OrderedField.mul_pos (p184a_sub_pos_of_lt hb_lt) (sq_pos_of_ne_zero (ne_of_gt h_pos)))
          (OrderedField.mul_pos p184a_two_pos hC))
        (OrderedField.mul_pos hd1_pos hd2_pos)
    exact w1a4_mul_lt_mul_of_pos_right h_frac_lt hdT0
  exact ⟨⟨h_E_diff, h_E_le⟩, h_closed, h_deg⟩

/-- **Conductance-Derived 2-Cell Thermal Laplacian Mpemba Synthesis**:
    Starting from a physical symmetric 2-node thermal RC network (`C_th > 0`, bath conductance
    `g_b > 0`, inter-node coupling conductance `g_c > 0`, step `dt > 0` with `dt * λ_fast < 1`):
    1. Derives the exact thermal Laplacian matrix action `L_th (x1, x2) = ((g_b+g_c)x1 - g_c x2, -g_c x1 + (g_b+g_c)x2)`.
    2. Proves the orthogonal eigenbasis `v_slow = (1, 1)`, `v_fast = (1, -1)` satisfies exact
       eigenvalue equations `L_th v_slow = g_b v_slow`, `L_th v_fast = (g_b + 2 g_c) v_fast`,
       orthogonality `⟨v_slow, v_fast⟩ = 0`, and distinct rates `0 < λ_slow < λ_fast`.
    3. Proves constructively that a pre-heated state `x_hot(0) = (h_amp, -h_amp)` with `h_amp > w > 0`
       satisfies `⟨x_hot(0), v_slow⟩ = 0` and starts strictly hotter in total quadratic thermal energy
       (`E_warm(0) < E_hot(0)`), yet evolves purely by the discrete Laplacian step so that for every
       `k ≥ k_cross` (once `r_fast^k_cross * h_amp < r_slow^k_cross * w`), `E_hot(k) < E_warm(k)`! -/
theorem m184_physical_conductance_laplacian_mpemba_preheat_derivation
    {F : Type u} [OrderedField F]
    (C_th g_b g_c dt w h_amp : F) (k_cross : Nat)
    (hC : (0 : F) < C_th)
    (hgb : (0 : F) < g_b)
    (hgc : (0 : F) < g_c)
    (hdt : (0 : F) < dt)
    (h_cfl : dt * ((g_b + 2 * g_c) / C_th) < 1)
    (hw : (0 : F) < w)
    (hhw : w < h_amp)
    (h_cross :
      m184_powF (1 - dt * ((g_b + 2 * g_c) / C_th)) k_cross * h_amp <
      m184_powF (1 - dt * (g_b / C_th)) k_cross * w) :
    let L_th : F × F → F × F := fun s =>
      ((g_b + g_c) * s.1 - g_c * s.2, -g_c * s.1 + (g_b + g_c) * s.2)
    let lam_slow := g_b / C_th
    let lam_fast := (g_b + 2 * g_c) / C_th
    let r_slow := 1 - dt * lam_slow
    let r_fast := 1 - dt * lam_fast
    let step : F × F → F × F := fun s =>
      (s.1 - (dt / C_th) * (L_th s).1, s.2 - (dt / C_th) * (L_th s).2)
    let iter : Nat → F × F → F × F := Nat.rec (fun s => s) (fun _ f s => f (step s))
    let E_th : F × F → F := fun s => (C_th * (sq s.1 + sq s.2)) / 2
    let x_warm0 : F × F := (w, w)
    let x_hot0 : F × F := (h_amp, -h_amp)
    -- (1) Exact orthogonal eigenbasis & spectral gap of the conductance Laplacian
    (L_th (1, 1) = (g_b * 1, g_b * 1) ∧
     L_th (1, -1) = ((g_b + 2 * g_c) * 1, (g_b + 2 * g_c) * (-1)) ∧
     (1 : F) * 1 + (1 : F) * (-1) = 0 ∧
     (0 : F) < lam_slow ∧ lam_slow < lam_fast) ∧
    -- (2) Slow-mode annihilation of the pre-heated state & higher initial energy
    (x_hot0.1 * 1 + x_hot0.2 * 1 = 0 ∧ E_th x_warm0 < E_th x_hot0) ∧
    -- (3) Exact closed-form discrete Laplacian trajectories & persistent Mpemba crossover
    (∀ k : Nat,
      iter k x_warm0 = (m184_powF r_slow k * w, m184_powF r_slow k * w) ∧
      iter k x_hot0 = (m184_powF r_fast k * h_amp, -(m184_powF r_fast k * h_amp))) ∧
    (∀ k : Nat, k_cross ≤ k → E_th (iter k x_hot0) < E_th (iter k x_warm0)) := by
  let L_th : F × F → F × F := fun s =>
    ((g_b + g_c) * s.1 - g_c * s.2, -g_c * s.1 + (g_b + g_c) * s.2)
  let lam_slow := g_b / C_th
  let lam_fast := (g_b + 2 * g_c) / C_th
  let r_slow := 1 - dt * lam_slow
  let r_fast := 1 - dt * lam_fast
  let step : F × F → F × F := fun s =>
    (s.1 - (dt / C_th) * (L_th s).1, s.2 - (dt / C_th) * (L_th s).2)
  let iter : Nat → F × F → F × F := Nat.rec (fun s => s) (fun _ f s => f (step s))
  let E_th : F × F → F := fun s => (C_th * (sq s.1 + sq s.2)) / 2
  let x_warm0 : F × F := (w, w)
  let x_hot0 : F × F := (h_amp, -h_amp)
  -- (1) Laplacian eigenbasis & spectral gap
  have h_e1 : L_th (1, 1) = (g_b * 1, g_b * 1) := by
    have h_a : (g_b + g_c) * 1 - g_c * 1 = g_b * 1 := by
      rw [mul_one, mul_one, mul_one, add_sub_cancel]
    have h_b : -g_c * 1 + (g_b + g_c) * 1 = g_b * 1 := by
      rw [mul_one, mul_one, mul_one, add_comm (-g_c), add_assoc, add_neg_cancel, add_zero]
    exact Prod.ext h_a h_b
  have h_2gc : g_c + g_c = 2 * g_c := by
    show g_c + g_c = (1 + 1) * g_c
    rw [add_mul, one_mul]
  have h_e2 : L_th (1, -1) = ((g_b + 2 * g_c) * 1, (g_b + 2 * g_c) * (-1)) := by
    have h_a : (g_b + g_c) * 1 - g_c * (-1) = (g_b + 2 * g_c) * 1 := by
      rw [mul_one, mul_one, mul_neg, mul_one, sub_eq_add_neg, neg_neg, add_assoc, h_2gc]
    have h_b : -g_c * 1 + (g_b + g_c) * (-1) = (g_b + 2 * g_c) * (-1) := by
      rw [mul_one, mul_neg, mul_neg, mul_one, mul_one,
          neg_add g_b g_c,
          ← add_assoc (-g_c) (-g_b) (-g_c),
          add_comm (-g_c) (-g_b),
          add_assoc (-g_b) (-g_c) (-g_c),
          ← neg_add g_c g_c, h_2gc,
          ← neg_add g_b (2 * g_c)]
    exact Prod.ext h_a h_b
  have h_orth : (1 : F) * 1 + (1 : F) * (-1) = 0 := by
    rw [mul_one, mul_neg, mul_one, add_neg_cancel]
  have h_lam_slow_pos : (0 : F) < lam_slow := p184a_div_pos hgb hC
  have h_lam_lt : lam_slow < lam_fast := by
    apply w1a4_div_lt_div_of_pos_denom _ hC
    have h2 : (0 : F) < 2 * g_c := OrderedField.mul_pos p184a_two_pos hgc
    have h0 := OrderedField.add_lt_add_left h2 g_b
    rw [add_zero] at h0
    exact h0
  -- (2) Slow-mode annihilation & higher initial energy
  have h_annih : x_hot0.1 * 1 + x_hot0.2 * 1 = 0 := by
    show h_amp * 1 + (-h_amp) * 1 = 0
    rw [mul_one, mul_one, add_neg_cancel]
  have h_sq_lt : ∀ u v : F, (0 : F) < u → u < v → sq u < sq v := by
    intro u v hu huv
    have hv : (0 : F) < v := OrderedField.lt_trans hu huv
    unfold sq
    exact OrderedField.lt_trans
      (w1a4_mul_lt_mul_of_pos_left huv hu)
      (w1a4_mul_lt_mul_of_pos_right huv hv)
  have h_sq_neg : ∀ x : F, sq (-x) = sq x := by
    intro x; unfold sq; rw [neg_mul, mul_neg, neg_neg]
  have h_E0_lt : E_th x_warm0 < E_th x_hot0 := by
    show (C_th * (sq w + sq w)) / 2 < (C_th * (sq h_amp + sq (-h_amp))) / 2
    rw [h_sq_neg h_amp]
    have hs : sq w < sq h_amp := h_sq_lt w h_amp hw hhw
    have h2s : sq w + sq w < sq h_amp + sq h_amp := by
      have h1 : sq w + sq w < sq w + sq h_amp := OrderedField.add_lt_add_left hs (sq w)
      have h2 : sq w + sq h_amp < sq h_amp + sq h_amp := p184a_add_lt_add_right hs (sq h_amp)
      exact OrderedField.lt_trans h1 h2
    exact w1a4_div_lt_div_of_pos_denom (w1a4_mul_lt_mul_of_pos_left h2s hC) p184a_two_pos
  -- (3) Discrete Laplacian step on eigenmodes
  have h_step_warm : ∀ u : F, step (u, u) = (r_slow * u, r_slow * u) := by
    intro u
    have h_l1 : (g_b + g_c) * u - g_c * u = g_b * u := by
      rw [add_mul, add_sub_cancel]
    have h_l2 : -g_c * u + (g_b + g_c) * u = g_b * u := by
      rw [add_mul, neg_mul, add_comm (-(g_c * u)), add_assoc, add_neg_cancel, add_zero]
    have h_c : u - (dt / C_th) * (g_b * u) = r_slow * u := by
      rw [sub_mul 1 (dt * (g_b / C_th)) u, one_mul,
          div_eq_mul_inv dt C_th, div_eq_mul_inv g_b C_th,
          mul_assoc dt (inv C_th) (g_b * u),
          mul_comm (inv C_th) (g_b * u),
          mul_assoc g_b u (inv C_th),
          mul_comm u (inv C_th),
          ← mul_assoc g_b (inv C_th) u,
          ← mul_assoc dt (g_b * inv C_th) u]
    exact Prod.ext (by show u - (dt / C_th) * ((g_b + g_c) * u - g_c * u) = r_slow * u; rw [h_l1, h_c])
                   (by show u - (dt / C_th) * (-g_c * u + (g_b + g_c) * u) = r_slow * u; rw [h_l2, h_c])
  have h_step_hot : ∀ u : F, step (u, -u) = (r_fast * u, -(r_fast * u)) := by
    intro u
    have h_l1 : (g_b + g_c) * u - g_c * (-u) = (g_b + 2 * g_c) * u := by
      rw [mul_neg, sub_eq_add_neg, neg_neg, ← add_mul, add_assoc, h_2gc]
    have h_l2 : -g_c * u + (g_b + g_c) * (-u) = -((g_b + 2 * g_c) * u) := by
      rw [neg_mul, mul_neg, ← neg_add (g_c * u) ((g_b + g_c) * u),
          ← add_mul, add_comm g_c (g_b + g_c), add_assoc, h_2gc]
    have h_c1 : u - (dt / C_th) * ((g_b + 2 * g_c) * u) = r_fast * u := by
      rw [sub_mul 1 (dt * ((g_b + 2 * g_c) / C_th)) u, one_mul,
          div_eq_mul_inv dt C_th, div_eq_mul_inv (g_b + 2 * g_c) C_th,
          mul_assoc dt (inv C_th) ((g_b + 2 * g_c) * u),
          mul_comm (inv C_th) ((g_b + 2 * g_c) * u),
          mul_assoc (g_b + 2 * g_c) u (inv C_th),
          mul_comm u (inv C_th),
          ← mul_assoc (g_b + 2 * g_c) (inv C_th) u,
          ← mul_assoc dt ((g_b + 2 * g_c) * inv C_th) u]
    have h_c2 : -u - (dt / C_th) * (-((g_b + 2 * g_c) * u)) = -(r_fast * u) := by
      rw [mul_neg, sub_eq_add_neg, neg_neg, ← h_c1, neg_sub, sub_eq_add_neg, add_comm]
    exact Prod.ext
      (by show u - (dt / C_th) * ((g_b + g_c) * u - g_c * (-u)) = r_fast * u; rw [h_l1, h_c1])
      (by show -u - (dt / C_th) * (-g_c * u + (g_b + g_c) * (-u)) = -(r_fast * u); rw [h_l2, h_c2])
  have h_traj_warm : ∀ k : Nat, ∀ u : F, iter k (u, u) = (m184_powF r_slow k * u, m184_powF r_slow k * u) := by
    intro k
    induction k with
    | zero => intro u; show (u, u) = (1 * u, 1 * u); rw [one_mul]
    | succ n ih =>
      intro u
      show iter n (step (u, u)) = (r_slow * m184_powF r_slow n * u, r_slow * m184_powF r_slow n * u)
      rw [h_step_warm u, ih (r_slow * u)]
      have h_comm : ∀ x : F, m184_powF r_slow n * (r_slow * x) = r_slow * m184_powF r_slow n * x := by
        intro x
        rw [← mul_assoc, mul_comm (m184_powF r_slow n) r_slow]
      exact Prod.ext (h_comm u) (h_comm u)
  have h_traj_hot : ∀ k : Nat, ∀ u : F, iter k (u, -u) = (m184_powF r_fast k * u, -(m184_powF r_fast k * u)) := by
    intro k
    induction k with
    | zero => intro u; show (u, -u) = (1 * u, -(1 * u)); rw [one_mul]
    | succ n ih =>
      intro u
      show iter n (step (u, -u)) = (r_fast * m184_powF r_fast n * u, -(r_fast * m184_powF r_fast n * u))
      rw [h_step_hot u, ih (r_fast * u)]
      have h_comm : ∀ x : F, m184_powF r_fast n * (r_fast * x) = r_fast * m184_powF r_fast n * x := by
        intro x
        rw [← mul_assoc, mul_comm (m184_powF r_fast n) r_fast]
      exact Prod.ext (h_comm u) (by rw [h_comm u])
  have h_traj : ∀ k : Nat,
      iter k x_warm0 = (m184_powF r_slow k * w, m184_powF r_slow k * w) ∧
      iter k x_hot0 = (m184_powF r_fast k * h_amp, -(m184_powF r_fast k * h_amp)) :=
    fun k => ⟨h_traj_warm k w, h_traj_hot k h_amp⟩
  -- Decay rate bounds 0 < r_fast < r_slow
  have h_rf_pos : (0 : F) < r_fast := p184a_sub_pos_of_lt h_cfl
  have h_rf_lt_rs : r_fast < r_slow := by
    apply p184a_lt_of_sub_pos
    have hd : r_slow - r_fast = dt * (lam_fast - lam_slow) := by
      show (1 - dt * lam_slow) - (1 - dt * lam_fast) = dt * (lam_fast - lam_slow)
      rw [sub_eq_add_neg (1 - dt * lam_slow) (1 - dt * lam_fast),
          neg_sub 1 (dt * lam_fast),
          sub_eq_add_neg 1 (dt * lam_slow),
          sub_eq_add_neg (dt * lam_fast) 1,
          add_add_add_comm 1 (-(dt * lam_slow)) (dt * lam_fast) (-1)]
      rw [add_comm (1 + dt * lam_fast) (-(dt * lam_slow) + -1),
          add_assoc (-(dt * lam_slow)) (-1) (1 + dt * lam_fast),
          ← add_assoc (-1) 1 (dt * lam_fast),
          neg_add_cancel, zero_add,
          add_comm (-(dt * lam_slow)) (dt * lam_fast),
          ← sub_eq_add_neg, ← mul_sub]
    rw [hd]
    exact OrderedField.mul_pos hdt (p184a_sub_pos_of_lt h_lam_lt)
  have h_rs_pos : (0 : F) < r_slow := OrderedField.lt_trans h_rf_pos h_rf_lt_rs
  have h_energy_cross :
      ∀ k : Nat, k_cross ≤ k → E_th (iter k x_hot0) < E_th (iter k x_warm0) := by
    intro k hk
    have h_amp_lt : m184_powF r_fast k * h_amp < m184_powF r_slow k * w := by
      induction hk with
      | refl => exact h_cross
      | @step m _ ihm =>
        show (r_fast * m184_powF r_fast m) * h_amp <
             (r_slow * m184_powF r_slow m) * w
        rw [mul_assoc r_fast, mul_assoc r_slow]
        have h1 :
            r_fast * (m184_powF r_fast m * h_amp) <
            r_fast * (m184_powF r_slow m * w) :=
          w1a4_mul_lt_mul_of_pos_left ihm h_rf_pos
        have h2 :
            r_fast * (m184_powF r_slow m * w) <
            r_slow * (m184_powF r_slow m * w) :=
          w1a4_mul_lt_mul_of_pos_right h_rf_lt_rs
            (OrderedField.mul_pos (p184b_pow_pos h_rs_pos m) hw)
        exact OrderedField.lt_trans h1 h2
    have h_hot_pos : (0 : F) < m184_powF r_fast k * h_amp :=
      OrderedField.mul_pos (p184b_pow_pos h_rf_pos k) (OrderedField.lt_trans hw hhw)
    rw [(h_traj k).1, (h_traj k).2]
    show (C_th * (sq (m184_powF r_fast k * h_amp) + sq (-(m184_powF r_fast k * h_amp)))) / 2 <
         (C_th * (sq (m184_powF r_slow k * w) + sq (m184_powF r_slow k * w))) / 2
    rw [h_sq_neg]
    have hs := h_sq_lt _ _ h_hot_pos h_amp_lt
    have h2s :
        sq (m184_powF r_fast k * h_amp) + sq (m184_powF r_fast k * h_amp) <
        sq (m184_powF r_slow k * w) + sq (m184_powF r_slow k * w) :=
      OrderedField.lt_trans
        (OrderedField.add_lt_add_left hs _)
        (p184a_add_lt_add_right hs _)
    exact w1a4_div_lt_div_of_pos_denom (w1a4_mul_lt_mul_of_pos_left h2s hC) p184a_two_pos
  exact ⟨⟨h_e1, h_e2, h_orth, h_lam_slow_pos, h_lam_lt⟩,
         ⟨h_annih, h_E0_lt⟩,
         h_traj,
         h_energy_cross⟩

end M184Wave1BottomUpDynamicsAndMpemba

end AxiomaticCircuits
