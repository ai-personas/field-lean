/-! ## Module 115: Black-Box Multi-Port Foster Pole-Residue Symplectic Quantization (`BBQ`), Energy-Participation Ratios (`EPR`, `χ_{mn}^2 = 4 α_m α_n`), & Purcell Notch-Filter Circuit Topology (`Init`-Only, Zero `Classical.choice`) -/

section BlackBoxFosterQuantizationEnergyParticipationAndPurcellTopologyModule

variable {F : Type u} [OrderedField F]

/-- Recursive natural power `base^k` over `OrderedField F` for `K`-stage Purcell filter ladders. -/
def m115Pow (base : F) : Nat → F
  | 0 => 1
  | k + 1 => m115Pow base k * base

/-- **Theorem 115.1 (Unfiltered Direct-Coupled Readout Purcell Decay vs. Measurement-Speed Bottleneck — No-Go)**:
    When a superconducting qubit is dispersively coupled (`0 < g`, detuning `0 < Δ`) directly to an
    unfiltered readout transmission port of linewidth `0 < κ`, the radiative Purcell relaxation rate
    `Γ_P(κ) = κ * sq (g / Δ)` is strictly positive AND increases strictly linearly with readout speed
    (`0 < κ_1 < κ_2 ⟹ Γ_P(κ_1) < Γ_P(κ_2)`), forbidding fast readout without degrading unfiltered `T_1`. -/
theorem invented_m115_direct_unfiltered_readout_purcell_radiative_decay_bottleneck_nogo
    {g delta k1 k2 : F}
    (hg : (0 : F) < g) (hd : (0 : F) < delta)
    (hk1 : (0 : F) < k1) (hlt : k1 < k2) :
    let ratio_sq := sq (g / delta)
    ((0 : F) < k1 * ratio_sq) ∧ (k1 * ratio_sq < k2 * ratio_sq) := by
  dsimp only
  have hr_pos : (0 : F) < g / delta := div_pos hg hd
  have hrsq_pos : (0 : F) < sq (g / delta) := sq_pos_of_ne_zero (ne_of_gt hr_pos)
  exact ⟨OrderedField.mul_pos hk1 hrsq_pos, mul_lt_mul_of_pos_right hlt hrsq_pos⟩

/-- **Theorem 115.2 (Multi-Port Foster Pole-Residue Rank-One Transformer Positive-Semidefiniteness)**:
    In Cauer–Foster multi-port lossless synthesis `Y_{ab}(s) = ∑_m (s * t_{m,a} * t_{m,b}) / (s^2 + ω_m^2)`,
    each pole's `P × P` transformer residue matrix `R^{(m)}_{ab} = t_{m,a} * t_{m,b}` satisfies the exact
    factorization `∑_a ∑_b v_a * (t_{m,a} * t_{m,b}) * v_b = sq (∑_a t_{m,a} * v_a) ≥ 0` for all `v : Fin P → F`. -/
theorem invented_m115_multiport_foster_pole_residue_rank_one_transformer_psd
    {P : Nat} (t_m v : Fin P → F) :
    let q_form := finSum P (fun a => finSum P (fun b => v a * (t_m a * t_m b) * v b))
    q_form = sq (finSum P (fun a => t_m a * v a)) ∧ (0 : F) ≤ q_form := by
  dsimp only
  have h_fac :
      finSum P (fun a => finSum P (fun b => v a * (t_m a * t_m b) * v b)) =
      sq (finSum P (fun a => t_m a * v a)) := by
    unfold sq
    calc finSum P (fun a => finSum P (fun b => v a * (t_m a * t_m b) * v b))
      _ = finSum P (fun a => finSum P (fun b => (t_m a * v a) * (t_m b * v b))) := by
          apply finSum_congr; intro a
          apply finSum_congr; intro b
          rw [← mul_assoc (v a) (t_m a) (t_m b), mul_comm (v a) (t_m a),
              mul_assoc (t_m a * v a) (t_m b) (v b)]
      _ = finSum P (fun a => (t_m a * v a) * finSum P (fun b => t_m b * v b)) :=
          finSum_congr (fun a => (mul_finSum P (t_m a * v a) _).symm)
      _ = (finSum P (fun b => t_m b * v b)) * (finSum P (fun a => t_m a * v a)) := by
          rw [mul_finSum P (finSum P (fun b => t_m b * v b)) _]
          exact finSum_congr (fun a => mul_comm (t_m a * v a) _)
  refine ⟨h_fac, ?_⟩
  rw [h_fac]
  exact sq_nonneg _

/-- **Theorem 115.3 (Black-Box Quantization `BBQ` Zero-Point Phase Variance Capacitance Scaling)**:
    For effective Planck constant `0 < hbar_eff` and effective mode capacitance `0 < C_1 < C_2`,
    zero-point phase variance `φ_zpf^2 = hbar_eff / (2 * C_m)` is strictly positive and decreases
    strictly with larger shunting mode capacitance. -/
theorem invented_m115_bbq_zero_point_phase_fluctuation_capacitance_scaling
    {hbar_eff C_1 C_2 : F}
    (hh : (0 : F) < hbar_eff) (hC1 : (0 : F) < C_1) (hlt : C_1 < C_2) :
    let zpf1 := hbar_eff / (2 * C_1)
    let zpf2 := hbar_eff / (2 * C_2)
    (0 : F) < zpf2 ∧ zpf2 < zpf1 := by
  dsimp only
  have hC2 : (0 : F) < C_2 := OrderedField.lt_trans hC1 hlt
  have h2C1 : (0 : F) < 2 * C_1 := OrderedField.mul_pos two_pos hC1
  have h2C2 : (0 : F) < 2 * C_2 := OrderedField.mul_pos two_pos hC2
  have h2C1_ne : 2 * C_1 ≠ 0 := ne_of_gt h2C1
  have h2C2_ne : 2 * C_2 ≠ 0 := ne_of_gt h2C2
  have hP_pos : (0 : F) < (2 * C_1) * (2 * C_2) := OrderedField.mul_pos h2C1 h2C2
  have hP_ne : (2 * C_1) * (2 * C_2) ≠ 0 := ne_of_gt hP_pos
  have h_pos2 : (0 : F) < hbar_eff / (2 * C_2) := div_pos hh h2C2
  have h_diff :
      (hbar_eff / (2 * C_1)) - (hbar_eff / (2 * C_2)) =
      (hbar_eff * (2 * (C_2 - C_1))) / ((2 * C_1) * (2 * C_2)) := by
    apply eq_of_mul_right_cancel hP_ne
    rw [div_mul_cancel _ hP_ne, sub_mul,
        ← mul_assoc (hbar_eff / (2 * C_1)) (2 * C_1) (2 * C_2), div_mul_cancel _ h2C1_ne,
        mul_comm (2 * C_1) (2 * C_2),
        ← mul_assoc (hbar_eff / (2 * C_2)) (2 * C_2) (2 * C_1), div_mul_cancel _ h2C2_ne,
        ← mul_sub hbar_eff (2 * C_2) (2 * C_1), ← mul_sub 2 C_2 C_1]
  refine ⟨h_pos2, ?_⟩
  apply lt_of_sub_pos
  rw [h_diff]
  exact div_pos (OrderedField.mul_pos hh (OrderedField.mul_pos two_pos (sub_pos_of_lt hlt))) hP_pos

/-- **Theorem 115.4 (Minev–Devoret Energy-Participation-Ratio `EPR` Universal Sum Rule & Stray-Inductance Saturation)**:
    For a single Josephson junction sharing inductive energy `E_mode m ≥ 0` across `M` eigenmodes in the
    presence of stray linear inductive energy `E_lin ≥ 0` (`E_tot = E_lin + finSum M E_mode > 0`),
    the mode energy-participation ratios `p_m = E_mode m / E_tot` satisfy:
    1. `∀ m, 0 ≤ p_m`,
    2. `finSum M p ≤ 1`, AND
    3. `finSum M p = 1` **if and only if** `E_lin = 0`! -/
theorem invented_m115_epr_single_junction_energy_participation_sum_rule
    {M : Nat} (E_mode : Fin M → F) (E_lin : F)
    (h_mode_nn : ∀ m : Fin M, (0 : F) ≤ E_mode m)
    (h_lin_nn : (0 : F) ≤ E_lin)
    (h_tot_pos : (0 : F) < E_lin + finSum M E_mode) :
    let E_tot := E_lin + finSum M E_mode
    let p : Fin M → F := fun m => E_mode m / E_tot
    (∀ m : Fin M, (0 : F) ≤ p m) ∧
    (finSum M p ≤ 1) ∧
    (finSum M p = 1 ↔ E_lin = 0) := by
  dsimp only
  let E_tot := E_lin + finSum M E_mode
  have h_tot_ne : E_tot ≠ 0 := ne_of_gt h_tot_pos
  have h_tot_inv_nn : (0 : F) ≤ inv E_tot := le_of_lt (inv_pos h_tot_pos)
  have h_p_nn : ∀ m : Fin M, (0 : F) ≤ E_mode m / E_tot := by
    intro m
    rw [div_eq_mul_inv]
    exact mul_nonneg (h_mode_nn m) h_tot_inv_nn
  have h_sum_p : finSum M (fun m => E_mode m / E_tot) = (finSum M E_mode) / E_tot := by
    apply eq_of_mul_right_cancel h_tot_ne
    rw [div_mul_cancel _ h_tot_ne, mul_comm _ E_tot, mul_finSum M E_tot _]
    exact finSum_congr (fun m => by rw [mul_comm E_tot _, div_mul_cancel _ h_tot_ne])
  have h_gap : (1 : F) - finSum M (fun m => E_mode m / E_tot) = E_lin / E_tot := by
    rw [h_sum_p]
    apply eq_of_mul_right_cancel h_tot_ne
    rw [sub_mul, one_mul, div_mul_cancel _ h_tot_ne, div_mul_cancel _ h_tot_ne]
    dsimp only [E_tot]
    rw [add_sub_cancel]
  have h_le1 : finSum M (fun m => E_mode m / E_tot) ≤ 1 := by
    apply hyst_sub_nonneg_iff.mp
    rw [h_gap, div_eq_mul_inv]
    exact mul_nonneg h_lin_nn h_tot_inv_nn
  have h_iff : finSum M (fun m => E_mode m / E_tot) = 1 ↔ E_lin = 0 := by
    constructor
    · intro heq
      have hz : (1 : F) - finSum M (fun m => E_mode m / E_tot) = 0 := by rw [heq, sub_self]
      rw [h_gap] at hz
      calc E_lin = (E_lin / E_tot) * E_tot := (div_mul_cancel E_lin h_tot_ne).symm
        _ = 0 * E_tot := by rw [hz]
        _ = 0 := zero_mul E_tot
    · intro h0
      have h_g0 : (1 : F) - finSum M (fun m => E_mode m / E_tot) = 0 := by
        rw [h_gap, h0, div_eq_mul_inv, zero_mul]
      exact (sub_eq_zero_iff.mp h_g0).symm
  exact ⟨h_p_nn, h_le1, h_iff⟩

/-- **Theorem 115.5 (`EPR` Self-Kerr vs. Dispersive Cross-Kerr Exact Geometric-Mean Identity `χ_{mn}^2 = 4 α_m α_n`)**:
    In a multi-mode circuit with a single nonlinear Josephson junction (`kerr_scale = 1 / (8 * E_J)`),
    where mode `m` self-Kerr anharmonicity is `α_m = kerr_scale * sq (ω_m * p_m)` and inter-mode
    dispersive cross-Kerr coupling is `χ_{mn} = 2 * kerr_scale * ((ω_m * p_m) * (ω_n * p_n))`,
    **`sq χ_{mn} = 4 * (α_m * α_n)` holds identically** for all mode frequencies and participations! -/
theorem invented_m115_epr_self_kerr_and_cross_kerr_exact_geometric_mean_identity
    (kerr_scale w_m p_m w_n p_n : F) :
    let alpha_m := kerr_scale * sq (w_m * p_m)
    let alpha_n := kerr_scale * sq (w_n * p_n)
    let chi_mn  := (2 * kerr_scale) * ((w_m * p_m) * (w_n * p_n))
    sq chi_mn = 4 * (alpha_m * alpha_n) := by
  dsimp only
  unfold sq
  have h22 : (2 : F) * 2 = 4 := by
    show ((1 : F) + 1) * 2 = 4; rw [add_mul, one_mul]; rfl
  let A := w_m * p_m
  let B := w_n * p_n
  show ((2 * kerr_scale) * (A * B)) * ((2 * kerr_scale) * (A * B)) =
       4 * ((kerr_scale * (A * A)) * (kerr_scale * (B * B)))
  rw [mul_mul_mul_comm (2 * kerr_scale) (A * B) (2 * kerr_scale) (A * B),
      mul_mul_mul_comm 2 kerr_scale 2 kerr_scale, h22,
      mul_mul_mul_comm A B A B,
      mul_mul_mul_comm kerr_scale (A * A) kerr_scale (B * B),
      mul_assoc 4 (kerr_scale * kerr_scale) ((A * A) * (B * B))]

/-- **Theorem 115.6 (Two-Junction / `SNAIL` Multi-Path Cross-Kerr Cancellation Preserving Positive Self-Kerr)**:
    Combining a positive-Kerr junction `1` and an opposing negative-Kerr `SNAIL` element `2` with distinct
    mode-2/mode-1 participation ratios (`0 < r_1 < r_2`, `0 < s_1`) cancels inter-mode cross-Kerr
    `χ_{12} = 2 * (s_1 * r_1 - s_2 * r_2) = 0` (`s_2 = s_1 * (r_1 / r_2)`) while keeping qubit self-Kerr
    `α_1 = s_1 - s_2 > 0` strictly positive! -/
theorem invented_m115_multi_junction_destructive_cross_kerr_cancellation
    {s_1 r_1 r_2 : F}
    (hs1 : (0 : F) < s_1) (hr1 : (0 : F) < r_1) (hlt : r_1 < r_2) :
    let s_2 := s_1 * (r_1 / r_2)
    let chi_12 := 2 * (s_1 * r_1 - s_2 * r_2)
    let alpha_1 := s_1 - s_2
    chi_12 = 0 ∧ (0 : F) < alpha_1 := by
  dsimp only
  have hr2 : (0 : F) < r_2 := OrderedField.lt_trans hr1 hlt
  have hr2_ne : r_2 ≠ 0 := ne_of_gt hr2
  have h_chi : 2 * (s_1 * r_1 - (s_1 * (r_1 / r_2)) * r_2) = 0 := by
    rw [mul_assoc s_1 (r_1 / r_2) r_2, div_mul_cancel _ hr2_ne, sub_self, mul_zero]
  have h_alpha_eq : s_1 - s_1 * (r_1 / r_2) = (s_1 * (r_2 - r_1)) / r_2 := by
    apply eq_of_mul_right_cancel hr2_ne
    rw [div_mul_cancel _ hr2_ne, sub_mul, mul_assoc s_1 (r_1 / r_2) r_2,
        div_mul_cancel _ hr2_ne, mul_sub s_1 r_2 r_1]
  refine ⟨h_chi, ?_⟩
  rw [h_alpha_eq]
  exact div_pos (OrderedField.mul_pos hs1 (sub_pos_of_lt hlt)) hr2

/-- **Theorem 115.7 (Bandpass Purcell Filter Fourth-Order Detuning Radiative Suppression Law)**:
    Filtering the readout port through a bandpass resonator of half-linewidth `κ_h = κ_f / 2 > 0` detuned
    by `Δ > 0` from the qubit multiplies unfiltered Purcell decay `Γ_P > 0` by `sq κ_h / (sq κ_h + sq Δ)`,
    satisfying `0 < Γ_filt < Γ_P` and `Γ_filt < Γ_P * sq (κ_h / Δ)`. -/
theorem invented_m115_bandpass_purcell_filter_fourth_order_detuning_suppression
    {Gamma_P k_h delta : F}
    (hG : (0 : F) < Gamma_P) (hk : (0 : F) < k_h) (hd : (0 : F) < delta) :
    let Gamma_filt := Gamma_P * (sq k_h / (sq k_h + sq delta))
    (0 : F) < Gamma_filt ∧
    Gamma_filt < Gamma_P ∧
    Gamma_filt < Gamma_P * sq (k_h / delta) := by
  dsimp only
  have hksq : (0 : F) < sq k_h := sq_pos_of_ne_zero (ne_of_gt hk)
  have hdsq : (0 : F) < sq delta := sq_pos_of_ne_zero (ne_of_gt hd)
  have hSum : (0 : F) < sq k_h + sq delta := add_pos hksq hdsq
  have hSum_ne : sq k_h + sq delta ≠ 0 := ne_of_gt hSum
  have hd_ne : delta ≠ 0 := ne_of_gt hd
  have hdsq_ne : sq delta ≠ 0 := ne_of_gt hdsq
  have h_pos : (0 : F) < Gamma_P * (sq k_h / (sq k_h + sq delta)) :=
    OrderedField.mul_pos hG (div_pos hksq hSum)
  have h_lt1 : sq k_h / (sq k_h + sq delta) < 1 := by
    apply lt_of_sub_pos
    have hd1 : (1 : F) - (sq k_h / (sq k_h + sq delta)) = sq delta / (sq k_h + sq delta) := by
      apply eq_of_mul_right_cancel hSum_ne
      rw [sub_mul, one_mul, div_mul_cancel _ hSum_ne, div_mul_cancel _ hSum_ne,
          add_comm (sq k_h) (sq delta), add_sub_cancel]
    rw [hd1]; exact div_pos hdsq hSum
  have h2 : Gamma_P * (sq k_h / (sq k_h + sq delta)) < Gamma_P := by
    have hm := mul_lt_mul_of_pos_left h_lt1 hG
    rw [mul_one] at hm
    exact hm
  have h_sq_div : sq (k_h / delta) = sq k_h / sq delta := by
    have hdd_ne : delta * delta ≠ 0 := mul_ne_zero hd_ne hd_ne
    unfold sq
    apply eq_of_mul_right_cancel hdd_ne
    rw [div_mul_cancel _ hdd_ne,
        mul_mul_mul_comm (k_h / delta) (k_h / delta) delta delta,
        div_mul_cancel _ hd_ne]
  have h_lt_rat : sq k_h / (sq k_h + sq delta) < sq (k_h / delta) := by
    rw [h_sq_div]
    apply lt_of_sub_pos
    have hP_pos : (0 : F) < sq delta * (sq k_h + sq delta) := OrderedField.mul_pos hdsq hSum
    have hP_ne : sq delta * (sq k_h + sq delta) ≠ 0 := ne_of_gt hP_pos
    have hd2 : (sq k_h / sq delta) - (sq k_h / (sq k_h + sq delta)) =
        (sq k_h * sq k_h) / (sq delta * (sq k_h + sq delta)) := by
      apply eq_of_mul_right_cancel hP_ne
      rw [div_mul_cancel _ hP_ne, sub_mul,
          ← mul_assoc (sq k_h / sq delta) (sq delta) (sq k_h + sq delta), div_mul_cancel _ hdsq_ne,
          mul_comm (sq delta) (sq k_h + sq delta),
          ← mul_assoc (sq k_h / (sq k_h + sq delta)) (sq k_h + sq delta) (sq delta),
          div_mul_cancel _ hSum_ne,
          mul_add (sq k_h) (sq k_h) (sq delta), add_sub_cancel]
    rw [hd2]
    exact div_pos (OrderedField.mul_pos hksq hksq) hP_pos
  exact ⟨h_pos, h2, mul_lt_mul_of_pos_left h_lt_rat hG⟩

/-- **Theorem 115.8 (Intrinsic Capacitive-Feedthrough Purcell Notch Filter — Exact Zero Radiative Coupling at `ω_q`)**:
    In an intrinsic Purcell-notch readout topology `Y_trans(w) = w * (C_f - M_cpl / (1 + sq w * L_r * C_r))`,
    setting `M_cpl = C_f * (1 + sq w_q * L_r * C_r)` produces an **exact transmission zero `Y_trans(w_q) = 0`**
    at the qubit frequency while preserving strictly positive readout coupling `0 < Y_trans(w_r)` for `0 < w_q < w_r`! -/
theorem invented_m115_intrinsic_purcell_notch_zero_transmission_infinite_radiative_t1
    {C_f L_r C_r w_q w_r : F}
    (hCf : (0 : F) < C_f) (hLr : (0 : F) < L_r) (hCr : (0 : F) < C_r)
    (hwq : (0 : F) < w_q) (hlt : w_q < w_r) :
    let D := fun w : F => (1 : F) + sq w * (L_r * C_r)
    let M_cpl := C_f * D w_q
    let Y_trans := fun w : F => w * (C_f - (M_cpl / D w))
    Y_trans w_q = 0 ∧ (0 : F) < Y_trans w_r := by
  dsimp only
  have hLC : (0 : F) < L_r * C_r := OrderedField.mul_pos hLr hCr
  have hwr : (0 : F) < w_r := OrderedField.lt_trans hwq hlt
  have h01 : (0 : F) < (1 : F) := OrderedField.zero_lt_one
  have hDq_pos : (0 : F) < 1 + sq w_q * (L_r * C_r) :=
    add_pos h01 (OrderedField.mul_pos (sq_pos_of_ne_zero (ne_of_gt hwq)) hLC)
  have hDr_pos : (0 : F) < 1 + sq w_r * (L_r * C_r) :=
    add_pos h01 (OrderedField.mul_pos (sq_pos_of_ne_zero (ne_of_gt hwr)) hLC)
  have hDq_ne : 1 + sq w_q * (L_r * C_r) ≠ 0 := ne_of_gt hDq_pos
  have hDr_ne : 1 + sq w_r * (L_r * C_r) ≠ 0 := ne_of_gt hDr_pos
  have h_notch : w_q * (C_f - ((C_f * (1 + sq w_q * (L_r * C_r))) / (1 + sq w_q * (L_r * C_r)))) = 0 := by
    rw [mul_div_cancel_right C_f hDq_ne, sub_self, mul_zero]
  have h_sq_lt : sq w_q < sq w_r := by
    apply lt_of_sub_pos
    have hd : sq w_r - sq w_q = (w_r - w_q) * (w_r + w_q) := by
      unfold sq
      rw [sub_mul, mul_add w_r w_r w_q, mul_add w_q w_r w_q, mul_comm w_q w_r,
          sub_eq_add_neg (w_r * w_r + w_r * w_q) (w_r * w_q + w_q * w_q),
          neg_add,
          add_assoc (w_r * w_r) (w_r * w_q) (-(w_r * w_q) + -(w_q * w_q)),
          ← add_assoc (w_r * w_q) (-(w_r * w_q)) (-(w_q * w_q)),
          add_neg_cancel, zero_add, ← sub_eq_add_neg]
    rw [hd]
    exact OrderedField.mul_pos (sub_pos_of_lt hlt) (add_pos hwr hwq)
  have h_D_diff : (1 + sq w_r * (L_r * C_r)) - (1 + sq w_q * (L_r * C_r)) =
      (sq w_r - sq w_q) * (L_r * C_r) := by
    rw [sub_eq_add_neg (1 + sq w_r * (L_r * C_r)) (1 + sq w_q * (L_r * C_r)),
        neg_add, add_add_add_comm 1 _ (-1) _, add_neg_cancel, zero_add,
        ← sub_eq_add_neg, ← sub_mul]
  have h_Y_r :
      C_f - ((C_f * (1 + sq w_q * (L_r * C_r))) / (1 + sq w_r * (L_r * C_r))) =
      (C_f * ((sq w_r - sq w_q) * (L_r * C_r))) / (1 + sq w_r * (L_r * C_r)) := by
    apply eq_of_mul_right_cancel hDr_ne
    rw [div_mul_cancel _ hDr_ne, sub_mul, div_mul_cancel _ hDr_ne,
        ← mul_sub C_f (1 + sq w_r * (L_r * C_r)) (1 + sq w_q * (L_r * C_r)), h_D_diff]
  refine ⟨h_notch, ?_⟩
  rw [h_Y_r]
  exact OrderedField.mul_pos hwr
    (div_pos (OrderedField.mul_pos hCf (OrderedField.mul_pos (sub_pos_of_lt h_sq_lt) hLC)) hDr_pos)

/-- **Theorem 115.9 (`K`-Pole Multi-Stage Purcell Ladder Geometric Radiative Attenuation)**:
    For any per-stage stopband attenuation factor `0 < ρ < 1` and baseline decay `0 < Γ_0`, adding one
    filter stage strictly lowers qubit radiative decay (`Γ_0 * m115Pow ρ (K + 1) < Γ_0 * m115Pow ρ K`). -/
theorem invented_m115_k_stage_butterworth_purcell_ladder_power_law_suppression
    {Gamma_0 rho : F}
    (hG : (0 : F) < Gamma_0) (hr0 : (0 : F) < rho) (hr1 : rho < 1) :
    ∀ K : Nat, Gamma_0 * m115Pow rho (K + 1) < Gamma_0 * m115Pow rho K := by
  have h_pow_pos : ∀ K : Nat, (0 : F) < m115Pow rho K := by
    intro K
    induction K with
    | zero => exact OrderedField.zero_lt_one
    | succ m ih => exact OrderedField.mul_pos ih hr0
  intro K
  show Gamma_0 * (m115Pow rho K * rho) < Gamma_0 * m115Pow rho K
  apply mul_lt_mul_of_pos_left _ hG
  have hm := mul_lt_mul_of_pos_left hr1 (h_pow_pos K)
  rw [mul_one] at hm
  exact hm

/-- **Theorem 115.10 (Optimal Dispersive Readout Pointer-State Separation at `κ_r = 2 χ`)**:
    For any dispersive shift `0 < χ` and half-linewidth `0 < κ_h` (`κ_h = κ_r / 2`),
    `sq (sq κ_h + sq χ) - 4 * (sq χ * sq κ_h) = sq (sq κ_h - sq χ) ≥ 0`, proving pointer-state separation
    is upper-bounded by `1` everywhere and attains its **unique global maximum `= 1` iff `κ_h = χ` (`κ_r = 2 χ`)**! -/
theorem invented_m115_dispersive_readout_pointer_state_separation_and_snr_opt
    {chi k_h : F}
    (hchi : (0 : F) < chi) (hk : (0 : F) < k_h) :
    let num := 4 * (sq chi * sq k_h)
    let den := sq (sq k_h + sq chi)
    (den - num = sq (sq k_h - sq chi)) ∧
    (num ≤ den) ∧
    (num = den ↔ k_h = chi) := by
  dsimp only
  have h4x : ∀ z : F, (4 : F) * z = (z + z) + (z + z) := by
    intro z; show (((1 : F) + 1) + (1 + 1)) * z = (z + z) + (z + z)
    rw [add_mul, add_mul, one_mul]
  have h_par : ∀ A B : F, sq (A - B) + 4 * (B * A) = sq (A + B) := by
    intro A B
    unfold sq
    rw [mul_comm B A, h4x (A * B),
        mul_sub (A - B) A B, sub_mul A B A, sub_mul A B B, mul_comm B A,
        mul_add (A + B) A B, add_mul A B A, add_mul A B B, mul_comm B A,
        sub_eq_add_neg (A * A - A * B) (A * B - B * B),
        neg_sub (A * B) (B * B),
        sub_eq_add_neg (B * B) (A * B),
        add_assoc (A * A - A * B) (B * B + -(A * B)) ((A * B + A * B) + (A * B + A * B)),
        add_assoc (B * B) (-(A * B)) ((A * B + A * B) + (A * B + A * B)),
        ← add_assoc (-(A * B)) (A * B + A * B) (A * B + A * B),
        ← add_assoc (-(A * B)) (A * B) (A * B),
        neg_add_cancel, zero_add,
        ← add_assoc (A * A - A * B) (B * B) (A * B + (A * B + A * B)),
        add_comm (A * A - A * B) (B * B),
        add_assoc (B * B) (A * A - A * B) (A * B + (A * B + A * B)),
        ← add_assoc (A * A - A * B) (A * B) (A * B + A * B),
        sub_add_cancel,
        add_comm (B * B) ((A * A) + (A * B + A * B)),
        add_assoc (A * A) (A * B + A * B) (B * B),
        add_assoc (A * B) (A * B) (B * B),
        ← add_assoc (A * A) (A * B) (A * B + B * B)]
  have h_id : sq (sq k_h + sq chi) - 4 * (sq chi * sq k_h) = sq (sq k_h - sq chi) := by
    apply add_right_cancel (c := 4 * (sq chi * sq k_h))
    rw [sub_add_cancel, h_par (sq k_h) (sq chi)]
  have h_le : 4 * (sq chi * sq k_h) ≤ sq (sq k_h + sq chi) := by
    apply hyst_sub_nonneg_iff.mp
    rw [h_id]; exact sq_nonneg _
  have h_iff : 4 * (sq chi * sq k_h) = sq (sq k_h + sq chi) ↔ k_h = chi := by
    constructor
    · intro heq
      have hz : sq (sq k_h - sq chi) = 0 := by rw [← h_id, heq, sub_self]
      have h_diff_sq0 : sq k_h - sq chi = 0 := by
        cases OrderedField.lt_trichotomy (sq k_h - sq chi) 0 with
        | inl hlt =>
          have hp := sq_pos_of_ne_zero (ne_of_gt hlt).symm
          rw [hz] at hp
          exact False.elim (OrderedField.lt_irrefl 0 hp)
        | inr hr =>
          cases hr with
          | inl h0 => exact h0
          | inr hgt =>
            have hp := sq_pos_of_ne_zero (ne_of_gt hgt)
            rw [hz] at hp
            exact False.elim (OrderedField.lt_irrefl 0 hp)
      have h_prod0 : (k_h - chi) * (k_h + chi) = 0 := by
        have h_f : (k_h - chi) * (k_h + chi) = sq k_h - sq chi := by
          unfold sq
          rw [sub_mul, mul_add k_h k_h chi, mul_add chi k_h chi, mul_comm chi k_h,
              sub_eq_add_neg (k_h * k_h + k_h * chi) (k_h * chi + chi * chi),
              neg_add,
              add_assoc (k_h * k_h) (k_h * chi) (-(k_h * chi) + -(chi * chi)),
              ← add_assoc (k_h * chi) (-(k_h * chi)) (-(chi * chi)),
              add_neg_cancel, zero_add, ← sub_eq_add_neg]
        rw [h_f]; exact h_diff_sq0
      have h_sum_ne : k_h + chi ≠ 0 := ne_of_gt (add_pos hk hchi)
      have h_sub0 : k_h - chi = 0 := by
        calc k_h - chi = ((k_h - chi) * (k_h + chi)) / (k_h + chi) :=
              (mul_div_cancel_right (k_h - chi) h_sum_ne).symm
          _ = 0 := by rw [h_prod0, div_eq_mul_inv, zero_mul]
      exact sub_eq_zero_iff.mp h_sub0
    · intro heq
      rw [heq]
      have hz : sq (sq chi + sq chi) - 4 * (sq chi * sq chi) = 0 := by
        have hid_c : sq (sq chi + sq chi) - 4 * (sq chi * sq chi) = sq (sq chi - sq chi) := by
          apply add_right_cancel (c := 4 * (sq chi * sq chi))
          rw [sub_add_cancel, h_par (sq chi) (sq chi)]
        rw [hid_c, sub_self]
        exact mul_zero 0
      exact (sub_eq_zero_iff.mp hz).symm
  exact ⟨h_id, h_le, h_iff⟩

/-- **Theorem 115.11 (Dispersive Jaynes–Cummings Lamb Shift & Constant-Spacing `2 χ` AC-Stark Number Splitting)**:
    For dispersive shift `χ`, the dressed qubit transition frequency `ω_01(n) = (ω_q + χ) + (2 * χ) * n`
    exhibits vacuum Lamb shift `ω_01(0) - ω_q = χ` and uniform per-photon spacing `ω_01(n + 1) - ω_01(n) = 2 * χ`. -/
theorem invented_m115_dressed_jaynes_cummings_lamb_and_ac_stark_photon_number_linearity
    (w_q chi n : F) :
    let w_01 := fun m : F => (w_q + chi) + (2 * chi) * m
    (w_01 0 - w_q = chi) ∧ (w_01 (n + 1) - w_01 n = 2 * chi) := by
  dsimp only
  have h_lamb : ((w_q + chi) + (2 * chi) * 0) - w_q = chi := by
    rw [mul_zero, add_zero, add_comm w_q chi, add_sub_cancel]
  have h_stark : ((w_q + chi) + (2 * chi) * (n + 1)) - ((w_q + chi) + (2 * chi) * n) = 2 * chi := by
    rw [mul_add (2 * chi) n 1, mul_one,
        ← add_assoc ((w_q + chi)) ((2 * chi) * n) (2 * chi),
        add_comm ((w_q + chi) + (2 * chi) * n) (2 * chi),
        add_sub_cancel]
  exact ⟨h_lamb, h_stark⟩

/-- **Theorem 115.12 (Multi-Pole Foster Lossless Section Real-Axis Positive Admittance)**:
    Along the positive real Laplace frequency axis `0 < s`, every Foster pole `(s * R_m) / (sq s + sq ω_m)`
    with positive transformer residue `0 < R_m` is strictly positive (`0 < Y_m(s)`). -/
theorem invented_m115_foster_multiport_passivity_positive_real_admittance_pole
    {s R_m w_m : F}
    (hs : (0 : F) < s) (hR : (0 : F) < R_m) :
    (0 : F) < (s * R_m) / (sq s + sq w_m) := by
  have hDen : (0 : F) < sq s + sq w_m :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (ne_of_gt hs)) (sq_nonneg w_m)
  exact div_pos (OrderedField.mul_pos hs hR) hDen

/-- **Theorem 115.13 (`J`-Junction Multi-Mode `EPR` Global Participation Trace Conservation)**:
    In a pure-Josephson `M`-mode, `J`-junction network where each junction's participations sum to `1`
    (`∀ j : Fin J, finSum M (fun m => p m j) = 1`), the sum across all modes of total mode participations
    equals the topological junction count `finSum J (fun _ => 1)` identically! -/
theorem invented_m115_multi_junction_epr_total_matrix_trace_conservation
    {M J : Nat} (p : Fin M → Fin J → F)
    (h_unit : ∀ j : Fin J, finSum M (fun m => p m j) = 1) :
    finSum M (fun m => finSum J (fun j => p m j)) = finSum J (fun _ => (1 : F)) := by
  rw [finSum_comm M J p]
  exact finSum_congr h_unit

/-- **Theorem 115.14 (`SNAIL` Dipole Kerr-Free Sweet Spot Preserving Pure Three-Wave Parametric Mixing)**:
    In a flux-biased `SNAIL` element with 4th-order Kerr coefficient `c_4 = β * c_a + (1 / 9) * c_b` and
    3rd-order 3-wave mixing coefficient `c_3 = β * s_a - (1 / 3) * s_b`, setting `β = - ((1 / 9) * c_b) / c_a`
    (`c_a ≠ 0`) makes **`c_4 = 0` identically** while keeping `c_3 ≠ 0` whenever `c_b * s_a + 3 * c_a * s_b ≠ 0`! -/
theorem invented_m115_flux_tunable_snail_kerr_free_sweet_spot_cubic_dominance
    {c_a c_b s_a s_b : F}
    (hca : c_a ≠ 0) :
    let nine : F := (3 : F) * 3
    let beta := -(((1 : F) / nine) * c_b) / c_a
    let c_4 := beta * c_a + ((1 : F) / nine) * c_b
    c_4 = 0 ∧ (beta * s_a - ((1 : F) / 3) * s_b =
      -((c_b * s_a + (3 * c_a) * s_b) / (nine * c_a))) := by
  dsimp only
  have h3_ne : (3 : F) ≠ 0 := ne_of_gt three_pos
  have h9_ne : (3 : F) * 3 ≠ 0 := mul_ne_zero h3_ne h3_ne
  have h9ca_ne : ((3 : F) * 3) * c_a ≠ 0 := mul_ne_zero h9_ne hca
  have hc4 : (-(((1 : F) / (3 * 3)) * c_b) / c_a) * c_a + ((1 : F) / (3 * 3)) * c_b = 0 := by
    rw [div_mul_cancel _ hca, neg_add_cancel]
  have hc3 :
      (-(((1 : F) / (3 * 3)) * c_b) / c_a) * s_a - ((1 : F) / 3) * s_b =
      -((c_b * s_a + (3 * c_a) * s_b) / ((3 * 3) * c_a)) := by
    apply eq_of_mul_right_cancel h9ca_ne
    rw [neg_mul, div_mul_cancel _ h9ca_ne, sub_mul,
        mul_comm ((3 : F) * 3) c_a,
        ← mul_assoc ((-(((1 : F) / (3 * 3)) * c_b) / c_a) * s_a) c_a (3 * 3),
        mul_comm _ s_a, mul_assoc s_a _ c_a, div_mul_cancel _ hca,
        mul_neg s_a _, neg_mul,
        mul_assoc s_a ((1 / (3 * 3)) * c_b) (3 * 3),
        mul_comm ((1 : F) / (3 * 3)) c_b,
        mul_assoc c_b ((1 : F) / (3 * 3)) (3 * 3),
        div_mul_cancel _ h9_ne, mul_one, mul_comm s_a c_b,
        mul_comm c_a (3 * 3)]
    -- Wait: cleanly simplify `(((1 / 3) * s_b) * ((3 * 3) * c_a)) = (3 * c_a) * s_b`:
    have h_sb : (((1 : F) / 3) * s_b) * ((3 * 3) * c_a) = (3 * c_a) * s_b := by
      rw [mul_comm ((1 : F) / 3) s_b,
          mul_assoc s_b ((1 : F) / 3) ((3 * 3) * c_a),
          mul_assoc (3 : F) 3 c_a,
          ← mul_assoc ((1 : F) / 3) 3 (3 * c_a),
          div_mul_cancel _ h3_ne, one_mul, mul_comm s_b (3 * c_a)]
    rw [h_sb, sub_eq_add_neg, ← neg_add]
  exact ⟨hc4, hc3⟩

/-- **Theorem 115.15 (Quantum Measurement Efficiency & Dispersive Information-Dephasing Bound)**:
    When measurement rate is `Γ_meas = 2 * η_det * Γ_phi` with detector quantum efficiency `0 < η_det ≤ 1`
    and dephasing rate `0 < Γ_phi`, `0 < Γ_meas ≤ 2 * Γ_phi`, saturating `Γ_meas = 2 * Γ_phi` iff `η_det = 1`. -/
theorem invented_m115_quantum_efficiency_measurement_dephasing_heisenberg_bound
    {eta_det Gamma_phi : F}
    (heta_pos : (0 : F) < eta_det) (heta_le : eta_det ≤ 1) (hG : (0 : F) < Gamma_phi) :
    let Gamma_meas := (2 * eta_det) * Gamma_phi
    (0 : F) < Gamma_meas ∧ Gamma_meas ≤ 2 * Gamma_phi ∧ (Gamma_meas = 2 * Gamma_phi ↔ eta_det = 1) := by
  dsimp only
  have h2G : (0 : F) < 2 * Gamma_phi := OrderedField.mul_pos two_pos hG
  have h2G_ne : 2 * Gamma_phi ≠ 0 := ne_of_gt h2G
  have h_pos : (0 : F) < (2 * eta_det) * Gamma_phi :=
    OrderedField.mul_pos (OrderedField.mul_pos two_pos heta_pos) hG
  have h_re : (2 * eta_det) * Gamma_phi = eta_det * (2 * Gamma_phi) := by
    rw [mul_comm 2 eta_det, mul_assoc eta_det 2 Gamma_phi]
  have h_le : (2 * eta_det) * Gamma_phi ≤ 2 * Gamma_phi := by
    rw [h_re]
    apply hyst_sub_nonneg_iff.mp
    have h_f : (2 * Gamma_phi) - eta_det * (2 * Gamma_phi) = (1 - eta_det) * (2 * Gamma_phi) := by
      rw [sub_mul, one_mul]
    rw [h_f]
    exact mul_nonneg (hyst_sub_nonneg_iff.mpr heta_le) (le_of_lt h2G)
  have h_iff : (2 * eta_det) * Gamma_phi = 2 * Gamma_phi ↔ eta_det = 1 := by
    rw [h_re]
    constructor
    · intro heq
      apply eq_of_mul_right_cancel h2G_ne
      rw [one_mul]; exact heq
    · intro h1; rw [h1, one_mul]
  exact ⟨h_pos, h_le, h_iff⟩

/-- **Theorem 115.16 (Constructive `BBQ`, `EPR`, & Purcell Notch Rational Witness)**:
    Explicit rational witness over ANY `OrderedField F` verifying:
    1. Two-mode `EPR` sum `4 / 5 + 1 / 5 = 1` at zero stray linear inductance,
    2. Single-junction cross-Kerr relation `sq χ_{12} = 4 α_1 α_2`,
    3. Bandpass Purcell filter suppression at `κ_h = 1, Δ = 3` (`1 / 10 < 1 / 9`), and
    4. Optimal dispersive readout pointer-state peak at `κ_h = χ = 1`! -/
theorem invented_m115_concrete_bbq_epr_and_purcell_filter_rational_witness :
    let five : F := 4 + 1
    (((4 : F) / five) + ((1 : F) / five) = 1) ∧
    (sq ((2 * (1 : F)) * (((4 : F) / five) * ((1 : F) / five))) =
      4 * (((1 : F) * sq ((4 : F) / five)) * ((1 : F) * sq ((1 : F) / five)))) ∧
    ((1 : F) * (sq (1 : F) / (sq (1 : F) + sq (3 : F))) < (1 : F) * sq ((1 : F) / 3)) ∧
    (4 * (sq (1 : F) * sq (1 : F)) = sq (sq (1 : F) + sq (1 : F))) := by
  dsimp only
  have h01 : (0 : F) < (1 : F) := OrderedField.zero_lt_one
  have h5_ne : (4 + 1 : F) ≠ 0 := ne_of_gt (add_pos four_pos h01)
  have h1 : ((4 : F) / (4 + 1)) + ((1 : F) / (4 + 1)) = 1 := by
    apply eq_of_mul_right_cancel h5_ne
    rw [add_mul, one_mul, div_mul_cancel _ h5_ne, div_mul_cancel _ h5_ne]
  have h2 := invented_m115_epr_self_kerr_and_cross_kerr_exact_geometric_mean_identity
    (1 : F) 1 ((4 : F) / (4 + 1)) 1 ((1 : F) / (4 + 1))
  dsimp only at h2
  rw [one_mul, one_mul] at h2
  have h3 := (invented_m115_bandpass_purcell_filter_fourth_order_detuning_suppression h01 h01 three_pos).2.2
  have h4 := (invented_m115_dispersive_readout_pointer_state_separation_and_snr_opt h01 h01).2.2.mpr rfl
  exact ⟨h1, h2, h3, h4⟩

end BlackBoxFosterQuantizationEnergyParticipationAndPurcellTopologyModule
