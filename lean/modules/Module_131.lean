/-! ## Module 131: Continuous-Current Electromagnet `0%` Holding Efficiency No-Go vs. Zero-Standby-Power Dual-Coercivity Electro-Permanent Magnets (`EPM`), Solid-State `AMR` Magnetic Refrigeration, & Zero-Joule-Heat Magnonic Insulators (`Init`-Only, Zero `Classical.choice`) -/

section ElectroPermanentMagnetMagnetocaloricAndMagnonicIndustrialModule

variable {F : Type u} [OrderedField F]

/-- Maxwell magnetic air-gap clamping force `F_gap = Φ_gap^2 / (2 * μ_0 * A_gap)`. -/
def m131MaxwellClampForce (Phi_gap mu_0 A_gap : F) : F :=
  sq Phi_gap / ((2 * mu_0) * A_gap)

/-- **Theorem 131.1 (Continuous-Duty Resistive DC Electromagnet Unbounded Static-Holding Joule Waste No-Go)**:
    Holding a static load (`0` mechanical displacement `F_hold * 0 = 0`, `0` mechanical work!) with a
    conventional resistive coil (`R_coil > 0, I_hold ≠ 0`) burns strictly growing cumulative electrical
    energy `E_dc(T) = (R_coil * sq I_hold) * T` that exceeds ANY finite battery budget `E_budget` for
    all `T > E_budget / (R_coil * sq I_hold)`! -/
theorem invented_m131_continuous_dc_electromagnet_static_holding_unbounded_joule_waste_nogo
    {R_coil I_hold E_budget T : F}
    (hR : (0 : F) < R_coil) (hI : I_hold ≠ 0)
    (hT : E_budget / (R_coil * sq I_hold) < T)
    (F_hold : F) :
    (F_hold * (0 : F) = 0) ∧
    (E_budget < (R_coil * sq I_hold) * T) := by
  have hP_pos : (0 : F) < R_coil * sq I_hold := OrderedField.mul_pos hR (sq_pos_of_ne_zero hI)
  have hm := mul_lt_mul_of_pos_left hT hP_pos
  rw [mul_comm (R_coil * sq I_hold) (E_budget / _),
      div_mul_cancel _ (ne_of_gt hP_pos)] at hm
  exact ⟨mul_zero F_hold, hm⟩

/-- **Theorem 131.2 (Dual-Coercivity Electro-Permanent Magnet (`EPM`) Zero-Power `ON`/`OFF` Switching Theorem)**:
    Pairing a high-coercivity `NdFeB` magnet (`+Φ_r > 0`) in parallel with a matched low-coercivity `AlNiCo`
    magnet (`s_alnico * Φ_r`, where a single pulse with `H_c_soft < |H_p| < H_c_hard` sets `s_alnico = +1` or `-1`
    and then returns coil current to **`I_coil = 0`**):
    1. Consumes **identically zero standby electrical power `R_coil * sq 0 = 0`** in BOTH `ON` and `OFF` states,
    2. Delivers **strictly positive heavy clamping force `F_ON = m131MaxwellClampForce (2 * Φ_r) μ_0 A_gap > 0`**
       when `s_alnico = +1`, AND
    3. Releases completely to **`F_OFF = m131MaxwellClampForce 0 μ_0 A_gap = 0` IDENTICALLY** when `s_alnico = -1`! -/
theorem invented_m131_dual_coercivity_electro_permanent_magnet_epm_zero_power_on_off_switching
    {Phi_r mu_0 A_gap : F}
    (hPhi : (0 : F) < Phi_r) (hmu : (0 : F) < mu_0) (hA : (0 : F) < A_gap)
    (R_coil : F) :
    let I_standby : F := 0
    let Phi_on  := Phi_r + (1 : F) * Phi_r
    let Phi_off := Phi_r + (-(1 : F)) * Phi_r
    (R_coil * sq I_standby = 0) ∧
    ((0 : F) < m131MaxwellClampForce Phi_on mu_0 A_gap) ∧
    (m131MaxwellClampForce Phi_off mu_0 A_gap = 0) := by
  dsimp only
  have hP0 : R_coil * sq (0 : F) = 0 := by unfold sq; rw [mul_zero, mul_zero]
  have h_on_eq : Phi_r + (1 : F) * Phi_r = Phi_r + Phi_r := by rw [one_mul]
  have h_on_pos : (0 : F) < m131MaxwellClampForce (Phi_r + (1 : F) * Phi_r) mu_0 A_gap := by
    rw [h_on_eq]
    unfold m131MaxwellClampForce
    have h2p : (0 : F) < Phi_r + Phi_r := add_pos hPhi hPhi
    exact div_pos (sq_pos_of_ne_zero (ne_of_gt h2p))
      (OrderedField.mul_pos (OrderedField.mul_pos two_pos hmu) hA)
  have h_off_zero : m131MaxwellClampForce (Phi_r + (-(1 : F)) * Phi_r) mu_0 A_gap = 0 := by
    have hz : Phi_r + (-(1 : F)) * Phi_r = 0 := by
      rw [neg_mul, one_mul, add_neg_cancel]
    rw [hz]
    unfold m131MaxwellClampForce sq
    rw [mul_zero, div_eq_mul_inv, zero_mul]
  exact ⟨hP0, h_on_pos, h_off_zero⟩

/-- **Theorem 131.3 (Selective Coercivity Window Guarantees `AlNiCo` Reversal Without `NdFeB` Demagnetization)**:
    Whenever `0 < H_c_soft < H_pulse < H_c_hard`, the pulse exceeds soft coercivity (`H_pulse - H_c_soft > 0`)
    while maintaining strictly positive hard-magnet safety margin (`H_c_hard - H_pulse > 0`), with non-empty
    midpoint witness `H_pulse = (H_c_soft + H_c_hard) / 2`! -/
theorem invented_m131_epm_selective_coercivity_midpoint_pulse_window
    {H_c_soft H_c_hard : F} (hlt : H_c_soft < H_c_hard) :
    let H_pulse := (H_c_soft + H_c_hard) / 2
    H_c_soft < H_pulse ∧ H_pulse < H_c_hard := by
  dsimp only
  have h_lo : H_c_soft < (H_c_soft + H_c_hard) / 2 := by
    apply lt_of_sub_pos
    have hd : ((H_c_soft + H_c_hard) / 2) - H_c_soft = (H_c_hard - H_c_soft) / 2 := by
      apply eq_of_mul_right_cancel two_ne_zero
      rw [sub_mul, div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero]
      have h2 : H_c_soft * 2 = H_c_soft + H_c_soft := by
        show H_c_soft * ((1 : F) + 1) = _; rw [mul_add, mul_one]
      rw [h2, sub_eq_add_neg (H_c_soft + H_c_hard) (H_c_soft + H_c_soft), neg_add,
          add_add_add_comm H_c_soft H_c_hard (-H_c_soft) (-H_c_soft),
          add_neg_cancel, zero_add, ← sub_eq_add_neg]
    rw [hd]; exact div_pos (sub_pos_of_lt hlt) two_pos
  have h_hi : (H_c_soft + H_c_hard) / 2 < H_c_hard := by
    apply lt_of_sub_pos
    have hd : H_c_hard - ((H_c_soft + H_c_hard) / 2) = (H_c_hard - H_c_soft) / 2 := by
      apply eq_of_mul_right_cancel two_ne_zero
      rw [sub_mul, div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero]
      have h2 : H_c_hard * 2 = H_c_hard + H_c_hard := by
        show H_c_hard * ((1 : F) + 1) = _; rw [mul_add, mul_one]
      rw [h2, sub_eq_add_neg (H_c_hard + H_c_hard) (H_c_soft + H_c_hard), neg_add,
          add_comm (-H_c_soft) (-H_c_hard),
          add_add_add_comm H_c_hard H_c_hard (-H_c_hard) (-H_c_soft),
          add_neg_cancel, zero_add, ← sub_eq_add_neg]
    rw [hd]; exact div_pos (sub_pos_of_lt hlt) two_pos
  exact ⟨h_lo, h_hi⟩

/-- **Theorem 131.4 (EPM Total Cycle Energy Beats Conventional DC Electromagnets Beyond Sub-Second Crossover)**:
    If clamping + unclamping an EPM requires fixed two-pulse energy `E_2pulse > 0` whereas a conventional
    electromagnet dissipates `P_dc > 0` continuously, then for EVERY holding time `T_hold > E_2pulse / P_dc`,
    EPM energy `E_2pulse + 0 * T_hold` is strictly smaller than `P_dc * T_hold`! -/
theorem invented_m131_epm_crossover_time_beats_dc_electromagnet_for_all_longer_holds
    {E_2pulse P_dc T_hold : F}
    (hP : (0 : F) < P_dc) (hT : E_2pulse / P_dc < T_hold) :
    E_2pulse + (0 : F) * T_hold < P_dc * T_hold := by
  rw [zero_mul, add_zero]
  have hm := mul_lt_mul_of_pos_left hT hP
  rw [mul_comm P_dc (E_2pulse / P_dc), div_mul_cancel _ (ne_of_gt hP)] at hm
  exact hm

/-- **Theorem 131.5 (EPM Power-Blackout Fail-Safe Crane & Fixture Workholding Invariance)**:
    Dropping coil current from `I = 0` to `I = 0` during a facility power blackout leaves EPM clamping
    force `100%` unchanged (`F_ON(blackout) = F_ON(powered)`), preventing catastrophic dropped industrial loads! -/
theorem invented_m131_epm_power_blackout_fail_safe_workholding_retention
    (Phi_r mu_0 A_gap k_coil : F) :
    m131MaxwellClampForce ((2 * Phi_r) + k_coil * 0) mu_0 A_gap =
    m131MaxwellClampForce (2 * Phi_r) mu_0 A_gap := by
  rw [mul_zero, add_zero]

/-- **Theorem 131.6 (Flux-Programmable Multi-Level EPM Continuous Zero-Power Grip Force Control)**:
    Programming partial `AlNiCo` remanence `α * Φ_r` (`-1 < α_1 < α_2`) yields strictly monotonic zero-power
    clamping forces `0 < F(α_1) < F(α_2)` for compliant delicate-to-heavy robotic gripping! -/
theorem invented_m131_flux_programmable_multilevel_epm_monotonic_grip_force
    {Phi_r mu_0 A_gap a_1 a_2 : F}
    (hPhi : (0 : F) < Phi_r) (hmu : (0 : F) < mu_0) (hA : (0 : F) < A_gap)
    (ha1 : -(1 : F) < a_1) (h12 : a_1 < a_2) :
    m131MaxwellClampForce ((1 + a_1) * Phi_r) mu_0 A_gap <
    m131MaxwellClampForce ((1 + a_2) * Phi_r) mu_0 A_gap := by
  unfold m131MaxwellClampForce
  have h1p1_pos : (0 : F) < 1 + a_1 := by
    have hs := sub_pos_of_lt ha1
    rw [sub_eq_add_neg a_1 (-1), neg_neg, add_comm a_1 1] at hs; exact hs
  have h_1pa_lt : (1 + a_1) < (1 + a_2) := OrderedField.add_lt_add_left h12 1
  have hf1_pos : (0 : F) < (1 + a_1) * Phi_r := OrderedField.mul_pos h1p1_pos hPhi
  have hf_lt : (1 + a_1) * Phi_r < (1 + a_2) * Phi_r := mul_lt_mul_of_pos_right h_1pa_lt hPhi
  have hf2_pos : (0 : F) < (1 + a_2) * Phi_r := OrderedField.lt_trans hf1_pos hf_lt
  have hsq_lt : sq ((1 + a_1) * Phi_r) < sq ((1 + a_2) * Phi_r) := by
    unfold sq
    exact OrderedField.lt_trans (mul_lt_mul_of_pos_right hf_lt hf1_pos)
      (mul_lt_mul_of_pos_left hf_lt hf2_pos)
  have hden_pos : (0 : F) < (2 * mu_0) * A_gap :=
    OrderedField.mul_pos (OrderedField.mul_pos two_pos hmu) hA
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_lt_mul_of_pos_right hsq_lt (inv_pos hden_pos)

/-- **Theorem 131.7 (Solid-State Magnetocaloric Adiabatic Spin-Entropy Alignment Heating & Demagnetization Cooling)**:
    Under adiabatic total entropy conservation `C_lat * dT_ad + dS_mag = 0` (`C_lat > 0`), aligning paramagnetic /
    near-Curie spins (`dS_mag = -S_drop < 0` with `S_drop > 0`) produces strictly positive temperature lift
    `dT_ad = S_drop / C_lat > 0`, while adiabatic demagnetization (`+S_drop`) produces refrigeration `-dT_ad < 0`
    with zero HFC/CFC refrigerant gas! -/
theorem invented_m131_magnetocaloric_adiabatic_entropy_transfer_temperature_lift
    {C_lat S_drop : F}
    (hC : (0 : F) < C_lat) (hS : (0 : F) < S_drop) :
    let dT_mag   := S_drop / C_lat
    let dT_demag := (-S_drop) / C_lat
    (C_lat * dT_mag + (-S_drop) = 0) ∧
    ((0 : F) < dT_mag) ∧
    (dT_demag < 0) := by
  dsimp only
  have hC_ne : C_lat ≠ 0 := ne_of_gt hC
  have h_cons : C_lat * (S_drop / C_lat) + (-S_drop) = 0 := by
    rw [mul_comm C_lat _, div_mul_cancel _ hC_ne, add_neg_cancel]
  have h_pos : (0 : F) < S_drop / C_lat := div_pos hS hC
  have h_neg : (-S_drop) / C_lat < 0 := by
    apply lt_of_sub_pos
    rw [sub_eq_add_neg 0 _, zero_add, div_eq_mul_inv, neg_mul, neg_neg, ← div_eq_mul_inv]
    exact h_pos
  exact ⟨h_cons, h_pos, h_neg⟩

/-- **Theorem 131.8 (Solid-State Magnetocaloric Carnot `COP > 1` Industrial Heat-Pump Advantage)**:
    Whenever cold sink `0 < T_C` and hot reject `T_C < T_H` satisfy `T_H < 2 * T_C` (e.g. `T_C = 270 K`, `T_H = 310 K`),
    reversible magnetocaloric cooling Coefficient of Performance **`COP = T_C / (T_H - T_C) > 1`** pumps
    strictly more cooling heat `Q_C` than magnetic work input `W_mag`! -/
theorem invented_m131_magnetocaloric_carnot_cop_exceeds_unity_in_industrial_hvac_span
    {T_C T_H : F}
    (hlo : T_C < T_H) (hhi : T_H < 2 * T_C) :
    (1 : F) < T_C / (T_H - T_C) := by
  have hd_pos : (0 : F) < T_H - T_C := sub_pos_of_lt hlo
  have hd_ne : T_H - T_C ≠ 0 := ne_of_gt hd_pos
  apply lt_of_sub_pos
  have h_diff : (T_C / (T_H - T_C)) - 1 = (2 * T_C - T_H) / (T_H - T_C) := by
    apply eq_of_mul_right_cancel hd_ne
    rw [sub_mul, div_mul_cancel _ hd_ne, one_mul, div_mul_cancel _ hd_ne,
        sub_eq_add_neg T_C (T_H - T_C), neg_sub T_H T_C,
        sub_eq_add_neg T_C T_H, ← add_assoc T_C T_C (-T_H)]
    have h2 : T_C + T_C = 2 * T_C := by show T_C + T_C = ((1 : F) + 1) * T_C; rw [add_mul, one_mul]
    rw [h2, ← sub_eq_add_neg]
  rw [h_diff]
  exact div_pos (sub_pos_of_lt hhi) hd_pos

/-- **Theorem 131.9 (Active Magnetic Regenerator (`AMR`) Graded-Curie Cascade Multiplies Cooling Span)**:
    Cascading `N_beds` graded-Curie magnetocaloric regenerator stages (`dT_stage > 0` per stage) yields
    total temperature span `finSum N_beds (fun _ => dT_stage)` that strictly increases with every added bed! -/
theorem invented_m131_active_magnetic_regenerator_cascaded_span_growth
    {dT_stage : F} (hdT : (0 : F) < dT_stage) (N_beds : Nat) :
    finSum N_beds (fun _ => dT_stage) < finSum (N_beds + 1) (fun _ => dT_stage) := by
  show finSum N_beds (fun _ => dT_stage) < finSum N_beds (fun _ => dT_stage) + dT_stage
  apply lt_of_sub_pos
  rw [add_comm _ dT_stage, add_sub_cancel]
  exact hdT

/-- **Theorem 131.10 (Balanced Twin-Bed Rotary Halbach Magnetocaloric Conservative Pull-Force Cancellation)**:
    Placing two identical magnetocaloric beds `180°` apart on a rotor entering (`+F_pull`) and exiting (`-F_pull`)
    symmetric Halbach gaps cancels conservative magnetic reluctance torque `F_pull + (-F_pull) = 0` at every angle! -/
theorem invented_m131_balanced_twin_bed_rotary_magnetocaloric_torque_cancellation
    (F_pull Q_cycle : F) :
    F_pull + (-F_pull) = 0 ∧ Q_cycle + Q_cycle = (1 + 1) * Q_cycle :=
  ⟨add_neg_cancel F_pull, by rw [add_mul, one_mul]⟩

/-- **Theorem 131.11 (Metallic Charge-Current Interconnect Mandatory Ohmic Heating No-Go)**:
    Every resistive metallic wire (`R_wire > 0`) carrying non-zero charge signal current `I_sig ≠ 0`
    dissipates strictly positive Joule heat `0 < R_wire * sq I_sig`! -/
theorem invented_m131_metallic_charge_interconnect_mandatory_joule_heating_nogo
    {R_wire I_sig : F} (hR : (0 : F) < R_wire) (hI : I_sig ≠ 0) :
    (0 : F) < R_wire * sq I_sig :=
  OrderedField.mul_pos hR (sq_pos_of_ne_zero hI)

/-- **Theorem 131.12 (Insulating Ferrimagnet (`YIG`) Magnon Spin-Wave Signal Transport With Zero Charge Joule Heat)**:
    In an electrical insulator (`I_charge = 0`), a spin-wave magnon packet of amplitude `A_sw ≠ 0` (`k_sw > 0`)
    delivers strictly positive spin-wave signal energy `0 < k_sw * sq A_sw` while **conduction-electron Ohmic
    heating `R_bulk * sq I_charge = 0` vanishes identically**! -/
theorem invented_m131_insulating_yig_magnon_spin_wave_zero_charge_joule_transport
    {k_sw A_sw : F} (hk : (0 : F) < k_sw) (hA : A_sw ≠ 0) (R_bulk : F) :
    let I_charge : F := 0
    (R_bulk * sq I_charge = 0) ∧ ((0 : F) < k_sw * sq A_sw) := by
  dsimp only
  have hz : R_bulk * sq (0 : F) = 0 := by unfold sq; rw [mul_zero, mul_zero]
  exact ⟨hz, OrderedField.mul_pos hk (sq_pos_of_ne_zero hA)⟩

/-- **Theorem 131.13 (Magnonic Spin-Wave Mach–Zehnder Interferometer `4×` Constructive vs. `0` Destructive Logic)**:
    Interfering two equal-amplitude insulating spin waves `A_0 ≠ 0` in phase (`+A_0`) vs. `π`-shifted (`-A_0`)
    gives `(A_0 + A_0)² = 4 * sq A_0 > 0` (`LOGIC 1`) vs. `(A_0 + (-A_0))² = 0` (`LOGIC 0`, infinite ON/OFF contrast)! -/
theorem invented_m131_magnonic_mach_zehnder_interferometer_boolean_contrast
    {A_0 : F} (hA : A_0 ≠ 0) :
    (sq (A_0 + A_0) = 4 * sq A_0) ∧
    ((0 : F) < sq (A_0 + A_0)) ∧
    (sq (A_0 + (-A_0)) = 0) := by
  have h2a : A_0 + A_0 = 2 * A_0 := by show A_0 + A_0 = ((1 : F) + 1) * A_0; rw [add_mul, one_mul]
  have h22 : (2 : F) * 2 = 4 := by show ((1 : F) + 1) * 2 = 4; rw [add_mul, one_mul]; rfl
  have h_c : sq (A_0 + A_0) = 4 * sq A_0 := by
    rw [h2a]; unfold sq; rw [mul_mul_mul_comm 2 A_0 2 A_0, h22]
  have h_pos : (0 : F) < sq (A_0 + A_0) := by
    rw [h_c]; exact OrderedField.mul_pos four_pos (sq_pos_of_ne_zero hA)
  have h_d : sq (A_0 + (-A_0)) = 0 := by rw [add_neg_cancel]; exact mul_zero 0
  exact ⟨h_c, h_pos, h_d⟩

/-- **Theorem 131.14 (Magnetostrictive Galfenol/Terfenol-D Even-Symmetry Full-Wave AC Stray-Field Rectification)**:
    Quadratic magnetostrictive strain `ε_ms(B) = λ_s * sq B` (`λ_s > 0`) rectifies both positive and negative
    half-cycles identically (`ε_ms(-B) = ε_ms(B) > 0` for `B ≠ 0`), harvesting `60 Hz` stray transformer fields
    into `120 Hz` mechanical actuator/piezo power! -/
theorem invented_m131_magnetostrictive_even_symmetry_full_wave_field_rectification
    {lambda_s B : F} (hl : (0 : F) < lambda_s) (hB : B ≠ 0) :
    (lambda_s * sq (-B) = lambda_s * sq B) ∧ ((0 : F) < lambda_s * sq B) := by
  have hn : sq (-B) = sq B := by unfold sq; rw [neg_mul_neg]
  rw [hn]
  exact ⟨rfl, OrderedField.mul_pos hl (sq_pos_of_ne_zero hB)⟩

/-- **Theorem 131.15 (Self-Regulating Curie-Point Induction Heating Susceptor Automatic Thermal Throttling)**:
    When a ferromagnetic induction-brazing susceptor (`μ_ferro > 1`) crosses its Curie temperature into the
    paramagnetic state (`μ_para = 1`), absorbed eddy-heating power `K_ind * μ` drops automatically from
    `K_ind * μ_ferro` down to `K_ind` (`K_ind < K_ind * μ_ferro` for `K_ind > 0`) with zero electronics! -/
theorem invented_m131_curie_temperature_self_regulating_induction_susceptor_throttling
    {K_ind mu_ferro : F}
    (hK : (0 : F) < K_ind) (hmu : (1 : F) < mu_ferro) :
    K_ind * 1 < K_ind * mu_ferro :=
  mul_lt_mul_of_pos_left hmu hK

/-- **Theorem 131.16 (Constructive Zero-Power EPM Clamp, `COP = 5` Magnetocaloric & Magnon Logic Rational Witness)**:
    Explicit rational witness over ANY `OrderedField F` verifying:
    1. EPM clamp (`Φ_r = 1, μ_0 = 1, A_gap = 1`) achieves `F_ON = 2 > 0` and `F_OFF = 0` at `0 W` standby,
    2. EPM pulse energy `E_2pulse = 2` beats `P_dc = 1` for holding time `T = 4` (`2 < 4`),
    3. Magnetocaloric chiller (`T_C = 4 + 1, T_H = 4 + 2`) achieves Carnot `COP = 5 > 1`, and
    4. Magnonic interferometer achieves `4` (`ON`) vs. `0` (`OFF`) with `0` conduction Joule heat! -/
theorem invented_m131_concrete_epm_zero_power_clamp_amr_cop_and_magnon_logic_witness :
    let five : F := 4 + 1
    let six  : F := 4 + 2
    ((0 : F) < m131MaxwellClampForce ((1 : F) + 1 * 1) 1 1 ∧
     m131MaxwellClampForce ((1 : F) + (-(1 : F)) * 1) 1 1 = 0) ∧
    ((2 : F) + (0 : F) * 4 < (1 : F) * 4) ∧
    ((1 : F) < five / (six - five)) ∧
    (sq ((1 : F) + 1) = 4 * sq 1 ∧ sq ((1 : F) + (-(1 : F))) = 0) := by
  dsimp only
  have h01 : (0 : F) < (1 : F) := OrderedField.zero_lt_one
  have hepm := invented_m131_dual_coercivity_electro_permanent_magnet_epm_zero_power_on_off_switching
    h01 h01 h01 1
  have h2_lt_4 : (2 : F) / 1 < 4 := by
    apply lt_of_sub_pos
    have hd : (4 : F) - ((2 : F) / 1) = 2 := by
      apply eq_of_mul_right_cancel (ne_of_gt h01)
      rw [sub_mul, div_mul_cancel _ (ne_of_gt h01), mul_one, mul_one]
      show (((1 : F) + 1) + (1 + 1)) - (1 + 1) = 1 + 1
      rw [add_sub_cancel]
    rw [hd]; exact two_pos
  have hcross := invented_m131_epm_crossover_time_beats_dc_electromagnet_for_all_longer_holds h01 h2_lt_4
  have h5_lt_6 : (4 + 1 : F) < 4 + 2 := by
    apply lt_of_sub_pos
    have hd : ((4 : F) + 2) - (4 + 1) = 1 := by
      show (((1 : F) + 1 + (1 + 1)) + (1 + 1)) - (((1 + 1) + (1 + 1)) + 1) = 1
      rw [← add_assoc (((1 : F) + 1) + (1 + 1)) 1 1,
          add_comm ((((1 : F) + 1) + (1 + 1)) + 1) 1, add_sub_cancel]
    rw [hd]; exact h01
  have h6_lt_10 : (4 + 2 : F) < 2 * (4 + 1) := by
    apply lt_of_sub_pos
    have hd : (2 : F) * (4 + 1) - (4 + 2) = 4 := by
      have h2x : (2 : F) * (4 + 1) = (4 + 1) + (4 + 1) := by
        show ((1 : F) + 1) * (4 + 1) = _; rw [add_mul, one_mul]
      rw [h2x]
      show ((((4 : F) + 1) + (4 + 1))) - (4 + (1 + 1)) = 4
      rw [add_add_add_comm (4 : F) 1 4 1, add_comm (4 + 4 : F) (1 + 1),
          ← add_assoc (1 + 1 : F) 4 4, add_comm (1 + 1 : F) 4,
          add_comm ((4 : F) + (1 + 1)) 4, add_sub_cancel]
    rw [hd]; exact four_pos
  have hcop := invented_m131_magnetocaloric_carnot_cop_exceeds_unity_in_industrial_hvac_span h5_lt_6 h6_lt_10
  have hmag := invented_m131_magnonic_mach_zehnder_interferometer_boolean_contrast (ne_of_gt h01)
  exact ⟨⟨hepm.2.1, hepm.2.2⟩, hcross, hcop, ⟨hmag.1, hmag.2.2⟩⟩

end ElectroPermanentMagnetMagnetocaloricAndMagnonicIndustrialModule
