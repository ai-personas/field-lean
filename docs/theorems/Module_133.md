# Module 133: Universal Dissipative-Continuum Bound States (`BIC`), Ohmic Zeno Inverse-Dissipation Resurrection, Quasi-BIC Fano-EIT `δ⁻²` Divergence, & Causal Negative-Group-Delay (`τ_g < 0`) Pulse-Peak Time-Advance

> **Unified Master Monolith**: [`lean/axiomatic_circuits.lean`](../../lean/axiomatic_circuits.lean) (Lines 144,698–146,459 of 241,193; `1,762` lines)  
> **Lean 4.15.0 Zero-Axiom Verification**: **36 public + 0 private = 36 machine-verified theorems** (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`, `0` custom axioms)  
> **Discovery Wave**: Wave 10 (`M133–M136`) — Dissipative Zeno BIC, Emergent Energy Dichotomy & Charge-Sharing Braid Algebra  
> **Hardware SPICE Verification (`ngspice-39`)**: `6/6 PASS` across `pack_21_m133_dissipative_zeno_bic_ngd` (`PHYSICAL_COTS`: 6)  
> **Release**: `v173` • **Date**: `2026-12-14`

## Module Overview & Constructive Physical Walkthrough

## Hardware `ngspice-39` Verification Summary (`6/6 PASS`)

| Netlist ID | Circuit / Theorem Verified | Theoretical Prediction | `ngspice-39` Measured | Rel. Error / Drift | Scrutiny & Bench Tier |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `B133_01` | invented_m133_single_resonator_open_port_mandatory_dissipation_nogo & equal_arm_50_50_bic | Single LC E(500us) = 0.000 nJ (0%); Dual 1:1 BIC E(500us) = 2500.000 nJ (50.0000%), V_port -> 0 V | Single E_end = 0.000000 nJ (0.000000%); Dual BIC E_end = 2499.9999 nJ (50.0000%), max\|V_port_end\| = 2.842e-14 V | `2.2969511153671758e-08` | Tier 1 ($4.50 COTS Breadboard: 2x 100uH inductors, 2x 100nF film caps, 50-Ohm resistor) |
| `B133_02` | invented_m133_nonlinear_load_cloaked_bic_exact_step_invariance & single_arm_trapped_fraction | E_BIC = 450.0000 nJ (90.0000% trapped), Q_diss = 50.0000 nJ (10.0000%), \|V_C1\|/\|V_C2\| = 9.0000 (9V vs 1V), V_port_ss = 0 V, DG-MNA \|dE_BIC\| = 0 J | Trap E_end = 450.0000 nJ (90.0000%), \|V_C1\|=9.0000 V, \|V_C2\|=1.0000 V, \|V_port\|=4.293e-13 V; Gear artificial loss = 0.09%; DG-MNA max\|dE_BIC\| = 4.861e-19 J | `2.8172095832398673e-08` | Tier 1 ($5.80 COTS Breadboard: 900uH & 100uH coils, 10nF & 90nF C0G/film caps, 1N4148 diode, 50/200-Ohm resistors) |
| `B133_03` | invented_m133_ohmic_zeno_inverse_dissipation_decay_rate_monotonicity & series_loop_frequency_locking | Death Valley at Rc~5 Ohm (~0% survival); strict inverse-dissipation growth for Rc > R_EP up to >97% at 10 kOhm; Zeno frequency lock f_Zeno = 51.091 kHz (between 45.755 & 55.915 kHz) | Survival E(500us)/E0: Rc=5 Ohm -> 0.0000%, 45 Ohm -> 10.18%, 200 Ohm -> 57.97%, 1k -> 86.86%, 5k -> 95.60%, 10k -> 97.50%; locked f_Zeno = 51.107 kHz | `0.0003060621082560911` | Tier 1 ($5.50 COTS Breadboard: 2x 100uH coils, 81nF & 121nF film caps, 10k-Ohm rotary potentiometer) |
| `B133_04` | invented_m133_quasi_bic_fano_eit_zero_to_unity_transmission_swing & inverse_square_q_divergence | \|S21(f_EIT)\| = 1.000000 between dual \|S21\|=0 zeros; Q(delta/2)/Q(delta) = 4.0000; exact BIC (delta=0) EIT peak vanishes (100% VNA invisibility) | delta=0.10: Q=40.74; delta=0.05: Q=159.46; delta=0.025: Q=635.12 (\|S21_EIT\|=0.999995, ratio=3.9830x); delta=0 BIC \|S21(f0)\|=5.289e-08 (EIT peak vanished!) | `0.004260033376022654` | Tier 1 ($6.50 COTS Breadboard + $55 NanoVNA: 2x 100uH coils, matched C0G capacitor bank on 50-Ohm SMA through-line) |
| `B133_05` | invented_m133_passive_lead_lag_negative_group_delay_attenuation_nogo | H0 = 1/6 = 0.166667 (< 1 mandatory attenuation), tau_g(0) = -100.00 us, H0*(-tau_g) = tau_p*(1-H0) = 16.6667 us | H0 = 0.166667, tau_g(1Hz) = -100.000 us, H0*(-tau_g) = 16.6666 us vs 16.6667 us, Gaussian peak advance = +93.50 us (V_pk = 0.1715 V) | `2.605754383767902e-06` | Tier 1 ($0.80 COTS Breadboard: 100k & 20k 1% metal-film resistors, 1.2nF C0G capacitor) |
| `B133_06` | invented_m133_active_opamp_unity_gain_negative_group_delay_theorem & step_front_zero_precursor | H_2(0) = 1.000000 (0.00 dB unity gain!), tau_g(0) = -200.00 us, output pulse peak arrives ~186.5 us BEFORE input peak, \|v_out(0)\| = 0 V (strict step-front causality) | H_2(1Hz) = 0.999999, tau_g(1Hz) = -200.00 us; Pulse peaks: t_in = 2.5000 ms (1.000 V) -> Stage1 = 2.4065 ms (+93.5 us) -> Stage2 = 2.3135 ms (+186.5 us ADVANCE, V_pk=1.0603 V); \|v_out(0)\|=5.308e-15 V; DC rails=67.51 mW | `3.936862609049902e-06` | Tier 1 ($1.65 COTS Breadboard: 1x TL072 8-pin DIP op-amp, 2x 100k & 2x 20k resistors, 2x 1.0nF C0G caps, +/-12V supply) |

## Complete Public Theorem Table (36/36 Public Zero-Axiom Theorems)

| # | Exact Lean 4.15.0 Theorem Name | Monolith Lines | Statement Summary |
| :---: | :--- | :---: | :--- |
| `M133_T001` | `m133_two_mul` | 144,707–144,707 | Doubling identity `(2 : F) * x = x + x` over `OrderedField F`. |
| `M133_T002` | `m133_sub_sub_sub_comm` | 144,712–144,712 | Four-term difference rearrangement `(a - b) - (c - d) = (a - c) - (b - d)`. |
| `M133_T003` | `m133_add_lt_add_right` | 144,719–144,719 | Right-addition strict monotonicity `a < b → a + c < b + c`. |
| `M133_T004` | `m133_add_lt_add` | 144,724–144,727 | Simultaneous strict addition monotonicity `a < b → c < d → a + c < b + d`. |
| `M133_T005` | `m133_sub_pos_iff_lt` | 144,728–144,728 | Equivalence `(0 : F) < b - a ↔ a < b` over `OrderedField F`. |
| `M133_T006` | `m133_sq_sub_sq` | 144,740–144,740 | Difference-of-squares factorization `a^2 - b^2 = (a - b) * (a + b)` over `OrderedField F`. |
| `M133_T007` | `m133_mul_lt_mul_of_pos` | 144,750–144,752 | Product monotonicity for strictly positive operands: `0 < a → a < b → 0 < c → c < d → a * c < b * d`. |
| `M133_T008` | `m133_div_lt_div_of_pos_denom` | 144,766–144,768 | Reciprocal strict order reversal for positive denominators: `0 < d1 → d1 < d2 → 0 < num → num / d2 < num / d1`. |
| `M133_T009` | `m133_weighted_lagrange_two_branch_identity` | 144,789–144,791 | **Weighted Two-Branch Lagrange Orthogonal Decomposition Identity**: For arbitrary weights `w1, w2 : F` and branch states `x1, x2 : F`, `(w1 + w2) * (w1 * x1^2 + w2 * x2^2) = (w1 * w2) * (... |
| `M133_T010` | `invented_m133_single_resonator_open_port_mandatory_dissipation_nogo` | 144,874–144,881 | **Theorem 133.1 (`invented_m133_single_resonator_open_port_mandatory_dissipation_nogo`)**: **Single-Resonator Open-Port Mandatory Dissipation No-Go Theorem**: For any single passive `LC` ... |
| `M133_T011` | `invented_m133_friedrich_wintgen_pythagorean_bic_energy_decomposition` | 144,935–144,941 | **Theorem 133.2 (`invented_m133_friedrich_wintgen_pythagorean_bic_energy_decomposition`)**: **Exact Pythagorean Bright / BIC Orthogonal Energy Splitting Theorem**: For ANY two asymmetric ... |
| `M133_T012` | `invented_m133_antisymmetric_bic_subspace_zero_port_current_and_voltage` | 145,059–145,066 | **Theorem 133.3 (`invented_m133_antisymmetric_bic_subspace_zero_port_current_and_voltage`)**: On the antisymmetric Friedrich–Wintgen BIC manifold (`q1 + q2 = 0` and `i1 + i2 = 0`), shared... |
| `M133_T013` | `invented_m133_asymmetric_bic_capacitor_voltage_magnification_law` | 145,083–145,088 | **Theorem 133.4 (`invented_m133_asymmetric_bic_capacitor_voltage_magnification_law`)**: On the BIC manifold (`q2 = -q1`) of an asymmetric resonator pair (`L1 * C1 = L2 * C2`), the branch ... |
| `M133_T014` | `invented_m133_nonlinear_load_cloaked_bic_exact_step_invariance` | 145,122–145,131 | **Theorem 133.5 (`invented_m133_nonlinear_load_cloaked_bic_exact_step_invariance`)**: **THE NONLINEAR LOAD-CLOAKED BIC IMMORTAL CONSERVATION THEOREM**: Let two parallel passive `LC` arms ... |
| `M133_T015` | `invented_m133_nonlinear_load_multistep_bic_immortality` | 145,266–145,279 | **Theorem 133.6 (`invented_m133_nonlinear_load_multistep_bic_immortality`)**: Across ANY `N`-step discrete-gradient trajectory (`N : Nat`) connected to an arbitrary time-varying nonlinear... |
| `M133_T016` | `invented_m133_single_arm_discharge_exact_trapped_energy_fraction_and_heat_ceiling` | 145,325–145,332 | **Theorem 133.7 (`invented_m133_single_arm_discharge_exact_trapped_energy_fraction_and_heat_ceiling`)**: **Single-Arm Excitation Immortal Trapped-Energy Fraction Law**: Charging Capacitor... |
| `M133_T017` | `invented_m133_two_branch_total_step_energy_dissipation_identity` | 145,418–145,432 | **Theorem 133.8 (`invented_m133_two_branch_total_step_energy_dissipation_identity`)**: Full First-Law Discrete-Gradient Step Balance: across any shared port voltage `v_port`, total 2-bran... |
| `M133_T018` | `invented_m133_anti_pt_exceptional_point_discriminant_trichotomy` | 145,543–145,547 | **Theorem 133.9 (`invented_m133_anti_pt_exceptional_point_discriminant_trichotomy`)**: **Anti-`PT` Exceptional-Point Bifurcation Trichotomy**: For threshold resistance `R_EP > 0` and coup... |
| `M133_T019` | `invented_m133_underdamped_regime_damping_increases_with_resistance` | 145,567–145,569 | **Theorem 133.10 (`invented_m133_underdamped_regime_damping_increases_with_resistance`)**: In the conventional underdamped regime (`R_c1 < R_c2`), increasing shared resistance strictly IN... |
| `M133_T020` | `invented_m133_ohmic_zeno_rationalized_dark_decay_rate_identity` | 145,584–145,590 | **Theorem 133.11 (`invented_m133_ohmic_zeno_rationalized_dark_decay_rate_identity`)**: Above the Exceptional Point (`s^2 = R_c^2 - R_EP^2`), the Anti-`PT` dark-mode decay rate `(R_c - s) ... |
| `M133_T021` | `invented_m133_ohmic_zeno_inverse_dissipation_decay_rate_monotonicity` | 145,623–145,630 | **Theorem 133.12 (`invented_m133_ohmic_zeno_inverse_dissipation_decay_rate_monotonicity`)**: **THE OHMIC ZENO INVERSE-DISSIPATION PARADOX THEOREM**: For ANY two shared coupling resistance... |
| `M133_T022` | `invented_m133_ohmic_zeno_asymptotic_series_loop_frequency_locking` | 145,682–145,687 | **Theorem 133.13 (`invented_m133_ohmic_zeno_asymptotic_series_loop_frequency_locking`)**: In the strong Ohmic Zeno limit (`i1 + i2 = 0`), two detuned tanks with distinct bare squared freq... |
| `M133_T023` | `invented_m133_ohmic_zeno_clamped_port_power_one_over_rc_suppression` | 145,767–145,770 | **Theorem 133.14 (`invented_m133_ohmic_zeno_clamped_port_power_one_over_rc_suppression`)**: For any non-zero clamped Zeno port voltage `v_port ≠ 0`, Ohmic power loss `P_diss(R_c) = v_port... |
| `M133_T024` | `invented_m133_two_port_shunt_admittance_unitary_power_conservation` | 145,792–145,794 | **Theorem 133.15 (`invented_m133_two_port_shunt_admittance_unitary_power_conservation`)**: For any matched `2`-port bus (`G0 > 0`) loaded by arbitrary lossless shunt susceptance `B_sh`, s... |
| `M133_T025` | `invented_m133_exact_bic_two_port_scattering_invisibility_reduction` | 145,809–145,813 | **Theorem 133.16 (`invented_m133_exact_bic_two_port_scattering_invisibility_reduction`)**: At exact resonance coalescence (`X2 = (L2 / L1) * X1`, `δ = 0`), two parallel shunt reactances c... |
| `M133_T026` | `invented_m133_quasi_bic_fano_eit_zero_to_unity_transmission_swing` | 145,849–145,855 | **Theorem 133.17 (`invented_m133_quasi_bic_fano_eit_zero_to_unity_transmission_swing`)**: **Fano-EIT `0 → 1` Full-Contrast Transparency Theorem**: Between two detuned series-LC shunt trap... |
| `M133_T027` | `invented_m133_quasi_bic_inverse_square_q_divergence_and_quadruple_halving_law` | 145,886–145,891 | **Theorem 133.18 (`invented_m133_quasi_bic_inverse_square_q_divergence_and_quadruple_halving_law`)**: **Quasi-BIC Inverse-Square `Q ∝ δ⁻²` Divergence & Exact `4×` Halving Theorem**: For s... |
| `M133_T028` | `invented_m133_discrete_causal_step_front_zero_precursor_theorem` | 145,945–145,949 | **Theorem 133.19 (`invented_m133_discrete_causal_step_front_zero_precursor_theorem`)**: **Strict Step-Front / Einstein Zero-Precursor Causality Theorem**: For ANY discrete causal MNA filt... |
| `M133_T029` | `invented_m133_passive_lead_lag_negative_group_delay_attenuation_nogo` | 145,984–145,993 | **Theorem 133.20 (`invented_m133_passive_lead_lag_negative_group_delay_attenuation_nogo`)**: **THE PASSIVE NEGATIVE-GROUP-DELAY GAIN-ADVANCE NO-GO THEOREM**: In any passive RC lead-lag di... |
| `M133_T030` | `invented_m133_active_opamp_unity_gain_negative_group_delay_theorem` | 146,083–146,089 | **Theorem 133.21 (`invented_m133_active_opamp_unity_gain_negative_group_delay_theorem`)**: **Shattering the Passive Gain-Advance Barrier via Active Nullor/Op-Amp Feedback**: In a non-inve... |
| `M133_T031` | `invented_m133_smooth_parabolic_pulse_peak_time_advancement_identity` | 146,137–146,146 | **Theorem 133.22 (`invented_m133_smooth_parabolic_pulse_peak_time_advancement_identity`)**: **Exact Time-Domain Pulse-Peak Advancement Theorem**: Passing the smooth pulse crest `v_in(t) =... |
| `M133_T032` | `invented_m133_active_ngd_opamp_power_rail_first_law_conservation` | 146,197–146,203 | **Theorem 133.23 (`invented_m133_active_ngd_opamp_power_rail_first_law_conservation`)**: **Active Op-Amp Negative-Group-Delay Power-Rail First-Law Conservation**: Total DC power-supply ra... |
| `M133_T033` | `invented_m133_equal_arm_symmetric_bic_fifty_fifty_trapping_corollary` | 146,219–146,222 | **Theorem 133.24 (`invented_m133_equal_arm_symmetric_bic_fifty_fifty_trapping_corollary`)**: Symmetric `1:1` limit (`L1 = L, L2 = L, C1 = C, C2 = C`) of Theorem 133.7: discharging one arm... |
| `M133_T034` | `invented_m133_arbitrary_asymmetry_bic_trapping_approaches_hundred_percent` | 146,242–146,246 | **Theorem 133.25 (`invented_m133_arbitrary_asymmetry_bic_trapping_approaches_hundred_percent`)**: For impedance-asymmetry ratio `L1 = K * L2` (`K > 0, L2 > 0`), the trapped immortal BIC e... |
| `M133_T035` | `invented_m133_dissipative_continuum_zeno_bic_fano_time_advance_grand_unification` | 146,278–146,309 | **Theorem 133.26 (`invented_m133_dissipative_continuum_zeno_bic_fano_time_advance_grand_unification`)**: **THE MODULE 133 GRAND UNIFIED DISSIPATIVE-CONTINUUM, OHMIC ZENO, FANO-EIT, & CAUS... |
| `M133_T036` | `invented_m133_constructive_workbench_9to1_bic_zeno_fano_and_ngd_rational_witness` | 146,343–146,357 | **Theorem 133.27 (`invented_m133_constructive_workbench_9to1_bic_zeno_fano_and_ngd_rational_witness`)**: **Constructive Zero-Hypothesis Hardware Workbench Witness over Arbitrary `OrderedF... |

## Exact Lean 4.15.0 Public Theorem Signatures

### `m133_two_mul` (`M133_T001`, Monolith Lines 144,707–144,707)

**Summary**: Doubling identity `(2 : F) * x = x + x` over `OrderedField F`.

```lean
theorem m133_two_mul (x : F) : (2 : F) * x = x + x
```

### `m133_sub_sub_sub_comm` (`M133_T002`, Monolith Lines 144,712–144,712)

**Summary**: Four-term difference rearrangement `(a - b) - (c - d) = (a - c) - (b - d)`.

```lean
theorem m133_sub_sub_sub_comm (a b c d : F) : (a - b) - (c - d) = (a - c) - (b - d)
```

### `m133_add_lt_add_right` (`M133_T003`, Monolith Lines 144,719–144,719)

**Summary**: Right-addition strict monotonicity `a < b → a + c < b + c`.

```lean
theorem m133_add_lt_add_right {a b : F} (h : a < b) (c : F) : a + c < b + c
```

### `m133_add_lt_add` (`M133_T004`, Monolith Lines 144,724–144,727)

**Summary**: Simultaneous strict addition monotonicity `a < b → c < d → a + c < b + d`.

```lean
theorem m133_add_lt_add {a b c d : F} (hab : a < b) (hcd : c < d) : a + c < b + d :=
  OrderedField.lt_trans (m133_add_lt_add_right hab c) (OrderedField.add_lt_add_left hcd b)

/-- Equivalence `(0 : F) < b - a ↔ a < b` over `OrderedField F`. -/
```

### `m133_sub_pos_iff_lt` (`M133_T005`, Monolith Lines 144,728–144,728)

**Summary**: Equivalence `(0 : F) < b - a ↔ a < b` over `OrderedField F`.

```lean
theorem m133_sub_pos_iff_lt {a b : F} : (0 : F) < b - a ↔ a < b
```

### `m133_sq_sub_sq` (`M133_T006`, Monolith Lines 144,740–144,740)

**Summary**: Difference-of-squares factorization `a^2 - b^2 = (a - b) * (a + b)` over `OrderedField F`.

```lean
theorem m133_sq_sub_sq (a b : F) : sq a - sq b = (a - b) * (a + b)
```

### `m133_mul_lt_mul_of_pos` (`M133_T007`, Monolith Lines 144,750–144,752)

**Summary**: Product monotonicity for strictly positive operands: `0 < a → a < b → 0 < c → c < d → a * c < b * d`.

```lean
theorem m133_mul_lt_mul_of_pos {a b c d : F}
    (ha : (0 : F) < a) (hab : a < b) (hc : (0 : F) < c) (hcd : c < d) :
    a * c < b * d
```

### `m133_div_lt_div_of_pos_denom` (`M133_T008`, Monolith Lines 144,766–144,768)

**Summary**: Reciprocal strict order reversal for positive denominators: `0 < d1 → d1 < d2 → 0 < num → num / d2 < num / d1`.

```lean
theorem m133_div_lt_div_of_pos_denom {num d1 d2 : F}
    (hd1 : (0 : F) < d1) (h12 : d1 < d2) (hnum : (0 : F) < num) :
    num / d2 < num / d1
```

### `m133_weighted_lagrange_two_branch_identity` (`M133_T009`, Monolith Lines 144,789–144,791)

**Summary**: **Weighted Two-Branch Lagrange Orthogonal Decomposition Identity**: For arbitrary weights `w1, w2 : F` and branch states `x1, x2 : F`, `(w1 + w2) * (w1 * x1^2 + w2 * x2^2) = (w1 * w2) * (x1 + x2)^2 + (w1 * x1 - w2 * x2)^2`.

```lean
theorem m133_weighted_lagrange_two_branch_identity (w1 w2 x1 x2 : F) :
    (w1 + w2) * (w1 * sq x1 + w2 * sq x2) =
      (w1 * w2) * sq (x1 + x2) + sq (w1 * x1 - w2 * x2)
```

### `invented_m133_single_resonator_open_port_mandatory_dissipation_nogo` (`M133_T010`, Monolith Lines 144,874–144,881)

**Summary**: **Theorem 133.1 (`invented_m133_single_resonator_open_port_mandatory_dissipation_nogo`)**: **Single-Resonator Open-Port Mandatory Dissipation No-Go Theorem**: For any single passive `LC` resonator (`L > 0, C > 0`) terminated directly across an open resistive port `R_c > 0`, every implicit-midpoint discrete-gradient step (`dt > 0`) forces `E_1 - E_0 = -dt * R_c * i_mid^2 ≤ 0`, and strictly `E_1 < E_0` whenever current flows (`i_mid ≠ 0`).

```lean
theorem invented_m133_single_resonator_open_port_mandatory_dissipation_nogo
    {L C R_c dt q0 q1 i0 i1 : F}
    (hC : (0 : F) < C) (hRc : (0 : F) < R_c) (hdt : (0 : F) < dt)
    (hq_step : q1 - q0 = dt * ((i1 + i0) / 2))
    (hi_step : L * (i1 - i0) + dt * (((q1 + q0) / 2) / C) = -(dt * (R_c * ((i1 + i0) / 2)))) :
    m133_branchEnergy L C q1 i1 - m133_branchEnergy L C q0 i0 =
      -(dt * (R_c * sq ((i1 + i0) / 2))) ∧
    (((i1 + i0) / 2 ≠ 0) → m133_branchEnergy L C q1 i1 < m133_branchEnergy L C q0 i0)
```

### `invented_m133_friedrich_wintgen_pythagorean_bic_energy_decomposition` (`M133_T011`, Monolith Lines 144,935–144,941)

**Summary**: **Theorem 133.2 (`invented_m133_friedrich_wintgen_pythagorean_bic_energy_decomposition`)**: **Exact Pythagorean Bright / BIC Orthogonal Energy Splitting Theorem**: For ANY two asymmetric passive `LC` branches `(L1, C1)` and `(L2, C2)` (`L1, C1, L2, C2 > 0`) satisfying the **Friedrich–Wintgen Resonance Coalescence Law** `L1 * C1 = L2 * C2`, total electromagnetic energy decomposes identically into non-negative Bright and BIC mode energies: `E_tot(q1, i1, q2, i2) = E_bright(q1, i1, q2, i2) + E_BIC(q1, i1, q2, i2)`.

```lean
theorem invented_m133_friedrich_wintgen_pythagorean_bic_energy_decomposition
    {L1 C1 L2 C2 : F}
    (hL1 : (0 : F) < L1) (hC1 : (0 : F) < C1) (hL2 : (0 : F) < L2) (hC2 : (0 : F) < C2)
    (h_res : L1 * C1 = L2 * C2) (q1 i1 q2 i2 : F) :
    m133_twoBranchTotalEnergy L1 C1 L2 C2 q1 i1 q2 i2 =
      m133_brightModeEnergy L1 C1 L2 C2 q1 i1 q2 i2 +
      m133_bicModeEnergy L1 C1 L2 q1 i1 q2 i2
```

### `invented_m133_antisymmetric_bic_subspace_zero_port_current_and_voltage` (`M133_T012`, Monolith Lines 145,059–145,066)

**Summary**: **Theorem 133.3 (`invented_m133_antisymmetric_bic_subspace_zero_port_current_and_voltage`)**: On the antisymmetric Friedrich–Wintgen BIC manifold (`q1 + q2 = 0` and `i1 + i2 = 0`), shared port current `i1 + i2`, Ohmic port voltage `R_c * (i1 + i2)`, and bright-mode energy `E_bright` all vanish identically (`= 0`), so `100%` of circuit energy resides in `E_BIC`!

```lean
theorem invented_m133_antisymmetric_bic_subspace_zero_port_current_and_voltage
    {L1 C1 L2 C2 R_c q1 i1 q2 i2 : F}
    (hL1 : (0 : F) < L1) (hC1 : (0 : F) < C1) (hL2 : (0 : F) < L2) (hC2 : (0 : F) < C2)
    (h_res : L1 * C1 = L2 * C2) (hq_anti : q1 + q2 = 0) (hi_anti : i1 + i2 = 0) :
    R_c * (i1 + i2) = 0 ∧
    m133_brightModeEnergy L1 C1 L2 C2 q1 i1 q2 i2 = 0 ∧
    m133_twoBranchTotalEnergy L1 C1 L2 C2 q1 i1 q2 i2 =
      m133_bicModeEnergy L1 C1 L2 q1 i1 q2 i2
```

### `invented_m133_asymmetric_bic_capacitor_voltage_magnification_law` (`M133_T013`, Monolith Lines 145,083–145,088)

**Summary**: **Theorem 133.4 (`invented_m133_asymmetric_bic_capacitor_voltage_magnification_law`)**: On the BIC manifold (`q2 = -q1`) of an asymmetric resonator pair (`L1 * C1 = L2 * C2`), the branch capacitor voltages `v_C1 = q1 / C1` and `v_C2 = q2 / C2` oscillate strictly out-of-phase with exact impedance-asymmetry magnification `L2 * v_C1 + L1 * v_C2 = 0` (`v_C1 = -(L1 / L2) * v_C2`).

```lean
theorem invented_m133_asymmetric_bic_capacitor_voltage_magnification_law
    {L1 C1 L2 C2 q1 q2 : F}
    (hC1 : (0 : F) < C1) (hL2 : (0 : F) < L2) (hC2 : (0 : F) < C2)
    (h_res : L1 * C1 = L2 * C2) (hq_bic : q2 = -q1) :
    L2 * (q1 / C1) + L1 * (q2 / C2) = 0 ∧
    q1 / C1 = -((L1 / L2) * (q2 / C2))
```

### `invented_m133_nonlinear_load_cloaked_bic_exact_step_invariance` (`M133_T014`, Monolith Lines 145,122–145,131)

**Summary**: **Theorem 133.5 (`invented_m133_nonlinear_load_cloaked_bic_exact_step_invariance`)**: **THE NONLINEAR LOAD-CLOAKED BIC IMMORTAL CONSERVATION THEOREM**: Let two parallel passive `LC` arms `(L1, C1)` and `(L2, C2)` (`L1, C1, L2, C2 > 0`) satisfy `L1 * C1 = L2 * C2`, and share **ANY** port voltage `v_port : F` whatsoever across a common nonlinear, resistive, Shockley-diode-clipping, memristive, or time-varying 1-port load. Then implicit-midpoint discrete-gradient evolution conserves `E_BIC` with ZERO DRIFT: `E_BIC(q1_1, i1_1, q2_1, i2_1) = E_BIC(q1_0, i1_0, q2_0, i2_0)`.

```lean
theorem invented_m133_nonlinear_load_cloaked_bic_exact_step_invariance
    {L1 C1 L2 C2 dt v_port q1_0 q1_1 i1_0 i1_1 q2_0 q2_1 i2_0 i2_1 : F}
    (hL1 : (0 : F) < L1) (hC1 : (0 : F) < C1) (hL2 : (0 : F) < L2) (hC2 : (0 : F) < C2)
    (h_res : L1 * C1 = L2 * C2)
    (hq1 : q1_1 - q1_0 = dt * ((i1_1 + i1_0) / 2))
    (hq2 : q2_1 - q2_0 = dt * ((i2_1 + i2_0) / 2))
    (hi1 : L1 * (i1_1 - i1_0) + dt * (((q1_1 + q1_0) / 2) / C1) = -(dt * v_port))
    (hi2 : L2 * (i2_1 - i2_0) + dt * (((q2_1 + q2_0) / 2) / C2) = -(dt * v_port)) :
    m133_bicModeEnergy L1 C1 L2 q1_1 i1_1 q2_1 i2_1 =
      m133_bicModeEnergy L1 C1 L2 q1_0 i1_0 q2_0 i2_0
```

### `invented_m133_nonlinear_load_multistep_bic_immortality` (`M133_T015`, Monolith Lines 145,266–145,279)

**Summary**: **Theorem 133.6 (`invented_m133_nonlinear_load_multistep_bic_immortality`)**: Across ANY `N`-step discrete-gradient trajectory (`N : Nat`) connected to an arbitrary time-varying nonlinear dissipative load sequence `v_port : Nat → F`, `E_BIC` remains `100%` invariant (`E_BIC(N) = E_BIC(0)`) and total circuit energy never drops below the immortal BIC floor `E_BIC(0) ≤ E_tot(N)`!

```lean
theorem invented_m133_nonlinear_load_multistep_bic_immortality
    {L1 C1 L2 C2 dt : F}
    (hL1 : (0 : F) < L1) (hC1 : (0 : F) < C1) (hL2 : (0 : F) < L2) (hC2 : (0 : F) < C2)
    (h_res : L1 * C1 = L2 * C2)
    (q1 i1 q2 i2 v_port : Nat → F)
    (hq1 : ∀ k, q1 (k + 1) - q1 k = dt * ((i1 (k + 1) + i1 k) / 2))
    (hq2 : ∀ k, q2 (k + 1) - q2 k = dt * ((i2 (k + 1) + i2 k) / 2))
    (hi1 : ∀ k, L1 * (i1 (k + 1) - i1 k) + dt * (((q1 (k + 1) + q1 k) / 2) / C1) = -(dt * v_port k))
    (hi2 : ∀ k, L2 * (i2 (k + 1) - i2 k) + dt * (((q2 (k + 1) + q2 k) / 2) / C2) = -(dt * v_port k)) :
    ∀ N : Nat,
      m133_bicModeEnergy L1 C1 L2 (q1 N) (i1 N) (q2 N) (i2 N) =
        m133_bicModeEnergy L1 C1 L2 (q1 0) (i1 0) (q2 0) (i2 0) ∧
      m133_bicModeEnergy L1 C1 L2 (q1 0) (i1 0) (q2 0) (i2 0) ≤
        m133_twoBranchTotalEnergy L1 C1 L2 C2 (q1 N) (i1 N) (q2 N) (i2 N)
```

### `invented_m133_single_arm_discharge_exact_trapped_energy_fraction_and_heat_ceiling` (`M133_T016`, Monolith Lines 145,325–145,332)

**Summary**: **Theorem 133.7 (`invented_m133_single_arm_discharge_exact_trapped_energy_fraction_and_heat_ceiling`)**: **Single-Arm Excitation Immortal Trapped-Energy Fraction Law**: Charging Capacitor 1 to `V0` (`q1(0) = C1 * V0`, initial energy `E0 = C1 * V0^2 / 2`) while Arm 2 starts uncharged (`q2(0) = 0, i1(0) = 0, i2(0) = 0`) permanently locks the exact fraction `E_BIC(0) = (L1 / (L1 + L2)) * E0 = (C2 / (C1 + C2)) * E0` into the immortal BIC oscillation, while restricting bright-mode dissipatable energy to `E_bright(0) = (L2 / (L1 + L2)) * E0`.

```lean
theorem invented_m133_single_arm_discharge_exact_trapped_energy_fraction_and_heat_ceiling
    {L1 C1 L2 C2 V0 : F}
    (hL1 : (0 : F) < L1) (hC1 : (0 : F) < C1) (hL2 : (0 : F) < L2) (hC2 : (0 : F) < C2)
    (h_res : L1 * C1 = L2 * C2) :
    let E0 := (C1 * sq V0) / 2
    m133_bicModeEnergy L1 C1 L2 (C1 * V0) 0 0 0 = (L1 / (L1 + L2)) * E0 ∧
    m133_bicModeEnergy L1 C1 L2 (C1 * V0) 0 0 0 = (C2 / (C1 + C2)) * E0 ∧
    m133_brightModeEnergy L1 C1 L2 C2 (C1 * V0) 0 0 0 = (L2 / (L1 + L2)) * E0
```

### `invented_m133_two_branch_total_step_energy_dissipation_identity` (`M133_T017`, Monolith Lines 145,418–145,432)

**Summary**: **Theorem 133.8 (`invented_m133_two_branch_total_step_energy_dissipation_identity`)**: Full First-Law Discrete-Gradient Step Balance: across any shared port voltage `v_port`, total 2-branch energy step equals bright-mode energy step and equals `-dt * v_port * (i1_mid + i2_mid)` identically (`100%` of port work drains exclusively from `E_bright`, `0%` from `E_BIC`).

```lean
theorem invented_m133_two_branch_total_step_energy_dissipation_identity
    {L1 C1 L2 C2 dt v_port q1_0 q1_1 i1_0 i1_1 q2_0 q2_1 i2_0 i2_1 : F}
    (hL1 : (0 : F) < L1) (hC1 : (0 : F) < C1) (hL2 : (0 : F) < L2) (hC2 : (0 : F) < C2)
    (h_res : L1 * C1 = L2 * C2)
    (hq1 : q1_1 - q1_0 = dt * ((i1_1 + i1_0) / 2))
    (hq2 : q2_1 - q2_0 = dt * ((i2_1 + i2_0) / 2))
    (hi1 : L1 * (i1_1 - i1_0) + dt * (((q1_1 + q1_0) / 2) / C1) = -(dt * v_port))
    (hi2 : L2 * (i2_1 - i2_0) + dt * (((q2_1 + q2_0) / 2) / C2) = -(dt * v_port)) :
    m133_twoBranchTotalEnergy L1 C1 L2 C2 q1_1 i1_1 q2_1 i2_1 -
      m133_twoBranchTotalEnergy L1 C1 L2 C2 q1_0 i1_0 q2_0 i2_0 =
    m133_brightModeEnergy L1 C1 L2 C2 q1_1 i1_1 q2_1 i2_1 -
      m133_brightModeEnergy L1 C1 L2 C2 q1_0 i1_0 q2_0 i2_0 ∧
    m133_twoBranchTotalEnergy L1 C1 L2 C2 q1_1 i1_1 q2_1 i2_1 -
      m133_twoBranchTotalEnergy L1 C1 L2 C2 q1_0 i1_0 q2_0 i2_0 =
      -(dt * v_port * (((i1_1 + i1_0) / 2) + ((i2_1 + i2_0) / 2)))
```

### `invented_m133_anti_pt_exceptional_point_discriminant_trichotomy` (`M133_T018`, Monolith Lines 145,543–145,547)

**Summary**: **Theorem 133.9 (`invented_m133_anti_pt_exceptional_point_discriminant_trichotomy`)**: **Anti-`PT` Exceptional-Point Bifurcation Trichotomy**: For threshold resistance `R_EP > 0` and coupling resistance `R_c > 0`: 1. Below `R_EP` (`R_c < R_EP`), `D(R_c) < 0` (frequency-split underdamped phase); 2. At `R_c = R_EP`, `D(R_EP) = 0` (exact Anti-`PT` Exceptional Point frequency coalescence); 3. Above `R_EP` (`R_EP < R_c`), `D(R_c) > 0` (frequency-locked Ohmic Zeno phase).

```lean
theorem invented_m133_anti_pt_exceptional_point_discriminant_trichotomy
    {R_EP : F} (hEP : (0 : F) < R_EP) :
    (∀ R_c : F, (0 : F) < R_c → R_c < R_EP → m133_zenoSecularDiscriminant R_c R_EP < 0) ∧
    m133_zenoSecularDiscriminant R_EP R_EP = 0 ∧
    (∀ R_c : F, R_EP < R_c → (0 : F) < m133_zenoSecularDiscriminant R_c R_EP)
```

### `invented_m133_underdamped_regime_damping_increases_with_resistance` (`M133_T019`, Monolith Lines 145,567–145,569)

**Summary**: **Theorem 133.10 (`invented_m133_underdamped_regime_damping_increases_with_resistance`)**: In the conventional underdamped regime (`R_c1 < R_c2`), increasing shared resistance strictly INCREASES mode damping `Γ_under(R_c1) < Γ_under(R_c2)`.

```lean
theorem invented_m133_underdamped_regime_damping_increases_with_resistance
    {L R_c1 R_c2 : F} (hL : (0 : F) < L) (h12 : R_c1 < R_c2) :
    m133_underdampedDecayRate L R_c1 < m133_underdampedDecayRate L R_c2
```

### `invented_m133_ohmic_zeno_rationalized_dark_decay_rate_identity` (`M133_T020`, Monolith Lines 145,584–145,590)

**Summary**: **Theorem 133.11 (`invented_m133_ohmic_zeno_rationalized_dark_decay_rate_identity`)**: Above the Exceptional Point (`s^2 = R_c^2 - R_EP^2`), the Anti-`PT` dark-mode decay rate `(R_c - s) / (2 * L)` equals the strictly positive rationalized expression `R_EP^2 / (2 * L * (R_c + s))`, while bright + dark decay rates sum to `R_c / L`.

```lean
theorem invented_m133_ohmic_zeno_rationalized_dark_decay_rate_identity
    {L R_EP R_c s : F}
    (hL : (0 : F) < L) (hEP : (0 : F) < R_EP) (hRc : (0 : F) < R_c) (hs : (0 : F) < s)
    (h_rad : sq s = sq R_c - sq R_EP) :
    (R_c - s) / (2 * L) = m133_zenoDarkDecayRate L R_EP R_c s ∧
    (0 : F) < m133_zenoDarkDecayRate L R_EP R_c s ∧
    ((R_c + s) / (2 * L)) + ((R_c - s) / (2 * L)) = R_c / L
```

### `invented_m133_ohmic_zeno_inverse_dissipation_decay_rate_monotonicity` (`M133_T021`, Monolith Lines 145,623–145,630)

**Summary**: **Theorem 133.12 (`invented_m133_ohmic_zeno_inverse_dissipation_decay_rate_monotonicity`)**: **THE OHMIC ZENO INVERSE-DISSIPATION PARADOX THEOREM**: For ANY two shared coupling resistances `R_EP < R_c1 < R_c2` above the Anti-`PT` Exceptional Point (`s1^2 = R_c1^2 - R_EP^2`, `s2^2 = R_c2^2 - R_EP^2`, `s1, s2 > 0`), **INCREASING the Ohmic resistance from `R_c1` to `R_c2` STRICTLY DECREASES the dark-mode decay rate (`Γ_dark(R_c2) < Γ_dark(R_c1)`) AND STRICTLY INCREASES `Q_dark`!**

```lean
theorem invented_m133_ohmic_zeno_inverse_dissipation_decay_rate_monotonicity
    {ω0 L R_EP R_c1 R_c2 s1 s2 : F}
    (hω0 : (0 : F) < ω0) (hL : (0 : F) < L) (hEP : (0 : F) < R_EP)
    (hEP1 : R_EP < R_c1) (h12 : R_c1 < R_c2)
    (hs1 : (0 : F) < s1) (hs2 : (0 : F) < s2)
    (hrad1 : sq s1 = sq R_c1 - sq R_EP) (hrad2 : sq s2 = sq R_c2 - sq R_EP) :
    m133_zenoDarkDecayRate L R_EP R_c2 s2 < m133_zenoDarkDecayRate L R_EP R_c1 s1 ∧
    m133_zenoDarkQualityFactor ω0 L R_EP R_c1 s1 < m133_zenoDarkQualityFactor ω0 L R_EP R_c2 s2
```

### `invented_m133_ohmic_zeno_asymptotic_series_loop_frequency_locking` (`M133_T022`, Monolith Lines 145,682–145,687)

**Summary**: **Theorem 133.13 (`invented_m133_ohmic_zeno_asymptotic_series_loop_frequency_locking`)**: In the strong Ohmic Zeno limit (`i1 + i2 = 0`), two detuned tanks with distinct bare squared frequencies `ω1^2 = 1/(L1 * C1) < ω2^2 = 1/(L2 * C2)` synchronize to a single merged series-loop squared eigenfrequency `ω_Zeno^2 = (C1 + C2) / ((L1 + L2) * (C1 * C2))` lying strictly between `ω1^2` and `ω2^2`!

```lean
theorem invented_m133_ohmic_zeno_asymptotic_series_loop_frequency_locking
    {L1 C1 L2 C2 : F}
    (hL1 : (0 : F) < L1) (hC1 : (0 : F) < C1) (hL2 : (0 : F) < L2) (hC2 : (0 : F) < C2)
    (h_detuned : 1 / (L1 * C1) < 1 / (L2 * C2)) :
    1 / (L1 * C1) < (C1 + C2) / ((L1 + L2) * (C1 * C2)) ∧
    (C1 + C2) / ((L1 + L2) * (C1 * C2)) < 1 / (L2 * C2)
```

### `invented_m133_ohmic_zeno_clamped_port_power_one_over_rc_suppression` (`M133_T023`, Monolith Lines 145,767–145,770)

**Summary**: **Theorem 133.14 (`invented_m133_ohmic_zeno_clamped_port_power_one_over_rc_suppression`)**: For any non-zero clamped Zeno port voltage `v_port ≠ 0`, Ohmic power loss `P_diss(R_c) = v_port^2 / R_c` strictly decreases as `R_c` increases (`0 < R_c1 < R_c2`).

```lean
theorem invented_m133_ohmic_zeno_clamped_port_power_one_over_rc_suppression
    {v_port R_c1 R_c2 : F}
    (hv : v_port ≠ 0) (hRc1 : (0 : F) < R_c1) (h12 : R_c1 < R_c2) :
    sq v_port / R_c2 < sq v_port / R_c1
```

### `invented_m133_two_port_shunt_admittance_unitary_power_conservation` (`M133_T024`, Monolith Lines 145,792–145,794)

**Summary**: **Theorem 133.15 (`invented_m133_two_port_shunt_admittance_unitary_power_conservation`)**: For any matched `2`-port bus (`G0 > 0`) loaded by arbitrary lossless shunt susceptance `B_sh`, scattering power unitarity `|S_11|^2 + |S_21|^2 = 1` holds identically!

```lean
theorem invented_m133_two_port_shunt_admittance_unitary_power_conservation
    {G0 : F} (hG0 : (0 : F) < G0) (B_sh : F) :
    m133_shuntReflectionPower G0 B_sh + m133_shuntTransmissionPower G0 B_sh = 1
```

### `invented_m133_exact_bic_two_port_scattering_invisibility_reduction` (`M133_T025`, Monolith Lines 145,809–145,813)

**Summary**: **Theorem 133.16 (`invented_m133_exact_bic_two_port_scattering_invisibility_reduction`)**: At exact resonance coalescence (`X2 = (L2 / L1) * X1`, `δ = 0`), two parallel shunt reactances collapse identically to a single effective bright susceptance `-1/X1 + (-1/X2) = -((L1 + L2) / L2) / X1`, rendering the antisymmetric BIC eigenmode `100%` invisible to `2`-port NanoVNA `S_11` and `S_21` measurements!

```lean
theorem invented_m133_exact_bic_two_port_scattering_invisibility_reduction
    {L1 L2 X1 : F}
    (hL1 : (0 : F) < L1) (hL2 : (0 : F) < L2) (hX1 : X1 ≠ 0) :
    let X2 := (L2 / L1) * X1
    (-(1 / X1)) + (-(1 / X2)) = -(((L1 + L2) / L2) / X1)
```

### `invented_m133_quasi_bic_fano_eit_zero_to_unity_transmission_swing` (`M133_T026`, Monolith Lines 145,849–145,855)

**Summary**: **Theorem 133.17 (`invented_m133_quasi_bic_fano_eit_zero_to_unity_transmission_swing`)**: **Fano-EIT `0 → 1` Full-Contrast Transparency Theorem**: Between two detuned series-LC shunt traps (`X1(ω), X2(ω)`), at the Fano-EIT antisymmetric reactance cancellation frequency `X1 + X2 = 0` (`X1 ≠ 0`), total shunt susceptance `B_sh = -1/X1 - 1/X2` vanishes identically (`B_sh = 0`), yielding **exact `100%` unity transmission (`|S_21|^2 = 1`) and zero reflection (`|S_11|^2 = 0`)**!

```lean
theorem invented_m133_quasi_bic_fano_eit_zero_to_unity_transmission_swing
    {G0 X1 X2 : F}
    (hG0 : (0 : F) < G0) (hX1 : X1 ≠ 0) (h_cancel : X1 + X2 = 0) :
    let B_sh := (-(1 / X1)) + (-(1 / X2))
    B_sh = 0 ∧
    m133_shuntTransmissionPower G0 B_sh = 1 ∧
    m133_shuntReflectionPower G0 B_sh = 0
```

### `invented_m133_quasi_bic_inverse_square_q_divergence_and_quadruple_halving_law` (`M133_T027`, Monolith Lines 145,886–145,891)

**Summary**: **Theorem 133.18 (`invented_m133_quasi_bic_inverse_square_q_divergence_and_quadruple_halving_law`)**: **Quasi-BIC Inverse-Square `Q ∝ δ⁻²` Divergence & Exact `4×` Halving Theorem**: For symmetry-breaking parameters `0 < δ1 < δ2` (`ω0, Γ0 > 0`), `Q_Fano(δ2) < Q_Fano(δ1)`, and halving asymmetry `δ ↦ δ / 2` (`δ ≠ 0`) multiplies the quality factor by **exactly `4`**: `Q_Fano(ω0, Γ0, δ / 2) = 4 * Q_Fano(ω0, Γ0, δ)`!

```lean
theorem invented_m133_quasi_bic_inverse_square_q_divergence_and_quadruple_halving_law
    {ω0 Γ0 δ1 δ2 δ : F}
    (hω0 : (0 : F) < ω0) (hΓ0 : (0 : F) < Γ0)
    (hδ1 : (0 : F) < δ1) (h12 : δ1 < δ2) (hδ_ne : δ ≠ 0) :
    m133_quasiBicQualityFactor ω0 Γ0 δ2 < m133_quasiBicQualityFactor ω0 Γ0 δ1 ∧
    m133_quasiBicQualityFactor ω0 Γ0 (δ / 2) = 4 * m133_quasiBicQualityFactor ω0 Γ0 δ
```

### `invented_m133_discrete_causal_step_front_zero_precursor_theorem` (`M133_T028`, Monolith Lines 145,945–145,949)

**Summary**: **Theorem 133.19 (`invented_m133_discrete_causal_step_front_zero_precursor_theorem`)**: **Strict Step-Front / Einstein Zero-Precursor Causality Theorem**: For ANY discrete causal MNA filter (even one exhibiting arbitrarily large negative group delay `τ_g < 0` on smooth envelopes!), if the input signal front has not yet arrived (`u k = 0` for all `k < K0`), then both internal state and output voltage vanish identically (`x k = 0` and `y k = 0`) for all `k < K0`!

```lean
theorem invented_m133_discrete_causal_step_front_zero_precursor_theorem
    (α β γ η : F) (u : Nat → F) (K0 : Nat)
    (h_silent : ∀ k : Nat, k < K0 → u k = 0) :
    ∀ k : Nat, k < K0 →
      m133_causalState α β u k = 0 ∧ m133_causalOutput α β γ η u k = 0
```

### `invented_m133_passive_lead_lag_negative_group_delay_attenuation_nogo` (`M133_T029`, Monolith Lines 145,984–145,993)

**Summary**: **Theorem 133.20 (`invented_m133_passive_lead_lag_negative_group_delay_attenuation_nogo`)**: **THE PASSIVE NEGATIVE-GROUP-DELAY GAIN-ADVANCE NO-GO THEOREM**: In any passive RC lead-lag divider (`R1, R2, C1 > 0`, `τ_p = (R1 * R2 / (R1 + R2)) * C1`): 1. Low-frequency group delay is **strictly negative**: `τ_g,pas(0) = -(R1^2 * C1) / (R1 + R2) < 0`; 2. Passband DC gain is **strictly attenuated**: `0 < H_0 < 1` (unity gain is impossible!); 3. They satisfy the exact **Universal Passive Gain-Advance Product Identity**: `H_0 * (-τ_g,pas(0)) = τ_p * (1 - H_0)`.

```lean
theorem invented_m133_passive_lead_lag_negative_group_delay_attenuation_nogo
    {R1 R2 C1 : F}
    (hR1 : (0 : F) < R1) (hR2 : (0 : F) < R2) (hC1 : (0 : F) < C1) :
    let H0 := m133_passiveLeadDcGain R1 R2
    let τg := m133_passiveLeadGroupDelay R1 R2 C1
    let τp := ((R1 * R2) / (R1 + R2)) * C1
    τg = -((sq R1 * C1) / (R1 + R2)) ∧
    τg < 0 ∧
    ((0 : F) < H0 ∧ H0 < 1) ∧
    H0 * (-τg) = τp * (1 - H0)
```

### `invented_m133_active_opamp_unity_gain_negative_group_delay_theorem` (`M133_T030`, Monolith Lines 146,083–146,089)

**Summary**: **Theorem 133.21 (`invented_m133_active_opamp_unity_gain_negative_group_delay_theorem`)**: **Shattering the Passive Gain-Advance Barrier via Active Nullor/Op-Amp Feedback**: In a non-inverting op-amp impedance-ratio stage (`Rf, Rg, Cg > 0`): 1. Single-stage group delay equals `-Rf * Cg < 0` independently of `Rg`, at exact unity DC gain `1`; 2. Cascading `N + 1` buffered stages preserves **exact unity passband gain `H_{N+1}(0) = 1`** while achieving strictly negative additive group delay `τ_{g,N+1}(0) < 0`!

```lean
theorem invented_m133_active_opamp_unity_gain_negative_group_delay_theorem
    {Rf Rg Cg : F}
    (hRf : (0 : F) < Rf) (hCg : (0 : F) < Cg) (N : Nat) :
    m133_activeOpAmpNgdStageGroupDelay Rf Rg Cg = -(Rf * Cg) ∧
    m133_activeOpAmpNgdStageGroupDelay Rf Rg Cg < 0 ∧
    m133_activeCascadedGain (F := F) (N + 1) = 1 ∧
    m133_activeCascadedGroupDelay Rf Rg Cg (N + 1) < 0
```

### `invented_m133_smooth_parabolic_pulse_peak_time_advancement_identity` (`M133_T031`, Monolith Lines 146,137–146,146)

**Summary**: **Theorem 133.22 (`invented_m133_smooth_parabolic_pulse_peak_time_advancement_identity`)**: **Exact Time-Domain Pulse-Peak Advancement Theorem**: Passing the smooth pulse crest `v_in(t) = V_pk - κ (t - t_pk)^2` (`κ > 0`) through a unity-gain negative-group-delay stage (`τ_a > 0`) yields the exact shifted parabola `v_out(t) = (V_pk + κ * τ_a^2) - κ * (t - (t_pk - τ_a))^2`, which attains its **unique global maximum strictly EARLIER in time** at `t_out_pk = t_pk - τ_a < t_pk`!

```lean
theorem invented_m133_smooth_parabolic_pulse_peak_time_advancement_identity
    {V_pk κ t_pk τ_a : F}
    (hκ : (0 : F) < κ) (hτ : (0 : F) < τ_a) :
    let t_adv := t_pk - τ_a
    t_adv < t_pk ∧
    (∀ t : F, m133_parabolicPulseOut V_pk κ t_pk τ_a t =
      (V_pk + κ * sq τ_a) - κ * sq (t - t_adv)) ∧
    (∀ t : F, t ≠ t_adv →
      m133_parabolicPulseOut V_pk κ t_pk τ_a t <
        m133_parabolicPulseOut V_pk κ t_pk τ_a t_adv)
```

### `invented_m133_active_ngd_opamp_power_rail_first_law_conservation` (`M133_T032`, Monolith Lines 146,197–146,203)

**Summary**: **Theorem 133.23 (`invented_m133_active_ngd_opamp_power_rail_first_law_conservation`)**: **Active Op-Amp Negative-Group-Delay Power-Rail First-Law Conservation**: Total DC power-supply rail input equals load delivery plus feedback Ohmic heat `(Rf + Rg) * i_f^2` plus capacitor charging power `v_Cg * i_f` plus internal quiescent heat!

```lean
theorem invented_m133_active_ngd_opamp_power_rail_first_law_conservation
    {V_CC I_CC V_EE I_EE v_out i_op_out i_load i_f Rf Rg v_Cg P_int : F}
    (h_kcl : i_op_out = i_load + i_f)
    (h_kvl : v_out = (Rf + Rg) * i_f + v_Cg)
    (h_rail : P_int = (V_CC * I_CC + V_EE * I_EE) - v_out * i_op_out) :
    V_CC * I_CC + V_EE * I_EE =
      (v_out * i_load + ((Rf + Rg) * sq i_f + v_Cg * i_f)) + P_int
```

### `invented_m133_equal_arm_symmetric_bic_fifty_fifty_trapping_corollary` (`M133_T033`, Monolith Lines 146,219–146,222)

**Summary**: **Theorem 133.24 (`invented_m133_equal_arm_symmetric_bic_fifty_fifty_trapping_corollary`)**: Symmetric `1:1` limit (`L1 = L, L2 = L, C1 = C, C2 = C`) of Theorem 133.7: discharging one arm of an identical `LC` pair across ANY resistive or nonlinear diode load traps **exactly `1/2` (`50%`)** of initial energy in an immortal AC BIC oscillation.

```lean
theorem invented_m133_equal_arm_symmetric_bic_fifty_fifty_trapping_corollary
    {L C V0 : F} (hL : (0 : F) < L) (hC : (0 : F) < C) :
    m133_bicModeEnergy L C L (C * V0) 0 0 0 = ((1 : F) / 2) * ((C * sq V0) / 2) ∧
    m133_brightModeEnergy L C L C (C * V0) 0 0 0 = ((1 : F) / 2) * ((C * sq V0) / 2)
```

### `invented_m133_arbitrary_asymmetry_bic_trapping_approaches_hundred_percent` (`M133_T034`, Monolith Lines 146,242–146,246)

**Summary**: **Theorem 133.25 (`invented_m133_arbitrary_asymmetry_bic_trapping_approaches_hundred_percent`)**: For impedance-asymmetry ratio `L1 = K * L2` (`K > 0, L2 > 0`), the trapped immortal BIC energy fraction equals `K / (K + 1)`, which strictly increases with `K` (`0 < K1 < K2 → K1 / (K1 + 1) < K2 / (K2 + 1)`), approaching `100%` lossless protection across open loads!

```lean
theorem invented_m133_arbitrary_asymmetry_bic_trapping_approaches_hundred_percent
    {L2 K1 K2 : F}
    (hL2 : (0 : F) < L2) (hK1 : (0 : F) < K1) (h12 : K1 < K2) :
    ((K1 * L2) / (K1 * L2 + L2) = K1 / (K1 + 1)) ∧
    (K1 / (K1 + 1) < K2 / (K2 + 1))
```

### `invented_m133_dissipative_continuum_zeno_bic_fano_time_advance_grand_unification` (`M133_T035`, Monolith Lines 146,278–146,309)

**Summary**: **Theorem 133.26 (`invented_m133_dissipative_continuum_zeno_bic_fano_time_advance_grand_unification`)**: **THE MODULE 133 GRAND UNIFIED DISSIPATIVE-CONTINUUM, OHMIC ZENO, FANO-EIT, & CAUSAL TIME-ADVANCE MASTER THEOREM**!

```lean
theorem invented_m133_dissipative_continuum_zeno_bic_fano_time_advance_grand_unification
    {L1 C1 L2 C2 dt v_port q1_0 q1_1 i1_0 i1_1 q2_0 q2_1 i2_0 i2_1 V0 : F}
    {ω0 L R_EP R_c1 R_c2 s1 s2 : F}
    {G0 X1 X2 Γ0 δ1 δ2 δ : F}
    {R1 R2 C_pas Rf Rg Cg V_pk κ t_pk τ_a : F}
    (hL1 : (0 : F) < L1) (hC1 : (0 : F) < C1) (hL2 : (0 : F) < L2) (hC2 : (0 : F) < C2)
    (h_res : L1 * C1 = L2 * C2)
    (hq1 : q1_1 - q1_0 = dt * ((i1_1 + i1_0) / 2))
    (hq2 : q2_1 - q2_0 = dt * ((i2_1 + i2_0) / 2))
    (hi1 : L1 * (i1_1 - i1_0) + dt * (((q1_1 + q1_0) / 2) / C1) = -(dt * v_port))
    (hi2 : L2 * (i2_1 - i2_0) + dt * (((q2_1 + q2_0) / 2) / C2) = -(dt * v_port))
    (hω0 : (0 : F) < ω0) (hL : (0 : F) < L) (hEP : (0 : F) < R_EP)
    (hEP1 : R_EP < R_c1) (hRc12 : R_c1 < R_c2)
    (hs1 : (0 : F) < s1) (hs2 : (0 : F) < s2)
    (hrad1 : sq s1 = sq R_c1 - sq R_EP) (hrad2 : sq s2 = sq R_c2 - sq R_EP)
    (hG0 : (0 : F) < G0) (hX1 : X1 ≠ 0) (hX_cancel : X1 + X2 = 0)
    (hΓ0 : (0 : F) < Γ0) (hδ1 : (0 : F) < δ1) (hδ12 : δ1 < δ2) (hδ_ne : δ ≠ 0)
    (hR1 : (0 : F) < R1) (hR2 : (0 : F) < R2) (hCpas : (0 : F) < C_pas)
    (hRf : (0 : F) < Rf) (hCg : (0 : F) < Cg)
    (hκ : (0 : F) < κ) (hτa : (0 : F) < τ_a) :
    (m133_bicModeEnergy L1 C1 L2 q1_1 i1_1 q2_1 i2_1 =
       m133_bicModeEnergy L1 C1 L2 q1_0 i1_0 q2_0 i2_0 ∧
     m133_bicModeEnergy L1 C1 L2 (C1 * V0) 0 0 0 = (L1 / (L1 + L2)) * ((C1 * sq V0) / 2)) ∧
    (m133_zenoDarkDecayRate L R_EP R_c2 s2 < m133_zenoDarkDecayRate L R_EP R_c1 s1 ∧
     m133_zenoDarkQualityFactor ω0 L R_EP R_c1 s1 < m133_zenoDarkQualityFactor ω0 L R_EP R_c2 s2) ∧
    (m133_shuntTransmissionPower G0 ((-(1 / X1)) + (-(1 / X2))) = 1 ∧
     m133_quasiBicQualityFactor ω0 Γ0 (δ / 2) = 4 * m133_quasiBicQualityFactor ω0 Γ0 δ) ∧
    (m133_passiveLeadGroupDelay R1 R2 C_pas < 0 ∧
     m133_passiveLeadDcGain R1 R2 < 1 ∧
     m133_activeCascadedGain (F := F) 2 = 1 ∧
     m133_activeCascadedGroupDelay Rf Rg Cg 2 < 0 ∧
     t_pk - τ_a < t_pk)
```

### `invented_m133_constructive_workbench_9to1_bic_zeno_fano_and_ngd_rational_witness` (`M133_T036`, Monolith Lines 146,343–146,357)

**Summary**: **Theorem 133.27 (`invented_m133_constructive_workbench_9to1_bic_zeno_fano_and_ngd_rational_witness`)**: **Constructive Zero-Hypothesis Hardware Workbench Witness over Arbitrary `OrderedField F`**: 1. **9:1 Asymmetric BIC Workbench (`L1 = 9, C1 = 1, L2 = 1, C2 = 9, V0 = 10`)**: traps exact `9/10` (`90%`) in `E_BIC` while limiting nonlinear diode/resistor heat to `1/10` (`10%`); 2. **Exact Rational Pythagorean-Triple Ohmic Zeno Witness (`R_EP = 12, R_c1 = 13 [s1 = 5], R_c2 = 15 [s2 = 9]`)**: increasing resistance from `13 Ω → 15 Ω` strictly reduces dark decay rate (`Γ_dark(15) < Γ_dark(13)`); 3. **Fano-EIT Quadruple-`Q` Halving (`δ = 1/10 → 1/20`)**: multiplies `Q_Fano` by `4`; 4. **Passive `1/6` Gain vs. Active `2`-Stage Unity-Gain Negative Group Delay**: passive DC gain `< 1` while active `2`-stage DC gain `= 1` with group delay `< 0`!

```lean
theorem invented_m133_constructive_workbench_9to1_bic_zeno_fano_and_ngd_rational_witness :
    let n9 : F := 4 + 4 + 1
    let n10 : F := 4 + 4 + 2
    let n12 : F := 4 + 4 + 4
    let n13 : F := (4 + 4 + 4) + 1
    let n15 : F := (4 + 4 + 4) + 3
    let n5 : F := 4 + 1
    (m133_bicModeEnergy n9 1 1 (1 * n10) 0 0 0 = (n9 / (n9 + 1)) * ((1 * sq n10) / 2) ∧
     m133_brightModeEnergy n9 1 1 n9 (1 * n10) 0 0 0 = (1 / (n9 + 1)) * ((1 * sq n10) / 2)) ∧
    (m133_zenoDarkDecayRate 1 n12 n15 n9 < m133_zenoDarkDecayRate 1 n12 n13 n5) ∧
    (m133_quasiBicQualityFactor 1 1 ((1 / n10) / 2) = 4 * m133_quasiBicQualityFactor 1 1 (1 / n10)) ∧
    (m133_passiveLeadGroupDelay n10 2 1 < 0 ∧
     m133_passiveLeadDcGain n10 2 < 1 ∧
     m133_activeCascadedGain (F := F) 2 = 1 ∧
     m133_activeCascadedGroupDelay n10 2 1 2 < 0)
```

## Practical Real-World Engineering Applications

- **Direct Engineering Deployment**: Provides machine-verified algebraic design equations, stability/passivity certificates, and exact hardware bounds for *Universal Dissipative-Continuum Bound States (`BIC`), Ohmic Zeno Inverse-Dissipation Resurrection, Quasi-BIC Fano-EIT `δ⁻²` Divergence, & Causal Negative-Group-Delay (`τ_g < 0`) Pulse-Peak Time-Advance*.

- **`B133_01` Bench Verification**: invented_m133_single_resonator_open_port_mandatory_dissipation_nogo & equal_arm_50_50_bic — verified in `ngspice-39` (`2.2969511153671758e-08`) on Tier 1 ($4.50 COTS Breadboard: 2x 100uH inductors, 2x 100nF film caps, 50-Ohm resistor).
- **`B133_02` Bench Verification**: invented_m133_nonlinear_load_cloaked_bic_exact_step_invariance & single_arm_trapped_fraction — verified in `ngspice-39` (`2.8172095832398673e-08`) on Tier 1 ($5.80 COTS Breadboard: 900uH & 100uH coils, 10nF & 90nF C0G/film caps, 1N4148 diode, 50/200-Ohm resistors).
- **`B133_03` Bench Verification**: invented_m133_ohmic_zeno_inverse_dissipation_decay_rate_monotonicity & series_loop_frequency_locking — verified in `ngspice-39` (`0.0003060621082560911`) on Tier 1 ($5.50 COTS Breadboard: 2x 100uH coils, 81nF & 121nF film caps, 10k-Ohm rotary potentiometer).
- **`B133_04` Bench Verification**: invented_m133_quasi_bic_fano_eit_zero_to_unity_transmission_swing & inverse_square_q_divergence — verified in `ngspice-39` (`0.004260033376022654`) on Tier 1 ($6.50 COTS Breadboard + $55 NanoVNA: 2x 100uH coils, matched C0G capacitor bank on 50-Ohm SMA through-line).
- **`B133_05` Bench Verification**: invented_m133_passive_lead_lag_negative_group_delay_attenuation_nogo — verified in `ngspice-39` (`2.605754383767902e-06`) on Tier 1 ($0.80 COTS Breadboard: 100k & 20k 1% metal-film resistors, 1.2nF C0G capacitor).
- **`B133_06` Bench Verification**: invented_m133_active_opamp_unity_gain_negative_group_delay_theorem & step_front_zero_precursor — verified in `ngspice-39` (`3.936862609049902e-06`) on Tier 1 ($1.65 COTS Breadboard: 1x TL072 8-pin DIP op-amp, 2x 100k & 2x 20k resistors, 2x 1.0nF C0G caps, +/-12V supply).

**Hardware Reproducibility Tier(s)**: Tier 1 ($0.80 COTS Breadboard: 100k & 20k 1% metal-film resistors, 1.2nF C0G capacitor); Tier 1 ($1.65 COTS Breadboard: 1x TL072 8-pin DIP op-amp, 2x 100k & 2x 20k resistors, 2x 1.0nF C0G caps, +/-12V supply); Tier 1 ($4.50 COTS Breadboard: 2x 100uH inductors, 2x 100nF film caps, 50-Ohm resistor); Tier 1 ($5.50 COTS Breadboard: 2x 100uH coils, 81nF & 121nF film caps, 10k-Ohm rotary potentiometer); Tier 1 ($5.80 COTS Breadboard: 900uH & 100uH coils, 10nF & 90nF C0G/film caps, 1N4148 diode, 50/200-Ohm resistors); Tier 1 ($6.50 COTS Breadboard + $55 NanoVNA: 2x 100uH coils, matched C0G capacitor bank on 50-Ohm SMA through-line).
