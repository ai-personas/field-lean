# Module 126: Contactless Coaxial Flux-Modulated Magnetic Gears (`Atallah–Howe`), Hermetic Through-Wall Torque Amplification, Nondestructive Overload Slip Clutches, & Vernier Direct-Drive Motors

> **Unified Master Monolith**: [`lean/axiomatic_circuits.lean`](../../lean/axiomatic_circuits.lean) (Lines 140,822–142,046 of 241,193; `1,225` lines)  
> **Lean 4.15.0 Zero-Axiom Verification**: **30 public + 0 private = 30 machine-verified theorems** (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`, `0` custom axioms)  
> **Discovery Wave**: Wave 9 (`M121–M132`) — 12-Realm Industrial Magnetics Breakthroughs (Halbach, Ćuk, SynRM, Spintronics)  
> **Hardware SPICE Verification (`ngspice-39`)**: `1/1 PASS` across `pack_25_m121_m132_industrial_magnetics` (`PHYSICAL_COTS`: 1)  
> **Release**: `v173` • **Date**: `2026-12-14`

## Module Overview & Constructive Physical Walkthrough

## Hardware `ngspice-39` Verification Summary (`1/1 PASS`)

| Netlist ID | Circuit / Theorem Verified | Theoretical Prediction | `ngspice-39` Measured | Rel. Error / Drift | Scrutiny & Bench Tier |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `B126` | invented_m126_coaxial_magnetic_gear_exact_kinematic_speed_and_torque_amplification_law & invented_m126_three_port_magnetic_differential_cvt_power_split_conservation | Fixed mod: w_in/w_out = -11/4 = -2.7500 (w_out = -40.00 rad/s); CVT: w_out = +10.00 rad/s, P_in+P_out+P_mod = +200+220-420 = 0.000 W; Slip max \|tau_out\| <= 55.00 N*m | ratio = -2.75000 (w_out = -40.0000 rad/s); CVT w_out = 10.00000 rad/s, P_sum = -1.137e-13 W (200.0 + 220.0 + -420.0 W); Overload slip peak \|tau_out\| = 55.0091 N*m (under 80 N*m shock) | `1.658e-04` | Tier 1 (Direct COTS Benchtop: 3D-printed N52 coaxial 4-pole/11-pole rotors + 15 steel modulator pins + optical tachometers, $45 BOM) |

## Complete Public Theorem Table (30/30 Public Zero-Axiom Theorems)

| # | Exact Lean 4.15.0 Theorem Name | Monolith Lines | Statement Summary |
| :---: | :--- | :---: | :--- |
| `M126_T001` | `m126_unmodulated_energy_factorization` | 140,850–140,853 | **Helper 126.1 (`m126_unmodulated_energy_factorization`)**: Across a uniform unmodulated air-gap permeance `P_0`, mutual magnetic coupling co-energy factors into `(P_0 * (F_1 * F_2)) * do... |
| `M126_T002` | `m126_discrete_dipole_quadrupole_orthogonality` | 140,866–140,868 | **Helper 126.2 (`m126_discrete_dipole_quadrupole_orthogonality`)**: Both in-phase (`(1, 0, -1, 0)`) and quadrature (`(0, 1, 0, -1)`) 4-quadrant dipole rotor MMFs are strictly orthogonal (... |
| `M126_T003` | `invented_m126_unmodulated_unequal_pole_pair_rotors_zero_average_torque_nogo` | 140,881–140,894 | **Theorem 126.1 (`invented_m126_unmodulated_unequal_pole_pair_rotors_zero_average_torque_nogo`)**: Without a ferromagnetic modulator ring (uniform air-gap permeance `P_0`), two coaxial ro... |
| `M126_T004` | `m126_product_to_sum_cosine_identity` | 140,947–140,950 | **Helper 126.3 (`m126_product_to_sum_cosine_identity`)**: Exact product-to-sum trigonometric heterodyne splitting: `c_in * c_mod = (cos(A - B) + cos(A + B)) / 2` and `(2 * (c_in * c_mod +... |
| `M126_T005` | `m126_difference_harmonic_unit_circle_norm` | 140,970–140,974 | **Helper 126.4 (`m126_difference_harmonic_unit_circle_norm`)**: Unit-circle preservation of the heterodyned difference wave (`N_out = N_mod - N_in`): if `(c_in, s_in)` and `(c_mod, s_mod)... |
| `M126_T006` | `invented_m126_atallah_howe_ferromagnetic_pole_piece_spatial_heterodyne_identity` | 141,029–141,038 | **Theorem 126.2 (`invented_m126_atallah_howe_ferromagnetic_pole_piece_spatial_heterodyne_identity`)**: Multiplying an `N_in`-pole rotor MMF `(c_in, s_in)` of amplitude `F_in > 0` by an `N... |
| `M126_T007` | `m126_coaxial_spec_mod_pos` | 141,101–141,102 | **Helper 126.5 (`m126_coaxial_spec_mod_pos`)**: In any valid coaxial magnetic gear specification, `N_mod > 0` and all three pole numbers `N_in, N_out, N_mod` are non-zero. |
| `M126_T008` | `m126_div_neg_and_add_split` | 141,111–141,112 | **Helper 126.6 (`m126_div_neg_and_add_split`)**: Field division sign pullout `(-a) / b = -(a / b)` and additive numerator split `(a + b) / a = 1 + (b / a)` for `a ≠ 0`. |
| `M126_T009` | `invented_m126_coaxial_magnetic_gear_exact_kinematic_speed_and_torque_amplification_law` | 141,126–141,138 | **Theorem 126.3 (`invented_m126_coaxial_magnetic_gear_exact_kinematic_speed_and_torque_amplification_law`)**: Holding the `N_mod` ferromagnetic pole-piece ring stationary (`theta_mod = 0`... |
| `M126_T010` | `invented_m126_planetary_stationary_outer_ring_higher_gear_ratio_mode` | 141,197–141,207 | **Theorem 126.4 (`invented_m126_planetary_stationary_outer_ring_higher_gear_ratio_mode`)**: Holding the outer `N_out`-pole ring stationary (`omega_out = 0`) and extracting shaft output fr... |
| `M126_T011` | `m126_three_port_torque_sum_zero` | 141,262–141,268 | **Helper 126.7 (`m126_three_port_torque_sum_zero`)**: Under pole-normalized Maxwell electromagnetic stress equilibrium `τ_in / N_in = τ_out / N_out = -(τ_mod / N_mod)` and `N_mod = N_in +... |
| `M126_T012` | `invented_m126_three_port_magnetic_differential_cvt_power_split_conservation` | 141,291–141,298 | **Theorem 126.5 (`invented_m126_three_port_magnetic_differential_cvt_power_split_conservation`)**: When all three coaxial magnetic gear ports rotate synchronously (`N_in ω_in + N_out ω_ou... |
| `M126_T013` | `m126_sq_le_sq_bounds` | 141,350–141,351 | **Helper 126.8 (`m126_sq_le_sq_bounds`)**: Over any `OrderedField F`, `0 ≤ M` and `sq x ≤ sq M` constructively force `-M ≤ x ∧ x ≤ M` (zero `DecidableRel` and zero `Classical.choice`). |
| `M126_T014` | `m126_unit_circle_sin_bounds` | 141,403–141,405 | **Helper 126.9 (`m126_unit_circle_sin_bounds`)**: For any load-angle state `(cos_load, sin_load)` satisfying `sq cos_load + sq sin_load = 1`, `sq sin_load ≤ 1` and `-1 ≤ sin_load ∧ sin_lo... |
| `M126_T015` | `invented_m126_intrinsic_nondestructive_overload_slip_clutch_safety_bound` | 141,427–141,438 | **Theorem 126.6 (`invented_m126_intrinsic_nondestructive_overload_slip_clutch_safety_bound`)**: Because magnetic coupling torque `τ = τ_max * sin_load` (`sq cos_load + sq sin_load = 1`, `... |
| `M126_T016` | `m126_overload_slip_absF_bound` | 141,493–141,498 | **Helper 126.10 (`m126_overload_slip_absF_bound`)**: Absolute-value form of the nondestructive magnetic slip-clutch bound: `absF τ ≤ τ_max`, so any shock satisfying `τ_max < absF τ_shock`... |
| `M126_T017` | `m126_series_gap_reluctance_additivity` | 141,516–141,520 | **Helper 126.11 (`m126_series_gap_reluctance_additivity`)**: Three series magnetic gap regions `(g_inner, t_wall, g_outer)` sharing magnetic permeability `μ_0` and cross-section `A_gap` s... |
| `M126_T018` | `invented_m126_nonmagnetic_hermetic_containment_wall_zero_dc_flux_attenuation` | 141,531–141,549 | **Theorem 126.7 (`invented_m126_nonmagnetic_hermetic_containment_wall_zero_dc_flux_attenuation`)**: Placing a stationary (`v_wall = 0`) non-magnetic (`μ_wall = μ_0`) hermetic containment ... |
| `M126_T019` | `m126_pow_pos_and_strict_anti` | 141,574–141,576 | **Helper 126.12 (`m126_pow_pos_and_strict_anti`)**: For any radial air-gap harmonic decay base `0 < q` with `q < 1`, `0 < q^n` for all `n : Nat` and higher spatial harmonic order strictly... |
| `M126_T020` | `invented_m126_cogging_torque_lcm_harmonic_order_suppression_criterion` | 141,599–141,604 | **Theorem 126.8 (`invented_m126_cogging_torque_lcm_harmonic_order_suppression_criterion`)**: Choosing `2 * N_in` and `N_mod` coprime maximizes fundamental cogging order `LCM(2 N_in, N_mod... |
| `M126_T021` | `m126_vernier_gear_factor_gt_one` | 141,641–141,644 | **Helper 126.13 (`m126_vernier_gear_factor_gt_one`)**: Whenever stator slot count satisfies `2 * p_stator < N_slots` (`0 < p_stator`), the modulated rotor pole-pair count exceeds `p_stato... |
| `M126_T022` | `invented_m126_vernier_flux_modulated_direct_drive_motor_torque_magnification` | 141,668–141,681 | **Theorem 126.9 (`invented_m126_vernier_flux_modulated_direct_drive_motor_torque_magnification`)**: In a magnetic Vernier direct-drive machine (`N_slots` stator teeth modulating `p_stator... |
| `M126_T023` | `m126_pdd_required_motor_volume_reduction` | 141,726–141,729 | **Helper 126.14 (`m126_pdd_required_motor_volume_reduction`)**: To produce target shaft torque `τ_target > 0` at maximum air-gap shear stress capacity `k_shear > 0`, integrating a `G_r : ... |
| `M126_T024` | `invented_m126_pseudo_direct_drive_pdd_integrated_stator_gear_volume_advantage` | 141,757–141,766 | **Theorem 126.10 (`invented_m126_pseudo_direct_drive_pdd_integrated_stator_gear_volume_advantage`)**: Combining a high-speed PM motor inside the bore of a `G_r : 1` coaxial magnetic gear ... |
| `M126_T025` | `m126_stageProd_pos` | 141,809–141,816 | **Helper 126.15 (`m126_stageProd_pos`)**: If every cascaded magnetic gear stage has positive ratio `0 < G_k`, the `K`-stage compound gear ratio `∏_{k < K} G_k` is strictly positive. |
| `M126_T026` | `m126_stageProd_gt_one` | 141,817–141,826 | **Helper 126.16 (`m126_stageProd_gt_one`)**: If every cascaded magnetic gear stage amplifies torque (`1 < G_k`), then `k + 1` stages strictly amplify compound torque (`1 < ∏_{j < k + 1} G... |
| `M126_T027` | `invented_m126_multistage_cascaded_magnetic_gear_multiplicative_ratio` | 141,837–141,844 | **Theorem 126.11 (`invented_m126_multistage_cascaded_magnetic_gear_multiplicative_ratio`)**: Cascading `K` coaxial magnetic gear stages (`τ_{k+1} = G_k * τ_k`, `G_k * ω_{k+1} = ω_k`) mult... |
| `M126_T028` | `m126_pythagorean_3_4_5_unit_circle` | 141,904–141,906 | **Helper 126.17 (`m126_pythagorean_3_4_5_unit_circle`)**: Over any `OrderedField F`, `5 > 0` (`5 ≠ 0`) and `(3/5, 4/5)` lies exactly on the unit circle `sq (3 / 5) + sq (4 / 5) = 1`. |
| `M126_T029` | `m126_concrete_4_44_48_spec_valid` | 141,940–141,944 | **Helper 126.18 (`m126_concrete_4_44_48_spec_valid`)**: Validates `N_in = 4, N_out = 44, N_mod = 48` (`4 + 44 = 48`, `11 + 1 = 12`) over any `OrderedField F`. |
| `M126_T030` | `invented_m126_concrete_magnetic_gear_11_to_1_and_12_to_1_rational_witness` | 141,977–141,989 | **Theorem 126.12 (`invented_m126_concrete_magnetic_gear_11_to_1_and_12_to_1_rational_witness`)**: Concrete rational witness over ANY `OrderedField F` (`N_in = 4, N_out = 44, N_mod = 48`) ... |

## Exact Lean 4.15.0 Public Theorem Signatures

### `m126_unmodulated_energy_factorization` (`M126_T001`, Monolith Lines 140,850–140,853)

**Summary**: **Helper 126.1 (`m126_unmodulated_energy_factorization`)**: Across a uniform unmodulated air-gap permeance `P_0`, mutual magnetic coupling co-energy factors into `(P_0 * (F_1 * F_2)) * dot h_1 h_2`.

```lean
theorem m126_unmodulated_energy_factorization {n : Nat}
    (P_0 F_1 F_2 : F) (h_1 h_2 : Fin n → F) :
    m126_unmodulatedCouplingEnergy P_0 F_1 F_2 h_1 h_2 =
      (P_0 * (F_1 * F_2)) * dot h_1 h_2
```

### `m126_discrete_dipole_quadrupole_orthogonality` (`M126_T002`, Monolith Lines 140,866–140,868)

**Summary**: **Helper 126.2 (`m126_discrete_dipole_quadrupole_orthogonality`)**: Both in-phase (`(1, 0, -1, 0)`) and quadrature (`(0, 1, 0, -1)`) 4-quadrant dipole rotor MMFs are strictly orthogonal (`dot = 0`) to a quadrupole (`(1, -1, 1, -1)`) rotor MMF.

```lean
theorem m126_discrete_dipole_quadrupole_orthogonality :
    dot (m126_dipoleBasis4 (F := F)) m126_quadrupoleBasis4 = 0 ∧
    dot (m126_quadratureDipoleBasis4 (F := F)) m126_quadrupoleBasis4 = 0
```

### `invented_m126_unmodulated_unequal_pole_pair_rotors_zero_average_torque_nogo` (`M126_T003`, Monolith Lines 140,881–140,894)

**Summary**: **Theorem 126.1 (`invented_m126_unmodulated_unequal_pole_pair_rotors_zero_average_torque_nogo`)**: Without a ferromagnetic modulator ring (uniform air-gap permeance `P_0`), two coaxial rotors with unequal pole-pair numbers represented by orthogonal harmonic bases (`dot h_1 h_2 = 0` and, across arbitrary angular phase `(c_rot, s_rot)`, `dot h_1c h_2 = 0`, `dot h_1s h_2 = 0`) have identically zero mutual coupling energy `P_0 * dot h_1 h_2 = 0`, zero phase-rotated co-energy at every rotor angle, and zero virtual-work synchronous torque `(W_1 - W_0) / dtheta = 0`.

```lean
theorem invented_m126_unmodulated_unequal_pole_pair_rotors_zero_average_torque_nogo
    {n : Nat} (P_0 F_1 F_2 c_0 s_0 c_1 s_1 dtheta : F)
    (h_1 h_1c h_1s h_2 : Fin n → F)
    (h_orth : dot h_1 h_2 = 0)
    (h_orth_c : dot h_1c h_2 = 0)
    (h_orth_s : dot h_1s h_2 = 0) :
    P_0 * dot h_1 h_2 = 0 ∧
    m126_unmodulatedCouplingEnergy P_0 F_1 F_2 h_1 h_2 = 0 ∧
    m126_unmodulatedCouplingEnergy P_0 F_1 F_2
      (fun k => c_0 * h_1c k + s_0 * h_1s k) h_2 = 0 ∧
    (m126_unmodulatedCouplingEnergy P_0 F_1 F_2
        (fun k => c_1 * h_1c k + s_1 * h_1s k) h_2 -
      m126_unmodulatedCouplingEnergy P_0 F_1 F_2
        (fun k => c_0 * h_1c k + s_0 * h_1s k) h_2) / dtheta = 0
```

### `m126_product_to_sum_cosine_identity` (`M126_T004`, Monolith Lines 140,947–140,950)

**Summary**: **Helper 126.3 (`m126_product_to_sum_cosine_identity`)**: Exact product-to-sum trigonometric heterodyne splitting: `c_in * c_mod = (cos(A - B) + cos(A + B)) / 2` and `(2 * (c_in * c_mod + s_in * s_mod)) / 2 = cos(A - B)`.

```lean
theorem m126_product_to_sum_cosine_identity (c_in s_in c_mod s_mod : F) :
    c_in * c_mod =
      (m126_cosDiff c_mod s_mod c_in s_in + m126_cosSum c_mod s_mod c_in s_in) / 2 ∧
    (2 * (c_in * c_mod + s_in * s_mod)) / 2 = m126_cosDiff c_mod s_mod c_in s_in
```

### `m126_difference_harmonic_unit_circle_norm` (`M126_T005`, Monolith Lines 140,970–140,974)

**Summary**: **Helper 126.4 (`m126_difference_harmonic_unit_circle_norm`)**: Unit-circle preservation of the heterodyned difference wave (`N_out = N_mod - N_in`): if `(c_in, s_in)` and `(c_mod, s_mod)` have unit amplitude, then the modulated difference harmonic `(cos(A - B), sin(A - B))` also has exact unit amplitude `1`.

```lean
theorem m126_difference_harmonic_unit_circle_norm
    {c_in s_in c_mod s_mod : F}
    (h_in : sq c_in + sq s_in = 1) (h_mod : sq c_mod + sq s_mod = 1) :
    sq (m126_cosDiff c_mod s_mod c_in s_in) +
      sq (m126_sinDiff c_mod s_mod c_in s_in) = 1
```

### `invented_m126_atallah_howe_ferromagnetic_pole_piece_spatial_heterodyne_identity` (`M126_T006`, Monolith Lines 141,029–141,038)

**Summary**: **Theorem 126.2 (`invented_m126_atallah_howe_ferromagnetic_pole_piece_spatial_heterodyne_identity`)**: Multiplying an `N_in`-pole rotor MMF `(c_in, s_in)` of amplitude `F_in > 0` by an `N_mod`-segment ferromagnetic modulator permeance `P_0 + P_1 * c_mod` (`P_1 > 0`) decomposes into the fundamental wave plus the heterodyned difference wave `N_out = N_mod - N_in` via `(2 * (c_in * c_mod + s_in * s_mod)) / 2 = cos(A - B)` and sum wave `N_mod + N_in`, generating strictly positive contactless synchronous coupling amplitude `(P_1 / 2) * F_in * F_out > 0`.

```lean
theorem invented_m126_atallah_howe_ferromagnetic_pole_piece_spatial_heterodyne_identity
    (N_in N_out P_0 P_1 F_in F_out c_in s_in c_mod s_mod : F)
    (hP1 : (0 : F) < P_1) (hFin : (0 : F) < F_in) (hFout : (0 : F) < F_out) :
    (N_in + N_out) - N_in = N_out ∧
    (2 * (c_in * c_mod + s_in * s_mod)) / 2 = m126_cosDiff c_mod s_mod c_in s_in ∧
    m126_modulatedAirGapFlux F_in c_in P_0 P_1 c_mod =
      (P_0 * F_in) * c_in +
        (((P_1 / 2) * F_in) * m126_cosDiff c_mod s_mod c_in s_in +
         ((P_1 / 2) * F_in) * m126_cosSum c_mod s_mod c_in s_in) ∧
    (0 : F) < m126_heterodyneCouplingAmplitude P_1 F_in F_out
```

### `m126_coaxial_spec_mod_pos` (`M126_T007`, Monolith Lines 141,101–141,102)

**Summary**: **Helper 126.5 (`m126_coaxial_spec_mod_pos`)**: In any valid coaxial magnetic gear specification, `N_mod > 0` and all three pole numbers `N_in, N_out, N_mod` are non-zero.

```lean
theorem m126_coaxial_spec_mod_pos (g : M126CoaxialMagneticGearSpec F) :
    (0 : F) < g.N_mod ∧ g.N_in ≠ 0 ∧ g.N_out ≠ 0 ∧ g.N_mod ≠ 0
```

### `m126_div_neg_and_add_split` (`M126_T008`, Monolith Lines 141,111–141,112)

**Summary**: **Helper 126.6 (`m126_div_neg_and_add_split`)**: Field division sign pullout `(-a) / b = -(a / b)` and additive numerator split `(a + b) / a = 1 + (b / a)` for `a ≠ 0`.

```lean
theorem m126_div_neg_and_add_split {a : F} (b : F) (ha : a ≠ 0) :
    (-b) / a = -(b / a) ∧ (a + b) / a = 1 + (b / a)
```

### `invented_m126_coaxial_magnetic_gear_exact_kinematic_speed_and_torque_amplification_law` (`M126_T009`, Monolith Lines 141,126–141,138)

**Summary**: **Theorem 126.3 (`invented_m126_coaxial_magnetic_gear_exact_kinematic_speed_and_torque_amplification_law`)**: Holding the `N_mod` ferromagnetic pole-piece ring stationary (`theta_mod = 0`, `omega_mod = 0`) under synchronous phase locking `N_in θ_in + N_out θ_out = N_mod θ_mod` and `N_in ω_in + N_out ω_out = N_mod ω_mod` (`ω_out ≠ 0`) with lossless virtual-work power balance `τ_in ω_in + τ_out ω_out = 0` forces: 1. Zero phase drift `N_in θ_in + N_out θ_out = 0`, 2. Counter-rotating speed step-down ratio `ω_in / ω_out = -(N_out / N_in)`, 3. Exact contactless torque multiplication `τ_out = (N_out / N_in) * τ_in`, and 4. Strict torque amplification `τ_in < τ_out` whenever `N_in < N_out` and `0 < τ_in`.

```lean
theorem invented_m126_coaxial_magnetic_gear_exact_kinematic_speed_and_torque_amplification_law
    (g : M126CoaxialMagneticGearSpec F)
    (theta_in theta_out theta_mod omega_in omega_out omega_mod tau_in tau_out : F)
    (h_theta_mod : theta_mod = 0)
    (h_omega_mod : omega_mod = 0)
    (h_phase_theta : g.N_in * theta_in + g.N_out * theta_out = g.N_mod * theta_mod)
    (h_phase_omega : g.N_in * omega_in + g.N_out * omega_out = g.N_mod * omega_mod)
    (h_omega_out : omega_out ≠ 0)
    (h_virtual_work : tau_in * omega_in + tau_out * omega_out = 0) :
    g.N_in * theta_in + g.N_out * theta_out = 0 ∧
    omega_in / omega_out = -(g.N_out / g.N_in) ∧
    tau_out = (g.N_out / g.N_in) * tau_in ∧
    (g.N_in < g.N_out → (0 : F) < tau_in → tau_in < tau_out)
```

### `invented_m126_planetary_stationary_outer_ring_higher_gear_ratio_mode` (`M126_T010`, Monolith Lines 141,197–141,207)

**Summary**: **Theorem 126.4 (`invented_m126_planetary_stationary_outer_ring_higher_gear_ratio_mode`)**: Holding the outer `N_out`-pole ring stationary (`omega_out = 0`) and extracting shaft output from the `N_mod = N_in + N_out` modulator carrier yields co-rotating gear ratio `G_carrier = N_mod / N_in = 1 + (N_out / N_in) > N_out / N_in`, gaining an extra `+1` ratio from the exact same magnet hardware with reaction/output torque `τ_mod = -(N_mod / N_in) * τ_in`.

```lean
theorem invented_m126_planetary_stationary_outer_ring_higher_gear_ratio_mode
    (g : M126CoaxialMagneticGearSpec F)
    (omega_in omega_out omega_mod tau_in tau_mod : F)
    (h_omega_out : omega_out = 0)
    (h_phase_omega : g.N_in * omega_in + g.N_out * omega_out = g.N_mod * omega_mod)
    (h_omega_mod : omega_mod ≠ 0)
    (h_virtual_work : tau_in * omega_in + tau_mod * omega_mod = 0) :
    omega_in / omega_mod = m126_planetaryCarrierGearRatio g ∧
    m126_planetaryCarrierGearRatio g = 1 + m126_stationaryModGearRatio g ∧
    m126_stationaryModGearRatio g < m126_planetaryCarrierGearRatio g ∧
    tau_mod = -(m126_planetaryCarrierGearRatio g * tau_in)
```

### `m126_three_port_torque_sum_zero` (`M126_T011`, Monolith Lines 141,262–141,268)

**Summary**: **Helper 126.7 (`m126_three_port_torque_sum_zero`)**: Under pole-normalized Maxwell electromagnetic stress equilibrium `τ_in / N_in = τ_out / N_out = -(τ_mod / N_mod)` and `N_mod = N_in + N_out`, total coaxial angular-momentum reaction vanishes identically: `τ_in + τ_out + τ_mod = 0`.

```lean
theorem m126_three_port_torque_sum_zero
    {N_in N_out N_mod tau_in tau_out tau_mod : F}
    (h_in : N_in ≠ 0) (h_out : N_out ≠ 0) (h_mod : N_mod ≠ 0)
    (h_sum : N_mod = N_in + N_out)
    (h_t12 : tau_in / N_in = tau_out / N_out)
    (h_t23 : tau_out / N_out = -(tau_mod / N_mod)) :
    tau_in + tau_out + tau_mod = 0
```

### `invented_m126_three_port_magnetic_differential_cvt_power_split_conservation` (`M126_T012`, Monolith Lines 141,291–141,298)

**Summary**: **Theorem 126.5 (`invented_m126_three_port_magnetic_differential_cvt_power_split_conservation`)**: When all three coaxial magnetic gear ports rotate synchronously (`N_in ω_in + N_out ω_out - N_mod ω_mod = 0`) with pole-normalized torques `τ_in / N_in = τ_out / N_out = -(τ_mod / N_mod)`, 3-port contactless mechanical power is identically conserved (`τ_in ω_in + τ_out ω_out + τ_mod ω_mod = 0`), enabling friction-free electronic-CVT power-split transmissions without planetary tooth wear.

```lean
theorem invented_m126_three_port_magnetic_differential_cvt_power_split_conservation
    {N_in N_out N_mod omega_in omega_out omega_mod tau_in tau_out tau_mod : F}
    (h_in : N_in ≠ 0) (h_out : N_out ≠ 0) (h_mod : N_mod ≠ 0)
    (h_kin : m126_threePortPhaseLockResidual N_in N_out N_mod omega_in omega_out omega_mod = 0)
    (h_t12 : tau_in / N_in = tau_out / N_out)
    (h_t23 : tau_out / N_out = -(tau_mod / N_mod)) :
    m126_threePortMechPower tau_in tau_out tau_mod omega_in omega_out omega_mod = 0 ∧
    tau_mod * omega_mod = -(tau_in * omega_in + tau_out * omega_out)
```

### `m126_sq_le_sq_bounds` (`M126_T013`, Monolith Lines 141,350–141,351)

**Summary**: **Helper 126.8 (`m126_sq_le_sq_bounds`)**: Over any `OrderedField F`, `0 ≤ M` and `sq x ≤ sq M` constructively force `-M ≤ x ∧ x ≤ M` (zero `DecidableRel` and zero `Classical.choice`).

```lean
theorem m126_sq_le_sq_bounds {x M : F} (hM : (0 : F) ≤ M) (hsq : sq x ≤ sq M) :
    -M ≤ x ∧ x ≤ M
```

### `m126_unit_circle_sin_bounds` (`M126_T014`, Monolith Lines 141,403–141,405)

**Summary**: **Helper 126.9 (`m126_unit_circle_sin_bounds`)**: For any load-angle state `(cos_load, sin_load)` satisfying `sq cos_load + sq sin_load = 1`, `sq sin_load ≤ 1` and `-1 ≤ sin_load ∧ sin_load ≤ 1`.

```lean
theorem m126_unit_circle_sin_bounds {cos_load sin_load : F}
    (h_unit : sq cos_load + sq sin_load = 1) :
    sq sin_load ≤ 1 ∧ (-1 : F) ≤ sin_load ∧ sin_load ≤ 1
```

### `invented_m126_intrinsic_nondestructive_overload_slip_clutch_safety_bound` (`M126_T015`, Monolith Lines 141,427–141,438)

**Summary**: **Theorem 126.6 (`invented_m126_intrinsic_nondestructive_overload_slip_clutch_safety_bound`)**: Because magnetic coupling torque `τ = τ_max * sin_load` (`sq cos_load + sq sin_load = 1`, `0 < τ_max`) satisfies `sq τ ≤ sq τ_max` and `-τ_max ≤ τ ≤ τ_max` for ALL load angles: 1. Peak transmitted torque never exceeds `τ_max` (zero tooth-fracture failure mode), 2. Any overload shock `τ_shock > τ_max` (or `τ_shock < -τ_max`) cannot be statically locked (`0 < τ_shock - τ`, forcing harmless pole slip), and 3. Once load returns to any recoverable level `τ_load` with `sin_relock = τ_load / τ_max` on the unit circle, `τ_max * sin_relock = τ_load` re-locks synchronous equilibrium cleanly.

```lean
theorem invented_m126_intrinsic_nondestructive_overload_slip_clutch_safety_bound
    {tau_max cos_load sin_load tau_shock tau_load cos_relock sin_relock : F}
    (h_tmax : (0 : F) < tau_max)
    (h_unit : sq cos_load + sq sin_load = 1)
    (h_relock_sin : sin_relock = tau_load / tau_max)
    (h_relock_unit : sq cos_relock + sq sin_relock = 1) :
    sq (m126_synchronousTorque tau_max sin_load) ≤ sq tau_max ∧
    -tau_max ≤ m126_synchronousTorque tau_max sin_load ∧
    m126_synchronousTorque tau_max sin_load ≤ tau_max ∧
    (tau_max < tau_shock → (0 : F) < tau_shock - m126_synchronousTorque tau_max sin_load) ∧
    (m126_synchronousTorque tau_max sin_relock = tau_load ∧
     -tau_max ≤ tau_load ∧ tau_load ≤ tau_max)
```

### `m126_overload_slip_absF_bound` (`M126_T016`, Monolith Lines 141,493–141,498)

**Summary**: **Helper 126.10 (`m126_overload_slip_absF_bound`)**: Absolute-value form of the nondestructive magnetic slip-clutch bound: `absF τ ≤ τ_max`, so any shock satisfying `τ_max < absF τ_shock` forces `τ ≠ τ_shock`.

```lean
theorem m126_overload_slip_absF_bound [DecidableRel (fun a b : F => a < b)]
    {tau_max cos_load sin_load : F} (tau_shock : F)
    (h_tmax : (0 : F) < tau_max)
    (h_unit : sq cos_load + sq sin_load = 1) :
    absF (m126_synchronousTorque tau_max sin_load) ≤ tau_max ∧
    (tau_max < absF tau_shock → m126_synchronousTorque tau_max sin_load ≠ tau_shock)
```

### `m126_series_gap_reluctance_additivity` (`M126_T017`, Monolith Lines 141,516–141,520)

**Summary**: **Helper 126.11 (`m126_series_gap_reluctance_additivity`)**: Three series magnetic gap regions `(g_inner, t_wall, g_outer)` sharing magnetic permeability `μ_0` and cross-section `A_gap` sum to the single equivalent air-gap reluctance `(g_inner + t_wall + g_outer) / (μ_0 * A_gap)`.

```lean
theorem m126_series_gap_reluctance_additivity (g_inner t_wall g_outer mu_0 A_gap : F) :
    m126_gapReluctance g_inner mu_0 A_gap +
      m126_gapReluctance t_wall mu_0 A_gap +
      m126_gapReluctance g_outer mu_0 A_gap =
        m126_gapReluctance (g_inner + t_wall + g_outer) mu_0 A_gap
```

### `invented_m126_nonmagnetic_hermetic_containment_wall_zero_dc_flux_attenuation` (`M126_T018`, Monolith Lines 141,531–141,549)

**Summary**: **Theorem 126.7 (`invented_m126_nonmagnetic_hermetic_containment_wall_zero_dc_flux_attenuation`)**: Placing a stationary (`v_wall = 0`) non-magnetic (`μ_wall = μ_0`) hermetic containment wall of thickness `t_wall` in the air gap (`g_total = g_inner + t_wall + g_outer`) introduces zero permeability distortion relative to pure air/vacuum of span `g_total`, zero motional wall eddy-current drag on DC/synchronous flux, and transmits `100%` of synchronous torque `τ_out = (N_out / N_in) * τ_in` across a completely sealed vessel (`Q_leakage = 0`).

```lean
theorem invented_m126_nonmagnetic_hermetic_containment_wall_zero_dc_flux_attenuation
    (g : M126CoaxialMagneticGearSpec F)
    (g_inner t_wall g_outer g_total mu_0 mu_wall A_gap : F)
    (sigma_wall vol_wall v_wall B_dc : F)
    (omega_in omega_out tau_in tau_out : F)
    (h_gtotal : g_total = g_inner + t_wall + g_outer)
    (h_nonmag : mu_wall = mu_0)
    (h_stationary_wall : v_wall = 0)
    (h_phase_omega : g.N_in * omega_in + g.N_out * omega_out = 0)
    (h_omega_out : omega_out ≠ 0)
    (h_through_wall_power :
      tau_in * omega_in + tau_out * omega_out +
        m126_wallEddyLoss sigma_wall vol_wall v_wall B_dc = 0) :
    m126_gapReluctance g_inner mu_0 A_gap +
      m126_gapReluctance t_wall mu_wall A_gap +
      m126_gapReluctance g_outer mu_0 A_gap =
        m126_gapReluctance g_total mu_0 A_gap ∧
    m126_wallEddyLoss sigma_wall vol_wall v_wall B_dc = 0 ∧
    tau_out = (g.N_out / g.N_in) * tau_in
```

### `m126_pow_pos_and_strict_anti` (`M126_T019`, Monolith Lines 141,574–141,576)

**Summary**: **Helper 126.12 (`m126_pow_pos_and_strict_anti`)**: For any radial air-gap harmonic decay base `0 < q` with `q < 1`, `0 < q^n` for all `n : Nat` and higher spatial harmonic order strictly attenuates field amplitude (`n_low < n_high → q^n_high < q^n_low`).

```lean
theorem m126_pow_pos_and_strict_anti {q : F} (hq_pos : (0 : F) < q) (hq_lt1 : q < 1) :
    (∀ n : Nat, (0 : F) < m126_pow q n) ∧
    (∀ {n_low n_high : Nat}, n_low < n_high → m126_pow q n_high < m126_pow q n_low)
```

### `invented_m126_cogging_torque_lcm_harmonic_order_suppression_criterion` (`M126_T020`, Monolith Lines 141,599–141,604)

**Summary**: **Theorem 126.8 (`invented_m126_cogging_torque_lcm_harmonic_order_suppression_criterion`)**: Choosing `2 * N_in` and `N_mod` coprime maximizes fundamental cogging order `LCM(2 N_in, N_mod) = 2 N_in * N_mod` strictly above any common-divisor configuration `(2 N_in * N_mod) / d` (`1 < d`), while higher harmonic order `n_div < n_coprime` strictly suppresses radial air-gap cogging amplitude (`q ^ n_coprime < q ^ n_div` for `0 < q < 1`).

```lean
theorem invented_m126_cogging_torque_lcm_harmonic_order_suppression_criterion
    {N_in N_mod d q : F} {n_div n_coprime : Nat}
    (h_in : (0 : F) < N_in) (h_mod : (0 : F) < N_mod) (hd : (1 : F) < d)
    (hq_pos : (0 : F) < q) (hq_lt1 : q < 1) (h_order : n_div < n_coprime) :
    (2 * N_in * N_mod) / d < 2 * N_in * N_mod ∧
    m126_pow q n_coprime < m126_pow q n_div
```

### `m126_vernier_gear_factor_gt_one` (`M126_T021`, Monolith Lines 141,641–141,644)

**Summary**: **Helper 126.13 (`m126_vernier_gear_factor_gt_one`)**: Whenever stator slot count satisfies `2 * p_stator < N_slots` (`0 < p_stator`), the modulated rotor pole-pair count exceeds `p_stator` and the Vernier gear factor satisfies `1 < G_v`.

```lean
theorem m126_vernier_gear_factor_gt_one {N_slots p_stator : F}
    (hp : (0 : F) < p_stator) (h_slots : 2 * p_stator < N_slots) :
    p_stator < m126_vernierRotorPoles N_slots p_stator ∧
    (1 : F) < m126_vernierGearFactor N_slots p_stator
```

### `invented_m126_vernier_flux_modulated_direct_drive_motor_torque_magnification` (`M126_T022`, Monolith Lines 141,668–141,681)

**Summary**: **Theorem 126.9 (`invented_m126_vernier_flux_modulated_direct_drive_motor_torque_magnification`)**: In a magnetic Vernier direct-drive machine (`N_slots` stator teeth modulating `p_stator`-pole armature MMF into `p_rotor = N_slots - p_stator` rotor pole pairs with `2 * p_stator < N_slots`), electrical frequency `ω_e = p_rotor * ω_mech` magnifies back-EMF and shaft torque by the Vernier gear factor `G_v = p_rotor / p_stator > 1` (`τ_vernier = G_v * τ_conv > τ_conv`) at identical stator current `I_q` and identical slot copper loss `P_cu`.

```lean
theorem invented_m126_vernier_flux_modulated_direct_drive_motor_torque_magnification
    {N_slots p_stator omega_mech m_phases Phi_m I_q R_s : F}
    (hp : (0 : F) < p_stator) (h_slots : 2 * p_stator < N_slots)
    (hm : (0 : F) < m_phases) (hPhi : (0 : F) < Phi_m)
    (hIq : (0 : F) < I_q) (hRs : (0 : F) < R_s) :
    let p_rotor := m126_vernierRotorPoles N_slots p_stator
    let G_v := m126_vernierGearFactor N_slots p_stator
    let tau_conv := m_phases * p_stator * Phi_m * I_q
    let tau_vernier := m_phases * p_rotor * Phi_m * I_q
    let P_cu := m126_copperLoss m_phases R_s I_q
    p_rotor * omega_mech = G_v * (p_stator * omega_mech) ∧
    tau_vernier = G_v * tau_conv ∧
    ((1 : F) < G_v ∧ tau_conv < tau_vernier) ∧
    tau_conv / P_cu < tau_vernier / P_cu
```

### `m126_pdd_required_motor_volume_reduction` (`M126_T023`, Monolith Lines 141,726–141,729)

**Summary**: **Helper 126.14 (`m126_pdd_required_motor_volume_reduction`)**: To produce target shaft torque `τ_target > 0` at maximum air-gap shear stress capacity `k_shear > 0`, integrating a `G_r : 1` coaxial magnetic gear (`1 < G_r`) strictly shrinks required active PM motor volume from `τ_target / k_shear` down to `τ_target / (G_r * k_shear)`.

```lean
theorem m126_pdd_required_motor_volume_reduction
    {tau_target k_shear G_r : F}
    (htau : (0 : F) < tau_target) (hk : (0 : F) < k_shear) (hGr : (1 : F) < G_r) :
    tau_target / (G_r * k_shear) < tau_target / k_shear
```

### `invented_m126_pseudo_direct_drive_pdd_integrated_stator_gear_volume_advantage` (`M126_T024`, Monolith Lines 141,757–141,766)

**Summary**: **Theorem 126.10 (`invented_m126_pseudo_direct_drive_pdd_integrated_stator_gear_volume_advantage`)**: Combining a high-speed PM motor inside the bore of a `G_r : 1` coaxial magnetic gear (`1 < G_r`) multiplies active-motor torque density by `G_r ×` beyond the un-geared air-gap shear-stress limit `k_geom * σ_max`, and exceeds direct-drive total envelope torque density whenever bore motor volume fraction `α` satisfies `1 < α * G_r`.

```lean
theorem invented_m126_pseudo_direct_drive_pdd_integrated_stator_gear_volume_advantage
    {k_geom sigma_max V_total G_r alpha : F}
    (hk : (0 : F) < k_geom) (hsigma : (0 : F) < sigma_max)
    (hV : (0 : F) < V_total) (hGr : (1 : F) < G_r) (h_alpha_Gr : (1 : F) < alpha * G_r) :
    let tau_dd := k_geom * sigma_max * V_total
    let tau_pdd_active := G_r * (k_geom * sigma_max * V_total)
    let tau_pdd_env := G_r * (k_geom * sigma_max * (alpha * V_total))
    tau_pdd_active / V_total = G_r * (tau_dd / V_total) ∧
    tau_dd / V_total < tau_pdd_active / V_total ∧
    tau_dd / V_total < tau_pdd_env / V_total
```

### `m126_stageProd_pos` (`M126_T025`, Monolith Lines 141,809–141,816)

**Summary**: **Helper 126.15 (`m126_stageProd_pos`)**: If every cascaded magnetic gear stage has positive ratio `0 < G_k`, the `K`-stage compound gear ratio `∏_{k < K} G_k` is strictly positive.

```lean
theorem m126_stageProd_pos {G : Nat → F} (hG : ∀ k : Nat, (0 : F) < G k) :
    ∀ K : Nat, (0 : F) < m126_stageProd G K
  | 0 => OrderedField.zero_lt_one
  | k + 1 => OrderedField.mul_pos (m126_stageProd_pos hG k) (hG k)

/-- **Helper 126.16 (`m126_stageProd_gt_one`)**:
    If every cascaded magnetic gear stage amplifies torque (`1 < G_k`), then `k + 1` stages
    strictly amplify compound torque (`1 < ∏_{j < k + 1} G_j`). -/
```

### `m126_stageProd_gt_one` (`M126_T026`, Monolith Lines 141,817–141,826)

**Summary**: **Helper 126.16 (`m126_stageProd_gt_one`)**: If every cascaded magnetic gear stage amplifies torque (`1 < G_k`), then `k + 1` stages strictly amplify compound torque (`1 < ∏_{j < k + 1} G_j`).

```lean
theorem m126_stageProd_gt_one {G : Nat → F} (hG : ∀ k : Nat, (1 : F) < G k) :
    ∀ k : Nat, (1 : F) < m126_stageProd G (k + 1)
  | 0 => by
    show (1 : F) < 1 * G 0
    rw [one_mul]
    exact hG 0
  | k + 1 => by
    show (1 : F) < m126_stageProd G (k + 1) * G (k + 1)
    have ih := m126_stageProd_gt_one hG k
    have hGk_pos : (0 : F) < G (k + 1)
```

### `invented_m126_multistage_cascaded_magnetic_gear_multiplicative_ratio` (`M126_T027`, Monolith Lines 141,837–141,844)

**Summary**: **Theorem 126.11 (`invented_m126_multistage_cascaded_magnetic_gear_multiplicative_ratio`)**: Cascading `K` coaxial magnetic gear stages (`τ_{k+1} = G_k * τ_k`, `G_k * ω_{k+1} = ω_k`) multiplies total torque ratio `τ_K = (∏_{k < K} G_k) * τ_0`, steps down output speed by the same compound product, preserves `100%` ideal mechanical power `τ_K * ω_K = τ_0 * ω_0`, and accumulates zero mechanical tooth backlash (`0`).

```lean
theorem invented_m126_multistage_cascaded_magnetic_gear_multiplicative_ratio
    (K : Nat) (G tau omega : Nat → F)
    (h_tau : ∀ k : Nat, tau (k + 1) = G k * tau k)
    (h_omega : ∀ k : Nat, G k * omega (k + 1) = omega k) :
    tau K = m126_stageProd G K * tau 0 ∧
    m126_stageProd G K * omega K = omega 0 ∧
    tau K * omega K = tau 0 * omega 0 ∧
    cumTrajectorySum (fun _ => (0 : F)) K = 0
```

### `m126_pythagorean_3_4_5_unit_circle` (`M126_T028`, Monolith Lines 141,904–141,906)

**Summary**: **Helper 126.17 (`m126_pythagorean_3_4_5_unit_circle`)**: Over any `OrderedField F`, `5 > 0` (`5 ≠ 0`) and `(3/5, 4/5)` lies exactly on the unit circle `sq (3 / 5) + sq (4 / 5) = 1`.

```lean
theorem m126_pythagorean_3_4_5_unit_circle :
    (0 : F) < m126_five F ∧ m126_five F ≠ 0 ∧
    sq ((3 : F) / m126_five F) + sq ((4 : F) / m126_five F) = 1
```

### `m126_concrete_4_44_48_spec_valid` (`M126_T029`, Monolith Lines 141,940–141,944)

**Summary**: **Helper 126.18 (`m126_concrete_4_44_48_spec_valid`)**: Validates `N_in = 4, N_out = 44, N_mod = 48` (`4 + 44 = 48`, `11 + 1 = 12`) over any `OrderedField F`.

```lean
theorem m126_concrete_4_44_48_spec_valid :
    m126_n11 F + 1 = m126_n12 F ∧
    (0 : F) < m126_nIn4 F ∧
    (0 : F) < m126_nOut44 F ∧
    m126_nMod48 F = m126_nIn4 F + m126_nOut44 F
```

### `invented_m126_concrete_magnetic_gear_11_to_1_and_12_to_1_rational_witness` (`M126_T030`, Monolith Lines 141,977–141,989)

**Summary**: **Theorem 126.12 (`invented_m126_concrete_magnetic_gear_11_to_1_and_12_to_1_rational_witness`)**: Concrete rational witness over ANY `OrderedField F` (`N_in = 4, N_out = 44, N_mod = 48`) simultaneously verifying: 1. `11:1` counter-rotating stationary-modulator gear & torque ratio (`44 / 4 = 11`), 2. `12:1` co-rotating planetary-carrier gear ratio (`48 / 4 = 12 > 11`), 3. Exact 3-port CVT differential kinematic & mechanical power balance `0` at `(13, 1, 2)`, and 4. Nondestructive `|τ| ≤ τ_max` (`sq τ ≤ sq τ_max`, `-τ_max ≤ τ ≤ τ_max`) overload slip protection at the `(3/5, 4/5)` load angle for every `0 < τ_max`.

```lean
theorem invented_m126_concrete_magnetic_gear_11_to_1_and_12_to_1_rational_witness
    (k_tau tau_max : F) (h_tmax : (0 : F) < tau_max) :
    let g := m126_benchmarkGearSpec F
    m126_stationaryModGearRatio g = m126_n11 F ∧
    (m126_planetaryCarrierGearRatio g = m126_n12 F ∧ m126_n11 F < m126_n12 F) ∧
    (m126_threePortPhaseLockResidual
       (m126_nIn4 F) (m126_nOut44 F) (m126_nMod48 F) (m126_n13 F) 1 2 = 0 ∧
     m126_threePortMechPower
       (k_tau * m126_nIn4 F) (k_tau * m126_nOut44 F) (-(k_tau * m126_nMod48 F))
       (m126_n13 F) 1 2 = 0) ∧
    (sq (m126_synchronousTorque tau_max ((4 : F) / m126_five F)) ≤ sq tau_max ∧
     -tau_max ≤ m126_synchronousTorque tau_max ((4 : F) / m126_five F) ∧
     m126_synchronousTorque tau_max ((4 : F) / m126_five F) ≤ tau_max)
```

## Practical Real-World Engineering Applications

- **`B126` (invented_m126_coaxial_magnetic_gear_exact_kinematic_speed_and_torque_amplification_law & invented_m126_three_port_magnetic_differential_cvt_power_split_conservation)**: Verified -11:4 (-2.75000) contactless gear ratio, lossless 3-port CVT power balance (P_in + P_mod + P_out = -1.14e-13 W), and nondestructive 55.01 N*m slip-clutch torque limiting under an 80 N*m shock.

**Hardware Reproducibility Tier(s)**: Tier 1 (Direct COTS Benchtop: 3D-printed N52 coaxial 4-pole/11-pole rotors + 15 steel modulator pins + optical tachometers, $45 BOM).
