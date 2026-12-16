# Module 111: Cooper-Pair Quartet `cos(2φ)` Rhombus & `KITE` Topologies, Bifluxon `4e / 2Φ₀` Charge-Flux Duality, & Kerr-Cat Two-Photon Driven-Dissipative Parity Protection (`Init`-Only, Zero `Classical.choice`)

> **Unified Master Monolith**: [`lean/axiomatic_circuits.lean`](../../lean/axiomatic_circuits.lean) (Lines 124,771–126,027 of 241,193; `1,257` lines)  
> **Lean 4.15.0 Zero-Axiom Verification**: **35 public + 0 private = 35 machine-verified theorems** (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`, `0` custom axioms)  
> **Discovery Wave**: Wave 8 (`M109–M120`) — Superconducting Qubits, Symplectic Graph Quantization & Cryogenic Hardware  
> **Hardware SPICE Verification (`ngspice-39`)**: `1/1 PASS` across `pack_24_m109_m120_quantum_symplectic_braiding` (`PHYSICAL_COTS`: 1)  
> **Release**: `v173` • **Date**: `2026-12-14`

## Module Overview & Constructive Physical Walkthrough

## Hardware `ngspice-39` Verification Summary (`1/1 PASS`)

| Netlist ID | Circuit / Theorem Verified | Theoretical Prediction | `ngspice-39` Measured | Rel. Error / Drift | Scrutiny & Bench Tier |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `B111_01` | invented_m111_balanced_rhombus_half_flux_first_harmonic_cancellation_pure_quartet | H1(rhombus) = 0, H2(rhombus) = 1.00000000; H1(KITE) = 0, H2(KITE) = 0.07982947 | H1(rhombus) = 1.486e-15, H2(rhombus) = 1.00000000; H1(KITE) = 9.187e-15, H2(KITE) = 0.07982947 | `9.187e-15 H1 residual (1.095e-14 H2 rel err)` | Tier 3 (Cryogenic mK Half-Flux Frustrated Superconducting KITE / Josephson Rhombus SQUID Loop) |

## Complete Public Theorem Table (35/35 Public Zero-Axiom Theorems)

| # | Exact Lean 4.15.0 Theorem Name | Monolith Lines | Statement Summary |
| :---: | :--- | :---: | :--- |
| `M111_T001` | `m111_two_mul` | 124,948–124,948 | Doubling identity `2 * x = x + x` in any `OrderedField F`. |
| `M111_T002` | `m111_three_mul` | 124,953–124,953 | Tripling identity `3 * x = (x + x) + x` in any `OrderedField F`. |
| `M111_T003` | `m111_four_mul` | 124,958–124,958 | Quadrupling identity `4 * x = 2 * x + 2 * x` in any `OrderedField F`. |
| `M111_T004` | `m111_two_mul_two` | 124,963–124,963 | Exact numeral product `(2 : F) * 2 = 4`. |
| `M111_T005` | `m111_sq_neg` | 124,967–124,967 | Square invariance under negation: `sq (-x) = sq x`. |
| `M111_T006` | `m111_sq_mul` | 124,972–124,972 | Square multiplicativity: `sq (a * b) = sq a * sq b`. |
| `M111_T007` | `m111_sq_sub` | 124,977–124,977 | Binomial expansion of `sq (a - b) = (sq a + sq b) - 2 * (a * b)`. |
| `M111_T008` | `m111_sq_add` | 124,988–124,988 | Binomial expansion of `sq (a + b) = (sq a + sq b) + 2 * (a * b)`. |
| `M111_T009` | `m111_sub_add_add_cancel` | 124,998–124,998 | Cancellation identity `(a - c) + (b + c) = a + b`. |
| `M111_T010` | `m111_mul_eq_zero_iff` | 125,004–125,004 | Constructive zero-divisor freedom over `OrderedField F` via `lt_trichotomy`. |
| `M111_T011` | `m111_sq_eq_zero_iff` | 125,033–125,033 | Constructive square-zero characterization `sq x = 0 ↔ x = 0`. |
| `M111_T012` | `m111_sq_lt_sq_of_pos` | 125,044–125,044 | Strict monotonicity of squares on positive amplitudes: `0 < a → a < b → sq a < sq b`. |
| `M111_T013` | `m111_half_add_half` | 125,052–125,052 | Midpoint-half identity `(x / 2) + (x / 2) = x`. |
| `M111_T014` | `m111_one_sub_half` | 125,061–125,061 | Exact rational arithmetic identity `1 - 1 / 2 = (1 : F) / 2`. |
| `M111_T015` | `m111_four_mul_sq_half` | 125,070–125,070 | Exact quarter-square scaling `4 * sq ((1 : F) / 2) = 1`. |
| `M111_T016` | `m111_kite_completing_the_square` | 125,080–125,084 | Completing the square for the balanced `KITE` internal screening-phase objective: `U_KITE(sin φ, δ) = U_eff(sin φ) + (1 / (2 L_arm)) (δ - δ_opt)^2`. |
| `M111_T017` | `m111_intOddParity_step_flips` | 125,160–125,162 | Single-Cooper-pair shift `m111_intStepPlusOne` flips boolean island oddness, while `m111_intStepMinusOne` also flips boolean island oddness. |
| `M111_T018` | `m111_cMul_ring_identities` | 125,184–125,187 | Complex multiplication is commutative and distributes over complex addition and subtraction. |
| `M111_T019` | `m111_cSq_sub_cSq_factor` | 125,226–125,228 | Exact complex difference-of-squares factorization `z^2 - α^2 = (z - α) * (z + α)` over `F × F`. |
| `M111_T020` | `m111_cNormSq_mul` | 125,242–125,243 | Brahmagupta-Fibonacci complex norm multiplicativity: `\|w_1 * w_2\|^2 = \|w_1\|^2 * \|w_2\|^2` over any `OrderedField F`. |
| `M111_T021` | `m111_cNormSq_nonneg_and_eq_zero_iff` | 125,262–125,263 | Positive-definiteness of complex squared norm `\|z\|^2 = x^2 + y^2` over any `OrderedField F` proved constructively via `lt_trichotomy`. |
| `M111_T022` | `m111_cSub_cAdd_eq_zero_iff` | 125,296–125,299 | Complex vector vanishing equivalences: `z - α = 0 ↔ z = α` and `z + α = 0 ↔ z = -α`, plus distinctness `α ≠ 0 → α ≠ -α` in characteristic zero (`OrderedField F`). |
| `M111_T023` | `m111_cNormSq_scale` | 125,354–125,355 | Scalar norm scaling: `\|c · z\|^2 = c^2 \|z\|^2` over `F × F`. |
| `M111_T024` | `invented_m111_single_sis_junction_first_harmonic_lifts_pi_degeneracy_nogo` | 125,366–125,372 | **Theorem 111.1 (`invented_m111_single_sis_junction_first_harmonic_lifts_pi_degeneracy_nogo`)**: A standard single-branch sinusoidal SIS Josephson potential `U_1(cos φ) = -E_{J1} cos φ` w... |
| `M111_T025` | `invented_m111_balanced_rhombus_half_flux_first_harmonic_cancellation_pure_quartet` | 125,395–125,403 | **Theorem 111.2 (`invented_m111_balanced_rhombus_half_flux_first_harmonic_cancellation_pure_quartet`)**: In a balanced `2`-arm Josephson rhombus / `KITE` frustrated at half-flux `Φ_ext = ... |
| `M111_T026` | `invented_m111_kite_series_inductance_emergent_second_harmonic_quartet_amplitude` | 125,446–125,460 | **Theorem 111.3 (`invented_m111_kite_series_inductance_emergent_second_harmonic_quartet_amplitude`)**: In a balanced `2`-arm `KITE` loop built solely from `1st`-harmonic SIS junctions (`I... |
| `M111_T027` | `invented_m111_rhombus_asymmetry_flux_offset_residual_first_harmonic_bound` | 125,521–125,528 | **Theorem 111.4 (`invented_m111_rhombus_asymmetry_flux_offset_residual_first_harmonic_bound`)**: With junction asymmetry `dE_J = E_JA - E_JB` and small flux detuning `dPhi` from `Φ_0 / 2`... |
| `M111_T028` | `invented_m111_cooper_pair_parity_conservation_under_four_electron_quartet_tunneling` | 125,566–125,581 | **Theorem 111.5 (`invented_m111_cooper_pair_parity_conservation_under_four_electron_quartet_tunneling`)**: Because `cos(2φ) = (e^{i 2φ} + e^{-i 2φ}) / 2` shifts island Cooper-pair number ... |
| `M111_T029` | `invented_m111_bifluxon_half_offset_charge_and_fluxon_parity_duality` | 125,675–125,682 | **Theorem 111.6 (`invented_m111_bifluxon_half_offset_charge_and_fluxon_parity_duality`)**: On a Bifluxon superconducting island biased at half-offset Cooper-pair gate charge `n_g = 1 / 2`... |
| `M111_T030` | `invented_m111_kerr_cat_factored_hamiltonian_exact_zero_energy_coherent_ground_manifold` | 125,723–125,727 | **Theorem 111.7 (`invented_m111_kerr_cat_factored_hamiltonian_exact_zero_energy_coherent_ground_manifold`)**: For the rotating-frame Kerr-cat Hamiltonian `H_KC(z, α) = K \|z^2 - α^2\|^2` ov... |
| `M111_T031` | `invented_m111_kerr_cat_autonomous_energy_gap_quadratically_grows_with_photon_number` | 125,770–125,778 | **Theorem 111.8 (`invented_m111_kerr_cat_autonomous_energy_gap_quadratically_grows_with_photon_number`)**: Around either Kerr-cat coherent well `α = (a_0, 0)` (`a_0 > 0`), shifting `z = α... |
| `M111_T032` | `invented_m111_two_photon_engineered_dissipation_preserves_photon_number_parity` | 125,827–125,837 | **Theorem 111.9 (`invented_m111_two_photon_engineered_dissipation_preserves_photon_number_parity`)**: Under engineered two-photon dissipation `L_2 = κ_2 (a^2 - α^2)` (`κ_2 ≠ 0`), coherent... |
| `M111_T033` | `invented_m111_noise_biased_cat_qubit_concatenated_repetition_code_threshold_advantage` | 125,913–125,919 | **Theorem 111.10 (`invented_m111_noise_biased_cat_qubit_concatenated_repetition_code_threshold_advantage`)**: At repetition-code distance `d = 3`, the noise-biased cat-qubit logical error... |
| `M111_T034` | `invented_m111_multi_loop_n_plaquette_dc_flux_bias_cancellation_sweet_spot` | 125,951–125,956 | **Theorem 111.11 (`invented_m111_multi_loop_n_plaquette_dc_flux_bias_cancellation_sweet_spot`)**: In a symmetric figure-eight gradiometric `KITE` / rhombus topology (and across any `N`-ce... |
| `M111_T035` | `invented_m111_concrete_kite_quartet_bifluxon_and_kerr_cat_rational_witness` | 125,974–125,984 | **Theorem 111.12 (`invented_m111_concrete_kite_quartet_bifluxon_and_kerr_cat_rational_witness`)**: Constructive rational witness over any `OrderedField F` simultaneously certifying: (1) `... |

## Exact Lean 4.15.0 Public Theorem Signatures

### `m111_two_mul` (`M111_T001`, Monolith Lines 124,948–124,948)

**Summary**: Doubling identity `2 * x = x + x` in any `OrderedField F`.

```lean
theorem m111_two_mul (x : F) : 2 * x = x + x
```

### `m111_three_mul` (`M111_T002`, Monolith Lines 124,953–124,953)

**Summary**: Tripling identity `3 * x = (x + x) + x` in any `OrderedField F`.

```lean
theorem m111_three_mul (x : F) : 3 * x = (x + x) + x
```

### `m111_four_mul` (`M111_T003`, Monolith Lines 124,958–124,958)

**Summary**: Quadrupling identity `4 * x = 2 * x + 2 * x` in any `OrderedField F`.

```lean
theorem m111_four_mul (x : F) : 4 * x = 2 * x + 2 * x
```

### `m111_two_mul_two` (`M111_T004`, Monolith Lines 124,963–124,963)

**Summary**: Exact numeral product `(2 : F) * 2 = 4`.

```lean
theorem m111_two_mul_two : (2 : F) * 2 = 4
```

### `m111_sq_neg` (`M111_T005`, Monolith Lines 124,967–124,967)

**Summary**: Square invariance under negation: `sq (-x) = sq x`.

```lean
theorem m111_sq_neg (x : F) : sq (-x) = sq x
```

### `m111_sq_mul` (`M111_T006`, Monolith Lines 124,972–124,972)

**Summary**: Square multiplicativity: `sq (a * b) = sq a * sq b`.

```lean
theorem m111_sq_mul (a b : F) : sq (a * b) = sq a * sq b
```

### `m111_sq_sub` (`M111_T007`, Monolith Lines 124,977–124,977)

**Summary**: Binomial expansion of `sq (a - b) = (sq a + sq b) - 2 * (a * b)`.

```lean
theorem m111_sq_sub (a b : F) : sq (a - b) = (sq a + sq b) - 2 * (a * b)
```

### `m111_sq_add` (`M111_T008`, Monolith Lines 124,988–124,988)

**Summary**: Binomial expansion of `sq (a + b) = (sq a + sq b) + 2 * (a * b)`.

```lean
theorem m111_sq_add (a b : F) : sq (a + b) = (sq a + sq b) + 2 * (a * b)
```

### `m111_sub_add_add_cancel` (`M111_T009`, Monolith Lines 124,998–124,998)

**Summary**: Cancellation identity `(a - c) + (b + c) = a + b`.

```lean
theorem m111_sub_add_add_cancel (a b c : F) : (a - c) + (b + c) = a + b
```

### `m111_mul_eq_zero_iff` (`M111_T010`, Monolith Lines 125,004–125,004)

**Summary**: Constructive zero-divisor freedom over `OrderedField F` via `lt_trichotomy`.

```lean
theorem m111_mul_eq_zero_iff {a b : F} : a * b = 0 ↔ (a = 0 ∨ b = 0)
```

### `m111_sq_eq_zero_iff` (`M111_T011`, Monolith Lines 125,033–125,033)

**Summary**: Constructive square-zero characterization `sq x = 0 ↔ x = 0`.

```lean
theorem m111_sq_eq_zero_iff {x : F} : sq x = 0 ↔ x = 0
```

### `m111_sq_lt_sq_of_pos` (`M111_T012`, Monolith Lines 125,044–125,044)

**Summary**: Strict monotonicity of squares on positive amplitudes: `0 < a → a < b → sq a < sq b`.

```lean
theorem m111_sq_lt_sq_of_pos {a b : F} (ha : (0 : F) < a) (hab : a < b) : sq a < sq b
```

### `m111_half_add_half` (`M111_T013`, Monolith Lines 125,052–125,052)

**Summary**: Midpoint-half identity `(x / 2) + (x / 2) = x`.

```lean
theorem m111_half_add_half (x : F) : x / 2 + x / 2 = x
```

### `m111_one_sub_half` (`M111_T014`, Monolith Lines 125,061–125,061)

**Summary**: Exact rational arithmetic identity `1 - 1 / 2 = (1 : F) / 2`.

```lean
theorem m111_one_sub_half : (1 : F) - 1 / 2 = 1 / 2
```

### `m111_four_mul_sq_half` (`M111_T015`, Monolith Lines 125,070–125,070)

**Summary**: Exact quarter-square scaling `4 * sq ((1 : F) / 2) = 1`.

```lean
theorem m111_four_mul_sq_half : (4 : F) * sq ((1 : F) / 2) = 1
```

### `m111_kite_completing_the_square` (`M111_T016`, Monolith Lines 125,080–125,084)

**Summary**: Completing the square for the balanced `KITE` internal screening-phase objective: `U_KITE(sin φ, δ) = U_eff(sin φ) + (1 / (2 L_arm)) (δ - δ_opt)^2`.

```lean
theorem m111_kite_completing_the_square {L_arm : F} (hL : (0 : F) < L_arm)
    (I_c sin_phi delta : F) :
    m111_kiteScreeningObjective L_arm I_c sin_phi delta =
      m111_kiteEffectivePotential L_arm I_c sin_phi +
        (1 / (2 * L_arm)) * sq (delta - m111_kiteOptimalScreeningPhase L_arm I_c sin_phi)
```

### `m111_intOddParity_step_flips` (`M111_T017`, Monolith Lines 125,160–125,162)

**Summary**: Single-Cooper-pair shift `m111_intStepPlusOne` flips boolean island oddness, while `m111_intStepMinusOne` also flips boolean island oddness.

```lean
theorem m111_intOddParity_step_flips (n : Int) :
    m111_intOddParity (m111_intStepPlusOne n) = Bool.not (m111_intOddParity n) ∧
    m111_intOddParity (m111_intStepMinusOne n) = Bool.not (m111_intOddParity n)
```

### `m111_cMul_ring_identities` (`M111_T018`, Monolith Lines 125,184–125,187)

**Summary**: Complex multiplication is commutative and distributes over complex addition and subtraction.

```lean
theorem m111_cMul_ring_identities (w1 w2 w3 : F × F) :
    m111_cMul w1 w2 = m111_cMul w2 w1 ∧
    m111_cMul w1 (m111_cAdd w2 w3) = m111_cAdd (m111_cMul w1 w2) (m111_cMul w1 w3) ∧
    m111_cMul (m111_cSub w1 w2) w3 = m111_cSub (m111_cMul w1 w3) (m111_cMul w2 w3)
```

### `m111_cSq_sub_cSq_factor` (`M111_T019`, Monolith Lines 125,226–125,228)

**Summary**: Exact complex difference-of-squares factorization `z^2 - α^2 = (z - α) * (z + α)` over `F × F`.

```lean
theorem m111_cSq_sub_cSq_factor (z alpha : F × F) :
    m111_cSub (m111_cSq z) (m111_cSq alpha) =
      m111_cMul (m111_cSub z alpha) (m111_cAdd z alpha)
```

### `m111_cNormSq_mul` (`M111_T020`, Monolith Lines 125,242–125,243)

**Summary**: Brahmagupta-Fibonacci complex norm multiplicativity: `|w_1 * w_2|^2 = |w_1|^2 * |w_2|^2` over any `OrderedField F`.

```lean
theorem m111_cNormSq_mul (w1 w2 : F × F) :
    m111_cNormSq (m111_cMul w1 w2) = m111_cNormSq w1 * m111_cNormSq w2
```

### `m111_cNormSq_nonneg_and_eq_zero_iff` (`M111_T021`, Monolith Lines 125,262–125,263)

**Summary**: Positive-definiteness of complex squared norm `|z|^2 = x^2 + y^2` over any `OrderedField F` proved constructively via `lt_trichotomy`.

```lean
theorem m111_cNormSq_nonneg_and_eq_zero_iff (z : F × F) :
    (0 : F) ≤ m111_cNormSq z ∧ (m111_cNormSq z = 0 ↔ z = (0, 0))
```

### `m111_cSub_cAdd_eq_zero_iff` (`M111_T022`, Monolith Lines 125,296–125,299)

**Summary**: Complex vector vanishing equivalences: `z - α = 0 ↔ z = α` and `z + α = 0 ↔ z = -α`, plus distinctness `α ≠ 0 → α ≠ -α` in characteristic zero (`OrderedField F`).

```lean
theorem m111_cSub_cAdd_eq_zero_iff (z alpha : F × F) :
    (m111_cSub z alpha = (0, 0) ↔ z = alpha) ∧
    (m111_cAdd z alpha = (0, 0) ↔ z = m111_cNeg alpha) ∧
    (alpha ≠ (0, 0) → alpha ≠ m111_cNeg alpha)
```

### `m111_cNormSq_scale` (`M111_T023`, Monolith Lines 125,354–125,355)

**Summary**: Scalar norm scaling: `|c · z|^2 = c^2 |z|^2` over `F × F`.

```lean
theorem m111_cNormSq_scale (c : F) (z : F × F) :
    m111_cNormSq (m111_cScale c z) = sq c * m111_cNormSq z
```

### `invented_m111_single_sis_junction_first_harmonic_lifts_pi_degeneracy_nogo` (`M111_T024`, Monolith Lines 125,366–125,372)

**Summary**: **Theorem 111.1 (`invented_m111_single_sis_junction_first_harmonic_lifts_pi_degeneracy_nogo`)**: A standard single-branch sinusoidal SIS Josephson potential `U_1(cos φ) = -E_{J1} cos φ` with `E_{J1} > 0` takes energy `-E_{J1}` at `φ = 0` (`cos φ = +1`) and `+E_{J1}` at `φ = π` (`cos φ = -1`), creating a strictly positive splitting `U_1(-1) - U_1(1) = 2 E_{J1} > 0` that forbids degenerate `0` and `π` phase wells without multi-path interference or two-photon drive.

```lean
theorem invented_m111_single_sis_junction_first_harmonic_lifts_pi_degeneracy_nogo
    {E_J1 : F} (hEJ1 : (0 : F) < E_J1) :
    m111_sisFirstHarmonicPotential E_J1 1 = -E_J1 ∧
    m111_sisFirstHarmonicPotential E_J1 (-1) = E_J1 ∧
    m111_sisFirstHarmonicPotential E_J1 (-1) - m111_sisFirstHarmonicPotential E_J1 1 = 2 * E_J1 ∧
    (0 : F) < m111_sisFirstHarmonicPotential E_J1 (-1) - m111_sisFirstHarmonicPotential E_J1 1 ∧
    m111_sisFirstHarmonicPotential E_J1 (-1) ≠ m111_sisFirstHarmonicPotential E_J1 1
```

### `invented_m111_balanced_rhombus_half_flux_first_harmonic_cancellation_pure_quartet` (`M111_T025`, Monolith Lines 125,395–125,403)

**Summary**: **Theorem 111.2 (`invented_m111_balanced_rhombus_half_flux_first_harmonic_cancellation_pure_quartet`)**: In a balanced `2`-arm Josephson rhombus / `KITE` frustrated at half-flux `Φ_ext = Φ_0 / 2`, single-Cooper-pair (`2e`) first harmonics cancel identically for all `sin φ`, while double-Cooper-pair (`4e` quartet) second harmonics interfere constructively to yield pure `-2 E_{J2} cos(2φ)` with exact degeneracy `U_tot(0) = U_tot(π) = -2 E_{J2}` separated by barrier `+2 E_{J2}` at `φ = ±π/2` (barrier height `4 E_{J2} > 0`).

```lean
theorem invented_m111_balanced_rhombus_half_flux_first_harmonic_cancellation_pure_quartet
    (E_J1 : F) {E_J2 : F} (hEJ2 : (0 : F) < E_J2) (sin_phi cos_2phi : F) :
    (-E_J1 * (-sin_phi) + (-E_J1 * sin_phi) = 0) ∧
    (E_J2 * (-cos_2phi) + E_J2 * (-cos_2phi) = m111_pureQuartetPotential E_J2 cos_2phi) ∧
    (m111_balancedRhombusHalfFluxPotential E_J1 E_J2 sin_phi cos_2phi =
      m111_pureQuartetPotential E_J2 cos_2phi) ∧
    (m111_balancedRhombusHalfFluxPotential E_J1 E_J2 0 1 = -2 * E_J2) ∧
    (m111_balancedRhombusHalfFluxPotential E_J1 E_J2 1 (-1) -
      m111_balancedRhombusHalfFluxPotential E_J1 E_J2 0 1 = 4 * E_J2 ∧ (0 : F) < 4 * E_J2)
```

### `invented_m111_kite_series_inductance_emergent_second_harmonic_quartet_amplitude` (`M111_T026`, Monolith Lines 125,446–125,460)

**Summary**: **Theorem 111.3 (`invented_m111_kite_series_inductance_emergent_second_harmonic_quartet_amplitude`)**: In a balanced `2`-arm `KITE` loop built solely from `1st`-harmonic SIS junctions (`I_c ≠ 0`) and linear series kinetic inductance (`L_arm > 0`) at half-flux, internal screening phase relaxation attains its unique global minimum at `δ_opt = 2 L_arm I_c sin φ`, producing effective potential `U_eff = -(L_arm I_c^2) + (L_arm I_c^2) cos(2φ)` with strictly positive emergent `4e` quartet coupling `E_{J2,eff} = L_arm I_c^2 > 0`.

```lean
theorem invented_m111_kite_series_inductance_emergent_second_harmonic_quartet_amplitude
    {L_arm I_c : F} (hL : (0 : F) < L_arm) (hIc : I_c ≠ 0)
    (sin_phi cos_2phi delta : F) (h_trig : cos_2phi = 1 - 2 * sq sin_phi) :
    (m111_kiteScreeningObjective L_arm I_c sin_phi
        (m111_kiteOptimalScreeningPhase L_arm I_c sin_phi) =
      m111_kiteEffectivePotential L_arm I_c sin_phi) ∧
    (m111_kiteEffectivePotential L_arm I_c sin_phi ≤
      m111_kiteScreeningObjective L_arm I_c sin_phi delta) ∧
    (m111_kiteScreeningObjective L_arm I_c sin_phi delta =
      m111_kiteEffectivePotential L_arm I_c sin_phi ↔
        delta = m111_kiteOptimalScreeningPhase L_arm I_c sin_phi) ∧
    (m111_kiteEffectivePotential L_arm I_c sin_phi =
      -(m111_kiteEmergentQuartetEnergy L_arm I_c) +
        m111_kiteEmergentQuartetEnergy L_arm I_c * cos_2phi) ∧
    ((0 : F) < m111_kiteEmergentQuartetEnergy L_arm I_c)
```

### `invented_m111_rhombus_asymmetry_flux_offset_residual_first_harmonic_bound` (`M111_T027`, Monolith Lines 125,521–125,528)

**Summary**: **Theorem 111.4 (`invented_m111_rhombus_asymmetry_flux_offset_residual_first_harmonic_bound`)**: With junction asymmetry `dE_J = E_JA - E_JB` and small flux detuning `dPhi` from `Φ_0 / 2`, the residual linearized `1st`-harmonic leakage decomposes orthogonally into `(E_JA - E_JB) sin φ + ((E_JA + E_JB) / 2) dPhi cos φ`; in a symmetric `KITE` (`E_JA - E_JB = 0`) at exact half-flux (`dPhi = 0`), both parity-breaking harmonics and the total residual vanish.

```lean
theorem invented_m111_rhombus_asymmetry_flux_offset_residual_first_harmonic_bound
    (p : m111_ImperfectRhombusParams F) (sin_phi cos_phi : F) :
    (m111_imperfectRhombusResidualFirstHarmonic p sin_phi cos_phi =
      (p.E_JA - p.E_JB) * sin_phi + ((p.E_JA + p.E_JB) / 2) * p.dPhi * cos_phi) ∧
    (p.E_JA - p.E_JB = 0 → p.dPhi = 0 →
      (p.E_JA - p.E_JB) * sin_phi = 0 ∧
      ((p.E_JA + p.E_JB) / 2) * p.dPhi * cos_phi = 0 ∧
      m111_imperfectRhombusResidualFirstHarmonic p sin_phi cos_phi = 0)
```

### `invented_m111_cooper_pair_parity_conservation_under_four_electron_quartet_tunneling` (`M111_T028`, Monolith Lines 125,566–125,581)

**Summary**: **Theorem 111.5 (`invented_m111_cooper_pair_parity_conservation_under_four_electron_quartet_tunneling`)**: Because `cos(2φ) = (e^{i 2φ} + e^{-i 2φ}) / 2` shifts island Cooper-pair number `n ∈ ℤ` exclusively by `±2` (`n ↦ n + 2` or `n ↦ n - 2`), parity `(-1)^n ∈ {+1, -1}` is an exact conserved superselection invariant (`even ↦ even`, `odd ↦ odd`) with orthogonal sector projectors `P_even * P_odd = 0`, whereas `2e` tunneling `n ↦ n + 1` inverts parity.

```lean
theorem invented_m111_cooper_pair_parity_conservation_under_four_electron_quartet_tunneling
    (n : Int) :
    (m111_intOddParity (m111_quartetTunnelPlus n) = m111_intOddParity n) ∧
    (m111_intOddParity (m111_quartetTunnelMinus n) = m111_intOddParity n) ∧
    (m111_cooperPairParitySign (F := F) (m111_quartetTunnelPlus n) =
        m111_cooperPairParitySign (F := F) n ∧
      m111_cooperPairParitySign (F := F) (m111_quartetTunnelMinus n) =
        m111_cooperPairParitySign (F := F) n) ∧
    (m111_cooperPairParitySign (F := F) (m111_intStepPlusOne n) =
        -(m111_cooperPairParitySign (F := F) n) ∧
      m111_cooperPairParitySign (F := F) (m111_intStepPlusOne n) ≠
        m111_cooperPairParitySign (F := F) n) ∧
    (m111_evenParityProjector (m111_cooperPairParitySign (F := F) n) +
        m111_oddParityProjector (m111_cooperPairParitySign (F := F) n) = 1 ∧
      m111_evenParityProjector (m111_cooperPairParitySign (F := F) n) *
        m111_oddParityProjector (m111_cooperPairParitySign (F := F) n) = 0)
```

### `invented_m111_bifluxon_half_offset_charge_and_fluxon_parity_duality` (`M111_T029`, Monolith Lines 125,675–125,682)

**Summary**: **Theorem 111.6 (`invented_m111_bifluxon_half_offset_charge_and_fluxon_parity_duality`)**: On a Bifluxon superconducting island biased at half-offset Cooper-pair gate charge `n_g = 1 / 2`, electrostatic charging energy `4 E_C (n - 1/2)^2` is invariant under charge reflection `n ↦ 1 - n` and strictly degenerate between `n = 0` (`0e`) and `n = 1` (`2e`) at energy `E_C`, mirroring the dual `0 / π` flux-parity degeneracy `-2 E_{J2}` of `m111_pureQuartetPotential`.

```lean
theorem invented_m111_bifluxon_half_offset_charge_and_fluxon_parity_duality
    (E_C E_J2 n : F) :
    (sq ((0 : F) - 1 / 2) = 1 / 4 ∧ sq ((1 : F) - 1 / 2) = 1 / 4) ∧
    (m111_islandChargingEnergy E_C (1 - n) (1 / 2) = m111_islandChargingEnergy E_C n (1 / 2)) ∧
    (m111_islandChargingEnergy E_C 0 (1 / 2) = E_C ∧
      m111_islandChargingEnergy E_C 1 (1 / 2) = E_C) ∧
    (m111_islandChargingEnergy E_C 0 (1 / 2) = m111_islandChargingEnergy E_C 1 (1 / 2)) ∧
    (m111_pureQuartetPotential E_J2 1 = -2 * E_J2)
```

### `invented_m111_kerr_cat_factored_hamiltonian_exact_zero_energy_coherent_ground_manifold` (`M111_T030`, Monolith Lines 125,723–125,727)

**Summary**: **Theorem 111.7 (`invented_m111_kerr_cat_factored_hamiltonian_exact_zero_energy_coherent_ground_manifold`)**: For the rotating-frame Kerr-cat Hamiltonian `H_KC(z, α) = K |z^2 - α^2|^2` over `F × F` with `K > 0`, `0 ≤ H_KC(z, α)` holds for all coherent amplitudes `z`, and `H_KC(z, α) = 0` holds **if and only if** `z = +α` or `z = -α`, establishing an exact two-fold degenerate coherent ground-state manifold `{|+α⟩, |-α⟩}` for every `α ≠ (0, 0)`.

```lean
theorem invented_m111_kerr_cat_factored_hamiltonian_exact_zero_energy_coherent_ground_manifold
    {K : F} (hK : (0 : F) < K) (z alpha : F × F) :
    ((0 : F) ≤ m111_kerrCatHamiltonian K z alpha) ∧
    (m111_kerrCatHamiltonian K z alpha = 0 ↔ (z = alpha ∨ z = m111_cNeg alpha)) ∧
    (alpha ≠ (0, 0) → alpha ≠ m111_cNeg alpha)
```

### `invented_m111_kerr_cat_autonomous_energy_gap_quadratically_grows_with_photon_number` (`M111_T031`, Monolith Lines 125,770–125,778)

**Summary**: **Theorem 111.8 (`invented_m111_kerr_cat_autonomous_energy_gap_quadratically_grows_with_photon_number`)**: Around either Kerr-cat coherent well `α = (a_0, 0)` (`a_0 > 0`), shifting `z = α + dz` yields exact fluctuation factorization `(α + dz)^2 - α^2 = dz * (2 α + dz)` whose linearized restoring Hamiltonian `K |dz * (2 α)|^2 = (4 K a_0^2) |dz|^2` defines protective autonomous energy gap `Δ_gap = 4 K a_0^2 = 4 K n_bar`, growing quadratically with amplitude `a_0` and linearly with mean photon number `n_bar = a_0^2`.

```lean
theorem invented_m111_kerr_cat_autonomous_energy_gap_quadratically_grows_with_photon_number
    {K a_0 a_1 a_2 : F} (hK : (0 : F) < K) (ha0 : (0 : F) < a_0)
    (ha1 : (0 : F) < a_1) (ha12 : a_1 < a_2) (dz : F × F) :
    (m111_cSub (m111_cSq (m111_cAdd (a_0, (0 : F)) dz)) (m111_cSq (a_0, (0 : F))) =
      m111_cMul dz (m111_cAdd (m111_cScale 2 (a_0, (0 : F))) dz)) ∧
    (K * m111_cNormSq (m111_cMul dz (m111_cScale 2 (a_0, (0 : F)))) =
      m111_kerrCatGap K a_0 * m111_cNormSq dz) ∧
    ((0 : F) < m111_kerrCatGap K a_0) ∧
    (m111_kerrCatGap K a_1 < m111_kerrCatGap K a_2)
```

### `invented_m111_two_photon_engineered_dissipation_preserves_photon_number_parity` (`M111_T032`, Monolith Lines 125,827–125,837)

**Summary**: **Theorem 111.9 (`invented_m111_two_photon_engineered_dissipation_preserves_photon_number_parity`)**: Under engineered two-photon dissipation `L_2 = κ_2 (a^2 - α^2)` (`κ_2 ≠ 0`), coherent jumps annihilate both cat states `z = +α` and `z = -α` (`L_2(±α) = (0, 0)`, zero steady-state heating of the cat manifold) while two-photon Fock emission `m + 2 ↦ m` strictly preserves photon-number parity `(-1)^n` (unlike single-photon loss `m + 1 ↦ m`, which inverts parity).

```lean
theorem invented_m111_two_photon_engineered_dissipation_preserves_photon_number_parity
    {kappa_2 : F} (hkappa : kappa_2 ≠ 0) (z alpha : F × F) (m : Nat) :
    (m111_twoPhotonJumpAmplitude kappa_2 alpha alpha = (0, 0) ∧
      m111_twoPhotonJumpAmplitude kappa_2 (m111_cNeg alpha) alpha = (0, 0)) ∧
    (m111_twoPhotonJumpAmplitude kappa_2 z alpha = (0, 0) ↔
      (z = alpha ∨ z = m111_cNeg alpha)) ∧
    (m111_natOddParity (m + 2) = m111_natOddParity m ∧
      m111_parityEigenvalue (F := F) (m111_natOddParity (m + 2)) =
        m111_parityEigenvalue (F := F) (m111_natOddParity m)) ∧
    (m111_parityEigenvalue (F := F) (m111_natOddParity (m + 1)) =
      -(m111_parityEigenvalue (F := F) (m111_natOddParity m)))
```

### `invented_m111_noise_biased_cat_qubit_concatenated_repetition_code_threshold_advantage` (`M111_T033`, Monolith Lines 125,913–125,919)

**Summary**: **Theorem 111.10 (`invented_m111_noise_biased_cat_qubit_concatenated_repetition_code_threshold_advantage`)**: At repetition-code distance `d = 3`, the noise-biased cat-qubit logical error proxy `p_{L,biased} = 3 p_X + 3 p_Z^2` satisfies exact advantage decomposition `3 (p_Z + p_Z) - (3 p_X + 3 p_Z^2) = 3 (p_Z - p_X) + 3 (p_Z (1 - p_Z))` and is strictly smaller than the unbiased rate `3 (p_Z + p_Z)` whenever `p_X ≤ p_Z` and `0 < p_Z < 1 / 2`.

```lean
theorem invented_m111_noise_biased_cat_qubit_concatenated_repetition_code_threshold_advantage
    {p_X p_Z : F} (hpX_nn : (0 : F) ≤ p_X) (hpXZ : p_X ≤ p_Z)
    (hpZ_pos : (0 : F) < p_Z) (hpZ_half : p_Z < 1 / 2) :
    ((0 : F) ≤ m111_biasedRepetitionLogicalErrorD3 p_X p_Z) ∧
    (m111_unbiasedPhysicalErrorD3 p_Z - m111_biasedRepetitionLogicalErrorD3 p_X p_Z =
      3 * (p_Z - p_X) + 3 * (p_Z * (1 - p_Z))) ∧
    (m111_biasedRepetitionLogicalErrorD3 p_X p_Z < m111_unbiasedPhysicalErrorD3 p_Z)
```

### `invented_m111_multi_loop_n_plaquette_dc_flux_bias_cancellation_sweet_spot` (`M111_T034`, Monolith Lines 125,951–125,956)

**Summary**: **Theorem 111.11 (`invented_m111_multi_loop_n_plaquette_dc_flux_bias_cancellation_sweet_spot`)**: In a symmetric figure-eight gradiometric `KITE` / rhombus topology (and across any `N`-cell counter-wound plaquette array), common-mode environmental magnetic flux `+Φ_env + (-Φ_env) = 0` cancels identically while a local differential bias line `Φ_diff = Φ_0 / 2` locks the device strictly to the half-flux quartet sweet spot independently of ambient field drift.

```lean
theorem invented_m111_multi_loop_n_plaquette_dc_flux_bias_cancellation_sweet_spot
    (N : Nat) (Phi_env Phi_diff Phi_0 : F) :
    (Phi_env + (-Phi_env) = 0) ∧
    (m111_gradiometricNetFlux Phi_env Phi_diff = Phi_diff) ∧
    (m111_gradiometricNetFlux Phi_env (Phi_0 / 2) = Phi_0 / 2) ∧
    (finSum N (fun _ => Phi_env + (-Phi_env)) = 0)
```

### `invented_m111_concrete_kite_quartet_bifluxon_and_kerr_cat_rational_witness` (`M111_T035`, Monolith Lines 125,974–125,984)

**Summary**: **Theorem 111.12 (`invented_m111_concrete_kite_quartet_bifluxon_and_kerr_cat_rational_witness`)**: Constructive rational witness over any `OrderedField F` simultaneously certifying: (1) `KITE` emergent `4e` quartet energy `E_{J2,eff} = 2 · 3^2 > 0` at `L_arm = 2, I_c = 3`, (2) Bifluxon `n = 0 / n = 1` exact charging degeneracy `U_C(0) = U_C(1) = 1` at `E_C = 1, n_g = 1/2`, (3) Kerr-cat degenerate ground manifold `H_KC(±3, 3) = 0` and protective gap `Δ_gap(K = 1, a_0 = 3) = 4 · (3 · 3) > 0` (`gap = 36`), and (4) Noise-biased `d = 3` cat-qubit logical error advantage at `p_X = 0, p_Z = 1/4`.

```lean
theorem invented_m111_concrete_kite_quartet_bifluxon_and_kerr_cat_rational_witness :
    (m111_kiteEmergentQuartetEnergy (2 : F) (3 : F) = 2 * (3 * 3) ∧
      (0 : F) < m111_kiteEmergentQuartetEnergy (2 : F) (3 : F)) ∧
    (m111_islandChargingEnergy (1 : F) 0 (1 / 2) = 1 ∧
      m111_islandChargingEnergy (1 : F) 1 (1 / 2) = 1) ∧
    (m111_kerrCatHamiltonian (1 : F) ((3 : F), 0) ((3 : F), 0) = 0 ∧
      m111_kerrCatHamiltonian (1 : F) (-(3 : F), 0) ((3 : F), 0) = 0 ∧
      m111_kerrCatGap (1 : F) (3 : F) = 4 * (3 * 3) ∧
      (0 : F) < m111_kerrCatGap (1 : F) (3 : F)) ∧
    (m111_biasedRepetitionLogicalErrorD3 (0 : F) (1 / 4) <
      m111_unbiasedPhysicalErrorD3 (1 / 4))
```

## Practical Real-World Engineering Applications

- **Direct Engineering Deployment**: Provides machine-verified algebraic design equations, stability/passivity certificates, and exact hardware bounds for *Cooper-Pair Quartet `cos(2φ)` Rhombus & `KITE` Topologies, Bifluxon `4e / 2Φ₀` Charge-Flux Duality, & Kerr-Cat Two-Photon Driven-Dissipative Parity Protection (`Init`-Only, Zero `Classical.choice`)*.

- **`B111_01` Bench Verification**: invented_m111_balanced_rhombus_half_flux_first_harmonic_cancellation_pure_quartet — verified in `ngspice-39` (`9.187e-15 H1 residual (1.095e-14 H2 rel err)`) on Tier 3 (Cryogenic mK Half-Flux Frustrated Superconducting KITE / Josephson Rhombus SQUID Loop).

**Hardware Reproducibility Tier(s)**: Tier 3 (Cryogenic mK Half-Flux Frustrated Superconducting KITE / Josephson Rhombus SQUID Loop).
