# Module 139: EMERGENT PROJECTIVE MÖBIUS SENSOR DIVIDER THEOREM, FOUR-TAP CROSS-RATIO COMPLETE DRIFT/LEAD-RESISTANCE INVARIANCE & BLIND RESISTANCE RECONSTRUCTION

> **Unified Master Monolith**: [`lean/axiomatic_circuits.lean`](../../lean/axiomatic_circuits.lean) (Lines 154,463–156,264 of 241,193; `1,802` lines)  
> **Lean 4.15.0 Zero-Axiom Verification**: **13 public + 17 private = 30 machine-verified theorems** (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`, `0` custom axioms)  
> **Discovery Wave**: Wave 11 (`M137–M152`) — Emergent COTS Breakthroughs (Dual Flux Braid, Mobius Metrology, Boucherot, Polyphase)  
> **Hardware SPICE Verification (`ngspice-39`)**: `5/5 PASS` across `pack_29_m139_projective_mobius_cross_ratio`, `pack_42_m152_wave11_end_to_end_synthesis` (`PHYSICAL_COTS`: 5)  
> **Release**: `v173` • **Date**: `2026-12-14`

## Module Overview & Constructive Physical Walkthrough

CROSS-RATIO COMPLETE DRIFT/LEAD-RESISTANCE INVARIANCE & BLIND RESISTANCE
RECONSTRUCTION
Constructed strictly bottom-up from raw elementary circuit building blocks
(Ohm's law and local nodal KCL) over an arbitrary `OrderedField F` (`Init`-only,
zero external imports, zero custom axioms, zero `propext`, zero `Quot.sound`,
zero `Classical.choice`, zero `sorryAx`).

## Hardware `ngspice-39` Verification Summary (`5/5 PASS`)

| Netlist ID | Circuit / Theorem Verified | Theoretical Prediction | `ngspice-39` Measured | Rel. Error / Drift | Scrutiny & Bench Tier |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `B139_01` | Emergent Loaded-Cable Projective Mobius Transfer, Open Asymptote (y_inf = a/c) & Determinant Difference Factorization | y(0,100,138.5,200,inf) = [0.296555, 0.636115, 0.750152, 0.916422, 3.848791] V | y = [0.296559, 0.636118, 0.750155, 0.916424, 3.848791] V | `1.273e-05` | PHYSICAL_COTS — Tier 1 ($4.10 COTS Pt100 Bridge + 45-Ohm Cable + 10k Shunt + Analog Mux) |
| `B139_02` | Four-Tap Cross-Ratio Universal Invariance & Blind Pt100 Reconstruction (50-Ohm Cable, 25% Droop, 150mV Offset, Ron=0.5 Ohm) | CR = -1.252033 (-154/123), Rx = 138.500000 Ohm (100.000 C) | CR_lab=-1.252033, CR_field=-1.252031, Rx_lab=138.500010 Ohm, Rx_field=138.499980 Ohm (raw y shift 0.6083->0.4425 V) | `8.584e-07` | PHYSICAL_COTS — Tier 1 ($4.80 COTS ADG1404 0.5-Ohm 4:1 Mux + 50-Ohm Cable + Passive Attenuator/Offset) |
| `B139_03` | Four-State Short/Open/Single-Ref Calibration Simplification Across Pt100 Sweep (0 C, 100 C, 250 C) | Rx(0C, 100C, 250C) = [100.0000, 138.5000, 194.1000] Ohm | Rx_est = [100.0000, 138.5000, 194.1000] Ohm (Ron=0.4 Ohm, 50-Ohm cable, 25% droop, 150mV off) | `1.800e-07` | PHYSICAL_COTS — Tier 1 ($3.95 COTS Single-100-Ohm-Reference + Open/Short 4-State Remote Probe Head) |
| `B139_04` | 2-Wire / 3-Wire / 3-Tap Affine Failure vs 4-Tap Geometric Mobius Exact Recovery & Condition-Number Center (CR = -2) | 4-tap Rx=138.5000 Ohm, 3-tap bias=+8.9028 Ohm, CR(Rc=140)=-2.000000 | 4-tap=138.5000 Ohm (err 0.023 mOhm), 3-tap bias=+8.9028 Ohm, 2W=173.64 Ohm, 3W=157.64 Ohm, CR=-2.000000 | `1.612e-06` | PHYSICAL_COTS — Tier 1 ($4.50 COTS Geometric 0/70/280-Ohm Calibration Bridge Comparator) |
| `B152_01` | m152_arbitrary_k_stage_cross_ratio_invariance & m152_blind_rtd_exact_recovery_through_gl2_cascade | CR = -1.800000, Rx_recovered = 275.000000 Ohm (across K=3 unknown leaky cable/Pi/offset stages) | V_obs=[1.643766, 1.840138, 2.083791, 1.948675] V, CR_V=-1.800000, Rx_hat=275.000000 Ohm (vs naive 2-wire 434.27 Ohm, 57.9% err) | `1.961e-14` | PHYSICAL_COTS — Tier 1 ($4.20 COTS 4-Tap PT100/PT1000 Multiplexed Leaky-Cable Bridge) |

## Complete Public Theorem Table (13/13 Public Zero-Axiom Theorems)

| # | Exact Lean 4.15.0 Theorem Name | Monolith Lines | Statement Summary |
| :---: | :--- | :---: | :--- |
| `M139_T001` | `m139_emergent_loaded_cable_mobius_transfer` | 154,713–154,731 | **Theorem 1 (`m139_emergent_loaded_cable_mobius_transfer`)**: Starting purely from raw Ohm's law on `(R_top, Rl1, Rl2, G_leak, x)`, local nodal KCL at `(v_b, v_p, v_n)`, and linear ADC tr... |
| `M139_T002` | `m139_emergent_remote_open_circuit_asymptote` | 154,832–154,847 | **Theorem 2 (`m139_emergent_remote_open_circuit_asymptote`)**: When the remote probe multiplexer selects an open circuit (`i_x = 0`), raw Ohm's law and nodal KCL directly produce `y_open ... |
| `M139_T003` | `m139_mobius_determinant_strict_positivity` | 154,948–154,962 | **Theorem 3 (`m139_mobius_determinant_strict_positivity`)**: For positive excitation, positive ADC gain, positive bridge resistor, and non-negative passive cable parameters (`V_exc > 0, A... |
| `M139_T004` | `m139_mobius_difference_factorization` | 154,988–154,993 | **Theorem 4 (`m139_mobius_difference_factorization`)**: Key algebraic determinant difference identity over `OrderedField F`: `((a * u + b) / (c * u + d)) - ((a * w + b) / (c * w + d)) = (... |
| `M139_T005` | `m139_loaded_chain_strict_monotonicity_and_injectivity` | 155,036–155,047 | **Theorem 5 (`m139_loaded_chain_strict_monotonicity_and_injectivity`)**: Under positive excitation, ADC gain, and bridge upper resistor (`V_exc > 0, A_adc > 0, R_top > 0, Rl1 ≥ 0, Rl2 ≥ 0... |
| `M139_T006` | `m139_emergent_four_tap_cross_ratio_universal_invariance` | 155,146–155,165 | **Theorem 6 (`m139_emergent_four_tap_cross_ratio_universal_invariance`)**: For ANY non-zero excitation `V_exc ≠ 0` (positive DC or negative/chopped AC), ANY non-zero ADC gain `A_adc ≠ 0` ... |
| `M139_T007` | `m139_short_open_ref_three_calibration_simplification` | 155,201–155,222 | **Theorem 7 (`m139_short_open_ref_three_calibration_simplification`)**: 1 |
| `M139_T008` | `m139_blind_rx_closed_form_inversion` | 155,391–155,411 | **Theorem 8 (`m139_blind_rx_closed_form_inversion`)**: Given ANY three pairwise-distinct calibration resistances `(R0, R1, R2)` and four ADC samples `(y_x, y_0, y_1, y_2)` from `m139_chai... |
| `M139_T009` | `m139_naive_two_wire_divider_lead_and_supply_error` | 155,572–155,579 | **Theorem 9 (`m139_naive_two_wire_divider_lead_and_supply_error`)**: Even with zero op-amp offset (`V_off = 0`), exact nominal ADC gain (`A_adc = A_nom ≠ 0`), and zero cable leakage (`G_l... |
| `M139_T010` | `m139_three_wire_wheatstone_asymmetric_lead_residual` | 155,699–155,712 | **Theorem 10 (`m139_three_wire_wheatstone_asymmetric_lead_residual`)**: Standard industrial 3-wire RTD lead compensation (`Rx_3w = Rx_2w_loop - 2 * Rl2`) assumes symmetric cable conductor... |
| `M139_T011` | `m139_three_tap_affine_insufficiency_under_shunt_loading` | 155,772–155,793 | **Theorem 11 (`m139_three_tap_affine_insufficiency_under_shunt_loading`)**: 1 |
| `M139_T012` | `m139_geometric_tap_spacing_condition_number_identity` | 155,937–155,949 | **Theorem 12 (`m139_geometric_tap_spacing_condition_number_identity`)**: For geometric calibration tap spacing `(R0 = 0, R1 = R_c / rho, R2 = rho * R_c)` centered around `Rx = R_c > 0` wi... |
| `M139_T013` | `m139_pt100_industrial_rtd_rational_master_witness` | 156,086–156,093 | **Theorem 13 (`m139_pt100_industrial_rtd_rational_master_witness`)**: Over ANY `OrderedField F`, a Pt100 RTD at `100°C` (`Rx = 138.5 Ω = 277/2 Ω`) interrogated over an asymmetric `45 Ω` l... |

## Exact Lean 4.15.0 Public Theorem Signatures

### `m139_emergent_loaded_cable_mobius_transfer` (`M139_T001`, Monolith Lines 154,713–154,731)

**Summary**: **Theorem 1 (`m139_emergent_loaded_cable_mobius_transfer`)**: Starting purely from raw Ohm's law on `(R_top, Rl1, Rl2, G_leak, x)`, local nodal KCL at `(v_b, v_p, v_n)`, and linear ADC transfer `y = A_adc * v_b + V_off`, the ADC reading for any switched remote termination resistance `x` has the exact fractional-linear (Möbius) form `y = (a * x + b) / (c * x + d)` with explicit `(a, b, c, d)`.

```lean
theorem m139_emergent_loaded_cable_mobius_transfer {F : Type u} [OrderedField F]
    (S : m139_LoadedCableSensorChain F)
    {x v_b v_p v_n i_top i_l1 i_l2 i_leak i_x y : F}
    (hOhmTop  : S.V_exc - v_b = S.R_top * i_top)
    (hOhmL1   : v_b - v_p = S.Rl1 * i_l1)
    (hOhmL2   : v_n = S.Rl2 * i_l2)
    (hOhmLeak : i_leak = S.G_leak * (v_p - v_n))
    (hOhmX    : v_p - v_n = x * i_x)
    (hKCL_b   : i_top = i_l1)
    (hKCL_p   : i_l1 = i_leak + i_x)
    (hKCL_n   : i_leak + i_x = i_l2)
    (hADC     : y = S.A_adc * v_b + S.V_off)
    (hDen     : m139_mobiusC S * x + m139_mobiusD S ≠ 0) :
    (m139_mobiusC S * x + m139_mobiusD S) * i_x = S.V_exc ∧
    v_b = (S.V_exc * (m139_alpha S * x + m139_beta S)) /
            (m139_mobiusC S * x + m139_mobiusD S) ∧
    y = (m139_mobiusA S * x + m139_mobiusB S) /
          (m139_mobiusC S * x + m139_mobiusD S) ∧
    y = m139_chainReading S x
```

### `m139_emergent_remote_open_circuit_asymptote` (`M139_T002`, Monolith Lines 154,832–154,847)

**Summary**: **Theorem 2 (`m139_emergent_remote_open_circuit_asymptote`)**: When the remote probe multiplexer selects an open circuit (`i_x = 0`), raw Ohm's law and nodal KCL directly produce `y_open = a / c` for EVERY `G_leak ≥ 0` (including `G_leak = 0`), without invoking infinite resistances or calculus limits.

```lean
theorem m139_emergent_remote_open_circuit_asymptote {F : Type u} [OrderedField F]
    (S : m139_LoadedCableSensorChain F)
    {v_b v_p v_n i_top i_l1 i_l2 i_leak i_x y_open : F}
    (hOhmTop  : S.V_exc - v_b = S.R_top * i_top)
    (hOhmL1   : v_b - v_p = S.Rl1 * i_l1)
    (hOhmL2   : v_n = S.Rl2 * i_l2)
    (hOhmLeak : i_leak = S.G_leak * (v_p - v_n))
    (hOpen    : i_x = 0)
    (hKCL_b   : i_top = i_l1)
    (hKCL_p   : i_l1 = i_leak + i_x)
    (hKCL_n   : i_leak + i_x = i_l2)
    (hADC     : y_open = S.A_adc * v_b + S.V_off)
    (hCne     : m139_mobiusC S ≠ 0) :
    m139_mobiusC S * (v_p - v_n) = S.V_exc ∧
    v_b = (S.V_exc * m139_alpha S) / m139_mobiusC S ∧
    y_open = m139_mobiusA S / m139_mobiusC S
```

### `m139_mobius_determinant_strict_positivity` (`M139_T003`, Monolith Lines 154,948–154,962)

**Summary**: **Theorem 3 (`m139_mobius_determinant_strict_positivity`)**: For positive excitation, positive ADC gain, positive bridge resistor, and non-negative passive cable parameters (`V_exc > 0, A_adc > 0, R_top > 0, Rl1 ≥ 0, Rl2 ≥ 0, G_leak ≥ 0`), the Möbius determinant collapses identically to `(A_adc * V_exc) * R_top`, is strictly positive (`a * d - b * c > 0` and `≠ 0`), and the denominator `c * x + d` is strictly positive (`> 0`) across the entire passive termination half-line `x ≥ 0`.

```lean
theorem m139_mobius_determinant_strict_positivity {F : Type u} [OrderedField F]
    (S : m139_LoadedCableSensorChain F)
    (hVexc  : (0 : F) < S.V_exc)
    (hAadc  : (0 : F) < S.A_adc)
    (hRtop  : (0 : F) < S.R_top)
    (hRl1   : (0 : F) ≤ S.Rl1)
    (hRl2   : (0 : F) ≤ S.Rl2)
    (hGleak : (0 : F) ≤ S.G_leak) :
    m139_mobiusA S * m139_mobiusD S - m139_mobiusB S * m139_mobiusC S =
      (S.A_adc * S.V_exc) * S.R_top ∧
    (0 : F) < m139_mobiusA S * m139_mobiusD S - m139_mobiusB S * m139_mobiusC S ∧
    m139_mobiusA S * m139_mobiusD S - m139_mobiusB S * m139_mobiusC S ≠ 0 ∧
    (0 : F) < m139_mobiusC S ∧
    (0 : F) < m139_mobiusD S ∧
    (∀ x : F, (0 : F) ≤ x → (0 : F) < m139_mobiusC S * x + m139_mobiusD S)
```

### `m139_mobius_difference_factorization` (`M139_T004`, Monolith Lines 154,988–154,993)

**Summary**: **Theorem 4 (`m139_mobius_difference_factorization`)**: Key algebraic determinant difference identity over `OrderedField F`: `((a * u + b) / (c * u + d)) - ((a * w + b) / (c * w + d)) = ((a * d - b * c) * (u - w)) / ((c * u + d) * (c * w + d))`.

```lean
theorem m139_mobius_difference_factorization {F : Type u} [OrderedField F]
    (a b c d u w : F)
    (hu : c * u + d ≠ 0)
    (hw : c * w + d ≠ 0) :
    m139_mobiusEval a b c d u - m139_mobiusEval a b c d w =
      ((a * d - b * c) * (u - w)) / ((c * u + d) * (c * w + d))
```

### `m139_loaded_chain_strict_monotonicity_and_injectivity` (`M139_T005`, Monolith Lines 155,036–155,047)

**Summary**: **Theorem 5 (`m139_loaded_chain_strict_monotonicity_and_injectivity`)**: Under positive excitation, ADC gain, and bridge upper resistor (`V_exc > 0, A_adc > 0, R_top > 0, Rl1 ≥ 0, Rl2 ≥ 0, G_leak ≥ 0`), `m139_chainReading S` is strictly increasing and injective across the entire passive domain `x ≥ 0`.

```lean
theorem m139_loaded_chain_strict_monotonicity_and_injectivity {F : Type u} [OrderedField F]
    (S : m139_LoadedCableSensorChain F)
    (hVexc  : (0 : F) < S.V_exc)
    (hAadc  : (0 : F) < S.A_adc)
    (hRtop  : (0 : F) < S.R_top)
    (hRl1   : (0 : F) ≤ S.Rl1)
    (hRl2   : (0 : F) ≤ S.Rl2)
    (hGleak : (0 : F) ≤ S.G_leak) :
    (∀ u w : F, (0 : F) ≤ u → (0 : F) ≤ w → u < w →
      m139_chainReading S u < m139_chainReading S w) ∧
    (∀ u w : F, (0 : F) ≤ u → (0 : F) ≤ w →
      (m139_chainReading S u = m139_chainReading S w ↔ u = w))
```

### `m139_emergent_four_tap_cross_ratio_universal_invariance` (`M139_T006`, Monolith Lines 155,146–155,165)

**Summary**: **Theorem 6 (`m139_emergent_four_tap_cross_ratio_universal_invariance`)**: For ANY non-zero excitation `V_exc ≠ 0` (positive DC or negative/chopped AC), ANY non-zero ADC gain `A_adc ≠ 0` (non-inverting or inverting), ANY offset `V_off`, ANY `R_top ≠ 0`, ANY asymmetric cable lead resistances `(Rl1, Rl2)`, and ANY shunt cable leakage `G_leak`, the 4-sample ADC cross-ratio equals the pure resistance cross-ratio IDENTICALLY!

```lean
theorem m139_emergent_four_tap_cross_ratio_universal_invariance {F : Type u} [OrderedField F]
    (S : m139_LoadedCableSensorChain F)
    (Rx R0 R1 R2 : F)
    (hVexc : S.V_exc ≠ 0)
    (hAadc : S.A_adc ≠ 0)
    (hRtop : S.R_top ≠ 0)
    (hPx   : m139_mobiusC S * Rx + m139_mobiusD S ≠ 0)
    (hP0   : m139_mobiusC S * R0 + m139_mobiusD S ≠ 0)
    (hP1   : m139_mobiusC S * R1 + m139_mobiusD S ≠ 0)
    (hP2   : m139_mobiusC S * R2 + m139_mobiusD S ≠ 0)
    (hx2   : Rx ≠ R2)
    (h01   : R0 ≠ R1) :
    ((m139_chainReading S Rx - m139_chainReading S R1) *
      (m139_chainReading S R0 - m139_chainReading S R2)) /
    ((m139_chainReading S Rx - m139_chainReading S R2) *
      (m139_chainReading S R0 - m139_chainReading S R1)) =
      ((Rx - R1) * (R0 - R2)) / ((Rx - R2) * (R0 - R1)) ∧
    m139_crossRatio (m139_chainReading S Rx) (m139_chainReading S R0)
      (m139_chainReading S R1) (m139_chainReading S R2) =
      m139_crossRatio Rx R0 R1 R2
```

### `m139_short_open_ref_three_calibration_simplification` (`M139_T007`, Monolith Lines 155,201–155,222)

**Summary**: **Theorem 7 (`m139_short_open_ref_three_calibration_simplification`)**: 1. When the remote calibration taps are a dead short (`R0 = 0`), a precision reference (`R1 = R_ref ≠ 0`), and the open-circuit tap (`y_inf = a / c` from `i_x = 0`), `Rx` collapses to the 1-line rational formula: `Rx = (R_ref * ((y_x - y_0) * (y_inf - y_ref))) / ((y_inf - y_x) * (y_ref - y_0))`. 2. When the open tap is replaced by a finite second reference `R2 = 2 * R_ref`, `Rx` collapses for EVERY `Rx` (pole-free denominator!) to: `Rx = ((2 * R_ref) * ((y_x - y_0) * (y_2 - y_ref))) / ((y_x - y_0) * (y_2 - y_ref) + (y_2 - y_x) * (y_ref - y_0))`.

```lean
theorem m139_short_open_ref_three_calibration_simplification {F : Type u} [OrderedField F]
    (S : m139_LoadedCableSensorChain F)
    (Rx R_ref : F)
    (hVexc : S.V_exc ≠ 0)
    (hAadc : S.A_adc ≠ 0)
    (hRtop : S.R_top ≠ 0)
    (hRref : R_ref ≠ 0)
    (hCne  : m139_mobiusC S ≠ 0)
    (hDne  : m139_mobiusD S ≠ 0)
    (hPx   : m139_mobiusC S * Rx + m139_mobiusD S ≠ 0)
    (hPref : m139_mobiusC S * R_ref + m139_mobiusD S ≠ 0)
    (hP2   : m139_mobiusC S * (2 * R_ref) + m139_mobiusD S ≠ 0) :
    let y_x   := m139_chainReading S Rx
    let y_0   := m139_chainReading S 0
    let y_ref := m139_chainReading S R_ref
    let y_2   := m139_chainReading S (2 * R_ref)
    let y_inf := m139_mobiusA S / m139_mobiusC S
    (y_inf - y_x) * (y_ref - y_0) ≠ 0 ∧
    (R_ref * ((y_x - y_0) * (y_inf - y_ref))) / ((y_inf - y_x) * (y_ref - y_0)) = Rx ∧
    (y_x - y_0) * (y_2 - y_ref) + (y_2 - y_x) * (y_ref - y_0) ≠ 0 ∧
    ((2 * R_ref) * ((y_x - y_0) * (y_2 - y_ref))) /
      ((y_x - y_0) * (y_2 - y_ref) + (y_2 - y_x) * (y_ref - y_0)) = Rx
```

### `m139_blind_rx_closed_form_inversion` (`M139_T008`, Monolith Lines 155,391–155,411)

**Summary**: **Theorem 8 (`m139_blind_rx_closed_form_inversion`)**: Given ANY three pairwise-distinct calibration resistances `(R0, R1, R2)` and four ADC samples `(y_x, y_0, y_1, y_2)` from `m139_chainReading S`, the closed-form rational estimator `m139_blindRxReconstruct R0 R1 R2 y_x y_0 y_1 y_2` has a provably non-zero denominator for EVERY `Rx` (even when `Rx ∈ {R0, R1, R2}`) and recovers `Rx` with ZERO algebraic error and zero knowledge of `(V_exc, A_adc, V_off, R_top, Rl1, Rl2, G_leak)`.

```lean
theorem m139_blind_rx_closed_form_inversion {F : Type u} [OrderedField F]
    (S : m139_LoadedCableSensorChain F)
    (Rx R0 R1 R2 : F)
    (hVexc : S.V_exc ≠ 0)
    (hAadc : S.A_adc ≠ 0)
    (hRtop : S.R_top ≠ 0)
    (h01   : R0 ≠ R1)
    (h02   : R0 ≠ R2)
    (h12   : R1 ≠ R2)
    (hPx   : m139_mobiusC S * Rx + m139_mobiusD S ≠ 0)
    (hP0   : m139_mobiusC S * R0 + m139_mobiusD S ≠ 0)
    (hP1   : m139_mobiusC S * R1 + m139_mobiusD S ≠ 0)
    (hP2   : m139_mobiusC S * R2 + m139_mobiusD S ≠ 0) :
    let y_x := m139_chainReading S Rx
    let y_0 := m139_chainReading S R0
    let y_1 := m139_chainReading S R1
    let y_2 := m139_chainReading S R2
    let W1  := (y_x - y_1) * (y_0 - y_2)
    let W2  := (y_x - y_2) * (y_0 - y_1)
    W2 * (R0 - R2) - W1 * (R0 - R1) ≠ 0 ∧
    m139_blindRxReconstruct R0 R1 R2 y_x y_0 y_1 y_2 = Rx
```

### `m139_naive_two_wire_divider_lead_and_supply_error` (`M139_T009`, Monolith Lines 155,572–155,579)

**Summary**: **Theorem 9 (`m139_naive_two_wire_divider_lead_and_supply_error`)**: Even with zero op-amp offset (`V_off = 0`), exact nominal ADC gain (`A_adc = A_nom ≠ 0`), and zero cable leakage (`G_leak = 0`), a 1-sample two-wire voltage-divider estimator incurs the exact combined lead-resistance and supply-droop bias: - Exact general error: `(V_exc_nom * R_top * (Rl1 + Rl2) + (V_exc - V_exc_nom) * (R_top + Rx) * (Rx + (Rl1 + Rl2))) / (V_exc_nom * R_top - (V_exc - V_exc_nom) * (Rx + (Rl1 + Rl2)))` - At nominal supply (`V_exc = V_exc_nom`): additive `O(Rl1 + Rl2)` error `= Rl1 + Rl2`!

```lean
theorem m139_naive_two_wire_divider_lead_and_supply_error {F : Type u} [OrderedField F]
    (V_exc V_exc_nom R_top Rl1 Rl2 A_nom Rx : F)
    (hAnom   : A_nom ≠ 0)
    (hVnom   : V_exc_nom ≠ 0)
    (hRtop   : R_top ≠ 0)
    (hLoopNe : R_top + (Rl1 + Rl2) + Rx ≠ 0)
    (hDenNe  : V_exc_nom * R_top - (V_exc - V_exc_nom) * (Rx + (Rl1 + Rl2)) ≠ 0) :
    let S : m139_LoadedCableSensorChain F
```

### `m139_three_wire_wheatstone_asymmetric_lead_residual` (`M139_T010`, Monolith Lines 155,699–155,712)

**Summary**: **Theorem 10 (`m139_three_wire_wheatstone_asymmetric_lead_residual`)**: Standard industrial 3-wire RTD lead compensation (`Rx_3w = Rx_2w_loop - 2 * Rl2`) assumes symmetric cable conductors (`Rl1 = Rl2`); under any lead asymmetry (`Rl1 ≠ Rl2`), even with exact supply `V_exc = V_exc_nom`, zero offset, and zero leakage, it leaves an uncanceled residual bias `Rl1 - Rl2 ≠ 0`, whereas 4-tap Möbius reconstruction recovers `Rx` identically regardless of `Rl1 - Rl2`!

```lean
theorem m139_three_wire_wheatstone_asymmetric_lead_residual {F : Type u} [OrderedField F]
    (V_exc_nom R_top Rl1 Rl2 A_nom Rx R1 R2 : F)
    (hAnom   : A_nom ≠ 0)
    (hVnom   : V_exc_nom ≠ 0)
    (hRtop   : R_top ≠ 0)
    (hAsym   : Rl1 ≠ Rl2)
    (hLoopNe : R_top + (Rl1 + Rl2) + Rx ≠ 0)
    (hDne    : R_top + (Rl1 + Rl2) ≠ 0)
    (h01     : (0 : F) ≠ R1)
    (h02     : (0 : F) ≠ R2)
    (h12     : R1 ≠ R2)
    (hP1     : (R_top + (Rl1 + Rl2)) + R1 ≠ 0)
    (hP2     : (R_top + (Rl1 + Rl2)) + R2 ≠ 0) :
    let S : m139_LoadedCableSensorChain F
```

### `m139_three_tap_affine_insufficiency_under_shunt_loading` (`M139_T011`, Monolith Lines 155,772–155,793)

**Summary**: **Theorem 11 (`m139_three_tap_affine_insufficiency_under_shunt_loading`)**: 1. Three-tap linear interpolation `m139_threeTapAffineEst R1 R2 y_x y_1 y_2` is exact on any purely affine transfer `y_aff(x) = K * x + B_off` (`K ≠ 0`). 2. On any real passive resistive divider + loaded cable (`c = 1 + (R_top + Rl1 + Rl2) * G_leak`), although 3 taps cancel `(A_adc, V_off, V_exc)`, they leave the exact projective bowing/loading error `(c * ((Rx - R1) * (R2 - Rx))) / (c * Rx + d)`, which is STRICTLY POSITIVE (`> 0`, hence `≠ 0`) for every interior sensor value `R1 < Rx < R2`!

```lean
theorem m139_three_tap_affine_insufficiency_under_shunt_loading {F : Type u} [OrderedField F]
    (S : m139_LoadedCableSensorChain F)
    (Rx R1 R2 K B_off : F)
    (hK     : K ≠ 0)
    (hVexc  : (0 : F) < S.V_exc)
    (hAadc  : (0 : F) < S.A_adc)
    (hRtop  : (0 : F) < S.R_top)
    (hRl1   : (0 : F) ≤ S.Rl1)
    (hRl2   : (0 : F) ≤ S.Rl2)
    (hGleak : (0 : F) ≤ S.G_leak)
    (hR1nn  : (0 : F) ≤ R1)
    (hLow   : R1 < Rx)
    (hHigh  : Rx < R2) :
    let y_aff := fun x : F => K * x + B_off
    let y_x   := m139_chainReading S Rx
    let y_1   := m139_chainReading S R1
    let y_2   := m139_chainReading S R2
    m139_threeTapAffineEst R1 R2 (y_aff Rx) (y_aff R1) (y_aff R2) = Rx ∧
    m139_threeTapAffineEst R1 R2 y_x y_1 y_2 - Rx =
      (m139_mobiusC S * ((Rx - R1) * (R2 - Rx))) /
        (m139_mobiusC S * Rx + m139_mobiusD S) ∧
    (0 : F) < m139_threeTapAffineEst R1 R2 y_x y_1 y_2 - Rx
```

### `m139_geometric_tap_spacing_condition_number_identity` (`M139_T012`, Monolith Lines 155,937–155,949)

**Summary**: **Theorem 12 (`m139_geometric_tap_spacing_condition_number_identity`)**: For geometric calibration tap spacing `(R0 = 0, R1 = R_c / rho, R2 = rho * R_c)` centered around `Rx = R_c > 0` with spacing factor `rho > 1`: 1. `R1 * R2 = sq R_c` (exact geometric mean symmetry). 2. `m139_crossRatio R_c 0 (R_c / rho) (rho * R_c) = -rho`. 3. `0 < m139_geomCondNumber rho` and `m139_geomCondNumber rho < 1` (sub-unity error attenuation). 4. Under ANY finite relative cross-ratio perturbation `Lambda_hat = (-rho) * (1 + eps)`, `(m139_rxFromCrossRatio 0 (R_c / rho) (rho * R_c) ((-rho) * (1 + eps)) - R_c) / R_c = ((rho - 1) * eps) / ((rho + 1) + eps)`.

```lean
theorem m139_geometric_tap_spacing_condition_number_identity {F : Type u} [OrderedField F]
    (R_c rho eps : F)
    (hRc      : (0 : F) < R_c)
    (hRhoGt1  : (1 : F) < rho)
    (hPertDen : (rho + 1) + eps ≠ 0) :
    let R1 := R_c / rho
    let R2 := rho * R_c
    R1 * R2 = sq R_c ∧
    m139_crossRatio R_c 0 R1 R2 = -rho ∧
    (0 : F) < m139_geomCondNumber rho ∧
    m139_geomCondNumber rho < 1 ∧
    (m139_rxFromCrossRatio 0 R1 R2 ((-rho) * (1 + eps)) - R_c) / R_c =
      ((rho - 1) * eps) / ((rho + 1) + eps)
```

### `m139_pt100_industrial_rtd_rational_master_witness` (`M139_T013`, Monolith Lines 156,086–156,093)

**Summary**: **Theorem 13 (`m139_pt100_industrial_rtd_rational_master_witness`)**: Over ANY `OrderedField F`, a Pt100 RTD at `100°C` (`Rx = 138.5 Ω = 277/2 Ω`) interrogated over an asymmetric `45 Ω` long cable (`Rl1 = 28 Ω, Rl2 = 17 Ω`), `10 kΩ` shunt cable insulation leakage (`G_leak = 1/10000 S`), `18%` excitation supply droop (`V_exc = 4.1 V` from nominal `5 V`), `1 kΩ` bridge resistor, `4 V/V` frontend gain, and `120 mV` (`3/25 V`) op-amp offset satisfies: 1. `Rl1 + Rl2 = 45 Ω` with `Rl1 ≠ Rl2` (asymmetric cable) and `18%` supply droop `(5 - V_exc)/5 = 18/100`. 2. Strictly positive Möbius determinant `0 < a * d - b * c`. 3. ZERO algebraic reconstruction error via 4-tap finite bank `(0, 100, 200) Ω`. 4. ZERO algebraic reconstruction error via 4-tap Short/100-Ω-Ref/Open mux bank. 5. Strictly positive failure (`> 0`) of 3-tap affine calibration on the exact same readings.

```lean
theorem m139_pt100_industrial_rtd_rational_master_witness {F : Type u} [OrderedField F] :
    let ten         : F := m139_natF 10
    let hundred     : F := ten * ten
    let twoHundred  : F := 2 * hundred
    let thousand    : F := ten * hundred
    let tenThousand : F := hundred * hundred
    let Rx          : F := (m139_natF 27 * ten + m139_natF 7) / m139_natF 2
    let S : m139_LoadedCableSensorChain F
```

## Private Constructive Helper Lemmas (17 Theorems)

All private algebraic and structural helper lemmas are equally zero-axiom verified (`Init`-only) inside `axiomatic_circuits.lean`:

`m139_natF_add` (L154,592), `m139_natF_mul` (L154,603), `m139_natF_succ_pos` (L154,614), `m139_div_eq_of_mul_eq` (L154,623), `m139_mul_div_cancel_left_num` (L154,627), `m139_mul_div_assoc` (L154,632), `m139_div_mul_assoc` (L154,636), `m139_div_ne_zero` (L154,640), `m139_div_mul_div` (L154,649), `m139_div_same_denom` (L154,658), `m139_mul_div_mul_left` (L154,674), `m139_div_sub_div` (L154,683), `m139_add_div_scalar` (L154,694), `m139_sub_ne_zero_of_ne` (L154,700), `m139_chain_determinant_collapse` (L154,904), `m139_general_mobius_cross_ratio_invariance` (L155,096), `m139_asymptote_sub_mobius` (L155,177)

## Practical Real-World Engineering Applications

- **Direct Engineering Deployment**: Provides machine-verified algebraic design equations, stability/passivity certificates, and exact hardware bounds for *EMERGENT PROJECTIVE MÖBIUS SENSOR DIVIDER THEOREM, FOUR-TAP CROSS-RATIO COMPLETE DRIFT/LEAD-RESISTANCE INVARIANCE & BLIND RESISTANCE RECONSTRUCTION*.

- **`B139_01` Bench Verification**: Emergent Loaded-Cable Projective Mobius Transfer, Open Asymptote (y_inf = a/c) & Determinant Difference Factorization — verified in `ngspice-39` (`1.273e-05`) on Tier 1 ($4.10 COTS Pt100 Bridge + 45-Ohm Cable + 10k Shunt + Analog Mux).
- **`B139_02` Bench Verification**: Four-Tap Cross-Ratio Universal Invariance & Blind Pt100 Reconstruction (50-Ohm Cable, 25% Droop, 150mV Offset, Ron=0.5 Ohm) — verified in `ngspice-39` (`8.584e-07`) on Tier 1 ($4.80 COTS ADG1404 0.5-Ohm 4:1 Mux + 50-Ohm Cable + Passive Attenuator/Offset).
- **`B139_03` Bench Verification**: Four-State Short/Open/Single-Ref Calibration Simplification Across Pt100 Sweep (0 C, 100 C, 250 C) — verified in `ngspice-39` (`1.800e-07`) on Tier 1 ($3.95 COTS Single-100-Ohm-Reference + Open/Short 4-State Remote Probe Head).
- **`B139_04` Bench Verification**: 2-Wire / 3-Wire / 3-Tap Affine Failure vs 4-Tap Geometric Mobius Exact Recovery & Condition-Number Center (CR = -2) — verified in `ngspice-39` (`1.612e-06`) on Tier 1 ($4.50 COTS Geometric 0/70/280-Ohm Calibration Bridge Comparator).
- **`B152_01` Bench Verification**: m152_arbitrary_k_stage_cross_ratio_invariance & m152_blind_rtd_exact_recovery_through_gl2_cascade — verified in `ngspice-39` (`1.961e-14`) on Tier 1 ($4.20 COTS 4-Tap PT100/PT1000 Multiplexed Leaky-Cable Bridge).

**Hardware Reproducibility Tier(s)**: Tier 1 ($3.95 COTS Single-100-Ohm-Reference + Open/Short 4-State Remote Probe Head); Tier 1 ($4.10 COTS Pt100 Bridge + 45-Ohm Cable + 10k Shunt + Analog Mux); Tier 1 ($4.20 COTS 4-Tap PT100/PT1000 Multiplexed Leaky-Cable Bridge); Tier 1 ($4.50 COTS Geometric 0/70/280-Ohm Calibration Bridge Comparator); Tier 1 ($4.80 COTS ADG1404 0.5-Ohm 4:1 Mux + 50-Ohm Cable + Passive Attenuator/Offset).
