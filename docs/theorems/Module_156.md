# Module 156: BREAKING SYMPLECTIC LIOUVILLE DETERMINANT CONSERVATION (`det(ABCD) = 1`), PASSIVE SCATTERING POWER UNITARITY (`|S11|^2 + |S21|^2 = 1`), LORENTZ RECIPROCITY, & ELECTROMAGNETIC ACTION-REACTION MOMENTUM CONSERVATION

> **Unified Master Monolith**: [`lean/axiomatic_circuits.lean`](../../lean/axiomatic_circuits.lean) (Lines 187,848–189,642 of 241,193; `1,795` lines)
> **Lean 4.15.0 Zero-Axiom Verification**: **16 public + 34 private = 50 machine-verified theorems** (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`, `0` custom axioms)
> **Discovery Wave**: Wave 12 (`M153–M160`) — Nonconservative Open-System Hardware Theorems (APD KCL, Poynting, JPA, Itoh-Abe)
> **Hardware SPICE Verification (`ngspice-39`)**: `6/6 PASS` across `pack_46_m156_symplectic_unitarity_momentum`, `pack_50_m160_wave12_master_synthesis` (`HYBRID_ANALOG`: 6)
> **Release**: `v173` • **Date**: `2026-12-14`

## Module Overview & Constructive Physical Walkthrough

(`det(ABCD) = 1`), PASSIVE SCATTERING POWER UNITARITY (`|S11|^2 + |S21|^2 = 1`),
LORENTZ RECIPROCITY, & ELECTROMAGNETIC ACTION-REACTION MOMENTUM CONSERVATION
Constructed strictly bottom-up from elementary algebraic building blocks
(`OrderedField F`, `sq`, `cumTrajectorySum`, raw 2-port nodal KCL equations,
and discrete dynamical impulse-momentum updates) in Stock Lean 4.15.0
(`Init`-only, zero external imports, zero `simp`, zero `funext`, zero `propext`,
zero `Quot.sound`, zero `Classical.choice`, zero `sorryAx`, zero custom `axiom`,
zero new `OfNat` instances, and zero postulated conservation or No-Go decrees).

Physical & Mathematical Discoveries Formalized:
1. Universal Admittance-to-ABCD Transfer & Determinant Identity:
   From raw 2-port nodal KCL (`I_1 = Y_11 V_1 + Y_12 V_2`, `I_2 = Y_21 V_1 + Y_22 V_2`)
   with `Y_21 ≠ 0`, proves constructively that `(V_1, I_1) = (A V_2 - B I_2, C V_2 - D I_2)`
   and `m156_abcdDet A B C D = A * D - B * C = Y_12 / Y_21`, scaling the symplectic
   phase-space 2-form by `det(ABCD) = Y_12 / Y_21`.
2. Exact Symplectic Liouville Phase-Space Nonconservative Open-System Dichotomy (`iff`):
   `det(ABCD) = 1 ↔ Y_12 = Y_21`. A Tellegen Gyrator (`Y_11 = Y_22 = 0`, `Y_12 = g`,
   `Y_21 = -g`, `g ≠ 0`) is 100% instantaneously lossless (`V_1 I_1 + V_2 I_2 = 0`)
   yet strictly anti-symplectic (`det(ABCD) = -1 ≠ 1`, orientation-reversing!), while
   a Hybrid Resistor-Transconductance / Gyrator-Bridge (`Y_12 = -G + g_m`,
   `Y_21 = -G - g_m`) yields `det(ABCD) = (G - g_m) / (G + g_m)`, achieving all four
   non-symplectic phase-space regimes: `< 0`, `= 0` (singular unilateral collapse
   at `g_m = G`), `(0, 1)` (contraction), and `> 1` (expansion).
3. `K`-Stage Non-Reciprocal Cascade Exponential Determinant Divergence:
   Proves physical KCL cascade matrix multiplication, exact `2x2` determinant
   multiplicativity `det(T_1 * T_2) = det(T_1) * det(T_2)`, inductive exponential
   scaling `det(T^K) = lambda^K`, and even/odd gyrator cascade parity restoration.
4. Breaking Scattering Power Unitarity & Lorentz Reciprocity:
   Constructs port power waves (`a_p`, `b_p`) at reference conductance `G_0 > 0`,
   proves exact port wave-power balance `V_1 I_1 + V_2 I_2 = G_0 ((a_1^2 + a_2^2) - (b_1^2 + b_2^2))`,
   derives `S_11, S_12, S_21, S_22` from raw nodal KCL (`S_12 = S_21 ↔ Y_12 = Y_21`),
   and proves that at the unilateral active transconductance match (`Y_11 = Y_22 = G_0`,
   `Y_12 = 0`, `Y_21 = -g_m`), `S_11 = S_22 = S_12 = 0` and `S_21 = g_m / (2 G_0)`,
   breaking both passive unitarity (`|S_11|^2 + |S_21|^2 > 1` for `g_m > 2 G_0`,
   `|S_22|^2 + |S_12|^2 = 0 < 1`) and Lorentz reciprocity (`S_21 ≠ S_12`).
5. Breaking Action-Reaction Canonical Momentum Conservation in Non-Reciprocal Dimers:
   Proves single-step total momentum anomaly `(p_1' + p_2') - (p_1 + p_2) = dt (k_12 - k_21) (x_2 - x_1)`
   (vanishing iff `k_12 = k_21`), `K`-step monotonic momentum generation from rest,
   and an exact self-consistent coupled `(x, p)` anti-reciprocal self-propelling
   soliton (`k_21 = -k_12`) exhibiting constant unidirectional center-of-mass acceleration.
6. Rational Benchtop Master Witness (`m156_nonreciprocal_symplectic_momentum_breaking_master_witness`).

## Hardware `ngspice-39` Verification Summary (`6/6 PASS`)

| Netlist ID | Circuit / Theorem Verified | Theoretical Prediction | `ngspice-39` Measured | Rel. Error / Drift | Scrutiny & Bench Tier |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `B156_01` | m156_tellegen_gyrator_antisymplectic_lossless & m156_gyrator_cascade_parity_restoration | Gyrator (g=2mS): ABCD=(0, 500, 2mS, 0), det(T)=-1.000000 (!=1), det(T^2)=+1.000000, P1+P2=0.000000 W | det(T)=-1.000000, det(T^2)=+1.000000, P1=+20.40816 mW, P2=-20.40820 mW, P1+P2=+0.000 pW | `0.000e+00` | HYBRID_ANALOG — Tier 2 ($4.60 Dual-OTA / Op-Amp Tellegen Gyrator Anti-Symplectic Bench) |
| `B156_02` | m156_hybrid_bridge_four_phase_space_regimes & m156_k_stage_cascade_exponential_det_divergence | Isolator (gm=G=1mS): det(ABCD)=0.000000, S12=0.000000; 3-Stage Cascade (det=3): det(T^3)=27.000000 (>1) | Isolator det=+0.000e+00, S12=+0.000e+00; 3-Stage ABCD=(14.000,13000.00,13.000mS,14.000) -> det(T^3)=27.000000 | `0.000e+00` | HYBRID_ANALOG — Tier 2 ($6.90 Hybrid Resistor-Transconductance Isolator & 3-Stage Non-Reciprocal Cascade) |
| `B156_03` | m156_unilateral_transconductance_unitarity_and_reciprocity_breaking & m156_port_wave_power_and_passive_unitarity_law | S=(0, 0; 2.000, 0), \|S11\|^2+\|S21\|^2=4.0000 (>1), \|S22\|^2+\|S12\|^2=0.0000 (<1), P1+P2=-3.000 mW (<0 active gain) | S=(+0.0000, +0.0000; +2.0000, +0.0000), \|S11\|^2+\|S21\|^2=4.000000, \|S22\|^2+\|S12\|^2=0.000000, P1+P2=-3.00000 mW | `0.000e+00` | HYBRID_ANALOG — Tier 2 ($5.40 Matched Unilateral Active Transconductance RF Buffer Bench) |
| `B156_04` | m156_antireciprocal_dimer_exact_self_propelling_soliton & m156_dimer_momentum_step_anomaly_and_newton3_iff | From P(0)=0: Anti-reciprocal (k12=+2,k21=-2) at t=3ms gives dx=1.000, P_tot=12.000, v_cm=6.000, x_cm=9.500; Reciprocal P_tot=0 | Anti-Recip: dx=1.00000, P_tot=+12.00000, v_cm=+6.00000, x_cm=+9.50000; Recip Control P_tot=+0.000e+00 | `0.000e+00` | HYBRID_ANALOG — Tier 2 ($7.80 Active Op-Amp Topolectrical Non-Reciprocal Self-Propelling Dimer) |
| `B160_02` | m160_skew_asymmetry_fourfold_conservation_breaking_unification | Hall Ring: dv23=+2.0000 V (!=0) at P_skew=0.0000 W; Tellegen Gyrator: det(ABCD)=-1.0000 (!=1) at P_skew=0.0000 W | Hall dv23=+2.000000 V (P_skew=-0.00 pW); Gyrator det(ABCD)=-1.000000 (P_skew=+0.00 pW) | `5.204e-18` | HYBRID_ANALOG — Tier 2 ($7.50 Dual Hall-Ring + Tellegen-Gyrator Zero-Power Skew Audit Bench) |
| `B160_04` | m160_wave12_eight_realm_conservation_breaking_grand_master_witness | St1 Pump: 2.500->5.000 V; St2 Hall Circulator: V=(2.500, 2.500, 0.000) V; St3 1:2 Multiplier: V=(2.000, 4.000) V, Q=6.000 mC | Pump=2.5000->5.0000 V; Circ=(2.5000,2.5000,0.00000) V; 1:2 Stage=(2.0000,4.0000) V (Q_raw=6.0000 mC, E=10.0000 mJ) | `0.000e+00` | HYBRID_ANALOG — Tier 2 ($13.80 End-to-End Dual-Graph Pump + Hall Circulator + Ratio Multiplier Pipeline) |

## Complete Public Theorem Table (16/16 Public Zero-Axiom Theorems)

| # | Exact Lean 4.15.0 Theorem Name | Monolith Lines | Statement Summary |
| :---: | :--- | :---: | :--- |
| `M156_T001` | `m156_admittance_to_abcd_kcl_and_det_identity` | 188,376–188,387 | **Theorem 1 (`m156_admittance_to_abcd_kcl_and_det_identity`)**: **Universal Admittance-to-ABCD Transfer & Determinant Identity**: From raw 2-port nodal KCL (`I_1 = Y_11 V_1 + Y_12 V_2`, `... |
| `M156_T002` | `m156_abcd_symplectic_form_scaling` | 188,461–188,466 | **Theorem 2 (`m156_abcd_symplectic_form_scaling`)**: **Symplectic Liouville Phase-Space 2-Form Scaling Identity**: For any two 2-port trajectories `(V1_a, I1_a, V2_a, I2_a)` and `(V1_b, I... |
| `M156_T003` | `m156_symplectic_liouville_reciprocity_iff` | 188,524–188,528 | **Theorem 3 (`m156_symplectic_liouville_reciprocity_iff`)**: **Exact Symplectic Liouville Phase-Space Nonconservative Open-System Dichotomy (`iff`)**: For any 2-port with `Y_21 ≠ 0`, Liouville ... |
| `M156_T004` | `m156_tellegen_gyrator_antisymplectic_lossless` | 188,555–188,572 | **Theorem 4 (`m156_tellegen_gyrator_antisymplectic_lossless`)**: **Tellegen Gyrator Exact Anti-Symplectic Orientation Reversal & 100% Losslessness**: For a Tellegen Gyrator (`Y_11 = 0, Y_... |
| `M156_T005` | `m156_hybrid_bridge_abcd_det_formula` | 188,629–188,635 | **Theorem 5 (`m156_hybrid_bridge_abcd_det_formula`)**: **Hybrid Resistor-Transconductance / Gyrator-Bridge Transfer Determinant Formula**: For a resistive bridge `G` asymmetrically shunte... |
| `M156_T006` | `m156_hybrid_bridge_four_phase_space_regimes` | 188,666–188,684 | **Theorem 6 (`m156_hybrid_bridge_four_phase_space_regimes`)**: **Complete Four-Regime Non-Symplectic Liouville Phase-Space Classification**: For the Hybrid Resistor-Transconductance 2-Por... |
| `M156_T007` | `m156_abcd_cascade_composition_and_mul_det` | 188,743–188,753 | **Theorem 7 (`m156_abcd_cascade_composition_and_mul_det`)**: **`2x2` ABCD Cascade KCL Composition & Determinant Multiplicativity**: (1) Connecting Stage 1 (`T_1`) to Stage 2 (`T_2`) under... |
| `M156_T008` | `m156_k_stage_cascade_exponential_det_divergence` | 188,855–188,864 | **Theorem 8 (`m156_k_stage_cascade_exponential_det_divergence`)**: **`K`-Stage Non-Reciprocal Cascade Exponential Determinant Divergence**: For a `K`-stage non-reciprocal 2-port cascade `... |
| `M156_T009` | `m156_gyrator_cascade_parity_restoration` | 188,907–188,910 | **Theorem 9 (`m156_gyrator_cascade_parity_restoration`)**: **Cascaded Anti-Symplectic Gyrator Parity Law (`(-1)^(2k) = +1`, `(-1)^(2k+1) = -1`)**: For any anti-symplectic 2-port stage `T`... |
| `M156_T010` | `m156_port_wave_power_and_passive_unitarity_law` | 188,944–188,957 | **Theorem 10 (`m156_port_wave_power_and_passive_unitarity_law`)**: **Exact 2-Port Wave-Power Balance & Passive Unitarity vs Active Power-Gain Dichotomy**: For reference conductance `0 < G... |
| `M156_T011` | `m156_kcl_to_scattering_matrix_and_reciprocity_iff` | 189,071–189,084 | **Theorem 11 (`m156_kcl_to_scattering_matrix_and_reciprocity_iff`)**: **Constructive KCL-to-Scattering Conversion & Scattering Reciprocity Dichotomy**: From raw 2-port nodal KCL (`I_1 = Y... |
| `M156_T012` | `m156_unilateral_transconductance_unitarity_and_reciprocity_breaking` | 189,159–189,183 | **Theorem 12 (`m156_unilateral_transconductance_unitarity_and_reciprocity_breaking`)**: **Simultaneous Breaking of Scattering Power Unitarity & Lorentz Reciprocity**: At the unilateral ac... |
| `M156_T013` | `m156_dimer_momentum_step_anomaly_and_newton3_iff` | 189,283–189,288 | **Theorem 13 (`m156_dimer_momentum_step_anomaly_and_newton3_iff`)**: **Non-Reciprocal Coupled Circuit Dimer Canonical Momentum Anomaly & Newton's 3rd Law (`iff`)**: For a 2-node discrete ... |
| `M156_T014` | `m156_dimer_multistep_momentum_generation` | 189,326–189,336 | **Theorem 14 (`m156_dimer_multistep_momentum_generation`)**: **`K`-Step Non-Reciprocal Dimer Telescoping Momentum Accumulation from Zero Momentum**: For any `K`-step discrete dimer trajec... |
| `M156_T015` | `m156_antireciprocal_dimer_exact_self_propelling_soliton` | 189,405–189,420 | **Theorem 15 (`m156_antireciprocal_dimer_exact_self_propelling_soliton`)**: **Exact Coupled `(x, p)` Self-Propelling Soliton Solution for Anti-Reciprocal Dimers**: For the full coupled se... |
| `M156_T016` | `m156_nonreciprocal_symplectic_momentum_breaking_master_witness` | 189,525–189,554 | **Theorem 16 (`m156_nonreciprocal_symplectic_momentum_breaking_master_witness`)**: **Comprehensive Rational Benchtop Master Witness over Arbitrary `OrderedField F`**: Simultaneously certi... |

## Exact Lean 4.15.0 Public Theorem Signatures

### `m156_admittance_to_abcd_kcl_and_det_identity` (`M156_T001`, Monolith Lines 188,376–188,387)

**Summary**: **Theorem 1 (`m156_admittance_to_abcd_kcl_and_det_identity`)**: **Universal Admittance-to-ABCD Transfer & Determinant Identity**: From raw 2-port nodal KCL (`I_1 = Y_11 V_1 + Y_12 V_2`, `I_2 = Y_21 V_1 + Y_22 V_2`) with `Y_21 ≠ 0`, the transfer parameters `A = -Y_22 / Y_21`, `B = -1 / Y_21`, `C = -(Y_11 * Y_22 - Y_12 * Y_21) / Y_21`, `D = -Y_11 / Y_21` satisfy: (1) `V_1 = A * V_2 - B * I_2`, (2) `I_1 = C * V_2 - D * I_2`, and (3) `m156_abcdDet A B C D = A * D - B * C = Y_12 / Y_21`!

```lean
theorem m156_admittance_to_abcd_kcl_and_det_identity {F : Type u} [OrderedField F]
    {Y11 Y12 Y21 Y22 V1 V2 I1 I2 : F}
    (hY21 : Y21 ≠ 0)
    (h_kcl1 : I1 = Y11 * V1 + Y12 * V2)
    (h_kcl2 : I2 = Y21 * V1 + Y22 * V2) :
    let A := m156_yToA Y21 Y22
    let B := m156_yToB Y21
    let C := m156_yToC Y11 Y12 Y21 Y22
    let D := m156_yToD Y11 Y21
    V1 = A * V2 - B * I2 ∧
    I1 = C * V2 - D * I2 ∧
    m156_abcdDet A B C D = Y12 / Y21
```

### `m156_abcd_symplectic_form_scaling` (`M156_T002`, Monolith Lines 188,461–188,466)

**Summary**: **Theorem 2 (`m156_abcd_symplectic_form_scaling`)**: **Symplectic Liouville Phase-Space 2-Form Scaling Identity**: For any two 2-port trajectories `(V1_a, I1_a, V2_a, I2_a)` and `(V1_b, I1_b, V2_b, I2_b)` obeying the ABCD transfer equations (`V_1 = A V_2 - B I_2`, `I_1 = C V_2 - D I_2`, with outgoing port-2 current `J_2 = -I_2`), the oriented symplectic phase-space area scales by `m156_abcdDet A B C D = A * D - B * C`: `m156_symplecticForm V1_a I1_a V1_b I1_b = m156_abcdDet A B C D * m156_symplecticForm V2_a (-I2_a) V2_b (-I2_b)`.

```lean
theorem m156_abcd_symplectic_form_scaling {F : Type u} [OrderedField F]
    {A B C D V1a I1a V2a I2a V1b I1b V2b I2b : F}
    (hV1a : V1a = A * V2a - B * I2a) (hI1a : I1a = C * V2a - D * I2a)
    (hV1b : V1b = A * V2b - B * I2b) (hI1b : I1b = C * V2b - D * I2b) :
    m156_symplecticForm V1a I1a V1b I1b =
      m156_abcdDet A B C D * m156_symplecticForm V2a (-I2a) V2b (-I2b)
```

### `m156_symplectic_liouville_reciprocity_iff` (`M156_T003`, Monolith Lines 188,524–188,528)

**Summary**: **Theorem 3 (`m156_symplectic_liouville_reciprocity_iff`)**: **Exact Symplectic Liouville Phase-Space Nonconservative Open-System Dichotomy (`iff`)**: For any 2-port with `Y_21 ≠ 0`, Liouville symplectic determinant conservation `det(ABCD) = 1` holds **if and only if** Rayleigh-Lorentz reciprocity `Y_12 = Y_21` holds!

```lean
theorem m156_symplectic_liouville_reciprocity_iff {F : Type u} [OrderedField F]
    {Y11 Y12 Y21 Y22 : F} (hY21 : Y21 ≠ 0) :
    m156_abcdDet (m156_yToA Y21 Y22) (m156_yToB Y21)
      (m156_yToC Y11 Y12 Y21 Y22) (m156_yToD Y11 Y21) = 1 ↔
    Y12 = Y21
```

### `m156_tellegen_gyrator_antisymplectic_lossless` (`M156_T004`, Monolith Lines 188,555–188,572)

**Summary**: **Theorem 4 (`m156_tellegen_gyrator_antisymplectic_lossless`)**: **Tellegen Gyrator Exact Anti-Symplectic Orientation Reversal & 100% Losslessness**: For a Tellegen Gyrator (`Y_11 = 0, Y_22 = 0, Y_12 = g, Y_21 = -g`, `g ≠ 0`): (1) `Y_21 = -g ≠ 0`, `A = 0`, `B = 1 / g`, `C = g`, `D = 0`, (2) `m156_abcdDet A B C D = -1` and `m156_abcdDet A B C D ≠ 1` (strictly breaking symplectic determinant `+1` by reversing phase-space orientation!), (3) Yet for ALL port voltages and KCL currents (`I_1 = 0 * V_1 + g * V_2`, `I_2 = (-g) * V_1 + 0 * V_2`), instantaneous total port power vanishes identically: `V_1 * I_1 + V_2 * I_2 = 0`!

```lean
theorem m156_tellegen_gyrator_antisymplectic_lossless {F : Type u} [OrderedField F]
    {g : F} (hg : g ≠ 0) :
    let Y11 : F := 0
    let Y12 : F := g
    let Y21 : F := -g
    let Y22 : F := 0
    let A := m156_yToA Y21 Y22
    let B := m156_yToB Y21
    let C := m156_yToC Y11 Y12 Y21 Y22
    let D := m156_yToD Y11 Y21
    Y21 ≠ 0 ∧
    A = 0 ∧ B = (1 : F) / g ∧ C = g ∧ D = 0 ∧
    m156_abcdDet A B C D = -(1 : F) ∧
    m156_abcdDet A B C D ≠ 1 ∧
    (∀ V1 V2 I1 I2 : F,
      I1 = Y11 * V1 + Y12 * V2 →
      I2 = Y21 * V1 + Y22 * V2 →
      V1 * I1 + V2 * I2 = 0)
```

### `m156_hybrid_bridge_abcd_det_formula` (`M156_T005`, Monolith Lines 188,629–188,635)

**Summary**: **Theorem 5 (`m156_hybrid_bridge_abcd_det_formula`)**: **Hybrid Resistor-Transconductance / Gyrator-Bridge Transfer Determinant Formula**: For a resistive bridge `G` asymmetrically shunted by active transconductance / gyrator coupling `g_m` (`Y_12 = -G + g_m`, `Y_21 = -G - g_m` with `G + g_m ≠ 0`), `Y_21 ≠ 0` and `det(ABCD) = (G - g_m) / (G + g_m)`.

```lean
theorem m156_hybrid_bridge_abcd_det_formula {F : Type u} [OrderedField F]
    (Y11 Y22 G gm : F) (h_sum : G + gm ≠ 0) :
    let Y12 := -G + gm
    let Y21 := -G - gm
    Y21 ≠ 0 ∧
    m156_abcdDet (m156_yToA Y21 Y22) (m156_yToB Y21)
      (m156_yToC Y11 Y12 Y21 Y22) (m156_yToD Y11 Y21) = (G - gm) / (G + gm)
```

### `m156_hybrid_bridge_four_phase_space_regimes` (`M156_T006`, Monolith Lines 188,666–188,684)

**Summary**: **Theorem 6 (`m156_hybrid_bridge_four_phase_space_regimes`)**: **Complete Four-Regime Non-Symplectic Liouville Phase-Space Classification**: For the Hybrid Resistor-Transconductance 2-Port (`Y_12 = -G + g_m`, `Y_21 = -G - g_m`) with passive bridge conductance `0 < G`: (1) **Orientation Reversal (`det < 0`)** when `G < g_m`, (2) **Singular Unilateral Phase-Space Collapse (`det = 0`)** at `g_m = G` (`Y_12 = 0`, `Y_21 = -2 G ≠ 0`), (3) **Strict Phase-Space Contraction (`0 < det < 1`)** when `0 < g_m < G`, (4) **Strict Phase-Space Expansion (`1 < det`)** when `0 < G + g_m` and `g_m < 0`!

```lean
theorem m156_hybrid_bridge_four_phase_space_regimes {F : Type u} [OrderedField F]
    (Y11 Y22 G : F) (hG : (0 : F) < G) :
    -- (1) Orientation reversal: G < gm → det < 0
    (∀ gm : F, G < gm →
      m156_abcdDet (m156_yToA (-G - gm) Y22) (m156_yToB (-G - gm))
        (m156_yToC Y11 (-G + gm) (-G - gm) Y22) (m156_yToD Y11 (-G - gm)) < 0) ∧
    -- (2) Singular unilateral collapse at gm = G: det = 0
    (m156_abcdDet (m156_yToA (-G - G) Y22) (m156_yToB (-G - G))
      (m156_yToC Y11 (-G + G) (-G - G) Y22) (m156_yToD Y11 (-G - G)) = 0) ∧
    -- (3) Strict phase-space contraction: 0 < gm < G → 0 < det ∧ det < 1
    (∀ gm : F, (0 : F) < gm → gm < G →
      (0 : F) < m156_abcdDet (m156_yToA (-G - gm) Y22) (m156_yToB (-G - gm))
        (m156_yToC Y11 (-G + gm) (-G - gm) Y22) (m156_yToD Y11 (-G - gm)) ∧
      m156_abcdDet (m156_yToA (-G - gm) Y22) (m156_yToB (-G - gm))
        (m156_yToC Y11 (-G + gm) (-G - gm) Y22) (m156_yToD Y11 (-G - gm)) < 1) ∧
    -- (4) Strict phase-space expansion: 0 < G + gm ∧ gm < 0 → 1 < det
    (∀ gm : F, (0 : F) < G + gm → gm < 0 →
      (1 : F) < m156_abcdDet (m156_yToA (-G - gm) Y22) (m156_yToB (-G - gm))
        (m156_yToC Y11 (-G + gm) (-G - gm) Y22) (m156_yToD Y11 (-G - gm)))
```

### `m156_abcd_cascade_composition_and_mul_det` (`M156_T007`, Monolith Lines 188,743–188,753)

**Summary**: **Theorem 7 (`m156_abcd_cascade_composition_and_mul_det`)**: **`2x2` ABCD Cascade KCL Composition & Determinant Multiplicativity**: (1) Connecting Stage 1 (`T_1`) to Stage 2 (`T_2`) under KCL (`I_2 + I_2' = 0`) yields end-to-end ABCD transfer with `T_1 * T_2 = m156_abcdMul T_1 T_2`, (2) For ALL `T_1, T_2 : m156_ABCD2x2 F`, `m156_matDet (m156_abcdMul T_1 T_2) = m156_matDet T_1 * m156_matDet T_2`!

```lean
theorem m156_abcd_cascade_composition_and_mul_det {F : Type u} [OrderedField F]
    (T1 T2 : m156_ABCD2x2 F) :
    (∀ V1 I1 V2 I2 I2_next V3 I3 : F,
      V1 = T1.A * V2 - T1.B * I2 →
      I1 = T1.C * V2 - T1.D * I2 →
      I2 + I2_next = 0 →
      V2 = T2.A * V3 - T2.B * I3 →
      I2_next = T2.C * V3 - T2.D * I3 →
      V1 = (m156_abcdMul T1 T2).A * V3 - (m156_abcdMul T1 T2).B * I3 ∧
      I1 = (m156_abcdMul T1 T2).C * V3 - (m156_abcdMul T1 T2).D * I3) ∧
    m156_matDet (m156_abcdMul T1 T2) = m156_matDet T1 * m156_matDet T2
```

### `m156_k_stage_cascade_exponential_det_divergence` (`M156_T008`, Monolith Lines 188,855–188,864)

**Summary**: **Theorem 8 (`m156_k_stage_cascade_exponential_det_divergence`)**: **`K`-Stage Non-Reciprocal Cascade Exponential Determinant Divergence**: For a `K`-stage non-reciprocal 2-port cascade `T^K = m156_abcdPow T K` with per-stage determinant `m156_matDet T = lam`: (1) `∀ K : Nat, m156_matDet (m156_abcdPow T K) = m156_powF lam K`, (2) When `1 < lam`, `1 < det(T^(m+1))` and `det(T^m) < det(T^(m+1))` (strictly monotonic exponential phase-space volume expansion!), (3) When `0 < lam < 1`, `0 < det(T^(m+1)) < 1` and `det(T^(m+1)) < det(T^m)` (strictly monotonic exponential phase-space volume contraction!).

```lean
theorem m156_k_stage_cascade_exponential_det_divergence {F : Type u} [OrderedField F]
    (T : m156_ABCD2x2 F) (lam : F) (h_lam : m156_matDet T = lam) :
    (∀ K : Nat, m156_matDet (m156_abcdPow T K) = m156_powF lam K) ∧
    ((1 : F) < lam → ∀ m : Nat,
      (1 : F) < m156_matDet (m156_abcdPow T (Nat.succ m)) ∧
      m156_matDet (m156_abcdPow T m) < m156_matDet (m156_abcdPow T (Nat.succ m))) ∧
    ((0 : F) < lam → lam < 1 → ∀ m : Nat,
      (0 : F) < m156_matDet (m156_abcdPow T (Nat.succ m)) ∧
      m156_matDet (m156_abcdPow T (Nat.succ m)) < 1 ∧
      m156_matDet (m156_abcdPow T (Nat.succ m)) < m156_matDet (m156_abcdPow T m))
```

### `m156_gyrator_cascade_parity_restoration` (`M156_T009`, Monolith Lines 188,907–188,910)

**Summary**: **Theorem 9 (`m156_gyrator_cascade_parity_restoration`)**: **Cascaded Anti-Symplectic Gyrator Parity Law (`(-1)^(2k) = +1`, `(-1)^(2k+1) = -1`)**: For any anti-symplectic 2-port stage `T` with `m156_matDet T = -1` (such as a lossless Tellegen gyrator): (1) Even-length cascades (`2 * k` gyrators, e.g. a gyrator-pair transformer!) restore exact symplectic Liouville determinant `+1`, (2) Odd-length cascades (`2 * k + 1` gyrators) remain strictly anti-symplectic (`-1`).

```lean
theorem m156_gyrator_cascade_parity_restoration {F : Type u} [OrderedField F]
    (T : m156_ABCD2x2 F) (h_anti : m156_matDet T = -(1 : F)) :
    (∀ k : Nat, m156_matDet (m156_abcdPow T (2 * k)) = 1) ∧
    (∀ k : Nat, m156_matDet (m156_abcdPow T (2 * k + 1)) = -(1 : F))
```

### `m156_port_wave_power_and_passive_unitarity_law` (`M156_T010`, Monolith Lines 188,944–188,957)

**Summary**: **Theorem 10 (`m156_port_wave_power_and_passive_unitarity_law`)**: **Exact 2-Port Wave-Power Balance & Passive Unitarity vs Active Power-Gain Dichotomy**: For reference conductance `0 < G_0` and waves `a_p = m156_incWave G_0 V_p I_p`, `b_p = m156_refWave G_0 V_p I_p`: (1) Total instantaneous 2-port absorbed electrical power obeys the exact quadratic wave balance (zero square roots required!): `V_1 * I_1 + V_2 * I_2 = G_0 * ((sq a_1 + sq a_2) - (sq b_1 + sq b_2))`, (2) Under port-1 excitation with matched port-2 termination (`a_2 = 0`, `a_1 ≠ 0`, `b_1 = S_11 * a_1`, `b_2 = S_21 * a_1`): - `V_1 * I_1 + V_2 * I_2 = G_0 * sq a_1 * (1 - (sq S_11 + sq S_21))`, - Passive losslessness (`V_1 * I_1 + V_2 * I_2 = 0`) holds **iff** `sq S_11 + sq S_21 = 1`, - Active unitarity breaking (`1 < sq S_11 + sq S_21`) holds **iff** `V_1 * I_1 + V_2 * I_2 < 0` (strictly net RF/signal power delivered by the 2-port into external loads!).

```lean
theorem m156_port_wave_power_and_passive_unitarity_law {F : Type u} [OrderedField F]
    {G0 : F} (hG0 : (0 : F) < G0) :
    (∀ V1 I1 V2 I2 : F,
      V1 * I1 + V2 * I2 =
        G0 * ((sq (m156_incWave G0 V1 I1) + sq (m156_incWave G0 V2 I2)) -
              (sq (m156_refWave G0 V1 I1) + sq (m156_refWave G0 V2 I2)))) ∧
    (∀ V1 I1 V2 I2 S11 S21 : F,
      m156_incWave G0 V1 I1 ≠ 0 →
      m156_incWave G0 V2 I2 = 0 →
      m156_refWave G0 V1 I1 = S11 * m156_incWave G0 V1 I1 →
      m156_refWave G0 V2 I2 = S21 * m156_incWave G0 V1 I1 →
      V1 * I1 + V2 * I2 = G0 * sq (m156_incWave G0 V1 I1) * (1 - (sq S11 + sq S21)) ∧
      (V1 * I1 + V2 * I2 = 0 ↔ sq S11 + sq S21 = 1) ∧
      ((1 : F) < sq S11 + sq S21 ↔ V1 * I1 + V2 * I2 < 0))
```

### `m156_kcl_to_scattering_matrix_and_reciprocity_iff` (`M156_T011`, Monolith Lines 189,071–189,084)

**Summary**: **Theorem 11 (`m156_kcl_to_scattering_matrix_and_reciprocity_iff`)**: **Constructive KCL-to-Scattering Conversion & Scattering Reciprocity Dichotomy**: From raw 2-port nodal KCL (`I_1 = Y_11 V_1 + Y_12 V_2`, `I_2 = Y_21 V_1 + Y_22 V_2`) with reference conductance `G_0 ≠ 0` and non-singular conversion denominator `Delta = m156_yScatDenom G_0 Y_11 Y_12 Y_21 Y_22 ≠ 0`: (1) `b_1 = S_11 * a_1 + S_12 * a_2`, (2) `b_2 = S_21 * a_1 + S_22 * a_2`, and (3) Scattering reciprocity holds **if and only if** admittance reciprocity holds: `S_12 = S_21 ↔ Y_12 = Y_21`!

```lean
theorem m156_kcl_to_scattering_matrix_and_reciprocity_iff {F : Type u} [OrderedField F]
    {G0 Y11 Y12 Y21 Y22 : F}
    (hG0 : G0 ≠ 0)
    (hDelta : m156_yScatDenom G0 Y11 Y12 Y21 Y22 ≠ 0) :
    (∀ V1 V2 I1 I2 : F,
      I1 = Y11 * V1 + Y12 * V2 →
      I2 = Y21 * V1 + Y22 * V2 →
      m156_refWave G0 V1 I1 =
        m156_yToS11 G0 Y11 Y12 Y21 Y22 * m156_incWave G0 V1 I1 +
        m156_yToS12 G0 Y11 Y12 Y21 Y22 * m156_incWave G0 V2 I2 ∧
      m156_refWave G0 V2 I2 =
        m156_yToS21 G0 Y11 Y12 Y21 Y22 * m156_incWave G0 V1 I1 +
        m156_yToS22 G0 Y11 Y12 Y21 Y22 * m156_incWave G0 V2 I2) ∧
    (m156_yToS12 G0 Y11 Y12 Y21 Y22 = m156_yToS21 G0 Y11 Y12 Y21 Y22 ↔ Y12 = Y21)
```

### `m156_unilateral_transconductance_unitarity_and_reciprocity_breaking` (`M156_T012`, Monolith Lines 189,159–189,183)

**Summary**: **Theorem 12 (`m156_unilateral_transconductance_unitarity_and_reciprocity_breaking`)**: **Simultaneous Breaking of Scattering Power Unitarity & Lorentz Reciprocity**: At the unilateral active transconductance match (`Y_11 = G_0, Y_22 = G_0, Y_12 = 0, Y_21 = -g_m`) with `0 < G_0`: (1) `Delta = sq (2 * G_0) > 0`, `S_11 = 0`, `S_12 = 0`, `S_21 = g_m / (2 * G_0)`, `S_22 = 0`, (2) Reverse port-2 scattering power sum strictly violates unitarity downward: `sq S_22 + sq S_12 = 0` and `0 < 1`, (3) For `2 * G_0 < g_m`, forward port-1 scattering power sum strictly exceeds passive unitarity (`sq S_11 + sq S_21 = sq (g_m / (2 * G_0)) > 1`), Lorentz reciprocity is broken (`S_21 ≠ S_12`), and net active power is injected (`V_1 * I_1 + V_2 * I_2 < 0` for every `a_1 ≠ 0` with matched load `a_2 = 0`)!

```lean
theorem m156_unilateral_transconductance_unitarity_and_reciprocity_breaking
    {F : Type u} [OrderedField F]
    {G0 : F} (hG0 : (0 : F) < G0) (gm : F) :
    let Y11 := G0
    let Y12 : F := 0
    let Y21 := -gm
    let Y22 := G0
    let S11 := m156_yToS11 G0 Y11 Y12 Y21 Y22
    let S12 := m156_yToS12 G0 Y11 Y12 Y21 Y22
    let S21 := m156_yToS21 G0 Y11 Y12 Y21 Y22
    let S22 := m156_yToS22 G0 Y11 Y12 Y21 Y22
    m156_yScatDenom G0 Y11 Y12 Y21 Y22 = sq (2 * G0) ∧
    (0 : F) < m156_yScatDenom G0 Y11 Y12 Y21 Y22 ∧
    S11 = 0 ∧ S12 = 0 ∧ S21 = gm / (2 * G0) ∧ S22 = 0 ∧
    sq S22 + sq S12 = 0 ∧
    (2 * G0 < gm →
      sq S11 + sq S21 = sq (gm / (2 * G0)) ∧
      (1 : F) < sq S11 + sq S21 ∧
      S21 ≠ S12 ∧
      (∀ V1 V2 I1 I2 : F,
        I1 = Y11 * V1 + Y12 * V2 →
        I2 = Y21 * V1 + Y22 * V2 →
        m156_incWave G0 V1 I1 ≠ 0 →
        m156_incWave G0 V2 I2 = 0 →
        V1 * I1 + V2 * I2 < 0))
```

### `m156_dimer_momentum_step_anomaly_and_newton3_iff` (`M156_T013`, Monolith Lines 189,283–189,288)

**Summary**: **Theorem 13 (`m156_dimer_momentum_step_anomaly_and_newton3_iff`)**: **Non-Reciprocal Coupled Circuit Dimer Canonical Momentum Anomaly & Newton's 3rd Law (`iff`)**: For a 2-node discrete dynamical dimer (`p_1' - p_1 = dt * k_12 * (x_2 - x_1)`, `p_2' - p_2 = dt * k_21 * (x_1 - x_2)`): (1) Total canonical momentum step change equals: `(p_1' + p_2') - (p_1 + p_2) = dt * (k_12 - k_21) * (x_2 - x_1)`, (2) For `dt ≠ 0` and non-zero relative displacement `x_2 ≠ x_1`, total canonical momentum is conserved (`(p_1' + p_2') - (p_1 + p_2) = 0`) **if and only if** pairwise coupling is reciprocal (`k_12 = k_21`, Newton's 3rd Law!).

```lean
theorem m156_dimer_momentum_step_anomaly_and_newton3_iff {F : Type u} [OrderedField F]
    {p1 p1_next p2 p2_next x1 x2 dt k12 k21 : F}
    (hp1 : p1_next - p1 = dt * k12 * (x2 - x1))
    (hp2 : p2_next - p2 = dt * k21 * (x1 - x2)) :
    (p1_next + p2_next) - (p1 + p2) = dt * (k12 - k21) * (x2 - x1) ∧
    (dt ≠ 0 → x2 ≠ x1 → ((p1_next + p2_next) - (p1 + p2) = 0 ↔ k12 = k21))
```

### `m156_dimer_multistep_momentum_generation` (`M156_T014`, Monolith Lines 189,326–189,336)

**Summary**: **Theorem 14 (`m156_dimer_multistep_momentum_generation`)**: **`K`-Step Non-Reciprocal Dimer Telescoping Momentum Accumulation from Zero Momentum**: For any `K`-step discrete dimer trajectory `p_1, p_2, x_1, x_2 : Nat → F` obeying `p_1 (n+1) - p_1 n = dt * k_12 * (x_2 n - x_1 n)` and `p_2 (n+1) - p_2 n = dt * k_21 * (x_1 n - x_2 n)`: (1) `(p_1 K + p_2 K) - (p_1 0 + p_2 0) = cumTrajectorySum (fun n => dt * (k_12 - k_21) * (x_2 n - x_1 n)) K`, (2) Starting from zero total momentum (`p_1 0 + p_2 0 = 0`), whenever `0 < dt`, `k_21 < k_12`, and `∀ n, 0 < x_2 n - x_1 n`, total canonical momentum is strictly positive and strictly increasing across every step `K = m + 1`!

```lean
theorem m156_dimer_multistep_momentum_generation {F : Type u} [OrderedField F]
    (p1 p2 x1 x2 : Nat → F) (dt k12 k21 : F)
    (h_step1 : ∀ n : Nat, p1 (n + 1) - p1 n = dt * k12 * (x2 n - x1 n))
    (h_step2 : ∀ n : Nat, p2 (n + 1) - p2 n = dt * k21 * (x1 n - x2 n)) :
    (∀ K : Nat,
      (p1 K + p2 K) - (p1 0 + p2 0) =
        cumTrajectorySum (fun n => dt * (k12 - k21) * (x2 n - x1 n)) K) ∧
    (p1 0 + p2 0 = 0 → (0 : F) < dt → k21 < k12 → (∀ n : Nat, (0 : F) < x2 n - x1 n) →
      ∀ m : Nat,
        (0 : F) < p1 (Nat.succ m) + p2 (Nat.succ m) ∧
        p1 m + p2 m < p1 (Nat.succ m) + p2 (Nat.succ m))
```

### `m156_antireciprocal_dimer_exact_self_propelling_soliton` (`M156_T015`, Monolith Lines 189,405–189,420)

**Summary**: **Theorem 15 (`m156_antireciprocal_dimer_exact_self_propelling_soliton`)**: **Exact Coupled `(x, p)` Self-Propelling Soliton Solution for Anti-Reciprocal Dimers**: For the full coupled semi-implicit Euler dynamics `m156_dimerTraj dt M k (-k) s0` of an anti-reciprocal active op-amp follower dimer (`k_12 = k`, `k_21 = -k`, equal nodal inertia `0 < M`) starting from COMPLETE REST (`s0.p1 = 0`, `s0.p2 = 0`) with initial separation `dx0 = s0.x2 - s0.x1`: (1) Internal separation self-locks dynamically (`x_2 K - x_1 K = dx0` for all `K` — proved directly from the coupled position-momentum updates!), (2) Individual and total canonical momenta grow linearly from `0`: `p_1 K + p_2 K = m156_natF K * (2 * (dt * k * dx0))`, (3) Center-of-mass velocity `v_cm K = (p_1 K + p_2 K) / (2 * M)` equals `m156_natF K * ((dt * k * dx0) / M)`, producing constant positive center-of-mass acceleration `v_cm (K + 1) - v_cm K = (dt * k * dx0) / M > 0` whenever `0 < dt`, `0 < k`, and `0 < dx0`!

```lean
theorem m156_antireciprocal_dimer_exact_self_propelling_soliton
    {F : Type u} [OrderedField F]
    {dt M k : F} (s0 : m156_DimerState F)
    (hM : (0 : F) < M) (hp1_0 : s0.p1 = 0) (hp2_0 : s0.p2 = 0) :
    let dx0 := s0.x2 - s0.x1
    let traj := m156_dimerTraj dt M k (-k) s0
    let v_cm : Nat → F := fun K => ((traj K).p1 + (traj K).p2) / (2 * M)
    (∀ K : Nat,
      (traj K).x2 - (traj K).x1 = dx0 ∧
      (traj K).p1 = m156_natF K * (dt * k * dx0) ∧
      (traj K).p2 = m156_natF K * (dt * k * dx0) ∧
      (traj K).p1 + (traj K).p2 = m156_natF K * (2 * (dt * k * dx0)) ∧
      v_cm K = m156_natF K * ((dt * k * dx0) / M)) ∧
    ((0 : F) < dt → (0 : F) < k → (0 : F) < dx0 → ∀ K : Nat,
      v_cm (K + 1) - v_cm K = (dt * k * dx0) / M ∧
      (0 : F) < v_cm (K + 1) - v_cm K)
```

### `m156_nonreciprocal_symplectic_momentum_breaking_master_witness` (`M156_T016`, Monolith Lines 189,525–189,554)

**Summary**: **Theorem 16 (`m156_nonreciprocal_symplectic_momentum_breaking_master_witness`)**: **Comprehensive Rational Benchtop Master Witness over Arbitrary `OrderedField F`**: Simultaneously certifies with concrete rational parameters: (1) **Lossless Anti-Symplectic Tellegen Gyrator (`g = 2`)**: `det(ABCD) = -1 ≠ 1` while `∀ V_1 V_2, V_1 * I_1 + V_2 * I_2 = 0` (100% lossless!), (2) **Singular Unilateral Phase-Space Isolator (`G = 1, g_m = 1`)**: `det(ABCD) = 0`, (3) **Active Unilateral Matched Transconductance Amplifier (`G_0 = 1, g_m = 4`)**: `S_11 = 0`, `S_12 = 0`, `S_21 = 2`, `S_22 = 0`, forward power sum `sq S_11 + sq S_21 = 4 > 1`, reverse power sum `sq S_22 + sq S_12 = 0 < 1`, (4) **`3`-Stage Non-Reciprocal Cascade (`G = 2, g_m = -1`, per-stage `det = 3`)**: `det(T^3) = m156_natF 27` and `1 < m156_natF 27`, (5) **Self-Propelling Anti-Reciprocal Dimer (`dt = 1, M = 1, k = 2, dx0 = 1`)**: Starting from zero initial momentum (`p_1(0) = p_2(0) = 0`), after `3` steps total momentum reaches `p_1(3) + p_2(3) = m156_natF 12 > 0` and center-of-mass velocity reaches `v_cm(3) = m156_natF 6 > 0`!

```lean
theorem m156_nonreciprocal_symplectic_momentum_breaking_master_witness
    {F : Type u} [OrderedField F] :
    let T_gyr := m156_yToABCD (0 : F) (2 : F) (-(2 : F)) (0 : F)
    let T_iso := m156_yToABCD (1 : F) (-(1 : F) + 1) (-(1 : F) - 1) (1 : F)
    let T_exp := m156_yToABCD (2 : F) (-(2 : F) + (-(1 : F))) (-(2 : F) - (-(1 : F))) (2 : F)
    let S11_amp := m156_yToS11 (1 : F) (1 : F) (0 : F) (-(4 : F)) (1 : F)
    let S12_amp := m156_yToS12 (1 : F) (1 : F) (0 : F) (-(4 : F)) (1 : F)
    let S21_amp := m156_yToS21 (1 : F) (1 : F) (0 : F) (-(4 : F)) (1 : F)
    let S22_amp := m156_yToS22 (1 : F) (1 : F) (0 : F) (-(4 : F)) (1 : F)
    let s0_dimer : m156_DimerState F := { x1 := 0, x2 := 1, p1 := 0, p2 := 0 }
    let s3_dimer := m156_dimerTraj (1 : F) (1 : F) (2 : F) (-(2 : F)) s0_dimer 3
    -- (1) Lossless Tellegen gyrator: det = -1 ≠ 1 & V1*I1 + V2*I2 = 0
    m156_matDet T_gyr = -(1 : F) ∧
    m156_matDet T_gyr ≠ 1 ∧
    (∀ V1 V2 : F, V1 * ((0 : F) * V1 + (2 : F) * V2) + V2 * ((-(2 : F)) * V1 + (0 : F) * V2) = 0) ∧
    -- (2) Unilateral isolator: det = 0
    m156_matDet T_iso = 0 ∧
    -- (3) Active unilateral amplifier: S21 = 2, S12 = 0, |S11|^2 + |S21|^2 = 4 > 1, |S22|^2 + |S12|^2 = 0 < 1
    S11_amp = 0 ∧ S12_amp = 0 ∧ S21_amp = 2 ∧ S22_amp = 0 ∧
    sq S11_amp + sq S21_amp = 4 ∧ (1 : F) < 4 ∧
    sq S22_amp + sq S12_amp = 0 ∧ (0 : F) < 1 ∧
    -- (4) 3-stage non-reciprocal cascade: det(T^3) = 27 > 1
    m156_matDet (m156_abcdPow T_exp 3) = m156_natF 27 ∧
    (1 : F) < m156_natF 27 ∧
    -- (5) Self-propelling dimer from rest: p1(0)+p2(0) = 0, p1(3)+p2(3) = 12 > 0, v_cm(3) = 6 > 0
    s0_dimer.p1 + s0_dimer.p2 = 0 ∧
    s3_dimer.p1 + s3_dimer.p2 = m156_natF 12 ∧
    (0 : F) < m156_natF 12 ∧
    (s3_dimer.p1 + s3_dimer.p2) / (2 * (1 : F)) = m156_natF 6 ∧
    (0 : F) < m156_natF 6
```

## Private Constructive Helper Lemmas (34 Theorems)

All private algebraic and structural helper lemmas are equally zero-axiom verified (`Init`-only) inside `axiomatic_circuits.lean`:

`m156_zero_lt_one` (L188,028), `m156_ne_of_lt` (L188,031), `m156_neg_ne_zero` (L188,036), `m156_neg_one_lt_zero` (L188,040), `m156_neg_one_ne_one` (L188,045), `m156_natF_add` (L188,048), `m156_natF_mul` (L188,057), `m156_natF_succ_pos` (L188,067), `m156_natF_lt_of_add` (L188,076), `m156_natF_one` (L188,085), `m156_natF_two` (L188,089), `m156_natF_three` (L188,094), `m156_natF_four` (L188,099), `m156_zero_div` (L188,105), `m156_div_one` (L188,108), `m156_div_self` (L188,113), `m156_neg_div_self` (L188,116), `m156_div_neg_eq_neg_div` (L188,120), `m156_neg_div_neg` (L188,131), `m156_neg_mul_neg_one` (L188,136), `m156_sub_sub_self_left` (L188,140), `m156_add_sub_add_left` (L188,148), `m156_add_sub_add_right` (L188,155), `m156_sub_pair_rearrange` (L188,160), `m156_neg_of_neg_mul_pos` (L188,171), `m156_div_neg_of_neg_of_pos` (L188,180), `m156_div_lt_one_of_lt` (L188,185), `m156_one_lt_div_of_lt` (L188,192), `m156_one_lt_sq_of_one_lt` (L188,199), `m156_powF_pos` (L188,207), `m156_powF_gt_one_succ` (L188,212), `m156_powF_lt_one_succ` (L188,226), `m156_cramer2x2_first` (L188,243), `m156_port_reflected_from_kcl` (L188,262)

## Practical Real-World Engineering Applications

- **Direct Engineering Deployment**: Provides machine-verified algebraic design equations, stability/passivity certificates, and exact hardware bounds for *BREAKING SYMPLECTIC LIOUVILLE DETERMINANT CONSERVATION (`det(ABCD) = 1`), PASSIVE SCATTERING POWER UNITARITY (`|S11|^2 + |S21|^2 = 1`), LORENTZ RECIPROCITY, & ELECTROMAGNETIC ACTION-REACTION MOMENTUM CONSERVATION*.

- **`B156_01` Bench Verification**: m156_tellegen_gyrator_antisymplectic_lossless & m156_gyrator_cascade_parity_restoration — verified in `ngspice-39` (`0.000e+00`) on Tier 2 ($4.60 Dual-OTA / Op-Amp Tellegen Gyrator Anti-Symplectic Bench).
- **`B156_02` Bench Verification**: m156_hybrid_bridge_four_phase_space_regimes & m156_k_stage_cascade_exponential_det_divergence — verified in `ngspice-39` (`0.000e+00`) on Tier 2 ($6.90 Hybrid Resistor-Transconductance Isolator & 3-Stage Non-Reciprocal Cascade).
- **`B156_03` Bench Verification**: m156_unilateral_transconductance_unitarity_and_reciprocity_breaking & m156_port_wave_power_and_passive_unitarity_law — verified in `ngspice-39` (`0.000e+00`) on Tier 2 ($5.40 Matched Unilateral Active Transconductance RF Buffer Bench).
- **`B156_04` Bench Verification**: m156_antireciprocal_dimer_exact_self_propelling_soliton & m156_dimer_momentum_step_anomaly_and_newton3_iff — verified in `ngspice-39` (`0.000e+00`) on Tier 2 ($7.80 Active Op-Amp Topolectrical Non-Reciprocal Self-Propelling Dimer).
- **`B160_02` Bench Verification**: m160_skew_asymmetry_fourfold_conservation_breaking_unification — verified in `ngspice-39` (`5.204e-18`) on Tier 2 ($7.50 Dual Hall-Ring + Tellegen-Gyrator Zero-Power Skew Audit Bench).
- **`B160_04` Bench Verification**: m160_wave12_eight_realm_conservation_breaking_grand_master_witness — verified in `ngspice-39` (`0.000e+00`) on Tier 2 ($13.80 End-to-End Dual-Graph Pump + Hall Circulator + Ratio Multiplier Pipeline).

**Hardware Reproducibility Tier(s)**: Tier 2 ($13.80 End-to-End Dual-Graph Pump + Hall Circulator + Ratio Multiplier Pipeline); Tier 2 ($4.60 Dual-OTA / Op-Amp Tellegen Gyrator Anti-Symplectic Bench); Tier 2 ($5.40 Matched Unilateral Active Transconductance RF Buffer Bench); Tier 2 ($6.90 Hybrid Resistor-Transconductance Isolator & 3-Stage Non-Reciprocal Cascade); Tier 2 ($7.50 Dual Hall-Ring + Tellegen-Gyrator Zero-Power Skew Audit Bench); Tier 2 ($7.80 Active Op-Amp Topolectrical Non-Reciprocal Self-Propelling Dimer).
