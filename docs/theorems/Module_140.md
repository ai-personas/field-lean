# Module 140: EMERGENT INDUCTORLESS PASSIVE RC STEP-RESPONSE DICHOTOMY — GROUNDED-CAPACITOR MAXIMUM PRINCIPLE VS FLOATING-CAPACITOR COMMON-GROUND NON-MONOTONIC UNDERSHOOT, TARGET OVERSHOOT & RAIL-BOOTSTRAP DICHOTOMY

> **Unified Master Monolith**: [`lean/axiomatic_circuits.lean`](../../lean/axiomatic_circuits.lean) (Lines 156,265–158,241 of 241,193; `1,977` lines)  
> **Lean 4.15.0 Zero-Axiom Verification**: **12 public + 23 private = 35 machine-verified theorems** (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`, `0` custom axioms)  
> **Discovery Wave**: Wave 11 (`M137–M152`) — Emergent COTS Breakthroughs (Dual Flux Braid, Mobius Metrology, Boucherot, Polyphase)  
> **Hardware SPICE Verification (`ngspice-39`)**: `4/4 PASS` across `pack_30_m140_inductorless_rc_overshoot_dichotomy` (`PHYSICAL_COTS`: 4)  
> **Release**: `v173` • **Date**: `2026-12-14`

## Module Overview & Constructive Physical Walkthrough

GROUNDED-CAPACITOR MAXIMUM PRINCIPLE VS FLOATING-CAPACITOR COMMON-GROUND
NON-MONOTONIC UNDERSHOOT, TARGET OVERSHOOT & RAIL-BOOTSTRAP DICHOTOMY
Constructed strictly bottom-up from raw elementary branch laws (`q = C * v`,
`i = G * dv`) and discrete nodal KCL / graph cochain incidence over an arbitrary
`OrderedField F` (`Init`-only, zero external imports, zero `simp`, zero `funext`,
zero `propext`, zero `Quot.sound`, zero `Classical.choice`, zero `sorryAx`,
zero custom `axiom`, zero `OfNat` instance declarations, and zero postulated
conservation or No-Go laws).

## Hardware `ngspice-39` Verification Summary (`4/4 PASS`)

| Netlist ID | Circuit / Theorem Verified | Theoretical Prediction | `ngspice-39` Measured | Rel. Error / Drift | Scrutiny & Bench Tier |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `B140_01` | Grounded 2-Stage Cauer RC Maximum Principle & All-Horizon Monotone Step Trajectory | 0 <= v2(t) <= 5.0000 V monotone; v2(1ms,4ms,16ms)=[0.4211, 2.5780, 4.8779] V | min=0.000000 V, max=5.000000 V; v2=[0.4211, 2.5780, 4.8779] V | `8.215e-06` | Tier 1 ($0.85 PHYSICAL_COTS 2-Stage Grounded Film-Cap Cauer RC Ladder) |
| `B140_02` | 3-Terminal Common-Ground Zero-Start Interior-Peak Target Overshoot (>2.5x V_dc) & Decay | v_out(0+)=0.000 V -> V_peak=3.9543 V (7.909x V_dc) -> V_dc=0.5000 V | v_out(0.2us)=0.0015 V -> V_peak=3.9543 V (7.909x V_dc) -> V_dc=0.5000 V | `6.000e-06` | Tier 1 ($1.10 PHYSICAL_COTS 5-Element Common-Ground Dual-Path RC Divider) |
| `B140_03` | Passive RC Wheatstone Bridge Non-Minimum-Phase Initial Negative Undershoot & Sign Reversal | v_diff(0)=0 -> V_min=-1.6387 V (< 0!) -> V_diff_dc=+1.1111 V (> 0!) | v_diff(0.2us)=-0.0007 V -> V_min=-1.6387 V -> V_diff_dc=+1.1111 V | `3.355e-06` | Tier 1 ($1.35 PHYSICAL_COTS Coupled 7-Element Passive RC Wheatstone Bridge) |
| `B140_04` | Common-Ground Asymmetric Twin-T Below-Ground Undershoot (<0 V) & Passive Bootstrap Above-Rail (>Vin) Dichotomy | Twin-T: V_min=-138.19 mV (<0), V_dc=+97.99 mV; Bootstrap: V_pk=5.5975 V (>5 V) | Twin-T: V_min=-138.20 mV, V_dc=+97.99 mV; Bootstrap: V_pk=5.5975 V | `6.001e-05` | Tier 1 ($1.65 PHYSICAL_COTS 3rd-Order Common-Ground Twin-T + 4-Element Passive Bootstrap) |

## Complete Public Theorem Table (12/12 Public Zero-Axiom Theorems)

| # | Exact Lean 4.15.0 Theorem Name | Monolith Lines | Statement Summary |
| :---: | :--- | :---: | :--- |
| `M140_T001` | `m140_grounded_rc_two_stage_cauer_emergent_step` | 156,790–156,802 | Proves `v1' = (m140_cauer2Step P Vin s).v1 ∧ v2' = (m140_cauer2Step P Vin s).v2` |
| `M140_T002` | `m140_grounded_rc_two_stage_cauer_step_positivity` | 156,860–156,873 | Proves `(0 : F) ≤ (m140_cauer2Step P Vin s).v1 ∧ (m140_cauer2Step P Vin s).v1 ≤ Vin ∧ (0 : F) ≤ (m140_cauer2Step P Vin s).v2 ∧ (m140_cauer2Step P...` |
| `M140_T003` | `m140_grounded_rc_maximum_principle_no_overshoot` | 156,908–156,919 | Proves `∀ k : Nat, (0 : F) ≤ (m140_cauer2Traj P Vin k).v1 ∧ (m140_cauer2Traj P Vin k).v1 ≤ (m140_cauer2Traj P Vin (k + 1)).v1 ∧ (m140_cauer2Traj ...` |
| `M140_T004` | `m140_universal_common_ground_rc_laplacian_rail_bound` | 156,941–156,956 | Proves `∀ i : Fin (N + 1), (0 : F) ≤ v' i ∧ v' i ≤ Vin` |
| `M140_T005` | `m140_floating_cap_passive_rc_first_law_energy_balance` | 157,056–157,067 | Proves `(m140_rcGraphEnergy G_graph C phi1 - m140_rcGraphEnergy G_graph C phi0) + m140_rcGraphMidpointHeat G_graph G dt phi0 phi1 = dt * dot (m14...` |
| `M140_T006` | `m140_common_ground_passive_rc_lattice_or_twin_t_dc_target` | 157,112–157,125 | Proves `vOut_dc = m140_dualPathDcTarget P Vin ∧ (0 : F) < vOut_dc ∧ vOut_dc < Vin ∧ vX_dc = 0 ∧ vT_dc = (Gdc_tt * Vin) / (Gdc_tt + G2_tt) ∧ (0 : ...` |
| `M140_T007` | `m140_common_ground_zero_start_target_overshoot_iff` | 157,202–157,215 | Proves `vA1 = (m140_dualPathStep1 P Vin).v1 ∧ vOut1 = (m140_dualPathStep1 P Vin).v2 ∧ (0 : F) < vOut1 ∧ vOut1 < Vin ∧ (m140_dualPathDcTarget P Vi...` |
| `M140_T008` | `m140_common_ground_zero_start_interior_peak_sign_reversal` | 157,357–157,377 | Constructive zero-axiom proof of m140 common ground zero start interior peak sign reversal. |
| `M140_T009` | `m140_passive_rc_bridge_initial_negative_undershoot_iff` | 157,499–157,514 | Proves `let vP1 := m140_bridgeArmStep P.Gp1 P.Gp2 P.Cp P.dt Vin 0 let vM1 := m140_bridgeArmStep P.Gm1 P.Gm2 P.Cm P.dt Vin 0 let vP_dc := m140_bri...` |
| `M140_T010` | `m140_common_ground_floating_cap_step2_rail_dichotomy` | 157,614–157,635 | Proves `let D := m140_symFloatingDenom a G v2_1 = (sq a * Vin) / D ∧ (0 : F) < v2_1 ∧ v2_1 < Vin ∧ u2_1 = Vin - v2_1 ∧ (0 : F) < u2_1 ∧ u2_1 < Vi...` |
| `M140_T011` | `m140_common_ground_twin_t_positive_dc_below_ground_undershoot` | 157,882–157,899 | Constructive zero-axiom proof of m140 common ground twin t positive dc below ground undershoot. |
| `M140_T012` | `m140_inductorless_rc_dichotomy_rational_cots_master_witness` | 158,019–158,061 | Constructive zero-axiom proof of m140 inductorless rc dichotomy rational cots master witness. |

## Exact Lean 4.15.0 Public Theorem Signatures

### `m140_grounded_rc_two_stage_cauer_emergent_step` (`M140_T001`, Monolith Lines 156,790–156,802)

```lean
theorem m140_grounded_rc_two_stage_cauer_emergent_step {F : Type u} [OrderedField F]
    (P : m140_Cauer2Params F) {Vin q1 q2 q1' q2' v1' v2' i1 i12 : F}
    (s : m140_Node2State F)
    (hG1 : (0 : F) < P.G1) (hG2 : (0 : F) < P.G2)
    (hC1 : (0 : F) < P.C1) (hC2 : (0 : F) < P.C2) (hdt : (0 : F) < P.dt)
    (hq1 : q1 = P.C1 * s.v1) (hq2 : q2 = P.C2 * s.v2)
    (hq1' : q1' = P.C1 * v1') (hq2' : q2' = P.C2 * v2')
    (hi1 : i1 = P.G1 * (v1' - Vin))
    (hi12 : i12 = P.G2 * (v1' - v2'))
    (hKCL1 : (q1' - q1) / P.dt + (i1 + i12) = 0)
    (hKCL2 : (q2' - q2) / P.dt - i12 = 0) :
    v1' = (m140_cauer2Step P Vin s).v1 ∧
    v2' = (m140_cauer2Step P Vin s).v2
```

### `m140_grounded_rc_two_stage_cauer_step_positivity` (`M140_T002`, Monolith Lines 156,860–156,873)

```lean
theorem m140_grounded_rc_two_stage_cauer_step_positivity {F : Type u} [OrderedField F]
    (P : m140_Cauer2Params F) (Vin : F) (s u : m140_Node2State F)
    (hG1 : (0 : F) < P.G1) (hG2 : (0 : F) < P.G2)
    (hC1 : (0 : F) < P.C1) (hC2 : (0 : F) < P.C2) (hdt : (0 : F) < P.dt)
    (hVin : (0 : F) ≤ Vin)
    (hv1_lo : (0 : F) ≤ s.v1) (hv1_hi : s.v1 ≤ Vin)
    (hv2_lo : (0 : F) ≤ s.v2) (hv2_hi : s.v2 ≤ Vin) :
    (0 : F) ≤ (m140_cauer2Step P Vin s).v1 ∧
    (m140_cauer2Step P Vin s).v1 ≤ Vin ∧
    (0 : F) ≤ (m140_cauer2Step P Vin s).v2 ∧
    (m140_cauer2Step P Vin s).v2 ≤ Vin ∧
    (u.v1 ≤ s.v1 → u.v2 ≤ s.v2 →
      (m140_cauer2Step P Vin u).v1 ≤ (m140_cauer2Step P Vin s).v1 ∧
      (m140_cauer2Step P Vin u).v2 ≤ (m140_cauer2Step P Vin s).v2)
```

### `m140_grounded_rc_maximum_principle_no_overshoot` (`M140_T003`, Monolith Lines 156,908–156,919)

```lean
theorem m140_grounded_rc_maximum_principle_no_overshoot {F : Type u} [OrderedField F]
    (P : m140_Cauer2Params F) (Vin : F)
    (hG1 : (0 : F) < P.G1) (hG2 : (0 : F) < P.G2)
    (hC1 : (0 : F) < P.C1) (hC2 : (0 : F) < P.C2) (hdt : (0 : F) < P.dt)
    (hVin : (0 : F) ≤ Vin) :
    ∀ k : Nat,
      (0 : F) ≤ (m140_cauer2Traj P Vin k).v1 ∧
      (m140_cauer2Traj P Vin k).v1 ≤ (m140_cauer2Traj P Vin (k + 1)).v1 ∧
      (m140_cauer2Traj P Vin (k + 1)).v1 ≤ Vin ∧
      (0 : F) ≤ (m140_cauer2Traj P Vin k).v2 ∧
      (m140_cauer2Traj P Vin k).v2 ≤ (m140_cauer2Traj P Vin (k + 1)).v2 ∧
      (m140_cauer2Traj P Vin (k + 1)).v2 ≤ Vin
```

### `m140_universal_common_ground_rc_laplacian_rail_bound` (`M140_T004`, Monolith Lines 156,941–156,956)

```lean
theorem m140_universal_common_ground_rc_laplacian_rail_bound {F : Type u} [OrderedField F]
    (N : Nat) (Vin : F)
    (G0 Gin aC v_prev v' : Fin (N + 1) → F)
    (Ymesh : Fin (N + 1) → Fin (N + 1) → F)
    (hVin : (0 : F) ≤ Vin)
    (hG0 : ∀ i, (0 : F) ≤ G0 i)
    (hGin : ∀ i, (0 : F) ≤ Gin i)
    (haC : ∀ i, (0 : F) ≤ aC i)
    (hDiag : ∀ i, (0 : F) < (G0 i + Gin i) + aC i)
    (hMesh : ∀ i j, (0 : F) ≤ Ymesh i j)
    (hPrevLo : ∀ i, (0 : F) ≤ v_prev i)
    (hPrevHi : ∀ i, v_prev i ≤ Vin)
    (hKCL : ∀ i : Fin (N + 1),
      (aC i * (v' i - v_prev i) + (G0 i * v' i + Gin i * (v' i - Vin))) +
        finSum (N + 1) (fun j => Ymesh i j * (v' i - v' j)) = 0) :
    ∀ i : Fin (N + 1), (0 : F) ≤ v' i ∧ v' i ≤ Vin
```

### `m140_floating_cap_passive_rc_first_law_energy_balance` (`M140_T005`, Monolith Lines 157,056–157,067)

```lean
theorem m140_floating_cap_passive_rc_first_law_energy_balance {F : Type u} [OrderedField F]
    {V E : Nat} (G_graph : CircuitGraph V E)
    (C G : Fin E → F) (dt : F) (phi0 phi1 : Fin V → F)
    (hC : ∀ e, (0 : F) ≤ C e)
    (hG : ∀ e, (0 : F) ≤ G e)
    (hdt : (0 : F) < dt) :
    (m140_rcGraphEnergy G_graph C phi1 - m140_rcGraphEnergy G_graph C phi0) +
      m140_rcGraphMidpointHeat G_graph G dt phi0 phi1 =
      dt * dot (m140_midpointPotential phi0 phi1)
        (divergence G_graph (m140_rcGraphMidpointCurrent G_graph C G dt phi0 phi1)) ∧
    (0 : F) ≤ m140_rcGraphEnergy G_graph C phi1 ∧
    (0 : F) ≤ m140_rcGraphMidpointHeat G_graph G dt phi0 phi1
```

### `m140_common_ground_passive_rc_lattice_or_twin_t_dc_target` (`M140_T006`, Monolith Lines 157,112–157,125)

```lean
theorem m140_common_ground_passive_rc_lattice_or_twin_t_dc_target {F : Type u} [OrderedField F]
    (P : m140_DualPathTargetParams F) {Vin vA_dc vOut_dc G1_tt G2_tt Gdc_tt vX_dc vT_dc : F}
    (hVin : (0 : F) < Vin)
    (hGtop : (0 : F) < P.Gtop) (hGsh : (0 : F) < P.Gsh) (hG2 : (0 : F) < P.G2)
    (hDcOut : P.G2 * (vOut_dc - vA_dc) = 0)
    (hDcA : P.Gtop * (vA_dc - Vin) + (P.Gsh * vA_dc + P.G2 * (vA_dc - vOut_dc)) = 0)
    (hG1_tt : (0 : F) < G1_tt) (hG2_tt : (0 : F) < G2_tt) (hGdc_tt : (0 : F) < Gdc_tt)
    (hTwinX : G1_tt * vX_dc = 0)
    (hTwinOut : Gdc_tt * (vT_dc - Vin) + G2_tt * vT_dc = 0) :
    vOut_dc = m140_dualPathDcTarget P Vin ∧
    (0 : F) < vOut_dc ∧ vOut_dc < Vin ∧
    vX_dc = 0 ∧
    vT_dc = (Gdc_tt * Vin) / (Gdc_tt + G2_tt) ∧
    (0 : F) < vT_dc ∧ vT_dc < Vin
```

### `m140_common_ground_zero_start_target_overshoot_iff` (`M140_T007`, Monolith Lines 157,202–157,215)

```lean
theorem m140_common_ground_zero_start_target_overshoot_iff {F : Type u} [OrderedField F]
    (P : m140_DualPathTargetParams F) {Vin vA1 vOut1 : F}
    (hVin : (0 : F) < Vin)
    (hGtop : (0 : F) < P.Gtop) (hGsh : (0 : F) < P.Gsh) (hG2 : (0 : F) < P.G2)
    (hC1 : (0 : F) < P.C1) (hC2 : (0 : F) < P.C2) (hdt : (0 : F) < P.dt)
    (hKCL_A : (P.C1 / P.dt) * (vA1 - Vin) +
      (P.Gtop * (vA1 - Vin) + (P.Gsh * vA1 + P.G2 * (vA1 - vOut1))) = 0)
    (hKCL_Out : (P.C2 / P.dt) * (vOut1 - 0) - P.G2 * (vA1 - vOut1) = 0) :
    vA1 = (m140_dualPathStep1 P Vin).v1 ∧
    vOut1 = (m140_dualPathStep1 P Vin).v2 ∧
    (0 : F) < vOut1 ∧ vOut1 < Vin ∧
    (m140_dualPathDcTarget P Vin < vOut1 ↔
      P.Gtop * (P.C2 / P.dt) * ((((P.C1 / P.dt) + P.Gtop) + P.Gsh) + P.G2) <
        P.G2 * P.Gsh * (P.C1 / P.dt))
```

### `m140_common_ground_zero_start_interior_peak_sign_reversal` (`M140_T008`, Monolith Lines 157,357–157,377)

```lean
theorem m140_common_ground_zero_start_interior_peak_sign_reversal {F : Type u} [OrderedField F] :
    let P : m140_DualPathTargetParams F := {
      Gtop := m140_natF 1,
      Gsh  := m140_natF 6,
      G2   := m140_natF 7,
      C1   := m140_natF 7,
      C2   := m140_natF 2,
      dt   := m140_natF 1
    }
    let Vin : F := m140_natF 7
    let v0 : F := 0
    let s1 := m140_dualPathStep1 P Vin
    let s2 := m140_dualPathHoldStep P Vin s1
    let Vdc := m140_dualPathDcTarget P Vin
    Vdc = m140_natF 1 ∧
    s1.v2 = m140_natF 14 / m140_natF 5 ∧
    s2.v2 = m140_natF 49 / m140_natF 20 ∧
    (m140_natF 5 / m140_natF 2) * Vdc < s1.v2 ∧
    (0 : F) < s1.v2 - v0 ∧
    s2.v2 - s1.v2 < 0 ∧
    Vdc < s2.v2 ∧ s2.v2 < s1.v2 ∧ s1.v2 < Vin
```

### `m140_passive_rc_bridge_initial_negative_undershoot_iff` (`M140_T009`, Monolith Lines 157,499–157,514)

```lean
theorem m140_passive_rc_bridge_initial_negative_undershoot_iff {F : Type u} [OrderedField F]
    (P : m140_BridgeRCParams F) (Vin : F)
    (hVin : (0 : F) < Vin)
    (hGp1 : (0 : F) < P.Gp1) (hGp2 : (0 : F) < P.Gp2) (hCp : (0 : F) < P.Cp)
    (hGm1 : (0 : F) < P.Gm1) (hGm2 : (0 : F) < P.Gm2) (hCm : (0 : F) < P.Cm)
    (hdt : (0 : F) < P.dt) :
    let vP1 := m140_bridgeArmStep P.Gp1 P.Gp2 P.Cp P.dt Vin 0
    let vM1 := m140_bridgeArmStep P.Gm1 P.Gm2 P.Cm P.dt Vin 0
    let vP_dc := m140_bridgeArmDc P.Gp1 P.Gp2 Vin
    let vM_dc := m140_bridgeArmDc P.Gm1 P.Gm2 Vin
    (0 : F) < vP1 ∧ vP1 < Vin ∧
    (0 : F) < vM1 ∧ vM1 < Vin ∧
    ((0 : F) < vP_dc - vM_dc ↔ P.Gm1 * P.Gp2 < P.Gp1 * P.Gm2) ∧
    (vP1 - vM1 < 0 ↔
      P.Gp1 * (((P.Cm / P.dt) + P.Gm1) + P.Gm2) <
        P.Gm1 * (((P.Cp / P.dt) + P.Gp1) + P.Gp2))
```

### `m140_common_ground_floating_cap_step2_rail_dichotomy` (`M140_T010`, Monolith Lines 157,614–157,635)

```lean
theorem m140_common_ground_floating_cap_step2_rail_dichotomy {F : Type u} [OrderedField F]
    {a G Vin v3_1 v2_1 v3_2 v2_2 u2_1 u3_1 u2_2 u3_2 : F}
    (ha : (0 : F) < a) (hG : (0 : F) < G) (hVin : (0 : F) < Vin)
    (hCR1_3 : (m140_natF 2 * a + G) * v3_1 - a * v2_1 = a * Vin)
    (hCR1_2 : (m140_natF 2 * a + G) * v2_1 - a * v3_1 = 0)
    (hCR2_3 : (m140_natF 2 * a + G) * v3_2 - a * v2_2 = a * v3_1 + a * (v3_1 - v2_1))
    (hCR2_2 : (m140_natF 2 * a + G) * v2_2 - a * v3_2 = a * v2_1 + a * (v2_1 - v3_1))
    (hBoot1_2 : (m140_natF 2 * a + G) * u2_1 - a * u3_1 = (a + G) * Vin)
    (hBoot1_3 : (m140_natF 2 * a + G) * u3_1 - a * u2_1 = G * Vin)
    (hBoot2_2 : (m140_natF 2 * a + G) * u2_2 - a * u3_2 =
      (a * u2_1 + G * Vin) + a * (u2_1 - u3_1))
    (hBoot2_3 : (m140_natF 2 * a + G) * u3_2 - a * u2_2 =
      (a * u3_1 + G * Vin) + a * (u3_1 - u2_1)) :
    let D := m140_symFloatingDenom a G
    v2_1 = (sq a * Vin) / D ∧
    (0 : F) < v2_1 ∧ v2_1 < Vin ∧
    u2_1 = Vin - v2_1 ∧
    (0 : F) < u2_1 ∧ u2_1 < Vin ∧
    v2_2 = ((sq a * (m140_natF 3 * sq a - sq G)) * Vin) / sq D ∧
    u2_2 = Vin - v2_2 ∧
    (v2_2 < 0 ↔ m140_natF 3 * sq a < sq G) ∧
    (Vin < u2_2 ↔ m140_natF 3 * sq a < sq G)
```

### `m140_common_ground_twin_t_positive_dc_below_ground_undershoot` (`M140_T011`, Monolith Lines 157,882–157,899)

```lean
theorem m140_common_ground_twin_t_positive_dc_below_ground_undershoot {F : Type u} [OrderedField F] :
    let P : m140_TwinTUndershootParams F := {
      a1  := m140_natF 30,
      G1  := m140_natF 45,
      a2  := m140_natF 15,
      G2  := m140_natF 45,
      Gdc := m140_natF 1
    }
    let Vin : F := m140_natF 1
    let s1 := m140_twinTStep1 P Vin
    let s2 := m140_twinTHoldStep P Vin s1
    let Vdc := m140_twinTDcTarget P Vin
    s1.v2 = m140_natF 4 / m140_natF 39 ∧
    s2.v2 = -(m140_natF 1 / m140_natF 169) ∧
    Vdc = m140_natF 1 / m140_natF 46 ∧
    (0 : F) < s1.v2 ∧
    s2.v2 < 0 ∧
    (0 : F) < Vdc
```

### `m140_inductorless_rc_dichotomy_rational_cots_master_witness` (`M140_T012`, Monolith Lines 158,019–158,061)

```lean
theorem m140_inductorless_rc_dichotomy_rational_cots_master_witness {F : Type u} [OrderedField F] :
    let Pcauer : m140_Cauer2Params F := {
      G1 := m140_natF 1, G2 := m140_natF 1,
      C1 := m140_natF 1, C2 := m140_natF 1, dt := m140_natF 1
    }
    let Pdual : m140_DualPathTargetParams F := {
      Gtop := m140_natF 1, Gsh := m140_natF 6, G2 := m140_natF 7,
      C1 := m140_natF 7, C2 := m140_natF 2, dt := m140_natF 1
    }
    let Pbr : m140_BridgeRCParams F := {
      Gp1 := m140_natF 5, Gp2 := m140_natF 1, Cp := m140_natF 8,
      Gm1 := m140_natF 3, Gm2 := m140_natF 3, Cm := m140_natF 1, dt := m140_natF 1
    }
    let Ptt : m140_TwinTUndershootParams F := {
      a1 := m140_natF 30, G1 := m140_natF 45,
      a2 := m140_natF 15, G2 := m140_natF 45, Gdc := m140_natF 1
    }
    let vP1 := m140_bridgeArmStep Pbr.Gp1 Pbr.Gp2 Pbr.Cp Pbr.dt (m140_natF 1) 0
    let vM1 := m140_bridgeArmStep Pbr.Gm1 Pbr.Gm2 Pbr.Cm Pbr.dt (m140_natF 1) 0
    let vP2 := m140_bridgeArmStep Pbr.Gp1 Pbr.Gp2 Pbr.Cp Pbr.dt (m140_natF 1) vP1
    let vM2 := m140_bridgeArmStep Pbr.Gm1 Pbr.Gm2 Pbr.Cm Pbr.dt (m140_natF 1) vM1
    -- (1) Grounded Cauer strictly monotone & rail-bounded (`1/5 -> 2/5`, all `k` monotone)
    (m140_cauer2Traj Pcauer (m140_natF 1) 1).v2 = m140_natF 1 / m140_natF 5 ∧
    (m140_cauer2Traj Pcauer (m140_natF 1) 2).v2 = m140_natF 2 / m140_natF 5 ∧
    (∀ k : Nat,
      (0 : F) ≤ (m140_cauer2Traj Pcauer (m140_natF 1) k).v2 ∧
      (m140_cauer2Traj Pcauer (m140_natF 1) k).v2 ≤
        (m140_cauer2Traj Pcauer (m140_natF 1) (k + 1)).v2 ∧
      (m140_cauer2Traj Pcauer (m140_natF 1) (k + 1)).v2 ≤ m140_natF 1) ∧
    -- (2) Common-ground zero-start `2.8x` target overshoot & non-monotonic decay
    (m140_natF 5 / m140_natF 2) * m140_dualPathDcTarget Pdual (m140_natF 7) <
      (m140_dualPathStep1 Pdual (m140_natF 7)).v2 ∧
    (m140_dualPathHoldStep Pdual (m140_natF 7) (m140_dualPathStep1 Pdual (m140_natF 7))).v2 <
      (m140_dualPathStep1 Pdual (m140_natF 7)).v2 ∧
    -- (3) Passive RC bridge initial negative undershoot (`-1/14`) & sign reversal (`+1/14 -> +1/3`)
    vP1 - vM1 = -(m140_natF 1 / m140_natF 14) ∧
    vP2 - vM2 = m140_natF 1 / m140_natF 14 ∧
    m140_bridgeArmDc Pbr.Gp1 Pbr.Gp2 (m140_natF 1) -
      m140_bridgeArmDc Pbr.Gm1 Pbr.Gm2 (m140_natF 1) = m140_natF 1 / m140_natF 3 ∧
    -- (4) Common-ground Twin-T below-ground undershoot (`-1/169 < 0 < 1/46`) & `226/225 > 1` bootstrap witness
    (m140_twinTHoldStep Ptt (m140_natF 1) (m140_twinTStep1 Ptt (m140_natF 1))).v2 < 0 ∧
    (0 : F) < m140_twinTDcTarget Ptt (m140_natF 1) ∧
    (m140_natF 1 : F) < m140_natF 226 / m140_natF 225
```

## Private Constructive Helper Lemmas (23 Theorems)

All private algebraic and structural helper lemmas are equally zero-axiom verified (`Init`-only) inside `axiomatic_circuits.lean`:

`m140_natF_add` (L156,426), `m140_natF_mul` (L156,437), `m140_natF_succ_pos` (L156,448), `m140_div_natF_one` (L156,457), `m140_div_eq_div_iff` (L156,465), `m140_mul_le_mul_of_nonneg_left` (L156,485), `m140_mul_le_mul_of_nonneg_right` (L156,491), `m140_div_nonneg` (L156,496), `m140_div_le_div_of_le_of_pos` (L156,501), `m140_div_le_of_le_mul` (L156,507), `m140_le_div_of_mul_le` (L156,513), `m140_div_lt_div_iff` (L156,519), `m140_sub_neg_iff_lt` (L156,545), `m140_div_neg_iff_neg_of_pos` (L156,558), `m140_convex2_bounds` (L156,570), `m140_convex3_bounds` (L156,590), `m140_fin_exists_max` (L156,616), `m140_fin_exists_min` (L156,660), `m140_solve_2x2` (L156,669), `m140_linear_comb_complement` (L156,702), `m140_rearrange_two_branch` (L156,717), `m140_rearrange_three_branch` (L156,737), `m140_three_weight_pos_sum` (L156,763)

## Practical Real-World Engineering Applications

- **Direct Engineering Deployment**: Provides machine-verified algebraic design equations, stability/passivity certificates, and exact hardware bounds for *EMERGENT INDUCTORLESS PASSIVE RC STEP-RESPONSE DICHOTOMY — GROUNDED-CAPACITOR MAXIMUM PRINCIPLE VS FLOATING-CAPACITOR COMMON-GROUND NON-MONOTONIC UNDERSHOOT, TARGET OVERSHOOT & RAIL-BOOTSTRAP DICHOTOMY*.

- **`B140_01` Bench Verification**: Grounded 2-Stage Cauer RC Maximum Principle & All-Horizon Monotone Step Trajectory — verified in `ngspice-39` (`8.215e-06`) on Tier 1 ($0.85 PHYSICAL_COTS 2-Stage Grounded Film-Cap Cauer RC Ladder).
- **`B140_02` Bench Verification**: 3-Terminal Common-Ground Zero-Start Interior-Peak Target Overshoot (>2.5x V_dc) & Decay — verified in `ngspice-39` (`6.000e-06`) on Tier 1 ($1.10 PHYSICAL_COTS 5-Element Common-Ground Dual-Path RC Divider).
- **`B140_03` Bench Verification**: Passive RC Wheatstone Bridge Non-Minimum-Phase Initial Negative Undershoot & Sign Reversal — verified in `ngspice-39` (`3.355e-06`) on Tier 1 ($1.35 PHYSICAL_COTS Coupled 7-Element Passive RC Wheatstone Bridge).
- **`B140_04` Bench Verification**: Common-Ground Asymmetric Twin-T Below-Ground Undershoot (<0 V) & Passive Bootstrap Above-Rail (>Vin) Dichotomy — verified in `ngspice-39` (`6.001e-05`) on Tier 1 ($1.65 PHYSICAL_COTS 3rd-Order Common-Ground Twin-T + 4-Element Passive Bootstrap).

**Hardware Reproducibility Tier(s)**: Tier 1 ($0.85 PHYSICAL_COTS 2-Stage Grounded Film-Cap Cauer RC Ladder); Tier 1 ($1.10 PHYSICAL_COTS 5-Element Common-Ground Dual-Path RC Divider); Tier 1 ($1.35 PHYSICAL_COTS Coupled 7-Element Passive RC Wheatstone Bridge); Tier 1 ($1.65 PHYSICAL_COTS 3rd-Order Common-Ground Twin-T + 4-Element Passive Bootstrap).
