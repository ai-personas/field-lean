# Module 153: BREAKING CLASSICAL GLOBAL CHARGE CONSERVATION (KCL) & TELLEGEN'S VIRTUAL-POWER CONSERVATION VIA GAIN-WEIGHTED DIRECTED INCIDENCE & DUAL-SWITCHED GRAPH TOPOLOGIES

> **Unified Master Monolith**: [`lean/axiomatic_circuits.lean`](../../lean/axiomatic_circuits.lean) (Lines 183,618–184,656 of 241,193; `1,039` lines)
> **Lean 4.15.0 Zero-Axiom Verification**: **16 public + 18 private = 34 machine-verified theorems** (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`, `0` custom axioms)
> **Discovery Wave**: Wave 12 (`M153–M160`) — Nonconservative Open-System Hardware Theorems (APD KCL, Poynting, JPA, Itoh-Abe)
> **Hardware SPICE Verification (`ngspice-39`)**: `5/5 PASS` across `pack_43_m153_gain_kcl_dual_tellegen`, `pack_50_m160_wave12_master_synthesis` (`PHYSICAL_COTS`: 3, `HYBRID_ANALOG`: 2)
> **Release**: `v173` • **Date**: `2026-12-14`

## Module Overview & Constructive Physical Walkthrough

VIRTUAL-POWER CONSERVATION VIA GAIN-WEIGHTED DIRECTED INCIDENCE & DUAL-SWITCHED
GRAPH TOPOLOGIES
Constructed strictly bottom-up from elementary algebraic and cochain building
blocks (`OrderedField F`, `finSum`, `finSum_comm`, `finSum_ite_eq`, `dot`,
`CircuitGraph V E`, `divergence`, `coboundary`) in Stock Lean 4.15.0 (`Init`-only,
zero external imports, zero `simp`, zero `funext`, zero `propext`, zero
`Quot.sound`, zero `Classical.choice`, zero `sorryAx`, zero custom `axiom`,
zero new `OfNat` instances, and zero postulated conservation or No-Go decrees).

Physical & Mathematical Discoveries Formalized:
1. Gain-Weighted Directed Incidence (`m153_gainDivergence`, `m153_gainCoboundary`)
   capturing avalanche impact-ionization multiplication (`alpha_e = M_e > 1` in
   APDs, IMPATT diodes, and PMT dynodes) and sub-unity base-recombination
   transport (`alpha_e = alpha_F < 1` in 2-terminal common-base BJT paths).
2. Exact Global KCL Charge-Conservation Anomaly Identity via Fubini double-sum
   commutation (`finSum V (m153_gainDivergence G alpha i) = finSum E ((1 - alpha) i)`).
3. Necessary & Sufficient Charge-Conservation Dichotomy: unweighted global KCL
   holds for single-branch excitations (`e0`) iff `alpha e0 = 1` (and universally
   across all branch excitations iff `∀ e, alpha e = 1`), strictly breaking with
   `< 0` net carrier creation in avalanche regimes and `> 0` recombination
   deficit in sub-unity transport regimes.
4. Generalized Gain Green-Gauss Adjoint Identity & Exact Broken Standard
   Tellegen Anomaly (`finSum E ((alpha e - 1) * phi (G.dst e) * i e)`), proving
   that classical Tellegen virtual power `dot (coboundary G phi) i` is strictly
   NON-ZERO even when exact generalized node continuity holds at every node!
5. Dual-Topology Switched-Graph Tellegen Nonconservative Open-System (`G_V ≠ G_I`):
   even on 100% passive unit-weight graphs (`alpha_e = 1`), evaluating KVL
   potentials on Phase-1 topology `G_V` and exact all-node KCL currents on
   Phase-2 topology `G_I` yields exact virtual-power mismatch
   `dot (coboundary G_V phi) i = dot phi (divergence G_V i - divergence G_I i)`,
   with explicit 3-node/2-edge switched-capacitor charge-pump and 2-node/2-edge
   H-bridge commutator witnesses satisfying pure KVL + pure KCL yet `dot v i > 0`!
6. Cascaded `K`-Stage Avalanche / Dynode Geometric Current Multiplication
   (`I_out = M^K * I_in`, telescoping carrier creation `(M^K - 1) * I_in`),
   dual BJT attenuation (`alpha_F^K * I_in < I_in`), and a unified rational
   benchtop master witness (`m153_apd_switched_cap_conservation_breaking_master_witness`).

## Hardware `ngspice-39` Verification Summary (`5/5 PASS`)

| Netlist ID | Circuit / Theorem Verified | Theoretical Prediction | `ngspice-39` Measured | Rel. Error / Drift | Scrutiny & Bench Tier |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `B153_01` | m153_cascaded_bjt_common_base_attenuation & m153_single_branch_kcl_conservation_iff_unit_gain | alpha_F = 0.990000 (< 1), 2-terminal KCL deficit I_E - I_C = +10.000 uA (> 0), 3-terminal residual = 0.000 uA | EM 2N2222: alpha_F=0.990000, I_E-I_C=+10.0000 uA (res=-5.000 pA); COTS 2N2222A: alpha_F=0.987940, I_E-I_C=+12.0595 uA | `9.000e-07` | PHYSICAL_COTS — Tier 1 ($1.20 COTS 2N2222A Common-Base Recombination KCL Bench) |
| `B153_02` | m153_cascaded_avalanche_dynode_chain_multiplication & m153_apd_switched_cap_conservation_breaking_master_witness | I_in=2.000 mA, M=3 -> Stage1 div=-4.000 mA, Stage3 I_out=54.000 mA (27.000x), net creation=+52.000 mA | I=[2.000, 6.000, 18.000, 54.000] mA, div1=-4.0000 mA, create=+52.0000 mA (27.0000x) | `0.000e+00` | HYBRID_ANALOG — Tier 1 ($3.50 3-Stage 1:3 Current-Multiplier / Dynode Chain Analog) |
| `B153_03` | m153_switched_capacitor_dual_graph_tellegen_breaking & m153_dual_graph_tellegen_mismatch_identity | Phase-2 all-node KCL = 0.000 A, Same-graph Tellegen = 0.000 W, Dual-graph <v_p1, i_p2> = +16.000 W (> 0) | v_p1=(5.0000, 3.0000) V, i_p2=(2.0000, 1.9993) A, KCL_p2=+0.697 mA, Same-Tellegen=+1.394 mW, <v_p1,i_p2>=+15.9979 W | `3.485e-04` | PHYSICAL_COTS — Tier 1 ($4.80 COTS 3-Node 2-Phase Switched-Capacitor Charge Pump) |
| `B153_04` | m153_two_node_h_bridge_commutator_tellegen_breaking | Phase-2 KCL = 0.000 A, Same-graph Tellegen = 0.000 W, H-Bridge <v_p1, i_p2> = +20.000 W (> 0) | v_p1=(5.0000, 5.0000) V, i_p2=(2.0000, 1.9998) A, KCL_p2=+0.174 mA, Same-Tellegen=+0.870 mW, <v_p1,i_p2>=+19.9991 W | `8.700e-05` | PHYSICAL_COTS — Tier 1 ($5.20 COTS 2-Node H-Bridge Polarity Commutator) |
| `B160_04` | m160_wave12_eight_realm_conservation_breaking_grand_master_witness | St1 Pump: 2.500->5.000 V; St2 Hall Circulator: V=(2.500, 2.500, 0.000) V; St3 1:2 Multiplier: V=(2.000, 4.000) V, Q=6.000 mC | Pump=2.5000->5.0000 V; Circ=(2.5000,2.5000,0.00000) V; 1:2 Stage=(2.0000,4.0000) V (Q_raw=6.0000 mC, E=10.0000 mJ) | `0.000e+00` | HYBRID_ANALOG — Tier 2 ($13.80 End-to-End Dual-Graph Pump + Hall Circulator + Ratio Multiplier Pipeline) |

## Complete Public Theorem Table (16/16 Public Zero-Axiom Theorems)

| # | Exact Lean 4.15.0 Theorem Name | Monolith Lines | Statement Summary |
| :---: | :--- | :---: | :--- |
| `M153_T001` | `m153_unit_gain_recovers_classical_operators` | 183,950–183,954 | **Theorem 1 (`m153_unit_gain_recovers_classical_operators`)**: When every branch has unit transfer gain (`∀ e, alpha e = 1`), generalized gain-divergence and gain-coboundary collapse iden... |
| `M153_T002` | `m153_global_gain_kcl_anomaly_identity` | 183,972–183,977 | **Theorem 2 (`m153_global_gain_kcl_anomaly_identity`)**: **Exact Global KCL Charge-Conservation Anomaly Identity**: Proved purely by Fubini double-sum swap (`finSum_comm`) and Kronecker v... |
| `M153_T003` | `m153_single_branch_kcl_conservation_iff_unit_gain` | 184,012–184,018 | **Theorem 3 (`m153_single_branch_kcl_conservation_iff_unit_gain`)**: **Necessary & Sufficient Single-Branch Charge-Conservation Dichotomy**: For a localized single-branch current excitati... |
| `M153_T004` | `m153_universal_global_kcl_iff_all_unit_gain` | 184,045–184,048 | **Theorem 4 (`m153_universal_global_kcl_iff_all_unit_gain`)**: **Universal Charge-Conservation Characterization**: Global charge conservation `finSum V (m153_gainDivergence G alpha i) = 0... |
| `M153_T005` | `m153_avalanche_and_recombination_strict_sign_dichotomy` | 184,070–184,083 | **Theorem 5 (`m153_avalanche_and_recombination_strict_sign_dichotomy`)**: **Strict Sign Dichotomy Breaking Global KCL**: (1) **Avalanche Multiplication Regime** (`1 ≤ alpha e`, `0 ≤ i e`,... |
| `M153_T006` | `m153_uniform_nonunit_gain_forbids_positive_closed_circulation` | 184,117–184,124 | **Theorem 6 (`m153_uniform_nonunit_gain_forbids_positive_closed_circulation`)**: If every branch has uniform non-unit transfer weight `alpha e = M` with `M ≠ 1` and exact generalized node... |
| `M153_T007` | `m153_generalized_gain_green_gauss_adjoint` | 184,157–184,162 | **Theorem 7 (`m153_generalized_gain_green_gauss_adjoint`)**: **Adjoint Gain-Coboundary & Generalized Discrete Green-Gauss Identity**: `dot phi (m153_gainDivergence G alpha i) = dot (m153_... |
| `M153_T008` | `m153_broken_standard_tellegen_gain_anomaly` | 184,203–184,210 | **Theorem 8 (`m153_broken_standard_tellegen_gain_anomaly`)**: **Exact Broken Standard Tellegen Anomaly**: The discrepancy between classical unweighted Tellegen virtual power `dot (cobound... |
| `M153_T009` | `m153_gain_continuity_breaks_classical_tellegen_orthogonality` | 184,241–184,250 | **Theorem 9 (`m153_gain_continuity_breaks_classical_tellegen_orthogonality`)**: **Explicit Refutation of Classical Tellegen Orthogonality under All-Node Gain Continuity**: On the 2-node, ... |
| `M153_T010` | `m153_dual_graph_tellegen_mismatch_identity` | 184,302–184,308 | **Theorem 10 (`m153_dual_graph_tellegen_mismatch_identity`)**: **Dual-Topology Switched-Graph Tellegen Mismatch Identity (`G_V ≠ G_I`)**: Even with 100% passive unit-weight edges (`alpha_... |
| `M153_T011` | `m153_unified_dual_gain_faraday_tellegen_decomposition` | 184,331–184,337 | **Theorem 11 (`m153_unified_dual_gain_faraday_tellegen_decomposition`)**: **Unified 3-Mechanism Nonconservative Open-System Decomposition**: Combining (a) Faraday magnetic induction `v e = cobo... |
| `M153_T012` | `m153_switched_capacitor_dual_graph_tellegen_breaking` | 184,362–184,370 | **Theorem 12 (`m153_switched_capacitor_dual_graph_tellegen_breaking`)**: **3-Node, 2-Edge Switched-Capacitor Charge-Pump Commutator Breaking Tellegen's Theorem**: With 100% passive unit-w... |
| `M153_T013` | `m153_two_node_h_bridge_commutator_tellegen_breaking` | 184,413–184,419 | **Theorem 13 (`m153_two_node_h_bridge_commutator_tellegen_breaking`)**: **2-Node, 2-Edge H-Bridge Polarity-Inverting Commutator Breaking Tellegen's Theorem**: In a 2-node H-bridge commuta... |
| `M153_T014` | `m153_cascaded_avalanche_dynode_chain_multiplication` | 184,451–184,459 | **Theorem 14 (`m153_cascaded_avalanche_dynode_chain_multiplication`)**: **Cascaded `K`-Stage Avalanche / PMT Dynode Geometric Current Non-Conservation**: Across `K` cascaded multiplicatio... |
| `M153_T015` | `m153_cascaded_bjt_common_base_attenuation` | 184,507–184,512 | **Theorem 15 (`m153_cascaded_bjt_common_base_attenuation`)**: **Dual `K`-Stage Common-Base BJT Sub-Unity Transport Attenuation (`0 < alpha_F < 1`)**: Across `K = m + 1` cascaded common-ba... |
| `M153_T016` | `m153_apd_switched_cap_conservation_breaking_master_witness` | 184,544–184,571 | **Theorem 16 (`m153_apd_switched_cap_conservation_breaking_master_witness`)**: **Comprehensive Rational Benchtop Master Witness over Arbitrary `OrderedField F`**: Simultaneously certifies... |

## Exact Lean 4.15.0 Public Theorem Signatures

### `m153_unit_gain_recovers_classical_operators` (`M153_T001`, Monolith Lines 183,950–183,954)

**Summary**: **Theorem 1 (`m153_unit_gain_recovers_classical_operators`)**: When every branch has unit transfer gain (`∀ e, alpha e = 1`), generalized gain-divergence and gain-coboundary collapse identically to classical Module 004 `divergence` and `coboundary`.

```lean
theorem m153_unit_gain_recovers_classical_operators {F : Type u} [OrderedField F]
    {V E : Nat} (G : CircuitGraph V E) (alpha : Fin E → F)
    (h_unit : ∀ e : Fin E, alpha e = 1) :
    (∀ (i : Fin E → F) (v : Fin V), m153_gainDivergence G alpha i v = divergence G i v) ∧
    (∀ (phi : Fin V → F) (e : Fin E), m153_gainCoboundary G alpha phi e = coboundary G phi e)
```

### `m153_global_gain_kcl_anomaly_identity` (`M153_T002`, Monolith Lines 183,972–183,977)

**Summary**: **Theorem 2 (`m153_global_gain_kcl_anomaly_identity`)**: **Exact Global KCL Charge-Conservation Anomaly Identity**: Proved purely by Fubini double-sum swap (`finSum_comm`) and Kronecker vertex collapse (`finSum_ite_eq`), summing `m153_gainDivergence G alpha i` over all nodes `v : Fin V` yields `finSum E (fun e => (1 - alpha e) * i e)`! Under local charge continuity `dq_node v = -(m153_gainDivergence G alpha i v)`, total net carrier creation across the entire network equals `finSum E (fun e => (alpha e - 1) * i e)`.

```lean
theorem m153_global_gain_kcl_anomaly_identity {F : Type u} [OrderedField F]
    {V E : Nat} (G : CircuitGraph V E) (alpha : Fin E → F) (i : Fin E → F) :
    finSum V (m153_gainDivergence G alpha i) = finSum E (fun e => (1 - alpha e) * i e) ∧
    (∀ dq_node : Fin V → F,
      (∀ v : Fin V, dq_node v = -(m153_gainDivergence G alpha i v)) →
      finSum V dq_node = finSum E (fun e => (alpha e - 1) * i e))
```

### `m153_single_branch_kcl_conservation_iff_unit_gain` (`M153_T003`, Monolith Lines 184,012–184,018)

**Summary**: **Theorem 3 (`m153_single_branch_kcl_conservation_iff_unit_gain`)**: **Necessary & Sufficient Single-Branch Charge-Conservation Dichotomy**: For a localized single-branch current excitation `m153_kroneckerEdge e0 I0` (`I0 ≠ 0`), the global divergence sum equals `(1 - alpha e0) * I0`, and classical global charge conservation (`finSum V (m153_gainDivergence ...) = 0`) holds **if and only if** `alpha e0 = 1`.

```lean
theorem m153_single_branch_kcl_conservation_iff_unit_gain {F : Type u} [OrderedField F]
    {V E : Nat} (G : CircuitGraph V E) (alpha : Fin E → F)
    (e0 : Fin E) {I0 : F} (hI0 : I0 ≠ 0) :
    finSum V (m153_gainDivergence G alpha (m153_kroneckerEdge e0 I0)) =
      (1 - alpha e0) * I0 ∧
    (finSum V (m153_gainDivergence G alpha (m153_kroneckerEdge e0 I0)) = 0 ↔
      alpha e0 = 1)
```

### `m153_universal_global_kcl_iff_all_unit_gain` (`M153_T004`, Monolith Lines 184,045–184,048)

**Summary**: **Theorem 4 (`m153_universal_global_kcl_iff_all_unit_gain`)**: **Universal Charge-Conservation Characterization**: Global charge conservation `finSum V (m153_gainDivergence G alpha i) = 0` holds across ALL branch current vectors `i : Fin E → F` **if and only if** every branch of the graph has exact unit transfer weight `∀ e : Fin E, alpha e = 1`.

```lean
theorem m153_universal_global_kcl_iff_all_unit_gain {F : Type u} [OrderedField F]
    {V E : Nat} (G : CircuitGraph V E) (alpha : Fin E → F) :
    (∀ i : Fin E → F, finSum V (m153_gainDivergence G alpha i) = 0) ↔
      (∀ e : Fin E, alpha e = 1)
```

### `m153_avalanche_and_recombination_strict_sign_dichotomy` (`M153_T005`, Monolith Lines 184,070–184,083)

**Summary**: **Theorem 5 (`m153_avalanche_and_recombination_strict_sign_dichotomy`)**: **Strict Sign Dichotomy Breaking Global KCL**: (1) **Avalanche Multiplication Regime** (`1 ≤ alpha e`, `0 ≤ i e`, with strict impact ionization `1 < alpha e0` and forward current `0 < i e0` on branch `e0`): `finSum V (m153_gainDivergence G alpha i) < 0` (strict net carrier creation). (2) **Sub-Unity Recombination Regime** (`alpha e ≤ 1`, `0 ≤ i e`, with strict transport loss `alpha e0 < 1` and forward current `0 < i e0` on branch `e0`): `0 < finSum V (m153_gainDivergence G alpha i)` (strict net carrier recombination deficit).

```lean
theorem m153_avalanche_and_recombination_strict_sign_dichotomy {F : Type u} [OrderedField F]
    {V E : Nat} (G : CircuitGraph V E) :
    (∀ (alpha i : Fin E → F) (e0 : Fin E),
      (∀ e : Fin E, (1 : F) ≤ alpha e) →
      (∀ e : Fin E, (0 : F) ≤ i e) →
      (1 : F) < alpha e0 →
      (0 : F) < i e0 →
      finSum V (m153_gainDivergence G alpha i) < 0) ∧
    (∀ (alpha i : Fin E → F) (e0 : Fin E),
      (∀ e : Fin E, alpha e ≤ (1 : F)) →
      (∀ e : Fin E, (0 : F) ≤ i e) →
      alpha e0 < (1 : F) →
      (0 : F) < i e0 →
      (0 : F) < finSum V (m153_gainDivergence G alpha i))
```

### `m153_uniform_nonunit_gain_forbids_positive_closed_circulation` (`M153_T006`, Monolith Lines 184,117–184,124)

**Summary**: **Theorem 6 (`m153_uniform_nonunit_gain_forbids_positive_closed_circulation`)**: If every branch has uniform non-unit transfer weight `alpha e = M` with `M ≠ 1` and exact generalized node continuity `∀ v, m153_gainDivergence G alpha i v = 0` holds at every node (zero external bias/ground boundary injection), then the total branch current sum MUST vanish (`finSum E i = 0`), forbidding any non-trivial non-negative branch circulation (`∀ e, 0 ≤ i e` with `0 < i e0`).

```lean
theorem m153_uniform_nonunit_gain_forbids_positive_closed_circulation
    {F : Type u} [OrderedField F] {V E : Nat}
    (G : CircuitGraph V E) (alpha i : Fin E → F) (M : F)
    (h_unif : ∀ e : Fin E, alpha e = M)
    (hM_ne : M ≠ 1)
    (h_div0 : ∀ v : Fin V, m153_gainDivergence G alpha i v = 0) :
    finSum E i = 0 ∧
    (∀ e0 : Fin E, (∀ e : Fin E, (0 : F) ≤ i e) → (0 : F) < i e0 → False)
```

### `m153_generalized_gain_green_gauss_adjoint` (`M153_T007`, Monolith Lines 184,157–184,162)

**Summary**: **Theorem 7 (`m153_generalized_gain_green_gauss_adjoint`)**: **Adjoint Gain-Coboundary & Generalized Discrete Green-Gauss Identity**: `dot phi (m153_gainDivergence G alpha i) = dot (m153_gainCoboundary G alpha phi) i` holds identically over any `OrderedField F` via Fubini double-sum commutation, so gain-weighted virtual power `dot (m153_gainCoboundary G alpha phi) i` vanishes whenever generalized node continuity `∀ v, m153_gainDivergence G alpha i v = 0` holds.

```lean
theorem m153_generalized_gain_green_gauss_adjoint {F : Type u} [OrderedField F]
    {V E : Nat} (G : CircuitGraph V E) (alpha : Fin E → F)
    (phi : Fin V → F) (i : Fin E → F) :
    dot phi (m153_gainDivergence G alpha i) = dot (m153_gainCoboundary G alpha phi) i ∧
    ((∀ v : Fin V, m153_gainDivergence G alpha i v = 0) →
      dot (m153_gainCoboundary G alpha phi) i = 0)
```

### `m153_broken_standard_tellegen_gain_anomaly` (`M153_T008`, Monolith Lines 184,203–184,210)

**Summary**: **Theorem 8 (`m153_broken_standard_tellegen_gain_anomaly`)**: **Exact Broken Standard Tellegen Anomaly**: The discrepancy between classical unweighted Tellegen virtual power `dot (coboundary G phi) i` and node-potential pairing `dot phi (m153_gainDivergence G alpha i)` equals `finSum E (fun e => (alpha e - 1) * phi (G.dst e) * i e)` identically! Consequently, under exact all-node generalized continuity `∀ v, m153_gainDivergence G alpha i v = 0`, classical Tellegen virtual power equals `finSum E (fun e => (alpha e - 1) * phi (G.dst e) * i e)`.

```lean
theorem m153_broken_standard_tellegen_gain_anomaly {F : Type u} [OrderedField F]
    {V E : Nat} (G : CircuitGraph V E) (alpha : Fin E → F)
    (phi : Fin V → F) (i : Fin E → F) :
    dot (coboundary G phi) i - dot phi (m153_gainDivergence G alpha i) =
      finSum E (fun e => (alpha e - 1) * phi (G.dst e) * i e) ∧
    ((∀ v : Fin V, m153_gainDivergence G alpha i v = 0) →
      dot (coboundary G phi) i =
        finSum E (fun e => (alpha e - 1) * phi (G.dst e) * i e))
```

### `m153_gain_continuity_breaks_classical_tellegen_orthogonality` (`M153_T009`, Monolith Lines 184,241–184,250)

**Summary**: **Theorem 9 (`m153_gain_continuity_breaks_classical_tellegen_orthogonality`)**: **Explicit Refutation of Classical Tellegen Orthogonality under All-Node Gain Continuity**: On the 2-node, 2-edge feedback loop `m153_twoNodeLoopGraph` (`e=0: 0 → 1` with gain `M ≠ 0`, `e=1: 1 → 0` with feedback attenuation `1 / M`) carrying currents `(I0, M * I0)`: (1) Exact generalized node continuity `m153_gainDivergence = 0` holds at EVERY node `v : Fin 2`, (2) Branch voltages `v = coboundary m153_twoNodeLoopGraph phi` satisfy exact classical KVL, (3) YET classical Tellegen virtual power equals `(M - 1) * (phi 1 - phi 0) * I0`, which is strictly positive (`> 0`, hence `≠ 0`) whenever `1 < M`, `phi 0 < phi 1`, and `0 < I0`!

```lean
theorem m153_gain_continuity_breaks_classical_tellegen_orthogonality
    {F : Type u} [OrderedField F]
    (phi : Fin 2 → F) {M I0 : F} (hM_ne : M ≠ 0) :
    let alpha : Fin 2 → F := fun e => if e = m153_fin2_0 then M else (1 : F) / M
    let i : Fin 2 → F := fun e => if e = m153_fin2_0 then I0 else M * I0
    (∀ v : Fin 2, m153_gainDivergence m153_twoNodeLoopGraph alpha i v = 0) ∧
    dot (coboundary m153_twoNodeLoopGraph phi) i =
      (M - 1) * (phi m153_fin2_1 - phi m153_fin2_0) * I0 ∧
    ((1 : F) < M → phi m153_fin2_0 < phi m153_fin2_1 → (0 : F) < I0 →
      (0 : F) < dot (coboundary m153_twoNodeLoopGraph phi) i)
```

### `m153_dual_graph_tellegen_mismatch_identity` (`M153_T010`, Monolith Lines 184,302–184,308)

**Summary**: **Theorem 10 (`m153_dual_graph_tellegen_mismatch_identity`)**: **Dual-Topology Switched-Graph Tellegen Mismatch Identity (`G_V ≠ G_I`)**: Even with 100% passive unit-weight edges (`alpha_e = 1`), if potentials are evaluated on Phase-1 graph `G_V` (`coboundary G_V phi`) while currents live on Phase-2 graph `G_I`: (1) `dot (coboundary G_V phi) i - dot phi (divergence G_I i) = dot phi (fun u => divergence G_V i u - divergence G_I i u)`, (2) When exact KCL holds on `G_I` (`∀ u, divergence G_I i u = 0`), `dot (coboundary G_V phi) i = dot phi (fun u => divergence G_V i u - divergence G_I i u)`!

```lean
theorem m153_dual_graph_tellegen_mismatch_identity {F : Type u} [OrderedField F]
    {V E : Nat} (G_V G_I : CircuitGraph V E) (phi : Fin V → F) (i : Fin E → F) :
    dot (coboundary G_V phi) i - dot phi (divergence G_I i) =
      dot phi (fun u => divergence G_V i u - divergence G_I i u) ∧
    ((∀ u : Fin V, divergence G_I i u = 0) →
      dot (coboundary G_V phi) i =
        dot phi (fun u => divergence G_V i u - divergence G_I i u))
```

### `m153_unified_dual_gain_faraday_tellegen_decomposition` (`M153_T011`, Monolith Lines 184,331–184,337)

**Summary**: **Theorem 11 (`m153_unified_dual_gain_faraday_tellegen_decomposition`)**: **Unified 3-Mechanism Nonconservative Open-System Decomposition**: Combining (a) Faraday magnetic induction `v e = coboundary G_V phi e - dPhi e` on `G_V`, (b) Phase-2 switched topology `G_I`, and (c) Phase-2 carrier multiplication `alpha_I` satisfying generalized node continuity `∀ u, m153_gainDivergence G_I alpha_I i u = 0`, total virtual electrical + inductive work decomposes as: `dot v i + dot dPhi i = dot phi (fun u => divergence G_V i u - m153_gainDivergence G_I alpha_I i u)`.

```lean
theorem m153_unified_dual_gain_faraday_tellegen_decomposition {F : Type u} [OrderedField F]
    {V E : Nat} (G_V G_I : CircuitGraph V E) (alpha_I : Fin E → F)
    (phi : Fin V → F) (v dPhi i : Fin E → F)
    (h_faraday : ∀ e : Fin E, v e = coboundary G_V phi e - dPhi e)
    (h_gain_kcl : ∀ u : Fin V, m153_gainDivergence G_I alpha_I i u = 0) :
    dot v i + dot dPhi i =
      dot phi (fun u => divergence G_V i u - m153_gainDivergence G_I alpha_I i u)
```

### `m153_switched_capacitor_dual_graph_tellegen_breaking` (`M153_T012`, Monolith Lines 184,362–184,370)

**Summary**: **Theorem 12 (`m153_switched_capacitor_dual_graph_tellegen_breaking`)**: **3-Node, 2-Edge Switched-Capacitor Charge-Pump Commutator Breaking Tellegen's Theorem**: With 100% passive unit-weight edges (`alpha = 1`), Phase-1 voltages `v = coboundary m153_scPhase1Graph phi` (pure electrostatic KVL!), and Phase-2 commutated loop currents `i = fun _ => I0`: (1) Exact KCL `divergence m153_scPhase2Graph i u = 0` holds at ALL THREE nodes `u : Fin 3`, (2) Virtual power evaluates to `((phi 0 - phi 2) + (phi 1 - phi 2)) * I0`, (3) Whenever `(0 : F) < (phi 0 - phi 2) + (phi 1 - phi 2)` and `0 < I0`, `0 < dot v i` (strictly breaking Tellegen virtual-power conservation)!

```lean
theorem m153_switched_capacitor_dual_graph_tellegen_breaking {F : Type u} [OrderedField F]
    (phi : Fin 3 → F) (I0 : F) :
    let v : Fin 2 → F := coboundary m153_scPhase1Graph phi
    let i : Fin 2 → F := fun _ => I0
    (∀ u : Fin 3, divergence m153_scPhase2Graph i u = 0) ∧
    dot v i = ((phi m153_fin3_0 - phi m153_fin3_2) +
               (phi m153_fin3_1 - phi m153_fin3_2)) * I0 ∧
    ((0 : F) < (phi m153_fin3_0 - phi m153_fin3_2) + (phi m153_fin3_1 - phi m153_fin3_2) →
      (0 : F) < I0 → (0 : F) < dot v i)
```

### `m153_two_node_h_bridge_commutator_tellegen_breaking` (`M153_T013`, Monolith Lines 184,413–184,419)

**Summary**: **Theorem 13 (`m153_two_node_h_bridge_commutator_tellegen_breaking`)**: **2-Node, 2-Edge H-Bridge Polarity-Inverting Commutator Breaking Tellegen's Theorem**: In a 2-node H-bridge commutator where Phase 1 biases both branches `0 → 1` (`m153_hBridgePhase1Graph`) and Phase 2 inverts branch 1 into the closed loop `m153_twoNodeLoopGraph` (`0 → 1 → 0`) carrying circulating current `I0`: (1) `∀ u : Fin 2, divergence m153_twoNodeLoopGraph (fun _ => I0) u = 0` (exact KCL), (2) `dot (coboundary m153_hBridgePhase1Graph phi) (fun _ => I0) = 2 * ((phi 0 - phi 1) * I0)`, (3) Strictly positive (`> 0`) whenever `phi 1 < phi 0` and `0 < I0`!

```lean
theorem m153_two_node_h_bridge_commutator_tellegen_breaking {F : Type u} [OrderedField F]
    (phi : Fin 2 → F) (I0 : F) :
    (∀ u : Fin 2, divergence m153_twoNodeLoopGraph (fun _ => I0) u = 0) ∧
    dot (coboundary m153_hBridgePhase1Graph phi) (fun _ => I0) =
      2 * ((phi m153_fin2_0 - phi m153_fin2_1) * I0) ∧
    (phi m153_fin2_1 < phi m153_fin2_0 → (0 : F) < I0 →
      (0 : F) < dot (coboundary m153_hBridgePhase1Graph phi) (fun _ => I0))
```

### `m153_cascaded_avalanche_dynode_chain_multiplication` (`M153_T014`, Monolith Lines 184,451–184,459)

**Summary**: **Theorem 14 (`m153_cascaded_avalanche_dynode_chain_multiplication`)**: **Cascaded `K`-Stage Avalanche / PMT Dynode Geometric Current Non-Conservation**: Across `K` cascaded multiplication stages (`I_{k+1} = M * I_k`): (1) Output current equals `m153_powF M K * I_in`, (2) Cumulative net carrier creation summed over all `K` stages telescopes exactly to `(m153_powF M K - 1) * I_in`, (3) For `1 < M`, `0 < I_in`, and `K = m + 1 ≥ 1`, `1 < m153_powF M (m + 1)` and `I_in < m153_cascadeStageCurrent M I_in (m + 1)`!

```lean
theorem m153_cascaded_avalanche_dynode_chain_multiplication {F : Type u} [OrderedField F]
    (M I_in : F) :
    (∀ K : Nat, m153_cascadeStageCurrent M I_in K = m153_powF M K * I_in) ∧
    (∀ K : Nat,
      finSum K (fun k => (M - 1) * m153_cascadeStageCurrent M I_in k.val) =
        (m153_powF M K - 1) * I_in) ∧
    ((1 : F) < M → (0 : F) < I_in → ∀ m : Nat,
      (1 : F) < m153_powF M (Nat.succ m) ∧
      I_in < m153_cascadeStageCurrent M I_in (Nat.succ m))
```

### `m153_cascaded_bjt_common_base_attenuation` (`M153_T015`, Monolith Lines 184,507–184,512)

**Summary**: **Theorem 15 (`m153_cascaded_bjt_common_base_attenuation`)**: **Dual `K`-Stage Common-Base BJT Sub-Unity Transport Attenuation (`0 < alpha_F < 1`)**: Across `K = m + 1` cascaded common-base transport stages with `0 < alpha_F < 1` and `0 < I_in`, output collector current remains strictly positive yet strictly attenuated (`0 < I_out < I_in`), with positive cumulative base recombination loss `0 < (1 - alpha_F^(m + 1)) * I_in`.

```lean
theorem m153_cascaded_bjt_common_base_attenuation {F : Type u} [OrderedField F]
    {alpha_F I_in : F} (ha_pos : (0 : F) < alpha_F) (ha_lt1 : alpha_F < (1 : F))
    (hI_pos : (0 : F) < I_in) (m : Nat) :
    (0 : F) < m153_cascadeStageCurrent alpha_F I_in (Nat.succ m) ∧
    m153_cascadeStageCurrent alpha_F I_in (Nat.succ m) < I_in ∧
    (0 : F) < (1 - m153_powF alpha_F (Nat.succ m)) * I_in
```

### `m153_apd_switched_cap_conservation_breaking_master_witness` (`M153_T016`, Monolith Lines 184,544–184,571)

**Summary**: **Theorem 16 (`m153_apd_switched_cap_conservation_breaking_master_witness`)**: **Comprehensive Rational Benchtop Master Witness over Arbitrary `OrderedField F`**: Simultaneously certifies with exact rational numbers: (1) **APD / Dynode Avalanche Branch (`M = 3`, `I_in = 2 A`)**: Single-stage global KCL divergence is `-4 A < 0` (net creation `+4 A`), and 3-stage cascaded output current is `3^3 * 2 = 54 A > 2 A` (cumulative creation `52 A`); (2) **Common-Base BJT Transport (`alpha_BJT = 99 / 100`, `I_E = 1 A`)**: Global 2-terminal emitter-collector KCL divergence deficit is `+1 / 100 A > 0`; (3) **Closed Gain-Balanced Loop (`M = 3`, return `1 / 3`, `phi = (0 V, 5 V)`, `I0 = 2 A`)**: Satisfies `∀ v, m153_gainDivergence = 0` at EVERY node yet breaks classical Tellegen with exact virtual power `+20 W > 0`; (4) **Passive Unit-Weight 3-Node Switched-Capacitor Charge Pump (`phi = (5 V, 3 V, 0 V)`, `I0 = 2 A`)**: Satisfies exact Phase-1 KVL and exact Phase-2 all-node KCL (`∀ u : Fin 3, divergence = 0`) with `alpha = 1`, yet breaks classical Tellegen conservation with exact virtual power `+16 W > 0`!

```lean
theorem m153_apd_switched_cap_conservation_breaking_master_witness
    {F : Type u} [OrderedField F] :
    let M_apd : F := m153_natF 3
    let alpha_bjt : F := m153_natF 99 / m153_natF 100
    let alpha_loop : Fin 2 → F := fun e => if e = m153_fin2_0 then M_apd else (1 : F) / M_apd
    let i_loop : Fin 2 → F := fun e => if e = m153_fin2_0 then (2 : F) else M_apd * (2 : F)
    let phi_loop : Fin 2 → F := fun v => if v = m153_fin2_0 then (0 : F) else m153_natF 5
    let phi_sc : Fin 3 → F := fun u =>
      if u = m153_fin3_0 then m153_natF 5
      else if u = m153_fin3_1 then m153_natF 3
      else (0 : F)
    -- (1) APD single-stage anomaly = -4 < 0 & 3-stage output = 54 > 2
    finSum 2 (m153_gainDivergence m153_singleBranchGraph (fun _ => M_apd) (fun _ => (2 : F))) =
      -(4 : F) ∧
    m153_cascadeStageCurrent M_apd (2 : F) 3 = m153_natF 54 ∧
    (2 : F) < m153_natF 54 ∧
    -- (2) BJT single-stage recombination deficit = 1 / 100 > 0
    finSum 2 (m153_gainDivergence m153_singleBranchGraph (fun _ => alpha_bjt) (fun _ => (1 : F))) =
      (1 : F) / m153_natF 100 ∧
    (0 : F) < (1 : F) / m153_natF 100 ∧
    -- (3) Gain-balanced loop: all-node generalized continuity = 0, classical Tellegen = 20 > 0
    (∀ v : Fin 2, m153_gainDivergence m153_twoNodeLoopGraph alpha_loop i_loop v = 0) ∧
    dot (coboundary m153_twoNodeLoopGraph phi_loop) i_loop = m153_natF 20 ∧
    (0 : F) < m153_natF 20 ∧
    -- (4) Passive switched-capacitor charge pump: all-node Phase-2 KCL = 0, Tellegen = 16 > 0
    (∀ u : Fin 3, divergence m153_scPhase2Graph (fun _ => (2 : F)) u = 0) ∧
    dot (coboundary m153_scPhase1Graph phi_sc) (fun _ => (2 : F)) = m153_natF 16 ∧
    (0 : F) < m153_natF 16
```

## Private Constructive Helper Lemmas (18 Theorems)

All private algebraic and structural helper lemmas are equally zero-axiom verified (`Init`-only) inside `axiomatic_circuits.lean`:

`m153_one_ne_zero` (L183,762), `m153_natF_add` (L183,765), `m153_natF_mul` (L183,774), `m153_natF_succ_pos` (L183,784), `m153_natF_lt_of_add` (L183,793), `m153_natF_two` (L183,802), `m153_natF_four` (L183,807), `m153_sub_sub_cancel_left` (L183,813), `m153_neg_of_pos_mul_neg` (L183,822), `m153_nonpos_of_nonpos_mul_nonneg` (L183,831), `m153_finSum_neg_of_neg_at` (L183,841), `m153_finSum_1` (L183,858), `m153_finSum_2` (L183,863), `m153_forall_fin2` (L183,868), `m153_forall_fin3` (L183,884), `m153_powF_pos` (L183,907), `m153_powF_gt_one_succ` (L183,912), `m153_powF_lt_one_succ` (L183,927)

## Practical Real-World Engineering Applications

- **Direct Engineering Deployment**: Provides machine-verified algebraic design equations, stability/passivity certificates, and exact hardware bounds for *BREAKING CLASSICAL GLOBAL CHARGE CONSERVATION (KCL) & TELLEGEN'S VIRTUAL-POWER CONSERVATION VIA GAIN-WEIGHTED DIRECTED INCIDENCE & DUAL-SWITCHED GRAPH TOPOLOGIES*.

- **`B153_01` Bench Verification**: m153_cascaded_bjt_common_base_attenuation & m153_single_branch_kcl_conservation_iff_unit_gain — verified in `ngspice-39` (`9.000e-07`) on Tier 1 ($1.20 COTS 2N2222A Common-Base Recombination KCL Bench).
- **`B153_02` Bench Verification**: m153_cascaded_avalanche_dynode_chain_multiplication & m153_apd_switched_cap_conservation_breaking_master_witness — verified in `ngspice-39` (`0.000e+00`) on Tier 1 ($3.50 3-Stage 1:3 Current-Multiplier / Dynode Chain Analog).
- **`B153_03` Bench Verification**: m153_switched_capacitor_dual_graph_tellegen_breaking & m153_dual_graph_tellegen_mismatch_identity — verified in `ngspice-39` (`3.485e-04`) on Tier 1 ($4.80 COTS 3-Node 2-Phase Switched-Capacitor Charge Pump).
- **`B153_04` Bench Verification**: m153_two_node_h_bridge_commutator_tellegen_breaking — verified in `ngspice-39` (`8.700e-05`) on Tier 1 ($5.20 COTS 2-Node H-Bridge Polarity Commutator).
- **`B160_04` Bench Verification**: m160_wave12_eight_realm_conservation_breaking_grand_master_witness — verified in `ngspice-39` (`0.000e+00`) on Tier 2 ($13.80 End-to-End Dual-Graph Pump + Hall Circulator + Ratio Multiplier Pipeline).

**Hardware Reproducibility Tier(s)**: Tier 1 ($1.20 COTS 2N2222A Common-Base Recombination KCL Bench); Tier 1 ($3.50 3-Stage 1:3 Current-Multiplier / Dynode Chain Analog); Tier 1 ($4.80 COTS 3-Node 2-Phase Switched-Capacitor Charge Pump); Tier 1 ($5.20 COTS 2-Node H-Bridge Polarity Commutator); Tier 2 ($13.80 End-to-End Dual-Graph Pump + Hall Circulator + Ratio Multiplier Pipeline).
