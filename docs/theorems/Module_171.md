# Module 171: SPATIAL AI-VPD COUPLED-MAGNETIC NON-CONTROLLABILITY TRILEMMA, SC-TLVR HYBRID CAPACITIVE PRE-DIVISION QUADRANT RESTORATION, LOSSY-INVARIANT CLAMPED-POTENTIAL TELLEGEN UNIVERSAL HYBRID REACTIVE-ENERGY LOWER BOUND & CONTINUOUS-M BOUND-SATURATING HYBRID BUCK

> **Unified Master Monolith**: [`lean/axiomatic_circuits.lean`](../../lean/axiomatic_circuits.lean) (Lines 228,399–231,075 of 241,193; `2,677` lines)  
> **Lean 4.15.0 Zero-Axiom Verification**: **13 public + 22 private = 35 machine-verified theorems** (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`, `0` custom axioms)  
> **Discovery Wave**: Wave 13 (`M161–M172`) — Standout 100% COTS Circuit Breakthroughs (Marx-Farey Zeno, Galois Gap, Electrostatic Catalysis, VPD TLVR)  
> **Hardware SPICE Verification (`ngspice-39`)**: `4/4 PASS` across `pack_61_m171_spatial_vpd_tlvr_hybrid_bound` (`PHYSICAL_COTS`: 4)  
> **Release**: `v173` • **Date**: `2026-12-14`

## Module Overview & Constructive Physical Walkthrough

SC-TLVR HYBRID CAPACITIVE PRE-DIVISION QUADRANT RESTORATION, LOSSY-INVARIANT
CLAMPED-POTENTIAL TELLEGEN UNIVERSAL HYBRID REACTIVE-ENERGY LOWER BOUND &
CONTINUOUS-M BOUND-SATURATING HYBRID BUCK
Constructed strictly bottom-up from raw elementary circuit building blocks
(microscopic `(N + 1)`-branch coupled TLVR flux-linkage equations, finite-graph
incidence `divergence` / `coboundary` emergent Tellegen orthogonality, and
periodic reactive charge / volt-second balances) over an arbitrary
`OrderedField F` (`Init`-only, zero external imports, zero custom axioms, zero
`propext`, zero `Quot.sound`, zero `Classical.choice`, zero `sorryAx`).

## Hardware `ngspice-39` Verification Summary (`4/4 PASS`)

| Netlist ID | Circuit / Theorem Verified | Theoretical Prediction | `ngspice-39` Measured | Rel. Error / Drift | Scrutiny & Bench Tier |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `B171_01` | 4-Phase 12V-to-0.75V Spatial AI-VPD TLVR Uncontrollable Upward Idle-Tile Current Runaway (rho=2077/277 > rho_max=4/3) | di1/dt=+166.91 A/us, di_idle/dt=+89.49 A/us (>0 runaway), di_sec/dt=-97.47 A/us | di1/dt=+164.78 A/us, di_idle/dt=+87.54 A/us (5.59->29.23 A, Vtile2_pk=0.7836 V), di_sec/dt=-95.68 A/us | `2.177e-02` | PHYSICAL_COTS — Tier 1 ($14.50 COTS Discrete TrenchFETs + Coupled Planar Inductors + 47uF/220uF MLCCs) |
| `B171_02` | K=4 Capacitive-Predivided SC-TLVR Quadrant Restoration (di_idle <= -Vout/L_DM < 0) & Full rho-Fold Common-Mode Speedup | Veff=3.000 V, di1/dt=+14.52 A/us, di_idle/dt<=-4.84 A/us (<0), CM speedup=7.498x | Veff=2.9989 V, di1/dt=+14.15 A/us, di_idle/dt=-5.16 A/us, CM=+107.51 vs +14.44 A/us (7.444x) | `2.510e-02` | PHYSICAL_COTS — Tier 1 ($14.50 COTS Discrete TrenchFETs + Coupled Planar Inductors + 47uF/220uF MLCCs) |
| `B171_03` | K=4 12V-to-2V Series-Charge / Parallel-Return Hybrid Buck Self-Balancing, Bound Saturation & 4.91x Magnetic Compression | Vc1..4=2.00 V, IL=4.00 A (vs 12.0 A Buck), E_L=8.00 vs 40.00 uJ (5.00x cut), E_C+E_L=(Vin-Vout)*Qin | Vc=[1.9867..1.9868] V, IL=3.923 vs 11.947 A, E_L=8.11 vs 39.86 uJ (4.91x, 8.34x pk 0.5*L*I^2), E_tot=39.26 uJ | `1.928e-02` | PHYSICAL_COTS — Tier 1 ($14.50 COTS Discrete TrenchFETs + Coupled Planar Inductors + 47uF/220uF MLCCs) |
| `B171_04` | Lossy-Invariant Clamped-Tellegen Reactive-Throughput Audit: K=4 Hybrid Buck Saturation vs FCML-3 & SEPIC Excess Recirculation | E/(Pout*Ts) @ M=1/6: Hybrid Buck=0.8333 (bound), FCML-3=1.1667 (+1/3 waste), SEPIC=1.8571 (+43/42 waste) | E/(Pout*Ts): Hybrid=0.8555 (39.2>=38.2 uJ), FCML-3=1.1833 (55.3>38.9 uJ), SEPIC=1.8741 (92.1>40.8 uJ) | `2.665e-02` | PHYSICAL_COTS — Tier 1 ($14.50 COTS Discrete TrenchFETs + Coupled Planar Inductors + 47uF/220uF MLCCs) |

## Complete Public Theorem Table (13/13 Public Zero-Axiom Theorems)

| # | Exact Lean 4.15.0 Theorem Name | Monolith Lines | Statement Summary |
| :---: | :--- | :---: | :--- |
| `M171_T001` | `m171_tlvr_microscopic_flux_elimination_and_fom` | 228,796–228,812 | **Theorem 1 (`m171_tlvr_microscopic_flux_elimination_and_fom`)**: From raw microscopic `(N + 1)`-branch coupled TLVR flux-linkage equations across `n` phases (`v k = (L_m + L_lk) * di k +... |
| `M171_T002` | `m171_sn_symmetric_vpd_idle_slew_and_runaway_iff` | 228,983–229,001 | **Theorem 2 (`m171_sn_symmetric_vpd_idle_slew_and_runaway_iff`)**: In ANY `S_N`-symmetric passive reciprocal `n`-phase coupled-magnetic array (`di k = v_cm / L_CM + (v k - v_cm) / L_DM` w... |
| `M171_T003` | `m171_single_tile_clamped_slew_choke_collapse` | 229,137–229,151 | **Theorem 3 (`m171_single_tile_clamped_slew_choke_collapse`)**: In an `S_N`-symmetric coupled-magnetic VPD array (`1 < N`, `0 < L_CM < L_DM`, `rho = L_DM / L_CM > 1`), if the `N - 1` idle... |
| `M171_T004` | `m171_sc_tlvr_capacitive_predivision_quadrant_restoration` | 229,341–229,355 | **Theorem 4 (`m171_sc_tlvr_capacitive_predivision_quadrant_restoration`)**: Inserting a `K`-level capacitive series/switched-capacitor pre-divider (`V_eff = V_in / K`, `0 < K`) ahead of a... |
| `M171_T005` | `m171_clamp_potential_monotonicity_and_boundary_collapse` | 229,462–229,473 | **Theorem 5 (`m171_clamp_potential_monotonicity_and_boundary_collapse`)**: For any `0 ≤ V_out ≤ V_in`, the constructive clamped potential `m171_clampPot V_out V_in u = minF V_in (maxF V_o... |
| `M171_T006` | `m171_clamp_switch_annihilation_and_lossy_dissipative_dominance` | 229,581–229,591 | **Theorem 6 (`m171_clamp_switch_annihilation_and_lossy_dissipative_dominance`)**: For `0 ≤ V_out ≤ V_in`: 1 |
| `M171_T007` | `m171_clamp_capacitor_and_inductor_pointwise_dominance` | 229,688–229,700 | **Theorem 7 (`m171_clamp_capacitor_and_inductor_pointwise_dominance`)**: For `0 ≤ V_out ≤ V_in` and ANY branch node potentials `(u_a, u_b)` (including negative `u < 0` and boosted `u > V_... |
| `M171_T008` | `m171_universal_lossy_invariant_clamped_tellegen_hybrid_bound` | 229,771–229,810 | **Theorem 8 (`m171_universal_lossy_invariant_clamped_tellegen_hybrid_bound`)**: On ANY finite directed `CircuitGraph V E` operating across ANY `K_states` switching states with non-negativ... |
| `M171_T009` | `m171_dickson_and_fcml3_reactive_recirculation_waste` | 230,245–230,253 | **Theorem 9 (`m171_dickson_and_fcml3_reactive_recirculation_waste`)**: 1 |
| `M171_T010` | `m171_scb2_and_sepic_reactive_recirculation_waste` | 230,320–230,327 | **Theorem 10 (`m171_scb2_and_sepic_reactive_recirculation_waste`)**: 1 |
| `M171_T011` | `m171_hybrid_series_charge_parallel_return_buck_saturation` | 230,418–230,440 | **Theorem 11 (`m171_hybrid_series_charge_parallel_return_buck_saturation`)**: From raw steady-state inductor volt-second balance (`D * (V_in - K * V_out) = V_out`) and capacitor/output ch... |
| `M171_T012` | `m171_hybrid_buck_magnetic_energy_and_volume_compression` | 230,595–230,613 | **Theorem 12 (`m171_hybrid_buck_magnetic_energy_and_volume_compression`)**: Comparing the Bound-Saturating `K`-Capacitor Hybrid Buck (`0 < K`, `0 < M`, `(K + 1) * M < 1`, `0 < P_out`, `0 ... |
| `M171_T013` | `m171_ai_vpd_hybrid_power_routing_rational_master_witness` | 230,729–230,730 | **Theorem 13 (`m171_ai_vpd_hybrid_power_routing_rational_master_witness`)**: Over ANY `OrderedField F`, certifies both hardware benchmarks in exact rational arithmetic: 1 |

## Exact Lean 4.15.0 Public Theorem Signatures

### `m171_tlvr_microscopic_flux_elimination_and_fom` (`M171_T001`, Monolith Lines 228,796–228,812)

**Summary**: **Theorem 1 (`m171_tlvr_microscopic_flux_elimination_and_fom`)**: From raw microscopic `(N + 1)`-branch coupled TLVR flux-linkage equations across `n` phases (`v k = (L_m + L_lk) * di k + L_m * di_s` and closed compensation loop `L_m * ∑ di_k + (L_c + N * (L_m + L_lk)) * di_s = 0` with `N = n > 0`, `L_m, L_lk, L_c > 0`): 1. `0 < L_CM` and transient-to-ripple FoM satisfies `m171_tlvrFoM A = 1 + (N * L_m^2) / D_tlvr > 1`, 2. Exact secondary compensation-loop current slope: `di_s = -((L_m * ∑ v_k) / D_tlvr)`, 3. Exact aggregate common-mode output slew: `∑ di_k = (∑ v_k) / L_CM`, 4. Exact per-phase modal decomposition: `di k = v_cm / L_CM + (v k - v_cm) / L_DM` where `v_cm = (∑ v_k) / N`.

```lean
theorem m171_tlvr_microscopic_flux_elimination_and_fom {F : Type u} [OrderedField F]
    (A : m171_TLVRArray F) {n : Nat} {v di : Fin n → F} {di_s : F}
    (hNeq  : A.N = m171_natF n)
    (hNpos : (0 : F) < A.N)
    (hLm   : (0 : F) < A.L_m)
    (hLlk  : (0 : F) < A.L_lk)
    (hLc   : (0 : F) < A.L_c)
    (hPri  : ∀ k : Fin n, v k = (A.L_m + A.L_lk) * di k + A.L_m * di_s)
    (hSec  : A.L_m * finSum n di + (A.L_c + A.N * (A.L_m + A.L_lk)) * di_s = 0) :
    (0 : F) < m171_tlvrLCM A ∧
    m171_tlvrFoM A = 1 + (A.N * sq A.L_m) / m171_tlvrDenom A ∧
    (1 : F) < m171_tlvrFoM A ∧
    di_s = -((A.L_m * finSum n v) / m171_tlvrDenom A) ∧
    finSum n di = finSum n v / m171_tlvrLCM A ∧
    (∀ k : Fin n,
      di k = (finSum n v / A.N) / m171_tlvrLCM A +
             (v k - finSum n v / A.N) / m171_tlvrLDM A)
```

### `m171_sn_symmetric_vpd_idle_slew_and_runaway_iff` (`M171_T002`, Monolith Lines 228,983–229,001)

**Summary**: **Theorem 2 (`m171_sn_symmetric_vpd_idle_slew_and_runaway_iff`)**: In ANY `S_N`-symmetric passive reciprocal `n`-phase coupled-magnetic array (`di k = v_cm / L_CM + (v k - v_cm) / L_DM` with `L_CM, L_DM > 0` and `rho = L_DM / L_CM`), when Tile `k0` fires high (`v k0 = V_eff - V_out`) while all `N - 1` idle tile phases turn completely OFF (`v j = -V_out` for `j ≠ k0`): 1. `finSum n v = V_eff - N * V_out`, 2. Target Tile `k0` slews at `m171_vpdTargetSlew N L_DM rho V_eff V_out`, 3. Every hard-OFF idle phase `j ≠ k0` slews at `m171_vpdIdleSlew N L_DM rho V_eff V_out`, 4. Hard-OFF idle phases suffer strictly positive sympathetic current runaway (`di j > 0`) iff `(N * rho) * V_out < (rho - 1) * V_eff`, and when `N * V_out < V_eff` this holds iff `m171_vpdRhoMax N V_eff V_out < rho`.

```lean
theorem m171_sn_symmetric_vpd_idle_slew_and_runaway_iff {F : Type u} [OrderedField F]
    {n : Nat} (k0 : Fin n) (N L_CM L_DM rho V_eff V_out : F) (v di : Fin n → F)
    (hNeq   : N = m171_natF n)
    (hNpos  : (0 : F) < N)
    (hLCM   : (0 : F) < L_CM)
    (hLDM   : (0 : F) < L_DM)
    (hRhoEq : rho = L_DM / L_CM)
    (hModal : ∀ k : Fin n,
      di k = (finSum n v / N) / L_CM + (v k - finSum n v / N) / L_DM)
    (hOn    : v k0 = V_eff - V_out)
    (hOff   : ∀ j : Fin n, j ≠ k0 → v j = -V_out) :
    finSum n v = V_eff - N * V_out ∧
    di k0 = m171_vpdTargetSlew N L_DM rho V_eff V_out ∧
    (∀ j : Fin n, j ≠ k0 → di j = m171_vpdIdleSlew N L_DM rho V_eff V_out) ∧
    ((0 : F) < m171_vpdIdleSlew N L_DM rho V_eff V_out ↔
      (N * rho) * V_out < (rho - 1) * V_eff) ∧
    (N * V_out < V_eff →
      ((0 : F) < m171_vpdIdleSlew N L_DM rho V_eff V_out ↔
        m171_vpdRhoMax N V_eff V_out < rho))
```

### `m171_single_tile_clamped_slew_choke_collapse` (`M171_T003`, Monolith Lines 229,137–229,151)

**Summary**: **Theorem 3 (`m171_single_tile_clamped_slew_choke_collapse`)**: In an `S_N`-symmetric coupled-magnetic VPD array (`1 < N`, `0 < L_CM < L_DM`, `rho = L_DM / L_CM > 1`), if the `N - 1` idle tile phases actively apply reverse voltage `v_idle` to enforce zero cross-tile current injection (`di_idle = 0`) while Tile 1 applies `v_1 > 0`: 1. Required idle reverse voltage is `v_idle = -(((rho - 1) * v_1) / ((N - 1) * rho + 1)) < 0`, 2. Target Tile 1 slews at `di_1 = v_1 / m171_vpdClampedSingleTileL N L_CM L_DM`, 3. Clamped single-tile effective inductance equals `((N - 1) * L_DM + L_CM) / N`, collapsing common-mode acceleration strictly back toward `L_DM`: `L_CM < m171_vpdClampedSingleTileL N L_CM L_DM`, `((N - 1) / N) * L_DM < m171_vpdClampedSingleTileL N L_CM L_DM`, and `m171_vpdClampedSingleTileL N L_CM L_DM < L_DM`.

```lean
theorem m171_single_tile_clamped_slew_choke_collapse {F : Type u} [OrderedField F]
    (N L_CM L_DM rho v_1 v_idle di_1 : F)
    (hNgt1     : (1 : F) < N)
    (hLCM      : (0 : F) < L_CM)
    (hLCMltLDM : L_CM < L_DM)
    (hRhoEq    : rho = L_DM / L_CM)
    (hV1pos    : (0 : F) < v_1)
    (hTargetEq : di_1 = (N * v_1 + (rho - 1) * (v_1 + (N - 1) * v_idle)) / (N * L_DM))
    (hClampEq  : (N * v_idle + (rho - 1) * (v_1 + (N - 1) * v_idle)) / (N * L_DM) = 0) :
    v_idle = -(((rho - 1) * v_1) / ((N - 1) * rho + 1)) ∧
    v_idle < 0 ∧
    di_1 = v_1 / m171_vpdClampedSingleTileL N L_CM L_DM ∧
    L_CM < m171_vpdClampedSingleTileL N L_CM L_DM ∧
    ((N - 1) / N) * L_DM < m171_vpdClampedSingleTileL N L_CM L_DM ∧
    m171_vpdClampedSingleTileL N L_CM L_DM < L_DM
```

### `m171_sc_tlvr_capacitive_predivision_quadrant_restoration` (`M171_T004`, Monolith Lines 229,341–229,355)

**Summary**: **Theorem 4 (`m171_sc_tlvr_capacitive_predivision_quadrant_restoration`)**: Inserting a `K`-level capacitive series/switched-capacitor pre-divider (`V_eff = V_in / K`, `0 < K`) ahead of an `N`-phase coupled-magnetic VPD array (`1 < N`, `0 < L_DM`, `0 < V_out`, `1 < rho`): 1. Whenever `V_in ≤ K * (N * V_out)`, every hard-OFF idle phase ramps strictly downward at `m171_vpdIdleSlew N L_DM rho (V_in / K) V_out ≤ -(V_out / L_DM) < 0` across ALL `rho > 1`, 2. At the unique `rho`-invariant capacitive division `V_in = K * (N * V_out)` (`V_eff = N * V_out`), target Phase 1 slews strictly upward at `((N - 1) * V_out) / L_DM > 0` while every OFF phase slews strictly downward at `-(V_out / L_DM) < 0` independently of `rho`, 3. All-core common-mode firing (`u_1 = ... = u_N = 1`) preserves full `rho`-fold TLVR speedup: `(V_in / K - V_out) / (L_DM / rho) = rho * ((V_in / K - V_out) / L_DM)`.

```lean
theorem m171_sc_tlvr_capacitive_predivision_quadrant_restoration {F : Type u} [OrderedField F]
    (N K L_DM rho V_in V_out : F)
    (hNgt1 : (1 : F) < N)
    (hK    : (0 : F) < K)
    (hLDM  : (0 : F) < L_DM)
    (hVout : (0 : F) < V_out)
    (hRho  : (1 : F) < rho)
    (hDiv  : V_in ≤ K * (N * V_out)) :
    m171_vpdIdleSlew N L_DM rho (V_in / K) V_out ≤ -(V_out / L_DM) ∧
    -(V_out / L_DM) < 0 ∧
    (V_in = K * (N * V_out) →
      m171_vpdIdleSlew N L_DM rho (V_in / K) V_out = -(V_out / L_DM) ∧
      m171_vpdTargetSlew N L_DM rho (V_in / K) V_out = ((N - 1) * V_out) / L_DM ∧
      (0 : F) < m171_vpdTargetSlew N L_DM rho (V_in / K) V_out) ∧
    ((V_in / K - V_out) / (L_DM / rho)) = rho * ((V_in / K - V_out) / L_DM)
```

### `m171_clamp_potential_monotonicity_and_boundary_collapse` (`M171_T005`, Monolith Lines 229,462–229,473)

**Summary**: **Theorem 5 (`m171_clamp_potential_monotonicity_and_boundary_collapse`)**: For any `0 ≤ V_out ≤ V_in`, the constructive clamped potential `m171_clampPot V_out V_in u = minF V_in (maxF V_out u)` satisfies: 1. Range confinement: `V_out ≤ clamp u ≤ V_in`, 2. Exact port boundary collapse: `clamp 0 = V_out`, `clamp V_out = V_out` (so output port clamped voltage `clamp V_out - clamp 0 = 0`), and `clamp V_in = V_in` (so input port clamped voltage `clamp V_in - clamp 0 = V_in - V_out`), 3. Monotone 1-Lipschitz contraction: whenever `u_b ≤ u_a`, `0 ≤ clamp u_a - clamp u_b` and `clamp u_a - clamp u_b ≤ u_a - u_b`.

```lean
theorem m171_clamp_potential_monotonicity_and_boundary_collapse {F : Type u} [OrderedField F]
    [DecidableRel (fun a b : F => a < b)]
    (V_out V_in : F)
    (hVoutNN : (0 : F) ≤ V_out)
    (hVle    : V_out ≤ V_in) :
    (∀ u : F, V_out ≤ m171_clampPot V_out V_in u ∧ m171_clampPot V_out V_in u ≤ V_in) ∧
    m171_clampPot V_out V_in 0 = V_out ∧
    m171_clampPot V_out V_in V_out = V_out ∧
    m171_clampPot V_out V_in V_in = V_in ∧
    (∀ u_a u_b : F, u_b ≤ u_a →
      (0 : F) ≤ m171_clampPot V_out V_in u_a - m171_clampPot V_out V_in u_b ∧
      m171_clampPot V_out V_in u_a - m171_clampPot V_out V_in u_b ≤ u_a - u_b)
```

### `m171_clamp_switch_annihilation_and_lossy_dissipative_dominance` (`M171_T006`, Monolith Lines 229,581–229,591)

**Summary**: **Theorem 6 (`m171_clamp_switch_annihilation_and_lossy_dissipative_dominance`)**: For `0 ≤ V_out ≤ V_in`: 1. Every ideal 4-quadrant switch (`u_a = u_b ∨ i_s = 0`) contributes zero clamped virtual power: `(clamp u_a - clamp u_b) * i_s = 0`. 2. Every passive dissipative element (`0 ≤ (u_a - u_b) * i_r`, including Ohmic `R_ds,on`, DCR, ESR, and nonlinear `IsDriftDiffusionDiode` junctions) satisfies `0 ≤ (clamp u_a - clamp u_b) * i_r ≤ (u_a - u_b) * i_r`, hence `((clamp u_a - clamp u_b) - (u_a - u_b)) * i_r ≤ 0`.

```lean
theorem m171_clamp_switch_annihilation_and_lossy_dissipative_dominance {F : Type u} [OrderedField F]
    [DecidableRel (fun a b : F => a < b)]
    (V_out V_in : F)
    (hVoutNN : (0 : F) ≤ V_out)
    (hVle    : V_out ≤ V_in) :
    (∀ u_a u_b i_s : F, (u_a = u_b ∨ i_s = 0) →
      (m171_clampPot V_out V_in u_a - m171_clampPot V_out V_in u_b) * i_s = 0) ∧
    (∀ u_a u_b i_r : F, (0 : F) ≤ (u_a - u_b) * i_r →
      (0 : F) ≤ (m171_clampPot V_out V_in u_a - m171_clampPot V_out V_in u_b) * i_r ∧
      (m171_clampPot V_out V_in u_a - m171_clampPot V_out V_in u_b) * i_r ≤ (u_a - u_b) * i_r ∧
      ((m171_clampPot V_out V_in u_a - m171_clampPot V_out V_in u_b) - (u_a - u_b)) * i_r ≤ 0)
```

### `m171_clamp_capacitor_and_inductor_pointwise_dominance` (`M171_T007`, Monolith Lines 229,688–229,700)

**Summary**: **Theorem 7 (`m171_clamp_capacitor_and_inductor_pointwise_dominance`)**: For `0 ≤ V_out ≤ V_in` and ANY branch node potentials `(u_a, u_b)` (including negative `u < 0` and boosted `u > V_in`): 1. Inductor pointwise dominance: `(clamp u_a - clamp u_b) * I_l ≤ maxF 0 ((u_a - u_b) * I_l)`. 2. Capacitor pointwise dominance: whenever `u_a - u_b = V_c`, `(clamp u_a - clamp u_b) * i_c ≤ maxF 0 (V_c * i_c)`. 3. Exact quadratic stored-energy swing identity: `(C * sq (X + dX / 2)) / 2 - (C * sq (X - dX / 2)) / 2 = C * (X * dX)`.

```lean
theorem m171_clamp_capacitor_and_inductor_pointwise_dominance {F : Type u} [OrderedField F]
    [DecidableRel (fun a b : F => a < b)]
    (V_out V_in : F)
    (hVoutNN : (0 : F) ≤ V_out)
    (hVle    : V_out ≤ V_in) :
    (∀ u_a u_b I_l : F,
      (m171_clampPot V_out V_in u_a - m171_clampPot V_out V_in u_b) * I_l ≤
        maxF 0 ((u_a - u_b) * I_l)) ∧
    (∀ u_a u_b V_c i_c : F, u_a - u_b = V_c →
      (m171_clampPot V_out V_in u_a - m171_clampPot V_out V_in u_b) * i_c ≤
        maxF 0 (V_c * i_c)) ∧
    (∀ C X dX : F,
      (C * sq (X + dX / 2)) / 2 - (C * sq (X - dX / 2)) / 2 = C * (X * dX))
```

### `m171_universal_lossy_invariant_clamped_tellegen_hybrid_bound` (`M171_T008`, Monolith Lines 229,771–229,810)

**Summary**: **Theorem 8 (`m171_universal_lossy_invariant_clamped_tellegen_hybrid_bound`)**: On ANY finite directed `CircuitGraph V E` operating across ANY `K_states` switching states with non-negative state durations `tau p ≥ 0`, emergent vertex KCL (`divergence G (i p) w = 0`), stiff ground/input/output port potentials `(0, V_in, V_out)` (`0 ≤ V_out ≤ V_in`), 4-quadrant ideal switches, passive dissipative elements, periodic-charge-balanced DC-voltage capacitors, and periodic-volt-second-balanced DC-current uncoupled inductors: 1. Exact First-Law Energy Balance emerges via `discrete_green_gauss`: `V_in * Q_in - V_out * Q_out = E_diss` with `0 ≤ E_diss`. 2. Universal Lossy-Invariant Reactive Energy-Throughput Lower Bound: `V_out * (Q_out - Q_in) ≤ E_cap_total + E_ind_total`. 3. Lossless Step-Down Corollary (`E_diss = 0`, `0 < V_in`): `(1 - V_out / V_in) * (V_out * Q_out) ≤ E_cap_total + E_ind_total`.

```lean
theorem m171_universal_lossy_invariant_clamped_tellegen_hybrid_bound {F : Type u} [OrderedField F]
    [DecidableRel (fun a b : F => a < b)]
    {V E K_states : Nat}
    (G : CircuitGraph V E)
    (kind : Fin E → m171_BranchKind)
    (v_gnd v_in v_out : Fin V)
    (V_out V_in : F)
    (tau : Fin K_states → F)
    (u : Fin K_states → Fin V → F)
    (i : Fin K_states → Fin E → F)
    (V_cap I_ind : Fin E → F)
    (hVoutNN : (0 : F) ≤ V_out)
    (hVle    : V_out ≤ V_in)
    (hTauNN  : ∀ p : Fin K_states, (0 : F) ≤ tau p)
    (hKCL    : ∀ (p : Fin K_states) (w : Fin V), divergence G (i p) w = 0)
    (hGnd    : ∀ p : Fin K_states, u p v_gnd = 0)
    (hInPot  : ∀ p : Fin K_states, u p v_in = V_in)
    (hOutPot : ∀ p : Fin K_states, u p v_out = V_out)
    (hPortIn : ∀ e : Fin E, kind e = m171_BranchKind.portIn → G.src e = v_in ∧ G.dst e = v_gnd)
    (hPortOut : ∀ e : Fin E, kind e = m171_BranchKind.portOut → G.src e = v_out ∧ G.dst e = v_gnd)
    (hSw     : ∀ (p : Fin K_states) (e : Fin E), kind e = m171_BranchKind.switch →
      u p (G.src e) = u p (G.dst e) ∨ i p e = 0)
    (hDiss   : ∀ (p : Fin K_states) (e : Fin E), kind e = m171_BranchKind.dissipative →
      (0 : F) ≤ coboundary G (u p) e * i p e)
    (hCapV   : ∀ (p : Fin K_states) (e : Fin E), kind e = m171_BranchKind.capacitor →
      coboundary G (u p) e = V_cap e)
    (hCapBal : ∀ e : Fin E, kind e = m171_BranchKind.capacitor →
      finSum K_states (fun p => tau p * i p e) = 0)
    (hIndI   : ∀ (p : Fin K_states) (e : Fin E), kind e = m171_BranchKind.inductor →
      i p e = I_ind e)
    (hIndBal : ∀ e : Fin E, kind e = m171_BranchKind.inductor →
      finSum K_states (fun p => tau p * coboundary G (u p) e) = 0) :
    V_in * m171_totalQin kind tau i - V_out * m171_totalQout kind tau i =
      m171_totalEdiss G kind tau u i ∧
    (0 : F) ≤ m171_totalEdiss G kind tau u i ∧
    V_out * (m171_totalQout kind tau i - m171_totalQin kind tau i) ≤
      m171_totalEcap G kind tau u i + m171_totalEind G kind tau u i ∧
    (m171_totalEdiss G kind tau u i = 0 → (0 : F) < V_in →
      (1 - V_out / V_in) * (V_out * m171_totalQout kind tau i) ≤
        m171_totalEcap G kind tau u i + m171_totalEind G kind tau u i)
```

### `m171_dickson_and_fcml3_reactive_recirculation_waste` (`M171_T009`, Monolith Lines 230,245–230,253)

**Summary**: **Theorem 9 (`m171_dickson_and_fcml3_reactive_recirculation_waste`)**: 1. In an `N:1` Dickson switched-capacitor converter (`M = 1 / N`, `2 < N`), total normalized cyclic capacitive energy throughput `(N - 1) / 2` strictly exceeds the universal Tellegen bound `1 - 1 / N` by `((N - 1) * (N - 2)) / (2 * N) > 0` (saturating ONLY at `N = 2`). 2. In a 3-Level Flying-Capacitor Multilevel (FCML) Buck operating at `0 < M < 1 / 2`, total normalized reactive throughput `3 / 2 - 2 * M` strictly exceeds `1 - M` by `1 / 2 - M > 0` (saturating ONLY at `M = 1 / 2`).

```lean
theorem m171_dickson_and_fcml3_reactive_recirculation_waste {F : Type u} [OrderedField F]
    (N M : F)
    (hNgt2  : (2 : F) < N)
    (hMlt12 : M < (1 : F) / 2) :
    m171_dicksonNormEnergy N - (1 - 1 / N) = ((N - 1) * (N - 2)) / (2 * N) ∧
    (0 : F) < m171_dicksonNormEnergy N - (1 - 1 / N) ∧
    m171_dicksonNormEnergy 2 - (1 - 1 / (2 : F)) = 0 ∧
    m171_fcml3NormEnergy M - (1 - M) = (1 : F) / 2 - M ∧
    (0 : F) < m171_fcml3NormEnergy M - (1 - M)
```

### `m171_scb2_and_sepic_reactive_recirculation_waste` (`M171_T010`, Monolith Lines 230,320–230,327)

**Summary**: **Theorem 10 (`m171_scb2_and_sepic_reactive_recirculation_waste`)**: 1. A 2-Phase Series-Capacitor Buck (`0 < M ≤ 1 / 4`) exhibits normalized reactive throughput `3 / 2 - 2 * M`, strictly exceeding `1 - M` by at least `1 / 4 > 0`. 2. A SEPIC converter (`0 < M`) exhibits normalized reactive throughput `(2 + M) / (1 + M)`, strictly exceeding `1 - M` by `((1 + M) + sq M) / (1 + M) > 1 > 0` across all `0 < M`.

```lean
theorem m171_scb2_and_sepic_reactive_recirculation_waste {F : Type u} [OrderedField F]
    (M : F)
    (hMpos  : (0 : F) < M)
    (hMle14 : M ≤ (1 : F) / 4) :
    (1 : F) / 4 ≤ m171_fcml3NormEnergy M - (1 - M) ∧
    (0 : F) < m171_fcml3NormEnergy M - (1 - M) ∧
    m171_sepicNormEnergy M - (1 - M) = ((1 + M) + sq M) / (1 + M) ∧
    (1 : F) < m171_sepicNormEnergy M - (1 - M)
```

### `m171_hybrid_series_charge_parallel_return_buck_saturation` (`M171_T011`, Monolith Lines 230,418–230,440)

**Summary**: **Theorem 11 (`m171_hybrid_series_charge_parallel_return_buck_saturation`)**: From raw steady-state inductor volt-second balance (`D * (V_in - K * V_out) = V_out`) and capacitor/output charge conservation (`I_out * T_s = I_L * T_s + K * (D * I_L * T_s)`) for the Output-Referenced `K`-Capacitor Series-Charge / Parallel-Return Hybrid Buck (`0 < K`, `0 < V_out`, `0 < V_in`, `0 < I_out`, `0 < T_s`, `(K + 1) * M < 1`, `M = V_out / V_in`): 1. Unique duty cycle `D = m171_hybridBuckDuty K M` satisfying `M < D < 1` (strict duty expansion), 2. Unique reduced inductor DC current `I_L = m171_hybridBuckIndCurrent K M I_out` satisfying `0 < I_L < I_out`, 3. Exact input-to-output energy conservation `V_in * (D * I_L * T_s) = (V_out * I_out) * T_s`, 4. Exact Universal Tellegen Bound Saturation across continuous `M`: `E_C = K * V_out * (D * I_L * T_s) = m171_hybridBuckCapEnergy K M (V_out * I_out) T_s`, `E_L = I_L * (D * (V_in - (K + 1) * V_out) * T_s) = m171_hybridBuckIndEnergy K M (V_out * I_out) T_s`, and `E_C + E_L = (1 - M) * ((V_out * I_out) * T_s)` identically!

```lean
theorem m171_hybrid_series_charge_parallel_return_buck_saturation {F : Type u} [OrderedField F]
    (K V_in V_out M I_out T_s D I_L : F)
    (hKpos   : (0 : F) < K)
    (hVout   : (0 : F) < V_out)
    (hVin    : (0 : F) < V_in)
    (hMeq    : M = V_out / V_in)
    (hStep   : (K + 1) * M < 1)
    (hIout   : (0 : F) < I_out)
    (hTs     : (0 : F) < T_s)
    (hVoltSec : D * (V_in - K * V_out) = V_out)
    (hCharge  : I_out * T_s = I_L * T_s + K * (D * I_L * T_s)) :
    D = m171_hybridBuckDuty K M ∧
    M < D ∧
    D < 1 ∧
    I_L = m171_hybridBuckIndCurrent K M I_out ∧
    (0 : F) < I_L ∧
    I_L < I_out ∧
    V_in * (D * I_L * T_s) = (V_out * I_out) * T_s ∧
    K * (V_out * (D * I_L * T_s)) = m171_hybridBuckCapEnergy K M (V_out * I_out) T_s ∧
    I_L * (D * (V_in - (K + 1) * V_out) * T_s) = m171_hybridBuckIndEnergy K M (V_out * I_out) T_s ∧
    m171_hybridBuckCapEnergy K M (V_out * I_out) T_s +
      m171_hybridBuckIndEnergy K M (V_out * I_out) T_s =
      (1 - M) * ((V_out * I_out) * T_s)
```

### `m171_hybrid_buck_magnetic_energy_and_volume_compression` (`M171_T012`, Monolith Lines 230,595–230,613)

**Summary**: **Theorem 12 (`m171_hybrid_buck_magnetic_energy_and_volume_compression`)**: Comparing the Bound-Saturating `K`-Capacitor Hybrid Buck (`0 < K`, `0 < M`, `(K + 1) * M < 1`, `0 < P_out`, `0 < T_s`) against a Pure Synchronous Buck (`E_L,buck = (1 - M) * (P_out * T_s)`): 1. Magnetic reactive throughput shrinks by exact factor `(1 - M) / (1 - (K + 1) * M) > 1`, with strictly positive excess ratio `(K * M) / (1 - (K + 1) * M) > 0`. 2. Whenever capacitor cyclic energy density exceeds magnetic cyclic energy density (`0 < rho_L < rho_C`), total passive volume `E_C / rho_C + E_L / rho_L` shrinks by exact closed-form savings `(K * M * (P_out * T_s)) * (1 / rho_L - 1 / rho_C) > 0`.

```lean
theorem m171_hybrid_buck_magnetic_energy_and_volume_compression {F : Type u} [OrderedField F]
    (K M P_out T_s rho_C rho_L : F)
    (hKpos   : (0 : F) < K)
    (hMpos   : (0 : F) < M)
    (hStep   : (K + 1) * M < 1)
    (hPout   : (0 : F) < P_out)
    (hTs     : (0 : F) < T_s)
    (hRhoL   : (0 : F) < rho_L)
    (hRhoLt  : rho_L < rho_C) :
    let E_L_buck := (1 - M) * (P_out * T_s)
    let E_C_hyb  := m171_hybridBuckCapEnergy K M P_out T_s
    let E_L_hyb  := m171_hybridBuckIndEnergy K M P_out T_s
    (E_L_buck / E_L_hyb) - 1 = (K * M) / (1 - (K + 1) * M) ∧
    (1 : F) < E_L_buck / E_L_hyb ∧
    m171_passiveVolume 0 E_L_buck rho_C rho_L -
      m171_passiveVolume E_C_hyb E_L_hyb rho_C rho_L =
      E_C_hyb * (1 / rho_L - 1 / rho_C) ∧
    (0 : F) < m171_passiveVolume 0 E_L_buck rho_C rho_L -
      m171_passiveVolume E_C_hyb E_L_hyb rho_C rho_L
```

### `m171_ai_vpd_hybrid_power_routing_rational_master_witness` (`M171_T013`, Monolith Lines 230,729–230,730)

**Summary**: **Theorem 13 (`m171_ai_vpd_hybrid_power_routing_rational_master_witness`)**: Over ANY `OrderedField F`, certifies both hardware benchmarks in exact rational arithmetic: 1. **4-Phase 12V-to-0.75V AI GPU VPD TLVR (`L_m = 150, L_lk = 5, L_c = 50`)**: `L_DM = 155`, `L_CM = 1385 / 67`, `FoM rho = 2077 / 277 > 4 / 3 = rho_max`; direct 12V single-tile firing forces `+15369 / 171740 > 0` A/ns (`+89.49` A/us) upward sympathetic current runaway on hard-OFF idle tiles, whereas `K = 4` SC-TLVR (`V_eff = 3`) restores `-(3 / 620) < 0` A/ns (`-4.84` A/us) downward OFF-phase ramp and `+(9 / 620) > 0` A/ns target ramp while preserving `2077 / 277 > 7` all-core common-mode acceleration. 2. **12V-to-2V (`M = 1 / 6`, `I_out = 12` A, `T_s = 2` us, `P_out * T_s = 48` uJ) `K = 4` Bound-Saturating Hybrid Buck**: Universal Tellegen bound `= 40` uJ; `K = 4` Hybrid Buck achieves `D = 1 / 2`, `I_L = 4` A (`9x` lower `I_L^2`), `E_C = 32` uJ, `E_L = 8` uJ, `E_C + E_L = 40` uJ (`0` waste, `5x` smaller magnetic throughput than Pure Buck's `40` uJ), while 3-Level FCML requires `56 > 40` uJ and `6:1` Dickson requires `120 > 40` uJ!

```lean
theorem m171_ai_vpd_hybrid_power_routing_rational_master_witness {F : Type u} [OrderedField F] :
    let A : m171_TLVRArray F
```

## Private Constructive Helper Lemmas (22 Theorems)

All private algebraic and structural helper lemmas are equally zero-axiom verified (`Init`-only) inside `axiomatic_circuits.lean`:

`m171_natF_add` (L228,600), `m171_natF_mul` (L228,611), `m171_natF_succ_pos` (L228,622), `m171_two_mul` (L228,631), `m171_sub_sub_self` (L228,636), `m171_div_eq_of_mul_eq` (L228,641), `m171_inv_ne_zero` (L228,645), `m171_div_ne_zero` (L228,652), `m171_mul_div_assoc` (L228,657), `m171_add_div` (L228,661), `m171_sub_div` (L228,665), `m171_neg_div` (L228,669), `m171_div_div_eq_mul_div` (L228,673), `m171_div_pos_iff_of_pos_right` (L228,689), `m171_mul_le_mul_of_nonneg_left` (L228,699), `m171_mul_le_mul_of_nonneg_right` (L228,705), `m171_div_le_div_of_pos_right` (L228,710), `m171_finSum_const` (L228,715), `m171_finSum_mul_right` (L228,724), `m171_finSum_le` (L228,730), `m171_finSum_single_spike` (L228,737), `m171_tlvr_denom_key_id` (L228,757)

## Practical Real-World Engineering Applications

- **Direct Engineering Deployment**: Provides machine-verified algebraic design equations, stability/passivity certificates, and exact hardware bounds for *SPATIAL AI-VPD COUPLED-MAGNETIC NON-CONTROLLABILITY TRILEMMA, SC-TLVR HYBRID CAPACITIVE PRE-DIVISION QUADRANT RESTORATION, LOSSY-INVARIANT CLAMPED-POTENTIAL TELLEGEN UNIVERSAL HYBRID REACTIVE-ENERGY LOWER BOUND & CONTINUOUS-M BOUND-SATURATING HYBRID BUCK*.

- **`B171_01` Bench Verification**: 4-Phase 12V-to-0.75V Spatial AI-VPD TLVR Uncontrollable Upward Idle-Tile Current Runaway (rho=2077/277 > rho_max=4/3) — verified in `ngspice-39` (`2.177e-02`) on Tier 1 ($14.50 COTS Discrete TrenchFETs + Coupled Planar Inductors + 47uF/220uF MLCCs).
- **`B171_02` Bench Verification**: K=4 Capacitive-Predivided SC-TLVR Quadrant Restoration (di_idle <= -Vout/L_DM < 0) & Full rho-Fold Common-Mode Speedup — verified in `ngspice-39` (`2.510e-02`) on Tier 1 ($14.50 COTS Discrete TrenchFETs + Coupled Planar Inductors + 47uF/220uF MLCCs).
- **`B171_03` Bench Verification**: K=4 12V-to-2V Series-Charge / Parallel-Return Hybrid Buck Self-Balancing, Bound Saturation & 4.91x Magnetic Compression — verified in `ngspice-39` (`1.928e-02`) on Tier 1 ($14.50 COTS Discrete TrenchFETs + Coupled Planar Inductors + 47uF/220uF MLCCs).
- **`B171_04` Bench Verification**: Lossy-Invariant Clamped-Tellegen Reactive-Throughput Audit: K=4 Hybrid Buck Saturation vs FCML-3 & SEPIC Excess Recirculation — verified in `ngspice-39` (`2.665e-02`) on Tier 1 ($14.50 COTS Discrete TrenchFETs + Coupled Planar Inductors + 47uF/220uF MLCCs).

**Hardware Reproducibility Tier(s)**: Tier 1 ($14.50 COTS Discrete TrenchFETs + Coupled Planar Inductors + 47uF/220uF MLCCs).
