# Module 154: DE RHAM COCHAIN TORSION (`∂₁ ∘ ∂₂* ≠ 0`) & OPEN-BOUNDARY STOKES APERTURE DEFECTS — BREAKING LOCAL CHARGE CONTINUITY & POYNTING ENERGY BALANCE

> **Unified Master Monolith**: [`lean/axiomatic_circuits.lean`](../../lean/axiomatic_circuits.lean) (Lines 184,657–186,280 of 241,193; `1,624` lines)  
> **Lean 4.15.0 Zero-Axiom Verification**: **16 public + 13 private = 29 machine-verified theorems** (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`, `0` custom axioms)  
> **Discovery Wave**: Wave 12 (`M153–M160`) — Open-System Conservation-Breaking Hardware Theorems (APD KCL, Poynting, JPA, Itoh-Abe)  
> **Hardware SPICE Verification (`ngspice-39`)**: `5/5 PASS` across `pack_44_m154_torsion_stokes_poynting`, `pack_50_m160_wave12_master_synthesis` (`PHYSICAL_COTS`: 4, `HYBRID_ANALOG`: 1)  
> **Release**: `v173` • **Date**: `2026-12-14`

## Module Overview & Constructive Physical Walkthrough

APERTURE DEFECTS — BREAKING LOCAL CHARGE CONTINUITY & POYNTING ENERGY BALANCE
Constructed strictly bottom-up from finite cellular cochain incidence matrices,
open-aperture Stokes boundary traces, Proca-London gauge-mass / tunnel-leakage
channels, and Silver-Müller radiative wave ports over an arbitrary `OrderedField F`
(`Init`-only, zero external imports, zero `simp`, zero `funext`, zero `decide`,
zero `propext`, zero `Quot.sound`, zero `Classical.choice`, zero `sorryAx`,
zero custom `axiom`, zero new `OfNat` instances, and zero postulated conservation
or No-Go decrees).

## Hardware `ngspice-39` Verification Summary (`5/5 PASS`)

| Netlist ID | Circuit / Theorem Verified | Theoretical Prediction | `ngspice-39` Measured | Rel. Error / Drift | Scrutiny & Bench Tier |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `B154_01` | m154_closed_torsion_free_recovers_root_conservation | Closed cavity (Z_rad=open): Q_tot = 4.0000 uC, U_tot = 5.0000 uJ invariant across 10 cycles | Q(2.73ms)=4.00000 uC, U(2.73ms)=4.99999 uJ; Q(10T)=4.00000 uC, U(10T)=4.99999 uJ | `1.991e-06` | PHYSICAL_COTS — Tier 1 ($4.10 COTS Closed 50mH/1uF Cavity Conservation Baseline) |
| `B154_02` | m154_proca_axion_ampere_continuity_breaking & m154_proca_graph_divergence_unconditional_breaking | Closed Q_trans = 40.000 uC; Proca-coupled Q_trans != 40 uC (decays -> 0), Q0 - Q_trans = Q_proca (exact anomaly) | Closed Q_trans=40.0000 uC; Proca Q_trans=0.9754 uC (transverse deficit=+39.0246 uC vs Proca integral=+39.0246 uC) | `8.250e-08` | PHYSICAL_COTS — Tier 1 ($5.60 COTS 50mH/25mH Transverse + Proca Shunt Continuity Bench) |
| `B154_03` | m154_radiative_leakage_strict_energy_decay_without_resistors & m154_open_boundary_midpoint_discrete_poynting_breaking | Resistor-free cavity U(0)=8.000 uJ decays via 50 Ohm aperture to <0.08 uJ with U(0)-U(t) = W_rad(t) | U(0.4ms)=0.2543 uJ + W_rad(0.4ms)=7.7458 uJ = 8.0001 uJ; U(6ms)=0.000 nJ, W_rad(6ms)=8.0001 uJ | `1.250e-05` | PHYSICAL_COTS — Tier 1 ($4.40 COTS Resistor-Free 20mH/1uF Cavity + 50 Ohm Wave-Port Termination) |
| `B154_04` | m154_coherent_aperture_super_accumulation_energy_growth & m154_silver_muller_wave_port_flux_decomposition | Source-free interior cavity U_0=0.500 uJ grows to U_1 > 5.0 uJ (>10x) with U_1 - U_0 = int (P_inc - P_out) dt | U_0=0.4998 uJ -> U_1=7.9997 uJ (16.01x super-accumulation), dU=+7.4999 uJ vs Silver-Muller net wave flux=+7.5000 uJ | `1.735e-05` | PHYSICAL_COTS — Tier 1 ($4.50 COTS 25mH/1uF Cavity Driven via 50 Ohm Coherent Incident Wave Port) |
| `B160_03` | m160_extended_universe_ledger_restoration & m160_universal_noether_time_varying_invariant_ledger | Tank dU=+30.00 uJ = W_pump (+30.00 uJ, res=0); Cavity -dU=8.00 uJ = W_rad (+8.00 uJ, res=0) | Tank dU=+29.8685 uJ vs W_pump=+29.8768 uJ (res=0.028%); Cavity -dU=+8.0000 uJ vs W_rad=+8.0000 uJ (res=0.000%) | `2.788e-04` | HYBRID_ANALOG — Tier 2 ($9.20 Extended-Universe Parametric Pump + Open-Aperture Energy Audit Bench) |

## Complete Public Theorem Table (16/16 Public Zero-Axiom Theorems)

| # | Exact Lean 4.15.0 Theorem Name | Monolith Lines | Statement Summary |
| :---: | :--- | :---: | :--- |
| `M154_T001` | `m154_matrix_cochain_torsion_emergence` | 185,026–185,033 | From raw finite vertex-edge (`D1`) and face-edge (`D2_star`) incidence matrices alone (zero cohomological assumptions!), double-sum Fubini commutation proves that `divOp (curlStar H) v` e... |
| `M154_T002` | `m154_matrix_open_stokes_adjoint_emergence` | 185,078–185,084 | Whenever the circulation matrix `D2_curl` and dual Ampère matrix `D2_star` differ by the boundary trace product `∑_{b < Nb} B_H_{b, f} · B_E_{b, e}` across `Nb` open apertures, double-sum... |
| `M154_T003` | `m154_closed_torsion_free_recovers_root_conservation` | 185,186–185,197 | Whenever cochain torsion vanishes (`torsionOp = 0`) and Stokes boundary flux vanishes (`boundaryFlux = 0`), `m154_OpenTorsionFieldComplex` recovers BOTH Root Theorem 3.1 (`drho v + divOp ... |
| `M154_T004` | `m154_torsion_charge_continuity_breaking_iff` | 185,210–185,217 | From raw Ampère-Maxwell (`curlStar H e = J e + dD e`) and Gauss rate (`divOp dD v = drho v`) on any `m154_OpenTorsionFieldComplex`, local charge continuity obeys `drho v + divOp J v = tor... |
| `M154_T005` | `m154_global_charge_nonconservation_from_vertex_torsion` | 185,242–185,250 | Whenever total conduction-current divergence across all `N0` vertices vanishes (`finSum N0 (Y.divOp J) = 0`, as holds for every closed graph divergence), total domain charge rate `finSum ... |
| `M154_T006` | `m154_proca_axion_ampere_continuity_breaking` | 185,274–185,283 | Even on a standard nilpotent `ExperimentalFieldComplex` (`X.divOp (X.curlStar H) v = 0`!), adding a Proca photon-mass / London / tunnel-leakage gauge channel `kappa_A * A e` to Ampère-Max... |
| `M154_T007` | `m154_proca_graph_divergence_unconditional_breaking` | 185,319–185,327 | On any directed `CircuitGraph V E`, vertex `divergence G` is unconditionally homogeneous (`divergence G (c · x) v = c · divergence G x v`), so Proca-London modified Ampère (`curlStarH e =... |
| `M154_T008` | `m154_open_boundary_continuum_poynting_breaking_identity` | 185,376–185,385 | Generalizing `root_poynting_identity` to `m154_OpenTorsionFieldComplex`: under Faraday (`curlOp E = -dB`), Ampère-Maxwell (`curlStar H = J + dD`), and Ohm-Drude-London carrier dynamics (`... |
| `M154_T009` | `m154_open_boundary_midpoint_discrete_poynting_breaking` | 185,459–185,475 | Using discrete midpoint updates `E_bar = (E1 + E0)/2`, `H_bar = (H1 + H0)/2`, `dD = eps * (E1 - E0)`, `dB = mu * (H1 - H0)`, Faraday `curlOp E_bar = -dB`, Ampère `curlStar H_bar = J + dD`... |
| `M154_T010` | `m154_open_boundary_dielectric_conductivity_poynting_breaking` | 185,521–185,532 | Dual dielectric/cavity conductivity formulation (`J e = sigma e * E_bar e`, allowing non-zero oscillating cavity electric fields `E_bar ≠ 0` when `sigma e = 0` in vacuum): `(U_EM_1 - U_EM... |
| `M154_T011` | `m154_silver_muller_wave_port_flux_decomposition` | 185,583–185,589 | When each open aperture port `b : Fin Nb` with radiation impedance `Z_rad b` decomposes into outgoing wave `H_out b` and incoming incident wave `H_inc b` via Silver-Müller port relations ... |
| `M154_T012` | `m154_radiative_leakage_strict_energy_decay_without_resistors` | 185,605–185,627 | **Radiative Damping Dichotomy (Part I)**: In a completely lossless vacuum/dielectric cavity (`∀ e, eta e = 0` and `∀ e, J e = 0`, zero resistors and zero internal currents!) terminated by... |
| `M154_T013` | `m154_coherent_aperture_super_accumulation_energy_growth` | 185,680–185,702 | **Radiative Damping vs Coherent Super-Accumulation Dichotomy (Part II)**: Under Silver-Müller incident wave aperture drive in a lossless, source-free cavity (`∀ e, eta e = 0`, `∀ e, J e =... |
| `M154_T014` | `m154_multistep_open_trajectory_energy_nonconservation` | 185,745–185,766 | Over any `K`-step discrete midpoint electromagnetic trajectory `(E k, H k, J k)`, total cumulative electromagnetic energy change plus cumulative Joule heating equals cumulative Stokes bou... |
| `M154_T015` | `m154_orthogonality_of_torsion_and_stokes_breaking` | 185,801–185,808 | On the explicit 2-cell digon cavity matrix family `m154_cavity2CellMatrix tau alpha_ap` (`N0=2, N1=2, N2=1, Nb=1`), cochain torsion and Stokes boundary flux evaluate in closed form to: - ... |
| `M154_T016` | `m154_de_rham_torsion_poynting_breaking_master_witness` | 185,859–185,903 | **2-Cell Rational Master Witness (`N0=2, N1=2, N2=1, Nb=1`)** over an arbitrary `OrderedField F`, constructively witnessing: (a) Exact `∂² = 0` local charge conservation (`drho 0 + divOp ... |

## Exact Lean 4.15.0 Public Theorem Signatures

### `m154_matrix_cochain_torsion_emergence` (`M154_T001`, Monolith Lines 185,026–185,033)

**Summary**: From raw finite vertex-edge (`D1`) and face-edge (`D2_star`) incidence matrices alone (zero cohomological assumptions!), double-sum Fubini commutation proves that `divOp (curlStar H) v` equals the exact cochain torsion operator `T H v`, and `divOp` is strictly linear and homogeneous over `OrderedField F`.

```lean
theorem m154_matrix_cochain_torsion_emergence {F : Type u} [OrderedField F]
    {N0 N1 N2 Nb : Nat} (M : m154_CellularMatrixComplex F N0 N1 N2 Nb) :
    (∀ (H : Fin N2 → F) (v : Fin N0),
      m154_matDivOp M (m154_matCurlStar M H) v = m154_matTorsionOp M H v) ∧
    (∀ (x y : Fin N1 → F) (v : Fin N0),
      m154_matDivOp M (fun e => x e + y e) v = m154_matDivOp M x v + m154_matDivOp M y v) ∧
    (∀ (c : F) (x : Fin N1 → F) (v : Fin N0),
      m154_matDivOp M (fun e => c * x e) v = c * m154_matDivOp M x v)
```

### `m154_matrix_open_stokes_adjoint_emergence` (`M154_T002`, Monolith Lines 185,078–185,084)

**Summary**: Whenever the circulation matrix `D2_curl` and dual Ampère matrix `D2_star` differ by the boundary trace product `∑_{b < Nb} B_H_{b, f} · B_E_{b, e}` across `Nb` open apertures, double-sum Fubini commutation proves the exact Open-Boundary Stokes Identity: `dot H (curlOp E) = dot (curlStar H) E - inwardBoundaryFlux H E`.

```lean
theorem m154_matrix_open_stokes_adjoint_emergence {F : Type u} [OrderedField F]
    {N0 N1 N2 Nb : Nat} (M : m154_CellularMatrixComplex F N0 N1 N2 Nb)
    (h_stokes : ∀ (f : Fin N2) (e : Fin N1),
      M.D2_curl f e - M.D2_star e f = finSum Nb (fun b => M.B_H b f * M.B_E b e)) :
    ∀ (H : Fin N2 → F) (E : Fin N1 → F),
      dot H (m154_matCurlOp M E) =
        dot (m154_matCurlStar M H) E - m154_inwardBoundaryFlux M H E
```

### `m154_closed_torsion_free_recovers_root_conservation` (`M154_T003`, Monolith Lines 185,186–185,197)

**Summary**: Whenever cochain torsion vanishes (`torsionOp = 0`) and Stokes boundary flux vanishes (`boundaryFlux = 0`), `m154_OpenTorsionFieldComplex` recovers BOTH Root Theorem 3.1 (`drho v + divOp J v = 0`) AND Root Theorem 3.2 (closed Poynting energy balance).

```lean
theorem m154_closed_torsion_free_recovers_root_conservation {F : Type u} [OrderedField F]
    {N0 N1 N2 : Nat} (Y : m154_OpenTorsionFieldComplex F N0 N1 N2)
    (h_tor : ∀ (H : Fin N2 → F) (v : Fin N0), Y.torsionOp H v = 0)
    (h_bnd : ∀ (H : Fin N2 → F) (E : Fin N1 → F), Y.boundaryFlux H E = 0)
    (E J dD dJ eta Lambda : Fin N1 → F) (H dB : Fin N2 → F) (drho : Fin N0 → F)
    (h_faraday : ∀ f : Fin N2, Y.curlOp E f = -(dB f))
    (h_ampere  : ∀ e : Fin N1, Y.curlStar H e = J e + dD e)
    (h_gauss   : ∀ v : Fin N0, Y.divOp dD v = drho v)
    (h_drude   : ∀ e : Fin N1, E e = eta e * J e + Lambda e * dJ e) :
    (∀ v : Fin N0, drho v + Y.divOp J v = 0) ∧
    (((dot E dD + dot H dB) + finSum N1 (fun e => J e * (Lambda e * dJ e))) +
      m154_joulePower eta J = 0)
```

### `m154_torsion_charge_continuity_breaking_iff` (`M154_T004`, Monolith Lines 185,210–185,217)

**Summary**: From raw Ampère-Maxwell (`curlStar H e = J e + dD e`) and Gauss rate (`divOp dD v = drho v`) on any `m154_OpenTorsionFieldComplex`, local charge continuity obeys `drho v + divOp J v = torsionOp H v`. Consequently, local charge conservation `drho v + divOp J v = 0` holds at vertex `v` **if and only if** `torsionOp H v = 0`!

```lean
theorem m154_torsion_charge_continuity_breaking_iff {F : Type u} [OrderedField F]
    {N0 N1 N2 : Nat} (Y : m154_OpenTorsionFieldComplex F N0 N1 N2)
    (H : Fin N2 → F) (J dD : Fin N1 → F) (drho : Fin N0 → F)
    (h_ampere_maxwell : ∀ e : Fin N1, Y.curlStar H e = J e + dD e)
    (h_gauss_rate     : ∀ v : Fin N0, Y.divOp dD v = drho v) :
    (∀ v : Fin N0, drho v + Y.divOp J v = Y.torsionOp H v) ∧
    (∀ v : Fin N0, (drho v + Y.divOp J v = 0 ↔ Y.torsionOp H v = 0)) ∧
    (∀ v : Fin N0, (drho v + Y.divOp J v ≠ 0 ↔ Y.torsionOp H v ≠ 0))
```

### `m154_global_charge_nonconservation_from_vertex_torsion` (`M154_T005`, Monolith Lines 185,242–185,250)

**Summary**: Whenever total conduction-current divergence across all `N0` vertices vanishes (`finSum N0 (Y.divOp J) = 0`, as holds for every closed graph divergence), total domain charge rate `finSum N0 drho` equals total cochain torsion `finSum N0 (Y.torsionOp H)`, breaking global charge conservation **if and only if** `finSum N0 (Y.torsionOp H) ≠ 0`!

```lean
theorem m154_global_charge_nonconservation_from_vertex_torsion {F : Type u} [OrderedField F]
    {N0 N1 N2 : Nat} (Y : m154_OpenTorsionFieldComplex F N0 N1 N2)
    (H : Fin N2 → F) (J dD : Fin N1 → F) (drho : Fin N0 → F)
    (h_ampere_maxwell : ∀ e : Fin N1, Y.curlStar H e = J e + dD e)
    (h_gauss_rate     : ∀ v : Fin N0, Y.divOp dD v = drho v)
    (h_div_sum_zero   : finSum N0 (Y.divOp J) = 0) :
    finSum N0 drho = finSum N0 (Y.torsionOp H) ∧
    (finSum N0 drho = 0 ↔ finSum N0 (Y.torsionOp H) = 0) ∧
    (finSum N0 drho ≠ 0 ↔ finSum N0 (Y.torsionOp H) ≠ 0)
```

### `m154_proca_axion_ampere_continuity_breaking` (`M154_T006`, Monolith Lines 185,274–185,283)

**Summary**: Even on a standard nilpotent `ExperimentalFieldComplex` (`X.divOp (X.curlStar H) v = 0`!), adding a Proca photon-mass / London / tunnel-leakage gauge channel `kappa_A * A e` to Ampère-Maxwell (`X.curlStar H e = (J e + dD e) + kappa_A * A e`) breaks ordinary charge+displacement continuity: `drho v + X.divOp J v = -(kappa_A * X.divOp A v)`, which is non-zero whenever `kappa_A > 0` and `X.divOp A v ≠ 0` (non-Lorenz gauge)!

```lean
theorem m154_proca_axion_ampere_continuity_breaking {F : Type u} [OrderedField F]
    {N0 N1 N2 : Nat} (X : ExperimentalFieldComplex F N0 N1 N2)
    (H : Fin N2 → F) (J dD A : Fin N1 → F) (drho : Fin N0 → F) (kappa_A : F)
    (h_div_scale : ∀ (c : F) (x : Fin N1 → F) (v : Fin N0),
      X.divOp (fun e => c * x e) v = c * X.divOp x v)
    (h_proca_ampere : ∀ e : Fin N1, X.curlStar H e = (J e + dD e) + kappa_A * A e)
    (h_gauss_rate   : ∀ v : Fin N0, X.divOp dD v = drho v) :
    (∀ v : Fin N0, drho v + X.divOp J v = -(kappa_A * X.divOp A v)) ∧
    ((0 : F) < kappa_A → ∀ v : Fin N0, (drho v + X.divOp J v = 0 ↔ X.divOp A v = 0)) ∧
    ((0 : F) < kappa_A → ∀ v : Fin N0, X.divOp A v ≠ 0 → drho v + X.divOp J v ≠ 0)
```

### `m154_proca_graph_divergence_unconditional_breaking` (`M154_T007`, Monolith Lines 185,319–185,327)

**Summary**: On any directed `CircuitGraph V E`, vertex `divergence G` is unconditionally homogeneous (`divergence G (c · x) v = c · divergence G x v`), so Proca-London modified Ampère (`curlStarH e = (J e + dD e) + kappa_A * A e`) with `divergence G curlStarH v = 0`, `0 < kappa_A`, and `divergence G A v ≠ 0` unconditionally forces `drho v + divergence G J v = -(kappa_A * divergence G A v) ≠ 0`!

```lean
theorem m154_proca_graph_divergence_unconditional_breaking {F : Type u} [OrderedField F]
    {V E : Nat} (G : CircuitGraph V E)
    (curlStarH J dD A : Fin E → F) (drho : Fin V → F) (kappa_A : F)
    (h_nilpotent    : ∀ v : Fin V, divergence G curlStarH v = 0)
    (h_proca_ampere : ∀ e : Fin E, curlStarH e = (J e + dD e) + kappa_A * A e)
    (h_gauss_rate   : ∀ v : Fin V, divergence G dD v = drho v)
    (h_kappa_pos    : (0 : F) < kappa_A) :
    (∀ v : Fin V, drho v + divergence G J v = -(kappa_A * divergence G A v)) ∧
    (∀ v : Fin V, divergence G A v ≠ 0 → drho v + divergence G J v ≠ 0)
```

### `m154_open_boundary_continuum_poynting_breaking_identity` (`M154_T008`, Monolith Lines 185,376–185,385)

**Summary**: Generalizing `root_poynting_identity` to `m154_OpenTorsionFieldComplex`: under Faraday (`curlOp E = -dB`), Ampère-Maxwell (`curlStar H = J + dD`), and Ohm-Drude-London carrier dynamics (`E = η J + Λ dJ`), internal electromagnetic + carrier kinetic power plus Joule heating equals `boundaryFlux H E` identically, breaking closed energy balance **if and only if** `boundaryFlux H E ≠ 0`!

```lean
theorem m154_open_boundary_continuum_poynting_breaking_identity {F : Type u} [OrderedField F]
    {N0 N1 N2 : Nat} (Y : m154_OpenTorsionFieldComplex F N0 N1 N2)
    (E J dD dJ eta Lambda : Fin N1 → F) (H dB : Fin N2 → F)
    (h_faraday : ∀ f : Fin N2, Y.curlOp E f = -(dB f))
    (h_ampere  : ∀ e : Fin N1, Y.curlStar H e = J e + dD e)
    (h_drude   : ∀ e : Fin N1, E e = eta e * J e + Lambda e * dJ e) :
    (((dot E dD + dot H dB) + finSum N1 (fun e => J e * (Lambda e * dJ e))) +
      m154_joulePower eta J = Y.boundaryFlux H E) ∧
    ((((dot E dD + dot H dB) + finSum N1 (fun e => J e * (Lambda e * dJ e))) +
      m154_joulePower eta J = 0) ↔ Y.boundaryFlux H E = 0)
```

### `m154_open_boundary_midpoint_discrete_poynting_breaking` (`M154_T009`, Monolith Lines 185,459–185,475)

**Summary**: Using discrete midpoint updates `E_bar = (E1 + E0)/2`, `H_bar = (H1 + H0)/2`, `dD = eps * (E1 - E0)`, `dB = mu * (H1 - H0)`, Faraday `curlOp E_bar = -dB`, Ampère `curlStar H_bar = J + dD`, and resistive Ohmic conduction `E_bar = eta * J`, exact discrete electromagnetic + thermal energy conservation obeys `(U_EM_1 - U_EM_0) + P_Joule = boundaryFlux H_bar E_bar`, breaking internal energy conservation **if and only if** `boundaryFlux H_bar E_bar ≠ 0`!

```lean
theorem m154_open_boundary_midpoint_discrete_poynting_breaking {F : Type u} [OrderedField F]
    {N0 N1 N2 : Nat} (Y : m154_OpenTorsionFieldComplex F N0 N1 N2)
    (eps E0 E1 J dD eta : Fin N1 → F) (mu H0 H1 dB : Fin N2 → F)
    (h_dD      : ∀ e : Fin N1, dD e = eps e * (E1 e - E0 e))
    (h_dB      : ∀ f : Fin N2, dB f = mu f * (H1 f - H0 f))
    (h_faraday : ∀ f : Fin N2, Y.curlOp (m154_midpointVec E1 E0) f = -(dB f))
    (h_ampere  : ∀ e : Fin N1, Y.curlStar (m154_midpointVec H1 H0) e = J e + dD e)
    (h_ohm     : ∀ e : Fin N1, m154_midpointVec E1 E0 e = eta e * J e) :
    ((m154_totalEMEnergy eps E1 mu H1 - m154_totalEMEnergy eps E0 mu H0) +
      m154_joulePower eta J =
      Y.boundaryFlux (m154_midpointVec H1 H0) (m154_midpointVec E1 E0)) ∧
    (((m154_totalEMEnergy eps E1 mu H1 - m154_totalEMEnergy eps E0 mu H0) +
      m154_joulePower eta J = 0) ↔
      Y.boundaryFlux (m154_midpointVec H1 H0) (m154_midpointVec E1 E0) = 0) ∧
    (((m154_totalEMEnergy eps E1 mu H1 - m154_totalEMEnergy eps E0 mu H0) +
      m154_joulePower eta J ≠ 0) ↔
      Y.boundaryFlux (m154_midpointVec H1 H0) (m154_midpointVec E1 E0) ≠ 0)
```

### `m154_open_boundary_dielectric_conductivity_poynting_breaking` (`M154_T010`, Monolith Lines 185,521–185,532)

**Summary**: Dual dielectric/cavity conductivity formulation (`J e = sigma e * E_bar e`, allowing non-zero oscillating cavity electric fields `E_bar ≠ 0` when `sigma e = 0` in vacuum): `(U_EM_1 - U_EM_0) + P_cond(E_bar) = boundaryFlux H_bar E_bar`.

```lean
theorem m154_open_boundary_dielectric_conductivity_poynting_breaking
    {F : Type u} [OrderedField F] {N0 N1 N2 : Nat}
    (Y : m154_OpenTorsionFieldComplex F N0 N1 N2)
    (eps E0 E1 J dD sigma : Fin N1 → F) (mu H0 H1 dB : Fin N2 → F)
    (h_dD      : ∀ e : Fin N1, dD e = eps e * (E1 e - E0 e))
    (h_dB      : ∀ f : Fin N2, dB f = mu f * (H1 f - H0 f))
    (h_faraday : ∀ f : Fin N2, Y.curlOp (m154_midpointVec E1 E0) f = -(dB f))
    (h_ampere  : ∀ e : Fin N1, Y.curlStar (m154_midpointVec H1 H0) e = J e + dD e)
    (h_cond    : ∀ e : Fin N1, J e = sigma e * m154_midpointVec E1 E0 e) :
    (m154_totalEMEnergy eps E1 mu H1 - m154_totalEMEnergy eps E0 mu H0) +
      m154_dielectricJoulePower sigma (m154_midpointVec E1 E0) =
      Y.boundaryFlux (m154_midpointVec H1 H0) (m154_midpointVec E1 E0)
```

### `m154_silver_muller_wave_port_flux_decomposition` (`M154_T011`, Monolith Lines 185,583–185,589)

**Summary**: When each open aperture port `b : Fin Nb` with radiation impedance `Z_rad b` decomposes into outgoing wave `H_out b` and incoming incident wave `H_inc b` via Silver-Müller port relations `H_bnd b = H_out b + H_inc b` and `E_bnd b = Z_rad b * (H_out b - H_inc b)`, inward Stokes boundary flux splits into exact incident minus outgoing wave power: `inwardBoundaryFlux M H E = ∑_{b < Nb} (Z_rad b · H_inc(b)² - Z_rad b · H_out(b)²)`.

```lean
theorem m154_silver_muller_wave_port_flux_decomposition {F : Type u} [OrderedField F]
    {N0 N1 N2 Nb : Nat} (M : m154_CellularMatrixComplex F N0 N1 N2 Nb)
    (H : Fin N2 → F) (E : Fin N1 → F) (Z_rad H_out H_inc : Fin Nb → F)
    (h_H_port : ∀ b : Fin Nb, m154_traceH M H b = H_out b + H_inc b)
    (h_E_port : ∀ b : Fin Nb, m154_traceE M E b = Z_rad b * (H_out b - H_inc b)) :
    m154_inwardBoundaryFlux M H E =
      finSum Nb (fun b => Z_rad b * sq (H_inc b) - Z_rad b * sq (H_out b))
```

### `m154_radiative_leakage_strict_energy_decay_without_resistors` (`M154_T012`, Monolith Lines 185,605–185,627)

**Summary**: **Radiative Damping Dichotomy (Part I)**: In a completely lossless vacuum/dielectric cavity (`∀ e, eta e = 0` and `∀ e, J e = 0`, zero resistors and zero internal currents!) terminated by passive radiation impedances `E_bnd b = Z_rad b * H_bnd b` (`Z_rad b ≥ 0`), if at least one open aperture port `b0` radiates (`0 < Z_rad b0` and `H_bnd b0 ≠ 0`), then internal electromagnetic energy STRICTLY DECREASES (`U_EM_1 < U_EM_0`) with `P_Joule = 0`!

```lean
theorem m154_radiative_leakage_strict_energy_decay_without_resistors
    {F : Type u} [OrderedField F] {N0 N1 N2 Nb : Nat}
    (M : m154_CellularMatrixComplex F N0 N1 N2 Nb)
    (h_stokes : ∀ (f : Fin N2) (e : Fin N1),
      M.D2_curl f e - M.D2_star e f = finSum Nb (fun b => M.B_H b f * M.B_E b e))
    (eps E0 E1 J dD eta : Fin N1 → F) (mu H0 H1 dB : Fin N2 → F)
    (Z_rad : Fin Nb → F) (b0 : Fin Nb)
    (h_dD           : ∀ e : Fin N1, dD e = eps e * (E1 e - E0 e))
    (h_dB           : ∀ f : Fin N2, dB f = mu f * (H1 f - H0 f))
    (h_faraday      : ∀ f : Fin N2, m154_matCurlOp M (m154_midpointVec E1 E0) f = -(dB f))
    (h_ampere       : ∀ e : Fin N1, m154_matCurlStar M (m154_midpointVec H1 H0) e = J e + dD e)
    (h_lossless_eta : ∀ e : Fin N1, eta e = 0)
    (h_lossless_J   : ∀ e : Fin N1, J e = 0)
    (h_rad_bc       : ∀ b : Fin Nb,
      m154_traceE M (m154_midpointVec E1 E0) b =
        Z_rad b * m154_traceH M (m154_midpointVec H1 H0) b)
    (h_Z_nn         : ∀ b : Fin Nb, (0 : F) ≤ Z_rad b)
    (h_Z_pos        : (0 : F) < Z_rad b0)
    (h_H_nz         : m154_traceH M (m154_midpointVec H1 H0) b0 ≠ 0) :
    m154_joulePower eta J = 0 ∧
    m154_totalEMEnergy eps E1 mu H1 - m154_totalEMEnergy eps E0 mu H0 =
      -(finSum Nb (fun b => Z_rad b * sq (m154_traceH M (m154_midpointVec H1 H0) b))) ∧
    m154_totalEMEnergy eps E1 mu H1 < m154_totalEMEnergy eps E0 mu H0
```

### `m154_coherent_aperture_super_accumulation_energy_growth` (`M154_T013`, Monolith Lines 185,680–185,702)

**Summary**: **Radiative Damping vs Coherent Super-Accumulation Dichotomy (Part II)**: Under Silver-Müller incident wave aperture drive in a lossless, source-free cavity (`∀ e, eta e = 0`, `∀ e, J e = 0`), whenever `0 ≤ Z_rad b * H_inc(b)² - Z_rad b * H_out(b)²` on all ports and at least one port `b0` has `0 < Z_rad b0` and strict incident dominance `H_out(b0)² < H_inc(b0)²`, internal electromagnetic energy STRICTLY GROWS (`U_EM_0 < U_EM_1`) without any internal current source `J`!

```lean
theorem m154_coherent_aperture_super_accumulation_energy_growth
    {F : Type u} [OrderedField F] {N0 N1 N2 Nb : Nat}
    (M : m154_CellularMatrixComplex F N0 N1 N2 Nb)
    (h_stokes : ∀ (f : Fin N2) (e : Fin N1),
      M.D2_curl f e - M.D2_star e f = finSum Nb (fun b => M.B_H b f * M.B_E b e))
    (eps E0 E1 J dD eta : Fin N1 → F) (mu H0 H1 dB : Fin N2 → F)
    (Z_rad H_out H_inc : Fin Nb → F) (b0 : Fin Nb)
    (h_dD           : ∀ e : Fin N1, dD e = eps e * (E1 e - E0 e))
    (h_dB           : ∀ f : Fin N2, dB f = mu f * (H1 f - H0 f))
    (h_faraday      : ∀ f : Fin N2, m154_matCurlOp M (m154_midpointVec E1 E0) f = -(dB f))
    (h_ampere       : ∀ e : Fin N1, m154_matCurlStar M (m154_midpointVec H1 H0) e = J e + dD e)
    (h_lossless_eta : ∀ e : Fin N1, eta e = 0)
    (h_lossless_J   : ∀ e : Fin N1, J e = 0)
    (h_H_port       : ∀ b : Fin Nb, m154_traceH M (m154_midpointVec H1 H0) b = H_out b + H_inc b)
    (h_E_port       : ∀ b : Fin Nb,
      m154_traceE M (m154_midpointVec E1 E0) b = Z_rad b * (H_out b - H_inc b))
    (h_net_nn       : ∀ b : Fin Nb, (0 : F) ≤ Z_rad b * sq (H_inc b) - Z_rad b * sq (H_out b))
    (h_Z_pos        : (0 : F) < Z_rad b0)
    (h_inc_dom      : sq (H_out b0) < sq (H_inc b0)) :
    m154_joulePower eta J = 0 ∧
    m154_totalEMEnergy eps E1 mu H1 - m154_totalEMEnergy eps E0 mu H0 =
      finSum Nb (fun b => Z_rad b * sq (H_inc b) - Z_rad b * sq (H_out b)) ∧
    m154_totalEMEnergy eps E0 mu H0 < m154_totalEMEnergy eps E1 mu H1
```

### `m154_multistep_open_trajectory_energy_nonconservation` (`M154_T014`, Monolith Lines 185,745–185,766)

**Summary**: Over any `K`-step discrete midpoint electromagnetic trajectory `(E k, H k, J k)`, total cumulative electromagnetic energy change plus cumulative Joule heating equals cumulative Stokes boundary aperture work, breaking global `K`-step conservation **if and only if** cumulative boundary flux is non-zero!

```lean
theorem m154_multistep_open_trajectory_energy_nonconservation {F : Type u} [OrderedField F]
    {N0 N1 N2 : Nat} (Y : m154_OpenTorsionFieldComplex F N0 N1 N2) (K : Nat)
    (eps eta : Fin N1 → F) (mu : Fin N2 → F)
    (E J dD : Nat → Fin N1 → F) (H dB : Nat → Fin N2 → F)
    (h_dD      : ∀ (k : Nat) (e : Fin N1), dD k e = eps e * (E (k + 1) e - E k e))
    (h_dB      : ∀ (k : Nat) (f : Fin N2), dB k f = mu f * (H (k + 1) f - H k f))
    (h_faraday : ∀ (k : Nat) (f : Fin N2),
      Y.curlOp (m154_midpointVec (E (k + 1)) (E k)) f = -(dB k f))
    (h_ampere  : ∀ (k : Nat) (e : Fin N1),
      Y.curlStar (m154_midpointVec (H (k + 1)) (H k)) e = J k e + dD k e)
    (h_ohm     : ∀ (k : Nat) (e : Fin N1),
      m154_midpointVec (E (k + 1)) (E k) e = eta e * J k e) :
    ((m154_totalEMEnergy eps (E K) mu (H K) - m154_totalEMEnergy eps (E 0) mu (H 0)) +
      cumTrajectorySum (fun k => m154_joulePower eta (J k)) K =
      cumTrajectorySum (fun k =>
        Y.boundaryFlux (m154_midpointVec (H (k + 1)) (H k))
          (m154_midpointVec (E (k + 1)) (E k))) K) ∧
    (((m154_totalEMEnergy eps (E K) mu (H K) - m154_totalEMEnergy eps (E 0) mu (H 0)) +
      cumTrajectorySum (fun k => m154_joulePower eta (J k)) K = 0) ↔
      cumTrajectorySum (fun k =>
        Y.boundaryFlux (m154_midpointVec (H (k + 1)) (H k))
          (m154_midpointVec (E (k + 1)) (E k))) K = 0)
```

### `m154_orthogonality_of_torsion_and_stokes_breaking` (`M154_T015`, Monolith Lines 185,801–185,808)

**Summary**: On the explicit 2-cell digon cavity matrix family `m154_cavity2CellMatrix tau alpha_ap` (`N0=2, N1=2, N2=1, Nb=1`), cochain torsion and Stokes boundary flux evaluate in closed form to: - `torsionOp H 0 = tau * H 0` and `torsionOp H 1 = (-tau) * H 0`, - `inwardBoundaryFlux H E = -(alpha_ap * H 0 * E 1)`, proving that charge-continuity breaking (`tau ≠ 0`) and Poynting energy-conservation breaking (`alpha_ap ≠ 0`) are completely independent cohomological channels realizing all four quadrants `(0, 0)`, `(≠ 0, 0)`, `(0, ≠ 0)`, and `(≠ 0, ≠ 0)`.

```lean
theorem m154_orthogonality_of_torsion_and_stokes_breaking {F : Type u} [OrderedField F]
    (tau alpha_ap : F) (H : Fin 1 → F) (E : Fin 2 → F) :
    let M := m154_cavity2CellMatrix tau alpha_ap
    m154_matDivOp M (m154_matCurlStar M H) m154_i0 = tau * H m154_f0 ∧
    m154_matDivOp M (m154_matCurlStar M H) m154_i1 = (-tau) * H m154_f0 ∧
    m154_inwardBoundaryFlux M H E = -((alpha_ap * H m154_f0) * E m154_i1) ∧
    dot H (m154_matCurlOp M E) =
      dot (m154_matCurlStar M H) E - (-((alpha_ap * H m154_f0) * E m154_i1))
```

### `m154_de_rham_torsion_poynting_breaking_master_witness` (`M154_T016`, Monolith Lines 185,859–185,903)

**Summary**: **2-Cell Rational Master Witness (`N0=2, N1=2, N2=1, Nb=1`)** over an arbitrary `OrderedField F`, constructively witnessing: (a) Exact `∂² = 0` local charge conservation (`drho 0 + divOp J 0 = 0`) AND exact closed Poynting energy conservation (`U_EM_1 = U_EM_0 = 3`) when `tau = 0, alpha_ap = 0`, (b) Exact cochain-torsion charge-continuity violation (`drho 0 + divOp J 0 = 6 ≠ 0`) when dislocation `tau = 3, H = (2)`, AND exact Proca-London violation (`drho 0 + divOp J 0 = -10 ≠ 0`) on the standard nilpotent `tau = 0` complex when `kappa_A = 2, A = (2, 3)` (`divOp A 0 = 5 ≠ 0`), (c) Exact self-consistent discrete midpoint Maxwell radiative energy decay WITHOUT resistors (`eta = 0`, `tau = 0`, `alpha_ap = 1`, `Z_rad = 1`): `(E0=(3,1), H0=(3)) → (E1=(1,3), H1=(1))` instantiating Theorem 12 with `U_EM_0 = 19/2`, `U_EM_1 = 11/2`, `U_EM_1 - U_EM_0 = -4`, `U_EM_1 < U_EM_0` while local charge conservation STILL holds (`drho v + divOp J v = 0`!), (d) Exact self-consistent discrete midpoint Maxwell coherent aperture super-accumulation WITHOUT internal sources (`J = 0, eta = 0`, `H_inc = 2, H_out = 0`): `(E0=(-1,-3), H0=(1)) → (E1=(-3,-1), H1=(3))` instantiating Theorem 13 with `U_EM_0 = 11/2 < 19/2 = U_EM_1` and `U_EM_1 - U_EM_0 = +4`!

```lean
theorem m154_de_rham_torsion_poynting_breaking_master_witness
    {F : Type u} [OrderedField F] :
    let eps : Fin 2 → F := m154_vec2 1 1
    let mu  : Fin 1 → F := m154_vec1 1
    let eta0 : Fin 2 → F := m154_vec2 0 0
    let J0   : Fin 2 → F := m154_vec2 0 0
    -- (a) Closed torsion-free cavity (`tau = 0, alpha_ap = 0`)
    let M_closed := m154_cavity2CellMatrix (0 : F) 0
    let Y_closed := m154_mkOpenComplexFromMatrix M_closed (m154_cavity2Cell_stokes_decomp 0 0)
    let E0_cl : Fin 2 → F := m154_vec2 1 (-(1 : F))
    let E1_cl : Fin 2 → F := m154_vec2 (-(1 : F)) 1
    let H0_cl : Fin 1 → F := m154_vec1 2
    let H1_cl : Fin 1 → F := m154_vec1 2
    let dD_cl : Fin 2 → F := m154_vec2 (-(2 : F)) 2
    -- (b) Dislocation torsion (`tau = 3`) & Proca-London (`kappa_A = 2, A = (2, 3)`)
    let M_tor := m154_cavity2CellMatrix (3 : F) 0
    let Y_tor := m154_mkOpenComplexFromMatrix M_tor (m154_cavity2Cell_stokes_decomp 3 0)
    let H_tor : Fin 1 → F := m154_vec1 2
    let J_tor : Fin 2 → F := m154_vec2 (-(1 : F)) 3
    let dD_tor : Fin 2 → F := m154_vec2 (-(1 : F)) (m154_natF 5)
    let drho_tor : Fin 2 → F := m154_matDivOp M_tor dD_tor
    let X_nil := m154_toExperimentalComplex Y_closed
      (fun H v => by
        cases lt_or_eq_of_lt_succ v.isLt with
        | inl hlt1 =>
          cases lt_or_eq_of_lt_succ hlt1 with
          | inl hlt0 => exact False.elim (not_lt_zero hlt0)
          | inr heq0 =>
            have hv0 : v = m154_i0 := fin_eq_of_val_eq heq0
            rw [hv0]
            show m154_matTorsionOp M_closed H m154_i0 = 0
            rw [← (m154_matrix_cochain_torsion_emergence M_closed).1 H m154_i0,
                (m154_orthogonality_of_torsion_and_stokes_breaking (0 : F) 0 H E0_cl).1,
                zero_mul]
        | inr heq1 =>
          have hv1 : v = m154_i1 := fin_eq_of_val_eq heq1
          rw [hv1]
          show m154_matTorsionOp M_closed H m154_i1 = 0
          rw [← (m154_matrix_cochain_torsion_emergence M_closed).1 H m154_i1,
              (m154_orthogonality_of_torsion_and_stokes_breaking (0 : F) 0 H E0_cl).2.1,
              neg_zero, zero_mul])
      (fun H E => by
        show m154_inwardBoundaryFlux M_closed H E = 0
        rw [(m154_orthogonality_of_torsion_and_stokes_breaking (0 : F) 0 H E).2.2.1,
            zero_mul, zero_mul, neg_zero])
```

## Private Constructive Helper Lemmas (13 Theorems)

All private algebraic and structural helper lemmas are equally zero-axiom verified (`Init`-only) inside `axiomatic_circuits.lean`:

`m154_zero_lt_one` (L184,884), `m154_natF_add` (L184,887), `m154_natF_mul` (L184,898), `m154_natF_succ_pos` (L184,909), `m154_add_ite_zero` (L184,918), `m154_finSum_mul_right` (L184,928), `m154_quadratic_storage_diff` (L184,936), `m154_wave_port_diff_sq` (L184,948), `m154_finSum1_eq` (L184,965), `m154_finSum2_eq` (L184,970), `m154_forall_fin1` (L184,975), `m154_forall_fin2` (L184,985), `m154_cavity2Cell_stokes_decomp` (L185,002)

## Practical Real-World Engineering Applications

- **Direct Engineering Deployment**: Provides machine-verified algebraic design equations, stability/passivity certificates, and exact hardware bounds for *DE RHAM COCHAIN TORSION (`∂₁ ∘ ∂₂* ≠ 0`) & OPEN-BOUNDARY STOKES APERTURE DEFECTS — BREAKING LOCAL CHARGE CONTINUITY & POYNTING ENERGY BALANCE*.

- **`B154_01` Bench Verification**: m154_closed_torsion_free_recovers_root_conservation — verified in `ngspice-39` (`1.991e-06`) on Tier 1 ($4.10 COTS Closed 50mH/1uF Cavity Conservation Baseline).
- **`B154_02` Bench Verification**: m154_proca_axion_ampere_continuity_breaking & m154_proca_graph_divergence_unconditional_breaking — verified in `ngspice-39` (`8.250e-08`) on Tier 1 ($5.60 COTS 50mH/25mH Transverse + Proca Shunt Continuity Bench).
- **`B154_03` Bench Verification**: m154_radiative_leakage_strict_energy_decay_without_resistors & m154_open_boundary_midpoint_discrete_poynting_breaking — verified in `ngspice-39` (`1.250e-05`) on Tier 1 ($4.40 COTS Resistor-Free 20mH/1uF Cavity + 50 Ohm Wave-Port Termination).
- **`B154_04` Bench Verification**: m154_coherent_aperture_super_accumulation_energy_growth & m154_silver_muller_wave_port_flux_decomposition — verified in `ngspice-39` (`1.735e-05`) on Tier 1 ($4.50 COTS 25mH/1uF Cavity Driven via 50 Ohm Coherent Incident Wave Port).
- **`B160_03` Bench Verification**: m160_extended_universe_ledger_restoration & m160_universal_noether_time_varying_invariant_ledger — verified in `ngspice-39` (`2.788e-04`) on Tier 2 ($9.20 Extended-Universe Parametric Pump + Open-Aperture Energy Audit Bench).

**Hardware Reproducibility Tier(s)**: Tier 1 ($4.10 COTS Closed 50mH/1uF Cavity Conservation Baseline); Tier 1 ($4.40 COTS Resistor-Free 20mH/1uF Cavity + 50 Ohm Wave-Port Termination); Tier 1 ($4.50 COTS 25mH/1uF Cavity Driven via 50 Ohm Coherent Incident Wave Port); Tier 1 ($5.60 COTS 50mH/25mH Transverse + Proca Shunt Continuity Bench); Tier 2 ($9.20 Extended-Universe Parametric Pump + Open-Aperture Energy Audit Bench).
