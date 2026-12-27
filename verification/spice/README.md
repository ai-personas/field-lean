# FieldLean — `ngspice` Hardware Verification Suite (`v2.0.0`)

This directory contains the companion `ngspice` COTS benchmark reports, domain-named standalone netlist packs (`pack_67_capacitive_desalination`–`pack_85_polytopes_octonions_haah_3dic_foundry`), and Python verification runners cross-checking **FieldLean** (`v2.0.0`, covering the canonical [`FieldLean/`](../../FieldLean/) domains — `Core/`, `Algebra/`, `Circuits/`, `Physics/`, `Hardware/`, `Topology/`, and `Synthesis/` — across **85 SPICE packs / `465/465 PASS`**).

## Verification Summary (`v2.0.0`)

- **Total Coverage:** **465 / 465 PASS (100.0%)** across **85 SPICE packs** spanning the canonical [`FieldLean/`](../../FieldLean/) libraries (`Algebra/`, `Circuits/`, `Physics/`, `Hardware/`, `Topology/`, `Synthesis/`):
  - `PHYSICAL_COTS`: **349** (`75.1%`) — pure passive `R/L/C/K`, diodes, BJTs, MOSFETs, switches, and native nonlinear elements.
  - `HYBRID_ANALOG`: **50** (`10.8%`) — COTS + linear controlled blocks.
  - `BEHAVIORAL_EMUL`: **66** (`14.2%`) — behavioral ODE emulations.
- **Standalone CI-Verified Packs (`Packs 67–85`, tracked directly in [`netlists/`](netlists/) and aligned by canonical `FieldLean/` domain):**
  - **[`FieldLean/Physics/`](../../FieldLean/Physics/) — Capacitive-Deionization & Polyphase Electrode Port Models (`20` primary netlists):** [`pack_67_capacitive_desalination`](netlists/pack_67_capacitive_desalination/) (lumped CDI charge-recovery ports), [`pack_68_galois_vortex_water_filter`](netlists/pack_68_galois_vortex_water_filter/) (`GF5` 5-phase commutation), [`pack_69_three_stage_water_purifier`](netlists/pack_69_three_stage_water_purifier/) (3-stage cascade), [`pack_70_projective_honeycomb_desalination`](netlists/pack_70_projective_honeycomb_desalination/) (`ℙ¹(𝔽₅)` hexagonal shared-wall lattice), and [`pack_71_sub_debye_seawater_intercalation`](netlists/pack_71_sub_debye_seawater_intercalation/) (open-chain Wronskian & Nernst-capacitor carousel).
  - **[`FieldLean/Physics/`](../../FieldLean/Physics/) — Lumped Electrothermal & Radiative Networks (`8` netlists):** [`pack_72_radiative_sky_window_cooling`](netlists/pack_72_radiative_sky_window_cooling/) (lumped radiative sky-window thermal network) and [`pack_73_non_equilibrium_electrothermal_cooling`](netlists/pack_73_non_equilibrium_electrothermal_cooling/) (multi-mode transient electrothermal & Manley–Rowe networks).
  - **[`FieldLean/Algebra/`](../../FieldLean/Algebra/) — Categorical Open-Port Hardware (`16` netlists):** [`pack_74_categorical_open_port_kernel`](netlists/pack_74_categorical_open_port_kernel/), [`pack_75_categorical_emergent_duality`](netlists/pack_75_categorical_emergent_duality/), [`pack_76_categorical_bridge_braess_braid`](netlists/pack_76_categorical_bridge_braess_braid/), and [`pack_77_categorical_casimir_cavity`](netlists/pack_77_categorical_casimir_cavity/) (monoidal open-port, Redheffer–Ramsauer, Pfaffian/Braess, and Casimir–Boyer benchmarks).
  - **[`FieldLean/Physics/`](../../FieldLean/Physics/) — Redheffer/Schur Cavity Cocycles & Jordan Resolvents (`10` netlists):** [`pack_78_categorical_casimir_cohomology`](netlists/pack_78_categorical_casimir_cohomology/) (Hochschild 2-/3-cocycles, Smith-chart quadratic minima, and `EP_n` Jordan-resolvent scaling).
  - **[`FieldLean/Hardware/`](../../FieldLean/Hardware/) — Foundry & RTL/GDSII Synthesis (`40` netlists):** [`pack_79_cots_catalog_oneshot_synthesis`](netlists/pack_79_cots_catalog_oneshot_synthesis/) (COTS stock synthesis), [`pack_80_pcb_tile_gerber_foundry`](netlists/pack_80_pcb_tile_gerber_foundry/) (PCB tiles & Gerber foundry), [`pack_81_traced_ir_pcb_and_gdsii`](netlists/pack_81_traced_ir_pcb_and_gdsii/) (dual Gerber/GDSII hardware IR), and [`pack_82_sync_rtl_sta_cts_mixed_signal_gdsii`](netlists/pack_82_sync_rtl_sta_cts_mixed_signal_gdsii/) (synchronous RTL/STA/CTS signoff).
  - **[`FieldLean/Physics/`](../../FieldLean/Physics/) — Multi-System Photovoltaics (`17` netlists):** [`pack_83_photovoltaic_multisystem`](netlists/pack_83_photovoltaic_multisystem/) (chiral circulator, shift-current PV, shade equalizers, crack tomography, and skewed-Wheatstone duplexer).
  - **[`FieldLean/Topology/`](../../FieldLean/Topology/) & [`FieldLean/Synthesis/`](../../FieldLean/Synthesis/) — Higher-Dimensional Topologies & 3D-IC Foundry (`30` netlists):** [`pack_84_higher_dim_topology_2d_3d_4d_nd`](netlists/pack_84_higher_dim_topology_2d_3d_4d_nd/) (`10` netlists: Calderón cloaking, 4D tesseract, `{7,3}` hyperbolic mesh, and Brunnian interlocks) & [`pack_85_polytopes_octonions_haah_3dic_foundry`](netlists/pack_85_polytopes_octonions_haah_3dic_foundry/) (`20` netlists: `PG(2,3)` NoCs, Haah syndrome BIST, and `PTM` 3D-IC TSV buses).

## Directory Layout

- [`reports/`](reports/) — Markdown verification and bench-reality audit reports (`algebra_complex_phasor_smith_spice_report.md`, `algebra_nonordered_oscillation_harvesters_spice_report.md`, `circuits_chiral_fluctuation_cots_spice_report.md`, `circuits_dissipative_zeno_bic_spice_report.md`, `circuits_nonconservative_open_systems_spice_report.md`, `circuits_parametric_self_start_spice_report.md`, `circuits_zero_casimir_persistent_dc_spice_report.md`, `SPICE_BENCHMARK_REPORT.md`, `SPICE_BENCH_REALITY_REPORT.md`, `SPICE_SCRUTINY_AND_ROBUSTNESS_AUDIT.md`).
- [`netlists/`](netlists/) — Standalone `.cir` netlists (`pack_67`–`pack_85` and standalone `emergent_energy_*`, `aperture_inversion_*`, `persistent_dc_*`, `nonordered_osc_*` decks).
- [`runners/`](runners/) — Python `ngspice` verification runners and benchmark ledgers.

## Quick Start

```bash
# Run individual standalone COTS decks in batch mode:
ngspice -b verification/spice/netlists/pack_83_photovoltaic_multisystem/p83_01_chiral_circulator_shift_current_fresnel_ebd_nonfoster.cir

# Run companion ngspice-coupled pytest oracles:
pytest -v verification/simulator/checks/check_complex_field_smith_phasor.py \
          verification/simulator/checks/check_photovoltaic_multisystem_theorems.py
```

Full pack-by-pack breakdown: [`docs/THEOREM_INDEX.md`](../../docs/THEOREM_INDEX.md).
