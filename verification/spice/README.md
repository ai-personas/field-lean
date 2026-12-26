# FieldLean — `ngspice` Hardware Verification Suite (`v1.94.0`)

This directory contains the companion `ngspice` COTS benchmark reports, standalone netlists, and Python verification runners cross-checking **FieldLean** (`v1.94.0`, covering Modules `M01–M192` + `S27` across **85 SPICE packs / `465/465 PASS`**).

## Verification Summary (`v1.94.0`)

- **Total Coverage:** **465 / 465 PASS (100.0%)** across **85 packs** (`M01–M192` + `S27`):
  - `PHYSICAL_COTS`: **349** (`75.1%`) — pure passive `R/L/C/K`, diodes, BJTs, MOSFETs, switches, and native nonlinear elements.
  - `HYBRID_ANALOG`: **50** (`10.8%`) — COTS + linear controlled blocks.
  - `BEHAVIORAL_EMUL`: **66** (`14.2%`) — behavioral ODE emulations.
- **Standalone CI-Verified Packs (`Packs 67–85`, tracked directly in `netlists/`):**
  - `pack_67_m178` – `pack_71_m182` (`20` primary netlists): Capacitive desalination, `GF5` vortex, 3-stage purifier, projective honeycomb, and sub-Debye intercalation.
  - `pack_72_m183` – `pack_73_m184` (`8` netlists): Radiative sky-window and non-equilibrium Manley–Rowe thermal networks.
  - `pack_74_m177` – `pack_77_m177_casimir_zpe` (`16` netlists): Categorical open-port hardware benchmarks.
  - `pack_78_m185_categorical_casimir` (`10` netlists): Hochschild cavity cocycles, Smith-chart matching, and `EP_4` sensors.
  - `pack_79_m186` – `pack_82_m189` (`40` netlists): COTS stock synthesis, PCB tiles, dual Gerber/GDSII hardware IR, and synchronous RTL/STA/CTS signoff.
  - `pack_83_m190_photovoltaic_multisystem` (`17` netlists): Chiral circulator, shift-current PV, shade equalizers, crack tomography, and skewed-Wheatstone duplexer.
  - `pack_84_m191_topology_2d_3d_4d_nd` (`10` netlists) & `pack_85_m192_b10_3dic_topological_foundry` (`20` netlists): Higher-dimensional topologies, Calderón cloaking, Brunnian interlocks, `PG(2,3)` NoCs, and `PTM` 3D-IC TSV buses.

## Directory Layout

- [`reports/`](reports/) — Markdown verification and bench-reality audit reports (`M133`, `M173–M176`, `WAVE12`, `WAVE13`, `SPICE_BENCHMARK_REPORT`, `SPICE_BENCH_REALITY_REPORT`, `SPICE_SCRUTINY_AND_ROBUSTNESS_AUDIT`).
- [`netlists/`](netlists/) — Standalone `.cir` netlists (`pack_67`–`pack_85` and `M134`/`M135`/`M173`/`M176` decks).
- [`runners/`](runners/) — Python `ngspice` verification runners and benchmark ledgers.

## Quick Start

```bash
# Run individual standalone COTS decks in batch mode:
ngspice -b verification/spice/netlists/pack_83_m190_photovoltaic_multisystem/b190_01_chiral_circulator_shift_current_fresnel_ebd_nonfoster.cir

# Run the M175–M192 ngspice-coupled pytest oracles:
pytest -v verification/simulator/checks/check_m175_complex_field_smith_phasor.py \
          verification/simulator/checks/check_m190_photovoltaic_multisystem_theorems.py
```

Full pack-by-pack breakdown: [`docs/THEOREM_INDEX.md`](../../docs/THEOREM_INDEX.md).
