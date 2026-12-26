# FieldLean — `ngspice` Hardware Verification Suite (`v1.94.0`)

This directory contains the companion `ngspice` COTS benchmark reports, standalone netlists, and Python verification runners cross-checking **FieldLean** (`v1.94.0`, covering the canonical [`FieldLean/`](../../FieldLean/) domains — `Algebra/`, `Circuits/`, `Physics/`, `Hardware/`, `Topology/`, and `Synthesis/` — across **85 SPICE packs / `465/465 PASS`**; on-disk pack directory names `pack_67_m178`..`pack_85_m192_b10_3dic_topological_foundry` and historical report filenames retain their original runner identifiers for CI backward compatibility).

## Verification Summary (`v1.94.0`)

- **Total Coverage:** **465 / 465 PASS (100.0%)** across **85 SPICE packs** spanning the canonical [`FieldLean/`](../../FieldLean/) libraries (`Algebra/`, `Circuits/`, `Physics/`, `Hardware/`, `Topology/`, `Synthesis/`):
  - `PHYSICAL_COTS`: **349** (`75.1%`) — pure passive `R/L/C/K`, diodes, BJTs, MOSFETs, switches, and native nonlinear elements.
  - `HYBRID_ANALOG`: **50** (`10.8%`) — COTS + linear controlled blocks.
  - `BEHAVIORAL_EMUL`: **66** (`14.2%`) — behavioral ODE emulations.
- **Standalone CI-Verified Packs (`Packs 67–85`, tracked directly in [`netlists/`](netlists/) and aligned by canonical `FieldLean/` domain):**
  - **[`FieldLean/Physics/`](../../FieldLean/Physics/) — Desalination & Purification (`20` primary netlists):** [`pack_67_m178`](netlists/pack_67_m178/) (capacitive desalination), [`pack_68_m179`](netlists/pack_68_m179/) (`GF5` vortex), [`pack_69_m180`](netlists/pack_69_m180/) (3-stage purifier), [`pack_70_m181`](netlists/pack_70_m181/) (projective honeycomb), and [`pack_71_m182`](netlists/pack_71_m182/) (sub-Debye intercalation).
  - **[`FieldLean/Physics/`](../../FieldLean/Physics/) — Thermal & Radiative Networks (`8` netlists):** [`pack_72_m183`](netlists/pack_72_m183/) (radiative sky-window cooling) and [`pack_73_m184`](netlists/pack_73_m184/) (non-equilibrium Manley–Rowe thermal networks).
  - **[`FieldLean/Algebra/`](../../FieldLean/Algebra/) — Categorical Open-Port Hardware (`16` netlists):** [`pack_74_m177`](netlists/pack_74_m177/), [`pack_75_m177_emergent`](netlists/pack_75_m177_emergent/), [`pack_76_m177_grand_emergent`](netlists/pack_76_m177_grand_emergent/), and [`pack_77_m177_casimir_zpe`](netlists/pack_77_m177_casimir_zpe/) (monoidal open-port, Redheffer–Ramsauer, Pfaffian/Braess, and Casimir–Boyer benchmarks).
  - **[`FieldLean/Physics/`](../../FieldLean/Physics/) — Categorical Casimir & `EP_4` Sensors (`10` netlists):** [`pack_78_m185_categorical_casimir`](netlists/pack_78_m185_categorical_casimir/) (Hochschild cavity cocycles, Smith-chart matching, and `EP_4` sensors).
  - **[`FieldLean/Hardware/`](../../FieldLean/Hardware/) — Foundry & RTL/GDSII Synthesis (`40` netlists):** [`pack_79_m186_categorical_stock_oneshot`](netlists/pack_79_m186_categorical_stock_oneshot/) (COTS stock synthesis), [`pack_80_m187_lean_to_gerber_foundry`](netlists/pack_80_m187_lean_to_gerber_foundry/) (PCB tiles & Gerber foundry), [`pack_81_m188_universal_ir_pcb_and_gdsii`](netlists/pack_81_m188_universal_ir_pcb_and_gdsii/) (dual Gerber/GDSII hardware IR), and [`pack_82_m189_sync_rtl_sta_cts_mixed_signal_gdsii`](netlists/pack_82_m189_sync_rtl_sta_cts_mixed_signal_gdsii/) (synchronous RTL/STA/CTS signoff).
  - **[`FieldLean/Physics/`](../../FieldLean/Physics/) — Multi-System Photovoltaics (`17` netlists):** [`pack_83_m190_photovoltaic_multisystem`](netlists/pack_83_m190_photovoltaic_multisystem/) (chiral circulator, shift-current PV, shade equalizers, crack tomography, and skewed-Wheatstone duplexer).
  - **[`FieldLean/Topology/`](../../FieldLean/Topology/) & [`FieldLean/Synthesis/`](../../FieldLean/Synthesis/) — Higher-Dimensional Topologies & 3D-IC Foundry (`30` netlists):** [`pack_84_m191_topology_2d_3d_4d_nd`](netlists/pack_84_m191_topology_2d_3d_4d_nd/) (`10` netlists: Calderón cloaking, 4D tesseract, `{7,3}` hyperbolic mesh, and Brunnian interlocks) & [`pack_85_m192_b10_3dic_topological_foundry`](netlists/pack_85_m192_b10_3dic_topological_foundry/) (`20` netlists: `PG(2,3)` NoCs, Haah syndrome BIST, and `PTM` 3D-IC TSV buses).

## Directory Layout

- [`reports/`](reports/) — Markdown verification and bench-reality audit reports (`M133`, `M173–M176`, `WAVE12`, `WAVE13`, `SPICE_BENCHMARK_REPORT`, `SPICE_BENCH_REALITY_REPORT`, `SPICE_SCRUTINY_AND_ROBUSTNESS_AUDIT`).
- [`netlists/`](netlists/) — Standalone `.cir` netlists (`pack_67`–`pack_85` and `M134`/`M135`/`M173`/`M176` decks).
- [`runners/`](runners/) — Python `ngspice` verification runners and benchmark ledgers.

## Quick Start

```bash
# Run individual standalone COTS decks in batch mode:
ngspice -b verification/spice/netlists/pack_83_m190_photovoltaic_multisystem/b190_01_chiral_circulator_shift_current_fresnel_ebd_nonfoster.cir

# Run companion ngspice-coupled pytest oracles:
pytest -v verification/simulator/checks/check_m175_complex_field_smith_phasor.py \
          verification/simulator/checks/check_m190_photovoltaic_multisystem_theorems.py
```

Full pack-by-pack breakdown: [`docs/THEOREM_INDEX.md`](../../docs/THEOREM_INDEX.md).
