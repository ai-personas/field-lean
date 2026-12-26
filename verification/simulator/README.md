# FieldLean — Python Simulator, Foundry Compilers & Verification Oracles

This directory contains the reference Python Modified Nodal Analysis (MNA) simulator, companion layout/foundry prototype compilers (`m186_*`–`m189_*`), and **30** `pytest` verification suites (**531 passed** tests, including byte-level GDSII v6.0 & RS-274X Gerber round-trip and audit-script regression checks). Note that the `m186_*`–`m189_*` compiler scripts and `check_m175_*`–`check_m192_*` check scripts retain legacy `m*` filename prefixes for test and CLI stability while verifying the canonical `FieldLean/<Domain>/` modules (see [`FieldLean/Hardware/`](../../FieldLean/Hardware/) and [`docs/THEOREM_INDEX.md`](../../docs/THEOREM_INDEX.md)).

## Core Simulator & Foundry Compilers

- **`field_lean_circuit_simulator.py`** — First-principles implicit midpoint MNA engine implementing discrete branch constitutive laws and topological incidence matrices (36 built-in tests).
- **`m186_categorical_stock_oneshot_compiler.py`** — Categorical COTS-stock circuit synthesis compiler.
- **`m187_lean_to_fab_foundry_compiler.py`** — PCB layout, DRC/DFM audit, and RS-274X Gerber / Excellon drill emitter (`GerberWriter`).
- **`m188_universal_ir_pcb_and_gdsii_compiler.py`** — Universal monoidal hardware IR lowering to PCB Gerber and binary Calma GDSII v6.0 (`BinaryGdsiiWriter` & `decode_binary_gdsii_stream`).
- **`m189_sync_rtl_sta_cts_mixed_signal_gdsii_compiler.py`** — Synchronous RTL/STA/CTS mixed-signal SoC GDSII v6.0 emitter (`BinaryGdsWriter`, `audit_soc_gdsii_drc_and_lvs`).

### Alignment with Lean 4 Verified Codecs

`BinaryGdsiiWriter` (`m188`) and `BinaryGdsWriter` (`m189`) emit identical big-endian Calma GDSII v6.0 record framing across the 13 core opcodes (`HEADER 0x0002`, `BGNLIB 0x0102`, `LIBNAME 0x0206`, `UNITS 0x0305`, `BGNSTR 0x0502`, `STRNAME 0x0606`, `BOUNDARY 0x0800`, `LAYER 0x0D02`, `DATATYPE 0x0E02`, `XY 0x1003` 5-point closed contour, `ENDEL 0x1100`, `ENDSTR 0x0700`, `ENDLIB 0x0400`), aligned with [`FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean`](../../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean).

### Running the Simulator & Test Suite

```bash
python3 verification/simulator/field_lean_circuit_simulator.py
pytest
```

## Standalone Verification Oracles (`checks/` — 30 Suites, 531 Tests)

| # | Script | Domain / Verification Scope |
| --- | --- | --- |
| 1 | `check_audit_script_regressions.py` | Zero-postulation 11-gate audit & citation-contract regression suite |
| 2 | `check_electrochem_math.py` | Butler-Volmer kinetics, Nernst equilibrium, electrochemical balances |
| 3 | `check_electromech_math.py` | Electromechanical MEMS coupling and energy conservation |
| 4 | `check_electrothermal_math.py` | Joule heating, Fourier thermal conduction, entropy/energy balances |
| 5 | `check_electrothermal_yee2d_jacobians.py` | Analytical Jacobians for electrothermal and 2D Yee-grid elements |
| 6 | `check_gdsii_gerber_roundtrip.py` | Byte-level GDSII v6.0 (13 core opcodes, odd-length NUL padding, signed XY) & RS-274X Gerber round-trip checks aligned with Lean `GdsiiGerberVerilogCodecs` |
| 7 | `check_josephson_math.py` | RCSJ Josephson junction dynamics and flux quantization |
| 8 | `check_josephson_mems_jacobians.py` | Analytical Jacobians for Josephson and MEMS nonlinear elements |
| 9 | `check_lean_gds_gerber_roundtrip.py` | Lean-to-Python GDSII/Gerber bridge check |
| 10 | `check_m175_complex_field_smith_phasor.py` | `ComplexExt(Fraction)` & Smith-chart phasor oracle |
| 11 | `check_m176_nonordered_ambient_coupled_oscillation.py` | `GF5`, `ComplexExt(Fraction)`, and `SciPy DOP853` oracle |
| 12 | `check_m177_categorical_open_port_foundation.py` | Categorical open-port composition oracle |
| 13 | `check_m178_self_powered_scale_invariant_water_filter.py` | Capacitive desalination oracle |
| 14 | `check_m179_gf5_vortex_2d_nps_and_spice_benchmark.py` | `GF5` vortex & 2D NPS benchmark oracle |
| 15 | `check_m180_total_solid_state_water_purifier.py` | Three-stage solid-state water purifier oracle |
| 16 | `check_m181_pure_math_theorem_tournament.py` | Projective honeycomb desalination oracle |
| 17 | `check_m182_zero_litho_seawater_purifier.py` | Sub-Debye seawater intercalation oracle |
| 18 | `check_m183_radiative_sky_window_cooler.py` | Radiative sky-window cooler oracle |
| 19 | `check_m184_transient_electrothermal_cooling.py` | Non-equilibrium Manley–Rowe & electrothermal cooling oracle |
| 20 | `check_m185_categorical_casimir_cocycles.py` | Casimir Hochschild cocycle & `EP_4` sensor oracle |
| 21 | `check_m186_categorical_stock_oneshot_synthesis.py` | COTS-stock one-shot synthesis oracle |
| 22 | `check_m187_lean_to_fab_foundry_compiler.py` | PCB DRC/DFM & Gerber/drill compiler oracle |
| 23 | `check_m188_universal_monoidal_ir_pcb_and_gdsii.py` | Universal IR, PCB & binary GDSII compiler oracle |
| 24 | `check_m189_sync_rtl_sta_cts_and_mixed_signal_gdsii.py` | Synchronous RTL/STA/CTS & mixed-signal GDSII oracle |
| 25 | `check_m190_photovoltaic_multisystem_theorems.py` | Photovoltaic multi-system theorem oracle |
| 26 | `check_m191_topology_2d_3d_4d_nd.py` | Higher-dimensional 2D/3D/4D/ND topology oracle |
| 27 | `check_m192_b10_3dic_topological_foundry.py` | 3D-IC & topological foundry oracle |
| 28 | `check_piezo_electrochem_jacobians.py` | Analytical Jacobians for piezoelectric and electrochemical elements |
| 29 | `check_piezo_math.py` | Piezoelectric constitutive relations and resonance |
| 30 | `check_yee2d_math.py` | 2D Maxwell Yee-grid waveguide and discrete Poynting theorem |
