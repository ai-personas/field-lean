# FieldLean — Python Simulator, Foundry Compilers & Verification Oracles

This directory contains the reference Python Modified Nodal Analysis (MNA) simulator, companion layout/foundry prototype compilers (`m186`–`m189`), and **30** `pytest` verification suites (**531 passed** tests, including byte-level GDSII v6.0 & RS-274X Gerber round-trip and audit-script regression checks).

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
| 1 | `check_electrochem_math.py` | Butler-Volmer kinetics, Nernst equilibrium, electrochemical balances |
| 2 | `check_electromech_math.py` | Electromechanical MEMS coupling and energy conservation |
| 3 | `check_electrothermal_math.py` | Joule heating, Fourier thermal conduction, entropy/energy balances |
| 4 | `check_electrothermal_yee2d_jacobians.py` | Analytical Jacobians for electrothermal and 2D Yee-grid elements |
| 5 | `check_gdsii_gerber_roundtrip.py` | Byte-level GDSII v6.0 (13 core opcodes, odd-length NUL padding, signed XY) & RS-274X Gerber round-trip checks aligned with Lean `HardwareSerialization` |
| 6 | `check_josephson_math.py` | RCSJ Josephson junction dynamics and flux quantization |
| 7 | `check_josephson_mems_jacobians.py` | Analytical Jacobians for Josephson and MEMS nonlinear elements |
| 8 | `check_lean_gds_gerber_roundtrip.py` | Lean-to-Python GDSII/Gerber bridge check |
| 9 | `check_m175_complex_field_smith_phasor.py` | Module 175 `ComplexExt(Fraction)` & Smith-chart phasor oracle |
| 10 | `check_m176_nonordered_ambient_coupled_oscillation.py` | Module 176 `GF5`, `ComplexExt(Fraction)`, and `SciPy DOP853` oracle |
| 11 | `check_m177_categorical_open_port_foundation.py` | Module 177 categorical open-port composition oracle |
| 12 | `check_m178_self_powered_scale_invariant_water_filter.py` | Module 178 electrochemical water-filter oracle |
| 13 | `check_m179_gf5_vortex_2d_nps_and_spice_benchmark.py` | Module 179 `GF5` vortex & 2D NPS benchmark oracle |
| 14 | `check_m180_total_solid_state_water_purifier.py` | Module 180 solid-state water purifier oracle |
| 15 | `check_m181_pure_math_theorem_tournament.py` | Module 181 pure-math verification oracle |
| 16 | `check_m182_zero_litho_seawater_purifier.py` | Module 182 zero-litho seawater purifier oracle |
| 17 | `check_m183_radiative_sky_window_cooler.py` | Module 183 radiative sky-window cooler oracle |
| 18 | `check_m184_transient_electrothermal_cooling.py` | Module 184 transient electrothermal cooling oracle |
| 19 | `check_m185_categorical_casimir_cocycles.py` | Module 185 categorical / cocycle & `SL(2)` cascade oracle |
| 20 | `check_m186_categorical_stock_oneshot_synthesis.py` | Module 186 COTS-stock one-shot synthesis oracle |
| 21 | `check_m187_lean_to_fab_foundry_compiler.py` | Module 187 PCB DRC/DFM & Gerber/drill compiler oracle |
| 22 | `check_m188_universal_monoidal_ir_pcb_and_gdsii.py` | Module 188 universal IR, PCB & binary GDSII compiler oracle |
| 23 | `check_m189_sync_rtl_sta_cts_and_mixed_signal_gdsii.py` | Module 189 synchronous RTL/STA/CTS & mixed-signal GDSII oracle |
| 24 | `check_m190_photovoltaic_multisystem_theorems.py` | Module 190 photovoltaic multi-system theorem oracle |
| 25 | `check_m191_topology_2d_3d_4d_nd.py` | Module 191 2D/3D/4D/ND topology oracle |
| 26 | `check_m192_b10_3dic_topological_foundry.py` | Module 192 3D-IC & topological foundry oracle |
| 27 | `check_piezo_electrochem_jacobians.py` | Analytical Jacobians for piezoelectric and electrochemical elements |
| 28 | `check_piezo_math.py` | Piezoelectric constitutive relations and resonance |
| 29 | `check_yee2d_math.py` | 2D Maxwell Yee-grid waveguide and discrete Poynting theorem |
