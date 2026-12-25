# Open-Source Community Research Roadmap

This roadmap tracks completed milestones through **`v1.94.0`** (`192` zero-axiom Lean 4.15.0 modules unified in the single deduplicated `102`-file root [`FieldLean/`](../FieldLean/) DAG — `37,518` library constants + `21,379` spec constants, `0` axioms — `12` synthesis bridges, `23` Weil 2-jet modules, `15` formal `.lean` hardware specs, `ngspice-39` netlist packs, and `30` Python verification suites / `531` tests) in a text-only zero-binary Git repository.

## Completed Milestones (`v1.76.0`–`v1.94.0`)

- **`M01–M176` (`FieldLean/Algebra/` + `FieldLean/Circuits/`)** — Discrete coboundary/Tellegen graph algebra, Itoh–Abe discrete-gradient MNA, weighted/open-system balance dichotomies, passive/active COTS topologies, and `GF5` / `ComplexExt F` algebraic models.
- **`M177` (`FieldLean.Algebra.SymmetricMonoidalCategory`)** — Setoid-enriched open-port categories and Redheffer star composition.
- **`M178–M184` (`FieldLean/Physics/`)** — Capacitive deionization charge-shuttling models, radiative sky-window thermal networks ([`web/m183_radiative_sky_window_cooling_lab.html`](../web/m183_radiative_sky_window_cooling_lab.html)), and transient electrothermal models ([`web/m184_transient_electrothermal_cooling_lab.html`](../web/m184_transient_electrothermal_cooling_lab.html)).
- **`M185` (`FieldLean/Physics/Casimir*.lean`)** — Hochschild 2-/3-cocycle cavity gluing and Smith-chart impedance matching.
- **`M186–M189` (`FieldLean/Hardware/` + `FieldLean/Hardware/Specs/`)** — Monoidal COTS-stock synthesis, 2D PCB/CMOS guard-band clearance proofs, binary/ASCII `GdsiiGerberVerilogCodecs` round-trips, and `Specs 01–15`.
- **`M190–M192` (`FieldLean/Physics/PhotovoltaicMultisystem` + `FieldLean/Topology/`)** — Multi-system photovoltaic networks and higher-dimensional CW-complex / 3D-IC network topologies.
- **Constructive Continuum MNA ODE, CW Kirchhoff–Hodge Matrix-Tree, SKY130 DRC/Blind-LVS GDSII Compiler & 40-Instruction RV32I Pipeline (`v1.92.9`–`v1.93.0`)** — Constructive FTC Parts I–II, Chasles additivity, trichotomy-free clamped-integral `realLnPos`, Bishop–Bridges Prop. 5.4 derivative bounds, Banach–Picard `realLim` implicit midpoint solver, charge-controlled nonlinear-capacitance Itoh–Abe energy balance, and $C^3 \implies O(h^2)$ global convergence (`FieldLean/Analysis/`); ring-polymorphic Setoid CW chain homotopy towers (`Int` subdivided $\mathbb{RP}^2$ $H_1$ order-2 torsion) and general-`(n, E)` Kirchhoff Matrix-Tree Theorem (`detMat L = T_G(g)`) + two-tree effective-resistance ratio (`FieldLean/Topology/KirchhoffMatrixTreeHomology`); multi-port boundary-pin SKY130 positive-spacing DRC, 4-sided centered via-cut enclosure, tag-blind geometric LVS, and strict `List UInt8` `PROPATTR`/`PROPVALUE` + `SREF` GDSII v6.0 round-trips (`FieldLean/Hardware/Sky130GdsiiCompiler`); and a 40-instruction RV32I 5-stage forwarded pipeline with linear non-livelock progress (`n ≤ 3k`), true `EX/MEM`-stage memory, PC-preserving bubble drain, binary byte-IMEM decode, and `IALIGN=32`/load/store alignment trap soundness (`FieldLean/Hardware/Rv32iFiveStagePipeline`).
- **Domain-First Repository Restructure (`v1.94.0`)** — Promoted `FieldLean/` to repo root (`8` clean domain folders + `Audit/` + `All.lean`), consolidated `lakefile.toml` into `9` domain libraries, isolated non-Lean tooling under `verification/`, and streamlined `README.md`.

## Upcoming Priorities

1. **Real EDA Tooling Integration (`Yosys` / `OpenROAD` / `KLayout` / `Magic`)**: Connect the `FieldLean/Hardware/` specifications and `GdsiiGerberVerilogCodecs` to open-source RTL synthesis and Sky130A DRC/LVS signoff tools in CI.
2. **Continuum & Optional Mathlib Bridge**: Build an opt-in companion Lake package mapping constructive `OrderedField F` and `ComplexExt F` onto Mathlib's `ℝ` and `ℂ` while keeping core `FieldLean` `Init`-only.
3. **Offline Web Lab Consolidation**: Upgrade [`web/field_lean_circuit_lab.html`](../web/field_lean_circuit_lab.html) and `M180–M184` labs to eliminate external CDN scripts.
4. **Benchtop Hardware Replication**: Publish oscilloscope datasets and KiCad hardware packages comparing physical COTS boards against `verification/spice/` netlists.

See [`.github/CONTRIBUTING.md`](../.github/CONTRIBUTING.md) and [New Module Proposal](../.github/ISSUE_TEMPLATE/new_module_proposal.md) to contribute.
