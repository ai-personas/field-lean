# Open-Source Community Research Roadmap

This roadmap tracks completed milestones through **`v1.93.0`** (`192` zero-axiom Lean 4.15.0 modules unified in the single deduplicated `102`-file `FieldLean.All` DAG — `37,518` audited constants, `262,294` edges, `0` axioms — `B01–B11` bridges, `74` `DiscoveredTheorems`, `15` formal `.lean` hardware specs, `ngspice-39` netlist packs, and `30` Python verification suites / `531` tests) in a text-only zero-binary Git repository.

## Completed Milestones (`v1.76.0`–`v1.93.0`)

- **`M01–M176` (`Core` + `Waves/W01–W07a`)** — Discrete coboundary/Tellegen graph algebra, Itoh–Abe discrete-gradient MNA, weighted/open-system balance dichotomies, passive/active COTS topologies, and `GF5` / `ComplexExt F` algebraic models.
- **`M177` (`FieldLean.Categorical`)** — Setoid-enriched open-port categories and Redheffer star composition.
- **`M178–M184` (`FieldLean.Frontier.M178..M184`)** — Capacitive deionization charge-shuttling models, radiative sky-window thermal networks ([`web/m183_radiative_sky_window_cooling_lab.html`](web/m183_radiative_sky_window_cooling_lab.html)), and transient electrothermal models ([`web/m184_transient_electrothermal_cooling_lab.html`](web/m184_transient_electrothermal_cooling_lab.html)).
- **`M185` (`M185Part1` + `M185`)** — Hochschild 2-/3-cocycle cavity gluing and Smith-chart impedance matching.
- **`M186–M189` (`FieldLean.Frontier.M186..M189` + `FieldLean.HardwareDag`)** — Monoidal COTS-stock synthesis, 2D PCB/CMOS guard-band clearance proofs, binary/ASCII `HardwareSerialization` round-trips, and `Specs 01–15`.
- **`M190–M192` (`FieldLean.Frontier.M190..M192` + `B10`)** — Multi-system photovoltaic networks and higher-dimensional CW-complex / 3D-IC network topologies.
- **Constructive Continuum MNA ODE, CW Kirchhoff–Hodge Matrix-Tree, SKY130 DRC/Blind-LVS GDSII Compiler & 40-Instruction RV32I Pipeline (`v1.92.9`–`v1.93.0`)** — Constructive FTC Parts I–II, Chasles additivity, trichotomy-free clamped-integral `realLnPos`, Bishop–Bridges Prop. 5.4 derivative bounds, Banach–Picard `realLim` implicit midpoint solver, charge-controlled nonlinear-capacitance Itoh–Abe energy balance, and $C^3 \implies O(h^2)$ global convergence (`ConstructiveCalculus`, `ConstructiveMnaOde`); ring-polymorphic Setoid CW chain homotopy towers (`Int` subdivided $\mathbb{RP}^2$ $H_1$ order-2 torsion) and general-`(n, E)` Kirchhoff Matrix-Tree Theorem (`detMat L = T_G(g)`) + two-tree effective-resistance ratio (`CwKirchhoffHodge`); multi-port boundary-pin SKY130 positive-spacing DRC, 4-sided centered via-cut enclosure, tag-blind geometric LVS, and strict `List UInt8` `PROPATTR`/`PROPVALUE` + `SREF` GDSII v6.0 round-trips (`VerifiedFoundryGdsCompiler`, `spec_m188_ir_base`); and a 40-instruction RV32I 5-stage forwarded pipeline with linear non-livelock progress (`n ≤ 3k`), true `EX/MEM`-stage memory, PC-preserving bubble drain, binary byte-IMEM decode, and `IALIGN=32`/load/store alignment trap soundness (`VerifiedRv32iPipeline`).
- **Single-DAG & Zero-Binary Cleanup** — Eliminated duplicate monoliths/monographs/extracts, purged 1.49 GB of binary images/PDFs/ZIPs from the Git tree, added cached every-commit Lean CI, and hardened Zenodo/Software Heritage contract verification.

## Upcoming Priorities

1. **Real EDA Tooling Integration (`Yosys` / `OpenROAD` / `KLayout` / `Magic`)**: Connect the `M187–M189` layout specifications and `HardwareSerialization` codecs to open-source RTL synthesis and Sky130A DRC/LVS signoff tools in CI.
2. **Continuum & Optional Mathlib Bridge**: Build an opt-in companion Lake package mapping constructive `OrderedField F` and `ComplexExt F` onto Mathlib's `ℝ` and `ℂ` while keeping core `FieldLean` `Init`-only.
3. **Offline Web Lab Consolidation**: Upgrade [`web/field_lean_circuit_lab.html`](web/field_lean_circuit_lab.html) and `M180–M184` labs to eliminate external CDN scripts.
4. **Benchtop Hardware Replication**: Publish oscilloscope datasets and KiCad hardware packages comparing physical COTS boards against `spice/` netlists.

See [`CONTRIBUTING.md`](CONTRIBUTING.md) and [New Module Proposal](.github/ISSUE_TEMPLATE/new_module_proposal.md) to contribute.
