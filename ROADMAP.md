# Open-Source Community Research Roadmap

This roadmap tracks completed milestones through **`v1.92.1`** (`192` zero-axiom Lean 4.15.0 modules unified in the single deduplicated `FieldLean.All` DAG, `B01–B11` bridges, `74` `DiscoveredTheorems`, `15` formal `.lean` hardware specs, `ngspice-39` netlist packs, and `27` Python verification suites) in a text-only zero-binary Git repository.

## Completed Milestones (`v1.76.0`–`v1.92.1`)

- **`M01–M176` (`Core` + `Waves/W01–W07a`)** — Discrete coboundary/Tellegen graph algebra, Itoh–Abe discrete-gradient MNA, weighted/open-system balance dichotomies, passive/active COTS topologies, and `GF5` / `ComplexExt F` algebraic models.
- **`M177` (`FieldLean.Categorical`)** — Setoid-enriched open-port categories and Redheffer star composition.
- **`M178–M184` (`FieldLean.Frontier.M178..M184`)** — Capacitive deionization charge-shuttling models, radiative sky-window thermal networks ([`web/m183_radiative_sky_window_cooling_lab.html`](web/m183_radiative_sky_window_cooling_lab.html)), and transient electrothermal models ([`web/m184_transient_electrothermal_cooling_lab.html`](web/m184_transient_electrothermal_cooling_lab.html)).
- **`M185` (`M185Part1` + `M185`)** — Hochschild 2-/3-cocycle cavity gluing and Smith-chart impedance matching.
- **`M186–M189` (`FieldLean.Frontier.M186..M189` + `FieldLean.HardwareDag`)** — Monoidal COTS-stock synthesis, 2D PCB/CMOS guard-band clearance proofs, binary/ASCII `HardwareSerialization` round-trips, and `Specs 01–15`.
- **`M190–M192` (`FieldLean.Frontier.M190..M192` + `B10`)** — Multi-system photovoltaic networks and higher-dimensional CW-complex / 3D-IC network topologies.
- **Single-DAG & Zero-Binary Cleanup** — Eliminated duplicate monoliths/monographs/extracts, purged 1.49 GB of binary images/PDFs/ZIPs from the Git tree, added cached every-commit Lean CI, and hardened Zenodo/Software Heritage contract verification.

## Upcoming Priorities

1. **Real EDA Tooling Integration (`Yosys` / `OpenROAD` / `KLayout` / `Magic`)**: Connect the `M187–M189` layout specifications and `HardwareSerialization` codecs to open-source RTL synthesis and Sky130A DRC/LVS signoff tools in CI.
2. **Continuum & Optional Mathlib Bridge**: Build an opt-in companion Lake package mapping constructive `OrderedField F` and `ComplexExt F` onto Mathlib's `ℝ` and `ℂ` while keeping core `FieldLean` `Init`-only.
3. **Offline Web Lab Consolidation**: Upgrade [`web/field_lean_circuit_lab.html`](web/field_lean_circuit_lab.html) and `M180–M184` labs to eliminate external CDN scripts.
4. **Benchtop Hardware Replication**: Publish oscilloscope datasets and KiCad hardware packages comparing physical COTS boards against `spice/` netlists.

See [`CONTRIBUTING.md`](CONTRIBUTING.md) and [New Module Proposal](.github/ISSUE_TEMPLATE/new_module_proposal.md) to contribute.
