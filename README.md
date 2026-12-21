# FieldLean (`v1.92.1`)

[![Verify Lean 4.15.0](https://github.com/ai-personas/field-lean/actions/workflows/verify-lean.yml/badge.svg)](https://github.com/ai-personas/field-lean/actions/workflows/verify-lean.yml)
[![Verify SPICE Suite](https://github.com/ai-personas/field-lean/actions/workflows/verify-spice.yml/badge.svg)](https://github.com/ai-personas/field-lean/actions/workflows/verify-spice.yml)
[![Verify Simulator](https://github.com/ai-personas/field-lean/actions/workflows/verify-simulator.yml/badge.svg)](https://github.com/ai-personas/field-lean/actions/workflows/verify-simulator.yml)
[![Web Lab Pages](https://github.com/ai-personas/field-lean/actions/workflows/pages.yml/badge.svg)](https://ai-personas.github.io/field-lean/)
[![DOI](https://zenodo.org/badge/github/1498956654.svg)](https://doi.org/10.5281/zenodo.25278540)
[![License](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Constructive, dependency-free formalization of multiphysics circuit theory in stock **Lean 4.15.0** (`Init`-only, zero axioms), paired with a **465-netlist `ngspice-39` verification suite** (`85` packs), a **Python 3 discrete-gradient MNA simulator & synchronous RTL/STA/CTS + mixed-signal `Sky130A` `GDSII` / PCB foundry compiler** (`27` verification oracles), and **12 live [HTML5 Canvas Circuit & Foundry Labs](https://ai-personas.github.io/field-lean/)**.

Every result is built bottom-up from `[OrderedField F]` (including the constructive zero-axiom rational ground model `FieldLeanRat` / `instOrderedFieldRat` and `instFormOrderedFieldRat` via `m177_formOrderedField`) and `[NonOrderedField K]` (`GF5`, `ComplexExt F`), cellular cochains, graph incidence matrices, and branch constitutive laws—conservation laws, passivity ceilings, and conservation-breaking dichotomies emerge algebraically rather than by postulate.

## Repository Map (`v1.92.1`)

| Component | Path | Verified Scope |
| :--- | :--- | :--- |
| **Lean 4.15.0 Proofs** | [`lean/FieldLean/All.lean`](lean/FieldLean/All.lean) · [`lean/axiomatic_circuits.lean`](lean/axiomatic_circuits.lean) · [`lakefile.toml`](lakefile.toml) | **192 modules** (`M01–M192`) + Bridges `B01–B10` + `22` `FieldLean.Emergent` + `5` `FieldLeanVerification` modules unified in `FieldLean.All` (**31,948 constants** — `22,767` public user (`8,972` theorems, `12,311` definitions) + `9,181` private — **240,049 edges**, **0 axioms**, `-DwarningAsError=true`) |
| **SPICE Hardware Suite** | [`spice/`](spice/) · [`run_all_spice_benchmarks_v176.py`](spice/03_runners_and_results/run_all_spice_benchmarks_v176.py) | **465/465 PASS** across 85 `ngspice-39` packs (`Packs 1–66` for `M01–M176` + `Packs 67–85` for `M177–M192`) |
| **Python MNA Simulator** | [`simulator/`](simulator/) · [`simulator/checks/`](simulator/checks/) | 22-axiom discrete-gradient MNA engine (`numpy`), 4 deterministic foundry compilers (`M186–M189`) + 27 automated verification oracles (`M01–M192`) |
| **HTML5 Browser Labs** | [Live Web Labs](https://ai-personas.github.io/field-lean/) · [`web/`](web/) | 12 zero-dependency interactive circuit, solid-state water purification, cosmic/emergent cooling, categorical Casimir, COTS stock compiler, Lean-to-Gerber, dual PCB + `GDSII` & synchronous RTL/STA/CTS + mixed-signal `GDSII` foundry labs |
| **Catalogs & Graphics** | [`docs/`](docs/) · [`lean/specs/`](lean/specs/) · [`graphics/`](graphics/) | [`THEOREM_ENCYCLOPEDIA_INDEX.md`](docs/THEOREM_ENCYCLOPEDIA_INDEX.md), 192 per-module catalogs (`docs/theorems/`), 15 formal Lean hardware specs (`Specs 01–15`, `lean/specs/`), illustrated diagrams |
| **Preprints & LaTeX** | [`papers/`](papers/) · [Releases](https://github.com/ai-personas/field-lean/releases) | [Flagship v1.76 preprint](papers/01_flagship_and_frontier_preprints/field_lean_v176_arxiv_preprint.pdf), 183 per-module preprints, visual guides, encyclopedia, LaTeX sources; 8,332 individual theorem PDFs attached to Release `v1.76.0` |

## Highlights

- **Flagship Overview (`v1.76.0`)** — Full architecture, zero-axiom Lean 4.15.0 foundation, and 324-netlist SPICE verification across 176 modules ([PDF](papers/01_flagship_and_frontier_preprints/field_lean_v176_arxiv_preprint.pdf)).
- **Constructive Ground Model, Real Serialization & Full-Environment Kernel Audit (`FieldLeanVerification`, `v1.92.1`)** — Concrete zero-axiom `FieldLeanRat` (`OrderedField` ground witness), 7-law `BottomUpDerivations`, zero-axiom `RS-274X` Gerber & `GDSII` Real8/XY codecs (`HardwareSerialization`), `CanonicalEquivalence`, shared `Specs 01–15` IR bases (`14,851` constants, `0` axioms), full-environment `trustLevel := 0` kernel auditing (public + private), and a 16-rule stateful CI lexer ([RationalModel](lean/FieldLean/RationalModel.lean) · [HardwareSerialization](lean/FieldLean/HardwareSerialization.lean) · [Discovery](lean/FieldLean/Discovery.lean)).
- **Unified 192-Module Categorical Proof Graph & `FieldLean.Emergent` (`FieldLean.All`)** — Single-spine kernel unification (`FieldLean.UniversalMath`, coupled Bridges `B01–B10`, `field_lean_discovery` CLI), **74** cross-system `DiscoveredTheorems`, **22** `FieldLean.Emergent` modules (`Lift01–10` + `LiftAll` + `Cross01–10` + `CrossAll`, lifting 273 order-free theorems to `NonOrderedField`/`GF5`/Weil 2-jets & composing `LiftAll × M190 × M191`), and 15 unified formal hardware specs (`Specs 01–15`) ([All.lean](lean/FieldLean/All.lean) · [Emergent](lean/FieldLean/Emergent/) · [Specs](lean/specs/)).
- **2D/3D/4D/8D/`N`-D Circuit Topology & 8-Tier 3D-IC Foundry SoC (`M191–M192`, `B10`, `Spec 15`)** — Constructive `RPⁿ` CW complexes, `Heis₃` Borromean holonomy, 3D octupole & 4D tesseract BBH corners, `E₈`/24-cell/octonion circuits, fractons, Fano/`K₆` Schur DtN, hyperbolic PDNs, `N`-port Calderón cloaks, and 8-tier Prouhet–Thue–Morse 3D-IC signoff (`1,432` public zero-axiom theorems across `M191`, `M192`, `B10`, `Spec 15`, `30/30` COTS SPICE Packs 84–85; [M191](docs/theorems/Module_191.md) · [M192](docs/theorems/Module_192.md)).
- **Multi-System Photovoltaics, Topological Metamaterials & Power Conversion (`M190`)** — 70 photovoltaic suites spanning chiral Cayley circulators, `GF5` electrodynamic dust shields, `CPA-EP2` absorption, Janus PV/TR co-harvesting, Kohmoto reflectors, Weil 2-jet passive MPPT, Posicast deadbeat pre-chargers, and `P¹(𝔽₅)` spectral routing (`274/274` zero-axiom theorems, `17/17` COTS SPICE Pack 83; [M190](docs/theorems/Module_190.md)).
- **Synchronous RTL (`Verilog-2005`/`FIRRTL`), `STA`/`CTS` & Mixed-Signal `GDSII` Compiler (`M189`)** — Zero-iteration compiler functor lowering 4 SoC specs (`RV32I`, `CORDIC/SVPWM`, `DDC/SDR`, `DAB/PID`) to `Verilog-2005`/`FIRRTL`, `OCV` `STA`, zero-skew `H`-tree `CTS`, `sky130_fd_sc_hd` + analog macro `GDSII` v6.0, `SPEF`/`SDF`, and companion PCB Gerbers (`55/55` zero-axiom audits, `FieldLeanHardwareDag` `205/205`, `10/10` COTS SPICE Pack 82; [M189](docs/theorems/Module_189.md) · [RTL/STA/GDSII Lab](https://ai-personas.github.io/field-lean/m189_sync_rtl_sta_cts_gdsii_foundry_lab.html)).
- **Universal Monoidal Hardware IR & Dual PCB-Gerber + `Sky130A` CMOS `GDSII` Compiler (`M188`)** — Compositional traced monoidal IR (`MonoidalCellIR`) compiling 4 open `.lean` graph specs simultaneously into `RS-274X` PCB Gerbers and binary `Sky130A` `GDSII` P-cells with left-edge Manhattan routing, algebraic LVS/PEX equivalence, and chip-package-board co-design (`51/51` zero-axiom audits, `10/10` COTS SPICE Pack 81; [M188](docs/theorems/Module_188.md) · [Dual-Foundry Lab](https://ai-personas.github.io/field-lean/m188_universal_ir_gerber_and_gdsii_foundry_lab.html)).
- **Lean-Spec-to-Gerber One-Shot Hardware Foundry Compiler (`M187`)** — End-to-end compiler functor lowering formal Lean specs (`1 kW` PFC+LLC SMPS, `3.2 kW` 800 V EV LLC, `1M`-param Analog AI crossbar, Zobel RF AFE) to DRC-clean `RS-274X` Gerbers, drill, BOM/CPL, and trace-parasitic pre-absorption (`52/52` zero-axiom audits, `10/10` COTS SPICE Pack 80; [M187](docs/theorems/Module_187.md) · [Lean-to-Gerber Lab](https://ai-personas.github.io/field-lean/m187_lean_to_gerber_foundry_lab.html)).
- **Categorical COTS-Stock One-Shot Circuit Compiler (`M186`)** — Deterministic zero-iteration stock-netlist compiler spanning Zobel Bridged-T cascades, single-SKU Cauer ladders, lossy-LC ESR pre-absorption, `84×` Weil 2-jet tolerance shielding, and fault-immune quad-stock hardware (`51/51` zero-axiom audits, `10/10` COTS SPICE Pack 79; [M186](docs/theorems/Module_186.md) · [Stock Compiler Lab](https://ai-personas.github.io/field-lean/m186_categorical_stock_oneshot_compiler_lab.html)).
- **Categorical Root Kernel, Emergent Calculus & Casimir/Fluctuation Hardware (`M177`)** — Setoid-enriched categorical kernel, Redheffer–Ramsauer tunneling, Pfaffian/Braess/Lazarus fault calculus, and grounded Casimir–Boyer anti-stiction, Zobel EMI recycling, and cold damping (`85/85` zero-axiom theorems, `16/16` COTS SPICE Packs 74–77; [M177](docs/theorems/Module_177.md)).
- **Categorical Casimir Cohomology (`M185`)** — Hochschild 2- & 3-cocycle cavity gluing, passive Smith-chart quantum-levitation traps (`u_★ = 7/25`), `GF5` `-1/12 ↦ 2` vs. `B_4`/`B_6` base change, 4D Tesseract & 8D Octonion anti-stiction, `EP_2–EP_4` Jordan hyper-sensors, Borromean 3-body rings, and `10⁶`-tile stiction firewalls (`60/60` zero-axiom theorems, `10/10` COTS SPICE Pack 78; [M185](docs/theorems/Module_185.md) · [Casimir Cohomology Lab](https://ai-personas.github.io/field-lean/m185_categorical_casimir_cohomology_lab.html)).
- **Cosmic Space-Portal & Emergent Cooling Laws (`M183–M184`)** — Photonic-caloric `420 K` daytime deep-space cooling skin with `10⁶×` puncture isolation (`M183`) and six non-equilibrium/geometric cooling paradoxes (`M184`) (`26/26` zero-axiom theorems, `8/8` COTS SPICE Packs 72–73; [M183](docs/theorems/Module_183.md) · [M184](docs/theorems/Module_184.md) · [Space-Portal Lab](https://ai-personas.github.io/field-lean/m183_cosmic_space_portal_cooling_lab.html) · [Emergent Cooling Lab](https://ai-personas.github.io/field-lean/m184_emergent_impossible_cooling_lab.html)).
- **Solid-State Brackish & Seawater Purification Stack (`M178–M182`)** — Zero-membrane, zero-lithography $\mathbb{F}_5$/$\mathbb{P}^1(\mathbb{F}_5)\times\mathbb{Z}[\omega]\times Q_8$ Bloch–Galois louver sheets & sub-Debye crystal-cage seawater desalination (`46/46` zero-axiom theorems, `20/20` COTS SPICE Packs 67–71; [M178](docs/theorems/Module_178.md) · [M179](docs/theorems/Module_179.md) · [M180](docs/theorems/Module_180.md) · [M181](docs/theorems/Module_181.md) · [M182](docs/theorems/Module_182.md) · [Live Seawater Lab](https://ai-personas.github.io/field-lean/m182_solid_state_seawater_purifier_lab.html)).
- **Non-Ordered Field Self-Sustaining Dynamics (`M176`)** — Autonomous oscillators, limit cycles, and open vs. closed energy dichotomies over `GF5` and `ComplexExt F` ([PDF](papers/01_flagship_and_frontier_preprints/m176_non_ordered_field_self_sustaining_energy_generation_arxiv_preprint.pdf)).
- **Constructive Complex Extension & Phasor Theory (`M175`)** — Choice-free complex inverse, sesquilinear Tellegen–Poynting, Brune passivity, and Smith-chart unitarity ([PDF](papers/01_flagship_and_frontier_preprints/m175_non_ordered_field_complex_ext_arxiv_preprint.pdf)).
- **Parametric Self-Start vs. Closed Back-Action (`M174`)** — Exact open-boundary self-start threshold ($m > 2/Q$) contrasted with closed-box back-action cancellation ([PDF](papers/01_flagship_and_frontier_preprints/m174_parametric_self_start_vs_closed_back_action_arxiv_preprint.pdf)).
- **Persistent DC Circulation in Passive LC Rings (`M173`)** — Zero-Casimir chiral symmetry breaking sustaining persistent DC current without magnets or rectifiers ([PDF](papers/01_flagship_and_frontier_preprints/m173_closed_zero_casimir_persistent_dc_conservation_breaking_arxiv_preprint.pdf)).
- **12 COTS Circuit Breakthroughs (`M161–M172`)** — Twelve hardware-verified circuit phenomena spanning holonomy, polarity reversal, chiral Foster networks, and noise circulation ([PDF](papers/01_flagship_and_frontier_preprints/m161_m172_wave13_standout_cots_circuit_breakthroughs_arxiv_preprint.pdf)).
- **Conservation-Breaking Taxonomy (`M153–M160`)** — Exact bidirectional conditions separating energy conservation from conservation breaking across eight physical realms ([PDF](papers/01_flagship_and_frontier_preprints/m153_m160_wave12_conservation_breaking_theorems_arxiv_preprint.pdf)).

## Quick Start

**1. Verify Lean 4.15.0 Proofs (Zero Axioms)**
```bash
# elan auto-detects leanprover/lean4:v4.15.0 from root lean-toolchain
ulimit -s unlimited
lake build AxiomaticCircuits FieldLeanHardwareDag

# Run kernel #print axioms zero-axiom audits
bash lean/verify_zero_axioms.sh                # 5,050/5,050 monolith checks
bash lean/verify_zero_axioms.sh --unified      # unified 192-module FieldLean.All + field_lean_discovery (31,948 constants, 0 axioms)
bash lean/verify_zero_axioms.sh --specs        # all 15 unified hardware specs (14,851 constants, 0 axioms)
bash lean/verify_zero_axioms.sh --hardware-dag # unified Spine->M186..M189 import DAG (205/205 audits)
bash lean/verify_zero_axioms.sh --m189 # standalone M189 monograph (55/55 audits)
bash lean/verify_zero_axioms.sh --m188 # standalone M188 monograph (51/51 audits)
bash lean/verify_zero_axioms.sh --m187 # standalone M187 monograph (52/52 audits)
bash lean/verify_zero_axioms.sh --m186 # standalone M186 monograph (51/51 audits)
bash lean/verify_zero_axioms.sh --m176 # standalone M176 monograph

# Or compile a standalone monograph directly
lean -DwarningAsError=true --tstack=131072 lean/m189_sync_rtl_sta_cts_and_mixed_signal_gdsii_monograph.lean
```

**2. Run the Python Simulator, Foundry Compiler & Oracles**
```bash
python3 -m venv .venv && source .venv/bin/activate
pip install -e ".[dev]"
python3 simulator/field_lean_circuit_simulator.py
python3 simulator/m189_sync_rtl_sta_cts_mixed_signal_gdsii_compiler.py
python3 simulator/m188_universal_ir_pcb_and_gdsii_compiler.py
python3 simulator/m187_lean_to_fab_foundry_compiler.py
pytest simulator/checks/
```

**3. Run the `ngspice-39` SPICE Suite**
```bash
python3 spice/03_runners_and_results/run_all_spice_benchmarks_v176.py
# Or run Pack 82 (M189), Pack 81 (M188), and Pack 80 (M187) standalone:
python3 spice/03_runners_and_results/pack_82_m189_sync_rtl_sta_cts_mixed_signal_gdsii_spice.py
python3 spice/03_runners_and_results/pack_81_m188_universal_ir_pcb_and_gdsii_spice.py
python3 spice/03_runners_and_results/pack_80_m187_lean_to_gerber_foundry_spice.py
```

**4. Open the Interactive Web Labs**
Launch the live deployment at **[ai-personas.github.io/field-lean](https://ai-personas.github.io/field-lean/)** or open [`web/m189_sync_rtl_sta_cts_gdsii_foundry_lab.html`](web/m189_sync_rtl_sta_cts_gdsii_foundry_lab.html), [`web/m188_universal_ir_gerber_and_gdsii_foundry_lab.html`](web/m188_universal_ir_gerber_and_gdsii_foundry_lab.html), [`web/m187_lean_to_gerber_foundry_lab.html`](web/m187_lean_to_gerber_foundry_lab.html), and [`web/field_lean_circuit_lab.html`](web/field_lean_circuit_lab.html) locally.

## Authorship, Citation & License

- **Author:** Ramesh Ganesan, with substantial code, proof-engineering, and drafting assistance from **Google Gemini**.
- **Scope:** Lean proofs are kernel-checked by stock Lean 4.15.0 with zero external axioms and SPICE netlists are reproduced in `ngspice-39`; physical interpretations, prose, and hardware extrapolations remain exploratory and open to scrutiny via Issues and PRs.
- **Citation & Archives:** See [`CITATION.cff`](CITATION.cff) · Zenodo DOI [`10.5281/zenodo.25472085`](https://doi.org/10.5281/zenodo.25472085) (latest: [`10.5281/zenodo.25278540`](https://doi.org/10.5281/zenodo.25278540)) · Software Heritage [`swh:1:snp:1900ab44bb35cdd6313dd7e4d6f2d63d641328d3`](https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https://github.com/ai-personas/field-lean).
- **Docs & Policy:** [`CHANGELOG.md`](CHANGELOG.md) · [`ROADMAP.md`](ROADMAP.md) · [`CONTRIBUTING.md`](CONTRIBUTING.md) · [`SECURITY.md`](SECURITY.md) · [`CODE_OF_CONDUCT.md`](CODE_OF_CONDUCT.md) · [Apache-2.0 License](LICENSE).
