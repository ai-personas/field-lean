# FieldLean

[![Verify Lean 4.15.0](https://github.com/ai-personas/field-lean/actions/workflows/verify-lean.yml/badge.svg)](https://github.com/ai-personas/field-lean/actions/workflows/verify-lean.yml)
[![DOI](https://zenodo.org/badge/github/1498956654.svg)](https://doi.org/10.5281/zenodo.25278540)
[![Verify SPICE Suite](https://github.com/ai-personas/field-lean/actions/workflows/verify-spice.yml/badge.svg)](https://github.com/ai-personas/field-lean/actions/workflows/verify-spice.yml)
[![Verify Simulator](https://github.com/ai-personas/field-lean/actions/workflows/verify-simulator.yml/badge.svg)](https://github.com/ai-personas/field-lean/actions/workflows/verify-simulator.yml)
[![Sync Zenodo & SWH](https://github.com/ai-personas/field-lean/actions/workflows/sync-zenodo-swh-citation.yml/badge.svg)](https://github.com/ai-personas/field-lean/actions/workflows/sync-zenodo-swh-citation.yml)
[![License](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

A constructive, dependency-free formalization of algebraic circuit theory, discrete cellular cochains, non-ordered field network models, bottom-up constructive real/transcendental analysis, and compositional hardware layout specifications in stock **Lean 4.15.0** (`Init`-only, zero Mathlib, zero axioms, zero postulated laws), organized as a **single deduplicated canonical 96-file DAG** (`FieldLean.All`) in a **text-only zero-binary Git repository**.

Every theorem is built bottom-up from elementary constructive definitions—spanning the complete number and transcendental tower (`Nat → Int → FieldLeanRat → QuadExt → CauchyReal → exp / sinh / cosh / tanh / sin / cos / sinc / π`), `[NonOrderedField K]` (`GF5`, `ComplexExt F`), cellular incidence matrices, and microscopic branch constitutive laws.

## Verify in Lean 4.15.0

`elan` automatically selects `leanprover/lean4:v4.15.0` from [`lean-toolchain`](lean-toolchain).

```bash
ulimit -s unlimited

# Build single canonical 192-module (96-file) DAG & run kernel CollectAxioms (trustLevel := 0)
lake build
bash lean/verify_zero_axioms.sh --unified
bash lean/verify_zero_axioms.sh --specs

# Verify single-DAG wiring, zero duplicate files, and zero smuggled law hypotheses
python3 scripts/sync_and_verify_extracts.py
python3 scripts/verify_bottom_up_zero_postulation.py --strict

# Verify Zenodo DOI, Software Heritage SWHID & CITATION.cff archival contract
python3 scripts/sync_zenodo_swh_citation.py --check-contract
```

See [`lean/README.md`](lean/README.md) for per-module `--kernel-module` auditing and Lake library details.

## Canonical Proof Architecture (`v1.92.2`)

| Layer | Path | Scope |
| :--- | :--- | :--- |
| **Canonical Proof DAG** | [`lean/FieldLean/All.lean`](lean/FieldLean/All.lean) | Single deduplicated Lean 4.15.0 DAG (`96` `.lean` files) connecting all **192 modules** (`M01–M192`), `33,109` kernel-audited constants (`235,868` edges, `0` axioms, `-DwarningAsError=true`) |
| **Constructive Continuum & Transcendentals** | [`RationalModel.lean`](lean/FieldLean/RationalModel.lean) · [`AlgebraicReal.lean`](lean/FieldLean/AlgebraicReal.lean) · [`ConstructiveReal.lean`](lean/FieldLean/ConstructiveReal.lean) · [`ConstructiveAnalysisExp.lean`](lean/FieldLean/ConstructiveAnalysisExp.lean) · [`ConstructiveTrig.lean`](lean/FieldLean/ConstructiveTrig.lean) | Zero-axiom `FieldLeanRat`, quadratic extensions $\mathbb{Q}(\sqrt{d})$, Bishop–Bridges `CauchyReal` (`realLim`, `realSqrt`), Cauchy-product `exp`/`sinh`/`cosh`/`tanh` (Boltzmann, Brillouin, Shockley), and `sin`/`cos`/`sinc`/`π` bisection enclosure (`[314/100, 315/100]`) |
| **Core, Waves & Frontier** | [`Core.lean`](lean/FieldLean/Core.lean) · [`Waves/`](lean/FieldLean/Waves/) · [`Frontier/`](lean/FieldLean/Frontier/) | `M01–M176` (`Core` + `W01–W07a`), `M177` ([`Categorical.lean`](lean/FieldLean/Categorical.lean)), and `M178–M192` (`Frontier/M178..M192` + [`HardwareDag.lean`](lean/FieldLean/HardwareDag.lean)) |
| **Bridges & Emergent Lifts** | [`Bridges/`](lean/FieldLean/Bridges/) · [`Emergent/`](lean/FieldLean/Emergent/) | `B01–B11` cross-domain bridges, `74` [`DiscoveredTheorems`](lean/FieldLean/DiscoveredTheorems.lean), and `22` `Emergent` modules across `GF5` & Weil 2-jets |
| **Bottom-Up Laws & Codecs** | [`BottomUpDerivations.lean`](lean/FieldLean/BottomUpDerivations.lean) · [`HardwareSerialization.lean`](lean/FieldLean/HardwareSerialization.lean) | Microscopic derivations of Landauer, Clausius, Carnot, Foster, Euler, and trigonometric laws; byte/ASCII `RS-274X` & `GDSII` round-trips; `FrontierAxiomAudit`; [`Discovery.lean`](lean/FieldLean/Discovery.lean) |
| **Hardware Specifications** | [`lean/specs/`](lean/specs/) | `3` shared IR bases (`M187–M189`) + **15** declarative `.lean` hardware specification modules (`Specs 01–15`) |
| **Catalogs & LaTeX Sources** | [`docs/THEOREM_ENCYCLOPEDIA_INDEX.md`](docs/THEOREM_ENCYCLOPEDIA_INDEX.md) · [`papers/MANIFEST.md`](papers/MANIFEST.md) | `192` per-module theorem catalogs ([`docs/theorems/`](docs/theorems/)) and plain-text `.tex` technical report sources ([`papers/06_latex_sources_and_directories/`](papers/06_latex_sources_and_directories/)) |

## Technical Scope

- **Foundations & Open-System Balance Dichotomies (`M01–M176`)** — Discrete coboundary/Tellegen laws, Itoh–Abe discrete-gradient integrators, weighted/open-boundary energy-balance dichotomies (`M153–M160`), passive & active COTS topologies (`M161–M172`), nonlinear $LC$ harmonic rectification & parametric thresholds (`M173–M174`), and algebraic models over `GF5` & `ComplexExt F` (`M175–M176`) · [Wave 12 Catalog](docs/WAVE12_NONCONSERVATIVE_OPEN_SYSTEM_THEOREMS_M153_M160.md) · [Module 176](docs/theorems/Module_176.md)
- **Categorical Open-Port Algebra (`M177`, `M185`)** — Setoid-enriched open-port categories, Redheffer star composition, Hochschild 2-/3-cocycles, and Smith-chart impedance matching · [Module 177](docs/theorems/Module_177.md) · [Module 185](docs/theorems/Module_185.md)
- **Electrochemical & Electrothermal Circuit Models (`M178–M184`)** — Capacitive deionization charge-recovery models (`M178–M182`), radiative sky-window thermal networks (`M183`), and transient electrothermal models (`M184`) · [Module 182](docs/theorems/Module_182.md) · [Module 183](docs/theorems/Module_183.md) · [Module 184](docs/theorems/Module_184.md)
- **Compositional Layout Guard-Bands & Python Prototype Emitters (`M186–M189`)** — Monoidal 2D guard-band clearance proofs, binary/ASCII codec round-trips in Lean, and companion Python netlist/Gerber/GDSII prototype emitters · [Module 186](docs/theorems/Module_186.md) · [Module 187](docs/theorems/Module_187.md) · [Module 188](docs/theorems/Module_188.md) · [Module 189](docs/theorems/Module_189.md)
- **Photovoltaic & Higher-Dimensional Network Topology (`M190–M192`, `B10`)** — Multi-stage PV impedance/MPPT networks (`M190`) and constructive CW-complex / higher-dimensional lumped-network graph topologies (`M191–M192`) · [Module 190](docs/theorems/Module_190.md) · [Module 191](docs/theorems/Module_191.md) · [Module 192](docs/theorems/Module_192.md)

## Complementary Numerical & Circuit Suites

| Suite | Path | Summary |
| :--- | :--- | :--- |
| **`ngspice` Netlist Suite** | [`spice/`](spice/) | COTS & behavioral `.cir` benchmarks and Python runners cross-checking circuit models in `ngspice-39` |
| **Python MNA Simulator & Oracles** | [`simulator/`](simulator/) | Discrete-gradient MNA engine, Python layout prototype emitters (`m186`–`m189`), and `27` `pytest` numerical verification suites (`516` tests) |
| **Interactive HTML5 Web Labs** | [`web/`](web/) | 12 browser-based interactive circuit and thermal labs, including [`m183_radiative_sky_window_cooling_lab.html`](web/m183_radiative_sky_window_cooling_lab.html) and [`m184_transient_electrothermal_cooling_lab.html`](web/m184_transient_electrothermal_cooling_lab.html) |

## Authorship, Citation & License

- **Author:** Ramesh Ganesan, with proof-engineering, code, and drafting assistance from **Google Gemini**.
- **Scope:** All Lean theorems are kernel-checked in stock Lean 4.15.0 with zero axioms (`propext = Quot.sound = Classical.choice = sorryAx = 0`) and zero postulated physical or transcendental laws; physical models represent lumped-circuit and algebraic idealizations.
- **Citation & Archives:** See [`CITATION.cff`](CITATION.cff) · Zenodo DOI [`10.5281/zenodo.25546514`](https://doi.org/10.5281/zenodo.25546514) (latest: [`10.5281/zenodo.25278540`](https://doi.org/10.5281/zenodo.25278540)) · Software Heritage [`swh:1:snp:1900ab44bb35cdd6313dd7e4d6f2d63d641328d3`](https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https://github.com/ai-personas/field-lean).
- **Project:** [`CHANGELOG.md`](CHANGELOG.md) · [`ROADMAP.md`](ROADMAP.md) · [`CONTRIBUTING.md`](CONTRIBUTING.md) · [`SECURITY.md`](SECURITY.md) · [`CODE_OF_CONDUCT.md`](CODE_OF_CONDUCT.md) · [Apache-2.0 License](LICENSE).
