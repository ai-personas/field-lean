# FieldLean

[![Verify Lean 4.15.0](https://github.com/ai-personas/field-lean/actions/workflows/verify-lean.yml/badge.svg)](https://github.com/ai-personas/field-lean/actions/workflows/verify-lean.yml)
[![DOI](https://zenodo.org/badge/github/1498956654.svg)](https://doi.org/10.5281/zenodo.25278540)
[![Verify SPICE Suite](https://github.com/ai-personas/field-lean/actions/workflows/verify-spice.yml/badge.svg)](https://github.com/ai-personas/field-lean/actions/workflows/verify-spice.yml)
[![Verify Simulator](https://github.com/ai-personas/field-lean/actions/workflows/verify-simulator.yml/badge.svg)](https://github.com/ai-personas/field-lean/actions/workflows/verify-simulator.yml)
[![License](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

A constructive, dependency-free formalization of multiphysics circuit theory, higher-dimensional network topology, and verified hardware synthesis in stock **Lean 4.15.0** (`Init`-only, zero Mathlib, zero axioms).

Every theorem is built bottom-up from `[OrderedField F]` (constructively witnessed by `FieldLeanRat`), `[NonOrderedField K]` (`GF5`, `ComplexExt F`), cellular cochains, graph incidence matrices, and branch constitutive laws—so conservation laws, passivity ceilings, and hardware invariants emerge algebraically rather than by postulate.

## Verify in Lean 4.15.0

`elan` automatically selects `leanprover/lean4:v4.15.0` from [`lean-toolchain`](lean-toolchain).

```bash
ulimit -s unlimited

# Unified 192-module proof graph (32,161 constants, 227,585 edges, 0 axioms, 0 duplicates)
bash lean/verify_zero_axioms.sh --unified --strict-audit

# All 15 formal Lean hardware specs (14,902 constants, 0 axioms)
bash lean/verify_zero_axioms.sh --specs

# Core v1.76.0 monolith (5,050/5,050 #print axioms audits)
bash lean/verify_zero_axioms.sh
```

See [`lean/README.md`](lean/README.md) for standalone monograph targets (`--m175`..`--m189`, `--hardware-dag`) and Lake usage.

## Proof Architecture (`v1.92.1`)

| Layer | Path | Scope |
| :--- | :--- | :--- |
| **Unified Proof Graph** | [`lean/FieldLean/All.lean`](lean/FieldLean/All.lean) | Single-spine unification of **192 modules** (`M01–M192`), `32,161` kernel-audited constants (`0` axioms, `0` unused/echoed hyps, `0` duplicates, `-DwarningAsError=true`) |
| **Core & Verification** | [`lean/FieldLean/`](lean/FieldLean/) · [`RationalModel.lean`](lean/FieldLean/RationalModel.lean) | `FieldLeanRat` ground model, `UniversalMath`, `Categorical` root kernel, `BottomUpDerivations`, `HardwareSerialization`, `Discovery` auditor |
| **Bridges & Emergent Lifts** | [`Bridges/`](lean/FieldLean/Bridges/) · [`Emergent/`](lean/FieldLean/Emergent/) | `B01–B11` cross-domain bridges (incl. `B11_CategoricalStockHub`), `67` `DiscoveredTheorems`, and `22` `Emergent` modules lifting order-free laws to `GF5` & Weil 2-jets |
| **Formal Hardware Specs** | [`lean/specs/`](lean/specs/) | **15** formal `.lean` hardware specs (`Specs 01–15`) lowered over shared `M187–M189` IR bases |
| **Monolith & Extracts** | [`lean/axiomatic_circuits.lean`](lean/axiomatic_circuits.lean) · [`lean/modules/`](lean/modules/) | Unpacked `v1.76.0` monolith (`M01–M176`, `6,769` theorems), `M175–M189` monographs, and `189` CI-synced module extracts |
| **Catalogs & Preprints** | [`docs/THEOREM_ENCYCLOPEDIA_INDEX.md`](docs/THEOREM_ENCYCLOPEDIA_INDEX.md) · [`papers/`](papers/) | `192` per-module theorem catalogs ([`docs/theorems/`](docs/theorems/)), flagship & frontier preprints, and LaTeX sources |

## Research Scope

- **Foundations & Conservation Dichotomies (`M01–M176`)** — Axiomatic circuit laws, conservation-breaking taxonomy (`M153–M160`), 12 COTS circuit phenomena (`M161–M172`), persistent DC rings & parametric thresholds (`M173–M174`), and non-ordered field dynamics over `GF5` & `ComplexExt F` (`M175–M176`) · [Flagship PDF](papers/01_flagship_and_frontier_preprints/field_lean_v176_arxiv_preprint.pdf) · [M175](papers/01_flagship_and_frontier_preprints/m175_non_ordered_field_complex_ext_arxiv_preprint.pdf) · [M176](papers/01_flagship_and_frontier_preprints/m176_non_ordered_field_self_sustaining_energy_generation_arxiv_preprint.pdf)
- **Categorical Kernel & Casimir Cohomology (`M177`, `M185`)** — Setoid-enriched open-port categories, Redheffer–Ramsauer tunneling, Hochschild 2-/3-cocycles, and passive Smith-chart anti-stiction traps · [M177](docs/theorems/Module_177.md) · [M185](docs/theorems/Module_185.md)
- **Solid-State Purification & Thermal Laws (`M178–M184`)** — Bloch–Galois louver desalination (`M178–M182`) and deep-space / non-equilibrium cooling (`M183–M184`) · [M178–M182](docs/theorems/Module_182.md) · [M183](docs/theorems/Module_183.md) · [M184](docs/theorems/Module_184.md)
- **Verified Hardware Compilers (`M186–M189`)** — Functorial lowering from formal Lean specs to COTS netlists, `RS-274X` PCB Gerbers, `Sky130A` `GDSII`, and synchronous `Verilog-2005` / `STA` / `CTS` SoCs · [M186](docs/theorems/Module_186.md) · [M187](docs/theorems/Module_187.md) · [M188](docs/theorems/Module_188.md) · [M189](docs/theorems/Module_189.md)
- **Multi-System Photovoltaics (`M190`)** — 70 suites spanning chiral circulators, `GF5` dust shields, `CPA-EP2` absorption, and Weil 2-jet passive MPPT (`274/274` audited) · [M190](docs/theorems/Module_190.md)
- **Higher-Dimensional Topology & 3D-IC Signoff (`M191–M192`, `B10`, `Spec 15`)** — Constructive `RPⁿ` CW complexes, `Heis₃` Borromean holonomy, 4D/8D/`N`-D topological networks, Calderón cloaks, and 8-tier 3D-IC signoff (`1,432` public theorems) · [M191](docs/theorems/Module_191.md) · [M192](docs/theorems/Module_192.md)
- **Zero-Axiom Auditing (`FieldLean.All`)** — Concrete `FieldLeanRat` witness, `74` `DiscoveredTheorems`, `22` `FieldLean.Emergent` modules, full-environment `trustLevel := 0` kernel auditing, and a 16-rule stateful CI lexer · [All.lean](lean/FieldLean/All.lean) · [Discovery.lean](lean/FieldLean/Discovery.lean)

## Complementary Verification & Showcases

To cross-check and illustrate the Lean theorems numerically and visually, the repository also includes:

| Companion | Path | Summary |
| :--- | :--- | :--- |
| **Interactive Web Labs** | [Live Labs](https://ai-personas.github.io/field-lean/) · [`web/`](web/) | 12 zero-dependency HTML5 Canvas circuit, cooling, Casimir, and foundry showcases |
| **`ngspice` Hardware Suite** | [`spice/`](spice/) | 465 COTS netlists across 85 packs (`465/465 PASS` in CI) cross-checking physical realizations |
| **Python MNA Simulator** | [`simulator/`](simulator/) | 22-axiom discrete-gradient MNA engine, 4 foundry compilers, and 27 `pytest` verification oracles |

<details>
<summary>Optional: run the complementary Python simulator and ngspice suites</summary>

```bash
# Python simulator & 27 verification oracles
python3 -m venv .venv && source .venv/bin/activate
pip install -e ".[dev]"
python3 simulator/field_lean_circuit_simulator.py
pytest simulator/checks/

# ngspice COTS benchmark suite
python3 spice/03_runners_and_results/run_all_spice_benchmarks_v176.py
```

</details>

## Authorship, Citation & License

- **Author:** Ramesh Ganesan, with substantial proof-engineering, code, and drafting assistance from **Google Gemini**.
- **Scope:** All Lean theorems are kernel-checked in stock Lean 4.15.0 with zero axioms (`propext = Quot.sound = Classical.choice = sorryAx = 0`); physical interpretations and hardware extrapolations remain exploratory and open to review.
- **Citation & Archives:** See [`CITATION.cff`](CITATION.cff) · Zenodo DOI [`10.5281/zenodo.25472085`](https://doi.org/10.5281/zenodo.25472085) (latest: [`10.5281/zenodo.25278540`](https://doi.org/10.5281/zenodo.25278540)) · Software Heritage [`swh:1:snp:1900ab44bb35cdd6313dd7e4d6f2d63d641328d3`](https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https://github.com/ai-personas/field-lean).
- **Project:** [`CHANGELOG.md`](CHANGELOG.md) · [`ROADMAP.md`](ROADMAP.md) · [`CONTRIBUTING.md`](CONTRIBUTING.md) · [`SECURITY.md`](SECURITY.md) · [`CODE_OF_CONDUCT.md`](CODE_OF_CONDUCT.md) · [Apache-2.0 License](LICENSE).
