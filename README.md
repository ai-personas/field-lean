# FieldLean (`v1.76.0`)

[![Lean 4.15.0](https://img.shields.io/badge/Lean-4.15.0%20Init--only-blue)](lean/)
[![Zero Axioms](https://img.shields.io/badge/Axioms-0%20propext%20%7C%200%20Quot.sound%20%7C%200%20Classical.choice%20%7C%200%20sorryAx-brightgreen)](docs/THEOREM_ENCYCLOPEDIA_INDEX.md)
[![Theorems](https://img.shields.io/badge/Theorems-6%2C769%20%28176%20modules%29-informational)](docs/THEOREM_ENCYCLOPEDIA_INDEX.md)
[![SPICE](https://img.shields.io/badge/ngspice--39-324%2F324%20PASS-success)](spice/)
[![License](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Constructive, dependency-free formalization of multiphysics circuit theory in stock **Lean 4.15.0** (`Init`-only, zero axioms), paired with a **324-netlist `ngspice-39` verification suite**, a **Python 3 discrete-gradient MNA simulator**, and an **HTML5 Canvas** browser lab.

Every result is built bottom-up from `[OrderedField F]` and `[NonOrderedField K]` (`GF5`, `ComplexExt F`), cellular cochains, graph incidence matrices, and branch constitutive laws—conservation laws, passivity ceilings, and conservation-breaking dichotomies emerge algebraically rather than by postulate.

## Repository Map (`v1.76.0`)

| Component | Path | Verified Scope |
| :--- | :--- | :--- |
| **Lean 4.15.0 Proofs** | [`lean/`](lean/) · [`lean/modules/`](lean/modules/) | 176 modules (`M01–M176` + `S27`), 262,355 lines, **6,769 theorems** (5,049 public + 1,720 private), **5,050/5,050** `#print axioms` checks passing (`-DwarningAsError=true`) |
| **SPICE Hardware Suite** | [`spice/`](spice/) · [`run_all_spice_benchmarks_v176.py`](spice/03_runners_and_results/run_all_spice_benchmarks_v176.py) | **324/324 PASS** across 66 parallel `ngspice-39` packs (`M01–M176` + `S27`) |
| **Python MNA Simulator** | [`simulator/`](simulator/) · [`simulator/checks/`](simulator/checks/) | 22-axiom discrete-gradient MNA engine (`numpy`) + 11 automated verification oracles |
| **HTML5 Browser Lab** | [`web/`](web/) | Zero-dependency interactive circuit & energy-ledger simulator ([`field_lean_circuit_lab.html`](web/field_lean_circuit_lab.html)) |
| **Catalogs & Graphics** | [`docs/`](docs/) · [`graphics/`](graphics/) | [`THEOREM_ENCYCLOPEDIA_INDEX.md`](docs/THEOREM_ENCYCLOPEDIA_INDEX.md), 176 per-module catalogs (`docs/theorems/`), illustrated diagrams |
| **Preprints & LaTeX** | [`papers/`](papers/) · [Releases](https://github.com/ai-personas/field-lean/releases) | [Flagship v1.76 preprint](papers/01_flagship_and_frontier_preprints/field_lean_v176_arxiv_preprint.pdf), 183 per-module preprints, visual guides, encyclopedia, LaTeX sources; 8,332 individual theorem PDFs attached to Release `v1.76.0` |

## Highlights

- **Flagship Overview (`v1.76.0`)** — Full architecture, zero-axiom Lean 4.15.0 foundation, and 324-netlist SPICE verification across 176 modules ([PDF](papers/01_flagship_and_frontier_preprints/field_lean_v176_arxiv_preprint.pdf)).
- **Non-Ordered Field Self-Sustaining Dynamics (`M176`)** — Autonomous oscillators, limit cycles, and open vs. closed energy dichotomies over `GF5` and `ComplexExt F` ([PDF](papers/01_flagship_and_frontier_preprints/m176_non_ordered_field_self_sustaining_energy_generation_arxiv_preprint.pdf)).
- **Constructive Complex Extension & Phasor Theory (`M175`)** — Choice-free complex inverse, sesquilinear Tellegen–Poynting, Brune passivity, and Smith-chart unitarity ([PDF](papers/01_flagship_and_frontier_preprints/m175_non_ordered_field_complex_ext_arxiv_preprint.pdf)).
- **Parametric Self-Start vs. Closed Back-Action (`M174`)** — Exact open-boundary self-start threshold ($m > 2/Q$) contrasted with closed-box back-action cancellation ([PDF](papers/01_flagship_and_frontier_preprints/m174_parametric_self_start_vs_closed_back_action_arxiv_preprint.pdf)).
- **Persistent DC Circulation in Passive LC Rings (`M173`)** — Zero-Casimir chiral symmetry breaking sustaining persistent DC current without magnets or rectifiers ([PDF](papers/01_flagship_and_frontier_preprints/m173_closed_zero_casimir_persistent_dc_conservation_breaking_arxiv_preprint.pdf)).
- **12 COTS Circuit Breakthroughs (`M161–M172`)** — Twelve hardware-verified circuit phenomena spanning holonomy, polarity reversal, chiral Foster networks, and noise circulation ([PDF](papers/01_flagship_and_frontier_preprints/m161_m172_wave13_standout_cots_circuit_breakthroughs_arxiv_preprint.pdf)).
- **Conservation-Breaking Taxonomy (`M153–M160`)** — Exact bidirectional conditions separating energy conservation from conservation breaking across eight physical realms ([PDF](papers/01_flagship_and_frontier_preprints/m153_m160_wave12_conservation_breaking_theorems_arxiv_preprint.pdf)).

## Quick Start

**1. Verify Lean 4.15.0 Proofs (Zero Axioms)**
```bash
elan toolchain install leanprover/lean4:v4.15.0
elan override set leanprover/lean4:v4.15.0
lean -DwarningAsError=true lean/m176_non_ordered_field_self_sustaining_generation_monograph.lean
bash lean/verify_zero_axioms.sh
```

**2. Run the Python Simulator & Oracles**
```bash
python3 -m venv .venv && source .venv/bin/activate
pip install -e ".[dev]"
python3 simulator/field_lean_circuit_simulator.py
pytest simulator/checks/
```

**3. Run the `ngspice-39` SPICE Suite**
```bash
python3 spice/03_runners_and_results/run_all_spice_benchmarks_v176.py
# Or run Pack 66 (M176) standalone:
python3 spice/03_runners_and_results/verify_m176_spice_suite.py
```

**4. Open the Interactive Web Lab**
Open [`web/field_lean_circuit_lab.html`](web/field_lean_circuit_lab.html) directly in any modern browser.

## Authorship, Citation & License

- **Author:** Ramesh Ganesan, with substantial code, proof-engineering, and drafting assistance from **Google Gemini**.
- **Scope:** Lean proofs are kernel-checked by stock Lean 4.15.0 with zero external axioms and SPICE netlists are reproduced in `ngspice-39`; physical interpretations, prose, and hardware extrapolations remain exploratory and open to scrutiny via Issues and PRs.
- **Citation:** See [`CITATION.cff`](CITATION.cff) (and GitHub Releases / Zenodo DOI archives).
- **Docs & Policy:** [`CHANGELOG.md`](CHANGELOG.md) · [`ROADMAP.md`](ROADMAP.md) · [`CONTRIBUTING.md`](CONTRIBUTING.md) · [`SECURITY.md`](SECURITY.md) · [`CODE_OF_CONDUCT.md`](CODE_OF_CONDUCT.md) · [Apache-2.0 License](LICENSE).
