# FieldLean (`v1.84.0`)

[![Verify Lean 4.15.0](https://github.com/ai-personas/field-lean/actions/workflows/verify-lean.yml/badge.svg)](https://github.com/ai-personas/field-lean/actions/workflows/verify-lean.yml)
[![Verify SPICE Suite](https://github.com/ai-personas/field-lean/actions/workflows/verify-spice.yml/badge.svg)](https://github.com/ai-personas/field-lean/actions/workflows/verify-spice.yml)
[![Verify Simulator](https://github.com/ai-personas/field-lean/actions/workflows/verify-simulator.yml/badge.svg)](https://github.com/ai-personas/field-lean/actions/workflows/verify-simulator.yml)
[![Web Lab Pages](https://github.com/ai-personas/field-lean/actions/workflows/pages.yml/badge.svg)](https://ai-personas.github.io/field-lean/)
[![DOI](https://zenodo.org/badge/github/1498956654.svg)](https://doi.org/10.5281/zenodo.25278540)
[![License](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Constructive, dependency-free formalization of multiphysics circuit theory in stock **Lean 4.15.0** (`Init`-only, zero axioms), paired with a **368-netlist `ngspice-39` verification suite**, a **Python 3 discrete-gradient MNA simulator**, and a live **[HTML5 Canvas Circuit Lab](https://ai-personas.github.io/field-lean/)**.

Every result is built bottom-up from `[OrderedField F]` and `[NonOrderedField K]` (`GF5`, `ComplexExt F`), cellular cochains, graph incidence matrices, and branch constitutive laws—conservation laws, passivity ceilings, and conservation-breaking dichotomies emerge algebraically rather than by postulate.

## Repository Map (`v1.84.0`)

| Component | Path | Verified Scope |
| :--- | :--- | :--- |
| **Lean 4.15.0 Proofs** | [`lean/axiomatic_circuits.lean`](lean/axiomatic_circuits.lean) · [`lakefile.toml`](lakefile.toml) | 176-module monolith (`M01–M176` + `S27`, **6,769 theorems**, **5,050/5,050** `#print axioms` PASS) + verified standalone [`M177–M185`](lean/) monographs (**+217** `#print axioms` PASS; `-DwarningAsError=true`) |
| **SPICE Hardware Suite** | [`spice/`](spice/) · [`run_all_spice_benchmarks_v176.py`](spice/03_runners_and_results/run_all_spice_benchmarks_v176.py) | **378/378 PASS** across 78 `ngspice-39` packs (`Packs 1–66` for `M01–M176` + `Packs 67–73` for `M178–M184` + `Packs 74–77` for `M177` + `Pack 78` for `M185`) |
| **Python MNA Simulator** | [`simulator/`](simulator/) · [`simulator/checks/`](simulator/checks/) | 22-axiom discrete-gradient MNA engine (`numpy`) + 20 automated verification oracles (`M01–M185`) |
| **HTML5 Browser Labs** | [Live Web Labs](https://ai-personas.github.io/field-lean/) · [`web/`](web/) | 8 zero-dependency interactive circuit, solid-state water purification, cosmic/emergent cooling & categorical Casimir browser labs |
| **Catalogs & Graphics** | [`docs/`](docs/) · [`graphics/`](graphics/) | [`THEOREM_ENCYCLOPEDIA_INDEX.md`](docs/THEOREM_ENCYCLOPEDIA_INDEX.md), 185 per-module catalogs (`docs/theorems/`), illustrated diagrams |
| **Preprints & LaTeX** | [`papers/`](papers/) · [Releases](https://github.com/ai-personas/field-lean/releases) | [Flagship v1.76 preprint](papers/01_flagship_and_frontier_preprints/field_lean_v176_arxiv_preprint.pdf), 183 per-module preprints, visual guides, encyclopedia, LaTeX sources; 8,332 individual theorem PDFs attached to Release `v1.76.0` |

## Highlights

- **Flagship Overview (`v1.76.0`)** — Full architecture, zero-axiom Lean 4.15.0 foundation, and 324-netlist SPICE verification across 176 modules ([PDF](papers/01_flagship_and_frontier_preprints/field_lean_v176_arxiv_preprint.pdf)).
- **Categorical Root Kernel, Emergent Calculus & Casimir/Fluctuation Hardware (`M177`)** — Setoid-enriched categorical kernel, Redheffer–Ramsauer tunneling, Pfaffian/Braess/Lazarus fault calculus, and grounded Casimir–Boyer anti-stiction, Zobel EMI recycling, and cold damping (`85/85` zero-axiom theorems, `16/16` COTS SPICE Packs 74–77; [M177](docs/theorems/Module_177.md)).
- **Categorical Casimir Cohomology & Topological Vacuum Engineering (`M185`)** — Hochschild 2- & 3-cocycle cavity gluing, passive Smith-chart quantum-levitation traps (`u_★ = 7/25`), `GF5` `-1/12 ↦ 2` vs. 3D `B_4` Clausen–von Staudt base change, `1,000,000`-defect Kramers cloaks, 4D Tesseract Second-Chern & `su(2)_L ⊕ su(2)_R` anti-stiction, `EP_2/EP_3` Jordan hyper-forces, Wilczek–Zee dark-vault Berry torques, Fresnel-drag Hawking shear ratchets, Casimir Braess paradox, and `1,000,000`-tile Boucherot stiction firewalls (`60/60` zero-axiom theorems including Borromean 3-body rings, double-well memory, Pendry `T_ev <= 1` heat bounds, 8D Octonion Fourth-Chern & `EP_4` `1,000x` hyper-sensors; `10/10` COTS SPICE Pack 78; [M185](docs/theorems/Module_185.md) · [Categorical Casimir Lab](https://ai-personas.github.io/field-lean/m185_categorical_casimir_cohomology_lab.html)).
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
lake build AxiomaticCircuits

# Run kernel #print axioms zero-axiom audits
bash lean/verify_zero_axioms.sh        # 5,050/5,050 monolith checks
bash lean/verify_zero_axioms.sh --m176 # standalone M176 monograph

# Or compile a standalone monograph directly
lean -DwarningAsError=true --tstack=131072 lean/m176_non_ordered_field_self_sustaining_generation_monograph.lean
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
Launch the live deployment at **[ai-personas.github.io/field-lean](https://ai-personas.github.io/field-lean/)** or open [`web/field_lean_circuit_lab.html`](web/field_lean_circuit_lab.html) locally.

## Authorship, Citation & License

- **Author:** Ramesh Ganesan, with substantial code, proof-engineering, and drafting assistance from **Google Gemini**.
- **Scope:** Lean proofs are kernel-checked by stock Lean 4.15.0 with zero external axioms and SPICE netlists are reproduced in `ngspice-39`; physical interpretations, prose, and hardware extrapolations remain exploratory and open to scrutiny via Issues and PRs.
- **Citation & Archives:** See [`CITATION.cff`](CITATION.cff) · Zenodo DOI [`10.5281/zenodo.25357644`](https://doi.org/10.5281/zenodo.25357644) (latest: [`10.5281/zenodo.25278540`](https://doi.org/10.5281/zenodo.25278540)) · Software Heritage [`swh:1:snp:b42165144c78668e0ca82078018c5993320022eb`](https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https://github.com/ai-personas/field-lean).
- **Docs & Policy:** [`CHANGELOG.md`](CHANGELOG.md) · [`ROADMAP.md`](ROADMAP.md) · [`CONTRIBUTING.md`](CONTRIBUTING.md) · [`SECURITY.md`](SECURITY.md) · [`CODE_OF_CONDUCT.md`](CODE_OF_CONDUCT.md) · [Apache-2.0 License](LICENSE).
