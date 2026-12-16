# FieldLean (`v1.76.0`) — Constructive Zero-Axiom Multiphysics & Circuit Theory

[![Lean 4.15.0](https://img.shields.io/badge/Lean-4.15.0%20Init--only-blue)](lean/)
[![Zero Axioms](https://img.shields.io/badge/Axioms-0%20propext%20%7C%200%20Quot.sound%20%7C%200%20Classical.choice%20%7C%200%20sorryAx-brightgreen)](docs/THEOREM_ENCYCLOPEDIA_INDEX.md)
[![Theorems](https://img.shields.io/badge/Theorems-6%2C769%20across%20176%20modules-informational)](docs/THEOREM_ENCYCLOPEDIA_INDEX.md)
[![SPICE Suite](https://img.shields.io/badge/ngspice--39-324%2F324%20PASS%20(66%20packs)-success)](spice/)
[![License](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

A constructive, dependency-free formalization of multiphysics circuit theory in stock **Lean 4.15.0** (`Init`-only, zero external imports, zero `sorryAx`, zero `Classical.choice`, zero `propext`, zero `Quot.sound`, **100.0% zero-axiom kernel verified across 6,769 theorems in 176 modules**), paired with an independent **324-netlist `ngspice-39` SPICE verification suite (324/324 PASS across 66 parallel packs)**, a **22-axiom Python 3 discrete-gradient Modified Nodal Analysis (MNA) simulator**, and an interactive **HTML5 Canvas** browser laboratory.

## Core Design Principle

Every theorem in this repository is constructed strictly bottom-up from elementary constructive `[OrderedField F]` and `[NonOrderedField K]` foundations (`GF5` and `ComplexExt F`), finite Fubini double-sum swaps, cellular cochains, `CircuitGraph` incidence matrices, and raw branch constitutive laws—without postulating conservation of energy, Clausius's Second Law, or No-Go decrees. Conservation laws, passivity ceilings, non-ordered field oscillation mechanisms, and exact conservation-breaking dichotomies emerge purely algebraically.

## Verified Scope (`v1.76.0`)

| Component | Repository Path | Verified Metrics (`v1.76.0`) |
| :--- | :--- | :--- |
| **Lean 4.15.0 Formalization** | [`lean/modules/`](lean/modules/) · [`lean/`](lean/) | **176 modules (`M01–M176` + `S27`)**, **262,355 lines (`14.50 MB`)**, **6,769 machine-checked theorems** (5,049 public + 1,720 private), **5,050/5,050 `#print axioms` audits passing** (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`, `0` custom `axiom`, `-DwarningAsError=true`) |
| **Theorem Encyclopedia & Docs** | [`docs/THEOREM_ENCYCLOPEDIA_INDEX.md`](docs/THEOREM_ENCYCLOPEDIA_INDEX.md) · [`docs/theorems/`](docs/theorems/) | **176/176** uniform per-module catalogs (`Module_01.md`–`Module_176.md`) plus Wave 12 synthesis catalog ([`docs/WAVE12_CONSERVATION_BREAKING_THEOREMS_M153_M160.md`](docs/WAVE12_CONSERVATION_BREAKING_THEOREMS_M153_M160.md)) |
| **`ngspice-39` Hardware Suite** | [`spice/`](spice/) · [`run_all_spice_benchmarks_v176.py`](spice/03_runners_and_results/run_all_spice_benchmarks_v176.py) · [`spice_results_v176_324netlists.json`](spice/03_runners_and_results/spice_results_v176_324netlists.json) | **324/324 PASS (100.0%)** across **66 parallel packs** covering 100% of `M01–M176` + `S27`, including Pack 64 (`M174`, `4/4 PASS`), Pack 65 (`M175`, `4/4 PASS`), and Pack 66 (`M176`, `6/6 PASS`) |
| **22-Axiom Python Simulator** | [`simulator/field_lean_circuit_simulator.py`](simulator/field_lean_circuit_simulator.py) · [`simulator/checks/`](simulator/checks/) | Discrete-gradient MNA engine built on `numpy` with automated invariant checks (`pytest simulator/checks/`) |
| **HTML5 Canvas Web Lab** | [`web/field_lean_circuit_lab.html`](web/field_lean_circuit_lab.html) · [`web/field_lean_two_capacitor_simulator.html`](web/field_lean_two_capacitor_simulator.html) | Zero-dependency interactive browser laboratories for real-time circuit topology and energy-ledger exploration |
| **ArXiv Preprints & Dossiers** | [`papers/01_flagship_and_frontier_preprints/`](papers/01_flagship_and_frontier_preprints/) · [`papers/04_per_module_preprints/`](papers/04_per_module_preprints/) | Flagship monograph ([`field_lean_v176_arxiv_preprint.pdf`](papers/01_flagship_and_frontier_preprints/field_lean_v176_arxiv_preprint.pdf)), Wave 14–15 synthesis ([`m174_m176_wave14_15_parametric_and_non_ordered_field_synthesis_arxiv_preprint.pdf`](papers/01_flagship_and_frontier_preprints/m174_m176_wave14_15_parametric_and_non_ordered_field_synthesis_arxiv_preprint.pdf)), 176 per-module preprints including `Module_174..176_*_arXiv_Preprint.pdf`, LaTeX sources (`papers/06_latex_sources_and_directories/`), and 1-page theorem dossiers (`papers/05_individual_theorem_pdfs/`) |

## Frontier Highlights (`M153–M176`)

### Wave 17 (`M176`, Pack 66): Emergent Non-Ordered Field Self-Sustaining Oscillation & Ambient-Coupled Energy Generation

- **M176 (Pack 66) — Emergent Non-Ordered Field Self-Sustaining Oscillation & Ambient-Coupled Energy Generation** ([`docs/theorems/Module_176.md`](docs/theorems/Module_176.md) · [`lean/modules/Module_176.lean`](lean/modules/Module_176.lean) · [`lean/m176_non_ordered_field_self_sustaining_generation_monograph.lean`](lean/m176_non_ordered_field_self_sustaining_generation_monograph.lean)): 308 public + 248 private = **556 zero-axiom theorems** (11,808 module / 19,886 monograph lines, `308/308` `#print axioms` passing) across `GF5` and `ComplexExt F`. Contrasts `OrderedField F` passive extinction and rigidity No-Go theorems against `GF5` ($\mathbb{F}_5$) period-4 autonomous oscillators, `ComplexExt F` isotropic Cayley rotors, $\mathcal{PT}$-symmetric gain-loss dimers, saturating COTS cross-coupled transconductance limit cycles (startup threshold dichotomy, completion-of-squares optimal load matching $P_{\max} = (G_0 - G_{\mathrm{coil}})^2/(4\beta)$, and discrete Riccati Lyapunov contraction), Galois-conjugate $2\omega_0$ parametric harvesters, inductorless chiral gyrator-$C$ constant-power quadrature rings, the open-ambient vs. closed-reservoir First-Law telescoping dichotomy, and $(1 + Q_s^2 / 4)\times$ complex-conjugate impedance-matched ambient rectennas (`6/6 PASS` in Pack 66 `ngspice-39`).

### Wave 16 (`M175`, Pack 65): Constructive `NonOrderedField K` & `ComplexExt F` Quadratic Extension Foundation

- **M175 (Pack 65) — Constructive Non-Ordered Field (`NonOrderedField K`), Total Choice-Free Complex Multiplicative Inverse (`ComplexExt F`), Sesquilinear Complex Phasor Tellegen–Poynting & Smith-Chart Unitarity** ([`docs/theorems/Module_175.md`](docs/theorems/Module_175.md) · [`lean/modules/Module_175.lean`](lean/modules/Module_175.lean) · [`lean/m175_non_ordered_field_complex_ext_monograph.lean`](lean/m175_non_ordered_field_complex_ext_monograph.lean)): 242 public + 296 private = **538 zero-axiom theorems** (7,027 module / 8,011 monograph lines). Decouples field algebra, $2\times 2$ Cramer solvability, and discrete Fubini graph cohomology into `NonOrderedField K`, constructs `ComplexExt F` with total `Classical.choice`-free multiplicative inverse $\mathrm{inv}\langle a,b\rangle = \langle a/(a^2+b^2), -b/(a^2+b^2)\rangle$ and `instance : NonOrderedField (ComplexExt F)`, proves impossibility of ordering `ComplexExt F`, underdamped $RLC$ complex conjugate pole factorization, Sesquilinear Complex Tellegen $\sum V_e \overline{I_e} = 0$, Complex Poynting active/reactive splitting, Brune passivity preservation $\operatorname{Re}(Z)>0 \iff \operatorname{Re}(Z^{-1})>0$, and the 3-way Smith-chart passivity/unitarity/amplification trichotomy $1 - |\Gamma|^2 = 4 Z_0 \operatorname{Re}(Z)/|Z+Z_0|^2$ (`4/4 PASS` in Pack 65 `ngspice-39`).

### Wave 14 (`M173–M174`, Packs 63–64): Closed-System & Parametric Conservation-Breaking Dichotomies

- **M174 (Pack 64) — Parametric Self-Start Threshold $m > 2/Q$ vs. Closed Self-Pump Back-Action Dichotomy** ([`docs/theorems/Module_174.md`](docs/theorems/Module_174.md) · [`lean/modules/Module_174.lean`](lean/modules/Module_174.lean)): 16 public + 25 private = **41 zero-axiom theorems** (1,753 module / 3,143 monograph lines). Derives the exact discrete open-boundary energy balance $\Delta H_{\mathrm{elec}} = W_{\mathrm{pump}} - Q_{\mathrm{Joule}}$, the bidirectional Mathieu self-start threshold $P_{\mathrm{pump}} > P_{\mathrm{diss}} \iff m > 2/Q$, the varactor-detuned limit cycle $A_*^2 = (m - 2/Q_{\mathrm{tot}})/\kappa$, and the exact closed-box variational back-action cancellation $\Delta W_{\mathrm{elec}} + \Delta W_{\mathrm{mod}} = 0$ forcing $\sum_{n<N} Q_{\mathrm{load}}(n) \le H_{\mathrm{tot}}(0)$. Verified `4/4 PASS` in `ngspice-39` (`B174_01`–`B174_04`) and `DOP853` (`1.69e-16` Hamiltonian monotonicity).
- **M173 (Pack 63) — Self-Dual Zero-Casimir Persistent DC Circulation & Hidden $SO(2)$ Angular-Momentum Breaking** ([`docs/theorems/Module_173.md`](docs/theorems/Module_173.md) · [`lean/modules/Module_173.lean`](lean/modules/Module_173.lean)): 16 public + 48 private = **64 zero-axiom theorems** (2,833 module / 4,204 monograph lines). Proves that in a 100% isolated, autonomous, lossless, zero-magnetic-field, $D_N$-symmetric, rectifier-free passive $LC$ ring, $N=3$ secretly conserves chiral angular momentum $\mathcal{L}_3$ (forcing $\overline{I_{\mathrm{loop}}}=0$), whereas $N=4$ shatters $\mathcal{L}_3$ via quartic anisotropy to sustain permanent DC circulation $\overline{I_{\mathrm{loop}}} = \pm 0.159465\text{ A}$ (`6/6 PASS` in 100% `PHYSICAL_COTS` `ngspice-39`, 20/20 Monte Carlo chiral survival).

### Wave 13 (`M161–M172`, Packs 51–62): Twelve Standout `PHYSICAL_COTS` Breakthroughs

35,465 lines and **529 zero-axiom theorems** (148 public + 381 private) paired with **48/48 passing Tier-1 `PHYSICAL_COTS` `ngspice-39` benchmarks**, spanning Marx–Farey RC Zeno holonomy (`M161`), Euler–Kennelly boundary tomography (`M162`), secant–incremental Rayleigh splitting (`M163`), passive $K_4$ double polarity reversal (`M164`), chiral Foster compression (`M165`), sub-unity TUR precision $\mathcal{Q} = 7/9 < 1$ (`M166`), persistent 4:1 isothermal Johnson–Nyquist circulation (`M167`), Galois refutation of Reichert's theorem over $\mathbb{Q}$ (`M168`), zero-bias Tellegen–Kron cross-bilinear learning (`M169`), electrostatic catalysis (`M170`), AI-VPD TLVR runaway cures (`M171`), and multi-loop capacitive-Hodge Faraday gauges (`M172`).

### Wave 12 (`M153–M160`, Packs 43–50): Conservation-Breaking Taxonomy

**312 zero-axiom theorems** (126 public + 186 private) and **32/32 passing `ngspice-39` benchmarks** characterizing exact bidirectional structural hinges across gain incidence, de Rham torsion, parametric Noether/Manley–Rowe breaking, symplectic/momentum anomalies, frustrated gauge holonomy, odd thermal Hall rings, and numerical integrator drift vs. Itoh–Abe discrete gradients ([`docs/WAVE12_CONSERVATION_BREAKING_THEOREMS_M153_M160.md`](docs/WAVE12_CONSERVATION_BREAKING_THEOREMS_M153_M160.md)).

## Quick Start

### 1. Verify Lean 4.15.0 Proofs (Zero Axioms)

```bash
# Install Lean 4.15.0 via elan
elan toolchain install leanprover/lean4:v4.15.0
elan override set leanprover/lean4:v4.15.0

# Compile a standalone monograph with warnings as errors
lean -DwarningAsError=true lean/m176_non_ordered_field_self_sustaining_generation_monograph.lean

# Run the automated zero-axiom audit script
bash lean/verify_zero_axioms.sh
```

### 2. Run the 22-Axiom Python Simulator

```bash
python3 -m venv .venv && source .venv/bin/activate
pip install -e ".[dev]"
python3 simulator/field_lean_circuit_simulator.py
pytest simulator/checks/
```

### 3. Run the `ngspice-39` SPICE Verification Suite

```bash
# Requires ngspice (>= 39) and Python 3 with numpy/scipy
# Run the full 66-pack / 324-netlist benchmark suite
python3 spice/03_runners_and_results/run_all_spice_benchmarks_v176.py

# Or run Pack 66 (M176) standalone
python3 spice/03_runners_and_results/verify_m176_spice_suite.py
```

### 4. Launch the Interactive HTML5 Web Lab

Open [`web/field_lean_circuit_lab.html`](web/field_lean_circuit_lab.html) directly in any modern browser (no build step or server required), or visit the repository's GitHub Pages deployment.

## Large Artifacts: GitHub Releases & Zenodo

To keep standard `git clone` operations fast and lightweight, large binary archives—including the unified Lean monolith archive (`field_lean_v176_176modules_6769theorems_zero_axiom.zip`), complete SPICE netlist bundles, and compiled per-theorem PDF compendia—are published via **GitHub Releases** and archived on **Zenodo** with permanent citable DOIs. See [`CITATION.cff`](CITATION.cff) for BibTeX/CFF citation metadata.

## Authorship, AI Assistance & Scope Disclosure

- **Author:** Ramesh Ganesan
- **AI Assistance:** This repository—including its Lean 4.15.0 formalizations, SPICE verification harnesses, Python simulator checks, and LaTeX manuscripts—was directed, scoped, and curated by **Ramesh Ganesan** with substantial generation and engineering assistance from **Google Gemini**.
- **What Is Machine-Checked vs. Exploratory:** Every formal theorem in `lean/` is independently checked by the stock **Lean 4.15.0** kernel with zero external axioms (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`), and every benchmark in `spice/` is reproduced by **ngspice-39**. However, because this is an exploratory AI-assisted open-source research effort, **physical modeling assumptions, prose interpretations, literature citations, and hardware-bench extrapolations may still contain errors, edge cases, or oversights**. Corrections, critiques, counterexamples, and independent bench replications are warmly welcomed via GitHub Issues and Pull Requests.

## Contributing, Governance & License

- **Changelog**: See [`CHANGELOG.md`](CHANGELOG.md) for release history (`v1.73.0`–`v1.76.0`).
- **Roadmap**: See [`ROADMAP.md`](ROADMAP.md) for upcoming frontier modules (`M177+`), optional Mathlib bridges, PCB hardware replication bounties, and WebGPU/WASM lab extensions.
- **Verification Integrity & Security**: See [`SECURITY.md`](SECURITY.md) for reporting unsound proofs, axiom leaks, SPICE discrepancies, or simulator bugs.
- **Contributing**: See [`CONTRIBUTING.md`](CONTRIBUTING.md) and `.github/ISSUE_TEMPLATE/` (`new_module_proposal.md`, `proof_or_spice_bug.md`) for zero-axiom Lean 4.15.0 rules, SPICE COTS fidelity standards, and PR checklists.
- **Code of Conduct**: Governed by Contributor Covenant 2.1 ([`CODE_OF_CONDUCT.md`](CODE_OF_CONDUCT.md)).
- **License**: Released under the [Apache License 2.0](LICENSE).
