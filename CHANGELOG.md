# Changelog

All notable changes to **Axiomatic Multiphysics Circuit Theory** are documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [1.76.0] - 2026-12-15

### Added
- **Module 176 (Wave 17) — Emergent Non-Ordered Field Self-Sustaining Oscillation & Ambient-Coupled Energy Generation**:
  - Added `lean/modules/Module_176.lean` (11,808 lines) and standalone monograph `lean/m176_non_ordered_field_self_sustaining_generation_monograph.lean` (19,886 lines) with **556 zero-axiom theorems** (308 public + 248 private, `308/308` `#print axioms` audits passing, `-DwarningAsError=true`).
  - Formalizes `OrderedField F` passive extinction and rigidity No-Go theorems contrasted against emergent `NonOrderedField K` (`GF5` and `ComplexExt F`) self-sustaining dynamics: $\mathbb{F}_5$ period-4 Galois oscillators, isotropic Cayley rotors, $\mathcal{PT}$-symmetric gain-loss dimers, saturating COTS cross-coupled transconductance limit cycles ($P_{\max} = (G_0 - G_{\mathrm{coil}})^2 / (4\beta)$ and discrete Riccati Lyapunov contraction), $2\omega_0$ Galois-conjugate parametric reflection gain, inductorless chiral gyrator-$C$ constant-power quadrature rings, open-ambient vs. closed-reservoir First-Law telescoping dichotomy, and $(1 + Q_s^2/4)\times$ conjugate impedance-matched rectennas.
- **Hardware SPICE Pack 66 (`M176`, `6/6 PASS`, 100% `PHYSICAL_COTS`)**:
  - Added `B176_01`–`B176_06` COTS netlists (`spice/02_cots_netlists/`), `m176_pack66_cots_netlists.zip`, standalone runner `verify_m176_spice_suite.py`, `m176_spice_results.json`, and `M176_SPICE_AND_BENCH_REPORT.md`.
  - Updated unified SPICE runner (`spice/03_runners_and_results/run_all_spice_benchmarks_v176.py`) and aggregate ledger (`spice/03_runners_and_results/spice_results_v176_324netlists.json`) covering **66 packs / 324/324 PASS**.
- **Python Simulator Oracle (`M176`)**:
  - Added `simulator/checks/check_m176_nonordered_self_sustaining_generation.py` (`24/24 PASS` across exact `ComplexExt(Fraction)`, `GF5`, and `SciPy DOP853`).
- **Preprints & Documentation (`v1.76.0`)**:
  - Published flagship preprint `axiomatic_circuit_theory_v176_arxiv_preprint.pdf`, Wave 14–15 synthesis preprint `m174_m176_wave14_15_parametric_and_non_ordered_field_synthesis_arxiv_preprint.pdf`, per-module preprints `Module_174..176_*_arXiv_Preprint.pdf`, and `docs/theorems/Module_176.md`.
- **Open-Source Research Governance**:
  - Added `CHANGELOG.md`, `SECURITY.md`, `ROADMAP.md`, and `.github/ISSUE_TEMPLATE/` (`new_module_proposal.md`, `proof_or_spice_bug.md`).

### Changed
- Unified repository totals to **176 modules (`M01–M176` + `S27`)**, **262,355 lines (`14.50 MB`)**, **6,769 zero-axiom theorems** (5,049 public + 1,720 private), **5,050/5,050 `#print axioms` checks passing**, and **66 SPICE packs (324/324 PASS)**.
- Synchronized `README.md`, `CITATION.cff`, `pyproject.toml`, and `docs/THEOREM_ENCYCLOPEDIA_INDEX.md` to `v1.76.0`.

## [1.75.0] - 2026-12-15

### Added
- **Module 175 (Wave 16) — Constructive `NonOrderedField K` & `ComplexExt F` Quadratic Extension Foundation**:
  - Added `lean/modules/Module_175.lean` (7,027 lines) and standalone monograph `lean/m175_non_ordered_field_complex_ext_monograph.lean` (8,011 lines) with **538 zero-axiom theorems** (242 public + 296 private, zero axioms).
  - Decouples field algebra, $2\times 2$ Cramer solvability, and discrete Fubini graph cohomology into `NonOrderedField K`; constructs `ComplexExt F` with total `Classical.choice`-free multiplicative inverse $\mathrm{inv}\langle a,b\rangle = \langle a/(a^2+b^2), -b/(a^2+b^2)\rangle$; proves ordering impossibility for `ComplexExt F`, underdamped $RLC$ complex conjugate pole factorization, Sesquilinear Complex Tellegen $\sum V_e \overline{I_e} = 0$, Complex Poynting active/reactive splitting, Brune passivity preservation, and the 3-way Smith-chart passivity/unitarity/amplification trichotomy.
- **Hardware SPICE Pack 65 (`M175`, `4/4 PASS`)**:
  - Verified complex phasor Tellegen–Poynting, Brune passivity, and Smith-chart reflection unitarity in `ngspice-39`.
- **Documentation**: Added `docs/theorems/Module_175.md` and per-module arXiv preprint.

## [1.74.0] - 2026-12-15

### Added
- **Module 174 (Wave 14) — Parametric Self-Start Threshold $m > 2/Q$ vs. Closed Self-Pump Back-Action Dichotomy**:
  - Added `lean/modules/Module_174.lean` (1,753 lines) and monograph (3,143 lines) with **41 zero-axiom theorems** (16 public + 25 private).
  - Proves discrete open-boundary energy balance $\Delta H_{\mathrm{elec}} = W_{\mathrm{pump}} - Q_{\mathrm{Joule}}$, bidirectional Mathieu self-start threshold $P_{\mathrm{pump}} > P_{\mathrm{diss}} \iff m > 2/Q$, varactor-detuned limit cycle $A_*^2 = (m - 2/Q_{\mathrm{tot}})/\kappa$, and closed-box variational back-action cancellation $\Delta W_{\mathrm{elec}} + \Delta W_{\mathrm{mod}} = 0$.
- **Hardware SPICE Pack 64 (`M174`, `4/4 PASS`)**:
  - Added `B174_01`–`B174_04` COTS varactor parametric benchmarks and `DOP853` verification (`1.69e-16` Hamiltonian monotonicity).
- **Open-Source GitHub Readiness & CI Scaffolding**:
  - Standardized repository root with SPDX MIT `LICENSE`, `CONTRIBUTING.md`, `CODE_OF_CONDUCT.md`, `CITATION.cff`, `pyproject.toml`, `.gitignore`, `.gitattributes`, and `.github/PULL_REQUEST_TEMPLATE.md`.
  - Added Lake build & CI tooling (`lean/lakefile.toml`, `lean/verify_zero_axioms.sh`) and `.github/workflows/` (`verify-lean.yml`, `verify-spice.yml`, `verify-simulator.yml`, `pages.yml`).
  - Converted all active repository documentation to raw Markdown (`0` Google Docs remaining in active tree).

## [1.73.0] - 2026-12-14

### Added
- **Waves 1–13 Foundation (`M01–M173` + `S27`, Packs 1–63)**:
  - Completed constructive `[OrderedField F]` bottom-up formalization spanning graph cohomology, Tellegen's theorem, Foster/Brune synthesis, discrete-gradient MNA, thermal/electromechanical/fluid multiphysics, and non-reciprocal networks.
  - **Wave 12 (`M153–M160`, Packs 43–50)**: Conservation-Breaking Taxonomy (**312 zero-axiom theorems**, `32/32 PASS` `ngspice-39`).
  - **Wave 13 (`M161–M172`, Packs 51–62)**: Twelve Standout `PHYSICAL_COTS` Breakthroughs (**529 zero-axiom theorems**, `48/48 PASS` Tier-1 `PHYSICAL_COTS` `ngspice-39`).
  - **Module 173 (Pack 63)**: Self-Dual Zero-Casimir Persistent DC Circulation & Hidden $SO(2)$ Angular-Momentum Breaking (**64 zero-axiom theorems**, `6/6 PASS` `PHYSICAL_COTS` `ngspice-39`, 20/20 Monte Carlo chiral survival).
  - Released the 22-axiom Python 3 discrete-gradient MNA simulator (`simulator/axiomatic_circuit_simulator.py`) and interactive HTML5 Canvas web laboratories (`web/`).
