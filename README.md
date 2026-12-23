# FieldLean

[![Verify Lean 4.15.0](https://github.com/ai-personas/field-lean/actions/workflows/verify-lean.yml/badge.svg)](https://github.com/ai-personas/field-lean/actions/workflows/verify-lean.yml)
[![DOI](https://zenodo.org/badge/github/1498956654.svg)](https://doi.org/10.5281/zenodo.25278540)
[![Verify SPICE Suite](https://github.com/ai-personas/field-lean/actions/workflows/verify-spice.yml/badge.svg)](https://github.com/ai-personas/field-lean/actions/workflows/verify-spice.yml)
[![Verify Simulator](https://github.com/ai-personas/field-lean/actions/workflows/verify-simulator.yml/badge.svg)](https://github.com/ai-personas/field-lean/actions/workflows/verify-simulator.yml)
[![Sync Zenodo & SWH](https://github.com/ai-personas/field-lean/actions/workflows/sync-zenodo-swh-citation.yml/badge.svg)](https://github.com/ai-personas/field-lean/actions/workflows/sync-zenodo-swh-citation.yml)
[![License](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

A constructive, dependency-free formalization of algebraic circuit theory, discrete cellular cochains, non-ordered field network models, bottom-up constructive real/calculus analysis, categorical open-port coherence & Hochschild cohomology, and compositional hardware layout/serialization codecs in stock **Lean 4.15.0** (`Init`-only, zero Mathlib, zero axioms, zero postulated laws), organized as a **single deduplicated canonical 98-file DAG** (`FieldLean.All`) in a **text-only zero-binary Git repository**.

Every theorem is built bottom-up from elementary constructive definitions—spanning the complete number and calculus tower (`Nat → Int → FieldLeanRat → QuadExt → CauchyReal → exp / ln / sinh / cosh / tanh / sin / cos / sinc / π / FTC`), polymorphic ring/field algebra (`FieldLean.AlgebraStd`), `[NonOrderedField K]` (`GF5`, `ComplexExt F`), cellular incidence matrices, and microscopic branch constitutive laws.

## Honest Scope Statement

- **Algebraic / discrete network theorems** over `OrderedField F` and `NonOrderedField K` establish exact identities, conservation laws, and structural bounds for lumped-circuit, graph, and finite-field models.
- **Constructive continuum theorems** over Bishop–Bridges `CauchyReal` (with `FieldLean.ConstructiveCalculus`, `ConstructiveAnalysisExp`, and `ConstructiveTrig`) provide genuine analytic witnesses (`realCos_pi_neg_one`, `realSin_pi_zero`, `realExp_add`, `realTanh`, `realLn`, `realLn_scale_integral`, `ftc_constructive`, continuum Shockley diode and Josephson RCSJ witnesses) distinct from degenerate algebraic base cases.
- **Hardware compilation & codecs:** Lean verifies byte-level round-trips for GDSII v6.0 binary streams, RS-274X Gerber ASCII streams, Verilog token streams, polygon-overlap LVS, Left-Edge channel routing, recursive SPEF RC moments, and the 37-instruction RV32I ISA encoder/decoder + 5-stage pipeline (`VerifiedFoundry`). Python foundry compilers (`simulator/m186`–`m189`) are companion prototype emitters aligned against those record specifications and cross-checked with `pytest`.

## Verify in Lean 4.15.0

`elan` automatically selects `leanprover/lean4:v4.15.0` from [`lean-toolchain`](lean-toolchain).

```bash
ulimit -s unlimited

# Build single canonical 98-file DAG & run kernel CollectAxioms (trustLevel := 0)
lake build
bash lean/verify_zero_axioms.sh --unified --strict-audit
bash lean/verify_zero_axioms.sh --specs --strict-audit

# Verify single-DAG wiring, downstream continuum integration, and semantic anti-tautology gates
python3 scripts/sync_and_verify_extracts.py
python3 scripts/verify_bottom_up_zero_postulation.py --strict --strict-semantic

# Run all 29 Python simulator & GDSII/Gerber round-trip verification suites
pytest -v simulator/checks/

# Verify Zenodo DOI, Software Heritage SWHID & CITATION.cff archival contract
python3 scripts/sync_zenodo_swh_citation.py --check-contract
```

See [`lean/README.md`](lean/README.md) for per-module `--kernel-module` auditing and Lake library details.

## Canonical Proof Architecture (`v1.92.3` — 98 `.lean` Files)

| Layer | Path | Scope |
| :--- | :--- | :--- |
| **Canonical Proof DAG** | [`lean/FieldLean/All.lean`](lean/FieldLean/All.lean) | Single deduplicated Lean 4.15.0 DAG (`98` `.lean` files) connecting all **192 modules** (`M01–M192`), `34,691` strict-audited constants (`243,821` edges, `0` axioms, `0` duplicate type groups, `0` zero-cross-edge prefixes, `-DwarningAsError=true`) |
| **Algebra & Constructive Continuum / Calculus** | [`AlgebraStd.lean`](lean/FieldLean/AlgebraStd.lean) · [`RationalModel.lean`](lean/FieldLean/RationalModel.lean) · [`AlgebraicReal.lean`](lean/FieldLean/AlgebraicReal.lean) · [`ConstructiveReal.lean`](lean/FieldLean/ConstructiveReal.lean) · [`ConstructiveAnalysisExp.lean`](lean/FieldLean/ConstructiveAnalysisExp.lean) · [`ConstructiveTrig.lean`](lean/FieldLean/ConstructiveTrig.lean) · [`ConstructiveCalculus.lean`](lean/FieldLean/ConstructiveCalculus.lean) | Zero-axiom polymorphic ring/field algebra & 16-variable polynomial normalizer; `FieldLeanRat`, $\mathbb{Q}(\sqrt{d})$, Bishop–Bridges `CauchyReal`; `exp`/`sinh`/`cosh`/`tanh`, `sin`/`cos`/`sinc`/`π` (`realCos_pi_neg_one`, `realSin_pi_zero`, `realExp_add`, `realTanh`); uniform derivatives, Riemann integral, constructive FTC (`ftc_constructive`), natural logarithm (`realLn`, `realLn_scale_integral`), Boltzmann entropy, and harmonic oscillator ODE—wired downstream into `CanonicalEquivalence`, `BottomUpDerivations`, `M178`, `M182`, and `All.lean` |
| **Core, Waves & Frontier** | [`Core.lean`](lean/FieldLean/Core.lean) · [`Waves/`](lean/FieldLean/Waves/) · [`Frontier/`](lean/FieldLean/Frontier/) | `M01–M176` (`Core` + `W01–W07a`), `M177` ([`Categorical.lean`](lean/FieldLean/Categorical.lean)), and `M178–M192` (`Frontier/M178..M192` + [`HardwareDag.lean`](lean/FieldLean/HardwareDag.lean)), including continuum Shockley/Josephson witnesses (`M178`, `M182`), Petermann noise-excess factor (`M185`), genuine $H_1(\mathbb{RP}^2;\mathbb{Z}) \cong \mathbb{Z}/2\mathbb{Z}$ torsion (`M191`), 24-cell polytope, `PG(2,3)`, and arbitrary-torus Laurent Haah cubic code (`M192`) |
| **Categorical Coherence & Cohomology** | [`Categorical.lean`](lean/FieldLean/Categorical.lean) · [`UniversalMath.lean`](lean/FieldLean/UniversalMath.lean) · [`Frontier/M185Part1.lean`](lean/FieldLean/Frontier/M185Part1.lean) · [`Frontier/M185.lean`](lean/FieldLean/Frontier/M185.lean) | `CoherentSymMonoidalECat` (Mac Lane pentagon, triangle, hexagon, and Kelly unit coherence), `UnivOpenRelCoherentSymMonoidal`, genuine Hochschild $H^2(A,M)$ deformation cohomology (`hochschild_deformation_assoc_iff_2cocycle`, `truncCubic_not_2coboundary`), `m185_PendrySL2Cat` / `m185_pendryDetFunctor`, and `m185_ep4_petermann_noise_excess_and_snr_ceiling` |
| **Bridges & Emergent Lifts** | [`Bridges/`](lean/FieldLean/Bridges/) · [`Emergent/`](lean/FieldLean/Emergent/) | `B01–B11` cross-domain bridges, `DiscoveredTheorems`, and `22` `Emergent` modules across `GF5` & Weil 2-jets |
| **Bottom-Up Laws & Verified Codecs** | [`BottomUpDerivations.lean`](lean/FieldLean/BottomUpDerivations.lean) · [`HardwareSerialization.lean`](lean/FieldLean/HardwareSerialization.lean) | Microscopic derivations of Landauer, Clausius, Carnot, Foster, Euler, and trigonometric laws; whole-stream GDSII v6.0 & RS-274X Gerber byte codecs, polygon-overlap LVS, Left-Edge channel router (`m188_assignLeftEdgeTracks_pairwise_disjoint`), recursive SPEF RC moments, and 37-instruction RV32I ISA encoder/decoder + 5-stage pipeline; [`Discovery.lean`](lean/FieldLean/Discovery.lean) |
| **Hardware Specifications** | [`lean/specs/`](lean/specs/) | `3` shared IR bases (`M187–M189`) + **15** declarative `.lean` hardware specification modules (`Specs 01–15`) |
| **Catalogs & LaTeX Sources** | [`docs/THEOREM_ENCYCLOPEDIA_INDEX.md`](docs/THEOREM_ENCYCLOPEDIA_INDEX.md) · [`papers/MANIFEST.md`](papers/MANIFEST.md) | `192` per-module theorem catalogs ([`docs/theorems/`](docs/theorems/)) and plain-text `.tex` technical report sources ([`papers/06_latex_sources_and_directories/`](papers/06_latex_sources_and_directories/)) |

## Complementary Numerical & Circuit Suites

| Suite | Path | Summary |
| :--- | :--- | :--- |
| **`ngspice` Netlist Suite** | [`spice/`](spice/) | COTS & behavioral `.cir` benchmarks and Python runners cross-checking circuit models in `ngspice-39` |
| **Python MNA Simulator & Oracles** | [`simulator/`](simulator/) | Discrete-gradient MNA engine, Python layout compilers (`m186`–`m189`), and `29` `pytest` verification suites (`524` tests, including byte-level GDSII v6.0 & RS-274X Gerber round-trip checks) |
| **Interactive HTML5 Web Labs** | [`web/`](web/) | 12 browser-based interactive circuit and thermal labs, including [`m183_radiative_sky_window_cooling_lab.html`](web/m183_radiative_sky_window_cooling_lab.html) and [`m184_transient_electrothermal_cooling_lab.html`](web/m184_transient_electrothermal_cooling_lab.html) |

## Authorship, Citation & License

- **Author:** Ramesh Ganesan, with proof-engineering, code, and drafting assistance from **Google Gemini**.
- **Scope:** All Lean theorems are kernel-checked in stock Lean 4.15.0 with zero axioms (`propext = Quot.sound = Classical.choice = sorryAx = 0`) and zero postulated physical or transcendental laws; physical models distinguish algebraic/lumped idealizations over `OrderedField F` from constructive `CauchyReal` continuum results.
- **Citation & Archives:** See [`CITATION.cff`](CITATION.cff) · Zenodo DOI [`10.5281/zenodo.25278540`](https://doi.org/10.5281/zenodo.25278540) (latest: [`10.5281/zenodo.25278540`](https://doi.org/10.5281/zenodo.25278540)) · Software Heritage [`swh:1:snp:b09189868119cbe94aa9d0aaf4da8b9d20e6e052`](https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https://github.com/ai-personas/field-lean).
- **Project:** [`CHANGELOG.md`](CHANGELOG.md) · [`ROADMAP.md`](ROADMAP.md) · [`CONTRIBUTING.md`](CONTRIBUTING.md) · [`SECURITY.md`](SECURITY.md) · [`CODE_OF_CONDUCT.md`](CODE_OF_CONDUCT.md) · [Apache-2.0 License](LICENSE).
