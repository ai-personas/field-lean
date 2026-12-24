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

- **Algebraic / discrete network theorems** over `OrderedField F` and `NonOrderedField K` establish exact identities, conservation laws, and structural bounds for finite/lumped-circuit, graph, and finite-field models.
- **Constructive continuum theorems** over Bishop–Bridges `CauchyReal` (with `FieldLean.ConstructiveCalculus`, `ConstructiveAnalysisExp`, and `ConstructiveTrig`) provide genuine analytic witnesses (range-reduced `exp`/`sin`/`cos`, bisection `realLnPos` on `(0, ∞)`, `realCos_pi_neg_one`, `realSin_pi_zero`, `realCos_add`, `realSin_add`, `realExp_add`, `realTanh_bounds`, `realLnPos_mul`, mutual inverses `realLnPos_realExp` / `realExp_realLnPos`, uniform derivatives `hasUniformDeriv_exp` / `lnFrom` / `sin` / `cos`, `RealEquiv` setoid congruences across all transcendental/inverse operators, universe-polymorphic `SetoidOrderedFieldHom`, `ftc_constructive` & non-linear `ftc_constructive_sq`, full Harmonic Oscillator ODE existence, energy conservation & IVP uniqueness, microscopic doubly-stochastic Gibbs entropy non-decrease & Carnot efficiency, Landauer `ln 2`, `c ln c` mixing entropy, discrete Green–Gauss / KCL Tellegen orthogonality, multiplicative `ℚ(√2) ↪ CauchyReal`, and continuum Shockley/Donnan/logarithmic Gibbs in `M178` & Josephson FTC/Gouy–Chapman in `M182`) distinct from algebraic base cases.
- **Hardware compilation, codecs & companion prototypes:** Lean verifies byte-level round-trips for general multi-vertex polygon Calma GDSII v6.0 binary streams (non-zero IBM excess-64 `UNITS`, `PLEX`, header-inclusive strings, tag-delimited `ENDSTR`/`ENDLIB`, closed XY boxes, and normalized `GdsReal8` zero uniqueness), RS-274X Gerber ASCII streams, Verilog token streams, multi-layer via polygon-overlap LVS, Kahn VCG topological + dogleg Left-Edge channel routing with interval-count completeness & Hashimoto–Stevens clique density, inductive arbitrary-branching `GeneralRcTree` Penfield–Rubinstein per-sink Elmore delay, a resistive Euclidean single-SKU Cauer compiler with continuous full-decade `[10, 100]` IEC 60063 E12 coverage, executable Bellman–Ford combinational clock-period Leiserson–Saxe retiming, `STRANS` $D_4$ group laws (`HardwareDag`), and 40 `wrap32` RV32I instructions (incl. `FENCE`/`ECALL`/`EBREAK`, `signExt13`/`signExt21` jumps/branches, `wrap32` memory, `funct7` `SUB`/`ADD` discrimination, latched-PC 5-stage drain/flush pipeline, coupled `ForwardPipeState` EX/MEM + WB-to-EX hazard forwarding, and algebraic 8-instruction `BNE` FIR loop in `Spec 12`). Companion Python layout generators (`simulator/m186`–`m189.py`) are prototype emitters aligned against those record specifications and cross-checked with `pytest`, not themselves Lean-verified executables.

## Verify in Lean 4.15.0

`elan` automatically selects `leanprover/lean4:v4.15.0` from [`lean-toolchain`](lean-toolchain).

```bash
ulimit -s unlimited

# Build single canonical 98-file DAG & run kernel CollectAxioms (trustLevel := 0)
lake build
bash lean/verify_zero_axioms.sh --unified --strict-audit
bash lean/verify_zero_axioms.sh --specs --strict-audit

# Verify single-DAG wiring, downstream continuum integration, and hardened 11-gate semantic audit
python3 scripts/sync_and_verify_extracts.py
python3 scripts/verify_bottom_up_zero_postulation.py --strict --strict-semantic

# Run all 30 Python simulator, GDSII/Gerber round-trip & verifier regression suites
pytest -v simulator/checks/

# Verify Zenodo DOI, Software Heritage SWHID & CITATION.cff archival contract
python3 scripts/sync_zenodo_swh_citation.py --check-contract
```

See [`lean/README.md`](lean/README.md) for per-module `--kernel-module` auditing and Lake library details.

## Canonical Proof Architecture (`v1.92.8` — 98 `.lean` Files)

| Layer | Path | Scope |
| :--- | :--- | :--- |
| **Canonical Proof DAG** | [`lean/FieldLean/All.lean`](lean/FieldLean/All.lean) | Single deduplicated Lean 4.15.0 DAG (`98` `.lean` files) connecting all **192 modules** (`M01–M192`), `36,197` hardened Pass-5 strict-audited constants (`254,543` edges, `0` axioms, `0` tautology/closed-arith conjuncts, `0` single-axiom aliases, `0` duplicate type groups, `0` zero-cross-edge prefixes, `0` pointer ledgers, `-DwarningAsError=true`) |
| **Algebra & Constructive Continuum / Calculus** | [`AlgebraStd.lean`](lean/FieldLean/AlgebraStd.lean) · [`RationalModel.lean`](lean/FieldLean/RationalModel.lean) · [`AlgebraicReal.lean`](lean/FieldLean/AlgebraicReal.lean) · [`ConstructiveReal.lean`](lean/FieldLean/ConstructiveReal.lean) · [`ConstructiveAnalysisExp.lean`](lean/FieldLean/ConstructiveAnalysisExp.lean) · [`ConstructiveTrig.lean`](lean/FieldLean/ConstructiveTrig.lean) · [`ConstructiveCalculus.lean`](lean/FieldLean/ConstructiveCalculus.lean) | Shared polymorphic ring/field algebra (`AlgebraStd.SharedLemmas`) & sparse multivariate polynomial normalizer; `FieldLeanRat`, $\mathbb{Q}(\sqrt{d})$, multiplicative `ℚ(√2) ↪ CauchyReal`, Bishop–Bridges `CauchyReal` + universe-polymorphic `SetoidOrderedFieldHom` + `RealEquiv` setoid congruences; range-reduced `exp`/`sinh`/`cosh`/`tanh` & `sin`/`cos`/`sinc`/`π`, bisection `realLnPos`, uniform derivatives, constructive FTC (`ftc_constructive` & `ftc_constructive_sq`), Harmonic Oscillator ODE (`harmonicOscillator_eq_closedForm`), and microscopic doubly-stochastic Gibbs entropy non-decrease & Carnot efficiency—wired downstream into `CanonicalEquivalence`, `BottomUpDerivations`, `M178`, `M182`, and `All.lean` |
| **Core, Waves & Frontier** | [`Core.lean`](lean/FieldLean/Core.lean) · [`Waves/`](lean/FieldLean/Waves/) · [`Frontier/`](lean/FieldLean/Frontier/) | `M01–M176` (`Core` + `W01–W07a`, incl. remediated `M24`/`M73`/`M108`/`M120`/`M130`), `M177` ([`Categorical.lean`](lean/FieldLean/Categorical.lean)), and `M178–M192` (`Frontier/M178..M192` + [`HardwareDag.lean`](lean/FieldLean/HardwareDag.lean)), including continuum Shockley/Donnan/logarithmic Gibbs (`M178`), Josephson FTC/Gouy–Chapman (`M182`), derived `S_gen` & Clausius no-go (`M183`/`M184`), `m185_VerifiedSL2` & complex Petermann exceptional-point bounds (`M185`), Kahn VCG + dogleg Left-Edge routing (`M188`), `GeneralRcTree` Penfield–Rubinstein Elmore delay (`M189`), simplicial edge-subdivision $H_1$ isomorphism & `{7,3}` patch (`M191`), and arbitrary-`L` Haah stabilizer commutativity, 24-cell CW boundary checks & $\mathrm{PG}(2,K)$ (`M192`) |
| **Categorical Coherence & Cohomology** | [`Categorical.lean`](lean/FieldLean/Categorical.lean) · [`UniversalMath.lean`](lean/FieldLean/UniversalMath.lean) · [`Frontier/M185Part1.lean`](lean/FieldLean/Frontier/M185Part1.lean) · [`Frontier/M185.lean`](lean/FieldLean/Frontier/M185.lean) | `CoherentSymMonoidalECat` (Mac Lane pentagon, triangle, hexagon, and Kelly unit coherence), monoidal tree-flattening isomorphism with pentagon/triangle/hexagon path coherence (`B08`), `UnivOpenRelCoherentSymMonoidal`, equational `AlgBimodule` + `AssocAlgOver` with `R`-module scalar action and biadditive/`R`-linear Hochschild cohomology (`RLinearHochschild2Cocycle`, `RLinearHochschildH2Setoid`, `truncCubic_not_2coboundary`), `m185_VerifiedSL2`, and complex Petermann exceptional-point bounds |
| **Bridges & Emergent Lifts** | [`Bridges/`](lean/FieldLean/Bridges/) · [`Emergent/`](lean/FieldLean/Emergent/) | `B01–B11` cross-domain bridges (`B02–B11` hardened across electromechanical, topological, quantum-graph, RTL, 3D-IC foundry, and `R`-linear Hochschild $H^2$), Hasse 2nd-order Weil 2-jet autodiff (`DiscoveredTheorems`), and `22` deduplicated `Emergent` modules across `GF5` & Weil 2-jets (zero ring/`FinSum` clones, verified dimensional homogeneity & contraction) |
| **Bottom-Up Laws & Verified Codecs** | [`BottomUpDerivations.lean`](lean/FieldLean/BottomUpDerivations.lean) · [`HardwareSerialization.lean`](lean/FieldLean/HardwareSerialization.lean) · [`HardwareDag.lean`](lean/FieldLean/HardwareDag.lean) | Microscopic derivations of Landauer (`ln 2`), doubly-stochastic Gibbs entropy non-decrease, `c ln c` mixing entropy, Clausius, Carnot, Foster, Euler, and trigonometric laws; whole-stream general-polygon Calma GDSII v6.0 & RS-274X Gerber byte codecs, multi-layer via polygon-overlap LVS, Kahn VCG + dogleg Left-Edge router (`M188`), `GeneralRcTree` Elmore delay (`M189`), executable Euclidean single-SKU Cauer compiler + continuous `[10, 100]` E12 coverage, executable Bellman–Ford retiming, `STRANS` $D_4$ group laws (`HardwareDag`), and 40-instruction `wrap32` RV32I ISA (`FENCE`/`ECALL`/`EBREAK`, latched-PC 5-stage pipeline, EX/MEM + WB-to-EX hazard forwarding); hardened [`Discovery.lean`](lean/FieldLean/Discovery.lean) Pass 5 auditor (`--strict-audit` default) and 11-gate [`verify_bottom_up_zero_postulation.py`](scripts/verify_bottom_up_zero_postulation.py) (`214/214` law structures audited) |
| **Hardware Specifications** | [`lean/specs/`](lean/specs/) | `3` shared IR bases (`M187–M189`, topology IR & STA DAG) + **15** declarative `.lean` hardware specification modules (`Specs 01–15`, `FieldLeanSpecs`: `20,960` constants, `97,312` edges, `0` axioms), incl. Clarke–Park $\sqrt{3}$, discrete PID, algebraic 8-instruction RV32I `BNE` FIR loop, Euler $K_5$/$K_{3,3}$, 24-cell & 16-tier Prouhet–Thue–Morse cubic TSV cancellation |
| **Catalogs & LaTeX Sources** | [`docs/THEOREM_ENCYCLOPEDIA_INDEX.md`](docs/THEOREM_ENCYCLOPEDIA_INDEX.md) · [`papers/MANIFEST.md`](papers/MANIFEST.md) | `192` per-module theorem catalogs ([`docs/theorems/`](docs/theorems/)) and plain-text `.tex` technical report sources ([`papers/06_latex_sources_and_directories/`](papers/06_latex_sources_and_directories/)) |

## Complementary Numerical & Circuit Suites

| Suite | Path | Summary |
| :--- | :--- | :--- |
| **`ngspice` Netlist Suite** | [`spice/`](spice/) | COTS & behavioral `.cir` benchmarks and Python runners cross-checking circuit models in `ngspice-39` |
| **Python MNA Simulator & Oracles** | [`simulator/`](simulator/) | Discrete-gradient MNA engine, companion Python prototype layout generators (`simulator/m186`–`m189.py`), and `30` `pytest` verification suites (`531` tests, including byte-level GDSII v6.0 & RS-274X Gerber round-trip and audit-script regression checks) |
| **Interactive HTML5 Web Labs** | [`web/`](web/) | 12 browser-based interactive circuit and thermal labs, including [`m183_radiative_sky_window_cooling_lab.html`](web/m183_radiative_sky_window_cooling_lab.html) and [`m184_transient_electrothermal_cooling_lab.html`](web/m184_transient_electrothermal_cooling_lab.html) |

## Authorship, Citation & License

- **Author:** Ramesh Ganesan, with proof-engineering, code, and drafting assistance from **Google Gemini**.
- **Scope:** All Lean theorems are kernel-checked in stock Lean 4.15.0 with zero axioms (`propext = Quot.sound = Classical.choice = sorryAx = 0`) and zero postulated physical or transcendental laws; physical models distinguish finite/algebraic idealizations over `OrderedField F` and `NonOrderedField K`, constructive `CauchyReal` continuum analysis, Lean-verified byte/AST codecs & Cauer synthesizer, and companion Python prototype layout generators (`simulator/m186`–`m189.py`).
- **Citation & Archives:** See [`CITATION.cff`](CITATION.cff) · Zenodo DOI [`10.5281/zenodo.25614348`](https://doi.org/10.5281/zenodo.25614348) (latest: [`10.5281/zenodo.25278540`](https://doi.org/10.5281/zenodo.25278540)) · Software Heritage [`swh:1:snp:0f3d4441ced15cf44d428327a3561161fd2df6e3`](https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https://github.com/ai-personas/field-lean).
- **Project:** [`CHANGELOG.md`](CHANGELOG.md) · [`ROADMAP.md`](ROADMAP.md) · [`CONTRIBUTING.md`](CONTRIBUTING.md) · [`SECURITY.md`](SECURITY.md) · [`CODE_OF_CONDUCT.md`](CODE_OF_CONDUCT.md) · [Apache-2.0 License](LICENSE).
