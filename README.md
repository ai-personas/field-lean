# FieldLean

[![Verify Lean 4.15.0](https://github.com/ai-personas/field-lean/actions/workflows/verify-lean.yml/badge.svg)](https://github.com/ai-personas/field-lean/actions/workflows/verify-lean.yml)
[![DOI](https://zenodo.org/badge/github/1498956654.svg)](https://doi.org/10.5281/zenodo.25278540)
[![Verify SPICE Suite](https://github.com/ai-personas/field-lean/actions/workflows/verify-spice.yml/badge.svg)](https://github.com/ai-personas/field-lean/actions/workflows/verify-spice.yml)
[![Verify Simulator](https://github.com/ai-personas/field-lean/actions/workflows/verify-simulator.yml/badge.svg)](https://github.com/ai-personas/field-lean/actions/workflows/verify-simulator.yml)
[![Sync Zenodo & SWH](https://github.com/ai-personas/field-lean/actions/workflows/sync-zenodo-swh-citation.yml/badge.svg)](https://github.com/ai-personas/field-lean/actions/workflows/sync-zenodo-swh-citation.yml)
[![License](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

A constructive, dependency-free formalization of algebraic circuit theory, discrete cellular cochains, non-ordered field network models, bottom-up constructive real/calculus & nonlinear MNA ODE analysis, categorical open-port coherence & Hochschild cohomology, dimension-arbitrary CW chain homotopy & Kirchhoff–Hodge theory, and end-to-end verified hardware layout/RV32I pipeline compilers in stock **Lean 4.15.0** (`Init`-only, zero Mathlib, zero axioms, zero postulated laws), organized as a **single deduplicated canonical 102-file DAG** (`FieldLean.All`) in a **text-only zero-binary Git repository**.

Every theorem is built bottom-up from elementary constructive definitions—spanning the complete number and calculus tower (`Nat → Int → FieldLeanRat → QuadExt → CauchyReal → exp / ln / sinh / cosh / tanh / sin / cos / sinc / π / FTC`), polymorphic ring/field algebra (`FieldLean.AlgebraStd`), `[NonOrderedField K]` (`GF5`, `ComplexExt F`), cellular incidence matrices, and microscopic branch constitutive laws.

## Honest Scope Statement

- **Algebraic / discrete network theorems** over `OrderedField F` and `NonOrderedField K` establish exact identities, conservation laws, and structural bounds for finite/lumped-circuit, graph, and finite-field models.
- **Constructive continuum theorems** over Bishop–Bridges `CauchyReal` (with `FieldLean.ConstructiveCalculus`, `ConstructiveAnalysisExp`, `ConstructiveTrig`, and `ConstructiveMnaOde`) provide genuine analytic witnesses (range-reduced `exp`/`sin`/`cos`, bisection `realLnPos` on `(0, ∞)`, `realCos_pi_neg_one`, `realSin_pi_zero`, `realCos_add`, `realSin_add`, `realExp_add`, `realTanh_bounds`, `realLnPos_mul`, mutual inverses `realLnPos_realExp` / `realExp_realLnPos`, uniform derivatives, `RealEquiv` setoid congruences, universe-polymorphic `SetoidOrderedFieldHom`, `ftc_constructive` & non-linear `ftc_constructive_sq`, Harmonic Oscillator ODE IVP uniqueness, multi-node nonlinear MNA `L²_C` Lyapunov contraction & IVP uniqueness, unconditional Itoh–Abe midpoint discrete energy balance & global $O(h^2)$ convergence with a 2-node gyrator-coupled `realExp` witness, microscopic doubly-stochastic Gibbs entropy non-decrease & Carnot efficiency, Landauer `ln 2`, `c ln c` mixing entropy, discrete Green–Gauss / KCL Tellegen orthogonality, multiplicative `ℚ(√2) ↪ CauchyReal`, and continuum Shockley/Donnan/Josephson/Gouy–Chapman in `M178`/`M182`) distinct from algebraic base cases.
- **Hardware compilation, codecs & companion prototypes:** Lean verifies end-to-end `HwGraphIr → GDSII v6.0` silicon layout compilation (`VerifiedFoundryGdsCompiler`: net-tagged Hashimoto–Stevens Left-Edge channel routing with clique-density optimality, SKY130 2-layer `M1`/`M2` + `PlacedVia` Manhattan synthesis, DRC/LVS cleanliness, and unconditional Calma GDSII v6.0 byte-stream round-trips), RS-274X Gerber & Verilog token codecs, `GeneralRcTree` Penfield–Rubinstein Elmore delay, resistive Euclidean single-SKU Cauer synthesis with continuous `[10, 100]` E12 coverage, executable Bellman–Ford retiming, `STRANS` $D_4$ group laws (`HardwareDag`), and a full 37-opcode RV32I control-flow & memory 5-stage forwarded pipeline (`VerifiedRv32iPipeline`: load-use stalls, EX-stage branch/jump flushes, Burch–Dill commutation, cycle-exact accounting, and 5-cycle drain sequential equivalence, alongside 40-instruction `wrap32` ISA codecs in `HardwareSerialization`). Companion Python layout generators (`simulator/m186`–`m189.py`) are prototype emitters aligned against those record specifications and cross-checked with `pytest`, not themselves Lean-verified executables.

## Verify in Lean 4.15.0

`elan` automatically selects `leanprover/lean4:v4.15.0` from [`lean-toolchain`](lean-toolchain).

```bash
ulimit -s unlimited

# Build single canonical 102-file DAG & run kernel CollectAxioms (trustLevel := 0)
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

## Canonical Proof Architecture (`v1.92.9` — 102 `.lean` Files)

| Layer | Path | Scope |
| :--- | :--- | :--- |
| **Canonical Proof DAG** | [`lean/FieldLean/All.lean`](lean/FieldLean/All.lean) | Single deduplicated Lean 4.15.0 DAG (`102` `.lean` files) connecting all **192 modules** (`M01–M192`), `36,649` hardened Pass-5 strict-audited constants (`257,093` edges, `0` axioms, `0` tautology/closed-arith conjuncts, `0` single-axiom aliases, `0` duplicate type groups, `0` zero-cross-edge prefixes, `0` pointer ledgers, `-DwarningAsError=true`) |
| **Algebra, Constructive Continuum & MNA ODE** | [`AlgebraStd.lean`](lean/FieldLean/AlgebraStd.lean) · [`RationalModel.lean`](lean/FieldLean/RationalModel.lean) · [`AlgebraicReal.lean`](lean/FieldLean/AlgebraicReal.lean) · [`ConstructiveReal.lean`](lean/FieldLean/ConstructiveReal.lean) · [`ConstructiveAnalysisExp.lean`](lean/FieldLean/ConstructiveAnalysisExp.lean) · [`ConstructiveTrig.lean`](lean/FieldLean/ConstructiveTrig.lean) · [`ConstructiveCalculus.lean`](lean/FieldLean/ConstructiveCalculus.lean) · [`ConstructiveMnaOde.lean`](lean/FieldLean/ConstructiveMnaOde.lean) | Shared polymorphic ring/field algebra (`AlgebraStd.SharedLemmas`) & sparse multivariate polynomial normalizer; `FieldLeanRat`, $\mathbb{Q}(\sqrt{d})$, Bishop–Bridges `CauchyReal` + universe-polymorphic `SetoidOrderedFieldHom` + `RealEquiv` congruences; range-reduced `exp`/`sin`/`cos`, bisection `realLnPos`, uniform derivatives, constructive FTC, Harmonic Oscillator ODE, multi-node nonlinear MNA `L²_C` Lyapunov contraction & IVP uniqueness, unconditional Itoh–Abe midpoint energy balance & global $O(h^2)$ convergence (2-node gyrator-coupled `realExp` witness), and microscopic doubly-stochastic Gibbs entropy non-decrease & Carnot efficiency—wired downstream into `CanonicalEquivalence`, `BottomUpDerivations`, `M178`, `M182`, and `All.lean` |
| **Core, Waves, Frontier & CW Kirchhoff–Hodge** | [`Core.lean`](lean/FieldLean/Core.lean) · [`Waves/`](lean/FieldLean/Waves/) · [`Frontier/`](lean/FieldLean/Frontier/) · [`CwKirchhoffHodge.lean`](lean/FieldLean/CwKirchhoffHodge.lean) | `M01–M176` (`Core` + `W01–W07a`), `M177` ([`Categorical.lean`](lean/FieldLean/Categorical.lean)), `M178–M192` (`Frontier/M178..M192` + [`HardwareDag.lean`](lean/FieldLean/HardwareDag.lean)), plus dimension-arbitrary Setoid CW chain homotopy equivalence towers & all-degree homology bijectivity (witnessed on subdivided $\mathbb{RP}^2$), inductive SPD Kron/Schur Laplacian solver, connected-graph cut/cycle Hodge decomposition, deletion–contraction tree polynomial, universal Kirchhoff/Thomson/Rayleigh effective resistance, and 8-spanning-tree Wheatstone bridge witness |
| **Categorical Coherence & Cohomology** | [`Categorical.lean`](lean/FieldLean/Categorical.lean) · [`UniversalMath.lean`](lean/FieldLean/UniversalMath.lean) · [`Frontier/M185Part1.lean`](lean/FieldLean/Frontier/M185Part1.lean) · [`Frontier/M185.lean`](lean/FieldLean/Frontier/M185.lean) | `CoherentSymMonoidalECat` (Mac Lane pentagon, triangle, hexagon, and Kelly unit coherence), monoidal tree-flattening isomorphism with pentagon/triangle/hexagon path coherence (`B08`), `UnivOpenRelCoherentSymMonoidal`, equational `AlgBimodule` + `AssocAlgOver` with `R`-module scalar action and biadditive/`R`-linear Hochschild cohomology (`RLinearHochschild2Cocycle`, `RLinearHochschildH2Setoid`, `truncCubic_not_2coboundary`), `m185_VerifiedSL2`, and complex Petermann exceptional-point bounds |
| **Bridges & Emergent Lifts** | [`Bridges/`](lean/FieldLean/Bridges/) · [`Emergent/`](lean/FieldLean/Emergent/) | `B01–B11` cross-domain bridges (`B02–B11` hardened across electromechanical, topological, quantum-graph, RTL, 3D-IC foundry, and `R`-linear Hochschild $H^2$), Hasse 2nd-order Weil 2-jet autodiff (`DiscoveredTheorems`), and `22` deduplicated `Emergent` modules across `GF5` & Weil 2-jets (zero ring/`FinSum` clones, verified dimensional homogeneity & contraction) |
| **Bottom-Up Laws, Verified Silicon Compiler & RV32I Pipeline** | [`BottomUpDerivations.lean`](lean/FieldLean/BottomUpDerivations.lean) · [`HardwareSerialization.lean`](lean/FieldLean/HardwareSerialization.lean) · [`HardwareDag.lean`](lean/FieldLean/HardwareDag.lean) · [`VerifiedFoundryGdsCompiler.lean`](lean/FieldLean/VerifiedFoundryGdsCompiler.lean) · [`VerifiedRv32iPipeline.lean`](lean/FieldLean/VerifiedRv32iPipeline.lean) | Microscopic Landauer (`ln 2`), Gibbs, Clausius, Carnot, Foster, Euler & trig derivations; end-to-end `HwGraphIr → GDSII v6.0` SKY130 `M1`/`M2` + `PlacedVia` Manhattan compiler with net-tagged Left-Edge optimality & DRC/LVS round-trips; general-polygon GDSII v6.0 & RS-274X Gerber byte codecs; full 37-opcode RV32I control-flow & memory 5-stage forwarded pipeline with Burch–Dill commutation, cycle-exact stall/flush accounting & 5-cycle drain equivalence (plus 40-instruction ISA codecs); `GeneralRcTree` Elmore delay, Euclidean Cauer synthesis + continuous `[10, 100]` E12 coverage, Bellman–Ford retiming & `STRANS` $D_4$; hardened [`Discovery.lean`](lean/FieldLean/Discovery.lean) Pass 5 auditor and 11-gate [`verify_bottom_up_zero_postulation.py`](scripts/verify_bottom_up_zero_postulation.py) (`216/216` law structures audited) |
| **Hardware Specifications** | [`lean/specs/`](lean/specs/) | `3` shared IR bases (`M187–M189`, topology IR, STA DAG & `HwGraphIr → GDSII` compiler bridge) + **15** declarative `.lean` hardware specification modules (`Specs 01–15`, `FieldLeanSpecs`: `21,100` constants, `97,690` edges, `0` axioms) |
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
- **Citation & Archives:** See [`CITATION.cff`](CITATION.cff) · Zenodo DOI [`10.5281/zenodo.25618280`](https://doi.org/10.5281/zenodo.25618280) (latest: [`10.5281/zenodo.25278540`](https://doi.org/10.5281/zenodo.25278540)) · Software Heritage [`swh:1:snp:05b1bd9b65667c23729f2e65a67f020680748b84`](https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https://github.com/ai-personas/field-lean).
- **Project:** [`CHANGELOG.md`](CHANGELOG.md) · [`ROADMAP.md`](ROADMAP.md) · [`CONTRIBUTING.md`](CONTRIBUTING.md) · [`SECURITY.md`](SECURITY.md) · [`CODE_OF_CONDUCT.md`](CODE_OF_CONDUCT.md) · [Apache-2.0 License](LICENSE).
