# FieldLean

[![Verify Lean 4.15.0](https://github.com/ai-personas/field-lean/actions/workflows/verify-lean.yml/badge.svg)](https://github.com/ai-personas/field-lean/actions/workflows/verify-lean.yml)
[![DOI](https://zenodo.org/badge/github/1498956654.svg)](https://doi.org/10.5281/zenodo.25278540)
[![Verify SPICE Suite](https://github.com/ai-personas/field-lean/actions/workflows/verify-spice.yml/badge.svg)](https://github.com/ai-personas/field-lean/actions/workflows/verify-spice.yml)
[![Verify Simulator](https://github.com/ai-personas/field-lean/actions/workflows/verify-simulator.yml/badge.svg)](https://github.com/ai-personas/field-lean/actions/workflows/verify-simulator.yml)
[![Sync Zenodo & SWH](https://github.com/ai-personas/field-lean/actions/workflows/sync-zenodo-swh-citation.yml/badge.svg)](https://github.com/ai-personas/field-lean/actions/workflows/sync-zenodo-swh-citation.yml)
[![License](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

A zero-axiom, `Init`-only **Lean 4.15.0** formalization of universal Setoid categorical logic, constructive real analysis, algebraic topology, circuit and multiphysics synthesis, and verified silicon/RISC-V hardware compilers. Built without Mathlib or postulated laws across `113` canonical `.lean` files (`31,513` audited library constants + `18,218` hardware specification constants, `0` axioms) plus `2` optional `MetaM` reflective automation modules (`FieldLeanAutomation`, emitting `0`-axiom kernel proofs).

## Quick Start

`elan` selects `leanprover/lean4:v4.15.0` automatically from [`lean-toolchain`](lean-toolchain).

```bash
# 1. Build all 115 Lean modules (-DwarningAsError=true) & audit zero axioms
ulimit -s unlimited
lake build
bash verification/scripts/verify_zero_axioms.sh
bash verification/scripts/verify_zero_axioms.sh --specs

# 2. Run independent Lean4Lean external-kernel verification, static hygiene & reproducible benchmarks
bash verification/scripts/verify_lean4lean.sh
python3 verification/scripts/sync_and_verify_extracts.py
python3 verification/scripts/verify_bottom_up_zero_postulation.py --strict --strict-semantic
python3 verification/benchmarks/run_audit_benchmarks.py

# 3. Run companion Python & ngspice-39 empirical checks
pytest
```

## Architecture (`FieldLean/`)

All `113` canonical `Init`-only formal modules live under [`FieldLean/`](FieldLean/) across `10` Lake libraries unified by [`FieldLean/All.lean`](FieldLean/All.lean) and audited by [`FieldLean/Audit/`](FieldLean/Audit/), accompanied by `2` optional `MetaM` reflective automation modules under [`FieldLean/Automation/`](FieldLean/Automation/) (`FieldLeanAutomation`, outside `FieldLeanCore` and `All.lean`; see [`FieldLean/README.md`](FieldLean/README.md)):

| Domain | Path | Scope & Highlights |
| :--- | :--- | :--- |
| **Core** | [`FieldLean/Core/`](FieldLean/Core/) | Universal zero-axiom `SetoidCarrier`/`SetoidIso` Structure Identity Principle, Five-Rule Theorem Transfer Calculus, 12-level Partial-Horn Setoid theory lattice (`USetoidMonoid` → `UCauchyCompleteField`), system-generating functors (`UGrothInt`, `ULocalizedRing`, `UPrimeField`, `UComplex`/`UQuat`/`UOct`, `UWeilJet k`, `UTropical`, `UPadicInt`), certified polynomial normalizer, and universal Dirac–Sheaf cochain theory |
| **Algebra** | [`FieldLean/Algebra/`](FieldLean/Algebra/) | `OrderedField`, `NonOrderedField` (`GF5`, `ComplexExt F`), sparse multivariate polynomial normalizer, Setoid symmetric monoidal e-categories, and `R`-linear Hochschild $H^2(A,M)$ cohomology |
| **Analysis** | [`FieldLean/Analysis/`](FieldLean/Analysis/) | Constructive tower $\mathbb{Q} \to \mathbb{Q}(\sqrt{d}) \to \text{CauchyReal}$, range-reduced `exp`/`sin`/`cos`, radical special-angle bridges, clamped-integral `realLnPos`, FTC Parts I–II, multi-node nonlinear MNA ODE & $O(h^2)$ Itoh–Abe midpoint convergence, and Gibbs/Landauer/Carnot bounds |
| **Topology** | [`FieldLean/Topology/`](FieldLean/Topology/) | General-`(n, E)` Kirchhoff Matrix-Tree Theorem (`detMat L = T_G(g)`), two-tree effective resistance, ring-polymorphic Setoid CW chain homotopy towers (`Int` $\mathbb{RP}^2$ $H_1$ torsion), `{7,3}` hyperbolic patch, 24-cell, and arbitrary-`L` Haah cubic code |
| **Circuits** | [`FieldLean/Circuits/`](FieldLean/Circuits/) | Classical-to-open-system electrodynamics: nonlinear MNA, Yee 3D Poynting, Foster/Brune passivity, Clarke–Park, ZVS/switched-cap, superconducting symplectic braiding, charge/flux braids, and nonconservative/chiral fluctuation laws |
| **Physics** | [`FieldLean/Physics/`](FieldLean/Physics/) | Idealized algebraic and lumped-network models (with `CauchyReal` Gibbs/Padé bounds) for capacitive-deionization port networks, `GF5` polyphase electrode commutation, lumped radiative & Manley–Rowe electrothermal networks, Redheffer/Schur cavity 2-/3-cocycles & Jordan-resolvent scaling, and 70 lumped photovoltaic/multi-port suites |
| **Hardware** | [`FieldLean/Hardware/`](FieldLean/Hardware/) | End-to-end `HwGraphIr → List UInt8` SKY130 DRC/blind-LVS Calma GDSII v6.0 compiler, RS-274X Gerber/Verilog codecs, Bellman–Ford retiming, Euclidean Cauer/E12 synthesis, 40-instruction RV32I 5-stage forwarded pipeline (`n ≤ 3k` non-livelock, `EX/MEM` memory, binary IMEM), and [`Specs/`](FieldLean/Hardware/Specs/) (`3` IR bases + `15` SoCs) |
| **Synthesis** | [`FieldLean/Synthesis/`](FieldLean/Synthesis/) | Cross-domain composition bridges across all domains (`UniversalCoreBridge`, Mac Lane monoidal path coherence, continuum equivalence $\mathbb{Q}(\sqrt{2}),\mathbb{Q}(\sqrt{3}),\mathbb{Q}(\sqrt{5}) \hookrightarrow \text{CauchyReal}$ & KCL Tellegen orthogonality, and 3D-IC foundry topology) |
| **WeilJets** | [`FieldLean/WeilJets/`](FieldLean/WeilJets/) | `CommRingCore` / `GF5` base-change lifts and second-order Weil jet (`k[ε]/(ε³)`) autodiff prolongations and topological crossings |

## Verification & Scope Boundary

- **Kernel-Checked Proofs ([`FieldLean/`](FieldLean/)):** Verified by stock Lean 4.15.0 (`trustLevel := 0`, `-DwarningAsError=true`) with `0` axioms (`propext = Quot.sound = Classical.choice = sorryAx = 0`), enforced by [`DiscoveryCli.lean`](FieldLean/Audit/DiscoveryCli.lean) (`15`-gate Pass 5) and the `12`-gate static verifier [`verify_bottom_up_zero_postulation.py`](verification/scripts/verify_bottom_up_zero_postulation.py).
- **Companion Suites ([`verification/`](verification/), [`web/`](web/)):** Python 22-axiom discrete-gradient MNA reference simulator & `30` `pytest` suites (`533` tests in [`verification/simulator/`](verification/simulator/)), `ngspice-39` COTS netlists ([`verification/spice/`](verification/spice/)), and `12` interactive HTML5 labs ([`web/`](web/)) serve as empirical cross-checks, not formally verified executables.
- **Documentation & Preprints:** Full theorem index in [`docs/THEOREM_INDEX.md`](docs/THEOREM_INDEX.md), LaTeX sources in [`papers/MANIFEST.md`](papers/MANIFEST.md), roadmap in [`docs/ROADMAP.md`](docs/ROADMAP.md), and release history in [`docs/CHANGELOG.md`](docs/CHANGELOG.md).

## Authorship, Citation & License

- **Author:** Ramesh Ganesan, with proof-engineering, code, and drafting assistance from **Google Gemini**.
- **Citation & Archives:** See [`CITATION.cff`](CITATION.cff) · Zenodo DOI [`10.5281/zenodo.25690100`](https://doi.org/10.5281/zenodo.25690100) (latest: [`10.5281/zenodo.25278540`](https://doi.org/10.5281/zenodo.25278540)) · Software Heritage [`swh:1:snp:68c7063a6cfde7f75bdb7e1708c8e3b56a9791d9`](https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https://github.com/ai-personas/field-lean).
- **License & Governance:** [Apache-2.0](LICENSE) · [Contributing](.github/CONTRIBUTING.md) · [Security](.github/SECURITY.md) · [Code of Conduct](.github/CODE_OF_CONDUCT.md).
