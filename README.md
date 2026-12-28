# FieldLean

[![Verify Lean 4.15.0](https://github.com/ai-personas/field-lean/actions/workflows/verify-lean.yml/badge.svg)](https://github.com/ai-personas/field-lean/actions/workflows/verify-lean.yml)
[![DOI](https://zenodo.org/badge/github/1498956654.svg)](https://doi.org/10.5281/zenodo.25278540)
[![Verify SPICE Suite](https://github.com/ai-personas/field-lean/actions/workflows/verify-spice.yml/badge.svg)](https://github.com/ai-personas/field-lean/actions/workflows/verify-spice.yml)
[![Verify Simulator](https://github.com/ai-personas/field-lean/actions/workflows/verify-simulator.yml/badge.svg)](https://github.com/ai-personas/field-lean/actions/workflows/verify-simulator.yml)
[![Sync Zenodo & SWH](https://github.com/ai-personas/field-lean/actions/workflows/sync-zenodo-swh-citation.yml/badge.svg)](https://github.com/ai-personas/field-lean/actions/workflows/sync-zenodo-swh-citation.yml)
[![License](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

A zero-axiom, `Init`-only **Lean 4.15.0** formalization anchored by a self-contained `15`-module (`15,575`-line) **Universal Zero-Axiom Setoid Core, Companion Reflective Automation, and 15-Gate Kernel-Reflection Auditor**, stress-tested across `100` downstream multi-domain client modules (`113` canonical `.lean` DAG files, `587,016` lines, `31,566` audited library constants + `18,249` hardware-spec constants, `0` kernel axioms: `0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 funext`) plus `2` optional `MetaM` reflective automation modules (`FieldLeanAutomation`, emitting `0`-axiom kernel proofs).

## Quick Start

`elan` selects `leanprover/lean4:v4.15.0` automatically from [`lean-toolchain`](lean-toolchain).

```bash
# 1. Build all 115 Lean modules (-DwarningAsError=true) & audit zero axioms
ulimit -s unlimited
lake build
bash verification/scripts/verify_zero_axioms.sh
bash verification/scripts/verify_zero_axioms.sh --specs

# 2. Run independent Lean4Lean external-kernel verification, static hygiene & reproducible benchmarks
bash verification/scripts/verify_lean4lean.sh            # Core + AutomationTests
bash verification/scripts/verify_lean4lean.sh --all      # Full 113-file FieldLean.All DAG
python3 verification/scripts/sync_and_verify_extracts.py
python3 verification/scripts/verify_bottom_up_zero_postulation.py --strict --strict-semantic
python3 verification/benchmarks/run_audit_benchmarks.py  # 17/17 mutants, ExtCorpus, 6,957-const Std+Lean4Lean (--agnostic-only), 13-case profiler

# 3. Run companion Python & ngspice-39 empirical checks
pytest
```

## Architecture (`FieldLean/`)

All `113` canonical `Init`-only formal modules live under [`FieldLean/`](FieldLean/) across `11` canonical Lake libraries (`10` core/domain libraries + root `FieldLean`) unified by [`FieldLean/All.lean`](FieldLean/All.lean) and audited by [`FieldLean/Audit/`](FieldLean/Audit/), accompanied by `2` optional `MetaM` reflective automation modules under [`FieldLean/Automation/`](FieldLean/Automation/) (`FieldLeanAutomation`, `12` `[[lean_lib]]` targets total, kept outside `FieldLeanCore` and `All.lean`; see [`FieldLean/README.md`](FieldLean/README.md)):

| Domain | Path | Scope & Highlights |
| :--- | :--- | :--- |
| **Core** | [`FieldLean/Core/`](FieldLean/Core/) | Universal zero-axiom `SetoidCarrier`/`SetoidIso` Structure Identity Principle, Five-Pattern Transfer Interface, 12-level Partial-Horn Setoid hierarchy (`USetoidCommMonoid` → `UCauchyCompleteField`), system-generating functors (`UGrothInt`, `ULocalizedRing`, `UPrimeField`, `UComplex`/`UQuat`/`UOct`, `UWeilJet k`, `UTropical`, `UPadicInt`/`UPadicQ`, full $\mathbb{Z}_p$-native general-valuation $\mathbb{Z}_p[X]$ Hensel's Lemma $\|P(a)\|_p < \|P'(a)\|_p^2$ with certified $\sqrt{2}\in\mathbb{Z}_7$ and $\sqrt{17}\in\mathbb{Z}_2$), certified graded-lex carry-tree normalizer, and universal Dirac–Sheaf cochain theory |
| **Algebra** | [`FieldLean/Algebra/`](FieldLean/Algebra/) | `OrderedField`, `NonOrderedField` (`GF5`, `ComplexExt F`), sparse multivariate polynomial normalizer, Setoid symmetric monoidal e-categories, and `R`-linear Hochschild $H^2(A,M)$ cohomology |
| **Analysis** | [`FieldLean/Analysis/`](FieldLean/Analysis/) | Constructive tower $\mathbb{Q} \to \mathbb{Q}(\sqrt{d}) \to \text{CauchyReal}$, range-reduced `exp`/`sin`/`cos`, radical special-angle bridges, clamped-integral `realLnPos`, FTC Parts I–II, multi-node nonlinear MNA ODE & $O(h^2)$ Itoh–Abe midpoint convergence, and Gibbs/Landauer/Carnot bounds |
| **Topology** | [`FieldLean/Topology/`](FieldLean/Topology/) | General-`(n, E)` Kirchhoff Matrix-Tree Theorem (`detMat L = T_G(g)`), two-tree effective resistance, ring-polymorphic Setoid CW chain homotopy towers (`Int` $\mathbb{RP}^2$ $H_1$ torsion), `{7,3}` hyperbolic patch, 24-cell, and arbitrary-`L` Haah cubic code |
| **Circuits** | [`FieldLean/Circuits/`](FieldLean/Circuits/) | Classical-to-open-system electrodynamics: nonlinear MNA, Yee 3D Poynting, Foster/Brune passivity, Clarke–Park, ZVS/switched-cap, superconducting symplectic braiding, charge/flux braids, and nonconservative/chiral fluctuation laws |
| **Physics** | [`FieldLean/Physics/`](FieldLean/Physics/) | Idealized algebraic and lumped-network models (with `CauchyReal` Gibbs/Padé bounds) for capacitive-deionization port networks, `GF5` polyphase electrode commutation, lumped radiative & Manley–Rowe electrothermal networks, Redheffer/Schur cavity 2-/3-cocycles & Jordan-resolvent scaling, and 70 lumped photovoltaic/multi-port suites |
| **Hardware** | [`FieldLean/Hardware/`](FieldLean/Hardware/) | End-to-end `HwGraphIr → List UInt8` SKY130 DRC/blind-LVS Calma GDSII v6.0 compiler, RS-274X Gerber/Verilog codecs, Bellman–Ford retiming, Euclidean Cauer/E12 synthesis, 40-instruction RV32I 5-stage forwarded pipeline (`n ≤ 3k` non-livelock, `EX/MEM` memory, binary IMEM), and [`Specs/`](FieldLean/Hardware/Specs/) (`3` IR bases + `15` SoCs) |
| **Synthesis** | [`FieldLean/Synthesis/`](FieldLean/Synthesis/) | Cross-domain composition bridges across all domains (`UniversalCoreBridge`, Mac Lane monoidal path coherence, continuum equivalence $\mathbb{Q}(\sqrt{2}),\mathbb{Q}(\sqrt{3}),\mathbb{Q}(\sqrt{5}) \hookrightarrow \text{CauchyReal}$ & KCL Tellegen orthogonality, and 3D-IC foundry topology) |
| **WeilJets** | [`FieldLean/WeilJets/`](FieldLean/WeilJets/) | `CommRingCore` / `GF5` base-change lifts and second-order Weil jet (`k[ε]/(ε³)`) autodiff prolongations and topological crossings |

## Verification & Scope Boundary

- **Kernel-Checked Proofs ([`FieldLean/`](FieldLean/)):** Independently replayed by stock Lean 4.15.0 (`Lean.Environment.replay`, `trustLevel := 0`, `-DwarningAsError=true`) and externally verified by `Lean4Lean --fresh` (`97,915` raw constants, `0` errors) with strictly `0` axioms (`propext = Quot.sound = Classical.choice = sorryAx = 0`; `0 simp` hygiene invariant), enforced by [`DiscoveryCli.lean`](FieldLean/Audit/DiscoveryCli.lean) (`11` project-agnostic kernel gates via `--agnostic-only` + `4` configurable library-policy gates; auditing `6,957` unmodified external constants across stock Lean 4.15.0 `Std` [`4,346`] + `Lean4Lean`/`Batteries` [`2,611`], uncovering `3` genuine upstream `Std` defects and `0/10` findings in `Lean4Lean`) and the `12`-gate static verifier [`verify_bottom_up_zero_postulation.py`](verification/scripts/verify_bottom_up_zero_postulation.py).
- **Companion Suites ([`verification/`](verification/), [`web/`](web/)):** Python 22-axiom discrete-gradient MNA reference simulator & `30` `pytest` suites (`533` tests in [`verification/simulator/`](verification/simulator/)), `ngspice-39` COTS netlists ([`verification/spice/`](verification/spice/)), and `12` interactive HTML5 labs ([`web/`](web/)) serve as empirical cross-checks, not formally verified executables.
- **Documentation & Preprints:** Full theorem index in [`docs/THEOREM_INDEX.md`](docs/THEOREM_INDEX.md), LaTeX sources in [`papers/MANIFEST.md`](papers/MANIFEST.md), roadmap in [`docs/ROADMAP.md`](docs/ROADMAP.md), and release history in [`docs/CHANGELOG.md`](docs/CHANGELOG.md).

## Authorship, Citation & License

- **Author & AI Methodology Disclosure:** Ramesh Ganesan. Google Gemini was used as a formalization and tooling aid to synthesize candidate Lean proof scripts, auditor passes, and benchmark harnesses, as well as for author-reviewed copy-editing and typesetting; all formal theorems are mechanically type-checked at zero axioms by stock Lean 4.15.0 (`Lean.Environment.replay`), externally verified by `Lean4Lean` (`0` errors), and audited by all 15 Pass-5 and 12 static gates, and the author assumes sole scholarly responsibility.
- **Citation & Archives:** See [`CITATION.cff`](CITATION.cff) · Zenodo DOI [`10.5281/zenodo.25698378`](https://doi.org/10.5281/zenodo.25698378) (latest: [`10.5281/zenodo.25278540`](https://doi.org/10.5281/zenodo.25278540)) · Software Heritage [`swh:1:snp:20af72ac4c8cb4345f35b20317d208fa57931d9e`](https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https://github.com/ai-personas/field-lean).
- **License & Governance:** [Apache-2.0](LICENSE) · [Contributing](.github/CONTRIBUTING.md) · [Security](.github/SECURITY.md) · [Code of Conduct](.github/CODE_OF_CONDUCT.md).
