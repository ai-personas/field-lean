# FieldLean (`v1.94.0`) — Papers, LaTeX Sources & Archival Assets Manifest

**Last Updated:** 2026-12-25  
**Release:** `v1.94.0` (`102` canonical Lean 4.15.0 files across 8 domain folders under [`FieldLean/`](../FieldLean/), `7,761` public + `11,600` private zero-axiom theorems, `37,518` audited library constants + `21,379` hardware spec constants, `0` axioms via `trustLevel := 0` kernel reflection in `FieldLean/Audit/DiscoveryCli.lean`)

## 1. Domain-First Paper Naming Convention (`papers/latex/`)

Every manuscript in [`papers/latex/`](latex/) (`57` self-contained vector-`TikZ` `.tex` files, zero legacy `m*` filename prefixes, zero stale pre-`v1.94.0` `.lean` file references) uses a domain prefix matching [`FieldLean/<Domain>/`](../FieldLean/):

| Domain Prefix | Count | Canonical `FieldLean/` Targets |
| :--- | :---: | :--- |
| `analysis_*.tex` | `1` | [`FieldLean/Analysis/`](../FieldLean/Analysis/) & [`FieldLean/Synthesis/ContinuumEquivalence.lean`](../FieldLean/Synthesis/ContinuumEquivalence.lean) (full CPP/ITP/JAR constructive real analysis & nonlinear MNA ODE paper) |
| `hardware_*.tex` | `1` | [`FieldLean/Hardware/`](../FieldLean/Hardware/) & [`FieldLean/Hardware/Specs/`](../FieldLean/Hardware/Specs/) (full CPP/FMCAD/CAV verified SKY130 GDSII v6.0 silicon compiler & 40-instruction RV32I 5-stage pipeline paper) |
| `circuits_*.tex` | `51` | [`FieldLean/Circuits/`](../FieldLean/Circuits/) (`SuperconductingSymplecticBraiding`, `IndustrialMagneticsAndBic`, `ChargeFluxBraidNetworks`, `RingBalancingAndConverters`, `NonconservativeOpenSystems`, `ChiralFluctuationAndParametric`) |
| `algebra_*.tex` | `3` | [`FieldLean/Algebra/OrderedAndFiniteFields.lean`](../FieldLean/Algebra/OrderedAndFiniteFields.lean) (`GF5`, `ComplexExt F` non-ordered field oscillation & Smith-chart reflection gain) |
| `synthesis_*.tex` | `1` | [`FieldLean/All.lean`](../FieldLean/All.lean) & [`FieldLean/Synthesis/`](../FieldLean/Synthesis/) (unified multiphysics foundation synthesis) |

> **Zero-Binary Git Policy:** Compiled PDFs, ZIP bundles, and raster graphics plates are excluded from Git history (enforced in `.github/workflows/verify-lean.yml`). All figures inside `papers/latex/*.tex` are self-contained vector `TikZ` / `PGFPlots` diagrams that build locally via `bash papers/build_all_pdfs.sh`.

## 2. Submission-Ready Formal-Methods Manuscripts (`CPP` / `ITP` / `FMCAD` / `JAR`)

1. **[`analysis_constructive_real_analysis_and_nonlinear_mna_ode.tex`](latex/analysis_constructive_real_analysis_and_nonlinear_mna_ode.tex)** — *Zero-Axiom Constructive Real Analysis and Multi-Node Nonlinear MNA ODE Convergence in Stock Lean 4.15.0*: Full conference/journal manuscript detailing the 9-module, `37,623`-line (`782` public + `820` private theorems, `0` axioms) `Init`-only constructive continuum stack (`FieldLeanRat`, Setoid `CauchyReal` with `Type`-valued `RealPos`, trichotomy-free clamped-integral `realLnPos`, Bishop–Bridges Prop. 5.4 automatic derivative uniform continuity, bound-free FTC Parts I–II, Banach–Picard `realLim` implicit midpoint solver, non-quadratic Itoh–Abe energy conservation vs. midpoint gap of `8`, global $C^3 \Rightarrow O(h^2)$ convergence across zero-leakage and graph-Poincaré networks, and bottom-up Gibbs/Landauer/Carnot bounds).
2. **[`hardware_verified_sky130_gdsii_compiler_and_rv32i_pipeline.tex`](latex/hardware_verified_sky130_gdsii_compiler_and_rv32i_pipeline.tex)** — *Verified Silicon Layout Compilation and Non-Livelock RISC-V Pipelines in Zero-Axiom Lean 4.15.0*: Full conference/journal manuscript detailing the `114,421`-line (`657` public + `2,896` private theorems, `2,697` definitions, `0` axioms) verified hardware stack (`HwGraphIr` to byte-exact `List UInt8` Calma GDSII v6.0, clique-optimal tagged Left-Edge channel routing, SKY130 `140 nm` positive-spacing BEOL DRC + `55 nm` via enclosure + tag-blind geometric LVS, Euclidean single-SKU Cauer synthesis, executable Bellman–Ford retiming, and a 40-instruction RV32I 5-stage forwarded pipeline with `EX/MEM`-stage memory, binary IMEM decoding, alignment-trap halting, Burch–Dill commutation, and sharp $n \le 3k$ linear forward progress).

## 3. Binary Preprints & Permanent Archives

- **GitHub Releases (`https://github.com/ai-personas/field-lean/releases`):** Compiled preprints and visual plates outside Git.
- **Zenodo CERN Archive:** Concept DOI [`10.5281/zenodo.25278540`](https://doi.org/10.5281/zenodo.25278540) · `v1.94.0` DOI [`10.5281/zenodo.25638017`](https://doi.org/10.5281/zenodo.25638017) (see [`CITATION.cff`](../CITATION.cff)).
- **Software Heritage (`https://archive.softwareheritage.org`):** Independent Git snapshot archive synchronized on every release.
