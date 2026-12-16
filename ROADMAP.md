# Open-Source Community Research Roadmap

This roadmap outlines the planned research milestones, tooling bridges, hardware replication initiatives, and interactive lab upgrades following **`v1.76.0`** (176 zero-axiom Lean 4.15.0 modules, 6,769 machine-checked theorems, 66 `ngspice-39` SPICE packs / 324/324 PASS).

All roadmap contributions must preserve the repository's foundational invariant: **strictly bottom-up constructive proofs in stock Lean 4.15.0 (`Init`-only, zero `propext`, zero `Quot.sound`, zero `Classical.choice`, zero `sorryAx`)** paired with independent hardware-grade SPICE and numerical oracles.

## Pillar 1: Next Frontier Modules (`M177+`)

Building directly on the `NonOrderedField K`, `ComplexExt F`, and `GF5` foundations introduced in `M175`–`M176`:

- **Quaternionic & Clifford Non-Ordered Circuit Algebras (`M177–M178`)**: Extend `ComplexExt F` via Cayley–Dickson doubling to constructive 4D quaternionic and $\mathrm{Cl}(p,q)$ multi-port impedance algebras for 3D electromagnetic polarization, chiral waveguiding, and non-commutative scattering reciprocity.
- **Finite-Field ($\mathbb{F}_p$, $\mathbb{F}_{p^2}$) Discrete-Time Circuits & Coding Duality (`M179`)**: Generalize `M176`'s `GF5` period-4 oscillator to arbitrary prime-field switched-capacitor / digital-analog hybrid networks, connecting discrete Kirchhoff cohomology to linear error-correcting codes and syndrome-based fault localization.
- **Non-Reciprocal Floquet & Time-Varying Metamaterial Lattices (`M180`)**: Combine `M174` parametric back-action dichotomies with `M176` chiral gyrator-$C$ rings to formalize non-Hermitian skin effects, Floquet-Bloch gain ceilings, and exact open vs. closed pumping ledgers on finite graphs.
- **Stochastic Itoh–Abe Discrete-Gradient Thermodynamics (`M181`)**: Extend `M166`–`M167` isothermal circulation and TUR bounds to constructive discrete-time fluctuation-dissipation identities and multi-reservoir Landauer–Bennet energy ledgers.
- **Algebraic Superconducting & Josephson-Junction Bridges (`M182`)**: Constructive rational/complex-extension models of phase-slip and flux-quantized $LC$ loops (RCSJ discrete-gradient dynamics) without transcendental axiom dependencies.

## Pillar 2: Optional Mathlib Bridge Layer

The core `lean/` tree will **remain permanently `Init`-only and zero-axiom** so anyone can verify all 6,769+ theorems in stock Lean 4.15.0 without downloading gigabytes of dependencies.

- Create an **opt-in companion package** (`bridges/mathlib/` or separate Lake workspace) that:
  - Maps our constructive `OrderedField F`, `NonOrderedField K`, and `ComplexExt F` typeclasses onto Mathlib's `LinearOrderedField`, `Field`, and `Complex` / `ZMod 5`.
  - Exports verified bridge lemmas allowing Mathlib-based formalization projects (control theory, quantum information, dynamical systems) to import our Tellegen, Brune, Smith-chart, and discrete-gradient theorems directly.
  - Runs in an isolated CI job so core `verify-lean.yml` stays zero-dependency.

## Pillar 3: Hardware Bench PCB & Oscilloscope Replication Bounties

Every Tier-1 `PHYSICAL_COTS` SPICE pack is designed using off-the-shelf components (`2N2222A`, `1N4148`, `BB112`/varactors, standard op-amps/OTAs, passive $RLC$ networks). We invite the hardware community to close the loop from formal proof -> `ngspice-39` -> physical benchtop:

- **Priority Replication Targets**:
  1. **Pack 63 (`M173`)**: $N=4$ vs. $N=3$ passive nonlinear $LC$ ring demonstrating persistent DC circulation symmetry breaking.
  2. **Pack 64 (`M174`)**: Varactor-pumped parametric oscillator verifying the $m > 2/Q$ self-start threshold and detuned limit cycle.
  3. **Pack 66 (`M176`)**: Cross-coupled transconductance optimal-load matching ($P_{\max} = (G_0 - G_{\mathrm{coil}})^2/(4\beta)$), inductorless chiral gyrator-$C$ quadrature ring, and $(1 + Q_s^2/4)\times$ conjugate-matched ambient rectenna.
- **Replication Package Standard**:
  - Open KiCad schematics, PCB layouts (Gerbers), and Mouser/DigiKey BOMs.
  - Calibrated oscilloscope CSV captures, FFT spectra, and comparison notebooks against `spice/03_runners_and_results/` JSON baselines.
  - Community recognition in `CITATION.cff` / release notes and dedicated bench-validation badges in `docs/theorems/`.

## Pillar 4: WebGPU / WASM Interactive Lab Extensions

Upgrade [`web/axiomatic_circuit_lab.html`](web/axiomatic_circuit_lab.html) while preserving its zero-install browser accessibility:

- **WASM Discrete-Gradient MNA Kernel**: Compile the 22-axiom Itoh–Abe discrete-gradient solver to WebAssembly (`WASM`) for 60 FPS stiff nonlinear transient simulation directly in the browser.
- **WebGPU Phase-Space & Smith-Chart Renderer**: Interactive 3D/2D GPU-accelerated visualizations of `ComplexExt F` Smith-chart trajectories (`M175`), `GF5` finite-field state orbits (`M176`), and real-time Tellegen/Poynting energy-ledger waterfalls.
- **One-Click Netlist & Lean Theorem Cross-Linking**: Export any browser-built circuit directly to a `.cir` netlist for `ngspice-39` and highlight the exact Lean 4 theorems governing its topology.

## How to Propose a Module or Milestone

- Read [`CONTRIBUTING.md`](CONTRIBUTING.md) for zero-axiom Lean and `PHYSICAL_COTS` SPICE requirements.
- Submit a structured proposal using the [New Module Proposal](.github/ISSUE_TEMPLATE/new_module_proposal.md) issue template.
- For reproducibility issues or theorem discrepancies in existing modules, use the [Proof or SPICE Bug Report](.github/ISSUE_TEMPLATE/proof_or_spice_bug.md) template.
