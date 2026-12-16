# Axiomatic Circuit Theory — Python Simulator & Verification Oracles (v1.76.0)

This directory contains the reference Python Modified Nodal Analysis (MNA) simulator and **11** standalone high-precision mathematical verification oracles for **Axiomatic Circuit Theory** (`v1.76.0`, synced 2026-12-15).

## Core Simulator

- **`field_lean_circuit_simulator.py`** — First-principles implicit midpoint MNA engine implementing **22 physics axioms** and **36 built-in verification tests**.
  - Conservation laws (charge, energy/Poynting flux, magnetic flux, and thermodynamic entropy production) are never imposed as solver constraints; they emerge to machine precision from discrete branch constitutive laws and topological incidence matrices.
  - Covers passive linear networks, transmission lines, 2D Maxwell Yee-grid parallel-plate waveguides, electrothermal Joule-Fourier coupling, Josephson junctions, electromechanical MEMS transducers, piezoelectric resonators, and Butler-Volmer / Nernst-Planck electrochemistry.

### Running the Core Simulator

Requirements: Python 3.10+, `numpy`, `scipy`, `pytest`.

```bash
python3 simulator/field_lean_circuit_simulator.py
```

## Standalone Verification Oracles (`checks/`)

The `checks/` directory houses **11** standalone verification scripts—spanning high-precision `Decimal` math, analytical Jacobian audits, exact Gaussian-rational `ComplexExt(Fraction)` and `GF5` finite-field arithmetic, and high-order `SciPy DOP853` ODE integration—that independently audit constitutive equations, analytical Jacobians, non-ordered field algebra, and emergent conservation identities:

| # | Script | Domain / Verification Scope |
| --- | --- | --- |
| 1 | `check_electrochem_math.py` | Butler-Volmer kinetics, Nernst equilibrium, and electrochemical energy/charge balances |
| 2 | `check_electromech_math.py` | Electromechanical MEMS coupling, electrostatic force, and mechanical energy conservation |
| 3 | `check_electrothermal_math.py` | Joule heating, Fourier thermal conduction, and electrothermal entropy/energy balances |
| 4 | `check_electrothermal_yee2d_jacobians.py` | Analytical Jacobian verification for electrothermal and 2D Yee-grid elements |
| 5 | `check_josephson_math.py` | RCSJ Josephson junction dynamics, flux quantization, and supercurrent conservation |
| 6 | `check_josephson_mems_jacobians.py` | Analytical Jacobian verification for Josephson and MEMS nonlinear elements |
| 7 | `check_m175_complex_field_smith_phasor.py` | Module 175 (`NonOrderedField K` & `ComplexExt F`) exact `ComplexExt(Fraction)` + `numpy.complex128` oracle (**16/16 PASS** `pytest`): Gaussian-rational field axioms, Brahmagupta-Fibonacci norm, Cramer 2×2 & $GL_2$ Möbius maps, underdamped RLC conjugate poles, multi-node sesquilinear Tellegen/Poynting cohomology, Brune passivity, matched Zobel 50 Ω invariance, Boucherot LCL gyrator, Smith-chart 5-regime Cayley inversion, conjugate max power transfer, and RLC resonance duality |
| 8 | `check_m176_nonordered_self_sustaining_generation.py` | Module 176 (`NonOrderedField` self-sustaining oscillation & ambient-coupled energy generation) exact `ComplexExt(Fraction)` + `GF5` + `SciPy DOP853` oracle (**24/24 PASS** `pytest`): ordered-field Ohmic extinction obstructions, `GF5` isotropic zero-dissipation modes & period-4 autonomous oscillator, 500-step Cayley 3-4-5 rotor, PT-symmetric dimer (unbroken, exceptional point, broken), Stuart-Landau BJT harvester & Van der Pol LC tank limit cycles, Galois-conjugate $2\omega_0$ parametric squeezing / Arnold tongue / 9× Bogoliubov reflection gain, chiral gyrator-C quadrature ring, First-Law sealed vs. ambient-replenished homeostasis (1600× overtake), and high-$Q$ / Pythagorean 5-12-13 conjugate rectenna Kurokawa matching |
| 9 | `check_piezo_electrochem_jacobians.py` | Analytical Jacobian verification for piezoelectric and electrochemical elements |
| 10 | `check_piezo_math.py` | Piezoelectric constitutive relations, electromechanical coupling, and resonance |
| 11 | `check_yee2d_math.py` | 2D Maxwell Yee-grid parallel-plate waveguide, Silver-Muller edge radiation, dual-plane return-path ground bounce, and discrete Poynting theorem |

### Running the Verification Oracles

Run the full `pytest` suite across all 11 oracles from the repository root:

```bash
pytest -v simulator/checks/
```

Or run individual standalone oracles directly:

```bash
pytest -v simulator/checks/check_m175_complex_field_smith_phasor.py
pytest -v simulator/checks/check_m176_nonordered_self_sustaining_generation.py
python3 simulator/checks/check_yee2d_math.py
python3 simulator/checks/check_electrothermal_yee2d_jacobians.py
```
