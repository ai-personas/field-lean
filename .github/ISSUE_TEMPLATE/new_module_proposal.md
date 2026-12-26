---
name: New Module Proposal (Lean 4.15.0 + COTS SPICE)
about: Propose a new zero-axiom Lean 4.15.0 module in FieldLean/<Domain>/ paired with COTS ngspice verification
title: "[Module Proposal] FieldLean/<Domain>/<Name>: <Short Descriptive Title>"
labels: ["enhancement", "module-proposal", "lean4", "spice"]
assignees: ""
---

## 1. Module Overview

- **Proposed Domain & File**: e.g., `FieldLean/Physics/<ModuleName>.lean`
- **Title**:
- **Core Physical & Algebraic Thesis**: Briefly state the circuit phenomenon, conservation law, passivity ceiling, or conservation-breaking dichotomy to be formalized.

## 2. Algebraic Foundation & Bottom-Up Constructive Strategy

- **Target Algebraic Base**:
  - [ ] `OrderedField F`
  - [ ] `NonOrderedField K` (`ComplexExt F`, `GF5`, or new constructive extension)
  - [ ] Graph Cohomology / `CircuitGraph` Incidence
  - [ ] Discrete-Gradient / Itoh–Abe Time Integrator
- **Bottom-Up Derivation Plan**: Explain how the main theorems emerge purely algebraically from raw branch constitutive laws and finite sums (without postulating conservation laws, incidence assumptions, No-Go decrees, or unconstructed premise inequalities).

## 3. Planned Lean 4.15.0 Formalization

- **Target Files**:
  - `FieldLean/<Domain>/<ModuleName>.lean` (registered in `lakefile.toml` and imported by `FieldLean/All.lean`)
- **Key Planned Theorems**:
  1. `theorem ...` —
  2. `theorem ...` —
  3. `theorem ...` —
- **Zero-Axiom Compliance**: Confirm stock Lean `4.15.0` (`Init`-only), `-DwarningAsError=true`, and `0` usage of `propext`, `Quot.sound`, `Classical.choice`, `sorryAx`, or custom `axiom`.

## 4. Paired `ngspice-39` Hardware SPICE Pack Plan

- **Target Pack Number**: e.g., Pack 86 (`pack_86_<domain_slug>`)
- **Hardware Fidelity Tier**:
  - [ ] Tier-1 `PHYSICAL_COTS` (100% off-the-shelf physical models, `0` behavioral `B`-sources)
  - [ ] Tier-2 Analytical / Mixed (explain why physical COTS is not applicable)
- **Planned Netlists & Quantitative Pass Criteria**:
  - `<slug>_01.cir`:
  - `<slug>_02.cir`:

## 5. Python Simulator Oracle & Documentation Plan

- **Simulator Check Script**: `verification/simulator/checks/check_<domain_slug>.py` (`pytest` invariants / exact `Fraction` / `ComplexExt` / `DOP853` checks).
- **Documentation**: Regenerate `docs/theorems/<Domain>/<ModuleName>.md` and `docs/THEOREM_INDEX.md` via `python3 verification/scripts/generate_theorem_docs.py`.

## 6. Contributor Checklist

- [ ] I have read `.github/CONTRIBUTING.md` and `docs/ROADMAP.md`.
- [ ] All proposed Lean proofs will be strictly bottom-up, `Init`-only, and pass `#print axioms` with zero axioms.
- [ ] All proposed SPICE netlists target `ngspice-39` with deterministic, scriptable pass/fail criteria.
