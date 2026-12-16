# Contributing to Axiomatic Circuit Theory

We welcome contributions of new constructive Lean 4 modules, independent `ngspice` hardware benchmarks, Python discrete-gradient simulator extensions, and documentation improvements. All contributions must uphold the repository's zero-axiom formalization and physical-hardware fidelity standards.

## 1. Zero-Axiom Lean 4.15.0 Formalization Rules

Every `.lean` file in `lean/` and `lean/modules/` must satisfy:

1. **Toolchain & Imports**: Stock **Lean 4.15.0** (`Init`-only). Zero external dependencies (no `Mathlib`, `Std`, or external packages).
2. **Strict Zero-Axiom Kernel Audit**: Every public theorem must pass `#print axioms <symbol>` with **zero** axioms:
   - `0 propext`
   - `0 Quot.sound`
   - `0 Classical.choice`
   - `0 sorryAx`
   - `0` custom `axiom` declarations
3. **Zero Warnings**: Must compile cleanly under `lean -DwarningAsError=true`.
4. **Bottom-Up Constructive Derivation**:
   - Work over an abstract constructive `[OrderedField F]` (or explicit discrete integer/rational/field structures).
   - Derive energy balances, passivity bounds, conservation laws, and conservation-breaking dichotomies strictly from raw graph incidence (`CircuitGraph`), discrete kinematics, KVL/KCL, and branch constitutive laws.
   - **Never** assume conservation of energy, Clausius's Second Law, reciprocity, or No-Go decrees as premises.
   - **Never** assume unconstructed premise inequalities without witnessing or deriving them constructively.
5. **Auditability**: Include concrete rational bench witnesses (`_bench_witness` or `_master_witness`) that bridge symbolic theorems to numerical SPICE parameters.

## 2. Independent SPICE (`ngspice-39`) COTS Hardware Rules

Every new module should be paired with independent time-domain or AC/harmonic-balance SPICE netlists:

1. **Physical COTS Fidelity**: Prefer **Tier-1 `PHYSICAL_COTS`** or charge-conserving **`HYBRID_ANALOG`** models using real commercial component parameters (e.g., `1N4148`, `BAT54`, realistic ESR, winding resistance, varactor $C(V)$ curves, op-amp/OTA saturation limits).
2. **No Unphysical Shortcuts**: Do not use non-charge-conserving behavioral `B`-source shortcuts where physical COTS equivalents exist; document any `BEHAVIORAL_EMULATION` tier explicitly.
3. **Cross-Verification & Tolerances**: Where stiff nonlinear or lossless dynamics are tested, cross-verify `ngspice-39` against an independent high-order integrator (e.g., `scipy.integrate.solve_ivp(..., method="DOP853")`) and include Monte Carlo COTS tolerance checks where applicable.
4. **Reproducible Runner**: Provide a deterministic Python verification script emitting structured JSON results (`PASS`/`FAIL` + measured metrics).

## 3. Documentation & Encyclopedia Synchronization

- Add a uniform raw Markdown theorem catalog at `docs/theorems/Module_XX.md` matching the repository template (header metadata, physical walkthrough, public theorem table, SPICE summary).
- Update `docs/THEOREM_ENCYCLOPEDIA_INDEX.md` with the new module entry, line/theorem counts, and verified relative link `theorems/Module_XX.md`.
- Keep all repository links relative (no hardcoded external Drive links).

## 4. Pull Request Checklist

Before opening a pull request, verify:

- [ ] `lean -DwarningAsError=true` passes with zero errors and zero warnings on all modified/added `.lean` files.
- [ ] `#print axioms` confirms zero axioms (`propext`, `Quot.sound`, `Classical.choice`, `sorryAx`, custom `axiom`) on all new public theorems.
- [ ] All new/modified SPICE netlists pass in `ngspice-39` with documented physical tier classification.
- [ ] `pytest simulator/checks/` passes under `numpy>=2.0,<3`.
- [ ] `docs/theorems/Module_XX.md` and `docs/THEOREM_ENCYCLOPEDIA_INDEX.md` are updated and links resolve cleanly.
- [ ] No large binary blobs (`.zip`, `.olean`, raw `.pdf` bundles) are committed directly to git history unless tracked via Releases/Zenodo.
