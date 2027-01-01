# Verification Integrity & Responsible Disclosure Policy

**Axiomatic Multiphysics Circuit Theory** is a machine-checked mathematical formalization paired with hardware SPICE verification, a Python discrete-gradient MNA simulator, and an HTML5 browser laboratory. Because our core guarantee is **100% zero-axiom constructive soundness** (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`, `0` custom `axiom`), we treat proof soundness regressions, axiom leaks, and hardware-model discrepancies with the same rigor as software security vulnerabilities.

## Supported Versions

| Version | Status | Verification Scope |
| :--- | :--- | :--- |
| **`v2.0.x`** | Actively maintained | 113 Lean 4.15.0 canonical DAG files + 2 `FieldLeanAutomation` files / 192 modules (12,959 theorems: 8,468 public + 4,491 private, `Lean4Lean` verified), 85 SPICE packs (465/465), 30 `pytest` suites (533/533), 12 HTML5 browser labs |
| `v1.76.x` – `v1.94.x` | Security / soundness backports only | Replaced by `v2.0.0` |
| `< v1.76.0` | Unsupported | Archived historical releases |

## In-Scope Integrity & Security Reports

Please report any of the following issues:

1. **Lean 4 Proof Soundness or Kernel Integrity Issues**:
   - Any theorem in `FieldLean/` whose `#print axioms` output includes `propext`, `Quot.sound`, `Classical.choice`, `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or any undeclared custom `axiom`.
   - Compiler warning regressions under `lean -DwarningAsError=true` on stock Lean `4.15.0` (`Init`-only).
   - Vacuous hypotheses, hidden contradictory premises, or circular assumptions that violate our strict bottom-up constructive design (no assumed conservation laws, incidence decrees, No-Go postulates, or unconstructed premise inequalities).
2. **SPICE Hardware Fidelity & Netlist Discrepancies**:
   - Behavioral source (`B`-source, ideal math expression) leaks inside netlists classified as Tier-1 `PHYSICAL_COTS`.
   - `ngspice-39` convergence artifacts, timestep-sensitive false passes, or numerical mismatches between SPICE measurements and Lean theorem bounds.
   - Reproducibility failures in `verification/spice/runners/run_all_spice_benchmarks_v176.py` or per-pack runners.
3. **Python Simulator & Web Lab Bugs / Security Vulnerabilities**:
   - Discrete-gradient energy-ledger violations or numerical instability in `verification/simulator/field_lean_circuit_simulator.py`.
   - Client-side security issues (e.g., XSS, unsafe DOM injection, malformed import handling) in `web/*.html`.
   - Build, CI workflow (`.github/workflows/`), or supply-chain security issues.

## How to Report

### Private Disclosure (Critical Soundness or Security Issues)
For security vulnerabilities (e.g., CI/workflow injection, web lab XSS) or critical Lean kernel/soundness bypasses that warrant coordinated verification before public disclosure:
- Open a **Private Security Advisory** via the repository's **Security -> Advisories -> Report a vulnerability** page on GitHub.
- Do **not** include live exploit payloads or unverified claims in public issue threads until triage is complete.

### Public Issue Reports (Proof, Simulator, or SPICE Discrepancies)
For non-sensitive theorem discrepancies, SPICE netlist reproduction issues, or simulator bugs:
- Open a public issue using the [Proof or SPICE Bug Report](ISSUE_TEMPLATE/proof_or_spice_bug.md) template.

## What to Include in a Report

To accelerate verification, please provide:
- Exact repository version/tag (e.g., `v2.0.12`) and file path(s).
- Exact theorem identifier, netlist ID (e.g., `B176_03`), or simulator function name.
- Toolchain versions (`lean --version`, `ngspice --version`, `python3 --version`, `numpy`/`scipy` versions).
- Minimal reproducible command and raw terminal output (including `#print axioms <theorem_name>` where applicable).

## Triage & Resolution Process

1. **Acknowledgment**: Maintainers aim to acknowledge private advisories and soundness reports within **72 hours**.
2. **Independent Reproduction**: Every report is verified against stock Lean `4.15.0` (`lean -DwarningAsError=true` + `verification/scripts/verify_zero_axioms.sh`), `ngspice-39`, and `pytest`.
3. **Remediation & Audit**: Confirmed soundness or axiom-leak issues are treated as release blockers. Fixes require a clean zero-axiom audit across affected modules and updated JSON/Markdown verification ledgers.
4. **Disclosure & Credit**: Upon release of a patch, maintainers publish a changelog note in [`docs/CHANGELOG.md`](../docs/CHANGELOG.md) and credit reporters (unless anonymity is requested).
