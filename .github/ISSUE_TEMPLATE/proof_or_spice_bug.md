---
name: Proof, Simulator, or SPICE Bug Report
about: Report a Lean 4 theorem discrepancy, axiom leak, ngspice-39 failure, or Python/Web simulator bug
title: "[Bug] <Component>: <Short Summary>"
labels: ["bug", "verification"]
assignees: ""
---

> **Security or Critical Soundness Notice**: If you are reporting a security vulnerability (e.g., CI/workflow injection, web lab XSS) or a critical Lean kernel soundness bypass, please follow `SECURITY.md` and submit a **Private Security Advisory** instead of a public issue.

## 1. Affected Component

- [ ] Lean 4.15.0 Formalization (`FieldLean/`)
- [ ] `ngspice-39` SPICE Netlist / Runner (`verification/spice/`)
- [ ] 22-Axiom Python Simulator / `pytest` Checks (`verification/simulator/`)
- [ ] HTML5 Canvas Web Lab (`web/`)
- [ ] Documentation / Preprint / Metadata (`docs/`, `papers/`, root files)

## 2. Environment & Version

- **Repository Version / Commit**: e.g., `v1.94.0`
- **OS & Architecture**: e.g., Ubuntu 22.04 x86_64
- **Lean Version**: (output of `lean --version`)
- **ngspice Version**: (output of `ngspice --version`)
- **Python / NumPy / SciPy Versions**: (if applicable)

## 3. Exact Location

- **File Path**: e.g., `FieldLean/Circuits/ChiralFluctuationAndParametric.lean` or `verification/spice/netlists/b176_03.cir`
- **Theorem Name / Netlist ID / Function**:

## 4. Minimal Reproduction Steps

```bash
# Paste the exact command(s) to reproduce the issue
```

## 5. Observed vs. Expected Behavior

- **Observed Output** (include raw `#print axioms`, compiler errors, `ngspice` log, or `pytest` traceback):
  ```text

  ```
- **Expected Behavior**:

## 6. Integrity Impact Checklist

- [ ] Involves a `#print axioms` leak (`propext`, `Quot.sound`, `Classical.choice`, `sorryAx`, or custom `axiom`)
- [ ] Involves a `-DwarningAsError=true` compilation failure on stock Lean `4.15.0`
- [ ] Involves a `PHYSICAL_COTS` violation or behavioral source leak in a Tier-1 SPICE netlist
- [ ] Involves an energy-ledger or invariant mismatch between Lean, SPICE, and Python
