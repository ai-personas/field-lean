# FieldLean Kernel Auditor & Ring-Tactic Reproducible Benchmark Suite

This directory provides the complete, single-command reproducibility harness for the empirical
evaluation in [`papers/latex/core_universal_zero_axiom_setoid_mathematics_and_kernel_audit.tex`](../../papers/latex/core_universal_zero_axiom_setoid_mathematics_and_kernel_audit.tex).

## Quick Start

After building the Lean libraries and kernel auditor (`lake build`):

```bash
python3 verification/benchmarks/run_audit_benchmarks.py
```

All temporary `.olean` build outputs are written inside `/tmp/field_lean_audit_bench_*` and cleaned
up automatically (maintaining zero binary artifacts in Git).

## Included Suites

1. **Suite A — 17 Adversarial Kernel Mutants (`--suite mutants`)**:
   Tests Pass 0 (`Lean.Environment.replay` rejecting a forged `ForgedFalse : False := Nat.zero`
   proof term), Pass 4 (`Classical.choice`, `propext`, `Quot.sound`, `sorryAx`), and Pass 5
   (`unusedPropHyps`, `echoedHyps`, `tautologyConjs`, `closedArithConjs`, `singleAxiomAliases`,
   `disjointConjWalls`, `duplicateTypeGroups` modulo `abbrev` aliases, `privateDuplicateTypeGroups`,
   `pointerLedgerDecls`, concrete dishonest `OfNat`, parametric dishonest `OfNat`, and the
   adversarial `Bad.natCast` bypass mutant).
2. **Suite B — 17-Module External Constructive & Classical Corpus (`--suite ext_corpus`)**:
   Sources under [`ext_corpus/ExtCorpus/`](ext_corpus/ExtCorpus/):
   - **Cohort A (12 clean constructive modules, `ExtCorpus.CleanAll`)**: verified at `0` axioms,
     `0/15` Pass-5 gate findings, and `0` Pass-0 kernel replay errors.
   - **Cohort B (5 classical / stdlib-leak modules)**: `ClassicalChoice`, `ClassicalFunext`,
     `ClassicalQuot`, `ClassicalSimp`, and `StdLibPropextLeak` (`5/5` caught by Pass 4).
3. **Suite C — Unmodified Upstream Lean 4.15.0 `Std` Libraries (`--suite lean_std`)**:
   Runs `field_lean_discovery --audit-prefix <Mod>` on `Std.Sat.CNF`, `Std.Sat.AIG`, and
   `Std.Data.HashMap` from the stock Lean 4.15.0 toolchain, verifying axiom detection, two
   genuine upstream Lean 4.15.0 defects (`Std.Sat.AIG.denote_mkGate_cached` unused hypothesis
   and `Std.HashMap.getKey_insert` copy-paste duplicate of `Std.HashMap.getElem_insert`), and
   `0` false positives across the remaining 12 theorem/definition hygiene gates.
4. **Suite D — Head-to-Head Ring Tactic Profiler (`--suite ring_profiler`)**:
   Profiles `FieldLean.Core`'s `Init`-only HOAS DSL macro (`u_ring`) against `FieldLean.Tactics`'s
   `MetaM` automatic goal-reifying tactic (`u_ring_auto`) on identical Gauss 3-variable cubic
   factorization goals (both left- and right-associated) and verifies `0` axioms via `#print axioms`.
