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
   Runs `field_lean_discovery --module <Mod> --audit-prefix <Mod> --agnostic-only` (executing the
   `11` project-agnostic kernel gates) on `Std.Sat.CNF`, `Std.Sat.AIG`, and `Std.Data.HashMap` from
   the stock Lean 4.15.0 toolchain, verifying axiom detection, two genuine upstream Lean 4.15.0
   defects (`Std.Sat.AIG.denote_mkGate_cached` unused hypothesis and `Std.HashMap.getKey_insert`
   copy-paste duplicate of `Std.HashMap.getElem_insert`), and `0/8` false positives across the
   remaining project-agnostic theorem/definition hygiene gates.
4. **Suite D — Head-to-Head Ring Automation Profiler (`--suite ring_profiler`)**:
   Profiles `FieldLean.Core`'s `Init`-only HOAS DSL macro (`u_ring`) against `FieldLean.Automation`'s
   `MetaM` goal-reifying automation (`u_ring_auto`) and deep Setoid subterm rewriter (`u_ring_rw`)
   across `7` cases—left/right Gauss cubic, `Prop`-valued `USetoidOrderedField.le` AM–GM, `Type v`-valued
   `USetoidOrderedField.lt` strict positivity, 8-variable Euler 4-square, and 18-variable `3×3`
   determinant multiplicativity—verifying strictly `0` axioms via `#print axioms`.

## Independent External-Kernel Verification (`Lean4Lean`)

To verify the compiled `.olean` environments independently of Lean 4's C++ kernel using Mario
Carneiro's Lean-in-Lean typechecker (`digama0/lean4lean` @ `9787817` built on stock Lean 4.15.0):

```bash
bash verification/scripts/verify_lean4lean.sh            # Core (all 10 modules) + AutomationTests
bash verification/scripts/verify_lean4lean.sh --bridge   # Also verify UniversalCoreBridge
bash verification/scripts/verify_lean4lean.sh --all      # Full 113-file FieldLean.All DAG (97,859 raw consts)
```
