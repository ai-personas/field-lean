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
3. **Suite C — Unmodified Upstream Lean 4.15.0 `Std` & `Lean4Lean` Libraries (`--suite lean_std`)**:
   Runs `field_lean_discovery --module <Mod> --audit-prefix <Mod> --agnostic-only` (executing the
   `11` project-agnostic kernel gates with `Linter.isDeprecated` filtering in Gate 7) across all
   `4` fast stock Lean 4.15.0 `Std` packages (`Std.Sat`, `Std.Data`, `Std.Internal`, `Std.Time`:
   `4,346` constants) plus optional local `Lean4Lean` + `Batteries`/`Lake` (`2,611` constants when
   cached at `$LEAN4LEAN_DIR`, `6,957` unmodified external constants total), verifying axiom
   detection, `3` genuine upstream Lean 4.15.0 `Std` defects (`Std.Sat.AIG.denote_mkGate_cached`
   unused premise, `Std.HashMap.getKey_insert` copy-paste duplicate of `getElem_insert`, and
   `Std.DHashMap.Internal.List.getValue?_insertEntry_of_self` vs. `getValue?_insertEntry_self`
   proved twice `16` lines apart in `Associative.lean:1021,1037`), `0/10` findings inside
   `Lean4Lean` itself, `0` false positives across all `7` remaining theorem/def hygiene gates, and
   empirical quantification of Gate 12's algebraic-scalar scope on `Std.Time`/`Lake` subtypes.
4. **Suite D — Head-to-Head Ring Automation Profiler (`--suite ring_profiler`)**:
   Profiles `FieldLean.Core`'s `Init`-only HOAS DSL macro (`u_ring`) against `FieldLean.Automation`'s
   `MetaM` goal-reifying automation (`u_ring_auto`) and deep extensible Setoid subterm rewriter
   (`u_ring_rw` / `with hCongr`) across `13` cases—left/right Gauss cubic, `Prop`-valued
   `USetoidOrderedField.le` AM–GM, `Type v`-valued `USetoidOrderedField.lt` strict positivity,
   8-variable Euler 4-square, 18-variable `3×3` determinant multiplicativity, **`5` native
   `FieldLeanCore` replays** (`UMat2`, `UMat3`, `UQuat`, `UOct` Degen–Graves 8-square, and `UOct`
   alternativity [24 eqs], compressing `118` dedicated / `158` total manual AST+proof lines to `5`
   one-word `by u_ring_auto` proofs), and user-supplied `Type v` `with hCongr`—verifying strictly
   `0` axioms via `#print axioms`.

## Independent External-Kernel Verification (`Lean4Lean`)

To verify the compiled `.olean` environments independently of Lean 4's C++ kernel using Mario
Carneiro's Lean-in-Lean typechecker (`digama0/lean4lean` @ `9787817` built on stock Lean 4.15.0):

```bash
bash verification/scripts/verify_lean4lean.sh            # Core (all 10 modules) + AutomationTests
bash verification/scripts/verify_lean4lean.sh --bridge   # Also verify UniversalCoreBridge
bash verification/scripts/verify_lean4lean.sh --all      # Full 113-file FieldLean.All DAG (97,859 raw consts)
```
