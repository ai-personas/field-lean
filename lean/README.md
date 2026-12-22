# FieldLean — Canonical Lean 4.15.0 DAG

Constructive Lean 4.15.0 formalization of algebraic circuit theory, discrete cochain topology, bottom-up constructive real and transcendental analysis, non-ordered field algebra (`GF5`, `ComplexExt F`, `m177_CommRingCore R`), and compositional hardware layout/IR models (`M01`–`M192`), built on stock Lean `Init` with zero external dependencies, zero axioms, and zero postulated physical or mathematical laws.

## Canonical Single-DAG Layout (`lean/`, `96` `.lean` files)

| Path | Description |
| :--- | :--- |
| `../lean-toolchain` | Pinned toolchain (`leanprover/lean4:v4.15.0`) |
| `../lakefile.toml` | Lake package config (`srcDir = "lean"`, `-DwarningAsError=true --tstack=131072`, `96/96` `.lean` files wired) |
| `verify_zero_axioms.sh` | Zero-axiom and kernel hygiene audit runner (`--unified`, `--specs`, `--kernel-module`, `--strict-audit`) |
| `FieldLean/All.lean` | Single canonical root importing all 192 modules (`M01`–`M192`), `Bridges` (`B01`–`B11`), `Emergent` (`22` modules), `Verification` (`9` modules including the constructive continuum tower), `DiscoveredTheorems`, and `specs` (`18` modules) |
| `FieldLean/RationalModel.lean` · `AlgebraicReal.lean` · `ConstructiveReal.lean` · `ConstructiveAnalysisExp.lean` · `ConstructiveTrig.lean` | Bottom-up zero-axiom constructive number & transcendental tower: `FieldLeanRat`, quadratic extensions $\mathbb{Q}(\sqrt{d})$, Bishop–Bridges `CauchyReal` (`realLim`, `realSqrt`), Cauchy-product `exp`/`sinh`/`cosh`/`tanh` (Boltzmann, Brillouin, Shockley), and `sin`/`cos`/`sinc`/`π` bisection enclosure |
| `FieldLean/Core.lean` | Algebraic foundations (`OrderedField`, `NonOrderedField`, `ComplexExt`, `GF5`) and `M01`–`M15`, `M175`–`M176` |
| `FieldLean/Waves/` | Wave modules `W01`–`W07a` (`13` files covering `M16`–`M174`) |
| `FieldLean/Categorical.lean` | `M177` Setoid-enriched open-port categorical foundation |
| `FieldLean/Frontier/` | Modules `M178`–`M192` (including `M185Part1` and consolidated `M186`–`M189`) |
| `FieldLean/HardwareDag.lean` | Unified hardware import spine connecting `M186`–`M189` |
| `FieldLean/Bridges/` | Cross-module bridge suites `B01`–`B11` (`11` files) |
| `FieldLean/Emergent/` | Multi-carrier lifts and cross-syntheses (`Lift01`–`10`, `LiftAll`, `Cross01`–`10`, `CrossAll`) |
| `FieldLean/BottomUpDerivations.lean` · `HardwareSerialization.lean` · `FrontierAxiomAudit.lean` · `CanonicalEquivalence.lean` | Microscopic derivations of Landauer/Clausius/Carnot/Foster laws, byte/ASCII `RS-274X` & `GDSII` round-trip codecs, frontier axiom audits, and equivalence proofs |
| `FieldLean/Discovery.lean` | Kernel `CollectAxioms` (`trustLevel := 0`) and hygiene CLI (`field_lean_discovery`) |
| `specs/` | `3` shared IR bases (`spec_m187/188/189_ir_base`) and `15` hardware specification modules |

## Verification Commands

```bash
./lean/verify_zero_axioms.sh --unified
./lean/verify_zero_axioms.sh --specs
python3 scripts/sync_and_verify_extracts.py
python3 scripts/verify_bottom_up_zero_postulation.py --strict
```
