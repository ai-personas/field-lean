# FieldLean — Canonical Lean 4.15.0 DAG (`113` `Init`-Only DAG + `2` Companion `FieldLeanAutomation` Files)

Constructive Lean 4.15.0 formalization of universal Setoid categorical logic & functorial semantics, algebraic circuit theory, discrete cochain topology, bottom-up constructive real/calculus & nonlinear MNA ODE analysis, polymorphic ring/field algebra, Setoid symmetric monoidal e-categories & `R`-linear Hochschild cohomology, Kirchhoff Matrix-Tree & CW chain homotopy theory, and verified silicon/RISC-V hardware compilers across `11` canonical `Init`-only Lake libraries (`10` core/domain libraries + root `FieldLean`) plus `1` companion elaboration-time automation library (`FieldLeanAutomation`, `12` `[[lean_lib]]` targets total, outside `FieldLeanCore` and `All.lean`, emitting `0`-axiom kernel proofs), built on stock Lean 4.15.0 with zero Mathlib dependencies, zero axioms, and zero postulated laws.

## Domain-First Single-DAG Layout (`FieldLean/`, `115` `.lean` files)

| Path | Files | Lake Library | Description |
| :--- | :---: | :--- | :--- |
| `../lean-toolchain` | — | — | Pinned toolchain (`leanprover/lean4:v4.15.0`) |
| `../lakefile.toml` | — | — | Lake package config (`srcDir = "."`, `-DwarningAsError=true --tstack=131072`, `115/115` `.lean` files wired across `12` `[[lean_lib]]` targets) |
| `All.lean` | `1` | `FieldLean` | Unified single-DAG root importing all `112` downstream domain modules, universal core, synthesis bridges, Weil 2-jets, continuum tower, hardware compilers, and all `18` hardware specs (`31,571` audited constants, `275,597` edges, `0` axioms; `97,920` raw constants verified by Pass-0 replay and `Lean4Lean --fresh`) |
| `Core/` | `10` | `FieldLeanCore` | `SetoidSIP`, `TransferCalculus`, `CategoriesAndDuality`, `Theories/Lattice`, `Functors/{GrothendieckAndLocalization,QuotientAndFiniteFields,CayleyDicksonAndJets,TropicalAndPadic}`, `Normalizers`, `DiracSheafTheory` |
| `Algebra/` | `4` | `FieldLeanAlgebra` | `OrderedAndFiniteFields`, `SymmetricMonoidalCategory`, `MultivariatePolynomial`, `HochschildAndMultiSystem` |
| `Analysis/` | `8` | `FieldLeanAnalysis` | `RationalModel` → `QuadraticExtension` → `CauchyReal` → `ExponentialHyperbolic` → `TrigonometryPi` → `RiemannIntegralFTC` → `NonlinearMnaOde` → `ThermodynamicBounds` |
| `Topology/` | `3` | `FieldLeanTopology` | `KirchhoffMatrixTreeHomology`, `HigherDimLinksSheavesFractons`, `PolytopesOctonionsHaahCode` |
| `Circuits/` | `13` | `FieldLeanCircuits` | Classical-to-open-system electrodynamics (`ElectrodynamicConservation` through `ChiralFluctuationAndParametric`), from nonlinear MNA & Yee Poynting to superconducting braiding and chiral fluctuation laws |
| `Physics/` | `10` | `FieldLeanPhysics` | Idealized algebraic and lumped-network models for capacitive-deionization ports (`SymplecticCapacitiveDesalination` – `SubDebyeSeawaterIntercalation`), lumped electrothermal networks (`RadiativeSkyWindowCooling`, `NonEquilibriumManleyRoweCooling`), Redheffer/Schur 2-/3-cocycles & Jordan resolvents (`CasimirHochschildCocycles`, `CasimirLevitationAndEpSensors`), and lumped photovoltaic multi-ports (`PhotovoltaicMultisystem`) |
| `Hardware/` | `8` | `FieldLeanHardware` | `CotsCatalogMonoidal`, `PcbTileGuardBandDrc`, `TracedMonoidalRtlRouter`, `SynchronousStreamCoalgebra`, `UnifiedHardwareCompiler`, `GdsiiGerberVerilogCodecs`, `Sky130GdsiiCompiler`, `Rv32iFiveStagePipeline` |
| `Hardware/Specs/` | `18` | `FieldLeanHardwareSpecs` | `3` shared IR bases (`PcbTileIrBase`, `TracedRtlIrBase`, `SyncStreamIrBase`) + `15` formal SoC/hardware specification modules (`18,249` constants, `115,577` edges, `0` axioms) |
| `Synthesis/` | `13` | `FieldLeanSynthesis` | Cross-domain synthesis bridges (incl. `UniversalCoreBridge`, `MonoidalCoherenceCohomology`, `ThreeDicFoundryTopology`, `CategoricalStockSynthesis`) + `ContinuumEquivalence` |
| `WeilJets/` | `23` | `FieldLeanWeilJets` | `MultiSystemBaseChange`, `11` second-order Weil jet (`k[ε]/(ε³)`) prolongations (`JetProlongationsAll`), and `11` topological jet crossings (`TopologicalJetCrossingsAll`) |
| `Audit/` | `2` | `FieldLean` / `field_lean_discovery` | `AxiomAudit.lean` (`417` `#print axioms` checks) and `DiscoveryCli.lean` (Pass-0 `Lean.Environment.replay`, `CollectAxioms` `trustLevel := 0`, and hardened `15`-gate Pass 5 CLI: `11` project-agnostic gates via `--agnostic-only` + `4` library-policy gates) |
| `Automation/` | `2` | `FieldLeanAutomation` | Companion elaboration-time `MetaM` reflective automation (`URingAuto.lean`: `u_ring_auto` + extensible `u_ring_rw ... with hCongr`; `URingAutoTests.lean`: `16/16` `#print axioms` zero-axiom proofs incl. `5` native `FieldLeanCore` theorem replays compressing `118` dedicated / `158` total manual AST+proof lines to `5` one-word proofs & user `Type v` `with hCongr`) kept strictly outside `FieldLeanCore` and `All.lean` |

## Verification Commands

```bash
ulimit -s unlimited
lake build
bash verification/scripts/verify_zero_axioms.sh --unified --strict-audit --replay-kernel
bash verification/scripts/verify_zero_axioms.sh --specs --strict-audit
bash verification/scripts/verify_lean4lean.sh --all
python3 verification/scripts/sync_and_verify_extracts.py
python3 verification/scripts/verify_bottom_up_zero_postulation.py --strict --strict-semantic
python3 verification/benchmarks/run_audit_benchmarks.py
```
