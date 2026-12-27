# FieldLean — Canonical Lean 4.15.0 DAG (`113` `.lean` Files)

Constructive Lean 4.15.0 formalization of universal Setoid categorical logic & functorial semantics, algebraic circuit theory, discrete cochain topology, bottom-up constructive real/calculus & nonlinear MNA ODE analysis, polymorphic ring/field algebra, Setoid symmetric monoidal e-categories & `R`-linear Hochschild cohomology, Kirchhoff Matrix-Tree & CW chain homotopy theory, and verified silicon/RISC-V hardware compilers across `10` Lake libraries (`9` domain folders + `Audit/` + `All.lean`), built on stock Lean `Init` with zero Mathlib dependencies, zero axioms, and zero postulated laws.

## Domain-First Single-DAG Layout (`FieldLean/`, `113` `.lean` files)

| Path | Files | Lake Library | Description |
| :--- | :---: | :--- | :--- |
| `../lean-toolchain` | — | — | Pinned toolchain (`leanprover/lean4:v4.15.0`) |
| `../lakefile.toml` | — | — | Lake package config (`srcDir = "."`, `-DwarningAsError=true --tstack=131072`, `113/113` `.lean` files wired across `10` `[[lean_lib]]` targets) |
| `All.lean` | `1` | `FieldLean` | Unified single-DAG root importing all `112` downstream domain modules, universal core, synthesis bridges, Weil 2-jets, continuum tower, hardware compilers, and all `18` hardware specs (`31,422` audited constants, `273,891` edges, `0` axioms) |
| `Core/` | `10` | `FieldLeanCore` | `SetoidSIP`, `TransferCalculus`, `CategoriesAndDuality`, `Theories/Lattice`, `Functors/{GrothendieckAndLocalization,QuotientAndFiniteFields,CayleyDicksonAndJets,TropicalAndPadic}`, `Normalizers`, `DiracSheafTheory` |
| `Algebra/` | `4` | `FieldLeanAlgebra` | `OrderedAndFiniteFields`, `SymmetricMonoidalCategory`, `MultivariatePolynomial`, `HochschildAndMultiSystem` |
| `Analysis/` | `8` | `FieldLeanAnalysis` | `RationalModel` → `QuadraticExtension` → `CauchyReal` → `ExponentialHyperbolic` → `TrigonometryPi` → `RiemannIntegralFTC` → `NonlinearMnaOde` → `ThermodynamicBounds` |
| `Topology/` | `3` | `FieldLeanTopology` | `KirchhoffMatrixTreeHomology`, `HigherDimLinksSheavesFractons`, `PolytopesOctonionsHaahCode` |
| `Circuits/` | `13` | `FieldLeanCircuits` | Classical-to-open-system electrodynamics (`ElectrodynamicConservation` through `ChiralFluctuationAndParametric`), from nonlinear MNA & Yee Poynting to superconducting braiding and chiral fluctuation laws |
| `Physics/` | `10` | `FieldLeanPhysics` | Idealized algebraic and lumped-network models for capacitive-deionization ports (`SymplecticCapacitiveDesalination` – `SubDebyeSeawaterIntercalation`), lumped electrothermal networks (`RadiativeSkyWindowCooling`, `NonEquilibriumManleyRoweCooling`), Redheffer/Schur 2-/3-cocycles & Jordan resolvents (`CasimirHochschildCocycles`, `CasimirLevitationAndEpSensors`), and lumped photovoltaic multi-ports (`PhotovoltaicMultisystem`) |
| `Hardware/` | `8` | `FieldLeanHardware` | `CotsCatalogMonoidal`, `PcbTileGuardBandDrc`, `TracedMonoidalRtlRouter`, `SynchronousStreamCoalgebra`, `UnifiedHardwareCompiler`, `GdsiiGerberVerilogCodecs`, `Sky130GdsiiCompiler`, `Rv32iFiveStagePipeline` |
| `Hardware/Specs/` | `18` | `FieldLeanHardwareSpecs` | `3` shared IR bases (`PcbTileIrBase`, `TracedRtlIrBase`, `SyncStreamIrBase`) + `15` formal SoC/hardware specification modules (`18,134` constants, `114,402` edges, `0` axioms) |
| `Synthesis/` | `13` | `FieldLeanSynthesis` | Cross-domain synthesis bridges (incl. `UniversalCoreBridge`, `MonoidalCoherenceCohomology`, `ThreeDicFoundryTopology`, `CategoricalStockSynthesis`) + `ContinuumEquivalence` |
| `WeilJets/` | `23` | `FieldLeanWeilJets` | `MultiSystemBaseChange`, `11` second-order Weil jet (`k[ε]/(ε³)`) prolongations (`JetProlongationsAll`), and `11` topological jet crossings (`TopologicalJetCrossingsAll`) |
| `Audit/` | `2` | `FieldLean` / `field_lean_discovery` | `AxiomAudit.lean` (`391` `#print axioms` checks) and `DiscoveryCli.lean` (kernel `CollectAxioms` `trustLevel := 0` & hardened `15`-gate Pass 5 hygiene CLI) |

## Verification Commands

```bash
ulimit -s unlimited
lake build
bash verification/scripts/verify_zero_axioms.sh --unified --strict-audit
bash verification/scripts/verify_zero_axioms.sh --specs --strict-audit
bash verification/scripts/verify_zero_axioms.sh --kernel-module FieldLean.Topology.KirchhoffMatrixTreeHomology
python3 verification/scripts/sync_and_verify_extracts.py
python3 verification/scripts/verify_bottom_up_zero_postulation.py --strict --strict-semantic
```
