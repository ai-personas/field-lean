# FieldLean `v2.0.0` — Domain-First Master Theorem Index

**`113` Canonical Lean 4.15.0 Files (`FieldLean/All.lean`) · `584,005` Lines · `8,417` Public + `4,467` Private = `12,884` Theorems · `0` Axioms (`propext = Quot.sound = Classical.choice = sorryAx = 0`) · `4`-Flag Strict Kernel Audit · `12`-Gate Zero-Postulation Audit · `30` `pytest` Suites · `85` SPICE Packs (`465/465 PASS`) · `59` LaTeX Manuscripts**

> Auto-synchronized with the live `FieldLean/` tree via [`verification/scripts/generate_theorem_docs.py`](../verification/scripts/generate_theorem_docs.py).

## Verification Summary (`v2.0.0`)

| Metric | Verified Value |
| :--- | :--- |
| **Canonical Proof Architecture** | Single deduplicated `113`-file Lean 4.15.0 `import` DAG rooted at [`FieldLean/All.lean`](../FieldLean/All.lean) (`Init`-only, zero Mathlib, `-DwarningAsError=true --tstack=131072`) |
| **Theorem & Constant Footprint** | `8,417` public + `4,467` private = `12,884` deduplicated theorems (`10,798` defs/structures; `31,422` unified + `18,134` hardware-spec kernel-audited constants across `273,891` + `114,402` internal dependency edges) across `10` Lake libraries (`FieldLeanCore` .. `FieldLean`) |
| **Zero-Axiom & Anti-Smuggling Audit** | `0` axioms (`trustLevel := 0` reflection in [`DiscoveryCli.lean`](../FieldLean/Audit/DiscoveryCli.lean) with all 4 strict flags `--strict-audit --strict-private-dups --strict-semantic-walls --strict-global-arith`), `0` findings across all `15` Pass-5 kernel gates (`387/387` + `262/262` symbolic `OfNat` instances verified), `391` `#print axioms` spot checks in [`AxiomAudit.lean`](../FieldLean/Audit/AxiomAudit.lean), and `12`-gate audit (`260/260` law structures PASS) verified by [`verify_bottom_up_zero_postulation.py`](../verification/scripts/verify_bottom_up_zero_postulation.py) |
| **Python Simulator & Oracles** | `30` `pytest` verification suites (`533/533 PASS` in [`verification/simulator/checks/`](../verification/simulator/checks/)) |
| **Hardware SPICE Suite (`ngspice`)** | `85` packs (`465/465 PASS`: `349` `PHYSICAL_COTS`, `50` `HYBRID_ANALOG`, `66` `BEHAVIORAL_EMUL`) in [`verification/spice/`](../verification/spice/) |
| **LaTeX Manuscripts** | `59` self-contained vector-`TikZ` `.tex` sources in [`papers/MANIFEST.md`](../papers/MANIFEST.md) (incl. `4` full formal-methods manuscripts for [`Core/`](../papers/latex/core_universal_zero_axiom_setoid_mathematics_and_kernel_audit.tex), [`Analysis/`](../papers/latex/analysis_constructive_real_analysis_and_nonlinear_mna_ode.tex), [`Topology/`](../papers/latex/topology_kirchhoff_matrix_tree_and_cw_chain_homotopy.tex) & [`Hardware/`](../papers/latex/hardware_verified_sky130_gdsii_compiler_and_rv32i_pipeline.tex)) |
| **Interactive Browser Labs** | `12` HTML5 browser simulators ([`web/index.html`](../web/index.html)) |

### Honest Scope Statement

Theorems parameterized over `OrderedField F` or `NonOrderedField K` (`GF5`, `ComplexExt F`) establish exact algebraic, combinatorial, and lumped-network identities. The universal Setoid meta-kernel in [`FieldLean/Core/`](../FieldLean/Core/) (`SetoidIso` Structure Identity Principle, Five-Rule Theorem Transfer Calculus, stratified Partial-Horn Setoid theory lattice `USetoidMonoid` → `UCauchyCompleteField`, system-generating functors, certified polynomial normalizers, and universal Dirac–Sheaf cochain theory) connects discrete, finite-field, complex, Weil-jet, topological, and continuum models via [`FieldLean/Synthesis/UniversalCoreBridge.lean`](../FieldLean/Synthesis/UniversalCoreBridge.lean). Constructive analytic/continuum theorems are proved over Bishop–Bridges `CauchyReal` in [`FieldLean/Analysis/`](../FieldLean/Analysis/) and linked (including exact quadratic radical embeddings `ℚ(√2), ℚ(√3), ℚ(√5) ↪ CauchyReal` and special-angle trigonometric evaluations) into [`FieldLean/Synthesis/ContinuumEquivalence.lean`](../FieldLean/Synthesis/ContinuumEquivalence.lean) and [`FieldLean/All.lean`](../FieldLean/All.lean). Companion Python compilers (`verification/simulator/*_compiler.py`) are prototype emitters aligned with the Lean record specifications.

## Domain Architecture Summary (`FieldLean/` ↔ `docs/theorems/`)

| Domain | Lake Library | Files | Lines | Public Thms | Private Thms | Scope |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| [`Core/`](../FieldLean/Core/) | `FieldLeanCore` | `10` | `7,516` | `156` | `41` | Universal Zero-Axiom Meta-Kernel (`SetoidCarrier`, `SetoidIso` Structure Identity Principle, Five-Rule Theorem Transfer Calculus, `UCategory`/`UAdjunction` duality), Stratified Partial-Horn Setoid Theory Lattice (`USetoidMonoid` → `UCauchyCompleteField`), System-Generating Functors (`UGrothInt`, `ULocalizedRing`, `UQuotientCommRing`, `UPrimeField`, `UGaloisQuad`, `UComplex`/`UQuat`/`UOct`, `UWeilJet k`, `UTropical`, `UPadicInt`/`UPadicQ`), Certified Polynomial Normalizers, and Universal Dirac–Sheaf Cochain Theory |
| [`Algebra/`](../FieldLean/Algebra/) | `FieldLeanAlgebra` | `4` | `50,185` | `1,299` | `378` | Constructive ordered/non-ordered fields (`OrderedField`, `NonOrderedField`, `ComplexExt`, `GF5`), Setoid symmetric monoidal categories, multivariate polynomials, and `R`-linear Hochschild cohomology |
| [`Analysis/`](../FieldLean/Analysis/) | `FieldLeanAnalysis` | `8` | `34,734` | `753` | `499` | Zero-axiom `Init`-only constructive real analysis (`FieldLeanRat`, `CauchyReal`, `realExp`, `realPi`, clamped `realLnPos`, Bishop–Bridges Prop. 5.4, FTC I–II), multi-node nonlinear MNA ODE convergence, and bottom-up thermodynamic bounds |
| [`Circuits/`](../FieldLean/Circuits/) | `FieldLeanCircuits` | `13` | `229,961` | `3,333` | `582` | Electrodynamic conservation, passivity/Foster/reciprocity, three-phase & power stages, switched-capacitor & metamaterials, topolectric waveguides, energy harvesting, graph-Hodge synthesis, superconducting braiding, industrial magnetics, charge/flux braids, and open-system dichotomies |
| [`Physics/`](../FieldLean/Physics/) | `FieldLeanPhysics` | `10` | `74,439` | `453` | `1,047` | Capacitive/Galois/sub-Debye desalination models, radiative sky-window and non-equilibrium Manley–Rowe thermal networks, Casimir Hochschild cocycles & `EP_4` sensors, and multi-system photovoltaic networks |
| [`Hardware/`](../FieldLean/Hardware/) | `FieldLeanHardware` | `8` | `86,359` | `457` | `1,070` | Monoidal COTS stock synthesis, zero-DRC PCB tiles, traced monoidal RTL routing, synchronous stream coalgebras, GDSII v6.0 / RS-274X Gerber / RV32I binary codecs, verified SKY130 BEOL DRC & tag-blind LVS silicon compiler, and non-livelock 40-instruction RV32I 5-stage pipeline |
| [`Hardware/Specs/`](../FieldLean/Hardware/Specs/) | `FieldLeanHardwareSpecs` | `18` | `16,480` | `260` | `111` | `3` shared IR bases + `15` formal mixed-signal, power, RF, RV32I & 3D-IC SoC specs ([`Specs.md`](theorems/Hardware/Specs.md)) |
| [`Topology/`](../FieldLean/Topology/) | `FieldLeanTopology` | `3` | `42,064` | `996` | `578` | Ring-polymorphic Setoid CW chain homotopy (`Int` subdivided `RP^2` torsion), general-`(n, E)` Kirchhoff Matrix-Tree Theorem & two-tree effective resistance, higher-dimensional links/sheaves/fractons, and polytopes/octonions/arbitrary-`L` Haah cubic codes |
| [`Synthesis/`](../FieldLean/Synthesis/) | `FieldLeanSynthesis` | `13` | `15,966` | `374` | `84` | Cross-domain synthesis bridges uniting algebra, continuum analysis, circuits, physics, topology, and hardware compilation inside `FieldLean/All.lean` |
| [`WeilJets/`](../FieldLean/WeilJets/) | `FieldLeanWeilJets` | `23` | `22,482` | `307` | `77` | Deduplicated second-order Weil jet (`k[ε]/(ε³)`) prolongations, local-ring units, multi-system base change, and topological jet crossings |
| [`Audit/`](../FieldLean/Audit/) | `FieldLean` | `2` | `2,486` | `6` | `0` | Repository-wide zero-axiom `#print axioms` spot checks (`AxiomAudit.lean`) and `trustLevel := 0` kernel reflection + Pass-5 proof-term hygiene CLI (`DiscoveryCli.lean`) |
| [`All.lean`](../FieldLean/All.lean) | `FieldLean` | `1` | `1,333` | `23` | `0` | Unified single-DAG root importing all 112 downstream modules (`0` axioms) |
| **Total** | **`10` Lake Libraries** | **`113`** | **`584,005`** | **`8,417`** | **`4,467`** | **Complete zero-axiom `FieldLean` repository** |

## Per-File Canonical Theorem Catalogs (`docs/theorems/`)

### `Core/` (`10` Lean files)

| Lean Module | Dossier | Lines | Public Thms | Private Thms | Defs |
| :--- | :--- | :---: | :---: | :---: | :---: |
| [`FieldLean/Core/DiracSheafTheory.lean`](../FieldLean/Core/DiracSheafTheory.lean) | [`DiracSheafTheory.md`](theorems/Core/DiracSheafTheory.md) | `653` | `8` | `6` | `29` |
| [`FieldLean/Core/Functors/CayleyDicksonAndJets.lean`](../FieldLean/Core/Functors/CayleyDicksonAndJets.lean) | [`CayleyDicksonAndJets.md`](theorems/Core/CayleyDicksonAndJets.md) | `1,498` | `28` | `14` | `131` |
| [`FieldLean/Core/Functors/GrothendieckAndLocalization.lean`](../FieldLean/Core/Functors/GrothendieckAndLocalization.lean) | [`GrothendieckAndLocalization.md`](theorems/Core/GrothendieckAndLocalization.md) | `1,050` | `18` | `10` | `27` |
| [`FieldLean/Core/Functors/QuotientAndFiniteFields.lean`](../FieldLean/Core/Functors/QuotientAndFiniteFields.lean) | [`QuotientAndFiniteFields.md`](theorems/Core/QuotientAndFiniteFields.md) | `946` | `14` | `5` | `35` |
| [`FieldLean/Core/Functors/TropicalAndPadic.lean`](../FieldLean/Core/Functors/TropicalAndPadic.lean) | [`TropicalAndPadic.md`](theorems/Core/TropicalAndPadic.md) | `875` | `9` | `6` | `28` |
| [`FieldLean/Core/Meta/CategoriesAndDuality.lean`](../FieldLean/Core/Meta/CategoriesAndDuality.lean) | [`CategoriesAndDuality.md`](theorems/Core/CategoriesAndDuality.md) | `360` | `2` | `0` | `27` |
| [`FieldLean/Core/Meta/SetoidSIP.lean`](../FieldLean/Core/Meta/SetoidSIP.lean) | [`SetoidSIP.md`](theorems/Core/SetoidSIP.md) | `404` | `6` | `0` | `37` |
| [`FieldLean/Core/Meta/TransferCalculus.lean`](../FieldLean/Core/Meta/TransferCalculus.lean) | [`TransferCalculus.md`](theorems/Core/TransferCalculus.md) | `291` | `6` | `0` | `13` |
| [`FieldLean/Core/Normalizers.lean`](../FieldLean/Core/Normalizers.lean) | [`Normalizers.md`](theorems/Core/Normalizers.md) | `708` | `23` | `0` | `37` |
| [`FieldLean/Core/Theories/Lattice.lean`](../FieldLean/Core/Theories/Lattice.lean) | [`Lattice.md`](theorems/Core/Lattice.md) | `731` | `42` | `0` | `39` |

### `Algebra/` (`4` Lean files)

| Lean Module | Dossier | Lines | Public Thms | Private Thms | Defs |
| :--- | :--- | :---: | :---: | :---: | :---: |
| [`FieldLean/Algebra/HochschildAndMultiSystem.lean`](../FieldLean/Algebra/HochschildAndMultiSystem.lean) | [`HochschildAndMultiSystem.md`](theorems/Algebra/HochschildAndMultiSystem.md) | `1,928` | `93` | `13` | `58` |
| [`FieldLean/Algebra/MultivariatePolynomial.lean`](../FieldLean/Algebra/MultivariatePolynomial.lean) | [`MultivariatePolynomial.md`](theorems/Algebra/MultivariatePolynomial.md) | `908` | `12` | `35` | `61` |
| [`FieldLean/Algebra/OrderedAndFiniteFields.lean`](../FieldLean/Algebra/OrderedAndFiniteFields.lean) | [`OrderedAndFiniteFields.md`](theorems/Algebra/OrderedAndFiniteFields.md) | `23,867` | `988` | `132` | `237` |
| [`FieldLean/Algebra/SymmetricMonoidalCategory.lean`](../FieldLean/Algebra/SymmetricMonoidalCategory.lean) | [`SymmetricMonoidalCategory.md`](theorems/Algebra/SymmetricMonoidalCategory.md) | `23,482` | `206` | `198` | `230` |

### `Analysis/` (`8` Lean files)

| Lean Module | Dossier | Lines | Public Thms | Private Thms | Defs |
| :--- | :--- | :---: | :---: | :---: | :---: |
| [`FieldLean/Analysis/CauchyReal.lean`](../FieldLean/Analysis/CauchyReal.lean) | [`CauchyReal.md`](theorems/Analysis/CauchyReal.md) | `2,732` | `102` | `46` | `56` |
| [`FieldLean/Analysis/ExponentialHyperbolic.lean`](../FieldLean/Analysis/ExponentialHyperbolic.lean) | [`ExponentialHyperbolic.md`](theorems/Analysis/ExponentialHyperbolic.md) | `4,797` | `163` | `42` | `61` |
| [`FieldLean/Analysis/NonlinearMnaOde.lean`](../FieldLean/Analysis/NonlinearMnaOde.lean) | [`NonlinearMnaOde.md`](theorems/Analysis/NonlinearMnaOde.md) | `6,341` | `54` | `65` | `101` |
| [`FieldLean/Analysis/QuadraticExtension.lean`](../FieldLean/Analysis/QuadraticExtension.lean) | [`QuadraticExtension.md`](theorems/Analysis/QuadraticExtension.md) | `1,717` | `28` | `40` | `33` |
| [`FieldLean/Analysis/RationalModel.lean`](../FieldLean/Analysis/RationalModel.lean) | [`RationalModel.md`](theorems/Analysis/RationalModel.md) | `2,008` | `33` | `60` | `15` |
| [`FieldLean/Analysis/RiemannIntegralFTC.lean`](../FieldLean/Analysis/RiemannIntegralFTC.lean) | [`RiemannIntegralFTC.md`](theorems/Analysis/RiemannIntegralFTC.md) | `8,220` | `182` | `112` | `46` |
| [`FieldLean/Analysis/ThermodynamicBounds.lean`](../FieldLean/Analysis/ThermodynamicBounds.lean) | [`ThermodynamicBounds.md`](theorems/Analysis/ThermodynamicBounds.md) | `2,090` | `22` | `26` | `11` |
| [`FieldLean/Analysis/TrigonometryPi.lean`](../FieldLean/Analysis/TrigonometryPi.lean) | [`TrigonometryPi.md`](theorems/Analysis/TrigonometryPi.md) | `6,829` | `169` | `108` | `78` |

### `Circuits/` (`13` Lean files)

| Lean Module | Dossier | Lines | Public Thms | Private Thms | Defs |
| :--- | :--- | :---: | :---: | :---: | :---: |
| [`FieldLean/Circuits/ChargeFluxBraidNetworks.lean`](../FieldLean/Circuits/ChargeFluxBraidNetworks.lean) | [`ChargeFluxBraidNetworks.md`](theorems/Circuits/ChargeFluxBraidNetworks.md) | `20,177` | `122` | `148` | `221` |
| [`FieldLean/Circuits/ChiralFluctuationAndParametric.lean`](../FieldLean/Circuits/ChiralFluctuationAndParametric.lean) | [`ChiralFluctuationAndParametric.md`](theorems/Circuits/ChiralFluctuationAndParametric.md) | `28,793` | `128` | `183` | `340` |
| [`FieldLean/Circuits/ElectrodynamicConservation.lean`](../FieldLean/Circuits/ElectrodynamicConservation.lean) | [`ElectrodynamicConservation.md`](theorems/Circuits/ElectrodynamicConservation.md) | `13,661` | `259` | `4` | `150` |
| [`FieldLean/Circuits/EnergyHarvestingCycles.lean`](../FieldLean/Circuits/EnergyHarvestingCycles.lean) | [`EnergyHarvestingCycles.md`](theorems/Circuits/EnergyHarvestingCycles.md) | `15,466` | `327` | `0` | `340` |
| [`FieldLean/Circuits/GraphHodgeAndSynthesis.lean`](../FieldLean/Circuits/GraphHodgeAndSynthesis.lean) | [`GraphHodgeAndSynthesis.md`](theorems/Circuits/GraphHodgeAndSynthesis.md) | `12,111` | `302` | `1` | `251` |
| [`FieldLean/Circuits/IndustrialMagneticsAndBic.lean`](../FieldLean/Circuits/IndustrialMagneticsAndBic.lean) | [`IndustrialMagneticsAndBic.md`](theorems/Circuits/IndustrialMagneticsAndBic.md) | `12,778` | `262` | `8` | `147` |
| [`FieldLean/Circuits/NonconservativeOpenSystems.lean`](../FieldLean/Circuits/NonconservativeOpenSystems.lean) | [`NonconservativeOpenSystems.md`](theorems/Circuits/NonconservativeOpenSystems.md) | `24,974` | `193` | `113` | `357` |
| [`FieldLean/Circuits/PassivityFosterReciprocity.lean`](../FieldLean/Circuits/PassivityFosterReciprocity.lean) | [`PassivityFosterReciprocity.md`](theorems/Circuits/PassivityFosterReciprocity.md) | `14,318` | `280` | `6` | `95` |
| [`FieldLean/Circuits/RingBalancingAndConverters.lean`](../FieldLean/Circuits/RingBalancingAndConverters.lean) | [`RingBalancingAndConverters.md`](theorems/Circuits/RingBalancingAndConverters.md) | `13,280` | `98` | `87` | `183` |
| [`FieldLean/Circuits/SuperconductingSymplecticBraiding.lean`](../FieldLean/Circuits/SuperconductingSymplecticBraiding.lean) | [`SuperconductingSymplecticBraiding.md`](theorems/Circuits/SuperconductingSymplecticBraiding.md) | `14,679` | `313` | `24` | `318` |
| [`FieldLean/Circuits/SwitchedCapAndMetamaterials.lean`](../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean) | [`SwitchedCapAndMetamaterials.md`](theorems/Circuits/SwitchedCapAndMetamaterials.md) | `17,146` | `285` | `1` | `140` |
| [`FieldLean/Circuits/ThreePhaseAndPowerStages.lean`](../FieldLean/Circuits/ThreePhaseAndPowerStages.lean) | [`ThreePhaseAndPowerStages.md`](theorems/Circuits/ThreePhaseAndPowerStages.md) | `17,940` | `290` | `3` | `240` |
| [`FieldLean/Circuits/TopolectricAndWaveguides.lean`](../FieldLean/Circuits/TopolectricAndWaveguides.lean) | [`TopolectricAndWaveguides.md`](theorems/Circuits/TopolectricAndWaveguides.md) | `24,638` | `474` | `4` | `451` |

### `Physics/` (`10` Lean files)

| Lean Module | Dossier | Lines | Public Thms | Private Thms | Defs |
| :--- | :--- | :---: | :---: | :---: | :---: |
| [`FieldLean/Physics/CasimirHochschildCocycles.lean`](../FieldLean/Physics/CasimirHochschildCocycles.lean) | [`CasimirHochschildCocycles.md`](theorems/Physics/CasimirHochschildCocycles.md) | `19,109` | `56` | `276` | `310` |
| [`FieldLean/Physics/CasimirLevitationAndEpSensors.lean`](../FieldLean/Physics/CasimirLevitationAndEpSensors.lean) | [`CasimirLevitationAndEpSensors.md`](theorems/Physics/CasimirLevitationAndEpSensors.md) | `21,241` | `43` | `521` | `613` |
| [`FieldLean/Physics/GaloisVortexWaterFilter.lean`](../FieldLean/Physics/GaloisVortexWaterFilter.lean) | [`GaloisVortexWaterFilter.md`](theorems/Physics/GaloisVortexWaterFilter.md) | `402` | `6` | `1` | `9` |
| [`FieldLean/Physics/NonEquilibriumManleyRoweCooling.lean`](../FieldLean/Physics/NonEquilibriumManleyRoweCooling.lean) | [`NonEquilibriumManleyRoweCooling.md`](theorems/Physics/NonEquilibriumManleyRoweCooling.md) | `5,121` | `21` | `79` | `39` |
| [`FieldLean/Physics/PhotovoltaicMultisystem.lean`](../FieldLean/Physics/PhotovoltaicMultisystem.lean) | [`PhotovoltaicMultisystem.md`](theorems/Physics/PhotovoltaicMultisystem.md) | `19,241` | `243` | `107` | `282` |
| [`FieldLean/Physics/ProjectiveHoneycombDesalination.lean`](../FieldLean/Physics/ProjectiveHoneycombDesalination.lean) | [`ProjectiveHoneycombDesalination.md`](theorems/Physics/ProjectiveHoneycombDesalination.md) | `937` | `9` | `4` | `29` |
| [`FieldLean/Physics/RadiativeSkyWindowCooling.lean`](../FieldLean/Physics/RadiativeSkyWindowCooling.lean) | [`RadiativeSkyWindowCooling.md`](theorems/Physics/RadiativeSkyWindowCooling.md) | `3,660` | `15` | `43` | `50` |
| [`FieldLean/Physics/SubDebyeSeawaterIntercalation.lean`](../FieldLean/Physics/SubDebyeSeawaterIntercalation.lean) | [`SubDebyeSeawaterIntercalation.md`](theorems/Physics/SubDebyeSeawaterIntercalation.md) | `1,753` | `14` | `11` | `21` |
| [`FieldLean/Physics/SymplecticCapacitiveDesalination.lean`](../FieldLean/Physics/SymplecticCapacitiveDesalination.lean) | [`SymplecticCapacitiveDesalination.md`](theorems/Physics/SymplecticCapacitiveDesalination.md) | `1,832` | `36` | `0` | `24` |
| [`FieldLean/Physics/ThreeStageSolidStatePurifier.lean`](../FieldLean/Physics/ThreeStageSolidStatePurifier.lean) | [`ThreeStageSolidStatePurifier.md`](theorems/Physics/ThreeStageSolidStatePurifier.md) | `1,143` | `10` | `5` | `29` |

### `Hardware/` (`8` Lean files)

| Lean Module | Dossier | Lines | Public Thms | Private Thms | Defs |
| :--- | :--- | :---: | :---: | :---: | :---: |
| [`FieldLean/Hardware/CotsCatalogMonoidal.lean`](../FieldLean/Hardware/CotsCatalogMonoidal.lean) | [`CotsCatalogMonoidal.md`](theorems/Hardware/CotsCatalogMonoidal.md) | `14,077` | `80` | `127` | `241` |
| [`FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean`](../FieldLean/Hardware/GdsiiGerberVerilogCodecs.lean) | [`GdsiiGerberVerilogCodecs.md`](theorems/Hardware/GdsiiGerberVerilogCodecs.md) | `6,148` | `90` | `113` | `251` |
| [`FieldLean/Hardware/PcbTileGuardBandDrc.lean`](../FieldLean/Hardware/PcbTileGuardBandDrc.lean) | [`PcbTileGuardBandDrc.md`](theorems/Hardware/PcbTileGuardBandDrc.md) | `16,119` | `64` | `145` | `332` |
| [`FieldLean/Hardware/Rv32iFiveStagePipeline.lean`](../FieldLean/Hardware/Rv32iFiveStagePipeline.lean) | [`Rv32iFiveStagePipeline.md`](theorems/Hardware/Rv32iFiveStagePipeline.md) | `3,716` | `22` | `42` | `43` |
| [`FieldLean/Hardware/Sky130GdsiiCompiler.lean`](../FieldLean/Hardware/Sky130GdsiiCompiler.lean) | [`Sky130GdsiiCompiler.md`](theorems/Hardware/Sky130GdsiiCompiler.md) | `4,757` | `23` | `124` | `108` |
| [`FieldLean/Hardware/SynchronousStreamCoalgebra.lean`](../FieldLean/Hardware/SynchronousStreamCoalgebra.lean) | [`SynchronousStreamCoalgebra.md`](theorems/Hardware/SynchronousStreamCoalgebra.md) | `20,507` | `77` | `298` | `580` |
| [`FieldLean/Hardware/TracedMonoidalRtlRouter.lean`](../FieldLean/Hardware/TracedMonoidalRtlRouter.lean) | [`TracedMonoidalRtlRouter.md`](theorems/Hardware/TracedMonoidalRtlRouter.md) | `18,912` | `75` | `187` | `482` |
| [`FieldLean/Hardware/UnifiedHardwareCompiler.lean`](../FieldLean/Hardware/UnifiedHardwareCompiler.lean) | [`UnifiedHardwareCompiler.md`](theorems/Hardware/UnifiedHardwareCompiler.md) | `2,123` | `26` | `34` | `44` |
| [`FieldLean/Hardware/Specs/`](../FieldLean/Hardware/Specs/) (`18` files) | [`Specs.md`](theorems/Hardware/Specs.md) | `16,480` | `260` | `111` | `586` |

### `Topology/` (`3` Lean files)

| Lean Module | Dossier | Lines | Public Thms | Private Thms | Defs |
| :--- | :--- | :---: | :---: | :---: | :---: |
| [`FieldLean/Topology/HigherDimLinksSheavesFractons.lean`](../FieldLean/Topology/HigherDimLinksSheavesFractons.lean) | [`HigherDimLinksSheavesFractons.md`](theorems/Topology/HigherDimLinksSheavesFractons.md) | `15,689` | `463` | `211` | `554` |
| [`FieldLean/Topology/KirchhoffMatrixTreeHomology.lean`](../FieldLean/Topology/KirchhoffMatrixTreeHomology.lean) | [`KirchhoffMatrixTreeHomology.md`](theorems/Topology/KirchhoffMatrixTreeHomology.md) | `7,033` | `84` | `94` | `114` |
| [`FieldLean/Topology/PolytopesOctonionsHaahCode.lean`](../FieldLean/Topology/PolytopesOctonionsHaahCode.lean) | [`PolytopesOctonionsHaahCode.md`](theorems/Topology/PolytopesOctonionsHaahCode.md) | `19,342` | `449` | `273` | `599` |

### `Synthesis/` (`13` Lean files)

| Lean Module | Dossier | Lines | Public Thms | Private Thms | Defs |
| :--- | :--- | :---: | :---: | :---: | :---: |
| [`FieldLean/Synthesis/ActiveTopologicalSynthesis.lean`](../FieldLean/Synthesis/ActiveTopologicalSynthesis.lean) | [`ActiveTopologicalSynthesis.md`](theorems/Synthesis/ActiveTopologicalSynthesis.md) | `286` | `6` | `0` | `5` |
| [`FieldLean/Synthesis/BraidMobiusBoucherot.lean`](../FieldLean/Synthesis/BraidMobiusBoucherot.lean) | [`BraidMobiusBoucherot.md`](theorems/Synthesis/BraidMobiusBoucherot.md) | `238` | `5` | `0` | `4` |
| [`FieldLean/Synthesis/CategoricalStockSynthesis.lean`](../FieldLean/Synthesis/CategoricalStockSynthesis.lean) | [`CategoricalStockSynthesis.md`](theorems/Synthesis/CategoricalStockSynthesis.md) | `1,144` | `40` | `0` | `17` |
| [`FieldLean/Synthesis/ContinuumEquivalence.lean`](../FieldLean/Synthesis/ContinuumEquivalence.lean) | [`ContinuumEquivalence.md`](theorems/Synthesis/ContinuumEquivalence.md) | `2,716` | `86` | `11` | `50` |
| [`FieldLean/Synthesis/CotsConservationSynthesis.lean`](../FieldLean/Synthesis/CotsConservationSynthesis.lean) | [`CotsConservationSynthesis.md`](theorems/Synthesis/CotsConservationSynthesis.md) | `211` | `4` | `2` | `0` |
| [`FieldLean/Synthesis/ElectromechanicalDistributed.lean`](../FieldLean/Synthesis/ElectromechanicalDistributed.lean) | [`ElectromechanicalDistributed.md`](theorems/Synthesis/ElectromechanicalDistributed.md) | `475` | `7` | `0` | `8` |
| [`FieldLean/Synthesis/EnergyQuantumGraphSynthesis.lean`](../FieldLean/Synthesis/EnergyQuantumGraphSynthesis.lean) | [`EnergyQuantumGraphSynthesis.md`](theorems/Synthesis/EnergyQuantumGraphSynthesis.md) | `495` | `6` | `0` | `6` |
| [`FieldLean/Synthesis/FoundryRtlSynthesis.lean`](../FieldLean/Synthesis/FoundryRtlSynthesis.lean) | [`FoundryRtlSynthesis.md`](theorems/Synthesis/FoundryRtlSynthesis.md) | `510` | `11` | `2` | `5` |
| [`FieldLean/Synthesis/MonoidalCoherenceCohomology.lean`](../FieldLean/Synthesis/MonoidalCoherenceCohomology.lean) | [`MonoidalCoherenceCohomology.md`](theorems/Synthesis/MonoidalCoherenceCohomology.md) | `456` | `8` | `0` | `21` |
| [`FieldLean/Synthesis/NonlinearSpineSynthesis.lean`](../FieldLean/Synthesis/NonlinearSpineSynthesis.lean) | [`NonlinearSpineSynthesis.md`](theorems/Synthesis/NonlinearSpineSynthesis.md) | `667` | `16` | `3` | `22` |
| [`FieldLean/Synthesis/SymplecticAnyonMagnetics.lean`](../FieldLean/Synthesis/SymplecticAnyonMagnetics.lean) | [`SymplecticAnyonMagnetics.md`](theorems/Synthesis/SymplecticAnyonMagnetics.md) | `193` | `4` | `1` | `6` |
| [`FieldLean/Synthesis/ThreeDicFoundryTopology.lean`](../FieldLean/Synthesis/ThreeDicFoundryTopology.lean) | [`ThreeDicFoundryTopology.md`](theorems/Synthesis/ThreeDicFoundryTopology.md) | `6,348` | `166` | `65` | `187` |
| [`FieldLean/Synthesis/UniversalCoreBridge.lean`](../FieldLean/Synthesis/UniversalCoreBridge.lean) | [`UniversalCoreBridge.md`](theorems/Synthesis/UniversalCoreBridge.md) | `2,227` | `15` | `0` | `58` |

### `WeilJets/` (`23` Lean files)

See the consolidated catalog in [`theorems/WeilJets/WeilJets.md`](theorems/WeilJets/WeilJets.md) indexing all `23` files under [`FieldLean/WeilJets/`](../FieldLean/WeilJets/).

### `Audit/` (`2` Lean files)

| Lean Module | Dossier | Lines | Public Thms | Private Thms | Defs |
| :--- | :--- | :---: | :---: | :---: | :---: |
| [`FieldLean/Audit/AxiomAudit.lean`](../FieldLean/Audit/AxiomAudit.lean) | [`AxiomAudit.md`](theorems/Audit/AxiomAudit.md) | `757` | `6` | `0` | `0` |
| [`FieldLean/Audit/DiscoveryCli.lean`](../FieldLean/Audit/DiscoveryCli.lean) | [`DiscoveryCli.md`](theorems/Audit/DiscoveryCli.md) | `1,729` | `0` | `0` | `83` |

## 85-Pack `ngspice` Hardware Verification Index (`465/465 PASS`)

> **Pack IDs & Canonical Mapping:** `pack_01`–`pack_66` are virtual runner IDs inside [`verification/spice/runners/run_all_spice_benchmarks_v176.py`](../verification/spice/runners/run_all_spice_benchmarks_v176.py), and `pack_67_capacitive_desalination`–`pack_85_polytopes_octonions_haah_3dic_foundry` are domain-named standalone netlist directories under [`verification/spice/netlists/`](../verification/spice/netlists/); Column 2 maps every pack directly to its canonical `FieldLean/<Domain>/<File>.lean` module(s).

| Pack | Canonical `FieldLean/` Module(s) | Domain | Netlists | `PHYSICAL_COTS` | `HYBRID_ANALOG` | `BEHAVIORAL_EMUL` |
| :--- | :---: | :--- | :---: | :---: | :---: | :---: |
| `pack_01` | [`OrderedAndFiniteFields`](../FieldLean/Algebra/OrderedAndFiniteFields.lean) | Foundational Graph, Conservation & Energy-Drift | `7/7` | 7 | 0 | 0 |
| `pack_02` | [`OrderedAndFiniteFields`](../FieldLean/Algebra/OrderedAndFiniteFields.lean), [`ElectrodynamicConservation`](../FieldLean/Circuits/ElectrodynamicConservation.lean) | Nonlinear Diodes, Bregman Cap, Saturating & Hysteretic Magnetics | `7/7` | 4 | 0 | 3 |
| `pack_03` | [`ElectrodynamicConservation`](../FieldLean/Circuits/ElectrodynamicConservation.lean) | Transmission Lines, Bertotti, MOSFET/Memristor, Thermal, Yee & Exergy | `7/7` | 3 | 0 | 4 |
| `pack_04` | [`ElectrodynamicConservation`](../FieldLean/Circuits/ElectrodynamicConservation.lean), [`PassivityFosterReciprocity`](../FieldLean/Circuits/PassivityFosterReciprocity.lean) | Josephson/SQUID, MEMS Pull-In, Reciprocity, Kelvin-Onsager, Battery & Hall | `7/7` | 1 | 1 | 5 |
| `pack_05` | [`PassivityFosterReciprocity`](../FieldLean/Circuits/PassivityFosterReciprocity.lean), [`ThreePhaseAndPowerStages`](../FieldLean/Circuits/ThreePhaseAndPowerStages.lean) | Foster Slope, Nyquist Noise, Kron, Memcapacitor Counterexample & 3-Phase | `7/7` | 4 | 0 | 3 |
| `pack_06` | [`ThreePhaseAndPowerStages`](../FieldLean/Circuits/ThreePhaseAndPowerStages.lean) | Hardware Design I: Precharger, ZCS Shuttle, Harvester, eFuse, Woodbury & Choke | `6/6` | 3 | 0 | 3 |
| `pack_07` | [`ThreePhaseAndPowerStages`](../FieldLean/Circuits/ThreePhaseAndPowerStages.lean), [`SwitchedCapAndMetamaterials`](../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean) | Hardware Design II: EMI, Zobel CPL, Charge Pump, STAR, CDS & GaN ZVS | `6/6` | 4 | 0 | 2 |
| `pack_08` | [`SwitchedCapAndMetamaterials`](../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean), [`TopolectricAndWaveguides`](../FieldLean/Circuits/TopolectricAndWaveguides.lean) | Wave & Metamaterial: N-Path Circulator, Tsunami LC, PT-WPT, NIC, CRLH & CPA | `6/6` | 5 | 0 | 1 |
| `pack_09` | [`TopolectricAndWaveguides`](../FieldLean/Circuits/TopolectricAndWaveguides.lean), [`EnergyHarvestingCycles`](../FieldLean/Circuits/EnergyHarvestingCycles.lean) | Topological & Transduction: SSH, 4D Tesseract, Kramers, FHN, Faraday & Piezo | `6/6` | 3 | 1 | 2 |
| `pack_10` | [`GraphHodgeAndSynthesis`](../FieldLean/Circuits/GraphHodgeAndSynthesis.lean), [`ElectrodynamicConservation`](../FieldLean/Circuits/ElectrodynamicConservation.lean) | Frontier Topology I: Braess, Foster Sum, FDNR, Sierpinski, Bott-Duffin, pi-Flux & BVD | `7/7` | 5 | 2 | 0 |
| `pack_11` | [`OrderedAndFiniteFields`](../FieldLean/Algebra/OrderedAndFiniteFields.lean), [`ElectrodynamicConservation`](../FieldLean/Circuits/ElectrodynamicConservation.lean) | Core Completion A: Nonlinear Multi-Node, Dual-Nonlinear, Decay & Third-Law Fourier | `5/5` | 4 | 0 | 1 |
| `pack_12` | [`ElectrodynamicConservation`](../FieldLean/Circuits/ElectrodynamicConservation.lean), [`PassivityFosterReciprocity`](../FieldLean/Circuits/PassivityFosterReciprocity.lean) | Core Completion B: 3D Yee, Co-Energy, L2 Contraction, Quarter-Wave & Barbalat | `5/5` | 3 | 0 | 2 |
| `pack_13` | [`PassivityFosterReciprocity`](../FieldLean/Circuits/PassivityFosterReciprocity.lean), [`ThreePhaseAndPowerStages`](../FieldLean/Circuits/ThreePhaseAndPowerStages.lean) | Core Completion C: Manley-Rowe, PV MPPT, N-Step Adiabatic, Bragg & Meissner | `6/6` | 5 | 0 | 1 |
| `pack_14` | [`SwitchedCapAndMetamaterials`](../FieldLean/Circuits/SwitchedCapAndMetamaterials.lean), [`TopolectricAndWaveguides`](../FieldLean/Circuits/TopolectricAndWaveguides.lean) | No-Go & Parametric: PISI, Cold-Sky TEG, Cold Damping, Walsh, Neg-Mass & Ising | `6/6` | 2 | 2 | 2 |
| `pack_15` | [`TopolectricAndWaveguides`](../FieldLean/Circuits/TopolectricAndWaveguides.lean) | Topo/Quantum A: Space Tether, 2T Time-Crystal, Parametric Squeezing & Fredkin | `4/4` | 3 | 0 | 1 |
| `pack_16` | [`TopolectricAndWaveguides`](../FieldLean/Circuits/TopolectricAndWaveguides.lean) | Topo/Quantum B: SC Diode, Wilczek-Zee Holonomy, Fresnel Time-Echo & 28-Domain | `4/4` | 0 | 0 | 4 |
| `pack_17` | [`EnergyHarvestingCycles`](../FieldLean/Circuits/EnergyHarvestingCycles.lean) | Electricity Gen A: Air-Gen, 3-Case Faraday Paradox, Brillouin Rectenna & Bennet | `4/4` | 3 | 0 | 1 |
| `pack_18` | [`EnergyHarvestingCycles`](../FieldLean/Circuits/EnergyHarvestingCycles.lean) | Electricity Gen B: SSHI Piezo, >50% Over-Coupled, Tandem PV, TENG, RED & Master | `6/6` | 4 | 1 | 1 |
| `pack_19` | [`GraphHodgeAndSynthesis`](../FieldLean/Circuits/GraphHodgeAndSynthesis.lean) | Frontier Topology II: Self-Dual Bridge, Calderon DtN Cloak & Skin Funnel | `3/3` | 2 | 1 | 0 |
| `pack_20` | [`GraphHodgeAndSynthesis`](../FieldLean/Circuits/GraphHodgeAndSynthesis.lean) | Frontier Topology III: Hodge Harmonic Hole, Signed Neg-R Stability & Synthesis | `3/3` | 1 | 2 | 0 |
| `pack_21_m133_dissipative_zeno_bic_ngd` | [`IndustrialMagneticsAndBic`](../FieldLean/Circuits/IndustrialMagneticsAndBic.lean) | Nonlinear Cloaked BIC, Ohmic Zeno Resurrection, Fano-EIT & Causal NGD | `6/6` | 4 | 0 | 2 |
| `pack_22_m134_emergent_energy_dichotomy` | [`IndustrialMagneticsAndBic`](../FieldLean/Circuits/IndustrialMagneticsAndBic.lean) | Emergent Energy Extraction vs Zero-Gain Closed-Cycle Dichotomy | `6/6` | 1 | 0 | 5 |
| `pack_23_m135_aperture_current_inversion` | [`IndustrialMagneticsAndBic`](../FieldLean/Circuits/IndustrialMagneticsAndBic.lean) | Arithmetic-Harmonic Determinant Duality & Uniform-Aperture DC Inversion | `6/6` | 0 | 0 | 6 |
| `pack_24_m109_m120_quantum_symplectic_braiding` | [`SuperconductingSymplecticBraiding`](../FieldLean/Circuits/SuperconductingSymplecticBraiding.lean) | Quantum, Superconducting, Symplectic Sp(2N) & Non-Abelian Braiding | `12/12` | 1 | 7 | 4 |
| `pack_25_m121_m132_industrial_magnetics` | [`SuperconductingSymplecticBraiding`](../FieldLean/Circuits/SuperconductingSymplecticBraiding.lean), [`IndustrialMagneticsAndBic`](../FieldLean/Circuits/IndustrialMagneticsAndBic.lean) | Counter-Intuitive Industrial Magnetics: Inductrack, Inverse VRM, Cuk 3W, Cloak & EPM | `12/12` | 2 | 0 | 10 |
| `pack_26_m136_charge_sharing_braid_hankel` | [`ChargeFluxBraidNetworks`](../FieldLean/Circuits/ChargeFluxBraidNetworks.lean) | Non-Commutative Charge-Sharing Braid, All-Horizon Greedy Dominance & 4-Sample Hankel BMS | `6/6` | 6 | 0 | 0 |
| `pack_27_m137_flux_sharing_braid_hankel_smes` | [`ChargeFluxBraidNetworks`](../FieldLean/Circuits/ChargeFluxBraidNetworks.lean) | Dual Flux-Sharing SMES Braid, Rsw-Invariant Impulse Loss & 4-Sample Hankel Diagnostics | `4/4` | 4 | 0 | 0 |
| `pack_28_m138_polarity_inverting_signed_braid` | [`ChargeFluxBraidNetworks`](../FieldLean/Circuits/ChargeFluxBraidNetworks.lean) | Polarity-Inverting H-Bridge Signed-Charge Anti-Braid, Annihilation & Frustrated Extinction | `4/4` | 4 | 0 | 0 |
| `pack_29_m139_projective_mobius_cross_ratio` | [`ChargeFluxBraidNetworks`](../FieldLean/Circuits/ChargeFluxBraidNetworks.lean) | Projective Mobius Sensor Divider & 4-Tap Cross-Ratio Complete Drift/Lead Invariance | `4/4` | 4 | 0 | 0 |
| `pack_30_m140_inductorless_rc_overshoot_dichotomy` | [`ChargeFluxBraidNetworks`](../FieldLean/Circuits/ChargeFluxBraidNetworks.lean) | Inductorless Passive RC Dichotomy: Grounded Max Principle vs Floating Twin-T/Bootstrap | `4/4` | 4 | 0 | 0 |
| `pack_31_m141_absorptive_reflectionless_notch` | [`ChargeFluxBraidNetworks`](../FieldLean/Circuits/ChargeFluxBraidNetworks.lean) | Constant-Resistance Dual-Reactance Absorptive Reflectionless Notch & Zero-S11 Diplexer | `4/4` | 4 | 0 | 0 |
| `pack_32_m142_dickson_cockcroft_hierarchy` | [`ChargeFluxBraidNetworks`](../FieldLean/Circuits/ChargeFluxBraidNetworks.lean) | Switched-Cap Charge-Multiplier Conservation, Dickson vs CW 14:3 Hierarchy & Tapering | `4/4` | 4 | 0 | 0 |
| `pack_33_m143_boucherot_lcc_cc_cv` | [`ChargeFluxBraidNetworks`](../FieldLean/Circuits/ChargeFluxBraidNetworks.lean) | Boucherot LCL/LCC Wireless Immittance Gyrator, Dead-Short Immunity & CC/CV EV Charging | `4/4` | 4 | 0 | 0 |
| `pack_34_m144_polyphase_rc_image_rejection` | [`ChargeFluxBraidNetworks`](../FieldLean/Circuits/ChargeFluxBraidNetworks.lean) | 4-Phase Passive Polyphase RC Chirality Symmetry Breaking & Broadband Image Rejection | `4/4` | 4 | 0 | 0 |
| `pack_35_m145_four_cell_ring_deadbeat` | [`RingBalancingAndConverters`](../FieldLean/Circuits/RingBalancingAndConverters.lean) | 4-Cell Open-Chain Dipole Stall vs Wrap-Around Ring Exact 1-Cycle Deadbeat Collapse | `4/4` | 4 | 0 | 0 |
| `pack_36_m146_wilkinson_selective_dissipation` | [`RingBalancingAndConverters`](../FieldLean/Circuits/RingBalancingAndConverters.lean) | Wilkinson Even/Odd Selective Dissipation Combiner, sqrt(2)-Free k^2:1 & PA Fault Survival | `4/4` | 4 | 0 | 0 |
| `pack_37_m147_miller_gic_gbw_compensation` | [`RingBalancingAndConverters`](../FieldLean/Circuits/RingBalancingAndConverters.lean) | Miller vs Bootstrap Crossover, Finite-GBW Op-Amp Negative-R Trap & Riso Compensation | `4/4` | 0 | 4 | 0 |
| `pack_38_m148_r2r_switch_matching_dnl` | [`RingBalancingAndConverters`](../FieldLean/Circuits/RingBalancingAndConverters.lean) | N-Bit R-2R Self-Replication, CMOS Switch Absorption (R+Rsw/2) & Thermometer Monotonicity | `4/4` | 4 | 0 | 0 |
| `pack_39_m149_boost_rhpz_tristate_cure` | [`RingBalancingAndConverters`](../FieldLean/Circuits/RingBalancingAndConverters.lean) | Discrete Origin of Boost Converter RHP-Zero Step-Up Undershoot & Tri-State Elimination | `4/4` | 4 | 0 | 0 |
| `pack_40_m150_kinetic_proofreading_circuit` | [`RingBalancingAndConverters`](../FieldLean/Circuits/RingBalancingAndConverters.lean) | Non-Equilibrium Kinetic Proofreading Circuit Breaking Wegscheider Ceiling (gamma -> gamma^2) | `4/4` | 3 | 1 | 0 |
| `pack_41_m151_parallel_busbar_current_reversal` | [`RingBalancingAndConverters`](../FieldLean/Circuits/RingBalancingAndConverters.lean) | Parallel-Busbar Proximity Backward Current Reversal (M > L2) & 180-Deg Transposition Cure | `4/4` | 4 | 0 | 0 |
| `pack_42_m152_wave11_end_to_end_synthesis` | [`RingBalancingAndConverters`](../FieldLean/Circuits/RingBalancingAndConverters.lean) | Sixteen-Realm Cross-Domain Duality, GL(2,F) Cascade Closure & End-to-End Pipeline | `4/4` | 4 | 0 | 0 |
| `pack_43_m153_gain_kcl_dual_tellegen` | [`NonconservativeOpenSystems`](../FieldLean/Circuits/NonconservativeOpenSystems.lean) | Common-Base alpha_F<1 KCL Deficit, 3-Stage 27x Current Creation & Dual-Graph Tellegen Breaking | `4/4` | 3 | 1 | 0 |
| `pack_44_m154_torsion_stokes_poynting` | [`NonconservativeOpenSystems`](../FieldLean/Circuits/NonconservativeOpenSystems.lean) | Closed LC Baseline, Longitudinal Proca Channel, Open-Aperture Poynting Decay & Coherent Super-Accumulation | `4/4` | 4 | 0 | 0 |
| `pack_45_m155_parametric_noether_manley_rowe` | [`NonconservativeOpenSystems`](../FieldLean/Circuits/NonconservativeOpenSystems.lean) | Constant-Q Elastance 2x Pull, Autonomous 2*f0 Parametric Pump, 5x Flux Compression & Non-Hermitian MR Breaking | `4/4` | 0 | 4 | 0 |
| `pack_46_m156_symplectic_unitarity_momentum` | [`NonconservativeOpenSystems`](../FieldLean/Circuits/NonconservativeOpenSystems.lean) | Tellegen Gyrator det=-1, Hybrid Isolator det=0, Active Unilateral \|S21\|^2=4>1 & Self-Propelling Dimer Momentum | `4/4` | 0 | 4 | 0 |
| `pack_47_m157_frustrated_gauge_holonomy` | [`NonconservativeOpenSystems`](../FieldLean/Circuits/NonconservativeOpenSystems.lean) | Passive 1:2 Charge Multiplication, Open-Tree Weighted Invariant & H_loop=8 Frustrated Triangle Vacuum Extinction | `4/4` | 0 | 4 | 0 |
| `pack_48_m158_hall_onsager_grounded_rc` | [`NonconservativeOpenSystems`](../FieldLean/Circuits/NonconservativeOpenSystems.lean) | Hall-Righi-Leduc Onsager Breaking, 3-Port Chiral Circulator & 0-Inductor Grounded-Cap Hall Sign Reversal/Rebound | `4/4` | 0 | 4 | 0 |
| `pack_49_m159_integrator_drift_vs_dg` | [`NonconservativeOpenSystems`](../FieldLean/Circuits/NonconservativeOpenSystems.lean) | SPICE Gear Energy Destruction, Quartic v=q^3 Trap Closed-Cycle Anomaly (-3*h^2) & Itoh-Abe Discrete-Gradient Cure | `4/4` | 2 | 0 | 2 |
| `pack_50_m160_wave12_master_synthesis` | [`NonconservativeOpenSystems`](../FieldLean/Circuits/NonconservativeOpenSystems.lean) | N=4 H_loop=16 Ring, Zero-Power Skew Triad, Extended-Universe Ledger & End-to-End Hardware Cascade | `4/4` | 0 | 4 | 0 |
| `pack_51_m161_inductorless_rc_zeno_holonomy` | [`NonconservativeOpenSystems`](../FieldLean/Circuits/NonconservativeOpenSystems.lean) | Inductorless Marx-Farey RC Dissipative Zeno Holonomy, SO(2,F) Rotor & 4-Cap SO(3,F) Commutator | `4/4` | 4 | 0 | 0 |
| `pack_52_m162_nonlinear_ydelta_tomography` | [`NonconservativeOpenSystems`](../FieldLean/Circuits/NonconservativeOpenSystems.lean) | Non-Perturbative Y-Delta-K4 Cross-Modulation Tomography, 3rd-Order Stealth Ray & Star-Null Inversion | `4/4` | 4 | 0 | 0 |
| `pack_53_m163_incremental_rayleigh_collapse` | [`NonconservativeOpenSystems`](../FieldLean/Circuits/NonconservativeOpenSystems.lean) | Secant-Incremental Rayleigh Splitting on Series-Parallel Graphs & Ohm's-Law (s=1) Uniqueness | `4/4` | 4 | 0 | 0 |
| `pack_54_m164_passive_n_folded_bridge` | [`NonconservativeOpenSystems`](../FieldLean/Circuits/NonconservativeOpenSystems.lean) | Passive Monotone Transfer Trichotomy & K4 1N4148 N-Shaped Double-Polarity-Reversal Bridge | `4/4` | 4 | 0 | 0 |
| `pack_55_m165_chiral_foster_gyrator_compression` | [`NonconservativeOpenSystems`](../FieldLean/Circuits/NonconservativeOpenSystems.lean) | Chiral Foster's First Theorem & Universal Lossless-Gyrator Effective-Resistance Compression | `4/4` | 4 | 0 | 0 |
| `pack_56_m166_dual_lyapunov_gyrator_tur` | [`ChiralFluctuationAndParametric`](../FieldLean/Circuits/ChiralFluctuationAndParametric.lean) | Dual-Lyapunov Gyrator-RLC Quadrature Clock Sub-Unity TUR Breach (Q=7/9 < 1 < 2) & LC No-Go | `4/4` | 4 | 0 | 0 |
| `pack_57_m167_isothermal_chiral_noise_ring` | [`ChiralFluctuationAndParametric`](../FieldLean/Circuits/ChiralFluctuationAndParametric.lean) | Persistent 4:1 Isothermal Chiral Johnson-Nyquist Power Circulation & Lumped Thermal Hall Ring | `4/4` | 4 | 0 | 0 |
| `pack_58_m168_galois_reichert_rational_richards` | [`ChiralFluctuationAndParametric`](../FieldLean/Circuits/ChiralFluctuationAndParametric.lean) | Galois Element-Count Gap Refuting Reichert over Q & 12-Element sqrt-Free Rational Richards Synthesis | `4/4` | 4 | 0 | 0 |
| `pack_59_m169_finite_nudge_tellegen_learning` | [`ChiralFluctuationAndParametric`](../FieldLean/Circuits/ChiralFluctuationAndParametric.lean) | Exact Finite-Nudge Tellegen-Kron Adjoint, Squared Bregman-Tellegen Bound & BAT54 Diode LP Solver | `4/4` | 4 | 0 | 0 |
| `pack_60_m170_electrostatic_catalysis_pumps` | [`ChiralFluctuationAndParametric`](../FieldLean/Circuits/ChiralFluctuationAndParametric.lean) | Electrostatic Catalysis 7-Vertex Reachability Heptagon (<2/3) & Cold/Vacuum-Catalyst Over-Unity Pumps | `4/4` | 4 | 0 | 0 |
| `pack_61_m171_spatial_vpd_tlvr_hybrid_bound` | [`ChiralFluctuationAndParametric`](../FieldLean/Circuits/ChiralFluctuationAndParametric.lean) | Spatial AI-VPD TLVR Runaway Trilemma, SC-TLVR Cure & Clamped-Tellegen Hybrid Reactive Bound | `4/4` | 4 | 0 | 0 |
| `pack_62_m172_hodge_flux_gauge_chebyshev_z3` | [`ChiralFluctuationAndParametric`](../FieldLean/Circuits/ChiralFluctuationAndParametric.lean) | Multi-Loop Capacitive-Hodge Non-Local Faraday Flux Gauge & Chebyshev Z3 Cyclotomic Tripler | `4/4` | 4 | 0 | 0 |
| `pack_63_m173_closed_zero_casimir_persistent_dc` | [`ChiralFluctuationAndParametric`](../FieldLean/Circuits/ChiralFluctuationAndParametric.lean) | Closed Zero-Casimir Persistent DC Circulation & Newton-Gauss SO(2) Breaking | `6/6` | 6 | 0 | 0 |
| `pack_64_m174_parametric_threshold_vs_back_action_dichotomy` | [`ChiralFluctuationAndParametric`](../FieldLean/Circuits/ChiralFluctuationAndParametric.lean) | Parametric Self-Start Threshold m > 2/Q vs. Closed Self-Pump Back-Action Dichotomy (B174_01-B174_04, DOP853 cross-verified to 1.69e-16) | `4/4` | 0 | 4 | 0 |
| `pack_65_m175_complex_field_phasor_smith_poynting` | [`OrderedAndFiniteFields`](../FieldLean/Algebra/OrderedAndFiniteFields.lean) | Complex Phasor Tellegen–Poynting, 2N3906/2N3904 `-25 Ω` INIC Smith-Chart Reflection Gain, Zobel `50 Ω` Twin & Boucherot `LCL` Gyrator (`B175_01`–`B175_04`) | `4/4` | 4 | 0 | 0 |
| `pack_66_m176_nonordered_self_sustaining_oscillation_and_harvesters` | [`OrderedAndFiniteFields`](../FieldLean/Algebra/OrderedAndFiniteFields.lean) | Non-Ordered Field Ambient-Coupled Oscillation COTS Hardware Suite — Cayley Rotor, `PT`-Symmetric Harvester Dimer, Self-Starting BJT Limit-Cycle Harvester, Inductorless Gyrator-C Ring, High-`Q` Conjugate Rectenna & `2ω₀` Parametric Phase-Conjugate Generator (`nonordered_osc_01`–`nonordered_osc_06`) | `6/6` | 6 | 0 | 0 |
| [`pack_67_capacitive_desalination`](../verification/spice/netlists/pack_67_capacitive_desalination/) | [`SymplecticCapacitiveDesalination`](../FieldLean/Physics/SymplecticCapacitiveDesalination.lean) | Self-Powered Scale-Invariant 4-Bed Staggered ZCS Carousel SBCG-CDI Water Purifier & Boucherot Firewall (`p67_01`–`p67_04`) | `4/4` | 4 | 0 | 0 |
| [`pack_68_galois_vortex_water_filter`](../verification/spice/netlists/pack_68_galois_vortex_water_filter/) | [`GaloisVortexWaterFilter`](../FieldLean/Physics/GaloisVortexWaterFilter.lean) | GF5 Galois-Imaginary 5-Winding LC Quadrature Iso-Energy Tank & Chiral Wronskian Desalination Pipe (`p68_01`–`p68_04`; +1 co-sim helper deck in folder) | `4/4` | 4 | 0 | 0 |
| [`pack_69_three_stage_water_purifier`](../verification/spice/netlists/pack_69_three_stage_water_purifier/) | [`ThreeStageSolidStatePurifier`](../FieldLean/Physics/ThreeStageSolidStatePurifier.lean) | 3-Stage 100% Solid-State Water Purifier, Axial 5-Ring GF5 Check Valve & Electrolysis Clamp (`p69_01`–`p69_04`) | `4/4` | 4 | 0 | 0 |
| [`pack_70_projective_honeycomb_desalination`](../verification/spice/netlists/pack_70_projective_honeycomb_desalination/) | [`ProjectiveHoneycombDesalination`](../FieldLean/Physics/ProjectiveHoneycombDesalination.lean) | Unit-Turn P1(F5) Balun Wafer, Dual-Pole Sink & Eisenstein Shared-Wall Honeycomb Quarantine (`p70_01`–`p70_04`) | `4/4` | 4 | 0 | 0 |
| [`pack_71_sub_debye_seawater_intercalation`](../verification/spice/netlists/pack_71_sub_debye_seawater_intercalation/) | [`SubDebyeSeawaterIntercalation`](../FieldLean/Physics/SubDebyeSeawaterIntercalation.lean) | Zero-Litho Planar Bloch-Galois HZO Flex-PCB Sheet & 4-Bed PBA/BiOCl Seawater Nernst ZCS Carousel (`p71_01`–`p71_04`) | `4/4` | 4 | 0 | 0 |
| [`pack_72_radiative_sky_window_cooling`](../verification/spice/netlists/pack_72_radiative_sky_window_cooling/) | [`RadiativeSkyWindowCooling`](../FieldLean/Physics/RadiativeSkyWindowCooling.lean) | GF5 Zero-DC EHD Stripper, 5-Phase Quartic MLCC Pump, 420 K Radiative Sky-Window Skin & 100 kHz Nail Firewall (`p72_01`–`p72_04`) | `4/4` | 4 | 0 | 0 |
| [`pack_73_non_equilibrium_electrothermal_cooling`](../verification/spice/netlists/pack_73_non_equilibrium_electrothermal_cooling/) | [`NonEquilibriumManleyRoweCooling`](../FieldLean/Physics/NonEquilibriumManleyRoweCooling.lean) | Transient Electrothermal Cooling Modes: Ballistic Thermal-Inductor Overshoot, Mpemba Crossover, EP2 Zeno, Braess Cut & GF5 Kapitza (`p73_01`–`p73_04`) | `4/4` | 4 | 0 | 0 |
| [`pack_74_categorical_open_port_kernel`](../verification/spice/netlists/pack_74_categorical_open_port_kernel/) | [`SymmetricMonoidalCategory`](../FieldLean/Algebra/SymmetricMonoidalCategory.lean) | Categorical Cascaded Gyrator-Transformer, Kron Cochain Quotient, Galois Unity-PF & Pentagrammic Over-Rail Boost (`p74_01`–`p74_04`) | `4/4` | 4 | 0 | 0 |
| [`pack_75_categorical_emergent_duality`](../verification/spice/netlists/pack_75_categorical_emergent_duality/) | [`SymmetricMonoidalCategory`](../FieldLean/Algebra/SymmetricMonoidalCategory.lean) | Emergent Ramsauer Tunneling, All-Freq Zobel Diplexer, COTS BJT C3/C4 Parity, Calderon Cloak & 5x-Rail 50V Lazarus Peak (`p75_01`–`p75_04`) | `4/4` | 4 | 0 | 0 |
| [`pack_76_categorical_bridge_braess_braid`](../verification/spice/netlists/pack_76_categorical_bridge_braess_braid/) | [`SymmetricMonoidalCategory`](../FieldLean/Algebra/SymmetricMonoidalCategory.lean) | Bott-Duffin Transformerless Bridge, Passive Braess Drop, Cohn Sensitivity, k-Survivor Lazarus Equal-Ceiling & CMOS 3-Cap Braid (`p76_01`–`p76_04`) | `4/4` | 4 | 0 | 0 |
| [`pack_77_categorical_casimir_cavity`](../verification/spice/netlists/pack_77_categorical_casimir_cavity/) | [`SymmetricMonoidalCategory`](../FieldLean/Algebra/SymmetricMonoidalCategory.lean) | Boyer PEC-PMC Repulsive Cavity, Seeger-Crary MEMS Guard, Casimir-Zobel EMI Recycler, Sub-Ambient Gyrator Cold Damping & Bennet Multiplier (`p77_01`–`p77_04`) | `4/4` | 4 | 0 | 0 |
| [`pack_78_categorical_casimir_cohomology`](../verification/spice/netlists/pack_78_categorical_casimir_cohomology/) | [`CasimirHochschildCocycles`](../FieldLean/Physics/CasimirHochschildCocycles.lean), [`CasimirLevitationAndEpSensors`](../FieldLean/Physics/CasimirLevitationAndEpSensors.lean) | Categorical Casimir Cohomology, Hochschild Cocycles, Smith-Chart Quantum Levitation, `GF5` Base Change, 4D Tesseract & `EP_n` Hyper-Sensors (`p78_01`–`p78_10`) | `10/10` | 10 | 0 | 0 |
| [`pack_79_cots_catalog_oneshot_synthesis`](../verification/spice/netlists/pack_79_cots_catalog_oneshot_synthesis/) | [`CotsCatalogMonoidal`](../FieldLean/Hardware/CotsCatalogMonoidal.lean) | Categorical COTS-Stock One-Shot Circuit Synthesis & Zero-Iteration Compiler — Zobel Bridged-T Pass-1 Cascades, Single-SKU Cauer Ladders, Lossy-LC ESR Pre-Absorption, `84×` Tolerance Shielding, Kron Star-Clique, Antoniou Gyrators, Wilson Mirrors & Moore–Shannon Quad-Stock Survival (`p79_01`–`p79_10`) | `10/10` | 10 | 0 | 0 |
| [`pack_80_pcb_tile_gerber_foundry`](../verification/spice/netlists/pack_80_pcb_tile_gerber_foundry/) | [`PcbTileGuardBandDrc`](../FieldLean/Hardware/PcbTileGuardBandDrc.lean) | Lean-Spec-to-Gerber One-Shot Hardware Foundry Compiler — Post-Layout Copper-Pre-Absorbed Zobel Tiles, `[[A,B],[B,A]]` Common-Centroid Thermal Annihilation, `1 kW` Interleaved PFC + ZVS LLC SMPS, Wire-Prewarped & Finite-`A_ol` Analog AI Crossbar, Driven Guard Rings, PDN ESR Damping & ESD Clamping (`p80_01`–`p80_10`) | `10/10` | 10 | 0 | 0 |
| [`pack_81_traced_ir_pcb_and_gdsii`](../verification/spice/netlists/pack_81_traced_ir_pcb_and_gdsii/) | [`TracedMonoidalRtlRouter`](../FieldLean/Hardware/TracedMonoidalRtlRouter.lean) | Universal Traced Monoidal Hardware IR & Dual PCB-Gerber + `Sky130A` CMOS `GDSII` Foundry Compiler — Traced Feedback Biquads, Switched-Cap Virtual-Ground Integrators, Vorperian PWM/DAB Power Trees, Static CMOS + SAR/ΔΣ, Manhattan `0`-Short Channel Routing, `A-B-B-A` Cascode Bandgap, `Sky130` `xhrpoly`/`MiM` P-Cells & PCB-vs-GDSII Post-PEX Behavioral Equivalence (`p81_01`–`p81_10`) | `10/10` | 10 | 0 | 0 |
| [`pack_82_sync_rtl_sta_cts_mixed_signal_gdsii`](../verification/spice/netlists/pack_82_sync_rtl_sta_cts_mixed_signal_gdsii/) | [`SynchronousStreamCoalgebra`](../FieldLean/Hardware/SynchronousStreamCoalgebra.lean) | Synchronous `Verilog-2005`/`FIRRTL` Lowering, `NLDM`/`OCV` `STA`, Zero-Skew `H`-Tree + `DME` `CTS`, `sky130_fd_sc_hd` Standard-Cell + Analog Macro `GDSII`, `SPEF`/`SDF` PEX, Scan `DFT`/`ATPG`, Pierce Crystal + `SPI` Board Co-Sim & Cycle-Accurate RTL-vs-SPICE Bit-Exactness (`p82_01`–`p82_10`) | `10/10` | 10 | 0 | 0 |
| [`pack_83_photovoltaic_multisystem`](../verification/spice/netlists/pack_83_photovoltaic_multisystem/) | [`PhotovoltaicMultisystem`](../FieldLean/Physics/PhotovoltaicMultisystem.lean) | Chiral Solar Circulator, Polar Shift-Current PV, Kuratowski `K_{3,3}/K_5` Shade Equalizer, `Y`-`Δ` Crack Tomography & Skewed-Wheatstone Li-Fi+PV Duplexer (`p83_01`–`p83_17`) | `17/17` | 15 | 2 | 0 |
| [`pack_84_higher_dim_topology_2d_3d_4d_nd`](../verification/spice/netlists/pack_84_higher_dim_topology_2d_3d_4d_nd/) | [`HigherDimLinksSheavesFractons`](../FieldLean/Topology/HigherDimLinksSheavesFractons.lean) | `RP^2`/`K_6` Volumetric Cloak, 4D Tesseract `Q_4`, `{7,3}` Hyperbolic Mesh, 4-Loop Brunnian Quorum & 4-Tier `PTM_2` TSV (`p84_01`–`p84_10`) | `10/10` | 9 | 0 | 1 |
| [`pack_85_polytopes_octonions_haah_3dic_foundry`](../verification/spice/netlists/pack_85_polytopes_octonions_haah_3dic_foundry/) | [`PolytopesOctonionsHaahCode`](../FieldLean/Topology/PolytopesOctonionsHaahCode.lean), [`ThreeDicFoundryTopology`](../FieldLean/Synthesis/ThreeDicFoundryTopology.lean) | 8-/16-Tier `PTM_3`/`PTM_4` TSV Bus, `1:3:3:1` Dome-Free MAC, `PG(2,3)` Steiner NoC, Haah Syndrome BIST & 8-Tier 64-Sink Cloaked 3D-IC SoC (`p85_01`–`p85_20`) | `20/20` | 19 | 1 | 0 |
| **Total (`85` Packs)** | **All Domain Libraries** | **Complete Hardware & Numerical Cross-Verification Suite** | **`465/465`** | **349** | **50** | **66** |
