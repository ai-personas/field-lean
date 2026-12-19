# FieldLean (`v1.89.0`)

[![Verify Lean 4.15.0](https://github.com/ai-personas/field-lean/actions/workflows/verify-lean.yml/badge.svg)](https://github.com/ai-personas/field-lean/actions/workflows/verify-lean.yml)
[![Verify SPICE Suite](https://github.com/ai-personas/field-lean/actions/workflows/verify-spice.yml/badge.svg)](https://github.com/ai-personas/field-lean/actions/workflows/verify-spice.yml)
[![Verify Simulator](https://github.com/ai-personas/field-lean/actions/workflows/verify-simulator.yml/badge.svg)](https://github.com/ai-personas/field-lean/actions/workflows/verify-simulator.yml)
[![Web Lab Pages](https://github.com/ai-personas/field-lean/actions/workflows/pages.yml/badge.svg)](https://ai-personas.github.io/field-lean/)
[![DOI](https://zenodo.org/badge/github/1498956654.svg)](https://doi.org/10.5281/zenodo.25278540)
[![License](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Constructive, dependency-free formalization of multiphysics circuit theory in stock **Lean 4.15.0** (`Init`-only, zero axioms), paired with a **418-netlist `ngspice-39` verification suite** (`82` packs), a **Python 3 discrete-gradient MNA simulator & synchronous RTL/STA/CTS + mixed-signal `Sky130A` `GDSII` / PCB foundry compiler** (`24` verification oracles), and **12 live [HTML5 Canvas Circuit & Foundry Labs](https://ai-personas.github.io/field-lean/)**.

Every result is built bottom-up from `[OrderedField F]` and `[NonOrderedField K]` (`GF5`, `ComplexExt F`), cellular cochains, graph incidence matrices, and branch constitutive laws—conservation laws, passivity ceilings, and conservation-breaking dichotomies emerge algebraically rather than by postulate.

## Repository Map (`v1.89.0`)

| Component | Path | Verified Scope |
| :--- | :--- | :--- |
| **Lean 4.15.0 Proofs** | [`lean/axiomatic_circuits.lean`](lean/axiomatic_circuits.lean) · [`lean/field_lean_hardware_dag.lean`](lean/field_lean_hardware_dag.lean) · [`lakefile.toml`](lakefile.toml) | **189 modules** (`M01–M189`, **5,467/5,467** `#print axioms` PASS): 176-module monolith (`M01–M176` + `S27`, **6,769 theorems**, **5,050/5,050** `#print axioms` PASS) + verified [`M177–M189`](lean/) monographs (**+417** `#print axioms` PASS) + unified `Spine → M186..M189` `import` DAG (`FieldLeanHardwareDag`, **201/201** `#print axioms` PASS; `-DwarningAsError=true`) |
| **SPICE Hardware Suite** | [`spice/`](spice/) · [`run_all_spice_benchmarks_v176.py`](spice/03_runners_and_results/run_all_spice_benchmarks_v176.py) | **418/418 PASS** across 82 `ngspice-39` packs (`Packs 1–66` for `M01–M176` + `Packs 67–73` for `M178–M184` + `Packs 74–77` for `M177` + `Pack 78` for `M185` + `Pack 79` for `M186` + `Pack 80` for `M187` + `Pack 81` for `M188` + `Pack 82` for `M189`) |
| **Python MNA Simulator** | [`simulator/`](simulator/) · [`simulator/checks/`](simulator/checks/) | 22-axiom discrete-gradient MNA engine (`numpy`), synchronous RTL/STA/CTS + mixed-signal `GDSII` compiler (`m189_sync_rtl_sta_cts_mixed_signal_gdsii_compiler.py`), dual PCB-Gerber + `GDSII` compiler (`m188_universal_ir_pcb_and_gdsii_compiler.py`) + 24 automated verification oracles (`M01–M189`) |
| **HTML5 Browser Labs** | [Live Web Labs](https://ai-personas.github.io/field-lean/) · [`web/`](web/) | 12 zero-dependency interactive circuit, solid-state water purification, cosmic/emergent cooling, categorical Casimir, COTS stock compiler, Lean-to-Gerber, dual PCB + `GDSII` & synchronous RTL/STA/CTS + mixed-signal `GDSII` foundry labs |
| **Catalogs & Graphics** | [`docs/`](docs/) · [`graphics/`](graphics/) | [`THEOREM_ENCYCLOPEDIA_INDEX.md`](docs/THEOREM_ENCYCLOPEDIA_INDEX.md), 189 per-module catalogs (`docs/theorems/`), 12 formal Lean hardware specs (`lean/specs/`), illustrated diagrams |
| **Preprints & LaTeX** | [`papers/`](papers/) · [Releases](https://github.com/ai-personas/field-lean/releases) | [Flagship v1.76 preprint](papers/01_flagship_and_frontier_preprints/field_lean_v176_arxiv_preprint.pdf), 183 per-module preprints, visual guides, encyclopedia, LaTeX sources; 8,332 individual theorem PDFs attached to Release `v1.76.0` |

## Highlights

- **Flagship Overview (`v1.76.0`)** — Full architecture, zero-axiom Lean 4.15.0 foundation, and 324-netlist SPICE verification across 176 modules ([PDF](papers/01_flagship_and_frontier_preprints/field_lean_v176_arxiv_preprint.pdf)).
- **Synchronous `Verilog-2005`/`FIRRTL` RTL, `STA`/`CTS` & Mixed-Signal `Sky130A` `GDSII` Foundry Compiler (`M189`)** — Unified synchronous + mixed-signal compiler functor (`CompileSyncMixedSignalSoC`) interconnected across the single-spine `import` DAG `modules.Spine → Module_186 → Module_187 → Module_188 → Module_189` (`FieldLeanHardwareDag`, `201/201` `#print axioms` PASS), lowering 4 synchronous mixed-signal `.lean` SoC specs (`spec_sync_rv32i_edge_ai_biomedical_soc.lean`, `spec_sync_cordic_svpwm_foc_motor_soc.lean`, `spec_sync_ddc_sdr_radar_baseband_soc.lean`, `spec_sync_digital_pid_dab_microgrid_soc.lean`) to synthesizable `Verilog-2005`/`FIRRTL`, `NLDM` + Logical Effort + `OCV` `STA` timing signoff, zero-skew `H`-tree + `DME` `CTS` + glitch-free `ICG` + Gray `CDC`, `sky130_fd_sc_hd` standard-cell + analog macro binary `GDSII` v6.0 + `SPEF`/`SDF` PEX + CMP dummy fill, full-scan `DFT`/`ATPG`, `DVFS`/dual-`Vt`/power-gating, and cycle-inductive RTL-vs-post-CTS/PEX transistor SPICE bit-exactness (`50/50` zero-axiom theorems across `22,070`-line `Module_189.lean` / `24,526`-line `M189Monograph`, `10/10` COTS SPICE Pack 82; [M189](docs/theorems/Module_189.md) · [RTL/STA/GDSII Foundry Lab](https://ai-personas.github.io/field-lean/m189_sync_rtl_sta_cts_gdsii_foundry_lab.html)).
- **Universal Traced Monoidal Hardware IR & Dual PCB-Gerber + `Sky130A` CMOS `GDSII` Foundry Compiler (`M188`)** — Open compositional traced symmetric monoidal hardware IR (`MonoidalCellIR`) and product compiler functor (`UniversalCompile : HwGraphSpecECat ⥤ PcbGerberFabECat × CmosGdsiiFabECat`), lowering open `.lean` graph specs (`spec_universal_biomedical_ecg_ai_soc.lean`, `spec_universal_foc_motor_drive_bms.lean`, `spec_universal_sdr_rf_transceiver.lean`, `spec_universal_solar_mppt_dab_microgrid.lean`) simultaneously to `RS-274X` PCB Gerbers and `Sky130A` 8-byte binary `GDSII` P-cells across arbitrary rational biquads/state-space/switched-cap filters, Vorperian PWM/3-phase/DAB power trees, static CMOS + `B`-bit SAR/ΔΣ, left-edge `H-V` Manhattan `0`-short routing & Otten slicing floorplans, CMOS `g_m/I_D` + `A-B-B-A` + gain-boosted cascode + `0`-TCR bandgap, LVS/PEX equivalence, and chip-package-board co-design (`50/50` zero-axiom theorems across `20,090`-line `Module_188.lean` / `22,548`-line `M188Monograph`, `10/10` COTS SPICE Pack 81; [M188](docs/theorems/Module_188.md) · [Dual PCB + GDSII Foundry Lab](https://ai-personas.github.io/field-lean/m188_universal_ir_gerber_and_gdsii_foundry_lab.html)).
- **Lean-Spec-to-Gerber One-Shot Hardware Foundry Compiler (`M187`)** — End-to-end Setoid-enriched compiler functor (`CompileToFab : LeanSpecECat ⥤ CotsNetECat ⥤ FabBundleECat`), zero-DRC `d_min / 2` perimeter guard-band monoidal copper tiles, post-layout Gerber copper-extracted `R_cu`/`L`/`C_cu` pre-absorption (`0` PCB respins), `[[A, B], [B, A]]` common-centroid 2D thermal-gradient annihilation, `1,000 W` (`200 V → 400 V → 48 V`) interleaved PFC + ZVS LLC SMPS (`> 96%` efficiency) with `2 oz` heavy-copper ampacity & HV creepage barriers, and `1,048,576`-parameter (`16 × 256 × 256`) wire-prewarped & finite-`A_ol`-compensated Analog AI crossbar synthesis (`50/50` zero-axiom theorems across `18,095`-line `Module_187.lean` / `20,553`-line `M187Monograph`, `10/10` COTS SPICE Pack 80; [M187](docs/theorems/Module_187.md) · [Lean-to-Gerber Foundry Lab](https://ai-personas.github.io/field-lean/m187_lean_to_gerber_foundry_lab.html)).
- **Categorical COTS-Stock One-Shot Circuit Synthesis & One-Go Compiler (`M186`)** — Deterministic zero-iteration Setoid-enriched compiler functor (`CompileStock : SpecECat ⥤ StockNetECat`), zero-back-action Redheffer Zobel Bridged-T cascades, single-SKU Euclidean Cauer ladders, all-frequency lossy-LC ESR pre-absorption, Weil 2-jet `84×` (`±5% → 1/1681`) cheap-stock tolerance shielding, Kron clique-to-star BOM compression, active BJT+MLCC Antoniou gyrators & Wilson `>100×` `β`-error suppression, and Moore–Shannon `2×2` quad-stock fault-immune synthesis (`50/50` zero-axiom theorems, `10/10` COTS SPICE Pack 79; [M186](docs/theorems/Module_186.md) · [One-Go Stock Compiler Lab](https://ai-personas.github.io/field-lean/m186_categorical_stock_oneshot_compiler_lab.html)).
- **Categorical Root Kernel, Emergent Calculus & Casimir/Fluctuation Hardware (`M177`)** — Setoid-enriched categorical kernel, Redheffer–Ramsauer tunneling, Pfaffian/Braess/Lazarus fault calculus, and grounded Casimir–Boyer anti-stiction, Zobel EMI recycling, and cold damping (`85/85` zero-axiom theorems, `16/16` COTS SPICE Packs 74–77; [M177](docs/theorems/Module_177.md)).
- **Categorical Casimir Cohomology (`M185`)** — Hochschild 2- & 3-cocycle cavity gluing, passive Smith-chart quantum-levitation traps (`u_★ = 7/25`), `GF5` `-1/12 ↦ 2` vs. `B_4`/`B_6` base change, 4D Tesseract & 8D Octonion anti-stiction, `EP_2–EP_4` Jordan hyper-sensors, Borromean 3-body rings, and `10⁶`-tile stiction firewalls (`60/60` zero-axiom theorems, `10/10` COTS SPICE Pack 78; [M185](docs/theorems/Module_185.md) · [Casimir Cohomology Lab](https://ai-personas.github.io/field-lean/m185_categorical_casimir_cohomology_lab.html)).
- **Cosmic Space-Portal & Emergent Cooling Laws (`M183–M184`)** — Photonic-caloric `420 K` daytime deep-space cooling skin with `10⁶×` puncture isolation (`M183`) and six non-equilibrium/geometric cooling paradoxes (`M184`) (`26/26` zero-axiom theorems, `8/8` COTS SPICE Packs 72–73; [M183](docs/theorems/Module_183.md) · [M184](docs/theorems/Module_184.md) · [Space-Portal Lab](https://ai-personas.github.io/field-lean/m183_cosmic_space_portal_cooling_lab.html) · [Emergent Cooling Lab](https://ai-personas.github.io/field-lean/m184_emergent_impossible_cooling_lab.html)).
- **Solid-State Brackish & Seawater Purification Stack (`M178–M182`)** — Zero-membrane, zero-lithography $\mathbb{F}_5$/$\mathbb{P}^1(\mathbb{F}_5)\times\mathbb{Z}[\omega]\times Q_8$ Bloch–Galois louver sheets & sub-Debye crystal-cage seawater desalination (`46/46` zero-axiom theorems, `20/20` COTS SPICE Packs 67–71; [M178](docs/theorems/Module_178.md) · [M179](docs/theorems/Module_179.md) · [M180](docs/theorems/Module_180.md) · [M181](docs/theorems/Module_181.md) · [M182](docs/theorems/Module_182.md) · [Live Seawater Lab](https://ai-personas.github.io/field-lean/m182_solid_state_seawater_purifier_lab.html)).
- **Non-Ordered Field Self-Sustaining Dynamics (`M176`)** — Autonomous oscillators, limit cycles, and open vs. closed energy dichotomies over `GF5` and `ComplexExt F` ([PDF](papers/01_flagship_and_frontier_preprints/m176_non_ordered_field_self_sustaining_energy_generation_arxiv_preprint.pdf)).
- **Constructive Complex Extension & Phasor Theory (`M175`)** — Choice-free complex inverse, sesquilinear Tellegen–Poynting, Brune passivity, and Smith-chart unitarity ([PDF](papers/01_flagship_and_frontier_preprints/m175_non_ordered_field_complex_ext_arxiv_preprint.pdf)).
- **Parametric Self-Start vs. Closed Back-Action (`M174`)** — Exact open-boundary self-start threshold ($m > 2/Q$) contrasted with closed-box back-action cancellation ([PDF](papers/01_flagship_and_frontier_preprints/m174_parametric_self_start_vs_closed_back_action_arxiv_preprint.pdf)).
- **Persistent DC Circulation in Passive LC Rings (`M173`)** — Zero-Casimir chiral symmetry breaking sustaining persistent DC current without magnets or rectifiers ([PDF](papers/01_flagship_and_frontier_preprints/m173_closed_zero_casimir_persistent_dc_conservation_breaking_arxiv_preprint.pdf)).
- **12 COTS Circuit Breakthroughs (`M161–M172`)** — Twelve hardware-verified circuit phenomena spanning holonomy, polarity reversal, chiral Foster networks, and noise circulation ([PDF](papers/01_flagship_and_frontier_preprints/m161_m172_wave13_standout_cots_circuit_breakthroughs_arxiv_preprint.pdf)).
- **Conservation-Breaking Taxonomy (`M153–M160`)** — Exact bidirectional conditions separating energy conservation from conservation breaking across eight physical realms ([PDF](papers/01_flagship_and_frontier_preprints/m153_m160_wave12_conservation_breaking_theorems_arxiv_preprint.pdf)).

## Quick Start

**1. Verify Lean 4.15.0 Proofs (Zero Axioms)**
```bash
# elan auto-detects leanprover/lean4:v4.15.0 from root lean-toolchain
ulimit -s unlimited
lake build AxiomaticCircuits FieldLeanHardwareDag

# Run kernel #print axioms zero-axiom audits
bash lean/verify_zero_axioms.sh        # 5,050/5,050 monolith checks
bash lean/verify_zero_axioms.sh --hardware-dag # unified Spine->M186..M189 import DAG (201/201 audits)
bash lean/verify_zero_axioms.sh --m189 # standalone M189 monograph (50/50 audits)
bash lean/verify_zero_axioms.sh --m188 # standalone M188 monograph (50/50 audits)
bash lean/verify_zero_axioms.sh --m187 # standalone M187 monograph (50/50 audits)
bash lean/verify_zero_axioms.sh --m186 # standalone M186 monograph (50/50 audits)
bash lean/verify_zero_axioms.sh --m176 # standalone M176 monograph

# Or compile a standalone monograph directly
lean -DwarningAsError=true --tstack=131072 lean/m189_sync_rtl_sta_cts_and_mixed_signal_gdsii_monograph.lean
```

**2. Run the Python Simulator, Foundry Compiler & Oracles**
```bash
python3 -m venv .venv && source .venv/bin/activate
pip install -e ".[dev]"
python3 simulator/field_lean_circuit_simulator.py
python3 simulator/m189_sync_rtl_sta_cts_mixed_signal_gdsii_compiler.py
python3 simulator/m188_universal_ir_pcb_and_gdsii_compiler.py
python3 simulator/m187_lean_to_fab_foundry_compiler.py
pytest simulator/checks/
```

**3. Run the `ngspice-39` SPICE Suite**
```bash
python3 spice/03_runners_and_results/run_all_spice_benchmarks_v176.py
# Or run Pack 82 (M189), Pack 81 (M188), and Pack 80 (M187) standalone:
python3 spice/03_runners_and_results/pack_82_m189_sync_rtl_sta_cts_mixed_signal_gdsii_spice.py
python3 spice/03_runners_and_results/pack_81_m188_universal_ir_pcb_and_gdsii_spice.py
python3 spice/03_runners_and_results/pack_80_m187_lean_to_gerber_foundry_spice.py
```

**4. Open the Interactive Web Labs**
Launch the live deployment at **[ai-personas.github.io/field-lean](https://ai-personas.github.io/field-lean/)** or open [`web/m189_sync_rtl_sta_cts_gdsii_foundry_lab.html`](web/m189_sync_rtl_sta_cts_gdsii_foundry_lab.html), [`web/m188_universal_ir_gerber_and_gdsii_foundry_lab.html`](web/m188_universal_ir_gerber_and_gdsii_foundry_lab.html), [`web/m187_lean_to_gerber_foundry_lab.html`](web/m187_lean_to_gerber_foundry_lab.html), and [`web/field_lean_circuit_lab.html`](web/field_lean_circuit_lab.html) locally.

## Authorship, Citation & License

- **Author:** Ramesh Ganesan, with substantial code, proof-engineering, and drafting assistance from **Google Gemini**.
- **Scope:** Lean proofs are kernel-checked by stock Lean 4.15.0 with zero external axioms and SPICE netlists are reproduced in `ngspice-39`; physical interpretations, prose, and hardware extrapolations remain exploratory and open to scrutiny via Issues and PRs.
- **Citation & Archives:** See [`CITATION.cff`](CITATION.cff) · Zenodo DOI [`10.5281/zenodo.25382796`](https://doi.org/10.5281/zenodo.25382796) (latest: [`10.5281/zenodo.25278540`](https://doi.org/10.5281/zenodo.25278540)) · Software Heritage [`swh:1:snp:9283b19faaef951ccb0fbbc8ea9a49f58ed8bf74`](https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https://github.com/ai-personas/field-lean).
- **Docs & Policy:** [`CHANGELOG.md`](CHANGELOG.md) · [`ROADMAP.md`](ROADMAP.md) · [`CONTRIBUTING.md`](CONTRIBUTING.md) · [`SECURITY.md`](SECURITY.md) · [`CODE_OF_CONDUCT.md`](CODE_OF_CONDUCT.md) · [Apache-2.0 License](LICENSE).
