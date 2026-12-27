# `FieldLean.Hardware.UnifiedHardwareCompiler`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Hardware/UnifiedHardwareCompiler.lean`](../../../FieldLean/Hardware/UnifiedHardwareCompiler.lean)
- **Verified Metrics:** `2,123` lines · `26` public theorems · `34` private theorems · `44` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Companion Artifacts:** [Conference Manuscript](../../../papers/latex/hardware_verified_sky130_gdsii_compiler_and_rv32i_pipeline.tex)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

FieldLean Unified Hardware Foundry `import` DAG (`modules.Spine` → `Module_186` → `Module_187` → `Module_188` → `Module_189`) Interconnects all 200 public theorems (and 2,245+ private lemmas) of Modules 186–189 across a single canonical `OrderedField` / `NonOrderedField` / `ComplexExt` / `GF5` / `smc_ECategory` kernel spine with zero duplicated typeclasses…

## Public Zero-Axiom Theorems (`26`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L23`](../../../FieldLean/Hardware/UnifiedHardwareCompiler.lean#L23) | `sync_cross_module_cots_to_sync_unified_import_dag_coherence` | Cross-module unified-kernel composition theorem across `Module_188` and `Module_189`: Proves directly across the `Module_188` / `Module_189` boundary that… |
| [`L69`](../../../FieldLean/Hardware/UnifiedHardwareCompiler.lean#L69) | `sync_cross_module_cots_to_sync_four_module_coupled_dag_theorem` | Genuine four-module coupled DAG coherence theorem over a single shared `[OrderedField F]`: Directly exposes ALL FOUR hardware modules (`Module_186`… |
| [`L194`](../../../FieldLean/Hardware/UnifiedHardwareCompiler.lean#L194) | `cots_to_rtl_to_sync_matched_gain_coherence` | — |
| [`L217`](../../../FieldLean/Hardware/UnifiedHardwareCompiler.lean#L217) | `pcb_to_rtl_guard_band_width_lowering_eq` | — |
| [`L238`](../../../FieldLean/Hardware/UnifiedHardwareCompiler.lean#L238) | `rtl_to_sync_htree_skew_and_lvs_closure` | — |
| [`L261`](../../../FieldLean/Hardware/UnifiedHardwareCompiler.lean#L261) | `cots_pcb_rtl_sync_coupled_stock_to_foundry_certificate` | — |
| [`L379`](../../../FieldLean/Hardware/UnifiedHardwareCompiler.lean#L379) | `skuBomCount_pos` | Every synthesized single-SKU network contains at least one physical part. |
| [`L475`](../../../FieldLean/Hardware/UnifiedHardwareCompiler.lean#L475) | `compileRationalToSingleSku_sound_and_complete` | Bottom-up compiler soundness and completeness for `compileRationalToSingleSku`: For ALL `OrderedField F`, `R_stock > 0`, and `p q fuel : Nat` with… |
| [`L618`](../../../FieldLean/Hardware/UnifiedHardwareCompiler.lean#L618) | `e12_decade_coverage_within_10pct` | Every integer target `t ∈ [10, 100]` (full decade including `83..99` wrap-around to `100`) has an E12 catalog pick `m ∈ iec60063_E12_mantissas` satisfying the… |
| [`L742`](../../../FieldLean/Hardware/UnifiedHardwareCompiler.lean#L742) | `retiming_arbitrary_path_and_cycle_weight_invariance` | Arbitrary-graph Leiserson–Saxe retiming invariance: 1. Path register telescoping: `pathRegSum (retimedWeight G r) π = pathRegSum G.regWeight π + r v - r u`.… |
| [`L789`](../../../FieldLean/Hardware/UnifiedHardwareCompiler.lean#L789) | `pathCombDelay_append` | Additivity of combinational delay across concatenated edge lists. |
| [`L802`](../../../FieldLean/Hardware/UnifiedHardwareCompiler.lean#L802) | `pathCombDelay_nonneg` | Non-negativity of combinational path delay when every edge has non-negative `combDelay`. |
| [`L832`](../../../FieldLean/Hardware/UnifiedHardwareCompiler.lean#L832) | `retiming_clock_period_single_edge_lower_bound` | Single-edge clock-period lower bound and pipeline-register cut theorem: 1. If retiming `r` is clock-period feasible for `T_clk` and edge `e` has zero retimed… |
| [`L863`](../../../FieldLean/Hardware/UnifiedHardwareCompiler.lean#L863) | `retiming_zero_reg_path_arrival_telescope` | Multi-hop Bellman–Ford combinational arrival-time potential telescoping along arbitrary-length zero-register directed paths (including cyclic sequential… |
| [`L912`](../../../FieldLean/Hardware/UnifiedHardwareCompiler.lean#L912) | `retiming_bellman_ford_arrival_certifies_clock_period_feasible` | **Leiserson–Saxe Multi-Hop Bellman–Ford Clock-Period Feasibility Certificate** (0 axioms): On ANY arbitrary (possibly cyclic) sequential graph… |
| [`L990`](../../../FieldLean/Hardware/UnifiedHardwareCompiler.lean#L990) | `gdsStrans_preserves_distSq_and_bboxArea` | Exact `L1`, `L∞`, squared-Euclidean distance, and bounding-box area invariance across all 8 GDSII `STRANS` mirror/rotation modes. |
| [`L1076`](../../../FieldLean/Hardware/UnifiedHardwareCompiler.lean#L1076) | `gdsStrans_group_laws` | Full dihedral `D_4` group and action laws for GDSII `STRANS` (order 8): 1. Action identity: `gdsStransApply gdsStransId p = p`. 2. Action homomorphism… |
| [`L1108`](../../../FieldLean/Hardware/UnifiedHardwareCompiler.lean#L1108) | `verified_single_sku_to_drc_layout_and_sta_pipeline` | Non-degenerate Stock-to-Foundry Pipeline Theorem: Compiles any positive rational `(p + 1) / (q + 1)` into a concrete `SingleSkuNetAST`, sizes non-zero… |
| [`L1338`](../../../FieldLean/Hardware/UnifiedHardwareCompiler.lean#L1338) | `solveBellmanFordClockFeasible_sound` | Soundness of the executable Bellman-Ford solver: whenever `solveBellmanFordClockFeasible numV edges tClk = some arr`, every vertex satisfies… |
| [`L1369`](../../../FieldLean/Hardware/UnifiedHardwareCompiler.lean#L1369) | `solveBellmanFordSeqGraph_certifies_feasible` | Direct bridge from `solveBellmanFordClockFeasible` to `IsClockPeriodFeasible` on any `SeqGraph F V E` whose zero-register edges appear in `edges` with… |
| [`L1391`](../../../FieldLean/Hardware/UnifiedHardwareCompiler.lean#L1391) | `sampleBfDag_feasible` | — |
| [`L1396`](../../../FieldLean/Hardware/UnifiedHardwareCompiler.lean#L1396) | `sampleBfPosCycle_infeasible` | — |
| [`L1625`](../../../FieldLean/Hardware/UnifiedHardwareCompiler.lean#L1625) | `synthesizeEuclideanCauer_sound` | Exact continued-fraction soundness theorem: for all `p, q : Nat` with `0 < q` and `q ≤ fuel`, evaluating the synthesized `CauerLadder FieldLeanRat` equals… |
| [`L1805`](../../../FieldLean/Hardware/UnifiedHardwareCompiler.lean#L1805) | `e12_rational_decade_coverage_full_tight_1_9` | Full continuous rational decade coverage for IEC 60063 E12 at the **exact sharp gap-free bound `1/9`** (`9 * \|n/d - m\| ≤ m`, `≈ 11.11%`) for EVERY rational… |
| [`L1934`](../../../FieldLean/Hardware/UnifiedHardwareCompiler.lean#L1934) | `e12_rational_10pct_gap_witness` | Exact counterexample proving IEC 60063 E12 has a genuine continuous rounding gap: `q = 40/3 ≈ 13.333` exceeds `±10%` error (`1/9 ≈ 11.11%`) against every E12… |
| [`L1985`](../../../FieldLean/Hardware/UnifiedHardwareCompiler.lean#L1985) | `e12_rational_decade_coverage_within_10pct` | Exact `±10%` continuous rational coverage on `[10, 100]` outside the two verified IEC 60063 rounding gaps `(66/5, 27/2)` (`(13.2, 13.5)`) and… |
