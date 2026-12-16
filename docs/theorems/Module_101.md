# Module 101: Carlin–Youla Nullor (`Nullator + Norator`) Singular Circuit Topology, Davies–Mayeda Two-Tree Solvability Theorem, & Universal Inductorless Synthesis of Gyrators, `FDNR` Supercapacitors, `NIC`s, & Circulators

> **Lean 4.15.0 Module Source**: [`lean/modules/Module_101_Nullor_GIC_and_Bruton_FDNR.lean`](../../lean/modules/Module_101_Nullor_GIC_and_Bruton_FDNR.lean) (`L115,764–L117,212` in `axiomatic_circuits.lean`, **1,449 lines**, **40 public + 0 private = 40 machine-verified theorems**, `0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`, `0` custom axioms)
> **Discovery Wave**: Wave 7 · **SPICE Verification**: Pack 10 (2 PASS)
> **Master Index**: [`docs/THEOREM_ENCYCLOPEDIA_INDEX.md`](../THEOREM_ENCYCLOPEDIA_INDEX.md)
> **Release**: `v174` (`2026-12-15`)

## Overview

**Module 101** formalizes Carlin–Youla Nullor (`Nullator + Norator`) Singular Circuit Topology, Davies–Mayeda Two-Tree Solvability Theorem, & Universal Inductorless Synthesis of Gyrators, `FDNR` Supercapacitors, `NIC`s, & Circulators strictly bottom-up in stock Lean 4.15.0 (`Init`-only) over an abstract constructive `[OrderedField F]` without assuming conservation laws, reciprocity, or no-go decrees. All 40 public theorems pass `#print axioms` with zero axioms and zero compiler warnings under `-DwarningAsError=true`.

## Complete Index of Public Zero-Axiom Theorems (40 Public + 0 Private = 40 Total)

| # | Lean 4 Symbol | Kind | Zero-Axiom Audit |
| :---: | :--- | :---: | :---: |
| `01` | `AxiomaticCircuits.m101_complex_ext` | Supporting Lemma | `0` axioms (`PASS`) |
| `02` | `AxiomaticCircuits.m101_two_mul` | Supporting Lemma | `0` axioms (`PASS`) |
| `03` | `AxiomaticCircuits.m101_div_one` | Supporting Lemma | `0` axioms (`PASS`) |
| `04` | `AxiomaticCircuits.m101_zero_div` | Supporting Lemma | `0` axioms (`PASS`) |
| `05` | `AxiomaticCircuits.m101_neg_div` | Supporting Lemma | `0` axioms (`PASS`) |
| `06` | `AxiomaticCircuits.m101_inv_ne_zero` | Supporting Lemma | `0` axioms (`PASS`) |
| `07` | `AxiomaticCircuits.m101_inv_inv` | Supporting Lemma | `0` axioms (`PASS`) |
| `08` | `AxiomaticCircuits.m101_div_neg` | Supporting Lemma | `0` axioms (`PASS`) |
| `09` | `AxiomaticCircuits.m101_add_div` | Supporting Lemma | `0` axioms (`PASS`) |
| `10` | `AxiomaticCircuits.m101_sub_div` | Supporting Lemma | `0` axioms (`PASS`) |
| `11` | `AxiomaticCircuits.m101_inv_mul_distrib` | Supporting Lemma | `0` axioms (`PASS`) |
| `12` | `AxiomaticCircuits.m101_div_mul_div_comm` | Supporting Lemma | `0` axioms (`PASS`) |
| `13` | `AxiomaticCircuits.m101_div_div_eq_mul_div` | Supporting Lemma | `0` axioms (`PASS`) |
| `14` | `AxiomaticCircuits.m101_div_cancel_factor` | Supporting Lemma | `0` axioms (`PASS`) |
| `15` | `AxiomaticCircuits.m101_cnormSq_pos_of_ne_zero` | Supporting Lemma | `0` axioms (`PASS`) |
| `16` | `AxiomaticCircuits.m101_cmul_comm` | Supporting Lemma | `0` axioms (`PASS`) |
| `17` | `AxiomaticCircuits.m101_cmul_assoc` | Supporting Lemma | `0` axioms (`PASS`) |
| `18` | `AxiomaticCircuits.m101_cmul_cadd` | Supporting Lemma | `0` axioms (`PASS`) |
| `19` | `AxiomaticCircuits.m101_cmul_cinv_cancel` | Supporting Lemma | `0` axioms (`PASS`) |
| `20` | `AxiomaticCircuits.m101_cdiv_cancel_factor` | Supporting Lemma | `0` axioms (`PASS`) |
| `21` | `AxiomaticCircuits.m101_zCapacitor_quadrature` | Supporting Lemma | `0` axioms (`PASS`) |
| `22` | `AxiomaticCircuits.m101_nullator_zero_power` | Supporting Lemma | `0` axioms (`PASS`) |
| `23` | `AxiomaticCircuits.invented_m101_unpaired_nullator_or_norator_ill_posed_dof_nogo` | Main Theorem | `0` axioms (`PASS`) |
| `24` | `AxiomaticCircuits.m101_finite_gain_opamp_feedback_convergence` | Supporting Lemma | `0` axioms (`PASS`) |
| `25` | `AxiomaticCircuits.invented_m101_nullor_ideal_opamp_and_ccii_current_conveyor_topological_equivalence` | Main Theorem | `0` axioms (`PASS`) |
| `26` | `AxiomaticCircuits.m101_norator_supernode_kcl_cancellation` | Supporting Lemma | `0` axioms (`PASS`) |
| `27` | `AxiomaticCircuits.m101_cramer2_existence_and_uniqueness` | Supporting Lemma | `0` axioms (`PASS`) |
| `28` | `AxiomaticCircuits.invented_m101_davies_mayeda_two_tree_topological_unique_solvability_theorem` | Main Theorem | `0` axioms (`PASS`) |
| `29` | `AxiomaticCircuits.invented_m101_antoniou_generalized_immittance_converter_inductorless_inductor_synthesis` | Main Theorem | `0` axioms (`PASS`) |
| `30` | `AxiomaticCircuits.invented_m101_bruton_fdnr_supercapacitor_eliminating_floating_inductors_in_ladders` | Main Theorem | `0` axioms (`PASS`) |
| `31` | `AxiomaticCircuits.m101_bruton_twostage_ladder_transfer_invariance` | Supporting Lemma | `0` axioms (`PASS`) |
| `32` | `AxiomaticCircuits.invented_m101_riordan_two_nullor_lossless_nonreciprocal_gyrator_synthesis` | Main Theorem | `0` axioms (`PASS`) |
| `33` | `AxiomaticCircuits.invented_m101_magnet_free_three_port_nullor_circulator_unidirectional_routing` | Main Theorem | `0` axioms (`PASS`) |
| `34` | `AxiomaticCircuits.invented_m101_nullor_vnic_and_inic_negative_impedance_converter_synthesis` | Main Theorem | `0` axioms (`PASS`) |
| `35` | `AxiomaticCircuits.invented_m101_floating_inductor_dual_gic_kcl_symmetry_preservation` | Main Theorem | `0` axioms (`PASS`) |
| `36` | `AxiomaticCircuits.m101_darlington_nullor_series_pass_current_sink` | Supporting Lemma | `0` axioms (`PASS`) |
| `37` | `AxiomaticCircuits.invented_m101_nullor_darlington_and_howland_precision_current_pump_topology` | Main Theorem | `0` axioms (`PASS`) |
| `38` | `AxiomaticCircuits.m101_tellegen_nullor_graph_orthogonality` | Supporting Lemma | `0` axioms (`PASS`) |
| `39` | `AxiomaticCircuits.invented_m101_active_nullor_power_supply_first_law_accounting` | Main Theorem | `0` axioms (`PASS`) |
| `40` | `AxiomaticCircuits.invented_m101_concrete_antoniou_1henry_cmos_inductor_and_fdnr_rational_witness` | Main Theorem | `0` axioms (`PASS`) |
