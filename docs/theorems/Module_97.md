# Module 97: Electrical Braess & Cohen–Horowitz Topological Paradoxes (Cutting a Wire Drops Voltage Loss & Boosts Target Current!), Wheatstone Bridge Cross-Ratio Nullity, & Kelvin 4-Wire Topological Lead Cancellation

> **Lean 4.15.0 Module Source**: [`lean/modules/Module_97_Braess_Paradox_and_Bridge_Nullity.lean`](../../lean/modules/Module_97_Braess_Paradox_and_Bridge_Nullity.lean) (`L109,912–L111,415` in `axiomatic_circuits.lean`, **1,504 lines**, **40 public + 0 private = 40 machine-verified theorems**, `0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`, `0` custom axioms)
> **Discovery Wave**: Wave 7 · **SPICE Verification**: Pack 10 (1 PASS)
> **Master Index**: [`docs/THEOREM_ENCYCLOPEDIA_INDEX.md`](../THEOREM_ENCYCLOPEDIA_INDEX.md)
> **Release**: `v174` (`2026-12-15`)

## Overview

**Module 97** formalizes Electrical Braess & Cohen–Horowitz Topological Paradoxes (Cutting a Wire Drops Voltage Loss & Boosts Target Current!), Wheatstone Bridge Cross-Ratio Nullity, & Kelvin 4-Wire Topological Lead Cancellation strictly bottom-up in stock Lean 4.15.0 (`Init`-only) over an abstract constructive `[OrderedField F]` without assuming conservation laws, reciprocity, or no-go decrees. All 40 public theorems pass `#print axioms` with zero axioms and zero compiler warnings under `-DwarningAsError=true`.

## Complete Index of Public Zero-Axiom Theorems (40 Public + 0 Private = 40 Total)

| # | Lean 4 Symbol | Kind | Zero-Axiom Audit |
| :---: | :--- | :---: | :---: |
| `01` | `AxiomaticCircuits.m97_add_sub_add_cancel` | Supporting Lemma | `0` axioms (`PASS`) |
| `02` | `AxiomaticCircuits.m97_div_nonneg` | Supporting Lemma | `0` axioms (`PASS`) |
| `03` | `AxiomaticCircuits.m97_div_sub_div` | Supporting Lemma | `0` axioms (`PASS`) |
| `04` | `AxiomaticCircuits.m97_div_lt_div_right` | Supporting Lemma | `0` axioms (`PASS`) |
| `05` | `AxiomaticCircuits.m97_lt_div_iff_mul_lt` | Supporting Lemma | `0` axioms (`PASS`) |
| `06` | `AxiomaticCircuits.m97_div_lt_iff_lt_mul` | Supporting Lemma | `0` axioms (`PASS`) |
| `07` | `AxiomaticCircuits.m97_div_lt_div_of_pos_of_lt_denom` | Supporting Lemma | `0` axioms (`PASS`) |
| `08` | `AxiomaticCircuits.m97_div_le_div_of_nonneg_of_le_denom` | Supporting Lemma | `0` axioms (`PASS`) |
| `09` | `AxiomaticCircuits.m97_wheatstone_det_expansion` | Supporting Lemma | `0` axioms (`PASS`) |
| `10` | `AxiomaticCircuits.m97_wheatstone_det_pos` | Supporting Lemma | `0` axioms (`PASS`) |
| `11` | `AxiomaticCircuits.m97_wheatstone_nodal_kcl_exact` | Supporting Lemma | `0` axioms (`PASS`) |
| `12` | `AxiomaticCircuits.m97_wheatstone_bridge_voltage_and_current_exact` | Supporting Lemma | `0` axioms (`PASS`) |
| `13` | `AxiomaticCircuits.m97_wheatstone_schur_conductance_increment` | Supporting Lemma | `0` axioms (`PASS`) |
| `14` | `AxiomaticCircuits.invented_m97_rayleigh_two_terminal_linear_bridge_monotonicity_baseline` | Main Theorem | `0` axioms (`PASS`) |
| `15` | `AxiomaticCircuits.invented_m97_wheatstone_bridge_exact_cross_product_nullity_iff` | Main Theorem | `0` axioms (`PASS`) |
| `16` | `AxiomaticCircuits.m97_braess_cut_equilibrium_kcl_kvl_exact` | Supporting Lemma | `0` axioms (`PASS`) |
| `17` | `AxiomaticCircuits.m97_braess_bridged_all_five_currents_strictly_pos` | Supporting Lemma | `0` axioms (`PASS`) |
| `18` | `AxiomaticCircuits.m97_braess_bridged_equilibrium_kcl_kvl_exact` | Supporting Lemma | `0` axioms (`PASS`) |
| `19` | `AxiomaticCircuits.m97_braess_bridged_active_clamping_uniqueness` | Supporting Lemma | `0` axioms (`PASS`) |
| `20` | `AxiomaticCircuits.invented_m97_nonlinear_zener_diode_bridge_braess_paradox_cutting_wire_saves_power` | Main Theorem | `0` axioms (`PASS`) |
| `21` | `AxiomaticCircuits.invented_m97_braess_maximum_fractional_voltage_and_power_penalty_bound` | Main Theorem | `0` axioms (`PASS`) |
| `22` | `AxiomaticCircuits.m97_linear_divider_kcl_exact` | Supporting Lemma | `0` axioms (`PASS`) |
| `23` | `AxiomaticCircuits.m97_wheatstone_skew_bridge_target_arm_current_drop` | Supporting Lemma | `0` axioms (`PASS`) |
| `24` | `AxiomaticCircuits.invented_m97_purely_linear_transfer_current_braess_paradox` | Main Theorem | `0` axioms (`PASS`) |
| `25` | `AxiomaticCircuits.m97_kelvin_two_wire_positive_lead_error` | Supporting Lemma | `0` axioms (`PASS`) |
| `26` | `AxiomaticCircuits.m97_kelvin_finite_voltmeter_kvl_balance` | Supporting Lemma | `0` axioms (`PASS`) |
| `27` | `AxiomaticCircuits.invented_m97_kelvin_four_wire_sense_topology_exact_lead_resistance_cancellation` | Main Theorem | `0` axioms (`PASS`) |
| `28` | `AxiomaticCircuits.m97_van_der_pauw_general_reciprocity` | Supporting Lemma | `0` axioms (`PASS`) |
| `29` | `AxiomaticCircuits.m97_van_der_pauw_symmetric_exp_half_collapse` | Supporting Lemma | `0` axioms (`PASS`) |
| `30` | `AxiomaticCircuits.invented_m97_van_der_pauw_symmetric_four_probe_sheet_resistance_topology` | Main Theorem | `0` axioms (`PASS`) |
| `31` | `AxiomaticCircuits.m97_quarter_bridge_nonlinear_compression_error` | Supporting Lemma | `0` axioms (`PASS`) |
| `32` | `AxiomaticCircuits.invented_m97_anderson_loop_current_source_wheatstone_linearization_topology` | Main Theorem | `0` axioms (`PASS`) |
| `33` | `AxiomaticCircuits.m97_blumlein_lattice_nodal_kcl_exact` | Supporting Lemma | `0` axioms (`PASS`) |
| `34` | `AxiomaticCircuits.m97_blumlein_reactive_phasor_unit_magnitude` | Supporting Lemma | `0` axioms (`PASS`) |
| `35` | `AxiomaticCircuits.invented_m97_blumlein_symmetric_lattice_allpass_constant_impedance_topology` | Main Theorem | `0` axioms (`PASS`) |
| `36` | `AxiomaticCircuits.m97_carey_foster_swap_eliminates_ratio_arms_and_wire_length` | Supporting Lemma | `0` axioms (`PASS`) |
| `37` | `AxiomaticCircuits.invented_m97_carey_foster_and_maxwell_wien_ac_dc_topological_bridge_duality` | Main Theorem | `0` axioms (`PASS`) |
| `38` | `AxiomaticCircuits.m97_bridged_t_right_arm_null_current_kcl` | Supporting Lemma | `0` axioms (`PASS`) |
| `39` | `AxiomaticCircuits.invented_m97_bridged_t_attenuator_exact_matched_topology_synthesis` | Main Theorem | `0` axioms (`PASS`) |
| `40` | `AxiomaticCircuits.invented_m97_concrete_braess_paradox_and_wheatstone_rational_witness` | Main Theorem | `0` axioms (`PASS`) |
