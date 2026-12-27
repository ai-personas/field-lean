# `FieldLean.Physics.NonEquilibriumManleyRoweCooling`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Physics/NonEquilibriumManleyRoweCooling.lean`](../../../FieldLean/Physics/NonEquilibriumManleyRoweCooling.lean)
- **Verified Metrics:** `5,125` lines · `21` public theorems · `79` private theorems · `39` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Companion Artifacts:** [Conference Manuscript](../../../papers/latex/physics_lumped_photovoltaic_electrothermal_and_deionization_networks.tex) · [Pytest Oracle](../../../verification/simulator/checks/check_non_equilibrium_manley_rowe_cooling.py) · [SPICE Pack 73](../../../verification/spice/netlists/pack_73_non_equilibrium_electrothermal_cooling)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

MODULE 184: LUMPED MULTI-MODE ELECTROTHERMAL NETWORK INEQUALITIES, TRANSIENT CROSSOVERS, COCHAIN BRAESS CONDUCTANCE SHIFTS & THREE-WAVE MANLEY–ROWE BALANCES Project: FieldLean (`ai-personas/field-lean`)

## Public Zero-Axiom Theorems (`21`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L126`](../../../FieldLean/Physics/NonEquilibriumManleyRoweCooling.lean#L126) | `mre_overdamped_fourier_bath_floor_nogo` | **Theorem 184.1 (`mre_overdamped_fourier_bath_floor_nogo`)**: For a 1st-order passive Fourier thermal body with heat capacity `0 < C_th`, thermal conductance… |
| [`L185`](../../../FieldLean/Physics/NonEquilibriumManleyRoweCooling.lean#L185) | `mre_zero_work_symplectic_ballistic_sub_bath_cooling` | **Theorem 184.2 (`mre_zero_work_symplectic_ballistic_sub_bath_cooling`)**: Coupling a hot thermal body `T_i = T_bath + dT0` (`0 < T_bath`, `0 < dT0`… |
| [`L753`](../../../FieldLean/Physics/NonEquilibriumManleyRoweCooling.lean#L753) | `mre_single_mode_fourier_monotone_no_crossing_nogo` | **Theorem 184.3 (`mre_single_mode_fourier_monotone_no_crossing_nogo`)**: **Single-Mode Scalar Fourier Monotone No-Crossing No-Go Theorem**: For any 1-node… |
| [`L796`](../../../FieldLean/Physics/NonEquilibriumManleyRoweCooling.lean#L796) | `mre_passive_two_mode_mpemba_preheating_crossover` | **Theorem 184.4 (`mre_passive_two_mode_mpemba_preheating_crossover`)**: **Constructive Passive 2-Mode Mpemba Eigenmode-Annihilation Super-Cooling Crossover**… |
| [`L1167`](../../../FieldLean/Physics/NonEquilibriumManleyRoweCooling.lean#L1167) | `mre_overdamped_thermal_zeno_sink_conductance_paradox` | **Theorem 184.5 (`mre_overdamped_thermal_zeno_sink_conductance_paradox`)**: Constructive zero-axiom proof of the Overdamped Thermal Zeno Sink-Conductance… |
| [`L1277`](../../../FieldLean/Physics/NonEquilibriumManleyRoweCooling.lean#L1277) | `mre_nonhermitian_exceptional_point_ep2_coalescence_maximum` | **Theorem 184.6 (`mre_nonhermitian_exceptional_point_ep2_coalescence_maximum`)**: Constructive zero-axiom proof of Non-Hermitian Exceptional Point (`EP2`… |
| [`L1482`](../../../FieldLean/Physics/NonEquilibriumManleyRoweCooling.lean#L1482) | `mre_parallel_fourier_conductance_monotonicity_nogo` | **Theorem 184.7 (`mre_parallel_fourier_conductance_monotonicity_nogo`)**: **Classical 2-Terminal Parallel & Series Fourier Conductance Monotonicity No-Go**… |
| [`L2213`](../../../FieldLean/Physics/NonEquilibriumManleyRoweCooling.lean#L2213) | `mre_cochain_pullback_thermal_braess_paradox_link_cutting_boost` | **Theorem 184.8 (`mre_cochain_pullback_thermal_braess_paradox_link_cutting_boost`)**… |
| [`L2356`](../../../FieldLean/Physics/NonEquilibriumManleyRoweCooling.lean#L2356) | `mre_static_conductance_ac_joule_interior_heating_nogo` | **Theorem 184.9 (`mre_static_conductance_ac_joule_interior_heating_nogo`)**: **Static-Conductance Zero-DC AC Joule Interior Heating No-Go**: An interior node… |
| [`L2784`](../../../FieldLean/Physics/NonEquilibriumManleyRoweCooling.lean#L2784) | `mre_gf5_zero_dc_kapitza_berry_phase_interior_subambient_cooling` | **Theorem 184.10 (`mre_gf5_zero_dc_kapitza_berry_phase_interior_subambient_cooling`)**… |
| [`L3260`](../../../FieldLean/Physics/NonEquilibriumManleyRoweCooling.lean#L3260) | `mre_kapitza_berry_second_law_carnot_work_bound` | **Theorem 184.10b (`mre_kapitza_berry_second_law_carnot_work_bound`)**… |
| [`L3353`](../../../FieldLean/Physics/NonEquilibriumManleyRoweCooling.lean#L3353) | `mre_kapitza_berry_joule_derived_carnot_work_bound` | **Theorem 184.10c (`mre_kapitza_berry_joule_derived_carnot_work_bound`)**… |
| [`L3393`](../../../FieldLean/Physics/NonEquilibriumManleyRoweCooling.lean#L3393) | `mre_general_two_reservoir_zero_work_clausius_nogo` | **Theorem 184.11a (`mre_general_two_reservoir_zero_work_clausius_nogo`)**: **General Two-Reservoir Zero-Work Clausius No-Go Theorem (Arbitrary `Q_cool`)**… |
| [`L3446`](../../../FieldLean/Physics/NonEquilibriumManleyRoweCooling.lean#L3446) | `mre_two_reservoir_zero_work_sealed_room_cooling_nogo` | **Theorem 184.11 (`mre_two_reservoir_zero_work_sealed_room_cooling_nogo`)**… |
| [`L3512`](../../../FieldLean/Physics/NonEquilibriumManleyRoweCooling.lean#L3512) | `mre_zero_electricity_manley_rowe_three_wave_sealed_subambient_cooler` | **Theorem 184.12 (`mre_zero_electricity_manley_rowe_three_wave_sealed_subambient_cooler`)**… |
| [`L3759`](../../../FieldLean/Physics/NonEquilibriumManleyRoweCooling.lean#L3759) | `mre_arbitrary_n_cell_emergent_cooler_boucherot_fault_firewall` | **Theorem 184.13 (`mre_arbitrary_n_cell_emergent_cooler_boucherot_fault_firewall`)**: Arbitrary-`N`-Port Boucherot Gyrator Short-Circuit Isolation over… |
| [`L3861`](../../../FieldLean/Physics/NonEquilibriumManleyRoweCooling.lean#L3861) | `mre_emergent_impossible_cooling_six_paradox_master_synthesis` | **Theorem 184.14 (`mre_emergent_impossible_cooling_six_paradox_master_synthesis`)**: Unified zero-axiom rational synthesis over `[OrderedField F]` proving all… |
| [`L4087`](../../../FieldLean/Physics/NonEquilibriumManleyRoweCooling.lean#L4087) | `midpointStep_satisfies_ode_and_energy_balance` | Exact midpoint-step ODE residual & discrete energy balance for a coupled `(T, j)` state. |
| [`L4200`](../../../FieldLean/Physics/NonEquilibriumManleyRoweCooling.lean#L4200) | `mre_lossy_two_step_derived_sub_bath_cooling` | **Derived Lossy Two-Step Sub-Bath Cooling Trajectory** (exact 2-step midpoint evolution): Starting from `(T0, j0) = (T_bath + dT0, 0)` with `dT0 > 0` and… |
| [`L4500`](../../../FieldLean/Physics/NonEquilibriumManleyRoweCooling.lean#L4500) | `mre_damped_electrothermal_cayley_step_lyapunov_and_overshoot` | **Bottom-Up Autonomous Damped 2-DOF Electrocaloric-Inductive Cayley Dynamics**: For the coupled 2-DOF circuit state `(dT, i_L)` (`dT = T - T_bath`) with… |
| [`L4895`](../../../FieldLean/Physics/NonEquilibriumManleyRoweCooling.lean#L4895) | `mre_physical_conductance_laplacian_mpemba_preheat_derivation` | **Conductance-Derived 2-Cell Thermal Laplacian Mpemba Synthesis**: Starting from a physical symmetric 2-node thermal RC network (`C_th > 0`, bath conductance… |
