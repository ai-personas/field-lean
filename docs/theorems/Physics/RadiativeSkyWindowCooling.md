# `FieldLean.Physics.RadiativeSkyWindowCooling`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Physics/RadiativeSkyWindowCooling.lean`](../../../FieldLean/Physics/RadiativeSkyWindowCooling.lean)
- **Verified Metrics:** `3,665` lines · `15` public theorems · `43` private theorems · `50` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Companion Artifacts:** [Conference Manuscript](../../../papers/latex/physics_lumped_photovoltaic_electrothermal_and_deionization_networks.tex) · [Pytest Oracle](../../../verification/simulator/checks/check_radiative_sky_window_cooler.py) · [SPICE Pack 72](../../../verification/spice/netlists/pack_72_radiative_sky_window_cooling)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

MODULE 183: ALGEBRAIC LUMPED-NETWORK MODELS OF RADIATIVE SKY-WINDOW HEAT TRANSFER, ELECTROCALORIC CYCLES, GEOMETRIC THERMAL TAPERS & GYRATOR FAULT ISOLATION Project: FieldLean (`ai-personas/field-lean`)

## Public Zero-Axiom Theorems (`15`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L181`](../../../FieldLean/Physics/RadiativeSkyWindowCooling.lean#L181) | `rsw_local_exhaust_ac_urban_heating_nogo` | **Theorem 183.1 (`rsw_local_exhaust_ac_urban_heating_nogo`)**: From the 4-stroke cyclic internal-energy work-heat balance (`U_a → U_b → U_c → U_d → U_a'` with… |
| [`L252`](../../../FieldLean/Physics/RadiativeSkyWindowCooling.lean#L252) | `rsw_passive_subambient_sky_radiator_flux_ceiling_nogo` | **Theorem 183.2 (`rsw_passive_subambient_sky_radiator_flux_ceiling_nogo`)**: For any passive sky radiator extracting `Q_cool = G_th * (T_target - T_emit) ≥ 0`… |
| [`L327`](../../../FieldLean/Physics/RadiativeSkyWindowCooling.lean#L327) | `rsw_unrecovered_rail_electrocaloric_joule_swamping_nogo` | **Theorem 183.3 (`rsw_unrecovered_rail_electrocaloric_joule_swamping_nogo`)**: Across ANY `N`-step discrete midpoint RC charging mesh (`0 → V₀` on rail `V₀`)… |
| [`L687`](../../../FieldLean/Physics/RadiativeSkyWindowCooling.lean#L687) | `rsw_gf5_zero_dc_ehd_uniform_wronskian_shear` | **Theorem 183.4 (`rsw_gf5_zero_dc_ehd_uniform_wronskian_shear`)**: **`GF5` Galois Zero-DC Traveling Wave & Uniform `+8` EHD Tangential Shear Theorem**: Over… |
| [`L810`](../../../FieldLean/Physics/RadiativeSkyWindowCooling.lean#L810) | `rsw_gf5_ehd_boundary_layer_thinning_and_22x_witness` | **Theorem 183.5 (`rsw_gf5_ehd_boundary_layer_thinning_and_22x_witness`)**… |
| [`L1164`](../../../FieldLean/Physics/RadiativeSkyWindowCooling.lean#L1164) | `rsw_discrete_gradient_electrocaloric_first_law_and_cayley_boucherot_cop` | **Theorem 183.6 (`rsw_discrete_gradient_electrocaloric_first_law_and_cayley_boucherot_cop`)**: Constructive zero-axiom verification of: 1. Exact single-step… |
| [`L1391`](../../../FieldLean/Physics/RadiativeSkyWindowCooling.lean#L1391) | `rsw_afe_landau_series_elastance_snap_and_lyapunov_passivity` | **Theorem 183.7 (`rsw_afe_landau_series_elastance_snap_and_lyapunov_passivity`)**… |
| [`L1916`](../../../FieldLean/Physics/RadiativeSkyWindowCooling.lean#L1916) | `rsw_cochain_pullback_solid_state_thermal_graetz_rectifier` | **Theorem 183.8 (`rsw_cochain_pullback_solid_state_thermal_graetz_rectifier`)**… |
| [`L2331`](../../../FieldLean/Physics/RadiativeSkyWindowCooling.lean#L2331) | `rsw_monoidal_n_stage_geometric_tsunami_taper_and_lamina_speedup` | **Theorem 183.9 (`rsw_monoidal_n_stage_geometric_tsunami_taper_and_lamina_speedup`)**… |
| [`L2606`](../../../FieldLean/Physics/RadiativeSkyWindowCooling.lean#L2606) | `rsw_chiral_nonreciprocal_circulator_and_superambient_cosmic_portal` | **Theorem 183.10 (`rsw_chiral_nonreciprocal_circulator_and_superambient_cosmic_portal`)**: 1. **3-Port Chiral Non-Reciprocal Circulator**… |
| [`L2857`](../../../FieldLean/Physics/RadiativeSkyWindowCooling.lean#L2857) | `rsw_cosmic_space_portal_environmental_cooling_master_synthesis` | **Theorem 183.12 (`rsw_cosmic_space_portal_environmental_cooling_master_synthesis`)**: Lumped Parametric Synthesis Witness (`Q_space = 460`, `P_sol = 15`… |
| [`L3085`](../../../FieldLean/Physics/RadiativeSkyWindowCooling.lean#L3085) | `rsw_arbitrary_n_pixel_boucherot_pinhole_zero_hotspot_firewall` | **Theorem 183.11 (`rsw_arbitrary_n_pixel_boucherot_pinhole_zero_hotspot_firewall`)**… |
| [`L3322`](../../../FieldLean/Physics/RadiativeSkyWindowCooling.lean#L3322) | `rsw_subambient_daytime_cooling_iff_solar_below_window_margin` | **Bottom-Up Daytime Sub-Ambient Cooling Criterion & Parasitic Ceiling**: From the microscopic radiative-convective-solar emitter `rsw_DaytimeSkyEmitter`… |
| [`L3459`](../../../FieldLean/Physics/RadiativeSkyWindowCooling.lean#L3459) | `rsw_second_law_active_radiative_heat_pump_minimum_work` | **Bottom-Up Clausius-Carnot Active Heat-Pump Radiative Portal Bound**: From First Law `Q_rad = W_elec + Q_cold` and Second Law… |
| [`L3617`](../../../FieldLean/Physics/RadiativeSkyWindowCooling.lean#L3617) | `rsw_derived_fourier_entropy_production_and_active_carnot_work` | **Derived Fourier/Radiative Entropy Production & Active Carnot Work Bound** (0 axioms): Eliminates raw hypothesis smuggling of `hS_gen : 0 ≤ S_gen` by… |
