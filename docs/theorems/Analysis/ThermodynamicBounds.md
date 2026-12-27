# `FieldLean.Analysis.ThermodynamicBounds`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Analysis/ThermodynamicBounds.lean`](../../../FieldLean/Analysis/ThermodynamicBounds.lean)
- **Verified Metrics:** `2,090` lines · `22` public theorems · `26` private theorems · `11` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Companion Artifacts:** [Conference Manuscript (Analysis)](../../../papers/latex/analysis_constructive_real_analysis_and_nonlinear_mna_ode.tex) · [Conference Manuscript (Physics Networks)](../../../papers/latex/physics_lumped_photovoltaic_electrothermal_and_deionization_networks.tex)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

Bottom-Up Constructive Derivations of Four Physical Laws (Issue #4 Fix) Constructively derives from microscopic, combinatorial, and graph-theoretic foundations—with ZERO smuggled physical-law hypotheses (`h_landauer`, `h_second_law`, `h_carnot_step`, `h_foster`) and ZERO axioms (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`):

## Public Zero-Axiom Theorems (`22`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L170`](../../../FieldLean/Analysis/ThermodynamicBounds.lean#L170) | `landauer_1bit_microstate_doubling` | **Bottom-Up 1-Bit Microscopic Phase-Space Doubling (Zero Axioms)**: Any injective (Liouville-reversible) microscopic evolution… |
| [`L242`](../../../FieldLean/Analysis/ThermodynamicBounds.lean#L242) | `landauer_no_reversible_1bit_reset_same_bath` | **No-Go Corollary**: No reversible 1-bit reset to `false` exists without expanding a non-empty thermal bath (`M_out = M > 0`). |
| [`L370`](../../../FieldLean/Analysis/ThermodynamicBounds.lean#L370) | `landauer_kbit_microstate_expansion` | **Exact `k`-Bit Microscopic Phase-Space Expansion (Zero Axioms)**: Any injective evolution `step : Fin (2^k) × Fin M → Fin (2^k) × Fin M_out` resetting all… |
| [`L397`](../../../FieldLean/Analysis/ThermodynamicBounds.lean#L397) | `brillD_natCast_le_of_le` | Zero-axiom constructive proof that `a ≤ b → (brillD_natCast a : F) ≤ brillD_natCast b`. |
| [`L426`](../../../FieldLean/Analysis/ThermodynamicBounds.lean#L426) | `bottom_up_landauer_szilard_erasure_ledger` | **Bottom-Up Constructive Landauer–Szilard Ledger (ZERO `h_landauer` hypothesis!)**: Given an injective `n`-bit reset… |
| [`L477`](../../../FieldLean/Analysis/ThermodynamicBounds.lean#L477) | `bottom_up_single_bath_clausius_perpetual_motion_nogo` | **Bottom-Up Constructive Single-Bath Perpetual-Motion No-Go (ZERO `h_second_law` hypothesis!)**: Starting ONLY from an arbitrary `CircuitGraph V E`, passive… |
| [`L531`](../../../FieldLean/Analysis/ThermodynamicBounds.lean#L531) | `derive_stepwise_carnot_from_irreversibility` | **Single-Cycle Microscopic Carnot Derivation (ZERO `h_carnot_step` hypothesis!)**: From non-negative tunneling/radiative irreversibility… |
| [`L584`](../../../FieldLean/Analysis/ThermodynamicBounds.lean#L584) | `bottom_up_multi_cycle_rectenna_carnot_trajectory` | **Bottom-Up Constructive Multi-Cycle Waste-Heat Rectenna Trajectory (ZERO `h_carnot_step`!)**: Replaces the smuggled `h_carnot_step` hypothesis of… |
| [`L624`](../../../FieldLean/Analysis/ThermodynamicBounds.lean#L624) | `finSum_dipole_zero` | Exact `finSum` of an indicator that equals `a` at `s`, `-a` at `d` (`s ≠ d`), and `0` elsewhere. |
| [`L708`](../../../FieldLean/Analysis/ThermodynamicBounds.lean#L708) | `bottom_up_foster_complete_graph_kcl` | **Bottom-Up Foster Trace Derivation on Arbitrary Complete Graph `K_{N+2}` (ZERO `h_foster`!)**: For ANY `N : Nat`, conductance `G_0 > 0`, dipole voltage… |
| [`L812`](../../../FieldLean/Analysis/ThermodynamicBounds.lean#L812) | `bottom_up_foster_cycle_graph_kcl` | **Bottom-Up Foster Trace Derivation on Arbitrary Cycle Graph `C_{N+2}` (ZERO `h_foster`!)**: Constructs the explicit `CircuitGraph (N + 2) (N + 2)` cycle… |
| [`L976`](../../../FieldLean/Analysis/ThermodynamicBounds.lean#L976) | `bottom_up_four_laws_landauer_clausius_carnot_foster_zero_smuggling_synthesis` | **Capstone Theorem (`bottom_up_four_laws_landauer_clausius_carnot_foster_zero_smuggling_synthesis`)**: Simultaneously derives all four physical laws strictly… |
| [`L1039`](../../../FieldLean/Analysis/ThermodynamicBounds.lean#L1039) | `bottom_up_cdi_convex_mixing_separation_work` | **Bottom-Up Derivation 5 (`bottom_up_cdi_convex_mixing_separation_work`)**: Derives positive minimum desalination / unmixing work from strict convexity of… |
| [`L1111`](../../../FieldLean/Analysis/ThermodynamicBounds.lean#L1111) | `bottom_up_rsw_two_bath_fourier_entropy_production` | **Bottom-Up Derivation 6 (`bottom_up_rsw_two_bath_fourier_entropy_production`)**: Derives non-negative radiative/conductive two-reservoir entropy production… |
| [`L1175`](../../../FieldLean/Analysis/ThermodynamicBounds.lean#L1175) | `bottom_up_mre_parametric_manley_rowe_from_quantum_action` | **Bottom-Up Derivation 7 (`bottom_up_mre_parametric_manley_rowe_from_quantum_action`)**: Derives the three-wave parametric Manley–Rowe photon-flux… |
| [`L1217`](../../../FieldLean/Analysis/ThermodynamicBounds.lean#L1217) | `bottom_up_seven_laws_grand_synthesis` | **Grand 7-Law Synthesis (`bottom_up_seven_laws_grand_synthesis`)**: Simultaneously couples ALL 7 bottom-up derivations in `FieldLean.BottomUpDerivations` with… |
| [`L1325`](../../../FieldLean/Analysis/ThermodynamicBounds.lean#L1325) | `bottom_up_real_rcsj_josephson_step_conservation` | **Bottom-Up Real RCSJ Josephson Step Conservation** on `CauchyReal`: In a single step of an RCSJ Josephson junction with shunt capacitance `I_cap`, shunt… |
| [`L1369`](../../../FieldLean/Analysis/ThermodynamicBounds.lean#L1369) | `bud_realOne_le_realTwo` | `1 ≤ᵣ 2`. |
| [`L1520`](../../../FieldLean/Analysis/ThermodynamicBounds.lean#L1520) | `bottom_up_gibbs_kl_divergence_nonneg_and_landauer_ln2` | **Constructive Gibbs–Shannon KL-Divergence Non-Negativity & Landauer `ln 2` Bit-Erasure Bound**. For finite positive probability distributions… |
| [`L1628`](../../../FieldLean/Analysis/ThermodynamicBounds.lean#L1628) | `bottom_up_ideal_solution_logarithmic_mixing_entropy_pos` | **Constructive Logarithmic Ideal-Solution Mixing Entropy** over `CauchyReal`. For any binary mole fraction `x ∈ (0, 1)` with… |
| [`L1725`](../../../FieldLean/Analysis/ThermodynamicBounds.lean#L1725) | `bottom_up_clausius_cyclic_carnot_efficiency_limit` | **Bottom-Up Cyclic Entropy-Production Derivation of the Carnot Efficiency Limit** over any `[OrderedField F]`. For a cyclic working fluid returning to its… |
| [`L1889`](../../../FieldLean/Analysis/ThermodynamicBounds.lean#L1889) | `bottom_up_doubly_stochastic_gibbs_entropy_nondecrease_and_carnot` | **Microscopic Doubly-Stochastic Derivation of Non-Negative Gibbs Entropy Production & Carnot Efficiency Limit** over `CauchyReal`. For any finite microstate… |
