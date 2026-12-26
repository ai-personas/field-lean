# `FieldLean.Analysis.ThermodynamicBounds`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Analysis/ThermodynamicBounds.lean`](../../../FieldLean/Analysis/ThermodynamicBounds.lean)
- **Verified Metrics:** `2,363` lines · `24` public theorems · `56` private theorems · `11` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Companion Artifacts:** [Conference Manuscript](../../../papers/latex/analysis_constructive_real_analysis_and_nonlinear_mna_ode.tex)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

Bottom-Up Constructive Derivations of Four Physical Laws (Issue #4 Fix) Constructively derives from microscopic, combinatorial, and graph-theoretic foundations—with ZERO smuggled physical-law hypotheses (`h_landauer`, `h_second_law`, `h_carnot_step`, `h_foster`) and ZERO axioms (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`):

## Public Zero-Axiom Theorems (`24`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L185`](../../../FieldLean/Analysis/ThermodynamicBounds.lean#L185) | `fin_inj_card_le` | **Constructive Finite Pigeonhole / Injection Cardinality Lemma (`Init`-Only, Zero Axioms)**: If there exists an injective map `f : Fin n → Fin m`, then `n ≤ m`. |
| [`L225`](../../../FieldLean/Analysis/ThermodynamicBounds.lean#L225) | `landauer_1bit_microstate_doubling` | **Bottom-Up 1-Bit Microscopic Phase-Space Doubling (Zero Axioms)**: Any injective (Liouville-reversible) microscopic evolution… |
| [`L297`](../../../FieldLean/Analysis/ThermodynamicBounds.lean#L297) | `landauer_no_reversible_1bit_reset_same_bath` | **No-Go Corollary**: No reversible 1-bit reset to `false` exists without expanding a non-empty thermal bath (`M_out = M > 0`). |
| [`L317`](../../../FieldLean/Analysis/ThermodynamicBounds.lean#L317) | `two_pow_lt_of_lt` | **Strict monotonicity of `2 ^ ·` (`Init`-only)**: if `a < b` then `2^a < 2^b`. |
| [`L448`](../../../FieldLean/Analysis/ThermodynamicBounds.lean#L448) | `landauer_kbit_microstate_expansion` | **Exact `k`-Bit Microscopic Phase-Space Expansion (Zero Axioms)**: Any injective evolution `step : Fin (2^k) × Fin M → Fin (2^k) × Fin M_out` resetting all… |
| [`L475`](../../../FieldLean/Analysis/ThermodynamicBounds.lean#L475) | `m88_natCast_le_of_le` | Zero-axiom constructive proof that `a ≤ b → (m88_natCast a : F) ≤ m88_natCast b`. |
| [`L504`](../../../FieldLean/Analysis/ThermodynamicBounds.lean#L504) | `bottom_up_landauer_szilard_erasure_ledger` | **Bottom-Up Constructive Landauer–Szilard Ledger (ZERO `h_landauer` hypothesis!)**: Given an injective `n`-bit reset… |
| [`L563`](../../../FieldLean/Analysis/ThermodynamicBounds.lean#L563) | `bottom_up_single_bath_clausius_perpetual_motion_nogo` | **Bottom-Up Constructive Single-Bath Perpetual-Motion No-Go (ZERO `h_second_law` hypothesis!)**: Starting ONLY from an arbitrary `CircuitGraph V E`, passive… |
| [`L617`](../../../FieldLean/Analysis/ThermodynamicBounds.lean#L617) | `derive_stepwise_carnot_from_irreversibility` | **Single-Cycle Microscopic Carnot Derivation (ZERO `h_carnot_step` hypothesis!)**: From non-negative tunneling/radiative irreversibility… |
| [`L670`](../../../FieldLean/Analysis/ThermodynamicBounds.lean#L670) | `bottom_up_multi_cycle_rectenna_carnot_trajectory` | **Bottom-Up Constructive Multi-Cycle Waste-Heat Rectenna Trajectory (ZERO `h_carnot_step`!)**: Replaces the smuggled `h_carnot_step` hypothesis of… |
| [`L717`](../../../FieldLean/Analysis/ThermodynamicBounds.lean#L717) | `finSum_dipole_zero` | Exact `finSum` of an indicator that equals `a` at `s`, `-a` at `d` (`s ≠ d`), and `0` elsewhere. |
| [`L801`](../../../FieldLean/Analysis/ThermodynamicBounds.lean#L801) | `bottom_up_foster_complete_graph_kcl` | **Bottom-Up Foster Trace Derivation on Arbitrary Complete Graph `K_{N+2}` (ZERO `h_foster`!)**: For ANY `N : Nat`, conductance `G_0 > 0`, dipole voltage… |
| [`L905`](../../../FieldLean/Analysis/ThermodynamicBounds.lean#L905) | `bottom_up_foster_cycle_graph_kcl` | **Bottom-Up Foster Trace Derivation on Arbitrary Cycle Graph `C_{N+2}` (ZERO `h_foster`!)**: Constructs the explicit `CircuitGraph (N + 2) (N + 2)` cycle… |
| [`L1069`](../../../FieldLean/Analysis/ThermodynamicBounds.lean#L1069) | `bottom_up_four_laws_landauer_clausius_carnot_foster_zero_smuggling_synthesis` | **Capstone Theorem (`bottom_up_four_laws_landauer_clausius_carnot_foster_zero_smuggling_synthesis`)**: Simultaneously derives all four physical laws strictly… |
| [`L1132`](../../../FieldLean/Analysis/ThermodynamicBounds.lean#L1132) | `bottom_up_m178_convex_mixing_separation_work` | **Bottom-Up Derivation 5 (`bottom_up_m178_convex_mixing_separation_work`)**: Derives positive minimum desalination / unmixing work from strict convexity of… |
| [`L1204`](../../../FieldLean/Analysis/ThermodynamicBounds.lean#L1204) | `bottom_up_m183_two_bath_fourier_entropy_production` | **Bottom-Up Derivation 6 (`bottom_up_m183_two_bath_fourier_entropy_production`)**: Derives non-negative radiative/conductive two-reservoir entropy production… |
| [`L1268`](../../../FieldLean/Analysis/ThermodynamicBounds.lean#L1268) | `bottom_up_m184_parametric_manley_rowe_from_quantum_action` | **Bottom-Up Derivation 7 (`bottom_up_m184_parametric_manley_rowe_from_quantum_action`)**: Derives the three-wave parametric Manley–Rowe photon-flux… |
| [`L1310`](../../../FieldLean/Analysis/ThermodynamicBounds.lean#L1310) | `bottom_up_seven_laws_grand_synthesis` | **Grand 7-Law Synthesis (`bottom_up_seven_laws_grand_synthesis`)**: Simultaneously couples ALL 7 bottom-up derivations in `FieldLean.BottomUpDerivations` with… |
| [`L1418`](../../../FieldLean/Analysis/ThermodynamicBounds.lean#L1418) | `bottom_up_real_rcsj_josephson_step_conservation` | **Bottom-Up Real RCSJ Josephson Step Conservation** on `CauchyReal`: In a single step of an RCSJ Josephson junction with shunt capacitance `I_cap`, shunt… |
| [`L1535`](../../../FieldLean/Analysis/ThermodynamicBounds.lean#L1535) | `bud_realOne_le_realTwo` | `1 ≤ᵣ 2`. |
| [`L1786`](../../../FieldLean/Analysis/ThermodynamicBounds.lean#L1786) | `bottom_up_gibbs_kl_divergence_nonneg_and_landauer_ln2` | **Constructive Gibbs–Shannon KL-Divergence Non-Negativity & Landauer `ln 2` Bit-Erasure Bound**. For finite positive probability distributions… |
| [`L1894`](../../../FieldLean/Analysis/ThermodynamicBounds.lean#L1894) | `bottom_up_ideal_solution_logarithmic_mixing_entropy_pos` | **Constructive Logarithmic Ideal-Solution Mixing Entropy** over `CauchyReal`. For any binary mole fraction `x ∈ (0, 1)` with… |
| [`L1991`](../../../FieldLean/Analysis/ThermodynamicBounds.lean#L1991) | `bottom_up_clausius_cyclic_carnot_efficiency_limit` | **Bottom-Up Cyclic Entropy-Production Derivation of the Carnot Efficiency Limit** over any `[OrderedField F]`. For a cyclic working fluid returning to its… |
| [`L2162`](../../../FieldLean/Analysis/ThermodynamicBounds.lean#L2162) | `bottom_up_doubly_stochastic_gibbs_entropy_nondecrease_and_carnot` | **Microscopic Doubly-Stochastic Derivation of Non-Negative Gibbs Entropy Production & Carnot Efficiency Limit** over `CauchyReal`. For any finite microstate… |
