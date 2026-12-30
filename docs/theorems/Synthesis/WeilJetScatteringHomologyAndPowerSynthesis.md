# `FieldLean.Synthesis.WeilJetScatteringHomologyAndPowerSynthesis`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Synthesis/WeilJetScatteringHomologyAndPowerSynthesis.lean`](../../../FieldLean/Synthesis/WeilJetScatteringHomologyAndPowerSynthesis.lean)
- **Verified Metrics:** `1,495` lines · `22` public theorems · `0` private theorems · `46` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

Weil 2-Jet Faa di Bruno & Reversion, Chain Homotopy Categories, Effective-Resistance Metric, Redheffer-Foster-Cauer, Clarke-Park, Kurokawa & Manley-Rowe Synthesis Zero-axiom cross-domain synthesis theorems uniting second-order Weil jet composition, Lagrange reversion, Newton-Raphson quadratic step annihilation, stationary Hessian covariance, Wheatstone…

## Public Zero-Axiom Theorems (`22`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L75`](../../../FieldLean/Synthesis/WeilJetScatteringHomologyAndPowerSynthesis.lean#L75) | `uJet2_faa_di_bruno_comp_associative_and_unital` | — |
| [`L118`](../../../FieldLean/Synthesis/WeilJetScatteringHomologyAndPowerSynthesis.lean#L118) | `uJet2_formalComp_ring_homomorphism_in_outer_argument` | — |
| [`L144`](../../../FieldLean/Synthesis/WeilJetScatteringHomologyAndPowerSynthesis.lean#L144) | `uJet2_lagrange_inverse_function_reversion.` | **Second-Order Weil-Jet Lagrange Inverse-Function Series Reversion**: Over any `R : USetoidCommRing S`, given `f = ⟨b, f1, f2⟩` with `f1 · f1Inv ≈ 1`, the… |
| [`L181`](../../../FieldLean/Synthesis/WeilJetScatteringHomologyAndPowerSynthesis.lean#L181) | `uJet2_newton_raphson_annihilates_first_order_error.` | **Weil 2-Jet Newton–Raphson First-Order Error Annihilation & Quadratic Convergence**: Around root `r` (`f0 = 0`) with `f(r + δ·ε) = ⟨0, f1·δ, f2·δ²⟩`… |
| [`L250`](../../../FieldLean/Synthesis/WeilJetScatteringHomologyAndPowerSynthesis.lean#L250) | `uJet2_stationary_point_hessian_diffeomorphism_covariance` | At a first-order stationary point (`f.d1 ≈ 0`), the 2-jet pullback `uJet2FormalComp R f φ` remains stationary and its Hessian transforms tensorially as… |
| [`L278`](../../../FieldLean/Synthesis/WeilJetScatteringHomologyAndPowerSynthesis.lean#L278) | `uJet2_wheatstone_balanced_bridge_second_order_sensitivity` | Symmetric 4-arm push-pull Wheatstone bridge yields `V_diff = ⟨0, V_exc, 0⟩` (exact zero `ε²` distortion), whereas a 2-active-arm half-bridge has nonzero `ε²`… |
| [`L384`](../../../FieldLean/Synthesis/WeilJetScatteringHomologyAndPowerSynthesis.lean#L384) | `ringChainHomotopy_equiv_refl_symm_trans` | `RingChainHomotopic CR` is an equivalence relation (`0`, `-H`, `H1 + H2`) on `RingChainMap CR C D`. |
| [`L450`](../../../FieldLean/Synthesis/WeilJetScatteringHomologyAndPowerSynthesis.lean#L450) | `ringChainHomotopy_whiskering_and_homotopy_category` | Left/right whiskering, `g1 ∘ H_f + H_g ∘ f2` congruence, and `ringChainHomotopyUCat CR` isomorphism law. |
| [`L473`](../../../FieldLean/Synthesis/WeilJetScatteringHomologyAndPowerSynthesis.lean#L473) | `twoTerminalEffectiveResistance_nonneg_and_zero_iff_eq` | Nonnegativity and metric separation (`R_eff(u, v) = 0 ↔ u = v`) of two-terminal effective resistance on any conductance network with symmetric… |
| [`L540`](../../../FieldLean/Synthesis/WeilJetScatteringHomologyAndPowerSynthesis.lean#L540) | `twoTerminalEffectiveResistance_triangle_inequality` | Metric triangle inequality `R_eff(u, w) ≤ R_eff(u, v) + R_eff(v, w)` for two-terminal effective resistance on any nonnegative conductance network with SPD… |
| [`L793`](../../../FieldLean/Synthesis/WeilJetScatteringHomologyAndPowerSynthesis.lean#L793) | `redheffer_reciprocal_cascade_preserves_reciprocity_and_determinant` | Redheffer `2×2` star cascade preserves Lorentz reciprocity and factors wave-transfer determinants. |
| [`L835`](../../../FieldLean/Synthesis/WeilJetScatteringHomologyAndPowerSynthesis.lean#L835) | `redheffer_lossless_orthogonal_scattering_cascade_conservation` | Redheffer `2×2` star cascade of lossless orthogonal 2-ports is strictly lossless and column-orthogonal. |
| [`L897`](../../../FieldLean/Synthesis/WeilJetScatteringHomologyAndPowerSynthesis.lean#L897) | `foster_partial_fraction_reactance_odd_and_positive_slope.` | — |
| [`L1006`](../../../FieldLean/Synthesis/WeilJetScatteringHomologyAndPowerSynthesis.lean#L1006) | `cauer_continued_fraction_ladder_step_preserves_foster_monotonicity.` | — |
| [`L1067`](../../../FieldLean/Synthesis/WeilJetScatteringHomologyAndPowerSynthesis.lean#L1067) | `clarke_power_invariant_bijection_and_parseval_identity` | — |
| [`L1132`](../../../FieldLean/Synthesis/WeilJetScatteringHomologyAndPowerSynthesis.lean#L1132) | `park_synchronous_frame_active_reactive_power_invariance` | — |
| [`L1169`](../../../FieldLean/Synthesis/WeilJetScatteringHomologyAndPowerSynthesis.lean#L1169) | `complexExt_kurokawa_power_wave_reflection_balance` | Kurokawa power-wave reflection-balance identity over `[OrderedField F]`: for `0 < Zs.re`, `Zs + ZL ≠ ComplexExt.zero`, and… |
| [`L1215`](../../../FieldLean/Synthesis/WeilJetScatteringHomologyAndPowerSynthesis.lean#L1215) | `complexExt_conjugate_match_unique_global_power_maximum` | Unique global maximum power transfer at complex conjugate match `ZL = ComplexExt.conj Zs`: for passive load (`0 ≤ ZL.re`) and active source (`0 < Zs.re`… |
| [`L1276`](../../../FieldLean/Synthesis/WeilJetScatteringHomologyAndPowerSynthesis.lean#L1276) | `manley_rowe_upper_sideband_upconverter_unconditional_stability_and_gain` | **Manley–Rowe Upper-Sideband Upconverter Unconditional Stability and Gain**: Sum-frequency mixing (`ω_u = ω_p + ω_s`) with `P_u < 0` forces `P_s > 0` and gain… |
| [`L1334`](../../../FieldLean/Synthesis/WeilJetScatteringHomologyAndPowerSynthesis.lean#L1334) | `manley_rowe_lower_sideband_regenerative_negative_resistance_dichotomy` | **Manley–Rowe Lower-Sideband Regenerative Negative-Resistance Dichotomy**: Difference-frequency mixing (`ω_p = ω_s + ω_i`) with `P_i < 0` forces `P_s < 0` and… |
| [`L1391`](../../../FieldLean/Synthesis/WeilJetScatteringHomologyAndPowerSynthesis.lean#L1391) | `detMat_zero_below_pivot_col0_collapse` | Single-step determinant collapse when column `0` vanishes below the `(0, 0)` pivot. |
| [`L1479`](../../../FieldLean/Synthesis/WeilJetScatteringHomologyAndPowerSynthesis.lean#L1479) | `detMat_triangular_eq_diagonal_product` | Upper-triangular determinant theorem: `detMat n A = diagProdMat n A` in `O(n)` multiplications. |
