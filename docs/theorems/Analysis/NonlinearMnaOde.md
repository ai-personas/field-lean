# `FieldLean.Analysis.NonlinearMnaOde`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Analysis/NonlinearMnaOde.lean`](../../../FieldLean/Analysis/NonlinearMnaOde.lean)
- **Verified Metrics:** `6,341` lines · `54` public theorems · `65` private theorems · `101` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Companion Artifacts:** [Conference Manuscript](../../../papers/latex/analysis_constructive_real_analysis_and_nonlinear_mna_ode.tex)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

Constructive Multi-Node MNA Continuum ODE & Itoh-Abe Discrete-Gradient Convergence Closes Frontier Gap 3 in zero-axiom stock Lean 4.15.0 (`Init`-only, `0` `simp`, `0` `funext`): 1. Multi-node `CauchyReal` incidence calculus, exact Tellegen coboundary-divergence duality (`mnaReal_tellegen_adjoint`, `mnaReal_tellegen_orthog`), and skew-symmetric multi-port

## Public Zero-Axiom Theorems (`54`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L311`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L311) | `cmoFinSum_congr` | — |
| [`L321`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L321) | `cmoFinSum_zero` | — |
| [`L328`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L328) | `cmoFinSum_add` | — |
| [`L351`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L351) | `cmoFinSum_scale` | — |
| [`L362`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L362) | `cmoFinSum_neg` | — |
| [`L373`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L373) | `cmoFinSum_sub` | — |
| [`L381`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L381) | `cmoFinSum_const` | — |
| [`L398`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L398) | `cmoFinSum_nonneg` | — |
| [`L409`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L409) | `cmoFinSum_le` | — |
| [`L419`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L419) | `cmoFinSum_swap` | — |
| [`L433`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L433) | `cmoFinSum_single_le` | — |
| [`L531`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L531) | `mnaReal_tellegen_adjoint` | Exact `CauchyReal` coboundary-divergence adjointness `<B^T v, j>_E ≈ᵣ <v, B j>_V`. |
| [`L576`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L576) | `mnaReal_tellegen_orthog` | Multi-node `CauchyReal` Tellegen power orthogonality under KCL (`B j ≈ᵣ 0 ⟹ <B^T v, j>_E ≈ᵣ 0`). |
| [`L596`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L596) | `mnaReal_skew_gyrator_quadForm_zero` | Multi-port skew-symmetric gyrator quadratic power neutrality (`<x, J x>_V ≈ᵣ 0`). |
| [`L652`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L652) | `hasUniformDeriv_nonpos_antitone` | General constructive antitone theorem: any function `G` on `[a, b]` with nonpositive uniform derivative `G'(t) ≤ᵣ 0` satisfies `G(b) ≤ᵣ G(a)` without… |
| [`L876`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L876) | `mnaPassiveCurrent_monotone_dissipation` | Monotone dissipation lower bound for `mnaPassiveCurrent`: skew-symmetric gyrator power cancels identically, monotone nonlinear branches dissipate via Tellegen… |
| [`L1009`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L1009) | `continuumMna_lyapunov_deriv_nonpos` | Instantaneous nonpositivity of the capacitive Lyapunov energy derivative along any pair of continuum MNA trajectories driven by a common source `src`. |
| [`L1126`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L1126) | `continuumMna_contraction_and_ivp_unique` | **Flagship Gap 3A (Continuum MNA Lyapunov Contraction & Constructive IVP Uniqueness)**: For any two solutions `v, w` of `IsContinuumMnaSolutionOn` driven by… |
| [`L1265`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L1265) | `itohAbe_midpoint_step_energy_balance` | **Flagship Gap 3B (Unconditional Itoh-Abe / Implicit-Midpoint Step Energy Balance)**: Every implicit-midpoint step `IsItohAbeMidpointStep` satisfies the exact… |
| [`L1559`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L1559) | `itohAbe_midpoint_converges_to_continuumMna` | **Flagship Gap 3C (Global `O(h^2)` Midpoint Convergence without Gronwall Blowup)**: Under `IsItohAbeConvergenceRun` with coercive nodal shunt floor… |
| [`L1948`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L1948) | `twoNodeSkewMat_isSkew` | — |
| [`L1994`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L1994) | `twoNodeExpGyrator_isContinuumMnaSolution` | Concrete witness theorem: transcendental `realExp` state trajectory solves the 2-node gyrator-coupled continuum MNA ODE on `[realZero, realOne]`. |
| [`L2099`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L2099) | `twoNodeEquilibrium_isItohAbeMidpointStep` | Concrete witness theorem for `IsItohAbeMidpointStep` on `twoNodeExpGyratorNet`. |
| [`L2125`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L2125) | `twoNodeZero_isItohAbeConvergenceRun` | Concrete multi-step witness theorem for `IsItohAbeConvergenceRun` on `twoNodeExpGyratorNet`. |
| [`L2275`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L2275) | `isContinuumMnaSolutionAutoOn_to_bounded` | Automatic compact-interval lifting from `IsContinuumMnaSolutionAutoOn` to `IsContinuumMnaSolutionOn` via Bishop–Bridges Proposition 5.4… |
| [`L2302`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L2302) | `continuumMna_contraction_and_ivp_unique_auto` | **Bound-Free Continuum MNA Contraction & IVP Uniqueness (`continuumMna_contraction_and_ivp_unique_auto`)**: Eliminates manual state and derivative `Nat`… |
| [`L2326`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L2326) | `itohAbe_midpoint_step_unique` | **Unconditional Implicit-Midpoint Step Uniqueness (`itohAbe_midpoint_step_unique`)**: For ANY non-negative step size `h ≥ᵣ 0` (with zero small-`h` or… |
| [`L2868`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L2868) | `solveItohAbeMidpointStep_picard_spec` | **Constructive Existence & Uniqueness Specification for `solveItohAbeMidpointStep_picard`**: Proves that `solveItohAbeMidpointStep_picard` produces a genuine… |
| [`L3003`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L3003) | `twoNodeExpGyratorNet_isPassiveCurrentLInfLipschitz` | Concrete witness: `twoNodeExpGyratorNet` satisfies `IsPassiveCurrentLInfLipschitz` with Lipschitz constant `cmoFour` (`4`). |
| [`L3108`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L3108) | `nonlinearCapTotalEnergy_congr` | — |
| [`L3114`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L3114) | `nonlinearCapTotalEnergy_nonneg` | — |
| [`L3119`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L3119) | `nonlinearCapTotalEnergy_zero` | — |
| [`L3129`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L3129) | `nonlinearCap_discreteGrad_symm_congr` | Time-reversal symmetry and Setoid congruence of the Itoh–Abe secant discrete gradient. |
| [`L3154`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L3154) | `trueItohAbe_nonlinearCap_step_energy_balance` | **True Non-Quadratic Itoh–Abe Discrete-Gradient Energy Balance & Passivity**: Establishes exact discrete energy conservation/dissipation… |
| [`L3317`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L3317) | `quarticVaractor_nonzero_dissipative_step` | Non-zero autonomous dissipating step witness on `quarticVaractorNet`: from `qPrev = (2, 1)` to `qNext = (1, 1)` across `h = 1/36` (`invSucc 35`) at secant… |
| [`L3376`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L3376) | `quarticVaractor_midpoint_violates_secant_energy` | — |
| [`L3406`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L3406) | `cmoDot_sq_le_mul_dot` | **Division-Free Finite Cauchy–Schwarz (`cmoDot_sq_le_mul_dot`)**: `<x, y>_n^2 ≤ᵣ <x, x>_n · <y, y>_n` proved constructively via Lagrange's double-sum identity… |
| [`L3635`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L3635) | `itohAbe_midpoint_converges_unconditional_zero_leak` | **Unconditional Zero-Leakage (`g_min = 0`) Global `O(h^2)` Midpoint Convergence**: Requires ONLY `RealPos net.capLower` (zero ground-shunt coercivity: valid… |
| [`L4005`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L4005) | `itohAbe_midpoint_converges_of_graphCoercive` | **Graph-Poincaré Linear-in-`T` Global `O(h^2)` Midpoint Convergence**: Recovers the linear-in-`T` global bound `(T * cPoincare⁻¹ * V * mTruncSq) * h^4` on… |
| [`L4334`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L4334) | `twoNodeFloatingInteriorNet_hasGraphPoincareCoercivity` | Witness: `twoNodeFloatingInteriorNet` satisfies `HasGraphPoincareCoercivity` with Poincaré constant `1/4` (`realInvPos cmoFour cmoFourPos`), while admitting… |
| [`L4695`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L4695) | `cmo_c2_midpoint_avg_error_ftc` | **Constructive `C^2` Peano-Kernel / FTC Midpoint State-Average Error Bound**: For any `C^2` function on `[t0, t1]` (`HasUniformDeriv f f1`… |
| [`L4890`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L4890) | `cmo_c3_midpoint_deriv_error_ftc` | **Constructive `C^3` Peano-Kernel / FTC Midpoint Derivative Error Bound**: For any `C^3` function on `[t0, t1]` (`f, f1, f2, f3`) with `\|f3(t)\| ≤ᵣ B3` and… |
| [`L5202`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L5202) | `cmo_c3_compact_bounds` | Automatic compact-interval bound extraction for `net.cap`, `v^{(2)}`, and `v^{(3)}` from `IsContinuumMnaC3SolutionOn` via Bishop–Bridges Proposition 5.4. |
| [`L5237`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L5237) | `continuumMna_c3_induces_zeroLeakRun_of_bounds` | **Explicit-Bound `C^3 ⟹ IsItohAbeZeroLeakConvergenceRun` Consistency Synthesis**: Produces `IsItohAbeZeroLeakConvergenceRun` with exact truncation amplitude… |
| [`L5490`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L5490) | `continuumMna_c3_induces_zeroLeakRun` | **Bound-Free `C^3 ⟹ IsItohAbeZeroLeakConvergenceRun` Synthesis**: Automatically extracts compact-interval derivative bounds via `cmo_c3_compact_bounds`. |
| [`L5522`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L5522) | `continuumMna_c3_induces_convergenceRun` | **Bound-Free `C^3 ⟹ IsItohAbeConvergenceRun` Synthesis**: Combines `continuumMna_c3_induces_zeroLeakRun` with per-node shunt coercivity `gMin ≤ᵣ nodalLeak`. |
| [`L5564`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L5564) | `itohAbe_midpoint_converges_unconditional_of_c3` | **End-to-End Unconditional Zero-Leakage (`g_min = 0`) Global `O(h^2)` Convergence from `C^3`**: Proves global `O(h^4)` squared energy and `l^2` convergence… |
| [`L5598`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L5598) | `itohAbe_midpoint_converges_of_c3_continuumMna` | **End-to-End Damped Linear-in-`T` Global `O(h^2)` Convergence from `C^3`**: Proves global `O(h^4)` squared energy and `l^2` convergence directly from… |
| [`L5653`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L5653) | `cubicResistorLaw_monotone` | — |
| [`L5769`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L5769) | `twoNodeCubicExpGyrator_isContinuumMnaSolutionAuto` | — |
| [`L5833`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L5833) | `twoNodeAutonomousSpiralNet_isLipschitz` | — |
| [`L5993`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L5993) | `twoNodeAutonomousSpiral_isC3Solution` | — |
| [`L6213`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L6213) | `twoNodeSpiralStep_isMidpointStep` | — |
| [`L6284`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L6284) | `twoNodeAutonomousSpiral_converges_order2` | **Non-Trivial Multi-Step Autonomous Damped-Spiral `O(h^2)` Convergence Witness**: For ANY step count `N : Nat` and ANY positive step size `h` with… |
