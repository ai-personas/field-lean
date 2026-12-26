# `FieldLean.Analysis.NonlinearMnaOde`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Analysis/NonlinearMnaOde.lean`](../../../FieldLean/Analysis/NonlinearMnaOde.lean)
- **Verified Metrics:** `6,457` lines · `54` public theorems · `85` private theorems · `101` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Companion Artifacts:** [Conference Manuscript](../../../papers/latex/analysis_constructive_real_analysis_and_nonlinear_mna_ode.tex)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

Constructive Multi-Node MNA Continuum ODE & Itoh-Abe Discrete-Gradient Convergence Closes Frontier Gap 3 in zero-axiom stock Lean 4.15.0 (`Init`-only, `0` `simp`, `0` `funext`): 1. Multi-node `CauchyReal` incidence calculus, exact Tellegen coboundary-divergence duality (`mnaReal_tellegen_adjoint`, `mnaReal_tellegen_orthog`), and skew-symmetric multi-port

## Public Zero-Axiom Theorems (`54`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L378`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L378) | `cmoFinSum_congr` | — |
| [`L388`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L388) | `cmoFinSum_zero` | — |
| [`L395`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L395) | `cmoFinSum_add` | — |
| [`L418`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L418) | `cmoFinSum_scale` | — |
| [`L429`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L429) | `cmoFinSum_neg` | — |
| [`L440`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L440) | `cmoFinSum_sub` | — |
| [`L448`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L448) | `cmoFinSum_const` | — |
| [`L465`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L465) | `cmoFinSum_nonneg` | — |
| [`L476`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L476) | `cmoFinSum_le` | — |
| [`L486`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L486) | `cmoFinSum_swap` | — |
| [`L500`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L500) | `cmoFinSum_single_le` | — |
| [`L598`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L598) | `mnaReal_tellegen_adjoint` | Exact `CauchyReal` coboundary-divergence adjointness `<B^T v, j>_E ≈ᵣ <v, B j>_V`. |
| [`L643`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L643) | `mnaReal_tellegen_orthog` | Multi-node `CauchyReal` Tellegen power orthogonality under KCL (`B j ≈ᵣ 0 ⟹ <B^T v, j>_E ≈ᵣ 0`). |
| [`L663`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L663) | `mnaReal_skew_gyrator_quadForm_zero` | Multi-port skew-symmetric gyrator quadratic power neutrality (`<x, J x>_V ≈ᵣ 0`). |
| [`L719`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L719) | `hasUniformDeriv_nonpos_antitone` | General constructive antitone theorem: any function `G` on `[a, b]` with nonpositive uniform derivative `G'(t) ≤ᵣ 0` satisfies `G(b) ≤ᵣ G(a)` without… |
| [`L943`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L943) | `mnaPassiveCurrent_monotone_dissipation` | Monotone dissipation lower bound for `mnaPassiveCurrent`: skew-symmetric gyrator power cancels identically, monotone nonlinear branches dissipate via Tellegen… |
| [`L1076`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L1076) | `continuumMna_lyapunov_deriv_nonpos` | Instantaneous nonpositivity of the capacitive Lyapunov energy derivative along any pair of continuum MNA trajectories driven by a common source `src`. |
| [`L1193`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L1193) | `continuumMna_contraction_and_ivp_unique` | **Flagship Gap 3A (Continuum MNA Lyapunov Contraction & Constructive IVP Uniqueness)**: For any two solutions `v, w` of `IsContinuumMnaSolutionOn` driven by… |
| [`L1332`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L1332) | `itohAbe_midpoint_step_energy_balance` | **Flagship Gap 3B (Unconditional Itoh-Abe / Implicit-Midpoint Step Energy Balance)**: Every implicit-midpoint step `IsItohAbeMidpointStep` satisfies the exact… |
| [`L1626`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L1626) | `itohAbe_midpoint_converges_to_continuumMna` | **Flagship Gap 3C (Global `O(h^2)` Midpoint Convergence without Gronwall Blowup)**: Under `IsItohAbeConvergenceRun` with coercive nodal shunt floor… |
| [`L2015`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L2015) | `twoNodeSkewMat_isSkew` | — |
| [`L2061`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L2061) | `twoNodeExpGyrator_isContinuumMnaSolution` | Concrete witness theorem: transcendental `realExp` state trajectory solves the 2-node gyrator-coupled continuum MNA ODE on `[realZero, realOne]`. |
| [`L2166`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L2166) | `twoNodeEquilibrium_isItohAbeMidpointStep` | Concrete witness theorem for `IsItohAbeMidpointStep` on `twoNodeExpGyratorNet`. |
| [`L2192`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L2192) | `twoNodeZero_isItohAbeConvergenceRun` | Concrete multi-step witness theorem for `IsItohAbeConvergenceRun` on `twoNodeExpGyratorNet`. |
| [`L2391`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L2391) | `isContinuumMnaSolutionAutoOn_to_bounded` | Automatic compact-interval lifting from `IsContinuumMnaSolutionAutoOn` to `IsContinuumMnaSolutionOn` via Bishop–Bridges Proposition 5.4… |
| [`L2418`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L2418) | `continuumMna_contraction_and_ivp_unique_auto` | **Bound-Free Continuum MNA Contraction & IVP Uniqueness (`continuumMna_contraction_and_ivp_unique_auto`)**: Eliminates manual state and derivative `Nat`… |
| [`L2442`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L2442) | `itohAbe_midpoint_step_unique` | **Unconditional Implicit-Midpoint Step Uniqueness (`itohAbe_midpoint_step_unique`)**: For ANY non-negative step size `h ≥ᵣ 0` (with zero small-`h` or… |
| [`L2984`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L2984) | `solveItohAbeMidpointStep_picard_spec` | **Constructive Existence & Uniqueness Specification for `solveItohAbeMidpointStep_picard`**: Proves that `solveItohAbeMidpointStep_picard` produces a genuine… |
| [`L3119`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L3119) | `twoNodeExpGyratorNet_isPassiveCurrentLInfLipschitz` | Concrete witness: `twoNodeExpGyratorNet` satisfies `IsPassiveCurrentLInfLipschitz` with Lipschitz constant `cmoFour` (`4`). |
| [`L3224`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L3224) | `nonlinearCapTotalEnergy_congr` | — |
| [`L3230`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L3230) | `nonlinearCapTotalEnergy_nonneg` | — |
| [`L3235`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L3235) | `nonlinearCapTotalEnergy_zero` | — |
| [`L3245`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L3245) | `nonlinearCap_discreteGrad_symm_congr` | Time-reversal symmetry and Setoid congruence of the Itoh–Abe secant discrete gradient. |
| [`L3270`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L3270) | `trueItohAbe_nonlinearCap_step_energy_balance` | **True Non-Quadratic Itoh–Abe Discrete-Gradient Energy Balance & Passivity**: Establishes exact discrete energy conservation/dissipation… |
| [`L3433`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L3433) | `quarticVaractor_nonzero_dissipative_step` | Non-zero autonomous dissipating step witness on `quarticVaractorNet`: from `qPrev = (2, 1)` to `qNext = (1, 1)` across `h = 1/36` (`invSucc 35`) at secant… |
| [`L3492`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L3492) | `quarticVaractor_midpoint_violates_secant_energy` | — |
| [`L3522`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L3522) | `cmoDot_sq_le_mul_dot` | **Division-Free Finite Cauchy–Schwarz (`cmoDot_sq_le_mul_dot`)**: `<x, y>_n^2 ≤ᵣ <x, x>_n · <y, y>_n` proved constructively via Lagrange's double-sum identity… |
| [`L3751`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L3751) | `itohAbe_midpoint_converges_unconditional_zero_leak` | **Unconditional Zero-Leakage (`g_min = 0`) Global `O(h^2)` Midpoint Convergence**: Requires ONLY `RealPos net.capLower` (zero ground-shunt coercivity: valid… |
| [`L4121`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L4121) | `itohAbe_midpoint_converges_of_graphCoercive` | **Graph-Poincaré Linear-in-`T` Global `O(h^2)` Midpoint Convergence**: Recovers the linear-in-`T` global bound `(T * cPoincare⁻¹ * V * mTruncSq) * h^4` on… |
| [`L4450`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L4450) | `twoNodeFloatingInteriorNet_hasGraphPoincareCoercivity` | Witness: `twoNodeFloatingInteriorNet` satisfies `HasGraphPoincareCoercivity` with Poincaré constant `1/4` (`realInvPos cmoFour cmoFourPos`), while admitting… |
| [`L4811`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L4811) | `cmo_c2_midpoint_avg_error_ftc` | **Constructive `C^2` Peano-Kernel / FTC Midpoint State-Average Error Bound**: For any `C^2` function on `[t0, t1]` (`HasUniformDeriv f f1`… |
| [`L5006`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L5006) | `cmo_c3_midpoint_deriv_error_ftc` | **Constructive `C^3` Peano-Kernel / FTC Midpoint Derivative Error Bound**: For any `C^3` function on `[t0, t1]` (`f, f1, f2, f3`) with `\|f3(t)\| ≤ᵣ B3` and… |
| [`L5318`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L5318) | `cmo_c3_compact_bounds` | Automatic compact-interval bound extraction for `net.cap`, `v^{(2)}`, and `v^{(3)}` from `IsContinuumMnaC3SolutionOn` via Bishop–Bridges Proposition 5.4. |
| [`L5353`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L5353) | `continuumMna_c3_induces_zeroLeakRun_of_bounds` | **Explicit-Bound `C^3 ⟹ IsItohAbeZeroLeakConvergenceRun` Consistency Synthesis**: Produces `IsItohAbeZeroLeakConvergenceRun` with exact truncation amplitude… |
| [`L5606`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L5606) | `continuumMna_c3_induces_zeroLeakRun` | **Bound-Free `C^3 ⟹ IsItohAbeZeroLeakConvergenceRun` Synthesis**: Automatically extracts compact-interval derivative bounds via `cmo_c3_compact_bounds`. |
| [`L5638`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L5638) | `continuumMna_c3_induces_convergenceRun` | **Bound-Free `C^3 ⟹ IsItohAbeConvergenceRun` Synthesis**: Combines `continuumMna_c3_induces_zeroLeakRun` with per-node shunt coercivity `gMin ≤ᵣ nodalLeak`. |
| [`L5680`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L5680) | `itohAbe_midpoint_converges_unconditional_of_c3` | **End-to-End Unconditional Zero-Leakage (`g_min = 0`) Global `O(h^2)` Convergence from `C^3`**: Proves global `O(h^4)` squared energy and `l^2` convergence… |
| [`L5714`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L5714) | `itohAbe_midpoint_converges_of_c3_continuumMna` | **End-to-End Damped Linear-in-`T` Global `O(h^2)` Convergence from `C^3`**: Proves global `O(h^4)` squared energy and `l^2` convergence directly from… |
| [`L5769`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L5769) | `cubicResistorLaw_monotone` | — |
| [`L5885`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L5885) | `twoNodeCubicExpGyrator_isContinuumMnaSolutionAuto` | — |
| [`L5949`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L5949) | `twoNodeAutonomousSpiralNet_isLipschitz` | — |
| [`L6109`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L6109) | `twoNodeAutonomousSpiral_isC3Solution` | — |
| [`L6329`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L6329) | `twoNodeSpiralStep_isMidpointStep` | — |
| [`L6400`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L6400) | `twoNodeAutonomousSpiral_converges_order2` | **Non-Trivial Multi-Step Autonomous Damped-Spiral `O(h^2)` Convergence Witness**: For ANY step count `N : Nat` and ANY positive step size `h` with… |
