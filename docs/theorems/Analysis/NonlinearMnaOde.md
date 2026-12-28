# `FieldLean.Analysis.NonlinearMnaOde`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Analysis/NonlinearMnaOde.lean`](../../../FieldLean/Analysis/NonlinearMnaOde.lean)
- **Verified Metrics:** `6,898` lines · `63` public theorems · `68` private theorems · `111` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Companion Artifacts:** [Conference Manuscript](../../../papers/latex/analysis_constructive_real_analysis_and_nonlinear_mna_ode.tex)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

Constructive Multi-Node MNA Continuum ODE & Itoh-Abe Discrete-Gradient Convergence Closes Frontier Gap 3 in zero-axiom stock Lean 4.15.0 (`Init`-only, `0` `simp`, `0` `funext`): 1. Multi-node `CauchyReal` incidence calculus, exact Tellegen coboundary-divergence duality (`mnaReal_tellegen_adjoint`, `mnaReal_tellegen_orthog`), and skew-symmetric multi-port

## Public Zero-Axiom Theorems (`63`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L316`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L316) | `cmoFinSum_congr` | — |
| [`L326`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L326) | `cmoFinSum_zero` | — |
| [`L333`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L333) | `cmoFinSum_add` | — |
| [`L356`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L356) | `cmoFinSum_scale` | — |
| [`L367`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L367) | `cmoFinSum_neg` | — |
| [`L378`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L378) | `cmoFinSum_sub` | — |
| [`L386`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L386) | `cmoFinSum_const` | — |
| [`L403`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L403) | `cmoFinSum_nonneg` | — |
| [`L414`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L414) | `cmoFinSum_le` | — |
| [`L424`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L424) | `cmoFinSum_swap` | — |
| [`L438`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L438) | `cmoFinSum_single_le` | — |
| [`L536`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L536) | `mnaReal_tellegen_adjoint` | Exact `CauchyReal` coboundary-divergence adjointness `<B^T v, j>_E ≈ᵣ <v, B j>_V`. |
| [`L581`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L581) | `mnaReal_tellegen_orthog` | Multi-node `CauchyReal` Tellegen power orthogonality under KCL (`B j ≈ᵣ 0 ⟹ <B^T v, j>_E ≈ᵣ 0`). |
| [`L601`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L601) | `mnaReal_skew_gyrator_quadForm_zero` | Multi-port skew-symmetric gyrator quadratic power neutrality (`<x, J x>_V ≈ᵣ 0`). |
| [`L657`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L657) | `hasUniformDeriv_nonpos_antitone` | General constructive antitone theorem: any function `G` on `[a, b]` with nonpositive uniform derivative `G'(t) ≤ᵣ 0` satisfies `G(b) ≤ᵣ G(a)` without… |
| [`L881`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L881) | `mnaPassiveCurrent_monotone_dissipation` | Monotone dissipation lower bound for `mnaPassiveCurrent`: skew-symmetric gyrator power cancels identically, monotone nonlinear branches dissipate via Tellegen… |
| [`L1014`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L1014) | `continuumMna_lyapunov_deriv_nonpos` | Instantaneous nonpositivity of the capacitive Lyapunov energy derivative along any pair of continuum MNA trajectories driven by a common source `src`. |
| [`L1131`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L1131) | `continuumMna_contraction_and_ivp_unique` | **Flagship Gap 3A (Continuum MNA Lyapunov Contraction & Constructive IVP Uniqueness)**: For any two solutions `v, w` of `IsContinuumMnaSolutionOn` driven by… |
| [`L1270`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L1270) | `itohAbe_midpoint_step_energy_balance` | **Flagship Gap 3B (Unconditional Itoh-Abe / Implicit-Midpoint Step Energy Balance)**: Every implicit-midpoint step `IsItohAbeMidpointStep` satisfies the exact… |
| [`L1564`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L1564) | `itohAbe_midpoint_converges_to_continuumMna` | **Flagship Gap 3C (Global `O(h^2)` Midpoint Convergence without Gronwall Blowup)**: Under `IsItohAbeConvergenceRun` with coercive nodal shunt floor… |
| [`L1953`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L1953) | `twoNodeSkewMat_isSkew` | — |
| [`L1999`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L1999) | `twoNodeExpGyrator_isContinuumMnaSolution` | Concrete witness theorem: transcendental `realExp` state trajectory solves the 2-node gyrator-coupled continuum MNA ODE on `[realZero, realOne]`. |
| [`L2104`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L2104) | `twoNodeEquilibrium_isItohAbeMidpointStep` | Concrete witness theorem for `IsItohAbeMidpointStep` on `twoNodeExpGyratorNet`. |
| [`L2130`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L2130) | `twoNodeZero_isItohAbeConvergenceRun` | Concrete multi-step witness theorem for `IsItohAbeConvergenceRun` on `twoNodeExpGyratorNet`. |
| [`L2280`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L2280) | `isContinuumMnaSolutionAutoOn_to_bounded` | Automatic compact-interval lifting from `IsContinuumMnaSolutionAutoOn` to `IsContinuumMnaSolutionOn` via Bishop–Bridges Proposition 5.4… |
| [`L2307`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L2307) | `continuumMna_contraction_and_ivp_unique_auto` | **Bound-Free Continuum MNA Contraction & IVP Uniqueness (`continuumMna_contraction_and_ivp_unique_auto`)**: Eliminates manual state and derivative `Nat`… |
| [`L2331`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L2331) | `itohAbe_midpoint_step_unique` | **Unconditional Implicit-Midpoint Step Uniqueness (`itohAbe_midpoint_step_unique`)**: For ANY non-negative step size `h ≥ᵣ 0` (with zero small-`h` or… |
| [`L2873`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L2873) | `solveItohAbeMidpointStep_picard_spec` | **Constructive Existence & Uniqueness Specification for `solveItohAbeMidpointStep_picard`**: Proves that `solveItohAbeMidpointStep_picard` produces a genuine… |
| [`L3008`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L3008) | `twoNodeExpGyratorNet_isPassiveCurrentLInfLipschitz` | Concrete witness: `twoNodeExpGyratorNet` satisfies `IsPassiveCurrentLInfLipschitz` with Lipschitz constant `cmoFour` (`4`). |
| [`L3113`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L3113) | `nonlinearCapTotalEnergy_congr` | — |
| [`L3119`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L3119) | `nonlinearCapTotalEnergy_nonneg` | — |
| [`L3124`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L3124) | `nonlinearCapTotalEnergy_zero` | — |
| [`L3134`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L3134) | `nonlinearCap_discreteGrad_symm_congr` | Time-reversal symmetry and Setoid congruence of the Itoh–Abe secant discrete gradient. |
| [`L3159`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L3159) | `trueItohAbe_nonlinearCap_step_energy_balance` | **True Non-Quadratic Itoh–Abe Discrete-Gradient Energy Balance & Passivity**: Establishes exact discrete energy conservation/dissipation… |
| [`L3322`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L3322) | `quarticVaractor_nonzero_dissipative_step` | Non-zero autonomous dissipating step witness on `quarticVaractorNet`: from `qPrev = (2, 1)` to `qNext = (1, 1)` across `h = 1/36` (`invSucc 35`) at secant… |
| [`L3381`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L3381) | `quarticVaractor_midpoint_violates_secant_energy` | — |
| [`L3411`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L3411) | `cmoDot_sq_le_mul_dot` | **Division-Free Finite Cauchy–Schwarz (`cmoDot_sq_le_mul_dot`)**: `<x, y>_n^2 ≤ᵣ <x, x>_n · <y, y>_n` proved constructively via Lagrange's double-sum identity… |
| [`L3640`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L3640) | `itohAbe_midpoint_converges_unconditional_zero_leak` | **Unconditional Zero-Leakage (`g_min = 0`) Global `O(h^2)` Midpoint Convergence**: Requires ONLY `RealPos net.capLower` (zero ground-shunt coercivity: valid… |
| [`L4010`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L4010) | `itohAbe_midpoint_converges_of_graphCoercive` | **Graph-Poincaré Linear-in-`T` Global `O(h^2)` Midpoint Convergence**: Recovers the linear-in-`T` global bound `(T * cPoincare⁻¹ * V * mTruncSq) * h^4` on… |
| [`L4339`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L4339) | `twoNodeFloatingInteriorNet_hasGraphPoincareCoercivity` | Witness: `twoNodeFloatingInteriorNet` satisfies `HasGraphPoincareCoercivity` with Poincaré constant `1/4` (`realInvPos cmoFour cmoFourPos`), while admitting… |
| [`L4700`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L4700) | `cmo_c2_midpoint_avg_error_ftc` | **Constructive `C^2` Peano-Kernel / FTC Midpoint State-Average Error Bound**: For any `C^2` function on `[t0, t1]` (`HasUniformDeriv f f1`… |
| [`L4895`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L4895) | `cmo_c3_midpoint_deriv_error_ftc` | **Constructive `C^3` Peano-Kernel / FTC Midpoint Derivative Error Bound**: For any `C^3` function on `[t0, t1]` (`f, f1, f2, f3`) with `\|f3(t)\| ≤ᵣ B3` and… |
| [`L5207`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L5207) | `cmo_c3_compact_bounds` | Automatic compact-interval bound extraction for `net.cap`, `v^{(2)}`, and `v^{(3)}` from `IsContinuumMnaC3SolutionOn` via Bishop–Bridges Proposition 5.4. |
| [`L5242`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L5242) | `continuumMna_c3_induces_zeroLeakRun_of_bounds` | **Explicit-Bound `C^3 ⟹ IsItohAbeZeroLeakConvergenceRun` Consistency Synthesis**: Produces `IsItohAbeZeroLeakConvergenceRun` with exact truncation amplitude… |
| [`L5495`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L5495) | `continuumMna_c3_induces_zeroLeakRun` | **Bound-Free `C^3 ⟹ IsItohAbeZeroLeakConvergenceRun` Synthesis**: Automatically extracts compact-interval derivative bounds via `cmo_c3_compact_bounds`. |
| [`L5527`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L5527) | `continuumMna_c3_induces_convergenceRun` | **Bound-Free `C^3 ⟹ IsItohAbeConvergenceRun` Synthesis**: Combines `continuumMna_c3_induces_zeroLeakRun` with per-node shunt coercivity `gMin ≤ᵣ nodalLeak`. |
| [`L5569`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L5569) | `itohAbe_midpoint_converges_unconditional_of_c3` | **End-to-End Unconditional Zero-Leakage (`g_min = 0`) Global `O(h^2)` Convergence from `C^3`**: Proves global `O(h^4)` squared energy and `l^2` convergence… |
| [`L5603`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L5603) | `itohAbe_midpoint_converges_of_c3_continuumMna` | **End-to-End Damped Linear-in-`T` Global `O(h^2)` Convergence from `C^3`**: Proves global `O(h^4)` squared energy and `l^2` convergence directly from… |
| [`L5658`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L5658) | `cubicResistorLaw_monotone` | — |
| [`L5774`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L5774) | `twoNodeCubicExpGyrator_isContinuumMnaSolutionAuto` | — |
| [`L5838`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L5838) | `twoNodeAutonomousSpiralNet_isLipschitz` | — |
| [`L5998`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L5998) | `twoNodeAutonomousSpiral_isC3Solution` | — |
| [`L6218`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L6218) | `twoNodeSpiralStep_isMidpointStep` | — |
| [`L6289`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L6289) | `twoNodeAutonomousSpiral_converges_order2` | **Non-Trivial Multi-Step Autonomous Damped-Spiral `O(h^2)` Convergence Witness**: For ANY step count `N : Nat` and ANY positive step size `h` with… |
| [`L6372`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L6372) | `realSin_abs_sub_le` | **Global `1`-Lipschitz Continuity of `realSin` on `CauchyReal`**: Proves `\|sin y - sin x\| ≤ᵣ \|y - x\|` constructively for all `x, y : CauchyReal` via… |
| [`L6451`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L6451) | `solveItohAbeMidpointGrid_picard_step` | Every step of `solveItohAbeMidpointGrid_picard` satisfies `IsItohAbeMidpointStep`. |
| [`L6476`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L6476) | `picardMidpointGrid_converges_unconditional_of_c3` | **End-to-End Unconditional (`g_min = 0`) Multi-Step Banach–Picard `O(h^2)` Convergence**: Combines `solveItohAbeMidpointGrid_picard` directly with… |
| [`L6514`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L6514) | `picardMidpointGrid_converges_of_c3_continuumMna` | **End-to-End Damped Linear-in-`T` Multi-Step Banach–Picard `O(h^2)` Convergence**: Combines `solveItohAbeMidpointGrid_picard` directly with… |
| [`L6562`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L6562) | `josephsonShuntBranchLaw_monotone` | — |
| [`L6607`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L6607) | `josephsonShuntBranchLaw_lip` | — |
| [`L6639`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L6639) | `twoNodeJosephsonPicardNet_isLipschitz` | — |
| [`L6755`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L6755) | `twoNodeJosephsonPicard_isC3Solution` | — |
| [`L6848`](../../../FieldLean/Analysis/NonlinearMnaOde.lean#L6848) | `twoNodeJosephsonPicard_converges_order2` | **Non-Algebraic Nonlinear Multi-Step Banach–Picard `O(h^2)` Convergence Witness**: For ANY step count `N : Nat` and ANY positive step size `h` with… |
