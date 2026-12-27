# `FieldLean.Algebra.OrderedAndFiniteFields`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Algebra/OrderedAndFiniteFields.lean`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean)
- **Verified Metrics:** `23,867` lines · `988` public theorems · `132` private theorems · `237` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Companion Artifacts:** [Pytest Oracle (ComplexExt)](../../../verification/simulator/checks/check_complex_field_smith_phasor.py) · [Pytest Oracle (GF5/Oscillation)](../../../verification/simulator/checks/check_nonordered_ambient_coupled_oscillation.py) · [Synthesis Paper](../../../papers/latex/synthesis_field_lean_multiphysics_circuit_foundation.tex)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

Module 1: Self-Contained Ordered Field Foundation (`Init`-Only, Zero Global `axiom`)

## Public Zero-Axiom Theorems (`988`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L136`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L136) | `sub_eq_add_neg` | — |
| [`L137`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L137) | `div_eq_mul_inv` | — |
| [`L138`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L138) | `add_assoc` | — |
| [`L139`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L139) | `add_comm` | — |
| [`L140`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L140) | `zero_add` | — |
| [`L141`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L141) | `add_zero` | — |
| [`L142`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L142) | `neg_add_cancel` | — |
| [`L143`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L143) | `add_neg_cancel` | — |
| [`L144`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L144) | `mul_assoc` | — |
| [`L145`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L145) | `mul_comm` | — |
| [`L146`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L146) | `one_mul` | — |
| [`L147`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L147) | `mul_one` | — |
| [`L148`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L148) | `mul_inv_cancel` | — |
| [`L149`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L149) | `inv_mul_cancel` | — |
| [`L150`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L150) | `mul_add` | — |
| [`L151`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L151) | `add_mul` | — |
| [`L153`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L153) | `add_left_cancel` | — |
| [`L163`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L163) | `add_right_cancel` | — |
| [`L167`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L167) | `eq_neg_of_add_eq_zero` | — |
| [`L171`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L171) | `neg_zero` | — |
| [`L174`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L174) | `neg_neg` | — |
| [`L177`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L177) | `eq_zero_of_neg_eq_zero` | — |
| [`L183`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L183) | `sub_zero` | — |
| [`L186`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L186) | `sub_self` | — |
| [`L189`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L189) | `sub_eq_zero_iff` | — |
| [`L197`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L197) | `add_add_add_comm` | — |
| [`L205`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L205) | `neg_add` | — |
| [`L213`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L213) | `neg_sub` | — |
| [`L216`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L216) | `sub_add_sub_comm` | — |
| [`L219`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L219) | `sub_add_cancel` | — |
| [`L222`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L222) | `add_sub_cancel` | — |
| [`L225`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L225) | `sub_add_sub_cancel` | — |
| [`L232`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L232) | `mul_zero` | — |
| [`L239`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L239) | `zero_mul` | — |
| [`L242`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L242) | `mul_neg` | — |
| [`L246`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L246) | `neg_mul` | — |
| [`L249`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L249) | `neg_mul_neg` | — |
| [`L252`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L252) | `mul_sub` | — |
| [`L255`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L255) | `sub_mul` | — |
| [`L258`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L258) | `mul_mul_mul_comm` | — |
| [`L266`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L266) | `mul_ite_zero` | — |
| [`L278`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L278) | `le_iff_lt_or_eq` | — |
| [`L280`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L280) | `ne_of_gt` | — |
| [`L285`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L285) | `le_refl` | — |
| [`L286`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L286) | `le_of_lt` | — |
| [`L288`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L288) | `add_pos` | — |
| [`L293`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L293) | `add_pos_of_pos_of_nonneg` | — |
| [`L301`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L301) | `add_pos_of_nonneg_of_pos` | — |
| [`L306`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L306) | `add_nonneg` | — |
| [`L313`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L313) | `mul_nonneg` | — |
| [`L325`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L325) | `neg_pos_of_neg` | — |
| [`L330`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L330) | `sq_pos_of_ne_zero` | — |
| [`L343`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L343) | `sq_nonneg` | — |
| [`L357`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L357) | `nonpos_of_neg_nonneg` | — |
| [`L368`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L368) | `two_pos` | — |
| [`L371`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L371) | `four_pos` | — |
| [`L374`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L374) | `two_ne_zero` | — |
| [`L376`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L376) | `inv_pos` | — |
| [`L394`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L394) | `div_pos` | — |
| [`L404`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L404) | `mul_div_cancel_left` | — |
| [`L407`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L407) | `div_mul_cancel` | — |
| [`L410`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L410) | `mul_div_cancel_right` | — |
| [`L413`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L413) | `eq_div_iff_mul_eq` | — |
| [`L423`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L423) | `eq_of_mul_right_cancel` | — |
| [`L429`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L429) | `mul_ne_zero` | — |
| [`L445`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L445) | `midpoint_quadratic_diff` | Crucial algebraic identity for midpoint discrete dynamics (zero calculus assumed!): `(M * x1^2) / 2 - (M * x0^2) / 2 = M * (x1 - x0) * ((x1 + x0) / 2)`. |
| [`L479`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L479) | `fin_eq_of_val_eq` | — |
| [`L495`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L495) | `not_succ_le_zero` | — |
| [`L501`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L501) | `not_lt_zero` | — |
| [`L504`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L504) | `le_of_succ_le` | — |
| [`L510`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L510) | `pred_le_pred` | — |
| [`L520`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L520) | `nat_ne_of_lt` | — |
| [`L523`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L523) | `lt_or_eq_of_lt_succ` | — |
| [`L540`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L540) | `finSum_congr` | — |
| [`L549`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L549) | `finSum_zero` | — |
| [`L555`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L555) | `finSum_add` | — |
| [`L565`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L565) | `finSum_sub` | — |
| [`L575`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L575) | `finSum_neg` | — |
| [`L584`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L584) | `mul_finSum` | — |
| [`L598`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L598) | `finSum_nonneg` | — |
| [`L608`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L608) | `finSum_pos_of_pos_at` | — |
| [`L635`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L635) | `finSum_comm` | — |
| [`L646`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L646) | `finSum_ite_eq` | — |
| [`L725`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L725) | `root_continuity_from_ampere_gauss` | **Root Theorem 3.1 (`root_continuity_from_ampere_gauss`)**: Local charge continuity `drho v + divOp J v = 0` is NOT an extra postulate if Ampère-Maxwell… |
| [`L739`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L739) | `finSum_mul_left` | Left-distributivity over `finSum`: `c * ∑ i, f i = ∑ i, c * f i`. |
| [`L748`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L748) | `finSum_mul_right` | Right-distributivity over `finSum`: `(∑ i, f i) * c = ∑ i, f i * c`. |
| [`L821`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L821) | `yeePlaquette_chain` | Unconditional pure-arithmetic proof of `D0 ∘ D1ᵀ = 0` on the Yee plaquette. |
| [`L868`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L868) | `yeePlaquette_continuity_unconditional` | End-to-end zero-postulation continuity check on `yeePlaquetteFieldComplex`. |
| [`L879`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L879) | `root_poynting_identity` | **Root Theorem 3.2 (`root_poynting_identity`)**: From Faraday (`curlOp E = -dB`), Ampère-Maxwell (`curlStar H = J + dD`), and Ohm-London carrier momentum… |
| [`L943`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L943) | `root_ampere_nonzero_B` | **Root Theorem 3.3 (`root_ampere_nonzero_B`)**: If a closed conducting loop carries a non-zero unit-current mode `u` (`u e0 ≠ 0`) obeying Ørsted-Ampère's law… |
| [`L1005`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L1005) | `root_loop_inductance_pos` | **Root Theorem 3.4 (`root_loop_inductance_pos`)**: From `μ₀ > 0`, `m_e > 0`, `ell > 0`, `area > 0`, and non-zero Ampère magnetic field `B_u f0 ≠ 0`, BOTH… |
| [`L1053`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L1053) | `dot_sub_left` | — |
| [`L1060`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L1060) | `dot_zero_right` | — |
| [`L1067`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L1067) | `finSum_divergence_zero` | — |
| [`L1083`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L1083) | `emergent_global_charge_conservation` | **Emergent Global Charge Conservation**: From local region inflow accounting alone (`dq_node v = - divergence G i v`), total region charge rate vanishes… |
| [`L1094`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L1094) | `emergent_kcl` | **Emergent KCL**: Local charge accounting + Gauss neutrality (`dq_node v = 0`) forces `divergence G i v = 0` at every interior conductor node. |
| [`L1103`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L1103) | `discrete_green_gauss` | **Discrete Green-Gauss Adjoint Identity** (`⟨d⁰ phi, i⟩_E = ⟨phi, ∂₁ i⟩_V`): Proved purely by double-sum Fubini commutation (`finSum_comm`), zero energy… |
| [`L1133`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L1133) | `emergent_faraday_tellegen` | **Emergent Faraday-Tellegen Identity**: Under `divergence G i = 0` and Faraday decomposition `v e = coboundary G phi e - dPhi e`, `dot v i + dot dPhi i = 0`… |
| [`L1149`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L1149) | `emergent_faraday_loop_law` | **Emergent Faraday Cycle Law (Refutation of Naive KVL)**: Around any closed cycle `c` (`divergence G c = 0`), `dot v c = -(dot dPhi c)`. Hence naive KVL… |
| [`L1205`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L1205) | `emergent_network_power_balance` | **Emergent General Network Conservation Theorem (`emergent_network_power_balance`)**: Without assuming any energy principle, `dQ_stored + P_joule = P_source`… |
| [`L1262`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L1262) | `emergent_passive_decay` | **Emergent Passive Decay**: When external sources vanish (`i_src = 0`) and `0 ≤ G_cond e`, `dQ_stored N ≤ 0` emerges automatically! |
| [`L1346`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L1346) | `naive_kvl_contradiction` | **Theorem 6.1 (`naive_kvl_contradiction`)**: Assuming textbook ideal zero-inductance, zero-resistance wires (`L = 0` and `R = 0`) forces `q1 / C1 = q2 / C2`… |
| [`L1375`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L1375) | `well_posed_initial_acceleration` | — |
| [`L1396`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L1396) | `emergent_two_cap_charge_conservation` | **Theorem 6.3 (`emergent_two_cap_charge_conservation`)**: `dq1 + dq2 = 0` emerges from `RawTwoCapLaws`. |
| [`L1405`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L1405) | `emergent_two_cap_power_identity` | **Theorem 6.4 (`emergent_two_cap_power_identity`)**: Purely by multiplying Faraday's loop law by `i` and substituting continuity & Coulomb's law… |
| [`L1436`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L1436) | `exact_two_cap_quadratic_gap` | **Theorem 6.5 (`exact_two_cap_quadratic_gap`)**: Exact algebraic decomposition over any `OrderedField F` (`C1 > 0, C2 > 0`)… |
| [`L1566`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L1566) | `paradox_free_equalization_accounting` | **Theorem 6.6 (`paradox_free_equalization_accounting`)**: Whenever two capacitors starting at `(q1_0, q2_0)` with `q1_0/C1 ≠ q2_0/C2` and `i(0) = 0` reach… |
| [`L1651`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L1651) | `simulator_emergent_discrete_conservation` | **Theorem 7.1 (`simulator_emergent_discrete_conservation`)**: For EVERY step size `dt`, exact discrete energy conservation emerges with ZERO truncation error… |
| [`L1732`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L1732) | `simulator_trajectory_conservation` | **Theorem 7.2 (`simulator_trajectory_conservation`)**: Telescoping multi-step induction over `K : Nat` steps proves exact global conservation… |
| [`L1753`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L1753) | `simulator_step_denom_pos` | **Theorem 7.3 (`simulator_step_denom_pos`)**: In the Two-Capacitor Implicit Midpoint step, the linear step matrix determinant/denominator… |
| [`L1778`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L1778) | `three_pos` | — |
| [`L1781`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L1781) | `four_ne_zero` | — |
| [`L1784`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L1784) | `lt_of_sub_pos` | — |
| [`L1789`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L1789) | `sub_pos_of_lt` | — |
| [`L1794`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L1794) | `mul_lt_mul_of_pos_left` | — |
| [`L1800`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L1800) | `mul_lt_mul_of_pos_right` | — |
| [`L1815`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L1815) | `diode_strict_pos_power` | **Theorem 8.1 (`diode_strict_pos_power`)**: Any drift-diffusion diode strictly dissipates positive electrical power (`0 < v * i_D v`) for every non-zero… |
| [`L1839`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L1839) | `diode_nonneg_power` | **Theorem 8.2 (`diode_nonneg_power`)**: For all biases `v : F`, `0 ≤ v * i_D v`. |
| [`L1866`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L1866) | `shockley_is_drift_diffusion_diode` | **Theorem 8.3 (`shockley_is_drift_diffusion_diode`)**: Shockley's p-n junction law `i_D(v) = Is * (exp(v / (η V_T)) - 1)` with `Is > 0` and `(η V_T)⁻¹ > 0`… |
| [`L1919`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L1919) | `quad_secant_nonneg` | Sum-of-squares proof that `0 ≤ v1² + v1*v0 + v0²` via `4*(v1² + v1*v0 + v0²) = (2*v1 + v0)² + 3*v0²`. |
| [`L1970`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L1970) | `dCubic_pos` | **Theorem 9.1 (`dCubic_pos`)**: The rationalized secant denominator `dCubic C0 alpha v0 v1` is STRICTLY POSITIVE (`0 < dCubic`) for all `v0, v1 : F` whenever… |
| [`L1975`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L1975) | `qCubic_diff_factor` | — |
| [`L2003`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L2003) | `qCubic_strict_mono` | **Theorem 9.2 (`qCubic_strict_mono`)**: `qCubic C0 alpha` is strictly increasing for `0 < C0, 0 ≤ alpha`. |
| [`L2013`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L2013) | `cubic_satisfies_nonlinear_cap_law` | **Theorem 9.3 (`cubic_satisfies_nonlinear_cap_law`)**: `qCubic`, `uCubic`, and `vBarCubic` satisfy `NonlinearCapLaw` with ZERO `if v1 = v0` singularity and… |
| [`L2125`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L2125) | `bregmanCubic_pos` | **Theorem 9.4 (`bregmanCubic_pos`)**: Strict convexity / Bregman divergence positivity: for ANY `v ≠ vf`… |
| [`L2408`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L2408) | `nonlinear_two_cap_bregman_gap_pos` | **Theorem 9.5 (`nonlinear_two_cap_bregman_gap_pos`)**: For TWO nonlinear ferroelectric capacitors `(C1, alpha1)` and `(C2, alpha2)` conserving total charge… |
| [`L2516`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L2516) | `nonlinear_simulator_emergent_conservation` | **Theorem 10.1 (`nonlinear_simulator_emergent_conservation`)**: For EVERY step size `dt`, exact discrete conservation of the nonlinear Legendre + magnetic… |
| [`L2594`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L2594) | `nonlinear_simulator_unconditional_decay` | **Theorem 10.2 (`nonlinear_simulator_unconditional_decay`)**: For ANY isolated (`iS_bar = 0`) nonlinear RLC + Shockley-diode network with `0 ≤ dt`… |
| [`L2626`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L2626) | `nonlinear_newton_step_unique` | **Theorem 10.3 (`nonlinear_newton_step_unique` & `nonlinear_newton_jacobian_pos`)**: Strict monotonicity of `qCubic` + `Shockley` guarantees global uniqueness… |
| [`L2643`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L2643) | `nonlinear_newton_jacobian_pos` | — |
| [`L2676`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L2676) | `linear_satisfies_nonlinear_ind_law` | **Theorem 11.1 (`linear_satisfies_nonlinear_ind_law`)**: Every linear Faraday inductor `Phi_L(i) = L * i`, `U_L(i) = (L * i²) / 2` with Implicit Midpoint… |
| [`L2706`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L2706) | `phiTanh_strict_mono` | **Theorem 11.2 (`phiTanh_strict_mono`)**: Because vacuum permeability satisfies `0 < L_inf` and paramagnetic alignment is monotone (`0 ≤ Phi_sat`), `phiTanh`… |
| [`L2744`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L2744) | `tanh_satisfies_nonlinear_ind_law` | **Theorem 11.2b (`tanh_satisfies_nonlinear_ind_law`)**: Because `phiTanh` is strictly monotone (`L_inf > 0`), `phiTanh i1 - phiTanh i0 ≠ 0` for all `i1 ≠ i0`… |
| [`L2781`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L2781) | `phiTanh_core_saturation_bounds` | **Theorem 11.3 (`phiTanh_core_saturation_bounds`)**: For `0 < Phi_sat`, the ferromagnetic core flux contribution `phiTanh i - L_inf * i` is strictly bounded… |
| [`L2813`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L2813) | `cubicOhmicDiode_is_drift_diffusion_diode` | `cubicOhmicDiode` satisfies `IsDriftDiffusionDiode` unconditionally for `0 < g_lin, 0 ≤ g_cub`. |
| [`L2822`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L2822) | `cubicOhmicDiode_passivity` | Zero-postulation closed-circuit passivity for `cubicOhmicDiode`. |
| [`L2836`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L2836) | `ratExp_satisfies_boltzmann_exp_law` | Proof that `ratExp` satisfies `BoltzmannExpLaw` with strictly zero axioms. |
| [`L2902`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L2902) | `shockley_ratExp_is_drift_diffusion_diode` | Constructive Shockley diode witness instantiated with `ratExp`. |
| [`L2914`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L2914) | `ratTanh_satisfies_brillouin_tanh_law` | Proof that `ratTanh` satisfies `BrillouinTanhLaw` with strictly zero axioms. |
| [`L3031`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L3031) | `ratTanh_saturating_ind_law_witness` | Concrete bottom-up saturating ferromagnetic inductor witness instantiating `NonlinearIndLaw`. |
| [`L3045`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L3045) | `quartic_cap_cubic_diode_closed_witness` | Concrete bottom-up quartic-elastance capacitor + cubic-ohmic diode closed-circuit passivity witness. |
| [`L3069`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L3069) | `iHopkinson_strict_mono` | **Theorem 11.4 (`iHopkinson_strict_mono`)**: The Hopkinson saturating reluctance curve `i_L(Φ) = Γ₀ Φ + β Φ³` is strictly monotone for all `0 < Γ₀` and `0 ≤ β`. |
| [`L3076`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L3076) | `hopkinson_flux_discrete_gradient` | **Theorem 11.5 (`hopkinson_flux_discrete_gradient`)**: `iBarHopkinson` requires ZERO division by `Φ₁ - Φ₀`, reduces identically to `iHopkinson Φ` at… |
| [`L3189`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L3189) | `bregmanHopkinson_pos` | **Theorem 12.1 (`bregmanHopkinson_pos`)**: Exact sum-of-squares positivity of the magnetic Bregman divergence… |
| [`L3418`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L3418) | `saturating_two_inductor_bregman_gap_pos` | **Theorem 12.2 (`saturating_two_inductor_bregman_gap_pos`)**: Magnetic Dual of the Two-Capacitor Paradox: when two saturating ferromagnetic inductors… |
| [`L3531`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L3531) | `dual_nonlinear_simulator_emergent_conservation` | **Theorem 13.1 (`dual_nonlinear_simulator_emergent_conservation`)**: For EVERY step size `dt`, exact discrete conservation of the sum of nonlinear electric… |
| [`L3613`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L3613) | `dual_nonlinear_simulator_unconditional_decay` | **Theorem 13.2 (`dual_nonlinear_simulator_unconditional_decay`)**: For ANY isolated (`iS_bar = 0`) dual-nonlinear network (`q_C(v_C)` + `Φ_L(i_L)` + Shockley… |
| [`L3680`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L3680) | `transformer_emergent_reciprocity` | **Theorem 14.1 (`transformer_emergent_reciprocity`)**: Incremental cross-winding mutual inductance symmetry… |
| [`L3690`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L3690) | `transformer_inductance_pos_def` | **Theorem 14.2 (`transformer_inductance_pos_def`)**: Whenever primary and secondary leakage inductances satisfy `0 < Ll1`, `0 < Ll2` and the ferromagnetic… |
| [`L3712`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L3712) | `transformer_det_expand` | Exact `2 × 2` determinant expansion for the incremental inductance matrix `L₁₁ = Ll1 + N₁² dphi_c`, `L₂₂ = Ll2 + N₂² dphi_c`, `L₁₂ = N₁ (N₂ dphi_c)`: the… |
| [`L3747`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L3747) | `transformer_det_pos` | **Theorem 14.3 (`transformer_det_pos`)**: For `0 < Ll1`, `0 < Ll2`, and `0 ≤ dphi_c`, the incremental inductance determinant… |
| [`L3767`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L3767) | `txSecantDenom_ne_zero` | Strict non-vanishing of `txSecantDenom` whenever `ℱ₁ ≠ ℱ₀`: because `phi_c` is strictly monotone, `Δℱ` and `Δφ_c` share the exact same strict sign while… |
| [`L3839`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L3839) | `txIBar_eq_midpoint_of_mmf_eq` | Whenever total MMF is invariant across the step (`ℱ₁ = ℱ₀`, including pure counter-current leakage steps `N₁ Δi₁ + N₂ Δi₂ = 0`), `txGamma = 0` and… |
| [`L3856`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L3856) | `tx_single_winding_work_decomp` | Single-winding algebraic work decomposition for `((i₁ + i₀)/2 + γ (N / Ll)) * (Ll (i₁ - i₀) + N Δφ_c)`. |
| [`L3896`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L3896) | `transformer_coupled_discrete_gradient` | **Theorem 14.4 (`transformer_coupled_discrete_gradient`)**: For any 2-winding saturating transformer with `0 < Ll1`, `0 < Ll2`, and any strictly monotone… |
| [`L4031`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4031) | `hyst_sub_nonneg_iff` | — |
| [`L4047`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4047) | `hyst_le_trans` | — |
| [`L4052`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4052) | `hyst_le_antisymm` | — |
| [`L4061`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4061) | `hyst_not_lt_iff_le` | — |
| [`L4079`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4079) | `hyst_add_le_add` | — |
| [`L4084`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4084) | `hyst_neg_le_neg` | — |
| [`L4091`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4091) | `hyst_le_maxF_left` | — |
| [`L4099`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4099) | `hyst_le_maxF_right` | — |
| [`L4107`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4107) | `hyst_maxF_le` | — |
| [`L4116`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4116) | `hyst_minF_le_left` | — |
| [`L4124`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4124) | `hyst_minF_le_right` | — |
| [`L4132`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4132) | `hyst_le_minF` | — |
| [`L4141`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4141) | `absF_of_nonneg` | — |
| [`L4146`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4146) | `absF_of_nonpos` | — |
| [`L4155`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4155) | `absF_nonneg` | — |
| [`L4163`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4163) | `absF_pos_of_ne_zero` | — |
| [`L4174`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4174) | `absF_symm_sub` | — |
| [`L4196`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4196) | `absF_le_iff` | — |
| [`L4232`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4232) | `playStep_pinning_bound` | **Theorem 15.1 (`playStep_pinning_bound`)**: For `0 ≤ Ic`, `z₁ = playStep Ic i₁ z₀` satisfies the Barkhausen defect-pinning threshold… |
| [`L4272`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4272) | `playStep_pinning_abs_bound` | — |
| [`L4281`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4281) | `playStep_mono_current` | **Theorem 15.2 (`playStep_mono_current`)**: For `0 ≤ Ic` and fixed initial pinned coordinate `z₀`, the Play operator is monotone non-decreasing in driving… |
| [`L4317`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4317) | `phiHyst_strict_mono` | **Theorem 15.3 (`phiHyst_strict_mono`)**: When `Phi_rev` is strictly monotone (`∀ a b, a < b → Phi_rev a < Phi_rev b`), `0 ≤ Lp`, and `0 ≤ Ic`, total… |
| [`L4341`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4341) | `playStep_coulomb_slip_identity` | **Theorem 15.4 (`playStep_coulomb_slip_identity`)**: Exact rate-independent variational-inequality / Coulomb dry-friction identity: for `0 ≤ Ic` and… |
| [`L4388`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4388) | `barkhausen_dissipation_nonneg` | — |
| [`L4393`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4393) | `barkhausen_dissipation_pos` | — |
| [`L4405`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4405) | `barkhausen_dissipation_nonneg_and_pos` | **Theorem 15.5 (`barkhausen_dissipation_nonneg_and_pos`)**: Barkhausen domain-wall pinning heat `L_p * (I_c * \|z₁ - z₀\|)` is unconditionally non-negative… |
| [`L4435`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4435) | `playStep_sticking_at_init` | **Theorem 15.6a (`playStep_sticking_at_init`)**: Whenever the initial state `(i₀, z₀)` lies within the pinned defect threshold… |
| [`L4478`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4478) | `hysteretic_inductor_step_work_identity` | **Theorem 15.6b (`hysteretic_inductor_step_work_identity`)**: Given `NonlinearIndLaw Phi_rev U_rev i_rev_bar` with strictly monotone `Phi_rev`, `0 ≤ Lp`… |
| [`L4534`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4534) | `hysteretic_step_work_variational_decomp` | Variational secant-midpoint decomposition of hysteretic magnetic step work via Theorem 15.4: `(uHyst i₁ z₁ - uHyst i₀ z₀) + qBarkhausen z₀ z₁ =`… |
| [`L4574`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4574) | `hysteresis_closed_cycle_area_pos` | **Theorem 15.7 (`hysteresis_closed_cycle_area_pos`)**: Over any 2-step closed cycle `(i₀, z₀) → (i₁, z₁) → (i₀, z₀)` returning to `(i₀, z₀)` where at least… |
| [`L4595`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4595) | `hysteresis_two_step_closed_cycle_work_pos` | Exact 2-step closed-loop magnetic work theorem combining Theorems 15.1, 15.6, and 15.7: over… |
| [`L4633`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4633) | `hysteresis_n_step_closed_cycle_area_pos` | N-step generalization of Theorem 15.7: over any `N + 1`-step closed trajectory `(i(0), z(0)) → … → (i(N+1), z(N+1)) = (i(0), z(0))` containing at least one… |
| [`L4657`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4657) | `add_sub_assoc` | — |
| [`L4661`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4661) | `four_term_expand_ord` | — |
| [`L4716`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4716) | `ext` | — |
| [`L4739`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4739) | `sub_eq_add_neg` | Subtraction rewrites as addition of the additive inverse: `a - b = a + (-b)`. |
| [`L4743`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4743) | `div_eq_mul_inv` | Division rewrites as multiplication by the multiplicative inverse: `a / b = a * inv b`. |
| [`L4747`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4747) | `mul_add` | Left distributivity of multiplication over addition: `a * (b + c) = a * b + a * c`. |
| [`L4751`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4751) | `add_mul` | Right distributivity of multiplication over addition: `(a + b) * c = a * c + b * c`. |
| [`L4755`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4755) | `add_left_cancel` | Left additive cancellation in `NonOrderedField K`: `a + b = a + c → b = c`. |
| [`L4766`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4766) | `add_right_cancel` | Right additive cancellation in `NonOrderedField K`: `a + c = b + c → a = b`. |
| [`L4771`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4771) | `eq_neg_of_add_eq_zero` | Uniqueness of the additive inverse: `a + b = 0 → b = -a`. |
| [`L4777`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4777) | `neg_zero` | Additive inverse of zero vanishes: `-(0 : K) = 0`. |
| [`L4782`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4782) | `neg_neg` | Double negation involution in `NonOrderedField K`: `-(-a) = a`. |
| [`L4787`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4787) | `eq_zero_of_neg_eq_zero` | Vanishing of additive inverse implies vanishing of the element: `-a = 0 → a = 0`. |
| [`L4794`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4794) | `sub_zero` | Subtracting zero leaves an element unchanged: `a - 0 = a`. |
| [`L4799`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4799) | `zero_sub` | Subtracting an element from zero yields its negation: `0 - a = -a`. |
| [`L4804`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4804) | `sub_self` | Self-subtraction vanishes identically: `a - a = 0`. |
| [`L4809`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4809) | `sub_eq_zero_iff` | Constructive equivalence `a - b = 0 ↔ a = b` in `NonOrderedField K`. |
| [`L4819`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4819) | `add_add_add_comm` | Four-term additive middle-exchange law: `(a + b) + (c + d) = (a + c) + (b + d)`. |
| [`L4828`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4828) | `neg_add` | Negation distributes over addition: `-(a + b) = (-a) + (-b)`. |
| [`L4840`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4840) | `neg_sub` | Negating a difference reverses operand order: `-(a - b) = b - a`. |
| [`L4844`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4844) | `sub_add_sub_comm` | Sum of two differences equals difference of sums: `(a - b) + (c - d) = (a + c) - (b + d)`. |
| [`L4848`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4848) | `sub_add_cancel` | Adding back a subtracted term cancels: `(a - b) + b = a`. |
| [`L4854`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4854) | `add_sub_cancel` | Subtracting an added term cancels: `(a + b) - b = a`. |
| [`L4860`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4860) | `sub_add_sub_cancel` | Telescoping difference cancellation: `(a - b) + (b - c) = a - c`. |
| [`L4868`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4868) | `mul_zero` | Right multiplication by zero annihilates: `a * 0 = 0`. |
| [`L4878`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4878) | `zero_mul` | Left multiplication by zero annihilates: `0 * a = 0`. |
| [`L4882`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4882) | `mul_neg` | Right factor negation pulls out of multiplication: `a * (-b) = -(a * b)`. |
| [`L4888`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4888) | `neg_mul` | Left factor negation pulls out of multiplication: `(-a) * b = -(a * b)`. |
| [`L4892`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4892) | `neg_mul_neg` | Sign cancellation in products of two negations: `(-a) * (-b) = a * b`. |
| [`L4896`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4896) | `mul_sub` | Left multiplication distributes over subtraction: `a * (b - c) = a * b - a * c`. |
| [`L4900`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4900) | `sub_mul` | Right multiplication distributes over subtraction: `(a - b) * c = a * c - b * c`. |
| [`L4904`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4904) | `mul_mul_mul_comm` | Four-factor multiplicative middle-exchange law: `(a * b) * (c * d) = (a * c) * (b * d)`. |
| [`L4913`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4913) | `sq_neg` | Evenness of squaring under negation: `sq (-a) = sq a`. |
| [`L4917`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4917) | `bilinear_four_term_identity` | Bilinear four-term distributive expansion: `(a + b) * (c + d) = a * c + a * d + b * c + b * d`. |
| [`L4925`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4925) | `sq_sub_sq` | Difference-of-squares factorization in `NonOrderedField K`: `sq a - sq b = (a + b) * (a - b)`. |
| [`L4939`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4939) | `add_sq` | Binomial square expansion of a sum: `sq (a + b) = sq a + 2 * a * b + sq b`. |
| [`L4952`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4952) | `sub_sq` | Binomial square expansion of a difference: `sq (a - b) = sq a - 2 * a * b + sq b`. |
| [`L4960`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4960) | `mul_ite_zero` | Scalar multiplication commutes into zero-branched decidable conditionals. |
| [`L4979`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4979) | `shared_725_p02_eq_neg_of_add_eq_zero` | — |
| [`L4989`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L4989) | `shared_985_p02_add_sub_add_right_eq_sub` | — |
| [`L5013`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5013) | `shared_403_p02_mul_div_assoc` | — |
| [`L5039`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5039) | `one_ne_zero` | Non-triviality `1 ≠ 0` in any `NonOrderedField K`. |
| [`L5043`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5043) | `mul_ne_zero` | Constructive domain property: product of two nonzero elements in `K` is nonzero. |
| [`L5054`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5054) | `eq_of_mul_left_cancel` | Constructive left multiplicative cancellation for nonzero `k : K`. |
| [`L5065`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5065) | `eq_of_mul_right_cancel` | Constructive right multiplicative cancellation for nonzero `k : K`. |
| [`L5070`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5070) | `eq_zero_of_mul_eq_zero_left` | Constructive zero-divisor elimination cancelling a nonzero left factor (`a * b = 0 → a ≠ 0 → b = 0`). |
| [`L5074`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5074) | `eq_zero_of_mul_eq_zero_right` | Constructive zero-divisor elimination cancelling a nonzero right factor (`a * b = 0 → b ≠ 0 → a = 0`). |
| [`L5078`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5078) | `eq_inv_of_mul_eq_one` | Uniqueness of multiplicative inverse: `a * b = 1 → b = inv a` (deriving `a ≠ 0` constructively). |
| [`L5095`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5095) | `inv_one` | Multiplicative inverse of `1` is `1`. |
| [`L5099`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5099) | `inv_ne_zero` | Multiplicative inverse of a nonzero element is nonzero. |
| [`L5109`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5109) | `inv_inv` | Involutive law `inv (inv a) = a` for nonzero `a : K`. |
| [`L5113`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5113) | `inv_neg` | Odd symmetry `inv (-a) = -(inv a)` for nonzero `a : K`. |
| [`L5119`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5119) | `inv_mul_distrib` | Multiplicative inverse distributes over products of nonzero elements. |
| [`L5129`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5129) | `mul_div_cancel_left` | Left multiplication cancels division: `a * (b / a) = b` for `a ≠ 0`. |
| [`L5135`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5135) | `div_mul_cancel` | Division followed by right multiplication cancels: `(a / b) * b = a` for `b ≠ 0`. |
| [`L5139`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5139) | `mul_div_cancel_right` | Right multiplication followed by division cancels: `(a * b) / b = a` for `b ≠ 0`. |
| [`L5144`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5144) | `div_self` | Self-division `a / a = 1` for nonzero `a : K`. |
| [`L5148`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5148) | `zero_div` | Zero numerator division `0 / a = 0` for any `a : K`. |
| [`L5152`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5152) | `div_one` | Division by unity `a / 1 = a` for any `a : K`. |
| [`L5156`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5156) | `eq_div_iff_mul_eq` | Division-multiplication equivalence `a = c / b ↔ b * a = c` for `b ≠ 0`. |
| [`L5167`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5167) | `div_eq_div_iff` | Cross-multiplication characterization of fraction equality `a / b = c / d ↔ a * d = c * b`. |
| [`L5188`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5188) | `div_add_div_same` | Addition of fractions over a common denominator. |
| [`L5193`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5193) | `div_sub_div_same` | Subtraction of fractions over a common denominator. |
| [`L5198`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5198) | `div_add_div` | Addition of fractions over arbitrary nonzero denominators `b ≠ 0`, `d ≠ 0`. |
| [`L5215`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5215) | `div_sub_div` | Subtraction of fractions over arbitrary nonzero denominators `b ≠ 0`, `d ≠ 0`. |
| [`L5232`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5232) | `div_mul_div` | Multiplication of fractions `(a / b) * (c / d) = (a * c) / (b * d)` for `b ≠ 0`, `d ≠ 0`. |
| [`L5242`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5242) | `div_div` | Iterated division `(a / b) / c = a / (b * c)` for `b ≠ 0`, `c ≠ 0`. |
| [`L5252`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5252) | `inv_div` | Multiplicative inverse of a quotient `inv (a / b) = b / a` for `a ≠ 0`, `b ≠ 0`. |
| [`L5265`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5265) | `det2x2_mul` | Multiplicative homomorphism `det(A B) = det(A) * det(B)` for 2×2 matrices over `K`. |
| [`L5335`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5335) | `cramer_2x2_solution_satisfies` | **2×2 Cramer Existence over `NonOrderedField K`**: Whenever `det2x2 a b c d ≠ 0`, `x = (e * d - b * f) / det2x2 a b c d` and… |
| [`L5398`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5398) | `cramer_2x2_unique` | **2×2 Cramer Uniqueness over `NonOrderedField K`**: Any solution `(x, y)` of `a * x + b * y = e` and `c * x + d * y = f` with `det2x2 a b c d ≠ 0` must equal… |
| [`L5448`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5448) | `mobius_compose_numerator_denominator` | **GL(2, K) Möbius Fractional Linear Composition**: Composing `T₁(z) = (a1 * z + b1) / (c1 * z + d1)` with `z = T₂(w) = (a2 * w + b2) / (c2 * w + d2)` equals… |
| [`L5585`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5585) | `nofFld_nof_finSum_mul` | Right scalar multiplication distributes into `nofFld_nof_finSum` over `[NonOrderedField K]`. |
| [`L5597`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5597) | `nofFld_nof_dot_comm` | Symmetry of the bilinear pairing `nofFld_nof_dot` over commutative `[NonOrderedField K]`. |
| [`L5602`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5602) | `nofFld_nof_dot_add_left` | Left additivity of `nofFld_nof_dot` over `[NonOrderedField K]`. |
| [`L5612`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5612) | `nofFld_nof_dot_add_right` | Right additivity of `nofFld_nof_dot` over `[NonOrderedField K]`. |
| [`L5622`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5622) | `nofFld_nof_dot_sub_left` | Left subtraction linearity of `nofFld_nof_dot` over `[NonOrderedField K]`. |
| [`L5632`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5632) | `nofFld_nof_dot_zero_right` | Pairing against an identically zero vector vanishes over `[NonOrderedField K]`. |
| [`L5642`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5642) | `nofFld_nof_divergence_add` | Linearity of discrete divergence under edge-flow superposition over `[NonOrderedField K]`. |
| [`L5663`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5663) | `nofFld_nof_coboundary_const_zero` | Potential gauge invariance: constant node potential lies in `ker(d⁰)` over `[NonOrderedField K]`. |
| [`L5671`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5671) | `nofFld_nof_finSum_divergence_zero` | **Order-Free Global Divergence Cancellation (`∑_v (∂₁ i)(v) = 0`)**: Every directed edge exits one source vertex and enters one destination vertex, so the sum… |
| [`L5691`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5691) | `nofFld_nof_emergent_global_charge_conservation` | **Order-Free Emergent Global Charge Conservation**: From local nodal inflow continuity (`dq_node v = - divergence G i v`) over any `[NonOrderedField K]`… |
| [`L5705`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5705) | `nofFld_nof_emergent_kcl` | **Order-Free Emergent KCL**: Local continuity combined with nodal Gauss neutrality (`dq_node v = 0`) forces `nofFld_nof_divergence G i v = 0` at every vertex… |
| [`L5715`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5715) | `nofFld_nof_discrete_green_gauss` | **Order-Free Discrete Green-Gauss Adjoint Identity (`⟨d⁰ phi, i⟩_E = ⟨phi, ∂₁ i⟩_V`)**: Proved purely via `nofFld_nof_finSum_comm` and… |
| [`L5749`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5749) | `nofFld_nof_emergent_faraday_tellegen` | **Order-Free Emergent Faraday-Tellegen Identity**: For any divergence-free 1-chain `i` (`∂₁ i = 0`) and Faraday edge decomposition `v = d⁰ phi - dPhi` over… |
| [`L5766`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5766) | `nofFld_nof_emergent_faraday_loop_law` | **Order-Free Emergent Faraday Cycle Law**: Around any closed 1-cycle `c` (`∂₁ c = 0`) over `[NonOrderedField K]` (including AC phasor magnetic-flux linkage… |
| [`L5779`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5779) | `nofFld_nof_pure_kvl_tellegen_orthogonality` | **Order-Free Pure KVL Tellegen Orthogonality**: Whenever `∂₁ i = 0` and `v = d⁰ phi` (zero non-exact inductive magnetic flux linkage `dPhi = 0`), `⟨v, i⟩ = 0`… |
| [`L5792`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5792) | `nofFld_nof_dot_eq_ordered_dot` | Exact conservativity bridge for bilinear pairing `nofFld_nof_dot` vs `dot` over `[OrderedField F]`. |
| [`L5797`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5797) | `nofFld_nof_divergence_eq_ordered_divergence` | Exact conservativity bridge for discrete divergence over `[OrderedField F]`. |
| [`L5803`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5803) | `nofFld_nof_coboundary_eq_ordered_coboundary` | Exact conservativity bridge for discrete coboundary over `[OrderedField F]`. |
| [`L5869`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5869) | `re_add` | — |
| [`L5871`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5871) | `im_add` | — |
| [`L5873`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5873) | `re_neg` | — |
| [`L5875`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5875) | `im_neg` | — |
| [`L5877`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5877) | `re_sub` | — |
| [`L5879`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5879) | `im_sub` | — |
| [`L5881`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5881) | `re_mul` | — |
| [`L5883`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5883) | `im_mul` | — |
| [`L5885`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5885) | `re_smul` | — |
| [`L5887`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5887) | `im_smul` | — |
| [`L5891`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5891) | `sub_def` | — |
| [`L5895`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5895) | `add_assoc` | — |
| [`L5899`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5899) | `add_comm` | — |
| [`L5903`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5903) | `zero_add` | — |
| [`L5907`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5907) | `add_zero` | — |
| [`L5911`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5911) | `neg_add_cancel` | — |
| [`L5915`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5915) | `add_neg_cancel` | — |
| [`L5919`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5919) | `mul_assoc` | — |
| [`L5923`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5923) | `mul_comm` | — |
| [`L5933`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5933) | `one_mul` | — |
| [`L5942`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5942) | `mul_one` | — |
| [`L5945`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5945) | `left_distrib` | — |
| [`L5956`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5956) | `right_distrib` | — |
| [`L5959`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5959) | `zero_ne_one` | — |
| [`L5966`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5966) | `neg_zero` | — |
| [`L5969`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5969) | `neg_neg` | — |
| [`L5973`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5973) | `mul_zero` | — |
| [`L5982`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5982) | `zero_mul` | — |
| [`L5985`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5985) | `mul_neg` | — |
| [`L5995`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5995) | `neg_mul` | — |
| [`L5998`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L5998) | `sub_self` | — |
| [`L6003`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6003) | `I_mul_I` | — |
| [`L6012`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6012) | `I_mul_I_add_one` | — |
| [`L6015`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6015) | `I_pow_three` | — |
| [`L6018`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6018) | `I_pow_four` | — |
| [`L6021`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6021) | `decomp_re_im` | — |
| [`L6033`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6033) | `ofReal_zero` | — |
| [`L6036`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6036) | `ofReal_one` | — |
| [`L6038`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6038) | `ofReal_add` | — |
| [`L6041`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6041) | `ofReal_neg` | — |
| [`L6044`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6044) | `ofReal_sub` | — |
| [`L6047`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6047) | `ofReal_mul` | — |
| [`L6056`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6056) | `ofReal_inj` | — |
| [`L6061`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6061) | `conj_zero` | — |
| [`L6064`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6064) | `conj_one` | — |
| [`L6067`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6067) | `conj_I` | — |
| [`L6070`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6070) | `conj_ofReal` | — |
| [`L6073`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6073) | `conj_conj` | — |
| [`L6076`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6076) | `conj_add` | — |
| [`L6079`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6079) | `conj_neg` | — |
| [`L6081`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6081) | `conj_sub` | — |
| [`L6084`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6084) | `conj_mul` | — |
| [`L6092`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6092) | `add_conj` | — |
| [`L6095`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6095) | `sub_conj` | — |
| [`L6124`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6124) | `shared_13_p05_I_ne_zero` | — |
| [`L6155`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6155) | `shared_296_p05_add_div` | — |
| [`L6159`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6159) | `_root_.AxiomaticCircuits.ord_mul_div_assoc` | — |
| [`L6163`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6163) | `_root_.AxiomaticCircuits.ord_neg_div` | — |
| [`L6167`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6167) | `_root_.AxiomaticCircuits.ord_div_self` | — |
| [`L6172`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6172) | `normSq_zero` | — |
| [`L6176`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6176) | `normSq_one` | — |
| [`L6180`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6180) | `normSq_I` | — |
| [`L6184`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6184) | `normSq_ofReal` | — |
| [`L6188`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6188) | `normSq_conj` | — |
| [`L6194`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6194) | `normSq_neg` | — |
| [`L6200`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6200) | `normSq_nonneg` | — |
| [`L6205`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6205) | `normSq_pos_of_ne_zero` | — |
| [`L6234`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6234) | `normSq_ne_zero_of_ne_zero` | — |
| [`L6237`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6237) | `normSq_eq_zero_iff` | — |
| [`L6283`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6283) | `mul_conj_eq_ofReal_normSq` | — |
| [`L6294`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6294) | `conj_mul_eq_ofReal_normSq` | — |
| [`L6299`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6299) | `normSq_mul` | **Brahmagupta–Fibonacci Identity**: `normSq (z * w) = normSq z * normSq w`. |
| [`L6313`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6313) | `div_def` | — |
| [`L6315`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6315) | `inv_eq_conj_smul_inv_normSq` | — |
| [`L6323`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6323) | `mul_inv_cancel` | — |
| [`L6346`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6346) | `inv_mul_cancel` | — |
| [`L6368`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6368) | `inv_zero` | — |
| [`L6375`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6375) | `inv_one` | — |
| [`L6378`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6378) | `inv_I` | — |
| [`L6388`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6388) | `inv_ofReal` | — |
| [`L6398`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6398) | `conj_inv` | — |
| [`L6405`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6405) | `normSq_inv` | — |
| [`L6418`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6418) | `inv_ne_zero` | — |
| [`L6424`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6424) | `inv_inv` | — |
| [`L6427`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6427) | `inv_neg` | — |
| [`L6434`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6434) | `inv_mul_distrib` | — |
| [`L6444`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6444) | `div_self` | — |
| [`L6447`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6447) | `div_one` | — |
| [`L6450`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6450) | `zero_div` | — |
| [`L6453`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6453) | `mul_div_cancel_left` | — |
| [`L6457`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6457) | `div_mul_cancel` | — |
| [`L6461`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6461) | `mul_div_cancel_right` | — |
| [`L6516`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6516) | `shared_485_p06_two_mul` | — |
| [`L6520`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6520) | `_root_.AxiomaticCircuits.ptSym_four_eq_two_add_two` | — |
| [`L6522`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6522) | `shared_252_p06_four_eq_two_mul_two` | — |
| [`L6526`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6526) | `shared_490_p06_sq_neg` | — |
| [`L6542`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6542) | `_root_.AxiomaticCircuits.mosfet_overdrive_diff` | — |
| [`L6562`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6562) | `shared_352_p06_sq_div_mul_sq` | — |
| [`L6569`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6569) | `_root_.AxiomaticCircuits.ord_div_add_div_same` | — |
| [`L6573`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6573) | `_root_.AxiomaticCircuits.ord_div_sub_div_same` | — |
| [`L6578`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6578) | `_root_.AxiomaticCircuits.ord_zero_div` | — |
| [`L6596`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6596) | `shared_480_p06_complex_neg_add` | — |
| [`L6672`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6672) | `nofFld_order_no_sum_of_squares_eq_neg_one_in_ordered_field` | **Theorem 6.1 (`nofFld_order_no_sum_of_squares_eq_neg_one_in_ordered_field`)**: Over any `[OrderedField K]`, no element `j : K` can satisfy… |
| [`L6685`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6685) | `nofFld_order_two_squares_sum_ne_neg_one_in_ordered_field` | **Theorem 6.2 (`nofFld_order_two_squares_sum_ne_neg_one_in_ordered_field`)**: Over any `[OrderedField K]`, no pair `a b : K` can satisfy… |
| [`L6699`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6699) | `nofFld_order_complex_ext_no_pointwise_compatible_ordered_field` | **Theorem 6.3 (`nofFld_order_complex_ext_no_pointwise_compatible_ordered_field`)**: For any `[OrderedField F]`, there does NOT exist any… |
| [`L6726`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6726) | `nofFld_order_complex_ext_no_compatible_ordered_field` | **Theorem 6.4 (`nofFld_order_complex_ext_no_compatible_ordered_field`)**: For any `[OrderedField F]`, there does NOT exist an… |
| [`L6772`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6772) | `nofFld_rlc_quad_underdamped_no_real_pole` | **Theorem 6.5 (`nofFld_rlc_quad_underdamped_no_real_pole`)**: For an underdamped `RLC` characteristic quadratic `P_real(s) = sq (s + alpha) + sq omega_d` over… |
| [`L6784`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6784) | `nofFld_rlc_quad_complex_poly_def` | **Theorem 6.6 (`nofFld_rlc_quad_complex_poly_def`)**: Definitional unfolding and real-axis completion-of-the-square embedding for `nofFld_rlc_quad_poly`… |
| [`L6805`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6805) | `nofFld_rlc_quad_negative_discriminant_and_no_embedded_real_root` | **Theorem 6.7 (`nofFld_rlc_quad_negative_discriminant_and_no_embedded_real_root`)**: In the underdamped regime `omega_d ≠ 0`, the quadratic discriminant… |
| [`L6845`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6845) | `nofFld_rlc_quad_vieta_sum_product_and_pole_separation` | **Theorem 6.8 (`nofFld_rlc_quad_vieta_sum_product_and_pole_separation`)**: Vieta's exact pole sum, pole product, imaginary pole separation, and distinctness… |
| [`L6905`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6905) | `nofFld_rlc_quad_conjugate_poles_factorization` | **Theorem 6.9 (`nofFld_rlc_quad_conjugate_poles_factorization`)**: Exact conjugate-pole linear factorization of the complex `RLC` characteristic quadratic… |
| [`L6926`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6926) | `nofFld_rlc_quad_both_conjugate_poles_are_exact_roots` | **Theorem 6.10 (`nofFld_rlc_quad_both_conjugate_poles_are_exact_roots`)**: Both `s_plus = ⟨-alpha, omega_d⟩` and `s_minus = ⟨-alpha, -omega_d⟩` are exact… |
| [`L6943`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L6943) | `nofFld_rlc_quad_resolvent_partial_fraction_decomposition` | **Theorem 6.11 (`nofFld_rlc_quad_resolvent_partial_fraction_decomposition`)**: When `omega_d ≠ 0`, the pole separation `s_plus - s_minus` is nonzero with… |
| [`L7009`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L7009) | `nofFld_rlc_quad_resolvent_exact_inverse_partial_fractions` | **Theorem 6.12 (`nofFld_rlc_quad_resolvent_exact_inverse_partial_fractions`)**: Away from the two conjugate poles (`s ≠ s_plus`, `s ≠ s_minus`) with… |
| [`L7065`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L7065) | `nofFld_rlc_quad_quality_factor_pole_angle_invariant` | **Theorem 6.13 (`nofFld_rlc_quad_quality_factor_pole_angle_invariant`)**: When `alpha > 0`, `omega_d > 0`, `omega_0 > 0`, and… |
| [`L7160`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L7160) | `shared_753_p07_mul_subC` | — |
| [`L7296`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L7296) | `nofFld_phasor_finSumC_re_im` | **Theorem 7.1 (`nofFld_phasor_finSumC_re_im`)**: Real and imaginary parts commute identically with `nofFld_phasor_finSumC`. |
| [`L7305`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L7305) | `nofFld_phasor_finSumC_conj` | **Theorem 7.2 (`nofFld_phasor_finSumC_conj`)**: Complex conjugation is an exact additive automorphism over finite phasor sums: `conj (∑_k f_k) = ∑_k conj(f_k)`. |
| [`L7313`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L7313) | `nofFld_phasor_finSumC_add_sub` | **Theorem 7.3 (`nofFld_phasor_finSumC_add_sub`)**: Exact additive and subtractive linearity of `nofFld_phasor_finSumC`. |
| [`L7324`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L7324) | `nofFld_phasor_finSumC_comm` | **Theorem 7.4 (`nofFld_phasor_finSumC_comm`)**: Double-sum Fubini commutation for complex phasor arrays over `Fin n × Fin m`. |
| [`L7350`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L7350) | `nofFld_phasor_divergenceC_coboundaryC_re_im` | **Theorem 7.5 (`nofFld_phasor_divergenceC_coboundaryC_re_im`)**: Complex phasor divergence and coboundary decompose cleanly into the real Module-4… |
| [`L7381`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L7381) | `nofFld_phasor_global_charge_conservationC` | **Theorem 7.6 (`nofFld_phasor_global_charge_conservationC`)**: For every complex branch phasor field `I_branch` on any `CircuitGraph V E`, the sum of complex… |
| [`L7412`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L7412) | `nofFld_phasor_conj_commutes_with_divergenceC` | **Theorem 7.7 (`nofFld_phasor_conj_commutes_with_divergenceC`)**: Complex conjugation commutes with the graph divergence operator `nofFld_phasor_divergenceC`… |
| [`L7426`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L7426) | `nofFld_phasor_kcl_conj_invariance` | **Theorem 7.8 (`nofFld_phasor_kcl_conj_invariance`)**: **Conjugate-Current KCL Invariance**: Whenever a complex phasor branch current `I_branch` satisfies KCL… |
| [`L7446`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L7446) | `nofFld_phasor_hermitian_dot_conj_symm` | **Theorem 7.9 (`nofFld_phasor_hermitian_dot_conj_symm`)**: Hermitian conjugate symmetry of the complex power inner product: `conj ⟨V, I⟩_H = ⟨I, V⟩_H`. |
| [`L7461`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L7461) | `nofFld_phasor_hermitian_green_gauss` | **Theorem 7.10 (`nofFld_phasor_hermitian_green_gauss`)**: **Sesquilinear Hermitian Discrete Green-Gauss Adjoint Identity**… |
| [`L7502`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L7502) | `nofFld_phasor_sesquilinear_tellegen_orthogonality` | **Theorem 7.11 (`nofFld_phasor_sesquilinear_tellegen_orthogonality`)**: **Sesquilinear Hermitian Tellegen's Theorem**: Whenever complex current phasors… |
| [`L7530`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L7530) | `nofFld_phasor_faraday_emf_tellegen` | **Theorem 7.12 (`nofFld_phasor_faraday_emf_tellegen`)**: **Complex Phasor Faraday-Tellegen Balance**: Under divergence-free KCL… |
| [`L7562`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L7562) | `nofFld_phasor_apparent_power_normSq_multiplicative` | **Theorem 7.13 (`nofFld_phasor_apparent_power_normSq_multiplicative`)**: **AC Power Triangle / Brahmagupta–Fibonacci Identity**: For any branch voltage phasor… |
| [`L7591`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L7591) | `nofFld_phasor_admittance_branch_complex_power` | **Theorem 7.14 (`nofFld_phasor_admittance_branch_complex_power`)**: For a linear AC admittance branch with parallel conductance `G_e`, capacitive susceptance… |
| [`L7616`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L7616) | `nofFld_phasor_impedance_branch_complex_power` | **Theorem 7.15 (`nofFld_phasor_impedance_branch_complex_power`)**: Dual series-impedance branch (`V_e = ⟨R_e, ω * L_e - X_Ce⟩ * I_e`) complex power… |
| [`L7642`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L7642) | `nofFld_phasor_complex_poynting_network_balance` | **Theorem 7.16 (`nofFld_phasor_complex_poynting_network_balance`)**: **Discrete Complex Poynting Active/Reactive Power Balance & Resonance Theorem**: On ANY… |
| [`L7721`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L7721) | `nofFld_phasor_impedance_poynting_network_balance` | **Theorem 7.17 (`nofFld_phasor_impedance_poynting_network_balance`)**: **Dual Series-Impedance Complex Poynting Balance & Resonance Theorem**: On ANY… |
| [`L7797`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L7797) | `nofFld_phasor_undriven_passive_conductive_extinction` | **Theorem 7.18 (`nofFld_phasor_undriven_passive_conductive_extinction`)**: **Emergent Undriven AC Dissipative Extinction**: In any undriven… |
| [`L7850`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L7850) | `nofFld_phasor_two_state_quasi_power_reciprocity` | **Theorem 7.19 (`nofFld_phasor_two_state_quasi_power_reciprocity`)**: **Cross-State Sesquilinear Tellegen Quasi-Power Identity**: For ANY two distinct complex… |
| [`L7909`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L7909) | `shared_284_p08_neg_lt_zero_of_pos` | — |
| [`L7914`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L7914) | `shared_692_p08_lt_zero_of_neg_pos` | — |
| [`L7930`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L7930) | `shared_898_p08_ne_zero_of_lt_zero` | — |
| [`L7990`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L7990) | `shared_507_p08_ofReal_ne_zero` | — |
| [`L8021`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L8021) | `nofFld_imm_conductance_susceptance_from_impedance` | **Theorem 8.1 (`nofFld_imm_conductance_susceptance_from_impedance`)**: Complex admittance decomposition `Y = Z⁻¹ = G + jB` with conductance… |
| [`L8031`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L8031) | `nofFld_imm_inv_involutive_and_normSq_reciprocal` | **Theorem 8.2 (`nofFld_imm_inv_involutive_and_normSq_reciprocal`)**: Total immittance duality `(Z⁻¹)⁻¹ = Z` across ALL `Z : ComplexExt F` (including `Z = 0`… |
| [`L8107`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L8107) | `nofFld_imm_strict_positive_real_inversion_iff` | **Theorem 8.3 (`nofFld_imm_strict_positive_real_inversion_iff`)**: Unconditional Brune strict positive-real passivity equivalence across complex inversion… |
| [`L8134`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L8134) | `nofFld_imm_nonneg_real_passivity_inversion_iff` | **Theorem 8.4 (`nofFld_imm_nonneg_real_passivity_inversion_iff`)**: Lossless & passive Brune boundary preservation for any nonzero impedance `Z ≠ 0`… |
| [`L8185`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L8185) | `nofFld_imm_reactance_susceptance_opposite_sign_iff` | **Theorem 8.5 (`nofFld_imm_reactance_susceptance_opposite_sign_iff`)**: Reactance-to-susceptance sign reversal for any nonzero complex impedance `Z ≠ 0`… |
| [`L8218`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L8218) | `nofFld_imm_parallel_sum_preserve_strict_passivity` | **Theorem 8.6 (`nofFld_imm_parallel_sum_preserve_strict_passivity`)**: Closure of Brune strict passivity under parallel connection: if `Re(Z1) > 0` and… |
| [`L8234`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L8234) | `nofFld_imm_parallel_product_over_sum_identity` | **Theorem 8.7 (`nofFld_imm_parallel_product_over_sum_identity`)**: Universal complex parallel product-over-sum law: whenever `Z1 ≠ 0`, `Z2 ≠ 0`, and… |
| [`L8256`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L8256) | `nofFld_imm_series_rlc_resonance_pure_real_iff` | **Theorem 8.8 (`nofFld_imm_series_rlc_resonance_pure_real_iff`)**: Series `RLC` complex resonance theorem: for `Z_ser = ⟨R, ω * L - 1 / (ω * C)⟩` with… |
| [`L8297`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L8297) | `nofFld_imm_parallel_rlc_tank_antiresonance_iff` | **Theorem 8.9 (`nofFld_imm_parallel_rlc_tank_antiresonance_iff`)**: Parallel `RLC` tank complex admittance & antiresonance duality: for shunt resistance… |
| [`L8360`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L8360) | `nofFld_imm_rl_rc_constant_resistance_zobel_twin` | **Theorem 8.10 (`nofFld_imm_rl_rc_constant_resistance_zobel_twin`)**: Complex Zobel constant-resistance parallel twin identity across all nonzero reactances… |
| [`L8398`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L8398) | `nofFld_imm_zobel_rl_rc_matched_all_frequency_network` | **Theorem 8.11 (`nofFld_imm_zobel_rl_rc_matched_all_frequency_network`)**: Physical matched `R-L \|\| R-C` Zobel bridge (`L = R² * C`): for EVERY angular… |
| [`L8435`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L8435) | `nofFld_imm_boucherot_lcl_complex_gyrator` | **Theorem 8.12 (`nofFld_imm_boucherot_lcl_complex_gyrator`)**: Symmetric resonant Boucherot `L-C-L` T-network constant-current source & complex gyrator: for… |
| [`L8560`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L8560) | `nofFld_imm_boucherot_lcl_witness_and_passivity` | **Theorem 8.13 (`nofFld_imm_boucherot_lcl_witness_and_passivity`)**: Constructive existence witness & Brune passivity preservation for the Boucherot `L-C-L`… |
| [`L8666`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L8666) | `shared_625_p09_two_mul_two` | — |
| [`L8671`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L8671) | `shared_nat_beq_refl` | — |
| [`L8676`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L8676) | `shared_30_p09_sub_neg` | — |
| [`L8679`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L8679) | `shared_411_p09_add_sub_add_right` | — |
| [`L8683`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L8683) | `shared_528_p09_diff_of_sq` | — |
| [`L8693`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L8693) | `shared_400_p09_sq_add_sub_sq_sub` | — |
| [`L8717`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L8717) | `shared_565_p09_sub_div` | — |
| [`L8722`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L8722) | `shared_294_p09_mul_div_assoc` | — |
| [`L8767`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L8767) | `shared_290_p09_mul_pos_iff_of_pos_left` | — |
| [`L8779`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L8779) | `shared_487_p09_mul_eq_zero_iff_of_pos_left` | — |
| [`L8792`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L8792) | `shared_393_p09_mul_neg_iff_of_pos_left` | — |
| [`L8928`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L8928) | `nofFld_smith_denom_pos_and_ne_zero_of_passive` | **Theorem 9.1 (`nofFld_smith_denom_pos_and_ne_zero_of_passive`)**: For strictly positive reference impedance `0 < Z0` and any passive load `0 ≤ Z.re`, the… |
| [`L8947`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L8947) | `nofFld_smith_normSq_diff_identity` | **Theorem 9.2 (`nofFld_smith_normSq_diff_identity`)**: Universal algebraic polarization identity across the Cayley numerator and denominator… |
| [`L8960`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L8960) | `nofFld_smith_normSq_gamma_eq_quotient` | **Theorem 9.3 (`nofFld_smith_normSq_gamma_eq_quotient`)**: Multiplicativity of `ComplexExt.normSq` across division yields exact quotient power scaling… |
| [`L8981`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L8981) | `nofFld_smith_one_sub_normSq_gamma_master_identity` | **Theorem 9.4 (`nofFld_smith_one_sub_normSq_gamma_master_identity`)**: **Master Smith-Chart Absorbed Power Identity**… |
| [`L9006`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L9006) | `nofFld_smith_passivity_unitarity_amplification_trichotomy_iff` | **Theorem 9.5 (`nofFld_smith_passivity_unitarity_amplification_trichotomy_iff`)**: **Exact 3-Way Bidirectional Smith-Chart Energy Trichotomy** (for `0 < Z0`… |
| [`L9060`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L9060) | `nofFld_smith_matched_open_short_reactance_special_cases` | **Theorem 9.6 (`nofFld_smith_matched_open_short_reactance_special_cases`)**: Exact cardinal landmarks on the Smith chart for `0 < Z0`: - Matched load `Z = Z₀`… |
| [`L9107`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L9107) | `nofFld_smith_conjugate_symmetry_and_admittance_negation` | **Theorem 9.7 (`nofFld_smith_conjugate_symmetry_and_admittance_negation`)**: Hermitian conjugate reflection symmetry `Γ(Z*) = Γ(Z)*` and exact `180°`… |
| [`L9207`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L9207) | `nofFld_smith_inverse_cayley_reconstruction` | **Theorem 9.8 (`nofFld_smith_inverse_cayley_reconstruction`)**: **Exact Bijective Inverse Cayley / Möbius Reconstruction**: For `Z0 ≠ 0` and `Z + Z₀ ≠ 0`… |
| [`L9257`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L9257) | `nofFld_smith_inverse_cayley_roundtrip_and_resistance_reactance` | **Theorem 9.9 (`nofFld_smith_inverse_cayley_roundtrip_and_resistance_reactance`)**… |
| [`L9360`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L9360) | `nofFld_smith_travelling_wave_scattering_and_power_balance` | **Theorem 9.10 (`nofFld_smith_travelling_wave_scattering_and_power_balance`)**: **1-Port Travelling-Wave Scattering & Kurokawa–Poynting Power Balance**: For… |
| [`L9533`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L9533) | `_root_.AxiomaticCircuits.ord_div_eq_div_mul_div` | — |
| [`L9540`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L9540) | `shared_458_p10_div_mul_cancel_right` | — |
| [`L9556`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L9556) | `shared_225_p10_div_lt_one` | — |
| [`L9567`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L9567) | `shared_429_p10_half_add_half` | — |
| [`L9571`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L9571) | `_root_.AxiomaticCircuits.shared_rhomb_one_sub_half` | — |
| [`L9588`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L9588) | `_root_.AxiomaticCircuits.shared_faultT_quarter_add_quarter` | — |
| [`L9648`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L9648) | `nofFld_bench_gaussian_pythagorean_inverses` | **Theorem 10.1 (`nofFld_bench_gaussian_pythagorean_inverses`)**: Closed-form Gaussian-rational `ℚ(i)` multiplicative inverses, two-sided unit cancellations… |
| [`L9727`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L9727) | `nofFld_bench_50ohm_rf_smith_chart_five_regimes` | **Theorem 10.2 (`nofFld_bench_50ohm_rf_smith_chart_five_regimes`)**: 50-Ohm RF Smith-chart scattering witness across all 5 passive/lossless/active regimes in… |
| [`L9905`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L9905) | `nofFld_bench_underdamped_rlc_complex_poles_witness` | **Theorem 10.3 (`nofFld_bench_underdamped_rlc_complex_poles_witness`)**: Underdamped series `RLC` characteristic polynomial `P(s) = s² + 6 s + 25` (`α = 3`… |
| [`L9979`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L9979) | `nofFld_bench_zobel_and_boucherot_ac_witness` | **Theorem 10.4 (`nofFld_bench_zobel_and_boucherot_ac_witness`)**: 50-Ohm Zobel constant-resistance `RL \|\| RC` compensator (`Z_RL = 50 + j 100 Ω`… |
| [`L10180`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L10180) | `nofFld_bench_three_branch_complex_phasor_tellegen_poynting_master_witness` | **Theorem 10.5 (`nofFld_bench_three_branch_complex_phasor_tellegen_poynting_master_witness`)**: Master 3-node, 2-loop, 4-branch AC complex phasor circuit… |
| [`L10385`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L10385) | `nofFld_bench_conjugate_impedance_max_power_transfer_witness` | **Theorem 10.6 (`nofFld_bench_conjugate_impedance_max_power_transfer_witness`)**: Gaussian-integer AC Maximum Power Transfer bench witness valid in EVERY… |
| [`L10482`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L10482) | `shared_492_w2_nofFld_real_parallelogram` | — |
| [`L10512`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L10512) | `nofFld_complex_parallelogram_identity` | Parallelogram identity on `ComplexExt F` (Brune power-wave energy orthogonality). |
| [`L10523`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L10523) | `nofFld_brune_parallel_re_numerator_identity` | Zero-division exact numerator identity for the real part of a parallel combination `Z1 \|\| Z2 = (Z1 * Z2) / (Z1 + Z2)` of complex impedances. |
| [`L10578`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L10578) | `nofFld_brune_parallel_passive_numerator_nonneg` | Parallel combination of two passive complex stock impedances preserves passivity in the exact Cayley/Brune numerator. |
| [`L10586`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L10586) | `nofFld_nonordered_sub_cubes` | Difference of cubes factorization in any `NonOrderedField K`. |
| [`L10622`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L10622) | `nofFld_series_rl_smith_loss_factor` | Direct series-RL stock component scattering identity bridging `OrderedField` component values `(R, X = ωL)` to the Smith chart power-loss factor `1 - \|Γ\|²`. |
| [`L10648`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L10648) | `shared_958_p01_lt_of_add_lt_add_left` | — |
| [`L10654`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L10654) | `shared_819_p01_add_lt_add_right` | — |
| [`L10661`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L10661) | `_root_.AxiomaticCircuits.ord_lt_of_lt_of_le` | — |
| [`L10669`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L10669) | `_root_.AxiomaticCircuits.ord_lt_of_le_of_lt` | — |
| [`L10677`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L10677) | `shared_196_p01_sub_pos_iff` | — |
| [`L10689`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L10689) | `shared_410_p01_sub_nonneg_iff` | — |
| [`L10707`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L10707) | `shared_5_p01_eq_zero_of_add_nonneg_eq_zero` | — |
| [`L10722`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L10722) | `shared_380_p01_mul_eq_zero_iff` | — |
| [`L10751`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L10751) | `shared_104_p01_sq_zero` | — |
| [`L10754`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L10754) | `shared_934_p01_sq_one` | — |
| [`L10757`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L10757) | `shared_119_p01_sq_mul` | — |
| [`L10762`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L10762) | `shared_446_p01_sq_eq_zero_iff` | — |
| [`L10783`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L10783) | `shared_874_p01_diff_mul_sum_eq_sq_sub_sq` | — |
| [`L10794`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L10794) | `shared_664_p01_add_sq` | — |
| [`L10805`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L10805) | `shared_645_p01_add_sq_sub_sub_sq` | — |
| [`L10844`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L10844) | `nofOsc_p01_ohmicPower2_nonneg` | Two-branch Ohmic dissipation is unconditionally non-negative for non-negative conductances. |
| [`L10850`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L10850) | `nofOsc_p01_ohmicPower2_pos_of_nonzero` | Two-branch Ohmic dissipation is strictly positive whenever `G1, G2 > 0` and any branch voltage is nonzero. |
| [`L10866`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L10866) | `nofOsc_p01_two_branch_ohmic_extinction_iff` | Exact 2-branch Ohmic extinction theorem: zero dissipation forces every branch voltage to vanish. |
| [`L10882`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L10882) | `nofOsc_p01_ohmicPower3_nonneg` | Three-branch Ohmic dissipation is non-negative for non-negative conductances `G1, G2, G3 ≥ 0`. |
| [`L10889`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L10889) | `nofOsc_p01_ohmicPower3_pos_of_nonzero` | Three-branch Ohmic dissipation is strictly positive whenever `G1, G2, G3 > 0` and any `v_k ≠ 0`. |
| [`L10912`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L10912) | `nofOsc_p01_three_branch_ohmic_extinction_iff` | Exact 3-branch Ohmic extinction equivalence: `P₃ = 0 ↔ v1 = 0 ∧ v2 = 0 ∧ v3 = 0`. |
| [`L10930`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L10930) | `nofOsc_p01_ohmicPower4_nonneg` | Four-branch Ohmic dissipation is non-negative for non-negative conductances `G1..G4 ≥ 0`. |
| [`L10938`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L10938) | `nofOsc_p01_ohmicPower4_pos_of_nonzero` | Four-branch Ohmic dissipation is strictly positive whenever `G1..G4 > 0` and any `v_k ≠ 0`. |
| [`L10967`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L10967) | `nofOsc_p01_four_branch_ohmic_extinction_iff` | Exact 4-branch Ohmic extinction equivalence: `P₄ = 0 ↔ v1 = 0 ∧ v2 = 0 ∧ v3 = 0 ∧ v4 = 0`. |
| [`L10987`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L10987) | `nofOsc_p01_isotropic_null_cone_impossibility` | OrderedField Isotropic Null-Cone Impossibility: no nonzero `(v1, v2)` satisfies `v1² + v2² = 0`. |
| [`L11011`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L11011) | `nofOsc_p01_sq_eq_sq_iff` | Constructive square-equality classification over `OrderedField F`: `sq a = sq b ↔ a = b ∨ a = -b`. |
| [`L11029`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L11029) | `nofOsc_p01_sq_eq_one_iff` | Unit-norm 1-DOF rigidity in `OrderedField F`: `sq a = 1 ↔ a = 1 ∨ a = -1`. |
| [`L11035`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L11035) | `nofOsc_p01_no_negative_one_square` | OrderedField imaginary-unit obstruction: no element `j : F` satisfies `sq j = -1`. |
| [`L11048`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L11048) | `nofOsc_p01_realOrbit_sq_invariant` | Exact norm-square invariance of `nofOsc_p01_realOrbit` under `sq lam = 1`. |
| [`L11057`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L11057) | `nofOsc_p01_realOrbit_period_two_of_unit_sq` | Every norm-preserving 1-DOF real orbit (`sq lam = 1`) has period dividing 2 (`x_{n+2} = x_n`). |
| [`L11064`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L11064) | `nofOsc_p01_realOrbit_freeze_or_sign_flip` | Dichotomy of norm-preserving 1-DOF real dynamics: either static freeze (`lam = 1`) or sign flip (`lam = -1`). |
| [`L11084`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L11084) | `nofOsc_p01_no_three_state_unit_realOrbit` | 1-DOF Real Multi-Phase Rotation No-Go: no unit-norm real multiplier generates `> 2` distinct orbit states. |
| [`L11112`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L11112) | `nofOsc_p01_rc_denom_pos_and_ne_zero` | For passive damping `alpha > 0`, the midpoint denominator `1 + alpha` is strictly positive and nonzero. |
| [`L11119`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L11119) | `nofOsc_p01_rcMidpointFactor_one_sub_sq_identity` | Exact constructive Cayley damping contraction identity: `1 - ((1 - α)/(1 + α))² = 4α / (1 + α)²`. |
| [`L11140`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L11140) | `nofOsc_p01_rcMidpointFactor_sq_bounds` | Strict midpoint contraction bounds: `0 ≤ ((1 - α)/(1 + α))² < 1` for every `α > 0`. |
| [`L11153`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L11153) | `nofOsc_p01_rcEnergy_single_step_balance` | Exact single-step energy-heat balance `E(x_n) - E(x_{n+1}) = ΔQ_n` for passive RC relaxation. |
| [`L11173`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L11173) | `nofOsc_p01_rcStepHeat_nonneg` | Non-negativity of per-step Ohmic heat `ΔQ_n ≥ 0` for `C ≥ 0` and `alpha > 0`. |
| [`L11183`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L11183) | `nofOsc_p01_rcEnergy_strict_step_decay` | Strict single-step energy decay `E(x_{n+1}) < E(x_n)` whenever `C > 0`, `α > 0`, and `x_n ≠ 0`. |
| [`L11197`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L11197) | `nofOsc_p01_rcEnergy_monotone_le_initial` | Monotone multi-step energy bound `E(x_n) ≤ E(x_0)` for all `n : Nat` when `C ≥ 0` and `α > 0`. |
| [`L11214`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L11214) | `nofOsc_p01_rcEnergy_telescoping_heat_conservation` | Telescoping `N`-step passive RC energy-heat identity `E(x_0) - E(x_N) = ∑_{k < N} ΔQ_k`. |
| [`L11234`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L11234) | `nofOsc_p01_rc_no_nonzero_periodic_orbit` | Passive RC Self-Sustaining Oscillation No-Go: no nonzero initial state `x0 ≠ 0` can ever recur. |
| [`L11277`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L11277) | `nofOsc_p01_sym2Discriminant_sum_of_squares` | Exact symmetric `2x2` discriminant sum-of-squares identity: `Δ = (a - d)² + 4 * c²`. |
| [`L11300`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L11300) | `nofOsc_p01_sym2Discriminant_nonneg_and_no_negative_modes` | Reciprocal `2x2` Complex-Mode No-Go: every symmetric `2x2` matrix has `Δ ≥ 0` and never `Δ < 0`. |
| [`L11309`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L11309) | `nofOsc_p01_sym2Discriminant_pos_of_asymmetric_or_coupled` | Strict discriminant positivity `Δ > 0` whenever `a ≠ d` or off-diagonal coupling `c ≠ 0`. |
| [`L11325`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L11325) | `nofOsc_p01_sym2Discriminant_eq_zero_iff` | Exact symmetric `2x2` discriminant degeneracy criterion: `Δ = 0 ↔ a = d ∧ c = 0`. |
| [`L11341`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L11341) | `nofOsc_p01_sym2QuadForm_completion_of_squares` | Constructive completion of squares: `a * (a x² + 2 c x y + d y²) = (a x + c y)² + (a d - c²) y²`. |
| [`L11376`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L11376) | `nofOsc_p01_sym2QuadForm_pos_definite` | Sylvester positive-definite `2x2` dissipation: `a > 0`, `a d - c² > 0`, `(x, y) ≠ (0, 0) → Q(x, y) > 0`. |
| [`L11486`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L11486) | `zero_ne_one` | Non-triviality `z0 ≠ z1` in `GF5`. |
| [`L11491`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L11491) | `sub_def` | Subtraction specification `a - b = a + (-b)` on `GF5`. |
| [`L11495`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L11495) | `div_def` | Division specification `a / b = a * inv b` on `GF5`. |
| [`L11499`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L11499) | `add_assoc` | Associativity of addition on `GF5`. |
| [`L11503`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L11503) | `add_comm` | Commutativity of addition on `GF5`. |
| [`L11507`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L11507) | `zero_add` | Left additive identity `z0 + a = a` on `GF5`. |
| [`L11511`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L11511) | `add_zero` | Right additive identity `a + z0 = a` on `GF5`. |
| [`L11515`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L11515) | `neg_add_cancel` | Left additive inverse `(-a) + a = z0` on `GF5`. |
| [`L11519`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L11519) | `add_neg_cancel` | Right additive inverse `a + (-a) = z0` on `GF5`. |
| [`L11523`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L11523) | `mul_assoc` | Associativity of multiplication on `GF5`. |
| [`L11527`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L11527) | `mul_comm` | Commutativity of multiplication on `GF5`. |
| [`L11531`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L11531) | `one_mul` | Left multiplicative identity `z1 * a = a` on `GF5`. |
| [`L11535`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L11535) | `mul_one` | Right multiplicative identity `a * z1 = a` on `GF5`. |
| [`L11539`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L11539) | `mul_inv_cancel` | Right multiplicative inverse `a * inv a = z1` for all `a ≠ z0` in `GF5`. |
| [`L11548`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L11548) | `inv_mul_cancel` | Left multiplicative inverse `inv a * a = z1` for all `a ≠ z0` in `GF5`. |
| [`L11557`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L11557) | `left_distrib` | Left distributivity `a * (b + c) = a * b + a * c` on `GF5`. |
| [`L11561`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L11561) | `right_distrib` | Right distributivity `(a + b) * c = a * c + b * c` on `GF5`. |
| [`L11738`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L11738) | `shared_198_p02_ordered_neg_one_lt_zero` | — |
| [`L11750`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L11750) | `nofOsc_p02_gf5_ofNat_eq` | **Theorem 2.1 (`nofOsc_p02_gf5_ofNat_eq`)**: The generic `NonOrderedField` numeric literals `(0 : GF5) .. (4 : GF5)` reduce definitionally (`rfl`) to… |
| [`L11761`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L11761) | `nofOsc_p02_gf5_fermat_little` | **Theorem 2.2 (`nofOsc_p02_gf5_fermat_little`)**: Fermat's Little Theorem on `GF5 = 𝔽₅`: every element satisfies `a⁵ = a`, and every non-zero element belongs… |
| [`L11780`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L11780) | `nofOsc_p02_gf5_char_five` | **Theorem 2.3 (`nofOsc_p02_gf5_char_five`)**: `GF5` has prime characteristic `5`: `1 + 1 + 1 + 1 + 1 = 0` (`z1 + z1 + z1 + z1 + z1 = z0`), and more generally… |
| [`L11790`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L11790) | `nofOsc_p02_gf5_no_compatible_strict_order` | **Theorem 2.4 (`nofOsc_p02_gf5_no_compatible_strict_order`)**: No relation `lt : GF5 → GF5 → Prop` can simultaneously satisfy `lt z0 z1`, irreflexivity… |
| [`L11810`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L11810) | `nofOsc_p02_gf5_no_ordered_field` | **Theorem 2.5 (`nofOsc_p02_gf5_no_ordered_field`)**: `GF5` admits **no** `OrderedField GF5` structure whatsoever (`OrderedField GF5 → False`), even without… |
| [`L11857`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L11857) | `nofOsc_p02_gf5_two_sq_eq_neg_one` | **Theorem 2.6 (`nofOsc_p02_gf5_two_sq_eq_neg_one`)**: In the scalar prime field `GF5`, `2² = 4 = -1` (`z2 * z2 = -z1`), providing a 1D scalar square root of… |
| [`L11865`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L11865) | `nofOsc_p02_gf5_three_sq_eq_neg_one` | **Theorem 2.7 (`nofOsc_p02_gf5_three_sq_eq_neg_one`)**: The conjugate element `3 = -2` (`z3 = -z2`) in `GF5` satisfies `3² = 4 = -1` (`z3 * z3 = -z1`)… |
| [`L11876`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L11876) | `nofOsc_p02_gf5_two_branch_isotropic_zero_loss` | **Theorem 2.8 (`nofOsc_p02_gf5_two_branch_isotropic_zero_loss`)**: **2-Branch Unit-Resistor Isotropic Zero-Loss Modes over `GF5`**: Across unit conductances… |
| [`L11905`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L11905) | `nofOsc_p02_gf5_five_branch_equal_current_ring_zero_loss` | **Theorem 2.9 (`nofOsc_p02_gf5_five_branch_equal_current_ring_zero_loss`)**: **5-Branch Equal-Current Isotropic Zero-Loss Ring over `GF5`**: Five unit… |
| [`L11944`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L11944) | `nofOsc_p02_gf5Oscillator_phase_steps` | **Theorem 2.10 (`nofOsc_p02_gf5Oscillator_phase_steps`)**: Exact 1-step, 2-step (half-cycle phase inversion `x_{n+2} = -x_n`), and 3-step (conjugate… |
| [`L11959`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L11959) | `nofOsc_p02_gf5Oscillator_period_four` | **Theorem 2.11 (`nofOsc_p02_gf5Oscillator_period_four`)**: **Exact Period-4 Recurrence by Induction on `n`**: Every trajectory of `nofOsc_p02_gf5Oscillator`… |
| [`L11975`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L11975) | `nofOsc_p02_gf5Oscillator_non_extinction_and_four_phase_distinct` | **Theorem 2.12 (`nofOsc_p02_gf5Oscillator_non_extinction_and_four_phase_distinct`)**: **Infinite-Horizon Non-Extinction & Full 4-Phase Distinctness**: For… |
| [`L12020`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L12020) | `nofOsc_p02_gf5Oscillator_zero_dc_four_quarter_sum` | **Theorem 2.13 (`nofOsc_p02_gf5Oscillator_zero_dc_four_quarter_sum`)**: **Zero DC Offset Across Every 4-Quarter Cycle**: Over any four consecutive steps… |
| [`L12038`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L12038) | `nofOsc_p02_ordered_field_1d_oscillation_obstruction` | **Theorem 2.14 (`nofOsc_p02_ordered_field_1d_oscillation_obstruction`)**: **Contrast Theorem — Structural Impossibility in 1D over Any `OrderedField F`**: In… |
| [`L12111`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L12111) | `nofOsc_p02_gf5SymplecticRotor_hamiltonian_and_isotropic_orbit` | **Theorem 2.15 (`nofOsc_p02_gf5SymplecticRotor_hamiltonian_and_isotropic_orbit`)**… |
| [`L12197`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L12197) | `shared_190_p03_nofOsc_nof_two_mul` | — |
| [`L12229`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L12229) | `nofOsc_p03_imag_ne_zero` | Any imaginary unit `j : K` satisfying `j * j = -1` in `[NonOrderedField K]` is strictly nonzero. |
| [`L12246`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L12246) | `nofOsc_p03_imag_neg_sq` | Conjugate imaginary symmetry: if `j * j = -1` in `[NonOrderedField K]`, then `(-j) * (-j) = -1`. |
| [`L12253`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L12253) | `nofOsc_p03_imag_pow_three_and_inv` | Third power and multiplicative inverse of an imaginary structure `j` (`j * j = -1`) in `K`: `j * (j * j) = -j`, `j * (-j) = 1`, and… |
| [`L12269`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L12269) | `nofOsc_p03_imag_pow_four` | Universal period-4 quadrature identity `j * (j * (j * j)) = 1` over any `[NonOrderedField K]`. |
| [`L12279`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L12279) | `nofOsc_p03_isotropic_quadrature_null_cone` | **Universal 2-Branch Isotropic Quadrature Null-Cone Mode**: For any `x : K` and imaginary structure `j * j = -1` in `[NonOrderedField K]`, setting… |
| [`L12297`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L12297) | `nofOsc_p03_isotropic_2x2_sym_admittance_eval` | **Universal `2 × 2` Symmetric Admittance Action on Isotropic Quadrature Mode `(x, j * x)`**: Evaluates both rows of `[[G, kappa], [kappa, G]]` and proves that… |
| [`L12351`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L12351) | `nofOsc_p03_isotropic_2x2_admittance_kappa_eq_jG` | **Universal Isotropic Admittance Eigenmode at Quadrature Coupling `kappa = j * G`**: Evaluated on `(x, j * x)` and on `(1, j)` when `kappa = j * G`, channel 1… |
| [`L12394`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L12394) | `nofOsc_p03_genCayley_conj_denom_factorization` | **Universal Non-Ordered Cayley Conjugate-Factor Product**: Over any `[NonOrderedField K]` with `j * j = -1`… |
| [`L12418`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L12418) | `nofOsc_p03_genCayley_step_and_unit_product` | **Universal Non-Ordered Cayley Step Balance & Unit-Norm Product (`genCayley(j, α) * genCayley(-j, α) = 1`)**: Over any `[NonOrderedField K]` with… |
| [`L12437`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L12437) | `nofOsc_p03_imag_linear_factor_mul` | Universal bilinear linear-factor multiplication over `[NonOrderedField K]` with `j * j = -1`… |
| [`L12461`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L12461) | `nofOsc_p03_ordered_field_1d_unit_sq_rigidity` | **1D `OrderedField F` Unit-Norm Rigidity Barrier**: In any `[OrderedField F]`, every 1-DOF unit-norm multiplier `sq lam = 1` is trapped in `{1, -1}`… |
| [`L12496`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L12496) | `nofOsc_p03_cayley_denom_normSq_pos_and_ne_zero` | **Unconditional Non-Vanishing of the Midpoint Cayley Denominator**: For ALL `alpha : F`, `normSq ⟨1, ±alpha⟩ = 1 + sq alpha`, `0 < 1 + sq alpha`… |
| [`L12515`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L12515) | `nofOsc_p03_cayleyFactor_eq_genCayley` | Exact polymorphism bridge: `nofOsc_p03_cayleyFactor alpha` specializes `nofOsc_p03_genCayley` to `K = ComplexExt F`, `j = ComplexExt.I`, and… |
| [`L12536`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L12536) | `nofOsc_p03_cayleyFactor_cartesian` | **Exact Cartesian Rational Parametrization of the Unit Circle (`nofOsc_p03_cayleyFactor_cartesian`)**… |
| [`L12577`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L12577) | `nofOsc_p03_cayleyFactor_normSq_eq_one` | **Exact Unit-Circle Norm Preservation (`\|cayleyFactor α\|² = 1`)**: For ALL `alpha : F`, `ComplexExt.normSq (nofOsc_p03_cayleyFactor alpha) = 1`. |
| [`L12593`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L12593) | `nofOsc_p03_cayleyFactor_im_ne_zero_of_ne_zero` | Non-vanishing quadrature sine projection: whenever `alpha ≠ 0`, `(nofOsc_p03_cayleyFactor alpha).im ≠ 0`. |
| [`L12610`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L12610) | `nofOsc_p03_cayleyFactor_nontrivial_rotation` | **Genuine Non-Trivial Continuous Rotation (Breaking 1D `OrderedField` `±1` Rigidity)**: For every nonzero `alpha : F`, `nofOsc_p03_cayleyFactor alpha` has… |
| [`L12620`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L12620) | `nofOsc_p03_cayleyFactor_landmarks` | Exact landmark unit-circle values of `nofOsc_p03_cayleyFactor`: `alpha = 0 ↦ 1`, `alpha = 1 ↦ I` (`+90°` quarter-wave step), and `alpha = -1 ↦ -I` (`-90°`). |
| [`L12649`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L12649) | `nofOsc_p03_cayleyFactor_injective` | **Injectivity of the 1-DOF Complex Cayley Parametrization**: `nofOsc_p03_cayleyFactor alpha = nofOsc_p03_cayleyFactor beta → alpha = beta`, certifying an… |
| [`L12669`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L12669) | `nofOsc_p03_cayleyFactor_conj_eq_neg` | **Conjugate Time-Reversal Duality**: `ComplexExt.conj (nofOsc_p03_cayleyFactor alpha) = nofOsc_p03_cayleyFactor (-alpha)`. |
| [`L12681`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L12681) | `nofOsc_p03_cayleyFactor_mul_neg_eq_one` | **Unitary Inverse Law (`cayleyFactor α * cayleyFactor (-α) = 1`)**: `nofOsc_p03_cayleyFactor (-alpha)` is the exact multiplicative inverse of… |
| [`L12696`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L12696) | `nofOsc_p03_cayleyFactor_group_composition` | **Exact Bilinear Frequency-Warping / Tangent-Addition Group Composition Law**: Whenever `1 - alpha * beta ≠ 0`, `cayleyFactor alpha * cayleyFactor beta`… |
| [`L12753`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L12753) | `nofOsc_p03_cayleyOrbit_step_balance` | **Implicit Midpoint Step Equation (`⟨1, -α⟩ z_{n+1} = ⟨1, α⟩ z_n`)**: Every step of `nofOsc_p03_cayleyOrbit` satisfies the exact implicit trapezoidal… |
| [`L12765`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L12765) | `nofOsc_p03_cayleyOrbit_midpoint_reactive_diff` | **Exact Trapezoidal Reactive State-Increment Identity**: At every step `n : Nat`, `z_{n+1} - z_n = ⟨0, alpha⟩ * (z_{n+1} + z_n)`. |
| [`L12811`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L12811) | `nofOsc_p03_pure_imag_hermitian_re_orthogonality` | **Pure-Imaginary Hermitian Quadrature Orthogonality**: For any `alpha : F` and `w : ComplexExt F`, `(conj w * (⟨0, alpha⟩ * w)).re = 0` and… |
| [`L12832`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L12832) | `nofOsc_p03_cayleyOrbit_zero_midpoint_real_work` | **Exact Midpoint Orthogonality & Zero Discrete Real Work**: At every step `n : Nat`, `(conj (z_{n+1} + z_n) * (z_{n+1} - z_n)).re = 0` (zero real work… |
| [`L12848`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L12848) | `nofOsc_p03_cayleyOrbit_normSq_invariant` | **All-Horizon Squared-Amplitude Invariance**: For ALL `n : Nat`, `ComplexExt.normSq (nofOsc_p03_cayleyOrbit alpha z0 n) = ComplexExt.normSq z0`. |
| [`L12860`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L12860) | `nofOsc_p03_cayleyOrbit_tankEnergy_conservation` | **All-Horizon Perpetual Tank Stored-Energy Conservation**: For ALL `n : Nat`… |
| [`L12870`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L12870) | `nofOsc_p03_cayleyOrbit_tankEnergy_pos` | **Strict All-Horizon Stored-Energy Positivity**: Whenever `0 < C` and `z0 ≠ ComplexExt.zero`, `0 < tankEnergy C (cayleyOrbit alpha z0 n)` holds strictly at… |
| [`L12881`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L12881) | `nofOsc_p03_cayleyOrbit_perpetual_nonstationary_motion` | **Perpetual Non-Extinction & Non-Trivial Continuous Phase Motion**: Whenever `z0 ≠ ComplexExt.zero` and `alpha ≠ 0`, at EVERY step `n : Nat`… |
| [`L12909`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L12909) | `nofOsc_p03_cayleyOrbit_time_reversal_step` | **Time-Reversal Orbit Reciprocity**: `nofOsc_p03_cayleyFactor (-alpha) * nofOsc_p03_cayleyOrbit alpha z0 (n + 1) = nofOsc_p03_cayleyOrbit alpha z0 n`. |
| [`L12923`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L12923) | `nofOsc_p03_cayleyOrbit_quarter_turn_period_four` | **Exact Quarter-Wave (`α = 1`) Period-4 Quadrature Limit Cycle**: At `alpha = 1`, `cayleyOrbit 1 z0` rotates by `+90°` (`I * ·`) each step and closes an exact… |
| [`L12968`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L12968) | `nofOsc_p04_dimerState_ext` | Componentwise extensionality for `nofOsc_p04_DimerState F`. |
| [`L12981`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L12981) | `shared_306_p04_lt_add_of_pos_right` | — |
| [`L12988`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L12988) | `shared_356_p04_sub_add_eq_F` | — |
| [`L12991`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L12991) | `_root_.AxiomaticCircuits.clarke_sub_sub_neg` | — |
| [`L12995`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L12995) | `shared_675_p04_sq_div_F` | — |
| [`L13090`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L13090) | `nofOsc_p04_parity_timeRev_involutive_and_comm` | Parity `P` and time-reversal `T` are each involutions and commute (`P ∘ T = T ∘ P`). |
| [`L13099`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L13099) | `nofOsc_p04_ptOp_involutive` | `PT` is an exact involution on `nofOsc_p04_DimerState F`: `PT(PT(s)) = s`. |
| [`L13104`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L13104) | `nofOsc_p04_ptOp_add` | Additive homomorphism of `PT`: `PT(s1 + s2) = PT(s1) + PT(s2)`. |
| [`L13109`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L13109) | `nofOsc_p04_ptOp_antilinear_scale` | Antilinear scalar conjugation law of `PT`: `PT(c • s) = conj(c) • PT(s)`. |
| [`L13122`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L13122) | `nofOsc_p04_dimerOp_linear` | Full `ComplexExt F`-linearity of the dimer operator `H(omega0, G, kappa)`. |
| [`L13159`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L13159) | `nofOsc_p04_dimerOp_pseudo_hermitian_and_non_hermitian` | Parity pseudo-Hermiticity `P(H(omega0, G, kappa)(P s)) = H(omega0, -G, kappa)(s) = H†(s)` and strict non-Hermiticity… |
| [`L13193`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L13193) | `nofOsc_p04_dimerOp_pt_covariance` | **Exact PT-Covariance Theorem**: `PT(H(s)) = H(PT(s))` for all `(omega0, G, kappa)` and `s`, mapping every eigenvector `H(s) = lam • s` to… |
| [`L13245`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L13245) | `nofOsc_p04_dimer_trace_and_det_pure_real` | Trace `2 * omega0` and determinant `omega0² + G² - kappa²` of `H(omega0, G, kappa)` are purely real. |
| [`L13266`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L13266) | `nofOsc_p04_charPoly_centered_quadratic_form` | **Centered Characteristic Polynomial Identity**: `det(lam * I - H(omega0, G, kappa)) = (lam - ⟨omega0, 0⟩)² - ⟨kappa² - G², 0⟩`. |
| [`L13315`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L13315) | `nofOsc_p04_euclid_denom_pos` | Strict positivity of `1 + sq r` in any `[OrderedField F]`. |
| [`L13320`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L13320) | `nofOsc_p04_euclid_pyth_identity` | Exact Euclid–Weierstrass Pythagorean identity over ANY `[OrderedField F]` with **ZERO** postulate: `sq s = sq (euclidG s r) + sq (euclidOmega s r)`. |
| [`L13369`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L13369) | `nofOsc_p04_euclid_pos_bounds` | Strict positivity of Euclid–Weierstrass `(euclidG s r, euclidOmega s r)` for `0 < s, 0 < r < 1`. |
| [`L13387`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L13387) | `nofOsc_p04_unbroken_regime_coupling_bounds` | Strong-coupling threshold bounds derived bottom-up from Euclid–Weierstrass `(kappa, r)` (`0 < kappa`, `0 < r < 1`). |
| [`L13405`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L13405) | `nofOsc_p04_unbroken_eigenvalues_real_distinct_and_roots` | Unbroken PT eigenvalues `omega0 ± Omega` derived bottom-up for ALL `(omega0, kappa, r)` (ZERO `h_pyth`!). |
| [`L13455`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L13455) | `nofOsc_p04_unbroken_eigVecPlus_equation` | Exact upper unbroken-mode eigenvalue equation `H(v_+) = lam_+ • v_+` derived bottom-up (ZERO `h_pyth`!). |
| [`L13493`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L13493) | `nofOsc_p04_unbroken_eigVecMinus_equation` | Exact lower unbroken-mode eigenvalue equation `H(v_-) = lam_- • v_-` derived bottom-up (ZERO `h_pyth`!). |
| [`L13531`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L13531) | `nofOsc_p04_unbroken_pt_unit_phase_symmetry_plus` | Unbroken PT-Symmetry of Upper Eigenvector `v_+` derived bottom-up (ZERO `h_pyth`!). |
| [`L13571`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L13571) | `nofOsc_p04_unbroken_pt_unit_phase_symmetry_minus` | Unbroken PT-Symmetry of Lower Eigenvector `v_-` derived bottom-up (ZERO `h_pyth`!). |
| [`L13618`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L13618) | `nofOsc_p04_emergent_eigenstate_poynting_power_laws` | **Emergent Eigenstate Node & Dimer Poynting Power Laws** (zero conservation postulated!): From `H(omega0, G, kappa)(s) = ⟨omega, sigma⟩ • s` alone, active… |
| [`L13666`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L13666) | `nofOsc_p04_real_eigenfrequency_lossless_power_forwarding` | For ANY real-frequency eigenstate `H(s) = ⟨omega, 0⟩ • s`, `supplyPower = couplingFlux = loadPower`. |
| [`L13678`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L13678) | `nofOsc_p04_power_observables_amplitude_scaling` | Homogeneous quadratic amplitude scaling of `loadPower`, `supplyPower`, and `couplingFlux`. |
| [`L13711`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L13711) | `nofOsc_p04_unbroken_equal_modal_tank_energy` | **Distance-Independent Equal Modal Tank Energy** derived bottom-up (ZERO `h_pyth`!). |
| [`L13761`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L13761) | `nofOsc_p04_unbroken_positive_power_delivery_plus` | **Continuous Positive Load Power Delivery & Exact Balance on Upper Mode `v_+`** (ZERO `h_pyth`!). |
| [`L13791`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L13791) | `nofOsc_p04_unbroken_positive_power_delivery_minus` | **Continuous Positive Load Power Delivery & Exact Balance on Lower Mode `v_-`** (ZERO `h_pyth`!). |
| [`L13836`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L13836) | `nofOsc_p04_ep_eigenvalue_and_eigenvector_coalescence` | **Exceptional Point (`kappa = G`, `Omega = 0`) Coalescence**. |
| [`L13873`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L13873) | `nofOsc_p04_ep_isotropic_null_cone_and_ordered_impossibility` | **Exceptional Point Non-Ordered Isotropic Null-Cone Coalescence**: `(1, i)` satisfies `z1 ≠ 0`, `z2 ≠ 0`, and `z1² + z2² = 0`, impossible in any… |
| [`L13932`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L13932) | `nofOsc_p04_ep_jordan_index_two_nilpotency` | **Defective Index-2 Jordan Nilpotency at the Exceptional Point (`kappa = G`)**: `N(s) = (N(s).z1) • (1, i)` and `N(N(s)) = (0, 0)` for ALL `s`, while… |
| [`L14009`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L14009) | `nofOsc_p04_broken_pt_eigenequations` | **Broken-PT Weak-Coupling / High-Gain Eigenstructure (`sq G = sq kappa + sq gamma`)**. |
| [`L14100`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L14100) | `nofOsc_p04_broken_pt_mode_swap_symmetry` | **Broken-PT Mode-Swap Symmetry**: `PT` exchanges `w_grow` and `w_decay`. |
| [`L14142`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L14142) | `nofOsc_p04_broken_pt_active_dominance_and_self_start` | **Broken-PT Active-Tank Dominance & Spontaneous Self-Start Inequality**. |
| [`L14232`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L14232) | `nofOsc_p04_saturating_gain_autonomous_pt_lock` | **Autonomous Nonlinear Gain-Saturation Transition to Unbroken PT Lock** (ZERO `h_pyth`!). |
| [`L14289`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L14289) | `nofOsc_p04_bottom_up_unbroken_pt_lock_without_pyth_postulate` | Complete bottom-up unbroken PT-dimer autonomous lock theorem over ANY `[OrderedField F]` with **ZERO** `h_pyth` assumption! |
| [`L14330`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L14330) | `nofOsc_p04_dual_pythagorean_harvester_bench_witness` | **Dual Pythagorean `(5, 12, 13) → (3, 4, 5)` Wireless Power Harvester Bench Witness** at fixed coil coupling `kappa = 5` in EVERY `[OrderedField F]` (derived… |
| [`L14491`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L14491) | `shared_511_p05_mul_two` | — |
| [`L14497`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L14497) | `_root_.AxiomaticCircuits.efuse_sub_nonneg_of_le` | — |
| [`L14502`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L14502) | `_root_.AxiomaticCircuits.efuse_le_of_sub_nonneg` | — |
| [`L14513`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L14513) | `shared_375_p05_mul_neg_of_pos_of_neg` | — |
| [`L14521`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L14521) | `shared_715_p05_div_nonneg` | — |
| [`L14526`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L14526) | `_root_.AxiomaticCircuits.clarke_sub_sub_eq_sub_add` | — |
| [`L14534`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L14534) | `shared_556_p05_one_lt_sq_of_one_lt` | — |
| [`L14629`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L14629) | `nofOsc_p05_complex_power_re_balance` | Exact active complex power balance: `Re(conj(z) * I(z)) = P_coil(z) + P_load(z) - P_pump(z)`. |
| [`L14642`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L14642) | `nofOsc_p05_complex_power_im_reactive` | Exact reactive complex power identity: `Im(conj(z) * I(z)) = omega0 * \|z\|²`. |
| [`L14649`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L14649) | `nofOsc_p05_passive_loss_and_load_power_pos` | Non-negativity of coil loss and strict positivity of harvested load power on any nonzero phasor. |
| [`L14670`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L14670) | `nofOsc_p05_netDampingG_factor_limitCycle` | Exact Stuart–Landau conductance factorization: for `beta ≠ 0`, `G_net(z) = beta * (\|z\|² - R_*)`. |
| [`L14679`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L14679) | `nofOsc_p05_subthreshold_strict_damping_extinction` | **Sub-Threshold Extinction**: when `G0 ≤ Gcoil + Gload` and `beta > 0`, every nonzero state suffers strictly positive net damping conductance and strictly… |
| [`L14702`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L14702) | `nofOsc_p05_subthreshold_no_nonzero_limit_cycle` | **Sub-Threshold No-Oscillation Uniqueness**: below threshold (`G0 ≤ Gcoil + Gload`, `beta > 0`), active power balance vanishes if and only if `z = 0` (no… |
| [`L14733`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L14733) | `nofOsc_p05_superthreshold_limitCycleNormSq_pos` | **Super-Threshold Limit-Cycle Radius Positivity**: when `Gcoil + Gload < G0` and `beta > 0`, `0 < nofOsc_p05_limitCycleNormSq p`. |
| [`L14745`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L14745) | `nofOsc_p05_seed_self_start_amplification` | **Microvolt Seed Self-Start Amplification**: for any nonzero seed `z ≠ 0` inside the limit cycle (`\|z\|² < R_*`, `beta > 0`), net damping conductance is… |
| [`L14775`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L14775) | `nofOsc_p05_high_amplitude_saturation_damping` | **High-Amplitude Cubic Saturation Bounding**: above the limit-cycle amplitude (`R_* < \|z\|²`, `beta > 0`), net damping conductance becomes strictly positive… |
| [`L14794`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L14794) | `nofOsc_p05_limit_cycle_circle_iff` | **Exact Limit-Cycle Circle Characterization**: for any nonzero complex state `z ≠ 0` and `beta > 0`, active power balance vanishes (`Re(conj(z) * I(z)) = 0`)… |
| [`L14816`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L14816) | `nofOsc_p05_limit_cycle_pure_reactive_equilibrium` | **Purely Reactive Limit-Cycle Dynamics & Exact Power Equilibrium**: on the limit-cycle circle `\|z\|² = R_*`, net damping vanishes, tank current reduces to… |
| [`L14840`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L14840) | `nofOsc_p05_limit_cycle_nonzero_ac_current` | **Perpetual Nonzero AC Oscillation (Non-Static-Latch Theorem)**: on the super-threshold limit cycle (`Gcoil + Gload < G0`, `beta > 0`) with nonzero resonant… |
| [`L14874`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L14874) | `nofOsc_p05_u1_phase_gauge_invariance` | **$U(1)$ Phase-Gauge Invariance & Current Equivariance**: multiplying `z` by any unit-norm complex phase factor `u` (`\|u\|² = 1`) preserves `\|u * z\|²`… |
| [`L14898`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L14898) | `nofOsc_p05_limit_cycle_u1_orbit_invariance` | **Limit-Cycle $U(1)$ Orbit Invariance**: if `\|z\|² = R_*` and `\|u\|² = 1`, then `\|u * z\|² = R_*` and `P_load(u * z) = P_load(z)`. |
| [`L14911`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L14911) | `nofOsc_p05_cayley_phase_unit_norm_and_orbit_invariance` | **Cayley Unit-Circle Phase Rotation & Limit-Cycle Orbit Preservation**: for every `tau : F`, `nofOsc_p05_cayleyPhaseStep tau` has exact unit norm… |
| [`L14969`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L14969) | `nofOsc_p05_harvestedLoadPower_on_limit_cycle_eq_steadyLoadPower` | On the limit-cycle manifold `\|z\|² = R_*`, instantaneous harvested load power equals `nofOsc_p05_steadyLoadPower p.G0 p.Gcoil p.beta p.Gload`. |
| [`L14980`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L14980) | `nofOsc_p05_steadyLoadPower_pos` | Strictly positive steady-state self-sustaining useful load power inside the active window `0 < Gload` and `Gcoil + Gload < G0` (`beta > 0`). |
| [`L14989`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L14989) | `nofOsc_p05_optimalLoadG_admissible_superthreshold` | When `Gcoil < G0`, the optimal load `Gload* = (G0 - Gcoil) / 2` is strictly positive and strictly inside the self-starting super-threshold operating window… |
| [`L15014`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L15014) | `nofOsc_p05_completion_of_squares_load_power_identity` | **Exact Completion-of-Squares Load-Matching Optimality Identity**: `P_max(G0, Gcoil, beta) - P_load(G0, Gcoil, beta, Gload) = (Gload - Gload*)² / beta`. |
| [`L15090`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L15090) | `nofOsc_p05_steadyLoadPower_le_max` | **Global Harvested Power Upper Bound**: for EVERY `Gload : F` (with `beta > 0`), `steadyLoadPower ≤ maxSteadyLoadPower`. |
| [`L15100`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L15100) | `nofOsc_p05_steadyLoadPower_lt_max_of_ne_optimal` | **Strict Sub-Optimality of Any Mismatched Load**: for `beta > 0` and `Gload ≠ optimalLoadG G0 Gcoil`, `steadyLoadPower < maxSteadyLoadPower`. |
| [`L15113`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L15113) | `nofOsc_p05_maxSteadyLoadPower_attained_and_pos` | **Exact Maximum Power Attainment & Strict Peak Positivity**: `Gload* = (G0 - Gcoil) / 2` attains `maxSteadyLoadPower`, strictly positive when `Gcoil < G0` and… |
| [`L15136`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L15136) | `nofOsc_p05_optimal_load_efficiency_formula` | **Matched-Load Tank Partition Efficiency Law**: at optimal load `Gload* = (G0 - Gcoil) / 2` (with `0 ≤ Gcoil < G0`), the fraction of total tank dissipation… |
| [`L15182`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L15182) | `nofOsc_p05_riccatiEnvelopeStep_denom_gt_one_and_pos` | Unconditional denominator bound `1 < 1 + gamma * R` and strict positivity preservation `0 < R_{n+1}`. |
| [`L15201`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L15201) | `nofOsc_p05_riccatiEnvelopeStep_fixed_point` | Exact limit-cycle radial fixed point: `riccatiEnvelopeStep gamma R_* R_* = R_*`. |
| [`L15212`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L15212) | `nofOsc_p05_riccatiEnvelopeStep_contraction_identity` | **Exact Discrete Riccati Contraction Identity**: `R_{n+1} - R_* = (R_n - R_*) / (1 + gamma * R_n)`. |
| [`L15259`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L15259) | `nofOsc_p05_riccatiEnvelopeStep_monotone_seed_growth` | **Strict Monotone Seed Growth Without Overshoot**: from ANY micro-seed `0 < R < R_*`, `R < riccatiEnvelopeStep gamma R_* R < R_*`. |
| [`L15283`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L15283) | `nofOsc_p05_riccatiEnvelopeStep_monotone_overshoot_damping` | **Strict Monotone High-Amplitude Damping Without Undershoot**: from ANY overshoot `R_* < R` (`0 < R_*`), `R_* < riccatiEnvelopeStep gamma R_* R < R`. |
| [`L15310`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L15310) | `nofOsc_p05_riccatiEnvelopeStep_sq_error_lyapunov_strict_decrease` | **Strict Squared-Error Lyapunov Contraction**: for every `R > 0` with `R ≠ R_*` (`gamma > 0`), `sq (riccatiEnvelopeStep gamma R_* R - R_*) < sq (R - R_*)`. |
| [`L15345`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L15345) | `nofOsc_p05_riccatiEnvelopeIter_pos_and_lyapunov_nonincreasing` | **Multi-Step Discrete Trajectory Positivity & Global Lyapunov Monotonicity**: for all `n : Nat`, starting from any `R0 > 0` (`gamma > 0, R_* > 0`), `0 < R_n`… |
| [`L15381`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L15381) | `nofOsc_p05_riccati_cayley_coupled_step_invariants` | **Coupled `ComplexExt F` Radial-Scaling + Cayley Phase-Step Synthesis**: scaling a Cayley-rotated state `z' = smul alpha (cayleyPhaseStep tau * z)` updates… |
| [`L15423`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L15423) | `nofOsc_p05_cots_cross_coupled_harvester_witness` | **Concrete Matched Cross-Coupled Harvester Benchmark Witness (`G0=4, Gcoil=2, Gload=1, beta=1, omega0=2`)**: verifies over any `[OrderedField F]` that… |
| [`L15499`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L15499) | `shared_601_p06_nofOsc_sq_add` | — |
| [`L15510`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L15510) | `shared_698_p06_nofOsc_sq_sub` | — |
| [`L15533`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L15533) | `shared_58_p06_nofOsc_sub_pos_iff` | — |
| [`L15546`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L15546) | `shared_48_p06_nofOsc_neg_lt_zero_iff` | — |
| [`L15580`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L15580) | `_root_.AxiomaticCircuits.invCpl_div_mul_eq_mul_div` | — |
| [`L15585`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L15585) | `shared_117_p06_nofOsc_eq_zero_of_two_mul_eq_zero` | — |
| [`L15767`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L15767) | `nofOsc_p06_galois_conj_field_automorphism` | **Theorem 6.1 (`nofOsc_p06_galois_conj_field_automorphism`)**: `ComplexExt.conj` is a complete involutive `F`-algebra field automorphism on `ComplexExt F`… |
| [`L15787`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L15787) | `nofOsc_p06_galois_conj_fixed_iff_im_zero_and_ofReal` | **Theorem 6.2 (`nofOsc_p06_galois_conj_fixed_iff_im_zero_and_ofReal`)**: The Galois-fixed subfield `{z : ComplexExt F \| conj z = z}` is precisely the… |
| [`L15818`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L15818) | `nofOsc_p06_galois_conj_anti_fixed_iff_re_zero` | **Theorem 6.3 (`nofOsc_p06_galois_conj_anti_fixed_iff_re_zero`)**: The `-1` eigenspace of the Galois involution (`conj z = -z`) is precisely the… |
| [`L15839`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L15839) | `nofOsc_p06_galois_conj_strictly_nontrivial` | **Theorem 6.4 (`nofOsc_p06_galois_conj_strictly_nontrivial`)**: `ComplexExt.conj` is strictly non-trivial on `ComplexExt F`: `conj I = -I ≠ I`, and… |
| [`L15864`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L15864) | `nofOsc_p06_ordered_field_endo_fixes_prime_rationals_and_nonneg_squares` | **Theorem 6.5 (`nofOsc_p06_ordered_field_endo_fixes_prime_rationals_and_nonneg_squares`)**: In any 1D `[OrderedField F]`, every unital ring endomorphism… |
| [`L15904`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L15904) | `nofOsc_p06_real_1d_scalar_admittance_no_quadrature_splitting` | **Theorem 6.6 (`nofOsc_p06_real_1d_scalar_admittance_no_quadrature_splitting`)**: Impossibility of squeezed-quadrature splitting in a 1D real… |
| [`L15945`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L15945) | `nofOsc_p06_u1_rotation_invariance_vs_antilinear_pump_sign_flip` | **Theorem 6.7 (`nofOsc_p06_u1_rotation_invariance_vs_antilinear_pump_sign_flip`)**: Over `ComplexExt F`, complex-linear admittance power… |
| [`L16001`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L16001) | `nofOsc_p06_paramCurrent_re_im_and_real_linearity` | **Theorem 6.8 (`nofOsc_p06_paramCurrent_re_im_and_real_linearity`)**: Explicit real/imaginary coordinates and `F`-linear structure of the antilinear… |
| [`L16054`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L16054) | `nofOsc_p06_paramCurrent_resonant_squeezed_eigenquadratures` | **Theorem 6.9 (`nofOsc_p06_paramCurrent_resonant_squeezed_eigenquadratures`)**: At resonance (`B = 0`), `ampPhasor a = ⟨a, a⟩` and `dampPhasor a = ⟨a, -a⟩`… |
| [`L16096`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L16096) | `nofOsc_p06_paramAbsorbedPower_conj_symmetry_and_coordinate_formula` | **Theorem 6.10 (`nofOsc_p06_paramAbsorbedPower_conj_symmetry_and_coordinate_formula`)**: Conjugate convention invariance… |
| [`L16141`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L16141) | `nofOsc_p06_paramAbsorbedPower_detuning_invariance` | **Theorem 6.11 (`nofOsc_p06_paramAbsorbedPower_detuning_invariance`)**: Reactive detuning `B` does zero net active work: both `nofOsc_p06_paramAbsorbedPower`… |
| [`L16156`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L16156) | `nofOsc_p06_squeezed_quadrature_power_identity_scaled` | **Theorem 6.12 (`nofOsc_p06_squeezed_quadrature_power_identity_scaled`)**: Master scaled squeezed-quadrature power decomposition… |
| [`L16187`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L16187) | `nofOsc_p06_squeezed_quadrature_power_identity_unscaled` | **Theorem 6.13 (`nofOsc_p06_squeezed_quadrature_power_identity_unscaled`)**: Unscaled squeezed-quadrature decomposition of absorbed and outward-generated… |
| [`L16206`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L16206) | `nofOsc_p06_quadrature_phasors_exact_power_formulas` | **Theorem 6.14 (`nofOsc_p06_quadrature_phasors_exact_power_formulas`)**: Exact closed-form powers along the `+45°` amplifying quadrature… |
| [`L16250`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L16250) | `nofOsc_p06_subthreshold_strict_passivity` | **Theorem 6.15 (`nofOsc_p06_subthreshold_strict_passivity`)**: **Regime 1 (Sub-threshold Passivity `eta < G`)**: When `0 < G`, `0 ≤ eta`, and `eta < G`, every… |
| [`L16287`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L16287) | `nofOsc_p06_critical_threshold_nonneg_and_squeezed_null_line_iff` | **Theorem 6.16 (`nofOsc_p06_critical_threshold_nonneg_and_squeezed_null_line_iff`)**: **Regime 2 (Critical Squeezing Threshold `eta = G`)**: For `0 < G`… |
| [`L16320`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L16320) | `nofOsc_p06_superthreshold_amplifying_quadrature_positive_generation` | **Theorem 6.17 (`nofOsc_p06_superthreshold_amplifying_quadrature_positive_generation`)**: **Regime 3a (Super-threshold Active Power Generation `G < eta`)**… |
| [`L16342`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L16342) | `nofOsc_p06_superthreshold_damping_quadrature_positive_dissipation` | **Theorem 6.18 (`nofOsc_p06_superthreshold_damping_quadrature_positive_dissipation`)**: **Regime 3b (Orthogonal `-45°` Quadrature De-Amplification)**… |
| [`L16356`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L16356) | `nofOsc_p06_active_power_generation_iff_pump_exceeds_loss` | **Theorem 6.19 (`nofOsc_p06_active_power_generation_iff_pump_exceeds_loss`)**: **Sharp Parametric Active Power Generation Criterion (`iff`)**: For `0 < G` and… |
| [`L16404`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L16404) | `nofOsc_p06_fixed_norm_maximum_generated_power_bound` | **Theorem 6.20 (`nofOsc_p06_fixed_norm_maximum_generated_power_bound`)**: Variational optimality of the `+45°` squeezed quadrature: for ANY… |
| [`L16434`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L16434) | `nofOsc_p06_paramCurrent_adjugate_arnoldDet_identity` | **Theorem 6.21 (`nofOsc_p06_paramCurrent_adjugate_arnoldDet_identity`)**: Exact two-sided antilinear adjugate factorization of `nofOsc_p06_paramCurrent`… |
| [`L16492`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L16492) | `nofOsc_p06_inside_arnold_stability_unique_zero_equilibrium` | **Theorem 6.22 (`nofOsc_p06_inside_arnold_stability_unique_zero_equilibrium`)**: Whenever `sq eta < sq G + sq B` (strictly outside the Arnold instability… |
| [`L16541`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L16541) | `nofOsc_p06_arnold_tongue_boundary_nonzero_stationary_oscillator` | **Theorem 6.23 (`nofOsc_p06_arnold_tongue_boundary_nonzero_stationary_oscillator`)**: On the **Arnold-Tongue Parametric Resonance Boundary**… |
| [`L16571`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L16571) | `nofOsc_p06_arnold_boundary_pump_dissipation_exact_power_balance` | **Theorem 6.24 (`nofOsc_p06_arnold_boundary_pump_dissipation_exact_power_balance`)**: In the stationary Arnold-tongue boundary mode `V_osc = ⟨B + eta, G⟩`… |
| [`L16598`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L16598) | `nofOsc_p06_wave_port_reflected_power_gain_master_identity` | **Theorem 6.25 (`nofOsc_p06_wave_port_reflected_power_gain_master_identity`)**: Universal transmission-line wave-port power conservation: for ANY incident… |
| [`L16639`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L16639) | `nofOsc_p06_phase_conjugate_scattering_solution` | **Theorem 6.26 (`nofOsc_p06_phase_conjugate_scattering_solution`)**: Exact resonant (`B = 0`) two-mode direct + phase-conjugate wave-scattering solution… |
| [`L16801`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L16801) | `nofOsc_p06_lossless_varactor_bogoliubov_su11_unitarity` | **Theorem 6.27 (`nofOsc_p06_lossless_varactor_bogoliubov_su11_unitarity`)**: Bogoliubov / Manley–Rowe `SU(1,1)` two-mode squeezing unitarity for a lossless… |
| [`L16882`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L16882) | `nofOsc_p06_squeezed_quadrature_reflection_eigenmode_formula` | **Theorem 6.28 (`nofOsc_p06_squeezed_quadrature_reflection_eigenmode_formula`)**: Along the `+45°` squeezed incident wave `a_in = ampPhasor u = ⟨u, u⟩`… |
| [`L16948`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L16948) | `nofOsc_p06_over_unity_parametric_reflection_power_gain` | **Theorem 6.29 (`nofOsc_p06_over_unity_parametric_reflection_power_gain`)**: **Strict Over-Unity Parametric Reflection Power Gain**: When `0 < G0`, `G < eta`… |
| [`L17004`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L17004) | `nofOsc_p06_gaussian_rational_arnold_and_over_unity_bench_witness` | **Theorem 6.30 (`nofOsc_p06_gaussian_rational_arnold_and_over_unity_bench_witness`)**: Concrete Gaussian-rational bench witnesses valid in EVERY… |
| [`L17111`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L17111) | `shared_71_p07_nofOsc_neg_ne_zero` | — |
| [`L17133`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L17133) | `shared_152_p07_nofOsc_one_add_sq_ne_zero` | — |
| [`L17176`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L17176) | `shared_222_p07_nofOsc_ofReal_mulC` | — |
| [`L17186`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L17186) | `shared_840_p07_nofOsc_div_ofRealC` | — |
| [`L17207`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L17207) | `nofOsc_p07_gyratorCurrent_re_im` | **Theorem 7.1 (`nofOsc_p07_gyratorCurrent_re_im`)**: Embedding the real 2-port voltage vector `(v1, v2)` as `z = ⟨v1, v2⟩ : ComplexExt F` recovers Tellegen's… |
| [`L17223`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L17223) | `nofOsc_p07_gyratorCurrent_eq_neg_I_smul` | **Theorem 7.2 (`nofOsc_p07_gyratorCurrent_eq_neg_I_smul`)**: Tellegen gyration in `ComplexExt F` is isomorphic to multiplication by `-gm * i`… |
| [`L17238`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L17238) | `nofOsc_p07_gyrator_two_port_power_sum_zero` | **Theorem 7.3 (`nofOsc_p07_gyrator_two_port_power_sum_zero`)**: Total instantaneous two-port power entering a Tellegen gyrator vanishes identically… |
| [`L17254`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L17254) | `nofOsc_p07_gyrator_chiral_active_power_zero` | **Theorem 7.4 (`nofOsc_p07_gyrator_chiral_active_power_zero`)**: **Exact Chiral Non-Dissipativity**: For every `gm : F` and complex port state… |
| [`L17275`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L17275) | `nofOsc_p07_gyrator_reactive_power_formula` | **Theorem 7.5 (`nofOsc_p07_gyrator_reactive_power_formula`)**: Full complex Hermitian power pairing of the chiral gyrator… |
| [`L17302`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L17302) | `nofOsc_p07_gyrator_reactive_power_ne_zero` | **Theorem 7.6 (`nofOsc_p07_gyrator_reactive_power_ne_zero`)**: Whenever `gm ≠ 0` and `z ≠ ComplexExt.zero`, the gyrator's quadrature reactive power… |
| [`L17314`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L17314) | `nofOsc_p07_skew_symmetric_disjoint_from_reciprocal` | **Theorem 7.7 (`nofOsc_p07_skew_symmetric_disjoint_from_reciprocal`)**: Over any `[OrderedField F]`, skew-symmetric non-reciprocity (`Y12 + Y21 = 0`) and… |
| [`L17340`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L17340) | `nofOsc_p07_lossless_memoryless_twoport_necessarily_gyrator` | **Theorem 7.8 (`nofOsc_p07_lossless_memoryless_twoport_necessarily_gyrator`)**: **Structural Necessity of Chiral Gyration**: Any linear memoryless 2-port over… |
| [`L17392`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L17392) | `nofOsc_p07_syntheticInductance_pos` | **Theorem 7.9 (`nofOsc_p07_syntheticInductance_pos`)**: For every non-zero gyration transconductance `gm ≠ 0` (of either chiral sign!) and positive… |
| [`L17407`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L17407) | `nofOsc_p07_gyrator_cap_port2_kcl_equiv` | **Theorem 7.10 (`nofOsc_p07_gyrator_cap_port2_kcl_equiv`)**: Terminating Port 2 of the gyrator (`I2 = -(ofReal gm * V1)`) with capacitor `C2` at pure… |
| [`L17423`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L17423) | `nofOsc_p07_gyrator_terminated_cap_voltage_current_law` | **Theorem 7.11 (`nofOsc_p07_gyrator_terminated_cap_voltage_current_law`)**: For any `gm ≠ 0`, `C2 : F`, and `ω : F`, coupling the Tellegen gyrator… |
| [`L17468`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L17468) | `nofOsc_p07_gyrator_terminated_cap_driving_point_impedance` | **Theorem 7.12 (`nofOsc_p07_gyrator_terminated_cap_driving_point_impedance`)**: **Emergent Synthetic Inductance Theorem**: For `gm ≠ 0`, `0 < C2`, `ω ≠ 0`… |
| [`L17496`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L17496) | `nofOsc_p07_gyrator_terminated_cap_driving_point_admittance` | **Theorem 7.13 (`nofOsc_p07_gyrator_terminated_cap_driving_point_admittance`)**: Dual Port-1 driving-point admittance `I1 / V1 = ⟨0, -(sq gm / (ω * C2))⟩`… |
| [`L17533`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L17533) | `nofOsc_p07_dual_cap_loop_resonance_iff_sq_omega` | **Theorem 7.14 (`nofOsc_p07_dual_cap_loop_resonance_iff_sq_omega`)**: When Port 1 is shunted by capacitor `C1 > 0` and Port 2 by `C2 > 0`, the total loop… |
| [`L17566`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L17566) | `nofOsc_p07_symmetric_gyratorEigenFreq_pos_and_resonant` | **Theorem 7.15 (`nofOsc_p07_symmetric_gyratorEigenFreq_pos_and_resonant`)**: For symmetric capacitors `C1 = C2 = C > 0` and positive transconductance… |
| [`L17581`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L17581) | `nofOsc_p07_symmetric_positive_resonance_unique_iff` | **Theorem 7.16 (`nofOsc_p07_symmetric_positive_resonance_unique_iff`)**: Over all positive angular frequencies `0 < ω` with `0 < gm` and `0 < C`… |
| [`L17638`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L17638) | `nofOsc_p07_midpoint_kcl_iff_gyratorStep` | **Theorem 7.17 (`nofOsc_p07_midpoint_kcl_iff_gyratorStep`)**: Implicit midpoint time-discretization of the inductorless capacitor-gyrator ring… |
| [`L17760`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L17760) | `nofOsc_p07_cayleyRotor_coordinates_and_unit_normSq` | **Theorem 7.18 (`nofOsc_p07_cayleyRotor_coordinates_and_unit_normSq`)**: For ALL dimensionless step sizes `nu : F` (unconditional stability, zero CFL upper… |
| [`L17812`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L17812) | `nofOsc_p07_gyratorStep_normSq_preserved` | **Theorem 7.19 (`nofOsc_p07_gyratorStep_normSq_preserved`)**: Every discrete step `nofOsc_p07_gyratorStep nu z` preserves `ComplexExt.normSq` identically for… |
| [`L17822`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L17822) | `nofOsc_p07_gyratorStep_time_reversal_involution` | **Theorem 7.20 (`nofOsc_p07_gyratorStep_time_reversal_involution`)**: **Exact Discrete Symplectic Time-Reversibility**: Reversing the chiral transconductance… |
| [`L17850`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L17850) | `nofOsc_p07_gyratorStep_dualCapEnergy_conserved` | **Theorem 7.21 (`nofOsc_p07_gyratorStep_dualCapEnergy_conserved`)**: Single-step exact dual-capacitor electrostatic energy conservation… |
| [`L17860`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L17860) | `nofOsc_p07_gyratorRingOrbit_normSq_all_horizons` | **Theorem 7.22 (`nofOsc_p07_gyratorRingOrbit_normSq_all_horizons`)**: By induction over `n : Nat`, the squared voltage radius `normSq (orbit n)` is invariant… |
| [`L17876`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L17876) | `nofOsc_p07_gyratorRingOrbit_dualCapEnergy_all_horizons` | **Theorem 7.23 (`nofOsc_p07_gyratorRingOrbit_dualCapEnergy_all_horizons`)**: **All-Horizon Dual-Capacitor Electrostatic Energy Conservation**: Along… |
| [`L17901`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L17901) | `nofOsc_p07_gyratorRingOrbit_continuous_cap_exchange` | **Theorem 7.24 (`nofOsc_p07_gyratorRingOrbit_continuous_cap_exchange`)**: **Perpetual Inter-Capacitor Charge & Energy Exchange**: Whenever `nu ≠ 0` (in… |
| [`L17966`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L17966) | `nofOsc_p07_active_pump_load_balance_cancellation` | **Theorem 7.25 (`nofOsc_p07_active_pump_load_balance_cancellation`)**: Coupling the chiral gyrator-C ring to a balanced two-phase load `Gload` and active… |
| [`L18016`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L18016) | `nofOsc_p07_twoPhaseInstantPower_eq_mul_normSq` | **Theorem 7.26 (`nofOsc_p07_twoPhaseInstantPower_eq_mul_normSq`)**: Two-phase instantaneous power factors as `Gload * normSq z` and dominates single-phase… |
| [`L18042`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L18042) | `nofOsc_p07_twoPhase_constant_zero_ripple_power` | **Theorem 7.27 (`nofOsc_p07_twoPhase_constant_zero_ripple_power`)**: **Constant Zero-Ripple Two-Phase Power Theorem**: Along the quadrature trajectory… |
| [`L18073`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L18073) | `nofOsc_p07_singlePhase_quarter_wave_dropout_contrast` | **Theorem 7.28 (`nofOsc_p07_singlePhase_quarter_wave_dropout_contrast`)**: **Single-Phase Zero-Crossing Dropout Contrast**: At the quarter-wave quadrature… |
| [`L18093`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L18093) | `nofOsc_p07_quarter_turn_cayley_and_four_step_cycle` | **Theorem 7.29 (`nofOsc_p07_quarter_turn_cayley_and_four_step_cycle`)**: At the quarter-turn dimensionless step `nu = 1`, the Cayley rotor satisfies… |
| [`L18144`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L18144) | `nofOsc_p07_quarter_turn_phase_handoff_zero_ripple` | **Theorem 7.30 (`nofOsc_p07_quarter_turn_phase_handoff_zero_ripple`)**: **Quadrature Phase-Handoff vs. Single-Phase Alternation Theorem**: Along the… |
| [`L18210`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L18210) | `_root_.AxiomaticCircuits.invented_jtwpa_nonreciprocal_parametric_first_law_pump_power_balance` | — |
| [`L18214`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L18214) | `_root_.AxiomaticCircuits.OrderedField.add_le_add_left` | — |
| [`L18221`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L18221) | `_root_.AxiomaticCircuits.ord_add_le_add_right` | — |
| [`L18232`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L18232) | `_root_.AxiomaticCircuits.harvRc_le_add_of_nonneg_right` | — |
| [`L18246`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L18246) | `shared_170_p08_nofOsc_sub_le_self` | — |
| [`L18251`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L18251) | `shared_830_p08_nofOsc_sub_lt_self` | — |
| [`L18257`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L18257) | `_root_.AxiomaticCircuits.hawkSq_sub_neg_of_lt` | — |
| [`L18263`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L18263) | `_root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right` | — |
| [`L18276`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L18276) | `_root_.AxiomaticCircuits.stMeta_one_lt_div_of_pos_of_lt` | — |
| [`L18284`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L18284) | `shared_559_p08_nofOsc_div_le_one_of_le` | — |
| [`L18295`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L18295) | `shared_738_p08_nofOsc_div_mul_cancel_common` | — |
| [`L18421`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L18421) | `nofOsc_p08_natCast_semiring_and_pos` | **Theorem 8.1 (`nofOsc_p08_natCast_semiring_and_pos`)**: Constructive semiring homomorphism (`natCast (m + n)`, `natCast (m * n)`), non-negativity, and strict… |
| [`L18470`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L18470) | `nofOsc_p08_tankStoredEnergy_nonneg_and_pos_iff` | **Theorem 8.2 (`nofOsc_p08_tankStoredEnergy_nonneg_and_pos_iff`)**: For `0 < kT`, complex tank stored energy `E_tank(z) = kT * \|z\|²` is always non-negative… |
| [`L18499`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L18499) | `nofOsc_p08_step_tank_branch_power_balance` | **Theorem 8.3 (`nofOsc_p08_step_tank_branch_power_balance`)**: Microscopic tank-branch energy identity: complex tank stored-energy change plus step load work… |
| [`L18513`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L18513) | `nofOsc_p08_single_step_coupled_energy_accounting` | **Theorem 8.4 (`nofOsc_p08_single_step_coupled_energy_accounting`)**: **Exact Single-Step Coupled Energy Accounting Identity** (zero assumed conservation… |
| [`L18534`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L18534) | `nofOsc_p08_single_step_onboard_energy_delta` | **Theorem 8.5 (`nofOsc_p08_single_step_onboard_energy_delta`)**: Single-step onboard stored energy increment (`Δ(E_tank + E_res)`) equals external ambient… |
| [`L18576`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L18576) | `nofOsc_p08_traj_z_and_initial_state` | **Theorem 8.6 (`nofOsc_p08_traj_z_and_initial_state`)**: Exact schedule alignment `(traj N).z = zSched N` for all `N : Nat` and zero initial cumulative work… |
| [`L18594`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L18594) | `nofOsc_p08_n_step_telescoping_energy_accounting` | **Theorem 8.7 (`nofOsc_p08_n_step_telescoping_energy_accounting`)**: **Exact `N`-Step Telescoping Coupled Energy Accounting Theorem**: For ANY discrete… |
| [`L18630`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L18630) | `nofOsc_p08_traj_cumulative_dissipation_nonneg_and_monotone` | **Theorem 8.8 (`nofOsc_p08_traj_cumulative_dissipation_nonneg_and_monotone`)**: For physical step/conductance parameters `0 ≤ dt, 0 ≤ Gload, 0 ≤ Gcoil`… |
| [`L18665`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L18665) | `nofOsc_p08_constant_ambient_cum_energy_closed_form` | **Theorem 8.9 (`nofOsc_p08_constant_ambient_cum_energy_closed_form`)**: Closed-form cumulative ambient energy `W_amb,N = natCast N * (dt * Pamb)` under… |
| [`L18683`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L18683) | `nofOsc_p08_closed_box_zero_ambient_influx_conservation` | **Theorem 8.10 (`nofOsc_p08_closed_box_zero_ambient_influx_conservation`)**: In a sealed closed box (`∀ k, PambSched k = 0`), cumulative ambient influx… |
| [`L18705`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L18705) | `nofOsc_p08_closed_box_onboard_energy_monotone_nonincreasing` | **Theorem 8.11 (`nofOsc_p08_closed_box_onboard_energy_monotone_nonincreasing`)**: In a sealed closed box (`∀ k, PambSched k = 0`) with… |
| [`L18750`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L18750) | `nofOsc_p08_closed_box_harvested_energy_ceiling` | **Theorem 8.12 (`nofOsc_p08_closed_box_harvested_energy_ceiling`)**: **Closed-Box Harvested Energy Ceiling (Zero Closed-Box Energy Gain)**: When… |
| [`L18786`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L18786) | `nofOsc_p08_closed_box_strict_sub_initial_under_active_oscillation` | **Theorem 8.13 (`nofOsc_p08_closed_box_strict_sub_initial_under_active_oscillation`)**… |
| [`L18821`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L18821) | `nofOsc_p08_closed_box_strict_sub_initial_with_parasitic_coil_loss` | **Theorem 8.14 (`nofOsc_p08_closed_box_strict_sub_initial_with_parasitic_coil_loss`)**: In any lossy sealed harvester (`0 < Gcoil`… |
| [`L18861`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L18861) | `nofOsc_p08_closed_box_constant_amplitude_reservoir_exact_drain` | **Theorem 8.15 (`nofOsc_p08_closed_box_constant_amplitude_reservoir_exact_drain`)**: **Reservoir Depletion Closed-Form Law**: On any constant-amplitude… |
| [`L18904`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L18904) | `nofOsc_p08_closed_box_constant_amplitude_strict_step_depletion` | **Theorem 8.16 (`nofOsc_p08_closed_box_constant_amplitude_strict_step_depletion`)**: Without ambient replenishment (`Pamb = 0`), maintaining any nonzero… |
| [`L18930`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L18930) | `nofOsc_p08_closed_box_reservoir_exhaustion_impossibility` | **Theorem 8.17 (`nofOsc_p08_closed_box_reservoir_exhaustion_impossibility`)**: **Reservoir Depletion & Exhaustion Necessity**: In a sealed box… |
| [`L18953`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L18953) | `nofOsc_p08_cayleyOrbit_normSq_invariance_and_nonzero` | **Theorem 8.18 (`nofOsc_p08_cayleyOrbit_normSq_invariance_and_nonzero`)**: Multiplicative Brahmagupta–Fibonacci invariance (`ComplexExt.normSq_mul`)… |
| [`L18976`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L18976) | `nofOsc_p08_cayley_unit_from_reactance_ratio` | **Theorem 8.19 (`nofOsc_p08_cayley_unit_from_reactance_ratio`)**: Universal algebraic generator of unit-modulus `ComplexExt F` Cayley rotors over ANY… |
| [`L19002`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L19002) | `nofOsc_p08_open_limit_cycle_step_pump_equals_ambient_influx` | **Theorem 8.20 (`nofOsc_p08_open_limit_cycle_step_pump_equals_ambient_influx`)**: Along the unit-modulus `ComplexExt F` Cayley orbit (`\|cayleyUnit\|² = 1`… |
| [`L19021`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L19021) | `nofOsc_p08_open_limit_cycle_perpetual_homeostasis` | **Theorem 8.21 (`nofOsc_p08_open_limit_cycle_perpetual_homeostasis`)**: **Perpetual Complex Tank & Reservoir Homeostasis Theorem**: When ambient influx… |
| [`L19069`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L19069) | `nofOsc_p08_open_limit_cycle_linear_load_coil_ambient_growth` | **Theorem 8.22 (`nofOsc_p08_open_limit_cycle_linear_load_coil_ambient_growth`)**: **Linearly Unbounded Cumulative Harvested Load Energy**: Along… |
| [`L19125`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L19125) | `nofOsc_p08_open_limit_cycle_seed_energy_overtake_and_amplification_ratio` | **Theorem 8.23 (`nofOsc_p08_open_limit_cycle_seed_energy_overtake_and_amplification_ratio`)**… |
| [`L19157`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L19157) | `nofOsc_p08_open_limit_cycle_ambient_transduction_efficiency_bounds` | **Theorem 8.24 (`nofOsc_p08_open_limit_cycle_ambient_transduction_efficiency_bounds`)**: **Exact Sub-Unity Ambient Transduction Efficiency Theorem**: Even… |
| [`L19242`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L19242) | `nofOsc_p08_ambient_deficit_vs_surplus_reservoir_trichotomy` | **Theorem 8.25 (`nofOsc_p08_ambient_deficit_vs_surplus_reservoir_trichotomy`)**: **3-Way Ambient Influx Power Trichotomy** on any constant-amplitude… |
| [`L19335`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L19335) | `nofOsc_p08_first_law_open_vs_closed_master_dichotomy` | **Theorem 8.26 (`nofOsc_p08_first_law_open_vs_closed_master_dichotomy`)**… |
| [`L19381`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L19381) | `nofOsc_p08_archimedean_integer_horizon_overtake_witness` | **Theorem 8.27 (`nofOsc_p08_archimedean_integer_horizon_overtake_witness`)**: Constructive finite-step overtake converter: whenever initial onboard energy… |
| [`L19414`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L19414) | `nofOsc_p08_concrete_pythagorean_cayley_rotor_and_phasor_witness` | **Theorem 8.28 (`nofOsc_p08_concrete_pythagorean_cayley_rotor_and_phasor_witness`)**: Universal Gaussian-rational `(3, 4, 5)` Cayley rotor `u34 = ⟨3/5, 4/5⟩`… |
| [`L19491`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L19491) | `nofOsc_p08_concrete_harvester_open_overtake_vs_closed_exhaustion_bench` | **Theorem 8.29 (`nofOsc_p08_concrete_harvester_open_overtake_vs_closed_exhaustion_bench`)**: Closed-form Gaussian-rational bench witness valid across EVERY… |
| [`L19645`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L19645) | `shared_886_p09_nofOsc_div_pos_iff_of_pos_right` | — |
| [`L19653`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L19653) | `shared_160_p09_nofOsc_div_eq_zero_iff` | — |
| [`L19673`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L19673) | `_root_.AxiomaticCircuits.thMag_one_lt_div_iff_of_pos` | — |
| [`L19685`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L19685) | `shared_279_p09_nofOsc_normSq_div` | — |
| [`L19728`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L19728) | `nofOsc_p09_loop_impedance_re_pos` | **Theorem 9.1 (`nofOsc_p09_loop_impedance_re_pos`)**: For `0 < Zs.re` and passive load `0 ≤ ZL.re`, total loop resistance `(Zs + ZL).re > 0`. |
| [`L19735`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L19735) | `nofOsc_p09_loop_impedance_normSq_pos_and_ne_zero` | **Theorem 9.2 (`nofOsc_p09_loop_impedance_normSq_pos_and_ne_zero`)**: Unconditional loop well-posedness for `0 < Zs.re` and `0 ≤ ZL.re`… |
| [`L19746`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L19746) | `nofOsc_p09_harvester_kvl_loop_closure` | **Theorem 9.3 (`nofOsc_p09_harvester_kvl_loop_closure`)**: Loop current `I = nofOsc_p09_harvesterCurrent Vs Zs ZL` satisfies exact complex KVL closure… |
| [`L19762`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L19762) | `nofOsc_p09_harvesterCurrent_normSq_quotient` | **Theorem 9.4 (`nofOsc_p09_harvesterCurrent_normSq_quotient`)**: Squared phasor current magnitude equals `normSq Vs / normSq (Zs + ZL)` for passive loads. |
| [`L19772`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L19772) | `nofOsc_p09_conj_current_mul_load_voltage_re_im` | **Theorem 9.5 (`nofOsc_p09_conj_current_mul_load_voltage_re_im`)**: Sesquilinear load power separation: `Re(conj(I) * (ZL * I)) = ZL.re * \|I\|²` and… |
| [`L19791`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L19791) | `nofOsc_p09_harvestedPower_rational_formula` | **Theorem 9.6 (`nofOsc_p09_harvestedPower_rational_formula`)**: Exact rational harvested real power formula… |
| [`L19804`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L19804) | `nofOsc_p09_harvestedPower_nonneg_and_strict_pos_iff` | **Theorem 9.7 (`nofOsc_p09_harvestedPower_nonneg_and_strict_pos_iff`)**: For `Vs ≠ 0`, `0 < Zs.re`, and `0 ≤ ZL.re`: `0 ≤ harvestedPower`… |
| [`L19837`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L19837) | `nofOsc_p09_source_internal_plus_harvested_power_conservation` | **Theorem 9.8 (`nofOsc_p09_source_internal_plus_harvested_power_conservation`)**: Total active power extracted from `Vs` splits into internal… |
| [`L19857`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L19857) | `nofOsc_p09_availableConjPower_pos` | **Theorem 9.9 (`nofOsc_p09_availableConjPower_pos`)**: Available ambient conjugate power `\|Vs\|² / (4 * Zs.re)` is strictly positive for `Vs ≠ 0`, `0 < Zs.re`. |
| [`L19865`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L19865) | `nofOsc_p09_conj_match_loop_reactance_cancellation` | **Theorem 9.10 (`nofOsc_p09_conj_match_loop_reactance_cancellation`)**: Galois conjugate load `ZL = conj Zs` cancels internal reactance… |
| [`L19882`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L19882) | `nofOsc_p09_harvestedPower_at_conj_eq_availableConjPower` | **Theorem 9.11 (`nofOsc_p09_harvestedPower_at_conj_eq_availableConjPower`)**: At `ZL = ComplexExt.conj Zs` (`0 < Zs.re`)… |
| [`L19909`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L19909) | `nofOsc_p09_four_mul_re_sub_denom_sos_identity` | **Theorem 9.12 (`nofOsc_p09_four_mul_re_sub_denom_sos_identity`)**: Algebraic mismatch sum-of-squares identity… |
| [`L19936`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L19936) | `nofOsc_p09_available_sub_harvested_sos_identity` | **Theorem 9.13 (`nofOsc_p09_available_sub_harvested_sos_identity`)**: **Exact Global Conjugate-Match Deficit Sum-of-Squares Identity**… |
| [`L19970`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L19970) | `nofOsc_p09_harvestedPower_le_availableConjPower` | **Theorem 9.14 (`nofOsc_p09_harvestedPower_le_availableConjPower`)**: Global upper bound across all passive loads… |
| [`L19979`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L19979) | `nofOsc_p09_harvestedPower_eq_availableConjPower_iff_conj_match` | **Theorem 9.15 (`nofOsc_p09_harvestedPower_eq_availableConjPower_iff_conj_match`)**: **Global Maximum & Uniqueness Iff Theorem**: For `Vs ≠ 0`, `0 < Zs.re`… |
| [`L20005`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L20005) | `nofOsc_p09_powerWaveGamma_denom_normSq_diff_identity` | **Theorem 9.16 (`nofOsc_p09_powerWaveGamma_denom_normSq_diff_identity`)**: Universal Kurokawa power-wave polarization identity… |
| [`L20025`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L20025) | `nofOsc_p09_powerWaveGamma_normSq_quotient` | **Theorem 9.17 (`nofOsc_p09_powerWaveGamma_normSq_quotient`)**: For `0 < Zs.re` and `0 ≤ ZL.re`, `ZL + Zs ≠ 0` and… |
| [`L20037`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L20037) | `nofOsc_p09_one_sub_normSq_powerWaveGamma_transduction_identity` | **Theorem 9.18 (`nofOsc_p09_one_sub_normSq_powerWaveGamma_transduction_identity`)**: **Exact Power-Wave Conservation Identity**… |
| [`L20078`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L20078) | `nofOsc_p09_powerWaveGamma_normSq_bounds` | **Theorem 9.19 (`nofOsc_p09_powerWaveGamma_normSq_bounds`)**: For all `0 < Zs.re` and passive `0 ≤ ZL.re`, `0 ≤ normSq (powerWaveGamma Zs ZL) ≤ 1`, with… |
| [`L20114`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L20114) | `nofOsc_p09_powerWaveGamma_eq_zero_iff_conj_match` | **Theorem 9.20 (`nofOsc_p09_powerWaveGamma_eq_zero_iff_conj_match`)**: `powerWaveGamma Zs ZL = ComplexExt.zero ↔ ZL = ComplexExt.conj Zs` for `0 < Zs.re`… |
| [`L20132`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L20132) | `nofOsc_p09_conj_match_efficiency_half` | **Theorem 9.21 (`nofOsc_p09_conj_match_efficiency_half`)**: At conjugate match `ZL = conj Zs` (`0 < Zs.re`), internal radiation/damping loss equals… |
| [`L20153`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L20153) | `nofOsc_p09_pure_real_load_harvestedPower_formula` | **Theorem 9.22 (`nofOsc_p09_pure_real_load_harvestedPower_formula`)**: For purely real load `ZL = ofReal RL = ⟨RL, 0⟩` (`0 ≤ RL`)… |
| [`L20167`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L20167) | `nofOsc_p09_pure_real_load_strict_suboptimality` | **Theorem 9.23 (`nofOsc_p09_pure_real_load_strict_suboptimality`)**: **Strict Sub-Optimality of ALL Purely Real `OrderedField` Loads**: Whenever `Vs ≠ 0`… |
| [`L20183`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L20183) | `nofOsc_p09_sourceQSq_pos_of_im_ne_zero` | **Theorem 9.24 (`nofOsc_p09_sourceQSq_pos_of_im_ne_zero`)**: For `0 < Zs.re`, `0 ≤ sourceQSq Zs`, and `Zs.im ≠ 0 ↔ 0 < sourceQSq Zs`. |
| [`L20198`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L20198) | `nofOsc_p09_equal_resistance_real_match_multiplication_factor` | **Theorem 9.25 (`nofOsc_p09_equal_resistance_real_match_multiplication_factor`, Theorem A)**… |
| [`L20264`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L20264) | `nofOsc_p09_parametric_quality_factor_quadratic_boost` | **Theorem 9.26 (`nofOsc_p09_parametric_quality_factor_quadratic_boost`)**: For `Zs.im = ± Q * Zs.re`, `sourceQSq Zs = sq Q`, conjugate power boost is… |
| [`L20293`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L20293) | `nofOsc_p09_impedance_modulus_gt_re_of_im_ne_zero` | **Theorem 9.27 (`nofOsc_p09_impedance_modulus_gt_re_of_im_ne_zero`, Theorem B Step 1)**: Choice-free modulus inequality: when `normSq Zs = sq Ms` (`0 < Ms`… |
| [`L20315`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L20315) | `nofOsc_p09_pure_real_denom_completion_of_squares` | **Theorem 9.28 (`nofOsc_p09_pure_real_denom_completion_of_squares`, Theorem B Step 2)**: Completion of squares for purely real loads when `normSq Zs = sq Ms`… |
| [`L20349`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L20349) | `nofOsc_p09_optimal_pure_real_load_bound_and_uniqueness` | **Theorem 9.29 (`nofOsc_p09_optimal_pure_real_load_bound_and_uniqueness`, Theorem B Step 3)**… |
| [`L20425`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L20425) | `nofOsc_p09_conj_over_best_pure_real_power_multiplication` | **Theorem 9.30 (`nofOsc_p09_conj_over_best_pure_real_power_multiplication`, Theorem B Master Ratio)**… |
| [`L20473`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L20473) | `nofOsc_p09_pythagorean_3_4_5_rectenna_benchmark` | **Theorem 9.31 (`nofOsc_p09_pythagorean_3_4_5_rectenna_benchmark`)**: Concrete `3-4-5` Pythagorean rectenna/piezo witness (`Zs = ⟨3 * R0, 4 * R0⟩`… |
| [`L20591`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L20591) | `_root_.AxiomaticCircuits.ord_div_one` | — |
| [`L20609`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L20609) | `_root_.AxiomaticCircuits.thMag_inv_lt_inv_of_pos` | — |
| [`L20633`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L20633) | `shared_609_p10_nofOsc_eq_zero_or_eq_zero_of_mul_eq_zero` | — |
| [`L20683`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L20683) | `shared_780_p10_nofOsc_re_ne_zero_imp_ne_zero` | — |
| [`L20695`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L20695) | `nofOsc_p10_b01_real_rc_midpoint_decay_and_rigidity` | **Theorem 10.1 (`nofOsc_p10_b01_real_rc_midpoint_decay_and_rigidity`)**: In any `[OrderedField F]`, the real passive RC midpoint step at `α = 1/2` has scalar… |
| [`L20756`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L20756) | `nofOsc_p10_b01_cayley_rotor_3_5_4_5_exact` | **Theorem 10.2 (`nofOsc_p10_b01_cayley_rotor_3_5_4_5_exact`)**: In `ComplexExt F` at step parameter `α = 1/2`, the reactive Cayley step factor… |
| [`L20818`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L20818) | `nofOsc_p10_b01_cayley_rotor_two_step_7_24_25` | **Theorem 10.3 (`nofOsc_p10_b01_cayley_rotor_two_step_7_24_25`)**: Two steps of the `(3/5, 4/5)` Cayley rotor advance the phasor state to the `(7, 24, 25)`… |
| [`L20855`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L20855) | `nofOsc_p10_b01_cayley_rotor_all_horizon_energy_invariance` | **Theorem 10.4 (`nofOsc_p10_b01_cayley_rotor_all_horizon_energy_invariance`)**: For every discrete step `n : Nat` and every initial complex state… |
| [`L20879`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L20879) | `nofOsc_p10_b01_decay_vs_perpetual_rotor_master` | **Theorem 10.5 (`nofOsc_p10_b01_decay_vs_perpetual_rotor_master`)**: Master `B176_01` contrast pairing 1D real RC midpoint decay (`1/81 < 1/9 < 1`) against… |
| [`L20910`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L20910) | `nofOsc_p10_b02_pt_dimer_upper_branch_omega14_eigenmode` | **Theorem 10.6 (`nofOsc_p10_b02_pt_dimer_upper_branch_omega14_eigenmode`)**: For the unbroken `PT`-symmetric dimer `(G = 3, κ = 5, ω₀ = 10)` with coupled-mode… |
| [`L20946`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L20946) | `nofOsc_p10_b02_pt_dimer_lower_branch_omega6_eigenmode` | **Theorem 10.7 (`nofOsc_p10_b02_pt_dimer_lower_branch_omega6_eigenmode`)**: For the unbroken `PT`-symmetric dimer `(G = 3, κ = 5, ω₀ = 10)`, the lower mode… |
| [`L20990`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L20990) | `nofOsc_p10_b02_pt_dimer_equal_tank_energy_and_75_load_power` | **Theorem 10.8 (`nofOsc_p10_b02_pt_dimer_equal_tank_energy_and_75_load_power`)**: Both unbroken `PT`-symmetric wireless harvester eigenmodes satisfy equal… |
| [`L21031`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L21031) | `nofOsc_p10_b02_pt_exceptional_point_isotropic_null_cone` | **Theorem 10.9 (`nofOsc_p10_b02_pt_exceptional_point_isotropic_null_cone`)**: At the `PT` Exceptional Point `(G = 5, κ = 5, ω₀ = 10)`, the coalesced eigenmode… |
| [`L21087`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L21087) | `nofOsc_p10_b02_pt_harvester_and_ep_master` | **Theorem 10.10 (`nofOsc_p10_b02_pt_harvester_and_ep_master`)**: Master `B176_02` witness bundling real eigenfrequencies `ω₊ = 14`, `ω₋ = 6`, equal tank… |
| [`L21114`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L21114) | `nofOsc_p10_b03_bjt_harvester_16mw_peak_load_optimality` | **Theorem 10.11 (`nofOsc_p10_b03_bjt_harvester_16mw_peak_load_optimality`)**: For the BJT van der Pol harvester `(G₀ = 10, G_coil = 2, β = 1)`, optimal load… |
| [`L21186`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L21186) | `nofOsc_p10_b03_bjt_harvester_micro_seed_self_start` | **Theorem 10.12 (`nofOsc_p10_b03_bjt_harvester_micro_seed_self_start`)**: At micro-seed phasor `z_seed = ⟨1/10, 0⟩` (`\|z_seed\|² = 1/100 < 4`), the loaded… |
| [`L21238`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L21238) | `nofOsc_p10_b03_bjt_harvester_1000step_1600x_and_1600000x_overtake` | **Theorem 10.13 (`nofOsc_p10_b03_bjt_harvester_1000step_1600x_and_1600000x_overtake`)**: Under steady ambient bias replenishment `P_amb = (2 + 4) * 4 = 24 mW`… |
| [`L21297`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L21297) | `nofOsc_p10_b03_sealed_box_10mj_ceiling_contrast` | **Theorem 10.14 (`nofOsc_p10_b03_sealed_box_10mj_ceiling_contrast`)**: With ambient bias port disconnected (`P_amb = 0`) from initial stored energy… |
| [`L21322`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L21322) | `nofOsc_p10_b03_self_starting_bjt_harvester_master` | **Theorem 10.15 (`nofOsc_p10_b03_self_starting_bjt_harvester_master`)**: Master `B176_03` witness combining `16 mW` optimal load lock, micro-seed self-start… |
| [`L21348`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L21348) | `nofOsc_p10_b04_gyrator_c_synthetic_inductance_and_lossless_core` | **Theorem 10.16 (`nofOsc_p10_b04_gyrator_c_synthetic_inductance_and_lossless_core`)**: For an inductorless CMOS gyrator-C resonator with `gm = 2`, `C = 1`… |
| [`L21386`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L21386) | `nofOsc_p10_b04_quadrature_four_phase_orbit_closure` | **Theorem 10.17 (`nofOsc_p10_b04_quadrature_four_phase_orbit_closure`)**: Quarter-period rotation by `ComplexExt.I` maps… |
| [`L21440`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L21440) | `nofOsc_p10_b04_polyphase_constant_50_power_zero_ripple` | **Theorem 10.18 (`nofOsc_p10_b04_polyphase_constant_50_power_zero_ripple`)**: Feeding a balanced two-phase load `G_load = 2`, instantaneous polyphase output… |
| [`L21468`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L21468) | `nofOsc_p10_b04_single_phase_zero_crossing_power_dropout` | **Theorem 10.19 (`nofOsc_p10_b04_single_phase_zero_crossing_power_dropout`)**: Along the equal-energy cycle `⟨5, 0⟩, ⟨0, 5⟩, ⟨-5, 0⟩, ⟨0, -5⟩`… |
| [`L21499`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L21499) | `nofOsc_p10_b04_inductorless_gyrator_quadrature_ring_master` | **Theorem 10.20 (`nofOsc_p10_b04_inductorless_gyrator_quadrature_ring_master`)**: Master `B176_04` witness uniting inductorless gyrator-C resonance… |
| [`L21522`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L21522) | `nofOsc_p10_b05_high_q10_resistive_vs_conjugate_26x_boost` | **Theorem 10.21 (`nofOsc_p10_b05_high_q10_resistive_vs_conjugate_26x_boost`)**: For high-`Q` reactive source `Z_s = ⟨5, 50⟩ Ω` (`Q_s = 50 / 5 = 10`) with… |
| [`L21583`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L21583) | `nofOsc_p10_b05_pythagorean_5_12_13_best_real_resistor_5w_ceiling` | **Theorem 10.22 (`nofOsc_p10_b05_pythagorean_5_12_13_best_real_resistor_5w_ceiling`)**: For source `Z_s = ⟨5, 12⟩ Ω` (`\|Z_s\|² = 13² = 169`) and… |
| [`L21678`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L21678) | `nofOsc_p10_b05_pythagorean_5_12_13_conjugate_9w_beats_all_real_resistors` | **Theorem 10.23 (`nofOsc_p10_b05_pythagorean_5_12_13_conjugate_9w_beats_all_real_resistors`)**: For `Z_s = ⟨5, 12⟩ Ω` and `V_s = ⟨12, 6⟩`… |
| [`L21720`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L21720) | `nofOsc_p10_b05_kurokawa_zero_power_wave_reflection_at_conjugate_match` | **Theorem 10.24 (`nofOsc_p10_b05_kurokawa_zero_power_wave_reflection_at_conjugate_match`)**: For both `Z_sA = ⟨5, 50⟩ Ω` and `Z_sB = ⟨5, 12⟩ Ω`, Kurokawa's… |
| [`L21746`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L21746) | `nofOsc_p10_b05_piezo_rf_conjugate_rectenna_master` | **Theorem 10.25 (`nofOsc_p10_b05_piezo_rf_conjugate_rectenna_master`)**: Master `B176_05` witness uniting the `26×` high-`Q` (`Q_s = 10`) conjugate harvest… |
| [`L21775`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L21775) | `nofOsc_p10_b06_parametric_2w0_plus45_negative_absorption_6w_generation` | **Theorem 10.26 (`nofOsc_p10_b06_parametric_2w0_plus45_negative_absorption_6w_generation`)**: At `G = 2`, `η = 5` on the `+45°` squeezed phasor `V₊ = ⟨1, 1⟩`… |
| [`L21822`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L21822) | `nofOsc_p10_b06_parametric_2w0_minus45_orthogonal_squeezing_damping` | **Theorem 10.27 (`nofOsc_p10_b06_parametric_2w0_minus45_orthogonal_squeezing_damping`)**: On the orthogonal `-45°` de-amplified phasor `V₋ = ⟨1, -1⟩`… |
| [`L21863`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L21863) | `nofOsc_p10_b06_parametric_2w0_line_reflection_gain_9x` | **Theorem 10.28 (`nofOsc_p10_b06_parametric_2w0_line_reflection_gain_9x`)**: Terminating a `G₀ = 6` transmission line in the `2ω₀` parametric port… |
| [`L21910`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L21910) | `nofOsc_p10_b06_parametric_phase_conjugate_generator_master` | **Theorem 10.29 (`nofOsc_p10_b06_parametric_phase_conjugate_generator_master`)**: Master `B176_06` witness combining `-6 < 0` absorbed (`+6 > 0` generated)… |
| [`L21940`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L21940) | `nofOsc_grand_nonordered_self_sustaining_synthesis` | **Theorem 10.30 (`nofOsc_grand_nonordered_self_sustaining_synthesis`)**: **Module 176 Concrete Parameter-Point Algebraic Synthesis** (valid in EVERY… |
| [`L22037`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22037) | `add_zero_lit` | — |
| [`L22038`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22038) | `one_mul_lit` | — |
| [`L22039`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22039) | `mul_one_lit` | — |
| [`L22040`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22040) | `neg_add_cancel_lit` | — |
| [`L22041`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22041) | `add_neg_cancel_lit` | — |
| [`L22054`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22054) | `shared_4_div_div_cancel_common` | Cancellation of a common non-zero denominator in a ratio of two quotients: `(num1 / den) / (num2 / den) = num1 / num2`. |
| [`L22079`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22079) | `shared_7_sub_sub_self` | Helper (`negFst_sub_sub_self`): `a - (a - b) = b`. |
| [`L22088`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22088) | `shared_bicZen_weighted_lagrange_two_branch_identity` | **Weighted Two-Branch Lagrange Orthogonal Decomposition Identity**: For arbitrary weights `w1, w2 : F` and branch states `x1, x2 : F`… |
| [`L22146`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22146) | `shared_15_div_eq_div_iff` | — |
| [`L22163`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22163) | `ord_mul_left_cancel` | — |
| [`L22177`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22177) | `guill_pos_of_mul_pos_left` | — |
| [`L22186`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22186) | `walsh_sq_neg_one` | — |
| [`L22191`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22191) | `shared_40_p187a_add_right_comm` | — |
| [`L22200`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22200) | `shared_lorGyr_sub_ne_zero_of_ne` | — |
| [`L22207`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22207) | `radSky_mul_le_mul_of_nonneg_left` | — |
| [`L22214`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22214) | `radSky_mul_le_mul_of_nonneg_right` | — |
| [`L22221`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22221) | `ord_div_lt_div_right` | — |
| [`L22230`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22230) | `shared_79_div_div` | Helper (`adiab_div_div`): `(a / b) / c = a / (b * c)` for `b ≠ 0` and `c ≠ 0`. |
| [`L22244`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22244) | `shared_98_finSum_eq_zero_of_nonneg` | — |
| [`L22259`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22259) | `shared_100_divergence_sub` | **Theorem 98.16 (`gHodge_divergence_sub`)**: Difference linearity `∂₁(i - j) = ∂₁ i - ∂₁ j`. |
| [`L22292`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22292) | `braess_div_sub_div` | Common-denominator subtraction of fractions: `a / b - c / d = (a * d - c * b) / (b * d)`. |
| [`L22307`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22307) | `shared_116_div_lt_div_of_pos_left` | Strict antitone reciprocal scaling for positive denominators: `0 < c → 0 < a → a < b → c / b < c / a`. |
| [`L22329`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22329) | `shared_125_div_neg` | Negation pulls out of non-zero denominator `a / (-b) = -(a / b)`. |
| [`L22336`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22336) | `shared_127_p186i_finSum_zero` | — |
| [`L22344`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22344) | `absF_neg` | Absolute value is an even function: `absF (-a) = absF a` (proved purely via `lt_trichotomy`, zero `Classical.choice`). |
| [`L22360`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22360) | `shared_130_sq_div` | — |
| [`L22368`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22368) | `shared_131_pos_mul_pos` | — |
| [`L22374`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22374) | `shared_138_inv_le_inv_of_pos` | — |
| [`L22402`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22402) | `shared_142_three_mul` | — |
| [`L22407`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22407) | `shared_143_p189c_nat_eq_zero_of_le_zero` | — |
| [`L22414`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22414) | `shared_144_div_lt_div_iff` | — |
| [`L22432`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22432) | `shared_151_nof_add_sub_add_left` | — |
| [`L22444`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22444) | `symp2_one_ne_neg_one` | — |
| [`L22454`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22454) | `shared_163_neg_div` | — |
| [`L22460`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22460) | `shared_166_finSum_mul` | — |
| [`L22470`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22470) | `shared_173_add_left_comm` | — |
| [`L22477`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22477) | `shared_181_finSum_div` | Helper (`manRow_finSum_div`): Division distributes over arbitrary finite sums `finSum n`. |
| [`L22487`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22487) | `efuse_div_le_iff_of_pos` | — |
| [`L22505`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22505) | `shared_212_fin2_cases` | **`F`-matrix Involutivity (`F² = I₂`) & Determinant (`det F = -1`)**: Since `F` is symmetric (`Fᵀ = F`), `F² = I₂` also establishes exact… |
| [`L22522`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22522) | `shared_215_mul_div_mul_left` | Common-factor cancellation `(c * a) / (c * b) = a / b` for `c ≠ 0` and `b ≠ 0`. |
| [`L22533`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22533) | `shared_220_le_div_iff_mul_le` | — |
| [`L22551`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22551) | `absF_mul` | Multiplicativity of `absF`: `absF (a * b) = absF a * absF b` (proved purely via `lt_trichotomy`, zero `Classical.choice`). |
| [`L22597`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22597) | `ptSym_lt_div_of_mul_lt` | — |
| [`L22605`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22605) | `clarke_add_sub_assoc` | — |
| [`L22611`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22611) | `ord_neg_lt_neg` | — |
| [`L22623`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22623) | `invented_flatB_resonant_stub_hub_clamping_exact_transmission_zero` | **Theorem 106.12 (Stub-Tuned `1D` Metamaterial Flat-Band Resonant Zero-Transmission Notch)**: At the exact resonant frequency where a side-coupled lossless… |
| [`L22629`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22629) | `shared_254_p177g3_div_mul_div` | — |
| [`L22639`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22639) | `shared_255_div_ne_zero` | — |
| [`L22648`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22648) | `tEff_sq_two` | — |
| [`L22655`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22655) | `shared_265_lt_of_sub_neg` | — |
| [`L22663`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22663) | `tEff_one_div` | — |
| [`L22669`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22669) | `kramWf_lt_of_add_pos` | — |
| [`L22677`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22677) | `clarke_sub_add_eq_add_sub` | — |
| [`L22681`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22681) | `shared_304_p189c_nat_le_trans` | — |
| [`L22684`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22684) | `shared_dtcPer_finSum_head_tail` | — |
| [`L22700`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22700) | `ord_inv_lt_inv_of_pos` | — |
| [`L22715`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22715) | `shared_313_diff_of_squares` | — |
| [`L22727`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22727) | `shared_315_sub_sub_eq_sub_add_sub` | Helper (`foster_sub_sub_eq_sub_add_sub`): `(a - d) - (b - c) = (a - b) + (c - d)`. |
| [`L22740`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22740) | `shared_319_lt_div_iff_of_pos` | — |
| [`L22754`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22754) | `shared_321_div_div` | — |
| [`L22766`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22766) | `shared_328_zero_lt_one` | — |
| [`L22770`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22770) | `shared_332_finSum_delta` | Constructive Kronecker-delta sum over `Fin n` (zero axioms). |
| [`L22828`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22828) | `walsh_finSum_mul_right` | — |
| [`L22838`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22838) | `shared_363_w2s05_nat_mul_lt_mul_of_pos_left` | — |
| [`L22850`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22850) | `shared_364_finSum_telescope_sub` | — |
| [`L22859`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22859) | `shared_368_p189i_finSum_mul_left` | — |
| [`L22870`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22870) | `shared_373_div_neg_of_neg_of_pos` | — |
| [`L22880`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22880) | `shared_376_div_lt_div_of_pos_denom` | Reciprocal strict order reversal for positive denominators: `0 < d1 → d1 < d2 → 0 < num → num / d2 < num / d1`. |
| [`L22901`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22901) | `shared_390_add_sub_add_left` | — |
| [`L22908`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22908) | `harvRc_sub_half` | — |
| [`L22916`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22916) | `shared_401_sq_strict_mono_pos` | Strict monotonicity of `sq` on nonnegative inputs: `0 ≤ a → a < b → sq a < sq b`. |
| [`L22939`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22939) | `shared_421_s09_of_sub_sub_sub_cancel_left` | — |
| [`L22951`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22951) | `shared_427_add_lt_add_of_lt_of_le` | — |
| [`L22966`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22966) | `sshTop_one_le_div_of_pos_le` | — |
| [`L22974`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22974) | `shared_438_swap24` | — |
| [`L22979`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22979) | `shared_447_p189b_nat_zero_le` | — |
| [`L22986`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22986) | `shared_piJunc_castSuccFin_ne_last` | — |
| [`L22993`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L22993) | `shared_452_w1a7_sq_add_expand` | — |
| [`L23004`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23004) | `efuse_le_of_mul_le_mul_right` | — |
| [`L23016`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23016) | `cloak_kron_clique_to_star_bom_compression_ratio` | **New Lemma (`cloak_kron_clique_to_star_bom_compression_ratio`)**: For every `k : Nat`, `2 * (k + 4) < (k + 4) * (k + 3)`. Proved by pure `Nat` structural… |
| [`L23034`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23034) | `shared_lorGyr_div_lt_zero_iff_of_pos` | — |
| [`L23047`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23047) | `shared_474_div_le_of_le_mul` | — |
| [`L23055`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23055) | `negPh_mul_pos_of_neg_of_neg` | — |
| [`L23061`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23061) | `shared_505_nof_neg_zero` | — |
| [`L23070`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23070) | `shared_rhomb_four_mul` | Quadrupling identity `4 * x = 2 * x + 2 * x` in any `OrderedField F`. |
| [`L23075`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23075) | `shared_513_not_lt_of_ge` | — |
| [`L23080`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23080) | `shared_518_div_mul_eq_mul_div` | — |
| [`L23085`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23085) | `invCpl_div_eq_of_mul_eq` | **Lemma 123.2 (`invCpl_div_eq_of_mul_eq`)**: Direct quotient verification `a / b = c` from `b * c = a` (`b ≠ 0`). |
| [`L23092`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23092) | `shared_521_ne_of_lt` | — |
| [`L23098`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23098) | `pvPn_neg_nonpos_of_nonneg` | — |
| [`L23118`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23118) | `shared_548_lt_of_sq_lt_sq_nonneg` | Constructive square-root comparison (`Zero Classical.choice`): `0 ≤ b → sq a < sq b → a < b`. |
| [`L23140`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23140) | `shared_583_mul_div_cancel_left_num` | — |
| [`L23148`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23148) | `shared_586_one_div_div` | **Theorem 98.10 (`gHodge_one_div_div`)**: Reciprocal quotient identity `1 / (a / b) = b / a` for `a ≠ 0, b ≠ 0`. |
| [`L23163`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23163) | `shared_599_sq_sub_expand` | — |
| [`L23171`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23171) | `olsen_cross_mul_lt_div` | — |
| [`L23196`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23196) | `shared_604_ckh_sq_add` | — |
| [`L23206`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23206) | `shared_cpaAbs_mul_div_mul_left` | — |
| [`L23217`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23217) | `shared_633_fin_exists_min` | Constructive recursive finite minimum over `Fin (N + 1)` using `OrderedField.lt_trichotomy` into `Prop` (zero `Classical.choice`, zero `DecidableRel`). |
| [`L23260`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23260) | `shared_644_vfg_bool_and_elim` | — |
| [`L23269`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23269) | `shared_651_p186e_finSum_add` | — |
| [`L23273`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23273) | `shared_654_p188e_div_le_div_of_nonneg_of_le` | — |
| [`L23285`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23285) | `shared_657_sq_lt_sq_of_pos` | — |
| [`L23296`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23296) | `shared_665_ee_nat_trichotomy` | — |
| [`L23308`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23308) | `shared_669_sub_add_add_cancel` | — |
| [`L23318`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23318) | `shared_670_ar_add_lt_add_of_le_of_lt` | — |
| [`L23326`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23326) | `ptSym_div_eq_div_of_mul_eq` | — |
| [`L23338`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23338) | `shared_688_sq_add_eq_sq_sub_plus_four` | — |
| [`L23352`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23352) | `ptSym_four_mul` | — |
| [`L23357`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23357) | `shared_906_inv_ne_zero` | — |
| [`L23366`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23366) | `teng_div_div_eq_mul_div` | — |
| [`L23378`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23378) | `shared_701_inv_mul` | — |
| [`L23390`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23390) | `shared_703_three_ne_zero` | — |
| [`L23396`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23396) | `shared_716_div_lt_div_of_pos` | — |
| [`L23404`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23404) | `shared_727_sub_sub_sub_cancel_right` | — |
| [`L23413`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23413) | `shared_737_eq_of_mul_left_cancel` | Helper (`manRow_eq_of_mul_left_cancel`): Left multiplicative cancellation for `k ≠ 0`. |
| [`L23418`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23418) | `deadbt_div_le_div_of_nonneg_right` | — |
| [`L23425`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23425) | `shared_744_fin_exists_max` | Constructive recursive finite maximum over `Fin (N + 1)` via negation of `monTr_fin_exists_min` (zero `Classical.choice`, zero `DecidableRel`). |
| [`L23435`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23435) | `shared_761_eq_zero_of_mul_left_ne` | — |
| [`L23441`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23441) | `shared_783_neg_of_neg_mul_pos` | — |
| [`L23450`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23450) | `shared_792_rot2_pythagoras` | — |
| [`L23490`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23490) | `shared_805_div_mul_div` | — |
| [`L23499`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23499) | `shared_816_finSum_le` | — |
| [`L23508`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23508) | `shared_825_nonneg_of_mul_pos_left` | — |
| [`L23517`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23517) | `ord_mul_le_mul_of_nonneg_left` | — |
| [`L23529`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23529) | `shared_844_ecg_div_mul_two_half` | — |
| [`L23547`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23547) | `shared_847_p177f1_eq_zero_of_sq_eq_zero` | — |
| [`L23566`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23566) | `shared_857_div_lt_iff_lt_mul` | **Lemma 123.7 (`invCpl_div_lt_iff_lt_mul`)**: Positive-denominator upper bound equivalence `a / c < b ↔ a < b * c`. |
| [`L23581`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23581) | `shared_863_sub_lt_sub_right` | — |
| [`L23589`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23589) | `shared_870_sq_sub_comm` | Helper (`adiab_sq_sub_comm`): `sq (a - b) = sq (b - a)`. |
| [`L23597`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23597) | `shared_871_lt_of_sq_lt_sq_pos` | Constructive square-root monotonicity (`0 < a`, `0 < b`, `sq a < sq b → a < b`) proved purely via `b - a = (sq b - sq a) / (b + a) > 0` with zero… |
| [`L23618`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23618) | `shared_873_div_eq_iff_mul_eq` | — |
| [`L23628`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23628) | `pvPn_sub_sub_eq_add_sub` | — |
| [`L23634`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23634) | `shared_910_div_add_div` | — |
| [`L23647`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23647) | `shared_917_sq_sub_expand` | — |
| [`L23662`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23662) | `shared_922_p177g4_finSum_congr` | — |
| [`L23674`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23674) | `shared_928_sub_sub_sub_comm` | Local helper: discrete Schwarz mixed-difference commutation `(a - b) - (c - d) = (a - c) - (b - d)`. |
| [`L23688`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23688) | `shared_kronYd_sq_neg_sub` | — |
| [`L23695`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23695) | `shared_931_w02_mul_left_comm` | — |
| [`L23699`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23699) | `shared_937_div_div_eq_mul_div` | — |
| [`L23713`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23713) | `shared_944_add_lt_add` | — |
| [`L23723`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23723) | `shared_faultT_finSum_ite_eq_right` | — |
| [`L23738`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23738) | `shared_954_p186e_finSum_sub` | — |
| [`L23742`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23742) | `shared_960_sq_le_sq_of_nonneg` | — |
| [`L23750`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23750) | `nat_sub_add_cancel` | — |
| [`L23762`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23762) | `shared_977_finSum_succ_pos` | Zero-axiom inductive positivity helper for `finSum (n + 1)` of strictly positive terms. |
| [`L23776`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23776) | `shared_992_div_lt_iff_of_pos` | — |
| [`L23790`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23790) | `shared_999_p185g_div_sub_div` | — |
| [`L23806`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23806) | `shared_1013_lt_of_mul_pos_right` | Helper (`negFst_lt_of_mul_pos_right`): `0 < a * b` and `0 < b` imply `0 < a`. |
| [`L23813`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23813) | `NonOrderedField.div_div_eq_mul_div` | — |
| [`L23839`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23839) | `zcsBat_lt_of_mul_pos_left` | — |
| [`L23846`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean#L23846) | `heavTl_pos_eq_of_sq_eq` | — |
