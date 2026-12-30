# `FieldLean.Analysis.ConstructiveHyperbolicGronwallAndQuadrature`

- **Canonical Lean 4.15.0 Source:** [`FieldLean/Analysis/ConstructiveHyperbolicGronwallAndQuadrature.lean`](../../../FieldLean/Analysis/ConstructiveHyperbolicGronwallAndQuadrature.lean)
- **Verified Metrics:** `1,276` lines · `23` public theorems · `0` private theorems · `9` definitions/structures · **`0` axioms** (`trustLevel := 0` kernel reflection)
- **Navigation:** [← Master Theorem Index](../../THEOREM_INDEX.md)

## Module Overview

Constructive Quadratic Pell Units, Hyperbolic/Chebyshev Identities, FTC Quadrature, Differential Gronwall & Onsager Entropy Foundations Zero-axiom constructive real and rational analysis spanning Brahmagupta-Pell unit closure in `QuadExt`, hyperbolic addition and De Moivre power laws, Chebyshev and Dirichlet trigonometric telescoping sums, constructive FTC…

## Public Zero-Axiom Theorems (`23`)

| Line | Theorem | Summary |
| :---: | :--- | :--- |
| [`L30`](../../../FieldLean/Analysis/ConstructiveHyperbolicGronwallAndQuadrature.lean#L30) | `quadExt_conj_ring_automorphism_and_brahmagupta_norm_mul` | Galois conjugation on `QuadExt F d` is an involutive ring automorphism, sends `x * conj x` to `ofBase (norm x)`, and satisfies Brahmagupta–Fibonacci norm… |
| [`L61`](../../../FieldLean/Analysis/ConstructiveHyperbolicGronwallAndQuadrature.lean#L61) | `quadExt_pell_unit_group_closure_and_conjugate_inverse` | Pell norm-one units are closed under multiplication, Galois conjugation, and `quadExtPow`, satisfy `u ≠ 0` and `u⁻¹ = conj u`, and include universal Pell… |
| [`L139`](../../../FieldLean/Analysis/ConstructiveHyperbolicGronwallAndQuadrature.lean#L139) | `realCosh_realSinh_addition_and_double_angle_identities` | Constructive hyperbolic cosine and sine addition laws and double-angle identity over `CauchyReal`. |
| [`L199`](../../../FieldLean/Analysis/ConstructiveHyperbolicGronwallAndQuadrature.lean#L199) | `realCosh_difference_factorization_and_pythagorean_invariant` | Constructive hyperbolic Pythagorean invariant and `realCosh` difference factorization over `CauchyReal`. |
| [`L246`](../../../FieldLean/Analysis/ConstructiveHyperbolicGronwallAndQuadrature.lean#L246) | `realCosh_even_realSinh_odd_and_euler_decomposition` | **Evenness of `realCosh`, Oddness of `realSinh`, and Hyperbolic Euler Decomposition**. |
| [`L319`](../../../FieldLean/Analysis/ConstructiveHyperbolicGronwallAndQuadrature.lean#L319) | `realHyperbolic_de_moivre_power_identity` | **Constructive Hyperbolic De Moivre Power Identity** over `CauchyReal`. |
| [`L364`](../../../FieldLean/Analysis/ConstructiveHyperbolicGronwallAndQuadrature.lean#L364) | `realCos_realSin_product_to_sum_and_chebyshev_recurrence` | Constructive product-to-sum identities for `realCos` and `realSin` together with the Chebyshev three-term multiple-angle recurrence over `CauchyReal`. |
| [`L432`](../../../FieldLean/Analysis/ConstructiveHyperbolicGronwallAndQuadrature.lean#L432) | `realDirichlet_trigonometric_telescoping_sum` | Constructive Dirichlet trigonometric telescoping sum over `CauchyReal`: `∑_{k=0}^{N-1} 2 · sin δ · cos ((2k + 1) · δ) ≈ᵣ sin (2N · δ)`. |
| [`L464`](../../../FieldLean/Analysis/ConstructiveHyperbolicGronwallAndQuadrature.lean#L464) | `ftc_constructive_integration_by_parts` | Constructive Bishop–Bridges integration by parts on `[a, b]` (`a ≤ᵣ b`, `RealPos (b - a)`). |
| [`L522`](../../../FieldLean/Analysis/ConstructiveHyperbolicGronwallAndQuadrature.lean#L522) | `ftc_constructive_wronskian_boundary_integral_identity` | Constructive Green–Lagrange Wronskian boundary integral identity on `[a, b]`. |
| [`L584`](../../../FieldLean/Analysis/ConstructiveHyperbolicGronwallAndQuadrature.lean#L584) | `ftc_constructive_affine_function_trapezoid_and_midpoint_exact` | Constructive exactness of the trapezoidal and midpoint rules on affine `L(x) = m x + c`. |
| [`L626`](../../../FieldLean/Analysis/ConstructiveHyperbolicGronwallAndQuadrature.lean#L626) | `ftc_constructive_quadratic_parabola_simpson_rule_exact` | Constructive exactness of Simpson's 1/3 quadrature rule on `P(x) = α x² + β x + γ`. |
| [`L702`](../../../FieldLean/Analysis/ConstructiveHyperbolicGronwallAndQuadrature.lean#L702) | `gronwall_integrating_factor_uniform_derivative` | Constructive integrating-factor uniform derivative on `[a, b]`: for any `HasUniformDeriv V V' a b ωV` and damping rate `α`, `W(t) = e^{α t} V(t)` has uniform… |
| [`L757`](../../../FieldLean/Analysis/ConstructiveHyperbolicGronwallAndQuadrature.lean#L757) | `constructive_differential_gronwall_exponential_decay_bound` | Constructive continuum Grönwall differential inequality over `CauchyReal`: whenever `V'(t) + α V(t) ≤ᵣ 0` on `[a, b]`, `e^{α b} V(b) ≤ᵣ e^{α a} V(a)` and… |
| [`L815`](../../../FieldLean/Analysis/ConstructiveHyperbolicGronwallAndQuadrature.lean#L815) | `realExp_one_add_le_and_bregman_exponential_nonneg` | **Constructive Exponential Supporting-Tangent Bound & Bregman Divergence Non-Negativity**. For all `u : CauchyReal`, `1 + u ≤ᵣ realExp u`; hence for all… |
| [`L865`](../../../FieldLean/Analysis/ConstructiveHyperbolicGronwallAndQuadrature.lean#L865) | `legendre_fenchel_exp_neg_entropy_young_inequality` | **Constructive Thermodynamic Legendre–Fenchel Young Entropy-Exponential Conjugate Inequality**. For every potential `x : CauchyReal` and positive density… |
| [`L920`](../../../FieldLean/Analysis/ConstructiveHyperbolicGronwallAndQuadrature.lean#L920) | `detailed_balance_conductance_stationary_conservation_and_self_adjoint` | Reversible Markov conductance laws: probability conservation, stationarity, Dirichlet form, and rate ratio. |
| [`L980`](../../../FieldLean/Analysis/ConstructiveHyperbolicGronwallAndQuadrature.lean#L980) | `onsager_schnakenberg_conductance_entropy_production_nonneg` | Onsager-Schnakenberg symmetric conductance dissipation identity, non-negativity, and link-flux vanishing. |
| [`L1060`](../../../FieldLean/Analysis/ConstructiveHyperbolicGronwallAndQuadrature.lean#L1060) | `finVec_lagrange_double_sum_identity_and_cauchy_schwarz` | **Lagrange–Binet–Cauchy Double-Sum Identity & Constructive Cauchy–Schwarz Theorem**. |
| [`L1123`](../../../FieldLean/Analysis/ConstructiveHyperbolicGronwallAndQuadrature.lean#L1123) | `finVec_gram_matrix_determinant_2x2_and_polarized_parallelogram` | **2×2 Gram Determinant Nonnegativity, Rank-1 Vanishing & Jordan–von Neumann Parallelogram Law**. |
| [`L1172`](../../../FieldLean/Analysis/ConstructiveHyperbolicGronwallAndQuadrature.lean#L1172) | `ratSameDenom_fastAdd_eq_ratAdd` | Common-denominator binary rational sum acceleration: summing numerators in `Int` first and reducing once over `den` equals binary `FieldLeanRat` addition… |
| [`L1224`](../../../FieldLean/Analysis/ConstructiveHyperbolicGronwallAndQuadrature.lean#L1224) | `ratHomogeneousListSum_eq_iterated_add` | Homogeneous list sum acceleration: `fastHomogeneousRatListSum` (`O(k)` `Int` additions + `1` `mkRat` reduction) equals the iterated `FieldLeanRat` sum over… |
| [`L1257`](../../../FieldLean/Analysis/ConstructiveHyperbolicGronwallAndQuadrature.lean#L1257) | `ratHomogeneousListSum_eq_foldr_add` | Right-folded homogeneous list sum corollary: `fastHomogeneousRatListSum` also equals the right-folded iterated `FieldLeanRat` sum over the mapped rational list. |
