# Module 175: Constructive Non-Ordered Field Foundation (`NonOrderedField K`), Complex Quadratic Extension (`ComplexExt F`) with Total Multiplicative Inverse, Complex Phasor Tellegen–Poynting Cohomology & Cayley Scattering Unitarity

> **Lean 4.15.0 Module Source**: [`lean/modules/Module_175.lean`](../../lean/modules/Module_175.lean) (7,027 lines, **242 public + 296 private = 538 machine-verified theorems**, `0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`, `0` custom axioms)
> **Standalone Zero-Axiom Monograph**: [`lean/m175_non_ordered_field_complex_ext_monograph.lean`](../../lean/m175_non_ordered_field_complex_ext_monograph.lean) (8,011 lines, self-contained `Init`-only build)
> **Kernel Audit**: `242/242` `#print axioms` checks passing under `lean -DwarningAsError=true`
> **Date**: `2026-12-15`

## Intuitive Physical & Mathematical Walkthrough

Modules `M01–M174` construct time-domain discrete-gradient multiphysics over an abstract constructive `[OrderedField F]`. Extending `AxiomaticCircuits` directly into **complex AC phasor cohomology, complex immittance inversion ($Y = Z^{-1}$), negative-discriminant damped $RLC$ poles, and complex Smith-chart scattering unitarity** requires fields in which $i^2 = -1$—which provably admit **no** compatible field ordering. **Module 175** constructs this entire algebraic and physical foundation bottom-up in stock Lean 4.15.0 (`Init`-only) with **zero axioms**:

1. **Order-Free Constructive Field Foundation (`NonOrderedField K`)**: Decouples commutative field algebra, fraction calculus, $2 \times 2$ Cramer linear-system solvability, $\mathrm{GL}(2, K)$ Möbius composition, finite Fubini double-sum swaps, and discrete graph cohomology (`divergence`, `coboundary`, KCL, Green–Gauss adjointness, and Faraday–Tellegen virtual-power orthogonality) from `<`/`≤`, while providing a canonical forgetful instance `OrderedField.toNonOrderedField` for every `[OrderedField F]`.
2. **Quadratic Complex Extension (`ComplexExt F`) & Total Choice-Free Multiplicative Inverse**: Defines `ComplexExt F` ($\langle \mathrm{re}, \mathrm{im} \rangle \cong F[i]/(i^2 + 1)$) over any `[OrderedField F]` with total constructive inverse
   $$\mathrm{inv}\langle a, b \rangle = \left\langle \frac{a}{a^2 + b^2},\; \frac{-b}{a^2 + b^2} \right\rangle$$
   requiring **zero `if` branching, zero `DecidableEq F`, and zero `Classical.choice`**. Eliminating `OrderedField.lt_trichotomy` strictly into `Prop` proves `z ≠ 0 → 0 < normSq z`, full left/right multiplicative inverse cancellation (`z * inv z = 1`, `inv z * z = 1`), Brahmagupta–Fibonacci norm multiplicativity (`normSq (z * w) = normSq z * normSq w`), and `instance : NonOrderedField (ComplexExt F)`.
3. **Impossibility of Ordering `ComplexExt F` & Negative-Discriminant `RLC` Poles**: Proves that no `[OrderedField (ComplexExt F)]` compatible with `ComplexExt`'s ring operations can exist (since $i^2 = -1$ violates $x^2 \ge 0$ and $0 < 1$), while underdamped $RLC$ quadratics $(s + \alpha)^2 + \omega_d^2 > 0$ with zero real roots factor completely over `ComplexExt F` into conjugate poles $-\alpha \pm i\omega_d$.
4. **Sesquilinear Complex Phasor Tellegen, Complex Poynting, Brune Passivity & Smith-Chart Trichotomy**: Proves conjugation invariance of complex KCL, Sesquilinear Complex Tellegen orthogonality $\sum_e V_e \overline{I_e} = 0$, whole-network Complex Poynting splitting into active Joule dissipation $\sum G_e |V_e|^2 \ge 0$ and reactive magnetic-minus-electric power, Brune positive-real preservation $\operatorname{Re}(Z) > 0 \iff \operatorname{Re}(Z^{-1}) > 0$, complex Zobel & Boucherot `LCL` immittance gyrator identities, and the exact Smith-chart identity $1 - |\Gamma|^2 = 4 Z_0 \operatorname{Re}(Z)/|Z + Z_0|^2$ yielding the 3-way passivity/unitarity/amplification trichotomy ($|\Gamma|^2 < 1 \iff \operatorname{Re}(Z) > 0$, $|\Gamma|^2 = 1 \iff \operatorname{Re}(Z) = 0$, $|\Gamma|^2 > 1 \iff \operatorname{Re}(Z) < 0$), backed by concrete Gaussian-rational $\mathbb{Q}(i)$ and $50\,\Omega$ RF bench witnesses.

## Complete Index of Public Zero-Axiom Theorems (242 Public + 296 Private = 538 Total)

| ID | Lean 4 Symbol (`Module_175.lean`) | Line | Core Statement |
| :--- | :--- | :---: | :--- |
| `T001` | `ComplexExt.ext` | 122 | Zero-axiom machine-checked theorem `ComplexExt.ext` in stock Lean 4.15.0 (`Init`-only). |
| `T002` | `NonOrderedField.sub_eq_add_neg` | 145 | Subtraction rewrites as addition of the additive inverse: `a - b = a + (-b)`. |
| `T003` | `NonOrderedField.div_eq_mul_inv` | 149 | Division rewrites as multiplication by the multiplicative inverse: `a / b = a * inv b`. |
| `T004` | `NonOrderedField.mul_add` | 153 | Left distributivity of multiplication over addition: `a * (b + c) = a * b + a * c`. |
| `T005` | `NonOrderedField.add_mul` | 157 | Right distributivity of multiplication over addition: `(a + b) * c = a * c + b * c`. |
| `T006` | `NonOrderedField.add_left_cancel` | 161 | Left additive cancellation in `NonOrderedField K`: `a + b = a + c → b = c`. |
| `T007` | `NonOrderedField.add_right_cancel` | 172 | Right additive cancellation in `NonOrderedField K`: `a + c = b + c → a = b`. |
| `T008` | `NonOrderedField.eq_neg_of_add_eq_zero` | 177 | Uniqueness of the additive inverse: `a + b = 0 → b = -a`. |
| `T009` | `NonOrderedField.neg_zero` | 183 | Additive inverse of zero vanishes: `-(0 : K) = 0`. |
| `T010` | `NonOrderedField.neg_neg` | 188 | Double negation involution in `NonOrderedField K`: `-(-a) = a`. |
| `T011` | `NonOrderedField.eq_zero_of_neg_eq_zero` | 193 | Vanishing of additive inverse implies vanishing of the element: `-a = 0 → a = 0`. |
| `T012` | `NonOrderedField.sub_zero` | 200 | Subtracting zero leaves an element unchanged: `a - 0 = a`. |
| `T013` | `NonOrderedField.zero_sub` | 205 | Subtracting an element from zero yields its negation: `0 - a = -a`. |
| `T014` | `NonOrderedField.sub_self` | 210 | Self-subtraction vanishes identically: `a - a = 0`. |
| `T015` | `NonOrderedField.sub_eq_zero_iff` | 215 | Constructive equivalence `a - b = 0 ↔ a = b` in `NonOrderedField K`. |
| `T016` | `NonOrderedField.add_add_add_comm` | 225 | Four-term additive middle-exchange law: `(a + b) + (c + d) = (a + c) + (b + d)`. |
| `T017` | `NonOrderedField.neg_add` | 234 | Negation distributes over addition: `-(a + b) = (-a) + (-b)`. |
| `T018` | `NonOrderedField.neg_sub` | 246 | Negating a difference reverses operand order: `-(a - b) = b - a`. |
| `T019` | `NonOrderedField.sub_add_sub_comm` | 250 | Sum of two differences equals difference of sums: `(a - b) + (c - d) = (a + c) - (b + d)`. |
| `T020` | `NonOrderedField.sub_add_cancel` | 254 | Adding back a subtracted term cancels: `(a - b) + b = a`. |
| `T021` | `NonOrderedField.add_sub_cancel` | 260 | Subtracting an added term cancels: `(a + b) - b = a`. |
| `T022` | `NonOrderedField.sub_add_sub_cancel` | 266 | Telescoping difference cancellation: `(a - b) + (b - c) = a - c`. |
| `T023` | `NonOrderedField.mul_zero` | 274 | Right multiplication by zero annihilates: `a * 0 = 0`. |
| `T024` | `NonOrderedField.zero_mul` | 284 | Left multiplication by zero annihilates: `0 * a = 0`. |
| `T025` | `NonOrderedField.mul_neg` | 288 | Right factor negation pulls out of multiplication: `a * (-b) = -(a * b)`. |
| `T026` | `NonOrderedField.neg_mul` | 294 | Left factor negation pulls out of multiplication: `(-a) * b = -(a * b)`. |
| `T027` | `NonOrderedField.neg_mul_neg` | 298 | Sign cancellation in products of two negations: `(-a) * (-b) = a * b`. |
| `T028` | `NonOrderedField.mul_sub` | 302 | Left multiplication distributes over subtraction: `a * (b - c) = a * b - a * c`. |
| `T029` | `NonOrderedField.sub_mul` | 306 | Right multiplication distributes over subtraction: `(a - b) * c = a * c - b * c`. |
| `T030` | `NonOrderedField.mul_mul_mul_comm` | 310 | Four-factor multiplicative middle-exchange law: `(a * b) * (c * d) = (a * c) * (b * d)`. |
| `T031` | `NonOrderedField.sq_neg` | 319 | Evenness of squaring under negation: `sq (-a) = sq a`. |
| `T032` | `NonOrderedField.bilinear_four_term_identity` | 323 | Bilinear four-term distributive expansion: `(a + b) * (c + d) = a * c + a * d + b * c + b * d`. |
| `T033` | `NonOrderedField.sq_sub_sq` | 331 | Difference-of-squares factorization in `NonOrderedField K`: `sq a - sq b = (a + b) * (a - b)`. |
| `T034` | `NonOrderedField.add_sq` | 345 | Binomial square expansion of a sum: `sq (a + b) = sq a + 2 * a * b + sq b`. |
| `T035` | `NonOrderedField.sub_sq` | 358 | Binomial square expansion of a difference: `sq (a - b) = sq a - 2 * a * b + sq b`. |
| `T036` | `NonOrderedField.mul_ite_zero` | 366 | Scalar multiplication commutes into zero-branched decidable conditionals. |
| `T037` | `NonOrderedField.one_ne_zero` | 520 | Non-triviality `1 ≠ 0` in any `NonOrderedField K`. |
| `T038` | `NonOrderedField.mul_ne_zero` | 524 | Constructive domain property: product of two nonzero elements in `K` is nonzero. |
| `T039` | `NonOrderedField.eq_of_mul_left_cancel` | 535 | Constructive left multiplicative cancellation for nonzero `k : K`. |
| `T040` | `NonOrderedField.eq_of_mul_right_cancel` | 546 | Constructive right multiplicative cancellation for nonzero `k : K`. |
| `T041` | `NonOrderedField.eq_zero_of_mul_eq_zero_left` | 551 | Constructive zero-divisor elimination cancelling a nonzero left factor (`a * b = 0 → a ≠ 0 → b = 0`). |
| `T042` | `NonOrderedField.eq_zero_of_mul_eq_zero_right` | 555 | Constructive zero-divisor elimination cancelling a nonzero right factor (`a * b = 0 → b ≠ 0 → a = 0`). |
| `T043` | `NonOrderedField.eq_inv_of_mul_eq_one` | 559 | Uniqueness of multiplicative inverse: `a * b = 1 → b = inv a` (deriving `a ≠ 0` constructively). |
| `T044` | `NonOrderedField.inv_one` | 576 | Multiplicative inverse of `1` is `1`. |
| `T045` | `NonOrderedField.inv_ne_zero` | 580 | Multiplicative inverse of a nonzero element is nonzero. |
| `T046` | `NonOrderedField.inv_inv` | 590 | Involutive law `inv (inv a) = a` for nonzero `a : K`. |
| `T047` | `NonOrderedField.inv_neg` | 594 | Odd symmetry `inv (-a) = -(inv a)` for nonzero `a : K`. |
| `T048` | `NonOrderedField.inv_mul_distrib` | 600 | Multiplicative inverse distributes over products of nonzero elements. |
| `T049` | `NonOrderedField.mul_div_cancel_left` | 610 | Left multiplication cancels division: `a * (b / a) = b` for `a ≠ 0`. |
| `T050` | `NonOrderedField.div_mul_cancel` | 616 | Division followed by right multiplication cancels: `(a / b) * b = a` for `b ≠ 0`. |
| `T051` | `NonOrderedField.mul_div_cancel_right` | 620 | Right multiplication followed by division cancels: `(a * b) / b = a` for `b ≠ 0`. |
| `T052` | `NonOrderedField.div_self` | 625 | Self-division `a / a = 1` for nonzero `a : K`. |
| `T053` | `NonOrderedField.zero_div` | 629 | Zero numerator division `0 / a = 0` for any `a : K`. |
| `T054` | `NonOrderedField.div_one` | 633 | Division by unity `a / 1 = a` for any `a : K`. |
| `T055` | `NonOrderedField.eq_div_iff_mul_eq` | 637 | Division-multiplication equivalence `a = c / b ↔ b * a = c` for `b ≠ 0`. |
| `T056` | `NonOrderedField.div_eq_div_iff` | 648 | Cross-multiplication characterization of fraction equality `a / b = c / d ↔ a * d = c * b`. |
| `T057` | `NonOrderedField.div_add_div_same` | 669 | Addition of fractions over a common denominator. |
| `T058` | `NonOrderedField.div_sub_div_same` | 674 | Subtraction of fractions over a common denominator. |
| `T059` | `NonOrderedField.div_add_div` | 679 | Addition of fractions over arbitrary nonzero denominators `b ≠ 0`, `d ≠ 0`. |
| `T060` | `NonOrderedField.div_sub_div` | 696 | Subtraction of fractions over arbitrary nonzero denominators `b ≠ 0`, `d ≠ 0`. |
| `T061` | `NonOrderedField.div_mul_div` | 713 | Multiplication of fractions `(a / b) * (c / d) = (a * c) / (b * d)` for `b ≠ 0`, `d ≠ 0`. |
| `T062` | `NonOrderedField.div_div` | 723 | Iterated division `(a / b) / c = a / (b * c)` for `b ≠ 0`, `c ≠ 0`. |
| `T063` | `NonOrderedField.inv_div` | 733 | Multiplicative inverse of a quotient `inv (a / b) = b / a` for `a ≠ 0`, `b ≠ 0`. |
| `T064` | `NonOrderedField.det2x2_mul` | 746 | Multiplicative homomorphism `det(A B) = det(A) * det(B)` for 2×2 matrices over `K`. |
| `T065` | `NonOrderedField.cramer_2x2_solution_satisfies` | 816 | **2×2 Cramer Existence over `NonOrderedField K`**: Whenever `det2x2 a b c d ≠ 0`, `x = (e * d - b * f) / det2x2 a b c d` and `y = (a * f - e * c) / det2x2 a... |
| `T066` | `NonOrderedField.cramer_2x2_unique` | 879 | **2×2 Cramer Uniqueness over `NonOrderedField K`**: Any solution `(x, y)` of `a * x + b * y = e` and `c * x + d * y = f` with `det2x2 a b c d ≠ 0` must equal... |
| `T067` | `NonOrderedField.mobius_compose_numerator_denominator` | 929 | **GL(2, K) Möbius Fractional Linear Composition**: Composing `T₁(z) = (a1 * z + b1) / (c1 * z + d1)` with `z = T₂(w) = (a2 * w + b2) / (c2 * w + d2)` equals... |
| `T068` | `m175_nof_finSum_congr` | 1163 | Pointwise congruence of finite sums over `[NonOrderedField K]` (zero `funext` / `Quot.sound`). |
| `T069` | `m175_nof_finSum_zero` | 1174 | Finite sum of identically zero terms vanishes over `[NonOrderedField K]`. |
| `T070` | `m175_nof_finSum_add` | 1182 | Additivity of `m175_nof_finSum` over `[NonOrderedField K]`. |
| `T071` | `m175_nof_finSum_neg` | 1195 | Negation commutes with `m175_nof_finSum` over `[NonOrderedField K]`. |
| `T072` | `m175_nof_finSum_sub` | 1206 | Subtraction commutes with `m175_nof_finSum` over `[NonOrderedField K]`. |
| `T073` | `m175_nof_mul_finSum` | 1219 | Left scalar multiplication distributes into `m175_nof_finSum` over `[NonOrderedField K]`. |
| `T074` | `m175_nof_finSum_mul` | 1229 | Right scalar multiplication distributes into `m175_nof_finSum` over `[NonOrderedField K]`. |
| `T075` | `m175_nof_finSum_comm` | 1240 | **Order-Free Discrete Fubini Theorem (`m175_nof_finSum_comm`)**: Double finite sums commute identically over any `[NonOrderedField K]`. |
| `T076` | `m175_nof_finSum_ite_eq` | 1256 | **Order-Free Kronecker Delta Collapse (`m175_nof_finSum_ite_eq`)**: Summing a Kronecker-delta indicator over `Fin n` extracts `g v0` over any `[NonOrderedFie... |
| `T077` | `m175_nof_dot_comm` | 1296 | Symmetry of the bilinear pairing `m175_nof_dot` over commutative `[NonOrderedField K]`. |
| `T078` | `m175_nof_dot_add_left` | 1301 | Left additivity of `m175_nof_dot` over `[NonOrderedField K]`. |
| `T079` | `m175_nof_dot_add_right` | 1311 | Right additivity of `m175_nof_dot` over `[NonOrderedField K]`. |
| `T080` | `m175_nof_dot_sub_left` | 1321 | Left subtraction linearity of `m175_nof_dot` over `[NonOrderedField K]`. |
| `T081` | `m175_nof_dot_zero_right` | 1331 | Pairing against an identically zero vector vanishes over `[NonOrderedField K]`. |
| `T082` | `m175_nof_divergence_add` | 1341 | Linearity of discrete divergence under edge-flow superposition over `[NonOrderedField K]`. |
| `T083` | `m175_nof_coboundary_const_zero` | 1362 | Potential gauge invariance: constant node potential lies in `ker(d⁰)` over `[NonOrderedField K]`. |
| `T084` | `m175_nof_finSum_divergence_zero` | 1370 | **Order-Free Global Divergence Cancellation (`∑_v (∂₁ i)(v) = 0`)**: Every directed edge exits one source vertex and enters one destination vertex, so the su... |
| `T085` | `m175_nof_emergent_global_charge_conservation` | 1390 | **Order-Free Emergent Global Charge Conservation**: From local nodal inflow continuity (`dq_node v = - divergence G i v`) over any `[NonOrderedField K]` (inc... |
| `T086` | `m175_nof_emergent_kcl` | 1404 | **Order-Free Emergent KCL**: Local continuity combined with nodal Gauss neutrality (`dq_node v = 0`) forces `m175_nof_divergence G i v = 0` at every vertex o... |
| `T087` | `m175_nof_discrete_green_gauss` | 1414 | **Order-Free Discrete Green-Gauss Adjoint Identity (`⟨d⁰ phi, i⟩_E = ⟨phi, ∂₁ i⟩_V`)**: Proved purely via `m175_nof_finSum_comm` and `m175_nof_finSum_ite_eq`... |
| `T088` | `m175_nof_emergent_faraday_tellegen` | 1448 | **Order-Free Emergent Faraday-Tellegen Identity**: For any divergence-free 1-chain `i` (`∂₁ i = 0`) and Faraday edge decomposition `v = d⁰ phi - dPhi` over `... |
| `T089` | `m175_nof_emergent_faraday_loop_law` | 1465 | **Order-Free Emergent Faraday Cycle Law**: Around any closed 1-cycle `c` (`∂₁ c = 0`) over `[NonOrderedField K]` (including AC phasor magnetic-flux linkage `... |
| `T090` | `m175_nof_pure_kvl_tellegen_orthogonality` | 1478 | **Order-Free Pure KVL Tellegen Orthogonality**: Whenever `∂₁ i = 0` and `v = d⁰ phi` (zero non-exact inductive magnetic flux linkage `dPhi = 0`), `⟨v, i⟩ = 0... |
| `T091` | `m175_nof_finSum_eq_ordered_finSum` | 1492 | Exact conservativity bridge: over any `[OrderedField F]` equipped with its forgetful `OrderedField.toNonOrderedField` instance, `m175_nof_finSum` agrees iden... |
| `T092` | `m175_nof_dot_eq_ordered_dot` | 1501 | Exact conservativity bridge for bilinear pairing `m175_nof_dot` vs `dot` over `[OrderedField F]`. |
| `T093` | `m175_nof_divergence_eq_ordered_divergence` | 1506 | Exact conservativity bridge for discrete divergence over `[OrderedField F]`. |
| `T094` | `m175_nof_coboundary_eq_ordered_coboundary` | 1512 | Exact conservativity bridge for discrete coboundary over `[OrderedField F]`. |
| `T095` | `ComplexExt.re_add` | 1578 | Zero-axiom machine-checked theorem `ComplexExt.re_add` in stock Lean 4.15.0 (`Init`-only). |
| `T096` | `ComplexExt.im_add` | 1580 | Zero-axiom machine-checked theorem `ComplexExt.im_add` in stock Lean 4.15.0 (`Init`-only). |
| `T097` | `ComplexExt.re_neg` | 1582 | Zero-axiom machine-checked theorem `ComplexExt.re_neg` in stock Lean 4.15.0 (`Init`-only). |
| `T098` | `ComplexExt.im_neg` | 1584 | Zero-axiom machine-checked theorem `ComplexExt.im_neg` in stock Lean 4.15.0 (`Init`-only). |
| `T099` | `ComplexExt.re_sub` | 1586 | Zero-axiom machine-checked theorem `ComplexExt.re_sub` in stock Lean 4.15.0 (`Init`-only). |
| `T100` | `ComplexExt.im_sub` | 1588 | Zero-axiom machine-checked theorem `ComplexExt.im_sub` in stock Lean 4.15.0 (`Init`-only). |
| `T101` | `ComplexExt.re_mul` | 1590 | Zero-axiom machine-checked theorem `ComplexExt.re_mul` in stock Lean 4.15.0 (`Init`-only). |
| `T102` | `ComplexExt.im_mul` | 1592 | Zero-axiom machine-checked theorem `ComplexExt.im_mul` in stock Lean 4.15.0 (`Init`-only). |
| `T103` | `ComplexExt.re_smul` | 1594 | Zero-axiom machine-checked theorem `ComplexExt.re_smul` in stock Lean 4.15.0 (`Init`-only). |
| `T104` | `ComplexExt.im_smul` | 1596 | Zero-axiom machine-checked theorem `ComplexExt.im_smul` in stock Lean 4.15.0 (`Init`-only). |
| `T105` | `ComplexExt.sub_def` | 1600 | Zero-axiom machine-checked theorem `ComplexExt.sub_def` in stock Lean 4.15.0 (`Init`-only). |
| `T106` | `ComplexExt.add_assoc` | 1604 | Zero-axiom machine-checked theorem `ComplexExt.add_assoc` in stock Lean 4.15.0 (`Init`-only). |
| `T107` | `ComplexExt.add_comm` | 1608 | Zero-axiom machine-checked theorem `ComplexExt.add_comm` in stock Lean 4.15.0 (`Init`-only). |
| `T108` | `ComplexExt.zero_add` | 1612 | Zero-axiom machine-checked theorem `ComplexExt.zero_add` in stock Lean 4.15.0 (`Init`-only). |
| `T109` | `ComplexExt.add_zero` | 1616 | Zero-axiom machine-checked theorem `ComplexExt.add_zero` in stock Lean 4.15.0 (`Init`-only). |
| `T110` | `ComplexExt.neg_add_cancel` | 1620 | Zero-axiom machine-checked theorem `ComplexExt.neg_add_cancel` in stock Lean 4.15.0 (`Init`-only). |
| `T111` | `ComplexExt.add_neg_cancel` | 1624 | Zero-axiom machine-checked theorem `ComplexExt.add_neg_cancel` in stock Lean 4.15.0 (`Init`-only). |
| `T112` | `ComplexExt.mul_assoc` | 1628 | Zero-axiom machine-checked theorem `ComplexExt.mul_assoc` in stock Lean 4.15.0 (`Init`-only). |
| `T113` | `ComplexExt.mul_comm` | 1632 | Zero-axiom machine-checked theorem `ComplexExt.mul_comm` in stock Lean 4.15.0 (`Init`-only). |
| `T114` | `ComplexExt.one_mul` | 1642 | Zero-axiom machine-checked theorem `ComplexExt.one_mul` in stock Lean 4.15.0 (`Init`-only). |
| `T115` | `ComplexExt.mul_one` | 1651 | Zero-axiom machine-checked theorem `ComplexExt.mul_one` in stock Lean 4.15.0 (`Init`-only). |
| `T116` | `ComplexExt.left_distrib` | 1654 | Zero-axiom machine-checked theorem `ComplexExt.left_distrib` in stock Lean 4.15.0 (`Init`-only). |
| `T117` | `ComplexExt.right_distrib` | 1665 | Zero-axiom machine-checked theorem `ComplexExt.right_distrib` in stock Lean 4.15.0 (`Init`-only). |
| `T118` | `ComplexExt.zero_ne_one` | 1668 | Zero-axiom machine-checked theorem `ComplexExt.zero_ne_one` in stock Lean 4.15.0 (`Init`-only). |
| `T119` | `ComplexExt.neg_zero` | 1675 | Zero-axiom machine-checked theorem `ComplexExt.neg_zero` in stock Lean 4.15.0 (`Init`-only). |
| `T120` | `ComplexExt.neg_neg` | 1678 | Zero-axiom machine-checked theorem `ComplexExt.neg_neg` in stock Lean 4.15.0 (`Init`-only). |
| `T121` | `ComplexExt.mul_zero` | 1682 | Zero-axiom machine-checked theorem `ComplexExt.mul_zero` in stock Lean 4.15.0 (`Init`-only). |
| `T122` | `ComplexExt.zero_mul` | 1691 | Zero-axiom machine-checked theorem `ComplexExt.zero_mul` in stock Lean 4.15.0 (`Init`-only). |
| `T123` | `ComplexExt.mul_neg` | 1694 | Zero-axiom machine-checked theorem `ComplexExt.mul_neg` in stock Lean 4.15.0 (`Init`-only). |
| `T124` | `ComplexExt.neg_mul` | 1704 | Zero-axiom machine-checked theorem `ComplexExt.neg_mul` in stock Lean 4.15.0 (`Init`-only). |
| `T125` | `ComplexExt.sub_self` | 1707 | Zero-axiom machine-checked theorem `ComplexExt.sub_self` in stock Lean 4.15.0 (`Init`-only). |
| `T126` | `ComplexExt.I_mul_I` | 1712 | Zero-axiom machine-checked theorem `ComplexExt.I_mul_I` in stock Lean 4.15.0 (`Init`-only). |
| `T127` | `ComplexExt.I_mul_I_add_one` | 1721 | Zero-axiom machine-checked theorem `ComplexExt.I_mul_I_add_one` in stock Lean 4.15.0 (`Init`-only). |
| `T128` | `ComplexExt.I_pow_three` | 1724 | Zero-axiom machine-checked theorem `ComplexExt.I_pow_three` in stock Lean 4.15.0 (`Init`-only). |
| `T129` | `ComplexExt.I_pow_four` | 1727 | Zero-axiom machine-checked theorem `ComplexExt.I_pow_four` in stock Lean 4.15.0 (`Init`-only). |
| `T130` | `ComplexExt.decomp_re_im` | 1730 | Zero-axiom machine-checked theorem `ComplexExt.decomp_re_im` in stock Lean 4.15.0 (`Init`-only). |
| `T131` | `ComplexExt.ofReal_zero` | 1741 | Zero-axiom machine-checked theorem `ComplexExt.ofReal_zero` in stock Lean 4.15.0 (`Init`-only). |
| `T132` | `ComplexExt.ofReal_one` | 1743 | Zero-axiom machine-checked theorem `ComplexExt.ofReal_one` in stock Lean 4.15.0 (`Init`-only). |
| `T133` | `ComplexExt.ofReal_add` | 1745 | Zero-axiom machine-checked theorem `ComplexExt.ofReal_add` in stock Lean 4.15.0 (`Init`-only). |
| `T134` | `ComplexExt.ofReal_neg` | 1748 | Zero-axiom machine-checked theorem `ComplexExt.ofReal_neg` in stock Lean 4.15.0 (`Init`-only). |
| `T135` | `ComplexExt.ofReal_sub` | 1751 | Zero-axiom machine-checked theorem `ComplexExt.ofReal_sub` in stock Lean 4.15.0 (`Init`-only). |
| `T136` | `ComplexExt.ofReal_mul` | 1754 | Zero-axiom machine-checked theorem `ComplexExt.ofReal_mul` in stock Lean 4.15.0 (`Init`-only). |
| `T137` | `ComplexExt.ofReal_inj` | 1762 | Zero-axiom machine-checked theorem `ComplexExt.ofReal_inj` in stock Lean 4.15.0 (`Init`-only). |
| `T138` | `ComplexExt.conj_zero` | 1767 | Zero-axiom machine-checked theorem `ComplexExt.conj_zero` in stock Lean 4.15.0 (`Init`-only). |
| `T139` | `ComplexExt.conj_one` | 1770 | Zero-axiom machine-checked theorem `ComplexExt.conj_one` in stock Lean 4.15.0 (`Init`-only). |
| `T140` | `ComplexExt.conj_I` | 1773 | Zero-axiom machine-checked theorem `ComplexExt.conj_I` in stock Lean 4.15.0 (`Init`-only). |
| `T141` | `ComplexExt.conj_ofReal` | 1776 | Zero-axiom machine-checked theorem `ComplexExt.conj_ofReal` in stock Lean 4.15.0 (`Init`-only). |
| `T142` | `ComplexExt.conj_conj` | 1779 | Zero-axiom machine-checked theorem `ComplexExt.conj_conj` in stock Lean 4.15.0 (`Init`-only). |
| `T143` | `ComplexExt.conj_add` | 1782 | Zero-axiom machine-checked theorem `ComplexExt.conj_add` in stock Lean 4.15.0 (`Init`-only). |
| `T144` | `ComplexExt.conj_neg` | 1785 | Zero-axiom machine-checked theorem `ComplexExt.conj_neg` in stock Lean 4.15.0 (`Init`-only). |
| `T145` | `ComplexExt.conj_sub` | 1787 | Zero-axiom machine-checked theorem `ComplexExt.conj_sub` in stock Lean 4.15.0 (`Init`-only). |
| `T146` | `ComplexExt.conj_mul` | 1790 | Zero-axiom machine-checked theorem `ComplexExt.conj_mul` in stock Lean 4.15.0 (`Init`-only). |
| `T147` | `ComplexExt.add_conj` | 1798 | Zero-axiom machine-checked theorem `ComplexExt.add_conj` in stock Lean 4.15.0 (`Init`-only). |
| `T148` | `ComplexExt.sub_conj` | 1801 | Zero-axiom machine-checked theorem `ComplexExt.sub_conj` in stock Lean 4.15.0 (`Init`-only). |
| `T149` | `ComplexExt.normSq_zero` | 1994 | Zero-axiom machine-checked theorem `ComplexExt.normSq_zero` in stock Lean 4.15.0 (`Init`-only). |
| `T150` | `ComplexExt.normSq_one` | 1998 | Zero-axiom machine-checked theorem `ComplexExt.normSq_one` in stock Lean 4.15.0 (`Init`-only). |
| `T151` | `ComplexExt.normSq_I` | 2002 | Zero-axiom machine-checked theorem `ComplexExt.normSq_I` in stock Lean 4.15.0 (`Init`-only). |
| `T152` | `ComplexExt.normSq_ofReal` | 2006 | Zero-axiom machine-checked theorem `ComplexExt.normSq_ofReal` in stock Lean 4.15.0 (`Init`-only). |
| `T153` | `ComplexExt.normSq_conj` | 2010 | Zero-axiom machine-checked theorem `ComplexExt.normSq_conj` in stock Lean 4.15.0 (`Init`-only). |
| `T154` | `ComplexExt.normSq_neg` | 2016 | Zero-axiom machine-checked theorem `ComplexExt.normSq_neg` in stock Lean 4.15.0 (`Init`-only). |
| `T155` | `ComplexExt.normSq_nonneg` | 2022 | Zero-axiom machine-checked theorem `ComplexExt.normSq_nonneg` in stock Lean 4.15.0 (`Init`-only). |
| `T156` | `ComplexExt.normSq_pos_of_ne_zero` | 2027 | Zero-axiom machine-checked theorem `ComplexExt.normSq_pos_of_ne_zero` in stock Lean 4.15.0 (`Init`-only). |
| `T157` | `ComplexExt.normSq_ne_zero_of_ne_zero` | 2056 | Zero-axiom machine-checked theorem `ComplexExt.normSq_ne_zero_of_ne_zero` in stock Lean 4.15.0 (`Init`-only). |
| `T158` | `ComplexExt.normSq_eq_zero_iff` | 2059 | Zero-axiom machine-checked theorem `ComplexExt.normSq_eq_zero_iff` in stock Lean 4.15.0 (`Init`-only). |
| `T159` | `ComplexExt.mul_conj_eq_ofReal_normSq` | 2105 | Zero-axiom machine-checked theorem `ComplexExt.mul_conj_eq_ofReal_normSq` in stock Lean 4.15.0 (`Init`-only). |
| `T160` | `ComplexExt.conj_mul_eq_ofReal_normSq` | 2116 | Zero-axiom machine-checked theorem `ComplexExt.conj_mul_eq_ofReal_normSq` in stock Lean 4.15.0 (`Init`-only). |
| `T161` | `ComplexExt.normSq_mul` | 2121 | **Brahmagupta–Fibonacci Identity**: `normSq (z * w) = normSq z * normSq w`. |
| `T162` | `ComplexExt.div_def` | 2135 | Zero-axiom machine-checked theorem `ComplexExt.div_def` in stock Lean 4.15.0 (`Init`-only). |
| `T163` | `ComplexExt.inv_eq_conj_smul_inv_normSq` | 2137 | Zero-axiom machine-checked theorem `ComplexExt.inv_eq_conj_smul_inv_normSq` in stock Lean 4.15.0 (`Init`-only). |
| `T164` | `ComplexExt.mul_inv_cancel` | 2145 | Zero-axiom machine-checked theorem `ComplexExt.mul_inv_cancel` in stock Lean 4.15.0 (`Init`-only). |
| `T165` | `ComplexExt.inv_mul_cancel` | 2168 | Zero-axiom machine-checked theorem `ComplexExt.inv_mul_cancel` in stock Lean 4.15.0 (`Init`-only). |
| `T166` | `ComplexExt.inv_zero` | 2190 | Zero-axiom machine-checked theorem `ComplexExt.inv_zero` in stock Lean 4.15.0 (`Init`-only). |
| `T167` | `ComplexExt.inv_one` | 2197 | Zero-axiom machine-checked theorem `ComplexExt.inv_one` in stock Lean 4.15.0 (`Init`-only). |
| `T168` | `ComplexExt.inv_I` | 2200 | Zero-axiom machine-checked theorem `ComplexExt.inv_I` in stock Lean 4.15.0 (`Init`-only). |
| `T169` | `ComplexExt.inv_ofReal` | 2210 | Zero-axiom machine-checked theorem `ComplexExt.inv_ofReal` in stock Lean 4.15.0 (`Init`-only). |
| `T170` | `ComplexExt.conj_inv` | 2220 | Zero-axiom machine-checked theorem `ComplexExt.conj_inv` in stock Lean 4.15.0 (`Init`-only). |
| `T171` | `ComplexExt.normSq_inv` | 2227 | Zero-axiom machine-checked theorem `ComplexExt.normSq_inv` in stock Lean 4.15.0 (`Init`-only). |
| `T172` | `ComplexExt.inv_ne_zero` | 2240 | Zero-axiom machine-checked theorem `ComplexExt.inv_ne_zero` in stock Lean 4.15.0 (`Init`-only). |
| `T173` | `ComplexExt.inv_inv` | 2246 | Zero-axiom machine-checked theorem `ComplexExt.inv_inv` in stock Lean 4.15.0 (`Init`-only). |
| `T174` | `ComplexExt.inv_neg` | 2249 | Zero-axiom machine-checked theorem `ComplexExt.inv_neg` in stock Lean 4.15.0 (`Init`-only). |
| `T175` | `ComplexExt.inv_mul_distrib` | 2256 | Zero-axiom machine-checked theorem `ComplexExt.inv_mul_distrib` in stock Lean 4.15.0 (`Init`-only). |
| `T176` | `ComplexExt.div_self` | 2266 | Zero-axiom machine-checked theorem `ComplexExt.div_self` in stock Lean 4.15.0 (`Init`-only). |
| `T177` | `ComplexExt.div_one` | 2269 | Zero-axiom machine-checked theorem `ComplexExt.div_one` in stock Lean 4.15.0 (`Init`-only). |
| `T178` | `ComplexExt.zero_div` | 2272 | Zero-axiom machine-checked theorem `ComplexExt.zero_div` in stock Lean 4.15.0 (`Init`-only). |
| `T179` | `ComplexExt.mul_div_cancel_left` | 2275 | Zero-axiom machine-checked theorem `ComplexExt.mul_div_cancel_left` in stock Lean 4.15.0 (`Init`-only). |
| `T180` | `ComplexExt.div_mul_cancel` | 2279 | Zero-axiom machine-checked theorem `ComplexExt.div_mul_cancel` in stock Lean 4.15.0 (`Init`-only). |
| `T181` | `ComplexExt.mul_div_cancel_right` | 2283 | Zero-axiom machine-checked theorem `ComplexExt.mul_div_cancel_right` in stock Lean 4.15.0 (`Init`-only). |
| `T182` | `m175_order_no_sum_of_squares_eq_neg_one_in_ordered_field` | 2692 | **Theorem 6.1 (`m175_order_no_sum_of_squares_eq_neg_one_in_ordered_field`)**: Over any `[OrderedField K]`, no element `j : K` can satisfy `j * j = -(1 : K)`.... |
| `T183` | `m175_order_two_squares_sum_ne_neg_one_in_ordered_field` | 2705 | **Theorem 6.2 (`m175_order_two_squares_sum_ne_neg_one_in_ordered_field`)**: Over any `[OrderedField K]`, no pair `a b : K` can satisfy `sq a + sq b = -(1 : K)`. |
| `T184` | `m175_order_complex_ext_no_pointwise_compatible_ordered_field` | 2719 | **Theorem 6.3 (`m175_order_complex_ext_no_pointwise_compatible_ordered_field`)**: For any `[OrderedField F]`, there does NOT exist any `inst : OrderedField (... |
| `T185` | `m175_order_complex_ext_no_compatible_ordered_field` | 2746 | **Theorem 6.4 (`m175_order_complex_ext_no_compatible_ordered_field`)**: For any `[OrderedField F]`, there does NOT exist an `inst : OrderedField (ComplexExt... |
| `T186` | `m175_rlc_quad_underdamped_no_real_pole` | 2792 | **Theorem 6.5 (`m175_rlc_quad_underdamped_no_real_pole`)**: For an underdamped `RLC` characteristic quadratic `P_real(s) = sq (s + alpha) + sq omega_d` over... |
| `T187` | `m175_rlc_quad_complex_poly_def` | 2804 | **Theorem 6.6 (`m175_rlc_quad_complex_poly_def`)**: Definitional unfolding and real-axis completion-of-the-square embedding for `m175_rlc_quad_poly`: `m175_r... |
| `T188` | `m175_rlc_quad_negative_discriminant_and_no_embedded_real_root` | 2825 | **Theorem 6.7 (`m175_rlc_quad_negative_discriminant_and_no_embedded_real_root`)**: In the underdamped regime `omega_d ≠ 0`, the quadratic discriminant `Δ = s... |
| `T189` | `m175_rlc_quad_vieta_sum_product_and_pole_separation` | 2865 | **Theorem 6.8 (`m175_rlc_quad_vieta_sum_product_and_pole_separation`)**: Vieta's exact pole sum, pole product, imaginary pole separation, and distinctness in... |
| `T190` | `m175_rlc_quad_conjugate_poles_factorization` | 2925 | **Theorem 6.9 (`m175_rlc_quad_conjugate_poles_factorization`)**: Exact conjugate-pole linear factorization of the complex `RLC` characteristic quadratic over... |
| `T191` | `m175_rlc_quad_both_conjugate_poles_are_exact_roots` | 2946 | **Theorem 6.10 (`m175_rlc_quad_both_conjugate_poles_are_exact_roots`)**: Both `s_plus = ⟨-alpha, omega_d⟩` and `s_minus = ⟨-alpha, -omega_d⟩` are exact roots... |
| `T192` | `m175_rlc_quad_resolvent_partial_fraction_decomposition` | 2963 | **Theorem 6.11 (`m175_rlc_quad_resolvent_partial_fraction_decomposition`)**: When `omega_d ≠ 0`, the pole separation `s_plus - s_minus` is nonzero with expli... |
| `T193` | `m175_rlc_quad_resolvent_exact_inverse_partial_fractions` | 3029 | **Theorem 6.12 (`m175_rlc_quad_resolvent_exact_inverse_partial_fractions`)**: Away from the two conjugate poles (`s ≠ s_plus`, `s ≠ s_minus`) with `omega_d ≠... |
| `T194` | `m175_rlc_quad_quality_factor_pole_angle_invariant` | 3085 | **Theorem 6.13 (`m175_rlc_quad_quality_factor_pole_angle_invariant`)**: When `alpha > 0`, `omega_d > 0`, `omega_0 > 0`, and `sq omega_0 = sq alpha + sq omega... |
| `T195` | `m175_phasor_finSumC_re_im` | 3411 | **Theorem 7.1 (`m175_phasor_finSumC_re_im`)**: Real and imaginary parts commute identically with `m175_phasor_finSumC`. |
| `T196` | `m175_phasor_finSumC_conj` | 3420 | **Theorem 7.2 (`m175_phasor_finSumC_conj`)**: Complex conjugation is an exact additive automorphism over finite phasor sums: `conj (∑_k f_k) = ∑_k conj(f_k)`. |
| `T197` | `m175_phasor_finSumC_add_sub` | 3428 | **Theorem 7.3 (`m175_phasor_finSumC_add_sub`)**: Exact additive and subtractive linearity of `m175_phasor_finSumC`. |
| `T198` | `m175_phasor_finSumC_comm` | 3439 | **Theorem 7.4 (`m175_phasor_finSumC_comm`)**: Double-sum Fubini commutation for complex phasor arrays over `Fin n × Fin m`. |
| `T199` | `m175_phasor_divergenceC_coboundaryC_re_im` | 3465 | **Theorem 7.5 (`m175_phasor_divergenceC_coboundaryC_re_im`)**: Complex phasor divergence and coboundary decompose cleanly into the real Module-4 `divergence`... |
| `T200` | `m175_phasor_global_charge_conservationC` | 3496 | **Theorem 7.6 (`m175_phasor_global_charge_conservationC`)**: For every complex branch phasor field `I_branch` on any `CircuitGraph V E`, the sum of complex n... |
| `T201` | `m175_phasor_conj_commutes_with_divergenceC` | 3527 | **Theorem 7.7 (`m175_phasor_conj_commutes_with_divergenceC`)**: Complex conjugation commutes with the graph divergence operator `m175_phasor_divergenceC` bec... |
| `T202` | `m175_phasor_kcl_conj_invariance` | 3541 | **Theorem 7.8 (`m175_phasor_kcl_conj_invariance`)**: **Conjugate-Current KCL Invariance**: Whenever a complex phasor branch current `I_branch` satisfies KCL... |
| `T203` | `m175_phasor_hermitian_dot_conj_symm` | 3561 | **Theorem 7.9 (`m175_phasor_hermitian_dot_conj_symm`)**: Hermitian conjugate symmetry of the complex power inner product: `conj ⟨V, I⟩_H = ⟨I, V⟩_H`. |
| `T204` | `m175_phasor_hermitian_green_gauss` | 3576 | **Theorem 7.10 (`m175_phasor_hermitian_green_gauss`)**: **Sesquilinear Hermitian Discrete Green-Gauss Adjoint Identity**: `⟨d⁰ Phi_node, I_branch⟩_H = ∑_{v=0... |
| `T205` | `m175_phasor_sesquilinear_tellegen_orthogonality` | 3617 | **Theorem 7.11 (`m175_phasor_sesquilinear_tellegen_orthogonality`)**: **Sesquilinear Hermitian Tellegen's Theorem**: Whenever complex current phasors `I_bran... |
| `T206` | `m175_phasor_faraday_emf_tellegen` | 3645 | **Theorem 7.12 (`m175_phasor_faraday_emf_tellegen`)**: **Complex Phasor Faraday-Tellegen Balance**: Under divergence-free KCL (`∀ v, divergenceC G I_branch v... |
| `T207` | `m175_phasor_apparent_power_normSq_multiplicative` | 3677 | **Theorem 7.13 (`m175_phasor_apparent_power_normSq_multiplicative`)**: **AC Power Triangle / Brahmagupta–Fibonacci Identity**: For any branch voltage phasor... |
| `T208` | `m175_phasor_admittance_branch_complex_power` | 3706 | **Theorem 7.14 (`m175_phasor_admittance_branch_complex_power`)**: For a linear AC admittance branch with parallel conductance `G_e`, capacitive susceptance `... |
| `T209` | `m175_phasor_impedance_branch_complex_power` | 3731 | **Theorem 7.15 (`m175_phasor_impedance_branch_complex_power`)**: Dual series-impedance branch (`V_e = ⟨R_e, ω * L_e - X_Ce⟩ * I_e`) complex power decompositi... |
| `T210` | `m175_phasor_complex_poynting_network_balance` | 3757 | **Theorem 7.16 (`m175_phasor_complex_poynting_network_balance`)**: **Discrete Complex Poynting Active/Reactive Power Balance & Resonance Theorem**: On ANY `C... |
| `T211` | `m175_phasor_impedance_poynting_network_balance` | 3836 | **Theorem 7.17 (`m175_phasor_impedance_poynting_network_balance`)**: **Dual Series-Impedance Complex Poynting Balance & Resonance Theorem**: On ANY `CircuitG... |
| `T212` | `m175_phasor_undriven_passive_conductive_extinction` | 3912 | **Theorem 7.18 (`m175_phasor_undriven_passive_conductive_extinction`)**: **Emergent Undriven AC Dissipative Extinction**: In any undriven (`∀ v, divergenceC... |
| `T213` | `m175_phasor_two_state_quasi_power_reciprocity` | 3965 | **Theorem 7.19 (`m175_phasor_two_state_quasi_power_reciprocity`)**: **Cross-State Sesquilinear Tellegen Quasi-Power Identity**: For ANY two distinct complex... |
| `T214` | `m175_imm_conductance_susceptance_from_impedance` | 4292 | **Theorem 8.1 (`m175_imm_conductance_susceptance_from_impedance`)**: Complex admittance decomposition `Y = Z⁻¹ = G + jB` with conductance `G = Re(Z) / \|Z\|²... |
| `T215` | `m175_imm_inv_involutive_and_normSq_reciprocal` | 4302 | **Theorem 8.2 (`m175_imm_inv_involutive_and_normSq_reciprocal`)**: Total immittance duality `(Z⁻¹)⁻¹ = Z` across ALL `Z : ComplexExt F` (including `Z = 0` wi... |
| `T216` | `m175_imm_strict_positive_real_inversion_iff` | 4378 | **Theorem 8.3 (`m175_imm_strict_positive_real_inversion_iff`)**: Unconditional Brune strict positive-real passivity equivalence across complex inversion: for... |
| `T217` | `m175_imm_nonneg_real_passivity_inversion_iff` | 4405 | **Theorem 8.4 (`m175_imm_nonneg_real_passivity_inversion_iff`)**: Lossless & passive Brune boundary preservation for any nonzero impedance `Z ≠ 0`: `0 ≤ Re(Z... |
| `T218` | `m175_imm_reactance_susceptance_opposite_sign_iff` | 4456 | **Theorem 8.5 (`m175_imm_reactance_susceptance_opposite_sign_iff`)**: Reactance-to-susceptance sign reversal for any nonzero complex impedance `Z ≠ 0`: induc... |
| `T219` | `m175_imm_parallel_sum_preserve_strict_passivity` | 4489 | **Theorem 8.6 (`m175_imm_parallel_sum_preserve_strict_passivity`)**: Closure of Brune strict passivity under parallel connection: if `Re(Z1) > 0` and `Re(Z2)... |
| `T220` | `m175_imm_parallel_product_over_sum_identity` | 4505 | **Theorem 8.7 (`m175_imm_parallel_product_over_sum_identity`)**: Universal complex parallel product-over-sum law: whenever `Z1 ≠ 0`, `Z2 ≠ 0`, and `Z1 + Z2 ≠... |
| `T221` | `m175_imm_series_rlc_resonance_pure_real_iff` | 4527 | **Theorem 8.8 (`m175_imm_series_rlc_resonance_pure_real_iff`)**: Series `RLC` complex resonance theorem: for `Z_ser = ⟨R, ω * L - 1 / (ω * C)⟩` with `ω > 0,... |
| `T222` | `m175_imm_parallel_rlc_tank_antiresonance_iff` | 4568 | **Theorem 8.9 (`m175_imm_parallel_rlc_tank_antiresonance_iff`)**: Parallel `RLC` tank complex admittance & antiresonance duality: for shunt resistance `R > 0... |
| `T223` | `m175_imm_rl_rc_constant_resistance_zobel_twin` | 4631 | **Theorem 8.10 (`m175_imm_rl_rc_constant_resistance_zobel_twin`)**: Complex Zobel constant-resistance parallel twin identity across all nonzero reactances `X... |
| `T224` | `m175_imm_zobel_rl_rc_matched_all_frequency_network` | 4669 | **Theorem 8.11 (`m175_imm_zobel_rl_rc_matched_all_frequency_network`)**: Physical matched `R-L \|\| R-C` Zobel bridge (`L = R² * C`): for EVERY angular frequ... |
| `T225` | `m175_imm_boucherot_lcl_complex_gyrator` | 4706 | **Theorem 8.12 (`m175_imm_boucherot_lcl_complex_gyrator`)**: Symmetric resonant Boucherot `L-C-L` T-network constant-current source & complex gyrator: for se... |
| `T226` | `m175_imm_boucherot_lcl_witness_and_passivity` | 4831 | **Theorem 8.13 (`m175_imm_boucherot_lcl_witness_and_passivity`)**: Constructive existence witness & Brune passivity preservation for the Boucherot `L-C-L` gy... |
| `T227` | `m175_smith_denom_pos_and_ne_zero_of_passive` | 5410 | **Theorem 9.1 (`m175_smith_denom_pos_and_ne_zero_of_passive`)**: For strictly positive reference impedance `0 < Z0` and any passive load `0 ≤ Z.re`, the Cayl... |
| `T228` | `m175_smith_normSq_diff_identity` | 5429 | **Theorem 9.2 (`m175_smith_normSq_diff_identity`)**: Universal algebraic polarization identity across the Cayley numerator and denominator: `\|Z + Z₀\|² - \|... |
| `T229` | `m175_smith_normSq_gamma_eq_quotient` | 5442 | **Theorem 9.3 (`m175_smith_normSq_gamma_eq_quotient`)**: Multiplicativity of `ComplexExt.normSq` across division yields exact quotient power scaling `\|Γ\|²... |
| `T230` | `m175_smith_one_sub_normSq_gamma_master_identity` | 5463 | **Theorem 9.4 (`m175_smith_one_sub_normSq_gamma_master_identity`)**: **Master Smith-Chart Absorbed Power Identity**: `1 - \|Γ\|² = (4 Z₀ Re(Z)) / \|Z + Z₀\|²... |
| `T231` | `m175_smith_passivity_unitarity_amplification_trichotomy_iff` | 5488 | **Theorem 9.5 (`m175_smith_passivity_unitarity_amplification_trichotomy_iff`)**: **Exact 3-Way Bidirectional Smith-Chart Energy Trichotomy** (for `0 < Z0`, `... |
| `T232` | `m175_smith_matched_open_short_reactance_special_cases` | 5542 | **Theorem 9.6 (`m175_smith_matched_open_short_reactance_special_cases`)**: Exact cardinal landmarks on the Smith chart for `0 < Z0`: - Matched load `Z = Z₀`... |
| `T233` | `m175_smith_conjugate_symmetry_and_admittance_negation` | 5589 | **Theorem 9.7 (`m175_smith_conjugate_symmetry_and_admittance_negation`)**: Hermitian conjugate reflection symmetry `Γ(Z*) = Γ(Z)*` and exact `180°` Smith-cha... |
| `T234` | `m175_smith_inverse_cayley_reconstruction` | 5689 | **Theorem 9.8 (`m175_smith_inverse_cayley_reconstruction`)**: **Exact Bijective Inverse Cayley / Möbius Reconstruction**: For `Z0 ≠ 0` and `Z + Z₀ ≠ 0`, `Γ =... |
| `T235` | `m175_smith_inverse_cayley_roundtrip_and_resistance_reactance` | 5739 | **Theorem 9.9 (`m175_smith_inverse_cayley_roundtrip_and_resistance_reactance`)**: **Converse Cayley Bijection & Exact Smith-Chart Resistance/Reactance Circle... |
| `T236` | `m175_smith_travelling_wave_scattering_and_power_balance` | 5842 | **Theorem 9.10 (`m175_smith_travelling_wave_scattering_and_power_balance`)**: **1-Port Travelling-Wave Scattering & Kurokawa–Poynting Power Balance**: For te... |
| `T237` | `m175_bench_gaussian_pythagorean_inverses` | 6196 | **Theorem 10.1 (`m175_bench_gaussian_pythagorean_inverses`)**: Closed-form Gaussian-rational `ℚ(i)` multiplicative inverses, two-sided unit cancellations, an... |
| `T238` | `m175_bench_50ohm_rf_smith_chart_five_regimes` | 6275 | **Theorem 10.2 (`m175_bench_50ohm_rf_smith_chart_five_regimes`)**: 50-Ohm RF Smith-chart scattering witness across all 5 passive/lossless/active regimes in E... |
| `T239` | `m175_bench_underdamped_rlc_complex_poles_witness` | 6453 | **Theorem 10.3 (`m175_bench_underdamped_rlc_complex_poles_witness`)**: Underdamped series `RLC` characteristic polynomial `P(s) = s² + 6 s + 25` (`α = 3`, `ω... |
| `T240` | `m175_bench_zobel_and_boucherot_ac_witness` | 6527 | **Theorem 10.4 (`m175_bench_zobel_and_boucherot_ac_witness`)**: 50-Ohm Zobel constant-resistance `RL \|\| RC` compensator (`Z_RL = 50 + j 100 Ω`, `Z_RC = 50... |
| `T241` | `m175_bench_three_branch_complex_phasor_tellegen_poynting_master_witness` | 6728 | **Theorem 10.5 (`m175_bench_three_branch_complex_phasor_tellegen_poynting_master_witness`)**: Master 3-node, 2-loop, 4-branch AC complex phasor circuit witne... |
| `T242` | `m175_bench_conjugate_impedance_max_power_transfer_witness` | 6933 | **Theorem 10.6 (`m175_bench_conjugate_impedance_max_power_transfer_witness`)**: Gaussian-integer AC Maximum Power Transfer bench witness valid in EVERY `[Ord... |
