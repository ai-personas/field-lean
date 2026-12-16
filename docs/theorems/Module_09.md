# Module 09: Nonlinear Capacitor `q(v)`, Division-Free Discrete Gradient, & Strict Bregman Gap

## Visual Proof & Implication Series (Module 09)

### 1. Labeled Educational Infographic — Nonlinear Convex Co-Energy, Bregman Gaps, Barkhausen Hysteresis & Telegrapher Wavecones (Modules 8–20)
![Module 09 Educational Infographic](../../graphics/infographic_10_bregman_hysteresis_wavecones_m08_m20.jpg)

### 2. Three-Panel Quantitative Step-by-Step Proof & Implication Storyboard
![Module 09 3-Panel Visual Proof Storyboard](../../graphics/proof_series_m09.png)

### 3. Physical Domain & Hardware Architecture Plate
![Module 09 Physical Architecture Plate](../../graphics/m07_10_discrete_gradient_bregman_secant.jpg)

> **Lean 4.15.0 Module Source**: [`lean/modules/Module_09_Nonlinear_Capacitor_q_v_Division_Free_Discrete_G.lean`](../../lean/modules/Module_09_Nonlinear_Capacitor_q_v_Division_Free_Discrete_G.lean) (564 lines, **7 machine-verified theorems**, `0 sorryAx`, `0 Classical.choice`)


![Semiconductor, Ferroelectric & Multiphysics](../../graphics/fig_03_semiconductor_ferroelectric_electrochem.jpg)

**Source File**: `axiomatic_circuits.lean` (Lines `1775–2337`, `section NonlinearCapacitorModule`)  
**Ambient Algebraic Setting**: `variable {F : Type u} [OrderedField F]` (Stock Lean 4.15.0, zero external Mathlib dependencies)

## Overview & Scope

Module 9 generalizes electric energy storage and the Two-Capacitor Paradox from linear dielectrics ($q = C v$) to **nonlinear Kerr and anhysteretic ferroelectric dielectrics** obeying the cubic charge–voltage constitutive law $q_C(v) = C_0 v + \alpha v^3$ ($C_0 > 0, \alpha \ge 0$). Two classic traps plague nonlinear SPICE capacitor integration and textbook paradox analyses:
1. **The $0/0$ Secant Singularity & Charge Non-Conservation Trap**: Evaluating $i_C = C(v) \frac{dv}{dt}$ with naïve midpoint voltage $\frac{v_1 + v_0}{2}$ violates exact Legendre co-energy conservation $U_C(v) = v q_C(v) - \int_0^v q_C(s)\,ds = \frac{1}{2} C_0 v^2 + \frac{3}{4} \alpha v^4$, whereas defining a discrete gradient $\bar{v}(v_0, v_1) = \frac{U_C(v_1) - U_C(v_0)}{q_C(v_1) - q_C(v_0)}$ directly creates a catastrophic $0/0$ singularity whenever $v_1 \to v_0$! Module 9 algebraically cancels $(v_1 - v_0)$ prior to division, constructing a **rationalized division-free discrete gradient `vBarCubic`** whose polynomial denominator $d_{\text{cubic}}(v_0, v_1) = C_0 + \alpha(v_1^2 + v_1 v_0 + v_0^2)$ is proved **strictly positive everywhere** via an exact sum-of-squares completion.
2. **The Nonlinear Ferroelectric Two-Capacitor Paradox & Bregman Divergence Heat Gap**: When two nonlinear capacitors $(C_1, \alpha_1)$ and $(C_2, \alpha_2)$ share charge ($q_1(v_{1,0}) + q_2(v_{2,0}) = q_1(v_f) + q_2(v_f)$) and equalize to a common voltage $v_f$, the "missing" electrostatic energy is no longer $\frac{1}{2} C_{\text{eq}} \Delta V^2$. Module 9 proves from pure polynomial sum-of-squares factorization that the exact energy loss equals the **sum of electric Bregman divergences** $D_{U_1}(v_{1,0} \parallel v_f) + D_{U_2}(v_{2,0} \parallel v_f) > 0$, proving mathematically that lossless instantaneous voltage equalization ($R = 0, L = 0, Q_{\text{diss}} = 0$) is impossible for any nonlinear dielectric.

## Intuitive Visual Walkthrough

Imagine sliding along a nonlinear charge curve $q(v) = C_0 v + \alpha v^3$ from $v_0$ to $v_1$.
- During the step, the physical conserved substance transported onto the plates is charge $\Delta q = q(v_1) - q(v_0) = \Delta t \, \bar{i}_C$.
- Polynomial factorization pulls out $(v_1 - v_0)$ cleanly:
  $$q(v_1) - q(v_0) = (v_1 - v_0)\Big(C_0 + \alpha(v_1^2 + v_1 v_0 + v_0^2)\Big) = (v_1 - v_0)\, d_{\text{cubic}}(v_0, v_1)$$
  Why can $d_{\text{cubic}}(v_0, v_1)$ never hit zero, even when $v_0$ and $v_1$ have opposite signs so $v_1 v_0 < 0$? Multiplying the quadratic kernel by $4$ reveals a hidden sum of squares:
  $$4(v_1^2 + v_1 v_0 + v_0^2) = (2 v_1 + v_0)^2 + 3 v_0^2 \ge 0 \implies d_{\text{cubic}}(v_0, v_1) \ge C_0 > 0$$
- Simultaneously, the Legendre co-energy increment $U(v_1) - U(v_0) = \frac{1}{2} C_0 (v_1^2 - v_0^2) + \frac{3}{4} \alpha (v_1^4 - v_0^4)$ factors out $(v_1 - v_0)$ as well! Dividing the pre-factored numerator by the strictly positive $d_{\text{cubic}}(v_0, v_1)$ yields `vBarCubic`, a smooth formula with **zero `if v1 = v0` branching** and **zero $0/0$ singularity** that satisfies $\bar{v}(v_0, v_1)\big(q(v_1) - q(v_0)\big) = U(v_1) - U(v_0)$ identically!
- Geometrically, when two charged ferroelectric capacitors equalize at voltage $v_f$, the tangent supporting hyperplane to the strictly convex curve $q \mapsto \tilde{U}(q)$ at $v_f$ has slope $\frac{dU/dv}{dq/dv}\big|_{v_f} = \frac{v_f q'(v_f)}{q'(v_f)} = v_f$. The vertical gap between $U(v)$ and its tangent line at $v_f$ is the **Bregman divergence** $D_U(v \parallel v_f) = U(v) - U(v_f) - v_f (q(v) - q(v_f))$. Summing across both capacitors cancels $-v_f\big((q_1(v_{1,0}) - q_1(v_f)) + (q_2(v_{2,0}) - q_2(v_f))\big) = 0$ by charge conservation, leaving $\Delta U_{\text{lost}} = D_{U_1}(v_{1,0} \parallel v_f) + D_{U_2}(v_{2,0} \parallel v_f) > 0$—every joule of which must be radiated or dissipated as Joule/diode heat during transient ringdown!

```mermaid
flowchart TD
    A["Raw Kerr / Ferroelectric Charge Law (qCubic(v) = C0*v + alpha*v^3, C0 > 0, alpha >= 0)"] --> B["Polynomial Secant Factorization (q(v1) - q(v0) = (v1 - v0) * dCubic(v0, v1))"]
    B --> C["Sum-of-Squares Kernel Positivity (4*(v1^2 + v1*v0 + v0^2) = (2*v1 + v0)^2 + 3*v0^2 >= 0 implies dCubic > 0)"]
    C --> D["Singularity-Free Discrete Gradient (vBarCubic: Smooth at v1 = v0, Zero 0/0 Division)"]
    D --> E["Exact Legendre Secant Identity (vBarCubic(v0, v1) * (q(v1) - q(v0)) = uCubic(v1) - uCubic(v0))"]
    E --> F["Quartic Bregman Sum-of-Squares Identity (4*D_U(v || vf) = 2*C0*(v-vf)^2 + alpha*(v-vf)^2*(2*v^2 + (v+vf)^2) > 0)"]
    F --> G["Two-Capacitor Charge Conservation Cancellation (q1(v1_0) + q2(v2_0) = q1(vf) + q2(vf) Cancels Cross Term vf*dq)"]
    G --> H["Strict Ferroelectric Bregman Heat Gap ((U1_0 + U2_0) - (U1_f + U2_f) = D_U1 + D_U2 > 0)"]
```

## Foundational Rigor: What Is NOT Assumed vs. Root Axioms Used

- **What Is NOT Assumed**: Zero assumed electrostatic energy functionals or thermodynamic convexity postulates, zero differential chain rules ($\frac{dU}{dt} = v \frac{dq}{dt}$), zero numerical secant division by $v_1 - v_0$ in polynomial dielectrics, and zero ad-hoc regularization.
- **Root Axioms & Mechanisms Used**: Charge-conserving nonlinear dielectric constitutive map $q_C(v)$ paired with its exact algebraic polynomial discrete gradient (`NonlinearCapLaw` / `vBarCubic`), deriving strict positive Bregman mixing loss in nonlinear two-capacitor charge sharing via explicit quartic sum-of-squares decomposition over `OrderedField F`.

## Structures & Foundational Definitions

### 1. `NonlinearCapLaw` (Lines `1785–1787`)

```lean
structure NonlinearCapLaw (q_C U_C : F → F) (v_bar : F → F → F) : Prop where
  diag_eq  : ∀ v : F, v_bar v v = v
  secant_eq : ∀ v0 v1 : F, v_bar v0 v1 * (q_C v1 - q_C v0) = U_C v1 - U_C v0
```

Defines the abstract discrete-gradient interface for *any* nonlinear charge–voltage constitutive curve $q_C : F \to F$, its emergent Legendre electrostatic energy $U_C : F \to F$ ($U_C(v) = \int_0^v s \, q_C'(s)\,ds$), and its charge-weighted path-average voltage $\bar{v} : F \to F \to F$: diagonal consistency $\bar{v}(v, v) = v$ at equilibrium plus the exact discrete chain rule $\bar{v}(v_0, v_1)(q_C(v_1) - q_C(v_0)) = U_C(v_1) - U_C(v_0)$.

### 2. `qCubic`, `uCubic`, `dCubic`, `vBarCubic`, and `bregmanCubic` (Lines `1790–1804`, `2006–2007`)

```lean
def qCubic (C0 alpha v : F) : F :=
  C0 * v + alpha * (v * sq v)

def uCubic (C0 alpha v : F) : F :=
  (C0 * sq v) / 2 + ((3 * alpha) * sq (sq v)) / 4

def dCubic (C0 alpha v0 v1 : F) : F :=
  C0 + alpha * ((sq v1 + v1 * v0) + sq v0)

def vBarCubic (C0 alpha v0 v1 : F) : F :=
  (((C0 * (v1 + v0)) / 2) + (((3 * alpha) * (v1 + v0)) * (sq v1 + sq v0)) / 4) /
    dCubic C0 alpha v0 v1

def bregmanCubic (C0 alpha v vf : F) : F :=
  (uCubic C0 alpha v - uCubic C0 alpha vf) - vf * (qCubic C0 alpha v - qCubic C0 alpha vf)
```

Instantiates the cubic Kerr/ferroelectric dielectric model:
- $q_{\text{cubic}}(v) = C_0 v + \alpha v^3$ (differential capacitance $C_{\text{diff}}(v) = \frac{dq}{dv} = C_0 + 3 \alpha v^2$),
- $U_{\text{cubic}}(v) = \int_0^v s (C_0 + 3 \alpha s^2)\,ds = \frac{1}{2} C_0 v^2 + \frac{3}{4} \alpha v^4$,
- $d_{\text{cubic}}(v_0, v_1) = C_0 + \alpha (v_1^2 + v_1 v_0 + v_0^2)$ (the cancelled secant chord capacitance $\frac{q(v_1) - q(v_0)}{v_1 - v_0}$),
- $\bar{v}_{\text{cubic}}(v_0, v_1) = \frac{\frac{1}{2} C_0 (v_1 + v_0) + \frac{3}{4} \alpha (v_1 + v_0)(v_1^2 + v_0^2)}{C_0 + \alpha(v_1^2 + v_1 v_0 + v_0^2)}$, and
- $D_U(v \parallel v_f) = (U_{\text{cubic}}(v) - U_{\text{cubic}}(v_f)) - v_f (q_{\text{cubic}}(v) - q_{\text{cubic}}(v_f))$.

## Complete Theorem Reference (100% Coverage)

Module 9 contains **7 theorems** in total (`quad_secant_nonneg`, `dCubic_pos`, `qCubic_diff_factor`, `qCubic_strict_mono`, `cubic_satisfies_nonlinear_cap_law`, `bregmanCubic_pos`, and `nonlinear_two_cap_bregman_gap_pos`). Every single theorem is documented below.

### Theorem 1: `quad_secant_nonneg` (Lines `1807–1853`)

```lean
theorem quad_secant_nonneg (v0 v1 : F) :
    (0 : F) ≤ (sq v1 + v1 * v0) + sq v0
```

#### Mathematical Statement

For all $v_0, v_1$ in any ordered field $F$:
$$0 \le v_1^2 + v_1 v_0 + v_0^2$$

#### How It Is Proved

1. **Exact $4\times$ Sum-of-Squares Identity (`h4_id`)**: Proves purely from ring axioms in `OrderedField F` (using `mul_mul_mul_comm`, `add_mul`, `mul_add`, and explicit numeral expansions $2 = 1+1$, $3 = (1+1)+1$, $4 = (1+1)+(1+1)$) that:
   $$4(v_1^2 + v_1 v_0 + v_0^2) = (2 v_1 + v_0)^2 + 3 v_0^2$$
2. **Non-Negativity of Sum of Squares (`h_rhs_nn`)**: Combines `sq_nonneg (2 * v1 + v0)` with `mul_nonneg (le_of_lt three_pos) (sq_nonneg v0)` via `add_nonneg` to establish $0 \le (2 v_1 + v_0)^2 + 3 v_0^2$, then rewrites along `← h4_id` to obtain $0 \le 4(v_1^2 + v_1 v_0 + v_0^2)$.
3. **Rescaling by $4^{-1} > 0$**: Multiplies on the left by `inv 4 ≥ 0` (`inv_pos four_pos`) and cancels $(4^{-1} \cdot 4) = 1$ via `inv_mul_cancel four_ne_zero`.

#### Physical & Engineering Implications

Establishes that the cubic difference quotient $\frac{v_1^3 - v_0^3}{v_1 - v_0} = v_1^2 + v_1 v_0 + v_0^2$ is globally non-negative across all bias polarity reversals (even when $v_1 = -v_0$, where $v_1^2 + v_1 v_0 + v_0^2 = v_0^2 \ge 0$), preventing secant chord capacitance collapse during AC zero-crossings.

### Theorem 2: `dCubic_pos` (Lines `1858–1860`)

```lean
theorem dCubic_pos {C0 alpha : F} (hC0 : (0 : F) < C0) (ha : (0 : F) ≤ alpha) (v0 v1 : F) :
    (0 : F) < dCubic C0 alpha v0 v1
```

#### Mathematical Statement

For all $C_0 > 0$, $\alpha \ge 0$, and $v_0, v_1 \in F$:
$$0 < d_{\text{cubic}}(C_0, \alpha, v_0, v_1) = C_0 + \alpha(v_1^2 + v_1 v_0 + v_0^2)$$

#### How It Is Proved

Applies `add_pos_of_pos_of_nonneg hC0 (mul_nonneg ha (quad_secant_nonneg v0 v1))` in a single term-mode expression: $C_0 > 0$ plus $\alpha \cdot (v_1^2 + v_1 v_0 + v_0^2) \ge 0$ is strictly positive.

#### Physical & Engineering Implications

Guarantees that the rationalized denominator of `vBarCubic` is bounded below by the linear zero-bias capacitance $C_0 > 0$ everywhere on $F \times F$. In hardware floating-point MNA solvers, dividing by `dCubic` is completely immune to catastrophic cancellation and division-by-zero exceptions even when $\Delta v = v_1 - v_0$ is zero to machine epsilon ($10^{-16}\text{ V}$).

### Theorem 3: `qCubic_diff_factor` (Lines `1862–1886`)

```lean
theorem qCubic_diff_factor (C0 alpha v0 v1 : F) :
    qCubic C0 alpha v1 - qCubic C0 alpha v0 = (v1 - v0) * dCubic C0 alpha v0 v1
```

#### Mathematical Statement

For all $C_0, \alpha, v_0, v_1 \in F$:
$$\big(C_0 v_1 + \alpha v_1^3\big) - \big(C_0 v_0 + \alpha v_0^3\big) = (v_1 - v_0)\Big(C_0 + \alpha(v_1^2 + v_1 v_0 + v_0^2)\Big)$$

#### How It Is Proved

1. Proves the cubic difference factorization `h_cube`: $v_1^3 - v_0^3 = (v_1 - v_0)(v_1^2 + v_1 v_0 + v_0^2)$ by telescoping the intermediate mixed terms $v_0 v_1^2 = v_1 (v_1 v_0)$ and $v_0 (v_1 v_0) = v_1 v_0^2$ via `sub_add_sub_cancel`, factoring $(v_1 - v_0)$ via `← sub_mul`, and combining with `← mul_add`.
2. Splits $(C_0 v_1 + \alpha v_1^3) - (C_0 v_0 + \alpha v_0^3)$ via `sub_add_sub_comm`, factors $C_0 (v_1 - v_0)$ and $\alpha (v_1^3 - v_0^3)$, substitutes `h_cube`, and pulls $(v_1 - v_0)$ to the left via `mul_comm`, `mul_assoc`, and `mul_add`.

#### Physical & Engineering Implications

Provides the exact algebraic cancellation bridge between the discrete charge increment $\Delta q = q(v_1) - q(v_0)$ and the voltage increment $\Delta v = v_1 - v_0$, allowing the $(v_1 - v_0)$ factor in $\Delta q$ to cancel `dCubic` inside $\bar{v}_{\text{cubic}}(v_0, v_1) \cdot \Delta q$ without ever dividing by $v_1 - v_0$.

### Theorem 4: `qCubic_strict_mono` (Lines `1890–1895`)

```lean
theorem qCubic_strict_mono {C0 alpha : F} (hC0 : (0 : F) < C0) (ha : (0 : F) ≤ alpha) :
    ∀ v0 v1 : F, v0 < v1 → qCubic C0 alpha v0 < qCubic C0 alpha v1
```

#### Mathematical Statement

Whenever $C_0 > 0$ and $\alpha \ge 0$, $q_{\text{cubic}}(C_0, \alpha, \cdot)$ is strictly increasing on $F$:
$$v_0 < v_1 \implies C_0 v_0 + \alpha v_0^3 < C_0 v_1 + \alpha v_1^3$$

#### How It Is Proved

Applies `lt_of_sub_pos`, rewrites $q_{\text{cubic}}(v_1) - q_{\text{cubic}}(v_0)$ into $(v_1 - v_0) \cdot d_{\text{cubic}}(v_0, v_1)$ via `qCubic_diff_factor`, and applies `OrderedField.mul_pos` to `sub_pos_of_lt hlt` ($0 < v_1 - v_0$) and `dCubic_pos hC0 ha v0 v1` ($0 < d_{\text{cubic}}$).

#### Physical & Engineering Implications

Ensures a globally one-to-one bijection between capacitor voltage $v$ and stored plate charge $q$, guaranteeing that charge-conserving equilibrium equations $q_1(v_f) + q_2(v_f) = Q_{\text{tot}}$ and implicit MNA charge-balance steps have at most one physical voltage root (`nonlinear_newton_step_unique`). Furthermore, this exact theorem is reused polymorphically in Module 11 (`iHopkinson_strict_mono`) to prove strict monotonicity of Hopkinson magnetic reluctance!

### Theorem 5: `cubic_satisfies_nonlinear_cap_law` (Lines `1900–2003`)

```lean
theorem cubic_satisfies_nonlinear_cap_law {C0 alpha : F}
    (hC0 : (0 : F) < C0) (ha : (0 : F) ≤ alpha) :
    NonlinearCapLaw (qCubic C0 alpha) (uCubic C0 alpha) (vBarCubic C0 alpha)
```

#### Mathematical Statement

Whenever $C_0 > 0$ and $\alpha \ge 0$, the triple $(q_{\text{cubic}}, U_{\text{cubic}}, \bar{v}_{\text{cubic}})$ satisfies `NonlinearCapLaw`:
1. **Equilibrium diagonal identity**: $\forall v \in F,\; \bar{v}_{\text{cubic}}(v, v) = v$.
2. **Exact discrete-gradient secant identity**: $\forall v_0, v_1 \in F,\; \bar{v}_{\text{cubic}}(v_0, v_1) \big(q_{\text{cubic}}(v_1) - q_{\text{cubic}}(v_0)\big) = U_{\text{cubic}}(v_1) - U_{\text{cubic}}(v_0)$.

#### How It Is Proved

Proves both fields using `dCubic_pos` ($d_{\text{cubic}} \neq 0$) without any `DecidableEq F` or `if v1 = v0` case split:
1. **`diag_eq`**: At $v_0 = v_1 = v$, simplifies $v + v = 2v$, $v^2 + v^2 = 2v^2$, and $(v^2 + v^2) + v^2 = 3v^2$. The numerator evaluates to $\frac{C_0 (2v)}{2} + \frac{(3\alpha)(2v)(2v^2)}{4} = v C_0 + v (\alpha \cdot 3v^2) = v (C_0 + 3 \alpha v^2) = v \cdot d_{\text{cubic}}(v, v)$, so `eq_div_iff_mul_eq` yields $\bar{v}_{\text{cubic}}(v, v) = v$.
2. **`secant_eq`**: Rewrites $q_{\text{cubic}}(v_1) - q_{\text{cubic}}(v_0) = (v_1 - v_0) d_{\text{cubic}}(v_0, v_1)$ via `qCubic_diff_factor`, then immediately cancels `/ dCubic * dCubic` via `div_mul_cancel _ hD_ne`! What remains is the pure polynomial identity
   $$\left(\frac{C_0 (v_1 + v_0)}{2} + \frac{3 \alpha (v_1 + v_0)(v_1^2 + v_0^2)}{4}\right)(v_1 - v_0) = \left(\frac{C_0 v_1^2}{2} + \frac{3\alpha v_1^4}{4}\right) - \left(\frac{C_0 v_0^2}{2} + \frac{3\alpha v_0^4}{4}\right)$$
   which is proved by clearing the factor of $4$ (`eq_of_mul_right_cancel four_ne_zero`) and applying the binomial difference-of-squares (`h_diff2`: $(v_1 + v_0)(v_1 - v_0) = v_1^2 - v_0^2$) and difference-of-fourth-powers (`h_diff4`: $(v_1 + v_0)(v_1^2 + v_0^2)(v_1 - v_0) = v_1^4 - v_0^4$) identities.

#### Physical & Engineering Implications

Delivers a **plug-and-play, singularity-free SPICE companion model** for nonlinear capacitors (such as Kerr-effect optical modulators and high-permittivity $\text{BaTiO}_3$ / X7R / Y5V MLCC decoupling capacitors whose capacitance varies strongly with bias). Notice the crucial subtle weighting: in the quartic co-energy $U(v) = \frac{1}{2} C_0 v^2 + \frac{3}{4} \alpha v^4$, the effective midpoint voltage is **not** $\frac{v_1 + v_0}{2}$—when $\alpha > 0$, $\bar{v}_{\text{cubic}}(0, v_1) = \frac{\frac{1}{2} C_0 v_1 + \frac{3}{4} \alpha v_1^3}{C_0 + \alpha v_1^2}$ shifts toward $\frac{3}{4} v_1$ at high fields! Standard trapezoidal SPICE integrators that evaluate at $\frac{1}{2}(v_1 + v_0)$ violate co-energy conservation and can pump artificial energy under periodic large-signal switching, whereas `vBarCubic` conserves $U_{\text{cubic}}$ to zero truncation error at any $\Delta t$.

### Theorem 6: `bregmanCubic_pos` (Lines `2012–2288`)

```lean
theorem bregmanCubic_pos {C0 alpha : F} (hC0 : (0 : F) < C0) (ha : (0 : F) ≤ alpha)
    {v vf : F} (hne : v ≠ vf) :
    (0 : F) < bregmanCubic C0 alpha v vf
```

#### Mathematical Statement

For any $C_0 > 0$, $\alpha \ge 0$, and distinct voltages $v \neq v_f$ in $F$, the electric Bregman divergence is strictly positive:
$$0 < D_U(v \parallel v_f) := \big(U_{\text{cubic}}(v) - U_{\text{cubic}}(v_f)\big) - v_f \big(q_{\text{cubic}}(v) - q_{\text{cubic}}(v_f)\big)$$
via the exact quartic sum-of-squares factorization:
$$4 \, D_U(v \parallel v_f) = 2 C_0 (v - v_f)^2 + \alpha (v - v_f)^2 \big(2 v^2 + (v + v_f)^2\big)$$

#### How It Is Proved

1. **Exact $4\times$ Algebraic Factorization (`h4_breg`)**: Multiplies `bregmanCubic` by $4$ to clear halves and quarters (`h_4half`, `h_4quart`) and splits into linear-capacitance and quartic-Kerr blocks (`h_split`):
   - **Quadratic block (`h_c0_part`)**: Proves $(2 C_0 v^2 - 2 C_0 v_f^2) - 4 v_f (C_0 v - C_0 v_f) = 2 C_0 (v^2 - v_f^2 - 2 v_f(v - v_f)) = 2 C_0 (v - v_f)^2$.
   - **Quartic block (`h_quartic_id`)**: Proves $(3 v^4 - 3 v_f^4) - 4 v_f (v^3 - v_f^3) = (v - v_f)^2 (2 v^2 + (v + v_f)^2)$ by factoring $(v - v_f)$ out of the left-hand side (`h_lhs_fac`: giving $(v - v_f)(3 v^3 - v_f v^2 - v_f^2 v - v_f^3)$) and verifying that $(v - v_f)(2 v^2 + (v + v_f)^2)$ expands to the exact same cubic quotient (`h_rhs_fac`).
2. **Strict Positivity from Squares**: Because $v \neq v_f$, $v - v_f \neq 0$ (`h_vne`), so $(v - v_f)^2 > 0$ (`sq_pos_of_ne_zero`). Hence $h_{t1} : 0 < 2 C_0 (v - v_f)^2$, while $h_{t2} : 0 \le \alpha (v - v_f)^2 (2 v^2 + (v + v_f)^2)$ is non-negative as a product of $\alpha \ge 0$ and sums of squares. Adding via `add_pos_of_pos_of_nonneg` yields $0 < 4 \, D_U(v \parallel v_f)$, and multiplying by $4^{-1} > 0$ closes the proof.

#### Physical & Engineering Implications

Establishes strict Legendre convexity of nonlinear ferroelectric electrostatic storage over *any* ordered field (requiring zero calculus, Mean Value Theorem, or Taylor remainder hypotheses), and reveals the exact analytical formula for excess dielectric energy above a constant-voltage equilibrium reservoir $v_f$:
$$D_U(v \parallel v_f) = \frac{1}{2} C_0 (v - v_f)^2 + \frac{\alpha}{4} (v - v_f)^2 \big(2 v^2 + (v + v_f)^2\big)$$
Notice that for $\alpha > 0$, charging or discharging a ferroelectric capacitor through a resistor at constant supply voltage $v_f$ dissipates **asymmetric** heat depending on the sign and magnitude of $v$ vs. $v_f$ ($2v^2 + (v + v_f)^2$ weights the initial voltage $v$ more heavily than $v_f$), unlike the familiar symmetric $\frac{1}{2} C (v - v_f)^2$ rule of linear circuits!

### Theorem 7: `nonlinear_two_cap_bregman_gap_pos` (Lines `2295–2335`)

```lean
theorem nonlinear_two_cap_bregman_gap_pos
    {C1 a1 C2 a2 v1_0 v2_0 vf : F}
    (hC1 : (0 : F) < C1) (ha1 : (0 : F) ≤ a1)
    (hC2 : (0 : F) < C2) (ha2 : (0 : F) ≤ a2)
    (h_charge : qCubic C1 a1 v1_0 + qCubic C2 a2 v2_0 = qCubic C1 a1 vf + qCubic C2 a2 vf)
    (h_neq : v1_0 ≠ vf) :
    (0 : F) < (uCubic C1 a1 v1_0 + uCubic C2 a2 v2_0) - (uCubic C1 a1 vf + uCubic C2 a2 vf)
```

#### Mathematical Statement

Consider two nonlinear ferroelectric capacitors $(C_1, \alpha_1)$ and $(C_2, \alpha_2)$ with $C_1, C_2 > 0$ and $\alpha_1, \alpha_2 \ge 0$. For any initial voltages $(v_{1,0}, v_{2,0})$ and equalized final voltage $v_f$ satisfying total charge conservation
$$q_{\text{cubic}}(C_1, \alpha_1, v_{1,0}) + q_{\text{cubic}}(C_2, \alpha_2, v_{2,0}) = q_{\text{cubic}}(C_1, \alpha_1, v_f) + q_{\text{cubic}}(C_2, \alpha_2, v_f),$$
if $v_{1,0} \neq v_f$, then the total stored electrostatic energy strictly decreases:
$$0 < \big(U_1(v_{1,0}) + U_2(v_{2,0})\big) - \big(U_1(v_f) + U_2(v_f)\big) = D_{U_1}(v_{1,0} \parallel v_f) + D_{U_2}(v_{2,0} \parallel v_f)$$

#### How It Is Proved

1. **Zero Net Charge Shift (`h_qdiff_zero`)**: Rearranges `h_charge` via `sub_add_sub_comm` and `sub_self` into $(q_1(v_{1,0}) - q_1(v_f)) + (q_2(v_{2,0}) - q_2(v_f)) = 0$.
2. **Exact Bregman Decomposition (`h_sum_breg`)**: Subtracts $0 = v_f \big((q_1(v_{1,0}) - q_1(v_f)) + (q_2(v_{2,0}) - q_2(v_f))\big)$ from $\Delta U_1 + \Delta U_2$, distributes $v_f$, and regroups via `sub_add_sub_comm` to prove that $(U_1(v_{1,0}) + U_2(v_{2,0})) - (U_1(v_f) + U_2(v_f)) = \text{bregmanCubic}_1(v_{1,0}, v_f) + \text{bregmanCubic}_2(v_{2,0}, v_f)$ identically.
3. **Strict Positivity**: Applies `bregmanCubic_pos hC1 ha1 h_neq` to obtain $0 < D_{U_1}(v_{1,0} \parallel v_f)$, uses trichotomy `OrderedField.lt_trichotomy v2_0 vf` to show $0 \le D_{U_2}(v_{2,0} \parallel v_f)$ (strictly positive if $v_{2,0} \neq v_f$, zero if $v_{2,0} = v_f$), and concludes via `add_pos_of_pos_of_nonneg`.

#### Physical & Engineering Implications

Resolves the **Nonlinear Ferroelectric Two-Capacitor Paradox** in complete generality (even for heterogeneous dielectrics $C_1 \neq C_2, \alpha_1 \neq \alpha_2$ where $v_f$ is an irrational root of a depressed cubic equation $q_1(v_f) + q_2(v_f) = Q_{\text{tot}}$ that has no simple linear closed form!). Without ever needing to solve the cubic root formula for $v_f$, the Bregman decomposition proves that a strictly positive energy gap $D_{U_1}(v_{1,0} \parallel v_f) + D_{U_2}(v_{2,0} \parallel v_f) > 0$ separates the initial state from the equalized state. Consequently:
- An idealized $R = 0, L = 0$ switched-capacitor circuit cannot reach equilibrium $v_f$; physical interconnect inductance $L > 0$ and parasitic/switch resistance $R > 0$ (or radiative damping) are mandatory, and when integrated with the Module 10 discrete-gradient simulator, total resistive Joule heat $\int_0^\infty R i(t)^2\,dt$ converges to this exact Bregman gap!
- In switched-capacitor DC–DC converters using nonlinear MLCC ceramics, this Bregman divergence sets the **fundamental thermodynamic floor on charge-redistribution switching loss**.