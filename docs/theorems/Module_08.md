# Module 08: Nernst-Planck / Shockley Drift-Diffusion Diodes (Zero Energy Postulate)

## Visual Proof & Implication Series (Module 08)

### 1. Labeled Educational Infographic — Nonlinear Convex Co-Energy, Bregman Gaps, Barkhausen Hysteresis & Telegrapher Wavecones (Modules 8–20)
![Module 08 Educational Infographic](../../graphics/infographic_10_bregman_hysteresis_wavecones_m08_m20.jpg)

### 2. Three-Panel Quantitative Step-by-Step Proof & Implication Storyboard
![Module 08 3-Panel Visual Proof Storyboard](../../graphics/proof_series_m08.png)

### 3. Physical Domain & Hardware Architecture Plate
![Module 08 Physical Architecture Plate](../../graphics/m07_10_discrete_gradient_bregman_secant.jpg)

> **Lean 4.15.0 Module Source**: [`lean/modules/Module_08_Nernst_Planck_Shockley_Drift_Diffusion_Diodes_Ze.lean`](../../lean/modules/Module_08_Nernst_Planck_Shockley_Drift_Diffusion_Diodes_Ze.lean) (113 lines, **9 machine-verified theorems**, `0 sorryAx`, `0 Classical.choice`)


![Module 08 Bespoke Hero — Crystalline Silicon p-n Junction Drift-Diffusion & Space-Charge Barrier](../../graphics/m08_shockley_pn_junction_hero.jpg)

**Source File**: `axiomatic_circuits.lean` (Lines `1662–1773`, `section ShockleyDiodeModule`)  
**Ambient Algebraic Setting**: `variable {F : Type u} [OrderedField F]` (Stock Lean 4.15.0, zero external Mathlib dependencies)

## Overview & Scope

Module 8 introduces **nonlinear semiconductor p-n junction devices** into the zero-energy-postulate axiomatic suite. Rather than postulating thermodynamic passivity ($v \cdot i_D(v) \ge 0$) as an axiom, Module 8 formalizes the two directly measurable operational properties of Nernst–Planck / Shockley carrier drift-diffusion across a p-n junction:
1. **Detailed balance at thermal equilibrium**: zero net current flows at zero terminal bias ($i_D(0) = 0$).
2. **Strict monotonicity of net carrier injection**: increasing forward bias strictly increases net current ($v_1 < v_2 \implies i_D(v_1) < i_D(v_2)$).

From these two raw experimental transport laws alone—plus foundational strict-inequality algebra over `OrderedField F` developed at the start of the module—Module 8 proves that **every drift-diffusion diode strictly dissipates positive electrical power ($v \cdot i_D(v) > 0$) at every non-zero forward or reverse bias $v \neq 0$**, and proves that the Shockley p-n junction equation $i_D(v) = I_s (\exp(v / (\eta V_T)) - 1)$ satisfies `IsDriftDiffusionDiode` under operational Boltzmann exponential laws.

## Intuitive Visual Walkthrough

Why can a passive p-n junction diode rectify alternating current into direct current without ever acting as a free-energy generator (Maxwell's demon)?
- At $v = 0$, minority-carrier thermal diffusion across the depletion barrier exactly balances built-in electric-field drift, giving $i_D(0) = 0$.
- For forward bias ($v > 0$), lowering the potential barrier exponentially enhances carrier injection, so strict monotonicity forces $i_D(v) > i_D(0) = 0$. Multiplying two positive quantities yields $v \cdot i_D(v) > 0$.
- For reverse bias ($v < 0$), raising the barrier suppresses injection below thermal generation, so strict monotonicity forces $i_D(v) < i_D(0) = 0$ (reverse leakage $-I_s < i_D(v) < 0$). Because *both* $v$ and $i_D(v)$ are strictly negative, their product $v \cdot i_D(v) = (-v)(-i_D(v))$ is again **strictly positive**!

Thus quadrant-I / quadrant-III sign pairing—and consequently strict irreversibility and Lyapunov energy decay in diode-clamped nonlinear MNA solvers (Modules 10 and 13)—emerges automatically from $i_D(0) = 0$ and strict monotonicity, with zero assumed thermodynamic Second-Law postulate. When embedded into an implicit-midpoint or discrete-gradient network step (where reactive branches use division-free discrete gradients and dissipative branches evaluate at the step potential $\delta_G \bar{\phi}$), this strict positivity guarantees unconditional discrete stability and prevents non-physical diode self-oscillation.

```mermaid
flowchart TD
    A["OrderedField Strict Inequality Algebra (three_pos, four_ne_zero, lt_of_sub_pos, sub_pos_of_lt, mul_lt_mul_of_pos)"] --> B["Boltzmann Exponential Law (exp(0) = 1 and x < y implies exp(x) < exp(y))"]
    B --> C["Shockley p-n Junction Current (i_D(v) = Is * (exp(v * vt_inv) - 1) with Is > 0, vt_inv > 0)"]
    C --> D["IsDriftDiffusionDiode Verification (Detailed Balance i_D(0) = 0 + Strict Monotonicity)"]
    D --> E["Trichotomy Split on Bias Voltage v (v > 0 Forward vs v = 0 Equilibrium vs v < 0 Reverse)"]
    E --> F["Sign-Paired Strict Power Dissipation (v != 0 implies 0 < v * i_D(v) in Quadrants I and III)"]
    F --> G["Global Nonnegative Diode Power (0 <= v * i_D(v) for all v, Driving Discrete Gradient Lyapunov Decay)"]
```

## Foundational Rigor: What Is NOT Assumed vs. Root Axioms Used

- **What Is NOT Assumed**: Zero assumed thermodynamic passivity ($v \cdot i_D(v) \ge 0$ is *proved*, never postulated), zero assumed Clausius Second Law, zero real-analysis calculus or series expansions for $\exp$, and zero piecewise-linear diode approximations.
- **Root Axioms & Mechanisms Used**: Operational Nernst–Planck / Shockley carrier transport properties (`IsDriftDiffusionDiode`: zero net current at thermal equilibrium $i_D(0) = 0$ and strict carrier-injection monotonicity $v_1 < v_2 \implies i_D(v_1) < i_D(v_2)$) plus operational Boltzmann exponential positivity/monotonicity over `OrderedField F`.

## Structures, Instances & Foundational Definitions

### 1. Literal `3` Instance on `OrderedField F` (Lines `1668–1669`)

```lean
instance : OfNat F (nat_lit 3) where
  ofNat := (OrderedField.one + OrderedField.one) + OrderedField.one
```

Provides the canonical numeral `(3 : F) = (1 + 1) + 1` in the stock Lean 4.15.0 `OrderedField F` hierarchy (used immediately here and throughout Modules 9–13 for cubic/quartic ferroelectric and ferromagnetic polynomials).

### 2. `IsDriftDiffusionDiode` (Lines `1701–1703`)

```lean
structure IsDriftDiffusionDiode (i_D : F → F) : Prop where
  zero_bias   : i_D 0 = 0
  strict_mono : ∀ v1 v2 : F, v1 < v2 → i_D v1 < i_D v2
```

Captures the operational two-terminal transport signature of any anhysteretic drift-diffusion semiconductor junction: zero dark/equilibrium offset (`zero_bias`) and strictly positive incremental chord conductance (`strict_mono`).

### 3. `BoltzmannExpLaw` and `shockleyCurrent` (Lines `1747–1752`)

```lean
structure BoltzmannExpLaw (exp : F → F) : Prop where
  exp_zero    : exp 0 = 1
  strict_mono : ∀ x y : F, x < y → exp x < exp y

def shockleyCurrent (Is vt_inv : F) (exp : F → F) (v : F) : F :=
  Is * (exp (v * vt_inv) - 1)
```

Axiomatizes the Boltzmann thermal factor $\exp : F \to F$ over an abstract `OrderedField F` without requiring Dedekind-complete real power series, and defines William Shockley's 1949 ideal p-n junction law $i_D(v) = I_s (\exp(v \cdot (\eta V_T)^{-1}) - 1)$ using multiplication by `vt_inv` $= (\eta V_T)^{-1} > 0$.

## Complete Theorem Reference (100% Coverage)

Module 8 contains **9 theorems** in total: 6 foundational `OrderedField` strict-inequality and numeral lemmas (Lines `1671–1696`) used across Modules 8–13, followed by the 3 core semiconductor drift-diffusion theorems (Lines `1708–1772`). Every theorem is documented below.

### Theorem 1: `three_pos` (Lines `1671–1672`)

```lean
theorem three_pos : (0 : F) < 3
```

#### Mathematical Statement

In any ordered field $F$, $0 < 3$.

#### How It Is Proved

Applies `add_pos two_pos OrderedField.zero_lt_one` directly to the definitional decomposition $3 = 2 + 1$, combining upstream `two_pos` ($0 < 1 + 1$) with the field axiom $0 < 1$.

#### Physical & Engineering Implications

Certifies strict positivity of cubic tangent slopes $3 \alpha v^2 \ge 0$ in Kerr/ferroelectric nonlinear capacitors (`nonlinear_newton_jacobian_pos`, Module 10) and sum-of-squares secant completions $3 v_0^2 \ge 0$ (`quad_secant_nonneg`, Module 9).

### Theorem 2: `four_ne_zero` (Lines `1674–1675`)

```lean
theorem four_ne_zero : (4 : F) ≠ 0
```

#### Mathematical Statement

In any ordered field $F$, $4 \neq 0$ (characteristic zero consequence of ordering).

#### How It Is Proved

Applies `ne_of_gt four_pos`, converting strict positivity $0 < 4$ into non-vanishing $4 \neq 0$.

#### Physical & Engineering Implications

Enables exact division-by-$4$ cancellation (`div_mul_cancel _ four_ne_zero` and `eq_of_mul_right_cancel four_ne_zero`) in quartic ferroelectric co-energy $U(v) = \frac{1}{2} C_0 v^2 + \frac{3}{4} \alpha v^4$, quartic Hopkinson magnetic energy $W_L(\Phi) = \frac{1}{2} \Gamma_0 \Phi^2 + \frac{1}{4} \beta \Phi^4$, and the $4 \times$ sum-of-squares Bregman divergence identities in Modules 9, 11, and 12.

### Theorem 3: `lt_of_sub_pos` (Lines `1677–1680`)

```lean
theorem lt_of_sub_pos {a b : F} (h : (0 : F) < b - a) : a < b
```

#### Mathematical Statement

For all $a, b \in F$, if $0 < b - a$, then $a < b$.

#### How It Is Proved

Adds $a$ on the left of $0 < b - a$ using the `OrderedField` translation axiom `OrderedField.add_lt_add_left h a` to obtain $a + 0 < a + (b - a)$, then simplifies the left side via `add_zero` and the right side via `add_comm a (b - a)` and `sub_add_cancel` to conclude $a < b$.

#### Physical & Engineering Implications

Provides the workhorse reduction for proving strict monotonicity of nonlinear constitutive curves ($q_C(v)$, $\Phi_L(i)$, $i_L(\Phi)$): whenever $f(x_1) - f(x_0)$ factors into a product of positive physical quantities, `lt_of_sub_pos` immediately yields $f(x_0) < f(x_1)$, guaranteeing global invertibility of MNA state equations.

### Theorem 4: `sub_pos_of_lt` (Lines `1682–1685`)

```lean
theorem sub_pos_of_lt {a b : F} (h : a < b) : (0 : F) < b - a
```

#### Mathematical Statement

For all $a, b \in F$, if $a < b$, then $0 < b - a$.

#### How It Is Proved

Translates $a < b$ by $-a$ on the left via `OrderedField.add_lt_add_left h (-a)` to obtain $(-a) + a < (-a) + b$, then rewrites $(-a) + a = 0$ (`neg_add_cancel`) and $(-a) + b = b - a$ (`add_comm`, `← sub_eq_add_neg`).

#### Physical & Engineering Implications

Converts strict ordering of state variables ($v_0 < v_1$ or $i_0 < i_1$) into strictly positive increments $\Delta v = v_1 - v_0 > 0$ and $\Delta i = i_1 - i_0 > 0$, essential for bounding chord slopes and eliminating $0/0$ singularities in secant discrete gradients.

### Theorem 5: `mul_lt_mul_of_pos_left` (Lines `1687–1691`)

```lean
theorem mul_lt_mul_of_pos_left {a b c : F} (hab : a < b) (hc : (0 : F) < c) :
    c * a < c * b
```

#### Mathematical Statement

For all $a, b, c \in F$, if $a < b$ and $0 < c$, then $c a < c b$.

#### How It Is Proved

Converts $a < b$ into $0 < b - a$ via `sub_pos_of_lt hab`, multiplies by $0 < c$ using `OrderedField.mul_pos hc` to get $0 < c (b - a)$, distributes via `rw [mul_sub]` to obtain $0 < c b - c a$, and concludes $c a < c b$ via `lt_of_sub_pos`.

#### Physical & Engineering Implications

Preserves strict ordering when scaling dimensionless semiconductor or magnetic response functions ($\exp(v / \eta V_T) - 1$ or $\tanh(i / I_{\text{sat}})$) by positive physical saturation amplitudes ($I_s > 0$ or $\Phi_{\text{sat}} > 0$).

### Theorem 6: `mul_lt_mul_of_pos_right` (Lines `1693–1696`)

```lean
theorem mul_lt_mul_of_pos_right {a b c : F} (hab : a < b) (hc : (0 : F) < c) :
    a * c < b * c
```

#### Mathematical Statement

For all $a, b, c \in F$, if $a < b$ and $0 < c$, then $a c < b c$.

#### How It Is Proved

Commutes both products via `rw [mul_comm a c, mul_comm b c]` and delegates directly to `mul_lt_mul_of_pos_left hab hc`.

#### Physical & Engineering Implications

Preserves strict voltage and current ordering when normalizing terminal quantities by positive inverse thermal voltage $(\eta V_T)^{-1} > 0$ (`shockley_is_drift_diffusion_diode`) or inverse saturation current $I_{\text{sat}}^{-1} > 0$ (`phiTanh_strict_mono`).

### Theorem 7: `diode_strict_pos_power` (Lines `1708–1728`)

```lean
theorem diode_strict_pos_power {i_D : F → F} (hd : IsDriftDiffusionDiode i_D)
    {v : F} (hv : v ≠ 0) :
    (0 : F) < v * i_D v
```

#### Mathematical Statement

For any drift-diffusion diode $i_D : F \to F$ satisfying $i_D(0) = 0$ and $\forall v_1 < v_2,\; i_D(v_1) < i_D(v_2)$, every non-zero terminal voltage $v \neq 0$ produces strictly positive dissipated electrical power:
$$v \neq 0 \implies 0 < v \cdot i_D(v)$$

#### How It Is Proved

Splits on `OrderedField.lt_trichotomy 0 v` ($0 < v \lor 0 = v \lor v < 0$):
1. **Forward bias (`0 < v`)**: Rewrites $0$ as $i_D(0)$ via `← hd.zero_bias` and applies `hd.strict_mono 0 v hpos` to deduce $0 < i_D(v)$. Then `OrderedField.mul_pos hpos hi` gives $0 < v \cdot i_D(v)$.
2. **Equilibrium (`0 = v`)**: Contradicts hypothesis `hv : v ≠ 0` via `False.elim (hv heq.symm)`.
3. **Reverse bias (`v < 0`)**: Rewrites $0 = i_D(0)$ and applies `hd.strict_mono v 0 hneg` to deduce $i_D(v) < 0$. Negating both factors via `neg_pos_of_neg` yields $0 < -v$ and $0 < -i_D(v)$. Multiplying via `OrderedField.mul_pos` gives $0 < (-v)(-i_D(v))$, and rewriting with `neg_mul_neg` yields $0 < v \cdot i_D(v)$.

#### Physical & Engineering Implications

Proves from pure carrier-transport monotonicity that **no passive p-n junction diode can ever rectify thermal equilibrium fluctuations or reverse leakage into net electrical energy** (resolving Brillouin's diode paradox at the constitutive level). In nonlinear SPICE transient solvers, this guarantees that every active diode branch acts as a strict energy sink whenever its branch voltage is non-zero.

### Theorem 8: `diode_nonneg_power` (Lines `1732–1744`)

```lean
theorem diode_nonneg_power {i_D : F → F} (hd : IsDriftDiffusionDiode i_D) (v : F) :
    (0 : F) ≤ v * i_D v
```

#### Mathematical Statement

For any drift-diffusion diode $i_D : F \to F$ and every bias voltage $v \in F$ (including $v = 0$):
$$0 \le v \cdot i_D(v)$$

#### How It Is Proved

Performs a three-way split via `OrderedField.lt_trichotomy v 0`:
- If $v < 0$, derives $v \neq 0$ from irreflexivity `OrderedField.lt_irrefl 0` and weakens `diode_strict_pos_power` via `le_of_lt`.
- If $v = 0$, rewrites with `zero_mul` to $0 \le 0$ and closes via `le_refl 0`.
- If $0 < v$, extracts $v \neq 0$ via `ne_of_gt` and weakens `diode_strict_pos_power` via `le_of_lt`.

#### Physical & Engineering Implications

Supplies the exact pointwise non-negativity certificate consumed by `finSum_nonneg` inside the network-wide unconditional Lyapunov decay theorems (`nonlinear_simulator_unconditional_decay` in Module 10 and `dual_nonlinear_simulator_unconditional_decay` in Module 13), ensuring $\Delta t \sum_e (\delta_G \bar{\phi}_e) \, i_{D,e}(\delta_G \bar{\phi}_e) \ge 0$ across arbitrarily many interconnected diode bridges and clamp networks.

### Theorem 9: `shockley_is_drift_diffusion_diode` (Lines `1757–1772`)

```lean
theorem shockley_is_drift_diffusion_diode {Is vt_inv : F} {exp : F → F}
    (hIs : (0 : F) < Is) (hvt : (0 : F) < vt_inv) (hexp : BoltzmannExpLaw exp) :
    IsDriftDiffusionDiode (shockleyCurrent Is vt_inv exp)
```

#### Mathematical Statement

Let $I_s > 0$ be the reverse saturation current, $v_{T,\text{inv}} = (\eta V_T)^{-1} > 0$ be the inverse scaled thermal voltage, and $\exp : F \to F$ satisfy $\exp(0) = 1$ and strict monotonicity. Then the Shockley current law
$$i_D(v) = I_s \big(\exp(v \cdot v_{T,\text{inv}}) - 1\big)$$
satisfies `IsDriftDiffusionDiode` (i.e., $i_D(0) = 0$ and $v_1 < v_2 \implies i_D(v_1) < i_D(v_2)$).

#### How It Is Proved

Constructs both fields of `IsDriftDiffusionDiode` via `refine ⟨?_, ?_⟩`:
1. **`zero_bias`**: Unfolds `shockleyCurrent` at $v = 0$ and applies `rw [zero_mul, hexp.exp_zero, sub_self, mul_zero]` to reduce $I_s (\exp(0 \cdot v_{T,\text{inv}}) - 1) = I_s (1 - 1) = 0$.
2. **`strict_mono`**: Given $v_1 < v_2$, scales on the right by $v_{T,\text{inv}} > 0$ via `mul_lt_mul_of_pos_right` to get $v_1 v_{T,\text{inv}} < v_2 v_{T,\text{inv}}$; applies `hexp.strict_mono` to get $\exp(v_1 v_{T,\text{inv}}) < \exp(v_2 v_{T,\text{inv}})$; translates both sides by $-1$ via `OrderedField.add_lt_add_left _ (-1)` (rewriting subtraction via `sub_eq_add_neg` and `add_comm`); and finally scales on the left by $I_s > 0$ via `mul_lt_mul_of_pos_left`.

#### Physical & Engineering Implications

Certifies that standard SPICE diode models (`IS > 0`, emission coefficient `N > 0`, absolute temperature `T > 0` so $\eta V_T = \eta k_B T / q_e > 0$) satisfy both strict dissipation (`diode_strict_pos_power`) and strict chord monotonicity across all real biases $(-\infty, +\infty)$. In Newton–Raphson MNA loops, strict monotonicity ensures the diode conductance stamp $g_D(v) = \frac{di_D}{dv} > 0$ never introduces negative-resistance folds or spurious multiple DC operating points.