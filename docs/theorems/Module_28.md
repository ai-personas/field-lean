# Module 28: Emergent Third-Law Absolute-Zero Barrier, Arithmetic-Midpoint Sub-Zero Catastrophe, Exact Clausius 1854 Cyclic State-Function Theorem, & Arbitrary-Graph Inter-Node Fourier Clausius Second Law

## Visual Proof & Implication Series (Module 28)

### 1. Labeled Educational Infographic — Third-Law T > 0 Log-Mean Barrier, Kelvin Thermoelectric Demon & Zero-dt Johnson-Nyquist Noise (Modules 28, 29, 39)
![Module 28 Educational Infographic](../../graphics/infographic_05_third_law_kelvin_nyquist_m28_m29_m39.jpg)

### 2. Three-Panel Quantitative Step-by-Step Proof & Implication Storyboard
![Module 28 3-Panel Visual Proof Storyboard](../../graphics/proof_series_m28.png)

### 3. Physical Domain & Hardware Architecture Plate
![Module 28 Physical Architecture Plate](../../graphics/m21_28_third_law_thermal_barrier.jpg)

> **Lean 4.15.0 Module Source**: [`lean/modules/Module_28_Emergent_Third_Law_Absolute_Zero_Barrier_Arithme.lean`](../../lean/modules/Module_28_Emergent_Third_Law_Absolute_Zero_Barrier_Arithme.lean) (1,589 lines, **39 machine-verified theorems**, `0 sorryAx`, `0 Classical.choice`)


**Source File:** `/working_dir/c_f4e060e547ec32d0/artifacts/file_generation/ttl=63d/output/axiomatic_circuits.lean` (Lines `12605–14193`)  
**Interactive Multiphysics Track Cross-Reference:** `/working_dir/c_e983cdd63f046434/artifacts/file_generation/ttl=63d/output/axiomatic_circuits.lean` (Interactive Module 28 *Electrochemical Faraday–Nernst–Butler–Volmer Cells, Double-Layer Interfaces, & Overpotential Entropy* at Lines `12731–13397`; Stock Module 32 *Electrochemical Intercalation Batteries & Bregman SoC Mixing* at Lines `17929–18967`)  
**Declaration Inventory:** `43` total declarations — `39` theorems (`0` private theorems), `2` structures (`HomomorphicBoltzmannExpLaw`, `ConvexBoltzmannExpLaw`), and `2` definitions (`tempBoltzmann`, `logMeanBoltzmann`) (`0` axioms, `0` `sorry`).

![Third-Law & Thermodynamic Calorimetry](../../graphics/fig_09_thermoelectric_photonic_carnot.jpg)

## 1. Intuitive Visual Walkthrough

### 1.1 Why Arithmetic-Midpoint Thermal SPICE Crashes Below $0\,\text{K}$—and How Boltzmann Coordinates Cure It

In standard electro-thermal circuit simulators, engineers routinely apply the same Crank–Nicolson / implicit trapezoidal midpoint rule $T_{\text{mid}} = (T_1 + T_0)/2$ used for linear $RC$ circuits to thermal Fourier cooling $C_{\text{th}}(T_1 - T_0) = -\Delta t\,G_{\text{th}}\bigl(\frac{T_1 + T_0}{2} - T_{\text{amb}}\bigr)$. **Module 28** begins by constructively proving that **arithmetic-midpoint thermal integration violates the Third Law of Thermodynamics**:

1. **The Arithmetic-Midpoint Sub-Zero Catastrophe (`Theorems 28.1a – 28.1c`)**: Solving the midpoint Fourier update yields $T_1 = \frac{2 C_{\text{th}} T_0 - \Delta t G_{\text{th}}(T_0 - 2 T_{\text{amb}})}{2 C_{\text{th}} + \Delta t G_{\text{th}}}$. Whenever a power device starts hotter than twice ambient ($T_0 > 2 T_{\text{amb}}$) and the simulator takes a stiff step $\Delta t > \frac{2 C_{\text{th}} T_0}{G_{\text{th}}(T_0 - 2 T_{\text{amb}})}$, $T_1$ becomes **strictly negative**! Specifically, for **every** $C_{\text{th}}, G_{\text{th}}, T_{\text{amb}} > 0$, starting at $T_0 = 4 T_{\text{amb}} > 0$ with $\Delta t = 6 C_{\text{th}}/G_{\text{th}} > 0$ drives $T_1 = -T_{\text{amb}}/2 < 0$ across absolute zero into unphysical negative Kelvin territory.
2. **Membraneless GF5 Vortex Emergent Exponential Positivity & Boltzmann Third-Law Barrier (`Theorems 28.2a – 28.2g`)**: How do we enforce $T > 0$ structurally without ad-hoc clipping? Parameterize temperature by its dimensionless Boltzmann logarithmic-entropy coordinate $u = (S - S_{\text{ref}})/C_{\text{th}} \in F$ via $T(u) = T_{\text{ref}}\exp(u)$. Remarkably, Module 28 does **not** even assume $\exp(u) > 0$: from $\exp(0) = 1$ and $\exp(x + y) = \exp(x)\exp(y)$ **alone**, $\exp(u) = (\exp(u/2))^2$ and $\exp(u)\exp(-u) = 1$, forcing $0 < \exp(u)$ for every $u \in F$! Consequently, both $T(u) > 0$ and the discrete logarithmic-mean step temperature $T_{\ln}(u_0, u_1) = \frac{T(u_1) - T(u_0)}{u_1 - u_0} > 0$ are strictly above absolute zero for **all** finite entropy coordinates, satisfying the complete Carlson–Ostrowski strict mean hierarchy $0 < G < L < A$.
3. **Zero-Quadrature-Error Entropy State Function & Clausius 1854 Cyclic Inequality (`Theorems 28.3a – 28.3d`)**: Evaluating discrete device entropy $\Delta S_{\text{dev}} = \frac{C_{\text{th}}(T(u_1) - T(u_0))}{T_{\ln}(u_0, u_1)}$ cancels $T(u_1) - T(u_0)$ identically, leaving the exact state difference $\Delta S_{\text{dev}} = C_{\text{th}}(u_1 - u_0)$ with **zero** $\mathcal{O}(\Delta t^p)$ truncation error! Over any $N$-step closed cycle $u(N) = u(0)$ exchanging heat $Q_{\text{in},k}$ with arbitrary time-varying baths $T_{\text{amb},k} > 0$, $\sum_{k=0}^{N-1} \Delta S_{\text{dev},k} = 0$ and Clausius's 1854 cyclic integral emerges cleanly:

$$\sum_{k=0}^{N-1} \frac{Q_{\text{in},k}}{T_{\text{amb},k}} = -\sum_{k=0}^{N-1} \left(\frac{Q_{\text{diss},k}}{T_{\ln,k}} + \frac{\Delta t_k\,G_{\text{th},k}(T_{\ln,k} - T_{\text{amb},k})^2}{T_{\ln,k}\,T_{\text{amb},k}}\right) \le 0$$

4. **Arbitrary-Graph Inter-Node Fourier Second Law & Arrow of Time (`Theorems 28.4 – 28.5`)**: On any multi-body thermal network graph $G_{\text{th}} : \mathrm{CircuitGraph}\,V_{\text{th}}\,E_{\text{th}}$, applying `discrete_green_gauss` to the negative inverse-temperature cochain $\phi_{\text{inv}}(v) = -1/T_{\ln}(v)$ transforms nodal calorimetry into a sum of strictly non-negative edge entropy productions $\sum_e \frac{\Delta t\,G_e(T_{\text{src}} - T_{\text{dst}})^2}{T_{\text{src}} T_{\text{dst}}} \ge 0$, proving that an isolated Boltzmann thermal graph conserves total internal energy $\sum_v C_{\text{th}}(v) T(u_N(v))$ identically while strictly forbidding Poincaré recurrence ($u(N) \ne u(0)$) whenever any heat flows.

### 1.2 Thermodynamic Integrator & Clausius Cochain Architecture Diagram

```mermaid

flowchart TD

    subgraph BAD["Naive Arithmetic-Midpoint Catastrophe (Theorems 28.1a - 28.1c)"]

        AM["Trapezoidal Midpoint Fourier Step (T_mid = (T_1 + T_0) / 2)"]

        WIT["Universal Witness (T_0 = 4 T_amb > 0, dt = 6 C_th / G_th > 0)"]

        SUB["Third-Law Violation! (T_1 = -T_amb / 2 < 0 Sub-Absolute-Zero)"]

        AM --> WIT --> SUB

    end

    subgraph BOLTZ["Boltzmann Logarithmic-Entropy Barrier (Theorems 28.2a - 28.2g)"]

        HOM["Group Homomorphism Only (exp(0) = 1, exp(x+y) = exp(x) exp(y))"]

        POS["Emergent Square Positivity (exp(u) = (exp(u/2))^2 > 0, No Positivity Axiom!)"]

        GLA["Third-Law Barrier & Mean Hierarchy (0 < G < L = T_ln(u0, u1) < A)"]

        HOM --> POS --> GLA

    end

    subgraph CLAUS["Clausius 1854 Cycle & Thermal-Graph Arrow of Time (Theorems 28.3 - 28.5)"]

        EXS["Zero-Error Entropy State Function (dS_dev = C_th(T1 - T0)/T_ln = C_th(u1 - u0))"]

        CYC["Clausius 1854 Multi-Bath Cycle (u(N)=u(0) => Sum(Q_in / T_amb) = -Sum(sigma_gen) <= 0)"]

        INV["Inverse-Temperature Cochain on G_th (discrete_green_gauss on phi_inv = -1/T_ln)"]

        ARR["Isolated Boltzmann Graph Arrow of Time (Energy Conserved, S(0) < S(N) => u(N) != u(0))"]

        EXS --> CYC

        EXS --> ARR

        INV --> ARR

    end

    GLA --> EXS

    GLA --> INV

```

### 1.3 Cross-Reference: Interactive Multiphysics Track Module 28 (Electrochemical Nernst–Butler–Volmer Cells)

In the companion interactive multiphysics track (`/working_dir/c_e983cdd63f046434/artifacts/file_generation/ttl=63d/output/axiomatic_circuits.lean`, **Interactive Module 28, Lines `12731–13397`**; compare also **Stock Module 32, Lines `17929–18967`**), the exponential activation and Clausius overpotential machinery is instantiated for **electrochemical Faraday–Nernst–Butler–Volmer batteries, supercapacitor Helmholtz double layers, and fuel cells**:

- **Constructive Rational Activation Exponential (`EchemExpLaw`, L12742–L12746; `echemPiecewiseLinearExpWitness`, L12884–L12888)**: Constructs $e_{\text{pw}}(x) = 1/(1 - x)$ for $x < 0$ and $1 + x$ for $x \ge 0$, proving $e_{\text{pw}}(0)=1$, $e_{\text{pw}}(x)>0$, exact inversion symmetry $e_{\text{pw}}(-x)\,e_{\text{pw}}(x)=1$ (`echem_piecewise_exp_reciprocal`), and strict monotonicity over any `OrderedField F`.
- **Asymmetric Butler–Volmer Kinetics & Drift-Diffusion Embedding (`butler_volmer_is_drift_diffusion`, L12964–L12970; `butler_volmer_overpotential_dissipation_strict_pos`, L12976–L12981)**: Proves $i_{\text{BV}}(\eta) = I_0\bigl[\exp(\alpha_a\eta/V_{\text{bv}}) - \exp(-\alpha_c\eta/V_{\text{bv}})\bigr]$ satisfies Module 8's `IsDriftDiffusionDiode`, so surface charge-transfer overpotential dissipation $\eta\,i_{\text{BV}}(\eta) > 0$ for all $\eta \ne 0$.
- **Faraday–Nernst–Helmholtz Cell Conservation & Open-Circuit Self-Relaxation (`electrochem_cell_step_conservation`, L13050–L13101; `electrochem_open_circuit_relaxation_decay`, L13111–L13157)**: Couples Faraday state-of-charge stoichiometry $Q_{\text{cap}}(\xi_1 - \xi_0) = \Delta t\,\bar{i}_F$, Nernst chemical potential $\Delta U_{\text{chem}} = Q_{\text{cap}}\bar{E}_{\text{ocv}}(\xi_1 - \xi_0)$, and Helmholtz double-layer capacitance $C_{\text{dl}}(v_{\text{dl},1} - v_{\text{dl},0}) = \Delta t(\bar{i}_{\text{cell}} - \bar{i}_F)$ to prove exact cell First-Law conservation and open-circuit relaxation decay $\Delta(U_{\text{chem}} + \frac{1}{2}C_{\text{dl}}v_{\text{dl}}^2) = -\Delta t\,\bar{\eta}\,\bar{i}_F \le 0$.
- **Electrochemical Clausius Entropy & Rational Nernst Lattice-Activity Secants (`electrochem_clausius_entropy_nonneg_and_pos`, L13183–L13224; `nernst_rational_activity_monotone_and_secant`, L13266–L13282)**: Connects electrolyte + Butler–Volmer heat directly to Stock Module 28's `dSUniverseStep` decomposition at $T_{\ln} > 0$, and proves the exact pole-aware lattice-site secant factorization $\frac{\xi_1}{1 - \xi_1} - \frac{\xi_0}{1 - \xi_0} = \frac{\xi_1 - \xi_0}{(1 - \xi_0)(1 - \xi_1)}$ on $0 < \xi < 1$.

## 2. Structures & Definitions Catalog (`4` Non-Theorem Declarations)

### `structure HomomorphicBoltzmannExpLaw` (Lines `12980–12981`)

```lean
structure HomomorphicBoltzmannExpLaw (exp : F → F) extends BoltzmannExpLaw exp : Prop where
  exp_add : ∀ x y : F, exp (x + y) = exp x * exp y
```

**Mathematical Definition:**
$$\exp(0) = 1,\quad x < y \implies \exp(x) < \exp(y),\quad \exp(x + y) = \exp(x)\exp(y)$$

**Physical Role:** Operational Boltzmann exponential law over `OrderedField F` equipped with the additive-to-multiplicative homomorphism law (strict positivity $0 < \exp(u)$ is **not** assumed—it emerges via Theorem 28.2a).

### `structure ConvexBoltzmannExpLaw` (Lines `12985–12986`)

```lean
structure ConvexBoltzmannExpLaw (exp : F → F) extends HomomorphicBoltzmannExpLaw exp : Prop where
  tangent_ineq : ∀ x : F, x ≠ 0 → 1 + x < exp x
```

**Mathematical Definition:**
$$\mathrm{HomomorphicBoltzmannExpLaw}(\exp) \;\land\; (\forall x \ne 0,\; 1 + x < \exp(x))$$

**Physical Role:** Convex Boltzmann exponential law adding the strict supporting-tangent inequality at $x = 0$ (whose hypotheses imply strict monotonicity automatically via Theorem 28.2b).

### `def tempBoltzmann` (Lines `13015–13016`)

```lean
def tempBoltzmann (T_ref : F) (exp : F → F) (u : F) : F :=
  T_ref * exp u
```

**Mathematical Definition:**
$$T(u) = T_{\text{ref}}\,\exp(u), \qquad u = \ln(T / T_{\text{ref}}) = \frac{S - S_{\text{ref}}}{C_{\text{th}}}$$

**Physical Role:** Exponential Boltzmann absolute temperature parameterized by the unconstrained dimensionless logarithmic-entropy state variable $u \in F$.

### `def logMeanBoltzmann` (Lines `13020–13022`)

```lean
def logMeanBoltzmann [DecidableEq F] (T_ref : F) (exp : F → F) (u0 u1 : F) : F :=
  if u1 = u0 then tempBoltzmann T_ref exp u0
  else (tempBoltzmann T_ref exp u1 - tempBoltzmann T_ref exp u0) / (u1 - u0)
```

**Mathematical Definition:**
$$T_{\ln}(u_0, u_1) = \begin{cases} T(u_0) & \text{if } u_1 = u_0, \\ \dfrac{T(u_1) - T(u_0)}{u_1 - u_0} & \text{if } u_1 \ne u_0. \end{cases}$$

**Physical Role:** Removable-singularity-safe discrete logarithmic-mean Boltzmann temperature over step $[u_0, u_1]$ ensuring exact zero-quadrature-error entropy integration.

## 3. Complete Theorem Reference (`39` Theorems — 100% Coverage)

### 3.1 `m25_two_mul` (Lines `12613–12615`)

```lean
theorem m25_two_mul (x : F) : 2 * x = x + x
```

**Mathematical Statement:**
$$2 x = x + x$$

**How It Is Proved:** Unfolds `2 * x` as `(1 + 1) * x` and rewrites via `add_mul` and `one_mul`.

**Physical & Engineering Implications:** Normalizes left multiplication by `2` into additive doubling over `OrderedField F`.

### 3.2 `m25_mul_two` (Lines `12617–12618`)

```lean
theorem m25_mul_two (x : F) : x * 2 = x + x
```

**Mathematical Statement:**
$$x \cdot 2 = x + x$$

**How It Is Proved:** Commutes `x * 2` to `2 * x` via `mul_comm` and applies `m25_two_mul`.

**Physical & Engineering Implications:** Normalizes right multiplication by `2` when clearing midpoint denominators `(T_1 + T_0) / 2`.

### 3.3 `m25_half_add_half` (Lines `12620–12621`)

```lean
theorem m25_half_add_half (x : F) : x / 2 + x / 2 = x
```

**Mathematical Statement:**
$$\frac{x}{2} + \frac{x}{2} = x$$

**How It Is Proved:** Rewrites `x / 2 + x / 2` as `(x / 2) * 2` via `← m25_mul_two` and cancels `/ 2 * 2` via `div_mul_cancel x two_ne_zero`.

**Physical & Engineering Implications:** Key halving split $u = u/2 + u/2$ that drives the emergent exponential square factorization $\exp(u) = (\exp(u/2))^2 > 0$!

### 3.4 `m25_one_ne_zero` (Lines `12623–12624`)

```lean
theorem m25_one_ne_zero : (1 : F) ≠ 0 :=
  ne_of_gt OrderedField.zero_lt_one
```

**Mathematical Statement:**
$$1 \ne 0$$

**How It Is Proved:** Applies `ne_of_gt` directly to the ordered-field axiom `OrderedField.zero_lt_one`.

**Physical & Engineering Implications:** Certifies non-degeneracy of the unit element so $\exp(u)\exp(-u) = 1$ forces $\exp(u) \ne 0$.

### 3.5 `m25_neg_ne_zero` (Lines `12626–12628`)

```lean
theorem m25_neg_ne_zero {x : F} (hx : x ≠ 0) : -x ≠ 0
```

**Mathematical Statement:**
$$x \ne 0 \implies -x \ne 0$$

**How It Is Proved:** Assumes `-x = 0`, deduces `x = 0` via `eq_zero_of_neg_eq_zero`, and contradicts `hx : x ≠ 0`.

**Physical & Engineering Implications:** Preserves non-zeroness under sign reversal when swapping $(u_1 - u_0)$ and $(u_0 - u_1) = -(u_1 - u_0)$.

### 3.6 `m25_sub_ne_zero_of_ne` (Lines `12630–12632`)

```lean
theorem m25_sub_ne_zero_of_ne {a b : F} (h : a ≠ b) : a - b ≠ 0
```

**Mathematical Statement:**
$$a \ne b \implies a - b \ne 0$$

**How It Is Proved:** Assumes `a - b = 0`, extracts `a = b` via `sub_eq_zero_iff.mp`, and contradicts `h : a ≠ b`.

**Physical & Engineering Implications:** Guarantees non-vanishing secant denominators $(u_1 - u_0) \ne 0$ and strict square positivity $(T_{\text{src}} - T_{\text{dst}})^2 > 0$.

### 3.7 `m25_add_lt_add` (Lines `12634–12639`)

```lean
theorem m25_add_lt_add {a b c d : F} (hab : a < b) (hcd : c < d) : a + c < b + d
```

**Mathematical Statement:**
$$a < b \;\land\; c < d \implies a + c < b + d$$

**How It Is Proved:** Combines `a + c < b + c` (via `add_comm` and `OrderedField.add_lt_add_left`) with `b + c < b + d` via `OrderedField.lt_trans`.

**Physical & Engineering Implications:** Combines simultaneous upper/lower exponential bounds $P < \exp(d)$ and $-P^{-1} < -\exp(-d)$ into $P - P^{-1} < \exp(d) - \exp(-d)$.

### 3.8 `m25_lt_of_mul_pos_right` (Lines `12641–12645`)

```lean
theorem m25_lt_of_mul_pos_right {a b c : F} (h : a * c < b * c) (hc : (0 : F) < c) : a < b
```

**Mathematical Statement:**
$$a c < b c \;\land\; c > 0 \implies a < b$$

**How It Is Proved:** Multiplies both sides on the right by `c⁻¹ > 0` (`inv_pos hc`) via `mul_lt_mul_of_pos_right` and cancels `* c / c` with `mul_div_cancel_right`.

**Physical & Engineering Implications:** Cancels strictly positive thermal factors in strict mean inequalities.

### 3.9 `m25_lt_of_mul_pos_left` (Lines `12647–12649`)

```lean
theorem m25_lt_of_mul_pos_left {a b c : F} (h : c * a < c * b) (hc : (0 : F) < c) : a < b
```

**Mathematical Statement:**
$$c a < c b \;\land\; c > 0 \implies a < b$$

**How It Is Proved:** Commutes `c * a` and `c * b` via `mul_comm` and delegates to `m25_lt_of_mul_pos_right`.

**Physical & Engineering Implications:** Left-cancellation of positive reference temperatures $T_{\text{ref}} > 0$ across strict inequalities.

### 3.10 `m25_div_lt_zero_iff_of_pos` (Lines `12651–12661`)

```lean
theorem m25_div_lt_zero_iff_of_pos {a b : F} (hb : (0 : F) < b) :
    a / b < 0 ↔ a < 0
```

**Mathematical Statement:**
$$b > 0 \implies \left(\frac{a}{b} < 0 \iff a < 0\right)$$

**How It Is Proved:** In `(→)`, multiplies `a / b < 0` by `b > 0` and cancels `/ b * b`; in `(←)`, multiplies `a < 0` by `b⁻¹ > 0`.

**Physical & Engineering Implications:** Reduces the sub-absolute-zero sign test $T_1 < 0$ on the closed-form Crank–Nicolson fraction directly to its numerator.

### 3.11 `m25_lt_div_iff_of_pos` (Lines `12663–12674`)

```lean
theorem m25_lt_div_iff_of_pos {a b c : F} (hc : (0 : F) < c) :
    a < b / c ↔ a * c < b
```

**Mathematical Statement:**
$$c > 0 \implies \left(a < \frac{b}{c} \iff a c < b\right)$$

**How It Is Proved:** Multiplies on the right by `c > 0` (forward) and by `c⁻¹ > 0` (reverse), cancelling denominators via `div_mul_cancel` and `mul_div_cancel_right`.

**Physical & Engineering Implications:** Clears positive entropy-step denominators $(u_1 - u_0) > 0$ when proving strict lower bounds on `logMeanBoltzmann`.

### 3.12 `m25_div_lt_iff_of_pos` (Lines `12676–12687`)

```lean
theorem m25_div_lt_iff_of_pos {a b c : F} (hc : (0 : F) < c) :
    b / c < a ↔ b < a * c
```

**Mathematical Statement:**
$$c > 0 \implies \left(\frac{b}{c} < a \iff b < a c\right)$$

**How It Is Proved:** Symmetric counterpart to `m25_lt_div_iff_of_pos`, multiplying by `c > 0` forward and `c⁻¹ > 0` backward.

**Physical & Engineering Implications:** Clears positive denominators $(u_1 - u_0) > 0$ when proving strict upper bounds $L < T(u_1)$ and $L < A$ on `logMeanBoltzmann`.

### 3.13 `m25_neg_div` (Lines `12689–12690`)

```lean
theorem m25_neg_div (a b : F) : (-a) / b = -(a / b)
```

**Mathematical Statement:**
$$\frac{-a}{b} = -\left(\frac{a}{b}\right)$$

**How It Is Proved:** Rewrites divisions via `div_eq_mul_inv` and applies `neg_mul`.

**Physical & Engineering Implications:** Pulls minus signs out of reservoir heat-to-temperature ratios $Q_{\text{in}} / T_{\text{amb}} = -(Q_{\text{sink}} / T_{\text{amb}})$.

### 3.14 `m25_add_div` (Lines `12692–12693`)

```lean
theorem m25_add_div (a b c : F) : (a + b) / c = a / c + b / c
```

**Mathematical Statement:**
$$\frac{a + b}{c} = \frac{a}{c} + \frac{b}{c}$$

**How It Is Proved:** Rewrites divisions via `div_eq_mul_inv` and applies `add_mul`.

**Physical & Engineering Implications:** Distributes division by node or bath temperature across multi-channel heat balances.

### 3.15 `m25_sub_div` (Lines `12695–12696`)

```lean
theorem m25_sub_div (a b c : F) : (a - b) / c = a / c - b / c
```

**Mathematical Statement:**
$$\frac{a - b}{c} = \frac{a}{c} - \frac{b}{c}$$

**How It Is Proved:** Rewrites divisions via `div_eq_mul_inv` and applies `sub_mul`.

**Physical & Engineering Implications:** Splits node calorimetry $dU_{\text{th}}(v) / T_{\ln}(v) = (Q_{\text{diss}}(v) - \operatorname{div}_{G_{\text{th}}} q(v)) / T_{\ln}(v)$ into local dissipation entropy plus graph conduction divergence.

### 3.16 `m25_neg_div_neg` (Lines `12698–12701`)

```lean
theorem m25_neg_div_neg {a b : F} (hb : b ≠ 0) : (-a) / (-b) = a / b
```

**Mathematical Statement:**
$$b \ne 0 \implies \frac{-a}{-b} = \frac{a}{b}$$

**How It Is Proved:** Applies `(eq_div_iff_mul_eq (m25_neg_ne_zero hb)).mpr` symmetrically and simplifies `(a / b) * (-b) = -a` via `neg_mul` and `mul_div_cancel_left`.

**Physical & Engineering Implications:** Cancels simultaneous numerator/denominator sign flips in difference quotients.

### 3.17 `m25_sub_div_sub_swap` (Lines `12703–12707`)

```lean
theorem m25_sub_div_sub_swap {a b c d : F} (hcd : c ≠ d) :
    (a - b) / (c - d) = (b - a) / (d - c)
```

**Mathematical Statement:**
$$c \ne d \implies \frac{a - b}{c - d} = \frac{b - a}{d - c}$$

**How It Is Proved:** Rewrites `a - b = -(b - a)` and `c - d = -(d - c)` via `← neg_sub`, then applies `m25_neg_div_neg`.

**Physical & Engineering Implications:** Guarantees exact time-reversal symmetry $T_{\ln}(u_0, u_1) = T_{\ln}(u_1, u_0)$ of the discrete logarithmic-mean temperature.

### 3.18 `m25_finSum_forward_telescope` (Lines `12709–12716`)

```lean
theorem m25_finSum_forward_telescope (N : Nat) (f : Nat → F) :
    finSum N (fun k => f (k.val + 1) - f k.val) = f N - f 0
```

**Mathematical Statement:**
$$\sum_{k=0}^{N-1} \bigl(f(k + 1) - f(k)\bigr) = f(N) - f(0)$$

**How It Is Proved:** Factors out a minus sign `f(k+1) - f(k) = -(f(k) - f(k+1))` via `neg_sub` and `finSum_neg`, invokes `yee2d_finSum_telescope N f`, and flips `-(f 0 - f N) = f N - f 0`.

**Physical & Engineering Implications:** Telescopes $N$-step cumulative entropy increments $\sum_{k=0}^{N-1} \Delta S_k = S(N) - S(0)$ and internal energy sums across arbitrary trajectories and closed cycles.

### 3.19 `arithmetic_midpoint_fourier_closed_form` (Lines `12726–12806`)

```lean
theorem arithmetic_midpoint_fourier_closed_form
    {C_th T0 T1 T_amb dt G_th : F}
    (hC : (0 : F) < C_th) (hdt : (0 : F) ≤ dt) (hG : (0 : F) ≤ G_th)
    (h_evol : C_th * (T1 - T0) = -(dt * (G_th * ((T1 + T0) / 2 - T_amb)))) :
    (0 : F) < 2 * C_th + dt * G_th ∧
    T1 = (2 * C_th * T0 - dt * G_th * (T0 - 2 * T_amb)) / (2 * C_th + dt * G_th) ∧
    (T1 < 0 ↔ 2 * C_th * T0 < dt * G_th * (T0 - 2 * T_amb))
```

**Mathematical Statement:**
$$C_{\text{th}} > 0 \;\land\; \Delta t \ge 0 \;\land\; G_{\text{th}} \ge 0 \;\land\; C_{\text{th}}(T_1 - T_0) = -\Delta t\,G_{\text{th}}\!\left(\frac{T_1 + T_0}{2} - T_{\text{amb}}\right) \implies T_1 = \frac{2 C_{\text{th}} T_0 - \Delta t\,G_{\text{th}}(T_0 - 2 T_{\text{amb}})}{2 C_{\text{th}} + \Delta t\,G_{\text{th}}} \;\land\; \bigl(T_1 < 0 \iff 2 C_{\text{th}} T_0 < \Delta t\,G_{\text{th}}(T_0 - 2 T_{\text{amb}})\bigr)$$

**How It Is Proved:** Proves `0 < 2*C_th + dt*G_th` from `0 < C_th` and `0 ≤ dt*G_th`. Multiplies the implicit-midpoint Fourier evolution equation by `2`, rearranges linear terms in `T1` to obtain `(2*C_th + dt*G_th)*T1 = 2*C_th*T0 - dt*G_th*(T0 - 2*T_amb)`, divides by `2*C_th + dt*G_th ≠ 0`, and characterizes `T1 < 0` via `m25_div_lt_zero_iff_of_pos`.

**Physical & Engineering Implications:** Proves **Theorem 28.1a**: exposes the exact algebraic mechanism of the **Crank–Nicolson / Trapezoidal Thermal Overshoot**! Even though naive implicit-midpoint integration is A-stable for linear ODEs, it is **not positivity-preserving**: whenever $T_0 > 2 T_{\text{amb}}$ and $\Delta t > \frac{2 C_{\text{th}} T_0}{G_{\text{th}}(T_0 - 2 T_{\text{amb}})}$, a single step shoots $T_1$ strictly below $0\,\text{K}$!

### 3.20 `arithmetic_midpoint_fourier_subzero_violation` (Lines `12815–12824`)

```lean
theorem arithmetic_midpoint_fourier_subzero_violation
    {C_th T0 T1 T_amb dt G_th : F}
    (hC : (0 : F) < C_th) (hdt : (0 : F) ≤ dt) (hG : (0 : F) ≤ G_th)
    (h_evol : C_th * (T1 - T0) = -(dt * (G_th * ((T1 + T0) / 2 - T_amb))))
    (h_overshoot : 2 * C_th * T0 < dt * G_th * (T0 - 2 * T_amb)) :
    (0 : F) < 2 * C_th + dt * G_th ∧
    T1 = (2 * C_th * T0 - dt * G_th * (T0 - 2 * T_amb)) / (2 * C_th + dt * G_th) ∧
    T1 < 0
```

**Mathematical Statement:**
$$2 C_{\text{th}} T_0 < \Delta t\,G_{\text{th}}(T_0 - 2 T_{\text{amb}}) \implies 2 C_{\text{th}} + \Delta t\,G_{\text{th}} > 0 \;\land\; T_1 < 0$$

**How It Is Proved:** Applies `arithmetic_midpoint_fourier_closed_form` and feeds `h_overshoot` into the `.mpr` direction of its third conjunct.

**Physical & Engineering Implications:** Proves **Theorem 28.1b**: refutes naive arithmetic-midpoint temperature averaging $(T_1 + T_0)/2$ as a thermodynamically admissible electro-thermal integrator, since $T_1 < 0$ breaks $1/T$ Clausius entropy and causes singular sign inversions.

### 3.21 `arithmetic_midpoint_positive_bath_subzero_witness` (Lines `12832–12933`)

```lean
theorem arithmetic_midpoint_positive_bath_subzero_witness
    {C_th G_th T_amb : F}
    (hC : (0 : F) < C_th) (hG : (0 : F) < G_th) (hTamb : (0 : F) < T_amb) :
    let T0 := 4 * T_amb
    let dt := ((4 + 2) * C_th) / G_th
    let T1 := -(T_amb / 2)
    (0 : F) < T0 ∧ (0 : F) < dt ∧
    C_th * (T1 - T0) = -(dt * (G_th * ((T1 + T0) / 2 - T_amb))) ∧
    T1 < 0
```

**Mathematical Statement:**
$$C_{\text{th}} > 0 \;\land\; G_{\text{th}} > 0 \;\land\; T_{\text{amb}} > 0 \implies T_0 := 4 T_{\text{amb}} > 0,\;\; \Delta t := \frac{6 C_{\text{th}}}{G_{\text{th}}} > 0,\;\; T_1 := -\frac{T_{\text{amb}}}{2} < 0 \text{ satisfies } C_{\text{th}}(T_1 - T_0) = -\Delta t\,G_{\text{th}}\!\left(\frac{T_1 + T_0}{2} - T_{\text{amb}}\right)$$

**How It Is Proved:** Verifies `0 < 4 * T_amb`, `0 < 6 * C_th / G_th`, and `-(T_amb / 2) < 0` directly from `hC`, `hG`, `hTamb`. To prove the midpoint evolution equation without fractions, multiplies both sides by `4 ≠ 0` (`eq_of_mul_right_cancel four_ne_zero`), cancels `/ G_th * G_th`, and shows both sides reduce identically to `-(C_th * (18 * T_amb))` (`(4 + 2) * (2 + 1) = 4 * 4 + 2 = 18`).

**Physical & Engineering Implications:** Proves **Theorem 28.1c**: exhibits a concrete, parameter-universal counterexample over **every** `OrderedField F`! Cooling a hot power transistor at $T_0 = 1200\,\text{K}$ ($4 T_{\text{amb}}$) into a room-temperature heatsink at $T_{\text{amb}} = 300\,\text{K}$ over a step of $6\tau_{\text{th}}$ drives the simulated die temperature to **$-150\,\text{K}$** under arithmetic-midpoint SPICE thermal stepping.

### 3.22 `emergent_exp_pos_from_homomorphism` (Lines `12945–12976`)

```lean
theorem emergent_exp_pos_from_homomorphism {exp : F → F}
    (h_zero : exp 0 = 1)
    (h_add : ∀ x y : F, exp (x + y) = exp x * exp y) (u : F) :
    exp u = sq (exp (u / 2)) ∧
    exp u * exp (-u) = 1 ∧
    exp u ≠ 0 ∧
    (0 : F) < exp u
```

**Mathematical Statement:**
$$\exp(0) = 1 \;\land\; (\forall x\,y,\; \exp(x + y) = \exp(x)\exp(y)) \implies \forall u,\;\; \exp(u) = \bigl(\exp(u/2)\bigr)^2 \;\land\; \exp(u)\exp(-u) = 1 \;\land\; \exp(u) \ne 0 \;\land\; \exp(u) > 0$$

**How It Is Proved:** Writes `u = u/2 + u/2` (`m25_half_add_half`) and applies `h_add` to get `exp u = (exp (u/2))^2` (`h_sq`). Writes `0 = u + (-u)` and applies `h_add` and `h_zero` to get `exp u * exp (-u) = 1` (`h_inv`). If `exp u = 0`, then `0 = 1`, contradicting `m25_one_ne_zero` (`h_ne`). Finally, since `exp u ≠ 0`, `exp (u/2) ≠ 0`, so `sq_pos_of_ne_zero` applied to `h_sq` yields `0 < exp u`!

**Physical & Engineering Implications:** Proves **Theorem 28.2a**: **positivity of the exponential is not an independent axiom**! Over any ordered field, the additive-to-multiplicative homomorphism law alone forces $\exp(u)$ to be a non-vanishing square, erecting an algebraic barrier against zero and negative values.

### 3.23 `emergent_boltzmann_law_from_hom_and_tangent` (Lines `12992–13011`)

```lean
theorem emergent_boltzmann_law_from_hom_and_tangent {exp : F → F}
    (h_zero : exp 0 = 1)
    (h_add : ∀ x y : F, exp (x + y) = exp x * exp y)
    (h_tan : ∀ x : F, x ≠ 0 → 1 + x < exp x) :
    ConvexBoltzmannExpLaw exp
```

**Mathematical Statement:**
$$\exp(0) = 1 \;\land\; (\forall x\,y,\; \exp(x + y) = \exp(x)\exp(y)) \;\land\; (\forall x \ne 0,\; 1 + x < \exp(x)) \implies \mathrm{ConvexBoltzmannExpLaw}(\exp)$$

**How It Is Proved:** Need only derive strict monotonicity `x < y → exp x < exp y`. For `x < y`, `y - x > 0` so `y - x ≠ 0`; the supporting tangent inequality gives `1 < 1 + (y - x) < exp (y - x)`. Multiplying on the left by `exp x > 0` (from `emergent_exp_pos_from_homomorphism`) and rewriting `exp x * exp (y - x) = exp (x + (y - x)) = exp y` gives `exp x < exp y`.

**Physical & Engineering Implications:** Proves **Theorem 28.2b**: shows that strict monotonicity of `BoltzmannExpLaw` also emerges automatically once the homomorphism law and convex supporting-tangent inequality $1 + x < \exp(x)$ ($x \ne 0$) hold.

### 3.24 `m25_tempBoltzmann_strict_mono` (Lines `13024–13028`)

```lean
theorem m25_tempBoltzmann_strict_mono {T_ref : F} {exp : F → F}
    (hexp : BoltzmannExpLaw exp) (hTref : (0 : F) < T_ref) {u0 u1 : F} (h : u0 < u1) :
    tempBoltzmann T_ref exp u0 < tempBoltzmann T_ref exp u1
```

**Mathematical Statement:**
$$T_{\text{ref}} > 0 \;\land\; u_0 < u_1 \implies T(u_0) = T_{\text{ref}}\exp(u_0) < T_{\text{ref}}\exp(u_1) = T(u_1)$$

**How It Is Proved:** Unfolds `tempBoltzmann` and applies `mul_lt_mul_of_pos_left (hexp.strict_mono u0 u1 h) hTref`.

**Physical & Engineering Implications:** Confirms that temperature $T(u)$ is a strictly increasing bijection of the dimensionless Boltzmann logarithmic-entropy coordinate $u$.

### 3.25 `m25_tempBoltzmann_geom_sq` (Lines `13030–13043`)

```lean
theorem m25_tempBoltzmann_geom_sq {T_ref : F} {exp : F → F}
    (hexp : HomomorphicBoltzmannExpLaw exp) (u0 u1 : F) :
    tempBoltzmann T_ref exp u0 * tempBoltzmann T_ref exp u1 =
      sq (tempBoltzmann T_ref exp ((u0 + u1) / 2))
```

**Mathematical Statement:**
$$T(u_0)\,T(u_1) = \Bigl(T\!\left(\frac{u_0 + u_1}{2}\right)\Bigr)^2$$

**How It Is Proved:** Unfolds `tempBoltzmann` and `sq`, regroups `(T_ref * exp u0) * (T_ref * exp u1) = T_ref^2 * (exp u0 * exp u1)` via `mul_mul_mul_comm`, collapses `exp u0 * exp u1 = exp (u0 + u1) = (exp ((u0 + u1)/2))^2` via `hexp.exp_add` and `m25_half_add_half`, and regroups.

**Physical & Engineering Implications:** Square-root-free Geometric Mean! In an arbitrary `OrderedField F` (which need not be closed under $\sqrt{\cdot}$), evaluating $T(u)$ at the entropy midpoint $\bar{u} = (u_0 + u_1)/2$ gives the **exact geometric mean** $\sqrt{T(u_0)T(u_1)}$ inside $F$!

### 3.26 `m25_am_sq_sub_gm_sq` (Lines `13045–13094`)

```lean
theorem m25_am_sq_sub_gm_sq (T0 T1 : F) :
    sq ((T0 + T1) / 2) - T0 * T1 = sq ((T1 - T0) / 2)
```

**Mathematical Statement:**
$$\left(\frac{T_0 + T_1}{2}\right)^2 - T_0 T_1 = \left(\frac{T_1 - T_0}{2}\right)^2$$

**How It Is Proved:** Clears the factor `/ 4` via `eq_of_mul_right_cancel four_ne_zero`, expands `(T0 + T1)^2 - 4*T0*T1` and `(T1 - T0)^2` in ring arithmetic, and equates both sides identically.

**Physical & Engineering Implications:** Exact quadratic gap between squared arithmetic mean $A^2$ and squared geometric mean $G^2 = T_0 T_1$.

### 3.27 `emergent_boltzmann_third_law_positivity` (Lines `13105–13177`)

```lean
theorem emergent_boltzmann_third_law_positivity [DecidableEq F]
    {T_ref : F} {exp : F → F} (hexp : HomomorphicBoltzmannExpLaw exp) (hTref : (0 : F) < T_ref)
    (u u0 u1 : F) :
    (0 : F) < tempBoltzmann T_ref exp u ∧
    (0 : F) < logMeanBoltzmann T_ref exp u0 u1 ∧
    logMeanBoltzmann T_ref exp u0 u1 = logMeanBoltzmann T_ref exp u1 u0 ∧
    tempBoltzmann T_ref exp u0 * tempBoltzmann T_ref exp u1 =
      sq (tempBoltzmann T_ref exp ((u0 + u1) / 2)) ∧
    tempBoltzmann T_ref exp ((u0 + u1) / 2) ≤
      (tempBoltzmann T_ref exp u0 + tempBoltzmann T_ref exp u1) / 2
```

**Mathematical Statement:**
$$T(u) > 0 \;\land\; T_{\ln}(u_0, u_1) > 0 \;\land\; T_{\ln}(u_0, u_1) = T_{\ln}(u_1, u_0) \;\land\; T(u_0)T(u_1) = T\!\left(\frac{u_0+u_1}{2}\right)^2 \;\land\; T\!\left(\frac{u_0+u_1}{2}\right) \le \frac{T(u_0)+T(u_1)}{2}$$

**How It Is Proved:** 1. `0 < T(w)` follows from `T_ref > 0` and `emergent_exp_pos_from_homomorphism`. 2. Time-reversal symmetry `T_ln(u0, u1) = T_ln(u1, u0)` follows by `Decidable (u1 = u0)` case split and `m25_sub_div_sub_swap`. 3. Strict positivity `0 < T_ln(u0, u1)` holds when `u1 = u0` (`T(u0) > 0`), and when `u1 ≠ u0` because `T(u1) - T(u0)` and `u1 - u0` always share the same strict sign (`m25_tempBoltzmann_strict_mono`). 4–5. `G^2 = T0*T1` is `m25_tempBoltzmann_geom_sq`, and `(A - G)*(A + G) = ((T1 - T0)/2)^2 ≥ 0` divided by `A + G > 0` yields `G ≤ A`.

**Physical & Engineering Implications:** Proves **Theorem 28.2c** (Unconditional Nernst–Planck Third-Law Absolute-Zero Barrier): parameterizing thermal nodes by logarithmic entropy $u = (S - S_{\text{ref}})/C_{\text{th}} \in (-\infty, +\infty)$ makes sub-zero temperatures $T \le 0$ **mathematically unreachable** for any finite entropy change or step size $\Delta t$, curing the sub-zero midpoint catastrophe!

### 3.28 `emergent_logMean_strict_sandwich` (Lines `13184–13268`)

```lean
theorem emergent_logMean_strict_sandwich [DecidableEq F]
    {T_ref : F} {exp : F → F} (hexp : ConvexBoltzmannExpLaw exp) (hTref : (0 : F) < T_ref)
    {u0 u1 : F} (h_lt : u0 < u1) :
    tempBoltzmann T_ref exp u0 < logMeanBoltzmann T_ref exp u0 u1 ∧
    logMeanBoltzmann T_ref exp u0 u1 < tempBoltzmann T_ref exp u1 ∧
    tempBoltzmann T_ref exp ((u0 + u1) / 2) <
      (tempBoltzmann T_ref exp u0 + tempBoltzmann T_ref exp u1) / 2
```

**Mathematical Statement:**
$$u_0 < u_1 \implies T(u_0) < T_{\ln}(u_0, u_1) < T(u_1) \;\land\; T\!\left(\frac{u_0 + u_1}{2}\right) < \frac{T(u_0) + T(u_1)}{2}$$

**How It Is Proved:** Unfolds `T_ln = (T(u1) - T(u0)) / (u1 - u0)` (`u1 - u0 > 0`). For `T(u0) < T_ln`, clears `u1 - u0` via `m25_lt_div_iff_of_pos` and multiplies the convex tangent inequality `1 + (u1 - u0) < exp (u1 - u0)` by `T(u0) > 0` (using `T(u0)*exp(u1 - u0) = T(u1)`). For `T_ln < T(u1)`, multiplies `1 + (u0 - u1) < exp (u0 - u1)` by `T(u1) > 0` (using `T(u1)*exp(u0 - u1) = T(u0)`). For strict `G < A`, uses `(A - G)*(A + G) = ((T(u1) - T(u0))/2)^2 > 0`.

**Physical & Engineering Implications:** Proves **Theorem 28.2d**: guarantees that the step effective temperature $T_{\ln}(u_0, u_1)$ always lies strictly inside the open endpoint interval $(T(u_0), T(u_1))$, ensuring physically bounded Fourier heat fluxes across every transition.

### 3.29 `emergent_logMean_minF_maxF_sandwich` (Lines `13273–13320`)

```lean
theorem emergent_logMean_minF_maxF_sandwich [DecidableEq F]
    [DecidableRel (fun a b : F => a < b)]
    {T_ref : F} {exp : F → F} (hexp : ConvexBoltzmannExpLaw exp) (hTref : (0 : F) < T_ref)
    {u0 u1 : F} (hne : u0 ≠ u1) :
    minF (tempBoltzmann T_ref exp u0) (tempBoltzmann T_ref exp u1) <
      logMeanBoltzmann T_ref exp u0 u1 ∧
    logMeanBoltzmann T_ref exp u0 u1 <
      maxF (tempBoltzmann T_ref exp u0) (tempBoltzmann T_ref exp u1)
```

**Mathematical Statement:**
$$u_0 \ne u_1 \implies \min\bigl(T(u_0), T(u_1)\bigr) < T_{\ln}(u_0, u_1) < \max\bigl(T(u_0), T(u_1)\bigr)$$

**How It Is Proved:** Splits `u0 ≠ u1` via `OrderedField.lt_trichotomy u0 u1` into `u0 < u1` and `u1 < u0`, invokes `emergent_logMean_strict_sandwich` in each branch, and uses time-reversal symmetry `T_ln(u0, u1) = T_ln(u1, u0)` to identify `minF` and `maxF`.

**Physical & Engineering Implications:** Proves **Theorem 28.2e**: orientation-independent strict endpoint sandwich valid identically for both heating ($u_0 < u_1$) and cooling ($u_1 < u_0$) transients.

### 3.30 `emergent_geometric_logarithmic_mean_inequality` (Lines `13327–13534`)

```lean
theorem emergent_geometric_logarithmic_mean_inequality [DecidableEq F]
    {T_ref : F} {exp : F → F} (hexp : HomomorphicBoltzmannExpLaw exp) (hTref : (0 : F) < T_ref)
    (h_quad : ∀ x : F, (0 : F) < x → 1 + x + sq x / 2 < exp x)
    {u0 u1 : F} (hne : u0 ≠ u1) :
    tempBoltzmann T_ref exp ((u0 + u1) / 2) < logMeanBoltzmann T_ref exp u0 u1 ∧
    tempBoltzmann T_ref exp u0 * tempBoltzmann T_ref exp u1 <
      sq (logMeanBoltzmann T_ref exp u0 u1)
```

**Mathematical Statement:**
$$u_0 \ne u_1 \implies T\!\left(\frac{u_0 + u_1}{2}\right) < T_{\ln}(u_0, u_1) \;\land\; T(u_0)\,T(u_1) < \bigl(T_{\ln}(u_0, u_1)\bigr)^2$$

**How It Is Proved:** For `a < b`, sets half-step `d := (b - a)/2 > 0` and `G := T((a + b)/2) > 0`, rewriting `T_ln(a, b) = G * (exp d - exp (-d)) / (2 * d)`. From the quadratic lower bound `P := 1 + d + d^2/2 < exp d` and `exp d * exp (-d) = 1`, deduces `exp (-d) < P⁻¹`, hence `P - P⁻¹ < exp d - exp (-d)`. Proves the exact quartic polynomial identity `(2*P)^2 = (2 + 2*d + d^2)^2 = 4 + 4*d*(2*P) + d^4 > 4 + 4*d*(2*P)`, which divides down to `2*d < P - P⁻¹ < exp d - exp (-d)`, yielding `G < T_ln`! Squaring both positive quantities gives `T(u0)*T(u1) = G^2 < T_ln^2`.

**Physical & Engineering Implications:** Proves **Theorem 28.2f**: establishes the classical Carlson–Ostrowski strict Geometric-Logarithmic Mean inequality $G < L$ purely algebraically over any `OrderedField F` (zero power series, limits, or integrals!).

### 3.31 `emergent_full_geom_log_arith_mean_hierarchy` (Lines `13540–13627`)

```lean
theorem emergent_full_geom_log_arith_mean_hierarchy [DecidableEq F]
    {T_ref : F} {exp : F → F} (hexp : HomomorphicBoltzmannExpLaw exp) (hTref : (0 : F) < T_ref)
    (h_quad : ∀ x : F, (0 : F) < x → 1 + x + sq x / 2 < exp x)
    (h_pade : ∀ d : F, (0 : F) < d → (1 - d) * exp (2 * d) < 1 + d)
    {u0 u1 : F} (hne : u0 ≠ u1) :
    tempBoltzmann T_ref exp ((u0 + u1) / 2) < logMeanBoltzmann T_ref exp u0 u1 ∧
    tempBoltzmann T_ref exp u0 * tempBoltzmann T_ref exp u1 <
      sq (logMeanBoltzmann T_ref exp u0 u1) ∧
    logMeanBoltzmann T_ref exp u0 u1 <
      (tempBoltzmann T_ref exp u0 + tempBoltzmann T_ref exp u1) / 2
```

**Mathematical Statement:**
$$u_0 \ne u_1 \implies \underbrace{T\!\left(\frac{u_0 + u_1}{2}\right)}_{G} < \underbrace{T_{\ln}(u_0, u_1)}_{L} < \underbrace{\frac{T(u_0) + T(u_1)}{2}}_{A}$$

**How It Is Proved:** Combines `emergent_geometric_logarithmic_mean_inequality` (`G < L` and `T0*T1 < L^2`) with `L < A`: for `a < b` and `d := (b - a)/2 > 0`, factors `T(b) = T(a) * exp (2*d)` so `L = T(a)*(exp(2*d) - 1)/(2*d)` and `A = T(a)*(1 + exp(2*d))/2`. Rearranging the Padé `[1/1]` upper bound `(1 - d) * exp (2*d) < 1 + d` yields `exp (2*d) - 1 < (1 + exp (2*d)) * d`, which multiplies by `T(a) / (2*d) > 0` to give `L < A`.

**Physical & Engineering Implications:** Proves **Theorem 28.2g**: completes the full strict thermodynamic mean hierarchy $0 < G < L < A$ over `OrderedField F`, explaining quantitatively why arithmetic-midpoint cooling ($A$) over-estimates heat extraction relative to the exact entropy-conserving logarithmic mean ($L$).

### 3.32 `boltzmann_dSDeviceStep_exact_state_diff` (Lines `13635–13665`)

```lean
theorem boltzmann_dSDeviceStep_exact_state_diff [DecidableEq F]
    {T_ref : F} {exp : F → F} (hexp : HomomorphicBoltzmannExpLaw exp) (hTref : (0 : F) < T_ref)
    (C_th u0 u1 : F) :
    dSDeviceStep C_th
      (tempBoltzmann T_ref exp u0)
      (tempBoltzmann T_ref exp u1)
      (logMeanBoltzmann T_ref exp u0 u1) = C_th * (u1 - u0)
```

**Mathematical Statement:**
$$\Delta S_{\text{device}}\bigl(C_{\text{th}}, T(u_0), T(u_1), T_{\ln}(u_0, u_1)\bigr) = \frac{C_{\text{th}}\bigl(T(u_1) - T(u_0)\bigr)}{T_{\ln}(u_0, u_1)} = C_{\text{th}}(u_1 - u_0)$$

**How It Is Proved:** Unfolds `dSDeviceStep` and `logMeanBoltzmann` and splits on `Decidable (u1 = u0)`. When `u1 = u0`, both sides evaluate to `0`. When `u1 ≠ u0`, `T_ln = (T(u1) - T(u0)) / (u1 - u0) > 0` (by `emergent_boltzmann_third_law_positivity`) and `u1 - u0 ≠ 0`; multiplying `C_th * (u1 - u0)` by `T_ln` cancels `(u1 - u0)` via `div_mul_cancel` to recover `C_th * (T(u1) - T(u0))` identically.

**Physical & Engineering Implications:** Proves **Theorem 28.3a**: pairing exponential Boltzmann coordinates $T(u) = T_{\text{ref}}\exp(u)$ with `logMeanBoltzmann` makes discrete calorimetric entropy $\Delta U_{\text{th}} / T_{\ln}$ an **exact path-independent state difference** $C_{\text{th}}(u_1 - u_0)$ with **zero quadrature error** for arbitrarily large temperature jumps!

### 3.33 `boltzmann_trajectory_entropy_state_function` (Lines `13671–13689`)

```lean
theorem boltzmann_trajectory_entropy_state_function [DecidableEq F]
    {T_ref : F} {exp : F → F} (hexp : HomomorphicBoltzmannExpLaw exp) (hTref : (0 : F) < T_ref)
    (C_th : F) (N : Nat) (u : Nat → F) :
    finSum N (fun k =>
      dSDeviceStep C_th
        (tempBoltzmann T_ref exp (u k.val))
        (tempBoltzmann T_ref exp (u (k.val + 1)))
        (logMeanBoltzmann T_ref exp (u k.val) (u (k.val + 1)))) =
      C_th * (u N - u 0)
```

**Mathematical Statement:**
$$\sum_{k=0}^{N-1} \Delta S_{\text{device}}\bigl(C_{\text{th}}, T(u_k), T(u_{k+1}), T_{\ln}(u_k, u_{k+1})\bigr) = C_{\text{th}}\bigl(u(N) - u(0)\bigr)$$

**How It Is Proved:** Rewrites every step summand to `C_th * (u(k + 1) - u(k))` using `boltzmann_dSDeviceStep_exact_state_diff`, pulls `C_th` outside `finSum` via `← mul_finSum`, and telescopes the sum via `m25_finSum_forward_telescope N u`.

**Physical & Engineering Implications:** Proves **Theorem 28.3b**: cumulative discrete device entropy over any $N$-step transient depends **only** on the initial and final states $(u(0), u(N))$, eliminating numerical artificial entropy drift over millions of simulation cycles.

### 3.34 `m25_step_clausius_decomp` (Lines `13691–13736`)

```lean
theorem m25_step_clausius_decomp
    {C_th T0 T1 T_ln T_amb dt G_th Q_diss : F}
    (h_evol : C_th * (T1 - T0) = Q_diss - qSinkStep dt G_th T_ln T_amb)
    (hTln : (0 : F) < T_ln) (hTamb : (0 : F) < T_amb) :
    dSDeviceStep C_th T0 T1 T_ln + qSinkStep dt G_th T_ln T_amb / T_amb =
      Q_diss / T_ln + (dt * G_th * sq (T_ln - T_amb)) / (T_ln * T_amb)
```

**Mathematical Statement:**
$$\frac{C_{\text{th}}(T_1 - T_0)}{T_{\ln}} + \frac{Q_{\text{sink}}}{T_{\text{amb}}} = \frac{Q_{\text{diss}}}{T_{\ln}} + \frac{\Delta t\,G_{\text{th}}(T_{\ln} - T_{\text{amb}})^2}{T_{\ln}\,T_{\text{amb}}}$$

**How It Is Proved:** Clears the strictly positive product denominator `T_ln * T_amb ≠ 0` via `eq_of_mul_right_cancel hProd_ne`, substitutes `C_th * (T1 - T0) = Q_diss - dt * G_th * (T_ln - T_amb)` from `h_evol`, and verifies in ring arithmetic that `(Q_diss - Q_s) * T_amb + Q_s * T_ln = Q_diss * T_amb + Q_s * (T_ln - T_amb)`.

**Physical & Engineering Implications:** Single-step local Clausius balance decomposing device + bath entropy change into internal Joule/device entropy plus quadratic Fourier boundary-layer entropy.

### 3.35 `emergent_clausius_1854_multi_reservoir_cycle` (Lines `13745–13857`)

```lean
theorem emergent_clausius_1854_multi_reservoir_cycle [DecidableEq F]
    {T_ref C_th : F} {exp : F → F} (hexp : HomomorphicBoltzmannExpLaw exp) (hTref : (0 : F) < T_ref)
    (N : Nat) (u : Nat → F) (h_cycle : u N = u 0)
    (dt G_th T_amb Q_diss Q_in_from_amb : Fin N → F)
    (hdt : ∀ k : Fin N, (0 : F) ≤ dt k)
    (hG : ∀ k : Fin N, (0 : F) ≤ G_th k)
    (hTamb : ∀ k : Fin N, (0 : F) < T_amb k)
    (hQ : ∀ k : Fin N, (0 : F) ≤ Q_diss k)
    (h_evol : ∀ k : Fin N,
      C_th * (tempBoltzmann T_ref exp (u (k.val + 1)) - tempBoltzmann T_ref exp (u k.val)) =
        Q_diss k -
          qSinkStep (dt k) (G_th k)
            (logMeanBoltzmann T_ref exp (u k.val) (u (k.val + 1))) (T_amb k))
    (hQ_in : ∀ k : Fin N,
      Q_in_from_amb k =
        -(qSinkStep (dt k) (G_th k)
            (logMeanBoltzmann T_ref exp (u k.val) (u (k.val + 1))) (T_amb k))) :
    let T_ln := fun k : Fin N => logMeanBoltzmann T_ref exp (u k.val) (u (k.val + 1))
    let sigma_gen := fun k : Fin N =>
      Q_diss k / T_ln k +
        (dt k * G_th k * sq (T_ln k - T_amb k)) / (T_ln k * T_amb k)
    finSum N (fun k =>
      dSDeviceStep C_th
        (tempBoltzmann T_ref exp (u k.val))
        (tempBoltzmann T_ref exp (u (k.val + 1)))
        (T_ln k)) = 0 ∧
    finSum N (fun k => Q_in_from_amb k / T_amb k) = -(finSum N sigma_gen) ∧
    finSum N (fun k => Q_in_from_amb k / T_amb k) ≤ 0 ∧
    (∀ k0 : Fin N,
      ((0 : F) < Q_diss k0 ∨ ((0 : F) < dt k0 ∧ (0 : F) < G_th k0 ∧ T_ln k0 ≠ T_amb k0)) →
      finSum N (fun k => Q_in_from_amb k / T_amb k) < 0)
```

**Mathematical Statement:**
$$u(N) = u(0) \implies \sum_{k=0}^{N-1} \Delta S_{\text{device},k} = 0 \;\land\; \sum_{k=0}^{N-1} \frac{Q_{\text{in},k}}{T_{\text{amb},k}} = -\sum_{k=0}^{N-1} \sigma_{\text{gen},k} \le 0 \quad (\text{strict } < 0 \text{ if any step } k_0 \text{ is irreversible})$$

**How It Is Proved:** Uses `emergent_boltzmann_third_law_positivity` to guarantee `0 < T_ln k` at every step without extra hypotheses! Applies `boltzmann_trajectory_entropy_state_function` with `h_cycle : u N = u 0` to prove `∑ dS_device = C_th * (u 0 - u 0) = 0`. Summing `m25_step_clausius_decomp` over `k < N` with `Q_in_from_amb k = - qSinkStep_k` yields `∑ (Q_in k / T_amb k) = - ∑ sigma_gen k`. Since each `sigma_gen k ≥ 0`, the cyclic Clausius sum is `≤ 0`, and strictly `< 0` via `finSum_pos_of_pos_at` whenever `Q_diss k0 > 0` or `T_ln k0 ≠ T_amb k0`.

**Physical & Engineering Implications:** Proves **Theorem 28.3c** (Rudolf Clausius's 1854 Multi-Reservoir Cyclic Inequality $\oint \delta Q / T_{\text{bath}} \le 0$): valid for arbitrary time-varying reservoir schedules $T_{\text{amb}}(k) > 0$ (Carnot, Stirling, Otto, or electro-caloric cycles), explicitly quantifying the cyclic deficit as minus the total generated universe entropy $-\sum_k \sigma_{\text{gen},k}$.

### 3.36 `emergent_clausius_1854_cyclic_state_function_theorem` (Lines `13866–13903`)

```lean
theorem emergent_clausius_1854_cyclic_state_function_theorem [DecidableEq F]
    {T_ref C_th T_amb : F} {exp : F → F}
    (hexp : HomomorphicBoltzmannExpLaw exp) (hTref : (0 : F) < T_ref) (hTamb : (0 : F) < T_amb)
    (N : Nat) (u : Nat → F) (h_cycle : u N = u 0)
    (dt G_th Q_diss Q_in_from_amb : Fin N → F)
    (hdt : ∀ k : Fin N, (0 : F) ≤ dt k)
    (hG : ∀ k : Fin N, (0 : F) ≤ G_th k)
    (hQ : ∀ k : Fin N, (0 : F) ≤ Q_diss k)
    (h_evol : ∀ k : Fin N,
      C_th * (tempBoltzmann T_ref exp (u (k.val + 1)) - tempBoltzmann T_ref exp (u k.val)) =
        Q_diss k -
          qSinkStep (dt k) (G_th k)
            (logMeanBoltzmann T_ref exp (u k.val) (u (k.val + 1))) T_amb)
    (hQ_in : ∀ k : Fin N,
      Q_in_from_amb k =
        -(qSinkStep (dt k) (G_th k)
            (logMeanBoltzmann T_ref exp (u k.val) (u (k.val + 1))) T_amb)) :
    (∀ u0 u1 : F,
      dSDeviceStep C_th
        (tempBoltzmann T_ref exp u0)
        (tempBoltzmann T_ref exp u1)
        (logMeanBoltzmann T_ref exp u0 u1) = C_th * (u1 - u0)) ∧
    finSum N (fun k =>
      dSDeviceStep C_th
        (tempBoltzmann T_ref exp (u k.val))
        (tempBoltzmann T_ref exp (u (k.val + 1)))
        (logMeanBoltzmann T_ref exp (u k.val) (u (k.val + 1)))) = 0 ∧
    finSum N (fun k => Q_in_from_amb k / T_amb) ≤ 0 ∧
    (∀ k0 : Fin N,
      ((0 : F) < Q_diss k0 ∨
        ((0 : F) < dt k0 ∧ (0 : F) < G_th k0 ∧
          logMeanBoltzmann T_ref exp (u k0.val) (u (k0.val + 1)) ≠ T_amb)) →
      finSum N (fun k => Q_in_from_amb k / T_amb) < 0)
```

**Mathematical Statement:**
$$u(N) = u(0) \implies \bigl(\forall u_0\,u_1,\; \Delta S_{\text{dev}} = C_{\text{th}}(u_1 - u_0)\bigr) \;\land\; \sum_{k=0}^{N-1} \Delta S_{\text{dev},k} = 0 \;\land\; \sum_{k=0}^{N-1} \frac{Q_{\text{in},k}}{T_{\text{amb}}} \le 0$$

**How It Is Proved:** Pairs `boltzmann_dSDeviceStep_exact_state_diff` with `emergent_clausius_1854_multi_reservoir_cycle` instantiated at the constant reservoir schedule `fun _ => T_amb`.

**Physical & Engineering Implications:** Proves **Theorem 28.3d**: in periodic steady-state operation against a single ambient heatsink $T_{\text{amb}}$, a device must reject net positive heat ($\sum_k Q_{\text{in},k} < 0$) whenever any electrical dissipation or finite-$\Delta T$ thermal ripple occurs—forbidding Kelvin–Planck perpetual motion of the second kind.

### 3.37 `m25_inv_potential_edge_entropy` (Lines `13907–13927`)

```lean
theorem m25_inv_potential_edge_entropy {Ts Td dt Ge : F}
    (hTs : Ts ≠ 0) (hTd : Td ≠ 0) :
    ((-(1 / Ts)) - (-(1 / Td))) * (dt * (Ge * (Ts - Td))) =
      (dt * Ge * sq (Ts - Td)) / (Ts * Td)
```

**Mathematical Statement:**
$$T_s \ne 0 \;\land\; T_d \ne 0 \implies \left(\left(-\frac{1}{T_s}\right) - \left(-\frac{1}{T_d}\right)\right)\cdot \Delta t\,G_e(T_s - T_d) = \frac{\Delta t\,G_e(T_s - T_d)^2}{T_s\,T_d}$$

**How It Is Proved:** Clears `Ts * Td ≠ 0` via `(eq_div_iff_mul_eq hProd).mpr` and proves `(Ts * Td) * (Td⁻¹ - Ts⁻¹) = Ts - Td` by distributing `Ts * Td` across `inv Td - inv Ts` and cancelling `Td * Td⁻¹ = 1` and `Ts * Ts⁻¹ = 1`.

**Physical & Engineering Implications:** Thermodynamic potential identity on graph edges: multiplying the coboundary of negative inverse temperature $d^0(-1/T)_e = 1/T_d - 1/T_s$ by Fourier heat flow $q_e = \Delta t\,G_e(T_s - T_d)$ yields the exact Prigogine edge entropy production $\Delta t\,G_e(T_s - T_d)^2 / (T_s T_d) \ge 0$!

### 3.38 `emergent_thermal_graph_fourier_clausius_second_law` (Lines `13942–14046`)

```lean
theorem emergent_thermal_graph_fourier_clausius_second_law
    {V_th E_th : Nat}
    (G_th : CircuitGraph V_th E_th)
    (T_ln Q_diss dU_th : Fin V_th → F)
    (G_edge q_edge : Fin E_th → F)
    (dt : F)
    (hT : ∀ v : Fin V_th, (0 : F) < T_ln v)
    (hG : ∀ e : Fin E_th, (0 : F) ≤ G_edge e)
    (hdt : (0 : F) ≤ dt)
    (hq : ∀ e : Fin E_th, q_edge e = dt * (G_edge e * coboundary G_th T_ln e))
    (hdU : ∀ v : Fin V_th, dU_th v = Q_diss v - divergence G_th q_edge v) :
    let edge_entropy := fun e : Fin E_th =>
      (dt * G_edge e * sq (coboundary G_th T_ln e)) /
        (T_ln (G_th.src e) * T_ln (G_th.dst e))
    finSum V_th dU_th = finSum V_th Q_diss ∧
    finSum V_th (fun v => dU_th v / T_ln v) =
      finSum V_th (fun v => Q_diss v / T_ln v) + finSum E_th edge_entropy ∧
    (0 : F) ≤ finSum E_th edge_entropy ∧
    ((∀ v : Fin V_th, (0 : F) ≤ Q_diss v) →
      (0 : F) ≤ finSum V_th (fun v => dU_th v / T_ln v)) ∧
    (∀ e0 : Fin E_th,
      (0 : F) < dt → (0 : F) < G_edge e0 →
      T_ln (G_th.src e0) ≠ T_ln (G_th.dst e0) →
      (0 : F) < finSum E_th edge_entropy ∧
      ((∀ v : Fin V_th, (0 : F) ≤ Q_diss v) →
        (0 : F) < finSum V_th (fun v => dU_th v / T_ln v)))
```

**Mathematical Statement:**
$$\sum_{v=0}^{V_{\text{th}}-1} dU_{\text{th}}(v) = \sum_{v=0}^{V_{\text{th}}-1} Q_{\text{diss}}(v) \;\land\; \sum_{v=0}^{V_{\text{th}}-1} \frac{dU_{\text{th}}(v)}{T_{\ln}(v)} = \sum_{v=0}^{V_{\text{th}}-1} \frac{Q_{\text{diss}}(v)}{T_{\ln}(v)} + \sum_{e=0}^{E_{\text{th}}-1} \frac{\Delta t\,G_e\,(d^0_{G_{\text{th}}} T_{\ln}(e))^2}{T_{\ln}(\text{src}_e)\,T_{\ln}(\text{dst}_e)} \ge 0$$

**How It Is Proved:** 1. **First Law**: Sums `dU_th v = Q_diss v - divergence G_th q_edge v` over `V_th` and invokes `finSum_divergence_zero G_th q_edge` so all inter-node heat fluxes cancel! 2. **Exact Graph Clausius Identity**: Defines the inverse-temperature 0-cochain `phi_inv v := -(1 / T_ln v)`, rewrites `-(divergence G_th q_edge v) / T_ln v = phi_inv v * divergence G_th q_edge v`, applies **`discrete_green_gauss G_th phi_inv q_edge`** to transform the vertex sum into `dot (coboundary G_th phi_inv) q_edge`, and rewrites each edge term via `m25_inv_potential_edge_entropy`! 3–4. Deduces non-negativity via `finSum_nonneg` and `sq_nonneg`, and strict positivity via `finSum_pos_of_pos_at` at any non-isothermal edge `e0`.

**Physical & Engineering Implications:** Proves **Theorem 28.4**: generalizes single-bath calorimetry to **arbitrary 3D IC / multi-die / battery-pack thermal resistance networks** $G_{\text{th}} : \mathrm{CircuitGraph}\,V_{\text{th}}\,E_{\text{th}}$! The same cochain adjointness (`discrete_green_gauss`) that proved Tellegen's theorem on electrical wires proves the multi-body Second Law of Thermodynamics on thermal graphs (and powers Stock Module 48's 16-domain thermal graph).

### 3.39 `emergent_isolated_boltzmann_graph_arrow_of_time` (Lines `14062–14190`)

```lean
theorem emergent_isolated_boltzmann_graph_arrow_of_time [DecidableEq F]
    {V_th E_th : Nat}
    (G_th : CircuitGraph V_th E_th)
    {T_ref : F} {exp : F → F} (hexp : HomomorphicBoltzmannExpLaw exp) (hTref : (0 : F) < T_ref)
    (C_th : Fin V_th → F)
    (N : Nat) (u : Nat → Fin V_th → F)
    (dt : Fin N → F)
    (G_edge q_edge : Fin N → Fin E_th → F)
    (hdt : ∀ k : Fin N, (0 : F) ≤ dt k)
    (hG : ∀ (k : Fin N) (e : Fin E_th), (0 : F) ≤ G_edge k e)
    (hq : ∀ (k : Fin N) (e : Fin E_th),
      q_edge k e =
        dt k * (G_edge k e *
          coboundary G_th
            (fun v => logMeanBoltzmann T_ref exp (u k.val v) (u (k.val + 1) v)) e))
    (h_evol : ∀ (k : Fin N) (v : Fin V_th),
      C_th v * (tempBoltzmann T_ref exp (u (k.val + 1) v) -
                tempBoltzmann T_ref exp (u k.val v)) =
        -(divergence G_th (q_edge k) v)) :
    let T_node := fun (m : Nat) (v : Fin V_th) => tempBoltzmann T_ref exp (u m v)
    let T_ln := fun (k : Fin N) (v : Fin V_th) =>
      logMeanBoltzmann T_ref exp (u k.val v) (u (k.val + 1) v)
    let S_graph := fun (m : Nat) => finSum V_th (fun v => C_th v * u m v)
    (∀ (m : Nat) (v : Fin V_th), (0 : F) < T_node m v) ∧
    (∀ (k : Fin N) (v : Fin V_th), (0 : F) < T_ln k v) ∧
    finSum V_th (fun v => C_th v * T_node N v) =
      finSum V_th (fun v => C_th v * T_node 0 v) ∧
    S_graph 0 ≤ S_graph N ∧
    (∀ (k0 : Fin N) (e0 : Fin E_th),
      (0 : F) < dt k0 → (0 : F) < G_edge k0 e0 →
      T_ln k0 (G_th.src e0) ≠ T_ln k0 (G_th.dst e0) →
      S_graph 0 < S_graph N ∧ u N ≠ u 0)
```

**Mathematical Statement:**
$$(\forall m\,v,\; T_m(v) > 0) \;\land\; \sum_{v} C_{\text{th}}(v)T_N(v) = \sum_{v} C_{\text{th}}(v)T_0(v) \;\land\; S_{\text{graph}}(0) \le S_{\text{graph}}(N) \;\land\; \bigl(\text{any active heat edge } (k_0, e_0) \implies S_{\text{graph}}(0) < S_{\text{graph}}(N) \;\land\; u(N) \ne u(0)\bigr)$$

**How It Is Proved:** Combines all pillars of Module 28 across an $N$-step trajectory on an isolated thermal graph (`Q_diss = 0`): 1. Automatic Third-Law positivity `0 < T_node m v` and `0 < T_ln k v` from `emergent_boltzmann_third_law_positivity`. 2. Exact $N$-step internal energy conservation by telescoping step First-Law invariance (`emergent_thermal_graph_fourier_clausius_second_law` conjunct 1) via `m25_finSum_forward_telescope`. 3. Exact zero-quadrature-error step entropy identity `S_graph(k + 1) - S_graph(k) = ∑_v dU_step(k, v) / T_ln(k, v) = step_fourier_entropy(k)` via `boltzmann_dSDeviceStep_exact_state_diff` and Theorem 28.4 conjunct 2, telescoping to `S_graph N - S_graph 0 = ∑_k step_fourier_entropy k ≥ 0`. 4. If any step `k0` and edge `e0` conducts heat across distinct `T_ln`, `S_graph 0 < S_graph N`; assuming `u N = u 0` implies `S_graph N = S_graph 0`, contradicting `lt_irrefl`!

**Physical & Engineering Implications:** Proves **Theorem 28.5** (No-Poincaré-Recurrence / Discrete Thermodynamic Arrow of Time): in an isolated multi-body thermal network evolving in Boltzmann logarithmic-entropy coordinates, total internal energy is conserved to zero error, every node stays strictly above $0\,\text{K}$ unconditionally, and a single instant of heat conduction across any temperature difference permanently forbids the system from ever returning to its initial state ($u(N) \ne u(0)$).