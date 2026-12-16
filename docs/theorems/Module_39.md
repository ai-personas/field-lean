# Module 39: Emergent Discrete Johnson-Nyquist Fluctuation-Dissipation Theorem, Exact Step-Size-Invariant Langevin Equipartition, & Two-Temperature Stochastic Radiative Second Law

## Visual Proof & Implication Series (Module 39)

### 1. Labeled Educational Infographic — Third-Law T > 0 Log-Mean Barrier, Kelvin Thermoelectric Demon & Zero-dt Johnson-Nyquist Noise (Modules 28, 29, 39)
![Module 39 Educational Infographic](../../graphics/infographic_05_third_law_kelvin_nyquist_m28_m29_m39.jpg)

### 2. Three-Panel Quantitative Step-by-Step Proof & Implication Storyboard
![Module 39 3-Panel Visual Proof Storyboard](../../graphics/proof_series_m39.png)

### 3. Physical Domain & Hardware Architecture Plate
![Module 39 Physical Architecture Plate](../../graphics/fig_11_nyquist_noise_kron_reduction.jpg)

> **Lean 4.15.0 Module Source**: [`lean/modules/Module_39_Emergent_Discrete_Johnson_Nyquist_Fluctuation_Di.lean`](../../lean/modules/Module_39_Emergent_Discrete_Johnson_Nyquist_Fluctuation_Di.lean) (2,050 lines, **68 machine-verified theorems**, `0 sorryAx`, `0 Classical.choice`)


- **Source File**: `axiomatic_circuits.lean` (Lines `24603–26652`, `section FluctuationDissipationAndEquipartitionModule`)
- **Axiomatic Purity**: 100% Stock Lean 4.15.0 (`OrderedField F`), zero Mathlib imports, zero `sorry`, zero `Classical.choice`, zero measure-theory/Itô-calculus axioms, zero $\Delta t \to 0$ truncation approximations.
- **Declarations Documented**: **79 total** (`1` structure, `10` definitions, `68` theorems — 100% coverage).

![Module 39 Hero — Zero-dt Johnson-Nyquist Thermal Agitation & RC Electrostatic Equipartition](../../graphics/m39_zero_dt_nyquist_equipartition_hero.jpg)

## Intuitive Visual Walkthrough

Standard derivations of the 1928 Johnson-Nyquist thermal noise formula ($\langle i_N^2 \rangle = 4 G k_B T \Delta f$, or discrete Langevin variance $2 G k_B T / \Delta t$) require Wiener processes, Itô stochastic differential equations, and taking the continuum limit $\Delta t \to 0$ — because explicit Euler-Maruyama or backward-Euler time-stepping distorts the steady-state variance by $\mathcal{O}(\Delta t)$ discretization artifacts! Module 39 eliminates both measure-theoretic machinery and time-step truncation error in one stroke:

1. **Measure-Free Constructive Finite Probability Ensembles & Lagrange Cauchy-Schwarz**: An `EnsembleSpace F Omega` is simply a finite weight vector $p : \mathrm{Fin}\,\Omega \to F$ with $p(s) \ge 0$ and $\sum_s p(s) = 1$. Expectation `ensExpect`, variance `ensVar`, and covariance `ensCov` satisfy full linearity, König-Huygens decomposition $\mathrm{Var}(X) = \mathbb{E}[X^2] - (\mathbb{E}[X])^2$, and the division-free, square-root-free **double-sum Lagrange identity** $\sum_{s,t} p(s)p(t)(X_s Y_t - X_t Y_s)^2 = 2(\mathbb{E}[X^2]\mathbb{E}[Y^2] - (\mathbb{E}[XY])^2)$ (`ensExpect_cauchy_schwarz`). Concrete 2-state (`Fin 2`) and 4-state (`Fin 4`) Rademacher coin-flip witnesses (`rademacher_coin_flip_ensemble_witness`, `independent_two_rademacher_ensemble_witness`) constructively realize independent zero-mean thermal noise channels over $\mathbb{Q}$ with zero Gaussian or transcendental postulates.
2. **Implicit-Midpoint RC/RL Langevin Fluctuation-Dissipation with Identically Zero `dt` Error**: Integrating a noisy shunt $RC$ circuit via the **symplectic Implicit-Midpoint (Crank-Nicolson / Stratonovich) branch law**
   $$C(v_1(s) - v_0(s)) = \Delta t\left(-G\,\frac{v_1(s) + v_0(s)}{2} + i_N(s)\right)$$
   yields an exact samplewise quadratic energy identity (`m39_midpoint_samplewise_energy_identity`) because $(2C + \Delta t\,G)^2 - (2C - \Delta t\,G)^2 = 4(2C)(\Delta t\,G)$ cancels the denominator mismatch identically! Taking ensemble expectation for uncorrelated noise ($\mathbb{E}[v_0 i_N] = 0$) proves `emergent_implicit_midpoint_fluctuation_dissipation_iff`: Maxwell-Boltzmann equipartition $\mathbb{E}[\tfrac{1}{2} C v^2] = \tfrac{1}{2} k_B T$ is stationary **for EVERY finite step size $\Delta t > 0$ (even $\Delta t \gg RC$!) if and only if**
   $$\mathbb{E}[i_N^2] = \frac{2 G k_B T}{\Delta t}.$$
   Moreover, starting from *any* non-equilibrium initial distribution, the equipartition discrepancy contracts geometrically at exact rate $0 \le \rho = \left(\frac{2C - \Delta t\,G}{2C + \Delta t\,G}\right)^2 < 1$ (`emergent_implicit_midpoint_equipartition_geometric_convergence`, `emergent_multi_step_equipartition_geometric_convergence`), and electromagnetic duality gives the exact series $RL$ magnetic voltage-noise theorem $\mathbb{E}[v_N^2] = 2 R k_B T / \Delta t$ (`emergent_inductor_johnson_nyquist_voltage_equipartition`).
3. **Coupled Damped `RLC` Joint Electro-Magnetic Equipartition Invariance**: When a capacitor $(C, G)$ and inductor $(L, R)$ with *arbitrary unequal damping rates* ($G/C \neq R/L$) are coupled together under Implicit-Midpoint KCL and KVL, solving the $2\times 2$ Cramér system (`m39_rlc_cramer_solve`, determinant $\Delta = (2C + \Delta t\,G)(2L + \Delta t\,R) + \Delta t^2 > 0$) and applying four remarkable polynomial cancellations (`m39_rlc_poly_identities`) proves `emergent_coupled_rlc_joint_equipartition_invariance`: all three joint Maxwell-Boltzmann invariants
   $$\mathbb{E}\!\left[\tfrac{1}{2} C v_1^2\right] = \tfrac{1}{2} k_B T, \qquad \mathbb{E}\!\left[\tfrac{1}{2} L i_1^2\right] = \tfrac{1}{2} k_B T, \qquad \mathbb{E}[v_1 i_1] = 0$$
   are preserved **with identically zero $\Delta t$ discretization error**!
4. **Two-Temperature Nyquist Heat-Flow Second Law, Universal Matched Bound, & Clausius Entropy**: Connecting two noisy resistors $(G_1, T_1)$ and $(G_2, T_2)$ in parallel proves that net electrical noise power flowing from resistor 1 to resistor 2 obeys Fourier's law $P_{1\to 2} = \frac{2 G_1 G_2}{(G_1 + G_2)^2 \Delta t}(k_B T_1 - k_B T_2)$ (`emergent_nyquist_two_temperature_heat_flow_second_law`). At uniform temperature $T_1 = T_2$, $P_{1\to 2} = 0$ identically — **forbidding isothermal thermal-noise self-rectification (Brillouin's diode paradox / Maxwell's demon)**. For $T_1 \ge T_2$, power transfer is bounded universally by $P_{1\to 2} \le \frac{k_B(T_1 - T_2)}{2\Delta t}$ with conductance-independent equality at impedance match $G_1 = G_2$ (`emergent_nyquist_universal_matched_power_bound`), and stochastic Clausius entropy production $\dot{S} = P_{1\to 2}/(k_B T_2) - P_{1\to 2}/(k_B T_1) = \frac{2 G_1 G_2}{(G_1+G_2)^2 \Delta t}\frac{(k_B T_1 - k_B T_2)^2}{k_B^2 T_1 T_2} \ge 0$ is strictly positive iff $T_1 \neq T_2$ (`emergent_two_temperature_stochastic_clausius_entropy_production`).

```mermaid
flowchart TD
    A["Constructive Finite EnsembleSpace (p >= 0, Sum p = 1) & Rademacher Fin 2 / Fin 4 Witnesses"] --> B["Linearity, Konig-Huygens Variance & Double-Sum Lagrange Cauchy-Schwarz"]
    B --> C["Implicit-Midpoint RC / RL Langevin Step: C(v1 - v0) = dt * (-G(v1+v0)/2 + i_N)"]
    C --> D["Exact Identity (2C + dt*G)^2 - (2C - dt*G)^2 = 4*(2C)*(dt*G) => ZERO dt Truncation Error!"]
    D --> E["Johnson-Nyquist FDT Equivalence: E(C v^2 / 2) = kB_T / 2 <=> E(i_N^2) = 2*G*kB_T / dt"]
    D --> F["Geometric Equipartition Contraction: rho^K with 0 <= ((2C - dt*G)/(2C + dt*G))^2 < 1"]
    B --> G["2x2 Cramer Coupled Damped RLC Resonator (Arbitrary G/C != R/L, Arbitrary dt > 0)"]
    G --> H["Exact Joint Equipartition Preservation: E(C v1^2 / 2) = kB_T/2, E(L i1^2 / 2) = kB_T/2, E(v1 * i1) = 0"]
    B --> I["Two Parallel Noisy Resistors (G1, T1) & (G2, T2)"]
    I --> J["Zero Isothermal Self-Rectification (T1 = T2 => P_1_to_2 = 0) & Nyquist Matched Bound (kB_T1 - kB_T2)/(2*dt)"]
    J --> K["Stochastic Clausius Entropy Production: P/kB_T2 - P/kB_T1 >= 0 (Strict > 0 <=> T1 != T2)"]
```

## Structures & Definitions


### 1. `EnsembleSpace` (`structure`, Lines `24611–24614`)

```lean
structure EnsembleSpace (F : Type u) [OrderedField F] (Omega : Nat) where
  p       : Fin Omega → F
  nonneg  : ∀ s : Fin Omega, (0 : F) ≤ p s
  sum_one : finSum Omega p = 1
```

**Mathematical Formulation**:
$$\mathrm{EnsembleSpace}(F, \Omega) := \left\{\, p : \mathrm{Fin}\,\Omega \to F \;\middle|\; (\forall s,\; 0 \le p(s)) \;\land\; \sum_{s < \Omega} p(s) = 1 \,\right\}$$

**Physical & Circuit Role**: Measure-free constructive finite probability space over an arbitrary `OrderedField F`, requiring zero $\sigma$-algebra or real-analysis axioms.

### 2. `ensExpect` (`def`, Lines `24618–24619`)

```lean
def ensExpect {Omega : Nat} (p : Fin Omega → F) (X : Fin Omega → F) : F :=
  finSum Omega (fun s => p s * X s)
```

**Mathematical Formulation**:
$$\mathbb{E}_p[X] := \sum_{s=0}^{\Omega-1} p(s)\,X(s)$$

**Physical & Circuit Role**: Finite-ensemble expectation operator evaluating the probability-weighted mean of any random circuit variable $X : \mathrm{Fin}\,\Omega \to F$.

### 3. `ensVar` (`def`, Lines `24623–24624`)

```lean
def ensVar {Omega : Nat} (p : Fin Omega → F) (X : Fin Omega → F) : F :=
  ensExpect p (fun s => sq (X s - ensExpect p X))
```

**Mathematical Formulation**:
$$\mathrm{Var}_p(X) := \mathbb{E}_p\!\left[\big(X - \mathbb{E}_p[X]\big)^2\right]$$

**Physical & Circuit Role**: Finite-ensemble variance operator measuring mean-square thermal fluctuation amplitude around the ensemble mean.

### 4. `ensCov` (`def`, Lines `24628–24629`)

```lean
def ensCov {Omega : Nat} (p : Fin Omega → F) (X Y : Fin Omega → F) : F :=
  ensExpect p (fun s => (X s - ensExpect p X) * (Y s - ensExpect p Y))
```

**Mathematical Formulation**:
$$\mathrm{Cov}_p(X, Y) := \mathbb{E}_p\!\left[\big(X - \mathbb{E}_p[X]\big)\big(Y - \mathbb{E}_p[Y]\big)\right]$$

**Physical & Circuit Role**: Finite-ensemble covariance operator measuring cross-correlation between distinct voltage, current, or noise channels.

### 5. `rademacherProb` (`def`, Lines `24632–24633`)

```lean
def rademacherProb : Fin 2 → F :=
  fun _ => (1 : F) / 2
```

**Mathematical Formulation**:
$$p_{\text{Rad}} : \mathrm{Fin}\,2 \to F, \qquad p_{\text{Rad}}(0) = \tfrac{1}{2},\;\; p_{\text{Rad}}(1) = \tfrac{1}{2}$$

**Physical & Circuit Role**: Uniform two-state coin-flip probability distribution over `Fin 2`.

### 6. `rademacherNoise` (`def`, Lines `24636–24637`)

```lean
def rademacherNoise (sigma : F) (s : Fin 2) : F :=
  if s.val = 0 then sigma else -sigma
```

**Mathematical Formulation**:
$$\xi_\sigma(s) = \begin{cases} +\sigma & (s = 0) \\ -\sigma & (s = 1) \end{cases}$$

**Physical & Circuit Role**: Two-point symmetric Rademacher thermal fluctuation source with zero mean and exact variance $\sigma^2$ in any `OrderedField F`.

### 7. `rademacherPairProb` (`def`, Lines `24640–24641`)

```lean
def rademacherPairProb : Fin 4 → F :=
  fun _ => (1 : F) / 4
```

**Mathematical Formulation**:
$$p_{\text{Pair}} : \mathrm{Fin}\,4 \to F, \qquad p_{\text{Pair}}(s) = \tfrac{1}{4}\;\;\forall s \in \{0,1,2,3\}$$

**Physical & Circuit Role**: Uniform four-state product probability distribution over `Fin 4` supporting two independent binary noise channels.

### 8. `rademacherPairNoise1` (`def`, Lines `24644–24645`)

```lean
def rademacherPairNoise1 (sigma1 : F) (s : Fin 4) : F :=
  if s.val = 0 then sigma1 else if s.val = 1 then sigma1 else -sigma1
```

**Mathematical Formulation**:
$$\xi_1(\sigma_1) = (+\sigma_1,\; +\sigma_1,\; -\sigma_1,\; -\sigma_1) \quad \text{on } \mathrm{Fin}\,4$$

**Physical & Circuit Role**: First independent Rademacher thermal noise source on the 4-state product space (e.g., shunt capacitor conductance noise $i_N$ or resistor-1 noise $i_{N1}$).

### 9. `rademacherPairNoise2` (`def`, Lines `24648–24649`)

```lean
def rademacherPairNoise2 (sigma2 : F) (s : Fin 4) : F :=
  if s.val = 0 then sigma2 else if s.val = 2 then sigma2 else -sigma2
```

**Mathematical Formulation**:
$$\xi_2(\sigma_2) = (+\sigma_2,\; -\sigma_2,\; +\sigma_2,\; -\sigma_2) \quad \text{on } \mathrm{Fin}\,4$$

**Physical & Circuit Role**: Second independent Rademacher thermal noise source orthogonal to `rademacherPairNoise1` (e.g., series inductor resistance noise $v_N$ or resistor-2 noise $i_{N2}$).

### 10. `m39_powF` (`def`, Lines `24652–24654`)

```lean
def m39_powF (a : F) : Nat → F
  | 0 => 1
  | k + 1 => m39_powF a k * a
```

**Mathematical Formulation**:
$$\mathrm{pow}_F(a, 0) = 1, \qquad \mathrm{pow}_F(a, k+1) = \mathrm{pow}_F(a, k) \cdot a = a^{k+1}$$

**Physical & Circuit Role**: Constructive natural-number exponentiation $a^K$ in `OrderedField F` tracking $K$-step geometric contraction $\rho^K$ of non-equilibrium thermal energy.

### 11. `rademacherEnsemble` (`def`, Lines `25046–25051`)

```lean
def rademacherEnsemble : EnsembleSpace F 2 where
  p := rademacherProb
  nonneg := fun _ => le_of_lt (div_pos OrderedField.zero_lt_one two_pos)
  sum_one := by
    rw [m39_finSum_two]
    exact m39_half_add_half
```

**Mathematical Formulation**:
$$\mathrm{rademacherEnsemble} : \mathrm{EnsembleSpace}(F, 2), \qquad p = (\tfrac{1}{2}, \tfrac{1}{2})$$

**Physical & Circuit Role**: Concrete inhabited `EnsembleSpace F 2` instance bundled from `rademacherProb`, certifying non-vacuity of `EnsembleSpace` over every `OrderedField F`.

## Complete Theorem Reference (100% Coverage — All 68 Theorems)

### Theorem 39.1: `m39_two_mul` (Lines `24658–24660`)

**Lean 4.15.0 Signature**:
```lean
theorem m39_two_mul (a : F) : 2 * a = a + a
```

**Mathematical Statement**:
$$2 \cdot a = a + a$$

**How It Is Proved**: Unfolds `2` as `1 + 1` and rewrites with `add_mul` and `one_mul`.

**Physical & Engineering Implications**: Elementary doubling identity used throughout quadratic energy and variance expansions.

### Theorem 39.2: `m39_mul_two` (Lines `24662–24663`)

**Lean 4.15.0 Signature**:
```lean
theorem m39_mul_two (a : F) : a * 2 = a + a
```

**Mathematical Statement**:
$$a \cdot 2 = a + a$$

**How It Is Proved**: Commutes `a * 2` to `2 * a` via `mul_comm` and applies `m39_two_mul`.

**Physical & Engineering Implications**: Clears factors of `1 / 2` in capacitive ($\tfrac{1}{2}Cv^2$) and inductive ($\tfrac{1}{2}Li^2$) stored energies.

### Theorem 39.3: `m39_four_eq_two_mul_two` (Lines `24665–24668`)

**Lean 4.15.0 Signature**:
```lean
theorem m39_four_eq_two_mul_two : (4 : F) = 2 * 2
```

**Mathematical Statement**:
$$(4 : F) = 2 \cdot 2$$

**How It Is Proved**: Unfolds `4` as `(1 + 1) + (1 + 1)` and `(1 + 1) * 2` via `add_mul` and `one_mul`, closing by `rfl`.

**Physical & Engineering Implications**: Connects Nyquist's factor of $4$ ($4 G_1 G_2 / (G_1 + G_2)^2$) to squared midpoint factors $(2 \Delta t)^2 = 4 \Delta t^2$.

### Theorem 39.4: `m39_div_self` (Lines `24670–24671`)

**Lean 4.15.0 Signature**:
```lean
theorem m39_div_self {a : F} (ha : a ≠ 0) : a / a = 1
```

**Mathematical Statement**:
$$a \neq 0 \implies \frac{a}{a} = 1$$

**How It Is Proved**: Rewrites `a / a` via `div_eq_mul_inv` and cancels with `mul_inv_cancel ha`.

**Physical & Engineering Implications**: Normalizes probability sums ($2/2 = 1$, $4/4 = 1$) and matched-load transmission ($4 G_2^2 / (2 G_2)^2 = 1$).

### Theorem 39.5: `m39_zero_div` (Lines `24673–24674`)

**Lean 4.15.0 Signature**:
```lean
theorem m39_zero_div (a : F) : (0 : F) / a = 0
```

**Mathematical Statement**:
$$\frac{0}{a} = 0$$

**How It Is Proved**: Rewrites `0 / a = 0 * inv a` via `div_eq_mul_inv` and simplifies with `zero_mul`.

**Physical & Engineering Implications**: Evaluates zero-temperature-difference entropy production $(0)^2 / (k_B T_1 k_B T_2) = 0$.

### Theorem 39.6: `m39_add_div` (Lines `24676–24677`)

**Lean 4.15.0 Signature**:
```lean
theorem m39_add_div (a b c : F) : (a + b) / c = a / c + b / c
```

**Mathematical Statement**:
$$\frac{a + b}{c} = \frac{a}{c} + \frac{b}{c}$$

**How It Is Proved**: Rewrites all three quotients via `div_eq_mul_inv` and applies `add_mul`.

**Physical & Engineering Implications**: Sums fractional Rademacher probabilities $1/2 + 1/2$ and $1/4 + 1/4 + 1/4 + 1/4$.

### Theorem 39.7: `m39_sub_div` (Lines `24679–24680`)

**Lean 4.15.0 Signature**:
```lean
theorem m39_sub_div (a b c : F) : (a - b) / c = a / c - b / c
```

**Mathematical Statement**:
$$\frac{a - b}{c} = \frac{a}{c} - \frac{b}{c}$$

**How It Is Proved**: Rewrites all three quotients via `div_eq_mul_inv` and applies `sub_mul`.

**Physical & Engineering Implications**: Combines $1 - \rho = ((2C + \Delta t G)^2 - (2C - \Delta t G)^2)/(2C + \Delta t G)^2$ over a single denominator.

### Theorem 39.8: `m39_neg_div` (Lines `24682–24683`)

**Lean 4.15.0 Signature**:
```lean
theorem m39_neg_div (a b : F) : (-a) / b = -(a / b)
```

**Mathematical Statement**:
$$\frac{-a}{b} = -\left(\frac{a}{b}\right)$$

**How It Is Proved**: Rewrites via `div_eq_mul_inv` and pulls negation out with `neg_mul`.

**Physical & Engineering Implications**: Handles signed thermal drift and heat-flux reversal between hot and cold resistors.

### Theorem 39.9: `m39_mul_div_assoc` (Lines `24685–24686`)

**Lean 4.15.0 Signature**:
```lean
theorem m39_mul_div_assoc (a b c : F) : a * (b / c) = (a * b) / c
```

**Mathematical Statement**:
$$a \cdot \left(\frac{b}{c}\right) = \frac{a \cdot b}{c}$$

**How It Is Proved**: Rewrites both sides with `div_eq_mul_inv` and reassociates via `mul_assoc`.

**Physical & Engineering Implications**: Combines conductance prefactors with Johnson-Nyquist noise variances $G_2 \cdot (2 G_1 k_B T_1 / \Delta t)$.

### Theorem 39.10: `m39_inv_mul` (Lines `24688–24695`)

**Lean 4.15.0 Signature**:
```lean
theorem m39_inv_mul {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    inv (a * b) = inv a * inv b
```

**Mathematical Statement**:
$$a \neq 0 \;\land\; b \neq 0 \implies (a \cdot b)^{-1} = a^{-1} \cdot b^{-1}$$

**How It Is Proved**: Cancels `a * b ≠ 0` on the right via `eq_of_mul_right_cancel (mul_ne_zero ha hb)` after pairing `inv a * a = 1` and `inv b * b = 1` via `mul_mul_mul_comm`.

**Physical & Engineering Implications**: Splits composite denominators $((G_1 + G_2)^2 \Delta t)^{-1}$ into $(G_1 + G_2)^{-2} \cdot \Delta t^{-1}$.

### Theorem 39.11: `m39_div_mul_div` (Lines `24697–24700`)

**Lean 4.15.0 Signature**:
```lean
theorem m39_div_mul_div {a b c d : F} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d)
```

**Mathematical Statement**:
$$b \neq 0 \;\land\; d \neq 0 \implies \left(\frac{a}{b}\right)\left(\frac{c}{d}\right) = \frac{a \cdot c}{b \cdot d}$$

**How It Is Proved**: Expands divisions via `div_eq_mul_inv`, applies `m39_inv_mul hb hd`, and permutes factors with `mul_mul_mul_comm`.

**Physical & Engineering Implications**: Factors Nyquist heat transfer into the dimensionless impedance-matching transmission coefficient $\frac{4 G_1 G_2}{(G_1 + G_2)^2}$ times the quantum-channel thermal power $\frac{k_B(T_1 - T_2)}{2\Delta t}$.

### Theorem 39.12: `m39_sq_div` (Lines `24702–24704`)

**Lean 4.15.0 Signature**:
```lean
theorem m39_sq_div {a b : F} (hb : b ≠ 0) : sq (a / b) = sq a / sq b
```

**Mathematical Statement**:
$$b \neq 0 \implies \left(\frac{a}{b}\right)^2 = \frac{a^2}{b^2}$$

**How It Is Proved**: Unfolds `sq` and delegates directly to `m39_div_mul_div hb hb`.

**Physical & Engineering Implications**: Expands the squared Cayley contraction factor $((2C - \Delta t G)/(2C + \Delta t G))^2$.

### Theorem 39.13: `m39_sq_neg` (Lines `24706–24708`)

**Lean 4.15.0 Signature**:
```lean
theorem m39_sq_neg (a : F) : sq (-a) = sq a
```

**Mathematical Statement**:
$$(-a)^2 = a^2$$

**How It Is Proved**: Unfolds `sq` and applies `neg_mul_neg a a`.

**Physical & Engineering Implications**: Ensures $(-\sigma)^2 = \sigma^2$ across antipodal Rademacher noise realizations.

### Theorem 39.14: `m39_sq_mul` (Lines `24710–24712`)

**Lean 4.15.0 Signature**:
```lean
theorem m39_sq_mul (a b : F) : sq (a * b) = sq a * sq b
```

**Mathematical Statement**:
$$(a \cdot b)^2 = a^2 \cdot b^2$$

**How It Is Proved**: Unfolds `sq` and permutes inner factors via `mul_mul_mul_comm a b a b`.

**Physical & Engineering Implications**: Factors determinants $\Delta^2 v_1^2 = (\Delta v_1)^2$ in the $2\times 2$ Cramér coupled $RLC$ equipartition proof.

### Theorem 39.15: `m39_sq_zero` (Lines `24714–24716`)

**Lean 4.15.0 Signature**:
```lean
theorem m39_sq_zero : sq (0 : F) = 0
```

**Mathematical Statement**:
$$0^2 = 0$$

**How It Is Proved**: Unfolds `sq` and applies `mul_zero 0`.

**Physical & Engineering Implications**: Zeroes out squared mean $(\mathbb{E}[\xi])^2 = 0^2 = 0$ for centered thermal fluctuations.

### Theorem 39.16: `m39_eq_of_mul_left_cancel` (Lines `24718–24721`)

**Lean 4.15.0 Signature**:
```lean
theorem m39_eq_of_mul_left_cancel {a b k : F} (hk : k ≠ 0) (h : k * a = k * b) : a = b
```

**Mathematical Statement**:
$$k \neq 0 \;\land\; k \cdot a = k \cdot b \implies a = b$$

**How It Is Proved**: Commutes `k` to the right on both sides and applies `eq_of_mul_right_cancel hk`.

**Physical & Engineering Implications**: Divides out non-zero squared Cramér determinants $L \Delta^2$ and $C \Delta^2$ to recover $\mathbb{E}[\tfrac{1}{2}Cv_1^2] = \tfrac{1}{2}k_B T$.

### Theorem 39.17: `m39_mul_eq_zero_iff_right` (Lines `24723–24729`)

**Lean 4.15.0 Signature**:
```lean
theorem m39_mul_eq_zero_iff_right {k x : F} (hk : k ≠ 0) : k * x = 0 ↔ x = 0
```

**Mathematical Statement**:
$$k \neq 0 \implies (k \cdot x = 0 \iff x = 0)$$

**How It Is Proved**: Forward direction cancels `k` via `m39_eq_of_mul_left_cancel hk` against `k * 0 = 0`; reverse direction substitutes `x = 0` and `mul_zero`.

**Physical & Engineering Implications**: Strips positive prefactors $\frac{2 C \Delta t}{(2C + \Delta t G)^2} > 0$ and $\frac{2 G_1 G_2}{(G_1 + G_2)^2 \Delta t} > 0$ in the exact iff Fluctuation-Dissipation and detailed-balance theorems.

### Theorem 39.18: `m39_div_nonneg` (Lines `24731–24733`)

**Lean 4.15.0 Signature**:
```lean
theorem m39_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) : (0 : F) ≤ a / b
```

**Mathematical Statement**:
$$0 \le a \;\land\; 0 < b \implies 0 \le \frac{a}{b}$$

**How It Is Proved**: Rewrites `a / b = a * inv b` and applies `mul_nonneg` with `le_of_lt (inv_pos hb)`.

**Physical & Engineering Implications**: Certifies non-negativity of impedance-mismatch power deficits and stochastic Clausius entropy production.

### Theorem 39.19: `m39_nonneg_of_mul_pos_left` (Lines `24735–24739`)

**Lean 4.15.0 Signature**:
```lean
theorem m39_nonneg_of_mul_pos_left {k x : F} (hk : (0 : F) < k) (h : (0 : F) ≤ k * x) :
    (0 : F) ≤ x
```

**Mathematical Statement**:
$$0 < k \;\land\; 0 \le k \cdot x \implies 0 \le x$$

**How It Is Proved**: Multiplies `0 ≤ k * x` on the left by `inv k > 0` via `mul_nonneg` and cancels `inv k * k = 1` via `inv_mul_cancel`.

**Physical & Engineering Implications**: Halves the non-negative double-sum Lagrange identity $0 \le 2(\mathbb{E}[X^2]\mathbb{E}[Y^2] - (\mathbb{E}[XY])^2)$ to obtain Cauchy-Schwarz without dividing.

### Theorem 39.20: `m39_sq_add` (Lines `24741–24749`)

**Lean 4.15.0 Signature**:
```lean
theorem m39_sq_add (a b : F) : sq (a + b) = (sq a + 2 * (a * b)) + sq b
```

**Mathematical Statement**:
$$(a + b)^2 = (a^2 + 2(ab)) + b^2$$

**How It Is Proved**: Unfolds `sq`, expands via `mul_add` and `add_mul`, commutes `b * a = a * b`, and folds `a*b + a*b = 2*(a*b)` via `← m39_two_mul`.

**Physical & Engineering Implications**: Expands squared linear combinations of state and noise variables in Implicit-Midpoint steps.

### Theorem 39.21: `m39_sq_sub` (Lines `24751–24756`)

**Lean 4.15.0 Signature**:
```lean
theorem m39_sq_sub (a b : F) : sq (a - b) = (sq a - 2 * (a * b)) + sq b
```

**Mathematical Statement**:
$$(a - b)^2 = (a^2 - 2(ab)) + b^2$$

**How It Is Proved**: Rewrites `a - b = a + (-b)`, applies `m39_sq_add a (-b)`, and simplifies with `mul_neg` and `m39_sq_neg`.

**Physical & Engineering Implications**: Expands centered variance $(X(s) - \mu)^2$ and Lagrange pairwise differences $(U_s V_t - U_t V_s)^2$.

### Theorem 39.22: `m39_sq_add_sub_sq_sub` (Lines `24758–24776`)

**Lean 4.15.0 Signature**:
```lean
theorem m39_sq_add_sub_sq_sub (a b : F) : sq (a + b) - sq (a - b) = 4 * (a * b)
```

**Mathematical Statement**:
$$(a + b)^2 - (a - b)^2 = 4(ab)$$

**How It Is Proved**: Expands `(a + b)^2` via `m39_sq_add` and `(a - b)^2` via `m39_sq_sub`, cancels `sq a` and `sq b`, and combines `2*(a*b) + 2*(a*b) = 4*(a*b)` using `m39_four_eq_two_mul_two`.

**Physical & Engineering Implications**: **The Algebraic Engine of Symplectic Zero-`dt`-Error Langevin Integration**: Proves $(2C + \Delta t\,G)^2 - (2C - \Delta t\,G)^2 = 4(2C)(\Delta t\,G)$, which makes $\Delta t$ discretization errors cancel to **identically zero** at every step size!

### Theorem 39.23: `m39_sq_sub_add_four_mul` (Lines `24778–24779`)

**Lean 4.15.0 Signature**:
```lean
theorem m39_sq_sub_add_four_mul (a b : F) : sq (a - b) + 4 * (a * b) = sq (a + b)
```

**Mathematical Statement**:
$$(a - b)^2 + 4(ab) = (a + b)^2$$

**How It Is Proved**: Rewrites `4*(a*b)` using `← m39_sq_add_sub_sq_sub a b` and cancels via `sub_add_cancel`.

**Physical & Engineering Implications**: Upgrades damped-numerator factors $(2C - \Delta t\,G)^2 + 4(2C)(\Delta t\,G)$ directly into denominator squares $(2C + \Delta t\,G)^2$ inside the coupled $RLC$ equipartition proof and proves $4 G_1 G_2 \le (G_1 + G_2)^2$ in Nyquist impedance matching.

### Theorem 39.24: `m39_sq_sub_sub_sq_add` (Lines `24781–24782`)

**Lean 4.15.0 Signature**:
```lean
theorem m39_sq_sub_sub_sq_add (a b : F) : sq (a - b) - sq (a + b) = -(4 * (a * b))
```

**Mathematical Statement**:
$$(a - b)^2 - (a + b)^2 = -4(ab)$$

**How It Is Proved**: Applies `← neg_sub` followed by `m39_sq_add_sub_sq_sub`.

**Physical & Engineering Implications**: Computes the exact single-step damping energy loss $(2M - \Delta t K)^2 x_0^2 - (2M + \Delta t K)^2 x_0^2 = -4(2M)(\Delta t K) x_0^2$.

### Theorem 39.25: `m39_finSum_mul` (Lines `24784–24790`)

**Lean 4.15.0 Signature**:
```lean
theorem m39_finSum_mul : ∀ (n : Nat) (f : Fin n → F) (c : F),
    finSum n f * c = finSum n (fun i => f i * c)
```

**Mathematical Statement**:
$$\forall n \in \mathbb{N},\; \forall f : \mathrm{Fin}\,n \to F,\; \forall c \in F,\quad \left(\sum_{i < n} f(i)\right) \cdot c = \sum_{i < n} \big(f(i) \cdot c\big)$$

**How It Is Proved**: Inducts structurally on `n`, using `zero_mul` at `0` and `add_mul` at `n + 1`.

**Physical & Engineering Implications**: Establishes constant-normalization $\mathbb{E}_p[c] = (\sum_s p(s)) \cdot c = c$ and right-scalar linearity of `ensExpect`.

### Theorem 39.26: `ensExpect_congr` (Lines `24794–24797`)

**Lean 4.15.0 Signature**:
```lean
theorem ensExpect_congr {Omega : Nat} (p : Fin Omega → F) {X Y : Fin Omega → F}
    (h : ∀ s : Fin Omega, X s = Y s) :
    ensExpect p X = ensExpect p Y
```

**Mathematical Statement**:
$$\left(\forall s < \Omega,\; X(s) = Y(s)\right) \implies \mathbb{E}_p[X] = \mathbb{E}_p[Y]$$

**How It Is Proved**: Delegates directly to `finSum_congr` rewriting `X s` to `Y s` under `p s * _`.

**Physical & Engineering Implications**: Allows samplewise circuit identities (KCL, KVL, Cramér solutions, quadratic expansions) to be rewritten directly inside ensemble expectations.

### Theorem 39.27: `ensExpect_zero` (Lines `24799–24804`)

**Lean 4.15.0 Signature**:
```lean
theorem ensExpect_zero {Omega : Nat} (p : Fin Omega → F) :
    ensExpect p (fun _ => (0 : F)) = 0
```

**Mathematical Statement**:
$$\mathbb{E}_p[0] = 0$$

**How It Is Proved**: Unfolds `ensExpect`, simplifies `p s * 0 = 0` via `finSum_congr` and `mul_zero`, and closes with `finSum_zero`.

**Physical & Engineering Implications**: Base expectation of an identically zero fluctuation signal.

### Theorem 39.28: `ensExpect_const` (Lines `24806–24809`)

**Lean 4.15.0 Signature**:
```lean
theorem ensExpect_const {Omega : Nat} (p : Fin Omega → F) (hp_one : finSum Omega p = 1) (c : F) :
    ensExpect p (fun _ => c) = c
```

**Mathematical Statement**:
$$\sum_{s < \Omega} p(s) = 1 \implies \mathbb{E}_p[c] = c$$

**How It Is Proved**: Unfolds `ensExpect`, factors `c` out via `← m39_finSum_mul`, substitutes `hp_one`, and applies `one_mul`.

**Physical & Engineering Implications**: Ensures deterministic constants (such as target thermal energy $k_B T / 2$ or ensemble mean $\mu$) equal their own expectation.

### Theorem 39.29: `ensExpect_add` (Lines `24811–24818`)

**Lean 4.15.0 Signature**:
```lean
theorem ensExpect_add {Omega : Nat} (p X Y : Fin Omega → F) :
    ensExpect p (fun s => X s + Y s) = ensExpect p X + ensExpect p Y
```

**Mathematical Statement**:
$$\mathbb{E}_p[X + Y] = \mathbb{E}_p[X] + \mathbb{E}_p[Y]$$

**How It Is Proved**: Unfolds `ensExpect`, distributes `p s * (X s + Y s)` via `mul_add`, and splits the finite sum with `finSum_add`.

**Physical & Engineering Implications**: Additivity of finite-ensemble expectation (holds for arbitrary correlated or uncorrelated circuit variables).

### Theorem 39.30: `ensExpect_sub` (Lines `24820–24827`)

**Lean 4.15.0 Signature**:
```lean
theorem ensExpect_sub {Omega : Nat} (p X Y : Fin Omega → F) :
    ensExpect p (fun s => X s - Y s) = ensExpect p X - ensExpect p Y
```

**Mathematical Statement**:
$$\mathbb{E}_p[X - Y] = \mathbb{E}_p[X] - \mathbb{E}_p[Y]$$

**How It Is Proved**: Unfolds `ensExpect`, distributes `p s * (X s - Y s)` via `mul_sub`, and splits the sum with `finSum_sub`.

**Physical & Engineering Implications**: Converts expected energy increment $\mathbb{E}[E_1] - \mathbb{E}[E_0]$ into $\mathbb{E}[E_1 - E_0]$.

### Theorem 39.31: `ensExpect_neg` (Lines `24829–24836`)

**Lean 4.15.0 Signature**:
```lean
theorem ensExpect_neg {Omega : Nat} (p X : Fin Omega → F) :
    ensExpect p (fun s => -(X s)) = -(ensExpect p X)
```

**Mathematical Statement**:
$$\mathbb{E}_p[-X] = -\mathbb{E}_p[X]$$

**How It Is Proved**: Unfolds `ensExpect`, rewrites `p s * (-X s) = -(p s * X s)` via `mul_neg`, and pulls negation out with `finSum_neg`.

**Physical & Engineering Implications**: Proves stochastic power anti-symmetry $P_{2\to 1} = -P_{1\to 2}$ between coupled noisy resistors.

### Theorem 39.32: `ensExpect_smul` (Lines `24838–24842`)

**Lean 4.15.0 Signature**:
```lean
theorem ensExpect_smul {Omega : Nat} (p : Fin Omega → F) (c : F) (X : Fin Omega → F) :
    ensExpect p (fun s => c * X s) = c * ensExpect p X
```

**Mathematical Statement**:
$$\mathbb{E}_p[c \cdot X] = c \cdot \mathbb{E}_p[X]$$

**How It Is Proved**: Unfolds `ensExpect`, pulls `c` outside via `mul_finSum`, and commutes `p s * (c * X s) = c * (p s * X s)`.

**Physical & Engineering Implications**: Left-homogeneity of expectation for pulling physical parameters ($C, L, G, R, \Delta t$) outside $\mathbb{E}_p[\cdot]$.

### Theorem 39.33: `ensExpect_mul_const` (Lines `24844–24848`)

**Lean 4.15.0 Signature**:
```lean
theorem ensExpect_mul_const {Omega : Nat} (p : Fin Omega → F) (X : Fin Omega → F) (c : F) :
    ensExpect p (fun s => X s * c) = ensExpect p X * c
```

**Mathematical Statement**:
$$\mathbb{E}_p[X \cdot c] = \mathbb{E}_p[X] \cdot c$$

**How It Is Proved**: Unfolds `ensExpect`, pulls `c` outside on the right via `m39_finSum_mul`, and reassociates `p s * (X s * c)`.

**Physical & Engineering Implications**: Right-homogeneity of expectation.

### Theorem 39.34: `ensExpect_div_const` (Lines `24850–24855`)

**Lean 4.15.0 Signature**:
```lean
theorem ensExpect_div_const {Omega : Nat} (p : Fin Omega → F) (X : Fin Omega → F) (c : F) :
    ensExpect p (fun s => X s / c) = ensExpect p X / c
```

**Mathematical Statement**:
$$\mathbb{E}_p[X / c] = \mathbb{E}_p[X] / c$$

**How It Is Proved**: Rewrites division by `c` as right-multiplication by `inv c` via `div_eq_mul_inv` and `ensExpect_congr`, then applies `ensExpect_mul_const`.

**Physical & Engineering Implications**: Factors `/ 2` outside $\mathbb{E}_p[(C v^2)/2] = (C \mathbb{E}_p[v^2])/2$.

### Theorem 39.35: `ensExpect_nonneg` (Lines `24857–24861`)

**Lean 4.15.0 Signature**:
```lean
theorem ensExpect_nonneg {Omega : Nat} (p X : Fin Omega → F)
    (hp_nn : ∀ s : Fin Omega, (0 : F) ≤ p s)
    (hX_nn : ∀ s : Fin Omega, (0 : F) ≤ X s) :
    (0 : F) ≤ ensExpect p X
```

**Mathematical Statement**:
$$\left(\forall s,\; 0 \le p(s)\right) \;\land\; \left(\forall s,\; 0 \le X(s)\right) \implies 0 \le \mathbb{E}_p[X]$$

**How It Is Proved**: Applies `finSum_nonneg` to `s ↦ p s * X s` using `mul_nonneg (hp_nn s) (hX_nn s)`.

**Physical & Engineering Implications**: Guarantees non-negative expected energy and variance across all passive stochastic states.

### Theorem 39.36: `ensExpect_mono` (Lines `24863–24869`)

**Lean 4.15.0 Signature**:
```lean
theorem ensExpect_mono {Omega : Nat} (p X Y : Fin Omega → F)
    (hp_nn : ∀ s : Fin Omega, (0 : F) ≤ p s)
    (hXY : ∀ s : Fin Omega, X s ≤ Y s) :
    ensExpect p X ≤ ensExpect p Y
```

**Mathematical Statement**:
$$\left(\forall s,\; 0 \le p(s)\right) \;\land\; \left(\forall s,\; X(s) \le Y(s)\right) \implies \mathbb{E}_p[X] \le \mathbb{E}_p[Y]$$

**How It Is Proved**: Rewrites `E[X] ≤ E[Y]` as `0 ≤ E[Y] - E[X] = E[Y - X]` via `hyst_sub_nonneg_iff` and `← ensExpect_sub`, then applies `ensExpect_nonneg`.

**Physical & Engineering Implications**: Order-monotonicity of finite-ensemble expectation.

### Theorem 39.37: `ensExpect_linearity_and_positivity` (Lines `24874–24880`)

**Lean 4.15.0 Signature**:
```lean
theorem ensExpect_linearity_and_positivity {Omega : Nat}
    (E : EnsembleSpace F Omega) (a b c : F) (X Y : Fin Omega → F) :
    (ensExpect E.p (fun s => a * X s + b * Y s) = a * ensExpect E.p X + b * ensExpect E.p Y) ∧
    (ensExpect E.p (fun _ => c) = c) ∧
    ((∀ s : Fin Omega, (0 : F) ≤ X s) → (0 : F) ≤ ensExpect E.p X)
```

**Mathematical Statement**:
$$\mathbb{E}_E[a X + b Y] = a\,\mathbb{E}_E[X] + b\,\mathbb{E}_E[Y] \;\land\; \mathbb{E}_E[c] = c \;\land\; \big((\forall s,\; 0 \le X_s) \implies 0 \le \mathbb{E}_E[X]\big)$$

**How It Is Proved**: Packages `ensExpect_add`, `ensExpect_smul`, `ensExpect_const E.p E.sum_one`, and `ensExpect_nonneg E.p X E.nonneg` on any `E : EnsembleSpace F Omega`.

**Physical & Engineering Implications**: Certifies that `EnsembleSpace` satisfies all Kolmogorov-Daniell positive linear expectation axioms without measure theory.

### Theorem 39.38: `ensExpect_variance_nonneg_and_decomposition` (Lines `24886–24920`)

**Lean 4.15.0 Signature**:
```lean
theorem ensExpect_variance_nonneg_and_decomposition {Omega : Nat}
    (p X : Fin Omega → F)
    (hp_nn : ∀ s : Fin Omega, (0 : F) ≤ p s)
    (hp_one : finSum Omega p = 1) :
    ((0 : F) ≤ ensExpect p (fun s => sq (X s - ensExpect p X))) ∧
    (ensExpect p (fun s => sq (X s - ensExpect p X)) =
      ensExpect p (fun s => sq (X s)) - sq (ensExpect p X)) ∧
    (sq (ensExpect p X) ≤ ensExpect p (fun s => sq (X s)))
```

**Mathematical Statement**:
$$0 \le \mathrm{Var}_p(X) \;\land\; \mathrm{Var}_p(X) = \mathbb{E}_p[X^2] - (\mathbb{E}_p[X])^2 \;\land\; (\mathbb{E}_p[X])^2 \le \mathbb{E}_p[X^2]$$

**How It Is Proved**: Proves `0 ≤ E[(X - mu)^2]` via `ensExpect_nonneg` and `sq_nonneg`; expands `sq (X s - mu)` via `m39_sq_sub` and applies `ensExpect_add`, `ensExpect_sub`, `ensExpect_smul`, and `ensExpect_const` to collapse `E[X^2] - 2*mu^2 + mu^2 = E[X^2] - mu^2`; deduces Jensen's quadratic inequality `sq mu ≤ E[X^2]` from `0 ≤ E[X^2] - sq mu`.

**Physical & Engineering Implications**: Provides the exact König-Huygens fluctuation-mean decomposition separating DC bias $(\mathbb{E}[X])^2$ from AC thermal noise variance $\mathrm{Var}(X)$.

### Theorem 39.39: `ensExpect_cauchy_schwarz` (Lines `24929–25031`)

**Lean 4.15.0 Signature**:
```lean
theorem ensExpect_cauchy_schwarz {Omega : Nat}
    (p X Y : Fin Omega → F)
    (hp_nn : ∀ s : Fin Omega, (0 : F) ≤ p s) :
    (finSum Omega (fun s => finSum Omega (fun t =>
      (p s * p t) * sq (X s * Y t - X t * Y s))) =
        2 * (ensExpect p (fun s => sq (X s)) * ensExpect p (fun s => sq (Y s)) -
             sq (ensExpect p (fun s => X s * Y s)))) ∧
    (sq (ensExpect p (fun s => X s * Y s)) ≤
      ensExpect p (fun s => sq (X s)) * ensExpect p (fun s => sq (Y s))) ∧
    (finSum Omega p = 1 → sq (ensCov p X Y) ≤ ensVar p X * ensVar p Y)
```

**Mathematical Statement**:
$$\sum_{s < \Omega}\sum_{t < \Omega} p(s)p(t)\big(X_s Y_t - X_t Y_s\big)^2 = 2\Big(\mathbb{E}_p[X^2]\mathbb{E}_p[Y^2] - (\mathbb{E}_p[XY])^2\Big) \ge 0 \;\implies\; (\mathbb{E}_p[XY])^2 \le \mathbb{E}_p[X^2]\mathbb{E}_p[Y^2] \;\land\; (\mathrm{Cov}_p(X,Y))^2 \le \mathrm{Var}_p(X)\mathrm{Var}_p(Y)$$

**How It Is Proved**: Expands `(p s * p t) * sq (U s * V t - U t * V s)` pointwise via `m39_sq_sub` and `m39_sq_mul`, sums over `t` then `s` using `finSum_add`, `finSum_sub`, `mul_finSum`, and `m39_finSum_mul` to obtain `2 * (E[U^2]*E[V^2] - (E[UV])^2)`. Since every summand `(p s * p t) * sq (...)` is non-negative, `m39_nonneg_of_mul_pos_left two_pos` yields `(E[UV])^2 ≤ E[U^2]*E[V^2]`, and instantiating on centered variables `X - E[X]`, `Y - E[Y]` yields the covariance bound.

**Physical & Engineering Implications**: **Division-Free & Square-Root-Free Stochastic Cauchy-Schwarz**: Bounds cross-spectral noise correlations $|\mathrm{Cov}(X, Y)| \le \sigma_X \sigma_Y$ over arbitrary ordered fields (even $\mathbb{Q}$, where $\sqrt{\mathrm{Var}(X)}$ need not exist!).

### Theorem 39.40: `m39_fin2_lt0` (Lines `25033–25033`)

**Lean 4.15.0 Signature**:
```lean
theorem m39_fin2_lt0 : 0 < 2
```

**Mathematical Statement**:
$$0 < 2$$

**How It Is Proved**: Direct application of `Nat.zero_lt_succ 1`.

**Physical & Engineering Implications**: Index-bounds proof witness for state `⟨0, m39_fin2_lt0⟩ : Fin 2` in Rademacher ensembles.

### Theorem 39.41: `m39_fin2_lt1` (Lines `25034–25034`)

**Lean 4.15.0 Signature**:
```lean
theorem m39_fin2_lt1 : 1 < 2
```

**Mathematical Statement**:
$$1 < 2$$

**How It Is Proved**: Direct application of `Nat.succ_lt_succ (Nat.zero_lt_succ 0)`.

**Physical & Engineering Implications**: Index-bounds proof witness for state `⟨1, m39_fin2_lt1⟩ : Fin 2` in Rademacher ensembles.

### Theorem 39.42: `m39_finSum_two` (Lines `25036–25039`)

**Lean 4.15.0 Signature**:
```lean
theorem m39_finSum_two (f : Fin 2 → F) :
    finSum 2 f = f ⟨0, m39_fin2_lt0⟩ + f ⟨1, m39_fin2_lt1⟩
```

**Mathematical Statement**:
$$\forall f : \mathrm{Fin}\,2 \to F,\quad \sum_{s < 2} f(s) = f(0) + f(1)$$

**How It Is Proved**: Unfolds `finSum 2 f` as `(0 + f 0) + f 1` and simplifies with `zero_add`.

**Physical & Engineering Implications**: Evaluates 2-state Rademacher expectations explicitly in closed form.

### Theorem 39.43: `m39_half_add_half` (Lines `25041–25043`)

**Lean 4.15.0 Signature**:
```lean
theorem m39_half_add_half : (1 : F) / 2 + (1 : F) / 2 = 1
```

**Mathematical Statement**:
$$\frac{1}{2} + \frac{1}{2} = (1 : F)$$

**How It Is Proved**: Combines `(1 + 1) / 2` via `← m39_add_div 1 1 2` and cancels `2 / 2 = 1` via `m39_div_self two_ne_zero`.

**Physical & Engineering Implications**: Verifies normalization of the uniform coin-flip measure on `Fin 2`.

### Theorem 39.44: `rademacher_coin_flip_ensemble_witness` (Lines `25058–25086`)

**Lean 4.15.0 Signature**:
```lean
theorem rademacher_coin_flip_ensemble_witness (sigma : F) :
    (∀ s : Fin 2, (0 : F) < rademacherProb (F := F) s) ∧
    (finSum 2 (rademacherProb (F := F)) = 1) ∧
    (rademacherNoise sigma ⟨0, m39_fin2_lt0⟩ = sigma) ∧
    (rademacherNoise sigma ⟨1, m39_fin2_lt1⟩ = -sigma) ∧
    (ensExpect rademacherProb (rademacherNoise sigma) = 0) ∧
    (ensExpect rademacherProb (fun s => sq (rademacherNoise sigma s)) = sq sigma) ∧
    (ensVar rademacherProb (rademacherNoise sigma) = sq sigma)
```

**Mathematical Statement**:
$$\forall s \in \mathrm{Fin}\,2,\; 0 < p_{\text{Rad}}(s) \;\land\; \sum_{s < 2} p_{\text{Rad}}(s) = 1 \;\land\; \mathbb{E}[\xi_\sigma] = 0 \;\land\; \mathbb{E}[\xi_\sigma^2] = \sigma^2 \;\land\; \mathrm{Var}(\xi_\sigma) = \sigma^2$$

**How It Is Proved**: Expands `finSum 2` via `m39_finSum_two`, cancels `(1/2)*sigma + (1/2)*(-sigma) = 0` via `add_neg_cancel`, sums `(1/2)*sigma^2 + (1/2)*(-sigma)^2 = sigma^2` via `m39_sq_neg` and `m39_half_add_half`, and computes `ensVar` via `ensExpect_variance_nonneg_and_decomposition`.

**Physical & Engineering Implications**: Constructively proves that single-channel Johnson-Nyquist thermal noise sources with arbitrary variance $\sigma^2$ are non-vacuously realizable in `Fin 2`.

### Theorem 39.45: `m39_fin4_lt0` (Lines `25088–25088`)

**Lean 4.15.0 Signature**:
```lean
theorem m39_fin4_lt0 : 0 < 4
```

**Mathematical Statement**:
$$0 < 4$$

**How It Is Proved**: Direct application of `Nat.zero_lt_succ 3`.

**Physical & Engineering Implications**: Index-bounds witness for `⟨0, _⟩ : Fin 4`.

### Theorem 39.46: `m39_fin4_lt1` (Lines `25089–25089`)

**Lean 4.15.0 Signature**:
```lean
theorem m39_fin4_lt1 : 1 < 4
```

**Mathematical Statement**:
$$1 < 4$$

**How It Is Proved**: Direct application of `Nat.succ_lt_succ`.

**Physical & Engineering Implications**: Index-bounds witness for `⟨1, _⟩ : Fin 4`.

### Theorem 39.47: `m39_fin4_lt2` (Lines `25090–25090`)

**Lean 4.15.0 Signature**:
```lean
theorem m39_fin4_lt2 : 2 < 4
```

**Mathematical Statement**:
$$2 < 4$$

**How It Is Proved**: Nested application of `Nat.succ_lt_succ`.

**Physical & Engineering Implications**: Index-bounds witness for `⟨2, _⟩ : Fin 4`.

### Theorem 39.48: `m39_fin4_lt3` (Lines `25091–25091`)

**Lean 4.15.0 Signature**:
```lean
theorem m39_fin4_lt3 : 3 < 4
```

**Mathematical Statement**:
$$3 < 4$$

**How It Is Proved**: Nested application of `Nat.succ_lt_succ`.

**Physical & Engineering Implications**: Index-bounds witness for `⟨3, _⟩ : Fin 4`.

### Theorem 39.49: `m39_finSum_four` (Lines `25093–25098`)

**Lean 4.15.0 Signature**:
```lean
theorem m39_finSum_four (f : Fin 4 → F) :
    finSum 4 f =
      ((f ⟨0, m39_fin4_lt0⟩ + f ⟨1, m39_fin4_lt1⟩) + f ⟨2, m39_fin4_lt2⟩) + f ⟨3, m39_fin4_lt3⟩
```

**Mathematical Statement**:
$$\forall f : \mathrm{Fin}\,4 \to F,\quad \sum_{s < 4} f(s) = \big((f(0) + f(1)) + f(2)\big) + f(3)$$

**How It Is Proved**: Unfolds `finSum 4 f` and strips the leading `0 + _` via `zero_add`.

**Physical & Engineering Implications**: Unrolls 4-state product-ensemble expectations cleanly.

### Theorem 39.50: `m39_quarter_sum_four` (Lines `25100–25107`)

**Lean 4.15.0 Signature**:
```lean
theorem m39_quarter_sum_four :
    ((((1 : F) / 4 + (1 : F) / 4) + (1 : F) / 4) + (1 : F) / 4) = 1
```

**Mathematical Statement**:
$$\left(\left(\frac{1}{4} + \frac{1}{4}\right) + \frac{1}{4}\right) + \frac{1}{4} = (1 : F)$$

**How It Is Proved**: Combines the four `1 / 4` fractions via `← m39_add_div`, regroups `((1 + 1) + 1) + 1 = 4` via `add_assoc`, and cancels `4 / 4 = 1` via `m39_div_self four_ne_zero`.

**Physical & Engineering Implications**: Verifies probability normalization on the 4-state product space `Fin 4`.

### Theorem 39.51: `independent_two_rademacher_ensemble_witness` (Lines `25113–25170`)

**Lean 4.15.0 Signature**:
```lean
theorem independent_two_rademacher_ensemble_witness (sigma1 sigma2 : F) :
    (∀ s : Fin 4, (0 : F) < rademacherPairProb (F := F) s) ∧
    (finSum 4 (rademacherPairProb (F := F)) = 1) ∧
    (ensExpect rademacherPairProb (rademacherPairNoise1 sigma1) = 0) ∧
    (ensExpect rademacherPairProb (rademacherPairNoise2 sigma2) = 0) ∧
    (ensExpect rademacherPairProb (fun s => sq (rademacherPairNoise1 sigma1 s)) = sq sigma1) ∧
    (ensExpect rademacherPairProb (fun s => sq (rademacherPairNoise2 sigma2 s)) = sq sigma2) ∧
    (ensExpect rademacherPairProb
      (fun s => rademacherPairNoise1 sigma1 s * rademacherPairNoise2 sigma2 s) = 0)
```

**Mathematical Statement**:
$$\mathbb{E}[\xi_1] = 0 \;\land\; \mathbb{E}[\xi_2] = 0 \;\land\; \mathbb{E}[\xi_1^2] = \sigma_1^2 \;\land\; \mathbb{E}[\xi_2^2] = \sigma_2^2 \;\land\; \mathbb{E}[\xi_1 \xi_2] = 0$$

**How It Is Proved**: Expands each `ensExpect` over `Fin 4` via `m39_finSum_four`: `ξ1 = (+σ1, +σ1, -σ1, -σ1)` and `ξ2 = (+σ2, -σ2, +σ2, -σ2)` are Walsh-Hadamard orthogonal, so their pointwise product `(+σ1σ2, -σ1σ2, -σ1σ2, +σ1σ2)` cancels pairwise to `0` while squares sum via `m39_quarter_sum_four` to `sq sigma1` and `sq sigma2`.

**Physical & Engineering Implications**: **Non-Vacuity Witness for Multi-Source Thermal Circuits**: Proves constructively that two mutually uncorrelated thermal noise generators $(i_N, v_N)$ in coupled $RLC$ resonators or $(i_{N1}, i_{N2})$ in two-temperature Nyquist heat-transfer networks exist over every `OrderedField F`.

### Theorem 39.52: `m39_four_mul_half` (Lines `25175–25177`)

**Lean 4.15.0 Signature**:
```lean
theorem m39_four_mul_half (K x : F) : (4 * K) * (x / 2) = (2 * K) * x
```

**Mathematical Statement**:
$$(4 \cdot K) \cdot \left(\frac{x}{2}\right) = (2 \cdot K) \cdot x$$

**How It Is Proved**: Rewrites `4 = 2 * 2` via `m39_four_eq_two_mul_two`, reassociates `2 * (x / 2)` via `mul_assoc`, and cancels `2` with `mul_div_cancel_left x two_ne_zero`.

**Physical & Engineering Implications**: Matches $4 G \cdot \mathbb{E}[\tfrac{1}{2} C v^2] = 4 G \cdot (k_B T / 2)$ against $2 G k_B T = \Delta t\,\mathbb{E}[i_N^2]$.

### Theorem 39.53: `m39_midpoint_linear_step_iff` (Lines `25181–25261`)

**Lean 4.15.0 Signature**:
```lean
theorem m39_midpoint_linear_step_iff (M K dt x0 x1 f : F) :
    M * (x1 - x0) = dt * (-(K * ((x1 + x0) / 2)) + f) ↔
      (2 * M + dt * K) * x1 = (2 * M - dt * K) * x0 + 2 * dt * f
```

**Mathematical Statement**:
$$M(x_1 - x_0) = \Delta t\left(-K\frac{x_1 + x_0}{2} + f\right) \iff (2M + \Delta t\,K)x_1 = (2M - \Delta t\,K)x_0 + 2\Delta t\,f$$

**How It Is Proved**: Multiplies both sides of the Implicit-Midpoint equation by `2` (`two_ne_zero` ensures equivalence via `eq_of_mul_right_cancel`), clears `(x1 + x0)/2 * 2 = x1 + x0` via `div_mul_cancel`, and shifts `(2*M)*x0 + (dt*K)*x1` across equality in both directions.

**Physical & Engineering Implications**: Converts the differential-algebraic Implicit-Midpoint branch relation into explicit linear Cayley-transform form $(2M + \Delta t K)x_1 = (2M - \Delta t K)x_0 + 2\Delta t f$.

### Theorem 39.54: `implicit_midpoint_rc_langevin_step_solvability` (Lines `25267–25281`)

**Lean 4.15.0 Signature**:
```lean
theorem implicit_midpoint_rc_langevin_step_solvability {Omega : Nat}
    {C G dt : F} (hC : (0 : F) < C) (hG : (0 : F) < G) (hdt : (0 : F) < dt)
    (v0 v1 i_N : Fin Omega → F) :
    ((0 : F) < 2 * C + dt * G) ∧
    ((∀ s : Fin Omega, C * (v1 s - v0 s) = dt * (-(G * ((v1 s + v0 s) / 2)) + i_N s)) ↔
     (∀ s : Fin Omega, v1 s = ((2 * C - dt * G) * v0 s + 2 * dt * i_N s) / (2 * C + dt * G)))
```

**Mathematical Statement**:
$$0 < C, G, \Delta t \implies 0 < 2C + \Delta t\,G \;\land\; \left(\forall s,\; C(v_1(s)-v_0(s)) = \Delta t\Big(-G\frac{v_1(s)+v_0(s)}{2} + i_N(s)\Big) \iff v_1(s) = \frac{(2C - \Delta t\,G)v_0(s) + 2\Delta t\,i_N(s)}{2C + \Delta t\,G}\right)$$

**How It Is Proved**: Proves `0 < 2 * C + dt * G` via `add_pos` and `OrderedField.mul_pos`, then combines `m39_midpoint_linear_step_iff` sample-by-sample with `eq_div_iff_mul_eq (ne_of_gt hD_pos)`.

**Physical & Engineering Implications**: Certifies unconditional A-stable unique solvability of Implicit-Midpoint Langevin $RC$ steps for every positive step size $\Delta t > 0$ — unlike explicit Euler, which blows up when $\Delta t > 2C/G$.

### Theorem 39.55: `m39_midpoint_samplewise_energy_identity` (Lines `25289–25386`)

**Lean 4.15.0 Signature**:
```lean
theorem m39_midpoint_samplewise_energy_identity
    {M K dt x0 x1 f : F}
    (hD_ne : 2 * M + dt * K ≠ 0)
    (h_lin : (2 * M + dt * K) * x1 = (2 * M - dt * K) * x0 + 2 * dt * f) :
    (M * sq x1) / 2 - (M * sq x0) / 2 =
      ((2 * M * dt) / sq (2 * M + dt * K)) *
        ((dt * sq f - 4 * K * ((M * sq x0) / 2)) + (2 * M - dt * K) * (x0 * f))
```

**Mathematical Statement**:
$$\frac{M x_1^2}{2} - \frac{M x_0^2}{2} = \frac{2 M \Delta t}{(2M + \Delta t\,K)^2}\left[\left(\Delta t\,f^2 - 4 K \frac{M x_0^2}{2}\right) + (2M - \Delta t\,K)(x_0 f)\right]$$

**How It Is Proved**: Clears `sq (2*M + dt*K) ≠ 0` and `2 ≠ 0` on the right, rewrites the LHS as `M * (sq (D * x1) - sq (D * x0))`, substitutes `D * x1 = N * x0 + 2 * dt * f`, expands via `m39_sq_add`, and uses `m39_sq_sub_sub_sq_add (2 * M) (dt * K)` to collapse `(sq N - sq D) * sq x0` to `-4 * (2 * M) * (dt * K) * sq x0`, matching the RHS identically.

**Physical & Engineering Implications**: Provides the exact pathwise (sample-by-sample) discrete energy balance of any Implicit-Midpoint dissipative storage element prior to taking stochastic expectations.

### Theorem 39.56: `emergent_implicit_midpoint_rc_energy_evolution` (Lines `25395–25420`)

**Lean 4.15.0 Signature**:
```lean
theorem emergent_implicit_midpoint_rc_energy_evolution {Omega : Nat}
    {C G dt : F} (hC : (0 : F) < C) (hG : (0 : F) < G) (hdt : (0 : F) < dt)
    (p v0 v1 i_N : Fin Omega → F)
    (h_uncorr : ensExpect p (fun s => v0 s * i_N s) = 0)
    (h_step : ∀ s : Fin Omega, C * (v1 s - v0 s) = dt * (-(G * ((v1 s + v0 s) / 2)) + i_N s)) :
    ensExpect p (fun s => (C * sq (v1 s)) / 2) - ensExpect p (fun s => (C * sq (v0 s)) / 2) =
      ((2 * C * dt) / sq (2 * C + dt * G)) *
        (dt * ensExpect p (fun s => sq (i_N s)) -
         4 * G * ensExpect p (fun s => (C * sq (v0 s)) / 2))
```

**Mathematical Statement**:
$$\mathbb{E}_p[v_0 i_N] = 0 \implies \mathbb{E}_p\!\left[\frac{C v_1^2}{2}\right] - \mathbb{E}_p\!\left[\frac{C v_0^2}{2}\right] = \frac{2 C \Delta t}{(2C + \Delta t\,G)^2}\left(\Delta t\,\mathbb{E}_p[i_N^2] - 4 G\,\mathbb{E}_p\!\left[\frac{C v_0^2}{2}\right]\right)$$

**How It Is Proved**: Applies `m39_midpoint_samplewise_energy_identity` samplewise inside `← ensExpect_sub` via `ensExpect_congr`, distributes expectation using `ensExpect_smul`, `ensExpect_add`, and `ensExpect_sub`, and annihilates the cross-term `(2*C - dt*G) * E[v0 * i_N]` using `h_uncorr`.

**Physical & Engineering Implications**: Exact non-approximate single-step mean stored-energy evolution law for noisy $RC$ circuits valid at **every** $\Delta t > 0$.

### Theorem 39.57: `emergent_implicit_midpoint_fluctuation_dissipation_iff` (Lines `25430–25454`)

**Lean 4.15.0 Signature**:
```lean
theorem emergent_implicit_midpoint_fluctuation_dissipation_iff {Omega : Nat}
    {C G dt kB_T : F} (hC : (0 : F) < C) (hG : (0 : F) < G) (hdt : (0 : F) < dt)
    (p v0 v1 i_N : Fin Omega → F)
    (h_uncorr : ensExpect p (fun s => v0 s * i_N s) = 0)
    (h_step : ∀ s : Fin Omega, C * (v1 s - v0 s) = dt * (-(G * ((v1 s + v0 s) / 2)) + i_N s))
    (h_eq0 : ensExpect p (fun s => (C * sq (v0 s)) / 2) = kB_T / 2) :
    ensExpect p (fun s => (C * sq (v1 s)) / 2) = kB_T / 2 ↔
      ensExpect p (fun s => sq (i_N s)) = (2 * G * kB_T) / dt
```

**Mathematical Statement**:
$$\mathbb{E}_p\!\left[\frac{C v_0^2}{2}\right] = \frac{k_B T}{2} \;\land\; \mathbb{E}_p[v_0 i_N] = 0 \implies \left(\mathbb{E}_p\!\left[\frac{C v_1^2}{2}\right] = \frac{k_B T}{2} \iff \mathbb{E}_p[i_N^2] = \frac{2 G k_B T}{\Delta t}\right)$$

**How It Is Proved**: Substitutes `h_eq0` (`E[C v0^2 / 2] = kB_T / 2`) into `emergent_implicit_midpoint_rc_energy_evolution`, simplifies `4 * G * (kB_T / 2) = 2 * G * kB_T` via `m39_four_mul_half`, strips the strictly positive prefactor `(2*C*dt) / (2*C + dt*G)^2 ≠ 0` via `m39_mul_eq_zero_iff_right`, and divides by `dt ≠ 0` via `eq_div_iff_mul_eq`.

**Physical & Engineering Implications**: **Exact Step-Size-Invariant Johnson-Nyquist Fluctuation-Dissipation Theorem**: Proves that in transient SPICE / MNA circuit simulation, Implicit-Midpoint integration with noise variance $\sigma_i^2 = 2 G k_B T / \Delta t$ preserves exact Maxwell-Boltzmann equipartition $\tfrac{1}{2} C \langle v^2 \rangle = \tfrac{1}{2} k_B T$ with **identically zero $\Delta t$ discretization error**!

### Theorem 39.58: `emergent_implicit_midpoint_equipartition_geometric_convergence` (Lines `25462–25525`)

**Lean 4.15.0 Signature**:
```lean
theorem emergent_implicit_midpoint_equipartition_geometric_convergence {Omega : Nat}
    {C G dt kB_T : F} (hC : (0 : F) < C) (hG : (0 : F) < G) (hdt : (0 : F) < dt)
    (p v0 v1 i_N : Fin Omega → F)
    (h_uncorr : ensExpect p (fun s => v0 s * i_N s) = 0)
    (h_step : ∀ s : Fin Omega, C * (v1 s - v0 s) = dt * (-(G * ((v1 s + v0 s) / 2)) + i_N s))
    (h_fdt : ensExpect p (fun s => sq (i_N s)) = (2 * G * kB_T) / dt) :
    (ensExpect p (fun s => (C * sq (v1 s)) / 2) - kB_T / 2 =
      sq ((2 * C - dt * G) / (2 * C + dt * G)) *
        (ensExpect p (fun s => (C * sq (v0 s)) / 2) - kB_T / 2)) ∧
    ((0 : F) ≤ sq ((2 * C - dt * G) / (2 * C + dt * G))) ∧
    (sq ((2 * C - dt * G) / (2 * C + dt * G)) < 1)
```

**Mathematical Statement**:
$$\mathbb{E}_p[i_N^2] = \frac{2 G k_B T}{\Delta t} \implies \mathbb{E}_p\!\left[\frac{C v_1^2}{2}\right] - \frac{k_B T}{2} = \underbrace{\left(\frac{2C - \Delta t\,G}{2C + \Delta t\,G}\right)^2}_{\rho \in [0, 1)} \left(\mathbb{E}_p\!\left[\frac{C v_0^2}{2}\right] - \frac{k_B T}{2}\right)$$

**How It Is Proved**: Substitutes `h_fdt` into `emergent_implicit_midpoint_rc_energy_evolution` so `dt * E[i_N^2] = 2 * G * kB_T = 4 * G * (kB_T / 2)`, adds `U0 - kB_T / 2` to both sides, and applies `m39_sq_add_sub_sq_sub (2 * C) (dt * G)` to rewrite `1 - (8 * C * dt * G) / (2*C + dt*G)^2` as `((2*C - dt*G)/(2*C + dt*G))^2 < 1`.

**Physical & Engineering Implications**: Proves unconditional global exponential thermalization: from *any* cold or hot initial voltage distribution, capacitive stored energy relaxes monotonically to $k_B T / 2$ for every $\Delta t > 0$ (and reaches equilibrium in a **single step** $\rho = 0$ at $\Delta t = 2C/G$).

### Theorem 39.59: `emergent_multi_step_equipartition_geometric_convergence` (Lines `25531–25559`)

**Lean 4.15.0 Signature**:
```lean
theorem emergent_multi_step_equipartition_geometric_convergence {Omega : Nat}
    {C G dt kB_T : F} (hC : (0 : F) < C) (hG : (0 : F) < G) (hdt : (0 : F) < dt)
    (p : Fin Omega → F)
    (v i_N : Nat → Fin Omega → F)
    (h_uncorr : ∀ k : Nat, ensExpect p (fun s => v k s * i_N k s) = 0)
    (h_step : ∀ (k : Nat) (s : Fin Omega),
      C * (v (k + 1) s - v k s) = dt * (-(G * ((v (k + 1) s + v k s) / 2)) + i_N k s))
    (h_fdt : ∀ k : Nat, ensExpect p (fun s => sq (i_N k s)) = (2 * G * kB_T) / dt)
    (K : Nat) :
    ensExpect p (fun s => (C * sq (v K s)) / 2) - kB_T / 2 =
      m39_powF (sq ((2 * C - dt * G) / (2 * C + dt * G))) K *
        (ensExpect p (fun s => (C * sq (v 0 s)) / 2) - kB_T / 2)
```

**Mathematical Statement**:
$$\forall K \in \mathbb{N},\quad \mathbb{E}_p\!\left[\frac{C v_K^2}{2}\right] - \frac{k_B T}{2} = \left[\left(\frac{2C - \Delta t\,G}{2C + \Delta t\,G}\right)^2\right]^K \left(\mathbb{E}_p\!\left[\frac{C v_0^2}{2}\right] - \frac{k_B T}{2}\right)$$

**How It Is Proved**: Inducts structurally on trajectory step `K`, chaining single-step contraction `emergent_implicit_midpoint_equipartition_geometric_convergence` at step `k` with `m39_powF` multiplication.

**Physical & Engineering Implications**: Provides closed-form $K$-step non-asymptotic convergence bounds for discrete-time thermal noise transient simulations.

### Theorem 39.60: `emergent_inductor_johnson_nyquist_voltage_equipartition` (Lines `25576–25602`)

**Lean 4.15.0 Signature**:
```lean
theorem emergent_inductor_johnson_nyquist_voltage_equipartition {Omega : Nat}
    {L R dt kB_T : F} (hL : (0 : F) < L) (hR : (0 : F) < R) (hdt : (0 : F) < dt)
    (p i0 i1 v_N : Fin Omega → F)
    (h_uncorr : ensExpect p (fun s => i0 s * v_N s) = 0)
    (h_step : ∀ s : Fin Omega, L * (i1 s - i0 s) = dt * (-(R * ((i1 s + i0 s) / 2)) + v_N s)) :
    ((0 : F) < 2 * L + dt * R) ∧
    (∀ s : Fin Omega, i1 s = ((2 * L - dt * R) * i0 s + 2 * dt * v_N s) / (2 * L + dt * R)) ∧
    (ensExpect p (fun s => (L * sq (i1 s)) / 2) - ensExpect p (fun s => (L * sq (i0 s)) / 2) =
      ((2 * L * dt) / sq (2 * L + dt * R)) *
        (dt * ensExpect p (fun s => sq (v_N s)) -
         4 * R * ensExpect p (fun s => (L * sq (i0 s)) / 2))) ∧
    (ensExpect p (fun s => (L * sq (i0 s)) / 2) = kB_T / 2 →
      (ensExpect p (fun s => (L * sq (i1 s)) / 2) = kB_T / 2 ↔
       ensExpect p (fun s => sq (v_N s)) = (2 * R * kB_T) / dt)) ∧
    (ensExpect p (fun s => sq (v_N s)) = (2 * R * kB_T) / dt →
      (ensExpect p (fun s => (L * sq (i1 s)) / 2) - kB_T / 2 =
        sq ((2 * L - dt * R) / (2 * L + dt * R)) *
          (ensExpect p (fun s => (L * sq (i0 s)) / 2) - kB_T / 2)) ∧
      ((0 : F) ≤ sq ((2 * L - dt * R) / (2 * L + dt * R))) ∧
      (sq ((2 * L - dt * R) / (2 * L + dt * R)) < 1))
```

**Mathematical Statement**:
$$L(i_1 - i_0) = \Delta t\left(-R\frac{i_1 + i_0}{2} + v_N\right) \implies \left(\mathbb{E}_p\!\left[\frac{L i_1^2}{2}\right] = \frac{k_B T}{2} \iff \mathbb{E}_p[v_N^2] = \frac{2 R k_B T}{\Delta t}\right) \;\land\; 0 \le \left(\frac{2L - \Delta t\,R}{2L + \Delta t\,R}\right)^2 < 1$$

**How It Is Proved**: Exploits exact electromagnetic duality `(C, G, v, i_N) ↦ (L, R, i, v_N)` by instantiating `implicit_midpoint_rc_langevin_step_solvability`, `emergent_implicit_midpoint_rc_energy_evolution`, `emergent_implicit_midpoint_fluctuation_dissipation_iff`, and `emergent_implicit_midpoint_equipartition_geometric_convergence` directly on `(hL, hR, hdt)`.

**Physical & Engineering Implications**: **Dual Thévenin Series-RL Magnetic Equipartition & Voltage FDT**: Proves $\mathbb{E}[\tfrac{1}{2} L i^2] = \tfrac{1}{2} k_B T \iff \mathbb{E}[v_N^2] = 2 R k_B T / \Delta t$ with zero $\Delta t$ error and strict geometric contraction.

### Theorem 39.61: `m39_orthog_bilinear_expect` (Lines `25606–25652`)

**Lean 4.15.0 Signature**:
```lean
theorem m39_orthog_bilinear_expect {Omega : Nat}
    (p A B W1 W2 : Fin Omega → F)
    (c1 c2 c3 d1 d2 d3 : F)
    (hAB  : ensExpect p (fun s => A s * B s) = 0)
    (hAW1 : ensExpect p (fun s => A s * W1 s) = 0)
    (hAW2 : ensExpect p (fun s => A s * W2 s) = 0)
    (hBW1 : ensExpect p (fun s => B s * W1 s) = 0)
    (hBW2 : ensExpect p (fun s => B s * W2 s) = 0) :
    ensExpect p (fun s =>
      ((c1 * A s + c2 * B s) + c3 * W1 s) * ((d1 * A s + d2 * B s) + d3 * W2 s)) =
      ((c1 * d1) * ensExpect p (fun s => sq (A s)) +
       (c2 * d2) * ensExpect p (fun s => sq (B s))) +
      (c3 * d3) * ensExpect p (fun s => W1 s * W2 s)
```

**Mathematical Statement**:
$$\mathbb{E}[AB] = \mathbb{E}[AW_i] = \mathbb{E}[BW_i] = 0 \implies \mathbb{E}\big[(c_1 A + c_2 B + c_3 W_1)(d_1 A + d_2 B + d_3 W_2)\big] = c_1 d_1 \mathbb{E}[A^2] + c_2 d_2 \mathbb{E}[B^2] + c_3 d_3 \mathbb{E}[W_1 W_2]$$

**How It Is Proved**: Expands the product of two 3-term linear combinations into 9 samplewise terms via distributivity and `mul_mul_mul_comm`, applies `ensExpect_add` and `ensExpect_smul`, and annihilates all 6 orthogonal cross-expectations using `hAB`, `hAW1`, `hAW2`, `hBW1`, `hBW2`.

**Physical & Engineering Implications**: Eliminates 9-term stochastic cross-covariance boilerplate when computing $\mathbb{E}[y_C^2]$, $\mathbb{E}[y_L^2]$, and $\mathbb{E}[y_C y_L]$ in the coupled $RLC$ resonator.

### Theorem 39.62: `m39_rlc_cramer_solve` (Lines `25656–25793`)

**Lean 4.15.0 Signature**:
```lean
theorem m39_rlc_cramer_solve
    {C L G R dt v0 v1 i0 i1 i_N v_N : F}
    (h_cap : C * (v1 - v0) = dt * (-(G * ((v1 + v0) / 2) + (i1 + i0) / 2) + i_N))
    (h_ind : L * (i1 - i0) = dt * (-(R * ((i1 + i0) / 2) - (v1 + v0) / 2) + v_N)) :
    let a_p := 2 * C + dt * G
    let a_m := 2 * C - dt * G
    let b_p := 2 * L + dt * R
    let b_m := 2 * L - dt * R
    let Delta := a_p * b_p + sq dt
    let yC := (a_m * v0 + (-dt) * i0) + (2 * dt) * i_N
    let yL := (dt * v0 + b_m * i0) + (2 * dt) * v_N
    (Delta * v1 = b_p * yC - dt * yL) ∧
    (Delta * i1 = dt * yC + a_p * yL)
```

**Mathematical Statement**:
$$\Delta := (2C + \Delta t\,G)(2L + \Delta t\,R) + \Delta t^2 \implies \Delta \cdot v_1 = b_+ y_C - \Delta t\,y_L \;\land\; \Delta \cdot i_1 = \Delta t\,y_C + a_+ y_L$$

**How It Is Proved**: Multiplies the Implicit-Midpoint capacitor KCL and inductor KVL equations by `2` and rearranges them into the $2\times 2$ linear system `a_p * v1 + dt * i1 = yC` and `b_p * i1 - dt * v1 = yL`, then eliminates `i1` (respectively `v1`) algebraically by forming `b_p * eq1 - dt * eq2` and `dt * eq1 + a_p * eq2`.

**Physical & Engineering Implications**: Solves the coupled skew-symplectic + dissipative $2\times 2$ Implicit-Midpoint $RLC$ step in division-free Cramér determinant form.

### Theorem 39.63: `m39_rlc_poly_identities` (Lines `25797–26010`)

**Lean 4.15.0 Signature**:
```lean
theorem m39_rlc_poly_identities (C L G R dt : F) :
    let a_p := 2 * C + dt * G
    let a_m := 2 * C - dt * G
    let b_p := 2 * L + dt * R
    let b_m := 2 * L - dt * R
    let Delta := a_p * b_p + sq dt
    (L * a_m - C * b_m = C * b_p - L * a_p) ∧
    ((sq b_p * (L * sq a_p + C * sq dt) -
      (2 * (b_p * dt)) * (dt * (C * b_p - L * a_p))) +
     sq dt * (L * sq dt + C * sq b_p) = L * sq Delta) ∧
    ((sq dt * (L * sq a_p + C * sq dt) +
      (2 * (dt * a_p)) * (dt * (C * b_p - L * a_p))) +
     sq a_p * (L * sq dt + C * sq b_p) = C * sq Delta) ∧
    (((b_p * dt) * (L * sq a_p + C * sq dt) +
      (a_p * b_p - sq dt) * (dt * (C * b_p - L * a_p))) -
     (dt * a_p) * (L * sq dt + C * sq b_p) = 0)
```

**Mathematical Statement**:
$$\begin{aligned} L a_- - C b_- &= C b_+ - L a_+, \\ b_+^2(L a_+^2 + C \Delta t^2) - 2 b_+ \Delta t^2 (C b_+ - L a_+) + \Delta t^2(L \Delta t^2 + C b_+^2) &= L \Delta^2, \\ \Delta t^2(L a_+^2 + C \Delta t^2) + 2 a_+ \Delta t^2 (C b_+ - L a_+) + a_+^2(L \Delta t^2 + C b_+^2) &= C \Delta^2, \\ b_+ \Delta t(L a_+^2 + C \Delta t^2) + (a_+ b_+ - \Delta t^2)\Delta t(C b_+ - L a_+) - \Delta t\,a_+(L \Delta t^2 + C b_+^2) &= 0 \end{aligned}$$

**How It Is Proved**: Proves all four multivariate polynomial identities in `(C, L, G, R, dt)` over an arbitrary commutative ring/`OrderedField F` by isolating `C`-multiples and `L`-multiples and matching against `L * sq (a_p * b_p + sq dt)` and `C * sq (a_p * b_p + sq dt)` via `m39_sq_add`.

**Physical & Engineering Implications**: Captures the remarkable hidden algebraic cancellation between asymmetric electric/magnetic damping ($C b_+ - L a_+ = \Delta t(CR - LG)$) and skew-symmetric $LC$ energy exchange that makes coupled Implicit-Midpoint equipartition exact at all $\Delta t$!

### Theorem 39.64: `emergent_coupled_rlc_joint_equipartition_invariance` (Lines `26026–26306`)

**Lean 4.15.0 Signature**:
```lean
theorem emergent_coupled_rlc_joint_equipartition_invariance {Omega : Nat}
    {C L G R dt kB_T : F}
    (hC : (0 : F) < C) (hL : (0 : F) < L)
    (hG : (0 : F) < G) (hR : (0 : F) < R) (hdt : (0 : F) < dt)
    (p v0 v1 i0 i1 i_N v_N : Fin Omega → F)
    (h_cap : ∀ s : Fin Omega,
      C * (v1 s - v0 s) = dt * (-(G * ((v1 s + v0 s) / 2) + (i1 s + i0 s) / 2) + i_N s))
    (h_ind : ∀ s : Fin Omega,
      L * (i1 s - i0 s) = dt * (-(R * ((i1 s + i0 s) / 2) - (v1 s + v0 s) / 2) + v_N s))
    (h_vi0  : ensExpect p (fun s => v0 s * i0 s) = 0)
    (h_viN  : ensExpect p (fun s => v0 s * i_N s) = 0)
    (h_iiN  : ensExpect p (fun s => i0 s * i_N s) = 0)
    (h_vvN  : ensExpect p (fun s => v0 s * v_N s) = 0)
    (h_ivN  : ensExpect p (fun s => i0 s * v_N s) = 0)
    (h_iNvN : ensExpect p (fun s => i_N s * v_N s) = 0)
    (h_fdt_i : ensExpect p (fun s => sq (i_N s)) = (2 * G * kB_T) / dt)
    (h_fdt_v : ensExpect p (fun s => sq (v_N s)) = (2 * R * kB_T) / dt)
    (h_eqC0  : ensExpect p (fun s => (C * sq (v0 s)) / 2) = kB_T / 2)
    (h_eqL0  : ensExpect p (fun s => (L * sq (i0 s)) / 2) = kB_T / 2) :
    (ensExpect p (fun s => (C * sq (v1 s)) / 2) = kB_T / 2) ∧
    (ensExpect p (fun s => (L * sq (i1 s)) / 2) = kB_T / 2) ∧
    (ensExpect p (fun s => v1 s * i1 s) = 0)
```

**Mathematical Statement**:
$$\left(\mathbb{E}\!\left[\frac{C v_0^2}{2}\right] = \frac{k_B T}{2} \;\land\; \mathbb{E}\!\left[\frac{L i_0^2}{2}\right] = \frac{k_B T}{2} \;\land\; \mathbb{E}[v_0 i_0] = 0\right) \implies \left(\mathbb{E}\!\left[\frac{C v_1^2}{2}\right] = \frac{k_B T}{2} \;\land\; \mathbb{E}\!\left[\frac{L i_1^2}{2}\right] = \frac{k_B T}{2} \;\land\; \mathbb{E}[v_1 i_1] = 0\right)$$

**How It Is Proved**: Computes `(C*L)*E[yC^2]`, `(C*L)*E[yL^2]`, and `(C*L)*E[yC*yL]` via `m39_orthog_bilinear_expect` and `m39_sq_sub_add_four_mul`; substitutes the Cramér formulas from `m39_rlc_cramer_solve` for `Delta * v1` and `Delta * i1`; applies `m39_rlc_poly_identities` to collapse `(C*L)*E[(Delta*v1)^2] = (L*Delta^2)*kB_T`, `(C*L)*E[(Delta*i1)^2] = (C*Delta^2)*kB_T`, and `(C*L)*E[(Delta*v1)*(Delta*i1)] = 0`; and cancels `Delta^2 > 0`, `L > 0`, `C > 0` via `m39_eq_of_mul_left_cancel`.

**Physical & Engineering Implications**: **Landmark Result for Stochastic Circuit Simulation**: Even in a coupled, asymmetrically damped $RLC$ resonator ($G/C \neq R/L$) stepped at $\Delta t$ larger than the $LC$ oscillation period, Implicit-Midpoint Langevin integration preserves **exact** electric equipartition, **exact** magnetic equipartition, and **exact** zero voltage-current cross-correlation ($\mathbb{E}[v_1 i_1] = 0$) with **zero $\Delta t$ error**.

### Theorem 39.65: `m39_two_resistor_samplewise_power` (Lines `26314–26364`)

**Lean 4.15.0 Signature**:
```lean
theorem m39_two_resistor_samplewise_power
    {G1 G2 v i_N1 i_N2 : F}
    (h_kcl : (G1 + G2) * v = i_N1 + i_N2) :
    (i_N2 - G2 * v = -(i_N1 - G1 * v)) ∧
    (sq (G1 + G2) * (v * (i_N1 - G1 * v)) =
      (G2 * sq i_N1 - G1 * sq i_N2) + (G2 - G1) * (i_N1 * i_N2))
```

**Mathematical Statement**:
$$(G_1 + G_2)v = i_{N1} + i_{N2} \implies (i_{N2} - G_2 v) = -(i_{N1} - G_1 v) \;\land\; (G_1 + G_2)^2 v(i_{N1} - G_1 v) = (G_2 i_{N1}^2 - G_1 i_{N2}^2) + (G_2 - G_1)(i_{N1} i_{N2})$$

**How It Is Proved**: Proves current anti-symmetry from `(i_N1 - G1*v) + (i_N2 - G2*v) = (i_N1 + i_N2) - (G1 + G2)*v = 0` via `eq_neg_of_add_eq_zero`; then multiplies `(G1 + G2)*v = i_N1 + i_N2` by `(G1 + G2)*(i_N1 - G1*v) = G2*i_N1 - G1*i_N2` and regroups quadratic and bilinear noise products.

**Physical & Engineering Implications**: Eliminates the shared node voltage $v$ algebraically in a two-resistor parallel network to express instantaneous port power purely in terms of the two noise currents $i_{N1}, i_{N2}$.

### Theorem 39.66: `emergent_nyquist_two_temperature_heat_flow_second_law` (Lines `26383–26488`)

**Lean 4.15.0 Signature**:
```lean
theorem emergent_nyquist_two_temperature_heat_flow_second_law {Omega : Nat}
    {G1 G2 kB_T1 kB_T2 dt : F}
    (hG1 : (0 : F) < G1) (hG2 : (0 : F) < G2) (hdt : (0 : F) < dt)
    (p v i_N1 i_N2 : Fin Omega → F)
    (h_var1 : ensExpect p (fun s => sq (i_N1 s)) = (2 * G1 * kB_T1) / dt)
    (h_var2 : ensExpect p (fun s => sq (i_N2 s)) = (2 * G2 * kB_T2) / dt)
    (h_indep : ensExpect p (fun s => i_N1 s * i_N2 s) = 0)
    (h_kcl : ∀ s : Fin Omega, (G1 + G2) * v s = i_N1 s + i_N2 s) :
    let P_1_to_2 := ensExpect p (fun s => v s * (i_N1 s - G1 * v s))
    (ensExpect p (fun s => v s * (i_N2 s - G2 * v s)) = -P_1_to_2) ∧
    (P_1_to_2 = ((2 * (G1 * G2)) / (sq (G1 + G2) * dt)) * (kB_T1 - kB_T2)) ∧
    ((G1 + G2) * P_1_to_2 = ((2 * (G1 * G2)) / ((G1 + G2) * dt)) * (kB_T1 - kB_T2)) ∧
    (kB_T1 = kB_T2 → P_1_to_2 = 0) ∧
    (P_1_to_2 = 0 ↔ kB_T1 = kB_T2) ∧
    ((0 : F) < P_1_to_2 ↔ kB_T2 < kB_T1)
```

**Mathematical Statement**:
$$P_{1\to 2} = \frac{2 G_1 G_2}{(G_1 + G_2)^2 \Delta t}(k_B T_1 - k_B T_2), \qquad (P_{1\to 2} = 0 \iff k_B T_1 = k_B T_2), \qquad (0 < P_{1\to 2} \iff k_B T_2 < k_B T_1)$$

**How It Is Proved**: Takes ensemble expectation of `m39_two_resistor_samplewise_power`, substitutes Johnson-Nyquist variances `E[i_N1^2] = 2*G1*kB_T1/dt`, `E[i_N2^2] = 2*G2*kB_T2/dt`, and `E[i_N1*i_N2] = 0`, divides by `(G1 + G2)^2 > 0` via `m39_eq_of_mul_left_cancel`, and uses `h_coeff_pos > 0` to prove the detailed-balance and Second-Law biconditionals.

**Physical & Engineering Implications**: **Stochastic Second Law & No-Self-Rectification Theorem**: Proves that thermal agitation flows strictly from hotter to colder resistors ($T_1 > T_2 \iff P_{1\to 2} > 0$) and vanishes identically at isothermal equilibrium ($T_1 = T_2 \implies P_{1\to 2} = 0$), ruling out perpetual-motion energy harvesting from ambient equilibrium Johnson noise.

### Theorem 39.67: `emergent_nyquist_universal_matched_power_bound` (Lines `26499–26570`)

**Lean 4.15.0 Signature**:
```lean
theorem emergent_nyquist_universal_matched_power_bound {Omega : Nat}
    {G1 G2 kB_T1 kB_T2 dt : F}
    (hG1 : (0 : F) < G1) (hG2 : (0 : F) < G2) (hdt : (0 : F) < dt)
    (p v i_N1 i_N2 : Fin Omega → F)
    (h_var1 : ensExpect p (fun s => sq (i_N1 s)) = (2 * G1 * kB_T1) / dt)
    (h_var2 : ensExpect p (fun s => sq (i_N2 s)) = (2 * G2 * kB_T2) / dt)
    (h_indep : ensExpect p (fun s => i_N1 s * i_N2 s) = 0)
    (h_kcl : ∀ s : Fin Omega, (G1 + G2) * v s = i_N1 s + i_N2 s) :
    let P_1_to_2 := ensExpect p (fun s => v s * (i_N1 s - G1 * v s))
    (P_1_to_2 = ((4 * (G1 * G2)) / sq (G1 + G2)) * ((kB_T1 - kB_T2) / (2 * dt))) ∧
    (kB_T2 ≤ kB_T1 → P_1_to_2 ≤ (kB_T1 - kB_T2) / (2 * dt)) ∧
    (G1 = G2 → P_1_to_2 = (kB_T1 - kB_T2) / (2 * dt))
```

**Mathematical Statement**:
$$P_{1\to 2} = \frac{4 G_1 G_2}{(G_1 + G_2)^2}\cdot\frac{k_B T_1 - k_B T_2}{2\Delta t}, \qquad k_B T_2 \le k_B T_1 \implies P_{1\to 2} \le \frac{k_B T_1 - k_B T_2}{2\Delta t} \quad (\text{equality at } G_1 = G_2)$$

**How It Is Proved**: Factors the Fourier heat-transfer coefficient from `emergent_nyquist_two_temperature_heat_flow_second_law` via `m39_div_mul_div` and `m39_four_eq_two_mul_two`, proves `1 - 4*G1*G2/(G1+G2)^2 = (G1 - G2)^2/(G1+G2)^2 ≥ 0` using `m39_sq_sub_add_four_mul` to establish the upper bound for `kB_T2 ≤ kB_T1`, and substitutes `G1 = G2` to obtain exact cancellation `4*G2^2/(2*G2)^2 = 1`.

**Physical & Engineering Implications**: **Nyquist's 1928 Universal Conductance-Independent Thermal Power Law**: Under impedance matching $G_1 = G_2$, the maximum thermal noise power exchanged in bandwidth $\Delta f = 1/(2\Delta t)$ equals $k_B(T_1 - T_2)\Delta f$, **completely independent of the resistance value $R = 1/G$** — the classical circuit manifestation of the universal single-mode Landauer-Pendry quantum of thermal conductance!

### Theorem 39.68: `emergent_two_temperature_stochastic_clausius_entropy_production` (Lines `26581–26649`)

**Lean 4.15.0 Signature**:
```lean
theorem emergent_two_temperature_stochastic_clausius_entropy_production {Omega : Nat}
    {G1 G2 kB_T1 kB_T2 dt : F}
    (hG1 : (0 : F) < G1) (hG2 : (0 : F) < G2) (hdt : (0 : F) < dt)
    (hT1 : (0 : F) < kB_T1) (hT2 : (0 : F) < kB_T2)
    (p v i_N1 i_N2 : Fin Omega → F)
    (h_var1 : ensExpect p (fun s => sq (i_N1 s)) = (2 * G1 * kB_T1) / dt)
    (h_var2 : ensExpect p (fun s => sq (i_N2 s)) = (2 * G2 * kB_T2) / dt)
    (h_indep : ensExpect p (fun s => i_N1 s * i_N2 s) = 0)
    (h_kcl : ∀ s : Fin Omega, (G1 + G2) * v s = i_N1 s + i_N2 s) :
    let P_1_to_2 := ensExpect p (fun s => v s * (i_N1 s - G1 * v s))
    (P_1_to_2 / kB_T2 - P_1_to_2 / kB_T1 =
      ((2 * (G1 * G2)) / (sq (G1 + G2) * dt)) *
        (sq (kB_T1 - kB_T2) / (kB_T1 * kB_T2))) ∧
    ((0 : F) ≤ P_1_to_2 / kB_T2 - P_1_to_2 / kB_T1) ∧
    ((0 : F) < P_1_to_2 / kB_T2 - P_1_to_2 / kB_T1 ↔ kB_T1 ≠ kB_T2)
```

**Mathematical Statement**:
$$\dot{S}_{\text{Clausius}} := \frac{P_{1\to 2}}{k_B T_2} - \frac{P_{1\to 2}}{k_B T_1} = \frac{2 G_1 G_2}{(G_1 + G_2)^2 \Delta t}\cdot\frac{(k_B T_1 - k_B T_2)^2}{k_B T_1 \cdot k_B T_2} \ge 0, \qquad \big(0 < \dot{S}_{\text{Clausius}} \iff k_B T_1 \neq k_B T_2\big)$$

**How It Is Proved**: Factors `P_1_to_2 * (inv kB_T2 - inv kB_T1)`, combines `inv kB_T2 - inv kB_T1 = (kB_T1 - kB_T2)/(kB_T1 * kB_T2)` by clearing `kB_T1 * kB_T2 > 0`, substitutes `P_1_to_2` from `emergent_nyquist_two_temperature_heat_flow_second_law` to form `sq (kB_T1 - kB_T2)`, and deduces `≥ 0` and strict `> 0 ↔ kB_T1 ≠ kB_T2` from `sq_pos_of_ne_zero`.

**Physical & Engineering Implications**: Unifies electrical circuit noise theory with irreversible Clausius thermodynamics: radiative Johnson-Nyquist heat exchange across unequal temperatures generates strictly positive macroscopic entropy proportional to $(T_1 - T_2)^2 / (T_1 T_2)$, vanishing if and only if thermal equilibrium $T_1 = T_2$ holds.