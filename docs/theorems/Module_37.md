# Module 37: Emergent Foster's 1924 Reactance Theorem, Stored-Energy Reactance-Slope Lower Bound, & Complex-Free Quadrature Brune Positive-Real Graph Admittance

## Visual Proof & Implication Series (Module 37)

### 1. Labeled Educational Infographic — Foster Reactance Synthesis, Manley-Rowe, Kron Schur Metric & 16-Domain OmniPhysical Unification (Modules 37–48)
![Module 37 Educational Infographic](../../graphics/infographic_12_foster_kron_omniphysical_m37_m48.jpg)

### 2. Three-Panel Quantitative Step-by-Step Proof & Implication Storyboard
![Module 37 3-Panel Visual Proof Storyboard](../../graphics/proof_series_m37.png)

### 3. Physical Domain & Hardware Architecture Plate
![Module 37 Physical Architecture Plate](../../graphics/m37_46_foster_manley_rowe_symplectic_bragg.jpg)

> **Lean 4.15.0 Module Source**: [`lean/modules/Module_37_Emergent_Foster_s_Reactance_Theorem_Stored_Energ.lean`](../../lean/modules/Module_37_Emergent_Foster_s_Reactance_Theorem_Stored_Energ.lean) (1,262 lines, **33 machine-verified theorems**, `0 sorryAx`, `0 Classical.choice`)


- **Source File**: `axiomatic_circuits.lean` (Lines `21960–23221`, `section FosterReactanceAndBrunePositiveRealModule`)
- **Axiomatic Purity**: 100% Stock Lean 4.15.0 (`OrderedField F`), zero Mathlib imports, zero `sorry`, zero `Classical.choice`, zero complex-number (`ℂ`) or differential-calculus axioms.
- **Declarations Documented**: **38 total** (`0` structures, `5` definitions, `33` theorems — 100% coverage).

![Wave Synthesis & Parametric Mixing](../../graphics/fig_06_heaviside_waveguide_rotating_field.jpg)

## Intuitive Visual Walkthrough

Classical network synthesis (Ronald M. Foster, 1924; Otto Brune, 1931) relies heavily on complex-analytic contour integration, Cauchy-Riemann derivatives along the $j\omega$ axis, and complex Poynting vector algebra. Module 37 reconstructs the entire Foster-Brune reactance and positive-real synthesis edifice **purely over an arbitrary `OrderedField F`** without ever introducing $\sqrt{-1}$, limits, or derivatives:

1. **Calculus-Free Foster Secant Factorization & Strict Monotonicity ($dX/d\omega > 0$)**: A canonical lossless one-port Foster network consists of a series inductor-capacitor branch $L_0 \omega - C_0^{-1}/\omega$ in series with $N$ parallel $LC$ resonant tanks $X_k(\omega) = \frac{2 \alpha_k \omega}{\omega_{\text{res},k}^2 - \omega^2}$. Instead of differentiating $X(\omega)$, `emergent_foster_secant_slope_identity` factors the exact finite difference $X(\omega_2) - X(\omega_1)$ for any two distinct frequencies $\omega_1, \omega_2 \neq 0$ into $(\omega_2 - \omega_1)$ times a symmetric rational secant kernel. Whenever $\omega_1 < \omega_2$ lie in the same pole-free interval — encoded algebraically by $0 < (\omega_{\text{res},k}^2 - \omega_1^2)(\omega_{\text{res},k}^2 - \omega_2^2)$ for every tank $k$ — every summand of that kernel is non-negative and at least one active element makes it strictly positive, yielding Foster's 1924 strict monotonicity theorem $X(\omega_1) < X(\omega_2)$ (`emergent_foster_reactance_strict_increasing`).
2. **Constructive Pole-Zero Alternation**: Because $X(\omega)$ increases strictly on every pole-free interval, it can cross zero at most once between adjacent poles. Conversely, given any two distinct positive zeros $0 < z_1 < z_2$ with $X(z_1) = X(z_2) = 0$, the constructive `Fin N` trichotomy lemma `m37_fin_all_pos_or_exists_nonpos` (which uses `OrderedField.lt_trichotomy` with zero `Classical.choice` and zero `[DecidableRel]`) exhibits an explicit resonant tank index $k_0$ whose pole $\omega_{\text{res},k_0}^2$ lies strictly between $z_1^2$ and $z_2^2$ (`emergent_foster_pole_zero_alternation`).
3. **Stronger Stored-Energy Slope Lower Bound ($|X(\omega)/\omega| \le dX/d\omega$)**: Setting $\omega_1 = \omega_2 = \omega > 0$ in the secant kernel defines the algebraic slope functional `fosterReactanceSlope` ($dX/d\omega$). By taking the sum and difference of $dX/d\omega$ against the secant ratio $X(\omega)/\omega$, `emergent_foster_slope_exceeds_abs_secant` and `emergent_foster_absF_reactance_over_freq_le_slope` prove that $dX/d\omega - X(\omega)/\omega$ isolates pure electric stored energy while $dX/d\omega + X(\omega)/\omega$ isolates pure magnetic stored energy. Consequently, passive networks obey not merely $dX/d\omega > 0$, but the **strictly stronger** bound $|X(\omega)/\omega| \le dX/d\omega$ (strict whenever both inductive and capacitive energy storage are active) — explaining why passive reactive elements cannot emulate broadband negative-slope dispersion without active power injection.
4. **Quadrature `discrete_green_gauss` Brune Positive-Real Synthesis & Rayleigh Resonance**: Arbitrary sinusoidal steady-state RLC networks on a directed graph `G : CircuitGraph V E` are represented via real cosine/sine quadrature node potentials $(\phi_c, \phi_s)$ and branch currents $(i_c, i_s)$. Four applications of the topological `discrete_green_gauss` identity (`dot phi (divergence G i) = dot (coboundary G phi) i`) simultaneously prove Brune's positive-real driving-point conductance $G_{\text{in}} \ge 0$, the reactive power balance $Q_{\text{reac}} = 4\omega(W_{\text{mag,avg}} - W_{\text{elec,avg}})$, Rayleigh's resonant frequency quotient $\omega^2 = \frac{\sum_e \Gamma_{L,e}(v_{c,e}^2 + v_{s,e}^2)}{\sum_e C_e(v_{c,e}^2 + v_{s,e}^2)}$ at reactive equilibrium $W_{\text{mag,avg}} = W_{\text{elec,avg}}$, and exact inversion of a lossless parallel $(C_{\text{tank}}, \Gamma_{L,\text{tank}})$ quadrature branch back into `fosterTankReactance`.

```mermaid
flowchart TD
    A["Canonical N-Tank Foster Reactance X(w) (Series L0, C0_inv + Parallel LC Tanks)"] --> B["Exact Secant Factorization: X(w2) - X(w1) = (w2 - w1) * SecantKernel(w1, w2)"]
    B --> C["Foster 1924 Strict Monotonicity: 0 < w1 < w2 on Pole-Free Interval => X(w1) < X(w2)"]
    B --> D["Diagonal Evaluation (w1 = w2 = w): Algebraic Slope Functional dX/dw"]
    C --> E["Constructive Pole-Zero Alternation: z1^2 < w_res_sq(k0) < z2^2 via lt_trichotomy"]
    D --> F["Electric & Magnetic Energy Split: dX/dw - X/w >= 0 and dX/dw + X/w >= 0"]
    F --> G["Stronger Stored-Energy Bound: |X(w) / w| <= dX/dw (Strict when L & C Active)"]
    H["Directed RLC Graph G with Real Quadrature Potentials (phi_c, phi_s)"] --> I["4x discrete_green_gauss Topological Adjoint Identities"]
    I --> J["Brune 1931 Driving-Point Admittance: G_in >= 0 & B_in = 4w(W_elec - W_mag)/|V_port|^2"]
    I --> K["Rayleigh Resonance Quotient: Q_reac = 0 <=> W_mag = W_elec => w^2 = Sum(Gamma_L |v|^2) / Sum(C |v|^2)"]
    J --> L["Lossless Parallel LC Tank Admittance Inversion => Synthesizes Exact fosterTankReactance"]
    L --> A
```

## Structures & Definitions


### 1. `fosterTankReactance` (`def`, Lines `21968–21969`)

```lean
def fosterTankReactance (alpha w_res_sq w : F) : F :=
  (2 * alpha * w) / (w_res_sq - sq w)
```

**Mathematical Formulation**:
$$X_{\text{tank}}(\alpha, \omega_{\text{res}}^2, \omega) = \frac{2 \alpha \omega}{\omega_{\text{res}}^2 - \omega^2}$$

**Physical & Circuit Role**: Defines the real driving-point reactance of a single lossless parallel $LC$ resonant tank in Foster's first canonical partial-fraction expansion, parameterized by residue weight $\alpha = 1/(2C_{\text{tank}})$ and squared resonant frequency $\omega_{\text{res}}^2 = \Gamma_{L,\text{tank}}/C_{\text{tank}}$ so no square roots or complex numbers are required.

### 2. `fosterTotalReactance` (`def`, Lines `21973–21975`)

```lean
def fosterTotalReactance (N : Nat) (L0 C0_inv : F) (alpha w_res_sq : Fin N → F) (w : F) : F :=
  (L0 * w - C0_inv / w) +
    finSum N (fun k => fosterTankReactance (alpha k) (w_res_sq k) w)
```

**Mathematical Formulation**:
$$X(\omega) = \left(L_0 \omega - \frac{C_0^{-1}}{\omega}\right) + \sum_{k=0}^{N-1} \frac{2 \alpha_k \omega}{\omega_{\text{res},k}^2 - \omega^2}$$

**Physical & Circuit Role**: Defines the total driving-point reactance of an $N$-tank canonical Foster I lossless one-port network combining high-frequency series inductance $L_0$, DC series elastance $C_0^{-1}$, and $N$ finite-pole parallel $LC$ tanks.

### 3. `fosterReactanceSlope` (`def`, Lines `21979–21981`)

```lean
def fosterReactanceSlope (N : Nat) (L0 C0_inv : F) (alpha w_res_sq : Fin N → F) (w : F) : F :=
  (L0 + C0_inv / sq w) +
    finSum N (fun k => (2 * alpha k * (w_res_sq k + sq w)) / sq (w_res_sq k - sq w))
```

**Mathematical Formulation**:
$$\frac{dX}{d\omega}(\omega) := \left(L_0 + \frac{C_0^{-1}}{\omega^2}\right) + \sum_{k=0}^{N-1} \frac{2 \alpha_k (\omega_{\text{res},k}^2 + \omega^2)}{(\omega_{\text{res},k}^2 - \omega^2)^2}$$

**Physical & Circuit Role**: Defines the exact calculus-free reactance frequency-slope functional obtained by evaluating the two-point secant slope kernel of `fosterTotalReactance` along the diagonal $\omega_1 = \omega_2 = \omega$.

### 4. `bruneQuadratureAvgMagEnergy` (`def`, Lines `21986–21987`)

```lean
def bruneQuadratureAvgMagEnergy {E : Nat} (Gamma_L v_c v_s : Fin E → F) (w : F) : F :=
  finSum E (fun e => ((Gamma_L e / sq w) * (sq (v_c e) + sq (v_s e))) / 4)
```

**Mathematical Formulation**:
$$W_{\text{mag,avg}} = \sum_{e=0}^{E-1} \frac{(\Gamma_{L,e} / \omega^2)\,\left(v_{c,e}^2 + v_{s,e}^2\right)}{4}$$

**Physical & Circuit Role**: Defines the cycle-averaged magnetic energy stored across all inductive graph branches (with inverse inductance $\Gamma_{L,e} = 1/L_e$) under sinusoidal steady-state cosine/sine quadrature branch voltages $(v_{c,e}, v_{s,e})$ at radian frequency $\omega$.

### 5. `bruneQuadratureAvgElecEnergy` (`def`, Lines `21992–21993`)

```lean
def bruneQuadratureAvgElecEnergy {E : Nat} (C_e v_c v_s : Fin E → F) : F :=
  finSum E (fun e => (C_e e * (sq (v_c e) + sq (v_s e))) / 4)
```

**Mathematical Formulation**:
$$W_{\text{elec,avg}} = \sum_{e=0}^{E-1} \frac{C_e\,\left(v_{c,e}^2 + v_{s,e}^2\right)}{4}$$

**Physical & Circuit Role**: Defines the cycle-averaged electric energy stored across all capacitive graph branches $C_e$ under sinusoidal steady-state cosine/sine quadrature branch voltages $(v_{c,e}, v_{s,e})$.

## Complete Theorem Reference (100% Coverage — All 33 Theorems)

### Theorem 37.1: `m37_two_mul` (Lines `21996–21998`)

**Lean 4.15.0 Signature**:
```lean
theorem m37_two_mul (a : F) : (2 : F) * a = a + a
```

**Mathematical Statement**:
$$\forall a \in F,\quad 2 \cdot a = a + a$$

**How It Is Proved**: Unfolds the numeral `(2 : F)` as `1 + 1` via `show (1 + 1) * a = a + a`, then applies right distributivity `add_mul` and multiplicative identity `one_mul`.

**Physical & Engineering Implications**: Provides the elementary doubling rewrite over `OrderedField F` used to combine symmetric electric and magnetic stored-energy terms without ring automation tactics.

### Theorem 37.2: `m37_two_mul_two` (Lines `22001–22004`)

**Lean 4.15.0 Signature**:
```lean
theorem m37_two_mul_two : (2 : F) * 2 = 4
```

**Mathematical Statement**:
$$(2 : F) \cdot 2 = 4$$

**How It Is Proved**: Unfolds the second `2` as `1 + 1` and `(4 : F)` as `(1 + 1) + (1 + 1)`, distributes via `mul_add` and `mul_one`, and closes by definitional reflexivity `rfl`.

**Physical & Engineering Implications**: Connects the factor $2$ in Foster tank residues $2\alpha_k$ to the factor $4$ in cycle-averaged quadrature energy scaling $4\omega(W_{\text{mag,avg}} - W_{\text{elec,avg}})$.

### Theorem 37.3: `m37_inv_mul` (Lines `22007–22015`)

**Lean 4.15.0 Signature**:
```lean
theorem m37_inv_mul {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    inv (a * b) = inv a * inv b
```

**Mathematical Statement**:
$$a \neq 0 \;\land\; b \neq 0 \implies (a \cdot b)^{-1} = a^{-1} \cdot b^{-1}$$

**How It Is Proved**: Establishes `a * b ≠ 0` via `mul_ne_zero`, applies right multiplicative cancellation `eq_of_mul_right_cancel hab`, and chains `inv_mul_cancel` with `mul_mul_mul_comm` so both sides multiply `(a * b)` to `1`.

**Physical & Engineering Implications**: Enables exact algebraic manipulation of product denominators $(\omega_1 \omega_2)^{-1}$ and $((\omega_{\text{res}}^2 - \omega_1^2)(\omega_{\text{res}}^2 - \omega_2^2))^{-1}$ in multi-pole reactance synthesis.

### Theorem 37.4: `m37_add_div` (Lines `22018–22019`)

**Lean 4.15.0 Signature**:
```lean
theorem m37_add_div (a b c : F) : a / c + b / c = (a + b) / c
```

**Mathematical Statement**:
$$\forall a, b, c \in F,\quad \frac{a}{c} + \frac{b}{c} = \frac{a + b}{c}$$

**How It Is Proved**: Rewrites division as multiplication by `inv c` via `div_eq_mul_inv`, factors `(a + b) * inv c` using `← add_mul`, and folds back into division.

**Physical & Engineering Implications**: Combines rational admittance and reactance terms sharing common resonant-detuning denominators.

### Theorem 37.5: `m37_sub_div` (Lines `22022–22023`)

**Lean 4.15.0 Signature**:
```lean
theorem m37_sub_div (a b c : F) : a / c - b / c = (a - b) / c
```

**Mathematical Statement**:
$$\forall a, b, c \in F,\quad \frac{a}{c} - \frac{b}{c} = \frac{a - b}{c}$$

**How It Is Proved**: Rewrites both quotients via `div_eq_mul_inv`, factors `(a - b) * inv c` using `← sub_mul`, and restores division notation.

**Physical & Engineering Implications**: Supports subtraction of Foster slope and secant fractions over shared squared detuning denominators $(\omega_{\text{res},k}^2 - \omega^2)^2$.

### Theorem 37.6: `m37_finSum_div` (Lines `22026–22034`)

**Lean 4.15.0 Signature**:
```lean
theorem m37_finSum_div : ∀ (n : Nat) (f : Fin n → F) (c : F),
    finSum n f / c = finSum n (fun i => f i / c)
```

**Mathematical Statement**:
$$\forall n \in \mathbb{N},\; \forall f : \mathrm{Fin}\,n \to F,\; \forall c \in F,\quad \frac{\sum_{i < n} f(i)}{c} = \sum_{i < n} \frac{f(i)}{c}$$

**How It Is Proved**: Proceeds by structural recursion on `n`: the base case `0` simplifies `0 / c = 0` via `div_eq_mul_inv` and `zero_mul`, while the inductive step `n + 1` splits off `lastFin n` using `← m37_add_div` and applies the induction hypothesis.

**Physical & Engineering Implications**: Allows frequency division $X(\omega)/\omega$ to distribute term-by-term across an arbitrary $N$-tank parallel $LC$ Foster cascade.

### Theorem 37.7: `m37_div_mul_div` (Lines `22037–22040`)

**Lean 4.15.0 Signature**:
```lean
theorem m37_div_mul_div (a b c d : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d)
```

**Mathematical Statement**:
$$b \neq 0 \;\land\; d \neq 0 \implies \left(\frac{a}{b}\right)\left(\frac{c}{d}\right) = \frac{a \cdot c}{b \cdot d}$$

**How It Is Proved**: Converts divisions to reciprocals with `div_eq_mul_inv`, permutes factors via `mul_mul_mul_comm`, and merges `inv b * inv d` into `inv (b * d)` using `← m37_inv_mul`.

**Physical & Engineering Implications**: Multiplies reactance and susceptance rational functions cleanly when proving $X_{\text{tank}}(\omega) \cdot B_{\text{net}}(\omega) = 1$ in parallel $LC$ tank synthesis.

### Theorem 37.8: `m37_div_self` (Lines `22043–22044`)

**Lean 4.15.0 Signature**:
```lean
theorem m37_div_self {a : F} (ha : a ≠ 0) : a / a = 1
```

**Mathematical Statement**:
$$a \neq 0 \implies \frac{a}{a} = 1$$

**How It Is Proved**: Rewrites `a / a` as `a * inv a` via `div_eq_mul_inv` and cancels with `mul_inv_cancel ha`.

**Physical & Engineering Implications**: Normalizes non-zero detuning factors $D\omega / (D\omega) = 1$ away from resonant poles.

### Theorem 37.9: `m37_div_nonneg` (Lines `22047–22050`)

**Lean 4.15.0 Signature**:
```lean
theorem m37_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) :
    (0 : F) ≤ a / b
```

**Mathematical Statement**:
$$0 \le a \;\land\; 0 < b \implies 0 \le \frac{a}{b}$$

**How It Is Proved**: Rewrites `a / b` as `a * inv b` and applies `mul_nonneg` to `ha` and `le_of_lt (inv_pos hb)`.

**Physical & Engineering Implications**: Certifies non-negativity of individual tank energy densities, Foster slope terms, and Brune driving-point conductances.

### Theorem 37.10: `m37_ne_zero_of_mul_pos` (Lines `22053–22060`)

**Lean 4.15.0 Signature**:
```lean
theorem m37_ne_zero_of_mul_pos {a b : F} (h : (0 : F) < a * b) : a ≠ 0 ∧ b ≠ 0
```

**Mathematical Statement**:
$$0 < a \cdot b \implies a \neq 0 \;\land\; b \neq 0$$

**How It Is Proved**: Splits the conjunction and refutes `a = 0` (respectively `b = 0`) by substituting into `0 < a * b`, simplifying to `0 < 0` via `zero_mul` (`mul_zero`), and invoking `OrderedField.lt_irrefl 0`.

**Physical & Engineering Implications**: Extracts individual pole-avoidance conditions $\omega_{\text{res},k}^2 - \omega_1^2 \neq 0$ and $\omega_{\text{res},k}^2 - \omega_2^2 \neq 0$ directly from the same-branch sign condition $0 < (\omega_{\text{res},k}^2 - \omega_1^2)(\omega_{\text{res},k}^2 - \omega_2^2)$.

### Theorem 37.11: `m37_sub_sub_eq_sub_add_sub` (Lines `22063–22071`)

**Lean 4.15.0 Signature**:
```lean
theorem m37_sub_sub_eq_sub_add_sub (a d b c : F) :
    (a - d) - (b - c) = (a - b) + (c - d)
```

**Mathematical Statement**:
$$(a - d) - (b - c) = (a - b) + (c - d)$$

**How It Is Proved**: Expands subtractions into `add` and `neg` via `sub_eq_add_neg`, distributes negation with `neg_add` and `neg_neg`, permutes the four summands via `add_add_add_comm`, and folds back into `(a - b) + (c - d)`.

**Physical & Engineering Implications**: Separates inductive differences $L_0 \omega_2 - L_0 \omega_1$ from capacitive differences $C_0^{-1}/\omega_1 - C_0^{-1}/\omega_2$ in secant-slope derivations.

### Theorem 37.12: `m37_sum_add_diff` (Lines `22074–22080`)

**Lean 4.15.0 Signature**:
```lean
theorem m37_sum_add_diff (a b : F) : (a + b) + (a - b) = 2 * a
```

**Mathematical Statement**:
$$(a + b) + (a - b) = 2 \cdot a$$

**How It Is Proved**: Rewrites `a - b` as `a + (-b)`, regroups via `add_add_add_comm` to cancel `b + (-b) = 0` with `add_neg_cancel`, and folds `a + a` into `2 * a` via `(m37_two_mul a).symm`.

**Physical & Engineering Implications**: Isolates the pure magnetic/inductive component $2 L_0$ and $4\alpha_k \omega_{\text{res},k}^2$ when adding $dX/d\omega + X(\omega)/\omega$.

### Theorem 37.13: `m37_sum_sub_diff` (Lines `22083–22090`)

**Lean 4.15.0 Signature**:
```lean
theorem m37_sum_sub_diff (a b : F) : (a + b) - (a - b) = 2 * b
```

**Mathematical Statement**:
$$(a + b) - (a - b) = 2 \cdot b$$

**How It Is Proved**: Expands subtractions, distributes negation across `-(a + (-b)) = (-a) + b`, cancels `a + (-a) = 0` via `add_add_add_comm` and `add_neg_cancel`, and folds `b + b = 2 * b`.

**Physical & Engineering Implications**: Isolates the pure electric/capacitive component $2 C_0^{-1}/\omega^2$ and $4\alpha_k \omega^2$ when subtracting $dX/d\omega - X(\omega)/\omega$.

### Theorem 37.14: `m37_foster_series_secant_diff` (Lines `22093–22120`)

**Lean 4.15.0 Signature**:
```lean
theorem m37_foster_series_secant_diff
    (L0 C0_inv : F) {w1 w2 : F} (hw1 : w1 ≠ 0) (hw2 : w2 ≠ 0) :
    (L0 * w2 - C0_inv / w2) - (L0 * w1 - C0_inv / w1) =
      (w2 - w1) * (L0 + C0_inv / (w1 * w2))
```

**Mathematical Statement**:
$$\omega_1 \neq 0 \;\land\; \omega_2 \neq 0 \implies \left(L_0 \omega_2 - \frac{C_0^{-1}}{\omega_2}\right) - \left(L_0 \omega_1 - \frac{C_0^{-1}}{\omega_1}\right) = (\omega_2 - \omega_1)\left(L_0 + \frac{C_0^{-1}}{\omega_1 \omega_2}\right)$$

**How It Is Proved**: Clears the product denominator `w1 * w2 ≠ 0` on the capacitive difference using `eq_of_mul_right_cancel` and `div_mul_cancel`, combines with `L0 * w2 - L0 * w1 = (w2 - w1) * L0` via `m37_sub_sub_eq_sub_add_sub`, and factors out `(w2 - w1)`.

**Physical & Engineering Implications**: Establishes the exact finite-step frequency difference of a series $LC$ branch without taking $\omega_2 \to \omega_1$ limits.

### Theorem 37.15: `m37_foster_tank_secant_diff` (Lines `22123–22178`)

**Lean 4.15.0 Signature**:
```lean
theorem m37_foster_tank_secant_diff
    (alpha w_res_sq : F) {w1 w2 : F}
    (hp1 : w_res_sq - sq w1 ≠ 0) (hp2 : w_res_sq - sq w2 ≠ 0) :
    fosterTankReactance alpha w_res_sq w2 - fosterTankReactance alpha w_res_sq w1 =
      (w2 - w1) * ((2 * alpha * (w_res_sq + w1 * w2)) /
        ((w_res_sq - sq w1) * (w_res_sq - sq w2)))
```

**Mathematical Statement**:
$$D_1 \neq 0 \;\land\; D_2 \neq 0 \implies \frac{2 \alpha \omega_2}{D_2} - \frac{2 \alpha \omega_1}{D_1} = (\omega_2 - \omega_1)\,\frac{2 \alpha (\omega_{\text{res}}^2 + \omega_1 \omega_2)}{D_1 D_2},\quad D_i := \omega_{\text{res}}^2 - \omega_i^2$$

**How It Is Proved**: Unfolds `fosterTankReactance`, clears the non-zero denominator `D1 * D2` via `eq_of_mul_right_cancel`, proves the core numerator identity `w2 * (w_res_sq - w1^2) - w1 * (w_res_sq - w2^2) = (w2 - w1) * (w_res_sq + w1 * w2)` using `m37_sub_sub_eq_sub_add_sub`, and matches both cleared sides.

**Physical & Engineering Implications**: Demonstrates algebraically why a lossless parallel $LC$ tank exhibits positive frequency dispersion on both the inductive ($\omega < \omega_{\text{res}}$) and capacitive ($\omega > \omega_{\text{res}}$) sides of resonance.

### Theorem 37.16: `emergent_foster_secant_slope_identity` (Lines `22186–22235`)

**Lean 4.15.0 Signature**:
```lean
theorem emergent_foster_secant_slope_identity
    (N : Nat) (L0 C0_inv : F) (alpha w_res_sq : Fin N → F) {w1 w2 : F}
    (hw1 : w1 ≠ 0) (hw2 : w2 ≠ 0)
    (hp1 : ∀ k : Fin N, w_res_sq k - sq w1 ≠ 0)
    (hp2 : ∀ k : Fin N, w_res_sq k - sq w2 ≠ 0) :
    fosterTotalReactance N L0 C0_inv alpha w_res_sq w2 -
      fosterTotalReactance N L0 C0_inv alpha w_res_sq w1 =
    (w2 - w1) * ((L0 + C0_inv / (w1 * w2)) +
      finSum N (fun k =>
        (2 * alpha k * (w_res_sq k + w1 * w2)) /
          ((w_res_sq k - sq w1) * (w_res_sq k - sq w2))))
```

**Mathematical Statement**:
$$X(\omega_2) - X(\omega_1) = (\omega_2 - \omega_1)\left[\left(L_0 + \frac{C_0^{-1}}{\omega_1 \omega_2}\right) + \sum_{k=0}^{N-1} \frac{2 \alpha_k (\omega_{\text{res},k}^2 + \omega_1 \omega_2)}{(\omega_{\text{res},k}^2 - \omega_1^2)(\omega_{\text{res},k}^2 - \omega_2^2)}\right]$$

**How It Is Proved**: Unfolds `fosterTotalReactance`, regroups the series branch difference and `finSum` tank differences via `sub_add_sub_comm` and `finSum_sub`, rewrites each tank difference with `m37_foster_tank_secant_diff` and the series difference with `m37_foster_series_secant_diff`, and factors out `(w2 - w1)` using `mul_finSum` and `mul_add`.

**Physical & Engineering Implications**: Replaces differential calculus in passive filter theory with an exact two-frequency algebraic identity valid over any ordered field (including $\mathbb{Q}$ for exact symbolic verification).

### Theorem 37.17: `emergent_foster_reactance_strict_increasing` (Lines `22244–22294`)

**Lean 4.15.0 Signature**:
```lean
theorem emergent_foster_reactance_strict_increasing
    (N : Nat) (L0 C0_inv : F) (alpha w_res_sq : Fin N → F) {w1 w2 : F}
    (hw1 : (0 : F) < w1)
    (h12 : w1 < w2)
    (hpole : ∀ k : Fin N, (0 : F) < (w_res_sq k - sq w1) * (w_res_sq k - sq w2))
    (hL0 : (0 : F) ≤ L0)
    (hC0 : (0 : F) ≤ C0_inv)
    (halpha : ∀ k : Fin N, (0 : F) ≤ alpha k)
    (hw_res : ∀ k : Fin N, (0 : F) < w_res_sq k)
    (h_active : (0 : F) < L0 ∨ (0 : F) < C0_inv ∨ ∃ k0 : Fin N, (0 : F) < alpha k0) :
    fosterTotalReactance N L0 C0_inv alpha w_res_sq w1 <
      fosterTotalReactance N L0 C0_inv alpha w_res_sq w2
```

**Mathematical Statement**:
$$0 < \omega_1 < \omega_2 \;\land\; \forall k,\; 0 < (\omega_{\text{res},k}^2 - \omega_1^2)(\omega_{\text{res},k}^2 - \omega_2^2) \implies X(\omega_1) < X(\omega_2)$$

**How It Is Proved**: Extracts pole non-vanishing at `w1` and `w2` from `hpole` via `m37_ne_zero_of_mul_pos`, rewrites `X(w2) - X(w1)` via `emergent_foster_secant_slope_identity`, shows every series and tank secant summand is non-negative (`m37_div_nonneg`, `finSum_nonneg`), and case-splits on `h_active` (`0 < L0 ∨ 0 < C0_inv ∨ ∃ k0, 0 < alpha k0`) using `finSum_pos_of_pos_at` to prove the secant slope factor is strictly positive.

**Physical & Engineering Implications**: **Foster's 1924 Reactance Theorem**: Any non-trivial lossless passive one-port has strictly increasing reactance on every pole-free positive frequency interval. True broadband 'non-Foster' negative-reactance-slope matching networks ($dX/d\omega < 0$, e.g., for electrically small antennas beyond the Chu-Wheeler limit) are impossible using passive $LC$ components alone.

### Theorem 37.18: `m37_sq_lt_sq` (Lines `22297–22302`)

**Lean 4.15.0 Signature**:
```lean
theorem m37_sq_lt_sq {a b : F} (ha : (0 : F) < a) (hab : a < b) : sq a < sq b
```

**Mathematical Statement**:
$$0 < a < b \implies a^2 < b^2$$

**How It Is Proved**: Unfolds `sq` and chains `a * a < b * a` (`mul_lt_mul_of_pos_left`) with `b * a < b * b` (`mul_lt_mul_of_pos_right`) via `OrderedField.lt_trans`.

**Physical & Engineering Implications**: Translates strict ordering of positive resonant zeros $0 < z_1 < z_2$ to strict ordering of squared frequencies $z_1^2 < z_2^2$.

### Theorem 37.19: `m37_between_of_mul_sub_nonpos` (Lines `22306–22339`)

**Lean 4.15.0 Signature**:
```lean
theorem m37_between_of_mul_sub_nonpos {p x y : F}
    (hxy : x < y)
    (hprod : (p - x) * (p - y) ≤ 0)
    (hpx : p - x ≠ 0)
    (hpy : p - y ≠ 0) :
    x < p ∧ p < y
```

**Mathematical Statement**:
$$x < y \;\land\; (p - x)(p - y) \le 0 \;\land\; p - x \neq 0 \;\land\; p - y \neq 0 \implies x < p < y$$

**How It Is Proved**: Performs constructive trichotomy (`OrderedField.lt_trichotomy`) on `(x, p)` and `(p, y)`: equality cases contradict `hpx` and `hpy`, while outer cases `p < x < y` or `x < y < p` force `(p - x)*(p - y) > 0` (using `neg_mul_neg` when both factors are negative), contradicting `hprod`.

**Physical & Engineering Implications**: Pinpoints a resonant pole $p = \omega_{\text{res},k_0}^2$ strictly inside $(z_1^2, z_2^2)$ whenever $(p - z_1^2)(p - z_2^2) \le 0$.

### Theorem 37.20: `m37_fin_all_pos_or_exists_nonpos` (Lines `22343–22375`)

**Lean 4.15.0 Signature**:
```lean
theorem m37_fin_all_pos_or_exists_nonpos :
    ∀ (n : Nat) (f : Fin n → F),
      (∀ k : Fin n, (0 : F) < f k) ∨ (∃ k0 : Fin n, f k0 ≤ 0)
```

**Mathematical Statement**:
$$\forall n \in \mathbb{N},\; \forall f : \mathrm{Fin}\,n \to F,\quad \left(\forall k,\; 0 < f(k)\right) \;\lor\; \left(\exists k_0,\; f(k_0) \le 0\right)$$

**How It Is Proved**: Inducts structurally on `n`: for `n = 0` the universal branch holds vacuously; for `n + 1`, combines the inductive dichotomy on `castSuccFin` with `OrderedField.lt_trichotomy 0 (f (lastFin n))` without invoking `Classical.em` or `[DecidableRel]`.

**Physical & Engineering Implications**: Enables 100% constructive pole-finding across finite $N$-resonator filter banks over arbitrary ordered fields.

### Theorem 37.21: `emergent_foster_pole_zero_alternation` (Lines `22388–22439`)

**Lean 4.15.0 Signature**:
```lean
theorem emergent_foster_pole_zero_alternation
    (N : Nat) (L0 C0_inv : F) (alpha w_res_sq : Fin N → F)
    (hL0 : (0 : F) ≤ L0)
    (hC0 : (0 : F) ≤ C0_inv)
    (halpha : ∀ k : Fin N, (0 : F) ≤ alpha k)
    (hw_res : ∀ k : Fin N, (0 : F) < w_res_sq k)
    (h_active : (0 : F) < L0 ∨ (0 : F) < C0_inv ∨ ∃ k0 : Fin N, (0 : F) < alpha k0) :
    (∀ z1 z2 : F,
      (0 : F) < z1 → (0 : F) < z2 →
      (∀ k : Fin N, (0 : F) < (w_res_sq k - sq z1) * (w_res_sq k - sq z2)) →
      fosterTotalReactance N L0 C0_inv alpha w_res_sq z1 = 0 →
      fosterTotalReactance N L0 C0_inv alpha w_res_sq z2 = 0 →
      z1 = z2) ∧
    (∀ z1 z2 : F,
      (0 : F) < z1 → z1 < z2 →
      (∀ k : Fin N, w_res_sq k - sq z1 ≠ 0) →
      (∀ k : Fin N, w_res_sq k - sq z2 ≠ 0) →
      fosterTotalReactance N L0 C0_inv alpha w_res_sq z1 = 0 →
      fosterTotalReactance N L0 C0_inv alpha w_res_sq z2 = 0 →
      ∃ k0 : Fin N, sq z1 < w_res_sq k0 ∧ w_res_sq k0 < sq z2)
```

**Mathematical Statement**:
$$\text{(1) Pole-free interval} \implies (X(z_1)=0 \land X(z_2)=0 \implies z_1 = z_2);\qquad \text{(2) } 0 < z_1 < z_2 \land X(z_1)=X(z_2)=0 \implies \exists k_0,\; z_1^2 < \omega_{\text{res},k_0}^2 < z_2^2$$

**How It Is Proved**: For (1), applies `OrderedField.lt_trichotomy z1 z2` and refutes `z1 < z2` and `z2 < z1` using `emergent_foster_reactance_strict_increasing` (which would yield `0 < 0`). For (2), applies `m37_fin_all_pos_or_exists_nonpos` to `k ↦ (w_res_sq k - z1^2)*(w_res_sq k - z2^2)`: if all tanks were positive, strict monotonicity would contradict `X(z1) = X(z2) = 0`; hence some tank `k0` is non-positive, and `m37_between_of_mul_sub_nonpos` plus `m37_sq_lt_sq` yields `z1^2 < w_res_sq k0 < z2^2`.

**Physical & Engineering Implications**: Establishes the universal **pole-zero interleaving law** of lossless LC ladders, crystal/SAW filters, and microwave cavity multiplexers: series and parallel resonances strictly alternate along the frequency axis, guaranteeing phase stability (maximum phase swing within $\pm 90^\circ$).

### Theorem 37.22: `m37_foster_series_div_freq` (Lines `22442–22448`)

**Lean 4.15.0 Signature**:
```lean
theorem m37_foster_series_div_freq (L0 C0_inv : F) {w : F} (hw : w ≠ 0) :
    (L0 * w - C0_inv / w) / w = L0 - C0_inv / sq w
```

**Mathematical Statement**:
$$\omega \neq 0 \implies \frac{L_0 \omega - C_0^{-1} / \omega}{\omega} = L_0 - \frac{C_0^{-1}}{\omega^2}$$

**How It Is Proved**: Distributes division by `w` over subtraction with `← m37_sub_div`, simplifies `(L0 * w) / w = L0` via `mul_div_cancel_right`, and combines `(C0_inv / w) / w = C0_inv / sq w` via `m37_inv_mul`.

**Physical & Engineering Implications**: Computes the secant reactance-to-frequency ratio $X_{\text{series}}(\omega)/\omega$ representing net series inductance minus effective frequency-scaled elastance.

### Theorem 37.23: `m37_foster_tank_div_freq` (Lines `22452–22476`)

**Lean 4.15.0 Signature**:
```lean
theorem m37_foster_tank_div_freq (alpha w_res_sq : F) {w : F}
    (hw : w ≠ 0) (hp : w_res_sq - sq w ≠ 0) :
    fosterTankReactance alpha w_res_sq w / w =
      (2 * alpha * (w_res_sq - sq w)) / sq (w_res_sq - sq w)
```

**Mathematical Statement**:
$$\omega \neq 0 \;\land\; \omega_{\text{res}}^2 - \omega^2 \neq 0 \implies \frac{X_{\text{tank}}(\alpha, \omega_{\text{res}}^2, \omega)}{\omega} = \frac{2 \alpha (\omega_{\text{res}}^2 - \omega^2)}{(\omega_{\text{res}}^2 - \omega^2)^2}$$

**How It Is Proved**: Unfolds `fosterTankReactance`, clears the non-zero denominator `w * sq (w_res_sq - sq w)` via `eq_of_mul_right_cancel`, and verifies that both sides simplify to `(2 * alpha * w) * (w_res_sq - sq w)`.

**Physical & Engineering Implications**: Places $X_{\text{tank}}(\omega)/\omega$ over the exact same squared denominator $(\omega_{\text{res}}^2 - \omega^2)^2$ as `fosterReactanceSlope` so electric and magnetic energies separate cleanly.

### Theorem 37.24: `emergent_foster_slope_exceeds_abs_secant` (Lines `22493–22642`)

**Lean 4.15.0 Signature**:
```lean
theorem emergent_foster_slope_exceeds_abs_secant
    (N : Nat) (L0 C0_inv : F) (alpha w_res_sq : Fin N → F) {w : F}
    (hw : (0 : F) < w)
    (hp : ∀ k : Fin N, w_res_sq k - sq w ≠ 0)
    (hL0 : (0 : F) ≤ L0)
    (hC0 : (0 : F) ≤ C0_inv)
    (halpha : ∀ k : Fin N, (0 : F) ≤ alpha k)
    (hw_res : ∀ k : Fin N, (0 : F) ≤ w_res_sq k) :
    let dX_dw :=
      (L0 + C0_inv / sq w) +
        finSum N (fun k => (2 * alpha k * (w_res_sq k + sq w)) / sq (w_res_sq k - sq w))
    let X_w := fosterTotalReactance N L0 C0_inv alpha w_res_sq w
    (dX_dw - X_w / w =
      2 * (C0_inv / sq w) +
        finSum N (fun k => (4 * alpha k * sq w) / sq (w_res_sq k - sq w))) ∧
    (dX_dw + X_w / w =
      2 * L0 +
        finSum N (fun k => (4 * alpha k * w_res_sq k) / sq (w_res_sq k - sq w))) ∧
    ((0 : F) ≤ dX_dw - X_w / w) ∧
    ((0 : F) ≤ dX_dw + X_w / w) ∧
    (-dX_dw ≤ X_w / w ∧ X_w / w ≤ dX_dw) ∧
    ((((0 : F) < L0 ∨ ∃ k0 : Fin N, (0 : F) < alpha k0 ∧ (0 : F) < w_res_sq k0) ∧
      ((0 : F) < C0_inv ∨ ∃ k1 : Fin N, (0 : F) < alpha k1)) →
      ((0 : F) < dX_dw - X_w / w ∧
       (0 : F) < dX_dw + X_w / w ∧
       -dX_dw < X_w / w ∧
       X_w / w < dX_dw))
```

**Mathematical Statement**:
$$\frac{dX}{d\omega} - \frac{X(\omega)}{\omega} = \frac{2 C_0^{-1}}{\omega^2} + \sum_{k=0}^{N-1} \frac{4 \alpha_k \omega^2}{(\omega_{\text{res},k}^2 - \omega^2)^2} \ge 0,\qquad \frac{dX}{d\omega} + \frac{X(\omega)}{\omega} = 2 L_0 + \sum_{k=0}^{N-1} \frac{4 \alpha_k \omega_{\text{res},k}^2}{(\omega_{\text{res},k}^2 - \omega^2)^2} \ge 0$$

**How It Is Proved**: Expands `X_w / w` using `m37_foster_series_div_freq`, `m37_finSum_div`, and `m37_foster_tank_div_freq`. Applies `m37_sum_sub_diff` to prove the electric difference identity (1) and `m37_sum_add_diff` to prove the magnetic sum identity (2). Deduces non-negativity `-dX_dw ≤ X_w / w ≤ dX_dw` via `m37_div_nonneg` and `finSum_nonneg`, and proves strict inequalities `-dX_dw < X_w / w < dX_dw` via `finSum_pos_of_pos_at` whenever both inductive and capacitive elements are active.

**Physical & Engineering Implications**: Proves the fundamental **stored-energy dispersion lower bound** ($dX/d\omega = 2(W_{\text{mag}} + W_{\text{elec}})/|I|^2$ vs. $X/\omega = 2(W_{\text{mag}} - W_{\text{elec}})/|I|^2$): the group-delay/dispersion slope $dX/d\omega$ is always bounded below by $|X(\omega)/\omega|$, directly governing antenna Q-factor bounds (Chu-Harrington-Yaghjian) and filter group-delay tradeoffs.

### Theorem 37.25: `m37_absF_lt_iff` (Lines `22645–22691`)

**Lean 4.15.0 Signature**:
```lean
theorem m37_absF_lt_iff [DecidableRel (fun a b : F => a < b)] (x c : F) :
    absF x < c ↔ (-c < x ∧ x < c)
```

**Mathematical Statement**:
$$|x| < c \iff (-c < x \;\land\; x < c)$$

**How It Is Proved**: Unfolds `absF` (`if x < 0 then -x else x`) and case-splits via `by_cases hlt : x < 0`, converting `-x < c` into `-c < x` through subtraction positivity `c - (-x) = x - (-c)` and order transitivity.

**Physical & Engineering Implications**: Bridges two-sided interval bounds `-c < x ∧ x < c` into constructive absolute-value notation `absF x < c`.

### Theorem 37.26: `emergent_foster_absF_reactance_over_freq_le_slope` (Lines `22696–22718`)

**Lean 4.15.0 Signature**:
```lean
theorem emergent_foster_absF_reactance_over_freq_le_slope
    [DecidableRel (fun a b : F => a < b)]
    (N : Nat) (L0 C0_inv : F) (alpha w_res_sq : Fin N → F) {w : F}
    (hw : (0 : F) < w)
    (hp : ∀ k : Fin N, w_res_sq k - sq w ≠ 0)
    (hL0 : (0 : F) ≤ L0)
    (hC0 : (0 : F) ≤ C0_inv)
    (halpha : ∀ k : Fin N, (0 : F) ≤ alpha k)
    (hw_res : ∀ k : Fin N, (0 : F) ≤ w_res_sq k) :
    let dX_dw := fosterReactanceSlope N L0 C0_inv alpha w_res_sq w
    let X_w := fosterTotalReactance N L0 C0_inv alpha w_res_sq w
    absF (X_w / w) ≤ dX_dw ∧
    ((((0 : F) < L0 ∨ ∃ k0 : Fin N, (0 : F) < alpha k0 ∧ (0 : F) < w_res_sq k0) ∧
      ((0 : F) < C0_inv ∨ ∃ k1 : Fin N, (0 : F) < alpha k1)) →
      absF (X_w / w) < dX_dw)
```

**Mathematical Statement**:
$$\left|\frac{X(\omega)}{\omega}\right| \le \frac{dX}{d\omega}(\omega),\qquad \text{and}\quad (\text{L active} \land \text{C active}) \implies \left|\frac{X(\omega)}{\omega}\right| < \frac{dX}{d\omega}(\omega)$$

**How It Is Proved**: Invokes `emergent_foster_slope_exceeds_abs_secant` and folds the two-sided inequalities `-dX_dw ≤ X_w / w ≤ dX_dw` and `-dX_dw < X_w / w < dX_dw` into `absF` bounds using `absF_le_iff` and `m37_absF_lt_iff`.

**Physical & Engineering Implications**: Provides the compact `absF`-packaged form of the stored-energy reactance-slope bound $|X(\omega)/\omega| \le dX/d\omega$, proving that a lossless network's reactance curve can never cross a ray through the origin from above.

### Theorem 37.27: `m37_brune_branch_real_power` (Lines `22722–22761`)

**Lean 4.15.0 Signature**:
```lean
theorem m37_brune_branch_real_power (g bc bl vc vs : F) :
    vc * (g * vc - bc * vs + bl * vs) + vs * (g * vs + bc * vc - bl * vc) =
      g * (sq vc + sq vs)
```

**Mathematical Statement**:
$$v_c (g v_c - b_c v_s + b_l v_s) + v_s (g v_s + b_c v_c - b_l v_c) = g (v_c^2 + v_s^2)$$

**How It Is Proved**: Groups the net susceptance `b := bl - bc` so the quadrature currents read `g * vc + b * vs` and `g * vs - b * vc`, expands products, and cancels the equal and opposite reactive cross-terms `vc * (b * vs)` and `-(vs * (b * vc))` via `add_add_add_comm` and `add_neg_cancel`.

**Physical & Engineering Implications**: Shows that cycle-averaged active power on a parallel $GLC$ branch depends exclusively on Ohmic conductance $g$ and quadrature voltage magnitude $v_c^2 + v_s^2$, while reactive susceptances $b_c, b_l$ do zero net real work.

### Theorem 37.28: `m37_brune_branch_reactive_power` (Lines `22766–22808`)

**Lean 4.15.0 Signature**:
```lean
theorem m37_brune_branch_reactive_power (g bc bl vc vs : F) :
    vs * (g * vc - bc * vs + bl * vs) - vc * (g * vs + bc * vc - bl * vc) =
      bl * (sq vc + sq vs) - bc * (sq vc + sq vs)
```

**Mathematical Statement**:
$$v_s (g v_c - b_c v_s + b_l v_s) - v_c (g v_s + b_c v_c - b_l v_c) = b_l (v_c^2 + v_s^2) - b_c (v_c^2 + v_s^2)$$

**How It Is Proved**: Uses the grouped susceptance `b := bl - bc`, expands the symplectic cross-product `vs * i_c - vc * i_s`, cancels the Ohmic cross-terms `vs * (g * vc) = vc * (g * vs)` via `add_neg_cancel`, and expands `(bl - bc) * (sq vc + sq vs)` via `sub_mul`.

**Physical & Engineering Implications**: Shows that cycle-averaged reactive quadrature power isolates the exact difference between inductive susceptance $b_l = \Gamma_L/\omega$ and capacitive susceptance $b_c = \omega C$, completely free of Ohmic conductance $g$.

### Theorem 37.29: `emergent_brune_quadrature_positive_real_network` (Lines `22830–22962`)

**Lean 4.15.0 Signature**:
```lean
theorem emergent_brune_quadrature_positive_real_network
    {V E : Nat} (G : CircuitGraph V E)
    (phi_c phi_s J_port_c J_port_s : Fin V → F)
    (v_c v_s i_c i_s G_e C_e Gamma_L : Fin E → F)
    {w : F} (hw : w ≠ 0)
    (hG_nn : ∀ e : Fin E, (0 : F) ≤ G_e e)
    (hC_nn : ∀ e : Fin E, (0 : F) ≤ C_e e)
    (hL_nn : ∀ e : Fin E, (0 : F) ≤ Gamma_L e)
    (h_vc : ∀ e : Fin E, v_c e = coboundary G phi_c e)
    (h_vs : ∀ e : Fin E, v_s e = coboundary G phi_s e)
    (h_ic : ∀ e : Fin E, i_c e = G_e e * v_c e - w * C_e e * v_s e + (Gamma_L e / w) * v_s e)
    (h_is : ∀ e : Fin E, i_s e = G_e e * v_s e + w * C_e e * v_c e - (Gamma_L e / w) * v_c e)
    (h_kcl_c : ∀ v : Fin V, divergence G i_c v = J_port_c v)
    (h_kcl_s : ∀ v : Fin V, divergence G i_s v = J_port_s v) :
    let W_mag_avg := bruneQuadratureAvgMagEnergy Gamma_L v_c v_s w
    let W_elec_avg := bruneQuadratureAvgElecEnergy C_e v_c v_s
    (dot phi_c J_port_c + dot phi_s J_port_s =
      finSum E (fun e => G_e e * (sq (v_c e) + sq (v_s e)))) ∧
    ((0 : F) ≤ dot phi_c J_port_c + dot phi_s J_port_s) ∧
    (dot phi_s J_port_c - dot phi_c J_port_s =
      finSum E (fun e =>
        (Gamma_L e / w) * (sq (v_c e) + sq (v_s e)) -
        (w * C_e e) * (sq (v_c e) + sq (v_s e)))) ∧
    (dot phi_s J_port_c - dot phi_c J_port_s = (4 * w) * (W_mag_avg - W_elec_avg)) ∧
    ((0 : F) ≤ W_mag_avg ∧ (0 : F) ≤ W_elec_avg) ∧
    (dot phi_s J_port_c - dot phi_c J_port_s = 0 ↔ W_mag_avg = W_elec_avg)
```

**Mathematical Statement**:
$$\begin{aligned} \langle \phi_c, J_c \rangle + \langle \phi_s, J_s \rangle &= \sum_{e < E} G_e (v_{c,e}^2 + v_{s,e}^2) \ge 0, \\ \langle \phi_s, J_c \rangle - \langle \phi_c, J_s \rangle &= 4 \omega (W_{\text{mag,avg}} - W_{\text{elec,avg}}), \qquad (\langle \phi_s, J_c \rangle - \langle \phi_c, J_s \rangle = 0 \iff W_{\text{mag,avg}} = W_{\text{elec,avg}}) \end{aligned}$$

**How It Is Proved**: Applies `discrete_green_gauss` four times (`(phi_c, i_c)`, `(phi_s, i_s)`, `(phi_s, i_c)`, `(phi_c, i_s)`) to transfer node-port inner products to branch inner products `dot v i`. Summing the diagonal pairings via `m37_brune_branch_real_power` yields the non-negative Ohmic dissipation sum; subtracting the off-diagonal pairings via `m37_brune_branch_reactive_power` yields the reactive sum and factors out `4 * w` against `bruneQuadratureAvgMagEnergy` and `bruneQuadratureAvgElecEnergy`.

**Physical & Engineering Implications**: **Complex-Free Brune Positive-Real & Graph Poynting Theorem**: Proves over arbitrary graphs that passive RLC multi-ports always absorb non-negative real AC power (the foundational Positive-Real condition of Brune synthesis) and that reactive port power vanishes if and only if cycle-averaged magnetic and electric energies are in exact equipartition ($W_{\text{mag,avg}} = W_{\text{elec,avg}}$).

### Theorem 37.30: `emergent_brune_resonance_rayleigh_quotient` (Lines `22971–23040`)

**Lean 4.15.0 Signature**:
```lean
theorem emergent_brune_resonance_rayleigh_quotient
    {V E : Nat} (G : CircuitGraph V E)
    (phi_c phi_s J_port_c J_port_s : Fin V → F)
    (v_c v_s i_c i_s G_e C_e Gamma_L : Fin E → F)
    {w : F} (hw : w ≠ 0)
    (hG_nn : ∀ e : Fin E, (0 : F) ≤ G_e e)
    (hC_nn : ∀ e : Fin E, (0 : F) ≤ C_e e)
    (hL_nn : ∀ e : Fin E, (0 : F) ≤ Gamma_L e)
    (h_vc : ∀ e : Fin E, v_c e = coboundary G phi_c e)
    (h_vs : ∀ e : Fin E, v_s e = coboundary G phi_s e)
    (h_ic : ∀ e : Fin E, i_c e = G_e e * v_c e - w * C_e e * v_s e + (Gamma_L e / w) * v_s e)
    (h_is : ∀ e : Fin E, i_s e = G_e e * v_s e + w * C_e e * v_c e - (Gamma_L e / w) * v_c e)
    (h_kcl_c : ∀ v : Fin V, divergence G i_c v = J_port_c v)
    (h_kcl_s : ∀ v : Fin V, divergence G i_s v = J_port_s v)
    (h_res : dot phi_s J_port_c - dot phi_c J_port_s = 0) :
    let sum_C := finSum E (fun e => C_e e * (sq (v_c e) + sq (v_s e)))
    let sum_L := finSum E (fun e => Gamma_L e * (sq (v_c e) + sq (v_s e)))
    sq w * sum_C = sum_L ∧
    ((∃ e0 : Fin E, (0 : F) < C_e e0 ∧ (v_c e0 ≠ 0 ∨ v_s e0 ≠ 0)) →
      sq w = sum_L / sum_C)
```

**Mathematical Statement**:
$$\langle \phi_s, J_c \rangle - \langle \phi_c, J_s \rangle = 0 \implies \omega^2 \sum_{e < E} C_e (v_{c,e}^2 + v_{s,e}^2) = \sum_{e < E} \Gamma_{L,e} (v_{c,e}^2 + v_{s,e}^2) \;\implies\; \omega^2 = \frac{\sum_e \Gamma_{L,e} (v_{c,e}^2 + v_{s,e}^2)}{\sum_e C_e (v_{c,e}^2 + v_{s,e}^2)}$$

**How It Is Proved**: Substitutes `h_res` into the reactive power identity of `emergent_brune_quadrature_positive_real_network`, multiplies branchwise by `w` (`w * (Gamma_L e / w) = Gamma_L e` for `w ≠ 0`) to obtain `sq w * sum_C = sum_L`, and divides by `sum_C > 0` (certified via `finSum_pos_of_pos_at` at an active excited capacitor `e0`) using `eq_div_iff_mul_eq`.

**Physical & Engineering Implications**: Generalizes $\omega_0^2 = 1/(LC)$ to arbitrary multi-loop, lossy, distributed graph topologies: at natural or zero-reactive-power resonance, the squared resonant frequency is uniquely determined by **Rayleigh's electromagnetic energy quotient**.

### Theorem 37.31: `m37_one_port_dot_excitation` (Lines `23044–23061`)

**Lean 4.15.0 Signature**:
```lean
theorem m37_one_port_dot_excitation {V : Nat}
    (phi J : Fin V → F) (v_plus v_minus : Fin V) (I : F)
    (hJ : ∀ v : Fin V, J v = (if v_plus = v then I else 0) - (if v_minus = v then I else 0)) :
    dot phi J = (phi v_plus - phi v_minus) * I
```

**Mathematical Statement**:
$$J(v) = \mathbf{1}_{v_+ = v} I - \mathbf{1}_{v_- = v} I \implies \langle \phi, J \rangle = (\phi(v_+) - \phi(v_-)) \cdot I$$

**How It Is Proved**: Unfolds `dot`, distributes `phi v` across the dipole indicator difference via `mul_sub` and `mul_ite_zero`, splits the sum with `finSum_sub`, collapses each Kronecker delta sum with `finSum_ite_eq`, and factors `I` via `sub_mul`.

**Physical & Engineering Implications**: Collapses multi-node graph port power $\langle \phi, J \rangle$ to the familiar two-terminal port voltage-current product $V_{\text{port}} \cdot I$.

### Theorem 37.32: `emergent_brune_one_port_driving_point_admittance` (Lines `23074–23150`)

**Lean 4.15.0 Signature**:
```lean
theorem emergent_brune_one_port_driving_point_admittance
    {V E : Nat} (G : CircuitGraph V E)
    (phi_c phi_s J_port_c J_port_s : Fin V → F)
    (v_c v_s i_c i_s G_e C_e Gamma_L : Fin E → F)
    (v_plus v_minus : Fin V) (I_c I_s G_in B_in : F)
    {w : F} (hw : w ≠ 0)
    (hG_nn : ∀ e : Fin E, (0 : F) ≤ G_e e)
    (hC_nn : ∀ e : Fin E, (0 : F) ≤ C_e e)
    (hL_nn : ∀ e : Fin E, (0 : F) ≤ Gamma_L e)
    (h_vc : ∀ e : Fin E, v_c e = coboundary G phi_c e)
    (h_vs : ∀ e : Fin E, v_s e = coboundary G phi_s e)
    (h_ic : ∀ e : Fin E, i_c e = G_e e * v_c e - w * C_e e * v_s e + (Gamma_L e / w) * v_s e)
    (h_is : ∀ e : Fin E, i_s e = G_e e * v_s e + w * C_e e * v_c e - (Gamma_L e / w) * v_c e)
    (h_kcl_c : ∀ v : Fin V, divergence G i_c v = J_port_c v)
    (h_kcl_s : ∀ v : Fin V, divergence G i_s v = J_port_s v)
    (hJc : ∀ v : Fin V, J_port_c v = (if v_plus = v then I_c else 0) - (if v_minus = v then I_c else 0))
    (hJs : ∀ v : Fin V, J_port_s v = (if v_plus = v then I_s else 0) - (if v_minus = v then I_s else 0))
    (h_adm_c : I_c = G_in * (phi_c v_plus - phi_c v_minus) - B_in * (phi_s v_plus - phi_s v_minus))
    (h_adm_s : I_s = G_in * (phi_s v_plus - phi_s v_minus) + B_in * (phi_c v_plus - phi_c v_minus))
    (h_port_nz : (phi_c v_plus - phi_c v_minus) ≠ 0 ∨ (phi_s v_plus - phi_s v_minus) ≠ 0) :
    let V_port_c := phi_c v_plus - phi_c v_minus
    let V_port_s := phi_s v_plus - phi_s v_minus
    let W_mag_avg := bruneQuadratureAvgMagEnergy Gamma_L v_c v_s w
    let W_elec_avg := bruneQuadratureAvgElecEnergy C_e v_c v_s
    (0 : F) ≤ G_in ∧
    G_in = finSum E (fun e => G_e e * (sq (v_c e) + sq (v_s e))) / (sq V_port_c + sq V_port_s) ∧
    B_in = ((4 * w) * (W_elec_avg - W_mag_avg)) / (sq V_port_c + sq V_port_s)
```

**Mathematical Statement**:
$$G_{\text{in}} = \frac{\sum_{e < E} G_e (v_{c,e}^2 + v_{s,e}^2)}{V_{\text{port},c}^2 + V_{\text{port},s}^2} \ge 0,\qquad B_{\text{in}} = \frac{4 \omega (W_{\text{elec,avg}} - W_{\text{mag,avg}})}{V_{\text{port},c}^2 + V_{\text{port},s}^2}$$

**How It Is Proved**: Evaluates the port inner products using `m37_one_port_dot_excitation` and `m37_brune_branch_real_power` / `m37_brune_branch_reactive_power` to get `G_in * |V_port|^2` and `-(B_in * |V_port|^2)`, equates them to the internal graph sums from `emergent_brune_quadrature_positive_real_network`, and divides by `sq V_port_c + sq V_port_s > 0` (`h_port_nz`).

**Physical & Engineering Implications**: **Brune's 1931 One-Port Positive-Real Theorem**: Certifies that the driving-point admittance $Y_{\text{in}}(j\omega) = G_{\text{in}}(\omega) + j B_{\text{in}}(\omega)$ of any passive RLC graph satisfies $\operatorname{Re} Y_{\text{in}} = G_{\text{in}} \ge 0$ everywhere on the real frequency axis, with susceptance $B_{\text{in}}$ directly measuring excess electric over magnetic stored energy.

### Theorem 37.33: `emergent_quadrature_parallel_lc_tank_synthesizes_foster` (Lines `23159–23218`)

**Lean 4.15.0 Signature**:
```lean
theorem emergent_quadrature_parallel_lc_tank_synthesizes_foster
    {C_tank Gamma_L_tank w v_c v_s i_c i_s : F}
    (hC : C_tank ≠ 0) (hw : w ≠ 0)
    (hpole : Gamma_L_tank / C_tank - sq w ≠ 0)
    (h_ic : i_c = (0 : F) * v_c - w * C_tank * v_s + (Gamma_L_tank / w) * v_s)
    (h_is : i_s = (0 : F) * v_s + w * C_tank * v_c - (Gamma_L_tank / w) * v_c) :
    let alpha := (1 : F) / (2 * C_tank)
    let w_res_sq := Gamma_L_tank / C_tank
    let X_tank := fosterTankReactance alpha w_res_sq w
    v_c = -(X_tank * i_s) ∧ v_s = X_tank * i_c
```

**Mathematical Statement**:
$$i_c = \left(\frac{\Gamma_L}{\omega} - \omega C\right) v_s,\;\; i_s = -\left(\frac{\Gamma_L}{\omega} - \omega C\right) v_c \implies v_c = -X_{\text{tank}} i_s \;\land\; v_s = X_{\text{tank}} i_c,\quad X_{\text{tank}} = \mathrm{fosterTankReactance}\!\left(\frac{1}{2C}, \frac{\Gamma_L}{C}, \omega\right)$$

**How It Is Proved**: Rewrites the lossless (`G = 0`) quadrature branch currents in terms of net susceptance `B_net := Gamma_L_tank / w - w * C_tank`, proves the exact reciprocal identity `X_tank * B_net = 1` using `m37_div_mul_div` and `m37_div_self` under `C_tank ≠ 0`, `w ≠ 0`, and `Gamma_L_tank / C_tank - sq w ≠ 0`, and solves algebraically for `v_c` and `v_s`.

**Physical & Engineering Implications**: **Closes the Foster-Brune Synthesis Loop**: Proves that the abstract partial-fraction pole terms `fosterTankReactance` analyzed in Theorems 37.1–37.5 are physically realized — with zero approximation — by concrete lossless parallel $(C_{\text{tank}}, \Gamma_{L,\text{tank}})$ graph branches.