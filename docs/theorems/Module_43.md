# Module 43: Emergent Oliver Heaviside (1887) Distortionless Transmission Line Theorem, Zero-Backscatter Riemann Decoupling, Uniform Cayley Pulse Preservation, & Pupin Inductive Loading Optimization

## Visual Proof & Implication Series (Module 43)

### 1. Labeled Educational Infographic — Solar Bregman MPPT, Heaviside Distortionless Cable & Symplectic Bragg Bands (Modules 41, 43, 46)
![Module 43 Educational Infographic](../../graphics/infographic_06_heaviside_symplectic_solar_m41_m43_m46.jpg)

### 2. Three-Panel Quantitative Step-by-Step Proof & Implication Storyboard
![Module 43 3-Panel Visual Proof Storyboard](../../graphics/proof_series_m43.png)

### 3. Physical Domain & Hardware Architecture Plate
![Module 43 Physical Architecture Plate — Coaxial Transatlantic Cable with Periodic Copper Pupin Toroidal Loading Coils](../../graphics/m43_heaviside_pupin_cable_hero.jpg)

> **Lean 4.15.0 Module Source**: [`lean/modules/Module_43_Emergent_Oliver_Heaviside_1887_Distortionless_Tr.lean`](../../lean/modules/Module_43_Emergent_Oliver_Heaviside_1887_Distortionless_Tr.lean) (1,446 lines, **39 machine-verified theorems**, `0 sorryAx`, `0 Classical.choice`)

- **Source File**: `axiomatic_circuits.lean` (`Lines 30937–32382`)
- **Lean Section**: `HeavisideDistortionlessWaveguideModule`
- **Algebraic Foundation**: Stock Lean 4.15.0 `OrderedField F` (zero Mathlib, $\sqrt{}$-free rational field proofs, Implicit-Midpoint Cayley discrete time integration)
- **Declaration Inventory**: **44 declarations** — **0 `structure`s**, **5 `def`s**, **39 `theorem`s** (29 `m43_*` polarization, parallelogram, and $\sqrt{}$-free square-order helpers + 10 `emergent_*` Heaviside waveguide & Pupin loading theorems)

![Heaviside Distortionless Line & Ferraris-Tesla Rotating Field](../../graphics/fig_06_heaviside_waveguide_rotating_field.jpg)

## 1. Intuitive Visual Walkthrough

In the 1850s–1880s, early submarine telegraph cables and long-distance telephone wires suffered catastrophic **pulse dispersion**: sharp Morse dots smeared into long sluggish tails, limiting transatlantic telegraphy to a few words per minute. Lord Kelvin's 1855 diffusive $RC$ cable theory led British Post Office Chief Engineer Sir William Preece to declare inductance an enemy that must be minimized at all costs. In 1887, self-taught physicist **Oliver Heaviside** overturned that orthodoxy with one of the most celebrated discoveries in electromagnetic engineering: *adding* series inductance $\mathrm{d}L$ until the series magnetic decay rate matches the shunt dielectric decay rate:

$$\frac{\mathrm{d}R}{\mathrm{d}L} \;=\; \frac{\mathrm{d}G}{\mathrm{d}C} \qquad\Longleftrightarrow\qquad \mathrm{d}R \cdot \mathrm{d}C \;=\; \mathrm{d}L \cdot \mathrm{d}G$$

**completely eliminates waveform dispersion**, allowing pulses of any spectral bandwidth to travel at a single uniform phase velocity while attenuating cleanly without changing shape!

Module 43 derives Heaviside's entire theory—and **Michael Pupin's 1899 inductive loading-coil optimization**—purely algebraically over any `OrderedField F` (without complex exponentials, Fourier transforms, PDE derivatives, or even square roots!) directly from the discrete Implicit-Midpoint Telegrapher equations:

1. **Exact Lossy Riemann Wave Coupling (`emergent_lossy_telegrapher_riemann_coupling_identity`)**: Transforming cell voltage and current $(v, i)$ into forward and backward Riemann invariants $w_+ = v + Z_0 i$ and $w_- = v - Z_0 i$ (where $\mathrm{d}L = Z_0^2\,\mathrm{d}C$) reveals that resistive and dielectric losses couple the two waves via the exact cross-scattering coefficient $\mathrm{d}G - \mathrm{d}R / Z_0^2$.
2. **Zero Backscatter & Zero Dynamic Wake (`emergent_heaviside_zero_backscatter_iff`, `emergent_heaviside_dynamic_zero_wake_iff`)**: Forward-to-backward cross-scattering vanishes—and an initially pure forward pulse ($w_{-,0} = 0$) generates **zero reflected backward wake** ($w_{-,1} = 0$)—**if and only if** Heaviside's balance $\mathrm{d}R\,\mathrm{d}C = \mathrm{d}L\,\mathrm{d}G$ holds! Physically, a forward wave carries equal electric and magnetic stored energies ($\frac{1}{2}\mathrm{d}C\,v^2 = \frac{1}{2}\mathrm{d}L\,i^2$), and under $\mathrm{d}R = Z_0^2\,\mathrm{d}G$ series copper loss $\mathrm{d}R\,\bar{i}^2$ equals shunt dielectric loss $\mathrm{d}G\,\bar{v}^2$ identically (`emergent_heaviside_electric_magnetic_equipartition_loss`), simultaneously diagonalizing both Hamiltonian energy and Rayleigh dissipation (`emergent_heaviside_energy_dissipation_diagonalization`).
3. **Uniform Cayley Contraction & Multi-Mode Pulse Shape Preservation (`emergent_heaviside_uniform_cayley_attenuation`, `emergent_heaviside_multimode_shape_preservation`)**: Under Heaviside's condition, every co-moving mode scales by the exact same frequency-independent Cayley factor $\lambda = \frac{2 - \Delta t\,\gamma}{2 + \Delta t\,\gamma}$ ($\gamma = \mathrm{d}G/\mathrm{d}C = \mathrm{d}R/\mathrm{d}L$, $1 - \lambda^2 = \frac{8\,\Delta t\,\gamma}{(2 + \Delta t\,\gamma)^2} \ge 0$), preserving all pairwise mode amplitude cross-ratios $w_{+,1}(j)\,w_{+,0}(k) = w_{+,1}(k)\,w_{+,0}(j)$ identically.
4. **AM-GM Global Spatial Attenuation Minimum & Pupin Inductive Loading (`emergent_heaviside_minimizes_spatial_wave_attenuation`, `emergent_pupin_inductive_loading_reduces_attenuation`, `emergent_pupin_monotone_loading_regime_dichotomy`)**: Completing the square on spatial attenuation $\alpha(Z_0) = \frac{\mathrm{d}R}{2Z_0} + \frac{\mathrm{d}G\,Z_0}{2}$ yields:

$$\alpha(Z_0)^2 - \mathrm{d}R\,\mathrm{d}G \;=\; \left(\frac{\mathrm{d}R}{2 Z_0} - \frac{\mathrm{d}G\,Z_0}{2}\right)^2 \;\ge\; 0$$

proving that Heaviside's balance $Z_{\mathrm{opt}}^2 = \mathrm{d}R/\mathrm{d}G$ achieves the **strict global minimum attenuation** $\alpha_{\min} = \sqrt{\mathrm{d}R\,\mathrm{d}G}$, and that adding Pupin's loading inductance $L_{\mathrm{Pupin}} = (\mathrm{d}R\,\mathrm{d}C - \mathrm{d}L\,\mathrm{d}G)/\mathrm{d}G > 0$ to a resistance-dominated cable ($\mathrm{d}L\,\mathrm{d}G < \mathrm{d}R\,\mathrm{d}C$) monotonically reduces attenuation all the way down to $\alpha_{\min}$, whereas over-loading past $Z_{\mathrm{opt}}$ increases dielectric leakage loss!

```mermaid
flowchart TD
  Teleg["Lossy Telegrapher Cell (dL = Z_0^2 * dC, dR, dG)"] -->|"Theorem 43.1 Riemann Transform: w_+- = v +- Z_0 * i"| Coup["Coupled Wave Evolution: Cross-Scattering Coeff (dG - dR / Z_0^2)"]
  Coup -->|"Theorems 43.2 & 43.3: Zero Backscatter & Zero Dynamic Wake iff"| Heav["Oliver Heaviside 1887 Balance: dR * dC = dL * dG (dR/dL = dG/dC)"]
  Heav -->|"Theorems 43.4 & 43.5"| Equip["50/50 Electric-Magnetic Energy & Loss Equipartition + Rayleigh Diagonalization"]
  Heav -->|"Theorems 43.6 & 43.7"| Cayley["Uniform Cayley Factor lambda = (2 - dt*gamma)/(2 + dt*gamma): Exact Multi-Mode Pulse Shape Preservation"]
  Cable["Resistance-Dominated Copper Cable (dL * dG < dR * dC)"] -->|"Theorem 43.9 Pupin Coil: L_Pupin = (dR*dC - dL*dG)/dG > 0"| Heav
  Heav -->|"Theorems 43.8 & 43.10 AM-GM Square Completion"| AMGM["Strict Global Minimum Spatial Attenuation: alpha^2 = dR * dG (Under-Loaded vs Over-Loaded Dichotomy)"]
```

## 2. Structures & Definitions Reference

Module 43 defines **0 `structure`s** and **5 `def`s** over `[OrderedField F]`:

### `def heavisideWavePlus` (`Lines 30945–30946`)

```lean
def heavisideWavePlus (Z0 v i : F) : F :=
  v + Z0 * i
```

**LaTeX Definition**:
$$w_+(Z_0, v, i) \;=\; v + Z_0\,i$$

**Physical Interpretation**: Forward ($+x$) Riemann electromagnetic travelling-wave invariant for characteristic surge impedance $Z_0 = \sqrt{\mathrm{d}L / \mathrm{d}C}$; equals $2v$ for a pure forward-matched wave ($v = Z_0 i$) and $0$ for a pure backward wave ($v = -Z_0 i$).

### `def heavisideWaveMinus` (`Lines 30950–30951`)

```lean
def heavisideWaveMinus (Z0 v i : F) : F :=
  v - Z0 * i
```

**LaTeX Definition**:
$$w_-(Z_0, v, i) \;=\; v - Z_0\,i$$

**Physical Interpretation**: Backward ($-x$) Riemann electromagnetic travelling-wave invariant for surge impedance $Z_0$; vanishes identically ($w_- = 0$) if and only if the local field is purely forward-propagating ($v = Z_0 i$).

### `def heavisideCayleyFactor` (`Lines 30956–30957`)

```lean
def heavisideCayleyFactor (dt gamma : F) : F :=
  (2 - dt * gamma) / (2 + dt * gamma)
```

**LaTeX Definition**:
$$\lambda(\Delta t, \gamma) \;=\; \frac{2 - \Delta t\,\gamma}{2 + \Delta t\,\gamma}$$

**Physical Interpretation**: Frequency-independent Implicit-Midpoint Cayley uniform wave attenuation factor per time step $\Delta t$ at Heaviside's balanced damping rate $\gamma = \mathrm{d}G/\mathrm{d}C = \mathrm{d}R/\mathrm{d}L$, serving as the unconditionally passive second-order rational Padé $(1,1)$ approximant to $e^{-\gamma \Delta t}$.

### `def spatialWaveAtten` (`Lines 30962–30963`)

```lean
def spatialWaveAtten (dR dG Z0 : F) : F :=
  dR / (2 * Z0) + (dG * Z0) / 2
```

**LaTeX Definition**:
$$\alpha_{\mathrm{spatial}}(\mathrm{d}R, \mathrm{d}G, Z_0) \;=\; \frac{\mathrm{d}R}{2\,Z_0} + \frac{\mathrm{d}G\,Z_0}{2}$$

**Physical Interpretation**: High-frequency spatial wave attenuation functional combining per-cell series conductor Ohmic attenuation $\mathrm{d}R/(2 Z_0)$ and shunt dielectric leakage attenuation $(\mathrm{d}G \cdot Z_0)/2$ as a convex rational function of surge impedance $Z_0 > 0$.

### `def pupinLoadingInductance` (`Lines 30969–30970`)

```lean
def pupinLoadingInductance (dR dG dL dC : F) : F :=
  (dR * dC - dL * dG) / dG
```

**LaTeX Definition**:
$$L_{\mathrm{Pupin}}(\mathrm{d}R, \mathrm{d}G, \mathrm{d}L, \mathrm{d}C) \;=\; \frac{\mathrm{d}R\,\mathrm{d}C - \mathrm{d}L\,\mathrm{d}G}{\mathrm{d}G}$$

**Physical Interpretation**: Michael Pupin's 1899 lossless series loading-coil inductance required per cable cell to bring a resistance-dominated copper telegraph/telephone line ($\mathrm{d}L\,\mathrm{d}G < \mathrm{d}R\,\mathrm{d}C$) into exact Oliver Heaviside distortionless balance $\mathrm{d}R\,\mathrm{d}C = (\mathrm{d}L + L_{\mathrm{Pupin}})\,\mathrm{d}G$.

## 3. Complete Theorem Catalog (100% Coverage: All 39 Theorems)

Every theorem in Module 43—comprising **29 foundational `m43_*` polarization, parallelogram, and $\sqrt{}$-free square-order theorems** and **10 `emergent_*` Heaviside distortionless waveguide & Pupin loading theorems**—is documented below in exact source order.

### 43.1 `m43_two_mul` (`Lines 30972–30974`) — *Foundational Polarization / Parallelogram / Square-Order Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m43_two_mul (a : F) : (2 : F) * a = a + a
```

**LaTeX Mathematical Statement**:
$$2 \cdot a \;=\; a + a$$

**How It Is Proved**: Unfolds `(2 : F)` as `1 + 1` and distributes `(1 + 1) * a = a + a` via `add_mul` and `one_mul`.

**Physical & Engineering Implications**: Doubling expansion over an arbitrary `OrderedField F` without `ring`, used in Riemann sum/difference reconstructions $w_+ + w_- = 2v$ and $w_+ - w_- = 2 Z_0 i$.

### 43.2 `m43_two_mul_two` (`Lines 30976–30979`) — *Foundational Polarization / Parallelogram / Square-Order Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m43_two_mul_two : (2 : F) * 2 = 4
```

**LaTeX Mathematical Statement**:
$$2 \cdot 2 \;=\; 4$$

**How It Is Proved**: Unfolds `(2 : F) * (1 + 1)` via `mul_add` and `mul_one` to `(1 + 1) + (1 + 1) = 4`.

**Physical & Engineering Implications**: Establishes `2 * 2 = 4` for the polarization identity $(a+b)^2 - (a-b)^2 = 4ab$ and quarter-energy Riemann wave normalization.

### 43.3 `m43_eq_of_mul_left_cancel` (`Lines 30981–30983`) — *Foundational Polarization / Parallelogram / Square-Order Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m43_eq_of_mul_left_cancel {k a b : F} (hk : k ≠ 0) (h : k * a = k * b) : a = b
```

**LaTeX Mathematical Statement**:
$$(k \neq 0 \;\wedge\; k \cdot a = k \cdot b) \;\Longrightarrow\; a = b$$

**How It Is Proved**: Commutes both sides via `mul_comm` into `a * k = b * k` and invokes right-cancellation `eq_of_mul_right_cancel hk`.

**Physical & Engineering Implications**: Cancels strictly positive prefactors such as $2\Delta t$, $4$, $\mathrm{d}C$, and $4\mathrm{d}C + \Delta t(\mathrm{d}G + \mathrm{d}R/Z_0^2)$ when solving Implicit-Midpoint Riemann wave equations.

### 43.4 `m43_add_div` (`Lines 30985–30986`) — *Foundational Polarization / Parallelogram / Square-Order Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m43_add_div (a b c : F) : a / c + b / c = (a + b) / c
```

**LaTeX Mathematical Statement**:
$$\frac{a}{c} + \frac{b}{c} \;=\; \frac{a + b}{c}$$

**How It Is Proved**: Rewrites divisions via `div_eq_mul_inv` and factors `← add_mul`.

**Physical & Engineering Implications**: Combines midpoint forward/backward wave energies and evaluates optimal Heaviside spatial attenuation $\frac{\mathrm{d}G Z_{\mathrm{opt}}}{2} + \frac{\mathrm{d}G Z_{\mathrm{opt}}}{2} = \mathrm{d}G Z_{\mathrm{opt}}$.

### 43.5 `m43_sub_div` (`Lines 30988–30989`) — *Foundational Polarization / Parallelogram / Square-Order Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m43_sub_div (a b c : F) : a / c - b / c = (a - b) / c
```

**LaTeX Mathematical Statement**:
$$\frac{a}{c} - \frac{b}{c} \;=\; \frac{a - b}{c}$$

**How It Is Proved**: Rewrites divisions via `div_eq_mul_inv` and factors `← sub_mul`.

**Physical & Engineering Implications**: Combines Cayley unitarity defect numerators $\frac{(2 + \Delta t \gamma)^2 - (2 - \Delta t \gamma)^2}{(2 + \Delta t \gamma)^2}$ and scaled Faraday differences.

### 43.6 `m43_mul_div_assoc` (`Lines 30991–30992`) — *Foundational Polarization / Parallelogram / Square-Order Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m43_mul_div_assoc (a b c : F) : a * (b / c) = (a * b) / c
```

**LaTeX Mathematical Statement**:
$$a \cdot \left(\frac{b}{c}\right) \;=\; \frac{a \cdot b}{c}$$

**How It Is Proved**: Unfolds `/ c` as `* c⁻¹` via `div_eq_mul_inv`, reassociates via `← mul_assoc`, and refolds `← div_eq_mul_inv`.

**Physical & Engineering Implications**: Associates surge impedance scaling $Z_0 \cdot ((i_1 + i_0)/2) = (Z_0(i_1 + i_0))/2$ in midpoint Riemann wave states.

### 43.7 `m43_div_mul_assoc` (`Lines 30994–30996`) — *Foundational Polarization / Parallelogram / Square-Order Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m43_div_mul_assoc (a b c : F) : (a / b) * c = (a * c) / b
```

**LaTeX Mathematical Statement**:
$$\left(\frac{a}{b}\right) \cdot c \;=\; \frac{a \cdot c}{b}$$

**How It Is Proved**: Expands `a / b = a * b⁻¹`, commutes `b⁻¹` past `c` using `mul_assoc` and `mul_comm`, and refolds `/ b`.

**Physical & Engineering Implications**: Rewrites $(\mathrm{d}L / Z_0)(i_1 - i_0) = (\mathrm{d}L(i_1 - i_0))/Z_0$ when scaling Faraday's induction law by $1/Z_0$ in `emergent_lossy_telegrapher_riemann_coupling_identity`.

### 43.8 `m43_div_self` (`Lines 30998–30999`) — *Foundational Polarization / Parallelogram / Square-Order Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m43_div_self {a : F} (ha : a ≠ 0) : a / a = 1
```

**LaTeX Mathematical Statement**:
$$a \neq 0 \;\Longrightarrow\; \frac{a}{a} \;=\; 1$$

**How It Is Proved**: Expands `a / a` via `div_eq_mul_inv` and applies `mul_inv_cancel ha`.

**Physical & Engineering Implications**: Rewrites $1 = (2 + \Delta t\,\gamma)^2 / (2 + \Delta t\,\gamma)^2$ to compute the exact Cayley attenuation unitarity defect $1 - \lambda^2$.

### 43.9 `m43_zero_div` (`Lines 31001–31002`) — *Foundational Polarization / Parallelogram / Square-Order Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m43_zero_div (a : F) : (0 : F) / a = 0
```

**LaTeX Mathematical Statement**:
$$\frac{0}{a} \;=\; 0$$

**How It Is Proved**: Unfolds `0 / a = 0 * a⁻¹` and applies `zero_mul`.

**Physical & Engineering Implications**: Zero-numerator division normalization over `OrderedField F`.

### 43.10 `m43_four_sub` (`Lines 31004–31013`) — *Foundational Polarization / Parallelogram / Square-Order Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m43_four_sub (a b c d : F) : (a - b) - (c - d) = (a - c) - (b - d)
```

**LaTeX Mathematical Statement**:
$$(a - b) - (c - d) \;=\; (a - c) - (b - d)$$

**How It Is Proved**: Expands all subtractions into additions of negatives via `sub_eq_add_neg`, pushes negation inward with `neg_add` and `neg_neg`, swaps the middle terms `-b` and `-c` using `add_add_add_comm`, and folds back into `(a - c) - (b - d)`.

**Physical & Engineering Implications**: Regroups backward Riemann wave increments $(v_1 - Z_0 i_1) - (v_0 - Z_0 i_0) = (v_1 - v_0) - Z_0(i_1 - i_0)$ in Theorem 43.1.

### 43.11 `m43_inv_mul` (`Lines 31015–31023`) — *Foundational Polarization / Parallelogram / Square-Order Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m43_inv_mul {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    inv (a * b) = inv a * inv b
```

**LaTeX Mathematical Statement**:
$$(a \neq 0 \;\wedge\; b \neq 0) \;\Longrightarrow\; (a \cdot b)^{-1} \;=\; a^{-1} \cdot b^{-1}$$

**How It Is Proved**: Cancels `* (a * b)` on the right using `hab : a * b ≠ 0`, rearranging `(inv a * inv b) * (a * b) = (inv a * a) * (inv b * b) = 1 * 1 = 1` via `mul_mul_mul_comm` and `inv_mul_cancel`.

**Physical & Engineering Implications**: Splits $(Z_0^2)^{-1} = Z_0^{-1} \cdot Z_0^{-1}$ when simplifying $(\mathrm{d}R / Z_0^2)(Z_0 \bar{i}) = \mathrm{d}R\,\bar{i} / Z_0$ (`m43_div_sq_mul_cancel`).

### 43.12 `m43_div_mul_div` (`Lines 31025–31028`) — *Foundational Polarization / Parallelogram / Square-Order Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m43_div_mul_div (a b c d : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d)
```

**LaTeX Mathematical Statement**:
$$(b \neq 0 \;\wedge\; d \neq 0) \;\Longrightarrow\; \left(\frac{a}{b}\right)\left(\frac{c}{d}\right) \;=\; \frac{a \cdot c}{b \cdot d}$$

**How It Is Proved**: Expands divisions via `div_eq_mul_inv`, regroups numerators and denominators via `mul_mul_mul_comm`, and collapses `inv b * inv d = inv (b * d)` using `← m43_inv_mul`.

**Physical & Engineering Implications**: Foundational fraction multiplication rule used to square rational Cayley factors (`m43_sq_div`).

### 43.13 `m43_sq_div` (`Lines 31030–31032`) — *Foundational Polarization / Parallelogram / Square-Order Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m43_sq_div (a b : F) (hb : b ≠ 0) :
    sq (a / b) = sq a / sq b
```

**LaTeX Mathematical Statement**:
$$b \neq 0 \;\Longrightarrow\; \left(\frac{a}{b}\right)^2 \;=\; \frac{a^2}{b^2}$$

**How It Is Proved**: Direct term-mode specialization of `m43_div_mul_div a b a b hb hb`.

**Physical & Engineering Implications**: Expands $\lambda^2 = \bigl(\frac{2 - \Delta t\,\gamma}{2 + \Delta t\,\gamma}\bigr)^2 = \frac{(2 - \Delta t\,\gamma)^2}{(2 + \Delta t\,\gamma)^2}$ in `emergent_heaviside_uniform_cayley_attenuation`.

### 43.14 `m43_sq_mul` (`Lines 31034–31035`) — *Foundational Polarization / Parallelogram / Square-Order Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m43_sq_mul (a b : F) : sq (a * b) = sq a * sq b
```

**LaTeX Mathematical Statement**:
$$(a \cdot b)^2 \;=\; a^2 \cdot b^2$$

**How It Is Proved**: Direct term-mode application of `mul_mul_mul_comm a b a b` (`(a * b) * (a * b) = (a * a) * (b * b)`).

**Physical & Engineering Implications**: Factors $(Z_0 i)^2 = Z_0^2 i^2$ for electric-magnetic energy equipartition and $(\lambda w_{+,0})^2 = \lambda^2 w_{+,0}^2$ for multi-mode $L^2$ pulse scaling.

### 43.15 `m43_diff_sq` (`Lines 31037–31044`) — *Foundational Polarization / Parallelogram / Square-Order Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m43_diff_sq (a b : F) : sq a - sq b = (a - b) * (a + b)
```

**LaTeX Mathematical Statement**:
$$a^2 - b^2 \;=\; (a - b)(a + b)$$

**How It Is Proved**: Expands `(a - b) * (a + b)` via `mul_add` and `sub_mul`, commutes `b * a = a * b`, and cancels cross-terms via `sub_add_sub_cancel`.

**Physical & Engineering Implications**: Powers both the polarization identity (`m43_polarization_identity`) and $\sqrt{}$-free positive square-order comparisons $b - a = (b^2 - a^2)/(b + a)$ (`m43_pos_le_of_sq_le`, `m43_pos_lt_of_sq_lt`).

### 43.16 `m43_sum_add_diff` (`Lines 31046–31052`) — *Foundational Polarization / Parallelogram / Square-Order Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m43_sum_add_diff (a b : F) : (a + b) + (a - b) = 2 * a
```

**LaTeX Mathematical Statement**:
$$(a + b) + (a - b) \;=\; 2\,a$$

**How It Is Proved**: Rewrites `a - b = a + (-b)`, regroups `(a + a) + (b + (-b))` via `add_add_add_comm`, cancels `b + (-b) = 0`, and folds `a + a = 2 * a` via `m43_two_mul`.

**Physical & Engineering Implications**: Recovers terminal voltage $2v = w_+ + w_-$ from forward and backward Riemann wave amplitudes.

### 43.17 `m43_sum_sub_diff` (`Lines 31054–31061`) — *Foundational Polarization / Parallelogram / Square-Order Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m43_sum_sub_diff (a b : F) : (a + b) - (a - b) = 2 * b
```

**LaTeX Mathematical Statement**:
$$(a + b) - (a - b) \;=\; 2\,b$$

**How It Is Proved**: Pushes negation across `-(a - b) = (-a) + b`, regroups `(a + (-a)) + (b + b)` via `add_add_add_comm`, cancels `a + (-a) = 0`, and folds `b + b = 2 * b`.

**Physical & Engineering Implications**: Recovers surge-scaled current $2 Z_0 i = w_+ - w_-$ from forward and backward Riemann wave amplitudes.

### 43.18 `m43_polarization_identity` (`Lines 31063–31069`) — *Foundational Polarization / Parallelogram / Square-Order Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m43_polarization_identity (a b : F) :
    sq (a + b) - sq (a - b) = 4 * (a * b)
```

**LaTeX Mathematical Statement**:
$$(a + b)^2 - (a - b)^2 \;=\; 4\,(a \cdot b)$$

**How It Is Proved**: Applies `m43_diff_sq (a + b) (a - b)` to factor `(a + b)² - (a - b)² = ((a + b) - (a - b)) * ((a + b) + (a - b))`, simplifies the two factors to `(2 * b) * (2 * a)` via `m43_sum_sub_diff` and `m43_sum_add_diff`, and multiplies `2 * 2 = 4` (`m43_two_mul_two`).

**Physical & Engineering Implications**: Simultaneously drives **three** central results of Module 43: (1) cross-wave Rayleigh dissipation interference, (2) Cayley unitarity defect $(2+x)^2 - (2-x)^2 = 8x$, and (3) exact AM-GM square completion $(\frac{\mathrm{d}R}{2Z_0} + \frac{\mathrm{d}G Z_0}{2})^2 - \mathrm{d}R\,\mathrm{d}G = (\frac{\mathrm{d}R}{2Z_0} - \frac{\mathrm{d}G Z_0}{2})^2$!

### 43.19 `m43_parallelogram_sq` (`Lines 31071–31083`) — *Foundational Polarization / Parallelogram / Square-Order Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m43_parallelogram_sq (a b : F) :
    sq (a + b) + sq (a - b) = 2 * (sq a + sq b)
```

**LaTeX Mathematical Statement**:
$$(a + b)^2 + (a - b)^2 \;=\; 2\,(a^2 + b^2)$$

**How It Is Proved**: Expands both squares via `mul_add` and `mul_sub`, regroups `((a + b) + (a - b)) * a + ((a + b) - (a - b)) * b`, simplifies to `(2 * a) * a + (2 * b) * b` via `m43_sum_add_diff` and `m43_sum_sub_diff`, and factors out `2`.

**Physical & Engineering Implications**: Diagonalizes total waveguide stored electromagnetic energy $\frac{1}{2}\mathrm{d}L\,i^2 + \frac{1}{2}\mathrm{d}C\,v^2 = \frac{1}{4}\mathrm{d}C\,w_+^2 + \frac{1}{4}\mathrm{d}C\,w_-^2$ without cross-terms (`emergent_heaviside_energy_dissipation_diagonalization`).

### 43.20 `m43_div_eq_div_iff` (`Lines 31085–31107`) — *Foundational Polarization / Parallelogram / Square-Order Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m43_div_eq_div_iff {a b c d : F} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b = c / d ↔ a * d = b * c
```

**LaTeX Mathematical Statement**:
$$(b \neq 0 \;\wedge\; d \neq 0) \;\Longrightarrow\; \left(\frac{a}{b} = \frac{c}{d} \;\Longleftrightarrow\; a \cdot d = b \cdot c\right)$$

**How It Is Proved**: Proves forward implication by rewriting `a * d = ((a / b) * b) * d = (c / d) * (d * b) = b * c` via `div_mul_cancel`, and reverse implication by right-cancelling `b * d ≠ 0` (`eq_of_mul_right_cancel`).

**Physical & Engineering Implications**: Equates Heaviside's cross-product balance $\mathrm{d}R\,\mathrm{d}C = \mathrm{d}L\,\mathrm{d}G$ with equal series/shunt decay time-constants $\mathrm{d}R/\mathrm{d}L = \mathrm{d}G/\mathrm{d}C$ (`emergent_heaviside_zero_backscatter_iff`).

### 43.21 `m43_sq_eq_zero_iff` (`Lines 31109–31127`) — *Foundational Polarization / Parallelogram / Square-Order Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m43_sq_eq_zero_iff {x : F} : sq x = 0 ↔ x = 0
```

**LaTeX Mathematical Statement**:
$$x^2 = 0 \;\Longleftrightarrow\; x = 0$$

**How It Is Proved**: Splits `OrderedField.lt_trichotomy x 0`: both `x < 0` and `0 < x` imply `0 < sq x` via `sq_pos_of_ne_zero`, contradicting `sq x = 0` via `lt_irrefl`; conversely `x = 0` gives `0 * 0 = 0`.

**Physical & Engineering Implications**: Extracts unique AM-GM equality condition $\frac{\mathrm{d}R}{2Z_0} = \frac{\mathrm{d}G Z_0}{2} \iff Z_0^2 = \mathrm{d}R/\mathrm{d}G$ from vanishing of $(\frac{\mathrm{d}R}{2Z_0} - \frac{\mathrm{d}G Z_0}{2})^2 = 0$ in Theorem 43.8.

### 43.22 `m43_div_nonneg` (`Lines 31129–31132`) — *Foundational Polarization / Parallelogram / Square-Order Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m43_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) :
    (0 : F) ≤ a / b
```

**LaTeX Mathematical Statement**:
$$(0 \le a \;\wedge\; 0 < b) \;\Longrightarrow\; 0 \le \frac{a}{b}$$

**How It Is Proved**: Rewrites `a / b = a * b⁻¹` via `div_eq_mul_inv` and applies `mul_nonneg ha (le_of_lt (inv_pos hb))`.

**Physical & Engineering Implications**: Certifies unconditional non-negativity of damping ratios and Cayley unitarity defect $1 - \lambda^2 \ge 0$.

### 43.23 `m43_lt_of_le_of_lt` (`Lines 31134–31139`) — *Foundational Polarization / Parallelogram / Square-Order Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m43_lt_of_le_of_lt {a b c : F} (hab : a ≤ b) (hbc : b < c) : a < c
```

**LaTeX Mathematical Statement**:
$$(a \le b \;\wedge\; b < c) \;\Longrightarrow\; a < c$$

**How It Is Proved**: Case-splits `a ≤ b` via `(le_iff_lt_or_eq a b).mp` into `a < b` (`OrderedField.lt_trans`) or `a = b` (direct rewrite).

**Physical & Engineering Implications**: Chains $\mathrm{d}R/\mathrm{d}G \le Z_1^2 < Z_1 Z_2$ to prove strict attenuation penalty in the over-loaded Pupin regime (`emergent_pupin_monotone_loading_regime_dichotomy`).

### 43.24 `m43_lt_of_lt_of_le` (`Lines 31141–31146`) — *Foundational Polarization / Parallelogram / Square-Order Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m43_lt_of_lt_of_le {a b c : F} (hab : a < b) (hbc : b ≤ c) : a < c
```

**LaTeX Mathematical Statement**:
$$(a < b \;\wedge\; b \le c) \;\Longrightarrow\; a < c$$

**How It Is Proved**: Case-splits `b ≤ c` via `(le_iff_lt_or_eq b c).mp` into `b < c` (`OrderedField.lt_trans`) or `b = c` (direct rewrite).

**Physical & Engineering Implications**: Chains $Z_1 Z_2 < Z_2^2 \le \mathrm{d}R/\mathrm{d}G$ to prove strict attenuation reduction in the under-loaded Pupin regime (`emergent_pupin_monotone_loading_regime_dichotomy`).

### 43.25 `m43_pos_le_of_sq_le` (`Lines 31148–31156`) — *Foundational Polarization / Parallelogram / Square-Order Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m43_pos_le_of_sq_le {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b)
    (hsq : sq a ≤ sq b) : a ≤ b
```

**LaTeX Mathematical Statement**:
$$(0 < a \;\wedge\; 0 < b \;\wedge\; a^2 \le b^2) \;\Longrightarrow\; a \le b$$

**How It Is Proved**: Converts `a ≤ b` to `0 ≤ b - a` (`hyst_sub_nonneg_iff.mp`), factors `b - a = (sq b - sq a) / (b + a)` via `m43_diff_sq` and `b + a > 0`, and applies `m43_div_nonneg`.

**Physical & Engineering Implications**: Allows $\sqrt{}$-free extraction of $\alpha(Z_{\mathrm{opt}}) \le \alpha(Z_0)$ from $\alpha(Z_{\mathrm{opt}})^2 = \mathrm{d}R\,\mathrm{d}G \le \alpha(Z_0)^2$ over any `OrderedField F` (even over $\mathbb{Q}$ where $\sqrt{\mathrm{d}R\,\mathrm{d}G}$ may not exist!).

### 43.26 `m43_pos_lt_of_sq_lt` (`Lines 31158–31166`) — *Foundational Polarization / Parallelogram / Square-Order Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m43_pos_lt_of_sq_lt {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b)
    (hsq : sq a < sq b) : a < b
```

**LaTeX Mathematical Statement**:
$$(0 < a \;\wedge\; 0 < b \;\wedge\; a^2 < b^2) \;\Longrightarrow\; a < b$$

**How It Is Proved**: Applies `lt_of_sub_pos`, rewrites `b - a = (sq b - sq a) / (b + a)` using `m43_diff_sq`, and applies `div_pos (sub_pos_of_lt hsq) (add_pos hb ha)`.

**Physical & Engineering Implications**: Deduces both $Z_{0,\mathrm{old}} < Z_{0,\mathrm{new}}$ from $Z_{0,\mathrm{old}}^2 < Z_{0,\mathrm{new}}^2$ and strict spatial attenuation improvement $\alpha(Z_{\mathrm{opt}}) < \alpha(Z_0)$ without requiring square-root closure in $F$.

### 43.27 `m43_pos_eq_of_sq_eq` (`Lines 31168–31172`) — *Foundational Polarization / Parallelogram / Square-Order Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m43_pos_eq_of_sq_eq {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b)
    (hsq : sq a = sq b) : a = b
```

**LaTeX Mathematical Statement**:
$$(0 < a \;\wedge\; 0 < b \;\wedge\; a^2 = b^2) \;\Longrightarrow\; a = b$$

**How It Is Proved**: Applies `m43_pos_le_of_sq_le` in both directions (`a ≤ b` and `b ≤ a`) and concludes `a = b` by `hyst_le_antisymm`.

**Physical & Engineering Implications**: Guarantees uniqueness of positive optimal surge impedance $Z_0 = Z_{\mathrm{opt}}$ whenever $Z_0^2 = Z_{\mathrm{opt}}^2 = \mathrm{d}R/\mathrm{d}G$.

### 43.28 `m43_bilinear_plus_minus` (`Lines 31174–31205`) — *Foundational Polarization / Parallelogram / Square-Order Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m43_bilinear_plus_minus (A B X Y : F) :
    (A + B) * (X + Y) + (A - B) * (X - Y) = 2 * (A * X + B * Y) ∧
    (A - B) * (X + Y) + (A + B) * (X - Y) = 2 * (A * X - B * Y)
```

**LaTeX Mathematical Statement**:
$$\begin{aligned} (A + B)(X + Y) + (A - B)(X - Y) &\;=\; 2\,(A X + B Y) \\ \wedge\quad (A - B)(X + Y) + (A + B)(X - Y) &\;=\; 2\,(A X - B Y) \end{aligned}$$

**How It Is Proved**: Expands both left-hand combinations in terms of `P := X + Y` and `M := X - Y`, regroups `A * (P + M) ± B * (P - M)`, and substitutes `P + M = 2 * X` (`m43_sum_add_diff`) and `P - M = 2 * Y` (`m43_sum_sub_diff`).

**Physical & Engineering Implications**: Exact algebraic engine transforming decoupled $(v, i)$ resistive and dielectric losses $2(\mathrm{d}G\,\bar{v} \pm \mathrm{d}R\,\bar{i}/Z_0)$ into the Riemann-wave self-damping $(\mathrm{d}G + \mathrm{d}R/Z_0^2)$ and cross-backscatter $(\mathrm{d}G - \mathrm{d}R/Z_0^2)$ operators!

### 43.29 `m43_div_sq_mul_cancel` (`Lines 31207–31218`) — *Foundational Polarization / Parallelogram / Square-Order Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m43_div_sq_mul_cancel {Z0 : F} (hZ0 : Z0 ≠ 0) (dR i_bar : F) :
    (dR / sq Z0) * (Z0 * i_bar) = (dR * i_bar) / Z0
```

**LaTeX Mathematical Statement**:
$$Z_0 \neq 0 \;\Longrightarrow\; \left(\frac{\mathrm{d}R}{Z_0^2}\right)(Z_0\,\bar{i}) \;=\; \frac{\mathrm{d}R\,\bar{i}}{Z_0}$$

**How It Is Proved**: Expands `/ sq Z0` using `div_eq_mul_inv` and `m43_inv_mul hZ0 hZ0` (`inv (Z0 * Z0) = inv Z0 * inv Z0`), cancels one `inv Z0 * Z0 = 1` factor via `inv_mul_cancel`, and refolds `(dR * i_bar) / Z0`.

**Physical & Engineering Implications**: Matches impedance units between `m43_bilinear_plus_minus` with $B = \mathrm{d}R/Z_0^2, Y = Z_0 \bar{i}$ and the $1/Z_0$-scaled Faraday resistance drop $(\mathrm{d}R\,\bar{i})/Z_0$.

### 43.30 `emergent_lossy_telegrapher_riemann_coupling_identity` (`Lines 31231–31345`) — *Emergent Heaviside Waveguide & Pupin Loading Theorem*

**Lean 4.15.0 Signature**:
```lean
theorem emergent_lossy_telegrapher_riemann_coupling_identity
    (dL dC dR dG Z0 dt v0 v1 i0 i1 v_bar i_bar dx_v dx_i : F)
    (hZ0 : (0 : F) < Z0)
    (_hdC : (0 : F) < dC)
    (hdL : dL = sq Z0 * dC)
    (hv_bar : v_bar = (v1 + v0) / 2)
    (hi_bar : i_bar = (i1 + i0) / 2)
    (h_faraday : dL * (i1 - i0) = dt * (dx_v - dR * i_bar))
    (h_gauss : dC * (v1 - v0) = dt * (dx_i - dG * v_bar)) :
    let w_plus_0 := heavisideWavePlus Z0 v0 i0
    let w_plus_1 := heavisideWavePlus Z0 v1 i1
    let w_minus_0 := heavisideWaveMinus Z0 v0 i0
    let w_minus_1 := heavisideWaveMinus Z0 v1 i1
    let w_plus_bar := (w_plus_1 + w_plus_0) / 2
    let w_minus_bar := (w_minus_1 + w_minus_0) / 2
    w_plus_bar = heavisideWavePlus Z0 v_bar i_bar ∧
    w_minus_bar = heavisideWaveMinus Z0 v_bar i_bar ∧
    2 * dC * (w_plus_1 - w_plus_0) =
      dt * (2 * (dx_i + dx_v / Z0) -
        ((dG + dR / sq Z0) * w_plus_bar + (dG - dR / sq Z0) * w_minus_bar)) ∧
    2 * dC * (w_minus_1 - w_minus_0) =
      dt * (2 * (dx_i - dx_v / Z0) -
        ((dG - dR / sq Z0) * w_plus_bar + (dG + dR / sq Z0) * w_minus_bar))
```

**LaTeX Mathematical Statement**:
$$\begin{aligned} &2\,\mathrm{d}C\,(w_{+,1} - w_{+,0}) \;=\; \Delta t\!\left[2\!\left(\Delta_x i + \frac{\Delta_x v}{Z_0}\right) - \left(\!\left(\mathrm{d}G + \frac{\mathrm{d}R}{Z_0^2}\right)\bar{w}_+ + \left(\mathrm{d}G - \frac{\mathrm{d}R}{Z_0^2}\right)\bar{w}_-\!\right)\right] \\ &\wedge\quad 2\,\mathrm{d}C\,(w_{-,1} - w_{-,0}) \;=\; \Delta t\!\left[2\!\left(\Delta_x i - \frac{\Delta_x v}{Z_0}\right) - \left(\!\left(\mathrm{d}G - \frac{\mathrm{d}R}{Z_0^2}\right)\bar{w}_+ + \left(\mathrm{d}G + \frac{\mathrm{d}R}{Z_0^2}\right)\bar{w}_-\!\right)\right] \end{aligned}$$

**How It Is Proved**: First verifies midpoint linearity `w_plus_bar = v_bar + Z0 * i_bar` and `w_minus_bar = v_bar - Z0 * i_bar`. Next substitutes `dL = sq Z0 * dC` into Faraday's law to obtain the scaled equation `dC * (Z0 * (i1 - i0)) = dt * (dx_v / Z0 - (dR * i_bar) / Z0)`. Adds and subtracts Gauss's displacement law `dC * (v1 - v0) = dt * (dx_i - dG * v_bar)` and rewrites `2 * (dG * v_bar ± (dR * i_bar)/Z0)` into `(dG ± dR / sq Z0)` Riemann combinations using `m43_bilinear_plus_minus` and `m43_div_sq_mul_cancel`.

**Physical & Engineering Implications**: **Exact Discrete Lossy Telegrapher Riemann Decomposition**: Exposes the physical origin of signal distortion on lossy copper cables: whenever $\mathrm{d}G - \mathrm{d}R/Z_0^2 \neq 0$, a forward wave $\bar{w}_+$ continuously sheds energy into a counter-propagating backward wake $\bar{w}_-$, which then re-scatters forward as a delayed dispersive tail (intersymbol interference)!

### 43.31 `emergent_heaviside_zero_backscatter_iff` (`Lines 31357–31419`) — *Emergent Heaviside Waveguide & Pupin Loading Theorem*

**Lean 4.15.0 Signature**:
```lean
theorem emergent_heaviside_zero_backscatter_iff
    {dL dC Z0 : F}
    (dR dG : F)
    (hZ0 : (0 : F) < Z0)
    (hdC : (0 : F) < dC)
    (hdL : dL = sq Z0 * dC) :
    (dG - dR / sq Z0 = 0 ↔ dR * dC = dL * dG) ∧
    (dR * dC = dL * dG ↔ dR / dL = dG / dC) ∧
    (dR * dC = dL * dG ↔ dR = sq Z0 * dG) ∧
    (∀ w_plus_bar : F, w_plus_bar ≠ 0 →
      ((dG - dR / sq Z0) * w_plus_bar = 0 ↔ dR * dC = dL * dG))
```

**LaTeX Mathematical Statement**:
$$\begin{aligned} &\left(\mathrm{d}G - \frac{\mathrm{d}R}{Z_0^2} = 0 \;\Longleftrightarrow\; \mathrm{d}R\,\mathrm{d}C = \mathrm{d}L\,\mathrm{d}G\right) \;\wedge\; \left(\mathrm{d}R\,\mathrm{d}C = \mathrm{d}L\,\mathrm{d}G \;\Longleftrightarrow\; \frac{\mathrm{d}R}{\mathrm{d}L} = \frac{\mathrm{d}G}{\mathrm{d}C}\right) \\ &\wedge\; \left(\mathrm{d}R\,\mathrm{d}C = \mathrm{d}L\,\mathrm{d}G \;\Longleftrightarrow\; \mathrm{d}R = Z_0^2\,\mathrm{d}G\right) \;\wedge\; \left(\forall \bar{w}_+ \neq 0,\; \left(\mathrm{d}G - \frac{\mathrm{d}R}{Z_0^2}\right)\bar{w}_+ = 0 \Longleftrightarrow \mathrm{d}R\,\mathrm{d}C = \mathrm{d}L\,\mathrm{d}G\right) \end{aligned}$$

**How It Is Proved**: Uses `dL = sq Z0 * dC` (`0 < dC`, `0 < Z0`) to cancel `dC ≠ 0` and prove `dR * dC = dL * dG ↔ dR = sq Z0 * dG`, chains `eq_div_iff_mul_eq` (`sq Z0 ≠ 0`) to prove `dG - dR / sq Z0 = 0 ↔ dR = sq Z0 * dG`, applies `m43_div_eq_div_iff` for `dR * dC = dL * dG ↔ dR / dL = dG / dC`, and cancels `w_plus_bar ≠ 0` via `eq_of_mul_right_cancel`.

**Physical & Engineering Implications**: **Oliver Heaviside's 1887 Distortionless Zero-Backscatter Theorem**: Proves that Heaviside's balance $R/L = G/C$ is not merely sufficient—it is **necessary and sufficient** for vanishing distributed wave cross-scattering between $+x$ and $-x$ modes!

### 43.32 `emergent_heaviside_dynamic_zero_wake_iff` (`Lines 31428–31536`) — *Emergent Heaviside Waveguide & Pupin Loading Theorem*

**Lean 4.15.0 Signature**:
```lean
theorem emergent_heaviside_dynamic_zero_wake_iff
    (dL dC dR dG Z0 dt v0 v1 i0 i1 v_bar i_bar dx_v dx_i : F)
    (hZ0 : (0 : F) < Z0)
    (hdC : (0 : F) < dC)
    (hdt : (0 : F) < dt)
    (hdR : (0 : F) ≤ dR)
    (hdG : (0 : F) ≤ dG)
    (hdL : dL = sq Z0 * dC)
    (hv_bar : v_bar = (v1 + v0) / 2)
    (hi_bar : i_bar = (i1 + i0) / 2)
    (h_faraday : dL * (i1 - i0) = dt * (dx_v - dR * i_bar))
    (h_gauss : dC * (v1 - v0) = dt * (dx_i - dG * v_bar))
    (h_advect_fwd : dx_v = Z0 * dx_i)
    (h_no_init_bwd : heavisideWaveMinus Z0 v0 i0 = 0)
    (h_active_fwd : ((heavisideWavePlus Z0 v1 i1 + heavisideWavePlus Z0 v0 i0) / 2) ≠ 0) :
    heavisideWaveMinus Z0 v1 i1 = 0 ↔ dR * dC = dL * dG
```

**LaTeX Mathematical Statement**:
$$\bigl(w_{-,0} = 0 \;\wedge\; \Delta_x v = Z_0\,\Delta_x i \;\wedge\; \bar{w}_+ \neq 0\bigr) \;\Longrightarrow\; \bigl(w_{-,1} = 0 \;\Longleftrightarrow\; \mathrm{d}R\,\mathrm{d}C = \mathrm{d}L\,\mathrm{d}G\bigr)$$

**How It Is Proved**: Substitutes `w_minus_0 = 0` and `dx_i - dx_v / Z0 = 0` into the backward Riemann evolution equation from Theorem 43.1, regrouping all `w_minus_1` terms into the linear balance `(4 * dC + dt * (dG + dR / sq Z0)) * w_minus_1 + (2 * dt) * ((dG - dR / sq Z0) * w_plus_bar) = 0`. Proves strict positivity `0 < 4 * dC + dt * (dG + dR / sq Z0)` from `0 < dC, 0 < dt, 0 ≤ dR, 0 ≤ dG`, and cancels non-zero prefactors via `m43_eq_of_mul_left_cancel` to invoke Theorem 43.2.

**Physical & Engineering Implications**: **Dynamic Backward-Wake Annihilation Theorem**: Certifies at the full Implicit-Midpoint integrator level that an initially pure forward pulse launches **zero reflected wake** ($w_{-,1} = 0$) after stepping through a lossy waveguide cell if and only if Heaviside's condition $\mathrm{d}R\,\mathrm{d}C = \mathrm{d}L\,\mathrm{d}G$ holds.

### 43.33 `emergent_heaviside_electric_magnetic_equipartition_loss` (`Lines 31547–31600`) — *Emergent Heaviside Waveguide & Pupin Loading Theorem*

**Lean 4.15.0 Signature**:
```lean
theorem emergent_heaviside_electric_magnetic_equipartition_loss
    {dL dC dR dG Z0 : F}
    (hZ0 : (0 : F) < Z0)
    (hdC : (0 : F) < dC)
    (hdL : dL = sq Z0 * dC)
    (h_heav : dR * dC = dL * dG) :
    dR = sq Z0 * dG ∧
    dR / dL = dG / dC ∧
    (∀ v i : F, v = Z0 * i →
      heavisideWaveMinus Z0 v i = 0 ∧
      (dC * sq v) / 2 = (dL * sq i) / 2 ∧
      (dL * sq i) / 2 + (dC * sq v) / 2 = dC * sq v) ∧
    (∀ v_bar i_bar : F, v_bar = Z0 * i_bar →
      dR * sq i_bar = dG * sq v_bar ∧
      dR * sq i_bar + dG * sq v_bar = 2 * (dG * sq v_bar))
```

**LaTeX Mathematical Statement**:
$$\mathrm{d}R\,\mathrm{d}C = \mathrm{d}L\,\mathrm{d}G \;\Longrightarrow\; \Bigl(v = Z_0 i \;\Longrightarrow\; w_- = 0 \;\wedge\; \frac{\mathrm{d}C\,v^2}{2} = \frac{\mathrm{d}L\,i^2}{2} \;\wedge\; \mathrm{d}R\,\bar{i}^2 = \mathrm{d}G\,\bar{v}^2\Bigr)$$

**How It Is Proved**: Extracts `dR = sq Z0 * dG` and `dR / dL = dG / dC` from Theorem 43.2. Under `v = Z0 * i`, expands `dC * sq (Z0 * i) = (sq Z0 * dC) * sq i = dL * sq i` via `m43_sq_mul` for exact electric-magnetic stored energy equality, and under `v_bar = Z0 * i_bar` expands `dR * sq i_bar = (sq Z0 * dG) * sq i_bar = dG * sq (Z0 * i_bar) = dG * sq v_bar` for exact resistive-dielectric loss equality.

**Physical & Engineering Implications**: **Physical Intuition Behind Heaviside's Balance**: Explains *why* $R C = L G$ prevents pulse distortion: a forward electromagnetic wave carries 50% electric energy and 50% magnetic energy; when $R = Z_0^2 G$, series copper resistance drains magnetic energy at the **exact same fractional rate** that shunt dielectric conductance drains electric energy, preserving the wave's $v/i = Z_0$ impedance ratio at every instant!

### 43.34 `emergent_heaviside_energy_dissipation_diagonalization` (`Lines 31612–31747`) — *Emergent Heaviside Waveguide & Pupin Loading Theorem*

**Lean 4.15.0 Signature**:
```lean
theorem emergent_heaviside_energy_dissipation_diagonalization
    {dL dC dR dG Z0 : F}
    (hZ0 : (0 : F) < Z0)
    (hdC : (0 : F) < dC)
    (hdL : dL = sq Z0 * dC)
    (v i v_bar i_bar : F) :
    let w_plus := heavisideWavePlus Z0 v i
    let w_minus := heavisideWaveMinus Z0 v i
    let w_plus_bar := heavisideWavePlus Z0 v_bar i_bar
    let w_minus_bar := heavisideWaveMinus Z0 v_bar i_bar
    (dL * sq i) / 2 + (dC * sq v) / 2 =
      (dC * sq w_plus) / 4 + (dC * sq w_minus) / 4 ∧
    4 * (dR * sq i_bar + dG * sq v_bar) =
      (dG + dR / sq Z0) * (sq w_plus_bar + sq w_minus_bar) +
        2 * ((dG - dR / sq Z0) * (w_plus_bar * w_minus_bar)) ∧
    (dR * dC = dL * dG →
      dR * sq i_bar + dG * sq v_bar =
        (dG * sq w_plus_bar) / 2 + (dG * sq w_minus_bar) / 2)
```

**LaTeX Mathematical Statement**:
$$\begin{aligned} &\frac{\mathrm{d}L\,i^2}{2} + \frac{\mathrm{d}C\,v^2}{2} \;=\; \frac{\mathrm{d}C\,w_+^2}{4} + \frac{\mathrm{d}C\,w_-^2}{4} \\ &\wedge\; 4\bigl(\mathrm{d}R\,\bar{i}^2 + \mathrm{d}G\,\bar{v}^2\bigr) \;=\; \left(\mathrm{d}G + \frac{\mathrm{d}R}{Z_0^2}\right)(\bar{w}_+^2 + \bar{w}_-^2) + 2\left(\mathrm{d}G - \frac{\mathrm{d}R}{Z_0^2}\right)(\bar{w}_+\,\bar{w}_-) \\ &\wedge\; \left(\mathrm{d}R\,\mathrm{d}C = \mathrm{d}L\,\mathrm{d}G \;\Longrightarrow\; \mathrm{d}R\,\bar{i}^2 + \mathrm{d}G\,\bar{v}^2 = \frac{\mathrm{d}G\,\bar{w}_+^2}{2} + \frac{\mathrm{d}G\,\bar{w}_-^2}{2}\right) \end{aligned}$$

**How It Is Proved**: Proves stored energy diagonalization unconditionally via `m43_parallelogram_sq v (Z0 * i)`. Combines `m43_parallelogram_sq` and `m43_polarization_identity` on `w_plus_bar ± w_minus_bar` (`= 2 * v_bar` and `2 * Z0 * i_bar`) to derive the exact Rayleigh dissipation interference term `2 * (dG - dR / sq Z0) * (w_plus_bar * w_minus_bar)`, which vanishes identically under `dR * dC = dL * dG` via Theorem 43.2.

**Physical & Engineering Implications**: **Simultaneous Hamiltonian & Rayleigh Diagonalization**: Shows that while stored Hamiltonian energy always diagonalizes in Riemann $(w_+, w_-)$ coordinates, the Rayleigh dissipation quadratic form diagonalizes simultaneously **if and only if** Heaviside's condition holds—eliminating dissipative cross-talk between counter-propagating full-duplex signals.

### 43.35 `emergent_heaviside_uniform_cayley_attenuation` (`Lines 31763–31922`) — *Emergent Heaviside Waveguide & Pupin Loading Theorem*

**Lean 4.15.0 Signature**:
```lean
theorem emergent_heaviside_uniform_cayley_attenuation
    (dL dC dR dG Z0 dt v0 v1 i0 i1 v_bar i_bar dx_v dx_i : F)
    (hZ0 : (0 : F) < Z0)
    (hdC : (0 : F) < dC)
    (hdL : dL = sq Z0 * dC)
    (h_heav : dR * dC = dL * dG)
    (hv_bar : v_bar = (v1 + v0) / 2)
    (hi_bar : i_bar = (i1 + i0) / 2)
    (h_faraday : dL * (i1 - i0) = dt * (dx_v - dR * i_bar))
    (h_gauss : dC * (v1 - v0) = dt * (dx_i - dG * v_bar)) :
    let gamma := dG / dC
    let lam := heavisideCayleyFactor dt gamma
    let w_plus_0 := heavisideWavePlus Z0 v0 i0
    let w_plus_1 := heavisideWavePlus Z0 v1 i1
    let w_minus_0 := heavisideWaveMinus Z0 v0 i0
    let w_minus_1 := heavisideWaveMinus Z0 v1 i1
    let w_plus_bar := (w_plus_1 + w_plus_0) / 2
    let w_minus_bar := (w_minus_1 + w_minus_0) / 2
    dR / dL = gamma ∧
    dC * (w_plus_1 - w_plus_0) = dt * ((dx_i + dx_v / Z0) - dG * w_plus_bar) ∧
    dC * (w_minus_1 - w_minus_0) = dt * ((dx_i - dx_v / Z0) - dG * w_minus_bar) ∧
    (dx_i + dx_v / Z0 = 0 → (0 : F) < dt → (0 : F) ≤ gamma →
      (0 : F) < 2 + dt * gamma ∧
      w_plus_1 = ((2 - dt * gamma) / (2 + dt * gamma)) * w_plus_0 ∧
      1 - sq lam = (4 * (2 * (dt * gamma))) / sq (2 + dt * gamma) ∧
      sq lam ≤ 1) ∧
    ((0 : F) < dt → (0 : F) < gamma → sq lam < 1)
```

**LaTeX Mathematical Statement**:
$$\begin{aligned} \mathrm{d}R\,\mathrm{d}C = \mathrm{d}L\,\mathrm{d}G \;\Longrightarrow\;& \mathrm{d}C(w_{\pm,1} - w_{\pm,0}) = \Delta t\!\left[\left(\Delta_x i \pm \frac{\Delta_x v}{Z_0}\right) - \mathrm{d}G\,\bar{w}_\pm\right] \\ &\wedge\; \left(\Delta_x i + \frac{\Delta_x v}{Z_0} = 0 \;\Longrightarrow\; w_{+,1} = \underbrace{\frac{2 - \Delta t\,\gamma}{2 + \Delta t\,\gamma}}_{\lambda}\,w_{+,0} \;\wedge\; 1 - \lambda^2 = \frac{8\,\Delta t\,\gamma}{(2 + \Delta t\,\gamma)^2} \ge 0\right) \\ &\wedge\; \bigl(\Delta t > 0 \;\wedge\; \gamma > 0 \;\Longrightarrow\; \lambda^2 < 1\bigr) \end{aligned}$$

**How It Is Proved**: Substitutes `dG - dR / sq Z0 = 0` and `dG + dR / sq Z0 = 2 * dG` into Theorem 43.1 and cancels `2 ≠ 0` (`m43_eq_of_mul_left_cancel`) to obtain complete forward/backward wave decoupling. Under `dx_i + dx_v / Z0 = 0`, solves `(2 + dt * gamma) * w_plus_1 = (2 - dt * gamma) * w_plus_0` with `0 < 2 + dt * gamma`, and computes `1 - sq lam` via `m43_sq_div`, `m43_sub_div`, and `m43_polarization_identity 2 (dt * gamma)`.

**Physical & Engineering Implications**: **Exact Frequency-Independent Cayley Contraction**: Proves that under Heaviside's condition, Implicit-Midpoint time integration scales every co-moving wave amplitude by a single universal scalar $\lambda = (2 - \Delta t\,\gamma)/(2 + \Delta t\,\gamma)$ with $|\lambda| \le 1$ ($< 1$ for $\gamma > 0$) for *any* $\Delta t > 0$—achieving unconditional A-stability and zero numerical dispersion.

### 43.36 `emergent_heaviside_multimode_shape_preservation` (`Lines 31932–31984`) — *Emergent Heaviside Waveguide & Pupin Loading Theorem*

**Lean 4.15.0 Signature**:
```lean
theorem emergent_heaviside_multimode_shape_preservation
    {K : Nat} (dt gamma : F) (w_plus_0 w_plus_1 : Fin K → F)
    (h_uniform : ∀ k : Fin K, w_plus_1 k = heavisideCayleyFactor dt gamma * w_plus_0 k) :
    let lam := heavisideCayleyFactor dt gamma
    (∀ j k : Fin K, w_plus_1 j * w_plus_0 k = w_plus_1 k * w_plus_0 j) ∧
    finSum K (fun k => sq (w_plus_1 k)) =
      sq lam * finSum K (fun k => sq (w_plus_0 k)) ∧
    ((0 : F) < dt → (0 : F) < gamma →
      ∀ k0 : Fin K, w_plus_0 k0 ≠ 0 →
        finSum K (fun k => sq (w_plus_1 k)) < finSum K (fun k => sq (w_plus_0 k)))
```

**LaTeX Mathematical Statement**:
$$\begin{aligned} &\bigl(\forall k < K,\; w_{+,1}(k) = \lambda\,w_{+,0}(k)\bigr) \\ &\Longrightarrow\; \bigl(\forall j\,k,\; w_{+,1}(j)\,w_{+,0}(k) = w_{+,1}(k)\,w_{+,0}(j)\bigr) \;\wedge\; \sum_{k=0}^{K-1} w_{+,1}(k)^2 = \lambda^2 \sum_{k=0}^{K-1} w_{+,0}(k)^2 \end{aligned}$$

**How It Is Proved**: Proves cross-ratio invariance `(lam * w0 j) * w0 k = (lam * w0 k) * w0 j` by associativity and commutativity of multiplication, factors `sq lam` out of the `L²` sum via `mul_finSum` and `m43_sq_mul`, and proves strict `L²` energy contraction when `0 < dt, 0 < gamma` and `w_plus_0 k0 ≠ 0` using `sq lam < 1` and `finSum_pos_of_pos_at`.

**Physical & Engineering Implications**: **Multi-Harmonic Pulse Shape Fidelity**: Because every Fourier or wavelet mode $k \in \{0, \dots, K-1\}$ attenuates by the *exact same* frequency-independent factor $\lambda$, all relative harmonic amplitude ratios are preserved identically—explaining why Heaviside-balanced cables transmit sharp telegraph/high-speed digital edges attenuated in amplitude but **undistorted in shape**!

### 43.37 `emergent_heaviside_minimizes_spatial_wave_attenuation` (`Lines 32001–32152`) — *Emergent Heaviside Waveguide & Pupin Loading Theorem*

**Lean 4.15.0 Signature**:
```lean
theorem emergent_heaviside_minimizes_spatial_wave_attenuation
    {dR dG Z0 : F}
    (hdR : (0 : F) < dR)
    (hdG : (0 : F) < dG)
    (hZ0 : (0 : F) < Z0) :
    sq (spatialWaveAtten dR dG Z0) - dR * dG =
      sq (dR / (2 * Z0) - (dG * Z0) / 2) ∧
    (0 : F) < spatialWaveAtten dR dG Z0 ∧
    dR * dG ≤ sq (spatialWaveAtten dR dG Z0) ∧
    (sq (spatialWaveAtten dR dG Z0) = dR * dG ↔ sq Z0 = dR / dG) ∧
    (∀ dL dC : F, (0 : F) < dC → dL = sq Z0 * dC →
      (sq (spatialWaveAtten dR dG Z0) = dR * dG ↔ dR * dC = dL * dG)) ∧
    (∀ Z_opt : F, (0 : F) < Z_opt → sq Z_opt = dR / dG →
      spatialWaveAtten dR dG Z_opt = dG * Z_opt ∧
      spatialWaveAtten dR dG Z_opt ≤ spatialWaveAtten dR dG Z0 ∧
      (Z0 ≠ Z_opt → spatialWaveAtten dR dG Z_opt < spatialWaveAtten dR dG Z0))
```

**LaTeX Mathematical Statement**:
$$\begin{aligned} &\alpha_{\mathrm{spatial}}(Z_0)^2 - \mathrm{d}R\,\mathrm{d}G \;=\; \left(\frac{\mathrm{d}R}{2 Z_0} - \frac{\mathrm{d}G\,Z_0}{2}\right)^2 \;\ge\; 0 \;\wedge\; \left(\alpha_{\mathrm{spatial}}(Z_0)^2 = \mathrm{d}R\,\mathrm{d}G \;\Longleftrightarrow\; Z_0^2 = \frac{\mathrm{d}R}{\mathrm{d}G} \;\Longleftrightarrow\; \mathrm{d}R\,\mathrm{d}C = \mathrm{d}L\,\mathrm{d}G\right) \\ &\wedge\; \Bigl(Z_{\mathrm{opt}}^2 = \frac{\mathrm{d}R}{\mathrm{d}G} \;\Longrightarrow\; \alpha_{\mathrm{spatial}}(Z_{\mathrm{opt}}) = \mathrm{d}G\,Z_{\mathrm{opt}} \;\wedge\; \forall Z_0 \neq Z_{\mathrm{opt}},\; \alpha_{\mathrm{spatial}}(Z_{\mathrm{opt}}) < \alpha_{\mathrm{spatial}}(Z_0)\Bigr) \end{aligned}$$

**How It Is Proved**: Applies `m43_polarization_identity` to `a := dR / (2 * Z0)` and `b := (dG * Z0) / 2` where `4 * (a * b) = dR * dG` (`Z0` cancels!), proving `sq (a + b) - dR * dG = sq (a - b) ≥ 0`. Uses `m43_sq_eq_zero_iff` and `m43_div_eq_div_iff` to show equality holds iff `sq Z0 = dR / dG` (and iff `dR * dC = dL * dG`), then lifts squared inequalities to unsquared inequalities via `m43_pos_le_of_sq_le`, `m43_pos_lt_of_sq_lt`, and `m43_pos_eq_of_sq_eq`.

**Physical & Engineering Implications**: **Global AM-GM Minimum of Spatial Attenuation**: Reveals a second miracle of Heaviside's 1887 balance: for fixed copper resistance $\mathrm{d}R$ and insulation leakage $\mathrm{d}G$, tuning the reactive ratio $Z_0 = \sqrt{\mathrm{d}L/\mathrm{d}C}$ to Heaviside's point $Z_{\mathrm{opt}} = \sqrt{\mathrm{d}R/\mathrm{d}G}$ not only eliminates dispersion—it simultaneously achieves the **strict global minimum spatial attenuation** $\alpha_{\min} = \sqrt{\mathrm{d}R\,\mathrm{d}G}$!

### 43.38 `emergent_pupin_inductive_loading_reduces_attenuation` (`Lines 32169–32263`) — *Emergent Heaviside Waveguide & Pupin Loading Theorem*

**Lean 4.15.0 Signature**:
```lean
theorem emergent_pupin_inductive_loading_reduces_attenuation
    {dR dG dL dC Z0_old Z0_new : F}
    (hdR : (0 : F) < dR)
    (hdG : (0 : F) < dG)
    (_hdL : (0 : F) < dL)
    (hdC : (0 : F) < dC)
    (h_resistive : dL * dG < dR * dC)
    (hZ_old_pos : (0 : F) < Z0_old)
    (hZ_old_sq : dL = sq Z0_old * dC)
    (hZ_new_pos : (0 : F) < Z0_new)
    (hZ_new_sq : dL + pupinLoadingInductance dR dG dL dC = sq Z0_new * dC) :
    let L_pupin := pupinLoadingInductance dR dG dL dC
    let dL_new := dL + L_pupin
    (0 : F) < L_pupin ∧
    dR * dC = dL_new * dG ∧
    dR / dL_new = dG / dC ∧
    dL / dC < dL_new / dC ∧
    dL_new / dC = dR / dG ∧
    Z0_old < Z0_new ∧
    (dG * Z0_old) / 2 < dR / (2 * Z0_old) ∧
    sq (spatialWaveAtten dR dG Z0_new) = dR * dG ∧
    spatialWaveAtten dR dG Z0_new < spatialWaveAtten dR dG Z0_old
```

**LaTeX Mathematical Statement**:
$$\begin{aligned} &\mathrm{d}L\,\mathrm{d}G < \mathrm{d}R\,\mathrm{d}C \;\Longrightarrow\; 0 < L_{\mathrm{Pupin}} = \frac{\mathrm{d}R\,\mathrm{d}C - \mathrm{d}L\,\mathrm{d}G}{\mathrm{d}G} \;\wedge\; \mathrm{d}R\,\mathrm{d}C = (\mathrm{d}L + L_{\mathrm{Pupin}})\mathrm{d}G \;\wedge\; Z_{0,\mathrm{old}} < Z_{0,\mathrm{new}} \\ &\wedge\; \frac{\mathrm{d}G\,Z_{0,\mathrm{old}}}{2} < \frac{\mathrm{d}R}{2 Z_{0,\mathrm{old}}} \;\wedge\; \alpha_{\mathrm{spatial}}(Z_{0,\mathrm{new}})^2 = \mathrm{d}R\,\mathrm{d}G \;\wedge\; \alpha_{\mathrm{spatial}}(Z_{0,\mathrm{new}}) < \alpha_{\mathrm{spatial}}(Z_{0,\mathrm{old}}) \end{aligned}$$

**How It Is Proved**: Proves `0 < L_pupin` from `dL * dG < dR * dC` and `0 < dG`, verifies `(dL + L_pupin) * dG = dR * dC` by `div_mul_cancel`, deduces `Z0_old < Z0_new` via `m43_pos_lt_of_sq_lt`, proves initial series-resistance dominance `(dG * Z0_old) / 2 < dR / (2 * Z0_old)` from `dG * sq Z0_old < dR`, and invokes Theorem 43.8 (`emergent_heaviside_minimizes_spatial_wave_attenuation`) with `Z0_old ≠ Z0_new` to prove strict attenuation reduction down to `sq alpha = dR * dG`.

**Physical & Engineering Implications**: **Michael Pupin's 1899 Transcontinental Telephone Loading-Coil Theorem**: Formally explains one of the foundational breakthroughs of telecommunications history: ordinary twisted-pair telephone cables are heavily resistance-dominated ($\mathrm{d}L\,\mathrm{d}G \ll \mathrm{d}R\,\mathrm{d}C$). Inserting periodic series Pupin inductance coils raises surge impedance $Z_0$, reducing line current $i = v/Z_0$ for a given signal power and slashing copper $I^2 R$ attenuation by 3×–5× while simultaneously eliminating voice dispersion!

### 43.39 `emergent_pupin_monotone_loading_regime_dichotomy` (`Lines 32277–32379`) — *Emergent Heaviside Waveguide & Pupin Loading Theorem*

**Lean 4.15.0 Signature**:
```lean
theorem emergent_pupin_monotone_loading_regime_dichotomy
    {dR dG Z1 Z2 : F}
    (_hdR : (0 : F) < dR)
    (hdG : (0 : F) < dG)
    (hZ1 : (0 : F) < Z1)
    (hZ2 : (0 : F) < Z2) :
    spatialWaveAtten dR dG Z1 - spatialWaveAtten dR dG Z2 =
      ((Z2 - Z1) * (dR - dG * (Z1 * Z2))) / (2 * (Z1 * Z2)) ∧
    (Z1 < Z2 → sq Z2 ≤ dR / dG →
      spatialWaveAtten dR dG Z2 < spatialWaveAtten dR dG Z1) ∧
    (Z1 < Z2 → dR / dG ≤ sq Z1 →
      spatialWaveAtten dR dG Z1 < spatialWaveAtten dR dG Z2)
```

**LaTeX Mathematical Statement**:
$$\begin{aligned} &\alpha_{\mathrm{spatial}}(Z_1) - \alpha_{\mathrm{spatial}}(Z_2) \;=\; \frac{(Z_2 - Z_1)\bigl(\mathrm{d}R - \mathrm{d}G\,(Z_1 Z_2)\bigr)}{2\,Z_1 Z_2} \\ &\wedge\; \left(Z_1 < Z_2 \;\wedge\; Z_2^2 \le \frac{\mathrm{d}R}{\mathrm{d}G} \;\Longrightarrow\; \alpha_{\mathrm{spatial}}(Z_2) < \alpha_{\mathrm{spatial}}(Z_1)\right) \\ &\wedge\; \left(Z_1 < Z_2 \;\wedge\; \frac{\mathrm{d}R}{\mathrm{d}G} \le Z_1^2 \;\Longrightarrow\; \alpha_{\mathrm{spatial}}(Z_1) < \alpha_{\mathrm{spatial}}(Z_2)\right) \end{aligned}$$

**How It Is Proved**: Clears the denominator `2 * (Z1 * Z2) > 0` via `eq_div_iff_mul_eq` and factors `(dR * Z2 + M * Z1) - (dR * Z1 + M * Z2) = (Z2 - Z1) * (dR - M)` where `M := dG * (Z1 * Z2)`. For `Z1 < Z2` and `sq Z2 ≤ dR / dG`, proves `Z1 * Z2 < sq Z2 ≤ dR / dG` (`m43_lt_of_lt_of_le`), so `0 < dR - dG * (Z1 * Z2)` and `alpha(Z2) < alpha(Z1)`; for `dR / dG ≤ sq Z1 < Z1 * Z2` (`m43_lt_of_le_of_lt`), proves `0 < dG * (Z1 * Z2) - dR` and `alpha(Z1) < alpha(Z2)`.

**Physical & Engineering Implications**: **$\sqrt{}$-Free Under-Loaded vs. Over-Loaded Engineering Design Rule**: Proves without needing $\sqrt{\mathrm{d}R/\mathrm{d}G} \in F$ that *any* partial inductive loading up to Heaviside's threshold monotonically reduces cable loss, whereas **over-loading** past $Z_{\mathrm{opt}}^2 = \mathrm{d}R/\mathrm{d}G$ pushes voltage too high, causing shunt dielectric insulation leakage $\frac{1}{2}\mathrm{d}G\,Z_0$ to outweigh copper savings and degrade attenuation.