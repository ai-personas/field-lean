# Module 35: Emergent Riemann Travelling-Wave Poynting Splitting, Fresnel Wave-Junction Scattering Power Unitarity, Quarter-Wave / Matched Reflection Annihilation, & Cavity Electromagnetic Radiation Pressure

## Visual Proof & Implication Series (Module 35)

### 1. Labeled Educational Infographic — Gouy-Stodola Exergy Destruction, 3D Maxwell-Yee Exact Sequence & Batteries/Hall Circulators (Modules 21–36)
![Module 35 Educational Infographic](../../graphics/infographic_11_exergy_3d_yee_circulator_m21_m36.jpg)

### 2. Three-Panel Quantitative Step-by-Step Proof & Implication Storyboard
![Module 35 3-Panel Visual Proof Storyboard](../../graphics/proof_series_m35.png)

### 3. Physical Domain & Hardware Architecture Plate
![Module 35 Physical Architecture Plate](../../graphics/fig_02_maxwell_yee_cochain_lattice.jpg)

> **Lean 4.15.0 Module Source**: [`lean/modules/Module_35_Emergent_Riemann_Travelling_Wave_Poynting_Splitt.lean`](../../lean/modules/Module_35_Emergent_Riemann_Travelling_Wave_Poynting_Splitt.lean) (853 lines, **20 machine-verified theorems**, `0 sorryAx`, `0 Classical.choice`)


**Source Location:** `axiomatic_circuits.lean`, lines `20331–21182` (`section TravellingWaveScatteringAndRadiationPressureModule`)  
**Algebraic Foundation:** Stock Lean 4.15.0 (zero Mathlib) over an arbitrary constructive `OrderedField F` (zero complex numbers, zero square roots, and zero transcendental trigonometric postulates)  
**Inventory:** `0` structures, `2` definitions, `20` theorems (`13` constructive field/polarization helpers + `7` core emergent wave-scattering and radiation-pressure theorems; `0` private theorems)

![Riemann-Fresnel Wave Scattering](../../graphics/fig_06_heaviside_waveguide_rotating_field.jpg)

## Intuitive Visual Walkthrough

Classical microwave and optical waveguide textbooks typically introduce complex phasors ($e^{j\omega t}$), transcendental sinusoids, and square-root characteristic impedances ($Z_0 = \sqrt{l/c}$) before deriving travelling-wave scattering, Fresnel reflection/transmission, quarter-wave transformers, or radiation pressure. Module 35 shows that **all four phenomena emerge purely algebraically over any `OrderedField F`** from KVL/KCL continuity, the quadratic polarization identity, and discrete Faraday/Gauss conservation:

1. **Riemann Forward/Backward Wave Poynting Splitting:** For any waveguide or transmission-line port state $(v, i)$ with surge impedance $Z_0 \neq 0$, the Riemann characteristic invariants $a = v + Z_0 i$ (forward $+x$ wave) and $b = v - Z_0 i$ (backward $-x$ wave) form an exact algebraic bijection ($v = \frac{1}{2}(a + b)$, $i = \frac{1}{2 Z_0}(a - b)$). By the quadratic polarization identity $(x + y)^2 - (x - y)^2 = 4xy$, instantaneous Poynting power $P = v i$ splits **without cross-terms** into forward minus backward wave fluxes:
   $$v i = \frac{a^2}{4 Z_0} - \frac{b^2}{4 Z_0}$$
   Terminating in an Ohmic boundary $v = R_L i$ yields $b = \Gamma a$ with $\Gamma = \frac{R_L - Z_0}{R_L + Z_0}$, enforcing $|\Gamma|^2 \le 1$ for all $R_L \ge 0$ and the exact **Silver-Müller matched-load condition** $b = 0 \iff R_L = Z_0$.
2. **Fresnel Wave-Junction Scattering & Power Unitarity ($|\Gamma|^2 + \frac{Z_1}{Z_2}|\mathrm{T}|^2 = 1$):** At an abrupt lossless junction between two media/waveguides $Z_1 > 0$ and $Z_2 > 0$, enforcing **only** potential continuity ($v_1 = v_2$) and KCL ($i_1 = i_2$) determines the $2 \times 2$ Fresnel scattering matrix:
   $$\begin{pmatrix} b_1 \\ b_2 \end{pmatrix} = \begin{pmatrix} \frac{Z_2 - Z_1}{Z_2 + Z_1} & \frac{2 Z_1}{Z_2 + Z_1} \\ \frac{2 Z_2}{Z_2 + Z_1} & \frac{Z_1 - Z_2}{Z_2 + Z_1} \end{pmatrix} \begin{pmatrix} a_1 \\ a_2 \end{pmatrix}$$
   Equating Poynting fluxes across the interface ($v_1 i_1 = v_2 i_2$) immediately proves **exact scattering power unitarity** $\frac{b_1^2}{4 Z_1} + \frac{b_2^2}{4 Z_2} = \frac{a_1^2}{4 Z_1} + \frac{a_2^2}{4 Z_2}$ ($S^\dagger Z^{-1} S = Z^{-1}$) and the **Fresnel energy conservation law**:
   $$|\Gamma|^2 + \frac{Z_1}{Z_2} |\mathrm{T}|^2 = \left(\frac{Z_2 - Z_1}{Z_2 + Z_1}\right)^2 + \frac{Z_1}{Z_2}\left(\frac{2 Z_2}{Z_2 + Z_1}\right)^2 = 1$$
3. **Quarter-Wave Impedance Matching ($Z_q^2 = Z_1 Z_2$):** Transporting in-phase/quadrature $(c, s)$ Riemann waves across a $\lambda/4$ section of characteristic impedance $Z_q$ (`Z_qw`) acts as a $90^\circ$ symplectic rotation $(x_c, x_s) \mapsto (x_s, -x_c)$. This swaps voltage and current envelopes ($v_{L,c} = Z_q i_{0,s}$, $Z_q i_{L,c} = v_{0,s}$), conserving cycle-averaged Poynting power while inverting load resistance $Z_2 = R_L$ into input impedance $Z_{\mathrm{in}} = Z_q^2 / Z_2$. Feeding from source impedance $Z_1$ annihilates reflections on **both** quadrature channels if and only if the **geometric-mean matching law** $Z_q^2 = Z_1 Z_2$ (`sq Z_qw = Z1 * R_L`) holds—requiring zero square roots in $F$!
4. **Electromagnetic Cavity Radiation Pressure:** Displacing a movable perfectly conducting waveguide mirror from $\ell_0$ to $\ell_1 > \ell_0$ keeps surge impedance squared $(l_{\mathrm{pul}} \ell)/(c_{\mathrm{pul}} \ell) = l_{\mathrm{pul}}/c_{\mathrm{pul}}$ invariant while conserving trapped magnetic flux $\Phi_0 = l_{\mathrm{pul}} \ell_0 i_0 = l_{\mathrm{pul}} \ell_1 i_1$ ($v_{\mathrm{in}} = 0$) and trapped dielectric charge $Q_0 = c_{\mathrm{pul}} \ell_0 v_0 = c_{\mathrm{pul}} \ell_1 v_1$ ($i_{\mathrm{in}} = 0$). Both stored magnetic and electric energies drop strictly during expansion, performing positive mechanical work equal to the **Maxwell-stress outward radiation pressure force**
   $$F_{\mathrm{rad,EM}} = \frac{1}{2} l_{\mathrm{pul}} (i_0 i_1) + \frac{1}{2} c_{\mathrm{pul}} (v_0 v_1) > 0 \qquad \text{times } (\ell_1 - \ell_0)$$

```mermaid
flowchart LR
  Port["Waveguide Port (v, i) & Surge Impedance Z0"]
  Riemann["Riemann Invariants (a = v + Z0 i, b = v - Z0 i)"]
  Poynting["Poynting Flux Splitting (v i = a^2/(4 Z0) - b^2/(4 Z0))"]
  SM["Silver-Muller Match (b = 0 <=> R_L = Z0; |Gamma|^2 <= 1)"]
  Fresnel["Fresnel 2-Port Junction (|Gamma|^2 + (Z1/Z2)|Tau|^2 = 1)"]
  QWave["Quarter-Wave Section (Z_in = Z_q^2 / Z2; Match <=> Z_q^2 = Z1 Z2)"]
  Piston["Movable Cavity Mirror (ell_0 -> ell_1, Flux Phi_0 & Charge Q_0)"]
  RadPress["Outward Maxwell Radiation Pressure (F_rad = (l i0 i1 + c v0 v1)/2 > 0)"]

  Port --> Riemann
  Riemann --> Poynting
  Poynting --> SM
  Poynting --> Fresnel
  SM --> QWave
  Fresnel --> QWave
  Port --> Piston
  Piston --> RadPress
```

## Definitions (`0` Structures, `2` Definitions)

### 1. `waveFwd` (Lines `20339–20340`)

```lean
def waveFwd (Z0 v i : F) : F :=
  v + Z0 * i
```

**Mathematical Formulation:**
$$a := \operatorname{waveFwd}(Z_0, v, i) = v + Z_0 i$$
Forward ($+x$) Riemann characteristic electromagnetic travelling-wave amplitude referenced to surge impedance $Z_0$.

### 2. `waveBwd` (Lines `20344–20345`)

```lean
def waveBwd (Z0 v i : F) : F :=
  v - Z0 * i
```

**Mathematical Formulation:**
$$b := \operatorname{waveBwd}(Z_0, v, i) = v - Z_0 i$$
Backward ($-x$) Riemann characteristic electromagnetic travelling-wave amplitude referenced to surge impedance $Z_0$.

## Complete Theorem Catalog (100% Coverage: 20 Theorems)

### Part I: Constructive Ordered-Field & Quadratic Polarization Helpers (`m32_*`)

#### 1. `m32_two_mul` (Lines `20347–20349`)

```lean
theorem m32_two_mul (a : F) : (2 : F) * a = a + a
```

**Mathematical Statement:**
$$\forall a \in F, \quad 2a = a + a$$

- **How It Is Proved:** Unfolds `(2 : F)` as `1 + 1` via `show (1 + 1) * a = a + a` and rewrites with `add_mul` and `one_mul`.
- **Physical & Engineering Implications:** Doubles wave amplitudes when summing or differencing forward and backward Riemann characteristics.

#### 2. `m32_two_mul_two` (Lines `20351–20354`)

```lean
theorem m32_two_mul_two : (2 : F) * 2 = 4
```

**Mathematical Statement:**
$$2 \cdot 2 = 4 \quad \text{in } F$$

- **How It Is Proved:** Unfolds `2` and `4` via `(1 + 1)` sums, distributes with `mul_add` and `mul_one`, and closes definitionally by `rfl`.
- **Physical & Engineering Implications:** Produces the canonical denominator factor $4 Z_0$ in the travelling-wave Poynting flux $a^2 / (4 Z_0)$ and the numerator $4 Z_1 Z_2$ in Fresnel transmission power.

#### 3. `m32_eq_of_mul_left_cancel` (Lines `20356–20358`)

```lean
theorem m32_eq_of_mul_left_cancel {k a b : F} (hk : k ≠ 0) (h : k * a = k * b) : a = b
```

**Mathematical Statement:**
$$k \neq 0 \land k a = k b \implies a = b$$

- **How It Is Proved:** Reduces left-cancellation to `eq_of_mul_right_cancel hk` by commuting $k$ to the right via `mul_comm`.
- **Physical & Engineering Implications:** Clears non-zero denominators such as $D = Z_2 + Z_1 > 0$, $2 \neq 0$, and $R_L > 0$ when solving Fresnel junction and quarter-wave boundary equations.

#### 4. `m32_add_div` (Lines `20360–20361`)

```lean
theorem m32_add_div (a b c : F) : a / c + b / c = (a + b) / c
```

**Mathematical Statement:**
$$\frac{a}{c} + \frac{b}{c} = \frac{a + b}{c}$$

- **How It Is Proved:** Rewrites division as multiplication by `inv c` (`div_eq_mul_inv`) and factors `(a + b) * inv c` via `← add_mul`.
- **Physical & Engineering Implications:** Combines reflected power fraction $(Z_2 - Z_1)^2 / (Z_2 + Z_1)^2$ and transmitted power fraction $4 Z_2 Z_1 / (Z_2 + Z_1)^2$ over their common denominator $(Z_2 + Z_1)^2$.

#### 5. `m32_sub_div` (Lines `20363–20364`)

```lean
theorem m32_sub_div (a b c : F) : a / c - b / c = (a - b) / c
```

**Mathematical Statement:**
$$\frac{a}{c} - \frac{b}{c} = \frac{a - b}{c}$$

- **How It Is Proved:** Rewrites division via `div_eq_mul_inv` and factors `(a - b) * inv c` via `← sub_mul`.
- **Physical & Engineering Implications:** Combines forward minus backward wave power fluxes $\frac{a^2}{4 Z_0} - \frac{b^2}{4 Z_0} = \frac{a^2 - b^2}{4 Z_0}$.

#### 6. `m32_diff_sq` (Lines `20366–20373`)

```lean
theorem m32_diff_sq (a b : F) : sq a - sq b = (a - b) * (a + b)
```

**Mathematical Statement:**
$$a^2 - b^2 = (a - b)(a + b)$$

- **How It Is Proved:** Unfolds `sq`, expands `(a - b) * (a + b)` via `mul_add` and `sub_mul`, commutes `b * a` to `a * b` (`mul_comm`), and cancels the middle cross-terms via `sub_add_sub_cancel`.
- **Physical & Engineering Implications:** Factors the difference of forward and backward squared wave invariants into $(a - b)(a + b) = (2 Z_0 i)(2 v)$.

#### 7. `m32_sum_add_diff` (Lines `20375–20381`)

```lean
theorem m32_sum_add_diff (a b : F) : (a + b) + (a - b) = 2 * a
```

**Mathematical Statement:**
$$(a + b) + (a - b) = 2a$$

- **How It Is Proved:** Rewrites `a - b = a + (-b)`, regroups into `(a + a) + (b + (-b))` via `add_add_add_comm`, cancels `b + (-b) = 0` (`add_neg_cancel`), and folds `a + a = 2 * a` via `(m32_two_mul a).symm`.
- **Physical & Engineering Implications:** Recovers twice the port voltage $(v + Z_0 i) + (v - Z_0 i) = 2v$ from the sum of forward and backward waves.

#### 8. `m32_sum_sub_diff` (Lines `20383–20390`)

```lean
theorem m32_sum_sub_diff (a b : F) : (a + b) - (a - b) = 2 * b
```

**Mathematical Statement:**
$$(a + b) - (a - b) = 2b$$

- **How It Is Proved:** Distributes negation over `-(a - b) = (-a) + b` (`sub_eq_add_neg`, `neg_add`, `neg_neg`), regroups into `(a + (-a)) + (b + b)` via `add_add_add_comm`, cancels `a + (-a) = 0`, and folds `2 * b`.
- **Physical & Engineering Implications:** Recovers twice the surge-scaled current $(v + Z_0 i) - (v - Z_0 i) = 2 Z_0 i$ from the difference of forward and backward waves.

#### 9. `m32_polarization_identity` (Lines `20392–20398`)

```lean
theorem m32_polarization_identity (a b : F) :
    sq (a + b) - sq (a - b) = 4 * (a * b)
```

**Mathematical Statement:**
$$(a + b)^2 - (a - b)^2 = 4ab$$

- **How It Is Proved:** Factors `sq (a + b) - sq (a - b)` via `m32_diff_sq`, simplifies the two factors to `(2 * b) * (2 * a)` using `m32_sum_sub_diff` and `m32_sum_add_diff`, regroups `(2 * 2) * (b * a)` via `mul_mul_mul_comm`, and applies `m32_two_mul_two` and `mul_comm`.
- **Physical & Engineering Implications:** **Master algebraic engine of Module 35**: diagonalizes the indefinite bilinear Poynting product $v \cdot (Z_0 i)$ into orthogonal forward and backward quadratic wave norms $(v + Z_0 i)^2 - (v - Z_0 i)^2$, and likewise proves $(Z_2 - Z_1)^2 + 4 Z_2 Z_1 = (Z_2 + Z_1)^2$ for Fresnel unitarity.

#### 10. `m32_inv_mul` (Lines `20400–20408`)

```lean
theorem m32_inv_mul {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    inv (a * b) = inv a * inv b
```

**Mathematical Statement:**
$$a \neq 0 \land b \neq 0 \implies (ab)^{-1} = a^{-1} b^{-1}$$

- **How It Is Proved:** Cancels `a * b ≠ 0` (`mul_ne_zero ha hb`) on the right via `eq_of_mul_right_cancel`, showing both sides multiply with `a * b` to `1` using `inv_mul_cancel` and `mul_mul_mul_comm`.
- **Physical & Engineering Implications:** Enables fraction multiplication in arbitrary ordered fields without built-in field automation.

#### 11. `m32_div_mul_div` (Lines `20410–20413`)

```lean
theorem m32_div_mul_div (a b c d : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d)
```

**Mathematical Statement:**
$$b \neq 0 \land d \neq 0 \implies \frac{a}{b} \cdot \frac{c}{d} = \frac{ac}{bd}$$

- **How It Is Proved:** Expands divisions via `div_eq_mul_inv`, permutes factors via `mul_mul_mul_comm`, and folds `inv b * inv d = inv (b * d)` using `← m32_inv_mul hb hd`.
- **Physical & Engineering Implications:** Multiplies impedance ratios $(Z_1 / Z_2) \cdot \mathrm{T}^2$ in Fresnel scattering and cancels cavity length $\ell / \ell = 1$ in $(l_{\mathrm{pul}} \ell) / (c_{\mathrm{pul}} \ell)$.

#### 12. `m32_sq_div` (Lines `20415–20417`)

```lean
theorem m32_sq_div (a b : F) (hb : b ≠ 0) :
    sq (a / b) = sq a / sq b
```

**Mathematical Statement:**
$$b \neq 0 \implies \left(\frac{a}{b}\right)^2 = \frac{a^2}{b^2}$$

- **How It Is Proved:** Specializes `m32_div_mul_div a b a b hb hb`.
- **Physical & Engineering Implications:** Expands squared reflection and transmission coefficients $\Gamma^2 = (Z_2 - Z_1)^2 / (Z_2 + Z_1)^2$ and $\mathrm{T}^2 = (2 Z_2)^2 / (Z_2 + Z_1)^2$.

#### 13. `m32_div_self` (Lines `20419–20420`)

```lean
theorem m32_div_self {a : F} (ha : a ≠ 0) : a / a = 1
```

**Mathematical Statement:**
$$a \neq 0 \implies \frac{a}{a} = 1$$

- **How It Is Proved:** Rewrites `a / a` to `a * inv a` via `div_eq_mul_inv` and closes with `mul_inv_cancel ha`.
- **Physical & Engineering Implications:** Normalizes $(Z_2 + Z_1)^2 / (Z_2 + Z_1)^2 = 1$ in Fresnel power unitarity and $\ell / \ell = 1$ in piston surge-impedance invariance.

### Part II: Riemann Wave Splitting, Matched Termination & Fresnel Scattering Unitarity

#### 14. `emergent_riemann_wave_reconstruction` — Theorem 35.1 (Lines `20425–20442`)

```lean
theorem emergent_riemann_wave_reconstruction {Z0 : F} (hZ0 : Z0 ≠ 0) (v i : F) :
    (waveFwd Z0 v i + waveBwd Z0 v i) / 2 = v ∧
    (waveFwd Z0 v i - waveBwd Z0 v i) / (2 * Z0) = i
```

**Mathematical Statement:**
$$Z_0 \neq 0 \implies \frac{\operatorname{waveFwd}(Z_0, v, i) + \operatorname{waveBwd}(Z_0, v, i)}{2} = v \quad \land \quad \frac{\operatorname{waveFwd}(Z_0, v, i) - \operatorname{waveBwd}(Z_0, v, i)}{2 Z_0} = i$$

- **How It Is Proved:** Unfolds `waveFwd` and `waveBwd`, collapses numerator sum and difference to `2 * v` (`m32_sum_add_diff`) and `2 * (Z0 * i) = i * (2 * Z0)` (`m32_sum_sub_diff`, `mul_assoc`, `mul_comm`), and cancels `2 ≠ 0` and `2 * Z0 ≠ 0` via `mul_div_cancel_right`.
- **Physical & Engineering Implications:** Proves that transforming between lumped circuit port variables $(v, i)$ and distributed travelling-wave amplitudes $(a, b)$ is an **exact lossless linear isomorphism**—forming the foundation of Wave Digital Filters (WDFs), S-parameter VNA calibration, and transmission-line matrix (TLM) solvers.

#### 15. `emergent_riemann_poynting_wave_splitting` — Theorem 35.2 (Lines `20449–20464`)

```lean
theorem emergent_riemann_poynting_wave_splitting {Z0 : F} (hZ0 : Z0 ≠ 0) (v i : F) :
    v * i = sq (waveFwd Z0 v i) / (4 * Z0) - sq (waveBwd Z0 v i) / (4 * Z0)
```

**Mathematical Statement:**
$$Z_0 \neq 0 \implies v i = \frac{\big(\operatorname{waveFwd}(Z_0, v, i)\big)^2}{4 Z_0} - \frac{\big(\operatorname{waveBwd}(Z_0, v, i)\big)^2}{4 Z_0}$$

- **How It Is Proved:** Combines the right-hand fractions over `4 * Z0` via `m32_sub_div`, applies `m32_polarization_identity v (Z0 * i)` to rewrite the numerator as `4 * (v * (Z0 * i)) = (v * i) * (4 * Z0)`, and cancels `4 * Z0 ≠ 0` via `mul_div_cancel_right`.
- **Physical & Engineering Implications:** Shows that even when counter-propagating waves interfere to form high-VSWR standing waves with local voltage maxima and nodes, **net instantaneous electromagnetic power flux decouples additively** into forward wave power $P_+ = a^2 / (4 Z_0)$ minus backward wave power $P_- = b^2 / (4 Z_0)$ with zero interference cross-power.

#### 16. `emergent_silver_muller_matched_termination_zero_reflection` — Theorem 35.3 (Lines `20474–20535`)

```lean
theorem emergent_silver_muller_matched_termination_zero_reflection
    {Z0 R_L v i : F}
    (hZ0 : (0 : F) < Z0) (hRL : (0 : F) ≤ R_L) (h_ohm : v = R_L * i) :
    waveBwd Z0 v i = ((R_L - Z0) / (R_L + Z0)) * waveFwd Z0 v i ∧
    (i ≠ 0 → (waveBwd Z0 v i = 0 ↔ R_L = Z0)) ∧
    (R_L = Z0 → waveBwd Z0 v i = 0) ∧
    sq (waveBwd Z0 v i) ≤ sq (waveFwd Z0 v i) ∧
    ((0 : F) < R_L → waveFwd Z0 v i ≠ 0 → sq (waveBwd Z0 v i) < sq (waveFwd Z0 v i))
```

**Mathematical Statement:**
At boundary $v = R_L i$ ($Z_0 > 0, R_L \ge 0$):
$$\begin{aligned}
(1)\quad & b = \frac{R_L - Z_0}{R_L + Z_0} a \\
(2)\quad & (i \neq 0 \implies (b = 0 \iff R_L = Z_0)) \land (R_L = Z_0 \implies b = 0) \\
(3)\quad & b^2 \le a^2 \quad \text{and} \quad (R_L > 0 \land a \neq 0 \implies b^2 < a^2)
\end{aligned}$$

- **How It Is Proved:** Substitutes `v = R_L * i` to factor `a = (R_L + Z0) * i` and `b = (R_L - Z0) * i`, obtaining the reflection coefficient via `div_mul_cancel` with `R_L + Z0 > 0`. Right-cancelling `i ≠ 0` gives `b = 0 ↔ R_L = Z0`. Using `m32_polarization_identity`, derives `sq a - sq b = (4 * Z0) * (R_L * sq i)`, which is $\ge 0$ for $R_L \ge 0$ and strictly $> 0$ when $R_L > 0$ and $a \neq 0$ (which forces $i \neq 0$).
- **Physical & Engineering Implications:** Formally establishes the 1D **Silver-Müller / Engquist-Majda absorbing boundary condition** ($R_L = Z_0$) used to truncate FDTD electromagnetic simulation grids without spurious reflections, as well as passive return-loss boundedness ($|\Gamma| \le 1$) for all passive terminations from short ($R_L = 0, \Gamma = -1$) to matched ($R_L = Z_0, \Gamma = 0$) to arbitrarily high resistance.

#### 17. `emergent_fresnel_junction_scattering_and_unitarity` — Theorem 35.4 (Lines `20553–20719`)

```lean
theorem emergent_fresnel_junction_scattering_and_unitarity
    {Z1 Z2 v1 v2 i1 i2 : F}
    (hZ1 : (0 : F) < Z1) (hZ2 : (0 : F) < Z2)
    (h_v_cont : v1 = v2) (h_kcl : i1 = i2) :
    let a1 := waveFwd Z1 v1 i1
    let a2 := waveBwd Z2 v2 i2
    let b1 := waveBwd Z1 v1 i1
    let b2 := waveFwd Z2 v2 i2
    b1 = ((Z2 - Z1) / (Z2 + Z1)) * a1 + ((2 * Z1) / (Z2 + Z1)) * a2 ∧
    b2 = ((2 * Z2) / (Z2 + Z1)) * a1 + ((Z1 - Z2) / (Z2 + Z1)) * a2 ∧
    sq b1 / (4 * Z1) + sq b2 / (4 * Z2) = sq a1 / (4 * Z1) + sq a2 / (4 * Z2) ∧
    sq ((Z2 - Z1) / (Z2 + Z1)) + (Z1 / Z2) * sq ((2 * Z2) / (Z2 + Z1)) = 1 ∧
    (a2 = 0 →
      b1 = ((Z2 - Z1) / (Z2 + Z1)) * a1 ∧
      b2 = ((2 * Z2) / (Z2 + Z1)) * a1)
```

**Mathematical Statement:**
For $v_1 = v_2$ and $i_1 = i_2$ across surge impedances $Z_1, Z_2 > 0$:
$$b_1 = \frac{Z_2 - Z_1}{Z_2 + Z_1} a_1 + \frac{2 Z_1}{Z_2 + Z_1} a_2, \qquad b_2 = \frac{2 Z_2}{Z_2 + Z_1} a_1 + \frac{Z_1 - Z_2}{Z_2 + Z_1} a_2$$
$$\frac{b_1^2}{4 Z_1} + \frac{b_2^2}{4 Z_2} = \frac{a_1^2}{4 Z_1} + \frac{a_2^2}{4 Z_2}, \qquad \underbrace{\left(\frac{Z_2 - Z_1}{Z_2 + Z_1}\right)^2}_{|\Gamma|^2} + \frac{Z_1}{Z_2} \underbrace{\left(\frac{2 Z_2}{Z_2 + Z_1}\right)^2}_{|\mathrm{T}|^2} = 1$$

- **How It Is Proved:** Expresses incoming waves in terms of outgoing waves and `i1` (`a1 = b1 + 2 Z1 i1`, `a2 = b1 - (Z2 - Z1) i1`; and analogously for `b2`), then multiplies by $D = Z_2 + Z_1 > 0$ (`m32_eq_of_mul_left_cancel`) so the $i_1$ cross-terms cancel identically (`hb1_eq`, `hb2_eq`). Scattering power unitarity equates `emergent_riemann_poynting_wave_splitting` on side 1 ($v_1 i_1 = P_{a1} - P_{b1}$) and side 2 ($v_2 i_2 = P_{b2} - P_{a2}$) via $v_1 = v_2, i_1 = i_2$ and rearranges to $P_{b1} + P_{b2} = P_{a1} + P_{a2}$. The Fresnel identity simplifies $(Z_1/Z_2)((2 Z_2)/D)^2 = 4 Z_2 Z_1 / D^2$ (`m32_sq_div`, `m32_div_mul_div`, `m32_div_self`), adds $(Z_2 - Z_1)^2 / D^2$ via `m32_add_div`, and collapses $(Z_2 - Z_1)^2 + 4 Z_2 Z_1 = (Z_2 + Z_1)^2$ via `m32_polarization_identity`.
- **Physical & Engineering Implications:** Unifies normal-incidence **optical Fresnel reflection/transmission** ($Z = \eta_0 / n$) and **RF transmission-line step-discontinuity S-parameters**. Crucially, it explains why voltage transmission $\mathrm{T} = 2 Z_2 / (Z_2 + Z_1)$ can exceed $1$ (up to $2$ when stepping into a higher-impedance line $Z_2 \gg Z_1$) without violating energy conservation: power flux scales inversely with surge impedance, so $|\Gamma|^2 + (Z_1 / Z_2)|\mathrm{T}|^2 = 1$ always holds identically!

### Part III: Quarter-Wave Impedance Matching & Cavity Electromagnetic Radiation Pressure

#### 18. `emergent_quarter_wave_impedance_inversion_and_reflection_annihilation` — Theorem 35.5 (Lines `20738–20863`)

```lean
theorem emergent_quarter_wave_impedance_inversion_and_reflection_annihilation
    {Z1 Z_qw R_L v0_c v0_s i0_c i0_s vL_c vL_s iL_c iL_s : F}
    (hZ1 : (0 : F) < Z1) (hZqw : (0 : F) < Z_qw) (hRL : (0 : F) < R_L)
    (h_fwd_c : waveFwd Z_qw vL_c iL_c = waveFwd Z_qw v0_s i0_s)
    (h_fwd_s : waveFwd Z_qw vL_s iL_s = -(waveFwd Z_qw v0_c i0_c))
    (h_bwd_c : waveBwd Z_qw v0_c i0_c = waveBwd Z_qw vL_s iL_s)
    (h_bwd_s : waveBwd Z_qw v0_s i0_s = -(waveBwd Z_qw vL_c iL_c)) :
    (v0_c * i0_c + v0_s * i0_s = vL_c * iL_c + vL_s * iL_s) ∧
    (vL_c = R_L * iL_c → vL_s = R_L * iL_s →
      v0_c = (sq Z_qw / R_L) * i0_c ∧
      v0_s = (sq Z_qw / R_L) * i0_s ∧
      (i0_c ≠ 0 → (waveBwd Z1 v0_c i0_c = 0 ↔ sq Z_qw = Z1 * R_L)) ∧
      (sq Z_qw = Z1 * R_L → waveBwd Z1 v0_c i0_c = 0 ∧ waveBwd Z1 v0_s i0_s = 0))
```

**Mathematical Statement:**
Under $90^\circ$ quarter-wave transport of quadrature pairs $(c, s)$ along surge impedance $Z_q = Z_{\mathrm{qw}} > 0$ into load $Z_2 = R_L > 0$ fed by source waveguide $Z_1 > 0$:
$$\begin{aligned}
(1)\quad & v_{0,c} i_{0,c} + v_{0,s} i_{0,s} = v_{L,c} i_{L,c} + v_{L,s} i_{L,s} \\
(2)\quad & v_{0,c} = \frac{Z_q^2}{R_L} i_{0,c} \quad \land \quad v_{0,s} = \frac{Z_q^2}{R_L} i_{0,s} \\
(3)\quad & \big(i_{0,c} \neq 0 \implies (\operatorname{waveBwd}(Z_1, v_{0,c}, i_{0,c}) = 0 \iff Z_q^2 = Z_1 R_L)\big) \\
(4)\quad & Z_q^2 = Z_1 R_L \implies \operatorname{waveBwd}(Z_1, v_{0,c}, i_{0,c}) = 0 \land \operatorname{waveBwd}(Z_1, v_{0,s}, i_{0,s}) = 0
\end{aligned}$$

- **How It Is Proved:** Adds and subtracts the quarter-cycle-shifted forward and backward wave equations via `m32_sum_add_diff`, `m32_sum_sub_diff`, and `m32_eq_of_mul_left_cancel two_ne_zero` to derive the ABCD quarter-wave gyrator-like relations: `vL_c = Z_qw * i0_s`, `Z_qw * iL_c = v0_s`, `vL_s = -(Z_qw * i0_c)`, and `Z_qw * iL_s = -v0_c`. Multiplying pairs immediately proves `v0_c * i0_c + v0_s * i0_s = vL_c * iL_c + vL_s * iL_s`. Imposing `vL = R_L * iL` and cancelling `R_L ≠ 0` yields `v0 = (sq Z_qw / R_L) * i0` on both quadratures. Applying `emergent_silver_muller_matched_termination_zero_reflection` with effective input resistance `R_in = sq Z_qw / R_L` equates `R_in = Z1 ↔ sq Z_qw = Z1 * R_L`.
- **Physical & Engineering Implications:** Proves **quarter-wave impedance transformation** ($Z_{\mathrm{in}} = Z_q^2 / Z_2$) and **anti-reflection coating / RF quarter-wave matching** ($Z_q = \sqrt{Z_1 Z_2}$, equivalently $n_{\mathrm{coating}} = \sqrt{n_1 n_2}$ on optical lenses!) over any constructive `OrderedField` without complex numbers or square roots.

#### 19. `emergent_waveguide_piston_radiation_pressure` — Theorem 35.6 (Lines `20885–21000`)

```lean
theorem emergent_waveguide_piston_radiation_pressure
    {l_pul c_pul ell_0 ell_1 dt v_in i0 i1 : F}
    (hl : (0 : F) < l_pul) (hc : (0 : F) < c_pul)
    (hell0 : (0 : F) < ell_0) (hell1 : (0 : F) < ell_1)
    (h_expand : ell_0 < ell_1)
    (h_faraday : (l_pul * ell_1) * i1 - (l_pul * ell_0) * i0 = dt * v_in)
    (h_short : v_in = 0)
    (hi0 : i0 ≠ 0) :
    let Phi_0 := (l_pul * ell_0) * i0
    let F_rad_secant := sq Phi_0 / (2 * l_pul * (ell_0 * ell_1))
    (l_pul * ell_0) / (c_pul * ell_0) = l_pul / c_pul ∧
    (l_pul * ell_1) / (c_pul * ell_1) = l_pul / c_pul ∧
    (l_pul * ell_1) * i1 = Phi_0 ∧
    ((l_pul * ell_0) * sq i0) / 2 - ((l_pul * ell_1) * sq i1) / 2 =
      (sq Phi_0 * (ell_1 - ell_0)) / (2 * l_pul * (ell_0 * ell_1)) ∧
    F_rad_secant = (l_pul * (i0 * i1)) / 2 ∧
    (0 : F) < F_rad_secant ∧
    (0 : F) < (l_pul * (i0 * i1)) / 2 ∧
    (0 : F) < ((l_pul * ell_0) * sq i0) / 2 - ((l_pul * ell_1) * sq i1) / 2
```

**Mathematical Statement:**
For variable cavity length $0 < \ell_0 < \ell_1$ with $L(\ell) = l_{\mathrm{pul}} \ell$, $C(\ell) = c_{\mathrm{pul}} \ell$, shorted boundary $v_{\mathrm{in}} = 0$, and $i_0 \neq 0$:
$$\frac{L(\ell_k)}{C(\ell_k)} = \frac{l_{\mathrm{pul}}}{c_{\mathrm{pul}}}, \qquad (l_{\mathrm{pul}} \ell_1) i_1 = \Phi_0 := (l_{\mathrm{pul}} \ell_0) i_0$$
$$U_M(\ell_0) - U_M(\ell_1) = F_{\mathrm{rad,secant}} (\ell_1 - \ell_0) > 0, \qquad F_{\mathrm{rad,secant}} = \frac{\Phi_0^2}{2 l_{\mathrm{pul}} \ell_0 \ell_1} = \frac{l_{\mathrm{pul}} (i_0 i_1)}{2} > 0$$

- **How It Is Proved:** Surge-impedance invariance cancels $\ell_k / \ell_k = 1$ via `m32_div_mul_div` and `m32_div_self`. Setting $v_{\mathrm{in}} = 0$ in `h_faraday` proves flux conservation `(l_pul * ell_1) * i1 = Phi_0`. Clearing $D = 2 l_{\mathrm{pul}} \ell_0 \ell_1 > 0$ via `eq_of_mul_right_cancel` proves both the magnetic energy drop identity $\Delta U_M = \Phi_0^2 (\ell_1 - \ell_0) / D$ and the secant force equivalence $F_{\mathrm{rad,secant}} = \frac{1}{2} l_{\mathrm{pul}} (i_0 i_1)$. Strict positivity follows from `sq_pos_of_ne_zero` on $\Phi_0 \neq 0$ and `sub_pos_of_lt h_expand`.
- **Physical & Engineering Implications:** Derives **cavity optomechanical magnetic radiation pressure** from discrete Faraday flux conservation: as a superconducting or metallic cavity mirror expands adiabatically at constant trapped flux $\Phi_0$, the current drops ($i_1 = (\ell_0/\ell_1) i_0$) and magnetic energy $U_M = \Phi_0^2 / (2 l_{\mathrm{pul}} \ell)$ decreases inversely with length—matching the adiabatic Boltzmann-Ehrenfest invariant $U / \omega = \text{const}$ since fundamental mode frequency scales as $\omega(\ell) \propto 1/\ell$.

#### 20. `emergent_dual_electromagnetic_cavity_piston_pressure` — Theorem 35.7 (Lines `21011–21180`)

```lean
theorem emergent_dual_electromagnetic_cavity_piston_pressure
    {l_pul c_pul ell_0 ell_1 dt v_in i_in i0 i1 v0 v1 : F}
    (hl : (0 : F) < l_pul) (hc : (0 : F) < c_pul)
    (hell0 : (0 : F) < ell_0) (hell1 : (0 : F) < ell_1)
    (h_expand : ell_0 < ell_1)
    (h_faraday : (l_pul * ell_1) * i1 - (l_pul * ell_0) * i0 = dt * v_in)
    (h_short_mag : v_in = 0)
    (h_gauss : (c_pul * ell_1) * v1 - (c_pul * ell_0) * v0 = dt * i_in)
    (h_open_elec : i_in = 0) :
    let U_EM_0 := ((l_pul * ell_0) * sq i0) / 2 + ((c_pul * ell_0) * sq v0) / 2
    let U_EM_1 := ((l_pul * ell_1) * sq i1) / 2 + ((c_pul * ell_1) * sq v1) / 2
    let F_rad_EM := (l_pul * (i0 * i1)) / 2 + (c_pul * (v0 * v1)) / 2
    U_EM_0 - U_EM_1 = F_rad_EM * (ell_1 - ell_0) ∧
    (0 : F) ≤ F_rad_EM ∧
    ((i0 ≠ 0 ∨ v0 ≠ 0) → (0 : F) < F_rad_EM ∧ (0 : F) < U_EM_0 - U_EM_1)
```

**Mathematical Statement:**
With simultaneous trapped magnetic flux $(l_{\mathrm{pul}} \ell_1) i_1 = (l_{\mathrm{pul}} \ell_0) i_0$ ($v_{\mathrm{in}} = 0$) and trapped electric displacement charge $(c_{\mathrm{pul}} \ell_1) v_1 = (c_{\mathrm{pul}} \ell_0) v_0$ ($i_{\mathrm{in}} = 0$) for $0 < \ell_0 < \ell_1$:
$$U_{\mathrm{EM}}(\ell_0) - U_{\mathrm{EM}}(\ell_1) = F_{\mathrm{rad,EM}} (\ell_1 - \ell_0), \qquad F_{\mathrm{rad,EM}} := \frac{l_{\mathrm{pul}}(i_0 i_1)}{2} + \frac{c_{\mathrm{pul}}(v_0 v_1)}{2} \ge 0$$
$$\text{and} \qquad (i_0 \neq 0 \lor v_0 \neq 0) \implies F_{\mathrm{rad,EM}} > 0 \land U_{\mathrm{EM}}(\ell_0) - U_{\mathrm{EM}}(\ell_1) > 0$$

- **How It Is Proved:** Proves flux invariance `h_flux_inv` from `h_faraday` and charge invariance `h_charge_inv` from `h_gauss`. Rewrites both force components into manifestly non-negative squared-invariant forms $\frac{1}{2} l_{\mathrm{pul}} (i_0 i_1) = \Phi_0^2 / (2 l_{\mathrm{pul}} \ell_0 \ell_1) \ge 0$ and $\frac{1}{2} c_{\mathrm{pul}} (v_0 v_1) = Q_0^2 / (2 c_{\mathrm{pul}} \ell_0 \ell_1) \ge 0$. Proves separate exact discrete work balances `h_mag_work` and `h_elec_work` by cancelling `2 ≠ 0` and substituting `h_flux_inv` / `h_charge_inv`, summing them via `← sub_add_sub_comm` and `← add_mul`. Strict positivity splits `i0 ≠ 0 ∨ v0 ≠ 0` to prove either $\Phi_0^2 > 0$ or $Q_0^2 > 0$.
- **Physical & Engineering Implications:** Recovers the full 1D **Maxwell Stress Tensor radiation pressure** $P_{\mathrm{rad}} = u_{\mathrm{mag}} + u_{\mathrm{elec}}$ (equal to the total linear electromagnetic energy density!) governing LIGO Fabry-Pérot interferometer mirror back-action, superconducting RF (SRF) particle-accelerator Lorentz-force detuning, and cavity optomechanical cooling.