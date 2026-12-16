# Module 47: Emergent Drude-Langmuir Plasma Oscillations, Superconducting London-Meissner Spatial Flux Screening, & Relativistic Einstein-Sommerfeld Waveguide Dispersion

## Visual Proof & Implication Series (Module 47)

### 1. Labeled Educational Infographic — Foster Reactance Synthesis, Manley-Rowe, Kron Schur Metric & 16-Domain OmniPhysical Unification (Modules 37–48)
![Module 47 Educational Infographic](../../graphics/infographic_12_foster_kron_omniphysical_m37_m48.jpg)

### 2. Three-Panel Quantitative Step-by-Step Proof & Implication Storyboard
![Module 47 3-Panel Visual Proof Storyboard](../../graphics/proof_series_m47.png)

### 3. Physical Domain & Hardware Architecture Plate
![Module 47 Physical Architecture Plate — Cryogenic Type-I Superconducting Cylinder Expelling Magnetic Flux via London-Meissner Screening Currents](../../graphics/m47_london_meissner_screening_hero.jpg)

> **Lean 4.15.0 Module Source**: [`lean/modules/Module_47_Emergent_Drude_Langmuir_Plasma_Oscillations_Supe.lean`](../../lean/modules/Module_47_Emergent_Drude_Langmuir_Plasma_Oscillations_Supe.lean) (457 lines, **13 machine-verified theorems**, `0 sorryAx`, `0 Classical.choice`)

**Source File:** `axiomatic_circuits.lean` (Lines `36905–37360`)  
**Section:** `PlasmaLondonMeissnerAndRelativisticDispersionModule`  
**Typeclass Foundation:** `variable {F : Type u} [OrderedField F]` (Stock Lean 4.15.0 `Init`-only, zero Mathlib, zero `Classical.choice`, `#print axioms` clean)  
**Declaration Inventory:** `0` Structures, `3` Definitions, `13` Theorems (`0` `private theorem`s — 100% public & machine-audited)

![London-Meissner Flux Expulsion & Plasma Dispersion](../../graphics/fig_04_josephson_squid_meissner.jpg)

---

## 1. Intuitive Visual Walkthrough

What happens when we stop treating charge carriers in a wire, ionosphere, or superconductor as massless fluid particles and remember that every electron (or Cooper pair) carries finite rest mass $m_e > 0$? Module 47 shows that **a single microscopic physical fact — carrier kinetic inertia $\Lambda = \frac{m_e}{n_e e^2} > 0$ (discovered experimentally by Tolman & Stewart in 1916 and elevated to quantum electrodynamics by Fritz and Heinz London in 1935) — simultaneously generates three iconic phenomena across plasma physics, superconductivity, and relativistic electromagnetics**:

1. **Tolman-Stewart / London Carrier Inertia & the Exact $\omega_p^2 \lambda_L^2 = c_0^2$ Product Law (`emergent_plasma_and_london_parameters_pos`)**:  
   Accelerating a gas of carriers of mass $m_e > 0$, density $n_e > 0$, and charge $e \ne 0$ requires an electric field $E = \Lambda \frac{\partial J}{\partial t}$ where $\Lambda = \frac{m_e}{n_e e^2}$ acts as a local **kinetic inductance density**. Coupling $\Lambda$ to vacuum permittivity $\varepsilon_0 > 0$ defines the squared Langmuir plasma frequency $\omega_p^2 = \frac{1}{\varepsilon_0 \Lambda} = \frac{n_e e^2}{\varepsilon_0 m_e} > 0$; coupling $\Lambda$ to vacuum permeability $\mu_0 > 0$ defines the squared London magnetic penetration depth $\lambda_L^2 = \frac{\Lambda}{\mu_0} = \frac{m_e}{\mu_0 n_e e^2} > 0$. Multiplying the two cancels $m_e$, $n_e$, and $e^2$ identically, yielding the universal Weber-Kohlrausch / London-Langmuir identity:
   $$\omega_p^2 \lambda_L^2 = \frac{n_e e^2}{\varepsilon_0 m_e} \cdot \frac{m_e}{\mu_0 n_e e^2} = \frac{1}{\mu_0 \varepsilon_0} = c_0^2.$$
   Thus a superconductor's DC magnetic screening length $\lambda_L = c_0 / \omega_p$ is literally the collisionless skin depth of a cold plasma!

2. **Langmuir Cold-Plasma Electrostatic-Kinetic Oscillations (`emergent_langmuir_plasma_oscillator_conservation` & `emergent_langmuir_collisionless_exact_invariance`)**:  
   In a zero-magnetic-field ($\nabla \times H = 0$) electron gas, Ampère-Maxwell displacement current $\varepsilon_0 (E_1 - E_0) = -\Delta t \, \bar{J}$ sloshes energy back and forth against Drude-London carrier inertia $\Lambda (J_1 - J_0) = \Delta t (\bar{E} - \eta \bar{J})$. Using the implicit-midpoint quadratic identity, the cross work $-\Delta t (\bar{E} \bar{J})$ and $+\Delta t (\bar{E} \bar{J})$ cancel to algebraic zero:
   $$\left[\left(\frac{1}{2} \varepsilon_0 E_1^2 + \frac{1}{2} \Lambda J_1^2\right) - \left(\frac{1}{2} \varepsilon_0 E_0^2 + \frac{1}{2} \Lambda J_0^2\right)\right] + \Delta t \, \eta \bar{J}^2 = 0.$$
   When collisionless ($\eta = 0$), total field-plus-carrier-kinetic energy $U_{\text{plasma}} = \frac{1}{2}\varepsilon_0 E^2 + \frac{1}{2}\Lambda J^2$ is **strictly invariant** at every discrete step $\Delta t$ — producing sustained Langmuir oscillations at $\omega_p$ — whereas any positive Drude resistivity $\eta \ge 0$ ($\Delta t \ge 0$) damps $U_{\text{plasma}}$ monotonically.

3. **London-Meissner Spatial Convexity $2 B_m < B_{m-1} + B_{m+1}$ & Magnetic Flux Expulsion (`emergent_meissner_no_positive_interior_maximum`, `emergent_london_meissner_thin_film_symmetric_expulsion`, `emergent_london_meissner_halfspace_clamped_screening`)**:  
   Eliminating electric field and supercurrent between Faraday's law, Ampère's law, and the collisionless London acceleration law ($\eta = 0$) yields the discrete spatial Helmholtz screening law across slabs of thickness $\Delta x > 0$:
   $$(B_{k+1} - B_k) - (B_k - B_{k-1}) = \frac{(\Delta x)^2}{\lambda_L^2} B_k.$$
   Whenever $B_k > 0$ at an interior slab, the right-hand side is strictly positive, forcing **strict spatial convexity**:
   $$2 B_k < B_{k-1} + B_{k+1} \implies \neg\bigl(B_{k-1} \le B_k \land B_{k+1} \le B_k\bigr).$$
   A positive magnetic field can **never** achieve an interior peak inside a superconductor! Specifically:
   - Across a symmetric superconducting thin film bathed in $B_{\text{ext}} > 0$ on both faces, the midplane flux is strictly expelled: $0 < B_{\text{mid}} = \frac{2 B_{\text{ext}}}{2 + (\Delta x)^2 / \lambda_L^2} < B_{\text{ext}}$.
   - Into a deep-clamped superconducting half-space ($B_0 = B_{\text{surf}} > 0$, $B_2 = 0$), the subsurface field drops strictly below half the surface value: $0 < B_1 = \frac{B_{\text{surf}}}{2 + (\Delta x)^2 / \lambda_L^2} < \frac{B_{\text{surf}}}{2}$.

4. **Relativistic Einstein-Sommerfeld Waveguide & Plasma Dispersion $v_{\text{ph}} \cdot v_g = c_0^2$ (`emergent_relativistic_plasma_waveguide_dispersion_laws`)**:  
   Any transverse electromagnetic wave propagating through a collisionless plasma or a hollow metallic waveguide with cutoff/plasma frequency $\omega_p^2 > 0$ obeys the Klein-Gordon-like dispersion relation $\omega^2 = \omega_p^2 + c_0^2 k^2$ ($\omega, k > 0$). Without square roots or differential calculus, Module 47 defines phase velocity $v_{\text{ph}} = \frac{\omega}{k}$ and group velocity $v_g = \frac{c_0^2 k}{\omega}$ and proves:
   - **Superluminal Phase crests**: $v_{\text{ph}}^2 = c_0^2 + \frac{\omega_p^2}{k^2} > c_0^2$ (phase crests sweep faster than light without carrying causal energy),
   - **Subluminal Causal Group Packet**: $0 < v_g$ and $v_g^2 < c_0^2$ (Einstein's relativistic signal-velocity bound holds strictly!),
   - **Exact Invariant Product**: $v_{\text{ph}} \cdot v_g = c_0^2$,
   - **Exact Finite Two-Mode Secant Invariant**: Even for two *finitely separated* wave modes $(\omega_1, k_1)$ and $(\omega_2, k_2)$ beating together, the secant phase velocity times secant group velocity equals $c_0^2$ identically: $\frac{\omega_2 + \omega_1}{k_2 + k_1} \cdot \frac{\omega_2 - \omega_1}{k_2 - k_1} = c_0^2$.

```mermaid
flowchart TD
    A["Microscopic Carrier Inertia: m_e > 0, n_e > 0, e_chg != 0 => Lambda = m_e / (n_e * e_chg^2) > 0"] --> B["Coupling to eps0: Langmuir Plasma Frequency w_p^2 = 1 / (eps0 * Lambda) > 0"]
    A --> C["Coupling to mu0: London Penetration Depth lambda_L^2 = Lambda / mu0 > 0"]
    B --> D["Weber-Kohlrausch / London-Langmuir Identity: w_p^2 * lambda_L^2 = 1 / (mu0 * eps0) = c_0^2"]
    C --> D
    B --> E["Zero-B Displacement + Drude-London Midpoint Dynamics: dU_plasma + dt * eta * J_bar^2 = 0"]
    E --> F["Collisionless (eta = 0): Exact Energy Invariance U_1 = U_0 | Collisional (eta >= 0): U_1 <= U_0"]
    C --> G["Discrete Spatial London Screening: (B_{k+1} - B_k) - (B_k - B_{k-1}) = (dx^2 / lambda_L^2) B_k"]
    G --> H["Strict Spatial Convexity 2 B_k < B_{k-1} + B_{k+1}: No Interior Flux Max, Thin-Film & Half-Space Expulsion"]
    D --> I["Waveguide / Plasma Dispersion w^2 = w_p^2 + c_0^2 k^2 => v_g^2 < c_0^2 < v_ph^2 & Exact v_ph * v_g = c_0^2"]
```

---

## 2. Definitions (zero structures; pure field-theoretic definitions)

### `londonInertiaParam` (`def`, Lines `36913–36914`)
```lean
def londonInertiaParam (m_e n_e e_chg : F) : F :=
  m_e / (n_e * sq e_chg)
```
- **Mathematical Definition**: $\Lambda = \frac{m_e}{n_e e_{\text{chg}}^2}$.
- **Physical & Engineering Role**: Tolman-Stewart / London specific kinetic inductance parameter ($\text{H}\cdot\text{m}$ in SI), quantifying the electric impulse $\int E\,dt = \Lambda J$ required to accelerate charge carriers to current density $J$.

### `plasmaFreqSq` (`def`, Lines `36917–36918`)
```lean
def plasmaFreqSq (eps0 m_e n_e e_chg : F) : F :=
  (n_e * sq e_chg) / (eps0 * m_e)
```
- **Mathematical Definition**: $\omega_p^2 = \frac{n_e e_{\text{chg}}^2}{\varepsilon_0 m_e}$.
- **Physical & Engineering Role**: Squared Tonks-Langmuir cold-plasma oscillation angular frequency, governing ionospheric HF radio reflection, plasmonic metal optics, and plasma waveguide cutoffs.

### `londonDepthSq` (`def`, Lines `36921–36922`)
```lean
def londonDepthSq (mu0 m_e n_s e_chg : F) : F :=
  m_e / (mu0 * (n_s * sq e_chg))
```
- **Mathematical Definition**: $\lambda_L^2 = \frac{m_e}{\mu_0 n_s e_{\text{chg}}^2}$.
- **Physical & Engineering Role**: Squared London superconducting magnetic penetration depth, governing Meissner diamagnetic screening, Josephson transmission-line kinetic inductance, and superconducting qubit resonator impedance.

---

## 3. Complete Theorem Catalog (13 / 13 Theorems — 100% Coverage)

### Algebraic & Order Helpers (`m47_` Prefixed)

#### 1. `m47_inv_ne_zero` (Lines `36924–36928`)
```lean
theorem m47_inv_ne_zero {b : F} (hb : b ≠ 0) : inv b ≠ 0
```
- **LaTeX Statement**: $b \ne 0 \implies b^{-1} \ne 0$.
- **How It Is Proved**: Assumes `inv b = 0`, substitutes into `b * inv b = 1` (`mul_inv_cancel hb`) to get $0 = 1$, contradicting `OrderedField.zero_lt_one`.
- **Physical & Engineering Implications**: Guarantees non-vanishing reciprocals of physical constants ($\varepsilon_0, \mu_0, m_e, n_e e^2$).

#### 2. `m47_inv_div` (Lines `36930–36942`)
```lean
theorem m47_inv_div {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    (1 : F) / (a / b) = b / a
```
- **LaTeX Statement**: $a \ne 0 \land b \ne 0 \implies \frac{1}{a / b} = \frac{b}{a}$.
- **How It Is Proved**: Shows `a / b ≠ 0` via `m47_inv_ne_zero`, cancels `a / b` and `b` on the right via `eq_of_mul_right_cancel`, and chains `div_mul_cancel`.
- **Physical & Engineering Implications**: Inverts $\varepsilon_0 \Lambda = \frac{\varepsilon_0 m_e}{n_e e^2}$ directly into $\frac{1}{\varepsilon_0 \Lambda} = \frac{n_e e^2}{\varepsilon_0 m_e} = \omega_p^2$.

#### 3. `m47_div_mul_div` (Lines `36944–36951`)
```lean
theorem m47_div_mul_div {a b c d : F} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d)
```
- **LaTeX Statement**: $b \ne 0 \land d \ne 0 \implies \frac{a}{b} \cdot \frac{c}{d} = \frac{a c}{b d}$.
- **How It Is Proved**: Cancels `b * d ≠ 0` on the right (`eq_of_mul_right_cancel`), permuting factors via `mul_mul_mul_comm` and simplifying with `div_mul_cancel`.
- **Physical & Engineering Implications**: Combines $\omega_p^2 \cdot \lambda_L^2$, $v_{\text{ph}} \cdot v_g$, and two-mode secant velocity ratios into single rational fractions.

#### 4. `m47_sq_div` (Lines `36953–36956`)
```lean
theorem m47_sq_div {a b : F} (hb : b ≠ 0) :
    sq (a / b) = sq a / sq b
```
- **LaTeX Statement**: $b \ne 0 \implies \left(\frac{a}{b}\right)^2 = \frac{a^2}{b^2}$.
- **How It Is Proved**: Unfolds `sq` and applies `m47_div_mul_div hb hb`.
- **Physical & Engineering Implications**: Evaluates squared phase velocity $v_{\text{ph}}^2 = \frac{\omega^2}{k^2}$ and squared group velocity $v_g^2 = \frac{c_0^4 k^2}{\omega^2}$ without taking square roots.

#### 5. `m47_diff_of_squares` (Lines `36958–36965`)
```lean
theorem m47_diff_of_squares (a b : F) :
    (a + b) * (a - b) = sq a - sq b
```
- **LaTeX Statement**: $(a + b)(a - b) = a^2 - b^2$.
- **How It Is Proved**: Expands via `add_mul` and `mul_sub`, commutes `b * a = a * b`, and cancels cross terms via `sub_add_sub_cancel`.
- **Physical & Engineering Implications**: Powers the exact finite-difference two-mode secant dispersion theorem: $(\omega_2 + \omega_1)(\omega_2 - \omega_1) = \omega_2^2 - \omega_1^2 = c_0^2(k_2^2 - k_1^2) = c_0^2(k_2 + k_1)(k_2 - k_1)$, establishing $v_{\text{ph}} v_g = c_0^2$ without derivatives!

#### 6. `m47_lt_of_mul_pos_right` (Lines `36967–36975`)
```lean
theorem m47_lt_of_mul_pos_right {a b c : F} (hc : (0 : F) < c) (h : a * c < b * c) :
    a < b
```
- **LaTeX Statement**: $0 < c \land a c < b c \implies a < b$.
- **How It Is Proved**: Rewrites $0 < (b - a) c$, multiplies by `inv c > 0`, cancels `c * inv c = 1`, and applies `lt_of_sub_pos`.
- **Physical & Engineering Implications**: Proves strict inequalities $B_{\text{mid}} < B_{\text{ext}}$, $B_{\text{sub}} < B_{\text{surf}} / 2$, and $v_g^2 < c_0^2$ after clearing positive denominators.

---

### Flagship Plasma, London-Meissner, & Relativistic Dispersion Theorems

#### 7. `emergent_plasma_and_london_parameters_pos` — **Theorem 47.1a** (Lines `36982–37036`)
```lean
theorem emergent_plasma_and_london_parameters_pos
    {eps0 mu0 m_e n_e e_chg : F}
    (heps : (0 : F) < eps0) (hmu : (0 : F) < mu0)
    (hme : (0 : F) < m_e) (hne : (0 : F) < n_e) (he : e_chg ≠ 0) :
    (0 : F) < londonInertiaParam m_e n_e e_chg ∧
    (0 : F) < plasmaFreqSq eps0 m_e n_e e_chg ∧
    (0 : F) < londonDepthSq mu0 m_e n_e e_chg ∧
    (1 : F) / (eps0 * londonInertiaParam m_e n_e e_chg) = plasmaFreqSq eps0 m_e n_e e_chg ∧
    plasmaFreqSq eps0 m_e n_e e_chg * londonDepthSq mu0 m_e n_e e_chg = (1 : F) / (mu0 * eps0)
```
- **LaTeX Statement**: Given $\varepsilon_0, \mu_0, m_e, n_e > 0$ and $e_{\text{chg}} \ne 0$:
  $$\Lambda > 0, \qquad \omega_p^2 > 0, \qquad \lambda_L^2 > 0, \qquad \frac{1}{\varepsilon_0 \Lambda} = \omega_p^2, \qquad \omega_p^2 \lambda_L^2 = \frac{1}{\mu_0 \varepsilon_0}.$$
- **How It Is Proved**: Establishes $n_e e_{\text{chg}}^2 > 0$ via `sq_pos_of_ne_zero` (valid identically for negatively charged electrons $-e$, positively charged ions $+Z e$, or charge-$-2e$ Cooper pairs!), proves positivity of $\Lambda, \omega_p^2, \lambda_L^2$ via `div_pos`, proves $1 / (\varepsilon_0 \Lambda) = \omega_p^2$ via `m47_inv_div`, and multiplies $\omega_p^2 \cdot \lambda_L^2$ via `m47_div_mul_div`, cancelling $(n_e e_{\text{chg}}^2) m_e$ from numerator and denominator via `eq_of_mul_right_cancel`.
- **Physical & Engineering Implications**: Unifies high-frequency plasma electrodynamics with zero-frequency superconducting electrodynamics: both stem from the same $e_{\text{chg}}^2$-even carrier inertia $\Lambda$, which is invariant to carrier sign and links $\omega_p$ and $\lambda_L$ rigidly to the vacuum speed of light $c_0 = 1/\sqrt{\mu_0 \varepsilon_0}$.

#### 8. `emergent_langmuir_plasma_oscillator_conservation` — **Theorem 47.1b** (Lines `37044–37076`)
```lean
theorem emergent_langmuir_plasma_oscillator_conservation
    (eps0 Lambda eta dt E0 E1 J0 J1 E_bar J_bar : F)
    (h_E_bar : E_bar = (E1 + E0) / 2)
    (h_J_bar : J_bar = (J1 + J0) / 2)
    (h_ampere_zero_B : eps0 * (E1 - E0) = -(dt * J_bar))
    (h_drude_london : Lambda * (J1 - J0) = dt * (E_bar - eta * J_bar)) :
    (((eps0 * sq E1) / 2 + (Lambda * sq J1) / 2) -
     ((eps0 * sq E0) / 2 + (Lambda * sq J0) / 2)) +
      dt * (eta * sq J_bar) = 0
```
- **LaTeX Statement**: Under $\bar{E} = \frac{E_1 + E_0}{2}$, $\bar{J} = \frac{J_1 + J_0}{2}$, $\varepsilon_0(E_1 - E_0) = -\Delta t \bar{J}$, and $\Lambda(J_1 - J_0) = \Delta t(\bar{E} - \eta \bar{J})$:
  $$\left[\left(\frac{1}{2}\varepsilon_0 E_1^2 + \frac{1}{2}\Lambda J_1^2\right) - \left(\frac{1}{2}\varepsilon_0 E_0^2 + \frac{1}{2}\Lambda J_0^2\right)\right] + \Delta t \, \eta \bar{J}^2 = 0.$$
- **How It Is Proved**: Applies `midpoint_quadratic_diff` separately to $\frac{1}{2}\varepsilon_0 E^2$ (yielding $-\Delta t (\bar{E}\bar{J})$) and $\frac{1}{2}\Lambda J^2$ (yielding $+\Delta t (\bar{E}\bar{J}) - \Delta t \, \eta \bar{J}^2$), regroups via `sub_add_sub_comm`, and cancels $(-P) + (P - Q) + Q = 0$.
- **Physical & Engineering Implications**: Exact discrete Poynting-kinetic conservation law for longitudinal Tonks-Langmuir plasma waves and plasmonic resonators: shows that displacement capacitance $\varepsilon_0$ and kinetic inductance $\Lambda$ form an exact distributed $LC$ tank with natural frequency $\omega_p = 1/\sqrt{\varepsilon_0 \Lambda}$.

#### 9. `emergent_langmuir_collisionless_exact_invariance` — **Theorem 47.1c** (Lines `37082–37115`)
```lean
theorem emergent_langmuir_collisionless_exact_invariance
    (eps0 Lambda eta dt E0 E1 J0 J1 E_bar J_bar : F)
    (h_E_bar : E_bar = (E1 + E0) / 2)
    (h_J_bar : J_bar = (J1 + J0) / 2)
    (h_ampere_zero_B : eps0 * (E1 - E0) = -(dt * J_bar))
    (h_drude_london : Lambda * (J1 - J0) = dt * (E_bar - eta * J_bar)) :
    (eta = 0 →
      (eps0 * sq E1) / 2 + (Lambda * sq J1) / 2 =
        (eps0 * sq E0) / 2 + (Lambda * sq J0) / 2) ∧
    ((0 : F) ≤ dt → (0 : F) ≤ eta →
      (eps0 * sq E1) / 2 + (Lambda * sq J1) / 2 ≤
        (eps0 * sq E0) / 2 + (Lambda * sq J0) / 2)
```
- **LaTeX Statement**:
  $$\eta = 0 \implies \frac{1}{2}\varepsilon_0 E_1^2 + \frac{1}{2}\Lambda J_1^2 = \frac{1}{2}\varepsilon_0 E_0^2 + \frac{1}{2}\Lambda J_0^2,$$
  $$0 \le \Delta t \land 0 \le \eta \implies \frac{1}{2}\varepsilon_0 E_1^2 + \frac{1}{2}\Lambda J_1^2 \le \frac{1}{2}\varepsilon_0 E_0^2 + \frac{1}{2}\Lambda J_0^2.$$
- **How It Is Proved**: Specializes Theorem 47.1b: when $\eta = 0$, $Q = \Delta t (\eta \bar{J}^2) = 0$ so $U_1 - U_0 = 0$; when $\Delta t, \eta \ge 0$, $U_0 - U_1 = \Delta t \, \eta \bar{J}^2 \ge 0$ via `mul_nonneg` and `sq_nonneg`.
- **Physical & Engineering Implications**: Guarantees unconditional numerical stability (zero artificial energy blow-up for arbitrary step size $\Delta t \ge 0$) when integrating Drude-Lorentz auxiliary differential equations (ADE-FDTD) with the implicit-midpoint rule.

#### 10. `emergent_meissner_no_positive_interior_maximum` — **Theorem 47.2a** (Lines `37123–37152`)
```lean
theorem emergent_meissner_no_positive_interior_maximum
    {dx london_sq B_prev B_curr B_next : F}
    (hdx : (0 : F) < dx) (hlon : (0 : F) < london_sq)
    (h_london_cell : (B_next - B_curr) - (B_curr - B_prev) = (sq dx / london_sq) * B_curr)
    (hB_pos : (0 : F) < B_curr) :
    (2 : F) * B_curr < B_next + B_prev ∧
    ¬ (B_prev ≤ B_curr ∧ B_next ≤ B_curr)
```
- **LaTeX Statement**: For $\Delta x > 0$, $\lambda_L^2 > 0$, $(B_{k+1} - B_k) - (B_k - B_{k-1}) = \frac{(\Delta x)^2}{\lambda_L^2} B_k$, and $B_k > 0$:
  $$2 B_k < B_{k+1} + B_{k-1} \quad \land \quad \neg\bigl(B_{k-1} \le B_k \land B_{k+1} \le B_k\bigr).$$
- **How It Is Proved**: Proves $\frac{(\Delta x)^2}{\lambda_L^2} B_k > 0$, rewrites $(B_{k+1} - B_k) - (B_k - B_{k-1}) = (B_{k+1} + B_{k-1}) - 2 B_k$ to get $2 B_k < B_{k+1} + B_{k-1}$, and shows that $B_{k-1} \le B_k \land B_{k+1} \le B_k$ would imply $B_{k+1} + B_{k-1} \le 2 B_k$ (`hyst_add_le_add`), a contradiction.
- **Physical & Engineering Implications**: Discrete elliptic maximum principle for the London equation $\nabla^2 B = B / \lambda_L^2$: magnetic flux cannot pool or peak anywhere inside a homogeneous Type-I or vortex-free superconductor — it must decay monotonically inward from the boundary faces!

#### 11. `emergent_london_meissner_thin_film_symmetric_expulsion` — **Theorem 47.2b** (Lines `37161–37207`)
```lean
theorem emergent_london_meissner_thin_film_symmetric_expulsion
    {dx london_sq B_ext B_mid : F}
    (hdx : (0 : F) < dx) (hlon : (0 : F) < london_sq) (hB : (0 : F) < B_ext)
    (h_london_mid : (B_ext - B_mid) - (B_mid - B_ext) = (sq dx / london_sq) * B_mid) :
    let alpha := sq dx / london_sq
    B_mid = ((2 : F) * B_ext) / ((2 : F) + alpha) ∧
    (0 : F) < B_mid ∧
    B_mid < B_ext
```
- **LaTeX Statement**: With $\alpha = \frac{(\Delta x)^2}{\lambda_L^2} > 0$ and boundary field $B_{\text{ext}} > 0$ on both faces:
  $$B_{\text{mid}} = \frac{2 B_{\text{ext}}}{2 + (\Delta x)^2 / \lambda_L^2}, \qquad 0 < B_{\text{mid}} < B_{\text{ext}}.$$
- **How It Is Proved**: Rearranges $(B_{\text{ext}} - B_{\text{mid}}) - (B_{\text{mid}} - B_{\text{ext}}) = \alpha B_{\text{mid}}$ into $B_{\text{mid}}(2 + \alpha) = 2 B_{\text{ext}}$, divides by $2 + \alpha > 0$, proves $0 < B_{\text{mid}}$ via `div_pos`, and proves $B_{\text{mid}} < B_{\text{ext}}$ via `m47_lt_of_mul_pos_right` since $2 B_{\text{ext}} < 2 B_{\text{ext}} + \alpha B_{\text{ext}}$.
- **Physical & Engineering Implications**: Exact discrete analog of the continuum thin-film London solution $B(x) = B_{\text{ext}} \frac{\cosh(x/\lambda_L)}{\cosh(d/\lambda_L)}$: when film thickness $\Delta x \ll \lambda_L$ ($\alpha \to 0$), $B_{\text{mid}} \to B_{\text{ext}}$ (partial penetration in ultra-thin superconducting nanowires/SNSPDs); when $\Delta x \gg \lambda_L$ ($\alpha \to \infty$), $B_{\text{mid}} \to 0$ (complete Meissner bulk flux expulsion).

#### 12. `emergent_london_meissner_halfspace_clamped_screening` — **Theorem 47.2c** (Lines `37213–37268`)
```lean
theorem emergent_london_meissner_halfspace_clamped_screening
    {dx london_sq B_surf B_sub : F}
    (hdx : (0 : F) < dx) (hlon : (0 : F) < london_sq) (hB : (0 : F) < B_surf)
    (h_london_sub : (0 - B_sub) - (B_sub - B_surf) = (sq dx / london_sq) * B_sub) :
    let alpha := sq dx / london_sq
    B_sub = B_surf / ((2 : F) + alpha) ∧
    (0 : F) < B_sub ∧
    B_sub < B_surf / (2 : F)
```
- **LaTeX Statement**: For a superconducting boundary layer with $B_0 = B_{\text{surf}} > 0$, deep-bulk $B_2 = 0$, and $\alpha = \frac{(\Delta x)^2}{\lambda_L^2} > 0$:
  $$B_{\text{sub}} = \frac{B_{\text{surf}}}{2 + (\Delta x)^2 / \lambda_L^2}, \qquad 0 < B_{\text{sub}} < \frac{B_{\text{surf}}}{2}.$$
- **How It Is Proved**: Simplifies $(0 - B_{\text{sub}}) - (B_{\text{sub}} - B_{\text{surf}}) = B_{\text{surf}} - 2 B_{\text{sub}} = \alpha B_{\text{sub}}$ to $B_{\text{sub}}(2 + \alpha) = B_{\text{surf}}$, solves by `eq_of_mul_right_cancel`, and compares $2 B_{\text{surf}} < 2 B_{\text{surf}} + \alpha B_{\text{surf}}$ via `m47_lt_of_mul_pos_right`.
- **Physical & Engineering Implications**: Demonstrates super-linear screening relative to a vacuum linear gradient ($B_{\text{surf}} / 2$): persistent diamagnetic supercurrents $J_s$ pull the subsurface magnetic field strictly below the linear interpolation $B_{\text{surf}} / 2$ for every $\lambda_L < \infty$.

#### 13. `emergent_relativistic_plasma_waveguide_dispersion_laws` — **Theorem 47.3** (Lines `37282–37358`)
```lean
theorem emergent_relativistic_plasma_waveguide_dispersion_laws
    {w_p_sq c0_sq w k : F}
    (hwp : (0 : F) < w_p_sq) (hc0 : (0 : F) < c0_sq)
    (hw : (0 : F) < w) (hk : (0 : F) < k)
    (h_disp : sq w = w_p_sq + c0_sq * sq k) :
    let v_ph := w / k
    let v_g  := (c0_sq * k) / w
    (sq v_ph = c0_sq + w_p_sq / sq k ∧ c0_sq < sq v_ph) ∧
    ((0 : F) < v_g ∧ sq v_g < c0_sq) ∧
    (v_ph * v_g = c0_sq) ∧
    (∀ w2 k2 : F,
      sq w2 = w_p_sq + c0_sq * sq k2 →
      k2 - k ≠ 0 →
      k2 + k ≠ 0 →
      ((w2 + w) / (k2 + k)) * ((w2 - w) / (k2 - k)) = c0_sq)
```
- **LaTeX Statement**: Given $\omega_p^2 > 0$, $c_0^2 > 0$, $\omega > 0$, $k > 0$ with $\omega^2 = \omega_p^2 + c_0^2 k^2$, $v_{\text{ph}} = \frac{\omega}{k}$, and $v_g = \frac{c_0^2 k}{\omega}$:
  1. $v_{\text{ph}}^2 = c_0^2 + \frac{\omega_p^2}{k^2} > c_0^2$,
  2. $0 < v_g$ and $v_g^2 < c_0^2$,
  3. $v_{\text{ph}} \cdot v_g = c_0^2$,
  4. For any second mode $\omega_2^2 = \omega_p^2 + c_0^2 k_2^2$ ($k_2 \ne \pm k$), $\frac{\omega_2 + \omega}{k_2 + k} \cdot \frac{\omega_2 - \omega}{k_2 - k} = c_0^2$.
- **How It Is Proved**:
  - Uses `m47_sq_div` on $(w / k)^2$ and divides `h_disp` by $k^2 > 0$ to obtain $v_{\text{ph}}^2 = c_0^2 + \omega_p^2 / k^2 > c_0^2$.
  - Multiplies $v_g^2$ by $\omega^2 > 0$ to get $v_g^2 \omega^2 = c_0^4 k^2 < c_0^2 \omega_p^2 + c_0^4 k^2 = c_0^2 \omega^2$, cancelling $\omega^2 > 0$ via `m47_lt_of_mul_pos_right` to obtain $v_g^2 < c_0^2$.
  - Multiplies $\frac{\omega}{k} \cdot \frac{c_0^2 k}{\omega}$ via `m47_div_mul_div` and cancels $k \omega \ne 0$ to prove $v_{\text{ph}} v_g = c_0^2$.
  - Multiplies the two finite-secant ratios via `m47_div_mul_div`, applies `m47_diff_of_squares` to both numerator $\omega_2^2 - \omega^2$ and denominator $k_2^2 - k^2$, substitutes both dispersion relations, cancels $\omega_p^2 - \omega_p^2 = 0$, and cancels $k_2^2 - k^2 \ne 0$.
- **Physical & Engineering Implications**: Resolves the classic Sommerfeld-Brillouin relativistic paradox in rectangular/circular RF waveguides, pulsar dispersion measurements, and ionospheric radar: although wave phase velocity $v_{\text{ph}}$ exceeds $c_0$ (diverging as $\omega \to \omega_p^+$ near cutoff), wave-packet modulation and energy transport travel at $v_g = c_0^2 / v_{\text{ph}} < c_0$, obeying Einstein causality with exact algebraic precision — even for finite-bandwidth two-tone beat envelopes!