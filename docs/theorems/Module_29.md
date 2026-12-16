# Module 29: Emergent Seebeck–Peltier Thermoelectricity, Lord Kelvin's Onsager Reciprocity (via Clausius-Demon Necessity), & Carnot / Ioffe ZT Bounds

## Visual Proof & Implication Series (Module 29)

### 1. Labeled Educational Infographic — Third-Law T > 0 Log-Mean Barrier, Kelvin Thermoelectric Demon & Zero-dt Johnson-Nyquist Noise (Modules 28, 29, 39)
![Module 29 Educational Infographic](../../graphics/infographic_05_third_law_kelvin_nyquist_m28_m29_m39.jpg)

### 2. Three-Panel Quantitative Step-by-Step Proof & Implication Storyboard
![Module 29 3-Panel Visual Proof Storyboard](../../graphics/proof_series_m29.png)

### 3. Physical Domain & Hardware Architecture Plate
![Module 29 Physical Architecture Plate](../../graphics/m29_kelvin_clausius_demon_thermoelectric.jpg)

> **Lean 4.15.0 Module Source**: [`lean/modules/Module_29_Emergent_Seebeck_Peltier_Thermoelectricity_Lord_.lean`](../../lean/modules/Module_29_Emergent_Seebeck_Peltier_Thermoelectricity_Lord_.lean) (1,030 lines, **25 machine-verified theorems**, `0 sorryAx`, `0 Classical.choice`)


**Source File:** `axiomatic_circuits.lean` (Lines 14194–15223)  
**Lean Section:** `AxiomaticCircuits.ThermoelectricKelvinOnsagerCarnotModule`  
**Declaration Count:** 7 Definitions (`def`) and 25 Theorems (`theorem`) — **100% Documented**

![Seebeck-Peltier Thermoelectricity](../../graphics/fig_09_thermoelectric_photonic_carnot.jpg)

## Intuitive Visual Walkthrough

A thermoelectric leg bridges two physical worlds at once: an **electrical port** carrying charge current $i$ across terminal voltage $v_{\mathrm{TE}} = R i - \alpha_S (T_H - T_C)$, and a **thermal port** spanning a hot reservoir at $T_H$ and a cold reservoir at $T_C$. Whenever charge carriers traverse the leg, four coupled mechanisms interact simultaneously: **Seebeck open-circuit electromotive force** $\alpha_S (T_H - T_C)$, **junction Peltier heat pumping** $\Pi_H i$ and $\Pi_C i$, **Fourier thermal-shunt conduction** $G_{\mathrm{th}}(T_H - T_C)$, and **Domenicali half-split internal Joule heating** $\pm (R i^2)/2$ returning equally to the hot and cold junctions.

In standard textbooks, **Lord Kelvin's Second Relation** ($\Pi = \alpha_S T$, the 1854 precursor to Lars Onsager's 1931 reciprocal relations) is either postulated outright or imported from microscopic statistical mechanics and time-reversal invariance. **Module 29 refuses to assume Onsager reciprocity.** Instead, it proves $\Pi = \alpha_S T$ *constructively from macroscopic circuit and Clausius laws alone* via a **Clausius perpetual-motion demon refutation**:

1. **Kelvin's First Relation from the First Law (`emergent_kelvin_first_relation_iff`):** Subtracting cold-bath heat $Q_C$ from hot-bath heat $Q_H$ cancels Fourier conduction $G_{\mathrm{th}}(T_H - T_C)$ identically and recombines the two half-Joule terms $(R i^2)/2 + (R i^2)/2 = R i^2$ to cancel the electrical Ohmic loss $R i^2$ in $v_{\mathrm{TE}} \cdot i$. Energy conservation $Q_H - Q_C = W_{\mathrm{gen}}$ holds *if and only if* $\Pi_H - \Pi_C = \alpha_S (T_H - T_C)$.
2. **Kelvin's Second Relation via Constructive Clausius-Demon Refutation (`emergent_kelvin_second_relation_clausius_demon_necessity`):** Multiplying total universe entropy production $\Delta S_{\mathrm{univ}} = Q_C/T_C - Q_H/T_H$ by $2 T_C T_H$ exposes a *linear-in-current* Peltier anomaly $2(\Pi_C T_H - \Pi_H T_C)i$ competing against *quadratic-in-current* Joule dissipation $R i^2 (T_H + T_C)$. If $\Pi_C \neq \alpha_S T_C$ in a thermally insulated leg ($G_{\mathrm{th}} = 0$), injecting the explicit small rational probe current
$$i_{\mathrm{demon}} = -\frac{(\Pi_C - \alpha_S T_C)(T_H - T_C)}{R(T_H + T_C)}$$
makes the linear Peltier anomaly $-2 M^2 / D$ overpower the quadratic Joule heat $+M^2 / D$, producing strictly **negative** universe entropy $\Delta S_{\mathrm{univ}}(i_{\mathrm{demon}}) < 0$! Using `OrderedField.lt_trichotomy` (zero `Classical.choice`), `emergent_kelvin_second_relation_iff_clausius` concludes that $\forall i,\, \Delta S_{\mathrm{univ}}(i) \ge 0$ holds **if and only if** $\Pi_H = \alpha_S T_H$ and $\Pi_C = \alpha_S T_C$.
3. **Emergent Carnot, Ioffe $ZT$, & Jacobi Bounds:** Once $\Pi = \alpha_S T$ is locked in, reversible Peltier entropy transfer cancels ($\Pi_C i / T_C - \Pi_H i / T_H = 0$), leaving pure sum-of-squares Joule + Fourier entropy production. From this single identity, Module 29 derives **Carnot's 1824 heat-engine bound** $W_{\mathrm{gen}} \le ((T_H - T_C)/T_H) Q_H$ (with exact Gouy–Stodola lost work $T_C \Delta S_{\mathrm{univ}}$), the **Carnot refrigerator COP ceiling** $Q_{C,\mathrm{abs}} \le (T_C/(T_H - T_C)) W_{\mathrm{in}}$, **Abram Ioffe's figure-of-merit cooling maximum and cold-junction floor** $T_H - T_C \le \frac{(\alpha_S T_C)^2}{2 R G_{\mathrm{th}}} = \frac{1}{2} Z T_C^2$, and **Jacobi's maximum thermoelectric power theorem** $W_{\max} = \Delta t \frac{(\alpha_S \Delta T)^2}{4 R}$.

### Architecture & Proof Dependency Flow

```mermaid
flowchart TD
    A["2-Port Thermoelectric Branch Laws (v_TE, Q_H, Q_C, ΔS_univ)"] --> B["First-Law Heat-Work Residual (emergent_kelvin_first_relation_iff)"]
    B --> C["Kelvin First Relation (Π_H - Π_C = α_S (T_H - T_C))"]
    A --> D["Master Entropy Polynomial 2 T_C T_H ΔS_univ (m26_te_entropy_mul_two_prod)"]
    C --> E["Clausius Demon Witness Current i_demon (emergent_kelvin_second_relation_clausius_demon_necessity)"]
    D --> E
    E --> F["Constructive Onsager-Kelvin Equivalence: ∀ i, ΔS_univ ≥ 0 ⇔ Π = α_S T (emergent_kelvin_second_relation_iff_clausius)"]
    D --> G["Quadratic Joule + Fourier Entropy Law (emergent_kelvin_second_relation_clausius_sufficiency)"]
    F --> G
    G --> H["Carnot Engine Bound & Gouy-Stodola Lost Work (emergent_thermoelectric_carnot_efficiency_bound)"]
    H --> I["Peltier Carnot COP Ceiling T_C / (T_H - T_C) (emergent_peltier_carnot_cop_bound)"]
    F --> J["Ioffe ZT Cooling Peak & Max ΔT ≤ Z T_C² / 2 (emergent_ioffe_max_peltier_cooling_and_deltaT)"]
    A --> K["Jacobi Matched-Load Power Peak (α_S ΔT)² / (4R) (emergent_jacobi_max_thermoelectric_power)"]
```

## Core Thermoelectric Branch Definitions (`def`)

### `teVoltage` (Lines 14204–14205)

```lean
def teVoltage (R alpha_S T_H T_C i : F) : F :=
  R * i - alpha_S * (T_H - T_C)
```

**Mathematical Definition:**
$$v_{\mathrm{TE}}(R, \alpha_S, T_H, T_C, i) = R i - \alpha_S (T_H - T_C)$$

**Physical Role:** Integrates the local 1D Onsager electro-thermal transport field $E = -\nabla \varphi = \rho J + \alpha_S \nabla T$ from the hot terminal $T_H$ to the cold terminal $T_C$ under the passive sign convention. The terminal voltage drop $\varphi_H - \varphi_C$ combines the irreversible Ohmic drop $R i$ minus the open-circuit Seebeck electromotive force $\alpha_S (T_H - T_C)$.

### `teHeatHot` (Lines 14210–14211)

```lean
def teHeatHot (dt Pi_H G_th R T_H T_C i : F) : F :=
  dt * ((Pi_H * i + G_th * (T_H - T_C)) - (R * sq i) / 2)
```

**Mathematical Definition:**
$$Q_H = \Delta t \left( \Pi_H i + G_{\mathrm{th}} (T_H - T_C) - \frac{R i^2}{2} \right)$$

**Physical Role:** Net thermal energy extracted from the hot reservoir at temperature $T_H$ during step $\Delta t$. It superposes reversible Peltier heat absorption $\Pi_H i$ at the hot junction, irreversible Fourier thermal-shunt conduction $G_{\mathrm{th}}(T_H - T_C)$ flowing down the thermal gradient, and the exact $1/2$ Domenicali back-flow of internal bulk Joule heat $-(R i^2)/2$ returning to the hot port.

### `teHeatCold` (Lines 14216–14217)

```lean
def teHeatCold (dt Pi_C G_th R T_H T_C i : F) : F :=
  dt * ((Pi_C * i + G_th * (T_H - T_C)) + (R * sq i) / 2)
```

**Mathematical Definition:**
$$Q_C = \Delta t \left( \Pi_C i + G_{\mathrm{th}} (T_H - T_C) + \frac{R i^2}{2} \right)$$

**Physical Role:** Net thermal energy rejected into the cold reservoir at temperature $T_C$ during step $\Delta t$. It combines reversible Peltier heat rejection $\Pi_C i$ at the cold junction, Fourier heat leak $G_{\mathrm{th}}(T_H - T_C)$, and the remaining $+1/2$ share of internal Ohmic Joule dissipation $+(R i^2)/2$ arriving at the cold port.

### `teEntropyUniv` (Lines 14222–14223)

```lean
def teEntropyUniv (dt Pi_H Pi_C G_th R T_H T_C i : F) : F :=
  teHeatCold dt Pi_C G_th R T_H T_C i / T_C - teHeatHot dt Pi_H G_th R T_H T_C i / T_H
```

**Mathematical Definition:**
$$\Delta S_{\mathrm{univ}} = \frac{Q_C}{T_C} - \frac{Q_H}{T_H}$$

**Physical Role:** Total steady-state universe entropy production over time step $\Delta t$. Because the thermoelectric leg itself operates in steady state ($\Delta S_{\mathrm{branch}} = 0$), the net entropy change of the universe equals the entropy gained by the cold bath $Q_C / T_C$ minus the entropy extracted from the hot bath $Q_H / T_H$.

### `teWorkGen` (Lines 14227–14228)

```lean
def teWorkGen (dt R alpha_S T_H T_C i : F) : F :=
  -(dt * (teVoltage R alpha_S T_H T_C i * i))
```

**Mathematical Definition:**
$$W_{\mathrm{gen}} = -\Delta t \, \bigl(v_{\mathrm{TE}}(R, \alpha_S, T_H, T_C, i) \cdot i\bigr)$$

**Physical Role:** Net electrical work generated and delivered by the Seebeck thermoelectric generator (TEG) branch to an external electrical load over $\Delta t$. Under the passive branch convention where $v \cdot i$ is absorbed power, $-\Delta t (v \cdot i) = \Delta t (\alpha_S (T_H - T_C) i - R i^2)$ is active generated electrical work.

### `teWorkIn` (Lines 14232–14233)

```lean
def teWorkIn (dt R alpha_S T_H T_C i : F) : F :=
  dt * (teVoltage R alpha_S T_H T_C i * i)
```

**Mathematical Definition:**
$$W_{\mathrm{in}} = \Delta t \, \bigl(v_{\mathrm{TE}}(R, \alpha_S, T_H, T_C, i) \cdot i\bigr) = -W_{\mathrm{gen}}$$

**Physical Role:** Net electrical work supplied by an external power source into the thermoelectric branch during active Peltier cooling or heat-pumping over $\Delta t$.

### `teHeatColdAbsorbed` (Lines 14237–14238)

```lean
def teHeatColdAbsorbed (dt Pi_C G_th R T_H T_C i : F) : F :=
  -(teHeatCold dt Pi_C G_th R T_H T_C i)
```

**Mathematical Definition:**
$$Q_{C,\mathrm{abs}} = -Q_C = -\Delta t \left( \Pi_C i + G_{\mathrm{th}} (T_H - T_C) + \frac{R i^2}{2} \right)$$

**Physical Role:** Active refrigeration cooling load absorbed out of the cold reservoir at $T_C$ over $\Delta t$. Positive $Q_{C,\mathrm{abs}} > 0$ means net heat is pumped out of the cold junction against both Fourier thermal back-conduction and half-split Joule heating.

## Complete Theorem Catalog (25 Theorems — 100% Coverage)

### 1. `m26_eq_of_mul_left_cancel` (Lines 14240–14242)

**Lean 4.15.0 Signature:**
```lean
theorem m26_eq_of_mul_left_cancel {a b k : F} (hk : k ≠ 0) (h : k * a = k * b) : a = b
```

**Mathematical Statement:**
$$\forall\, a, b, k \in F,\quad k \neq 0 \implies (k \cdot a = k \cdot b \implies a = b)$$

**How It Is Proved:** Reduces left multiplicative cancellation to core right multiplicative cancellation `eq_of_mul_right_cancel hk` by commuting $a \cdot k = k \cdot a$ and $k \cdot b = b \cdot k$ via `mul_comm`.

**Physical & Engineering Implications:** Provides division-free algebraic cancellation of non-zero physical scale factors such as time step $\Delta t \neq 0$ and temperature difference $T_H - T_C \neq 0$ over any stock `OrderedField F` without `Mathlib` ring tactics.

### 2. `m26_eq_neg_iff_add_eq_zero` (Lines 14244–14251)

**Lean 4.15.0 Signature:**
```lean
theorem m26_eq_neg_iff_add_eq_zero {a b : F} : a = -b ↔ a + b = 0
```

**Mathematical Statement:**
$$\forall\, a, b \in F,\quad a = -b \iff a + b = 0$$

**How It Is Proved:** Splits the biconditional via `constructor`: the forward implication rewrites $a = -b$ and applies `neg_add_cancel b`; the reverse implication commutes $a + b$ to $b + a = 0$ via `add_comm` and invokes `eq_neg_of_add_eq_zero`.

**Physical & Engineering Implications:** Bridges passive-vs-active sign conventions in First-Law balance equations, translating between $Q_H - Q_C = -W_{\mathrm{in}}$ and zero-residual conservation $(Q_H - Q_C) + W_{\mathrm{in}} = 0$.

### 3. `m26_neg_lt_zero_of_pos` (Lines 14253–14256)

**Lean 4.15.0 Signature:**
```lean
theorem m26_neg_lt_zero_of_pos {x : F} (hx : (0 : F) < x) : -x < 0
```

**Mathematical Statement:**
$$\forall\, x \in F,\quad 0 < x \implies -x < 0$$

**How It Is Proved:** Adds $-x$ on the left of $0 < x$ using `OrderedField.add_lt_add_left hx (-x)` and simplifies $(-x) + 0 = -x$ and $(-x) + x = 0$ via `add_zero` and `neg_add_cancel`.

**Physical & Engineering Implications:** Certifies strict negativity $-X < 0$ once a squared anomaly numerator and positive reservoir denominator establish $0 < X$, directly powering the Clausius-demon Second-Law refutation.

### 4. `m26_div_nonneg` (Lines 14258–14260)

**Lean 4.15.0 Signature:**
```lean
theorem m26_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) : (0 : F) ≤ a / b
```

**Mathematical Statement:**
$$\forall\, a, b \in F,\quad 0 \le a \land 0 < b \implies 0 \le \frac{a}{b}$$

**How It Is Proved:** Rewrites $a / b = a \cdot b^{-1}$ via `div_eq_mul_inv` and applies `mul_nonneg ha (le_of_lt (inv_pos hb))`.

**Physical & Engineering Implications:** Guarantees non-negativity of entropy production ratios $\Delta S = N / D \ge 0$ and Ioffe thermal headroom ratios over arbitrary ordered fields.

### 5. `m26_mul_two` (Lines 14262–14264)

**Lean 4.15.0 Signature:**
```lean
theorem m26_mul_two (x : F) : x * 2 = x + x
```

**Mathematical Statement:**
$$\forall\, x \in F,\quad x \cdot 2 = x + x$$

**How It Is Proved:** Unfolds the numeral $2$ definitionally to $1 + 1$ via `show x * (1 + 1) = x + x` and distributes via `mul_add` and `mul_one`.

**Physical & Engineering Implications:** Eliminates numeral-cast boilerplate when clearing factors of $2$ from Domenicali half-split Joule heating terms $(R i^2)/2$.

### 6. `m26_two_mul` (Lines 14266–14267)

**Lean 4.15.0 Signature:**
```lean
theorem m26_two_mul (x : F) : 2 * x = x + x
```

**Mathematical Statement:**
$$\forall\, x \in F,\quad 2 \cdot x = x + x$$

**How It Is Proved:** Commutes $2 \cdot x = x \cdot 2$ via `mul_comm` and applies `m26_mul_two`.

**Physical & Engineering Implications:** Supports symmetric left-doubling identities $2 M i_{\mathrm{demon}} = M i_{\mathrm{demon}} + M i_{\mathrm{demon}}$ when collapsing the Clausius-demon quadratic entropy polynomial.

### 7. `m26_two_mul_two` (Lines 14269–14271)

**Lean 4.15.0 Signature:**
```lean
theorem m26_two_mul_two : (2 : F) * 2 = 4
```

**Mathematical Statement:**
$$(2 : F) \cdot 2 = 4$$

**How It Is Proved:** Unfolds $(2 : F) \cdot 2$ definitionally to $(1 + 1) \cdot (1 + 1) = (1 + 1) + (1 + 1)$ and distributes over $1 + 1$ via `mul_add` and `mul_one`.

**Physical & Engineering Implications:** Connects the $2 R$ optimal-current denominator to the $4 R$ Jacobi maximum-power denominator in $(2 R)^2 = 4 R^2$.

### 8. `m26_half_add_half` (Lines 14273–14275)

**Lean 4.15.0 Signature:**
```lean
theorem m26_half_add_half (x : F) : x / 2 + x / 2 = x
```

**Mathematical Statement:**
$$\forall\, x \in F,\quad \frac{x}{2} + \frac{x}{2} = x$$

**How It Is Proved:** Applies `eq_of_mul_right_cancel two_ne_zero`, distributes multiplication by $2$ across the sum via `add_mul`, cancels $(x / 2) \cdot 2 = x$ via `div_mul_cancel`, and closes with `m26_mul_two`.

**Physical & Engineering Implications:** Proves that the two half-split Domenicali Joule heat flows $-(R i^2)/2$ at the hot port and $+(R i^2)/2$ at the cold port sum back to the full bulk Ohmic dissipation $R i^2$.

### 9. `m26_sq_sub_sq` (Lines 14277–14284)

**Lean 4.15.0 Signature:**
```lean
theorem m26_sq_sub_sq (x y : F) : sq x - sq y = (x - y) * (x + y)
```

**Mathematical Statement:**
$$\forall\, x, y \in F,\quad x^2 - y^2 = (x - y)(x + y)$$

**How It Is Proved:** Unfolds `sq` and expands $(x - y)(x + y)$ via `mul_add` and `sub_mul`, commutes $y \cdot x = x \cdot y$, and cancels the interior cross terms $\mp x y$ via `sub_add_sub_cancel`.

**Physical & Engineering Implications:** Drives exact completion-of-the-square identities without calculus derivatives for both Ioffe maximum Peltier cooling and Jacobi maximum thermoelectric generator power.

### 10. `m26_sub_sub_cancel_mid` (Lines 14286–14302)

**Lean 4.15.0 Signature:**
```lean
theorem m26_sub_sub_cancel_mid (a b c d : F) :
    ((a + b) - c) - ((d + b) + c) = (a - d) - (c + c)
```

**Mathematical Statement:**
$$\forall\, a, b, c, d \in F,\quad ((a + b) - c) - ((d + b) + c) = (a - d) - (c + c)$$

**How It Is Proved:** First proves the auxiliary cancellation $(a + b) - (d + b) = a - d$ via `sub_add_sub_comm` and `sub_self`, then converts subtractions to negated additions, regroups with `add_add_add_comm`, and substitutes the auxiliary lemma.

**Physical & Engineering Implications:** Cancels the common Fourier thermal-shunt heat flux $b = G_{\mathrm{th}}(T_H - T_C)$ between `teHeatHot` and `teHeatCold` while doubling the half-Joule term $c = (R i^2)/2$.

### 11. `m26_te_heat_diff` (Lines 14304–14308)

**Lean 4.15.0 Signature:**
```lean
theorem m26_te_heat_diff (dt Pi_H Pi_C G_th R T_H T_C i : F) :
    teHeatHot dt Pi_H G_th R T_H T_C i - teHeatCold dt Pi_C G_th R T_H T_C i =
      dt * ((Pi_H - Pi_C) * i - R * sq i)
```

**Mathematical Statement:**
$$Q_H - Q_C = \Delta t \, \bigl((\Pi_H - \Pi_C) i - R i^2\bigr)$$

**How It Is Proved:** Unfolds `teHeatHot` and `teHeatCold`, factors $\Delta t$ via `← mul_sub`, cancels the Fourier thermal-shunt term and combines the two half-Joule terms via `m26_sub_sub_cancel_mid` and `m26_half_add_half`, and factors $i$ out of $\Pi_H i - \Pi_C i$ via `← sub_mul`.

**Physical & Engineering Implications:** Shows that net thermal power disappearing between the hot and cold reservoirs depends solely on the Peltier coefficient difference $(\Pi_H - \Pi_C)i$ minus bulk Joule heat $R i^2$, completely independent of Fourier parasitic thermal conductance $G_{\mathrm{th}}$.

### 12. `emergent_kelvin_first_relation_iff` (Lines 14319–14356)

**Lean 4.15.0 Signature:**
```lean
theorem emergent_kelvin_first_relation_iff
    (dt Pi_H Pi_C G_th R alpha_S T_H T_C i : F) :
    (teHeatHot dt Pi_H G_th R T_H T_C i - teHeatCold dt Pi_C G_th R T_H T_C i) +
      dt * (teVoltage R alpha_S T_H T_C i * i) =
      dt * ((Pi_H - Pi_C - alpha_S * (T_H - T_C)) * i) ∧
    (dt ≠ 0 → i ≠ 0 →
      (teHeatHot dt Pi_H G_th R T_H T_C i - teHeatCold dt Pi_C G_th R T_H T_C i =
        -(dt * (teVoltage R alpha_S T_H T_C i * i)) ↔
       Pi_H - Pi_C = alpha_S * (T_H - T_C)))
```

**Mathematical Statement:**
$$(Q_H - Q_C) + \Delta t \, (v_{\mathrm{TE}} \cdot i) = \Delta t \, \bigl((\Pi_H - \Pi_C - \alpha_S (T_H - T_C)) i\bigr) \quad\land\quad \Bigl(\Delta t \neq 0 \implies i \neq 0 \implies \bigl(Q_H - Q_C = -\Delta t\,(v_{\mathrm{TE}} \cdot i) \iff \Pi_H - \Pi_C = \alpha_S (T_H - T_C)\bigr)\Bigr)$$

**How It Is Proved:** Expands $v_{\mathrm{TE}} \cdot i = R i^2 - \alpha_S (T_H - T_C) i$, adds it to `m26_te_heat_diff`, and cancels $\mp R i^2$ identically via `sub_add_sub_cancel` to obtain the exact First-Law residual $\Delta t ((\Pi_H - \Pi_C - \alpha_S(T_H - T_C))i)$. For $\Delta t \neq 0$ and $i \neq 0$, rewrites $Q_H - Q_C = -W_{\mathrm{in}}$ via `m26_eq_neg_iff_add_eq_zero` and sequentially cancels $\Delta t$ (`m26_eq_of_mul_left_cancel`) and $i$ (`eq_of_mul_right_cancel`).

**Physical & Engineering Implications:** Derives **Lord Kelvin's First Thermoelectric Relation** ($\Pi_H - \Pi_C = \alpha_S (T_H - T_C)$ in constant-$\alpha_S$ form) purely from First-Law energy conservation: both Fourier conductance $G_{\mathrm{th}}$ and Ohmic resistance $R$ cancel out of the First-Law defect, forcing the junction Peltier drop to match the Seebeck open-circuit EMF.

### 13. `m26_first_law_of_kelvin_first` (Lines 14360–14367)

**Lean 4.15.0 Signature:**
```lean
theorem m26_first_law_of_kelvin_first
    {Pi_H Pi_C alpha_S T_H T_C : F} (dt G_th R i : F)
    (h_k1 : Pi_H - Pi_C = alpha_S * (T_H - T_C)) :
    teHeatHot dt Pi_H G_th R T_H T_C i - teHeatCold dt Pi_C G_th R T_H T_C i =
      -(dt * (teVoltage R alpha_S T_H T_C i * i))
```

**Mathematical Statement:**
$$\Pi_H - \Pi_C = \alpha_S (T_H - T_C) \implies Q_H - Q_C = -\Delta t \, (v_{\mathrm{TE}} \cdot i)$$

**How It Is Proved:** Applies `m26_eq_neg_iff_add_eq_zero.mpr`, substitutes the residual identity `.1` from `emergent_kelvin_first_relation_iff`, and zeroes out $\Pi_H - \Pi_C - \alpha_S(T_H - T_C) = 0$ via `sub_eq_zero_iff.mpr h_k1`.

**Physical & Engineering Implications:** Establishes unconditional First-Law work-heat equivalence $Q_H - Q_C = W_{\mathrm{gen}}$ for all currents $i$ (including $i = 0$) and all steps $\Delta t$ (including $\Delta t = 0$), serving as the energy backbone for the Carnot and COP bounds.

### 14. `m26_div_left_mul_two_prod` (Lines 14369–14376)

**Lean 4.15.0 Signature:**
```lean
theorem m26_div_left_mul_two_prod {T_C T_H : F} (X : F) (hTC : T_C ≠ 0) :
    (X / T_C) * (2 * (T_C * T_H)) = (X * 2) * T_H
```

**Mathematical Statement:**
$$T_C \neq 0 \implies \left(\frac{X}{T_C}\right) \cdot \bigl(2 (T_C T_H)\bigr) = (X \cdot 2) \cdot T_H$$

**How It Is Proved:** Reassociates and commutes $2 (T_C T_H) = T_C (2 T_H)$, cancels $(X / T_C) \cdot T_C = X$ using `div_mul_cancel X hTC`, and reassociates $X (2 T_H) = (X \cdot 2) T_H$.

**Physical & Engineering Implications:** Clears the cold-bath temperature denominator $T_C$ and the half-Joule denominator $2$ simultaneously when multiplying $\Delta S_{\mathrm{univ}}$ by $2 T_C T_H$.

### 15. `m26_div_right_mul_two_prod` (Lines 14378–14385)

**Lean 4.15.0 Signature:**
```lean
theorem m26_div_right_mul_two_prod {T_C T_H : F} (Y : F) (hTH : T_H ≠ 0) :
    (Y / T_H) * (2 * (T_C * T_H)) = (Y * 2) * T_C
```

**Mathematical Statement:**
$$T_H \neq 0 \implies \left(\frac{Y}{T_H}\right) \cdot \bigl(2 (T_C T_H)\bigr) = (Y \cdot 2) \cdot T_C$$

**How It Is Proved:** Commutes $T_C T_H = T_H T_C$, regroups $2 (T_H T_C) = T_H (2 T_C)$, cancels $(Y / T_H) \cdot T_H = Y$ via `div_mul_cancel Y hTH`, and reassociates to $(Y \cdot 2) T_C$.

**Physical & Engineering Implications:** Clears the hot-bath temperature denominator $T_H$ and the half-Joule denominator $2$ simultaneously when multiplying $\Delta S_{\mathrm{univ}}$ by $2 T_C T_H$.

### 16. `m26_add_sub_sub_rearrange` (Lines 14387–14393)

**Lean 4.15.0 Signature:**
```lean
theorem m26_add_sub_sub_rearrange (p q r s : F) :
    (p + q) - (r - s) = (p - r) + (q + s)
```

**Mathematical Statement:**
$$\forall\, p, q, r, s \in F,\quad (p + q) - (r - s) = (p - r) + (q + s)$$

**How It Is Proved:** Rewrites subtractions as additions of negatives via `sub_eq_add_neg`, distributes negation over $r - s$ via `neg_add` and `neg_neg`, and permutes the four summands with `add_add_add_comm`.

**Physical & Engineering Implications:** Separates reversible/Fourier difference terms $(p - r)$ from additive irreversible Joule entropy terms $(q + s) = j T_H + j T_C$ in the denominator-cleared universe entropy balance.

### 17. `m26_te_entropy_mul_two_prod` (Lines 14397–14465)

**Lean 4.15.0 Signature:**
```lean
theorem m26_te_entropy_mul_two_prod
    (dt Pi_H Pi_C G_th R T_H T_C i : F)
    (hTC : T_C ≠ 0) (hTH : T_H ≠ 0) :
    teEntropyUniv dt Pi_H Pi_C G_th R T_H T_C i * (2 * (T_C * T_H)) =
      dt * ((2 * ((Pi_C * T_H - Pi_H * T_C) * i) + 2 * (G_th * sq (T_H - T_C))) +
            (R * sq i) * (T_H + T_C))
```

**Mathematical Statement:**
$$T_C \neq 0 \land T_H \neq 0 \implies \Delta S_{\mathrm{univ}} \cdot \bigl(2 (T_C T_H)\bigr) = \Delta t \Bigl(2 (\Pi_C T_H - \Pi_H T_C) i + 2 G_{\mathrm{th}} (T_H - T_C)^2 + (R i^2)(T_H + T_C)\Bigr)$$

**How It Is Proved:** Multiplies `teEntropyUniv` by $2(T_C T_H)$, clears $T_C$, $T_H$, and $1/2$ via `m26_div_left_mul_two_prod`, `m26_div_right_mul_two_prod`, and `div_mul_cancel _ two_ne_zero`, regroups via `m26_add_sub_sub_rearrange`, and factors the Fourier difference $2 G_{\mathrm{th}}(T_H - T_C) T_H - 2 G_{\mathrm{th}}(T_H - T_C) T_C = 2 G_{\mathrm{th}}(T_H - T_C)^2$.

**Physical & Engineering Implications:** The master polynomial entropy decomposition of Module 29: exposes the linear reversible Peltier anomaly $2(\Pi_C T_H - \Pi_H T_C)i$ sitting alongside two strictly quadratic irreversible terms (Fourier $2 G_{\mathrm{th}} \Delta T^2$ and Joule $R i^2 (T_H + T_C)$).

### 18. `emergent_kelvin_second_relation_clausius_sufficiency` (Lines 14476–14558)

**Lean 4.15.0 Signature:**
```lean
theorem emergent_kelvin_second_relation_clausius_sufficiency
    {Pi_H Pi_C alpha_S T_H T_C : F} (dt G_th R i : F)
    (hPiH : Pi_H = alpha_S * T_H) (hPiC : Pi_C = alpha_S * T_C)
    (hTH : (0 : F) < T_H) (hTC : (0 : F) < T_C) :
    teEntropyUniv dt Pi_H Pi_C G_th R T_H T_C i =
      ((dt * R * sq i) / 2) * (1 / T_C + 1 / T_H) +
        (dt * G_th * sq (T_H - T_C)) / (T_C * T_H) ∧
    teEntropyUniv dt Pi_H Pi_C G_th R T_H T_C i =
      ((dt * R * sq i) * (T_H + T_C)) / (2 * (T_C * T_H)) +
        (dt * G_th * sq (T_H - T_C)) / (T_C * T_H) ∧
    ((0 : F) ≤ dt → (0 : F) ≤ R → (0 : F) ≤ G_th →
      (0 : F) ≤ teEntropyUniv dt Pi_H Pi_C G_th R T_H T_C i)
```

**Mathematical Statement:**
$$\Pi_H = \alpha_S T_H \land \Pi_C = \alpha_S T_C \land T_H > 0 \land T_C > 0 \implies \begin{cases} \Delta S_{\mathrm{univ}} = \dfrac{\Delta t R i^2}{2}\!\left(\dfrac{1}{T_C} + \dfrac{1}{T_H}\right) + \dfrac{\Delta t G_{\mathrm{th}}(T_H - T_C)^2}{T_C T_H} \\[8pt] \Delta S_{\mathrm{univ}} = \dfrac{(\Delta t R i^2)(T_H + T_C)}{2 T_C T_H} + \dfrac{\Delta t G_{\mathrm{th}}(T_H - T_C)^2}{T_C T_H} \\[8pt] (\Delta t \ge 0 \land R \ge 0 \land G_{\mathrm{th}} \ge 0) \implies \Delta S_{\mathrm{univ}} \ge 0 \end{cases}$$

**How It Is Proved:** Substitutes $\Pi_H = \alpha_S T_H$ and $\Pi_C = \alpha_S T_C$ to prove exact Onsager cancellation $\Pi_C T_H - \Pi_H T_C = \alpha_S T_C T_H - \alpha_S T_H T_C = 0$ in `m26_te_entropy_mul_two_prod`. Cancels $2(T_C T_H) > 0$ via `eq_of_mul_right_cancel` to obtain both closed-form rational expressions (using $(1/T_C + 1/T_H)(T_C T_H) = T_H + T_C$) and proves $\Delta S_{\mathrm{univ}} \ge 0$ as a sum of non-negative ratios via `m26_div_nonneg`.

**Physical & Engineering Implications:** Proves that Lord Kelvin's 1854 Second Relation ($\Pi = \alpha_S T$) makes Peltier heat pumping **thermodynamically reversible** ($\Pi_C i / T_C - \Pi_H i / T_H = 0$), leaving only sum-of-squares Joule and Fourier irreversibilities and unconditionally satisfying the Clausius Second Law.

### 19. `m26_te_entropy_strict_pos` (Lines 14563–14596)

**Lean 4.15.0 Signature:**
```lean
theorem m26_te_entropy_strict_pos
    {Pi_H Pi_C alpha_S T_H T_C dt G_th R i : F}
    (hPiH : Pi_H = alpha_S * T_H) (hPiC : Pi_C = alpha_S * T_C)
    (hTH : (0 : F) < T_H) (hTC : (0 : F) < T_C)
    (hdt : (0 : F) < dt) (hR : (0 : F) ≤ R) (hG : (0 : F) ≤ G_th)
    (h_act : ((0 : F) < R ∧ i ≠ 0) ∨ ((0 : F) < G_th ∧ T_H ≠ T_C)) :
    (0 : F) < teEntropyUniv dt Pi_H Pi_C G_th R T_H T_C i
```

**Mathematical Statement:**
$$\Pi_H = \alpha_S T_H \land \Pi_C = \alpha_S T_C \land T_H, T_C, \Delta t > 0 \land R, G_{\mathrm{th}} \ge 0 \land \bigl((R > 0 \land i \neq 0) \lor (G_{\mathrm{th}} > 0 \land T_H \neq T_C)\bigr) \implies \Delta S_{\mathrm{univ}} > 0$$

**How It Is Proved:** Rewrites `teEntropyUniv` into the sum-of-squares rational form from `emergent_kelvin_second_relation_clausius_sufficiency` and case-splits on `h_act`: either the Joule numerator $(\Delta t R i^2)(T_H + T_C) > 0$ via `sq_pos_of_ne_zero` (`add_pos_of_pos_of_nonneg`), or the Fourier numerator $\Delta t G_{\mathrm{th}}(T_H - T_C)^2 > 0$ (`add_pos_of_nonneg_of_pos`).

**Physical & Engineering Implications:** Establishes strict Second-Law irreversibility ($\Delta S_{\mathrm{univ}} > 0$) whenever any real parasitic resistance $R > 0$ carries current or any thermal shunt $G_{\mathrm{th}} > 0$ spans a temperature gradient — the exact physical root of strict sub-Carnot efficiency in real thermoelectrics.

### 20. `emergent_kelvin_second_relation_clausius_demon_necessity` (Lines 14610–14704)

**Lean 4.15.0 Signature:**
```lean
theorem emergent_kelvin_second_relation_clausius_demon_necessity
    {dt Pi_H Pi_C alpha_S R T_H T_C : F}
    (h_k1 : Pi_H - Pi_C = alpha_S * (T_H - T_C))
    (hdt : (0 : F) < dt) (hR : (0 : F) < R)
    (hTH : (0 : F) < T_H) (hTC : (0 : F) < T_C)
    (hT_ne : T_H ≠ T_C) (h_viol : Pi_C ≠ alpha_S * T_C) :
    let i_demon
```

**Mathematical Statement:**
$$\Pi_H - \Pi_C = \alpha_S (T_H - T_C) \land \Delta t, R, T_H, T_C > 0 \land T_H \neq T_C \land \Pi_C \neq \alpha_S T_C \implies \text{for } i_{\mathrm{demon}} := -\frac{(\Pi_C - \alpha_S T_C)(T_H - T_C)}{R(T_H + T_C)},\quad \Delta S_{\mathrm{univ}}(G_{\mathrm{th}}=0, i_{\mathrm{demon}}) = -\frac{\Delta t \bigl((\Pi_C - \alpha_S T_C)(T_H - T_C)\bigr)^2}{2 T_C T_H \cdot R(T_H + T_C)} < 0$$

**How It Is Proved:** Eliminates $\Pi_H = \Pi_C + \alpha_S(T_H - T_C)$ from Kelvin's First Relation to factor the Onsager anomaly $\Pi_C T_H - \Pi_H T_C = M := (\Pi_C - \alpha_S T_C)(T_H - T_C)$. Evaluates `m26_te_entropy_mul_two_prod` at $G_{\mathrm{th}} = 0$ and $i_{\mathrm{demon}} = -M / D$ where $D = R(T_H + T_C) > 0$: the linear anomaly $2 M i_{\mathrm{demon}} = -2 M^2 / D$ overpowers the quadratic Joule entropy $+M^2 / D$, collapsing to $-M^2 / D$. Cancels $2 T_C T_H D > 0$ and applies `sq_pos_of_ne_zero` + `m26_neg_lt_zero_of_pos` to prove $\Delta S_{\mathrm{univ}} < 0$.

**Physical & Engineering Implications:** A landmark constructive proof: **derives Onsager reciprocity $\Pi = \alpha_S T$ without microscopic statistical mechanics or time-reversal postulates!** Any material violating $\Pi_C = \alpha_S T_C$ while conserving First-Law energy could be driven at the explicit small current $i_{\mathrm{demon}}$ (where linear Peltier anomaly dominates quadratic $R i^2$ Joule heating) to destroy universe entropy ($\Delta S_{\mathrm{univ}} < 0$), creating a perpetual-motion machine of the second kind (a physical Clausius demon).

### 21. `emergent_kelvin_second_relation_iff_clausius` (Lines 14714–14750)

**Lean 4.15.0 Signature:**
```lean
theorem emergent_kelvin_second_relation_iff_clausius
    {dt Pi_H Pi_C alpha_S R T_H T_C : F}
    (h_k1 : Pi_H - Pi_C = alpha_S * (T_H - T_C))
    (hdt : (0 : F) < dt) (hR : (0 : F) < R)
    (hTH : (0 : F) < T_H) (hTC : (0 : F) < T_C)
    (hT_ne : T_H ≠ T_C) :
    (∀ i : F, (0 : F) ≤ teEntropyUniv dt Pi_H Pi_C 0 R T_H T_C i) ↔
      (Pi_H = alpha_S * T_H ∧ Pi_C = alpha_S * T_C)
```

**Mathematical Statement:**
$$\Pi_H - \Pi_C = \alpha_S (T_H - T_C) \land \Delta t, R, T_H, T_C > 0 \land T_H \neq T_C \implies \Bigl(\bigl(\forall\, i \in F,\; 0 \le \Delta S_{\mathrm{univ}}(G_{\mathrm{th}}=0, i)\bigr) \iff \bigl(\Pi_H = \alpha_S T_H \land \Pi_C = \alpha_S T_C\bigr)\Bigr)$$

**How It Is Proved:** Proves necessity constructively without `Classical.choice` by case-splitting on `OrderedField.lt_trichotomy Pi_C (alpha_S * T_C)`: both strict inequality branches ($<$ and $>$) yield $\Pi_C \neq \alpha_S T_C$, triggering `emergent_kelvin_second_relation_clausius_demon_necessity` at $i_{\mathrm{demon}}$ to contradict $0 \le \Delta S_{\mathrm{univ}}(i_{\mathrm{demon}})$. Once $\Pi_C = \alpha_S T_C$ is forced, $\Pi_H = \alpha_S T_H$ follows algebraically from $h_{k1}$. Sufficiency invokes `emergent_kelvin_second_relation_clausius_sufficiency` at $G_{\mathrm{th}} = 0$.

**Physical & Engineering Implications:** Establishes the exact logical equivalence between macroeconomic Second-Law passivity ($\forall i,\, \Delta S_{\mathrm{univ}}(i) \ge 0$) and microscopic Onsager-Kelvin reciprocity ($\Pi_H = \alpha_S T_H,\, \Pi_C = \alpha_S T_C$) in any First-Law-conserving thermoelectric device.

### 22. `emergent_thermoelectric_carnot_efficiency_bound` (Lines 14770–14870)

**Lean 4.15.0 Signature:**
```lean
theorem emergent_thermoelectric_carnot_efficiency_bound
    {Pi_H Pi_C alpha_S T_H T_C dt R G_th : F} (i : F)
    (hPiH : Pi_H = alpha_S * T_H) (hPiC : Pi_C = alpha_S * T_C)
    (hTC : (0 : F) < T_C) (hTH : (0 : F) < T_H)
    (hdt : (0 : F) ≤ dt) (hR : (0 : F) ≤ R) (hG : (0 : F) ≤ G_th) :
    let W_gen
```

**Mathematical Statement:**
$$\Pi_H = \alpha_S T_H \land \Pi_C = \alpha_S T_C \land T_C, T_H > 0 \land \Delta t, R, G_{\mathrm{th}} \ge 0 \implies \begin{cases} W_{\mathrm{gen}} + T_C \Delta S_{\mathrm{univ}} = \left(\dfrac{T_H - T_C}{T_H}\right) Q_H \quad\text{(Gouy–Stodola Lost-Work Identity)} \\[8pt] W_{\mathrm{gen}} \le \left(\dfrac{T_H - T_C}{T_H}\right) Q_H \quad\text{(Carnot 1824 Bound, } < \text{ if active } R \text{ or } G_{\mathrm{th}}\text{)} \\[8pt] (T_H - T_C) Q_{C,\mathrm{abs}} + (T_C T_H)\Delta S_{\mathrm{univ}} = T_C W_{\mathrm{in}} \;\land\; (T_H - T_C) Q_{C,\mathrm{abs}} \le T_C W_{\mathrm{in}} \end{cases}$$

**How It Is Proved:** Combines First-Law energy balance $W_{\mathrm{gen}} = Q_H - Q_C$ (`m26_first_law_of_kelvin_first`) with $T_C \Delta S_{\mathrm{univ}} = Q_C - (T_C / T_H) Q_H$ so that $Q_C$ cancels identically via `sub_add_sub_cancel`, leaving $W_{\mathrm{gen}} + T_C \Delta S_{\mathrm{univ}} = ((T_H - T_C)/T_H) Q_H$. Non-negativity (`emergent_kelvin_second_relation_clausius_sufficiency`) and strict positivity (`m26_te_entropy_strict_pos`) of $\Delta S_{\mathrm{univ}}$ immediately yield the weak and strict Carnot bounds, plus the dual denominator-free Peltier refrigerator identity.

**Physical & Engineering Implications:** Derives **Sadi Carnot's 1824 Heat-Engine Efficiency Limit** $\eta \le 1 - T_C / T_H$ and the **Gouy-Stodola Lost-Work Theorem** $W_{\mathrm{lost}} = T_C \Delta S_{\mathrm{univ}}$ as emergent circuit theorems from Ohm, Fourier, Seebeck, and Peltier branch laws alone—with zero Carnot-cycle axioms assumed.

### 23. `emergent_peltier_carnot_cop_bound` (Lines 14878–14941)

**Lean 4.15.0 Signature:**
```lean
theorem emergent_peltier_carnot_cop_bound
    {Pi_H Pi_C alpha_S T_H T_C dt R G_th : F} (i : F)
    (hPiH : Pi_H = alpha_S * T_H) (hPiC : Pi_C = alpha_S * T_C)
    (hTC : (0 : F) < T_C) (hTCH : T_C < T_H)
    (hdt : (0 : F) ≤ dt) (hR : (0 : F) ≤ R) (hG : (0 : F) ≤ G_th) :
    (teHeatColdAbsorbed dt Pi_C G_th R T_H T_C i +
      ((T_C * T_H) / (T_H - T_C)) * teEntropyUniv dt Pi_H Pi_C G_th R T_H T_C i =
      (T_C / (T_H - T_C)) * teWorkIn dt R alpha_S T_H T_C i) ∧
    (teHeatColdAbsorbed dt Pi_C G_th R T_H T_C i ≤
      (T_C / (T_H - T_C)) * teWorkIn dt R alpha_S T_H T_C i) ∧
    ((0 : F) < dt → (((0 : F) < R ∧ i ≠ 0) ∨ (0 : F) < G_th) →
      teHeatColdAbsorbed dt Pi_C G_th R T_H T_C i <
        (T_C / (T_H - T_C)) * teWorkIn dt R alpha_S T_H T_C i)
```

**Mathematical Statement:**
$$0 < T_C < T_H \implies \begin{cases} Q_{C,\mathrm{abs}} + \dfrac{T_C T_H}{T_H - T_C}\,\Delta S_{\mathrm{univ}} = \left(\dfrac{T_C}{T_H - T_C}\right) W_{\mathrm{in}} \\[8pt] Q_{C,\mathrm{abs}} \le \left(\dfrac{T_C}{T_H - T_C}\right) W_{\mathrm{in}} \quad\text{(strict } < \text{ if } \Delta t > 0 \text{ and } (R > 0 \land i \neq 0) \lor G_{\mathrm{th}} > 0\text{)} \end{cases}$$

**How It Is Proved:** Uses $0 < T_H - T_C$ (`sub_pos_of_lt hTCH`) to divide the denominator-free Peltier identity from `emergent_thermoelectric_carnot_efficiency_bound` by $T_H - T_C$ via `m26_eq_of_mul_left_cancel hdT_ne`, then applies non-negativity and strict positivity of $((T_C T_H)/(T_H - T_C)) \Delta S_{\mathrm{univ}}$.

**Physical & Engineering Implications:** Proves the exact fractional **Carnot Refrigerator Coefficient of Performance** ceiling $\mathrm{COP}_{\mathrm{cool}} = Q_{C,\mathrm{abs}} / W_{\mathrm{in}} \le T_C / (T_H - T_C)$ for solid-state Peltier coolers pumping heat uphill ($T_C < T_H$), quantifying exact cooling capacity lost per unit of Joule and Fourier entropy generation.

### 24. `emergent_ioffe_max_peltier_cooling_and_deltaT` (Lines 14956–15106)

**Lean 4.15.0 Signature:**
```lean
theorem emergent_ioffe_max_peltier_cooling_and_deltaT
    {Pi_C alpha_S T_H T_C dt R G_th : F} (i : F)
    (hPiC : Pi_C = alpha_S * T_C) (hR : (0 : F) < R) :
    let i_opt
```

**Mathematical Statement:**
$$\Pi_C = \alpha_S T_C \land R > 0 \implies \text{for } i_{\mathrm{opt}} := -\frac{\alpha_S T_C}{R},\; Q_{\max} := \Delta t\!\left(\frac{(\alpha_S T_C)^2}{2 R} - G_{\mathrm{th}}(T_H - T_C)\right): \begin{cases} Q_{C,\mathrm{abs}}(i) = Q_{\max} - \Delta t\,\dfrac{R(i - i_{\mathrm{opt}})^2}{2} \\[8pt] \Delta t \ge 0 \implies Q_{C,\mathrm{abs}}(i) \le Q_{\max} \\[8pt] \Delta t > 0 \land G_{\mathrm{th}} > 0 \land Q_{C,\mathrm{abs}}(i) \ge 0 \implies T_H - T_C \le \dfrac{(\alpha_S T_C)^2}{2 R G_{\mathrm{th}}} = \dfrac{1}{2} Z T_C^2 \end{cases}$$

**How It Is Proved:** Completes the square algebraically on $-(\alpha_S T_C i + G_{\mathrm{th}}(T_H - T_C) + R i^2 / 2)$ by multiplying by $2 R > 0$ (`eq_of_mul_right_cancel h2R_ne`) and applying `m26_sq_sub_sq A (R * i + A)` around $i_{\mathrm{opt}} = -(\alpha_S T_C)/R$. When $Q_{C,\mathrm{abs}}(i) \ge 0$ with $\Delta t, G_{\mathrm{th}} > 0$, deduces $0 \le Q_{\max}$, extracts $0 \le (\alpha_S T_C)^2/(2R) - G_{\mathrm{th}}(T_H - T_C)$ via `OrderedField.lt_trichotomy`, and divides by $G_{\mathrm{th}}$ to bound $T_H - T_C$.

**Physical & Engineering Implications:** Derives **Abram Ioffe's Thermoelectric Figure-of-Merit Law** ($Z = \alpha_S^2 / (R G_{\mathrm{th}})$): a single-stage Peltier cooler attains peak cooling power at $i_{\mathrm{opt}} = -\alpha_S T_C / R$ and hits an absolute cold-junction temperature floor $\Delta T_{\max} = T_H - T_C \le \frac{1}{2} Z T_C^2$ where Fourier heat back-leakage completely saturates net Peltier-minus-Joule cooling. Directly explains why high-$ZT$ materials ($\mathrm{Bi_2Te_3}$, $\mathrm{Sb_2Te_3}$) require high Seebeck coefficient $\alpha_S$, low electrical resistance $R$, and low lattice thermal conductance $G_{\mathrm{th}}$.

### 25. `emergent_jacobi_max_thermoelectric_power` (Lines 15119–15220)

**Lean 4.15.0 Signature:**
```lean
theorem emergent_jacobi_max_thermoelectric_power
    {alpha_S T_H T_C dt R : F} (i : F) (hR : (0 : F) < R) :
    let E
```

**Mathematical Statement:**
$$R > 0 \implies \text{for } E := \alpha_S (T_H - T_C),\; i_{\mathrm{mp}} := \frac{E}{2 R},\; W_{\max} := \Delta t\,\frac{E^2}{4 R}: \begin{cases} W_{\mathrm{gen}}(i) = W_{\max} - \Delta t \, R (i - i_{\mathrm{mp}})^2 \\[6pt] \Delta t \ge 0 \implies W_{\mathrm{gen}}(i) \le W_{\max} \\[6pt] W_{\mathrm{gen}}(i_{\mathrm{mp}}) = W_{\max} \;\land\; v_{\mathrm{TE}}(i_{\mathrm{mp}}) = -\dfrac{E}{2} \end{cases}$$

**How It Is Proved:** Clears the $4 R > 0$ denominator via `eq_of_mul_right_cancel h4R_ne`, rewrites $R \cdot (4 R) = (2 R)(2 R)$ using `m26_two_mul_two`, and applies difference-of-squares `m26_sq_sub_sq E ((2 * R) * j - E)` to prove $-(R j - E) j = E^2 / (4 R) - R(j - i_{\mathrm{mp}})^2$ for all currents $j$. Evaluates at $j = i_{\mathrm{mp}}$ to prove exact attainment $W_{\mathrm{gen}}(i_{\mathrm{mp}}) = W_{\max}$ and half-open-circuit matched voltage $v_{\mathrm{TE}}(i_{\mathrm{mp}}) = -E/2$.

**Physical & Engineering Implications:** Proves **Jacobi's Maximum Power Transfer Theorem** for Seebeck thermoelectric generators (RTGs and waste-heat harvesters): electrical power output peaks uniquely when external load resistance equals internal leg resistance ($R_L = R$), drawing half the short-circuit current $i_{\mathrm{mp}} = \alpha_S \Delta T / (2 R)$ at half the open-circuit Seebeck voltage $-\alpha_S \Delta T / 2$ to deliver $P_{\max} = (\alpha_S \Delta T)^2 / (4 R)$.