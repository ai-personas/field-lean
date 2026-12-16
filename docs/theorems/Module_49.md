# Module 49: Resistive-Corrected Two-Step Rational Deadbeat Zero-Ringing Chip PDN & EV Contactor Precharge Circuit

## Visual Proof & Implication Series (Module 49)

### 1. Labeled Educational Infographic — Practical Circuit Inventions Part A: Deadbeat Precharger, ZCS Shuttle, Harvester, eFuse, Tomography & Zero-Ripple Choke (Modules 49–54)
![Module 49 Educational Infographic](../../graphics/infographic_07_practical_inventions_m49_m54.jpg)

### 2. Three-Panel Quantitative Step-by-Step Proof & Implication Storyboard
![Module 49 3-Panel Visual Proof Storyboard](../../graphics/proof_series_m49.png)

### 3. Physical Domain & Hardware Architecture Plate
![Module 49 Physical Architecture Plate](../../graphics/m49_deadbeat_precharger_hero.jpg)

> **Lean 4.15.0 Module Source**: [`lean/modules/Module_49_The_Resistive_Corrected_Two_Step_Rational_Deadbe.lean`](../../lean/modules/Module_49_The_Resistive_Corrected_Two_Step_Rational_Deadbe.lean) (2,272 lines, **47 machine-verified theorems**, `0 sorryAx`, `0 Classical.choice`)

- **Source File**: `axiomatic_circuits.lean` (Lines `38145–40416`)
- **Lean Section**: `DeadbeatResonantPrechargeAndZeroRingPDNModule`
- **Ordered-Field Foundation**: Stock Lean `4.15.0` `Init` core over `variable {F : Type u} [OrderedField F]` (zero `Mathlib`, zero `sorry`, zero global `axiom`)
- **Declarations**: `1` structure, `11` definitions (`def`), and **`47` machine-verified theorems** (`35` algebraic & MNA state-transition helpers + `12` `invented_deadbeat_*` flagship hardware theorems — **100% documented below**)

## 1. Big Picture & Hardware Invention Overview

Every high-power DC bus—from an **800 V electric-vehicle traction inverter contactor** and **48 V AI server rack hot-swap backplane** down to a **sub-1 V chiplets power distribution network (PDN)**—faces a destructive transient dilemma upon energization. Connecting a stiff voltage rail $V_{\mathrm{bus}}$ directly through parasitic trace/busbar inductance $L$ and series resistance $R$ into an uncharged decoupling capacitor bank $C$ excites a lightly damped $LC$ oscillation that swings toward **$2\,V_{\mathrm{bus}}$** ($100\%$ overvoltage stress) while trapping peak kinetic current $i_1 > 0$ inside $L$. Conversely, conventional precharge resistors eliminate ringing only by burning $\frac{1}{2} C V_{\mathrm{bus}}^2$ ($50\%$ of supplied source work) as waste heat over slow $5\,RC$ exponential tails.

Classical lossless *Posicast* half-step control suggests stepping the drive rail to $\frac{1}{2} V_{\mathrm{bus}}$ for half a resonant period and then stepping to $V_{\mathrm{bus}}$. However, as **Theorem 49.3 (`invented_deadbeat_naive_half_bus_resistive_shortfall`)** proves, in **every physical circuit with nonzero ESR/busbar resistance $R > 0$**, a $\frac{1}{2} V_{\mathrm{bus}}$ precharge tap falls strictly short of $V_{\mathrm{bus}}$ by $\Delta V = V_{\mathrm{bus}} \frac{R C}{\Delta t + R C} > 0$, triggering a secondary inrush current spike and welding arc when the main contactor closes.

**Module 49 invents and machine-verifies the exact resistive-corrected rational deadbeat precharge architecture:**
1. **Single-Tap Resonant Resistive Pre-Compensation (`Theorem 49.4`)**: At the half-cycle midpoint step $\Delta t^2 = 4 L C$, driving the series $R$-$L$-$C$ rail from a single resistive-corrected tap
   $$V_{\mathrm{tap}} = V_{\mathrm{bus}} \frac{\Delta t + R C}{2 \Delta t} = V_{\mathrm{bus}} \frac{4 L + R \Delta t}{8 L}$$
   for two discrete midpoint steps drives $(v_0, i_0) = (0, 0) \to (v_1, i_1) = \left(\frac{V_{\mathrm{bus}}}{2}, \frac{C V_{\mathrm{bus}}}{\Delta t}\right) \to (v_2, i_2) = (V_{\mathrm{bus}}, 0)$ **identically** for arbitrary $R \ge 0$, leaving **zero residual ringing energy** ($E_{\mathrm{ring}} = 0$) and enabling **zero-voltage, zero-current (ZVS + ZCS) arc-free contactor closure (`Theorem 49.5`)**.
2. **Universal Off-Resonance Two-Tap Synthesis (`Theorems 49.6–49.7`)**: When digital clock granularity fixes $\Delta t^2 \neq 4 L C$, two closed-form rational taps $(V_1, V_2)$ still achieve exact two-step deadbeat settling $(v_2 = V_{\mathrm{bus}}, i_2 = 0)$, collapsing to a single tap $V_1 = V_2 = V_{\mathrm{tap}}$ **if and only if** $\Delta t^2 = 4 L C$.
3. **50% Dissipation Cut & Global Cauchy Optimality (`Theorems 49.8–49.9`)**: Total Joule dissipation equals $E_{J,\mathrm{2step}} = \frac{R C^2 V_{\mathrm{bus}}^2}{2\Delta t}$, cutting single-step Joule loss by **exactly 50%** and attaining the global minimum over *all* possible two-step current schedules.
4. **Universal Zero-Overshoot & Quadratic Tolerance Immunity (`Theorems 49.10–49.12`)**: Under *arbitrary* $LC$ tank parameter drift, $v_2 - V_{\mathrm{bus}} = -\frac{V_{\mathrm{bus}}(4LC - \Delta t^2)^2}{D^2} \le 0$ (**never overshoots $V_{\mathrm{bus}}$!**) with residual energy scaling quadratically in $(4LC - \Delta t^2)^2$, while pure resistance drift $R \neq R_{\mathrm{nom}}$ preserves $i_2 = 0$ identically.

## 2. Circuit Topology & Quoted-Label Mermaid Schematic

```mermaid
flowchart LR
  BUS["HV DC Bus Rail (V_bus)"]
  TAP["Resistive-Corrected Precharge Tap: V_tap = V_bus * (dt + R*C) / (2*dt)"]
  SW_BYP["Main Bypass Contactor / Power FET (Closes Arc-Free at t = 2*dt: dV = 0, i_2 = 0)"]
  SW_PRE["2-Step Precharge Switch (Active on Steps k = 0, 1; or Universal 2-Tap V_1, V_2)"]
  NODE_DRV["Drive Node (V_drive)"]
  RES["Parasitic Busbar + Switch ESR (R >= 0)"]
  IND["Series Stray / Precharge Inductor (L > 0, dt^2 = 4*L*C)"]
  CAP["Chip PDN / DC-Link Capacitor Bank (C > 0: v_0 = 0 -> v_1 = V_bus/2 -> v_2 = V_bus)"]
  GND["Return Reference (0 V)"]

  BUS --> SW_BYP
  TAP --> SW_PRE
  SW_BYP --> NODE_DRV
  SW_PRE --> NODE_DRV
  NODE_DRV --> RES
  RES --> IND
  IND --> CAP
  CAP --> GND
```

## 3. Three-Panel Visual Proof & Hardware Implication Storyboard

- **Panel (a) — Naive Failure Modes (`Theorems 49.2 & 49.3`)**: Direct hot-plugging ($V_{\mathrm{drive}} = V_{\mathrm{bus}}$) launches an underdamped ring reaching $2\,V_{\mathrm{bus}}$ when $R = 0$ and overshooting by $V_{\mathrm{bus}}\frac{\Delta t - R C}{\Delta t + R C} > 0$ whenever $R C < \Delta t$, while naive half-bus precharging ($\frac{1}{2}V_{\mathrm{bus}}$) stalls below target by $V_{\mathrm{bus}}\frac{R C}{\Delta t + R C} > 0$.
- **Panel (b) — Lean 4 Algebraic Proof Mechanism (`Theorems 49.4–49.9`)**: Applying $V_{\mathrm{tap}} = V_{\mathrm{bus}}\frac{\Delta t + R C}{2\Delta t}$ places the midpoint state at $(v_1, i_1) = (\frac{1}{2}V_{\mathrm{bus}}, \frac{C V_{\mathrm{bus}}}{\Delta t})$ after Step 1 and cancels $(4LC - \Delta t^2) = 0$ and $(\Delta t + R C)$ on Step 2 to settle flat at $(v_2, i_2) = (V_{\mathrm{bus}}, 0)$ with $50\%$ lower $I^2 R$ dissipation.
- **Panel (c) — Verified Tolerance & Non-Overshoot Curves (`Theorems 49.10–49.12`)**: Because $v_2 - V_{\mathrm{bus}} = -V_{\mathrm{bus}}(4LC - \Delta t^2)^2 / D^2$ is the negation of a square over a square, $v_2 \le V_{\mathrm{bus}}$ holds across **100% of component tolerances**, and a $\pm 20\%$ $LC$ mismatch leaves under $0.85\%$ residual ringing energy.

## 4. Physical Structures & State-Space Definitions (`12` Declarations)

### 4.1 `m49_IsRLCMidpointStep` (Lines `38155–38157`)

```lean
structure m49_IsRLCMidpointStep (R L C dt V_drive v0 i0 v1 i1 : F) : Prop where
  cap_law : C * (v1 - v0) = dt * ((i0 + i1) / 2)
  ind_law : L * (i1 - i0) = dt * (V_drive - (v0 + v1) / 2 - R * ((i0 + i1) / 2))
```

- **Physical Meaning**: Relational implicit-midpoint transition predicate `(v0, i0) -> (v1, i1)` encoding exact capacitor charge conservation $C(v_1 - v_0) = \Delta t\,\frac{i_0 + i_1}{2}$ and Faraday inductor flux balance $L(i_1 - i_0) = \Delta t\left(V_{\mathrm{drive}} - \frac{v_0 + v_1}{2} - R\frac{i_0 + i_1}{2}\right)$.

### 4.2 `m49_storedEnergy` (Lines `38161–38162`)

```lean
def m49_storedEnergy (L C v i : F) : F :=
  (C * sq v) / 2 + (L * sq i) / 2
```

- **Physical Meaning**: Total reactive electromagnetic energy $E_{\mathrm{stored}}(v, i) = \frac{1}{2}C v^2 + \frac{1}{2}L i^2$ stored in the DC-link capacitor bank and series inductance.

### 4.3 `m49_residualRingingEnergy` (Lines `38166–38167`)

```lean
def m49_residualRingingEnergy (L C V_bus v i : F) : F :=
  (C * sq (v - V_bus)) / 2 + (L * sq i) / 2
```

- **Physical Meaning**: Lyapunov ringing-error energy $E_{\mathrm{ring}}(v, i) = \frac{1}{2}C(v - V_{\mathrm{bus}})^2 + \frac{1}{2}L i^2$ relative to the target quiescent equilibrium $(V_{\mathrm{bus}}, 0)$.

### 4.4 `m49_stepJouleLoss` (Lines `38171–38172`)

```lean
def m49_stepJouleLoss (R dt i0 i1 : F) : F :=
  dt * (R * sq ((i0 + i1) / 2))
```

- **Physical Meaning**: Single-step implicit-midpoint Ohmic heat dissipation $E_J = \Delta t \, R \left(\frac{i_0 + i_1}{2}\right)^2$.

### 4.5 `m49_stepSourceWork` (Lines `38176–38177`)

```lean
def m49_stepSourceWork (V_drive dt i0 i1 : F) : F :=
  dt * (V_drive * ((i0 + i1) / 2))
```

- **Physical Meaning**: Electrical work $W_{\mathrm{src}} = \Delta t \, V_{\mathrm{drive}} \left(\frac{i_0 + i_1}{2}\right)$ delivered by the active precharge tap during one step $\Delta t$.

### 4.6 `m49_stepDenom` (Lines `38181–38182`)

```lean
def m49_stepDenom (R L C dt : F) : F :=
  4 * L * C + 2 * R * C * dt + sq dt
```

- **Physical Meaning**: Implicit-midpoint MNA determinant $D = 4 L C + 2 R C \Delta t + \Delta t^2$, strictly positive for all $R \ge 0, L > 0, C > 0, \Delta t > 0$.

### 4.7 `m49_nextV` (Lines `38185–38187`)

```lean
def m49_nextV (R L C dt V_drive v0 i0 : F) : F :=
  ((4 * L * C + 2 * R * C * dt - sq dt) * v0 + (4 * L * dt) * i0 + (2 * sq dt) * V_drive) /
    m49_stepDenom R L C dt
```

- **Physical Meaning**: Closed-form rational next-step capacitor voltage $v_1 = \frac{(4LC + 2RC\Delta t - \Delta t^2)v_0 + 4L\Delta t\,i_0 + 2\Delta t^2 V_{\mathrm{drive}}}{D}$.

### 4.8 `m49_nextI` (Lines `38190–38192`)

```lean
def m49_nextI (R L C dt V_drive v0 i0 : F) : F :=
  ((4 * C * dt) * (V_drive - v0) + (4 * L * C - 2 * R * C * dt - sq dt) * i0) /
    m49_stepDenom R L C dt
```

- **Physical Meaning**: Closed-form rational next-step inductor current $i_1 = \frac{4C\Delta t(V_{\mathrm{drive}} - v_0) + (4LC - 2RC\Delta t - \Delta t^2)i_0}{D}$.

### 4.9 `m49_deadbeatTapVoltage` (Lines `38199–38200`)

```lean
def m49_deadbeatTapVoltage (R C dt V_bus : F) : F :=
  (V_bus * (dt + R * C)) / (2 * dt)
```

- **Physical Meaning**: Capacitive-form resistive-corrected single-tap precharge voltage $V_{\mathrm{tap}} = \frac{V_{\mathrm{bus}}(\Delta t + R C)}{2\Delta t}$.

### 4.10 `m49_deadbeatTapVoltageInductive` (Lines `38204–38205`)

```lean
def m49_deadbeatTapVoltageInductive (R L dt V_bus : F) : F :=
  (V_bus * (4 * L + R * dt)) / (2 * (4 * L))
```

- **Physical Meaning**: Equivalent inductive-form precharge tap voltage $V_{\mathrm{tap},L} = \frac{V_{\mathrm{bus}}(4L + R\Delta t)}{8L}$ (identical to `m49_deadbeatTapVoltage` when $\Delta t^2 = 4LC$).

### 4.11 `m49_universalTwoTapV1` (Lines `38209–38210`)

```lean
def m49_universalTwoTapV1 (R L C dt V_bus : F) : F :=
  (V_bus * (4 * L * C + 2 * R * C * dt + sq dt)) / (4 * sq dt)
```

- **Physical Meaning**: Universal off-resonance Step-1 precharge tap voltage $V_1 = \frac{V_{\mathrm{bus}}(4LC + 2RC\Delta t + \Delta t^2)}{4\Delta t^2}$ driving $(0,0) \to (V_{\mathrm{bus}}/2, C V_{\mathrm{bus}}/\Delta t)$ for arbitrary $\Delta t > 0$.

### 4.12 `m49_universalTwoTapV2` (Lines `38214–38215`)

```lean
def m49_universalTwoTapV2 (R L C dt V_bus : F) : F :=
  (V_bus * (3 * sq dt + 2 * R * C * dt - 4 * L * C)) / (4 * sq dt)
```

- **Physical Meaning**: Universal off-resonance Step-2 precharge tap voltage $V_2 = \frac{V_{\mathrm{bus}}(3\Delta t^2 + 2RC\Delta t - 4LC)}{4\Delta t^2}$ driving $(V_{\mathrm{bus}}/2, C V_{\mathrm{bus}}/\Delta t) \to (V_{\mathrm{bus}}, 0)$ for arbitrary $\Delta t > 0$.

## 5. Complete Machine-Verified Theorem Catalog (`47` / `47` Theorems = 100% Coverage)

### 5.1 `m49_inv_ne_zero` (Constructive Algebraic / MNA Helper Theorem, Lines `38219–38223`)

**Exact Lean 4 Signature:**
```lean
theorem m49_inv_ne_zero {b : F} (hb : b ≠ 0) : inv b ≠ 0
```

**Formal Mathematical Statement:**
$$b \neq 0 \implies b^{-1} \neq 0$$

- **How It Is Proved**: Assumes by contradiction $b^{-1} = 0$, multiplies $b \cdot b^{-1} = 1$ using `mul_inv_cancel hb` against `mul_zero b`, and discharges $1 = 0$ via `zero_ne_one`.
- **Practical Hardware Implications**: Guarantees that reciprocal RLC admittance and step-denominator scaling factors remain strictly nonzero across rational MNA state-transition inversions.

### 5.2 `m49_div_ne_zero` (Constructive Algebraic / MNA Helper Theorem, Lines `38225–38227`)

**Exact Lean 4 Signature:**
```lean
theorem m49_div_ne_zero {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : a / b ≠ 0
```

**Formal Mathematical Statement:**
$$a \neq 0 \;\land\; b \neq 0 \implies \frac{a}{b} \neq 0$$

- **How It Is Proved**: Rewrites $a / b = a \cdot b^{-1}$ (`div_def`), invokes `m49_inv_ne_zero hb`, and applies the integral-domain non-vanishing product rule `mul_ne_zero`.
- **Practical Hardware Implications**: Certifies that non-degenerate precharge tap ratios and non-zero transient currents cannot collapse to zero under division by positive circuit time constants.

### 5.3 `m49_zero_div` (Constructive Algebraic / MNA Helper Theorem, Lines `38229–38230`)

**Exact Lean 4 Signature:**
```lean
theorem m49_zero_div (b : F) : (0 : F) / b = 0
```

**Formal Mathematical Statement:**
$$\forall b \in \mathbb{F},\quad \frac{0}{b} = 0$$

- **How It Is Proved**: Unfolds division via `div_def` ($0 / b = 0 \cdot b^{-1}$) and simplifies directly with `zero_mul`.
- **Practical Hardware Implications**: Ensures quiescent zero-residual numerators ($i_2 = 0$, $v_2 - V_{\mathrm{bus}} = 0$) evaluate identically to zero regardless of the RLC denominator $D$.

### 5.4 `m49_neg_div` (Constructive Algebraic / MNA Helper Theorem, Lines `38232–38233`)

**Exact Lean 4 Signature:**
```lean
theorem m49_neg_div (a b : F) : (-a) / b = -(a / b)
```

**Formal Mathematical Statement:**
$$\forall a, b \in \mathbb{F},\quad \frac{-a}{b} = -\left(\frac{a}{b}\right)$$

- **How It Is Proved**: Unfolds `div_def` on both sides and applies `neg_mul_left` to pull unary negation across multiplication by $b^{-1}$.
- **Practical Hardware Implications**: Used to prove that under arbitrary $LC$ tank tolerance mismatch, the voltage error $v_2 - V_{\mathrm{bus}} = -V_{\mathrm{bus}}(4LC - \Delta t^2)^2 / D^2$ is strictly non-positive (zero overshoot).

### 5.5 `m49_add_div` (Constructive Algebraic / MNA Helper Theorem, Lines `38235–38236`)

**Exact Lean 4 Signature:**
```lean
theorem m49_add_div (a b c : F) : (a + b) / c = a / c + b / c
```

**Formal Mathematical Statement:**
$$\forall a, b, c \in \mathbb{F},\quad \frac{a + b}{c} = \frac{a}{c} + \frac{b}{c}$$

- **How It Is Proved**: Rewrites division into right-multiplication by $c^{-1}$ using `div_def` and distributes via ` right_distrib`.
- **Practical Hardware Implications**: Splits composite precharge tap voltages $V_{\mathrm{bus}}(\Delta t + RC)/(2\Delta t)$ and total two-step energy expressions into capacitive and resistive components.

### 5.6 `m49_sub_div` (Constructive Algebraic / MNA Helper Theorem, Lines `38238–38239`)

**Exact Lean 4 Signature:**
```lean
theorem m49_sub_div (a b c : F) : (a - b) / c = a / c - b / c
```

**Formal Mathematical Statement:**
$$\forall a, b, c \in \mathbb{F},\quad \frac{a - b}{c} = \frac{a}{c} - \frac{b}{c}$$

- **How It Is Proved**: Unfolds subtraction and division (`sub_def`, `div_def`) and distributes $c^{-1}$ across $a + (-b)$ using `sub_mul_right`.
- **Practical Hardware Implications**: Computes exact closed-form voltage differences $V_1 - V_2$ between the universal two-tap precharge rails and exact settling residuals $v_2 - V_{\mathrm{bus}}$.

### 5.7 `m49_add_sub_add_right` (Constructive Algebraic / MNA Helper Theorem, Lines `38241–38242`)

**Exact Lean 4 Signature:**
```lean
theorem m49_add_sub_add_right (a b c : F) : (a + c) - (b + c) = a - b
```

**Formal Mathematical Statement:**
$$\forall a, b, c \in \mathbb{F},\quad (a + c) - (b + c) = a - b$$

- **How It Is Proved**: Expands $(a + c) + (-(b + c))$ via `neg_add`, regroups associative terms, and cancels $c + (-c) = 0$ via `add_neg_cancel`.
- **Practical Hardware Implications**: Cancels common resistive damping terms $2 R C \Delta t$ when subtracting universal two-step tap voltages $V_1$ and $V_2$.

### 5.8 `m49_sq_zero` (Constructive Algebraic / MNA Helper Theorem, Lines `38244–38244`)

**Exact Lean 4 Signature:**
```lean
theorem m49_sq_zero : sq (0 : F) = 0
```

**Formal Mathematical Statement:**
$$0^2 = 0$$

- **How It Is Proved**: Immediate one-term evaluation `mul_zero 0` on `sq 0 = 0 * 0`.
- **Practical Hardware Implications**: Establishes that zero terminal inductor current $i_2 = 0$ implies zero residual magnetic energy $\frac{1}{2} L i_2^2 = 0$, preventing contactor closure arcs.

### 5.9 `m49_div_mul_div` (Constructive Algebraic / MNA Helper Theorem, Lines `38246–38253`)

**Exact Lean 4 Signature:**
```lean
theorem m49_div_mul_div {a b c d : F} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d)
```

**Formal Mathematical Statement:**
$$b \neq 0 \;\land\; d \neq 0 \implies \left(\frac{a}{b}\right)\left(\frac{c}{d}\right) = \frac{a c}{b d}$$

- **How It Is Proved**: Expands divisions to $a b^{-1} c d^{-1}$, commutes factors via `mul_assoc` and `mul_comm`, and rewrites $b^{-1} d^{-1} = (bd)^{-1}$ via `inv_mul_distrib`.
- **Practical Hardware Implications**: Combines cascaded Step-1 and Step-2 rational MNA transfer ratios over $D$ into unified two-step state denominators $D^2$.

### 5.10 `m49_sq_div` (Constructive Algebraic / MNA Helper Theorem, Lines `38255–38257`)

**Exact Lean 4 Signature:**
```lean
theorem m49_sq_div {a b : F} (hb : b ≠ 0) : sq (a / b) = sq a / sq b
```

**Formal Mathematical Statement:**
$$b \neq 0 \implies \left(\frac{a}{b}\right)^2 = \frac{a^2}{b^2}$$

- **How It Is Proved**: Specializes `m49_div_mul_div hb hb` to identical numerators and denominators $(a/b)(a/b) = a^2 / b^2$.
- **Practical Hardware Implications**: Evaluates quadratic stored energies $\frac{1}{2} C v^2$ and $\frac{1}{2} L i^2$ directly on rational midpoint states without floating-point square roots.

### 5.11 `m49_mul_div_assoc` (Constructive Algebraic / MNA Helper Theorem, Lines `38259–38260`)

**Exact Lean 4 Signature:**
```lean
theorem m49_mul_div_assoc (a b c : F) : a * (b / c) = (a * b) / c
```

**Formal Mathematical Statement:**
$$\forall a, b, c \in \mathbb{F},\quad a \cdot \left(\frac{b}{c}\right) = \frac{a b}{c}$$

- **How It Is Proved**: Unfolds `div_def` and reassociates $a \cdot (b \cdot c^{-1}) = (a \cdot b) \cdot c^{-1}$ via `mul_assoc`.
- **Practical Hardware Implications**: Pulls scalar bus voltages $V_{\mathrm{bus}}$, capacitances $C$, and inductances $L$ cleanly into rational MNA numerators.

### 5.12 `m49_div_div` (Constructive Algebraic / MNA Helper Theorem, Lines `38262–38271`)

**Exact Lean 4 Signature:**
```lean
theorem m49_div_div {a b c : F} (hb : b ≠ 0) (hc : c ≠ 0) :
    (a / b) / c = a / (b * c)
```

**Formal Mathematical Statement:**
$$b \neq 0 \;\land\; c \neq 0 \implies \frac{a / b}{c} = \frac{a}{b c}$$

- **How It Is Proved**: Rewrites $(a b^{-1}) c^{-1} = a (b^{-1} c^{-1})$ by `mul_assoc` and collapses $b^{-1} c^{-1} = (bc)^{-1}$ via `inv_mul_distrib`.
- **Practical Hardware Implications**: Simplifies midpoint averages $(i_0 + i_1)/2$ and half-energy factors $(\cdot)/2$ when applied to rational currents $C V_{\mathrm{bus}} / \Delta t$.

### 5.13 `m49_mul_div_mul_left` (Constructive Algebraic / MNA Helper Theorem, Lines `38273–38275`)

**Exact Lean 4 Signature:**
```lean
theorem m49_mul_div_mul_left {a b c : F} (hc : c ≠ 0) (hb : b ≠ 0) :
    (c * a) / (c * b) = a / b
```

**Formal Mathematical Statement:**
$$c \neq 0 \;\land\; b \neq 0 \implies \frac{c a}{c b} = \frac{a}{b}$$

- **How It Is Proved**: Factors $(c a)/(c b) = (c/c) \cdot (a/b)$ via `m49_div_mul_div`, reduces $c/c = 1$ (`div_self hc`), and applies `one_mul`.
- **Practical Hardware Implications**: Cancels the resonant common factor $4\Delta t$ from $D = 8\Delta t(\Delta t + RC)$ at $\Delta t^2 = 4LC$, collapsing the 2-step state transition to first-order rational form.

### 5.14 `m49_mul_div_mul_right` (Constructive Algebraic / MNA Helper Theorem, Lines `38277–38280`)

**Exact Lean 4 Signature:**
```lean
theorem m49_mul_div_mul_right {a b c : F} (hb : b ≠ 0) (hc : c ≠ 0) :
    (a * c) / (b * c) = a / b
```

**Formal Mathematical Statement:**
$$b \neq 0 \;\land\; c \neq 0 \implies \frac{a c}{b c} = \frac{a}{b}$$

- **How It Is Proved**: Commutes $ac = ca$ and $bc = cb$ using `mul_comm` and delegates to `m49_mul_div_mul_left`.
- **Practical Hardware Implications**: Cancels right-hand damping factors $(\Delta t + RC)$ when substituting the resistive-corrected tap $V_{\mathrm{tap}}$ into the two-step resonant transfer law.

### 5.15 `m49_div_nonneg` (Constructive Algebraic / MNA Helper Theorem, Lines `38282–38285`)

**Exact Lean 4 Signature:**
```lean
theorem m49_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) :
    (0 : F) ≤ a / b
```

**Formal Mathematical Statement:**
$$0 \le a \;\land\; 0 < b \implies 0 \le \frac{a}{b}$$

- **How It Is Proved**: Obtains $0 < b^{-1}$ (`inv_pos hb`), weakens to $0 \le b^{-1}$, and applies `mul_nonneg` to $a \cdot b^{-1}$.
- **Practical Hardware Implications**: Certifies non-negativity of squared tolerance overshoot deficits and step Joule dissipations.

### 5.16 `m49_mul_le_mul_of_nonneg_left` (Constructive Algebraic / MNA Helper Theorem, Lines `38287–38291`)

**Exact Lean 4 Signature:**
```lean
theorem m49_mul_le_mul_of_nonneg_left {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) :
    c * a ≤ c * b
```

**Formal Mathematical Statement:**
$$a \le b \;\land\; 0 \le c \implies c a \le c b$$

- **How It Is Proved**: Translates $a \le b$ to $0 \le b - a$, multiplies by $c \ge 0$ (`mul_nonneg`), expands $c(b - a) = cb - ca$, and converts back to $ca \le cb$.
- **Practical Hardware Implications**: Propagates upper bounds on residual tank mismatch energy when scaled by stored capacitive energy $\frac{1}{2} C V_{\mathrm{bus}}^2 \ge 0$.

### 5.17 `m49_div_le_div_of_nonneg_right` (Constructive Algebraic / MNA Helper Theorem, Lines `38293–38296`)

**Exact Lean 4 Signature:**
```lean
theorem m49_div_le_div_of_nonneg_right {a b c : F} (hab : a ≤ b) (hc : (0 : F) < c) :
    a / c ≤ b / c
```

**Formal Mathematical Statement:**
$$a \le b \;\land\; 0 < c \implies \frac{a}{c} \le \frac{b}{c}$$

- **How It Is Proved**: Rewrites division by $c$ as multiplication by $c^{-1} > 0$ (`inv_pos hc`) and applies `m49_mul_le_mul_of_nonneg_left` after commuting.
- **Practical Hardware Implications**: Preserves residual ringing energy inequalities across division by positive fourth-power denominators $D^4 > 0$.

### 5.18 `m49_diff_of_squares` (Constructive Algebraic / MNA Helper Theorem, Lines `38298–38304`)

**Exact Lean 4 Signature:**
```lean
theorem m49_diff_of_squares (a b : F) : (a + b) * (a - b) = sq a - sq b
```

**Formal Mathematical Statement:**
$$\forall a, b \in \mathbb{F},\quad (a + b)(a - b) = a^2 - b^2$$

- **How It Is Proved**: Expands $(a + b)(a - b)$ via `left_distrib` and `right_distrib`, commutes $ba = ab$, and cancels $-ab + ab = 0$.
- **Practical Hardware Implications**: Core polynomial identity proving that under arbitrary $LC$ mismatch, the two-step numerator minus $D^2$ simplifies identically to $-(4LC - \Delta t^2)^2$.

### 5.19 `m49_sq_neg` (Constructive Algebraic / MNA Helper Theorem, Lines `38306–38308`)

**Exact Lean 4 Signature:**
```lean
theorem m49_sq_neg (a : F) : sq (-a) = sq a
```

**Formal Mathematical Statement:**
$$\forall a \in \mathbb{F},\quad (-a)^2 = a^2$$

- **How It Is Proved**: Applies `neg_mul_neg a a` directly to `sq (-a) = (-a) * (-a)`.
- **Practical Hardware Implications**: Ensures residual ringing energy $\frac{1}{2} C (v_2 - V_{\mathrm{bus}})^2$ is symmetric with respect to positive or negative voltage errors.

### 5.20 `m49_sq_mul` (Constructive Algebraic / MNA Helper Theorem, Lines `38310–38312`)

**Exact Lean 4 Signature:**
```lean
theorem m49_sq_mul (a b : F) : sq (a * b) = sq a * sq b
```

**Formal Mathematical Statement:**
$$\forall a, b \in \mathbb{F},\quad (a b)^2 = a^2 b^2$$

- **How It Is Proved**: Reassociates and commutes $(ab)(ab) = (aa)(bb)$ via `mul_assoc` and `mul_comm`.
- **Practical Hardware Implications**: Factors $(C V_{\mathrm{bus}})^2 = C^2 V_{\mathrm{bus}}^2$ and $(C(R - R_{\mathrm{nom}}))^2$ in closed-form Joule loss and resistance-mismatch certificates.

### 5.21 `m49_sq_add` (Constructive Algebraic / MNA Helper Theorem, Lines `38314–38325`)

**Exact Lean 4 Signature:**
```lean
theorem m49_sq_add (a b : F) : sq (a + b) = sq a + 2 * (a * b) + sq b
```

**Formal Mathematical Statement:**
$$\forall a, b \in \mathbb{F},\quad (a + b)^2 = a^2 + 2(a b) + b^2$$

- **How It Is Proved**: Expands $(a + b)(a + b)$ using `left_distrib`/`right_distrib` and folds $ab + ab = 2(ab)$ via `(1 + 1) \cdot (ab)`.
- **Practical Hardware Implications**: Expands $D^2 = (4LC + 2RC\Delta t + \Delta t^2)^2$ in two-step state-space and tolerance-bound proofs.

### 5.22 `m49_sq_sub` (Constructive Algebraic / MNA Helper Theorem, Lines `38327–38328`)

**Exact Lean 4 Signature:**
```lean
theorem m49_sq_sub (a b : F) : sq (a - b) = sq a - 2 * (a * b) + sq b
```

**Formal Mathematical Statement:**
$$\forall a, b \in \mathbb{F},\quad (a - b)^2 = a^2 - 2(a b) + b^2$$

- **How It Is Proved**: Rewrites $a - b = a + (-b)$, applies `m49_sq_add`, and simplifies $2(a(-b)) = -2(ab)$ and $(-b)^2 = b^2$ (`m49_sq_neg`).
- **Practical Hardware Implications**: Pairs with `m49_sq_add` to prove the Cauchy two-step current-variance decomposition minimizing precharge Joule heating.

### 5.23 `m49_two_mul` (Constructive Algebraic / MNA Helper Theorem, Lines `38330–38332`)

**Exact Lean 4 Signature:**
```lean
theorem m49_two_mul (a : F) : (2 : F) * a = a + a
```

**Formal Mathematical Statement:**
$$\forall a \in \mathbb{F},\quad 2 a = a + a$$

- **How It Is Proved**: Unfolds `(2 : F) = 1 + 1`, distributes `(1 + 1) * a = 1 * a + 1 * a`, and reduces via `one_mul`.
- **Practical Hardware Implications**: Eliminates factors of $2$ in midpoint averages $(v_0 + v_1)/2$ and two-step tap denominators $2\Delta t$ without automated ring solvers.

### 5.24 `m49_four_eq_two_mul_two` (Constructive Algebraic / MNA Helper Theorem, Lines `38334–38335`)

**Exact Lean 4 Signature:**
```lean
theorem m49_four_eq_two_mul_two : (4 : F) = 2 * 2
```

**Formal Mathematical Statement:**
$$4 = 2 \cdot 2$$

- **How It Is Proved**: Unfolds `4 = (1 + 1) + (1 + 1)` and matches `2 * 2 = 2 + 2` via `m49_two_mul 2`.
- **Practical Hardware Implications**: Relates the half-period deadbeat resonance condition $\Delta t^2 = 4LC = (2\sqrt{LC})^2$ to midpoint step denominators.

### 5.25 `m49_three_add_one` (Constructive Algebraic / MNA Helper Theorem, Lines `38337–38339`)

**Exact Lean 4 Signature:**
```lean
theorem m49_three_add_one : (3 : F) + 1 = 4
```

**Formal Mathematical Statement:**
$$3 + 1 = 4$$

- **How It Is Proved**: Reassociates `((1 + 1) + 1) + 1 = (1 + 1) + (1 + 1)` via `add_assoc`.
- **Practical Hardware Implications**: Combines the universal Step-1 tap numerator coefficient $1 \cdot \Delta t^2$ and Step-2 coefficient $3 \cdot \Delta t^2$ into $4 \Delta t^2$.

### 5.26 `m49_sq_eq_zero_iff` (Constructive Algebraic / MNA Helper Theorem, Lines `38341–38359`)

**Exact Lean 4 Signature:**
```lean
theorem m49_sq_eq_zero_iff {x : F} : sq x = 0 ↔ x = 0
```

**Formal Mathematical Statement:**
$$x^2 = 0 \iff x = 0$$

- **How It Is Proved**: Forward direction uses contradiction: if $x \neq 0$, multiplying $x \cdot x = 0$ by $x^{-1}$ yields $x = 0$; reverse direction uses `m49_sq_zero`.
- **Practical Hardware Implications**: Proves that zero quadratic variance or zero ringing energy implies exact point-wise equality ($V_1 = V_2 \iff \Delta t^2 = 4LC$).

### 5.27 `m49_stepDenom_pos` (Constructive Algebraic / MNA Helper Theorem, Lines `38362–38371`)

**Exact Lean 4 Signature:**
```lean
theorem m49_stepDenom_pos {R L C dt : F}
    (hR : (0 : F) ≤ R) (hL : (0 : F) < L) (hC : (0 : F) < C) (hdt : (0 : F) < dt) :
    (0 : F) < m49_stepDenom R L C dt
```

**Formal Mathematical Statement:**
$$0 \le R \;\land\; 0 < L \;\land\; 0 < C \;\land\; 0 < \Delta t \implies 0 < 4 L C + 2 R C \Delta t + \Delta t^2$$

- **How It Is Proved**: Shows $4LC > 0$ (`four_pos`, `mul_pos`), $2RC\Delta t \ge 0$ (`mul_nonneg`), and $\Delta t^2 > 0$ (`sq_pos_of_ne_zero`), then sums via `add_pos_of_pos_of_nonneg` and `add_pos`.
- **Practical Hardware Implications**: Certifies unconditional nonsingularity ($D > 0$) of the implicit-midpoint RLC solver for every physical rail ($R \ge 0, L > 0, C > 0$) and every time step $\Delta t > 0$.

### 5.28 `m49_rlc_step_energy_identity` (Constructive Algebraic / MNA Helper Theorem, Lines `38374–38416`)

**Exact Lean 4 Signature:**
```lean
theorem m49_rlc_step_energy_identity {R L C dt V_drive v0 i0 v1 i1 : F}
    (h_step : m49_IsRLCMidpointStep R L C dt V_drive v0 i0 v1 i1) :
    (m49_storedEnergy L C v1 i1 - m49_storedEnergy L C v0 i0) +
      m49_stepJouleLoss R dt i0 i1 = m49_stepSourceWork V_drive dt i0 i1
```

**Formal Mathematical Statement:**
$$\left(\frac{1}{2}C v_1^2 + \frac{1}{2}L i_1^2\right) - \left(\frac{1}{2}C v_0^2 + \frac{1}{2}L i_0^2\right) + \Delta t \, R \left(\frac{i_0 + i_1}{2}\right)^2 = \Delta t \, V_{\mathrm{drive}} \left(\frac{i_0 + i_1}{2}\right)$$

- **How It Is Proved**: Applies `midpoint_quadratic_diff` separately to $\frac{1}{2}C(v_1^2 - v_0^2)$ and $\frac{1}{2}L(i_1^2 - i_0^2)$, substitutes `h_step.cap_law` and `h_step.ind_law`, and cancels the internal cross-power $\Delta t \bar{v} \bar{i}$ identically.
- **Practical Hardware Implications**: Proves exact discrete First-Law energy conservation on every precharge time step with zero numerical damping or artificial energy drift.

### 5.29 `m49_rlc_step_scaled_equations` (Constructive Algebraic / MNA Helper Theorem, Lines `38420–38654`)

**Exact Lean 4 Signature:**
```lean
theorem m49_rlc_step_scaled_equations {R L C dt V_drive v0 i0 v1 i1 : F}
    (h_step : m49_IsRLCMidpointStep R L C dt V_drive v0 i0 v1 i1) :
    m49_stepDenom R L C dt * v1 =
      (4 * L * C + 2 * R * C * dt - sq dt) * v0 + (4 * L * dt) * i0 + (2 * sq dt) * V_drive ∧
    m49_stepDenom R L C dt * i1 =
      (4 * C * dt) * (V_drive - v0) + (4 * L * C - 2 * R * C * dt - sq dt) * i0
```

**Formal Mathematical Statement:**
$$\begin{aligned} D \, v_1 &= (4LC + 2RC\Delta t - \Delta t^2) v_0 + 4L\Delta t \, i_0 + 2\Delta t^2 V_{\mathrm{drive}}, \\ D \, i_1 &= 4C\Delta t (V_{\mathrm{drive}} - v_0) + (4LC - 2RC\Delta t - \Delta t^2) i_0 \end{aligned}$$

- **How It Is Proved**: Clears the midpoint factors of $2$ from `cap_law` and `ind_law` to form a $2 \times 2$ linear system in $(v_1, i_1)$ and performs explicit Cramer elimination in a 229-line division-free `calc` chain.
- **Practical Hardware Implications**: Gives the exact closed-form discrete-time state-transition matrix of any series $R$-$L$-$C$ power distribution network or contactor precharge rail.

### 5.30 `m49_rlc_step_unique` (Constructive Algebraic / MNA Helper Theorem, Lines `38658–38665`)

**Exact Lean 4 Signature:**
```lean
theorem m49_rlc_step_unique {R L C dt V_drive v0 i0 v1 i1 : F}
    (hD : m49_stepDenom R L C dt ≠ 0)
    (h_step : m49_IsRLCMidpointStep R L C dt V_drive v0 i0 v1 i1) :
    v1 = m49_nextV R L C dt V_drive v0 i0 ∧
    i1 = m49_nextI R L C dt V_drive v0 i0
```

**Formal Mathematical Statement:**
$$D \neq 0 \;\land\; \mathrm{IsRLCMidpointStep}(v_0, i_0 \to v_1, i_1) \implies v_1 = \mathrm{nextV}(v_0, i_0) \;\land\; i_1 = \mathrm{nextI}(v_0, i_0)$$

- **How It Is Proved**: Extracts the scaled linear equations from `m49_rlc_step_scaled_equations` and divides both sides by $D \neq 0$ via `(eq_div_iff hD).mpr`.
- **Practical Hardware Implications**: Guarantees that the physical RLC rail response to any switched precharge tap sequence is uniquely determined with no bifurcation or ambiguity.

### 5.31 `m49_rlc_step_exists` (Constructive Algebraic / MNA Helper Theorem, Lines `38669–38952`)

**Exact Lean 4 Signature:**
```lean
theorem m49_rlc_step_exists {R L C dt V_drive v0 i0 : F}
    (hD : m49_stepDenom R L C dt ≠ 0) :
    m49_IsRLCMidpointStep R L C dt V_drive v0 i0
      (m49_nextV R L C dt V_drive v0 i0)
      (m49_nextI R L C dt V_drive v0 i0)
```

**Formal Mathematical Statement:**
$$D \neq 0 \implies \mathrm{IsRLCMidpointStep}\!\left(R, L, C, \Delta t, V_{\mathrm{drive}}, v_0, i_0, \mathrm{nextV}, \mathrm{nextI}\right)$$

- **How It Is Proved**: Substitutes `m49_nextV` and `m49_nextI` back into both midpoint capacitor and Faraday inductor balance laws, verifying both identities over common denominator $2D$ in a 279-line constructive `calc` proof.
- **Practical Hardware Implications**: Proves constructive existence of the implicit-midpoint physical trajectory for arbitrary initial states and arbitrary drive voltages.

### 5.32 `m49_rlc_step_iff` (Constructive Algebraic / MNA Helper Theorem, Lines `38956–38965`)

**Exact Lean 4 Signature:**
```lean
theorem m49_rlc_step_iff {R L C dt V_drive v0 i0 v1 i1 : F}
    (hD : m49_stepDenom R L C dt ≠ 0) :
    m49_IsRLCMidpointStep R L C dt V_drive v0 i0 v1 i1 ↔
      (v1 = m49_nextV R L C dt V_drive v0 i0 ∧
       i1 = m49_nextI R L C dt V_drive v0 i0)
```

**Formal Mathematical Statement:**
$$D \neq 0 \implies \Big(\mathrm{IsRLCMidpointStep}(v_0, i_0 \to v_1, i_1) \iff (v_1 = \mathrm{nextV} \;\land\; i_1 = \mathrm{nextI})\Big)$$

- **How It Is Proved**: Combines uniqueness (`m49_rlc_step_unique`) in the forward direction with existence (`m49_rlc_step_exists`) after `rintro ⟨rfl, rfl⟩` in the reverse direction.
- **Practical Hardware Implications**: Establishes complete bijective equivalence between the implicit relational physics equations and the executable explicit rational state update.

### 5.33 `m49_two_steps_const_drive_from_zero` (Constructive Algebraic / MNA Helper Theorem, Lines `38972–39107`)

**Exact Lean 4 Signature:**
```lean
theorem m49_two_steps_const_drive_from_zero {R L C dt V_drv v1 i1 v2 i2 : F}
    (hD : m49_stepDenom R L C dt ≠ 0)
    (h1 : m49_IsRLCMidpointStep R L C dt V_drv 0 0 v1 i1)
    (h2 : m49_IsRLCMidpointStep R L C dt V_drv v1 i1 v2 i2) :
    v1 = (2 * sq dt * V_drv) / m49_stepDenom R L C dt ∧
    i1 = (4 * C * dt * V_drv) / m49_stepDenom R L C dt ∧
    v2 = (4 * sq dt * (2 * (4 * L * C) + 2 * R * C * dt) * V_drv) /
          sq (m49_stepDenom R L C dt) ∧
    i2 = (2 * (4 * C * dt) * (4 * L * C - sq dt) * V_drv) /
          sq (m49_stepDenom R L C dt)
```

**Formal Mathematical Statement:**
$$(v_0, i_0) = (0, 0) \xrightarrow{V_{\mathrm{drv}}} (v_1, i_1) \xrightarrow{V_{\mathrm{drv}}} (v_2, i_2) \implies \begin{cases} v_2 = \dfrac{4\Delta t^2 (8LC + 2RC\Delta t) V_{\mathrm{drv}}}{D^2}, \\[6pt] i_2 = \dfrac{8C\Delta t (4LC - \Delta t^2) V_{\mathrm{drv}}}{D^2} \end{cases}$$

- **How It Is Proved**: Evaluates Step 1 from $(0,0)$ via `m49_rlc_step_unique`, feeds $(v_1, i_1)$ into Step 2's `m49_rlc_step_scaled_equations`, and factors the resulting polynomials over $D^2$ in 126 lines.
- **Practical Hardware Implications**: Reveals the core physical miracle of two-step constant-tap precharging: the terminal inductor current $i_2$ contains the exact algebraic factor $(4LC - \Delta t^2)$ regardless of series resistance $R$!

### 5.34 `m49_resonant_two_steps_const_drive` (Constructive Algebraic / MNA Helper Theorem, Lines `39113–39207`)

**Exact Lean 4 Signature:**
```lean
theorem m49_resonant_two_steps_const_drive {R L C dt V_drv v1 i1 v2 i2 : F}
    (hR : (0 : F) ≤ R) (hL : (0 : F) < L) (hC : (0 : F) < C) (hdt : (0 : F) < dt)
    (h_res : sq dt = 4 * L * C)
    (h1 : m49_IsRLCMidpointStep R L C dt V_drv 0 0 v1 i1)
    (h2 : m49_IsRLCMidpointStep R L C dt V_drv v1 i1 v2 i2) :
    v1 = (V_drv * dt) / (dt + R * C) ∧
    i1 = (2 * C * V_drv) / (dt + R * C) ∧
    v2 = (2 * V_drv * dt) / (dt + R * C) ∧
    i2 = 0
```

**Formal Mathematical Statement:**
$$\Delta t^2 = 4LC \implies v_1 = \frac{V_{\mathrm{drv}}\,\Delta t}{\Delta t + RC},\quad i_1 = \frac{2 C V_{\mathrm{drv}}}{\Delta t + RC},\quad v_2 = \frac{2 V_{\mathrm{drv}}\,\Delta t}{\Delta t + RC},\quad i_2 = 0$$

- **How It Is Proved**: Substitutes `h_res : sq dt = 4 * L * C` into `m49_two_steps_const_drive_from_zero`, collapsing $D = 2\Delta t(\Delta t + RC)$ and $4LC - \Delta t^2 = 0$, then cancels $2\Delta t$ via `m49_mul_div_mul_left`.
- **Practical Hardware Implications**: Shows that at the half-period step $\Delta t = 2\sqrt{LC}$, ANY constant drive voltage automatically lands at zero inductor current ($i_2 = 0$) while reaching $v_2 = V_{\mathrm{drv}} \cdot \frac{2\Delta t}{\Delta t + RC}$.

### 5.35 `m49_two_step_cauchy_variance` (Constructive Algebraic / MNA Helper Theorem, Lines `39212–39227`)

**Exact Lean 4 Signature:**
```lean
theorem m49_two_step_cauchy_variance (a b : F) :
    sq a + sq b = sq (a + b) / 2 + sq (a - b) / 2
```

**Formal Mathematical Statement:**
$$\forall a, b \in \mathbb{F},\quad a^2 + b^2 = \frac{(a + b)^2}{2} + \frac{(a - b)^2}{2}$$

- **How It Is Proved**: Expands $(a+b)^2$ (`m49_sq_add`) and $(a-b)^2$ (`m49_sq_sub`), sums them so $+2ab$ and $-2ab$ cancel, yielding $2(a^2 + b^2)$, and divides by $2$.
- **Practical Hardware Implications**: Algebraic variance decomposition proving that splitting a fixed capacitor charge $\Delta Q = C V_{\mathrm{bus}}$ equally across two steps ($\bar{i}_1 = \bar{i}_2$) strictly minimizes total $I^2 R$ Joule heating.

### 5.36 `invented_deadbeat_rlc_midpoint_well_posed_and_energy_conserving` (Flagship Hardware Invention Theorem, Lines `39236–39247`)

**Exact Lean 4 Signature:**
```lean
theorem invented_deadbeat_rlc_midpoint_well_posed_and_energy_conserving
    {R L C dt V_drive v0 i0 v1 i1 : F}
    (hR : (0 : F) ≤ R) (hL : (0 : F) < L) (hC : (0 : F) < C) (hdt : (0 : F) < dt) :
    (0 : F) < m49_stepDenom R L C dt ∧
    (m49_IsRLCMidpointStep R L C dt V_drive v0 i0 v1 i1 ↔
      (v1 = m49_nextV R L C dt V_drive v0 i0 ∧
       i1 = m49_nextI R L C dt V_drive v0 i0)) ∧
    (m49_IsRLCMidpointStep R L C dt V_drive v0 i0 v1 i1 →
      (m49_storedEnergy L C v1 i1 - m49_storedEnergy L C v0 i0) +
        m49_stepJouleLoss R dt i0 i1 = m49_stepSourceWork V_drive dt i0 i1)
```

**Formal Mathematical Statement:**
$$0 < D \;\land\; \Big(\mathrm{IsRLCMidpointStep} \iff (v_1, i_1) = (\mathrm{nextV}, \mathrm{nextI})\Big) \;\land\; \big(\Delta E_{\mathrm{stored}} + E_{J,\mathrm{step}} = W_{\mathrm{src}}\big)$$

- **How It Is Proved**: Packages `m49_stepDenom_pos`, `m49_rlc_step_iff` (using `ne_of_gt hD_pos`), and `m49_rlc_step_energy_identity` into Flagship Theorem 49.1.
- **Practical Hardware Implications**: Certifies that the discrete midpoint RLC precharge model is unconditionally well-posed, causal, and exact-energy-conserving at arbitrarily large switching intervals $\Delta t$.

### 5.37 `invented_deadbeat_hotplug_single_step_overshoot_and_residual_current` (Flagship Hardware Invention Theorem, Lines `39260–39327`)

**Exact Lean 4 Signature:**
```lean
theorem invented_deadbeat_hotplug_single_step_overshoot_and_residual_current
    {R L C dt V_bus v1 i1 v2 i2 : F}
    (hR : (0 : F) ≤ R) (hL : (0 : F) < L) (hC : (0 : F) < C) (hdt : (0 : F) < dt)
    (hV : (0 : F) < V_bus) (h_res : sq dt = 4 * L * C)
    (h1 : m49_IsRLCMidpointStep R L C dt V_bus 0 0 v1 i1)
    (h2 : m49_IsRLCMidpointStep R L C dt V_bus v1 i1 v2 i2) :
    v1 = (V_bus * dt) / (dt + R * C) ∧
    i1 = (2 * C * V_bus) / (dt + R * C) ∧
    (0 : F) < i1 ∧
    (0 : F) < (L * sq i1) / 2 ∧
    v2 - V_bus = (V_bus * (dt - R * C)) / (dt + R * C) ∧
    (R * C < dt → (0 : F) < v2 - V_bus) ∧
    (R = 0 → v1 = V_bus ∧ (L * sq i1) / 2 = (C * sq V_bus) / 2 ∧ v2 - V_bus = V_bus)
```

**Formal Mathematical Statement:**
$$\Delta t^2 = 4LC,\; V_{\mathrm{drv}} = V_{\mathrm{bus}} \implies i_1 = \frac{2 C V_{\mathrm{bus}}}{\Delta t + RC} > 0,\quad v_2 - V_{\mathrm{bus}} = V_{\mathrm{bus}}\frac{\Delta t - RC}{\Delta t + RC}\;\big(> 0 \text{ for } RC < \Delta t,\; = V_{\mathrm{bus}} \text{ at } R=0\big)$$

- **How It Is Proved**: Specializes `m49_resonant_two_steps_const_drive` to $V_{\mathrm{drv}} = V_{\mathrm{bus}}$, proves $i_1 > 0$ and $\frac{1}{2}L i_1^2 > 0$, computes $v_2 - V_{\mathrm{bus}}$ over common denominator $\Delta t + RC$, and evaluates the lossless limit $R = 0$ ($v_2 = 2V_{\mathrm{bus}}$).
- **Practical Hardware Implications**: Quantifies why direct hot-plugging destroys chip PDN gate oxides and EV contactors: an underdamped bus swings up to $2 V_{\mathrm{bus}}$ ($100\%$ voltage overshoot) and traps kinetic inductor energy $\frac{1}{2}L i_1^2 = \frac{1}{2}C V_{\mathrm{bus}}^2$.

### 5.38 `invented_deadbeat_naive_half_bus_resistive_shortfall` (Flagship Hardware Invention Theorem, Lines `39335–39361`)

**Exact Lean 4 Signature:**
```lean
theorem invented_deadbeat_naive_half_bus_resistive_shortfall
    {R L C dt V_bus v1 i1 v2 i2 : F}
    (hR_pos : (0 : F) < R) (hL : (0 : F) < L) (hC : (0 : F) < C) (hdt : (0 : F) < dt)
    (hV : (0 : F) < V_bus) (h_res : sq dt = 4 * L * C)
    (h1 : m49_IsRLCMidpointStep R L C dt (V_bus / 2) 0 0 v1 i1)
    (h2 : m49_IsRLCMidpointStep R L C dt (V_bus / 2) v1 i1 v2 i2) :
    v2 = (V_bus * dt) / (dt + R * C) ∧
    i2 = 0 ∧
    V_bus - v2 = (V_bus * (R * C)) / (dt + R * C) ∧
    (0 : F) < V_bus - v2
```

**Formal Mathematical Statement:**
$$R > 0,\; \Delta t^2 = 4LC,\; V_{\mathrm{drv}} = \frac{V_{\mathrm{bus}}}{2} \implies v_2 = \frac{V_{\mathrm{bus}}\,\Delta t}{\Delta t + RC},\quad i_2 = 0,\quad V_{\mathrm{bus}} - v_2 = \frac{V_{\mathrm{bus}}(RC)}{\Delta t + RC} > 0$$

- **How It Is Proved**: Applies `m49_resonant_two_steps_const_drive` with $V_{\mathrm{drv}} = V_{\mathrm{bus}}/2$, cancels the factor of $2$, subtracts $v_2$ from $V_{\mathrm{bus}}$, and proves strict positivity of the voltage shortfall from $R, C, V_{\mathrm{bus}} > 0$.
- **Practical Hardware Implications**: Exposes a classic industry mistake: classic Posicast / lossless half-bus precharging ($V_{\mathrm{bus}}/2$) falls short of $V_{\mathrm{bus}}$ whenever series resistance $R > 0$, causing a secondary current surge and contactor arc upon main bus closure!

### 5.39 `invented_deadbeat_resistive_two_step_exact_settling` (Flagship Hardware Invention Theorem, Lines `39372–39481`)

**Exact Lean 4 Signature:**
```lean
theorem invented_deadbeat_resistive_two_step_exact_settling
    {R L C dt V_bus v1 i1 v2 i2 : F}
    (hR : (0 : F) ≤ R) (hL : (0 : F) < L) (hC : (0 : F) < C) (hdt : (0 : F) < dt)
    (h_res : sq dt = 4 * L * C)
    (h1 : m49_IsRLCMidpointStep R L C dt (m49_deadbeatTapVoltage R C dt V_bus) 0 0 v1 i1)
    (h2 : m49_IsRLCMidpointStep R L C dt (m49_deadbeatTapVoltage R C dt V_bus) v1 i1 v2 i2) :
    m49_deadbeatTapVoltage R C dt V_bus = m49_deadbeatTapVoltageInductive R L dt V_bus ∧
    v1 = V_bus / 2 ∧
    i1 = (C * V_bus) / dt ∧
    v2 = V_bus ∧
    i2 = 0 ∧
    (L * sq i2) / 2 = 0 ∧
    m49_residualRingingEnergy L C V_bus v2 i2 = 0
```

**Formal Mathematical Statement:**
$$\Delta t^2 = 4LC,\; V_{\mathrm{tap}} = \frac{V_{\mathrm{bus}}(\Delta t + RC)}{2\Delta t} = \frac{V_{\mathrm{bus}}(4L + R\Delta t)}{8L} \implies (v_1, i_1) = \left(\frac{V_{\mathrm{bus}}}{2}, \frac{C V_{\mathrm{bus}}}{\Delta t}\right),\; (v_2, i_2) = (V_{\mathrm{bus}}, 0),\; E_{\mathrm{ring}} = 0$$

- **How It Is Proved**: Proves algebraic equivalence of the capacitive and inductive tap formulas under $\Delta t^2 = 4LC$, invokes `m49_resonant_two_steps_const_drive`, and cancels $(\Delta t + RC)$ exactly via `m49_mul_div_mul_right` so $(v_2, i_2) = (V_{\mathrm{bus}}, 0)$ and residual ringing energy vanishes.
- **Practical Hardware Implications**: Core hardware invention of Module 49: raising the precharge tap from $\frac{1}{2}V_{\mathrm{bus}}$ to $V_{\mathrm{bus}}\frac{\Delta t + RC}{2\Delta t}$ pre-compensates exact $I R$ resistive drop so the LC rail lands dead-flat at $(V_{\mathrm{bus}}, 0\text{ A})$ in one half-cycle ($2\Delta t$) for ANY $R \ge 0$!

### 5.40 `invented_deadbeat_arc_free_contactor_closure_equilibrium` (Flagship Hardware Invention Theorem, Lines `39489–39516`)

**Exact Lean 4 Signature:**
```lean
theorem invented_deadbeat_arc_free_contactor_closure_equilibrium
    {R L C dt_hold V_bus v2 i2 v3 i3 : F}
    (hR : (0 : F) ≤ R) (hL : (0 : F) < L) (hC : (0 : F) < C) (hdt : (0 : F) < dt_hold)
    (hv2 : v2 = V_bus) (hi2 : i2 = 0) :
    V_bus - v2 = 0 ∧
    m49_IsRLCMidpointStep R L C dt_hold V_bus V_bus 0 V_bus 0 ∧
    (m49_IsRLCMidpointStep R L C dt_hold V_bus v2 i2 v3 i3 →
      v3 = V_bus ∧ i3 = 0 ∧ m49_stepJouleLoss R dt_hold i2 i3 = 0)
```

**Formal Mathematical Statement:**
$$(v_2, i_2) = (V_{\mathrm{bus}}, 0) \implies V_{\mathrm{bus}} - v_2 = 0 \;\land\; \forall \Delta t_{\mathrm{hold}} > 0,\; (v_3, i_3) = (V_{\mathrm{bus}}, 0) \;\land\; E_{J,\mathrm{hold}} = 0$$

- **How It Is Proved**: Verifies directly that $(V_{\mathrm{bus}}, 0) \to (V_{\mathrm{bus}}, 0)$ satisfies both fields of `m49_IsRLCMidpointStep` under $V_{\mathrm{drive}} = V_{\mathrm{bus}}$, then applies `m49_rlc_step_unique` (`m49_stepDenom_pos`) to conclude $(v_3, i_3) = (V_{\mathrm{bus}}, 0)$ and zero Joule loss.
- **Practical Hardware Implications**: Proves zero-voltage, zero-current (ZVS + ZCS) contactor handoff: closing the main solid-state or mechanical bypass contactor at $t = 2\Delta t$ produces zero contact voltage drop, zero inrush spark, zero ringing, and zero holding dissipation.

### 5.41 `invented_deadbeat_universal_two_tap_exact_settling` (Flagship Hardware Invention Theorem, Lines `39526–39702`)

**Exact Lean 4 Signature:**
```lean
theorem invented_deadbeat_universal_two_tap_exact_settling
    {R L C dt V_bus v1 i1 v2 i2 : F}
    (hR : (0 : F) ≤ R) (hL : (0 : F) < L) (hC : (0 : F) < C) (hdt : (0 : F) < dt)
    (h1 : m49_IsRLCMidpointStep R L C dt (m49_universalTwoTapV1 R L C dt V_bus) 0 0 v1 i1)
    (h2 : m49_IsRLCMidpointStep R L C dt (m49_universalTwoTapV2 R L C dt V_bus) v1 i1 v2 i2) :
    m49_IsRLCMidpointStep R L C dt (m49_universalTwoTapV1 R L C dt V_bus)
      0 0 (V_bus / 2) ((C * V_bus) / dt) ∧
    m49_IsRLCMidpointStep R L C dt (m49_universalTwoTapV2 R L C dt V_bus)
      (V_bus / 2) ((C * V_bus) / dt) V_bus 0 ∧
    v1 = V_bus / 2 ∧
    i1 = (C * V_bus) / dt ∧
    v2 = V_bus ∧
    i2 = 0 ∧
    m49_residualRingingEnergy L C V_bus v2 i2 = 0
```

**Formal Mathematical Statement:**
$$V_1 = \frac{V_{\mathrm{bus}}(4LC + 2RC\Delta t + \Delta t^2)}{4\Delta t^2},\; V_2 = \frac{V_{\mathrm{bus}}(3\Delta t^2 + 2RC\Delta t - 4LC)}{4\Delta t^2} \implies (v_1, i_1) = \left(\frac{V_{\mathrm{bus}}}{2}, \frac{C V_{\\mathrm{bus}}}{\Delta t}\right),\; (v_2, i_2) = (V_{\mathrm{bus}}, 0),\; E_{\mathrm{ring}} = 0$$

- **How It Is Proved**: Constructively verifies in 163 lines that driving Step 1 with $V_1$ transitions $(0,0) \to (V_{\mathrm{bus}}/2, C V_{\mathrm{bus}}/\Delta t)$ and driving Step 2 with $V_2$ transitions $(V_{\mathrm{bus}}/2, C V_{\mathrm{bus}}/\Delta t) \to (V_{\mathrm{bus}}, 0)$ without requiring $\Delta t^2 = 4LC$, then locks uniqueness via `m49_rlc_step_unique`.
- **Practical Hardware Implications**: Generalizes deadbeat precharging to fixed-clock digital VRMs and PWM drivers where $\Delta t$ cannot be tuned to $2\sqrt{LC}$: two rational DAC/tap levels $(V_1, V_2)$ achieve exact two-clock deadbeat settling for arbitrary $R, L, C, \Delta t$!

### 5.42 `invented_deadbeat_resonant_single_tap_collapse_iff` (Flagship Hardware Invention Theorem, Lines `39710–39811`)

**Exact Lean 4 Signature:**
```lean
theorem invented_deadbeat_resonant_single_tap_collapse_iff
    {R L C dt V_bus : F} (hdt : dt ≠ 0) (hV : V_bus ≠ 0) :
    m49_universalTwoTapV1 R L C dt V_bus - m49_universalTwoTapV2 R L C dt V_bus =
      (V_bus * (4 * L * C - sq dt)) / (2 * sq dt) ∧
    (m49_universalTwoTapV1 R L C dt V_bus = m49_universalTwoTapV2 R L C dt V_bus ↔
      sq dt = 4 * L * C) ∧
    (sq dt = 4 * L * C →
      m49_universalTwoTapV1 R L C dt V_bus = m49_deadbeatTapVoltage R C dt V_bus ∧
      m49_universalTwoTapV2 R L C dt V_bus = m49_deadbeatTapVoltage R C dt V_bus)
```

**Formal Mathematical Statement:**
$$V_1 - V_2 = \frac{V_{\mathrm{bus}}(4LC - \Delta t^2)}{2\Delta t^2} \;\land\; \Big(V_1 = V_2 \iff \Delta t^2 = 4LC\Big) \;\land\; \Big(\Delta t^2 = 4LC \implies V_1 = V_2 = V_{\mathrm{tap}}\Big)$$

- **How It Is Proved**: Subtracts `m49_universalTwoTapV2` from `m49_universalTwoTapV1` using `m49_sub_div` and `m49_three_add_one` to isolate $(4LC - \Delta t^2)/(2\Delta t^2)$, establishes the biconditional from $V_{\mathrm{bus}} \neq 0, \Delta t \neq 0$, and reduces both taps to `m49_deadbeatTapVoltage` at resonance.
- **Practical Hardware Implications**: Proves that $\Delta t = 2\sqrt{LC}$ is the unique switching interval at which a two-level precharger collapses to a single intermediate voltage rail $V_{\mathrm{tap}}$, saving an entire auxiliary power tap and switch pair.

### 5.43 `invented_deadbeat_precharge_exact_energy_accounting` (Flagship Hardware Invention Theorem, Lines `39821–39894`)

**Exact Lean 4 Signature:**
```lean
theorem invented_deadbeat_precharge_exact_energy_accounting
    {R L C dt V1 V2 V_bus : F}
    (hdt : dt ≠ 0)
    (h1 : m49_IsRLCMidpointStep R L C dt V1 0 0 (V_bus / 2) ((C * V_bus) / dt))
    (h2 : m49_IsRLCMidpointStep R L C dt V2 (V_bus / 2) ((C * V_bus) / dt) V_bus 0) :
    m49_stepJouleLoss R dt 0 ((C * V_bus) / dt) = (R * sq C * sq V_bus) / (4 * dt) ∧
    m49_stepJouleLoss R dt ((C * V_bus) / dt) 0 = (R * sq C * sq V_bus) / (4 * dt) ∧
    m49_stepJouleLoss R dt 0 ((C * V_bus) / dt) +
      m49_stepJouleLoss R dt ((C * V_bus) / dt) 0 = (R * sq C * sq V_bus) / (2 * dt) ∧
    m49_storedEnergy L C V_bus 0 = (C * sq V_bus) / 2 ∧
    m49_stepSourceWork V1 dt 0 ((C * V_bus) / dt) +
      m49_stepSourceWork V2 dt ((C * V_bus) / dt) 0 =
      (C * sq V_bus) / 2 + (R * sq C * sq V_bus) / (2 * dt)
```

**Formal Mathematical Statement:**
$$E_{J,1} = E_{J,2} = \frac{R C^2 V_{\mathrm{bus}}^2}{4\Delta t},\quad E_{J,\mathrm{total}} = \frac{R C^2 V_{\mathrm{bus}}^2}{2\Delta t},\quad W_1 + W_2 = \frac{1}{2}C V_{\mathrm{bus}}^2 + \frac{R C^2 V_{\mathrm{bus}}^2}{2\Delta t}$$

- **How It Is Proved**: Evaluates `m49_stepJouleLoss` on $(0, C V_{\mathrm{bus}}/\Delta t)$ and $(C V_{\mathrm{bus}}/\Delta t, 0)$, sums the two equal quarter-losses to $\frac{R C^2 V_{\mathrm{bus}}^2}{2\Delta t}$, and telescops `m49_rlc_step_energy_identity` across Steps 1 and 2.
- **Practical Hardware Implications**: Provides exact thermal sizing formulas for precharge resistors and MOSFETs: unlike RC charging (which burns $\frac{1}{2}C V_{\mathrm{bus}}^2$ independent of $R$), LC deadbeat precharge dissipation scales linearly with $R/\Delta t$ and approaches $0\text{ J}$ as $R \to 0$!

### 5.44 `invented_deadbeat_precharge_halves_dissipation` (Flagship Hardware Invention Theorem, Lines `39910–40004`)

**Exact Lean 4 Signature:**
```lean
theorem invented_deadbeat_precharge_halves_dissipation
    {R L C dt V_single V1_any V2_any V_bus i0_s i1_s i0_a v1_a i1_a i2_a : F}
    (hR : (0 : F) ≤ R) (hC : (0 : F) < C) (hdt : (0 : F) < dt) (hV : (0 : F) < V_bus)
    (h_single : m49_IsRLCMidpointStep R L C dt V_single 0 i0_s V_bus i1_s)
    (h_any1 : m49_IsRLCMidpointStep R L C dt V1_any 0 i0_a v1_a i1_a)
    (h_any2 : m49_IsRLCMidpointStep R L C dt V2_any v1_a i1_a V_bus i2_a) :
    let E_J_2step : F := (R * sq C * sq V_bus) / (2 * dt)
    m49_stepJouleLoss R dt i0_s i1_s = (R * sq C * sq V_bus) / dt ∧
    E_J_2step = m49_stepJouleLoss R dt i0_s i1_s / 2 ∧
    m49_stepJouleLoss R dt i0_a i1_a + m49_stepJouleLoss R dt i1_a i2_a =
      E_J_2step + ((dt * R) / 2) * sq (((i0_a + i1_a) / 2) - ((i1_a + i2_a) / 2)) ∧
    E_J_2step ≤ m49_stepJouleLoss R dt i0_a i1_a + m49_stepJouleLoss R dt i1_a i2_a ∧
    (C * sq V_bus) / 2 - E_J_2step = ((dt - R * C) / dt) * ((C * sq V_bus) / 2) ∧
    (R * C < dt → (0 : F) < (C * sq V_bus) / 2 - E_J_2step)
```

**Formal Mathematical Statement:**
$$E_{J,\mathrm{2step}} = \frac{1}{2} E_{J,\mathrm{1step}} \;\land\; E_{J}(i_0 \to i_1 \to i_2) = E_{J,\mathrm{2step}} + \frac{\Delta t \, R}{2}\left(\bar{i}_1 - \bar{i}_2\right)^2 \ge E_{J,\mathrm{2step}}$$

- **How It Is Proved**: Uses capacitor charge conservation $\Delta t(\bar{i}_1 + \bar{i}_2) = C V_{\mathrm{bus}}$ and `m49_two_step_cauchy_variance` to decompose total two-step Joule loss into the invariant minimum $\frac{R C^2 V_{\mathrm{bus}}^2}{2\Delta t}$ plus the non-negative square $\frac{\Delta t R}{2}(\bar{i}_1 - \bar{i}_2)^2 \ge 0$.
- **Practical Hardware Implications**: Proves two major efficiency bounds: (1) two-step deadbeat precharging cuts $I^2 R$ heat dissipation by **50%** relative to single-step charging, and (2) its uniform $V_{\mathrm{bus}}/2$ midpoint trajectory is the global minimum-loss 2-step schedule over all possible current profiles.

### 5.45 `invented_deadbeat_precharge_universal_no_overshoot_under_lc_mismatch` (Flagship Hardware Invention Theorem, Lines `40015–40125`)

**Exact Lean 4 Signature:**
```lean
theorem invented_deadbeat_precharge_universal_no_overshoot_under_lc_mismatch
    {R L C dt V_bus v1 i1 v2 i2 : F}
    (hR : (0 : F) ≤ R) (hL : (0 : F) < L) (hC : (0 : F) < C) (hdt : (0 : F) < dt)
    (hV : (0 : F) < V_bus)
    (h1 : m49_IsRLCMidpointStep R L C dt (m49_deadbeatTapVoltage R C dt V_bus) 0 0 v1 i1)
    (h2 : m49_IsRLCMidpointStep R L C dt (m49_deadbeatTapVoltage R C dt V_bus) v1 i1 v2 i2) :
    v2 - V_bus = -((V_bus * sq (4 * L * C - sq dt)) / sq (m49_stepDenom R L C dt)) ∧
    i2 = (4 * C * V_bus * (4 * L * C - sq dt) * (dt + R * C)) / sq (m49_stepDenom R L C dt) ∧
    v2 ≤ V_bus
```

**Formal Mathematical Statement:**
$$v_2 - V_{\mathrm{bus}} = -\frac{V_{\mathrm{bus}}\,(4LC - \Delta t^2)^2}{D^2} \le 0,\qquad i_2 = \frac{4 C V_{\mathrm{bus}}(4LC - \Delta t^2)(\Delta t + RC)}{D^2}$$

- **How It Is Proved**: Substitutes $V_{\mathrm{drv}} = V_{\mathrm{tap}}$ into `m49_two_steps_const_drive_from_zero` without assuming $\Delta t^2 = 4LC$, expands $v_2 - V_{\mathrm{bus}}$ over $D^2$, factors the numerator via `m49_diff_of_squares` into $-V_{\mathrm{bus}}(4LC - \Delta t^2)^2$, and applies `m49_div_nonneg`.
- **Practical Hardware Implications**: Remarkable hardware safety guarantee: even if MLCC capacitance derates by $-40\%$ under DC bias or inductor tolerance drifts by $+30\%$, the resistive-corrected deadbeat precharger **never overshoots $V_{\mathrm{bus}}$** ($v_2 \le V_{\mathrm{bus}}$ universally)!

### 5.46 `invented_deadbeat_precharge_tolerance_residual_energy_bound` (Flagship Hardware Invention Theorem, Lines `40138–40340`)

**Exact Lean 4 Signature:**
```lean
theorem invented_deadbeat_precharge_tolerance_residual_energy_bound
    {R L C dt V_bus v1 i1 v2 i2 : F}
    (hR : (0 : F) ≤ R) (hL : (0 : F) < L) (hC : (0 : F) < C) (hdt : (0 : F) < dt)
    (hV : (0 : F) < V_bus)
    (h1 : m49_IsRLCMidpointStep R L C dt (m49_deadbeatTapVoltage R C dt V_bus) 0 0 v1 i1)
    (h2 : m49_IsRLCMidpointStep R L C dt (m49_deadbeatTapVoltage R C dt V_bus) v1 i1 v2 i2) :
    let D : F := m49_stepDenom R L C dt
    let e_LC : F := 4 * L * C - sq dt
    m49_residualRingingEnergy L C V_bus v2 i2 =
      (((C * sq V_bus) / 2) * sq e_LC *
        (sq e_LC + (4 * 4) * L * C * sq (dt + R * C))) / sq (sq D) ∧
    (R = 0 →
      m49_residualRingingEnergy L C V_bus v2 i2 =
        ((C * sq V_bus) / 2) * (sq e_LC / sq (4 * L * C + sq dt))) ∧
    (4 * L * C ≤ sq dt →
      m49_residualRingingEnergy L C V_bus v2 i2 ≤
        ((C * sq V_bus) / 2) * (sq e_LC / sq D))
```

**Formal Mathematical Statement:**
$$E_{\mathrm{ring}}(v_2, i_2) = \frac{\frac{1}{2}C V_{\mathrm{bus}}^2 \, e_{LC}^2 \big(e_{LC}^2 + 16 L C (\Delta t + RC)^2\big)}{D^4}\quad (e_{LC} = 4LC - \Delta t^2),\qquad 4LC \le \Delta t^2 \implies E_{\mathrm{ring}} \le \frac{1}{2}C V_{\mathrm{bus}}^2 \frac{e_{LC}^2}{D^2}$$

- **How It Is Proved**: Substitutes the exact off-resonance $(v_2 - V_{\mathrm{bus}}, i_2)$ formulas from Theorem 49.10 into `m49_residualRingingEnergy`, combines terms over $D^4$ in 186 lines, evaluates the lossless specialization $R = 0$, and bounds the numerator by $D^2$ when $4LC \le \Delta t^2$.
- **Practical Hardware Implications**: Certifies quadratic $O(e_{LC}^2)$ tolerance immunity: a $10\%$ $LC$ component mismatch leaves less than $0.25\%$ of $\frac{1}{2}C V_{\mathrm{bus}}^2$ in residual ringing energy—over $400\times$ cleaner than direct hot-plugging.

### 5.47 `invented_deadbeat_precharge_resistance_mismatch_quadratic_energy` (Flagship Hardware Invention Theorem, Lines `40351–40413`)

**Exact Lean 4 Signature:**
```lean
theorem invented_deadbeat_precharge_resistance_mismatch_quadratic_energy
    {R R_nom L C dt V_bus v1 i1 v2 i2 : F}
    (hR : (0 : F) ≤ R) (hL : (0 : F) < L) (hC : (0 : F) < C) (hdt : (0 : F) < dt)
    (h_res : sq dt = 4 * L * C)
    (h1 : m49_IsRLCMidpointStep R L C dt (m49_deadbeatTapVoltage R_nom C dt V_bus) 0 0 v1 i1)
    (h2 : m49_IsRLCMidpointStep R L C dt (m49_deadbeatTapVoltage R_nom C dt V_bus) v1 i1 v2 i2) :
    i2 = 0 ∧
    v2 - V_bus = -((C * V_bus * (R - R_nom)) / (dt + R * C)) ∧
    m49_residualRingingEnergy L C V_bus v2 i2 =
      ((C * sq V_bus) / 2) * (sq (C * (R - R_nom)) / sq (dt + R * C))
```

**Formal Mathematical Statement:**
$$\Delta t^2 = 4LC,\; V_{\mathrm{drv}} = V_{\mathrm{tap}}(R_{\mathrm{nom}}) \implies i_2 = 0,\quad v_2 - V_{\mathrm{bus}} = -\frac{C V_{\mathrm{bus}}(R - R_{\mathrm{nom}})}{\Delta t + RC},\quad E_{\mathrm{ring}} = \frac{1}{2}C V_{\mathrm{bus}}^2 \frac{C^2(R - R_{\mathrm{nom}})^2}{(\Delta t + RC)^2}$$

- **How It Is Proved**: Applies `m49_resonant_two_steps_const_drive` with $V_{\mathrm{drv}} = V_{\mathrm{bus}}(\Delta t + R_{\mathrm{nom}}C)/(2\Delta t)$ on a plant of true resistance $R$, proving $i_2 = 0$ still holds identically while $v_2 - V_{\mathrm{bus}}$ scales linearly and $E_{\mathrm{ring}}$ scales quadratically in $(R - R_{\mathrm{nom}})$.
- **Practical Hardware Implications**: Guarantees robustness against copper/MOSFET temperature drift: even when true resistance $R(T)$ drifts away from calibrated $R_{\mathrm{nom}}$, terminal inductor current at $t = 2\Delta t$ remains **identically zero** ($i_2 = 0$), preserving zero-current arc-free switching!