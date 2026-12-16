# Module 52: Firmware-Free Monolithic PTC/NTC Electro-Thermal Foldback Solid-State Breaker (`eFuse`) & Unconditional Hard SOA Temperature Ceiling

## Visual Proof & Implication Series (Module 52)

### 1. Labeled Educational Infographic — Practical Circuit Inventions Part A: Deadbeat Precharger, ZCS Shuttle, Harvester, eFuse, Tomography & Zero-Ripple Choke (Modules 49–54)
![Module 52 Educational Infographic](../../graphics/infographic_07_practical_inventions_m49_m54.jpg)

### 2. Three-Panel Quantitative Step-by-Step Proof & Implication Storyboard
![Module 52 3-Panel Visual Proof Storyboard](../../graphics/proof_series_m52.png)

### 3. Physical Domain & Hardware Architecture Plate
![Module 52 Physical Architecture Plate](../../graphics/m52_efuse_thermal_foldback_hero.jpg)

> **Lean 4.15.0 Module Source**: [`lean/modules/Module_52_Firmware_Free_Electro_Thermal_Foldback_Solid_Sta.lean`](../../lean/modules/Module_52_Firmware_Free_Electro_Thermal_Foldback_Solid_Sta.lean) (2,192 lines, **62 machine-verified theorems**, `0 sorryAx`, `0 Classical.choice`)

- **Source File**: `axiomatic_circuits.lean` (Lines `43874–46065`)
- **Lean Section**: `IntrinsicPTCNTCSelfProtectingSolidStateBreakerModule`
- **Ordered-Field Foundation**: Stock Lean `4.15.0` `Init` core over `variable {F : Type u} [OrderedField F]` (zero `Mathlib`, zero `sorry`, zero global `axiom`)
- **Declarations**: `3` structures, `10` definitions (`def`), and **`62` machine-verified theorems** (`52` algebraic & electro-thermal barrier helpers + `10` `invented_*` flagship solid-state breaker theorems — **100% documented below**)

## 1. Big Picture & Hardware Invention Overview

Digital solid-state circuit breakers and electronic fuses (`eFuse` ICs) traditionally depend on current-sense amplifiers, high-speed ADCs, comparator timers, and MCU/DSP trip firmware. Under a bolted **$0\,\Omega$ dead short circuit** on a high-energy DC bus ($48\text{ V}$ data-center rack, $400\text{--}800\text{ V}$ EV auxiliary bus, or aerospace DC microgrid), fault current slews at tens of amperes per nanosecond: if firmware glitches, clock oscillators brown out, or sense comparators saturate, the pass MOSFET enters thermal runaway and explodes in microseconds. Conversely, **Theorem 52.1 (`invented_fixed_resistor_short_circuit_unbounded_temperature`)** proves that *any* passive fixed-conductance ballast or fixed current-limit resistor suffers unbounded steady-state heating $T_{\mathrm{eq}} = T_{\mathrm{amb}} + \frac{G_{\mathrm{fixed}} V_{\mathrm{bus}}^2}{K_{\mathrm{th}}} \to \infty$ as $V_{\mathrm{bus}}$ scales.

**Module 52 invents and machine-verifies a 100% firmware-free, clock-free, monolithic electro-thermal PTC/NTC gate-divider solid-state breaker (`eFuse`):**
1. **Monolithic PTC/NTC Gate-Divider Synthesis (`Theorem 52.2`)**: Bonding an upper PTC pull-up branch $G_{\mathrm{up}}(T) = G_0 \frac{T_{\mathrm{cutoff}} - T}{T_{\mathrm{cutoff}} - T_{\mathrm{amb}}}$ and lower NTC pull-down branch ($G_{\mathrm{up}} + G_{\mathrm{dn}} = G_0 + g_{\mathrm{ntc}}(T - T_{\mathrm{amb}})$) directly to the MOSFET die synthesizes the exact rational hyperbolic foldback conductance
   $$G_{\mathrm{efuse}}(T) = \frac{G_{\mathrm{nom}}(T_{\mathrm{cutoff}} - T)}{(T_{\mathrm{cutoff}} - T_{\mathrm{amb}}) + \beta_{\mathrm{fb}}(T - T_{\mathrm{amb}})},\qquad \beta_{\mathrm{fb}} = \frac{g_{\mathrm{ntc}}(T_{\mathrm{cutoff}} - T_{\mathrm{amb}})}{G_0} \ge 0$$
   which delivers full milliohm nominal conductance $G_{\mathrm{nom}}$ at $T_{\mathrm{amb}}$ and pinches smoothly to **$0\text{ S}$ at $T_{\mathrm{cutoff}} < T_{\max,\mathrm{Si}}$**.
2. **$0\,\Omega$ Dead Short Upper-Bounds All Passive Faults & Unconditional Hard SOA Ceiling (`Theorems 52.3–52.5`)**: Proves that a $0\,\Omega$ dead short upper-bounds eFuse heating across *every* partial fault load $G_{\mathrm{load}} \ge 0$, and that across **every** Backward-Euler step, Implicit-Midpoint step, and $N$-step variable-$V_{\mathrm{bus}}(k)$ transient trajectory, die temperature satisfies **$T_{\mathrm{amb}} \le T(N) < T_{\mathrm{cutoff}}$ unconditionally**!
3. **Unique Clamped Equilibrium, $1/V_{\mathrm{bus}}$ Negative-Differential Current Foldback & Autonomous Recovery (`Theorems 52.6–52.10`)**: Steady-state fault power is clamped strictly below $K_{\mathrm{th}}(T_{\mathrm{cutoff}} - T_{\mathrm{amb}})$ for *any* $V_{\mathrm{bus}} > 0$; higher bus voltages force steady-state fault current **strictly lower** ($I_{\mathrm{fault}}(V_2) < I_{\mathrm{fault}}(V_1) < \frac{K_{\mathrm{th}}\Delta T_{\max}}{V_2}$); and once the external fault clears, the breaker cools geometrically at rate $\rho^K$ ($\rho = \frac{C_{\mathrm{th}}}{C_{\mathrm{th}} + \Delta t K_{\mathrm{th}}} \in (0,1)$) back to full nominal conduction while obeying $\Delta S_{\mathrm{univ}} \ge 0$.

## 2. Circuit Topology & Quoted-Label Mermaid Schematic

```mermaid
flowchart LR
  BUS["HV DC Supply Bus (V_bus > 0, Arbitrary Surge Waveform)"]
  VREF["Local Gate Bias Rail (V_ref)"]
  PTC["On-Die PTC Pull-Up: G_up(T) = G_0 * (T_cutoff - T) / (T_cutoff - T_amb)"]
  GATE["Gate Overdrive Node V_ov(T): Pinches Off Smoothly at T = T_cutoff < T_max,Si"]
  NTC["On-Die NTC Pull-Down: G_up + G_dn = G_0 + g_ntc * (T - T_amb), Gain beta_fb"]
  FET["Monolithic Power MOSFET Pass Element: G_efuse(T) = G_nom * (V_ov / V_ref)"]
  THERM["Die Thermal Node (C_th, K_th to T_amb): Hard Invariant T_amb <= T_k < T_cutoff"]
  LOAD["Protected Output Rail / 0-Ohm Dead-Short Fault (I_fault < K_th * dT_max / V_bus)"]

  VREF --> PTC
  PTC --> GATE
  GATE --> NTC
  GATE --> FET
  BUS --> FET
  FET --> LOAD
  FET -. "Joule Heat P_diss <= G_efuse(T)*V_bus^2" .-> THERM
  THERM -. "Monolithic Thermal Coupling T(t)" .-> PTC
  THERM -. "Monolithic Thermal Coupling T(t)" .-> NTC
```

## 3. Three-Panel Visual Proof & Hardware Implication Storyboard

- **Panel (a) — Fixed-Limiter Runaway vs. Hard SOA Ceiling (`Theorems 52.1, 52.4–52.7`)**: Whereas a fixed ballast limiter shoots quadratically into the pink Silicon Destruction Zone ($T > 450\text{ K}$), the PTC/NTC foldback eFuse asymptotes strictly underneath $T_{\mathrm{cutoff}} = 420\text{ K}$ for all $V_{\mathrm{bus}} > 0$, with higher NTC gain $\beta_{\mathrm{fb}}$ pulling $T_{\mathrm{eq}}$ even cooler.
- **Panel (b) — PTC/NTC Fixed-Point Barrier (`Theorems 52.2, 52.4 & 52.7`)**: Plots Joule heating $G_{\mathrm{efuse}}(T)V_{\mathrm{bus}}^2$ against Fourier sink cooling $K_{\mathrm{th}}(T - T_{\mathrm{amb}})$: because $G_{\mathrm{efuse}}(T_{\mathrm{cutoff}}) = 0$ while cooling is strictly positive ($K_{\mathrm{th}}\Delta T_{\max} > 0$), $T_{\mathrm{cutoff}}$ forms an impenetrable cooling wall with a unique interior fixed point $T_{\mathrm{eq}} \in (T_{\mathrm{amb}}, T_{\mathrm{cutoff}})$.
- **Panel (c) — $1/V_{\mathrm{bus}}$ Short-Circuit Current Foldback & Cool-Down (`Theorems 52.8–52.10`)**: Shows negative differential resistance fault current foldback ($V_2 > V_1 \implies I_{\mathrm{fault}}(V_2) < I_{\mathrm{fault}}(V_1)$) hugging the constant-power SOA hyperbola $K_{\mathrm{th}}\Delta T_{\max}/V_{\mathrm{bus}}$, followed by geometric $\rho^K$ autonomous recovery upon fault clearance.

## 4. Physical Structures & Electro-Thermal Definitions (`13` Declarations)

### 4.1 `m52_fixedResistorEquilibriumTemp` (Lines `44256–44257`)

```lean
def m52_fixedResistorEquilibriumTemp (T_amb G_fixed K_th V_bus : F) : F :=
  T_amb + (G_fixed * sq V_bus) / K_th
```

- **Physical Meaning**: Steady-state die temperature $T_{\mathrm{eq}} = T_{\mathrm{amb}} + \frac{G_{\mathrm{fixed}} V_{\mathrm{bus}}^2}{K_{\mathrm{th}}}$ of a conventional fixed-conductance ballast under a $0\,\Omega$ short circuit.

### 4.2 `m52_FoldbackEFuseParams` (Lines `44351–44363`)

```lean
structure m52_FoldbackEFuseParams (F : Type u) [OrderedField F] where
  T_amb      : F
  T_cutoff   : F
  G_nom      : F
  beta_fb    : F
  C_th       : F
  K_th       : F
  h_Tamb_pos : (0 : F) < T_amb
  h_Tcut     : T_amb < T_cutoff
  h_Gnom     : (0 : F) < G_nom
  h_beta     : (0 : F) ≤ beta_fb
  h_Cth      : (0 : F) < C_th
  h_Kth      : (0 : F) < K_th
```

- **Physical Meaning**: Bundled physical parameter record `(T_amb, T_cutoff, G_nom, beta_fb, C_th, K_th)` with built-in positivity proofs $0 < T_{\mathrm{amb}} < T_{\mathrm{cutoff}}$, $G_{\mathrm{nom}} > 0$, $\beta_{\mathrm{fb}} \ge 0$, $C_{\mathrm{th}} > 0$, $K_{\mathrm{th}} > 0$.

### 4.3 `m52_deltaTMax` (Lines `44366–44367`)

```lean
def m52_deltaTMax (p : m52_FoldbackEFuseParams F) : F :=
  p.T_cutoff - p.T_amb
```

- **Physical Meaning**: Maximum permissible junction temperature rise $\Delta T_{\max} = T_{\mathrm{cutoff}} - T_{\mathrm{amb}} > 0$ up to intrinsic gate pinchoff.

### 4.4 `m52_efuseDenom` (Lines `44374–44375`)

```lean
def m52_efuseDenom (p : m52_FoldbackEFuseParams F) (T : F) : F :=
  (p.T_cutoff - p.T_amb) + p.beta_fb * (T - p.T_amb)
```

- **Physical Meaning**: PTC/NTC gate-divider rational denominator $(T_{\mathrm{cutoff}} - T_{\mathrm{amb}}) + \beta_{\mathrm{fb}}(T - T_{\mathrm{amb}})$.

### 4.5 `m52_efuseConductance` (Lines `44379–44380`)

```lean
def m52_efuseConductance (p : m52_FoldbackEFuseParams F) (T : F) : F :=
  (p.G_nom * (p.T_cutoff - T)) / m52_efuseDenom p T
```

- **Physical Meaning**: Active electro-thermal foldback channel conductance $G_{\mathrm{efuse}}(T) = \frac{G_{\mathrm{nom}}(T_{\mathrm{cutoff}} - T)}{(T_{\mathrm{cutoff}} - T_{\mathrm{amb}}) + \beta_{\mathrm{fb}}(T - T_{\mathrm{amb}})}$.

### 4.6 `m52_IsPinchoffChannelConductance` (Lines `44384–44387`)

```lean
structure m52_IsPinchoffChannelConductance (p : m52_FoldbackEFuseParams F) (T G_chan : F) : Prop where
  nonneg       : (0 : F) ≤ G_chan
  active_eq    : T < p.T_cutoff → G_chan = m52_efuseConductance p T
  pinchoff_eq  : p.T_cutoff ≤ T → G_chan = 0
```

- **Physical Meaning**: `[DecidableRel]`-free relational MOSFET pinchoff predicate: $G_{\mathrm{chan}} \ge 0$, equals `m52_efuseConductance p T` for $T < T_{\mathrm{cutoff}}$, and equals $0$ for $T \ge T_{\mathrm{cutoff}}$.

### 4.7 `m52_efuseClampedConductance` (Lines `44390–44392`)

```lean
def m52_efuseClampedConductance [DecidableRel (fun a b : F => a < b)]
    (p : m52_FoldbackEFuseParams F) (T : F) : F :=
  if T < p.T_cutoff then m52_efuseConductance p T else 0
```

- **Physical Meaning**: Executable piecewise clamped conductance `if T < p.T_cutoff then m52_efuseConductance p T else 0` when order is decidable.

### 4.8 `m52_seriesConductance` (Lines `44591–44592`)

```lean
def m52_seriesConductance (G_efuse G_load : F) : F :=
  (G_efuse * G_load) / (G_efuse + G_load)
```

- **Physical Meaning**: Effective two-element series fault branch conductance $G_{\mathrm{series}} = \frac{G_{\mathrm{efuse}} G_{\mathrm{load}}}{G_{\mathrm{efuse}} + G_{\mathrm{load}}}$.

### 4.9 `m52_IsDeadShortEquilibrium` (Lines `45026–45030`)

```lean
structure m52_IsDeadShortEquilibrium
    (p : m52_FoldbackEFuseParams F) (V_bus T_eq : F) : Prop where
  ge_amb    : p.T_amb ≤ T_eq
  le_cutoff : T_eq ≤ p.T_cutoff
  balance   : m52_efuseConductance p T_eq * sq V_bus = p.K_th * (T_eq - p.T_amb)
```

- **Physical Meaning**: Steady-state $0\,\Omega$ dead-short electro-thermal balance predicate: $T_{\mathrm{amb}} \le T_{\mathrm{eq}} \le T_{\mathrm{cutoff}}$ and $G_{\mathrm{efuse}}(T_{\mathrm{eq}}) V_{\mathrm{bus}}^2 = K_{\mathrm{th}}(T_{\mathrm{eq}} - T_{\mathrm{amb}})$.

### 4.10 `m52_linearFoldbackEquilibriumTemp` (Lines `45034–45037`)

```lean
def m52_linearFoldbackEquilibriumTemp (p : m52_FoldbackEFuseParams F) (V_bus : F) : F :=
  p.T_amb +
    (p.G_nom * sq V_bus * (p.T_cutoff - p.T_amb)) /
      (p.K_th * (p.T_cutoff - p.T_amb) + p.G_nom * sq V_bus)
```

- **Physical Meaning**: Exact closed-form rational equilibrium temperature $T_{\mathrm{eq}}(\beta_{\mathrm{fb}}=0) = T_{\mathrm{amb}} + \frac{G_{\mathrm{nom}} V_{\mathrm{bus}}^2 \Delta T_{\max}}{K_{\mathrm{th}}\Delta T_{\max} + G_{\mathrm{nom}} V_{\mathrm{bus}}^2}$.

### 4.11 `m52_nominalInsertionDrop` (Lines `45413–45414`)

```lean
def m52_nominalInsertionDrop (p : m52_FoldbackEFuseParams F) (T_nom I_nom : F) : F :=
  I_nom / m52_efuseConductance p T_nom
```

- **Physical Meaning**: Nominal series voltage drop $V_{\mathrm{drop}} = I_{\mathrm{nom}} / G_{\mathrm{efuse}}(T_{\mathrm{nom}})$ across the solid-state breaker during normal load operation.

### 4.12 `m52_cooldownFactor` (Lines `45899–45900`)

```lean
def m52_cooldownFactor (p : m52_FoldbackEFuseParams F) (dt : F) : F :=
  p.C_th / (p.C_th + dt * p.K_th)
```

- **Physical Meaning**: Exact per-step Backward-Euler thermal contraction factor $\rho = \frac{C_{\mathrm{th}}}{C_{\mathrm{th}} + \Delta t K_{\mathrm{th}}} \in (0, 1)$ after fault clearance ($P_{\mathrm{diss}} = 0$).

### 4.13 `m52_pow` (Lines `45903–45905`)

```lean
def m52_pow (r : F) : Nat → F
  | 0 => 1
  | k + 1 => m52_pow r k * r
```

- **Physical Meaning**: Constructive natural-number power `r^k` over `OrderedField F` (`1` at `0`, `pow r k * r` at `k + 1`) governing geometric cool-down decay $\rho^K$.

## 5. Complete Machine-Verified Theorem Catalog (`62` / `62` Theorems = 100% Coverage)

### 5.1 `m52_lt_of_le_of_lt` (Constructive Electro-Thermal / Algebraic Helper Theorem, Lines `43882–43887`)

**Exact Lean 4 Signature:**
```lean
theorem m52_lt_of_le_of_lt {a b c : F} (hab : a ≤ b) (hbc : b < c) : a < c
```

**Formal Mathematical Statement:**
$$a \le b \;\land\; b < c \implies a < c$$

- **How It Is Proved**: Splits $a \le b$ via `lt_or_eq_of_le`: applies `lt_trans` on $a < b$ or substitutes $a = b$.
- **Practical Hardware Implications**: Chains non-strict thermal bounds ($T_{\mathrm{amb}} \le T_0$) with strict cutoff margins ($T_1 < T_{\mathrm{cutoff}}$).

### 5.2 `m52_lt_of_lt_of_le` (Constructive Electro-Thermal / Algebraic Helper Theorem, Lines `43889–43894`)

**Exact Lean 4 Signature:**
```lean
theorem m52_lt_of_lt_of_le {a b c : F} (hab : a < b) (hbc : b ≤ c) : a < c
```

**Formal Mathematical Statement:**
$$a < b \;\land\; b \le c \implies a < c$$

- **How It Is Proved**: Splits $b \le c$ via `lt_or_eq_of_le`: applies `lt_trans` on $b < c$ or substitutes $b = c$.
- **Practical Hardware Implications**: Propagates strict fault-power upper bounds across series load envelopes.

### 5.3 `m52_add_lt_add_right` (Constructive Electro-Thermal / Algebraic Helper Theorem, Lines `43896–43898`)

**Exact Lean 4 Signature:**
```lean
theorem m52_add_lt_add_right {a b : F} (h : a < b) (c : F) : a + c < b + c
```

**Formal Mathematical Statement:**
$$a < b \implies \forall c \in \mathbb{F},\quad a + c < b + c$$

- **How It Is Proved**: Commutes both sides to $c + a < c + b$ and applies `add_lt_add_left`.
- **Practical Hardware Implications**: Shifts temperature differences $T - T_{\mathrm{amb}}$ to absolute junction temperatures $T$.

### 5.4 `m52_sub_lt_sub_right` (Constructive Electro-Thermal / Algebraic Helper Theorem, Lines `43900–43902`)

**Exact Lean 4 Signature:**
```lean
theorem m52_sub_lt_sub_right {a b : F} (h : a < b) (c : F) : a - c < b - c
```

**Formal Mathematical Statement:**
$$a < b \implies \forall c \in \mathbb{F},\quad a - c < b - c$$

- **How It Is Proved**: Unfolds subtraction and invokes `m52_add_lt_add_right h (-c)`.
- **Practical Hardware Implications**: Translates $T_{\mathrm{safe}} < T_{\mathrm{eq}}$ into excess temperature $T_{\mathrm{safe}} - T_{\mathrm{amb}} < T_{\mathrm{eq}} - T_{\mathrm{amb}}$.

### 5.5 `m52_add_lt_add` (Constructive Electro-Thermal / Algebraic Helper Theorem, Lines `43904–43905`)

**Exact Lean 4 Signature:**
```lean
theorem m52_add_lt_add {a b c d : F} (hab : a < b) (hcd : c < d) : a + c < b + d
```

**Formal Mathematical Statement:**
$$a < b \;\land\; c < d \implies a + c < b + d$$

- **How It Is Proved**: Chains $a + c < b + c$ (`m52_add_lt_add_right`) with $b + c < b + d$ (`add_lt_add_left`) via `lt_trans`.
- **Practical Hardware Implications**: Combines simultaneous heating and cooling strict inequalities in equilibrium uniqueness proofs.

### 5.6 `m52_add_lt_add_of_lt_of_le` (Constructive Electro-Thermal / Algebraic Helper Theorem, Lines `43907–43912`)

**Exact Lean 4 Signature:**
```lean
theorem m52_add_lt_add_of_lt_of_le {a b c d : F} (hab : a < b) (hcd : c ≤ d) : a + c < b + d
```

**Formal Mathematical Statement:**
$$a < b \;\land\; c \le d \implies a + c < b + d$$

- **How It Is Proved**: Splits $c \le d$ via `lt_or_eq_of_le`: uses `m52_add_lt_add` when $c < d$ or `m52_add_lt_add_right` when $c = d$.
- **Practical Hardware Implications**: Proves strict positivity of backward-Euler cutoff margin RHS $C_{\mathrm{th}}(T_{\mathrm{cutoff}} - T_0) + \Delta t K_{\mathrm{th}}(T_{\mathrm{cutoff}} - T_{\mathrm{amb}}) > 0$ even if $T_0 = T_{\mathrm{cutoff}}$!

### 5.7 `m52_add_lt_add_of_le_of_lt` (Constructive Electro-Thermal / Algebraic Helper Theorem, Lines `43914–43916`)

**Exact Lean 4 Signature:**
```lean
theorem m52_add_lt_add_of_le_of_lt {a b c d : F} (hab : a ≤ b) (hcd : c < d) : a + c < b + d
```

**Formal Mathematical Statement:**
$$a \le b \;\land\; c < d \implies a + c < b + d$$

- **How It Is Proved**: Commutes $a + c = c + a$ and $b + d = d + b$ and invokes `m52_add_lt_add_of_lt_of_le`.
- **Practical Hardware Implications**: Symmetric companion used when the heat-sink cooling margin $\Delta t K_{\mathrm{th}} \Delta T_{\max} > 0$ sits on the right.

### 5.8 `m52_sub_nonneg_of_le` (Constructive Electro-Thermal / Algebraic Helper Theorem, Lines `43918–43919`)

**Exact Lean 4 Signature:**
```lean
theorem m52_sub_nonneg_of_le {a b : F} (h : a ≤ b) : (0 : F) ≤ b - a
```

**Formal Mathematical Statement:**
$$a \le b \implies 0 \le b - a$$

- **How It Is Proved**: Adds $-a$ to $a \le b$ via `add_le_add_left` and simplifies $a + (-a) = 0$.
- **Practical Hardware Implications**: Converts temperature intervals $T_{\mathrm{amb}} \le T \le T_{\mathrm{cutoff}}$ into non-negative factors $T - T_{\mathrm{amb}} \ge 0$ and $T_{\mathrm{cutoff}} - T \ge 0$.

### 5.9 `m52_le_of_sub_nonneg` (Constructive Electro-Thermal / Algebraic Helper Theorem, Lines `43921–43922`)

**Exact Lean 4 Signature:**
```lean
theorem m52_le_of_sub_nonneg {a b : F} (h : (0 : F) ≤ b - a) : a ≤ b
```

**Formal Mathematical Statement:**
$$0 \le b - a \implies a \le b$$

- **How It Is Proved**: Adds $a$ to $0 \le b - a$ and cancels $-a + a = 0$.
- **Practical Hardware Implications**: Recovers order bounds $G_{\mathrm{series}} \le G_{\mathrm{efuse}}$ and $T_{\mathrm{amb}} \le T_1$ from non-negative differences.

### 5.10 `m52_four_sub_rearrange` (Constructive Electro-Thermal / Algebraic Helper Theorem, Lines `43924–43929`)

**Exact Lean 4 Signature:**
```lean
theorem m52_four_sub_rearrange (a b c d : F) :
    (a - b) - (c - d) = (a - c) + (d - b)
```

**Formal Mathematical Statement:**
$$\forall a, b, c, d \in \mathbb{F},\quad (a - b) - (c - d) = (a - c) + (d - b)$$

- **How It Is Proved**: Expands `-(c - d) = -c + d` via `neg_add` and `neg_neg`, then regroups associative/commutative summands.
- **Practical Hardware Implications**: Workhorse rearrangement lemma used in rational PTC/NTC conductance difference and negative-differential current foldback factorizations.

### 5.11 `m52_mul_le_mul_of_nonneg_left` (Constructive Electro-Thermal / Algebraic Helper Theorem, Lines `43931–43935`)

**Exact Lean 4 Signature:**
```lean
theorem m52_mul_le_mul_of_nonneg_left {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) :
    c * a ≤ c * b
```

**Formal Mathematical Statement:**
$$a \le b \;\land\; 0 \le c \implies c a \le c b$$

- **How It Is Proved**: Forms $0 \le c(b - a) = cb - ca$ via `m52_sub_nonneg_of_le` and `mul_nonneg`, then applies `m52_le_of_sub_nonneg`.
- **Practical Hardware Implications**: Scales channel conductance upper bounds by $V_{\mathrm{bus}}^2 \ge 0$ and $\Delta t > 0$.

### 5.12 `m52_mul_le_mul_of_nonneg_right` (Constructive Electro-Thermal / Algebraic Helper Theorem, Lines `43937–43940`)

**Exact Lean 4 Signature:**
```lean
theorem m52_mul_le_mul_of_nonneg_right {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) :
    a * c ≤ b * c
```

**Formal Mathematical Statement:**
$$a \le b \;\land\; 0 \le c \implies a c \le b c$$

- **How It Is Proved**: Commutes $ac = ca, bc = cb$ and delegates to `m52_mul_le_mul_of_nonneg_left`.
- **Practical Hardware Implications**: Right-multiplicative inequality scaling for Ohm's-law power bounds.

### 5.13 `m52_lt_of_mul_lt_mul_left` (Constructive Electro-Thermal / Algebraic Helper Theorem, Lines `43942–43948`)

**Exact Lean 4 Signature:**
```lean
theorem m52_lt_of_mul_lt_mul_left {a b c : F} (h : c * a < c * b) (hc : (0 : F) < c) :
    a < b
```

**Formal Mathematical Statement:**
$$c a < c b \;\land\; 0 < c \implies a < b$$

- **How It Is Proved**: Multiplies on the left by $c^{-1} > 0$ (`inv_pos hc`, `mul_lt_mul_left`) and cancels $c^{-1} c = 1$.
- **Practical Hardware Implications**: Cancels positive thermal impedance $(C_{\mathrm{th}} + \Delta t K_{\mathrm{th}}) > 0$ to isolate strict junction temperature bounds $T_1 < T_{\mathrm{cutoff}}$.

### 5.14 `m52_lt_of_mul_lt_mul_right` (Constructive Electro-Thermal / Algebraic Helper Theorem, Lines `43950–43953`)

**Exact Lean 4 Signature:**
```lean
theorem m52_lt_of_mul_lt_mul_right {a b c : F} (h : a * c < b * c) (hc : (0 : F) < c) :
    a < b
```

**Formal Mathematical Statement:**
$$a c < b c \;\land\; 0 < c \implies a < b$$

- **How It Is Proved**: Commutes factors and applies `m52_lt_of_mul_lt_mul_left`.
- **Practical Hardware Implications**: Cancels positive denominators and squared voltages from strict fault-current foldback inequalities.

### 5.15 `m52_le_of_mul_le_mul_left` (Constructive Electro-Thermal / Algebraic Helper Theorem, Lines `43955–43961`)

**Exact Lean 4 Signature:**
```lean
theorem m52_le_of_mul_le_mul_left {a b c : F} (h : c * a ≤ c * b) (hc : (0 : F) < c) :
    a ≤ b
```

**Formal Mathematical Statement:**
$$c a \le c b \;\land\; 0 < c \implies a \le b$$

- **How It Is Proved**: Multiplies on the left by $c^{-1} \ge 0$ via `m52_mul_le_mul_of_nonneg_left` and simplifies $c^{-1} c = 1$.
- **Practical Hardware Implications**: Extracts non-strict lower bounds $T_{\mathrm{amb}} \le T_1$ from $(C_{\mathrm{th}} + \Delta t K_{\mathrm{th}})(T_1 - T_{\mathrm{amb}}) \ge 0$.

### 5.16 `m52_le_of_mul_le_mul_right` (Constructive Electro-Thermal / Algebraic Helper Theorem, Lines `43963–43966`)

**Exact Lean 4 Signature:**
```lean
theorem m52_le_of_mul_le_mul_right {a b c : F} (h : a * c ≤ b * c) (hc : (0 : F) < c) :
    a ≤ b
```

**Formal Mathematical Statement:**
$$a c \le b c \;\land\; 0 < c \implies a \le b$$

- **How It Is Proved**: Commutes factors and applies `m52_le_of_mul_le_mul_left`.
- **Practical Hardware Implications**: Right-cancellation companion for non-strict thermal and insertion-drop bounds.

### 5.17 `m52_eq_of_mul_left_cancel` (Constructive Electro-Thermal / Algebraic Helper Theorem, Lines `43968–43971`)

**Exact Lean 4 Signature:**
```lean
theorem m52_eq_of_mul_left_cancel {k a b : F} (hk : k ≠ 0) (h : k * a = k * b) : a = b
```

**Formal Mathematical Statement:**
$$k \neq 0 \;\land\; k a = k b \implies a = b$$

- **How It Is Proved**: Multiplies on the left by $k^{-1}$ and simplifies $k^{-1}(k x) = x$ via `mul_inv_cancel hk`.
- **Practical Hardware Implications**: Proves uniqueness of the dead-short electro-thermal equilibrium $T_{\mathrm{eq},1} = T_{\mathrm{eq},2}$.

### 5.18 `m52_zero_div` (Constructive Electro-Thermal / Algebraic Helper Theorem, Lines `43973–43974`)

**Exact Lean 4 Signature:**
```lean
theorem m52_zero_div (b : F) : (0 : F) / b = 0
```

**Formal Mathematical Statement:**
$$\forall b \in \mathbb{F},\quad \frac{0}{b} = 0$$

- **How It Is Proved**: Unfolds `div_def` and applies `zero_mul`.
- **Practical Hardware Implications**: Evaluates `m52_efuseConductance p p.T_cutoff = (G_nom * 0) / denom = 0` at gate pinchoff.

### 5.19 `m52_div_self` (Constructive Electro-Thermal / Algebraic Helper Theorem, Lines `43976–43977`)

**Exact Lean 4 Signature:**
```lean
theorem m52_div_self {a : F} (ha : a ≠ 0) : a / a = 1
```

**Formal Mathematical Statement:**
$$a \neq 0 \implies \frac{a}{a} = 1$$

- **How It Is Proved**: Unfolds `div_def` and invokes `mul_inv_cancel ha`.
- **Practical Hardware Implications**: Evaluates ambient conductance `G_nom * d / d = G_nom` cleanly at $T = T_{\mathrm{amb}}$.

### 5.20 `m52_div_one` (Constructive Electro-Thermal / Algebraic Helper Theorem, Lines `43979–43983`)

**Exact Lean 4 Signature:**
```lean
theorem m52_div_one (a : F) : a / (1 : F) = a
```

**Formal Mathematical Statement:**
$$\forall a \in \mathbb{F},\quad \frac{a}{1} = a$$

- **How It Is Proved**: Proves `inv 1 = 1` from `1 * inv 1 = 1` (`mul_inv_cancel`), then simplifies `a * 1 = a`.
- **Practical Hardware Implications**: Normalizes unit-denominator rational expressions.

### 5.21 `m52_div_nonneg` (Constructive Electro-Thermal / Algebraic Helper Theorem, Lines `43985–43987`)

**Exact Lean 4 Signature:**
```lean
theorem m52_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) : (0 : F) ≤ a / b
```

**Formal Mathematical Statement:**
$$0 \le a \;\land\; 0 < b \implies 0 \le \frac{a}{b}$$

- **How It Is Proved**: Combines `inv_pos hb` (weakened to $\ge 0$) with `mul_nonneg ha`.
- **Practical Hardware Implications**: Certifies non-negativity of eFuse conductance $G_{\mathrm{efuse}}(T) \ge 0$, series fault conductance, and Clausius universe entropy production $\Delta S_{\mathrm{univ}} \ge 0$.

### 5.22 `m52_add_div` (Constructive Electro-Thermal / Algebraic Helper Theorem, Lines `43989–43990`)

**Exact Lean 4 Signature:**
```lean
theorem m52_add_div (a b c : F) : (a + b) / c = a / c + b / c
```

**Formal Mathematical Statement:**
$$\forall a, b, c \in \mathbb{F},\quad \frac{a + b}{c} = \frac{a}{c} + \frac{b}{c}$$

- **How It Is Proved**: Unfolds `div_def` and distributes $c^{-1}$ via `right_distrib`.
- **Practical Hardware Implications**: Decomposes nominal insertion voltage drop $I_{\mathrm{nom}} / G_{\mathrm{efuse}}(T_{\mathrm{nom}})$ into ideal $I_{\mathrm{nom}}/G_{\mathrm{nom}}$ plus thermal rise penalty.

### 5.23 `m52_sub_div` (Constructive Electro-Thermal / Algebraic Helper Theorem, Lines `43992–43993`)

**Exact Lean 4 Signature:**
```lean
theorem m52_sub_div (a b c : F) : (a - b) / c = a / c - b / c
```

**Formal Mathematical Statement:**
$$\forall a, b, c \in \mathbb{F},\quad \frac{a - b}{c} = \frac{a}{c} - \frac{b}{c}$$

- **How It Is Proved**: Unfolds `div_def` and distributes $c^{-1}$ via `sub_mul_right`.
- **Practical Hardware Implications**: Computes exact conductance reduction $G_e - G_{\mathrm{series}} = G_e^2 / (G_e + G_{\mathrm{load}})$.

### 5.24 `m52_mul_div_assoc` (Constructive Electro-Thermal / Algebraic Helper Theorem, Lines `43995–43996`)

**Exact Lean 4 Signature:**
```lean
theorem m52_mul_div_assoc (a b c : F) : (a * b) / c = a * (b / c)
```

**Formal Mathematical Statement:**
$$\forall a, b, c \in \mathbb{F},\quad \frac{a b}{c} = a \cdot \left(\frac{b}{c}\right)$$

- **How It Is Proved**: Unfolds `div_def` and reassociates $(ab)c^{-1} = a(bc^{-1})$ via `mul_assoc`.
- **Practical Hardware Implications**: Factors nominal conductance $G_{\mathrm{nom}}$ out of rational PTC/NTC divider expressions.

### 5.25 `m52_div_mul_eq_mul_div` (Constructive Electro-Thermal / Algebraic Helper Theorem, Lines `43998–43999`)

**Exact Lean 4 Signature:**
```lean
theorem m52_div_mul_eq_mul_div (a b c : F) : (a / b) * c = (a * c) / b
```

**Formal Mathematical Statement:**
$$\forall a, b, c \in \mathbb{F},\quad \left(\frac{a}{b}\right) c = \frac{a c}{b}$$

- **How It Is Proved**: Unfolds `div_def`, commutes $b^{-1} c = c b^{-1}$, and reassociates.
- **Practical Hardware Implications**: Multiplies $G_{\mathrm{efuse}}(T)$ cleanly by $V_{\mathrm{bus}}$ or $V_{\mathrm{bus}}^2$.

### 5.26 `m52_div_lt_iff_of_pos` (Constructive Electro-Thermal / Algebraic Helper Theorem, Lines `44001–44012`)

**Exact Lean 4 Signature:**
```lean
theorem m52_div_lt_iff_of_pos {a b c : F} (hb : (0 : F) < b) :
    a / b < c ↔ a < c * b
```

**Formal Mathematical Statement:**
$$0 < b \implies \left(\frac{a}{b} < c \iff a < c b\right)$$

- **How It Is Proved**: Multiplies/divides across $b > 0$ using `mul_lt_mul_right` and `m52_lt_of_mul_lt_mul_right`.
- **Practical Hardware Implications**: Proves $0 < \rho = C_{\mathrm{th}}/(C_{\mathrm{th}} + \Delta t K_{\mathrm{th}}) < 1$ and $I_{\mathrm{fault,ss}} < K_{\mathrm{th}}\Delta T_{\max}/V_{\mathrm{bus}}$.

### 5.27 `m52_lt_div_iff_of_pos` (Constructive Electro-Thermal / Algebraic Helper Theorem, Lines `44014–44025`)

**Exact Lean 4 Signature:**
```lean
theorem m52_lt_div_iff_of_pos {a b c : F} (hc : (0 : F) < c) :
    a < b / c ↔ a * c < b
```

**Formal Mathematical Statement:**
$$0 < c \implies \left(a < \frac{b}{c} \iff a c < b\right)$$

- **How It Is Proved**: Symmetric companion multiplying/cancelling $c > 0$ on the right.
- **Practical Hardware Implications**: Establishes the asymptotic lower bound on $I_{\mathrm{fault,ss}}$ and fault-blocking impedance ratio.

### 5.28 `m52_div_le_iff_of_pos` (Constructive Electro-Thermal / Algebraic Helper Theorem, Lines `44027–44038`)

**Exact Lean 4 Signature:**
```lean
theorem m52_div_le_iff_of_pos {a b c : F} (hb : (0 : F) < b) :
    a / b ≤ c ↔ a ≤ c * b
```

**Formal Mathematical Statement:**
$$0 < b \implies \left(\frac{a}{b} \le c \iff a \le c b\right)$$

- **How It Is Proved**: Non-strict counterpart using `m52_mul_le_mul_of_nonneg_right` and `m52_le_of_mul_le_mul_right`.
- **Practical Hardware Implications**: Bounds hyperbolic PTC/NTC conductance $G_{\mathrm{efuse}}(T)$ above by its linear $\beta_{\mathrm{fb}} = 0$ envelope.

### 5.29 `m52_le_div_iff_of_pos` (Constructive Electro-Thermal / Algebraic Helper Theorem, Lines `44040–44051`)

**Exact Lean 4 Signature:**
```lean
theorem m52_le_div_iff_of_pos {a b c : F} (hc : (0 : F) < c) :
    a ≤ b / c ↔ a * c ≤ b
```

**Formal Mathematical Statement:**
$$0 < c \implies \left(a \le \frac{b}{c} \iff a c \le b\right)$$

- **How It Is Proved**: Non-strict counterpart multiplying/cancelling $c > 0$ on the right.
- **Practical Hardware Implications**: Used in series branch fault-power envelope inequalities.

### 5.30 `m52_div_eq_div_iff` (Constructive Electro-Thermal / Algebraic Helper Theorem, Lines `44053–44075`)

**Exact Lean 4 Signature:**
```lean
theorem m52_div_eq_div_iff {a b c d : F} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b = c / d ↔ a * d = c * b
```

**Formal Mathematical Statement:**
$$b \neq 0 \;\land\; d \neq 0 \implies \left(\frac{a}{b} = \frac{c}{d} \iff a d = c b\right)$$

- **How It Is Proved**: Cross-multiplies $a b^{-1} = c d^{-1}$ by $b$ and $d$, and conversely divides $ad = cb$ by $bd$ using `mul_inv_cancel`.
- **Practical Hardware Implications**: Equates the physical PTC/NTC gate voltage divider ratio $V_{\mathrm{ov}}/V_{\mathrm{ref}}$ to the rational foldback law `m52_efuseConductance`.

### 5.31 `m52_mul_div_mul_right` (Constructive Electro-Thermal / Algebraic Helper Theorem, Lines `44077–44082`)

**Exact Lean 4 Signature:**
```lean
theorem m52_mul_div_mul_right (a b : F) {c : F} (hb : b ≠ 0) (hc : c ≠ 0) :
    (a * c) / (b * c) = a / b
```

**Formal Mathematical Statement:**
$$b \neq 0 \;\land\; c \neq 0 \implies \frac{a c}{b c} = \frac{a}{b}$$

- **How It Is Proved**: Applies `(m52_div_eq_div_iff _ hb).mpr` since $(ac)b = a(bc)$.
- **Practical Hardware Implications**: Cancels common denominator factors when adding and subtracting rational conductances.

### 5.32 `m52_div_mul_div_comm` (Constructive Electro-Thermal / Algebraic Helper Theorem, Lines `44084–44091`)

**Exact Lean 4 Signature:**
```lean
theorem m52_div_mul_div_comm (a b c d : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d)
```

**Formal Mathematical Statement:**
$$b \neq 0 \;\land\; d \neq 0 \implies \left(\frac{a}{b}\right)\left(\frac{c}{d}\right) = \frac{a c}{b d}$$

- **How It Is Proved**: Reorders $(a b^{-1})(c d^{-1}) = (ac)(b^{-1} d^{-1})$ and applies `inv_mul_distrib`.
- **Practical Hardware Implications**: Combines rational equilibrium temperatures and conductances in closed-form $\beta_{\mathrm{fb}} = 0$ and blocking-ratio proofs.

### 5.33 `m52_div_add_div` (Constructive Electro-Thermal / Algebraic Helper Theorem, Lines `44093–44099`)

**Exact Lean 4 Signature:**
```lean
theorem m52_div_add_div {a b c d : F} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b + c / d = (a * d + c * b) / (b * d)
```

**Formal Mathematical Statement:**
$$b \neq 0 \;\land\; d \neq 0 \implies \frac{a}{b} + \frac{c}{d} = \frac{a d + c b}{b d}$$

- **How It Is Proved**: Expands $a/b = (ad)/(bd)$ and $c/d = (cb)/(bd)$ via `m52_mul_div_mul_right` and sums via `m52_add_div`.
- **Practical Hardware Implications**: Combines ambient temperature $T_{\mathrm{amb}}$ with rational temperature rise $\Delta T_{\mathrm{eq}}$.

### 5.34 `m52_div_sub_div` (Constructive Electro-Thermal / Algebraic Helper Theorem, Lines `44101–44107`)

**Exact Lean 4 Signature:**
```lean
theorem m52_div_sub_div {a b c d : F} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b - c / d = (a * d - c * b) / (b * d)
```

**Formal Mathematical Statement:**
$$b \neq 0 \;\land\; d \neq 0 \implies \frac{a}{b} - \frac{c}{d} = \frac{a d - c b}{b d}$$

- **How It Is Proved**: Expands over common denominator $bd$ via `m52_mul_div_mul_right` and subtracts via `m52_sub_div`.
- **Practical Hardware Implications**: Computes exact differences $G_{\mathrm{efuse}}(T_1) - G_{\mathrm{efuse}}(T_2)$ and $I_{\mathrm{fault}}^2(V_1) - I_{\mathrm{fault}}^2(V_2)$.

### 5.35 `m52_one_div_div` (Constructive Electro-Thermal / Algebraic Helper Theorem, Lines `44109–44117`)

**Exact Lean 4 Signature:**
```lean
theorem m52_one_div_div {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    (1 : F) / (a / b) = b / a
```

**Formal Mathematical Statement:**
$$a \neq 0 \;\land\; b \neq 0 \implies \frac{1}{a / b} = \frac{b}{a}$$

- **How It Is Proved**: Applies `(m52_div_eq_div_iff _ ha).mpr`, verifying $1 \cdot a = (a/b) \cdot b = a$.
- **Practical Hardware Implications**: Inverts eFuse conductance $G_{\mathrm{efuse}}(T_{\mathrm{nom}})$ into on-state resistance $R_{\mathrm{DS(on)}}(T_{\mathrm{nom}}) = 1/G_{\mathrm{efuse}}$ for insertion-drop analysis.

### 5.36 `m52_poly_conductance_diff` (Constructive Electro-Thermal / Algebraic Helper Theorem, Lines `44120–44148`)

**Exact Lean 4 Signature:**
```lean
theorem m52_poly_conductance_diff (d b u1 u2 : F) :
    (d - u1) * (d + b * u2) - (d - u2) * (d + b * u1) =
      d * ((1 : F) + b) * (u2 - u1)
```

**Formal Mathematical Statement:**
$$(d - u_1)(d + b u_2) - (d - u_2)(d + b u_1) = d(1 + b)(u_2 - u_1)$$

- **How It Is Proved**: Expands both quadratic products, cancels $d^2$ and $-b u_1 u_2$ via `m52_four_sub_rearrange`, and factors $d(1 + b)(u_2 - u_1)$ in 26 lines.
- **Practical Hardware Implications**: Algebraic core proving that $G_{\mathrm{efuse}}(T)$ is **strictly monotonically decreasing** with slope amplified by $(1 + \beta_{\mathrm{fb}}) > 0$!

### 5.37 `m52_poly_sq_current_diff` (Constructive Electro-Thermal / Algebraic Helper Theorem, Lines `44151–44199`)

**Exact Lean 4 Signature:**
```lean
theorem m52_poly_sq_current_diff (d b x1 x2 : F) :
    (x1 * (d - x1)) * (d + b * x2) - (x2 * (d - x2)) * (d + b * x1) =
      (x2 - x1) * (d * ((x1 + x2) - d) + b * (x1 * x2))
```

**Formal Mathematical Statement:**
$$x_1(d - x_1)(d + b x_2) - x_2(d - x_2)(d + b x_1) = (x_2 - x_1)\Big(d\big((x_1 + x_2) - d\big) + b x_1 x_2\Big)$$

- **How It Is Proved**: Expands both cubic polynomials in $(x_1, x_2)$ over 46 lines, cancels cubic cross terms $b x_1^2 x_2$ vs $b x_1 x_2^2$ into $b x_1 x_2 (x_2 - x_1)$, and factors $(x_2 - x_1)$ cleanly.
- **Practical Hardware Implications**: Key cubic polynomial factorization behind **Theorem 52.9 (`invented_efuse_negative_differential_fault_current_foldback`)**: once $(T_{\mathrm{eq},1} - T_{\mathrm{amb}}) + (T_{\mathrm{eq},2} - T_{\mathrm{amb}}) > d$, increasing fault voltage $V_2 > V_1$ forces steady-state fault current **strictly downward** ($I_{\mathrm{fault}}(V_2) < I_{\mathrm{fault}}(V_1)$)!

### 5.38 `m52_lt_sq_add_one` (Constructive Electro-Thermal / Algebraic Helper Theorem, Lines `44203–44249`)

**Exact Lean 4 Signature:**
```lean
theorem m52_lt_sq_add_one (x : F) : x < sq x + 1
```

**Formal Mathematical Statement:**
$$\forall x \in \mathbb{F},\quad x < x^2 + 1$$

- **How It Is Proved**: Completes the square via $2(x^2 + 1 - x) = x^2 + (x - 1)^2 + 1 > 0$ using `sq_nonneg` and `one_pos`, then cancels $2 > 0$ via `m52_lt_of_mul_lt_mul_left` — constructivizing an explicit witness $V_{\mathrm{bus}}$ without needing square roots in $\mathbb{F}$!
- **Practical Hardware Implications**: Constructs an explicit bus voltage $V_{\mathrm{bus}} = \max(1, M + 1)$ satisfying $V_{\mathrm{bus}}^2 > M$ in any ordered field $\mathbb{F}$ (even $\mathbb{Q}$) to prove unbounded thermal runaway of fixed current-limiting resistors.

### 5.39 `invented_fixed_resistor_short_circuit_unbounded_temperature` (Flagship Hardware Invention Theorem, Lines `44266–44339`)

**Exact Lean 4 Signature:**
```lean
theorem invented_fixed_resistor_short_circuit_unbounded_temperature
    (T_amb G_fixed K_th : F)
    (hG : (0 : F) < G_fixed) (hK : (0 : F) < K_th) :
    (∀ V_bus : F,
      K_th * (m52_fixedResistorEquilibriumTemp T_amb G_fixed K_th V_bus - T_amb) =
        G_fixed * sq V_bus) ∧
    (∀ V_bus T_safe : F,
      T_safe < m52_fixedResistorEquilibriumTemp T_amb G_fixed K_th V_bus ↔
        (K_th * (T_safe - T_amb)) / G_fixed < sq V_bus) ∧
    (∀ T_safe : F, ∃ V_bus : F,
      (0 : F) < V_bus ∧
      T_safe < m52_fixedResistorEquilibriumTemp T_amb G_fixed K_th V_bus)
```

**Formal Mathematical Statement:**
$$K_{\mathrm{th}}(T_{\mathrm{eq}} - T_{\mathrm{amb}}) = G_{\mathrm{fixed}} V_{\mathrm{bus}}^2 \;\land\; \Big(T_{\mathrm{safe}} < T_{\mathrm{eq}} \iff \frac{K_{\mathrm{th}}(T_{\mathrm{safe}} - T_{\mathrm{amb}})}{G_{\mathrm{fixed}}} < V_{\mathrm{bus}}^2\Big) \;\land\; \forall T_{\mathrm{safe}},\; \exists V_{\mathrm{bus}} > 0,\; T_{\mathrm{safe}} < T_{\mathrm{eq}}$$

- **How It Is Proved**: Verifies Fourier balance directly on `m52_fixedResistorEquilibriumTemp`, proves the threshold equivalence via `m52_div_lt_iff_of_pos`, and uses `m52_lt_sq_add_one` on $M = K_{\mathrm{th}}(T_{\mathrm{safe}} - T_{\mathrm{amb}})/G_{\mathrm{fixed}}$ to exhibit an explicit $V_{\mathrm{bus}} = M^2 + 1 > 0$ whose $V_{\mathrm{bus}}^2 > M$ breaches any safe silicon ceiling $T_{\mathrm{safe}}$.
- **Practical Hardware Implications**: Proves mathematically why passive ballast resistors, polyfuses without hard cutoff, or fixed-conductance current limiters **cannot guarantee silicon SOA survival** across wide-input HV buses: for any rated junction temperature $T_{\mathrm{safe}}$ ($175\,^\circ\text{C}$), sufficiently high fault voltage $V_{\mathrm{bus}}$ drives $T_{\mathrm{eq}} \propto V_{\mathrm{bus}}^2$ past thermal destruction.

### 5.40 `m52_deltaTMax_pos` (Constructive Electro-Thermal / Algebraic Helper Theorem, Lines `44369–44371`)

**Exact Lean 4 Signature:**
```lean
theorem m52_deltaTMax_pos (p : m52_FoldbackEFuseParams F) :
    (0 : F) < m52_deltaTMax p
```

**Formal Mathematical Statement:**
$$0 < \Delta T_{\max} = T_{\mathrm{cutoff}} - T_{\mathrm{amb}}$$

- **How It Is Proved**: Applies `sub_pos_of_lt p.h_Tcut` directly to `T_amb < T_cutoff`.
- **Practical Hardware Implications**: Establishes a strictly positive thermal operating window $[T_{\mathrm{amb}}, T_{\mathrm{cutoff}}]$ below silicon failure.

### 5.41 `m52_efuseDenom_pos_of_ge_amb` (Constructive Electro-Thermal / Algebraic Helper Theorem, Lines `44394–44399`)

**Exact Lean 4 Signature:**
```lean
theorem m52_efuseDenom_pos_of_ge_amb (p : m52_FoldbackEFuseParams F) {T : F}
    (hT : p.T_amb ≤ T) :
    (0 : F) < m52_efuseDenom p T
```

**Formal Mathematical Statement:**
$$T_{\mathrm{amb}} \le T \implies 0 < (T_{\mathrm{cutoff}} - T_{\mathrm{amb}}) + \beta_{\mathrm{fb}}(T - T_{\mathrm{amb}})$$

- **How It Is Proved**: Combines $\Delta T_{\max} > 0$ (`m52_deltaTMax_pos`) with $\beta_{\mathrm{fb}}(T - T_{\mathrm{amb}}) \ge 0$ (`p.h_beta`, `m52_sub_nonneg_of_le`) via `add_pos_of_pos_of_nonneg`.
- **Practical Hardware Implications**: Guarantees that the monolithic PTC/NTC gate divider denominator never vanishes or changes sign for any physical die temperature $T \ge T_{\mathrm{amb}}$.

### 5.42 `m52_efuseDenom_ge_deltaTMax` (Constructive Electro-Thermal / Algebraic Helper Theorem, Lines `44401–44407`)

**Exact Lean 4 Signature:**
```lean
theorem m52_efuseDenom_ge_deltaTMax (p : m52_FoldbackEFuseParams F) {T : F}
    (hT : p.T_amb ≤ T) :
    m52_deltaTMax p ≤ m52_efuseDenom p T
```

**Formal Mathematical Statement:**
$$T_{\mathrm{amb}} \le T \implies T_{\mathrm{cutoff}} - T_{\mathrm{amb}} \le \mathrm{efuseDenom}(T)$$

- **How It Is Proved**: Shows $\mathrm{efuseDenom}(T) - \Delta T_{\max} = \beta_{\mathrm{fb}}(T - T_{\mathrm{amb}}) \ge 0$ and applies `m52_le_of_sub_nonneg`.
- **Practical Hardware Implications**: Shows that adding NTC pull-down gain $\beta_{\mathrm{fb}} \ge 0$ strictly enlarges the gate-divider denominator above $\Delta T_{\max}$, sharpening thermal foldback.

### 5.43 `m52_efuseConductance_nonneg` (Constructive Electro-Thermal / Algebraic Helper Theorem, Lines `44409–44415`)

**Exact Lean 4 Signature:**
```lean
theorem m52_efuseConductance_nonneg (p : m52_FoldbackEFuseParams F) {T : F}
    (h_low : p.T_amb ≤ T) (h_high : T ≤ p.T_cutoff) :
    (0 : F) ≤ m52_efuseConductance p T
```

**Formal Mathematical Statement:**
$$T_{\mathrm{amb}} \le T \le T_{\mathrm{cutoff}} \implies 0 \le G_{\mathrm{efuse}}(T)$$

- **How It Is Proved**: Applies `m52_div_nonneg` to numerator $G_{\mathrm{nom}}(T_{\mathrm{cutoff}} - T) \ge 0$ and denominator $\mathrm{efuseDenom}(T) > 0$.
- **Practical Hardware Implications**: Certifies passive thermodynamic non-negativity ($G_{\mathrm{efuse}}(T) \ge 0$, zero active energy generation) across the entire active foldback window.

### 5.44 `m52_efuseConductance_pos` (Constructive Electro-Thermal / Algebraic Helper Theorem, Lines `44417–44423`)

**Exact Lean 4 Signature:**
```lean
theorem m52_efuseConductance_pos (p : m52_FoldbackEFuseParams F) {T : F}
    (h_low : p.T_amb ≤ T) (h_high : T < p.T_cutoff) :
    (0 : F) < m52_efuseConductance p T
```

**Formal Mathematical Statement:**
$$T_{\mathrm{amb}} \le T < T_{\mathrm{cutoff}} \implies 0 < G_{\mathrm{efuse}}(T)$$

- **How It Is Proved**: Multiplies $G_{\mathrm{nom}} > 0$ by $(T_{\mathrm{cutoff}} - T) > 0$ and divides by $\mathrm{efuseDenom}(T) > 0$ via `mul_pos` and `inv_pos`.
- **Practical Hardware Implications**: Confirms that the solid-state breaker remains smoothly conducting (never nuisance-tripping to open circuit) whenever die temperature sits strictly below $T_{\mathrm{cutoff}}$.

### 5.45 `m52_efuseConductance_at_amb` (Constructive Electro-Thermal / Algebraic Helper Theorem, Lines `44425–44429`)

**Exact Lean 4 Signature:**
```lean
theorem m52_efuseConductance_at_amb (p : m52_FoldbackEFuseParams F) :
    m52_efuseConductance p p.T_amb = p.G_nom
```

**Formal Mathematical Statement:**
$$G_{\mathrm{efuse}}(T_{\mathrm{amb}}) = G_{\mathrm{nom}}$$

- **How It Is Proved**: Evaluates $T_{\mathrm{amb}} - T_{\mathrm{amb}} = 0$ in `m52_efuseDenom` and cancels $(T_{\mathrm{cutoff}} - T_{\mathrm{amb}})/(T_{\mathrm{cutoff}} - T_{\mathrm{amb}}) = 1$.
- **Practical Hardware Implications**: Verifies full unattenuated nominal MOSFET conductance $G_{\mathrm{nom}} = 1/R_{\mathrm{DS(on),nom}}$ (milliohm insertion drop) under cool ambient load conditions.

### 5.46 `m52_efuseConductance_at_cutoff` (Constructive Electro-Thermal / Algebraic Helper Theorem, Lines `44431–44434`)

**Exact Lean 4 Signature:**
```lean
theorem m52_efuseConductance_at_cutoff (p : m52_FoldbackEFuseParams F) :
    m52_efuseConductance p p.T_cutoff = 0
```

**Formal Mathematical Statement:**
$$G_{\mathrm{efuse}}(T_{\mathrm{cutoff}}) = 0$$

- **How It Is Proved**: Evaluates numerator $G_{\mathrm{nom}}(T_{\mathrm{cutoff}} - T_{\mathrm{cutoff}}) = 0$ and applies `m52_zero_div`.
- **Practical Hardware Implications**: Establishes complete channel pinch-off ($G_{\mathrm{efuse}} = 0\text{ S}$, zero Joule heating) right at the intrinsic gate-threshold ceiling $T = T_{\mathrm{cutoff}}$.

### 5.47 `m52_clampedConductance_satisfies_pinchoff` (Constructive Electro-Thermal / Algebraic Helper Theorem, Lines `44436–44451`)

**Exact Lean 4 Signature:**
```lean
theorem m52_clampedConductance_satisfies_pinchoff [DecidableRel (fun a b : F => a < b)]
    (p : m52_FoldbackEFuseParams F) {T : F} (h_low : p.T_amb ≤ T) :
    m52_IsPinchoffChannelConductance p T (m52_efuseClampedConductance p T)
```

**Formal Mathematical Statement:**
$$T_{\mathrm{amb}} \le T \implies \mathrm{IsPinchoffChannelConductance}\big(p, T, \mathrm{efuseClampedConductance}(p, T)\big)$$

- **How It Is Proved**: Case-splits on `T < p.T_cutoff` (`if-then-else`), verifying non-negativity (`m52_efuseConductance_pos` vs `le_refl 0`), exact equality below $T_{\mathrm{cutoff}}$, and exact zeroing for $T \ge T_{\mathrm{cutoff}}$.
- **Practical Hardware Implications**: Connects the piecewise MOSFET gate-cutoff saturation law ($G(T) = 0$ for $T \ge T_{\mathrm{cutoff}}$) to the relational pinchoff specification without requiring global decidability.

### 5.48 `m52_efuseConductance_diff_identity` (Constructive Electro-Thermal / Algebraic Helper Theorem, Lines `44455–44492`)

**Exact Lean 4 Signature:**
```lean
theorem m52_efuseConductance_diff_identity (p : m52_FoldbackEFuseParams F) {T1 T2 : F}
    (h1 : p.T_amb ≤ T1) (h2 : p.T_amb ≤ T2) :
    m52_efuseConductance p T1 - m52_efuseConductance p T2 =
      (p.G_nom * (p.T_cutoff - p.T_amb) * ((1 : F) + p.beta_fb) * (T2 - T1)) /
        (m52_efuseDenom p T1 * m52_efuseDenom p T2)
```

**Formal Mathematical Statement:**
$$T_{\mathrm{amb}} \le T_1,\; T_{\mathrm{amb}} \le T_2 \implies G_{\mathrm{efuse}}(T_1) - G_{\mathrm{efuse}}(T_2) = \frac{G_{\mathrm{nom}}(T_{\mathrm{cutoff}} - T_{\mathrm{amb}})(1 + \beta_{\mathrm{fb}})(T_2 - T_1)}{\mathrm{efuseDenom}(T_1)\,\mathrm{efuseDenom}(T_2)}$$

- **How It Is Proved**: Combines the two rational conductances via `m52_div_sub_div` and factors the numerator difference via `m52_poly_conductance_diff` with $u_i = T_i - T_{\mathrm{amb}}$.
- **Practical Hardware Implications**: Exact finite-difference sensitivity formula showing how NTC gain $\beta_{\mathrm{fb}}$ magnifies negative electro-thermal transconductance $\Delta G / \Delta T$.

### 5.49 `invented_monolithic_ptc_ntc_gate_divider_synthesis` (Flagship Hardware Invention Theorem, Lines `44506–44586`)

**Exact Lean 4 Signature:**
```lean
theorem invented_monolithic_ptc_ntc_gate_divider_synthesis
    (p : m52_FoldbackEFuseParams F)
    (G_0 g_ntc V_ref : F)
    (hG0 : (0 : F) < G_0) (hg_ntc : (0 : F) ≤ g_ntc) (hVref : V_ref ≠ 0)
    (h_beta_div : p.beta_fb = (g_ntc * (p.T_cutoff - p.T_amb)) / G_0) :
    (∀ T V_ov : F, p.T_amb ≤ T →
      (G_0 * ((p.T_cutoff - T) / (p.T_cutoff - p.T_amb))) * V_ref =
        (G_0 + g_ntc * (T - p.T_amb)) * V_ov →
      p.G_nom * (V_ov / V_ref) = m52_efuseConductance p T) ∧
    (m52_efuseConductance p p.T_amb = p.G_nom) ∧
    (m52_efuseConductance p p.T_cutoff = 0) ∧
    (∀ T1 T2 : F, p.T_amb ≤ T1 → T1 < T2 →
      m52_efuseConductance p T2 < m52_efuseConductance p T1)
```

**Formal Mathematical Statement:**
$$G_{\mathrm{up}}(T)\,V_{\mathrm{ref}} = \big(G_{\mathrm{up}}(T) + G_{\mathrm{dn}}(T)\big)V_{\mathrm{ov}} \implies G_{\mathrm{nom}}\frac{V_{\mathrm{ov}}}{V_{\mathrm{ref}}} = G_{\mathrm{efuse}}(T) \;\land\; \big(T_1 < T_2 \implies G_{\mathrm{efuse}}(T_2) < G_{\mathrm{efuse}}(T_1)\big)$$

- **How It Is Proved**: Solves the nodal KCL equation of a temperature-dependent gate voltage divider (upper branch $G_{\mathrm{up}}(T) = G_0 \frac{T_{\mathrm{cutoff}} - T}{T_{\mathrm{cutoff}} - T_{\mathrm{amb}}}$ pulling toward $V_{\mathrm{ref}}$, lower NTC branch $G_{\mathrm{dn}}(T)$ pulling toward source such that $G_{\mathrm{up}} + G_{\mathrm{dn}} = G_0 + g_{\mathrm{ntc}}(T - T_{\mathrm{amb}})$) and proves strict monotonicity via `m52_efuseConductance_diff_identity`.
- **Practical Hardware Implications**: **100% Firmware-Free Monolithic Circuit Synthesis**: Shows how to realize `m52_efuseConductance` physically on-die using **zero ADCs, zero microcontrollers, zero comparators, and zero software**—just a co-packaged PTC/NTC resistive gate-drive divider thermally bonded to the power MOSFET!

### 5.50 `invented_efuse_arbitrary_fault_branch_power_bound` (Flagship Hardware Invention Theorem, Lines `44605–44696`)

**Exact Lean 4 Signature:**
```lean
theorem invented_efuse_arbitrary_fault_branch_power_bound
    (G_e G_load V_bus V_efuse V_load I_branch : F)
    (hGe : (0 : F) ≤ G_e) (hGL : (0 : F) ≤ G_load)
    (h_sum_pos : (0 : F) < G_e + G_load)
    (h_kvl : V_bus = V_efuse + V_load)
    (h_ohm_e : I_branch = G_e * V_efuse)
    (h_ohm_L : I_branch = G_load * V_load) :
    (G_e - m52_seriesConductance G_e G_load = sq G_e / (G_e + G_load)) ∧
    ((0 : F) ≤ m52_seriesConductance G_e G_load ∧
      m52_seriesConductance G_e G_load ≤ G_e ∧
      m52_seriesConductance G_e G_load ≤ G_load) ∧
    (V_bus * I_branch = m52_seriesConductance G_e G_load * sq V_bus ∧
      V_bus * I_branch ≤ G_e * sq V_bus) ∧
    ((0 : F) ≤ V_efuse * I_branch ∧
      V_efuse * I_branch ≤ V_bus * I_branch ∧
      V_efuse * I_branch ≤ G_e * sq V_bus)
```

**Formal Mathematical Statement:**
$$G_e - G_{\mathrm{series}} = \frac{G_e^2}{G_e + G_{\mathrm{load}}} \ge 0 \;\land\; 0 \le V_{\mathrm{efuse}} I_{\mathrm{branch}} \le V_{\mathrm{bus}} I_{\mathrm{branch}} = G_{\mathrm{series}} V_{\mathrm{bus}}^2 \le G_e V_{\mathrm{bus}}^2$$

- **How It Is Proved**: Solves series KVL ($V_{\mathrm{bus}} = V_{\mathrm{efuse}} + V_{\mathrm{load}}$) and Ohm's law ($I = G_e V_{\mathrm{efuse}} = G_{\mathrm{load}} V_{\mathrm{load}}$), proves $G_{\mathrm{series}} = \frac{G_e G_{\mathrm{load}}}{G_e + G_{\mathrm{load}}} \le G_e$ via non-negativity of $G_e^2/(G_e + G_{\mathrm{load}})$, and bounds eFuse die heating $V_{\mathrm{efuse}} I \le V_{\mathrm{bus}} I \le G_e V_{\mathrm{bus}}^2$.
- **Practical Hardware Implications**: **Worst-Case Fault Reduction Theorem**: Proves that a **$0\,\Omega$ dead short circuit** ($G_{\mathrm{load}} \to \infty$, where $P_{\mathrm{diss}} = G_{\mathrm{efuse}}(T) V_{\mathrm{bus}}^2$) strictly upper-bounds eFuse die heating over *every* resistive brownout or partial overload $G_{\mathrm{load}} \ge 0$ (even the maximum-power-transfer point $G_{\mathrm{load}} = G_e$, which dissipates only $\frac{1}{4} G_e V_{\mathrm{bus}}^2$ in the eFuse!). Thus certifying survival under a $0\,\Omega$ dead short automatically certifies survival under **all passive fault impedances**!

### 5.51 `m52_backward_euler_ambient_identity` (Constructive Electro-Thermal / Algebraic Helper Theorem, Lines `44703–44725`)

**Exact Lean 4 Signature:**
```lean
theorem m52_backward_euler_ambient_identity
    (C_th K_th T_amb T0 T1 dt P_diss : F)
    (h_evol : C_th * (T1 - T0) = dt * (P_diss - K_th * (T1 - T_amb))) :
    (C_th + dt * K_th) * (T1 - T_amb) = C_th * (T0 - T_amb) + dt * P_diss
```

**Formal Mathematical Statement:**
$$C_{\mathrm{th}}(T_1 - T_0) = \Delta t\big(P_{\mathrm{diss}} - K_{\mathrm{th}}(T_1 - T_{\mathrm{amb}})\big) \implies (C_{\mathrm{th}} + \Delta t K_{\mathrm{th}})(T_1 - T_{\mathrm{amb}}) = C_{\mathrm{th}}(T_0 - T_{\mathrm{amb}}) + \Delta t P_{\mathrm{diss}}$$

- **How It Is Proved**: Writes $T_1 - T_0 = (T_1 - T_{\mathrm{amb}}) - (T_0 - T_{\mathrm{amb}})$ and regroups $(C_{\mathrm{th}} + \Delta t K_{\mathrm{th}})(T_1 - T_{\mathrm{amb}})$ on the left.
- **Practical Hardware Implications**: Proves unconditional lower-bound positivity $T_1 \ge T_{\mathrm{amb}}$ whenever $T_0 \ge T_{\mathrm{amb}}$ and $P_{\mathrm{diss}} \ge 0$.

### 5.52 `m52_backward_euler_cutoff_margin_identity` (Constructive Electro-Thermal / Algebraic Helper Theorem, Lines `44730–44772`)

**Exact Lean 4 Signature:**
```lean
theorem m52_backward_euler_cutoff_margin_identity
    (C_th K_th T_amb T_cutoff T0 T1 dt P_diss : F)
    (h_evol : C_th * (T1 - T0) = dt * (P_diss - K_th * (T1 - T_amb))) :
    (C_th + dt * K_th) * (T_cutoff - T1) + dt * P_diss =
      C_th * (T_cutoff - T0) + dt * (K_th * (T_cutoff - T_amb))
```

**Formal Mathematical Statement:**
$$C_{\mathrm{th}}(T_1 - T_0) = \Delta t\big(P_{\mathrm{diss}} - K_{\mathrm{th}}(T_1 - T_{\mathrm{amb}})\big) \implies (C_{\mathrm{th}} + \Delta t K_{\mathrm{th}})(T_{\mathrm{cutoff}} - T_1) + \Delta t P_{\mathrm{diss}} = C_{\mathrm{th}}(T_{\mathrm{cutoff}} - T_0) + \Delta t K_{\mathrm{th}}(T_{\mathrm{cutoff}} - T_{\mathrm{amb}})$$

- **How It Is Proved**: Rewrites $T_1 - T_0 = (T_{\mathrm{cutoff}} - T_0) - (T_{\mathrm{cutoff}} - T_1)$ and $T_1 - T_{\mathrm{amb}} = (T_{\mathrm{cutoff}} - T_{\mathrm{amb}}) - (T_{\mathrm{cutoff}} - T_1)$ in a 38-line exact `calc` identity.
- **Practical Hardware Implications**: Crucial algebraic barrier identity: expresses the remaining safety margin $(T_{\mathrm{cutoff}} - T_1)$ directly in terms of initial margin $(T_{\mathrm{cutoff}} - T_0) \ge 0$ plus positive ambient heat-sink pull $\Delta t K_{\mathrm{th}}(T_{\mathrm{cutoff}} - T_{\mathrm{amb}}) > 0$!

### 5.53 `m52_efuseConductance_le_linear_envelope` (Constructive Electro-Thermal / Algebraic Helper Theorem, Lines `44776–44790`)

**Exact Lean 4 Signature:**
```lean
theorem m52_efuseConductance_le_linear_envelope
    (p : m52_FoldbackEFuseParams F) {T : F}
    (h_low : p.T_amb ≤ T) (h_high : T ≤ p.T_cutoff) :
    m52_efuseConductance p T ≤ (p.G_nom * (p.T_cutoff - T)) / (p.T_cutoff - p.T_amb)
```

**Formal Mathematical Statement:**
$$T_{\mathrm{amb}} \le T \le T_{\mathrm{cutoff}} \implies G_{\mathrm{efuse}}(T) \le \frac{G_{\mathrm{nom}}(T_{\mathrm{cutoff}} - T)}{T_{\mathrm{cutoff}} - T_{\mathrm{amb}}}$$

- **How It Is Proved**: Uses `m52_efuseDenom_ge_deltaTMax` ($\Delta T_{\max} \le \mathrm{efuseDenom}(T)$) and non-negativity of $G_{\mathrm{nom}}(T_{\mathrm{cutoff}} - T)$ via `m52_div_le_iff_of_pos`.
- **Practical Hardware Implications**: Bounds hyperbolic PTC/NTC conductance for any $\beta_{\mathrm{fb}} \ge 0$ by the linear $\beta_{\mathrm{fb}} = 0$ envelope proportional to $(T_{\mathrm{cutoff}} - T)$.

### 5.54 `invented_efuse_dead_short_strict_temperature_ceiling` (Flagship Hardware Invention Theorem, Lines `44808–44909`)

**Exact Lean 4 Signature:**
```lean
theorem invented_efuse_dead_short_strict_temperature_ceiling
    (p : m52_FoldbackEFuseParams F)
    (V_bus dt T0 T1 G_chan1 P_diss1 : F)
    (hdt : (0 : F) < dt)
    (hT0_low : p.T_amb ≤ T0)
    (hT0_high : T0 ≤ p.T_cutoff)
    (h_pinch : m52_IsPinchoffChannelConductance p T1 G_chan1)
    (hP_nn : (0 : F) ≤ P_diss1)
    (hP_bound : P_diss1 ≤ G_chan1 * sq V_bus)
    (h_evol : p.C_th * (T1 - T0) = dt * (P_diss1 - p.K_th * (T1 - p.T_amb))) :
    p.T_amb ≤ T1 ∧
    T1 < p.T_cutoff ∧
    p.C_th * (p.T_cutoff - T0) + dt * (p.K_th * (p.T_cutoff - p.T_amb)) ≤
      (p.C_th + dt * (p.K_th + (p.G_nom * sq V_bus) / (p.T_cutoff - p.T_amb))) *
        (p.T_cutoff - T1)
```

**Formal Mathematical Statement:**
$$T_{\mathrm{amb}} \le T_0 \le T_{\mathrm{cutoff}} \;\land\; P_{\mathrm{diss},1} \le G_{\mathrm{chan}}(T_1) V_{\mathrm{bus}}^2 \implies T_{\mathrm{amb}} \le T_1 < T_{\mathrm{cutoff}} \;\land\; C_{\mathrm{th}}(T_{\mathrm{cutoff}} - T_0) + \Delta t K_{\mathrm{th}}\Delta T_{\max} \le \left(C_{\mathrm{th}} + \Delta t K_{\mathrm{th}} + \frac{\Delta t G_{\mathrm{nom}} V_{\mathrm{bus}}^2}{\Delta T_{\max}}\right)(T_{\mathrm{cutoff}} - T_1)$$

- **How It Is Proved**: Proves $T_1 < T_{\mathrm{cutoff}}$ by contradiction: if $T_1 \ge T_{\mathrm{cutoff}}$, pinchoff forces $G_{\mathrm{chan}}(T_1) = 0 \implies P_{\mathrm{diss},1} = 0$, making the LHS of `m52_backward_euler_cutoff_margin_identity` $\le 0$ while the RHS is strictly positive ($> 0$)! Then substitutes `m52_efuseConductance_le_linear_envelope` on $T_1 < T_{\mathrm{cutoff}}$ to derive the quantitative safety-margin lower bound.
- **Practical Hardware Implications**: **Flagship Unconditional Hard SOA Ceiling (`Theorem 52.4`)**: Under a $0\,\Omega$ dead short across **any arbitrarily large bus voltage $V_{\mathrm{bus}}$** ($12\text{ V}$, $48\text{ V}$, $400\text{ V}$, $800\text{ V}$!), die temperature $T_1$ **can never reach or cross $T_{\mathrm{cutoff}}$**! Setting $T_{\mathrm{cutoff}} = 145\,^\circ\text{C} < T_{\max,\mathrm{Si}} = 175\,^\circ\text{C}$ makes thermal runaway physically impossible.

### 5.55 `m52_midpoint_cutoff_margin_identity` (Constructive Electro-Thermal / Algebraic Helper Theorem, Lines `44914–44944`)

**Exact Lean 4 Signature:**
```lean
theorem m52_midpoint_cutoff_margin_identity
    (C_th K_th T_amb T_cutoff T0 T1 dt P_mid : F)
    (h_evol : C_th * (T1 - T0) = dt * (P_mid - K_th * (((T0 + T1) / 2) - T_amb))) :
    ((2 : F) * C_th + dt * K_th) * (T_cutoff - ((T0 + T1) / 2)) + dt * P_mid =
      ((2 : F) * C_th) * (T_cutoff - T0) + dt * (K_th * (T_cutoff - T_amb))
```

**Formal Mathematical Statement:**
$$C_{\mathrm{th}}(T_1 - T_0) = \Delta t\left(P_{\mathrm{mid}} - K_{\mathrm{th}}\left(\frac{T_0 + T_1}{2} - T_{\mathrm{amb}}\right)\right) \implies (2 C_{\mathrm{th}} + \Delta t K_{\mathrm{th}})\left(T_{\mathrm{cutoff}} - \frac{T_0 + T_1}{2}\right) + \Delta t P_{\mathrm{mid}} = 2 C_{\mathrm{th}}(T_{\mathrm{cutoff}} - T_0) + \Delta t K_{\mathrm{th}}(T_{\mathrm{cutoff}} - T_{\mathrm{amb}})$$

- **How It Is Proved**: Rewrites $T_1 - T_0 = 2(T_{\mathrm{mid}} - T_0)$ so the implicit-midpoint thermal step maps identically onto `m52_backward_euler_cutoff_margin_identity` with effective heat capacity $2 C_{\mathrm{th}}$.
- **Practical Hardware Implications**: Extends the exact thermal cutoff barrier from Backward Euler to symplectic Implicit Midpoint integration.

### 5.56 `invented_efuse_midpoint_soa_ceiling_and_multi_step_invariance` (Flagship Hardware Invention Theorem, Lines `44953–45020`)

**Exact Lean 4 Signature:**
```lean
theorem invented_efuse_midpoint_soa_ceiling_and_multi_step_invariance
    (p : m52_FoldbackEFuseParams F) :
    (∀ V_bus dt T0 T1 G_mid P_mid : F,
      (0 : F) < dt →
      T0 ≤ p.T_cutoff →
      m52_IsPinchoffChannelConductance p ((T0 + T1) / 2) G_mid →
      (0 : F) ≤ P_mid →
      P_mid ≤ G_mid * sq V_bus →
      p.C_th * (T1 - T0) = dt * (P_mid - p.K_th * (((T0 + T1) / 2) - p.T_amb)) →
      (T0 + T1) / 2 < p.T_cutoff) ∧
    (∀ (N : Nat) (T G_chan P_diss dt V_bus : Nat → F),
      p.T_amb ≤ T 0 →
      T 0 < p.T_cutoff →
      (∀ k : Nat, (0 : F) < dt k) →
      (∀ k : Nat, m52_IsPinchoffChannelConductance p (T (k + 1)) (G_chan (k + 1))) →
      (∀ k : Nat, (0 : F) ≤ P_diss (k + 1)) →
      (∀ k : Nat, P_diss (k + 1) ≤ G_chan (k + 1) * sq (V_bus k)) →
      (∀ k : Nat,
        p.C_th * (T (k + 1) - T k) =
          dt k * (P_diss (k + 1) - p.K_th * (T (k + 1) - p.T_amb))) →
      p.T_amb ≤ T N ∧ T N < p.T_cutoff)
```

**Formal Mathematical Statement:**
$$\left(\frac{T_0 + T_1}{2} < T_{\mathrm{cutoff}}\right) \;\land\; \Big(\forall N \in \mathbb{N},\; T_{\mathrm{amb}} \le T(0) < T_{\mathrm{cutoff}} \implies T_{\mathrm{amb}} \le T(N) < T_{\mathrm{cutoff}}\Big)$$

- **How It Is Proved**: Part 1 applies `m52_midpoint_cutoff_margin_identity` by contradiction if $T_{\mathrm{mid}} \ge T_{\mathrm{cutoff}}$ ($G_{\mathrm{mid}} = 0 \implies P_{\mathrm{mid}} = 0$); Part 2 inducts over arbitrary $N$-step variable-time-step, variable-bus-voltage fault waveforms $V_{\mathrm{bus}}(k)$ using `invented_efuse_dead_short_strict_temperature_ceiling`.
- **Practical Hardware Implications**: Certifies infinite-horizon SOA invariance: across **any** multi-step fault duration $N \to \infty$, **any** variable time steps $\Delta t_k > 0$, and **any** surging/ringing bus voltage waveform $V_{\mathrm{bus}}(k)$, junction temperature remains strictly trapped inside $[T_{\mathrm{amb}}, T_{\mathrm{cutoff}})$.

### 5.57 `m52_equilibrium_quadratic_form` (Constructive Electro-Thermal / Algebraic Helper Theorem, Lines `45041–45093`)

**Exact Lean 4 Signature:**
```lean
theorem m52_equilibrium_quadratic_form
    (p : m52_FoldbackEFuseParams F) {V_bus T_eq : F}
    (heq : m52_IsDeadShortEquilibrium p V_bus T_eq) :
    p.K_th * p.beta_fb * sq (T_eq - p.T_amb) +
      (p.K_th * (p.T_cutoff - p.T_amb) + p.G_nom * sq V_bus) * (T_eq - p.T_amb) =
    p.G_nom * (p.T_cutoff - p.T_amb) * sq V_bus
```

**Formal Mathematical Statement:**
$$\mathrm{IsDeadShortEquilibrium}(p, V_{\mathrm{bus}}, T_{\mathrm{eq}}) \implies K_{\mathrm{th}}\beta_{\mathrm{fb}}(T_{\mathrm{eq}} - T_{\mathrm{amb}})^2 + \big(K_{\mathrm{th}}\Delta T_{\max} + G_{\mathrm{nom}} V_{\mathrm{bus}}^2\big)(T_{\mathrm{eq}} - T_{\mathrm{amb}}) = G_{\mathrm{nom}}\Delta T_{\max} V_{\mathrm{bus}}^2$$

- **How It Is Proved**: Multiplies the equilibrium balance $\frac{G_{\mathrm{nom}}(T_{\mathrm{cutoff}} - T_{\mathrm{eq}})}{\Delta T_{\max} + \beta_{\mathrm{fb}} u} V_{\mathrm{bus}}^2 = K_{\mathrm{th}} u$ (with $u = T_{\mathrm{eq}} - T_{\mathrm{amb}}$) by $\mathrm{efuseDenom}(T_{\mathrm{eq}}) > 0$ and collects quadratic and linear powers of $u$.
- **Practical Hardware Implications**: Exact quadratic electro-thermal state equation governing the steady-state dead-short operating point of the PTC/NTC foldback eFuse.

### 5.58 `invented_efuse_linear_foldback_closed_form_equilibrium` (Flagship Hardware Invention Theorem, Lines `45103–45188`)

**Exact Lean 4 Signature:**
```lean
theorem invented_efuse_linear_foldback_closed_form_equilibrium
    (p : m52_FoldbackEFuseParams F) (V_bus : F)
    (hb0 : p.beta_fb = 0) (hV : (0 : F) < V_bus) :
    let T_eq := m52_linearFoldbackEquilibriumTemp p V_bus
    let D := p.K_th * (p.T_cutoff - p.T_amb) + p.G_nom * sq V_bus
    m52_IsDeadShortEquilibrium p V_bus T_eq ∧
    (p.T_amb < T_eq ∧ T_eq < p.T_cutoff) ∧
    (p.T_cutoff - T_eq = (p.K_th * sq (p.T_cutoff - p.T_amb)) / D) ∧
    (m52_efuseConductance p T_eq * sq V_bus =
      (p.K_th * (p.T_cutoff - p.T_amb) * (p.G_nom * sq V_bus)) / D ∧
     m52_efuseConductance p T_eq * sq V_bus < p.K_th * (p.T_cutoff - p.T_amb))
```

**Formal Mathematical Statement:**
$$\beta_{\mathrm{fb}} = 0,\; V_{\mathrm{bus}} > 0 \implies T_{\mathrm{eq}} = T_{\mathrm{amb}} + \frac{G_{\mathrm{nom}} V_{\mathrm{bus}}^2 \Delta T_{\max}}{K_{\mathrm{th}}\Delta T_{\max} + G_{\mathrm{nom}} V_{\mathrm{bus}}^2} \in (T_{\mathrm{amb}}, T_{\mathrm{cutoff}}) \;\land\; P_{\mathrm{eq}} = \frac{K_{\mathrm{th}}\Delta T_{\max} \cdot G_{\mathrm{nom}} V_{\mathrm{bus}}^2}{K_{\mathrm{th}}\Delta T_{\max} + G_{\mathrm{nom}} V_{\mathrm{bus}}^2} < K_{\mathrm{th}}\Delta T_{\max}$$

- **How It Is Proved**: When $\beta_{\mathrm{fb}} = 0$, the quadratic term vanishes, leaving an exact rational closed-form solution in $\mathbb{F}$ (requiring zero square roots!), which is substituted directly into `m52_IsDeadShortEquilibrium` to verify strict interior bounds and parallel-sum power clamping.
- **Practical Hardware Implications**: Notice the elegant parallel-harmonic structure of steady-state fault dissipation $P_{\mathrm{eq}} = (P_{\mathrm{sink,max}}^{-1} + P_{\mathrm{unclamped}}^{-1})^{-1}$: regardless of how gigantic $G_{\mathrm{nom}} V_{\mathrm{bus}}^2$ is ($10\,\text{kW}$ bolted short!), steady-state eFuse dissipation **clamps strictly below $K_{\mathrm{th}}(T_{\mathrm{cutoff}} - T_{\mathrm{amb}})$** (e.g., $< 60\text{ W}$ package rating)!

### 5.59 `invented_efuse_dead_short_equilibrium_and_power_clamp` (Flagship Hardware Invention Theorem, Lines `45206–45408`)

**Exact Lean 4 Signature:**
```lean
theorem invented_efuse_dead_short_equilibrium_and_power_clamp
    (p : m52_FoldbackEFuseParams F) (V_bus : F) (hV : (0 : F) < V_bus) :
    (∀ T_eq : F, m52_IsDeadShortEquilibrium p V_bus T_eq →
      p.T_amb < T_eq ∧
      T_eq < p.T_cutoff ∧
      m52_efuseConductance p T_eq * sq V_bus < p.K_th * (p.T_cutoff - p.T_amb)) ∧
    (∀ T_eq1 T_eq2 : F,
      m52_IsDeadShortEquilibrium p V_bus T_eq1 →
      m52_IsDeadShortEquilibrium p V_bus T_eq2 →
      T_eq1 = T_eq2) ∧
    (∀ (p2 : m52_FoldbackEFuseParams F) (T_eq1 T_eq2 : F),
      p2.T_amb = p.T_amb →
      p2.T_cutoff = p.T_cutoff →
      p2.G_nom = p.G_nom →
      p2.K_th = p.K_th →
      p.beta_fb < p2.beta_fb →
      m52_IsDeadShortEquilibrium p V_bus T_eq1 →
      m52_IsDeadShortEquilibrium p2 V_bus T_eq2 →
      T_eq2 < T_eq1 ∧
      m52_efuseConductance p2 T_eq2 * sq V_bus < m52_efuseConductance p T_eq1 * sq V_bus ∧
      m52_efuseConductance p2 T_eq2 * V_bus < m52_efuseConductance p T_eq1 * V_bus)
```

**Formal Mathematical Statement:**
$$\big(T_{\mathrm{amb}} < T_{\mathrm{eq}} < T_{\mathrm{cutoff}} \;\land\; P_{\mathrm{eq}} < K_{\mathrm{th}}\Delta T_{\max}\big) \;\land\; (T_{\mathrm{eq},1} = T_{\mathrm{eq},2}) \;\land\; \big(\beta_{\mathrm{fb},1} < \beta_{\mathrm{fb},2} \implies T_{\mathrm{eq},2} < T_{\mathrm{eq},1} \;\land\; P_{\mathrm{eq},2} < P_{\mathrm{eq},1} \;\land\; I_{\mathrm{fault},2} < I_{\mathrm{fault},1}\big)$$

- **How It Is Proved**: Rules out boundary endpoints $T_{\mathrm{amb}}$ ($G_{\mathrm{nom}} V_{\mathrm{bus}}^2 > 0 \neq 0$) and $T_{\mathrm{cutoff}}$ ($0 \neq K_{\mathrm{th}}\Delta T_{\max} > 0$), proves uniqueness from opposing strict monotonicity of $G_{\mathrm{efuse}}(T)V_{\mathrm{bus}}^2$ vs $K_{\mathrm{th}}(T - T_{\mathrm{amb}})$, and subtracts `m52_equilibrium_quadratic_form` across $\beta_1 < \beta_2$ to prove strict reduction in equilibrium temperature, power, and fault current.
- **Practical Hardware Implications**: Certifies three essential engineering guarantees for arbitrary $\beta_{\mathrm{fb}} \ge 0$: (1) unique oscillation-free DC fault equilibrium, (2) hard package power ceiling $P_{\mathrm{eq}} < K_{\mathrm{th}}\Delta T_{\max}$, and (3) increasing NTC foldback gain $\beta_{\mathrm{fb}}$ simultaneously lowers fault die temperature, fault heat load, and sustained fault current!

### 5.60 `invented_efuse_nominal_insertion_loss_vs_fault_blocking_ratio` (Flagship Hardware Invention Theorem, Lines `45432–45665`)

**Exact Lean 4 Signature:**
```lean
theorem invented_efuse_nominal_insertion_loss_vs_fault_blocking_ratio
    (p : m52_FoldbackEFuseParams F) :
    (∀ T_nom I_nom eps : F,
      p.T_amb ≤ T_nom →
      T_nom < p.T_cutoff →
      (0 : F) ≤ I_nom →
      (0 : F) ≤ eps →
      T_nom - p.T_amb ≤ eps * (p.T_cutoff - T_nom) →
      m52_nominalInsertionDrop p T_nom I_nom =
        (I_nom / p.G_nom) *
          ((1 : F) + (((1 : F) + p.beta_fb) * (T_nom - p.T_amb)) / (p.T_cutoff - T_nom)) ∧
      m52_nominalInsertionDrop p T_nom I_nom ≤
        (I_nom / p.G_nom) * ((1 : F) + ((1 : F) + p.beta_fb) * eps)) ∧
    (∀ V_bus T_eq : F,
      (0 : F) < V_bus →
      m52_IsDeadShortEquilibrium p V_bus T_eq →
      let d := p.T_cutoff - p.T_amb
      let I_fault_ss := m52_efuseConductance p T_eq * V_bus
      (p.K_th * d) / V_bus -
        (sq p.K_th * ((1 : F) + p.beta_fb) * sq d) / (p.G_nom * (V_bus * sq V_bus)) <
          I_fault_ss ∧
      I_fault_ss < (p.K_th * d) / V_bus ∧
      (p.G_nom * sq V_bus) / (p.K_th * d) < (p.G_nom * V_bus) / I_fault_ss)
```

**Formal Mathematical Statement:**
$$V_{\mathrm{drop,nom}} \le \frac{I_{\mathrm{nom}}}{G_{\mathrm{nom}}}\big(1 + (1 + \beta_{\mathrm{fb}})\varepsilon\big) \;\land\; \frac{K_{\mathrm{th}}\Delta T_{\max}}{V_{\mathrm{bus}}} - \frac{K_{\mathrm{th}}^2(1 + \beta_{\mathrm{fb}})\Delta T_{\max}^2}{G_{\mathrm{nom}} V_{\mathrm{bus}}^3} < I_{\mathrm{fault,ss}} < \frac{K_{\mathrm{th}}\Delta T_{\max}}{V_{\mathrm{bus}}} \;\land\; \frac{R_{\mathrm{fault,eq}}}{R_{\mathrm{nom}}} > \frac{G_{\mathrm{nom}} V_{\mathrm{bus}}^2}{K_{\mathrm{th}}\Delta T_{\max}}$$

- **How It Is Proved**: Expands `m52_nominalInsertionDrop` via `m52_one_div_div` to prove low nominal voltage drop when $T_{\mathrm{nom}} - T_{\mathrm{amb}} \le \varepsilon(T_{\mathrm{cutoff}} - T_{\mathrm{nom}})$, then uses `m52_IsDeadShortEquilibrium` to sandwich steady-state short-circuit current tightly below $K_{\mathrm{th}}\Delta T_{\max}/V_{\mathrm{bus}}$ with $O(1/V_{\mathrm{bus}}^3)$ lower error and derives the fault-to-nominal resistance ratio.
- **Practical Hardware Implications**: Resolves the fundamental breaker trade-off: at nominal load ($
arepsilon \ll 1$), insertion loss stays within a few percent of ideal $R_{\mathrm{DS(on),nom}}$ ($\sim\text{m}\Omega$), yet under a bolted short across $V_{\mathrm{bus}} = 48\text{ V}$ ($G_{\mathrm{nom}} = 100\text{ S}$, $K_{\mathrm{th}}\Delta T_{\max} = 50\text{ W}$), effective resistance jumps automatically by **$> 4{,}600\times$**!

### 5.61 `invented_efuse_negative_differential_fault_current_foldback` (Flagship Hardware Invention Theorem, Lines `45676–45894`)

**Exact Lean 4 Signature:**
```lean
theorem invented_efuse_negative_differential_fault_current_foldback
    (p : m52_FoldbackEFuseParams F)
    (V1 V2 T_eq1 T_eq2 : F)
    (hV1 : (0 : F) < V1) (hV12 : V1 < V2)
    (heq1 : m52_IsDeadShortEquilibrium p V1 T_eq1)
    (heq2 : m52_IsDeadShortEquilibrium p V2 T_eq2) :
    T_eq1 < T_eq2 ∧
    sq (m52_efuseConductance p T_eq1 * V1) =
      (p.K_th * p.G_nom * (T_eq1 - p.T_amb) * (p.T_cutoff - T_eq1)) / m52_efuseDenom p T_eq1 ∧
    (p.T_cutoff - p.T_amb < (T_eq1 - p.T_amb) + (T_eq2 - p.T_amb) →
      m52_efuseConductance p T_eq2 * V2 < m52_efuseConductance p T_eq1 * V1)
```

**Formal Mathematical Statement:**
$$0 < V_1 < V_2 \implies T_{\mathrm{eq},1} < T_{\mathrm{eq},2} \;\land\; I_{\mathrm{fault}}(V_1)^2 = \frac{K_{\mathrm{th}} G_{\mathrm{nom}}(T_{\mathrm{eq},1} - T_{\mathrm{amb}})(T_{\mathrm{cutoff}} - T_{\mathrm{eq},1})}{\mathrm{efuseDenom}(T_{\mathrm{eq},1})} \;\land\; \Big(\Delta T_{\max} < (T_{\mathrm{eq},1} - T_{\mathrm{amb}}) + (T_{\mathrm{eq},2} - T_{\mathrm{amb}}) \implies I_{\mathrm{fault}}(V_2) < I_{\mathrm{fault}}(V_1)\Big)$$

- **How It Is Proved**: Proves $T_{\mathrm{eq},1} < T_{\mathrm{eq},2}$ as $V_1 < V_2$, multiplies $G_{\mathrm{efuse}}(T_{\mathrm{eq}}) V^2 = K_{\mathrm{th}}(T_{\mathrm{eq}} - T_{\mathrm{amb}})$ by $G_{\mathrm{efuse}}(T_{\mathrm{eq}})$ to eliminate $V^2$ and express $I_{\mathrm{fault}}^2$ purely as a function of $T_{\mathrm{eq}}$, then applies the cubic factorization `m52_poly_sq_current_diff` to prove $I_{\mathrm{fault}}(V_2)^2 < I_{\mathrm{fault}}(V_1)^2$ once average equilibrium temperature crosses the midpoint $(T_{\mathrm{amb}} + T_{\mathrm{cutoff}})/2$!
- **Practical Hardware Implications**: **True Negative Differential Resistance Foldback**: Proves that above the thermal half-way point, a **harder higher-voltage fault ($V_2 > V_1$) passes strictly LESS current ($I_{\mathrm{fault}}(V_2) < I_{\mathrm{fault}}(V_1)$)** along a $1/V_{\mathrm{bus}}$ constant-power hyperbola—extinguishing fault arcs without latching off or requiring MCU intervention.

### 5.62 `invented_efuse_first_second_law_and_autonomous_recovery` (Flagship Hardware Invention Theorem, Lines `45925–46062`)

**Exact Lean 4 Signature:**
```lean
theorem invented_efuse_first_second_law_and_autonomous_recovery
    (p : m52_FoldbackEFuseParams F) :
    (∀ T0 T1 T_ln dt Q_diss : F,
      p.C_th * (T1 - T0) = Q_diss - dt * (p.K_th * (T_ln - p.T_amb)) →
      (uThermal p.C_th T1 p.T_amb - uThermal p.C_th T0 p.T_amb) +
        qSinkStep dt p.K_th T_ln p.T_amb = Q_diss) ∧
    (∀ (K : Nat) (T T_ln dt Q_diss : Nat → F),
      (∀ k : Nat,
        p.C_th * (T (k + 1) - T k) =
          Q_diss k - dt k * (p.K_th * (T_ln k - p.T_amb))) →
      (uThermal p.C_th (T K) p.T_amb - uThermal p.C_th (T 0) p.T_amb) +
        cumTrajectorySum (fun k => qSinkStep (dt k) p.K_th (T_ln k) p.T_amb) K =
      cumTrajectorySum Q_diss K) ∧
    (∀ T0 T1 T_ln dt Q_diss : F,
      (0 : F) < T_ln →
      (0 : F) ≤ dt →
      (0 : F) ≤ Q_diss →
      p.C_th * (T1 - T0) = Q_diss - dt * (p.K_th * (T_ln - p.T_amb)) →
      dSUniverseStep p.C_th T0 T1 T_ln dt p.K_th p.T_amb =
        Q_diss / T_ln + (dt * p.K_th * sq (T_ln - p.T_amb)) / (T_ln * p.T_amb) ∧
      (0 : F) ≤ dSUniverseStep p.C_th T0 T1 T_ln dt p.K_th p.T_amb) ∧
    (∀ dt T0 T1 : F,
      (0 : F) < dt →
      p.C_th * (T1 - T0) = dt * ((0 : F) - p.K_th * (T1 - p.T_amb)) →
      ((0 : F) < m52_cooldownFactor p dt ∧ m52_cooldownFactor p dt < 1) ∧
      (T1 - p.T_amb = m52_cooldownFactor p dt * (T0 - p.T_amb)) ∧
      (p.T_amb < T0 →
        p.T_amb < T1 ∧ T1 < T0 ∧
        m52_efuseConductance p T0 < m52_efuseConductance p T1)) ∧
    (∀ (K : Nat) (dt : F) (T : Nat → F),
      (0 : F) < dt →
      (∀ k : Nat,
        p.C_th * (T (k + 1) - T k) = dt * ((0 : F) - p.K_th * (T (k + 1) - p.T_amb))) →
      T K - p.T_amb = m52_pow (m52_cooldownFactor p dt) K * (T 0 - p.T_amb))
```

**Formal Mathematical Statement:**
$$\Delta U_{\mathrm{th}} + Q_{\mathrm{sink}} = Q_{\mathrm{diss}} \;\land\; \Delta S_{\mathrm{univ}} = \frac{Q_{\mathrm{diss}}}{T_{\mathrm{ln}}} + \frac{\Delta t K_{\mathrm{th}}(T_{\mathrm{ln}} - T_{\mathrm{amb}})^2}{T_{\mathrm{ln}} T_{\mathrm{amb}}} \ge 0 \;\land\; \Big(P_{\mathrm{diss}} = 0 \implies T(K) - T_{\mathrm{amb}} = \rho^K (T(0) - T_{\mathrm{amb}}),\; \rho = \frac{C_{\mathrm{th}}}{C_{\mathrm{th}} + \Delta t K_{\mathrm{th}}} \in (0, 1)\Big)$$

- **How It Is Proved**: Verifies single-step and $K$-step First-Law thermal energy conservation (`uThermal`, `qSinkStep`), expands universal entropy generation `dSUniverseStep` into two manifestly non-negative terms ($\ge 0$ by `m52_div_nonneg` and `sq_nonneg`), proves $0 < \rho < 1$ and conductance recovery $G_{\mathrm{efuse}}(T_0) < G_{\mathrm{efuse}}(T_1)$ upon fault removal, and inducts on $K$ for exact $\rho^K$ geometric cool-down.
- **Practical Hardware Implications**: Completes the thermodynamic lifecycle of the self-protecting solid-state breaker: every transient fault obeys the First and Clausius Second Laws of Thermodynamics ($\Delta S_{\mathrm{univ}} \ge 0$), and as soon as the short circuit clears ($P_{\mathrm{diss}} = 0$), the die cools geometrically at rate $\rho^K \to 0$ back to $T_{\mathrm{amb}}$, **autonomously restoring full low-$R_{\mathrm{DS(on)}}$ nominal conduction without human reset or firmware reboot**!