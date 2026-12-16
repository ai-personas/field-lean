# Module 41: Emergent Optoelectronic Photovoltaic $p$-$n$ Junctions, Dark Zero-Harvesting Passivity, Calculus-Free Bregman MPPT Global Uniqueness, & Photonic Carnot / Electroluminescent Cooling Bounds

## Visual Proof & Implication Series (Module 41)

### 1. Labeled Educational Infographic — Solar Bregman MPPT, Heaviside Distortionless Cable & Symplectic Bragg Bands (Modules 41, 43, 46)
![Module 41 Educational Infographic](../../graphics/infographic_06_heaviside_symplectic_solar_m41_m43_m46.jpg)

### 2. Three-Panel Quantitative Step-by-Step Proof & Implication Storyboard
![Module 41 3-Panel Visual Proof Storyboard](../../graphics/proof_series_m41.png)

### 3. Physical Domain & Hardware Architecture Plate
![Module 41 Physical Architecture Plate](../../graphics/m29_kelvin_clausius_demon_thermoelectric.jpg)

> **Lean 4.15.0 Module Source**: [`lean/modules/Module_41_Emergent_Optoelectronic_Photovoltaic_p_n_Junctio.lean`](../../lean/modules/Module_41_Emergent_Optoelectronic_Photovoltaic_p_n_Junctio.lean) (1,090 lines, **34 machine-verified theorems**, `0 sorryAx`, `0 Classical.choice`)

- **Source File**: `axiomatic_circuits.lean` (`Lines 28377–29466`)
- **Lean Section**: `OptoelectronicPhotovoltaicAndCarnotModule`
- **Algebraic Foundation**: Stock Lean 4.15.0 `OrderedField F` (zero Mathlib, zero calculus/derivatives, zero `Classical.choice` or `propext` beyond core Lean)
- **Declaration Inventory**: **40 declarations** — **0 `structure`s**, **6 `def`s**, **34 `theorem`s** (20 `m41_*` foundational `OrderedField` & homomorphism helpers + 14 `emergent_*` optoelectronic & thermodynamic theorems)

![Photovoltaic MPPT & Photonic Carnot Limit](../../graphics/fig_09_thermoelectric_photonic_carnot.jpg)

## 1. Intuitive Visual Walkthrough

An illuminated semiconductor $p$-$n$ junction is a **quantum-optoelectronic heat engine** driven out of thermal equilibrium by an incoming stream of solar photons. In the dark ($I_{\mathrm{ph}} = 0$), thermal carrier generation and drift-diffusion recombination balance at $v = 0$; applying any forward or reverse voltage $v \neq 0$ forces the diode and its parallel shunt conductance $G_{\mathrm{sh}} \ge 0$ to strictly *consume* electrical power ($P_{\mathrm{harv}}(v) = -\bigl(v\,i_D(v) + G_{\mathrm{sh}} v^2\bigr) < 0$). That **Dark Zero-Harvesting Passivity Theorem** (`emergent_dark_photodiode_zero_harvesting`) rules out Maxwell-demon thermal-noise rectification in isothermal diodes.

When light strikes the junction ($I_{\mathrm{ph}} > 0$), photogenerated carriers shift the terminal load current upward to $i_{\mathrm{load}}(v) = I_{\mathrm{ph}} - (i_D(v) + G_{\mathrm{sh}} v)$. Because $i_D(v)$ is strictly increasing and $G_{\mathrm{sh}} \ge 0$, $i_{\mathrm{load}}(v)$ is strictly decreasing with terminal voltage (`emergent_pv_load_current_strict_anti`), crossing zero at a strictly positive, globally unique open-circuit voltage $V_{\mathrm{oc}} > 0$ (`emergent_pv_voc_pos_and_unique`). Across the entire bias line $v \in F$, the exact same physical junction partitions cleanly into **three optoelectronic operating regimes** (`emergent_pv_active_power_quadrant_iff`):

1. **Reverse-Bias Photodetector Regime ($v < 0$)**: $i_{\mathrm{load}}(v) > I_{\mathrm{ph}} > 0$, so $P_{\mathrm{harv}}(v) = v\,i_{\mathrm{load}}(v) < 0$ (external reverse bias extracts photocarriers while dissipating electrical supply power).
2. **Active Solar Power-Harvesting Window ($0 < v < V_{\mathrm{oc}}$)**: Both $0 < v < V_{\mathrm{oc}}$ and $0 < i_{\mathrm{load}}(v) < I_{\mathrm{ph}}$ hold simultaneously, delivering strictly positive power $0 < P_{\mathrm{harv}}(v) < I_{\mathrm{ph}} V_{\mathrm{oc}}$ to the load. Because harvesting nonzero current requires $v < V_{\mathrm{oc}}$ while nonzero forward voltage already triggers nonzero internal recombination $i_D(v) > 0$, the dimensionless **Fill Factor** obeys $\mathrm{FF}(v) = P_{\mathrm{harv}}(v)/(I_{\mathrm{ph}} V_{\mathrm{oc}}) < 1$ universally (`emergent_pv_fill_factor_strictly_lt_one`).
3. **Above-$V_{\mathrm{oc}}$ Electroluminescent LED Regime ($v > V_{\mathrm{oc}}$)**: Forward diode injection overwhelms photocurrent ($i_{\mathrm{load}}(v) < 0$), so $P_{\mathrm{harv}}(v) < 0$ and external power drives radiative emission.

How do we prove that the **Maximum Power Point (MPPT)** inside $0 < v < V_{\mathrm{oc}}$ is globally unique *without derivatives or calculus* over an arbitrary `OrderedField F`? Module 41 discovers an exact **Bregman-Quadratic Power Deficit Identity** (`emergent_pv_mpp_bregman_quadratic_identity`): whenever a bias $v_{\mathrm{mpp}} > 0$ satisfies the **Incremental Conductance Law** $i_{\mathrm{load}}(v_{\mathrm{mpp}}) = v_{\mathrm{mpp}}(g_{D,\mathrm{tan}} + G_{\mathrm{sh}})$ for a supporting convex diode tangent $g_{D,\mathrm{tan}}$, the power gap against *any* other voltage $v \in F$ factors identically into:

$$P_{\mathrm{harv}}(v_{\mathrm{mpp}}) - P_{\mathrm{harv}}(v) \;=\; \underbrace{(g_{D,\mathrm{tan}} + G_{\mathrm{sh}})(v - v_{\mathrm{mpp}})^2}_{>\,0\text{ for }v \neq v_{\mathrm{mpp}}} \;+\; \underbrace{v\,\Bigl(\bigl(i_D(v) - i_D(v_{\mathrm{mpp}})\bigr) - (v - v_{\mathrm{mpp}})\,g_{D,\mathrm{tan}}\Bigr)}_{\ge\,0\text{ for all }v \ge 0\text{ by diode convexity}}$$

For $v \ge 0$ with $v \neq v_{\mathrm{mpp}}$, the first term is strictly positive and the second term is non-negative; for $v < 0$, $P_{\mathrm{harv}}(v) < 0 < P_{\mathrm{harv}}(v_{\mathrm{mpp}})$. Thus $v_{\mathrm{mpp}}$ is the **unique global maximum** across all $v \in F$ (`emergent_pv_mpp_incremental_conductance_bound`, `emergent_pv_mpp_global_uniqueness`, and specialized to Shockley junctions in `emergent_shockley_pv_mpp_global_maximum`).

Finally, Module 41 couples the electrical terminals to two thermal radiation reservoirs—the hot sun at $T_{\mathrm{sun}}$ and the cold cell lattice at $T_{\mathrm{cell}}$—via the **Photonic Gouy-Stodola Exergy Identity** (`emergent_photonic_carnot_gouy_stodola_identity`). Enforcing Second-Law entropy non-negativity $\mathrm{d}S_{\mathrm{opt}} \ge 0$ proves the **Shockley-Queisser / Ross-Landsberg Photonic Carnot Bound** (`emergent_photonic_carnot_voc_bound`):

$$q_e\,V_{\mathrm{oc}} \;\le\; \left(1 - \frac{T_{\mathrm{cell}}}{T_{\mathrm{sun}}}\right) E_{\mathrm{ph}} \;<\; E_{\mathrm{ph}}$$

showing why open-circuit voltage can *never* reach the bandgap voltage $E_{\mathrm{ph}}/q_e$ at any finite cell temperature $T_{\mathrm{cell}} > 0$, extending to multi-photon non-radiative EQE limits (`emergent_photonic_nonradiative_eqe_power_efficiency_bound`), and proving the **Weinstein-Berdahl Electroluminescent LED Optical-Refrigeration Carnot Bound** (`emergent_electroluminescent_led_cooling_carnot_bound`) where sub-bandgap photon emission $(1 - T_{\mathrm{cell}}/T_{\mathrm{hot}}) E_{\mathrm{ph}} \le q_e v < E_{\mathrm{ph}}$ pumps lattice heat $Q_{\mathrm{cool}} = E_{\mathrm{ph}}\,\mathrm{d}N_{\mathrm{emit}} - W_{\mathrm{elec}}$ with $\mathrm{COP} \le T_{\mathrm{cell}} / (T_{\mathrm{hot}} - T_{\mathrm{cell}})$.

```mermaid
flowchart TD
  Photons["Solar Photon Reservoir (T_sun, Photon Energy E_ph)"] -->|"Photocurrent I_ph"| Node["Illuminated p-n Junction: i_load(v) = I_ph - i_D(v) - G_sh * v"]
  Dark["Dark Case (I_ph = 0)"] -->|"Theorem 41.1: P_harv(v) <= 0"| Passivity["Strict Dark Passivity (P_harv(v) < 0 for all v != 0)"]
  Node -->|"v < 0 (Reverse Bias)"| PD["Photodetector Quadrant (P_harv < 0, i_load > I_ph)"]
  Node -->|"0 < v < V_oc (Active Window)"| PV["Active Solar Quadrant (0 < P_harv < I_ph * V_oc, Fill Factor FF < 1)"]
  Node -->|"v > V_oc (High Forward Bias)"| LED["Electroluminescent LED Quadrant (P_harv < 0, Photon Emission)"]
  PV -->|"Incremental Conductance: i_load = v_mpp * (g_D,tan + G_sh)"| Bregman["Bregman-Quadratic Identity (Theorems 41.6 - 41.10): Unique Global MPPT"]
  PV -->|"2nd Law Gouy-Stodola: dS_opt >= 0"| Carnot["Photonic Carnot Limit (Theorems 41.11 - 41.13): q_e * V_oc <= (1 - T_cell/T_sun) * E_ph < E_ph"]
  LED -->|"Sub-Bandgap Emission into T_hot > T_cell"| Cool["LED Optical Cooling (Theorem 41.14): Q_cool * (T_hot - T_cell) <= W_elec * T_cell"]
```

## 2. Structures & Definitions Reference

Module 41 defines **0 `structure`s** (reusing `IsDriftDiffusionDiode`, `BoltzmannExpLaw`, and `shockleyCurrent` from Module 8) and **6 `def`s** over `[OrderedField F]`:

### `def pvLoadCurrent` (`Lines 28387–28388`)

```lean
def pvLoadCurrent (i_D : F → F) (G_sh I_ph v : F) : F :=
  I_ph - (i_D v + G_sh * v)
```

**LaTeX Definition**:
$$i_{\mathrm{load}}(v) \;=\; I_{\mathrm{ph}} - \bigl(i_D(v) + G_{\mathrm{sh}}\,v\bigr)$$

**Physical Interpretation**: Net external terminal load current delivered out of the positive anode of an illuminated photovoltaic $p$-$n$ junction under forward bias $v$, combining photogenerated short-circuit current $I_{\mathrm{ph}}$ against dark drift-diffusion recombination current $i_D(v)$ and parallel shunt leakage $G_{\mathrm{sh}} v$ (active-generator sign convention).

### `def pvHarvestedPower` (`Lines 28393–28394`)

```lean
def pvHarvestedPower (i_D : F → F) (G_sh I_ph v : F) : F :=
  v * pvLoadCurrent i_D G_sh I_ph v
```

**LaTeX Definition**:
$$P_{\mathrm{harv}}(v) \;=\; v \cdot i_{\mathrm{load}}(v) \;=\; v\,\Bigl(I_{\mathrm{ph}} - \bigl(i_D(v) + G_{\mathrm{sh}}\,v\bigr)\Bigr)$$

**Physical Interpretation**: Instantaneous electrical power delivered by the photovoltaic cell to an external load at terminal voltage $v$. Strictly positive values correspond to active solar power harvesting; strictly negative values correspond to external electrical power injection (reverse-bias photodetector or above-$V_{\mathrm{oc}}$ electroluminescent LED operation).

### `def pvFillFactor` (`Lines 28399–28400`)

```lean
def pvFillFactor (i_D : F → F) (G_sh I_ph V_oc v : F) : F :=
  pvHarvestedPower i_D G_sh I_ph v / (I_ph * V_oc)
```

**LaTeX Definition**:
$$\mathrm{FF}(v) \;=\; \frac{P_{\mathrm{harv}}(v)}{I_{\mathrm{ph}}\,V_{\mathrm{oc}}}$$

**Physical Interpretation**: Dimensionless photovoltaic Fill Factor measuring the ratio of actual harvested electrical power at operating bias $v$ to the ideal open-circuit / short-circuit bounding power rectangle $I_{\mathrm{ph}} V_{\mathrm{oc}}$.

### `def shockleyTangentConductance` (`Lines 28405–28406`)

```lean
def shockleyTangentConductance (Is vt_inv : F) (exp : F → F) (v : F) : F :=
  Is * vt_inv * exp (v * vt_inv)
```

**LaTeX Definition**:
$$g_{D,\mathrm{tan}}(v) \;=\; I_s\,V_T^{-1}\,\exp\!\bigl(v\,V_T^{-1}\bigr)$$

**Physical Interpretation**: Supporting tangent (small-signal differential) conductance of a Shockley drift-diffusion $p$-$n$ junction $i_D(v) = I_s(\exp(v V_T^{-1}) - 1)$ at bias $v$, defined algebraically without limits or derivatives via the inverse thermal voltage $V_T^{-1} = q_e / (\eta k_B T_{\mathrm{cell}})$.

### `def pvOptoCellHeat` (`Lines 28412–28413`)

```lean
def pvOptoCellHeat (E_ph q_e v dN Q_nonrad : F) : F :=
  (E_ph - q_e * v) * dN + Q_nonrad
```

**LaTeX Definition**:
$$Q_{\mathrm{cell}} \;=\; (E_{\mathrm{ph}} - q_e\,v)\,\mathrm{d}N + Q_{\mathrm{nonrad}}$$

**Physical Interpretation**: Total heat rejected into the solar-cell lattice thermal bath at temperature $T_{\mathrm{cell}}$ during net absorption of $\mathrm{d}N$ photons of energy $E_{\mathrm{ph}}$, summing hot-carrier sub-bandgap/voltage thermalization $(E_{\mathrm{ph}} - q_e v)\,\mathrm{d}N$ and non-radiative (SRH/Auger) recombination heat $Q_{\mathrm{nonrad}}$.

### `def pvOptoEntropyProd` (`Lines 28418–28419`)

```lean
def pvOptoEntropyProd (E_ph q_e v dN Q_nonrad T_cell T_sun : F) : F :=
  pvOptoCellHeat E_ph q_e v dN Q_nonrad / T_cell - (E_ph * dN) / T_sun
```

**LaTeX Definition**:
$$\mathrm{d}S_{\mathrm{opt}} \;=\; \frac{Q_{\mathrm{cell}}}{T_{\mathrm{cell}}} - \frac{E_{\mathrm{ph}}\,\mathrm{d}N}{T_{\mathrm{sun}}} \;=\; \frac{(E_{\mathrm{ph}} - q_e\,v)\,\mathrm{d}N + Q_{\mathrm{nonrad}}}{T_{\mathrm{cell}}} - \frac{E_{\mathrm{ph}}\,\mathrm{d}N}{T_{\mathrm{sun}}}$$

**Physical Interpretation**: Total optoelectronic universe entropy production across the cold solar-cell lattice bath ($T_{\mathrm{cell}}$) and hot solar blackbody radiation reservoir ($T_{\mathrm{sun}}$) upon net absorption of $\mathrm{d}N$ monochromatic photons of energy $E_{\mathrm{ph}}$.

## 3. Complete Theorem Catalog (100% Coverage: All 34 Theorems)

Every theorem in Module 41—comprising **20 foundational `m41_*` algebraic/order/homomorphism theorems** and **14 `emergent_*` optoelectronic & photonic Carnot theorems**—is documented below in exact source order with character-exact Lean 4.15.0 signatures, LaTeX statements, proof mechanics, and engineering implications.

### 41.1 `m41_zero_sub` (`Lines 28421–28422`) — *Foundational OrderedField / Homomorphism Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m41_zero_sub (a : F) : (0 : F) - a = -a
```

**LaTeX Mathematical Statement**:
$$0 - a \;=\; -a$$

**How It Is Proved**: Rewrites subtraction as addition of the additive inverse via `sub_eq_add_neg` (`0 - a = 0 + (-a)`) and eliminates the leading zero with `zero_add`.

**Physical & Engineering Implications**: Provides zero-overhead sign inversion over an arbitrary Stock Lean 4.15.0 `OrderedField F` (without Mathlib's `ring` tactic), used immediately to invert dark photovoltaic load current $0 - (i_D(v) + G_{\mathrm{sh}} v)$ in `emergent_dark_photodiode_zero_harvesting` and to evaluate supporting tangent bounds at $v = 0$.

### 41.2 `m41_sub_sub_eq_add_sub` (`Lines 28424–28425`) — *Foundational OrderedField / Homomorphism Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m41_sub_sub_eq_add_sub (a b c : F) : a - (b - c) = (a + c) - b
```

**LaTeX Mathematical Statement**:
$$a - (b - c) \;=\; (a + c) - b$$

**How It Is Proved**: Expands `a - (b - c)` using `sub_eq_add_neg`, distributes negation over subtraction via `neg_sub` (`-(b - c) = c - b`), expands `c - b = c + (-b)`, reassociates via `← add_assoc`, and folds back into `(a + c) - b`.

**Physical & Engineering Implications**: Enables clean cancellation of the $-1$ offset in Shockley diode current differences $(e^{v/V_T} - 1) - (e^{v_0/V_T} - 1)$ (`emergent_shockley_supporting_tangent_inequality`) and rearranges electroluminescent cooling heat terms (`emergent_electroluminescent_led_cooling_carnot_bound`).

### 41.3 `m41_sub_sub_sub_cancel_left` (`Lines 28427–28434`) — *Foundational OrderedField / Homomorphism Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m41_sub_sub_sub_cancel_left (a b c : F) : (a - b) - (a - c) = c - b
```

**LaTeX Mathematical Statement**:
$$(a - b) - (a - c) \;=\; c - b$$

**How It Is Proved**: Executes a five-step `calc` chain expanding all subtractions via `sub_eq_add_neg`, pushing negation inward with `neg_add` and `neg_neg`, regrouping `(a + (-a)) + ((-b) + c)` via `add_add_add_comm`, annihilating `a + (-a) = 0` via `add_neg_cancel`, and commuting `(-b) + c` into `c - b`.

**Physical & Engineering Implications**: Algebraically cancels the illumination photocurrent $I_{\mathrm{ph}}$ when comparing terminal load currents at two operating biases $v_1, v_2$, proving that differential PV load response depends solely on internal diode recombination plus shunt conductance (`m41_pvLoadCurrent_diff`).

### 41.4 `m41_add_lt_add_of_lt_of_le` (`Lines 28436–28446`) — *Foundational OrderedField / Homomorphism Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m41_add_lt_add_of_lt_of_le {a b c d : F} (hab : a < b) (hcd : c ≤ d) :
    a + c < b + d
```

**LaTeX Mathematical Statement**:
$$(a < b \;\wedge\; c \le d) \;\Longrightarrow\; a + c < b + d$$

**How It Is Proved**: First establishes `h1 : a + c < b + c` by commuting terms and applying `OrderedField.add_lt_add_left hab c`, then case-splits `c ≤ d` via `(le_iff_lt_or_eq c d).mp` into `c < d` (chained by `OrderedField.lt_trans` with `add_lt_add_left`) and `c = d` (direct rewrite).

**Physical & Engineering Implications**: Foundational strict-plus-weak inequality combiner in `OrderedField F`, ensuring that strictly monotone drift-diffusion diode recombination combined with non-negative shunt leakage produces strictly monotone total recombination loss.

### 41.5 `m41_add_lt_add_of_le_of_lt` (`Lines 28448–28451`) — *Foundational OrderedField / Homomorphism Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m41_add_lt_add_of_le_of_lt {a b c d : F} (hab : a ≤ b) (hcd : c < d) :
    a + c < b + d
```

**LaTeX Mathematical Statement**:
$$(a \le b \;\wedge\; c < d) \;\Longrightarrow\; a + c < b + d$$

**How It Is Proved**: Commutes both sides via `add_comm a c` and `add_comm b d`, reducing directly to `m41_add_lt_add_of_lt_of_le hcd hab`.

**Physical & Engineering Implications**: Symmetric companion to `m41_add_lt_add_of_lt_of_le` for combining non-negative ohmic/shunt dissipation bounds with strictly positive diode or quadratic MPPT deficit terms.

### 41.6 `m41_neg_lt_zero_of_pos` (`Lines 28453–28456`) — *Foundational OrderedField / Homomorphism Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m41_neg_lt_zero_of_pos {a : F} (ha : (0 : F) < a) : -a < 0
```

**LaTeX Mathematical Statement**:
$$0 < a \;\Longrightarrow\; -a < 0$$

**How It Is Proved**: Adds `-a` to the left of both sides of `0 < a` via `OrderedField.add_lt_add_left ha (-a)` and simplifies `-a + 0 = -a` and `-a + a = 0` using `add_zero` and `neg_add_cancel`.

**Physical & Engineering Implications**: Translates strict positivity of internal $p$-$n$ junction dissipation $v\,i_D(v) + G_{\mathrm{sh}} v^2 > 0$ into strict negativity of harvested power $P_{\mathrm{harv}}(v) < 0$ in dark mode and sub-bandgap Carnot thermal deficits (`-T_cell < 0`).

### 41.7 `m41_neg_nonpos_of_nonneg` (`Lines 28458–28461`) — *Foundational OrderedField / Homomorphism Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m41_neg_nonpos_of_nonneg {a : F} (ha : (0 : F) ≤ a) : -a ≤ 0
```

**LaTeX Mathematical Statement**:
$$0 \le a \;\Longrightarrow\; -a \le 0$$

**How It Is Proved**: Applies order-reversing negation `hyst_neg_le_neg ha` to obtain `-a ≤ -0` and rewrites `-0 = 0` via `neg_zero`.

**Physical & Engineering Implications**: Certifies global passivity $P_{\mathrm{harv}}(v) \le 0$ for unilluminated photodiodes across all forward, zero, and reverse biases (`emergent_dark_photodiode_zero_harvesting`).

### 41.8 `m41_mul_neg_of_neg_of_pos` (`Lines 28463–28469`) — *Foundational OrderedField / Homomorphism Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m41_mul_neg_of_neg_of_pos {a b : F} (ha : a < 0) (hb : (0 : F) < b) :
    a * b < 0
```

**LaTeX Mathematical Statement**:
$$(a < 0 \;\wedge\; 0 < b) \;\Longrightarrow\; a \cdot b < 0$$

**How It Is Proved**: Forms `0 < (-a) * b` via `OrderedField.mul_pos (neg_pos_of_neg ha) hb`, rewrites `(-a) * b = -(a * b)` with `neg_mul`, applies `m41_neg_lt_zero_of_pos`, and cancels double negation via `neg_neg`.

**Physical & Engineering Implications**: Proves that reverse-biased illuminated photodiodes ($v < 0$, where $i_{\mathrm{load}}(v) > I_{\mathrm{ph}} > 0$) satisfy $P_{\mathrm{harv}}(v) = v \cdot i_{\mathrm{load}}(v) < 0$ and therefore consume external bias supply power (photodetector Quadrant III operation).

### 41.9 `m41_mul_neg_of_pos_of_neg` (`Lines 28471–28474`) — *Foundational OrderedField / Homomorphism Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m41_mul_neg_of_pos_of_neg {a b : F} (ha : (0 : F) < a) (hb : b < 0) :
    a * b < 0
```

**LaTeX Mathematical Statement**:
$$(0 < a \;\wedge\; b < 0) \;\Longrightarrow\; a \cdot b < 0$$

**How It Is Proved**: Commutes the product via `mul_comm` and delegates directly to `m41_mul_neg_of_neg_of_pos hb ha`.

**Physical & Engineering Implications**: Proves that forward-biased junctions driven above open-circuit voltage ($v > V_{\mathrm{oc}} > 0$, where $i_{\mathrm{load}}(v) < 0$) satisfy $P_{\mathrm{harv}}(v) < 0$, characterizing the power-consuming electroluminescent LED injection regime (Quadrant I).

### 41.10 `m41_mul_le_mul_of_nonneg_left` (`Lines 28476–28480`) — *Foundational OrderedField / Homomorphism Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m41_mul_le_mul_of_nonneg_left {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) :
    c * a ≤ c * b
```

**LaTeX Mathematical Statement**:
$$(a \le b \;\wedge\; 0 \le c) \;\Longrightarrow\; c \cdot a \le c \cdot b$$

**How It Is Proved**: Converts `c * a ≤ c * b` to `0 ≤ c * b - c * a` via `hyst_sub_nonneg_iff.mp`, factors `c * (b - a)` using `← mul_sub`, and applies `mul_nonneg` to `0 ≤ c` and `0 ≤ b - a`.

**Physical & Engineering Implications**: Scales dimensionless convex tangent inequalities ($x \le e^x - 1$) by positive physical prefactors $I_s e^{v_0/V_T}$ (`emergent_shockley_supporting_tangent_inequality`) and scales Carnot work bounds by reservoir temperatures $T_{\mathrm{hot}}$ (`emergent_electroluminescent_led_cooling_carnot_bound`).

### 41.11 `m41_mul_le_mul_of_nonneg_right` (`Lines 28482–28485`) — *Foundational OrderedField / Homomorphism Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m41_mul_le_mul_of_nonneg_right {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) :
    a * c ≤ b * c
```

**LaTeX Mathematical Statement**:
$$(a \le b \;\wedge\; 0 \le c) \;\Longrightarrow\; a \cdot c \le b \cdot c$$

**How It Is Proved**: Commutes both products with `mul_comm` and applies `m41_mul_le_mul_of_nonneg_left hab hc`.

**Physical & Engineering Implications**: Used for right-multiplication by positive denominators and reciprocals $c, c^{-1} > 0$ when proving division order equivalences (`m41_le_div_iff_mul_le`) and EQE solar conversion efficiency bounds (`emergent_photonic_nonradiative_eqe_power_efficiency_bound`).

### 41.12 `m41_pos_of_mul_pos_left` (`Lines 28487–28492`) — *Foundational OrderedField / Homomorphism Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m41_pos_of_mul_pos_left {a b : F} (hab : (0 : F) < a * b) (ha : (0 : F) < a) :
    (0 : F) < b
```

**LaTeX Mathematical Statement**:
$$(0 < a \cdot b \;\wedge\; 0 < a) \;\Longrightarrow\; 0 < b$$

**How It Is Proved**: Obtains `0 < a⁻¹` from `inv_pos ha`, multiplies `0 < a * b` on the left by `a⁻¹` via `OrderedField.mul_pos`, and collapses `a⁻¹ * (a * b) = (a⁻¹ * a) * b = 1 * b = b` via `inv_mul_cancel (ne_of_gt ha)`.

**Physical & Engineering Implications**: Extracts automatic strict positivity of the supporting diode tangent conductance $0 < g_{D,\mathrm{tan}}$ directly from $0 < v_{\mathrm{mpp}}$ and $0 < i_D(v_{\mathrm{mpp}}) \le v_{\mathrm{mpp}} g_{D,\mathrm{tan}}$ in `emergent_pv_mpp_incremental_conductance_bound` without assuming $g_{D,\mathrm{tan}} > 0$ a priori.

### 41.13 `m41_nonneg_of_mul_nonneg_right` (`Lines 28494–28499`) — *Foundational OrderedField / Homomorphism Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m41_nonneg_of_mul_nonneg_right {a b : F} (hab : (0 : F) ≤ a * b) (hb : (0 : F) < b) :
    (0 : F) ≤ a
```

**LaTeX Mathematical Statement**:
$$(0 \le a \cdot b \;\wedge\; 0 < b) \;\Longrightarrow\; 0 \le a$$

**How It Is Proved**: Multiplies `0 ≤ a * b` on the right by `0 ≤ b⁻¹` (`le_of_lt (inv_pos hb)`) using `mul_nonneg`, then simplifies `(a * b) * b⁻¹ = a` via `mul_assoc`, `mul_inv_cancel`, and `mul_one`.

**Physical & Engineering Implications**: Cancels positive absorbed or emitted photon counts $\mathrm{d}N > 0$ from macroscopic Second-Law exergy inequalities $0 \le (\dots)\,\mathrm{d}N$ to isolate per-photon chemical-potential Carnot bounds (`emergent_photonic_carnot_voc_bound`, `emergent_electroluminescent_led_cooling_carnot_bound`).

### 41.14 `m41_le_div_iff_mul_le` (`Lines 28501–28512`) — *Foundational OrderedField / Homomorphism Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m41_le_div_iff_mul_le {a b c : F} (hc : (0 : F) < c) :
    a ≤ b / c ↔ a * c ≤ b
```

**LaTeX Mathematical Statement**:
$$0 < c \;\Longrightarrow\; \Bigl(a \le \frac{b}{c} \;\Longleftrightarrow\; a \cdot c \le b\Bigr)$$

**How It Is Proved**: Splits the biconditional with `constructor`: in the forward direction, multiplies `a ≤ b / c` on the right by `c ≥ 0` and cancels `(b / c) * c = b` via `div_mul_cancel`; in the reverse direction, multiplies `a * c ≤ b` on the right by `c⁻¹ ≥ 0` and folds `b * c⁻¹ = b / c`.

**Physical & Engineering Implications**: Converts per-carrier chemical-potential bounds $q_e v \le (1 - T_{\mathrm{cell}}/T_{\mathrm{sun}}) E_{\mathrm{ph}}$ into explicit terminal open-circuit voltage bounds $v \le ((1 - T_{\mathrm{cell}}/T_{\mathrm{sun}}) E_{\mathrm{ph}})/q_e$ (`emergent_photonic_carnot_voc_bound`).

### 41.15 `m41_div_lt_iff_lt_mul` (`Lines 28514–28525`) — *Foundational OrderedField / Homomorphism Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m41_div_lt_iff_lt_mul {a b c : F} (hc : (0 : F) < c) :
    a / c < b ↔ a < b * c
```

**LaTeX Mathematical Statement**:
$$0 < c \;\Longrightarrow\; \Bigl(\frac{a}{c} < b \;\Longleftrightarrow\; a < b \cdot c\Bigr)$$

**How It Is Proved**: Proves both implications symmetrically using `mul_lt_mul_of_pos_right` with `c > 0` (forward, cancelling `(a / c) * c = a`) and `inv_pos hc` (reverse, cancelling `(b * c) * c⁻¹ = b`).

**Physical & Engineering Implications**: Establishes both the universal strict Fill-Factor inequality $\mathrm{FF}(v) = P_{\mathrm{harv}}(v)/(I_{\mathrm{ph}} V_{\mathrm{oc}}) < 1$ (`emergent_pv_fill_factor_strictly_lt_one`) and the strict Carnot factor bound $(T_{\mathrm{sun}} - T_{\mathrm{cell}})/T_{\mathrm{sun}} < 1$ at $T_{\mathrm{cell}} > 0$ (`emergent_photonic_carnot_voc_bound`).

### 41.16 `m41_div_self` (`Lines 28527–28528`) — *Foundational OrderedField / Homomorphism Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m41_div_self {a : F} (ha : a ≠ 0) : a / a = 1
```

**LaTeX Mathematical Statement**:
$$a \neq 0 \;\Longrightarrow\; \frac{a}{a} \;=\; 1$$

**How It Is Proved**: Rewrites `a / a` as `a * a⁻¹` via `div_eq_mul_inv` and applies `mul_inv_cancel ha`.

**Physical & Engineering Implications**: Normalizes unit solar reservoir temperature ratios $1 = T_{\mathrm{sun}} / T_{\mathrm{sun}}$ and $1 = T_{\mathrm{hot}} / T_{\mathrm{hot}}$ when factoring Carnot efficiency $1 - T_{\mathrm{cell}}/T_{\mathrm{sun}} = (T_{\mathrm{sun}} - T_{\mathrm{cell}})/T_{\mathrm{sun}}$.

### 41.17 `m41_sub_div` (`Lines 28530–28531`) — *Foundational OrderedField / Homomorphism Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m41_sub_div (a b c : F) : (a - b) / c = a / c - b / c
```

**LaTeX Mathematical Statement**:
$$\frac{a - b}{c} \;=\; \frac{a}{c} - \frac{b}{c}$$

**How It Is Proved**: Unfolds all three divisions into multiplication by `inv c` via `div_eq_mul_inv` and applies right-distributivity of subtraction `sub_mul`.

**Physical & Engineering Implications**: Combines $T_{\mathrm{sun}}/T_{\mathrm{sun}} - T_{\mathrm{cell}}/T_{\mathrm{sun}}$ into the canonical Carnot factor $(T_{\mathrm{sun}} - T_{\mathrm{cell}})/T_{\mathrm{sun}}$ across Theorems 41.11, 41.13, and 41.14.

### 41.18 `m41_half_add_half` (`Lines 28533–28540`) — *Foundational OrderedField / Homomorphism Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m41_half_add_half (u : F) : u / 2 + u / 2 = u
```

**LaTeX Mathematical Statement**:
$$\frac{u}{2} + \frac{u}{2} \;=\; u$$

**How It Is Proved**: Applies right-cancellation `eq_of_mul_right_cancel two_ne_zero`, distributes `* 2` across the sum with `add_mul`, cancels `(u / 2) * 2 = u` via `div_mul_cancel`, and factors `u * 1 + u * 1 = u * (1 + 1) = u * 2`.

**Physical & Engineering Implications**: Enables the half-argument splitting $u = u/2 + u/2$ required to write $\exp(u) = (\exp(u/2))^2$ over an abstract `OrderedField F` (`m41_exp_pos_of_hom`).

### 41.19 `m41_exp_pos_of_hom` (`Lines 28542–28555`) — *Foundational OrderedField / Homomorphism Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m41_exp_pos_of_hom {exp : F → F}
    (h_zero : exp 0 = 1) (h_add : ∀ a b : F, exp (a + b) = exp a * exp b) (u : F) :
    (0 : F) < exp u
```

**LaTeX Mathematical Statement**:
$$\bigl(\exp(0) = 1 \;\wedge\; \forall a\,b,\;\exp(a+b) = \exp(a)\exp(b)\bigr) \;\Longrightarrow\; \forall u \in F,\; 0 < \exp(u)$$

**How It Is Proved**: First proves `exp (u / 2) * exp (-(u / 2)) = exp 0 = 1`, deducing `exp (u / 2) ≠ 0` (since `0 = 1` contradicts `0 < 1`). Next uses `h_add (u / 2) (u / 2)` and `m41_half_add_half` to express `exp u = sq (exp (u / 2))`, concluding `0 < exp u` via `sq_pos_of_ne_zero`.

**Physical & Engineering Implications**: Proves purely algebraically—without calculus, power series, or real completeness—that any group homomorphism $(F, +) \to (F, \times)$ with $\exp(0) = 1$ is strictly positive everywhere on $F$, guaranteeing positive Shockley scale factor $I_s \exp(v_0 V_T^{-1}) > 0$ in `emergent_shockley_supporting_tangent_inequality`.

### 41.20 `m41_pvLoadCurrent_diff` (`Lines 28557–28566`) — *Foundational OrderedField / Homomorphism Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m41_pvLoadCurrent_diff (i_D : F → F) (G_sh I_ph v1 v2 : F) :
    pvLoadCurrent i_D G_sh I_ph v1 - pvLoadCurrent i_D G_sh I_ph v2 =
      (i_D v2 - i_D v1) + G_sh * (v2 - v1)
```

**LaTeX Mathematical Statement**:
$$i_{\mathrm{load}}(v_1) - i_{\mathrm{load}}(v_2) \;=\; \bigl(i_D(v_2) - i_D(v_1)\bigr) + G_{\mathrm{sh}}\,(v_2 - v_1)$$

**How It Is Proved**: Unfolds `pvLoadCurrent`, cancels `I_ph` via `m41_sub_sub_sub_cancel_left`, regroups diode and shunt differences via `(sub_add_sub_comm ...).symm`, and factors `G_sh * (v2 - v1)` using `← mul_sub`.

**Physical & Engineering Implications**: Core finite-difference stencil of the photovoltaic terminal law: eliminates $I_{\mathrm{ph}}$ to expose exact opposite-sign monotonicity between load current and forward bias, underpinning both unique $V_{\mathrm{oc}}$ determination and the Bregman-quadratic MPPT decomposition.

### 41.21 `emergent_dark_photodiode_zero_harvesting` (`Lines 28575–28598`) — *Emergent Optoelectronic & Photonic Thermodynamic Theorem*

**Lean 4.15.0 Signature**:
```lean
theorem emergent_dark_photodiode_zero_harvesting {i_D : F → F} {G_sh : F}
    (hd : IsDriftDiffusionDiode i_D) (hG : (0 : F) ≤ G_sh) :
    pvHarvestedPower i_D G_sh 0 0 = 0 ∧
    (∀ v : F, pvHarvestedPower i_D G_sh 0 v ≤ 0) ∧
    (∀ v : F, v ≠ 0 → pvHarvestedPower i_D G_sh 0 v < 0)
```

**LaTeX Mathematical Statement**:
$$\bigl(\mathrm{IsDriftDiffusionDiode}(i_D) \;\wedge\; 0 \le G_{\mathrm{sh}}\bigr) \;\Longrightarrow\; P_{\mathrm{harv}}(0)\big|_{I_{\mathrm{ph}}=0} = 0 \;\wedge\; \bigl(\forall v,\; P_{\mathrm{harv}}(v)\big|_{I_{\mathrm{ph}}=0} \le 0\bigr) \;\wedge\; \bigl(\forall v \neq 0,\; P_{\mathrm{harv}}(v)\big|_{I_{\mathrm{ph}}=0} < 0\bigr)$$

**How It Is Proved**: First proves the algebraic identity `h_dark_id : pvHarvestedPower i_D G_sh 0 v = -(v * i_D v + G_sh * sq v)` via `m41_zero_sub`, `mul_neg`, and `mul_add`. Then proves the three conjuncts: (1) `zero_mul` at `v = 0`; (2) `m41_neg_nonpos_of_nonneg` applied to `diode_nonneg_power hd v + G_sh * v² ≥ 0`; and (3) `m41_neg_lt_zero_of_pos` applied to `diode_strict_pos_power hd hv > 0` plus `G_sh * v² ≥ 0`.

**Physical & Engineering Implications**: **Dark Zero-Harvesting Passivity (No Thermal-Fluctuation Rectification)**: Formally rules out Maxwell-demon / Brillouin diode thermal-noise rectification paradoxes: an isothermal unilluminated $p$-$n$ junction ($I_{\mathrm{ph}} = 0$) is strictly passive at every non-zero bias and can never supply net electrical power to a load.

### 41.22 `emergent_pv_load_current_strict_anti` (`Lines 28605–28617`) — *Emergent Optoelectronic & Photonic Thermodynamic Theorem*

**Lean 4.15.0 Signature**:
```lean
theorem emergent_pv_load_current_strict_anti {i_D : F → F} {G_sh : F}
    (hd : IsDriftDiffusionDiode i_D) (hG : (0 : F) ≤ G_sh) (I_ph : F) :
    pvLoadCurrent i_D G_sh I_ph 0 = I_ph ∧
    (∀ v1 v2 : F, v1 < v2 → pvLoadCurrent i_D G_sh I_ph v2 < pvLoadCurrent i_D G_sh I_ph v1)
```

**LaTeX Mathematical Statement**:
$$\bigl(\mathrm{IsDriftDiffusionDiode}(i_D) \;\wedge\; 0 \le G_{\mathrm{sh}}\bigr) \;\Longrightarrow\; i_{\mathrm{load}}(0) = I_{\mathrm{ph}} \;\wedge\; \bigl(\forall v_1 < v_2,\; i_{\mathrm{load}}(v_2) < i_{\mathrm{load}}(v_1)\bigr)$$

**How It Is Proved**: Evaluates `pvLoadCurrent` at `v = 0` using `hd.zero_bias` (`i_D 0 = 0`) and `mul_zero` to obtain `I_ph`. For `v1 < v2`, applies `lt_of_sub_pos` and rewrites `i_load(v1) - i_load(v2)` via `m41_pvLoadCurrent_diff` as `(i_D v2 - i_D v1) + G_sh * (v2 - v1)`, which is strictly positive by `hd.strict_mono` (`0 < i_D v2 - i_D v1`) and `mul_nonneg` (`0 ≤ G_sh * (v2 - v1)`).

**Physical & Engineering Implications**: Establishes that short-circuit current equals the full photogenerated current $I_{\mathrm{sc}} = i_{\mathrm{load}}(0) = I_{\mathrm{ph}}$ (in the shunt-parallel cell topology) and that terminal current is strictly antitone with terminal voltage across all operating quadrants.

### 41.23 `emergent_pv_voc_pos_and_unique` (`Lines 28625–28668`) — *Emergent Optoelectronic & Photonic Thermodynamic Theorem*

**Lean 4.15.0 Signature**:
```lean
theorem emergent_pv_voc_pos_and_unique {i_D : F → F} {G_sh I_ph V_oc : F}
    (hd : IsDriftDiffusionDiode i_D) (hG : (0 : F) ≤ G_sh) (hIph : (0 : F) < I_ph)
    (hVoc : pvLoadCurrent i_D G_sh I_ph V_oc = 0) :
    pvLoadCurrent i_D G_sh I_ph 0 = I_ph ∧
    (0 : F) < pvLoadCurrent i_D G_sh I_ph 0 ∧
    (∀ v1 v2 : F, v1 < v2 → pvLoadCurrent i_D G_sh I_ph v2 < pvLoadCurrent i_D G_sh I_ph v1) ∧
    (0 : F) < V_oc ∧
    (∀ V_oc' : F, pvLoadCurrent i_D G_sh I_ph V_oc' = 0 → V_oc' = V_oc)
```

**LaTeX Mathematical Statement**:
$$\bigl(\mathrm{IsDriftDiffusionDiode}(i_D) \;\wedge\; 0 \le G_{\mathrm{sh}} \;\wedge\; 0 < I_{\mathrm{ph}} \;\wedge\; i_{\mathrm{load}}(V_{\mathrm{oc}}) = 0\bigr) \;\Longrightarrow\; i_{\mathrm{load}}(0) = I_{\mathrm{ph}} > 0 \;\wedge\; 0 < V_{\mathrm{oc}} \;\wedge\; \bigl(\forall V_{\mathrm{oc}}',\; i_{\mathrm{load}}(V_{\mathrm{oc}}') = 0 \Rightarrow V_{\mathrm{oc}}' = V_{\mathrm{oc}}\bigr)$$

**How It Is Proved**: Invokes `emergent_pv_load_current_strict_anti` to obtain `h_sc` and `h_anti`. Uses `OrderedField.lt_trichotomy 0 V_oc` to prove `0 < V_oc`: `V_oc = 0` forces `I_ph = 0` contradicting `0 < I_ph`, while `V_oc < 0` forces `I_ph = i_load(0) < i_load(V_oc) = 0`, again contradicting `0 < I_ph` via `lt_irrefl`. Proves uniqueness of `V_oc'` by trichotomy `lt_trichotomy V_oc' V_oc`, eliminating both `<` and `>` via `h_anti`.

**Physical & Engineering Implications**: Guarantees that under any positive illumination $I_{\mathrm{ph}} > 0$, the open-circuit voltage $V_{\mathrm{oc}}$ is strictly forward-biased ($V_{\mathrm{oc}} > 0$) and uniquely defined, providing well-posed DC boundary anchors $(0, I_{\mathrm{ph}})$ and $(V_{\mathrm{oc}}, 0)$ for solar array characterization.

### 41.24 `emergent_pv_active_power_quadrant_iff` (`Lines 28682–28815`) — *Emergent Optoelectronic & Photonic Thermodynamic Theorem*

**Lean 4.15.0 Signature**:
```lean
theorem emergent_pv_active_power_quadrant_iff {i_D : F → F} {G_sh I_ph V_oc : F}
    (hd : IsDriftDiffusionDiode i_D) (hG : (0 : F) ≤ G_sh) (hIph : (0 : F) < I_ph)
    (hVoc : pvLoadCurrent i_D G_sh I_ph V_oc = 0) (v : F) :
    ((0 : F) < pvHarvestedPower i_D G_sh I_ph v ↔ ((0 : F) < v ∧ v < V_oc)) ∧
    (((0 : F) < v ∧ v < V_oc) →
      (0 : F) < pvLoadCurrent i_D G_sh I_ph v ∧
      pvLoadCurrent i_D G_sh I_ph v < I_ph ∧
      (0 : F) < pvHarvestedPower i_D G_sh I_ph v ∧
      pvHarvestedPower i_D G_sh I_ph v < I_ph * V_oc) ∧
    (pvHarvestedPower i_D G_sh I_ph v < 0 ↔ (v < 0 ∨ V_oc < v)) ∧
    (pvHarvestedPower i_D G_sh I_ph v = 0 ↔ (v = 0 ∨ v = V_oc))
```

**LaTeX Mathematical Statement**:
$$\begin{aligned} &\bigl(0 < P_{\mathrm{harv}}(v) \Longleftrightarrow 0 < v < V_{\mathrm{oc}}\bigr) \;\wedge\; \bigl(0 < v < V_{\mathrm{oc}} \Rightarrow 0 < i_{\mathrm{load}}(v) < I_{\mathrm{ph}} \;\wedge\; 0 < P_{\mathrm{harv}}(v) < I_{\mathrm{ph}} V_{\mathrm{oc}}\bigr) \\ &\wedge\; \bigl(P_{\mathrm{harv}}(v) < 0 \Longleftrightarrow v < 0 \lor V_{\mathrm{oc}} < v\bigr) \;\wedge\; \bigl(P_{\mathrm{harv}}(v) = 0 \Longleftrightarrow v = 0 \lor v = V_{\mathrm{oc}}\bigr) \end{aligned}$$

**How It Is Proved**: Uses `emergent_pv_voc_pos_and_unique` to establish three forward regime lemmas: (1) on `0 < v < V_oc`, strict antitonicity yields `0 = i_load(V_oc) < i_load(v) < i_load(0) = I_ph`, so `0 < v * i_load(v) < v * I_ph < V_oc * I_ph`; (2) for `v < 0`, `i_load(v) > I_ph > 0` so `v * i_load(v) < 0` (`m41_mul_neg_of_neg_of_pos`), and for `v > V_oc`, `i_load(v) < 0` with `v > 0` so `v * i_load(v) < 0` (`m41_mul_neg_of_pos_of_neg`); (3) at `v = 0` or `v = V_oc`, `P_harv = 0`. Completes all three `↔` equivalences by exhaustive `OrderedField.lt_trichotomy` splits at `0` and `V_oc`.

**Physical & Engineering Implications**: **Exact Optoelectronic Three-Regime Partition**: Partitioning a single illuminated $p$-$n$ junction across all real/field biases $v \in F$ proves that the exact same physical device acts as a reverse-bias **photodetector** for $v < 0$ ($P_{\mathrm{harv}} < 0$), an active **solar power harvester** iff $0 < v < V_{\mathrm{oc}}$ ($P_{\mathrm{harv}} > 0$), and an **electroluminescent LED** for $v > V_{\mathrm{oc}}$ ($P_{\mathrm{harv}} < 0$).

### 41.25 `emergent_pv_fill_factor_strictly_lt_one` (`Lines 28824–28860`) — *Emergent Optoelectronic & Photonic Thermodynamic Theorem*

**Lean 4.15.0 Signature**:
```lean
theorem emergent_pv_fill_factor_strictly_lt_one {i_D : F → F} {G_sh I_ph V_oc : F}
    (hd : IsDriftDiffusionDiode i_D) (hG : (0 : F) ≤ G_sh) (hIph : (0 : F) < I_ph)
    (hVoc : pvLoadCurrent i_D G_sh I_ph V_oc = 0) (v : F) :
    pvHarvestedPower i_D G_sh I_ph v < I_ph * V_oc ∧
    pvFillFactor i_D G_sh I_ph V_oc v < 1 ∧
    ((0 : F) < pvFillFactor i_D G_sh I_ph V_oc v ↔ ((0 : F) < v ∧ v < V_oc))
```

**LaTeX Mathematical Statement**:
$$\forall v \in F,\quad P_{\mathrm{harv}}(v) < I_{\mathrm{ph}}\,V_{\mathrm{oc}} \;\wedge\; \mathrm{FF}(v) < 1 \;\wedge\; \bigl(0 < \mathrm{FF}(v) \Longleftrightarrow 0 < v < V_{\mathrm{oc}}\bigr)$$

**How It Is Proved**: Establishes `0 < I_ph * V_oc` from `hIph` and `0 < V_oc`. Splits `0 ⋚ P_harv(v)` via `lt_trichotomy`: when `0 < P_harv(v)`, Theorem 41.4 gives `0 < v < V_oc` and hence `P_harv(v) < I_ph * V_oc`; when `P_harv(v) ≤ 0`, transitivity with `0 < I_ph * V_oc` gives `P_harv(v) < I_ph * V_oc`. Applies `m41_div_lt_iff_lt_mul` to conclude `FF(v) < 1`, and proves `0 < FF(v) ↔ 0 < v ∧ v < V_oc` by scaling with `I_ph * V_oc > 0`.

**Physical & Engineering Implications**: **Universal Strict Fill-Factor $< 1$ Bound**: Proves from pure monotonicity—without assuming exponential Shockley form—that no drift-diffusion solar cell can ever achieve a rectangular $I$-$V$ curve ($\mathrm{FF} = 1$), because harvesting nonzero current ($i_{\mathrm{load}} > 0$) requires $v < V_{\mathrm{oc}}$, which simultaneously maintains nonzero internal forward recombination $i_D(v) > 0$ so $i_{\mathrm{load}}(v) < I_{\mathrm{ph}}$.

### 41.26 `emergent_pv_mpp_bregman_quadratic_identity` (`Lines 28869–28917`) — *Emergent Optoelectronic & Photonic Thermodynamic Theorem*

**Lean 4.15.0 Signature**:
```lean
theorem emergent_pv_mpp_bregman_quadratic_identity
    (i_D : F → F) (G_sh I_ph v_mpp g_D_tan v : F)
    (h_inc_cond : pvLoadCurrent i_D G_sh I_ph v_mpp = v_mpp * (g_D_tan + G_sh)) :
    pvHarvestedPower i_D G_sh I_ph v_mpp - pvHarvestedPower i_D G_sh I_ph v =
      (g_D_tan + G_sh) * sq (v - v_mpp) +
      v * ((i_D v - i_D v_mpp) - (v - v_mpp) * g_D_tan)
```

**LaTeX Mathematical Statement**:
$$i_{\mathrm{load}}(v_{\mathrm{mpp}}) = v_{\mathrm{mpp}}(g_{D,\mathrm{tan}} + G_{\mathrm{sh}}) \;\Longrightarrow\; P_{\mathrm{harv}}(v_{\mathrm{mpp}}) - P_{\mathrm{harv}}(v) \;=\; (g_{D,\mathrm{tan}} + G_{\mathrm{sh}})(v - v_{\mathrm{mpp}})^2 + v\,\Bigl(\bigl(i_D(v) - i_D(v_{\mathrm{mpp}})\bigr) - (v - v_{\mathrm{mpp}})\,g_{D,\mathrm{tan}}\Bigr)$$

**How It Is Proved**: Splits `i_load(v_mpp) - i_load(v)` using `m41_pvLoadCurrent_diff` into the diode tangent-chord excess `(i_D v - i_D v_mpp) - (v - v_mpp) * g_D_tan` plus the linear conductance term `(v - v_mpp) * (g_D_tan + G_sh)`. Decomposes `v_mpp * i_load(v_mpp) - v * i_load(v)` via telescoping `(sub_add_sub_cancel ...).symm`, substitutes `h_inc_cond`, and combines `(v_mpp - v) * (v_mpp * G_tot) + v * ((v - v_mpp) * G_tot) = G_tot * (v - v_mpp)²` (`h_quad_combine`).

**Physical & Engineering Implications**: **Exact Non-Calculus Bregman-Quadratic Power Deficit Identity**: Reveals the exact algebraic mechanism behind Incremental Conductance MPPT ($i_{\mathrm{load}}/v_{\mathrm{mpp}} = g_{D,\mathrm{tan}} + G_{\mathrm{sh}}$, i.e., $\mathrm{d}(v\,i)/\mathrm{d}v = 0$): moving away from $v_{\mathrm{mpp}}$ incurs an exact quadratic ohmic mismatch loss $(g_{D,\mathrm{tan}} + G_{\mathrm{sh}})(v - v_{\mathrm{mpp}})^2$ plus $v$ times the convex Bregman divergence of the $p$-$n$ junction!

### 41.27 `emergent_pv_mpp_incremental_conductance_bound` (`Lines 28931–29015`) — *Emergent Optoelectronic & Photonic Thermodynamic Theorem*

**Lean 4.15.0 Signature**:
```lean
theorem emergent_pv_mpp_incremental_conductance_bound
    {i_D : F → F} {G_sh I_ph v_mpp g_D_tan : F}
    (hd : IsDriftDiffusionDiode i_D) (hG : (0 : F) ≤ G_sh)
    (h_vmpp_pos : (0 : F) < v_mpp)
    (h_convex_at : ∀ v : F, (v - v_mpp) * g_D_tan ≤ i_D v - i_D v_mpp)
    (h_inc_cond : pvLoadCurrent i_D G_sh I_ph v_mpp = v_mpp * (g_D_tan + G_sh)) :
    (0 : F) < g_D_tan ∧
    (0 : F) < I_ph ∧
    (0 : F) < pvHarvestedPower i_D G_sh I_ph v_mpp ∧
    (∀ v : F, pvHarvestedPower i_D G_sh I_ph v ≤ pvHarvestedPower i_D G_sh I_ph v_mpp) ∧
    (∀ v : F, v ≠ v_mpp → pvHarvestedPower i_D G_sh I_ph v < pvHarvestedPower i_D G_sh I_ph v_mpp)
```

**LaTeX Mathematical Statement**:
$$\begin{aligned} &\bigl(0 < v_{\mathrm{mpp}} \;\wedge\; \forall v,\;(v - v_{\mathrm{mpp}})g_{D,\mathrm{tan}} \le i_D(v) - i_D(v_{\mathrm{mpp}}) \;\wedge\; i_{\mathrm{load}}(v_{\mathrm{mpp}}) = v_{\mathrm{mpp}}(g_{D,\mathrm{tan}} + G_{\mathrm{sh}})\bigr) \\ &\Longrightarrow\; 0 < g_{D,\mathrm{tan}} \;\wedge\; 0 < I_{\mathrm{ph}} \;\wedge\; 0 < P_{\mathrm{harv}}(v_{\mathrm{mpp}}) \;\wedge\; \bigl(\forall v,\; P_{\mathrm{harv}}(v) \le P_{\mathrm{harv}}(v_{\mathrm{mpp}})\bigr) \;\wedge\; \bigl(\forall v \neq v_{\mathrm{mpp}},\; P_{\mathrm{harv}}(v) < P_{\mathrm{harv}}(v_{\mathrm{mpp}})\bigr) \end{aligned}$$

**How It Is Proved**: Evaluates the supporting tangent inequality `h_convex_at` at `v = 0` (`-v_mpp * g_D_tan ≤ -i_D(v_mpp)`) to deduce `0 < i_D(v_mpp) ≤ v_mpp * g_D_tan`, extracting `0 < g_D_tan` via `m41_pos_of_mul_pos_left`, `0 < P_harv(v_mpp)`, and `0 < I_ph`. For any `v ≠ v_mpp`, splits on `v < 0` vs `0 ≤ v` via `lt_trichotomy`: for `v < 0`, `P_harv(v) < 0 < P_harv(v_mpp)`; for `0 ≤ v`, rewrites `P_harv(v_mpp) - P_harv(v)` using Theorem 41.6 (`emergent_pv_mpp_bregman_quadratic_identity`), where `(g_D_tan + G_sh) * (v - v_mpp)² > 0` and `v * ((i_D v - i_D v_mpp) - (v - v_mpp) * g_D_tan) ≥ 0`!

**Physical & Engineering Implications**: **Global Calculus-Free MPPT Optimality**: Certifies that the Incremental Conductance condition $I/V = -\mathrm{d}I/\mathrm{d}V$ used in commercial solar inverter MPPT firmware locates a **strict global maximum** over all forward and reverse voltages—not merely a local stationary point—preventing false local-lock anomalies on uniform single-diode cells.

### 41.28 `emergent_pv_mpp_global_uniqueness` (`Lines 29020–29045`) — *Emergent Optoelectronic & Photonic Thermodynamic Theorem*

**Lean 4.15.0 Signature**:
```lean
theorem emergent_pv_mpp_global_uniqueness
    {i_D : F → F} {G_sh I_ph v_mpp1 v_mpp2 g_D1 g_D2 : F}
    (hd : IsDriftDiffusionDiode i_D) (hG : (0 : F) ≤ G_sh)
    (hv1 : (0 : F) < v_mpp1)
    (hc1 : ∀ v : F, (v - v_mpp1) * g_D1 ≤ i_D v - i_D v_mpp1)
    (hi1 : pvLoadCurrent i_D G_sh I_ph v_mpp1 = v_mpp1 * (g_D1 + G_sh))
    (hv2 : (0 : F) < v_mpp2)
    (hc2 : ∀ v : F, (v - v_mpp2) * g_D2 ≤ i_D v - i_D v_mpp2)
    (hi2 : pvLoadCurrent i_D G_sh I_ph v_mpp2 = v_mpp2 * (g_D2 + G_sh)) :
    v_mpp1 = v_mpp2
```

**LaTeX Mathematical Statement**:
$$\bigl(v_{\mathrm{mpp},1} > 0 \text{ satisfies MPPT} \;\wedge\; v_{\mathrm{mpp},2} > 0 \text{ satisfies MPPT}\bigr) \;\Longrightarrow\; v_{\mathrm{mpp},1} = v_{\mathrm{mpp},2}$$

**How It Is Proved**: Applies `emergent_pv_mpp_incremental_conductance_bound` to both `v_mpp1` and `v_mpp2` to obtain mutual strict dominance `∀ v ≠ v_mpp1, P(v) < P(v_mpp1)` and `∀ v ≠ v_mpp2, P(v) < P(v_mpp2)`. Splits `lt_trichotomy v_mpp1 v_mpp2`: either strict inequality implies `P(v_mpp1) < P(v_mpp2) < P(v_mpp1)`, contradicting `OrderedField.lt_irrefl`.

**Physical & Engineering Implications**: Guarantees that the Incremental Conductance equilibrium $i_{\mathrm{load}}(v) = v(g_{D,\mathrm{tan}}(v) + G_{\mathrm{sh}})$ has at most one positive root $v_{\mathrm{mpp}} > 0$, ensuring deterministic convergence for Perturb-and-Observe (P&O) and Incremental-Conductance solar charge controllers.

### 41.29 `emergent_shockley_supporting_tangent_inequality` (`Lines 29053–29105`) — *Emergent Optoelectronic & Photonic Thermodynamic Theorem*

**Lean 4.15.0 Signature**:
```lean
theorem emergent_shockley_supporting_tangent_inequality
    {Is : F} {exp : F → F}
    (hIs : (0 : F) < Is) (vt_inv : F)
    (h_zero : exp 0 = 1)
    (h_add : ∀ a b : F, exp (a + b) = exp a * exp b)
    (h_tan : ∀ x : F, 1 + x ≤ exp x)
    (v0 v : F) :
    (v - v0) * shockleyTangentConductance Is vt_inv exp v0 ≤
      shockleyCurrent Is vt_inv exp v - shockleyCurrent Is vt_inv exp v0
```

**LaTeX Mathematical Statement**:
$$\forall v_0\,v \in F,\quad (v - v_0)\,\underbrace{I_s V_T^{-1} \exp(v_0 V_T^{-1})}_{g_{D,\mathrm{tan}}(v_0)} \;\le\; I_s\bigl(\exp(v V_T^{-1}) - 1\bigr) - I_s\bigl(\exp(v_0 V_T^{-1}) - 1\bigr)$$

**How It Is Proved**: Proves `0 < Is * exp (v0 * vt_inv)` via `m41_exp_pos_of_hom`. Defines `x := (v - v0) * vt_inv`, rearranges `1 + x ≤ exp x` into `x ≤ exp x - 1`, and multiplies on the left by `Is * exp (v0 * vt_inv) > 0` (`m41_mul_le_mul_of_nonneg_left`). Rewrites the left-hand side into `(v - v0) * shockleyTangentConductance Is vt_inv exp v0` and uses homomorphism `exp (v0 * vt_inv) * exp x = exp (v * vt_inv)` plus `m41_sub_sub_eq_add_sub` to collapse the right-hand side into `shockleyCurrent(v) - shockleyCurrent(v0)`.

**Physical & Engineering Implications**: Derives global convex subgradient support of the Shockley $p$-$n$ junction $I$-$V$ curve purely from the three algebraic exponential axioms ($\exp(0)=1$, $\exp(a+b)=\exp(a)\exp(b)$, $1+x \le \exp(x)$), bridging abstract convex diode theory to physical semiconductor drift-diffusion junctions.

### 41.30 `emergent_shockley_pv_mpp_global_maximum` (`Lines 29114–29140`) — *Emergent Optoelectronic & Photonic Thermodynamic Theorem*

**Lean 4.15.0 Signature**:
```lean
theorem emergent_shockley_pv_mpp_global_maximum
    {Is vt_inv G_sh I_ph v_mpp : F} {exp : F → F}
    (hIs : (0 : F) < Is) (hvt : (0 : F) < vt_inv) (hG : (0 : F) ≤ G_sh)
    (hexp : BoltzmannExpLaw exp)
    (h_add : ∀ a b : F, exp (a + b) = exp a * exp b)
    (h_tan : ∀ x : F, 1 + x ≤ exp x)
    (h_vmpp_pos : (0 : F) < v_mpp)
    (h_inc_cond :
      pvLoadCurrent (shockleyCurrent Is vt_inv exp) G_sh I_ph v_mpp =
        v_mpp * (shockleyTangentConductance Is vt_inv exp v_mpp + G_sh)) :
    (0 : F) < I_ph ∧
    (0 : F) < pvHarvestedPower (shockleyCurrent Is vt_inv exp) G_sh I_ph v_mpp ∧
    (∀ v : F,
      pvHarvestedPower (shockleyCurrent Is vt_inv exp) G_sh I_ph v ≤
        pvHarvestedPower (shockleyCurrent Is vt_inv exp) G_sh I_ph v_mpp) ∧
    (∀ v : F, v ≠ v_mpp →
      pvHarvestedPower (shockleyCurrent Is vt_inv exp) G_sh I_ph v <
        pvHarvestedPower (shockleyCurrent Is vt_inv exp) G_sh I_ph v_mpp)
```

**LaTeX Mathematical Statement**:
$$i_{\mathrm{load}}^{\mathrm{Shockley}}(v_{\mathrm{mpp}}) = v_{\mathrm{mpp}}\bigl(g_{D,\mathrm{tan}}^{\mathrm{Shockley}}(v_{\mathrm{mpp}}) + G_{\mathrm{sh}}\bigr) \;\Longrightarrow\; 0 < I_{\mathrm{ph}} \;\wedge\; 0 < P_{\mathrm{harv}}(v_{\mathrm{mpp}}) \;\wedge\; \forall v \neq v_{\mathrm{mpp}},\; P_{\mathrm{harv}}(v) < P_{\mathrm{harv}}(v_{\mathrm{mpp}})$$

**How It Is Proved**: Instantiates `shockley_is_drift_diffusion_diode hIs hvt hexp` (Module 8) to certify `IsDriftDiffusionDiode (shockleyCurrent Is vt_inv exp)`, combines it with `emergent_shockley_supporting_tangent_inequality` at `v0 = v_mpp`, and invokes `emergent_pv_mpp_incremental_conductance_bound`.

**Physical & Engineering Implications**: **End-to-End Shockley Solar Cell MPPT Theorem**: Concrete specialization of the calculus-free MPPT uniqueness theorem to the physical Shockley single-diode + shunt equivalent circuit, certifying global optimality of $i_{\mathrm{load}}(v_{\mathrm{mpp}}) = v_{\mathrm{mpp}}(I_s V_T^{-1} e^{v_{\mathrm{mpp}} V_T^{-1}} + G_{\mathrm{sh}})$ over any `OrderedField F`.

### 41.31 `emergent_photonic_carnot_gouy_stodola_identity` (`Lines 29149–29205`) — *Emergent Optoelectronic & Photonic Thermodynamic Theorem*

**Lean 4.15.0 Signature**:
```lean
theorem emergent_photonic_carnot_gouy_stodola_identity
    (E_ph q_e v dN Q_nonrad T_cell T_sun : F)
    (hTcell : T_cell ≠ 0) (hTsun : T_sun ≠ 0) :
    T_cell * pvOptoEntropyProd E_ph q_e v dN Q_nonrad T_cell T_sun =
      (((T_sun - T_cell) / T_sun) * E_ph - q_e * v) * dN + Q_nonrad ∧
    (q_e * v) * dN + T_cell * pvOptoEntropyProd E_ph q_e v dN Q_nonrad T_cell T_sun =
      (((T_sun - T_cell) / T_sun) * E_ph) * dN + Q_nonrad
```

**LaTeX Mathematical Statement**:
$$\begin{aligned} T_{\mathrm{cell}}\,\mathrm{d}S_{\mathrm{opt}} &\;=\; \left(\frac{T_{\mathrm{sun}} - T_{\mathrm{cell}}}{T_{\mathrm{sun}}}\,E_{\mathrm{ph}} - q_e\,v\right)\mathrm{d}N + Q_{\mathrm{nonrad}}, \\ (q_e\,v)\,\mathrm{d}N + T_{\mathrm{cell}}\,\mathrm{d}S_{\mathrm{opt}} &\;=\; \left(\frac{T_{\mathrm{sun}} - T_{\mathrm{cell}}}{T_{\mathrm{sun}}}\,E_{\mathrm{ph}}\right)\mathrm{d}N + Q_{\mathrm{nonrad}} \end{aligned}$$

**How It Is Proved**: Unfolds `pvOptoEntropyProd` and `pvOptoCellHeat`, distributes `T_cell * (...)` via `mul_sub`, cancels `T_cell * (Q_cell / T_cell) = Q_cell` using `mul_div_cancel_left _ hTcell`, rewrites `E_ph - (T_cell / T_sun) * E_ph = ((T_sun - T_cell) / T_sun) * E_ph` via `m41_div_self hTsun` and `m41_sub_div`, and adds `(q_e * v) * dN` to cancel `-q_e * v` via `sub_add_cancel`.

**Physical & Engineering Implications**: **Optoelectronic Photonic Gouy-Stodola Exergy Law**: Connects delivered electrical work $(q_e v)\,\mathrm{d}N$ directly to destroyed exergy $T_{\mathrm{cell}}\,\mathrm{d}S_{\mathrm{opt}}$: every absorbed solar photon carries maximum reversible Carnot exergy $(1 - T_{\mathrm{cell}}/T_{\mathrm{sun}})E_{\mathrm{ph}}$, and any gap between Carnot photon exergy and $q_e v$ is dissipated irreversibly as entropy production.

### 41.32 `emergent_photonic_carnot_voc_bound` (`Lines 29222–29289`) — *Emergent Optoelectronic & Photonic Thermodynamic Theorem*

**Lean 4.15.0 Signature**:
```lean
theorem emergent_photonic_carnot_voc_bound
    {E_ph q_e v dN T_cell T_sun : F}
    (hEph : (0 : F) < E_ph) (hq : (0 : F) < q_e) (hdN : (0 : F) < dN)
    (hTcell : (0 : F) < T_cell) (hTsun : (0 : F) < T_sun)
    (h2nd : (0 : F) ≤ pvOptoEntropyProd E_ph q_e v dN 0 T_cell T_sun) :
    q_e * v ≤ ((T_sun - T_cell) / T_sun) * E_ph ∧
    ((T_sun - T_cell) / T_sun) * E_ph < E_ph ∧
    q_e * v < E_ph ∧
    v ≤ (((T_sun - T_cell) / T_sun) * E_ph) / q_e ∧
    v < E_ph / q_e ∧
    (pvOptoEntropyProd E_ph q_e v dN 0 T_cell T_sun = 0 ↔
      q_e * v = ((T_sun - T_cell) / T_sun) * E_ph)
```

**LaTeX Mathematical Statement**:
$$\begin{aligned} 0 \le \mathrm{d}S_{\mathrm{opt}}\big|_{Q_{\mathrm{nonrad}}=0} \;\Longrightarrow\;& q_e\,v \le \frac{T_{\mathrm{sun}} - T_{\mathrm{cell}}}{T_{\mathrm{sun}}}\,E_{\mathrm{ph}} < E_{\mathrm{ph}} \;\wedge\; v \le \frac{T_{\mathrm{sun}} - T_{\mathrm{cell}}}{T_{\mathrm{sun}}}\frac{E_{\mathrm{ph}}}{q_e} < \frac{E_{\mathrm{ph}}}{q_e} \\ &\wedge\; \left(\mathrm{d}S_{\mathrm{opt}} = 0 \;\Longleftrightarrow\; q_e\,v = \frac{T_{\mathrm{sun}} - T_{\mathrm{cell}}}{T_{\mathrm{sun}}}\,E_{\mathrm{ph}}\right) \end{aligned}$$

**How It Is Proved**: Multiplies `0 ≤ dS_opt` by `T_cell > 0`, substitutes the Gouy-Stodola identity (`emergent_photonic_carnot_gouy_stodola_identity` with `Q_nonrad = 0`), and cancels `dN > 0` via `m41_nonneg_of_mul_nonneg_right` to obtain `q_e * v ≤ ((T_sun - T_cell) / T_sun) * E_ph`. Next proves `(T_sun - T_cell) / T_sun < 1` from `0 < T_cell` (`m41_neg_lt_zero_of_pos`, `m41_div_lt_iff_lt_mul`), yielding `q_e * v < E_ph` and dividing by `q_e > 0` (`m41_le_div_iff_mul_le`). Finally proves reversible saturation `dS_opt = 0 ↔ q_e * v = ((T_sun - T_cell)/T_sun) * E_ph` by cancelling `dN ≠ 0` and `T_cell ≠ 0`.

**Physical & Engineering Implications**: **Shockley-Queisser / Ross-Landsberg Photonic Carnot $V_{\mathrm{oc}}$ Limit**: Explains from first principles why a solar cell operating at finite temperature $T_{\mathrm{cell}} > 0$ can **never** achieve an open-circuit voltage equal to its bandgap $E_g / q_e$: radiative detailed balance with the $T_{\mathrm{sun}}$ thermal radiation bath imposes an unavoidable Carnot voltage deficit $(T_{\mathrm{cell}}/T_{\mathrm{sun}})(E_{\mathrm{ph}}/q_e)$ even at $100\%$ radiative quantum efficiency ($Q_{\mathrm{nonrad}} = 0$).

### 41.33 `emergent_photonic_nonradiative_eqe_power_efficiency_bound` (`Lines 29302–29364`) — *Emergent Optoelectronic & Photonic Thermodynamic Theorem*

**Lean 4.15.0 Signature**:
```lean
theorem emergent_photonic_nonradiative_eqe_power_efficiency_bound
    {E_ph q_e v dN_rad dN_nonrad T_cell T_sun : F}
    (hEph : (0 : F) < E_ph) (hNtot : (0 : F) < dN_rad + dN_nonrad)
    (hTcell : (0 : F) < T_cell) (hTsun : (0 : F) < T_sun)
    (h2nd :
      (0 : F) ≤
        ((E_ph - q_e * v) * dN_rad + E_ph * dN_nonrad) / T_cell -
        (E_ph * (dN_rad + dN_nonrad)) / T_sun) :
    (q_e * v) * dN_rad + ((E_ph - q_e * v) * dN_rad + E_ph * dN_nonrad) =
      E_ph * (dN_rad + dN_nonrad) ∧
    ((q_e * v) * dN_rad) / (E_ph * (dN_rad + dN_nonrad)) ≤ (T_sun - T_cell) / T_sun
```

**LaTeX Mathematical Statement**:
$$\begin{aligned} &(q_e\,v)\,\mathrm{d}N_{\mathrm{rad}} + \bigl((E_{\mathrm{ph}} - q_e\,v)\,\mathrm{d}N_{\mathrm{rad}} + E_{\mathrm{ph}}\,\mathrm{d}N_{\mathrm{nonrad}}\bigr) \;=\; E_{\mathrm{ph}}(\mathrm{d}N_{\mathrm{rad}} + \mathrm{d}N_{\mathrm{nonrad}}) \\ &\wedge\quad \eta_{\mathrm{PV}} \;:=\; \frac{(q_e\,v)\,\mathrm{d}N_{\mathrm{rad}}}{E_{\mathrm{ph}}(\mathrm{d}N_{\mathrm{rad}} + \mathrm{d}N_{\mathrm{nonrad}})} \;\le\; \frac{T_{\mathrm{sun}} - T_{\mathrm{cell}}}{T_{\mathrm{sun}}} \end{aligned}$$

**How It Is Proved**: Proves exact First-Law energy balance `W_elec + Q_cell = Q_sun` by regrouping `(q_e * v) * dN_rad + (E_ph - q_e * v) * dN_rad = E_ph * dN_rad` and factoring `E_ph * (dN_rad + dN_nonrad)`. Substitutes `Q_cell = Q_sun - W_elec` into `0 ≤ T_cell * (Q_cell / T_cell - Q_sun / T_sun)` to derive `W_elec ≤ ((T_sun - T_cell) / T_sun) * Q_sun`, then divides by `Q_sun = E_ph * (dN_rad + dN_nonrad) > 0` via `m41_mul_le_mul_of_nonneg_right` and `inv_pos`.

**Physical & Engineering Implications**: **Multi-Photon External Quantum Efficiency (EQE) Carnot Bound**: Extends the single-photon Carnot voltage limit to realistic solar cells with non-radiative SRH/Auger recombination ($\mathrm{d}N_{\mathrm{nonrad}} \ge 0$, $\mathrm{EQE} = \mathrm{d}N_{\mathrm{rad}}/(\mathrm{d}N_{\mathrm{rad}} + \mathrm{d}N_{\mathrm{nonrad}})$), proving exact First-Law photon energy accounting and bounding total power conversion efficiency $\eta_{\mathrm{PV}} \le 1 - T_{\mathrm{cell}}/T_{\mathrm{sun}}$.

### 41.34 `emergent_electroluminescent_led_cooling_carnot_bound` (`Lines 29379–29463`) — *Emergent Optoelectronic & Photonic Thermodynamic Theorem*

**Lean 4.15.0 Signature**:
```lean
theorem emergent_electroluminescent_led_cooling_carnot_bound
    {E_ph dN_emit W_elec T_cell T_hot : F}
    (hdN : (0 : F) < dN_emit)
    (hTcell : (0 : F) < T_cell) (hThot_gt : T_cell < T_hot)
    (h2nd : (0 : F) ≤ (E_ph * dN_emit) / T_hot - (E_ph * dN_emit - W_elec) / T_cell) :
    T_cell * ((E_ph * dN_emit) / T_hot - (E_ph * dN_emit - W_elec) / T_cell) =
      W_elec - ((T_hot - T_cell) / T_hot) * (E_ph * dN_emit) ∧
    ((T_hot - T_cell) / T_hot) * (E_ph * dN_emit) ≤ W_elec ∧
    (∀ q_e v : F, W_elec = (q_e * v) * dN_emit → ((T_hot - T_cell) / T_hot) * E_ph ≤ q_e * v) ∧
    (E_ph * dN_emit - W_elec) * (T_hot - T_cell) ≤ W_elec * T_cell
```

**LaTeX Mathematical Statement**:
$$\begin{aligned} &T_{\mathrm{cell}}\!\left(\frac{E_{\mathrm{ph}}\,\mathrm{d}N_{\mathrm{emit}}}{T_{\mathrm{hot}}} - \frac{E_{\mathrm{ph}}\,\mathrm{d}N_{\mathrm{emit}} - W_{\mathrm{elec}}}{T_{\mathrm{cell}}}\right) = W_{\mathrm{elec}} - \frac{T_{\mathrm{hot}} - T_{\mathrm{cell}}}{T_{\mathrm{hot}}}\,(E_{\mathrm{ph}}\,\mathrm{d}N_{\mathrm{emit}}) \\ &\wedge\; \frac{T_{\mathrm{hot}} - T_{\mathrm{cell}}}{T_{\mathrm{hot}}}\,(E_{\mathrm{ph}}\,\mathrm{d}N_{\mathrm{emit}}) \le W_{\mathrm{elec}} \;\wedge\; \left(W_{\mathrm{elec}} = q_e v\,\mathrm{d}N_{\mathrm{emit}} \Rightarrow \frac{T_{\mathrm{hot}} - T_{\mathrm{cell}}}{T_{\mathrm{hot}}}\,E_{\mathrm{ph}} \le q_e\,v\right) \\ &\wedge\; \underbrace{(E_{\mathrm{ph}}\,\mathrm{d}N_{\mathrm{emit}} - W_{\mathrm{elec}})}_{Q_{\mathrm{cool}}}\,(T_{\mathrm{hot}} - T_{\mathrm{cell}}) \;\le\; W_{\mathrm{elec}}\,T_{\mathrm{cell}} \end{aligned}$$

**How It Is Proved**: Proves `0 < T_hot` from `0 < T_cell < T_hot`. Expands `T_cell * ((E_ph * dN_emit) / T_hot - (E_ph * dN_emit - W_elec) / T_cell)` via `mul_sub`, `mul_div_cancel_left`, and `m41_sub_sub_eq_add_sub` into `W_elec - ((T_hot - T_cell) / T_hot) * (E_ph * dN_emit)`. Multiplies `h2nd` by `T_cell > 0` to obtain the electrical input floor `((T_hot - T_cell) / T_hot) * (E_ph * dN_emit) ≤ W_elec`, cancels `dN_emit > 0` (`m41_nonneg_of_mul_nonneg_right`) for the per-carrier sub-bandgap voltage floor, and multiplies by `T_hot > 0` (`m41_mul_le_mul_of_nonneg_left`) to prove the cross-multiplied Carnot refrigeration COP inequality `Q_cool * (T_hot - T_cell) ≤ W_elec * T_cell`.

**Physical & Engineering Implications**: **Weinstein-Berdahl Electroluminescent LED Optical Refrigeration Theorem**: Proves the thermodynamic dual of photovoltaic harvesting: a high-EQE LED forward-biased in the sub-bandgap window $\frac{T_{\mathrm{hot}} - T_{\mathrm{cell}}}{T_{\mathrm{hot}}} E_{\mathrm{ph}} \le q_e v < E_{\mathrm{ph}}$ absorbs lattice phonons to emit higher-energy photons ($E_{\mathrm{ph}} > q_e v$), acting as a solid-state optical heat pump whose Coefficient of Performance $\mathrm{COP} = Q_{\mathrm{cool}} / W_{\mathrm{elec}}$ is bounded above by the exact Carnot refrigerator limit $T_{\mathrm{cell}} / (T_{\mathrm{hot}} - T_{\mathrm{cell}})$!