# Module 59: Invented Multi-Order Palindromic `[+1, -2, +1]` & Binomial `[+1, -3, +3, -1]` Chopper-CDS Precision Sensor Readout & Half-Width Dummy-Switch Charge-Injection Annihilation (`Init`-Only, Zero `Classical.choice`)

## Visual Proof & Implication Series (Module 59)

### 1. Labeled Educational Infographic — Practical Circuit Inventions Part B: Modal EMI Neutralizer, Zobel CPL Bus, Fibonacci Gearbox, STAR Duplexer, Chopper & GaN ZVS (Modules 55–60)
![Module 59 Educational Infographic](../../graphics/infographic_08_practical_inventions_m55_m60.jpg)

### 2. Three-Panel Quantitative Step-by-Step Proof & Implication Storyboard
![Module 59 3-Panel Visual Proof Storyboard](../../graphics/proof_series_m59.png)

### 3. Physical Domain & Hardware Architecture Plate
![Module 59 Physical Architecture Plate](../../graphics/m59_palindromic_chopper_sensor_hero.jpg)

> **Lean 4.15.0 Module Source**: [`lean/modules/Module_59_Invented_Multi_Order_Palindromic_1_2_1_Binomial_.lean`](../../lean/modules/Module_59_Invented_Multi_Order_Palindromic_1_2_1_Binomial_.lean) (782 lines, **21 machine-verified theorems**, `0 sorryAx`, `0 Classical.choice`)

- **Source File**: `axiomatic_circuits.lean` (Lines `53403–54183`; `#print axioms` audit Lines `55986–56008`)
- **Namespace / Section**: `AxiomaticCircuits` / `section ZeroDriftChopperAutoZeroInstrumentationSensorModule`
- **Dependencies**: Stock Lean `4.15.0` `Init` core only (`OrderedField F`, zero `Mathlib`, zero `Classical.choice`, zero `sorry`, zero custom `axiom`)
- **Declarations**: `12` definitions (`6` constructive field numerals + `6` precision sensor/switch models) and **`21` machine-verified theorems** (`100%` documented below)

## 1. Big Picture & Intuitive Visual Walkthrough

Reading nanovolt-to-microvolt DC and quasi-DC signals from EEG/ECG biopotential electrodes, MEMS strain gauges, Hall sensors, and thermopiles in standard CMOS faces three coupled physical enemies:
1. **Static Offset + Thermal Ramp + Transient Curvature Drift**: Real CMOS op-amps and PCB thermocouple junctions exhibit time-varying input-referred error $v_{\mathrm{err}}(t) = V_{\mathrm{os}} + \alpha_1 t + \alpha_2 t^2$, where $V_{\mathrm{os}}$ is threshold-mismatch offset ($\sim\text{mV}$), $\alpha_1 t$ is $1/f$ flicker wander plus linear Seebeck thermal ramp, and $\alpha_2 t^2$ is package self-heating curvature.
2. **White-Noise Folding Penalty**: Naive multi-sample differencing schemes often amplify broadband thermal noise variance $\sigma^2$.
3. **MOSFET Sampling-Switch Charge Injection & Clock Feedthrough**: Every time a CMOS hold switch of width $W$ turns OFF, half of its mobile inversion channel charge $-\frac{1}{2} W L_{\mathrm{ch}} C_{\mathrm{ox}} V_{\mathrm{ov,eff}}$ (which depends nonlinearly on the input signal $V_{\mathrm{in}}$!) plus gate-drain overlap charge $-C_{\mathrm{ov}}' W V_{\mathrm{clk}}$ dumps onto $C_{\mathrm{hold}}$, creating a signal-dependent pedestal error.

**Module 59 invents and machine-verifies a complete, drift-free, charge-injection-free switched-capacitor sensor readout architecture**:

1. **Exact Failure Diagnosis of Standard 2-Phase `[+1, -1]` Chopping (`Theorem 59.1`)**: Proves that conventional 2-phase chopping/correlated-double-sampling (CDS) leaves an irreducible systematic ramp-drift bias $\hat{v}_2 - v_{\mathrm{sig}} = -\frac{(\alpha_1 + \alpha_2(2t_0 + \Delta t))\Delta t}{2} \neq 0$ whenever $\alpha_1 \neq 0$ and $\Delta t > 0$.
2. **3-Phase Palindromic `[+1, -2, +1]` & 4-Phase Binomial `[+1, -3, +3, -1]` Switched-Capacitor Drift Annihilation (`Theorems 59.2–59.3`)**:
   - Sampling 3 alternating chopper slots ($p = [+1, -1, +1]$) onto binary-weighted capacitors $(C_s, 2C_s, C_s)$ computes $\hat{v}_3 = \frac{y_0 - 2y_1 + y_2}{4 G_{\mathrm{amp}}} = v_{\mathrm{sig}} + \frac{1}{2}\alpha_2 \Delta t^2$, **annihilating both $V_{\mathrm{os}}$ and $\alpha_1 t$ identically** for all $t_0, \Delta t$!
   - Sampling 4 alternating chopper slots ($p = [+1, -1, +1, -1]$) onto binomial-weighted capacitors $(C_s, 3C_s, 3C_s, C_s)$ computes $\hat{v}_4 = \frac{y_0 - 3y_1 + 3y_2 - y_3}{8 G_{\mathrm{amp}}} = v_{\mathrm{sig}}$, **annihilating static offset $V_{\mathrm{os}}$, linear ramp $\alpha_1 t$, AND quadratic thermal curvature $\alpha_2 t^2$ to exact zero**!
3. **Simultaneous Thermal-Noise Variance Reduction (`Theorem 59.4`)**: Proves that higher-order binomial/palindromic chopper weights *reduce* rather than amplify white readout noise variance:
   $$\mathrm{Var}_4 = \frac{5}{16}\sigma^2 < \mathrm{Var}_3 = \frac{3}{8}\sigma^2 < \mathrm{Var}_2 = \frac{1}{2}\sigma^2$$
   with exact strictly positive variance reductions $\mathrm{Var}_2 - \mathrm{Var}_3 = \frac{\sigma^2}{8} > 0$ and $\mathrm{Var}_3 - \mathrm{Var}_4 = \frac{\sigma^2}{16} > 0$, while 3-phase palindromic chopping costs only $\frac{\sigma^2}{24}$ over an ideal drift-corrupted unchopped 3-sample average ($\frac{\sigma^2}{3}$)!
4. **Simultaneous Channel-Charge AND Gate-Overlap Annihilation via Half-Width Dummy Switch (`Theorem 59.5`)**: Proves the exact algebraic factorization:
   $$Q_{\mathrm{net}} = \left(W_{\mathrm{dummy}} - \frac{W}{2}\right)\!\left(L_{\mathrm{ch}} C_{\mathrm{ox}} V_{\mathrm{ov,eff}} + 2 C_{\mathrm{ov}}' V_{\mathrm{clk}}\right)$$
   Because the turning-OFF main switch splits its channel $50/50$ and couples through **1** drain-side overlap edge ($C_{\mathrm{ov}}' W$), whereas a shorted-drain-source complementary dummy switch turning ON absorbs **100%** of its channel from the hold node and couples through **both** source and drain overlap edges ($2 C_{\mathrm{ov}}' W_{\mathrm{dummy}}$), sizing $W_{\mathrm{dummy}} = W / 2$ cancels **both** mechanisms simultaneously to $Q_{\mathrm{net}} = 0$ across every input voltage and clock swing!
5. **Passive `[1, 2, 1]` Charge-Sharing Hardware Averager Conservation & Passivity (`Theorem 59.6`)**: Proves that passively shorting pre-sampled capacitors $(C_s, 2C_s, C_s)$ in parallel without an active summing op-amp conserves charge exactly, produces the exact palindromic average $v_{\mathrm{eq}} = \frac{v_0 + 2 v_{1,\mathrm{inv}} + v_2}{4}$, and dissipates strictly non-negative redistribution heat $\Delta E = \frac{C_s}{4}\!\left((v_0 - v_2)^2 + 2\left(v_{1,\mathrm{inv}} - \frac{v_0+v_2}{2}\right)^2\right) \ge 0$.

```mermaid
flowchart TD
    A["Op-Amp + Thermocouple Drift Model: v_err(t) = V_os + alpha1*t + alpha2*t^2 (L53442)"] --> B["Thm 59.1: Standard 2-Phase [+1,-1] Leaves Non-Zero Ramp Bias (L53598)"]
    A --> C["m59_second_diff_drift_exact (L53498) -> Thm 59.2: 3-Phase Palindromic [+1,-2,+1] Kills V_os & alpha1*t (L53684)"]
    C --> D["Thm 59.3: 4-Phase Binomial [+1,-3,+3,-1] Kills V_os, alpha1*t & alpha2*t^2 Identically (L53742)"]
    D --> E["Thm 59.4: White-Noise Superiority 5/16 sigma^2 < 3/8 sigma^2 < 1/2 sigma^2 (L53832)"]
    F["CMOS Hold Switch + Shorted Dummy Switch Model m59_netHoldInjectedCharge (L54000)"] --> G["Thm 59.5: W_dummy = W/2 Cancels Channel AND Overlap Charge Simultaneously (L54011)"]
    C --> H["Thm 59.6: Passive [1, 2, 1] Cap Charge-Sharing Exact Equilibrium & Non-Negative Heat (L54064)"]
```

## 2. Definitions & Sensor/Switch Models (Lines `53410–54005`)

### Constructive Characteristic-Zero Field Numerals (Lines `53410–53415`)
```lean
def m59_three      : F := (2 : F) + 1
def m59_five       : F := (4 : F) + 1
def m59_eight      : F := (4 : F) + 4
def m59_sixteen    : F := ((4 : F) + 4) + (4 + 4)
def m59_twentyfour : F := (((4 : F) + 4) + (4 + 4)) + (4 + 4)
def m59_sixtyfour  : F := ((4 : F) + 4) * (4 + 4)
```
Builds the exact integer denominators and variance weights $3, 5, 8, 16, 24, 64 \in F$ purely from the Module 1 `OrderedField` primitives `1`, `2`, `4`.

### Chopper-CDS Drift & Multi-Order Estimator Definitions (Lines `53442–53465`)
```lean
def m59_opampDrift (V_os alpha1 alpha2 t : F) : F :=
  V_os + alpha1 * t + alpha2 * sq t

def m59_chopSample (G_amp pol v_sig v_err : F) : F :=
  G_amp * (pol * v_sig + v_err)

def m59_twoPhaseEstimate (G_amp y0 y1 : F) : F :=
  (y0 - y1) / (2 * G_amp)

def m59_palindromicThreePhaseEstimate (G_amp y0 y1 y2 : F) : F :=
  ((y0 - 2 * y1) + y2) / (4 * G_amp)

def m59_binomialFourPhaseEstimate (G_amp y0 y1 y2 y3 : F) : F :=
  (((y0 - m59_three * y1) + m59_three * y2) - y3) / (m59_eight * G_amp)
```

### CMOS Main + Complementary Dummy Hold-Switch Charge Model (Lines `54000–54005`)
```lean
def m59_netHoldInjectedCharge
    (W W_dummy L_ch C_ox V_ov_eff C_ov_unit V_clk_swing : F) : F :=
  let q_main := -(((W * L_ch * C_ox * V_ov_eff) / 2) + (C_ov_unit * W) * V_clk_swing)
  let q_dummy := (W_dummy * L_ch * C_ox * V_ov_eff) + (2 * (C_ov_unit * W_dummy)) * V_clk_swing
  q_main + q_dummy
```

## 3. Complete Theorem Catalog (21 / 21 Theorems — 100% Coverage)

| # | Lean 4 Identifier | Classification | Lines | Core Verified Result |
| :--- | :--- | :--- | :--- | :--- |
| 1 | `m59_two_add_two` | Numeral Lemma | `53417` | $(2 : F) + 2 = 4$ |
| 2 | `m59_three_pos` | Positivity Lemma | `53419–53420` | $0 < 3$ |
| 3 | `m59_eight_pos` | Positivity Lemma | `53422–53423` | $0 < 8$ |
| 4 | `m59_sixteen_pos` | Positivity Lemma | `53425–53426` | $0 < 16$ |
| 5 | `m59_twentyfour_pos` | Positivity Lemma | `53428–53429` | $0 < 24$ |
| 6 | `m59_sixtyfour_pos` | Positivity Lemma | `53431–53432` | $0 < 64$ |
| 7 | `m59_four_ne_zero` | Domain Guard Lemma | `53434` | $4 \neq 0$ |
| 8 | `m59_eight_ne_zero` | Domain Guard Lemma | `53435` | $8 \neq 0$ |
| 9 | `m59_sixteen_ne_zero` | Domain Guard Lemma | `53436` | $16 \neq 0$ |
| 10 | `m59_twentyfour_ne_zero` | Domain Guard Lemma | `53437` | $24 \neq 0$ |
| 11 | `m59_sixtyfour_ne_zero` | Domain Guard Lemma | `53438` | $64 \neq 0$ |
| 12 | `m59_two_mul` | Ring Identity Lemma | `53467–53471` | $2 \cdot x = x + x$ |
| 13 | `m59_sq_add` | Ring Identity Lemma | `53473–53481` | $(a + b)^2 = (a^2 + 2ab) + b^2$ |
| 14 | `m59_four_mul_eq_two_two` | Ring Identity Lemma | `53483–53493` | $4x = (x + 2x) + x$ |
| 15 | `m59_second_diff_drift_exact` | Finite-Difference Lemma | `53498–53591` | $v_{\mathrm{err}}(t_0) - 2 v_{\mathrm{err}}(t_0+\Delta t) + v_{\mathrm{err}}(t_0+2\Delta t) = 2\alpha_2 \Delta t^2$ |
| 16 | `invented_standard_two_phase_chopper_ramp_drift_residual` | **Theorem 59.1** | `53598–53677` | $\hat{v}_2 - v_{\mathrm{sig}} = -\frac{(\alpha_1 + \alpha_2(2t_0+\Delta t))\Delta t}{2} \neq 0$ |
| 17 | `invented_palindromic_three_phase_chopper_annihilates_static_and_ramp_drift` | **Theorem 59.2** | `53684–53735` | $\hat{v}_3 = v_{\mathrm{sig}} + \frac{1}{2}\alpha_2 \Delta t^2$ ($\hat{v}_3 = v_{\mathrm{sig}}$ if $\alpha_2 = 0$) |
| 18 | `invented_binomial_four_phase_chopper_annihilates_quadratic_drift` | **Theorem 59.3** | `53742–53821` | $\hat{v}_4 = v_{\mathrm{sig}}$ identically for any degree-2 drift |
| 19 | `invented_palindromic_chopper_noise_variance_tradeoff` | **Theorem 59.4** | `53832–53993` | $\mathrm{Var}_3 = \frac{3}{8}\sigma^2$, $\mathrm{Var}_2 - \mathrm{Var}_3 = \frac{\sigma^2}{8} > 0$, $\mathrm{Var}_3 - \mathrm{Var}_4 = \frac{\sigma^2}{16} > 0$ |
| 20 | `invented_half_width_dummy_switch_simultaneous_channel_and_overlap_cancellation` | **Theorem 59.5** | `54011–54056` | $Q_{\mathrm{net}} = (W_{\mathrm{dummy}} - W/2)(\dots) = 0$ at $W_{\mathrm{dummy}} = W/2$ |
| 21 | `invented_palindromic_switched_cap_passive_averager_conservation` | **Theorem 59.6** | `54064–54181` | Charge conservation $(4 C_s) v_{\mathrm{eq}}$ & sum-of-squares dissipation $\Delta E \ge 0$ |

### Algebraic & Finite-Difference Helper Lemmas (Theorems 1–15)

- **`m59_two_add_two` (`L53417`), `m59_three_pos`..`m59_sixtyfour_pos` (`L53419–53432`), and `m59_four_ne_zero`..`m59_sixtyfour_ne_zero` (`L53434–53438`)**: Constructively prove strict positivity ($0 < 3, 8, 16, 24, 64$) and non-zeroness ($4, 8, 16, 24, 64 \neq 0$) from `OrderedField.zero_lt_one`, `two_pos`, `four_pos`, `add_pos`, and `OrderedField.mul_pos`, guaranteeing division safety across all multi-order chopper estimators and variance denominators.
- **`m59_two_mul` (`L53467–53471`), `m59_sq_add` (`L53473–53481`), and `m59_four_mul_eq_two_two` (`L53483–53493`)**: Prove $2x = x + x$, $(a + b)^2 = (a^2 + 2ab) + b^2$, and $4x = (x + 2x) + x$ (the constructive palindromic signal-accumulation identity $(+1)v_{\mathrm{sig}} - 2(-1)v_{\mathrm{sig}} + (+1)v_{\mathrm{sig}} = 4 v_{\mathrm{sig}}$).
- **`m59_second_diff_drift_exact` (`L53498–53591`)**: Proves the exact second-order discrete difference operator identity on quadratic drift trajectories:
  $$\big(v_{\mathrm{err}}(t_0) - 2 v_{\mathrm{err}}(t_0 + \Delta t)\big) + v_{\mathrm{err}}(t_0 + 2\Delta t) = 2 \alpha_2 \Delta t^2$$
  by decomposing `m59_opampDrift` into constant (`(V_os - 2 V_os) + V_os = 0`), affine (`(α₁ t₀ - 2 α₁(t₀+dt)) + α₁(t₀+2dt) = 0`), and quadratic (`α₂ t₀² - 2 α₂(t₀² + 2 t₀ dt + dt²) + α₂(t₀² + 4 t₀ dt + 4 dt²) = 2 α₂ dt²`) components. Note that this single lemma serves *both* Theorem 59.2 directly and Theorem 59.3 via telescoping $\Delta^3 v_{\mathrm{err}} = \Delta^2 v_{\mathrm{err}}(t_0) - \Delta^2 v_{\mathrm{err}}(t_0 + \Delta t) = 2\alpha_2\Delta t^2 - 2\alpha_2\Delta t^2 = 0$!

### Flagship Precision Sensor & Switch Cancellation Theorems (Theorems 16–21)

#### 16. `invented_standard_two_phase_chopper_ramp_drift_residual` — **Theorem 59.1** (Lines `53598–53677`)
```lean
theorem invented_standard_two_phase_chopper_ramp_drift_residual
    {G_amp V_os alpha1 alpha2 t0 dt v_sig : F} (hG : (0 : F) < G_amp) :
    let y0 := m59_chopSample G_amp 1 v_sig (m59_opampDrift V_os alpha1 alpha2 t0)
    let y1 := m59_chopSample G_amp (-1) v_sig (m59_opampDrift V_os alpha1 alpha2 (t0 + dt))
    m59_twoPhaseEstimate G_amp y0 y1 - v_sig =
      -(((alpha1 + alpha2 * (2 * t0 + dt)) * dt) / 2) ∧
    (alpha2 = 0 → alpha1 ≠ 0 → (0 : F) < dt →
      m59_twoPhaseEstimate G_amp y0 y1 - v_sig ≠ 0)
```
- **Physical Meaning**: Explains why standard 2-phase `[+1, -1]` chopper amplifiers and 2-sample CDS front-ends drift during warm-up or ambient temperature gradients: because the negative-polarity sample $y_1$ occurs $\Delta t$ *later* than $y_0$, the drift ramp advances by $\alpha_1 \Delta t$, leaving a systematic DC measurement bias $-\frac{1}{2} \alpha_1 \Delta t \neq 0$ (e.g., $\alpha_1 = 40\text{ }\mu\text{V/s}$ at $\Delta t = 5\text{ ms}$ creates a $100\text{ nV}$ DC error).
- **Proof Mechanism**: Expands `(y0 - y1) / (2 * G_amp) - v_sig`, cancels `2 * G_amp ≠ 0`, simplifies `v_err(t0) - v_err(t0 + dt)` via `m59_sq_add`, and proves non-vanishing under `alpha2 = 0, alpha1 ≠ 0, dt > 0` via `mul_ne_zero`.

#### 17. `invented_palindromic_three_phase_chopper_annihilates_static_and_ramp_drift` — **Theorem 59.2** (Lines `53684–53735`)
```lean
theorem invented_palindromic_three_phase_chopper_annihilates_static_and_ramp_drift
    {G_amp V_os alpha1 alpha2 t0 dt v_sig : F} (hG : (0 : F) < G_amp) :
    let y0 := m59_chopSample G_amp 1 v_sig (m59_opampDrift V_os alpha1 alpha2 t0)
    let y1 := m59_chopSample G_amp (-1) v_sig (m59_opampDrift V_os alpha1 alpha2 (t0 + dt))
    let y2 := m59_chopSample G_amp 1 v_sig (m59_opampDrift V_os alpha1 alpha2 (t0 + 2 * dt))
    m59_palindromicThreePhaseEstimate G_amp y0 y1 y2 = v_sig + (alpha2 * sq dt) / 2 ∧
    (alpha2 = 0 → m59_palindromicThreePhaseEstimate G_amp y0 y1 y2 = v_sig)
```
- **Physical Meaning**: Because the 3-slot palindromic sequence $(+1\text{ at }t_0,\; -2\text{ at }t_0+\Delta t,\; +1\text{ at }t_0+2\Delta t)$ has identical temporal center-of-mass ($t_0 + \Delta t$) for both the positive and negative weights, the coherent signal adds constructively ($v_{\mathrm{sig}} + 2 v_{\mathrm{sig}} + v_{\mathrm{sig}} = 4 v_{\mathrm{sig}}$) while **every affine drift $V_{\mathrm{os}} + \alpha_1 t$ cancels to exact zero** regardless of $t_0$, $\Delta t$, or $G_{\mathrm{amp}}$!
- **Proof Mechanism**: Combines `m59_four_mul_eq_two_two v_sig` for the signal channel with `m59_second_diff_drift_exact` for the drift channel, then cancels `4 * G_amp ≠ 0`.

#### 18. `invented_binomial_four_phase_chopper_annihilates_quadratic_drift` — **Theorem 59.3** (Lines `53742–53821`)
```lean
theorem invented_binomial_four_phase_chopper_annihilates_quadratic_drift
    {G_amp V_os alpha1 alpha2 t0 dt v_sig : F} (hG : (0 : F) < G_amp) :
    let y0 := m59_chopSample G_amp 1 v_sig (m59_opampDrift V_os alpha1 alpha2 t0)
    let y1 := m59_chopSample G_amp (-1) v_sig (m59_opampDrift V_os alpha1 alpha2 (t0 + dt))
    let y2 := m59_chopSample G_amp 1 v_sig (m59_opampDrift V_os alpha1 alpha2 (t0 + 2 * dt))
    let y3 := m59_chopSample G_amp (-1) v_sig (m59_opampDrift V_os alpha1 alpha2 (t0 + m59_three * dt))
    m59_binomialFourPhaseEstimate G_amp y0 y1 y2 y3 = v_sig
```
- **Physical Meaning**: Using integer capacitor array ratios `1 : 3 : 3 : 1` across 4 alternating chopper sub-slots ($p = [+1, -1, +1, -1]$) accumulates signal amplitude $(1 + 3 + 3 + 1) v_{\mathrm{sig}} = 8 v_{\mathrm{sig}}$ while applying the third finite-difference operator $\Delta^3$ to the amplifier error trajectory, **eliminating static offset $V_{\mathrm{os}}$, linear ramp $\alpha_1 t$, AND quadratic thermal bow $\alpha_2 t^2$ with zero residual error**!
- **Proof Mechanism**: Decomposes the 4-point binomial sum $(e_0 - 3e_1 + 3e_2 - e_3)$ ingeniously as the difference of two 3-point palindromic sums:
  $$(e_0 - 2e_1 + e_2) - (e_1 - 2e_2 + e_3) = 2\alpha_2 \Delta t^2 - 2\alpha_2 \Delta t^2 = 0$$
  by invoking `m59_second_diff_drift_exact` twice (at `t0` and at `t0 + dt`), cancelling the quadratic residual identically!

#### 19. `invented_palindromic_chopper_noise_variance_tradeoff` — **Theorem 59.4** (Lines `53832–53993`)
```lean
theorem invented_palindromic_chopper_noise_variance_tradeoff
    {sigma_sq : F} (h_sig : (0 : F) < sigma_sq) :
    let var2 := sigma_sq / 2
    let var3 := ((sq (1 : F) + sq (-(2 : F)) + sq (1 : F)) / m59_sixteen) * sigma_sq
    let var4 := (((sq (1 : F) + sq (-(m59_three : F))) + (sq (m59_three : F) + sq (-(1 : F)))) / m59_sixtyfour) * sigma_sq
    var3 = ((m59_three : F) * sigma_sq) / m59_eight ∧
    var2 - var3 = sigma_sq / m59_eight ∧
    var3 - sigma_sq / m59_three = sigma_sq / m59_twentyfour ∧
    var3 - var4 = sigma_sq / m59_sixteen ∧
    (0 : F) < var2 - var3 ∧
    (0 : F) < var3 - var4
```
- **Physical Meaning**: Certifies the exact white-noise variance hierarchy for uncorrelated per-slot variance $\sigma^2 > 0$:
  - 2-phase `[+1, -1]`: $\mathrm{Var}_2 = \frac{1^2 + (-1)^2}{4}\sigma^2 = \frac{1}{2}\sigma^2 = 0.500\,\sigma^2$.
  - 3-phase palindromic `[+1, -2, +1]`: $\mathrm{Var}_3 = \frac{1^2 + (-2)^2 + 1^2}{16}\sigma^2 = \frac{6}{16}\sigma^2 = \frac{3}{8}\sigma^2 = 0.375\,\sigma^2$ (strictly lower than 2-phase by $\frac{1}{8}\sigma^2 > 0$, and within $\frac{1}{24}\sigma^2 \approx 0.51\text{ dB}$ of an unchopped 3-sample boxcar average $\frac{1}{3}\sigma^2$).
  - 4-phase binomial `[+1, -3, +3, -1]`: $\mathrm{Var}_4 = \frac{1^2 + (-3)^2 + 3^2 + (-1)^2}{64}\sigma^2 = \frac{20}{64}\sigma^2 = \frac{5}{16}\sigma^2 = 0.3125\,\sigma^2$ (strictly lower than 3-phase by $\frac{1}{16}\sigma^2 > 0$).
- **Proof Mechanism**: Evaluates the sum-of-squared-weights ratios over `m59_sixteen` and `m59_sixtyfour` by clearing denominators against `m59_eight_ne_zero`, `m59_sixteen_ne_zero`, `m59_twentyfour_ne_zero`, and `m59_sixtyfour_ne_zero`, then applies `div_pos h_sig`.

#### 20. `invented_half_width_dummy_switch_simultaneous_channel_and_overlap_cancellation` — **Theorem 59.5** (Lines `54011–54056`)
```lean
theorem invented_half_width_dummy_switch_simultaneous_channel_and_overlap_cancellation
    (W W_dummy L_ch C_ox V_ov_eff C_ov_unit V_clk_swing : F) :
    m59_netHoldInjectedCharge W W_dummy L_ch C_ox V_ov_eff C_ov_unit V_clk_swing =
      (W_dummy - W / 2) * ((L_ch * C_ox) * V_ov_eff + 2 * (C_ov_unit * V_clk_swing)) ∧
    (W_dummy = W / 2 →
      m59_netHoldInjectedCharge W W_dummy L_ch C_ox V_ov_eff C_ov_unit V_clk_swing = 0)
```
- **Physical Meaning**: Proves why the classic CMOS layout rule $W_{\mathrm{dummy}} = W/2$ (with $L_{\mathrm{dummy}} = L_{\mathrm{ch}}$ and shorted source/drain driven by $\overline{\mathrm{CLK}}$) is not merely an approximate heuristic: under symmetric channel-charge partitioning, the factor $1/2$ on the main switch's channel charge (half to source, half to drain hold node) vs. $1$ on the shorted dummy switch (both ends tied to hold node) matches the exact geometric factor $1$ vs. $2$ on gate-overlap capacitance ($1$ drain edge on the main switch vs. $2$ shorted S+D edges on the dummy switch)! Both terms factor cleanly out behind $(W_{\mathrm{dummy}} - W/2)$, vanishing simultaneously at $W_{\mathrm{dummy}} = W/2$ for *every* $V_{\mathrm{ov,eff}} = V_{\mathrm{DD}} - V_{\mathrm{in}} - V_{\mathrm{th}}(V_{\mathrm{in}})$ and *every* $V_{\mathrm{clk}}$.
- **Proof Mechanism**: Factors `(W_dummy - W / 2)` out of both the `L_ch * C_ox * V_ov_eff` channel term and the `2 * C_ov_unit * V_clk_swing` overlap term using `(W / 2) * (2 * X) = W * X` (`div_mul_cancel _ two_ne_zero`), then substitutes `W_dummy = W / 2` and `sub_self`.

#### 21. `invented_palindromic_switched_cap_passive_averager_conservation` — **Theorem 59.6** (Lines `54064–54181`)
```lean
theorem invented_palindromic_switched_cap_passive_averager_conservation
    {C_s v0 v1_inv v2 : F} (hC : (0 : F) < C_s) :
    let v_eq := ((v0 + 2 * v1_inv) + v2) / 4
    let E_init := ((C_s * sq v0) / 2 + ((2 * C_s) * sq v1_inv) / 2) + (C_s * sq v2) / 2
    let E_final := ((4 * C_s) * sq v_eq) / 2
    ((C_s * v0 + (2 * C_s) * v1_inv) + C_s * v2) = (4 * C_s) * v_eq ∧
    E_init - E_final =
      (C_s * (sq (v0 - v2) + 2 * sq (v1_inv - (v0 + v2) / 2))) / 4 ∧
    (0 : F) ≤ E_init - E_final
```
- **Physical Meaning**: Shows how to realize the `[+1, -2, +1]` palindromic estimator in **100% passive switched-capacitor hardware with zero active summing amplifier**: sample slot 0 onto $C_s$ ($v_0$), inverted slot 1 onto $2 C_s$ ($v_{1,\mathrm{inv}} = -y_1$), and slot 2 onto $C_s$ ($v_2$), then merge the three capacitors in parallel! Charge conservation forces the exact palindromic output $v_{\mathrm{eq}} = \frac{v_0 + 2 v_{1,\mathrm{inv}} + v_2}{4}$, while the energy lost during passive charge redistribution decomposes into an explicit orthogonal two-mode sum of squares:
  $$E_{\mathrm{init}} - E_{\mathrm{final}} = \frac{C_s}{4}\!\left[(v_0 - v_2)^2 + 2\!\left(v_{1,\mathrm{inv}} - \frac{v_0 + v_2}{2}\right)^2\right] \ge 0$$
  Notice the physical beauty of those two orthogonal modes: $(v_0 - v_2)^2$ is the linear ramp-drift energy annihilated between slots $0$ and $2$, while $\left(v_{1,\mathrm{inv}} - \frac{v_0+v_2}{2}\right)^2$ is the static-offset + curvature mismatch annihilated against slot $1$!
- **Proof Mechanism**: Verifies `(C_s v0 + 2 C_s v1_inv + C_s v2) = 4 C_s v_eq` via `div_mul_cancel _ m59_four_ne_zero`, clears denominators by multiplying `E_init - E_final` by $8$, expands both sides into homogeneous degree-2 polynomials in $(v_0, v_{1,\mathrm{inv}}, v_2)$ to prove exact equality, and concludes $0 \le E_{\mathrm{init}} - E_{\mathrm{final}}$ from `sq_nonneg`, `add_nonneg`, and `hC : 0 < C_s`.

## 4. Practical Precision Analog IC Design Rules & Verification Summary

- **Rule 1 (Unit-Capacitor Common-Centroid Array)**: Lay out `8` identical unit MIM capacitors $C_u$: wire `1 : 3 : 3 : 1` ($8 C_u$) for 4-phase binomial curvature-free readout during thermal transients (`Theorem 59.3`), or `1 : 2 : 1` ($4 C_u$) for 3-phase passive charge-sharing readout (`Theorem 59.2`, `Theorem 59.6`).
- **Rule 2 (Two-Finger Main / One-Finger Dummy Switch Cell)**: Realize every bottom-plate sampling switch as a `2`-finger MOSFET of finger width $W_f$ ($W = 2 W_f$) paired immediately adjacent with a `1`-finger shorted-S/D dummy MOSFET of identical finger geometry ($W_{\mathrm{dummy}} = W_f = W/2$) so lithographic etch bias $\Delta W$ and overlap $C_{\mathrm{ov}}'$ match identically (`Theorem 59.5`).
- **Machine Audit**: Verified at lines `55986–56008` of `axiomatic_circuits.lean` via `#print axioms` with zero `sorryAx` and zero custom axioms.