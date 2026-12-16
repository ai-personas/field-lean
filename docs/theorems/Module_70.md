# Module 70: Shattering the `50%` Thin-Absorber Ceiling, "Loss Always Reduces Transmission", & Linear Sensor Scaling via Coherent Perfect Absorption (`Circuit Anti-Laser`), Loss-Induced Revival, & Exceptional-Point (`EP`) Sensors (`Init`-Only, Zero `Classical.choice`)

> **Module Navigation**: [← Previous Module: Module 69 — Zero-Quiescent-Current Passive Walsh–Hadamard Charge-Domain Wake-Up (`Module_69_Passive_Walsh_Hadamard_WakeUp.md`)](Module_69_Passive_Walsh_Hadamard_WakeUp.md) · [Theorem Encyclopedia Index (`THEOREM_ENCYCLOPEDIA_INDEX.md`)](../THEOREM_ENCYCLOPEDIA_INDEX.md) · [Next Module: Module 71 — Featherweight Piezo-Shunt Negative Dynamic Mass & Force Cloaking (`Module_71_Piezo_Negative_Mass_Force_Cloaking.md`) →](Module_71_Piezo_Negative_Mass_Force_Cloaking.md)

## Visual Proof & Implication Series (Module 70)

### 1. Labeled Educational Infographic — Shattering Classical Circuit No-Go Barriers Part B: Linvill-NIC Non-Foster Reactance, CRLH Pendry Superlens, Passive Walsh–Hadamard Wake-Up, Circuit Anti-Laser & EP3 Sensors, Piezo Negative Mass & Analog Ising Machines (Modules 67–72)
![Module 70 Educational Infographic](../../graphics/infographic_15_impossible_breakthroughs_m67_m72.jpg)

### 2. Three-Panel Quantitative Step-by-Step Proof & Implication Storyboard
![Module 70 3-Panel Visual Proof Storyboard](../../graphics/proof_series_m70.png)

### 3. Physical Domain & Hardware Architecture Plate
![Module 70 Physical Architecture Plate](../../graphics/m70_circuit_antilaser_cpa_ep3_hero.jpg)

> **Lean 4.15.0 Module Source**: [`lean/axiomatic_circuits.lean` (Lines `68752–70400`)](../../lean/axiomatic_circuits.lean) (1,648 lines, **49 machine-verified theorems**, `0 sorryAx`, `0 Classical.choice`)

- **Source File**: `axiomatic_circuits.lean` (Lines `68752–70400`; `#print axioms` machine audit Lines `95749–95797`; module slice `module_70.lean`)
- **Namespace / Section**: `AxiomaticCircuits` / `section LossInducedGainAntiLaserCoherentPerfectAbsorberAndEPAmplifierModule`
- **Ordered-Field Foundation**: Stock Lean `4.15.0` `Init` core over `variable {F : Type u} [OrderedField F]` (zero `Mathlib`, zero `Classical.choice`, zero `sorry`, zero custom `axiom`)
- **Declarations**: `0` structure(s), `9` definition(s) (`def`), and **`49` machine-verified theorems** (`37` algebraic/structural lemmas + `12` flagship physical breakthrough theorems — **100% documented below**)

## 1. Big Picture, Classical "Impossible" Barrier & Physical Breakthrough Walkthrough

Three deeply ingrained assumptions pervade classical wave electronics, RF/photonic absorbers, and resonant instrumentation: (1) **a sub-wavelength thin resistive sheet placed in a wave channel can absorb at most $50\%$ of an incident wave** (the Woltersdorff / Salisbury thin-absorber ceiling, because finite absorption requires non-zero voltage $v > 0$ across the sheet, which inevitably launches a co-propagating transmitted wave $w_{\mathrm{trans}} = v$!); (2) **adding resistive dissipation (`loss`) to a passive circuit always reduces signal amplitude and transmitted power**; and (3) **a small sensor perturbation $\varepsilon$ shifts resonant eigenfrequencies only linearly ($\Delta\omega \propto \varepsilon$)**.

**Module 70 shatters all three classical wave and sensing ceilings via Coherent Perfect Absorption (`Circuit Anti-Laser`), Passive & Active Loss-Induced Revival, and 2nd/3rd-Order Exceptional-Point (`EP₂` / `EP₃`) Jordan Sensors:**

1. **Exact $50\%$ Single-Port Thin-Sheet Ceiling vs. $100\%$ Two-Port Coherent Perfect Absorption (`Circuit Anti-Laser`) & $0\%$-Loss Transparency (`Theorems 70.1–70.5, 70.12`)**: Derives 2-port Fresnel wave scattering and exact wave-power unitarity from KCL + voltage continuity alone (`Theorem 70.1`), proves the universal single-port square-deficit ceiling
   $$\frac{1}{2} - \eta_{\mathrm{1port}} = \frac{(2 G_0 - G_s)^2}{2(2 G_0 + G_s)^2} \ge 0 \implies \eta_{\mathrm{1port}} \le 50\%$$
   (`Theorem 70.2`), and then shatters it under coherent dual-port illumination ($w_1 = w_2 = w_0$):
   $$1 - \eta_{\mathrm{2port}} = \frac{(2 G_0 - G_s)^2}{(2 G_0 + G_s)^2} \implies \text{at } G_s = 2 G_0:\; w_{\mathrm{out},1} = w_{\mathrm{out},2} = 0 \;\land\; \eta_{\mathrm{2port}} = 100\%!$$
   Even more remarkably, flipping Port-2 phase by $180^\circ$ ($w_2 = -w_0$, `Theorem 70.4`) pins a standing-wave node $v = 0$ directly onto the $G_s = 2 G_0$ resistor, routing **$100\%$ of wave power straight through the lossy resistor with $0\%$ Joule dissipation**, while continuous unit-circle phase control ($c^2 + s^2 = 1$, `Theorem 70.5`) modulates absorption linearly as $\eta_{\mathrm{CPA}}(\varphi) = \frac{1 + \cos\varphi}{2} \in [0, 1]$ with exact calorimetric First- and Second-Law bolometer closure (`Theorem 70.12`)!
2. **$100\%$-Passive Loss-Induced Signal Revival, Loss-Induced Waveguide Transparency (`LIT`) & Peng–Özdemir Lasing Revival (`Theorems 70.6–70.9`)**: In a reactively coupled passive resonator dimer ($G_1 v_1 + X_m v_2 = I_s$, $-X_m v_1 + G_2 v_2 = 0$), a lossless secondary ($G_2 = 0$) acts as a Fano anti-resonance trap pinning $v_1 = 0$ and blocking waveguide transmission (`w_trans(0) = 0`, opaque!). **Increasing passive resistive loss $0 < G_{2a} < G_{2b}$**:
   - **Unconditionally revives primary amplitude** $v_1(G_{2a}) < v_1(G_{2b})$ and **revives 2-port transmitted wave power** $G_0 w_{\mathrm{trans}}(G_{2a})^2 < G_0 w_{\mathrm{trans}}(G_{2b})^2$ (`Theorems 70.7, 70.9`),
   - **Strictly INCREASES power delivered to Resonator 2 itself** ($P_2(G_{2a}) < P_2(G_{2b})$) throughout the over-coupled regime $G_1 G_{2b} \le X_m^2$ via the exact quartic factorization `m70_overcoupled_power_diff_poly`,
   - And in a non-Hermitian gain-loss dimer (`Theorem 70.8`), adding loss past $X_m^2 / G_{\mathrm{gain}}$ **revives net positive lasing gain** $G_{\mathrm{net}}(G_{\mathrm{loss}}) = G_{\mathrm{gain}} - X_m^2 / G_{\mathrm{loss}} > 0$!
3. **Unbounded `EP₃ > EP₂ > Hermitian` Cube-Root & Square-Root Sensor Amplification (`Theorems 70.10–70.11`)**: Proves from $2\times 2$ and $3\times 3$ Jordan-block coupled-mode secular systems that a small measurand $\varepsilon \in (0, \kappa)$ produces $\Delta\omega_{\mathrm{EP2}}^2 = \kappa \varepsilon$ and $\Delta\omega_{\mathrm{EP3}}^3 = \kappa^2 \varepsilon$, establishing the strict sensitivity hierarchy
   $$\Delta\omega_{\mathrm{Herm}} = \varepsilon \;\; < \;\; \Delta\omega_{\mathrm{EP2}} = (\kappa\varepsilon)^{1/2} \;\; < \;\; \Delta\omega_{\mathrm{EP3}} = (\kappa^2\varepsilon)^{1/3}$$
   with unbounded enhancement ratios $\frac{\Delta\omega_{\mathrm{EP2}}^2}{\Delta\omega_{\mathrm{Herm}}^2} = \frac{\kappa}{\varepsilon} > M$ and $\frac{\Delta\omega_{\mathrm{EP3}}^3}{\Delta\omega_{\mathrm{Herm}}^3} = \left(\frac{\kappa}{\varepsilon}\right)^{\!2} > M^2$ proved constructively with **zero radical/root axioms**!

## 2. Circuit Architecture & Proof Dependency Mermaid Schematic

```mermaid
flowchart TD
  S50["1-Port Thin Sheet Limit: eta_1port <= 1/2 Always (Thms 70.1-70.2)"] --> CPA["2-Port Circuit Anti-Laser (G_s = 2*G_0): eta_CPA(phi) = (1 + cos phi)/2 -> 100% Absorption (0 deg) <-> 0% Loss Transparency (180 deg) (Thms 70.3-70.5, 70.12)"]
  FANO["Coupled Dimer Fano Trap (G_2 = 0): v_1 = 0, Waveguide Opaque w_trans = 0 (Thm 70.6)"] --> LIT["Loss-Induced Revival (0 < G_2a < G_2b): Adding Resistor Loss Revives v_1, P_2 (Over-Coupled), Waveguide LIT & Peng-Ozdemir Lasing! (Thms 70.7-70.9)"]
  JORD["Non-Hermitian Jordan Coalescence: EP_2 (dw^2 = kappa*eps) & EP_3 (dw^3 = kappa^2*eps) (Thm 70.10)"] --> SENS["Unbounded Sensor Gain Hierarchy: dw_Herm < dw_EP2 < dw_EP3, Gain (kappa/eps) -> infinity as eps -> 0 (Thm 70.11)"]
```

## 3. Three-Panel Visual Proof & Hardware Implication Storyboard Walkthrough

- **Panel (a) — $50\%$ Thin-Sheet Ceiling vs. $100\%$ Circuit Anti-Laser & $0\%$-Loss Wave Modulator (`Theorems 70.1–70.5, 70.12`)**: A single-sided wave on a thin resistor never exceeds $50\%$ absorption, yet symmetric 2-port illumination at $G_s = 2 G_0$ cancels both reflected+transmitted tails to zero ($100\%$ CPA) and toggles to $0\%$-loss transparency under $180^\circ$ phase shift.
- **Panel (b) — Passive Loss-Induced Transparency (`LIT`) & Peng–Özdemir Gain Revival (`Theorems 70.6–70.9`)**: When destructive Fano interference blocks a strongly coupled dimer ($G_2 = 0 \implies v_1 = 0$), intentionally increasing secondary damping $G_2$ quenches the dark mode, strictly *increasing* primary voltage, waveguide transmission, secondary power ($G_1 G_2 \le X_m^2$), and net active gain.
- **Panel (c) — `EP₂` Square-Root & `EP₃` Cube-Root Jordan Sensor Amplification (`Theorems 70.10–70.11`)**: Biasing a 2-mode or 3-mode unidirectional/PT-coupled resonator chain at an Exceptional Point transforms linear $\Delta\omega = \varepsilon$ scaling into $(\kappa\varepsilon)^{1/2}$ and $(\kappa^2\varepsilon)^{1/3}$, multiplying small-perturbation frequency splitting without bound.

## 4. Physical Structures & State-Space Definitions (`9` Declarations)

### 4.1 `m70_cube` (`def`, Lines `68760–68760`)

```lean
def m70_cube (x : F) : F := x * sq x
```

- **Physical & Mathematical Role**: Explicit `Init`-only polymorphic operator/constant `m70_cube` defined over `OrderedField F` (module lines `9–9`).

### 4.2 `m70_pow6` (`def`, Lines `68762–68762`)

```lean
def m70_pow6 (x : F) : F := sq (m70_cube x)
```

- **Physical & Mathematical Role**: Explicit `Init`-only polymorphic operator/constant `m70_pow6` defined over `OrderedField F` (module lines `11–11`).

### 4.3 `m70_cpaJunctionVoltage` (`def`, Lines `69022–69023`)

```lean
def m70_cpaJunctionVoltage (G_0 G_s w_1 w_2 : F) : F :=
  (2 * G_0 * (w_1 + w_2)) / (2 * G_0 + G_s)
```

- **Physical & Mathematical Role**: Exact junction voltage `v` across a sub-wavelength shunt resistive sheet `G_s` placed between two symmetric transmission-line / free-space wave ports of characteristic conductance `G_0` driven by counter-propagating incident voltage waves `w_1` and `w_2`.

### 4.4 `m70_cpaScatteredWave1` (`def`, Lines `69026–69027`)

```lean
def m70_cpaScatteredWave1 (G_0 G_s w_1 w_2 : F) : F :=
  m70_cpaJunctionVoltage G_0 G_s w_1 w_2 - w_1
```

- **Physical & Mathematical Role**: Outgoing scattered wave at Port 1 (`w_out1 = v - w_1`: reflection of `w_1` plus transmission of `w_2`).

### 4.5 `m70_cpaScatteredWave2` (`def`, Lines `69030–69031`)

```lean
def m70_cpaScatteredWave2 (G_0 G_s w_1 w_2 : F) : F :=
  m70_cpaJunctionVoltage G_0 G_s w_1 w_2 - w_2
```

- **Physical & Mathematical Role**: Outgoing scattered wave at Port 2 (`w_out2 = v - w_2`: transmission of `w_1` plus reflection of `w_2`).

### 4.6 `m70_dimerPrimaryVoltage` (`def`, Lines `69533–69534`)

```lean
def m70_dimerPrimaryVoltage (G_1 G_2 X_m I_s : F) : F :=
  (G_2 / (G_1 * G_2 + sq X_m)) * I_s
```

- **Physical & Mathematical Role**: Primary resonator voltage `v_1(G_2) = (G_2 / (G_1 * G_2 + sq X_m)) * I_s` in a reactively coupled 2-resonator dimer at resonance (`G_1 * v_1 + X_m * v_2 = I_s`, `-X_m * v_1 + G_2 * v_2 = 0`).

### 4.7 `m70_dimerSecondaryVoltage` (`def`, Lines `69537–69538`)

```lean
def m70_dimerSecondaryVoltage (G_1 G_2 X_m I_s : F) : F :=
  (X_m / (G_1 * G_2 + sq X_m)) * I_s
```

- **Physical & Mathematical Role**: Secondary quadrature resonator voltage `v_2(G_2) = (X_m / (G_1 * G_2 + sq X_m)) * I_s`.

### 4.8 `m70_dimerSecondaryPower` (`def`, Lines `69541–69542`)

```lean
def m70_dimerSecondaryPower (G_1 G_2 X_m I_s : F) : F :=
  G_2 * sq (m70_dimerSecondaryVoltage G_1 G_2 X_m I_s)
```

- **Physical & Mathematical Role**: Power absorbed/detected in Lossy Resonator 2: `P_2(G_2) = G_2 * sq (v_2(G_2))`.

### 4.9 `m70_pengEffectiveNetGain` (`def`, Lines `69857–69858`)

```lean
def m70_pengEffectiveNetGain (G_gain X_m G_loss : F) : F :=
  G_gain - sq X_m / G_loss
```

- **Physical & Mathematical Role**: Effective net lasing gain `G_net_gain(G_loss) = G_gain - sq X_m / G_loss` seen at Active Gain Resonator 1 (`-G_gain`) when loaded by Lossy Resonator 2 (`G_loss`) through coupling `X_m`.

## 5. Complete Machine-Verified Theorem Catalog (49 / 49 Theorems — 100% Coverage)

| # | Verbatim Lean 4 Identifier | Classification | Monolith Lines | Core Verified Statement |
| :--- | :--- | :--- | :--- | :--- |
| 1 | `m70_two_mul` | `OrderedField` Algebraic Lemma | `68764–68766` | `(2 : F) * x = x + x` |
| 2 | `m70_mul_two` | `OrderedField` Algebraic Lemma | `68768–68769` | `x * (2 : F) = x + x` |
| 3 | `m70_two_mul_two` | `OrderedField` Algebraic Lemma | `68771–68773` | `(2 : F) * 2 = 4` |
| 4 | `m70_eq_of_mul_left_cancel` | `OrderedField` Algebraic Lemma | `68775–68777` | `a = b` |
| 5 | `m70_eq_zero_of_sq_eq_zero` | `OrderedField` Algebraic Lemma | `68779–68792` | `x = 0` |
| 6 | `m70_sq_eq_zero_iff` | `OrderedField` Algebraic Lemma | `68794–68799` | `sq x = 0 ↔ x = 0` |
| 7 | `m70_div_self` | `OrderedField` Algebraic Lemma | `68801–68802` | `a / a = 1` |
| 8 | `m70_zero_div` | `OrderedField` Algebraic Lemma | `68804–68805` | `(0 : F) / b = 0` |
| 9 | `m70_div_ne_zero` | `OrderedField` Algebraic Lemma | `68807–68811` | `a / b ≠ 0` |
| 10 | `m70_div_nonneg` | `OrderedField` Algebraic Lemma | `68813–68815` | `(0 : F) ≤ a / b` |
| 11 | `m70_div_mul_div` | `OrderedField` Algebraic Lemma | `68817–68824` | `(a / b) * (c / d) = (a * c) / (b * d)` |
| 12 | `m70_sq_div` | `OrderedField` Algebraic Lemma | `68826–68827` | `sq (a / b) = sq a / sq b` |
| 13 | `m70_cube_div` | `OrderedField` Algebraic Lemma | `68829–68832` | `m70_cube (a / b) = m70_cube a / m70_cube b` |
| 14 | `m70_sub_div_sub` | `OrderedField` Algebraic Lemma | `68834–68842` | `a / b - c / d = (a * d - c * b) / (b * d)` |
| 15 | `m70_sub_div_same` | `OrderedField` Algebraic Lemma | `68844–68847` | `a / b - c / b = (a - c) / b` |
| 16 | `m70_add_div_same` | `OrderedField` Algebraic Lemma | `68849–68852` | `a / b + c / b = (a + c) / b` |
| 17 | `m70_mul_div_assoc` | `OrderedField` Algebraic Lemma | `68854–68855` | `a * (b / c) = (a * b) / c` |
| 18 | `m70_mul_div_mul_left` | `OrderedField` Algebraic Lemma | `68857–68862` | `(k * a) / (k * b) = a / b` |
| 19 | `m70_mul_div_mul_right` | `OrderedField` Algebraic Lemma | `68864–68867` | `(a * k) / (b * k) = a / b` |
| 20 | `m70_div_div_eq` | `OrderedField` Algebraic Lemma | `68869–68886` | `(a / b) / (c / d) = (a * d) / (b * c)` |
| 21 | `m70_sq_mul` | `OrderedField` Algebraic Lemma | `68888–68890` | `sq (a * b) = sq a * sq b` |
| 22 | `m70_sq_neg` | `OrderedField` Algebraic Lemma | `68892–68894` | `sq (-a) = sq a` |
| 23 | `m70_diff_of_squares` | `OrderedField` Algebraic Lemma | `68896–68902` | `(a + b) * (a - b) = sq a - sq b` |
| 24 | `m70_sq_add` | `OrderedField` Algebraic Lemma | `68904–68912` | `sq (a + b) = sq a + 2 * (a * b) + sq b` |
| 25 | `m70_sq_sub` | `OrderedField` Algebraic Lemma | `68914–68919` | `sq (a - b) = sq a - 2 * (a * b) + sq b` |
| 26 | `m70_sq_add_sub_four_mul` | `OrderedField` Algebraic Lemma | `68922–68941` | Fundamental wave-matching deficit identity: `(a + b)² - 4ab = (a - b)²`. |
| 27 | `m70_mul_le_mul_of_nonneg_left` | `OrderedField` Algebraic Lemma | `68943–68947` | `c * a ≤ c * b` |
| 28 | `m70_mul_le_mul_of_nonneg_right` | `OrderedField` Algebraic Lemma | `68949–68952` | `a * c ≤ b * c` |
| 29 | `m70_sq_lt_sq_of_pos` | `OrderedField` Algebraic Lemma | `68954–68960` | `sq a < sq b` |
| 30 | `m70_sq_le_sq_of_nonneg` | `OrderedField` Algebraic Lemma | `68962–68968` | `sq a ≤ sq b` |
| 31 | `m70_lt_of_sq_lt_sq` | `OrderedField` Algebraic Lemma | `68970–68981` | `a < b` |
| 32 | `m70_cube_pos` | `OrderedField` Algebraic Lemma | `68983–68984` | `(0 : F) < m70_cube a` |
| 33 | `m70_cube_le_cube_of_nonneg` | `OrderedField` Algebraic Lemma | `68986–68993` | `m70_cube a ≤ m70_cube b` |
| 34 | `m70_lt_of_cube_lt_cube` | `OrderedField` Algebraic Lemma | `68995–69006` | `a < b` |
| 35 | `m70_pow6_eq_cube_sq` | `OrderedField` Algebraic Lemma | `69008–69014` | `m70_pow6 x = m70_cube (sq x)` |
| 36 | `m70_wave_port_power_diff` | `OrderedField` Algebraic Lemma | `69036–69045` | Core Tellegen wave-port power identity: from voltage wave continuity `w_out = v - w_in` and d'Alembert port current `i_port = G_0 * (w_in - w_out)`, port... |
| 37 | `invented_two_port_thin_sheet_wave_kcl_and_power_unitarity` | **Theorem 70.1** | `69054–69125` | First-principles derivation of 2-port thin-sheet Fresnel wave scattering and exact wave power unitarity from KCL + voltage continuity alone (... |
| 38 | `invented_single_port_thin_absorber_fifty_percent_ceiling` | **Theorem 70.2** | `69139–69256` | Universal `50%` Single-Port Wave-Absorption Ceiling: For ANY positive transmission-line conductance `G_0 > 0`, ANY positive thin resistive sheet `G_s > 0`,... |
| 39 | `invented_two_port_coherent_perfect_absorber_antilaser_hundred_percent` | **Theorem 70.3** | `69269–69368` | Shattering the `50%` Ceiling via Coherent Perfect Absorption (`Circuit Anti-Laser`): Under symmetric in-phase two-port illumination `w_1 = w_0`, `w_2 = w_0`... |
| 40 | `invented_coherent_absorber_antisymmetric_zero_loss_transparency` | **Theorem 70.4** | `69378–69410` | `180°` Antisymmetric Standing-Wave Node & `0%`-Loss Transparency Through a Lossy Resistor: Under antisymmetric `180°` excitation (`w_1 = w_0`, `w_2 = -w_0`)... |
| 41 | `invented_coherent_absorber_continuous_phase_modulation_law` | **Theorem 70.5** | `69423–69526` | All-Linear Wave-on-Wave Coherent Phase Modulator (`0% → 50% → 100%` Extinction Law): At the CPA matching sheet `G_s = 2 * G_0` (`G_0 > 0`, `w_0 ≠ 0`), let... |
| 42 | `invented_coupled_resonator_dimer_kcl_and_fano_destructive_blocking` | **Theorem 70.6** | `69552–69612` | Coupled-Resonator Dimer KCL, Passive Power Balance, & Lossless-Secondary Fano Blocking: For two reactively coupled resonators (`G_1 * G_2 + sq X_m ≠ 0`): 1.... |
| 43 | `m70_overcoupled_power_diff_poly` | `OrderedField` Algebraic Lemma | `69616–69687` | Key polynomial cancellation for over-coupled secondary power revival: `b * (g * a + x)² - a * (g * b + x)² = (b - a) * (x² - g² * (a * b))`. |
| 44 | `invented_loss_induced_transmission_revival_in_coupled_dimer` | **Theorem 70.7** | `69705–69853` | 100%-Passive Counter-Intuitive Loss-Induced Amplitude & Signal-Power Revival: In a reactively coupled passive dimer (`G_1 > 0`, `X_m ≠ 0`, `I_s > 0`) as... |
| 45 | `invented_nonhermitian_gain_loss_dimer_dual_mode_and_lasing_revival` | **Theorem 70.8** | `69875–70034` | Non-Hermitian Gain-Loss Dimer Dual-Mode Amplification & Peng-Ozdemir Lasing Revival: For an active-gain resonator (`-G_gain`, `G_gain > 0`) coupled via... |
| 46 | `invented_two_port_bus_coupled_dimer_loss_induced_transparency` | **Theorem 70.9** | `70046–70084` | 2-Port Waveguide Loss-Induced Transparency (`LIT`): When Resonator 1 (internal conductance `G_1 ≥ 0`) shunts a 2-port transmission line of wave conductance... |
| 47 | `invented_ep2_and_ep3_jordan_secular_splitting_laws` | **Theorem 70.10** | `70102–70192` | First-Principles `EP_2` and `EP_3` Jordan-Block Coupled-Mode Secular Splitting Laws: 1. 2nd-Order Exceptional Point (`EP_2`): For coupled modes `(x_1, x_2)`... |
| 48 | `invented_exceptional_point_ep2_and_ep3_sensor_amplification` | **Theorem 70.11** | `70208–70312` | Shattering Linear Sensor Scaling (`Δω ∝ ε`): `EP_3 > EP_2 > Hermitian` Unbounded Sensitivity Hierarchy: For any small measurand perturbation... |
| 49 | `invented_cpa_bolometer_calorimetric_first_and_second_law` | **Theorem 70.12** | `70329–70397` | Coherent-Perfect-Absorber (`CPA`) Phase-Modulated Calorimetric Bolometer First & Second Law: When a CPA resistive sheet `G_s = 2 * G_0` (`G_0 > 0`,... |

### Detailed Theorem-by-Theorem Reference

#### 5.1 `m70_two_mul` — `OrderedField` Algebraic Lemma (Lines `68764–68766`, Slice `L13–L15`)

```lean
theorem m70_two_mul (x : F) : (2 : F) * x = x + x
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m70_two_mul (x : F) : (2 : F) * x = x + x` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 2-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.2 `m70_mul_two` — `OrderedField` Algebraic Lemma (Lines `68768–68769`, Slice `L17–L18`)

```lean
theorem m70_mul_two (x : F) : x * (2 : F) = x + x
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m70_mul_two (x : F) : x * (2 : F) = x + x` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 1-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`). Invokes `m70_two_mul`.

#### 5.3 `m70_two_mul_two` — `OrderedField` Algebraic Lemma (Lines `68771–68773`, Slice `L20–L22`)

```lean
theorem m70_two_mul_two : (2 : F) * 2 = 4
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m70_two_mul_two : (2 : F) * 2 = 4` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 2-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.4 `m70_eq_of_mul_left_cancel` — `OrderedField` Algebraic Lemma (Lines `68775–68777`, Slice `L24–L26`)

```lean
theorem m70_eq_of_mul_left_cancel {a b k : F} (hk : k ≠ 0) (h : k * a = k * b) : a = b
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m70_eq_of_mul_left_cancel {a b k : F} (hk : k ≠ 0) (h : k * a = k * b) : a = b` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 2-line `Init`-only proof using nonzero denominator clearing (`eq_of_mul_right_cancel` / `div_mul_cancel`).

#### 5.5 `m70_eq_zero_of_sq_eq_zero` — `OrderedField` Algebraic Lemma (Lines `68779–68792`, Slice `L28–L41`)

```lean
theorem m70_eq_zero_of_sq_eq_zero {x : F} (h : sq x = 0) : x = 0
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m70_eq_zero_of_sq_eq_zero {x : F} (h : sq x = 0) : x = 0` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 13-line `Init`-only proof using sum-of-squares positivity (`sq_nonneg` / `sq_pos_of_ne_zero`).

#### 5.6 `m70_sq_eq_zero_iff` — `OrderedField` Algebraic Lemma (Lines `68794–68799`, Slice `L43–L48`)

```lean
theorem m70_sq_eq_zero_iff {x : F} : sq x = 0 ↔ x = 0
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m70_sq_eq_zero_iff {x : F} : sq x = 0 ↔ x = 0` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 5-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`). Invokes `m70_eq_zero_of_sq_eq_zero`.

#### 5.7 `m70_div_self` — `OrderedField` Algebraic Lemma (Lines `68801–68802`, Slice `L50–L51`)

```lean
theorem m70_div_self {a : F} (ha : a ≠ 0) : a / a = 1
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m70_div_self {a : F} (ha : a ≠ 0) : a / a = 1` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 1-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.8 `m70_zero_div` — `OrderedField` Algebraic Lemma (Lines `68804–68805`, Slice `L53–L54`)

```lean
theorem m70_zero_div (b : F) : (0 : F) / b = 0
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m70_zero_div (b : F) : (0 : F) / b = 0` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 1-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.9 `m70_div_ne_zero` — `OrderedField` Algebraic Lemma (Lines `68807–68811`, Slice `L56–L60`)

```lean
theorem m70_div_ne_zero {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : a / b ≠ 0
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m70_div_ne_zero {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : a / b ≠ 0` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 4-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.10 `m70_div_nonneg` — `OrderedField` Algebraic Lemma (Lines `68813–68815`, Slice `L62–L64`)

```lean
theorem m70_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) : (0 : F) ≤ a / b
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m70_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) : (0 : F) ≤ a / b` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 2-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.11 `m70_div_mul_div` — `OrderedField` Algebraic Lemma (Lines `68817–68824`, Slice `L66–L73`)

```lean
theorem m70_div_mul_div (a b c d : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d)
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m70_div_mul_div (a b c d : F) (hb : b ≠ 0) (hd : d ≠ 0) : (a / b) * (c / d) = (a * c) / (b * d)` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 6-line `Init`-only proof using nonzero denominator clearing (`eq_of_mul_right_cancel` / `div_mul_cancel`), explicit `calc` equational chain.

#### 5.12 `m70_sq_div` — `OrderedField` Algebraic Lemma (Lines `68826–68827`, Slice `L75–L76`)

```lean
theorem m70_sq_div (a b : F) (hb : b ≠ 0) : sq (a / b) = sq a / sq b
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m70_sq_div (a b : F) (hb : b ≠ 0) : sq (a / b) = sq a / sq b` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 1-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`). Invokes `m70_div_mul_div`.

#### 5.13 `m70_cube_div` — `OrderedField` Algebraic Lemma (Lines `68829–68832`, Slice `L78–L81`)

```lean
theorem m70_cube_div (a b : F) (hb : b ≠ 0) :
    m70_cube (a / b) = m70_cube a / m70_cube b
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m70_cube_div (a b : F) (hb : b ≠ 0) : m70_cube (a / b) = m70_cube a / m70_cube b` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 2-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`). Invokes `m70_cube`, `m70_sq_div`, `m70_div_mul_div`.

#### 5.14 `m70_sub_div_sub` — `OrderedField` Algebraic Lemma (Lines `68834–68842`, Slice `L83–L91`)

```lean
theorem m70_sub_div_sub (a b c d : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b - c / d = (a * d - c * b) / (b * d)
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m70_sub_div_sub (a b c d : F) (hb : b ≠ 0) (hd : d ≠ 0) : a / b - c / d = (a * d - c * b) / (b * d)` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 7-line `Init`-only proof using nonzero denominator clearing (`eq_of_mul_right_cancel` / `div_mul_cancel`).

#### 5.15 `m70_sub_div_same` — `OrderedField` Algebraic Lemma (Lines `68844–68847`, Slice `L93–L96`)

```lean
theorem m70_sub_div_same (a c b : F) (hb : b ≠ 0) :
    a / b - c / b = (a - c) / b
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m70_sub_div_same (a c b : F) (hb : b ≠ 0) : a / b - c / b = (a - c) / b` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 2-line `Init`-only proof using nonzero denominator clearing (`eq_of_mul_right_cancel` / `div_mul_cancel`).

#### 5.16 `m70_add_div_same` — `OrderedField` Algebraic Lemma (Lines `68849–68852`, Slice `L98–L101`)

```lean
theorem m70_add_div_same (a c b : F) (hb : b ≠ 0) :
    a / b + c / b = (a + c) / b
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m70_add_div_same (a c b : F) (hb : b ≠ 0) : a / b + c / b = (a + c) / b` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 2-line `Init`-only proof using nonzero denominator clearing (`eq_of_mul_right_cancel` / `div_mul_cancel`).

#### 5.17 `m70_mul_div_assoc` — `OrderedField` Algebraic Lemma (Lines `68854–68855`, Slice `L103–L104`)

```lean
theorem m70_mul_div_assoc (a b c : F) : a * (b / c) = (a * b) / c
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m70_mul_div_assoc (a b c : F) : a * (b / c) = (a * b) / c` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 1-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.18 `m70_mul_div_mul_left` — `OrderedField` Algebraic Lemma (Lines `68857–68862`, Slice `L106–L111`)

```lean
theorem m70_mul_div_mul_left (k a b : F) (hk : k ≠ 0) (hb : b ≠ 0) :
    (k * a) / (k * b) = a / b
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m70_mul_div_mul_left (k a b : F) (hk : k ≠ 0) (hb : b ≠ 0) : (k * a) / (k * b) = a / b` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 4-line `Init`-only proof using nonzero denominator clearing (`eq_of_mul_right_cancel` / `div_mul_cancel`).

#### 5.19 `m70_mul_div_mul_right` — `OrderedField` Algebraic Lemma (Lines `68864–68867`, Slice `L113–L116`)

```lean
theorem m70_mul_div_mul_right (a b k : F) (hk : k ≠ 0) (hb : b ≠ 0) :
    (a * k) / (b * k) = a / b
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m70_mul_div_mul_right (a b k : F) (hk : k ≠ 0) (hb : b ≠ 0) : (a * k) / (b * k) = a / b` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 2-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`). Invokes `m70_mul_div_mul_left`.

#### 5.20 `m70_div_div_eq` — `OrderedField` Algebraic Lemma (Lines `68869–68886`, Slice `L118–L135`)

```lean
theorem m70_div_div_eq (a b c d : F) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    (a / b) / (c / d) = (a * d) / (b * c)
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m70_div_div_eq (a b c d : F) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) : (a / b) / (c / d) = (a * d) / (b * c)` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 16-line `Init`-only proof using nonzero denominator clearing (`eq_of_mul_right_cancel` / `div_mul_cancel`), explicit `calc` equational chain. Invokes `m70_div_ne_zero`, `m70_div_mul_div`, `m70_mul_div_mul_left`.

#### 5.21 `m70_sq_mul` — `OrderedField` Algebraic Lemma (Lines `68888–68890`, Slice `L137–L139`)

```lean
theorem m70_sq_mul (a b : F) : sq (a * b) = sq a * sq b
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m70_sq_mul (a b : F) : sq (a * b) = sq a * sq b` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 2-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.22 `m70_sq_neg` — `OrderedField` Algebraic Lemma (Lines `68892–68894`, Slice `L141–L143`)

```lean
theorem m70_sq_neg (a : F) : sq (-a) = sq a
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m70_sq_neg (a : F) : sq (-a) = sq a` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 2-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.23 `m70_diff_of_squares` — `OrderedField` Algebraic Lemma (Lines `68896–68902`, Slice `L145–L151`)

```lean
theorem m70_diff_of_squares (a b : F) : (a + b) * (a - b) = sq a - sq b
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m70_diff_of_squares (a b : F) : (a + b) * (a - b) = sq a - sq b` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 6-line `Init`-only proof using explicit `calc` equational chain.

#### 5.24 `m70_sq_add` — `OrderedField` Algebraic Lemma (Lines `68904–68912`, Slice `L153–L161`)

```lean
theorem m70_sq_add (a b : F) : sq (a + b) = sq a + 2 * (a * b) + sq b
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m70_sq_add (a b : F) : sq (a + b) = sq a + 2 * (a * b) + sq b` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 8-line `Init`-only proof using explicit `calc` equational chain. Invokes `m70_two_mul`.

#### 5.25 `m70_sq_sub` — `OrderedField` Algebraic Lemma (Lines `68914–68919`, Slice `L163–L168`)

```lean
theorem m70_sq_sub (a b : F) : sq (a - b) = sq a - 2 * (a * b) + sq b
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m70_sq_sub (a b : F) : sq (a - b) = sq a - 2 * (a * b) + sq b` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 5-line `Init`-only proof using explicit `calc` equational chain. Invokes `m70_sq_add`, `m70_sq_neg`.

#### 5.26 `m70_sq_add_sub_four_mul` — `OrderedField` Algebraic Lemma (Lines `68922–68941`, Slice `L171–L190`)

```lean
theorem m70_sq_add_sub_four_mul (a b : F) :
    sq (a + b) - 4 * (a * b) = sq (a - b)
```

- **Physical & Mathematical Statement**: Fundamental wave-matching deficit identity: `(a + b)² - 4ab = (a - b)²`.
- **Proof Mechanism**: Constructive 18-line `Init`-only proof using explicit `calc` equational chain. Invokes `m70_two_mul_two`, `m70_two_mul`, `m70_sq_add`, `m70_sq_sub`.

#### 5.27 `m70_mul_le_mul_of_nonneg_left` — `OrderedField` Algebraic Lemma (Lines `68943–68947`, Slice `L192–L196`)

```lean
theorem m70_mul_le_mul_of_nonneg_left {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) :
    c * a ≤ c * b
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m70_mul_le_mul_of_nonneg_left {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) : c * a ≤ c * b` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 3-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`). Invokes `hyst_sub_nonneg_iff`.

#### 5.28 `m70_mul_le_mul_of_nonneg_right` — `OrderedField` Algebraic Lemma (Lines `68949–68952`, Slice `L198–L201`)

```lean
theorem m70_mul_le_mul_of_nonneg_right {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) :
    a * c ≤ b * c
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m70_mul_le_mul_of_nonneg_right {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) : a * c ≤ b * c` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 2-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`). Invokes `m70_mul_le_mul_of_nonneg_left`.

#### 5.29 `m70_sq_lt_sq_of_pos` — `OrderedField` Algebraic Lemma (Lines `68954–68960`, Slice `L203–L209`)

```lean
theorem m70_sq_lt_sq_of_pos {a b : F} (ha : (0 : F) < a) (hab : a < b) :
    sq a < sq b
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m70_sq_lt_sq_of_pos {a b : F} (ha : (0 : F) < a) (hab : a < b) : sq a < sq b` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 5-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.30 `m70_sq_le_sq_of_nonneg` — `OrderedField` Algebraic Lemma (Lines `68962–68968`, Slice `L211–L217`)

```lean
theorem m70_sq_le_sq_of_nonneg {a b : F} (ha : (0 : F) ≤ a) (hab : a ≤ b) :
    sq a ≤ sq b
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m70_sq_le_sq_of_nonneg {a b : F} (ha : (0 : F) ≤ a) (hab : a ≤ b) : sq a ≤ sq b` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 5-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`). Invokes `hyst_le_trans`, `m70_mul_le_mul_of_nonneg_left`, `m70_mul_le_mul_of_nonneg_right`.

#### 5.31 `m70_lt_of_sq_lt_sq` — `OrderedField` Algebraic Lemma (Lines `68970–68981`, Slice `L219–L230`)

```lean
theorem m70_lt_of_sq_lt_sq {a b : F} (hb : (0 : F) ≤ b) (hsq : sq a < sq b) :
    a < b
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m70_lt_of_sq_lt_sq {a b : F} (hb : (0 : F) ≤ b) (hsq : sq a < sq b) : a < b` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 10-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`). Invokes `m70_sq_le_sq_of_nonneg`, `hyst_not_lt_iff_le`.

#### 5.32 `m70_cube_pos` — `OrderedField` Algebraic Lemma (Lines `68983–68984`, Slice `L232–L233`)

```lean
theorem m70_cube_pos {a : F} (ha : (0 : F) < a) : (0 : F) < m70_cube a
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m70_cube_pos {a : F} (ha : (0 : F) < a) : (0 : F) < m70_cube a` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 1-line `Init`-only proof using sum-of-squares positivity (`sq_nonneg` / `sq_pos_of_ne_zero`), strict ordered-field positivity closure (`OrderedField.mul_pos`, `add_pos`, `div_pos`).

#### 5.33 `m70_cube_le_cube_of_nonneg` — `OrderedField` Algebraic Lemma (Lines `68986–68993`, Slice `L235–L242`)

```lean
theorem m70_cube_le_cube_of_nonneg {a b : F} (ha : (0 : F) ≤ a) (hab : a ≤ b) :
    m70_cube a ≤ m70_cube b
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m70_cube_le_cube_of_nonneg {a b : F} (ha : (0 : F) ≤ a) (hab : a ≤ b) : m70_cube a ≤ m70_cube b` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 6-line `Init`-only proof using sum-of-squares positivity (`sq_nonneg` / `sq_pos_of_ne_zero`). Invokes `m70_cube`, `hyst_le_trans`, `m70_sq_le_sq_of_nonneg`, `m70_mul_le_mul_of_nonneg_right`, `m70_mul_le_mul_of_nonneg_left`.

#### 5.34 `m70_lt_of_cube_lt_cube` — `OrderedField` Algebraic Lemma (Lines `68995–69006`, Slice `L244–L255`)

```lean
theorem m70_lt_of_cube_lt_cube {a b : F} (hb : (0 : F) ≤ b)
    (hcube : m70_cube a < m70_cube b) : a < b
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m70_lt_of_cube_lt_cube {a b : F} (hb : (0 : F) ≤ b) (hcube : m70_cube a < m70_cube b) : a < b` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 10-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`). Invokes `m70_cube`, `m70_cube_le_cube_of_nonneg`, `hyst_not_lt_iff_le`.

#### 5.35 `m70_pow6_eq_cube_sq` — `OrderedField` Algebraic Lemma (Lines `69008–69014`, Slice `L257–L263`)

```lean
theorem m70_pow6_eq_cube_sq (x : F) : m70_pow6 x = m70_cube (sq x)
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m70_pow6_eq_cube_sq (x : F) : m70_pow6 x = m70_cube (sq x)` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 6-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`). Invokes `m70_pow6`, `m70_cube`.

#### 5.36 `m70_wave_port_power_diff` — `OrderedField` Algebraic Lemma (Lines `69036–69045`, Slice `L285–L294`)

```lean
theorem m70_wave_port_power_diff (G_0 v w_in w_out : F) (hw : w_out = v - w_in) :
    v * (G_0 * (w_in - w_out)) = G_0 * sq w_in - G_0 * sq w_out
```

- **Physical & Mathematical Statement**: Core Tellegen wave-port power identity: from voltage wave continuity `w_out = v - w_in` and d'Alembert port current `i_port = G_0 * (w_in - w_out)`, port input power decomposes as `v * i_port = G_0 * sq w_in - G_0 * sq w_out`.
- **Proof Mechanism**: Constructive 8-line `Init`-only proof using explicit `calc` equational chain. Invokes `m70_diff_of_squares`.

#### 5.37 `invented_two_port_thin_sheet_wave_kcl_and_power_unitarity` — **Theorem 70.1** (Lines `69054–69125`, Slice `L303–L374`)

```lean
theorem invented_two_port_thin_sheet_wave_kcl_and_power_unitarity
    {G_0 G_s w_1 w_2 : F} (hD : 2 * G_0 + G_s ≠ 0) :
    (∀ v : F,
      G_0 * (w_1 - (v - w_1)) + G_0 * (w_2 - (v - w_2)) = G_s * v ↔
        v = m70_cpaJunctionVoltage G_0 G_s w_1 w_2) ∧
    (G_0 * sq (m70_cpaScatteredWave1 G_0 G_s w_1 w_2) +
      G_0 * sq (m70_cpaScatteredWave2 G_0 G_s w_1 w_2) +
      G_s * sq (m70_cpaJunctionVoltage G_0 G_s w_1 w_2) =
      G_0 * sq w_1 + G_0 * sq w_2)
```

- **Physical & Mathematical Statement**: **Theorem 70.1 (`invented_two_port_thin_sheet_wave_kcl_and_power_unitarity`)**: First-principles derivation of 2-port thin-sheet Fresnel wave scattering and exact wave power unitarity from KCL + voltage continuity alone (`2 * G_0 + G_s ≠ 0`): 1. `(v, w_out1, w_out2)` satisfies exact KCL `G_0 * (w_1 - w_out1) + G_0 * (w_2 - w_out2) = G_s * v` and continuity `w_out1 = v - w_1`, `w_out2 = v - w_2` iff `v = m70_cpaJunctionVoltage G_0 G_s w_1 w_2`; 2. Outgoing wave powers plus sheet Joule dissipation equal total incident wave power identically: `G_0 * sq w_out1 + G_0 * sq w_out2 + G_s * sq v = G_0 * sq w_1 + G_0 * sq w_2`.
- **Proof Mechanism**: Constructive 63-line `Init`-only proof using nonzero denominator clearing (`eq_of_mul_right_cancel` / `div_mul_cancel`), explicit `calc` equational chain. Invokes `m70_two_mul`, `m70_cpaJunctionVoltage`, `m70_cpaScatteredWave1`, `m70_cpaScatteredWave2`, `m70_wave_port_power_diff`.

#### 5.38 `invented_single_port_thin_absorber_fifty_percent_ceiling` — **Theorem 70.2** (Lines `69139–69256`, Slice `L388–L505`)

```lean
theorem invented_single_port_thin_absorber_fifty_percent_ceiling
    {G_0 G_s w_in : F} (hG0 : (0 : F) < G_0) (hGs : (0 : F) < G_s) (hw : w_in ≠ 0) :
    let v := m70_cpaJunctionVoltage G_0 G_s w_in 0
    let w_refl := m70_cpaScatteredWave1 G_0 G_s w_in 0
    let w_trans := m70_cpaScatteredWave2 G_0 G_s w_in 0
    let eta_1port := (G_s * sq v) / (G_0 * sq w_in)
    v = (2 * G_0 * w_in) / (2 * G_0 + G_s) ∧
    w_refl = (-(G_s * w_in)) / (2 * G_0 + G_s) ∧
    w_trans = v ∧
    G_0 * sq w_refl + G_0 * sq w_trans + G_s * sq v = G_0 * sq w_in ∧
    (1 : F) / 2 - eta_1port = sq (2 * G_0 - G_s) / (2 * sq (2 * G_0 + G_s)) ∧
    eta_1port ≤ (1 : F) / 2 ∧
    (eta_1port = (1 : F) / 2 ↔ G_s = 2 * G_0)
```

- **Physical & Mathematical Statement**: **Theorem 70.2 (`invented_single_port_thin_absorber_fifty_percent_ceiling`)**: **Universal `50%` Single-Port Wave-Absorption Ceiling**: For ANY positive transmission-line conductance `G_0 > 0`, ANY positive thin resistive sheet `G_s > 0`, and ANY non-zero single-sided incident wave `w_in ≠ 0` (`w_2 = 0`): 1. Junction voltage is `v = (2 * G_0 * w_in) / (2 * G_0 + G_s)`, reflected wave is `w_refl = -(G_s * w_in) / (2 * G_0 + G_s)`, and transmitted wave is `w_trans = v`; 2. Exact 1-port wave power unitarity holds: `P_refl + P_trans + P_abs = P_in`; 3. Single-port absorption efficiency `η_1port = (G_s * sq v) / (G_0 * sq w_in)` obeys the exact universal square-deficit law: `1 / 2 - η_1port = sq (2 * G_0 - G_s) / (2 * sq (2 * G_0 + G_s))`; 4. Therefore `0 ≤ 1 / 2 - η_1port` (`η_1port ≤ 1 / 2`, **never exceeding `50%`!**) for EVERY `G_s > 0`, attaining `1 / 2` iff `G_s = 2 * G_0`.
- **Proof Mechanism**: Constructive 105-line `Init`-only proof using nonzero denominator clearing (`eq_of_mul_right_cancel` / `div_mul_cancel`), sum-of-squares positivity (`sq_nonneg` / `sq_pos_of_ne_zero`), strict ordered-field positivity closure (`OrderedField.mul_pos`, `add_pos`, `div_pos`), explicit `calc` equational chain. Invokes `m70_cpaJunctionVoltage`, `m70_cpaScatteredWave1`, `m70_cpaScatteredWave2`, `invented_two_port_thin_sheet_wave_kcl_and_power_unitarity`, `m70_sq_div`, `m70_mul_div_assoc`, `m70_sq_mul`.

#### 5.39 `invented_two_port_coherent_perfect_absorber_antilaser_hundred_percent` — **Theorem 70.3** (Lines `69269–69368`, Slice `L518–L617`)

```lean
theorem invented_two_port_coherent_perfect_absorber_antilaser_hundred_percent
    {G_0 G_s w_0 : F} (hG0 : (0 : F) < G_0) (hGs : (0 : F) < G_s) (hw0 : w_0 ≠ 0) :
    let v := m70_cpaJunctionVoltage G_0 G_s w_0 w_0
    let w_out1 := m70_cpaScatteredWave1 G_0 G_s w_0 w_0
    let w_out2 := m70_cpaScatteredWave2 G_0 G_s w_0 w_0
    w_out1 = (w_0 * (2 * G_0 - G_s)) / (2 * G_0 + G_s) ∧
    w_out2 = (w_0 * (2 * G_0 - G_s)) / (2 * G_0 + G_s) ∧
    (1 : F) - (G_s * sq v) / (2 * G_0 * sq w_0) =
      sq (2 * G_0 - G_s) / sq (2 * G_0 + G_s) ∧
    ((w_out1 = 0 ∧ w_out2 = 0) ↔ G_s = 2 * G_0) ∧
    (G_s * sq v = 2 * G_0 * sq w_0 ↔ G_s = 2 * G_0)
```

- **Physical & Mathematical Statement**: **Theorem 70.3 (`invented_two_port_coherent_perfect_absorber_antilaser_hundred_percent`)**: **Shattering the `50%` Ceiling via Coherent Perfect Absorption (`Circuit Anti-Laser`)**: Under symmetric in-phase two-port illumination `w_1 = w_0`, `w_2 = w_0` (`w_0 ≠ 0`, `G_0 > 0`, `G_s > 0`): 1. Outgoing scattered waves at both ports equal `w_0 * (2 * G_0 - G_s) / (2 * G_0 + G_s)`; 2. Total two-port absorption efficiency obeys the exact square-deficit law `1 - (G_s * sq v) / (2 * G_0 * sq w_0) = sq (2 * G_0 - G_s) / sq (2 * G_0 + G_s)`; 3. **Zero outgoing scattered waves at BOTH ports (`w_out1 = 0 ∧ w_out2 = 0`) holds iff `G_s = 2 * G_0`**; 4. **`100%` total wave absorption (`G_s * sq v = 2 * G_0 * sq w_0`) holds iff `G_s = 2 * G_0`**!
- **Proof Mechanism**: Constructive 89-line `Init`-only proof using nonzero denominator clearing (`eq_of_mul_right_cancel` / `div_mul_cancel`), sum-of-squares positivity (`sq_nonneg` / `sq_pos_of_ne_zero`), strict ordered-field positivity closure (`OrderedField.mul_pos`, `add_pos`, `div_pos`), explicit `calc` equational chain. Invokes `m70_cpaScatteredWave1`, `m70_cpaJunctionVoltage`, `m70_two_mul`, `m70_cpaScatteredWave2`, `invented_two_port_thin_sheet_wave_kcl_and_power_unitarity`, `m70_sq_div`, `m70_sq_mul`.

#### 5.40 `invented_coherent_absorber_antisymmetric_zero_loss_transparency` — **Theorem 70.4** (Lines `69378–69410`, Slice `L627–L659`)

```lean
theorem invented_coherent_absorber_antisymmetric_zero_loss_transparency
    {G_0 G_s w_0 : F} (hD : 2 * G_0 + G_s ≠ 0) :
    let v := m70_cpaJunctionVoltage G_0 G_s w_0 (-w_0)
    let w_out1 := m70_cpaScatteredWave1 G_0 G_s w_0 (-w_0)
    let w_out2 := m70_cpaScatteredWave2 G_0 G_s w_0 (-w_0)
    v = 0 ∧
    G_s * sq v = 0 ∧
    w_out1 = -w_0 ∧
    w_out2 = w_0 ∧
    G_0 * sq w_out1 + G_0 * sq w_out2 = 2 * G_0 * sq w_0
```

- **Physical & Mathematical Statement**: **Theorem 70.4 (`invented_coherent_absorber_antisymmetric_zero_loss_transparency`)**: **`180°` Antisymmetric Standing-Wave Node & `0%`-Loss Transparency Through a Lossy Resistor**: Under antisymmetric `180°` excitation (`w_1 = w_0`, `w_2 = -w_0`) on ANY thin absorber `G_s` (`2 * G_0 + G_s ≠ 0`, including the `100%`-absorbing CPA sheet `G_s = 2 * G_0`): 1. A voltage standing-wave node forms directly on the resistive sheet (`v = 0`); 2. Joule dissipation vanishes identically (`G_s * sq v = 0`, **`0%` absorption**); 3. Both waves pass straight through the lossy resistor with `100%` lossless transmission (`w_out1 = -w_0`, `w_out2 = w_0`, and `G_0 * sq w_out1 + G_0 * sq w_out2 = 2 * G_0 * sq w_0`).
- **Proof Mechanism**: Constructive 23-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`). Invokes `m70_cpaJunctionVoltage`, `m70_zero_div`, `m70_cpaScatteredWave1`, `m70_cpaScatteredWave2`, `invented_two_port_thin_sheet_wave_kcl_and_power_unitarity`, `m70_sq_neg`, `m70_two_mul`.

#### 5.41 `invented_coherent_absorber_continuous_phase_modulation_law` — **Theorem 70.5** (Lines `69423–69526`, Slice `L672–L775`)

```lean
theorem invented_coherent_absorber_continuous_phase_modulation_law
    {G_0 w_0 c s : F} (hG0 : (0 : F) < G_0) (hw0 : w_0 ≠ 0) (h_unit_circle : sq c + sq s = 1) :
    let G_s := 2 * G_0
    let v_re := m70_cpaJunctionVoltage G_0 G_s w_0 (w_0 * c)
    let v_im := m70_cpaJunctionVoltage G_0 G_s 0 (w_0 * s)
    let P_in := G_0 * (sq w_0 + sq (0 : F)) + G_0 * (sq (w_0 * c) + sq (w_0 * s))
    let P_abs := G_s * (sq v_re + sq v_im)
    P_in = 2 * G_0 * sq w_0 ∧
    P_abs = (2 * G_0 * sq w_0) * ((1 + c) / 2) ∧
    P_abs / P_in = (1 + c) / 2 ∧
    (0 : F) ≤ (1 + c) / 2 ∧
    (1 + c) / 2 ≤ 1
```

- **Physical & Mathematical Statement**: **Theorem 70.5 (`invented_coherent_absorber_continuous_phase_modulation_law`)**: **All-Linear Wave-on-Wave Coherent Phase Modulator (`0% → 50% → 100%` Extinction Law)**: At the CPA matching sheet `G_s = 2 * G_0` (`G_0 > 0`, `w_0 ≠ 0`), let Port 1 carry reference phasor `(w_0, 0)` and Port 2 carry phase-shifted equal-amplitude phasor `(w_0 * c, w_0 * s)` on the unit phase circle `sq c + sq s = 1` (`c = cos φ`, `s = sin φ`): 1. Total incident two-port phasor power is constant `P_in = 2 * G_0 * sq w_0`; 2. Absorbed phasor power `P_abs = G_s * (sq v_re + sq v_im)` obeys the exact phase modulation law `P_abs = (2 * G_0 * sq w_0) * ((1 + c) / 2)` (`η_CPA(c, s) = (1 + c) / 2`); 3. Modulation efficiency is bounded across `0 ≤ (1 + c) / 2 ≤ 1`, achieving `1` (`100%` CPA) at `c = 1` (`φ = 0°`), `1 / 2` (`50%`) at `c = 0` (`φ = ±90°`), and `0` (`0%` lossless transparency) at `c = -1` (`φ = 180°`).
- **Proof Mechanism**: Constructive 92-line `Init`-only proof using nonzero denominator clearing (`eq_of_mul_right_cancel` / `div_mul_cancel`), sum-of-squares positivity (`sq_nonneg` / `sq_pos_of_ne_zero`), strict ordered-field positivity closure (`OrderedField.mul_pos`, `add_pos`, `div_pos`), explicit `calc` equational chain. Invokes `m70_sq_eq_zero_iff`, `m70_sq_mul`, `m70_two_mul`, `m70_mul_two`, `m70_cpaJunctionVoltage`, `m70_mul_div_mul_left`, `m70_sq_add`.

#### 5.42 `invented_coupled_resonator_dimer_kcl_and_fano_destructive_blocking` — **Theorem 70.6** (Lines `69552–69612`, Slice `L801–L861`)

```lean
theorem invented_coupled_resonator_dimer_kcl_and_fano_destructive_blocking
    {G_1 G_2 X_m I_s : F} (hD : G_1 * G_2 + sq X_m ≠ 0) :
    let v_1 := m70_dimerPrimaryVoltage G_1 G_2 X_m I_s
    let v_2 := m70_dimerSecondaryVoltage G_1 G_2 X_m I_s
    G_1 * v_1 + X_m * v_2 = I_s ∧
    (-X_m) * v_1 + G_2 * v_2 = 0 ∧
    v_1 * I_s = G_1 * sq v_1 + G_2 * sq v_2 ∧
    (X_m ≠ 0 → m70_dimerPrimaryVoltage G_1 0 X_m I_s = 0 ∧
      m70_dimerPrimaryVoltage G_1 0 X_m I_s * I_s = 0)
```

- **Physical & Mathematical Statement**: **Theorem 70.6 (`invented_coupled_resonator_dimer_kcl_and_fano_destructive_blocking`)**: **Coupled-Resonator Dimer KCL, Passive Power Balance, & Lossless-Secondary Fano Blocking**: For two reactively coupled resonators (`G_1 * G_2 + sq X_m ≠ 0`): 1. `(v_1, v_2)` solves coupled-mode KCL `G_1 * v_1 + X_m * v_2 = I_s` and `-X_m * v_1 + G_2 * v_2 = 0`; 2. Input source power equals total Joule dissipation: `v_1 * I_s = G_1 * sq v_1 + G_2 * sq v_2`; 3. **Fano Destructive Blocking at Zero Secondary Loss (`G_2 = 0`, `X_m ≠ 0`)**: When Resonator 2 is completely lossless (`G_2 = 0`), destructive coupled-mode interference clamps primary resonator voltage AND input power to **identically zero** (`v_1 = 0` and `v_1 * I_s = 0`)!
- **Proof Mechanism**: Constructive 52-line `Init`-only proof using explicit `calc` equational chain. Invokes `m70_dimerPrimaryVoltage`, `m70_dimerSecondaryVoltage`, `m70_mul_div_assoc`, `m70_add_div_same`, `m70_div_self`, `m70_zero_div`.

#### 5.43 `m70_overcoupled_power_diff_poly` — `OrderedField` Algebraic Lemma (Lines `69616–69687`, Slice `L865–L936`)

```lean
theorem m70_overcoupled_power_diff_poly (g a b x : F) :
    b * sq (g * a + x) - a * sq (g * b + x) =
      (b - a) * (sq x - sq g * (a * b))
```

- **Physical & Mathematical Statement**: Key polynomial cancellation for over-coupled secondary power revival: `b * (g * a + x)² - a * (g * b + x)² = (b - a) * (x² - g² * (a * b))`.
- **Proof Mechanism**: Constructive 69-line `Init`-only proof using explicit `calc` equational chain. Invokes `m70_sq_add`, `m70_sq_mul`.

#### 5.44 `invented_loss_induced_transmission_revival_in_coupled_dimer` — **Theorem 70.7** (Lines `69705–69853`, Slice `L954–L1102`)

```lean
theorem invented_loss_induced_transmission_revival_in_coupled_dimer
    {G_1 G_2a G_2b X_m I_s : F}
    (hG1 : (0 : F) < G_1) (hXm : X_m ≠ 0) (hIs : (0 : F) < I_s)
    (hG2a : (0 : F) < G_2a) (hG2_lt : G_2a < G_2b) :
    let D_a := G_1 * G_2a + sq X_m
    let D_b := G_1 * G_2b + sq X_m
    let v_1a := m70_dimerPrimaryVoltage G_1 G_2a X_m I_s
    let v_1b := m70_dimerPrimaryVoltage G_1 G_2b X_m I_s
    let P_2a := m70_dimerSecondaryPower G_1 G_2a X_m I_s
    let P_2b := m70_dimerSecondaryPower G_1 G_2b X_m I_s
    v_1b - v_1a = (sq X_m * (G_2b - G_2a) * I_s) / (D_a * D_b) ∧
    v_1a < v_1b ∧
    P_2b - P_2a =
      ((sq X_m * sq I_s) * ((G_2b - G_2a) * (sq (sq X_m) - sq G_1 * (G_2a * G_2b)))) /
        (sq D_a * sq D_b) ∧
    (sq G_1 * (G_2a * G_2b) < sq (sq X_m) → P_2a < P_2b) ∧
    (G_1 * G_2b ≤ sq X_m → P_2a < P_2b) ∧
    (sq I_s / (4 * G_1) - P_2a =
      (sq I_s * sq (sq X_m - G_1 * G_2a)) / (4 * G_1 * sq D_a) ∧
     P_2a ≤ sq I_s / (4 * G_1))
```

- **Physical & Mathematical Statement**: **Theorem 70.7 (`invented_loss_induced_transmission_revival_in_coupled_dimer`)**: **100%-Passive Counter-Intuitive Loss-Induced Amplitude & Signal-Power Revival**: In a reactively coupled passive dimer (`G_1 > 0`, `X_m ≠ 0`, `I_s > 0`) as secondary loss conductance increases (`0 < G_2a < G_2b`): 1. **Unconditional Primary Voltage Revival**: Primary amplitude `v_1(G_2)` **strictly increases** with loss (`v_1(G_2a) < v_1(G_2b)`), with exact difference `v_1(G_2b) - v_1(G_2a) = (sq X_m * (G_2b - G_2a) * I_s) / ((G_1 * G_2a + sq X_m) * (G_1 * G_2b + sq X_m))`; 2. **Over-Coupled Secondary Absorbed-Power Revival**: Signal power `P_2(G_2) = G_2 * sq (v_2(G_2))` delivered into Lossy Resonator 2 obeys `P_2(G_2b) - P_2(G_2a) = ((sq X_m * sq I_s) * ((G_2b - G_2a) * (sq (sq X_m) - sq G_1 * (G_2a * G_2b)))) / (sq (G_1 * G_2a + sq X_m) * sq (G_1 * G_2b + sq X_m))`, so in the strongly coupled / over-coupled regime `sq G_1 * (G_2a * G_2b) < sq (sq X_m)` (in particular whenever `G_1 * G_2b ≤ sq X_m`), **increasing secondary loss `G_2` strictly INCREASES power delivered to Resonator 2 (`P_2(G_2a) < P_2(G_2b)`)**! 3. **Critical-Coupling Available-Power Ceiling**: For every `G_2 > 0`, `sq I_s / (4 * G_1) - P_2(G_2) = (sq I_s * sq (sq X_m - G_1 * G_2)) / (4 * G_1 * sq (G_1 * G_2 + sq X_m)) ≥ 0` (`P_2(G_2) ≤ sq I_s / (4 * G_1)`).
- **Proof Mechanism**: Constructive 129-line `Init`-only proof using sum-of-squares positivity (`sq_nonneg` / `sq_pos_of_ne_zero`), strict ordered-field positivity closure (`OrderedField.mul_pos`, `add_pos`, `div_pos`), explicit `calc` equational chain. Invokes `m70_dimerPrimaryVoltage`, `m70_sub_div_sub`, `m70_mul_div_assoc`, `m70_dimerSecondaryPower`, `m70_dimerSecondaryVoltage`, `m70_sq_mul`, `m70_sq_div`.

#### 5.45 `invented_nonhermitian_gain_loss_dimer_dual_mode_and_lasing_revival` — **Theorem 70.8** (Lines `69875–70034`, Slice `L1124–L1283`)

```lean
theorem invented_nonhermitian_gain_loss_dimer_dual_mode_and_lasing_revival
    {G_gain G_la G_lb X_m I_s : F}
    (hGg : (0 : F) < G_gain) (hXm : (0 : F) < X_m) (hIs : (0 : F) < I_s)
    (hGla : (0 : F) < G_la) (hGl_lt : G_la < G_lb) :
    let v_1 := fun G_l => m70_dimerPrimaryVoltage (-G_gain) G_l X_m I_s
    let v_2 := fun G_l => m70_dimerSecondaryVoltage (-G_gain) G_l X_m I_s
    (G_gain * G_lb < sq X_m →
      v_1 G_lb - v_1 G_la =
        (sq X_m * (G_lb - G_la) * I_s) /
          ((sq X_m - G_gain * G_la) * (sq X_m - G_gain * G_lb)) ∧
      v_2 G_lb - v_2 G_la =
        (X_m * G_gain * (G_lb - G_la) * I_s) /
          ((sq X_m - G_gain * G_la) * (sq X_m - G_gain * G_lb)) ∧
      v_1 G_la < v_1 G_lb ∧
      v_2 G_la < v_2 G_lb) ∧
    (G_gain * G_la < sq X_m → m70_pengEffectiveNetGain G_gain X_m G_la < 0) ∧
    (sq X_m < G_gain * G_lb → (0 : F) < m70_pengEffectiveNetGain G_gain X_m G_lb) ∧
    (m70_pengEffectiveNetGain G_gain X_m G_lb - m70_pengEffectiveNetGain G_gain X_m G_la =
      (sq X_m * (G_lb - G_la)) / (G_la * G_lb) ∧
     m70_pengEffectiveNetGain G_gain X_m G_la < m70_pengEffectiveNetGain G_gain X_m G_lb)
```

- **Physical & Mathematical Statement**: **Theorem 70.8 (`invented_nonhermitian_gain_loss_dimer_dual_mode_and_lasing_revival`)**: **Non-Hermitian Gain-Loss Dimer Dual-Mode Amplification & Peng-Ozdemir Lasing Revival**: For an active-gain resonator (`-G_gain`, `G_gain > 0`) coupled via `X_m > 0` to a variable-loss resonator (`G_loss > 0`): 1. **Sub-threshold dual-mode loss-induced amplification** (`0 < G_la < G_lb`, `G_gain * G_lb < sq X_m`, `I_s > 0`): In `-G_gain * v_1 + X_m * v_2 = I_s`, `-X_m * v_1 + G_loss * v_2 = 0`, increasing loss `G_loss` strictly amplifies **BOTH** `v_1` (`v_1(G_la) < v_1(G_lb)`) **AND** `v_2` (`v_2(G_la) < v_2(G_lb)`)! 2. **Peng-Ozdemir Loss-Induced Suppression & Revival of Net Lasing Gain**: - For moderate loss `0 < G_loss < sq X_m / G_gain` (`G_gain * G_loss < sq X_m`), `m70_pengEffectiveNetGain G_gain X_m G_loss < 0` (lasing is **suppressed** by passive loading); - For high loss `sq X_m < G_gain * G_loss`, **adding MORE loss decouples the lossy resonator and REVIVES net positive lasing gain (`0 < m70_pengEffectiveNetGain G_gain X_m G_loss`)**; - For ALL `0 < G_la < G_lb`, effective net gain strictly increases with loss: `m70_pengEffectiveNetGain G_gain X_m G_lb - m70_pengEffectiveNetGain G_gain X_m G_la = (sq X_m * (G_lb - G_la)) / (G_la * G_lb) > 0`!
- **Proof Mechanism**: Constructive 140-line `Init`-only proof using sum-of-squares positivity (`sq_nonneg` / `sq_pos_of_ne_zero`), strict ordered-field positivity closure (`OrderedField.mul_pos`, `add_pos`, `div_pos`), explicit `calc` equational chain. Invokes `m70_dimerPrimaryVoltage`, `m70_dimerSecondaryVoltage`, `m70_sub_div_sub`, `m70_mul_div_assoc`, `m70_pengEffectiveNetGain`, `m70_sub_div_same`.

#### 5.46 `invented_two_port_bus_coupled_dimer_loss_induced_transparency` — **Theorem 70.9** (Lines `70046–70084`, Slice `L1295–L1333`)

```lean
theorem invented_two_port_bus_coupled_dimer_loss_induced_transparency
    {G_0 G_1 G_2a G_2b X_m w_in : F}
    (hG0 : (0 : F) < G_0) (hG1 : (0 : F) ≤ G_1) (hXm : X_m ≠ 0) (hw : w_in ≠ 0)
    (hG2a : (0 : F) < G_2a) (hG2_lt : G_2a < G_2b) :
    let G_eff := 2 * G_0 + G_1
    let w_trans := fun G_2 => m70_dimerPrimaryVoltage G_eff G_2 X_m (2 * G_0 * w_in)
    w_trans 0 = 0 ∧
    G_0 * sq (w_trans 0) = 0 ∧
    G_0 * sq (w_trans G_2a) < G_0 * sq (w_trans G_2b)
```

- **Physical & Mathematical Statement**: **Theorem 70.9 (`invented_two_port_bus_coupled_dimer_loss_induced_transparency`)**: **2-Port Waveguide Loss-Induced Transparency (`LIT`)**: When Resonator 1 (internal conductance `G_1 ≥ 0`) shunts a 2-port transmission line of wave conductance `G_0 > 0` (`(2 * G_0 + G_1) * v_1 + X_m * v_2 = 2 * G_0 * w_in`, `-X_m * v_1 + G_2 * v_2 = 0` with `X_m ≠ 0`, `w_in ≠ 0`), the transmitted wave into matched Port 2 is `w_trans(G_2) = v_1(G_2)`: 1. At zero secondary loss (`G_2 = 0`), the channel is **completely opaque** (`w_trans(0) = 0`, transmitted power `G_0 * sq (w_trans(0)) = 0`); 2. For all `0 < G_2a < G_2b`, **increasing secondary loss `G_2` strictly INCREASES transmitted wave power** (`G_0 * sq (w_trans(G_2a)) < G_0 * sq (w_trans(G_2b))`)!
- **Proof Mechanism**: Constructive 30-line `Init`-only proof using sum-of-squares positivity (`sq_nonneg` / `sq_pos_of_ne_zero`), strict ordered-field positivity closure (`OrderedField.mul_pos`, `add_pos`, `div_pos`). Invokes `m70_dimerPrimaryVoltage`, `m70_zero_div`, `invented_loss_induced_transmission_revival_in_coupled_dimer`, `m70_sq_lt_sq_of_pos`, `m70_sq_mul`.

#### 5.47 `invented_ep2_and_ep3_jordan_secular_splitting_laws` — **Theorem 70.10** (Lines `70102–70192`, Slice `L1351–L1441`)

```lean
theorem invented_ep2_and_ep3_jordan_secular_splitting_laws
    {kappa eps dw x_1 x_2 x_3 : F} (hkappa : kappa ≠ 0) (hx1 : x_1 ≠ 0) :
    (((dw * x_1 - kappa * x_2 = 0) ∧ ((-eps) * x_1 + dw * x_2 = 0)) ↔
      (sq dw = kappa * eps ∧ x_2 = (dw / kappa) * x_1)) ∧
    (((dw * x_1 - kappa * x_2 = 0) ∧ (dw * x_2 - kappa * x_3 = 0) ∧
      ((-eps) * x_1 + dw * x_3 = 0)) ↔
      (m70_cube dw = sq kappa * eps ∧
       x_2 = (dw / kappa) * x_1 ∧
       x_3 = (sq dw / sq kappa) * x_1))
```

- **Physical & Mathematical Statement**: **Theorem 70.10 (`invented_ep2_and_ep3_jordan_secular_splitting_laws`)**: **First-Principles `EP_2` and `EP_3` Jordan-Block Coupled-Mode Secular Splitting Laws**: 1. **2nd-Order Exceptional Point (`EP_2`)**: For coupled modes `(x_1, x_2)` with non-trivial reference component `x_1 ≠ 0` and forward chiral coupling `kappa ≠ 0` perturbed by reverse measurand coupling `eps`, the `2 × 2` secular system `(dw * x_1 - kappa * x_2 = 0) ∧ (-eps * x_1 + dw * x_2 = 0)` holds **iff** `sq dw = kappa * eps ∧ x_2 = (dw / kappa) * x_1` (collapsing at `eps = 0` to `dw = 0 ∧ x_2 = 0`, i.e., a coalesced single Jordan eigenvector `(x_1, 0)`!). 2. **3rd-Order Exceptional Point (`EP_3`)**: For 3-mode chain `(x_1, x_2, x_3)` with `x_1 ≠ 0` and `kappa ≠ 0` perturbed by `eps`, the `3 × 3` secular system `(dw * x_1 - kappa * x_2 = 0) ∧ (dw * x_2 - kappa * x_3 = 0) ∧ (-eps * x_1 + dw * x_3 = 0)` holds **iff** `m70_cube dw = sq kappa * eps ∧ x_2 = (dw / kappa) * x_1 ∧ x_3 = (sq dw / sq kappa) * x_1` (collapsing at `eps = 0` to `dw = 0 ∧ x_2 = 0 ∧ x_3 = 0`, 3-fold Jordan coalescence!).
- **Proof Mechanism**: Constructive 82-line `Init`-only proof using nonzero denominator clearing (`eq_of_mul_right_cancel` / `div_mul_cancel`). Invokes `m70_mul_div_assoc`, `m70_cube`, `m70_sq_div`.

#### 5.48 `invented_exceptional_point_ep2_and_ep3_sensor_amplification` — **Theorem 70.11** (Lines `70208–70312`, Slice `L1457–L1561`)

```lean
theorem invented_exceptional_point_ep2_and_ep3_sensor_amplification
    {kappa eps dw_EP2 dw_EP3 : F}
    (heps_pos : (0 : F) < eps) (heps_lt_kappa : eps < kappa)
    (hEP2_pos : (0 : F) < dw_EP2) (hEP2_law : sq dw_EP2 = kappa * eps)
    (hEP3_pos : (0 : F) < dw_EP3) (hEP3_law : m70_cube dw_EP3 = sq kappa * eps) :
    let dw_Herm := eps
    sq dw_EP2 / sq dw_Herm = kappa / eps ∧
    (1 : F) < kappa / eps ∧
    dw_Herm < dw_EP2 ∧
    m70_cube dw_EP3 / m70_cube dw_Herm = sq (kappa / eps) ∧
    (1 : F) < sq (kappa / eps) ∧
    dw_Herm < dw_EP3 ∧
    m70_pow6 dw_EP3 / m70_pow6 dw_EP2 = kappa / eps ∧
    (1 : F) < m70_pow6 dw_EP3 / m70_pow6 dw_EP2 ∧
    dw_EP2 < dw_EP3 ∧
    (∀ M : F, (0 : F) < M → M * eps < kappa →
      M < sq dw_EP2 / sq dw_Herm ∧
      sq M < m70_cube dw_EP3 / m70_cube dw_Herm ∧
      M < m70_pow6 dw_EP3 / m70_pow6 dw_EP2)
```

- **Physical & Mathematical Statement**: **Theorem 70.11 (`invented_exceptional_point_ep2_and_ep3_sensor_amplification`)**: **Shattering Linear Sensor Scaling (`Δω ∝ ε`): `EP_3 > EP_2 > Hermitian` Unbounded Sensitivity Hierarchy**: For any small measurand perturbation `0 < eps < kappa` with Hermitian linear shift `dw_Herm = eps`, 2nd-order `EP_2` shift `dw_EP2 > 0` (`sq dw_EP2 = kappa * eps`), and 3rd-order `EP_3` shift `dw_EP3 > 0` (`m70_cube dw_EP3 = sq kappa * eps`): 1. **`EP_2` strictly dominates Hermitian sensing**: `sq dw_EP2 / sq dw_Herm = kappa / eps`, `1 < kappa / eps`, and `dw_Herm < dw_EP2`; 2. **`EP_3` strictly dominates Hermitian sensing**: `m70_cube dw_EP3 / m70_cube dw_Herm = sq (kappa / eps)`, `1 < sq (kappa / eps)`, and `dw_Herm < dw_EP3`; 3. **`EP_3` strictly dominates `EP_2` sensing**: `m70_pow6 dw_EP3 / m70_pow6 dw_EP2 = kappa / eps`, `1 < m70_pow6 dw_EP3 / m70_pow6 dw_EP2`, and `dw_EP2 < dw_EP3` (`dw_Herm < dw_EP2 < dw_EP3`); 4. **Unbounded Arbitrary-Gain Law**: For ANY target enhancement factor `M > 0`, whenever `M * eps < kappa`, `M < sq dw_EP2 / sq dw_Herm ∧ sq M < m70_cube dw_EP3 / m70_cube dw_Herm ∧ M < m70_pow6 dw_EP3 / m70_pow6 dw_EP2`!
- **Proof Mechanism**: Constructive 86-line `Init`-only proof using sum-of-squares positivity (`sq_nonneg` / `sq_pos_of_ne_zero`), strict ordered-field positivity closure (`OrderedField.mul_pos`, `add_pos`, `div_pos`). Invokes `m70_mul_div_mul_right`, `m70_lt_of_sq_lt_sq`, `m70_cube`, `m70_sq_div`, `m70_mul_div_mul_left`, `m70_sq_lt_sq_of_pos`, `m70_lt_of_cube_lt_cube`.

#### 5.49 `invented_cpa_bolometer_calorimetric_first_and_second_law` — **Theorem 70.12** (Lines `70329–70397`, Slice `L1578–L1646`)

```lean
theorem invented_cpa_bolometer_calorimetric_first_and_second_law
    {G_0 w_0 c s dt C_th T_0 T_1 T_ln G_th T_amb : F}
    (hG0 : (0 : F) < G_0) (hw0 : w_0 ≠ 0) (h_circle : sq c + sq s = 1)
    (hdt : (0 : F) < dt) (hGth : (0 : F) < G_th)
    (hTamb : (0 : F) < T_amb) (hTln_ge : T_amb ≤ T_ln)
    (h_evol :
      C_th * (T_1 - T_0) =
        dt * ((2 * G_0) *
          (sq (m70_cpaJunctionVoltage G_0 (2 * G_0) w_0 (w_0 * c)) +
           sq (m70_cpaJunctionVoltage G_0 (2 * G_0) 0 (w_0 * s)))) -
        dt * (G_th * (T_ln - T_amb))) :
    ((uThermal C_th T_1 T_amb - uThermal C_th T_0 T_amb) + qSinkStep dt G_th T_ln T_amb =
      dt * ((2 * G_0 * sq w_0) * ((1 + c) / 2))) ∧
    ((0 : F) ≤ dSUniverseStep C_th T_0 T_1 T_ln dt G_th T_amb) ∧
    (∀ (K : Nat) (U dJ dW : Nat → F),
      (∀ k : Nat, (U (k + 1) - U k) + dJ k = dW k) →
      (U K - U 0) + cumTrajectorySum dJ K = cumTrajectorySum dW K)
```

- **Physical & Mathematical Statement**: **Theorem 70.12 (`invented_cpa_bolometer_calorimetric_first_and_second_law`)**: **Coherent-Perfect-Absorber (`CPA`) Phase-Modulated Calorimetric Bolometer First & Second Law**: When a CPA resistive sheet `G_s = 2 * G_0` (`G_0 > 0`, `w_0 ≠ 0`) under unit-circle phase control `sq c + sq s = 1` deposits step wave Joule heat `Q_diss = dt * (G_s * (sq v_re + sq v_im))` (`dt > 0`) into a calorimeter evolving as `C_th * (T_1 - T_0) = Q_diss - dt * (G_th * (T_ln - T_amb))` (`0 < T_amb ≤ T_ln`, `G_th > 0`): 1. Exact step First-Law calorimetric balance: `(uThermal C_th T_1 T_amb - uThermal C_th T_0 T_amb) + qSinkStep dt G_th T_ln T_amb = dt * ((2 * G_0 * sq w_0) * ((1 + c) / 2))`; 2. Exact Second-Law Clausius universe entropy non-negativity: `0 ≤ dSUniverseStep C_th T_0 T_1 T_ln dt G_th T_amb`; 3. Exact `K`-step trajectory energy conservation across variable steps: `(U K - U 0) + cumTrajectorySum dJ K = cumTrajectorySum dW K`.
- **Proof Mechanism**: Constructive 52-line `Init`-only proof using exact discrete Clausius-Fourier thermal entropy decomposition (`dSUniverseStep` / `uThermal`), nonzero denominator clearing (`eq_of_mul_right_cancel` / `div_mul_cancel`), sum-of-squares positivity (`sq_nonneg` / `sq_pos_of_ne_zero`), strict ordered-field positivity closure (`OrderedField.mul_pos`, `add_pos`, `div_pos`). Invokes `invented_coherent_absorber_continuous_phase_modulation_law`, `m70_div_nonneg`.

## 6. Practical Hardware Engineering Design Rules & Verification Audit Summary

- **Rule 1 (Linear Wave-on-Wave RF/Photonic Modulator Without Nonlinear Transistors)**: Place a matched shunt resistive film $R_s = 1/G_s = Z_0 / 2$ ($G_s = 2 G_0$, `Theorems 70.3–70.5`) at the center of a 2-port transmission line; phase-modulating a weak control beam $\varphi \in [0, \pi]$ modulates total absorbed/transmitted power continuously from $100\%$ extinction to $0\%$ insertion loss.
- **Rule 2 (Over-Coupled Sensor Readout Damping Criterion)**: When reading out a strongly coupled secondary sensor tank ($X_m^2 > G_1 G_2$, `Theorem 70.7`), *do not* under-load the secondary below $G_{2,\mathrm{crit}} = X_m^2 / G_1$; increasing readout load conductance up to $X_m^2 / G_1$ simultaneously boosts primary bus transmission and secondary detected power $P_2$.
- **Rule 3 (`EP₃` Micro-Perturbation Sensor Architecture)**: Couple three matched $LC$ tanks unidirectional-chirally via two CMOS gyrator/isolator stages (`Module 62`, forward rate $\kappa > 0$) so the measurand $\varepsilon \ll \kappa$ closes the $3 \to 1$ feedback loop (`Theorems 70.10–70.11`), yielding $(\kappa / \varepsilon)^{2/3}\times$ frequency-shift amplification over a single resonant sensor.
- **Machine-Checked Axiom Audit**: Every public theorem in `Module 70` is audited via `#print axioms` at lines `95749–95797` of `lean/axiomatic_circuits.lean` under stock Lean `4.15.0` with **zero `sorryAx`**, **zero `Classical.choice`**, and **zero custom axioms**.

> **Module Navigation**: [← Previous Module: Module 69 — Zero-Quiescent-Current Passive Walsh–Hadamard Charge-Domain Wake-Up (`Module_69_Passive_Walsh_Hadamard_WakeUp.md`)](Module_69_Passive_Walsh_Hadamard_WakeUp.md) · [Theorem Encyclopedia Index (`THEOREM_ENCYCLOPEDIA_INDEX.md`)](../THEOREM_ENCYCLOPEDIA_INDEX.md) · [Next Module: Module 71 — Featherweight Piezo-Shunt Negative Dynamic Mass & Force Cloaking (`Module_71_Piezo_Negative_Mass_Force_Cloaking.md`) →](Module_71_Piezo_Negative_Mass_Force_Cloaking.md)
