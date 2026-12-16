# Module 21: Coupled Electro-Thermal Self-Heating, Curie Magnetothermal Discrete Gradients, & Emergent Clausius Second-Law Entropy

## Visual Proof & Implication Series (Module 21)

### 1. Labeled Educational Infographic — Gouy-Stodola Exergy Destruction, 3D Maxwell-Yee Exact Sequence & Batteries/Hall Circulators (Modules 21–36)
![Module 21 Educational Infographic](../../graphics/infographic_11_exergy_3d_yee_circulator_m21_m36.jpg)

### 2. Three-Panel Quantitative Step-by-Step Proof & Implication Storyboard
![Module 21 3-Panel Visual Proof Storyboard](../../graphics/proof_series_m21.png)

### 3. Physical Domain & Hardware Architecture Plate
![Module 21 Physical Architecture Plate](../../graphics/m21_28_third_law_thermal_barrier.jpg)

> **Lean 4.15.0 Module Source**: [`lean/modules/Module_21_Coupled_Electro_Thermal_Self_Heating_Curie_Magne.lean`](../../lean/modules/Module_21_Coupled_Electro_Thermal_Self_Heating_Curie_Magne.lean) (658 lines, **16 machine-verified theorems**, `0 sorryAx`, `0 Classical.choice`)


**Source File:** [`lean/axiomatic_circuits.lean`](../../lean/axiomatic_circuits.lean) (Lines `6190–6846`)  
**Lean Section:** `ElectroThermalEntropyModule`  
**Declarations:** `0` structures, `13` definitions (`def`), `16` theorems (`0` `private theorem`s) — **29 total declarations (100% documented)**

![Thermoelectric & Electro-Thermal Physics](../../graphics/fig_09_thermoelectric_photonic_carnot.jpg)

## Intuitive Visual Walkthrough

In purely electrical circuit theory (Modules 1–20), dissipated electrical power $Q_{\text{diss}}$ simply leaves the electromagnetic energy ledger. In real hardware, $Q_{\text{diss}}$ does not vanish—it excites crystal lattice phonons, raising local device temperature $T$ according to calorimetry $C_{\text{th}}(T_1 - T_0) = Q_{\text{diss}} - \Delta t\, G_{\text{th}}(T_{\text{eff}} - T_{\text{amb}})$, which feeds straight back into electrical and magnetic constitutive parameters!

Module 21 formalizes three tightly coupled pillars of electro-magneto-thermal physics from pure `OrderedField` algebra:
1. **Electro-Thermal PTC & NTC Thermistors**: Metallic Matthiessen PTC resistors $R_{\text{PTC}}(T) = R_0(1 + \alpha_T \Delta T + \beta_T \Delta T^2)$ exhibit strictly increasing resistance ($dR/dT > 0$) that provides self-protecting negative thermal feedback (and remain strictly positive for *all* $T$ whenever the completed-square discriminant $4\beta_T - \alpha_T^2 > 0$ holds), whereas rational semiconductor NTC thermistors $R_{\text{NTC}}(T) = R_\infty + \frac{R_0 B}{T + B}$ exhibit strictly decreasing resistance ($dR/dT < 0$) that provides turn-on inrush limiting or positive-feedback hot-spot runaway.
2. **Singularity-Free 2D Curie–Weiss Magnetothermal Discrete Gradients**: When a ferromagnetic inductor self-heats toward its Curie temperature $T_C$, spontaneous magnetization order $\theta(T) \ge 0$ collapses while current $i$ changes. Even when total flux change $\Phi(i_1, \theta_1) - \Phi(i_0, \theta_0) = 0$ vanishes identically, the midpoint-temperature isothermal flux increment $\Delta\Phi_{\text{iso}}$ is proved **strictly non-zero** whenever $i_1 \neq i_0$ because vacuum inductance $L_\infty > 0$ persists above $T_C$. Using the exact discrete Leibniz product rule (`bilinear_midpoint_diff`), electrical work splits cleanly into $\Delta U_{\text{Curie}}$ plus reversible **magnetocaloric spin-lattice heat** $Q_{\text{mc}}$, which cancels identically against $-Q_{\text{mc}}$ in the core's thermal balance.
3. **Emergent Clausius Second Law of Thermodynamics**: Evaluating device entropy at the logarithmic-mean temperature $T_{\ln} > 0$ and clearing $(T_{\ln} T_{\text{amb}})$ transforms $\Delta S_{\text{univ}} = \Delta S_{\text{device}} + Q_{\text{sink}}/T_{\text{amb}}$ identically into a sum of two non-negative terms—electrical dissipation entropy $Q_{\text{diss}}/T_{\ln} \ge 0$ plus quadratic Fourier heat-conduction entropy $\Delta t\, G_{\text{th}}(T_{\ln} - T_{\text{amb}})^2 / (T_{\ln} T_{\text{amb}}) \ge 0$—deriving the Second Law $\Delta S_{\text{univ}} \ge 0$ (and strict irreversibility $\Delta S_{\text{univ}} > 0$) with **zero** Second-Law axioms!

```mermaid
flowchart TD
    PTC["PTC & NTC Thermo-Resistors (Matthiessen PTC dR/dT > 0, Discriminant 4*beta - alpha^2 > 0; Rational NTC dR/dT < 0)"] --> DISS["Positive Electrical Dissipation (0 <= Q_diss)"]
    LEIB["2D Discrete Leibniz Rule (a1*b1 - a0*b0 = a_mid*db + da*b_mid)"] --> CURIE["Curie Magnetothermal Discrete Gradient (curieIsoFluxDiff != 0 even when dPhi_total = 0 near T_Curie)"]
    CURIE --> QMC["Reversible Magnetocaloric Exchange (+Q_mc in Magnetic Core cancels -Q_mc in Thermal Lattice)"]
    DISS --> CAL["First-Law Calorimetry Evolution (C_th*(T1 - T0) - Q_mc + Q_sink = Q_diss)"]
    QMC --> CAL
    CAL --> CLAUS["Algebraic Clausius-Fourier Identity (dS_univ = Q_diss/T_ln + dt*G_th*(T_ln - T_amb)^2 / (T_ln*T_amb))"]
    CLAUS --> LAW2["Emergent Clausius Second Law (0 <= dS_univ unconditionally; 0 < dS_univ whenever Q_diss > 0 or T_ln != T_amb)"]
```

## Structures & Definitions Reference

### `rMatthiessenPTC` (`def`, Lines `6199–6200`)

```lean
def rMatthiessenPTC (R0 alphaT betaT T T0 : F) : F :=
  R0 * (1 + alphaT * (T - T0) + betaT * sq (T - T0))
```

**Mathematical Formulation:**
$$R_{\text{PTC}}(T) = R_0 \Bigl(1 + \alpha_T (T - T_0) + \beta_T (T - T_0)^2\Bigr)$$

**Physical Role:** Matthiessen positive-temperature-coefficient (PTC) metallic / thermistor resistance law combining residual impurity scattering $R_0$, linear acoustic-phonon scattering ($\alpha_T \ge 0$), and quadratic anharmonic lattice scattering ($\beta_T \ge 0$).

### `rQuadraticPTC` (`def`, Lines `6204–6205`)

```lean
def rQuadraticPTC (R0 gammaT T T_min : F) : F :=
  R0 * (1 + gammaT * sq (T - T_min))
```

**Mathematical Formulation:**
$$R_{\text{quad}}(T) = R_0 \Bigl(1 + \gamma_T (T - T_{\min})^2\Bigr)$$

**Physical Role:** Minimum-centered quadratic PTC resistance law, strictly positive across all temperatures $T \in F$ whenever $R_0 > 0$ and $\gamma_T \ge 0$.

### `rRationalNTC` (`def`, Lines `6349–6350`)

```lean
def rRationalNTC (R_inf R_0 B T : F) : F :=
  R_inf + (R_0 * B) / (T + B)
```

**Mathematical Formulation:**
$$R_{\text{NTC}}(T) = R_\infty + \frac{R_0 B}{T + B}$$

**Physical Role:** Division-safe rational negative-temperature-coefficient (NTC) semiconductor thermistor resistance law ($R_\infty \ge 0, R_0 > 0, B > 0$), smoothly capturing carrier-activation conductance growth over arbitrary `OrderedField F` without transcendental exponentials.

### `uThermal` (`def`, Lines `6410–6411`)

```lean
def uThermal (C_th T T_amb : F) : F :=
  C_th * (T - T_amb)
```

**Mathematical Formulation:**
$$U_{\text{th}}(T) = C_{\text{th}} (T - T_{\text{amb}})$$

**Physical Role:** Calorimetric internal thermal phonon energy stored in a lumped device heat capacity $C_{\text{th}}$ referenced to ambient bath temperature $T_{\text{amb}}$.

### `qSinkStep` (`def`, Lines `6415–6416`)

```lean
def qSinkStep (dt G_th T_eff T_amb : F) : F :=
  dt * (G_th * (T_eff - T_amb))
```

**Mathematical Formulation:**
$$Q_{\text{sink}} = \Delta t \, G_{\text{th}} (T_{\text{eff}} - T_{\text{amb}})$$

**Physical Role:** Discrete Fourier heat-conduction energy transferred from the device at effective temperature $T_{\text{eff}}$ into the isothermal ambient reservoir $T_{\text{amb}}$ through thermal conductance $G_{\text{th}}$ over step $\Delta t$.

### `uCurie` (`def`, Lines `6474–6475`)

```lean
def uCurie (L_inf E_sat0 i theta g : F) : F :=
  (L_inf * sq i) / (1 + 1) + E_sat0 * (theta * g)
```

**Mathematical Formulation:**
$$U_{\text{Curie}}(i, \theta, g) = \frac{L_\infty i^2}{2} + E_{\text{sat}0} \, \theta \, g$$

**Physical Role:** Two-variable Curie–Weiss magnetothermal stored magnetic energy combining temperature-invariant vacuum/air-core inductance $L_\infty$ with ferromagnetic domain energy $E_{\text{sat}0}\,\theta(T)\,g(i)$, where $\theta(T) \ge 0$ is the thermal spontaneous-magnetization order parameter ($\theta \to 0$ above the Curie point $T_C$).

### `phiCurie` (`def`, Lines `6479–6480`)

```lean
def phiCurie (L_inf Phi_sat0 i theta s : F) : F :=
  L_inf * i + Phi_sat0 * (theta * s)
```

**Mathematical Formulation:**
$$\Phi_{\text{Curie}}(i, \theta, s) = L_\infty i + \Phi_{\text{sat}0} \, \theta \, s$$

**Physical Role:** Two-variable Curie–Weiss magnetothermal total flux linkage combining linear air-core flux $L_\infty i$ and thermally modulated saturating ferromagnetic core flux $\Phi_{\text{sat}0}\,\theta(T)\,s(i)$.

### `curieIsoFluxDiff` (`def`, Lines `6484–6485`)

```lean
def curieIsoFluxDiff (L_inf Phi_sat0 i0 i1 theta0 theta1 s0 s1 : F) : F :=
  L_inf * (i1 - i0) + Phi_sat0 * (((theta1 + theta0) / 2) * (s1 - s0))
```

**Mathematical Formulation:**
$$\Delta \Phi_{\text{iso}} = L_\infty (i_1 - i_0) + \Phi_{\text{sat}0} \left(\frac{\theta_1 + \theta_0}{2}\right) (s_1 - s_0)$$

**Physical Role:** Midpoint-temperature isothermal flux increment isolating the pure current-driven flux change at frozen midpoint magnetization order $(\theta_1 + \theta_0)/2$. Serves as the strictly non-singular denominator for the coupled magnetothermal discrete gradient.

### `iBarCurie` (`def`, Lines `6533–6539`)

```lean
def iBarCurie [DecidableEq F]
    (L_inf Phi_sat0 i0 i1 theta0 theta1 s0 s1 i_bar_core : F) : F :=
  if i1 = i0 then i0
  else
    (L_inf * (i1 - i0) * ((i1 + i0) / 2) +
      (Phi_sat0 * (((theta1 + theta0) / 2) * (s1 - s0))) * i_bar_core) /
    curieIsoFluxDiff L_inf Phi_sat0 i0 i1 theta0 theta1 s0 s1
```

**Mathematical Formulation:**
$$\bar{i}_L = \begin{cases} i_0, & i_1 = i_0, \\[6pt] \dfrac{L_\infty (i_1 - i_0)\frac{i_1 + i_0}{2} + \Phi_{\text{sat}0}\frac{\theta_1 + \theta_0}{2}(s_1 - s_0)\,\bar{i}_{\text{core}}}{\Delta \Phi_{\text{iso}}}, & i_1 \neq i_0. \end{cases}$$

**Physical Role:** Singularity-free coupled path-average Curie inductor current combining the air-core midpoint current $(i_1 + i_0)/2$ with the 1D isothermal core secant $\bar{i}_{\text{core}}$, guaranteed total and division-safe across Curie-point self-heating.

### `qMagnetocaloric` (`def`, Lines `6546–6547`)

```lean
def qMagnetocaloric (Phi_sat0 E_sat0 theta0 theta1 s0 s1 g0 g1 i_bar_L : F) : F :=
  (i_bar_L * (Phi_sat0 * ((s1 + s0) / 2)) - E_sat0 * ((g1 + g0) / 2)) * (theta1 - theta0)
```

**Mathematical Formulation:**
$$Q_{\text{mc}} = \left(\bar{i}_L \, \Phi_{\text{sat}0} \frac{s_1 + s_0}{2} - E_{\text{sat}0} \frac{g_1 + g_0}{2}\right)(\theta_1 - \theta_0)$$

**Physical Role:** Reversible magnetocaloric heat released from the ferromagnetic spin system into the thermal phonon lattice during a coupled $(i_0, \theta_0) \to (i_1, \theta_1)$ transition (converging in the continuum limit to $W_{\text{co,core}}(i)\,d\theta$ and vanishing identically on isothermal steps $\theta_1 = \theta_0$).

### `qMagnetocaloricSpin` (`def`, Lines `6551–6552`)

```lean
def qMagnetocaloricSpin (Phi_sat0 E_sat0 theta0 theta1 s0 s1 g0 g1 i_bar_L : F) : F :=
  (E_sat0 * ((g1 + g0) / 2) - i_bar_L * (Phi_sat0 * ((s1 + s0) / 2))) * (theta1 - theta0)
```

**Mathematical Formulation:**
$$Q_{\text{mc,spin}} = -Q_{\text{mc}} = \left(E_{\text{sat}0} \frac{g_1 + g_0}{2} - \bar{i}_L \, \Phi_{\text{sat}0} \frac{s_1 + s_0}{2}\right)(\theta_1 - \theta_0)$$

**Physical Role:** Sign-flipped spin-directed magnetocaloric work absorbed by the magnetic spin subsystem from the thermal lattice, so that $\Delta U_{\text{Curie}} = \Delta t (\bar{v}_L \bar{i}_L) + Q_{\text{mc,spin}}$.

### `dSDeviceStep` (`def`, Lines `6727–6728`)

```lean
def dSDeviceStep (C_th T0 T1 T_ln : F) : F :=
  (C_th * (T1 - T0)) / T_ln
```

**Mathematical Formulation:**
$$\Delta S_{\text{device}} = \frac{C_{\text{th}} (T_1 - T_0)}{T_{\ln}}$$

**Physical Role:** Discrete device entropy change evaluated at the effective logarithmic-mean temperature $T_{\ln} > 0$ (matching the exact continuum Clausius integral $\int_{T_0}^{T_1} C_{\text{th}}\,dT/T = C_{\text{th}} \ln(T_1/T_0)$ when $T_{\ln} = (T_1 - T_0)/\ln(T_1/T_0)$).

### `dSUniverseStep` (`def`, Lines `6732–6733`)

```lean
def dSUniverseStep (C_th T0 T1 T_ln dt G_th T_amb : F) : F :=
  dSDeviceStep C_th T0 T1 T_ln + (dt * (G_th * (T_ln - T_amb))) / T_amb
```

**Mathematical Formulation:**
$$\Delta S_{\text{univ}} = \Delta S_{\text{device}} + \frac{\Delta t \, G_{\text{th}} (T_{\ln} - T_{\text{amb}})}{T_{\text{amb}}}$$

**Physical Role:** Total step Clausius entropy production of the composite universe (self-heating circuit element plus isothermal ambient reservoir at $T_{\text{amb}} > 0$).

## Complete Theorem Reference (100% Coverage)

### `ptc_resistance_pos` (`theorem`, Lines `6210–6220`)

**Exact Lean 4 Signature:**
```lean
theorem ptc_resistance_pos {R0 alphaT betaT T T0 : F}
    (hR0 : (0 : F) < R0) (hAlpha : (0 : F) ≤ alphaT) (hBeta : (0 : F) ≤ betaT)
    (hT : T0 ≤ T) :
    (0 : F) < rMatthiessenPTC R0 alphaT betaT T T0
```

**Mathematical Formulation:**
$$(0 < R_0) \;\wedge\; (0 \le \alpha_T) \;\wedge\; (0 \le \beta_T) \;\wedge\; (T_0 \le T) \implies 0 < R_{\text{PTC}}(T)$$

**How It Is Proved:** Unfolds `rMatthiessenPTC`, converts $T_0 \le T$ into $0 \le T - T_0$ via `hyst_sub_nonneg_iff.mpr`, proves $0 < 1 + \alpha_T (T - T_0)$ via `add_pos_of_pos_of_nonneg` anchored on `OrderedField.zero_lt_one`, adds the non-negative quadratic phonon term $\beta_T (T - T_0)^2 \ge 0$ (`sq_nonneg`), and multiplies by $R_0 > 0$ via `OrderedField.mul_pos`.

**Physical & Engineering Implications:** Certifies strict Ohmic passivity ($R_{\text{PTC}}(T) > 0$) and non-singularity of MNA conductance/resistance stamps for copper interconnects, platinum RTDs, and polymeric/ceramic PTC resettable fuses operating at or above reference temperature $T_0$.

### `quadratic_ptc_resistance_pos` (`theorem`, Lines `6225–6231`)

**Exact Lean 4 Signature:**
```lean
theorem quadratic_ptc_resistance_pos {R0 gammaT : F} (T T_min : F)
    (hR0 : (0 : F) < R0) (hGamma : (0 : F) ≤ gammaT) :
    (0 : F) < rQuadraticPTC R0 gammaT T T_min
```

**Mathematical Formulation:**
$$(0 < R_0) \;\wedge\; (0 \le \gamma_T) \implies \forall T,\; 0 < R_0 \Bigl(1 + \gamma_T (T - T_{\min})^2\Bigr)$$

**How It Is Proved:** Unfolds `rQuadraticPTC` and combines `OrderedField.zero_lt_one` ($0 < 1$) with `mul_nonneg hGamma (sq_nonneg (T - T_min))` via `add_pos_of_pos_of_nonneg`, then scales by `hR0` via `OrderedField.mul_pos`.

**Physical & Engineering Implications:** Provides an unconditionally positive PTC thermo-resistance valid across all cryogenic and high-temperature regimes ($T \in (-\infty, +\infty)$ in $F$) without requiring a lower temperature bound.

### `ptc_matthiessen_discriminant_pos` (`theorem`, Lines `6238–6302`)

**Exact Lean 4 Signature:**
```lean
theorem ptc_matthiessen_discriminant_pos {R0 alphaT betaT : F} (T T0 : F)
    (hR0 : (0 : F) < R0) (hBeta : (0 : F) < betaT) (hDisc : sq alphaT < 4 * betaT) :
    (0 : F) < rMatthiessenPTC R0 alphaT betaT T T0
```

**Mathematical Formulation:**
$$(0 < R_0) \;\wedge\; (0 < \beta_T) \;\wedge\; (\alpha_T^2 < 4\beta_T) \implies \forall T,\; 0 < R_{\text{PTC}}(T)$$

**How It Is Proved:** Completes the quadratic square algebraically over `OrderedField F` without `ring` or square roots: proves `h22 : (2 : F) * 2 = 4`, expands `sq ((2 * betaT) * d + alphaT)` where `d := T - T0`, and derives the exact discriminant identity `(4 * betaT) * (1 + alphaT * d + betaT * sq d) = (4 * betaT - sq alphaT) + sq ((2 * betaT) * d + alphaT)`. Since `sq alphaT < 4 * betaT` makes `4 * betaT - sq alphaT > 0` and the completed square is non-negative, the $4\beta_T$-scaled factor is strictly positive; multiplying by `(4 * betaT)⁻¹ > 0` (`inv_pos`) and `R0 > 0` yields `0 < rMatthiessenPTC` for every $T \in F$.

**Physical & Engineering Implications:** Guarantees that even during deep cryogenic excursions below the calibration temperature ($T < T_0$, where $\alpha_T(T - T_0) < 0$), a quadratic Matthiessen metal or alloy with positive discriminant $4\beta_T - \alpha_T^2 > 0$ never suffers an unphysical zero-crossing or negative resistance.

### `ptc_matthiessen_strict_increasing` (`theorem`, Lines `6307–6344`)

**Exact Lean 4 Signature:**
```lean
theorem ptc_matthiessen_strict_increasing {R0 alphaT betaT T0 T1 T2 : F}
    (hR0 : (0 : F) < R0) (hAlpha : (0 : F) < alphaT) (hBeta : (0 : F) ≤ betaT)
    (hT1 : T0 ≤ T1) (h12 : T1 < T2) :
    rMatthiessenPTC R0 alphaT betaT T1 T0 < rMatthiessenPTC R0 alphaT betaT T2 T0
```

**Mathematical Formulation:**
$$(0 < R_0) \;\wedge\; (0 < \alpha_T) \;\wedge\; (0 \le \beta_T) \;\wedge\; (T_0 \le T_1 < T_2) \implies R_{\text{PTC}}(T_1) < R_{\text{PTC}}(T_2)$$

**How It Is Proved:** Applies `lt_of_sub_pos` and factors the finite difference `R_PTC(T2) - R_PTC(T1)` algebraically into `R0 * (alphaT * (T2 - T1) + betaT * ((T2 - T1) * ((T2 - T0) + (T1 - T0))))` by proving `(T2 - T0)² - (T1 - T0)² = (T2 - T1)((T2 - T0) + (T1 - T0))`. Because $T_2 - T_1 > 0$, $\alpha_T > 0$, and $T_1 - T_0 \ge 0 \implies T_2 - T_0 \ge 0$, the linear term is strictly positive and the quadratic term is non-negative, proving strict positivity of the difference.

**Physical & Engineering Implications:** Mathematically underpins negative electro-thermal feedback (self-ballasting and current foldback): under constant-voltage drive, Joule self-heating raises $T$, strictly increasing $R_{\text{PTC}}(T)$ and throttling current $I = V / R_{\text{PTC}}(T)$—the physical mechanism behind monolithic PTC `eFuse` solid-state circuit breakers and ballast resistors that prevent current hogging in paralleled SiC/GaN power dies.

### `ntc_rational_resistance_pos` (`theorem`, Lines `6355–6361`)

**Exact Lean 4 Signature:**
```lean
theorem ntc_rational_resistance_pos {R_inf R_0 B T : F}
    (hRinf : (0 : F) ≤ R_inf) (hR0 : (0 : F) < R_0) (hB : (0 : F) < B) (hT : (0 : F) ≤ T) :
    (0 : F) < rRationalNTC R_inf R_0 B T
```

**Mathematical Formulation:**
$$(0 \le R_\infty) \;\wedge\; (0 < R_0) \;\wedge\; (0 < B) \;\wedge\; (0 \le T) \implies 0 < R_\infty + \frac{R_0 B}{T + B}$$

**How It Is Proved:** Unfolds `rRationalNTC`, shows numerator $R_0 B > 0$ (`OrderedField.mul_pos`) and denominator $T + B > 0$ (`add_pos_of_nonneg_of_pos`), applies `div_pos`, and adds $R_\infty \ge 0$ via `add_pos_of_nonneg_of_pos`.

**Physical & Engineering Implications:** Ensures strict Ohmic passivity ($R_{\text{NTC}}(T) > 0$) for semiconductor NTC thermistors across all non-negative absolute temperatures $T \ge 0$, preventing division-by-zero even as $T \to \infty$ (where $R_{\text{NTC}} \to R_\infty$) or $T \to 0$ (where $R_{\text{NTC}} \to R_\infty + R_0$).

### `ntc_rational_diff_identity` (`theorem`, Lines `6365–6390`)

**Exact Lean 4 Signature:**
```lean
theorem ntc_rational_diff_identity (R_inf R_0 B T1 T2 : F)
    (hD1 : T1 + B ≠ 0) (hD2 : T2 + B ≠ 0) :
    rRationalNTC R_inf R_0 B T1 - rRationalNTC R_inf R_0 B T2 =
      ((R_0 * B) * (T2 - T1)) / ((T1 + B) * (T2 + B))
```

**Mathematical Formulation:**
$$R_{\text{NTC}}(T_1) - R_{\text{NTC}}(T_2) = \frac{(R_0 B)(T_2 - T_1)}{(T_1 + B)(T_2 + B)}$$

**How It Is Proved:** Unfolds `rRationalNTC`, cancels the baseline resistance `R_inf - R_inf = 0` via `sub_add_sub_comm` and `sub_self`, proves the product denominator `(T1 + B) * (T2 + B) ≠ 0` via `mul_ne_zero`, and uses `eq_of_mul_right_cancel` to clear fractions via `div_mul_cancel`, reducing both sides to `(R_0 * B) * (T2 - T1)`.

**Physical & Engineering Implications:** Provides the exact division-cleared two-temperature secant slope of an NTC thermistor, enabling exact Newton/secant Jacobian bounds and monotone comparison proofs in coupled electro-thermal transient solvers.

### `ntc_rational_strict_decreasing` (`theorem`, Lines `6396–6406`)

**Exact Lean 4 Signature:**
```lean
theorem ntc_rational_strict_decreasing (R_inf : F) {R_0 B T1 T2 : F}
    (hR0 : (0 : F) < R_0) (hB : (0 : F) < B) (hT1 : (0 : F) < T1) (h12 : T1 < T2) :
    rRationalNTC R_inf R_0 B T2 < rRationalNTC R_inf R_0 B T1
```

**Mathematical Formulation:**
$$(0 < R_0) \;\wedge\; (0 < B) \;\wedge\; (0 < T_1 < T_2) \implies R_{\text{NTC}}(T_2) < R_{\text{NTC}}(T_1)$$

**How It Is Proved:** Invokes `lt_of_sub_pos`, rewrites `rRationalNTC R_inf R_0 B T1 - rRationalNTC R_inf R_0 B T2` using `ntc_rational_diff_identity`, and proves strict positivity of `((R_0 * B) * (T2 - T1)) / ((T1 + B) * (T2 + B))` via `div_pos` and `OrderedField.mul_pos`.

**Physical & Engineering Implications:** Captures both beneficial NTC inrush-current limiting (high cold resistance at turn-on dropping smoothly as the thermistor warms) and the dangerous positive electro-thermal feedback mechanism responsible for semiconductor thermal runaway and hot-spot filamentation under voltage bias.

### `uThermal_diff` (`theorem`, Lines `6420–6423`)

**Exact Lean 4 Signature:**
```lean
theorem uThermal_diff (C_th T1 T0 T_amb : F) :
    uThermal C_th T1 T_amb - uThermal C_th T0 T_amb = C_th * (T1 - T0)
```

**Mathematical Formulation:**
$$U_{\text{th}}(C_{\text{th}}, T_1, T_{\text{amb}}) - U_{\text{th}}(C_{\text{th}}, T_0, T_{\text{amb}}) = C_{\text{th}} (T_1 - T_0)$$

**How It Is Proved:** Unfolds `uThermal`, factors `C_th` via `← mul_sub`, and cancels the ambient reference temperature `(T1 - T_amb) - (T0 - T_amb) = T1 - T0` via `sub_eq_add_neg`, `neg_sub`, and `sub_add_sub_cancel`.

**Physical & Engineering Implications:** Proves gauge invariance of calorimetric internal energy increments with respect to the choice of ambient reference datum $T_{\text{amb}}$.

### `electrothermal_step_energy_balance` (`theorem`, Lines `6431–6436`)

**Exact Lean 4 Signature:**
```lean
theorem electrothermal_step_energy_balance {C_th T0 T1 T_eff T_amb dt G_th Q_diss : F}
    (h_evol : C_th * (T1 - T0) = Q_diss - dt * (G_th * (T_eff - T_amb))) :
    (uThermal C_th T1 T_amb - uThermal C_th T0 T_amb) +
      qSinkStep dt G_th T_eff T_amb = Q_diss
```

**Mathematical Formulation:**
$$C_{\text{th}}(T_1 - T_0) = Q_{\text{diss}} - \Delta t \, G_{\text{th}}(T_{\text{eff}} - T_{\text{amb}}) \implies \bigl(U_{\text{th}}(T_1) - U_{\text{th}}(T_0)\bigr) + Q_{\text{sink}} = Q_{\text{diss}}$$

**How It Is Proved:** Unfolds `qSinkStep`, rewrites the thermal storage difference via `uThermal_diff`, substitutes the discrete calorimetry evolution hypothesis `h_evol`, and cancels `-Q_sink + Q_sink` via `sub_add_cancel`.

**Physical & Engineering Implications:** Establishes the discrete First Law of electro-thermal calorimetry at the single-component level: every joule of electrical dissipation $Q_{\text{diss}}$ is accounted for exactly between internal phonon heating $\Delta U_{\text{th}}$ and heat-sink rejection $Q_{\text{sink}}$.

### `bilinear_midpoint_diff` (`theorem`, Lines `6440–6469`)

**Exact Lean 4 Signature:**
```lean
theorem bilinear_midpoint_diff (a0 a1 b0 b1 : F) :
    a1 * b1 - a0 * b0 =
      ((a1 + a0) / 2) * (b1 - b0) + (a1 - a0) * ((b1 + b0) / 2)
```

**Mathematical Formulation:**
$$a_1 b_1 - a_0 b_0 = \left(\frac{a_1 + a_0}{2}\right)(b_1 - b_0) + (a_1 - a_0)\left(\frac{b_1 + b_0}{2}\right)$$

**How It Is Proved:** Clears the factor of $2$ using `eq_of_mul_right_cancel two_ne_zero` and `div_mul_cancel _ two_ne_zero`, expands `(a1 + a0)(b1 - b0) + (a1 - a0)(b1 + b0)` distributively, and cancels cross terms `a1 * b0` and `a0 * b1` via `sub_add_sub_cancel` to obtain `(a1 * b1 - a0 * b0) * 2`.

**Physical & Engineering Implications:** The exact discrete Leibniz product rule on `OrderedField F`. Unlike naive forward/backward Euler differences (which introduce $O(\Delta t)$ spurious energy drift in coupled multi-physics products like $\theta(T)\cdot s(i)$ or $L(T)\cdot i$), this midpoint product splitting separates isothermal electrical work from reversible thermal/parametric work without truncation error.

### `curieIsoFluxDiff_ne_zero` (`theorem`, Lines `6490–6528`)

**Exact Lean 4 Signature:**
```lean
theorem curieIsoFluxDiff_ne_zero {L_inf Phi_sat0 i0 i1 theta0 theta1 s0 s1 : F}
    (hL : (0 : F) < L_inf) (hPsat : (0 : F) ≤ Phi_sat0)
    (hTheta0 : (0 : F) ≤ theta0) (hTheta1 : (0 : F) ≤ theta1)
    (hMonoS : (0 : F) ≤ (i1 - i0) * (s1 - s0))
    (hNe : i1 ≠ i0) :
    curieIsoFluxDiff L_inf Phi_sat0 i0 i1 theta0 theta1 s0 s1 ≠ 0
```

**Mathematical Formulation:**
$$(0 < L_\infty) \;\wedge\; (0 \le \Phi_{\text{sat}0}) \;\wedge\; (0 \le \theta_0, \theta_1) \;\wedge\; \bigl(0 \le (i_1 - i_0)(s_1 - s_0)\bigr) \;\wedge\; (i_1 \neq i_0) \implies \Delta\Phi_{\text{iso}} \neq 0$$

**How It Is Proved:** Assumes `curieIsoFluxDiff ... = 0` for contradiction and multiplies it by `(i1 - i0)`. Expanding `h_prod_eq` splits `(i1 - i0) * ΔΦ_iso` into the strictly positive air-core term `L_inf * (i1 - i0)² > 0` (`OrderedField.mul_pos hL (sq_pos_of_ne_zero hdi_ne)`) plus the non-negative ferromagnetic core monotonicity term `(Phi_sat0 * ((theta1 + theta0)/2)) * ((i1 - i0)*(s1 - s0)) ≥ 0`. Hence `0 < (i1 - i0) * ΔΦ_iso = 0`, contradicting `OrderedField.lt_irrefl 0`.

**Physical & Engineering Implications:** Solves a notorious numerical singularity in multi-physics discrete-gradient integrators: when a ferrite inductor is simultaneously energized ($i_1 > i_0$) while self-heating toward its Curie point ($\theta_1 < \theta_0$), the *total* flux change $\Phi(i_1, \theta_1) - \Phi(i_0, \theta_0)$ can pass right through zero ($0/0$ singularity in naive 1D secants!). Isolating the isothermal flux increment $\Delta\Phi_{\text{iso}}$ guarantees a strictly non-zero denominator whenever $i_1 \neq i_0$ because vacuum permeability $L_\infty > 0$ never vanishes above $T_C$.

### `curie_magnetothermal_work_decomp` (`theorem`, Lines `6559–6657`)

**Exact Lean 4 Signature:**
```lean
theorem curie_magnetothermal_work_decomp [DecidableEq F]
    {L_inf Phi_sat0 E_sat0 i0 i1 theta0 theta1 s0 s1 g0 g1 i_bar_core dt v_bar_L : F}
    (hL : (0 : F) < L_inf) (hPsat : (0 : F) ≤ Phi_sat0)
    (hTheta0 : (0 : F) ≤ theta0) (hTheta1 : (0 : F) ≤ theta1)
    (hMonoS : (0 : F) ≤ (i1 - i0) * (s1 - s0))
    (hEqS : i1 = i0 → s1 = s0)
    (hSecant : (Phi_sat0 * (s1 - s0)) * i_bar_core = E_sat0 * (g1 - g0))
    (hFaraday :
      phiCurie L_inf Phi_sat0 i1 theta1 s1 - phiCurie L_inf Phi_sat0 i0 theta0 s0 =
        dt * v_bar_L) :
    let i_bar_L
```

**Mathematical Formulation:**
$$U_{\text{Curie}}(i_1, \theta_1, g_1) - U_{\text{Curie}}(i_0, \theta_0, g_0) = \Delta t \, (\bar{v}_L \bar{i}_L) + Q_{\text{mc,spin}}$$

**How It Is Proved:** First proves `h_iso_work` showing `i_bar_L * curieIsoFluxDiff = L_inf * (i1 - i0) * ((i1 + i0)/2) + ((theta1 + theta0)/2) * (E_sat0 * (g1 - g0))` by splitting `by_cases h_eq : i1 = i0` (using `hEqS` when `i1 = i0`, and cancelling `curieIsoFluxDiff` via `div_mul_cancel` + `curieIsoFluxDiff_ne_zero` + `hSecant` when `i1 ≠ i0`). Next, it applies `bilinear_midpoint_diff` to split both `phiCurie_1 - phiCurie_0` (`h_phi_split`) and `uCurie_1 - uCurie_0` (`h_u_split`, combined with `midpoint_quadratic_diff` on the air-core term). Substituting Faraday's law `hFaraday` into `dt * (v_bar_L * i_bar_L)` (`h_elec`) matches the isothermal work identically and collects the remaining $(\theta_1 - \theta_0)$ terms into `qMagnetocaloricSpin`.

**Physical & Engineering Implications:** Derives the reversible **magnetocaloric effect** (magnetic cooling / heating near the Curie transition) purely from Faraday's law and a 2D discrete gradient—proving how changing magnetic order $\theta_1 - \theta_0$ exchanges work reversibly between electrical terminals and spin-lattice internal energy.

### `curie_magnetothermal_step_identity` (`theorem`, Lines `6668–6721`)

**Exact Lean 4 Signature:**
```lean
theorem curie_magnetothermal_step_identity [DecidableEq F]
    {L_inf Phi_sat0 E_sat0 i0 i1 theta0 theta1 s0 s1 g0 g1 i_bar_core
     dt v_bar_L C_th T0 T1 Q_sink Q_eddy : F}
    (hL : (0 : F) < L_inf) (hPsat : (0 : F) ≤ Phi_sat0)
    (hTheta0 : (0 : F) ≤ theta0) (hTheta1 : (0 : F) ≤ theta1)
    (hMonoS : (0 : F) ≤ (i1 - i0) * (s1 - s0))
    (hEqS : i1 = i0 → s1 = s0)
    (hSecant : (Phi_sat0 * (s1 - s0)) * i_bar_core = E_sat0 * (g1 - g0))
    (hFaraday :
      phiCurie L_inf Phi_sat0 i1 theta1 s1 - phiCurie L_inf Phi_sat0 i0 theta0 s0 =
        dt * v_bar_L)
    (hThermal :
      C_th * (T1 - T0) -
        qMagnetocaloric Phi_sat0 E_sat0 theta0 theta1 s0 s1 g0 g1
          (iBarCurie L_inf Phi_sat0 i0 i1 theta0 theta1 s0 s1 i_bar_core) +
      Q_sink = Q_eddy) :
    let i_bar_L
```

**Mathematical Formulation:**
$$
\begin{aligned}
&\bigl(U_{\text{Curie},1} - U_{\text{Curie},0} = \Delta t\,(\bar{v}_L \bar{i}_L) + Q_{\text{mc,spin}}\bigr) \;\wedge\; \bigl((U_{\text{Curie},1} - U_{\text{Curie},0}) + Q_{\text{mc}} = \Delta t\,(\bar{v}_L \bar{i}_L)\bigr) \\
&\quad \wedge\; \Bigl((U_{\text{Curie},1} - U_{\text{Curie},0}) + C_{\text{th}}(T_1 - T_0) + Q_{\text{sink}} = \Delta t\,(\bar{v}_L \bar{i}_L) + Q_{\text{eddy}}\Bigr)
\end{aligned}
$$

**How It Is Proved:** Invokes `curie_magnetothermal_work_decomp` for the first conjunct, proves `Q_mc_spin + Q_mc = 0` via `← add_mul`, `← neg_sub`, and `neg_add_cancel` to obtain the lattice-directed second conjunct, and adds the thermal calorimetry equation `hThermal : C_th * (T1 - T0) - Q_mc + Q_sink = Q_eddy` so that `+Q_mc` in the magnetic subsystem and `-Q_mc` in the phonon lattice cancel identically via `sub_add_cancel`.

**Physical & Engineering Implications:** Crucial for high-power EV chargers, resonant LLC transformers, and induction heaters operating near MnZn-ferrite Curie temperatures ($T_C \approx 120\text{–}220\,^\circ\text{C}$): guarantees that inductance roll-off and magnetocaloric latent heat are tracked conservatively with zero artificial energy creation or loss.

### `electrothermal_clausius_decomposition` (`theorem`, Lines `6741–6787`)

**Exact Lean 4 Signature:**
```lean
theorem electrothermal_clausius_decomposition
    {C_th T0 T1 T_ln T_amb dt G_th Q_diss : F}
    (h_evol : C_th * (T1 - T0) = Q_diss - dt * (G_th * (T_ln - T_amb)))
    (hTln : (0 : F) < T_ln) (hTamb : (0 : F) < T_amb) :
    dSDeviceStep C_th T0 T1 T_ln + (dt * (G_th * (T_ln - T_amb))) / T_amb =
      Q_diss / T_ln + (dt * G_th * sq (T_ln - T_amb)) / (T_ln * T_amb)
```

**Mathematical Formulation:**
$$\Delta S_{\text{device}} + \frac{\Delta t \, G_{\text{th}}(T_{\ln} - T_{\text{amb}})}{T_{\text{amb}}} = \frac{Q_{\text{diss}}}{T_{\ln}} + \frac{\Delta t \, G_{\text{th}}(T_{\ln} - T_{\text{amb}})^2}{T_{\ln} T_{\text{amb}}}$$

**How It Is Proved:** Clears denominators by multiplying both sides by $T_{\ln} T_{\text{amb}} \neq 0$ (`eq_of_mul_right_cancel hProd_ne`). Substituting `h_evol : C_th * (T1 - T0) = Q_diss - Q_s` (with $Q_s := \Delta t \, G_{\text{th}}(T_{\ln} - T_{\text{amb}})$) yields $(Q_{\text{diss}} - Q_s) T_{\text{amb}} + Q_s T_{\ln} = Q_{\text{diss}} T_{\text{amb}} + Q_s (T_{\ln} - T_{\text{amb}}) = Q_{\text{diss}} T_{\text{amb}} + \Delta t \, G_{\text{th}} (T_{\ln} - T_{\text{amb}})^2$, matching the cleared right-hand side identically.

**Physical & Engineering Implications:** Reveals that the Second Law of Thermodynamics is not an independent axiom in electro-thermal circuits, but an **exact algebraic consequence** of the First-Law calorimetry equation! Total universe entropy production splits cleanly into local electrical dissipation entropy $Q_{\text{diss}}/T_{\ln}$ plus Fourier heat-transfer entropy across the finite temperature drop $(T_{\ln} - T_{\text{amb}})^2 / (T_{\ln} T_{\text{amb}})$.

### `electrothermal_clausius_entropy_nonneg` (`theorem`, Lines `6794–6810`)

**Exact Lean 4 Signature:**
```lean
theorem electrothermal_clausius_entropy_nonneg
    {C_th T0 T1 T_ln T_amb dt G_th Q_diss : F}
    (h_evol : C_th * (T1 - T0) = Q_diss - dt * (G_th * (T_ln - T_amb)))
    (hQ : (0 : F) ≤ Q_diss) (hdt : (0 : F) ≤ dt) (hG : (0 : F) ≤ G_th)
    (hTln : (0 : F) < T_ln) (hTamb : (0 : F) < T_amb) :
    (0 : F) ≤ dSUniverseStep C_th T0 T1 T_ln dt G_th T_amb
```

**Mathematical Formulation:**
$$(0 \le Q_{\text{diss}}) \;\wedge\; (0 \le \Delta t) \;\wedge\; (0 \le G_{\text{th}}) \;\wedge\; (0 < T_{\ln}, T_{\text{amb}}) \implies 0 \le \Delta S_{\text{univ}}$$

**How It Is Proved:** Unfolds `dSUniverseStep`, rewrites it via `electrothermal_clausius_decomposition`, and shows both `Q_diss / T_ln ≥ 0` and `(dt * G_th * sq (T_ln - T_amb)) / (T_ln * T_amb) ≥ 0` from `mul_nonneg`, `sq_nonneg`, and `inv_pos`, concluding by `add_nonneg`.

**Physical & Engineering Implications:** Proves the **Emergent Discrete Second Law of Thermodynamics** ($\Delta S_{\text{univ}} \ge 0$) for every time step $\Delta t \ge 0$ regardless of whether the component is hotter than ambient ($T_{\ln} > T_{\text{amb}}$, rejecting heat) or colder than ambient ($T_{\ln} < T_{\text{amb}}$, absorbing ambient heat): squaring $(T_{\ln} - T_{\text{amb}})^2 \ge 0$ guarantees heat always flows down the temperature gradient.

### `electrothermal_clausius_entropy_strict_pos` (`theorem`, Lines `6818–6844`)

**Exact Lean 4 Signature:**
```lean
theorem electrothermal_clausius_entropy_strict_pos
    {C_th T0 T1 T_ln T_amb dt G_th Q_diss : F}
    (h_evol : C_th * (T1 - T0) = Q_diss - dt * (G_th * (T_ln - T_amb)))
    (hQ : (0 : F) ≤ Q_diss) (hdt : (0 : F) ≤ dt) (hG : (0 : F) ≤ G_th)
    (hTln : (0 : F) < T_ln) (hTamb : (0 : F) < T_amb)
    (h_active : (0 : F) < Q_diss ∨ ((0 : F) < dt ∧ (0 : F) < G_th ∧ T_ln ≠ T_amb)) :
    (0 : F) < dSUniverseStep C_th T0 T1 T_ln dt G_th T_amb
```

**Mathematical Formulation:**
$$\Bigl(0 < Q_{\text{diss}} \;\vee\; (0 < \Delta t \;\wedge\; 0 < G_{\text{th}} \;\wedge\; T_{\ln} \neq T_{\text{amb}})\Bigr) \implies 0 < \Delta S_{\text{univ}}$$

**How It Is Proved:** Rewrites `dSUniverseStep` via `electrothermal_clausius_decomposition` and case-splits on `h_active`: if `0 < Q_diss`, `div_pos hQ_pos hTln` makes the electrical entropy term strictly positive (`add_pos_of_pos_of_nonneg`); if `0 < dt ∧ 0 < G_th ∧ T_ln ≠ T_amb`, `sq_pos_of_ne_zero` makes `sq (T_ln - T_amb) > 0`, so the Fourier conduction entropy term is strictly positive (`add_pos_of_nonneg_of_pos`).

**Physical & Engineering Implications:** Establishes strict thermodynamic irreversibility (the arrow of time) in active electronics: universe entropy can remain constant ($\Delta S_{\text{univ}} = 0$) if and only if zero electrical dissipation occurs ($Q_{\text{diss}} = 0$) AND thermal equilibrium ($T_{\ln} = T_{\text{amb}}$ or adiabatic isolation $G_{\text{th}} = 0$) holds simultaneously.
