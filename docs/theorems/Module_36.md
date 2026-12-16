# Module 36: Emergent Whole-Network Forced Gouy-Stodola Exergy Identity, Maximum Extractable Harvester Work Bound, Multi-Step `N`-Trajectory First/Second-Law Telescoping, & Finite Lifetime Dissipation Exhaustion Bound

## Visual Proof & Implication Series (Module 36)

### 1. Labeled Educational Infographic — Gouy-Stodola Exergy Destruction, 3D Maxwell-Yee Exact Sequence & Batteries/Hall Circulators (Modules 21–36)
![Module 36 Educational Infographic](../../graphics/infographic_11_exergy_3d_yee_circulator_m21_m36.jpg)

### 2. Three-Panel Quantitative Step-by-Step Proof & Implication Storyboard
![Module 36 3-Panel Visual Proof Storyboard](../../graphics/proof_series_m36.png)

### 3. Physical Domain & Hardware Architecture Plate
![Module 36 Physical Architecture Plate](../../graphics/m21_28_third_law_thermal_barrier.jpg)

> **Lean 4.15.0 Module Source**: [`lean/modules/Module_36_Emergent_Whole_Network_Forced_Gouy_Stodola_Exerg.lean`](../../lean/modules/Module_36_Emergent_Whole_Network_Forced_Gouy_Stodola_Exerg.lean) (775 lines, **24 machine-verified theorems**, `0 sorryAx`, `0 Classical.choice`)


**Source Location:** `axiomatic_circuits.lean`, lines `21184–21957` (`section WholeNetworkExergyAndTrajectoryModule`)  
**Algebraic Foundation:** Stock Lean 4.15.0 (zero Mathlib) over an arbitrary constructive `OrderedField F` and complete multiphysics step `CompleteElectroThermoMagneticStep G`  
**Inventory:** `0` structures, `8` definitions, `24` theorems (`13` algebraic and `N`-trajectory summation helpers + `11` core emergent Gouy-Stodola exergy and discrete Barbalat exhaustion theorems; `0` private theorems)

![Forced Gouy-Stodola Exergy & Barbalat Exhaustion](../../graphics/fig_12_omniphysical_16_domain_synthesis.jpg)

## Intuitive Visual Walkthrough

How much useful electrical work can **ever** be harvested by an arbitrarily complex nonlinear electro-thermo-magnetic network—combining nonlinear dielectrics, Curie magnetocaloric inductors, saturating multi-winding transformers, Barkhausen hysteresis, Bertotti eddy/excess core losses, Shockley diodes, 3-terminal EKV MOSFETs, Chua-Strukov memristors, PTC/NTC thermo-resistors, Fourier heat sinks, and 2D Maxwell-Yee radiating electromagnetic planes—when exchanging heat with an ambient reservoir at temperature $T_{\mathrm{amb}}$? And if external power sources are turned off, must irreversible dissipation and electromagnetic radiation eventually die out?

Module 36 answers both questions with machine-checked exactness across single steps, arbitrary $N$-step driven trajectories, and infinite horizons:

1. **Whole-Network Forced Gouy-Stodola Exergy Identity & Harvester Upper Bound:** Multiplying the universe Clausius entropy production $\sigma_{\mathrm{Clausius}}$ by ambient bath temperature $T_{\mathrm{amb}} \neq 0$ splits cleanly into $T_{\mathrm{amb}} \Delta S_{\mathrm{Device}} + Q_{\mathrm{AmbientSink}}$. Combining this with First-Law multiphysics energy conservation $\Delta E_{\mathrm{Total}} + Q_{\mathrm{AmbientSink}} + Q_{\mathrm{Rad2D}} = W_{\mathrm{Source}}$ cancels $Q_{\mathrm{AmbientSink}}$ and produces the **exact forced Gouy-Stodola exergy balance**:
   $$\underbrace{\big(\Delta E_{\mathrm{Total}} - T_{\mathrm{amb}} \Delta S_{\mathrm{Device}}\big)}_{\Delta A_{\mathrm{Exergy}}} + \underbrace{\big(T_{\mathrm{amb}} \sigma_{\mathrm{Clausius}} + Q_{\mathrm{Rad2D}}\big)}_{W_{\mathrm{lost}} \ge 0} = W_{\mathrm{Source}}$$
   Inverting for net harvested electrical work $W_{\mathrm{Harvested}} := -W_{\mathrm{Source}}$ yields $W_{\mathrm{Harvested}} = (-\Delta A_{\mathrm{Exergy}}) - W_{\mathrm{lost}}$. Because Second-Law passivity guarantees $\sigma_{\mathrm{Clausius}} \ge 0$ and $Q_{\mathrm{Rad2D}} \ge 0$ (even in active Curie magnetocaloric harvesters where $q_{\mathrm{mc}} \neq 0$), harvested electrical work is unconditionally bounded above by the Helmholtz free-availability drop:
   $$W_{\mathrm{Harvested}} \le -\Delta A_{\mathrm{Exergy}}$$
   with a **strict Gouy-Stodola lost-work deficit** ($W_{\mathrm{Harvested}} < -\Delta A_{\mathrm{Exergy}}$) whenever any single branch dissipates electrical heat, conducts Fourier heat across $T_{\ln,e} \neq T_{\mathrm{amb}}$, or radiates 2D electromagnetic waves.
2. **Multi-Step $N$-Trajectory Telescoping:** Across any $N$-step non-autonomous trajectory `traj : Nat → CompleteElectroThermoMagneticStep G` with variable time steps $\Delta t_k \ge 0$ and chained state energy $E_{\mathrm{Total},0}(k+1) = E_{\mathrm{Total},1}(k)$, the First Law, Clausius Second Law ($\sum_{k<N} \sigma_{\mathrm{Clausius}}(k) \ge 0$), and Gouy-Stodola Exergy Upper Bound ($\sum_{k<N} W_{\mathrm{Harvested}}(k) \le -\Delta A_{\mathrm{Exergy},[0,N]}$) telescope identically without drift or discretization error.
3. **Discrete Barbalat / LaSalle Asymptotic Dissipation Exhaustion:** When external sources are switched off ($\bar{i}_{S,e}(k) = 0$) and free availability is bounded below by $E_{\min} \le E_{\mathrm{Total},0}(N) - T_{\mathrm{amb}} \sum_{k<N} \Delta S_{\mathrm{Device}}(k)$, cumulative lifetime lost work is monotonically non-decreasing yet uniformly trapped across **all** horizons $N \in \mathbb{N}$:
   $$0 \le \sum_{k=0}^{N-1} \Big(T_{\mathrm{amb}} \sigma_{\mathrm{Clausius}}(k) + Q_{\mathrm{Rad2D}}(k)\Big) \le E_{\mathrm{Total},0}(0) - E_{\min}$$
   partitioning into uniform lifetime bounds on total entropy generated ($\le (E_0 - E_{\min})/T_{\mathrm{amb}}$) and total radiated wave energy ($\le E_0 - E_{\min}$). Consequently, **finite-burst Barbalat exhaustion** holds constructively: per-step dissipation cannot remain $\ge \varepsilon$ for $N$ steps once $N \cdot \varepsilon > E_{\mathrm{Total},0}(0) - E_{\min}$, forcing every unforced passive multiphysics circuit to asymptotically exhaust all resistive, hysteretic, thermal, and radiative losses.

```mermaid
flowchart TD
  FirstLaw["Complete Multiphysics First Law (dE_Total + Q_Sink + Q_Rad2D = W_Source)"]
  Clausius["Universe Clausius Production (T_amb * sigma = T_amb * dS_Device + Q_Sink >= 0)"]
  Gouy["Forced Gouy-Stodola Identity (dA_Exergy + (T_amb * sigma + Q_Rad2D) = W_Source)"]
  Harvester["Harvester Work Upper Bound (W_Harvested <= -dA_Exergy; Strict < if Active Node)"]
  TrajN["N-Step Trajectory Telescoping (Exact First, Second & Exergy Laws for all N)"]
  Exhaust["Infinite-Horizon Exhaustion (Unforced Sum(W_lost) <= E_Total(0) - E_min)"]
  Barbalat["Constructive Discrete Barbalat Bound (No N-Step Burst >= eps beyond (E_0 - E_min))"]

  FirstLaw --> Gouy
  Clausius --> Gouy
  Gouy --> Harvester
  Gouy --> TrajN
  Harvester --> TrajN
  TrajN --> Exhaust
  Exhaust --> Barbalat
```

## Definitions (`0` Structures, `8` Definitions)

### 1. `cetmTotalEnergy_0` (Lines `21193–21196`)

```lean
def cetmTotalEnergy_0 {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  cetmStoredEM S.U_C S.U_L S.U_tx S.vC_0 S.iL_0 S.z_0 S.T_0 S.iTx1_0 S.iTx2_0 S.uYee_0 +
  cetmStoredThermal S.C_th S.T_0
```

**Mathematical Formulation:**
$$E_{\mathrm{Total},0}(S) := E_{\mathrm{EM},0}(S) + U_{\mathrm{Thermal},0}(S)$$
Total stored electromagnetic (capacitive + Curie magnetothermal inductive + transformer + 2D Maxwell-Yee field) plus internal phonon thermal energy at the start (`0`) of step `S`.

### 2. `cetmTotalEnergy_1` (Lines `21201–21204`)

```lean
def cetmTotalEnergy_1 {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  cetmStoredEM S.U_C S.U_L S.U_tx S.vC_1 S.iL_1 S.z_1 S.T_1 S.iTx1_1 S.iTx2_1 S.uYee_1 +
  cetmStoredThermal S.C_th S.T_1
```

**Mathematical Formulation:**
$$E_{\mathrm{Total},1}(S) := E_{\mathrm{EM},1}(S) + U_{\mathrm{Thermal},1}(S)$$
Total stored electromagnetic plus internal phonon thermal energy at the end (`1`) of step `S`.

### 3. `cetmTotalEnergy` (Lines `21208–21210`)

```lean
def cetmTotalEnergy {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  cetmTotalEnergy_0 S
```

**Mathematical Formulation:**
$$E_{\mathrm{Total}}(S) := E_{\mathrm{Total},0}(S)$$
Snapshot alias evaluating total network stored energy at the current state of `S`.

### 4. `cetmStepDeviceEntropy` (Lines `21215–21217`)

```lean
def cetmStepDeviceEntropy {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  finSum E (fun e => (S.C_th e * (S.T_1 e - S.T_0 e) - S.q_mc e) / S.T_ln e)
```

**Mathematical Formulation:**
$$\Delta S_{\mathrm{Device}}(S) := \sum_{e=0}^{E-1} \frac{C_{\mathrm{th},e}(T_{1,e} - T_{0,e}) - q_{\mathrm{mc},e}}{T_{\ln,e}}$$
Single-step internal device entropy increment across all $E$ coupled thermal nodes (combining lattice phonon heat capacity at logarithmic-mean temperature $T_{\ln,e}$ and reversible Curie magnetocaloric spin-lattice entropy transfer $-q_{\mathrm{mc},e} / T_{\ln,e}$).

### 5. `cetmStepClausiusEntropy` (Lines `21222–21226`)

```lean
def cetmStepClausiusEntropy {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  finSum E (fun e =>
    (S.C_th e * (S.T_1 e - S.T_0 e) - S.q_mc e) / S.T_ln e +
    (S.dt * S.G_th e * (S.T_ln e - S.T_amb)) / S.T_amb)
```

**Mathematical Formulation:**
$$\sigma_{\mathrm{Clausius}}(S) := \sum_{e=0}^{E-1} \left( \frac{C_{\mathrm{th},e}(T_{1,e} - T_{0,e}) - q_{\mathrm{mc},e}}{T_{\ln,e}} + \frac{\Delta t \, G_{\mathrm{th},e}(T_{\ln,e} - T_{\mathrm{amb}})}{T_{\mathrm{amb}}} \right)$$
Total single-step universe (device + ambient reservoir at $T_{\mathrm{amb}}$) Clausius irreversible entropy generation.

### 6. `cetmStepExergyChange` (Lines `21231–21233`)

```lean
def cetmStepExergyChange {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  (cetmTotalEnergy_1 S - cetmTotalEnergy_0 S) - S.T_amb * cetmStepDeviceEntropy S
```

**Mathematical Formulation:**
$$\Delta A_{\mathrm{Exergy}}(S) := \big(E_{\mathrm{Total},1}(S) - E_{\mathrm{Total},0}(S)\big) - T_{\mathrm{amb}} \Delta S_{\mathrm{Device}}(S)$$
Single-step whole-network Helmholtz / Gouy-Stodola free availability (exergy) increment referenced to ambient bath temperature $T_{\mathrm{amb}}$.

### 7. `cetmHarvestedWork` (Lines `21237–21239`)

```lean
def cetmHarvestedWork {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  -(cetmStepSourceWork S)
```

**Mathematical Formulation:**
$$W_{\mathrm{Harvested}}(S) := -W_{\mathrm{Source}}(S) = -\Delta t \sum_{e=0}^{E-1} (\delta_G \bar{\boldsymbol{\phi}})_e \, \bar{i}_{S,e}$$
Net electrical work delivered **by** the multiphysics network out to external loads over step `S`.

### 8. `m33_natScale` (Lines `21907–21909`)

```lean
def m33_natScale : Nat → F → F
  | 0, _ => 0
  | n + 1, x => m33_natScale n x + x
```

**Mathematical Formulation:**
$$\operatorname{m33\_natScale}(N, \varepsilon) := N \bullet \varepsilon = \underbrace{\varepsilon + \varepsilon + \dots + \varepsilon}_{N \text{ times}} \in F$$
Constructive $\mathbb{N}$-fold scalar repetition in `OrderedField F` without requiring a `NatCast` ring homomorphism.

## Complete Theorem Catalog (100% Coverage: 24 Theorems)

### Part I: Single-Step Forced Gouy-Stodola Exergy Identity & Harvester Work Bounds

#### 1. `m33_tamb_mul_clausius_eq` (Lines `21243–21257`)

```lean
theorem m33_tamb_mul_clausius_eq {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
    (hT_amb : S.T_amb ≠ 0) :
    S.T_amb * cetmStepClausiusEntropy S =
      S.T_amb * cetmStepDeviceEntropy S + cetmStepAmbientSink S
```

**Mathematical Statement:**
$$T_{\mathrm{amb}} \neq 0 \implies T_{\mathrm{amb}} \, \sigma_{\mathrm{Clausius}}(S) = T_{\mathrm{amb}} \, \Delta S_{\mathrm{Device}}(S) + Q_{\mathrm{AmbientSink}}(S)$$

- **How It Is Proved:** Unfolds `cetmStepClausiusEntropy`, `cetmStepDeviceEntropy`, and `cetmStepAmbientSink`, splits the edge sum via `finSum_add` and `mul_add`, pushes `S.T_amb` inside the ambient-sink sum via `mul_finSum`, and cancels `S.T_amb / S.T_amb` edgewise using `mul_div_cancel_left _ hT_amb`.
- **Physical & Engineering Implications:** Converts entropy units ($\mathrm{J/K}$) into Gouy-Stodola thermal lost-work units ($\mathrm{J}$), isolating the exact Fourier heat rejected to the ambient sink $Q_{\mathrm{AmbientSink}}$ so it can be eliminated against the First Law.

#### 2. `m33_exergy_rearrange` (Lines `21261–21265`)

```lean
theorem m33_exergy_rearrange (DE tambDS QS QR : F) :
    (DE - tambDS) + ((tambDS + QS) + QR) = (DE + QS) + QR
```

**Mathematical Statement:**
$$(\Delta E - T_{\mathrm{amb}} \Delta S) + \big((T_{\mathrm{amb}} \Delta S + Q_{\mathrm{Sink}}) + Q_{\mathrm{Rad}}\big) = (\Delta E + Q_{\mathrm{Sink}}) + Q_{\mathrm{Rad}}$$

- **How It Is Proved:** Reassociates twice with `← add_assoc` and cancels `(DE - tambDS) + tambDS = DE` via `sub_add_cancel`.
- **Physical & Engineering Implications:** Shows why reversible Carnot/Curie entropy exchange $T_{\mathrm{amb}} \Delta S_{\mathrm{Device}}$ cancels identically between free availability $\Delta A_{\mathrm{Exergy}}$ and total lost work $T_{\mathrm{amb}} \sigma_{\mathrm{Clausius}}$, allowing reversible magnetocaloric cooling/heating cycles to approach 100% exergy efficiency in the zero-dissipation limit.

#### 3. `m33_neg_sub_harvested` (Lines `21268–21273`)

```lean
theorem m33_neg_sub_harvested {DA LW WS : F} (h_bal : DA + LW = WS) :
    ((-WS) = (-DA) - LW) ∧ ((-DA) - (-WS) = LW)
```

**Mathematical Statement:**
$$\Delta A + W_{\mathrm{lost}} = W_{\mathrm{Source}} \implies \big((-W_{\mathrm{Source}}) = (-\Delta A) - W_{\mathrm{lost}}\big) \land \big((-\Delta A) - (-W_{\mathrm{Source}}) = W_{\mathrm{lost}}\big)$$

- **How It Is Proved:** Substitutes `← h_bal` into `-WS` and applies `neg_add` and `← sub_eq_add_neg` for the first conjunct, and cancels `(-DA) + DA = 0` via `neg_add_cancel` and `zero_add` for the second.
- **Physical & Engineering Implications:** Translates source-driven energy balance into generator/harvester sign convention ($W_{\mathrm{Harvested}} = -W_{\mathrm{Source}}$), expressing the gap $(-\Delta A_{\mathrm{Exergy}}) - W_{\mathrm{Harvested}}$ directly as irreversible lost work $W_{\mathrm{lost}}$.

#### 4. `m33_sub_sub_swap` (Lines `21276–21279`)

```lean
theorem m33_sub_sub_swap (a b c : F) : (a - b) - c = (a - c) - b
```

**Mathematical Statement:**
$$(a - b) - c = (a - c) - b$$

- **How It Is Proved:** Rewrites subtractions via `sub_eq_add_neg`, commutes `(-b)` and `(-c)` via `add_assoc` and `add_comm`, and refolds subtractions.
- **Physical & Engineering Implications:** Rearranges trajectory exergy change $(E_N - E_0) - T_{\mathrm{amb}} \Delta S_{[0,N]}$ into $(E_N - T_{\mathrm{amb}} \Delta S_{[0,N]}) - E_0 = A_N - E_0$ so lower bounds $E_{\min} \le A_N$ apply directly.

#### 5. `m33_step_source_work_zero` (Lines `21282–21291`)

```lean
theorem m33_step_source_work_zero {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
    (h_no_src : ∀ e : Fin E, S.iS_bar e = 0) :
    cetmStepSourceWork S = 0
```

**Mathematical Statement:**
$$\big(\forall e \in \operatorname{Fin}(E), \; \bar{i}_{S,e} = 0\big) \implies W_{\mathrm{Source}}(S) = 0$$

- **How It Is Proved:** Unfolds `cetmStepSourceWork`, rewrites every edge summand `coboundary G S.phi_bar e * 0 = 0` via `finSum_congr` and `mul_zero`, collapses the sum via `finSum_zero E`, and multiplies `S.dt * 0 = 0`.
- **Physical & Engineering Implications:** Certifies zero external electrical energy injection on autonomous/unforced steps while still permitting arbitrary thermal bath exchange and 2D electromagnetic radiation.

#### 6. `cetm_forced_gouy_stodola_exergy_identity` — Theorem 36.1 (Lines `21301–21309`)

```lean
theorem cetm_forced_gouy_stodola_exergy_identity
    {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
    (hT_amb : S.T_amb ≠ 0) :
    cetmStepExergyChange S + (S.T_amb * cetmStepClausiusEntropy S + cetmStepRad2D S) =
      cetmStepSourceWork S
```

**Mathematical Statement:**
$$T_{\mathrm{amb}} \neq 0 \implies \Delta A_{\mathrm{Exergy}}(S) + \Big(T_{\mathrm{amb}} \, \sigma_{\mathrm{Clausius}}(S) + Q_{\mathrm{Rad2D}}(S)\Big) = W_{\mathrm{Source}}(S)$$

- **How It Is Proved:** Unfolds `cetmStepExergyChange`, `cetmTotalEnergy_1`, and `cetmTotalEnergy_0`, rewrites `S.T_amb * cetmStepClausiusEntropy S` via `m33_tamb_mul_clausius_eq S hT_amb`, cancels reversible `T_amb * ΔS_Device` via `m33_exergy_rearrange`, and closes directly with `complete_electrothermomagnetic_conservation S`.
- **Physical & Engineering Implications:** **Master Multiphysics Gouy-Stodola Theorem**: holds as an **exact algebraic identity** across all 16 coupled physical domains—nonlinear varactors, Curie magnetocaloric cores, multi-winding transformers, Barkhausen hysteresis, Bertotti eddy/excess losses, diodes, MOSFETs, memristors, thermistors, and 2D Maxwell-Yee radiation—even before imposing passivity sign constraints.

#### 7. `cetm_maximum_harvested_work_exergy_bound` — Theorem 36.2 (Lines `21324–21363`)

```lean
theorem cetm_maximum_harvested_work_exergy_bound
    {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
    (hdt    : (0 : F) ≤ S.dt)
    (hG_th  : ∀ e : Fin E, (0 : F) ≤ S.G_th e)
    (hT_ln  : ∀ e : Fin E, (0 : F) < S.T_ln e)
    (hT_amb : (0 : F) < S.T_amb)
    (hD     : ∀ e : Fin E, IsDriftDiffusionDiode (S.i_D e))
    (hB     : ∀ e : Fin E, (0 : F) ≤ S.q_hyst_step e)
    (hGeddy : ∀ e : Fin E, (0 : F) ≤ S.G_eddy e)
    (hExc   : ∀ e : Fin E, ∀ v : F, (0 : F) ≤ v * S.i_exc e v)
    (hMos   : ∀ m : Fin M, ∀ u1 u2 : F, u1 < u2 → S.F_ch m u1 < S.F_ch m u2)
    (hMem   : ∀ e : Fin E, (0 : F) ≤ S.R_mem_bar e (S.qM_0 e) (S.qM_1 e)) :
    (cetmHarvestedWork S =
      (-(cetmStepExergyChange S)) - (S.T_amb * cetmStepClausiusEntropy S + cetmStepRad2D S)) ∧
    (cetmHarvestedWork S ≤ -(cetmStepExergyChange S)) ∧
    ((0 : F) < cetmStepClausiusEntropy S ∨ (0 : F) < cetmStepRad2D S →
      cetmHarvestedWork S < -(cetmStepExergyChange S))
```

**Mathematical Statement:**
$$\begin{aligned}
(1)\quad & W_{\mathrm{Harvested}}(S) = \big(-\Delta A_{\mathrm{Exergy}}(S)\big) - \big(T_{\mathrm{amb}} \, \sigma_{\mathrm{Clausius}}(S) + Q_{\mathrm{Rad2D}}(S)\big) \\
(2)\quad & W_{\mathrm{Harvested}}(S) \le -\Delta A_{\mathrm{Exergy}}(S) \\
(3)\quad & \big(\sigma_{\mathrm{Clausius}}(S) > 0 \lor Q_{\mathrm{Rad2D}}(S) > 0\big) \implies W_{\mathrm{Harvested}}(S) < -\Delta A_{\mathrm{Exergy}}(S)
\end{aligned}$$

- **How It Is Proved:** Combines `cetm_forced_gouy_stodola_exergy_identity` with `m33_neg_sub_harvested`, invokes `cetm_magnetocaloric_clausius_second_law` for $\sigma_{\mathrm{Clausius}}(S) \ge 0$ and `S.h_rad2d_nonneg` for $Q_{\mathrm{Rad2D}}(S) \ge 0$, and derives both the weak inequality (`hyst_sub_nonneg_iff.mp`) and strict inequality (`lt_of_sub_pos`, `OrderedField.mul_pos`).
- **Physical & Engineering Implications:** Establishes the fundamental **Second-Law Ceiling for Energy Harvesters & Power Electronics**: no thermomagnetic Curie harvester, thermoelectric/pyroelectric rectifier, RF rectenna, or synchronous MOSFET converter can ever extract more electrical energy than the decrease in network Helmholtz availability $-\Delta A_{\mathrm{Exergy}}$, nor operate as a perpetual-motion engine of the second kind ($\Delta A_{\mathrm{Exergy}} = 0 \implies W_{\mathrm{Harvested}} \le 0$).

#### 8. `cetm_magnetocaloric_clausius_strict_pos` (Lines `21369–21417`)

```lean
theorem cetm_magnetocaloric_clausius_strict_pos
    {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
    (hdt    : (0 : F) ≤ S.dt)
    (hG_th  : ∀ e : Fin E, (0 : F) ≤ S.G_th e)
    (hT_ln  : ∀ e : Fin E, (0 : F) < S.T_ln e)
    (hT_amb : (0 : F) < S.T_amb)
    (hD     : ∀ e : Fin E, IsDriftDiffusionDiode (S.i_D e))
    (hB     : ∀ e : Fin E, (0 : F) ≤ S.q_hyst_step e)
    (hGeddy : ∀ e : Fin E, (0 : F) ≤ S.G_eddy e)
    (hExc   : ∀ e : Fin E, ∀ v : F, (0 : F) ≤ v * S.i_exc e v)
    (hMos   : ∀ m : Fin M, ∀ u1 u2 : F, u1 < u2 → S.F_ch m u1 < S.F_ch m u2)
    (hMem   : ∀ e : Fin E, (0 : F) ≤ S.R_mem_bar e (S.qM_0 e) (S.qM_1 e))
    (e0     : Fin E)
    (h_act  : (0 : F) < S.Q_elec_diss e0 ∨
              ((0 : F) < S.dt ∧ (0 : F) < S.G_th e0 ∧ S.T_ln e0 ≠ S.T_amb)) :
    (0 : F) < cetmStepClausiusEntropy S
```

**Mathematical Statement:**
$$\Big(Q_{\mathrm{elec\_diss},e_0} > 0 \lor \big(\Delta t > 0 \land G_{\mathrm{th},e_0} > 0 \land T_{\ln,e_0} \neq T_{\mathrm{amb}}\big)\Big) \implies \sigma_{\mathrm{Clausius}}(S) > 0$$

- **How It Is Proved:** Applies `finSum_pos_of_pos_at` at active branch `e0`, rewriting every node's Clausius summand via `cetm_node_clausius_fourier_identity` into $\frac{Q_{\mathrm{elec\_diss},e}}{T_{\ln,e}} + \frac{\Delta t \, G_{\mathrm{th},e}(T_{\ln,e} - T_{\mathrm{amb}})^2}{T_{\ln,e} T_{\mathrm{amb}}}$ (where $q_{\mathrm{mc},e}$ cancels out identically via `S.h_thermal_balance e`!), using `cetm_elec_diss_node_nonneg` on all nodes and `div_pos` + `sq_pos_of_ne_zero` at `e0`.
- **Physical & Engineering Implications:** Proves that even in the presence of reversible magnetocaloric cooling ($q_{\mathrm{mc},e_0} < 0$, where local device entropy can decrease), any Ohmic/diode/MOSFET/hysteretic loss or finite-temperature-difference heat conduction produces **strictly positive universe entropy** $\sigma_{\mathrm{Clausius}} > 0$.

#### 9. `cetm_harvested_work_strict_deficit_of_active_node` — Corollary 36.2b (Lines `21424–21444`)

```lean
theorem cetm_harvested_work_strict_deficit_of_active_node
    {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
    (hdt    : (0 : F) ≤ S.dt)
    (hG_th  : ∀ e : Fin E, (0 : F) ≤ S.G_th e)
    (hT_ln  : ∀ e : Fin E, (0 : F) < S.T_ln e)
    (hT_amb : (0 : F) < S.T_amb)
    (hD     : ∀ e : Fin E, IsDriftDiffusionDiode (S.i_D e))
    (hB     : ∀ e : Fin E, (0 : F) ≤ S.q_hyst_step e)
    (hGeddy : ∀ e : Fin E, (0 : F) ≤ S.G_eddy e)
    (hExc   : ∀ e : Fin E, ∀ v : F, (0 : F) ≤ v * S.i_exc e v)
    (hMos   : ∀ m : Fin M, ∀ u1 u2 : F, u1 < u2 → S.F_ch m u1 < S.F_ch m u2)
    (hMem   : ∀ e : Fin E, (0 : F) ≤ S.R_mem_bar e (S.qM_0 e) (S.qM_1 e))
    (e0     : Fin E)
    (h_act  : (0 : F) < S.Q_elec_diss e0 ∨
              ((0 : F) < S.dt ∧ (0 : F) < S.G_th e0 ∧ S.T_ln e0 ≠ S.T_amb)) :
    cetmHarvestedWork S < -(cetmStepExergyChange S)
```

**Mathematical Statement:**
$$\Big(Q_{\mathrm{elec\_diss},e_0} > 0 \lor \big(\Delta t > 0 \land G_{\mathrm{th},e_0} > 0 \land T_{\ln,e_0} \neq T_{\mathrm{amb}}\big)\Big) \implies W_{\mathrm{Harvested}}(S) < -\Delta A_{\mathrm{Exergy}}(S)$$

- **How It Is Proved:** Chains `cetm_magnetocaloric_clausius_strict_pos` directly into the third conjunct (`.2.2`) of `cetm_maximum_harvested_work_exergy_bound` via `Or.inl`.
- **Physical & Engineering Implications:** Pinpoints why any real hardware harvester with non-zero rectifier drop, MOSFET $R_{DS(\mathrm{on})}$, core hysteresis, or finite thermal resistance falls strictly short of the Carnot/Helmholtz exergy limit.

### Part II: Multi-Step `N`-Trajectory Summation Algebra & Telescoping Laws

#### 10. `cumTrajectorySum_nonneg` (Lines `21449–21454`)

```lean
theorem cumTrajectorySum_nonneg (d : Nat → F) (N : Nat)
    (hd : ∀ k : Nat, (0 : F) ≤ d k) :
    (0 : F) ≤ cumTrajectorySum d N
```

**Mathematical Statement:**
$$\big(\forall k \in \mathbb{N}, \; d_k \ge 0\big) \implies \sum_{k=0}^{N-1} d_k \ge 0$$

- **How It Is Proved:** Structural induction on `N` using `le_refl 0` and `add_nonneg ih (hd n)`.
- **Physical & Engineering Implications:** Lifts step-by-step non-negativity of Clausius entropy production and 2D radiation to arbitrary $N$-step cumulative trajectories.

#### 11. `cumTrajectorySum_pos_of_pos_at` (Lines `21458–21469`)

```lean
theorem cumTrajectorySum_pos_of_pos_at (d : Nat → F) (N : Nat)
    (hd : ∀ k : Nat, (0 : F) ≤ d k) {k0 : Nat} (hk0 : k0 < N) (hpos : (0 : F) < d k0) :
    (0 : F) < cumTrajectorySum d N
```

**Mathematical Statement:**
$$\big(\forall k \in \mathbb{N}, \; d_k \ge 0\big) \land k_0 < N \land d_{k_0} > 0 \implies \sum_{k=0}^{N-1} d_k > 0$$

- **How It Is Proved:** Induction on `N`: impossible for `N = 0` (`cases hk0`); for `n + 1`, splits `k0 < n + 1` via `lt_or_eq_of_lt_succ` into $k_0 < n$ (`add_pos_of_pos_of_nonneg (ih hlt) (hd n)`) or $k_0 = n$ (`add_pos_of_nonneg_of_pos (cumTrajectorySum_nonneg ...) hpos`).
- **Physical & Engineering Implications:** Proves **irreversibility permanence**: entropy generated or radiation emitted during a single transient switching instant $k_0 < N$ can never be "un-dissipated" by any subsequent steps of the trajectory.

#### 12. `m33_cumTrajectorySum_congr` (Lines `21472–21479`)

```lean
theorem m33_cumTrajectorySum_congr {f g : Nat → F} (N : Nat)
    (h : ∀ k : Nat, f k = g k) :
    cumTrajectorySum f N = cumTrajectorySum g N
```

**Mathematical Statement:**
$$\big(\forall k \in \mathbb{N}, \; f_k = g_k\big) \implies \sum_{k=0}^{N-1} f_k = \sum_{k=0}^{N-1} g_k$$

- **How It Is Proved:** Structural induction on `N` rewriting `ih` and `h n`.
- **Physical & Engineering Implications:** Rewrites per-step thermodynamic identities uniformly inside `cumTrajectorySum`.

#### 13. `m33_cumTrajectorySum_zero` (Lines `21482–21488`)

```lean
theorem m33_cumTrajectorySum_zero (N : Nat) :
    cumTrajectorySum (fun _ => (0 : F)) N = 0
```

**Mathematical Statement:**
$$\sum_{k=0}^{N-1} 0 = 0$$

- **How It Is Proved:** Structural induction on `N` via `rfl` and `add_zero`.
- **Physical & Engineering Implications:** Evaluates cumulative external work along an unforced $N$-step trajectory to identically `0`.

#### 14. `m33_cumTrajectorySum_add` (Lines `21491–21500`)

```lean
theorem m33_cumTrajectorySum_add (f g : Nat → F) (N : Nat) :
    cumTrajectorySum (fun k => f k + g k) N =
      cumTrajectorySum f N + cumTrajectorySum g N
```

**Mathematical Statement:**
$$\sum_{k=0}^{N-1} (f_k + g_k) = \sum_{k=0}^{N-1} f_k + \sum_{k=0}^{N-1} g_k$$

- **How It Is Proved:** Induction on `N`, closing the inductive step with four-term rearrangement `add_add_add_comm`.
- **Physical & Engineering Implications:** Splits cumulative boundary heat+radiation losses and cumulative Gouy-Stodola lost work into separate thermal Clausius and 2D Maxwell-Yee radiation budgets.

#### 15. `m33_cumTrajectorySum_neg` (Lines `21503–21509`)

```lean
theorem m33_cumTrajectorySum_neg (f : Nat → F) (N : Nat) :
    cumTrajectorySum (fun k => -(f k)) N = -(cumTrajectorySum f N)
```

**Mathematical Statement:**
$$\sum_{k=0}^{N-1} (-f_k) = -\sum_{k=0}^{N-1} f_k$$

- **How It Is Proved:** Induction on `N` using `neg_zero` and `neg_add`.
- **Physical & Engineering Implications:** Relates cumulative harvested electrical work $\sum_{k<N} W_{\mathrm{Harvested}}(k)$ to minus cumulative source work $-\sum_{k<N} W_{\mathrm{Source}}(k)$.

#### 16. `m33_mul_cumTrajectorySum` (Lines `21512–21518`)

```lean
theorem m33_mul_cumTrajectorySum (c : F) (f : Nat → F) (N : Nat) :
    c * cumTrajectorySum f N = cumTrajectorySum (fun k => c * f k) N
```

**Mathematical Statement:**
$$c \sum_{k=0}^{N-1} f_k = \sum_{k=0}^{N-1} (c f_k)$$

- **How It Is Proved:** Induction on `N` using `mul_zero c` and `mul_add`.
- **Physical & Engineering Implications:** Factors constant ambient reservoir temperature $T_{\mathrm{amb}}$ in and out of $N$-step entropy integrals.

#### 17. `cetm_trajectory_first_law_conservation` (Lines `21525–21547`)

```lean
theorem cetm_trajectory_first_law_conservation
    {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (traj : Nat → CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
    (N : Nat)
    (h_chain : ∀ k : Nat, cetmTotalEnergy_0 (traj (k + 1)) = cetmTotalEnergy_1 (traj k)) :
    (cetmTotalEnergy_0 (traj N) - cetmTotalEnergy_0 (traj 0)) +
    cumTrajectorySum (fun k => cetmStepAmbientSink (traj k)) N +
    cumTrajectorySum (fun k => cetmStepRad2D (traj k)) N =
      cumTrajectorySum (fun k => cetmStepSourceWork (traj k)) N
```

**Mathematical Statement:**
$$\Big(E_{\mathrm{Total},0}(N) - E_{\mathrm{Total},0}(0)\Big) + \sum_{k=0}^{N-1} Q_{\mathrm{AmbientSink}}(k) + \sum_{k=0}^{N-1} Q_{\mathrm{Rad2D}}(k) = \sum_{k=0}^{N-1} W_{\mathrm{Source}}(k)$$

- **How It Is Proved:** Rewrites step `k` endpoint energy `cetmTotalEnergy_1 (traj k)` as `cetmTotalEnergy_0 (traj (k + 1))` using `h_chain k` inside `complete_electrothermomagnetic_conservation (traj k)`, invokes `simulator_trajectory_conservation N` to telescope the energy differences, and splits the combined sink+radiation sum via `m33_cumTrajectorySum_add`.
- **Physical & Engineering Implications:** Proves **zero-drift First-Law energy conservation** across arbitrarily many transient simulation steps $N$, even when ambient bath temperature $T_{\mathrm{amb}}(k)$, step size $\Delta t(k)$, and driving waveforms vary arbitrarily with $k$.

#### 18. `cetm_trajectory_forced_gouy_stodola_identity` (Lines `21553–21581`)

```lean
theorem cetm_trajectory_forced_gouy_stodola_identity
    {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (traj : Nat → CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
    (T_amb : F) (N : Nat)
    (h_chain : ∀ k : Nat, cetmTotalEnergy_0 (traj (k + 1)) = cetmTotalEnergy_1 (traj k))
    (h_tamb_const : ∀ k : Nat, (traj k).T_amb = T_amb)
    (hT_amb : T_amb ≠ 0) :
    ((cetmTotalEnergy_0 (traj N) - cetmTotalEnergy_0 (traj 0)) -
     T_amb * cumTrajectorySum (fun k => cetmStepDeviceEntropy (traj k)) N) +
    (T_amb * cumTrajectorySum (fun k => cetmStepClausiusEntropy (traj k)) N +
     cumTrajectorySum (fun k => cetmStepRad2D (traj k)) N) =
      cumTrajectorySum (fun k => cetmStepSourceWork (traj k)) N
```

**Mathematical Statement:**
$$\left[\big(E_{\mathrm{Total},0}(N) - E_{\mathrm{Total},0}(0)\big) - T_{\mathrm{amb}} \sum_{k=0}^{N-1} \Delta S_{\mathrm{Device}}(k)\right] + \left[T_{\mathrm{amb}} \sum_{k=0}^{N-1} \sigma_{\mathrm{Clausius}}(k) + \sum_{k=0}^{N-1} Q_{\mathrm{Rad2D}}(k)\right] = \sum_{k=0}^{N-1} W_{\mathrm{Source}}(k)$$

- **How It Is Proved:** Pushes `T_amb` inside `cumTrajectorySum` via `m33_mul_cumTrajectorySum`, applies `m33_tamb_mul_clausius_eq` at each step `k` via `m33_cumTrajectorySum_congr`, cancels `T_amb * ∑ ΔS_Device` via `m33_exergy_rearrange`, and closes with `cetm_trajectory_first_law_conservation`.
- **Physical & Engineering Implications:** Establishes exact $N$-step Gouy-Stodola availability accounting across complete thermodynamic/switching cycles (e.g., periodic magnetocaloric Brayton/Ericsson cycles or PWM buck/boost converters where periodic steady state returns $\Delta A_{\mathrm{Exergy},[0,\text{period}]} = 0$, equating net cycle input work identically to cycle lost work).

#### 19. `cetm_trajectory_first_second_and_exergy_laws` — Theorem 36.3 (Lines `21597–21657`)

```lean
theorem cetm_trajectory_first_second_and_exergy_laws
    {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (traj : Nat → CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
    (T_amb : F) (N : Nat)
    (h_chain      : ∀ k : Nat, cetmTotalEnergy_0 (traj (k + 1)) = cetmTotalEnergy_1 (traj k))
    (h_tamb_const : ∀ k : Nat, (traj k).T_amb = T_amb)
    (hT_amb       : (0 : F) < T_amb)
    (hdt          : ∀ k : Nat, (0 : F) ≤ (traj k).dt)
    (hG_th        : ∀ (k : Nat) (e : Fin E), (0 : F) ≤ (traj k).G_th e)
    (hT_ln        : ∀ (k : Nat) (e : Fin E), (0 : F) < (traj k).T_ln e)
    (hD           : ∀ (k : Nat) (e : Fin E), IsDriftDiffusionDiode ((traj k).i_D e))
    (hB           : ∀ (k : Nat) (e : Fin E), (0 : F) ≤ (traj k).q_hyst_step e)
    (hGeddy       : ∀ (k : Nat) (e : Fin E), (0 : F) ≤ (traj k).G_eddy e)
    (hExc         : ∀ (k : Nat) (e : Fin E) (v : F), (0 : F) ≤ v * (traj k).i_exc e v)
    (hMos         : ∀ (k : Nat) (m : Fin M) (u1 u2 : F),
                      u1 < u2 → (traj k).F_ch m u1 < (traj k).F_ch m u2)
    (hMem         : ∀ (k : Nat) (e : Fin E),
                      (0 : F) ≤ (traj k).R_mem_bar e ((traj k).qM_0 e) ((traj k).qM_1 e)) :
    ((cetmTotalEnergy_0 (traj N) - cetmTotalEnergy_0 (traj 0)) +
      cumTrajectorySum (fun k => cetmStepAmbientSink (traj k)) N +
      cumTrajectorySum (fun k => cetmStepRad2D (traj k)) N =
        cumTrajectorySum (fun k => cetmStepSourceWork (traj k)) N) ∧
    ((0 : F) ≤ cumTrajectorySum (fun k => cetmStepClausiusEntropy (traj k)) N) ∧
    (((cetmTotalEnergy_0 (traj N) - cetmTotalEnergy_0 (traj 0)) -
       T_amb * cumTrajectorySum (fun k => cetmStepDeviceEntropy (traj k)) N) +
      (T_amb * cumTrajectorySum (fun k => cetmStepClausiusEntropy (traj k)) N +
       cumTrajectorySum (fun k => cetmStepRad2D (traj k)) N) =
        cumTrajectorySum (fun k => cetmStepSourceWork (traj k)) N) ∧
    (cumTrajectorySum (fun k => cetmHarvestedWork (traj k)) N ≤
      -((cetmTotalEnergy_0 (traj N) - cetmTotalEnergy_0 (traj 0)) -
        T_amb * cumTrajectorySum (fun k => cetmStepDeviceEntropy (traj k)) N))
```

**Mathematical Statement:**
Simultaneously over any $N$-step passive trajectory ($T_{\mathrm{amb}} > 0$):
$$\begin{aligned}
(\mathrm{a})\quad & \Delta E_{\mathrm{Total},[0,N]} + \sum_{k<N} Q_{\mathrm{AmbientSink}}(k) + \sum_{k<N} Q_{\mathrm{Rad2D}}(k) = \sum_{k<N} W_{\mathrm{Source}}(k) \\
(\mathrm{b})\quad & \sum_{k<N} \sigma_{\mathrm{Clausius}}(k) \ge 0 \\
(\mathrm{c})\quad & \Delta A_{\mathrm{Exergy},[0,N]} + \left(T_{\mathrm{amb}} \sum_{k<N} \sigma_{\mathrm{Clausius}}(k) + \sum_{k<N} Q_{\mathrm{Rad2D}}(k)\right) = \sum_{k<N} W_{\mathrm{Source}}(k) \\
(\mathrm{d})\quad & \sum_{k<N} W_{\mathrm{Harvested}}(k) \le -\Delta A_{\mathrm{Exergy},[0,N]}
\end{aligned}$$

- **How It Is Proved:** Combines `cetm_trajectory_first_law_conservation` for (a), `cumTrajectorySum_nonneg` applied to `cetm_magnetocaloric_clausius_second_law` at each step `k` for (b), `cetm_trajectory_forced_gouy_stodola_identity` for (c), and `m33_cumTrajectorySum_neg` + `m33_neg_sub_harvested` + non-negativity of cumulative lost work for (d).
- **Physical & Engineering Implications:** Capstone 4-in-1 thermodynamic soundness certificate for complete multi-step transient runs of the MNA multiphysics simulator: over any closed periodic cycle ($E_{\mathrm{Total},0}(N) = E_{\mathrm{Total},0}(0)$ and $\sum \Delta S_{\mathrm{Device}} = 0$), cumulative harvested work satisfies $\sum_{k<N} W_{\mathrm{Harvested}}(k) \le 0$—ruling out cyclic perpetual motion across arbitrarily complex nonlinear switching sequences.

#### 20. `cetm_trajectory_strict_lost_work_deficit` — Corollary 36.3b (Lines `21664–21714`)

```lean
theorem cetm_trajectory_strict_lost_work_deficit
    {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (traj : Nat → CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
    (T_amb : F) (N : Nat)
    (h_chain      : ∀ k : Nat, cetmTotalEnergy_0 (traj (k + 1)) = cetmTotalEnergy_1 (traj k))
    (h_tamb_const : ∀ k : Nat, (traj k).T_amb = T_amb)
    (hT_amb       : (0 : F) < T_amb)
    (hdt          : ∀ k : Nat, (0 : F) ≤ (traj k).dt)
    (hG_th        : ∀ (k : Nat) (e : Fin E), (0 : F) ≤ (traj k).G_th e)
    (hT_ln        : ∀ (k : Nat) (e : Fin E), (0 : F) < (traj k).T_ln e)
    (hD           : ∀ (k : Nat) (e : Fin E), IsDriftDiffusionDiode ((traj k).i_D e))
    (hB           : ∀ (k : Nat) (e : Fin E), (0 : F) ≤ (traj k).q_hyst_step e)
    (hGeddy       : ∀ (k : Nat) (e : Fin E), (0 : F) ≤ (traj k).G_eddy e)
    (hExc         : ∀ (k : Nat) (e : Fin E) (v : F), (0 : F) ≤ v * (traj k).i_exc e v)
    (hMos         : ∀ (k : Nat) (m : Fin M) (u1 u2 : F),
                      u1 < u2 → (traj k).F_ch m u1 < (traj k).F_ch m u2)
    (hMem         : ∀ (k : Nat) (e : Fin E),
                      (0 : F) ≤ (traj k).R_mem_bar e ((traj k).qM_0 e) ((traj k).qM_1 e))
    {k0 : Nat} (hk0 : k0 < N)
    (h_act_k0 : (0 : F) < cetmStepClausiusEntropy (traj k0) ∨ (0 : F) < cetmStepRad2D (traj k0)) :
    cumTrajectorySum (fun k => cetmHarvestedWork (traj k)) N <
      -((cetmTotalEnergy_0 (traj N) - cetmTotalEnergy_0 (traj 0)) -
        T_amb * cumTrajectorySum (fun k => cetmStepDeviceEntropy (traj k)) N)
```

**Mathematical Statement:**
$$\exists k_0 < N, \; \big(\sigma_{\mathrm{Clausius}}(k_0) > 0 \lor Q_{\mathrm{Rad2D}}(k_0) > 0\big) \implies \sum_{k=0}^{N-1} W_{\mathrm{Harvested}}(k) < -\Delta A_{\mathrm{Exergy},[0,N]}$$

- **How It Is Proved:** Applies `cetm_trajectory_forced_gouy_stodola_identity` with `m33_cumTrajectorySum_neg` and `m33_neg_sub_harvested`, then lifts strict positivity at step `k0 < N` to the entire $N$-step sum via `cumTrajectorySum_pos_of_pos_at`.
- **Physical & Engineering Implications:** Demonstrates that a single dissipative switching event or radiated pulse at step $k_0$ permanently lowers total cycle harvesting efficiency below 100% exergetic reversibility.

### Part III: Infinite-Horizon Dissipation Exhaustion & Constructive Discrete Barbalat Bound

#### 21. `cetm_infinite_horizon_dissipation_exhaustion_bound` — Theorem 36.4 (Lines `21726–21775`)

```lean
theorem cetm_infinite_horizon_dissipation_exhaustion_bound
    {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (traj : Nat → CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
    (T_amb E_min : F) (N : Nat)
    (h_chain      : ∀ k : Nat, cetmTotalEnergy_0 (traj (k + 1)) = cetmTotalEnergy_1 (traj k))
    (h_tamb_const : ∀ k : Nat, (traj k).T_amb = T_amb)
    (hT_amb       : T_amb ≠ 0)
    (h_no_src     : ∀ (k : Nat) (e : Fin E), (traj k).iS_bar e = 0)
    (h_exergy_lb  : E_min ≤
      cetmTotalEnergy_0 (traj N) -
      T_amb * cumTrajectorySum (fun k => cetmStepDeviceEntropy (traj k)) N) :
    cumTrajectorySum
      (fun k => T_amb * cetmStepClausiusEntropy (traj k) + cetmStepRad2D (traj k)) N ≤
        cetmTotalEnergy_0 (traj 0) - E_min
```

**Mathematical Statement:**
For any unforced trajectory ($\bar{i}_{S,e}(k) = 0$) with availability lower bound $E_{\min} \le E_{\mathrm{Total},0}(N) - T_{\mathrm{amb}} \sum_{k<N} \Delta S_{\mathrm{Device}}(k)$:
$$\sum_{k=0}^{N-1} \Big(T_{\mathrm{amb}} \, \sigma_{\mathrm{Clausius}}(k) + Q_{\mathrm{Rad2D}}(k)\Big) \le E_{\mathrm{Total},0}(0) - E_{\min}$$

- **How It Is Proved:** Evaluates cumulative source work to `0` via `m33_step_source_work_zero` and `m33_cumTrajectorySum_zero`, merges `T_amb * ∑ σ + ∑ Q_Rad2D` into a single `cumTrajectorySum` via `m33_mul_cumTrajectorySum` and `← m33_cumTrajectorySum_add`, swaps subtraction order in `cetm_trajectory_forced_gouy_stodola_identity` via `m33_sub_sub_swap` to obtain `LW = E0 - A_N`, and shows `(E0 - E_min) - LW = A_N - E_min ≥ 0` from `h_exergy_lb`.
- **Physical & Engineering Implications:** Provides a **horizon-independent $L^1$ dissipation budget**: regardless of how stiff, nonlinear, hysteretic, or radiative an autonomous network is, total cumulative energy ever lost to entropy generation and 2D radiation over its entire infinite lifetime can never exceed $E_{\mathrm{Total},0}(0) - E_{\min}$.

#### 22. `cetm_infinite_horizon_lost_work_monotone_and_partition_bounds` — Corollary 36.4b (Lines `21785–21904`)

```lean
theorem cetm_infinite_horizon_lost_work_monotone_and_partition_bounds
    {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (traj : Nat → CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
    (T_amb E_min : F)
    (h_chain      : ∀ k : Nat, cetmTotalEnergy_0 (traj (k + 1)) = cetmTotalEnergy_1 (traj k))
    (h_tamb_const : ∀ k : Nat, (traj k).T_amb = T_amb)
    (hT_amb       : (0 : F) < T_amb)
    (hdt          : ∀ k : Nat, (0 : F) ≤ (traj k).dt)
    (hG_th        : ∀ (k : Nat) (e : Fin E), (0 : F) ≤ (traj k).G_th e)
    (hT_ln        : ∀ (k : Nat) (e : Fin E), (0 : F) < (traj k).T_ln e)
    (hD           : ∀ (k : Nat) (e : Fin E), IsDriftDiffusionDiode ((traj k).i_D e))
    (hB           : ∀ (k : Nat) (e : Fin E), (0 : F) ≤ (traj k).q_hyst_step e)
    (hGeddy       : ∀ (k : Nat) (e : Fin E), (0 : F) ≤ (traj k).G_eddy e)
    (hExc         : ∀ (k : Nat) (e : Fin E) (v : F), (0 : F) ≤ v * (traj k).i_exc e v)
    (hMos         : ∀ (k : Nat) (m : Fin M) (u1 u2 : F),
                      u1 < u2 → (traj k).F_ch m u1 < (traj k).F_ch m u2)
    (hMem         : ∀ (k : Nat) (e : Fin E),
                      (0 : F) ≤ (traj k).R_mem_bar e ((traj k).qM_0 e) ((traj k).qM_1 e))
    (h_no_src     : ∀ (k : Nat) (e : Fin E), (traj k).iS_bar e = 0)
    (h_exergy_lb  : ∀ N : Nat, E_min ≤
      cetmTotalEnergy_0 (traj N) -
      T_amb * cumTrajectorySum (fun k => cetmStepDeviceEntropy (traj k)) N)
    (N : Nat) :
    ((0 : F) ≤ cumTrajectorySum
      (fun k => T_amb * cetmStepClausiusEntropy (traj k) + cetmStepRad2D (traj k)) N) ∧
    (cumTrajectorySum
      (fun k => T_amb * cetmStepClausiusEntropy (traj k) + cetmStepRad2D (traj k)) N ≤
     cumTrajectorySum
      (fun k => T_amb * cetmStepClausiusEntropy (traj k) + cetmStepRad2D (traj k)) (N + 1)) ∧
    (cumTrajectorySum
      (fun k => T_amb * cetmStepClausiusEntropy (traj k) + cetmStepRad2D (traj k)) N ≤
        cetmTotalEnergy_0 (traj 0) - E_min) ∧
    (cumTrajectorySum (fun k => cetmStepClausiusEntropy (traj k)) N ≤
        (cetmTotalEnergy_0 (traj 0) - E_min) / T_amb) ∧
    (cumTrajectorySum (fun k => cetmStepRad2D (traj k)) N ≤
        cetmTotalEnergy_0 (traj 0) - E_min)
```

**Mathematical Statement:**
With $W_{\mathrm{lost}}(N) := \sum_{k=0}^{N-1} \big(T_{\mathrm{amb}} \sigma_{\mathrm{Clausius}}(k) + Q_{\mathrm{Rad2D}}(k)\big)$ for all $N \in \mathbb{N}$:
$$\begin{aligned}
& 0 \le W_{\mathrm{lost}}(N) \le W_{\mathrm{lost}}(N + 1) \le E_{\mathrm{Total},0}(0) - E_{\min}, \\
& \sum_{k=0}^{N-1} \sigma_{\mathrm{Clausius}}(k) \le \frac{E_{\mathrm{Total},0}(0) - E_{\min}}{T_{\mathrm{amb}}}, \qquad \sum_{k=0}^{N-1} Q_{\mathrm{Rad2D}}(k) \le E_{\mathrm{Total},0}(0) - E_{\min}
\end{aligned}$$

- **How It Is Proved:** Proves per-step lost-work non-negativity from `cetm_magnetocaloric_clausius_second_law` and `(traj k).h_rad2d_nonneg`, yielding $0 \le W_{\mathrm{lost}}(N)$ (`cumTrajectorySum_nonneg`) and monotonicity $W_{\mathrm{lost}}(N) \le W_{\mathrm{lost}}(N+1)$. Combines `cetm_infinite_horizon_dissipation_exhaustion_bound` with `m33_cumTrajectorySum_add` and non-negativity of each partition channel via `hyst_le_trans`, dividing by `T_amb > 0` (`cetm_div_nonneg`, `mul_inv_cancel`) for the Clausius entropy bound.
- **Physical & Engineering Implications:** Over $\mathbb{R}$ (or any Dedekind-complete ordered field), a monotonically non-decreasing sequence bounded above converges! Thus cumulative lifetime entropy production and cumulative radiated electromagnetic wave energy necessarily converge to finite limits as $N \to \infty$, preventing numerical blow-up or late-time instability in long-duration transient electro-thermal-EM simulations.

#### 23. `m33_cumTrajectorySum_ge_natScale` (Lines `21913–21922`)

```lean
theorem m33_cumTrajectorySum_ge_natScale (d : Nat → F) (eps : F) (N : Nat)
    (h_lb : ∀ k : Nat, k < N → eps ≤ d k) :
    m33_natScale N eps ≤ cumTrajectorySum d N
```

**Mathematical Statement:**
$$\big(\forall k < N, \; \varepsilon \le d_k\big) \implies N \bullet \varepsilon \le \sum_{k=0}^{N-1} d_k$$

- **How It Is Proved:** Structural induction on `N`: `le_refl 0` at `0`, and `hyst_add_le_add` combining the induction hypothesis on $k < n$ (`Nat.le.step hk`) with `h_lb n Nat.le.refl` at step `n`.
- **Physical & Engineering Implications:** Lower-bounds cumulative dissipation over an $N$-step active burst where each step dissipates at least $\varepsilon$.

#### 24. `cetm_discrete_barbalat_finite_burst_bound` — Corollary 36.4c (Lines `21929–21955`)

```lean
theorem cetm_discrete_barbalat_finite_burst_bound
    {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (traj : Nat → CompleteElectroThermoMagneticStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
    (T_amb E_min eps : F) (N : Nat)
    (h_chain      : ∀ k : Nat, cetmTotalEnergy_0 (traj (k + 1)) = cetmTotalEnergy_1 (traj k))
    (h_tamb_const : ∀ k : Nat, (traj k).T_amb = T_amb)
    (hT_amb       : T_amb ≠ 0)
    (h_no_src     : ∀ (k : Nat) (e : Fin E), (traj k).iS_bar e = 0)
    (h_exergy_lb  : E_min ≤
      cetmTotalEnergy_0 (traj N) -
      T_amb * cumTrajectorySum (fun k => cetmStepDeviceEntropy (traj k)) N) :
    ((∀ k : Nat, k < N →
       eps ≤ T_amb * cetmStepClausiusEntropy (traj k) + cetmStepRad2D (traj k)) →
      m33_natScale N eps ≤ cetmTotalEnergy_0 (traj 0) - E_min) ∧
    (cetmTotalEnergy_0 (traj 0) - E_min < m33_natScale N eps →
      ¬ (∀ k : Nat, k < N →
           eps ≤ T_amb * cetmStepClausiusEntropy (traj k) + cetmStepRad2D (traj k)))
```

**Mathematical Statement:**
$$\begin{aligned}
(1)\quad & \Big(\forall k < N, \; \varepsilon \le T_{\mathrm{amb}} \sigma_{\mathrm{Clausius}}(k) + Q_{\mathrm{Rad2D}}(k)\Big) \implies N \bullet \varepsilon \le E_{\mathrm{Total},0}(0) - E_{\min} \\
(2)\quad & E_{\mathrm{Total},0}(0) - E_{\min} < N \bullet \varepsilon \implies \neg \Big(\forall k < N, \; \varepsilon \le T_{\mathrm{amb}} \sigma_{\mathrm{Clausius}}(k) + Q_{\mathrm{Rad2D}}(k)\Big)
\end{aligned}$$

- **How It Is Proved:** Chains `m33_cumTrajectorySum_ge_natScale` with `cetm_infinite_horizon_dissipation_exhaustion_bound` via `hyst_le_trans` for (1), and takes the constructive contrapositive via `hyst_not_lt_iff_le.mpr` for (2).
- **Physical & Engineering Implications:** **Constructive Discrete Barbalat / LaSalle Lemma** over arbitrary non-Archimedean or Archimedean `OrderedField F`: without requiring `Classical.byContradiction` or real-analysis $\lim_{k \to \infty}$ limits, it places a hard quantitative cap $N \le \lfloor (E_0 - E_{\min}) / \varepsilon \rfloor$ on the number of steps during which an unforced multiphysics circuit can dissipate or radiate above threshold $\varepsilon$. Every resistive current, diode conduction transient, Fourier temperature gradient $T_{\ln,e} - T_{\mathrm{amb}}$, Barkhausen domain jump, and 2D radiated pulse must asymptotically relax to zero, leaving only lossless reactive LC/tank oscillations in the LaSalle invariant set.