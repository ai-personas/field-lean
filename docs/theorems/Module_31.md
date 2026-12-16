# Module 31: Voltage-Form Moving-Plate Co-Energy Split, Solenoid Reluctance Actuators, Curie–Lippmann Piezoelectric BVD Reciprocity, & Parametric Varactor Pumping

## Visual Proof & Implication Series (Module 31)

### 1. Labeled Educational Infographic — Gouy-Stodola Exergy Destruction, 3D Maxwell-Yee Exact Sequence & Batteries/Hall Circulators (Modules 21–36)
![Module 31 Educational Infographic](../../graphics/infographic_11_exergy_3d_yee_circulator_m21_m36.jpg)

### 2. Three-Panel Quantitative Step-by-Step Proof & Implication Storyboard
![Module 31 3-Panel Visual Proof Storyboard](../../graphics/proof_series_m31.png)

### 3. Physical Domain & Hardware Architecture Plate
![Module 31 Physical Architecture Plate](../../graphics/m25_31_mems_one_third_gap_pullin.jpg)

> **Lean 4.15.0 Module Source**: [`lean/modules/Module_31_Voltage_Form_Moving_Plate_Co_Energy_Split_Variab.lean`](../../lean/modules/Module_31_Voltage_Form_Moving_Plate_Co_Energy_Split_Variab.lean) (901 lines, **28 machine-verified theorems**, `0 sorryAx`, `0 Classical.choice`)


**Source File:** `axiomatic_circuits.lean` (Lines 17028–17928)  
**Lean Section:** `AxiomaticCircuits.PiezoelectricSolenoidAndParametricPumpModule`  
**Declaration Count:** 4 Definitions (`def`) and 28 Theorems (`theorem`) — **100% Documented**

![MEMS Moving-Plate Co-Energy & Piezo](../../graphics/fig_05_mems_voicecoil_piezo_cutaway.jpg)

## Intuitive Visual Walkthrough

How does electrical energy cross into mechanical motion—or pump low-noise RF gain—without assuming continuum calculus, analytical Lagrangians, Legendre-transformed co-energy potentials, or Manley–Rowe postulates? Module 31 derives four cornerstone electromechanical and parametric circuit laws purely algebraically over any `OrderedField F` from raw Implicit-Midpoint charge, flux, and Newton–Hooke–Navier equations:

1. **The Famous 50% / 50% Constant-Voltage Moving-Plate Battery Work Split ($\Delta W_{\mathrm{batt}} = 2 \Delta U_{\mathrm{cap}}$):** Across *any* finite transition $(C_0, v_0) \to (C_1, v_1)$ of a moving-plate MEMS capacitor, a single four-term algebraic swap (`m28_sub_swap`) splits midpoint electrical port work identically (`emergent_moving_cap_coenergy_work_split`):
$$\left(\frac{v_1 + v_0}{2}\right)(C_1 v_1 - C_0 v_0) = \underbrace{\left(\frac{C_1 v_1^2}{2} - \frac{C_0 v_0^2}{2}\right)}_{\Delta U_{\mathrm{cap}}} + \underbrace{\frac{(C_1 - C_0)(v_0 v_1)}{2}}_{\Delta W_{\mathrm{mech}}}.$$
When a DC battery holds voltage constant ($v_1 = v_0 = V$) during pull-in ($C_0 \to C_1$), battery work $\Delta W_{\mathrm{batt}} = V \Delta q = (C_1 - C_0) V^2$ is **always twice** the stored capacitor energy increment $\Delta U_{\mathrm{cap}} = \frac{1}{2}(C_1 - C_0)V^2$: **identically 50% goes into the electric field and 50% goes into mechanical plate work** (`emergent_constant_voltage_fifty_fifty_law`)—with **zero** Taylor small-signal approximation! Pairing this split with the singularity-free secant Maxwell force $F_{\mathrm{elec,sec}} = \frac{\varepsilon A v_0 v_1}{2(g_0 - x_1)(g_0 - x_0)}$ yields exact coupled MEMS energy conservation (`emergent_voltage_form_mems_conservation`).
2. **Variable-Inductance Solenoid Reluctance Force & Dual 50% / 50% Law:** Under exact $(C, v, q) \leftrightarrow (L, i, \Phi)$ duality, driving a variable-air-gap solenoid $L(x) = \mu_0 N^2 A / (g_0 - x)$ at constant coil current $I$ splits inductive flux work $\Delta W_{\mathrm{flux}} = (L_1 - L_0) I^2$ **50% into stored magnetic energy and 50% into mechanical plunger work** (`emergent_constant_current_fifty_fifty_law`), conserving total energy in resistive solenoid valves and relays (`emergent_solenoid_reluctance_actuator_conservation`).
3. **Curie–Lippmann Piezoelectric Reciprocity & Butterworth–Van Dyke (BVD) Equivalence:** Given Jacques & Pierre Curie's 1880 direct polarization law $q = C_S v + e_{\mathrm{direct}} x$ and Gabriel Lippmann's 1881 converse restoring-force law $F_{\mathrm{restore}} = k_E x - e_{\mathrm{converse}} v$, the step energy balance produces an exact non-reciprocity defect $\Delta t (e_{\mathrm{converse}} - e_{\mathrm{direct}})(\bar{v}\bar{u})$ (`emergent_piezoelectric_general_reciprocity_defect`). Thus **First-Law energy conservation holds if and only if $e_{\mathrm{direct}} = e_{\mathrm{converse}} = e_p$** (`emergent_piezoelectric_curie_lippmann_reciprocity_iff`)! From this BVD transformer equivalence follow both **open-circuit elastic stiffening** $k_D = k_E + e_p^2 / C_S > k_E$ (`emergent_piezoelectric_open_circuit_stiffening`, setting BVD antiresonance $f_p > f_s$) and **mechanically free capacitance enhancement** $C_T = C_S + e_p^2 / k_E > C_S$ (`emergent_piezoelectric_free_capacitance_enhancement`, adding motional capacitance $C_m = e_p^2 / k_E$).
4. **Parametric Varactor Pumping ($2 f_0$ Rayleigh / Manley–Rowe Cycle):** Applying the moving-plate co-energy split at **open circuit** ($C_{\max} v_0 = C_{\min} v_1 = q_0 \neq 0$) while pumping capacitance down $C_{\max} \to C_{\min}$ converts mechanical/optical/RF pump work directly into strictly positive electrical signal gain $\Delta U_1 = \frac{(C_{\max} - C_{\min})q_0^2}{2 C_{\max} C_{\min}} > 0$ (`emergent_parametric_varactor_pump_gain`), while resetting $C_{\min} \to C_{\max}$ at the $v = 0$ zero-crossing costs **zero work** (`emergent_parametric_zero_crossing_free_reset`), yielding strict net cycle amplification (`emergent_parametric_full_cycle_net_gain_pos`).

### Architecture & Proof Dependency Flow

```mermaid
flowchart TD
    A["Master Co-Energy Work Split: v_bar Δ(Cv) = Δ(1/2 C v²) + 1/2 ΔC v0 v1 (emergent_moving_cap_coenergy_work_split)"] --> B["Constant-Voltage 50%/50% Battery Law ΔW_batt = 2 ΔU_cap (emergent_constant_voltage_fifty_fifty_law)"]
    A --> C["Coupled Voltage-Form MEMS Conservation & Parallel-Plate Secant Force (emergent_voltage_form_mems_conservation)"]
    A --> D["Dual Moving-Inductor Co-Energy Split & 50%/50% Constant-Current Law (emergent_constant_current_fifty_fifty_law)"]
    D --> E["Solenoid Air-Gap Reluctance Force & Resistive Actuator Conservation (emergent_solenoid_reluctance_actuator_conservation)"]
    A --> F["Parametric Varactor Pump Stroke Gain + Zero-Crossing Free Reset (emergent_parametric_full_cycle_net_gain_pos)"]
    G["1-DOF Midpoint Newton-Hooke-Navier Balance (m28_mech_step_balance)"] --> C
    G --> E
    G --> H["Piezoelectric Reciprocity Defect dt (e_converse - e_direct) v_bar u_bar (emergent_piezoelectric_general_reciprocity_defect)"]
    H --> I["Curie-Lippmann BVD Reciprocity: First Law ⇔ e_direct = e_converse (emergent_piezoelectric_curie_lippmann_reciprocity_iff)"]
    I --> J["Open-Circuit Stiffening k_D = k_E + e_p²/C_S & Free Capacitance C_T = C_S + e_p²/k_E"]
```

## Electromechanical Transducer Geometry & Secant Force Definitions (`def`)

### `m28_cParallelPlate` (Lines 17358–17359)

```lean
def m28_cParallelPlate (epsA g0 x : F) : F :=
  epsA / (g0 - x)
```

**Mathematical Definition:**
$$C_{\mathrm{plate}}(\varepsilon A, g_0, x) = \frac{\varepsilon A}{g_0 - x}$$

**Physical Role:** Exact parallel-plate MEMS electrostatic capacitance as a rational function of plate displacement $x < g_0$, where $\varepsilon A = \varepsilon_0 \varepsilon_r A_{\mathrm{plate}}$ and $g_0$ is the zero-bias air gap.

### `m28_fElecParallelPlate` (Lines 17361–17362)

```lean
def m28_fElecParallelPlate (epsA g0 x0 x1 v0 v1 : F) : F :=
  (epsA * (v0 * v1)) / (2 * ((g0 - x1) * (g0 - x0)))
```

**Mathematical Definition:**
$$F_{\mathrm{elec,sec}}(\varepsilon A, g_0, x_0, x_1, v_0, v_1) = \frac{\varepsilon A \, (v_0 v_1)}{2 (g_0 - x_1)(g_0 - x_0)}$$

**Physical Role:** Singularity-free discrete secant Maxwell electrostatic pull-in force across finite step $(x_0, v_0) \to (x_1, v_1)$: requires **zero** `if x1 = x0` case split, satisfies $F_{\mathrm{elec,sec}}(x_1 - x_0) = \frac{1}{2}(C(x_1) - C(x_0)) v_0 v_1$ identically, and collapses on the diagonal $(x, v)$ to $\frac{\varepsilon A v^2}{2(g_0 - x)^2}$.

### `m28_lAirGapSolenoid` (Lines 17503–17504)

```lean
def m28_lAirGapSolenoid (muN2A g0 x : F) : F :=
  muN2A / (g0 - x)
```

**Mathematical Definition:**
$$L_{\mathrm{sol}}(\mu N^2 A, g_0, x) = \frac{\mu_0 N^2 A_{\mathrm{core}}}{g_0 - x}$$

**Physical Role:** Exact magnetic inductance of a variable-air-gap reluctance solenoid / electromagnetic valve actuator at plunger travel $x < g_0$, with magnetic circuit constant $\mu N^2 A = \mu_0 N^2 A_{\mathrm{core}}$.

### `m28_fMagAirGapSolenoid` (Lines 17506–17507)

```lean
def m28_fMagAirGapSolenoid (muN2A g0 x0 x1 i0 i1 : F) : F :=
  (muN2A * (i0 * i1)) / (2 * ((g0 - x1) * (g0 - x0)))
```

**Mathematical Definition:**
$$F_{\mathrm{mag,sec}}(\mu N^2 A, g_0, x_0, x_1, i_0, i_1) = \frac{\mu N^2 A \, (i_0 i_1)}{2 (g_0 - x_1)(g_0 - x_0)}$$

**Physical Role:** Singularity-free discrete secant Maxwell magnetic reluctance pull force across $(x_0, i_0) \to (x_1, i_1)$, satisfying $F_{\mathrm{mag,sec}}(x_1 - x_0) = \frac{1}{2}(L(x_1) - L(x_0)) i_0 i_1$ for all $x_0, x_1 < g_0$ and reducing at $(x, i)$ to $\frac{\mu_0 N^2 A i^2}{2(g_0 - x)^2}$.

## Complete Theorem Catalog (28 Theorems — 100% Coverage)

### 1. `m28_add_right_comm` (Lines 17075–17076)

**Lean 4.15.0 Signature:**
```lean
theorem m28_add_right_comm (a b c : F) : (a + b) + c = (a + c) + b
```

**Mathematical Statement:**
$$\forall\, a, b, c \in F,\quad (a + b) + c = (a + c) + b$$

**How It Is Proved:** Reassociates via `add_assoc a b c`, swaps $b + c = c + b$ via `add_comm`, and restores left grouping via `← add_assoc a c b`.

**Physical & Engineering Implications:** Permutes spring restoring power, viscous damper dissipation, and external mechanical work inside Newton–Hooke–Navier energy balances.

### 2. `m28_sub_swap` (Lines 17078–17079)

**Lean 4.15.0 Signature:**
```lean
theorem m28_sub_swap (a b c d : F) : (a - b) + (c - d) = (a - d) + (c - b)
```

**Mathematical Statement:**
$$\forall\, a, b, c, d \in F,\quad (a - b) + (c - d) = (a - d) + (c - b)$$

**How It Is Proved:** Applies `sub_add_sub_comm` twice and commutes $b + d = d + b$ via `add_comm`.

**Physical & Engineering Implications:** The single algebraic swap that transforms expanded midpoint port work $(C_1 v_1^2 - C_0 v_0 v_1) + (C_1 v_0 v_1 - C_0 v_0^2)$ into stored electrostatic energy change $(C_1 v_1^2 - C_0 v_0^2)$ plus co-energy mechanical work $(C_1 v_0 v_1 - C_0 v_0 v_1)$!

### 3. `m28_half_diag` (Lines 17081–17085)

**Lean 4.15.0 Signature:**
```lean
theorem m28_half_diag (x : F) : (x + x) / 2 = x
```

**Mathematical Statement:**
$$\forall\, x \in F,\quad \frac{x + x}{2} = x$$

**How It Is Proved:** Rewrites $x + x = x \cdot (1 + 1) = x \cdot 2$ via `mul_add` and `mul_one`, then cancels `/ 2` via `mul_div_cancel_right x two_ne_zero`.

**Physical & Engineering Implications:** Collapses midpoint voltage $(V + V)/2 = V$ and midpoint current $(I + I)/2 = I$ when specializing the general moving-plate work split to constant-voltage or constant-current actuation.

### 4. `m28_div_two_sub` (Lines 17087–17088)

**Lean 4.15.0 Signature:**
```lean
theorem m28_div_two_sub (a b : F) : a / 2 - b / 2 = (a - b) / 2
```

**Mathematical Statement:**
$$\forall\, a, b \in F,\quad \frac{a}{2} - \frac{b}{2} = \frac{a - b}{2}$$

**How It Is Proved:** Converts division by $2$ to right-multiplication by $2^{-1}$ via `div_eq_mul_inv` and factors via `← sub_mul`.

**Physical & Engineering Implications:** Combines endpoint stored energies $\frac{1}{2} C_1 V^2 - \frac{1}{2} C_0 V^2 = \frac{1}{2}(C_1 - C_0)V^2$ in the 50%/50% equipartition proof.

### 5. `m28_neg_div_two` (Lines 17090–17091)

**Lean 4.15.0 Signature:**
```lean
theorem m28_neg_div_two (a : F) : -(a / 2) = (-a) / 2
```

**Mathematical Statement:**
$$\forall\, a \in F,\quad -\left(\frac{a}{2}\right) = \frac{-a}{2}$$

**How It Is Proved:** Rewrites both sides with `div_eq_mul_inv` and moves negation inside the left factor via `neg_mul`.

**Physical & Engineering Implications:** Flips $-\frac{(C_1 - C_0) v_0 v_1}{2} = \frac{(C_0 - C_1) v_0 v_1}{2}$ when computing positive pump work injected by decreasing varactor capacitance $C_1 < C_0$.

### 6. `m28_three_energy_diff` (Lines 17093–17101)

**Lean 4.15.0 Signature:**
```lean
theorem m28_three_energy_diff (e1 m1 k1 e0 m0 k0 : F) :
    (e1 + m1 + k1) - (e0 + m0 + k0) = (e1 - e0) + ((m1 - m0) + (k1 - k0))
```

**Mathematical Statement:**
$$(e_1 + m_1 + k_1) - (e_0 + m_0 + k_0) = (e_1 - e_0) + \bigl((m_1 - m_0) + (k_1 - k_0)\bigr)$$

**How It Is Proved:** Applies `sub_add_sub_comm` twice and reassociates via `add_assoc`.

**Physical & Engineering Implications:** Splits total 3-domain stored transducer energy increments (electrical/magnetic + kinetic mass + elastic Hooke spring) into modular subsystem energy increments.

### 7. `m28_eq_of_mul_left_cancel` (Lines 17103–17105)

**Lean 4.15.0 Signature:**
```lean
theorem m28_eq_of_mul_left_cancel {k a b : F} (hk : k ≠ 0) (h : k * a = k * b) : a = b
```

**Mathematical Statement:**
$$\forall\, k, a, b \in F,\quad k \neq 0 \implies (k \cdot a = k \cdot b \implies a = b)$$

**How It Is Proved:** Commutes $a \cdot k = k \cdot a$ and $k \cdot b = b \cdot k$ and delegates to `eq_of_mul_right_cancel hk`.

**Physical & Engineering Implications:** Clears non-zero clamped capacitance $C_S > 0$, short-circuit stiffness $k_E > 0$, and time step $\Delta t \neq 0$ in piezoelectric stiffening, permittivity enhancement, and Curie–Lippmann reciprocity proofs.

### 8. `m28_mech_step_balance` (Lines 17111–17154)

**Lean 4.15.0 Signature:**
```lean
theorem m28_mech_step_balance
    {M K B_damp dt F_drive F_ext x0 x1 u0 u1 x_bar u_bar : F}
    (h_ubar : u_bar = (u1 + u0) / 2)
    (h_xbar : x_bar = (x1 + x0) / 2)
    (h_kin : x1 - x0 = dt * u_bar)
    (h_newton : M * (u1 - u0) = dt * ((F_drive - K * x_bar) - B_damp * u_bar + F_ext)) :
    (((M * sq u1) / 2 - (M * sq u0) / 2) + ((K * sq x1) / 2 - (K * sq x0) / 2)) +
      dt * (B_damp * sq u_bar) =
    dt * (F_drive * u_bar + F_ext * u_bar)
```

**Mathematical Statement:**
$$\bar{u} = \frac{u_1 + u_0}{2} \land \bar{x} = \frac{x_1 + x_0}{2} \land x_1 - x_0 = \Delta t\,\bar{u} \land M(u_1 - u_0) = \Delta t\bigl((F_{\mathrm{drive}} - K \bar{x}) - B_{\mathrm{damp}} \bar{u} + F_{\mathrm{ext}}\bigr) \implies \Delta\!\left(\frac{M u^2}{2} + \frac{K x^2}{2}\right) + \Delta t \, B_{\mathrm{damp}} \bar{u}^2 = \Delta t \bigl(F_{\mathrm{drive}} \bar{u} + F_{\mathrm{ext}} \bar{u}\bigr)$$

**How It Is Proved:** Applies `midpoint_quadratic_diff` independently to kinetic energy $(M u^2)/2$ and spring potential energy $(K x^2)/2$, substitutes the Implicit-Midpoint kinematic and Newton updates, and cancels internal spring power $\mp K \bar{x} \bar{u}$ and damper power $\mp B_{\mathrm{damp}} \bar{u}^2$ via `m28_add_right_comm` and `sub_add_cancel`.

**Physical & Engineering Implications:** Reusable symplectic 1-DOF mechanical backbone shared across all three electromechanical actuator families in Module 31: electrostatic MEMS plates, magnetic reluctance solenoids, and piezoelectric crystal resonators.

### 9. `m28_inverse_gap_secant_identity` (Lines 17160–17202)

**Lean 4.15.0 Signature:**
```lean
theorem m28_inverse_gap_secant_identity
    (K_geom g0 x0 x1 y0 y1 : F)
    (hg0 : g0 - x0 ≠ 0) (hg1 : g0 - x1 ≠ 0) :
    ((K_geom * (y0 * y1)) / (2 * ((g0 - x1) * (g0 - x0)))) * (x1 - x0) =
      (((K_geom / (g0 - x1)) - (K_geom / (g0 - x0))) * (y0 * y1)) / 2
```

**Mathematical Statement:**
$$g_0 - x_0 \neq 0 \land g_0 - x_1 \neq 0 \implies \frac{K_{\mathrm{geom}}(y_0 y_1)}{2(g_0 - x_1)(g_0 - x_0)}(x_1 - x_0) = \frac{\left(\dfrac{K_{\mathrm{geom}}}{g_0 - x_1} - \dfrac{K_{\mathrm{geom}}}{g_0 - x_0}\right)(y_0 y_1)}{2}$$

**How It Is Proved:** Sets $d_1 = g_0 - x_1$ and $d_0 = g_0 - x_0$, proves $d_0 - d_1 = x_1 - x_0$ via `sub_add_sub_cancel`, clears the common non-zero denominator $2(d_1 d_0) \neq 0$ via `eq_of_mul_right_cancel`, and matches both sides to $K_{\mathrm{geom}}(x_1 - x_0)(y_0 y_1)$.

**Physical & Engineering Implications:** Unifies nonlinear inverse-gap secant force generation for both electrostatic parallel-plate MEMS ($K_{\mathrm{geom}} = \varepsilon A,\, y = v$) and magnetic air-gap solenoids ($K_{\mathrm{geom}} = \mu_0 N^2 A,\, y = i$), eliminating removable $0/0$ singularities when $x_1 = x_0$.

### 10. `emergent_moving_cap_coenergy_work_split` (Lines 17212–17250)

**Lean 4.15.0 Signature:**
```lean
theorem emergent_moving_cap_coenergy_work_split (C0 C1 v0 v1 : F) :
    ((v1 + v0) / 2) * (C1 * v1 - C0 * v0) =
      ((C1 * sq v1) / 2 - (C0 * sq v0) / 2) + ((C1 - C0) * (v0 * v1)) / 2
```

**Mathematical Statement:**
$$\left(\frac{v_1 + v_0}{2}\right)(C_1 v_1 - C_0 v_0) = \left(\frac{C_1 v_1^2}{2} - \frac{C_0 v_0^2}{2}\right) + \frac{(C_1 - C_0)(v_0 v_1)}{2}$$

**How It Is Proved:** Clears `/ 2` via `eq_of_mul_right_cancel two_ne_zero`, expands $(v_1 + v_0)(C_1 v_1 - C_0 v_0) = (C_1 v_1^2 - C_0 v_0 v_1) + (C_1 v_0 v_1 - C_0 v_0^2)$, and applies `m28_sub_swap` to regroup directly into $(C_1 v_1^2 - C_0 v_0^2) + (C_1 - C_0)(v_0 v_1)$.

**Physical & Engineering Implications:** **Exact Non-Taylor Moving-Plate Co-Energy Identity:** holds across *arbitrarily large* nonlinear capacitance jumps $C_0 \to C_1$ and voltage swings $v_0 \to v_1$ over any `OrderedField F`, splitting electrical port work $\bar{v} \Delta q$ into exact stored electrostatic energy increment $\Delta U_{\mathrm{cap}}$ plus discrete mechanical co-energy work $\frac{1}{2} \Delta C \, v_0 v_1$.

### 11. `emergent_constant_voltage_fifty_fifty_law` (Lines 17258–17285)

**Lean 4.15.0 Signature:**
```lean
theorem emergent_constant_voltage_fifty_fifty_law (C0 C1 V : F) :
    let dW_batt
```

**Mathematical Statement:**
$$\text{For } \Delta W_{\mathrm{batt}} := V(C_1 V - C_0 V),\; \Delta U_{\mathrm{elec}} := \frac{C_1 V^2}{2} - \frac{C_0 V^2}{2},\; \Delta W_{\mathrm{mech}} := \frac{(C_1 - C_0)V^2}{2}: \quad \Delta W_{\mathrm{batt}} = (C_1 - C_0)V^2 \;\land\; \Delta U_{\mathrm{elec}} = \Delta W_{\mathrm{mech}} = \frac{(C_1 - C_0)V^2}{2} \;\land\; \Delta W_{\mathrm{batt}} = \Delta U_{\mathrm{elec}} + \Delta W_{\mathrm{mech}} \;\land\; (C_0 < C_1 \land V \neq 0 \implies \Delta W_{\mathrm{mech}} > 0)$$

**How It Is Proved:** Specializes `emergent_moving_cap_coenergy_work_split` to $v_1 = v_0 = V$, collapses $(V + V)/2 = V$ via `m28_half_diag`, simplifies $\Delta U_{\mathrm{elec}}$ via `m28_div_two_sub`, and proves $\Delta W_{\mathrm{mech}} > 0$ for $C_0 < C_1,\, V \neq 0$ via `sub_pos_of_lt` and `sq_pos_of_ne_zero`.

**Physical & Engineering Implications:** **The Famous 50% / 50% Constant-Voltage Battery Work Law ($\Delta W_{\mathrm{batt}} = 2 \Delta U_{\mathrm{elec}}$):** whenever a constant-voltage DC source $V$ drives a moving-plate MEMS capacitor (comb drive, RF switch, microphone, or AFM cantilever) from $C_0$ to $C_1$—regardless of plate geometry, spring nonlinearity, or stroke amplitude—**exactly 50% of the battery energy goes into stored electric field energy and 50% goes into mechanical work on the moving plate!**

### 12. `emergent_voltage_form_mems_conservation` (Lines 17294–17327)

**Lean 4.15.0 Signature:**
```lean
theorem emergent_voltage_form_mems_conservation
    {C0 C1 v0 v1 v_bar i_bar M K B_damp dt F_elec F_ext x0 x1 u0 u1 x_bar u_bar : F}
    (h_vbar : v_bar = (v1 + v0) / 2)
    (h_cap : C1 * v1 - C0 * v0 = dt * i_bar)
    (h_ubar : u_bar = (u1 + u0) / 2)
    (h_xbar : x_bar = (x1 + x0) / 2)
    (h_kin : x1 - x0 = dt * u_bar)
    (h_newton : M * (u1 - u0) = dt * ((F_elec - K * x_bar) - B_damp * u_bar + F_ext))
    (h_force : F_elec * (x1 - x0) = ((C1 - C0) * (v0 * v1)) / 2) :
    (((C1 * sq v1) / 2 + (M * sq u1) / 2 + (K * sq x1) / 2) -
     ((C0 * sq v0) / 2 + (M * sq u0) / 2 + (K * sq x0) / 2)) +
      dt * (B_damp * sq u_bar) =
    dt * (v_bar * i_bar + F_ext * u_bar)
```

**Mathematical Statement:**
$$\Delta\!\left(\frac{C v^2}{2} + \frac{M u^2}{2} + \frac{K x^2}{2}\right) + \Delta t \, B_{\mathrm{damp}} \bar{u}^2 = \Delta t \bigl(\bar{v} \bar{i} + F_{\mathrm{ext}} \bar{u}\bigr)$$

**How It Is Proved:** Substitutes charge continuity $C_1 v_1 - C_0 v_0 = \Delta t \bar{i}$, secant electrostatic force $F_{\mathrm{elec}}(x_1 - x_0) = \frac{1}{2}(C_1 - C_0)v_0 v_1$, and kinematics $x_1 - x_0 = \Delta t \bar{u}$ into `emergent_moving_cap_coenergy_work_split` to obtain $\Delta U_C = \Delta t (\bar{v} \bar{i}) - \Delta t (F_{\mathrm{elec}} \bar{u})$. Adds `m28_mech_step_balance` so that internal electrostatic transducer power $\mp \Delta t (F_{\mathrm{elec}} \bar{u})$ cancels identically via `sub_add_cancel`.

**Physical & Engineering Implications:** Guarantees exact discrete First-Law energy conservation in coupled voltage-capacitance $(v, C(x))$ MEMS MNA simulators without small-displacement Taylor linearization—critical for simulating large-stroke MEMS pull-in and snap-through dynamics without numerical energy drift.

### 13. `emergent_voltage_form_mems_passive_decay` (Lines 17331–17356)

**Lean 4.15.0 Signature:**
```lean
theorem emergent_voltage_form_mems_passive_decay
    {C0 C1 v0 v1 v_bar i_bar M K B_damp dt F_elec F_ext x0 x1 u0 u1 x_bar u_bar : F}
    (h_vbar : v_bar = (v1 + v0) / 2)
    (h_cap : C1 * v1 - C0 * v0 = dt * i_bar)
    (h_ubar : u_bar = (u1 + u0) / 2)
    (h_xbar : x_bar = (x1 + x0) / 2)
    (h_kin : x1 - x0 = dt * u_bar)
    (h_newton : M * (u1 - u0) = dt * ((F_elec - K * x_bar) - B_damp * u_bar + F_ext))
    (h_force : F_elec * (x1 - x0) = ((C1 - C0) * (v0 * v1)) / 2)
    (hi0 : i_bar = 0) (hF0 : F_ext = 0)
    (hdt : (0 : F) ≤ dt) (hB : (0 : F) ≤ B_damp) :
    ((C1 * sq v1) / 2 + (M * sq u1) / 2 + (K * sq x1) / 2) ≤
    ((C0 * sq v0) / 2 + (M * sq u0) / 2 + (K * sq x0) / 2)
```

**Mathematical Statement:**
$$\bar{i} = 0 \land F_{\mathrm{ext}} = 0 \land \Delta t \ge 0 \land B_{\mathrm{damp}} \ge 0 \implies \frac{C_1 v_1^2}{2} + \frac{M u_1^2}{2} + \frac{K x_1^2}{2} \le \frac{C_0 v_0^2}{2} + \frac{M u_0^2}{2} + \frac{K x_0^2}{2}$$

**How It Is Proved:** Specializes `emergent_voltage_form_mems_conservation` to $\bar{i} = 0$ and $F_{\mathrm{ext}} = 0$, isolates $E_0 - E_1 = \Delta t B_{\mathrm{damp}} \bar{u}^2 \ge 0$ via `eq_neg_of_add_eq_zero`, `neg_sub`, and `sq_nonneg`, and concludes $E_1 \le E_0$ via `hyst_sub_nonneg_iff.mp`.

**Physical & Engineering Implications:** Proves unconditional discrete Lyapunov stability of an unforced open-circuit moving-plate MEMS resonator for arbitrarily large time steps $\Delta t \ge 0$.

### 14. `emergent_parallel_plate_voltage_secant_force` (Lines 17370–17380)

**Lean 4.15.0 Signature:**
```lean
theorem emergent_parallel_plate_voltage_secant_force
    (epsA g0 x0 x1 v0 v1 : F)
    (hx0 : x0 < g0) (hx1 : x1 < g0) :
    m28_fElecParallelPlate epsA g0 x0 x1 v0 v1 * (x1 - x0) =
      ((m28_cParallelPlate epsA g0 x1 - m28_cParallelPlate epsA g0 x0) * (v0 * v1)) / 2 ∧
    m28_fElecParallelPlate epsA g0 x0 x0 v0 v0 =
      (epsA * sq v0) / (2 * sq (g0 - x0))
```

**Mathematical Statement:**
$$x_0 < g_0 \land x_1 < g_0 \implies F_{\mathrm{elec,sec}}(x_1 - x_0) = \frac{\bigl(C_{\mathrm{plate}}(x_1) - C_{\mathrm{plate}}(x_0)\bigr)(v_0 v_1)}{2} \;\land\; F_{\mathrm{elec,sec}}(x_0, x_0, v_0, v_0) = \frac{\varepsilon A \, v_0^2}{2(g_0 - x_0)^2}$$

**How It Is Proved:** Unfolds `m28_fElecParallelPlate` and `m28_cParallelPlate`, proves the finite-step secant work identity by instantiating `m28_inverse_gap_secant_identity` with $g_0 - x_0 > 0$ and $g_0 - x_1 > 0$, and proves the continuum Maxwell force limit at $(x_0, v_0)$ by definitional reflexivity `rfl`.

**Physical & Engineering Implications:** Supplies a closed-form, division-by-$\Delta x$-free electrostatic force stamp for parallel-plate MEMS simulators that satisfies `emergent_voltage_form_mems_conservation` down to arbitrarily small gaps $x < g_0$ before contact pull-in.

### 15. `emergent_moving_ind_coenergy_work_split` (Lines 17388–17391)

**Lean 4.15.0 Signature:**
```lean
theorem emergent_moving_ind_coenergy_work_split (L0 L1 i0 i1 : F) :
    ((i1 + i0) / 2) * (L1 * i1 - L0 * i0) =
      ((L1 * sq i1) / 2 - (L0 * sq i0) / 2) + ((L1 - L0) * (i0 * i1)) / 2
```

**Mathematical Statement:**
$$\left(\frac{i_1 + i_0}{2}\right)(L_1 i_1 - L_0 i_0) = \left(\frac{L_1 i_1^2}{2} - \frac{L_0 i_0^2}{2}\right) + \frac{(L_1 - L_0)(i_0 i_1)}{2}$$

**How It Is Proved:** Proved in one line by exact electromagnetic algebraic duality, directly instantiating `emergent_moving_cap_coenergy_work_split L0 L1 i0 i1` under $(C, v, q) \leftrightarrow (L, i, \Phi)$.

**Physical & Engineering Implications:** Decomposes coil flux-linkage electrical work $\bar{i} \Delta \Phi$ across any moving-core or moving-armature variable inductor $L(x)$ into stored magnetic field energy $\Delta(\frac{1}{2} L i^2)$ plus mechanical magnetic co-energy reluctance work $\frac{1}{2}(L_1 - L_0) i_0 i_1$.

### 16. `emergent_constant_current_fifty_fifty_law` (Lines 17399–17409)

**Lean 4.15.0 Signature:**
```lean
theorem emergent_constant_current_fifty_fifty_law (L0 L1 I : F) :
    let dW_flux
```

**Mathematical Statement:**
$$\text{For } \Delta W_{\mathrm{flux}} := I(L_1 I - L_0 I),\; \Delta U_{\mathrm{mag}} := \frac{L_1 I^2}{2} - \frac{L_0 I^2}{2},\; \Delta W_{\mathrm{mech}} := \frac{(L_1 - L_0)I^2}{2}: \quad \Delta W_{\mathrm{flux}} = (L_1 - L_0)I^2 = \Delta U_{\mathrm{mag}} + \Delta W_{\mathrm{mech}} \;\land\; \Delta U_{\mathrm{mag}} = \Delta W_{\mathrm{mech}} = \frac{(L_1 - L_0)I^2}{2}$$

**How It Is Proved:** Directly instantiates `emergent_constant_voltage_fifty_fifty_law L0 L1 I` by exact $(C, V) \leftrightarrow (L, I)$ duality.

**Physical & Engineering Implications:** **Constant-Current 50% / 50% Solenoid Reluctance Law:** when a current-regulated coil driver holds current $I$ constant as a ferromagnetic plunger pulls in ($L_0 \to L_1$, $L_1 > L_0$), **exactly half** of the inductive flux work $I \Delta \Phi = (L_1 - L_0)I^2$ converts into mechanical plunger stroke work and **half** increases stored magnetic field energy!

### 17. `emergent_solenoid_reluctance_actuator_conservation` (Lines 17419–17469)

**Lean 4.15.0 Signature:**
```lean
theorem emergent_solenoid_reluctance_actuator_conservation
    {L0 L1 i0 i1 i_bar v_bar R M K B_damp dt F_mag F_ext x0 x1 u0 u1 x_bar u_bar : F}
    (h_ibar : i_bar = (i1 + i0) / 2)
    (h_coil : L1 * i1 - L0 * i0 = dt * (v_bar - R * i_bar))
    (h_ubar : u_bar = (u1 + u0) / 2)
    (h_xbar : x_bar = (x1 + x0) / 2)
    (h_kin : x1 - x0 = dt * u_bar)
    (h_newton : M * (u1 - u0) = dt * ((F_mag - K * x_bar) - B_damp * u_bar + F_ext))
    (h_force : F_mag * (x1 - x0) = ((L1 - L0) * (i0 * i1)) / 2) :
    (((L1 * sq i1) / 2 + (M * sq u1) / 2 + (K * sq x1) / 2) -
     ((L0 * sq i0) / 2 + (M * sq u0) / 2 + (K * sq x0) / 2)) +
      dt * (R * sq i_bar + B_damp * sq u_bar) =
    dt * (v_bar * i_bar + F_ext * u_bar)
```

**Mathematical Statement:**
$$\Delta\!\left(\frac{L i^2}{2} + \frac{M u^2}{2} + \frac{K x^2}{2}\right) + \Delta t\bigl(R \bar{i}^2 + B_{\mathrm{damp}} \bar{u}^2\bigr) = \Delta t\bigl(\bar{v}\bar{i} + F_{\mathrm{ext}}\bar{u}\bigr)$$

**How It Is Proved:** Combines `emergent_moving_ind_coenergy_work_split` with the resistive Faraday coil law $L_1 i_1 - L_0 i_0 = \Delta t(\bar{v} - R \bar{i})$ and secant magnetic reluctance force $F_{\mathrm{mag}}(x_1 - x_0) = \frac{1}{2}(L_1 - L_0)i_0 i_1$ to isolate $\Delta U_L + \Delta t R \bar{i}^2 = \Delta t(\bar{v}\bar{i}) - \Delta t(F_{\mathrm{mag}}\bar{u})$, then adds `m28_mech_step_balance` to cancel $\mp \Delta t(F_{\mathrm{mag}}\bar{u})$ identically.

**Physical & Engineering Implications:** Establishes exact First-Law energy conservation for resistive electromagnetic relays, fuel-injector solenoids, magnetic levitation bearings, and switched-reluctance motor phases.

### 18. `emergent_solenoid_reluctance_passive_decay` (Lines 17473–17501)

**Lean 4.15.0 Signature:**
```lean
theorem emergent_solenoid_reluctance_passive_decay
    {L0 L1 i0 i1 i_bar v_bar R M K B_damp dt F_mag F_ext x0 x1 u0 u1 x_bar u_bar : F}
    (h_ibar : i_bar = (i1 + i0) / 2)
    (h_coil : L1 * i1 - L0 * i0 = dt * (v_bar - R * i_bar))
    (h_ubar : u_bar = (u1 + u0) / 2)
    (h_xbar : x_bar = (x1 + x0) / 2)
    (h_kin : x1 - x0 = dt * u_bar)
    (h_newton : M * (u1 - u0) = dt * ((F_mag - K * x_bar) - B_damp * u_bar + F_ext))
    (h_force : F_mag * (x1 - x0) = ((L1 - L0) * (i0 * i1)) / 2)
    (hv0 : v_bar = 0) (hF0 : F_ext = 0)
    (hdt : (0 : F) ≤ dt) (hR : (0 : F) ≤ R) (hB : (0 : F) ≤ B_damp) :
    ((L1 * sq i1) / 2 + (M * sq u1) / 2 + (K * sq x1) / 2) ≤
    ((L0 * sq i0) / 2 + (M * sq u0) / 2 + (K * sq x0) / 2)
```

**Mathematical Statement:**
$$\bar{v} = 0 \land F_{\mathrm{ext}} = 0 \land \Delta t, R, B_{\mathrm{damp}} \ge 0 \implies \frac{L_1 i_1^2}{2} + \frac{M u_1^2}{2} + \frac{K x_1^2}{2} \le \frac{L_0 i_0^2}{2} + \frac{M u_0^2}{2} + \frac{K x_0^2}{2}$$

**How It Is Proved:** Specializes `emergent_solenoid_reluctance_actuator_conservation` to a shorted coil ($\bar{v} = 0$) with zero external force ($F_{\mathrm{ext}} = 0$), proving $E_0 - E_1 = \Delta t(R \bar{i}^2 + B_{\mathrm{damp}} \bar{u}^2) \ge 0$.

**Physical & Engineering Implications:** Certifies unconditional energy decay and flyback/eddy-damped stability of unforced shorted-coil solenoid actuators.

### 19. `emergent_solenoid_airgap_reluctance_secant_force` (Lines 17515–17525)

**Lean 4.15.0 Signature:**
```lean
theorem emergent_solenoid_airgap_reluctance_secant_force
    (muN2A g0 x0 x1 i0 i1 : F)
    (hx0 : x0 < g0) (hx1 : x1 < g0) :
    m28_fMagAirGapSolenoid muN2A g0 x0 x1 i0 i1 * (x1 - x0) =
      ((m28_lAirGapSolenoid muN2A g0 x1 - m28_lAirGapSolenoid muN2A g0 x0) * (i0 * i1)) / 2 ∧
    m28_fMagAirGapSolenoid muN2A g0 x0 x0 i0 i0 =
      (muN2A * sq i0) / (2 * sq (g0 - x0))
```

**Mathematical Statement:**
$$x_0 < g_0 \land x_1 < g_0 \implies F_{\mathrm{mag,sec}}(x_1 - x_0) = \frac{\bigl(L_{\mathrm{sol}}(x_1) - L_{\mathrm{sol}}(x_0)\bigr)(i_0 i_1)}{2} \;\land\; F_{\mathrm{mag,sec}}(x_0, x_0, i_0, i_0) = \frac{\mu_0 N^2 A_{\mathrm{core}} \, i_0^2}{2(g_0 - x_0)^2}$$

**How It Is Proved:** Unfolds `m28_fMagAirGapSolenoid` and `m28_lAirGapSolenoid`, applies `m28_inverse_gap_secant_identity` for $x_0, x_1 < g_0$, and verifies the diagonal Maxwell reluctance pull-force formula by `rfl`.

**Physical & Engineering Implications:** Provides an exact energy-conserving discrete reluctance force law for C-core electromagnets, contactor armatures, and proportional hydraulic solenoid valves.

### 20. `emergent_piezoelectric_general_reciprocity_defect` (Lines 17538–17621)

**Lean 4.15.0 Signature:**
```lean
theorem emergent_piezoelectric_general_reciprocity_defect
    {C_S k_E e_direct e_converse M B_damp dt q0 q1 v0 v1 v_bar i_bar
     x0 x1 u0 u1 x_bar u_bar F_restore_bar F_ext : F}
    (hq0 : q0 = C_S * v0 + e_direct * x0)
    (hq1 : q1 = C_S * v1 + e_direct * x1)
    (h_restore : F_restore_bar = k_E * x_bar - e_converse * v_bar)
    (h_vbar : v_bar = (v1 + v0) / 2)
    (h_charge : q1 - q0 = dt * i_bar)
    (h_ubar : u_bar = (u1 + u0) / 2)
    (h_xbar : x_bar = (x1 + x0) / 2)
    (h_kin : x1 - x0 = dt * u_bar)
    (h_newton : M * (u1 - u0) = dt * (F_ext - F_restore_bar - B_damp * u_bar)) :
    (((C_S * sq v1) / 2 + (M * sq u1) / 2 + (k_E * sq x1) / 2) -
     ((C_S * sq v0) / 2 + (M * sq u0) / 2 + (k_E * sq x0) / 2)) +
      dt * (B_damp * sq u_bar) =
    dt * (v_bar * i_bar + F_ext * u_bar) +
      dt * ((e_converse - e_direct) * (v_bar * u_bar))
```

**Mathematical Statement:**
$$q = C_S v + e_{\mathrm{direct}} x \;\land\; \bar{F}_{\mathrm{restore}} = k_E \bar{x} - e_{\mathrm{converse}} \bar{v} \implies \Delta\!\left(\frac{C_S v^2}{2} + \frac{M u^2}{2} + \frac{k_E x^2}{2}\right) + \Delta t \, B_{\mathrm{damp}} \bar{u}^2 = \Delta t\bigl(\bar{v}\bar{i} + F_{\mathrm{ext}}\bar{u}\bigr) + \Delta t\bigl((e_{\mathrm{converse}} - e_{\mathrm{direct}})(\bar{v}\bar{u})\bigr)$$

**How It Is Proved:** Expands charge increment $q_1 - q_0 = C_S(v_1 - v_0) + e_{\mathrm{direct}} \Delta t \bar{u}$ against $\bar{v}$ using `midpoint_quadratic_diff` to get $\Delta U_{C_S} = \Delta t(\bar{v}\bar{i}) - \Delta t(e_{\mathrm{direct}} \bar{v}\bar{u})$. Rewrites Newton crystal mechanics into standard `m28_mech_step_balance` form with drive force $e_{\mathrm{converse}} \bar{v}$, adds the electrical and mechanical balances, and isolates the exact non-reciprocity defect $\Delta t (e_{\mathrm{converse}} - e_{\mathrm{direct}})(\bar{v}\bar{u})$.

**Physical & Engineering Implications:** Exposes the exact physical mechanism linking Jacques & Pierre Curie's 1880 direct piezoelectric effect ($q = C_S v + e_{\mathrm{direct}} x$) to Gabriel Lippmann's 1881 thermodynamically predicted converse piezoelectric effect ($F = k_E x - e_{\mathrm{converse}} v$)—without postulating a Helmholtz or Gibbs crystal potential!

### 21. `emergent_piezoelectric_direct_converse_conservation` (Lines 17629–17648)

**Lean 4.15.0 Signature:**
```lean
theorem emergent_piezoelectric_direct_converse_conservation
    {C_S k_E e_p M B_damp dt q0 q1 v0 v1 v_bar i_bar
     x0 x1 u0 u1 x_bar u_bar F_restore_bar F_ext : F}
    (hq0 : q0 = C_S * v0 + e_p * x0)
    (hq1 : q1 = C_S * v1 + e_p * x1)
    (h_restore : F_restore_bar = k_E * x_bar - e_p * v_bar)
    (h_vbar : v_bar = (v1 + v0) / 2)
    (h_charge : q1 - q0 = dt * i_bar)
    (h_ubar : u_bar = (u1 + u0) / 2)
    (h_xbar : x_bar = (x1 + x0) / 2)
    (h_kin : x1 - x0 = dt * u_bar)
    (h_newton : M * (u1 - u0) = dt * (F_ext - F_restore_bar - B_damp * u_bar)) :
    (((C_S * sq v1) / 2 + (M * sq u1) / 2 + (k_E * sq x1) / 2) -
     ((C_S * sq v0) / 2 + (M * sq u0) / 2 + (k_E * sq x0) / 2)) +
      dt * (B_damp * sq u_bar) =
    dt * (v_bar * i_bar + F_ext * u_bar)
```

**Mathematical Statement:**
$$e_{\mathrm{direct}} = e_{\mathrm{converse}} = e_p \implies \Delta\!\left(\frac{C_S v^2}{2} + \frac{M u^2}{2} + \frac{k_E x^2}{2}\right) + \Delta t \, B_{\mathrm{damp}} \bar{u}^2 = \Delta t\bigl(\bar{v}\bar{i} + F_{\mathrm{ext}}\bar{u}\bigr)$$

**How It Is Proved:** Instantiates `emergent_piezoelectric_general_reciprocity_defect` with $e_{\mathrm{direct}} = e_{\mathrm{converse}} = e_p$ and annihilates $e_p - e_p = 0$ via `sub_self`.

**Physical & Engineering Implications:** Establishes exact **Butterworth–Van Dyke (BVD) equivalent-circuit conservation**: a reciprocal piezoelectric quartz, BAW, SAW, or PZT transducer behaves as a clamped static capacitor $C_S$ coupled via an ideal lossless $1 : e_p$ electromechanical transformer to a motional series $M$-$k_E$-$B_{\mathrm{damp}}$ ($L_m$-$C_m$-$R_m$) branch, storing zero extra cross-term energy beyond $\frac{1}{2}C_S v^2 + \frac{1}{2}M u^2 + \frac{1}{2}k_E x^2$.

### 22. `emergent_piezoelectric_curie_lippmann_reciprocity_iff` (Lines 17656–17691)

**Lean 4.15.0 Signature:**
```lean
theorem emergent_piezoelectric_curie_lippmann_reciprocity_iff
    {C_S k_E e_direct e_converse M B_damp dt q0 q1 v0 v1 v_bar i_bar
     x0 x1 u0 u1 x_bar u_bar F_restore_bar F_ext : F}
    (hq0 : q0 = C_S * v0 + e_direct * x0)
    (hq1 : q1 = C_S * v1 + e_direct * x1)
    (h_restore : F_restore_bar = k_E * x_bar - e_converse * v_bar)
    (h_vbar : v_bar = (v1 + v0) / 2)
    (h_charge : q1 - q0 = dt * i_bar)
    (h_ubar : u_bar = (u1 + u0) / 2)
    (h_xbar : x_bar = (x1 + x0) / 2)
    (h_kin : x1 - x0 = dt * u_bar)
    (h_newton : M * (u1 - u0) = dt * (F_ext - F_restore_bar - B_damp * u_bar))
    (h_dt_nz : dt ≠ 0) (h_v_nz : v_bar ≠ 0) (h_u_nz : u_bar ≠ 0) :
    ((((C_S * sq v1) / 2 + (M * sq u1) / 2 + (k_E * sq x1) / 2) -
      ((C_S * sq v0) / 2 + (M * sq u0) / 2 + (k_E * sq x0) / 2)) +
       dt * (B_damp * sq u_bar) =
     dt * (v_bar * i_bar + F_ext * u_bar)) ↔
    e_direct = e_converse
```

**Mathematical Statement:**
$$\Delta t \neq 0 \land \bar{v} \neq 0 \land \bar{u} \neq 0 \implies \left(\Delta\!\left(\frac{C_S v^2}{2} + \frac{M u^2}{2} + \frac{k_E x^2}{2}\right) + \Delta t \, B_{\mathrm{damp}} \bar{u}^2 = \Delta t\bigl(\bar{v}\bar{i} + F_{\mathrm{ext}}\bar{u}\bigr) \iff e_{\mathrm{direct}} = e_{\mathrm{converse}}\right)$$

**How It Is Proved:** Equates the general defect balance `emergent_piezoelectric_general_reciprocity_defect` to the First-Law conservation equation, cancels $\Delta t(\bar{v}\bar{i} + F_{\mathrm{ext}}\bar{u})$ via `add_left_cancel`, and cancels $\Delta t \neq 0$ (`m28_eq_of_mul_left_cancel`) and $\bar{v}\bar{u} \neq 0$ (`eq_of_mul_right_cancel (mul_ne_zero h_v_nz h_u_nz)`) to prove $e_{\mathrm{direct}} = e_{\mathrm{converse}}$.

**Physical & Engineering Implications:** **Constructive Proof of Curie–Lippmann Piezoelectric Reciprocity ($e_{\mathrm{direct}} = e_{\mathrm{converse}}$):** proves that Lippmann's 1881 converse piezoelectric coefficient *must* equal the Curies' 1880 direct polarization coefficient in C/m = N/V, or else driving a crystal across an active $(\bar{v} \neq 0,\, \bar{u} \neq 0)$ step would create energy out of nothing!

### 23. `emergent_piezoelectric_passive_decay` (Lines 17695–17729)

**Lean 4.15.0 Signature:**
```lean
theorem emergent_piezoelectric_passive_decay
    {C_S k_E e_p M B_damp dt q0 q1 v0 v1 v_bar i_bar
     x0 x1 u0 u1 x_bar u_bar F_restore_bar F_ext : F}
    (hq0 : q0 = C_S * v0 + e_p * x0)
    (hq1 : q1 = C_S * v1 + e_p * x1)
    (h_restore : F_restore_bar = k_E * x_bar - e_p * v_bar)
    (h_vbar : v_bar = (v1 + v0) / 2)
    (h_charge : q1 - q0 = dt * i_bar)
    (h_ubar : u_bar = (u1 + u0) / 2)
    (h_xbar : x_bar = (x1 + x0) / 2)
    (h_kin : x1 - x0 = dt * u_bar)
    (h_newton : M * (u1 - u0) = dt * (F_ext - F_restore_bar - B_damp * u_bar))
    (h_elec0 : i_bar = 0 ∨ v_bar = 0)
    (hF0 : F_ext = 0)
    (hdt : (0 : F) ≤ dt) (hB : (0 : F) ≤ B_damp) :
    ((C_S * sq v1) / 2 + (M * sq u1) / 2 + (k_E * sq x1) / 2) ≤
    ((C_S * sq v0) / 2 + (M * sq u0) / 2 + (k_E * sq x0) / 2)
```

**Mathematical Statement:**
$$(\bar{i} = 0 \lor \bar{v} = 0) \land F_{\mathrm{ext}} = 0 \land \Delta t, B_{\mathrm{damp}} \ge 0 \implies \frac{C_S v_1^2}{2} + \frac{M u_1^2}{2} + \frac{k_E x_1^2}{2} \le \frac{C_S v_0^2}{2} + \frac{M u_0^2}{2} + \frac{k_E x_0^2}{2}$$

**How It Is Proved:** Applies `emergent_piezoelectric_direct_converse_conservation`, case-splits on `i_bar = 0 ∨ v_bar = 0` to prove $\bar{v}\bar{i} = 0$, and uses $\Delta t B_{\mathrm{damp}} \bar{u}^2 \ge 0$ to deduce $E_1 \le E_0$.

**Physical & Engineering Implications:** Certifies passive ring-down stability of quartz/FBAR/MEMS piezoelectric oscillators under both open-circuit ($\bar{i} = 0$, parallel antiresonance $f_p$) and short-circuit ($\bar{v} = 0$, series resonance $f_s$) electrical terminations.

### 24. `emergent_piezoelectric_open_circuit_stiffening` (Lines 17737–17795)

**Lean 4.15.0 Signature:**
```lean
theorem emergent_piezoelectric_open_circuit_stiffening
    {C_S k_E e_p q0 q1 v0 v1 x0 x1 : F}
    (hCS : (0 : F) < C_S)
    (hq0 : q0 = C_S * v0 + e_p * x0)
    (hq1 : q1 = C_S * v1 + e_p * x1)
    (h_open : q1 = q0) :
    ((k_E * x1 - e_p * v1) - (k_E * x0 - e_p * v0) =
      (k_E + sq e_p / C_S) * (x1 - x0)) ∧
    (e_p ≠ 0 → k_E < k_E + sq e_p / C_S)
```

**Mathematical Statement:**
$$C_S > 0 \land q_0 = C_S v_0 + e_p x_0 \land q_1 = C_S v_1 + e_p x_1 \land q_1 = q_0 \implies (k_E x_1 - e_p v_1) - (k_E x_0 - e_p v_0) = \left(k_E + \frac{e_p^2}{C_S}\right)(x_1 - x_0) \;\land\; \left(e_p \neq 0 \implies k_E < k_E + \frac{e_p^2}{C_S}\right)$$

**How It Is Proved:** From open-circuit charge conservation $q_1 - q_0 = 0$, solves for the depolarization counter-voltage $C_S(v_1 - v_0) = -e_p(x_1 - x_0)$. Multiplies the restoring-force difference by $C_S > 0$ (`m28_eq_of_mul_left_cancel`), substitutes $C_S(v_1 - v_0)$, and proves strict stiffening $e_p^2 / C_S > 0$ via `sq_pos_of_ne_zero` and `div_pos`.

**Physical & Engineering Implications:** **Piezoelectric Open-Circuit Elastic Stiffening & BVD Series/Parallel Frequency Split:** leaving a piezoelectric crystal electrically open ($q_1 = q_0$) traps surface polarization charges whose depolarizing electric field opposes deformation, stiffening the crystal from short-circuit stiffness $k_E$ to open-circuit stiffness $k_D = k_E + e_p^2 / C_S > k_E$. In BVD crystal filter design, this exact ratio $k_D / k_E = 1 + C_m / C_S = (f_p / f_s)^2$ sets the electromechanical coupling factor $k_{\mathrm{eff}}^2$ and RF filter bandwidth!

### 25. `emergent_piezoelectric_free_capacitance_enhancement` (Lines 17802–17828)

**Lean 4.15.0 Signature:**
```lean
theorem emergent_piezoelectric_free_capacitance_enhancement
    {C_S k_E e_p q v x : F}
    (hkE : (0 : F) < k_E)
    (hq : q = C_S * v + e_p * x)
    (h_free : k_E * x - e_p * v = 0) :
    (q = (C_S + sq e_p / k_E) * v) ∧
    (e_p ≠ 0 → C_S < C_S + sq e_p / k_E)
```

**Mathematical Statement:**
$$k_E > 0 \land q = C_S v + e_p x \land k_E x - e_p v = 0 \implies q = \left(C_S + \frac{e_p^2}{k_E}\right)v \;\land\; \left(e_p \neq 0 \implies C_S < C_S + \frac{e_p^2}{k_E}\right)$$

**How It Is Proved:** Solves the zero-stress equilibrium $k_E x = e_p v$, multiplies $q = C_S v + e_p x$ by $k_E > 0$ (`m28_eq_of_mul_left_cancel hkE_ne`), substitutes $k_E x = e_p v$ to obtain $k_E q = (k_E C_S + e_p^2)v$, and proves $e_p^2 / k_E > 0$ when $e_p \neq 0$.

**Physical & Engineering Implications:** **Mechanically Free vs. Clamped Dielectric Permittivity ($C_T > C_S$) & Motional BVD Capacitance:** an unclamped piezoelectric crystal ($F_{\mathrm{restore}} = 0$) deforms freely under applied voltage $v$, storing extra electromechanical strain charge equal to the BVD motional capacitance $C_m = e_p^2 / k_E > 0$ in parallel with the clamped capacitance $C_S$ ($C_T = C_S + C_m$).

### 26. `emergent_parametric_varactor_pump_gain` (Lines 17842–17887)

**Lean 4.15.0 Signature:**
```lean
theorem emergent_parametric_varactor_pump_gain
    {C0 C1 v0 v1 q0 : F}
    (hC1_pos : (0 : F) < C1)
    (h_pump : C1 < C0)
    (hq_nz : q0 ≠ 0)
    (hq0 : C0 * v0 = q0)
    (hq1 : C1 * v1 = q0) :
    ((C1 * sq v1) / 2 - (C0 * sq v0) / 2 = - (((C1 - C0) * (v0 * v1)) / 2)) ∧
    ((C1 * sq v1) / 2 - (C0 * sq v0) / 2 = ((C0 - C1) * sq q0) / (2 * (C0 * C1))) ∧
    ((0 : F) < (C1 * sq v1) / 2 - (C0 * sq v0) / 2)
```

**Mathematical Statement:**
$$0 < C_1 < C_0 \land q_0 \neq 0 \land C_0 v_0 = q_0 \land C_1 v_1 = q_0 \implies \frac{C_1 v_1^2}{2} - \frac{C_0 v_0^2}{2} = -\frac{(C_1 - C_0)(v_0 v_1)}{2} = \frac{(C_0 - C_1) q_0^2}{2 C_0 C_1} > 0$$

**How It Is Proved:** Substitutes open-circuit trapped-charge invariance $C_1 v_1 - C_0 v_0 = q_0 - q_0 = 0$ into `emergent_moving_cap_coenergy_work_split` so electrical port work vanishes, proving $\Delta U_{\mathrm{elec}} = -\frac{1}{2}(C_1 - C_0)v_0 v_1$. Multiplies by $2 C_0 C_1 > 0$ (`eq_of_mul_right_cancel h2CC_ne`), substitutes $(C_0 v_0)(C_1 v_1) = q_0^2$, and proves strict positivity via `sub_pos_of_lt h_pump` and `sq_pos_of_ne_zero hq_nz`.

**Physical & Engineering Implications:** **Parametric Varactor / Moving-Plate Amplification Stroke:** pulling capacitor plates apart (or reverse-biasing a varactor diode / pumping a Josephson JPA) to reduce capacitance $C_0 \to C_1$ while holding signal charge $q_0 \neq 0$ boosts voltage $v_1 = (C_0 / C_1) v_0$ and converts external mechanical/RF pump work $-\frac{1}{2}(C_1 - C_0)v_0 v_1 > 0$ directly into amplified signal energy—with **zero** Johnson–Nyquist resistive noise!

### 27. `emergent_parametric_zero_crossing_free_reset` (Lines 17893–17901)

**Lean 4.15.0 Signature:**
```lean
theorem emergent_parametric_zero_crossing_free_reset (C1 C0 : F) :
    ((C0 * sq (0 : F)) / 2 - (C1 * sq (0 : F)) / 2 = 0) ∧
    (- (((C0 - C1) * ((0 : F) * (0 : F))) / 2) = 0)
```

**Mathematical Statement:**
$$\frac{C_0 \cdot 0^2}{2} - \frac{C_1 \cdot 0^2}{2} = 0 \;\land\; -\frac{(C_0 - C_1)(0 \cdot 0)}{2} = 0$$

**How It Is Proved:** Unfolds `sq`, proves $(0 : F) / 2 = 0$ via `div_eq_mul_inv` and `zero_mul`, and simplifies both stored-energy change and pump reset work to $0$ via `mul_zero`, `sub_self`, and `neg_zero`.

**Physical & Engineering Implications:** **Zero-Cost Parametric Reset Stroke:** snapping capacitance back up from $C_1 \to C_0$ a quarter-cycle later when the $LC$ tank signal passes through its zero-voltage crossing ($v = 0$, all tank energy temporarily stored in the inductor!) costs **zero** mechanical/pump work and extracts **zero** electrical energy.

### 28. `emergent_parametric_full_cycle_net_gain_pos` (Lines 17909–17925)

**Lean 4.15.0 Signature:**
```lean
theorem emergent_parametric_full_cycle_net_gain_pos
    {C_max C_min v0 v1 q0 : F}
    (hC_min : (0 : F) < C_min)
    (h_mod : C_min < C_max)
    (hq_nz : q0 ≠ 0)
    (hq0 : C_max * v0 = q0)
    (hq1 : C_min * v1 = q0) :
    let dU_stroke1
```

**Mathematical Statement:**
$$0 < C_{\min} < C_{\max} \land q_0 \neq 0 \land C_{\max} v_0 = q_0 \land C_{\min} v_1 = q_0 \implies \Delta U_{\mathrm{stroke1}} + \Delta U_{\mathrm{stroke2}} = \frac{(C_{\max} - C_{\min}) q_0^2}{2 C_{\max} C_{\min}} > 0$$

**How It Is Proved:** Combines Stroke 1 (`emergent_parametric_varactor_pump_gain` for $C_{\max} \to C_{\min}$ at $q_0 \neq 0$) with Stroke 2 (`emergent_parametric_zero_crossing_free_reset` for $C_{\min} \to C_{\max}$ at $v = 0$) and simplifies $\Delta U_{\mathrm{stroke1}} + 0 = \Delta U_{\mathrm{stroke1}} > 0$.

**Physical & Engineering Implications:** **Complete $2 f_0$ Degenerate Parametric Amplifier Cycle (Lord Rayleigh's Swing / Manley–Rowe Varactor Pump):** modulating capacitance at twice the tank resonant frequency ($2 f_0$)—pulling $C_{\max} \to C_{\min}$ at every voltage peak ($\pm q_0$) and resetting $C_{\min} \to C_{\max}$ at every zero crossing ($v = 0$)—returns the reactive element periodically to its initial capacitance while injecting strictly positive net RF/signal energy every half-cycle!