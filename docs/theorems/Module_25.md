# Module 25: Electromechanical Lorentz–Faraday Gyrators & Maxwell-Stress Variable-Gap MEMS Actuators (Zero Lagrangian Postulates)

## Visual Proof & Implication Series (Module 25)

### 1. Labeled Educational Infographic — Quantum DC-SQUID Interference & Calculus-Free MEMS g0/3 Pull-In Instability (Modules 24–25)
![Module 25 Educational Infographic](../../graphics/infographic_04_squid_and_mems_pullin_m24_m25.jpg)

### 2. Three-Panel Quantitative Step-by-Step Proof & Implication Storyboard
![Module 25 3-Panel Visual Proof Storyboard](../../graphics/proof_series_m25.png)

### 3. Physical Domain & Hardware Architecture Plate
![Module 25 Physical Architecture Plate](../../graphics/m25_31_mems_one_third_gap_pullin.jpg)

> **Lean 4.15.0 Module Source**: [`lean/modules/Module_25_Electromechanical_Lorentz_Faraday_Gyrators_Maxwe.lean`](../../lean/modules/Module_25_Electromechanical_Lorentz_Faraday_Gyrators_Maxwe.lean) (852 lines, **21 machine-verified theorems**, `0 sorryAx`, `0 Classical.choice`)


**Source File:** [`lean/axiomatic_circuits.lean`](../../lean/axiomatic_circuits.lean) (Lines `9420–10271`)  
**Interactive Multiphysics Track Cross-Reference:** [`lean/axiomatic_circuits_multiphysics_simulator_track.lean`](../../lean/axiomatic_circuits_multiphysics_simulator_track.lean) (Module 25 at Lines `9399–10250`; Companion Module 27 *Piezoelectric & Electrostrictive Continuum Acoustic Resonators & Emergent BVD Modal Laws* at Lines `11773–12730`)  
**Declaration Inventory:** `29` total declarations — `21` theorems (`0` private theorems) and `8` definitions (`0` axioms, `0` `sorry`).

![MEMS Pull-In, Voice Coil & Piezo Transducers](../../graphics/fig_05_mems_voicecoil_piezo_cutaway.jpg)

## 1. Intuitive Visual Walkthrough

### 1.1 Three Paradigms of Electromechanical Transduction without Lagrangians

Textbook analytical mechanics postulates an electromechanical Lagrangian $\mathcal{L} = T - V + W_{\text{co}}$ and differentiates it to obtain coupled circuit-mechanical equations. Module 25 reverses that logical hierarchy: starting **solely** from experimental Faraday induction, Gauss's law, Maxwell surface stress, and Newton–Hooke–Navier plate/coil mechanics over an arbitrary `OrderedField F` (with zero calculus or `Real` axioms), exact energy conservation, passive Lyapunov stability, and the celebrated $x_{\text{PI}} = g_0/3$ MEMS pull-in instability **emerge** as pure ring theorems.

1. **Lorentz–Faraday Voice-Coil Skew Cancellation (`lorentz_transducer_step_conservation`)**: When a conductor of effective flux-linkage factor $K_{BL} = B\ell$ moves at midpoint velocity $\bar{u} = (u_0 + u_1)/2$ while carrying midpoint current $\bar{i} = (i_0 + i_1)/2$, Faraday's law induces a motional back-EMF $-K_{BL}\bar{u}$ opposing current ($L_e(i_1 - i_0) = \Delta t(\bar{v} - R_e\bar{i} - K_{BL}\bar{u})$), extracting electrical power $+\Delta t\,K_{BL}\bar{u}\bar{i}$ from the circuit. Simultaneously, the magnetic field exerts a Lorentz force $+K_{BL}\bar{i}$ on the moving mass ($m_{\text{mech}}(u_1 - u_0) = \Delta t(K_{BL}\bar{i} - k_{\text{sp}}(\bar{x}-x_{\text{eq}}) - b_{\text{visc}}\bar{u} + F_{\text{ext}})$), injecting mechanical power $+\Delta t\,K_{BL}\bar{i}\bar{u}$. In an arbitrary commutative ring, $(K_{BL}\bar{u})\bar{i} = (K_{BL}\bar{i})\bar{u}$, so the off-diagonal skew-symmetric gyrator coupling $-P_{\text{gyr}} + P_{\text{gyr}} = 0$ cancels identically for **every** step size $\Delta t$.
2. **Pole-Free `(q, x)` MEMS Discrete Gradient (`mems_electrostatic_bilinear_work_decomp`)**: In voltage-displacement `(V, x)` coordinates, a parallel-plate MEMS capacitor has stored co-energy $\frac{1}{2}\frac{\varepsilon A}{g_0 - x}V^2$, which blows up at contact $x \to g_0$ and suffers severe artificial energy drift under naive time discretization. Switching to natural charge-displacement `(q, x)` coordinates turns the Gauss field energy into a **pole-free cubic polynomial** $U_{\text{MEMS}}(q, x) = \frac{(g_0 - x)q^2}{2\varepsilon A}$. Applying the denominator-cleared 2D discrete Leibniz identity $(a_1 + a_0)(b_1 - b_0) + (a_1 - a_0)(b_1 + b_0) = 2(a_1 b_1 - a_0 b_0)$ with $a_k = g_0 - x_k$ and $b_k = q_k^2$ splits $\Delta U_{\text{MEMS}}$ with **zero truncation error** into electrical port work $+\Delta t\,\bar{v}_{\text{MEMS}}\bar{i}$ minus mechanical Maxwell work $\Delta t\,F_{\text{Maxwell}}\bar{u}$, where $\bar{v}_{\text{MEMS}} = \frac{(g_0 - \bar{x})\bar{q}}{\varepsilon A}$ and $F_{\text{Maxwell}} = \frac{q_0^2 + q_1^2}{4\varepsilon A} \ge 0$.
3. **Calculus-Free Cubic Factorization of the $x_{\text{PI}} = g_0/3$ Pull-In Threshold (`mems_pull_in_cubic_factor_identity`)**: At static equilibrium, Gauss's law $V = \frac{(g_0-x)q}{\varepsilon A}$ and force balance $\frac{q^2}{2\varepsilon A} = k_{\text{sp}} x$ yield $\varepsilon A\,V^2 = 2 k_{\text{sp}}(g_0 - x)^2 x$. Rather than differentiating $V^2(x)$, Module 25 shifts coordinates around the one-third gap point via $d = 3x - g_0$ and proves the exact polynomial ring identity:

$$4 g_0^3 - 27(g_0 - x)^2 x = (3x - g_0)^2 (4 g_0 - 3x)$$

Because $(3x - g_0)^2 \ge 0$ is a square and $4 g_0 - 3x = g_0 + 3(g_0 - x) > 0$ everywhere on the non-contact domain $x \le g_0$ ($g_0 > 0$), every static equilibrium necessarily obeys $27\,\varepsilon A\,V^2 \le 8\,k_{\text{sp}}\,g_0^3$, with equality **if and only if** $x = g_0/3$!

### 1.2 Architectural Flow Diagram

```mermaid

flowchart TD

    subgraph LOR["Lorentz-Faraday Voice-Coil Gyrator (Theorems 25.1 - 25.2)"]

        LF["Faraday Back-EMF Law (L_e di = dt(v_bar - R_e i_bar - K_BL u_bar))"]

        LN["Newton-Hooke Balance (m du = dt(K_BL i_bar - k_sp(x_bar - x_eq) - b u_bar + F_ext))"]

        LSK["Skew Gyrator Cancellation (-dt K_BL u_bar i_bar + dt K_BL i_bar u_bar = 0)"]

        LCON["Exact Step Conservation & Passive Decay (dE_Lorentz + Q_diss = W_ext)"]

        LF --> LSK

        LN --> LSK

        LSK --> LCON

    end

    subgraph MEMS["Pole-Free (q, x) Variable-Gap MEMS Actuator (Theorems 25.3 - 25.5)"]

        MU["Cubic Polynomial Energy (U_MEMS = (g_0 - x) q^2 / (2 epsA))"]

        MLB["2D Discrete Leibniz Rule ((a1+a0)(b1-b0) + (a1-a0)(b1+b0) = 2(a1 b1 - a0 b0))"]

        MWK["Exact Work Split (dU_MEMS = dt vBar i_bar - dt fMaxwell u_bar)"]

        MCON["Coupled MEMS Conservation (Internal +/- dt fMaxwell u_bar Cancels)"]

        MU --> MLB --> MWK --> MCON

    end

    subgraph PI["Calculus-Free Pull-In Bifurcation (Theorems 25.6a - 25.6c)"]

        EQV["Static Equilibrium Curve (epsA V^2 = 2 k_sp (g_0 - x)^2 x)"]

        SHF["1/3-Gap Coordinate Shift (d = 3x - g_0, 4 g_0 - 3x = g_0 + 3(g_0 - x) > 0)"]

        FAC["Exact Ring Factorization (4 g_0^3 - 27(g_0 - x)^2 x = (3x - g_0)^2 (4 g_0 - 3x) >= 0)"]

        PIB["Pull-In Threshold Bound (27 epsA V^2 <= 8 k_sp g_0^3, Equality iff x = g_0 / 3)"]

        EQV --> FAC

        SHF --> FAC

        FAC --> PIB

    end

    subgraph XREF["Interactive Multiphysics Track Module 27 (Lines 11773 - 12730)"]

        PZ["Curie-Lippmann Piezo & BVD Isomorphism (L_m = m/Kp^2, C_m = Kp^2/k_m, w_s^2 < w_p^2)"]

        ES["Quadratic Electrostriction & DC-Bias Emergent Piezo (Kp_eff = -beta_es Q_DC / C_0)"]

    end

    MCON -.->|"Complementary Acoustic Dual"| PZ

    MWK -.->|"Same 2D Bilinear Leibniz Algebra"| ES

```

### 1.3 Cross-Reference: Interactive Multiphysics Track Module 27 (Piezo BVD & Electrostriction)

While Stock Module 25 formalizes magnetic moving-coil gyrators and electrostatic Maxwell-stress MEMS actuators (and Stock Module 31 later revisits voltage-form co-energy and Curie–Lippmann reciprocity), the companion interactive multiphysics track ([`lean/axiomatic_circuits_multiphysics_simulator_track.lean`](../../lean/axiomatic_circuits_multiphysics_simulator_track.lean), **Interactive Module 27, Lines `11773–12730`**) extends the exact same zero-Lagrangian discrete-gradient machinery to **crystalline piezoelectric and centrosymmetric electrostrictive continuum acoustic resonators**:

- **Curie–Lippmann Piezoelectric Conservation & Open-Circuit Stiffening (`piezo_resonator_step_conservation`, L11801–L11895; `piezo_clamped_open_circuit_stiffening`, L11954–L11996)**: Coupling the direct Curie polarization current $C_0(v_1 - v_0) + K_p(x_1 - x_0) = \Delta t\,\bar{i}$ with Lippmann's converse stress $m_{\text{ac}}(u_1 - u_0) = \Delta t(K_p\bar{v} - k_m\bar{x} - b_{\text{ac}}\bar{u} + F_{\text{ext}})$ cancels the cross-domain piezoelectric work $\pm \Delta t\,K_p\bar{v}\bar{u}$ identically, while open-circuit clamping ($C_0 v + K_p x = 0$) algebraically stiffens the crystal spring constant to $k_{\text{oc}} = k_m + K_p^2 / C_0$.
- **Emergent Butterworth–Van Dyke (BVD) Equivalent Circuit & Modal Splitting (`piezo_bvd_dynamical_branch_equivalence`, L12043–L12139; `piezo_bvd_modal_equivalence`, L12172–L12277)**: Under the motional projection $i_m = K_p u$, $q_m = K_p x$, the acoustic crystal maps bijectively onto an electrical series-$L_m C_m R_m$ motional arm ($L_m = m_{\text{ac}}/K_p^2$, $C_m = K_p^2/k_m$, $R_m = b_{\text{ac}}/K_p^2$) shunted by $C_0$, proving $\omega_s^2 = k_m/m_{\text{ac}} < (k_m + K_p^2/C_0)/m_{\text{ac}} = \omega_p^2$ (`piezo_antiresonance_exceeds_resonance`, L12145–L12161) and exact electromechanical coupling bounds $0 < k_{\text{eff}}^2 = \frac{\omega_p^2 - \omega_s^2}{\omega_p^2} = \frac{C_m}{C_0 + C_m} < 1$.
- **Electrostrictive 2D Bilinear Gradient & DC-Bias Symmetry Breaking (`electrostrictive_2d_bilinear_work_decomp`, L12329–L12428; `electrostrictive_dc_bias_emergent_piezo`, L12651–L12727)**: Reuses Module 25's `em_bilinear_double_diff` for $U_{\text{ES}}(q, x) = \frac{(1 + \beta_{\text{es}} x)q^2}{2 C_0}$ and proves that biasing a centrosymmetric electrostrictor around $q = Q_{\text{DC}} + \delta q$ induces an effective linear piezoelectric constant $K_{p,\text{eff}} = -\beta_{\text{es}} Q_{\text{DC}} / C_0$ (the operating principle of DC-biased PMN-PT ultrasound arrays and silicon photonics modulators).

## 2. Definitions & Constants Catalog (`8` Definitions)

### Definition `lorentzStoredEnergy` (Lines `9505–9506`)

```lean
def lorentzStoredEnergy (L_e m_mech k_sp x_eq i u x : F) : F :=
  (L_e * sq i) / (1 + 1) + (m_mech * sq u) / (1 + 1) + (k_sp * sq (x - x_eq)) / (1 + 1)
```

**Mathematical Definition:**
$$E_{\text{Lorentz}}(i, u, x) = \frac{L_e i^2}{2} + \frac{m_{\text{mech}} u^2}{2} + \frac{k_{\text{sp}}(x - x_{\text{eq}})^2}{2}$$

**Physical Role:** Total stored electro-mechanical energy of a moving-coil Lorentz–Faraday voice-coil transducer (magnetic coil + moving mass + shifted Hooke suspension).

### Definition `uMems` (Lines `9657–9658`)

```lean
def uMems (epsA g0 q x : F) : F :=
  ((g0 - x) * sq q) / ((1 + 1) * epsA)
```

**Mathematical Definition:**
$$U_{\text{MEMS}}(q, x) = \frac{(g_0 - x)\,q^2}{2\,\varepsilon A}$$

**Physical Role:** Pole-free parallel-plate electrostatic gap energy in charge-displacement `(q, x)` coordinates derived by integrating uniform Gauss field $E = q/(\varepsilon A)$ over gap volume $A(g_0 - x)$.

### Definition `vBarMems` (Lines `9662–9663`)

```lean
def vBarMems (epsA g0 q0 q1 x0 x1 : F) : F :=
  ((g0 - (x0 + x1) / (1 + 1)) * ((q0 + q1) / (1 + 1))) / epsA
```

**Mathematical Definition:**
$$\bar{v}_{\text{MEMS}}(q_0, q_1, x_0, x_1) = \frac{(g_0 - \bar{x})\,\bar{q}}{\varepsilon A}$$

**Physical Role:** Exact discrete midpoint Gauss branch voltage across the variable-gap MEMS capacitor.

### Definition `fMaxwellMems` (Lines `9668–9669`)

```lean
def fMaxwellMems (epsA q0 q1 : F) : F :=
  (sq q0 + sq q1) / (((1 + 1) + (1 + 1)) * epsA)
```

**Mathematical Definition:**
$$F_{\text{Maxwell}}(q_0, q_1) = \frac{q_0^2 + q_1^2}{4\,\varepsilon A}$$

**Physical Role:** Exact discrete Maxwell-stress attractive plate force evaluated via the quadratic charge average $\frac{1}{2}(q_0^2 + q_1^2)/(2\varepsilon A)$.

### Definition `memsThreeF` (Lines `9673–9673`)

```lean
def memsThreeF : F := ((1 : F) + 1) + 1
```

**Mathematical Definition:**
$$3_F = (1 + 1) + 1$$

**Physical Role:** Explicit numeral constant $3 \in F$ constructed purely from the multiplicative identity $1 \in F$.

### Definition `memsFourF` (Lines `9674–9674`)

```lean
def memsFourF : F := ((1 : F) + 1) + (1 + 1)
```

**Mathematical Definition:**
$$4_F = (1 + 1) + (1 + 1)$$

**Physical Role:** Explicit numeral constant $4 \in F$ constructed in pure `OrderedField F` arithmetic.

### Definition `memsEightF` (Lines `9675–9675`)

```lean
def memsEightF : F := (memsFourF : F) + memsFourF
```

**Mathematical Definition:**
$$8_F = 4_F + 4_F$$

**Physical Role:** Explicit numeral constant $8 \in F$ appearing in the pull-in voltage numerator $8 k_{\text{sp}} g_0^3$.

### Definition `memsTwentySevenF` (Lines `9676–9676`)

```lean
def memsTwentySevenF : F := (memsThreeF : F) * (memsThreeF * memsThreeF)
```

**Mathematical Definition:**
$$27_F = 3_F \cdot (3_F \cdot 3_F)$$

**Physical Role:** Explicit numeral constant $27 = 3^3 \in F$ appearing in the pull-in cubic discriminant $27 \varepsilon A V^2$.

## 3. Complete Theorem Reference (`21` Theorems — 100% Coverage)

### 3.1 `em_mul_two` (Lines `9427–9428`)

```lean
theorem em_mul_two (a : F) : a * (1 + 1) = a + a
```

**Mathematical Statement:**
$$a \cdot (1 + 1) = a + a$$

**How It Is Proved:** Applies left-distributivity of multiplication over addition (`mul_add`) to expand `a * (1 + 1)` into `a * 1 + a * 1`, then rewrites each summand via `mul_one`.

**Physical & Engineering Implications:** Provides a numeral-free representation of right-doubling over any abstract `OrderedField F`, allowing midpoint denominators `(1 + 1)` and `4 ε A = ((1 + 1) + (1 + 1)) * epsA` to be cleared purely via ring axioms without relying on `Nat` cast automation.

### 3.2 `em_two_mul` (Lines `9431–9432`)

```lean
theorem em_two_mul (a : F) : (1 + 1) * a = a + a
```

**Mathematical Statement:**
$$(1 + 1) \cdot a = a + a$$

**How It Is Proved:** Applies right-distributivity (`add_mul`) to expand `(1 + 1) * a` into `1 * a + 1 * a`, followed by `one_mul`.

**Physical & Engineering Implications:** Establishes left-doubling `(1 + 1) * a = a + a` in `OrderedField F`, used throughout the cubic pull-in polynomial expansions (`memsThreeF`, `memsFourF`, `memsEightF`) to convert scalar multiples into additive binary trees.

### 3.3 `em_add_sub_add_left` (Lines `9435–9437`)

```lean
theorem em_add_sub_add_left (a b c : F) : (a + b) - (a + c) = b - c
```

**Mathematical Statement:**
$$(a + b) - (a + c) = b - c$$

**How It Is Proved:** Invokes `add_right_cancel` with witness `c := a + c`, reducing the equality to `((a + b) - (a + c)) + (a + c) = (b - c) + (a + c)`, and closes by `sub_add_cancel`, `add_comm`, and `add_assoc`.

**Physical & Engineering Implications:** Cancels common leading offsets in two-state energy and displacement differences—essential when taking increments of shifted mechanical or electrostatic coordinates across a time step.

### 3.4 `em_add_sub_add_right` (Lines `9440–9442`)

```lean
theorem em_add_sub_add_right (a b c : F) : (a + c) - (b + c) = a - b
```

**Mathematical Statement:**
$$(a + c) - (b + c) = a - b$$

**How It Is Proved:** Commutes `a + c` to `c + a` and `b + c` to `c + b` via `add_comm`, then delegates directly to `em_add_sub_add_left c a b`.

**Physical & Engineering Implications:** Cancels common trailing reference terms (such as equilibrium offsets) when forming discrete state differences across `[t_0, t_1]`.

### 3.5 `em_sub_sub_sub_cancel_left` (Lines `9445–9447`)

```lean
theorem em_sub_sub_sub_cancel_left (a b c : F) : (a - b) - (a - c) = c - b
```

**Mathematical Statement:**
$$(a - b) - (a - c) = c - b$$

**How It Is Proved:** Applies `add_right_cancel (c := a - c)` and rewrites the left side with `sub_add_cancel` and the right side with `add_comm` followed by `sub_add_sub_cancel a c b`.

**Physical & Engineering Implications:** Connects the gap-opening increment to plate-displacement kinematics: for instantaneous gap $a_k = g_0 - x_k$, this lemma proves $a_0 - a_1 = (g_0 - x_0) - (g_0 - x_1) = x_1 - x_0 = \Delta t\,\bar{u}$, explaining the minus sign on attractive Maxwell work $-\Delta t\,F_{\text{Maxwell}}\,\bar{u}$.

### 3.6 `em_diff_sq` (Lines `9450–9456`)

```lean
theorem em_diff_sq (a b : F) : (a - b) * (a + b) = sq a - sq b
```

**Mathematical Statement:**
$$(a - b)(a + b) = a^2 - b^2$$

**How It Is Proved:** Unfolds `sq` and expands `(a - b) * (a + b)` via `mul_add` and `sub_mul` into `(a * a - b * a) + (a * b - b * b)`, commutes `b * a` to `a * b`, and cancels the middle cross-terms using `sub_add_sub_cancel`.

**Physical & Engineering Implications:** Algebraic engine of conservative midpoint/secant integration: converts quadratic charge and velocity increments $q_1^2 - q_0^2 = (q_1 - q_0)(q_1 + q_0)$ into exact products of step differences $\Delta q = \Delta t\,\bar{i}$ and step averages $2\bar{q}$.

### 3.7 `em_bilinear_double_diff` (Lines `9460–9470`)

```lean
theorem em_bilinear_double_diff (a0 a1 b0 b1 : F) :
    (a1 + a0) * (b1 - b0) + (a1 - a0) * (b1 + b0) =
      (a1 * b1 - a0 * b0) + (a1 * b1 - a0 * b0)
```

**Mathematical Statement:**
$$(a_1 + a_0)(b_1 - b_0) + (a_1 - a_0)(b_1 + b_0) = (a_1 b_1 - a_0 b_0) + (a_1 b_1 - a_0 b_0)$$

**How It Is Proved:** Expands `p1 : (a1 + a0) * (b1 - b0)` via `add_mul` and `mul_sub` into `(a1*b1 - a1*b0) + (a0*b1 - a0*b0)` and `p2 : (a1 - a0) * (b1 + b0)` via `mul_add` and `sub_mul` into `(a1*b0 - a0*b0) + (a1*b1 - a0*b1)`. Adding `p1 + p2` via `add_add_add_comm` pairs opposite mixed products `± a1*b0` and `± a0*b1`, which annihilate via `sub_add_sub_cancel`.

**Physical & Engineering Implications:** The denominator-cleared 2D discrete Leibniz product rule! Whenever a multiphysics stored energy is a product $U \propto a(x)\,b(q)$ of two state functions (such as MEMS gap $a = g_0 - x$ and squared charge $b = q^2$), this identity splits $\Delta(ab)$ into an exact bilinear work sum with **zero** $\mathcal{O}(\Delta t^2)$ or $\mathcal{O}(\Delta t^3)$ numerical energy drift.

### 3.8 `em_midpoint_quadratic_diff` (Lines `9474–9479`)

```lean
theorem em_midpoint_quadratic_diff (M z0 z1 : F) :
    (M * sq z1) / (1 + 1) - (M * sq z0) / (1 + 1) =
      (M * (z1 - z0)) * ((z0 + z1) / (1 + 1))
```

**Mathematical Statement:**
$$\frac{M z_1^2}{2} - \frac{M z_0^2}{2} = M (z_1 - z_0)\,\frac{z_0 + z_1}{2}$$

**How It Is Proved:** Re-expresses `(1 + 1)` as `2`, commutes `z0 + z1` to `z1 + z0` via `add_comm`, and invokes the foundational lemma `midpoint_quadratic_diff M z1 z0`.

**Physical & Engineering Implications:** Guarantees exact midpoint discrete-gradient conservation for every 1D quadratic storage element in an electromechanical transducer: coil inductance $\frac{1}{2} L_e i^2$, moving mass $\frac{1}{2} m_{\text{mech}} u^2$, and unshifted Hooke suspension $\frac{1}{2} k_{\text{sp}} x^2$.

### 3.9 `em_shifted_spring_quadratic_diff` (Lines `9484–9498`)

```lean
theorem em_shifted_spring_quadratic_diff (k_sp x0 x1 x_eq : F) :
    (k_sp * sq (x1 - x_eq)) / (1 + 1) - (k_sp * sq (x0 - x_eq)) / (1 + 1) =
      (k_sp * (x1 - x0)) * (((x0 + x1) / (1 + 1)) - x_eq)
```

**Mathematical Statement:**
$$\frac{k_{\text{sp}}(x_1 - x_{\text{eq}})^2}{2} - \frac{k_{\text{sp}}(x_0 - x_{\text{eq}})^2}{2} = k_{\text{sp}}(x_1 - x_0)\left(\frac{x_0 + x_1}{2} - x_{\text{eq}}\right)$$

**How It Is Proved:** Applies `em_midpoint_quadratic_diff` to the shifted displacements `z0 := x0 - x_eq` and `z1 := x1 - x_eq`, proves `(x1 - x_eq) - (x0 - x_eq) = x1 - x0` by `sub_add_sub_cancel`, and proves `((x0 - x_eq) + (x1 - x_eq)) / 2 = (x0 + x1) / 2 - x_eq` by clearing the nonzero factor `1 + 1` with `eq_of_mul_right_cancel two_ne_zero`.

**Physical & Engineering Implications:** Ensures pre-tensioned or gravity-sagging mechanical suspensions with arbitrary static offset $x_{\text{eq}} \ne 0$ conserve potential energy down to machine/exact arithmetic under implicit-midpoint time stepping.

### 3.10 `lorentz_transducer_step_conservation` (Lines `9517–9613`)

```lean
theorem lorentz_transducer_step_conservation
    (L_e R_e K_BL m_mech k_sp b_visc x_eq dt v_bar F_ext
     i0 i1 u0 u1 x0 x1 i_bar u_bar x_bar : F)
    (h_i_bar : i_bar = (i0 + i1) / (1 + 1))
    (h_u_bar : u_bar = (u0 + u1) / (1 + 1))
    (h_x_bar : x_bar = (x0 + x1) / (1 + 1))
    (h_faraday : L_e * (i1 - i0) = dt * (v_bar - R_e * i_bar - K_BL * u_bar))
    (h_kin : x1 - x0 = dt * u_bar)
    (h_newton : m_mech * (u1 - u0) =
      dt * (K_BL * i_bar - k_sp * (x_bar - x_eq) - b_visc * u_bar + F_ext)) :
    ((L_e * sq i1) / (1 + 1) + (m_mech * sq u1) / (1 + 1) + (k_sp * sq (x1 - x_eq)) / (1 + 1)) -
    ((L_e * sq i0) / (1 + 1) + (m_mech * sq u0) / (1 + 1) + (k_sp * sq (x0 - x_eq)) / (1 + 1)) +
      dt * (R_e * sq i_bar + b_visc * sq u_bar) =
    dt * (v_bar * i_bar + F_ext * u_bar)
```

**Mathematical Statement:**
$$\Delta\left(\frac{1}{2}L_e i^2 + \frac{1}{2}m_{\text{mech}} u^2 + \frac{1}{2}k_{\text{sp}}(x - x_{\text{eq}})^2\right) + \Delta t\left(R_e \bar{i}^2 + b_{\text{visc}} \bar{u}^2\right) = \Delta t\left(\bar{v}\bar{i} + F_{\text{ext}}\bar{u}\right)$$

**How It Is Proved:** Decomposes the step energy increment into `dEL` (coil magnetic), `dEm` (mass kinetic), and `dEk` (shifted Hooke spring). Using `em_midpoint_quadratic_diff` and Faraday's motional back-EMF law `h_faraday`, it derives the electrical balance `dEL + dt * (R_e * i_bar^2) = dt * (v_bar * i_bar - P_gyr)` where `P_gyr := (K_BL * i_bar) * u_bar` (using `mul_comm u_bar i_bar` to unify `(K_BL * u_bar) * i_bar = P_gyr`). Next, combining `em_shifted_spring_quadratic_diff`, `h_kin`, and `h_newton`, the internal spring power `± P_sp` cancels via `sub_add_cancel`, leaving `dEm + dEk + dt * (b_visc * u_bar^2) = dt * (P_gyr + F_ext * u_bar)`. Summing the electrical and mechanical balances cancels `-P_gyr + P_gyr = 0` via `neg_add_cancel`.

**Physical & Engineering Implications:** Proves **Theorem 25.1**: voice-coil loudspeakers, dynamic microphones, geophones, and permanent-magnet DC/BLDC motors require **zero postulated Lagrangians** for exact energy conservation. Because the Lorentz force $+K_{BL}\bar{i}$ and Faraday motional back-EMF $-K_{BL}\bar{u}$ form a skew-symmetric Tellegen gyrator, implicit-midpoint MNA preserves total electromechanical energy unconditionally for all $\Delta t$.

### 3.11 `lorentz_transducer_passive_decay` (Lines `9619–9650`)

```lean
theorem lorentz_transducer_passive_decay
    (L_e R_e K_BL m_mech k_sp b_visc x_eq dt v_bar F_ext
     i0 i1 u0 u1 x0 x1 i_bar u_bar x_bar : F)
    (h_i_bar : i_bar = (i0 + i1) / (1 + 1))
    (h_u_bar : u_bar = (u0 + u1) / (1 + 1))
    (h_x_bar : x_bar = (x0 + x1) / (1 + 1))
    (h_faraday : L_e * (i1 - i0) = dt * (v_bar - R_e * i_bar - K_BL * u_bar))
    (h_kin : x1 - x0 = dt * u_bar)
    (h_newton : m_mech * (u1 - u0) =
      dt * (K_BL * i_bar - k_sp * (x_bar - x_eq) - b_visc * u_bar + F_ext))
    (hv0 : v_bar = 0)
    (hF0 : F_ext = 0)
    (hdt : (0 : F) ≤ dt)
    (hRe : (0 : F) ≤ R_e)
    (hb : (0 : F) ≤ b_visc) :
    ((L_e * sq i1) / (1 + 1) + (m_mech * sq u1) / (1 + 1) + (k_sp * sq (x1 - x_eq)) / (1 + 1)) ≤
    ((L_e * sq i0) / (1 + 1) + (m_mech * sq u0) / (1 + 1) + (k_sp * sq (x0 - x_eq)) / (1 + 1))
```

**Mathematical Statement:**
$$\bar{v} = 0 \;\land\; F_{\text{ext}} = 0 \;\land\; \Delta t \ge 0 \;\land\; R_e \ge 0 \;\land\; b_{\text{visc}} \ge 0 \implies E_{\text{Lorentz}}(t_1) \le E_{\text{Lorentz}}(t_0)$$

**How It Is Proved:** Instantiates `lorentz_transducer_step_conservation`, substitutes `hv0 : v_bar = 0` and `hF0 : F_ext = 0` so the external port work vanishes (`(E1 - E0) + Q_diss = 0`), proves `0 ≤ Q_diss` from `sq_nonneg`, `mul_nonneg`, and `add_nonneg`, and concludes `E1 ≤ E0` via `OrderedField` order arithmetic.

**Physical & Engineering Implications:** Proves **Theorem 25.2**: a shorted or unforced moving-coil transducer is unconditionally Lyapunov-stable under implicit-midpoint simulation—electromagnetic eddy/coil damping $R_e\bar{i}^2$ and mechanical viscous damping $b_{\text{visc}}\bar{u}^2$ monotonically drain stored energy without numerical ringing blow-up.

### 3.12 `mems_maxwell_force_nonneg_and_pos` (Lines `9682–9691`)

```lean
theorem mems_maxwell_force_nonneg_and_pos {epsA : F} (q0 q1 : F) (hepsA : (0 : F) < epsA) :
    (0 : F) ≤ fMaxwellMems epsA q0 q1 ∧
    (q1 ≠ 0 → (0 : F) < fMaxwellMems epsA q0 q1)
```

**Mathematical Statement:**
$$\varepsilon A > 0 \implies F_{\text{Maxwell}}(q_0, q_1) = \frac{q_0^2 + q_1^2}{4\varepsilon A} \ge 0 \;\land\; \left(q_1 \ne 0 \implies F_{\text{Maxwell}}(q_0, q_1) > 0\right)$$

**How It Is Proved:** Unfolds `fMaxwellMems`, establishes `0 < 4 * epsA` via `OrderedField.mul_pos four_pos hepsA`, and splits into two conjuncts: non-negativity via `cetm_div_nonneg (add_nonneg (sq_nonneg q0) (sq_nonneg q1))`, and strict positivity when `q1 ≠ 0` using `sq_pos_of_ne_zero hq1` and `add_pos_of_nonneg_of_pos`.

**Physical & Engineering Implications:** Proves **Theorem 25.3**: electrostatic Maxwell stress is **unidirectionally attractive** regardless of whether the plate carries $+q$ or $-q$ (polarity invariance $q^2 \ge 0$). Reversing voltage polarity cannot push parallel MEMS plates apart—a fundamental physical asymmetry vs. linear Lorentz or piezoelectric actuators.

### 3.13 `mems_electrostatic_bilinear_work_decomp` (Lines `9699–9787`)

```lean
theorem mems_electrostatic_bilinear_work_decomp
    {epsA : F} (g0 dt q0 q1 x0 x1 i_bar u_bar : F)
    (hepsA : (0 : F) < epsA)
    (h_charge : q1 - q0 = dt * i_bar)
    (h_kin : x1 - x0 = dt * u_bar) :
    uMems epsA g0 q1 x1 - uMems epsA g0 q0 x0 =
      dt * (vBarMems epsA g0 q0 q1 x0 x1 * i_bar) - dt * (fMaxwellMems epsA q0 q1 * u_bar)
```

**Mathematical Statement:**
$$U_{\text{MEMS}}(q_1, x_1) - U_{\text{MEMS}}(q_0, x_0) = \Delta t\,\bar{v}_{\text{MEMS}}\,\bar{i} - \Delta t\,F_{\text{Maxwell}}\,\bar{u}$$

**How It Is Proved:** Introduces gap openings `a0 := g0 - x0`, `a1 := g0 - x1`, squared charges `b0 := q0^2`, `b1 := q1^2`, and common denominator `D := 4 * epsA ≠ 0`, then clears denominators across the entire goal with `apply eq_of_mul_right_cancel hD_ne`. On the left, `(U1 - U0) * D` simplifies to `2 * (a1*b1 - a0*b0)`. On the right, `(dt * vBar * i_bar) * D` reduces via `h_charge` and `em_diff_sq` to `(a1 + a0)*(b1 - b0)`, while `(dt * fMax * u_bar) * D` reduces via `h_kin` and `em_sub_sub_sub_cancel_left` (`x1 - x0 = a0 - a1`) to `(a0 - a1)*(b1 + b0) = -(a1 - a0)*(b1 + b0)`. Applying `em_bilinear_double_diff a0 a1 b0 b1` equates both sides identically.

**Physical & Engineering Implications:** Proves **Theorem 25.4**: formulating variable-gap MEMS electrostatics in `(q, x)` coordinates makes $U_{\text{MEMS}}(q,x) = \frac{(g_0-x)q^2}{2\varepsilon A}$ a **pole-free cubic polynomial** (eliminating the $1/(g_0 - x)$ contact singularity of voltage-form $C(x) = \varepsilon A/(g_0-x)$) and gives an exact two-state discrete gradient for arbitrarily large displacement steps.

### 3.14 `mems_actuator_step_conservation` (Lines `9796–9873`)

```lean
theorem mems_actuator_step_conservation
    {epsA : F}
    (g0 m_mech k_sp b_visc dt F_ext q0 q1 x0 x1 u0 u1 i_bar u_bar x_bar : F)
    (hepsA : (0 : F) < epsA)
    (h_u_bar : u_bar = (u0 + u1) / (1 + 1))
    (h_x_bar : x_bar = (x0 + x1) / (1 + 1))
    (h_charge : q1 - q0 = dt * i_bar)
    (h_kin : x1 - x0 = dt * u_bar)
    (h_newton : m_mech * (u1 - u0) =
      dt * (fMaxwellMems epsA q0 q1 - k_sp * x_bar - b_visc * u_bar + F_ext)) :
    (uMems epsA g0 q1 x1 + (m_mech * sq u1) / (1 + 1) + (k_sp * sq x1) / (1 + 1)) -
    (uMems epsA g0 q0 x0 + (m_mech * sq u0) / (1 + 1) + (k_sp * sq x0) / (1 + 1)) +
      dt * (b_visc * sq u_bar) =
    dt * (vBarMems epsA g0 q0 q1 x0 x1 * i_bar + F_ext * u_bar)
```

**Mathematical Statement:**
$$\Delta\left(U_{\text{MEMS}}(q, x) + \frac{1}{2}m_{\text{mech}}u^2 + \frac{1}{2}k_{\text{sp}}x^2\right) + \Delta t\,b_{\text{visc}}\bar{u}^2 = \Delta t\left(\bar{v}_{\text{MEMS}}\bar{i} + F_{\text{ext}}\bar{u}\right)$$

**How It Is Proved:** Applies `mems_electrostatic_bilinear_work_decomp` for the electrostatic increment `dUe = dt * (vBar * i_bar) - dt * (fMax * u_bar)` and `em_midpoint_quadratic_diff` for both kinetic energy `dEm` and Hooke spring energy `dEk = dt * ((k_sp * x_bar) * u_bar)`. Substituting Newton's plate law `h_newton` into `dEm` cancels internal Hooke spring power `± P_sp`, yielding `(dEm + dEk) + dt * (b_visc * u_bar^2) = dt * (fMax * u_bar + F_ext * u_bar)`. Adding `dUe` cancels the internal Maxwell electrostatic work `-dt*(fMax*u_bar) + dt*(fMax*u_bar) = 0` via `sub_add_cancel`.

**Physical & Engineering Implications:** Proves **Theorem 25.5**: establishes exact discrete energy conservation for nonlinear electrostatic MEMS relays, RF varactors, optical micromirrors, and capacitive microphones—guaranteeing that coupled electro-mechanical MNA time-stepping never invents artificial energy near pull-in or contact.

### 3.15 `mems_actuator_passive_decay` (Lines `9876–9906`)

```lean
theorem mems_actuator_passive_decay
    {epsA : F}
    (g0 m_mech k_sp b_visc dt F_ext q0 q1 x0 x1 u0 u1 i_bar u_bar x_bar : F)
    (hepsA : (0 : F) < epsA)
    (h_u_bar : u_bar = (u0 + u1) / (1 + 1))
    (h_x_bar : x_bar = (x0 + x1) / (1 + 1))
    (h_charge : q1 - q0 = dt * i_bar)
    (h_kin : x1 - x0 = dt * u_bar)
    (h_newton : m_mech * (u1 - u0) =
      dt * (fMaxwellMems epsA q0 q1 - k_sp * x_bar - b_visc * u_bar + F_ext))
    (hi0 : i_bar = 0)
    (hF0 : F_ext = 0)
    (hdt : (0 : F) ≤ dt)
    (hb : (0 : F) ≤ b_visc) :
    (uMems epsA g0 q1 x1 + (m_mech * sq u1) / (1 + 1) + (k_sp * sq x1) / (1 + 1)) ≤
    (uMems epsA g0 q0 x0 + (m_mech * sq u0) / (1 + 1) + (k_sp * sq x0) / (1 + 1))
```

**Mathematical Statement:**
$$\bar{i} = 0 \;\land\; F_{\text{ext}} = 0 \;\land\; \Delta t \ge 0 \;\land\; b_{\text{visc}} \ge 0 \implies E_{\text{MEMS}}(t_1) \le E_{\text{MEMS}}(t_0)$$

**How It Is Proved:** Specializes `mems_actuator_step_conservation` to open-circuit electrical terminals (`hi0 : i_bar = 0`) and zero external mechanical force (`hF0 : F_ext = 0`), reducing the right-hand side to `0`, and uses `0 ≤ dt * (b_visc * sq u_bar)` to deduce `E1 ≤ E0`.

**Physical & Engineering Implications:** Certifies unconditional open-circuit passive Lyapunov stability of the variable-gap MEMS integrator: with constant trapped plate charge ($q_1 = q_0$), squeeze-film air damping $b_{\text{visc}}\bar{u}^2$ monotonically dissipates mechanical oscillations without spurious instability.

### 3.16 `mems_cubic_shifted_expand` (Lines `9910–10010`)

```lean
theorem mems_cubic_shifted_expand (g0 d : F) :
    sq ((g0 + g0) - d) * (g0 + d) + sq d * (((g0 + g0) + g0) - d) =
      memsFourF * (g0 * sq g0)
```

**Mathematical Statement:**
$$(2 g_0 - d)^2 (g_0 + d) + d^2 (3 g_0 - d) = 4 g_0^3$$

**How It Is Proved:** Expands `(2*g0 - d)*(g0 + d) = 2*g0^2 + g0*d - d^2` (`h_pair1`), multiplies on the left by `(2*g0 - d)` to expand `(2*g0 - d)^2*(g0 + d)` into `4*g0^3 + 2*d*g0^2 - 2*g0*d^2 - 2*d*g0^2 - g0*d^2 + d^3`, cancels the linear-in-`d` terms `± 2*d*g0^2` via a 5-variable ring cancellation helper `h_cancel_5`, collects the remaining remainder as `- d^2 * (3*g0 - d)`, and finishes with `sub_add_cancel`.

**Physical & Engineering Implications:** Core Taylor-free algebraic normal form centered at the $1/3$-gap coordinate shift $d = 3x - g_0$. Isolating the double root $d^2$ cleanly in pure ring arithmetic is what makes a completely calculus-free proof of the MEMS pull-in bifurcation possible over any `OrderedField F`.

### 3.17 `mems_pull_in_cubic_factor_identity` (Lines `10016–10062`)

```lean
theorem mems_pull_in_cubic_factor_identity (g0 x : F) :
    memsFourF * (g0 * sq g0) - memsTwentySevenF * (sq (g0 - x) * x) =
      sq (memsThreeF * x - g0) * (memsFourF * g0 - memsThreeF * x)
```

**Mathematical Statement:**
$$4 g_0^3 - 27 (g_0 - x)^2 x = (3x - g_0)^2 (4 g_0 - 3x)$$

**How It Is Proved:** Sets `u := 3 * x` and `d := u - g0` (so `g0 + d = 3*x`), proves `3*(g0 - x) = 2*g0 - d` (`h_3gx`) and `4*g0 - 3*x = 3*g0 - d` (`h_4g3x`) via `add_right_cancel`, and rewrites `27 * (g0 - x)^2 * x = (3*(g0 - x))^2 * (3*x) = (2*g0 - d)^2 * (g0 + d)` (`h_27_term`). Substituting `← mems_cubic_shifted_expand g0 d` collapses the difference immediately to `d^2 * (4*g0 - 3*x)`.

**Physical & Engineering Implications:** Proves **Theorem 25.6a**: exhibits the exact cubic discriminant factorization of parallel-plate electrostatic pull-in without taking a single derivative! The double root $(3x - g_0)^2$ reveals why $x_{\text{PI}} = g_0/3$ is a saddle-node fold bifurcation where stable ($x < g_0/3$) and unstable ($g_0/3 < x < g_0$) static equilibria coalesce and annihilate.

### 3.18 `mems_static_equilibrium_voltage_law` (Lines `10067–10103`)

```lean
theorem mems_static_equilibrium_voltage_law
    {epsA g0 k_sp x q V : F}
    (hepsA : (0 : F) < epsA)
    (hV : V = ((g0 - x) * q) / epsA)
    (h_eq : sq q / ((1 + 1) * epsA) = k_sp * x) :
    epsA * sq V = ((1 + 1) * k_sp) * (sq (g0 - x) * x)
```

**Mathematical Statement:**
$$V = \frac{(g_0 - x) q}{\varepsilon A} \;\land\; \frac{q^2}{2\varepsilon A} = k_{\text{sp}} x \implies \varepsilon A \, V^2 = 2 k_{\text{sp}} (g_0 - x)^2 x$$

**How It Is Proved:** Clears `epsA ≠ 0` from `hV` to obtain `epsA * V = (g0 - x) * q`, squares both sides, substitutes `q^2 = (2 * epsA) * (k_sp * x)` from static force balance `h_eq`, and cancels one factor of `epsA` via `eq_of_mul_right_cancel heps_ne`.

**Physical & Engineering Implications:** Eliminates plate charge $q$ between Gauss's voltage law and Hooke–Maxwell force equilibrium to yield the exact static voltage-displacement curve $V^2(x) = \frac{2 k_{\text{sp}}}{\varepsilon A}(g_0 - x)^2 x$.

### 3.19 `mems_four_g0_sub_three_x_pos` (Lines `10107–10123`)

```lean
theorem mems_four_g0_sub_three_x_pos {g0 x : F} (hx_le : x ≤ g0) (hg0 : (0 : F) < g0) :
    (0 : F) < memsFourF * g0 - memsThreeF * x
```

**Mathematical Statement:**
$$x \le g_0 \;\land\; g_0 > 0 \implies 4 g_0 - 3 x > 0$$

**How It Is Proved:** Decomposes `4*g0 - 3*x` algebraically into `g0 + 3*(g0 - x)`, where `g0 > 0` by hypothesis and `3*(g0 - x) ≥ 0` because `0 ≤ g0 - x` (`hx_le`) and `0 < 3`; concludes by `add_pos_of_pos_of_nonneg`.

**Physical & Engineering Implications:** Certifies that the complementary linear factor $(4 g_0 - 3x)$ in the cubic pull-in factorization never vanishes or changes sign anywhere in the physical gap $x \le g_0$ (its root $x = \frac{4}{3}g_0$ lies strictly beyond plate contact).

### 3.20 `mems_static_pull_in_voltage_bound` (Lines `10132–10179`)

```lean
theorem mems_static_pull_in_voltage_bound
    {epsA g0 k_sp x q V : F}
    (hx_le : x ≤ g0)
    (hg0 : (0 : F) < g0)
    (hepsA : (0 : F) < epsA)
    (hk_sp : (0 : F) ≤ k_sp)
    (hV : V = ((g0 - x) * q) / epsA)
    (h_eq : sq q / ((1 + 1) * epsA) = k_sp * x) :
    memsTwentySevenF * (epsA * sq V) ≤ memsEightF * (k_sp * (g0 * sq g0))
```

**Mathematical Statement:**
$$x \le g_0 \;\land\; g_0 > 0 \;\land\; \varepsilon A > 0 \;\land\; k_{\text{sp}} \ge 0 \;\land\; V = \frac{(g_0 - x)q}{\varepsilon A} \;\land\; \frac{q^2}{2\varepsilon A} = k_{\text{sp}} x \implies 27\,\varepsilon A\,V^2 \le 8\,k_{\text{sp}}\,g_0^3$$

**How It Is Proved:** Combines `mems_static_equilibrium_voltage_law` with `8 = 2 * 4` and `mems_pull_in_cubic_factor_identity` to rewrite the pull-in slack `8 * k_sp * g0^3 - 27 * epsA * V^2` identically as `(2 * k_sp) * ((3*x - g0)^2 * (4*g0 - 3*x))`. Since `2 * k_sp ≥ 0`, `(3*x - g0)^2 ≥ 0` (`sq_nonneg`), and `4*g0 - 3*x > 0` (`mems_four_g0_sub_three_x_pos`), the slack is non-negative.

**Physical & Engineering Implications:** Proves **Theorem 25.6b** (Nathanson 1967 Pull-In Voltage Ceiling, zero calculus): no static electromechanical equilibrium exists anywhere in $x \le g_0$ once $V^2 > V_{\text{PI}}^2 = \frac{8 k_{\text{sp}} g_0^3}{27 \varepsilon A}$, forcing dynamic snap-down onto the contact stopper.

### 3.21 `mems_static_pull_in_equality_iff` (Lines `10185–10268`)

```lean
theorem mems_static_pull_in_equality_iff
    {epsA g0 k_sp x q V : F}
    (hx_le : x ≤ g0)
    (hg0 : (0 : F) < g0)
    (hepsA : (0 : F) < epsA)
    (hk_sp : (0 : F) < k_sp)
    (hV : V = ((g0 - x) * q) / epsA)
    (h_eq : sq q / ((1 + 1) * epsA) = k_sp * x) :
    memsTwentySevenF * (epsA * sq V) = memsEightF * (k_sp * (g0 * sq g0)) ↔
      x = g0 / memsThreeF
```

**Mathematical Statement:**
$$27\,\varepsilon A\,V^2 = 8\,k_{\text{sp}}\,g_0^3 \iff x = \frac{g_0}{3}$$

**How It Is Proved:** Uses the exact slack factorization `8*k_sp*g0^3 - 27*epsA*V^2 = (2*k_sp) * ((3*x - g0)^2 * (4*g0 - 3*x))`. For `(→)`, since `2*k_sp > 0` (`hk_sp : 0 < k_sp`) and `4*g0 - 3*x > 0`, cancelling both nonzero factors leaves `(3*x - g0)^2 = 0`; trichotomy (`OrderedField.lt_trichotomy`) with `sq_pos_of_ne_zero` forces `3*x - g0 = 0`, i.e., `x = g0 / 3`. For `(←)`, substituting `3*x - g0 = 0` zeroes out the squared factor.

**Physical & Engineering Implications:** Proves **Theorem 25.6c**: uniquely pinpoints the exact pull-in travel limit $x_{\text{PI}} = g_0/3$ (one-third of the initial air gap), establishing a machine-checked design rule for MEMS capacitive switches, tunable RF filters, and electrostatic actuators.