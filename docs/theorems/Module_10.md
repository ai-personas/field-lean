# Module 10: Nonlinear Multi-Node Discrete-Gradient & Shockley Simulator Conservation + Uniqueness

## Visual Proof & Implication Series (Module 10)

### 1. Labeled Educational Infographic — Nonlinear Convex Co-Energy, Bregman Gaps, Barkhausen Hysteresis & Telegrapher Wavecones (Modules 8–20)
![Module 10 Educational Infographic](../../graphics/infographic_10_bregman_hysteresis_wavecones_m08_m20.jpg)

### 2. Three-Panel Quantitative Step-by-Step Proof & Implication Storyboard
![Module 10 3-Panel Visual Proof Storyboard](../../graphics/proof_series_m10.png)

### 3. Physical Domain & Hardware Architecture Plate
![Module 10 Physical Architecture Plate](../../graphics/m07_10_discrete_gradient_bregman_secant.jpg)

> **Lean 4.15.0 Module Source**: [`lean/modules/Module_10_Nonlinear_Multi_Node_Discrete_Gradient_Shockley_.lean`](../../lean/modules/Module_10_Nonlinear_Multi_Node_Discrete_Gradient_Shockley_.lean) (207 lines, **4 machine-verified theorems**, `0 sorryAx`, `0 Classical.choice`)


![Semiconductor, Ferroelectric & Multiphysics](../../graphics/fig_03_semiconductor_ferroelectric_electrochem.jpg)

**Source File**: `axiomatic_circuits.lean` (Lines `2339–2544`, `section NonlinearNetworkSimulatorModule`)  
**Ambient Algebraic Setting**: `variable {F : Type u} [OrderedField F]` (Stock Lean 4.15.0, zero external Mathlib dependencies)

## Overview & Scope

Module 10 unifies the graph-topological implicit-midpoint engine of Module 7, the Nernst–Planck / Shockley drift-diffusion semiconductor diodes of Module 8, and the division-free discrete-gradient nonlinear capacitors of Module 9 into a **general multi-node, multi-branch nonlinear MNA circuit simulator** on any directed graph `CircuitGraph V E`. Without invoking any energy or thermodynamic axiom, Module 10 proves three foundational results for computational nonlinear circuit analysis:
1. **Exact Emergent Nonlinear Discrete Conservation (`nonlinear_simulator_emergent_conservation`)**: For *every* step size $\Delta t \in F$, the increment of nonlinear Legendre electrostatic energy plus linear magnetic energy, added to resistive Joule dissipation and Shockley diode dissipation, equals external source work with **zero time-discretization error**.
2. **Unconditional Lyapunov Stability (`nonlinear_simulator_unconditional_decay`)**: For any isolated network ($i_S = 0$) with $\Delta t \ge 0$, $G_e \ge 0$, and drift-diffusion diodes on every branch, total stored nonlinear energy decays monotonically ($U_{k+1} \le U_k$) for **every step size $\Delta t \ge 0$**—eliminating any Courant–Friedrichs–Lewy (CFL) or stiffness step-size ceiling.
3. **Global Newton–Raphson Uniqueness & Jacobian Nonsingularity (`nonlinear_newton_step_unique` & `nonlinear_newton_jacobian_pos`)**: At every nonlinear time step, strict monotonicity of the branch transport laws guarantees a **globally unique solution root** and a **strictly positive tangent Jacobian slope** $J(v) = (C_0 + 3 \alpha v^2) + \Delta t (G + g_D) > 0$.

## Intuitive Visual Walkthrough

How do you assemble an entire multi-node SPICE transient solver containing nonlinear ferroelectric capacitors, inductors, resistors, and Shockley p-n diode rectifiers so that it *never* leaks artificial energy and *never* hits a singular Jacobian?
- The secret is **alignment of the nodal step potential $\bar{\phi} : \text{Fin } V \to F$ with the discrete gradient**: on every capacitive edge $e$, the edge potential difference $(\delta_G \bar{\phi})_e = \bar{\phi}(\text{src}(e)) - \bar{\phi}(\text{dst}(e))$ equals the charge-weighted path-average voltage $\bar{v}_e(v_{C,0}(e), v_{C,1}(e))$ (such as `vBarCubic`), while the resistor and Shockley diode currents are evaluated at that exact same nodal potential difference $(\delta_G \bar{\phi})_e$!
- When nodal current continuity $\operatorname{div}_G(\bar{i}) = 0$ is paired with $\bar{\phi}$ via the Discrete Green–Gauss Theorem, Tellegen orthogonality forces $\Delta t \sum_e (\delta_G \bar{\phi})_e \, \bar{i}_e = 0$.
- Substituting each branch's raw transport step instantly turns:
  - $(\delta_G \bar{\phi})_e \cdot (\Delta t \, \bar{i}_{C,e}) = \bar{v}_e(v_{C,0}, v_{C,1}) \big(q_{C,e}(v_{C,1}) - q_{C,e}(v_{C,0})\big) = U_{C,e}(v_{C,1}) - U_{C,e}(v_{C,0})$ via `NonlinearCapLaw.secant_eq`;
  - $(\delta_G \bar{\phi})_e \cdot (\Delta t \, \bar{i}_{L,e}) = \frac{1}{2} L_e i_{L,1}^2 - \frac{1}{2} L_e i_{L,0}^2$ via `midpoint_quadratic_diff`;
  - $(\delta_G \bar{\phi})_e \cdot (\Delta t \, \bar{i}_{R,e}) = \Delta t \, G_e (\delta_G \bar{\phi})_e^2 \ge 0$; and
  - $(\delta_G \bar{\phi})_e \cdot (\Delta t \, \bar{i}_{D,e}) = \Delta t \, (\delta_G \bar{\phi})_e \, i_{D,e}((\delta_G \bar{\phi})_e) \ge 0$ via `diode_nonneg_power`!
- Meanwhile, solving for the unknown step voltage via Newton–Raphson differentiates $q_{\text{cubic}}(v_1) + \Delta t \big(G \bar{v} + i_D(\bar{v})\big)$, yielding a strictly positive slope $(C_0 + 3 \alpha v^2) + \Delta t (G + g_D) > 0$ everywhere—guaranteeing global root uniqueness and non-vanishing Newton updates.

```mermaid
flowchart TD
    A["Multi-Branch Nonlinear Step on CircuitGraph V E (NonlinearCapLaw q_C + Inductors L + Conductances G_cond + Shockley Diodes i_D)"] --> B["Discrete-Gradient Potential Alignment (v_bar(vC_0, vC_1) = coboundary G phi_bar on every edge e)"]
    C["Nodal Kirchhoff Continuity (divergence G i_bar w = 0 at all vertices w)"] --> D["Discrete Green-Gauss Orthogonality (dt * dot (coboundary G phi_bar) i_bar = 0)"]
    B --> E["Exact Secant & Midpoint Telescoping (dU_C = dt * dv_bar * iC_bar and dU_L = dt * dv_bar * iL_bar)"]
    D --> F["Exact Emergent Network Conservation ((U_nonlin_1 - U_nonlin_0) + stepJoule + stepDiodeDiss = stepSourceWork)"]
    E --> F
    G["Module 8 Sign-Paired Diode Positivity (0 <= v * i_D(v)) + Resistor Positivity (0 <= G * v^2)"] --> H["Unconditional Lyapunov Energy Decay (iS_bar = 0 implies U_nonlin_1 - U_nonlin_0 <= 0 for EVERY dt >= 0)"]
    F --> H
    I["Strict Monotonicity of qCubic + Shockley"] --> J["Global Step Root Uniqueness & Jacobian Positivity (va = vb and J_slope = (C0 + 3*alpha*v^2) + dt*(G + g_D) > 0)"]
```

## Foundational Rigor: What Is NOT Assumed vs. Root Axioms Used

- **What Is NOT Assumed**: Zero postulated network First/Second Laws, zero Newton–Raphson convergence assumptions, zero KVL or Tellegen postulates, and zero small-step $\Delta t$ stability restrictions.
- **Root Axioms & Mechanisms Used**: Multi-node local continuity (`divergence G i_bar = 0`), discrete-gradient `NonlinearCapLaw`, midpoint linear inductance, Ohmic conductance, and `IsDriftDiffusionDiode` monotonicity—proving exact discrete step conservation, unconditional passive decay, and strict global uniqueness of single-node nonlinear implicit updates.

## Structures & Foundational Definitions

### 1. `NonlinearSimulatorStep` (Lines `2352–2382`)

```lean
structure NonlinearSimulatorStep {V E : Nat} (G : CircuitGraph V E) where
  dt      : F
  q_C     : Fin E → (F → F)
  U_C     : Fin E → (F → F)
  v_bar   : Fin E → (F → F → F)
  L       : Fin E → F
  G_cond  : Fin E → F
  i_D     : Fin E → (F → F)
  vC_0    : Fin E → F
  vC_1    : Fin E → F
  iL_0    : Fin E → F
  iL_1    : Fin E → F
  phi_bar : Fin V → F
  iC_bar  : Fin E → F
  iR_bar  : Fin E → F
  iD_bar  : Fin E → F
  iL_bar  : Fin E → F
  vL_bar  : Fin E → F
  iS_bar  : Fin E → F
  i_bar   : Fin E → F
  -- Raw discretized branch & incidence equations (ZERO energy hypothesis!):
  h_cap_law     : ∀ e : Fin E, NonlinearCapLaw (q_C e) (U_C e) (v_bar e)
  h_iL_bar      : ∀ e : Fin E, iL_bar e = (iL_1 e + iL_0 e) / 2
  h_vbar_pot    : ∀ e : Fin E, v_bar e (vC_0 e) (vC_1 e) = coboundary G phi_bar e
  h_channel_sum : ∀ e : Fin E, i_bar e = (((iC_bar e + iR_bar e) + iD_bar e) + iL_bar e) - iS_bar e
  h_continuity  : ∀ w : Fin V, divergence G i_bar w = 0
  h_cap_step    : ∀ e : Fin E, q_C e (vC_1 e) - q_C e (vC_0 e) = dt * iC_bar e
  h_ind_step    : ∀ e : Fin E, L e * (iL_1 e - iL_0 e) = dt * vL_bar e
  h_ind_pot     : ∀ e : Fin E, vL_bar e = coboundary G phi_bar e ∨ iL_bar e = 0
  h_ohm_bar     : ∀ e : Fin E, iR_bar e = G_cond e * coboundary G phi_bar e
  h_diode_bar   : ∀ e : Fin E, iD_bar e = i_D e (coboundary G phi_bar e)
```

Encodes a full multi-node discrete-gradient nonlinear step on `CircuitGraph V E`. Every edge $e \in \text{Fin } E$ supports five parallel channels: a general nonlinear capacitor obeying `NonlinearCapLaw (q_C e) (U_C e) (v_bar e)` (instantiable with `qCubic`/`vBarCubic` or linear capacitors), a linear resistor `G_cond e`, a nonlinear p-n diode `i_D e`, a linear inductor `L e`, and an external current source `iS_bar e`.

### 2. `nonlinearStored`, `nonlinearStepJoule`, `nonlinearStepDiodeDiss`, and `nonlinearStepSourceWork` (Lines `2384–2397`)

```lean
def nonlinearStored {E : Nat} (U_C : Fin E → (F → F)) (L vC iL : Fin E → F) : F :=
  finSum E (fun e => U_C e (vC e)) + finSum E (fun e => (L e * sq (iL e)) / 2)

def nonlinearStepJoule {V E : Nat} {G : CircuitGraph V E}
    (S : NonlinearSimulatorStep (F := F) G) : F :=
  S.dt * finSum E (fun e => S.G_cond e * sq (coboundary G S.phi_bar e))

def nonlinearStepDiodeDiss {V E : Nat} {G : CircuitGraph V E}
    (S : NonlinearSimulatorStep (F := F) G) : F :=
  S.dt * finSum E (fun e => coboundary G S.phi_bar e * S.i_D e (coboundary G S.phi_bar e))

def nonlinearStepSourceWork {V E : Nat} {G : CircuitGraph V E}
    (S : NonlinearSimulatorStep (F := F) G) : F :=
  S.dt * finSum E (fun e => coboundary G S.phi_bar e * S.iS_bar e)
```

Defines the emergent network Lyapunov storage functional $U_{\text{nonlin}}(v_C, i_L) = \sum_e U_{C,e}(v_{C,e}) + \sum_e \frac{1}{2} L_e i_{L,e}^2$ alongside the per-step resistive Joule dissipation, Shockley p-n junction heat dissipation, and external current-source work.

## Complete Theorem Reference (100% Coverage)

Module 10 contains **4 theorems** (`nonlinear_simulator_emergent_conservation`, `nonlinear_simulator_unconditional_decay`, `nonlinear_newton_step_unique`, and `nonlinear_newton_jacobian_pos`). Every theorem is documented below.

### Theorem 1: `nonlinear_simulator_emergent_conservation` (Lines `2403–2475`)

```lean
theorem nonlinear_simulator_emergent_conservation {V E : Nat} {G : CircuitGraph V E}
    (S : NonlinearSimulatorStep (F := F) G) :
    ((nonlinearStored S.U_C S.L S.vC_1 S.iL_1 - nonlinearStored S.U_C S.L S.vC_0 S.iL_0) +
      nonlinearStepJoule S) + nonlinearStepDiodeDiss S = nonlinearStepSourceWork S
```

#### Mathematical Statement

For any graph $G = (V, E)$, any ordered field $F$, and any discrete-gradient nonlinear step $S$ of arbitrary step size $\Delta t \in F$:
$$\Big(U_{\text{nonlin}}(v_{C,1}, i_{L,1}) - U_{\text{nonlin}}(v_{C,0}, i_{L,0})\Big) + \Delta t \sum_{e=0}^{E-1} G_e (\delta_G \bar{\phi}_e)^2 + \Delta t \sum_{e=0}^{E-1} (\delta_G \bar{\phi}_e) \, i_{D,e}(\delta_G \bar{\phi}_e) = \Delta t \sum_{e=0}^{E-1} (\delta_G \bar{\phi}_e) \, \bar{i}_{S,e}$$

#### How It Is Proved

1. **Graph Orthogonality (`h_orth`)**: Rewrites $\Delta t \langle \delta_G \bar{\phi}, \bar{i} \rangle = \Delta t \langle \bar{\phi}, \operatorname{div}_G \bar{i} \rangle = 0$ via `discrete_green_gauss`, `dot_zero_right` + `S.h_continuity`, and `mul_zero`.
2. **Nonlinear Capacitive Legendre Increment (`h_cap_diff`)**: Combines $\sum_e U_{C,e}(v_{C,1}(e)) - \sum_e U_{C,e}(v_{C,0}(e))$ into a single sum via `← finSum_sub`, then rewrites each summand backwards along `(S.h_cap_law e).secant_eq`:
   $$U_{C,e}(v_{C,1}(e)) - U_{C,e}(v_{C,0}(e)) = \bar{v}_e(v_{C,0}(e), v_{C,1}(e)) \big(q_{C,e}(v_{C,1}(e)) - q_{C,e}(v_{C,0}(e))\big)$$
   Substituting `S.h_vbar_pot e` ($\bar{v}_e = \delta_G \bar{\phi}_e$) and `S.h_cap_step e` ($\Delta q_{C,e} = \Delta t \, \bar{i}_{C,e}$) converts every edge term identically to $\Delta t \, (\delta_G \bar{\phi}_e \cdot \bar{i}_{C,e})$.
3. **Inductive Midpoint Increment (`h_ind_diff`)**: Applies `midpoint_quadratic_diff`, `S.h_ind_step`, `← S.h_iL_bar`, and cases on `S.h_ind_pot e` to obtain $\sum_e \Delta t \, (\delta_G \bar{\phi}_e \cdot \bar{i}_{L,e})$.
4. **Five-Channel Branch Summation (`h_branch`, `h_zero_expand`)**: Expands `S.i_bar e` via `S.h_channel_sum`, `S.h_ohm_bar`, and `S.h_diode_bar`, sums across `Fin E`, equates the total branch balance to `h_orth = 0`, and reassociates `(IC + IL) + PJ + PD = ((IC + PJ) + PD) + IL = nonlinearStepSourceWork S`.

#### Physical & Engineering Implications

Proves that replacing standard trapezoidal voltage averaging with the charge-conserving discrete gradient $\bar{v}_e(v_{C,0}, v_{C,1})$ upgrades MNA transient simulation to **exact discrete thermodynamic consistency across arbitrarily nonlinear capacitive + semiconductor networks** (e.g., varactor-tuned RF VCOs, ferroelectric charge pumps, and full-wave Shockley diode bridge rectifiers). Even at very coarse time steps $\Delta t$, zero artificial energy is ever created or destroyed by numerical discretization.

### Theorem 2: `nonlinear_simulator_unconditional_decay` (Lines `2481–2508`)

```lean
theorem nonlinear_simulator_unconditional_decay {V E : Nat} {G : CircuitGraph V E}
    (S : NonlinearSimulatorStep (F := F) G)
    (hdt : (0 : F) ≤ S.dt)
    (hG : ∀ e : Fin E, (0 : F) ≤ S.G_cond e)
    (hD : ∀ e : Fin E, IsDriftDiffusionDiode (S.i_D e))
    (h_no_src : ∀ e : Fin E, S.iS_bar e = 0) :
    nonlinearStored S.U_C S.L S.vC_1 S.iL_1 - nonlinearStored S.U_C S.L S.vC_0 S.iL_0 ≤ 0
```

#### Mathematical Statement

For any isolated nonlinear network ($\bar{i}_{S,e} = 0$ for all $e$) with non-negative time step $\Delta t \ge 0$, passive conductances $G_e \ge 0$, and drift-diffusion diodes `IsDriftDiffusionDiode (i_D e)` on every branch:
$$U_{\text{nonlin}}(v_{C,1}, i_{L,1}) - U_{\text{nonlin}}(v_{C,0}, i_{L,0}) \le 0 \quad \Longleftrightarrow \quad U_{\text{nonlin}}(v_{C,1}, i_{L,1}) \le U_{\text{nonlin}}(v_{C,0}, i_{L,0})$$

#### How It Is Proved

1. **Zero Source Work (`h_src0`)**: Uses `h_no_src e`, `mul_zero`, and `finSum_zero E` to prove `nonlinearStepSourceWork S = 0`.
2. **Negated Increment Identity (`h_cons`, `h_neg`)**: Chains `nonlinear_simulator_emergent_conservation S` with `h_src0` to get $\Delta U_{\text{nonlin}} + (\Delta Q_{\text{Joule}} + \Delta Q_{\text{diode}}) = 0$, so `eq_neg_of_add_eq_zero` yields $-\Delta U_{\text{nonlin}} = \Delta Q_{\text{Joule}} + \Delta Q_{\text{diode}}$.
3. **Non-Negativity of Both Dissipation Channels (`hJ_nn`, `hD_nn`)**:
   - `hJ_nn`: Applies `mul_nonneg hdt` and `finSum_nonneg` over `mul_nonneg (hG e) (sq_nonneg _)`, proving $\Delta Q_{\text{Joule}} \ge 0$.
   - `hD_nn`: Applies `mul_nonneg hdt` and `finSum_nonneg` over Module 8's `diode_nonneg_power (hD e) _`, proving $\Delta Q_{\text{diode}} \ge 0$.
4. **Conclusion**: Adds `hJ_nn` and `hD_nn` via `add_nonneg` to get $0 \le -\Delta U_{\text{nonlin}}$, then applies `nonpos_of_neg_nonneg` to conclude $\Delta U_{\text{nonlin}} \le 0$.

#### Physical & Engineering Implications

Establishes **unconditional nonlinear A-stability / L-stability in the Legendre Lyapunov norm**: no matter how steep the Shockley exponential $I_s \exp(v / \eta V_T)$ becomes under strong forward bias or how stiff the Kerr cubic charge curve $C_0 v + \alpha v^3$ becomes at high voltage, an isolated discrete-gradient network **cannot numerically blow up at any time step $\Delta t > 0$**.

### Theorem 3: `nonlinear_newton_step_unique` (Lines `2513–2528`)

```lean
theorem nonlinear_newton_step_unique {F_step : F → F}
    (h_strict : ∀ x y : F, x < y → F_step x < F_step y)
    {va vb : F} (ha : F_step va = 0) (hb : F_step vb = 0) :
    va = vb
```

#### Mathematical Statement

Let $F_{\text{step}} : F \to F$ be any strictly increasing nonlinear step residual ($x < y \implies F_{\text{step}}(x) < F_{\text{step}}(y)$). If $F_{\text{step}}(v_a) = 0$ and $F_{\text{step}}(v_b) = 0$, then $v_a = v_b$.

#### How It Is Proved

Splits on `OrderedField.lt_trichotomy va vb`:
- If $v_a < v_b$, `h_strict va vb hlt` gives $F_{\text{step}}(v_a) < F_{\text{step}}(v_b)$, which rewrites under `ha, hb` to $0 < 0$, contradicting `OrderedField.lt_irrefl 0`.
- If $v_a = v_b$, returns `heq` immediately.
- If $v_b < v_a$, `h_strict vb va hgt` analogously rewrites to $0 < 0$, contradicting `OrderedField.lt_irrefl 0`.

#### Physical & Engineering Implications

Guarantees **absence of bifurcations, hysteresis folds, or ghost solutions** in the implicit nonlinear MNA step residual $F_{\text{step}}(v_1) = q_C(v_1) - q_C(v_0) + \Delta t \big(G \, \bar{v}(v_0, v_1) + i_D(\bar{v}(v_0, v_1)) - \bar{i}_S\big) = 0$. Regardless of the initial guess supplied to a damped Newton–Raphson solver (SPICE `GMIN` / voltage-limiting iteration), if Newton converges to a zero residual, that solution is guaranteed to be the unique physical state update.

### Theorem 4: `nonlinear_newton_jacobian_pos` (Lines `2530–2542`)

```lean
theorem nonlinear_newton_jacobian_pos {C0 alpha G g_D dt : F} (v : F)
    (hC0 : (0 : F) < C0) (ha : (0 : F) ≤ alpha)
    (hG : (0 : F) ≤ G) (hgD : (0 : F) ≤ g_D) (hdt : (0 : F) < dt) :
    let J_slope := (C0 + (3 * alpha) * sq v) + dt * (G + g_D)
    (0 : F) < J_slope ∧ J_slope ≠ 0
```

#### Mathematical Statement

For any bias voltage $v \in F$, linear capacitance floor $C_0 > 0$, Kerr coefficient $\alpha \ge 0$, linear conductance $G \ge 0$, incremental Shockley diode conductance $g_D = \frac{di_D}{dv} \ge 0$, and time step $\Delta t > 0$:
$$J_{\text{slope}}(v) := (C_0 + 3 \alpha v^2) + \Delta t (G + g_D) > 0 \quad \text{and} \quad J_{\text{slope}}(v) \neq 0$$

#### How It Is Proved

1. **Differential Capacitance Positivity (`h_cap_pos`)**: Combines `three_pos` (from Module 8), `ha` ($\alpha \ge 0$), and `sq_nonneg v` ($v^2 \ge 0$) via `mul_nonneg` to get $0 \le (3 \alpha) v^2$, then adds `hC0` ($0 < C_0$) via `add_pos_of_pos_of_nonneg` to establish $0 < C_0 + 3 \alpha v^2$.
2. **Dissipative Conductance Term (`h_diss_nn`)**: Multiplies `le_of_lt hdt` ($\Delta t \ge 0$) by `add_nonneg hG hgD` ($G + g_D \ge 0$) via `mul_nonneg` to obtain $0 \le \Delta t (G + g_D)$.
3. **Conclusion**: Combines `h_cap_pos` and `h_diss_nn` via `add_pos_of_pos_of_nonneg` to prove $0 < J_{\text{slope}}$, and pairs it with `ne_of_gt hJ` ($J_{\text{slope}} \neq 0$).

#### Physical & Engineering Implications

Proves that every Newton–Raphson iteration $\Delta v^{(m)} = -F_{\text{step}}(v^{(m)}) / J_{\text{slope}}(v^{(m)})$ has a **strictly positive, uniformly lower-bounded denominator $J_{\text{slope}}(v) \ge C_0 > 0$** across all biases $v \in (-\infty, +\infty)$—even in deep reverse diode bias where $g_D \to 0^+$ and even in zero-conductance open-circuit nodes ($G = 0$). In SPICE implementations, capacitive charge inertia $C_0 > 0$ regularizes the transient Jacobian automatically without requiring artificial `GMIN` shunt conductances to avoid singular pivots.