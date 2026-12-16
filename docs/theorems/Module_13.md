# Module 13: Unified Dual-Nonlinear (`q_C(v_C)` + `Φ_L(i_L)` + Shockley `i_D(v_D)`) Network Conservation

## Visual Proof & Implication Series (Module 13)

### 1. Labeled Educational Infographic — Nonlinear Convex Co-Energy, Bregman Gaps, Barkhausen Hysteresis & Telegrapher Wavecones (Modules 8–20)
![Module 13 Educational Infographic](../../graphics/infographic_10_bregman_hysteresis_wavecones_m08_m20.jpg)

### 2. Three-Panel Quantitative Step-by-Step Proof & Implication Storyboard
![Module 13 3-Panel Visual Proof Storyboard](../../graphics/proof_series_m13.png)

### 3. Physical Domain & Hardware Architecture Plate
![Module 13 Physical Architecture Plate](../../graphics/m11_16_transformer_mmf_barkhausen_pinning.jpg)

> **Lean 4.15.0 Module Source**: [`lean/modules/Module_13_Unified_Dual_Nonlinear_q_C_v_C_L_i_L_Shockley_i_.lean`](../../lean/modules/Module_13_Unified_Dual_Nonlinear_q_C_v_C_L_i_L_Shockley_i_.lean) (179 lines, **2 machine-verified theorems**, `0 sorryAx`, `0 Classical.choice`)


![Semiconductor, Ferroelectric & Multiphysics](../../graphics/fig_03_semiconductor_ferroelectric_electrochem.jpg)

**Source File**: `axiomatic_circuits.lean` (Lines `3101–3278`, `section DualNonlinearNetworkModule`)  
**Ambient Algebraic Setting**: `variable {F : Type u} [OrderedField F]` (Stock Lean 4.15.0, zero external Mathlib dependencies)

## Overview & Scope

Module 13 is the **capstone synthesis of Modules 7 through 12**, uniting every nonlinear reactive and semiconductor dissipative mechanism developed so far onto a single arbitrary multi-node graph `CircuitGraph V E`:
- **Nonlinear dielectric / ferroelectric capacitors** $q_{C,e}(v_C)$ obeying `NonlinearCapLaw` (Module 9, e.g., Kerr/ferroelectric `qCubic` + singularity-free `vBarCubic`),
- **Nonlinear saturating ferromagnetic inductors** $\Phi_{L,e}(i_L)$ obeying `NonlinearIndLaw` (Module 11, e.g., Brillouin–Weiss `phiTanh` + `iBarTanh` or linear midpoint inductors),
- **Nonlinear Nernst–Planck / Shockley drift-diffusion p-n diodes** $i_{D,e}(v_D)$ obeying `IsDriftDiffusionDiode` (Module 8),
- **Linear Ohmic conductances** $G_{\text{cond},e} \ge 0$ and **external current excitations** $\bar{i}_{S,e}$, coupled by **Kirchhoff nodal current continuity** $\operatorname{div}_G(\bar{i}) = 0$.

With **zero assumed energy or thermodynamic postulates**, Module 13 proves that the sum of nonlinear electric Legendre co-energy $\sum_e U_{C,e}(v_{C,e})$ and nonlinear ferromagnetic Legendre co-energy $\sum_e U_{L,e}(i_{L,e})$, plus per-step Ohmic Joule heat and Shockley p-n junction heat, is **conserved identically at every discrete time step $\Delta t \in F$ with zero truncation error**, and decays monotonically ($U_{\text{dual}}(k+1) \le U_{\text{dual}}(k)$) unconditionally for every $\Delta t \ge 0$ whenever external sources vanish!

## Intuitive Visual Walkthrough

Consider a complete switched-mode power supply (buck, boost, flyback, or resonant LLC converter) simulated in SPICE:
- Its input and output decoupling banks are **ferroelectric MLCC ceramic capacitors** whose charge curves $q_C(v_C)$ bend nonlinearly with DC bias;
- Its power choke is a **ferrite/powdered-iron core inductor** whose flux linkage $\Phi_L(i_L)$ saturates under peak ripple or startup inrush current; and
- Its freewheeling / rectification switches include **Shockley p-n or Schottky diodes** $i_D(v_D)$ alongside resistive copper/ESR losses $G_{\text{cond}}$.

In conventional SPICE engines (BDF-1 / Trapezoidal rule with voltage-based $C(v)\Delta v$ and current-based $L(i)\Delta i$), simulating all three nonlinearities simultaneously at moderate-to-large time steps $\Delta t$ causes notorious numerical artifacts: artificial charge drift on MLCC nodes, artificial DC flux walk in saturating chokes, and trapezoidal ringing across diode turn-off transients that can even trigger false energy growth!

Module 13 shows why **dual discrete-gradient MNA** completely eliminates every one of these pathologies simultaneously:
1. On every capacitive branch $e$, the step nodal voltage drop $(\delta_G \bar{\phi})_e$ matches the charge-weighted discrete gradient $\bar{v}_e(v_{C,0}, v_{C,1})$, turning $(\delta_G \bar{\phi})_e \cdot (\Delta t \, \bar{i}_{C,e}) = \bar{v}_e \Delta q_{C,e}$ into the exact electric Legendre increment $U_{C,e}(v_{C,1}) - U_{C,e}(v_{C,0})$.
2. On every inductive branch $e$, the step branch current $\bar{i}_{L,e}$ matches the flux-weighted discrete gradient $\bar{i}_{L,\text{fn},e}(i_{L,0}, i_{L,1})$, while Faraday's law advances flux $\Phi_{L,e}(i_{L,1}) - \Phi_{L,e}(i_{L,0}) = \Delta t \, \bar{v}_{L,e}$, turning $(\delta_G \bar{\phi})_e \cdot (\Delta t \, \bar{i}_{L,e}) = \bar{i}_{L,e} \Delta \Phi_{L,e}$ into the exact magnetic Legendre increment $U_{L,e}(i_{L,1}) - U_{L,e}(i_{L,0})$!
3. Pairing nodal continuity $\operatorname{div}_G(\bar{i}) = 0$ with $\bar{\phi}$ via `discrete_green_gauss` locks electric storage + magnetic storage + Ohmic Joule heat + Shockley diode heat identically to external source work at **every step $\Delta t$**, guaranteeing rock-solid unconditional Lyapunov stability!

```mermaid
flowchart TD
    A["Nonlinear Dielectric Branches (q_C(v1) - q_C(v0) = dt*iC_bar, NonlinearCapLaw secant_eq)"] --> D["Exact Electric Legendre Increment (Sum(U_C(vC_1) - U_C(vC_0)) = Sum(dt * dv_bar * iC_bar))"]
    B["Saturating Ferromagnetic Branches (Phi_L(i1) - Phi_L(i0) = dt*vL_bar, NonlinearIndLaw secant_eq)"] --> E["Exact Magnetic Legendre Increment (Sum(U_L(iL_1) - U_L(iL_0)) = Sum(dt * dv_bar * iL_bar))"]
    C["Ohmic Conductances + Shockley Diodes (iR_bar = G_cond*dv_bar, iD_bar = i_D(dv_bar))"] --> F["Nonnegative Step Dissipation (dualStepJoule >= 0 and dualStepDiodeDiss >= 0)"]
    G["Nodal Kirchhoff Continuity on CircuitGraph V E (divergence G i_bar w = 0)"] --> H["Discrete Green-Gauss Orthogonality (dt * dot (coboundary G phi_bar) i_bar = 0)"]
    D --> I["Exact Dual-Nonlinear Conservation ((U_dual_1 - U_dual_0) + dualStepJoule + dualStepDiodeDiss = dualStepSourceWork)"]
    E --> I
    F --> I
    H --> I
    I --> J["Unconditional Dual-Nonlinear Lyapunov Decay (iS_bar = 0 implies U_dual_1 <= U_dual_0 for EVERY dt >= 0)"]
```

## Foundational Rigor: What Is NOT Assumed vs. Root Axioms Used

- **What Is NOT Assumed**: Zero postulated multi-domain energy conservation, zero Lagrangians or port-Hamiltonian axioms, zero KVL/Tellegen postulates, and zero step-size $\Delta t$ restrictions.
- **Root Axioms & Mechanisms Used**: Simultaneous dual discrete-gradient constitutive transport (`NonlinearCapLaw` on electric charge $q_C(v_C)$ and `NonlinearIndLaw` on magnetic flux $\Phi_L(i_L)$), `IsDriftDiffusionDiode` carrier monotonicity, Ohmic conduction, and nodal continuity paired via `discrete_green_gauss`.

## Structures & Foundational Definitions

### 1. `DualNonlinearSimulatorStep` (Lines `3112–3144`)

```lean
structure DualNonlinearSimulatorStep {V E : Nat} (G : CircuitGraph V E) where
  dt        : F
  q_C       : Fin E → (F → F)
  U_C       : Fin E → (F → F)
  v_bar     : Fin E → (F → F → F)
  Phi_L     : Fin E → (F → F)
  U_L       : Fin E → (F → F)
  iL_bar_fn : Fin E → (F → F → F)
  G_cond    : Fin E → F
  i_D       : Fin E → (F → F)
  vC_0      : Fin E → F
  vC_1      : Fin E → F
  iL_0      : Fin E → F
  iL_1      : Fin E → F
  phi_bar   : Fin V → F
  iC_bar    : Fin E → F
  iR_bar    : Fin E → F
  iD_bar    : Fin E → F
  iL_bar    : Fin E → F
  vL_bar    : Fin E → F
  iS_bar    : Fin E → F
  i_bar     : Fin E → F
  h_cap_law     : ∀ e : Fin E, NonlinearCapLaw (q_C e) (U_C e) (v_bar e)
  h_ind_law     : ∀ e : Fin E, NonlinearIndLaw (Phi_L e) (U_L e) (iL_bar_fn e)
  h_vbar_pot    : ∀ e : Fin E, v_bar e (vC_0 e) (vC_1 e) = coboundary G phi_bar e
  h_iL_bar_eq   : ∀ e : Fin E, iL_bar e = iL_bar_fn e (iL_0 e) (iL_1 e)
  h_channel_sum : ∀ e : Fin E, i_bar e = (((iC_bar e + iR_bar e) + iD_bar e) + iL_bar e) - iS_bar e
  h_continuity  : ∀ w : Fin V, divergence G i_bar w = 0
  h_cap_step    : ∀ e : Fin E, q_C e (vC_1 e) - q_C e (vC_0 e) = dt * iC_bar e
  h_ind_step    : ∀ e : Fin E, Phi_L e (iL_1 e) - Phi_L e (iL_0 e) = dt * vL_bar e
  h_ind_pot     : ∀ e : Fin E, vL_bar e = coboundary G phi_bar e ∨ iL_bar e = 0
  h_ohm_bar     : ∀ e : Fin E, iR_bar e = G_cond e * coboundary G phi_bar e
  h_diode_bar   : ∀ e : Fin E, iD_bar e = i_D e (coboundary G phi_bar e)
```

Encodes a single discrete-gradient transition $(v_{C,0}, i_{L,0}) \mapsto (v_{C,1}, i_{L,1})$ across step $\Delta t$ on an arbitrary directed graph `CircuitGraph V E` where *both* electric storage (`NonlinearCapLaw`) and magnetic storage (`NonlinearIndLaw`) are fully nonlinear, alongside Ohmic conductances `G_cond`, nonlinear diodes `i_D`, and external sources `iS_bar`. Note that absent inductive channels on purely RC/diode edges are seamlessly handled by setting `iL_bar e = 0` (`h_ind_pot` right branch, e.g. $\Phi_{L,e} \equiv 0, U_{L,e} \equiv 0, i_{L,0} = i_{L,1} = 0$).

### 2. `dualNonlinearStored`, `dualStepJoule`, `dualStepDiodeDiss`, and `dualStepSourceWork` (Lines `3146–3159`)

```lean
def dualNonlinearStored {E : Nat} (U_C U_L : Fin E → (F → F)) (vC iL : Fin E → F) : F :=
  finSum E (fun e => U_C e (vC e)) + finSum E (fun e => U_L e (iL e))

def dualStepJoule {V E : Nat} {G : CircuitGraph V E}
    (S : DualNonlinearSimulatorStep (F := F) G) : F :=
  S.dt * finSum E (fun e => S.G_cond e * sq (coboundary G S.phi_bar e))

def dualStepDiodeDiss {V E : Nat} {G : CircuitGraph V E}
    (S : DualNonlinearSimulatorStep (F := F) G) : F :=
  S.dt * finSum E (fun e => coboundary G S.phi_bar e * S.i_D e (coboundary G S.phi_bar e))

def dualStepSourceWork {V E : Nat} {G : CircuitGraph V E}
    (S : DualNonlinearSimulatorStep (F := F) G) : F :=
  S.dt * finSum E (fun e => coboundary G S.phi_bar e * S.iS_bar e)
```

Defines the unified dual-nonlinear Legendre electromagnetic energy functional
$$U_{\text{dual}}(v_C, i_L) = \sum_{e=0}^{E-1} U_{C,e}(v_{C,e}) + \sum_{e=0}^{E-1} U_{L,e}(i_{L,e})$$
together with per-step resistive Joule dissipation, Shockley p-n junction heat dissipation, and external current-source work.

## Complete Theorem Reference (100% Coverage)

Module 13 contains **2 theorems** (`dual_nonlinear_simulator_emergent_conservation` and `dual_nonlinear_simulator_unconditional_decay`). Every theorem is documented in full below.

### Theorem 1: `dual_nonlinear_simulator_emergent_conservation` (Lines `3165–3241`)

```lean
theorem dual_nonlinear_simulator_emergent_conservation {V E : Nat} {G : CircuitGraph V E}
    (S : DualNonlinearSimulatorStep (F := F) G) :
    ((dualNonlinearStored S.U_C S.U_L S.vC_1 S.iL_1 -
      dualNonlinearStored S.U_C S.U_L S.vC_0 S.iL_0) +
      dualStepJoule S) + dualStepDiodeDiss S = dualStepSourceWork S
```

#### Mathematical Statement

For any directed graph $G = (V, E)$, any ordered field $F$, and any dual-nonlinear discrete-gradient step $S$ of arbitrary step size $\Delta t \in F$:
$$\Big(U_{\text{dual}}(v_{C,1}, i_{L,1}) - U_{\text{dual}}(v_{C,0}, i_{L,0})\Big) + \Delta t \sum_{e=0}^{E-1} G_e (\delta_G \bar{\phi}_e)^2 + \Delta t \sum_{e=0}^{E-1} (\delta_G \bar{\phi}_e) \, i_{D,e}(\delta_G \bar{\phi}_e) = \Delta t \sum_{e=0}^{E-1} (\delta_G \bar{\phi}_e) \, \bar{i}_{S,e}$$

#### How It Is Proved

1. **Discrete Green–Gauss Orthogonality (`h_orth`)**: Applies `discrete_green_gauss G S.phi_bar S.i_bar`, `dot_zero_right` with `S.h_continuity` ($\operatorname{div}_G \bar{i} = 0$), and `mul_zero` to establish $\Delta t \langle \delta_G \bar{\phi}, \bar{i} \rangle = 0$.
2. **Nonlinear Electric Legendre Secant Reduction (`h_cap_diff`)**: Merges $\sum_e U_{C,e}(v_{C,1}(e)) - \sum_e U_{C,e}(v_{C,0}(e))$ via `← finSum_sub`, rewrites each edge difference along `← (S.h_cap_law e).secant_eq`, and substitutes `S.h_vbar_pot e` ($\bar{v}_e = \delta_G \bar{\phi}_e$) and `S.h_cap_step e` ($\Delta q_{C,e} = \Delta t \, \bar{i}_{C,e}$) to yield $\sum_e \Delta t \, (\delta_G \bar{\phi}_e \cdot \bar{i}_{C,e})$.
3. **Nonlinear Ferromagnetic Legendre Secant Reduction (`h_ind_diff`)**: Symmetrically merges $\sum_e U_{L,e}(i_{L,1}(e)) - \sum_e U_{L,e}(i_{L,0}(e))$ via `← finSum_sub`, rewrites each edge difference along `← (S.h_ind_law e).secant_eq`, substitutes `← S.h_iL_bar_eq e` and Faraday's step law `S.h_ind_step e` ($\Delta \Phi_{L,e} = \Delta t \, \bar{v}_{L,e}$), and case-splits on `S.h_ind_pot e`:
   - Left (`hv : vL_bar e = coboundary G phi_bar e`): reassociates and commutes factors via `mul_assoc` and `mul_comm` to obtain $\Delta t \, (\delta_G \bar{\phi}_e \cdot \bar{i}_{L,e})$.
   - Right (`hi0 : iL_bar e = 0`): collapses both $\bar{i}_{L,e} \cdot (\Delta t \, \bar{v}_{L,e})$ and $\Delta t \, (\delta_G \bar{\phi}_e \cdot \bar{i}_{L,e})$ identically to $0$ via `zero_mul` and `mul_zero`.
4. **Global Five-Channel Synthesis (`h_branch`, `h_zero_expand`)**: Expands $\Delta t \, (\delta_G \bar{\phi}_e \cdot \bar{i}_e)$ across all five parallel channels (`iC_bar`, `iR_bar`, `iD_bar`, `iL_bar`, `iS_bar`), sums across `Fin E`, equates the resulting aggregate to `h_orth = 0`, applies `sub_eq_zero_iff.mp`, splits `dualNonlinearStored` via `sub_add_sub_comm`, and reorders `(IC + IL) + PJ + PD = ((IC + PJ) + PD) + IL` to match `dualStepSourceWork S`.

#### Physical & Engineering Implications

Establishes a **universal, truncation-error-free conservation theorem for modern nonlinear power electronics and RF/mixed-signal MNA simulators**:
- Composing `dual_nonlinear_simulator_emergent_conservation` with Module 7's trajectory telescoping theorem `simulator_trajectory_conservation` immediately guarantees exact cumulative conservation $(U_{\text{dual}}(K) - U_{\text{dual}}(0)) + \sum_{k=0}^{K-1} (\Delta Q_{\text{Joule},k} + \Delta Q_{\text{diode},k}) = \sum_{k=0}^{K-1} \Delta W_{\text{src},k}$ across any sequence of adaptive time steps $\Delta t_0, \dots, \Delta t_{K-1}$!
- When simulating either the Ferroelectric Two-Capacitor Paradox (Module 9) or the Saturating Two-Inductor Paradox (Module 12) in a closed dissipative loop, the cumulative discrete Joule + diode heat summed over the transient ringdown is guaranteed to equal the exact analytical electric or magnetic Bregman divergence gap to machine precision!

### Theorem 2: `dual_nonlinear_simulator_unconditional_decay` (Lines `3247–3276`)

```lean
theorem dual_nonlinear_simulator_unconditional_decay {V E : Nat} {G : CircuitGraph V E}
    (S : DualNonlinearSimulatorStep (F := F) G)
    (hdt : (0 : F) ≤ S.dt)
    (hG : ∀ e : Fin E, (0 : F) ≤ S.G_cond e)
    (hD : ∀ e : Fin E, IsDriftDiffusionDiode (S.i_D e))
    (h_no_src : ∀ e : Fin E, S.iS_bar e = 0) :
    dualNonlinearStored S.U_C S.U_L S.vC_1 S.iL_1 -
    dualNonlinearStored S.U_C S.U_L S.vC_0 S.iL_0 ≤ 0
```

#### Mathematical Statement

For any isolated (`iS_bar e = 0`) dual-nonlinear network (`NonlinearCapLaw` + `NonlinearIndLaw` + `IsDriftDiffusionDiode` + Ohmic conductances $G_e \ge 0$) and **every** non-negative time step $\Delta t \ge 0$:
$$U_{\text{dual}}(v_{C,1}, i_{L,1}) - U_{\text{dual}}(v_{C,0}, i_{L,0}) \le 0 \quad \Longleftrightarrow \quad U_{\text{dual}}(v_{C,1}, i_{L,1}) \le U_{\text{dual}}(v_{C,0}, i_{L,0})$$

#### How It Is Proved

1. **Vanishing Source Work (`h_src0`)**: Rewrites every summand of `dualStepSourceWork S` to $0$ using `h_no_src e` and `mul_zero`, then collapses the sum via `finSum_zero E` and `mul_zero`.
2. **Dissipation Sign Inversion (`h_cons`, `h_neg`)**: Combines `dual_nonlinear_simulator_emergent_conservation S` with `h_src0` and `add_assoc` to obtain $\Delta U_{\text{dual}} + (\Delta Q_{\text{Joule}} + \Delta Q_{\text{diode}}) = 0$, whence `eq_neg_of_add_eq_zero` gives $-\Delta U_{\text{dual}} = \Delta Q_{\text{Joule}} + \Delta Q_{\text{diode}}$.
3. **Pointwise & Aggregate Dissipation Non-Negativity (`hJ_nn`, `hD_nn`, `h_tot_nn`)**:
   - `hJ_nn`: Proves $0 \le \Delta Q_{\text{Joule}}$ via `mul_nonneg hdt`, `finSum_nonneg`, `hG e`, and `sq_nonneg`.
   - `hD_nn`: Proves $0 \le \Delta Q_{\text{diode}}$ via `mul_nonneg hdt`, `finSum_nonneg`, and Module 8's `diode_nonneg_power (hD e) _`.
   - Adds both via `add_nonneg`, rewrites along `← h_neg` to get $0 \le -\Delta U_{\text{dual}}$, and concludes $\Delta U_{\text{dual}} \le 0$ via `nonpos_of_neg_nonneg`.

#### Physical & Engineering Implications

Provides an **ironclad, machine-checked nonlinear Lyapunov stability certificate** for multi-domain circuit simulation: even when strongly nonlinear ferroelectric capacitances, deeply saturating ferromagnetic chokes, and exponentially stiff Shockley p-n junctions interact simultaneously in feedback loops on an arbitrary graph topology, the discrete-gradient MNA integrator is **unconditionally passive and bounded for every $\Delta t \ge 0$**, eliminating numerical blowup by mathematical necessity rather than heuristic step-size damping.