# Module 07: Discrete Midpoint Circuit Simulator — Emergent Exact Conservation & Nonsingularity

## Visual Proof & Implication Series (Module 07)

### 1. Labeled Educational Infographic — Why Standard Simulators Drift vs. Exact Discrete-Gradient Secant MNA (Module 7)
![Module 07 Educational Infographic](../../graphics/infographic_02_discrete_gradient_vs_euler.jpg)

### 2. Three-Panel Quantitative Step-by-Step Proof & Implication Storyboard
![Module 07 3-Panel Visual Proof Storyboard](../../graphics/proof_series_m07.png)

### 3. Physical Domain & Hardware Architecture Plate
![Module 07 Physical Architecture Plate](../../graphics/m07_10_discrete_gradient_bregman_secant.jpg)

> **Lean 4.15.0 Module Source**: [`lean/modules/Module_07_Discrete_Midpoint_Circuit_Simulator_Emergent_Exa.lean`](../../lean/modules/Module_07_Discrete_Midpoint_Circuit_Simulator_Emergent_Exa.lean) (165 lines, **3 machine-verified theorems**, `0 sorryAx`, `0 Classical.choice`)


![Two-Capacitor Paradox & Midpoint Simulator](../../graphics/fig_01_two_capacitor_paradox_loop.jpg)

**Source File**: `axiomatic_circuits.lean` (Lines `1497–1660`, `section DiscreteMidpointSimulator`)  
**Ambient Algebraic Setting**: `variable {F : Type u} [OrderedField F]` (Stock Lean 4.15.0, zero external Mathlib dependencies)

## Overview & Scope

Module 7 bridges continuous-time axiomatic circuit physics and computational time-stepping solvers (such as SPICE and Modified Nodal Analysis transient integrators). Starting **exclusively** from midpoint-discretized experimental laws—charge transport on capacitors, Faraday flux induction on inductors, Ohm's conduction law on resistors, and nodal Kirchhoff current continuity on an arbitrary directed graph `CircuitGraph V E`—this module proves that **exact discrete energy conservation emerges algebraically with zero local or global time-truncation error for every step size $\Delta t \in F$**, without assuming any energy or thermodynamic axiom. Furthermore, it proves that the discrete implicit-midpoint linear system for the physical Two-Capacitor RLC loop has a **strictly positive determinant** ($D(\Delta t) > 0$, hence $D(\Delta t) \neq 0$) for all $\Delta t > 0$, guaranteeing unconditional existence and uniqueness of each discrete simulator step.

## Intuitive Visual Walkthrough

Why do conventional SPICE transient integrators struggle with lightly damped LC loops and charge-sharing switching transients?
- **Forward Euler** injects artificial numerical energy at every step, causing passive RLC oscillations to blow up exponentially.
- **Backward Euler (BDF-1)** introduces numerical viscosity proportional to $\Delta t$, artificially damping lossless LC resonators even when physical resistance is $R = 0$.
- **Implicit Midpoint** evaluates nodal potentials $\phi_{\text{mid}}$ and branch currents $i_{\text{mid}}$ at the arithmetic midpoint between states $k$ and $k+1$.

Nothing in `MidpointSimulatorStep` mentions "energy," "Hamiltonians," or "power balance." Instead, each branch simply obeys its raw midpoint transport rule—$C_e (v_{C,1}(e) - v_{C,0}(e)) = \Delta t \, i_{C,\text{mid}}(e)$ and $L_e (i_{L,1}(e) - i_{L,0}(e)) = \Delta t \, v_{L,\text{mid}}(e)$—while the graph enforces nodal continuity $\operatorname{div}_G(i_{\text{mid}}) = 0$. When we pair nodal continuity with the graph coboundary operator $(\delta_G \phi_{\text{mid}})(e) = \phi_{\text{mid}}(\text{src}(e)) - \phi_{\text{mid}}(\text{dst}(e))$ via the **Discrete Green–Gauss Theorem** (Tellegen's orthogonality $\langle \delta_G \phi_{\text{mid}}, i_{\text{mid}} \rangle = 0$), the difference-of-squares algebraic identity
$$\frac{M x_1^2}{2} - \frac{M x_0^2}{2} = M (x_1 - x_0)\left(\frac{x_1 + x_0}{2}\right)$$
automatically converts the finite-difference transport steps into exact quadratic storage increments! Summing these single-step identities over $K$ arbitrary, variable-size time steps $\Delta t_0, \Delta t_1, \dots, \Delta t_{K-1}$ telescopes all intermediate states, locking global stored + dissipated energy identically to cumulative source work across the entire simulation trajectory.

```mermaid
flowchart TD
    A["Raw Midpoint Branch Transport Laws (Cap: C*(v1 - v0) = dt*iC_mid, Ind: L*(i1 - i0) = dt*vL_mid, Ohm: iR_mid = G*dv_mid)"] --> C["Branch Power Decomposition (dt * dv_mid * i_mid per edge e)"]
    B["Nodal Current Continuity (divergence G i_mid w = 0 at every vertex w)"] --> D["Discrete Green-Gauss Orthogonality (dt * dot (coboundary G phi_mid) i_mid = 0)"]
    E["Exact Difference-of-Squares Algebra (M*x1^2/2 - M*x0^2/2 = M*(x1 - x0)*((x1 + x0)/2))"] --> C
    C --> F["Single-Step Emergent Conservation ((U_1 - U_0) + stepJoule = stepSourceWork, Zero Truncation Error)"]
    D --> F
    F --> G["Multi-Step Trajectory Telescoping ((U_K - U_0) + Sum(dJ_k) = Sum(dW_k) for Arbitrary Variable dt_k)"]
    H["Root Continuum Positivity (C1 > 0, C2 > 0, L > 0, R >= 0, dt > 0)"] --> I["Strict Step Matrix Nonsingularity (D(dt) = 4*C1*C2*L + 2*dt*C1*C2*R + dt^2*(C1+C2) > 0)"]
```

## Foundational Rigor: What Is NOT Assumed vs. Root Axioms Used

- **What Is NOT Assumed**: Zero differential calculus or $\Delta t \to 0$ truncation approximations, zero assumed continuous or discrete energy conservation, zero postulated Hamiltonian/symplectic integrators, zero KVL postulates, and zero matrix-invertibility hypotheses.
- **Root Axioms & Mechanisms Used**: Discrete implicit-midpoint discretization of local nodal continuity (`divergence G i_bar = 0`), Coulomb capacitive displacement, Faraday/Biot–Savart flux transport, and Ohm conduction over `OrderedField F`, combined with Module 1's exact algebraic identity `midpoint_quadratic_diff` and Module 4's `discrete_green_gauss`.

## Structures & Foundational Definitions

Before stating the theorems of Module 7, `axiomatic_circuits.lean` introduces the discrete state transition record and the emergent quadratic functionals over any `OrderedField F`:

### 1. `MidpointSimulatorStep` (Lines `1505–1528`)

```lean
structure MidpointSimulatorStep {V E : Nat} (G : CircuitGraph V E) where
  dt      : F
  C       : Fin E → F
  L       : Fin E → F
  G_cond  : Fin E → F
  vC_0    : Fin E → F
  vC_1    : Fin E → F
  iL_0    : Fin E → F
  iL_1    : Fin E → F
  phi_mid : Fin V → F
  iC_mid  : Fin E → F
  iR_mid  : Fin E → F
  iL_mid  : Fin E → F
  vL_mid  : Fin E → F
  iS_mid  : Fin E → F
  i_mid   : Fin E → F
  h_iL_mid      : ∀ e : Fin E, iL_mid e = (iL_1 e + iL_0 e) / 2
  h_pot_mid     : ∀ e : Fin E, (vC_1 e + vC_0 e) / 2 = coboundary G phi_mid e
  h_channel_sum : ∀ e : Fin E, i_mid e = ((iC_mid e + iR_mid e) + iL_mid e) - iS_mid e
  h_continuity  : ∀ w : Fin V, divergence G i_mid w = 0
  h_cap_step    : ∀ e : Fin E, C e * (vC_1 e - vC_0 e) = dt * iC_mid e
  h_ind_step    : ∀ e : Fin E, L e * (iL_1 e - iL_0 e) = dt * vL_mid e
  h_ind_pot     : ∀ e : Fin E, vL_mid e = coboundary G phi_mid e ∨ iL_mid e = 0
  h_ohm_mid     : ∀ e : Fin E, iR_mid e = G_cond e * coboundary G phi_mid e
```

Encodes a single implicit-midpoint transition $(v_{C,0}, i_{L,0}) \mapsto (v_{C,1}, i_{L,1})$ across step $\Delta t$ on a multi-node graph $G = (V, E)$. Each edge $e \in \text{Fin } E$ carries parallel capacitive, resistive, inductive, and current-source channels (`h_channel_sum`); inactive inductive branches are cleanly accommodated by the disjunction `h_ind_pot` ($v_{L,\text{mid}}(e) = (\delta_G \phi_{\text{mid}})(e) \lor i_{L,\text{mid}}(e) = 0$).

### 2. `storedQuadratic`, `stepJoule`, `stepSourceWork`, and `cumTrajectorySum` (Lines `1530–1538`, `1615–1617`)

```lean
def storedQuadratic {E : Nat} (C L vC iL : Fin E → F) : F :=
  finSum E (fun e => (C e * sq (vC e)) / 2) +
  finSum E (fun e => (L e * sq (iL e)) / 2)

def stepJoule {V E : Nat} {G : CircuitGraph V E} (S : MidpointSimulatorStep (F := F) G) : F :=
  S.dt * finSum E (fun e => S.G_cond e * sq (coboundary G S.phi_mid e))

def stepSourceWork {V E : Nat} {G : CircuitGraph V E} (S : MidpointSimulatorStep (F := F) G) : F :=
  S.dt * finSum E (fun e => coboundary G S.phi_mid e * S.iS_mid e)

def cumTrajectorySum (d : Nat → F) : Nat → F
  | 0 => 0
  | k + 1 => cumTrajectorySum d k + d k
```

Defines the emergent electromagnetic quadratic invariant $U(v_C, i_L) = \sum_e \frac{1}{2} C_e v_C(e)^2 + \sum_e \frac{1}{2} L_e i_L(e)^2$, the single-step resistive Joule heat $\Delta Q_{\text{Joule}} = \Delta t \sum_e G_e (\delta_G \phi_{\text{mid}}(e))^2$, the single-step external source work $\Delta W_{\text{src}} = \Delta t \sum_e (\delta_G \phi_{\text{mid}}(e)) \, i_{S,\text{mid}}(e)$, and the recursive prefix sum $\sum_{j=0}^{K-1} d(j)$ over a multi-step trajectory.

## Complete Theorem Reference (100% Coverage)

### Theorem 1: `simulator_emergent_discrete_conservation` (Lines `1543–1613`)

```lean
theorem simulator_emergent_discrete_conservation {V E : Nat} {G : CircuitGraph V E}
    (S : MidpointSimulatorStep (F := F) G) :
    (storedQuadratic S.C S.L S.vC_1 S.iL_1 - storedQuadratic S.C S.L S.vC_0 S.iL_0) +
      stepJoule S = stepSourceWork S
```

#### Mathematical Statement

For any directed graph $G = (V, E)$, any ordered field $F$, and any implicit-midpoint step $S$ of arbitrary duration $\Delta t \in F$:
$$\Big(U(v_{C,1}, i_{L,1}) - U(v_{C,0}, i_{L,0})\Big) + \Delta t \sum_{e=0}^{E-1} G_e \big((\delta_G \phi_{\text{mid}})_e\big)^2 = \Delta t \sum_{e=0}^{E-1} (\delta_G \phi_{\text{mid}})_e \, i_{S,\text{mid},e}$$
where $U(v_C, i_L) = \sum_{e=0}^{E-1} \frac{1}{2} C_e v_{C,e}^2 + \sum_{e=0}^{E-1} \frac{1}{2} L_e i_{L,e}^2$.

#### How It Is Proved

1. **Topological Orthogonality (`h_orth`, `h_dt_orth`)**: Applies `discrete_green_gauss G S.phi_mid S.i_mid` to rewrite the edge inner product $\langle \delta_G \phi_{\text{mid}}, i_{\text{mid}} \rangle$ as the vertex inner product $\langle \phi_{\text{mid}}, \operatorname{div}_G i_{\text{mid}} \rangle$. Because `S.h_continuity` states $\operatorname{div}_G i_{\text{mid}}(w) = 0$ at every node $w$, `dot_zero_right` collapses the sum to $0$, and multiplying by `S.dt` yields $\Delta t \langle \delta_G \phi_{\text{mid}}, i_{\text{mid}} \rangle = 0$.
2. **Exact Capacitive Difference Factorization (`h_cap_diff`)**: Pulls subtraction inside `finSum` via `← finSum_sub` and rewrites each edge term $\frac{1}{2} C_e v_{C,1}(e)^2 - \frac{1}{2} C_e v_{C,0}(e)^2$ using the exact field identity `midpoint_quadratic_diff` into $C_e (v_{C,1}(e) - v_{C,0}(e)) \cdot \frac{v_{C,1}(e) + v_{C,0}(e)}{2}$. Substituting `S.h_cap_step` ($C_e \Delta v_C = \Delta t \, i_{C,\text{mid}}$) and `S.h_pot_mid` ($\frac{v_{C,1} + v_{C,0}}{2} = \delta_G \phi_{\text{mid}}$) converts each summand identically to $\Delta t \, (\delta_G \phi_{\text{mid}}(e) \cdot i_{C,\text{mid}}(e))$.
3. **Exact Inductive Difference Factorization (`h_ind_diff`)**: Analogously applies `midpoint_quadratic_diff` to $\frac{1}{2} L_e i_{L,1}(e)^2 - \frac{1}{2} L_e i_{L,0}(e)^2$, substitutes `S.h_ind_step` and `← S.h_iL_mid`, and case-splits on `S.h_ind_pot e`: either $v_{L,\text{mid}}(e) = \delta_G \phi_{\text{mid}}(e)$ (giving $\Delta t \, (\delta_G \phi_{\text{mid}}(e) \cdot i_{L,\text{mid}}(e))$) or $i_{L,\text{mid}}(e) = 0$ (where both sides collapse to $0$ via `mul_zero`).
4. **Branch Channel Expansion & Reassociation (`h_branch`, `h_zero_expand`)**: Expands `S.i_mid e` via `S.h_channel_sum` and `S.h_ohm_mid`, distributes $\Delta t \cdot \delta_G \phi_{\text{mid}}(e)$ over the four branch channels, sums across `Fin E` using `finSum_add` and `finSum_sub`, and invokes `sub_eq_zero_iff.mp` + `sub_add_sub_comm` to equate $(U_1 - U_0) + \text{stepJoule } S$ with $\text{stepSourceWork } S$.

#### Physical & Engineering Implications

Proves that the Implicit Midpoint MNA integrator is **unconditionally symplectic / energy-exact** on general multi-node linear RLC networks of arbitrary topology: there is zero $\mathcal{O}(\Delta t^2)$ or $\mathcal{O}(\Delta t^3)$ energy drift regardless of how large $\Delta t$ is chosen. In lossless LC circuits ($G_e = 0, i_S = 0$), discrete stored energy $U_1 = U_0$ is preserved to machine precision forever, eliminating both Forward-Euler blowup and Backward-Euler numerical damping.

### Theorem 2: `simulator_trajectory_conservation` (Lines `1622–1637`)

```lean
theorem simulator_trajectory_conservation
    (K : Nat) (U dJ dW : Nat → F)
    (h_step : ∀ k : Nat, (U (k + 1) - U k) + dJ k = dW k) :
    (U K - U 0) + cumTrajectorySum dJ K = cumTrajectorySum dW K
```

#### Mathematical Statement

Let $\{U_k\}_{k \in \mathbb{N}}$, $\{\Delta J_k\}_{k \in \mathbb{N}}$, and $\{\Delta W_k\}_{k \in \mathbb{N}}$ be sequences in $F$ satisfying the single-step balance $(U_{k+1} - U_k) + \Delta J_k = \Delta W_k$ for every step $k \in \mathbb{N}$. Then for every horizon $K \in \mathbb{N}$:
$$(U_K - U_0) + \sum_{k=0}^{K-1} \Delta J_k = \sum_{k=0}^{K-1} \Delta W_k$$

#### How It Is Proved

Proved by structural induction on the step count `K : Nat`:
- **Base case (`K = 0`)**: `cumTrajectorySum` evaluates definitionally to `0`, reducing the goal to `(U 0 - U 0) + 0 = 0`, which closes immediately via `rw [sub_self, add_zero]`.
- **Inductive step (`K = k + 1`)**: Unfolds `cumTrajectorySum dJ (k + 1)` to `cumTrajectorySum dJ k + dJ k`. Using `sub_add_sub_cancel (U (k + 1)) (U k) (U 0)`, the telescoping storage difference $U_{k+1} - U_0$ splits into $(U_{k+1} - U_k) + (U_k - U_0)$. Rearranging the four-term sum via `add_comm` and `add_add_add_comm` groups the inductive prefix $((U_k - U_0) + \text{cumTrajectorySum } dJ \, k)$ alongside the new step $((U_{k+1} - U_k) + dJ \, k)$, after which `rw [ih, h_step k]` closes the proof.

#### Physical & Engineering Implications

Adaptive-step SPICE transient solvers dynamically stretch and shrink $\Delta t_k$ by orders of magnitude across stiff switching events (e.g., sub-picosecond switch closure followed by microsecond RLC ringdown). Because `simulator_emergent_discrete_conservation` holds for *each* individual $\Delta t_k$ independently, `simulator_trajectory_conservation` guarantees that **adaptive time-step resizing never introduces cumulative energy drift** across arbitrarily long variable-step trajectories.

### Theorem 3: `simulator_step_denom_pos` (Lines `1643–1658`)

```lean
theorem simulator_step_denom_pos (p : LoopParams F) {dt : F} (hdt : (0 : F) < dt) :
    let D := (4 * (p.C1 * p.C2) * p.L + 2 * dt * (p.C1 * p.C2) * p.R) + sq dt * (p.C1 + p.C2)
    (0 : F) < D ∧ D ≠ 0
```

#### Mathematical Statement

For any physical Two-Capacitor RLC loop `p : LoopParams F` (where $C_1 > 0$, $C_2 > 0$, $L > 0$, $R \ge 0$, derived from continuum plate geometry and Biot–Savart wire inductance in Module 6) and any time step $\Delta t > 0$:
$$D(\Delta t) \;:=\; 4 C_1 C_2 L + 2 \Delta t \, C_1 C_2 R + (\Delta t)^2 (C_1 + C_2) \;>\; 0 \quad \text{and} \quad D(\Delta t) \neq 0$$

#### How It Is Proved

Decomposes the implicit-midpoint $3 \times 3$ Schur-complement step denominator $D(\Delta t)$ into three sign-definite terms in the `OrderedField F`:
1. `hC12`: $0 < C_1 C_2$ by `OrderedField.mul_pos p.hC1 p.hC2`.
2. `h_term1`: $0 < 4 (C_1 C_2) L$ by multiplying `four_pos`, `hC12`, and `p.hL` via `OrderedField.mul_pos`.
3. `h_term2`: $0 \le 2 \Delta t (C_1 C_2) R$ by `mul_nonneg` combining $0 < 2 \Delta t (C_1 C_2)$ with `p.hR` ($0 \le R$, allowing the completely lossless $R = 0$ superconducting limit).
4. `h_term3`: $0 < (\Delta t)^2 (C_1 + C_2)$ by combining `sq_pos_of_ne_zero (ne_of_gt hdt)` with `add_pos p.hC1 p.hC2`.
5. Combines the three bounds via `add_pos_of_pos_of_nonneg` and `add_pos` to establish $0 < D$, and extracts $D \neq 0$ immediately via `ne_of_gt hD_pos`.

#### Physical & Engineering Implications

Eliminates matrix singularity in the Two-Capacitor Paradox transient solver for **every positive step size $\Delta t > 0$**, including the lossless limit $R = 0$ and arbitrarily stiff parameter ratios ($L \to 0^+$ or $\Delta t \gg \sqrt{L C_{\text{eq}}}$). Physically, the irreducible magnetic inertia term $4 C_1 C_2 L > 0$ and capacitive series elastance term $(\Delta t)^2 (C_1 + C_2) > 0$ prevent the discrete MNA step matrix from ever degenerating, ensuring a unique, well-posed physical trajectory that resolves the classical Two-Capacitor Paradox without distributional Dirac-delta impulses.