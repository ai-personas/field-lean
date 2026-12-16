# Module 16: Unified Nonlinear Electromagnetic Network (`q_C(v_C)` + Hysteretic `Φ_L(i_L, z)` + Coupled Saturating Transformers + Shockley `i_D(v_D)`)

## Visual Proof & Implication Series (Module 16)

### 1. Labeled Educational Infographic — Nonlinear Convex Co-Energy, Bregman Gaps, Barkhausen Hysteresis & Telegrapher Wavecones (Modules 8–20)
![Module 16 Educational Infographic](../../graphics/infographic_10_bregman_hysteresis_wavecones_m08_m20.jpg)

### 2. Three-Panel Quantitative Step-by-Step Proof & Implication Storyboard
![Module 16 3-Panel Visual Proof Storyboard](../../graphics/proof_series_m16.png)

### 3. Physical Domain & Hardware Architecture Plate
![Module 16 Physical Architecture Plate](../../graphics/m11_16_transformer_mmf_barkhausen_pinning.jpg)

> **Lean 4.15.0 Module Source**: [`lean/modules/Module_16_Unified_Nonlinear_Electromagnetic_Network_q_C_v_.lean`](../../lean/modules/Module_16_Unified_Nonlinear_Electromagnetic_Network_q_C_v_.lean) (359 lines, **3 machine-verified theorems**, `0 sorryAx`, `0 Classical.choice`)


**Source File**: ``axiomatic_circuits.lean`` (Lines 4268–4627)  
**Lean Section**: `UnifiedElectromagneticNetworkModule`  
**Declarations**: 5 Definitions, 1 Structure, 3 Theorems (100% documented below)

![Ferroelectric, Hysteresis & Semiconductor Physics](../../graphics/fig_03_semiconductor_ferroelectric_electrochem.jpg)

## Intuitive Visual Walkthrough

Modules 14 and 15 solved two notoriously stiff component-level challenges in computational electromagnetics: mutually coupled saturating multi-winding transformers (via Ampère MMF shared-core discrete gradients) and history-dependent ferromagnetic hysteresis (via the Barkhausen dry-friction `playStep` operator). Module 16 assembles these magnetic building blocks together with nonlinear ferroelectric capacitors (`NonlinearCapLaw`), Ohmic conductors, and Shockley p-n semiconductor diodes onto an arbitrary directed graph `CircuitGraph V E`:

1. **Fubini Cochain Edge-to-Port Projection (`unified_tx_edge_to_port_power`)**: In a general circuit graph with $E$ edges and $T$ two-winding transformers, transformer $t$ connects its primary to edge `priEdge t` and its secondary to edge `secEdge t`. Rather than postulating multi-port Tellegen conservation as an axiom, Module 16 swaps the edge sum $\sum_{e < E}$ and transformer sum $\sum_{t < T}$ using discrete **Fubini commutation** (`finSum_comm`) and collapses the edge indicator functions via Kronecker delta evaluation (`finSum_ite_eq`), projecting graph-level coboundary power directly onto 2-port winding power $\sum_t (\bar{v}_{\mathrm{tx1},t}\bar{i}_{\mathrm{tx1},t} + \bar{v}_{\mathrm{tx2},t}\bar{i}_{\mathrm{tx2},t})$.
2. **Emergent First-Law Energy Balance (`unified_electromagnetic_emergent_conservation`)**: Combining discrete Green–Gauss orthogonality $\langle \delta_G \bar{\phi}, \bar{\mathbf{i}} \rangle = \langle \bar{\phi}, \operatorname{div}_G \bar{\mathbf{i}} \rangle = 0$ with each device's discrete-gradient / variational work law yields exact energy accounting $\Delta E_{\mathrm{stored}} + Q_{\mathrm{Joule}} + Q_{\mathrm{Diode}} + Q_{\mathrm{Barkhausen}} = W_{\mathrm{Source}}$ for every finite time step $\Delta t$.
3. **Unconditional Lyapunov Passive Decay (`unified_electromagnetic_unconditional_decay`)**: When external current sources are turned off ($\bar{i}_S = 0$), non-negativity of Ohmic heating, Shockley diode carrier dissipation, and Barkhausen domain-wall pinning heat forces $\Delta E_{\mathrm{stored}} \le 0$ unconditionally—guaranteeing zero numerical blowup across arbitrarily stiff switching transients.

```mermaid
flowchart TD
    KCL["Local Node KCL: div_G(i_bar) = 0 on CircuitGraph V E"] --> GG["Discrete Green-Gauss Orthogonality: dt * <coboundary phi_bar, i_bar> = 0"]
    FUB["Fubini Cochain Port Projection (finSum_comm + finSum_ite_eq)"] --> TXW["Coupled Saturating Transformers: sum_t dU_tx"]
    GG --> SPLIT["Channel Sum Expansion Across E Graph Edges"]
    SPLIT --> CAPW["Nonlinear Capacitors: sum_e dU_C"]
    SPLIT --> INDW["Hysteretic Inductors: sum_e dU_L_hyst + Q_Barkhausen"]
    SPLIT --> DISS["Resistive & Semiconductor Channels: Q_Joule + Q_Diode"]
    SPLIT --> TXW
    CAPW --> CONS["Emergent First Law: dE_stored + Q_Joule + Q_Diode + Q_Barkhausen = W_Source"]
    INDW --> CONS
    TXW --> CONS
    DISS --> CONS
    CONS --> DECAY["Isolated Network (iS_bar = 0, dt >= 0): Unconditional Passive Decay dE_stored <= 0"]
```

## Foundational Rigor: What Is NOT Assumed vs. Root Axioms Used

- **What Is NOT Assumed**: Zero assumed multi-port Tellegen theorem, zero postulated First-Law energy balance or Second-Law Lyapunov decay, zero KVL postulates, and zero small-$\Delta t$ numerical stability conditions.
- **Root Axioms & Mechanisms Used**: Arbitrary directed multigraph nodal continuity (`divergence G i_bar = 0`), discrete Fubini cochain port projection (`finSum_comm` + `finSum_ite_eq`), `discrete_green_gauss`, `NonlinearCapLaw`, hysteretic Barkhausen `playStep` inductors, coupled saturating MMF transformers, and Shockley drift-diffusion diodes.

## Structures & Definitions

### `UnifiedElectromagneticStep` (`structure`, Lines 4337–4409)

```lean
structure UnifiedElectromagneticStep {V E T : Nat} (G : CircuitGraph V E) where
  dt          : F
  -- Edge nonlinear capacitor laws:
  q_C         : Fin E → (F → F)
  U_C         : Fin E → (F → F)
  v_bar       : Fin E → (F → F → F)
  -- Edge hysteretic / nonlinear single-winding inductor laws:
  Phi_L_hyst  : Fin E → (F → F → F)
  U_L_hyst    : Fin E → (F → F → F)
  q_hyst_step : Fin E → F
  -- T mutually coupled saturating 2-port transformers:
  priEdge     : Fin T → Fin E
  secEdge     : Fin T → Fin E
  Phi_tx1     : Fin T → (F → F → F)
  Phi_tx2     : Fin T → (F → F → F)
  U_tx        : Fin T → (F → F → F)
  -- Edge dissipative & resistive elements:
  G_cond      : Fin E → F
  i_D         : Fin E → (F → F)
  -- Endpoint states (step 0 and step 1):
  vC_0        : Fin E → F
  vC_1        : Fin E → F
  iL_0        : Fin E → F
  iL_1        : Fin E → F
  z_0         : Fin E → F
  z_1         : Fin E → F
  iTx1_0      : Fin T → F
  iTx1_1      : Fin T → F
  iTx2_0      : Fin T → F
  iTx2_1      : Fin T → F
  -- Step potential & branch/port currents:
  phi_bar     : Fin V → F
  iC_bar      : Fin E → F
  iR_bar      : Fin E → F
  iD_bar      : Fin E → F
  iL_bar      : Fin E → F
  vL_bar      : Fin E → F
  iTx1_bar    : Fin T → F
  iTx2_bar    : Fin T → F
  vTx1_bar    : Fin T → F
  vTx2_bar    : Fin T → F
  iTx_bar     : Fin E → F
  iS_bar      : Fin E → F
  i_bar       : Fin E → F
  -- Purely local constitutive, Faraday, & incidence equations (ZERO energy postulates!):
  h_cap_law     : ∀ e : Fin E, NonlinearCapLaw (q_C e) (U_C e) (v_bar e)
  h_vbar_pot    : ∀ e : Fin E, v_bar e (vC_0 e) (vC_1 e) = coboundary G phi_bar e
  h_cap_step    : ∀ e : Fin E, q_C e (vC_1 e) - q_C e (vC_0 e) = dt * iC_bar e
  h_ind_work    : ∀ e : Fin E,
    iL_bar e * (Phi_L_hyst e (iL_1 e) (z_1 e) - Phi_L_hyst e (iL_0 e) (z_0 e)) =
      (U_L_hyst e (iL_1 e) (z_1 e) - U_L_hyst e (iL_0 e) (z_0 e)) + q_hyst_step e
  h_ind_step    : ∀ e : Fin E,
    Phi_L_hyst e (iL_1 e) (z_1 e) - Phi_L_hyst e (iL_0 e) (z_0 e) = dt * vL_bar e
  h_ind_pot     : ∀ e : Fin E, vL_bar e = coboundary G phi_bar e ∨ iL_bar e = 0
  h_iTx_edge    : ∀ e : Fin E,
    iTx_bar e = finSum T (fun t =>
      (if e = priEdge t then iTx1_bar t else 0) +
      (if e = secEdge t then iTx2_bar t else 0))
  h_vTx1_pot    : ∀ t : Fin T, vTx1_bar t = coboundary G phi_bar (priEdge t)
  h_vTx2_pot    : ∀ t : Fin T, vTx2_bar t = coboundary G phi_bar (secEdge t)
  h_tx1_step    : ∀ t : Fin T,
    Phi_tx1 t (iTx1_1 t) (iTx2_1 t) - Phi_tx1 t (iTx1_0 t) (iTx2_0 t) = dt * vTx1_bar t
  h_tx2_step    : ∀ t : Fin T,
    Phi_tx2 t (iTx1_1 t) (iTx2_1 t) - Phi_tx2 t (iTx1_0 t) (iTx2_0 t) = dt * vTx2_bar t
  h_tx_grad     : ∀ t : Fin T,
    iTx1_bar t * (Phi_tx1 t (iTx1_1 t) (iTx2_1 t) - Phi_tx1 t (iTx1_0 t) (iTx2_0 t)) +
    iTx2_bar t * (Phi_tx2 t (iTx1_1 t) (iTx2_1 t) - Phi_tx2 t (iTx1_0 t) (iTx2_0 t)) =
      U_tx t (iTx1_1 t) (iTx2_1 t) - U_tx t (iTx1_0 t) (iTx2_0 t)
  h_ohm_bar     : ∀ e : Fin E, iR_bar e = G_cond e * coboundary G phi_bar e
  h_diode_bar   : ∀ e : Fin E, iD_bar e = i_D e (coboundary G phi_bar e)
  h_channel_sum : ∀ e : Fin E,
    i_bar e = ((((iC_bar e + iR_bar e) + iD_bar e) + iL_bar e) + iTx_bar e) - iS_bar e
  h_continuity  : ∀ w : Fin V, divergence G i_bar w = 0
```

- **Mathematical Formulation**: $$\text{Graph } G = (V, E),\quad \operatorname{div}_G(\bar{\mathbf{i}}) = \mathbf{0},\quad \bar{\mathbf{i}} = \bar{\mathbf{i}}_C + \bar{\mathbf{i}}_R + \bar{\mathbf{i}}_D + \bar{\mathbf{i}}_L + \bar{\mathbf{i}}_{\mathrm{tx}} - \bar{\mathbf{i}}_S$$
- **Physical Role**: Complete discrete-time step witness coupling nonlinear ferroelectric/varactor capacitors (`NonlinearCapLaw`), Barkhausen hysteretic inductors (`Phi_L_hyst`, `U_L_hyst`, `q_hyst_step`), $T$ mutually coupled 2-port saturating transformers mapped onto graph edges via `priEdge, secEdge : Fin T → Fin E`, Ohmic resistors `G_cond`, Shockley p-n diodes `i_D`, and current sources `iS_bar` under purely local constitutive, Faraday, and KCL divergence laws (zero global energy postulates).

### `unifiedElectromagneticStored` (`def`, Lines 4413–4421)

```lean
def unifiedElectromagneticStored {E T : Nat}
    (U_C : Fin E → (F → F))
    (U_L_hyst : Fin E → (F → F → F))
    (U_tx : Fin T → (F → F → F))
    (vC iL z : Fin E → F)
    (iTx1 iTx2 : Fin T → F) : F :=
  (finSum E (fun e => U_C e (vC e)) +
   finSum E (fun e => U_L_hyst e (iL e) (z e))) +
  finSum T (fun t => U_tx t (iTx1 t) (iTx2 t))
```

- **Mathematical Formulation**: $$E_{\mathrm{stored}} = \left(\sum_{e \in E} U_{C,e}(v_{C,e}) + \sum_{e \in E} U_{L,\mathrm{hyst},e}(i_{L,e}, z_e)\right) + \sum_{t=0}^{T-1} U_{\mathrm{tx},t}(i_{\mathrm{tx1},t}, i_{\mathrm{tx2},t})$$
- **Physical Role**: Total reversible electromagnetic energy summed across all nonlinear capacitors, hysteretic single-winding inductors, and mutually coupled multi-winding saturating transformers.

### `unifiedStepJoule` (`def`, Lines 4423–4425)

```lean
def unifiedStepJoule {V E T : Nat} {G : CircuitGraph V E}
    (S : UnifiedElectromagneticStep (F := F) (T := T) G) : F :=
  S.dt * finSum E (fun e => S.G_cond e * sq (coboundary G S.phi_bar e))
```

- **Mathematical Formulation**: $$Q_{\mathrm{Joule}}(S) = \Delta t \sum_{e \in E} G_{\mathrm{cond},e} \left(\delta_G \bar{\phi}\right)_e^2$$
- **Physical Role**: Total step Ohmic conductor thermal dissipation across all resistive graph edges.

### `unifiedStepDiodeDiss` (`def`, Lines 4427–4429)

```lean
def unifiedStepDiodeDiss {V E T : Nat} {G : CircuitGraph V E}
    (S : UnifiedElectromagneticStep (F := F) (T := T) G) : F :=
  S.dt * finSum E (fun e => coboundary G S.phi_bar e * S.i_D e (coboundary G S.phi_bar e))
```

- **Mathematical Formulation**: $$Q_{\mathrm{Diode}}(S) = \Delta t \sum_{e \in E} \left(\delta_G \bar{\phi}\right)_e \, i_{D,e}\!\left((\delta_G \bar{\phi})_e\right)$$
- **Physical Role**: Total step non-equilibrium carrier recombination/transport dissipation across all Shockley drift-diffusion p-n diodes.

### `unifiedStepBarkhausen` (`def`, Lines 4431–4433)

```lean
def unifiedStepBarkhausen {V E T : Nat} {G : CircuitGraph V E}
    (S : UnifiedElectromagneticStep (F := F) (T := T) G) : F :=
  finSum E (fun e => S.q_hyst_step e)
```

- **Mathematical Formulation**: $$Q_{\mathrm{Barkhausen}}(S) = \sum_{e \in E} q_{\mathrm{hyst\_step},e}$$
- **Physical Role**: Total step rate-independent Barkhausen domain-wall pinning heat summed across all hysteretic magnetic branches.

### `unifiedStepSourceWork` (`def`, Lines 4435–4437)

```lean
def unifiedStepSourceWork {V E T : Nat} {G : CircuitGraph V E}
    (S : UnifiedElectromagneticStep (F := F) (T := T) G) : F :=
  S.dt * finSum E (fun e => coboundary G S.phi_bar e * S.iS_bar e)
```

- **Mathematical Formulation**: $$W_{\mathrm{Source}}(S) = \Delta t \sum_{e \in E} \left(\delta_G \bar{\phi}\right)_e \, \bar{i}_{S,e}$$
- **Physical Role**: Total step electrical work injected into the network by external current sources.



## Complete Theorem Reference (100% Coverage — 3/3 Theorems)

### `unified_tx_edge_to_port_power` (Lines 4279–4323)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 4279):
```lean
theorem unified_tx_edge_to_port_power {V E T : Nat}
    (G : CircuitGraph V E)
    (phi_bar : Fin V → F)
    (priEdge secEdge : Fin T → Fin E)
    (iTx1_bar iTx2_bar vTx1_bar vTx2_bar : Fin T → F)
    (iTx_bar : Fin E → F)
    (h_iTx_edge : ∀ e : Fin E,
      iTx_bar e = finSum T (fun t =>
        (if e = priEdge t then iTx1_bar t else 0) +
        (if e = secEdge t then iTx2_bar t else 0)))
    (h_vTx1_pot : ∀ t : Fin T, vTx1_bar t = coboundary G phi_bar (priEdge t))
    (h_vTx2_pot : ∀ t : Fin T, vTx2_bar t = coboundary G phi_bar (secEdge t)) :
    finSum E (fun e => coboundary G phi_bar e * iTx_bar e) =
      finSum T (fun t => vTx1_bar t * iTx1_bar t + vTx2_bar t * iTx2_bar t)
```

**Mathematical Formulation**:
$$\sum_{e=0}^{E-1} (\delta_G \bar{\phi})_e \, \bar{i}_{\mathrm{tx},e} = \sum_{t=0}^{T-1} \left(\bar{v}_{\mathrm{tx1},t} \, \bar{i}_{\mathrm{tx1},t} + \bar{v}_{\mathrm{tx2},t} \, \bar{i}_{\mathrm{tx2},t}\right)$$

**How It Is Proved**:
Establishes an index-flipping helper `h_flip_ite` showing $(\delta_G \bar{\phi})_e \cdot (\text{if } e = e_0 \text{ then } x \text{ else } 0) = (\text{if } e_0 = e \text{ then } (\delta_G \bar{\phi})_e \cdot x \text{ else } 0)$ using `mul_ite_zero` and decidable equality case analysis. Substitutes `h_iTx_edge` into the $E$-edge sum, distributes $(\delta_G \bar{\phi})_e$ inside the inner $T$-transformer sum via `mul_finSum`, applies discrete **Fubini double-sum commutation** (`finSum_comm E T _`) to swap $\sum_{e < E} \sum_{t < T}$ into $\sum_{t < T} \sum_{e < E}$, and collapses the Kronecker delta sums over `priEdge t` and `secEdge t` via `finSum_ite_eq`, finally substituting `← h_vTx1_pot` and `← h_vTx2_pot`.

**Physical & Engineering Implications**:
Bridges arbitrary graph topology (`Fin E`) to multi-port magnetic component physics (`Fin T`) without requiring disjoint port-edge assumptions: even if multiple transformer windings share edges or nodes in complex three-phase / polyphase autotransformer connections, Fubini cochain projection guarantees exact equivalence between graph-edge power and 2-port terminal power.

### `unified_electromagnetic_emergent_conservation` (Lines 4443–4571)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 4443):
```lean
theorem unified_electromagnetic_emergent_conservation {V E T : Nat} {G : CircuitGraph V E}
    (S : UnifiedElectromagneticStep (F := F) (T := T) G) :
    (((unifiedElectromagneticStored S.U_C S.U_L_hyst S.U_tx
         S.vC_1 S.iL_1 S.z_1 S.iTx1_1 S.iTx2_1 -
       unifiedElectromagneticStored S.U_C S.U_L_hyst S.U_tx
         S.vC_0 S.iL_0 S.z_0 S.iTx1_0 S.iTx2_0) +
      unifiedStepJoule S) +
     unifiedStepDiodeDiss S) +
    unifiedStepBarkhausen S = unifiedStepSourceWork S
```

**Mathematical Formulation**:
$$\left(\left(\left(E_{\mathrm{stored},1} - E_{\mathrm{stored},0}\right) + Q_{\mathrm{Joule}}(S)\right) + Q_{\mathrm{Diode}}(S)\right) + Q_{\mathrm{Barkhausen}}(S) = W_{\mathrm{Source}}(S)$$

**How It Is Proved**:
First derives discrete Tellegen/Hodge orthogonality $\Delta t \langle \delta_G \bar{\phi}, \bar{\mathbf{i}} \rangle = 0$ (`h_orth`) from `discrete_green_gauss` and KCL nodal continuity $\operatorname{div}_G \bar{\mathbf{i}} = \mathbf{0}$ (`S.h_continuity`). Next constructs three exact branch/port energy-work lifts: (1) `h_cap_diff` equates $\Delta U_C$ to $\sum_e \Delta t (\delta_G \bar{\phi})_e \bar{i}_{C,e}$ via `(S.h_cap_law e).secant_eq`; (2) `h_ind_diff` equates $\Delta U_{L,\mathrm{hyst}} + Q_{\mathrm{Barkhausen}}$ to $\sum_e \Delta t (\delta_G \bar{\phi})_e \bar{i}_{L,e}$ via `S.h_ind_work`, `S.h_ind_step`, and `cases S.h_ind_pot e`; (3) `h_tx_diff` equates $\sum_t \Delta U_{\mathrm{tx},t}$ to $\sum_e \Delta t (\delta_G \bar{\phi})_e \bar{i}_{\mathrm{tx},e}$ by combining `S.h_tx_grad`, Faraday steps `S.h_tx1_step`/`S.h_tx2_step`, and Fubini projection `unified_tx_edge_to_port_power`. Expanding `S.h_channel_sum` across `h_orth` (`h_zero_expand`) and reassociating the six energy/heat terms via a final `calc` block proves exact step energy balance.

**Physical & Engineering Implications**:
Proves the First Law of Thermodynamics as an **emergent theorem** of KCL, coboundary KVL, Faraday's law, and local secant/play constitutive laws across an arbitrary coupled power-electronic circuit containing ferroelectric varactors, Barkhausen hysteretic chokes, saturating multi-winding transformers, and Shockley diode rectifiers—eliminating artificial numerical energy creation at any step size $\Delta t$.

### `unified_electromagnetic_unconditional_decay` (Lines 4578–4623)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 4578):
```lean
theorem unified_electromagnetic_unconditional_decay {V E T : Nat} {G : CircuitGraph V E}
    (S : UnifiedElectromagneticStep (F := F) (T := T) G)
    (hdt : (0 : F) ≤ S.dt)
    (hG : ∀ e : Fin E, (0 : F) ≤ S.G_cond e)
    (hD : ∀ e : Fin E, IsDriftDiffusionDiode (S.i_D e))
    (hB : ∀ e : Fin E, (0 : F) ≤ S.q_hyst_step e)
    (h_no_src : ∀ e : Fin E, S.iS_bar e = 0) :
    unifiedElectromagneticStored S.U_C S.U_L_hyst S.U_tx
      S.vC_1 S.iL_1 S.z_1 S.iTx1_1 S.iTx2_1 -
    unifiedElectromagneticStored S.U_C S.U_L_hyst S.U_tx
      S.vC_0 S.iL_0 S.z_0 S.iTx1_0 S.iTx2_0 ≤ 0
```

**Mathematical Formulation**:
$$\Delta t \ge 0,\; G_{\mathrm{cond},e} \ge 0,\; \operatorname{IsDriftDiffusionDiode}(i_{D,e}),\; q_{\mathrm{hyst\_step},e} \ge 0,\; \bar{i}_{S,e} = 0 \implies E_{\mathrm{stored},1} - E_{\mathrm{stored},0} \le 0$$

**How It Is Proved**:
Evaluates `unifiedStepSourceWork S = 0` (`h_src0`) when all external sources vanish (`h_no_src`), chaining it with `unified_electromagnetic_emergent_conservation S` to obtain $\Delta E_{\mathrm{stored}} + ((Q_{\mathrm{Joule}} + Q_{\mathrm{Diode}}) + Q_{\mathrm{Barkhausen}}) = 0$ (`h_assoc`). Applies `eq_neg_of_add_eq_zero` to isolate $-\Delta E_{\mathrm{stored}} = (Q_{\mathrm{Joule}} + Q_{\mathrm{Diode}}) + Q_{\mathrm{Barkhausen}}$ (`h_neg`), proves each of the three dissipation channels is non-negative (`hJ_nn` via `sq_nonneg`, `hD_nn` via `diode_nonneg_power`, `hB_nn` via `finSum_nonneg E _ hB`), and concludes $\Delta E_{\mathrm{stored}} \le 0$ via `nonpos_of_neg_nonneg`.

**Physical & Engineering Implications**:
Establishes unconditional nonlinear Lyapunov stability (A-stability / L-stability in the discrete energy norm) for isolated switched-mode power converters and saturating magnetic networks: no stiff time-step restriction is required to prevent artificial oscillation or numerical blowup.

