# Module 4: Operational Graph Building Blocks & Emergent KCL / Faraday-Tellegen

## Visual Proof & Implication Series (Module 04)

### 1. Labeled Educational Infographic — Topological Cochains, Incidence Orthogonality & Emergent Tellegen Power Balance (Modules 1–5)
![Module 04 Educational Infographic](../../graphics/infographic_09_graph_topology_tellegen_m01_m05.jpg)

### 2. Three-Panel Quantitative Step-by-Step Proof & Implication Storyboard
![Module 04 3-Panel Visual Proof Storyboard](../../graphics/proof_series_m04.png)

### 3. Physical Domain & Hardware Architecture Plate
![Module 04 Physical Architecture Plate](../../graphics/m01_05_cochain_tellegen_orthogonality.jpg)

> **Lean 4.15.0 Module Source**: [`lean/modules/Module_04_Operational_Graph_Building_Blocks_Emergent_KCL_F.lean`](../../lean/modules/Module_04_Operational_Graph_Building_Blocks_Emergent_KCL_F.lean) (125 lines, **8 machine-verified theorems**, `0 sorryAx`, `0 Classical.choice`)


![3D Cochain & Yee Duality](../../graphics/fig_02_maxwell_yee_cochain_lattice.jpg)

- **Source File**: `axiomatic_circuits.lean` (Lines `933–1057`)
- **Namespace / Section**: `AxiomaticCircuits` / `section EmergentGraphLaws`
- **Dependencies**: Modules 1–2 (`OrderedField F`, `finSum`, `finSum_comm`, `finSum_ite_eq`, `dot`)
- **Declarations**: `1` structure (`CircuitGraph`), `2` cochain operators (`divergence`, `coboundary`), and **`8` machine-verified theorems** (100% documented below)

## Big Picture & Intuitive Visual Walkthrough

Every textbook on electrical engineering opens on page 1 by declaring **Kirchhoff's Current Law (KCL)**, **Kirchhoff's Voltage Law (KVL)**, and **Tellegen's Theorem** as untouchable foundational axioms of lumped circuits. Yet in the laboratory—whether inside an high-$di/dt$ GaN power stage, an RF induction loop, or two unequally charged capacitors switched together—**naive KVL ($\sum_{\text{loop}} v_e = 0$) is experimentally false!** Around any closed wire loop threading time-varying magnetic flux $\dot{\Phi}$, Faraday's 1831 law dictates $\oint \mathbf{E} \cdot d\boldsymbol{\ell} = -\dot{\Phi} \neq 0$.

**Module 4 replaces textbook circuit postulates with exact 1D cellular cochain projection** on any arbitrary directed multigraph `CircuitGraph V E` (with $V$ nodes and $E$ oriented branches, including self-loops and parallel branches):
1. **Boundary Operator (`divergence G i v`, $\partial_1$)**: Sums all branch currents $i_e$ leaving node $v$ (`G.src e = v`) minus all branch currents entering node $v$ (`G.dst e = v`).
2. **Coboundary Operator (`coboundary G phi e`, $d^0$)**: Computes the conservative scalar potential drop $\phi_{\mathrm{src}(e)} - \phi_{\mathrm{dst}(e)}$ across branch $e$.

Using **only** Module 2's double-sum Fubini swap (`finSum_comm`) and Kronecker delta collapse (`finSum_ite_eq`)—with **zero** energy postulates, **zero** virtual work assumptions, and **zero** matrix inversions—Module 4 machine-proves:
- **Global Charge Conservation (`emergent_global_charge_conservation`)**: Because every directed branch leaves one node and enters one node, $\sum_{v=0}^{V-1} \operatorname{div}_G(i)(v) = 0$ identically (`finSum_divergence_zero`), forcing total network charge rate $\sum_v \dot{q}_v = 0$.
- **Emergent KCL (`emergent_kcl`)**: Combining local inflow accounting $\dot{q}_v = -\operatorname{div}_G(i)(v)$ with Gauss conductor charge neutrality ($\dot{q}_v = 0$ inside lump-free junctions) yields $\operatorname{div}_G(i)(v) = 0$.
- **Discrete Green–Gauss Adjoint Identity (`discrete_green_gauss`)**: The coboundary $d^0$ and boundary $\partial_1$ are exact formal adjoints:
  $$\langle d^0 \phi, i \rangle_E = \langle \phi, \partial_1 i \rangle_V$$
- **Emergent Faraday–Tellegen Identity (`emergent_faraday_tellegen`) & Refutation of Naive KVL (`emergent_faraday_loop_law`)**: Under exact Helmholtz–Faraday edge decomposition $v_e = (\phi_{\mathrm{src}(e)} - \phi_{\mathrm{dst}(e)}) - \dot{\Phi}_e$, any divergence-free current or cycle $c$ ($\partial_1 c = 0$) satisfies $\langle v, c \rangle_E + \langle \dot{\Phi}, c \rangle_E = 0$, i.e. $\langle v, c \rangle_E = -\langle \dot{\Phi}, c \rangle_E$. Naive KVL ($\langle v, c \rangle_E = 0$) fails whenever magnetic flux links the cycle!

```mermaid
flowchart TD
    A["CircuitGraph V E: src, dst : Fin E -> Fin V (L935)"] --> B["1-Chain Boundary: divergence G i v (L939)"]
    A --> C["0-Cochain Coboundary: coboundary G phi e = phi(src e) - phi(dst e) (L943)"]
    B --> D["finSum_comm + finSum_ite_eq => finSum_divergence_zero (L965)"]
    D --> E["emergent_global_charge_conservation: sum_v dq_node(v) = 0 (L981)"]
    B --> F["Local Continuity + Gauss Neutrality (dq_node = 0) => emergent_kcl (L992)"]
    B --> G["finSum_comm + finSum_ite_eq + mul_ite_zero => discrete_green_gauss (L1001)"]
    C --> G
    G --> H["Helmholtz-Faraday Edge Law: v_e = (d0 phi)_e - dPhi_e"]
    F --> H
    H --> I["emergent_faraday_tellegen: dot v i + dot dPhi i = 0 (L1031)"]
    I --> J["emergent_faraday_loop_law: dot v c = -dot dPhi c (Refutes Naive KVL! L1047)"]
```

## Foundational Rigor: What Is NOT Assumed vs. Root Axioms Used

### Textbook Laws Explicitly NOT Assumed
1. **Kirchhoff's Voltage Law (KVL) Is NOT Assumed—It Is Refuted for Time-Varying Flux**: `emergent_faraday_loop_law` proves $\langle v, c \rangle = -\langle \dot{\Phi}, c \rangle$, reducing to $\langle v, c \rangle = 0$ *only* in the electroquasistatic special case $\langle \dot{\Phi}, c \rangle = 0$.
2. **Kirchhoff's Current Law (KCL) Is NOT Assumed as a Primitive**: Node divergence vanishing (`emergent_kcl`) is derived from local continuity (`dq_node v = -divergence G i v`, projected from Module 3's `root_continuity_from_ampere_gauss`) plus Gauss interior conductor neutrality (`dq_node v = 0`).
3. **Tellegen's Theorem & Virtual Work Are NOT Assumed**: Textbooks often postulate $\langle v, i \rangle = 0$ from KVL + KCL. Here, `discrete_green_gauss` and `emergent_faraday_tellegen` are proved purely from `finSum_comm` and `finSum_ite_eq`—revealing the exact magnetic flux term $+\langle \dot{\Phi}, i \rangle$ missing from naive Tellegen formulations!
4. **No Energy Conservation, Lagrangians, Hamiltonians, or Simple-Graph Restrictions**: `CircuitGraph V E` imposes zero restrictions against parallel multi-edges (essential for parallel $R$-$L$-$C$ branches) or self-loops.

### Root Definitions & Hypotheses Used
- **`CircuitGraph V E` (Lines `935–937`)**: Any directed multigraph specified by endpoint maps `src : Fin E → Fin V` and `dst : Fin E → Fin V`.
- **`divergence` & `coboundary` (Lines `939–945`)**: Incidence-weighted finite sums over `OrderedField F`.
- **Faraday Helmholtz Edge Decomposition**: $v_e = (\phi_{\mathrm{src}(e)} - \phi_{\mathrm{dst}(e)}) - \dot{\Phi}_e$, coming directly from integrating $\mathbf{E} = -\nabla \phi - \partial_t \mathbf{A}$ along branch curve $e$.

## Core Graph Structure and Cochain Operators (Lines `935–945`)

```lean
structure CircuitGraph (V E : Nat) where
  src : Fin E → Fin V
  dst : Fin E → Fin V

def divergence {F : Type u} [OrderedField F] {V E : Nat}
    (G : CircuitGraph V E) (i : Fin E → F) (v : Fin V) : F :=
  finSum E (fun e => (if G.src e = v then i e else 0) - (if G.dst e = v then i e else 0))

def coboundary {F : Type u} [OrderedField F] {V E : Nat}
    (G : CircuitGraph V E) (phi : Fin V → F) (e : Fin E) : F :=
  phi (G.src e) - phi (G.dst e)
```

In algebraic-topological notation, `divergence G` is the 1-boundary operator $\partial_1 : C_1(G; \mathbb{F}) \to C_0(G; \mathbb{F})$:
$$(\partial_1 i)(v) = \sum_{e=0}^{E-1} \left(\delta_{\mathrm{src}(e), v}\, i_e - \delta_{\mathrm{dst}(e), v}\, i_e\right)$$
and `coboundary G` is the 0-coboundary (discrete gradient) operator $d^0 : C^0(G; \mathbb{F}) \to C^1(G; \mathbb{F})$:
$$(d^0 \phi)(e) = \phi(\mathrm{src}(e)) - \phi(\mathrm{dst}(e))$$

## Complete Theorem Reference (100% Coverage: All 8 Theorems)

### 1. `dot_sub_left` (Line 951)
```lean
theorem dot_sub_left {n : Nat} (x y z : Fin n → F) :
    dot (fun k => x k - y k) z = dot x z - dot y z
```
- **Mathematical Statement**: $\forall x, y, z \in \mathbb{F}^n,\quad \langle x - y, z \rangle = \langle x, z \rangle - \langle y, z \rangle$.
- **How It Is Proved**: Unfolds `dot`, rewrites the summand $(x_k - y_k) z_k = x_k z_k - y_k z_k$ pointwise via `finSum_congr` and Module 1's `sub_mul`, then splits the sum of differences via Module 2's `finSum_sub`.
- **Physical & Engineering Implications**: Separates conservative electrostatic drop $(d^0 \phi)_e$ from non-conservative inductive electromotive force $\dot{\Phi}_e$ when pairing total branch electric field drop $v_e = (d^0 \phi)_e - \dot{\Phi}_e$ against branch current $i_e$ in `emergent_faraday_tellegen`.

### 2. `dot_zero_right` (Line 958)
```lean
theorem dot_zero_right {n : Nat} (x y : Fin n → F) (hy : ∀ k, y k = 0) :
    dot x y = 0
```
- **Mathematical Statement**: $\forall x, y \in \mathbb{F}^n,\quad (\forall k,\; y_k = 0) \implies \langle x, y \rangle = 0$.
- **How It Is Proved**: Unfolds `dot`, rewrites every summand $x_k \cdot y_k = x_k \cdot 0 = 0$ via `finSum_congr`, `hy k`, and `mul_zero`, and collapses the zero sum via `finSum_zero n`.
- **Physical & Engineering Implications**: Annihilates the node pairing $\langle \phi, \partial_1 i \rangle_V = 0$ whenever node charge divergence vanishes ($\partial_1 i = 0$), independent of the arbitrary gauge or waveform of node potentials $\phi_v$.

### 3. `finSum_divergence_zero` (Line 965)
```lean
theorem finSum_divergence_zero {V E : Nat} (G : CircuitGraph V E) (i : Fin E → F) :
    finSum V (divergence G i) = 0
```
- **Mathematical Statement**:
  $$\forall G : \operatorname{CircuitGraph}(V, E),\;\forall i \in \mathbb{F}^E,\quad \sum_{v=0}^{V-1} (\partial_1 i)(v) = 0$$
- **How It Is Proved**:
  1. Unfolds `divergence` into the $V \times E$ double sum $\sum_{v=0}^{V-1} \sum_{e=0}^{E-1} (\delta_{\mathrm{src}(e), v}\, i_e - \delta_{\mathrm{dst}(e), v}\, i_e)$.
  2. Applies the Fubini double-sum swap `finSum_comm V E` to sum over nodes $v$ inside each fixed edge $e$.
  3. Inside each edge $e$, splits the difference via `finSum_sub`, collapses $\sum_v \delta_{\mathrm{src}(e), v}\, i_e = i_e$ and $\sum_v \delta_{\mathrm{dst}(e), v}\, i_e = i_e$ via `finSum_ite_eq V (G.src e)` and `finSum_ite_eq V (G.dst e)`, cancels $i_e - i_e = 0$ via `sub_self`, and finishes with `finSum_zero E`.
- **Physical & Engineering Implications**: Expresses the **discrete divergence theorem on closed graphs**: because every wire has both a start node and an end node within $V$, internal currents can only *redistribute* charge among nodes, never create or destroy net global charge. In MNA linear algebra, this also explains why the ungrounded $V \times V$ nodal admittance matrix has row sum identically zero (requiring one datum/ground reference node).

### 4. `emergent_global_charge_conservation` (Line 981)
```lean
theorem emergent_global_charge_conservation {V E : Nat}
    (G : CircuitGraph V E) (i : Fin E → F) (dq_node : Fin V → F)
    (h_local_continuity : ∀ v : Fin V, dq_node v = -(divergence G i v)) :
    finSum V dq_node = 0
```
- **Mathematical Statement**:
  $$\left(\forall v \in \operatorname{Fin}(V),\; \dot{q}_{\mathrm{node}}(v) = -(\partial_1 i)(v)\right) \implies \sum_{v=0}^{V-1} \dot{q}_{\mathrm{node}}(v) = 0$$
- **How It Is Proved**: Substitutes `h_local_continuity` under `finSum V` via `finSum_congr`, pulls out the minus sign via `finSum_neg V`, rewrites `finSum V (divergence G i) = 0` via `finSum_divergence_zero`, and finishes with `neg_zero`.
- **Physical & Engineering Implications**: Proves that **global charge conservation across an entire integrated circuit or multi-cell battery pack is an automatic consequence of local charge accounting at each node**, holding even when nodes accumulate nonzero net space charge ($\dot{q}_{\mathrm{node}}(v) \neq 0$).

### 5. `emergent_kcl` (Line 992)
```lean
theorem emergent_kcl {V E : Nat}
    (G : CircuitGraph V E) (i : Fin E → F) (dq_node : Fin V → F)
    (h_local_continuity : ∀ v : Fin V, dq_node v = -(divergence G i v))
    (h_gauss_neutrality : ∀ v : Fin V, dq_node v = 0) :
    ∀ v : Fin V, divergence G i v = 0
```
- **Mathematical Statement**:
  $$\left(\forall v,\; \dot{q}_{\mathrm{node}}(v) = -(\partial_1 i)(v) \;\land\; \dot{q}_{\mathrm{node}}(v) = 0\right) \implies \forall v \in \operatorname{Fin}(V),\quad (\partial_1 i)(v) = 0$$
- **How It Is Proved**: Chains `(h_local_continuity v).symm.trans (h_gauss_neutrality v)` to obtain `-(divergence G i v) = 0`, and applies Module 1's `eq_zero_of_neg_eq_zero`.
- **Physical & Engineering Implications**: Clarifies **precisely when and why KCL holds in physical hardware**: at any interior conducting junction where displacement flux $\dot{\mathbf{D}}$ has already been assigned to explicit capacitor branches (so residual free-charge accumulation on the idealized junction volume is $\dot{q}_{\mathrm{node}}(v) = 0$ by Gauss's law), net branch current divergence must vanish identically!

### 6. `discrete_green_gauss` (Line 1001)
```lean
theorem discrete_green_gauss {V E : Nat}
    (G : CircuitGraph V E) (phi : Fin V → F) (i : Fin E → F) :
    dot (coboundary G phi) i = dot phi (divergence G i)
```
- **Mathematical Statement**:
  $$\forall \phi \in \mathbb{F}^V,\;\forall i \in \mathbb{F}^E,\quad \langle d^0 \phi, i \rangle_E = \sum_{e=0}^{E-1} \big(\phi_{\mathrm{src}(e)} - \phi_{\mathrm{dst}(e)}\big) i_e = \sum_{v=0}^{V-1} \phi_v (\partial_1 i)_v = \langle \phi, \partial_1 i \rangle_V$$
- **How It Is Proved**:
  1. Starts from the RHS `dot phi (divergence G i)` (via `apply Eq.symm`) and pushes each scalar potential `phi v` inside the inner `finSum E` via `mul_finSum E (phi v)`.
  2. Distributes `phi v` across the incidence difference via `mul_sub` and slides `phi v` inside both Kronecker `if`-gates using Module 1's `mul_ite_zero` (`phi v * (if G.src e = v then i e else 0) = if G.src e = v then phi v * i e else 0`).
  3. Transposes the $V \times E$ sum into an $E \times V$ sum via `finSum_comm V E`.
  4. For each edge $e$, splits the inner node sum via `finSum_sub`, collapses the source and destination node sums via `finSum_ite_eq V (G.src e)` and `finSum_ite_eq V (G.dst e)` to obtain $\phi_{\mathrm{src}(e)} i_e - \phi_{\mathrm{dst}(e)} i_e$, and factors `← sub_mul` into $(\phi_{\mathrm{src}(e)} - \phi_{\mathrm{dst}(e)}) i_e = (d^0 \phi)_e i_e$.
- **Physical & Engineering Implications**: **The master adjointness theorem of discrete circuit topology ($B^T$ vs. $B$).** In matrix textbooks, this is written $(B^T \phi)^T i = \phi^T (B i)$ using matrix transposition. Here it is proved directly on graph primitives without matrices, serving as the single structural engine behind Module 5's `emergent_network_power_balance`, Module 7's implicit midpoint conservation, Module 21/28's Fourier thermal entropy production, Module 27's Lorentz–Tellegen reciprocity, and Module 48's 16-domain master conservation theorem!

### 7. `emergent_faraday_tellegen` (Line 1031)
```lean
theorem emergent_faraday_tellegen {V E : Nat}
    (G : CircuitGraph V E) (phi : Fin V → F) (v dPhi i : Fin E → F)
    (h_div : ∀ w : Fin V, divergence G i w = 0)
    (h_faraday : ∀ e : Fin E, v e = coboundary G phi e - dPhi e) :
    dot v i + dot dPhi i = 0
```
- **Mathematical Statement**:
  $$\left(\partial_1 i = 0 \;\land\; v = d^0 \phi - \dot{\Phi}\right) \implies \langle v, i \rangle_E + \langle \dot{\Phi}, i \rangle_E = 0$$
- **How It Is Proved**:
  1. Rewrites `dot v i` via `finSum_congr` and `h_faraday` into `dot (fun e => coboundary G phi e - dPhi e) i`.
  2. Splits `dot (d0 phi - dPhi) i = dot (d0 phi) i - dot dPhi i` via `dot_sub_left`.
  3. Cancels `(dot (d0 phi) i - dot dPhi i) + dot dPhi i = dot (d0 phi) i` via Module 1's `sub_add_cancel`.
  4. Applies `discrete_green_gauss G phi i` to transform `dot (coboundary G phi) i` into `dot phi (divergence G i)`, which vanishes by `dot_zero_right` and `h_div`.
- **Physical & Engineering Implications**: **Generalizes Tellegen's Theorem to full electrodynamic Faraday induction.** Classical Tellegen's theorem ($\langle v, i \rangle = 0$) fails if $v_e$ denotes the physical electric field integral $\int_e \mathbf{E}\cdot d\boldsymbol{\ell}$ across branches linked by external/mutual magnetic flux $\dot{\Phi}_e$. `emergent_faraday_tellegen` restores exactness by showing that total electric branch work $\langle v, i \rangle$ plus magnetic induction power $\langle \dot{\Phi}, i \rangle$ sums identically to zero—explaining how wireless inductive power transfer, transformers, and betatron loops inject power without breaking Maxwell's equations!

### 8. `emergent_faraday_loop_law` (Line 1047)
```lean
theorem emergent_faraday_loop_law {V E : Nat}
    (G : CircuitGraph V E) (phi : Fin V → F) (v dPhi c : Fin E → F)
    (h_cycle : ∀ w : Fin V, divergence G c w = 0)
    (h_faraday : ∀ e : Fin E, v e = coboundary G phi e - dPhi e) :
    dot v c = -(dot dPhi c)
```
- **Mathematical Statement**: For any closed cycle 1-chain $c \in \mathbb{F}^E$ satisfying $\partial_1 c = 0$:
  $$\langle v, c \rangle_E = -\langle \dot{\Phi}, c \rangle_E$$
- **How It Is Proved**: Specializes `emergent_faraday_tellegen G phi v dPhi c h_cycle h_faraday` to obtain `dot v c + dot dPhi c = 0`, commutes to `dot dPhi c + dot v c = 0` via `add_comm`, and isolates `dot v c = -(dot dPhi c)` via `eq_neg_of_add_eq_zero`.
- **Physical & Engineering Implications**: **Formal refutation of naive textbook KVL.** Around any closed loop $c$ ($\partial_1 c = 0$), the oriented sum of branch electric voltage drops $\langle v, c \rangle$ is **not** zero whenever net magnetic flux linkage rate $\langle \dot{\Phi}, c \rangle \neq 0$ (as proved by Walter Lewin's famous two-voltmeter induction-ring experiment and in high-speed PCB ground-bounce loops). Naive KVL is revealed to be an approximation valid only when $\langle \dot{\Phi}, c \rangle = 0$, whereas Faraday's cycle law $\langle v, c \rangle = -\langle \dot{\Phi}, c \rangle$ is exact across all frequencies and loop geometries.