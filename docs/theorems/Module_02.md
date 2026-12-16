# Module 2: Finite Indexing, Double-Sum Fubini Swap, Positivity, & Kronecker Collapse

## Visual Proof & Implication Series (Module 02)

### 1. Labeled Educational Infographic — Topological Cochains, Incidence Orthogonality & Emergent Tellegen Power Balance (Modules 1–5)
![Module 02 Educational Infographic](../../graphics/infographic_09_graph_topology_tellegen_m01_m05.jpg)

### 2. Three-Panel Quantitative Step-by-Step Proof & Implication Storyboard
![Module 02 3-Panel Visual Proof Storyboard](../../graphics/proof_series_m02.png)

### 3. Physical Domain & Hardware Architecture Plate
![Module 02 Physical Architecture Plate](../../graphics/m01_05_cochain_tellegen_orthogonality.jpg)

> **Lean 4.15.0 Module Source**: [`lean/modules/Module_02_Finite_Indexing_Double_Sum_Fubini_Swap_Positivit.lean`](../../lean/modules/Module_02_Finite_Indexing_Double_Sum_Fubini_Swap_Positivit.lean) (185 lines, **16 machine-verified theorems**, `0 sorryAx`, `0 Classical.choice`)


![3D Cochain & Yee Duality](../../graphics/fig_02_maxwell_yee_cochain_lattice.jpg)

- **Source File**: `axiomatic_circuits.lean` (Lines `546–730`)
- **Namespace / Section**: `AxiomaticCircuits` / `section FiniteSums`
- **Dependencies**: Module 1 (`OrderedField F`) + Stock Lean `4.15.0` `Init` core (`Nat`, `Fin`)
- **Declarations**: `4` definitions (`castSuccFin`, `lastFin`, `finSum`, `dot`) and **`16` machine-verified theorems** (100% documented below)

## Big Picture & Intuitive Visual Walkthrough

How do local laws inside individual 3D electromagnetic cells or individual circuit wires assemble into global network laws like Kirchhoff's Current Law, Green–Gauss integration by parts, Tellegen's orthogonality, and Poynting energy conservation?

In continuum vector calculus, physicists invoke Stokes' theorem and integration by parts ($\int_\Omega \nabla \phi \cdot \mathbf{J}\,dV = -\int_\Omega \phi (\nabla \cdot \mathbf{J})\,dV + \text{boundary}$), often glossing over regularity conditions, infinite-dimensional measure theory, and topological boundary terms. On any finite cellular mesh or circuit graph—with $N_0$ nodes (0-cells), $N_1$ edges (1-cells), and $N_2$ faces/volumes (2-cells/3-cells)—**integration by parts is nothing more and nothing less than swapping the order of a finite double sum and collapsing a Kronecker delta!**

Imagine a rectangular accounting ledger whose rows are the $V$ nodes of a circuit and whose columns are the $E$ branches:
1. **Row-first summation** adds up all branch currents entering or leaving each node $v$, weighted by that node's scalar potential $\phi_v$.
2. **Column-first summation** (`finSum_comm`, Line `677`) flips the summation order so we visit each branch $e$ once, scanning across all nodes $v$ to find where branch $e$ starts (`G.src e = v`) and where it ends (`G.dst e = v`).
3. **Kronecker delta collapse** (`finSum_ite_eq`, Line `688`) collapses $\sum_{v=0}^{V-1} \mathbf{1}_{v_0 = v}\, g(v) = g(v_0)$, turning the node scan for edge $e$ directly into $(\phi_{\mathrm{src}(e)} - \phi_{\mathrm{dst}(e)}) i_e$!
4. **Witnessed strict positivity** (`finSum_pos_of_pos_at`, Line `656`) proves that if every cell in a 3D mesh has non-negative energy density ($f_k \ge 0$) and *even a single cell* $i_0$ has strictly positive field energy ($f_{i_0} > 0$), then the total integrated loop inductance or dissipated energy over the whole mesh is strictly positive ($\sum_k f_k > 0$).

Module 2 builds this entire finite cochain integration engine from scratch over `Fin n`, without importing `Finset`, `BigOperators`, or `Matrix` from external libraries.

```mermaid
flowchart TD
    A["Bounded Index Primitives: Fin n, castSuccFin, lastFin (L548-L585)"] --> B["Recursive Cochain Integrator: finSum n f & Inner Product dot x y (L586-L589, L728)"]
    B --> C["Linearity & Sign Operators: finSum_congr, finSum_zero, finSum_add, finSum_sub, finSum_neg, mul_finSum (L594-L645)"]
    B --> D["Global Positivity & Single-Cell Witness: finSum_nonneg & finSum_pos_of_pos_at (L646-L676)"]
    A --> D
    C --> E["Discrete Fubini Double-Sum Swap: finSum_comm (L677-L686)"]
    A --> F["Kronecker Delta Incidence Collapse: finSum_ite_eq (L688-L725)"]
    C --> F
    E --> G["Downstream Discrete Green-Gauss, Tellegen, KCL & 3D Yee Cohomology (Modules 3-60)"]
    F --> G
    D --> H["Downstream Strict Loop Inductance Positivity L_mag > 0 (Module 3)"]
```

## Foundational Rigor: What Is NOT Assumed vs. Root Axioms Used

### Textbook & Library Assumptions Explicitly Excluded
1. **No Measure Theory, Infinite Series, or Improper Integrals**: All spatial cell complexes and circuit graphs have finite, explicit cardinalities $n, m \in \mathbb{N}$, eliminating convergence hypotheses and boundary pathology.
2. **No Assumed Tellegen Postulate, Virtual Work Principle, or Energy Conservation**: `finSum_comm` and `finSum_ite_eq` are purely combinatorial theorems about finite sums over an `OrderedField F`. Tellegen's theorem is *not* assumed here—it will *emerge* in Module 4 by combining `finSum_comm` and `finSum_ite_eq`.
3. **No Assumed KVL, KCL, Lagrangians, Hamiltonians, or Postulated `L > 0`**: Module 2 makes zero physical assumptions; it provides the exact discrete exterior-calculus machinery (`dot`, `finSum_pos_of_pos_at`, `finSum_comm`) that Modules 3–6 use to derive physical laws from experimental field equations.
4. **No External `Mathlib` `BigOperators` or `Omega` Arithmetic**: Even elementary `Nat` bounds (`not_lt_self`, `lt_or_eq_of_lt_succ`) are proved directly by structural induction on `Nat.le` from Lean 4's `Init` kernel.

### Root Mathematical Foundations Used
- Inductive Peano naturals `Nat` and dependent bounded index type `Fin n` (`⟨val, isLt⟩` with `val < n`) from Lean 4 `Init`.
- `OrderedField F` arithmetic and order theorems from Module 1 (`add_add_add_comm`, `sub_add_sub_comm`, `add_nonneg`, `add_pos_of_pos_of_nonneg`, `add_pos_of_nonneg_of_pos`).

## Core Index & Cochain Summation Definitions (Lines `548–589`, `728–729`)

```lean
def castSuccFin {n : Nat} (i : Fin n) : Fin (n + 1) :=
  ⟨i.val, Nat.le.step i.isLt⟩

def lastFin (n : Nat) : Fin (n + 1) :=
  ⟨n, Nat.le.refl⟩

def finSum {F : Type u} [OrderedField F] : (n : Nat) → (Fin n → F) → F
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f (castSuccFin i)) + f (lastFin n)

def dot {F : Type u} [OrderedField F] {n : Nat} (x y : Fin n → F) : F :=
  finSum n (fun k => x k * y k)
```

- **`castSuccFin` (Line `548`) & `lastFin` (Line `551`)**: Decompose `Fin (n + 1)` cleanly into its $n$-element prefix $\{0, \dots, n-1\}$ embedded via `castSuccFin` and its final element $n$ represented by `lastFin n`.
- **`finSum` (Line `586`)**: Structural recursion computing $\sum_{k=0}^{n-1} f(k) \in \mathbb{F}$ by peeling off `lastFin n` at each inductive step.
- **`dot` (Line `728`)**: Canonical $k$-chain / $k$-cochain Euclidean pairing $\langle x, y \rangle = \sum_{k=0}^{n-1} x_k y_k$, used across the suite to pair magnetic field $H$ with magnetic flux rate $\dot{B}$, electric field $E$ with current density $J$, and edge voltage $v$ with edge current $i$.

## Complete Theorem Reference (100% Coverage: All 16 Theorems)

### 1. `fin_eq_of_val_eq` (Line 554)
```lean
theorem fin_eq_of_val_eq {n : Nat} {i j : Fin n} (h : i.val = j.val) : i = j
```
- **Mathematical Statement**: For $i, j \in \{0, \dots, n-1\}$, $\operatorname{val}(i) = \operatorname{val}(j) \implies i = j$.
- **How It Is Proved**: Destructures both dependent pairs `i = ⟨iv, _⟩` and `j = ⟨jv, _⟩`, eliminates `h : iv = jv` via `cases h`, and closes by proof irrelevance of `Nat.lt` (`rfl`).
- **Physical & Engineering Implications**: Ensures unique topological identity of circuit nodes, branches, and 3D Yee mesh cells from their integer coordinates—crucial when matching an incident vertex `v0` against `castSuccFin w` or `lastFin n`.

### 2. `le_of_succ_le` (Line 562)
```lean
theorem le_of_succ_le {a b : Nat} (h : Nat.le (Nat.succ a) b) : Nat.le a b
```
- **Mathematical Statement**: $\forall a, b \in \mathbb{N},\quad a + 1 \le b \implies a \le b$.
- **How It Is Proved**: Structural induction on the `Nat.le` witness `h`: the `refl` base ($b = a + 1$) returns `Nat.le.step Nat.le.refl` ($a \le a + 1$), and the `step` case wraps the inductive hypothesis `ih` in `Nat.le.step ih`.
- **Physical & Engineering Implications**: Provides self-contained `Init`-only natural-number monotonicity to peel successor bounds when indexing hierarchical meshes and subgraphs.

### 3. `pred_le_pred` (Line 567)
```lean
theorem pred_le_pred {a b : Nat} (h : Nat.le (Nat.succ a) (Nat.succ b)) : Nat.le a b
```
- **Mathematical Statement**: $\forall a, b \in \mathbb{N},\quad a + 1 \le b + 1 \implies a \le b$.
- **How It Is Proved**: Case-splits on `h : Nat.le (a + 1) (b + 1)`: `refl` yields `Nat.le.refl`, while `step hm` (where `a + 1 ≤ b`) invokes `le_of_succ_le hm`.
- **Physical & Engineering Implications**: Strips successor offsets from strict inequalities (`a < b` is `a + 1 ≤ b` in Lean 4 `Init`), enabling clean inductive descent over finite node/edge index sets.

### 4. `not_lt_self` (Line 572)
```lean
theorem not_lt_self : ∀ (n : Nat), ¬(n < n)
```
- **Mathematical Statement**: $\forall n \in \mathbb{N},\quad \neg(n < n)$.
- **How It Is Proved**: Structural recursion on `n`: for `0`, `0 < 0` (`1 ≤ 0`) has no constructors (`by cases h`); for `n + 1`, reduces `(n + 1) < (n + 1)` via `pred_le_pred` to `n < n` and invokes `not_lt_self n`.
- **Physical & Engineering Implications**: Guarantees irreflexivity of discrete mesh indices so a prefix cell index $i < n$ can never collide with the newly appended boundary index $n$ (`lastFin n`).

### 5. `nat_ne_of_lt` (Line 576)
```lean
theorem nat_ne_of_lt {a b : Nat} (h : a < b) : a ≠ b
```
- **Mathematical Statement**: $\forall a, b \in \mathbb{N},\quad a < b \implies a \neq b$.
- **How It Is Proved**: Introduces `heq : a = b`, substitutes `subst heq`, and derives `False` from `not_lt_self a h`.
- **Physical & Engineering Implications**: Separates interior prefix nodes/edges (`val < n`) from boundary element `lastFin n` (`val = n`) during Kronecker incidence collapse (`finSum_ite_eq`, Lines `698` and `722`).

### 6. `lt_or_eq_of_lt_succ` (Line 581)
```lean
theorem lt_or_eq_of_lt_succ {k n : Nat} (h : k < n + 1) : k < n ∨ k = n
```
- **Mathematical Statement**: $\forall k, n \in \mathbb{N},\quad k < n + 1 \implies (k < n \lor k = n)$.
- **How It Is Proved**: Case-splits directly on `h : Nat.le (k + 1) (n + 1)`: `refl` gives `k = n` (`Or.inr rfl`), and `step h'` (`k + 1 ≤ n`, i.e. `k < n`) gives `Or.inl h'`.
- **Physical & Engineering Implications**: Powers index-space dichotomy across `Fin (n + 1)`: every witness cell $f_0$ (in `finSum_pos_of_pos_at`) or target node $v_0$ (in `finSum_ite_eq`) either lies in the $n$-cell prefix or *is* the final cell `lastFin n`.

### 7. `finSum_congr` (Line 594)
```lean
theorem finSum_congr {n : Nat} {f g : Fin n → F} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g
```
- **Mathematical Statement**: $\left(\forall i \in \operatorname{Fin}(n),\; f(i) = g(i)\right) \implies \sum_{i=0}^{n-1} f(i) = \sum_{i=0}^{n-1} g(i)$.
- **How It Is Proved**: Induction on `n`: trivial (`rfl`) at `0`, and at `n + 1` rewrites the prefix sum via the inductive hypothesis `ih (fun i => h (castSuccFin i))` and the tail term via `h (lastFin n)`.
- **Physical & Engineering Implications**: Allows substituting pointwise physical constitutive laws—such as Faraday's law $\operatorname{curl} E_f = -\dot{B}_f$, Ampère's law $\operatorname{curl}^* H_e = J_e + \dot{D}_e$, and Ohm's law $i_{R,e} = G_e v_{C,e}$—directly under global mesh and network summations!

### 8. `finSum_zero` (Line 603)
```lean
theorem finSum_zero : ∀ (n : Nat), finSum n (fun _ => (0 : F)) = 0
```
- **Mathematical Statement**: $\forall n \in \mathbb{N},\quad \sum_{i=0}^{n-1} 0 = 0$.
- **How It Is Proved**: Structural recursion on `n`: `rfl` at `0`, and at `n + 1` rewrites `finSum n (fun _ => 0) + 0 = 0 + 0 = 0` via `finSum_zero n` and `add_zero`.
- **Physical & Engineering Implications**: Proves that summing local pairwise-cancelled quantities (like $\operatorname{src} - \operatorname{dst}$ edge incidence in `finSum_divergence_zero`, or source power when all external generators $i_{\mathrm{src},e} = 0$ in `emergent_passive_decay`) yields exact global zero.

### 9. `finSum_add` (Line 609)
```lean
theorem finSum_add : ∀ (n : Nat) (f g : Fin n → F),
    finSum n (fun i => f i + g i) = finSum n f + finSum n g
```
- **Mathematical Statement**: $\forall n \in \mathbb{N},\;\forall f, g : \operatorname{Fin}(n) \to \mathbb{F},\quad \sum_{i=0}^{n-1} \big(f(i) + g(i)\big) = \sum_{i=0}^{n-1} f(i) + \sum_{i=0}^{n-1} g(i)$.
- **How It Is Proved**: Induction on `n`: `(add_zero 0).symm` at `0`, and at `n + 1` applies `finSum_add n` to split the prefix sum, then interleaves the four terms `(sum_f + sum_g) + (f_last + g_last) = (sum_f + f_last) + (sum_g + g_last)` via `add_add_add_comm`.
- **Physical & Engineering Implications**: Splits multi-channel edge power sums $\sum_e (P_{C,e} + P_{R,e} + P_{L,e})$ cleanly into global reactive stored-energy rates plus global Joule dissipation (`root_poynting_identity`, `emergent_network_power_balance`).

### 10. `finSum_sub` (Line 619)
```lean
theorem finSum_sub : ∀ (n : Nat) (f g : Fin n → F),
    finSum n (fun i => f i - g i) = finSum n f - finSum n g
```
- **Mathematical Statement**: $\forall n \in \mathbb{N},\;\forall f, g : \operatorname{Fin}(n) \to \mathbb{F},\quad \sum_{i=0}^{n-1} \big(f(i) - g(i)\big) = \sum_{i=0}^{n-1} f(i) - \sum_{i=0}^{n-1} g(i)$.
- **How It Is Proved**: Induction on `n`: `(sub_zero 0).symm` at `0`, and at `n + 1` applies `finSum_sub n` followed by four-term difference commutation `sub_add_sub_comm`.
- **Physical & Engineering Implications**: Separates outbound incidence sums from inbound incidence sums in graph divergence (`finSum_divergence_zero`, `discrete_green_gauss`) and separates passive element power from external source power (`emergent_network_power_balance`).

### 11. `finSum_neg` (Line 629)
```lean
theorem finSum_neg : ∀ (n : Nat) (f : Fin n → F),
    finSum n (fun i => -(f i)) = -(finSum n f)
```
- **Mathematical Statement**: $\forall n \in \mathbb{N},\;\forall f : \operatorname{Fin}(n) \to \mathbb{F},\quad \sum_{i=0}^{n-1} \big(-f(i)\big) = -\sum_{i=0}^{n-1} f(i)$.
- **How It Is Proved**: Induction on `n`: `(neg_zero).symm` at `0`, and at `n + 1` applies `finSum_neg n` and factors out the minus sign via `(neg_add _ _).symm`.
- **Physical & Engineering Implications**: Factors global minus signs out of Faraday magnetic induction $\sum_f H_f (-\dot{B}_f) = -\sum_f H_f \dot{B}_f$ (`root_poynting_identity`, Line `797`) and node charge inflow $\sum_v (-\operatorname{div}_G(i)(v)) = -\sum_v \operatorname{div}_G(i)(v)$ (`emergent_global_charge_conservation`).

### 12. `mul_finSum` (Line 638)
```lean
theorem mul_finSum : ∀ (n : Nat) (c : F) (f : Fin n → F),
    c * finSum n f = finSum n (fun i => c * f i)
```
- **Mathematical Statement**: $\forall n \in \mathbb{N},\;\forall c \in \mathbb{F},\;\forall f : \operatorname{Fin}(n) \to \mathbb{F},\quad c \sum_{i=0}^{n-1} f(i) = \sum_{i=0}^{n-1} c \cdot f(i)$.
- **How It Is Proved**: Induction on `n`: `mul_zero c` at `0`, and at `n + 1` distributes `c` across the prefix sum and final term via `mul_add`, then recurses with `mul_finSum n`.
- **Physical & Engineering Implications**: Pushes node scalar potential $\phi_v$ inside the edge summation defining $\operatorname{div}_G(i)(v)$ (`discrete_green_gauss`, Line `1014`) and pulls uniform time steps $\Delta t$ or material constants cleanly through network energy sums.

### 13. `finSum_nonneg` (Line 646)
```lean
theorem finSum_nonneg (n : Nat) : ∀ (f : Fin n → F),
    (∀ i, (0 : F) ≤ f i) → (0 : F) ≤ finSum n f
```
- **Mathematical Statement**: $\left(\forall i \in \operatorname{Fin}(n),\; 0 \le f(i)\right) \implies 0 \le \sum_{i=0}^{n-1} f(i)$.
- **How It Is Proved**: Induction on `n`: `le_refl 0` at `0`, and at `n + 1` combines the non-negative prefix sum `ih` with `hf (lastFin n)` using `add_nonneg`.
- **Physical & Engineering Implications**: Proves **global passivity and the network Clausius inequality**: if every resistor, diode, or thermal link is locally passive ($P_e \ge 0$ or $\dot{S}_e \ge 0$), then the entire $E$-branch integrated circuit has $P_{\mathrm{Joule}} \ge 0$ (`emergent_passive_decay`, Line `1173`).

### 14. `finSum_pos_of_pos_at` (Line 656)
```lean
theorem finSum_pos_of_pos_at :
    ∀ (n : Nat) (f : Fin n → F),
      (∀ i, (0 : F) ≤ f i) → ∀ (i0 : Fin n), (0 : F) < f i0 → (0 : F) < finSum n f
```
- **Mathematical Statement**:
  $$\left(\forall i \in \operatorname{Fin}(n),\; 0 \le f(i)\right) \land \left(\exists i_0 \in \operatorname{Fin}(n),\; 0 < f(i_0)\right) \implies 0 < \sum_{i=0}^{n-1} f(i)$$
- **How It Is Proved**:
  1. For `n = 0`, `i0 : Fin 0` is impossible (`cases i0.isLt`).
  2. For `n + 1`, splits `i0.isLt : i0.val < n + 1` via `lt_or_eq_of_lt_succ`:
     - **Prefix witness (`i0.val < n`)**: Constructs `w : Fin n := ⟨i0.val, hlt⟩`, proves `i0 = castSuccFin w` via `fin_eq_of_val_eq`, obtains strict positivity of the prefix sum by recursion `finSum_pos_of_pos_at n`, and adds the non-negative tail `hf (lastFin n)` via `add_pos_of_pos_of_nonneg`.
     - **Tail witness (`i0.val = n`)**: Proves `i0 = lastFin n` via `fin_eq_of_val_eq`, bounds the prefix sum below by `0` via `finSum_nonneg n`, and adds the strictly positive tail `hi0` via `add_pos_of_nonneg_of_pos`.
- **Physical & Engineering Implications**: **The mathematical bridge from local field non-vanishing to global parameter positivity.** In Module 3 (`root_loop_inductance_pos`, Line `917`), Ørsted–Ampère's law guarantees *at least one* 3D cell $f_0$ around a current-carrying wire has $B_u(f_0) \neq 0$, while every other cell in the universe has $\frac{B_u(f)^2}{\mu_0} dV_f \ge 0$. `finSum_pos_of_pos_at` turns that single witnessing magnetic cell into $L_{\mathrm{mag}} = \sum_{f=0}^{N_2-1} \frac{B_u(f)^2}{\mu_0} dV_f > 0$!

### 15. `finSum_comm` (Line 677)
```lean
theorem finSum_comm : ∀ (n m : Nat) (f : Fin n → Fin m → F),
    finSum n (fun i => finSum m (fun j => f i j)) =
    finSum m (fun j => finSum n (fun i => f i j))
```
- **Mathematical Statement**:
  $$\forall n, m \in \mathbb{N},\;\forall f : \operatorname{Fin}(n) \to \operatorname{Fin}(m) \to \mathbb{F},\quad \sum_{i=0}^{n-1} \sum_{j=0}^{m-1} f(i, j) = \sum_{j=0}^{m-1} \sum_{i=0}^{n-1} f(i, j)$$
- **How It Is Proved**: Structural induction on outer dimension `n`:
  - At `n = 0`: the LHS is `0`, while the RHS is $\sum_{j=0}^{m-1} 0 = 0$ by `(finSum_zero m).symm`.
  - At `n + 1`: unfolds the outer `n + 1` sum into its $n$-row prefix plus final row `lastFin n`, applies the inductive hypothesis `finSum_comm n m` to transpose the prefix double sum into an $m$-sum, and merges the two $m$-sums via `(finSum_add m _ _).symm`.
- **Physical & Engineering Implications**: **The discrete Fubini / Stokes engine of the entire 60-module architecture.** Swapping node-over-edge sums into edge-over-node sums is the *sole* non-trivial step needed to prove global charge conservation (`finSum_divergence_zero`), discrete Green–Gauss integration by parts (`discrete_green_gauss`), Tellegen's theorem (`emergent_faraday_tellegen`), 2D/3D Yee-grid discrete Poynting theorems, and multi-winding transformer reciprocity!

### 16. `finSum_ite_eq` (Line 688)
```lean
theorem finSum_ite_eq : ∀ (n : Nat) (v0 : Fin n) (g : Fin n → F),
    finSum n (fun v => if v0 = v then g v else 0) = g v0
```
- **Mathematical Statement**:
  $$\forall n \in \mathbb{N},\;\forall v_0 \in \operatorname{Fin}(n),\;\forall g : \operatorname{Fin}(n) \to \mathbb{F},\quad \sum_{v=0}^{n-1} \delta_{v_0, v}\, g(v) = g(v_0)$$
- **How It Is Proved**: Structural induction on `n`:
  - At `n = 0`: impossible since `v0 : Fin 0` has no inhabitants (`cases v0.isLt`).
  - At `n + 1`: splits `v0.isLt` via `lt_or_eq_of_lt_succ`:
    1. If `v0.val < n` (`v0 = castSuccFin w`): proves `v0 ≠ lastFin n` via `nat_ne_of_lt` so the tail `if`-term vanishes, rewrites the prefix condition `(v0 = castSuccFin i) ↔ (w = i)` via `finSum_congr` and `fin_eq_of_val_eq`, and applies the inductive hypothesis `finSum_ite_eq n w`.
    2. If `v0.val = n` (`v0 = lastFin n`): proves every prefix index `castSuccFin i` satisfies `v0 ≠ castSuccFin i` via `nat_ne_of_lt i.isLt`, collapses the entire prefix sum to `0` via `finSum_congr` + `finSum_zero`, and evaluates the tail `if_pos hlast` to `g v0`.
- **Physical & Engineering Implications**: Implements **sifting / Dirac-Kronecker delta collapse on discrete graphs**. When an edge $e$ scans over all $V$ nodes in the circuit graph after a `finSum_comm` swap, `finSum_ite_eq` extracts *purely* the potential at its source node $\phi_{\mathrm{src}(e)}$ and the potential at its destination node $\phi_{\mathrm{dst}(e)}$, producing the exact coboundary voltage drop $\phi_{\mathrm{src}(e)} - \phi_{\mathrm{dst}(e)}$ without ever allocating or inverting an explicit $V \times E$ matrix!