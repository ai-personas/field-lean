# Module 40: Emergent Kron Star-Mesh Network Reduction, Wye-Delta (`Y`-`Δ`) Exact Dissipation Equivalence, & Effective-Resistance Metric Space Triangle Inequality

## Visual Proof & Implication Series (Module 40)

### 1. Labeled Educational Infographic — Foster Reactance Synthesis, Manley-Rowe, Kron Schur Metric & 16-Domain OmniPhysical Unification (Modules 37–48)
![Module 40 Educational Infographic](../../graphics/infographic_12_foster_kron_omniphysical_m37_m48.jpg)

### 2. Three-Panel Quantitative Step-by-Step Proof & Implication Storyboard
![Module 40 3-Panel Visual Proof Storyboard](../../graphics/proof_series_m40.png)

### 3. Physical Domain & Hardware Architecture Plate
![Module 40 Physical Architecture Plate](../../graphics/fig_11_nyquist_noise_kron_reduction.jpg)

> **Lean 4.15.0 Module Source**: [`lean/modules/Module_40_Emergent_Kron_Star_Mesh_Network_Reduction_Wye_De.lean`](../../lean/modules/Module_40_Emergent_Kron_Star_Mesh_Network_Reduction_Wye_De.lean) (1,724 lines, **52 machine-verified theorems**, `0 sorryAx`, `0 Classical.choice`)


- **Source File**: `axiomatic_circuits.lean` (Lines `26653–28376`, `section KronReductionAndResistanceMetricModule`)
- **Axiomatic Purity**: 100% Stock Lean 4.15.0 (`OrderedField F`), zero Mathlib imports, zero `sorry`, zero `Classical.choice`, zero matrix-determinant/Moore-Penrose pseudoinverse postulates, and `[DecidableRel]`-free constructive harmonic potential clamping on `CircuitGraph V E`.
- **Declarations Documented**: **53 total** (`0` structures, `1` definition, `52` theorems — 100% coverage).

![Module 40 Hero — Kron Schur-Complement Geodesic Mesh Reduction to 3-Terminal Delta Network](../../graphics/m40_kron_schur_effective_resistance_hero.jpg)

## Intuitive Visual Walkthrough

Gabriel Kron's 1939 star-mesh network tearing / Schur-complement elimination, Arthur Kennelly's 1899 Wye-Delta ($Y \leftrightarrow \Delta$) transformation, and Klein & Randić's 1993 effective-resistance metric space ($R_{\text{eff}}(a,c) \le R_{\text{eff}}(a,b) + R_{\text{eff}}(b,c)$) are usually taught via dense Laplacian pseudoinverses $L^+$ or graph-connectivity path inductions. Module 40 derives **all three pillars from scratch over an arbitrary `OrderedField F`** using only KCL, Ohm's law, 1-Lipschitz order clamping, and `discrete_green_gauss`:

1. **Bijective 3-Terminal Wye-Delta (`Y ↔ Δ`) Equivalence & Inverse Synthesis**: Eliminating an unloaded interior star node $\phi_0$ connected to three ports $(\phi_1, \phi_2, \phi_3)$ via positive conductances $(G_1, G_2, G_3)$ sets $\phi_0 = \frac{G_1\phi_1 + G_2\phi_2 + G_3\phi_3}{G_1 + G_2 + G_3}$ by KCL. Substituting $\phi_0$ back into each branch current (`emergent_wye_delta_exact_equivalence`) yields **exact port-current equivalence** and **exact Joule dissipation invariance** against a 3-edge $\Delta$-mesh with conductances $G_{ij} = \frac{G_i G_j}{G_1 + G_2 + G_3} > 0$:
   $$\sum_{k=1}^3 G_k (\phi_k - \phi_0)^2 = G_{12}(\phi_1 - \phi_2)^2 + G_{23}(\phi_2 - \phi_3)^2 + G_{31}(\phi_3 - \phi_1)^2.$$
   Conversely, given any positive $\Delta$-mesh resistances $(R_{12}, R_{23}, R_{31})$ with loop sum $R_{\text{loop}} = R_{12} + R_{23} + R_{31}$, `emergent_delta_to_wye_resistance_synthesis` synthesizes $R_1 = \frac{R_{12} R_{31}}{R_{\text{loop}}}$, $R_2 = \frac{R_{23} R_{12}}{R_{\text{loop}}}$, $R_3 = \frac{R_{31} R_{23}}{R_{\text{loop}}}$, proves **exact round-trip bijective recovery** in both conductance ($\Delta \to Y \to \Delta$) and resistance ($Y \to \Delta$) forms, and shows that open-port effective resistances satisfy the Gromov triangle excess $(R_{12}^{\text{eff}} + R_{23}^{\text{eff}}) - R_{31}^{\text{eff}} = (R_1 + R_2) + (R_2 + R_3) - (R_3 + R_1) = 2 R_2 > 0$.
2. **General `N`-Port Kron Schur-Complement Star-Mesh Reduction & Variational Minimum**: Generalizing from $3$ to an arbitrary degree-$N$ interior star node (`emergent_n_port_kron_star_mesh_invariance`), eliminating $\phi_0 = \frac{\sum_{k < N} g_k \phi_k}{\sum_{k < N} g_k}$ synthesizes the complete $K_N$ mesh with pairwise Schur-complement conductances $G_{ij} = \frac{g_i g_j}{\sum_k g_k}$, preserving every port current and satisfying the Cauchy-Lagrange dissipation identity $\sum_{k < N} g_k(\phi_k - \phi_0)^2 = \frac{1}{2}\sum_{i < N}\sum_{j < N} \frac{g_i g_j}{G_{\text{sum}}}(\phi_i - \phi_j)^2$. Moreover, `emergent_n_port_kron_variational_schur_minimum` establishes the exact **Pythagorean Dirichlet energy split** $\sum_k g_k(\phi_k - \psi)^2 - \sum_k g_k(\phi_k - \phi_0)^2 = G_{\text{sum}}(\phi_0 - \psi)^2$, proving that KCL at an interior node is equivalent to minimizing Joule heat.
3. **`[DecidableRel]`-Free Constructive Potential Clamping & Discrete Harmonic Maximum/Minimum Principle**: How do we prove on an arbitrary finite graph (possibly containing zero-resistance superconductor shorts $R_e = 0$ and disconnected islands!) that injecting $1\text{ A}$ at source $a$ and extracting $1\text{ A}$ at sink $b$ never produces a voltage undershoot $\phi_{ab}(c) < \phi_{ab}(b)$ at any reachable node $c$? Instead of graph-walk induction, Module 40 defines the propositional clamping relation `m40_IsClamped m z fz` ($f_z = \max(m, z)$), proves 1-Lipschitz co-monotonicity $0 \le (f_x - f_y)((x - y) - (f_x - f_y))$ (`m40_clamped_comonotone_prod_nonneg`, `emergent_maxF_truncation_one_lipschitz`), and constructs a clamped potential vector $\phi_c$ over `Fin V` using `OrderedField.lt_trichotomy` with **zero `[DecidableRel]` and zero `Classical.choice`** (`m40_exists_clamped_vec`). Pairing $\phi_{ab} - \phi_c$ against $i_{ab}$ via `discrete_green_gauss` forces $\phi_c(c) = \phi_{ab}(c)$ along any $b \to c$ flow, yielding both the **sink-minimum bound** $\phi_{ab}(b) \le \phi_{ab}(c)$ and **source-maximum bound** $\phi_{ab}(c) \le \phi_{ab}(a)$ (`emergent_unit_dipole_harmonic_potential_bounds`).
4. **Effective-Resistance Metric Space Axioms, Triangle Inequality, & Series-Cut Bottleneck Equality**: Defining $R_{\text{eff}}(a, b) := \phi_{ab}(a) - \phi_{ab}(b)$ for any unit-dipole Ohm-Kirchhoff state $(R_e i_{ab,e} = (\delta\phi_{ab})_e,\; (\nabla\cdot i_{ab})_v = \delta_{a,v} - \delta_{b,v})$, `emergent_effective_resistance_metric_axioms` proves gauge uniqueness, non-negativity, strict separation ($R_{\text{eff}}(a,b) = 0 \iff a = b$ when $R_e > 0$), and symmetry ($R_{\text{eff}}(a,b) = R_{\text{eff}}(b,a)$). Combining Thomson's Pythagorean trial-flow identity (`m40_thomson_pythagorean`) on the concatenated flow $i_{ab} + i_{bc}$ with cross-dipole reciprocity (`emergent_cross_dipole_reciprocity_and_thomson_bound`) yields the **exact non-negative triangle defect decomposition** (`emergent_effective_resistance_triangle_inequality`):
   $$\big(R_{\text{eff}}(a,b) + R_{\text{eff}}(b,c)\big) - R_{\text{eff}}(a,c) = \sum_{e < E} R_e\big((i_{ab,e} + i_{bc,e}) - i_{ac,e}\big)^2 + 2\big(\phi_{ab}(c) - \phi_{ab}(b)\big) \ge 0!$$
   Because both terms on the right are non-negative, $R_{\text{eff}}(a,c) \le R_{\text{eff}}(a,b) + R_{\text{eff}}(b,c)$ follows immediately — and `emergent_effective_resistance_series_cut_equality_iff` proves equality holds **if and only if** node $b$ is a **series cut-vertex bottleneck** ($\phi_{ab}(c) = \phi_{ab}(b)$ and $i_{ac} = i_{ab} + i_{bc}$ on every edge).

```mermaid
flowchart TD
    A["3-Port Wye Star (G1, G2, G3) & N-Port Star (g_0 .. g_{N-1})"] --> B["Interior KCL Elimination: phi0 = Sum(g_k * phi_k) / G_sum"]
    B --> C["Kron Schur-Complement Mesh G_ij = (g_i * g_j)/G_sum: Exact Port Current & Joule Dissipation Invariance"]
    C --> D["Bijective Delta-to-Wye Synthesis (R1, R2, R3) & Variational Dirichlet Minimum"]
    E["Propositional Clamping m40_IsClamped (max(m, z)) via OrderedField.lt_trichotomy (Zero DecidableRel)"] --> F["1-Lipschitz Co-Monotonicity: (fx - fy)^2 <= (x - y)^2"]
    F --> G["discrete_green_gauss on Unit-Dipole Flow => Harmonic Bounds: phi_ab(b) <= phi_ab(c) <= phi_ab(a)"]
    H["Unit-Dipole Ohm-Kirchhoff States (a->b), (b->c), (a->c) on Arbitrary CircuitGraph V E"] --> I["Metric Axioms: R_eff >= 0, Gauge Invariance, R_eff = 0 <=> a = b, Symmetry"]
    H --> J["Thomson Pythagorean Identity on Concatenated Flow (i_ab + i_bc) + Cross-Dipole Reciprocity"]
    G --> K["Exact Triangle Defect: (R_ab + R_bc) - R_ac = Sum R_e(i_ab + i_bc - i_ac)^2 + 2(phi_ab(c) - phi_ab(b)) >= 0"]
    J --> K
    K --> L["Metric Triangle Inequality R_eff(a,c) <= R_eff(a,b) + R_eff(b,c) & Series-Cut Equality Iff"]
```

## Structures & Definitions


### 1. `m40_IsClamped` (`def`, Lines `27486–27487`)

```lean
def m40_IsClamped (m z fz : F) : Prop :=
  (m ≤ z ∧ fz = z) ∨ (z < m ∧ fz = m)
```

**Mathematical Formulation**:
$$\mathrm{IsClamped}(m, z, f_z) :\iff (m \le z \;\land\; f_z = z) \;\lor\; (z < m \;\land\; f_z = m)$$

**Physical & Circuit Role**: Relational specification of lower-threshold potential clamping $f_z = \max(m, z)$ over `OrderedField F`. Formulating clamping as a `Prop` relation allows constructive vector truncation over `Fin V` via `OrderedField.lt_trichotomy` without requiring a `[DecidableRel (<)]` typeclass instance on `F`, while seamlessly interoperating with computational `maxF` when `[DecidableRel]` is present.

## Complete Theorem Reference (100% Coverage — All 52 Theorems)

### Theorem 40.1: `m40_eq_of_mul_left_cancel` (Lines `26661–26663`)

**Lean 4.15.0 Signature**:
```lean
theorem m40_eq_of_mul_left_cancel {k a b : F} (hk : k ≠ 0) (h : k * a = k * b) : a = b
```

**Mathematical Statement**:
$$k \neq 0 \;\land\; k \cdot a = k \cdot b \implies a = b$$

**How It Is Proved**: Commutes `k` to the right on both sides via `mul_comm` and applies `eq_of_mul_right_cancel hk`.

**Physical & Engineering Implications**: Cancels positive resistances $R_e > 0$, conductances, and factor `2` in series-cut bottleneck and Wye-Delta inversion proofs.

### Theorem 40.2: `m40_two_mul` (Lines `26665–26667`)

**Lean 4.15.0 Signature**:
```lean
theorem m40_two_mul (x : F) : (2 : F) * x = x + x
```

**Mathematical Statement**:
$$(2 : F) \cdot x = x + x$$

**How It Is Proved**: Unfolds `2` as `1 + 1` and rewrites via `add_mul` and `one_mul`.

**Physical & Engineering Implications**: Folds symmetric cross-dipole terms `x + x` into `2 * x` in Thomson dissipation expansions and Gromov triangle excess.

### Theorem 40.3: `m40_mul_two` (Lines `26669–26670`)

**Lean 4.15.0 Signature**:
```lean
theorem m40_mul_two (x : F) : x * (2 : F) = x + x
```

**Mathematical Statement**:
$$x \cdot (2 : F) = x + x$$

**How It Is Proved**: Commutes `x * 2` via `mul_comm` and delegates to `m40_two_mul`.

**Physical & Engineering Implications**: Doubles $N$-port Kron star power `P + P` before symmetrizing over $(i, j)$ and $(j, i)$ index pairs.

### Theorem 40.4: `m40_add_div` (Lines `26672–26673`)

**Lean 4.15.0 Signature**:
```lean
theorem m40_add_div (a b c : F) : (a + b) / c = a / c + b / c
```

**Mathematical Statement**:
$$\frac{a + b}{c} = \frac{a}{c} + \frac{b}{c}$$

**How It Is Proved**: Expands divisions via `div_eq_mul_inv` and distributes `(a + b) * inv c` with `add_mul`.

**Physical & Engineering Implications**: Combines Wye star resistances $R_i + R_j$ over the shared $\Delta$-loop resistance $R_{\text{loop}}$.

### Theorem 40.5: `m40_sub_div` (Lines `26675–26676`)

**Lean 4.15.0 Signature**:
```lean
theorem m40_sub_div (a b c : F) : (a - b) / c = a / c - b / c
```

**Mathematical Statement**:
$$\frac{a - b}{c} = \frac{a}{c} - \frac{b}{c}$$

**How It Is Proved**: Expands divisions via `div_eq_mul_inv` and distributes `(a - b) * inv c` with `sub_mul`.

**Physical & Engineering Implications**: Supports rational conductance difference algebra over shared star denominators.

### Theorem 40.6: `m40_finSum_mul` (Lines `26678–26684`)

**Lean 4.15.0 Signature**:
```lean
theorem m40_finSum_mul : ∀ (n : Nat) (f : Fin n → F) (c : F),
    finSum n f * c = finSum n (fun i => f i * c)
```

**Mathematical Statement**:
$$\forall n \in \mathbb{N},\; \forall f : \mathrm{Fin}\,n \to F,\; \forall c \in F,\quad \left(\sum_{i < n} f(i)\right) \cdot c = \sum_{i < n} \big(f(i) \cdot c\big)$$

**How It Is Proved**: Inducts structurally on `n`, using `zero_mul` at `0` and `add_mul` at `n + 1`.

**Physical & Engineering Implications**: Factors the interior star potential $\phi_0$ out of $\sum_{k < N} g_k \phi_0 = (\sum_{k < N} g_k) \phi_0$.

### Theorem 40.7: `m40_sq_neg_sub` (Lines `26686–26688`)

**Lean 4.15.0 Signature**:
```lean
theorem m40_sq_neg_sub (x y : F) : sq (y - x) = sq (x - y)
```

**Mathematical Statement**:
$$(y - x)^2 = (x - y)^2$$

**How It Is Proved**: Unfolds `sq`, rewrites `y - x = -(x - y)` via `← neg_sub`, and cancels signs with `neg_mul_neg`.

**Physical & Engineering Implications**: Guarantees undirected edge symmetry $(\phi_j - \phi_i)^2 = (\phi_i - \phi_j)^2$ of Ohmic Joule dissipation.

### Theorem 40.8: `m40_sq_add_expand` (Lines `26690–26698`)

**Lean 4.15.0 Signature**:
```lean
theorem m40_sq_add_expand (a b : F) :
    sq (a + b) = (sq a + sq b) + (a * b + a * b)
```

**Mathematical Statement**:
$$(a + b)^2 = (a^2 + b^2) + (a b + a b)$$

**How It Is Proved**: Unfolds `sq`, distributes via `add_mul` and `mul_add`, commutes `b * a = a * b`, and regroups squares and cross-products with `add_add_add_comm`.

**Physical & Engineering Implications**: Expands concatenated trial-flow dissipation $R_e(i_{ab,e} + i_{bc,e})^2$ without assuming numeral `2` helpers.

### Theorem 40.9: `m40_sq_diff_expand` (Lines `26700–26711`)

**Lean 4.15.0 Signature**:
```lean
theorem m40_sq_diff_expand (a b : F) :
    sq b - sq a = sq (b - a) + (a * (b - a) + a * (b - a))
```

**Mathematical Statement**:
$$b^2 - a^2 = (b - a)^2 + \big(a(b - a) + a(b - a)\big)$$

**How It Is Proved**: Writes `b = (b - a) + a` via `sub_add_cancel`, expands `sq ((b - a) + a)` using `m40_sq_add_expand`, and subtracts `sq a` via `add_sub_cancel`.

**Physical & Engineering Implications**: Core Bregman/Pythagorean quadratic expansion underlying both Thomson's principle and 1-Lipschitz potential clamping.

### Theorem 40.10: `m40_weighted_sq_diff` (Lines `26713–26722`)

**Lean 4.15.0 Signature**:
```lean
theorem m40_weighted_sq_diff (w a b : F) :
    w * sq b - w * sq a =
      w * sq (b - a) + ((w * a) * (b - a) + (w * a) * (b - a))
```

**Mathematical Statement**:
$$w b^2 - w a^2 = w(b - a)^2 + \big((w a)(b - a) + (w a)(b - a)\big)$$

**How It Is Proved**: Factors `w * (sq b - sq a)`, applies `m40_sq_diff_expand a b`, and distributes `w` across the sum.

**Physical & Engineering Implications**: Provides the weighted edge-energy variation $R_e i_{\text{trial}}^2 - R_e i_{\text{true}}^2$ and star-node Dirichlet energy variation $g_k(\phi_k - \psi)^2 - g_k(\phi_k - \phi_0)^2$.

### Theorem 40.11: `m40_sub_sub_sub_comm` (Lines `26724–26730`)

**Lean 4.15.0 Signature**:
```lean
theorem m40_sub_sub_sub_comm (a b c d : F) :
    (a - b) - (c - d) = (a - c) - (b - d)
```

**Mathematical Statement**:
$$(a - b) - (c - d) = (a - c) - (b - d)$$

**How It Is Proved**: Rewrites all subtractions as additions of negations via `sub_eq_add_neg` and `neg_add`, then permutes the four terms via `add_add_add_comm`.

**Physical & Engineering Implications**: Establishes linearity of the graph coboundary operator $\delta(\phi_1 - \phi_2) = \delta\phi_1 - \delta\phi_2$ and graph divergence $\nabla\cdot(i_1 - i_2) = \nabla\cdot i_1 - \nabla\cdot i_2$.

### Theorem 40.12: `m40_neg_sub_neg` (Lines `26732–26733`)

**Lean 4.15.0 Signature**:
```lean
theorem m40_neg_sub_neg (a b : F) : (-a) - (-b) = -(a - b)
```

**Mathematical Statement**:
$$(-a) - (-b) = -(a - b)$$

**How It Is Proved**: Expands via `sub_eq_add_neg` and factors minus outside using `← neg_add`.

**Physical & Engineering Implications**: Establishes oddness of graph coboundary $\delta(-\phi) = -\delta\phi$ and divergence $\nabla\cdot(-i) = -\nabla\cdot i$ when reversing source and sink terminals.

### Theorem 40.13: `m40_lt_of_lt_of_le` (Lines `26735–26740`)

**Lean 4.15.0 Signature**:
```lean
theorem m40_lt_of_lt_of_le {a b c : F} (hab : a < b) (hbc : b ≤ c) : a < c
```

**Mathematical Statement**:
$$a < b \;\land\; b \le c \implies a < c$$

**How It Is Proved**: Splits `b ≤ c` via `le_iff_lt_or_eq` into `b < c` (handled by `OrderedField.lt_trans`) or `b = c` (handled by substitution).

**Physical & Engineering Implications**: Mixed strict/non-strict order transitivity helper over `OrderedField F`.

### Theorem 40.14: `m40_add_eq_zero_of_nonneg` (Lines `26742–26755`)

**Lean 4.15.0 Signature**:
```lean
theorem m40_add_eq_zero_of_nonneg {a b : F}
    (ha : (0 : F) ≤ a) (hb : (0 : F) ≤ b) (hab : a + b = 0) :
    a = 0 ∧ b = 0
```

**Mathematical Statement**:
$$0 \le a \;\land\; 0 \le b \;\land\; a + b = 0 \implies a = 0 \;\land\; b = 0$$

**How It Is Proved**: Splits `0 ≤ a` via `le_iff_lt_or_eq`: if `0 < a`, then `add_pos_of_pos_of_nonneg` gives `0 < a + b = 0`, contradicting `lt_irrefl 0`; thus `a = 0`, and `0 + b = 0` gives `b = 0`.

**Physical & Engineering Implications**: Forces **both** the Thomson flow-error energy and the harmonic voltage gap $2(\phi_{ab}(c) - \phi_{ab}(b))$ to vanish simultaneously when equality holds in the effective-resistance triangle inequality.

### Theorem 40.15: `m40_finSum_eq_zero_of_nonneg` (Lines `26757–26766`)

**Lean 4.15.0 Signature**:
```lean
theorem m40_finSum_eq_zero_of_nonneg {n : Nat} {f : Fin n → F}
    (hf : ∀ i : Fin n, (0 : F) ≤ f i) (hsum : finSum n f = 0) :
    ∀ i : Fin n, f i = 0
```

**Mathematical Statement**:
$$\left(\forall i < n,\; 0 \le f(i)\right) \;\land\; \sum_{i < n} f(i) = 0 \implies \forall i < n,\; f(i) = 0$$

**How It Is Proved**: For each index `i`, splits `0 ≤ f i` via `le_iff_lt_or_eq`: `0 < f i` would force `0 < finSum n f = 0` via `finSum_pos_of_pos_at`, contradicting `lt_irrefl 0`.

**Physical & Engineering Implications**: Deduces edge-by-edge zero current ($i_e = 0$) or zero clamping discrepancy ($(\delta\,d\phi)_e = 0$) whenever total non-negative graph dissipation vanishes.

### Theorem 40.16: `m40_eq_zero_of_sq_eq_zero` (Lines `26768–26781`)

**Lean 4.15.0 Signature**:
```lean
theorem m40_eq_zero_of_sq_eq_zero {x : F} (h : sq x = 0) : x = 0
```

**Mathematical Statement**:
$$x^2 = 0 \implies x = 0$$

**How It Is Proved**: Applies `OrderedField.lt_trichotomy x 0`: both `x < 0` and `0 < x` imply `0 < sq x` via `sq_pos_of_ne_zero`, contradicting `sq x = 0`.

**Physical & Engineering Implications**: Extracts exact pointwise equality $i_{ac,e} = i_{ab,e} + i_{bc,e}$ from vanishing squared current error $(i_{ab,e} + i_{bc,e} - i_{ac,e})^2 = 0$.

### Theorem 40.17: `m40_three_sum_cycle1` (Lines `26785–26788`)

**Lean 4.15.0 Signature**:
```lean
theorem m40_three_sum_cycle1 (a b c : F) : (b + c) + a = (a + b) + c
```

**Mathematical Statement**:
$$(b + c) + a = (a + b) + c$$

**How It Is Proved**: Applies `add_comm (b + c) a` followed by `(add_assoc a b c).symm`.

**Physical & Engineering Implications**: Exploits cyclic $C_3$ terminal symmetry $(1, 2, 3) \mapsto (2, 3, 1)$ to deduce ports 2 and 3 Wye-Delta laws directly from port 1.

### Theorem 40.18: `m40_three_sum_cycle2` (Lines `26790–26795`)

**Lean 4.15.0 Signature**:
```lean
theorem m40_three_sum_cycle2 (a b c : F) : (c + a) + b = (a + b) + c
```

**Mathematical Statement**:
$$(c + a) + b = (a + b) + c$$

**How It Is Proved**: Commutes and reassociates in three steps (`add_comm`, `add_assoc`) to restore standard `(a + b) + c` parenthesization.

**Physical & Engineering Implications**: Exploits cyclic $C_3$ terminal symmetry $(1, 2, 3) \mapsto (3, 1, 2)$ for port 3 Wye-Delta reduction.

### Theorem 40.19: `m40_wye_kcl_expand` (Lines `26797–26808`)

**Lean 4.15.0 Signature**:
```lean
theorem m40_wye_kcl_expand (G1 G2 G3 phi0 phi1 phi2 phi3 : F) :
    (G1 * (phi1 - phi0) + G2 * (phi2 - phi0)) + G3 * (phi3 - phi0) =
      ((G1 * phi1 + G2 * phi2) + G3 * phi3) - ((G1 + G2) + G3) * phi0
```

**Mathematical Statement**:
$$\big(G_1(\phi_1 - \phi_0) + G_2(\phi_2 - \phi_0)\big) + G_3(\phi_3 - \phi_0) = \big((G_1 \phi_1 + G_2 \phi_2) + G_3 \phi_3\big) - \big((G_1 + G_2) + G_3\big)\phi_0$$

**How It Is Proved**: Distributes `G_k * (phi_k - phi0)` via `mul_sub`, separates `phi_k` terms from `phi0` terms via `sub_add_sub_comm`, and factors `phi0` out of the conductances via `← add_mul`.

**Physical & Engineering Implications**: Isolates the interior star potential $\phi_0$ linearly in the 3-branch Wye KCL equation.

### Theorem 40.20: `m40_wye_port1_poly` (Lines `26810–26830`)

**Lean 4.15.0 Signature**:
```lean
theorem m40_wye_port1_poly (G1 G2 G3 phi1 phi2 phi3 : F) :
    G1 * (phi1 * ((G1 + G2) + G3) - ((G1 * phi1 + G2 * phi2) + G3 * phi3)) =
      (G1 * G2) * (phi1 - phi2) + (G3 * G1) * (phi1 - phi3)
```

**Mathematical Statement**:
$$G_1\Big(\phi_1(G_1 + G_2 + G_3) - (G_1\phi_1 + G_2\phi_2 + G_3\phi_3)\Big) = (G_1 G_2)(\phi_1 - \phi_2) + (G_3 G_1)(\phi_1 - \phi_3)$$

**How It Is Proved**: Expands `phi1 * (G1 + G2 + G3)`, cancels `G1 * phi1 - G1 * phi1 = 0` via `sub_self`, factors `G2 * (phi1 - phi2) + G3 * (phi1 - phi3)`, and multiplies on the left by `G1`.

**Physical & Engineering Implications**: Division-free polynomial core showing how eliminating the star center automatically pairs port 1 with port 2 ($G_1 G_2$) and port 3 ($G_3 G_1$).

### Theorem 40.21: `m40_wye_port1_current` (Lines `26832–26866`)

**Lean 4.15.0 Signature**:
```lean
theorem m40_wye_port1_current {G1 G2 G3 phi0 phi1 phi2 phi3 : F}
    (hG_sum_ne : (G1 + G2) + G3 ≠ 0)
    (h_phi0_mul : ((G1 + G2) + G3) * phi0 = (G1 * phi1 + G2 * phi2) + G3 * phi3) :
    G1 * (phi1 - phi0) =
      ((G1 * G2) / ((G1 + G2) + G3)) * (phi1 - phi2) +
      ((G3 * G1) / ((G1 + G2) + G3)) * (phi1 - phi3)
```

**Mathematical Statement**:
$$G_{\text{sum}} \neq 0 \;\land\; G_{\text{sum}} \phi_0 = \sum_{k=1}^3 G_k \phi_k \implies G_1(\phi_1 - \phi_0) = \frac{G_1 G_2}{G_{\text{sum}}}(\phi_1 - \phi_2) + \frac{G_3 G_1}{G_{\text{sum}}}(\phi_1 - \phi_3)$$

**How It Is Proved**: Clears `G_sum ≠ 0` on the right via `eq_of_mul_right_cancel`, substitutes `phi0 * G_sum`, applies `m40_wye_port1_poly` on the LHS, and cancels `/ G_sum * G_sum` via `div_mul_cancel` on the RHS.

**Physical & Engineering Implications**: Proves exact port-1 current equivalence between the Wye star and its reduced $\Delta$ mesh.

### Theorem 40.22: `m40_delta_branch_pair` (Lines `26868–26879`)

**Lean 4.15.0 Signature**:
```lean
theorem m40_delta_branch_pair (g a b : F) :
    (g * (a - b)) * a + (g * (b - a)) * b = g * sq (a - b)
```

**Mathematical Statement**:
$$\big(g(a - b)\big)a + \big(g(b - a)\big)b = g(a - b)^2$$

**How It Is Proved**: Rewrites `b - a = -(a - b)` via `← neg_sub`, factors `g * ((a - b)*a - (a - b)*b)`, and collapses `(a - b)*(a - b) = sq (a - b)` via `← mul_sub`.

**Physical & Engineering Implications**: Pairs opposite directed terminal power contributions $i_{ij}\phi_i + i_{ji}\phi_j$ across each mesh edge $(i, j)$ into passive edge Joule heat $G_{ij}(\phi_i - \phi_j)^2$.

### Theorem 40.23: `emergent_wye_delta_exact_equivalence` (Lines `26892–27013`)

**Lean 4.15.0 Signature**:
```lean
theorem emergent_wye_delta_exact_equivalence
    {G1 G2 G3 phi0 phi1 phi2 phi3 : F}
    (hG1 : (0 : F) < G1) (hG2 : (0 : F) < G2) (hG3 : (0 : F) < G3) :
    let G_sum := (G1 + G2) + G3
    let G12 := (G1 * G2) / G_sum
    let G23 := (G2 * G3) / G_sum
    let G31 := (G3 * G1) / G_sum
    ((0 : F) < G_sum ∧ (0 : F) < G12 ∧ (0 : F) < G23 ∧ (0 : F) < G31) ∧
    (((G1 * (phi1 - phi0) + G2 * (phi2 - phi0)) + G3 * (phi3 - phi0) = 0) ↔
      phi0 = ((G1 * phi1 + G2 * phi2) + G3 * phi3) / G_sum) ∧
    (((G1 * (phi1 - phi0) + G2 * (phi2 - phi0)) + G3 * (phi3 - phi0) = 0) →
      (G1 * (phi1 - phi0) = G12 * (phi1 - phi2) + G31 * (phi1 - phi3)) ∧
      (G2 * (phi2 - phi0) = G23 * (phi2 - phi3) + G12 * (phi2 - phi1)) ∧
      (G3 * (phi3 - phi0) = G31 * (phi3 - phi1) + G23 * (phi3 - phi2)) ∧
      ((G1 * sq (phi1 - phi0) + G2 * sq (phi2 - phi0)) + G3 * sq (phi3 - phi0) =
        (G12 * sq (phi1 - phi2) + G23 * sq (phi2 - phi3)) + G31 * sq (phi3 - phi1)))
```

**Mathematical Statement**:
$$0 < G_1, G_2, G_3 \implies \begin{cases} \sum_{k=1}^3 G_k(\phi_k - \phi_0) = 0 \iff \phi_0 = \frac{G_1\phi_1 + G_2\phi_2 + G_3\phi_3}{G_1 + G_2 + G_3}, \\ G_1(\phi_1 - \phi_0) = G_{12}(\phi_1 - \phi_2) + G_{31}(\phi_1 - \phi_3)\;\;(\text{and cyclically for }2, 3), \\ \sum_{k=1}^3 G_k(\phi_k - \phi_0)^2 = G_{12}(\phi_1 - \phi_2)^2 + G_{23}(\phi_2 - \phi_3)^2 + G_{31}(\phi_3 - \phi_1)^2 \end{cases}$$

**How It Is Proved**: Proves positivity of `G_sum, G12, G23, G31` via `add_pos` and `div_pos`; derives the KCL iff via `m40_wye_kcl_expand` and `eq_div_iff_mul_eq`; obtains port-1 current via `m40_wye_port1_current` and ports 2, 3 by cyclic permutation (`m40_three_sum_cycle1`, `m40_three_sum_cycle2`); and proves exact Joule dissipation equality by dropping `-KCL * phi0 = 0` and pairing opposite $\Delta$ currents with `m40_delta_branch_pair`.

**Physical & Engineering Implications**: **Kennelly's 1899 Wye-Delta Equivalence Theorem**: Certifies that replacing a 3-terminal star by its $\Delta$ equivalent is 100% indistinguishable at the boundary — preserving both port $I$-$V$ behavior and internal thermodynamic heat dissipation.

### Theorem 40.24: `emergent_delta_to_wye_resistance_synthesis` (Lines `27032–27264`)

**Lean 4.15.0 Signature**:
```lean
theorem emergent_delta_to_wye_resistance_synthesis
    {R12 R23 R31 : F}
    (hR12 : (0 : F) < R12) (hR23 : (0 : F) < R23) (hR31 : (0 : F) < R31) :
    let R_loop := (R12 + R23) + R31
    let R1 := (R12 * R31) / R_loop
    let R2 := (R23 * R12) / R_loop
    let R3 := (R31 * R23) / R_loop
    let G1 := inv R1
    let G2 := inv R2
    let G3 := inv R3
    let R_prod_sum := (R1 * R2 + R2 * R3) + R3 * R1
    ((0 : F) < R1 ∧ (0 : F) < R2 ∧ (0 : F) < R3) ∧
    (((G1 * G2) / ((G1 + G2) + G3) = inv R12) ∧
     ((G2 * G3) / ((G1 + G2) + G3) = inv R23) ∧
     ((G3 * G1) / ((G1 + G2) + G3) = inv R31)) ∧
    ((R_prod_sum / R3 = R12) ∧ (R_prod_sum / R1 = R23) ∧ (R_prod_sum / R2 = R31)) ∧
    ((R1 + R2 = (R12 * (R23 + R31)) / R_loop) ∧
     (R2 + R3 = (R23 * (R31 + R12)) / R_loop) ∧
     (R3 + R1 = (R31 * (R12 + R23)) / R_loop) ∧
     (((R1 + R2) + (R2 + R3)) - (R3 + R1) = (2 : F) * R2))
```

**Mathematical Statement**:
$$R_1 = \frac{R_{12} R_{31}}{R_{\text{loop}}},\;\; R_2 = \frac{R_{23} R_{12}}{R_{\text{loop}}},\;\; R_3 = \frac{R_{31} R_{23}}{R_{\text{loop}}} \implies \frac{G_i G_j}{G_1 + G_2 + G_3} = R_{ij}^{-1} \;\land\; \frac{R_1 R_2 + R_2 R_3 + R_3 R_1}{R_k} = R_{ij} \;\land\; (R_1+R_2)+(R_2+R_3)-(R_3+R_1) = 2R_2$$

**How It Is Proved**: Multiplies `G1, G2, G3` (`G_k := inv R_k`) by `P := R12 * R23 * R31 > 0` to show `G1 * P = R_loop * R23` (and cyclically) and `(G1 + G2 + G3) * P = R_loop^2`; cancels `P^2` to prove `(G_i * G_j)/(G1 + G2 + G3) = inv R_ij`; proves `(R1*R2 + R2*R3 + R3*R1) * R_loop = P` to recover `R12, R23, R31`; and sums `R_i + R_j` via `m40_add_div` to verify parallel-path effective resistances and Gromov excess `2 * R2`.

**Physical & Engineering Implications**: **Bijective `Δ ↔ Y` Synthesis & Gromov Tree Realization**: Proves that every positive 3-terminal $\Delta$ resistor triangle admits a unique positive Wye star realization (and vice versa), and that the three pairwise two-terminal effective resistances of a triangle embed isometrically into a 3-leaf tree with interior branch resistance $R_2 = \frac{1}{2}(R_{12}^{\text{eff}} + R_{23}^{\text{eff}} - R_{31}^{\text{eff}}) > 0$!

### Theorem 40.25: `m40_n_star_kcl_expand` (Lines `27268–27277`)

**Lean 4.15.0 Signature**:
```lean
theorem m40_n_star_kcl_expand (N : Nat) (g phi : Fin N → F) (phi0 : F) :
    finSum N (fun k => g k * (phi k - phi0)) =
      finSum N (fun k => g k * phi k) - (finSum N g) * phi0
```

**Mathematical Statement**:
$$\sum_{k < N} g_k (\phi_k - \phi_0) = \sum_{k < N} g_k \phi_k - \left(\sum_{k < N} g_k\right) \phi_0$$

**How It Is Proved**: Distributes `g k * (phi k - phi0)` under `finSum_congr` via `mul_sub`, splits with `finSum_sub`, and factors `phi0` out of `finSum N (fun k => g k * phi0)` via `← m40_finSum_mul`.

**Physical & Engineering Implications**: Isolates the interior star potential $\phi_0$ linearly for an arbitrary degree-$N$ node elimination.

### Theorem 40.26: `emergent_n_port_kron_star_mesh_invariance` (Lines `27290–27402`)

**Lean 4.15.0 Signature**:
```lean
theorem emergent_n_port_kron_star_mesh_invariance
    (N : Nat) (g phi : Fin N → F) (phi0 : F)
    (hG_sum : finSum N g ≠ 0) :
    let G_sum := finSum N g
    ((finSum N (fun k => g k * (phi k - phi0)) = 0) ↔
      phi0 = finSum N (fun k => g k * phi k) / G_sum) ∧
    (finSum N (fun k => g k * (phi k - phi0)) = 0 →
      (∀ i : Fin N,
        g i * (phi i - phi0) =
          finSum N (fun j => ((g i * g j) / G_sum) * (phi i - phi j))) ∧
      (finSum N (fun k => g k * sq (phi k - phi0)) =
        (finSum N (fun i => finSum N (fun j =>
          ((g i * g j) / G_sum) * sq (phi i - phi j)))) / 2))
```

**Mathematical Statement**:
$$G_{\text{sum}} := \sum_{k < N} g_k \neq 0 \implies \begin{cases} \sum_{k < N} g_k(\phi_k - \phi_0) = 0 \iff \phi_0 = \frac{\sum_{k < N} g_k \phi_k}{G_{\text{sum}}}, \\ \forall i < N,\;\; g_i(\phi_i - \phi_0) = \sum_{j < N} \frac{g_i g_j}{G_{\text{sum}}}(\phi_i - \phi_j), \\ \sum_{k < N} g_k(\phi_k - \phi_0)^2 = \frac{1}{2}\sum_{i < N}\sum_{j < N} \frac{g_i g_j}{G_{\text{sum}}}(\phi_i - \phi_j)^2 \end{cases}$$

**How It Is Proved**: Proves the KCL iff via `m40_n_star_kcl_expand`; clears `G_sum ≠ 0` to prove exact $N$-port terminal current equivalence; then doubles the star Joule dissipation (`m40_mul_two`), drops `-KCL * phi0 = 0`, applies discrete Fubini commutation `finSum_comm N N` to pair `(i, j)` with `(j, i)`, and collapses each pair via `m40_delta_branch_pair`.

**Physical & Engineering Implications**: **Gabriel Kron's 1939 General `N`-Port Star-Mesh Schur Complement Theorem**: Eliminating any internal node in SPICE/MNA circuit simulation, power-grid contingency analysis, or parasitic RC extraction replaces a degree-$N$ star by an exact clique $K_N$ with conductances $g_i g_j / G_{\text{sum}}$ and zero loss of current or power accuracy.

### Theorem 40.27: `emergent_n_port_kron_variational_schur_minimum` (Lines `27413–27480`)

**Lean 4.15.0 Signature**:
```lean
theorem emergent_n_port_kron_variational_schur_minimum
    (N : Nat) (g phi : Fin N → F) (phi0 psi : F)
    (h_kcl : finSum N (fun k => g k * (phi k - phi0)) = 0) :
    (finSum N (fun k => g k * sq (phi k - psi)) - finSum N (fun k => g k * sq (phi k - phi0)) =
      (finSum N g) * sq (phi0 - psi)) ∧
    ((0 : F) < finSum N g →
      (finSum N (fun k => g k * sq (phi k - phi0)) ≤ finSum N (fun k => g k * sq (phi k - psi))) ∧
      (psi ≠ phi0 →
        finSum N (fun k => g k * sq (phi k - phi0)) < finSum N (fun k => g k * sq (phi k - psi)))) ∧
    (finSum N g ≠ 0 →
      finSum N (fun i =>
        finSum N (fun j => ((g i * g j) / finSum N g) * (phi i - phi j))) = 0)
```

**Mathematical Statement**:
$$\sum_{k < N} g_k(\phi_k - \psi)^2 - \sum_{k < N} g_k(\phi_k - \phi_0)^2 = \left(\sum_{k < N} g_k\right)(\phi_0 - \psi)^2, \qquad \sum_{i < N}\sum_{j < N} \frac{g_i g_j}{G_{\text{sum}}}(\phi_i - \phi_j) = 0$$

**How It Is Proved**: Applies `m40_weighted_sq_diff` term-by-term with `(phi k - psi) - (phi k - phi0) = phi0 - psi`, pulls `(phi0 - psi)` outside the linear cross-sum via `m40_finSum_mul` where it vanishes by `h_kcl`, deduces strict minimization for `psi ≠ phi0` when `0 < finSum N g` via `sq_pos_of_ne_zero`, and sums all Kron mesh port currents back to `h_kcl = 0`.

**Physical & Engineering Implications**: **Dirichlet-Thomson Variational Principle of Schur Elimination**: Shows that the Kron-eliminated node voltage $\phi_0$ is the unique global minimizer of local star Joule heat, and guarantees global KCL charge neutrality across the reduced $N$-port mesh.

### Theorem 40.28: `m40_maxF_is_clamped` (Lines `27489–27500`)

**Lean 4.15.0 Signature**:
```lean
theorem m40_maxF_is_clamped [DecidableRel (fun a b : F => a < b)] (m z : F) :
    m40_IsClamped m z (maxF m z)
```

**Mathematical Statement**:
$$\forall m, z \in F,\quad \mathrm{IsClamped}\big(m, z, \max_F(m, z)\big)$$

**How It Is Proved**: Unfolds `m40_IsClamped` and `maxF`, case-splits on `m < z` via `by_cases`, and splits the `¬ (m < z)` branch (`z ≤ m`) via `le_iff_lt_or_eq`.

**Physical & Engineering Implications**: Connects the computable `maxF` truncation operator (when `[DecidableRel (<)]` is available) to the `[DecidableRel]`-free `m40_IsClamped` specification.

### Theorem 40.29: `m40_clamped_at_self` (Lines `27502–27505`)

**Lean 4.15.0 Signature**:
```lean
theorem m40_clamped_at_self {m fm : F} (h : m40_IsClamped m m fm) : fm = m
```

**Mathematical Statement**:
$$\mathrm{IsClamped}(m, m, f_m) \implies f_m = m$$

**How It Is Proved**: Case-splits on the disjunction `m40_IsClamped m m fm`; both branches immediately yield `fm = m`.

**Physical & Engineering Implications**: Ensures clamping at the sink voltage threshold $m = \phi_{ab}(b)$ leaves the sink potential fixed ($\phi_c(b) = \phi_{ab}(b)$).

### Theorem 40.30: `m40_clamped_of_le` (Lines `27507–27510`)

**Lean 4.15.0 Signature**:
```lean
theorem m40_clamped_of_le {m z fz : F} (h : m40_IsClamped m z fz) (hle : m ≤ z) : fz = z
```

**Mathematical Statement**:
$$\mathrm{IsClamped}(m, z, f_z) \;\land\; m \le z \implies f_z = z$$

**How It Is Proved**: Case-splits on `h`: the first branch returns `fz = z`, while the second branch `z < m` contradicts `m ≤ z` via `hyst_not_lt_iff_le`.

**Physical & Engineering Implications**: Ensures clamping at $m = \phi_{ab}(b)$ leaves the higher source potential $\phi_{ab}(a) \ge \phi_{ab}(b)$ fixed ($\phi_c(a) = \phi_{ab}(a)$).

### Theorem 40.31: `m40_le_of_clamped_eq` (Lines `27512–27519`)

**Lean 4.15.0 Signature**:
```lean
theorem m40_le_of_clamped_eq {m z fz : F} (h : m40_IsClamped m z fz) (heq : fz = z) : m ≤ z
```

**Mathematical Statement**:
$$\mathrm{IsClamped}(m, z, f_z) \;\land\; f_z = z \implies m \le z$$

**How It Is Proved**: Case-splits on `h`: the first branch gives `m ≤ z` directly, while the second branch `z < m ∧ fz = m` combined with `fz = z` forces `z = m` and `m < m`, contradicting `OrderedField.lt_irrefl`.

**Physical & Engineering Implications**: Recovers the harmonic inequality $\phi_{ab}(b) \le \phi_{ab}(c)$ once `discrete_green_gauss` proves $\phi_c(c) = \phi_{ab}(c)$!

### Theorem 40.32: `m40_clamped_comonotone_prod_nonneg` (Lines `27523–27556`)

**Lean 4.15.0 Signature**:
```lean
theorem m40_clamped_comonotone_prod_nonneg {m x y fx fy : F}
    (hx : m40_IsClamped m x fx) (hy : m40_IsClamped m y fy) :
    (0 : F) ≤ (fx - fy) * ((x - y) - (fx - fy))
```

**Mathematical Statement**:
$$\mathrm{IsClamped}(m, x, f_x) \;\land\; \mathrm{IsClamped}(m, y, f_y) \implies 0 \le (f_x - f_y)\big((x - y) - (f_x - f_y)\big)$$

**How It Is Proved**: Performs a 4-way case analysis on `hx` and `hy`: when both lie above `m` or both below `m`, one factor vanishes (`0 ≤ 0`); when `x` and `y` straddle `m`, the two factors reduce to `(x - m) * (m - y)` or `(y - m) * (m - x)` (via `neg_mul_neg`), both non-negative by `mul_nonneg`.

**Physical & Engineering Implications**: Proves that the clamped part $f_z = \max(m, z)$ and the residual part $z - \max(m, z) = \min(0, z - m)$ are **co-monotone** functions of $z$, so their edge differences never oppose each other.

### Theorem 40.33: `m40_clamped_sq_diff_decomp` (Lines `27558–27591`)

**Lean 4.15.0 Signature**:
```lean
theorem m40_clamped_sq_diff_decomp {m x y fx fy : F}
    (hx : m40_IsClamped m x fx) (hy : m40_IsClamped m y fy) :
    (sq (x - y) - sq (fx - fy) =
      sq ((x - y) - (fx - fy)) +
      ((fx - fy) * ((x - y) - (fx - fy)) + (fx - fy) * ((x - y) - (fx - fy)))) ∧
    (sq ((x - y) - (fx - fy)) ≤ (x - y) * ((x - y) - (fx - fy))) ∧
    (sq (fx - fy) ≤ sq (x - y))
```

**Mathematical Statement**:
$$(x - y)^2 - (f_x - f_y)^2 = (\Delta h)^2 + 2(f_x - f_y)\Delta h \ge 0, \qquad (\Delta h)^2 \le (x - y)\Delta h, \qquad (f_x - f_y)^2 \le (x - y)^2$$

**How It Is Proved**: Applies `m40_sq_diff_expand` to `df := fx - fy` and `x - y` with `dh := (x - y) - df`, invokes `m40_clamped_comonotone_prod_nonneg hx hy` (`0 ≤ df * dh`), rewrites `(x - y)*dh - dh^2 = df * dh ≥ 0` to prove `sq dh ≤ (x - y)*dh`, and sums non-negative terms to prove `sq df ≤ sq (x - y)`.

**Physical & Engineering Implications**: **Discrete Dirichlet-Markov Contraction Lemma**: Certifies both the 1-Lipschitz energy contraction of potential clamping and the key pointwise inner-product bound $(\delta\,d\phi)_e^2 \le (\delta\phi)_e (\delta\,d\phi)_e = R_e i_e (\delta\,d\phi)_e$.

### Theorem 40.34: `emergent_maxF_truncation_one_lipschitz` (Lines `27599–27641`)

**Lean 4.15.0 Signature**:
```lean
theorem emergent_maxF_truncation_one_lipschitz
    [DecidableRel (fun a b : F => a < b)] (m x y : F) :
    (sq (maxF m x - maxF m y) ≤ sq (x - y)) ∧
    (((x < m ∧ m ≤ y) ∨ (y < m ∧ m ≤ x)) →
      sq (maxF m x - maxF m y) < sq (x - y))
```

**Mathematical Statement**:
$$\big(\max_F(m,x) - \max_F(m,y)\big)^2 \le (x - y)^2, \qquad \big((x < m \le y) \lor (y < m \le x)\big) \implies \big(\max_F(m,x) - \max_F(m,y)\big)^2 < (x - y)^2$$

**How It Is Proved**: Combines `m40_maxF_is_clamped` with `m40_clamped_sq_diff_decomp` for the non-strict inequality; when `x` and `y` strictly straddle `m`, proves the residual `dh = (x - y) - (maxF m x - maxF m y)` equals `x - m < 0` or `m - y > 0` (`dh ≠ 0`), making `sq dh > 0` strictly positive.

**Physical & Engineering Implications**: Shows that clamping node voltages at any threshold never increases Joule dissipation on any resistor branch, and **strictly reduces** dissipation on every branch straddling the threshold (the Markov chain / Dirichlet form Beurling-Deny property).

### Theorem 40.35: `m40_exists_clamped_vec` (Lines `27644–27700`)

**Lean 4.15.0 Signature**:
```lean
theorem m40_exists_clamped_vec :
    ∀ (n : Nat) (m : F) (phi : Fin n → F),
      ∃ phi_c : Fin n → F, ∀ v : Fin n, m40_IsClamped m (phi v) (phi_c v)
  | 0, _, phi =>
    ⟨phi, fun v => False.elim (by cases v.isLt)⟩
  | n + 1, m, phi => by
    cases m40_exists_clamped_vec n m (fun i => phi (castSuccFin i)) with
    | intro phi_init h_init =>
      cases OrderedField.lt_trichotomy (phi (lastFin n)) m with
      | inl h_lt =>
        refine ⟨fun v => if h : v.val < n then phi_init ⟨v.val, h⟩ else m, ?_⟩
        intro v
        dsimp only
        cases lt_or_eq_of_lt_succ v.isLt with
        | inl hv_lt =>
          let w : Fin n := ⟨v.val, hv_lt⟩
          have h_phi_eq : phi v = phi (castSuccFin w) := congrArg phi (fin_eq_of_val_eq rfl)
          have h_dite : (if h : v.val < n then phi_init ⟨v.val, h⟩ else m) = phi_init w :=
            dif_pos hv_lt
          rw [h_dite, h_phi_eq]
          exact h_init w
        | inr hv_eq_n =>
          have hv_last : v = lastFin n := fin_eq_of_val_eq hv_eq_n
          have h_not_lt : ¬ (v.val < n) := fun h => nat_ne_of_lt h hv_eq_n
          have h_dite : (if h : v.val < n then phi_init ⟨v.val, h⟩ else m) = m :=
            dif_neg h_not_lt
          rw [h_dite, hv_last]
          exact Or.inr ⟨h_lt, rfl⟩
      | inr h_ge_or =>
        have h_le : m ≤ phi (lastFin n)
```

**Mathematical Statement**:
$$\forall n \in \mathbb{N},\; \forall m \in F,\; \forall \phi : \mathrm{Fin}\,n \to F,\quad \exists \phi_c : \mathrm{Fin}\,n \to F,\;\; \forall v < n,\;\; \mathrm{IsClamped}\big(m, \phi(v), \phi_c(v)\big)$$

**How It Is Proved**: Inducts structurally on `n`: at `n + 1`, extends `phi_init` on `Fin n` to `lastFin n` by constructively branching on `OrderedField.lt_trichotomy (phi (lastFin n)) m` and gluing via decidable natural-number index comparison `v.val < n` (`dif_pos` / `dif_neg`) — using **zero `Classical.choice` and zero `[DecidableRel (<)]` on `F`**!

**Physical & Engineering Implications**: Key constructive breakthrough allowing potential-truncation harmonic proofs to run over completely abstract `OrderedField F` types without decidable field inequality instances.

### Theorem 40.36: `m40_dot_unit_dipole` (Lines `27704–27718`)

**Lean 4.15.0 Signature**:
```lean
theorem m40_dot_unit_dipole {V : Nat} (psi : Fin V → F) (a b : Fin V) :
    dot psi (fun v => (if a = v then (1 : F) else 0) - (if b = v then (1 : F) else 0)) =
      psi a - psi b
```

**Mathematical Statement**:
$$\left\langle \psi,\; \mathbf{1}_{a = \cdot} - \mathbf{1}_{b = \cdot} \right\rangle = \psi(a) - \psi(b)$$

**How It Is Proved**: Unfolds `dot`, distributes `psi v` over the indicator difference via `mul_sub`, `mul_ite_zero`, and `mul_one`, splits with `finSum_sub`, and collapses both Kronecker sums with `finSum_ite_eq`.

**Physical & Engineering Implications**: Extracts two-terminal voltage drops $\psi(a) - \psi(b)$ directly from graph inner products against $1\text{ A}$ unit-dipole current injections.

### Theorem 40.37: `m40_ite_add` (Lines `27720–27724`)

**Lean 4.15.0 Signature**:
```lean
theorem m40_ite_add (p : Prop) [inst : Decidable p] (a b : F) :
    (if p then a + b else (0 : F)) = (if p then a else 0) + (if p then b else 0)
```

**Mathematical Statement**:
$$(\text{if } p \text{ then } a + b \text{ else } 0) = (\text{if } p \text{ then } a \text{ else } 0) + (\text{if } p \text{ then } b \text{ else } 0)$$

**How It Is Proved**: Case-splits on `[inst : Decidable p]`, closing `isFalse` by `(add_zero 0).symm` and `isTrue` by `rfl`.

**Physical & Engineering Implications**: Distributes incidence-indicator conditionals over superposed branch currents $i_1 + i_2$.

### Theorem 40.38: `m40_ite_sub` (Lines `27726–27730`)

**Lean 4.15.0 Signature**:
```lean
theorem m40_ite_sub (p : Prop) [inst : Decidable p] (a b : F) :
    (if p then a - b else (0 : F)) = (if p then a else 0) - (if p then b else 0)
```

**Mathematical Statement**:
$$(\text{if } p \text{ then } a - b \text{ else } 0) = (\text{if } p \text{ then } a \text{ else } 0) - (\text{if } p \text{ then } b \text{ else } 0)$$

**How It Is Proved**: Case-splits on `inst`, closing `isFalse` by `(sub_zero 0).symm` and `isTrue` by `rfl`.

**Physical & Engineering Implications**: Distributes incidence-indicator conditionals over current differences $i_1 - i_2$.

### Theorem 40.39: `m40_ite_neg` (Lines `27732–27736`)

**Lean 4.15.0 Signature**:
```lean
theorem m40_ite_neg (p : Prop) [inst : Decidable p] (a : F) :
    (if p then -a else (0 : F)) = -(if p then a else 0)
```

**Mathematical Statement**:
$$(\text{if } p \text{ then } -a \text{ else } 0) = -(\text{if } p \text{ then } a \text{ else } 0)$$

**How It Is Proved**: Case-splits on `inst`, closing `isFalse` by `neg_zero` and `isTrue` by `rfl`.

**Physical & Engineering Implications**: Distributes incidence-indicator conditionals over reversed branch currents $-i$.

### Theorem 40.40: `m40_ite_zero` (Lines `27738–27742`)

**Lean 4.15.0 Signature**:
```lean
theorem m40_ite_zero (p : Prop) [inst : Decidable p] :
    (if p then (0 : F) else 0) = 0
```

**Mathematical Statement**:
$$(\text{if } p \text{ then } (0 : F) \text{ else } 0) = 0$$

**How It Is Proved**: Case-splits on `inst`, closing both branches by `rfl`.

**Physical & Engineering Implications**: Simplifies incidence indicators on zero-current graphs.

### Theorem 40.41: `m40_divergence_add` (Lines `27744–27759`)

**Lean 4.15.0 Signature**:
```lean
theorem m40_divergence_add {V E : Nat}
    (G : CircuitGraph V E) (i1 i2 : Fin E → F) (v : Fin V) :
    divergence G (fun e => i1 e + i2 e) v = divergence G i1 v + divergence G i2 v
```

**Mathematical Statement**:
$$\big(\nabla \cdot (i_1 + i_2)\big)(v) = (\nabla \cdot i_1)(v) + (\nabla \cdot i_2)(v)$$

**How It Is Proved**: Unfolds `divergence`, applies `m40_ite_add` on `G.src e = v` and `G.dst e = v`, regroups with `sub_add_sub_comm`, and splits via `finSum_add`.

**Physical & Engineering Implications**: Superposition of KCL nodal current divergences when concatenating dipole flows $i_{ab} + i_{bc}$.

### Theorem 40.42: `m40_divergence_sub` (Lines `27761–27776`)

**Lean 4.15.0 Signature**:
```lean
theorem m40_divergence_sub {V E : Nat}
    (G : CircuitGraph V E) (i1 i2 : Fin E → F) (v : Fin V) :
    divergence G (fun e => i1 e - i2 e) v = divergence G i1 v - divergence G i2 v
```

**Mathematical Statement**:
$$\big(\nabla \cdot (i_1 - i_2)\big)(v) = (\nabla \cdot i_1)(v) - (\nabla \cdot i_2)(v)$$

**How It Is Proved**: Unfolds `divergence`, applies `m40_ite_sub`, regroups via `m40_sub_sub_sub_comm`, and splits via `finSum_sub`.

**Physical & Engineering Implications**: Proves that the difference $i_{\text{trial}} - i_{\text{true}}$ between two flows satisfying the same boundary KCL is a divergence-free circulation ($\nabla\cdot(i_{\text{trial}} - i_{\text{true}}) = 0$).

### Theorem 40.43: `m40_divergence_neg` (Lines `27778–27791`)

**Lean 4.15.0 Signature**:
```lean
theorem m40_divergence_neg {V E : Nat}
    (G : CircuitGraph V E) (i : Fin E → F) (v : Fin V) :
    divergence G (fun e => -(i e)) v = -(divergence G i v)
```

**Mathematical Statement**:
$$\big(\nabla \cdot (-i)\big)(v) = -(\nabla \cdot i)(v)$$

**How It Is Proved**: Unfolds `divergence`, applies `m40_ite_neg` and `m40_neg_sub_neg`, and pulls minus outside with `finSum_neg`.

**Physical & Engineering Implications**: Reverses source and sink dipole injections ($a \to b$ becomes $b \to a$) under current negation.

### Theorem 40.44: `m40_divergence_zero` (Lines `27793–27802`)

**Lean 4.15.0 Signature**:
```lean
theorem m40_divergence_zero {V E : Nat} (G : CircuitGraph V E) (v : Fin V) :
    divergence G (fun _ => (0 : F)) v = 0
```

**Mathematical Statement**:
$$(\nabla \cdot 0)(v) = 0$$

**How It Is Proved**: Unfolds `divergence`, simplifies each branch via `m40_ite_zero` and `sub_self`, and closes with `finSum_zero`.

**Physical & Engineering Implications**: Certifies that the zero current field satisfies homogeneous KCL everywhere (and unit-dipole KCL when $a = b$).

### Theorem 40.45: `m40_coboundary_sub` (Lines `27804–27810`)

**Lean 4.15.0 Signature**:
```lean
theorem m40_coboundary_sub {V E : Nat}
    (G : CircuitGraph V E) (phi1 phi2 : Fin V → F) (e : Fin E) :
    coboundary G (fun v => phi1 v - phi2 v) e =
      coboundary G phi1 e - coboundary G phi2 e
```

**Mathematical Statement**:
$$\big(\delta(\phi_1 - \phi_2)\big)(e) = (\delta\phi_1)(e) - (\delta\phi_2)(e)$$

**How It Is Proved**: Unfolds `coboundary` and applies `m40_sub_sub_sub_comm` to `(phi1(src) - phi2(src)) - (phi1(dst) - phi2(dst))`.

**Physical & Engineering Implications**: Linearity of branch voltage drop operator $\delta$ on potential differences $d\phi = \phi_{xy} - \phi_c$.

### Theorem 40.46: `m40_coboundary_neg` (Lines `27812–27816`)

**Lean 4.15.0 Signature**:
```lean
theorem m40_coboundary_neg {V E : Nat}
    (G : CircuitGraph V E) (phi : Fin V → F) (e : Fin E) :
    coboundary G (fun v => -(phi v)) e = -(coboundary G phi e)
```

**Mathematical Statement**:
$$\big(\delta(-\phi)\big)(e) = -(\delta\phi)(e)$$

**How It Is Proved**: Unfolds `coboundary` and applies `m40_neg_sub_neg`.

**Physical & Engineering Implications**: Oddness of branch voltage drops under global potential sign reversal $-\phi_{ab}$.

### Theorem 40.47: `m40_thomson_pythagorean` (Lines `27818–27845`)

**Lean 4.15.0 Signature**:
```lean
theorem m40_thomson_pythagorean {V E : Nat}
    (G : CircuitGraph V E) (R i_true i_trial : Fin E → F) (phi : Fin V → F)
    (h_ohm : ∀ e : Fin E, R e * i_true e = coboundary G phi e)
    (h_div_eq : ∀ w : Fin V, divergence G i_trial w = divergence G i_true w) :
    finSum E (fun e => R e * sq (i_trial e)) - finSum E (fun e => R e * sq (i_true e)) =
      finSum E (fun e => R e * sq (i_trial e - i_true e))
```

**Mathematical Statement**:
$$\left(\forall e,\; R_e i_{\text{true},e} = (\delta\phi)_e\right) \;\land\; \nabla\cdot i_{\text{trial}} = \nabla\cdot i_{\text{true}} \implies \sum_{e < E} R_e i_{\text{trial},e}^2 - \sum_{e < E} R_e i_{\text{true},e}^2 = \sum_{e < E} R_e (i_{\text{trial},e} - i_{\text{true},e})^2$$

**How It Is Proved**: Proves Tellegen orthogonality `dot (coboundary G phi) (i_trial - i_true) = 0` via `discrete_green_gauss`, `m40_divergence_sub`, and `dot_zero_right`; then expands `R e * sq (i_trial e) - R e * sq (i_true e)` edgewise via `m40_weighted_sq_diff`, substitutes `R e * i_true e = coboundary G phi e`, and drops the orthogonal cross-terms.

**Physical & Engineering Implications**: **Thomson's 1848 Variational Principle (Exact Pythagorean Form)**: Among all divergence-compatible current flows satisfying KCL for given port injections, the true Ohm-Kirchhoff current flow uniquely minimizes total Joule dissipation $\sum_e R_e i_e^2$.

### Theorem 40.48: `emergent_effective_resistance_metric_axioms` (Lines `27864–28031`)

**Lean 4.15.0 Signature**:
```lean
theorem emergent_effective_resistance_metric_axioms {V E : Nat}
    (G : CircuitGraph V E) (R : Fin E → F) (a b : Fin V)
    (phi_ab : Fin V → F) (i_ab : Fin E → F)
    (hR_nonneg : ∀ e : Fin E, (0 : F) ≤ R e)
    (h_ohm_ab : ∀ e : Fin E, R e * i_ab e = coboundary G phi_ab e)
    (h_kcl_ab : ∀ v : Fin V,
      divergence G i_ab v = (if a = v then (1 : F) else 0) - (if b = v then (1 : F) else 0)) :
    (phi_ab a - phi_ab b = finSum E (fun e => R e * sq (i_ab e)) ∧
      (0 : F) ≤ phi_ab a - phi_ab b) ∧
    (∀ (phi_ab' : Fin V → F) (i_ab' : Fin E → F),
      (∀ e : Fin E, R e * i_ab' e = coboundary G phi_ab' e) →
      (∀ v : Fin V,
        divergence G i_ab' v = (if a = v then (1 : F) else 0) - (if b = v then (1 : F) else 0)) →
      phi_ab' a - phi_ab' b = phi_ab a - phi_ab b) ∧
    (a = b →
      phi_ab a - phi_ab b = 0 ∧
      finSum E (fun e => R e * sq (i_ab e)) = 0 ∧
      (∀ v : Fin V,
        divergence G (fun _ => (0 : F)) v =
          (if a = v then (1 : F) else 0) - (if b = v then (1 : F) else 0))) ∧
    ((∀ e : Fin E, (0 : F) < R e) → (phi_ab a - phi_ab b = 0 ↔ a = b)) ∧
    ((∀ e : Fin E, R e * (-(i_ab e)) = coboundary G (fun v => -(phi_ab v)) e) ∧
     (∀ v : Fin V,
       divergence G (fun e => -(i_ab e)) v =
         (if b = v then (1 : F) else 0) - (if a = v then (1 : F) else 0)) ∧
     ((-(phi_ab b)) - (-(phi_ab a)) = phi_ab a - phi_ab b) ∧
     (∀ (phi_ba : Fin V → F) (i_ba : Fin E → F),
       (∀ e : Fin E, R e * i_ba e = coboundary G phi_ba e) →
       (∀ v : Fin V,
         divergence G i_ba v = (if b = v then (1 : F) else 0) - (if a = v then (1 : F) else 0)) →
       phi_ba b - phi_ba a = phi_ab a - phi_ab b))
```

**Mathematical Statement**:
$$R_{\text{eff}}(a,b) := \phi_{ab}(a) - \phi_{ab}(b) = \sum_{e < E} R_e i_{ab,e}^2 \ge 0, \quad R_{\text{eff}}(a,a) = 0, \quad \big((\forall e,\; 0 < R_e) \implies (R_{\text{eff}}(a,b) = 0 \iff a = b)\big), \quad R_{\text{eff}}(b,a) = R_{\text{eff}}(a,b)$$

**How It Is Proved**: 1) Proves `phi_ab a - phi_ab b = ∑ R_e i_ab^2 ≥ 0` via `m40_dot_unit_dipole` and `discrete_green_gauss`. 2) Proves gauge/loop-state uniqueness `phi_ab' a - phi_ab' b = ∑ R_e i_ab' i_ab = phi_ab a - phi_ab b` by cross-applying `discrete_green_gauss`. 3) Evaluates `a = b` by `sub_self` and `m40_divergence_zero`. 4) For `R_e > 0`, `phi_ab a - phi_ab b = 0` forces every `i_ab e = 0` via `m40_finSum_eq_zero_of_nonneg` and `m40_eq_zero_of_sq_eq_zero`, so `0 = divergence G i_ab a = 1 - (if b = a then 1 else 0)`, forcing `a = b` since `1 ≠ 0`. 5) Proves `(-phi_ab, -i_ab)` is a valid `(b, a)` state via `m40_coboundary_neg` and `m40_divergence_neg`, then applies cross-uniqueness to all `(phi_ba, i_ba)`.

**Physical & Engineering Implications**: Establishes all non-triangle metric space axioms (well-definedness independent of floating ground potentials or zero-resistance loop currents, non-negativity, identity of indiscernibles, and symmetry) for two-terminal effective resistance on arbitrary directed graphs.

### Theorem 40.49: `emergent_cross_dipole_reciprocity_and_thomson_bound` (Lines `28049–28128`)

**Lean 4.15.0 Signature**:
```lean
theorem emergent_cross_dipole_reciprocity_and_thomson_bound {V E : Nat}
    (G : CircuitGraph V E) (R : Fin E → F) (a b c : Fin V)
    (phi_ab phi_bc phi_ac : Fin V → F) (i_ab i_bc i_ac : Fin E → F)
    (hR_nonneg : ∀ e : Fin E, (0 : F) ≤ R e)
    (h_ohm_ab : ∀ e : Fin E, R e * i_ab e = coboundary G phi_ab e)
    (h_kcl_ab : ∀ v : Fin V,
      divergence G i_ab v = (if a = v then (1 : F) else 0) - (if b = v then (1 : F) else 0))
    (h_ohm_bc : ∀ e : Fin E, R e * i_bc e = coboundary G phi_bc e)
    (h_kcl_bc : ∀ v : Fin V,
      divergence G i_bc v = (if b = v then (1 : F) else 0) - (if c = v then (1 : F) else 0))
    (h_ohm_ac : ∀ e : Fin E, R e * i_ac e = coboundary G phi_ac e)
    (h_kcl_ac : ∀ v : Fin V,
      divergence G i_ac v = (if a = v then (1 : F) else 0) - (if c = v then (1 : F) else 0)) :
    (finSum E (fun e => R e * (i_ab e * i_bc e)) = phi_ab b - phi_ab c ∧
     phi_ab b - phi_ab c = phi_bc a - phi_bc b) ∧
    (∀ v : Fin V,
      divergence G (fun e => i_ab e + i_bc e) v =
        (if a = v then (1 : F) else 0) - (if c = v then (1 : F) else 0)) ∧
    (finSum E (fun e => R e * sq (i_ab e + i_bc e)) =
      ((phi_ab a - phi_ab b) + (phi_bc b - phi_bc c)) + (2 : F) * (phi_ab b - phi_ab c)) ∧
    (phi_ac a - phi_ac c ≤ finSum E (fun e => R e * sq (i_ab e + i_bc e)))
```

**Mathematical Statement**:
$$\sum_{e < E} R_e i_{ab,e} i_{bc,e} = \phi_{ab}(b) - \phi_{ab}(c) = \phi_{bc}(a) - \phi_{bc}(b), \qquad R_{\text{eff}}(a,c) \le \sum_{e < E} R_e (i_{ab,e} + i_{bc,e})^2 = R_{\text{eff}}(a,b) + R_{\text{eff}}(b,c) + 2\big(\phi_{ab}(b) - \phi_{ab}(c)\big)$$

**How It Is Proved**: Applies `discrete_green_gauss` in both directions (`dot (coboundary phi_ab) i_bc` and `dot (coboundary phi_bc) i_ab`) with `m40_dot_unit_dipole` to prove Lorentz/Rayleigh four-terminal reciprocity; verifies `divergence (i_ab + i_bc) = 1_a - 1_c` via `m40_divergence_add` and cancellation at intermediate node `b` (`sub_add_sub_cancel`); expands `∑ R_e (i_ab + i_bc)^2` via `m40_sq_add_expand`; and bounds `phi_ac a - phi_ac c` from above via `m40_thomson_pythagorean`.

**Physical & Engineering Implications**: Reveals the exact cross-term governing effective-resistance subadditivity: concatenating unit flows $a\to b$ and $b\to c$ creates a valid $a\to c$ trial flow whose Thomson dissipation equals $R_{\text{eff}}(a,b) + R_{\text{eff}}(b,c) + 2(\phi_{ab}(b) - \phi_{ab}(c))$ — reducing the entire triangle inequality to proving $\phi_{ab}(b) \le \phi_{ab}(c)$!

### Theorem 40.50: `emergent_unit_dipole_harmonic_potential_bounds` (Lines `28138–28243`)

**Lean 4.15.0 Signature**:
```lean
theorem emergent_unit_dipole_harmonic_potential_bounds {V E : Nat}
    (G : CircuitGraph V E) (R : Fin E → F) (a b c : Fin V)
    (phi_ab : Fin V → F) (i_ab : Fin E → F)
    (hR_nonneg : ∀ e : Fin E, (0 : F) ≤ R e)
    (h_ohm_ab : ∀ e : Fin E, R e * i_ab e = coboundary G phi_ab e)
    (h_kcl_ab : ∀ v : Fin V,
      divergence G i_ab v = (if a = v then (1 : F) else 0) - (if b = v then (1 : F) else 0)) :
    ((∀ i_bc : Fin E → F,
       (∀ v : Fin V,
         divergence G i_bc v = (if b = v then (1 : F) else 0) - (if c = v then (1 : F) else 0)) →
       phi_ab b ≤ phi_ab c) ∧
     (∀ i_ac : Fin E → F,
       (∀ v : Fin V,
         divergence G i_ac v = (if a = v then (1 : F) else 0) - (if c = v then (1 : F) else 0)) →
       phi_ab c ≤ phi_ab a))
```

**Mathematical Statement**:
$$\left(\exists i_{bc},\; \nabla\cdot i_{bc} = \mathbf{1}_b - \mathbf{1}_c \implies \phi_{ab}(b) \le \phi_{ab}(c)\right) \;\land\; \left(\exists i_{ac},\; \nabla\cdot i_{ac} = \mathbf{1}_a - \mathbf{1}_c \implies \phi_{ab}(c) \le \phi_{ab}(a)\right)$$

**How It Is Proved**: Constructs `phi_c` clamped below at threshold `m := phi_ab b` via `m40_exists_clamped_vec`. Since `phi_ab b ≤ phi_ab a`, both `a` and `b` lie at or above `m`, so `dphi := phi_ab - phi_c` vanishes at `a` and `b`. By `discrete_green_gauss`, `∑ coboundary dphi * i_ab = dphi a - dphi b = 0`. By `m40_clamped_sq_diff_decomp`, `(coboundary dphi e)^2 ≤ R_e * (coboundary dphi e * i_ab e)` on every edge (handling both `R_e > 0` and `R_e = 0`!), forcing `coboundary dphi e = 0` on all edges via `m40_finSum_eq_zero_of_nonneg`. Pairing `dphi` against `i_bc` via `discrete_green_gauss` yields `dphi b - dphi c = 0`, hence `phi_c c = phi_ab c`, and `m40_le_of_clamped_eq` gives `phi_ab b ≤ phi_ab c`. Applying the sink-minimum lemma to the negated state `(-phi_ab, -i_ab)` instantly yields the dual source-maximum bound `phi_ab c ≤ phi_ab a`!

**Physical & Engineering Implications**: **Discrete Elliptic Maximum & Minimum Principle on Passive Resistor Networks**: A passive resistive grid (even with zero-ohm shorts $R_e = 0$) can **never** step up a DC voltage above its current-injection source $\phi(a)$ or below its current-extraction sink $\phi(b)$ at any connected node $c$.

### Theorem 40.51: `emergent_effective_resistance_triangle_inequality` (Lines `28255–28310`)

**Lean 4.15.0 Signature**:
```lean
theorem emergent_effective_resistance_triangle_inequality {V E : Nat}
    (G : CircuitGraph V E) (R : Fin E → F) (a b c : Fin V)
    (phi_ab phi_bc phi_ac : Fin V → F) (i_ab i_bc i_ac : Fin E → F)
    (hR_nonneg : ∀ e : Fin E, (0 : F) ≤ R e)
    (h_ohm_ab : ∀ e : Fin E, R e * i_ab e = coboundary G phi_ab e)
    (h_kcl_ab : ∀ v : Fin V,
      divergence G i_ab v = (if a = v then (1 : F) else 0) - (if b = v then (1 : F) else 0))
    (h_ohm_bc : ∀ e : Fin E, R e * i_bc e = coboundary G phi_bc e)
    (h_kcl_bc : ∀ v : Fin V,
      divergence G i_bc v = (if b = v then (1 : F) else 0) - (if c = v then (1 : F) else 0))
    (h_ohm_ac : ∀ e : Fin E, R e * i_ac e = coboundary G phi_ac e)
    (h_kcl_ac : ∀ v : Fin V,
      divergence G i_ac v = (if a = v then (1 : F) else 0) - (if c = v then (1 : F) else 0)) :
    (((phi_ab a - phi_ab b) + (phi_bc b - phi_bc c)) - (phi_ac a - phi_ac c) =
      finSum E (fun e => R e * sq ((i_ab e + i_bc e) - i_ac e)) +
      (2 : F) * (phi_ab c - phi_ab b)) ∧
    (phi_ab b ≤ phi_ab c ∧ phi_ab c ≤ phi_ab a) ∧
    (phi_ac a - phi_ac c ≤ (phi_ab a - phi_ab b) + (phi_bc b - phi_bc c))
```

**Mathematical Statement**:
$$\big(R_{\text{eff}}(a,b) + R_{\text{eff}}(b,c)\big) - R_{\text{eff}}(a,c) = \sum_{e < E} R_e\big((i_{ab,e} + i_{bc,e}) - i_{ac,e}\big)^2 + 2\big(\phi_{ab}(c) - \phi_{ab}(b)\big) \ge 0 \;\implies\; R_{\text{eff}}(a,c) \le R_{\text{eff}}(a,b) + R_{\text{eff}}(b,c)$$

**How It Is Proved**: Combines the exact Thomson Pythagorean identity `m40_thomson_pythagorean` on trial flow `i_ab + i_bc` against `i_ac` with the quadratic expansion from `emergent_cross_dipole_reciprocity_and_thomson_bound` to derive the exact two-term defect formula; then invokes `emergent_unit_dipole_harmonic_potential_bounds` (`phi_ab b ≤ phi_ab c ≤ phi_ab a`) and `finSum_nonneg` so both defect summands are non-negative.

**Physical & Engineering Implications**: **Klein-Randić Effective-Resistance Metric Triangle Inequality (Strengthened with Exact Defect)**: Turns every passive resistive graph into a rigorous metric space $(V, R_{\text{eff}})$ — foundational to spectral graph sparsification (Spielman-Srivastava), VLSI power-grid IR-drop bounds, Markov random-walk commute times, and electrical impedance tomography.

### Theorem 40.52: `emergent_effective_resistance_series_cut_equality_iff` (Lines `28318–28373`)

**Lean 4.15.0 Signature**:
```lean
theorem emergent_effective_resistance_series_cut_equality_iff {V E : Nat}
    (G : CircuitGraph V E) (R : Fin E → F) (a b c : Fin V)
    (phi_ab phi_bc phi_ac : Fin V → F) (i_ab i_bc i_ac : Fin E → F)
    (hR_pos : ∀ e : Fin E, (0 : F) < R e)
    (h_ohm_ab : ∀ e : Fin E, R e * i_ab e = coboundary G phi_ab e)
    (h_kcl_ab : ∀ v : Fin V,
      divergence G i_ab v = (if a = v then (1 : F) else 0) - (if b = v then (1 : F) else 0))
    (h_ohm_bc : ∀ e : Fin E, R e * i_bc e = coboundary G phi_bc e)
    (h_kcl_bc : ∀ v : Fin V,
      divergence G i_bc v = (if b = v then (1 : F) else 0) - (if c = v then (1 : F) else 0))
    (h_ohm_ac : ∀ e : Fin E, R e * i_ac e = coboundary G phi_ac e)
    (h_kcl_ac : ∀ v : Fin V,
      divergence G i_ac v = (if a = v then (1 : F) else 0) - (if c = v then (1 : F) else 0)) :
    (phi_ac a - phi_ac c = (phi_ab a - phi_ab b) + (phi_bc b - phi_bc c)) ↔
      (phi_ab c = phi_ab b ∧ ∀ e : Fin E, i_ac e = i_ab e + i_bc e)
```

**Mathematical Statement**:
$$\left(\forall e,\; 0 < R_e\right) \implies \Big(R_{\text{eff}}(a,c) = R_{\text{eff}}(a,b) + R_{\text{eff}}(b,c) \iff \phi_{ab}(c) = \phi_{ab}(b) \;\land\; \forall e < E,\; i_{ac,e} = i_{ab,e} + i_{bc,e}\Big)$$

**How It Is Proved**: In the forward direction, `R_ab + R_bc = R_ac` sets the two-term non-negative triangle defect from `emergent_effective_resistance_triangle_inequality` to `0`; `m40_add_eq_zero_of_nonneg` forces both `2 * (phi_ab c - phi_ab b) = 0` (`phi_ab c = phi_ab b`) and `∑ R_e (i_ab + i_bc - i_ac)^2 = 0`, from which `m40_finSum_eq_zero_of_nonneg`, `R_e > 0`, and `m40_eq_zero_of_sq_eq_zero` yield `i_ac e = i_ab e + i_bc e` for all `e`. The converse substitutes both conditions into the defect identity to evaluate directly to `0`.

**Physical & Engineering Implications**: **Series Cut-Vertex Bottleneck Theorem**: Effective resistance is strictly subadditive ($R_{\text{eff}}(a,c) < R_{\text{eff}}(a,b) + R_{\text{eff}}(b,c)$) whenever parallel alternate paths bypass node $b$ (as seen in Theorem 40.2's $\Delta$ triangle excess $2R_2 > 0$), achieving additive series equality $R_{\text{eff}}(a,c) = R_{\text{eff}}(a,b) + R_{\text{eff}}(b,c)$ **if and only if** every unit of $a \to c$ current is forced to funnel identically through bottleneck node $b$ ($i_{ac} = i_{ab} + i_{bc}$).