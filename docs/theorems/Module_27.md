# Module 27: Emergent Cross-State Lorentz–Tellegen Orthogonality, Rayleigh–Carson Reciprocity, Thomson–Dirichlet–Prager–Synge Variational Principles, Rayleigh Monotonicity, & Jacobi Power Transfer

## Visual Proof & Implication Series (Module 27)

### 1. Labeled Educational Infographic — Gouy-Stodola Exergy Destruction, 3D Maxwell-Yee Exact Sequence & Batteries/Hall Circulators (Modules 21–36)
![Module 27 Educational Infographic](../../graphics/infographic_11_exergy_3d_yee_circulator_m21_m36.jpg)

### 2. Three-Panel Quantitative Step-by-Step Proof & Implication Storyboard
![Module 27 3-Panel Visual Proof Storyboard](../../graphics/proof_series_m27.png)

### 3. Physical Domain & Hardware Architecture Plate
![Module 27 Physical Architecture Plate](../../graphics/fig_12_omniphysical_16_domain_synthesis.jpg)

> **Lean 4.15.0 Module Source**: [`lean/modules/Module_27_Emergent_Cross_State_Lorentz_Tellegen_Orthogonal.lean`](../../lean/modules/Module_27_Emergent_Cross_State_Lorentz_Tellegen_Orthogonal.lean) (811 lines, **30 machine-verified theorems**, `0 sorryAx`, `0 Classical.choice`)


**Source File:** `/working_dir/c_f4e060e547ec32d0/artifacts/file_generation/ttl=63d/output/axiomatic_circuits.lean` (Lines `11794–12604`)  
**Interactive Multiphysics Track Cross-Reference:** `/working_dir/c_e983cdd63f046434/artifacts/file_generation/ttl=63d/output/axiomatic_circuits.lean` (Interactive Module 27 *Piezoelectric & Electrostrictive Continuum Acoustic Resonators & Emergent BVD Modal Laws* at Lines `11773–12730`; Stock Module 40 *Kron Star-Mesh Schur Reduction & Effective-Resistance Metric* at Lines `26653–28376`)  
**Declaration Inventory:** `30` total declarations — `30` theorems (`0` private theorems, `0` structures, `0` definitions, `0` axioms, `0` `sorry`).

![Kron & Variational Network Principles](../../graphics/fig_11_nyquist_noise_kron_reduction.jpg)

## 1. Intuitive Visual Walkthrough

### 1.1 How Reciprocity, Variational Minima, Error Hypercircles, and Monotonicity Emerge from `discrete_green_gauss`

In classical network theory and partial differential equations, Tellegen's cross-state theorem, Lorentz reciprocity, Kelvin/Thomson minimum dissipation, Dirichlet minimum co-energy, Prager–Synge primal-dual error bounds, Rayleigh resistance monotonicity, and Jacobi maximum power transfer are taught across separate chapters using multivariable calculus, Lagrange multipliers, and matrix inverses. **Module 27** introduces **zero new axioms, structures, or definitions**: operating purely on `CircuitGraph V E`, `coboundary`, `divergence`, and `dot` over an arbitrary `OrderedField F`, it derives every single one of these classical theorems from discrete cochain integration by parts (`discrete_green_gauss : dot (coboundary G phi) i = dot phi (divergence G i)`).

1. **Cross-State Faraday–Tellegen & Lorentz Skew-Orthogonality (`Theorems 27.1 – 27.2`)**: Pairing *any* Faraday voltage state $(v_A = d^0\phi_A - \Delta\Phi_A)$ from experiment $A$ against *any* KCL current state $(\operatorname{div}_G i_B = 0)$ from a completely unrelated experiment $B$ on the same graph $G$ yields $\langle v_A, i_B\rangle + \langle \Delta\Phi_A, i_B\rangle = \langle \phi_A, \operatorname{div}_G i_B\rangle = 0$. When external ports inject boundary currents $\operatorname{div}_G i_A, \operatorname{div}_G i_B$, subtracting the two cross-pairings produces Lorentz's skew-identity: the interior cross-experiment quasi-power difference equals the boundary port product $\langle \phi_A, \operatorname{div}_G i_B\rangle - \langle \phi_B, \operatorname{div}_G i_A\rangle$.
2. **Rayleigh–Carson & Nodal Green's Reciprocity (`Theorems 27.3 – 27.4`)**: On any linear conductance network $i_{\text{ohm}} = G_e\,d^0\phi$, scalar commutativity $(d^0\phi_A)\,(G_e\,d^0\phi_B) = (d^0\phi_B)\,(G_e\,d^0\phi_A)$ makes the interior bilinear form symmetric, immediately collapsing Lorentz's skew difference to zero and proving exact port reciprocity $\langle d^0\phi_A, i_{S,B}\rangle = \langle d^0\phi_B, i_{S,A}\rangle$ and multi-terminal Green's symmetry $\langle \phi_A, J_B\rangle = \langle \phi_B, J_A\rangle$ ($Z_{ab} = Z_{ba}$) without inverting a singular Laplacian.
3. **Pythagorean Orthogonality: Thomson, Dirichlet, Prager–Synge, & Rayleigh (`Theorems 27.5 – 27.11`)**: Whenever $i_{\text{trial}}$ has the same nodal divergence as $i_{\text{true}}$, their difference $\delta i = i_{\text{trial}} - i_{\text{true}}$ is a pure KCL loop ($\operatorname{div}_G\,\delta i = 0$), while any clamped potential perturbation $\delta v = d^0(\phi_{\text{trial}} - \phi_{\text{true}})$ is a pure coboundary. By `discrete_green_gauss`, **loop currents and coboundary voltages live in orthogonal subspaces** ($\langle \delta v, \delta i\rangle = 0$)! That single orthogonality relation yields:
   - **Thomson's Principle**: $P(i_{\text{trial}}) = P(i_{\text{true}}) + \sum_e R_e(i_{\text{trial},e} - i_{\text{true},e})^2 \ge P(i_{\text{true}})$.
   - **Rayleigh's Exact Monotonicity Gap**: $P_B(i_B) - P_A(i_A) = \sum_e (R_{B,e} - R_{A,e}) i_{B,e}^2 + \sum_e R_{A,e}(i_{B,e} - i_{A,e})^2 \ge 0$ when $R_B \ge R_A$.
   - **Dirichlet's Dual Principle & Conductance Monotonicity**: $E_{\text{co}}(\phi_{\text{trial}}) = E_{\text{co}}(\phi_{\text{true}}) + \sum_e G_e(d^0\phi_{\text{trial},e} - d^0\phi_{\text{true},e})^2$, so $G_B \ge G_A \implies E_{\text{co},B} \ge E_{\text{co},A}$.
   - **Prager–Synge Hypercircle**: The observable Ohm residual splits by Pythagoras into unknown primal + dual errors: $\|i_{\text{trial}} - G\,d^0\phi_{\text{trial}}\|_R^2 = \|i_{\text{trial}} - i_{\text{true}}\|_R^2 + \|d^0\phi_{\text{trial}} - d^0\phi_{\text{true}}\|_G^2$.
4. **Jacobi Maximum Power Transfer & 50% Efficiency Law (`Theorems 27.12 – 27.13`)**: Clearing denominators via $(R_s + R_L)^2 - 4 R_s R_L = (R_L - R_s)^2$ proves $\frac{V_{\text{oc}}^2}{4 R_s} - P_L = \frac{V_{\text{oc}}^2(R_L - R_s)^2}{4 R_s(R_s + R_L)^2} \ge 0$, peaking uniquely at $R_L = R_s$ where source heat $R_s i_L^2$ equals load power $v_L i_L$ (50% efficiency).

### 1.2 Orthogonal Primal-Dual Subspaces & Variational Hierarchy Diagram

```mermaid

flowchart TD

    DGG["Discrete Green-Gauss Adjointness (<d^0 phi, i> = <phi, div_G i>)"]

    CST["Theorems 27.1 - 27.2: Cross-State Faraday-Tellegen & Lorentz Skew Identity"]

    REC["Theorems 27.3 - 27.4: Rayleigh-Carson Port & Nodal Greens Reciprocity (<phi_A, J_B> = <phi_B, J_A>)"]

    ORT["Primal-Dual Subspace Orthogonality (<d^0(d_phi), d_i> = 0 when div_G(d_i) = 0)"]

    THM["Theorems 27.5 - 27.6: Thomson Minimum Joule Heat & Constructive Current Uniqueness"]

    RAY["Theorems 27.7 - 27.8: Rayleigh Resistance Monotonicity & Exact Redistribution Gap"]

    DIR["Theorems 27.9 - 27.10: Dirichlet Minimum Co-Energy & Dual Conductance Monotonicity"]

    PSH["Theorem 27.11: Prager-Synge Hypercircle (||i_tr - G d^0 phi_tr||_R^2 = ||d_i||_R^2 + ||d_v||_G^2)"]

    JAC["Theorems 27.12 - 27.13: Jacobi Maximum Power Transfer (V_oc^2 / (4 R_s)) & 50% Efficiency Law"]

    DGG --> CST --> REC

    DGG --> ORT

    ORT --> THM --> RAY

    ORT --> DIR

    ORT --> PSH

    RAY -.->|"Port Thevenin Reduction"| JAC

```

### 1.3 Cross-Reference: Interactive Track Module 27 (Piezo BVD) & Stock Module 40 (Kron Reduction)

- **Track Numbering Alignment**: At Module 27, the two Lean 4.15.0 tracks diverge in module numbering before reconverging in the higher synthesis chapters: **Stock Module 27** (`L11794–L12604`) establishes the variational, reciprocity, Prager–Synge, Rayleigh, and Jacobi network theorems documented below (and later pairs them with Kron Schur Star-Mesh Reduction, Wye–Delta equivalence, and the Effective-Resistance Metric Triangle Inequality in **Stock Module 40, Lines `26653–28376`**), whereas **Interactive Track Module 27** (`/working_dir/c_e983cdd63f046434/artifacts/file_generation/ttl=63d/output/axiomatic_circuits.lean`, **Lines `11773–12730`**) formalizes **Piezoelectric & Electrostrictive Continuum Acoustic Resonators & Emergent BVD Modal Laws** (`piezo_resonator_step_conservation`, `piezo_bvd_dynamical_branch_equivalence`, `piezo_bvd_modal_equivalence`, `electrostrictive_2d_bilinear_work_decomp`, `electrostrictive_dc_bias_emergent_piezo`).
- **Physical Bridge Between Both Module 27s**: Curie–Lippmann piezoelectric reciprocity ($q = C_0 v + K_p x$, $F_{\text{piezo}} = -K_p v$) is an instance of Rayleigh–Carson reciprocal two-port coupling, whereas Module 25's Lorentz voice coil ($v_{\text{emf}} = +K_{BL} u$, $F_{\text{Lor}} = +K_{BL} i$ in port orientation) breaks Rayleigh–Carson symmetry via a skew-symmetric Tellegen gyrator (explored further in Stock Module 33 & Interactive Module 31).

## 2. Complete Theorem Reference (`30` Theorems — 100% Coverage)

*Note: Module 27 defines `0` new `structure` or `def` declarations; all `30` declarations are pure theorems proved over `CircuitGraph V E` and `OrderedField F`.*

### 2.1 `m24_sub_sub_sub_comm` (Lines `11802–11808`)

```lean
theorem m24_sub_sub_sub_comm (a b c d : F) :
    (a - b) - (c - d) = (a - c) - (b - d)
```

**Mathematical Statement:**
$$(a - b) - (c - d) = (a - c) - (b - d)$$

**How It Is Proved:** Converts every subtraction into addition of a negation via `sub_eq_add_neg`, distributes unary minus across sums via `neg_add` and `neg_neg`, and permutes the four summands `a + (-b) + (-c) + d` into `a + (-c) + (-b) + d` using `add_add_add_comm`.

**Physical & Engineering Implications:** Fundamental four-term cochain linearity lemma: immediately proves that the discrete graph gradient $d^0(\phi_1 - \phi_2)_e = (\phi_1(\text{src}) - \phi_2(\text{src})) - (\phi_1(\text{dst}) - \phi_2(\text{dst}))$ equals $(d^0\phi_1)_e - (d^0\phi_2)_e$ (`coboundary_sub`).

### 2.2 `m24_ite_sub` (Lines `11810–11814`)

```lean
theorem m24_ite_sub (p : Prop) [inst : Decidable p] (a b : F) :
    (if p then a - b else (0 : F)) = (if p then a else 0) - (if p then b else 0)
```

**Mathematical Statement:**
$$(\text{if } p \text{ then } a - b \text{ else } 0) = (\text{if } p \text{ then } a \text{ else } 0) - (\text{if } p \text{ then } b \text{ else } 0)$$

**How It Is Proved:** Case-splits on `[inst : Decidable p]`: in `isFalse`, reduces to `0 = 0 - 0` via `(sub_zero 0).symm`; in `isTrue`, both sides reduce judgmentally to `a - b` (`rfl`).

**Physical & Engineering Implications:** Pushes subtraction across vertex-incidence Kronecker conditionals `if G.src e = v then ... else 0`, enabling exact linearity of graph divergence `divergence_sub` without matrix indexing.

### 2.3 `m24_dot_comm` (Lines `11817–11819`)

```lean
theorem m24_dot_comm {n : Nat} (x y : Fin n → F) :
    dot x y = dot y x :=
  finSum_congr (fun k => mul_comm (x k) (y k))
```

**Mathematical Statement:**
$$\langle x, y \rangle = \sum_{k=0}^{n-1} x_k y_k = \sum_{k=0}^{n-1} y_k x_k = \langle y, x \rangle$$

**How It Is Proved:** Applies `finSum_congr` pointwise with field multiplication commutativity `mul_comm (x k) (y k)`.

**Physical & Engineering Implications:** Establishes symmetry of the finite-dimensional cochain pairing `dot` over any `OrderedField F`, used to flip voltage-current inner products in Rayleigh–Carson reciprocity and Dirichlet co-energy proofs.

### 2.4 `m24_dot_add_left` (Lines `11822–11827`)

```lean
theorem m24_dot_add_left {n : Nat} (x y z : Fin n → F) :
    dot (fun k => x k + y k) z = dot x z + dot y z
```

**Mathematical Statement:**
$$\langle x + y, z \rangle = \langle x, z \rangle + \langle y, z \rangle$$

**How It Is Proved:** Unfolds `dot`, distributes `(x k + y k) * z k = x k * z k + y k * z k` pointwise via `finSum_congr` and `add_mul`, and splits the finite sum via `finSum_add`.

**Physical & Engineering Implications:** Left-linearity of the cochain inner product, allowing composite edge voltage fields (electrostatic gradient plus inductive flux rate) to split additively when paired against test current distributions.

### 2.5 `m24_dot_add_right` (Lines `11830–11835`)

```lean
theorem m24_dot_add_right {n : Nat} (x y z : Fin n → F) :
    dot x (fun k => y k + z k) = dot x y + dot x z
```

**Mathematical Statement:**
$$\langle x, y + z \rangle = \langle x, y \rangle + \langle x, z \rangle$$

**How It Is Proved:** Unfolds `dot`, distributes `x k * (y k + z k)` via `mul_add` inside `finSum_congr`, and splits the sum with `finSum_add`.

**Physical & Engineering Implications:** Right-linearity of the cochain inner product for superposing parallel branch currents (Ohmic, capacitive, and source injections) against a fixed nodal potential field.

### 2.6 `m24_dot_sub_right` (Lines `11838–11843`)

```lean
theorem m24_dot_sub_right {n : Nat} (x y z : Fin n → F) :
    dot x (fun k => y k - z k) = dot x y - dot x z
```

**Mathematical Statement:**
$$\langle x, y - z \rangle = \langle x, y \rangle - \langle x, z \rangle$$

**How It Is Proved:** Unfolds `dot`, distributes `x k * (y k - z k)` via `mul_sub` inside `finSum_congr`, and splits the sum via `finSum_sub`.

**Physical & Engineering Implications:** Enables pairing a node-potential coboundary $d^0\phi_A$ against a current difference $i_{\text{ohm},B} - i_{S,B}$ in Rayleigh–Carson reciprocity and against trial-error flows $i_{\text{trial}} - i_{\text{true}}$ in Thomson's principle.

### 2.7 `m24_dot_zero_left` (Lines `11845–11848`)

```lean
theorem m24_dot_zero_left {n : Nat} (x y : Fin n → F) (hx : ∀ k, x k = 0) :
    dot x y = 0
```

**Mathematical Statement:**
$$(\forall k,\; x_k = 0) \implies \langle x, y \rangle = 0$$

**How It Is Proved:** Rewrites `dot x y` to `dot y x` via `m24_dot_comm` and invokes `dot_zero_right y x hx`.

**Physical & Engineering Implications:** Annihilates inner products against identically zero residual fields without requiring extra `finSum` induction.

### 2.8 `divergence_sub` (Lines `11851–11870`)

```lean
theorem divergence_sub {V E : Nat}
    (G : CircuitGraph V E) (i1 i2 : Fin E → F) (v : Fin V) :
    divergence G (fun e => i1 e - i2 e) v = divergence G i1 v - divergence G i2 v
```

**Mathematical Statement:**
$$\operatorname{div}_G(i_1 - i_2)(v) = \operatorname{div}_G(i_1)(v) - \operatorname{div}_G(i_2)(v)$$

**How It Is Proved:** Unfolds `divergence`, rewrites the `src` and `dst` conditional terms via `m24_ite_sub`, regroups the four terms per edge using `m24_sub_sub_sub_comm`, and splits the outer sum with `finSum_sub`.

**Physical & Engineering Implications:** Proves that subtracting two edge flows with identical nodal boundary injections ($\operatorname{div}_G i_{\text{trial}} = \operatorname{div}_G i_{\text{true}}$) produces a pure divergence-free circulation loop $\operatorname{div}_G(i_{\text{trial}} - i_{\text{true}}) = 0$.

### 2.9 `coboundary_sub` (Lines `11873–11879`)

```lean
theorem coboundary_sub {V E : Nat}
    (G : CircuitGraph V E) (phi1 phi2 : Fin V → F) (e : Fin E) :
    coboundary G (fun v => phi1 v - phi2 v) e =
      coboundary G phi1 e - coboundary G phi2 e
```

**Mathematical Statement:**
$$d^0_G(\phi_1 - \phi_2)(e) = d^0_G(\phi_1)(e) - d^0_G(\phi_2)(e)$$

**How It Is Proved:** Unfolds `coboundary` and applies `m24_sub_sub_sub_comm` directly to the source and destination potential differences.

**Physical & Engineering Implications:** Proves linearity of the discrete exterior derivative $d^0_G$ under potential perturbations $\delta\phi = \phi_{\text{trial}} - \phi_{\text{true}}$, essential for Dirichlet's minimum co-energy principle and Prager–Synge hypercircle orthogonality.

### 2.10 `emergent_cross_state_faraday_tellegen` (Lines `11888–11900`)

```lean
theorem emergent_cross_state_faraday_tellegen {V E : Nat}
    (G : CircuitGraph V E) (phi_A : Fin V → F) (v_A dPhi_A i_B : Fin E → F)
    (h_faraday_A : ∀ e : Fin E, v_A e = coboundary G phi_A e - dPhi_A e)
    (h_kcl_B : ∀ w : Fin V, divergence G i_B w = 0) :
    dot v_A i_B + dot dPhi_A i_B = 0
```

**Mathematical Statement:**
$$(\forall e,\; v_A(e) = d^0_G\phi_A(e) - \Delta\Phi_A(e)) \;\land\; (\forall w,\; \operatorname{div}_G i_B(w) = 0) \implies \langle v_A, i_B \rangle + \langle \Delta\Phi_A, i_B \rangle = 0$$

**How It Is Proved:** Substitutes `h_faraday_A` into `dot v_A i_B`, splits via `dot_sub_left` and cancels `- dot dPhi_A i_B + dot dPhi_A i_B` with `sub_add_cancel` to obtain `dot (coboundary G phi_A) i_B`. Applies discrete integration by parts (`discrete_green_gauss`) to turn this into `dot phi_A (divergence G i_B)`, which vanishes by `dot_zero_right` and `h_kcl_B`.

**Physical & Engineering Implications:** Proves **Theorem 27.1** (Cross-Experiment Tellegen's Theorem with Magnetic Induction): voltage state $A$ and current state $B$ need **not** occur at the same time, frequency, temperature, or even on the same set of branch constitutive devices—as long as they live on the same graph topology $G$, quasi-power orthogonality holds identically. Forms the foundation of adjoint sensitivity analysis in SPICE and Incremental Tellegen `L²` contraction (Module 34).

### 2.11 `emergent_cross_state_lorentz_skew_identity` (Lines `11909–11937`)

```lean
theorem emergent_cross_state_lorentz_skew_identity {V E : Nat}
    (G : CircuitGraph V E) (phi_A phi_B : Fin V → F)
    (v_A dPhi_A i_A v_B dPhi_B i_B : Fin E → F)
    (h_faraday_A : ∀ e : Fin E, v_A e = coboundary G phi_A e - dPhi_A e)
    (h_faraday_B : ∀ e : Fin E, v_B e = coboundary G phi_B e - dPhi_B e) :
    ((dot v_A i_B + dot dPhi_A i_B) - (dot v_B i_A + dot dPhi_B i_A) =
       dot phi_A (divergence G i_B) - dot phi_B (divergence G i_A)) ∧
    ((∀ w : Fin V, divergence G i_A w = 0) →
     (∀ w : Fin V, divergence G i_B w = 0) →
     (dot v_A i_B - dot v_B i_A) + (dot dPhi_A i_B - dot dPhi_B i_A) = 0)
```

**Mathematical Statement:**
$$\bigl(\langle v_A, i_B \rangle + \langle \Delta\Phi_A, i_B \rangle\bigr) - \bigl(\langle v_B, i_A \rangle + \langle \Delta\Phi_B, i_A \rangle\bigr) = \langle \phi_A, \operatorname{div}_G i_B \rangle - \langle \phi_B, \operatorname{div}_G i_A \rangle$$

**How It Is Proved:** Applies `discrete_green_gauss` separately to state $A$ paired with $i_B$ (`hA`) and state $B$ paired with $i_A$ (`hB`), subtracting `hB` from `hA` for the boundary-port identity. For the second conjunct, substitutes `divergence G i_A = 0` and `divergence G i_B = 0` via `dot_zero_right` and regroups the skew difference via `m24_sub_sub_sub_comm`.

**Physical & Engineering Implications:** Proves **Theorem 27.2**: the discrete graph analog of Hendrik Lorentz's 1896 electromagnetic reciprocity theorem $\nabla\cdot(\mathbf{E}_A \times \mathbf{H}_B - \mathbf{E}_B \times \mathbf{H}_A)$, relating interior cross-experiment quasi-power skew directly to external port current injections $\operatorname{div}_G i_A, \operatorname{div}_G i_B$.

### 2.12 `emergent_rayleigh_carson_reciprocity` (Lines `11947–11976`)

```lean
theorem emergent_rayleigh_carson_reciprocity {V E : Nat}
    (G : CircuitGraph V E) (G_e : Fin E → F)
    (phi_A phi_B : Fin V → F)
    (i_ohm_A iS_A i_ohm_B iS_B : Fin E → F)
    (h_ohm_A : ∀ e : Fin E, i_ohm_A e = G_e e * coboundary G phi_A e)
    (h_kcl_A : ∀ w : Fin V, divergence G (fun e => i_ohm_A e - iS_A e) w = 0)
    (h_ohm_B : ∀ e : Fin E, i_ohm_B e = G_e e * coboundary G phi_B e)
    (h_kcl_B : ∀ w : Fin V, divergence G (fun e => i_ohm_B e - iS_B e) w = 0) :
    dot (coboundary G phi_A) iS_B = dot (coboundary G phi_B) iS_A
```

**Mathematical Statement:**
$$\langle d^0_G\phi_A, i_{S,B} \rangle = \langle d^0_G\phi_B, i_{S,A} \rangle$$

**How It Is Proved:** From KCL `divergence G (i_ohm_B - iS_B) = 0` and `discrete_green_gauss`, deduces `dot (coboundary G phi_A) i_ohm_B = dot (coboundary G phi_A) iS_B` (`h_port_B`), and symmetrically `dot (coboundary G phi_B) i_ohm_A = dot (coboundary G phi_B) iS_A` (`h_port_A`). Substituting Ohm's law `i_ohm_X e = G_e e * coboundary G phi_X e` equates the two left-hand sums term-by-term via `mul_assoc` and `mul_comm (coboundary G phi_A e) (G_e e)`.

**Physical & Engineering Implications:** Proves **Theorem 27.3** (Rayleigh–Carson Port Reciprocity): driving port $A$ with current source $I_0$ and measuring open-circuit voltage at port $B$ produces the **exact same reading** as driving port $B$ with $I_0$ and measuring port $A$—emerging purely from scalar multiplication commutativity with zero assumed symmetry axioms.

### 2.13 `emergent_nodal_greens_reciprocity` (Lines `11982–12012`)

```lean
theorem emergent_nodal_greens_reciprocity {V E : Nat}
    (G : CircuitGraph V E) (G_e : Fin E → F)
    (phi_A phi_B J_A J_B : Fin V → F)
    (i_ohm_A i_ohm_B : Fin E → F)
    (h_ohm_A : ∀ e : Fin E, i_ohm_A e = G_e e * coboundary G phi_A e)
    (h_div_A : ∀ w : Fin V, divergence G i_ohm_A w = J_A w)
    (h_ohm_B : ∀ e : Fin E, i_ohm_B e = G_e e * coboundary G phi_B e)
    (h_div_B : ∀ w : Fin V, divergence G i_ohm_B w = J_B w) :
    dot phi_A J_B = dot phi_B J_A
```

**Mathematical Statement:**
$$(\forall w,\; \operatorname{div}_G i_{\text{ohm},X}(w) = J_X(w)) \implies \langle \phi_A, J_B \rangle = \langle \phi_B, J_A \rangle$$

**How It Is Proved:** Rewrites `dot phi_A J_B = dot phi_A (divergence G i_ohm_B) = dot (coboundary G phi_A) i_ohm_B` via `← discrete_green_gauss`, does the symmetric rewrite for `dot phi_B J_A`, and equates the two edge sums pointwise via Ohm's law and `mul_comm`.

**Physical & Engineering Implications:** Proves **Theorem 27.4**: establishes multi-terminal nodal impedance/Green's-function symmetry $Z_{ab} = Z_{ba}$ across arbitrary grounded or floating resistive networks without constructing, grounding, or inverting a nodal Laplacian matrix.

### 2.14 `m24_sq_diff_expand` (Lines `12016–12033`)

```lean
theorem m24_sq_diff_expand (a b : F) :
    sq b - sq a = sq (b - a) + (a * (b - a) + a * (b - a))
```

**Mathematical Statement:**
$$b^2 - a^2 = (b - a)^2 + 2 a (b - a)$$

**How It Is Proved:** Rewrites `b` as `(b - a) + a` via `sub_add_cancel`, expands `((b - a) + a)^2` by `add_mul` and `mul_add`, commutes `(b - a) * a` to `a * (b - a)`, and subtracts `a^2` via `add_sub_cancel`.

**Physical & Engineering Implications:** Exact discrete Taylor expansion of the quadratic function $f(x) = x^2$ around $x = a$, splitting any quadratic increment into its strictly convex Bregman divergence $(b - a)^2$ plus linear first variation $2a(b - a)$.

### 2.15 `m24_weighted_sq_diff` (Lines `12035–12044`)

```lean
theorem m24_weighted_sq_diff (w a b : F) :
    w * sq b - w * sq a =
      w * sq (b - a) + ((w * a) * (b - a) + (w * a) * (b - a))
```

**Mathematical Statement:**
$$w b^2 - w a^2 = w (b - a)^2 + \bigl((w a)(b - a) + (w a)(b - a)\bigr)$$

**How It Is Proved:** Factors out `w` via `← mul_sub`, substitutes `m24_sq_diff_expand a b`, distributes `w` across the sum with `mul_add`, and reassociates `w * (a * (b - a))` into `(w * a) * (b - a)`.

**Physical & Engineering Implications:** Pointwise variational identity for both Thomson's principle ($w = R_e$, $w a = R_e i_{\text{true},e} = d^0\phi_e$) and Dirichlet's principle ($w = G_e$, $w a = G_e d^0\phi_{\text{true},e} = i_{\text{true},e}$).

### 2.16 `m24_thomson_pythagorean_identity` (Lines `12047–12074`)

```lean
theorem m24_thomson_pythagorean_identity {V E : Nat}
    (G : CircuitGraph V E) (R i_true i_trial : Fin E → F) (phi : Fin V → F)
    (h_ohm : ∀ e : Fin E, R e * i_true e = coboundary G phi e)
    (h_div_eq : ∀ w : Fin V, divergence G i_trial w = divergence G i_true w) :
    finSum E (fun e => R e * sq (i_trial e)) - finSum E (fun e => R e * sq (i_true e)) =
      finSum E (fun e => R e * sq (i_trial e - i_true e))
```

**Mathematical Statement:**
$$\sum_{e=0}^{E-1} R_e\,i_{\text{trial}}(e)^2 - \sum_{e=0}^{E-1} R_e\,i_{\text{true}}(e)^2 = \sum_{e=0}^{E-1} R_e\,\bigl(i_{\text{trial}}(e) - i_{\text{true}}(e)\bigr)^2$$

**How It Is Proved:** First proves Tellegen orthogonality `dot (coboundary G phi) (i_trial - i_true) = 0` (`h_orth`) via `discrete_green_gauss`, `divergence_sub`, and `h_div_eq`. Next applies `m24_weighted_sq_diff (R e)` edge-by-edge inside `finSum`, replaces `R e * i_true e` by `coboundary G phi e` (`h_ohm`), and eliminates both cross-term sums via `h_orth`.

**Physical & Engineering Implications:** Sign-free Pythagorean identity valid for **arbitrary** branch weights $R : \mathrm{Fin}\,E \to F$ (even negative or AC weights!), reused both for Thomson minimum heat (`Theorem 27.5`) and Rayleigh's exact monotonicity gap (`Theorem 27.7`).

### 2.17 `emergent_thomson_minimum_joule_dissipation` (Lines `12083–12112`)

```lean
theorem emergent_thomson_minimum_joule_dissipation {V E : Nat}
    (G : CircuitGraph V E) (R i_true i_trial : Fin E → F) (phi : Fin V → F)
    (h_ohm : ∀ e : Fin E, R e * i_true e = coboundary G phi e)
    (h_div_eq : ∀ w : Fin V, divergence G i_trial w = divergence G i_true w)
    (hR_nonneg : ∀ e : Fin E, (0 : F) ≤ R e) :
    (finSum E (fun e => R e * sq (i_trial e)) - finSum E (fun e => R e * sq (i_true e)) =
       finSum E (fun e => R e * sq (i_trial e - i_true e))) ∧
    (finSum E (fun e => R e * sq (i_true e)) ≤ finSum E (fun e => R e * sq (i_trial e))) ∧
    (∀ e0 : Fin E, (0 : F) < R e0 → i_trial e0 ≠ i_true e0 →
       finSum E (fun e => R e * sq (i_true e)) < finSum E (fun e => R e * sq (i_trial e)))
```

**Mathematical Statement:**
$$P(i_{\text{trial}}) - P(i_{\text{true}}) = \sum_{e} R_e(i_{\text{trial},e} - i_{\text{true},e})^2 \ge 0 \quad (\text{strict } > 0 \text{ if } R_{e_0} > 0 \land i_{\text{trial},e_0} \ne i_{\text{true},e_0})$$

**How It Is Proved:** Combines `m24_thomson_pythagorean_identity` with `mul_nonneg (hR_nonneg e) (sq_nonneg _)` and `finSum_nonneg` to obtain `P(i_true) ≤ P(i_trial)`, and applies `finSum_pos_of_pos_at` with `sq_pos_of_ne_zero` at edge `e0` for strict sub-optimality `P(i_true) < P(i_trial)`.

**Physical & Engineering Implications:** Proves **Theorem 27.5** (Lord Kelvin / Thomson's Minimum-Heat Principle, 1848): nature distributes steady currents among parallel paths so as to **globally minimize Joule heat dissipation** among all KCL-admissible flows.

### 2.18 `emergent_thomson_current_uniqueness` (Lines `12118–12141`)

```lean
theorem emergent_thomson_current_uniqueness {V E : Nat}
    (G : CircuitGraph V E) (R i_true i_trial : Fin E → F) (phi : Fin V → F)
    (h_ohm : ∀ e : Fin E, R e * i_true e = coboundary G phi e)
    (h_div_eq : ∀ w : Fin V, divergence G i_trial w = divergence G i_true w)
    (hR_pos : ∀ e : Fin E, (0 : F) < R e)
    (h_eq_power :
      finSum E (fun e => R e * sq (i_trial e)) = finSum E (fun e => R e * sq (i_true e))) :
    ∀ e : Fin E, i_trial e = i_true e
```

**Mathematical Statement:**
$$(\forall e,\; R_e > 0) \;\land\; (\operatorname{div}_G i_{\text{trial}} = \operatorname{div}_G i_{\text{true}}) \;\land\; P(i_{\text{trial}}) = P(i_{\text{true}}) \implies \forall e,\; i_{\text{trial}}(e) = i_{\text{true}}(e)$$

**How It Is Proved:** For any edge `e`, performs a constructive three-way order split `OrderedField.lt_trichotomy (i_trial e) (i_true e)`. Either strict inequality branch (`<` or `>`) implies `i_trial e ≠ i_true e`, which by the strict clause of `emergent_thomson_minimum_joule_dissipation` forces `P(i_true) < P(i_trial)`, contradicting `h_eq_power` via `lt_irrefl`.

**Physical & Engineering Implications:** Proves **Theorem 27.6**: completely constructive (`Init`-only, zero `Classical.choice`) uniqueness of current distribution in strictly resistive networks.

### 2.19 `emergent_rayleigh_monotonicity_exact_gap` (Lines `12147–12166`)

```lean
theorem emergent_rayleigh_monotonicity_exact_gap {V E : Nat}
    (G : CircuitGraph V E) (R_A R_B i_A i_B : Fin E → F) (phi_A : Fin V → F)
    (h_ohm_A : ∀ e : Fin E, R_A e * i_A e = coboundary G phi_A e)
    (h_div_eq : ∀ w : Fin V, divergence G i_B w = divergence G i_A w) :
    finSum E (fun e => R_B e * sq (i_B e)) - finSum E (fun e => R_A e * sq (i_A e)) =
      finSum E (fun e => (R_B e - R_A e) * sq (i_B e)) +
      finSum E (fun e => R_A e * sq (i_B e - i_A e))
```

**Mathematical Statement:**
$$\sum_{e} R_B(e) i_B(e)^2 - \sum_{e} R_A(e) i_A(e)^2 = \sum_{e} \bigl(R_B(e) - R_A(e)\bigr) i_B(e)^2 + \sum_{e} R_A(e)\bigl(i_B(e) - i_A(e)\bigr)^2$$

**How It Is Proved:** Adds and subtracts the intermediate mixed dissipation $\sum_e R_A(e)\,i_B(e)^2$: the difference $\sum_e R_B i_B^2 - \sum_e R_A i_B^2$ factors directly via `sub_mul` into $\sum_e (R_B - R_A) i_B^2$, while $\sum_e R_A i_B^2 - \sum_e R_A i_A^2$ equals $\sum_e R_A (i_B - i_A)^2$ by `m24_thomson_pythagorean_identity` (viewing $i_B$ as a KCL-compatible trial current for network $A$!).

**Physical & Engineering Implications:** Proves **Theorem 27.7**: goes strictly beyond classical inequality-only proofs of Rayleigh's Law by giving the **exact non-perturbative power shift formula**—decomposed into direct local resistance aging $(R_B - R_A)i_B^2$ plus quadratic Thomson current-rerouting penalty $R_A(i_B - i_A)^2$.

### 2.20 `emergent_rayleigh_resistance_monotonicity` (Lines `12173–12186`)

```lean
theorem emergent_rayleigh_resistance_monotonicity {V E : Nat}
    (G : CircuitGraph V E) (R_A R_B i_A i_B : Fin E → F) (phi_A : Fin V → F)
    (hR_nonneg : ∀ e : Fin E, (0 : F) ≤ R_A e)
    (hR_mono : ∀ e : Fin E, R_A e ≤ R_B e)
    (h_ohm_A : ∀ e : Fin E, R_A e * i_A e = coboundary G phi_A e)
    (h_div_eq : ∀ w : Fin V, divergence G i_B w = divergence G i_A w) :
    finSum E (fun e => R_A e * sq (i_A e)) ≤ finSum E (fun e => R_B e * sq (i_B e))
```

**Mathematical Statement:**
$$(\forall e,\; 0 \le R_A(e) \le R_B(e)) \;\land\; (\operatorname{div}_G i_B = \operatorname{div}_G i_A) \implies \sum_{e} R_A(e) i_A(e)^2 \le \sum_{e} R_B(e) i_B(e)^2$$

**How It Is Proved:** Rewrites the power difference using `emergent_rayleigh_monotonicity_exact_gap` and proves both sums on the right-hand side are non-negative from `hR_mono` (`0 ≤ R_B e - R_A e`), `hR_nonneg` (`0 ≤ R_A e`), and `sq_nonneg`.

**Physical & Engineering Implications:** Proves **Theorem 27.8** (Rayleigh's Resistance Monotonicity Law, 1871): increasing any branch resistance—or severing an interconnect trace ($R_e \to \infty$)—can **never decrease** driving-point resistance or total Joule loss at fixed port current. Essential for worst-case electromigration, PDN IR-drop bounds, and percolation theory.

### 2.21 `emergent_dirichlet_minimum_coenergy` (Lines `12200–12274`)

```lean
theorem emergent_dirichlet_minimum_coenergy {V E : Nat}
    (G : CircuitGraph V E) (G_e i_true : Fin E → F) (phi_true phi_trial : Fin V → F)
    (h_ohm : ∀ e : Fin E, i_true e = G_e e * coboundary G phi_true e)
    (h_bc : ∀ w : Fin V, (phi_trial w - phi_true w) * divergence G i_true w = 0)
    (hG_nonneg : ∀ e : Fin E, (0 : F) ≤ G_e e) :
    (finSum E (fun e => G_e e * sq (coboundary G phi_trial e)) -
       finSum E (fun e => G_e e * sq (coboundary G phi_true e)) =
         finSum E (fun e => G_e e * sq (coboundary G phi_trial e - coboundary G phi_true e))) ∧
    (finSum E (fun e => G_e e * sq (coboundary G phi_true e)) ≤
       finSum E (fun e => G_e e * sq (coboundary G phi_trial e))) ∧
    (∀ e0 : Fin E, (0 : F) < G_e e0 →
       coboundary G phi_trial e0 ≠ coboundary G phi_true e0 →
       finSum E (fun e => G_e e * sq (coboundary G phi_true e)) <
         finSum E (fun e => G_e e * sq (coboundary G phi_trial e)))
```

**Mathematical Statement:**
$$E_{\text{co}}(\phi_{\text{trial}}) - E_{\text{co}}(\phi_{\text{true}}) = \sum_{e} G_e\bigl(d^0_G\phi_{\text{trial}}(e) - d^0_G\phi_{\text{true}}(e)\bigr)^2 \ge 0$$

**How It Is Proved:** Establishes dual orthogonality `dot i_true (coboundary G phi_trial - coboundary G phi_true) = 0` (`h_orth`) by rewriting with `coboundary_sub`, applying `discrete_green_gauss`, and invoking the clamped/KCL boundary condition `h_bc : ∀ w, (phi_trial w - phi_true w) * divergence G i_true w = 0`. Expands `G_e * (d^0 phi_trial)^2 - G_e * (d^0 phi_true)^2` via `m24_weighted_sq_diff`, cancels the cross-terms with `h_orth`, and deduces global minimum and strict uniqueness.

**Physical & Engineering Implications:** Proves **Theorem 27.9** (Dirichlet's Dual Minimum Co-Energy Principle): among all node potential assignments matching clamped voltage terminals, the true Kirchhoff-Ohm potential uniquely minimizes $\sum_e G_e (\Delta\phi_e)^2$—the variational foundation of finite-element / finite-volume electrostatic and MNA nodal solvers.

### 2.22 `emergent_dirichlet_conductance_monotonicity` (Lines `12281–12302`)

```lean
theorem emergent_dirichlet_conductance_monotonicity {V E : Nat}
    (G : CircuitGraph V E) (G_A G_B i_A : Fin E → F) (phi_A phi_B : Fin V → F)
    (hG_nonneg : ∀ e : Fin E, (0 : F) ≤ G_A e)
    (hG_mono : ∀ e : Fin E, G_A e ≤ G_B e)
    (h_ohm_A : ∀ e : Fin E, i_A e = G_A e * coboundary G phi_A e)
    (h_bc : ∀ w : Fin V, (phi_B w - phi_A w) * divergence G i_A w = 0) :
    finSum E (fun e => G_A e * sq (coboundary G phi_A e)) ≤
      finSum E (fun e => G_B e * sq (coboundary G phi_B e))
```

**Mathematical Statement:**
$$(\forall e,\; 0 \le G_A(e) \le G_B(e)) \;\land\; (\text{clamped Dirichlet terminals}) \implies \sum_{e} G_A(e)(d^0_G\phi_A(e))^2 \le \sum_{e} G_B(e)(d^0_G\phi_B(e))^2$$

**How It Is Proved:** Chains Dirichlet's minimum principle on network $A$ with trial potential $\phi_B$ (`∑ G_A (d^0 phi_A)^2 ≤ ∑ G_A (d^0 phi_B)^2`) together with the pointwise conductance inequality `∑ G_A (d^0 phi_B)^2 ≤ ∑ G_B (d^0 phi_B)^2` (`hG_mono` + `sq_nonneg`) via `OrderedField.le_trans`.

**Physical & Engineering Implications:** Proves **Theorem 27.10** (Dual Rayleigh–Dirichlet Conductance Monotonicity): widening metal traces or shorting nodes ($G_A \le G_B$) never decreases effective port conductance under fixed terminal voltages.

### 2.23 `m24_sq_add_expand` (Lines `12304–12312`)

```lean
theorem m24_sq_add_expand (a b : F) :
    sq (a + b) = (sq a + sq b) + (a * b + a * b)
```

**Mathematical Statement:**
$$(a + b)^2 = (a^2 + b^2) + (a b + a b)$$

**How It Is Proved:** Unfolds `sq`, distributes `(a + b) * (a + b)` via `add_mul` and `mul_add`, commutes `b * a` to `a * b`, and regroups via `add_add_add_comm`.

**Physical & Engineering Implications:** Binomial square expansion over `OrderedField F` supporting the Jacobi reflection-mismatch identity.

### 2.24 `m24_sq_sub_expand` (Lines `12314–12327`)

```lean
theorem m24_sq_sub_expand (x y : F) :
    sq (x - y) = (sq x + sq y) - (x * y + x * y)
```

**Mathematical Statement:**
$$(x - y)^2 = (x^2 + y^2) - (x y + x y)$$

**How It Is Proved:** Rewrites `x - y` as `x + (-y)`, expands `(x + (-y))^2`, simplifies `(-y)*(-y) = y*y` via `neg_mul_neg` and `x*(-y) = -(x*y)` via `mul_neg` / `neg_mul`, and regroups via `neg_add`.

**Physical & Engineering Implications:** Exact square-of-difference identity driving both the Prager–Synge pointwise hypercircle expansion and Jacobi's $(R_L - R_s)^2 = (R_s + R_L)^2 - 4 R_s R_L$ factorization.

### 2.25 `m24_hypercircle_pointwise` (Lines `12329–12351`)

```lean
theorem m24_hypercircle_pointwise {r g : F} (hrg : r * g = 1) (di dv : F) :
    r * sq (di - g * dv) = (r * sq di + g * sq dv) - (dv * di + dv * di)
```

**Mathematical Statement:**
$$r \cdot g = 1 \implies r\,(di - g\,dv)^2 = \bigl(r\,di^2 + g\,dv^2\bigr) - 2\,dv\,di$$

**How It Is Proved:** First proves `r * (g * dv)^2 = (r * g) * g * dv^2 = g * dv^2` using `hrg : r * g = 1`, and proves `r * (di * (g * dv)) = (r * g) * (dv * di) = dv * di`. Then expands `r * sq (di - g * dv)` via `m24_sq_sub_expand` and substitutes both simplifications.

**Physical & Engineering Implications:** Pointwise primal-dual constitutive error identity: converts the weighted Ohm's-law residual $r(di - g\,dv)^2$ into primal error energy $r\,di^2$ plus dual error co-energy $g\,dv^2$ minus the bilinear cross-pairing $2\,dv\,di$.

### 2.26 `emergent_prager_synge_hypercircle` (Lines `12361–12418`)

```lean
theorem emergent_prager_synge_hypercircle {V E : Nat}
    (G : CircuitGraph V E) (R G_e i_true i_trial : Fin E → F)
    (phi_true phi_trial : Fin V → F)
    (h_inv : ∀ e : Fin E, R e * G_e e = 1)
    (h_ohm : ∀ e : Fin E, i_true e = G_e e * coboundary G phi_true e)
    (h_div_eq : ∀ w : Fin V, divergence G i_trial w = divergence G i_true w) :
    finSum E (fun e => R e * sq (i_trial e - G_e e * coboundary G phi_trial e)) =
      finSum E (fun e => R e * sq (i_trial e - i_true e)) +
      finSum E (fun e => G_e e * sq (coboundary G phi_trial e - coboundary G phi_true e))
```

**Mathematical Statement:**
$$\sum_{e=0}^{E-1} R_e\bigl(i_{\text{trial}}(e) - G_e\,d^0_G\phi_{\text{trial}}(e)\bigr)^2 = \sum_{e=0}^{E-1} R_e\bigl(i_{\text{trial}}(e) - i_{\text{true}}(e)\bigr)^2 + \sum_{e=0}^{E-1} G_e\bigl(d^0_G\phi_{\text{trial}}(e) - d^0_G\phi_{\text{true}}(e)\bigr)^2$$

**How It Is Proved:** Proves orthogonality `dot (d^0 phi_trial - d^0 phi_true) (i_trial - i_true) = 0` (`h_orth`) via `coboundary_sub`, `discrete_green_gauss`, `divergence_sub`, and `h_div_eq`. Rewrites the observable residual `i_trial e - G_e * d^0 phi_trial e` as `(i_trial e - i_true e) - G_e * (d^0 phi_trial e - d^0 phi_true e)` using `h_ohm`, applies `m24_hypercircle_pointwise (h_inv e)` at every edge, sums over `Fin E`, and annihilates the cross-term via `h_orth`.

**Physical & Engineering Implications:** Proves **Theorem 27.11** (Prager–Synge Hypercircle Theorem on Circuits, 1947): gives an **exact, computable a-posteriori error certificate** for iterative linear/MNA solvers! Even though the exact solution $(i_{\text{true}}, \phi_{\text{true}})$ is unknown, plugging any approximate nodal potential $\phi_{\text{trial}}$ and KCL-projected current $i_{\text{trial}}$ into the left-hand Ohm residual immediately bounds **both** unknown errors simultaneously.

### 2.27 `m24_four_mul_mul` (Lines `12422–12426`)

```lean
theorem m24_four_mul_mul (a b : F) :
    (4 * a) * b = (a * b + a * b) + (a * b + a * b)
```

**Mathematical Statement:**
$$(4 a) b = (a b + a b) + (a b + a b)$$

**How It Is Proved:** Unfolds `4` as `(1 + 1) + (1 + 1)` and distributes right multiplication by `a` and `b` via `add_mul` and `one_mul`.

**Physical & Engineering Implications:** Normalizes `4 * a * b` into a four-leaf additive sum so it cancels cleanly against `(a + b)^2`.

### 2.28 `m24_four_ab_identity` (Lines `12428–12440`)

```lean
theorem m24_four_ab_identity (a b : F) :
    sq (a + b) - (4 * a) * b = sq (b - a)
```

**Mathematical Statement:**
$$(a + b)^2 - (4 a) b = (b - a)^2$$

**How It Is Proved:** Expands `(b - a)^2 + (4 * a) * b` using `m24_sq_sub_expand` and `m24_four_mul_mul`, cancels `-(2ab) + 4ab = +2ab`, recognizes `(a^2 + b^2) + 2ab = (a + b)^2` via `m24_sq_add_expand`, and subtracts `(4 * a) * b`.

**Physical & Engineering Implications:** Algebraic core of impedance matching and reflection coefficients: converts $(R_s + R_L)^2 - 4 R_s R_L$ into the squared impedance mismatch $(R_L - R_s)^2$.

### 2.29 `emergent_jacobi_maximum_power_transfer` (Lines `12452–12543`)

```lean
theorem emergent_jacobi_maximum_power_transfer
    {V_oc R_s R_L v_L i_L : F}
    (hRs : (0 : F) < R_s)
    (hRL : (0 : F) ≤ R_L)
    (h_thev : v_L = V_oc - R_s * i_L)
    (h_load : v_L = R_L * i_L) :
    (i_L = V_oc / (R_s + R_L)) ∧
    (sq V_oc / (4 * R_s) - v_L * i_L =
       (sq V_oc * sq (R_L - R_s)) / ((4 * R_s) * sq (R_s + R_L))) ∧
    (v_L * i_L ≤ sq V_oc / (4 * R_s)) ∧
    ((V_oc ≠ 0 ∧ R_L ≠ R_s) → v_L * i_L < sq V_oc / (4 * R_s)) ∧
    (R_L = R_s → v_L * i_L = sq V_oc / (4 * R_s))
```

**Mathematical Statement:**
$$i_L = \frac{V_{\text{oc}}}{R_s + R_L} \;\land\; \frac{V_{\text{oc}}^2}{4 R_s} - v_L i_L = \frac{V_{\text{oc}}^2 (R_L - R_s)^2}{4 R_s (R_s + R_L)^2} \ge 0 \quad (\text{equality iff } R_L = R_s)$$

**How It Is Proved:** Solves `(R_s + R_L) * i_L = V_oc` from `h_thev` and `h_load` (`R_s + R_L > 0` from `0 < R_s` and `0 ≤ R_L`). Clears the strictly positive denominator `(4 * R_s) * (R_s + R_L)^2` via `eq_of_mul_right_cancel hD_ne`, reducing the power deficit numerator to `V_oc^2 * ((R_s + R_L)^2 - 4 * R_s * R_L)`, which equals `V_oc^2 * (R_L - R_s)^2` by `m24_four_ab_identity`. Deduces `v_L * i_L ≤ V_oc^2 / (4 * R_s)`, strict `<` when `V_oc ≠ 0 ∧ R_L ≠ R_s`, and exact `=` when `R_L = R_s`.

**Physical & Engineering Implications:** Proves **Theorem 27.12** (Moritz von Jacobi's Maximum Power Transfer Theorem, 1840, with Exact Reflection-Mismatch Formula): Writing the voltage reflection coefficient as $\Gamma = (R_L - R_s)/(R_L + R_s)$, delivered load power satisfies $P_L = P_{\text{avail}}(1 - \Gamma^2)$ identically, peaking uniquely at $R_L = R_s$ without a single derivative.

### 2.30 `emergent_jacobi_efficiency_fifty_percent_law` (Lines `12552–12601`)

```lean
theorem emergent_jacobi_efficiency_fifty_percent_law
    {V_oc R_s R_L v_L i_L : F}
    (hRs : (0 : F) < R_s)
    (hRL : (0 : F) ≤ R_L)
    (h_thev : v_L = V_oc - R_s * i_L)
    (h_load : v_L = R_L * i_L) :
    (V_oc * i_L = R_s * sq i_L + v_L * i_L) ∧
    (R_L = R_s → V_oc * i_L = 2 * (v_L * i_L)) ∧
    (V_oc ≠ 0 → (R_s * sq i_L < v_L * i_L ↔ R_s < R_L))
```

**Mathematical Statement:**
$$V_{\text{oc}} i_L = R_s i_L^2 + v_L i_L \;\land\; \bigl(R_L = R_s \implies V_{\text{oc}} i_L = 2 v_L i_L\bigr) \;\land\; \bigl(V_{\text{oc}} \ne 0 \implies (R_s i_L^2 < v_L i_L \iff R_s < R_L)\bigr)$$

**How It Is Proved:** Proves `V_oc * i_L = R_s * i_L^2 + v_L * i_L` by substituting `V_oc = v_L + R_s * i_L` from `h_thev`. When `R_L = R_s`, `v_L * i_L = R_s * i_L^2`, giving `V_oc * i_L = 2 * (v_L * i_L)`. When `V_oc ≠ 0`, Theorem 27.12 guarantees `i_L ≠ 0` so `i_L^2 > 0`; cancelling `i_L^2 > 0` proves `R_s * i_L^2 < R_L * i_L^2 ↔ R_s < R_L`.

**Physical & Engineering Implications:** Proves **Theorem 27.13** (Jacobi's Power-vs-Efficiency Dilemma): matching $R_L = R_s$ maximizes RF/sensor signal power at **50% efficiency**, whereas utility grids and EV traction inverters requiring $> 50\%$ efficiency **must** operate in the light-loading regime $R_L \gg R_s$ ($R_s < R_L$), trading peak power capacity for low internal $I^2 R_s$ losses.