# Module 14: Coupled Two-Winding Saturating Ferromagnetic Transformer & Coupled Discrete Gradient

## Visual Proof & Implication Series (Module 14)

### 1. Labeled Educational Infographic — Nonlinear Convex Co-Energy, Bregman Gaps, Barkhausen Hysteresis & Telegrapher Wavecones (Modules 8–20)
![Module 14 Educational Infographic](../../graphics/infographic_10_bregman_hysteresis_wavecones_m08_m20.jpg)

### 2. Three-Panel Quantitative Step-by-Step Proof & Implication Storyboard
![Module 14 3-Panel Visual Proof Storyboard](../../graphics/proof_series_m14.png)

### 3. Physical Domain & Hardware Architecture Plate
![Module 14 Physical Architecture Plate](../../graphics/m11_16_transformer_mmf_barkhausen_pinning.jpg)

> **Lean 4.15.0 Module Source**: [`lean/modules/Module_14_Coupled_Two_Winding_Saturating_Ferromagnetic_Tra.lean`](../../lean/modules/Module_14_Coupled_Two_Winding_Saturating_Ferromagnetic_Tra.lean) (351 lines, **8 machine-verified theorems**, `0 sorryAx`, `0 Classical.choice`)


**Source File**: ``axiomatic_circuits.lean`` (Lines 3281–3631)  
**Lean Section**: `SaturatingTransformerModule`  
**Declarations**: 8 Definitions, 0 Structures, 8 Theorems (100% documented below)

![Ferroelectric, Hysteresis & Semiconductor Physics](../../graphics/fig_03_semiconductor_ferroelectric_electrochem.jpg)

## Intuitive Visual Walkthrough

When two copper windings with turn counts $N_1$ and $N_2$ wrap around a shared ferromagnetic core, textbooks frequently postulate a symmetric mutual inductance matrix $M_{12} = M_{21}$ by appealing to an external magnetic energy functional. Module 14 derives transformer reciprocity, global Jacobian invertibility, and exact large-signal discrete energy conservation directly from **Ampère's shared-core magnetomotive force (MMF) superposition** $\mathcal{F}(i_1, i_2) = N_1 i_1 + N_2 i_2$ with **zero assumed energy or Hamiltonian postulates**:

1. **Emergent Cross-Winding Reciprocity ($M_{12} = M_{21}$)**: Primary flux linkage $\Phi_1 = L_{\ell 1} i_1 + N_1 \varphi_c(\mathcal{F})$ and secondary flux linkage $\Phi_2 = L_{\ell 2} i_2 + N_2 \varphi_c(\mathcal{F})$ share the same scalar core flux $\varphi_c(\mathcal{F})$. Differentiating $\Phi_1$ with respect to $i_2$ yields $N_1 (N_2 \varphi_c'(\mathcal{F}))$, while differentiating $\Phi_2$ with respect to $i_1$ yields $N_2 (N_1 \varphi_c'(\mathcal{F}))$. By pure commutativity and associativity of multiplication in `OrderedField F`, $M_{12}(\mathcal{F}) = M_{21}(\mathcal{F})$ holds identically at every saturation level.
2. **Leakage Regularization & Cauchy-Schwarz Determinant Cancellation**: An ideal leakage-free transformer ($L_{\ell 1} = L_{\ell 2} = 0$) has a rank-1 inductance matrix $\varphi_c' \mathbf{N}\mathbf{N}^\top$ whose determinant vanishes identically, creating a singular DAE. Including physical leakage inductances $L_{\ell 1}, L_{\ell 2} > 0$ cancels the quadratic $(N_1 N_2 \varphi_c')^2$ terms in $\det \mathbf{L}_{\mathrm{inc}}$, leaving the strictly positive affine determinant $L_{\ell 1} L_{\ell 2} + (L_{\ell 1} N_2^2 + L_{\ell 2} N_1^2)\varphi_c' > 0$ even in deep saturation ($\varphi_c' \to 0$).
3. **Coupled Gonzalez Discrete Gradient**: Across a large time step $(i_{1,0}, i_{2,0}) \to (i_{1,1}, i_{2,1})$, naive midpoint averaging accurately integrates quadratic leakage energy $\frac{1}{2} L_{\ell k} i_k^2$ but fails to match the nonlinear core secant $\overline{\mathcal{F}}(\mathcal{F}_0, \mathcal{F}_1) \Delta \varphi_c = \Delta U_c$. Module 14 adds a leakage-compliant correction $\gamma (N_k / L_{\ell k})$ to each winding's midpoint current so that $L_{\ell k}$ cancels in the cross-product and both windings combine onto the strictly non-vanishing denominator $D_{\mathrm{sec}} = \Delta \mathcal{F} + (N_1^2 / L_{\ell 1} + N_2^2 / L_{\ell 2})\Delta \varphi_c$, yielding exact step energy conservation $\bar{i}_1 \Delta \Phi_1 + \bar{i}_2 \Delta \Phi_2 = \Delta U_{\mathrm{tx}}$.

```mermaid
flowchart TD
    I1["Primary Current i1 (Turns N1, Leakage Ll1 > 0)"] --> MMF["Shared-Core Ampere MMF: F = N1*i1 + N2*i2"]
    I2["Secondary Current i2 (Turns N2, Leakage Ll2 > 0)"] --> MMF
    MMF --> CORE["Saturating Core Flux: phi_c(F) and Core Energy U_c(F)"]
    CORE --> RECIP["Emergent Reciprocity: M12 = N1*(N2*dphi_c) = N2*(N1*dphi_c) = M21"]
    CORE --> DET["Cauchy-Schwarz Det Cancellation: det L_inc = Ll1*Ll2 + (Ll1*N2^2 + Ll2*N1^2)*dphi_c > 0"]
    CORE --> GRAD["Coupled Secant Correction gamma / D_sec (D_sec != 0 for F1 != F0)"]
    GRAD --> CONS["Exact 2-Port Discrete Gradient: iBar1*dPhi1 + iBar2*dPhi2 = dU_tx"]
```

## Foundational Rigor: What Is NOT Assumed vs. Root Axioms Used

- **What Is NOT Assumed**: Zero postulated mutual-inductance symmetry ($M_{12} = M_{21}$ is *derived*, never assumed), zero assumed multi-port magnetic energy potential, zero ideal-transformer DAE singularities, and zero differential calculus in discrete time stepping.
- **Root Axioms & Mechanisms Used**: Ampère's shared-core magnetomotive force superposition $\mathcal{F}(i_1, i_2) = N_1 i_1 + N_2 i_2$, physical winding leakage inductances $L_{\ell 1}, L_{\ell 2} > 0$, and a leakage-weighted two-port Gonzalez secant discrete gradient over `OrderedField F`.

## Structures & Definitions

### `txMMF` (`def`, Lines 3288–3289)

```lean
def txMMF (N1 N2 i1 i2 : F) : F :=
  N1 * i1 + N2 * i2
```

- **Mathematical Formulation**: $$\mathcal{F}(i_1, i_2) = N_1 i_1 + N_2 i_2$$
- **Physical Role**: Ampère's circuital magnetomotive force (MMF) driving magnetic flux around a shared closed ferromagnetic core linked by primary turns $N_1$ and secondary turns $N_2$.

### `txPhi1` (`def`, Lines 3294–3295)

```lean
def txPhi1 (Ll1 N1 N2 : F) (phi_c : F → F) (i1 i2 : F) : F :=
  Ll1 * i1 + N1 * phi_c (txMMF N1 N2 i1 i2)
```

- **Mathematical Formulation**: $$\Phi_1(i_1, i_2) = L_{\ell 1} i_1 + N_1 \varphi_c(N_1 i_1 + N_2 i_2)$$
- **Physical Role**: Total primary flux linkage combining uncoupled window/air leakage inductance $L_{\ell 1} > 0$ with $N_1$ turns linking the saturating core flux $\varphi_c(\mathcal{F})$.

### `txPhi2` (`def`, Lines 3298–3299)

```lean
def txPhi2 (Ll2 N1 N2 : F) (phi_c : F → F) (i1 i2 : F) : F :=
  Ll2 * i2 + N2 * phi_c (txMMF N1 N2 i1 i2)
```

- **Mathematical Formulation**: $$\Phi_2(i_1, i_2) = L_{\ell 2} i_2 + N_2 \varphi_c(N_1 i_1 + N_2 i_2)$$
- **Physical Role**: Total secondary flux linkage combining secondary leakage inductance $L_{\ell 2} > 0$ with $N_2$ turns linking the shared saturating core flux $\varphi_c(\mathcal{F})$.

### `txStoredEnergy` (`def`, Lines 3303–3304)

```lean
def txStoredEnergy (Ll1 Ll2 N1 N2 : F) (U_c : F → F) (i1 i2 : F) : F :=
  ((Ll1 * sq i1) / 2 + (Ll2 * sq i2) / 2) + U_c (txMMF N1 N2 i1 i2)
```

- **Mathematical Formulation**: $$U_{\mathrm{tx}}(i_1, i_2) = \frac{1}{2} L_{\ell 1} i_1^2 + \frac{1}{2} L_{\ell 2} i_2^2 + U_c(N_1 i_1 + N_2 i_2)$$
- **Physical Role**: Total reversible magnetic co-energy/stored energy partitioned into linear primary/secondary leakage magnetic field energy and nonlinear core energy $U_c(\mathcal{F})$.

### `txSecantDenom` (`def`, Lines 3388–3391)

```lean
def txSecantDenom (Ll1 Ll2 N1 N2 : F) (phi_c : F → F) (i1_0 i2_0 i1_1 i2_1 : F) : F :=
  (txMMF N1 N2 i1_1 i2_1 - txMMF N1 N2 i1_0 i2_0) +
    (sq N1 / Ll1 + sq N2 / Ll2) *
      (phi_c (txMMF N1 N2 i1_1 i2_1) - phi_c (txMMF N1 N2 i1_0 i2_0))
```

- **Mathematical Formulation**: $$D_{\mathrm{sec}}(i_{1,0}, i_{2,0}, i_{1,1}, i_{2,1}) = \Delta \mathcal{F} + \left(\frac{N_1^2}{L_{\ell 1}} + \frac{N_2^2}{L_{\ell 2}}\right) \Delta \varphi_c$$
- **Physical Role**: Leakage-weighted MMF secant projection denominator across a finite time step $(i_{1,0}, i_{2,0}) \to (i_{1,1}, i_{2,1})$, where $\Delta \mathcal{F} = \mathcal{F}_1 - \mathcal{F}_0$ and $\Delta \varphi_c = \varphi_c(\mathcal{F}_1) - \varphi_c(\mathcal{F}_0)$.

### `txGamma` (`def`, Lines 3441–3448)

```lean
def txGamma [DecidableEq F] (Ll1 Ll2 N1 N2 : F) (phi_c : F → F) (F_bar : F → F → F)
    (i1_0 i2_0 i1_1 i2_1 : F) : F :=
  if txMMF N1 N2 i1_1 i2_1 = txMMF N1 N2 i1_0 i2_0 then 0
  else
    ((F_bar (txMMF N1 N2 i1_0 i2_0) (txMMF N1 N2 i1_1 i2_1) -
        (txMMF N1 N2 i1_1 i2_1 + txMMF N1 N2 i1_0 i2_0) / 2) *
      (phi_c (txMMF N1 N2 i1_1 i2_1) - phi_c (txMMF N1 N2 i1_0 i2_0))) /
    txSecantDenom Ll1 Ll2 N1 N2 phi_c i1_0 i2_0 i1_1 i2_1
```

- **Mathematical Formulation**: $$\gamma = \begin{cases} 0, & \mathcal{F}_1 = \mathcal{F}_0, \\ \dfrac{\left(\overline{\mathcal{F}}(\mathcal{F}_0, \mathcal{F}_1) - \frac{\mathcal{F}_1 + \mathcal{F}_0}{2}\right)\Delta \varphi_c}{\Delta \mathcal{F} + \left(\frac{N_1^2}{L_{\ell 1}} + \frac{N_2^2}{L_{\ell 2}}\right)\Delta \varphi_c}, & \mathcal{F}_1 \neq \mathcal{F}_0 \end{cases}$$
- **Physical Role**: Singularity-free coupled nonlinear MMF secant correction scalar reconciling implicit-midpoint quadratic leakage energy with the exact nonlinear core secant $\overline{\mathcal{F}}(\mathcal{F}_0, \mathcal{F}_1)$.

### `txIBar1` (`def`, Lines 3451–3453)

```lean
def txIBar1 [DecidableEq F] (Ll1 Ll2 N1 N2 : F) (phi_c : F → F) (F_bar : F → F → F)
    (i1_0 i2_0 i1_1 i2_1 : F) : F :=
  (i1_1 + i1_0) / 2 + txGamma Ll1 Ll2 N1 N2 phi_c F_bar i1_0 i2_0 i1_1 i2_1 * (N1 / Ll1)
```

- **Mathematical Formulation**: $$\bar{i}_1 = \frac{i_{1,1} + i_{1,0}}{2} + \gamma \frac{N_1}{L_{\ell 1}}$$
- **Physical Role**: Coupled discrete-gradient primary winding path-average current, adding an $N_1 / L_{\ell 1}$ leakage-compliant correction to the implicit midpoint current.

### `txIBar2` (`def`, Lines 3456–3458)

```lean
def txIBar2 [DecidableEq F] (Ll1 Ll2 N1 N2 : F) (phi_c : F → F) (F_bar : F → F → F)
    (i1_0 i2_0 i1_1 i2_1 : F) : F :=
  (i2_1 + i2_0) / 2 + txGamma Ll1 Ll2 N1 N2 phi_c F_bar i1_0 i2_0 i1_1 i2_1 * (N2 / Ll2)
```

- **Mathematical Formulation**: $$\bar{i}_2 = \frac{i_{2,1} + i_{2,0}}{2} + \gamma \frac{N_2}{L_{\ell 2}}$$
- **Physical Role**: Coupled discrete-gradient secondary winding path-average current, adding an $N_2 / L_{\ell 2}$ leakage-compliant correction to the implicit midpoint current.



## Complete Theorem Reference (100% Coverage — 8/8 Theorems)

### `transformer_emergent_reciprocity` (Lines 3310–3312)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 3310):
```lean
theorem transformer_emergent_reciprocity (N1 N2 dphi_c : F) :
    N1 * (N2 * dphi_c) = N2 * (N1 * dphi_c)
```

**Mathematical Formulation**:
$$M_{12}(\mathcal{F}) := N_1 \left(N_2 \varphi_c'(\mathcal{F})\right) = N_2 \left(N_1 \varphi_c'(\mathcal{F})\right) =: M_{21}(\mathcal{F})$$

**How It Is Proved**:
Proved in a single three-step algebraic rewrite over `OrderedField F` (`rw [← mul_assoc N1 N2 dphi_c, mul_comm N1 N2, mul_assoc N2 N1 dphi_c]`). Because both windings drive the single shared core scalar MMF $\mathcal{F} = N_1 i_1 + N_2 i_2$, the cross-partial derivatives $\partial \Phi_1 / \partial i_2$ and $\partial \Phi_2 / \partial i_1$ factor through $N_1 (N_2 \varphi_c')$ and $N_2 (N_1 \varphi_c')$. Reassociating and commuting $N_1$ with $N_2$ establishes $M_{12} = M_{21}$ without invoking Green's reciprocity theorem, a postulated energy potential, or Lagrangian/Hamiltonian mechanics.

**Physical & Engineering Implications**:
Guarantees that incremental mutual inductance matrix symmetry $\mathbf{L}_{\mathrm{inc}}^\top = \mathbf{L}_{\mathrm{inc}}$ holds at every instantaneous operating point—even under asymmetric winding turns ($N_1 \neq N_2$) and severe B-H saturation—ensuring symmetric Jacobian blocks in Modified Nodal Analysis (MNA) SPICE solvers.

### `transformer_inductance_pos_def` (Lines 3320–3336)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 3320):
```lean
theorem transformer_inductance_pos_def {Ll1 Ll2 dphi_c : F} (N1 N2 : F) {xi1 xi2 : F}
    (hLl1 : (0 : F) < Ll1) (hLl2 : (0 : F) < Ll2) (hdphi : (0 : F) ≤ dphi_c)
    (hxi : xi1 ≠ 0 ∨ xi2 ≠ 0) :
    (0 : F) < (Ll1 * sq xi1 + Ll2 * sq xi2) + dphi_c * sq (N1 * xi1 + N2 * xi2)
```

**Mathematical Formulation**:
$$L_{\ell 1} > 0,\; L_{\ell 2} > 0,\; \varphi_c' \ge 0,\; (\xi_1, \xi_2) \neq (0, 0) \implies \left(L_{\ell 1} \xi_1^2 + L_{\ell 2} \xi_2^2\right) + \varphi_c' (N_1 \xi_1 + N_2 \xi_2)^2 > 0$$

**How It Is Proved**:
First establishes non-negativity of the rank-1 shared-core quadratic term $0 \le \varphi_c' (N_1 \xi_1 + N_2 \xi_2)^2$ (`h_core`) via `mul_nonneg hdphi (sq_nonneg _)`. Next performs disjunctive case analysis (`cases hxi`) on $\xi_1 \neq 0 \lor \xi_2 \neq 0$: in the left branch, `sq_pos_of_ne_zero h1` and `OrderedField.mul_pos hLl1` yield $L_{\ell 1} \xi_1^2 > 0$ while $L_{\ell 2} \xi_2^2 \ge 0$; in the right branch, the symmetric inequality gives $L_{\ell 2} \xi_2^2 > 0$ while $L_{\ell 1} \xi_1^2 \ge 0$. Combining `h_leak > 0` with `h_core >= 0` via `add_pos_of_pos_of_nonneg` completes the strict positive-definiteness proof.

**Physical & Engineering Implications**:
Eliminates the classical ideal-transformer DAE index singularity: physical air/window leakage inductances $L_{\ell 1}, L_{\ell 2} > 0$ regularize the rank-1 core matrix $\varphi_c' \mathbf{N}\mathbf{N}^\top$ along zero-MMF counter-current modes ($N_1 \xi_1 + N_2 \xi_2 = 0$) and deep core saturation ($\varphi_c' \to 0$), making $\boldsymbol{\xi}^\top \mathbf{L}_{\mathrm{inc}} \boldsymbol{\xi} > 0$ globally.

### `transformer_det_expand` (Lines 3341–3369)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 3341):
```lean
theorem transformer_det_expand (Ll1 Ll2 N1 N2 dphi_c : F) :
    (Ll1 + sq N1 * dphi_c) * (Ll2 + sq N2 * dphi_c) - sq (N1 * (N2 * dphi_c)) =
      Ll1 * Ll2 + (Ll1 * sq N2 + Ll2 * sq N1) * dphi_c
```

**Mathematical Formulation**:
$$\det \mathbf{L}_{\mathrm{inc}} = \left(L_{\ell 1} + N_1^2 \varphi_c'\right)\left(L_{\ell 2} + N_2^2 \varphi_c'\right) - \left(N_1 (N_2 \varphi_c')\right)^2 = L_{\ell 1} L_{\ell 2} + \left(L_{\ell 1} N_2^2 + L_{\ell 2} N_1^2\right)\varphi_c'$$

**How It Is Proved**:
Constructs an auxiliary cancellation lemma `h_cancel` unfolding `sq` and applying four-factor multiplication permutations (`mul_mul_mul_comm` and `mul_assoc`) to prove $(N_1^2 \varphi_c')(N_2^2 \varphi_c') = (N_1 (N_2 \varphi_c'))^2$. A structured `calc` chain then expands the $2 \times 2$ determinant product via `add_mul` and `mul_add`, substitutes `h_cancel`, annihilates the quadratic core term $(N_1 N_2 \varphi_c')^2$ via `add_sub_cancel`, and factors $\varphi_c'$ out of the remaining cross-leakage terms using `← add_mul`.

**Physical & Engineering Implications**:
Reveals that $\det \mathbf{L}_{\mathrm{inc}}(\mathcal{F})$ is strictly affine—not quadratic—in the nonlinear core differential permeance $\varphi_c'(\mathcal{F})$. The exact Cauchy-Schwarz cancellation of $N_1^2 N_2^2 (\varphi_c')^2$ prevents numerical overflow when Permeability $\mu_r \sim 10^5$ in nanocrystalline and grain-oriented silicon steel cores.

### `transformer_det_pos` (Lines 3376–3384)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 3376):
```lean
theorem transformer_det_pos {Ll1 Ll2 dphi_c : F} (N1 N2 : F)
    (hLl1 : (0 : F) < Ll1) (hLl2 : (0 : F) < Ll2) (hdphi : (0 : F) ≤ dphi_c) :
    (0 : F) < Ll1 * Ll2 + (Ll1 * sq N2 + Ll2 * sq N1) * dphi_c
```

**Mathematical Formulation**:
$$L_{\ell 1} > 0,\; L_{\ell 2} > 0,\; \varphi_c' \ge 0 \implies \det \mathbf{L}_{\mathrm{inc}} = L_{\ell 1} L_{\ell 2} + \left(L_{\ell 1} N_2^2 + L_{\ell 2} N_1^2\right)\varphi_c' > 0$$

**How It Is Proved**:
Applies `OrderedField.mul_pos hLl1 hLl2` to establish a strictly positive leakage floor $L_{\ell 1} L_{\ell 2} > 0$ (`h_ll`), then proves non-negativity of the cross-turns coefficient $L_{\ell 1} N_2^2 + L_{\ell 2} N_1^2 \ge 0$ (`h_coeff`) via `add_nonneg`, `mul_nonneg`, and `sq_nonneg`. Multiplying `h_coeff` by `hdphi` ($0 \le \varphi_c'$) and invoking `add_pos_of_pos_of_nonneg` proves strict determinant positivity.

**Physical & Engineering Implications**:
Certifies unconditional non-singularity of the $2 \times 2$ incremental inductance matrix across all current regimes, including catastrophic DC-bias saturation events (geomagnetic induced currents or converter flux-walking) where $\varphi_c' \to 0$ reduces $\det \mathbf{L}_{\mathrm{inc}}$ smoothly to $L_{\ell 1} L_{\ell 2} > 0$.

### `txSecantDenom_ne_zero` (Lines 3395–3437)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 3395):
```lean
theorem txSecantDenom_ne_zero {Ll1 Ll2 : F} (N1 N2 : F) {phi_c : F → F}
    {i1_0 i2_0 i1_1 i2_1 : F}
    (hLl1 : (0 : F) < Ll1) (hLl2 : (0 : F) < Ll2)
    (hMono : ∀ f0 f1 : F, f0 < f1 → phi_c f0 < phi_c f1)
    (hNe : txMMF N1 N2 i1_1 i2_1 ≠ txMMF N1 N2 i1_0 i2_0) :
    txSecantDenom Ll1 Ll2 N1 N2 phi_c i1_0 i2_0 i1_1 i2_1 ≠ 0
```

**Mathematical Formulation**:
$$L_{\ell 1} > 0,\; L_{\ell 2} > 0,\; \varphi_c \text{ strictly monotone},\; \mathcal{F}_1 \neq \mathcal{F}_0 \implies \Delta \mathcal{F} + \left(\frac{N_1^2}{L_{\ell 1}} + \frac{N_2^2}{L_{\ell 2}}\right)\Delta \varphi_c \neq 0$$

**How It Is Proved**:
Unfolds `txSecantDenom` and proves non-negativity of the leakage-reluctance multiplier $K = N_1^2 / L_{\ell 1} + N_2^2 / L_{\ell 2} \ge 0$ (`hK`) via `div_eq_mul_inv`, `sq_nonneg`, and `inv_pos`. It then performs trichotomy analysis (`OrderedField.lt_trichotomy`) on $\mathcal{F}_0$ versus $\mathcal{F}_1$: (1) if $\mathcal{F}_0 < \mathcal{F}_1$, strict monotonicity `hMono` gives $\Delta \mathcal{F} > 0$ and $\Delta \varphi_c > 0$, so `ne_of_gt` proves $D_{\mathrm{sec}} > 0$; (2) $\mathcal{F}_0 = \mathcal{F}_1$ contradicts `hNe`; (3) if $\mathcal{F}_1 < \mathcal{F}_0$, assuming $D_{\mathrm{sec}} = 0$ and negating both sides yields $0 < -D_{\mathrm{sec}} = -0 = 0$, contradicting `OrderedField.lt_irrefl 0`.

**Physical & Engineering Implications**:
Proves that the coupled Gonzalez discrete-gradient denominator can never vanish during any non-trivial core MMF transition ($\mathcal{F}_1 \neq \mathcal{F}_0$), guaranteeing zero division-by-zero exceptions in large-time-step implicit transformer solvers.

### `txIBar_eq_midpoint_of_mmf_eq` (Lines 3463–3477)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 3463):
```lean
theorem txIBar_eq_midpoint_of_mmf_eq [DecidableEq F]
    (Ll1 Ll2 N1 N2 : F) (phi_c : F → F) (F_bar : F → F → F)
    {i1_0 i2_0 i1_1 i2_1 : F}
    (hEq : txMMF N1 N2 i1_1 i2_1 = txMMF N1 N2 i1_0 i2_0) :
    txGamma Ll1 Ll2 N1 N2 phi_c F_bar i1_0 i2_0 i1_1 i2_1 = 0 ∧
    txIBar1 Ll1 Ll2 N1 N2 phi_c F_bar i1_0 i2_0 i1_1 i2_1 = (i1_1 + i1_0) / 2 ∧
    txIBar2 Ll1 Ll2 N1 N2 phi_c F_bar i1_0 i2_0 i1_1 i2_1 = (i2_1 + i2_0) / 2
```

**Mathematical Formulation**:
$$\mathcal{F}_1 = \mathcal{F}_0 \implies \gamma = 0 \;\land\; \bar{i}_1 = \frac{i_{1,1} + i_{1,0}}{2} \;\land\; \bar{i}_2 = \frac{i_{2,1} + i_{2,0}}{2}$$

**How It Is Proved**:
Unfolds `txGamma` and rewrites the decidable conditional `if txMMF ... = txMMF ...` via `if_pos hEq` to obtain $\gamma = 0$ (`hg`). Substituting `hg` into `txIBar1` and `txIBar2` and simplifying with `zero_mul` and `add_zero` reduces both effective winding currents identically to the arithmetic midpoints $(i_{1,1} + i_{1,0})/2$ and $(i_{2,1} + i_{2,0})/2$.

**Physical & Engineering Implications**:
Shows that during pure load-transfer / counter-current transients where $N_1 \Delta i_1 + N_2 \Delta i_2 = 0$ (as in balanced push-pull or flyback commutation intervals with constant magnetizing MMF), the nonlinear discrete-gradient scheme collapses automatically to the classical second-order Implicit Midpoint Rule.

### `tx_single_winding_work_decomp` (Lines 3480–3511)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 3480):
```lean
theorem tx_single_winding_work_decomp {Ll : F} (N i0 i1 gamma dPhi_c : F) (hLl : Ll ≠ 0) :
    ((i1 + i0) / 2 + gamma * (N / Ll)) * (Ll * (i1 - i0) + N * dPhi_c) =
      ((Ll * sq i1) / 2 - (Ll * sq i0) / 2) +
        ((N * ((i1 + i0) / 2)) * dPhi_c + gamma * (N * (i1 - i0) + (sq N / Ll) * dPhi_c))
```

**Mathematical Formulation**:
$$L_{\ell} \neq 0 \implies \left(\frac{i_1 + i_0}{2} + \gamma \frac{N}{L_{\ell}}\right)\left(L_{\ell}(i_1 - i_0) + N \Delta \varphi_c\right) = \left(\frac{L_{\ell} i_1^2}{2} - \frac{L_{\ell} i_0^2}{2}\right) + \left(N \frac{i_1 + i_0}{2}\Delta \varphi_c + \gamma\left(N(i_1 - i_0) + \frac{N^2}{L_{\ell}}\Delta \varphi_c\right)\right)$$

**How It Is Proved**:
Expands the $2 \times 2$ binomial product into four sub-lemmas: `t_ac` applies `midpoint_quadratic_diff` to convert $((i_1 + i_0)/2) \cdot L_{\ell}(i_1 - i_0)$ into exact quadratic leakage energy $\Delta(\frac{1}{2} L_{\ell} i^2)$; `t_ad` regroups the midpoint MMF core work; `t_bc` cancels $L_{\ell}^{-1} L_{\ell} = 1$ via `div_mul_cancel N hLl` so the cross-term $\gamma (N / L_{\ell}) L_{\ell} \Delta i$ cleanly becomes $\gamma N \Delta i$ without $L_{\ell}$; and `t_bd` forms $\gamma (N^2 / L_{\ell}) \Delta \varphi_c$. A final `calc` block reassociates the four pieces into leakage energy difference plus core+correction terms.

**Physical & Engineering Implications**:
Provides the key algebraic mechanism enabling energy-conserving multi-winding transformer discretization: scaling the $\gamma$ correction inversely by $L_{\ell}$ makes $L_{\ell}$ cancel in the cross-work term $\gamma (N/L_{\ell}) \cdot L_{\ell} \Delta i = \gamma N \Delta i$, aligning both windings onto the single shared MMF denominator $D_{\mathrm{sec}}$.

### `transformer_coupled_discrete_gradient` (Lines 3520–3628)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 3520):
```lean
theorem transformer_coupled_discrete_gradient [DecidableEq F]
    {Ll1 Ll2 : F} (N1 N2 : F) {phi_c U_c : F → F} {F_bar : F → F → F}
    (hLl1 : (0 : F) < Ll1) (hLl2 : (0 : F) < Ll2)
    (hCore : NonlinearIndLaw phi_c U_c F_bar)
    (hMono : ∀ f0 f1 : F, f0 < f1 → phi_c f0 < phi_c f1) :
    (∀ i1 i2 : F,
      txIBar1 Ll1 Ll2 N1 N2 phi_c F_bar i1 i2 i1 i2 = i1 ∧
      txIBar2 Ll1 Ll2 N1 N2 phi_c F_bar i1 i2 i1 i2 = i2) ∧
    (∀ i1_0 i2_0 i1_1 i2_1 : F,
      txIBar1 Ll1 Ll2 N1 N2 phi_c F_bar i1_0 i2_0 i1_1 i2_1 *
        (txPhi1 Ll1 N1 N2 phi_c i1_1 i2_1 - txPhi1 Ll1 N1 N2 phi_c i1_0 i2_0) +
      txIBar2 Ll1 Ll2 N1 N2 phi_c F_bar i1_0 i2_0 i1_1 i2_1 *
        (txPhi2 Ll2 N1 N2 phi_c i1_1 i2_1 - txPhi2 Ll2 N1 N2 phi_c i1_0 i2_0) =
      txStoredEnergy Ll1 Ll2 N1 N2 U_c i1_1 i2_1 -
        txStoredEnergy Ll1 Ll2 N1 N2 U_c i1_0 i2_0)
```

**Mathematical Formulation**:
$$\begin{aligned} (1)\;& \bar{i}_1(i_1, i_2, i_1, i_2) = i_1 \;\land\; \bar{i}_2(i_1, i_2, i_1, i_2) = i_2, \\ (2)\;& \bar{i}_1 \left(\Phi_1(i_{1,1}, i_{2,1}) - \Phi_1(i_{1,0}, i_{2,0})\right) + \bar{i}_2 \left(\Phi_2(i_{1,1}, i_{2,1}) - \Phi_2(i_{1,0}, i_{2,0})\right) = U_{\mathrm{tx}}(i_{1,1}, i_{2,1}) - U_{\mathrm{tx}}(i_{1,0}, i_{2,0}) \end{aligned}$$

**How It Is Proved**:
Splits into two conjunctions via `refine ⟨?_, ?_⟩`. Part (1) invokes `txIBar_eq_midpoint_of_mmf_eq` on `rfl` ($\mathcal{F}(i_1, i_2) = \mathcal{F}(i_1, i_2)$) and simplifies $(x + x)/2 = x$ (`h_half_diag` via `two_ne_zero`). Part (2) expands $\Delta \Phi_1$ and $\Delta \Phi_2$, applies `tx_single_winding_work_decomp` simultaneously to Winding 1 (`hLl1_ne`) and Winding 2 (`hLl2_ne`), regroups the two leakage differences via `sub_add_sub_comm` (`h_leak_sum`), sums the midpoint and $\gamma$-weighted MMF contributions into $(( \mathcal{F}_1 + \mathcal{F}_0)/2)\Delta \varphi_c + \gamma D_{\mathrm{sec}}$ (`h_core_combine`), and performs `by_cases hEq : txMMF ... = txMMF ...`. When $\mathcal{F}_1 = \mathcal{F}_0$, both sides of core work evaluate to $0$; when $\mathcal{F}_1 \neq \mathcal{F}_0$, `txSecantDenom_ne_zero` enables `div_mul_cancel _ h_den_ne`, cancelling the midpoint MMF term and leaving $\overline{\mathcal{F}}(\mathcal{F}_0, \mathcal{F}_1)\Delta \varphi_c = U_c(\mathcal{F}_1) - U_c(\mathcal{F}_0)$ via `hCore.secant_eq`.

**Physical & Engineering Implications**:
Solves the coupled multi-winding saturating discrete-gradient problem over any `OrderedField`: standard Trapezoidal or Implicit Midpoint integration violates energy conservation during nonlinear transformer saturation (causing artificial ringing or numerical blowup in LLC resonant converters and grid-tie transformers), whereas `(txIBar1, txIBar2)` preserves $\bar{i}_1 \Delta \Phi_1 + \bar{i}_2 \Delta \Phi_2 = \Delta U_{\mathrm{tx}}$ to machine/exact precision for arbitrary step size $\Delta t$.

