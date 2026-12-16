# Module 12: Dual Saturating Two-Inductor Flux-Sharing Paradox & Strict Magnetic Bregman Gap

## Visual Proof & Implication Series (Module 12)

### 1. Labeled Educational Infographic — Nonlinear Convex Co-Energy, Bregman Gaps, Barkhausen Hysteresis & Telegrapher Wavecones (Modules 8–20)
![Module 12 Educational Infographic](../../graphics/infographic_10_bregman_hysteresis_wavecones_m08_m20.jpg)

### 2. Three-Panel Quantitative Step-by-Step Proof & Implication Storyboard
![Module 12 3-Panel Visual Proof Storyboard](../../graphics/proof_series_m12.png)

### 3. Physical Domain & Hardware Architecture Plate
![Module 12 Physical Architecture Plate](../../graphics/m11_16_transformer_mmf_barkhausen_pinning.jpg)

> **Lean 4.15.0 Module Source**: [`lean/modules/Module_12_Dual_Saturating_Two_Inductor_Flux_Sharing_Parado.lean`](../../lean/modules/Module_12_Dual_Saturating_Two_Inductor_Flux_Sharing_Parado.lean) (293 lines, **2 machine-verified theorems**, `0 sorryAx`, `0 Classical.choice`)


![Module 12 Bespoke Hero — High-Permeability Hopkinson Saturating Ferromagnetic C-Core](../../graphics/m12_hopkinson_saturating_core_hero.jpg)

**Source File**: `axiomatic_circuits.lean` (Lines `2808–3099`, `section MagneticBregmanParadoxModule`)  
**Ambient Algebraic Setting**: `variable {F : Type u} [OrderedField F]` (Stock Lean 4.15.0, zero external Mathlib dependencies)

## Overview & Scope

Module 12 formulates and resolves the exact **electromagnetic dual of the Nonlinear Two-Capacitor Paradox**: the **Saturating Two-Inductor Flux-Sharing Paradox**. Consider two persistent-current inductors $L_1, L_2$ (for example, two saturating ferromagnetic chokes or superconducting/power-electronic inductive storage coils carrying unequal initial currents $i_1(\Phi_{1,0}) \neq i_2(\Phi_{2,0})$) that are switched into series connection so their terminal currents must equalize to a common final current $i_f = i_1(\Phi_{1,f}) = i_2(\Phi_{2,f})$.

By Faraday's integral flux-linkage conservation around the closed loop during switching (or across a parallel crowbar / shunt equalization resistance $R_{\text{shunt}}$), total magnetic flux linkage is conserved:
$$\Phi_{1,0} + \Phi_{2,0} = \Phi_{1,f} + \Phi_{2,f}$$
What happens to total stored magnetic energy $W_1(\Phi_1) + W_2(\Phi_2)$ when the cores obey Hopkinson saturating reluctance $i_k(\Phi_k) = \Gamma_k \Phi_k + \beta_k \Phi_k^3$? Without assuming any thermodynamic postulate or using differential calculus, Module 12 proves via an exact quartic sum-of-squares identity that the initial magnetic energy strictly exceeds the equalized magnetic energy by the **sum of magnetic Hopkinson Bregman divergences** $D_{W_1}(\Phi_{1,0} \parallel \Phi_{1,f}) + D_{W_2}(\Phi_{2,0} \parallel \Phi_{2,f}) > 0$!

## Intuitive Visual Walkthrough

Compare the classical linear two-inductor current-sharing circuit with a saturating ferromagnetic core circuit:
- In a **linear** two-inductor circuit ($i = \Gamma \Phi = \Phi / L$), closing a shunt switch across two series inductors with initial flux linkages $\Phi_{1,0}, \Phi_{2,0}$ conserves $\Phi_{\text{tot}} = \Phi_{1,0} + \Phi_{2,0}$ and loses $\frac{1}{2} \frac{L_1 L_2}{L_1 + L_2}(i_{1,0} - i_{2,0})^2$ into the shunt resistor (or arc!).
- In a **saturating ferromagnetic** circuit ($i_k(\Phi_k) = \Gamma_k \Phi_k + \beta_k \Phi_k^3$, stored energy $W_k(\Phi_k) = \frac{1}{2} \Gamma_k \Phi_k^2 + \frac{1}{4} \beta_k \Phi_k^4$), the equalized fluxes $(\Phi_{1,f}, \Phi_{2,f})$ are determined implicitly by $\Phi_{1,f} + \Phi_{2,f} = \Phi_{\text{tot}}$ and equalized magnetomotive current $i_1(\Phi_{1,f}) = i_2(\Phi_{2,f}) = i_f$.
- At equilibrium $\Phi_f$, the slope of the magnetic energy curve $W_L(\Phi)$ with respect to flux $\Phi$ is $\frac{dW_L}{d\Phi}\big|_{\Phi_f} = i_L(\Phi_f) = i_f$. Therefore, the vertical height of $W_L(\Phi)$ above its supporting tangent hyperplane at $\Phi_f$ is the **magnetic Hopkinson Bregman divergence**:
  $$D_W(\Phi \parallel \Phi_f) = W_L(\Phi) - W_L(\Phi_f) - i_L(\Phi_f)(\Phi - \Phi_f)$$
- Multiplying $D_W(\Phi \parallel \Phi_f)$ by $4$ reveals a remarkable algebraic sum-of-squares factorization:
  $$4 \, D_W(\Phi \parallel \Phi_f) = 2 \Gamma_0 (\Phi - \Phi_f)^2 + \beta (\Phi - \Phi_f)^2 \big((\Phi + \Phi_f)^2 + 2 \Phi_f^2\big) > 0 \quad (\forall \Phi \neq \Phi_f)$$
- When we sum $D_{W_1}(\Phi_{1,0} \parallel \Phi_{1,f}) + D_{W_2}(\Phi_{2,0} \parallel \Phi_{2,f})$, current equalization $i_1(\Phi_{1,f}) = i_2(\Phi_{2,f}) = i_f$ lets us factor out $-i_f \big((\Phi_{1,0} - \Phi_{1,f}) + (\Phi_{2,0} - \Phi_{2,f})\big)$, which vanishes identically by Faraday flux conservation! Thus $(W_1(\Phi_{1,0}) + W_2(\Phi_{2,0})) - (W_1(\Phi_{1,f}) + W_2(\Phi_{2,f})) = D_{W_1} + D_{W_2} > 0$: instantaneous lossless current equalization without resistive shunt dissipation, arcing, or parasitic inter-turn capacitive ringing ($C_{\text{par}} > 0$) is mathematically impossible!

```mermaid
flowchart TD
    A["Hopkinson Reluctance & Magnetic Energy (i_L(Phi) = Gamma0*Phi + beta*Phi^3, W_L(Phi) = Gamma0*Phi^2/2 + beta*Phi^4/4)"] --> B["Magnetic Bregman Divergence Definition (D_W(Phi || Phi_f) = W_L(Phi) - W_L(Phi_f) - i_L(Phi_f)*(Phi - Phi_f))"]
    B --> C["Exact 4x Quartic Sum-of-Squares Factorization (4*D_W = 2*Gamma0*(Phi-Phi_f)^2 + beta*(Phi-Phi_f)^2*((Phi+Phi_f)^2 + 2*Phi_f^2))"]
    C --> D["Strict Positivity for Distinct Flux States (Phi != Phi_f implies D_W(Phi || Phi_f) > 0)"]
    E["Faraday Flux Conservation (Phi1_0 + Phi2_0 = Phi1_f + Phi2_f)"] --> F["Cross-Term Cancellation at Equalized Current (i_f * ((Phi1_0 - Phi1_f) + (Phi2_0 - Phi2_f)) = 0)"]
    G["Terminal Current Equalization (i1(Phi1_f) = i2(Phi2_f) = i_f)"] --> F
    D --> H["Strict Two-Inductor Magnetic Bregman Heat Gap ((W1_0 + W2_0) - (W1_f + W2_f) = D_W1 + D_W2 > 0)"]
    F --> H
```

## Foundational Rigor: What Is NOT Assumed vs. Root Axioms Used

- **What Is NOT Assumed**: Zero assumed thermodynamic entropy production, zero assumed KVL or energy loss postulates, and zero differential convexity calculus ($W''(\Phi) > 0$).
- **Root Axioms & Mechanisms Used**: Faraday closed-loop total flux-linkage conservation ($\Phi_{1,0} + \Phi_{2,0} = \Phi_{1,f} + \Phi_{2,f}$), Hopkinson saturating reluctance $i_k(\Phi_k) = \Gamma_k \Phi_k + \beta_k \Phi_k^3$ ($\Gamma_k > 0, \beta_k \ge 0$), and an exact constructive quartic sum-of-squares factorization proving strict positivity of the dual magnetic Bregman gap.

## Foundational Definitions

### `bregmanHopkinson` (Lines `2815–2817`)

```lean
def bregmanHopkinson (Gamma0 beta phi phif : F) : F :=
  (wHopkinson Gamma0 beta phi - wHopkinson Gamma0 beta phif) -
    iHopkinson Gamma0 beta phif * (phi - phif)
```

Defines the magnetic Bregman divergence $D_W(\Phi \parallel \Phi_f) = W_L(\Phi) - W_L(\Phi_f) - i_L(\Phi_f)(\Phi - \Phi_f)$ associated with the convex Hopkinson magnetic energy potential $W_L(\Phi) = \frac{1}{2} \Gamma_0 \Phi^2 + \frac{1}{4} \beta \Phi^4$ and its conjugate magnetomotive current $i_L(\Phi) = \nabla_\Phi W_L(\Phi) = \Gamma_0 \Phi + \beta \Phi^3$.

## Complete Theorem Reference (100% Coverage)

Module 12 contains **2 theorems** (`bregmanHopkinson_pos` and `saturating_two_inductor_bregman_gap_pos`). Every theorem is documented in full below.

### Theorem 1: `bregmanHopkinson_pos` (Lines `2823–3045`)

```lean
theorem bregmanHopkinson_pos {Gamma0 beta : F} (hG : (0 : F) < Gamma0) (hb : (0 : F) ≤ beta)
    {phi phif : F} (hne : phi ≠ phif) :
    (0 : F) < bregmanHopkinson Gamma0 beta phi phif
```

#### Mathematical Statement

For any unsaturated inverse inductance $\Gamma_0 > 0$, saturation reluctance parameter $\beta \ge 0$, and distinct flux linkages $\Phi \neq \Phi_f$ in an ordered field $F$:
$$0 < D_W(\Phi \parallel \Phi_f) := \big(W_{\text{Hopkinson}}(\Phi) - W_{\text{Hopkinson}}(\Phi_f)\big) - i_{\text{Hopkinson}}(\Phi_f)(\Phi - \Phi_f)$$
via the exact sum-of-squares algebraic identity:
$$4 \, D_W(\Phi \parallel \Phi_f) = 2 \Gamma_0 (\Phi - \Phi_f)^2 + \beta (\Phi - \Phi_f)^2 \big((\Phi + \Phi_f)^2 + 2 \Phi_f^2\big)$$

#### How It Is Proved

1. **Exact $4\times$ Polynomial Factorization (`h4_id`)**: Clears denominators of $2$ and $4$ (`h_4half`, `h_4quart`) and splits `4 * bregmanHopkinson` into linear-reluctance and cubic-saturation blocks (`h_split`):
   - **Linear Reluctance Block (`h_lin`)**: Proves $(2 \Gamma_0 \Phi^2 - 2 \Gamma_0 \Phi_f^2) - 4 (\Gamma_0 \Phi_f)(\Phi - \Phi_f) = 2 \Gamma_0 (\Phi - \Phi_f)^2$ using the quadratic Taylor/Bregman identity $(\Phi^2 - \Phi_f^2) - 2 \Phi_f (\Phi - \Phi_f) = (\Phi - \Phi_f)^2$ (`h_sq_id`).
   - **Quartic Saturation Block (`h_quart`)**: Proves $(\Phi^4 - \Phi_f^4) - 4 \Phi_f^3 (\Phi - \Phi_f) = (\Phi - \Phi_f)^2 ((\Phi + \Phi_f)^2 + 2 \Phi_f^2)$ in two exact polynomial division steps:
     - First factors $\Phi^4 - \Phi_f^4 = (\Phi^2 - \Phi_f^2)(\Phi^2 + \Phi_f^2) = (\Phi - \Phi_f)(\Phi^3 + \Phi_f \Phi^2 + \Phi \Phi_f^2 + \Phi_f^3)$ (`h_diff4_fac`).
     - Subtracts $4 \Phi_f^3 (\Phi - \Phi_f) = (\Phi - \Phi_f)(4 \Phi_f^3)$ (`h_4term`) to obtain $(\Phi - \Phi_f)(\Phi^3 + \Phi_f \Phi^2 + \Phi \Phi_f^2 - 3 \Phi_f^3)$ (`h_1_minus_4`), and verifies by explicit cubic expansion (`h_cubic_rem`) that $(\Phi - \Phi_f)\big((\Phi + \Phi_f)^2 + 2 \Phi_f^2\big) = (\Phi - \Phi_f)(\Phi^2 + 2 \Phi \Phi_f + 3 \Phi_f^2)$ telescopes via `step1` and `step2` to the exact same cubic remainder!
2. **Strict Positivity**: From $\Phi \neq \Phi_f$, deduces $\Phi - \Phi_f \neq 0$ (`h_pne`) and $(\Phi - \Phi_f)^2 > 0$ (`sq_pos_of_ne_zero`). Thus `h_t1` $: 0 < 2 \Gamma_0 (\Phi - \Phi_f)^2$ while `h_t2` $: 0 \le \beta (\Phi - \Phi_f)^2 ((\Phi + \Phi_f)^2 + 2 \Phi_f^2)$ by `mul_nonneg`, `add_nonneg`, and `sq_nonneg`. Combining via `add_pos_of_pos_of_nonneg` yields $0 < 4 \, D_W(\Phi \parallel \Phi_f)$, and multiplying by `inv 4 > 0` (`inv_mul_cancel four_ne_zero`) concludes $0 < D_W(\Phi \parallel \Phi_f)$.

#### Physical & Engineering Implications

Note the subtle dual contrast between the electric Kerr Bregman kernel of Module 9 and the magnetic Hopkinson Bregman kernel here:
- In Module 9 ($q(v) = C_0 v + \alpha v^3$, voltage-parameterized co-energy $U(v) = \frac{1}{2} C_0 v^2 + \frac{3}{4} \alpha v^4$), the Bregman divergence is taken with respect to **charge $q$** ($U(v) - U(v_f) - v_f (q(v) - q(v_f))$), giving quartic weight $\frac{\alpha}{4}(v - v_f)^2(2 v^2 + (v + v_f)^2)$ (heavier in initial state $v$).
- In Module 12 ($i(\Phi) = \Gamma_0 \Phi + \beta \Phi^3$, flux-parameterized primal energy $W(\Phi) = \frac{1}{2} \Gamma_0 \Phi^2 + \frac{1}{4} \beta \Phi^4$), the Bregman divergence is taken directly with respect to **flux $\Phi$** ($W(\Phi) - W(\Phi_f) - i(\Phi_f)(\Phi - \Phi_f)$), giving quartic weight $\frac{\beta}{4}(\Phi - \Phi_f)^2((\Phi + \Phi_f)^2 + 2 \Phi_f^2)$ (heavier in final state $\Phi_f$)!
Both are Legendre-conjugate views of the exact same convex duality structure, verified down to ring axioms without floating-point approximations.

### Theorem 2: `saturating_two_inductor_bregman_gap_pos` (Lines `3052–3097`)

```lean
theorem saturating_two_inductor_bregman_gap_pos
    {G1 b1 G2 b2 p1_0 p2_0 p1_f p2_f : F}
    (hG1 : (0 : F) < G1) (hb1 : (0 : F) ≤ b1)
    (hG2 : (0 : F) < G2) (hb2 : (0 : F) ≤ b2)
    (h_flux : p1_0 + p2_0 = p1_f + p2_f)
    (h_curr_eq : iHopkinson G1 b1 p1_f = iHopkinson G2 b2 p2_f)
    (h_neq : p1_0 ≠ p1_f) :
    (0 : F) < (wHopkinson G1 b1 p1_0 + wHopkinson G2 b2 p2_0) -
              (wHopkinson G1 b1 p1_f + wHopkinson G2 b2 p2_f)
```

#### Mathematical Statement

Let two saturating ferromagnetic inductors $(\Gamma_1, \beta_1)$ and $(\Gamma_2, \beta_2)$ satisfy $\Gamma_1, \Gamma_2 > 0$ and $\beta_1, \beta_2 \ge 0$. Suppose initial flux linkages $(\Phi_{1,0}, \Phi_{2,0})$ transition to final flux linkages $(\Phi_{1,f}, \Phi_{2,f})$ satisfying:
1. **Faraday total flux-linkage conservation**: $\Phi_{1,0} + \Phi_{2,0} = \Phi_{1,f} + \Phi_{2,f}$, and
2. **Series terminal current equalization**: $i_{\text{Hopkinson}}(\Gamma_1, \beta_1, \Phi_{1,f}) = i_{\text{Hopkinson}}(\Gamma_2, \beta_2, \Phi_{2,f})$.

If $\Phi_{1,0} \neq \Phi_{1,f}$, then total stored magnetic energy strictly drops by the sum of the two magnetic Bregman divergences:
$$0 < \big(W_1(\Phi_{1,0}) + W_2(\Phi_{2,0})\big) - \big(W_1(\Phi_{1,f}) + W_2(\Phi_{2,f})\big) = D_{W_1}(\Phi_{1,0} \parallel \Phi_{1,f}) + D_{W_2}(\Phi_{2,0} \parallel \Phi_{2,f})$$

#### How It Is Proved

1. **Flux Conservation Zero-Sum (`h_pdiff_zero`)**: Rewrites `h_flux` via `sub_add_sub_comm` and `sub_self` into $(\Phi_{1,0} - \Phi_{1,f}) + (\Phi_{2,0} - \Phi_{2,f}) = 0$.
2. **Bregman Sum Identity (`h_sum_breg`)**: Rewrites $i_2(\Phi_{2,f})$ into $i_{\text{fin}} := i_1(\Phi_{1,f})$ using `← h_curr_eq`, subtracts $0 = i_{\text{fin}}\big((\Phi_{1,0} - \Phi_{1,f}) + (\Phi_{2,0} - \Phi_{2,f})\big)$ from $\Delta W_1 + \Delta W_2$, distributes `mul_add`, and regroups via `sub_add_sub_comm` to equate total magnetic energy loss identically to `bregmanHopkinson G1 b1 p1_0 p1_f + bregmanHopkinson G2 b2 p2_0 p2_f`.
3. **Strict Positivity**: Applies `bregmanHopkinson_pos hG1 hb1 h_neq` to get $0 < D_{W_1}(\Phi_{1,0} \parallel \Phi_{1,f})$, performs a trichotomy split `OrderedField.lt_trichotomy p2_0 p2_f` to establish $0 \le D_{W_2}(\Phi_{2,0} \parallel \Phi_{2,f})$, and combines via `add_pos_of_pos_of_nonneg`.

#### Physical & Engineering Implications

Explains why switching two current-carrying inductors into series in power electronics (or commutating leakage inductances in flyback converters, DAB converters, and H-bridge motor drives) **always produces lethal voltage spikes / switch arcing unless a snubber capacitor $C_{\text{snub}} > 0$ or freewheeling diode clamp path is provided**:
- Even when core saturation dramatically lowers incremental inductance $L_{\text{diff}}$ at high current, Faraday flux conservation + current equalization mandates an irreducible energy release $\Delta W_{\text{lost}} = D_{W_1}(\Phi_{1,0} \parallel \Phi_{1,f}) + D_{W_2}(\Phi_{2,0} \parallel \Phi_{2,f}) > 0$.
- In snubber and clamp-diode design, this exact closed-form Hopkinson Bregman gap determines the **exact joules per switching cycle** that must be absorbed by the clamp/snubber network when commutating saturating power magnetics!