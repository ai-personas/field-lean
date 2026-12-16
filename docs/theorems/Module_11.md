# Module 11: Saturating Ferromagnetic Inductors `Φ_L(i_L)` & Division-Free Hopkinson Reluctance

## Visual Proof & Implication Series (Module 11)

### 1. Labeled Educational Infographic — Nonlinear Convex Co-Energy, Bregman Gaps, Barkhausen Hysteresis & Telegrapher Wavecones (Modules 8–20)
![Module 11 Educational Infographic](../../graphics/infographic_10_bregman_hysteresis_wavecones_m08_m20.jpg)

### 2. Three-Panel Quantitative Step-by-Step Proof & Implication Storyboard
![Module 11 3-Panel Visual Proof Storyboard](../../graphics/proof_series_m11.png)

### 3. Physical Domain & Hardware Architecture Plate
![Module 11 Physical Architecture Plate](../../graphics/m11_16_transformer_mmf_barkhausen_pinning.jpg)

> **Lean 4.15.0 Module Source**: [`lean/modules/Module_11_Saturating_Ferromagnetic_Inductors_L_i_L_Divisio.lean`](../../lean/modules/Module_11_Saturating_Ferromagnetic_Inductors_L_i_L_Divisio.lean) (262 lines, **6 machine-verified theorems**, `0 sorryAx`, `0 Classical.choice`)


![Semiconductor, Ferroelectric & Multiphysics](../../graphics/fig_03_semiconductor_ferroelectric_electrochem.jpg)

**Source File**: `axiomatic_circuits.lean` (Lines `2546–2806`, `section FerromagneticInductorModule`)  
**Ambient Algebraic Setting**: `variable {F : Type u} [OrderedField F]` (Stock Lean 4.15.0, zero external Mathlib dependencies)

## Overview & Scope

Module 11 develops the magnetic dual of nonlinear dielectrics: **anhysteretic saturating ferromagnetic inductors** and **division-free Hopkinson reluctance discrete gradients**, again without invoking any assumed energy postulate. Real iron, ferrite, and permalloy power inductors exhibit dramatically nonlinear core magnetization: as winding current $i_L$ exceeds the saturation knee $I_{\text{sat}}$, magnetic domains reach full alignment ($\pm \Phi_{\text{sat}}$) and incremental inductance collapses from high core permeability $\mu_r \mu_0$ down to the irreducible vacuum Biot–Savart air-core inductance $L_\infty = \mu_0 N^2 A_c / \ell_c > 0$.

Module 11 formalizes **both** physical parameterizations used in SPICE and electromagnetic finite-element solvers:
1. **Current-driven Brillouin–Weiss `tanh` flux-linkage formulation**: $\Phi_L(i) = L_\infty i + \Phi_{\text{sat}} \tanh(i / I_{\text{sat}})$, proving strict monotonicity across all currents (guaranteed by the vacuum floor $L_\infty > 0$, even deep in saturation), strict core flux bounds $(-\Phi_{\text{sat}}, +\Phi_{\text{sat}})$, and full compliance with the discrete-gradient `NonlinearIndLaw` interface (`linear_satisfies_nonlinear_ind_law` and `tanh_satisfies_nonlinear_ind_law`).
2. **Flux-driven Hopkinson saturating reluctance formulation**: $i_L(\Phi) = \Gamma_0 \Phi + \beta \Phi^3$ ($\Gamma_0 = L_0^{-1} > 0, \beta \ge 0$), where the stored magnetic integral $W_L(\Phi) = \int_0^\Phi i_L(\xi)\,d\xi = \frac{1}{2} \Gamma_0 \Phi^2 + \frac{1}{4} \beta \Phi^4$ admits a **purely polynomial, completely division-free discrete gradient** $\bar{i}_{\text{Hopkinson}}(\Phi_0, \Phi_1) = \frac{1}{2}\Gamma_0(\Phi_1 + \Phi_0) + \frac{1}{4}\beta(\Phi_1 + \Phi_0)(\Phi_1^2 + \Phi_0^2)$ requiring **zero division by $\Phi_1 - \Phi_0$**!

## Intuitive Visual Walkthrough

Why do naive SPICE inductors defined by $v_L = L(i) \frac{di}{dt}$ create artificial DC voltage drift or blow up when a buck/boost converter choke hits core saturation?
- Faraday's experimental induction law is fundamentally $\Delta \Phi_L = \Delta t \, \bar{v}_L$, *not* $L(i) \Delta i = \Delta t \, \bar{v}_L$.
- In the **current-parameterized Brillouin–Weiss model**, total flux linkage splits into vacuum Biot–Savart flux $L_\infty i$ plus spin-$1/2$ paramagnetic domain alignment $\Phi_{\text{sat}} \tanh(i / I_{\text{sat}})$. Even when all atomic magnetic moments align ($\tanh \to \pm 1$, slope $\to 0$), vacuum permeability $\mu_0 > 0$ ensures $L_\infty > 0$, so $\Phi_L(i_1) - \Phi_L(i_0) \ge L_\infty (i_1 - i_0) > 0$ for every $i_1 > i_0$! Thus the secant denominator $\Phi_L(i_1) - \Phi_L(i_0)$ **never vanishes** for $i_1 \neq i_0$, making the Legendre co-energy discrete gradient `iBarTanh` globally well-defined.
- Better still, when we parameterize the magnetic branch directly by **flux linkage $\Phi$** using **John Hopkinson's magnetic circuit reluctance law** $\mathcal{F} = N i_L = \mathcal{R}(\Phi)\Phi \implies i_L(\Phi) = \Gamma_0 \Phi + \beta \Phi^3$ (where reluctance rises superlinearly as the core saturates), look at what happens to the magnetic energy difference:
  $$W_L(\Phi_1) - W_L(\Phi_0) = \frac{\Gamma_0}{2}(\Phi_1^2 - \Phi_0^2) + \frac{\beta}{4}(\Phi_1^4 - \Phi_0^4) = \Bigl(\frac{\Gamma_0(\Phi_1 + \Phi_0)}{2} + \frac{\beta(\Phi_1 + \Phi_0)(\Phi_1^2 + \Phi_0^2)}{4}\Bigr)\bigl(\Phi_1 - \Phi_0\bigr)$$
  Because $(\Phi_1 - \Phi_0)$ factors out directly against $\Delta \Phi = \Phi_1 - \Phi_0 = \Delta t \, \bar{v}_L$, the discrete gradient `iBarHopkinson` is a **pure degree-3 polynomial**—zero rational denominators, zero `if phi1 = phi0` branches, and exact conservation $\bar{i}_{\text{Hopkinson}}(\Phi_0, \Phi_1) \cdot \Delta \Phi = W_L(\Phi_1) - W_L(\Phi_0)$ for every step size $\Delta t$!

```mermaid
flowchart TD
    A["Faraday Flux-Linkage Transport (Phi_L(i1) - Phi_L(i0) = dt * vL_bar)"] --> B["NonlinearIndLaw Interface (diag_eq: i_bar(i, i) = i and secant_eq: i_bar * dPhi = dU_L)"]
    C["Linear Faraday Inductor (Phi = L*i, U_L = L*i^2/2, Midpoint (i1+i0)/2)"] --> B
    D["Brillouin-Weiss Saturating Core (phiTanh(i) = L_inf*i + Phi_sat*tanh(i/I_sat), L_inf > 0)"] --> E["Strict Monotonicity Even in Deep Saturation (i0 < i1 implies phiTanh(i0) < phiTanh(i1), Bounds (-Phi_sat, +Phi_sat))"]
    E --> B
    F["Flux-Parameterized Hopkinson Reluctance (iHopkinson(Phi) = Gamma0*Phi + beta*Phi^3, Gamma0 > 0, beta >= 0)"] --> G["Zero-Division Polynomial Discrete Gradient (iBarHopkinson: Pure Cubic Polynomial, No Denominator!)"]
    G --> H["Exact Magnetic Energy Chain Rule (iBarHopkinson(Phi0, Phi1) * (Phi1 - Phi0) = wHopkinson(Phi1) - wHopkinson(Phi0))"]
```

## Foundational Rigor: What Is NOT Assumed vs. Root Axioms Used

- **What Is NOT Assumed**: Zero naive $v_L = L(i)\,\Delta i / \Delta t$ non-conservative approximations, zero assumed magnetic co-energy postulates, zero differential calculus, and zero secant division singularities in Hopkinson reluctance solvers.
- **Root Axioms & Mechanisms Used**: Faraday's exact flux-linkage increment $\Delta \Phi_L = \Delta t\,\bar{v}_L$, vacuum permeability floor $L_\infty > 0$ guaranteeing global invertibility of Brillouin–Weiss `phiTanh` even in deep core saturation, and John Hopkinson's polynomial reluctance law $i_L(\Phi) = \Gamma_0 \Phi + \beta \Phi^3$ yielding the division-free cubic discrete gradient `iBarHopkinson`.

## Structures & Foundational Definitions

### 1. `NonlinearIndLaw` (Lines `2556–2558`)

```lean
structure NonlinearIndLaw (Phi_L U_L : F → F) (i_bar : F → F → F) : Prop where
  diag_eq   : ∀ i : F, i_bar i i = i
  secant_eq : ∀ i0 i1 : F, i_bar i0 i1 * (Phi_L i1 - Phi_L i0) = U_L i1 - U_L i0
```

Defines the general current-parameterized discrete-gradient law for a nonlinear inductor with flux-linkage curve $\Phi_L : F \to F$, emergent Legendre stored magnetic energy $U_L(i) = i \Phi_L(i) - \int_0^i \Phi_L(s)\,ds$, and flux-weighted path-average current $\bar{i} : F \to F \to F$.

### 2. `BrillouinTanhLaw`, `phiTanh`, `uTanh`, and `iBarTanh` (Lines `2577–2587`, `2615–2626`)

```lean
structure BrillouinTanhLaw (tanh : F → F) : Prop where
  tanh_zero   : tanh 0 = 0
  strict_mono : ∀ x y : F, x < y → tanh x < tanh y
  lower_bound : ∀ x : F, -(1 : F) < tanh x
  upper_bound : ∀ x : F, tanh x < 1

def phiTanh (L_inf Phi_sat i_sat_inv : F) (tanh : F → F) (i : F) : F :=
  L_inf * i + Phi_sat * tanh (i * i_sat_inv)

def uTanh (L_inf Phi_sat I_sat i_sat_inv : F) (tanh logcosh : F → F) (i : F) : F :=
  (L_inf * sq i) / 2 + (Phi_sat * I_sat) * ((i * i_sat_inv) * tanh (i * i_sat_inv) - logcosh (i * i_sat_inv))

def iBarTanh [DecidableEq F] (L_inf Phi_sat I_sat i_sat_inv : F) (tanh logcosh : F → F) (i0 i1 : F) : F :=
  if i1 = i0 then i0
  else
    (uTanh L_inf Phi_sat I_sat i_sat_inv tanh logcosh i1 -
     uTanh L_inf Phi_sat I_sat i_sat_inv tanh logcosh i0) /
    (phiTanh L_inf Phi_sat i_sat_inv tanh i1 -
     phiTanh L_inf Phi_sat i_sat_inv tanh i0)
```

Formalizes the operational Curie–Weiss / spin-$1/2$ Brillouin magnetization curve $\tanh : F \to F$, the saturating coil flux linkage $\Phi_{\tanh}(i) = L_\infty i + \Phi_{\text{sat}} \tanh(i \cdot I_{\text{sat}}^{-1})$, its exact closed-form Legendre magnetic energy $U_{\tanh}(i) = \frac{1}{2} L_\infty i^2 + \Phi_{\text{sat}} I_{\text{sat}} \big(x \tanh x - \ln\cosh x\big)$ (where $x = i \cdot I_{\text{sat}}^{-1}$, since $\frac{d}{dx}(x \tanh x - \ln\cosh x) = \tanh x + x \operatorname{sech}^2 x - \tanh x = x \operatorname{sech}^2 x$), and its guarded secant average current `iBarTanh`.

### 3. `iHopkinson`, `wHopkinson`, and `iBarHopkinson` (Lines `2689–2698`)

```lean
def iHopkinson (Gamma0 beta phi : F) : F :=
  Gamma0 * phi + beta * (phi * sq phi)

def wHopkinson (Gamma0 beta phi : F) : F :=
  (Gamma0 * sq phi) / 2 + (beta * sq (sq phi)) / 4

def iBarHopkinson (Gamma0 beta phi0 phi1 : F) : F :=
  (Gamma0 * (phi1 + phi0)) / 2 + ((beta * (phi1 + phi0)) * (sq phi1 + sq phi0)) / 4
```

Formalizes the flux-parameterized Hopkinson saturating reluctance curve $i_L(\Phi) = \Gamma_0 \Phi + \beta \Phi^3$ (where $\Gamma_0 = \frac{\ell_c}{\mu_r \mu_0 N^2 A_c} = L_0^{-1} > 0$ is the unsaturated inverse inductance and $\beta \ge 0$ governs core saturation steepness), its exact magnetic energy $W_L(\Phi) = \frac{1}{2} \Gamma_0 \Phi^2 + \frac{1}{4} \beta \Phi^4$, and its **zero-division polynomial discrete gradient** `iBarHopkinson`.

## Complete Theorem Reference (100% Coverage)

Module 11 contains **6 theorems** (`linear_satisfies_nonlinear_ind_law`, `phiTanh_strict_mono`, `tanh_satisfies_nonlinear_ind_law`, `phiTanh_core_saturation_bounds`, `iHopkinson_strict_mono`, and `hopkinson_flux_discrete_gradient`). Every single theorem is documented below.

### Theorem 1: `linear_satisfies_nonlinear_ind_law` (Lines `2563–2572`)

```lean
theorem linear_satisfies_nonlinear_ind_law (L : F) :
    NonlinearIndLaw (fun i => L * i) (fun i => (L * sq i) / 2) (fun i0 i1 => (i1 + i0) / 2)
```

#### Mathematical Statement

Every linear Faraday inductor $\Phi_L(i) = L i$ with quadratic stored energy $U_L(i) = \frac{1}{2} L i^2$ and arithmetic midpoint current $\bar{i}(i_0, i_1) = \frac{i_1 + i_0}{2}$ satisfies `NonlinearIndLaw`:
$$\forall i \in F,\; \frac{i + i}{2} = i \qquad \text{and} \qquad \forall i_0, i_1 \in F,\; \left(\frac{i_1 + i_0}{2}\right)(L i_1 - L i_0) = \frac{L i_1^2}{2} - \frac{L i_0^2}{2}$$

#### How It Is Proved

1. **`diag_eq`**: Rewrites $i + i = (1 + 1) i = 2 i$ via `add_mul` and `one_mul`, then cancels `/ 2` via `mul_comm 2 i` and `mul_div_cancel_right i two_ne_zero`.
2. **`secant_eq`**: Applies `midpoint_quadratic_diff L i1 i0` ($\frac{1}{2} L i_1^2 - \frac{1}{2} L i_0^2 = L (i_1 - i_0) \frac{i_1 + i_0}{2}$), factors $L(i_1 - i_0) = L i_1 - L i_0$ via `← mul_sub`, and commutes the two factors with `mul_comm`.

#### Physical & Engineering Implications

Proves **strict backward compatibility** of the dual-nonlinear network engine (Module 13): any linear air-core or unsaturated inductor in a circuit graph automatically instantiates `NonlinearIndLaw` using the standard Implicit Midpoint rule, so Module 13 strictly subsumes both Module 7 and Module 10 as special cases!

### Theorem 2: `phiTanh_strict_mono` (Lines `2593–2611`)

```lean
theorem phiTanh_strict_mono {L_inf Phi_sat i_sat_inv : F} {tanh : F → F}
    (hL : (0 : F) < L_inf) (hPsat : (0 : F) ≤ Phi_sat) (hIsat : (0 : F) < i_sat_inv)
    (htanh : BrillouinTanhLaw tanh) :
    ∀ i0 i1 : F, i0 < i1 →
      phiTanh L_inf Phi_sat i_sat_inv tanh i0 < phiTanh L_inf Phi_sat i_sat_inv tanh i1
```

#### Mathematical Statement

Whenever the vacuum Biot–Savart inductance satisfies $L_\infty > 0$, saturation flux satisfies $\Phi_{\text{sat}} \ge 0$, inverse knee current satisfies $I_{\text{sat}}^{-1} > 0$, and $\tanh$ obeys `BrillouinTanhLaw`:
$$i_0 < i_1 \implies L_\infty i_0 + \Phi_{\text{sat}} \tanh(i_0 I_{\text{sat}}^{-1}) < L_\infty i_1 + \Phi_{\text{sat}} \tanh(i_1 I_{\text{sat}}^{-1})$$

#### How It Is Proved

Applies `lt_of_sub_pos` and splits $\Phi_{\tanh}(i_1) - \Phi_{\tanh}(i_0)$ via `← sub_add_sub_comm` and `← mul_sub` into:
$$L_\infty (i_1 - i_0) + \Phi_{\text{sat}} \big(\tanh(i_1 I_{\text{sat}}^{-1}) - \tanh(i_0 I_{\text{sat}}^{-1})\big)$$
- The air-core Biot–Savart increment `h_air` satisfies $0 < L_\infty (i_1 - i_0)$ via `OrderedField.mul_pos hL (sub_pos_of_lt hlt)`.
- Scaling $i_0 < i_1$ by $I_{\text{sat}}^{-1} > 0$ via `mul_lt_mul_of_pos_right` gives $i_0 I_{\text{sat}}^{-1} < i_1 I_{\text{sat}}^{-1}$, so `htanh.strict_mono` and `sub_pos_of_lt` give $0 \le \Delta \tanh$ (`h_dt`), and `mul_nonneg hPsat h_dt` makes the ferromagnetic increment non-negative.
- Combining via `add_pos_of_pos_of_nonneg h_air` completes the proof.

#### Physical & Engineering Implications

Highlights a critical physical insight for SPICE inductor modeling: **idealized textbook saturation models that set $L_{\text{diff}}(i) \to 0$ at high current ($L_\infty = 0$) are unphysical and create singular MNA matrices!** Because vacuum permeability $\mu_0 = 4\pi \times 10^{-7}\text{ H/m} > 0$ can never vanish, every physical coil retains an irreducible air-core slope $L_\infty > 0$ deep in saturation, guaranteeing global invertibility of $i \leftrightarrow \Phi_L(i)$ during extreme inrush or short-circuit fault transients.

### Theorem 3: `tanh_satisfies_nonlinear_ind_law` (Lines `2631–2663`)

```lean
theorem tanh_satisfies_nonlinear_ind_law [DecidableEq F]
    {L_inf Phi_sat I_sat i_sat_inv : F} {tanh logcosh : F → F}
    (hL : (0 : F) < L_inf) (hPsat : (0 : F) ≤ Phi_sat) (hIsat : (0 : F) < i_sat_inv)
    (htanh : BrillouinTanhLaw tanh) :
    NonlinearIndLaw
      (phiTanh L_inf Phi_sat i_sat_inv tanh)
      (uTanh L_inf Phi_sat I_sat i_sat_inv tanh logcosh)
      (iBarTanh L_inf Phi_sat I_sat i_sat_inv tanh logcosh)
```

#### Mathematical Statement

Over any decidable ordered field $F$, whenever $L_\infty > 0$, $\Phi_{\text{sat}} \ge 0$, $I_{\text{sat}}^{-1} > 0$, and $\tanh$ obeys `BrillouinTanhLaw`, the Brillouin–Weiss saturating inductor triple $(\Phi_{\tanh}, U_{\tanh}, \bar{i}_{\tanh})$ satisfies `NonlinearIndLaw` globally for all $i_0, i_1 \in F$.

#### How It Is Proved

1. **`diag_eq`**: Unfolds `iBarTanh` at $(i, i)$ and simplifies `if i = i then i else ...` directly to $i$ via `rw [if_pos rfl]`.
2. **`secant_eq`**: Splits via `by_cases h_eq : i1 = i0`:
   - When $i_1 = i_0$, both $\Delta \Phi_{\tanh}$ and $\Delta U_{\tanh}$ collapse to $0$ via `sub_self` and `mul_zero`.
   - When $i_1 \neq i_0$, `rw [if_neg h_eq]` exposes $\frac{\Delta U_{\tanh}}{\Delta \Phi_{\tanh}} \cdot \Delta \Phi_{\tanh}$. Using `OrderedField.lt_trichotomy i0 i1` together with `phiTanh_strict_mono`, the proof establishes `h_phi_ne : phiTanh i1 - phiTanh i0 ≠ 0` (either $i_0 < i_1 \implies \Delta \Phi > 0$, or $i_1 < i_0 \implies \Phi(i_1) < \Phi(i_0)$, contradicting $\Delta \Phi = 0$ by `OrderedField.lt_irrefl`), after which `div_mul_cancel _ h_phi_ne` yields $\Delta U_{\tanh}$ identically!

#### Physical & Engineering Implications

Certifies that the transcendental Jiles–Atherton / Brillouin–Weiss anhysteretic `tanh` inductor model plugs directly into the `DualNonlinearSimulatorStep` engine of Module 13 with **exact discrete magnetic Legendre energy conservation** at every time step $\Delta t$, accurately capturing transformer inrush current spikes and buck/boost inductor saturation roll-off without energy drift.

### Theorem 4: `phiTanh_core_saturation_bounds` (Lines `2668–2685`)

```lean
theorem phiTanh_core_saturation_bounds {L_inf Phi_sat i_sat_inv : F} {tanh : F → F}
    (hPsat : (0 : F) < Phi_sat) (htanh : BrillouinTanhLaw tanh) (i : F) :
    -Phi_sat < phiTanh L_inf Phi_sat i_sat_inv tanh i - L_inf * i ∧
    phiTanh L_inf Phi_sat i_sat_inv tanh i - L_inf * i < Phi_sat
```

#### Mathematical Statement

For any positive saturation flux linkage $\Phi_{\text{sat}} > 0$, `BrillouinTanhLaw tanh`, and winding current $i \in F$, the ferromagnetic domain magnetization contribution $\Phi_{\text{core}}(i) := \Phi_{\tanh}(i) - L_\infty i$ is strictly bounded within the saturation envelope:
$$-\Phi_{\text{sat}} < \Phi_{\tanh}(i) - L_\infty i < +\Phi_{\text{sat}}$$

#### How It Is Proved

First cancels the vacuum Biot–Savart term $L_\infty i$ via `add_comm` and `add_sub_cancel` to isolate `h_diff`: $\Phi_{\tanh}(i) - L_\infty i = \Phi_{\text{sat}} \tanh(i I_{\text{sat}}^{-1})$. Then scales the two Brillouin–Weiss asymptotic bounds `htanh.lower_bound` ($-1 < \tanh x$) and `htanh.upper_bound` ($\tanh x < 1$) on the left by $\Phi_{\text{sat}} > 0$ using `mul_lt_mul_of_pos_left`, simplifying $\Phi_{\text{sat}} (-1) = -\Phi_{\text{sat}}$ (`mul_neg, mul_one`) and $\Phi_{\text{sat}} \cdot 1 = \Phi_{\text{sat}}$ (`mul_one`).

#### Physical & Engineering Implications

Formally separates bounded atomic spin magnetization ($|\Phi_{\text{core}}| < N A_c B_{\text{sat}} = \Phi_{\text{sat}}$) from unbounded vacuum Ampere–Maxwell induction ($L_\infty i$), ensuring that high-current fault simulations accurately transition from core-dominated inductance $L_0 = L_\infty + \Phi_{\text{sat}} / I_{\text{sat}}$ to asymptotic air-core slope $L_\infty$ once $|\Phi_{\text{core}}|$ approaches $\Phi_{\text{sat}}$.

### Theorem 5: `iHopkinson_strict_mono` (Lines `2703–2705`)

```lean
theorem iHopkinson_strict_mono {Gamma0 beta : F} (hG : (0 : F) < Gamma0) (hb : (0 : F) ≤ beta) :
    ∀ phi0 phi1 : F, phi0 < phi1 → iHopkinson Gamma0 beta phi0 < iHopkinson Gamma0 beta phi1
```

#### Mathematical Statement

Whenever unsaturated inverse inductance satisfies $\Gamma_0 > 0$ and core saturation coefficient satisfies $\beta \ge 0$, the Hopkinson reluctance curve $i_L(\Phi) = \Gamma_0 \Phi + \beta \Phi^3$ is strictly increasing:
$$\Phi_0 < \Phi_1 \implies \Gamma_0 \Phi_0 + \beta \Phi_0^3 < \Gamma_0 \Phi_1 + \beta \Phi_1^3$$

#### How It Is Proved

Because `iHopkinson Gamma0 beta phi` is definitionally identical in polynomial structure to `qCubic Gamma0 beta phi`, the proof is a single direct Electromagnetic Duality reuse of Module 9's theorem: `qCubic_strict_mono hG hb`!

#### Physical & Engineering Implications

Demonstrates exact **electromagnetic algebraic duality** $(q, v, C_0, \alpha) \leftrightarrow (i_L, \Phi, \Gamma_0, \beta)$ directly inside Lean 4's kernel, and guarantees that in flux-formulated MNA solvers (where inductor flux linkages $\Phi_e$ are primary state variables), every flux state maps uniquely and monotonically to winding current $i_L(\Phi_e)$ with strictly positive differential reluctance $\frac{di_L}{d\Phi} = \Gamma_0 + 3\beta \Phi^2 \ge \Gamma_0 > 0$.

### Theorem 6: `hopkinson_flux_discrete_gradient` (Lines `2710–2805`)

```lean
theorem hopkinson_flux_discrete_gradient (Gamma0 beta : F) :
    (∀ phi : F, iBarHopkinson Gamma0 beta phi phi = iHopkinson Gamma0 beta phi) ∧
    (∀ phi0 phi1 : F,
      iBarHopkinson Gamma0 beta phi0 phi1 * (phi1 - phi0) =
        wHopkinson Gamma0 beta phi1 - wHopkinson Gamma0 beta phi0)
```

#### Mathematical Statement

For **all** $\Gamma_0, \beta \in F$ (without even requiring positivity hypotheses or `DecidableEq F`!), the pure polynomial discrete gradient
$$\bar{i}_{\text{Hopkinson}}(\Phi_0, \Phi_1) = \frac{\Gamma_0(\Phi_1 + \Phi_0)}{2} + \frac{\beta(\Phi_1 + \Phi_0)(\Phi_1^2 + \Phi_0^2)}{4}$$
satisfies both:
1. **Exact diagonal equilibrium consistency**: $\forall \Phi \in F,\; \bar{i}_{\text{Hopkinson}}(\Phi, \Phi) = \Gamma_0 \Phi + \beta \Phi^3 = i_{\text{Hopkinson}}(\Phi)$.
2. **Exact division-free discrete chain rule**:
   $$\forall \Phi_0, \Phi_1 \in F,\quad \bar{i}_{\text{Hopkinson}}(\Phi_0, \Phi_1)(\Phi_1 - \Phi_0) = \left(\frac{\Gamma_0 \Phi_1^2}{2} + \frac{\beta \Phi_1^4}{4}\right) - \left(\frac{\Gamma_0 \Phi_0^2}{2} + \frac{\beta \Phi_0^4}{4}\right)$$

#### How It Is Proved

1. **Diagonal Identity**: Evaluates $\Phi + \Phi = 2\Phi$ (`h2p`) and $\Phi^2 + \Phi^2 = 2\Phi^2$ (`h2sq`), cancels `/ 2` against $2$ via `mul_div_cancel_right _ two_ne_zero` in the $\Gamma_0$ term, and cancels `/ 4` against $2 \times 2 = 4$ via `eq_of_mul_right_cancel four_ne_zero` and `div_mul_cancel _ four_ne_zero` in the $\beta$ term to recover $\Gamma_0 \Phi + \beta \Phi^3$.
2. **Polynomial Secant Identity**: Multiplies both sides on the right by $4$ (`eq_of_mul_right_cancel four_ne_zero`), clears `/ 2 * 4 = * 2` (`h_half4`) and `/ 4 * 4` (`div_mul_cancel`), and applies the exact difference-of-squares (`h_diff2`: $(\Phi_1 + \Phi_0)(\Phi_1 - \Phi_0) = \Phi_1^2 - \Phi_0^2$) and difference-of-fourth-powers (`h_diff4`: $(\Phi_1 + \Phi_0)(\Phi_1^2 + \Phi_0^2)(\Phi_1 - \Phi_0) = \Phi_1^4 - \Phi_0^4$) binomial factorizations.

#### Physical & Engineering Implications

Because `iBarHopkinson` requires **zero division by state variables** (only constant scaling by $1/2$ and $1/4$), flux-based MNA transient integration of saturating inductors and coupled transformers (extended to multi-winding cores in Module 14) achieves **exact fourth-order magnetic energy conservation using pure polynomial arithmetic**. There is zero risk of floating-point underflow, $0/0$ loss of significance at steady-state DC currents ($\Phi_1 = \Phi_0$), or spurious limit-cycle ringing in saturating switch-mode power converters.