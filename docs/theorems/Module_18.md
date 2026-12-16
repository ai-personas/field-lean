# Module 18: Bertotti Three-Channel Ferromagnetic Core Loss Decomposition

## Visual Proof & Implication Series (Module 18)

### 1. Labeled Educational Infographic — Nonlinear Convex Co-Energy, Bregman Gaps, Barkhausen Hysteresis & Telegrapher Wavecones (Modules 8–20)
![Module 18 Educational Infographic](../../graphics/infographic_10_bregman_hysteresis_wavecones_m08_m20.jpg)

### 2. Three-Panel Quantitative Step-by-Step Proof & Implication Storyboard
![Module 18 3-Panel Visual Proof Storyboard](../../graphics/proof_series_m18.png)

### 3. Physical Domain & Hardware Architecture Plate
![Module 18 Physical Architecture Plate](../../graphics/fig_03_semiconductor_ferroelectric_electrochem.jpg)

> **Lean 4.15.0 Module Source**: [`lean/modules/Module_18_Bertotti_Three_Channel_Ferromagnetic_Core_Loss_D.lean`](../../lean/modules/Module_18_Bertotti_Three_Channel_Ferromagnetic_Core_Loss_D.lean) (237 lines, **8 machine-verified theorems**, `0 sorryAx`, `0 Classical.choice`)


**Source File**: [`lean/axiomatic_circuits.lean`](../../lean/axiomatic_circuits.lean) (Lines 4892–5128)  
**Lean Section**: `BertottiCoreLossModule`  
**Declarations**: 2 Definitions, 1 Structure, 8 Theorems (100% documented below)

![Laminated Silicon-Steel Core Micro-Eddy Loops & Domain-Wall Excess Loss](../../graphics/m18_bertotti_eddy_loss_hero.jpg)

## Intuitive Visual Walkthrough

Empirical power-electronics magnetics design often relies on the Steinmetz equation $P_v = k f^\alpha B_m^\beta$, which breaks down under non-sinusoidal PWM duty cycles and DC bias. Physically, **Giorgio Bertotti's physical core-loss theory** demonstrates that total energy dissipation in a conducting ferromagnetic lamination separates into **three distinct physical mechanisms** operating across spatial scales—macroscopic sheet eddies, mesoscopic moving domain-wall micro-eddies, and microscopic defect-pinning jumps. Module 18 unifies all three channels directly in the discrete time domain:

1. **Channel 1 — Quasi-Static Barkhausen Pinning Hysteresis ($Q_{\mathrm{Barkhausen}} = L_p I_c |z_1 - z_0|$)**: Derived in Module 15 via `playStep`, capturing rate-independent acoustic/localized energy bursts when domain walls snap past crystal lattice pinning sites (scaling per second as $\propto f$ under periodic cycling).
2. **Channel 2 — Classical Foucault Macroscopic Lamination Eddy Currents ($\Delta t \, G_{\mathrm{eddy}} \bar{v}^2$)**: Time-varying core flux induces circulating transverse currents across each conducting steel lamination of thickness $d$ and conductivity $\sigma$. Integrating the parabolic current profile ($\int_{-d/2}^{d/2} x^2 \, dx = d^3 / 12$) yields the referred parallel conductance $G_{\mathrm{eddy}} = \frac{\sigma d^2 \ell_c}{12 N^2 A_c} > 0$, dissipating $\Delta t \, G_{\mathrm{eddy}} \bar{v}^2$ (scaling as $\propto f^2 d^2$).
3. **Channel 3 — Bertotti Excess (Anomalous) Domain-Wall Micro-Eddies ($\Delta t \, \bar{v} \, i_{\mathrm{exc}}(\bar{v})$)**: Because magnetization changes concentrate around a finite number of active moving domain walls rather than uniformly across the lamination, localized micro-eddy currents around moving walls produce an excess current $i_{\mathrm{exc}}(\bar{v})$ satisfying $i_{\mathrm{exc}}(0) = 0$ and strict monotonicity (`IsBertottiExcessLaw`, typically $i_{\mathrm{exc}}(v) \propto |v|^{-1/2} v$ so power scales as $\propto |v|^{3/2} \propto f^{3/2}$). Theorem `bertotti_triad_step_work_identity` proves that parallel summation of $\bar{i}_{\mathrm{hyst}} + G_{\mathrm{eddy}}\bar{v} + i_{\mathrm{exc}}(\bar{v})$ under Faraday's law separates step electrical work $\Delta t \, \bar{v} \, \bar{i}_{\mathrm{core}}$ identically into $\Delta U_{\mathrm{hyst}} + Q_{\mathrm{Barkhausen}} + Q_{\mathrm{Foucault}} + Q_{\mathrm{Excess}}$.

```mermaid
flowchart TD
    FAR["Faraday Core EMF Step: dPhi_hyst = (Phi_rev(i1) + Lp*z1) - (Phi_rev(i0) + Lp*z0) = dt * v_bar"] --> COREI["Total Core Current: i_core_bar = iBarHyst + G_eddy*v_bar + i_exc(v_bar)"]
    COREI --> CH1["Channel 1 (Microscopic Pinning): dU_hyst + Lp*Ic*|z1 - z0| (Scales ~ f)"]
    COREI --> CH2["Channel 2 (Macroscopic Foucault Sheet): dt * ((sigma*d^2*lc)/(12*N^2*Ac)) * v_bar^2 (Scales ~ f^2 * d^2)"]
    COREI --> CH3["Channel 3 (Mesoscopic Domain-Wall Excess): dt * v_bar * i_exc(v_bar) > 0 for v_bar != 0 (Scales ~ f^1.5)"]
    CH1 --> SUM["Bertotti Triad Work Identity: dt*v_bar*i_core_bar = dU_hyst + Q_Barkhausen + Q_Foucault + Q_Excess"]
    CH2 --> SUM
    CH3 --> SUM
```

## Structures & Definitions

### `twelveF` (`def`, Line 4901)

```lean
def twelveF : F := (4 : F) + (4 : F) + (4 : F)
```

- **Mathematical Formulation**: $$\operatorname{twelveF} := 4 + 4 + 4 = 12$$
- **Physical Role**: Dimensionless geometric factor $12$ arising from integrating the transverse parabolic eddy-current density profile $\int_{-d/2}^{d/2} x^2 \, dx = d^3 / 12$ across a thin ferromagnetic lamination sheet of thickness $d$.

### `foucaultEddyCond` (`def`, Lines 4913–4914)

```lean
def foucaultEddyCond (sigma d Ac N lc : F) : F :=
  ((sigma * sq d) * lc) / ((twelveF * sq N) * Ac)
```

- **Mathematical Formulation**: $$G_{\mathrm{eddy}}(\sigma, d, A_c, N, \ell_c) = \frac{\sigma d^2 \ell_c}{12 N^2 A_c}$$
- **Physical Role**: Classical Foucault lamination eddy-current equivalent parallel conductance referred to an $N$-turn winding on a core of electrical conductivity $\sigma$, sheet thickness $d$, cross-section $A_c$, and magnetic path length $\ell_c$.

### `IsBertottiExcessLaw` (`structure`, Lines 4942–4944)

```lean
structure IsBertottiExcessLaw (i_exc : F → F) : Prop where
  zero_at_zero : i_exc 0 = 0
  strict_mono  : ∀ v1 v2 : F, v1 < v2 → i_exc v1 < i_exc v2
```

- **Mathematical Formulation**: $$i_{\mathrm{exc}}(0) = 0 \;\land\; \left(\forall v_1 < v_2,\; i_{\mathrm{exc}}(v_1) < i_{\mathrm{exc}}(v_2)\right)$$
- **Physical Role**: Operational constitutive axioms for Bertotti excess (anomalous) active domain-wall micro-eddy current $i_{\mathrm{exc}}(v)$ (such as regularized $G_{\mathrm{exc}} |v|^{-1/2} v$, scaling as $P_{\mathrm{exc}} \propto |v|^{3/2} \propto (f B_m)^{3/2}$): thermal equilibrium zero-crossing plus strict monotonicity in induced core EMF $v$.



## Complete Theorem Reference (100% Coverage — 8/8 Theorems)

### `twelveF_pos` (Lines 4904–4909)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 4904):
```lean
theorem twelveF_pos : (0 : F) < twelveF
```

**Mathematical Formulation**:
$$0 < \operatorname{twelveF} = 12$$

**How It Is Proved**:
Unfolds `twelveF` and builds strict positivity constructively from the ordered-field unit axiom `OrderedField.zero_lt_one` ($0 < 1$) via repeated `add_pos`: $0 < 1 + 1 = 2$, $0 < 2 + 2 = 4$, and $0 < (4 + 4) + 4 = 12$.

**Physical & Engineering Implications**:
Provides a zero-axiom constructive positivity proof for the parabolic lamination-sheet geometric denominator $12$ over any characteristic-zero `OrderedField F`.

### `foucault_lamination_conductance_pos` (Lines 4921–4936)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 4921):
```lean
theorem foucault_lamination_conductance_pos
    {sigma d Ac N lc : F}
    (h_sigma : (0 : F) < sigma)
    (hd : (0 : F) < d)
    (h_Ac : (0 : F) < Ac)
    (hN : N ≠ 0)
    (h_lc : (0 : F) < lc) :
    (0 : F) < foucaultEddyCond sigma d Ac N lc
```

**Mathematical Formulation**:
$$\sigma > 0,\; d > 0,\; A_c > 0,\; N \neq 0,\; \ell_c > 0 \implies G_{\mathrm{eddy}} = \frac{\sigma d^2 \ell_c}{12 N^2 A_c} > 0$$

**How It Is Proved**:
Unfolds `foucaultEddyCond`, proves $0 < d^2$ (`h_sq_d`) and $0 < N^2$ (`h_sq_N`) via `sq_pos_of_ne_zero`, proves strict positivity of the numerator $(\sigma d^2)\ell_c > 0$ (`h_num`) and denominator $(12 N^2) A_c > 0$ (`h_den`, using `twelveF_pos`) via nested `OrderedField.mul_pos`, and concludes via `div_pos h_num h_den`.

**Physical & Engineering Implications**:
Quantifies why transformer silicon-steel cores are sliced into thin insulated laminations ($d \sim 0.23\text{–}0.35\text{ mm}$) or replaced by low-$\sigma$ MnZn/NiZn ferrites at MHz frequencies: classical eddy conductance $G_{\mathrm{eddy}}$—and hence classical eddy power loss $G_{\mathrm{eddy}} v^2$—scales quadratically with sheet thickness $d^2$ and linearly with conductivity $\sigma$.

### `bertotti_excess_strict_pos_power` (Lines 4949–4970)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 4949):
```lean
theorem bertotti_excess_strict_pos_power
    {i_exc : F → F} (h_exc : IsBertottiExcessLaw i_exc)
    {v : F} (hv : v ≠ 0) :
    (0 : F) < v * i_exc v
```

**Mathematical Formulation**:
$$\operatorname{IsBertottiExcessLaw}(i_{\mathrm{exc}}) \;\land\; v \neq 0 \implies 0 < v \, i_{\mathrm{exc}}(v)$$

**How It Is Proved**:
Performs sign trichotomy (`OrderedField.lt_trichotomy 0 v`) on the induced core voltage $v$: (1) if $0 < v$, rewrites $0 = i_{\mathrm{exc}}(0)$ via `← h_exc.zero_at_zero`, applies `h_exc.strict_mono 0 v hpos` to deduce $0 < i_{\mathrm{exc}}(v)$, and multiplies via `OrderedField.mul_pos`; (2) $0 = v$ contradicts `hv`; (3) if $v < 0$, `strict_mono v 0 hneg` yields $i_{\mathrm{exc}}(v) < 0$, so $-v > 0$ and $-i_{\mathrm{exc}}(v) > 0$ multiply to $(-v)(-i_{\mathrm{exc}}(v)) > 0$, which simplifies to $v \, i_{\mathrm{exc}}(v) > 0$ via `neg_mul_neg`.

**Physical & Engineering Implications**:
Proves strict thermodynamic passivity of Bertotti's anomalous/excess domain-wall micro-eddy channel in both positive and negative flux-rate quadrants ($d\Phi/dt \gtrless 0$), independent of the specific fractional-power or $\operatorname{asinh}$ regularization used in SPICE.

### `bertotti_excess_nonneg_power` (Lines 4975–4988)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 4975):
```lean
theorem bertotti_excess_nonneg_power
    {i_exc : F → F} (h_exc : IsBertottiExcessLaw i_exc) (v : F) :
    (0 : F) ≤ v * i_exc v
```

**Mathematical Formulation**:
$$\operatorname{IsBertottiExcessLaw}(i_{\mathrm{exc}}) \implies \forall v,\; 0 \le v \, i_{\mathrm{exc}}(v)$$

**How It Is Proved**:
Splits on `OrderedField.lt_trichotomy v 0`: for $v < 0$ and $v > 0$, weakens `bertotti_excess_strict_pos_power` via `le_of_lt`; for $v = 0$, rewrites `zero_mul` and closes with `le_refl 0`.

**Physical & Engineering Implications**:
Guarantees global non-negativity of excess micro-eddy dissipation across zero-crossing deadtimes and freewheeling intervals where $v = d\Phi/dt = 0$.

### `bertotti_triad_step_work_identity` (Lines 5001–5054)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 5001):
```lean
theorem bertotti_triad_step_work_identity
    [DecidableRel (fun a b : F => a < b)] [DecidableEq F]
    {Phi_rev U_rev : F → F} {i_rev_bar : F → F → F}
    {Lp Ic G_eddy : F} {i_exc : F → F}
    {dt v_bar i0 i1 z0 z1 i_core_bar : F}
    (h_rev : NonlinearIndLaw Phi_rev U_rev i_rev_bar)
    (h_mono : ∀ a b : F, a < b → Phi_rev a < Phi_rev b)
    (hLp : (0 : F) ≤ Lp)
    (hIc : (0 : F) ≤ Ic)
    (h_pin0 : -Ic ≤ i0 - z0 ∧ i0 - z0 ≤ Ic)
    (hz1 : z1 = playStep Ic i1 z0)
    (hG_eddy : (0 : F) ≤ G_eddy)
    (h_exc : IsBertottiExcessLaw i_exc)
    (h_faraday : (Phi_rev i1 + Lp * z1) - (Phi_rev i0 + Lp * z0) = dt * v_bar)
    (h_core : i_core_bar =
      (iBarHyst Phi_rev U_rev Lp Ic z0 i0 i1 + G_eddy * v_bar) + i_exc v_bar) :
    dt * (v_bar * i_core_bar) =
      (((uHyst U_rev Lp i1 z1 - uHyst U_rev Lp i0 z0) + qBarkhausen Lp Ic z0 z1) +
        dt * (G_eddy * sq v_bar)) +
      dt * (v_bar * i_exc v_bar)
```

**Mathematical Formulation**:
$$\Delta t \, (\bar{v} \, \bar{i}_{\mathrm{core}}) = \left(\left(\left(U_{\mathrm{hyst}}(i_1, z_1) - U_{\mathrm{hyst}}(i_0, z_0)\right) + Q_{\mathrm{Barkhausen}}(z_0, z_1)\right) + \Delta t \, G_{\mathrm{eddy}} \bar{v}^2\right) + \Delta t \, \bar{v} \, i_{\mathrm{exc}}(\bar{v})$$

**How It Is Proved**:
Substitutes the parallel three-channel core branch current $\bar{i}_{\mathrm{core}} = (\bar{i}_{\mathrm{hyst}} + G_{\mathrm{eddy}}\bar{v}) + i_{\mathrm{exc}}(\bar{v})$ (`h_core`) and distributes $\Delta t \cdot \bar{v}$ across all three channels via `mul_add`. For the quasi-static hysteretic channel, reassociates $\Delta t (\bar{v} \, \bar{i}_{\mathrm{hyst}}) = \bar{i}_{\mathrm{hyst}} (\Delta t \, \bar{v})$, substitutes Faraday's step law `← h_faraday` ($\Delta t \, \bar{v} = \Delta \Phi_{\mathrm{hyst}}$) and `hz1`, and invokes Module 15's `hysteretic_inductor_step_work_identity` (`h_hyst_work`). For the Foucault channel, proves $\bar{v}(G_{\mathrm{eddy}}\bar{v}) = G_{\mathrm{eddy}}\bar{v}^2$ (`h_eddy_power`), yielding the exact four-part stored-plus-three-loss-channel decomposition.

**Physical & Engineering Implications**:
Derives **Giorgio Bertotti's Statistical Core-Loss Separation Theory** (1988) in exact discrete time—without frequency-domain Steinmetz curve-fitting assumptions! Valid for arbitrary non-sinusoidal PWM, square-wave, and transient excitations, cleanly separating reversible magnetic storage $\Delta U_{\mathrm{hyst}}$ from rate-independent Barkhausen hysteresis ($\propto f$), Foucault sheet eddies ($\propto f^2 d^2$), and excess domain-wall micro-eddies ($\propto f^{3/2}$).

### `bertotti_total_core_loss_nonneg` (Lines 5062–5080)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 5062):
```lean
theorem bertotti_total_core_loss_nonneg [DecidableRel (fun a b : F => a < b)]
    {dt Lp Ic G_eddy : F} {i_exc : F → F}
    (hdt : (0 : F) ≤ dt)
    (hLp : (0 : F) ≤ Lp)
    (hIc : (0 : F) ≤ Ic)
    (hG_eddy : (0 : F) ≤ G_eddy)
    (h_exc : IsBertottiExcessLaw i_exc)
    (z0 z1 v_bar : F) :
    (0 : F) ≤
      (qBarkhausen Lp Ic z0 z1 + dt * (G_eddy * sq v_bar)) +
        dt * (v_bar * i_exc v_bar)
```

**Mathematical Formulation**:
$$\Delta t \ge 0,\; L_p \ge 0,\; I_c \ge 0,\; G_{\mathrm{eddy}} \ge 0,\; \operatorname{IsBertottiExcessLaw}(i_{\mathrm{exc}}) \implies 0 \le \left(Q_{\mathrm{Barkhausen}}(z_0, z_1) + \Delta t \, G_{\mathrm{eddy}} \bar{v}^2\right) + \Delta t \, \bar{v} \, i_{\mathrm{exc}}(\bar{v})$$

**How It Is Proved**:
Combines three channel non-negativity proofs via nested `add_nonneg`: `h_bark` from Module 15's `barkhausen_dissipation_nonneg`, `h_eddy` from `mul_nonneg hdt (mul_nonneg hG_eddy (sq_nonneg v_bar))`, and `h_excess` from `mul_nonneg hdt (bertotti_excess_nonneg_power h_exc v_bar)`.

**Physical & Engineering Implications**:
Certifies unconditional Second-Law passivity of the complete 3-channel Bertotti core model at every integration time step $\Delta t \ge 0$.

### `bertotti_total_core_loss_pos` (Lines 5086–5104)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 5086):
```lean
theorem bertotti_total_core_loss_pos [DecidableRel (fun a b : F => a < b)]
    {dt Lp Ic G_eddy : F} {i_exc : F → F}
    (hdt : (0 : F) < dt)
    (hLp : (0 : F) ≤ Lp)
    (hIc : (0 : F) ≤ Ic)
    (hG_eddy : (0 : F) < G_eddy)
    (h_exc : IsBertottiExcessLaw i_exc)
    (z0 z1 : F) {v_bar : F} (hv : v_bar ≠ 0) :
    (0 : F) <
      (qBarkhausen Lp Ic z0 z1 + dt * (G_eddy * sq v_bar)) +
        dt * (v_bar * i_exc v_bar)
```

**Mathematical Formulation**:
$$\Delta t > 0,\; L_p \ge 0,\; I_c \ge 0,\; G_{\mathrm{eddy}} > 0,\; \operatorname{IsBertottiExcessLaw}(i_{\mathrm{exc}}),\; \bar{v} \neq 0 \implies 0 < \left(Q_{\mathrm{Barkhausen}}(z_0, z_1) + \Delta t \, G_{\mathrm{eddy}} \bar{v}^2\right) + \Delta t \, \bar{v} \, i_{\mathrm{exc}}(\bar{v})$$

**How It Is Proved**:
Establishes $0 \le Q_{\mathrm{Barkhausen}}$ (`h_bark`), strict Foucault positivity $0 < \Delta t (G_{\mathrm{eddy}} \bar{v}^2)$ (`h_eddy_pos`) via `sq_pos_of_ne_zero hv`, and strict excess positivity $0 < \Delta t (\bar{v} \, i_{\mathrm{exc}}(\bar{v}))$ (`h_exc_pos`) via `bertotti_excess_strict_pos_power`. Notice that even during sub-coercive minor-loop excitations where domain walls remain pinned ($z_1 = z_0 \implies Q_{\mathrm{Barkhausen}} = 0$), `add_pos (add_pos_of_nonneg_of_pos h_bark h_eddy_pos) h_exc_pos` proves strictly positive core dissipation!

**Physical & Engineering Implications**:
Explains why ferromagnetic cores still heat up under small high-frequency ripple currents below the Barkhausen coercive threshold ($\Delta i < 2 I_c$): even when `playStep` sticks ($Q_{\mathrm{Barkhausen}} = 0$), any non-zero $d\Phi/dt = \bar{v} \neq 0$ drives strictly positive Foucault lamination and active domain-wall micro-eddy losses.

### `bertotti_total_core_loss_nonneg_and_pos` (Lines 5107–5125)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 5107):
```lean
theorem bertotti_total_core_loss_nonneg_and_pos [DecidableRel (fun a b : F => a < b)] :
    (∀ {dt Lp Ic G_eddy : F} {i_exc : F → F},
      (0 : F) ≤ dt → (0 : F) ≤ Lp → (0 : F) ≤ Ic → (0 : F) ≤ G_eddy →
      IsBertottiExcessLaw i_exc → ∀ z0 z1 v_bar : F,
        (0 : F) ≤
          (qBarkhausen Lp Ic z0 z1 + dt * (G_eddy * sq v_bar)) +
            dt * (v_bar * i_exc v_bar)) ∧
    (∀ {dt Lp Ic G_eddy : F} {i_exc : F → F},
      (0 : F) < dt → (0 : F) ≤ Lp → (0 : F) ≤ Ic → (0 : F) < G_eddy →
      IsBertottiExcessLaw i_exc → ∀ (z0 z1 : F) {v_bar : F}, v_bar ≠ 0 →
        (0 : F) <
          (qBarkhausen Lp Ic z0 z1 + dt * (G_eddy * sq v_bar)) +
            dt * (v_bar * i_exc v_bar))
```

**Mathematical Formulation**:
$$\left(\forall \Delta t, L_p, I_c, G_{\mathrm{eddy}} \ge 0,\; Q_{\mathrm{Bertotti}} \ge 0\right) \;\land\; \left(\forall \Delta t, G_{\mathrm{eddy}} > 0,\; L_p, I_c \ge 0,\; \bar{v} \neq 0 \implies Q_{\mathrm{Bertotti}} > 0\right)$$

**How It Is Proved**:
Splits via `refine ⟨?_, ?_⟩` and delegates directly to `bertotti_total_core_loss_nonneg` and `bertotti_total_core_loss_pos`.

**Physical & Engineering Implications**:
Master thermodynamic dissipation certificate for three-channel ferromagnetic core loss models used in unified electro-thermal and Clausius entropy modules.

