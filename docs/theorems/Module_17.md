# Module 17: Distributed Telegrapher Transmission Lines, Coaxial Weber-Kohlrausch Invariance, & Discrete Poynting Wave Conservation

## Visual Proof & Implication Series (Module 17)

### 1. Labeled Educational Infographic — Nonlinear Convex Co-Energy, Bregman Gaps, Barkhausen Hysteresis & Telegrapher Wavecones (Modules 8–20)
![Module 17 Educational Infographic](../../graphics/infographic_10_bregman_hysteresis_wavecones_m08_m20.jpg)

### 2. Three-Panel Quantitative Step-by-Step Proof & Implication Storyboard
![Module 17 3-Panel Visual Proof Storyboard](../../graphics/proof_series_m17.png)

### 3. Physical Domain & Hardware Architecture Plate
![Module 17 Physical Architecture Plate](../../graphics/fig_06_heaviside_waveguide_rotating_field.jpg)

> **Lean 4.15.0 Module Source**: [`lean/modules/Module_17_Distributed_Telegrapher_Transmission_Lines_Coaxi.lean`](../../lean/modules/Module_17_Distributed_Telegrapher_Transmission_Lines_Coaxi.lean) (264 lines, **4 machine-verified theorems**, `0 sorryAx`, `0 Classical.choice`)


**Source File**: [`lean/axiomatic_circuits.lean`](../../lean/axiomatic_circuits.lean) (Lines 4628–4891)  
**Lean Section**: `TelegrapherTransmissionLineModule`  
**Declarations**: 2 Definitions, 0 Structures, 4 Theorems (100% documented below)

![Cascaded LC Transmission-Line Ladder & Causal Lightspeed Wavecone](../../graphics/m17_telegrapher_wavecone_hero.jpg)

## Intuitive Visual Walkthrough

Lumped circuit theory treats wires as instantaneous equipotentials, creating apparent paradoxes (such as the "missing half of the energy" when connecting two capacitors with zero resistance) and hiding the finite speed of electromagnetic signal propagation. Module 17 bridges lumped Kirchhoff networks to 1D distributed **Heaviside–Maxwell Telegrapher waveguides** and coaxial transmission lines:

1. **Coaxial Weber–Kohlrausch Speed-of-Light Invariance ($c_0 = 1/\sqrt{\mu_0 \varepsilon_0}$)**: In a coaxial waveguide of inner radius $a$ and outer radius $b$, widening the spacing $b/a$ increases the magnetic flux loop area—raising per-unit-length inductance $l_{\mathrm{pul}} = \mu_0 \frac{\ln(b/a)}{2\pi}$—while simultaneously reducing electric field plate coupling—lowering per-unit-length capacitance $c_{\mathrm{pul}} = \varepsilon / \frac{\ln(b/a)}{2\pi}$ by the **exact reciprocal geometric factor** `geom_log`. When multiplied together in `coaxial_weber_kohlrausch_invariance`, `geom_log` cancels identically: $l_{\mathrm{pul}} c_{\mathrm{pul}} = \mu_0 \varepsilon$. Consequently, the TEM wave speed $v_{\mathrm{wave}} = 1/\sqrt{l_{\mathrm{pul}} c_{\mathrm{pul}}} = 1/\sqrt{\mu_0 \varepsilon}$ (equal in vacuum to the universal speed of light $c_0 = 1/\sqrt{\mu_0 \varepsilon_0}$) is completely independent of conductor radii, whereas surge impedance $Z_0 = \sqrt{l_{\mathrm{pul}}/c_{\mathrm{pul}}}$ scales directly with geometry.
2. **Discrete Poynting Flux Telescoping**: Discretizing a transmission line into $M$ staggered Faraday–Gauss $(dL_s, dC_s, dR_s, dG_s)$ cells integrated via Implicit Midpoint makes internal inter-cell power fluxes $v_{\mathrm{port},s} i_{\mathrm{port},s}$ cancel pairwise in a telescoping sum (`telegrapher_chain_poynting_balance`), leaving $\Delta E_{\mathrm{chain}} + Q_{\mathrm{chain\_loss}} = \Delta t (v_{\mathrm{left}} i_{\mathrm{left}} - v_{\mathrm{right}} i_{\mathrm{right}})$.
3. **Resolution of the Lossless Two-Capacitor Paradox**: Connecting capacitors $C_1$ and $C_2$ via a lossless $M$-cell waveguide ($dR_s = dG_s = 0$) conserves $\frac{1}{2} C_1 v_{\mathrm{Left}}^2 + E_{\mathrm{chain}}(M) + \frac{1}{2} C_2 v_{\mathrm{Right}}^2$ identically (`telegrapher_lossless_two_cap_wave_invariance`): the energy difference between initial and equilibrated capacitor states is stored dynamically in traveling TEM wave reflections inside the interconnect.

```mermaid
flowchart LR
    COAX["Coaxial Geometry geom_log = ln(b/a)/(2*pi) > 0"] --> LPUL["Inductance l_pul = mu0 * geom_log"]
    COAX --> CPUL["Capacitance c_pul = eps / geom_log"]
    LPUL --> WK["Weber-Kohlrausch Cancellation: l_pul * c_pul = mu0 * eps (Wave Speed c0 = 1/sqrt(mu0*eps0))"]
    CPUL --> WK
    CAP1["Left Capacitor C1: dE_C1 = -dt*(v_left*i_left)"] --> CELL0["Maxwell Cell 0 (dL_0, dC_0, dR_0, dG_0)"]
    CELL0 --> CELLM["Telescoping M-Cell Poynting Chain: Internal v_s*i_s Fluxes Cancel"]
    CELLM --> CAP2["Right Capacitor C2: dE_C2 = +dt*(v_right*i_right)"]
    CAP2 --> INV["Lossless Wave Invariance (dR = dG = 0): d(E_C1 + E_chain + E_C2) = 0"]
```

## Structures & Definitions

### `telegrapherChainEnergy` (`def`, Lines 4709–4710)

```lean
def telegrapherChainEnergy (dL dC iL vC : Nat → F) (M : Nat) : F :=
  finSum M (fun s => (dL s.val * sq (iL s.val)) / 2 + (dC s.val * sq (vC s.val)) / 2)
```

- **Mathematical Formulation**: $$E_{\mathrm{chain}}(M) = \sum_{s=0}^{M-1} \left(\frac{1}{2} dL_s \, i_{L,s}^2 + \frac{1}{2} dC_s \, v_{C,s}^2\right)$$
- **Physical Role**: Total distributed magnetic and dielectric wave energy stored across an $M$-cell inhomogeneous 1D Maxwell/Telegrapher transmission-line cascade.

### `telegrapherChainLoss` (`def`, Lines 4714–4715)

```lean
def telegrapherChainLoss (dt : F) (dR dG iL_bar v_C_bar : Nat → F) (M : Nat) : F :=
  finSum M (fun s => dt * (dR s.val * sq (iL_bar s.val) + dG s.val * sq (v_C_bar s.val)))
```

- **Mathematical Formulation**: $$Q_{\mathrm{chain\_loss}}(M) = \sum_{s=0}^{M-1} \Delta t \left(dR_s \, \bar{i}_{L,s}^2 + dG_s \, \bar{v}_{C,s}^2\right)$$
- **Physical Role**: Cumulative step series-conductor skin/Ohmic dissipation ($dR_s \bar{i}_{L,s}^2$) plus shunt-dielectric conductance loss ($dG_s \bar{v}_{C,s}^2$) summed across $M$ waveguide cells.



## Complete Theorem Reference (100% Coverage — 4/4 Theorems)

### `coaxial_weber_kohlrausch_invariance` (Lines 4642–4660)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 4642):
```lean
theorem coaxial_weber_kohlrausch_invariance {mu0 eps geom_log : F}
    (h_mu0 : (0 : F) < mu0) (h_eps : (0 : F) < eps) (h_geom : (0 : F) < geom_log) :
    let l_pul := mu0 * geom_log
    let c_pul := eps / geom_log
    (0 : F) < l_pul ∧
    (0 : F) < c_pul ∧
    l_pul * c_pul = mu0 * eps ∧
    (0 : F) < l_pul / c_pul
```

**Mathematical Formulation**:
$$\mu_0 > 0,\; \varepsilon > 0,\; g_{\mathrm{log}} = \frac{\ln(b/a)}{2\pi} > 0,\; l_{\mathrm{pul}} := \mu_0 g_{\mathrm{log}},\; c_{\mathrm{pul}} := \frac{\varepsilon}{g_{\mathrm{log}}} \implies l_{\mathrm{pul}} > 0 \;\land\; c_{\mathrm{pul}} > 0 \;\land\; l_{\mathrm{pul}} c_{\mathrm{pul}} = \mu_0 \varepsilon \;\land\; \frac{l_{\mathrm{pul}}}{c_{\mathrm{pul}}} > 0$$

**How It Is Proved**:
Establishes $l_{\mathrm{pul}} > 0$ (`hl`) via `OrderedField.mul_pos h_mu0 h_geom` and $c_{\mathrm{pul}} > 0$ (`hc`) via `div_pos h_eps h_geom`. Deduces $g_{\mathrm{log}} \neq 0$ (`ne_of_gt h_geom`), reassociates $(\mu_0 g_{\mathrm{log}})(\varepsilon / g_{\mathrm{log}}) = \mu_0 (g_{\mathrm{log}} (\varepsilon / g_{\mathrm{log}}))$ via `mul_assoc`, and cancels the cross-sectional geometry factor identically via `mul_div_cancel_left eps h_geom_ne` to yield $l_{\mathrm{pul}} c_{\mathrm{pul}} = \mu_0 \varepsilon$ (`h_wk`). Finally proves strict positivity of squared surge impedance $Z_0^2 = l_{\mathrm{pul}} / c_{\mathrm{pul}} > 0$ via `div_pos hl hc`.

**Physical & Engineering Implications**:
Formalizes the historic **Weber–Kohlrausch / Heaviside TEM geometric invariance**: while characteristic surge impedance $Z_0 = \sqrt{l_{\mathrm{pul}}/c_{\mathrm{pul}}} = g_{\mathrm{log}}\sqrt{\mu_0/\varepsilon}$ depends directly on the inner/outer coaxial radius ratio $b/a$, the geometric logarithm $\ln(b/a)/(2\pi)$ cancels out of $l_{\mathrm{pul}} c_{\mathrm{pul}} = \mu_0 \varepsilon$, proving that TEM phase velocity $v_{\mathrm{wave}} = 1/\sqrt{l_{\mathrm{pul}} c_{\mathrm{pul}}} = 1/\sqrt{\mu_0 \varepsilon}$ (reducing in vacuum to the speed of light $c_0 = 1/\sqrt{\mu_0 \varepsilon_0}$) is invariant to conductor cross-section geometry!

### `telegrapher_cell_poynting_step` (Lines 4670–4705)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 4670):
```lean
theorem telegrapher_cell_poynting_step
    (dL dC dR dG dt iL_0 iL_1 vC_0 vC_1 iL_bar v_C_bar v_in i_out : F)
    (h_iL_bar : iL_bar = (iL_1 + iL_0) / 2)
    (h_vC_bar : v_C_bar = (vC_1 + vC_0) / 2)
    (h_faraday : dL * (iL_1 - iL_0) = dt * ((v_in - v_C_bar) - dR * iL_bar))
    (h_gauss : dC * (vC_1 - vC_0) = dt * ((iL_bar - i_out) - dG * v_C_bar)) :
    (((dL * sq iL_1) / 2 + (dC * sq vC_1) / 2) -
     ((dL * sq iL_0) / 2 + (dC * sq vC_0) / 2)) +
      dt * (dR * sq iL_bar + dG * sq v_C_bar) =
    dt * (v_in * iL_bar - v_C_bar * i_out)
```

**Mathematical Formulation**:
$$\left[\left(\frac{dL \, i_{L,1}^2}{2} + \frac{dC \, v_{C,1}^2}{2}\right) - \left(\frac{dL \, i_{L,0}^2}{2} + \frac{dC \, v_{C,0}^2}{2}\right)\right] + \Delta t \left(dR \, \bar{i}_L^2 + dG \, \bar{v}_C^2\right) = \Delta t \left(v_{\mathrm{in}} \bar{i}_L - \bar{v}_C i_{\mathrm{out}}\right)$$

**How It Is Proved**:
Applies `midpoint_quadratic_diff` separately to the cell's series magnetic storage (`h_mag`) using the Implicit Midpoint Faraday law $dL(i_{L,1} - i_{L,0}) = \Delta t ((v_{\mathrm{in}} - \bar{v}_C) - dR\,\bar{i}_L)$, and to the shunt dielectric storage (`h_elec`) using the Gauss displacement-current continuity law $dC(v_{C,1} - v_{C,0}) = \Delta t ((\bar{i}_L - i_{\mathrm{out}}) - dG\,\bar{v}_C)$. Splitting $\Delta E_{\mathrm{cell}}$ via `sub_add_sub_comm` and adding `h_mag` and `h_elec` causes the internal magnetic-to-electric coupling power $-\bar{v}_C \bar{i}_L + \bar{v}_C \bar{i}_L$ to cancel identically via `sub_add_sub_cancel`, leaving only the boundary Poynting flux difference $\Delta t (v_{\mathrm{in}} \bar{i}_L - \bar{v}_C i_{\mathrm{out}})$ minus cell Joule losses.

**Physical & Engineering Implications**:
Establishes the discrete 1D **Poynting Theorem** on a single staggered T/L waveguide cell: electromagnetic energy is neither created nor destroyed by spatial/temporal discretization when integrated with Implicit Midpoint, ensuring zero artificial numerical attenuation (dispersion-only symplectic propagation) in high-speed SerDes and RF interconnect models.

### `telegrapher_chain_poynting_balance` (Lines 4724–4807)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 4724):
```lean
theorem telegrapher_chain_poynting_balance
    (M : Nat) (dt v_left v_right i_left i_right : F)
    (dL dC dR dG iL_0 iL_1 vC_0 vC_1 iL_bar v_C_bar v_port i_port : Nat → F)
    (h_iL_bar : ∀ s : Nat, s < M → iL_bar s = (iL_1 s + iL_0 s) / 2)
    (h_vC_bar : ∀ s : Nat, s < M → v_C_bar s = (vC_1 s + vC_0 s) / 2)
    (h_faraday : ∀ s : Nat, s < M →
      dL s * (iL_1 s - iL_0 s) = dt * ((v_port s - v_C_bar s) - dR s * iL_bar s))
    (h_gauss : ∀ s : Nat, s < M →
      dC s * (vC_1 s - vC_0 s) = dt * ((iL_bar s - i_port (s + 1)) - dG s * v_C_bar s))
    (h_v_link : ∀ s : Nat, s < M → v_port (s + 1) = v_C_bar s)
    (h_i_link : ∀ s : Nat, s < M → i_port s = iL_bar s)
    (h_v_left : v_port 0 = v_left)
    (h_v_right : v_port M = v_right)
    (h_i_left : i_port 0 = i_left)
    (h_i_right : i_port M = i_right) :
    let E_chain_0 := telegrapherChainEnergy dL dC iL_0 vC_0
    let E_chain_1 := telegrapherChainEnergy dL dC iL_1 vC_1
    let Q_chain_loss := telegrapherChainLoss dt dR dG iL_bar v_C_bar
    (E_chain_1 M - E_chain_0 M) + Q_chain_loss M =
      dt * (v_left * i_left - v_right * i_right)
```

**Mathematical Formulation**:
$$\left(E_{\mathrm{chain},1}(M) - E_{\mathrm{chain},0}(M)\right) + Q_{\mathrm{chain\_loss}}(M) = \Delta t \left(v_{\mathrm{left}} i_{\mathrm{left}} - v_{\mathrm{right}} i_{\mathrm{right}}\right)$$

**How It Is Proved**:
Proves a universally quantified inductive telescoping lemma `h_telescope` by structural induction on cell count `m : Nat`. In the base case `m = 0`, both energy/loss sums and $v_{\mathrm{port}}(0)i_{\mathrm{port}}(0) - v_{\mathrm{port}}(0)i_{\mathrm{port}}(0)$ reduce to $0$. In the inductive step `succ m ih`, restricts the universally quantified cell hypotheses from $s < m + 1$ to $s < m$ via `Nat.le.step`, invokes `telegrapher_cell_poynting_step` on cell `m` rewritten with inter-cell continuity links `v_port (m + 1) = v_C_bar m` and `i_port m = iL_bar m`, and telescopes the adjacent interface Poynting fluxes $(v_0 i_0 - v_m i_m) + (v_m i_m - v_{m+1} i_{m+1}) = v_0 i_0 - v_{m+1} i_{m+1}$ via `sub_add_sub_cancel`. Specializing `m = M` and rewriting terminal ports yields the global balance.

**Physical & Engineering Implications**:
Holds for inhomogeneous, tapered, and multi-segment transmission lines (`dL s`, `dC s`, `dR s`, `dG s` varying arbitrarily with cell index $s < M$): internal impedance-mismatch reflections redistribute forward and backward traveling waves without ever violating global Poynting energy conservation.

### `telegrapher_lossless_two_cap_wave_invariance` (Lines 4815–4888)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 4815):
```lean
theorem telegrapher_lossless_two_cap_wave_invariance
    (M : Nat) (dt C1 C2 vLeft_0 vLeft_1 vRight_0 vRight_1 v_left v_right i_left i_right : F)
    (dL dC dR dG iL_0 iL_1 vC_0 vC_1 iL_bar v_C_bar v_port i_port : Nat → F)
    (h_lossless : ∀ s : Nat, dR s = 0 ∧ dG s = 0)
    (h_iL_bar : ∀ s : Nat, s < M → iL_bar s = (iL_1 s + iL_0 s) / 2)
    (h_vC_bar : ∀ s : Nat, s < M → v_C_bar s = (vC_1 s + vC_0 s) / 2)
    (h_faraday : ∀ s : Nat, s < M →
      dL s * (iL_1 s - iL_0 s) = dt * ((v_port s - v_C_bar s) - dR s * iL_bar s))
    (h_gauss : ∀ s : Nat, s < M →
      dC s * (vC_1 s - vC_0 s) = dt * ((iL_bar s - i_port (s + 1)) - dG s * v_C_bar s))
    (h_v_link : ∀ s : Nat, s < M → v_port (s + 1) = v_C_bar s)
    (h_i_link : ∀ s : Nat, s < M → i_port s = iL_bar s)
    (h_v_left : v_port 0 = v_left)
    (h_v_right : v_port M = v_right)
    (h_i_left : i_port 0 = i_left)
    (h_i_right : i_port M = i_right)
    (h_cap_left : C1 * (vLeft_1 - vLeft_0) = -dt * i_left)
    (h_mid_left : v_left = (vLeft_1 + vLeft_0) / 2)
    (h_cap_right : C2 * (vRight_1 - vRight_0) = dt * i_right)
    (h_mid_right : v_right = (vRight_1 + vRight_0) / 2) :
    let E_chain_0 := telegrapherChainEnergy dL dC iL_0 vC_0
    let E_chain_1 := telegrapherChainEnergy dL dC iL_1 vC_1
    (((C1 * sq vLeft_1) / 2 + E_chain_1 M + (C2 * sq vRight_1) / 2) -
     ((C1 * sq vLeft_0) / 2 + E_chain_0 M + (C2 * sq vRight_0) / 2)) = 0
```

**Mathematical Formulation**:
$$\forall s,\; dR_s = 0 \;\land\; dG_s = 0 \implies \left(\frac{C_1 v_{\mathrm{Left},1}^2}{2} + E_{\mathrm{chain},1}(M) + \frac{C_2 v_{\mathrm{Right},1}^2}{2}\right) - \left(\frac{C_1 v_{\mathrm{Left},0}^2}{2} + E_{\mathrm{chain},0}(M) + \frac{C_2 v_{\mathrm{Right},0}^2}{2}\right) = 0$$

**How It Is Proved**:
Invokes `telegrapher_chain_poynting_balance` across the $M$-cell waveguide (`h_chain_bal`), evaluates `telegrapherChainLoss = 0` (`h_loss_zero`) under `h_lossless` ($dR_s = 0, dG_s = 0$) via `finSum_congr` and `finSum_zero`, and computes the boundary capacitor energy steps using `midpoint_quadratic_diff`: $\Delta(\frac{1}{2} C_1 v_{\mathrm{Left}}^2) = -\Delta t (v_{\mathrm{left}} i_{\mathrm{left}})$ (`h_left_diff`, discharging into port 0) and $\Delta(\frac{1}{2} C_2 v_{\mathrm{Right}}^2) = +\Delta t (v_{\mathrm{right}} i_{\mathrm{right}})$ (`h_right_diff`, charging from port $M$). A final `calc` block cancels $(-P_L) + (P_L - P_R) + P_R = 0$ via `neg_add_cancel`.

**Physical & Engineering Implications**:
Resolves the **Two-Capacitor Wave-Reflection Paradox** without ad-hoc lumped resistance: when a charged capacitor $C_1$ switches onto an uncharged capacitor $C_2$ through a lossless transmission line ($R = 0, G = 0$), the missing electrostatic energy is not lost—it resides in counter-propagating electromagnetic TEM wave packets bouncing back and forth inside the waveguide ($E_{\mathrm{chain}}(M)$), conserving total system energy $\Delta E_{\mathrm{total}} = 0$ identically at every step!

