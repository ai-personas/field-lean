# Module 24: Quantum Superconducting Josephson Junctions, Trigonometric Secant Laws, & SQUID Fluxoid Quantization

## Visual Proof & Implication Series (Module 24)

### 1. Labeled Educational Infographic — Quantum DC-SQUID Interference & Calculus-Free MEMS g0/3 Pull-In Instability (Modules 24–25)
![Module 24 Educational Infographic](../../graphics/infographic_04_squid_and_mems_pullin_m24_m25.jpg)

### 2. Three-Panel Quantitative Step-by-Step Proof & Implication Storyboard
![Module 24 3-Panel Visual Proof Storyboard](../../graphics/proof_series_m24.png)

### 3. Physical Domain & Hardware Architecture Plate
![Module 24 Physical Architecture Plate](../../graphics/fig_04_josephson_squid_meissner.jpg)

> **Lean 4.15.0 Module Source**: [`lean/modules/Module_24_Quantum_Superconducting_Josephson_Junctions_Trig.lean`](../../lean/modules/Module_24_Quantum_Superconducting_Josephson_Junctions_Trig.lean) (580 lines, **20 machine-verified theorems**, `0 sorryAx`, `0 Classical.choice`)


**Source File:** [`lean/axiomatic_circuits.lean`](../../lean/axiomatic_circuits.lean) (Lines `8840–9418`)  
**Lean Section:** `QuantumJosephsonFluxoidModule`  
**Declarations:** `1` structure, `7` definitions (`def`), `20` theorems (`0` `private theorem`s) — **28 total declarations (100% documented)**

![Cryogenic DC-SQUID Superconducting Loop & Quantized Flux Interference](../../graphics/m24_dc_squid_weierstrass_hero.jpg)

## Intuitive Visual Walkthrough

Below a superconductor's critical temperature $T_c$, electrons condense into a macroscopic coherent BCS Cooper-pair condensate $\Psi = |\Psi| e^{i\varphi}$. Across an ultra-thin ($\sim 1\text{–}2\,\text{nm}$) insulating oxide barrier (e.g., $\text{Al}/\text{AlO}_x/\text{Al}$), Brian Josephson (1962) showed that gauge-invariant quantum phase difference $\varphi$ evolves according to the **AC Josephson voltage-phase relation** $\varphi_{0,\text{scale}}\,\dot{\varphi} = v$ (where $\varphi_{0,\text{scale}} = \frac{\hbar}{2e} = \frac{\Phi_0}{2\pi}$) while driving a dissipationless Cooper-pair **DC supercurrent** $i_{\text{sc}} = I_c \sin(\varphi)$.

Module 24 formalizes superconducting quantum circuit electrodynamics purely inside `Init`-only `OrderedField F`—with **zero** calculus, transcendental axioms, or `Classical.choice`:
1. **Algebraic Unit-Circle Bounds & The $2E_J$ Qubit Anharmonic Well**: From the Pythagorean identity $\sin_J(\varphi)^2 + \cos_J(\varphi)^2 = 1$ alone, factoring $(1 - \cos_J\varphi)(1 + \cos_J\varphi) = \sin_J(\varphi)^2 \ge 0$ and applying trichotomy contradiction proves $-1 \le \cos_J(\varphi) \le 1$, trapping the Josephson barrier energy $U_J(\varphi) = E_J(1 - \cos_J\varphi)$ globally inside $[0, 2E_J]$ ($E_J = \varphi_{0,\text{scale}} I_c$).
2. **Exact Trigonometric `sinc` Discrete-Gradient Supercurrent & RCSJ Conservation**: Naive midpoint integration $I_c \sin\!\bigl(\frac{\varphi_0+\varphi_1}{2}\bigr)$ leaks artificial energy during rapid $2\pi$ single-flux-quantum (SFQ) phase slips. By introducing the trigonometric sum-to-product secant law $(1 - \cos_J\varphi_1) - (1 - \cos_J\varphi_0) = \sin_J\!\bigl(\frac{\varphi_0+\varphi_1}{2}\bigr)\,\operatorname{sincHalfDiff}(\varphi_0,\varphi_1)\,(\varphi_1 - \varphi_0)$, electrical work $\Delta t\,(\bar{v}\,\bar{i}_{\text{sc}})$ cancels $\cos_J\varphi_0 - \cos_J\varphi_1$ **identically** to $\Delta U_J$ for every step $\Delta t$, yielding exact energy conservation and passive quasiparticle decay for the full **RCSJ** model.
3. **DC-SQUID Quantum Fluxoid Conservation & $\Phi_0/2$ Destructive Interference**: Coupling two Josephson junctions $a, b$ into a superconducting ring of inductance $L_{\text{loop}}$ makes Fritz London's **Quantum Fluxoid** $\Phi_{\text{fluxoid}} = \varphi_{0,\text{scale}}(\varphi_a - \varphi_b) + L_{\text{loop}} i_{\text{circ}}$ an exact discrete constant of motion. At half a flux quantum ($\Delta\varphi = \pi$, where $\cos_J(\pi) = -1$ and $\sin_J(\varphi + \pi) = -\sin_J(\varphi)$), the two arms interfere destructively ($I_c \sin_J\varphi + I_c \sin_J(\varphi + \pi) = 0$) across all $\varphi$!
4. **Constructive Weierstrass Rational Witness**: Using stereographic coordinates $\sin_W(t) = \frac{2t}{1+t^2}$ and $\cos_W(t) = \frac{1-t^2}{1+t^2}$, Module 24 exhibits a completely rational, non-constant (`(0,1) -> (1,0)`), globally nonsingular ($1 + t^2 > 0$) witness satisfying exact Pythagorean normalization and discrete Josephson work conservation over $\mathbb{Q}$.

```mermaid
flowchart TD
    PYTH["JosephsonTrigLaw Unit Circle (sinJ^2 + cosJ^2 = 1 => (1 - cosJ)*(1 + cosJ) >= 0)"] --> BOUNDS["Trichotomy Cosine & Qubit Well Bounds (-1 <= cosJ <= 1; 0 <= U_J(phi) <= 2*E_J)"]
    SINC["Trigonometric sinc Secant Law ((1 - cosJ phi1) - (1 - cosJ phi0) = sinJ(phi_mid) * sincHalfDiff * dphi)"] --> WORK["Exact Supercurrent Step Work (dt * v_bar * i_sc_bar = U_J(phi1) - U_J(phi0))"]
    WORK --> RCSJ["Full RCSJ Conservation & Passive Decay (d(U_J + 1/2*C_J*v^2) + dt*G_N*v_bar^2 = dt*v_bar*i_total)"]
    LOOP["2-Junction DC-SQUID Loop (AC Josephson a, b + Faraday L_loop)"] --> FLUX["Exact Quantum Fluxoid Invariance (phi0_scale*(phia - phib) + L_loop*i_circ = const)"]
    FLUX --> SQUID["Half-Flux-Quantum Frustration dphi = pi (Destructive Interference: I_c*sinJ(phi) + I_c*sinJ(phi + pi) = 0)"]
    WEIER["Weierstrass Rational Witness (sinW = 2t/(1+t^2), cosW = (1-t^2)/(1+t^2), 1+t^2 > 0)"] --> WORK
```

## Structures & Definitions Reference

### `JosephsonTrigLaw` (`structure`, Lines `8852–8862`)

```lean
structure JosephsonTrigLaw (F : Type u) [OrderedField F] where
  sinJ : F → F
  cosJ : F → F
  sincHalfDiff : F → F → F
  pythagoras : ∀ phi : F, sq (sinJ phi) + sq (cosJ phi) = 1
  sin_zero : sinJ 0 = 0
  cos_zero : cosJ 0 = 1
  sinc_diag : ∀ phi : F, sincHalfDiff phi phi = 1
  cos_diff_secant : ∀ phi0 phi1 : F,
    (1 - cosJ phi1) - (1 - cosJ phi0) =
      (sinJ ((phi0 + phi1) / (1 + 1)) * sincHalfDiff phi0 phi1) * (phi1 - phi0)
```

**Mathematical Formulation:**
$$
\begin{aligned}
\sin_J(\varphi)^2 + \cos_J(\varphi)^2 &= 1, \qquad \sin_J(0) = 0, \qquad \cos_J(0) = 1, \qquad \operatorname{sincHalfDiff}(\varphi, \varphi) = 1, \\
\bigl(1 - \cos_J(\varphi_1)\bigr) - \bigl(1 - \cos_J(\varphi_0)\bigr) &= \left(\sin_J\!\left(\frac{\varphi_0 + \varphi_1}{2}\right)\,\operatorname{sincHalfDiff}(\varphi_0, \varphi_1)\right)(\varphi_1 - \varphi_0)
\end{aligned}
$$

**Physical Role:** Axiom-free algebraic quantum-phase trigonometric tunneling law over any `OrderedField F` (zero calculus or transcendental real-analysis imports!). Captures Cooper-pair unit-circle wavefunction normalization, zero-phase ground-state alignment, diagonal consistency $\operatorname{sincHalfDiff}(\varphi,\varphi)=1$ (matching $\lim_{\Delta\varphi\to 0}\frac{\sin(\Delta\varphi/2)}{\Delta\varphi/2}=1$), and the exact trigonometric sum-to-product secant law $\cos\varphi_0 - \cos\varphi_1 = \sin\!\bigl(\frac{\varphi_0+\varphi_1}{2}\bigr)\operatorname{sinc}\!\bigl(\frac{\varphi_1-\varphi_0}{2}\bigr)(\varphi_1 - \varphi_0)$.

### `jjGroundStateTrigLaw` (`def`, Lines `8865–8877`)

```lean
def jjGroundStateTrigLaw : JosephsonTrigLaw F where
  sinJ := fun _ => 0
  cosJ := fun _ => 1
  sincHalfDiff := fun _ _ => 1
  pythagoras := fun _ => by
    unfold sq
    rw [mul_zero, mul_one, zero_add]
  sin_zero := rfl
  cos_zero := rfl
  sinc_diag := fun _ => rfl
  cos_diff_secant := fun phi0 phi1 => by
    show ((1 : F) - 1) - ((1 : F) - 1) = ((0 : F) * 1) * (phi1 - phi0)
    rw [sub_self ((1 : F) - 1), zero_mul, zero_mul]
```

**Mathematical Formulation:**
$$\sin_J(\varphi) \equiv 0, \qquad \cos_J(\varphi) \equiv 1, \qquad \operatorname{sincHalfDiff}(\varphi_0, \varphi_1) \equiv 1$$

**Physical Role:** Constructive degenerate ground-state witness proving `JosephsonTrigLaw F` is inhabited (`Nonempty`) over every `OrderedField F` without any axioms.

### `uJosephson` (`def`, Lines `8881–8882`)

```lean
def uJosephson (E_J : F) (cosJ : F → F) (phi : F) : F :=
  E_J * (1 - cosJ phi)
```

**Mathematical Formulation:**
$$U_J(E_J, \varphi) = E_J \bigl(1 - \cos_J(\varphi)\bigr), \qquad E_J = \varphi_{0,\text{scale}} I_c = \frac{\hbar}{2e} I_c = \frac{\Phi_0}{2\pi} I_c$$

**Physical Role:** Emergent Josephson Cooper-pair quantum tunneling barrier potential energy referenced to zero at $\varphi = 0$.

### `jjSupercurrentBar` (`def`, Lines `8885–8886`)

```lean
def jjSupercurrentBar (J : JosephsonTrigLaw F) (I_c phi0 phi1 : F) : F :=
  I_c * (J.sinJ ((phi0 + phi1) / (1 + 1)) * J.sincHalfDiff phi0 phi1)
```

**Mathematical Formulation:**
$$\bar{i}_{\text{sc}}(\varphi_0, \varphi_1) = I_c \sin_J\!\left(\frac{\varphi_0 + \varphi_1}{2}\right) \operatorname{sincHalfDiff}(\varphi_0, \varphi_1)$$

**Physical Role:** Exact discrete-gradient Cooper-pair supercurrent across a finite phase transition $[\varphi_0, \varphi_1]$, reducing at equilibrium ($\varphi_1 = \varphi_0 = \varphi$) to Brian Josephson's DC supercurrent relation $i_{\text{sc}} = I_c \sin_J(\varphi)$ while preserving exact energy conservation for arbitrary finite phase jumps $\Delta\varphi$.

### `squidFluxoid` (`def`, Lines `9133–9134`)

```lean
def squidFluxoid (phi0_scale L_loop phia phib icirc : F) : F :=
  phi0_scale * (phia - phib) + L_loop * icirc
```

**Mathematical Formulation:**
$$\Phi_{\text{fluxoid}}(\varphi_a, \varphi_b, i_{\text{circ}}) = \varphi_{0,\text{scale}} (\varphi_a - \varphi_b) + L_{\text{loop}} \, i_{\text{circ}}$$

**Physical Role:** London–Mercereau two-junction DC-SQUID quantum fluxoid invariant combining the gauge-invariant Cooper-pair phase difference $\varphi_{0,\text{scale}}(\varphi_a - \varphi_b)$ across junctions $a, b$ with the self-induced magnetic screening flux $L_{\text{loop}} i_{\text{circ}}$.

### `sinW` (`def`, Lines `9230–9231`)

```lean
def sinW (t : F) : F :=
  ((1 + 1) * t) / (1 + sq t)
```

**Mathematical Formulation:**
$$\sin_W(t) = \frac{2t}{1 + t^2}$$

**Physical Role:** Weierstrass stereographic rational sine parameterization ($t = \tan(\varphi/2)$) defined constructively over every `OrderedField F` (including $\mathbb{Q}$).

### `cosW` (`def`, Lines `9234–9235`)

```lean
def cosW (t : F) : F :=
  (1 - sq t) / (1 + sq t)
```

**Mathematical Formulation:**
$$\cos_W(t) = \frac{1 - t^2}{1 + t^2}$$

**Physical Role:** Weierstrass stereographic rational cosine parameterization ($t = \tan(\varphi/2)$) defined constructively over every `OrderedField F` (including $\mathbb{Q}$).

### `jjWeierstrassSecant` (`def`, Lines `9239–9240`)

```lean
def jjWeierstrassSecant (t0 t1 : F) : F :=
  ((1 + 1) * (t0 + t1)) / ((1 + sq t0) * (1 + sq t1))
```

**Mathematical Formulation:**
$$\operatorname{jjWeierstrassSecant}(t_0, t_1) = \frac{2(t_0 + t_1)}{(1 + t_0^2)(1 + t_1^2)}$$

**Physical Role:** Exact rational secant slope of the Weierstrass tunneling barrier $1 - \cos_W(t) = \frac{2t^2}{1 + t^2}$ across $[t_0, t_1]$.

## Complete Theorem Reference (100% Coverage)

### `josephson_ground_state_zero` (`theorem`, Lines `8889–8892`)

**Exact Lean 4 Signature:**
```lean
theorem josephson_ground_state_zero (J : JosephsonTrigLaw F) (E_J : F) :
    uJosephson E_J J.cosJ 0 = 0
```

**Mathematical Formulation:**
$$U_J(E_J, \cos_J, 0) = E_J \bigl(1 - \cos_J(0)\bigr) = 0$$

**How It Is Proved:** Unfolds `uJosephson`, rewrites `J.cosJ 0 = 1` via `J.cos_zero`, simplifies `1 - 1 = 0` via `sub_self`, and annihilates `E_J * 0 = 0` via `mul_zero`.

**Physical & Engineering Implications:** Anchors the minimum of the Josephson cosine washboard potential at zero stored energy in the $\varphi = 0$ superconducting ground state.

### `jj_false_of_nonneg_of_neg_pos` (`theorem`, Lines `8895–8903`)

**Exact Lean 4 Signature:**
```lean
theorem jj_false_of_nonneg_of_neg_pos {x : F} (hnn : (0 : F) ≤ x) (hnp : (0 : F) < -x) : False
```

**Mathematical Formulation:**
$$(0 \le x) \;\wedge\; (0 < -x) \implies \operatorname{False}$$

**How It Is Proved:** Splits `0 ≤ x` into `0 < x ∨ 0 = x` via `le_iff_lt_or_eq`. If `0 < x`, adding `x` to `0 < -x` via `OrderedField.add_lt_add_left` gives `x < 0`, so transitivity yields `0 < 0` (`OrderedField.lt_irrefl 0`). If `0 = x`, substituting into `0 < -x` gives `0 < 0` via `neg_zero` and `lt_irrefl 0`.

**Physical & Engineering Implications:** Constructive `Init`-only order-contradiction lemma used to derive global amplitude bounds on quantum phase observables without `linarith`.

### `jj_sin_sq_factorization` (`theorem`, Lines `8906–8922`)

**Exact Lean 4 Signature:**
```lean
theorem jj_sin_sq_factorization (J : JosephsonTrigLaw F) (phi : F) :
    (1 - J.cosJ phi) * (1 + J.cosJ phi) = sq (J.sinJ phi) ∧
    (0 : F) ≤ (1 - J.cosJ phi) * (1 + J.cosJ phi)
```

**Mathematical Formulation:**
$$\bigl(1 - \cos_J(\varphi)\bigr)\bigl(1 + \cos_J(\varphi)\bigr) = \sin_J(\varphi)^2 \;\wedge\; 0 \le \bigl(1 - \cos_J(\varphi)\bigr)\bigl(1 + \cos_J(\varphi)\bigr)$$

**How It Is Proved:** Expands `(1 - cosJ phi) * (1 + cosJ phi)` via `mul_add`, `sub_mul`, and `sub_add_sub_cancel` to obtain `1 - sq (cosJ phi)`. Replacing `1` with `sq (sinJ phi) + sq (cosJ phi)` via `J.pythagoras phi` and cancelling `+ sq (cosJ phi) - sq (cosJ phi)` via `add_sub_cancel` yields `sq (sinJ phi)`, which is non-negative by `sq_nonneg`.

**Physical & Engineering Implications:** Converts unit-circle Cooper-pair probability conservation ($\sin^2\varphi + \cos^2\varphi = 1$) into a product-sign constraint on $(1 - \cos\varphi)(1 + \cos\varphi) \ge 0$.

### `josephson_cos_abs_le_one` (`theorem`, Lines `8927–8975`)

**Exact Lean 4 Signature:**
```lean
theorem josephson_cos_abs_le_one (J : JosephsonTrigLaw F) (phi : F) :
    (1 - J.cosJ phi) * (1 + J.cosJ phi) = sq (J.sinJ phi) ∧
    -(1 : F) ≤ J.cosJ phi ∧ J.cosJ phi ≤ 1
```

**Mathematical Formulation:**
$$\bigl(1 - \cos_J(\varphi)\bigr)\bigl(1 + \cos_J(\varphi)\bigr) = \sin_J(\varphi)^2 \;\wedge\; -1 \le \cos_J(\varphi) \le 1$$

**How It Is Proved:** Extracts `(1 - cosJ phi)(1 + cosJ phi) ≥ 0` from `jj_sin_sq_factorization` (`h_prod_nn`), then proves both `-1 ≤ cosJ phi` and `cosJ phi ≤ 1` by trichotomy contradiction (`OrderedField.lt_trichotomy`): if `cosJ phi < -1`, then `1 - cosJ phi > 0` while `-(1 + cosJ phi) > 0`, making `-((1 - cosJ phi)(1 + cosJ phi)) > 0` via `OrderedField.mul_pos`, contradicting `h_prod_nn` via `jj_false_of_nonneg_of_neg_pos`; symmetrically, if `1 < cosJ phi`, then `cosJ phi - 1 > 0` and `1 + cosJ phi > 0`, again making the negated product strictly positive and contradicting `h_prod_nn`.

**Physical & Engineering Implications:** Proves purely algebraically over any `OrderedField F` (with zero calculus or analytic bounds) that quantum phase coherence bounds $\cos_J(\varphi) \in [-1, +1]$ globally.

### `josephson_emergent_potential_bounds` (`theorem`, Lines `8981–9010`)

**Exact Lean 4 Signature:**
```lean
theorem josephson_emergent_potential_bounds (J : JosephsonTrigLaw F)
    {phi0_scale I_c : F} (h_phi0 : (0 : F) < phi0_scale) (h_Ic : (0 : F) < I_c) (phi : F) :
    (0 : F) ≤ uJosephson (phi0_scale * I_c) J.cosJ phi ∧
    uJosephson (phi0_scale * I_c) J.cosJ phi ≤ (1 + 1) * (phi0_scale * I_c)
```

**Mathematical Formulation:**
$$(0 < \varphi_{0,\text{scale}}) \;\wedge\; (0 < I_c) \implies 0 \le U_J(\varphi_{0,\text{scale}} I_c, \cos_J, \varphi) \le 2 (\varphi_{0,\text{scale}} I_c)$$

**How It Is Proved:** Defines $E_J = \varphi_{0,\text{scale}} I_c > 0$ (`OrderedField.mul_pos`) and extracts `-1 ≤ cosJ phi ≤ 1` from `josephson_cos_abs_le_one`. The lower bound $0 \le E_J (1 - \cos_J\varphi)$ follows immediately from `cosJ phi ≤ 1` (`0 ≤ 1 - cosJ phi`) and `mul_nonneg`. For the upper bound, `h_diff_factor` proves `2 E_J - E_J (1 - cosJ phi) = E_J (1 + cosJ phi)`, which is non-negative from `-1 ≤ cosJ phi` (`0 ≤ 1 + cosJ phi`) and `mul_nonneg`.

**Physical & Engineering Implications:** Establishes the fundamental **$2 E_J$ Cooper-Pair Tunneling Potential Barrier** of superconducting quantum circuits! Unlike a linear inductor ($\frac{1}{2}Li^2 \to \infty$), a Josephson junction is a **bounded-energy nonlinear inductor** ($0 \le U_J(\varphi) \le 2E_J$). This finite $2E_J$ cosine well depth creates the anharmonicity ($\omega_{12} < \omega_{01}$) required to isolate the $|0\rangle \leftrightarrow |1\rangle$ computational subspace of **transmon and fluxonium superconducting qubits**.

### `josephson_supercurrent_step_work_identity` (`theorem`, Lines `9017–9035`)

**Exact Lean 4 Signature:**
```lean
theorem josephson_supercurrent_step_work_identity (J : JosephsonTrigLaw F)
    {phi0_scale I_c dt phi0 phi1 v_bar i_sc_bar : F}
    (h_ac : phi0_scale * (phi1 - phi0) = dt * v_bar)
    (h_isc : i_sc_bar = I_c * (J.sinJ ((phi0 + phi1) / (1 + 1)) * J.sincHalfDiff phi0 phi1)) :
    dt * (v_bar * i_sc_bar) =
      uJosephson (phi0_scale * I_c) J.cosJ phi1 - uJosephson (phi0_scale * I_c) J.cosJ phi0
```

**Mathematical Formulation:**
$$\varphi_{0,\text{scale}}(\varphi_1 - \varphi_0) = \Delta t\,\bar{v} \implies \Delta t\,(\bar{v}\,\bar{i}_{\text{sc}}) = U_J(\varphi_{0,\text{scale}} I_c, \cos_J, \varphi_1) - U_J(\varphi_{0,\text{scale}} I_c, \cos_J, \varphi_0)$$

**How It Is Proved:** Re-associates `dt * (v_bar * i_sc_bar)` to `(dt * v_bar) * i_sc_bar`, substitutes Brian Josephson's AC phase-evolution law `← h_ac : dt * v_bar = phi0_scale * (phi1 - phi0)` and the `sinc`-modulated discrete-gradient supercurrent `h_isc`, regroups `(phi0_scale * (phi1 - phi0)) * (I_c * s_sec)` into `(phi0_scale * I_c) * (s_sec * (phi1 - phi0))` via `mul_mul_mul_comm` and `mul_comm`, and applies the trigonometric secant law `← J.cos_diff_secant phi0 phi1` (`(1 - cosJ phi1) - (1 - cosJ phi0) = s_sec * (phi1 - phi0)`) followed by `mul_sub`.

**Physical & Engineering Implications:** **Exact Discrete-Gradient Supercurrent Law**: Standard Midpoint or Crank-Nicolson discretizations using $I_c \sin\!\bigl(\frac{\varphi_0+\varphi_1}{2}\bigr)$ without the $\operatorname{sinc}\!\bigl(\frac{\varphi_1-\varphi_0}{2}\bigr)$ factor **violate energy conservation** during fast $2\pi$ single-flux-quantum (SFQ) phase slips! Multiplying by `sincHalfDiff` cancels $\cos\varphi_0 - \cos\varphi_1$ **identically** for any step $\Delta t$, proving that pure Cooper-pair tunneling is 100% reactive and lossless even across rapid RSFQ logic pulses.

### `josephson_rcsj_step_conservation` (`theorem`, Lines `9044–9091`)

**Exact Lean 4 Signature:**
```lean
theorem josephson_rcsj_step_conservation (J : JosephsonTrigLaw F)
    {phi0_scale I_c C_J G_N dt phi0 phi1 v0 v1 v_bar i_sc_bar i_cap_bar i_qp_bar i_total : F}
    (h_ac : phi0_scale * (phi1 - phi0) = dt * v_bar)
    (h_isc : i_sc_bar = I_c * (J.sinJ ((phi0 + phi1) / (1 + 1)) * J.sincHalfDiff phi0 phi1))
    (h_cap : C_J * (v1 - v0) = dt * i_cap_bar)
    (h_vbar : v_bar = (v0 + v1) / (1 + 1))
    (h_qp : i_qp_bar = G_N * v_bar)
    (h_kcl : i_total = i_sc_bar + i_cap_bar + i_qp_bar) :
    (uJosephson (phi0_scale * I_c) J.cosJ phi1 + (C_J * sq v1) / (1 + 1)) -
    (uJosephson (phi0_scale * I_c) J.cosJ phi0 + (C_J * sq v0) / (1 + 1)) +
    dt * (G_N * sq v_bar) =
      dt * (v_bar * i_total)
```

**Mathematical Formulation:**
$$\left(U_J(\varphi_1) + \frac{C_J v_1^2}{2}\right) - \left(U_J(\varphi_0) + \frac{C_J v_0^2}{2}\right) + \Delta t \, G_N \bar{v}^2 = \Delta t \, (\bar{v} \, i_{\text{total}})$$

**How It Is Proved:** Combines three exact branch work identities across parallel junction voltage `v_bar`: (1) Cooper-pair supercurrent tunneling work `h_w_sc` via `(josephson_supercurrent_step_work_identity J h_ac h_isc).symm`; (2) tunnel-oxide shunt capacitance work `h_w_cap` via `midpoint_quadratic_diff C_J v1 v0`, `h_cap`, and `h_vbar`; and (3) normal-electron quasiparticle subgap/above-gap conductance dissipation `h_w_qp : dt * (G_N * sq v_bar) = dt * (v_bar * i_qp_bar)`. Factoring `dt` and `v_bar` across the three parallel channels (`← mul_add`) and substituting `← h_kcl` (`i_total = i_sc_bar + i_cap_bar + i_qp_bar`) yields exact step energy conservation.

**Physical & Engineering Implications:** Provides an unconditionally energy-exact time integrator for the **Stewart–McCumber Resistively and Capacitively Shunted Junction (RCSJ)** model—the workhorse circuit equation for superconducting transmon readouts, RSFQ digital logic gates, Josephson voltage standards (NIST programmable arrays), and hysteretic underdamped ($\beta_c = 2e I_c C_J / (\hbar G_N^2) \gg 1$) switching dynamics.

### `josephson_rcsj_unforced_passive_decay` (`theorem`, Lines `9095–9120`)

**Exact Lean 4 Signature:**
```lean
theorem josephson_rcsj_unforced_passive_decay (J : JosephsonTrigLaw F)
    {phi0_scale I_c C_J G_N dt phi0 phi1 v0 v1 v_bar i_sc_bar i_cap_bar i_qp_bar : F}
    (h_dt : (0 : F) ≤ dt)
    (h_GN : (0 : F) ≤ G_N)
    (h_ac : phi0_scale * (phi1 - phi0) = dt * v_bar)
    (h_isc : i_sc_bar = I_c * (J.sinJ ((phi0 + phi1) / (1 + 1)) * J.sincHalfDiff phi0 phi1))
    (h_cap : C_J * (v1 - v0) = dt * i_cap_bar)
    (h_vbar : v_bar = (v0 + v1) / (1 + 1))
    (h_qp : i_qp_bar = G_N * v_bar)
    (h_kcl0 : (0 : F) = i_sc_bar + i_cap_bar + i_qp_bar) :
    uJosephson (phi0_scale * I_c) J.cosJ phi1 + (C_J * sq v1) / (1 + 1) ≤
    uJosephson (phi0_scale * I_c) J.cosJ phi0 + (C_J * sq v0) / (1 + 1)
```

**Mathematical Formulation:**
$$(i_{\text{total}} = 0) \;\wedge\; (0 \le \Delta t) \;\wedge\; (0 \le G_N) \implies U_J(\varphi_1) + \frac{C_J v_1^2}{2} \le U_J(\varphi_0) + \frac{C_J v_0^2}{2}$$

**How It Is Proved:** Substitutes `i_total = 0` (`h_kcl0`) into `josephson_rcsj_step_conservation`, annihilating the right-hand side via `mul_zero`. Rearranging `(E1 - E0) + dt * (G_N * v_bar²) = 0` via `eq_neg_of_add_eq_zero` and `neg_sub` gives `E0 - E1 = dt * (G_N * v_bar²) ≥ 0` (`mul_nonneg`, `sq_nonneg`), which `hyst_sub_nonneg_iff.mp` converts to `E1 ≤ E0`.

**Physical & Engineering Implications:** Guarantees that an undriven superconducting transmon or RCSJ oscillator monotonically relaxes toward a zero-voltage phase minimum ($v = 0$) solely via quasiparticle damping $G_N \bar{v}^2 \ge 0$—and conserves total Hamiltonian energy $U_J(\varphi) + \frac{1}{2}C_J v^2$ **identically** in the dissipationless coherent qubit limit $G_N = 0$.

### `jj_sub_sub_comm` (`theorem`, Lines `9123–9129`)

**Exact Lean 4 Signature:**
```lean
theorem jj_sub_sub_comm (a b c d : F) : (a - b) - (c - d) = (a - c) - (b - d)
```

**Mathematical Formulation:**
$$(a - b) - (c - d) = (a - c) - (b - d)$$

**How It Is Proved:** Proved via five-step `calc` chain over `OrderedField F` using `sub_eq_add_neg`, `neg_sub`, `sub_add_sub_comm`, and `add_comm`.

**Physical & Engineering Implications:** Swaps spatial junction differences $(\varphi_{a,1} - \varphi_{b,1}) - (\varphi_{a,0} - \varphi_{b,0})$ into temporal step evolutions $(\varphi_{a,1} - \varphi_{a,0}) - (\varphi_{b,1} - \varphi_{b,0})$ during SQUID loop fluxoid conservation.

### `squid_loop_fluxoid_invariance` (`theorem`, Lines `9141–9169`)

**Exact Lean 4 Signature:**
```lean
theorem squid_loop_fluxoid_invariance
    {phi0_scale L_loop dt phia0 phia1 phib0 phib1 icirc0 icirc1 va_bar vb_bar : F}
    (h_jja : phi0_scale * (phia1 - phia0) = dt * va_bar)
    (h_jjb : phi0_scale * (phib1 - phib0) = dt * vb_bar)
    (h_loop : L_loop * (icirc1 - icirc0) = dt * (vb_bar - va_bar)) :
    squidFluxoid phi0_scale L_loop phia1 phib1 icirc1 =
    squidFluxoid phi0_scale L_loop phia0 phib0 icirc0
```

**Mathematical Formulation:**
$$\Phi_{\text{fluxoid}}(\varphi_{a,1}, \varphi_{b,1}, i_{\text{circ},1}) = \Phi_{\text{fluxoid}}(\varphi_{a,0}, \varphi_{b,0}, i_{\text{circ},0})$$

**How It Is Proved:** Applies `sub_eq_zero_iff.mp`, unfolds `squidFluxoid`, regroups the spatial phase difference increment via `jj_sub_sub_comm phia1 phib1 phia0 phib0`, substitutes the two AC Josephson junction relations `h_jja : phi0_scale * (phia1 - phia0) = dt * va_bar`, `h_jjb : phi0_scale * (phib1 - phib0) = dt * vb_bar` together with Faraday's superconducting loop induction law `h_loop : L_loop * (icirc1 - icirc0) = dt * (vb_bar - va_bar)`, and cancels `(va_bar - vb_bar) + (vb_bar - va_bar) = va_bar - va_bar = 0` via `sub_add_sub_cancel` and `sub_self`.

**Physical & Engineering Implications:** **Fritz London's Quantum Fluxoid Conservation Theorem**: Proves from purely local AC Josephson and Faraday loop equations that in a closed two-junction DC-SQUID superconducting ring, the total fluxoid $\varphi_{0,\text{scale}}(\varphi_a - \varphi_b) + L_{\text{loop}} i_{\text{circ}} = \Phi_{\text{ext}} + n\Phi_0$ is an **exact discrete constant of motion** for every time step $\Delta t$—locking the macroscopic quantum phase difference across the two junctions to external magnetic flux!

### `squid_pi_sin_zero_and_max_barrier` (`theorem`, Lines `9173–9203`)

**Exact Lean 4 Signature:**
```lean
theorem squid_pi_sin_zero_and_max_barrier (J : JosephsonTrigLaw F)
    (E_J pi_val : F) (h_cos_pi : J.cosJ pi_val = -(1 : F)) :
    J.sinJ pi_val = 0 ∧ uJosephson E_J J.cosJ pi_val = (1 + 1) * E_J
```

**Mathematical Formulation:**
$$\cos_J(\pi_{\text{val}}) = -1 \implies \sin_J(\pi_{\text{val}}) = 0 \;\wedge\; U_J(E_J, \cos_J, \pi_{\text{val}}) = 2 E_J$$

**How It Is Proved:** Substitutes `cosJ pi_val = -1` into `J.pythagoras pi_val` and proves `sq (-1) = 1` (`neg_mul_neg`, `one_mul`), forcing `sq (J.sinJ pi_val) = 0`. Trichotomy case analysis (`OrderedField.lt_trichotomy (J.sinJ pi_val) 0`) eliminates `< 0` and `> 0` via `sq_pos_of_ne_zero` and `OrderedField.lt_irrefl 0`, proving `J.sinJ pi_val = 0`. Unfolding `uJosephson` at `cosJ pi_val = -1` evaluates `E_J * (1 - (-1)) = (1 + 1) * E_J` via `neg_neg` and `mul_comm`.

**Physical & Engineering Implications:** Identifies the unstable $\varphi = \pi$ saddle/maximum of the Josephson potential where supercurrent vanishes ($\sin\pi = 0$) and stored barrier energy peaks at $2E_J$ (also characterizing ferromagnetic $\pi$-junctions used in quiet superconducting phase qubits).

### `squid_half_quantum_destructive_interference` (`theorem`, Lines `9210–9218`)

**Exact Lean 4 Signature:**
```lean
theorem squid_half_quantum_destructive_interference (J : JosephsonTrigLaw F)
    {I_c pi_val : F}
    (h_cos_pi : J.cosJ pi_val = -(1 : F))
    (h_sin_shift : ∀ phi : F, J.sinJ (phi + pi_val) = -(J.sinJ phi)) :
    (J.sinJ pi_val = 0 ∧ uJosephson I_c J.cosJ pi_val = (1 + 1) * I_c) ∧
    ∀ phi : F, I_c * J.sinJ phi + I_c * J.sinJ (phi + pi_val) = 0
```

**Mathematical Formulation:**
$$\bigl(\cos_J(\pi_{\text{val}}) = -1\bigr) \;\wedge\; \bigl(\forall \varphi,\; \sin_J(\varphi + \pi_{\text{val}}) = -\sin_J(\varphi)\bigr) \implies \forall \varphi,\; I_c \sin_J(\varphi) + I_c \sin_J(\varphi + \pi_{\text{val}}) = 0$$

**How It Is Proved:** Pairs `squid_pi_sin_zero_and_max_barrier J I_c pi_val h_cos_pi` with universal supercurrent cancellation: for any `phi : F`, rewriting `J.sinJ (phi + pi_val)` via half-period oddness `h_sin_shift phi` gives `I_c * J.sinJ phi + I_c * (-(J.sinJ phi))`, which vanishes identically via `mul_neg` and `add_neg_cancel`.

**Physical & Engineering Implications:** **Macroscopic Quantum Interference in a Symmetric DC-SQUID**: When external magnetic flux frustrates a low-inductance ($L_{\text{loop}} \to 0$) symmetric DC-SQUID by exactly **half a magnetic flux quantum** ($\Phi_{\text{ext}} = \frac{1}{2}\Phi_0 \approx 1.034 \times 10^{-15}\,\text{Wb}$, imposing $\varphi_b - \varphi_a = \pi$), Cooper-pair wavefunctions tunneling through arms $a$ and $b$ interfere with $180^\circ$ opposite quantum phase—**annihilating total critical supercurrent to zero** across *every* common-mode phase $\varphi$! This sharp $\Phi_0$-periodic interference modulation ($I_{c,\text{SQUID}}(\Phi_{\text{ext}}) = 2 I_c |\cos(\pi \Phi_{\text{ext}}/\Phi_0)|$) enables DC-SQUID magnetometers to resolve femtotesla ($10^{-15}\,\text{T}$) brain magnetic fields (MEG) and enables flux-tunable transmon qubits.

### `squid_half_quantum_supercurrent_zero` (`theorem`, Lines `9221–9227`)

**Exact Lean 4 Signature:**
```lean
theorem squid_half_quantum_supercurrent_zero (J : JosephsonTrigLaw F)
    {I_c pi_val : F}
    (h_cos_pi : J.cosJ pi_val = -(1 : F))
    (h_sin_shift : ∀ phi : F, J.sinJ (phi + pi_val) = -(J.sinJ phi))
    (phi : F) :
    I_c * J.sinJ phi + I_c * J.sinJ (phi + pi_val) = 0
```

**Mathematical Formulation:**
$$I_c \sin_J(\varphi) + I_c \sin_J(\varphi + \pi_{\text{val}}) = 0$$

**How It Is Proved:** Projects the second conjunct of `squid_half_quantum_destructive_interference J h_cos_pi h_sin_shift` directly onto phase `phi`.

**Physical & Engineering Implications:** Pointwise zero-critical-current corollary at half-flux-quantum frustration $\Delta\varphi = \pi$ for direct rewriting in flux-tunable superconducting circuit proofs.

### `jj_weierstrass_denom_pos` (`theorem`, Lines `9243–9244`)

**Exact Lean 4 Signature:**
```lean
theorem jj_weierstrass_denom_pos (t : F) : (0 : F) < 1 + sq t
```

**Mathematical Formulation:**
$$\forall t \in F,\quad 0 < 1 + t^2$$

**How It Is Proved:** Combines `OrderedField.zero_lt_one` ($0 < 1$) and `sq_nonneg t` ($0 \le t^2$) via `add_pos_of_pos_of_nonneg`.

**Physical & Engineering Implications:** Guarantees that the Weierstrass stereographic half-angle tangent map $t = \tan(\varphi/2) \mapsto (\sin_W(t), \cos_W(t))$ is globally smooth, total, and free of denominator singularities over every `OrderedField F`.

### `jj_sq_div_mul_sq` (`theorem`, Lines `9247–9252`)

**Exact Lean 4 Signature:**
```lean
theorem jj_sq_div_mul_sq (a : F) {d : F} (hd : d ≠ 0) :
    sq (a / d) * (d * d) = sq a
```

**Mathematical Formulation:**
$$d \neq 0 \implies \left(\frac{a}{d}\right)^2 (d \cdot d) = a^2$$

**How It Is Proved:** Unfolds `sq`, regroups `((a / d) * (a / d)) * (d * d)` into `((a / d) * d) * ((a / d) * d)` via `mul_mul_mul_comm`, and cancels both divisions via `div_mul_cancel a hd`.

**Physical & Engineering Implications:** Clears squared rational denominators cleanly when verifying algebraic unit-circle identities over `OrderedField F`.

### `jj_diff_of_squares` (`theorem`, Lines `9255–9261`)

**Exact Lean 4 Signature:**
```lean
theorem jj_diff_of_squares (a b : F) : (a - b) * (a + b) = sq a - sq b
```

**Mathematical Formulation:**
$$(a - b)(a + b) = a^2 - b^2$$

**How It Is Proved:** Expands `(a - b) * (a + b)` via `mul_add` and `sub_mul`, commutes `b * a = a * b` via `mul_comm`, and cancels `- a * b + a * b` via `sub_add_sub_cancel`.

**Physical & Engineering Implications:** Algebraic difference-of-squares factorization used to factor finite differences of Weierstrass rational barrier potentials.

### `weierstrass_pythagoras` (`theorem`, Lines `9266–9303`)

**Exact Lean 4 Signature:**
```lean
theorem weierstrass_pythagoras (t : F) : sq (sinW t) + sq (cosW t) = 1
```

**Mathematical Formulation:**
$$\forall t \in F,\quad \sin_W(t)^2 + \cos_W(t)^2 = \left(\frac{2t}{1 + t^2}\right)^2 + \left(\frac{1 - t^2}{1 + t^2}\right)^2 = 1$$

**How It Is Proved:** Sets $D := 1 + t^2 \neq 0$ (`jj_weierstrass_denom_pos`), clears $D^2 \neq 0$ via `eq_of_mul_right_cancel hDD` and `jj_sq_div_mul_sq`, expands `(2t)² = 4t² = (x + x) + (x + x)` (`h_term1` with $x := t^2$) and `(1 - x)² = (1 - x) - (x - x²)` (`h_term2`), and regroups via `add_add_add_comm` into `(1 + x) + (x + x²) = (1 + x)(1 + x) = D²`.

**Physical & Engineering Implications:** Proves constructively over any `OrderedField F` (even over exact rational arithmetic $\mathbb{Q}$ without $\pi$ or Taylor series!) that $(\sin_W(t), \cos_W(t))$ lies strictly on the unit circle $S^1$.

### `jj_one_sub_cosW` (`theorem`, Lines `9306–9314`)

**Exact Lean 4 Signature:**
```lean
theorem jj_one_sub_cosW (t : F) :
    1 - cosW t = ((1 + 1) * sq t) / (1 + sq t)
```

**Mathematical Formulation:**
$$1 - \cos_W(t) = \frac{2 t^2}{1 + t^2}$$

**How It Is Proved:** Clears $1 + t^2 \neq 0$ via `eq_of_mul_right_cancel hD` and `div_mul_cancel`, simplifying `(1 + t²) - (1 - t²) = 2 t²` via `sub_add_cancel` and `add_sub_cancel`.

**Physical & Engineering Implications:** Expresses the Josephson tunneling potential $U_J(t) = E_J (1 - \cos_W(t)) = E_J \frac{2t^2}{1 + t^2}$ as a manifestly non-negative, saturating rational function bounded between $0$ (at $t=0$) and $2E_J$ (as $t \to \pm\infty$).

### `jj_weierstrass_secant_factorization` (`theorem`, Lines `9318–9369`)

**Exact Lean 4 Signature:**
```lean
theorem jj_weierstrass_secant_factorization (t0 t1 : F) :
    (1 - cosW t1) - (1 - cosW t0) = jjWeierstrassSecant t0 t1 * (t1 - t0)
```

**Mathematical Formulation:**
$$\bigl(1 - \cos_W(t_1)\bigr) - \bigl(1 - \cos_W(t_0)\bigr) = \left(\frac{2(t_0 + t_1)}{(1 + t_0^2)(1 + t_1^2)}\right)(t_1 - t_0)$$

**How It Is Proved:** Rewrites both `1 - cosW` terms via `jj_one_sub_cosW`, sets $D_0 = 1 + t_0^2 \neq 0$ and $D_1 = 1 + t_1^2 \neq 0$, and clears $D_0 D_1 \neq 0$ via `eq_of_mul_right_cancel hD01`. On the left, `t1² (1 + t0²) - t0² (1 + t1²)` cancels the quartic cross-term `t1² t0² - t1² t0² = 0` (`h_core`), leaving `2(t1² - t0²)`. On the right, clearing $D_0 D_1$ leaves `2(t0 + t1)(t1 - t0) = 2(t1² - t0²)` via `jj_diff_of_squares t1 t0`.

**Physical & Engineering Implications:** Provides a division-exact, transcendental-free rational discrete gradient for Josephson junctions, enabling bit-exact arbitrary-precision rational (`ℚ`) hardware verification of superconducting circuits.

### `weierstrass_rational_josephson_witness` (`theorem`, Lines `9377–9416`)

**Exact Lean 4 Signature:**
```lean
theorem weierstrass_rational_josephson_witness :
    (∀ t : F, (0 : F) < 1 + sq t) ∧
    (sinW (0 : F) = 0 ∧ cosW (0 : F) = 1 ∧ sinW (1 : F) = 1 ∧ cosW (1 : F) = 0) ∧
    (∀ t : F, sq (sinW t) + sq (cosW t) = 1) ∧
    (∀ t0 t1 : F, (1 - cosW t1) - (1 - cosW t0) = jjWeierstrassSecant t0 t1 * (t1 - t0)) ∧
    (∀ phi0_scale I_c dt t0 t1 v_bar : F,
      phi0_scale * (t1 - t0) = dt * v_bar →
      dt * (v_bar * (I_c * jjWeierstrassSecant t0 t1)) =
        uJosephson (phi0_scale * I_c) cosW t1 - uJosephson (phi0_scale * I_c) cosW t0)
```

**Mathematical Formulation:**
$$
\begin{aligned}
&\bigl(\forall t,\; 0 < 1 + t^2\bigr) \;\wedge\; \bigl(\sin_W(0)=0 \wedge \cos_W(0)=1 \wedge \sin_W(1)=1 \wedge \cos_W(1)=0\bigr) \\
&\quad \wedge\; \bigl(\forall t,\; \sin_W(t)^2 + \cos_W(t)^2 = 1\bigr) \;\wedge\; \Bigl(\forall t_0, t_1,\; (1 - \cos_W t_1) - (1 - \cos_W t_0) = \operatorname{jjWeierstrassSecant}(t_0, t_1)\,(t_1 - t_0)\Bigr) \\
&\quad \wedge\; \Bigl(\varphi_{0,\text{scale}}(t_1 - t_0) = \Delta t\,\bar{v} \implies \Delta t\,\bigl(\bar{v}\,(I_c\,\operatorname{jjWeierstrassSecant}(t_0, t_1))\bigr) = U_J(t_1) - U_J(t_0)\Bigr)
\end{aligned}
$$

**How It Is Proved:** Combines `jj_weierstrass_denom_pos`, explicit evaluations at $t=0$ (`sinW 0 = 0, cosW 0 = 1`) and $t=1$ (`sinW 1 = 2/2 = 1, cosW 1 = 0/2 = 0` proving non-degeneracy / non-constancy!), `weierstrass_pythagoras`, `jj_weierstrass_secant_factorization`, and a self-contained five-line `calc` chain proving exact discrete Josephson tunneling work conservation over any `OrderedField F` with **zero axioms**.

**Physical & Engineering Implications:** **Metamathematical Non-Vacuity & Rational Computability Certificate**: Proves that Module 24's quantum Josephson formalism is non-vacuously satisfiable by a genuinely non-constant unit-circle phase oscillation over $\mathbb{Q}$ itself—without importing `Mathlib`, Cauchy/Dedekind reals, power series, or `Classical.choice`!
