# Module 19: 3-Terminal Surface-Potential Drift-Sheet MOSFET & Charge-Controlled Chua-Strukov Memristor

## Visual Proof & Implication Series (Module 19)

### 1. Labeled Educational Infographic — Nonlinear Convex Co-Energy, Bregman Gaps, Barkhausen Hysteresis & Telegrapher Wavecones (Modules 8–20)
![Module 19 Educational Infographic](../../graphics/infographic_10_bregman_hysteresis_wavecones_m08_m20.jpg)

### 2. Three-Panel Quantitative Step-by-Step Proof & Implication Storyboard
![Module 19 3-Panel Visual Proof Storyboard](../../graphics/proof_series_m19.png)

### 3. Physical Domain & Hardware Architecture Plate
![Module 19 Physical Architecture Plate](../../graphics/fig_03_semiconductor_ferroelectric_electrochem.jpg)

> **Lean 4.15.0 Module Source**: [`lean/modules/Module_19_3_Terminal_Surface_Potential_Drift_Sheet_MOSFET_.lean`](../../lean/modules/Module_19_3_Terminal_Surface_Potential_Drift_Sheet_MOSFET_.lean) (504 lines, **11 machine-verified theorems**, `0 sorryAx`, `0 Classical.choice`)


**Source File**: [`lean/axiomatic_circuits.lean`](../../lean/axiomatic_circuits.lean) (Lines 5129–5632)  
**Lean Section**: `SemiconductorMOSFETAndMemristorModule`  
**Declarations**: 8 Definitions, 1 Structure, 11 Theorems (100% documented below)

![Planar Silicon EKV MOSFET Inversion Channel Drift-Diffusion Transition](../../graphics/m19_ekv_mosfet_channel_hero.jpg)

## Intuitive Visual Walkthrough

Modern integrated circuits combine **3-terminal active field-effect transistors (MOSFETs)** for CMOS logic and analog amplification with emerging **2-terminal non-volatile ion-drift memristors (ReRAM)** for in-memory neuromorphic computing. A common misconception is that because a MOSFET provides signal power gain in an amplifier—or because a memristor exhibits a hysteresis loop—these devices might locally violate thermodynamic passivity. Module 19 proves from first principles that both devices are **unconditionally passive** with zero postulated energy axioms:

1. **3-Terminal MOSFET Nodal Sum Invariance & Strict Channel Passivity**: In an all-region surface-potential / EKV drift-diffusion MOSFET, the drain-to-source sheet current is the integral of mobile inversion charge from source to drain: $I_{DS} = F_{\mathrm{ch}}(v_G - v_S) - F_{\mathrm{ch}}(v_G - v_D)$, where $F_{\mathrm{ch}}$ is strictly increasing (`IsStrictMonoChannelIntegral`, constructively witnessed by `ekvChannelIntegral`). With an insulated gate ($I_G = 0$), drain current $I_D = I_{DS}$, and source current $I_S = -I_{DS}$, 3-terminal KCL holds identically ($I_G + I_D + I_S = 0$) and total 3-terminal power collapses to $v_G I_G + v_D I_D + v_S I_S = (v_D - v_S) I_{DS}$. Because $(v_G - v_S) - (v_G - v_D) = v_D - v_S$ (`mosfet_overdrive_diff`), $v_G$ cancels out of the overdrive difference! Thus $F_{\mathrm{ch}}(v_G - v_S) - F_{\mathrm{ch}}(v_G - v_D)$ always shares the exact strict sign of $v_D - v_S$, proving $(v_D - v_S) I_{DS} > 0$ for all $v_D \neq v_S$ regardless of gate bias $v_G$: a MOSFET acts as a gate-controlled resistive valve that modulates power drawn from $V_{DD}$ without ever creating DC energy itself.
2. **Chua–Strukov Memristor Pinched `(0, 0)` Hysteresis & SOS Rational Witness**: A charge-controlled memristor links flux and charge via $\Phi_M(q_1) - \Phi_M(q_0) = \bar{R}(q_0, q_1)(q_1 - q_0)$ with $0 < R_{\mathrm{on}} \le \bar{R}(q_0, q_1) \le R_{\mathrm{off}}$. Cancelling $\Delta t > 0$ across $\Delta q = \Delta t \, \bar{i}_M$ and $\Delta \Phi_M = \Delta t \, \bar{v}_M$ yields $\bar{v}_M = \bar{R}(q_0, q_1)\bar{i}_M$: whenever $\bar{i}_M = 0$, $\bar{v}_M = 0$ regardless of stored state $q_0$ (**pinched hysteresis at the origin**), and step energy $\Delta t \, \bar{v}_M \bar{i}_M \in [\Delta t \, R_{\mathrm{on}} \bar{i}_M^2, \, \Delta t \, R_{\mathrm{off}} \bar{i}_M^2]$ is purely dissipative Joule heat. Module 19 closes with an explicit Sum-of-Squares (SOS) proof certifying the smooth rational memristor witness `phiMemRational` / `rBarMemRational` with zero `0/0` branches.

```mermaid
flowchart TD
    GATE["Gate Potential vG (Insulated Oxide I_G = 0)"] --> OVD["Overdrive Identity: (vG - vS) - (vG - vD) = vD - vS"]
    EKV["Strict Mono Sheet Integral F_ch (Witness: ekvChannelIntegral)"] --> IDS["Channel Current: I_DS = F_ch(vG - vS) - F_ch(vG - vD)"]
    OVD --> MPASS["3-Terminal MOSFET Passivity: vG*IG + vD*ID + vS*IS = (vD - vS)*I_DS >= 0 (> 0 if vD != vS)"]
    IDS --> MPASS
    MEM["Memristor Secant Law: R_on <= R_bar(q0, q1) <= R_off (SOS Witness: rBarMemRational)"] --> OHM["State-Dependent Ohm Law: vM_bar = R_bar(q0, q1) * iM_bar"]
    OHM --> PINCH["Pinched (0, 0) Lissajous Crossing (iM_bar = 0 => vM_bar = 0) & Joule Bounds R_on*i^2 <= v*i <= R_off*i^2"]
```

## Structures & Definitions

### `IsStrictMonoChannelIntegral` (`def`, Lines 5138–5139)

```lean
def IsStrictMonoChannelIntegral (F_ch : F → F) : Prop :=
  ∀ u1 u2 : F, u1 < u2 → F_ch u1 < F_ch u2
```

- **Mathematical Formulation**: $$\forall u_1 < u_2,\; F_{\mathrm{ch}}(u_1) < F_{\mathrm{ch}}(u_2)$$
- **Physical Role**: Strict monotonicity predicate for the Gauss–Nernst–Planck / Pao–Sah channel sheet-charge antiderivative $F_{\mathrm{ch}}(u) = \int^u \frac{W}{L}\mu_n q_{\mathrm{inv}}(\xi)\,d\xi$, capturing strictly positive mobile inversion charge density $q_{\mathrm{inv}}(v_G - \psi) > 0$ across subthreshold, triode, and saturation regimes.

### `mosfetIDS` (`def`, Lines 5143–5144)

```lean
def mosfetIDS (F_ch : F → F) (vG vD vS : F) : F :=
  F_ch (vG - vS) - F_ch (vG - vD)
```

- **Mathematical Formulation**: $$I_{DS}(v_G, v_D, v_S) = F_{\mathrm{ch}}(v_G - v_S) - F_{\mathrm{ch}}(v_G - v_D)$$
- **Physical Role**: All-region surface-potential / EKV drain-to-source drift-diffusion channel current evaluated as the exact difference of the sheet-charge antiderivative between source overdrive $v_G - v_S$ and drain overdrive $v_G - v_D$.

### `mosfetIG` (`def`, Line 5147)

```lean
def mosfetIG : F := 0
```

- **Mathematical Formulation**: $$I_G := 0$$
- **Physical Role**: Ideal insulated-gate ($\mathrm{SiO}_2 / \mathrm{HfO}_2$) quasi-static DC gate terminal current.

### `mosfetID` (`def`, Lines 5150–5151)

```lean
def mosfetID (F_ch : F → F) (vG vD vS : F) : F :=
  mosfetIDS F_ch vG vD vS
```

- **Mathematical Formulation**: $$I_D(v_G, v_D, v_S) := I_{DS}(v_G, v_D, v_S)$$
- **Physical Role**: Drain terminal current entering the 3-terminal MOSFET.

### `mosfetIS` (`def`, Lines 5154–5155)

```lean
def mosfetIS (F_ch : F → F) (vG vD vS : F) : F :=
  -(mosfetIDS F_ch vG vD vS)
```

- **Mathematical Formulation**: $$I_S(v_G, v_D, v_S) := -I_{DS}(v_G, v_D, v_S)$$
- **Physical Role**: Source terminal current entering the 3-terminal MOSFET.

### `ekvChannelIntegral` (`def`, Lines 5253–5254)

```lean
def ekvChannelIntegral (g_drift I_sub V_th vt_inv : F) (exp : F → F) (u : F) : F :=
  g_drift * u + I_sub * exp ((u - V_th) * vt_inv)
```

- **Mathematical Formulation**: $$F_{\mathrm{ch,EKV}}(u) = g_{\mathrm{drift}} \, u + I_{\mathrm{sub}} \exp\!\left((u - V_{\mathrm{th}}) v_T^{-1}\right)$$
- **Physical Role**: Constructive Enz–Krummenacher–Vittoz (EKV) / Boltzmann channel sheet antiderivative combining above-threshold drift conductance $g_{\mathrm{drift}} \ge 0$ with subthreshold Boltzmann diffusion current $I_{\mathrm{sub}} > 0$.

### `MemristorSecantLaw` (`structure`, Lines 5287–5290)

```lean
structure MemristorSecantLaw (Phi_M : F → F) (R_bar : F → F → F) (R_on R_off : F) : Prop where
  r_on_pos  : (0 : F) < R_on
  r_bounds  : ∀ q0 q1 : F, R_on ≤ R_bar q0 q1 ∧ R_bar q0 q1 ≤ R_off
  secant_eq : ∀ q0 q1 : F, R_bar q0 q1 * (q1 - q0) = Phi_M q1 - Phi_M q0
```

- **Mathematical Formulation**: $$0 < R_{\mathrm{on}} \;\land\; \left(\forall q_0, q_1,\; R_{\mathrm{on}} \le \bar{R}(q_0, q_1) \le R_{\mathrm{off}}\right) \;\land\; \left(\forall q_0, q_1,\; \bar{R}(q_0, q_1)(q_1 - q_0) = \Phi_M(q_1) - \Phi_M(q_0)\right)$$
- **Physical Role**: Division-free charge-controlled Chua–Strukov ion-drift memristor secant structure bounding step memristance between doped low-resistance state $R_{\mathrm{on}} > 0$ and undoped high-resistance state $R_{\mathrm{off}}$.

### `phiMemRational` (`def`, Lines 5382–5383)

```lean
def phiMemRational (R_on R_off : F) (q : F) : F :=
  ((R_on + R_off) / 2) * q + ((R_off - R_on) / 2) * (q / (1 + sq q))
```

- **Mathematical Formulation**: $$\Phi_{M,\mathrm{rat}}(q) = \frac{R_{\mathrm{on}} + R_{\mathrm{off}}}{2} q + \frac{R_{\mathrm{off}} - R_{\mathrm{on}}}{2} \frac{q}{1 + q^2}$$
- **Physical Role**: Transcendental-free smooth saturating-window Chua–Strukov memristor flux linkage over any `OrderedField F`, achieving differential memristance $R_{\mathrm{off}}$ at $q = 0$ and saturating smoothly toward $R_{\mathrm{on}}$ as $|q| \to \infty$ (with local minimum reaching $R_{\mathrm{on}}$ bounds via exact rational secant).

### `rBarMemRational` (`def`, Lines 5387–5389)

```lean
def rBarMemRational (R_on R_off : F) (q0 q1 : F) : F :=
  ((R_on + R_off) / 2) +
    ((R_off - R_on) / 2) * ((1 - q0 * q1) / ((1 + sq q1) * (1 + sq q0)))
```

- **Mathematical Formulation**: $$\bar{R}_{\mathrm{rat}}(q_0, q_1) = \frac{R_{\mathrm{on}} + R_{\mathrm{off}}}{2} + \frac{R_{\mathrm{off}} - R_{\mathrm{on}}}{2} \frac{1 - q_0 q_1}{(1 + q_1^2)(1 + q_0^2)}$$
- **Physical Role**: Singularity-free algebraic secant memristance for `phiMemRational`, requiring zero `if q1 = q0` division-by-zero branches.



## Complete Theorem Reference (100% Coverage — 11/11 Theorems)

### `mosfet_overdrive_diff` (Lines 5158–5163)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 5158):
```lean
theorem mosfet_overdrive_diff (vG vD vS : F) :
    (vG - vS) - (vG - vD) = vD - vS :=
  calc (vG - vS) - (vG - vD)
    _ = (vG - vS) + (vD - vG)
```

**Mathematical Formulation**:
$$(v_G - v_S) - (v_G - v_D) = v_D - v_S$$

**How It Is Proved**:
Proved via a 3-step `calc` chain rewriting subtraction as `sub_eq_add_neg` + `neg_sub` to obtain $(v_G - v_S) + (v_D - v_G)$, commuting the sum via `add_comm`, and cancelling the gate potential $v_G$ identically via `sub_add_sub_cancel vD vG vS`.

**Physical & Engineering Implications**:
Demonstrates gauge invariance of the channel electrochemical potential drop: shifting all three terminal potentials $(v_G, v_D, v_S)$ or varying $v_G$ cancels $v_G$ out of the difference between source overdrive $u_S = v_G - v_S$ and drain overdrive $u_D = v_G - v_D$, aligning the sign of $u_S - u_D$ permanently with $v_D - v_S$.

### `mosfet_terminal_kcl_and_symmetry` (Lines 5170–5180)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 5170):
```lean
theorem mosfet_terminal_kcl_and_symmetry (F_ch : F → F) (vG vD vS : F) :
    (mosfetIG + mosfetID F_ch vG vD vS + mosfetIS F_ch vG vD vS = 0) ∧
    (mosfetIDS F_ch vG vS vD = -(mosfetIDS F_ch vG vD vS)) ∧
    (mosfetIDS F_ch vG vS vS = 0)
```

**Mathematical Formulation**:
$$\left(I_G + I_D + I_S = 0\right) \;\land\; \left(I_{DS}(v_G, v_S, v_D) = -I_{DS}(v_G, v_D, v_S)\right) \;\land\; \left(I_{DS}(v_G, v_S, v_S) = 0\right)$$

**How It Is Proved**:
Splits into three conjunctions via `refine ⟨?_, ?_, ?_⟩`: (1) unfolds `mosfetIG`, `mosfetID`, `mosfetIS` and applies `zero_add` + `add_neg_cancel` to prove nodal sum invariance $0 + I_{DS} + (-I_{DS}) = 0$; (2) unfolds `mosfetIDS` and applies `(neg_sub _ _).symm` to prove source-drain antisymmetry; (3) unfolds `mosfetIDS` at $v_D = v_S$ and applies `sub_self` to prove zero current at zero drain-source bias.

**Physical & Engineering Implications**:
Eliminates the infamous asymmetric-model Gummel symmetry failure and non-zero $I_{DS}(V_{DS}=0)$ leakage artifacts found in legacy piecewise threshold-voltage SPICE MOSFET models (Level 1–3), ensuring distortion-free RF/analog CMOS pass-gate and Gilbert-cell mixer simulation.

### `mosfet_three_terminal_power_identity` (Lines 5185–5189)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 5185):
```lean
theorem mosfet_three_terminal_power_identity (F_ch : F → F) (vG vD vS : F) :
    (vG * mosfetIG + vD * mosfetID F_ch vG vD vS) + vS * mosfetIS F_ch vG vD vS =
      (vD - vS) * mosfetIDS F_ch vG vD vS
```

**Mathematical Formulation**:
$$(v_G I_G + v_D I_D) + v_S I_S = (v_D - v_S) I_{DS}$$

**How It Is Proved**:
Unfolds `mosfetIG`, `mosfetID`, and `mosfetIS`, annihilates the gate power term $v_G \cdot 0 = 0$ via `mul_zero` and `zero_add`, converts $v_S (-I_{DS})$ via `mul_neg` and `← sub_eq_add_neg`, and factors out $I_{DS}$ via `← sub_mul`.

**Physical & Engineering Implications**:
Proves 3-terminal nodal reference-potential invariance: total electrical power entering all three terminals of a MOSFET depends purely on $(v_D - v_S) I_{DS}$, confirming that the static gate electric field modulates channel conductance as a lossless valve without injecting DC energy.

### `mosfet_three_terminal_strict_passivity` (Lines 5197–5230)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 5197):
```lean
theorem mosfet_three_terminal_strict_passivity {F_ch : F → F}
    (h_mono : IsStrictMonoChannelIntegral F_ch) (vG vD vS : F) :
    ((vG * mosfetIG + vD * mosfetID F_ch vG vD vS) + vS * mosfetIS F_ch vG vD vS =
      (vD - vS) * mosfetIDS F_ch vG vD vS) ∧
    (vD ≠ vS →
      (0 : F) < (vG * mosfetIG + vD * mosfetID F_ch vG vD vS) + vS * mosfetIS F_ch vG vD vS)
```

**Mathematical Formulation**:
$$\operatorname{IsStrictMonoChannelIntegral}(F_{\mathrm{ch}}) \implies \left((v_G I_G + v_D I_D) + v_S I_S = (v_D - v_S) I_{DS}\right) \;\land\; \left(v_D \neq v_S \implies 0 < (v_G I_G + v_D I_D) + v_S I_S\right)$$

**How It Is Proved**:
Pairs `mosfet_three_terminal_power_identity` with a trichotomy analysis (`OrderedField.lt_trichotomy (vG - vD) (vG - vS)`) on the drain and source gate-overdrives: (1) when $v_G - v_D < v_G - v_S$, `mosfet_overdrive_diff` implies $0 < v_D - v_S$ (`h_vds_pos`) while `h_mono` implies $0 < F_{\mathrm{ch}}(v_G - v_S) - F_{\mathrm{ch}}(v_G - v_D) = I_{DS}$ (`h_ids_pos`), so `OrderedField.mul_pos` gives $(v_D - v_S) I_{DS} > 0$; (2) $v_G - v_D = v_G - v_S$ implies $v_D - v_S = 0$, contradicting `vD ≠ vS`; (3) when $v_G - v_S < v_G - v_D$, both $v_S - v_D > 0$ and $-I_{DS} > 0$, so `neg_mul_neg` gives $(v_D - v_S) I_{DS} > 0$.

**Physical & Engineering Implications**:
Resolves the apparent paradox of transistor power amplification: although a small gate signal $v_G$ controls a large drain current $I_D$ (high transconductance $g_m$ and power gain when connected to a $V_{DD}$ supply rail), the 3-terminal MOSFET itself is **strictly passive** ($P_{\mathrm{3T}} > 0$ whenever $v_D \neq v_S$) across all bias quadrants and can never spontaneously generate DC energy without an external power supply!

### `mosfet_three_terminal_nonneg_power` (Lines 5236–5249)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 5236):
```lean
theorem mosfet_three_terminal_nonneg_power {F_ch : F → F}
    (h_mono : IsStrictMonoChannelIntegral F_ch) (vG vD vS : F) :
    (0 : F) ≤ (vG * mosfetIG + vD * mosfetID F_ch vG vD vS) + vS * mosfetIS F_ch vG vD vS
```

**Mathematical Formulation**:
$$\operatorname{IsStrictMonoChannelIntegral}(F_{\mathrm{ch}}) \implies \forall v_G, v_D, v_S,\; 0 \le (v_G I_G + v_D I_D) + v_S I_S$$

**How It Is Proved**:
Performs trichotomy `OrderedField.lt_trichotomy vD vS`: in the two off-equilibrium branches $v_D < v_S$ and $v_S < v_D$, weakens `mosfet_three_terminal_strict_passivity` via `le_of_lt`; at equilibrium $v_D = v_S$, rewrites via `mosfet_three_terminal_power_identity`, `sub_self`, and `zero_mul` to obtain $0 \le 0$.

**Physical & Engineering Implications**:
Provides the global non-negativity certificate consumed by Module 20's Grand Unified Electrodynamic Network theorem, ensuring that adding arbitrarily many millions of CMOS transistors to a circuit graph preserves unconditional Lyapunov energy decay when supply rails are powered down.

### `ekv_boltzmann_channel_strict_mono` (Lines 5258–5281)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 5258):
```lean
theorem ekv_boltzmann_channel_strict_mono {g_drift I_sub V_th vt_inv : F} {exp : F → F}
    (hg : (0 : F) ≤ g_drift) (hI : (0 : F) < I_sub) (hvt : (0 : F) < vt_inv)
    (hexp : BoltzmannExpLaw exp) :
    IsStrictMonoChannelIntegral (ekvChannelIntegral g_drift I_sub V_th vt_inv exp)
```

**Mathematical Formulation**:
$$g_{\mathrm{drift}} \ge 0,\; I_{\mathrm{sub}} > 0,\; v_T^{-1} > 0,\; \operatorname{BoltzmannExpLaw}(\exp) \implies \operatorname{IsStrictMonoChannelIntegral}\!\left(u \mapsto g_{\mathrm{drift}} u + I_{\mathrm{sub}} \exp((u - V_{\mathrm{th}})v_T^{-1})\right)$$

**How It Is Proved**:
Introduces $u_1 < u_2$, applies `lt_of_sub_pos`, unfolds `ekvChannelIntegral`, and splits $F_{\mathrm{ch}}(u_2) - F_{\mathrm{ch}}(u_1)$ into $g_{\mathrm{drift}}(u_2 - u_1) + I_{\mathrm{sub}}(\exp(\dots) - \exp(\dots))$. Proves $0 \le g_{\mathrm{drift}}(u_2 - u_1)$ (`h_lin_nn`) via `mul_nonneg`, shifts and scales $u_1 < u_2$ by $-V_{\mathrm{th}}$ and $v_T^{-1} > 0$ (`h_arg_lt`), applies `hexp.strict_mono` and `OrderedField.mul_pos hI` to prove strict positivity of the exponential subthreshold difference (`h_exp_pos`), and combines via `add_pos_of_nonneg_of_pos`.

**Physical & Engineering Implications**:
Constructively witnesses non-vacuity of the surface-potential MOSFET theory from deep weak-inversion subthreshold operation (ultra-low-power IoT/biomedical sub-$V_{\mathrm{th}}$ CMOS) continuously through strong-inversion drift transport.

### `memristor_r_bar_pos` (Lines 5294–5301)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 5294):
```lean
theorem memristor_r_bar_pos {Phi_M : F → F} {R_bar : F → F → F} {R_on R_off : F}
    (h_mem : MemristorSecantLaw Phi_M R_bar R_on R_off) (q0 q1 : F) :
    (0 : F) < R_bar q0 q1
```

**Mathematical Formulation**:
$$\operatorname{MemristorSecantLaw}(\Phi_M, \bar{R}, R_{\mathrm{on}}, R_{\mathrm{off}}) \implies \forall q_0, q_1,\; 0 < \bar{R}(q_0, q_1)$$

**How It Is Proved**:
Unpacks $R_{\mathrm{on}} \le \bar{R}(q_0, q_1)$ (`(h_mem.r_bounds q0 q1).1`) via `le_iff_lt_or_eq`, chaining $0 < R_{\mathrm{on}}$ (`h_mem.r_on_pos`) with $R_{\mathrm{on}} < \bar{R}$ via `OrderedField.lt_trans` or rewriting directly on equality.

**Physical & Engineering Implications**:
Guarantees strictly positive effective resistance across every oxygen-vacancy / filament state transition in $\mathrm{TiO}_2 / \mathrm{HfO}_x$ ReRAM crossbars, preventing short-circuit conductance blowup.

### `memristor_flux_strict_mono` (Lines 5304–5309)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 5304):
```lean
theorem memristor_flux_strict_mono {Phi_M : F → F} {R_bar : F → F → F} {R_on R_off : F}
    (h_mem : MemristorSecantLaw Phi_M R_bar R_on R_off) {q0 q1 : F} (h_lt : q0 < q1) :
    Phi_M q0 < Phi_M q1
```

**Mathematical Formulation**:
$$\operatorname{MemristorSecantLaw}(\Phi_M, \bar{R}, R_{\mathrm{on}}, R_{\mathrm{off}}) \;\land\; q_0 < q_1 \implies \Phi_M(q_0) < \Phi_M(q_1)$$

**How It Is Proved**:
Applies `lt_of_sub_pos`, rewrites $\Phi_M(q_1) - \Phi_M(q_0) = \bar{R}(q_0, q_1)(q_1 - q_0)$ via `← h_mem.secant_eq q0 q1`, and multiplies `memristor_r_bar_pos` ($\bar{R} > 0$) by `sub_pos_of_lt h_lt` ($q_1 - q_0 > 0$) via `OrderedField.mul_pos`.

**Physical & Engineering Implications**:
Proves Leon Chua's 1971 passivity criterion for charge-controlled memristors: a passive memristor's constitutive flux-charge curve $\Phi_M(q)$ must be strictly monotonically increasing, Establishing a 1-to-1 bijection between integrated charge history $q$ and integrated flux history $\Phi_M$.

### `memristor_pinched_hysteresis_and_dissipation` (Lines 5320–5364)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 5320):
```lean
theorem memristor_pinched_hysteresis_and_dissipation
    {Phi_M : F → F} {R_bar : F → F → F} {R_on R_off dt q0 q1 iM_bar vM_bar : F}
    (h_mem : MemristorSecantLaw Phi_M R_bar R_on R_off)
    (h_dt : (0 : F) < dt)
    (h_charge : q1 - q0 = dt * iM_bar)
    (h_flux : Phi_M q1 - Phi_M q0 = dt * vM_bar) :
    (vM_bar = R_bar q0 q1 * iM_bar) ∧
    (iM_bar = 0 → vM_bar = 0) ∧
    ((dt * (R_on * sq iM_bar) ≤ dt * (vM_bar * iM_bar) ∧
      dt * (vM_bar * iM_bar) ≤ dt * (R_off * sq iM_bar)) ∧
     (iM_bar ≠ 0 → (0 : F) < dt * (vM_bar * iM_bar)))
```

**Mathematical Formulation**:
$$\begin{aligned} &\Delta t > 0,\; q_1 - q_0 = \Delta t \, \bar{i}_M,\; \Phi_M(q_1) - \Phi_M(q_0) = \Delta t \, \bar{v}_M \implies \\ &(a)\; \bar{v}_M = \bar{R}(q_0, q_1) \bar{i}_M \quad \land \quad (b)\; (\bar{i}_M = 0 \implies \bar{v}_M = 0) \quad \land \\ &(c)\; \Delta t \, R_{\mathrm{on}} \bar{i}_M^2 \le \Delta t \, \bar{v}_M \bar{i}_M \le \Delta t \, R_{\mathrm{off}} \bar{i}_M^2 \;\land\; (\bar{i}_M \neq 0 \implies 0 < \Delta t \, \bar{v}_M \bar{i}_M) \end{aligned}$$

**How It Is Proved**:
First cancels $\Delta t \neq 0$ on the right (`eq_of_mul_right_cancel h_dt_ne`) across $\bar{v}_M \Delta t = \Phi_M(q_1) - \Phi_M(q_0) = \bar{R}(q_0, q_1)(q_1 - q_0) = (\bar{R}(q_0, q_1) \bar{i}_M)\Delta t$ to derive the exact state-dependent Ohm law $\bar{v}_M = \bar{R}(q_0, q_1)\bar{i}_M$ (`h_ohm`). Substituting $\bar{i}_M = 0$ immediately proves the pinched hysteresis zero-crossing $\bar{v}_M = 0$ (`h_pinch`). Rewriting $\bar{v}_M \bar{i}_M = \bar{R}(q_0, q_1) \bar{i}_M^2$ (`h_power_eq`) and applying `hyst_sub_nonneg_iff` to $R_{\mathrm{on}} \le \bar{R} \le R_{\mathrm{off}}$ yields the two-sided Joule dissipation sandwich (`h_low`, `h_high`), while `memristor_r_bar_pos` and `sq_pos_of_ne_zero` prove strict dissipation positivity for $\bar{i}_M \neq 0$ (`h_strict`).

**Physical & Engineering Implications**:
Proves the defining fingerprint of all passive memristive hardware (Chua & Kang 1976): under any periodic bipolar AC drive, the $v\text{–}i$ Lissajous locus MUST pass through the origin $(0, 0)$ (**pinched hysteresis loop**) regardless of stored non-volatile resistance state $q_0$—confirming that a memristor stores information without storing recoverable electrostatic/magnetic energy, and bounding worst-case neuromorphic crossbar thermal dissipation strictly between $R_{\mathrm{on}} i^2$ and $R_{\mathrm{off}} i^2$.

### `memristor_step_joule_nonneg` (Lines 5367–5377)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 5367):
```lean
theorem memristor_step_joule_nonneg
    {Phi_M : F → F} {R_bar : F → F → F} {R_on R_off dt q0 q1 iM_bar vM_bar : F}
    (h_mem : MemristorSecantLaw Phi_M R_bar R_on R_off)
    (h_dt : (0 : F) < dt)
    (h_charge : q1 - q0 = dt * iM_bar)
    (h_flux : Phi_M q1 - Phi_M q0 = dt * vM_bar) :
    (0 : F) ≤ dt * (vM_bar * iM_bar)
```

**Mathematical Formulation**:
$$\operatorname{MemristorSecantLaw}(\Phi_M, \bar{R}, R_{\mathrm{on}}, R_{\mathrm{off}}),\; \Delta t > 0,\; q_1 - q_0 = \Delta t \, \bar{i}_M,\; \Delta \Phi_M = \Delta t \, \bar{v}_M \implies 0 \le \Delta t \, (\bar{v}_M \bar{i}_M)$$

**How It Is Proved**:
Chains $0 \le \Delta t (R_{\mathrm{on}} \bar{i}_M^2)$ (`h_ron_nn`, proved via `mul_nonneg` and `sq_nonneg`) with the lower bound $\Delta t (R_{\mathrm{on}} \bar{i}_M^2) \le \Delta t (\bar{v}_M \bar{i}_M)$ from `memristor_pinched_hysteresis_and_dissipation` via `hyst_le_trans`.

**Physical & Engineering Implications**:
Supplies the unconditional step dissipation non-negativity bound needed to embed memristive synaptic arrays into arbitrarily large passive/active MNA circuit graphs.

### `rational_memristor_satisfies_secant_law` (Lines 5393–5629)

**Exact Lean 4 Signature** (`axiomatic_circuits.lean`, Line 5393):
```lean
theorem rational_memristor_satisfies_secant_law {R_on R_off : F}
    (h_on : (0 : F) < R_on) (h_on_off : R_on ≤ R_off) :
    MemristorSecantLaw
      (phiMemRational R_on R_off) (rBarMemRational R_on R_off) R_on R_off
```

**Mathematical Formulation**:
$$0 < R_{\mathrm{on}} \;\land\; R_{\mathrm{on}} \le R_{\mathrm{off}} \implies \operatorname{MemristorSecantLaw}\!\left(\Phi_{M,\mathrm{rat}}, \bar{R}_{\mathrm{rat}}, R_{\mathrm{on}}, R_{\mathrm{off}}\right)$$

**How It Is Proved**:
Establishes strict positivity of $D_1 = 1 + q_1^2 > 0$ and $D_0 = 1 + q_0^2 > 0$ (`h_one_add_sq_pos`) and expands $D_1 D_0 = ((1 + q_1^2) + q_0^2) + (q_0 q_1)^2$ (`h_expand_D`). To prove $R_{\mathrm{on}} \le \bar{R}_{\mathrm{rat}}(q_0, q_1) \le R_{\mathrm{off}}$ without calculus or Cauchy-Schwarz axioms, constructs two exact **Sum-of-Squares (SOS) polynomial certificates**: (1) for the lower bound $\bar{R}_{\mathrm{rat}} - R_{\mathrm{on}} \ge 0$, proves $2(D_1 D_0 + (1 - q_0 q_1)) = 4 + (q_1^2 + q_0^2) + (q_1 - q_0)^2 + 2(q_0 q_1)^2 \ge 0$ (`h_num_low_2`); (2) for the upper bound $R_{\mathrm{off}} - \bar{R}_{\mathrm{rat}} \ge 0$, proves $2(D_1 D_0 - (1 - q_0 q_1)) = (q_1^2 + q_0^2) + (q_1 + q_0)^2 + 2(q_0 q_1)^2 \ge 0$ (`h_num_high_2`). Finally, clears the non-zero denominator $D_1 D_0 \neq 0$ via `eq_of_mul_right_cancel hD_ne` to verify the exact rational secant identity $\frac{1 - q_0 q_1}{(1 + q_1^2)(1 + q_0^2)}(q_1 - q_0) = \frac{q_1}{1 + q_1^2} - \frac{q_0}{1 + q_0^2}$ (`h_rat_secant`).

**Physical & Engineering Implications**:
Provides a completely division-by-zero-free, smooth, algebraic Chua–Strukov window-function memristor model over $\mathbb{Q}$ and $\mathbb{R}$: unlike Joglekar/Biolek piecewise window models that suffer from non-differentiable boundary sticking and $0/0$ secant singularities when $q_1 = q_0$, `rBarMemRational` evaluates smoothly everywhere with guaranteed $R_{\mathrm{on}} \le \bar{R} \le R_{\mathrm{off}}$ bounds.

