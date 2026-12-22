# Module 44: Emergent $\sqrt{3}$-Free Clarke-Park Three-Phase Power Invariance, Ferraris-Tesla Constant Rotating-Field Power, Neutral-Wire Elimination, & Salient-Pole Synchronous Machine (`PMSM / SynRM`) Conservation

## Visual Proof & Implication Series (Module 44)

### 1. Labeled Educational Infographic — Foster Reactance Synthesis, Manley-Rowe, Kron Schur Metric & 16-Domain OmniPhysical Unification (Modules 37–48)
![Module 44 Educational Infographic](../../graphics/infographic_12_foster_kron_omniphysical_m37_m48.jpg)

### 2. Three-Panel Quantitative Step-by-Step Proof & Implication Storyboard
![Module 44 3-Panel Visual Proof Storyboard](../../graphics/proof_series_m44.png)

### 3. Physical Domain & Hardware Architecture Plate
![Module 44 Physical Architecture Plate — Three-Phase Symmetric Copper Stator Launching Synchronous Rotating d-q Magnetic Flux Vector](../../graphics/m44_clarke_park_eisenstein_hero.jpg)

> **Lean 4.15.0 Module Source**: [`lean/modules/Module_44_Emergent_3_Free_Clarke_Park_Three_Phase_Power_In.lean`](../../lean/modules/Module_44_Emergent_3_Free_Clarke_Park_Three_Phase_Power_In.lean) (1,870 lines, **59 machine-verified theorems**, `0 sorryAx`, `0 Classical.choice`)

- **Source File**: `axiomatic_circuits.lean` (`Lines 32383–34252`)
- **Lean Section**: `PolyphaseClarkeParkAndRotatingFieldModule`
- **Algebraic Foundation**: Stock Lean 4.15.0 `OrderedField F` (100% $\sqrt{3}$-free & trig-axiom-free via Eisenstein $\mathbb{Q}(\sqrt{-3})$ $(1, 3)$-weighted metric & rational stereographic rotor parametrization)
- **Declaration Inventory**: **79 declarations** — **1 `structure`**, **19 `def`s**, **59 `theorem`s** (43 `m44_*` algebraic, Eisenstein-Park bilinear/skew, weighted axis-inductor, and motional back-EMF helpers + 16 `emergent_*` Clarke-Park, Ferraris-Tesla, $120^\circ$ cyclic symmetry, and PMSM/SynRM motor conservation theorems)

![Heaviside Distortionless Line & Ferraris-Tesla Rotating Field](../../graphics/fig_06_heaviside_waveguide_rotating_field.jpg)

## 1. Intuitive Visual Walkthrough

Nearly all electrical energy generated and consumed on Earth—from gigawatt hydro/nuclear alternators and high-voltage transmission grids to electric-vehicle traction inverters—flows through **three-phase AC polyphase systems** discovered independently by **Galileo Ferraris** and **Nikola Tesla** in 1888 and analyzed via **Edith Clarke's** ($\alpha\beta 0$) and **Robert H. Park's** ($dq0$) reference-frame transformations. Yet in standard engineering textbooks, Clarke and Park matrices bristle with irrational $\sqrt{3}$, $\sqrt{2/3}$, and transcendental $(\cos\theta, \sin\theta)$ entries that cannot even be stated over the rational numbers $\mathbb{Q}$ or an arbitrary `OrderedField F` without adjoining square roots and trigonometric axioms.

**Module 44 eliminates $\sqrt{3}$ and trigonometric axioms completely while preserving 100% exact physical generality over *every* `OrderedField F`!** Its core algebraic insight is the **Eisenstein $\mathbb{Q}(\sqrt{-3})$ $(1, 3)$-weighted metric**: instead of dividing the quadrature axis by irrational $\sqrt{3}$, we define the purely rational scaled quadrature coordinate $x_{\beta,\mathrm{sc}} := (x_b - x_c)/3 = x_\beta / \sqrt{3}$ alongside $x_0 = (x_a + x_b + x_c)/3$ and $x_\alpha = (2x_a - x_b - x_c)/3$. From this single rational coordinate choice, five major engineering pillars emerge:

1. **Exact Two-Sided Rational Clarke-Park Bijection & Power Invariance (`emergent_rational_clarke_reconstruction`, `emergent_rational_clarke_inverse_bijection`, `emergent_rational_clarke_power_invariance`, `emergent_park_dq_power_invariance`, `emergent_full_clarke_park_abc_to_dq0_power_invariance`)**: Forward and inverse Clarke maps establish an exact linear isomorphism $F^3 \simeq F^3$, and for *any* unbalanced or distorted 3-phase waveforms $(v_a, v_b, v_c)$ and $(i_a, i_b, i_c)$ and *any* rotor orientation $(c_r, s_r)$ on $c_r^2 + 3 s_r^2 = 1$:

$$v_a i_a + v_b i_b + v_c i_c \;=\; 3\,v_0 i_0 + \frac{3}{2}\bigl(v_\alpha i_\alpha + 3\,v_{\beta,\mathrm{sc}} i_{\beta,\mathrm{sc}}\bigr) \;=\; 3\,v_0 i_0 + \frac{3}{2}\bigl(v_d i_d + 3\,v_{q,\mathrm{sc}} i_{q,\mathrm{sc}}\bigr)$$

2. **Three-Wire Neutral Elimination & Copper Savings (`emergent_three_phase_neutral_elimination_and_copper_saving`)**: Return neutral current satisfies $i_N = i_a + i_b + i_c = 3 i_0$ ($i_N = 0 \iff i_0 = 0$), and 4-wire line Ohmic loss splits orthogonally into $P_{\mathrm{Cu,4w}} = P_{\mathrm{Cu,3w}} + (3 R_{\mathrm{ph}} + 9 R_N) i_0^2$, proving that common-mode current $i_0 \neq 0$ transfers zero real power against a balanced grid while strictly wasting line copper heat.
3. **Rational Stereographic Rotor Circle & $120^\circ$ ($C_3$) Cyclic Phase Permutation (`emergent_rational_park_circle_parametrization`, `emergent_park_120deg_rational_cyclic_phase_shift`)**: The Eisenstein stereographic parametrization

$$c_r(t) \;=\; \frac{1 - 3 t^2}{1 + 3 t^2}, \qquad s_r(t) \;=\; \frac{2 t}{1 + 3 t^2} \qquad\Longrightarrow\qquad c_r(t)^2 + 3\,s_r(t)^2 \;=\; 1$$

places the exact three-phase $120^\circ$ symmetry group $\{0^\circ, +120^\circ, -120^\circ\}$ at the **integer parameters $t \in \{0, +1, -1\}$** ($c_r(\pm 1) = -1/2, s_r(\pm 1) = \pm 1/2$), and Park rotation at $t = 1$ acts on any $(x_a, x_b, x_c) \in F^3$ as the **exact cyclic phase permutation** $(x_a, x_b, x_c) \mapsto (x_b, x_c, x_a)$!
4. **Ferraris-Tesla (1888) Constant Instantaneous Three-Phase Power (`emergent_single_phase_power_pulsation_contrast`, `emergent_ferraris_tesla_constant_instantaneous_power`, `emergent_ferraris_tesla_constructive_waveform_synthesis`)**: Whereas single-phase AC suffers $100\%$ double-frequency ($2\omega$) power pulsation collapsing to $0$ at every voltage zero-crossing, a balanced 3-phase supply driving *any* reactive admittance load $(G_{\mathrm{load}}, B_{\mathrm{load}})$ delivers **identically constant instantaneous power** $P_{3\phi} = \frac{3}{2} G_{\mathrm{load}} V_{\mathrm{pk}}^2$ with zero $2\omega$ ripple and constant Akagi quadrature reactive invariant $-B_{\mathrm{load}} V_{\mathrm{pk}}^2$.
5. **Salient-Pole PMSM & Rare-Earth-Free SynRM Electromechanical Conservation (`emergent_three_phase_synchronous_machine_conservation`, `emergent_synchronous_machine_passive_decay`, `emergent_pure_reluctance_motor_torque`, `emergent_synchronous_machine_trajectory_conservation`)**: Coupling the physical $(a, b, c)$ stator terminals to synchronous $(d, q, 0)$ inductances $(L_d, L_q, L_0)$, permanent-magnet flux $\psi_{\mathrm{pm}}$, nonlinear speed-coupled cross-axis back-EMFs, and rotor shaft inertia $J_{\mathrm{rot}}$ proves exact First-Law conservation $\Delta E_{\mathrm{mag}} + \Delta E_{\mathrm{kin}} + Q_{\mathrm{Cu}} + Q_{\mathrm{wind}} = W_{3\phi} + W_{\mathrm{shaft}}$, shorted-stator Lyapunov coast-down decay, magnet-free anisotropy reluctance torque $\tau_{\mathrm{SynRM}} = \frac{9}{2} k_{\mathrm{pole}}(L_d - L_q)\bar{i}_d \bar{i}_{q,\mathrm{sc}} > 0$, and $K$-step rotating-field trajectory conservation!

```mermaid
flowchart TD
  ABC["3-Phase Physical Stator / Grid Signals: (v_a, v_b, v_c) & (i_a, i_b, i_c) in F^3"] -->|"Theorems 44.1 - 44.4 Rational Clarke Bijection (No sqrt(3)!)"| AB0["Stationary Frame (0, alpha, beta_sc): P = 3*v_0*i_0 + (3/2)*(v_alpha*i_alpha + 3*v_beta,sc*i_beta,sc)"]
  AB0 -->|"Theorem 44.5 Balanced i_0 = 0"| Neutral["Neutral Elimination (i_N = 0) & Minimum 3-Wire Copper Loss"]
  AB0 -->|"Theorems 44.6 - 44.7 & 44.9 Balanced Circle v_alpha^2 + 3*v_beta,sc^2 = V_pk^2"| FT["Ferraris-Tesla Constant Instantaneous Power: P_3ph = (3/2) * G_load * V_pk^2 (Zero 2*omega Ripple!)"]
  Stereo["Theorem 44.8 & 44.12 Stereographic Circle: cr=(1-3t^2)/(1+3t^2), sr=2t/(1+3t^2), t in {0,1,-1} -> 120 deg C_3 Shift"] -->|"Theorems 44.10 - 44.11 Rational Park Rotation"| DQ0["Synchronous Rotor Frame (0, d, q_sc): Exact Real Power, L^2 Norm, & Akagi Skew Reactive Invariance"]
  DQ0 -->|"Theorems 44.13 - 44.16 Coupled Stator + Salient Rotor Shaft"| PMSM["PMSM & Magnet-Free SynRM Motor Conservation: dE_mag + dE_kin + Q_Cu + Q_wind = W_3ph + W_shaft"]
```

## 2. Structures & Definitions Reference

Module 44 defines **1 `structure`** (`ThreePhaseSyncMachineStep`) and **19 `def`s** over `[OrderedField F]`:

### `def clarkeZero` (`Lines 32824–32825`)

```lean
def clarkeZero (xa xb xc : F) : F :=
  ((xa + xb) + xc) / 3
```

**LaTeX Definition**:
$$x_0(x_a, x_b, x_c) \;=\; \frac{(x_a + x_b) + x_c}{3}$$

**Physical Interpretation**: Homopolar zero-sequence rational Clarke coordinate measuring common-mode unbalance ($x_0 = i_N / 3$ for line currents).

### `def clarkeAlpha` (`Lines 32829–32830`)

```lean
def clarkeAlpha (xa xb xc : F) : F :=
  ((2 * xa - xb) - xc) / 3
```

**LaTeX Definition**:
$$x_\alpha(x_a, x_b, x_c) \;=\; \frac{(2 x_a - x_b) - x_c}{3}$$

**Physical Interpretation**: Direct stationary-axis ($\alpha$) amplitude-invariant rational Clarke coordinate aligned with stator phase $a$.

### `def clarkeBetaScaled` (`Lines 32834–32835`)

```lean
def clarkeBetaScaled (_xa xb xc : F) : F :=
  (xb - xc) / 3
```

**LaTeX Definition**:
$$x_{\beta,\mathrm{sc}}(x_a, x_b, x_c) \;=\; \frac{x_b - x_c}{3} \;=\; \frac{x_\beta}{\sqrt{3}}$$

**Physical Interpretation**: Purely rational $\sqrt{3}$-free scaled quadrature stationary-axis coordinate representing $x_\beta / \sqrt{3}$ over *any* `OrderedField F` (including $\mathbb{Q}$), replacing irrational $\sqrt{3}$ factors with the integer Eisenstein metric weight $3$ in $x_\alpha^2 + 3 x_{\beta,\mathrm{sc}}^2$.

### `def invClarkeA` (`Lines 32838–32839`)

```lean
def invClarkeA (x0 x_alpha : F) : F :=
  x0 + x_alpha
```

**LaTeX Definition**:
$$x_a(x_0, x_\alpha) \;=\; x_0 + x_\alpha$$

**Physical Interpretation**: Inverse rational Clarke reconstruction for stator phase $a$.

### `def invClarkeB` (`Lines 32842–32843`)

```lean
def invClarkeB (x0 x_alpha x_beta_scaled : F) : F :=
  (x0 - x_alpha / 2) + (3 / 2) * x_beta_scaled
```

**LaTeX Definition**:
$$x_b(x_0, x_\alpha, x_{\beta,\mathrm{sc}}) \;=\; \left(x_0 - \frac{x_\alpha}{2}\right) + \frac{3}{2}\,x_{\beta,\mathrm{sc}}$$

**Physical Interpretation**: Inverse rational Clarke reconstruction for stator phase $b$ ($-120^\circ$ spatial offset), requiring only dyadic fractions $1/2$ and $3/2$.

### `def invClarkeC` (`Lines 32846–32847`)

```lean
def invClarkeC (x0 x_alpha x_beta_scaled : F) : F :=
  (x0 - x_alpha / 2) - (3 / 2) * x_beta_scaled
```

**LaTeX Definition**:
$$x_c(x_0, x_\alpha, x_{\beta,\mathrm{sc}}) \;=\; \left(x_0 - \frac{x_\alpha}{2}\right) - \frac{3}{2}\,x_{\beta,\mathrm{sc}}$$

**Physical Interpretation**: Inverse rational Clarke reconstruction for stator phase $c$ ($+120^\circ$ / $-240^\circ$ spatial offset).

### `def neutralCurrent` (`Lines 32850–32851`)

```lean
def neutralCurrent (ia ib ic : F) : F :=
  (ia + ib) + ic
```

**LaTeX Definition**:
$$i_N(i_a, i_b, i_c) \;=\; (i_a + i_b) + i_c$$

**Physical Interpretation**: Total return current flowing in the fourth (neutral) conductor of a 3-phase 4-wire wye power distribution line.

### `def fourWireCopperLoss` (`Lines 32855–32856`)

```lean
def fourWireCopperLoss (R_ph R_N ia ib ic : F) : F :=
  R_ph * ((sq ia + sq ib) + sq ic) + R_N * sq (neutralCurrent ia ib ic)
```

**LaTeX Definition**:
$$P_{\mathrm{Cu,4w}} \;=\; R_{\mathrm{ph}}\bigl(i_a^2 + i_b^2 + i_c^2\bigr) + R_N\,(i_a + i_b + i_c)^2$$

**Physical Interpretation**: Instantaneous Ohmic line copper dissipation across all three phase wires (resistance $R_{\mathrm{ph}}$ each) plus the neutral return wire (resistance $R_N$).

### `def balancedThreeWireCopperLoss` (`Lines 32859–32860`)

```lean
def balancedThreeWireCopperLoss (R_ph i_alpha i_beta_scaled : F) : F :=
  ((3 / 2) * R_ph) * (sq i_alpha + 3 * sq i_beta_scaled)
```

**LaTeX Definition**:
$$P_{\mathrm{Cu,3w}} \;=\; \left(\frac{3}{2}\,R_{\mathrm{ph}}\right)\bigl(i_\alpha^2 + 3\,i_{\beta,\mathrm{sc}}^2\bigr)$$

**Physical Interpretation**: Minimum Ohmic copper dissipation of a balanced 3-wire three-phase system ($i_0 = 0$) expressed in $\sqrt{3}$-free Clarke stationary coordinates.

### `def parkDenom` (`Lines 33403–33404`)

```lean
def parkDenom (t : F) : F :=
  1 + 3 * sq t
```

**LaTeX Definition**:
$$D_{\mathrm{Park}}(t) \;=\; 1 + 3\,t^2$$

**Physical Interpretation**: Strictly positive rational Eisenstein-Weierstrass stereographic denominator ($D_{\mathrm{Park}}(t) \ge 1 > 0$ for all $t \in F$) parametrizing the synchronous rotor circle $c_r^2 + 3 s_r^2 = 1$.

### `def parkCosR` (`Lines 33407–33408`)

```lean
def parkCosR (t : F) : F :=
  (1 - 3 * sq t) / parkDenom t
```

**LaTeX Definition**:
$$c_r(t) \;=\; \frac{1 - 3\,t^2}{1 + 3\,t^2} \;=\; \cos\theta_r$$

**Physical Interpretation**: Exact rational stereographic rotor cosine ($t = \tan(\theta_r/2)/\sqrt{3}$), taking exact rational values $+1, -1/2, -1/2$ at the three $120^\circ$ stator axes $t \in \{0, +1, -1\}$.

### `def parkSinRScaled` (`Lines 33411–33412`)

```lean
def parkSinRScaled (t : F) : F :=
  (2 * t) / parkDenom t
```

**LaTeX Definition**:
$$s_r(t) \;=\; \frac{2\,t}{1 + 3\,t^2} \;=\; \frac{\sin\theta_r}{\sqrt{3}}$$

**Physical Interpretation**: Exact $\sqrt{3}$-free scaled rational stereographic rotor sine representing $\sin\theta_r / \sqrt{3}$, taking exact rational values $0, +1/2, -1/2$ at $t \in \{0, +1, -1\}$.

### `def parkD` (`Lines 33416–33417`)

```lean
def parkD (cr sr x_alpha x_beta_scaled : F) : F :=
  cr * x_alpha + 3 * sr * x_beta_scaled
```

**LaTeX Definition**:
$$x_d(c_r, s_r, x_\alpha, x_{\beta,\mathrm{sc}}) \;=\; c_r\,x_\alpha + 3\,s_r\,x_{\beta,\mathrm{sc}}$$

**Physical Interpretation**: Direct-axis ($d$) synchronous rotating-frame Park coordinate aligned with the rotor magnetic flux / north pole.

### `def parkQScaled` (`Lines 33421–33422`)

```lean
def parkQScaled (cr sr x_alpha x_beta_scaled : F) : F :=
  -(sr * x_alpha) + cr * x_beta_scaled
```

**LaTeX Definition**:
$$x_{q,\mathrm{sc}}(c_r, s_r, x_\alpha, x_{\beta,\mathrm{sc}}) \;=\; -s_r\,x_\alpha + c_r\,x_{\beta,\mathrm{sc}} \;=\; \frac{x_q}{\sqrt{3}}$$

**Physical Interpretation**: Scaled quadrature-axis ($q / \sqrt{3}$) synchronous rotating-frame Park coordinate leading the rotor $d$-axis by $90^\circ$ electrical.

### `def invParkAlpha` (`Lines 33426–33427`)

```lean
def invParkAlpha (cr sr xd xq_scaled : F) : F :=
  cr * xd - 3 * sr * xq_scaled
```

**LaTeX Definition**:
$$x_\alpha(c_r, s_r, x_d, x_{q,\mathrm{sc}}) \;=\; c_r\,x_d - 3\,s_r\,x_{q,\mathrm{sc}}$$

**Physical Interpretation**: Inverse Park transformation recovering stationary $\alpha$-axis quantities from synchronous $(d, q)$ rotor coordinates.

### `def invParkBetaScaled` (`Lines 33431–33432`)

```lean
def invParkBetaScaled (cr sr xd xq_scaled : F) : F :=
  sr * xd + cr * xq_scaled
```

**LaTeX Definition**:
$$x_{\beta,\mathrm{sc}}(c_r, s_r, x_d, x_{q,\mathrm{sc}}) \;=\; s_r\,x_d + c_r\,x_{q,\mathrm{sc}}$$

**Physical Interpretation**: Inverse Park transformation recovering stationary scaled $\beta$-axis quantities from synchronous $(d, q)$ rotor coordinates.

### `def syncMagEnergyDQ0` (`Lines 33821–33823`)

```lean
def syncMagEnergyDQ0 (L_0 L_d L_q i0 id iq_scaled : F) : F :=
  (((3 * L_0) * sq i0) / 2 + (((3 / 2) * L_d) * sq id) / 2) +
  ((((3 / 2) * (3 * L_q)) * sq iq_scaled) / 2)
```

**LaTeX Definition**:
$$E_{\mathrm{mag}}(i_0, i_d, i_{q,\mathrm{sc}}) \;=\; \frac{(3 L_0)\,i_0^2}{2} + \frac{\bigl(\frac{3}{2} L_d\bigr)\,i_d^2}{2} + \frac{\bigl(\frac{9}{2} L_q\bigr)\,i_{q,\mathrm{sc}}^2}{2}$$

**Physical Interpretation**: Total 3-phase stator magnetic field energy stored across homopolar inductance $L_0$, direct-axis inductance $L_d$, and salient quadrature-axis inductance $L_q$ (noting $\frac{9}{2} L_q i_{q,\mathrm{sc}}^2 = \frac{3}{2} L_q i_q^2$).

### `def syncRotorKinEnergy` (`Lines 33827–33828`)

```lean
def syncRotorKinEnergy (J_rot omega : F) : F :=
  (J_rot * sq omega) / 2
```

**LaTeX Definition**:
$$E_{\mathrm{kin}}(\omega) \;=\; \frac{J_{\mathrm{rot}}\,\omega^2}{2}$$

**Physical Interpretation**: Rotational mechanical kinetic energy of the synchronous machine rotor shaft with moment of inertia $J_{\mathrm{rot}}$ at mechanical angular velocity $\omega$.

### `def syncAirGapTorque` (`Lines 33833–33834`)

```lean
def syncAirGapTorque (k_pole psi_pm L_d L_q id_bar iq_sc_bar : F) : F :=
  (((3 * 3) / 2) * k_pole) * (psi_pm * iq_sc_bar + (L_d - L_q) * (id_bar * iq_sc_bar))
```

**LaTeX Definition**:
$$\tau_{\mathrm{em}} \;=\; \left(\frac{9}{2}\,k_{\mathrm{pole}}\right)\Bigl(\psi_{\mathrm{pm}}\,\bar{i}_{q,\mathrm{sc}} + (L_d - L_q)\,\bar{i}_d\,\bar{i}_{q,\mathrm{sc}}\Bigr)$$

**Physical Interpretation**: Emergent $\sqrt{3}$-free electromagnetic air-gap torque combining Permanent-Magnet Lorentz alignment torque $\frac{9}{2} k_{\mathrm{pole}} \psi_{\mathrm{pm}} \bar{i}_{q,\mathrm{sc}} = \frac{3}{2} p \psi_{\mathrm{pm}} \bar{i}_q$ (with $p = \sqrt{3}\,k_{\mathrm{pole}}$ or rational pole-scaling convention $\omega_e = \sqrt{3} k_{\mathrm{pole}} \omega$ absorbing $\sqrt{3}$) and Salient-Pole reluctance torque $\frac{9}{2} k_{\mathrm{pole}}(L_d - L_q)\bar{i}_d \bar{i}_{q,\mathrm{sc}}$.

### `structure ThreePhaseSyncMachineStep` (`Lines 33839–33892`)

```lean
structure ThreePhaseSyncMachineStep (F : Type u) [OrderedField F] where
  dt        : F
  va_bar    : F
  vb_bar    : F
  vc_bar    : F
  ia_bar    : F
  ib_bar    : F
  ic_bar    : F
  cr        : F
  sr        : F
  L_0       : F
  L_d       : F
  L_q       : F
  R_s       : F
  k_pole    : F
  psi_pm    : F
  J_rot     : F
  B_wind    : F
  tau_shaft : F
  i0_0      : F
  i0_1      : F
  id_0      : F
  id_1      : F
  iq_sc_0   : F
  iq_sc_1   : F
  omega_0   : F
  omega_1   : F
  omega_bar : F
  h_circle  : sq cr + 3 * sq sr = 1
  h_i0_mid  : clarkeZero ia_bar ib_bar ic_bar = (i0_1 + i0_0) / 2
  h_id_mid  : parkD cr sr (clarkeAlpha ia_bar ib_bar ic_bar) (clarkeBetaScaled ia_bar ib_bar ic_bar) =
                (id_1 + id_0) / 2
  h_iq_mid  : parkQScaled cr sr (clarkeAlpha ia_bar ib_bar ic_bar) (clarkeBetaScaled ia_bar ib_bar ic_bar) =
                (iq_sc_1 + iq_sc_0) / 2
  h_om_mid  : omega_bar = (omega_1 + omega_0) / 2
  h_zero_eq : L_0 * (i0_1 - i0_0) =
                dt * (clarkeZero va_bar vb_bar vc_bar - R_s * clarkeZero ia_bar ib_bar ic_bar)
  h_d_eq    : L_d * (id_1 - id_0) =
                dt * ((parkD cr sr (clarkeAlpha va_bar vb_bar vc_bar) (clarkeBetaScaled va_bar vb_bar vc_bar) -
                       R_s * parkD cr sr (clarkeAlpha ia_bar ib_bar ic_bar) (clarkeBetaScaled ia_bar ib_bar ic_bar)) +
                      3 * (k_pole * omega_bar) *
                        (L_q * parkQScaled cr sr (clarkeAlpha ia_bar ib_bar ic_bar)
                                 (clarkeBetaScaled ia_bar ib_bar ic_bar)))
  h_q_eq    : L_q * (iq_sc_1 - iq_sc_0) =
                dt * ((parkQScaled cr sr (clarkeAlpha va_bar vb_bar vc_bar) (clarkeBetaScaled va_bar vb_bar vc_bar) -
                       R_s * parkQScaled cr sr (clarkeAlpha ia_bar ib_bar ic_bar) (clarkeBetaScaled ia_bar ib_bar ic_bar)) -
                      (k_pole * omega_bar) *
                        (L_d * parkD cr sr (clarkeAlpha ia_bar ib_bar ic_bar)
                                 (clarkeBetaScaled ia_bar ib_bar ic_bar) + psi_pm))
  h_rotor   : J_rot * (omega_1 - omega_0) =
                dt * ((syncAirGapTorque k_pole psi_pm L_d L_q
                         (parkD cr sr (clarkeAlpha ia_bar ib_bar ic_bar) (clarkeBetaScaled ia_bar ib_bar ic_bar))
                         (parkQScaled cr sr (clarkeAlpha ia_bar ib_bar ic_bar) (clarkeBetaScaled ia_bar ib_bar ic_bar)) +
                       tau_shaft) - B_wind * omega_bar)
```

**LaTeX Definition**:
$$\mathcal{S} \;=\; \bigl(\Delta t,\, \bar{v}_{abc},\, \bar{i}_{abc},\, (c_r, s_r),\, (L_0, L_d, L_q, R_s, k_{\mathrm{pole}}, \psi_{\mathrm{pm}}, J_{\mathrm{rot}}, B_{\mathrm{wind}}, \tau_{\mathrm{shaft}}),\, \text{Implicit-Midpoint } dq0\text{ + Shaft Laws}\bigr)$$

**Physical Interpretation**: Complete discrete-time step witness structure for a 3-phase Interior Permanent-Magnet / Salient-Pole Reluctance Synchronous Machine (`IPMSM / PMSM / SynRM`) coupling physical $(a, b, c)$ stator terminals on $c_r^2 + 3 s_r^2 = 1$ with nonlinear speed-coupled motional back-EMFs and mechanical shaft dynamics.

## 3. Complete Theorem Catalog (100% Coverage: All 59 Theorems)

Every theorem in Module 44—comprising **43 foundational `m44_*` algebraic, Eisenstein $\mathbb{Q}(\sqrt{-3})$ bilinear/skew, Clarke midpoint/difference, weighted axis-inductor, and motional back-EMF theorems** and **16 `emergent_*` Clarke-Park bijection, power invariance, neutral elimination, Ferraris-Tesla constant 3-phase power, stereographic $120^\circ$ cyclic symmetry, and PMSM/SynRM synchronous machine theorems**—is documented below in exact source order.

### 44.1 `m44_one_ne_zero` (`Lines 32391–32392`) — *Foundational Eisenstein-Park / OrderedField Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m44_one_ne_zero : (1 : F) ≠ 0
```

**LaTeX Mathematical Statement**:
$$(1 : F) \neq 0$$

**How It Is Proved**: Term-mode proof applying `ne_of_gt OrderedField.zero_lt_one`.

**Physical & Engineering Implications**: Establishes non-vanishing unit denominator for stereographic evaluation at $t = 0$ (`m44_div_one`).

### 44.2 `m44_three_ne_zero` (`Lines 32394–32395`) — *Foundational Eisenstein-Park / OrderedField Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m44_three_ne_zero : (3 : F) ≠ 0
```

**LaTeX Mathematical Statement**:
$$(3 : F) \neq 0$$

**How It Is Proved**: Term-mode proof applying `ne_of_gt three_pos`.

**Physical & Engineering Implications**: Foundational invertibility of $3 \in F$ (`1/3` exists in every `OrderedField F`, since $\mathrm{char}(F) = 0$), enabling exact division by $3$ in rational Clarke coordinates!

### 44.3 `m44_eq_of_mul_left_cancel` (`Lines 32397–32399`) — *Foundational Eisenstein-Park / OrderedField Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m44_eq_of_mul_left_cancel {k a b : F} (hk : k ≠ 0) (h : k * a = k * b) : a = b
```

**LaTeX Mathematical Statement**:
$$(k \neq 0 \;\wedge\; k \cdot a = k \cdot b) \;\Longrightarrow\; a = b$$

**How It Is Proved**: Commutes both products via `mul_comm` and applies `eq_of_mul_right_cancel hk`.

**Physical & Engineering Implications**: Cancels prefactors $2, 3, 4$ when proving Clarke power invariance and neutral-current elimination.

### 44.4 `m44_two_mul` (`Lines 32401–32403`) — *Foundational Eisenstein-Park / OrderedField Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m44_two_mul (a : F) : (2 : F) * a = a + a
```

**LaTeX Mathematical Statement**:
$$2 \cdot a \;=\; a + a$$

**How It Is Proved**: Unfolds `(2 : F)` as `1 + 1` and distributes via `add_mul` and `one_mul`.

**Physical & Engineering Implications**: Doubling expansion over `OrderedField F`.

### 44.5 `m44_mul_two` (`Lines 32405–32406`) — *Foundational Eisenstein-Park / OrderedField Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m44_mul_two (a : F) : a * (2 : F) = a + a
```

**LaTeX Mathematical Statement**:
$$a \cdot 2 \;=\; a + a$$

**How It Is Proved**: Commutes via `mul_comm` and invokes `m44_two_mul`.

**Physical & Engineering Implications**: Right-hand doubling identity over `OrderedField F`.

### 44.6 `m44_three_mul` (`Lines 32408–32410`) — *Foundational Eisenstein-Park / OrderedField Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m44_three_mul (a : F) : (3 : F) * a = (a + a) + a
```

**LaTeX Mathematical Statement**:
$$3 \cdot a \;=\; (a + a) + a$$

**How It Is Proved**: Unfolds `(3 : F)` as `(1 + 1) + 1` and applies `add_mul` twice plus `one_mul`.

**Physical & Engineering Implications**: Tripling expansion used to simplify three-phase common-mode sums $x_0 + x_0 + x_0 = 3 x_0$.

### 44.7 `m44_mul_three` (`Lines 32412–32413`) — *Foundational Eisenstein-Park / OrderedField Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m44_mul_three (a : F) : a * (3 : F) = (a + a) + a
```

**LaTeX Mathematical Statement**:
$$a \cdot 3 \;=\; (a + a) + a$$

**How It Is Proved**: Commutes via `mul_comm` and invokes `m44_three_mul`.

**Physical & Engineering Implications**: Right-hand tripling identity used when clearing `/ 3` Clarke denominators.

### 44.8 `m44_two_mul_two` (`Lines 32415–32418`) — *Foundational Eisenstein-Park / OrderedField Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m44_two_mul_two : (2 : F) * 2 = 4
```

**LaTeX Mathematical Statement**:
$$2 \cdot 2 \;=\; 4$$

**How It Is Proved**: Expands `2 * (1 + 1) = (1 + 1) + (1 + 1)` via `mul_add` and `mul_one`.

**Physical & Engineering Implications**: Clears quarter-factors when multiplying three-phase power by $4$ in `emergent_rational_clarke_power_invariance`.

### 44.9 `m44_one_add_three` (`Lines 32420–32422`) — *Foundational Eisenstein-Park / OrderedField Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m44_one_add_three : (1 : F) + 3 = 4
```

**LaTeX Mathematical Statement**:
$$1 + 3 \;=\; 4$$

**How It Is Proved**: Reassociates `1 + ((1 + 1) + 1) = (1 + 1) + (1 + 1)` via `add_assoc` and `add_comm`.

**Physical & Engineering Implications**: Evaluates the rational Park denominator $D_{\mathrm{Park}}(\pm 1) = 1 + 3(\pm 1)^2 = 4$ at the $\pm 120^\circ$ stator phase angles!

### 44.10 `m44_three_halves_mul_three` (`Lines 32424–32428`) — *Foundational Eisenstein-Park / OrderedField Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m44_three_halves_mul_three : ((3 : F) / 2) * 3 = (3 * 3) / 2
```

**LaTeX Mathematical Statement**:
$$\left(\frac{3}{2}\right) \cdot 3 \;=\; \frac{3 \cdot 3}{2}$$

**How It Is Proved**: Cancels `* 2` on the right (`two_ne_zero`) and applies `div_mul_cancel`.

**Physical & Engineering Implications**: Unifies the $q$-axis power weight $\frac{3}{2} \cdot 3 = \frac{9}{2}$ between Park electrical power and synchronous air-gap torque (`m44_sync_motional_back_emf_balance`).

### 44.11 `m44_add_div` (`Lines 32430–32431`) — *Foundational Eisenstein-Park / OrderedField Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m44_add_div (a b c : F) : a / c + b / c = (a + b) / c
```

**LaTeX Mathematical Statement**:
$$\frac{a}{c} + \frac{b}{c} \;=\; \frac{a + b}{c}$$

**How It Is Proved**: Expands via `div_eq_mul_inv` and factors `← add_mul`.

**Physical & Engineering Implications**: Combines common-denominator Clarke sums and stereographic circle fractions.

### 44.12 `m44_sub_div` (`Lines 32433–32434`) — *Foundational Eisenstein-Park / OrderedField Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m44_sub_div (a b c : F) : a / c - b / c = (a - b) / c
```

**LaTeX Mathematical Statement**:
$$\frac{a}{c} - \frac{b}{c} \;=\; \frac{a - b}{c}$$

**How It Is Proved**: Expands via `div_eq_mul_inv` and factors `← sub_mul`.

**Physical & Engineering Implications**: Combines common-denominator fractional differences over `OrderedField F`.

### 44.13 `m44_neg_div` (`Lines 32436–32437`) — *Foundational Eisenstein-Park / OrderedField Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m44_neg_div (a c : F) : -(a / c) = (-a) / c
```

**LaTeX Mathematical Statement**:
$$-\left(\frac{a}{c}\right) \;=\; \frac{-a}{c}$$

**How It Is Proved**: Rewrites via `div_eq_mul_inv` and `← neg_mul`.

**Physical & Engineering Implications**: Evaluates `parkSinRScaled (-1) = (-2)/4 = -(1/2)` at $-120^\circ$ (`emergent_rational_park_circle_parametrization`).

### 44.14 `m44_div_self` (`Lines 32439–32440`) — *Foundational Eisenstein-Park / OrderedField Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m44_div_self {c : F} (hc : c ≠ 0) : c / c = 1
```

**LaTeX Mathematical Statement**:
$$c \neq 0 \;\Longrightarrow\; \frac{c}{c} \;=\; 1$$

**How It Is Proved**: Expands via `div_eq_mul_inv` and applies `mul_inv_cancel hc`.

**Physical & Engineering Implications**: Collapses $(1 + 3t^2)^2 / (1 + 3t^2)^2 = 1$ in the rational Park rotor circle proof.

### 44.15 `m44_zero_div` (`Lines 32442–32443`) — *Foundational Eisenstein-Park / OrderedField Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m44_zero_div (c : F) : (0 : F) / c = 0
```

**LaTeX Mathematical Statement**:
$$\frac{0}{c} \;=\; 0$$

**How It Is Proved**: Unfolds `0 / c = 0 * c⁻¹` and applies `zero_mul`.

**Physical & Engineering Implications**: Evaluates `parkSinRScaled 0 = 0 / 1 = 0` at $0^\circ$ rotor alignment.

### 44.16 `m44_div_one` (`Lines 32445–32447`) — *Foundational Eisenstein-Park / OrderedField Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m44_div_one (a : F) : a / (1 : F) = a
```

**LaTeX Mathematical Statement**:
$$\frac{a}{1} \;=\; a$$

**How It Is Proved**: Cancels `* 1` on the right using `m44_one_ne_zero`, `div_mul_cancel`, and `mul_one`.

**Physical & Engineering Implications**: Evaluates `parkCosR 0 = 1 / 1 = 1` at $0^\circ$ rotor alignment.

### 44.17 `m44_inv_mul` (`Lines 32449–32457`) — *Foundational Eisenstein-Park / OrderedField Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m44_inv_mul {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    inv (a * b) = inv a * inv b
```

**LaTeX Mathematical Statement**:
$$(a \neq 0 \;\wedge\; b \neq 0) \;\Longrightarrow\; (a \cdot b)^{-1} \;=\; a^{-1} \cdot b^{-1}$$

**How It Is Proved**: Left-cancels `a * b ≠ 0` via `m44_eq_of_mul_left_cancel` and regroups `(a * inv a) * (b * inv b) = 1` using `mul_mul_mul_comm`.

**Physical & Engineering Implications**: Supports general fraction product rules (`m44_div_mul_div`, `m44_sq_div`).

### 44.18 `m44_div_mul_div` (`Lines 32459–32462`) — *Foundational Eisenstein-Park / OrderedField Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m44_div_mul_div {a b c d : F} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d)
```

**LaTeX Mathematical Statement**:
$$(b \neq 0 \;\wedge\; d \neq 0) \;\Longrightarrow\; \left(\frac{a}{b}\right)\left(\frac{c}{d}\right) \;=\; \frac{a \cdot c}{b \cdot d}$$

**How It Is Proved**: Expands via `div_eq_mul_inv`, regroups with `mul_mul_mul_comm`, and applies `← m44_inv_mul`.

**Physical & Engineering Implications**: Multiplies rational trigonometric expressions in stereographic Park proofs.

### 44.19 `m44_sq_div` (`Lines 32464–32467`) — *Foundational Eisenstein-Park / OrderedField Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m44_sq_div {a b : F} (hb : b ≠ 0) :
    sq (a / b) = sq a / sq b
```

**LaTeX Mathematical Statement**:
$$b \neq 0 \;\Longrightarrow\; \left(\frac{a}{b}\right)^2 \;=\; \frac{a^2}{b^2}$$

**How It Is Proved**: Unfolds `sq` and applies `m44_div_mul_div hb hb`.

**Physical & Engineering Implications**: Squares `parkCosR t` and `parkSinRScaled t` over `(parkDenom t)²`.

### 44.20 `m44_sq_mul` (`Lines 32469–32471`) — *Foundational Eisenstein-Park / OrderedField Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m44_sq_mul (a b : F) : sq (a * b) = sq a * sq b
```

**LaTeX Mathematical Statement**:
$$(a \cdot b)^2 \;=\; a^2 \cdot b^2$$

**How It Is Proved**: Unfolds `sq` and applies `mul_mul_mul_comm a b a b`.

**Physical & Engineering Implications**: Factors $i_N^2 = (3 i_0)^2 = 9 i_0^2$ and $(V_{\mathrm{pk}} c_r)^2 = V_{\mathrm{pk}}^2 c_r^2$.

### 44.21 `m44_sq_neg` (`Lines 32473–32475`) — *Foundational Eisenstein-Park / OrderedField Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m44_sq_neg (a : F) : sq (-a) = sq a
```

**LaTeX Mathematical Statement**:
$$(-a)^2 \;=\; a^2$$

**How It Is Proved**: Unfolds `sq` and applies `neg_mul_neg a a`.

**Physical & Engineering Implications**: Proves evenness $(-B_{\mathrm{load}})^2 = B_{\mathrm{load}}^2$ and $(-t)^2 = t^2$ in Eisenstein norm calculations.

### 44.22 `m44_sq_one` (`Lines 32477–32479`) — *Foundational Eisenstein-Park / OrderedField Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m44_sq_one : sq (1 : F) = 1
```

**LaTeX Mathematical Statement**:
$$(1 : F)^2 \;=\; 1$$

**How It Is Proved**: Unfolds `sq` and applies `one_mul 1`.

**Physical & Engineering Implications**: Evaluates $1^2 = 1$ at $t = \pm 1$ ($\pm 120^\circ$ rational phase points).

### 44.23 `m44_sq_zero` (`Lines 32481–32483`) — *Foundational Eisenstein-Park / OrderedField Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m44_sq_zero : sq (0 : F) = 0
```

**LaTeX Mathematical Statement**:
$$(0 : F)^2 \;=\; 0$$

**How It Is Proved**: Unfolds `sq` and applies `zero_mul 0`.

**Physical & Engineering Implications**: Evaluates $0^2 = 0$ for zero-sequence elimination ($v_0 = 0, i_0 = 0$) and $t = 0$.

### 44.24 `m44_div_nonneg` (`Lines 32485–32488`) — *Foundational Eisenstein-Park / OrderedField Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m44_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) :
    (0 : F) ≤ a / b
```

**LaTeX Mathematical Statement**:
$$(0 \le a \;\wedge\; 0 < b) \;\Longrightarrow\; 0 \le \frac{a}{b}$$

**How It Is Proved**: Expands `a / b = a * b⁻¹` and applies `mul_nonneg ha (le_of_lt (inv_pos hb))`.

**Physical & Engineering Implications**: Non-negative ratio helper over `OrderedField F`.

### 44.25 `m44_add_right_comm` (`Lines 32490–32491`) — *Foundational Eisenstein-Park / OrderedField Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m44_add_right_comm (a b c : F) : (a + b) + c = (a + c) + b
```

**LaTeX Mathematical Statement**:
$$(a + b) + c \;=\; (a + c) + b$$

**How It Is Proved**: Reassociates via `add_assoc`, swaps `b` and `c` with `add_comm`, and reassociates back.

**Physical & Engineering Implications**: Permutes energy, copper-loss, and motional back-EMF terms in synchronous machine proofs.

### 44.26 `m44_add_left_comm` (`Lines 32493–32494`) — *Foundational Eisenstein-Park / OrderedField Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m44_add_left_comm (a b c : F) : a + (b + c) = b + (a + c)
```

**LaTeX Mathematical Statement**:
$$a + (b + c) \;=\; b + (a + c)$$

**How It Is Proved**: Reassociates via `← add_assoc`, swaps `a` and `b` with `add_comm`, and reassociates.

**Physical & Engineering Implications**: Left-hand companion to `m44_add_right_comm`.

### 44.27 `m44_sub_sub_eq_sub_add` (`Lines 32496–32497`) — *Foundational Eisenstein-Park / OrderedField Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m44_sub_sub_eq_sub_add (a b c : F) : (a - b) - c = a - (b + c)
```

**LaTeX Mathematical Statement**:
$$(a - b) - c \;=\; a - (b + c)$$

**How It Is Proved**: Rewrites subtractions via `sub_eq_add_neg`, associates negatives, and folds `← neg_add`.

**Physical & Engineering Implications**: Rewrites Clarke $\alpha$-numerator $(2 x_a - x_b) - x_c = 2 x_a - (x_b + x_c)$.

### 44.28 `m44_add_sub_assoc` (`Lines 32499–32500`) — *Foundational Eisenstein-Park / OrderedField Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m44_add_sub_assoc (a b c : F) : a + (b - c) = (a + b) - c
```

**LaTeX Mathematical Statement**:
$$a + (b - c) \;=\; (a + b) - c$$

**How It Is Proved**: Expands `b - c = b + (-c)` via `sub_eq_add_neg` and reassociates with `← add_assoc`.

**Physical & Engineering Implications**: Regroups single-phase $2\omega$ power ripple and air-gap reluctance torque expressions.

### 44.29 `m44_sub_add_eq_add_sub` (`Lines 32502–32503`) — *Foundational Eisenstein-Park / OrderedField Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m44_sub_add_eq_add_sub (a b c : F) : (a - b) + c = (a + c) - b
```

**LaTeX Mathematical Statement**:
$$(a - b) + c \;=\; (a + c) - b$$

**How It Is Proved**: Rewrites via `sub_eq_add_neg` and `m44_add_right_comm`.

**Physical & Engineering Implications**: Used in binomial difference expansions and cyclic $120^\circ$ phase-shift identities.

### 44.30 `m44_sub_sub_neg` (`Lines 32505–32509`) — *Foundational Eisenstein-Park / OrderedField Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m44_sub_sub_neg (a b c : F) : a - (b - c) = (a - b) + c
```

**LaTeX Mathematical Statement**:
$$a - (b - c) \;=\; (a - b) + c$$

**How It Is Proved**: Rewrites `-(b - c) = c - b` (`neg_sub`), applies `m44_add_sub_assoc`, and commutes via `m44_sub_add_eq_add_sub`.

**Physical & Engineering Implications**: Sign-flipping subtraction distributor used throughout Clarke reconstruction and skew reactive cross-power proofs.

### 44.31 `m44_add_add_sub_cancel` (`Lines 32511–32516`) — *Foundational Eisenstein-Park / OrderedField Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m44_add_add_sub_cancel (a b : F) : (a + b) + (a - b) = 2 * a
```

**LaTeX Mathematical Statement**:
$$(a + b) + (a - b) \;=\; 2\,a$$

**How It Is Proved**: Associates `b + (a - b) = (a - b) + b = a` via `sub_add_cancel` and folds `a + a = 2 * a`.

**Physical & Engineering Implications**: Sums symmetric phase-$b$ and phase-$c$ inverse Clarke expressions $x_b + x_c = 2(x_0 - x_\alpha/2)$.

### 44.32 `m44_add_sub_sub_cancel` (`Lines 32518–32522`) — *Foundational Eisenstein-Park / OrderedField Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m44_add_sub_sub_cancel (a b : F) : (a + b) - (a - b) = 2 * b
```

**LaTeX Mathematical Statement**:
$$(a + b) - (a - b) \;=\; 2\,b$$

**How It Is Proved**: Applies `m44_sub_sub_neg` and `add_sub_cancel` to collapse `((b + a) - a) + b = b + b = 2 * b`.

**Physical & Engineering Implications**: Subtracts phase-$b$ and phase-$c$ inverse Clarke expressions $x_b - x_c = 2(\frac{3}{2} x_{\beta,\mathrm{sc}}) = 3 x_{\beta,\mathrm{sc}}$.

### 44.33 `m44_three_diff_decomp` (`Lines 32524–32527`) — *Foundational Eisenstein-Park / OrderedField Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m44_three_diff_decomp (a1 a0 b1 b0 c1 c0 : F) :
    ((a1 + b1) + c1) - ((a0 + b0) + c0) = ((a1 - a0) + (b1 - b0)) + (c1 - c0)
```

**LaTeX Mathematical Statement**:
$$\bigl((a_1 + b_1) + c_1\bigr) - \bigl((a_0 + b_0) + c_0\bigr) \;=\; \bigl((a_1 - a_0) + (b_1 - b_0)\bigr) + (c_1 - c_0)$$

**How It Is Proved**: Applies `← sub_add_sub_comm` twice to decompose a three-term sum difference into three component differences.

**Physical & Engineering Implications**: Splits total stator magnetic energy change $\Delta E_{\mathrm{mag},dq0} = \Delta E_0 + \Delta E_d + \Delta E_q$ across the three orthogonal $(0, d, q)$ inductor axes.

### 44.34 `m44_binom_add_mul_add` (`Lines 32529–32539`) — *Foundational Eisenstein-Park / OrderedField Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m44_binom_add_mul_add (u1 v1 u2 v2 : F) :
    (u1 + v1) * (u2 + v2) = (u1 * u2 + v1 * v2) + (u1 * v2 + v1 * u2)
```

**LaTeX Mathematical Statement**:
$$(u_1 + v_1)(u_2 + v_2) \;=\; (u_1 u_2 + v_1 v_2) + (u_1 v_2 + v_1 u_2)$$

**How It Is Proved**: Expands via `mul_add` and `add_mul`, then groups diagonal products and cross products via `add_add_add_comm`.

**Physical & Engineering Implications**: Separates diagonal real power terms from cancelling cross-terms in Clarke and Eisenstein-Park bilinear expansions.

### 44.35 `m44_binom_sub_mul_sub` (`Lines 32541–32551`) — *Foundational Eisenstein-Park / OrderedField Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m44_binom_sub_mul_sub (u1 v1 u2 v2 : F) :
    (u1 - v1) * (u2 - v2) = (u1 * u2 + v1 * v2) - (u1 * v2 + v1 * u2)
```

**LaTeX Mathematical Statement**:
$$(u_1 - v_1)(u_2 - v_2) \;=\; (u_1 u_2 + v_1 v_2) - (u_1 v_2 + v_1 u_2)$$

**How It Is Proved**: Expands via `mul_sub` and `sub_mul`, then regroups signs via `m44_sub_sub_neg`, `m44_sub_sub_eq_sub_add`, and `m44_sub_add_eq_add_sub`.

**Physical & Engineering Implications**: Companion subtraction binomial identity cancelling cross-terms when paired with `m44_binom_add_mul_add`.

### 44.36 `m44_bilinear_symm_pair` (`Lines 32553–32556`) — *Foundational Eisenstein-Park / OrderedField Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m44_bilinear_symm_pair (m1 d1 m2 d2 : F) :
    (m1 + d1) * (m2 + d2) + (m1 - d1) * (m2 - d2) = 2 * (m1 * m2 + d1 * d2)
```

**LaTeX Mathematical Statement**:
$$(m_1 + d_1)(m_2 + d_2) + (m_1 - d_1)(m_2 - d_2) \;=\; 2\,(m_1 m_2 + d_1 d_2)$$

**How It Is Proved**: Rewrites the two products via `m44_binom_add_mul_add` and `m44_binom_sub_mul_sub`, then cancels the opposite-sign cross-terms via `m44_add_add_sub_cancel`.

**Physical & Engineering Implications**: Combines phase-$b$ and phase-$c$ powers $4(v_b i_b + v_c i_c) = 2(2v_0 - v_\alpha)(2i_0 - i_\alpha) + 18 v_{\beta,\mathrm{sc}} i_{\beta,\mathrm{sc}}$, decoupling $\beta$ orthogonally from $(0, \alpha)$!

### 44.37 `m44_clarke_zero_alpha_bilinear` (`Lines 32558–32600`) — *Foundational Eisenstein-Park / OrderedField Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m44_clarke_zero_alpha_bilinear (v0 vA i0 iA : F) :
    4 * ((v0 + vA) * (i0 + iA)) + 2 * ((2 * v0 - vA) * (2 * i0 - iA)) =
      (4 * 3) * (v0 * i0) + (2 * 3) * (vA * iA)
```

**LaTeX Mathematical Statement**:
$$4\,(v_0 + v_\alpha)(i_0 + i_\alpha) + 2\,(2 v_0 - v_\alpha)(2 i_0 - i_\alpha) \;=\; 12\,(v_0\,i_0) + 6\,(v_\alpha\,i_\alpha)$$

**How It Is Proved**: Expands `(v0 + vA)(i0 + iA) = (P0 + PA) + C` and `(2 v0 - vA)(2 i0 - iA) = (4 P0 + PA) - 2 C` where `C := v0 * iA + vA * i0`. Scaling by `4` and `2` produces `+4 C` and `-4 C`, which cancel identically via `sub_add_cancel`, leaving `(4 + 8) P0 + (4 + 2) PA = 12 P0 + 6 PA`.

**Physical & Engineering Implications**: Eliminates the cross-coupling between homopolar $(0)$ and direct stationary $(\alpha)$ power components when summing phase-$a$ with the $(b, c)$ midpoint pair.

### 44.38 `m44_eisenstein_park_bilinear` (`Lines 32606–32683`) — *Foundational Eisenstein-Park / OrderedField Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m44_eisenstein_park_bilinear (a b x1 y1 x2 y2 : F) :
    (a * x1 + 3 * b * y1) * (a * x2 + 3 * b * y2) +
      3 * ((-(b * x1) + a * y1) * (-(b * x2) + a * y2)) =
    (sq a + 3 * sq b) * (x1 * x2 + 3 * (y1 * y2))
```

**LaTeX Mathematical Statement**:
$$(a x_1 + 3 b y_1)(a x_2 + 3 b y_2) + 3\,(-b x_1 + a y_1)(-b x_2 + a y_2) \;=\; (a^2 + 3 b^2)\bigl(x_1 x_2 + 3\,(y_1 y_2)\bigr)$$

**How It Is Proved**: Expands the first product via `m44_binom_add_mul_add` to `(a² x1 x2 + 9 b² y1 y2) + 3 C` and `3` times the second product via `m44_binom_sub_mul_sub` to `(3 a² y1 y2 + 3 b² x1 x2) - 3 C`, where `C := (a * b) * (x1 * y2 + y1 * x2)`. Cancels `+3 C` against `-3 C` via `sub_add_cancel` and factors `(a² + 3 b²) * (x1 * x2 + 3 * (y1 * y2))`.

**Physical & Engineering Implications**: **Universal $\mathbb{Q}(\sqrt{-3})$ Eisenstein-Brahmagupta Bilinear Identity**: The algebraic crown jewel of Module 44! By weighting the quadrature axis by $3$ instead of $\sqrt{3}$, rotations in the three-phase plane obey exact norm-multiplicativity over *any* commutative ring/field without ever adjoining $\sqrt{3}$—simultaneously proving Park real-power invariance, reactive admittance current-circle invariance, and rational stereographic circle parametrization!

### 44.39 `m44_eisenstein_park_skew` (`Lines 32687–32778`) — *Foundational Eisenstein-Park / OrderedField Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m44_eisenstein_park_skew (a b x1 y1 x2 y2 : F) :
    (-(b * x1) + a * y1) * (a * x2 + 3 * b * y2) -
      (a * x1 + 3 * b * y1) * (-(b * x2) + a * y2) =
    (sq a + 3 * sq b) * (y1 * x2 - x1 * y2)
```

**LaTeX Mathematical Statement**:
$$(-b x_1 + a y_1)(a x_2 + 3 b y_2) - (a x_1 + 3 b y_1)(-b x_2 + a y_2) \;=\; (a^2 + 3 b^2)(y_1 x_2 - x_1 y_2)$$

**How It Is Proved**: Expands both products into a distinct skew part plus the identical common symmetric offset `(a * b) * (3 * (y1 * y2)) - (a * b) * (x1 * x2)`, cancels the common offset via `(u + c) - (v + c) = u - v`, and factors `(sq a + 3 * sq b) * (y1 * x2 - x1 * y2)`.

**Physical & Engineering Implications**: Companion $\mathbb{Q}(\sqrt{-3})$ skew-bilinear determinant identity proving that Akagi's instantaneous quadrature reactive power $q_{\mathrm{reactive}} \propto v_{\beta,\mathrm{sc}} i_\alpha - v_\alpha i_{\beta,\mathrm{sc}}$ is strictly invariant under synchronous Park rotation!

### 44.40 `m44_weighted_ind_axis_step` (`Lines 32783–32818`) — *Foundational Eisenstein-Park / OrderedField Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m44_weighted_ind_axis_step
    {k L R dt v_bar e_mot i0 i1 i_bar : F}
    (h_mid : i_bar = (i1 + i0) / 2)
    (h_evol : L * (i1 - i0) = dt * ((v_bar - R * i_bar) + e_mot)) :
    (((k * L) * sq i1) / 2 - ((k * L) * sq i0) / 2) + dt * (k * (R * sq i_bar)) =
      dt * (k * (v_bar * i_bar)) + dt * (k * (e_mot * i_bar))
```

**LaTeX Mathematical Statement**:
$$\Bigl(\bar{i} = \frac{i_1 + i_0}{2} \;\wedge\; L(i_1 - i_0) = \Delta t\bigl((\bar{v} - R\bar{i}) + e_{\mathrm{mot}}\bigr)\Bigr) \;\Longrightarrow\; \left(\frac{k L\,i_1^2}{2} - \frac{k L\,i_0^2}{2}\right) + \Delta t\,\bigl(k R\,\bar{i}^2\bigr) \;=\; \Delta t\,\bigl(k\,\bar{v}\,\bar{i}\bigr) + \Delta t\,\bigl(k\,e_{\mathrm{mot}}\,\bar{i}\bigr)$$

**How It Is Proved**: Applies `midpoint_quadratic_diff (k * L) i1 i0`, substitutes `L * (i1 - i0)` from `h_evol`, distributes `k`, `dt`, and `i_bar` across `(v_bar - R * i_bar) + e_mot`, and moves `-dt * (k * (R * i_bar²))` to the left-hand side via `sub_add_cancel`.

**Physical & Engineering Implications**: Reusable metric-weighted discrete axis-energy lemma instantiated **four times** in Theorem 44.13: with $k = 3$ ($0$-axis), $k = 3/2$ ($d$-axis), $k = 9/2$ (scaled $q$-axis), and $k = 1$ (mechanical rotor shaft $J_{\mathrm{rot}} \Delta \omega$).

### 44.41 `m44_clarke_mid_sum_bc` (`Lines 32862–32884`) — *Foundational Eisenstein-Park / OrderedField Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m44_clarke_mid_sum_bc (xa xb xc : F) :
    (clarkeZero xa xb xc - clarkeAlpha xa xb xc / 2) * 2 = xb + xc
```

**LaTeX Mathematical Statement**:
$$\left(\mathrm{clarkeZero}(x_a, x_b, x_c) - \frac{\mathrm{clarkeAlpha}(x_a, x_b, x_c)}{2}\right) \cdot 2 \;=\; x_b + x_c$$

**How It Is Proved**: Right-cancels `* 3` (`m44_three_ne_zero`), expands `(x0 * 2) * 3 = 2 * xa + 2 * (xb + xc)` and `((xA / 2) * 2) * 3 = 2 * xa - (xb + xc)`, and subtracts them via `m44_sub_sub_neg` to cancel `2 * xa`, leaving `3 * (xb + xc)`.

**Physical & Engineering Implications**: Isolates the $(b, c)$ phase sum $x_b + x_c$ from $(x_0, x_\alpha)$ during inverse Clarke reconstruction (`emergent_rational_clarke_reconstruction`).

### 44.42 `m44_clarke_diff_bc` (`Lines 32886–32894`) — *Foundational Eisenstein-Park / OrderedField Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m44_clarke_diff_bc (_xa xb xc : F) :
    ((3 / 2) * clarkeBetaScaled _xa xb xc) * 2 = xb - xc
```

**LaTeX Mathematical Statement**:
$$\left(\frac{3}{2}\,\mathrm{clarkeBetaScaled}(x_a, x_b, x_c)\right) \cdot 2 \;=\; x_b - x_c$$

**How It Is Proved**: Unfolds `clarkeBetaScaled`, cancels `(3 / 2) * 2 = 3` via `div_mul_cancel`, and cancels `3 * ((xb - xc) / 3) = xb - xc` via `mul_div_cancel_left` (`m44_three_ne_zero`).

**Physical & Engineering Implications**: Isolates the $(b, c)$ phase difference $x_b - x_c$ from $x_{\beta,\mathrm{sc}}$ during inverse Clarke reconstruction.

### 44.43 `emergent_rational_clarke_reconstruction` (`Lines 32903–32928`) — *Emergent Polyphase Clarke-Park & Synchronous Machine Theorem*

**Lean 4.15.0 Signature**:
```lean
theorem emergent_rational_clarke_reconstruction (xa xb xc : F) :
    xa = clarkeZero xa xb xc + clarkeAlpha xa xb xc ∧
    xb = (clarkeZero xa xb xc - clarkeAlpha xa xb xc / 2) + (3 / 2) * clarkeBetaScaled xa xb xc ∧
    xc = (clarkeZero xa xb xc - clarkeAlpha xa xb xc / 2) - (3 / 2) * clarkeBetaScaled xa xb xc
```

**LaTeX Mathematical Statement**:
$$\begin{aligned} x_a &\;=\; x_0 + x_\alpha, \\ x_b &\;=\; \left(x_0 - \frac{x_\alpha}{2}\right) + \frac{3}{2}\,x_{\beta,\mathrm{sc}}, \\ x_c &\;=\; \left(x_0 - \frac{x_\alpha}{2}\right) - \frac{3}{2}\,x_{\beta,\mathrm{sc}} \end{aligned}$$

**How It Is Proved**: Proves `xa = x0 + xA` by multiplying on the right by `3 ≠ 0` (`m44_three_ne_zero`) and cancelling `-(xb + xc)` against `+(xb + xc)`. Proves `xb` and `xc` by multiplying on the right by `2 ≠ 0` and combining `m44_clarke_mid_sum_bc` (`= xb + xc`) with `m44_clarke_diff_bc` (`= xb - xc`) via `m44_add_add_sub_cancel` and `m44_add_sub_sub_cancel`.

**Physical & Engineering Implications**: **Exact $\sqrt{3}$-Free Clarke Reconstruction**: Proves that every arbitrary unbalanced, non-sinusoidal, or faulted 3-phase signal $(x_a, x_b, x_c) \in F^3$ is recovered losslessly from rational $(x_0, x_\alpha, x_{\beta,\mathrm{sc}})$ using only rational coefficients $\{1, -1/2, \pm 3/2\}$!

### 44.44 `emergent_rational_clarke_inverse_bijection` (`Lines 32935–32980`) — *Emergent Polyphase Clarke-Park & Synchronous Machine Theorem*

**Lean 4.15.0 Signature**:
```lean
theorem emergent_rational_clarke_inverse_bijection (x0 x_alpha x_beta_scaled : F) :
    let xa := invClarkeA x0 x_alpha
    let xb := invClarkeB x0 x_alpha x_beta_scaled
    let xc := invClarkeC x0 x_alpha x_beta_scaled
    clarkeZero xa xb xc = x0 ∧
    clarkeAlpha xa xb xc = x_alpha ∧
    clarkeBetaScaled xa xb xc = x_beta_scaled
```

**LaTeX Mathematical Statement**:
$$\forall (x_0, x_\alpha, x_{\beta,\mathrm{sc}}) \in F^3,\quad \bigl(\mathrm{clarkeZero},\, \mathrm{clarkeAlpha},\, \mathrm{clarkeBetaScaled}\bigr)\bigl(\mathrm{invClarke}(x_0, x_\alpha, x_{\beta,\mathrm{sc}})\bigr) \;=\; (x_0,\; x_\alpha,\; x_{\beta,\mathrm{sc}})$$

**How It Is Proved**: Computes `xb + xc = 2 * x0 - x_alpha` (`m44_add_add_sub_cancel`) and `xb - xc = 3 * x_beta_scaled` (`m44_add_sub_sub_cancel`), then right-cancels `3 ≠ 0` (`m44_three_ne_zero`) on each of `clarkeZero`, `clarkeAlpha`, and `clarkeBetaScaled`.

**Physical & Engineering Implications**: **Two-Sided Linear Isomorphism $F^3 \simeq F^3$**: Together with Theorem 44.1, certifies that the rational $\sqrt{3}$-free Clarke map and its inverse form an exact bijection over *every* `OrderedField F` (including exact rational DSP fixed-point/arithmetic fields $\mathbb{Q}$).

### 44.45 `emergent_rational_clarke_power_invariance` (`Lines 32990–33085`) — *Emergent Polyphase Clarke-Park & Synchronous Machine Theorem*

**Lean 4.15.0 Signature**:
```lean
theorem emergent_rational_clarke_power_invariance (va vb vc ia ib ic : F) :
    (va * ia + vb * ib) + vc * ic =
      3 * (clarkeZero va vb vc * clarkeZero ia ib ic) +
      (3 / 2) * (clarkeAlpha va vb vc * clarkeAlpha ia ib ic +
                 3 * (clarkeBetaScaled va vb vc * clarkeBetaScaled ia ib ic))
```

**LaTeX Mathematical Statement**:
$$(v_a\,i_a + v_b\,i_b) + v_c\,i_c \;=\; 3\,(v_0\,i_0) + \frac{3}{2}\Bigl(v_\alpha\,i_\alpha + 3\,(v_{\beta,\mathrm{sc}}\,i_{\beta,\mathrm{sc}})\Bigr)$$

**How It Is Proved**: Substitutes Theorem 44.1 (`emergent_rational_clarke_reconstruction`) for both `(va, vb, vc)` and `(ia, ib, ic)`, multiplies the entire identity on the left by `4 ≠ 0` (`m44_eq_of_mul_left_cancel four_ne_zero`) to clear all halves, applies `m44_bilinear_symm_pair` to `4 * (vb * ib + vc * ic)`, and applies `m44_clarke_zero_alpha_bilinear` to eliminate all `(0, α)` cross-terms.

**Physical & Engineering Implications**: **Membraneless GF5 Vortex $\sqrt{3}$-Free Instantaneous 3-Phase Power Invariance**: Resolves the classic textbook dilemma between amplitude-invariant Clarke transforms (which distort power by $3/2$) and power-invariant Clarke transforms (which introduce irrational $\sqrt{2/3}$ and $1/\sqrt{2}$ everywhere): the rational metric $\mathrm{diag}(3,\; 3/2,\; 9/2)$ keeps *both* phase-amplitude alignment ($v_a = v_\alpha$ when $v_0 = 0$) *and* exact rational instantaneous power invariance!

### 44.46 `emergent_rational_clarke_norm_invariance` (`Lines 33093–33097`) — *Emergent Polyphase Clarke-Park & Synchronous Machine Theorem*

**Lean 4.15.0 Signature**:
```lean
theorem emergent_rational_clarke_norm_invariance (xa xb xc : F) :
    (sq xa + sq xb) + sq xc =
      3 * sq (clarkeZero xa xb xc) +
      (3 / 2) * (sq (clarkeAlpha xa xb xc) + 3 * sq (clarkeBetaScaled xa xb xc))
```

**LaTeX Mathematical Statement**:
$$(x_a^2 + x_b^2) + x_c^2 \;=\; 3\,x_0^2 + \frac{3}{2}\bigl(x_\alpha^2 + 3\,x_{\beta,\mathrm{sc}}^2\bigr)$$

**How It Is Proved**: One-line term-mode specialization of `emergent_rational_clarke_power_invariance xa xb xc xa xb xc`.

**Physical & Engineering Implications**: Decomposes instantaneous 3-phase stator/transmission-line $I^2 R$ copper dissipation into orthogonal common-mode ($3 x_0^2$) and rotating-field ($\frac{3}{2}(x_\alpha^2 + 3 x_{\beta,\mathrm{sc}}^2)$) components.

### 44.47 `emergent_three_phase_neutral_elimination_and_copper_saving` (`Lines 33119–33185`) — *Emergent Polyphase Clarke-Park & Synchronous Machine Theorem*

**Lean 4.15.0 Signature**:
```lean
theorem emergent_three_phase_neutral_elimination_and_copper_saving
    (R_ph R_N va vb vc ia ib ic : F) :
    let i0 := clarkeZero ia ib ic
    let iA := clarkeAlpha ia ib ic
    let iB := clarkeBetaScaled ia ib ic
    neutralCurrent ia ib ic = 3 * i0 ∧
    (neutralCurrent ia ib ic = 0 ↔ i0 = 0) ∧
    fourWireCopperLoss R_ph R_N ia ib ic =
      balancedThreeWireCopperLoss R_ph iA iB + (3 * R_ph + (3 * 3) * R_N) * sq i0 ∧
    (clarkeZero va vb vc = 0 →
      (va * ia + vb * ib) + vc * ic =
        (3 / 2) * (clarkeAlpha va vb vc * iA + 3 * (clarkeBetaScaled va vb vc * iB))) ∧
    ((0 : F) < R_ph → (0 : F) < R_N → i0 ≠ 0 →
      (0 : F) < (3 * R_ph + (3 * 3) * R_N) * sq i0 ∧
      balancedThreeWireCopperLoss R_ph iA iB < fourWireCopperLoss R_ph R_N ia ib ic)
```

**LaTeX Mathematical Statement**:
$$\begin{aligned} &i_N = 3\,i_0 \;\wedge\; (i_N = 0 \Longleftrightarrow i_0 = 0) \;\wedge\; P_{\mathrm{Cu,4w}} = P_{\mathrm{Cu,3w}}(i_\alpha, i_{\beta,\mathrm{sc}}) + (3 R_{\mathrm{ph}} + 9 R_N)\,i_0^2 \\ &\wedge\; \Bigl(v_0 = 0 \;\Longrightarrow\; v_a i_a + v_b i_b + v_c i_c = \frac{3}{2}\bigl(v_\alpha i_\alpha + 3\,v_{\beta,\mathrm{sc}} i_{\beta,\mathrm{sc}}\bigr)\Bigr) \\ &\wedge\; \bigl(R_{\mathrm{ph}} > 0 \;\wedge\; R_N > 0 \;\wedge\; i_0 \neq 0 \;\Longrightarrow\; P_{\mathrm{Cu,3w}} < P_{\mathrm{Cu,4w}}\bigr) \end{aligned}$$

**How It Is Proved**: Unfolds `neutralCurrent` and `clarkeZero` to prove `i_N = 3 * i0` (`m44_three_ne_zero`). Substitutes `emergent_rational_clarke_norm_invariance` and `sq i_N = 9 * sq i0` into `fourWireCopperLoss` to split off `(3 * R_ph + 9 * R_N) * sq i0`. Evaluates Theorem 44.3 at `v0 = 0` to prove homopolar current transfers zero power against a balanced source, and uses `sq_pos_of_ne_zero hi0` for strict copper-loss excess.

**Physical & Engineering Implications**: **Why Global Power Grids Use Balanced Three-Wire Transmission**: Proves quantitatively why balanced 3-phase power eliminates the neutral return conductor ($i_N = 0$, saving 25%–50% of grid copper mass compared to single-phase pairs) and why zero-sequence/triplen harmonic unbalance ($i_0 \neq 0$) wastes strictly positive $(3 R_{\mathrm{ph}} + 9 R_N)i_0^2 > 0$ line heat while delivering **zero real power** against a balanced grid!

### 44.48 `emergent_single_phase_power_pulsation_contrast` (`Lines 33197–33259`) — *Emergent Polyphase Clarke-Park & Synchronous Machine Theorem*

**Lean 4.15.0 Signature**:
```lean
theorem emergent_single_phase_power_pulsation_contrast
    (V_pk G_load B_load c s : F)
    (h_unit : sq c + sq s = 1) :
    let v_1ph := V_pk * c
    let i_1ph := G_load * (V_pk * c) - B_load * (V_pk * s)
    v_1ph * i_1ph =
      (G_load * sq V_pk) / 2 +
      ((G_load * (sq c - sq s) - 2 * B_load * (c * s)) * sq V_pk) / 2 ∧
    (V_pk * 1) * (G_load * (V_pk * 1) - B_load * (V_pk * 0)) = G_load * sq V_pk ∧
    (V_pk * 0) * (G_load * (V_pk * 0) - B_load * (V_pk * 1)) = 0
```

**LaTeX Mathematical Statement**:
$$\begin{aligned} c^2 + s^2 = 1 \;\Longrightarrow\;& (V_{\mathrm{pk}} c)\bigl(G_{\mathrm{load}} V_{\mathrm{pk}} c - B_{\mathrm{load}} V_{\mathrm{pk}} s\bigr) \;=\; \frac{G_{\mathrm{load}} V_{\mathrm{pk}}^2}{2} + \frac{\bigl(G_{\mathrm{load}}(c^2 - s^2) - 2 B_{\mathrm{load}} c s\bigr) V_{\mathrm{pk}}^2}{2} \\ &\wedge\; P_{1\phi}\big|_{(1,0)} = G_{\mathrm{load}} V_{\mathrm{pk}}^2 \;\wedge\; P_{1\phi}\big|_{(0,1)} = 0 \end{aligned}$$

**How It Is Proved**: Uses `c² + s² = 1` and `m44_add_add_sub_cancel` to rewrite `2 * c² = 1 + (c² - s²)`, clears `/ 2` via `eq_of_mul_right_cancel two_ne_zero`, separates the mean power `(G_load * V_pk²)/2` from the `2ω` ripple `(G_load * (c² - s²) - 2 * B_load * c * s) * V_pk² / 2`, and evaluates explicitly at `(1, 0)` and `(0, 1)`.

**Physical & Engineering Implications**: **Single-Phase $100\%$ Double-Frequency ($2\omega$) Torque & DC-Bus Pulsation**: Formal baseline contrast showing that every single-phase AC circuit suffers unavoidable $100\%$ power pulsation at $100/120\,\mathrm{Hz}$ (dropping to zero twice every AC cycle), requiring bulky electrolytic DC-link capacitors in inverters and causing mechanical shaft vibration in single-phase motors.

### 44.49 `emergent_ferraris_tesla_constant_instantaneous_power` (`Lines 33283–33398`) — *Emergent Polyphase Clarke-Park & Synchronous Machine Theorem*

**Lean 4.15.0 Signature**:
```lean
theorem emergent_ferraris_tesla_constant_instantaneous_power
    {va vb vc ia ib ic V_pk G_load B_load : F}
    (hv0 : clarkeZero va vb vc = 0)
    (h_v_circle : sq (clarkeAlpha va vb vc) + 3 * sq (clarkeBetaScaled va vb vc) = sq V_pk)
    (hi0 : clarkeZero ia ib ic = 0)
    (hiA : clarkeAlpha ia ib ic =
             G_load * clarkeAlpha va vb vc - 3 * B_load * clarkeBetaScaled va vb vc)
    (hiB : clarkeBetaScaled ia ib ic =
             B_load * clarkeAlpha va vb vc + G_load * clarkeBetaScaled va vb vc) :
    sq (clarkeAlpha ia ib ic) + 3 * sq (clarkeBetaScaled ia ib ic) =
      (sq G_load + 3 * sq B_load) * sq V_pk ∧
    neutralCurrent ia ib ic = 0 ∧
    (sq va + sq vb) + sq vc = (3 / 2) * sq V_pk ∧
    (sq ia + sq ib) + sq ic = (3 / 2) * ((sq G_load + 3 * sq B_load) * sq V_pk) ∧
    (va * ia + vb * ib) + vc * ic = (3 / 2) * G_load * sq V_pk ∧
    clarkeBetaScaled va vb vc * clarkeAlpha ia ib ic -
      clarkeAlpha va vb vc * clarkeBetaScaled ia ib ic = -(B_load * sq V_pk)
```

**LaTeX Mathematical Statement**:
$$\begin{aligned} &\bigl(v_0 = 0 \;\wedge\; v_\alpha^2 + 3 v_{\beta,\mathrm{sc}}^2 = V_{\mathrm{pk}}^2 \;\wedge\; i_0 = 0 \;\wedge\; i_\alpha = G_{\mathrm{load}} v_\alpha - 3 B_{\mathrm{load}} v_{\beta,\mathrm{sc}} \;\wedge\; i_{\beta,\mathrm{sc}} = B_{\mathrm{load}} v_\alpha + G_{\mathrm{load}} v_{\beta,\mathrm{sc}}\bigr) \\ &\Longrightarrow\; i_\alpha^2 + 3 i_{\beta,\mathrm{sc}}^2 = (G_{\mathrm{load}}^2 + 3 B_{\mathrm{load}}^2)V_{\mathrm{pk}}^2 \;\wedge\; i_N = 0 \;\wedge\; v_a^2 + v_b^2 + v_c^2 = \frac{3}{2} V_{\mathrm{pk}}^2 \\ &\wedge\; \underbrace{v_a i_a + v_b i_b + v_c i_c = \frac{3}{2}\,G_{\mathrm{load}}\,V_{\mathrm{pk}}^2}_{\text{Zero } 2\omega \text{ Ripple!}} \;\wedge\; \underbrace{v_{\beta,\mathrm{sc}} i_\alpha - v_\alpha i_{\beta,\mathrm{sc}} = -B_{\mathrm{load}} V_{\mathrm{pk}}^2}_{\text{Constant Akagi Reactive Invariant}} \end{aligned}$$

**How It Is Proved**: Applies `m44_eisenstein_park_bilinear G_load (-B_load) vA vB vA vB` to prove current envelope invariance `(G_load² + 3 B_load²) * V_pk²`. Deduces `i_N = 0` from Theorem 44.5 and constant `va² + vb² + vc²` / `ia² + ib² + ic²` from Theorem 44.4. Expands `vA * iA + 3 * (vB * iB)` so the reactive cross-terms `-(3 * B_load) * (vA * vB)` and `+(3 * B_load) * (vA * vB)` cancel identically (`sub_add_cancel`), leaving `(3/2) * G_load * V_pk²`, and similarly cancels `G_load * (vA * vB)` in the Akagi skew cross-power.

**Physical & Engineering Implications**: **Galileo Ferraris & Nikola Tesla's 1888 Polyphase Power Miracle**: Proves over *any* `OrderedField F` that a balanced 3-phase AC system delivers **perfectly constant DC-like instantaneous total power** $\frac{3}{2} G_{\mathrm{load}} V_{\mathrm{pk}}^2$ at every instant in time—even when driving arbitrarily reactive inductive/capacitive loads ($B_{\mathrm{load}} \neq 0$)! This eliminates $2\omega$ shaft torque ripple in industrial motors/generators and drastically shrinks 3-phase inverter DC-link capacitance.

### 44.50 `emergent_rational_park_circle_parametrization` (`Lines 33445–33523`) — *Emergent Polyphase Clarke-Park & Synchronous Machine Theorem*

**Lean 4.15.0 Signature**:
```lean
theorem emergent_rational_park_circle_parametrization (t : F) :
    (0 : F) < parkDenom t ∧
    parkDenom t ≠ 0 ∧
    sq (parkCosR t) + 3 * sq (parkSinRScaled t) = 1 ∧
    (parkCosR (0 : F) = 1 ∧ parkSinRScaled (0 : F) = 0) ∧
    (parkCosR (1 : F) = -((1 : F) / 2) ∧ parkSinRScaled (1 : F) = (1 : F) / 2) ∧
    (parkCosR (-(1 : F)) = -((1 : F) / 2) ∧ parkSinRScaled (-(1 : F)) = -((1 : F) / 2))
```

**LaTeX Mathematical Statement**:
$$\begin{aligned} &\forall t \in F,\quad 0 < 1 + 3 t^2 \;\wedge\; c_r(t)^2 + 3\,s_r(t)^2 = 1 \\ &\wedge\; \bigl(c_r(0), s_r(0)\bigr) = (1, 0) \;\wedge\; \bigl(c_r(1), s_r(1)\bigr) = \left(-\frac{1}{2}, \frac{1}{2}\right) \;\wedge\; \bigl(c_r(-1), s_r(-1)\bigr) = \left(-\frac{1}{2}, -\frac{1}{2}\right) \end{aligned}$$

**How It Is Proved**: Proves `0 < 1 + 3 * t²` from `0 < 1` and `sq_nonneg t`. Proves the numerator identity `(1 - 3 t²)² + 3 (2 t)² = (1 + 3 t²)²` in one stroke by instantiating `m44_eisenstein_park_bilinear 1 (-t) 1 t 1 t`, then divides by `(1 + 3 t²)² ≠ 0` (`m44_sq_div`, `m44_div_self`). Evaluates `t = 0, 1, -1` explicitly using `1 + 3 = 4` (`m44_one_add_three`), `(1 - 3)/4 = -1/2`, and `2/4 = 1/2`.

**Physical & Engineering Implications**: **Exact Rational Stereographic Synthesis of the Three-Phase Rotor Circle**: Eliminates transcendental $\sin/\cos$ approximations and $\sqrt{3}$ irrationals completely: every rational $t \in \mathbb{Q}$ generates an exact point on the Clarke-Park rotor circle, and the three $120^\circ$ stator phase axes $\{0^\circ, +120^\circ, -120^\circ\}$ correspond to the simple integer parameters $t \in \{0, +1, -1\}$!

### 44.51 `emergent_ferraris_tesla_constructive_waveform_synthesis` (`Lines 33531–33574`) — *Emergent Polyphase Clarke-Park & Synchronous Machine Theorem*

**Lean 4.15.0 Signature**:
```lean
theorem emergent_ferraris_tesla_constructive_waveform_synthesis
    (V_pk G_load B_load t : F) :
    let vA := V_pk * parkCosR t
    let vB := V_pk * parkSinRScaled t
    let va := invClarkeA 0 vA
    let vb := invClarkeB 0 vA vB
    let vc := invClarkeC 0 vA vB
    let iA := G_load * vA - 3 * B_load * vB
    let iB := B_load * vA + G_load * vB
    let ia := invClarkeA 0 iA
    let ib := invClarkeB 0 iA iB
    let ic := invClarkeC 0 iA iB
    neutralCurrent va vb vc = 0 ∧
    neutralCurrent ia ib ic = 0 ∧
    (sq va + sq vb) + sq vc = (3 / 2) * sq V_pk ∧
    (va * ia + vb * ib) + vc * ic = (3 / 2) * G_load * sq V_pk
```

**LaTeX Mathematical Statement**:
$$\forall (V_{\mathrm{pk}}, G_{\mathrm{load}}, B_{\mathrm{load}}, t) \in F^4,\quad i_N(v_{abc}(t)) = 0 \;\wedge\; i_N(i_{abc}(t)) = 0 \;\wedge\; \sum_{\phi \in \{a,b,c\}} v_\phi(t)^2 = \frac{3}{2} V_{\mathrm{pk}}^2 \;\wedge\; \sum_{\phi \in \{a,b,c\}} v_\phi(t)\,i_\phi(t) = \frac{3}{2}\,G_{\mathrm{load}}\,V_{\mathrm{pk}}^2$$

**How It Is Proved**: Combines `emergent_rational_clarke_inverse_bijection 0 vA vB` (Theorem 44.2) with `emergent_rational_park_circle_parametrization t` (Theorem 44.8) to verify `sq (clarkeAlpha va vb vc) + 3 * sq (clarkeBetaScaled va vb vc) = sq V_pk`, then invokes `emergent_ferraris_tesla_constant_instantaneous_power` (Theorem 44.7) to certify non-vacuous constructive existence over every `OrderedField F`.

**Physical & Engineering Implications**: **Constructive Rational 3-Phase Signal Generator**: Guarantees that Theorem 44.7 is non-vacuously inhabited over every ordered field—including $\mathbb{Q}$—providing an exact bit-reproducible rational waveform generator for hardware-in-the-loop (HIL) grid and inverter verification without floating-point drift.

### 44.52 `emergent_park_dq_power_invariance` (`Lines 33591–33667`) — *Emergent Polyphase Clarke-Park & Synchronous Machine Theorem*

**Lean 4.15.0 Signature**:
```lean
theorem emergent_park_dq_power_invariance
    {cr sr : F} (v_alpha v_beta_scaled i_alpha i_beta_scaled : F)
    (h_circle : sq cr + 3 * sq sr = 1) :
    let vd := parkD cr sr v_alpha v_beta_scaled
    let vq_scaled := parkQScaled cr sr v_alpha v_beta_scaled
    let id := parkD cr sr i_alpha i_beta_scaled
    let iq_scaled := parkQScaled cr sr i_alpha i_beta_scaled
    invParkAlpha cr sr vd vq_scaled = v_alpha ∧
    invParkBetaScaled cr sr vd vq_scaled = v_beta_scaled ∧
    v_alpha * i_alpha + 3 * (v_beta_scaled * i_beta_scaled) =
      vd * id + 3 * (vq_scaled * iq_scaled) ∧
    sq vd + 3 * sq vq_scaled = sq v_alpha + 3 * sq v_beta_scaled ∧
    v_beta_scaled * i_alpha - v_alpha * i_beta_scaled =
      vq_scaled * id - vd * iq_scaled
```

**LaTeX Mathematical Statement**:
$$\begin{aligned} c_r^2 + 3 s_r^2 = 1 \;\Longrightarrow\;& \mathrm{invPark}(c_r, s_r, v_d, v_{q,\mathrm{sc}}) = (v_\alpha, v_{\beta,\mathrm{sc}}) \;\wedge\; v_\alpha i_\alpha + 3 v_{\beta,\mathrm{sc}} i_{\beta,\mathrm{sc}} = v_d i_d + 3 v_{q,\mathrm{sc}} i_{q,\mathrm{sc}} \\ &\wedge\; v_d^2 + 3 v_{q,\mathrm{sc}}^2 = v_\alpha^2 + 3 v_{\beta,\mathrm{sc}}^2 \;\wedge\; v_{\beta,\mathrm{sc}} i_\alpha - v_\alpha i_{\beta,\mathrm{sc}} = v_{q,\mathrm{sc}} i_d - v_d i_{q,\mathrm{sc}} \end{aligned}$$

**How It Is Proved**: Proves inverse reconstruction by expanding `cr * vd - 3 * sr * vq_scaled` and `sr * vd + cr * vq_scaled`, cancelling `±3 * cr * sr` cross-terms, and applying `cr² + 3 sr² = 1`. Proves bilinear real-power invariance and quadratic norm invariance directly from `m44_eisenstein_park_bilinear` with `h_circle`, and skew reactive-power invariance directly from `m44_eisenstein_park_skew` with `h_circle`.

**Physical & Engineering Implications**: **Exact $\sqrt{3}$-Free Synchronous Park Rotation Isometry**: Certifies that transforming stationary $(\alpha, \beta)$ AC waveforms into synchronous rotating $(d, q)$ DC control coordinates preserves real power, $L^2$ current/voltage norm, and reactive cross-power **with zero trigonometric or rounding discrepancy**.

### 44.53 `emergent_full_clarke_park_abc_to_dq0_power_invariance` (`Lines 33677–33701`) — *Emergent Polyphase Clarke-Park & Synchronous Machine Theorem*

**Lean 4.15.0 Signature**:
```lean
theorem emergent_full_clarke_park_abc_to_dq0_power_invariance
    {cr sr : F} (va vb vc ia ib ic : F)
    (h_circle : sq cr + 3 * sq sr = 1) :
    let v0 := clarkeZero va vb vc
    let i0 := clarkeZero ia ib ic
    let vd := parkD cr sr (clarkeAlpha va vb vc) (clarkeBetaScaled va vb vc)
    let vq_scaled := parkQScaled cr sr (clarkeAlpha va vb vc) (clarkeBetaScaled va vb vc)
    let id := parkD cr sr (clarkeAlpha ia ib ic) (clarkeBetaScaled ia ib ic)
    let iq_scaled := parkQScaled cr sr (clarkeAlpha ia ib ic) (clarkeBetaScaled ia ib ic)
    (va * ia + vb * ib) + vc * ic =
      3 * (v0 * i0) + (3 / 2) * (vd * id + 3 * (vq_scaled * iq_scaled)) ∧
    (sq ia + sq ib) + sq ic =
      3 * sq i0 + (3 / 2) * (sq id + 3 * sq iq_scaled)
```

**LaTeX Mathematical Statement**:
$$\begin{aligned} c_r^2 + 3 s_r^2 = 1 \;\Longrightarrow\;& (v_a i_a + v_b i_b) + v_c i_c \;=\; 3\,(v_0 i_0) + \frac{3}{2}\bigl(v_d i_d + 3\,(v_{q,\mathrm{sc}} i_{q,\mathrm{sc}})\bigr) \\ &\wedge\; (i_a^2 + i_b^2) + i_c^2 \;=\; 3\,i_0^2 + \frac{3}{2}\bigl(i_d^2 + 3\,i_{q,\mathrm{sc}}^2\bigr) \end{aligned}$$

**How It Is Proved**: Composes `emergent_rational_clarke_power_invariance` (Theorem 44.3) and `emergent_rational_clarke_norm_invariance` (Theorem 44.4) directly with `emergent_park_dq_power_invariance` (Theorem 44.10).

**Physical & Engineering Implications**: **Master End-to-End `abc -> dq0` Power & Copper-Loss Bridge**: Foundation of Field-Oriented Control (FOC) for electric vehicle traction inverters and grid-tied converters, bridging physical 3-phase terminal power and stator $I^2 R_s$ copper losses directly to $(i_0, i_d, i_{q,\mathrm{sc}})$.

### 44.54 `emergent_park_120deg_rational_cyclic_phase_shift` (`Lines 33710–33815`) — *Emergent Polyphase Clarke-Park & Synchronous Machine Theorem*

**Lean 4.15.0 Signature**:
```lean
theorem emergent_park_120deg_rational_cyclic_phase_shift (xa xb xc : F) :
    clarkeZero xb xc xa = clarkeZero xa xb xc ∧
    clarkeAlpha xb xc xa =
      parkD (parkCosR (1 : F)) (parkSinRScaled (1 : F))
        (clarkeAlpha xa xb xc) (clarkeBetaScaled xa xb xc) ∧
    clarkeBetaScaled xb xc xa =
      parkQScaled (parkCosR (1 : F)) (parkSinRScaled (1 : F))
        (clarkeAlpha xa xb xc) (clarkeBetaScaled xa xb xc)
```

**LaTeX Mathematical Statement**:
$$\begin{aligned} &\mathrm{clarkeZero}(x_b, x_c, x_a) \;=\; \mathrm{clarkeZero}(x_a, x_b, x_c) \\ &\wedge\; \mathrm{clarkeAlpha}(x_b, x_c, x_a) \;=\; \mathrm{parkD}\!\bigl(c_r(1), s_r(1), x_\alpha, x_{\beta,\mathrm{sc}}\bigr) \\ &\wedge\; \mathrm{clarkeBetaScaled}(x_b, x_c, x_a) \;=\; \mathrm{parkQScaled}\!\bigl(c_r(1), s_r(1), x_\alpha, x_{\beta,\mathrm{sc}}\bigr) \end{aligned}$$

**How It Is Proved**: Substitutes `(parkCosR 1, parkSinRScaled 1) = (-1/2, 1/2)` from Theorem 44.8, clears denominators `2 ≠ 0` and `3 ≠ 0` via `eq_of_mul_right_cancel`, and verifies by exact integer/field ring rearrangements that `-(2 xa - xb - xc) + 3 (xb - xc) = 2 (2 xb - xc - xa)` and `-(2 xa - xb - xc) - (xb - xc) = 2 (xc - xa)`.

**Physical & Engineering Implications**: **Rational $C_3$ ($120^\circ$) Stator Symmetry Theorem**: Whereas standard $(\cos 120^\circ, \sin 120^\circ) = (-1/2, \sqrt{3}/2)$ cannot even be represented over $\mathbb{Q}$, the $\sqrt{3}$-free Park operator at rational $t = 1$ realizes the **exact cyclic phase permutation** $(x_a, x_b, x_c) \mapsto (x_b, x_c, x_a)$ over *every* `OrderedField F`!

### 44.55 `m44_sync_motional_back_emf_balance` (`Lines 33894–33941`) — *Foundational Eisenstein-Park / OrderedField Helper*

**Lean 4.15.0 Signature**:
```lean
theorem m44_sync_motional_back_emf_balance
    (k_pole omega_bar psi_pm L_d L_q id_bar iq_sc_bar : F) :
    ((3 : F) / 2) * (((3 * (k_pole * omega_bar)) * (L_q * iq_sc_bar)) * id_bar) +
      (((3 : F) / 2) * 3) * ((-((k_pole * omega_bar) * (L_d * id_bar + psi_pm))) * iq_sc_bar) =
    -(syncAirGapTorque k_pole psi_pm L_d L_q id_bar iq_sc_bar * omega_bar)
```

**LaTeX Mathematical Statement**:
$$\frac{3}{2}\Bigl(3 k_{\mathrm{pole}}\bar{\omega}\,L_q \bar{i}_{q,\mathrm{sc}}\Bigr)\bar{i}_d + \frac{9}{2}\Bigl(-k_{\mathrm{pole}}\bar{\omega}\,(L_d \bar{i}_d + \psi_{\mathrm{pm}})\Bigr)\bar{i}_{q,\mathrm{sc}} \;=\; -\,\tau_{\mathrm{em}}\,\bar{\omega}$$

**How It Is Proved**: Defines `K := ((9 / 2) * k_pole) * omega_bar` using `m44_three_halves_mul_three`, simplifies the $d$-axis speed-EMF power to `+K * (L_q * (id_bar * iq_sc_bar))` and the $q$-axis speed-EMF power to `-K * (psi_pm * iq_sc_bar + L_d * (id_bar * iq_sc_bar))`, and combines them to match `-(syncAirGapTorque ... * omega_bar)`.

**Physical & Engineering Implications**: **Lossless Gyroscopic Air-Gap Power Conversion**: Proves that the nonlinear speed-coupled cross-axis back-EMF terms $+3 k_{\mathrm{pole}}\omega L_q i_{q,\mathrm{sc}}$ (on the $d$-axis) and $-k_{\mathrm{pole}}\omega(L_d i_d + \psi_{\mathrm{pm}})$ (on the $q$-axis) neither create nor destroy energy—their net electrical power absorption equals the **exact mechanical air-gap shaft power** $\tau_{\mathrm{em}} \bar{\omega}$!

### 44.56 `emergent_three_phase_synchronous_machine_conservation` (`Lines 33951–34097`) — *Emergent Polyphase Clarke-Park & Synchronous Machine Theorem*

**Lean 4.15.0 Signature**:
```lean
theorem emergent_three_phase_synchronous_machine_conservation
    (S : ThreePhaseSyncMachineStep F) :
    let dE_mag_dq :=
      syncMagEnergyDQ0 S.L_0 S.L_d S.L_q S.i0_1 S.id_1 S.iq_sc_1 -
      syncMagEnergyDQ0 S.L_0 S.L_d S.L_q S.i0_0 S.id_0 S.iq_sc_0
    let dE_rotor_kin :=
      syncRotorKinEnergy S.J_rot S.omega_1 - syncRotorKinEnergy S.J_rot S.omega_0
    let Q_stator_copper :=
      S.dt * (S.R_s * ((sq S.ia_bar + sq S.ib_bar) + sq S.ic_bar))
    let Q_rotor_windage :=
      S.dt * (S.B_wind * sq S.omega_bar)
    let W_3phase_elec :=
      S.dt * ((S.va_bar * S.ia_bar + S.vb_bar * S.ib_bar) + S.vc_bar * S.ic_bar)
    let W_shaft :=
      S.dt * (S.tau_shaft * S.omega_bar)
    let tau_em :=
      syncAirGapTorque S.k_pole S.psi_pm S.L_d S.L_q
        (parkD S.cr S.sr (clarkeAlpha S.ia_bar S.ib_bar S.ic_bar)
           (clarkeBetaScaled S.ia_bar S.ib_bar S.ic_bar))
        (parkQScaled S.cr S.sr (clarkeAlpha S.ia_bar S.ib_bar S.ic_bar)
           (clarkeBetaScaled S.ia_bar S.ib_bar S.ic_bar))
    dE_mag_dq + Q_stator_copper = W_3phase_elec - S.dt * (tau_em * S.omega_bar) ∧
    dE_rotor_kin + Q_rotor_windage = S.dt * (tau_em * S.omega_bar) + W_shaft ∧
    dE_mag_dq + dE_rotor_kin + Q_stator_copper + Q_rotor_windage = W_3phase_elec + W_shaft
```

**LaTeX Mathematical Statement**:
$$\begin{aligned} &\Delta E_{\mathrm{mag},dq0} + Q_{\mathrm{stator,Cu}} \;=\; W_{3\phi,\mathrm{elec}} - \Delta t\,(\tau_{\mathrm{em}}\,\bar{\omega}) \\ &\wedge\; \Delta E_{\mathrm{rotor,kin}} + Q_{\mathrm{rotor,wind}} \;=\; \Delta t\,(\tau_{\mathrm{em}}\,\bar{\omega}) + W_{\mathrm{shaft}} \\ &\wedge\; \Delta E_{\mathrm{mag},dq0} + \Delta E_{\mathrm{rotor,kin}} + Q_{\mathrm{stator,Cu}} + Q_{\mathrm{rotor,wind}} \;=\; W_{3\phi,\mathrm{elec}} + W_{\mathrm{shaft}} \end{aligned}$$

**How It Is Proved**: Applies `m44_weighted_ind_axis_step` with weights `k = 3`, `k = 3/2`, and `k = 9/2` to the `(0, d, q)` stator equations, converts `(0, d, q)` electrical input work and copper losses back to physical `(a, b, c)` stator terminals via `emergent_full_clarke_park_abc_to_dq0_power_invariance` (`S.h_circle`), collapses motional back-EMF powers into `-dt * (tau_em * omega_bar)` via `m44_sync_motional_back_emf_balance`, applies `m44_weighted_ind_axis_step` (`k = 1`) to the mechanical rotor shaft, and cancels `±dt * (tau_em * omega_bar)` via `sub_add_cancel`.

**Physical & Engineering Implications**: **Exact First-Law Conservation of Salient-Pole PMSM & SynRM Motors/Generators**: Proves unconditionally—over any `OrderedField F`, without $\sqrt{3}$ or infinitesimal $\mathrm{d}t \to 0$ limits—that Implicit-Midpoint discretization of a full 3-phase salient-pole synchronous machine conserves total magnetic + mechanical kinetic + thermal dissipated energy to zero truncation error!

### 44.57 `emergent_synchronous_machine_passive_decay` (`Lines 34108–34169`) — *Emergent Polyphase Clarke-Park & Synchronous Machine Theorem*

**Lean 4.15.0 Signature**:
```lean
theorem emergent_synchronous_machine_passive_decay
    (S : ThreePhaseSyncMachineStep F)
    (hva : S.va_bar = 0) (hvb : S.vb_bar = 0) (hvc : S.vc_bar = 0)
    (htau : S.tau_shaft = 0)
    (hdt : (0 : F) ≤ S.dt) (hRs : (0 : F) ≤ S.R_s) (hBw : (0 : F) ≤ S.B_wind) :
    let E0 := syncMagEnergyDQ0 S.L_0 S.L_d S.L_q S.i0_0 S.id_0 S.iq_sc_0 +
              syncRotorKinEnergy S.J_rot S.omega_0
    let E1 := syncMagEnergyDQ0 S.L_0 S.L_d S.L_q S.i0_1 S.id_1 S.iq_sc_1 +
              syncRotorKinEnergy S.J_rot S.omega_1
    E1 ≤ E0 ∧
    ((0 : F) < S.dt →
      (((0 : F) < S.R_s ∧ S.ia_bar ≠ 0) ∨ ((0 : F) < S.B_wind ∧ S.omega_bar ≠ 0)) →
      E1 < E0)
```

**LaTeX Mathematical Statement**:
$$\begin{aligned} &(\bar{v}_a = \bar{v}_b = \bar{v}_c = 0 \;\wedge\; \tau_{\mathrm{shaft}} = 0) \;\Longrightarrow\; E_{\mathrm{total},1} \le E_{\mathrm{total},0} \\ &\wedge\; \Bigl(\Delta t > 0 \;\wedge\; \bigl((R_s > 0 \wedge \bar{i}_a \neq 0) \lor (B_{\mathrm{wind}} > 0 \wedge \bar{\omega} \neq 0)\bigr) \;\Longrightarrow\; E_{\mathrm{total},1} < E_{\mathrm{total},0}\Bigr) \end{aligned}$$

**How It Is Proved**: Substitutes `va_bar = vb_bar = vc_bar = 0` and `tau_shaft = 0` into Theorem 44.13 (`emergent_three_phase_synchronous_machine_conservation`) so `W_3phase_elec + W_shaft = 0`, rearranges `E0 - E1 = Q_cu + Q_wi`, proves `0 ≤ Q_cu + Q_wi` from `sq_nonneg`, and proves strict positivity `E1 < E0` via `sq_pos_of_ne_zero` whenever `ia_bar ≠ 0` (with `R_s > 0`) or `omega_bar ≠ 0` (with `B_wind > 0`).

**Physical & Engineering Implications**: **Shorted-Stator Emergency Dynamic-Braking Lyapunov Stability**: Certifies that an automotive EV traction PMSM entering active three-phase symmetrical short-circuit fault protection (`ASC` mode, $v_a = v_b = v_c = 0$) acts as a strictly passive Lyapunov system whose combined magnetic and mechanical kinetic energy monotonically decays.

### 44.58 `emergent_pure_reluctance_motor_torque` (`Lines 34177–34198`) — *Emergent Polyphase Clarke-Park & Synchronous Machine Theorem*

**Lean 4.15.0 Signature**:
```lean
theorem emergent_pure_reluctance_motor_torque
    (k_pole L_d L_q id_bar iq_sc_bar : F) :
    syncAirGapTorque k_pole 0 L_d L_q id_bar iq_sc_bar =
      (((3 * 3) / 2) * k_pole) * ((L_d - L_q) * (id_bar * iq_sc_bar)) ∧
    (L_d = L_q → syncAirGapTorque k_pole 0 L_d L_q id_bar iq_sc_bar = 0) ∧
    ((0 : F) < k_pole → L_q < L_d → (0 : F) < id_bar * iq_sc_bar →
      (0 : F) < syncAirGapTorque k_pole 0 L_d L_q id_bar iq_sc_bar)
```

**LaTeX Mathematical Statement**:
$$\begin{aligned} &\tau_{\mathrm{em}}\big|_{\psi_{\mathrm{pm}}=0} \;=\; \left(\frac{9}{2}\,k_{\mathrm{pole}}\right)(L_d - L_q)(\bar{i}_d\,\bar{i}_{q,\mathrm{sc}}) \\ &\wedge\; \bigl(L_d = L_q \Rightarrow \tau_{\mathrm{em}}\big|_{\psi_{\mathrm{pm}}=0} = 0\bigr) \;\wedge\; \bigl(k_{\mathrm{pole}} > 0 \;\wedge\; L_q < L_d \;\wedge\; \bar{i}_d\,\bar{i}_{q,\mathrm{sc}} > 0 \;\Longrightarrow\; \tau_{\mathrm{em}}\big|_{\psi_{\mathrm{pm}}=0} > 0\bigr) \end{aligned}$$

**How It Is Proved**: Unfolds `syncAirGapTorque` at `psi_pm = 0` (`zero_mul`, `zero_add`), verifies vanishing at `L_d = L_q` via `sub_self`, and proves strict positivity for `0 < k_pole`, `L_q < L_d` (`sub_pos_of_lt`), and `0 < id_bar * iq_sc_bar` using `OrderedField.mul_pos`.

**Physical & Engineering Implications**: **Rare-Earth-Free Synchronous Reluctance Motor (`SynRM`) Torque Law**: Formally proves how modern rare-earth-magnet-free EV and industrial SynRM motors generate strictly positive propulsion torque purely from rotor magnetic saliency ($L_d > L_q$) when excited along the $45^\circ$ Maximum-Torque-Per-Ampere (`MTPA`, $\bar{i}_d \bar{i}_{q,\mathrm{sc}} > 0$) quadrant, while cylindrical non-salient rotors ($L_d = L_q$) produce zero reluctance torque.

### 44.59 `emergent_synchronous_machine_trajectory_conservation` (`Lines 34208–34249`) — *Emergent Polyphase Clarke-Park & Synchronous Machine Theorem*

**Lean 4.15.0 Signature**:
```lean
theorem emergent_synchronous_machine_trajectory_conservation
    (K : Nat) (L_0 L_d L_q J_rot : F)
    (S : Nat → ThreePhaseSyncMachineStep F)
    (h_params : ∀ k : Nat,
      (S k).L_0 = L_0 ∧ (S k).L_d = L_d ∧ (S k).L_q = L_q ∧ (S k).J_rot = J_rot)
    (h_handoff : ∀ k : Nat,
      (S (k + 1)).i0_0 = (S k).i0_1 ∧
      (S (k + 1)).id_0 = (S k).id_1 ∧
      (S (k + 1)).iq_sc_0 = (S k).iq_sc_1 ∧
      (S (k + 1)).omega_0 = (S k).omega_1) :
    let U := fun k : Nat =>
      syncMagEnergyDQ0 L_0 L_d L_q (S k).i0_0 (S k).id_0 (S k).iq_sc_0 +
      syncRotorKinEnergy J_rot (S k).omega_0
    let dJ := fun k : Nat =>
      (S k).dt * ((S k).R_s * ((sq (S k).ia_bar + sq (S k).ib_bar) + sq (S k).ic_bar)) +
      (S k).dt * ((S k).B_wind * sq (S k).omega_bar)
    let dW := fun k : Nat =>
      (S k).dt * (((S k).va_bar * (S k).ia_bar + (S k).vb_bar * (S k).ib_bar) +
                  (S k).vc_bar * (S k).ic_bar) +
      (S k).dt * ((S k).tau_shaft * (S k).omega_bar)
    (U K - U 0) + cumTrajectorySum dJ K = cumTrajectorySum dW K
```

**LaTeX Mathematical Statement**:
$$\forall K \in \mathbb{N},\quad \bigl(E_{\mathrm{total}}(K) - E_{\mathrm{total}}(0)\bigr) + \sum_{k=0}^{K-1} \bigl(Q_{\mathrm{Cu},k} + Q_{\mathrm{wind},k}\bigr) \;=\; \sum_{k=0}^{K-1} \bigl(W_{3\phi,k} + W_{\mathrm{shaft},k}\bigr)$$

**How It Is Proved**: Delegates to the global telescoping engine `simulator_trajectory_conservation K U dJ dW`, verifying on each step `k` via continuous state handoff `h_handoff`, constant parameters `h_params`, and Theorem 44.13 (`emergent_three_phase_synchronous_machine_conservation (S k)`) that `(U (k + 1) - U k) + dJ k = dW k`—even as the rotor electrical angle `(cr k, sr k)` varies arbitrarily on `cr² + 3 sr² = 1` and time steps `dt k` adapt dynamically!

**Physical & Engineering Implications**: **Multi-Step Variable-Speed Rotating-Field Trajectory Conservation**: Certifies zero cumulative energy drift across arbitrarily long $K$-step variable-$\Delta t$ dynamic drive cycles (acceleration, regenerative braking, and field weakening) of a 3-phase PMSM/SynRM drive.