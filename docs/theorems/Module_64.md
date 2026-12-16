# Module 64: Shattering the `300 K` Room-Temperature `k_B T_amb` Thermal Noise Floor on a Warm Workbench via Lossless Wave-Port / Capacitive-Feedback Cold Damping (`Init`-Only, Zero `Classical.choice`)

> **Module Navigation**: [← Previous Module: Module 63 — 8–13 μm Cold-Sky Nighttime Thermoelectric & Thermoradiative Engines (`Module_63_Cold_Sky_Nighttime_Power_Engines.md`)](Module_63_Cold_Sky_Nighttime_Power_Engines.md) · [Theorem Encyclopedia Index (`THEOREM_ENCYCLOPEDIA_INDEX.md`)](../THEOREM_ENCYCLOPEDIA_INDEX.md) · [Next Module: Module 65 — Switch-Free & Tapered Guillemin LC Tsunami-Whip Voltage Boost (`Module_65_Tapered_LC_Tsunami_Voltage_Boost.md`) →](Module_65_Tapered_LC_Tsunami_Voltage_Boost.md)

## Visual Proof & Implication Series (Module 64)

### 1. Labeled Educational Infographic — Shattering Classical Circuit No-Go Barriers Part A: PISI Direct Antenna Modulation, Magnet-Free CMOS Circulators, Cold-Sky Nighttime Engines, Room-Temp Cold Damping, LC Tsunami Boost & PT-Symmetric WPT (Modules 61–66)
![Module 64 Educational Infographic](../../graphics/infographic_14_impossible_breakthroughs_m61_m66.jpg)

### 2. Three-Panel Quantitative Step-by-Step Proof & Implication Storyboard
![Module 64 3-Panel Visual Proof Storyboard](../../graphics/proof_series_m64.png)

### 3. Physical Domain & Hardware Architecture Plate
![Module 64 Physical Architecture Plate](../../graphics/m64_room_temp_cold_damping_hero.jpg)

> **Lean 4.15.0 Module Source**: [`lean/axiomatic_circuits.lean` (Lines `59334–61049`)](../../lean/axiomatic_circuits.lean) (1,715 lines, **58 machine-verified theorems**, `0 sorryAx`, `0 Classical.choice`)

- **Source File**: `axiomatic_circuits.lean` (Lines `59334–61049`; `#print axioms` machine audit Lines `95435–95492`; module slice `module_64.lean`)
- **Namespace / Section**: `AxiomaticCircuits` / `section SubThermalNoiseParametricColdDampingCoolingModule`
- **Ordered-Field Foundation**: Stock Lean `4.15.0` `Init` core over `variable {F : Type u} [OrderedField F]` (zero `Mathlib`, zero `Classical.choice`, zero `sorry`, zero custom `axiom`)
- **Declarations**: `1` structure(s), `5` definition(s) (`def`), and **`58` machine-verified theorems** (`46` algebraic/structural lemmas + `12` flagship physical breakthrough theorems — **100% documented below**)

## 1. Big Picture, Classical "Impossible" Barrier & Physical Breakthrough Walkthrough

Precision sensors, electrometers, AFM cantilevers, MEMS accelerometers, and RF front-end tanks operating on a **$300\text{ K}$ room-temperature workbench** face a notorious precision-vs.-speed dilemma. Leaving a high-$Q$ sensor lightly damped causes long ringing tails ($G_{\mathrm{warm}}$ small), yet adding *any* passive room-temperature damping resistor $G_{\mathrm{damp}} > 0$ injects correlated Johnson–Nyquist current fluctuations $\mathbb{E}[i_{N,\mathrm{damp}}^2] = 2 G_{\mathrm{damp}} k_B T_{\mathrm{amb}} / \Delta t$, locking steady-state mode energy identically at the **room-temperature equipartition floor $E_{\mathrm{steady}} = \frac{1}{2} k_B T_{\mathrm{amb}}$** ($\mathrm{Var}(v) = k_B T_{\mathrm{amb}} / C$) while degrading force/current SNR!

**Module 64 shatters the $300\text{ K}$ $\frac{1}{2} k_B T_{\mathrm{amb}}$ thermal noise floor directly on a warm workbench—without immersing the sensor in liquid helium—via Lossless Wave-Port Radiative Cold Damping and Capacitive-Feedback Electronic Cold Damping, formalized with zero measure-theory axioms and zero $\Delta t$-discretization error:**

1. **Constructive Finite-Ensemble Probability, 4-Point Rademacher Realization & Exact Zero-$\Delta t$-Error FDT Cancellation (`Theorems 64.1–64.4`)**: Builds a constructive finite probability ensemble `m64_EnsembleSpace` over `Fin Omega` (with an explicit 4-point orthogonal Rademacher Nyquist witness `Fin 4`, $p(s) = 1/4$) and proves from raw implicit-midpoint KCL that the Cayley contraction factor $\rho = \frac{2C - \Delta t G_{\mathrm{tot}}}{2C + \Delta t G_{\mathrm{tot}}}$ ($0 \le \rho^2 < 1$ for *all* $\Delta t > 0$) cancels step size $\Delta t$ **identically**:
   $$E_{k+1} = \rho^2 E_k + (1 - \rho^2) E_{\mathrm{cold,eq}}, \qquad E_{\mathrm{cold,eq}} = \frac{G_{\mathrm{warm}} k_B T_{\mathrm{amb}} + G_{\mathrm{cold}} k_B T_{\mathrm{cold}}}{2(G_{\mathrm{warm}} + G_{\mathrm{cold}})}$$
   proving both the **Passive Warm-Resistor Trap** ($T_{\mathrm{cold}} = T_{\mathrm{amb}} \implies E_{\mathrm{steady}} = \frac{1}{2} k_B T_{\mathrm{amb}}$ independent of $G_{\mathrm{damp}}, C, \Delta t$) and exact dual-bath evolution!
2. **Simultaneous Bandwidth Widening, Arbitrary Cryogenic Cooling Toward $0\text{ K}$ & $K$-Step Geometric Convergence (`Theorems 64.5–64.7`)**: Coupling any cold-damping conductance $G_{\mathrm{cold}} > 0$ with $0 \le k_B T_{\mathrm{cold}} < k_B T_{\mathrm{amb}}$ widens bandwidth ($G_{\mathrm{warm}} < G_{\mathrm{warm}} + G_{\mathrm{cold}}$) *while simultaneously cooling mode energy strictly below room-temperature equipartition*:
   $$\frac{1}{2} k_B T_{\mathrm{amb}} - E_{\mathrm{cold,eq}} = \frac{G_{\mathrm{cold}}(k_B T_{\mathrm{amb}} - k_B T_{\mathrm{cold}})}{2(G_{\mathrm{warm}} + G_{\mathrm{cold}})} > 0$$
   approaching arbitrarily close to $0\text{ K}$ ($E_0(G_{\mathrm{cold}}) < E_{\mathrm{target}}$ for $G_{\mathrm{cold}} > \frac{G_{\mathrm{warm}}(k_B T_{\mathrm{amb}} - 2 E_{\mathrm{target}})}{2 E_{\mathrm{target}}}$) and shattering $\frac{1}{2} k_B T_{\mathrm{amb}}$ monotonically from the very first step $K + 1 \ge 1$!
3. **Two Concrete $300\text{ K}$ Hardware Realizations & Full Intrinsic SNR Preservation (`Theorems 64.8–64.10`)**:
   - **Wave-Port / Circulator Radiative Cold Damper (`Theorem 64.8`)**: Terminating the sensor through a lossless transmission line / CMOS circulator (`Module 62`) of admittance $Y_0 > G_{\mathrm{warm}}$ facing a cold sky-horn (`Module 63`) or quiet load synthesizes $G_{\mathrm{cold}} = Y_0$, shattering *half* the room-temperature noise floor ($E_{\mathrm{wave,0}} < \frac{1}{4} k_B T_{\mathrm{amb}}$) while more than doubling bandwidth!
   - **Benchtop Capacitive-Feedback Active Cold Damper (`Theorems 64.9–64.10`)**: An inverting LNA ($v_{\mathrm{amp}} = -A_v v$) driving feedback transconductance $G_{\mathrm{fb}}$ across Miller capacitor $C_{\mathrm{fb}}$ synthesizes resistor-free damping $G_{\mathrm{act}} = A_v G_{\mathrm{fb}}$ at effective noise temperature $k_B T_{\mathrm{eff,fb}} = \frac{1}{2} G_{\mathrm{act}} S_{e_n} < k_B T_{\mathrm{amb}}$, strictly beating bandwidth-matched passive damping SNR and preserving **$100\%$ of undamped intrinsic sensor SNR** in the low-noise limit!
4. **Why Maxwell's Demon Is Defeated — Exact Clausius Second-Law Heat-Export & LNA DC-Bias Closure (`Theorems 64.11–64.12`)**: Proves that sub-$300\text{ K}$ mode cooling continuously extracts stochastic fluctuation power $P_{\mathrm{export}} > 0$ from the warm bath into the cold port, producing strictly positive universe entropy $\Delta S_{\mathrm{univ}} = \frac{2 G_{\mathrm{warm}} G_{\mathrm{cold}}}{G_{\mathrm{tot}}^2} \frac{(k_B T_{\mathrm{amb}} - k_B T_{\mathrm{cold}})^2}{k_B T_{\mathrm{amb}} \cdot k_B T_{\mathrm{cold}}} > 0$ (and $\Delta S_{\mathrm{room}} = \Delta t P_{\mathrm{dc,bias}} / (k_B T_{\mathrm{amb}}) > 0$ when powered by an all-$300\text{ K}$ LNA!).

## 2. Circuit Architecture & Proof Dependency Mermaid Schematic

```mermaid
flowchart LR
  SENS["300 K Sensor Tank (C_s > 0, Intrinsic Loss G_warm at k_B*T_amb, Nyquist i_N_warm)"] --> NODE["Cold-Damped Node: G_tot = G_warm + G_cold > G_warm (Wider Bandwidth!)"]
  NODE --> WAVE["Realization A: Lossless Wave-Port / Circulator Y_0 -> Remote Cold Sky / Quiet Load (k_B*T_rad < k_B*T_amb)"]
  NODE --> LNA["Realization B: 300 K Inverting LNA (-A_v) + Transconductance G_fb -> G_act = A_v*G_fb, k_B*T_eff = G_act*S_en/2"]
  WAVE --> COOL["Cryogenic Mode Energy: E_cold_eq < k_B*T_amb / 2 (Arbitrarily Close to 0 K, 100% Intrinsic SNR!)"]
  LNA --> COOL
  COOL --> SEC["Clausius 2nd-Law Closure: P_export > 0 & dS_univ > 0 / dS_room = dt * P_dc_bias / (k_B*T_amb) > 0"]
```

## 3. Three-Panel Visual Proof & Hardware Implication Storyboard Walkthrough

- **Panel (a) — The $300\text{ K}$ Passive Damping Equipartition Trap (`Theorem 64.1`)**: Damping a sensor with any $300\text{ K}$ physical resistor $G_{\mathrm{damp}} > 0$ speeds settling ($G_{\mathrm{tot}} = G_{\mathrm{warm}} + G_{\mathrm{damp}}$) but injects matching $300\text{ K}$ Nyquist noise, pinning mode energy at $\frac{1}{2} k_B T_{\mathrm{amb}}$ and degrading force/current SNR by $(G_{\mathrm{warm}} + G_{\mathrm{damp}})/G_{\mathrm{warm}}$.
- **Panel (b) — Zero-$\Delta t$-Error Implicit-Midpoint Cold Damping & Hardware Realizations (`Theorems 64.2–64.10`)**: Coupling a noiseless/cold wave-port $Y_0$ or active capacitive-feedback loop $G_{\mathrm{act}} = A_v G_{\mathrm{fb}}$ contracts energy geometrically at rate $\rho^2 < 1$ to $E_{\mathrm{cold,eq}} < \frac{1}{2} k_B T_{\mathrm{amb}}$, cutting variance toward $0\text{ K}$ while preserving $100\%$ of undamped intrinsic SNR.
- **Panel (c) — Stochastic Heat-Flux Export & Clausius Second-Law Compliance (`Theorems 64.11–64.12`)**: The cooled sensor node acts as a stochastic conduit pumping fluctuation power $P_{\mathrm{export}} > 0$ out of $G_{\mathrm{warm}}$, yielding $\Delta S_{\mathrm{univ}} \propto (T_{\mathrm{amb}} - T_{\mathrm{cold}})^2 > 0$ for radiative sinks and $\Delta S_{\mathrm{room}} = \Delta t P_{\mathrm{dc,bias}} / (k_B T_{\mathrm{amb}}) > 0$ on an isothermal $300\text{ K}$ bench.

## 4. Physical Structures & State-Space Definitions (`6` Declarations)

### 4.1 `m64_EnsembleSpace` (`structure`, Lines `59344–59347`)

```lean
structure m64_EnsembleSpace (F : Type u) [OrderedField F] (Omega : Nat) where
  p       : Fin Omega → F
  nonneg  : ∀ s : Fin Omega, (0 : F) ≤ p s
  sum_one : finSum Omega p = 1
```

- **Physical & Mathematical Role**: Constructive finite probability ensemble over `Fin Omega` on any `OrderedField F` (zero measure-theory axioms, zero `Classical.choice`).

### 4.2 `m64_ensExpect` (`def`, Lines `59350–59351`)

```lean
def m64_ensExpect {Omega : Nat} (p : Fin Omega → F) (X : Fin Omega → F) : F :=
  finSum Omega (fun s => p s * X s)
```

- **Physical & Mathematical Role**: Constructive finite-ensemble expectation operator `E[X] = ∑_{s < Omega} p(s) · X(s)`.

### 4.3 `m64_powF` (`def`, Lines `59354–59356`)

```lean
def m64_powF (a : F) : Nat → F
  | 0 => 1
  | k + 1 => m64_powF a k * a
```

- **Physical & Mathematical Role**: Constructive natural-number power `a^K` over any `OrderedField F` for multi-step geometric cooling.

### 4.4 `m64_rademacherPairProb` (`def`, Lines `59359–59360`)

```lean
def m64_rademacherPairProb : Fin 4 → F :=
  fun _ => (1 : F) / 4
```

- **Physical & Mathematical Role**: Uniform weight `p(s) = 1 / 4` for the constructive 4-point two-channel Rademacher Nyquist ensemble.

### 4.5 `m64_rademacherNoiseWarm` (`def`, Lines `59363–59364`)

```lean
def m64_rademacherNoiseWarm (sigma1 : F) (s : Fin 4) : F :=
  if s.val = 0 then sigma1 else if s.val = 1 then sigma1 else -sigma1
```

- **Physical & Mathematical Role**: First orthogonal Rademacher Nyquist noise channel `(+σ₁, +σ₁, -σ₁, -σ₁)` on `Fin 4`.

### 4.6 `m64_rademacherNoiseCold` (`def`, Lines `59367–59368`)

```lean
def m64_rademacherNoiseCold (sigma2 : F) (s : Fin 4) : F :=
  if s.val = 0 then sigma2 else if s.val = 2 then sigma2 else -sigma2
```

- **Physical & Mathematical Role**: Second orthogonal Rademacher Nyquist noise channel `(+σ₂, -σ₂, +σ₂, -σ₂)` on `Fin 4`.

## 5. Complete Machine-Verified Theorem Catalog (58 / 58 Theorems — 100% Coverage)

| # | Verbatim Lean 4 Identifier | Classification | Monolith Lines | Core Verified Statement |
| :--- | :--- | :--- | :--- | :--- |
| 1 | `m64_two_mul` | `OrderedField` Algebraic Lemma | `59370–59372` | `(2 : F) * a = a + a` |
| 2 | `m64_mul_two` | `OrderedField` Algebraic Lemma | `59374–59375` | `a * (2 : F) = a + a` |
| 3 | `m64_four_eq_two_mul_two` | `OrderedField` Algebraic Lemma | `59377–59380` | `(4 : F) = 2 * 2` |
| 4 | `m64_eq_of_mul_left_cancel` | `OrderedField` Algebraic Lemma | `59382–59385` | `a = b` |
| 5 | `m64_div_self` | `OrderedField` Algebraic Lemma | `59387–59388` | `a / a = 1` |
| 6 | `m64_zero_div` | `OrderedField` Algebraic Lemma | `59390–59391` | `(0 : F) / a = 0` |
| 7 | `m64_one_div` | `OrderedField` Algebraic Lemma | `59393–59394` | `(1 : F) / a = inv a` |
| 8 | `m64_add_div` | `OrderedField` Algebraic Lemma | `59396–59397` | `(a + b) / c = a / c + b / c` |
| 9 | `m64_sub_div` | `OrderedField` Algebraic Lemma | `59399–59400` | `(a - b) / c = a / c - b / c` |
| 10 | `m64_mul_div_assoc` | `OrderedField` Algebraic Lemma | `59402–59403` | `a * (b / c) = (a * b) / c` |
| 11 | `m64_div_mul_eq_mul_div` | `OrderedField` Algebraic Lemma | `59405–59406` | `(a / b) * c = (a * c) / b` |
| 12 | `m64_inv_mul` | `OrderedField` Algebraic Lemma | `59408–59415` | `inv (a * b) = inv a * inv b` |
| 13 | `m64_div_mul_div` | `OrderedField` Algebraic Lemma | `59417–59420` | `(a / b) * (c / d) = (a * c) / (b * d)` |
| 14 | `m64_div_div` | `OrderedField` Algebraic Lemma | `59422–59425` | `(a / b) / c = a / (b * c)` |
| 15 | `m64_mul_div_mul_left` | `OrderedField` Algebraic Lemma | `59427–59429` | `(c * a) / (c * b) = a / b` |
| 16 | `m64_mul_div_mul_right` | `OrderedField` Algebraic Lemma | `59431–59433` | `(a * c) / (b * c) = a / b` |
| 17 | `m64_sq_mul` | `OrderedField` Algebraic Lemma | `59435–59437` | `sq (a * b) = sq a * sq b` |
| 18 | `m64_sq_div` | `OrderedField` Algebraic Lemma | `59439–59441` | `sq (a / b) = sq a / sq b` |
| 19 | `m64_sq_neg` | `OrderedField` Algebraic Lemma | `59443–59445` | `sq (-a) = sq a` |
| 20 | `m64_sq_zero` | `OrderedField` Algebraic Lemma | `59447–59449` | `sq (0 : F) = 0` |
| 21 | `m64_sq_one` | `OrderedField` Algebraic Lemma | `59451–59453` | `sq (1 : F) = 1` |
| 22 | `m64_sq_two` | `OrderedField` Algebraic Lemma | `59455–59457` | `sq (2 : F) = 4` |
| 23 | `m64_sq_add` | `OrderedField` Algebraic Lemma | `59459–59467` | `sq (a + b) = sq a + (2 * (a * b) + sq b)` |
| 24 | `m64_sq_add_sub_sq_sub` | `OrderedField` Algebraic Lemma | `59469–59487` | `sq (a + b) - sq (a - b) = 4 * (a * b)` |
| 25 | `m64_add_lt_add_right` | `OrderedField` Algebraic Lemma | `59489–59491` | `a + c < b + c` |
| 26 | `m64_div_nonneg` | `OrderedField` Algebraic Lemma | `59493–59496` | `(0 : F) ≤ a / b` |
| 27 | `m64_div_lt_div_of_pos_right` | `OrderedField` Algebraic Lemma | `59498–59501` | `a / c < b / c` |
| 28 | `m64_div_lt_div_of_pos_left` | `OrderedField` Algebraic Lemma | `59503–59517` | `a / c < a / b` |
| 29 | `m64_mul_le_mul_of_nonneg_left` | `OrderedField` Algebraic Lemma | `59519–59523` | `c * a ≤ c * b` |
| 30 | `m64_mul_le_mul_of_nonneg_right` | `OrderedField` Algebraic Lemma | `59525–59528` | `a * c ≤ b * c` |
| 31 | `m64_powF_nonneg` | `OrderedField` Algebraic Lemma | `59530–59532` | `∀ K : Nat, (0 : F) ≤ m64_powF a K` |
| 32 | `m64_powF_pos` | `OrderedField` Algebraic Lemma | `59534–59536` | `∀ K : Nat, (0 : F) < m64_powF a K` |
| 33 | `m64_powF_succ_le` | `OrderedField` Algebraic Lemma | `59538–59543` | `m64_powF a (K + 1) ≤ m64_powF a K` |
| 34 | `m64_powF_le_one` | `OrderedField` Algebraic Lemma | `59545–59548` | `∀ K : Nat, m64_powF a K ≤ 1` |
| 35 | `m64_powF_succ_lt_one` | `OrderedField` Algebraic Lemma | `59550–59565` | `∀ K : Nat, m64_powF a (K + 1) < 1` |
| 36 | `m64_ensExpect_congr` | `OrderedField` Algebraic Lemma | `59569–59572` | `m64_ensExpect p X = m64_ensExpect p Y` |
| 37 | `m64_ensExpect_zero` | `OrderedField` Algebraic Lemma | `59574–59579` | `m64_ensExpect p (fun _ => (0 : F)) = 0` |
| 38 | `m64_ensExpect_add` | `OrderedField` Algebraic Lemma | `59581–59588` | `m64_ensExpect p (fun s => X s + Y s) = m64_ensExpect p X + m64_ensExpect p Y` |
| 39 | `m64_ensExpect_sub` | `OrderedField` Algebraic Lemma | `59590–59597` | `m64_ensExpect p (fun s => X s - Y s) = m64_ensExpect p X - m64_ensExpect p Y` |
| 40 | `m64_ensExpect_const_mul` | `OrderedField` Algebraic Lemma | `59599–59606` | `m64_ensExpect p (fun s => c * X s) = c * m64_ensExpect p X` |
| 41 | `m64_ensExpect_cap_energy` | `OrderedField` Algebraic Lemma | `59608–59615` | `m64_ensExpect p (fun s => (C * sq (v s)) / 2) = (C / 2) * m64_ensExpect p (fun s => sq (v s))` |
| 42 | `m64_finSum_four` | `OrderedField` Algebraic Lemma | `59617–59622` | `finSum 4 f = ((f ⟨0, by decide⟩ + f ⟨1, by decide⟩) + f ⟨2, by decide⟩) + f ⟨3, by decide⟩` |
| 43 | `m64_cayley_contraction_identity` | Structural Physics Lemma | `59629–59651` | Exact implicit-midpoint Cayley contraction identity: `1 - ((2 C - dt G) / (2 C + dt G))² = (4 · ((2 C) · (dt G))) / (2 C + dt G)²`, establishing... |
| 44 | `m64_sq_dual_port_step` | `OrderedField` Algebraic Lemma | `59655–59678` | Pointwise quadratic expansion of the dual-port implicit-midpoint voltage update `v1 = rho · v0 + alpha · (i_w + i_c)`. |
| 45 | `m64_ensExpect_dual_port_sq` | `OrderedField` Algebraic Lemma | `59682–59707` | Second-moment propagation across any uncorrelated three-term linear combination `y(s) = a · v0(s) + b · (iw(s) + ic(s))`. |
| 46 | `m64_zero_dt_error_fdt_cancellation` | Structural Physics Lemma | `59712–59769` | Exact step-size-invariant Fluctuation-Dissipation algebraic cancellation: `((C / 2) · ((2 dt) / D)²) · ((2 W) / dt) = (1 - (N / D)²) · (W / (2 G_tot))` with... |
| 47 | `invented_passive_warm_damping_equipartition_trap` | **Theorem 64.1** | `59780–59863` | The Passive Warm-Resistor Damping Noise Trap (`E_steady = k_B T_amb / 2`): Adding ANY passive room-temperature (`300 K`) damping resistor `G_damp > 0` at... |
| 48 | `invented_cold_damping_implicit_midpoint_kcl_cayley_contraction` | **Theorem 64.2** | `59874–59979` | First-Principles Implicit-Midpoint Dual-Port KCL State Update & Unconditional Cayley Contraction: From raw discrete implicit-midpoint KCL... |
| 49 | `invented_cold_damped_implicit_midpoint_variance_evolution` | **Theorem 64.3** | `59990–60065` | Implicit-Midpoint Dual-Port Cold-Damped Stochastic Energy Evolution (Zero `dt`-Discretization Error): Over any constructive finite ensemble... |
| 50 | `invented_constructive_four_point_rademacher_nyquist_realization` | **Theorem 64.4** | `60073–60150` | Constructive 4-Point Rademacher Finite-Ensemble Nyquist Realization (Zero Measure-Theory Axioms): Explicitly constructs a 4-state probability ensemble... |
| 51 | `invented_room_temperature_cold_damping_subthermal_noise_cooling` | **Theorem 64.5** | `60164–60235` | Simultaneous Bandwidth Widening AND Cryogenic Sub-`k_B T_amb` Mode Cooling on a `300 K` Workbench: Whenever `0 < G_warm`, `0 < G_cold`, and... |
| 52 | `invented_zero_kelvin_noiseless_port_arbitrary_cryogenic_floor_approach` | **Theorem 64.6** | `60245–60305` | Arbitrary Cryogenic Approach to the `0 K` Noise Floor on a `300 K` PCB (`kB_T_cold = 0`, `G_cold ≫ G_warm`): When `kB_T_cold = 0` (noiseless cold... |
| 53 | `invented_cold_damping_multi_step_geometric_cooling` | **Theorem 64.7** | `60318–60388` | Multi-Step Geometric Cooling Convergence Across `K` Implicit-Midpoint Steps: For any energy sequence `E : Nat → F` evolving via... |
| 54 | `invented_lossless_transmission_line_wave_port_radiative_cold_damper` | **Theorem 64.8** | `60402–60475` | Lossless Characteristic-Admittance Wave-Port / Circulator Radiative Cold-Damper Synthesis: Coupling a `300 K` sensor node (`C > 0`, intrinsic warm loss... |
| 55 | `invented_capacitive_differentiator_feedback_loop_conductance_synthesis` | **Theorem 64.9** | `60488–60544` | Capacitive Differentiator / Transconductance Feedback Loop Conductance & Effective Temperature Synthesis: Formalizes the concrete `300 K` benchtop active... |
| 56 | `invented_capacitive_feedback_active_cold_damper_snr_and_cooling` | **Theorem 64.10** | `60561–60657` | Capacitive Velocity-Feedback Active Cold-Damper Sub-Thermal Variance & SNR Superiority Theorem: For a room-temperature sensor (`C_tot > 0`, intrinsic loss... |
| 57 | `invented_cold_damping_clausius_entropy_export_compliance` | **Theorem 64.11** | `60672–60849` | Second-Law Clausius Compliance of Benchtop Electronic / Radiative Mode Cooling: Proves why cooling a `300 K` room-temperature circuit mode strictly below... |
| 58 | `invented_active_benchtop_cold_damper_dc_bias_second_law_closure` | **Theorem 64.12** | `60864–61046` | Finite-Capacitance Implicit-Midpoint Heat-Flux Filter & Active `300 K` Benchtop DC-Bias Second-Law Closure: Completes the thermodynamic accounting for an... |

### Detailed Theorem-by-Theorem Reference

#### 5.1 `m64_two_mul` — `OrderedField` Algebraic Lemma (Lines `59370–59372`, Slice `L37–L39`)

```lean
theorem m64_two_mul (a : F) : (2 : F) * a = a + a
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m64_two_mul (a : F) : (2 : F) * a = a + a` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 2-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.2 `m64_mul_two` — `OrderedField` Algebraic Lemma (Lines `59374–59375`, Slice `L41–L42`)

```lean
theorem m64_mul_two (a : F) : a * (2 : F) = a + a
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m64_mul_two (a : F) : a * (2 : F) = a + a` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 1-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`). Invokes `m64_two_mul`.

#### 5.3 `m64_four_eq_two_mul_two` — `OrderedField` Algebraic Lemma (Lines `59377–59380`, Slice `L44–L47`)

```lean
theorem m64_four_eq_two_mul_two : (4 : F) = 2 * 2
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m64_four_eq_two_mul_two : (4 : F) = 2 * 2` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 3-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.4 `m64_eq_of_mul_left_cancel` — `OrderedField` Algebraic Lemma (Lines `59382–59385`, Slice `L49–L52`)

```lean
theorem m64_eq_of_mul_left_cancel {a b k : F} (hk : k ≠ 0) (h : k * a = k * b) : a = b
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m64_eq_of_mul_left_cancel {a b k : F} (hk : k ≠ 0) (h : k * a = k * b) : a = b` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 3-line `Init`-only proof using nonzero denominator clearing (`eq_of_mul_right_cancel` / `div_mul_cancel`).

#### 5.5 `m64_div_self` — `OrderedField` Algebraic Lemma (Lines `59387–59388`, Slice `L54–L55`)

```lean
theorem m64_div_self {a : F} (ha : a ≠ 0) : a / a = 1
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m64_div_self {a : F} (ha : a ≠ 0) : a / a = 1` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 1-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.6 `m64_zero_div` — `OrderedField` Algebraic Lemma (Lines `59390–59391`, Slice `L57–L58`)

```lean
theorem m64_zero_div (a : F) : (0 : F) / a = 0
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m64_zero_div (a : F) : (0 : F) / a = 0` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 1-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.7 `m64_one_div` — `OrderedField` Algebraic Lemma (Lines `59393–59394`, Slice `L60–L61`)

```lean
theorem m64_one_div (a : F) : (1 : F) / a = inv a
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m64_one_div (a : F) : (1 : F) / a = inv a` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 1-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.8 `m64_add_div` — `OrderedField` Algebraic Lemma (Lines `59396–59397`, Slice `L63–L64`)

```lean
theorem m64_add_div (a b c : F) : (a + b) / c = a / c + b / c
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m64_add_div (a b c : F) : (a + b) / c = a / c + b / c` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 1-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.9 `m64_sub_div` — `OrderedField` Algebraic Lemma (Lines `59399–59400`, Slice `L66–L67`)

```lean
theorem m64_sub_div (a b c : F) : (a - b) / c = a / c - b / c
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m64_sub_div (a b c : F) : (a - b) / c = a / c - b / c` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 1-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.10 `m64_mul_div_assoc` — `OrderedField` Algebraic Lemma (Lines `59402–59403`, Slice `L69–L70`)

```lean
theorem m64_mul_div_assoc (a b c : F) : a * (b / c) = (a * b) / c
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m64_mul_div_assoc (a b c : F) : a * (b / c) = (a * b) / c` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 1-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.11 `m64_div_mul_eq_mul_div` — `OrderedField` Algebraic Lemma (Lines `59405–59406`, Slice `L72–L73`)

```lean
theorem m64_div_mul_eq_mul_div (a b c : F) : (a / b) * c = (a * c) / b
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m64_div_mul_eq_mul_div (a b c : F) : (a / b) * c = (a * c) / b` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 1-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.12 `m64_inv_mul` — `OrderedField` Algebraic Lemma (Lines `59408–59415`, Slice `L75–L82`)

```lean
theorem m64_inv_mul {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    inv (a * b) = inv a * inv b
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m64_inv_mul {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : inv (a * b) = inv a * inv b` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 6-line `Init`-only proof using nonzero denominator clearing (`eq_of_mul_right_cancel` / `div_mul_cancel`), explicit `calc` equational chain.

#### 5.13 `m64_div_mul_div` — `OrderedField` Algebraic Lemma (Lines `59417–59420`, Slice `L84–L87`)

```lean
theorem m64_div_mul_div {a b c d : F} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d)
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m64_div_mul_div {a b c d : F} (hb : b ≠ 0) (hd : d ≠ 0) : (a / b) * (c / d) = (a * c) / (b * d)` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 2-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`). Invokes `m64_inv_mul`.

#### 5.14 `m64_div_div` — `OrderedField` Algebraic Lemma (Lines `59422–59425`, Slice `L89–L92`)

```lean
theorem m64_div_div {a b c : F} (hb : b ≠ 0) (hc : c ≠ 0) :
    (a / b) / c = a / (b * c)
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m64_div_div {a b c : F} (hb : b ≠ 0) (hc : c ≠ 0) : (a / b) / c = a / (b * c)` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 2-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`). Invokes `m64_inv_mul`.

#### 5.15 `m64_mul_div_mul_left` — `OrderedField` Algebraic Lemma (Lines `59427–59429`, Slice `L94–L96`)

```lean
theorem m64_mul_div_mul_left (a : F) {b c : F} (hb : b ≠ 0) (hc : c ≠ 0) :
    (c * a) / (c * b) = a / b
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m64_mul_div_mul_left (a : F) {b c : F} (hb : b ≠ 0) (hc : c ≠ 0) : (c * a) / (c * b) = a / b` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 1-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`). Invokes `m64_div_mul_div`, `m64_div_self`.

#### 5.16 `m64_mul_div_mul_right` — `OrderedField` Algebraic Lemma (Lines `59431–59433`, Slice `L98–L100`)

```lean
theorem m64_mul_div_mul_right (a : F) {b c : F} (hb : b ≠ 0) (hc : c ≠ 0) :
    (a * c) / (b * c) = a / b
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m64_mul_div_mul_right (a : F) {b c : F} (hb : b ≠ 0) (hc : c ≠ 0) : (a * c) / (b * c) = a / b` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 1-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`). Invokes `m64_div_mul_div`, `m64_div_self`.

#### 5.17 `m64_sq_mul` — `OrderedField` Algebraic Lemma (Lines `59435–59437`, Slice `L102–L104`)

```lean
theorem m64_sq_mul (a b : F) : sq (a * b) = sq a * sq b
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m64_sq_mul (a b : F) : sq (a * b) = sq a * sq b` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 2-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.18 `m64_sq_div` — `OrderedField` Algebraic Lemma (Lines `59439–59441`, Slice `L106–L108`)

```lean
theorem m64_sq_div {a b : F} (hb : b ≠ 0) : sq (a / b) = sq a / sq b
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m64_sq_div {a b : F} (hb : b ≠ 0) : sq (a / b) = sq a / sq b` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 2-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`). Invokes `m64_div_mul_div`.

#### 5.19 `m64_sq_neg` — `OrderedField` Algebraic Lemma (Lines `59443–59445`, Slice `L110–L112`)

```lean
theorem m64_sq_neg (a : F) : sq (-a) = sq a
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m64_sq_neg (a : F) : sq (-a) = sq a` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 2-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.20 `m64_sq_zero` — `OrderedField` Algebraic Lemma (Lines `59447–59449`, Slice `L114–L116`)

```lean
theorem m64_sq_zero : sq (0 : F) = 0
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m64_sq_zero : sq (0 : F) = 0` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 2-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.21 `m64_sq_one` — `OrderedField` Algebraic Lemma (Lines `59451–59453`, Slice `L118–L120`)

```lean
theorem m64_sq_one : sq (1 : F) = 1
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m64_sq_one : sq (1 : F) = 1` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 2-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.22 `m64_sq_two` — `OrderedField` Algebraic Lemma (Lines `59455–59457`, Slice `L122–L124`)

```lean
theorem m64_sq_two : sq (2 : F) = 4
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m64_sq_two : sq (2 : F) = 4` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 2-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`). Invokes `m64_four_eq_two_mul_two`.

#### 5.23 `m64_sq_add` — `OrderedField` Algebraic Lemma (Lines `59459–59467`, Slice `L126–L134`)

```lean
theorem m64_sq_add (a b : F) : sq (a + b) = sq a + (2 * (a * b) + sq b)
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m64_sq_add (a b : F) : sq (a + b) = sq a + (2 * (a * b) + sq b)` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 8-line `Init`-only proof using explicit `calc` equational chain. Invokes `m64_two_mul`.

#### 5.24 `m64_sq_add_sub_sq_sub` — `OrderedField` Algebraic Lemma (Lines `59469–59487`, Slice `L136–L154`)

```lean
theorem m64_sq_add_sub_sq_sub (a b : F) :
    sq (a + b) - sq (a - b) = 4 * (a * b)
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m64_sq_add_sub_sq_sub (a b : F) : sq (a + b) - sq (a - b) = 4 * (a * b)` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 17-line `Init`-only proof using explicit `calc` equational chain. Invokes `m64_sq_add`, `m64_sq_neg`, `m64_two_mul`, `m64_four_eq_two_mul_two`.

#### 5.25 `m64_add_lt_add_right` — `OrderedField` Algebraic Lemma (Lines `59489–59491`, Slice `L156–L158`)

```lean
theorem m64_add_lt_add_right {a b : F} (h : a < b) (c : F) : a + c < b + c
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m64_add_lt_add_right {a b : F} (h : a < b) (c : F) : a + c < b + c` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 2-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.26 `m64_div_nonneg` — `OrderedField` Algebraic Lemma (Lines `59493–59496`, Slice `L160–L163`)

```lean
theorem m64_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) :
    (0 : F) ≤ a / b
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m64_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) : (0 : F) ≤ a / b` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 2-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.27 `m64_div_lt_div_of_pos_right` — `OrderedField` Algebraic Lemma (Lines `59498–59501`, Slice `L165–L168`)

```lean
theorem m64_div_lt_div_of_pos_right {a b c : F} (hab : a < b) (hc : (0 : F) < c) :
    a / c < b / c
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m64_div_lt_div_of_pos_right {a b c : F} (hab : a < b) (hc : (0 : F) < c) : a / c < b / c` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 2-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.28 `m64_div_lt_div_of_pos_left` — `OrderedField` Algebraic Lemma (Lines `59503–59517`, Slice `L170–L184`)

```lean
theorem m64_div_lt_div_of_pos_left {a b c : F}
    (ha : (0 : F) < a) (hb : (0 : F) < b) (hc : (0 : F) < c) (hbc : b < c) :
    a / c < a / b
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m64_div_lt_div_of_pos_left {a b c : F} (ha : (0 : F) < a) (hb : (0 : F) < b) (hc : (0 : F) < c) (hbc : b < c) : a / c < a / b` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 12-line `Init`-only proof using strict ordered-field positivity closure (`OrderedField.mul_pos`, `add_pos`, `div_pos`), explicit `calc` equational chain. Invokes `m64_mul_div_mul_right`, `m64_mul_div_mul_left`, `m64_sub_div`.

#### 5.29 `m64_mul_le_mul_of_nonneg_left` — `OrderedField` Algebraic Lemma (Lines `59519–59523`, Slice `L186–L190`)

```lean
theorem m64_mul_le_mul_of_nonneg_left {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) :
    c * a ≤ c * b
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m64_mul_le_mul_of_nonneg_left {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) : c * a ≤ c * b` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 3-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`). Invokes `hyst_sub_nonneg_iff`.

#### 5.30 `m64_mul_le_mul_of_nonneg_right` — `OrderedField` Algebraic Lemma (Lines `59525–59528`, Slice `L192–L195`)

```lean
theorem m64_mul_le_mul_of_nonneg_right {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) :
    a * c ≤ b * c
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m64_mul_le_mul_of_nonneg_right {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) : a * c ≤ b * c` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 2-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`). Invokes `m64_mul_le_mul_of_nonneg_left`.

#### 5.31 `m64_powF_nonneg` — `OrderedField` Algebraic Lemma (Lines `59530–59532`, Slice `L197–L199`)

```lean
theorem m64_powF_nonneg {a : F} (ha : (0 : F) ≤ a) : ∀ K : Nat, (0 : F) ≤ m64_powF a K
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m64_powF_nonneg {a : F} (ha : (0 : F) ≤ a) : ∀ K : Nat, (0 : F) ≤ m64_powF a K` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 2-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`). Invokes `m64_powF_nonneg`.

#### 5.32 `m64_powF_pos` — `OrderedField` Algebraic Lemma (Lines `59534–59536`, Slice `L201–L203`)

```lean
theorem m64_powF_pos {a : F} (ha : (0 : F) < a) : ∀ K : Nat, (0 : F) < m64_powF a K
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m64_powF_pos {a : F} (ha : (0 : F) < a) : ∀ K : Nat, (0 : F) < m64_powF a K` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 2-line `Init`-only proof using strict ordered-field positivity closure (`OrderedField.mul_pos`, `add_pos`, `div_pos`). Invokes `m64_powF_pos`.

#### 5.33 `m64_powF_succ_le` — `OrderedField` Algebraic Lemma (Lines `59538–59543`, Slice `L205–L210`)

```lean
theorem m64_powF_succ_le {a : F} (ha0 : (0 : F) ≤ a) (ha1 : a ≤ 1) (K : Nat) :
    m64_powF a (K + 1) ≤ m64_powF a K
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m64_powF_succ_le {a : F} (ha0 : (0 : F) ≤ a) (ha1 : a ≤ 1) (K : Nat) : m64_powF a (K + 1) ≤ m64_powF a K` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 4-line `Init`-only proof using explicit `calc` equational chain. Invokes `m64_powF`, `m64_mul_le_mul_of_nonneg_left`, `m64_powF_nonneg`.

#### 5.34 `m64_powF_le_one` — `OrderedField` Algebraic Lemma (Lines `59545–59548`, Slice `L212–L215`)

```lean
theorem m64_powF_le_one {a : F} (ha0 : (0 : F) ≤ a) (ha1 : a ≤ 1) :
    ∀ K : Nat, m64_powF a K ≤ 1
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m64_powF_le_one {a : F} (ha0 : (0 : F) ≤ a) (ha1 : a ≤ 1) : ∀ K : Nat, m64_powF a K ≤ 1` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 2-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`). Invokes `hyst_le_trans`, `m64_powF_succ_le`, `m64_powF_le_one`.

#### 5.35 `m64_powF_succ_lt_one` — `OrderedField` Algebraic Lemma (Lines `59550–59565`, Slice `L217–L232`)

```lean
theorem m64_powF_succ_lt_one {a : F} (ha0 : (0 : F) ≤ a) (ha1 : a < 1) :
    ∀ K : Nat, m64_powF a (K + 1) < 1
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m64_powF_succ_lt_one {a : F} (ha0 : (0 : F) ≤ a) (ha1 : a < 1) : ∀ K : Nat, m64_powF a (K + 1) < 1` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 14-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`). Invokes `m64_powF`, `m64_powF_le_one`, `m64_mul_le_mul_of_nonneg_right`.

#### 5.36 `m64_ensExpect_congr` — `OrderedField` Algebraic Lemma (Lines `59569–59572`, Slice `L236–L239`)

```lean
theorem m64_ensExpect_congr {Omega : Nat} (p : Fin Omega → F) {X Y : Fin Omega → F}
    (h : ∀ s : Fin Omega, X s = Y s) :
    m64_ensExpect p X = m64_ensExpect p Y
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m64_ensExpect_congr {Omega : Nat} (p : Fin Omega → F) {X Y : Fin Omega → F} (h : ∀ s : Fin Omega, X s = Y s) : m64_ensExpect p X = m64_ensExpect p Y` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 1-line `Init`-only proof using finite-sum (`finSum` / `cumTrajectorySum`) linearity, telescoping, and positivity lemmas.

#### 5.37 `m64_ensExpect_zero` — `OrderedField` Algebraic Lemma (Lines `59574–59579`, Slice `L241–L246`)

```lean
theorem m64_ensExpect_zero {Omega : Nat} (p : Fin Omega → F) :
    m64_ensExpect p (fun _ => (0 : F)) = 0
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m64_ensExpect_zero {Omega : Nat} (p : Fin Omega → F) : m64_ensExpect p (fun _ => (0 : F)) = 0` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 4-line `Init`-only proof using finite-sum (`finSum` / `cumTrajectorySum`) linearity, telescoping, and positivity lemmas, explicit `calc` equational chain. Invokes `m64_ensExpect`.

#### 5.38 `m64_ensExpect_add` — `OrderedField` Algebraic Lemma (Lines `59581–59588`, Slice `L248–L255`)

```lean
theorem m64_ensExpect_add {Omega : Nat} (p X Y : Fin Omega → F) :
    m64_ensExpect p (fun s => X s + Y s) = m64_ensExpect p X + m64_ensExpect p Y
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m64_ensExpect_add {Omega : Nat} (p X Y : Fin Omega → F) : m64_ensExpect p (fun s => X s + Y s) = m64_ensExpect p X + m64_ensExpect p Y` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 6-line `Init`-only proof using finite-sum (`finSum` / `cumTrajectorySum`) linearity, telescoping, and positivity lemmas, explicit `calc` equational chain. Invokes `m64_ensExpect`.

#### 5.39 `m64_ensExpect_sub` — `OrderedField` Algebraic Lemma (Lines `59590–59597`, Slice `L257–L264`)

```lean
theorem m64_ensExpect_sub {Omega : Nat} (p X Y : Fin Omega → F) :
    m64_ensExpect p (fun s => X s - Y s) = m64_ensExpect p X - m64_ensExpect p Y
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m64_ensExpect_sub {Omega : Nat} (p X Y : Fin Omega → F) : m64_ensExpect p (fun s => X s - Y s) = m64_ensExpect p X - m64_ensExpect p Y` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 6-line `Init`-only proof using finite-sum (`finSum` / `cumTrajectorySum`) linearity, telescoping, and positivity lemmas, explicit `calc` equational chain. Invokes `m64_ensExpect`.

#### 5.40 `m64_ensExpect_const_mul` — `OrderedField` Algebraic Lemma (Lines `59599–59606`, Slice `L266–L273`)

```lean
theorem m64_ensExpect_const_mul {Omega : Nat} (p : Fin Omega → F) (c : F) (X : Fin Omega → F) :
    m64_ensExpect p (fun s => c * X s) = c * m64_ensExpect p X
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m64_ensExpect_const_mul {Omega : Nat} (p : Fin Omega → F) (c : F) (X : Fin Omega → F) : m64_ensExpect p (fun s => c * X s) = c * m64_ensExpect p X` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 6-line `Init`-only proof using finite-sum (`finSum` / `cumTrajectorySum`) linearity, telescoping, and positivity lemmas, explicit `calc` equational chain. Invokes `m64_ensExpect`.

#### 5.41 `m64_ensExpect_cap_energy` — `OrderedField` Algebraic Lemma (Lines `59608–59615`, Slice `L275–L282`)

```lean
theorem m64_ensExpect_cap_energy {Omega : Nat} (p : Fin Omega → F) (C : F) (v : Fin Omega → F) :
    m64_ensExpect p (fun s => (C * sq (v s)) / 2) =
      (C / 2) * m64_ensExpect p (fun s => sq (v s))
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m64_ensExpect_cap_energy {Omega : Nat} (p : Fin Omega → F) (C : F) (v : Fin Omega → F) : m64_ensExpect p (fun s => (C * sq (v s)) / 2) = (C / 2) * m64_ensExpect p (fun s => sq (v s))` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 5-line `Init`-only proof using explicit `calc` equational chain. Invokes `m64_ensExpect`, `m64_ensExpect_congr`, `m64_div_mul_eq_mul_div`, `m64_ensExpect_const_mul`.

#### 5.42 `m64_finSum_four` — `OrderedField` Algebraic Lemma (Lines `59617–59622`, Slice `L284–L289`)

```lean
theorem m64_finSum_four (f : Fin 4 → F) :
    finSum 4 f =
      ((f ⟨0, by decide⟩ + f ⟨1, by decide⟩) + f ⟨2, by decide⟩) + f ⟨3, by decide⟩
```

- **Mathematical Identity**: Machine-verified `OrderedField F` helper lemma establishing `theorem m64_finSum_four (f : Fin 4 → F) : finSum 4 f = ((f ⟨0, by decide⟩ + f ⟨1, by decide⟩) + f ⟨2, by decide⟩) + f ⟨3, by decide⟩` without external `Mathlib` ring automation.
- **Proof Mechanism**: Constructive 3-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.43 `m64_cayley_contraction_identity` — Structural Physics Lemma (Lines `59629–59651`, Slice `L296–L318`)

```lean
theorem m64_cayley_contraction_identity {C dt G_tot : F}
    (hC : (0 : F) < C) (hdt : (0 : F) < dt) (hG : (0 : F) < G_tot) :
    let rho := (2 * C - dt * G_tot) / (2 * C + dt * G_tot)
    1 - sq rho = (4 * ((2 * C) * (dt * G_tot))) / sq (2 * C + dt * G_tot) ∧
    (0 : F) ≤ sq rho ∧
    sq rho < 1
```

- **Physical & Mathematical Statement**: Exact implicit-midpoint Cayley contraction identity: `1 - ((2 C - dt G) / (2 C + dt G))² = (4 · ((2 C) · (dt G))) / (2 C + dt G)²`, establishing `(0 : F) ≤ sq rho` and `sq rho < 1` unconditionally for ALL `C, dt, G > 0`!
- **Proof Mechanism**: Constructive 17-line `Init`-only proof using sum-of-squares positivity (`sq_nonneg` / `sq_pos_of_ne_zero`), strict ordered-field positivity closure (`OrderedField.mul_pos`, `add_pos`, `div_pos`). Invokes `m64_sq_div`, `m64_div_self`, `m64_sub_div`, `m64_sq_add_sub_sq_sub`.

#### 5.44 `m64_sq_dual_port_step` — `OrderedField` Algebraic Lemma (Lines `59655–59678`, Slice `L322–L345`)

```lean
theorem m64_sq_dual_port_step (rho alpha v0 iw ic : F) :
    sq (rho * v0 + alpha * (iw + ic)) =
      (sq rho * sq v0 +
        ((2 * (rho * alpha)) * (v0 * iw) + (2 * (rho * alpha)) * (v0 * ic))) +
      (sq alpha * sq iw + ((2 * sq alpha) * (iw * ic) + sq alpha * sq ic))
```

- **Physical & Mathematical Statement**: Pointwise quadratic expansion of the dual-port implicit-midpoint voltage update `v1 = rho · v0 + alpha · (i_w + i_c)`.
- **Proof Mechanism**: Constructive 19-line `Init`-only proof using explicit `calc` equational chain. Invokes `m64_sq_add`, `m64_sq_mul`.

#### 5.45 `m64_ensExpect_dual_port_sq` — `OrderedField` Algebraic Lemma (Lines `59682–59707`, Slice `L349–L374`)

```lean
theorem m64_ensExpect_dual_port_sq {Omega : Nat}
    (p v0 y iw ic : Fin Omega → F) (a b Vw Vc : F)
    (h_lin : ∀ s : Fin Omega, y s = a * v0 s + b * (iw s + ic s))
    (h_var_w : m64_ensExpect p (fun s => sq (iw s)) = Vw)
    (h_var_c : m64_ensExpect p (fun s => sq (ic s)) = Vc)
    (h_vw : m64_ensExpect p (fun s => v0 s * iw s) = 0)
    (h_vc : m64_ensExpect p (fun s => v0 s * ic s) = 0)
    (h_wc : m64_ensExpect p (fun s => iw s * ic s) = 0) :
    m64_ensExpect p (fun s => sq (y s)) =
      sq a * m64_ensExpect p (fun s => sq (v0 s)) + sq b * (Vw + Vc)
```

- **Physical & Mathematical Statement**: Second-moment propagation across any uncorrelated three-term linear combination `y(s) = a · v0(s) + b · (iw(s) + ic(s))`.
- **Proof Mechanism**: Constructive 16-line `Init`-only proof using explicit `calc` equational chain. Invokes `m64_ensExpect`, `m64_ensExpect_congr`, `m64_sq_dual_port_step`, `m64_ensExpect_add`, `m64_ensExpect_const_mul`.

#### 5.46 `m64_zero_dt_error_fdt_cancellation` — Structural Physics Lemma (Lines `59712–59769`, Slice `L379–L436`)

```lean
theorem m64_zero_dt_error_fdt_cancellation {C dt G_tot W : F}
    (hC : (0 : F) < C) (hdt : (0 : F) < dt) (hG : (0 : F) < G_tot) :
    let D := 2 * C + dt * G_tot
    let rho := (2 * C - dt * G_tot) / D
    let alpha := (2 * dt) / D
    ((C / 2) * sq alpha) * ((2 * W) / dt) = (1 - sq rho) * (W / (2 * G_tot))
```

- **Physical & Mathematical Statement**: Exact step-size-invariant Fluctuation-Dissipation algebraic cancellation: `((C / 2) · ((2 dt) / D)²) · ((2 W) / dt) = (1 - (N / D)²) · (W / (2 G_tot))` with **zero `dt`-discretization error** for every `C, dt, G_tot > 0`!
- **Proof Mechanism**: Constructive 52-line `Init`-only proof using sum-of-squares positivity (`sq_nonneg` / `sq_pos_of_ne_zero`), strict ordered-field positivity closure (`OrderedField.mul_pos`, `add_pos`, `div_pos`), explicit `calc` equational chain. Invokes `m64_div_mul_div`, `m64_mul_div_mul_left`, `m64_sq_div`, `m64_sq_mul`, `m64_sq_two`, `m64_mul_div_mul_right`, `m64_cayley_contraction_identity`.

#### 5.47 `invented_passive_warm_damping_equipartition_trap` — **Theorem 64.1** (Lines `59780–59863`, Slice `L447–L530`)

```lean
theorem invented_passive_warm_damping_equipartition_trap {Omega : Nat}
    {C dt G_warm G_damp kB_T_amb : F}
    (hC : (0 : F) < C) (hdt : (0 : F) < dt)
    (hGw : (0 : F) < G_warm) (hGd : (0 : F) < G_damp)
    (p v0 v1 i_N_warm i_N_damp : Fin Omega → F)
    (h_var_w : m64_ensExpect p (fun s => sq (i_N_warm s)) = ((2 * G_warm) * kB_T_amb) / dt)
    (h_var_d : m64_ensExpect p (fun s => sq (i_N_damp s)) = ((2 * G_damp) * kB_T_amb) / dt)
    (h_uncorr_vw : m64_ensExpect p (fun s => v0 s * i_N_warm s) = 0)
    (h_uncorr_vd : m64_ensExpect p (fun s => v0 s * i_N_damp s) = 0)
    (h_uncorr_wd : m64_ensExpect p (fun s => i_N_warm s * i_N_damp s) = 0)
    (h_step : ∀ s : Fin Omega,
      v1 s = ((2 * C - dt * (G_warm + G_damp)) / (2 * C + dt * (G_warm + G_damp))) * v0 s +
             ((2 * dt) / (2 * C + dt * (G_warm + G_damp))) * (i_N_warm s + i_N_damp s)) :
    let G_tot := G_warm + G_damp
    let rho := (2 * C - dt * G_tot) / (2 * C + dt * G_tot)
    let E_curr := m64_ensExpect p (fun s => (C * sq (v0 s)) / 2)
    let E_next := m64_ensExpect p (fun s => (C * sq (v1 s)) / 2)
    let E_steady := (G_warm * kB_T_amb + G_damp * kB_T_amb) / (2 * G_tot)
    G_warm < G_tot ∧
    E_steady = kB_T_amb / 2 ∧
    E_next = sq rho * E_curr + (1 - sq rho) * (kB_T_amb / 2) ∧
    (E_next = E_curr ↔ E_curr = kB_T_amb / 2)
```

- **Physical & Mathematical Statement**: **Theorem 64.1 (`invented_passive_warm_damping_equipartition_trap`)**: **The Passive Warm-Resistor Damping Noise Trap (`E_steady = k_B T_amb / 2`)**: Adding ANY passive room-temperature (`300 K`) damping resistor `G_damp > 0` at `kB_T_amb` alongside intrinsic tank/sensor loss `G_warm > 0` at `kB_T_amb` widens bandwidth (`G_warm < G_warm + G_damp`), yet locks the implicit-midpoint steady-state fluctuation energy identically at `E_steady = kB_T_amb / 2` (and voltage variance at `kB_T_amb / C`) **completely independent of `G_damp`, `G_warm`, `C`, and step size `dt`**!
- **Proof Mechanism**: Constructive 62-line `Init`-only proof using strict ordered-field positivity closure (`OrderedField.mul_pos`, `add_pos`, `div_pos`), explicit `calc` equational chain. Invokes `m64_mul_div_mul_left`, `m64_ensExpect`, `m64_ensExpect_dual_port_sq`, `m64_add_div`, `m64_ensExpect_cap_energy`, `m64_zero_dt_error_fdt_cancellation`, `m64_cayley_contraction_identity`.

#### 5.48 `invented_cold_damping_implicit_midpoint_kcl_cayley_contraction` — **Theorem 64.2** (Lines `59874–59979`, Slice `L541–L646`)

```lean
theorem invented_cold_damping_implicit_midpoint_kcl_cayley_contraction
    {C dt G_warm G_cold v0 v1 i_N_warm i_N_cold : F}
    (hC : (0 : F) < C) (hdt : (0 : F) < dt)
    (hGw : (0 : F) < G_warm) (hGc : (0 : F) ≤ G_cold)
    (h_kcl : C * (v1 - v0) + dt * ((G_warm + G_cold) * ((v1 + v0) / 2)) =
             dt * (i_N_warm + i_N_cold)) :
    let G_tot := G_warm + G_cold
    let D := 2 * C + dt * G_tot
    let rho := (2 * C - dt * G_tot) / D
    let alpha := (2 * dt) / D
    v1 = rho * v0 + alpha * (i_N_warm + i_N_cold) ∧
    (v1 + v0) / 2 = ((2 * C) / D) * v0 + (dt / D) * (i_N_warm + i_N_cold) ∧
    1 - sq rho = (4 * ((2 * C) * (dt * G_tot))) / sq D ∧
    (0 : F) ≤ sq rho ∧
    sq rho < 1
```

- **Physical & Mathematical Statement**: **Theorem 64.2 (`invented_cold_damping_implicit_midpoint_kcl_cayley_contraction`)**: **First-Principles Implicit-Midpoint Dual-Port KCL State Update & Unconditional Cayley Contraction**: From raw discrete implicit-midpoint KCL `C * (v1 - v0) + dt * ((G_warm + G_cold) * ((v1 + v0) / 2)) = dt * (i_N_warm + i_N_cold)` alone (without assuming the closed-form state-transition formula!), derives: 1. Exact state-transition solution `v1 = rho * v0 + alpha * (i_N_warm + i_N_cold)`, 2. Exact midpoint voltage `v_mid = ((2 * C) / (2 * C + dt * G_tot)) * v0 + (dt / (2 * C + dt * G_tot)) * (i_N_warm + i_N_cold)`, 3. Exact Cayley dissipation factor `1 - sq rho = (4 * ((2 * C) * (dt * G_tot))) / sq (2 * C + dt * G_tot)` with `0 ≤ sq rho` and `sq rho < 1` unconditionally for ALL step sizes `dt > 0`!
- **Proof Mechanism**: Constructive 91-line `Init`-only proof using nonzero denominator clearing (`eq_of_mul_right_cancel` / `div_mul_cancel`), strict ordered-field positivity closure (`OrderedField.mul_pos`, `add_pos`, `div_pos`), explicit `calc` equational chain. Invokes `m64_eq_of_mul_left_cancel`, `m64_two_mul`, `m64_cayley_contraction_identity`.

#### 5.49 `invented_cold_damped_implicit_midpoint_variance_evolution` — **Theorem 64.3** (Lines `59990–60065`, Slice `L657–L732`)

```lean
theorem invented_cold_damped_implicit_midpoint_variance_evolution {Omega : Nat}
    {C dt G_warm G_cold kB_T_amb kB_T_cold : F}
    (hC : (0 : F) < C) (hdt : (0 : F) < dt)
    (hGw : (0 : F) < G_warm) (hGc : (0 : F) ≤ G_cold)
    (p v0 v1 i_N_warm i_N_cold : Fin Omega → F)
    (h_var_w : m64_ensExpect p (fun s => sq (i_N_warm s)) = ((2 * G_warm) * kB_T_amb) / dt)
    (h_var_c : m64_ensExpect p (fun s => sq (i_N_cold s)) = ((2 * G_cold) * kB_T_cold) / dt)
    (h_uncorr_vw : m64_ensExpect p (fun s => v0 s * i_N_warm s) = 0)
    (h_uncorr_vc : m64_ensExpect p (fun s => v0 s * i_N_cold s) = 0)
    (h_uncorr_wc : m64_ensExpect p (fun s => i_N_warm s * i_N_cold s) = 0)
    (h_step : ∀ s : Fin Omega,
      v1 s = ((2 * C - dt * (G_warm + G_cold)) / (2 * C + dt * (G_warm + G_cold))) * v0 s +
             ((2 * dt) / (2 * C + dt * (G_warm + G_cold))) * (i_N_warm s + i_N_cold s)) :
    let G_tot := G_warm + G_cold
    let rho := (2 * C - dt * G_tot) / (2 * C + dt * G_tot)
    let E_curr := m64_ensExpect p (fun s => (C * sq (v0 s)) / 2)
    let E_next := m64_ensExpect p (fun s => (C * sq (v1 s)) / 2)
    let E_cold_eq := (G_warm * kB_T_amb + G_cold * kB_T_cold) / (2 * (G_warm + G_cold))
    E_next = sq rho * E_curr + (1 - sq rho) * E_cold_eq ∧
    (0 : F) ≤ sq rho ∧
    sq rho < 1 ∧
    (E_next = E_curr ↔ E_curr = E_cold_eq)
```

- **Physical & Mathematical Statement**: **Theorem 64.3 (`invented_cold_damped_implicit_midpoint_variance_evolution`)**: **Implicit-Midpoint Dual-Port Cold-Damped Stochastic Energy Evolution (Zero `dt`-Discretization Error)**: Over any constructive finite ensemble `p : Fin Omega → F`, for uncorrelated Johnson-Nyquist sources `E[i_N_warm²] = (2 G_warm kB_T_amb) / dt` and `E[i_N_cold²] = (2 G_cold kB_T_cold) / dt` (`E[v0 · i_N_warm] = 0`, `E[v0 · i_N_cold] = 0`, `E[i_N_warm · i_N_cold] = 0`), the capacitor mode energy `E = E[(C / 2) v²]` evolves with **zero `dt`-discretization error** according to: `E_next = sq rho * E_curr + (1 - sq rho) * E_cold_eq`, where `rho = (2 * C - dt * G_tot) / (2 * C + dt * G_tot)` (`0 ≤ sq rho < 1` for all `C, dt, G_tot > 0`) and `E_cold_eq = (G_warm * kB_T_amb + G_cold * kB_T_cold) / (2 * (G_warm + G_cold))`!
- **Proof Mechanism**: Constructive 54-line `Init`-only proof using strict ordered-field positivity closure (`OrderedField.mul_pos`, `add_pos`, `div_pos`), explicit `calc` equational chain. Invokes `m64_ensExpect`, `m64_ensExpect_dual_port_sq`, `m64_add_div`, `m64_ensExpect_cap_energy`, `m64_zero_dt_error_fdt_cancellation`, `m64_cayley_contraction_identity`, `m64_eq_of_mul_left_cancel`.

#### 5.50 `invented_constructive_four_point_rademacher_nyquist_realization` — **Theorem 64.4** (Lines `60073–60150`, Slice `L740–L817`)

```lean
theorem invented_constructive_four_point_rademacher_nyquist_realization
    (v0_det sigma_warm sigma_cold : F) :
    let p : Fin 4 → F := m64_rademacherPairProb
    let iw : Fin 4 → F := m64_rademacherNoiseWarm sigma_warm
    let ic : Fin 4 → F := m64_rademacherNoiseCold sigma_cold
    (∀ s : Fin 4, (0 : F) ≤ p s) ∧
    finSum 4 p = 1 ∧
    m64_ensExpect p iw = 0 ∧
    m64_ensExpect p ic = 0 ∧
    m64_ensExpect p (fun s => v0_det * iw s) = 0 ∧
    m64_ensExpect p (fun s => v0_det * ic s) = 0 ∧
    m64_ensExpect p (fun s => iw s * ic s) = 0 ∧
    m64_ensExpect p (fun s => sq (iw s)) = sq sigma_warm ∧
    m64_ensExpect p (fun s => sq (ic s)) = sq sigma_cold
```

- **Physical & Mathematical Statement**: **Theorem 64.4 (`invented_constructive_four_point_rademacher_nyquist_realization`)**: **Constructive 4-Point Rademacher Finite-Ensemble Nyquist Realization (Zero Measure-Theory Axioms)**: Explicitly constructs a 4-state probability ensemble `Fin 4` (`p(s) = 1/4`) with orthogonal binary Rademacher thermal current realizations `(m64_rademacherNoiseWarm, m64_rademacherNoiseCold)`, proving non-vacuity of all uncorrelated dual-port Johnson-Nyquist covariance hypotheses purely inside `OrderedField F`!
- **Proof Mechanism**: Constructive 64-line `Init`-only proof using finite-sum (`finSum` / `cumTrajectorySum`) linearity, telescoping, and positivity lemmas, strict ordered-field positivity closure (`OrderedField.mul_pos`, `add_pos`, `div_pos`). Invokes `m64_rademacherPairProb`, `m64_add_div`, `m64_div_self`, `m64_finSum_four`, `m64_ensExpect`, `m64_rademacherNoiseWarm`, `m64_rademacherNoiseCold`.

#### 5.51 `invented_room_temperature_cold_damping_subthermal_noise_cooling` — **Theorem 64.5** (Lines `60164–60235`, Slice `L831–L902`)

```lean
theorem invented_room_temperature_cold_damping_subthermal_noise_cooling
    {G_warm G_cold kB_T_amb kB_T_cold : F}
    (hGw : (0 : F) < G_warm) (hGc : (0 : F) < G_cold)
    (hTc_nn : (0 : F) ≤ kB_T_cold) (hT_lt : kB_T_cold < kB_T_amb) :
    let G_tot := G_warm + G_cold
    let E_cold_eq := (G_warm * kB_T_amb + G_cold * kB_T_cold) / (2 * G_tot)
    let dE_cooling := (G_cold * (kB_T_amb - kB_T_cold)) / (2 * G_tot)
    G_warm < G_tot ∧
    kB_T_amb / 2 - E_cold_eq = dE_cooling ∧
    (0 : F) < dE_cooling ∧
    E_cold_eq < kB_T_amb / 2 ∧
    E_cold_eq - kB_T_cold / 2 = (G_warm * (kB_T_amb - kB_T_cold)) / (2 * G_tot) ∧
    (0 : F) < E_cold_eq
```

- **Physical & Mathematical Statement**: **Theorem 64.5 (`invented_room_temperature_cold_damping_subthermal_noise_cooling`)**: **Simultaneous Bandwidth Widening AND Cryogenic Sub-`k_B T_amb` Mode Cooling on a `300 K` Workbench**: Whenever `0 < G_warm`, `0 < G_cold`, and `0 ≤ kB_T_cold < kB_T_amb`, coupling the cold-damping conductance `G_cold` onto a room-temperature (`300 K`) resonator/sensor simultaneously achieves: 1. **Strict Bandwidth Widening** (`G_warm < G_tot = G_warm + G_cold`, faster transient settling!), 2. **Exact Cooling Reduction Formula**: `kB_T_amb / 2 - E_cold_eq = (G_cold * (kB_T_amb - kB_T_cold)) / (2 * G_tot) > 0`, 3. **Strict Sub-Thermal Noise Floor Shattering**: `E_cold_eq < kB_T_amb / 2` (mode energy strictly below room-temperature equipartition!), 4. **Exact Residual Above Cold-Bath Floor**: `E_cold_eq - kB_T_cold / 2 = (G_warm * (kB_T_amb - kB_T_cold)) / (2 * G_tot) > 0` and `(0 : F) < E_cold_eq`.
- **Proof Mechanism**: Constructive 59-line `Init`-only proof using strict ordered-field positivity closure (`OrderedField.mul_pos`, `add_pos`, `div_pos`), explicit `calc` equational chain. Invokes `m64_mul_div_mul_left`, `m64_sub_div`.

#### 5.52 `invented_zero_kelvin_noiseless_port_arbitrary_cryogenic_floor_approach` — **Theorem 64.6** (Lines `60245–60305`, Slice `L912–L972`)

```lean
theorem invented_zero_kelvin_noiseless_port_arbitrary_cryogenic_floor_approach
    {G_warm G_cold1 G_cold2 G_cold kB_T_amb E_target : F}
    (hGw : (0 : F) < G_warm) (hTamb : (0 : F) < kB_T_amb)
    (hGc1 : (0 : F) < G_cold1) (hGc12 : G_cold1 < G_cold2)
    (hEt_pos : (0 : F) < E_target) (hEt_lt : E_target < kB_T_amb / 2)
    (hGc_thresh : (G_warm * (kB_T_amb - 2 * E_target)) / (2 * E_target) < G_cold) :
    let E0 (Gc : F) := (G_warm * kB_T_amb + Gc * (0 : F)) / (2 * (G_warm + Gc))
    E0 G_cold1 = (G_warm / (G_warm + G_cold1)) * (kB_T_amb / 2) ∧
    E0 G_cold2 < E0 G_cold1 ∧
    (0 : F) < G_cold ∧
    E0 G_cold < E_target
```

- **Physical & Mathematical Statement**: **Theorem 64.6 (`invented_zero_kelvin_noiseless_port_arbitrary_cryogenic_floor_approach`)**: **Arbitrary Cryogenic Approach to the `0 K` Noise Floor on a `300 K` PCB (`kB_T_cold = 0`, `G_cold ≫ G_warm`)**: When `kB_T_cold = 0` (noiseless cold termination or ideal zero-noise capacitive feedback): 1. `E_cold_eq(G_cold) = (G_warm / (G_warm + G_cold)) * (kB_T_amb / 2)`, 2. Increasing `G_cold1 < G_cold2` strictly cools the mode further (`E_cold_eq(G_cold2) < E_cold_eq(G_cold1)`), 3. For ANY arbitrarily small cryogenic target energy `0 < E_target < kB_T_amb / 2`, choosing any `G_cold > (G_warm * (kB_T_amb - 2 * E_target)) / (2 * E_target)` guarantees `(0 : F) < G_cold` AND drives the `300 K` PCB mode strictly below `E_target` (`E_cold_eq < E_target`)!
- **Proof Mechanism**: Constructive 50-line `Init`-only proof using strict ordered-field positivity closure (`OrderedField.mul_pos`, `add_pos`, `div_pos`). Invokes `m64_div_mul_div`, `m64_div_lt_div_of_pos_left`, `m64_add_lt_add_right`, `m64_div_lt_div_of_pos_right`.

#### 5.53 `invented_cold_damping_multi_step_geometric_cooling` — **Theorem 64.7** (Lines `60318–60388`, Slice `L985–L1055`)

```lean
theorem invented_cold_damping_multi_step_geometric_cooling
    {C dt G_tot E_cold_eq kB_T_amb : F}
    (hC : (0 : F) < C) (hdt : (0 : F) < dt) (hG : (0 : F) < G_tot)
    (E : Nat → F)
    (h_step : ∀ k : Nat,
      E (k + 1) =
        sq ((2 * C - dt * G_tot) / (2 * C + dt * G_tot)) * E k +
        (1 - sq ((2 * C - dt * G_tot) / (2 * C + dt * G_tot))) * E_cold_eq) :
    let rho := (2 * C - dt * G_tot) / (2 * C + dt * G_tot)
    (0 : F) ≤ sq rho ∧
    sq rho < 1 ∧
    (∀ K : Nat, E K - E_cold_eq = m64_powF (sq rho) K * (E 0 - E_cold_eq)) ∧
    (E 0 = kB_T_amb / 2 → E_cold_eq < kB_T_amb / 2 →
      ∀ K : Nat,
        E_cold_eq ≤ E (K + 1) ∧
        E (K + 1) ≤ E K ∧
        E (K + 1) < kB_T_amb / 2)
```

- **Physical & Mathematical Statement**: **Theorem 64.7 (`invented_cold_damping_multi_step_geometric_cooling`)**: **Multi-Step Geometric Cooling Convergence Across `K` Implicit-Midpoint Steps**: For any energy sequence `E : Nat → F` evolving via `E (k + 1) = sq rho * E k + (1 - sq rho) * E_cold_eq` with `rho = (2 * C - dt * G_tot) / (2 * C + dt * G_tot)` (`C, dt, G_tot > 0`): 1. Exact `K`-step closed-form error contraction: `E K - E_cold_eq = m64_powF (sq rho) K * (E 0 - E_cold_eq)`, 2. Uniform contraction rate `(0 : F) ≤ sq rho ∧ sq rho < 1`, 3. Starting from room-temperature thermal equilibrium `E 0 = kB_T_amb / 2 > E_cold_eq`, every step `K + 1` (`K ≥ 0`) sits monotonically inside the cryogenic window `E_cold_eq ≤ E (K + 1) ∧ E (K + 1) ≤ E K` AND strictly shatters the `300 K` thermal floor from the very first step onward (`E (K + 1) < kB_T_amb / 2`)!
- **Proof Mechanism**: Constructive 54-line `Init`-only proof using structural induction over `Nat` steps/stages, strict ordered-field positivity closure (`OrderedField.mul_pos`, `add_pos`, `div_pos`), explicit `calc` equational chain. Invokes `m64_cayley_contraction_identity`, `m64_powF`, `hyst_sub_nonneg_iff`, `m64_powF_nonneg`, `m64_powF_succ_le`, `m64_powF_succ_lt_one`.

#### 5.54 `invented_lossless_transmission_line_wave_port_radiative_cold_damper` — **Theorem 64.8** (Lines `60402–60475`, Slice `L1069–L1142`)

```lean
theorem invented_lossless_transmission_line_wave_port_radiative_cold_damper {Omega : Nat}
    {Y_0 G_warm kB_T_amb kB_T_rad dt v_fwd_det v_rev_det : F}
    (hY0 : (0 : F) < Y_0) (hGw : (0 : F) < G_warm) (hdt : (0 : F) < dt)
    (hTrad_nn : (0 : F) ≤ kB_T_rad) (hTrad_lt : kB_T_rad < kB_T_amb)
    (p v_rev : Fin Omega → F)
    (h_wave_var : m64_ensExpect p (fun s => sq (v_rev s)) = kB_T_rad / ((2 * Y_0) * dt)) :
    let v_port := v_fwd_det + v_rev_det
    let i_port := Y_0 * (v_fwd_det - v_rev_det)
    let i_N_rad := fun s : Fin Omega => (2 * Y_0) * v_rev s
    let E_wave_eq := (G_warm * kB_T_amb + Y_0 * kB_T_rad) / (2 * (G_warm + Y_0))
    let E_wave_zero := (G_warm * kB_T_amb + Y_0 * (0 : F)) / (2 * (G_warm + Y_0))
    i_port = Y_0 * v_port - (2 * Y_0) * v_rev_det ∧
    m64_ensExpect p (fun s => sq (i_N_rad s)) = ((2 * Y_0) * kB_T_rad) / dt ∧
    E_wave_eq < kB_T_amb / 2 ∧
    (G_warm < Y_0 → 2 * G_warm < G_warm + Y_0 ∧ E_wave_zero < kB_T_amb / 4)
```

- **Physical & Mathematical Statement**: **Theorem 64.8 (`invented_lossless_transmission_line_wave_port_radiative_cold_damper`)**: **Lossless Characteristic-Admittance Wave-Port / Circulator Radiative Cold-Damper Synthesis**: Coupling a `300 K` sensor node (`C > 0`, intrinsic warm loss `G_warm > 0` at `kB_T_amb`) to a lossless transmission-line / circulator wave-port of characteristic admittance `Y_0 > 0` (`v = v_fwd + v_rev`, `i_port = Y_0 * (v_fwd - v_rev)`) whose incoming wave `v_rev` arrives from a remote cold sky-horn or cryogenic termination at `0 ≤ kB_T_rad < kB_T_amb`: 1. Synthesizes exact Norton damping current `i_port = Y_0 * v - 2 * Y_0 * v_rev` (`G_cold = Y_0 > 0`), 2. Maps incoming wave variance `E[v_rev²] = kB_T_rad / ((2 * Y_0) * dt)` identically to Nyquist current variance `E[(2 * Y_0 * v_rev)²] = ((2 * Y_0) * kB_T_rad) / dt`, 3. Cools steady-state capacitor energy strictly below `kB_T_amb / 2`, AND when over-coupled (`G_warm < Y_0`) into a noiseless wave sink (`kB_T_rad = 0`), shatters **half** the room-temperature floor (`E_wave_eq < kB_T_amb / 4`) while more than doubling bandwidth (`2 * G_warm < G_warm + Y_0`)!
- **Proof Mechanism**: Constructive 59-line `Init`-only proof using strict ordered-field positivity closure (`OrderedField.mul_pos`, `add_pos`, `div_pos`), explicit `calc` equational chain. Invokes `m64_two_mul`, `m64_ensExpect`, `m64_ensExpect_congr`, `m64_sq_mul`, `m64_ensExpect_const_mul`, `m64_mul_div_assoc`, `m64_mul_div_mul_left`.

#### 5.55 `invented_capacitive_differentiator_feedback_loop_conductance_synthesis` — **Theorem 64.9** (Lines `60488–60544`, Slice `L1155–L1211`)

```lean
theorem invented_capacitive_differentiator_feedback_loop_conductance_synthesis
    {C_s C_fb A_v G_fb G_warm dt v0 v1 i_in S_en kB_T_amb : F}
    (hCs : (0 : F) < C_s) (hCfb : (0 : F) ≤ C_fb)
    (hAv : (0 : F) < A_v) (hGfb : (0 : F) < G_fb)
    (hSen_nn : (0 : F) ≤ S_en)
    (hSen_low : S_en < (2 * kB_T_amb) / (A_v * G_fb))
    (h_node_kcl :
      C_s * (v1 - v0) + C_fb * ((v1 - (-A_v * v1)) - (v0 - (-A_v * v0))) +
        dt * (G_warm * ((v1 + v0) / 2) + G_fb * (-(-A_v * ((v1 + v0) / 2)))) =
      dt * i_in) :
    let C_tot := C_s + (1 + A_v) * C_fb
    let G_act := A_v * G_fb
    let kB_T_eff_fb := (G_act * S_en) / 2
    (0 : F) < C_tot ∧
    (0 : F) < G_act ∧
    C_tot * (v1 - v0) + dt * ((G_warm + G_act) * ((v1 + v0) / 2)) = dt * i_in ∧
    (2 * G_act) * kB_T_eff_fb = sq G_act * S_en ∧
    (0 : F) ≤ kB_T_eff_fb ∧
    kB_T_eff_fb < kB_T_amb
```

- **Physical & Mathematical Statement**: **Theorem 64.9 (`invented_capacitive_differentiator_feedback_loop_conductance_synthesis`)**: **Capacitive Differentiator / Transconductance Feedback Loop Conductance & Effective Temperature Synthesis**: Formalizes the concrete `300 K` benchtop active cold-damper circuit on sensor capacitor `C_s > 0`: 1. An inverting low-noise sense amplifier `v_amp = -A_v * v` (`A_v > 0`) driving feedback transconductance / differentiator-integrator transfer `G_fb > 0` alongside feedback capacitor `C_fb ≥ 0` transforms discrete implicit-midpoint node KCL into a damped tank with Miller capacitance `C_tot = C_s + (1 + A_v) * C_fb > 0` and synthesized active damping conductance `G_act = A_v * G_fb > 0` (zero `300 K` physical damping resistor on the sensor node!), 2. Amplifier input-referred voltage noise spectral density `S_en ≥ 0` injected through `G_act` exhibits effective cold-damping noise temperature `kB_T_eff_fb = (G_act * S_en) / 2`, satisfying `0 ≤ kB_T_eff_fb < kB_T_amb` whenever `S_en < (2 * kB_T_amb) / (A_v * G_fb)`!
- **Proof Mechanism**: Constructive 38-line `Init`-only proof using strict ordered-field positivity closure (`OrderedField.mul_pos`, `add_pos`, `div_pos`), explicit `calc` equational chain. Invokes `m64_div_nonneg`, `m64_div_lt_div_of_pos_right`.

#### 5.56 `invented_capacitive_feedback_active_cold_damper_snr_and_cooling` — **Theorem 64.10** (Lines `60561–60657`, Slice `L1228–L1324`)

```lean
theorem invented_capacitive_feedback_active_cold_damper_snr_and_cooling
    {C_tot G_warm A_v G_fb kB_T_amb kB_T_eff_fb I_sig : F}
    (hC : (0 : F) < C_tot) (hGw : (0 : F) < G_warm)
    (hAv : (0 : F) < A_v) (hGfb : (0 : F) < G_fb)
    (hTeff_nn : (0 : F) ≤ kB_T_eff_fb) (hTeff_lt : kB_T_eff_fb < kB_T_amb)
    (hIsig : I_sig ≠ 0) :
    let G_act := A_v * G_fb
    let G_tot := G_warm + G_act
    let Var_v_active := (G_warm * kB_T_amb + G_act * kB_T_eff_fb) / (C_tot * G_tot)
    let S_I_active := 2 * (G_warm * kB_T_amb + G_act * kB_T_eff_fb)
    let S_I_passive_matched := (2 * G_tot) * kB_T_amb
    let V_sig_dc := I_sig / G_tot
    let S_v_active_dc := S_I_active / sq G_tot
    let SNR_active := sq V_sig_dc / S_v_active_dc
    let SNR_passive_matched := sq I_sig / S_I_passive_matched
    let SNR_active_noiseless := sq I_sig / (2 * (G_warm * kB_T_amb + G_act * (0 : F)))
    let SNR_intrinsic_undamped := sq I_sig / ((2 * G_warm) * kB_T_amb)
    G_warm < G_tot ∧
    Var_v_active < kB_T_amb / C_tot ∧
    SNR_active = sq I_sig / S_I_active ∧
    SNR_passive_matched < SNR_active ∧
    SNR_active / SNR_passive_matched =
      (G_tot * kB_T_amb) / (G_warm * kB_T_amb + G_act * kB_T_eff_fb) ∧
    SNR_active_noiseless = SNR_intrinsic_undamped
```

- **Physical & Mathematical Statement**: **Theorem 64.10 (`invented_capacitive_feedback_active_cold_damper_snr_and_cooling`)**: **Capacitive Velocity-Feedback Active Cold-Damper Sub-Thermal Variance & SNR Superiority Theorem**: For a room-temperature sensor (`C_tot > 0`, intrinsic loss `G_warm > 0` at `kB_T_amb`) driven by force/current signal `I_sig ≠ 0` and actively damped by capacitive-feedback transconductance `G_act = A_v * G_fb > 0` with feedback noise temperature `0 ≤ kB_T_eff_fb < kB_T_amb`: 1. **Bandwidth Widening**: `G_warm < G_warm + G_act`, 2. **Sub-Thermal Integrated Voltage Variance**: `Var_v_active = (G_warm * kB_T_amb + G_act * kB_T_eff_fb) / (C_tot * (G_warm + G_act)) < kB_T_amb / C_tot`, 3. **Strict Force/Current SNR Improvement over Bandwidth-Matched Passive Warm Damping**: Compared against a `300 K` passive resistor damped to the **exact same wide bandwidth `G_warm + G_act`**, `SNR_passive_matched_bw < SNR_active_cold_damped` with exact gain ratio `SNR_active_cold_damped / SNR_passive_matched_bw = ((G_warm + G_act) * kB_T_amb) / (G_warm * kB_T_amb + G_act * kB_T_eff_fb)`, 4. **100% Intrinsic SNR Preservation in the Noiseless Feedback Limit (`kB_T_eff_fb = 0`)**: `SNR_active_noiseless = sq I_sig / ((2 * G_warm) * kB_T_amb) = SNR_intrinsic_undamped` independent of `A_v` and `G_fb`!
- **Proof Mechanism**: Constructive 73-line `Init`-only proof using nonzero denominator clearing (`eq_of_mul_right_cancel` / `div_mul_cancel`), sum-of-squares positivity (`sq_nonneg` / `sq_pos_of_ne_zero`), strict ordered-field positivity closure (`OrderedField.mul_pos`, `add_pos`, `div_pos`). Invokes `m64_div_lt_div_of_pos_right`, `m64_mul_div_mul_left`, `m64_div_mul_div`, `m64_sq_div`, `m64_div_lt_div_of_pos_left`, `m64_mul_div_mul_right`.

#### 5.57 `invented_cold_damping_clausius_entropy_export_compliance` — **Theorem 64.11** (Lines `60672–60849`, Slice `L1339–L1516`)

```lean
theorem invented_cold_damping_clausius_entropy_export_compliance {Omega : Nat}
    {G_warm G_cold kB_T_amb kB_T_cold dt : F}
    (hGw : (0 : F) < G_warm) (hGc : (0 : F) < G_cold) (hdt : (0 : F) < dt)
    (hTc_pos : (0 : F) < kB_T_cold) (hT_lt : kB_T_cold < kB_T_amb)
    (p v i_N_warm i_N_cold : Fin Omega → F)
    (h_var_w : m64_ensExpect p (fun s => sq (i_N_warm s)) = ((2 * G_warm) * kB_T_amb) / dt)
    (h_var_c : m64_ensExpect p (fun s => sq (i_N_cold s)) = ((2 * G_cold) * kB_T_cold) / dt)
    (h_uncorr : m64_ensExpect p (fun s => i_N_warm s * i_N_cold s) = 0)
    (h_kcl : ∀ s : Fin Omega, (G_warm + G_cold) * v s = i_N_warm s + i_N_cold s) :
    let G_tot := G_warm + G_cold
    let P_export := m64_ensExpect p (fun s => v s * (i_N_warm s - G_warm * v s))
    let P_cold_abs := m64_ensExpect p (fun s => v s * (G_cold * v s - i_N_cold s))
    let dS_univ := (dt * P_export) * ((1 : F) / kB_T_cold - (1 : F) / kB_T_amb)
    P_cold_abs = P_export ∧
    P_export = (((2 * G_warm) * G_cold) / (sq G_tot * dt)) * (kB_T_amb - kB_T_cold) ∧
    (0 : F) < P_export ∧
    dS_univ = (((2 * G_warm) * G_cold) / sq G_tot) *
                (sq (kB_T_amb - kB_T_cold) / (kB_T_amb * kB_T_cold)) ∧
    (0 : F) < dS_univ
```

- **Physical & Mathematical Statement**: **Theorem 64.11 (`invented_cold_damping_clausius_entropy_export_compliance`)**: **Second-Law Clausius Compliance of Benchtop Electronic / Radiative Mode Cooling**: Proves why cooling a `300 K` room-temperature circuit mode strictly below `300 K` does NOT violate the Second Law of Thermodynamics: 1. Under dual-port stochastic node KCL `(G_warm + G_cold) * v(s) = i_N_warm(s) + i_N_cold(s)` with uncorrelated Nyquist sources (`E[i_N_warm²] = (2 G_warm kB_T_amb) / dt`, `E[i_N_cold²] = (2 G_cold kB_T_cold) / dt`, `E[i_N_warm · i_N_cold] = 0`), net stochastic fluctuation power is continuously extracted from the warm `300 K` port into the cold port: `P_export = E[v · (i_N_warm - G_warm v)] = E[v · (G_cold v - i_N_cold)]` `         = ((2 * G_warm * G_cold) / (sq G_tot * dt)) * (kB_T_amb - kB_T_cold) > 0`! 2. Across step `dt > 0` with `0 < kB_T_cold < kB_T_amb`, total universe Clausius entropy change `dS_univ = dt * P_export * (1 / kB_T_cold - 1 / kB_T_amb)` equals the positive-definite square `((2 * G_warm * G_cold) / sq G_tot) * (sq (kB_T_amb - kB_T_cold) / (kB_T_amb * kB_T_cold)) > 0`!
- **Proof Mechanism**: Constructive 159-line `Init`-only proof using nonzero denominator clearing (`eq_of_mul_right_cancel` / `div_mul_cancel`), sum-of-squares positivity (`sq_nonneg` / `sq_pos_of_ne_zero`), strict ordered-field positivity closure (`OrderedField.mul_pos`, `add_pos`, `div_pos`), explicit `calc` equational chain. Invokes `m64_ensExpect`, `m64_ensExpect_congr`, `m64_eq_of_mul_left_cancel`, `m64_mul_div_assoc`, `m64_sub_div`, `m64_div_mul_div`, `m64_ensExpect_const_mul`.

#### 5.58 `invented_active_benchtop_cold_damper_dc_bias_second_law_closure` — **Theorem 64.12** (Lines `60864–61046`, Slice `L1531–L1713`)

```lean
theorem invented_active_benchtop_cold_damper_dc_bias_second_law_closure {Omega : Nat}
    {C dt G_warm G_cold kB_T_amb kB_T_cold P_dc_bias : F}
    (hC : (0 : F) < C) (hdt : (0 : F) < dt)
    (hGw : (0 : F) < G_warm) (hGc : (0 : F) < G_cold)
    (hTc_nn : (0 : F) ≤ kB_T_cold) (hT_lt : kB_T_cold < kB_T_amb)
    (hPdc : (0 : F) < P_dc_bias)
    (p v0 v_mid i_N_warm i_N_cold : Fin Omega → F)
    (h_var_w : m64_ensExpect p (fun s => sq (i_N_warm s)) = ((2 * G_warm) * kB_T_amb) / dt)
    (h_var_c : m64_ensExpect p (fun s => sq (i_N_cold s)) = ((2 * G_cold) * kB_T_cold) / dt)
    (h_uncorr_vw : m64_ensExpect p (fun s => v0 s * i_N_warm s) = 0)
    (h_uncorr_vc : m64_ensExpect p (fun s => v0 s * i_N_cold s) = 0)
    (h_uncorr_wc : m64_ensExpect p (fun s => i_N_warm s * i_N_cold s) = 0)
    (h_steady_v0 :
      m64_ensExpect p (fun s => (C * sq (v0 s)) / 2) =
        (G_warm * kB_T_amb + G_cold * kB_T_cold) / (2 * (G_warm + G_cold)))
    (h_vmid : ∀ s : Fin Omega,
      v_mid s = ((2 * C) / (2 * C + dt * (G_warm + G_cold))) * v0 s +
                (dt / (2 * C + dt * (G_warm + G_cold))) * (i_N_warm s + i_N_cold s)) :
    let G_tot := G_warm + G_cold
    let D := 2 * C + dt * G_tot
    let P_cap_export := m64_ensExpect p (fun s => v_mid s * (G_cold * v_mid s - i_N_cold s))
    let Q_extract := dt * P_cap_export
    let Q_heatsink := dt * (P_cap_export + P_dc_bias)
    let dS_room := Q_heatsink / kB_T_amb - Q_extract / kB_T_amb
    P_cap_export = (((2 * G_warm) * G_cold) / (G_tot * D)) * (kB_T_amb - kB_T_cold) ∧
    (0 : F) < P_cap_export ∧
    (((2 * G_warm) * G_cold) / (G_tot * (2 * (0 : F) + dt * G_tot))) * (kB_T_amb - kB_T_cold) =
      (((2 * G_warm) * G_cold) / (sq G_tot * dt)) * (kB_T_amb - kB_T_cold) ∧
    dS_room = (dt * P_dc_bias) / kB_T_amb ∧
    (0 : F) < dS_room
```

- **Physical & Mathematical Statement**: **Theorem 64.12 (`invented_active_benchtop_cold_damper_dc_bias_second_law_closure`)**: **Finite-Capacitance Implicit-Midpoint Heat-Flux Filter & Active `300 K` Benchtop DC-Bias Second-Law Closure**: Completes the thermodynamic accounting for an all-room-temperature (`300 K`) PCB cold-damper: 1. Across a finite sensor capacitor `C > 0` in cold-damped steady state (`E_curr = E_cold_eq`), the filtered per-step implicit-midpoint stochastic heat flux exported from `G_warm` into the cold-damping port `P_cap_export = E[v_mid · (G_cold v_mid - i_N_cold)]` equals `((2 * G_warm * G_cold) / (G_tot * (2 * C + dt * G_tot))) * (kB_T_amb - kB_T_cold) > 0` (which converges identically to `((2 * G_warm * G_cold) / (sq G_tot * dt)) * (kB_T_amb - kB_T_cold)` in the `C → 0` resistive-shunt limit!), 2. When the cold port is synthesized on a `300 K` workbench by a low-noise amplifier drawing DC supply power `P_dc_bias > 0` and rejecting all extracted fluctuation power plus bias dissipation `Q_heatsink = dt * (P_cap_export + P_dc_bias)` into the `300 K` room heatsink, the net isothermal-room entropy production is `dS_room = (dt * P_dc_bias) / kB_T_amb > 0`!
- **Proof Mechanism**: Constructive 153-line `Init`-only proof using sum-of-squares positivity (`sq_nonneg` / `sq_pos_of_ne_zero`), strict ordered-field positivity closure (`OrderedField.mul_pos`, `add_pos`, `div_pos`), explicit `calc` equational chain. Invokes `m64_ensExpect`, `m64_ensExpect_cap_energy`, `m64_eq_of_mul_left_cancel`, `m64_div_mul_div`, `m64_mul_div_mul_left`, `m64_ensExpect_dual_port_sq`, `m64_add_div`.

## 6. Practical Hardware Engineering Design Rules & Verification Audit Summary

- **Rule 1 (Active Cold-Damper LNA Noise Condition)**: Select an inverting JFET/CMOS front-end LNA whose input-referred voltage noise PSD satisfies $S_{e_n} < \frac{2 k_B T_{\mathrm{amb}}}{A_v G_{\mathrm{fb}}} = \frac{2 k_B T_{\mathrm{amb}}}{G_{\mathrm{act}}}$ (`Theorem 64.9`); this guarantees $T_{\mathrm{eff,fb}} < T_{\mathrm{amb}}$ so every unit of added feedback damping simultaneously widens bandwidth and *cools* integrated voltage variance below $k_B T_{\mathrm{amb}} / C_{\mathrm{tot}}$ (`Theorem 64.10`).
- **Rule 2 (Target Cryogenic Effective Temperature Sizing)**: To cool a $300\text{ K}$ resonator of intrinsic conductance $G_{\mathrm{warm}}$ below target mode energy $E_{\mathrm{target}} = \frac{1}{2} k_B T_{\mathrm{target}}$ using a quiet wave-port or low-noise loop, set $G_{\mathrm{cold}} > G_{\mathrm{warm}} \left(\frac{T_{\mathrm{amb}}}{T_{\mathrm{target}}} - 1\right)$ (`Theorem 64.6`), e.g., $G_{\mathrm{cold}} = 9 G_{\mathrm{warm}}$ cools a $300\text{ K}$ mode to an effective $30\text{ K}$!
- **Rule 3 (Step-Size-Invariant Digital / SPICE Noise Simulation)**: Simulate stochastic circuits with the implicit-midpoint update $v_1 = \rho v_0 + \alpha (i_{N,w} + i_{N,c})$ (`Theorems 64.2–64.3`), which reproduces exact continuum equipartition and cold-damped steady-state variance with **zero $\Delta t$ time-step bias**.
- **Machine-Checked Axiom Audit**: Every public theorem in `Module 64` is audited via `#print axioms` at lines `95435–95492` of `lean/axiomatic_circuits.lean` under stock Lean `4.15.0` with **zero `sorryAx`**, **zero `Classical.choice`**, and **zero custom axioms**.

> **Module Navigation**: [← Previous Module: Module 63 — 8–13 μm Cold-Sky Nighttime Thermoelectric & Thermoradiative Engines (`Module_63_Cold_Sky_Nighttime_Power_Engines.md`)](Module_63_Cold_Sky_Nighttime_Power_Engines.md) · [Theorem Encyclopedia Index (`THEOREM_ENCYCLOPEDIA_INDEX.md`)](../THEOREM_ENCYCLOPEDIA_INDEX.md) · [Next Module: Module 65 — Switch-Free & Tapered Guillemin LC Tsunami-Whip Voltage Boost (`Module_65_Tapered_LC_Tsunami_Voltage_Boost.md`) →](Module_65_Tapered_LC_Tsunami_Voltage_Boost.md)
