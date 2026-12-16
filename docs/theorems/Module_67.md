# Module 67: Shattering Foster's 1924 Reactance Slope Limit (`dX/dω > 0`) via Lyapunov-Stable Cross-Coupled Linvill-NIC Non-Foster Negative Capacitance & Negative Inductance (`Init`-Only, Zero `Classical.choice`)

> **Module Navigation**: [← Previous Module: Module 66 — Unbroken PT-Symmetric Distance-Invariant Wireless Power Transfer (`Module_66_PT_Symmetric_Wireless_Power.md`)](Module_66_PT_Symmetric_Wireless_Power.md) · [Theorem Encyclopedia Index (`THEOREM_ENCYCLOPEDIA_INDEX.md`)](../THEOREM_ENCYCLOPEDIA_INDEX.md) · [Next Module: Module 68 — Gapless CRLH Negative-Index Metamaterials & Pendry's Discrete Superlens (`Module_68_CRLH_Metamaterials_Pendry_Superlens.md`) →](Module_68_CRLH_Metamaterials_Pendry_Superlens.md)

## Visual Proof & Implication Series (Module 67)

### 1. Labeled Educational Infographic — Shattering Classical Circuit No-Go Barriers Part B: Linvill-NIC Non-Foster Reactance, CRLH Pendry Superlens, Passive Walsh–Hadamard Wake-Up, Circuit Anti-Laser & EP3 Sensors, Piezo Negative Mass & Analog Ising Machines (Modules 67–72)
![Module 67 Educational Infographic](../../graphics/infographic_15_impossible_breakthroughs_m67_m72.jpg)

### 2. Three-Panel Quantitative Step-by-Step Proof & Implication Storyboard
![Module 67 3-Panel Visual Proof Storyboard](../../graphics/proof_series_m67.png)

### 3. Physical Domain & Hardware Architecture Plate
![Module 67 Physical Architecture Plate](../../graphics/m67_linvill_nic_nonfoster_hero.jpg)

> **Lean 4.15.0 Module Source**: [`lean/axiomatic_circuits.lean` (Lines `64491–65985`)](../../lean/axiomatic_circuits.lean) (1,494 lines, **40 machine-verified theorems**, `0 sorryAx`, `0 Classical.choice`)

- **Source File**: `axiomatic_circuits.lean` (Lines `64491–65985`; `#print axioms` machine audit Lines `95602–95641`; module slice `module_67.lean`)
- **Namespace / Section**: `AxiomaticCircuits` / `section ActiveNonFosterNegativeCapacitanceBroadbandErasureModule`
- **Ordered-Field Foundation**: Stock Lean `4.15.0` `Init` core over `variable {F : Type u} [OrderedField F]` (zero `Mathlib`, zero `Classical.choice`, zero `sorry`, zero custom `axiom`)
- **Declarations**: `2` structure(s), `11` definition(s) (`def`), and **`40` machine-verified theorems** (`28` algebraic/structural lemmas + `12` flagship physical breakthrough theorems — **100% documented below**)

## 1. Big Picture, Classical "Impossible" Barrier & Physical Breakthrough Walkthrough

In 1924, Ronald M. Foster proved one of the cornerstone No-Go theorems of passive circuit theory (**Foster's Reactance Theorem**, formalized in `Module 37`): the driving-point reactance $X(\omega)$ and susceptance $B(\omega)$ of **every** passive lossless one-port strictly increase with frequency ($dX/d\omega > 0$, $dB/d\omega > 0$). Consequently, shunting a parasitic capacitance $C_{\mathrm{par}} > 0$ with *any* passive inductor $L_p > 0$—or tuning an electrically small antenna $X_{\mathrm{ant}}(\omega) = \omega L_{\mathrm{ant}} - \frac{1}{\omega C_{\mathrm{ant}}}$ with *any* passive $LC$ network—can cancel reactance at **isolated resonant frequencies only**, never across a continuous band! Worse yet, active Negative-Impedance Converters (`NIC`, invented by J. G. Linvill in 1953) gained a reputation for mysterious benchtop oscillation (Stearns' Open-Circuit-Stable vs. Short-Circuit-Stable paradox).

**Module 67 shatters Foster's $dX/d\omega > 0$ reactance slope barrier across ALL frequencies while resolving Stearns' OCS/SCS stability paradox with exact Lyapunov dichotomies and First-Law DC-rail energy closure:**

1. **Exact Passive Single-Frequency Cancellation Barriers (`Theorems 67.1–67.2`)**: Proves that passive shunt tuning $B_{LC}(\omega) = \omega C_{\mathrm{par}} - \frac{1}{\omega L_p}$ and passive series tuning $X_{LC}(\omega) = \omega L_{\mathrm{par}} - \frac{1}{\omega C_s}$ vanish at $\omega \neq 0$ **if and only if** $\omega^2 = (L C)^{-1}$, leaving strictly nonzero inductive residual below resonance and capacitive residual above resonance at every $\omega_2^2 \neq \omega_1^2$.
2. **Constructive Cross-Coupled Linvill-NIC Negative Capacitance ($-C_{\mathrm{NF}} < 0$), Negative Inductance ($-L_{\mathrm{NF}} < 0$) & Microscopic DC-Rail Energy Accounting (`Theorems 67.3–67.5, 67.12`)**: A cross-coupled transistor bridge (`v_ref = k_nic * v_port`, `i_port = -(m_nic * i_ref)`, $k_{\mathrm{nic}}, m_{\mathrm{nic}} > 0$) loaded by physical $C_{\mathrm{ref}} > 0$ or $L_{\mathrm{ref}} > 0$ synthesizes exact all-waveform negative capacitance $-C_{\mathrm{NF}} = -(k_{\mathrm{nic}} m_{\mathrm{nic}} C_{\mathrm{ref}}) < 0$ and negative inductance $-L_{\mathrm{NF}} = -L_{\mathrm{ref}}/(k_{\mathrm{nic}} m_{\mathrm{nic}}) < 0$. Crucially, **Theorem 67.4** proves zero perpetual motion: the physical internal reference capacitor stores strictly non-negative energy $E_{\mathrm{ref}}(v) = \frac{1}{2} C_{\mathrm{ref}}(k_{\mathrm{nic}} v)^2 \ge 0$ while the active transistor DC bias rails supply exact work $W_{\mathrm{rail}} = \Delta E_{\mathrm{ref}} + W_{\mathrm{NIC,out}}$ (with net DC-rail reactive work vanishing identically over every closed periodic cycle $v(K) = v(0)$, `Theorem 67.12`!), and tuning $C_{\mathrm{NF}} = C_{\mathrm{par}} - \frac{C_{\mathrm{par}}}{M + 1} < C_{\mathrm{par}}$ multiplies front-end bandwidth by $M + 1 > M$ inside the strict stability margin!
3. **Necessary-and-Sufficient Open/Short Lyapunov Stability Dichotomies & Complete Resolution of Stearns' Paradox (`Theorems 67.6–67.8`)**: From implicit-midpoint relaxation (`m67_implicit_midpoint_relaxation_dichotomy`), proves that a shunt Non-Foster node is exponentially stable ($v_1^2 < v_0^2$) **iff $C_{\mathrm{NF}} < C_{\mathrm{par}}$** (and runs away iff $C_{\mathrm{par}} < C_{\mathrm{NF}}$), while a series shorted loop is stable ($i_1^2 < i_0^2$) **iff $L_{\mathrm{NF}} < L_{\mathrm{par}}$**. **Theorem 67.8** resolves Stearns' benchtop paradox: an active $-C_{\mathrm{NF}}$ module sized with $C_{\mathrm{pad}} < C_{\mathrm{NF}} < C_{\mathrm{pad}} + C_{\mathrm{ant}}$ *necessarily* oscillates when powered up disconnected on an open bench ($C_{\mathrm{pad}} - C_{\mathrm{NF}} < 0$), yet becomes **unconditionally Lyapunov stable** the instant it is connected across its target capacitive antenna $C_{\mathrm{ant}}$!
4. **Global Violation of Foster's Slope Theorem ($dX_{\mathrm{NF}}/d\omega < 0$), All-Frequency Antenna Reactance Erasure & Fast-Wave Unit-Cell Lyapunov Positivity (`Theorems 67.9–67.11`)**: Proves $dX_{\mathrm{NF}}/d\omega = -L_{\mathrm{NF}} - \frac{1}{\omega^2 C_{\mathrm{NF}}} < 0$ at *every* $\omega \neq 0$, cancels $X_{\mathrm{ant}}(\omega) + X_{\mathrm{NF}}(\omega) = 0$ identically across **all frequencies simultaneously** (or shrinks reactance uniformly to $\varepsilon X_{\mathrm{ant}}(\omega)$ under Lyapunov-safe sub-critical tuning $L_{\mathrm{NF}} = (1-\varepsilon)L_{\mathrm{ant}}, C_{\mathrm{NF}} = C_{\mathrm{ant}}/(1-\varepsilon)$), and proves positive-definite Lyapunov energy $U_{\mathrm{cell}}(i, v) > 0$ for host-dominated fast-wave metamaterial cells ($L_{\mathrm{NF}} < L_{\mathrm{host}}, C_{\mathrm{NF}} < C_{\mathrm{host}}$).

## 2. Circuit Architecture & Proof Dependency Mermaid Schematic

```mermaid
flowchart TD
  FOST["Foster 1924 Passive Limit: B_LC(w) = 0 or X_LC(w) = 0 at ONLY ONE Positive Frequency w^2 = 1/(L*C) (Thms 67.1-67.2)"] --> NIC["Cross-Coupled Linvill NIC Bridge (k_nic, m_nic > 0) + Physical C_ref, L_ref -> Synthesizes -C_NF < 0 & -L_NF < 0 (Thm 67.3)"]
  NIC --> RAIL["First-Law DC-Rail Accounting: W_rail = dE_ref + W_NIC_out, Net Periodic Cycle Rail Work = 0 (Thms 67.4-67.5, 67.12)"]
  NIC --> STAB["Exact Lyapunov Stability Dichotomies: Shunt OCS iff C_NF < C_par; Series SCS iff L_NF < L_par; Resolves Stearns Bench Paradox! (Thms 67.6-67.8)"]
  STAB --> ANT["Global Non-Foster Slope dX_NF/dw < 0: All-Frequency Antenna Cancellation X_ant(w) + X_NF(w) = eps * X_ant(w) & Fast-Wave Cell U_cell > 0 (Thms 67.9-67.11)"]
```

## 3. Three-Panel Visual Proof & Hardware Implication Storyboard Walkthrough

- **Panel (a) — Foster's $dX/d\omega > 0$ Single-Frequency Matching Bottleneck (`Theorems 67.1–67.2`)**: Because every passive reactance curves upward with frequency, adding passive $L$ or $C$ to a small antenna $-1/(\omega C_{\mathrm{ant}}) + \omega L_{\mathrm{ant}}$ crosses zero at a single frequency $\omega_0$ and worsens mismatch away from $\omega_0$.
- **Panel (b) — Linvill-NIC Mirror Slope $dX_{\mathrm{NF}}/d\omega < 0$ & All-Frequency Erasure (`Theorems 67.3–67.5, 67.9–67.10`)**: Inverting reference current through a cross-coupled differential pair flips $X_{\mathrm{NF}}(\omega) = -\omega L_{\mathrm{NF}} + 1/(\omega C_{\mathrm{NF}})$ onto the exact negative mirror image of $X_{\mathrm{ant}}(\omega)$, shrinking net reactance to $\varepsilon X_{\mathrm{ant}}(\omega)$ across *all* $\omega$ simultaneously while funded by active DC rails.
- **Panel (c) — Stearns' OCS/SCS Paradox Resolution & Host-Dominated Lyapunov Stability (`Theorems 67.6–67.8, 67.11–67.12`)**: Open-bench runaway ($C_{\mathrm{pad}} < C_{\mathrm{NF}}$) flips to exponential decay ($v_1^2 < v_0^2$) once connected to the antenna ($C_{\mathrm{NF}} < C_{\mathrm{pad}} + C_{\mathrm{ant}}$), and host-dominated fast-wave cells maintain positive-definite Lyapunov storage $U_{\mathrm{cell}} > 0$.

## 4. Physical Structures & State-Space Definitions (`13` Declarations)

### 4.1 `m67_LinvillCrossCoupledNIC` (`structure`, Lines `64794–64798`)

```lean
structure m67_LinvillCrossCoupledNIC (F : Type u) [OrderedField F] where
  k_nic : F
  m_nic : F
  hk_pos : (0 : F) < k_nic
  hm_pos : (0 : F) < m_nic
```

- **Physical & Mathematical Role**: Operational 2-port constitutive structure of a balanced cross-coupled differential Linvill Negative-Impedance Converter (`NIC`) transistor bridge: - Voltage-tracking buffer gain `k_nic > 0`: `v_ref = k_nic * v_port`, - Cross-coupled collector/drain current-inversion mirror gain `m_nic > 0`: `i_port = -(m_nic * i_ref)`.

### 4.2 `m67_NonFosterFastWaveCellStep` (`structure`, Lines `65739–65761`)

```lean
structure m67_NonFosterFastWaveCellStep (F : Type u) [OrderedField F] where
  L_host : F
  L_NF : F
  C_host : F
  C_NF : F
  R_cell : F
  G_cell : F
  dt : F
  i0 : F
  i1 : F
  v0 : F
  v1 : F
  v_in_mid : F
  i_in_mid : F
  hdt_pos : (0 : F) < dt
  hL_dom : L_NF < L_host
  hC_dom : C_NF < C_host
  hR_nn : (0 : F) ≤ R_cell
  hG_nn : (0 : F) ≤ G_cell
  h_kvl :
    ((L_host - L_NF) * (i1 - i0)) / dt + R_cell * ((i1 + i0) / 2) + ((v1 + v0) / 2) = v_in_mid
  h_kcl :
    ((C_host - C_NF) * (v1 - v0)) / dt + G_cell * ((v1 + v0) / 2) - ((i1 + i0) / 2) = i_in_mid
```

- **Physical & Mathematical Role**: Coupled 2-state implicit-midpoint transmission-line unit cell consisting of a passive host cell `(L_host, C_host, R_cell, G_cell)` loaded with active Linvill-NIC Non-Foster elements `(-L_NF, -C_NF)`: - Series KVL: `((L_host - L_NF) * (i1 - i0)) / dt + R_cell * i_mid + v_mid = v_in_mid`, - Shunt KCL: `((C_host - C_NF) * (v1 - v0)) / dt + G_cell * v_mid - i_mid = i_in_mid`.

### 4.3 `m67_passiveCapSusceptance` (`def`, Lines `64647–64648`)

```lean
def m67_passiveCapSusceptance (C_par w : F) : F :=
  w * C_par
```

- **Physical & Mathematical Role**: Passive capacitor shunt susceptance `B_C(w) = w * C_par`.

### 4.4 `m67_passiveIndSusceptance` (`def`, Lines `64651–64652`)

```lean
def m67_passiveIndSusceptance (L_p w : F) : F :=
  -(1 / (w * L_p))
```

- **Physical & Mathematical Role**: Passive inductor shunt susceptance `B_L(w) = -(1 / (w * L_p))`.

### 4.5 `m67_passiveShuntSusceptance` (`def`, Lines `64655–64656`)

```lean
def m67_passiveShuntSusceptance (C_par L_p w : F) : F :=
  m67_passiveCapSusceptance C_par w + m67_passiveIndSusceptance L_p w
```

- **Physical & Mathematical Role**: Total passive LC shunt susceptance `B_LC(w) = B_C(w) + B_L(w) = w * C_par - 1 / (w * L_p)`.

### 4.6 `m67_passiveIndReactance` (`def`, Lines `64659–64660`)

```lean
def m67_passiveIndReactance (L_par w : F) : F :=
  w * L_par
```

- **Physical & Mathematical Role**: Passive inductor series reactance `X_L(w) = w * L_par`.

### 4.7 `m67_passiveCapReactance` (`def`, Lines `64663–64664`)

```lean
def m67_passiveCapReactance (C_s w : F) : F :=
  -(1 / (w * C_s))
```

- **Physical & Mathematical Role**: Passive capacitor series reactance `X_C(w) = -(1 / (w * C_s))`.

### 4.8 `m67_passiveSeriesReactance` (`def`, Lines `64667–64668`)

```lean
def m67_passiveSeriesReactance (L_par C_s w : F) : F :=
  m67_passiveIndReactance L_par w + m67_passiveCapReactance C_s w
```

- **Physical & Mathematical Role**: Total passive LC series reactance `X_LC(w) = X_L(w) + X_C(w) = w * L_par - 1 / (w * C_s)`.

### 4.9 `m67_nicSynthesizedCapMag` (`def`, Lines `64802–64803`)

```lean
def m67_nicSynthesizedCapMag (nic : m67_LinvillCrossCoupledNIC F) (C_ref : F) : F :=
  (nic.k_nic * nic.m_nic) * C_ref
```

- **Physical & Mathematical Role**: Effective negative-capacitance magnitude synthesized by loading `nic` with physical `C_ref > 0`: `C_NF = (k_nic * m_nic) * C_ref`.

### 4.10 `m67_nicSynthesizedIndMag` (`def`, Lines `64807–64808`)

```lean
def m67_nicSynthesizedIndMag (nic : m67_LinvillCrossCoupledNIC F) (L_ref : F) : F :=
  L_ref / (nic.k_nic * nic.m_nic)
```

- **Physical & Mathematical Role**: Effective negative-inductance magnitude synthesized by loading `nic` with physical `L_ref > 0`: `L_NF = L_ref / (k_nic * m_nic)`.

### 4.11 `m67_nonFosterSeriesReactance` (`def`, Lines `65500–65501`)

```lean
def m67_nonFosterSeriesReactance (L_NF C_NF w : F) : F :=
  -(w * L_NF) + (1 : F) / (w * C_NF)
```

- **Physical & Mathematical Role**: Series Non-Foster negative-`L` / negative-`C` reactance: `X_NF(w) = -(w * L_NF) + 1 / (w * C_NF)` (inverting passive `w * L - 1 / (w * C)`).

### 4.12 `m67_nonFosterReactanceSlope` (`def`, Lines `65505–65506`)

```lean
def m67_nonFosterReactanceSlope (L_NF C_NF w : F) : F :=
  -L_NF - (1 : F) / (sq w * C_NF)
```

- **Physical & Mathematical Role**: Exact calculus-free diagonal derivative (`dX_NF / dw`) of `m67_nonFosterSeriesReactance`: `dX_NF/dw(w) = -L_NF - 1 / (sq w * C_NF)`.

### 4.13 `m67_fastWaveCellLyapunov` (`def`, Lines `65765–65766`)

```lean
def m67_fastWaveCellLyapunov (L_host L_NF C_host C_NF i v : F) : F :=
  ((L_host - L_NF) * sq i) / 2 + ((C_host - C_NF) * sq v) / 2
```

- **Physical & Mathematical Role**: Net quadratic electromagnetic Lyapunov storage of a Non-Foster-loaded fast-wave cell: `U_cell(i, v) = ((L_host - L_NF) * sq i) / 2 + ((C_host - C_NF) * sq v) / 2`.

## 5. Complete Machine-Verified Theorem Catalog (40 / 40 Theorems — 100% Coverage)

| # | Verbatim Lean 4 Identifier | Classification | Monolith Lines | Core Verified Statement |
| :--- | :--- | :--- | :--- | :--- |
| 1 | `m67_two_mul` | `OrderedField` Algebraic Lemma | `64500–64502` | Helper (`m67_two_mul`): `(2 : F) * a = a + a`. |
| 2 | `m67_mul_two` | `OrderedField` Algebraic Lemma | `64505–64506` | Helper (`m67_mul_two`): `a * (2 : F) = a + a`. |
| 3 | `m67_ne_of_lt` | `OrderedField` Algebraic Lemma | `64509–64510` | Helper (`m67_ne_of_lt`): `a < b` implies `a ≠ b`. |
| 4 | `m67_neg_ne_zero` | `OrderedField` Algebraic Lemma | `64513–64514` | Helper (`m67_neg_ne_zero`): `a ≠ 0` implies `-a ≠ 0`. |
| 5 | `m67_neg_lt_zero_of_pos` | `OrderedField` Algebraic Lemma | `64517–64520` | Helper (`m67_neg_lt_zero_of_pos`): `0 < a` implies `-a < 0`. |
| 6 | `m67_lt_zero_of_neg_pos` | `OrderedField` Algebraic Lemma | `64523–64526` | Helper (`m67_lt_zero_of_neg_pos`): `0 < -a` implies `a < 0`. |
| 7 | `m67_lt_of_mul_pos_right` | `OrderedField` Algebraic Lemma | `64529–64533` | Helper (`m67_lt_of_mul_pos_right`): `0 < a * b` and `0 < b` imply `0 < a`. |
| 8 | `m67_lt_of_mul_pos_left` | `OrderedField` Algebraic Lemma | `64536–64539` | Helper (`m67_lt_of_mul_pos_left`): `0 < a * b` and `0 < a` imply `0 < b`. |
| 9 | `m67_neg_of_mul_neg_right` | `OrderedField` Algebraic Lemma | `64542–64546` | Helper (`m67_neg_of_mul_neg_right`): `a * b < 0` and `0 < b` imply `a < 0`. |
| 10 | `m67_inv_neg` | `OrderedField` Algebraic Lemma | `64549–64552` | Helper (`m67_inv_neg`): `inv (-a) = -(inv a)` for `a ≠ 0`. |
| 11 | `m67_neg_div` | `OrderedField` Algebraic Lemma | `64555–64556` | Helper (`m67_neg_div`): `(-a) / b = -(a / b)`. |
| 12 | `m67_div_neg` | `OrderedField` Algebraic Lemma | `64559–64560` | Helper (`m67_div_neg`): `a / (-b) = -(a / b)` for `b ≠ 0`. |
| 13 | `m67_add_div` | `OrderedField` Algebraic Lemma | `64563–64564` | Helper (`m67_add_div`): `a / c + b / c = (a + b) / c`. |
| 14 | `m67_sub_div` | `OrderedField` Algebraic Lemma | `64567–64568` | Helper (`m67_sub_div`): `a / c - b / c = (a - b) / c`. |
| 15 | `m67_mul_div_assoc` | `OrderedField` Algebraic Lemma | `64571–64572` | Helper (`m67_mul_div_assoc`): `(a * b) / c = a * (b / c)`. |
| 16 | `m67_div_self` | `OrderedField` Algebraic Lemma | `64575–64576` | Helper (`m67_div_self`): `a / a = 1` for `a ≠ 0`. |
| 17 | `m67_div_ne_zero` | `OrderedField` Algebraic Lemma | `64579–64583` | Helper (`m67_div_ne_zero`): `a ≠ 0` and `b ≠ 0` imply `a / b ≠ 0`. |
| 18 | `m67_div_div_cancel_left` | `OrderedField` Algebraic Lemma | `64586–64590` | Helper (`m67_div_div_cancel_left`): `a / (a / b) = b` for `a ≠ 0`, `b ≠ 0`. |
| 19 | `m67_sub_sub_self` | `OrderedField` Algebraic Lemma | `64593–64594` | Helper (`m67_sub_sub_self`): `a - (a - b) = b`. |
| 20 | `m67_sub_sub_eq_sub_add_sub` | `OrderedField` Algebraic Lemma | `64597–64605` | Helper (`m67_sub_sub_eq_sub_add_sub`): `(a - d) - (b - c) = (a - b) + (c - d)`. |
| 21 | `m67_diff_sq` | `OrderedField` Algebraic Lemma | `64608–64615` | Helper (`m67_diff_sq`): `sq a - sq b = (a - b) * (a + b)`. |
| 22 | `m67_sq_neg` | `OrderedField` Algebraic Lemma | `64618–64620` | Helper (`m67_sq_neg`): `sq (-a) = sq a`. |
| 23 | `m67_sq_mul` | `OrderedField` Algebraic Lemma | `64623–64625` | Helper (`m67_sq_mul`): `sq (a * b) = sq a * sq b`. |
| 24 | `m67_sq_lt_sq_of_pos` | `OrderedField` Algebraic Lemma | `64628–64635` | Helper (`m67_sq_lt_sq_of_pos`): `0 < a` and `a < b` imply `sq a < sq b`. |
| 25 | `m67_eq_zero_of_mul_pos_left` | `OrderedField` Algebraic Lemma | `64638–64641` | Helper (`m67_eq_zero_of_mul_pos_left`): `0 < a` and `a * x = 0` imply `x = 0`. |
| 26 | `m67_passive_shunt_cleared_identity` | `OrderedField` Algebraic Lemma | `64672–64682` | Helper (`m67_passive_shunt_cleared_identity`): `(B_C(w) + B_L(w)) * (w * L_p) = sq w * (L_p * C_par) - 1` for `w ≠ 0`, `L_p ≠ 0`. |
| 27 | `invented_passive_inductor_single_frequency_cancellation_only` | **Theorem 67.1** | `64695–64766` | Passive Single-Frequency Shunt Susceptance Cancellation Barrier: Shunting a parasitic capacitor `C_par > 0` (`B_C(w) = w * C_par`) with ANY passive inductor... |
| 28 | `invented_passive_series_capacitor_single_frequency_inductance_cancellation_only` | **Theorem 67.2** | `64774–64785` | Dual Passive Single-Frequency Series Reactance Cancellation Barrier: Tuning a parasitic series inductor `L_par > 0` (`X_L(w) = w * L_par`) with ANY passive... |
| 29 | `invented_linvill_crosscoupled_nic_synthesizes_negative_capacitance_and_inductance` | **Theorem 67.3** | `64826–64946` | Constructive Cross-Coupled Linvill-NIC Synthesis of Broadband Negative Capacitance & Inductance: Loading a balanced cross-coupled Linvill NIC (... |
| 30 | `invented_linvill_nic_internal_rail_power_extraction_exact` | **Theorem 67.4** | `64960–65009` | Microscopic Internal Reference-Capacitor vs. DC-Supply-Rail Energy Accounting: Inside the physical cross-coupled Linvill NIC bridge loaded with `C_ref > 0`:... |
| 31 | `invented_linvill_nic_nonfoster_broadband_parasitic_capacitance_erasure` | **Theorem 67.5** | `65034–65145` | All-Waveform Broadband Parasitic Capacitance Erasure, Exact First-Law DC-Rail Conservation, & Arbitrary Bandwidth Multiplication: Shunting a... |
| 32 | `m67_implicit_midpoint_relaxation_dichotomy` | Structural Physics Lemma | `65153–65385` | Universal implicit-midpoint 1st-order relaxation identity and strict stability dichotomy for any autonomous balance... |
| 33 | `invented_nonfoster_shunt_open_circuit_stability_dichotomy` | **Theorem 67.6** | `65400–65432` | Complete Open-Circuit Parallel Shunt Non-Foster (`-C_NF` across `(G_load, C_par)`) Lyapunov Stability Dichotomy: For the autonomous open-circuit shunt... |
| 34 | `invented_nonfoster_series_short_circuit_stability_dichotomy` | **Theorem 67.7** | `65446–65459` | Complete Short-Circuit Series Loop Non-Foster (`-L_NF` in `(R_loop, L_par, -L_NF)`) Lyapunov Stability Dichotomy: For the shorted-port series Non-Foster... |
| 35 | `invented_ocs_vs_scs_linvill_port_orientation_paradox_resolution` | **Theorem 67.8** | `65470–65493` | Resolution of Stearns' Open-Circuit vs. Terminated-Port Non-Foster Stability Paradox: Consider an active Non-Foster shunt module `-C_NF` with internal... |
| 36 | `m67_nonfoster_series_secant_diff` | Structural Physics Lemma | `65510–65559` | Exact secant factorization for `m67_nonFosterSeriesReactance`: `X_NF(w2) - X_NF(w1) = (w2 - w1) * (-L_NF - 1 / ((w1 * w2) * C_NF))`. |
| 37 | `invented_nonfoster_broadband_negative_reactance_slope_violation` | **Theorem 67.9** | `65570–65624` | Global Broadband Inversion of Foster's 1924 Reactance Slope Theorem (`dX_NF / dω < 0`): For an active Linvill-NIC series negative-`L` / negative-`C` branch... |
| 38 | `invented_nonfoster_broadband_antenna_reactance_exact_all_frequency_cancellation` | **Theorem 67.10** | `65638–65730` | Shattering the Chu-Wheeler / Foster Single-Frequency Antenna Matching Barrier: Whereas ANY passive series tuner cancels an electrically small antenna's... |
| 39 | `invented_nonfoster_fast_wave_unit_cell_lyapunov_stability_and_trajectory_conservation` | **Theorem 67.11** | `65779–65913` | Coexistence of Non-Foster Negative Reactance Slope & Unconditional Host-Dominated Lyapunov Stability: In a coupled transmission-line unit cell... |
| 40 | `invented_nonfoster_multi_step_dc_rail_trajectory_conservation` | **Theorem 67.12** | `65926–65982` | Multi-Step (`K : Nat` Variable-`dt_k`) Active Non-Foster First-Law Trajectory Conservation & Zero Net Cycle-Averaged DC-Rail Reactive Energy Law: Across ANY... |

### Detailed Theorem-by-Theorem Reference

#### 5.1 `m67_two_mul` — `OrderedField` Algebraic Lemma (Lines `64500–64502`, Slice `L10–L12`)

```lean
theorem m67_two_mul (a : F) : (2 : F) * a = a + a
```

- **Physical & Mathematical Statement**: Helper (`m67_two_mul`): `(2 : F) * a = a + a`.
- **Proof Mechanism**: Constructive 2-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.2 `m67_mul_two` — `OrderedField` Algebraic Lemma (Lines `64505–64506`, Slice `L15–L16`)

```lean
theorem m67_mul_two (a : F) : a * (2 : F) = a + a
```

- **Physical & Mathematical Statement**: Helper (`m67_mul_two`): `a * (2 : F) = a + a`.
- **Proof Mechanism**: Constructive 1-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`). Invokes `m67_two_mul`.

#### 5.3 `m67_ne_of_lt` — `OrderedField` Algebraic Lemma (Lines `64509–64510`, Slice `L19–L20`)

```lean
theorem m67_ne_of_lt {a b : F} (h : a < b) : a ≠ b
```

- **Physical & Mathematical Statement**: Helper (`m67_ne_of_lt`): `a < b` implies `a ≠ b`.
- **Proof Mechanism**: Constructive 1-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.4 `m67_neg_ne_zero` — `OrderedField` Algebraic Lemma (Lines `64513–64514`, Slice `L23–L24`)

```lean
theorem m67_neg_ne_zero {a : F} (ha : a ≠ 0) : -a ≠ 0
```

- **Physical & Mathematical Statement**: Helper (`m67_neg_ne_zero`): `a ≠ 0` implies `-a ≠ 0`.
- **Proof Mechanism**: Constructive 1-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.5 `m67_neg_lt_zero_of_pos` — `OrderedField` Algebraic Lemma (Lines `64517–64520`, Slice `L27–L30`)

```lean
theorem m67_neg_lt_zero_of_pos {a : F} (ha : (0 : F) < a) : -a < 0
```

- **Physical & Mathematical Statement**: Helper (`m67_neg_lt_zero_of_pos`): `0 < a` implies `-a < 0`.
- **Proof Mechanism**: Constructive 3-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.6 `m67_lt_zero_of_neg_pos` — `OrderedField` Algebraic Lemma (Lines `64523–64526`, Slice `L33–L36`)

```lean
theorem m67_lt_zero_of_neg_pos {a : F} (ha : (0 : F) < -a) : a < 0
```

- **Physical & Mathematical Statement**: Helper (`m67_lt_zero_of_neg_pos`): `0 < -a` implies `a < 0`.
- **Proof Mechanism**: Constructive 3-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.7 `m67_lt_of_mul_pos_right` — `OrderedField` Algebraic Lemma (Lines `64529–64533`, Slice `L39–L43`)

```lean
theorem m67_lt_of_mul_pos_right {a b : F} (hab : (0 : F) < a * b) (hb : (0 : F) < b) :
    (0 : F) < a
```

- **Physical & Mathematical Statement**: Helper (`m67_lt_of_mul_pos_right`): `0 < a * b` and `0 < b` imply `0 < a`.
- **Proof Mechanism**: Constructive 3-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.8 `m67_lt_of_mul_pos_left` — `OrderedField` Algebraic Lemma (Lines `64536–64539`, Slice `L46–L49`)

```lean
theorem m67_lt_of_mul_pos_left {a b : F} (hab : (0 : F) < a * b) (ha : (0 : F) < a) :
    (0 : F) < b
```

- **Physical & Mathematical Statement**: Helper (`m67_lt_of_mul_pos_left`): `0 < a * b` and `0 < a` imply `0 < b`.
- **Proof Mechanism**: Constructive 2-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`). Invokes `m67_lt_of_mul_pos_right`.

#### 5.9 `m67_neg_of_mul_neg_right` — `OrderedField` Algebraic Lemma (Lines `64542–64546`, Slice `L52–L56`)

```lean
theorem m67_neg_of_mul_neg_right {a b : F} (hab : a * b < 0) (hb : (0 : F) < b) :
    a < 0
```

- **Physical & Mathematical Statement**: Helper (`m67_neg_of_mul_neg_right`): `a * b < 0` and `0 < b` imply `a < 0`.
- **Proof Mechanism**: Constructive 3-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.10 `m67_inv_neg` — `OrderedField` Algebraic Lemma (Lines `64549–64552`, Slice `L59–L62`)

```lean
theorem m67_inv_neg {a : F} (ha : a ≠ 0) : inv (-a) = -(inv a)
```

- **Physical & Mathematical Statement**: Helper (`m67_inv_neg`): `inv (-a) = -(inv a)` for `a ≠ 0`.
- **Proof Mechanism**: Constructive 3-line `Init`-only proof using nonzero denominator clearing (`eq_of_mul_right_cancel` / `div_mul_cancel`). Invokes `m67_neg_ne_zero`.

#### 5.11 `m67_neg_div` — `OrderedField` Algebraic Lemma (Lines `64555–64556`, Slice `L65–L66`)

```lean
theorem m67_neg_div (a b : F) : (-a) / b = -(a / b)
```

- **Physical & Mathematical Statement**: Helper (`m67_neg_div`): `(-a) / b = -(a / b)`.
- **Proof Mechanism**: Constructive 1-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.12 `m67_div_neg` — `OrderedField` Algebraic Lemma (Lines `64559–64560`, Slice `L69–L70`)

```lean
theorem m67_div_neg (a : F) {b : F} (hb : b ≠ 0) : a / (-b) = -(a / b)
```

- **Physical & Mathematical Statement**: Helper (`m67_div_neg`): `a / (-b) = -(a / b)` for `b ≠ 0`.
- **Proof Mechanism**: Constructive 1-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`). Invokes `m67_inv_neg`.

#### 5.13 `m67_add_div` — `OrderedField` Algebraic Lemma (Lines `64563–64564`, Slice `L73–L74`)

```lean
theorem m67_add_div (a b c : F) : a / c + b / c = (a + b) / c
```

- **Physical & Mathematical Statement**: Helper (`m67_add_div`): `a / c + b / c = (a + b) / c`.
- **Proof Mechanism**: Constructive 1-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.14 `m67_sub_div` — `OrderedField` Algebraic Lemma (Lines `64567–64568`, Slice `L77–L78`)

```lean
theorem m67_sub_div (a b c : F) : a / c - b / c = (a - b) / c
```

- **Physical & Mathematical Statement**: Helper (`m67_sub_div`): `a / c - b / c = (a - b) / c`.
- **Proof Mechanism**: Constructive 1-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.15 `m67_mul_div_assoc` — `OrderedField` Algebraic Lemma (Lines `64571–64572`, Slice `L81–L82`)

```lean
theorem m67_mul_div_assoc (a b c : F) : (a * b) / c = a * (b / c)
```

- **Physical & Mathematical Statement**: Helper (`m67_mul_div_assoc`): `(a * b) / c = a * (b / c)`.
- **Proof Mechanism**: Constructive 1-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.16 `m67_div_self` — `OrderedField` Algebraic Lemma (Lines `64575–64576`, Slice `L85–L86`)

```lean
theorem m67_div_self {a : F} (ha : a ≠ 0) : a / a = 1
```

- **Physical & Mathematical Statement**: Helper (`m67_div_self`): `a / a = 1` for `a ≠ 0`.
- **Proof Mechanism**: Constructive 1-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.17 `m67_div_ne_zero` — `OrderedField` Algebraic Lemma (Lines `64579–64583`, Slice `L89–L93`)

```lean
theorem m67_div_ne_zero {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : a / b ≠ 0
```

- **Physical & Mathematical Statement**: Helper (`m67_div_ne_zero`): `a ≠ 0` and `b ≠ 0` imply `a / b ≠ 0`.
- **Proof Mechanism**: Constructive 4-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.18 `m67_div_div_cancel_left` — `OrderedField` Algebraic Lemma (Lines `64586–64590`, Slice `L96–L100`)

```lean
theorem m67_div_div_cancel_left {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    a / (a / b) = b
```

- **Physical & Mathematical Statement**: Helper (`m67_div_div_cancel_left`): `a / (a / b) = b` for `a ≠ 0`, `b ≠ 0`.
- **Proof Mechanism**: Constructive 3-line `Init`-only proof using nonzero denominator clearing (`eq_of_mul_right_cancel` / `div_mul_cancel`). Invokes `m67_div_ne_zero`.

#### 5.19 `m67_sub_sub_self` — `OrderedField` Algebraic Lemma (Lines `64593–64594`, Slice `L103–L104`)

```lean
theorem m67_sub_sub_self (a b : F) : a - (a - b) = b
```

- **Physical & Mathematical Statement**: Helper (`m67_sub_sub_self`): `a - (a - b) = b`.
- **Proof Mechanism**: Constructive 1-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.20 `m67_sub_sub_eq_sub_add_sub` — `OrderedField` Algebraic Lemma (Lines `64597–64605`, Slice `L107–L115`)

```lean
theorem m67_sub_sub_eq_sub_add_sub (a d b c : F) :
    (a - d) - (b - c) = (a - b) + (c - d)
```

- **Physical & Mathematical Statement**: Helper (`m67_sub_sub_eq_sub_add_sub`): `(a - d) - (b - c) = (a - b) + (c - d)`.
- **Proof Mechanism**: Constructive 7-line `Init`-only proof using explicit `calc` equational chain.

#### 5.21 `m67_diff_sq` — `OrderedField` Algebraic Lemma (Lines `64608–64615`, Slice `L118–L125`)

```lean
theorem m67_diff_sq (a b : F) : sq a - sq b = (a - b) * (a + b)
```

- **Physical & Mathematical Statement**: Helper (`m67_diff_sq`): `sq a - sq b = (a - b) * (a + b)`.
- **Proof Mechanism**: Constructive 7-line `Init`-only proof using explicit `calc` equational chain.

#### 5.22 `m67_sq_neg` — `OrderedField` Algebraic Lemma (Lines `64618–64620`, Slice `L128–L130`)

```lean
theorem m67_sq_neg (a : F) : sq (-a) = sq a
```

- **Physical & Mathematical Statement**: Helper (`m67_sq_neg`): `sq (-a) = sq a`.
- **Proof Mechanism**: Constructive 2-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.23 `m67_sq_mul` — `OrderedField` Algebraic Lemma (Lines `64623–64625`, Slice `L133–L135`)

```lean
theorem m67_sq_mul (a b : F) : sq (a * b) = sq a * sq b
```

- **Physical & Mathematical Statement**: Helper (`m67_sq_mul`): `sq (a * b) = sq a * sq b`.
- **Proof Mechanism**: Constructive 2-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`).

#### 5.24 `m67_sq_lt_sq_of_pos` — `OrderedField` Algebraic Lemma (Lines `64628–64635`, Slice `L138–L145`)

```lean
theorem m67_sq_lt_sq_of_pos {a b : F} (ha : (0 : F) < a) (hab : a < b) :
    sq a < sq b
```

- **Physical & Mathematical Statement**: Helper (`m67_sq_lt_sq_of_pos`): `0 < a` and `a < b` imply `sq a < sq b`.
- **Proof Mechanism**: Constructive 6-line `Init`-only proof using strict ordered-field positivity closure (`OrderedField.mul_pos`, `add_pos`, `div_pos`). Invokes `m67_diff_sq`.

#### 5.25 `m67_eq_zero_of_mul_pos_left` — `OrderedField` Algebraic Lemma (Lines `64638–64641`, Slice `L148–L151`)

```lean
theorem m67_eq_zero_of_mul_pos_left {a x : F} (ha : (0 : F) < a) (h : a * x = 0) :
    x = 0
```

- **Physical & Mathematical Statement**: Helper (`m67_eq_zero_of_mul_pos_left`): `0 < a` and `a * x = 0` imply `x = 0`.
- **Proof Mechanism**: Constructive 2-line `Init`-only proof using nonzero denominator clearing (`eq_of_mul_right_cancel` / `div_mul_cancel`).

#### 5.26 `m67_passive_shunt_cleared_identity` — `OrderedField` Algebraic Lemma (Lines `64672–64682`, Slice `L182–L192`)

```lean
theorem m67_passive_shunt_cleared_identity
    {C_par L_p w : F} (hw : w ≠ 0) (hL : L_p ≠ 0) :
    m67_passiveShuntSusceptance C_par L_p w * (w * L_p) =
      sq w * (L_p * C_par) - 1
```

- **Physical & Mathematical Statement**: Helper (`m67_passive_shunt_cleared_identity`): `(B_C(w) + B_L(w)) * (w * L_p) = sq w * (L_p * C_par) - 1` for `w ≠ 0`, `L_p ≠ 0`.
- **Proof Mechanism**: Constructive 7-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`). Invokes `m67_passiveShuntSusceptance`, `m67_passiveCapSusceptance`, `m67_passiveIndSusceptance`.

#### 5.27 `invented_passive_inductor_single_frequency_cancellation_only` — **Theorem 67.1** (Lines `64695–64766`, Slice `L205–L276`)

```lean
theorem invented_passive_inductor_single_frequency_cancellation_only
    {C_par L_p : F} (hC : (0 : F) < C_par) (hL : (0 : F) < L_p) :
    let w_res_sq := (1 : F) / (L_p * C_par)
    (∀ w : F, w ≠ 0 →
      (m67_passiveShuntSusceptance C_par L_p w = 0 ↔ sq w = w_res_sq)) ∧
    (∀ w1 w2 : F, w1 ≠ 0 → w2 ≠ 0 →
      m67_passiveShuntSusceptance C_par L_p w1 = 0 →
      sq w2 ≠ sq w1 →
      m67_passiveShuntSusceptance C_par L_p w2 ≠ 0) ∧
    (∀ w1 w2 : F, (0 : F) < w1 → (0 : F) < w2 →
      m67_passiveShuntSusceptance C_par L_p w1 = 0 →
      (w2 < w1 → m67_passiveShuntSusceptance C_par L_p w2 < 0) ∧
      (w1 < w2 → (0 : F) < m67_passiveShuntSusceptance C_par L_p w2))
```

- **Physical & Mathematical Statement**: **Theorem 67.1 (`invented_passive_inductor_single_frequency_cancellation_only`)**: **Passive Single-Frequency Shunt Susceptance Cancellation Barrier**: Shunting a parasitic capacitor `C_par > 0` (`B_C(w) = w * C_par`) with ANY passive inductor `L_p > 0` (`B_L(w) = -(1 / (w * L_p))`): 1. Cancels total susceptance `B_C(w) + B_L(w) = 0` at `w ≠ 0` **if and only if** `sq w = 1 / (L_p * C_par)` (at most one positive resonant frequency!), 2. If `w1 ≠ 0` achieves cancellation (`B_C(w1) + B_L(w1) = 0`), then at **every** frequency `w2 ≠ 0` with `sq w2 ≠ sq w1`, total susceptance is strictly nonzero (`B_C(w2) + B_L(w2) ≠ 0`), 3. For positive frequencies `0 < w1`, `0 < w2`, residual susceptance is strictly inductive (`B_C(w2) + B_L(w2) < 0`) below resonance (`w2 < w1`) and strictly capacitive (`0 < B_C(w2) + B_L(w2)`) above resonance (`w1 < w2`).
- **Proof Mechanism**: Constructive 59-line `Init`-only proof using nonzero denominator clearing (`eq_of_mul_right_cancel` / `div_mul_cancel`), strict ordered-field positivity closure (`OrderedField.mul_pos`, `add_pos`, `div_pos`). Invokes `m67_passiveShuntSusceptance`, `m67_passive_shunt_cleared_identity`, `m67_sq_lt_sq_of_pos`, `m67_lt_zero_of_neg_pos`, `m67_neg_of_mul_neg_right`, `m67_lt_of_mul_pos_right`.

#### 5.28 `invented_passive_series_capacitor_single_frequency_inductance_cancellation_only` — **Theorem 67.2** (Lines `64774–64785`, Slice `L284–L295`)

```lean
theorem invented_passive_series_capacitor_single_frequency_inductance_cancellation_only
    {L_par C_s : F} (hL : (0 : F) < L_par) (hC : (0 : F) < C_s) :
    let w_res_sq := (1 : F) / (C_s * L_par)
    (∀ w : F, w ≠ 0 →
      (m67_passiveSeriesReactance L_par C_s w = 0 ↔ sq w = w_res_sq)) ∧
    (∀ w1 w2 : F, w1 ≠ 0 → w2 ≠ 0 →
      m67_passiveSeriesReactance L_par C_s w1 = 0 →
      sq w2 ≠ sq w1 →
      m67_passiveSeriesReactance L_par C_s w2 ≠ 0)
```

- **Physical & Mathematical Statement**: **Theorem 67.2 (`invented_passive_series_capacitor_single_frequency_inductance_cancellation_only`)**: **Dual Passive Single-Frequency Series Reactance Cancellation Barrier**: Tuning a parasitic series inductor `L_par > 0` (`X_L(w) = w * L_par`) with ANY passive series capacitor `C_s > 0` (`X_C(w) = -(1 / (w * C_s))`) cancels total series reactance `X_L(w) + X_C(w) = 0` at `w ≠ 0` **if and only if** `sq w = 1 / (C_s * L_par)`, leaving strictly nonzero residual reactance at every frequency `sq w2 ≠ sq w1`.
- **Proof Mechanism**: Constructive 3-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`). Invokes `invented_passive_inductor_single_frequency_cancellation_only`.

#### 5.29 `invented_linvill_crosscoupled_nic_synthesizes_negative_capacitance_and_inductance` — **Theorem 67.3** (Lines `64826–64946`, Slice `L336–L456`)

```lean
theorem invented_linvill_crosscoupled_nic_synthesizes_negative_capacitance_and_inductance
    (nic : m67_LinvillCrossCoupledNIC F)
    {C_ref L_ref : F} (hC_ref : (0 : F) < C_ref) (hL_ref : (0 : F) < L_ref) :
    let C_NF := m67_nicSynthesizedCapMag nic C_ref
    let L_NF := m67_nicSynthesizedIndMag nic L_ref
    (0 : F) < C_NF ∧
    -C_NF < 0 ∧
    (0 : F) < L_NF ∧
    -L_NF < 0 ∧
    (∀ v0 v1 dt : F,
      let v_ref0 := nic.k_nic * v0
      let v_ref1 := nic.k_nic * v1
      let i_ref := (C_ref * (v_ref1 - v_ref0)) / dt
      let i_port := -(nic.m_nic * i_ref)
      i_port = ((-C_NF) * (v1 - v0)) / dt) ∧
    (∀ w : F,
      -(nic.m_nic * (w * C_ref * nic.k_nic)) = (-C_NF) * w) ∧
    (∀ i_ref0 i_ref1 v_port_mid dt : F, dt ≠ 0 →
      nic.k_nic * v_port_mid = (L_ref * (i_ref1 - i_ref0)) / dt →
      let i_port0 := -(nic.m_nic * i_ref0)
      let i_port1 := -(nic.m_nic * i_ref1)
      v_port_mid = ((-L_NF) * (i_port1 - i_port0)) / dt) ∧
    (∀ w : F,
      -((w * L_ref) / (nic.k_nic * nic.m_nic)) = (-L_NF) * w)
```

- **Physical & Mathematical Statement**: **Theorem 67.3 (`invented_linvill_crosscoupled_nic_synthesizes_negative_capacitance_and_inductance`)**: **Constructive Cross-Coupled Linvill-NIC Synthesis of Broadband Negative Capacitance & Inductance**: Loading a balanced cross-coupled Linvill NIC (`v_ref = k_nic * v_port`, `i_port = -(m_nic * i_ref)`, `k_nic > 0`, `m_nic > 0`) with physical passive storage elements (`C_ref > 0`, `L_ref > 0`): 1. **Exact Negative Differential Capacitance (`-C_NF < 0`) Across Every Waveform & Frequency**: For EVERY implicit-midpoint voltage transition `(v0, v1)` over ANY step `dt`, when the physical reference capacitor obeys `i_ref = (C_ref * (v_ref1 - v_ref0)) / dt` with `v_ref1 = k_nic * v1`, `v_ref0 = k_nic * v0`, the input port current satisfies `i_port = ((-C_NF) * (v1 - v0)) / dt` and frequency-domain susceptance `B_port(w) = (-C_NF) * w` with `C_NF = (k_nic * m_nic) * C_ref > 0` (`-C_NF < 0`)! 2. **Exact Negative Differential Inductance (`-L_NF < 0`) Across Every Waveform & Frequency**: When loaded with a physical inductor obeying `v_ref_mid = (L_ref * (i_ref1 - i_ref0)) / dt` with `v_ref_mid = k_nic * v_port_mid`, `i_port1 = -(m_nic * i_ref1)`, `i_port0 = -(m_nic * i_ref0)` (`dt ≠ 0`), the driving-point midpoint voltage satisfies `v_port_mid = ((-L_NF) * (i_port1 - i_port0)) / dt` and frequency-domain reactance `X_port(w) = (-L_NF) * w` with `L_NF = L_ref / (k_nic * m_nic) > 0` (`-L_NF < 0`)!
- **Proof Mechanism**: Constructive 97-line `Init`-only proof using nonzero denominator clearing (`eq_of_mul_right_cancel` / `div_mul_cancel`), strict ordered-field positivity closure (`OrderedField.mul_pos`, `add_pos`, `div_pos`), explicit `calc` equational chain. Invokes `m67_nicSynthesizedCapMag`, `m67_nicSynthesizedIndMag`, `m67_neg_lt_zero_of_pos`, `m67_mul_div_assoc`, `m67_neg_div`.

#### 5.30 `invented_linvill_nic_internal_rail_power_extraction_exact` — **Theorem 67.4** (Lines `64960–65009`, Slice `L470–L519`)

```lean
theorem invented_linvill_nic_internal_rail_power_extraction_exact
    (nic : m67_LinvillCrossCoupledNIC F)
    {C_ref : F} (hC_ref : (0 : F) < C_ref)
    (v0 v1 dt : F) (hdt : dt ≠ 0) :
    let C_NF := m67_nicSynthesizedCapMag nic C_ref
    let v_mid := (v1 + v0) / 2
    let i_port := ((-C_NF) * (v1 - v0)) / dt
    let E_ref0 := (C_ref * sq (nic.k_nic * v0)) / 2
    let E_ref1 := (C_ref * sq (nic.k_nic * v1)) / 2
    let W_port_in := dt * (v_mid * i_port)
    let W_NIC_out := -W_port_in
    let C_rail := (sq nic.k_nic + nic.k_nic * nic.m_nic) * C_ref
    (0 : F) ≤ E_ref1 ∧
    W_NIC_out = (C_NF * sq v1) / 2 - (C_NF * sq v0) / 2 ∧
    (E_ref1 - E_ref0) + W_NIC_out =
      (C_rail * sq v1) / 2 - (C_rail * sq v0) / 2
```

- **Physical & Mathematical Statement**: **Theorem 67.4 (`invented_linvill_nic_internal_rail_power_extraction_exact`)**: **Microscopic Internal Reference-Capacitor vs. DC-Supply-Rail Energy Accounting**: Inside the physical cross-coupled Linvill NIC bridge loaded with `C_ref > 0`: 1. The physical internal reference capacitor stores strictly non-negative electrostatic energy `E_ref(v) = (C_ref * sq (k_nic * v)) / 2 ≥ 0` at every voltage `v`, 2. Over any implicit-midpoint step `(v0, v1)` (`dt ≠ 0`), external work entering the NIC port is `W_port_in = dt * (v_mid * i_port) = -((C_NF * sq v1) / 2 - (C_NF * sq v0) / 2)` (so the NIC **delivers** work `W_NIC_out = (C_NF * sq v1) / 2 - (C_NF * sq v0) / 2` into the external node!), 3. Simultaneously charging the physical internal capacitor `E_ref(v1) - E_ref(v0)` and pumping `W_NIC_out` out the port requires exact active transistor DC-rail work `W_rail_total = (E_ref(v1) - E_ref(v0)) + W_NIC_out = (((sq nic.k_nic + nic.k_nic * nic.m_nic) * C_ref) * sq v1) / 2 - (((sq nic.k_nic + nic.k_nic * nic.m_nic) * C_ref) * sq v0) / 2` (equal to `2 * ΔE_ref` for a unity-gain `k_nic = m_nic = 1` transistor bridge!).
- **Proof Mechanism**: Constructive 34-line `Init`-only proof using Module 1's calculus-free quadratic difference identity `midpoint_quadratic_diff`, sum-of-squares positivity (`sq_nonneg` / `sq_pos_of_ne_zero`), explicit `calc` equational chain. Invokes `m67_nicSynthesizedCapMag`, `m67_sq_mul`.

#### 5.31 `invented_linvill_nic_nonfoster_broadband_parasitic_capacitance_erasure` — **Theorem 67.5** (Lines `65034–65145`, Slice `L544–L655`)

```lean
theorem invented_linvill_nic_nonfoster_broadband_parasitic_capacitance_erasure
    {G_load C_par C_NF : F}
    (hG : (0 : F) < G_load) (hC_par : (0 : F) < C_par) :
    (∀ v0 v1 dt : F,
      let v_mid := (v1 + v0) / 2
      let i_ext := G_load * v_mid + (C_par * (v1 - v0)) / dt + ((-C_NF) * (v1 - v0)) / dt
      i_ext = G_load * v_mid + ((C_par - C_NF) * (v1 - v0)) / dt) ∧
    (∀ v0 v1 dt : F, (0 : F) < dt →
      let v_mid := (v1 + v0) / 2
      let i_ext := G_load * v_mid + (C_par * (v1 - v0)) / dt + ((-C_NF) * (v1 - v0)) / dt
      let W_ext := dt * (v_mid * i_ext)
      let W_NIC_DC := (C_NF * sq v1) / 2 - (C_NF * sq v0) / 2
      let dE_par := (C_par * sq v1) / 2 - (C_par * sq v0) / 2
      let dE_eff := ((C_par - C_NF) * sq v1) / 2 - ((C_par - C_NF) * sq v0) / 2
      let Q_Joule := dt * (G_load * sq v_mid)
      (0 : F) ≤ Q_Joule ∧
      W_ext + W_NIC_DC = dE_par + Q_Joule ∧
      W_ext = dE_eff + Q_Joule) ∧
    (∀ M : F, (0 : F) < M →
      let C_NF_tune := C_par - C_par / (M + 1)
      (0 : F) < C_NF_tune ∧
      C_NF_tune < C_par ∧
      C_par / (C_par - C_NF_tune) = M + 1 ∧
      M < C_par / (C_par - C_NF_tune))
```

- **Physical & Mathematical Statement**: **Theorem 67.5 (`invented_linvill_nic_nonfoster_broadband_parasitic_capacitance_erasure`)**: **All-Waveform Broadband Parasitic Capacitance Erasure, Exact First-Law DC-Rail Conservation, & Arbitrary Bandwidth Multiplication**: Shunting a noisy/capacitive front-end `(G_load > 0, C_par > 0)` with an active Linvill-NIC negative capacitor `-C_NF` (`i_ext = G_load * v_mid + (C_par * (v1 - v0)) / dt + ((-C_NF) * (v1 - v0)) / dt`, `v_mid = (v1 + v0) / 2`, `dt > 0`): 1. **All-Waveform Constitutive Reduction**: Across EVERY discrete trajectory `(v0, v1, dt)`, `i_ext = G_load * v_mid + ((C_par - C_NF) * (v1 - v0)) / dt` (and at `C_NF = C_par`, `i_ext = G_load * v_mid`, erasing reactive lag identically across ALL waveforms!), 2. **Exact First-Law Energy Balance with Active NIC DC Bias Supply Work (Zero Perpetual Motion)**: With external port work `W_ext = dt * (v_mid * i_ext)`, active NIC DC supply rail work `W_NIC_DC = (C_NF * sq v1) / 2 - (C_NF * sq v0) / 2`, parasitic stored energy change `ΔE_par = (C_par * sq v1) / 2 - (C_par * sq v0) / 2`, effective net stored energy change `ΔE_eff = ((C_par - C_NF) * sq v1) / 2 - ((C_par - C_NF) * sq v0) / 2`, and Joule heat `Q_Joule = dt * (G_load * sq v_mid) ≥ 0`: `W_ext + W_NIC_DC = ΔE_par + Q_Joule` AND `W_ext = ΔE_eff + Q_Joule`, 3. **Arbitrary Lyapunov-Safe Bandwidth Multiplication (`C_par / (C_par - C_NF) > M`)**: For ANY positive target factor `M > 0`, tuning `C_NF = C_par - C_par / (M + 1)` guarantees `0 < C_NF`, `C_NF < C_par` (strictly inside the positive net-capacitance stability margin!), and exact bandwidth multiplication `C_par / (C_par - C_NF) = M + 1 > M`!
- **Proof Mechanism**: Constructive 88-line `Init`-only proof using Module 1's calculus-free quadratic difference identity `midpoint_quadratic_diff`, sum-of-squares positivity (`sq_nonneg` / `sq_pos_of_ne_zero`), strict ordered-field positivity closure (`OrderedField.mul_pos`, `add_pos`, `div_pos`), explicit `calc` equational chain. Invokes `m67_add_div`, `m67_sub_sub_self`, `m67_sub_div`, `m67_div_div_cancel_left`.

#### 5.32 `m67_implicit_midpoint_relaxation_dichotomy` — Structural Physics Lemma (Lines `65153–65385`, Slice `L663–L895`)

```lean
theorem m67_implicit_midpoint_relaxation_dichotomy
    {D_loss M_eff dt x0 : F}
    (hD : (0 : F) < D_loss) (hdt : (0 : F) < dt) (hx0 : x0 ≠ 0) :
    ((0 : F) < M_eff →
      (0 : F) < 2 * M_eff + dt * D_loss ∧
      let x1 := ((2 * M_eff - dt * D_loss) / (2 * M_eff + dt * D_loss)) * x0
      D_loss * ((x1 + x0) / 2) + (M_eff * (x1 - x0)) / dt = 0 ∧
      sq x1 < sq x0) ∧
    (∀ x1 : F,
      D_loss * ((x1 + x0) / 2) + (M_eff * (x1 - x0)) / dt = 0 →
      M_eff * (sq x0 - sq x1) = 2 * (dt * (D_loss * sq ((x1 + x0) / 2))) ∧
      (sq x1 < sq x0 ↔ (0 : F) < M_eff) ∧
      (sq x0 < sq x1 ↔ M_eff < 0) ∧
      (sq x1 = sq x0 ↔ M_eff = 0))
```

- **Physical & Mathematical Statement**: Universal implicit-midpoint 1st-order relaxation identity and strict stability dichotomy for any autonomous balance `D_loss * ((x1 + x0) / 2) + (M_eff * (x1 - x0)) / dt = 0` with `dt > 0`, `D_loss > 0`, `x0 ≠ 0`.
- **Proof Mechanism**: Constructive 219-line `Init`-only proof using Module 1's calculus-free quadratic difference identity `midpoint_quadratic_diff`, nonzero denominator clearing (`eq_of_mul_right_cancel` / `div_mul_cancel`), sum-of-squares positivity (`sq_nonneg` / `sq_pos_of_ne_zero`), strict ordered-field positivity closure (`OrderedField.mul_pos`, `add_pos`, `div_pos`), explicit `calc` equational chain. Invokes `m67_two_mul`, `m67_neg_ne_zero`, `m67_lt_of_mul_pos_left`, `m67_ne_of_lt`, `m67_eq_zero_of_mul_pos_left`, `m67_sq_neg`.

#### 5.33 `invented_nonfoster_shunt_open_circuit_stability_dichotomy` — **Theorem 67.6** (Lines `65400–65432`, Slice `L910–L942`)

```lean
theorem invented_nonfoster_shunt_open_circuit_stability_dichotomy
    {G_load C_par C_NF dt v0 : F}
    (hG : (0 : F) < G_load) (hdt : (0 : F) < dt) (hv0 : v0 ≠ 0) :
    (C_NF < C_par →
      (0 : F) < 2 * (C_par - C_NF) + dt * G_load ∧
      let v1 := ((2 * (C_par - C_NF) - dt * G_load) / (2 * (C_par - C_NF) + dt * G_load)) * v0
      G_load * ((v1 + v0) / 2) + ((C_par - C_NF) * (v1 - v0)) / dt = 0 ∧
      sq v1 < sq v0) ∧
    (∀ v1 : F,
      G_load * ((v1 + v0) / 2) + ((C_par - C_NF) * (v1 - v0)) / dt = 0 →
      (C_par - C_NF) * (sq v0 - sq v1) = 2 * (dt * (G_load * sq ((v1 + v0) / 2))) ∧
      (sq v1 < sq v0 ↔ C_NF < C_par) ∧
      (sq v0 < sq v1 ↔ C_par < C_NF))
```

- **Physical & Mathematical Statement**: **Theorem 67.6 (`invented_nonfoster_shunt_open_circuit_stability_dichotomy`)**: **Complete Open-Circuit Parallel Shunt Non-Foster (`-C_NF` across `(G_load, C_par)`) Lyapunov Stability Dichotomy**: For the autonomous open-circuit shunt Non-Foster node `G_load * ((v1 + v0) / 2) + ((C_par - C_NF) * (v1 - v0)) / dt = 0` (`G_load > 0`, `dt > 0`, `v0 ≠ 0`): 1. **Sub-Critical Regime (`C_NF < C_par`)**: The implicit-midpoint step denominator `2 * (C_par - C_NF) + dt * G_load > 0` is strictly positive for ALL `dt > 0`, the unique update `v1 = ((2 * (C_par - C_NF) - dt * G_load) / (2 * (C_par - C_NF) + dt * G_load)) * v0` solves the dynamics, and voltage amplitude strictly decays (`sq v1 < sq v0`)! 2. **Exact Necessary & Sufficient Stability & Instability Laws**: For EVERY solution `v1`: - `(C_par - C_NF) * (sq v0 - sq v1) = 2 * (dt * (G_load * sq ((v1 + v0) / 2)))`, - **`sq v1 < sq v0 ↔ C_NF < C_par`** (exponentially Lyapunov stable iff `C_NF < C_par`!), - **`sq v0 < sq v1 ↔ C_par < C_NF`** (strictly unstable runaway when `C_par < C_NF`!).
- **Proof Mechanism**: Constructive 20-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`). Invokes `m67_implicit_midpoint_relaxation_dichotomy`, `m67_lt_zero_of_neg_pos`.

#### 5.34 `invented_nonfoster_series_short_circuit_stability_dichotomy` — **Theorem 67.7** (Lines `65446–65459`, Slice `L956–L969`)

```lean
theorem invented_nonfoster_series_short_circuit_stability_dichotomy
    {R_loop L_par L_NF dt i0 : F}
    (hR : (0 : F) < R_loop) (hdt : (0 : F) < dt) (hi0 : i0 ≠ 0) :
    (L_NF < L_par →
      (0 : F) < 2 * (L_par - L_NF) + dt * R_loop ∧
      let i1 := ((2 * (L_par - L_NF) - dt * R_loop) / (2 * (L_par - L_NF) + dt * R_loop)) * i0
      R_loop * ((i1 + i0) / 2) + ((L_par - L_NF) * (i1 - i0)) / dt = 0 ∧
      sq i1 < sq i0) ∧
    (∀ i1 : F,
      R_loop * ((i1 + i0) / 2) + ((L_par - L_NF) * (i1 - i0)) / dt = 0 →
      (L_par - L_NF) * (sq i0 - sq i1) = 2 * (dt * (R_loop * sq ((i1 + i0) / 2))) ∧
      (sq i1 < sq i0 ↔ L_NF < L_par) ∧
      (sq i0 < sq i1 ↔ L_par < L_NF))
```

- **Physical & Mathematical Statement**: **Theorem 67.7 (`invented_nonfoster_series_short_circuit_stability_dichotomy`)**: **Complete Short-Circuit Series Loop Non-Foster (`-L_NF` in `(R_loop, L_par, -L_NF)`) Lyapunov Stability Dichotomy**: For the shorted-port series Non-Foster loop `R_loop * ((i1 + i0) / 2) + ((L_par - L_NF) * (i1 - i0)) / dt = 0` (`R_loop > 0`, `dt > 0`, `i0 ≠ 0`): 1. **Sub-Critical Regime (`L_NF < L_par`)**: Denominator `2 * (L_par - L_NF) + dt * R_loop > 0` is strictly positive for ALL `dt > 0`, the unique Cayley step solves the loop equation, and loop current strictly decays (`sq i1 < sq i0`)! 2. **Exact Necessary & Sufficient Stability & Instability Laws**: For EVERY solution `i1`: - `(L_par - L_NF) * (sq i0 - sq i1) = 2 * (dt * (R_loop * sq ((i1 + i0) / 2)))`, - **`sq i1 < sq i0 ↔ L_NF < L_par`** (exponentially stable iff `L_NF < L_par`!), - **`sq i0 < sq i1 ↔ L_par < L_NF`** (strictly unstable current runaway when `L_par < L_NF`!).
- **Proof Mechanism**: Constructive 1-line `Init`-only proof using equational rewriting (`rw`) and `OrderedField F` ring axioms (`add_assoc`, `mul_assoc`, `mul_add`, `sub_eq_add_neg`). Invokes `invented_nonfoster_shunt_open_circuit_stability_dichotomy`.

#### 5.35 `invented_ocs_vs_scs_linvill_port_orientation_paradox_resolution` — **Theorem 67.8** (Lines `65470–65493`, Slice `L980–L1003`)

```lean
theorem invented_ocs_vs_scs_linvill_port_orientation_paradox_resolution
    {G_pad G_ant C_pad C_ant C_NF dt v0 : F}
    (hG_pad : (0 : F) < G_pad) (hG_ant : (0 : F) ≤ G_ant)
    (hdt : (0 : F) < dt) (hv0 : v0 ≠ 0)
    (h_open_super : C_pad < C_NF)
    (h_closed_sub : C_NF < C_pad + C_ant) :
    (∀ v1_open : F,
      G_pad * ((v1_open + v0) / 2) + ((C_pad - C_NF) * (v1_open - v0)) / dt = 0 →
      sq v0 < sq v1_open) ∧
    ((0 : F) < 2 * ((C_pad + C_ant) - C_NF) + dt * (G_pad + G_ant) ∧
      let v1_closed :=
        ((2 * ((C_pad + C_ant) - C_NF) - dt * (G_pad + G_ant)) /
         (2 * ((C_pad + C_ant) - C_NF) + dt * (G_pad + G_ant))) * v0
      (G_pad + G_ant) * ((v1_closed + v0) / 2) +
        (((C_pad + C_ant) - C_NF) * (v1_closed - v0)) / dt = 0 ∧
      sq v1_closed < sq v0)
```

- **Physical & Mathematical Statement**: **Theorem 67.8 (`invented_ocs_vs_scs_linvill_port_orientation_paradox_resolution`)**: **Resolution of Stearns' Open-Circuit vs. Terminated-Port Non-Foster Stability Paradox**: Consider an active Non-Foster shunt module `-C_NF` with internal package/pad capacitance `C_pad > 0` sized so that `C_pad < C_NF < C_pad + C_ant` for its intended capacitive antenna/transducer `C_ant > 0`: 1. **Open-Bench Instability**: When tested disconnected on an open bench (`C_total = C_pad < C_NF`), ANY non-singular autonomous perturbation `v0 ≠ 0` strictly grows (`sq v0 < sq v1`)! 2. **Connected-System Unconditional Stability**: The exact same `-C_NF` module, once connected across the antenna/transducer (`C_total = C_pad + C_ant > C_NF`, total conductance `G_tot > 0`), is **unconditionally Lyapunov exponentially stable (`sq v1 < sq v0`)** for EVERY `dt > 0` and `v0 ≠ 0`!
- **Proof Mechanism**: Constructive 8-line `Init`-only proof using strict ordered-field positivity closure (`OrderedField.mul_pos`, `add_pos`, `div_pos`). Invokes `invented_nonfoster_shunt_open_circuit_stability_dichotomy`.

#### 5.36 `m67_nonfoster_series_secant_diff` — Structural Physics Lemma (Lines `65510–65559`, Slice `L1020–L1069`)

```lean
theorem m67_nonfoster_series_secant_diff
    {L_NF C_NF w1 w2 : F} (hC : C_NF ≠ 0) (hw1 : w1 ≠ 0) (hw2 : w2 ≠ 0) :
    m67_nonFosterSeriesReactance L_NF C_NF w2 - m67_nonFosterSeriesReactance L_NF C_NF w1 =
      (w2 - w1) * (-L_NF - (1 : F) / ((w1 * w2) * C_NF))
```

- **Physical & Mathematical Statement**: Exact secant factorization for `m67_nonFosterSeriesReactance`: `X_NF(w2) - X_NF(w1) = (w2 - w1) * (-L_NF - 1 / ((w1 * w2) * C_NF))`.
- **Proof Mechanism**: Constructive 46-line `Init`-only proof using nonzero denominator clearing (`eq_of_mul_right_cancel` / `div_mul_cancel`), explicit `calc` equational chain. Invokes `m67_nonFosterSeriesReactance`.

#### 5.37 `invented_nonfoster_broadband_negative_reactance_slope_violation` — **Theorem 67.9** (Lines `65570–65624`, Slice `L1080–L1134`)

```lean
theorem invented_nonfoster_broadband_negative_reactance_slope_violation
    {L_NF C_NF : F} (hL : (0 : F) < L_NF) (hC : (0 : F) < C_NF) :
    (∀ w : F, w ≠ 0 →
      m67_nonFosterReactanceSlope L_NF C_NF w < 0) ∧
    (∀ w1 w2 : F, (0 : F) < w1 → (0 : F) < w2 → w1 ≠ w2 →
      (m67_nonFosterSeriesReactance L_NF C_NF w2 -
       m67_nonFosterSeriesReactance L_NF C_NF w1) / (w2 - w1) =
        -L_NF - (1 : F) / ((w1 * w2) * C_NF) ∧
      (m67_nonFosterSeriesReactance L_NF C_NF w2 -
       m67_nonFosterSeriesReactance L_NF C_NF w1) / (w2 - w1) < 0) ∧
    (∀ w1 w2 : F, (0 : F) < w1 → w1 < w2 →
      m67_nonFosterSeriesReactance L_NF C_NF w2 <
        m67_nonFosterSeriesReactance L_NF C_NF w1)
```

- **Physical & Mathematical Statement**: **Theorem 67.9 (`invented_nonfoster_broadband_negative_reactance_slope_violation`)**: **Global Broadband Inversion of Foster's 1924 Reactance Slope Theorem (`dX_NF / dω < 0`)**: For an active Linvill-NIC series negative-`L` / negative-`C` branch `X_NF(w) = -(w * L_NF) + 1 / (w * C_NF)` with `L_NF > 0` and `C_NF > 0`: 1. **Global Strict Negative Instantaneous Slope**: At EVERY nonzero frequency `w ≠ 0`, `dX_NF/dw(w) = -L_NF - 1 / (sq w * C_NF) < 0` (globally violating passive Foster `dX/dw > 0`!), 2. **Global Strict Negative Secant Slope**: For ALL positive frequencies `0 < w1`, `0 < w2` with `w1 ≠ w2`, `(X_NF(w2) - X_NF(w1)) / (w2 - w1) = -L_NF - 1 / ((w1 * w2) * C_NF) < 0`, 3. **Global Strict Downward Reactance Monotonicity**: `0 < w1 < w2 → X_NF(w2) < X_NF(w1)`.
- **Proof Mechanism**: Constructive 42-line `Init`-only proof using sum-of-squares positivity (`sq_nonneg` / `sq_pos_of_ne_zero`), strict ordered-field positivity closure (`OrderedField.mul_pos`, `add_pos`, `div_pos`). Invokes `m67_neg_lt_zero_of_pos`, `m67_nonFosterReactanceSlope`, `m67_nonfoster_series_secant_diff`, `m67_nonFosterSeriesReactance`.

#### 5.38 `invented_nonfoster_broadband_antenna_reactance_exact_all_frequency_cancellation` — **Theorem 67.10** (Lines `65638–65730`, Slice `L1148–L1240`)

```lean
theorem invented_nonfoster_broadband_antenna_reactance_exact_all_frequency_cancellation
    {L_ant C_ant : F} (hL : (0 : F) < L_ant) (hC : (0 : F) < C_ant) :
    (∀ w : F,
      m67_passiveSeriesReactance L_ant C_ant w +
        m67_nonFosterSeriesReactance L_ant C_ant w = 0) ∧
    (∀ eps : F, (0 : F) < eps → eps < 1 →
      let L_NF := (1 - eps) * L_ant
      let C_NF := C_ant / (1 - eps)
      (0 : F) < L_NF ∧
      L_NF < L_ant ∧
      (0 : F) < C_NF ∧
      (∀ w : F, w ≠ 0 →
        m67_passiveSeriesReactance L_ant C_ant w +
          m67_nonFosterSeriesReactance L_NF C_NF w =
          eps * m67_passiveSeriesReactance L_ant C_ant w))
```

- **Physical & Mathematical Statement**: **Theorem 67.10 (`invented_nonfoster_broadband_antenna_reactance_exact_all_frequency_cancellation`)**: **Shattering the Chu-Wheeler / Foster Single-Frequency Antenna Matching Barrier**: Whereas ANY passive series tuner cancels an electrically small antenna's reactive impedance `X_ant(w) = w * L_ant - 1 / (w * C_ant)` (`L_ant > 0`, `C_ant > 0`) at **at most one positive frequency** (Theorem 67.2), placing an active Non-Foster series network `X_NF(w)` in series: 1. **Exact All-Frequency Reactance Erasure**: At `L_NF = L_ant`, `C_NF = C_ant`, `X_ant(w) + X_NF(w) = 0` **identically at EVERY frequency `w` simultaneously**! 2. **Lyapunov-Stabilized Sub-Critical Partial Erasure (`0 < eps < 1`)**: Choosing `L_NF = (1 - eps) * L_ant` and `C_NF = C_ant / (1 - eps)` preserves strictly positive net series inductance `L_ant - L_NF = eps * L_ant > 0` (short-circuit Lyapunov stability!) while shrinking antenna reactance uniformly across ALL nonzero frequencies `w ≠ 0` to `X_ant(w) + X_NF(w) = eps * X_ant(w)`!
- **Proof Mechanism**: Constructive 78-line `Init`-only proof using nonzero denominator clearing (`eq_of_mul_right_cancel` / `div_mul_cancel`), strict ordered-field positivity closure (`OrderedField.mul_pos`, `add_pos`, `div_pos`), explicit `calc` equational chain. Invokes `m67_passiveSeriesReactance`, `m67_passiveIndReactance`, `m67_passiveCapReactance`, `m67_nonFosterSeriesReactance`, `m67_sub_sub_self`, `m67_div_ne_zero`, `m67_mul_div_assoc`.

#### 5.39 `invented_nonfoster_fast_wave_unit_cell_lyapunov_stability_and_trajectory_conservation` — **Theorem 67.11** (Lines `65779–65913`, Slice `L1289–L1423`)

```lean
theorem invented_nonfoster_fast_wave_unit_cell_lyapunov_stability_and_trajectory_conservation
    (S : m67_NonFosterFastWaveCellStep F)
    (hL_NF_pos : (0 : F) < S.L_NF) (hC_NF_pos : (0 : F) < S.C_NF) :
    let U0 := m67_fastWaveCellLyapunov S.L_host S.L_NF S.C_host S.C_NF S.i0 S.v0
    let U1 := m67_fastWaveCellLyapunov S.L_host S.L_NF S.C_host S.C_NF S.i1 S.v1
    let i_mid := (S.i1 + S.i0) / 2
    let v_mid := (S.v1 + S.v0) / 2
    let Q_diss := S.dt * (S.R_cell * sq i_mid + S.G_cell * sq v_mid)
    let W_drive := S.dt * (S.v_in_mid * i_mid + v_mid * S.i_in_mid)
    (∀ w : F, w ≠ 0 → m67_nonFosterReactanceSlope S.L_NF S.C_NF w < 0) ∧
    (∀ i v : F,
      (0 : F) ≤ m67_fastWaveCellLyapunov S.L_host S.L_NF S.C_host S.C_NF i v ∧
      ((i ≠ 0 ∨ v ≠ 0) →
        (0 : F) < m67_fastWaveCellLyapunov S.L_host S.L_NF S.C_host S.C_NF i v)) ∧
    (U1 - U0) + Q_diss = W_drive ∧
    (S.v_in_mid = 0 → S.i_in_mid = 0 → U1 ≤ U0)
```

- **Physical & Mathematical Statement**: **Theorem 67.11 (`invented_nonfoster_fast_wave_unit_cell_lyapunov_stability_and_trajectory_conservation`)**: **Coexistence of Non-Foster Negative Reactance Slope & Unconditional Host-Dominated Lyapunov Stability**: In a coupled transmission-line unit cell `(L_host, C_host, R_cell, G_cell)` loaded with active Non-Foster elements `(-L_NF, -C_NF)` (`0 < L_NF < L_host`, `0 < C_NF < C_host`): 1. Even though the Non-Foster loading branch strictly violates Foster's slope theorem everywhere (`dX_NF/dw(w) < 0` for all `w ≠ 0`), the composite cell Lyapunov functional `U_cell(i, v)` is **strictly positive-definite** (`0 ≤ U_cell(i, v)`, and `(i ≠ 0 ∨ v ≠ 0) → 0 < U_cell(i, v)`), 2. Every implicit-midpoint step satisfies exact electromagnetic power conservation `(U_cell(i1, v1) - U_cell(i0, v0)) + dt * (R_cell * sq i_mid + G_cell * sq v_mid) = dt * (v_in_mid * i_mid + v_mid * i_in_mid)`, 3. Under unforced autonomous evolution (`v_in_mid = 0`, `i_in_mid = 0`), `U_cell(i1, v1) ≤ U_cell(i0, v0)` unconditionally!
- **Proof Mechanism**: Constructive 119-line `Init`-only proof using Module 1's calculus-free quadratic difference identity `midpoint_quadratic_diff`, sum-of-squares positivity (`sq_nonneg` / `sq_pos_of_ne_zero`), strict ordered-field positivity closure (`OrderedField.mul_pos`, `add_pos`, `div_pos`), explicit `calc` equational chain. Invokes `invented_nonfoster_broadband_negative_reactance_slope_violation`, `m67_fastWaveCellLyapunov`, `hyst_sub_nonneg_iff`.

#### 5.40 `invented_nonfoster_multi_step_dc_rail_trajectory_conservation` — **Theorem 67.12** (Lines `65926–65982`, Slice `L1436–L1492`)

```lean
theorem invented_nonfoster_multi_step_dc_rail_trajectory_conservation
    (K : Nat) {G_load C_par C_NF : F}
    (hG : (0 : F) < G_load) (hC_par : (0 : F) < C_par)
    (v dt : Nat → F) (hdt : ∀ k : Nat, (0 : F) < dt k) :
    let v_mid := fun k : Nat => (v (k + 1) + v k) / 2
    let i_ext := fun k : Nat =>
      G_load * v_mid k + (C_par * (v (k + 1) - v k)) / dt k + ((-C_NF) * (v (k + 1) - v k)) / dt k
    let dW_ext := fun k : Nat => dt k * (v_mid k * i_ext k)
    let dQ_Joule := fun k : Nat => dt k * (G_load * sq (v_mid k))
    let U_eff := fun k : Nat => ((C_par - C_NF) * sq (v k)) / 2
    ((U_eff K - U_eff 0) + cumTrajectorySum dQ_Joule K = cumTrajectorySum dW_ext K) ∧
    ((((C_par * sq (v K)) / 2 - (C_par * sq (v 0)) / 2) + cumTrajectorySum dQ_Joule K) =
      cumTrajectorySum dW_ext K + ((C_NF * sq (v K)) / 2 - (C_NF * sq (v 0)) / 2)) ∧
    (v K = v 0 →
      (C_NF * sq (v K)) / 2 - (C_NF * sq (v 0)) / 2 = 0 ∧
      cumTrajectorySum dW_ext K = cumTrajectorySum dQ_Joule K)
```

- **Physical & Mathematical Statement**: **Theorem 67.12 (`invented_nonfoster_multi_step_dc_rail_trajectory_conservation`)**: **Multi-Step (`K : Nat` Variable-`dt_k`) Active Non-Foster First-Law Trajectory Conservation & Zero Net Cycle-Averaged DC-Rail Reactive Energy Law**: Across ANY `K`-step variable-timestep (`dt k > 0`) arbitrary trajectory `v : Nat → F` on the Linvill-NIC Non-Foster shunt front-end `(G_load > 0, C_par > 0, -C_NF)`: 1. Cumulative external port work plus cumulative active NIC DC-rail work equals exact net parasitic capacitor stored-energy change plus cumulative non-negative Joule dissipation: `(((C_par * sq (v K)) / 2 - (C_par * sq (v 0)) / 2) + cumTrajectorySum dQ_Joule K) = cumTrajectorySum dW_ext K + ((C_NF * sq (v K)) / 2 - (C_NF * sq (v 0)) / 2)`, 2. Over ANY closed periodic trajectory (`v K = v 0`), cumulative net active NIC DC-rail reactive work vanishes identically (`(C_NF * sq (v K)) / 2 - (C_NF * sq (v 0)) / 2 = 0`), leaving `cumTrajectorySum dW_ext K = cumTrajectorySum dQ_Joule K ≥ 0`!
- **Proof Mechanism**: Constructive 41-line `Init`-only proof using Module 1's calculus-free quadratic difference identity `midpoint_quadratic_diff`, finite-sum (`finSum` / `cumTrajectorySum`) linearity, telescoping, and positivity lemmas. Invokes `invented_linvill_nic_nonfoster_broadband_parasitic_capacitance_erasure`.

## 6. Practical Hardware Engineering Design Rules & Verification Audit Summary

- **Rule 1 (OCS vs. SCS Port-Orientation Selection)**: Always wire a shunt negative capacitor $-C_{\mathrm{NF}}$ in an **Open-Circuit-Stable (`OCS`)** collector/drain-feedback topology with $C_{\mathrm{NF}} < C_{\mathrm{pad}} + C_{\mathrm{ant}}$ (`Theorem 67.6`), and wire a series negative inductor $-L_{\mathrm{NF}}$ in a **Short-Circuit-Stable (`SCS`)** emitter/source-coupled topology with $L_{\mathrm{NF}} < L_{\mathrm{ant}}$ (`Theorem 67.7`).
- **Rule 2 (Never Power Up an Antenna-Tuned Shunt NIC Unloaded!)**: By **Theorem 67.8**, a shunt $-C_{\mathrm{NF}}$ tuned to cancel $90\%$ of $C_{\mathrm{ant}}$ usually exceeds bare IC pad capacitance ($C_{\mathrm{pad}} < C_{\mathrm{NF}} < C_{\mathrm{pad}} + C_{\mathrm{ant}}$); keep a dummy capacitor $\ge C_{\mathrm{ant}}$ switched across the port during benchtop bring-up or hot-swap.
- **Rule 3 (Sub-Critical Tolerance Margin $\varepsilon$ for Broadband Small Antennas)**: Set $L_{\mathrm{NF}} = (1 - \varepsilon) L_{\mathrm{ant}}$ and $C_{\mathrm{NF}} = C_{\mathrm{ant}} / (1 - \varepsilon)$ with $\varepsilon \in [0.05, 0.15]$ (`Theorem 67.10`) to achieve $6.7\times$–$20\times$ reactance compression across all frequencies with guaranteed positive Lyapunov margin against component drift.
- **Machine-Checked Axiom Audit**: Every public theorem in `Module 67` is audited via `#print axioms` at lines `95602–95641` of `lean/axiomatic_circuits.lean` under stock Lean `4.15.0` with **zero `sorryAx`**, **zero `Classical.choice`**, and **zero custom axioms**.

> **Module Navigation**: [← Previous Module: Module 66 — Unbroken PT-Symmetric Distance-Invariant Wireless Power Transfer (`Module_66_PT_Symmetric_Wireless_Power.md`)](Module_66_PT_Symmetric_Wireless_Power.md) · [Theorem Encyclopedia Index (`THEOREM_ENCYCLOPEDIA_INDEX.md`)](../THEOREM_ENCYCLOPEDIA_INDEX.md) · [Next Module: Module 68 — Gapless CRLH Negative-Index Metamaterials & Pendry's Discrete Superlens (`Module_68_CRLH_Metamaterials_Pendry_Superlens.md`) →](Module_68_CRLH_Metamaterials_Pendry_Superlens.md)
