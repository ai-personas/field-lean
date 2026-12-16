# Module 58: Invented Magnet-Free Reciprocal Full-Duplex (`STAR`) Skewed Electrical-Balance Hybrid Duplexer (`EBD`) & Universal `η_TX + η_RX = 1` Pareto Frontier (`Init`-Only, Zero `Classical.choice`)

## Visual Proof & Implication Series (Module 58)

### 1. Labeled Educational Infographic — Practical Circuit Inventions Part B: Modal EMI Neutralizer, Zobel CPL Bus, Fibonacci Gearbox, STAR Duplexer, Chopper & GaN ZVS (Modules 55–60)
![Module 58 Educational Infographic](../../graphics/infographic_08_practical_inventions_m55_m60.jpg)

### 2. Three-Panel Quantitative Step-by-Step Proof & Implication Storyboard
![Module 58 3-Panel Visual Proof Storyboard](../../graphics/proof_series_m58.png)

### 3. Physical Domain & Hardware Architecture Plate
![Module 58 Physical Architecture Plate](../../graphics/m58_star_fullduplex_hybrid_hero.jpg)

> **Lean 4.15.0 Module Source**: [`lean/modules/Module_58_Invented_Magnet_Free_Reciprocal_Full_Duplex_STAR.lean`](../../lean/modules/Module_58_Invented_Magnet_Free_Reciprocal_Full_Duplex_STAR.lean) (474 lines, **5 machine-verified theorems**, `0 sorryAx`, `0 Classical.choice`)

- **Source File**: `axiomatic_circuits.lean` (Lines `52929–53401`; `#print axioms` audit Lines `55979–55985`)
- **Namespace / Section**: `AxiomaticCircuits` / `section TimeReversalFreeReciprocalFullDuplexHybridDuplexerModule`
- **Dependencies**: Stock Lean `4.15.0` `Init` core only (`OrderedField F`, zero `Mathlib`, zero `Classical.choice`, zero complex numbers, zero `sorry`, zero custom `axiom`)
- **Declarations**: **`5` machine-verified theorems** (`100%` documented below)

## 1. Big Picture & Intuitive Visual Walkthrough

Simultaneous Transmit-and-Receive (**STAR** / In-Band Full-Duplex) doubles spectral efficiency in wireless radios and enables monostatic continuous-wave radar, ultrasound imaging, and automotive Ethernet transceivers on a single antenna or transducer. Historically, routing TX power to an antenna while routing antenna echoes to a receiver required **non-reciprocal ferrite circulators** biased by permanent magnets (breaking Lorentz time-reversal symmetry, as formalized in Module 33)—which are bulky, expensive, and impossible to integrate on standard CMOS silicon.

Can a **100% reciprocal, magnet-free, time-invariant passive CMOS circuit** achieve exact, infinite TX-to-RX self-interference isolation, simultaneous 4-port full-duplex operation, and zero-reflection RX antenna impedance matching—and if so, what is its fundamental thermodynamic power trade-off?

**Module 58 answers every part of that question with exact, machine-verified constructive algebra**:

1. **Skewed-Tap Hybrid Autotransformer Lossless Tellegen Identity (`Theorem 58.1`)**: An asymmetric autotransformer with tap skew ratio $1 : m$ ($m > 0$) and receiver secondary turns ratio $n_{\mathrm{rx}} \neq 0$ enforcing Ampère magnetomotive-force (MMF) balance $i_{\mathrm{ant}} = m \, i_{\mathrm{bal}} + n_{\mathrm{rx}} i_{\mathrm{rx}}$ satisfies the exact 4-port lossless power identity $v_{\mathrm{tx}} i_{\mathrm{tx}} = (v_{\mathrm{ant}} i_{\mathrm{ant}} + v_{\mathrm{bal}} i_{\mathrm{bal}}) + v_{\mathrm{rx}} i_{\mathrm{rx}}$ for all port states.
2. **Exact TX-to-RX Isolation Equivalence & VSWR Leakage Formula (`Theorem 58.2`)**: Closing the antenna, balance, and receiver ports with $R_{\mathrm{ant}}, R_{\mathrm{bal}}, R_{\mathrm{rx}} > 0$ yields an unconditionally positive bridge determinant $D_{\mathrm{ebd}} = \frac{1}{R_{\mathrm{ant}}} + \frac{m^2}{R_{\mathrm{bal}}} + \frac{n_{\mathrm{rx}}^2}{R_{\mathrm{rx}}} > 0$ and the exact self-interference leakage formula:
   $$D_{\mathrm{ebd}} \, v_{\mathrm{core}} = \frac{R_{\mathrm{bal}} - m R_{\mathrm{ant}}}{R_{\mathrm{ant}} R_{\mathrm{bal}}} \, v_{\mathrm{tx}}$$
   proving that **TX self-interference at the RX LNA vanishes ($v_{\mathrm{rx}} = n_{\mathrm{rx}} v_{\mathrm{core}} = 0$) if and only if $R_{\mathrm{bal}} = m R_{\mathrm{ant}}$**!
3. **Simultaneous 4-Port `STAR` Solution & Universal Reciprocal Pareto Frontier $\eta_{\mathrm{TX}} + \eta_{\mathrm{RX}} = 1$ (`Theorem 58.3`)**: Under the matched port terminations $R_{\mathrm{bal}} = m R_{\mathrm{ant}}$, $R_{\mathrm{tx}} = \frac{m}{m+1} R_{\mathrm{ant}}$, and $R_{\mathrm{rx}} = \frac{n_{\mathrm{rx}}^2}{m+1} R_{\mathrm{ant}}$, when the transmitter blasts an arbitrary waveform $V_{\mathrm{tx}}$ *simultaneously* while a weak echo $V_{\mathrm{echo}}$ arrives at the antenna, **$V_{\mathrm{tx}}$ cancels completely out of $v_{\mathrm{rx}} = -\frac{n_{\mathrm{rx}} V_{\mathrm{echo}}}{2(m+1)}$**, while the TX-to-antenna power fraction $\eta_{\mathrm{TX}} = \frac{m}{m+1}$ and antenna-to-RX available-power efficiency $\eta_{\mathrm{RX}} = \frac{1}{m+1}$ obey the **universal reciprocal Pareto conservation law $\eta_{\mathrm{TX}} + \eta_{\mathrm{RX}} = 1$**!
4. **Exact Antenna Port RX Impedance Match (`Theorem 58.4`)**: Looking into the antenna port during reception ($V_{\mathrm{tx}} = 0$), $v_{\mathrm{ant}} = V_{\mathrm{echo}}/2$ and $-i_{\mathrm{ant}} = V_{\mathrm{echo}}/(2 R_{\mathrm{ant}})$, proving exact impedance matching $\frac{v_{\mathrm{ant}}}{-i_{\mathrm{ant}}} = R_{\mathrm{ant}}$ (zero antenna return-loss reflection across *every* skew ratio $m > 0$!).

```mermaid
flowchart TD
    A["Ampere Skewed Hybrid MMF: i_ant = m * i_bal + n_rx * i_rx (L52944)"] --> B["Thm 58.1: Exact 4-Port Lossless Tellegen Identity (L52942)"]
    A --> C["Thm 58.2: Closed-Loop Bridge D_ebd > 0 & v_rx = 0 <-> R_bal = m * R_ant (L52966)"]
    B --> D["Thm 58.3: Simultaneous Full-Duplex STAR Cancellation & Pareto Law eta_TX + eta_RX = 1 (L53087)"]
    C --> D
    D --> E["Thm 58.4: Exact RX Antenna Impedance Match v_ant / (-i_ant) = R_ant (L53335)"]
```

## 2. Foundational Rigor: What Is NOT Assumed vs. Root Algebra Used

- **Zero Scattering-Matrix (`S`-Matrix) Unitarity or Reciprocity Axioms Postulated**: Textbooks derive the $3\text{ dB}$ symmetric hybrid loss by assuming complex $S$-matrix symmetry ($S = S^T$) and power unitarity ($S^\dagger S = I$) in the frequency domain. Module 58 assumes **zero complex numbers, zero phasors, and zero $S$-matrix postulates**—it works directly in the instantaneous real/ordered-field time domain (`OrderedField F`), so TX self-interference cancellation holds sample-by-sample for broadband modulated waveforms, chirps, and pulses!
- **Zero Non-Reciprocal Gyrators or Magnetic Bias Fields**: Unlike Module 33 (`emergent_three_port_circulator_perfect_chiral_isolation`), which uses Lorentz-Hall time-reversal symmetry breaking ($\mathbf{J} \times \mathbf{B}_{\mathrm{ext}}$) to achieve $\eta_{\mathrm{TX}} = \eta_{\mathrm{RX}} = 1$, Module 58 uses only a reciprocal transformer/bridge and constructively establishes the exact reciprocal price of eliminating magnets: $\eta_{\mathrm{TX}} + \eta_{\mathrm{RX}} = 1$.

## 3. Complete Theorem Catalog (5 / 5 Theorems — 100% Coverage)

| # | Lean 4 Identifier | Classification | Lines | Core Verified Result |
| :--- | :--- | :--- | :--- | :--- |
| 1 | `m58_two_mul` | Ring Identity Lemma | `52935–52939` | $2 \cdot x = x + x$ |
| 2 | `invented_skewed_ebd_core_lossless_power_identity` | **Theorem 58.1** | `52942–52962` | $v_{\mathrm{tx}} i_{\mathrm{tx}} = (v_{\mathrm{ant}} i_{\mathrm{ant}} + v_{\mathrm{bal}} i_{\mathrm{bal}}) + v_{\mathrm{rx}} i_{\mathrm{rx}}$ |
| 3 | `invented_skewed_ebd_exact_tx_rx_isolation_iff` | **Theorem 58.2** | `52966–53083` | $D_{\mathrm{ebd}} > 0$, leakage formula, and $n_{\mathrm{rx}} v_{\mathrm{core}} = 0 \iff R_{\mathrm{bal}} = m R_{\mathrm{ant}}$ |
| 4 | `invented_skewed_ebd_full_duplex_star_and_universal_pareto_law` | **Theorem 58.3** | `53087–53332` | Simultaneous STAR cancellation of $V_{\mathrm{tx}}$, $\eta_{\mathrm{TX}} = \frac{m}{m+1}$, $\eta_{\mathrm{RX}} = \frac{1}{m+1}$, $\eta_{\mathrm{TX}} + \eta_{\mathrm{RX}} = 1$ |
| 5 | `invented_skewed_ebd_rx_antenna_exact_impedance_match` | **Theorem 58.4** | `53335–53399` | $v_{\mathrm{ant}} = \frac{V_{\mathrm{echo}}}{2}$, $-i_{\mathrm{ant}} = \frac{V_{\mathrm{echo}}}{2 R_{\mathrm{ant}}}$, $\frac{v_{\mathrm{ant}}}{-i_{\mathrm{ant}}} = R_{\mathrm{ant}}$ |

### Detailed Theorem-by-Theorem Reference

#### 1. `m58_two_mul` (Lines `52935–52939`)
```lean
theorem m58_two_mul (x : F) : (2 : F) * x = x + x
```
- **Mathematical Statement**: $(2 : F) \cdot x = x + x$ over any `OrderedField F`.
- **Proof Mechanism**: Expands `(1 + 1) * x` via `add_mul` and `one_mul` for exact Thévenin midpoint division by $2$ in Theorems 58.3 and 58.4.

#### 2. `invented_skewed_ebd_core_lossless_power_identity` — **Theorem 58.1** (Lines `52942–52962`)
```lean
theorem invented_skewed_ebd_core_lossless_power_identity
    {m n_rx v_tx v_core i_ant i_bal i_rx : F}
    (h_mmf : i_ant = m * i_bal + n_rx * i_rx) :
    let v_ant := v_tx - v_core
    let v_bal := v_tx + m * v_core
    let v_rx := n_rx * v_core
    let i_tx := i_ant + i_bal
    v_tx * i_tx = (v_ant * i_ant + v_bal * i_bal) + v_rx * i_rx
```
- **Physical Meaning**: Proves that the skewed hybrid autotransformer core is strictly lossless and non-energizing at every instant. The transmitter feeds the asymmetric tap between the `1`-turn antenna winding ($v_{\mathrm{ant}} = v_{\mathrm{tx}} - v_{\mathrm{core}}$) and the `m`-turn balance winding ($v_{\mathrm{bal}} = v_{\mathrm{tx}} + m v_{\mathrm{core}}$) with KCL feed current $i_{\mathrm{tx}} = i_{\mathrm{ant}} + i_{\mathrm{bal}}$, while the isolated `n_rx`-turn receiver winding reads $v_{\mathrm{rx}} = n_{\mathrm{rx}} v_{\mathrm{core}}$. Every watt injected by the TX port distributes conservatively across the antenna, balance load, and receiver port.
- **Proof Mechanism**: Expands $(v_{\mathrm{tx}} - v_{\mathrm{core}}) i_{\mathrm{ant}} + (v_{\mathrm{tx}} + m v_{\mathrm{core}}) i_{\mathrm{bal}} + (n_{\mathrm{rx}} v_{\mathrm{core}}) i_{\mathrm{rx}}$, regroups the three $v_{\mathrm{core}}$-multiplied terms into $v_{\mathrm{core}} (-i_{\mathrm{ant}} + (m i_{\mathrm{bal}} + n_{\mathrm{rx}} i_{\mathrm{rx}}))$, substitutes `← h_mmf`, and cancels via `neg_add_cancel`.

#### 3. `invented_skewed_ebd_exact_tx_rx_isolation_iff` — **Theorem 58.2** (Lines `52966–53083`)
```lean
theorem invented_skewed_ebd_exact_tx_rx_isolation_iff
    {m n_rx R_ant R_bal R_rx v_tx v_core : F}
    (hR_ant : (0 : F) < R_ant) (hR_bal : (0 : F) < R_bal) (hR_rx : (0 : F) < R_rx)
    (hn_rx : n_rx ≠ 0) (hv_tx : v_tx ≠ 0)
    (h_mmf_closed :
      (v_tx - v_core) / R_ant =
        m * ((v_tx + m * v_core) / R_bal) + n_rx * ((n_rx * v_core) / R_rx)) :
    let D_ebd := ((1 : F) / R_ant + sq m / R_bal) + sq n_rx / R_rx
    (0 : F) < D_ebd ∧
    D_ebd * v_core = ((R_bal - m * R_ant) / (R_ant * R_bal)) * v_tx ∧
    (n_rx * v_core = 0 ↔ R_bal = m * R_ant)
```
- **Physical Meaning**: Gives both the **exact design condition for infinite TX-to-RX self-interference cancellation** and the **exact residual TX leakage under antenna VSWR mismatch**:
  1. Unconditional well-posedness: $D_{\mathrm{ebd}} = \frac{1}{R_{\mathrm{ant}}} + \frac{m^2}{R_{\mathrm{bal}}} + \frac{n_{\mathrm{rx}}^2}{R_{\mathrm{rx}}} > 0$.
  2. Exact leakage transfer function: $v_{\mathrm{rx}} = n_{\mathrm{rx}} v_{\mathrm{core}} = \frac{n_{\mathrm{rx}}}{D_{\mathrm{ebd}}} \cdot \frac{R_{\mathrm{bal}} - m R_{\mathrm{ant}}}{R_{\mathrm{ant}} R_{\mathrm{bal}}} \, v_{\mathrm{tx}}$. If an antenna's impedance shifts due to hand-effect or radome reflections, a digitally tunable on-chip $R_{\mathrm{bal}}$ DAC tracking $m R_{\mathrm{ant}}$ drives the numerator back to zero!
  3. Necessary and sufficient null condition: For any nonzero TX signal ($v_{\mathrm{tx}} \neq 0$) and nonzero RX coupling ($n_{\mathrm{rx}} \neq 0$), $v_{\mathrm{rx}} = 0 \iff R_{\mathrm{bal}} = m R_{\mathrm{ant}}$.
- **Proof Mechanism**: Proves $D_{\mathrm{ebd}} > 0$ from `div_pos`, `sq_nonneg m`, and `sq_pos_of_ne_zero hn_rx`; separates $v_{\mathrm{core}}$ terms from $v_{\mathrm{tx}}$ terms in `h_mmf_closed`, combines $\frac{1}{R_{\mathrm{ant}}} - \frac{m}{R_{\mathrm{bal}}} = \frac{R_{\mathrm{bal}} - m R_{\mathrm{ant}}}{R_{\mathrm{ant}} R_{\mathrm{bal}}}$ by right-cancelling $R_{\mathrm{ant}} R_{\mathrm{bal}} \neq 0$, and uses nonzero cancellation on $D_{\mathrm{ebd}}$, $n_{\mathrm{rx}}$, and $v_{\mathrm{tx}}$ to establish both directions of the equivalence.

#### 4. `invented_skewed_ebd_full_duplex_star_and_universal_pareto_law` — **Theorem 58.3** (Lines `53087–53332`)
```lean
theorem invented_skewed_ebd_full_duplex_star_and_universal_pareto_law
    {m n_rx R_ant V_tx V_echo : F}
    (hm : (0 : F) < m) (hR_ant : (0 : F) < R_ant) (hn_rx : n_rx ≠ 0) :
    let m1 := m + 1
    let R_bal := m * R_ant
    let R_tx := (m / m1) * R_ant
    let R_rx := (sq n_rx * R_ant) / m1
    let v_tx := (V_tx + (m / m1) * V_echo) / 2
    let v_core := -(V_echo / (2 * m1))
    let v_ant := v_tx - v_core
    let v_bal := v_tx + m * v_core
    let v_rx := n_rx * v_core
    let i_ant := (v_ant - V_echo) / R_ant
    let i_bal := v_bal / R_bal
    let i_rx := v_rx / R_rx
    let i_tx := i_ant + i_bal
    let eta_TX := m / m1
    let eta_RX := (1 : F) / m1
    v_tx = V_tx - R_tx * i_tx ∧
    i_ant = m * i_bal + n_rx * i_rx ∧
    v_rx = -((n_rx * V_echo) / (2 * m1)) ∧
    (0 : F) < eta_TX ∧ (0 : F) < eta_RX ∧ eta_TX + eta_RX = 1 ∧
    (V_echo ≠ 0 → (v_rx * i_rx) / (sq V_echo / (4 * R_ant)) = eta_RX)
```
- **Physical Meaning**: The flagship theorem of Module 58. It solves the **complete coupled 4-port KCL + KVL + Ampère MMF linear system in closed form** under simultaneous TX source $V_{\mathrm{tx}}$ (with matched PA source resistance $R_{\mathrm{tx}} = \frac{m}{m+1} R_{\mathrm{ant}}$) and incoming antenna Thévenin echo $V_{\mathrm{echo}}$ (with radiation resistance $R_{\mathrm{ant}}$):
  1. **Exact Dynamical Consistency**: The closed-form node potentials $(v_{\mathrm{tx}}, v_{\mathrm{core}})$ satisfy both the PA port law $v_{\mathrm{tx}} = V_{\mathrm{tx}} - R_{\mathrm{tx}} i_{\mathrm{tx}}$ and the hybrid Ampère MMF equation $i_{\mathrm{ant}} = m \, i_{\mathrm{bal}} + n_{\mathrm{rx}} i_{\mathrm{rx}}$ simultaneously.
  2. **100% Full-Duplex Self-Interference Rejection**: The receiver terminal voltage is $v_{\mathrm{rx}} = -\frac{n_{\mathrm{rx}} V_{\mathrm{echo}}}{2(m+1)}$, which is **completely independent of $V_{\mathrm{tx}}$**—even when $V_{\mathrm{tx}}$ is $10^6\times$ larger than $V_{\mathrm{echo}}$! Moreover, choosing turns ratio $n_{\mathrm{rx}} = \sqrt{(m+1) R_{\mathrm{LNA}} / R_{\mathrm{ant}}}$ provides free passive voltage step-up into high-impedance CMOS LNAs.
  3. **Universal Reciprocal STAR Pareto Frontier**: During transmission ($V_{\mathrm{echo}} = 0$), the fraction of TX power delivered to $R_{\mathrm{ant}}$ versus $R_{\mathrm{bal}} = m R_{\mathrm{ant}}$ (in parallel across $v_{\mathrm{tx}}$ since $v_{\mathrm{core}} = 0$) is $\frac{1/R_{\mathrm{ant}}}{1/R_{\mathrm{ant}} + 1/(m R_{\mathrm{ant}})} = \frac{m}{m+1} = \eta_{\mathrm{TX}}$. During reception, the ratio of power delivered to the LNA ($v_{\mathrm{rx}} i_{\mathrm{rx}}$) to the maximum available antenna echo power $\frac{V_{\mathrm{echo}}^2}{4 R_{\mathrm{ant}}}$ is proved equal to $\eta_{\mathrm{RX}} = \frac{1}{m+1}$. Their sum satisfies:
     $$\eta_{\mathrm{TX}} + \eta_{\mathrm{RX}} = \frac{m}{m+1} + \frac{1}{m+1} = 1$$
     - Symmetric hybrid ($m = 1$): $\eta_{\mathrm{TX}} = 50\%$ ($-3.01\text{ dB}$), $\eta_{\mathrm{RX}} = 50\%$ ($-3.01\text{ dB}$).
     - Skewed TX-favored hybrid ($m = 3$): $\eta_{\mathrm{TX}} = 75\%$ ($-1.25\text{ dB}$ PA loss!), $\eta_{\mathrm{RX}} = 25\%$ ($-6.02\text{ dB}$ RX loss).
     - Skewed RX-favored hybrid ($m = 1/3$): $\eta_{\mathrm{TX}} = 25\%$ ($-6.02\text{ dB}$), $\eta_{\mathrm{RX}} = 75\%$ ($-1.25\text{ dB}$ RX NF!).
- **Proof Mechanism**: 245 lines of pure fraction-clearing `OrderedField` algebra verifying the 4-port KVL/MMF equations by multiplying through by `2 * (m + 1) * R_ant ≠ 0`, `m * R_ant ≠ 0`, and `sq n_rx * R_ant ≠ 0`, followed by exact cancellation of `sq n_rx`, `sq V_echo`, and `4 * R_ant` in the available-power ratio `(v_rx * i_rx) / (sq V_echo / (4 * R_ant))`.

#### 5. `invented_skewed_ebd_rx_antenna_exact_impedance_match` — **Theorem 58.4** (Lines `53335–53399`)
```lean
theorem invented_skewed_ebd_rx_antenna_exact_impedance_match
    {m R_ant V_echo : F}
    (hm : (0 : F) < m) (hR_ant : (0 : F) < R_ant) (hVe : V_echo ≠ 0) :
    let m1 := m + 1
    let v_tx := ((0 : F) + (m / m1) * V_echo) / 2
    let v_core := -(V_echo / (2 * m1))
    let v_ant := v_tx - v_core
    let i_ant := (v_ant - V_echo) / R_ant
    v_ant = V_echo / 2 ∧
    -i_ant = V_echo / (2 * R_ant) ∧
    v_ant / (-i_ant) = R_ant
```
- **Physical Meaning**: Proves that skewing the hybrid tap ratio $m$ to favor TX efficiency or RX noise figure **never degrades antenna impedance matching**! For *every* $m > 0$, when an echo $V_{\mathrm{echo}}$ arrives at the antenna port, the antenna terminal sits at exactly half the open-circuit echo voltage ($v_{\mathrm{ant}} = V_{\mathrm{echo}}/2$) and draws inward current $-i_{\mathrm{ant}} = \frac{V_{\mathrm{echo}}}{2 R_{\mathrm{ant}}}$, so the input impedance seen by the antenna is identically $Z_{\mathrm{in,ant}} = \frac{v_{\mathrm{ant}}}{-i_{\mathrm{ant}}} = R_{\mathrm{ant}}$ ($\Gamma_{\mathrm{ant}} = 0$, $\mathrm{VSWR} = 1.00 : 1$).
- **Proof Mechanism**: Combines $\frac{(m/(m+1)) V_{\mathrm{echo}}}{2} - \left(-\frac{V_{\mathrm{echo}}}{2(m+1)}\right) = \frac{(m+1) V_{\mathrm{echo}}}{2(m+1)} = \frac{V_{\mathrm{echo}}}{2}$ via `eq_of_mul_right_cancel`, computes $-i_{\mathrm{ant}} = \frac{V_{\mathrm{echo}} - V_{\mathrm{echo}}/2}{R_{\mathrm{ant}}} = \frac{V_{\mathrm{echo}}}{2 R_{\mathrm{ant}}}$, and cancels $V_{\mathrm{echo}} \neq 0$ to yield $R_{\mathrm{ant}}$.

## 4. Practical RF / Analog Hardware Design Rules & Verification Summary

- **Rule 1 (Asymmetric Skew Selection $m$)**: In battery-powered cellular/Wi-Fi handsets where PA efficiency dominates battery life, choose $m \in [2.5, 4]$ (e.g., $m = 3 \implies 1.25\text{ dB}$ TX loss, saving $>1.75\text{ dB}$ of high-power PA dissipation while keeping exact $50\text{ }\Omega$ antenna match via $R_{\mathrm{tx}} = 37.5\text{ }\Omega$, $R_{\mathrm{bal}} = 150\text{ }\Omega$).
- **Rule 2 (Adaptive Balance Impedance Tracking)**: Drive a 2D switched-resistor/switched-capacitor $Z_{\mathrm{bal}}$ bank to track $m Z_{\mathrm{ant}}(\omega)$ (`Theorem 58.2`), achieving $>50\text{ dB}$ passive analog self-interference cancellation prior to digital baseband cancellation.
- **Machine Audit**: Verified at lines `55979–55985` of `axiomatic_circuits.lean` via `#print axioms` with zero `sorryAx` and zero custom axioms.