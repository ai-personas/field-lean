# Pack 64 ([`FieldLean/Circuits/ChiralFluctuationAndParametric.lean`](../../../FieldLean/Circuits/ChiralFluctuationAndParametric.lean)) SPICE & Bench Verification Report

**Module:** [`FieldLean/Circuits/ChiralFluctuationAndParametric.lean`](../../../FieldLean/Circuits/ChiralFluctuationAndParametric.lean) — Parametric Self-Start Threshold ($m > 2/Q$) vs. Closed Self-Pump Back-Action Dichotomy  
**Pack:** `pack_64_m174_parametric_threshold_vs_back_action_dichotomy`  
**Simulators:** `ngspice-39` (trapezoidal integration, `reltol=1e-6`, `abstol=1e-12`, `vntol=1e-9`) + `scipy.integrate.solve_ivp(..., method='DOP853', rtol=1e-12, atol=1e-14)`  
**Result:** **4/4 PASS** (wall time: `11.84 s`, zero errors/warnings)

## 1. Common Circuit Architecture & Physical Parameters

All four benchmarks use a battery-free, zero-DC-supply series resonant tank seeded solely with $V_{C0}(0) = 1.00\text{ mV}$ ($q(0) = 1.00\text{ nC}$, $U_{\text{elec}}(0) = 0.50\text{ pJ}$) and coupled to a full-wave COTS bridge rectifier:

| Parameter | Value | Physical Role |
| :--- | :--- | :--- |
| Tank inductance $L$ | `10 mH` | Resonant magnetic storage |
| Coil winding resistance $R_{\text{coil}}$ | `2.0 Ω` | Primary ohmic loss ($Q_0 = \omega_0 L / R_{\text{coil}} = 50.0$) |
| Base tank capacitance $C_0$ | `1.0 µF` ($S_0 = 10^6\text{ F}^{-1}$) | Natural frequency $f_0 = 1591.55\text{ Hz}$ ($\omega_0 = 10^4\text{ rad/s}$) |
| Mathieu self-start threshold | $2/Q_0 = 0.0400$ | Unloaded parametric threshold (diodes off at 1 mV seed) |
| Cubic varactor stiffening $\gamma_3$ | `0.002 V^-2` | Charge-conserving saturation $V_C = S_0(1 + m(t))q + \gamma_3 S_0^3 q^3$ |
| Bridge rectifier | `4× 1N4148` | `.model D1N4148 D(IS=2.52n RS=0.568 N=1.752 CJO=4p M=0.4 TT=20n)` |
| Filter & DC load | `10 µF` ‖ `2.2 kΩ` | Floating DC output across bridge (`1 GΩ` ground reference only) |

To guarantee exact charge conservation ($i_C = \dot{q}$) in `ngspice-39`, the modulated nonlinear capacitor is realized as the linear physical `1 µF` capacitor `C0` (`ic=1m`) in series with a behavioral elastance voltage source `B_mod` driven by $V_{C0} = q/C_0$.

## 2. Benchmark Summary Table (`ngspice-39` + `DOP853`)

| ID | Benchmark | Key Measured Outputs | Closure / Parity | Status |
| :--- | :--- | :--- | :--- | :--- |
| **B174_01** | Sub-Threshold Ambient Pump ($m = 0.02 < 0.04$) | $V_{C0,\text{pk}}$ decays `1.00 mV` $\to$ `1.474 µV`; $V_{\text{load}} = 0.0005\text{ nV}$ (`~0 V`) | Decay ratio `1.474e-3` | **PASS** |
| **B174_02** | Super-Threshold Ambient Pump + Varactor ($m = 0.15 > 0.04$) | $V_{\text{load}} = 2.0121\text{ V}$ (`28.3 mV` ripple), $V_{C0,\text{pk}} = 3.3870\text{ V}$; $P_{\text{mech}} = 4.1206\text{ mW}$ vs. $P_{\text{sum}} = 4.1200\text{ mW}$ | Energy closure `1.517e-4` (`0.015%`) | **PASS** |
| **B174_03** | Threshold Boundary Sweep ($m = 0.03$ vs. $m = 0.08$) | $m=0.03$: `4.028 µV` (`0.0001 nV` DC); $m=0.08$: `1.4757 V` (`0.3317 V` DC, `0.0500 mW`) | Separation ratio `3.66e5×` | **PASS** |
| **B174_04** | Closed Self-Pumped Box ($E_0 = 20\,\mu\text{J}$, $F_x = -\frac{1}{2}S_0\alpha q^2$) | `ngspice-39`: $H_{\text{tot}}$ `20.00` $\to$ `0.000763 µJ` (`99.9962%` drained), peak $V_{C0}=1.2092\text{ V}$, final $V_{\text{load}}=0.2126\,\mu\text{V}$; `DOP853`: $H_{\text{tot}}$ `20.00` $\to$ `0.000778 µJ` (`99.9961%` drained), peak $V_{C0}=1.2070\text{ V}$, final $V_{\text{load}}=0.2111\,\mu\text{V}$ | Peak $V_{C0}$ parity `0.182%`; $\max(\Delta H)/H_0$: `9.12e-9` (SPICE) / `1.69e-16` (DOP853) | **PASS** |

## 3. Detailed Energy Balance & Physics Verification

### `B174_01` — Sub-Threshold Ambient Pump ($m = 0.02 < 2/Q_0 = 0.04$)
With external $2f_0$ elastance modulation $m = 0.02$, the Mathieu Floquet growth rate is negative ($\gamma = \frac{\omega_0}{4}(m - 2/Q_0) = -50\text{ s}^{-1}$). Over `150 ms`, the initial `1.00 mV` seed decays exponentially to `1.474 µV` peak (`1.474e-3` decay factor) and the rectified DC load voltage remains at `0.0005 nV` (`max |V_load| = 8.1e-5 µV`).

### `B174_02` — Super-Threshold Ambient Pump + Varactor Detuning ($m = 0.15 > 2/Q_0 = 0.04$)
At $m = 0.15$, the tank self-starts from `1.00 mV` ($\gamma = +275\text{ s}^{-1}$) and saturates via cubic varactor stiffening ($\gamma_3 = 0.002\text{ V}^{-2}$) plus bridge loading into a stable limit cycle ($V_{C0,\text{pk}} = 3.3870\text{ V}$, $V_{\text{load}} = 2.0121\text{ V}$ with `28.29 mV` peak-to-peak ripple). Integrating over 20 exact tank periods ($20 T_0 = 12.5664\text{ ms}$) in deep steady state ($t \in [0.470, 0.48257]\text{ s}$) confirms exact open-system energy closure:

- **Mechanical pull power** $P_{\text{mech}} = \left\langle \frac{1}{2} C_0 V_{C0}^2 \cdot 2\omega_0 m \cos(2\omega_0 t) \right\rangle$: **`4.120632 mW`** (electrical port $\langle -V_{\text{mod}} i_{C0} \rangle = \mathbf{4.120032\text{ mW}}$)
- **DC load power** $P_{\text{load}} = \langle V_{\text{load}}^2 / R_{\text{load}} \rangle$: **`1.841566 mW`** (`44.7%`)
- **Coil ohmic loss** $P_{\text{coil}} = \langle R_{\text{coil}} i_L^2 \rangle$: **`1.077655 mW`** (`26.2%`)
- **Bridge diode loss** $P_{\text{diodes}} = \langle V_{\text{tank}} i_{\text{br}} - V_{\text{load}} i_{\text{dc}} \rangle$: **`1.200786 mW`** (`29.1%`)
- **Total electrical dissipation** $P_{\text{load}} + P_{\text{coil}} + P_{\text{diodes}}$: **`4.120007 mW`**
- **Closure error:** `0.0152%` (`1.517e-4`) against analytic $P_{\text{mech}}$ and `5.98e-6` (`6 ppm`) against electrical port work.

### `B174_03` — Sharp Mathieu Threshold Boundary Sweep ($m = 0.03$ vs. $m = 0.08$)
A dual-channel simultaneous `ngspice-39` sweep across $2/Q_{\text{eff}} = 0.04$ verifies the sharp bifurcation predicted by Lean's `parPmp_parametric_self_start_threshold_iff`:
- **Channel A ($m = 0.03 < 0.04$):** decays from `1.00 mV` to `4.028 µV`, with $V_{\text{load}} = 5.4\times 10^{-5}\text{ nV}$.
- **Channel B ($m = 0.08 > 0.04$):** self-starts to $V_{C0,\text{pk}} = 1.4757\text{ V}$ and delivers continuous $V_{\text{load}} = 0.3317\text{ V}$ ($P_{\text{load}} = 0.0500\text{ mW}$), an amplitude separation ratio of **`3.66 × 10⁵×`**.

### `B174_04` — Closed Self-Pumped Coupled Electromechanical Box (`ngspice-39` + `DOP853`)
Replacing the external pump with an internal $2\omega_0$ mechanical resonator initialized at $E_0 = 20.0\,\mu\text{J}$ ($m(0) = \alpha x(0) = 0.15$, $C_m = K = 1.77777778\text{ mF}$, $L_m = 1.40625\,\mu\text{H}$, $Q_m = 1000$) coupled via the exact variational back-action force $F_x = -\frac{1}{2} S_0 \alpha q^2$ ($V_{fm} = -2.8125\times 10^{-4} V_{C0}^2$) confirms the closed-box dichotomy:
- The tank briefly self-starts from `1.00 mV` to `1.2092 V` (`ngspice-39`) / `1.2070 V` (`DOP853`), charging $V_{\text{load}}$ transiently to `0.1262 V` / `0.1251 V`.
- Exact back-action force $F_x$ drains the mechanical mode below $2/Q_0$, collapsing the electrical oscillation to `0.00014 µV` and $V_{\text{load}}$ to `0.21 µV` (`0 V` steady state, zero sustained load power).
- Total closed-box Hamiltonian $H_{\text{tot}} = H_{\text{elec}} + H_{\text{mod}}$ decays strictly monotonically from `20.000 µJ` to `0.000763 µJ` (`ngspice-39`) / `0.000778 µJ` (`DOP853`), with $\max(\Delta H_{\text{tot}})/H_0 = 9.12\times 10^{-9}$ in `ngspice-39` and $1.69\times 10^{-16}$ (IEEE-754 machine epsilon) in `DOP853`.

## 4. Lean-to-SPICE Parity

| Lean 4 Theorem ([`FieldLean/Circuits/ChiralFluctuationAndParametric.lean`](../../../FieldLean/Circuits/ChiralFluctuationAndParametric.lean)) | SPICE / DOP853 Witness | Parity |
| :--- | :--- | :--- |
| `parPmp_parametric_self_start_threshold_iff` ($m > 2/Q$ iff self-start) | `B174_01` ($m=0.02$ decay), `B174_03` ($m=0.03$ vs $0.08$: $3.66\times 10^5\times$ jump) | Exact |
| Open-system mechanical-to-electrical power identity ($P_{\text{mech}} = \sum P_{\text{diss}}$) | `B174_02` ($4.1206\text{ mW}$ vs $4.1200\text{ mW}$, `0.015%` closure) | Exact |
| Closed-box Hamiltonian monotonicity ($\frac{d}{dt}(H_{\text{elec}} + H_{\text{mod}}) \le 0$) | `B174_04` (`99.996%` drained, $\max\Delta H/H_0 = 1.69\times 10^{-16}$ in `DOP853`) | Exact |

## 5. Reproducibility

Run the Pack 64 verification runner from the repository root via [`verification/spice/runners/verify_parametric_self_start_spice.py`](../runners/verify_parametric_self_start_spice.py) (reads `b174_01.cir`–`b174_04.cir` from `--workdir` and writes `parametric_self_start_spice_results.json`; the recorded ledger is checked in at [`verification/spice/runners/parametric_self_start_spice_results.json`](../runners/parametric_self_start_spice_results.json)):

```bash
# Default: runs in the script's own directory (verification/spice/runners/)
python3 verification/spice/runners/verify_parametric_self_start_spice.py

# Or target a dedicated working directory containing b174_01.cir..b174_04.cir:
python3 verification/spice/runners/verify_parametric_self_start_spice.py --workdir ./pack_64_m174_spice_suite
```

To run the full multi-pack SPICE harness across unpacked pack directories plus standalone packs:

```bash
python3 verification/spice/runners/run_all_spice_benchmarks_v176.py --root verification/spice/runners
```
