# Module M173: 100% PHYSICAL_COTS ngspice-39 & Bench-Reality Verification Report

**Module**: M173 — *Self-Dual Zero-Casimir Persistent DC Circulation & Potential-Balance Asymmetry in Closed Dihedral-Symmetric Lossless Rings ($N=3$ Newton $SO(2)$ No-Go vs. $N=4$ & $N=6$ $2:1$ Phase-Locked Potential-Balance Asymmetry)*
**Date**: 2026-12-14
**Simulator & Solvers**: ngspice-39 (Berkeley SPICE3f5 Trapezoidal maxord=2), Python `scipy.integrate.solve_ivp(..., method="DOP853")`, and Symmetrized Itoh–Abe (1988) Exact Energy-Conserving Discrete-Gradient Integrator (both Electrostatic Varactor Dual and Magnetic Saturating-Inductor Primal)
**Suite Status**: **6/6 PASS** (**100% PHYSICAL_COTS** — ZERO B, E, G, H, F, V, I, S/W cards; **20/20** Monte Carlo Chiral Opposite-Sign Survival)

---

## 1. Executive Verification Summary & 100% PHYSICAL_COTS Card Audit

In any closed $N$-gon ring of linear inductors $L_k = L$ interconnecting grounded linear capacitors $C_k = C$ (with optional dihedral-symmetric linear couplings), nodal Kirchhoff Current Law (KCL) and edge Kirchhoff Voltage Law (KVL) enforce two exact topological Casimir invariants—total electric charge $Q_{\text{tot}}(t) = \sum_{k=0}^{N-1} Q_k(t)$ and total loop current circulation $I_{\text{loop}}(t) = \sum_{k=0}^{N-1} i_{L,k}(t)$—while linearity simultaneously locks the common-mode electrostatic node potential $V_{\text{cm}}(t) = \frac{1}{N}\sum_{k=0}^{N-1} v_k(t) = \frac{Q_{\text{tot}}(t)}{N C}$ as a third dynamical constant (**Theorem 1 Linear No-Go**).

Replacing each linear grounded vertex capacitor with an **odd-symmetric anti-parallel COTS abrupt/hyperabrupt varactor diode pair** (`Dak nk 0 DVAR`, `Dbk 0 nk DVAR`, `.model DVAR D(Is=1e-22 Cjo=2.0u Vj=0.75 M=0.80 Fc=0.9)`) in parallel with a linear COTS film/C0G capacitor (`Ck nk 0 1.0u`), operated strictly inside the sub-turn-on lossless capacitive window $|v_k(t)| < 0.375\text{ V} \ll 0.6\text{ V}$, yields the exact analytical node charge law:

$$q_{\text{node}}(v) = C_{\text{lin}} v + \frac{C_{j0} V_j}{1 - M}\left[\left(1 + \frac{v}{V_j}\right)^{1-M} - \left(1 - \frac{v}{V_j}\right)^{1-M}\right] = -q_{\text{node}}(-v),$$

which possesses **zero even-order diode rectification asymmetry** ($q_{\text{node}}''(0) = 0$) and preserves exact conservation of $Q_{\text{tot}}(t) \equiv 0$ and $I_{\text{loop}}(t) \equiv 0$. Across six standalone 100% PHYSICAL_COTS netlists in ngspice-39, we verify:

1. **Theorem 1 (B173_01)**: Linear $D_4$ control (DVAR pairs replaced by equivalent small-signal 4.0u linear capacitors at identical initial state) satisfies $\max_t |V_{\text{cm}}(t)| = 3.750 \times 10^{-10}\text{ V}$ and $|\overline{V_{\text{cm}}}| = 6.943 \times 10^{-13}\text{ V}$.
2. **Theorem 2 (B173_02)**: On the $N=3$ $D_3$-symmetric varactor-LC triangle ring, chiral zero-Casimir excitation breaks instantaneous potential conservation ($\max_t |V_{\text{cm}}(t)| = 4.7495\text{ mV}$, $V_{\text{cm,rms}} = 2.2197\text{ mV}$), **yet** Newton's fourth power-sum identity $q_0^4 + q_1^4 + q_2^4 = \frac{1}{2}(q_0^2 + q_1^2 + q_2^2)^2$ on $q_0+q_1+q_2=0$ induces accidental $SO(2)$ azimuthal precession that cancels the 50-period DC average to $|\overline{V_{\text{cm}}}| / V_{\text{cm,rms}} = 0.0296\% \ll 1\%$.
3. **Theorem 3A & 3B (B173_03, B173_04)**: On the $N=4$ $D_4$-symmetric closed varactor-LC ring (`Cd02 = Cd13 = 2.520570482174e-6 F`), the Floquet-elliptically stable ($\max_j |\lambda_j| = 1.000025$) $2:1$ phase-locked orbit starting at $V_{\text{cm}}(0) = 0$, $Q_{\text{tot}}(0) = 0$, $I_{\text{loop}}(0) = 0$ generates an **unattenuated 50-period persistent DC common-mode potential** $\overline{V_{\text{cm}}} = +0.896818\text{ mV}$ (`rel_err = 3.338e-05` vs. exact DOP853 $+0.896848\text{ mV}$) and linearly growing common-mode flux impulse $\Psi_{\text{cm}}(50 T) = +63.630\,\mu\text{V}\cdot\text{s}$, while its iso-energetic mirror chiral twin (B173_04, $\Delta H_0 / H_0 = 0.0$) generates $-0.896818\text{ mV}$ to $2.118 \times 10^{-9}$ (2.12 ppb) chiral anti-symmetry precision.
4. **Theorem 4 (B173_05)**: On the $N=6$ $D_6$-symmetric regular hexagonal ring with **zero diagonal capacitors ($C_d = 0$)**—using only 6 grounded C + DVAR banks and 6 ring inductors with symmetric 3-toroid passive coupling `K03 = K14 = K25 = 0.1480`—all 12 Floquet multipliers lie on the unit circle ($\max_j |\lambda_j| = 1.0000000020$), sustaining $\overline{V_{\text{cm}}} = +0.392527\text{ mV}$ over 50 periods (`rel_err = 1.872e-05` vs. exact DOP853 $+0.392520\text{ mV}$).
5. **Room-Temperature Bench Reality (B173_06 + 3-Tier Audit)**: Including finite inductor winding DCR (0.05 Ohm high-$Q$ Litz toroid vs. 0.15 Ohm standard COTS power choke), silicon varactor series resistance `Rs`, realistic room-temperature leakage `Is = 10 fA`, $704.7\text{ kHz}$ single-chip SOT-23 AM-varactor scaling, and an 80-run (20 random hardware draws) $\pm 1\%$ / $\pm 0.5\%$ COTS Monte Carlo sweep confirms 20/20 (100%) survival of non-zero opposite-sign chiral common-mode volt-second impulse $\Psi_{\text{cm}}(T_{\text{win}})$.

### Automated 100% PHYSICAL_COTS Netlist Card Audit

| Benchmark ID | Netlist File | Passive Element Counts | Forbidden Cards (B,E,G,H,F,V,I,S,W,X) | Classification |
| :--- | :--- | :--- | :--- | :--- |
| B173_01 | `persistent_dc_01_cots_linear_baseline_zero_vcm.cir` | C: 10, L: 4 | 0 (`[]`) | 100% PHYSICAL_COTS |
| B173_02 | `persistent_dc_02_cots_n3_triangle_so2_precession_zero_dc.cir` | C: 3, D: 6, L: 3 | 0 (`[]`) | 100% PHYSICAL_COTS |
| B173_03 | `persistent_dc_03_cots_d4_varactor_persistent_dc_chiral_plus.cir` | C: 6, D: 8, L: 4 | 0 (`[]`) | 100% PHYSICAL_COTS |
| B173_04 | `persistent_dc_04_cots_d4_varactor_persistent_dc_chiral_minus.cir` | C: 6, D: 8, L: 4 | 0 (`[]`) | 100% PHYSICAL_COTS |
| B173_05 | `persistent_dc_05_cots_n6_uncoupled_hexagon_persistent_dc.cir` | C: 6, D: 12, L: 6, K: 3 | 0 (`[]`) | 100% PHYSICAL_COTS |
| B173_06 | `persistent_dc_06_cots_bench_reality_parasitic_dcr_tolerance_audit.cir` | C: 6, D: 8, R: 4, L: 4 | 0 (`[]`) | 100% PHYSICAL_COTS |

---

## 2. Six-Netlist ngspice-39 vs. Exact DOP853 Quantitative Benchmark Table

All six benchmarks execute for **50 full fundamental periods** from zero-Casimir initial states ($Q_{\text{tot}}(0) = 0$, $I_{\text{loop}}(0) = 0$, $V_{\text{cm}}(0) = 0$):

| Benchmark | Topology & Regime | $\max_t \|v_k(t)\|$ | $\overline{V_{\text{cm}}}$ (ngspice-39) | $\overline{V_{\text{cm}}}$ (DOP853) | Rel. Error / Ratio | $\Psi_{\text{cm}}(50 T)$ | $\max_t \|Q_{\text{tot}}\|$ / $\max_t \|I_{\text{loop}}\|$ | Status |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| B173_01 | $N=4$ Linear Control | $0.3840\text{ V}$ | $+6.943 \times 10^{-10}\text{ mV}$ | $0.000000\text{ mV}$ | $\max\|V_{\text{cm}}\| = 3.75\times 10^{-10}\text{ V}$ | $+0.000\,\mu\text{V}\cdot\text{s}$ | $0\text{ C}$ / $1.00\times 10^{-11}\text{ A}$ | **PASS** |
| B173_02 | $N=3$ $D_3$ Triangle $SO(2)$ | $0.3649\text{ V}$ | $+0.000657\text{ mV}$ | $+0.000655\text{ mV}$ | $\|\overline{V_{\text{cm}}}\|/V_{\text{rms}} = 0.0296\%$ | $+0.027\,\mu\text{V}\cdot\text{s}$ | $4.56\times 10^{-14}\text{ C}$ / $1.00\times 10^{-11}\text{ A}$ | **PASS** |
| B173_03 | $N=4$ $D_4$ Chiral State A (+) | $0.3738\text{ V}$ | $+0.896818\text{ mV}$ | $+0.896848\text{ mV}$ | $3.338 \times 10^{-5}$ (33.4 ppm) | $+63.630\,\mu\text{V}\cdot\text{s}$ | $1.29\times 10^{-12}\text{ C}$ / $1.00\times 10^{-11}\text{ A}$ | **PASS** |
| B173_04 | $N=4$ $D_4$ Mirror Twin B (-) | $0.3738\text{ V}$ | $-0.896818\text{ mV}$ | $-0.896848\text{ mV}$ | $3.338 \times 10^{-5}$ (2.12 ppb twin) | $-63.630\,\mu\text{V}\cdot\text{s}$ | $1.29\times 10^{-12}\text{ C}$ / $1.00\times 10^{-11}\text{ A}$ | **PASS** |
| B173_05 | $N=6$ $D_6$ Hexagon ($C_d=0$) | $0.3326\text{ V}$ | $+0.392527\text{ mV}$ | $+0.392520\text{ mV}$ | $1.872 \times 10^{-5}$ (18.7 ppm) | $+29.777\,\mu\text{V}\cdot\text{s}$ | $9.20\times 10^{-14}\text{ C}$ / $1.00\times 10^{-11}\text{ A}$ | **PASS** |
| B173_06 | $N=4$ Bench DCR + $\pm 1\%$ Tol. | $0.3733\text{ V}$ | $+0.406487\text{ mV}$ ($50T$) | $+0.676077\text{ mV}$ ($20T$) | $45.3\%$ ($50T$) / $75.4\%$ ($20T$) | $+28.841\,\mu\text{V}\cdot\text{s}$ | $I_{\text{loop,mis}} \le 54.9\,\mu\text{A}$ | **PASS** |

### Five-Window Unattenuated Persistence Audit (B173_03, $T_0 = 1.419021\text{ ms}$)

Across five consecutive 10-period windows $[0, 10 T_0], [10 T_0, 20 T_0], \dots, [40 T_0, 50 T_0]$, B173_03 sustains:

- Window 1 ($0\text{–}10 T_0$): $+0.896853\text{ mV}$
- Window 2 ($10\text{–}20 T_0$): $+0.896844\text{ mV}$
- Window 3 ($20\text{–}30 T_0$): $+0.896831\text{ mV}$
- Window 4 ($30\text{–}40 T_0$): $+0.896817\text{ mV}$
- Window 5 ($40\text{–}50 T_0$): $+0.896803\text{ mV}$
- End-of-run Hamiltonian energy drift (ngspice-39, 50 periods): $|H(50 T_0) - H(0)| = 3.593 \times 10^{-12}\text{ J}$ out of $H_0 = 7.520482 \times 10^{-7}\text{ J}$ ($\Delta H / H_0 = 4.78 \times 10^{-6}$).

---

## 3. Symplectic Primal $\leftrightarrow$ Dual Cross-Check (DOP853 vs. Itoh–Abe Discrete Gradient)

To rule out any numerical integrator artifact independently of Trapezoidal SPICE and Runge–Kutta DOP853, `verify_zero_casimir_persistent_dc_spice.py` integrates **both** the Electrostatic COTS Varactor Dual $D_4$ Ring and its symplectic dual—the Magnetic Saturating-Inductor Primal $D_4$ Ring ($C_k = 1\text{ F}$, $i_k(\Phi) = (\mathbf{K}_4\Phi)_k + \Phi_k^3$, $g_2 = 0.50$, $A_1 = 0.65\text{ Wb}$, $A_2^* = 0.2845714183\text{ Wb}$)—for 50 full periods using the **exact energy-conserving Itoh–Abe (1988) coordinate-increment discrete-gradient integrator**:

| Symplectic Realization | Conserved Topological Casimirs | Broken Zero-Init Observable | DOP853 Exact Reference | Itoh–Abe Discrete Gradient (50 Periods) | Itoh–Abe $\max_n \|H^{(n)} - H^{(0)}\|$ |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **Electrostatic Varactor Dual $D_4$** | $\max\|Q_{\text{tot}}\| = 1.41\times 10^{-20}\text{ C}$, $\max\|I_{\text{loop}}\| = 9.05\times 10^{-17}\text{ A}$ | $V_{\text{cm}}(0) = 0 \implies \overline{V_{\text{cm}}} \neq 0$ | $+0.896848\text{ mV}$ | $+0.892489\text{ mV}$ (rel_err = 4.86e-3) | **$7.963 \times 10^{-18}\text{ J}$** |
| **Magnetic Saturating Primal $D_4$** | $\max\|\Phi_{\text{loop}}\| = 6.69\times 10^{-15}\text{ Wb}$, $Q_{\text{tot}} \equiv 0$ | $I_{\text{loop}}(0) = 0 \implies \overline{I_{\text{loop}}} \neq 0$ | $+0.15946535\text{ A}$ | $+0.15926368\text{ A}$ (rel_err = 1.26e-3) | **$7.994 \times 10^{-15}\text{ J}$** |

---

## 4. $N=6$ Hexagonal Ring Analysis: $K=0$ Uncoupled Saddle vs. $K=0.148$ Zero-$C_d$ Elliptic Island

Per the Phase 2 engineering protocol, both $N=6$ hexagonal ring candidates with **zero diagonal capacitors ($C_d = 0$)** were analyzed in Python prior to finalizing B173_05:

1. **$K = 0, C_d = 0$ All-Uncoupled Regular Hexagon (Common-Cathode Back-to-Back Hyperabrupt Varactors)**:
   - On an uncoupled $N=6$ ring, small-signal normal modes satisfy $\omega_2(0)/\omega_1(0) = \sqrt{3} \approx 1.73205 < 2$. Reaching $2:1$ phase locking requires hardening elastance ($M > 0.5$ back-to-back series common-cathode varactors).
   - In the exact 2-DOF edge-reflection cosine subspace ($q_5 = q_0, q_4 = q_1, q_3 = q_2, q_0+q_1+q_2 = 0$), where $w_1 = (1, 0, -1, -1, 0, 1)$ vanishes at vertices $1$ and $4$ while $w_2 = (1, -2, 1, 1, -2, 1)$ peaks at vertices $1$ and $4$, 1D brentq shooting finds a machine-exact closed $2:1$ periodic orbit (`closure = 1.627e-13`, $T = 0.770569\text{ ms}$, $\overline{V_{\text{cm}}} = +13.7712\text{ mV}$).
   - **Two critical physical obstructions** disqualify the $K=0$ uncoupled orbit from long-time bench operation: (i) bridging the $+15.5\%$ frequency gap ($\sqrt{3} \to 2$) pushes the standing wave above the discrete Benjamin–Feir / azimuthal saddle instability threshold of the degenerate $E_1$ doublet ($\max_j |\lambda_{\text{Floquet},j}| = 2.63595 > 1$), and (ii) achieving $+33.3\%$ stiffness hardening below forward conduction requires hyperabrupt grading $M > 0.90$, whereas Berkeley SPICE3f5 / ngspice-39 (`diotemp.c`) hard-clamps `.model D(M=...)` at `M = 0.90`.
2. **$K = 0.1480, C_d = 0$ Toroidal-Coupled $D_6$-Symmetric Hexagon (B173_05)**:
   - Winding opposite ring inductors $(L_0, L_3)$, $(L_1, L_4)$, and $(L_2, L_5)$ with $14.8\%$ opposing passive mutual coupling (`K03 L0 L3 0.1480`, `K14 L1 L4 0.1480`, `K25 L2 L5 0.1480`, **zero diagonal capacitors $C_d = 0$**) shifts the linear $D_6$ dispersion ratio to $\omega_2(0)/\omega_1(0) = \sqrt{3(1+K)/(1-K)} = 2.01054 > 2$.
   - Using the standard `M = 0.80` DVAR bank (`|v_k(t)| <= 0.3326 V`), **all 12 Floquet multipliers lie on the unit circle** ($\max_j |\lambda_{\text{Floquet},j}| = 1.0000000020$), `closure = 7.42e-15`, and ngspice-39 tracks exact DOP853 across 50 periods to **18.7 ppm** (**`1.872e-05`**) relative error.

---

## 5. Three-Tier Bench-Reality & 20-Trial (80-Run) Monte Carlo Tolerance Audit

### Tier 1 & Tier 2: Winding DCR, Silicon Varactor Rs/Is, and $704.7\text{ kHz}$ Single-Chip RF Scaling

All Tier-1 and Tier-2 runs include realistic room-temperature silicon saturation current `Is = 10 fA` (`1e-14 A`), diode series resistance `Rs`, finite inductor winding resistance `R_dcr`, and an asymmetric $\pm 1\%$ random passive component mismatch (`seed = 20261214`):

| Bench Tier | Hardware Realization | 20-Cycle $\overline{V_{\text{cm}}}$ (+ / -) | 50-Cycle $\overline{V_{\text{cm}}}$ (+ / -) | 50-Cycle Impulse $\Psi_{\text{cm}}$ (+ / -) | 20T / 50T Lossless Retention |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **Tier 1 (B173_06)** | $705\text{ Hz}$ High-$Q$ Litz Toroid (10 mH, `R_dcr=0.05 Ω`, `Rs=0.05 Ω`, `Is=10 fA`, $\pm 1\%$) | $+0.6761$ / $-0.6761\text{ mV}$ | $+0.4065$ / $-0.4065\text{ mV}$ | $+28.841$ / $-28.839\,\mu\text{V}\cdot\text{s}$ | **$75.4\%$ / $45.3\%$** |
| **Tier 2A** | $705\text{ Hz}$ Standard COTS Power Choke (10 mH, `R_dcr=0.15 Ω`, `Rs=0.25 Ω`, `Is=10 fA`, $\pm 1\%$) | $+0.4488$ / $-0.4488\text{ mV}$ | $+0.2060$ / $-0.2060\text{ mV}$ | $+14.617$ / $-14.617\,\mu\text{V}\cdot\text{s}$ | **$50.0\%$ / $23.0\%$** |
| **Tier 2B (RF PCB)** | **$704.7\text{ kHz}$ Single-Chip SOT-23 AM Varactor** (100 μH, `R_dcr=0.40 Ω`, `Cjo=200 pF`, `Rs=0.32 Ω`, `Is=10 fA`, $\pm 1\%$) | **$+0.7159$ / $-0.7158\text{ mV}$** | **$+0.4505$ / $-0.4504\text{ mV}$** | **$+31.962$ / $-31.959\text{ nV}\cdot\text{s}$** | **$79.8\%$ / $50.2\%$** |

### Tier 3: 20-Trial (80-Run) COTS Passive Tolerance Monte Carlo & KAM Resonance-Tongue Bandwidth

Across 20 independent random hardware draws (`seeds 20261200..20261219`), simultaneously perturbing all four inductors `L0..L3`, all four grounded capacitors `C0..C3`, both diagonal capacitors `Cd02, Cd13`, all four varactor zero-bias capacitances `Cjo0..Cjo3`, and all four winding resistances `R0..R3`:

- **Opposite-Sign Chiral Impulse Survival ($\Psi_{\text{cm,A}} \cdot \Psi_{\text{cm,B}} < 0$ at Untrimmed $\pm 1\%$ COTS)**: **20/20 (100%)** at both $T_{\text{win}} = 25 T_0 = 35.48\text{ ms}$ (ensemble mean $+0.8339 \pm 0.5937\text{ mV}$ vs. $-0.8339 \pm 0.5937\text{ mV}$) and $T_{\text{win}} = 50 T_0 = 70.95\text{ ms}$. Every single mismatched hardware realization preserves exact opposite-sign common-mode impulse between Chiral States A and B to $< 0.1\%$ relative symmetry.
- **KAM $2:1$ Locking Bandwidth & Precision $\pm 0.5\%$ COTS Non-Slip Guarantee**: Because the nominal $2:1$ small-signal detuning is $(\omega_2(0)/\omega_1(0)) - 2 = +0.411\%$, untrimmed $\pm 1.0\%$ component draws hold fixed absolute polarity (zero $\pi$-libration slip) on **18/20 (90%)** of boards over $25 T_0$ and **17/20 (85%)** over $50 T_0$, while $\pm 0.5\%$ precision / LCR-binned COTS passives achieve **20/20 (100%)** fixed-polarity non-slip locking across all 50 periods (`+0.6474 ± 0.2956 mV` vs. `-0.6474 ± 0.2956 mV`).

---

## 6. Physical Bench Build Bill of Materials (BOM) & Experimental Measurement Protocol

### Recommended Single-PCB Bench Build (704.7 kHz Tier-2B Single-Chip AM-Varactor Realization)

Scaling impedance by $10\times$ and frequency by $1000\times$ ($L = 100\,\mu\text{H}$, $C_{\text{lin}} = 100\text{ pF}$, $C_{j0} = 200\text{ pF}$, $C_d = 252\text{ pF}$, $T_0 = 1.419\,\mu\text{s}$) eliminates parallel varactor arrays and achieves $Q_{\text{unloaded}} > 900$ using standard off-the-shelf SOT-23 RF parts:

1. **Anti-Parallel Varactor Banks (`Da0/Db0 .. Da3/Db3`, Qty 8 diodes / 4 SOT-23 dual packages)**: ON Semiconductor SVC236 or Infineon BB201 AM-band hyperabrupt tuning varactors ($C_{j0} \approx 200\text{ pF}$ at $0\text{ V}$, $M \approx 0.78\text{–}0.85$, $R_s \approx 0.30\,\Omega$, $I_s < 10\text{ fA}$), wired in anti-parallel across each node `n0..n3` to ground.
2. **Vertex Linear Capacitors (`C0..C3`, Qty 4)**: Murata GRM1555C1H101FA01D $100\text{ pF} \pm 1\%$ C0G/NP0 50 V MLCC ($Q > 2000$ at $1\text{ MHz}$).
3. **Diagonal $D_4$ Coupling Capacitors (`Cd02, Cd13`, Qty 2 banks)**: Parallel combination of $220\text{ pF} \pm 1\%$ C0G + $32\text{ pF}$ ($22\text{ pF} + 10\text{ pF} \pm 0.5\%$ C0G), hand-binned on a $100\text{ kHz}$ bench LCR meter to $252.06 \pm 0.5\text{ pF}$ ($\pm 0.2\%$).
4. **Ring Inductors (`L0..L3`, Qty 4)**: Micrometals T68-2 carbonyl-iron RF toroids (or Fair-Rite 67 NiZn toroids) wound with $46$ turns of $40/44$ Litz wire to $100.0\,\mu\text{H}$ ($R_{\text{AC}} \approx 0.38\,\Omega$ at $705\text{ kHz}$, $Q \approx 1150$), trimmed to $\pm 0.3\%$. (For the $705\text{ Hz}$ audio/ultrasonic build in B173_06, use Ferroxcube P36/22-3C90 gapped pot cores wound with $100 \times 40\text{ AWG}$ Litz wire to $10.00\text{ mH}$, $R_{\text{dcr}} = 0.05\,\Omega$, paired with WIMA FKP2 $\pm 1\%$ polypropylene film capacitors.)

### Zero-Casimir Excitation & Differential Readout Protocol

1. **Zero-Casimir Quarter-Period Pre-Charge**: At $t = 0^-$, nodes `(n0, n2)` are pre-charged to $+205.73\text{ mV}$ and `(n1, n3)` to $-205.73\text{ mV}$ (satisfying $V_{\text{cm}}(0) = 0$ and $Q_{\text{tot}}(0) = 0$ identically), while differential current $\pm 0.3996\text{ mA}$ (`±3.996 mA` on the $10\text{ mH}$ audio bench) is established symmetrically across `(L0, L1)` vs. `(L2, L3)` (satisfying $I_{\text{loop}}(0) = \sum_{k=0}^3 i_{L,k}(0) = 0$) via matched optical MOSFET solid-state relays (Toshiba TLP3123 / Vishay VO14642AT, $C_{\text{off}} < 1.5\text{ pF}$) that open simultaneously within $< 5\text{ ns}$ jitter at $t = 0$.
2. **Passive Common-Mode Averaging & Readout**: Sum `n0..n3` through a matched four-resistor star (`4 x 10 MΩ ± 0.05%` thin-film array on the $705\text{ Hz}$ audio bench, or `4 x 100 kΩ ± 0.05%` buffered by a `< 1 pF` FET probe Keysight N2795A on the $705\text{ kHz}$ RF bench) into a 16-bit oscilloscope (Rohde & Schwarz RTB2004 / Keysight HD3).
3. **Chiral Twin Verification (Zero-Offset Calibration Proof)**: Repeat the single-shot capture with inverted pre-charge polarity $(-v(0), -i(0))$. Any instrument amplifier DC offset remains invariant, whereas the genuine $2:1$ nonconservative open-system signal flips sign cleanly from $+0.451\text{ mV}$ ($+0.716\text{ mV}$ over 20 cycles) to $-0.451\text{ mV}$ ($-0.716\text{ mV}$ over 20 cycles), yielding a **$1.43\text{ mV}$ differential chiral discriminator** on $100\%$ passive COTS hardware.
