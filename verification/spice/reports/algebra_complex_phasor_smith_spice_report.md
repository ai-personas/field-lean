# Pack 65 ([`FieldLean/Algebra/OrderedAndFiniteFields.lean`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean)) SPICE & Bench Verification Report

**Module:** [`FieldLean/Algebra/OrderedAndFiniteFields.lean`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean) — Constructive Non-Ordered Field Foundation (`NonOrderedField K`), Complex Quadratic Extension (`ComplexExt F`) with Total Multiplicative Inverse, Sesquilinear Hermitian Tellegen–Poynting Cohomology, Zobel/Boucherot Immittance & 50-Ω Cayley Smith-Chart Unitarity  
**Pack:** `pack_65_m175_complex_field_phasor_smith_poynting`  
**Simulators:** `ngspice-39` (`.ac` small-signal complex phasor + `.tran` trapezoidal time-domain waveforms) + `scipy.linalg.solve` (`numpy.complex128` exact Modified Nodal Analysis cross-verification)  
**Scrutiny Tier:** **4/4 (100.0%) `PHYSICAL_COTS`** (`0` `B`-sources, `0` `E/G/H/F` controlled sources; only physical `V`, `R`, `L`, `C`, and Gummel-Poon `2N3904`/`2N3906` `Q` devices)  
**Result:** **4/4 PASS** (wall time: `0.164 s`, zero errors/warnings)

## 1. Circuit Architecture & COTS Component Realization

Pack 65 validates every algebraic and cohomological layer of [`FieldLean/Algebra/OrderedAndFiniteFields.lean`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean) (`m175_*`) in physical circuit hardware:

| Benchmark | Topology & Frequency | COTS Bill of Materials (`100% PHYSICAL_COTS`) | Lean 4 Theorems Verified |
| :--- | :--- | :--- | :--- |
| **B175_01** | `50 Ω` RF Wheatstone Directional Reflection Bridge (`f_0 = 159.155 kHz`, `ω_0 = 10^6 rad/s`) | `50 Ω` reference bridge (`Rref1`, `Rref2`, `Rs1–Rs5`), `50 Ω` match, `50 µH` inductor (`+j50 Ω`), `150 Ω` (`3:1` VSWR), `50 Ω + 100 µH` (`50 + j100 Ω`), and `2N3906` PNP + `2N3904` NPN Current-Inversion INIC (`±15 V` rails, `Re2 = 1035.4028 Ω` trimpot, `6.5340 pF` NP0 emitter peaking cap $\to Z_{\text{in}} = -25.0000\text{ Ω}$) | `nofFld_smith_one_sub_normSq_gamma_master_identity`, `nofFld_smith_passivity_unitarity_amplification_trichotomy_iff`, `nofFld_smith_inverse_cayley_reconstruction`, `nofFld_bench_50ohm_rf_smith_chart_five_regimes` |
| **B175_02** | All-Frequency Zobel `RL ‖ RC` Constant-Resistance Twin (`100 Hz – 100 MHz` + `50 V` `1 ns` step) | Branch 1: `R_1 = 50 Ω` + `L = 25 µH`; Branch 2: `R_2 = 50 Ω` + `C = 10 nF` C0G/NP0 ($L/C = 2500 = R^2$), plus `50 Ω` return-loss bridge | `nofFld_imm_rl_rc_constant_resistance_zobel_twin`, `nofFld_imm_zobel_rl_rc_matched_all_frequency_network`, `nofFld_bench_zobel_and_boucherot_ac_witness` |
| **B175_03** | Resonant Boucherot `LCL` Constant-Current Immittance Gyrator (`f_0 = 159.155 kHz`, $X = 50\text{ Ω}$, $V_{\text{in}} = 10\text{ V}$) | T-network `L_1 = 50 µH`, `C_p = 20 nF` C0G, `L_2 = 50 µH` tested across dead-short (`1 mΩ`), matched (`50 Ω`), and inductive (`50 Ω + 100 µH` $= 50 + j100\text{ Ω}$) loads | `nofFld_imm_boucherot_lcl_complex_gyrator`, `nofFld_imm_boucherot_lcl_witness_and_passivity`, `nofFld_imm_reactance_susceptance_opposite_sign_iff` |
| **B175_04** | 3-Node, 4-Branch AC Phasor Network (`f_0 = 1591.55 Hz`, `ω_0 = 10^4 rad/s`, $V_{\text{src}} = 10\text{ V}_{\text{rms}}$) | $e_{12}$ (`1→2`): `2.0 Ω + 200 µH` ($2+j2\text{ Ω}$); $e_A$ (`2→0`): `1.0 Ω + 33.3333 µF` ($1-j3\text{ Ω}$); $e_B$ (`2→0`): `1.6 Ω + 120 µH` ($1.6+j1.2\text{ Ω}$) | `nofFld_phasor_conj_commutes_with_divergenceC`, `nofFld_phasor_kcl_conj_invariance`, `nofFld_phasor_hermitian_green_gauss`, `nofFld_phasor_sesquilinear_tellegen_orthogonality`, `nofFld_phasor_complex_poynting_network_balance`, `nofFld_bench_three_branch_complex_phasor_tellegen_poynting_master_witness` |

## 2. Benchmark Summary Table (`ngspice-39` + `scipy.linalg.solve` Complex MNA)

| ID | Scrutiny | Benchmark | Key `ngspice-39` Measured Outputs | SPICE vs. MNA / Theory Parity | Status |
| :--- | :---: | :--- | :--- | :--- | :---: |
| **B175_01** | `PHYSICAL_COTS` | `50 Ω` RF Smith-Chart Reflection Bridge (5 Regimes) | $\lvert\Gamma\rvert^2_{\text{AC}} = [0.0000, 1.0000, 0.2500, 0.5000, 9.0000]$; $\Gamma_4 = 0.5000 + j0.5000$ ($Z_{\text{Cayley}} = 50.000 + j100.000\text{ Ω}$); `2N3906+2N3904` INIC $Z_{\text{in}} = -25.0000\text{ Ω}$, $\lvert\Gamma_5\rvert^2_{\text{tran}} = 8.9987$ | `4.406e-12` (AC vs. MNA) / `0.014%` (nonlinear `.tran`) | **PASS** |
| **B175_02** | `PHYSICAL_COTS` | All-Frequency Zobel `RL ‖ RC` Twin (`100 Hz – 100 MHz`) | `301` log points: $\lvert Z_{\text{in}}\rvert = 50.000000 \pm 8.33\times 10^{-15}\text{ Ω}$, $\max\lvert\angle Z_{\text{in}}\rvert = 9.54\times 10^{-15\,\circ}$, $\max\lvert S_{11}\rvert = 1.39\times 10^{-16}$; step $R_{\text{in}}(t) = 50.000000\text{ Ω}$ | `1.665e-16` (IEEE-754 $\epsilon$) | **PASS** |
| **B175_03** | `PHYSICAL_COTS` | Boucherot `LCL` Constant-Current Gyrator ($X = 50\text{ Ω}$) | $\lvert I_{\text{load}}\rvert_{\text{AC}} = [0.200000, 0.200000, 0.200000]\text{ A}$ ($\angle -90.000^\circ$), `.tran` pk $[0.20002, 0.20012]\text{ A}$; $Z_{\text{in}} = [2.5000\text{ MΩ}, 50.0000\text{ Ω}, 10.0000 - j20.0000\text{ Ω}]$ | `1.776e-16` ($\lvert I_{\text{load}}\rvert$ spread across `1.12e5:1` load range) | **PASS** |
| **B175_04** | `PHYSICAL_COTS` | 3-Node, 4-Branch AC Phasor Tellegen–Poynting Network | $\Phi_2 = 4.0000 - j2.0000\text{ V}$, $I_{12} = 2 - j1\text{ A}$, $I_A = 1 + j1\text{ A}$, $I_B = 1 - j2\text{ A}$; $\lvert\sum V_e I_e^*\rvert = 0.00\text{ VA}$; $S_{\text{in}} = 20.0000\text{ W} + j10.0000\text{ VAR}$ (`.tran` $\langle P_{\text{in}}\rangle = 20.0004\text{ W}$, $\langle P_{\text{Joule}}\rangle = 19.9999\text{ W}$) | `0.000e+00` (`4.44e-16` vs. `scipy` MNA) | **PASS** |

## 3. Detailed Physics, Complex Cohomology & Bench Verification

### `B175_01` — `50 Ω` RF Smith-Chart Directional Bridge & COTS 2-BJT Linvill/Larky INIC
In a balanced `50 Ω` Wheatstone reflection bridge driven by $V_{\text{src}} = 2.0\text{ V}\angle 0^\circ$, the reference node provides the unit incident wave $a = V(n_{\text{ref}}) = 1.000000\text{ V}\angle 0^\circ$ while the differential bridge voltage directly yields the complex Cayley reflection coefficient $b/a = (V(n_{\text{port}}) - V(n_{\text{ref}}))/V(n_{\text{ref}}) = (Z_L - 50)/(Z_L + 50) = \Gamma(Z_L)$:

| Termination Regime | Load $Z_L$ | Measured $\Gamma$ (`ngspice-39` `.ac`) | $\lvert\Gamma\rvert^2$ (`.ac`) | $\lvert\Gamma\rvert^2$ (`.tran`) | $1 - \lvert\Gamma\rvert^2$ Trichotomy |
| :--- | :--- | :---: | :---: | :---: | :--- |
| 1. Matched | `50 Ω` | `0.000000 + j0.000000` | `0.000000` | `0.000000` | `+1.0000 > 0` (100% absorbed) |
| 2. Lossless Inductive | `+j50 Ω` (`50 µH`) | `0.000000 + j1.000000` | `1.000000` | `0.999394` | `0.0000 = 0` (unitary boundary) |
| 3. Lossy Resistive (`3:1` VSWR) | `150 Ω` | `0.500000 + j0.000000` | `0.250000` | `0.250000` | `+0.7500 > 0` (strictly passive) |
| 4. Complex Reactive Mismatch | `50 + j100 Ω` | `0.500000 + j0.500000` | `0.500000` | `0.499863` | `+0.5000 > 0` (`3.01 dB` return loss) |
| 5. Active Negative-R INIC | `-25.0000 Ω` (`2N3906+2N3904`) | `-3.000000 + j0.000000` | `9.000000` | `8.998724` | `-8.0000 < 0` (`9×` reflected power gain) |

Applying the inverse Cayley map $Z_0 (1 + \Gamma)/(1 - \Gamma)$ (`nofFld_smith_inverse_cayley_reconstruction`) to Regime 4 recovers $50.000000 + j100.000000\text{ Ω}$ to `5.55e-17`, and to Regime 5 recovers $-25.000000 + j0.000000\text{ Ω}$ to `4.41e-12`. Because the `2N3906 + 2N3904` circuit is an open-circuit-stable current-inversion INIC, driving it from the `50 Ω` bridge source produces a positive net loop resistance $R_s + R_{\text{INIC}} = +25\text{ Ω} > 0$, ensuring unconditional time-domain stability ($\lvert\Gamma\rvert^2_{\text{tran}} = 8.998724$ under `4 mV` peak sinusoidal excitation).

### `B175_02` — COTS All-Frequency Zobel `RL ‖ RC` Constant-Resistance Twin (`100 Hz – 100 MHz`)
With $R = 50\text{ Ω}$, $L = 25\,\mu\text{H}$, and $C = 10\text{ nF}$ satisfying $L/C = 2500 = R^2$:
- Across all `301` log-spaced `.ac` points from `100 Hz` to `100 MHz` (6 decades), `ngspice-39` measures $|Z_{\text{in}}(f) - 50.0| \le 8.33\times 10^{-15}\text{ Ω}$, $|\angle Z_{\text{in}}(f)| \le 9.54\times 10^{-15\,\circ}$, and bridge $|S_{11}(f)| \le 1.39\times 10^{-16}$.
- At the exact witness angular frequency $\omega_w = 4\times 10^6\text{ rad/s}$ ($f_w = 636.619772\text{ kHz}$, where $Z_{RL} = 50 + j100\text{ Ω}$ and $Z_{RC} = 50 - j25\text{ Ω}$) under $V_{\text{src}} = 50\text{ V}$ drive (`nofFld_bench_zobel_and_boucherot_ac_witness`), `ngspice-39` measures $S_{RL} = 10.000000\text{ W} + j20.000000\text{ VAR}$, $S_{RC} = 40.000000\text{ W} - j20.000000\text{ VAR}$, and $S_{\text{tot}} = 50.000000\text{ W} + j0.000000\text{ VAR}$.
- Under a `0 → 50 V` `1 ns` pulse step in `.tran`, the capacitor branch initially draws `0.9990 A` and hands off exponentially ($\tau = L/R = RC = 500\text{ ns}$) to the inductor branch (`0.9973 A` at `3 µs`), while their sum maintains $V(t)/I_{\text{in}}(t) = 50.000000\text{ Ω}$ identically (`0.00e+00` relative drift).

### `B175_03` — Resonant Boucherot `LCL` Constant-Current Immittance Gyrator ($X = 50\text{ Ω}$)
At $f_0 = 159.154943\text{ kHz}$ ($\omega_0 = 10^6\text{ rad/s}$), $X_L = \omega_0 L_1 = \omega_0 L_2 = 1/(\omega_0 C_p) = 50.000000\text{ Ω}$. Driven by $V_{\text{in}} = 10.0\text{ V}\angle 0^\circ$:
- **Dead-short (`1 mΩ`)**: $I_{\text{load}} = 0.000000 - j0.200000\text{ A}$, $Z_{\text{in}} = X^2 / Z_{\text{load}} = 2.500000\text{ MΩ}$ (source current drops to `4.000 µA`, providing intrinsic short-circuit immunity).
- **Matched (`50 Ω`)**: $I_{\text{load}} = 0.000000 - j0.200000\text{ A}$ (`.tran` steady-state peak `0.200019 A`), $Z_{\text{in}} = 50.000000 + j0.000000\text{ Ω}$.
- **Complex reactive (`50 + j100 Ω`)**: $I_{\text{load}} = 0.000000 - j0.200000\text{ A}$ (`.tran` steady-state peak `0.200121 A`), $Z_{\text{in}} = 2500/(50 + j100) = 10.000000 - j20.000000\text{ Ω}$ (gyrating the inductive load into a capacitive input reactance).

### `B175_04` — 3-Node, 4-Branch AC Phasor Cohomology, Sesquilinear Tellegen & Complex Poynting Balance
At $f_0 = 1591.549431\text{ Hz}$ ($\omega_0 = 10^4\text{ rad/s}$) with $V_{\text{src}} = 10\text{ V}_{\text{rms}}\angle 0^\circ$ ($\sqrt{2}\times 10 = 14.142136\text{ V}_{\text{pk}}$ in `.tran`), `ngspice-39` and `scipy.linalg.solve` complex MNA agree to `4.44e-16`:
- **Node Potentials & Branch Currents**: $\Phi_1 = 10 + j0\text{ V}$, $\Phi_2 = 4.000000 - j2.000000\text{ V}$, $I_{01} = I_{12} = 2.000000 - j1.000000\text{ A}$, $I_A = 1.000000 + j1.000000\text{ A}$, $I_B = 1.000000 - j2.000000\text{ A}$.
- **Complex & Conjugate-Current KCL (`nofFld_phasor_kcl_conj_invariance`)**: $\max_v |\partial_1 I(v)| = 0.00\text{ A}$ and $\max_v |\partial_1 \overline{I}(v)| = 0.00\text{ A}$.
- **Sesquilinear Hermitian Tellegen (`nofFld_phasor_sesquilinear_tellegen_orthogonality`)**:
  $$V_{01}\overline{I_{01}} + V_{12}\overline{I_{12}} + V_{20}\overline{I_A} + V_{20}\overline{I_B} = (-20 - j10) + (10 + j10) + (2 - j6) + (8 + j6) = 0.000000 + j0.000000\text{ VA}$$
  with numerical residual `0.00e+00 VA` ($< 10^{-13}\text{ VA}$).
- **Complex Poynting Active/Reactive Decomposition (`nofFld_phasor_complex_poynting_network_balance`)**: Delivered port complex power $S_{\text{in}} = \Phi_1 \overline{I_{01}} = 20.000000\text{ W} + j10.000000\text{ VAR}$, with parallel branches $e_A$ (`-6.000 VAR` capacitive) and $e_B$ (`+6.000 VAR` inductive) achieving local AC reactive resonance while active Joule dissipation sums to $10.000 + 2.000 + 8.000 = 20.000\text{ W}$ (confirmed in `.tran` over 10 steady-state cycles: $\langle v_{\text{src}}(t) i_{01}(t)\rangle = 20.0004\text{ W}$ vs. $\langle \sum R_e i_e(t)^2\rangle = 19.9999\text{ W}$).

## 4. Lean-to-SPICE Parity Ledger

| Lean 4 Theorem ([`FieldLean/Algebra/OrderedAndFiniteFields.lean`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean)) | Hardware SPICE + Complex MNA Witness | Parity |
| :--- | :--- | :---: |
| `nofFld_smith_one_sub_normSq_gamma_master_identity` & `nofFld_smith_passivity_unitarity_amplification_trichotomy_iff` | `B175_01` ($\lvert\Gamma\rvert^2 = 0, 1, 0.25, 0.5, 9.0$ across passive, lossless, and `2N3906+2N3904` active INIC loads) | Exact (`4.41e-12`) |
| `nofFld_smith_inverse_cayley_reconstruction` | `B175_01` ($50(1+\Gamma)/(1-\Gamma) = 50+j100\text{ Ω}$ and $-25+j0\text{ Ω}$) | Exact (`5.55e-17`) |
| `nofFld_imm_rl_rc_constant_resistance_zobel_twin` & `nofFld_bench_zobel_and_boucherot_ac_witness` | `B175_02` ($Z_{\text{in}} = 50.000\text{ Ω}\angle 0^\circ$ across `100 Hz – 100 MHz`; $S_{RL}+S_{RC} = 50+j0\text{ W}$) | Exact (`1.67e-16`) |
| `nofFld_imm_boucherot_lcl_complex_gyrator` | `B175_03` ($\lvert I_{\text{load}}\rvert = 0.200000\text{ A}$ invariant across `1 mΩ`, `50 Ω`, `50+j100 Ω`; $Z_{\text{in}} = 2500/Z_L$) | Exact (`1.78e-16`) |
| `nofFld_phasor_sesquilinear_tellegen_orthogonality` & `nofFld_phasor_complex_poynting_network_balance` | `B175_04` ($\lvert\sum V_e I_e^*\rvert = 0.00\text{ VA}$, $S_{\text{in}} = 20.000\text{ W} + j10.000\text{ VAR}$, `.tran` $20.000\text{ W}$) | Exact (`0.00e+00`) |

## 5. Reproducibility

Run the standalone Pack 65 ([`FieldLean/Algebra/OrderedAndFiniteFields.lean`](../../../FieldLean/Algebra/OrderedAndFiniteFields.lean)) verification suite directly via [`verification/spice/runners/verify_complex_phasor_smith_spice.py`](../runners/verify_complex_phasor_smith_spice.py) (auto-generates and audits all four `100% PHYSICAL_COTS` `.cir` netlists in an isolated scratch directory and writes `complex_phasor_smith_spice_results.json`):

```bash
# Default: writes complex_phasor_smith_spice_results.json in the script's directory (verification/spice/runners/)
python3 verification/spice/runners/verify_complex_phasor_smith_spice.py

# Or target a dedicated working directory and also export standalone b175_01.cir..b175_04.cir files:
python3 verification/spice/runners/verify_complex_phasor_smith_spice.py \
  --workdir ./pack_65_m175_spice_suite \
  --emit-cir-dir ./pack_65_m175_spice_suite

# Run the companion ngspice-coupled pytest oracle:
pytest -v verification/simulator/checks/check_complex_field_smith_phasor.py
```
