# Synchronized Session 1 Multiphysics Simulator Track (Modules S27–S33 + Shared Spine M1–M26, 531 / 531 Verified Theorems)

![17-Domain Multiphysics Simulator Track Hero](../../graphics/fig_12_omniphysical_16_domain_synthesis.jpg)

- **Source File**: `axiomatic_circuits_multiphysics_simulator_track.lean` (`/working_dir/c_e983cdd63f046434/artifacts/file_generation/ttl=63d/output/axiomatic_circuits.lean`, `22,910` lines)
- **Companion Executables**: `axiomatic_circuit_simulator.py` (`36` automated multiphysics benchmarks + exact secant Jacobian audits) & `axiomatic_circuit_lab.html` (`32` interactive real-time Canvas MNA presets)
- **Kernel Dependencies**: Stock Lean `4.15.0` `Init` core only (`OrderedField F`, zero `Mathlib`, zero `Classical.choice`, zero `sorry`, zero custom `axiom`)
- **Total Verified Theorems**: **`531` machine-checked theorems** (`320` shared core theorems in Modules 1–26 + **`211` simulator-aligned multiphysics theorems** in Modules S27–S33 — **100.0% documented below**)

## 1. Architecture of the Dual-Track Formal & Interactive Multiphysics Suite

The Axiomatic Circuit Theory repository maintains two synchronized, 100% machine-verified Lean `4.15.0` tracks built atop the exact same `11,772`-line, `26`-module foundation (`320` theorems):

1. **The 60-Module Synthesis & Hardware Invention Track** (`axiomatic_circuits.lean`, `56,016` lines, `1,501` theorems, documented in `Module_01.md` through `Module_60.md`), culminating in 3D Maxwell Yee cohomology, Foster/Brune synthesis, Johnson–Nyquist fluctuation-dissipation, London–Meissner superconductivity, and Wave 3 Practical Hardware Inventions (Modules 49–60).
2. **The 33-Module Interactive Multiphysics Simulator Track** (`axiomatic_circuits_multiphysics_simulator_track.lean`, `22,910` lines, `531` theorems, documented in full here), whose Modules **S27 through S33** (`211` unique theorems + `174` structures and definitions, Lines `11773–22555`) prove the exact discrete-gradient secant stamps, modal equivalences, constructive rational activation laws, and global 14-domain / 17-domain First- and Second-Law conservation theorems implemented line-for-line in the Python 3 reference solver (`Tests 28–36`) and the JavaScript/Canvas MNA laboratory (`Presets 25–32`).

![Session 1 Multiphysics Simulator Track Visual Proof & Synchronization Storyboard](../../graphics/proof_series_multiphysics_simulator_track.png)

## 2. Lean 4 ↔ Python 3 Benchmark ↔ Interactive Web Lab Synchronization Matrix

| Simulator Track Module | Lean 4 Lines | Unique Theorems | Non-Thm Decls | Synchronized Python 3 Benchmarks (`axiomatic_circuit_simulator.py`) | Synchronized Web MNA Presets (`axiomatic_circuit_lab.html`) |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **Shared Core M1–M26** | `159–11772` | `320` (shared) | `124` | `Tests 1–27` + Turn 5–7 Jacobian Audits | `Presets 1–24` (RLC, Shockley, Barkhausen, Yee 2D, SQUID, MEMS) |
| **Module S27**: Piezoelectric BVD & Electrostrictive BAW | `11773–12730` | `14` | `12` | `Test 28` (Quartz BVD & Electrostrictive BAW), `Test 29` (Ultrasonic Piezo Harvester) | `Presets 25 & 26` |
| **Module S28**: Faraday–Nernst–Butler–Volmer & Helmholtz EDLC | `12731–13397` | `26` | `6` | `Test 30` (Nernst-BV Charge-Relax-Discharge), `Test 31` (Hybrid Battery + EDLC) | `Presets 27 & 28` |
| **Module S29**: Grand 14-Domain Network Synthesis | `13398–15338` | `32` | `46` | Turn-8 Coupled 14-Domain First/Second-Law & Jacobian Audit | Coupled Multi-Domain MNA Engine |
| **Module S30**: Optoelectronic PV, Würfel LED & Optocouplers | `15339–16710` | `33` | `14` | `Test 32` (Solar Shockley-Queisser MPPT & Isolated Optocoupler) | `Preset 29` |
| **Module S31**: Lorentz–Hall Gyrators & 3-Port Chiral Circulators | `16711–17764` | `38` | `11` | `Test 33` (Coil-less Hall LC & Onsager-Casimir), `Test 34` (3-Port Circulator) | `Presets 30 & 31` |
| **Module S32**: Seebeck–Peltier–Thomson, Ioffe & Carnot TEG | `17765–19287` | `33` | `19` | `Test 35` (Sub-Ambient Peltier-Thomson Cooler), `Test 36` (Seebeck TEG Carnot) | `Preset 32` |
| **Module S33**: Universal 17-Domain Network Synthesis | `19288–22555` | `35` | `66` | Turn-9 Full 17-Domain Conservation & Clausius Entropy Audit | Universal 17-Domain Live Telemetry |

## 3. Complete Theorem-by-Theorem Documentation: Simulator-Aligned Modules S27–S33 (`211 / 211` Unique Theorems — 100% Coverage)

### Module S27: Piezoelectric & Electrostrictive Continuum Acoustic Resonators & Emergent BVD Modal Laws (Zero Lagrangian Postulates) (Lines `11773–12730`)

![MEMS, Voice-Coil & Piezoelectric Resonator Cutaway](../../graphics/fig_05_mems_voicecoil_piezo_cutaway.jpg)

- **Scope**: `14` machine-verified theorems and `12` structures/definitions.
- **Physical & Mathematical Synthesis**: Module S27 derives continuum piezoelectric and centrosymmetric electrostrictive bulk-acoustic-wave (BAW) resonator dynamics without assuming Hamilton's principle, Lagrangians, or equivalent-circuit postulates. From direct Curie–Gauss charge continuity `(C0 * (v1 - v0)) + (Kp * (x1 - x0)) = dt * i_bar` and converse Lippmann–Newton mechanics `m_ac * (u1 - u0) = dt * (Kp * v_bar - k_m * x_bar - b_ac * u_bar + F_ext)`, it proves exact discrete First-Law conservation, open-circuit depolarizing stiffening `k_eff = k_m + Kp^2 / C0`, and an **exact dynamical isomorphism** onto the Butterworth–Van Dyke (`BVD`) motional branch `(L_m = m_ac / Kp^2, C_m = Kp^2 / k_m, R_m = b_ac / Kp^2)` with `omega_s^2 < omega_p^2` and `(omega_p^2 - omega_s^2) / omega_p^2 = C_m / (C_0 + C_m) = k_eff^2`. It then establishes 2D `(q, x)` and `(v, x)` bilinear discrete gradients for quadratic electrostriction (`U_es = ((1 + beta_es * x) * q^2) / (2 * C0)`), proving polarity invariance `q -> -q` and **DC-bias symmetry breaking** (`q = Q_DC + dq`), whereby a centrosymmetric electrostrictive film acquires a tunable linear piezoelectric transducer constant `-(beta_es * Q_DC) / C0` (verified numerically in Python `Tests 28–29` and Web `Presets 25–26`).

#### Structures & Constitutive Definitions in Module S27 (`12` Declarations)

| Line | Kind | Identifier | Role / Mathematical Definition |
| :--- | :--- | :--- | :--- |
| `L11784` | `def` | `piezoStoredEnergy` | Total stored electro-acoustic energy of a continuum piezoelectric modal resonator: clamped-strain dielectric energy `(C₀ v²)/2` + acoustic modal kinetic energy `(m_ac u²)/2` + short-... |
| `L12001` | `def` | `bvdLm` | Emergent Butterworth–Van Dyke motional inductance `L_m = m_ac / Kp²`. |
| `L12004` | `def` | `bvdCm` | Emergent Butterworth–Van Dyke motional capacitance `C_m = Kp² / k_m`. |
| `L12007` | `def` | `bvdRm` | Emergent Butterworth–Van Dyke motional resistance `R_m = b_ac / Kp²`. |
| `L12010` | `def` | `bvdOmegaSSq` | Squared series resonance angular frequency `ω_s² = k_m / m_ac = 1 / (L_m C_m)`. |
| `L12013` | `def` | `bvdOmegaPSq` | Squared parallel antiresonance angular frequency `ω_p² = (k_m + Kp² / C₀) / m_ac`. |
| `L12016` | `def` | `bvdKEffSq` | Effective electromechanical coupling coefficient `k_eff² = Kp² / (C₀ k_m + Kp²)`. |
| `L12284` | `def` | `electrostrictUQX` | Stored dielectric + electrostrictive field energy in `(q, x)` elastance coordinates for a centrosymmetric slab whose inverse capacitance varies linearly with displacement `x`: `U_es(... |
| `L12289` | `def` | `electrostrictVBarQX` | Discrete midpoint terminal voltage of the electrostrictive slab in `(q, x)` coordinates: `v̄_es = ((1 + beta_es * x̄) * q̄) / C₀`. |
| `L12294` | `def` | `electrostrictForceQX` | Discrete quadratic-charge electrostrictive mechanical force `F_es = -∂U_es/∂x\|_q`: `F̄_es = -(beta_es * (q₀² + q₁²)) / (4 C₀)`. |
| `L12300` | `def` | `electrostrictUVX` | Companion `(v, x)` permittivity-coordinate stored dielectric energy for linear strain-dependent capacitance `C(x) = C₀ + gamma_es * x`: `U_es,VX(v, x) = ((C₀ + gamma_es * x) * v²) / 2`. |
| `L12304` | `def` | `electrostrictForceVX` | Companion `(v, x)` discrete electrostrictive force kernel `(gamma_es * v₀ * v₁) / 2`. |

#### Complete Verified Theorems in Module S27 (`14 / 14` Theorems)

##### S27.1 (`#1/211`). `piezo_resonator_step_conservation` (Line `11801`)
```lean
theorem piezo_resonator_step_conservation
    (C0 Kp m_ac k_m b_ac dt F_ext
     v0 v1 u0 u1 x0 x1 i_bar v_bar u_bar x_bar : F)
    (h_v_bar : v_bar = (v0 + v1) / (1 + 1))
    (h_u_bar : u_bar = (u0 + u1) / (1 + 1))
    (h_x_bar : x_bar = (x0 + x1) / (1 + 1))
    (h_curie : (C0 * (v1 - v0)) + (Kp * (x1 - x0)) = dt * i_bar)
    (h_kin : x1 - x0 = dt * u_bar)
    (h_lippmann : m_ac * (u1 - u0) =
      dt * (Kp * v_bar - k_m * x_bar - b_ac * u_bar + F_ext)) :
    ((C0 * sq v1) / (1 + 1) + (m_ac * sq u1) / (1 + 1) + (k_m * sq x1) / (1 + 1)) -
    ((C0 * sq v0) / (1 + 1) + (m_ac * sq u0) / (1 + 1) + (k_m * sq x0) / (1 + 1)) +
      dt * (b_ac * sq u_bar) =
    dt * (v_bar * i_bar + F_ext * u_bar)
```
- **Verified Specification & Physical Meaning**: **Theorem 27.1a (`piezo_resonator_step_conservation`)**: From ONLY direct Curie–Gauss piezoelectric charge continuity `(C0 * (v1 - v0)) + (Kp * (x1 - x0)) = dt * i_bar`, acoustic midpoint kinematics `x1 - x0 = dt * u_bar`, and converse Lippmann–Hooke–Newton acoustic force balance `m_ac * (u1 - u0) = dt * (Kp * v_bar - k_m * x_bar - b_ac * u_bar + F_ext)` (with `v_bar = (v0 + v1)/(1+1)`, `u_bar = (u0 + u1)/(1+1)`, `x_bar = (x0 + x1)/(1+1)`), the internal piezoelectric cross-power `± dt * (Kp * v_bar * u_bar)` cancels identically with ZERO Lagrangian, Hamiltonian, or virtual-work postulates, yielding exact discrete electro-acoustic energy conservation: `((C0 * v1²)/2 + (m_ac * u1²)/2 + (k_m * x1²)/2) -` `((C0 * v0²)/2 + (m_ac * u0²)/2 + (k_m * x0²)/2) + dt * (b_ac * u_bar²) =` `dt * (v_bar * i_bar + F_ext * u_bar)`.

##### S27.2 (`#2/211`). `piezo_resonator_passive_decay` (Line `11903`)
```lean
theorem piezo_resonator_passive_decay
    (C0 Kp m_ac k_m b_ac dt F_ext
     v0 v1 u0 u1 x0 x1 i_bar v_bar u_bar x_bar : F)
    (h_v_bar : v_bar = (v0 + v1) / (1 + 1))
    (h_u_bar : u_bar = (u0 + u1) / (1 + 1))
    (h_x_bar : x_bar = (x0 + x1) / (1 + 1))
    (h_curie : (C0 * (v1 - v0)) + (Kp * (x1 - x0)) = dt * i_bar)
    (h_kin : x1 - x0 = dt * u_bar)
    (h_lippmann : m_ac * (u1 - u0) =
      dt * (Kp * v_bar - k_m * x_bar - b_ac * u_bar + F_ext))
    (h_elec_unforced : i_bar = 0 ∨ v_bar = 0)
    (hF0 : F_ext = 0)
    (hdt : (0 : F) ≤ dt)
    (hb : (0 : F) ≤ b_ac) :
    (((C0 * sq v1) / (1 + 1) + (m_ac * sq u1) / (1 + 1) + (k_m * sq x1) / (1 + 1)) ≤
     ((C0 * sq v0) / (1 + 1) + (m_ac * sq u0) / (1 + 1) + (k_m * sq x0) / (1 + 1))) ∧
    (((0 : F) < dt ∧ (0 : F) < b_ac ∧ u_bar ≠ 0) →
     ((C0 * sq v1) / (1 + 1) + (m_ac * sq u1) / (1 + 1) + (k_m * sq x1) / (1 + 1)) <
     ((C0 * sq v0) / (1 + 1) + (m_ac * sq u0) / (1 + 1) + (k_m * sq x0) / (1 + 1)))
```
- **Verified Specification & Physical Meaning**: **Theorem 27.1b (`piezo_resonator_passive_decay`)**: Under unforced acoustic boundary (`F_ext = 0`) and EITHER open-circuit (`i_bar = 0`, parallel antiresonance ringdown) OR short-circuit (`v_bar = 0`, series resonance ringdown) electrical terminals with passive parameters (`0 ≤ dt`, `0 ≤ b_ac`), total stored electro-acoustic energy of the piezoelectric resonator is unconditionally non-increasing (`E_1 ≤ E_0`), and strictly decreasing (`E_1 < E_0`) whenever `0 < dt`, `0 < b_ac`, and `u_bar ≠ 0`!

##### S27.3 (`#3/211`). `piezo_clamped_open_circuit_stiffening` (Line `11954`)
```lean
theorem piezo_clamped_open_circuit_stiffening
    {C0 : F} (Kp k_m v x : F)
    (hC0_ne : C0 ≠ 0)
    (h_open : C0 * v + Kp * x = 0) :
    (C0 * sq v) / (1 + 1) + (k_m * sq x) / (1 + 1) =
      ((k_m + sq Kp / C0) * sq x) / (1 + 1)
```
- **Verified Specification & Physical Meaning**: Open-circuit piezoelectric stiffening theorem (`q = C₀ v + Kp x = 0`, `C₀ ≠ 0`): under open-circuit zero-charge electrodes (`C0 * v + Kp * x = 0`), the depolarizing electric field `v = -(Kp / C0) * x` stores dielectric energy `(Kp² / (2 C₀)) x²`, raising the effective elastic restoring stiffness from `k_m` (short-circuit `v = 0`) to `k_m + Kp² / C₀`!

##### S27.4 (`#4/211`). `bvd_add_div` (Line `12019`)
```lean
theorem bvd_add_div (a b c : F) : (a + b) / c = a / c + b / c := by
  rw [div_eq_mul_inv (a + b) c, add_mul a b (inv c),
      ← div_eq_mul_inv a c, ← div_eq_mul_inv b c]

```
- **Verified Specification & Physical Meaning**: Elementary division-distribution helper `(a + b) / c = a / c + b / c`.

##### S27.5 (`#5/211`). `bvd_motional_params_pos` (Line `12024`)
```lean
theorem bvd_motional_params_pos
    {m_ac k_m b_ac Kp : F}
    (hm_ac : (0 : F) < m_ac)
    (hk_m : (0 : F) < k_m)
    (hb_ac : (0 : F) ≤ b_ac)
    (hKp : Kp ≠ 0) :
    (0 : F) < bvdLm m_ac Kp ∧
    (0 : F) < bvdCm k_m Kp ∧
    (0 : F) ≤ bvdRm b_ac Kp
```
- **Verified Specification & Physical Meaning**: Positivity of all emergent BVD motional circuit parameters (`0 < L_m`, `0 < C_m`, `0 ≤ R_m`).

##### S27.6 (`#6/211`). `piezo_bvd_dynamical_branch_equivalence` (Line `12043`)
```lean
theorem piezo_bvd_dynamical_branch_equivalence
    {C0 Kp m_ac k_m b_ac : F}
    (dt v0 v1 u0 u1 x0 x1 i_bar v_bar u_bar x_bar : F)
    (hk_m : (0 : F) < k_m)
    (hKp : Kp ≠ 0)
    (h_curie : (C0 * (v1 - v0)) + (Kp * (x1 - x0)) = dt * i_bar)
    (h_kin : x1 - x0 = dt * u_bar)
    (h_lippmann : m_ac * (u1 - u0) =
      dt * (Kp * v_bar - k_m * x_bar - b_ac * u_bar)) :
    let i_m0 := Kp * u0
```
- **Verified Specification & Physical Meaning**: Dynamical Butterworth–Van Dyke branch isomorphism (`Kp ≠ 0`, `0 < k_m`): under the motional current & charge projection `i_m = Kp * u`, `q_m = Kp * x`, the continuum piezoelectric equations (`F_ext = 0`) map **identically** onto a parallel `C₀` branch shunted by a series `L_m`–`C_m`–`R_m` branch, preserving KCL, motional branch KVL, kinetic-to-inductive energy, elastic-to-capacitive energy, and viscous-to-Ohmic dissipation!

##### S27.7 (`#7/211`). `piezo_antiresonance_exceeds_resonance` (Line `12145`)
```lean
theorem piezo_antiresonance_exceeds_resonance
    {C0 Kp m_ac : F} (k_m : F)
    (hC0 : (0 : F) < C0)
    (hm_ac : (0 : F) < m_ac)
    (hKp : Kp ≠ 0) :
    bvdOmegaSSq k_m m_ac < bvdOmegaPSq C0 Kp k_m m_ac
```
- **Verified Specification & Physical Meaning**: **Theorem 27.2b (`piezo_antiresonance_exceeds_resonance`)**: For any physical piezoelectric resonator (`0 < C0`, `0 < m_ac`, `Kp ≠ 0`), parallel antiresonance strictly exceeds series mechanical resonance (`ω_s² < ω_p²`), separated by the exact positive piezoelectric stiffening shift `(Kp² / C₀) / m_ac > 0`!

##### S27.8 (`#8/211`). `piezo_bvd_modal_equivalence` (Line `12172`)
```lean
theorem piezo_bvd_modal_equivalence
    {C0 Kp m_ac k_m : F}
    (hC0 : (0 : F) < C0)
    (hm_ac : (0 : F) < m_ac)
    (hk_m : (0 : F) < k_m)
    (hKp : Kp ≠ 0) :
    (bvdLm m_ac Kp * bvdCm k_m Kp = m_ac / k_m) ∧
    (bvdOmegaSSq k_m m_ac < bvdOmegaPSq C0 Kp k_m m_ac) ∧
    ((0 : F) < bvdKEffSq C0 Kp k_m) ∧
    (bvdKEffSq C0 Kp k_m < 1) ∧
    ((bvdOmegaPSq C0 Kp k_m m_ac - bvdOmegaSSq k_m m_ac) /
       bvdOmegaPSq C0 Kp k_m m_ac = bvdKEffSq C0 Kp k_m) ∧
    (bvdCm k_m Kp / (C0 + bvdCm k_m Kp) = bvdKEffSq C0 Kp k_m)
```
- **Verified Specification & Physical Meaning**: **Theorem 27.2a (`piezo_bvd_modal_equivalence`)**: For `0 < C0`, `0 < m_ac`, `0 < k_m`, and `Kp ≠ 0`, the emergent Butterworth–Van Dyke modal parameters `Lm = m_ac / Kp²`, `Cm = Kp² / k_m`, `ω_s² = k_m / m_ac`, `ω_p² = (k_m + Kp² / C₀) / m_ac`, and `k_eff² = Kp² / (C₀ k_m + Kp²)` satisfy: 1. `Lm * Cm = m_ac / k_m` (motional LC time-constant invariance), 2. `ω_s² < ω_p²` (parallel antiresonance strictly exceeds series resonance), 3. `0 < k_eff²` and `k_eff² < 1` (strict unit-interval electromechanical coupling bounds), 4. `(ω_p² - ω_s²) / ω_p² = k_eff²` (IEEE resonance–antiresonance coupling identity), and 5. `Cm / (C0 + Cm) = k_eff²` (BVD motional-to-total capacitance ratio equivalence)!

##### S27.9 (`#9/211`). `electrostrictive_polarity_invariance` (Line `12311`)
```lean
theorem electrostrictive_polarity_invariance
    (C0 beta_es q q0 q1 x : F) :
    electrostrictUQX C0 beta_es (-q) x = electrostrictUQX C0 beta_es q x ∧
    electrostrictForceQX C0 beta_es (-q0) (-q1) = electrostrictForceQX C0 beta_es q0 q1
```
- **Verified Specification & Physical Meaning**: Centrosymmetric charge-polarity invariance of electrostriction: reversing electrode charge polarity `q ↦ -q` leaves both stored energy `electrostrictUQX` and mechanical electrostrictive force `electrostrictForceQX` strictly unchanged (producing even-harmonic `2ω` mechanical drive at zero DC bias).

##### S27.10 (`#10/211`). `electrostrictive_2d_bilinear_work_decomp` (Line `12329`)
```lean
theorem electrostrictive_2d_bilinear_work_decomp
    {C0 : F} (beta_es dt q0 q1 x0 x1 i_bar u_bar : F)
    (hC0 : (0 : F) < C0)
    (h_charge : q1 - q0 = dt * i_bar)
    (h_kin : x1 - x0 = dt * u_bar) :
    electrostrictUQX C0 beta_es q1 x1 - electrostrictUQX C0 beta_es q0 x0 =
      dt * (electrostrictVBarQX C0 beta_es q0 q1 x0 x1 * i_bar) -
        dt * (electrostrictForceQX C0 beta_es q0 q1 * u_bar)
```
- **Verified Specification & Physical Meaning**: **Theorem 27.3a (`electrostrictive_2d_bilinear_work_decomp`)**: From ONLY discrete charge continuity `q1 - q0 = dt * i_bar` and acoustic midpoint kinematics `x1 - x0 = dt * u_bar` (`0 < C0`), the `(q, x)` electrostrictive stored energy increment obeys the exact 100% division-free-gradient 2D bilinear work decomposition: `electrostrictUQX C0 beta_es q1 x1 - electrostrictUQX C0 beta_es q0 x0 =` ` dt * (electrostrictVBarQX C0 beta_es q0 q1 x0 x1 * i_bar) -` ` dt * (electrostrictForceQX C0 beta_es q0 q1 * u_bar)`.

##### S27.11 (`#11/211`). `electrostrictive_resonator_step_conservation` (Line `12437`)
```lean
theorem electrostrictive_resonator_step_conservation
    {C0 : F}
    (beta_es m_ac k_m b_ac dt F_ext q0 q1 x0 x1 u0 u1 i_bar u_bar x_bar : F)
    (hC0 : (0 : F) < C0)
    (h_u_bar : u_bar = (u0 + u1) / (1 + 1))
    (h_x_bar : x_bar = (x0 + x1) / (1 + 1))
    (h_charge : q1 - q0 = dt * i_bar)
    (h_kin : x1 - x0 = dt * u_bar)
    (h_newton : m_ac * (u1 - u0) =
      dt * (electrostrictForceQX C0 beta_es q0 q1 - k_m * x_bar - b_ac * u_bar + F_ext)) :
    (electrostrictUQX C0 beta_es q1 x1 + (m_ac * sq u1) / (1 + 1) + (k_m * sq x1) / (1 + 1)) -
    (electrostrictUQX C0 beta_es q0 x0 + (m_ac * sq u0) / (1 + 1) + (k_m * sq x0) / (1 + 1)) +
      dt * (b_ac * sq u_bar) =
    dt * (electrostrictVBarQX C0 beta_es q0 q1 x0 x1 * i_bar + F_ext * u_bar)
```
- **Verified Specification & Physical Meaning**: **Theorem 27.3b (`electrostrictive_resonator_step_conservation`)**: Coupling the 2D `(q, x)` electrostrictive discrete-gradient law (`electrostrictive_2d_bilinear_work_decomp`) with Newton–Hooke–Navier acoustic dynamics `m_ac * (u1 - u0) = dt * (electrostrictForceQX C0 beta_es q0 q1 - k_m * x_bar - b_ac * u_bar + F_ext)` cancels the nonlinear quadratic-charge electrostrictive work `± dt * (F̄_es * u_bar)` identically, yielding exact coupled step energy conservation: `ΔE_electrostrict + dt * (b_ac * u_bar²) = dt * (v̄_es * i_bar + F_ext * u_bar)`.

##### S27.12 (`#12/211`). `electrostrictive_resonator_passive_decay` (Line `12518`)
```lean
theorem electrostrictive_resonator_passive_decay
    {C0 : F}
    (beta_es m_ac k_m b_ac dt F_ext q0 q1 x0 x1 u0 u1 i_bar u_bar x_bar : F)
    (hC0 : (0 : F) < C0)
    (h_u_bar : u_bar = (u0 + u1) / (1 + 1))
    (h_x_bar : x_bar = (x0 + x1) / (1 + 1))
    (h_charge : q1 - q0 = dt * i_bar)
    (h_kin : x1 - x0 = dt * u_bar)
    (h_newton : m_ac * (u1 - u0) =
      dt * (electrostrictForceQX C0 beta_es q0 q1 - k_m * x_bar - b_ac * u_bar + F_ext))
    (h_elec_unforced : i_bar = 0 ∨ electrostrictVBarQX C0 beta_es q0 q1 x0 x1 = 0)
    (hF0 : F_ext = 0)
    (hdt : (0 : F) ≤ dt)
    (hb : (0 : F) ≤ b_ac) :
    (electrostrictUQX C0 beta_es q1 x1 + (m_ac * sq u1) / (1 + 1) + (k_m * sq x1) / (1 + 1)) ≤
    (electrostrictUQX C0 beta_es q0 x0 + (m_ac * sq u0) / (1 + 1) + (k_m * sq x0) / (1 + 1))
```
- **Verified Specification & Physical Meaning**: Unforced passive energy decay of the coupled electrostrictive acoustic resonator (`i_bar = 0 ∨ v̄_es = 0`, `F_ext = 0`, `0 ≤ dt`, `0 ≤ b_ac`).

##### S27.13 (`#13/211`). `electrostrictive_vx_2d_work_decomp` (Line `12563`)
```lean
theorem electrostrictive_vx_2d_work_decomp
    (C0 gamma_es dt v0 v1 x0 x1 q0 q1 i_bar v_bar u_bar : F)
    (h_v_bar : v_bar = (v0 + v1) / (1 + 1))
    (hq0 : q0 = (C0 + gamma_es * x0) * v0)
    (hq1 : q1 = (C0 + gamma_es * x1) * v1)
    (h_charge : q1 - q0 = dt * i_bar)
    (h_kin : x1 - x0 = dt * u_bar) :
    electrostrictUVX C0 gamma_es v1 x1 - electrostrictUVX C0 gamma_es v0 x0 =
      dt * (v_bar * i_bar) - dt * (electrostrictForceVX gamma_es v0 v1 * u_bar)
```
- **Verified Specification & Physical Meaning**: Companion `(v, x)` permittivity-coordinate 2D discrete work identity: for `q(v, x) = (C₀ + gamma_es * x) * v` with `q1 - q0 = dt * i_bar` and `x1 - x0 = dt * u_bar`, the stored dielectric energy `U_es,VX(v, x) = ((C₀ + gamma_es * x) * v²) / 2` satisfies `electrostrictUVX C0 gamma_es v1 x1 - electrostrictUVX C0 gamma_es v0 x0 =` ` dt * (v_bar * i_bar) - dt * (electrostrictForceVX gamma_es v0 v1 * u_bar)` over every `OrderedField F` (even without `0 < C0`)!

##### S27.14 (`#14/211`). `electrostrictive_dc_bias_emergent_piezo` (Line `12651`)
```lean
theorem electrostrictive_dc_bias_emergent_piezo
    {C0 : F} (beta_es Q_DC dq0 dq1 : F)
    (hC0 : (0 : F) < C0) :
    electrostrictForceQX C0 beta_es (Q_DC + dq0) (Q_DC + dq1) =
      electrostrictForceQX C0 beta_es Q_DC Q_DC +
      ((-(beta_es * Q_DC)) / C0) * ((dq0 + dq1) / (1 + 1)) +
      electrostrictForceQX C0 beta_es dq0 dq1
```
- **Verified Specification & Physical Meaning**: DC-bias symmetry breaking & emergent linear piezoelectric coupling in an electrostrictive resonator (`q = Q_DC + dq`): under a DC bias charge `Q_DC`, the quadratic electrostrictive force decomposes identically into (1) static DC bias pre-stress `electrostrictForceQX C0 beta_es Q_DC Q_DC`, (2) **emergent linear piezoelectric force** `(-(beta_es * Q_DC) / C0) * dq_bar` proportional to both `Q_DC` and `dq_bar = (dq0 + dq1)/2` (vanishing when `Q_DC = 0`, flipping polarity when `Q_DC ↦ -Q_DC`!), and (3) residual quadratic `2ω` harmonic electrostriction `electrostrictForceQX C0 beta_es dq0 dq1`!

### Module S28: Electrochemical Faraday-Nernst-Butler-Volmer Cells, Double-Layer Interfaces, & Overpotential Entropy (Zero Gibbs Postulates) (Lines `12731–13397`)

![Semiconductor, Ferroelectric & Electrochemical Interfaces](../../graphics/fig_03_semiconductor_ferroelectric_electrochem.jpg)

- **Scope**: `26` machine-verified theorems and `6` structures/definitions.
- **Physical & Mathematical Synthesis**: Module S28 formalizes complete electrochemical intercalation cells and electric double-layer supercapacitors (`EDLC`) without assuming Gibbs free-energy postulates or transcendental library axioms. It introduces `EchemExpLaw` together with a constructive, `C^1`-matched rational-linear Padé witness `echemPiecewiseLinearExp` (`1/(1-x)` for `x < 0`, `1+x` for `x >= 0`) satisfying exact reciprocal inversion `exp(-x) * exp(x) = 1` and global strict monotonicity over any decidable `OrderedField F` (including `Q`). From asymmetric forward/backward Butler–Volmer reaction kinetics `i_BV(eta) = I0 * (exp(alpha_a * inv_Vbv * eta) - exp(-alpha_c * inv_Vbv * eta))`, it proves strict overpotential activation passivity `0 < eta * i_BV(eta)` for all `eta != 0`, exact First-Law step conservation coupling Faraday stoichiometry (`Q_cap * (xi1 - xi0) = dt * i_F_bar`), discrete Nernst secant potential, Helmholtz double-layer capacitance `C_dl`, and series electrolyte resistance `R_s`, open-circuit double-layer self-relaxation decay, emergent Clausius Second-Law entropy production, and rational Nernst lattice-activity secant monotonicity on `0 < xi < 1` (synchronized with Python `Tests 30–31` and Web `Presets 27–28`).

#### Structures & Constitutive Definitions in Module S28 (`6` Declarations)

| Line | Kind | Identifier | Role / Mathematical Definition |
| :--- | :--- | :--- | :--- |
| `L12742` | `structure` | `EchemExpLaw` | Algebraic positive-monotone activation exponential law over any `OrderedField F` (zero calculus, zero transcendental axioms, zero external imports): 1. Equilibrium transition-state r... |
| `L12751` | `def` | `echemPiecewiseLinearExp` | Constructive Padé-(0,1)/(1,0) `C¹`-matched piecewise rational-linear exponential map over any decidable `OrderedField F` (including `ℚ`, zero `Classical.choice`): `exp_PL(x) = 1 / (1... |
| `L12884` | `def` | `echemPiecewiseLinearExpWitness` | Concrete non-vacuous piecewise rational-linear witness for `EchemExpLaw F` over any decidable `OrderedField F` (constructive, zero `Classical.choice`, zero custom axioms). |
| `L12894` | `def` | `butlerVolmerCurrent` | Asymmetric Butler–Volmer electrode charge-transfer current law: `i_BV(η) = I₀ · (exp(α_a · inv_Vbv · η) - exp(-(α_c · inv_Vbv · η)))`, with exchange current `I₀ > 0`, anodic/cathodic... |
| `L13304` | `def` | `echemRationalChemEnergy` | Rational intercalation chemical potential `uChem(ξ) = Q_cap · (E_std · ξ + V_act · (ξ / (1 - ξ)))` and its exact discrete secant Nernst potential `E_ocv_bar(ξ₀, ξ₁) = E_std + V_act /... |
| `L13307` | `def` | `echemRationalNernstSecant` | def echemRationalNernstSecant (E_std V_act xi0 xi1 : F) : F :=   E_std + V_act / ((1 - xi0) * (1 - xi1))  |

#### Complete Verified Theorems in Module S28 (`26 / 26` Theorems)

##### S28.1 (`#15/211`). `echem_one_sub_pos_of_neg` (Line `12755`)
```lean
theorem echem_one_sub_pos_of_neg {x : F} (hx : x < 0) : (0 : F) < 1 - x := by
  rw [sub_eq_add_neg]
  exact add_pos OrderedField.zero_lt_one (neg_pos_of_neg hx)

```
- **Verified Specification & Physical Meaning**: Helper: `1 - x > 0` whenever `x < 0`.

##### S28.2 (`#16/211`). `echem_lt_of_lt_of_le` (Line `12760`)
```lean
theorem echem_lt_of_lt_of_le {a b c : F} (hab : a < b) (hbc : b ≤ c) : a < c := by
  cases (le_iff_lt_or_eq b c).mp hbc with
  | inl hlt => exact OrderedField.lt_trans hab hlt
  | inr heq =>
    rw [← heq]
    exact hab

```
- **Verified Specification & Physical Meaning**: Helper: `a < b → b ≤ c → a < c` over `OrderedField F`.

##### S28.3 (`#17/211`). `echem_one_le_one_add_of_nonneg` (Line `12768`)
```lean
theorem echem_one_le_one_add_of_nonneg {y : F} (hy : (0 : F) ≤ y) : (1 : F) ≤ 1 + y := by
  cases (le_iff_lt_or_eq 0 y).mp hy with
  | inl hy_pos =>
    have h := OrderedField.add_lt_add_left hy_pos 1
```
- **Verified Specification & Physical Meaning**: Helper: `1 ≤ 1 + y` whenever `0 ≤ y`.

##### S28.4 (`#18/211`). `echem_inv_one_sub_lt_one_of_neg` (Line `12779`)
```lean
theorem echem_inv_one_sub_lt_one_of_neg {x : F} (hx : x < 0) :
    (1 : F) / (1 - x) < 1
```
- **Verified Specification & Physical Meaning**: Helper: `1 / (1 - x) < 1` whenever `x < 0`, via `1 - 1 / (1 - x) = (-x) / (1 - x) > 0`.

##### S28.5 (`#19/211`). `echem_inv_one_sub_diff` (Line `12796`)
```lean
theorem echem_inv_one_sub_diff {x y : F} (hDx : 1 - x ≠ 0) (hDy : 1 - y ≠ 0) :
    (1 : F) / (1 - y) - (1 : F) / (1 - x) = (y - x) / ((1 - y) * (1 - x))
```
- **Verified Specification & Physical Meaning**: Helper: exact rational difference `(1 / (1 - y)) - (1 / (1 - x)) = (y - x) / ((1 - y) * (1 - x))`.

##### S28.6 (`#20/211`). `echem_piecewise_exp_zero` (Line `12817`)
```lean
theorem echem_piecewise_exp_zero [DecidableRel (fun a b : F => a < b)] :
    echemPiecewiseLinearExp (0 : F) = 1
```
- **Verified Specification & Physical Meaning**: `echemPiecewiseLinearExp 0 = 1`.

##### S28.7 (`#21/211`). `echem_piecewise_exp_pos` (Line `12823`)
```lean
theorem echem_piecewise_exp_pos [DecidableRel (fun a b : F => a < b)] (x : F) :
    (0 : F) < echemPiecewiseLinearExp x
```
- **Verified Specification & Physical Meaning**: `0 < echemPiecewiseLinearExp x` for every `x : F`.

##### S28.8 (`#22/211`). `echem_piecewise_exp_reciprocal` (Line `12833`)
```lean
theorem echem_piecewise_exp_reciprocal [DecidableRel (fun a b : F => a < b)] (x : F) :
    echemPiecewiseLinearExp (-x) * echemPiecewiseLinearExp x = 1
```
- **Verified Specification & Physical Meaning**: Exact reciprocal inversion symmetry `echemPiecewiseLinearExp (-x) * echemPiecewiseLinearExp x = 1`.

##### S28.9 (`#23/211`). `echem_piecewise_exp_strict_mono` (Line `12859`)
```lean
theorem echem_piecewise_exp_strict_mono [DecidableRel (fun a b : F => a < b)]
    (x y : F) (hxy : x < y) :
    echemPiecewiseLinearExp x < echemPiecewiseLinearExp y
```
- **Verified Specification & Physical Meaning**: Strict monotonicity `x < y → echemPiecewiseLinearExp x < echemPiecewiseLinearExp y` across `(-∞, ∞)`.

##### S28.10 (`#24/211`). `butler_volmer_partial_currents_pos` (Line `12900`)
```lean
theorem butler_volmer_partial_currents_pos (E : EchemExpLaw F)
    {I0 : F} (hI0 : (0 : F) < I0) (alpha_a alpha_c inv_Vbv eta : F) :
    (0 : F) < I0 * E.expE (alpha_a * inv_Vbv * eta) ∧
    (0 : F) < I0 * E.expE (-(alpha_c * inv_Vbv * eta)) :=
```
- **Verified Specification & Physical Meaning**: Dynamic microscopic exchange balance: forward anodic (`I₀ exp(α_a η / V_bv) > 0`) and backward cathodic (`I₀ exp(-α_c η / V_bv) > 0`) partial currents remain strictly positive at ALL overpotentials `η : F` (including zero net current at `η = 0`).

##### S28.11 (`#25/211`). `butler_volmer_zero_at_equilibrium` (Line `12910`)
```lean
theorem butler_volmer_zero_at_equilibrium (E : EchemExpLaw F)
    (I0 alpha_a alpha_c inv_Vbv : F) :
    butlerVolmerCurrent E I0 alpha_a alpha_c inv_Vbv 0 = 0
```
- **Verified Specification & Physical Meaning**: **Theorem 28.1a (`butler_volmer_zero_at_equilibrium`)**: At zero surface overpotential (`η = 0`), anodic oxidation and cathodic reduction exchange rates balance identically (`I₀ (1 - 1) = 0`), giving zero net Faradaic current.

##### S28.12 (`#26/211`). `butler_volmer_strict_mono` (Line `12920`)
```lean
theorem butler_volmer_strict_mono (E : EchemExpLaw F)
    {I0 alpha_a alpha_c inv_Vbv eta1 eta2 : F}
    (hI0 : (0 : F) < I0) (ha : (0 : F) < alpha_a) (hc : (0 : F) < alpha_c)
    (hV : (0 : F) < inv_Vbv) (h12 : eta1 < eta2) :
    butlerVolmerCurrent E I0 alpha_a alpha_c inv_Vbv eta1 <
      butlerVolmerCurrent E I0 alpha_a alpha_c inv_Vbv eta2
```
- **Verified Specification & Physical Meaning**: **Theorem 28.1b (`butler_volmer_strict_mono`)**: For `0 < I0`, `0 < alpha_a`, `0 < alpha_c`, and `0 < inv_Vbv`, asymmetric Butler–Volmer current is strictly increasing in overpotential (`eta1 < eta2 → i_BV(eta1) < i_BV(eta2)`).

##### S28.13 (`#27/211`). `butler_volmer_is_drift_diffusion` (Line `12964`)
```lean
theorem butler_volmer_is_drift_diffusion (E : EchemExpLaw F)
    {I0 alpha_a alpha_c inv_Vbv : F}
    (hI0 : (0 : F) < I0) (ha : (0 : F) < alpha_a) (hc : (0 : F) < alpha_c)
    (hV : (0 : F) < inv_Vbv) :
    IsDriftDiffusionDiode (butlerVolmerCurrent E I0 alpha_a alpha_c inv_Vbv) :=
```
- **Verified Specification & Physical Meaning**: Asymmetric Butler–Volmer kinetics satisfies `IsDriftDiffusionDiode` from Module 8.

##### S28.14 (`#28/211`). `butler_volmer_overpotential_dissipation_strict_pos` (Line `12976`)
```lean
theorem butler_volmer_overpotential_dissipation_strict_pos (E : EchemExpLaw F)
    {I0 alpha_a alpha_c inv_Vbv eta : F}
    (hI0 : (0 : F) < I0) (ha : (0 : F) < alpha_a) (hc : (0 : F) < alpha_c)
    (hV : (0 : F) < inv_Vbv) (heta : eta ≠ 0) :
    (0 : F) < eta * butlerVolmerCurrent E I0 alpha_a alpha_c inv_Vbv eta :=
```
- **Verified Specification & Physical Meaning**: **Theorem 28.1c (`butler_volmer_overpotential_dissipation_strict_pos`)**: Strict Overpotential Activation Passivity (derived purely from forward/backward rate asymmetry, with ZERO postulated Second Law): for every non-zero overpotential `eta ≠ 0`, `0 < eta * butlerVolmerCurrent E I0 alpha_a alpha_c inv_Vbv eta`!

##### S28.15 (`#29/211`). `butler_volmer_overpotential_dissipation_nonneg` (Line `12986`)
```lean
theorem butler_volmer_overpotential_dissipation_nonneg (E : EchemExpLaw F)
    {I0 alpha_a alpha_c inv_Vbv : F}
    (hI0 : (0 : F) < I0) (ha : (0 : F) < alpha_a) (hc : (0 : F) < alpha_c)
    (hV : (0 : F) < inv_Vbv) (eta : F) :
    (0 : F) ≤ eta * butlerVolmerCurrent E I0 alpha_a alpha_c inv_Vbv eta :=
```
- **Verified Specification & Physical Meaning**: **Theorem 28.1d (`butler_volmer_overpotential_dissipation_nonneg`)**: Unconditional Overpotential Activation Passivity: for ALL overpotentials `eta : F`, `0 ≤ eta * butlerVolmerCurrent E I0 alpha_a alpha_c inv_Vbv eta`.

##### S28.16 (`#30/211`). `electrochem_faraday_soc_increment` (Line `12994`)
```lean
theorem electrochem_faraday_soc_increment
    {Q_cap xi0 xi1 dt i_F_bar : F}
    (hQ_cap : (0 : F) < Q_cap)
    (h_faraday : Q_cap * (xi1 - xi0) = dt * i_F_bar) :
    xi1 - xi0 = (dt * i_F_bar) / Q_cap :=
```
- **Verified Specification & Physical Meaning**: Faraday electrolysis state-of-charge increment `xi1 - xi0 = (dt * i_F_bar) / Q_cap` for `0 < Q_cap`.

##### S28.17 (`#31/211`). `electrochem_faraday_nernst_work_identity` (Line `13005`)
```lean
theorem electrochem_faraday_nernst_work_identity
    {Q_cap xi0 xi1 uChem0 uChem1 E_ocv_bar dt i_F_bar : F}
    (h_faraday : Q_cap * (xi1 - xi0) = dt * i_F_bar)
    (h_nernst : uChem1 - uChem0 = Q_cap * E_ocv_bar * (xi1 - xi0)) :
    uChem1 - uChem0 = dt * (E_ocv_bar * i_F_bar)
```
- **Verified Specification & Physical Meaning**: Exact Faraday–Nernst reversible chemical free-energy work identity: combining Faradaic stoichiometry `Q_cap * (xi1 - xi0) = dt * i_F_bar` with the discrete Nernst secant potential `uChem1 - uChem0 = Q_cap * E_ocv_bar * (xi1 - xi0)` yields `uChem1 - uChem0 = dt * (E_ocv_bar * i_F_bar)` with zero calculus or Gibbs postulates!

##### S28.18 (`#32/211`). `electrochem_double_layer_work_identity` (Line `13022`)
```lean
theorem electrochem_double_layer_work_identity
    {C_dl v_dl0 v_dl1 v_dl_bar dt i_cell_bar i_F_bar : F}
    (h_dl : C_dl * (v_dl1 - v_dl0) = dt * (i_cell_bar - i_F_bar))
    (h_vdl_bar : v_dl_bar = (v_dl0 + v_dl1) / (1 + 1)) :
    (C_dl * sq v_dl1) / (1 + 1) - (C_dl * sq v_dl0) / (1 + 1) =
      dt * (v_dl_bar * i_cell_bar - v_dl_bar * i_F_bar)
```
- **Verified Specification & Physical Meaning**: Exact Helmholtz double-layer capacitive step work identity: from `C_dl * (v_dl1 - v_dl0) = dt * (i_cell_bar - i_F_bar)` and `v_dl_bar = (v_dl0 + v_dl1)/(1+1)`, `(C_dl * sq v_dl1)/(1+1) - (C_dl * sq v_dl0)/(1+1) = dt * (v_dl_bar * i_cell_bar - v_dl_bar * i_F_bar)`.

##### S28.19 (`#33/211`). `electrochem_cell_step_conservation` (Line `13050`)
```lean
theorem electrochem_cell_step_conservation
    {Q_cap C_dl R_s dt xi0 xi1 uChem0 uChem1 E_ocv_bar
     v_dl0 v_dl1 v_dl_bar eta_bar i_F_bar i_cell_bar v_term_bar : F}
    (h_faraday : Q_cap * (xi1 - xi0) = dt * i_F_bar)
    (h_nernst : uChem1 - uChem0 = Q_cap * E_ocv_bar * (xi1 - xi0))
    (h_eta : eta_bar = v_dl_bar - E_ocv_bar)
    (h_dl : C_dl * (v_dl1 - v_dl0) = dt * (i_cell_bar - i_F_bar))
    (h_vdl_bar : v_dl_bar = (v_dl0 + v_dl1) / (1 + 1))
    (h_vterm : v_term_bar = v_dl_bar + R_s * i_cell_bar) :
    ((uChem1 + (C_dl * sq v_dl1) / (1 + 1)) - (uChem0 + (C_dl * sq v_dl0) / (1 + 1))) +
      dt * (R_s * sq i_cell_bar + eta_bar * i_F_bar) =
      dt * (v_term_bar * i_cell_bar)
```
- **Verified Specification & Physical Meaning**: **Theorem 28.2 (`electrochem_cell_step_conservation`)**: Exact Coupled Faraday–Nernst–Double-Layer–Electrolyte First-Law Step Conservation (ZERO Gibbs, Hamiltonian, or energy-conservation postulates assumed!): From Faradaic stoichiometry `Q_cap * (xi1 - xi0) = dt * i_F_bar`, discrete Nernst secant chemical potential `uChem1 - uChem0 = Q_cap * E_ocv_bar * (xi1 - xi0)`, surface overpotential `eta_bar = v_dl_bar - E_ocv_bar`, Helmholtz double-layer charge continuity `C_dl * (v_dl1 - v_dl0) = dt * (i_cell_bar - i_F_bar)` (`v_dl_bar = (v_dl0 + v_dl1)/(1+1)`), and electrolyte series-resistance drop `v_term_bar = v_dl_bar + R_s * i_cell_bar`, chemical + electrostatic double-layer energy increment plus electrolyte Joule and Butler–Volmer activation overpotential dissipation equals terminal electrical input work identically: `((uChem1 + (C_dl * sq v_dl1)/(1+1)) - (uChem0 + (C_dl * sq v_dl0)/(1+1))) + dt * (R_s * sq i_cell_bar + eta_bar * i_F_bar) = dt * (v_term_bar * i_cell_bar)`!

##### S28.20 (`#34/211`). `electrochem_open_circuit_relaxation_decay` (Line `13111`)
```lean
theorem electrochem_open_circuit_relaxation_decay (E : EchemExpLaw F)
    {Q_cap C_dl R_s dt xi0 xi1 uChem0 uChem1 E_ocv_bar
     v_dl0 v_dl1 v_dl_bar eta_bar i_F_bar i_cell_bar v_term_bar
     I0 alpha_a alpha_c inv_Vbv : F}
    (hI0 : (0 : F) < I0) (ha : (0 : F) < alpha_a) (hc : (0 : F) < alpha_c)
    (hV : (0 : F) < inv_Vbv)
    (h_iF : i_F_bar = butlerVolmerCurrent E I0 alpha_a alpha_c inv_Vbv eta_bar)
    (h_faraday : Q_cap * (xi1 - xi0) = dt * i_F_bar)
    (h_nernst : uChem1 - uChem0 = Q_cap * E_ocv_bar * (xi1 - xi0))
    (h_eta : eta_bar = v_dl_bar - E_ocv_bar)
    (h_dl : C_dl * (v_dl1 - v_dl0) = dt * (i_cell_bar - i_F_bar))
    (h_vdl_bar : v_dl_bar = (v_dl0 + v_dl1) / (1 + 1))
    (h_vterm : v_term_bar = v_dl_bar + R_s * i_cell_bar)
    (h_oc : i_cell_bar = 0)
    (h_dt : (0 : F) ≤ dt) :
    (((uChem0 + (C_dl * sq v_dl0) / (1 + 1)) - (uChem1 + (C_dl * sq v_dl1) / (1 + 1)) =
       dt * (eta_bar * i_F_bar)) ∧
     (uChem1 + (C_dl * sq v_dl1) / (1 + 1) ≤ uChem0 + (C_dl * sq v_dl0) / (1 + 1)) ∧
     (eta_bar ≠ 0 → (0 : F) < dt →
       uChem1 + (C_dl * sq v_dl1) / (1 + 1) < uChem0 + (C_dl * sq v_dl0) / (1 + 1)))
```
- **Verified Specification & Physical Meaning**: **Theorem 28.3 (`electrochem_open_circuit_relaxation_decay`)**: Open-Circuit Double-Layer / Intercalation Self-Relaxation Decay (`i_cell_bar = 0`, `0 ≤ dt`): When external cell current is zero, double-layer charge relaxing across the electrode interface through Butler–Volmer Faradaic kinetics (`i_F_bar = butlerVolmerCurrent ... eta_bar`) strictly dissipates internal stored electrochemical + double-layer energy: 1. Exact energy loss: `(uChem0 + E_dl0) - (uChem1 + E_dl1) = dt * (eta_bar * i_F_bar)`, 2. Unconditional non-increase (`0 ≤ dt`): `uChem1 + E_dl1 ≤ uChem0 + E_dl0`, 3. Strict decrease whenever `eta_bar ≠ 0` and `0 < dt`: `uChem1 + E_dl1 < uChem0 + E_dl0`!

##### S28.21 (`#35/211`). `electrochem_clausius_thermal_decomposition` (Line `13163`)
```lean
theorem electrochem_clausius_thermal_decomposition
    {C_th T0 T1 T_ln T_amb dt R_s G_th i_cell_bar eta_bar i_F_bar : F}
    (h_evol : C_th * (T1 - T0) =
      dt * (R_s * sq i_cell_bar + eta_bar * i_F_bar) - dt * (G_th * (T_ln - T_amb)))
    (hTln : (0 : F) < T_ln) (hTamb : (0 : F) < T_amb) :
    dSUniverseStep C_th T0 T1 T_ln dt G_th T_amb =
      dt * (R_s * sq i_cell_bar + eta_bar * i_F_bar) / T_ln +
        dt * G_th * sq (T_ln - T_amb) / (T_ln * T_amb)
```
- **Verified Specification & Physical Meaning**: Exact thermal calorimetry to Clausius universe-entropy decomposition for an electrochemical cell: when electrolyte Joule heat plus Butler–Volmer overpotential loss drives cell heating `C_th * (T1 - T0) = dt * (R_s * sq i_cell_bar + eta_bar * i_F_bar) - dt * (G_th * (T_ln - T_amb))` at `0 < T_ln` and `0 < T_amb`, `dSUniverseStep` equals the electrochemical + Fourier Clausius sum.

##### S28.22 (`#36/211`). `electrochem_clausius_entropy_nonneg_and_pos` (Line `13183`)
```lean
theorem electrochem_clausius_entropy_nonneg_and_pos (E : EchemExpLaw F)
    {T_ln T_amb dt R_s G_th i_cell_bar eta_bar i_F_bar
     I0 alpha_a alpha_c inv_Vbv : F}
    (hI0 : (0 : F) < I0) (ha : (0 : F) < alpha_a) (hc : (0 : F) < alpha_c)
    (hV : (0 : F) < inv_Vbv)
    (h_iF : i_F_bar = butlerVolmerCurrent E I0 alpha_a alpha_c inv_Vbv eta_bar)
    (hTln : (0 : F) < T_ln) (hTamb : (0 : F) < T_amb)
    (hdt : (0 : F) ≤ dt) (hRs : (0 : F) ≤ R_s) (hGth : (0 : F) ≤ G_th) :
    ((0 : F) ≤
       dt * (R_s * sq i_cell_bar + eta_bar * i_F_bar) / T_ln +
         dt * G_th * sq (T_ln - T_amb) / (T_ln * T_amb)) ∧
    (eta_bar ≠ 0 → (0 : F) < dt →
       (0 : F) <
         dt * (R_s * sq i_cell_bar + eta_bar * i_F_bar) / T_ln +
           dt * G_th * sq (T_ln - T_amb) / (T_ln * T_amb))
```
- **Verified Specification & Physical Meaning**: **Theorem 28.4 (`electrochem_clausius_entropy_nonneg_and_pos`)**: Emergent Electrochemical + Fourier Clausius Second-Law Entropy Production (ZERO postulated thermodynamic Second-Law or Gibbs axioms!): Coupled to a thermal node at logarithmic-mean temperature `0 < T_ln` and ambient `0 < T_amb` with `0 ≤ dt`, `0 ≤ R_s`, `0 ≤ G_th`, and Butler–Volmer Faradaic current `i_F_bar = butlerVolmerCurrent E I0 alpha_a alpha_c inv_Vbv eta_bar` (`0 < I0`, `0 < alpha_a`, `0 < alpha_c`, `0 < inv_Vbv`), total Clausius entropy production `Σ_S = dt * (R_s * sq i_cell_bar + eta_bar * i_F_bar) / T_ln + dt * G_th * sq (T_ln - T_amb) / (T_ln * T_amb)` satisfies `0 ≤ Σ_S` unconditionally, and `0 < Σ_S` strictly whenever `eta_bar ≠ 0` and `0 < dt`!

##### S28.23 (`#37/211`). `echem_nernst_activity_secant_identity` (Line `13229`)
```lean
theorem echem_nernst_activity_secant_identity
    {xi0 xi1 : F} (h0_lt1 : xi0 < 1) (h1_lt1 : xi1 < 1) :
    xi1 / (1 - xi1) - xi0 / (1 - xi0) = (xi1 - xi0) / ((1 - xi0) * (1 - xi1))
```
- **Verified Specification & Physical Meaning**: Exact rational secant difference factorization of the Nernst lattice-site activity ratio `a(ξ) = ξ / (1 - ξ)` for any `xi0 < 1`, `xi1 < 1`: `xi1 / (1 - xi1) - xi0 / (1 - xi0) = (xi1 - xi0) / ((1 - xi0) * (1 - xi1))`.

##### S28.24 (`#38/211`). `nernst_rational_activity_monotone_and_secant` (Line `13266`)
```lean
theorem nernst_rational_activity_monotone_and_secant
    {xi0 xi1 : F}
    (h0_pos : (0 : F) < xi0) (h0_lt1 : xi0 < 1)
    (h1_pos : (0 : F) < xi1) (h1_lt1 : xi1 < 1) :
    ((0 : F) < xi0 / (1 - xi0) ∧ (0 : F) < xi1 / (1 - xi1)) ∧
    (xi1 / (1 - xi1) - xi0 / (1 - xi0) = (xi1 - xi0) / ((1 - xi0) * (1 - xi1))) ∧
    (xi0 < xi1 → xi0 / (1 - xi0) < xi1 / (1 - xi1))
```
- **Verified Specification & Physical Meaning**: **Theorem 28.5 (`nernst_rational_activity_monotone_and_secant`)**: Nernst Intercalation Activity Positivity, Exact Rational Secant Law, & Strict Monotonicity: On the open state-of-charge domain `0 < xi0 < 1`, `0 < xi1 < 1`, purely from `OrderedField` algebra (zero calculus): 1. Both Nernst activity ratios are strictly positive (`0 < xi0 / (1 - xi0)` and `0 < xi1 / (1 - xi1)`), 2. Exact secant difference law: `xi1 / (1 - xi1) - xi0 / (1 - xi0) = (xi1 - xi0) / ((1 - xi0) * (1 - xi1))`, 3. Strict monotonicity: `xi0 < xi1 → xi0 / (1 - xi0) < xi1 / (1 - xi1)`, fixing strict monotonicity of open-circuit voltage `E_ocv(xi)` across all state-of-charge levels!

##### S28.25 (`#39/211`). `nernst_ocv_strict_mono` (Line `13287`)
```lean
theorem nernst_ocv_strict_mono
    {E_std V_nernst xi0 xi1 : F} {ln_act : F → F}
    (hVN : (0 : F) < V_nernst)
    (h_ln_mono : ∀ a b : F, (0 : F) < a → a < b → ln_act a < ln_act b)
    (h0_pos : (0 : F) < xi0) (h0_lt1 : xi0 < 1)
    (h1_pos : (0 : F) < xi1) (h1_lt1 : xi1 < 1)
    (h01 : xi0 < xi1) :
    E_std + V_nernst * ln_act (xi0 / (1 - xi0)) <
      E_std + V_nernst * ln_act (xi1 / (1 - xi1))
```
- **Verified Specification & Physical Meaning**: Strict monotonicity of the Nernst open-circuit potential `E_ocv(ξ) = E_std + V_N · ln(ξ / (1 - ξ))` across `0 < ξ < 1` for any positive thermal Nernst scale `0 < V_N` and any strictly increasing positive-domain logarithmic map `ln_act : F → F`.

##### S28.26 (`#40/211`). `nernst_rational_chemical_potential_secant_witness` (Line `13313`)
```lean
theorem nernst_rational_chemical_potential_secant_witness
    {Q_cap E_std V_act xi0 xi1 : F}
    (hV_act : (0 : F) < V_act)
    (h0_lt1 : xi0 < 1) (h1_lt1 : xi1 < 1) :
    (echemRationalChemEnergy Q_cap E_std V_act xi1 -
       echemRationalChemEnergy Q_cap E_std V_act xi0 =
       Q_cap * echemRationalNernstSecant E_std V_act xi0 xi1 * (xi1 - xi0)) ∧
    (xi0 < xi1 →
       echemRationalNernstSecant E_std V_act xi0 xi0 <
         echemRationalNernstSecant E_std V_act xi1 xi1)
```
- **Verified Specification & Physical Meaning**: Concrete rational witness theorem verifying BOTH the exact discrete Nernst secant potential law `uChem(ξ₁) - uChem(ξ₀) = Q_cap * E_ocv_bar(ξ₀, ξ₁) * (ξ₁ - ξ₀)` of Theorem 28.2 AND strict diagonal open-circuit voltage monotonicity `E_ocv(ξ₀) < E_ocv(ξ₁)` across `0 < ξ₀ < ξ₁ < 1`!

### Module S29: Grand 14-Domain Quantum-Electro-Thermo-Mechano-Acoustic-Electrochemical Network Synthesis (Lines `13398–15338`)

- **Scope**: `32` machine-verified theorems and `46` structures/definitions.
- **Physical & Mathematical Synthesis**: Module S29 unifies Modules 1–28 into `Multiphysics14NetworkStep`, coupling **14 physical domains** across an arbitrary directed multigraph `G : CircuitGraph V E`: (1) nonlinear/ferroelectric dielectrics, (2) variable-gap MEMS electrostatic actuators, (3) quadratic electrostrictive slabs (via a 3-variable `(q, x, xi)` discrete gradient!), (4) saturating/Barkhausen hysteretic inductors, (5) mutually coupled multi-winding transformers, (6) Curie magnetothermal/magnetocaloric cores, (7) 2D Maxwell Yee radiative waveguides, (8) Shockley diodes, (9) Bertotti core-loss triads, (10) 3-terminal surface-potential MOSFETs, (11) Chua–Strukov memristors, (12) superconducting Josephson junctions, (13) Lorentz/Newton translational-rotational & Duffing piezoelectric acoustic modes, and (14) Nernst–Helmholtz–Butler–Volmer electrochemical cells + Fourier thermal networks. Across all 14 domains and 10 internal irreversible dissipation channels, it proves exact First-Law conservation (`Theorem 29.1`), isolated adiabatic radiative/closed-cavity invariance (`Theorem 29.2`), Clausius Second-Law universe entropy positivity (`Theorem 29.3a`), and Gouy–Stodola thermodynamic availability decay (`Theorem 29.3b`).

#### Structures & Constitutive Definitions in Module S29 (`46` Declarations)

| Line | Kind | Identifier | Role / Mathematical Definition |
| :--- | :--- | :--- | :--- |
| `L13536` | `def` | `cmpeElectrostrictMemsCapEnergy` | Concrete 3-variable `(q, x, ξ)` variable-gap MEMS + quadratic electrostrictive dielectric stored energy `U(x, ξ, q) = ((inv2C0 + alpha_mems * x) + alpha_es * ξ^2) * q^2`. |
| `L13540` | `def` | `cmpeElectrostrictMemsCapVBar` | Exact secant branch voltage for `cmpeElectrostrictMemsCapEnergy`. |
| `L13545` | `def` | `cmpeElectrostrictMemsMaxwellForce` | Exact secant Maxwell variable-gap electrostatic force magnitude. |
| `L13550` | `def` | `cmpeElectrostrictForceBar` | Exact secant electrostrictive acoustic stress force magnitude `f_electrostrict = (alpha_es * (ξ₁ + ξ₀)) * ((q₁^2 + q₀^2) / 2)`. |
| `L13596` | `def` | `cmpePiezoAcousticModalEnergy` | Continuum piezoelectric acoustic resonator modal kinetic + harmonic + anharmonic Duffing elastic energy `U_ac(v, ξ) = (m_ac * v^2)/2 + (k_ac * (ξ - ξ_eq)^2)/2 + (k_duff * (ξ - ξ_eq)^... |
| `L13601` | `def` | `cmpePiezoAcousticRestoreBar` | Exact discrete-gradient modal elastic restoring force for `cmpePiezoAcousticModalEnergy`. |
| `L13616` | `def` | `cmpeNernstChemEnergy` | Concrete Nernst regular-solution intercalation Gibbs chemical energy `U_chem(q) = (E_ocv0 * q + (K_nernst * (q - q_ref)^2) / 2) + (K_reg * (q - q_ref)^4) / 4`. |
| `L13621` | `def` | `cmpeNernstPotentialBar` | Exact discrete-gradient Nernst equilibrium chemical potential `E_nernst_bar(q₀, q₁)`. |
| `L13652` | `def` | `cmpeHelmholtzDLEnergy` | Concrete Helmholtz / Gouy–Chapman electric double-layer stored energy `U_dl(q_dl) = inv2C_dl * q_dl^2 + (alpha_gc * q_dl^4) / 4`. |
| `L13656` | `def` | `cmpeHelmholtzDLVBar` | Exact discrete-gradient Helmholtz / Gouy–Chapman interfacial double-layer voltage. |
| `L13674` | `structure` | `cmpeIsButlerVolmerKinetics` | Axiomatic Butler–Volmer electrochemical charge-transfer reaction law: vanishes at Nernst equilibrium (`η = 0`) and increases strictly monotonically with surface activation overpotent... |
| `L13694` | `def` | `cmpeButlerVolmerSinh3` | Concrete algebraic symmetric hyperbolic-cubic Butler–Volmer reaction current `i_BV(η) = G_ct * η + G_bv3 * η^3` over any `OrderedField F`. |
| `L13734` | `structure` | `Multiphysics14NetworkStep` | Grand 14-domain discrete Quantum-Electro-Thermo-Mechano-Acoustic-Electrochemical & 2D Radiative network step over `G : CircuitGraph V E`, derived strictly from local KCL, Faraday, AC... |
| `L13973` | `abbrev` | `cmpeNetworkStep` | Prefixed `cmpe` alias for `Multiphysics14NetworkStep`. |
| `L13977` | `abbrev` | `multiphysics14_NetworkStep` | Prefixed `multiphysics14_` alias for `Multiphysics14NetworkStep`. |
| `L13982` | `def` | `cmpeStoredEM` | Total reversible classical electromagnetic stored energy across dielectric/MEMS/electrostrictive capacitors, Curie-Barkhausen-saturating inductors, multi-winding transformers, and 2D... |
| `L13992` | `def` | `cmpeStoredQuantumJJ` | Total reversible quantum Josephson Cooper-pair phase stored energy `∑_e u_jj(e)`. |
| `L13996` | `def` | `cmpeStoredMech` | Total reversible translational/rotational mechanical stored energy `∑_e u_mech(e)`. |
| `L14001` | `def` | `cmpeStoredPiezoAc` | Total reversible piezoelectric & electrostrictive continuum acoustic modal stored energy `∑_e u_piezo_ac(e)`. |
| `L14006` | `def` | `cmpeStoredChemDL` | Total reversible electrochemical Nernst intercalation Gibbs chemical energy + Helmholtz electric double-layer stored energy `∑_e u_chem(e) + ∑_e u_dl(e)`. |
| `L14010` | `def` | `cmpeStoredThermal` | Total internal thermal phonon energy across all coupled local thermal nodes `∑_e C_th(e) * T(e)`. |
| `L14013` | `def` | `cmpeStepJoule` | def cmpeStepJoule {V E T M N_yee : Nat} {G : CircuitGraph V E}     (S : Multiphysics14NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F := |
| `L14017` | `def` | `cmpeStepDiodeDiss` | def cmpeStepDiodeDiss {V E T M N_yee : Nat} {G : CircuitGraph V E}     (S : Multiphysics14NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F := |
| `L14021` | `def` | `cmpeStepBarkhausen` | def cmpeStepBarkhausen {V E T M N_yee : Nat} {G : CircuitGraph V E}     (S : Multiphysics14NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F := |
| `L14025` | `def` | `cmpeStepBertotti` | def cmpeStepBertotti {V E T M N_yee : Nat} {G : CircuitGraph V E}     (S : Multiphysics14NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F := |
| `L14030` | `def` | `cmpeStepMosfetDiss` | def cmpeStepMosfetDiss {V E T M N_yee : Nat} {G : CircuitGraph V E}     (S : Multiphysics14NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F := |
| `L14034` | `def` | `cmpeStepMemristorDiss` | def cmpeStepMemristorDiss {V E T M N_yee : Nat} {G : CircuitGraph V E}     (S : Multiphysics14NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F := |
| `L14038` | `def` | `cmpeStepElecDiss` | def cmpeStepElecDiss {V E T M N_yee : Nat} {G : CircuitGraph V E}     (S : Multiphysics14NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F := |
| `L14043` | `def` | `cmpeStepJosephsonQPDiss` | def cmpeStepJosephsonQPDiss {V E T M N_yee : Nat} {G : CircuitGraph V E}     (S : Multiphysics14NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F := |
| `L14047` | `def` | `cmpeStepViscousDiss` | def cmpeStepViscousDiss {V E T M N_yee : Nat} {G : CircuitGraph V E}     (S : Multiphysics14NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F := |
| `L14051` | `def` | `cmpeStepPiezoAcDiss` | def cmpeStepPiezoAcDiss {V E T M N_yee : Nat} {G : CircuitGraph V E}     (S : Multiphysics14NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F := |
| `L14055` | `def` | `cmpeStepButlerVolmerDiss` | def cmpeStepButlerVolmerDiss {V E T M N_yee : Nat} {G : CircuitGraph V E}     (S : Multiphysics14NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F := |
| `L14059` | `def` | `cmpeStepElectrolyteDiss` | def cmpeStepElectrolyteDiss {V E T M N_yee : Nat} {G : CircuitGraph V E}     (S : Multiphysics14NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F := |
| `L14063` | `def` | `cmpeStepEchemDiss` | def cmpeStepEchemDiss {V E T M N_yee : Nat} {G : CircuitGraph V E}     (S : Multiphysics14NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F := |
| `L14071` | `def` | `cmpeTotalIrrevDiss` | Sum of all 10 network irreversible internal dissipation channels (ThermoResistor Joule, Shockley diode, Barkhausen pinning, Bertotti Foucault/excess, 3-pin MOSFET, memristor, Josephs... |
| `L14076` | `def` | `cmpeStepMagnetocaloric` | def cmpeStepMagnetocaloric {V E T M N_yee : Nat} {G : CircuitGraph V E}     (S : Multiphysics14NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F := |
| `L14080` | `def` | `cmpeStepLorentzWork` | def cmpeStepLorentzWork {V E T M N_yee : Nat} {G : CircuitGraph V E}     (S : Multiphysics14NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F := |
| `L14084` | `def` | `cmpeStepMaxwellWork` | def cmpeStepMaxwellWork {V E T M N_yee : Nat} {G : CircuitGraph V E}     (S : Multiphysics14NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F := |
| `L14088` | `def` | `cmpeStepPiezoWork` | def cmpeStepPiezoWork {V E T M N_yee : Nat} {G : CircuitGraph V E}     (S : Multiphysics14NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F := |
| `L14092` | `def` | `cmpeStepElectrostrictWork` | def cmpeStepElectrostrictWork {V E T M N_yee : Nat} {G : CircuitGraph V E}     (S : Multiphysics14NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F := |
| `L14096` | `def` | `cmpeStepAmbientSink` | def cmpeStepAmbientSink {V E T M N_yee : Nat} {G : CircuitGraph V E}     (S : Multiphysics14NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F := |
| `L14100` | `def` | `cmpeStepRad2D` | def cmpeStepRad2D {V E T M N_yee : Nat} {G : CircuitGraph V E}     (S : Multiphysics14NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F := |
| `L14104` | `def` | `cmpeStepElecSourceWork` | def cmpeStepElecSourceWork {V E T M N_yee : Nat} {G : CircuitGraph V E}     (S : Multiphysics14NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F := |
| `L14108` | `def` | `cmpeStepMechExtWork` | def cmpeStepMechExtWork {V E T M N_yee : Nat} {G : CircuitGraph V E}     (S : Multiphysics14NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F := |
| `L14112` | `def` | `cmpeStepAcousticExtWork` | def cmpeStepAcousticExtWork {V E T M N_yee : Nat} {G : CircuitGraph V E}     (S : Multiphysics14NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F := |
| `L14118` | `def` | `cmpeUniverseEntropyProd` | Total universe Clausius entropy production across all coupled 14-domain thermal nodes (including spin-lattice magnetocaloric exchange `-q_mc / T_ln`) and ambient bath `T_amb`. |

#### Complete Verified Theorems in Module S29 (`32 / 32` Theorems)

##### S29.1 (`#41/211`). `cmpe_add_right_comm` (Line `13405`)
```lean
theorem cmpe_add_right_comm (a b c : F) : (a + b) + c = (a + c) + b := by
  rw [add_assoc a b c, add_comm b c, ← add_assoc a c b]

```
- **Verified Specification & Physical Meaning**: Right-commutativity of addition `(a + b) + c = (a + c) + b` over `OrderedField F`.

##### S29.2 (`#42/211`). `cmpe_sub_add_comm` (Line `13409`)
```lean
theorem cmpe_sub_add_comm (a b c : F) : (a - b) + c = (a + c) - b := by
  rw [sub_eq_add_neg a b, sub_eq_add_neg (a + c) b, cmpe_add_right_comm a (-b) c]

```
- **Verified Specification & Physical Meaning**: Subtraction-addition shift `(a - b) + c = (a + c) - b` over `OrderedField F`.

##### S29.3 (`#43/211`). `cmpe_sub_right_comm` (Line `13413`)
```lean
theorem cmpe_sub_right_comm (a b c : F) : (a - b) - c = (a - c) - b := by
  rw [sub_eq_add_neg a b, sub_eq_add_neg (a + -b) c,
      sub_eq_add_neg a c, sub_eq_add_neg (a + -c) b,
      cmpe_add_right_comm a (-b) (-c)]

```
- **Verified Specification & Physical Meaning**: Double-subtraction commutativity `(a - b) - c = (a - c) - b` over `OrderedField F`.

##### S29.4 (`#44/211`). `cmpe_div_nonneg` (Line `13419`)
```lean
theorem cmpe_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) :
    (0 : F) ≤ a / b
```
- **Verified Specification & Physical Meaning**: Non-negative quotient `0 ≤ a / b` for `0 ≤ a` and `0 < b` over `OrderedField F`.

##### S29.5 (`#45/211`). `cmpe_mul_sum_sub_eq_sq_sub` (Line `13425`)
```lean
theorem cmpe_mul_sum_sub_eq_sq_sub (a b : F) :
    (a + b) * (a - b) = sq a - sq b
```
- **Verified Specification & Physical Meaning**: Algebraic difference-of-squares factorization `(a + b) * (a - b) = sq a - sq b`.

##### S29.6 (`#46/211`). `cmpe_lorentz_maxwell_shift` (Line `13437`)
```lean
theorem cmpe_lorentz_maxwell_shift (X WL WM WE : F) :
    ((X + WL) - WM) + WE = X + ((WE + WL) - WM)
```
- **Verified Specification & Physical Meaning**: Cross-domain transducer work shift identity: `((X + WL) - WM) + WE = X + ((WE + WL) - WM)` (used for both Lorentz/Maxwell mechanical and Piezoelectric/Electrostrictive acoustic modal work cancellations).

##### S29.7 (`#47/211`). `cmpe_cancel_magnetocaloric` (Line `13448`)
```lean
theorem cmpe_cancel_magnetocaloric (B DUTH QMC QSINK : F) :
    (B + ((DUTH - QMC) + QSINK)) + QMC = (B + DUTH) + QSINK
```
- **Verified Specification & Physical Meaning**: Subsystem reversible magnetocaloric cancellation identity: `(B + ((DUTH - QMC) + QSINK)) + QMC = (B + DUTH) + QSINK`.

##### S29.8 (`#48/211`). `cmpe_merge_mech_piezo_diss` (Line `13458`)
```lean
theorem cmpe_merge_mech_piezo_diss (A DEM DEPA DECD QEJ QVIS QPA QEC QMC : F) :
    ((((A + DEM) + DEPA) + DECD) + (((QEJ + QVIS) + QPA) + QEC)) + QMC =
      (((((A + DECD) + (QEJ + QEC)) + QMC) + (DEM + QVIS)) + (DEPA + QPA))
```
- **Verified Specification & Physical Meaning**: Multi-domain mechanical + piezoelectric-acoustic + electrochemical dissipation regrouping: `((((A + DEM) + DEPA) + DECD) + (((QEJ + QVIS) + QPA) + QEC)) + QMC = (((((A + DECD) + (QEJ + QEC)) + QMC) + (DEM + QVIS)) + (DEPA + QPA))`.

##### S29.9 (`#49/211`). `cmpe_electro_quantum_echem_align` (Line `13483`)
```lean
theorem cmpe_electro_quantum_echem_align
    (DU_C DU_L DU_T DU_Y DU_JJ DU_CD QJ QD QB QBE QMOS QMEM QQP QEC QMC WLOR WMAX WPIEZ WES QRAD : F) :
    ((((((((((((((DU_C - WES) - WMAX) + ((DU_L + QB) + QMC)) + DU_T) + (DU_Y + QRAD)) +
                DU_JJ) + (DU_CD + QEC)) + QJ) + QD) + QBE) + QMOS) + QMEM) + QQP) + WLOR) +
    WPIEZ =
    ((((((((((((DU_C + DU_L) + DU_T) + DU_Y) + DU_JJ) + DU_CD) +
             (((((((QJ + QD) + QB) + QBE) + QMOS) + QMEM) + QQP) + QEC)) + QMC) +
           WLOR) - WMAX) + WPIEZ) - WES) + QRAD)
```
- **Verified Specification & Physical Meaning**: 20-term algebraic alignment identity grouping stored energies, 8 electrical/quantum/ electrochemical dissipation channels, Curie magnetocaloric work, Lorentz/Maxwell mechanical couplings, Piezoelectric/Electrostrictive acoustic couplings, and 2D Yee perimeter radiation.

##### S29.10 (`#50/211`). `cmpe_electrostrict_mems_cap_discrete_gradient` (Line `13556`)
```lean
theorem cmpe_electrostrict_mems_cap_discrete_gradient
    (inv2C0 alpha_mems alpha_es x0 x1 xi0 xi1 q0 q1 : F) :
    cmpeElectrostrictMemsCapEnergy inv2C0 alpha_mems alpha_es x1 xi1 q1 -
    cmpeElectrostrictMemsCapEnergy inv2C0 alpha_mems alpha_es x0 xi0 q0 =
      (cmpeElectrostrictMemsCapVBar inv2C0 alpha_mems alpha_es x0 x1 xi0 xi1 q0 q1 * (q1 - q0) +
       cmpeElectrostrictMemsMaxwellForce alpha_mems q0 q1 * (x1 - x0)) +
      cmpeElectrostrictForceBar alpha_es xi0 xi1 q0 q1 * (xi1 - xi0)
```
- **Verified Specification & Physical Meaning**: Exact 3-variable `(q, x, ξ)` discrete-gradient identity for a coupled variable-gap MEMS + electrostrictive dielectric transducer (`ΔU = v_bar * Δq + f_Maxwell * Δx + f_electrostrict * Δξ` with zero truncation error over any `OrderedField F`).

##### S29.11 (`#51/211`). `cmpe_piezo_acoustic_modal_grad` (Line `13607`)
```lean
theorem cmpe_piezo_acoustic_modal_grad (m_ac k_ac k_duff xi_eq v0 v1 xi0 xi1 : F) :
    cmpePiezoAcousticModalEnergy m_ac k_ac k_duff xi_eq v1 xi1 -
    cmpePiezoAcousticModalEnergy m_ac k_ac k_duff xi_eq v0 xi0 =
      (m_ac * (v1 - v0)) * ((v1 + v0) / 2) +
      cmpePiezoAcousticRestoreBar k_ac k_duff xi_eq xi0 xi1 * (xi1 - xi0) :=
```
- **Verified Specification & Physical Meaning**: Exact discrete-gradient conservation identity for continuum piezoelectric acoustic resonator modal kinetic + harmonic + anharmonic Duffing energy at midpoint velocity `(v1 + v0) / 2`.

##### S29.12 (`#52/211`). `cmpe_nernst_intercalation_discrete_gradient` (Line `13626`)
```lean
theorem cmpe_nernst_intercalation_discrete_gradient
    (E_ocv0 K_nernst K_reg q_ref q0 q1 : F) :
    cmpeNernstChemEnergy E_ocv0 K_nernst K_reg q_ref q1 -
    cmpeNernstChemEnergy E_ocv0 K_nernst K_reg q_ref q0 =
      cmpeNernstPotentialBar E_ocv0 K_nernst K_reg q_ref q0 q1 * (q1 - q0)
```
- **Verified Specification & Physical Meaning**: Exact Nernst chemical free-energy discrete-gradient theorem: `U_chem(q₁) - U_chem(q₀) = E_nernst_bar(q₀, q₁) * (q₁ - q₀)` with zero truncation error.

##### S29.13 (`#53/211`). `cmpe_helmholtz_dl_discrete_gradient` (Line `13661`)
```lean
theorem cmpe_helmholtz_dl_discrete_gradient (inv2C_dl alpha_gc q0 q1 : F) :
    cmpeHelmholtzDLEnergy inv2C_dl alpha_gc q1 -
    cmpeHelmholtzDLEnergy inv2C_dl alpha_gc q0 =
      cmpeHelmholtzDLVBar inv2C_dl alpha_gc q0 q1 * (q1 - q0)
```
- **Verified Specification & Physical Meaning**: Exact Helmholtz double-layer discrete-gradient theorem: `U_dl(q₁) - U_dl(q₀) = v_dl_bar(q₀, q₁) * (q₁ - q₀)` with zero truncation error.

##### S29.14 (`#54/211`). `cmpe_butler_volmer_strict_pos_power` (Line `13680`)
```lean
theorem cmpe_butler_volmer_strict_pos_power {i_BV : F → F}
    (hbv : cmpeIsButlerVolmerKinetics i_BV) {eta : F} (heta : eta ≠ 0) :
    (0 : F) < eta * i_BV eta :=
```
- **Verified Specification & Physical Meaning**: Strictly positive Butler–Volmer surface overpotential dissipation `0 < η * i_BV(η)` for every non-zero anodic or cathodic activation overpotential `η ≠ 0`.

##### S29.15 (`#55/211`). `cmpe_butler_volmer_nonneg_power` (Line `13687`)
```lean
theorem cmpe_butler_volmer_nonneg_power {i_BV : F → F}
    (hbv : cmpeIsButlerVolmerKinetics i_BV) (eta : F) :
    (0 : F) ≤ eta * i_BV eta :=
```
- **Verified Specification & Physical Meaning**: Unconditional non-negativity `0 ≤ η * i_BV(η)` of Butler–Volmer charge-transfer overpotential dissipation for every surface overpotential `η : F`.

##### S29.16 (`#56/211`). `cmpe_butler_volmer_sinh3_is_bv` (Line `13699`)
```lean
theorem cmpe_butler_volmer_sinh3_is_bv {G_ct G_bv3 : F}
    (hG_ct : (0 : F) < G_ct) (hG_bv3 : (0 : F) ≤ G_bv3) :
    cmpeIsButlerVolmerKinetics (cmpeButlerVolmerSinh3 G_ct G_bv3)
```
- **Verified Specification & Physical Meaning**: Constructive proof that `cmpeButlerVolmerSinh3 G_ct G_bv3` satisfies `cmpeIsButlerVolmerKinetics` whenever exchange charge-transfer conductance `0 < G_ct` and Tafel cubic coefficient `0 ≤ G_bv3`.

##### S29.17 (`#57/211`). `cmpe_bv_diss_node_nonneg` (Line `14125`)
```lean
theorem cmpe_bv_diss_node_nonneg {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : Multiphysics14NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
```
- **Verified Specification & Physical Meaning**: Pointwise non-negativity `0 ≤ S.q_bv_diss e` of Butler–Volmer surface overpotential heat.

##### S29.18 (`#58/211`). `cmpe_echem_branch_work_identity` (Line `14136`)
```lean
theorem cmpe_echem_branch_work_identity {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : Multiphysics14NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
```
- **Verified Specification & Physical Meaning**: Exact local Randles–Nernst–Helmholtz–Butler–Volmer electrochemical branch work decomposition: electrical work absorbed by electrochemical branch `e` splits identically into reversible Nernst intercalation chemical energy + reversible Helmholtz double-layer energy + irreversible Butler–Volmer surface overpotential dissipation + irreversible ionic electrolyte Ohmic heat.

##### S29.19 (`#59/211`). `cmpe_echem_subsystem_balance` (Line `14182`)
```lean
theorem cmpe_echem_subsystem_balance {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : Multiphysics14NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) :
```
- **Verified Specification & Physical Meaning**: Network electrochemical subsystem sum identity across all `E` edges.

##### S29.20 (`#60/211`). `cmpe_total_diss_eq` (Line `14197`)
```lean
theorem cmpe_total_diss_eq {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : Multiphysics14NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) :
```
- **Verified Specification & Physical Meaning**: Exact aggregation of local thermal node heat sources `∑_e Q_total_diss(e)` into all 10 global irreversible internal dissipation channels `cmpeTotalIrrevDiss S`.

##### S29.21 (`#61/211`). `cmpe_elec_diss_node_nonneg` (Line `14255`)
```lean
theorem cmpe_elec_diss_node_nonneg {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : Multiphysics14NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
```
- **Verified Specification & Physical Meaning**: Pointwise non-negativity `0 ≤ Q_elec_diss e` of the 6 classical electronic/magnetic channels.

##### S29.22 (`#62/211`). `cmpe_total_diss_node_nonneg` (Line `14294`)
```lean
theorem cmpe_total_diss_node_nonneg {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : Multiphysics14NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
```
- **Verified Specification & Physical Meaning**: Pointwise non-negativity `0 ≤ Q_total_diss e` across ALL 10 local irreversible internal dissipation channels at every coupled thermal node `e`.

##### S29.23 (`#63/211`). `cmpe_electro_quantum_echem_subsystem_balance` (Line `14327`)
```lean
theorem cmpe_electro_quantum_echem_subsystem_balance {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : Multiphysics14NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) :
```
- **Verified Specification & Physical Meaning**: **Electro-Quantum-Electrochemical-Radiative Network Subsystem Balance**: Derived strictly from `emergent_faraday_tellegen` (`divergence G i_bar = 0`), Fubini 2-port transformer and 3-pin MOSFET projections, AC/DC Josephson discrete-gradient laws, Lorentz motional back-EMF, MEMS/electrostrictive dielectric discrete gradient, IEEE direct piezoelectric polarization current, Nernst-Helmholtz-Butler–Volmer electrochemical work decomposition, and 2D Maxwell–Yee Poynting balance.

##### S29.24 (`#64/211`). `cmpe_mechanical_subsystem_balance` (Line `14606`)
```lean
theorem cmpe_mechanical_subsystem_balance {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : Multiphysics14NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) :
```
- **Verified Specification & Physical Meaning**: **Mechanical Translational/Rotational Subsystem Balance (`cmpe_mechanical_subsystem_balance`)**: `(E_Mech_1 - E_Mech_0) + Q_Viscous = (W_MechExt + W_Lorentz) - W_Maxwell`.

##### S29.25 (`#65/211`). `cmpe_piezo_acoustic_subsystem_balance` (Line `14646`)
```lean
theorem cmpe_piezo_acoustic_subsystem_balance {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : Multiphysics14NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) :
```
- **Verified Specification & Physical Meaning**: **Piezoelectric & Electrostrictive Continuum Acoustic Modal Subsystem Balance (`cmpe_piezo_acoustic_subsystem_balance`)**: `(E_PiezoAc_1 - E_PiezoAc_0) + Q_PiezoAcDiss = (W_AcousticExt + W_Piezo) - W_Electrostrict`.

##### S29.26 (`#66/211`). `cmpe_thermal_calorimetry_balance` (Line `14688`)
```lean
theorem cmpe_thermal_calorimetry_balance {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : Multiphysics14NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) :
```
- **Verified Specification & Physical Meaning**: **Thermal Subsystem Calorimetry-Fourier Balance (`cmpe_thermal_calorimetry_balance`)**: Summing the local calorimetry-Fourier balances across all `E` coupled thermal nodes yields `((U_Thermal_1 - U_Thermal_0) - Q_Magnetocaloric) + Q_AmbientSink = Q_TotalIrrevDiss` across all 10 irreversible internal dissipation channels.

##### S29.27 (`#67/211`). `multiphysics14_first_law_conservation` (Line `14723`)
```lean
theorem multiphysics14_first_law_conservation {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : Multiphysics14NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) :
```
- **Verified Specification & Physical Meaning**: **Theorem 29.1 (`multiphysics14_first_law_conservation`)**: From raw KCL (`emergent_faraday_tellegen`), branch/Josephson/Lorentz/MEMS/piezoelectric/ electrostrictive/Nernst/Helmholtz discrete-gradient laws, Newton mechanical & continuum acoustic modal balances, Randles–Butler–Volmer electrochemical kinetics, 2D Maxwell–Yee discrete Poynting balance, and local calorimetry-Fourier balances ALONE (ZERO postulated global energy laws!), ALL internal cross-domain couplings: - Lorentz motional power `± K_BL * i * u_mech`, - Maxwell electrostatic gap actuator work `± f_maxwell * u_mech`, - Direct/converse piezoelectric transduction power `± K_piezo * v * u_piezo`, - Electrostrictive dielectric stress work `± f_electrostrict * u_piezo`, - Curie magnetocaloric spin-lattice exchange `± q_mc`, and - ALL 10 irreversible internal dissipation channels (ThermoResistor, Shockley diode, Barkhausen, Bertotti, 3-pin MOSFET, memristor, Josephson quasiparticle, mechanical viscous, piezoelectric acoustic damping, and Butler–Volmer overpotential + electrolyte Ohmic heat) transferring into coupled thermal nodes cancel **identically**, yielding exact universal First-Law conservation across all 14 physical domains for EVERY time step `dt`: `(E_EM_1 + E_JJ_1 + E_Mech_1 + E_PiezoAc_1 + E_ChemDL_1 + U_Thermal_1) - (E_EM_0 + E_JJ_0 + E_Mech_0 + E_PiezoAc_0 + E_ChemDL_0 + U_Thermal_0) + Q_AmbientSink + Q_Rad2D = W_ElecSource + W_MechExt + W_AcousticExt`!

##### S29.28 (`#68/211`). `multiphysics14_isolated_adiabatic_invariance` (Line `14825`)
```lean
theorem multiphysics14_isolated_adiabatic_invariance {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : Multiphysics14NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
```
- **Verified Specification & Physical Meaning**: **Theorem 29.2 (`multiphysics14_isolated_adiabatic_invariance`)**: In an isolated adiabatic 14-domain network (`i_src = 0`, `F_mech_ext = 0`, `F_ac_ext = 0`, and `G_th = 0`): 1. Exact radiative balance holds: `E_Total_1 + Q_Rad2D = E_Total_0`, 2. Since `0 ≤ Q_Rad2D`, total 14-domain internal energy is unconditionally non-increasing (`E_Total_1 ≤ E_Total_0`), and 3. In a closed electromagnetic cavity (`Q_rad2d = 0`), total 14-domain internal energy is **strictly invariant** (`E_Total_1 = E_Total_0`)!

##### S29.29 (`#69/211`). `multiphysics14_closed_cavity_exact_invariance` (Line `14935`)
```lean
theorem multiphysics14_closed_cavity_exact_invariance {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : Multiphysics14NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
```
- **Verified Specification & Physical Meaning**: Standalone closed-cavity (`Q_rad2d = 0`) adiabatic energy invariance corollary across all 14 physical domains.

##### S29.30 (`#70/211`). `multiphysics14_clausius_entropy_decomposition` (Line `14964`)
```lean
theorem multiphysics14_clausius_entropy_decomposition
    {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : Multiphysics14NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
```
- **Verified Specification & Physical Meaning**: Exact Clausius–Fourier universe entropy production decomposition across all 10 internal irreversible dissipation channels + Fourier bath conduction at every thermal node `e`: decomposes `cmpeUniverseEntropyProd S` identically into electrical (`Q_elec_diss / T_ln`, uniting ThermoResistor, Shockley diode, Barkhausen, Bertotti, 3-pin MOSFET, and memristor), quantum Josephson quasiparticle, mechanical viscous dashpot, piezoelectric acoustic damping, Butler–Volmer electrochemical overpotential + electrolyte Ohmic, and Fourier thermal-bath conduction entropy production.

##### S29.31 (`#71/211`). `multiphysics14_clausius_second_law` (Line `15010`)
```lean
theorem multiphysics14_clausius_second_law
    {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : Multiphysics14NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
```
- **Verified Specification & Physical Meaning**: **Theorem 29.3a (`multiphysics14_clausius_second_law`)**: Across ALL coupled 14-domain thermal nodes (for arbitrary Curie magnetocaloric exchange `q_mc e`, as well as `q_mc e = 0`, at `0 < T_ln e` and `0 < T_amb`): 1. Total universe Clausius entropy production across all 10 irreversible internal dissipation channels (electrical ThermoResistor, Shockley diode, Barkhausen, Bertotti, 3-pin MOSFET, memristor, Josephson quasiparticle, mechanical viscous, **piezoelectric acoustic damping**, **Butler–Volmer electrochemical overpotential** + electrolyte Ohmic) and **Fourier bath conduction** is unconditionally non-negative (`0 ≤ σ_univ`), 2. When `∀ e, q_mc e = 0`, `0 ≤ ∑_e ((C_th(e) * (T1(e) - T0(e))) / T_ln(e) + (dt * G_th(e) * (T_ln(e) - T_amb)) / T_amb)`, 3. Whenever ANY channel on any branch `e0 : Fin E` is active — electrical/diode/Barkhausen/ Bertotti/MOSFET/memristor (`0 < Q_elec_diss e0`), Josephson quasiparticle (`0 < dt ∧ 0 < G_jj_qp e0 ∧ coboundary G phi_mid e0 ≠ 0`), mechanical viscous (`0 < dt ∧ 0 < b_visc e0 ∧ u_mech_bar e0 ≠ 0`), piezoelectric acoustic damping (`0 < dt ∧ 0 < b_piezo_ac e0 ∧ u_piezo_bar e0 ≠ 0`), Butler–Volmer electrochemical overpotential (`0 < q_bv_diss e0`), ionic electrolyte Ohmic (`0 < dt ∧ 0 < R_elyte e0 ∧ iEchem_bar e0 ≠ 0`), or Fourier bath conduction (`0 < dt ∧ 0 < G_th e0 ∧ T_ln e0 ≠ T_amb`) — total universe Clausius entropy production is **strictly positive** (`0 < σ_univ`)!

##### S29.32 (`#72/211`). `multiphysics14_gouy_stodola_availability_decay` (Line `15230`)
```lean
theorem multiphysics14_gouy_stodola_availability_decay
    {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : Multiphysics14NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
```
- **Verified Specification & Physical Meaning**: **Theorem 29.3b (`multiphysics14_gouy_stodola_availability_decay`)**: Unifying Theorem 29.1 (`multiphysics14_first_law_conservation`) and Theorem 29.3a (`multiphysics14_clausius_second_law`) at any positive node and bath temperatures `0 < T_ln e`, `0 < T_amb` proves the exact Gouy–Stodola exergy / Helmholtz-Gibbs free-availability dissipation bound across all 14 physical domains: in any unforced network (`i_src = 0`, `F_mech_ext = 0`, `F_ac_ext = 0`), `((E_EM_1 + E_JJ_1 + E_Mech_1 + E_PiezoAc_1 + E_ChemDL_1 + U_Thermal_1) - (E_EM_0 + E_JJ_0 + E_Mech_0 + E_PiezoAc_0 + E_ChemDL_0 + U_Thermal_0)) - T_amb * ΔS_Internal ≤ 0`!

### Module S30: Optoelectronic Photodiodes, Photovoltaic Solar Cells, Würfel Electroluminescent LEDs, & Galvanically Isolated Optocouplers (Zero Thermodynamic Postulates) (Lines `15339–16710`)

![Photovoltaic, Optoelectronic & Thermoelectric Energy Conversion](../../graphics/fig_09_thermoelectric_photonic_carnot.jpg)

- **Scope**: `33` machine-verified theorems and `14` structures/definitions.
- **Physical & Mathematical Synthesis**: Module S30 formalizes optoelectronic energy conversion—photodiodes, solar photovoltaic (`PV`) harvesters, Würfel chemical-potential electroluminescent LEDs, and galvanically isolated two-port LED-to-photodiode optocouplers—without assuming thermodynamic Second-Law or Shockley–Queisser axioms. Starting from operational Einstein photon-absorption current `I_ph = q_e * eta_IQE * N_dot_gamma` and bimolecular radiative (`i_rad`) + Shockley–Read–Hall/Auger non-radiative (`i_nr`) quasi-Fermi recombination (`OptoExpLaw` with constructive rational witness `optoPiecewiseExp`), it proves exact Würfel electroluminescence partitioning `P_LED(v_j) + P_rec_heat(v_j) = v_j * (i_rad(v_j) + i_nr(v_j))`, discrete p-n depletion-capacitance First-Law step conservation (`Theorem 30.3`), fourth-quadrant PV power harvesting & open-circuit voltage `V_oc` uniqueness/illumination monotonicity (`Theorems 30.4a–b`), completing-the-square maximum-power-point (`MPP`) chord optimality `4 * P_chord(V) <= V_oc * I_sc` at `V_MPP = V_oc / 2` (`Theorem 30.4c`), unidirectional galvanic common-mode rejection (`V_cm1 != V_cm2`) and optical-link passivity in optocouplers (`Theorems 30.5a–b`), and isothermal Clausius entropy positivity reaching `dS_opto = 0` in the 100%-EQE reversible radiative limit (`Theorems 30.6a–b`, synchronized with Python `Test 32` and Web `Preset 29`).

#### Structures & Constitutive Definitions in Module S30 (`14` Declarations)

| Line | Kind | Identifier | Role / Mathematical Definition |
| :--- | :--- | :--- | :--- |
| `L15350` | `def` | `einsteinPhotocurrent` | Operational Einstein photoelectric photon-absorption current law: `I_ph = q_e * eta_IQE * N_dot_gamma`, where `q_e ≥ 0` is elementary carrier charge, `eta_IQE` (`0 ≤ eta_IQE ≤ 1`) is... |
| `L15389` | `structure` | `OptoExpLaw` | Algebraic positive-monotone optoelectronic quasi-Fermi activation exponential law over any `OrderedField F` (zero calculus, zero transcendental axioms, zero external imports): 1. The... |
| `L15398` | `def` | `optoPiecewiseExp` | Constructive Padé-(0,1)/(1,0) `C¹`-matched rational-linear activation map over any decidable `OrderedField F` (including `ℚ`, zero `Classical.choice`): `optoPiecewiseExp x = 1 / (1 -... |
| `L15419` | `def` | `optoPiecewiseExpWitness` | Concrete non-vacuous constructive rational-linear witness for `OptoExpLaw F` over any decidable `OrderedField F` (zero `Classical.choice`, zero custom axioms). |
| `L15429` | `def` | `optoRadCurrent` | Radiative bimolecular band-to-band recombination current law: `i_rad(v_j) = I_s_rad * (expO(v_j * inv_Vt_rad) - 1)`, where `I_s_rad ≥ 0` is the dark blackbody radiative saturation cu... |
| `L15436` | `def` | `optoNonRadCurrent` | Non-radiative Shockley–Read–Hall (trap-assisted) / Auger recombination current law: `i_nr(v_j) = I_s_nr * (expO(v_j * inv_Vt_nr) - 1)`, where `I_s_nr ≥ 0` is the non-radiative dark s... |
| `L15532` | `def` | `wurfelLEDPower` | Würfel chemical-potential electroluminescence emitted LED optical free-energy power: under forward injection (`0 < v_j`, positive photon chemical potential `μ_γ = e v_j > 0`), escape... |
| `L15539` | `def` | `wurfelRecHeat` | Lattice phonon recombination heat generation rate: total quasi-Fermi recombination dissipation `v_j * (i_rad(v_j) + i_nr(v_j))` minus escaped Würfel electroluminescent optical free-e... |
| `L16022` | `def` | `optoDarkCurrent` | Total dark p-n junction current `i_dark(v_j) = G_sh * v_j + i_rad(v_j) + i_nr(v_j)`. |
| `L16171` | `def` | `optoChordPower` | Linear / chord photovoltaic I-V power envelope connecting short-circuit `(0, I_sc)` and open-circuit `(V_oc, 0)`: `P_chord(V) = V * (I_sc * (V_oc - V) / V_oc)`. |
| `L16317` | `def` | `optocouplerPhotocurrent` | Optocoupler galvanically isolated optical link photocurrent: `I_ph_PD = ctr * max(0, i_rad_LED(v_j_LED))`, where `ctr ≥ 0` is the optical current transfer ratio (`eta_EQE_LED * eta_o... |
| `L16323` | `def` | `optocouplerLEDPortCurrent` | Port-1 (LED emitter) terminal current as a two-port constitutive map of both port states `(v_LED0, v_LED1, v_LED_bar)` and `(v_PD0, v_PD1, v_PD_bar)` (`I_ph_LED = 0`). |
| `L16330` | `def` | `optocouplerPDPortCurrent` | Port-2 (Photodiode detector) terminal current as a two-port constitutive map of both port states. |
| `L16550` | `def` | `optoClausiusEntropy` | Isothermal optoelectronic internal lattice Clausius entropy production per step: `dS_opto = dt * (R_s * sq i_term_bar + G_sh * sq v_j_bar + P_rec_heat(v_j_bar)) / T_cell`. |

#### Complete Verified Theorems in Module S30 (`33 / 33` Theorems)

##### S30.1 (`#73/211`). `opto_einstein_photocurrent_nonneg` (Line `15355`)
```lean
theorem opto_einstein_photocurrent_nonneg
    {q_e eta_IQE N_dot_gamma : F}
    (hq : (0 : F) ≤ q_e) (heta : (0 : F) ≤ eta_IQE) (hN : (0 : F) ≤ N_dot_gamma) :
    (0 : F) ≤ einsteinPhotocurrent q_e eta_IQE N_dot_gamma :=
```
- **Verified Specification & Physical Meaning**: Operational Einstein photocurrent non-negativity: `0 ≤ q_e`, `0 ≤ eta_IQE`, `0 ≤ N_dot_gamma` implies `0 ≤ einsteinPhotocurrent q_e eta_IQE N_dot_gamma`.

##### S30.2 (`#74/211`). `opto_einstein_photocurrent_pos_and_quantum_bound` (Line `15364`)
```lean
theorem opto_einstein_photocurrent_pos_and_quantum_bound
    {q_e eta_IQE N_dot_gamma : F}
    (hq : (0 : F) < q_e) (heta_pos : (0 : F) < eta_IQE) (heta_le1 : eta_IQE ≤ 1)
    (hN : (0 : F) < N_dot_gamma) :
    (0 : F) < einsteinPhotocurrent q_e eta_IQE N_dot_gamma ∧
    einsteinPhotocurrent q_e eta_IQE N_dot_gamma ≤ q_e * N_dot_gamma
```
- **Verified Specification & Physical Meaning**: Operational Einstein photocurrent strict positivity under non-zero illumination and collection: `0 < q_e`, `0 < eta_IQE`, `0 < N_dot_gamma` implies `0 < I_ph` and quantum bound `I_ph ≤ q_e * N_dot_gamma` whenever `eta_IQE ≤ 1`.

##### S30.3 (`#75/211`). `opto_piecewise_exp_zero` (Line `15402`)
```lean
theorem opto_piecewise_exp_zero [DecidableRel (fun a b : F => a < b)] :
    optoPiecewiseExp (0 : F) = 1 :=
```
- **Verified Specification & Physical Meaning**: `optoPiecewiseExp 0 = 1`.

##### S30.4 (`#76/211`). `opto_piecewise_exp_pos` (Line `15407`)
```lean
theorem opto_piecewise_exp_pos [DecidableRel (fun a b : F => a < b)] (x : F) :
    (0 : F) < optoPiecewiseExp x :=
```
- **Verified Specification & Physical Meaning**: `0 < optoPiecewiseExp x` for every `x : F`.

##### S30.5 (`#77/211`). `opto_piecewise_exp_strict_mono` (Line `15412`)
```lean
theorem opto_piecewise_exp_strict_mono [DecidableRel (fun a b : F => a < b)]
    (x y : F) (hxy : x < y) :
    optoPiecewiseExp x < optoPiecewiseExp y :=
```
- **Verified Specification & Physical Meaning**: Strict monotonicity `x < y → optoPiecewiseExp x < optoPiecewiseExp y` across `(-∞, ∞)`.

##### S30.6 (`#78/211`). `opto_exp_is_boltzmann` (Line `15440`)
```lean
theorem opto_exp_is_boltzmann (E : OptoExpLaw F) : BoltzmannExpLaw E.expO :=
  ⟨E.exp_zero, E.exp_strict_mono⟩

```
- **Verified Specification & Physical Meaning**: Every `OptoExpLaw` induces a `BoltzmannExpLaw` from Module 8.

##### S30.7 (`#79/211`). `opto_recomb_zero_bias` (Line `15445`)
```lean
theorem opto_recomb_zero_bias (E : OptoExpLaw F)
    (I_s_rad inv_Vt_rad I_s_nr inv_Vt_nr : F) :
    optoRadCurrent E I_s_rad inv_Vt_rad 0 = 0 ∧
    optoNonRadCurrent E I_s_nr inv_Vt_nr 0 = 0
```
- **Verified Specification & Physical Meaning**: At zero junction bias (`v_j = 0`), radiative and non-radiative recombination balance thermal generation identically: `i_rad(0) = 0` and `i_nr(0) = 0`.

##### S30.8 (`#80/211`). `opto_rad_is_drift_diffusion` (Line `15456`)
```lean
theorem opto_rad_is_drift_diffusion (E : OptoExpLaw F)
    {I_s_rad inv_Vt_rad : F}
    (hIs : (0 : F) < I_s_rad) (hVt : (0 : F) < inv_Vt_rad) :
    IsDriftDiffusionDiode (optoRadCurrent E I_s_rad inv_Vt_rad) :=
```
- **Verified Specification & Physical Meaning**: For `0 < I_s` and `0 < inv_Vt`, `optoRadCurrent E I_s inv_Vt` satisfies `IsDriftDiffusionDiode`.

##### S30.9 (`#81/211`). `opto_nr_is_drift_diffusion` (Line `15464`)
```lean
theorem opto_nr_is_drift_diffusion (E : OptoExpLaw F)
    {I_s_nr inv_Vt_nr : F}
    (hIs : (0 : F) < I_s_nr) (hVt : (0 : F) < inv_Vt_nr) :
    IsDriftDiffusionDiode (optoNonRadCurrent E I_s_nr inv_Vt_nr) :=
```
- **Verified Specification & Physical Meaning**: For `0 < I_s_nr` and `0 < inv_Vt_nr`, `optoNonRadCurrent E I_s_nr inv_Vt_nr` satisfies `IsDriftDiffusionDiode`.

##### S30.10 (`#82/211`). `opto_recomb_reverse_saturation_bound` (Line `15472`)
```lean
theorem opto_recomb_reverse_saturation_bound (E : OptoExpLaw F)
    {I_s inv_Vt : F} (hIs : (0 : F) < I_s) (v_j : F) :
    -I_s < optoRadCurrent E I_s inv_Vt v_j
```
- **Verified Specification & Physical Meaning**: Reverse-bias dark-saturation floor: because `0 < expO(v_j * inv_Vt)` globally, radiative/non-radiative reverse leakage current never exceeds `-I_s` in magnitude (`-I_s < i_rad(v_j)` whenever `0 < I_s`).

##### S30.11 (`#83/211`). `opto_recomb_passivity_strict_pos` (Line `15493`)
```lean
theorem opto_recomb_passivity_strict_pos (E : OptoExpLaw F)
    {I_s inv_Vt v_j : F}
    (hIs : (0 : F) < I_s) (hVt : (0 : F) < inv_Vt) (hv : v_j ≠ 0) :
    (0 : F) < v_j * optoRadCurrent E I_s inv_Vt v_j ∧
    (0 : F) < v_j * optoNonRadCurrent E I_s inv_Vt v_j :=
```
- **Verified Specification & Physical Meaning**: **Theorem 30.1a (`opto_recomb_passivity_strict_pos`)**: Strict Operational Radiative & Non-Radiative Recombination Passivity (ZERO assumed Second Law): Whenever `0 < I_s`, `0 < inv_Vt`, and `v_j ≠ 0`, both radiative and non-radiative recombination strictly consume positive quasi-Fermi electrical power: `0 < v_j * optoRadCurrent E I_s inv_Vt v_j` and `0 < v_j * optoNonRadCurrent E I_s inv_Vt v_j`.

##### S30.12 (`#84/211`). `opto_recomb_passivity_nonneg` (Line `15507`)
```lean
theorem opto_recomb_passivity_nonneg (E : OptoExpLaw F)
    {I_s_rad inv_Vt_rad I_s_nr inv_Vt_nr : F}
    (hIs_rad : (0 : F) ≤ I_s_rad) (hVt_rad : (0 : F) < inv_Vt_rad)
    (hIs_nr : (0 : F) ≤ I_s_nr) (hVt_nr : (0 : F) < inv_Vt_nr)
    (v_j : F) :
    (0 : F) ≤ v_j * optoRadCurrent E I_s_rad inv_Vt_rad v_j ∧
    (0 : F) ≤ v_j * optoNonRadCurrent E I_s_nr inv_Vt_nr v_j
```
- **Verified Specification & Physical Meaning**: **Theorem 30.1b (`opto_recomb_passivity_nonneg`)**: Unconditional Radiative & Non-Radiative Recombination Passivity across `0 ≤ I_s_rad`, `0 ≤ I_s_nr` (covering both active dark saturation `I_s > 0` and the ideal Shockley–Queisser `I_s_nr = 0` limit): for all junction biases `v_j : F`, `0 ≤ v_j * optoRadCurrent E I_s_rad inv_Vt_rad v_j` and `0 ≤ v_j * optoNonRadCurrent E I_s_nr inv_Vt_nr v_j`.

##### S30.13 (`#85/211`). `wurfel_electroluminescence_partition` (Line `15546`)
```lean
theorem wurfel_electroluminescence_partition [DecidableRel (fun a b : F => a < b)]
    (eta_EQE : F) (i_rad i_nr : F → F) (v_j : F) :
    wurfelLEDPower eta_EQE i_rad v_j + wurfelRecHeat eta_EQE i_rad i_nr v_j =
      v_j * (i_rad v_j + i_nr v_j)
```
- **Verified Specification & Physical Meaning**: **Theorem 30.2a (`wurfel_electroluminescence_partition`)**: Exact Würfel Electroluminescence & Lattice-Phonon Partition Identity: for all `v_j : F`, `P_LED(v_j) + P_rec_heat(v_j) = v_j * (i_rad(v_j) + i_nr(v_j))`.

##### S30.14 (`#86/211`). `wurfel_led_power_nonneg_of_passive` (Line `15554`)
```lean
theorem wurfel_led_power_nonneg_of_passive [DecidableRel (fun a b : F => a < b)]
    {eta_EQE v_j : F} {i_rad : F → F}
    (heta_nn : (0 : F) ≤ eta_EQE) (hrad_nn : (0 : F) ≤ v_j * i_rad v_j) :
    (0 : F) ≤ wurfelLEDPower eta_EQE i_rad v_j
```
- **Verified Specification & Physical Meaning**: General Würfel emitted optical power non-negativity (`0 ≤ eta_EQE` and `0 ≤ v_j * i_rad v_j`).

##### S30.15 (`#87/211`). `wurfel_led_power_strict_pos_forward` (Line `15567`)
```lean
theorem wurfel_led_power_strict_pos_forward [DecidableRel (fun a b : F => a < b)]
    {eta_EQE v_j : F} {i_rad : F → F}
    (heta_pos : (0 : F) < eta_EQE) (hrad : IsDriftDiffusionDiode i_rad)
    (hv_pos : (0 : F) < v_j) :
    (0 : F) < wurfelLEDPower eta_EQE i_rad v_j
```
- **Verified Specification & Physical Meaning**: Strict forward-bias LED optical emission positivity: when `0 < eta_EQE`, `0 < v_j`, and `i_rad` is a drift-diffusion radiative diode, `0 < wurfelLEDPower eta_EQE i_rad v_j`.

##### S30.16 (`#88/211`). `wurfel_rec_heat_nonneg_of_passive` (Line `15579`)
```lean
theorem wurfel_rec_heat_nonneg_of_passive [DecidableRel (fun a b : F => a < b)]
    {eta_EQE v_j : F} {i_rad i_nr : F → F}
    (heta_le1 : eta_EQE ≤ 1)
    (hrad_nn : (0 : F) ≤ v_j * i_rad v_j)
    (hnr_nn : (0 : F) ≤ v_j * i_nr v_j) :
    (0 : F) ≤ wurfelRecHeat eta_EQE i_rad i_nr v_j
```
- **Verified Specification & Physical Meaning**: General Würfel lattice recombination heat non-negativity: for `eta_EQE ≤ 1`, `0 ≤ v_j * i_rad v_j`, and `0 ≤ v_j * i_nr v_j`, `0 ≤ wurfelRecHeat eta_EQE i_rad i_nr v_j` across ALL forward and reverse biases `v_j : F`.

##### S30.17 (`#89/211`). `wurfel_electroluminescence_split_bounds` (Line `15616`)
```lean
theorem wurfel_electroluminescence_split_bounds [DecidableRel (fun a b : F => a < b)]
    (E : OptoExpLaw F)
    {eta_EQE I_s_rad inv_Vt_rad I_s_nr inv_Vt_nr : F}
    (heta_nn : (0 : F) ≤ eta_EQE) (heta_le1 : eta_EQE ≤ 1)
    (hIs_rad : (0 : F) ≤ I_s_rad) (hVt_rad : (0 : F) < inv_Vt_rad)
    (hIs_nr : (0 : F) ≤ I_s_nr) (hVt_nr : (0 : F) < inv_Vt_nr)
    (v_j : F) :
    let i_rad := optoRadCurrent E I_s_rad inv_Vt_rad
```
- **Verified Specification & Physical Meaning**: **Theorem 30.2b (`wurfel_electroluminescence_split_bounds`)**: Complete Würfel Chemical-Potential Electroluminescence Positivity & Partition Theorem: For `0 ≤ eta_EQE ≤ 1`, `0 ≤ I_s_rad`, `0 < inv_Vt_rad`, `0 ≤ I_s_nr`, `0 < inv_Vt_nr`, and all junction voltages `v_j : F`: 1. `0 ≤ P_LED(v_j)`, 2. `0 ≤ P_rec_heat(v_j)`, 3. `P_LED(v_j) + P_rec_heat(v_j) = v_j * (i_rad(v_j) + i_nr(v_j))`.

##### S30.18 (`#90/211`). `opto_half_mul_eq_div_two` (Line `15635`)
```lean
theorem opto_half_mul_eq_div_two (C x : F) :
    ((1 : F) / 2) * C * x = (C * x) / 2
```
- **Verified Specification & Physical Meaning**: Helper: `((1 / 2) * C) * x = (C * x) / 2` over any `OrderedField F`.

##### S30.19 (`#91/211`). `opto_pn_step_energy_conservation` (Line `15655`)
```lean
theorem opto_pn_step_energy_conservation [DecidableRel (fun a b : F => a < b)]
    {dt C_j G_sh R_s eta_EQE I_ph v_j0 v_j1 v_j_bar v_term_bar i_term_bar : F}
    {i_rad i_nr : F → F}
    (h_dt_ne : dt ≠ 0)
    (h_vj_bar : v_j_bar = (v_j0 + v_j1) / 2)
    (h_vterm : v_term_bar = v_j_bar + R_s * i_term_bar)
    (h_iterm : i_term_bar =
      C_j * (v_j1 - v_j0) / dt + G_sh * v_j_bar + i_rad v_j_bar + i_nr v_j_bar - I_ph) :
    dt * v_term_bar * i_term_bar =
      (((1 : F) / 2) * C_j * sq v_j1 - ((1 : F) / 2) * C_j * sq v_j0) +
        dt * (R_s * sq i_term_bar + G_sh * sq v_j_bar) +
        dt * wurfelRecHeat eta_EQE i_rad i_nr v_j_bar +
        dt * wurfelLEDPower eta_EQE i_rad v_j_bar -
        dt * (v_j_bar * I_ph)
```
- **Verified Specification & Physical Meaning**: **Theorem 30.3 (`opto_pn_step_energy_conservation`)**: Discrete First-Law Optoelectronic p-n Junction Step Energy Identity (ZERO assumed energy conservation, Hamiltonian, or thermodynamic postulates!): From series-resistance KVL `v_term_bar = v_j_bar + R_s * i_term_bar`, midpoint junction bias `v_j_bar = (v_j0 + v_j1) / 2`, and carrier continuity across depletion capacitance `C_j`, shunt conductance `G_sh`, radiative & non-radiative recombination `i_rad`, `i_nr`, and Einstein photocurrent `I_ph` (`dt ≠ 0`): `i_term_bar = C_j * (v_j1 - v_j0) / dt + G_sh * v_j_bar + i_rad v_j_bar + i_nr v_j_bar - I_ph`, terminal electrical work decomposes identically into stored depletion-layer electrostatic energy change, series + shunt Ohmic Joule heat, lattice recombination heat, emitted LED optical free-energy work, minus photovoltaic carrier generation work: `dt * v_term_bar * i_term_bar = ((1/2) * C_j * sq v_j1 - (1/2) * C_j * sq v_j0) + dt * (R_s * sq i_term_bar + G_sh * sq v_j_bar) + dt * P_rec_heat(v_j_bar) + dt * P_LED(v_j_bar) - dt * (v_j_bar * I_ph)`!

##### S30.20 (`#92/211`). `opto_dark_open_circuit_decay` (Line `15757`)
```lean
theorem opto_dark_open_circuit_decay [DecidableRel (fun a b : F => a < b)]
    (E : OptoExpLaw F)
    {dt C_j G_sh R_s eta_EQE I_s_rad inv_Vt_rad I_s_nr inv_Vt_nr
     v_j0 v_j1 v_j_bar v_term_bar i_term_bar : F}
    (h_dt_pos : (0 : F) < dt) (hGsh : (0 : F) ≤ G_sh)
    (heta_nn : (0 : F) ≤ eta_EQE) (heta_le1 : eta_EQE ≤ 1)
    (hIs_rad : (0 : F) ≤ I_s_rad) (hVt_rad : (0 : F) < inv_Vt_rad)
    (hIs_nr : (0 : F) ≤ I_s_nr) (hVt_nr : (0 : F) < inv_Vt_nr)
    (h_vj_bar : v_j_bar = (v_j0 + v_j1) / 2)
    (h_vterm : v_term_bar = v_j_bar + R_s * i_term_bar)
    (h_iterm : i_term_bar =
      C_j * (v_j1 - v_j0) / dt + G_sh * v_j_bar +
        optoRadCurrent E I_s_rad inv_Vt_rad v_j_bar +
        optoNonRadCurrent E I_s_nr inv_Vt_nr v_j_bar - 0)
    (h_oc : i_term_bar = 0) :
    (((1 : F) / 2) * C_j * sq v_j0 - ((1 : F) / 2) * C_j * sq v_j1 =
       dt * (G_sh * sq v_j_bar +
             wurfelRecHeat eta_EQE (optoRadCurrent E I_s_rad inv_Vt_rad)
               (optoNonRadCurrent E I_s_nr inv_Vt_nr) v_j_bar +
             wurfelLEDPower eta_EQE (optoRadCurrent E I_s_rad inv_Vt_rad) v_j_bar)) ∧
    (((1 : F) / 2) * C_j * sq v_j1 ≤ ((1 : F) / 2) * C_j * sq v_j0)
```
- **Verified Specification & Physical Meaning**: Dark Open-Circuit Depletion-Capacitance Self-Discharge (`I_ph = 0`, `i_term_bar = 0`, `0 < dt`): An unilluminated open-circuit p-n junction relaxing via shunt leakage, radiative emission, and non-radiative recombination monotonically discharges its stored depletion electrostatic energy: `((1/2) * C_j * sq v_j0 - (1/2) * C_j * sq v_j1) = dt * (G_sh * sq v_j_bar + P_rec_heat(v_j_bar) + P_LED(v_j_bar)) ≥ 0`.

##### S30.21 (`#93/211`). `opto_pv_quadrant_harvesting_and_sq_bounds` (Line `15838`)
```lean
theorem opto_pv_quadrant_harvesting_and_sq_bounds [DecidableRel (fun a b : F => a < b)]
    {dt C_j G_sh R_s eta_EQE I_ph V_gamma v_j0 v_j1 v_j_bar v_term_bar i_term_bar : F}
    {i_rad i_nr : F → F}
    (h_dt_ne : dt ≠ 0)
    (h_ss : v_j1 = v_j0)
    (h_vj_bar : v_j_bar = (v_j0 + v_j1) / 2)
    (h_vterm : v_term_bar = v_j_bar + R_s * i_term_bar)
    (h_iterm : i_term_bar =
      C_j * (v_j1 - v_j0) / dt + G_sh * v_j_bar + i_rad v_j_bar + i_nr v_j_bar - I_ph)
    (hvj_pos : (0 : F) < v_j_bar)
    (h_pv_win : (i_rad v_j_bar + i_nr v_j_bar) + G_sh * v_j_bar < I_ph)
    (hRs_nn : (0 : F) ≤ R_s)
    (hRs_small : R_s * (I_ph - ((i_rad v_j_bar + i_nr v_j_bar) + G_sh * v_j_bar)) < v_j_bar)
    (hGsh_nn : (0 : F) ≤ G_sh)
    (hrad_nn : (0 : F) ≤ v_j_bar * i_rad v_j_bar)
    (hnr_nn : (0 : F) ≤ v_j_bar * i_nr v_j_bar) :
    let P_load := -v_term_bar * i_term_bar
```
- **Verified Specification & Physical Meaning**: **Theorem 30.4a (`opto_pv_quadrant_harvesting_and_sq_bounds`)**: Photovoltaic Fourth-Quadrant Energy Harvesting & Shockley–Queisser Fundamental Bounds (Steady State `v_j1 = v_j0`, ZERO assumed thermodynamic bounds!): In the photovoltaic operating window `0 < v_j_bar` and `i_rec + G_sh * v_j_bar < I_ph` (where `i_rec = i_rad v_j_bar + i_nr v_j_bar ≥ 0`) with `0 ≤ G_sh`, `0 ≤ R_s`, and series voltage drop smaller than junction photovoltage (`R_s * (I_ph - (i_rec + G_sh * v_j_bar)) < v_j_bar`): 1. Fourth-quadrant operation: `0 < v_term_bar` and `i_term_bar < 0`, so harvested electrical power delivered to an external load `-v_term_bar * i_term_bar` is **strictly positive** (`0 < -v_term_bar * i_term_bar`), 2. Exact steady-state PV energy balance: `(-v_term_bar * i_term_bar) + R_s * sq i_term_bar + G_sh * sq v_j_bar + wurfelRecHeat eta_EQE i_rad i_nr v_j_bar + wurfelLEDPower eta_EQE i_rad v_j_bar = v_j_bar * I_ph`, 3. Quasi-Fermi free-energy harvesting bound: `-v_term_bar * i_term_bar ≤ v_j_bar * I_ph`, 4. Shockley–Queisser photon-energy & hot-carrier thermalization bound (`v_j_bar ≤ V_gamma`, where `V_gamma = h ν / e` is incident photon energy per unit charge): hot-carrier thermalization deficit satisfies `0 ≤ (V_gamma - v_j_bar) * I_ph`, `(-v_term_bar * i_term_bar) + R_s * sq i_term_bar + G_sh * sq v_j_bar + wurfelRecHeat eta_EQE i_rad i_nr v_j_bar + wurfelLEDPower eta_EQE i_rad v_j_bar + (V_gamma - v_j_bar) * I_ph = V_gamma * I_ph`, and `-v_term_bar * i_term_bar ≤ V_gamma * I_ph`!

##### S30.22 (`#94/211`). `opto_dark_current_is_drift_diffusion` (Line `16027`)
```lean
theorem opto_dark_current_is_drift_diffusion (E : OptoExpLaw F)
    {G_sh I_s_rad inv_Vt_rad I_s_nr inv_Vt_nr : F}
    (hGsh : (0 : F) ≤ G_sh)
    (hIs_rad : (0 : F) < I_s_rad) (hVt_rad : (0 : F) < inv_Vt_rad)
    (hIs_nr : (0 : F) ≤ I_s_nr) (hVt_nr : (0 : F) < inv_Vt_nr) :
    IsDriftDiffusionDiode
      (optoDarkCurrent G_sh
        (optoRadCurrent E I_s_rad inv_Vt_rad)
        (optoNonRadCurrent E I_s_nr inv_Vt_nr))
```
- **Verified Specification & Physical Meaning**: Total dark current of an optoelectronic p-n diode with `0 ≤ G_sh`, `0 < I_s_rad`, `0 < inv_Vt_rad`, `0 ≤ I_s_nr`, `0 < inv_Vt_nr` satisfies `IsDriftDiffusionDiode`.

##### S30.23 (`#95/211`). `opto_voc_uniqueness_and_strict_mono` (Line `16094`)
```lean
theorem opto_voc_uniqueness_and_strict_mono
    {i_dark : F → F} (hd : IsDriftDiffusionDiode i_dark) :
    (∀ v_oc1 v_oc2 I_ph : F,
      i_dark v_oc1 = I_ph → i_dark v_oc2 = I_ph → v_oc1 = v_oc2) ∧
    (∀ v_oc I_ph : F,
      i_dark v_oc = I_ph → ((0 : F) < I_ph ↔ (0 : F) < v_oc)) ∧
    (∀ v_oc1 v_oc2 I_ph1 I_ph2 : F,
      i_dark v_oc1 = I_ph1 → i_dark v_oc2 = I_ph2 → I_ph1 < I_ph2 → v_oc1 < v_oc2)
```
- **Verified Specification & Physical Meaning**: **Theorem 30.4b (`opto_voc_uniqueness_and_strict_mono`)**: Photovoltaic Open-Circuit Voltage (`V_oc`) Uniqueness, Positivity, & Illumination Monotonicity: For any optoelectronic dark current `i_dark` satisfying `IsDriftDiffusionDiode i_dark` (in particular `optoDarkCurrent G_sh i_rad i_nr` via `opto_dark_current_is_drift_diffusion`), where open-circuit equilibrium (`i_term = 0`) is defined by `i_dark v_oc = I_ph`: 1. Uniqueness: `i_dark v_oc1 = I_ph → i_dark v_oc2 = I_ph → v_oc1 = v_oc2`, 2. Illumination positivity equivalence: `i_dark v_oc1 = I_ph → (0 < I_ph ↔ 0 < v_oc1)`, 3. Strict illumination monotonicity: `i_dark v_oc1 = I_ph1 → i_dark v_oc2 = I_ph2 → I_ph1 < I_ph2 → v_oc1 < v_oc2`!

##### S30.24 (`#96/211`). `opto_two_mul_two_eq_four` (Line `16141`)
```lean
theorem opto_two_mul_two_eq_four : (2 : F) * 2 = 4 := by
  show ((1 : F) + 1) * (1 + 1) = (1 + 1) + (1 + 1)
  rw [mul_add ((1 : F) + 1) 1 1, mul_one]

```
- **Verified Specification & Physical Meaning**: Helper: `(2 : F) * 2 = 4` in `OrderedField F`.

##### S30.25 (`#97/211`). `opto_sq_sub_add_four_mul` (Line `16146`)
```lean
theorem opto_sq_sub_add_four_mul (a b : F) :
    sq (a - b) + 4 * (a * b) = sq (a + b)
```
- **Verified Specification & Physical Meaning**: Helper: exact two-square polarization identity `sq (a - b) + 4 * (a * b) = sq (a + b)`.

##### S30.26 (`#98/211`). `opto_mpp_completing_square_identity` (Line `16176`)
```lean
theorem opto_mpp_completing_square_identity
    {V_oc : F} (hVoc_ne : V_oc ≠ 0) (I_sc V : F) :
    4 * optoChordPower V_oc I_sc V + (4 * I_sc / V_oc) * sq (V - V_oc / 2) =
      V_oc * I_sc
```
- **Verified Specification & Physical Meaning**: Exact completing-the-square identity for the photovoltaic chord power curve (`V_oc ≠ 0`): `4 * optoChordPower V_oc I_sc V + (4 * I_sc / V_oc) * sq (V - V_oc / 2) = V_oc * I_sc`.

##### S30.27 (`#99/211`). `opto_mpp_chord_optimality` (Line `16244`)
```lean
theorem opto_mpp_chord_optimality
    {V_oc I_sc : F} (hVoc : (0 : F) < V_oc) (hIsc : (0 : F) ≤ I_sc) :
    (4 * optoChordPower V_oc I_sc (V_oc / 2) = V_oc * I_sc) ∧
    (∀ V : F, 4 * optoChordPower V_oc I_sc V ≤ V_oc * I_sc) ∧
    (∀ V I_load : F,
      (0 : F) ≤ V → I_load ≤ I_sc * (V_oc - V) / V_oc →
        4 * (V * I_load) ≤ V_oc * I_sc) ∧
    ((0 : F) < I_sc →
      ∀ V : F, 4 * optoChordPower V_oc I_sc V = V_oc * I_sc ↔ V = V_oc / 2)
```
- **Verified Specification & Physical Meaning**: **Theorem 30.4c (`opto_mpp_chord_optimality`)**: Photovoltaic Maximum-Power-Point (MPP) Chord-Envelope Bound & Exact `V_MPP = V_oc / 2` Optimality: For `0 < V_oc` and `0 ≤ I_sc`: 1. Exact evaluation at `V_MPP = V_oc / 2`: `4 * optoChordPower V_oc I_sc (V_oc / 2) = V_oc * I_sc`, 2. Global quadratic MPP upper bound: for all `V : F`, `4 * optoChordPower V_oc I_sc V ≤ V_oc * I_sc`, 3. General chord-envelope bound: for any load point `(V, I_load)` with `0 ≤ V` and `I_load ≤ I_sc * (V_oc - V) / V_oc`, harvested load power `P_load = V * I_load` satisfies `4 * P_load ≤ V_oc * I_sc`, 4. Strict uniqueness of the MPP when `0 < I_sc`: `4 * optoChordPower V_oc I_sc V = V_oc * I_sc ↔ V = V_oc / 2`!

##### S30.28 (`#100/211`). `optocoupler_unidirectional_isolation` (Line `16346`)
```lean
theorem optocoupler_unidirectional_isolation [DecidableRel (fun a b : F => a < b)]
    {ctr C_LED G_LED dt : F} {i_rad_LED i_nr_LED : F → F}
    (h_ctr_pos : (0 : F) < ctr)
    (h_rad_dd : IsDriftDiffusionDiode i_rad_LED) :
    (∀ v_LED_bar : F, (0 : F) < v_LED_bar →
      (0 : F) < optocouplerPhotocurrent ctr i_rad_LED v_LED_bar) ∧
    (∀ v_LED_bar : F, v_LED_bar ≤ 0 →
      optocouplerPhotocurrent ctr i_rad_LED v_LED_bar = 0) ∧
    (∀ v_LED0 v_LED1 v_LED_bar v_PD0 v_PD1 v_PD_bar v_PD0' v_PD1' v_PD_bar' : F,
      optocouplerLEDPortCurrent C_LED G_LED dt i_rad_LED i_nr_LED
        v_LED0 v_LED1 v_LED_bar v_PD0' v_PD1' v_PD_bar' -
      optocouplerLEDPortCurrent C_LED G_LED dt i_rad_LED i_nr_LED
        v_LED0 v_LED1 v_LED_bar v_PD0 v_PD1 v_PD_bar = 0) ∧
    (∀ phi_A1 phi_K1 phi_A2 phi_K2 V_cm1 V_cm2 : F,
      ((phi_A1 + V_cm1) - (phi_K1 + V_cm1) = phi_A1 - phi_K1) ∧
      ((phi_A2 + V_cm2) - (phi_K2 + V_cm2) = phi_A2 - phi_K2))
```
- **Verified Specification & Physical Meaning**: **Theorem 30.5a (`optocoupler_unidirectional_isolation`)**: Galvanically Isolated Unidirectional Optocoupler Signal Transfer & Reverse Isolation: For `0 < ctr` and any radiative LED recombination law satisfying `IsDriftDiffusionDiode i_rad_LED`: 1. Strict forward optical transfer: `0 < v_LED_bar → 0 < optocouplerPhotocurrent ctr i_rad_LED v_LED_bar`, 2. Reverse-bias optical cutoff: `v_LED_bar ≤ 0 → optocouplerPhotocurrent ctr i_rad_LED v_LED_bar = 0`, 3. Exact reverse galvanic isolation: arbitrary variations `(v_PD0, v_PD1, v_PD_bar) → (v_PD0', v_PD1', v_PD_bar')` on the photodiode output port produce identically **zero** change in LED input current `i_term_LED`, 4. Arbitrary common-mode ground-potential isolation: independent ground potential shifts `V_cm1`, `V_cm2` on Port 1 `(phi_A1, phi_K1)` and Port 2 `(phi_A2, phi_K2)` leave port voltages and currents invariant!

##### S30.29 (`#101/211`). `optocoupler_optical_link_loss_nonneg` (Line `16399`)
```lean
theorem optocoupler_optical_link_loss_nonneg [DecidableRel (fun a b : F => a < b)]
    {ctr eta_EQE_LED v_LED_bar v_PD_bar : F} {i_rad_LED : F → F}
    (h_ctr_nn : (0 : F) ≤ ctr)
    (h_ctr_le_eqe : ctr ≤ eta_EQE_LED)
    (h_vpd_le_vled : v_PD_bar ≤ v_LED_bar)
    (h_rad_dd : IsDriftDiffusionDiode i_rad_LED) :
    (0 : F) ≤
      wurfelLEDPower eta_EQE_LED i_rad_LED v_LED_bar -
        v_PD_bar * optocouplerPhotocurrent ctr i_rad_LED v_LED_bar
```
- **Verified Specification & Physical Meaning**: Optical link free-energy passivity across the dielectric barrier: when optical current transfer ratio obeys `0 ≤ ctr ≤ eta_EQE_LED` and detector junction voltage satisfies `v_PD_bar ≤ v_LED_bar` (with `IsDriftDiffusionDiode i_rad_LED`), harvested optical power at the photodiode never exceeds emitted LED optical free-energy power: `0 ≤ wurfelLEDPower eta_EQE_LED i_rad_LED v_LED_bar - v_PD_bar * optocouplerPhotocurrent ctr i_rad_LED v_LED_bar`.

##### S30.30 (`#102/211`). `optocoupler_isolated_step_conservation` (Line `16458`)
```lean
theorem optocoupler_isolated_step_conservation [DecidableRel (fun a b : F => a < b)]
    {dt C_LED G_LED R_s_LED eta_EQE_LED v_LED0 v_LED1 v_LED_bar v_term_LED i_term_LED
     C_PD G_PD R_s_PD eta_EQE_PD ctr I_ph_PD v_PD0 v_PD1 v_PD_bar v_term_PD i_term_PD : F}
    {i_rad_LED i_nr_LED i_rad_PD i_nr_PD : F → F}
    (h_dt_ne : dt ≠ 0)
    (h_vLED_bar : v_LED_bar = (v_LED0 + v_LED1) / 2)
    (h_vterm_LED : v_term_LED = v_LED_bar + R_s_LED * i_term_LED)
    (h_iterm_LED : i_term_LED =
      optocouplerLEDPortCurrent C_LED G_LED dt i_rad_LED i_nr_LED
        v_LED0 v_LED1 v_LED_bar v_PD0 v_PD1 v_PD_bar)
    (h_vPD_bar : v_PD_bar = (v_PD0 + v_PD1) / 2)
    (h_vterm_PD : v_term_PD = v_PD_bar + R_s_PD * i_term_PD)
    (h_Iph_PD : I_ph_PD = optocouplerPhotocurrent ctr i_rad_LED v_LED_bar)
    (h_iterm_PD : i_term_PD =
      optocouplerPDPortCurrent C_PD G_PD ctr dt i_rad_LED i_rad_PD i_nr_PD
        v_LED_bar v_PD0 v_PD1 v_PD_bar) :
    dt * (v_term_LED * i_term_LED + v_term_PD * i_term_PD) =
      ((((1 : F) / 2) * C_LED * sq v_LED1 + ((1 : F) / 2) * C_PD * sq v_PD1) -
       (((1 : F) / 2) * C_LED * sq v_LED0 + ((1 : F) / 2) * C_PD * sq v_PD0)) +
      dt * ((R_s_LED * sq i_term_LED + G_LED * sq v_LED_bar) +
            (R_s_PD * sq i_term_PD + G_PD * sq v_PD_bar)) +
      dt * (wurfelRecHeat eta_EQE_LED i_rad_LED i_nr_LED v_LED_bar +
            wurfelRecHeat eta_EQE_PD i_rad_PD i_nr_PD v_PD_bar +
            wurfelLEDPower eta_EQE_PD i_rad_PD v_PD_bar) +
      dt * (wurfelLEDPower eta_EQE_LED i_rad_LED v_LED_bar - v_PD_bar * I_ph_PD)
```
- **Verified Specification & Physical Meaning**: **Theorem 30.5b (`optocoupler_isolated_step_conservation`)**: Galvanically Isolated LED-to-Photodiode Two-Port First-Law Step Energy Balance: Coupling an unilluminated LED (`I_ph_LED = 0`) on Port 1 to a Photodiode (`I_ph_PD = optocouplerPhotocurrent ctr i_rad_LED v_LED_bar`) on Port 2 across an insulating optical barrier (zero electrical connection between ports), total two-port electrical input work equals stored depletion energy change across both junctions plus Ohmic series/shunt dissipation, lattice recombination heat in both junctions, secondary PD luminescence, and net optical-channel free-energy transfer loss `(P_LED_emit - v_PD_bar * I_ph_PD)`!

##### S30.31 (`#103/211`). `opto_clausius_entropy_nonneg` (Line `16562`)
```lean
theorem opto_clausius_entropy_nonneg [DecidableRel (fun a b : F => a < b)]
    (E : OptoExpLaw F)
    {dt R_s G_sh T_cell eta_EQE I_s_rad inv_Vt_rad I_s_nr inv_Vt_nr
     i_term_bar v_j_bar : F}
    (hdt : (0 : F) ≤ dt) (hRs : (0 : F) ≤ R_s) (hGsh : (0 : F) ≤ G_sh)
    (hT : (0 : F) < T_cell) (heta_le1 : eta_EQE ≤ 1)
    (hIs_rad : (0 : F) ≤ I_s_rad) (hVt_rad : (0 : F) < inv_Vt_rad)
    (hIs_nr : (0 : F) ≤ I_s_nr) (hVt_nr : (0 : F) < inv_Vt_nr) :
    (0 : F) ≤
      dt * (R_s * sq i_term_bar + G_sh * sq v_j_bar +
            wurfelRecHeat eta_EQE
              (optoRadCurrent E I_s_rad inv_Vt_rad)
              (optoNonRadCurrent E I_s_nr inv_Vt_nr) v_j_bar) / T_cell
```
- **Verified Specification & Physical Meaning**: **Theorem 30.6a (`opto_clausius_entropy_nonneg`)**: Emergent Isothermal Optoelectronic Clausius Second-Law Entropy Positivity (ZERO assumed Second-Law or Gibbs postulates!): For `0 ≤ dt`, `0 ≤ R_s`, `0 ≤ G_sh`, `0 < T_cell`, `eta_EQE ≤ 1`, `0 ≤ I_s_rad`, `0 < inv_Vt_rad`, `0 ≤ I_s_nr`, and `0 < inv_Vt_nr`, total optoelectronic lattice Clausius entropy production satisfies: `0 ≤ dt * (R_s * sq i_term_bar + G_sh * sq v_j_bar + P_rec_heat(v_j_bar)) / T_cell`!

##### S30.32 (`#104/211`). `opto_clausius_entropy_strict_pos` (Line `16597`)
```lean
theorem opto_clausius_entropy_strict_pos [DecidableRel (fun a b : F => a < b)]
    (E : OptoExpLaw F)
    {dt R_s G_sh T_cell eta_EQE I_s_rad inv_Vt_rad I_s_nr inv_Vt_nr
     i_term_bar v_j_bar : F}
    (hdt : (0 : F) < dt) (hRs : (0 : F) ≤ R_s) (hGsh : (0 : F) ≤ G_sh)
    (hT : (0 : F) < T_cell) (heta_le1 : eta_EQE ≤ 1)
    (hIs_rad : (0 : F) ≤ I_s_rad) (hVt_rad : (0 : F) < inv_Vt_rad)
    (hIs_nr : (0 : F) ≤ I_s_nr) (hVt_nr : (0 : F) < inv_Vt_nr) :
    let dS := optoClausiusEntropy dt R_s G_sh T_cell eta_EQE i_term_bar v_j_bar
```
- **Verified Specification & Physical Meaning**: **Theorem 30.6b (`opto_clausius_entropy_strict_pos`)**: Strict Optoelectronic Clausius Entropy Production across Irreversible Channels (`0 < dt`, `0 < T_cell`): Lattice Clausius entropy production `dS_opto` is strictly positive (`0 < dS_opto`) whenever ANY of: 1. Non-radiative SRH/Auger recombination is active at non-zero bias (`0 < I_s_nr`, `v_j_bar ≠ 0`), 2. Radiative extraction efficiency is sub-unity at non-zero bias (`eta_EQE < 1`, `0 < I_s_rad`, `v_j_bar ≠ 0`), 3. Series Ohmic resistance carries non-zero current (`0 < R_s`, `i_term_bar ≠ 0`), or 4. Shunt leakage conductance experiences non-zero junction voltage (`0 < G_sh`, `v_j_bar ≠ 0`)!

##### S30.33 (`#105/211`). `opto_clausius_reversible_radiative_zero_limit` (Line `16689`)
```lean
theorem opto_clausius_reversible_radiative_zero_limit [DecidableRel (fun a b : F => a < b)]
    (E : OptoExpLaw F)
    (dt T_cell I_s_rad inv_Vt_rad inv_Vt_nr i_term_bar : F)
    {v_j_bar : F} (hv : (0 : F) < v_j_bar) :
    let i_rad := optoRadCurrent E I_s_rad inv_Vt_rad
```
- **Verified Specification & Physical Meaning**: Ideal Shockley–Queisser / Würfel Reversible Radiative Zero-Entropy Limit: When `R_s = 0`, `G_sh = 0`, `I_s_nr = 0`, `eta_EQE = 1`, and `0 < v_j_bar` (forward-biased 100%-EQE electroluminescent / radiative-limit diode), lattice recombination heat and internal Clausius lattice entropy production vanish identically (`P_rec_heat = 0` and `dS_opto = 0`)!

### Module S31: Non-Reciprocal Lorentz-Hall Gyrators, Tellegen Coil-less Synthetic Inductors, & 3-Port Chiral Circulators (Zero Tellegen Gyrator Postulates, Zero Complex Numbers) (Lines `16711–17764`)

![Non-Reciprocal Lorentz-Hall Gyrator & 3-Port Chiral Circulator](../../graphics/fig_10_hall_gyrator_chiral_circulator.jpg)

- **Scope**: `38` machine-verified theorems and `11` structures/definitions.
- **Physical & Mathematical Synthesis**: Module S31 derives non-reciprocal passive circuit elements directly from the continuum 2D magnetic Lorentz transport law `E = rho_xx * J - R_H * (J x B_ext)` over pure real/ordered-field scalars (`OrderedField F`, zero complex numbers, zero Tellegen gyrator postulates). It proves that the transverse Hall field performs identically zero magnetic work (`E . J = rho_xx * (J_x^2 + J_y^2)`), inverts the 2D resistivity tensor (`Delta_R = R_xx^2 + (R_H * B_ext)^2 > 0`) into the 2-port Hall gyrator (`i_1 = G_d * v_1 + g_H * v_2`, `i_2 = G_d * v_2 - g_H * v_1`), proves strict Rayleigh–Carson reciprocity breaking `2 * g_H * (v_1a * v_2b - v_2a * v_1b) != 0` and exact **Onsager–Casimir magnetic-field-reversal reciprocity** (`+B_ext -> -B_ext`), compares open-port Hall bar vs. shorted-port Corbino disk geometric magnetoresistance, synthesizes a **coil-less synthetic inductor `L_eff = C_2 / g_H^2`** whose implicit-midpoint `C_1 || Gyrator || C_2` LC oscillator has unconditionally positive determinant `4 C_1 C_2 + (dt * g_H)^2 > 0` and exact electrostatic-to-synthetic-magnetic energy duality, and connects a cyclic 3-gyrator ring to synthesize a **3-port chiral circulator** achieving exact matched unidirectional wave permutation `(b_1, b_2, b_3) = (a_3, a_1, a_2)`, scattering energy unitarity `b_1^2 + b_2^2 + b_3^2 = a_1^2 + a_2^2 + a_3^2`, infinite Port-3 isolation, and chirality reversal `(a_2, a_3, a_1)` under `g_c -> -g_c` (synchronized with Python `Tests 33–34` and Web `Presets 30–31`).

#### Structures & Constitutive Definitions in Module S31 (`11` Declarations)

| Line | Kind | Identifier | Role / Mathematical Definition |
| :--- | :--- | :--- | :--- |
| `L16793` | `def` | `hall_lorentz_Ex` | Continuum 2D Hall-plate x-axis electric field from operational transverse magnetic Lorentz transport `E = rho_xx J - R_H (J × B_ext)` with perpendicular flux `B_ext` (`(J × B_ext)_x ... |
| `L16798` | `def` | `hall_lorentz_Ey` | Continuum 2D Hall-plate y-axis electric field from operational transverse magnetic Lorentz transport `E = rho_xx J - R_H (J × B_ext)` (`-(J × B_ext)_y = J_x B_ext`). |
| `L16802` | `def` | `hall_gyrator_conductance` | Operational 2-port Hall gyration conductance `g_H = gamma_B * B_ext` linear in external magnetic flux density. |
| `L16806` | `def` | `hall_port1_current` | Operational 2-port Lorentz-Hall gyrator Port 1 current: `i_1 = G_d * v_1 + g_H * v_2`. |
| `L16810` | `def` | `hall_port2_current` | Operational 2-port Lorentz-Hall gyrator Port 2 current: `i_2 = G_d * v_2 - g_H * v_1`. |
| `L17152` | `def` | `hall_synthetic_inductance` | Emergent coil-less synthetic inductance `L_eff = C_2 / g_H²` at Port 1 when Port 2 of a lossless Hall gyrator is terminated in capacitance `C_2`. |
| `L17368` | `def` | `circ_port1_current` | Port 1 current of a 3-port chiral circulator synthesized from a 3-gyrator ring: `i_1 = G_d * v_1 + g_c * (v_2 - v_3)`. |
| `L17373` | `def` | `circ_port2_current` | Port 2 current of a 3-port chiral circulator synthesized from a 3-gyrator ring: `i_2 = G_d * v_2 + g_c * (v_3 - v_1)`. |
| `L17378` | `def` | `circ_port3_current` | Port 3 current of a 3-port chiral circulator synthesized from a 3-gyrator ring: `i_3 = G_d * v_3 + g_c * (v_1 - v_2)`. |
| `L17382` | `def` | `circ_incident_wave` | Incident power-wave amplitude `a_k = v_k + R_0 * i_k` at port `k` with reference impedance `R_0`. |
| `L17386` | `def` | `circ_scattered_wave` | Outgoing (reflected/scattered) wave amplitude `b_k = v_k - R_0 * i_k` at port `k`. |

#### Complete Verified Theorems in Module S31 (`38 / 38` Theorems)

##### S31.1 (`#106/211`). `hall_two_mul` (Line `16720`)
```lean
theorem hall_two_mul (a : F) : (2 : F) * a = a + a := by
  show ((1 : F) + 1) * a = a + a
  rw [add_mul, one_mul]

```
- **Verified Specification & Physical Meaning**: Ring helper: `(2 : F) * a = a + a`.

##### S31.2 (`#107/211`). `hall_mul_two` (Line `16725`)
```lean
theorem hall_mul_two (a : F) : a * (2 : F) = a + a := by
  rw [mul_comm, hall_two_mul]

```
- **Verified Specification & Physical Meaning**: Ring helper: `a * (2 : F) = a + a`.

##### S31.3 (`#108/211`). `hall_two_mul_two` (Line `16729`)
```lean
theorem hall_two_mul_two : (2 : F) * 2 = 4 :=
  hall_two_mul 2

```
- **Verified Specification & Physical Meaning**: Ring helper: `(2 : F) * 2 = 4`.

##### S31.4 (`#109/211`). `hall_half_mul_eq_div_two` (Line `16733`)
```lean
theorem hall_half_mul_eq_div_two (x : F) : ((1 : F) / 2) * x = x / 2 := by
  rw [div_eq_mul_inv 1 2, one_mul, mul_comm (inv 2) x, ← div_eq_mul_inv x 2]

```
- **Verified Specification & Physical Meaning**: Ring helper: `((1 : F) / 2) * x = x / 2`.

##### S31.5 (`#110/211`). `hall_mul_div_assoc` (Line `16737`)
```lean
theorem hall_mul_div_assoc (a b c : F) : a * (b / c) = (a * b) / c := by
  rw [div_eq_mul_inv b c, ← mul_assoc a b (inv c), ← div_eq_mul_inv (a * b) c]

```
- **Verified Specification & Physical Meaning**: Ring helper: `a * (b / c) = (a * b) / c`.

##### S31.6 (`#111/211`). `hall_sq_mul` (Line `16741`)
```lean
theorem hall_sq_mul (a b : F) : sq (a * b) = sq a * sq b := by
  unfold sq
  exact mul_mul_mul_comm a b a b

```
- **Verified Specification & Physical Meaning**: Ring helper: `sq (a * b) = sq a * sq b`.

##### S31.7 (`#112/211`). `hall_sq_div` (Line `16746`)
```lean
theorem hall_sq_div {a b : F} (hb : b ≠ 0) : sq (a / b) = sq a / sq b := by
  have hsqb : sq b ≠ 0 := mul_ne_zero hb hb
```
- **Verified Specification & Physical Meaning**: Ring helper: `sq (a / b) = sq a / sq b` for `b ≠ 0`.

##### S31.8 (`#113/211`). `hall_sq_div_two` (Line `16756`)
```lean
theorem hall_sq_div_two (x : F) : sq (x / 2) = sq x / 4 := by
  rw [hall_sq_div two_ne_zero]
  unfold sq
  rw [hall_two_mul_two]

```
- **Verified Specification & Physical Meaning**: Ring helper: `sq (x / 2) = sq x / 4`.

##### S31.9 (`#114/211`). `hall_sub_half_self` (Line `16762`)
```lean
theorem hall_sub_half_self (x : F) : x - x / 2 = x / 2 := by
  apply add_right_cancel (c := x / 2)
```
- **Verified Specification & Physical Meaning**: Ring helper: `x - x / 2 = x / 2`.

##### S31.10 (`#115/211`). `hall_eq_of_mul_left_cancel` (Line `16767`)
```lean
theorem hall_eq_of_mul_left_cancel {k a b : F} (hk : k ≠ 0) (h : k * a = k * b) : a = b := by
  apply eq_of_mul_right_cancel hk
  rw [mul_comm a k, h, mul_comm k b]

```
- **Verified Specification & Physical Meaning**: Ring helper: left-multiplicative cancellation `k * a = k * b → a = b` for `k ≠ 0`.

##### S31.11 (`#116/211`). `hall_sub_add_add_cancel` (Line `16772`)
```lean
theorem hall_sub_add_add_cancel (a b c : F) : (a - c) + (b + c) = a + b := by
  rw [sub_eq_add_neg a c, add_add_add_comm a (-c) b c, neg_add_cancel c, add_zero]

```
- **Verified Specification & Physical Meaning**: Ring helper: `(a - c) + (b + c) = a + b`.

##### S31.12 (`#117/211`). `hall_add_add_sub_cancel` (Line `16776`)
```lean
theorem hall_add_add_sub_cancel (a b c : F) : (a + c) + (b - c) = a + b := by
  rw [sub_eq_add_neg b c, add_add_add_comm a c b (-c), add_neg_cancel c, add_zero]

```
- **Verified Specification & Physical Meaning**: Ring helper: `(a + c) + (b - c) = a + b`.

##### S31.13 (`#118/211`). `hall_add_add_sub_assoc` (Line `16780`)
```lean
theorem hall_add_add_sub_assoc (a b c d : F) : (a + b) + (c - d) = (a + c) + (b - d) := by
  rw [sub_eq_add_neg c d, add_add_add_comm a b c (-d), ← sub_eq_add_neg b d]

```
- **Verified Specification & Physical Meaning**: Ring helper: `(a + b) + (c - d) = (a + c) + (b - d)`.

##### S31.14 (`#119/211`). `hall_add_sub_sub_same` (Line `16784`)
```lean
theorem hall_add_sub_sub_same (S A : F) : (S + A) - (S - A) = A + A := by
  rw [sub_eq_add_neg (S + A) (S - A), neg_sub S A, sub_eq_add_neg A S,
      add_comm A (-S), add_add_add_comm S A (-S) A,
      add_neg_cancel S, zero_add]

```
- **Verified Specification & Physical Meaning**: Ring helper: `(S + A) - (S - A) = A + A`.

##### S31.15 (`#120/211`). `hall_continuum_lorentz_work_density_identity` (Line `16817`)
```lean
theorem hall_continuum_lorentz_work_density_identity
    (rho_xx R_H B_ext J_x J_y E_x E_y : F)
    (hEx : E_x = hall_lorentz_Ex rho_xx R_H B_ext J_x J_y)
    (hEy : E_y = hall_lorentz_Ey rho_xx R_H B_ext J_x J_y) :
    E_x * J_x + E_y * J_y = rho_xx * (sq J_x + sq J_y)
```
- **Verified Specification & Physical Meaning**: **Theorem 31.1 (`hall_continuum_lorentz_work_density_identity`)**: Directly from the operational transverse magnetic Lorentz carrier transport law `E = rho_xx J - R_H (J × B_ext)`, the transverse Hall field `-R_H (J × B_ext)` is strictly orthogonal to `J` and performs identically zero local work (`E · J = rho_xx (J_x² + J_y²)`).

##### S31.16 (`#121/211`). `hall_resistivity_to_two_port_gyrator_inversion` (Line `16838`)
```lean
theorem hall_resistivity_to_two_port_gyrator_inversion
    (R_xx R_H_sheet B_ext v_1 v_2 i_1 i_2 : F)
    (hRxx : (0 : F) < R_xx)
    (hv1 : v_1 = R_xx * i_1 - (R_H_sheet * B_ext) * i_2)
    (hv2 : v_2 = R_xx * i_2 + (R_H_sheet * B_ext) * i_1) :
    let Delta_R := sq R_xx + sq (R_H_sheet * B_ext)
```
- **Verified Specification & Physical Meaning**: **Theorem 31.2 (`hall_resistivity_to_two_port_gyrator_inversion`)**: Inverting the integrated 2D Hall-plate Lorentz resistivity tensor `v_1 = R_xx * i_1 - (R_H_sheet * B_ext) * i_2`, `v_2 = R_xx * i_2 + (R_H_sheet * B_ext) * i_1` with longitudinal sheet resistance `R_xx > 0` yields a strictly positive Hall determinant `Δ_R = R_xx² + (R_H_sheet * B_ext)² > 0` and derives the 2-port Lorentz-Hall gyrator law `i_1 = G_d * v_1 + g_H * v_2`, `i_2 = G_d * v_2 - g_H * v_1` with `G_d = R_xx / Δ_R` and `g_H = gamma_B * B_ext` (`gamma_B = R_H_sheet / Δ_R`)—with zero assumed Tellegen gyrator postulates!

##### S31.17 (`#122/211`). `hall_lorentz_transverse_work_zero` (Line `16909`)
```lean
theorem hall_lorentz_transverse_work_zero (g_H v_1 v_2 : F) :
    (g_H * v_2) * v_1 + (-(g_H * v_1)) * v_2 = 0
```
- **Verified Specification & Physical Meaning**: **Theorem 31.3 (`hall_lorentz_transverse_work_zero`)**: The skew-symmetric transverse magnetic Lorentz-Hall current pair `(g_H * v_2, -(g_H * v_1))` performs identically zero instantaneous electrical work for all `(g_H, v_1, v_2)`.

##### S31.18 (`#123/211`). `hall_gyrator_two_port_power_identity` (Line `16919`)
```lean
theorem hall_gyrator_two_port_power_identity
    (G_d g_H v_1 v_2 i_1 i_2 : F)
    (hi1 : i_1 = G_d * v_1 + g_H * v_2)
    (hi2 : i_2 = G_d * v_2 - g_H * v_1) :
    v_1 * i_1 + v_2 * i_2 = G_d * (sq v_1 + sq v_2)
```
- **Verified Specification & Physical Meaning**: **Theorem 31.4 (`hall_gyrator_two_port_power_identity`)**: In any 2-port Lorentz-Hall gyrator (`i_1 = G_d * v_1 + g_H * v_2`, `i_2 = G_d * v_2 - g_H * v_1`), the non-reciprocal Hall terms cancel identically, leaving pure diagonal Ohmic dissipation `v_1 * i_1 + v_2 * i_2 = G_d * (sq v_1 + sq v_2)`.

##### S31.19 (`#124/211`). `hall_gyrator_passivity` (Line `16940`)
```lean
theorem hall_gyrator_passivity
    (G_d g_H v_1 v_2 i_1 i_2 : F)
    (hi1 : i_1 = G_d * v_1 + g_H * v_2)
    (hi2 : i_2 = G_d * v_2 - g_H * v_1) :
    ((0 : F) ≤ G_d → (0 : F) ≤ v_1 * i_1 + v_2 * i_2) ∧
      (G_d = 0 → v_1 * i_1 + v_2 * i_2 = 0)
```
- **Verified Specification & Physical Meaning**: **Theorem 31.5 (`hall_gyrator_passivity`)**: Unconditional 2-port Lorentz-Hall passivity (`G_d ≥ 0 → v_1 * i_1 + v_2 * i_2 ≥ 0`) and exact lossless power neutrality (`G_d = 0 → v_1 * i_1 + v_2 * i_2 = 0`).

##### S31.20 (`#125/211`). `hall_two_port_cross_pairing` (Line `16956`)
```lean
theorem hall_two_port_cross_pairing
    (G_d g_H v_1a v_2a v_1b v_2b i_1b i_2b : F)
    (hi1b : i_1b = G_d * v_1b + g_H * v_2b)
    (hi2b : i_2b = G_d * v_2b - g_H * v_1b) :
    v_1a * i_1b + v_2a * i_2b =
      G_d * (v_1a * v_1b + v_2a * v_2b) + g_H * (v_1a * v_2b - v_2a * v_1b)
```
- **Verified Specification & Physical Meaning**: Bilinear cross-state evaluation helper for Rayleigh-Carson & Onsager-Casimir theorems: `v_1a * i_1b + v_2a * i_2b = G_d * (v_1a * v_1b + v_2a * v_2b) + g_H * (v_1a * v_2b - v_2a * v_1b)`.

##### S31.21 (`#126/211`). `hall_rayleigh_carson_reciprocity_violation` (Line `16977`)
```lean
theorem hall_rayleigh_carson_reciprocity_violation
    (G_d g_H v_1a v_2a i_1a i_2a v_1b v_2b i_1b i_2b : F)
    (hi1a : i_1a = G_d * v_1a + g_H * v_2a)
    (hi2a : i_2a = G_d * v_2a - g_H * v_1a)
    (hi1b : i_1b = G_d * v_1b + g_H * v_2b)
    (hi2b : i_2b = G_d * v_2b - g_H * v_1b) :
    ((v_1a * i_1b + v_2a * i_2b) - (v_1b * i_1a + v_2b * i_2a) =
      2 * g_H * (v_1a * v_2b - v_2a * v_1b)) ∧
    (g_H ≠ 0 → v_1a * v_2b ≠ v_2a * v_1b →
      (v_1a * i_1b + v_2a * i_2b) - (v_1b * i_1a + v_2b * i_2a) ≠ 0)
```
- **Verified Specification & Physical Meaning**: **Theorem 31.6 (`hall_rayleigh_carson_reciprocity_violation`)**: Cross-state Rayleigh-Carson / Lorentz reciprocity fails strictly in a magnetized Hall gyrator: `(v_1a * i_1b + v_2a * i_2b) - (v_1b * i_1a + v_2b * i_2a) = 2 * g_H * (v_1a * v_2b - v_2a * v_1b)`, which is strictly non-zero whenever `g_H ≠ 0` and `(v_1a, v_2a)` is linearly independent of `(v_1b, v_2b)`.

##### S31.22 (`#127/211`). `hall_onsager_casimir_field_reversal_reciprocity` (Line `17013`)
```lean
theorem hall_onsager_casimir_field_reversal_reciprocity
    (G_d gamma_B B_ext v_1a v_2a i_1a_pos i_2a_pos v_1b v_2b i_1b_neg i_2b_neg : F)
    (hi1a : i_1a_pos = G_d * v_1a + (gamma_B * B_ext) * v_2a)
    (hi2a : i_2a_pos = G_d * v_2a - (gamma_B * B_ext) * v_1a)
    (hi1b : i_1b_neg = G_d * v_1b + (gamma_B * (-B_ext)) * v_2b)
    (hi2b : i_2b_neg = G_d * v_2b - (gamma_B * (-B_ext)) * v_1b) :
    v_1a * i_1b_neg + v_2a * i_2b_neg = v_1b * i_1a_pos + v_2b * i_2a_pos
```
- **Verified Specification & Physical Meaning**: **Theorem 31.7 (`hall_onsager_casimir_field_reversal_reciprocity`)**: Reversing the external magnetic flux density `+B_ext → -B_ext` (`g_H = gamma_B * B_ext → -g_H`) restores exact Onsager-Casimir cross-state reciprocity: `v_1a * i_1b(-B_ext) + v_2a * i_2b(-B_ext) = v_1b * i_1a(+B_ext) + v_2b * i_2a(+B_ext)`.

##### S31.23 (`#128/211`). `hall_corbino_vs_open_hall_magnetoresistance` (Line `17031`)
```lean
theorem hall_corbino_vs_open_hall_magnetoresistance
    (G_d g_H v_1 v_2 i_1 i_2 v_2_corb i_1_corb : F)
    (hGd : (0 : F) < G_d)
    (hg_H : g_H ≠ 0)
    (hi1_open : i_1 = G_d * v_1 + g_H * v_2)
    (hi2_open : i_2 = G_d * v_2 - g_H * v_1)
    (h_open   : i_2 = 0)
    (hi1_corb : i_1_corb = G_d * v_1 + g_H * v_2_corb)
    (h_short  : v_2_corb = 0) :
    v_2 = (g_H * v_1) / G_d ∧
      i_1 = (G_d + sq g_H / G_d) * v_1 ∧
      i_1_corb = G_d * v_1 ∧
      G_d < G_d + sq g_H / G_d ∧
      (1 : F) / (G_d + sq g_H / G_d) < (1 : F) / G_d
```
- **Verified Specification & Physical Meaning**: **Theorem 31.8 (`hall_corbino_vs_open_hall_magnetoresistance`)**: Comparison of open-Hall-port bar (`i_2 = 0 → v_2 = (g_H * v_1) / G_d` and `i_1 = (G_d + sq g_H / G_d) * v_1`) versus shorted-Hall-port Corbino disk (`v_2 = 0 → i_1 = G_d * v_1`), proving strict geometric Hall conductance enhancement `G_d < G_d + sq g_H / G_d` and strict Corbino magnetoresistance enhancement `1 / (G_d + sq g_H / G_d) < 1 / G_d` whenever `G_d > 0` and `g_H ≠ 0`.

##### S31.24 (`#129/211`). `hall_open_port_zero_magnetoresistance_inversion` (Line `17101`)
```lean
theorem hall_open_port_zero_magnetoresistance_inversion
    (R_xx R_H_sheet B_ext : F)
    (hRxx : (0 : F) < R_xx) :
    let Delta_R := sq R_xx + sq (R_H_sheet * B_ext)
```
- **Verified Specification & Physical Meaning**: **Theorem 31.9 (`hall_open_port_zero_magnetoresistance_inversion`)**: Under the inverted Hall-plate parameters `G_d = R_xx / (R_xx² + (R_H_sheet * B_ext)²)` and `g_H = (R_H_sheet * B_ext) / (R_xx² + (R_H_sheet * B_ext)²)` (`R_xx > 0`), the open-Hall-port effective conductance collapses identically to `G_d + sq g_H / G_d = 1 / R_xx` (zero magnetoresistance shift in resistivity inversion!), whereas the shorted Corbino resistance is `1 / G_d = R_xx + sq (R_H_sheet * B_ext) / R_xx`.

##### S31.25 (`#130/211`). `hall_gyrator_impedance_inversion` (Line `17159`)
```lean
theorem hall_gyrator_impedance_inversion
    (g_H G_L v_1 v_2 i_1 i_2 : F)
    (hg_H : g_H ≠ 0)
    (hGL : G_L ≠ 0)
    (hi1 : i_1 = g_H * v_2)
    (hi2 : i_2 = -(g_H * v_1))
    (hLoad : i_2 = -G_L * v_2) :
    i_1 = (sq g_H / G_L) * v_1 ∧ v_1 = (G_L / sq g_H) * i_1
```
- **Verified Specification & Physical Meaning**: **Theorem 31.10 (`hall_gyrator_impedance_inversion`)**: Terminating Port 2 of a lossless Hall gyrator (`i_1 = g_H * v_2`, `i_2 = -(g_H * v_1)`, `g_H ≠ 0`) in a linear load conductance `G_L ≠ 0` (`i_2 = -G_L * v_2`) inverts conductance into resistance at Port 1: `i_1 = (sq g_H / G_L) * v_1` and `v_1 = (G_L / sq g_H) * i_1`.

##### S31.26 (`#131/211`). `hall_gyrator_synthetic_inductance_law` (Line `17205`)
```lean
theorem hall_gyrator_synthetic_inductance_law
    (C_2 g_H dt v_1_bar v_2_prev v_2_next i_1_prev i_1_next i_2_bar : F)
    (hC2 : (0 : F) < C_2)
    (hg_H : g_H ≠ 0)
    (hdt : (0 : F) < dt)
    (hi1_prev : i_1_prev = g_H * v_2_prev)
    (hi1_next : i_1_next = g_H * v_2_next)
    (hi2_gyr  : i_2_bar = -(g_H * v_1_bar))
    (hi2_cap  : i_2_bar = -C_2 * (v_2_next - v_2_prev) / dt) :
    let L_eff := hall_synthetic_inductance C_2 g_H
```
- **Verified Specification & Physical Meaning**: **Theorem 31.11 (`hall_gyrator_synthetic_inductance_law`)**: Terminating Port 2 of a lossless Hall gyrator (`G_d = 0`, `g_H ≠ 0`) in a capacitor `C_2 > 0` (`i_2_bar = -C_2 * (v_2_next - v_2_prev) / dt` with `dt > 0`, `i_1_next = g_H * v_2_next`, `i_1_prev = g_H * v_2_prev`, and `i_2_bar = -(g_H * v_1_bar)`) makes Port 1 obey the exact discrete Faraday-inductor step law `L_eff * (i_1_next - i_1_prev) = dt * v_1_bar` with strictly positive synthetic inductance `L_eff = C_2 / sq g_H > 0`—synthesizing inductance with zero coils!

##### S31.27 (`#132/211`). `hall_coilless_energy_duality` (Line `17259`)
```lean
theorem hall_coilless_energy_duality
    (C_1 C_2 g_H v_1 v_2 i_1 : F)
    (hg_H : g_H ≠ 0)
    (hi1 : i_1 = g_H * v_2) :
    let L_eff := hall_synthetic_inductance C_2 g_H
```
- **Verified Specification & Physical Meaning**: **Theorem 31.12 (`hall_coilless_energy_duality`)**: In a lossless Hall gyrator (`i_1 = g_H * v_2`, `g_H ≠ 0`), the effective magnetic inductor energy `(1/2) * L_eff * sq i_1` (`L_eff = C_2 / sq g_H`) equals the physical electrostatic energy `(1/2) * C_2 * sq v_2` stored in Capacitor 2: `(1/2) * C_1 * sq v_1 + (1/2) * L_eff * sq i_1 = (1/2) * C_1 * sq v_1 + (1/2) * C_2 * sq v_2`.

##### S31.28 (`#133/211`). `hall_coilless_lc_oscillator_conservation` (Line `17284`)
```lean
theorem hall_coilless_lc_oscillator_conservation
    (C_1 C_2 g_H dt v_1_prev v_1_next v_2_prev v_2_next
     v_1_bar v_2_bar i_1_prev i_1_next i_1_bar i_2_bar : F)
    (hg_H : g_H ≠ 0)
    (hdt  : (0 : F) < dt)
    (hv1_bar  : v_1_bar = (v_1_next + v_1_prev) / 2)
    (hv2_bar  : v_2_bar = (v_2_next + v_2_prev) / 2)
    (hi1_prev : i_1_prev = g_H * v_2_prev)
    (hi1_next : i_1_next = g_H * v_2_next)
    (hi1_gyr  : i_1_bar = g_H * v_2_bar)
    (hi2_gyr  : i_2_bar = -(g_H * v_1_bar))
    (hi1_cap  : i_1_bar = -C_1 * (v_1_next - v_1_prev) / dt)
    (hi2_cap  : i_2_bar = -C_2 * (v_2_next - v_2_prev) / dt) :
    let L_eff := hall_synthetic_inductance C_2 g_H
```
- **Verified Specification & Physical Meaning**: **Theorem 31.13 (`hall_coilless_lc_oscillator_conservation`)**: Connecting Port 1 to capacitor `C_1 > 0` (`i_1_bar = -C_1 * (v_1_next - v_1_prev) / dt`) and Port 2 to capacitor `C_2 > 0` (`i_2_bar = -C_2 * (v_2_next - v_2_prev) / dt`) across a lossless Hall gyrator (`g_H ≠ 0`, `dt > 0`) forms a lossless coil-less harmonic LC oscillator obeying BOTH dual synthetic-inductor energy identity and exact discrete midpoint energy conservation: `(1/2) C_1 v_1² + (1/2) L_eff i_1² = (1/2) C_1 v_1² + (1/2) C_2 v_2² = const`!

##### S31.29 (`#134/211`). `hall_coilless_lc_midpoint_nonsingular` (Line `17355`)
```lean
theorem hall_coilless_lc_midpoint_nonsingular
    (C_1 C_2 dt g_H : F)
    (hC1 : (0 : F) < C_1)
    (hC2 : (0 : F) < C_2) :
    (0 : F) < 4 * C_1 * C_2 + sq (dt * g_H) :=
```
- **Verified Specification & Physical Meaning**: **Theorem 31.14 (`hall_coilless_lc_midpoint_nonsingular`)**: Unconditional strict positivity of the implicit-midpoint linear-system determinant `4 * C_1 * C_2 + sq (dt * g_H) > 0` for any `C_1 > 0, C_2 > 0` and any step size `dt` and field `g_H`.

##### S31.30 (`#135/211`). `circ_three_gyrator_ring_kcl_synthesis` (Line `17396`)
```lean
theorem circ_three_gyrator_ring_kcl_synthesis
    (G_ring g_c v_1 v_2 v_3
     i_12_a i_12_b i_23_a i_23_b i_31_a i_31_b i_1 i_2 i_3 : F)
    (h12a : i_12_a = G_ring * v_1 + g_c * v_2)
    (h12b : i_12_b = G_ring * v_2 - g_c * v_1)
    (h23a : i_23_a = G_ring * v_2 + g_c * v_3)
    (h23b : i_23_b = G_ring * v_3 - g_c * v_2)
    (h31a : i_31_a = G_ring * v_3 + g_c * v_1)
    (h31b : i_31_b = G_ring * v_1 - g_c * v_3)
    (hkcl1 : i_1 = i_12_a + i_31_b)
    (hkcl2 : i_2 = i_23_a + i_12_b)
    (hkcl3 : i_3 = i_31_a + i_23_b) :
    i_1 = (2 * G_ring) * v_1 + g_c * (v_2 - v_3) ∧
      i_2 = (2 * G_ring) * v_2 + g_c * (v_3 - v_1) ∧
      i_3 = (2 * G_ring) * v_3 + g_c * (v_1 - v_2)
```
- **Verified Specification & Physical Meaning**: **Theorem 31.15 (`circ_three_gyrator_ring_kcl_synthesis`)**: Connecting three identical 2-port Lorentz-Hall gyrators (each with diagonal loss conductance `G_ring` and gyration conductance `g_c`) in a cyclic 3-port ring across `(Port 1, Port 2)`, `(Port 2, Port 3)`, and `(Port 3, Port 1)` yields by KCL the exact 3-port chiral circulator constitutive law `i_1 = (2 * G_ring) * v_1 + g_c * (v_2 - v_3)`, `i_2 = (2 * G_ring) * v_2 + g_c * (v_3 - v_1)`, `i_3 = (2 * G_ring) * v_3 + g_c * (v_1 - v_2)`.

##### S31.31 (`#136/211`). `circ_three_port_kcl_neutrality` (Line `17426`)
```lean
theorem circ_three_port_kcl_neutrality
    (g_c v_1 v_2 v_3 i_1 i_2 i_3 : F)
    (hi1 : i_1 = g_c * (v_2 - v_3))
    (hi2 : i_2 = g_c * (v_3 - v_1))
    (hi3 : i_3 = g_c * (v_1 - v_2)) :
    i_1 + i_2 + i_3 = 0
```
- **Verified Specification & Physical Meaning**: **Theorem 31.16 (`circ_three_port_kcl_neutrality`)**: In a lossless 3-port chiral circulator (`G_d = 0`), the net sum of port currents vanishes identically (`i_1 + i_2 + i_3 = 0`) for all port potentials `(v_1, v_2, v_3)`.

##### S31.32 (`#137/211`). `circ_three_port_power_conservation` (Line `17440`)
```lean
theorem circ_three_port_power_conservation
    (G_d g_c v_1 v_2 v_3 i_1 i_2 i_3 : F)
    (hi1 : i_1 = G_d * v_1 + g_c * (v_2 - v_3))
    (hi2 : i_2 = G_d * v_2 + g_c * (v_3 - v_1))
    (hi3 : i_3 = G_d * v_3 + g_c * (v_1 - v_2)) :
    (v_1 * i_1 + v_2 * i_2 + v_3 * i_3 = G_d * (sq v_1 + sq v_2 + sq v_3)) ∧
      ((0 : F) ≤ G_d → (0 : F) ≤ v_1 * i_1 + v_2 * i_2 + v_3 * i_3) ∧
      (G_d = 0 → v_1 * i_1 + v_2 * i_2 + v_3 * i_3 = 0)
```
- **Verified Specification & Physical Meaning**: **Theorem 31.17 (`circ_three_port_power_conservation`)**: Total 3-port instantaneous power of the chiral circulator satisfies `v_1 * i_1 + v_2 * i_2 + v_3 * i_3 = G_d * (sq v_1 + sq v_2 + sq v_3) ≥ 0` for `G_d ≥ 0`, and vanishes identically (`= 0`) in the lossless limit `G_d = 0`.

##### S31.33 (`#138/211`). `circ_three_port_reciprocity_violation` (Line `17480`)
```lean
theorem circ_three_port_reciprocity_violation
    (G_d g_c v_1a v_2a v_3a i_1a i_2a i_3a v_1b v_2b v_3b i_1b i_2b i_3b : F)
    (hi1a : i_1a = G_d * v_1a + g_c * (v_2a - v_3a))
    (hi2a : i_2a = G_d * v_2a + g_c * (v_3a - v_1a))
    (hi3a : i_3a = G_d * v_3a + g_c * (v_1a - v_2a))
    (hi1b : i_1b = G_d * v_1b + g_c * (v_2b - v_3b))
    (hi2b : i_2b = G_d * v_2b + g_c * (v_3b - v_1b))
    (hi3b : i_3b = G_d * v_3b + g_c * (v_1b - v_2b)) :
    (v_1a * i_1b + v_2a * i_2b + v_3a * i_3b) -
    (v_1b * i_1a + v_2b * i_2a + v_3b * i_3a) =
      2 * g_c * ((v_1a * v_2b - v_2a * v_1b) +
                 (v_2a * v_3b - v_3a * v_2b) +
                 (v_3a * v_1b - v_1a * v_3b))
```
- **Verified Specification & Physical Meaning**: **Theorem 31.18 (`circ_three_port_reciprocity_violation`)**: Cross-state 3-port Rayleigh-Carson reciprocity violation of the chiral circulator equals `(v_1a i_1b + v_2a i_2b + v_3a i_3b) - (v_1b i_1a + v_2b i_2a + v_3b i_3a)` `= 2 * g_c * ((v_1a * v_2b - v_2a * v_1b) + (v_2a * v_3b - v_3a * v_2b) + (v_3a * v_1b - v_1a * v_3b))`.

##### S31.34 (`#139/211`). `circ_matched_forward_routing_and_isolation` (Line `17549`)
```lean
theorem circ_matched_forward_routing_and_isolation
    (g_c G_0 R_0 V_s v_1 v_2 v_3 i_1 i_2 i_3 : F)
    (hgc : (0 : F) < g_c)
    (hG0 : G_0 = g_c)
    (hR0 : R_0 = (1 : F) / g_c) :
    ((i_1 = g_c * (v_2 - v_3) ∧
      i_2 = g_c * (v_3 - v_1) ∧
      i_3 = g_c * (v_1 - v_2) ∧
      i_1 = G_0 * (V_s - v_1) ∧
      i_2 = -G_0 * v_2 ∧
      i_3 = -G_0 * v_3) ↔
     (v_1 = V_s / 2 ∧
      v_2 = V_s / 2 ∧
      v_3 = 0 ∧
      i_1 = (G_0 * V_s) / 2 ∧
      i_2 = -((G_0 * V_s) / 2) ∧
      i_3 = 0)) ∧
    ((i_1 = g_c * (v_2 - v_3) ∧
      i_2 = g_c * (v_3 - v_1) ∧
      i_3 = g_c * (v_1 - v_2) ∧
      i_1 = G_0 * (V_s - v_1) ∧
      i_2 = -G_0 * v_2 ∧
      i_3 = -G_0 * v_3) →
     (v_1 - R_0 * i_1 = 0 ∧
      v_2 * (-i_2) = G_0 * sq V_s / 4 ∧
      v_3 * (-i_3) = 0))
```
- **Verified Specification & Physical Meaning**: **Theorem 31.19 (`circ_matched_forward_routing_and_isolation`)**: For a lossless 3-port chiral circulator (`G_d = 0`, `g_c > 0`) with characteristic port conductance `G_0 = g_c` (`R_0 = 1 / g_c`), driven at Port 1 by source `V_s` with internal conductance `G_0` (`i_1 = G_0 * (V_s - v_1)`) and terminated in matched loads `G_0` at Ports 2 and 3 (`i_2 = -G_0 * v_2`, `i_3 = -G_0 * v_3`), the **UNIQUE** solution (`↔`) is: - `v_1 = V_s / 2` (zero input reflection `S_11 = 0`: `v_1 - R_0 * i_1 = 0`), - `v_2 = V_s / 2` (`100%` of available source power `G_0 * sq V_s / 4` delivered to Port 2, `S_21 = 1`), - `v_3 = 0` (exact infinite isolation of Port 3, `S_31 = 0`, zero power `v_3 * (-i_3) = 0` at Port 3).

##### S31.35 (`#140/211`). `circ_R0_mul_gc` (Line `17666`)
```lean
theorem circ_R0_mul_gc {R_0 g_c : F} (hgc : g_c ≠ 0) (hR0 : R_0 = (1 : F) / g_c) (x : F) :
    R_0 * (g_c * x) = x
```
- **Verified Specification & Physical Meaning**: Helper for scattering wave identities: `R_0 * (g_c * x) = x` when `R_0 = 1 / g_c` and `g_c ≠ 0`.

##### S31.36 (`#141/211`). `circ_sub_sub_eq_add_sub` (Line `17671`)
```lean
theorem circ_sub_sub_eq_add_sub (x y z : F) : x - (y - z) = z + (x - y) := by
  rw [sub_eq_add_neg x (y - z), neg_sub y z, sub_eq_add_neg z y,
      ← add_assoc x z (-y), add_comm x z, add_assoc z x (-y), ← sub_eq_add_neg x y]

```
- **Verified Specification & Physical Meaning**: Cyclic 3-term rearrangement helper: `x - (y - z) = z + (x - y)`.

##### S31.37 (`#142/211`). `circ_cyclic_wave_unitarity` (Line `17680`)
```lean
theorem circ_cyclic_wave_unitarity
    (g_c R_0 v_1 v_2 v_3 i_1 i_2 i_3 a_1 a_2 a_3 b_1 b_2 b_3 : F)
    (hgc : g_c ≠ 0)
    (hR0 : R_0 = (1 : F) / g_c)
    (hi1 : i_1 = g_c * (v_2 - v_3))
    (hi2 : i_2 = g_c * (v_3 - v_1))
    (hi3 : i_3 = g_c * (v_1 - v_2))
    (ha1 : a_1 = v_1 + R_0 * i_1)
    (ha2 : a_2 = v_2 + R_0 * i_2)
    (ha3 : a_3 = v_3 + R_0 * i_3)
    (hb1 : b_1 = v_1 - R_0 * i_1)
    (hb2 : b_2 = v_2 - R_0 * i_2)
    (hb3 : b_3 = v_3 - R_0 * i_3) :
    b_1 = a_3 ∧
      b_2 = a_1 ∧
      b_3 = a_2 ∧
      sq b_1 + sq b_2 + sq b_3 = sq a_1 + sq a_2 + sq a_3
```
- **Verified Specification & Physical Meaning**: **Theorem 31.20 (`circ_cyclic_wave_unitarity`)**: Under real scattering wave variables `a_k = v_k + R_0 * i_k`, `b_k = v_k - R_0 * i_k` (`R_0 = 1 / g_c`, `g_c ≠ 0`, `G_d = 0`), the 3-port chiral circulator acts as the exact cyclic wave permutation `b_1 = a_3`, `b_2 = a_1`, `b_3 = a_2` (`1 → 2 → 3 → 1`) and strictly preserves total 3-port wave norm `sq b_1 + sq b_2 + sq b_3 = sq a_1 + sq a_2 + sq a_3` (zero complex numbers!).

##### S31.38 (`#143/211`). `circ_magnetic_reversal_chirality_flip` (Line `17720`)
```lean
theorem circ_magnetic_reversal_chirality_flip
    (g_c R_0 v_1 v_2 v_3 i_1 i_2 i_3 a_1 a_2 a_3 b_1 b_2 b_3 : F)
    (hgc : g_c ≠ 0)
    (hR0 : R_0 = (1 : F) / g_c)
    (hi1 : i_1 = (-g_c) * (v_2 - v_3))
    (hi2 : i_2 = (-g_c) * (v_3 - v_1))
    (hi3 : i_3 = (-g_c) * (v_1 - v_2))
    (ha1 : a_1 = v_1 + R_0 * i_1)
    (ha2 : a_2 = v_2 + R_0 * i_2)
    (ha3 : a_3 = v_3 + R_0 * i_3)
    (hb1 : b_1 = v_1 - R_0 * i_1)
    (hb2 : b_2 = v_2 - R_0 * i_2)
    (hb3 : b_3 = v_3 - R_0 * i_3) :
    b_1 = a_2 ∧
      b_2 = a_3 ∧
      b_3 = a_1 ∧
      sq b_1 + sq b_2 + sq b_3 = sq a_1 + sq a_2 + sq a_3
```
- **Verified Specification & Physical Meaning**: **Theorem 31.21 (`circ_magnetic_reversal_chirality_flip`)**: Reversing the external magnetic bias field (`g_c → -g_c`, keeping positive reference impedance `R_0 = 1 / g_c` with `g_c ≠ 0`) reverses the 3-port chiral wave circulation from `1 → 2 → 3 → 1` (`b_1 = a_3, b_2 = a_1, b_3 = a_2`) to `1 → 3 → 2 → 1` (`b_1 = a_2, b_2 = a_3, b_3 = a_1`) while preserving wave unitarity.

### Module S32: Thermoelectric Seebeck–Peltier–Thomson Transport, Emergent Kelvin Relations, Discrete Logarithmic-Mean Reversible Entropy Cancellation, Ioffe Cooling, & Carnot TEG Bounds (Zero Onsager / First-Law / Second-Law Axioms) (Lines `17765–19287`)

- **Scope**: `33` machine-verified theorems and `19` structures/definitions.
- **Physical & Mathematical Synthesis**: Module S32 constructs coupled thermoelectric Seebeck–Peltier–Thomson transport from pure discrete energy and entropy accounting—assuming **zero Onsager reciprocity axioms, zero First-Law postulates, and zero Second-Law postulates**. First, allowing independent Seebeck (`alpha_S`) and Peltier (`Pi(T) = pi_0 * T`) coefficients, it proves that exact First-Law energy balance holds **if and only if** Lord Kelvin's Second Relation `pi_0 = alpha_S` holds (`Theorem 32.1b`), and constructs an explicit rational **Clausius-demon current witness** `i_demon = -(Pi_c - alpha_S * T_0) / (2 * R_TE)` that would extract net heat `-(Pi_c - alpha_S * T_0)^2 / (4 * R_TE) < 0` from an isothermal bath if `Pi_c != alpha_S * T_0` (`Theorems 32.1c–d`)! Second, for temperature-dependent `alpha_S(T) = alpha_0 + alpha_1 * T`, it proves Lord Kelvin's First Relation `tau_Th(T) = T * d(alpha_S)/dT = alpha_1 * T` (`Theorem 32.2c`), exact discrete logarithmic-mean cancellation of reversible Peltier + Thomson entropy (`(-alpha_bar * T_ln * i_bar)/T_ln + (alpha_bar * T_amb * i_bar)/T_amb = 0`), emergent Clausius Second-Law positivity (`Theorems 32.3c–f`), **Ioffe's exact completing-the-square maximum Peltier cooling bound** `T_amb - T_c <= (alpha_S * T_c)^2 / (2 * R_TE * K_TE) = (1/2) * Z * T_c^2 * T_c` at `i_opt = alpha_S * T_c / R_TE` (`Theorems 32.4a–d`), and **Seebeck TEG Carnot efficiency upper bound** `P_out / Q_dot_h <= (T_h - T_amb) / T_h` (`Theorems 32.5a–c`, synchronized with Python `Tests 35–36` and Web `Preset 32`).

#### Structures & Constitutive Definitions in Module S32 (`19` Declarations)

| Line | Kind | Identifier | Role / Mathematical Definition |
| :--- | :--- | :--- | :--- |
| `L17873` | `def` | `te_general_v_bar` | Electrical branch voltage with open-circuit Seebeck back-EMF `alpha_S * (T_amb - T_ln)` and series Ohmic resistance `R_TE`: `v_bar = alpha_S * (T_amb - T_ln) + R_TE * i_bar`. |
| `L17880` | `def` | `te_general_cold_step` | Cold-junction thermal step increment with independent linear Peltier coefficient `Pi(T) = pi_0 * T`, 50/50 split Joule heating `(1/2) * R_TE * sq i_bar`, Fourier back-conduction `K_T... |
| `L17885` | `def` | `te_general_sink_step` | Hot-sink heat rejection over step `dt` with general independent Peltier coefficient `pi_0`: `dQ_sink = dt * (pi_0 * T_amb * i_bar + (1/2) * R_TE * sq i_bar + K_TE * (T_ln - T_amb))`. |
| `L17979` | `def` | `te_isothermal_dQ_gen` | Net isothermal heat generation rate at `T_ln = T_amb = T_0` when a constant Peltier coefficient `Pi_c` need not equal `alpha_S * T_0`: `dQ_gen = (Pi_c - alpha_S * T_0) * i + R_TE * s... |
| `L17984` | `def` | `te_clausius_demon_current` | Explicit rational Clausius-demon current witness exploiting any violation `Pi_c ≠ alpha_S * T_0`: `i_demon = -(Pi_c - alpha_S * T_0) / (2 * R_TE)`. |
| `L18096` | `def` | `seebeck_linear_coeff` | Temperature-dependent affine Seebeck coefficient `alpha_S(T) = alpha_0 + alpha_1 * T`. |
| `L18100` | `def` | `peltier_kelvin_coeff` | Kelvin-consistent local Peltier coefficient `Pi(T) = alpha_S(T) * T = (alpha_0 + alpha_1 * T) * T`. |
| `L18105` | `def` | `te_thomson_coeff` | Kelvin's First Thermoelectric Relation Thomson coefficient `tau_Th(T) = T * (d alpha_S / dT) = alpha_1 * T`. |
| `L18110` | `def` | `te_alpha_bar` | Effective path-midpoint Seebeck coefficient over `[T_ln, T_amb]`: `alpha_bar(T_ln, T_amb) = alpha_0 + (1/2) * alpha_1 * (T_ln + T_amb)`. |
| `L18356` | `def` | `te_pt_v_bar` | Temperature-dependent Seebeck–Peltier–Thomson electrical branch voltage: `v_bar = alpha_bar(T_ln, T_amb) * (T_amb - T_ln) + R_TE * i_bar`. |
| `L18362` | `def` | `te_pt_cold_step` | Full cold-junction thermal step increment including local Peltier `-(alpha_0 + alpha_1 * T_ln) * T_ln * i_bar` and cold-side half-Thomson `-(1/2) * alpha_1 * (T_amb - T_ln) * T_ln * ... |
| `L18370` | `def` | `te_pt_sink_step` | Full hot-sink heat rejection over step `dt` including local Peltier `(alpha_0 + alpha_1 * T_amb) * T_amb * i_bar` and hot-side half-Thomson `-(1/2) * alpha_1 * (T_amb - T_ln) * T_amb... |
| `L18666` | `def` | `peltier_q_cool` | Net active cold-junction Peltier cooling power at cold temperature `T_c`: `Q_cool(i) = alpha_S * T_c * i - (1/2) * R_TE * sq i`. |
| `L18671` | `def` | `peltier_i_opt` | Unique optimal Peltier cooling current maximizing `peltier_q_cool`: `i_opt = (alpha_S * T_c) / R_TE`. |
| `L18676` | `def` | `peltier_q_cool_max` | Maximum attainable active Peltier cooling power: `Q_cool_max = sq (alpha_S * T_c) / (2 * R_TE)`. |
| `L18680` | `def` | `te_ioffe_Z` | Ioffe thermoelectric figure-of-merit `Z = sq alpha_S / (R_TE * K_TE)` (`[1/K]`). |
| `L18943` | `def` | `seebeck_teg_v_bar` | Seebeck thermoelectric generator (TEG) branch terminal voltage across `T_h > T_amb`: `v_bar = alpha_S * (T_h - T_amb) + R_TE * i_bar` (open-circuit voltage `alpha_S * (T_h - T_amb)`;... |
| `L18948` | `def` | `seebeck_teg_q_dot_h` | Absorbed hot-junction heat rate at `T_h`: `Q_dot_h = alpha_S * T_h * (-i_bar) - (1/2) * R_TE * sq i_bar + K_TE * (T_h - T_amb)`. |
| `L18953` | `def` | `seebeck_teg_q_dot_amb` | Rejected ambient-sink heat rate at `T_amb`: `Q_dot_amb = alpha_S * T_amb * (-i_bar) + (1/2) * R_TE * sq i_bar + K_TE * (T_h - T_amb)`. |

#### Complete Verified Theorems in Module S32 (`33 / 33` Theorems)

##### S32.1 (`#144/211`). `te_two_mul_two` (Line `17772`)
```lean
theorem te_two_mul_two : (2 : F) * 2 = 4 := by
  show ((1 : F) + 1) * (1 + 1) = (1 + 1) + (1 + 1)
  rw [mul_add, add_mul, one_mul]

```
- **Verified Specification & Physical Meaning**: Helper: `(2 : F) * 2 = 4` over any `OrderedField F`.

##### S32.2 (`#145/211`). `te_half_add_half` (Line `17777`)
```lean
theorem te_half_add_half : ((1 : F) / 2) + ((1 : F) / 2) = 1 := by
  apply eq_of_mul_right_cancel two_ne_zero
  calc (((1 : F) / 2) + ((1 : F) / 2)) * 2
    _ = ((1 : F) / 2) * 2 + ((1 : F) / 2) * 2 := add_mul _ _ 2
```
- **Verified Specification & Physical Meaning**: Helper: `((1 : F) / 2) + ((1 : F) / 2) = 1` over any `OrderedField F`.

##### S32.3 (`#146/211`). `te_half_mul_add_half_mul` (Line `17786`)
```lean
theorem te_half_mul_add_half_mul (x : F) : ((1 : F) / 2) * x + ((1 : F) / 2) * x = x := by
  rw [← add_mul, te_half_add_half, one_mul]

```
- **Verified Specification & Physical Meaning**: Helper: `((1 : F) / 2) * x + ((1 : F) / 2) * x = x` over any `OrderedField F`.

##### S32.4 (`#147/211`). `te_eq_zero_of_mul_right` (Line `17790`)
```lean
theorem te_eq_zero_of_mul_right {a k : F} (hk : k ≠ 0) (h : a * k = 0) : a = 0 := by
  apply eq_of_mul_right_cancel hk
  rw [h, zero_mul]

```
- **Verified Specification & Physical Meaning**: Helper: right cancellation to zero (`k ≠ 0 → a * k = 0 → a = 0`).

##### S32.5 (`#148/211`). `te_eq_zero_of_mul_left` (Line `17795`)
```lean
theorem te_eq_zero_of_mul_left {a k : F} (hk : k ≠ 0) (h : k * a = 0) : a = 0 := by
  apply te_eq_zero_of_mul_right hk
  rw [mul_comm, h]

```
- **Verified Specification & Physical Meaning**: Helper: left cancellation to zero (`k ≠ 0 → k * a = 0 → a = 0`).

##### S32.6 (`#149/211`). `te_neg_lt_zero_of_pos` (Line `17800`)
```lean
theorem te_neg_lt_zero_of_pos {x : F} (hx : (0 : F) < x) : -x < 0 := by
  have h := OrderedField.add_lt_add_left hx (-x)
```
- **Verified Specification & Physical Meaning**: Helper: if `0 < x`, then `-x < 0`.

##### S32.7 (`#150/211`). `te_neg_div` (Line `17806`)
```lean
theorem te_neg_div (a b : F) : -(a / b) = (-a) / b := by
  rw [div_eq_mul_inv, div_eq_mul_inv, neg_mul]

```
- **Verified Specification & Physical Meaning**: Helper: `-(a / b) = (-a) / b`.

##### S32.8 (`#151/211`). `te_sq_mul` (Line `17810`)
```lean
theorem te_sq_mul (a b : F) : sq (a * b) = sq a * sq b := by
  unfold sq
  exact mul_mul_mul_comm a b a b

```
- **Verified Specification & Physical Meaning**: Helper: `sq (a * b) = sq a * sq b`.

##### S32.9 (`#152/211`). `te_sq_neg` (Line `17815`)
```lean
theorem te_sq_neg (x : F) : sq (-x) = sq x := by
  unfold sq
  exact neg_mul_neg x x

```
- **Verified Specification & Physical Meaning**: Helper: `sq (-x) = sq x`.

##### S32.10 (`#153/211`). `te_sq_eq_zero_iff` (Line `17820`)
```lean
theorem te_sq_eq_zero_iff {x : F} : sq x = 0 ↔ x = 0 := by
  constructor
  · intro h0
    cases OrderedField.lt_trichotomy x 0 with
    | inl hlt =>
      have hne : x ≠ 0 := fun heq => OrderedField.lt_irrefl 0 (heq ▸ hlt)
```
- **Verified Specification & Physical Meaning**: Helper: `sq x = 0 ↔ x = 0` over any `OrderedField F` (constructive via `lt_trichotomy`).

##### S32.11 (`#154/211`). `te_sq_sub` (Line `17841`)
```lean
theorem te_sq_sub (a b : F) : sq (a - b) = (sq a - 2 * a * b) + sq b := by
  unfold sq
  have h2ab : a * b + b * a = 2 * a * b
```
- **Verified Specification & Physical Meaning**: Helper: `sq (a - b) = (sq a - 2 * a * b) + sq b`.

##### S32.12 (`#155/211`). `te_div_le_div_right` (Line `17860`)
```lean
theorem te_div_le_div_right {a b c : F} (hab : a ≤ b) (hc : (0 : F) < c) :
    a / c ≤ b / c
```
- **Verified Specification & Physical Meaning**: Helper: `a ≤ b → (0 : F) < c → a / c ≤ b / c`.

##### S32.13 (`#156/211`). `te_general_transport_energy_residual` (Line `17894`)
```lean
theorem te_general_transport_energy_residual
    {C_th T_0 T_1 dt pi_0 alpha_S T_ln T_amb R_TE K_TE i_bar P_load_th v_bar dQ_sink : F}
    (hv : v_bar = alpha_S * (T_amb - T_ln) + R_TE * i_bar)
    (hcold : C_th * (T_1 - T_0) =
      dt * (-pi_0 * T_ln * i_bar + ((1 : F) / 2) * R_TE * sq i_bar - K_TE * (T_ln - T_amb) + P_load_th))
    (hsink : dQ_sink =
      dt * (pi_0 * T_amb * i_bar + ((1 : F) / 2) * R_TE * sq i_bar + K_TE * (T_ln - T_amb))) :
    (C_th * (T_1 - T_0) + dQ_sink - dt * P_load_th) - dt * v_bar * i_bar =
      dt * (pi_0 - alpha_S) * (T_amb - T_ln) * i_bar
```
- **Verified Specification & Physical Meaning**: **Theorem 32.1a (`te_general_transport_energy_residual`)**: Exact algebraic energy-conservation discrepancy for general independent Seebeck `alpha_S` and Peltier `pi_0`: `(C_th * (T_1 - T_0) + dQ_sink - dt * P_load_th) - dt * v_bar * i_bar = dt * (pi_0 - alpha_S) * (T_amb - T_ln) * i_bar`. Joule heating `(1/2 + 1/2) R_TE i_bar^2`, Fourier conduction `± K_TE (T_ln - T_amb)`, and external thermal load `± dt P_load_th` cancel identically, isolating the pure Kelvin reciprocity residual!

##### S32.14 (`#157/211`). `te_kelvin_second_relation_iff_first_law` (Line `17949`)
```lean
theorem te_kelvin_second_relation_iff_first_law
    {C_th T_0 T_1 dt pi_0 alpha_S T_ln T_amb R_TE K_TE i_bar P_load_th v_bar dQ_sink : F}
    (hv : v_bar = alpha_S * (T_amb - T_ln) + R_TE * i_bar)
    (hcold : C_th * (T_1 - T_0) =
      dt * (-pi_0 * T_ln * i_bar + ((1 : F) / 2) * R_TE * sq i_bar - K_TE * (T_ln - T_amb) + P_load_th))
    (hsink : dQ_sink =
      dt * (pi_0 * T_amb * i_bar + ((1 : F) / 2) * R_TE * sq i_bar + K_TE * (T_ln - T_amb)))
    (hT_ne : T_amb ≠ T_ln) (hi_ne : i_bar ≠ 0) (hdt_ne : dt ≠ 0) :
    C_th * (T_1 - T_0) + dQ_sink - dt * P_load_th = dt * v_bar * i_bar ↔ pi_0 = alpha_S
```
- **Verified Specification & Physical Meaning**: **Theorem 32.1b (`te_kelvin_second_relation_iff_first_law`)**: Emergent Kelvin Second Thermoelectric Relation (`Pi(T) = alpha_S * T`, i.e. `pi_0 = alpha_S`) WITHOUT Onsager reciprocity! For any non-isothermal active transport step (`T_amb ≠ T_ln`, `i_bar ≠ 0`, `dt ≠ 0`), total thermal + hot-sink energy change `C_th * (T_1 - T_0) + dQ_sink - dt * P_load_th` equals electrical work `dt * v_bar * i_bar` IF AND ONLY IF `pi_0 = alpha_S`!

##### S32.15 (`#158/211`). `te_clausius_demon_eval` (Line `17991`)
```lean
theorem te_clausius_demon_eval {Pi_c alpha_S T_0 R_TE : F} (hR_ne : R_TE ≠ 0) :
    te_isothermal_dQ_gen Pi_c alpha_S T_0 R_TE
      (te_clausius_demon_current Pi_c alpha_S T_0 R_TE) =
      -(sq (Pi_c - alpha_S * T_0) / (4 * R_TE))
```
- **Verified Specification & Physical Meaning**: **Theorem 32.1c (`te_clausius_demon_eval`)**: Evaluating `te_isothermal_dQ_gen` at the rational demon witness `i_demon = -(Pi_c - alpha_S * T_0) / (2 * R_TE)` (`R_TE ≠ 0`) yields strictly negative quadratic heat generation `-(sq (Pi_c - alpha_S * T_0) / (4 * R_TE))`.

##### S32.16 (`#159/211`). `te_clausius_demon_witness_if_kelvin_violated` (Line `18046`)
```lean
theorem te_clausius_demon_witness_if_kelvin_violated
    {Pi_c alpha_S T_0 R_TE : F} (hR : (0 : F) < R_TE) (_hT0 : (0 : F) < T_0) :
    (Pi_c ≠ alpha_S * T_0 →
      te_isothermal_dQ_gen Pi_c alpha_S T_0 R_TE
        (te_clausius_demon_current Pi_c alpha_S T_0 R_TE) < 0) ∧
    ((∀ i : F, (0 : F) ≤ te_isothermal_dQ_gen Pi_c alpha_S T_0 R_TE i) ↔
      Pi_c = alpha_S * T_0)
```
- **Verified Specification & Physical Meaning**: **Theorem 32.1d (`te_clausius_demon_witness_if_kelvin_violated`)**: Clausius Positivity Characterization of Kelvin's Second Relation at Isothermal `T_0 > 0` (`R_TE > 0`): 1. Whenever `Pi_c ≠ alpha_S * T_0`, the explicit rational demon current `i_demon = -(Pi_c - alpha_S * T_0) / (2 * R_TE)` produces `dQ_gen < 0` (spontaneous isothermal cooling + heat disappearance, violating Clausius positivity); 2. Isothermal heat generation satisfies `0 ≤ dQ_gen(i)` for ALL currents `i : F` IF AND ONLY IF `Pi_c = alpha_S * T_0`! Proved purely constructively via `OrderedField.lt_trichotomy` (zero `Classical.choice`).

##### S32.17 (`#160/211`). `te_alpha_bar_mul_two` (Line `18114`)
```lean
theorem te_alpha_bar_mul_two (alpha_0 alpha_1 T_ln T_amb : F) :
    te_alpha_bar alpha_0 alpha_1 T_ln T_amb * 2 = alpha_0 * 2 + alpha_1 * (T_ln + T_amb)
```
- **Verified Specification & Physical Meaning**: Helper: `te_alpha_bar alpha_0 alpha_1 T_ln T_amb * 2 = alpha_0 * 2 + alpha_1 * (T_ln + T_amb)`.

##### S32.18 (`#161/211`). `te_thomson_integral_identity` (Line `18137`)
```lean
theorem te_thomson_integral_identity (alpha_0 alpha_1 T_ln T_amb : F) :
    ((alpha_0 + alpha_1 * T_amb) * T_amb - (alpha_0 + alpha_1 * T_ln) * T_ln -
        ((1 : F) / 2) * alpha_1 * (sq T_amb - sq T_ln) =
      te_alpha_bar alpha_0 alpha_1 T_ln T_amb * (T_amb - T_ln)) ∧
    (-(alpha_0 + alpha_1 * T_ln) * T_ln - ((1 : F) / 2) * alpha_1 * (T_amb - T_ln) * T_ln =
      -(te_alpha_bar alpha_0 alpha_1 T_ln T_amb) * T_ln) ∧
    ((alpha_0 + alpha_1 * T_amb) * T_amb - ((1 : F) / 2) * alpha_1 * (T_amb - T_ln) * T_amb =
      te_alpha_bar alpha_0 alpha_1 T_ln T_amb * T_amb)
```
- **Verified Specification & Physical Meaning**: **Theorem 32.2a (`te_thomson_integral_identity`)**: Exact Discrete Peltier–Thomson Integral & Half-Thomson Interfacial Split Identities: For `alpha_S(T) = alpha_0 + alpha_1 * T`, `Pi(T) = alpha_S(T) * T`, and Kelvin's First Relation Thomson coefficient `tau_Th(T) = alpha_1 * T`: 1. Net Peltier difference minus bulk Thomson integral equals exact open-circuit Seebeck EMF: `(alpha_0 + alpha_1 * T_amb) * T_amb - (alpha_0 + alpha_1 * T_ln) * T_ln - (1/2) * alpha_1 * (sq T_amb - sq T_ln) = alpha_bar(T_ln, T_amb) * (T_amb - T_ln)`; 2. Cold-junction half-Thomson interfacial absorption: `-(alpha_0 + alpha_1 * T_ln) * T_ln - (1/2) * alpha_1 * (T_amb - T_ln) * T_ln = -alpha_bar(T_ln, T_amb) * T_ln`; 3. Hot-sink half-Thomson interfacial absorption: `(alpha_0 + alpha_1 * T_amb) * T_amb - (1/2) * alpha_1 * (T_amb - T_ln) * T_amb = alpha_bar(T_ln, T_amb) * T_amb`.

##### S32.19 (`#162/211`). `te_thomson_interfacial_sum_eq_bulk_integral` (Line `18288`)
```lean
theorem te_thomson_interfacial_sum_eq_bulk_integral (alpha_1 T_ln T_amb : F) :
    ((1 : F) / 2) * alpha_1 * (T_amb - T_ln) * T_ln +
      ((1 : F) / 2) * alpha_1 * (T_amb - T_ln) * T_amb =
    ((1 : F) / 2) * alpha_1 * (sq T_amb - sq T_ln)
```
- **Verified Specification & Physical Meaning**: **Theorem 32.2b (`te_thomson_interfacial_sum_eq_bulk_integral`)**: The cold-side Thomson absorption `(1/2) * alpha_1 * (T_amb - T_ln) * T_ln` plus hot-side Thomson absorption `(1/2) * alpha_1 * (T_amb - T_ln) * T_amb` equals the exact bulk Thomson integral `∫_{T_ln}^{T_amb} (alpha_1 * T) dT = (1/2) * alpha_1 * (sq T_amb - sq T_ln)`.

##### S32.20 (`#163/211`). `te_kelvin_first_relation_iff_emf_balance` (Line `18308`)
```lean
theorem te_kelvin_first_relation_iff_emf_balance
    {alpha_0 alpha_1 tau_1 T_ln T_amb : F}
    (hTln : (0 : F) < T_ln) (hTamb : (0 : F) < T_amb) (hT_ne : T_amb ≠ T_ln) :
    (alpha_0 + alpha_1 * T_amb) * T_amb - (alpha_0 + alpha_1 * T_ln) * T_ln -
        ((1 : F) / 2) * tau_1 * (sq T_amb - sq T_ln) =
      te_alpha_bar alpha_0 alpha_1 T_ln T_amb * (T_amb - T_ln) ↔
    tau_1 = alpha_1
```
- **Verified Specification & Physical Meaning**: **Theorem 32.2c (`te_kelvin_first_relation_iff_emf_balance`)**: Emergent Kelvin First Thermoelectric Relation (`tau_Th(T) = T * d(alpha_S)/dT = alpha_1 * T`) WITHOUT Onsager reciprocity! For a general linear Thomson coefficient `tau_Th(T) = tau_1 * T` across distinct positive temperatures `0 < T_ln`, `0 < T_amb`, `T_amb ≠ T_ln`, net Peltier heat minus bulk Thomson heat `(alpha_0 + alpha_1 * T_amb) * T_amb - (alpha_0 + alpha_1 * T_ln) * T_ln - (1/2) * tau_1 * (sq T_amb - sq T_ln)` equals the Seebeck open-circuit EMF `te_alpha_bar alpha_0 alpha_1 T_ln T_amb * (T_amb - T_ln)` IF AND ONLY IF `tau_1 = alpha_1`!

##### S32.21 (`#164/211`). `te_peltier_thomson_effective_alpha_bar_forms` (Line `18378`)
```lean
theorem te_peltier_thomson_effective_alpha_bar_forms
    (dt alpha_0 alpha_1 T_ln T_amb R_TE K_TE i_bar P_load_th : F) :
    (te_pt_cold_step dt alpha_0 alpha_1 T_ln T_amb R_TE K_TE i_bar P_load_th =
      dt * (-(te_alpha_bar alpha_0 alpha_1 T_ln T_amb) * T_ln * i_bar +
            ((1 : F) / 2) * R_TE * sq i_bar - K_TE * (T_ln - T_amb) + P_load_th)) ∧
    (te_pt_sink_step dt alpha_0 alpha_1 T_ln T_amb R_TE K_TE i_bar =
      dt * (te_alpha_bar alpha_0 alpha_1 T_ln T_amb * T_amb * i_bar +
            ((1 : F) / 2) * R_TE * sq i_bar + K_TE * (T_ln - T_amb)))
```
- **Verified Specification & Physical Meaning**: **Theorem 32.3a (`te_peltier_thomson_effective_alpha_bar_forms`)**: Exact reduction of the coupled Peltier + Thomson cold-junction and hot-sink heat steps to effective `te_alpha_bar` Peltier transport (`-alpha_bar * T_ln * i_bar` and `+alpha_bar * T_amb * i_bar`).

##### S32.22 (`#165/211`). `te_peltier_thomson_step_first_law` (Line `18403`)
```lean
theorem te_peltier_thomson_step_first_law
    {C_th T_0 T_1 dt alpha_0 alpha_1 T_ln T_amb R_TE K_TE i_bar P_load_th v_bar dQ_sink : F}
    (hv : v_bar = te_pt_v_bar alpha_0 alpha_1 T_ln T_amb R_TE i_bar)
    (hcold : C_th * (T_1 - T_0) =
      te_pt_cold_step dt alpha_0 alpha_1 T_ln T_amb R_TE K_TE i_bar P_load_th)
    (hsink : dQ_sink =
      te_pt_sink_step dt alpha_0 alpha_1 T_ln T_amb R_TE K_TE i_bar) :
    C_th * (T_1 - T_0) + dQ_sink - dt * P_load_th = dt * v_bar * i_bar
```
- **Verified Specification & Physical Meaning**: **Theorem 32.3b (`te_peltier_thomson_step_first_law`)**: Exact Discrete First Law of Thermodynamics for Coupled Seebeck–Peltier–Thomson Transport (ZERO First-Law axioms assumed!): From the branch voltage `v_bar`, cold-junction Peltier–Thomson balance `C_th * (T_1 - T_0)`, and hot-sink rejection `dQ_sink`, total thermal + sink energy change equals electrical work identically: `C_th * (T_1 - T_0) + dQ_sink - dt * P_load_th = dt * v_bar * i_bar`.

##### S32.23 (`#166/211`). `te_reversible_peltier_thomson_entropy_cancellation` (Line `18433`)
```lean
theorem te_reversible_peltier_thomson_entropy_cancellation
    {C_th T_0 T_1 dt alpha_0 alpha_1 T_ln T_amb R_TE K_TE i_bar P_load_th dQ_sink : F}
    (hcold : C_th * (T_1 - T_0) =
      te_pt_cold_step dt alpha_0 alpha_1 T_ln T_amb R_TE K_TE i_bar P_load_th)
    (hsink : dQ_sink =
      te_pt_sink_step dt alpha_0 alpha_1 T_ln T_amb R_TE K_TE i_bar)
    (hTln : (0 : F) < T_ln) (hTamb : (0 : F) < T_amb) :
    let alpha_bar := te_alpha_bar alpha_0 alpha_1 T_ln T_amb
```
- **Verified Specification & Physical Meaning**: **Theorem 32.3c (`te_reversible_peltier_thomson_entropy_cancellation`)**: Exact Discrete Logarithmic-Mean Reversible Peltier–Thomson Entropy Cancellation & Clausius Decomposition: 1. Reversible Peltier + Thomson entropy fluxes cancel identically across `(T_ln, T_amb)`: `(-alpha_bar * T_ln * i_bar) / T_ln + (alpha_bar * T_amb * i_bar) / T_amb = 0` even during active sub-ambient refrigeration `T_1 < T_0 ≤ T_amb`; 2. Total step universe entropy production reduces purely to irreversible Joule + Fourier terms: `C_th * (T_1 - T_0) / T_ln + dQ_sink / T_amb - dt * P_load_th / T_ln = dt * ((1/2) * R_TE * sq i_bar * (1 / T_ln + 1 / T_amb) + K_TE * sq (T_ln - T_amb) / (T_ln * T_amb))`!

##### S32.24 (`#167/211`). `te_clausius_entropy_nonneg` (Line `18565`)
```lean
theorem te_clausius_entropy_nonneg
    {C_th T_0 T_1 dt alpha_0 alpha_1 T_ln T_amb R_TE K_TE i_bar P_load_th dQ_sink : F}
    (hcold : C_th * (T_1 - T_0) =
      te_pt_cold_step dt alpha_0 alpha_1 T_ln T_amb R_TE K_TE i_bar P_load_th)
    (hsink : dQ_sink =
      te_pt_sink_step dt alpha_0 alpha_1 T_ln T_amb R_TE K_TE i_bar)
    (hdt : (0 : F) ≤ dt) (hR : (0 : F) ≤ R_TE) (hK : (0 : F) ≤ K_TE)
    (hTln : (0 : F) < T_ln) (hTamb : (0 : F) < T_amb) :
    (0 : F) ≤ C_th * (T_1 - T_0) / T_ln + dQ_sink / T_amb - dt * P_load_th / T_ln
```
- **Verified Specification & Physical Meaning**: **Theorem 32.3d (`te_clausius_entropy_nonneg`)**: Emergent Discrete Second Law of Thermodynamics for Coupled Seebeck–Peltier–Thomson Transport (ZERO Second-Law axioms assumed!): Whenever `0 ≤ dt`, `0 ≤ R_TE`, `0 ≤ K_TE`, `0 < T_ln`, and `0 < T_amb`, total universe entropy production is unconditionally non-negative: `0 ≤ C_th * (T_1 - T_0) / T_ln + dQ_sink / T_amb - dt * P_load_th / T_ln`!

##### S32.25 (`#168/211`). `te_clausius_entropy_strict_pos` (Line `18595`)
```lean
theorem te_clausius_entropy_strict_pos
    {C_th T_0 T_1 dt alpha_0 alpha_1 T_ln T_amb R_TE K_TE i_bar P_load_th dQ_sink : F}
    (hcold : C_th * (T_1 - T_0) =
      te_pt_cold_step dt alpha_0 alpha_1 T_ln T_amb R_TE K_TE i_bar P_load_th)
    (hsink : dQ_sink =
      te_pt_sink_step dt alpha_0 alpha_1 T_ln T_amb R_TE K_TE i_bar)
    (hdt : (0 : F) < dt) (hR : (0 : F) ≤ R_TE) (hK : (0 : F) ≤ K_TE)
    (hTln : (0 : F) < T_ln) (hTamb : (0 : F) < T_amb)
    (hActive : (0 < R_TE ∧ i_bar ≠ 0) ∨ (0 < K_TE ∧ T_ln ≠ T_amb)) :
    (0 : F) < C_th * (T_1 - T_0) / T_ln + dQ_sink / T_amb - dt * P_load_th / T_ln
```
- **Verified Specification & Physical Meaning**: **Theorem 32.3e (`te_clausius_entropy_strict_pos`)**: Strict Irreversibility of Active Thermoelectric Transport: Whenever `0 < dt`, `0 < T_ln`, `0 < T_amb`, `0 ≤ R_TE`, `0 ≤ K_TE`, and either `(0 < R_TE ∧ i_bar ≠ 0)` or `(0 < K_TE ∧ T_ln ≠ T_amb)`, universe entropy production is strictly positive (`0 < ΔS_univ`).

##### S32.26 (`#169/211`). `te_subambient_cooling_sink_entropy_export` (Line `18639`)
```lean
theorem te_subambient_cooling_sink_entropy_export
    {C_th T_0 T_1 dt alpha_0 alpha_1 T_ln T_amb R_TE K_TE i_bar dQ_sink : F}
    (hcold : C_th * (T_1 - T_0) =
      te_pt_cold_step dt alpha_0 alpha_1 T_ln T_amb R_TE K_TE i_bar 0)
    (hsink : dQ_sink =
      te_pt_sink_step dt alpha_0 alpha_1 T_ln T_amb R_TE K_TE i_bar)
    (hC : (0 : F) < C_th) (hCool : T_1 < T_0)
    (hdt : (0 : F) ≤ dt) (hR : (0 : F) ≤ R_TE) (hK : (0 : F) ≤ K_TE)
    (hTln : (0 : F) < T_ln) (hTamb : (0 : F) < T_amb) :
    ((0 : F) < C_th * (T_0 - T_1) / T_ln) ∧
    (C_th * (T_0 - T_1) / T_ln ≤ dQ_sink / T_amb)
```
- **Verified Specification & Physical Meaning**: **Theorem 32.3f (`te_subambient_cooling_sink_entropy_export`)**: Active Sub-Ambient Refrigeration Entropy Export (`T_1 < T_0 ≤ T_amb`, `P_load_th = 0`): When Peltier–Thomson cooling actively lowers the cold-junction temperature (`T_1 < T_0` with `0 < C_th`), the cold node loses entropy (`0 < C_th * (T_0 - T_1) / T_ln`), while hot-sink entropy rejection `dQ_sink / T_amb` dominates (`C_th * (T_0 - T_1) / T_ln ≤ dQ_sink / T_amb`) so the Second Law holds without contradiction!

##### S32.27 (`#170/211`). `peltier_q_cool_completing_square` (Line `18686`)
```lean
theorem peltier_q_cool_completing_square
    {alpha_S T_c R_TE : F} (i : F) (hR_ne : R_TE ≠ 0) :
    peltier_q_cool alpha_S T_c R_TE i =
      peltier_q_cool_max alpha_S T_c R_TE -
        ((1 : F) / 2) * R_TE * sq (i - peltier_i_opt alpha_S T_c R_TE)
```
- **Verified Specification & Physical Meaning**: **Theorem 32.4a (`peltier_q_cool_completing_square`)**: Exact completing-the-square identity for active Peltier cooling capacity (`R_TE ≠ 0`): `peltier_q_cool alpha_S T_c R_TE i = peltier_q_cool_max alpha_S T_c R_TE - (1/2) * R_TE * sq (i - peltier_i_opt alpha_S T_c R_TE)`.

##### S32.28 (`#171/211`). `peltier_q_cool_unique_max` (Line `18736`)
```lean
theorem peltier_q_cool_unique_max
    {alpha_S T_c R_TE : F} (hR : (0 : F) < R_TE) :
    (peltier_q_cool alpha_S T_c R_TE (peltier_i_opt alpha_S T_c R_TE) =
      peltier_q_cool_max alpha_S T_c R_TE) ∧
    (∀ i : F, peltier_q_cool alpha_S T_c R_TE i ≤ peltier_q_cool_max alpha_S T_c R_TE) ∧
    (∀ i : F,
      peltier_q_cool alpha_S T_c R_TE i = peltier_q_cool_max alpha_S T_c R_TE ↔
        i = peltier_i_opt alpha_S T_c R_TE)
```
- **Verified Specification & Physical Meaning**: **Theorem 32.4b (`peltier_q_cool_unique_max`)**: Unique Global Maximum of Active Peltier Cooling Capacity (`0 < R_TE`): 1. Evaluating at `i_opt = alpha_S * T_c / R_TE` attains `Q_cool_max = sq (alpha_S * T_c) / (2 * R_TE)`; 2. For all `i : F`, `peltier_q_cool alpha_S T_c R_TE i ≤ peltier_q_cool_max alpha_S T_c R_TE`; 3. Equality holds IF AND ONLY IF `i = peltier_i_opt alpha_S T_c R_TE`!

##### S32.29 (`#172/211`). `peltier_ioffe_max_cooling_bound` (Line `18800`)
```lean
theorem peltier_ioffe_max_cooling_bound
    {C_th T_c T_amb dt alpha_S R_TE K_TE i_bar : F}
    (hcold : C_th * (T_c - T_c) =
      dt * (-alpha_S * T_c * i_bar + ((1 : F) / 2) * R_TE * sq i_bar - K_TE * (T_c - T_amb) + 0))
    (hR : (0 : F) < R_TE) (hK : (0 : F) < K_TE) (hdt_ne : dt ≠ 0) :
    (T_amb - T_c ≤ sq (alpha_S * T_c) / (2 * R_TE * K_TE)) ∧
    (T_amb - T_c = sq (alpha_S * T_c) / (2 * R_TE * K_TE) ↔
      i_bar = peltier_i_opt alpha_S T_c R_TE) ∧
    ((0 : F) < T_c →
      (T_amb - T_c) / T_c ≤ (te_ioffe_Z alpha_S R_TE K_TE * T_c) / 2)
```
- **Verified Specification & Physical Meaning**: **Theorem 32.4c (`peltier_ioffe_max_cooling_bound`)**: Exact Ioffe Maximum Peltier Temperature Depression Bound (`ΔT_max`): At zero external heat load (`P_load_th = 0`) and steady cold temperature `T_1 = T_0 = T_c` (`K_TE > 0`, `R_TE > 0`, `dt ≠ 0`): 1. `T_amb - T_c ≤ sq (alpha_S * T_c) / (2 * R_TE * K_TE)`, with equality iff `i_bar = peltier_i_opt alpha_S T_c R_TE`; 2. For `0 < T_c`, normalized cooling depression satisfies the dimensionless Ioffe `Z * T_c / 2` bound: `(T_amb - T_c) / T_c ≤ (te_ioffe_Z alpha_S R_TE K_TE * T_c) / 2`!

##### S32.30 (`#173/211`). `peltier_subambient_steady_state_witness` (Line `18895`)
```lean
theorem peltier_subambient_steady_state_witness
    {alpha_S T_c R_TE K_TE : F} (C_th dt : F)
    (hAlpha_ne : alpha_S ≠ 0) (hTc : (0 : F) < T_c)
    (hR : (0 : F) < R_TE) (hK : (0 : F) < K_TE) :
    let i_opt := peltier_i_opt alpha_S T_c R_TE
```
- **Verified Specification & Physical Meaning**: **Theorem 32.4d (`peltier_subambient_steady_state_witness`)**: Constructive Sub-Ambient Refrigeration Witness (`T_c < T_amb`): For any `alpha_S ≠ 0`, `0 < T_c`, `0 < R_TE`, `0 < K_TE`, driving `i_opt = peltier_i_opt alpha_S T_c R_TE` achieves strict sub-ambient cooling `T_c < T_amb` at steady state with zero external heat load, attaining the exact Ioffe maximum `T_amb - T_c = sq (alpha_S * T_c) / (2 * R_TE * K_TE) > 0`!

##### S32.31 (`#174/211`). `seebeck_teg_power_and_entropy_balance` (Line `18964`)
```lean
theorem seebeck_teg_power_and_entropy_balance
    {alpha_S T_h T_amb R_TE K_TE i_bar v_bar P_out Q_dot_h Q_dot_amb : F}
    (hv : v_bar = alpha_S * (T_h - T_amb) + R_TE * i_bar)
    (hP : P_out = -v_bar * i_bar)
    (hQh : Q_dot_h = alpha_S * T_h * (-i_bar) - ((1 : F) / 2) * R_TE * sq i_bar + K_TE * (T_h - T_amb))
    (hQa : Q_dot_amb = alpha_S * T_amb * (-i_bar) + ((1 : F) / 2) * R_TE * sq i_bar + K_TE * (T_h - T_amb))
    (hTh : (0 : F) < T_h) (hTamb : (0 : F) < T_amb) :
    (P_out = Q_dot_h - Q_dot_amb) ∧
    (Q_dot_amb / T_amb - Q_dot_h / T_h =
      ((1 : F) / 2) * R_TE * sq i_bar * ((1 : F) / T_h + (1 : F) / T_amb) +
        K_TE * sq (T_h - T_amb) / (T_h * T_amb)) ∧
    (Q_dot_h * (T_h - T_amb) - P_out * T_h =
      (T_h * T_amb) * (Q_dot_amb / T_amb - Q_dot_h / T_h))
```
- **Verified Specification & Physical Meaning**: **Theorem 32.5a (`seebeck_teg_power_and_entropy_balance`)**: Exact Seebeck TEG Steady-State Power Conservation, Entropy Production Rate, and Gouy–Stodola Carnot Work-Deficit Identity (`0 < T_amb`, `0 < T_h`): 1. First-Law rate identity: `P_out = -v_bar * i_bar = Q_dot_h - Q_dot_amb`; 2. Irreversible TEG entropy production rate: `Q_dot_amb / T_amb - Q_dot_h / T_h = (1/2) * R_TE * sq i_bar * (1 / T_h + 1 / T_amb) + K_TE * sq (T_h - T_amb) / (T_h * T_amb)`; 3. Exact Gouy–Stodola Carnot deficit: `Q_dot_h * (T_h - T_amb) - P_out * T_h = (T_h * T_amb) * (Q_dot_amb / T_amb - Q_dot_h / T_h)`.

##### S32.32 (`#175/211`). `te_seebeck_carnot_efficiency_bound` (Line `19098`)
```lean
theorem te_seebeck_carnot_efficiency_bound
    {alpha_S T_h T_amb R_TE K_TE i_bar v_bar P_out Q_dot_h Q_dot_amb : F}
    (hv : v_bar = alpha_S * (T_h - T_amb) + R_TE * i_bar)
    (hP : P_out = -v_bar * i_bar)
    (hQh : Q_dot_h = alpha_S * T_h * (-i_bar) - ((1 : F) / 2) * R_TE * sq i_bar + K_TE * (T_h - T_amb))
    (hQa : Q_dot_amb = alpha_S * T_amb * (-i_bar) + ((1 : F) / 2) * R_TE * sq i_bar + K_TE * (T_h - T_amb))
    (hTamb : (0 : F) < T_amb) (hTh_gt : T_amb < T_h)
    (hR : (0 : F) ≤ R_TE) (hK : (0 : F) ≤ K_TE)
    (hP_pos : (0 : F) < P_out) (hQh_pos : (0 : F) < Q_dot_h) :
    (Q_dot_h / T_h ≤ Q_dot_amb / T_amb) ∧
    (P_out * T_h ≤ Q_dot_h * (T_h - T_amb)) ∧
    (P_out / Q_dot_h ≤ (T_h - T_amb) / T_h) ∧
    ((0 < R_TE ∨ 0 < K_TE) →
      P_out * T_h < Q_dot_h * (T_h - T_amb) ∧
      P_out / Q_dot_h < (T_h - T_amb) / T_h)
```
- **Verified Specification & Physical Meaning**: **Theorem 32.5b (`te_seebeck_carnot_efficiency_bound`)**: Seebeck Thermoelectric Generator (TEG) Carnot Efficiency Upper Bound (ZERO Second-Law axioms assumed!): For a heated junction `T_h > T_amb > 0` delivering positive electrical output power `P_out = -v_bar * i_bar > 0` from absorbed hot-side heat rate `Q_dot_h = alpha_S * T_h * (-i_bar) - (1/2) * R_TE * sq i_bar + K_TE * (T_h - T_amb) > 0` (`0 ≤ R_TE`, `0 ≤ K_TE`): 1. Emergent Clausius inequality: `Q_dot_h / T_h ≤ Q_dot_amb / T_amb`; 2. Cross-multiplied Carnot bound: `P_out * T_h ≤ Q_dot_h * (T_h - T_amb)`; 3. Dimensionless Carnot efficiency bound: `P_out / Q_dot_h ≤ (T_h - T_amb) / T_h`; 4. Strict sub-Carnot inequality (`P_out * T_h < Q_dot_h * (T_h - T_amb)` and `P_out / Q_dot_h < (T_h - T_amb) / T_h`) whenever `0 < R_TE ∨ 0 < K_TE`!

##### S32.33 (`#176/211`). `seebeck_teg_matched_load_witness` (Line `19196`)
```lean
theorem seebeck_teg_matched_load_witness
    {alpha_S T_h T_amb R_TE K_TE : F}
    (hAlpha_ne : alpha_S ≠ 0) (hTamb : (0 : F) < T_amb) (hTh_gt : T_amb < T_h)
    (hR : (0 : F) < R_TE) (hK : (0 : F) ≤ K_TE) :
    let i_mp := -(alpha_S * (T_h - T_amb)) / (2 * R_TE)
```
- **Verified Specification & Physical Meaning**: **Theorem 32.5c (`seebeck_teg_matched_load_witness`)**: Constructive Matched-Load Seebeck TEG Witness (`i_mp = -(alpha_S * (T_h - T_amb)) / (2 * R_TE)`): Whenever `alpha_S ≠ 0`, `0 < T_amb`, `T_amb < T_h`, `0 < R_TE`, and `0 ≤ K_TE`, the matched load operating point delivers strictly positive electrical power `P_out = sq (alpha_S * (T_h - T_amb)) / (4 * R_TE) > 0`, absorbs strictly positive hot-junction heat `Q_dot_h > 0`, and obeys the strict sub-Carnot efficiency bound `P_out / Q_dot_h < (T_h - T_amb) / T_h`!

### Module S33: Universal 17-Domain Quantum-Electro-Opto-Nonreciprocal-Thermoelectric-Mechano-Acoustic-Electrochemical Synthesis (Lines `19288–22555`)

- **Scope**: `35` machine-verified theorems and `66` structures/definitions.
- **Physical & Mathematical Synthesis**: Module S33 is the capstone of the Interactive Multiphysics Simulator Track: `Multiphysics17NetworkStep` unites all 14 domains of Module S29 with **Domain 15** (optoelectronic PV/Würfel LED/isolated optocoupler p-n junctions), **Domain 16** (`N_gyr` 2-port Lorentz–Hall gyrators and `N_circ` 3-port chiral circulators projected onto arbitrary graph edges via Fubini cochain incidence maps), and **Domain 17** (temperature-dependent Seebeck–Peltier–Thomson thermoelectric legs with independent cold/hot thermal nodes). It proves network-wide vanishing of all non-reciprocal Hall & circulator skew power (`W_hall_circ_skew = 0`, `Theorem 33.1`), simultaneous balance of all 4 coupled multi-domain subsystems (`Theorem 33.2`), exact global **17-Domain First-Law Energy Conservation** (`Theorem 33.3`), strict passive decay of non-thermal free energy and isolated radiative/closed-cavity adiabatic invariance (`Theorems 33.4a–b`), network-wide cancellation of reversible Peltier–Thomson entropy (`mp17_step_te_rev_entropy S = 0`) yielding the **17-Domain Clausius Second Law** (`Theorem 33.5a`), and the **17-Domain Gouy–Stodola Exergy / Availability Decay Law** (`Theorem 33.5b`).

#### Structures & Constitutive Definitions in Module S33 (`66` Declarations)

| Line | Kind | Identifier | Role / Mathematical Definition |
| :--- | :--- | :--- | :--- |
| `L19322` | `def` | `mp17_opto_depletion_energy` | Concrete nonlinear p-n / PIN optoelectronic junction depletion capacitance energy `U_opto(q) = inv2C_j0 * q^2 + (alpha_j4 * q^4) / 4`. |
| `L19326` | `def` | `mp17_opto_depletion_vbar` | Exact secant internal p-n / PIN junction voltage for `mp17_opto_depletion_energy`. |
| `L19475` | `def` | `mp17_seebeck_thomson_potential` | Temperature-dependent Kelvin–Thomson thermoelectric potential `Ψ_S(T) = α₀ * T + (k_thomson * T^2) / 2` (incorporating Thomson gradient `dα/dT = k_thomson`). |
| `L19479` | `def` | `mp17_seebeck_thomson_alpha_bar` | Exact secant Seebeck–Thomson coefficient `α_bar(T_ln, T_amb) = α₀ + (k_thomson * (T_ln + T_amb)) / 2`. |
| `L19531` | `structure` | `Multiphysics17NetworkStep` | Universal 17-Domain discrete multiphysics network step across an arbitrary directed multigraph `G : CircuitGraph V E`, derived strictly from local KCL (`divergence G i_bar = 0`), Far... |
| `L19916` | `abbrev` | `mp17_NetworkStep` | Prefixed `mp17_` alias for `Multiphysics17NetworkStep`. |
| `L19921` | `abbrev` | `multiphysics17_NetworkStep` | Prefixed `multiphysics17_` alias for `Multiphysics17NetworkStep`. |
| `L19927` | `def` | `mp17_stored_em` | Prefixed `multiphysics17_` alias for `Multiphysics17NetworkStep`. -/ abbrev multiphysics17_NetworkStep {V E T M N_yee N_gyr N_circ : Nat} (G : CircuitGraph V E) := Multiphysics17Netw... |
| `L19934` | `def` | `mp17_stored_quantum_jj` | def mp17_stored_quantum_jj {E : Nat} (u_jj : Fin E → F) : F :=   finSum E u_jj  |
| `L19937` | `def` | `mp17_stored_mech` | def mp17_stored_mech {E : Nat} (u_mech : Fin E → F) : F :=   finSum E u_mech  |
| `L19940` | `def` | `mp17_stored_piezo_ac` | def mp17_stored_piezo_ac {E : Nat} (u_piezo_ac : Fin E → F) : F :=   finSum E u_piezo_ac  |
| `L19943` | `def` | `mp17_stored_chem_dl` | def mp17_stored_chem_dl {E : Nat} (u_chem u_dl : Fin E → F) : F :=   finSum E u_chem + finSum E u_dl  |
| `L19946` | `def` | `mp17_stored_opto_cap` | def mp17_stored_opto_cap {E : Nat} (u_opto_cap : Fin E → F) : F :=   finSum E u_opto_cap  |
| `L19949` | `def` | `mp17_stored_thermal` | def mp17_stored_thermal {E : Nat} (C_th T_node : Fin E → F) : F :=   finSum E (fun e => C_th e * T_node e)  |
| `L19952` | `def` | `mp17_stored_te_thermal` | def mp17_stored_te_thermal {E : Nat} (C_te_th T_te : Fin E → F) : F :=   finSum E (fun e => C_te_th e * T_te e)  |
| `L19955` | `def` | `mp17_stored_nonthermal_0` | def mp17_stored_nonthermal_0 {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}     (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) |
| `L19965` | `def` | `mp17_stored_nonthermal_1` | def mp17_stored_nonthermal_1 {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}     (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) |
| `L19975` | `def` | `mp17_stored_total_0` | def mp17_stored_total_0 {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}     (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) |
| `L19981` | `def` | `mp17_stored_total_1` | def mp17_stored_total_1 {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}     (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) |
| `L19987` | `def` | `mp17_delta_stored_total` | def mp17_delta_stored_total {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}     (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) |
| `L19992` | `def` | `mp17_step_joule` | def mp17_step_joule {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}     (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) |
| `L19997` | `def` | `mp17_step_diode_diss` | def mp17_step_diode_diss {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}     (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) |
| `L20002` | `def` | `mp17_step_barkhausen` | def mp17_step_barkhausen {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}     (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) |
| `L20007` | `def` | `mp17_step_bertotti` | def mp17_step_bertotti {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}     (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) |
| `L20013` | `def` | `mp17_step_mosfet_diss` | def mp17_step_mosfet_diss {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}     (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) |
| `L20018` | `def` | `mp17_step_memristor_diss` | def mp17_step_memristor_diss {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}     (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) |
| `L20023` | `def` | `mp17_step_elec6_diss` | def mp17_step_elec6_diss {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}     (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) |
| `L20029` | `def` | `mp17_step_josephson_qp_diss` | def mp17_step_josephson_qp_diss {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}     (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) |
| `L20034` | `def` | `mp17_step_viscous_diss` | def mp17_step_viscous_diss {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}     (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) |
| `L20039` | `def` | `mp17_step_piezo_ac_diss` | def mp17_step_piezo_ac_diss {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}     (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) |
| `L20044` | `def` | `mp17_step_butler_volmer_diss` | def mp17_step_butler_volmer_diss {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}     (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) |
| `L20049` | `def` | `mp17_step_electrolyte_diss` | def mp17_step_electrolyte_diss {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}     (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) |
| `L20054` | `def` | `mp17_step_echem_diss` | def mp17_step_echem_diss {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}     (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) |
| `L20059` | `def` | `mp17_step_opto_heat` | def mp17_step_opto_heat {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}     (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) |
| `L20064` | `def` | `mp17_step_opto_led` | def mp17_step_opto_led {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}     (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) |
| `L20069` | `def` | `mp17_step_opto_photo_work` | def mp17_step_opto_photo_work {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}     (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) |
| `L20074` | `def` | `mp17_step_hall_skew_work` | def mp17_step_hall_skew_work {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}     (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) |
| `L20081` | `def` | `mp17_step_circ_skew_work` | def mp17_step_circ_skew_work {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}     (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) |
| `L20089` | `def` | `mp17_step_hall_circ_skew_work` | def mp17_step_hall_circ_skew_work {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}     (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) |
| `L20094` | `def` | `mp17_step_hall_ohm_diss` | def mp17_step_hall_ohm_diss {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}     (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) |
| `L20100` | `def` | `mp17_step_circ_ohm_diss` | def mp17_step_circ_ohm_diss {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}     (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) |
| `L20107` | `def` | `mp17_step_hall_circ_ohm_diss` | def mp17_step_hall_circ_ohm_diss {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}     (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) |
| `L20112` | `def` | `mp17_step_te_joule_diss` | def mp17_step_te_joule_diss {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}     (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) |
| `L20117` | `def` | `mp17_step_te_sink` | def mp17_step_te_sink {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}     (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) |
| `L20122` | `def` | `mp17_step_te_th_load` | def mp17_step_te_th_load {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}     (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) |
| `L20127` | `def` | `mp17_step_te_rev_entropy` | def mp17_step_te_rev_entropy {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}     (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) |
| `L20134` | `def` | `mp17_step_te_irrev_entropy` | def mp17_step_te_irrev_entropy {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}     (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) |
| `L20141` | `def` | `mp17_step_ext_port_diss` | def mp17_step_ext_port_diss {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}     (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) |
| `L20146` | `def` | `mp17_node12_irrev_diss` | def mp17_node12_irrev_diss {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}     (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) |
| `L20154` | `def` | `mp17_all14_irrev_diss` | def mp17_all14_irrev_diss {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}     (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) |
| `L20159` | `def` | `mp17_step_magnetocaloric` | def mp17_step_magnetocaloric {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}     (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) |
| `L20164` | `def` | `mp17_step_lorentz_work` | def mp17_step_lorentz_work {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}     (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) |
| `L20169` | `def` | `mp17_step_maxwell_work` | def mp17_step_maxwell_work {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}     (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) |
| `L20174` | `def` | `mp17_step_piezo_work` | def mp17_step_piezo_work {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}     (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) |
| `L20179` | `def` | `mp17_step_electrostrict_work` | def mp17_step_electrostrict_work {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}     (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) |
| `L20184` | `def` | `mp17_step_th_sink` | def mp17_step_th_sink {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}     (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) |
| `L20189` | `def` | `mp17_step_ambient_sink_total` | def mp17_step_ambient_sink_total {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}     (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) |
| `L20194` | `def` | `mp17_step_rad2d` | def mp17_step_rad2d {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}     (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) |
| `L20199` | `def` | `mp17_step_radiated_2d_and_led` | def mp17_step_radiated_2d_and_led {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}     (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) |
| `L20204` | `def` | `mp17_step_elec_source_work` | def mp17_step_elec_source_work {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}     (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) |
| `L20209` | `def` | `mp17_step_mech_ext_work` | def mp17_step_mech_ext_work {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}     (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) |
| `L20214` | `def` | `mp17_step_piezo_ext_work` | def mp17_step_piezo_ext_work {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}     (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) |
| `L20219` | `def` | `mp17_step_all_external_work` | def mp17_step_all_external_work {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}     (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) |
| `L20227` | `def` | `mp17_system_entropy_change` | def mp17_system_entropy_change {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}     (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) |
| `L20233` | `def` | `mp17_universe_entropy_prod` | def mp17_universe_entropy_prod {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}     (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) |
| `L20244` | `def` | `mp17_delta_availability` | def mp17_delta_availability {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}     (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee) |

#### Complete Verified Theorems in Module S33 (`35 / 35` Theorems)

##### S33.1 (`#177/211`). `mp17_ite_eq_comm` (Line `19296`)
```lean
theorem mp17_ite_eq_comm {n : Nat} (e e0 : Fin n) (x : F) :
    (if e = e0 then x else 0) = (if e0 = e then x else 0)
```
- **Verified Specification & Physical Meaning**: Equality-flipped `ite` helper `(if e = e0 then x else 0) = (if e0 = e then x else 0)` using constructive `DecidableEq (Fin n)` (zero `Classical.choice`).

##### S33.2 (`#178/211`). `mp17_mul_flip_ite` (Line `19305`)
```lean
theorem mp17_mul_flip_ite {n : Nat} (v : Fin n → F) (e e0 : Fin n) (x : F) :
    v e * (if e = e0 then x else 0) = (if e0 = e then v e * x else 0)
```
- **Verified Specification & Physical Meaning**: Multiplication-into-`ite` flip helper for cochain Fubini port projections.

##### S33.3 (`#179/211`). `mp17_sub_sub_self` (Line `19310`)
```lean
theorem mp17_sub_sub_self (a b : F) : a - (a - b) = b := by
  calc a - (a - b)
    _ = ((a - b) + b) - (a - b) := by rw [sub_add_cancel a b]
```
- **Verified Specification & Physical Meaning**: Elementary subtraction cancellation `a - (a - b) = b` over `OrderedField F`.

##### S33.4 (`#180/211`). `mp17_add_sub_assoc` (Line `19317`)
```lean
theorem mp17_add_sub_assoc (a b c : F) : a + (b - c) = (a + b) - c := by
  rw [add_comm a (b - c), cmpe_sub_add_comm b c a, add_comm b a]

```
- **Verified Specification & Physical Meaning**: Addition-subtraction associativity `a + (b - c) = (a + b) - c` over `OrderedField F`.

##### S33.5 (`#181/211`). `mp17_opto_depletion_discrete_gradient` (Line `19331`)
```lean
theorem mp17_opto_depletion_discrete_gradient (inv2C_j0 alpha_j4 q0 q1 : F) :
    mp17_opto_depletion_energy inv2C_j0 alpha_j4 q1 -
    mp17_opto_depletion_energy inv2C_j0 alpha_j4 q0 =
      mp17_opto_depletion_vbar inv2C_j0 alpha_j4 q0 q1 * (q1 - q0) :=
```
- **Verified Specification & Physical Meaning**: Exact discrete-gradient theorem for nonlinear p-n / PIN optoelectronic junction depletion capacitance (`U_opto(q₁) - U_opto(q₀) = v_j_bar(q₀, q₁) * (q₁ - q₀)` with zero truncation error).

##### S33.6 (`#182/211`). `mp17_wurfel_led_stokes_split` (Line `19342`)
```lean
theorem mp17_wurfel_led_stokes_split {dt v_j i_rad eta_rad : F}
    (hdt : (0 : F) ≤ dt) (hrad : (0 : F) ≤ v_j * i_rad)
    (heta0 : (0 : F) ≤ eta_rad) (heta1 : eta_rad ≤ 1) :
    ((0 : F) ≤ eta_rad * (dt * (v_j * i_rad))) ∧
    ((0 : F) ≤ (1 - eta_rad) * (dt * (v_j * i_rad))) ∧
    (dt * (v_j * i_rad) =
      eta_rad * (dt * (v_j * i_rad)) + (1 - eta_rad) * (dt * (v_j * i_rad)))
```
- **Verified Specification & Physical Meaning**: Constructive Würfel LED radiative recombination & quantum-defect Stokes split: for `0 ≤ dt`, radiative recombination power `0 ≤ v_j * i_rad`, and internal radiative energy efficiency `0 ≤ eta_rad ≤ 1`, emitted photon energy `q_led = eta_rad * (dt * (v_j * i_rad))` and Stokes thermalization heat `q_stokes = (1 - eta_rad) * (dt * (v_j * i_rad))` satisfy `0 ≤ q_led`, `0 ≤ q_stokes`, and `dt * (v_j * i_rad) = q_led + q_stokes`.

##### S33.7 (`#183/211`). `mp17_hall_gyrator_port_skew_zero` (Line `19359`)
```lean
theorem mp17_hall_gyrator_port_skew_zero (G_hall v1 v2 : F) :
    v1 * (G_hall * v2) + v2 * (-(G_hall * v1)) = 0
```
- **Verified Specification & Physical Meaning**: Exact vanishing of 2-port Lorentz-Hall gyrator transverse skew-symmetric coupling power `v₁ * (G_hall * v₂) + v₂ * (-(G_hall * v₁)) = 0` over any `OrderedField F`.

##### S33.8 (`#184/211`). `mp17_hall_gyrator_impedance_skew_zero` (Line `19368`)
```lean
theorem mp17_hall_gyrator_impedance_skew_zero (R_hall i1 i2 : F) :
    (R_hall * i2) * i1 + (-(R_hall * i1)) * i2 = 0
```
- **Verified Specification & Physical Meaning**: Dual impedance-form 2-port Lorentz-Hall gyrator skew-symmetric power cancellation `(R_hall * i₂) * i₁ + (-(R_hall * i₁)) * i₂ = 0`.

##### S33.9 (`#185/211`). `mp17_chiral_circulator_port_skew_zero` (Line `19377`)
```lean
theorem mp17_chiral_circulator_port_skew_zero (G12 G23 G31 v1 v2 v3 : F) :
    (v1 * (G12 * v2 - G31 * v3) + v2 * (G23 * v3 - G12 * v1)) +
    v3 * (G31 * v1 - G23 * v2) = 0
```
- **Verified Specification & Physical Meaning**: Exact vanishing of 3-port chiral circulator skew-symmetric coupling power `v₁ * (G₁₂ * v₂ - G₃₁ * v₃) + v₂ * (G₂₃ * v₃ - G₁₂ * v₁) + v₃ * (G₃₁ * v₁ - G₂₃ * v₂) = 0` (covering both symmetric cyclic Bosma/ferrite/quantum-Hall circulators `G₁₂ = G₂₃ = G₃₁ = G_chiral` and general asymmetric 3×3 skew-symmetric non-reciprocal multiports).

##### S33.10 (`#186/211`). `mp17_hall_gyrator_fubini_projection` (Line `19404`)
```lean
theorem mp17_hall_gyrator_fubini_projection {V E N_gyr : Nat}
    (G : CircuitGraph V E)
    (phi_mid : Fin V → F)
    (gyrEdge1 gyrEdge2 : Fin N_gyr → Fin E)
    (iGyr1_bar iGyr2_bar vGyr1_bar vGyr2_bar : Fin N_gyr → F)
    (iHall_bar : Fin E → F)
    (h_iHall_edge : ∀ e : Fin E,
      iHall_bar e = finSum N_gyr (fun g =>
        (if e = gyrEdge1 g then iGyr1_bar g else 0) +
        (if e = gyrEdge2 g then iGyr2_bar g else 0)))
    (h_vGyr1_pot : ∀ g : Fin N_gyr, vGyr1_bar g = coboundary G phi_mid (gyrEdge1 g))
    (h_vGyr2_pot : ∀ g : Fin N_gyr, vGyr2_bar g = coboundary G phi_mid (gyrEdge2 g)) :
    finSum E (fun e => coboundary G phi_mid e * iHall_bar e) =
      finSum N_gyr (fun g => vGyr1_bar g * iGyr1_bar g + vGyr2_bar g * iGyr2_bar g) :=
```
- **Verified Specification & Physical Meaning**: First-principles cochain incidence projection for `N_gyr` 2-port Lorentz-Hall gyrators mapped onto arbitrary graph edges via `gyrEdge1, gyrEdge2 : Fin N_gyr → Fin E`.

##### S33.11 (`#187/211`). `mp17_chiral_circulator_fubini_projection` (Line `19425`)
```lean
theorem mp17_chiral_circulator_fubini_projection {V E N_circ : Nat}
    (G : CircuitGraph V E)
    (phi_mid : Fin V → F)
    (circEdge1 circEdge2 circEdge3 : Fin N_circ → Fin E)
    (iCirc1_bar iCirc2_bar iCirc3_bar vCirc1_bar vCirc2_bar vCirc3_bar : Fin N_circ → F)
    (iCirc_bar : Fin E → F)
    (h_iCirc_edge : ∀ e : Fin E,
      iCirc_bar e = finSum N_circ (fun c =>
        ((if e = circEdge1 c then iCirc1_bar c else 0) +
         (if e = circEdge2 c then iCirc2_bar c else 0)) +
        (if e = circEdge3 c then iCirc3_bar c else 0)))
    (h_vCirc1_pot : ∀ c : Fin N_circ, vCirc1_bar c = coboundary G phi_mid (circEdge1 c))
    (h_vCirc2_pot : ∀ c : Fin N_circ, vCirc2_bar c = coboundary G phi_mid (circEdge2 c))
    (h_vCirc3_pot : ∀ c : Fin N_circ, vCirc3_bar c = coboundary G phi_mid (circEdge3 c)) :
    finSum E (fun e => coboundary G phi_mid e * iCirc_bar e) =
      finSum N_circ (fun c =>
        (vCirc1_bar c * iCirc1_bar c + vCirc2_bar c * iCirc2_bar c) +
        vCirc3_bar c * iCirc3_bar c)
```
- **Verified Specification & Physical Meaning**: First-principles cochain incidence projection for `N_circ` 3-port chiral circulators mapped onto arbitrary graph edges via `circEdge1, circEdge2, circEdge3 : Fin N_circ → Fin E`, proved purely via `finSum_comm` and `finSum_ite_eq`.

##### S33.12 (`#188/211`). `mp17_thomson_secant_seebeck_identity` (Line `19485`)
```lean
theorem mp17_thomson_secant_seebeck_identity (alpha0 k_thomson T_ln T_amb : F) :
    mp17_seebeck_thomson_potential alpha0 k_thomson T_ln -
    mp17_seebeck_thomson_potential alpha0 k_thomson T_amb =
      mp17_seebeck_thomson_alpha_bar alpha0 k_thomson T_ln T_amb * (T_ln - T_amb)
```
- **Verified Specification & Physical Meaning**: Exact Kelvin–Thomson secant Seebeck EMF theorem: `Ψ_S(T_ln) - Ψ_S(T_amb) = α_bar(T_ln, T_amb) * (T_ln - T_amb)` with zero truncation error, uniting Seebeck open-circuit voltage, Peltier junction heat, and bulk Thomson heat.

##### S33.13 (`#189/211`). `mp17_peltier_thomson_pointwise_entropy_zero` (Line `19510`)
```lean
theorem mp17_peltier_thomson_pointwise_entropy_zero
    {alpha_bar T_ln T_amb i : F} (hT_ln : T_ln ≠ 0) (hT_amb : T_amb ≠ 0) :
    ((-alpha_bar * T_ln * i) / T_ln) + ((alpha_bar * T_amb * i) / T_amb) = 0
```
- **Verified Specification & Physical Meaning**: Exact single-branch Kelvin–Onsager cancellation of reversible Peltier + Thomson entropy: `((-alpha_bar * T_ln * i) / T_ln) + ((alpha_bar * T_amb * i) / T_amb) = 0` for all `T_ln ≠ 0` and `T_amb ≠ 0` over any `OrderedField F`.

##### S33.14 (`#190/211`). `mp17_opto_branch_work_identity` (Line `20252`)
```lean
theorem mp17_opto_branch_work_identity {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}
    (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee)
```
- **Verified Specification & Physical Meaning**: Exact local Domain 15 PV/LED/Optocoupler branch work decomposition and passivity.

##### S33.15 (`#191/211`). `mp17_opto_subsystem_balance` (Line `20337`)
```lean
theorem mp17_opto_subsystem_balance {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}
    (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee)
```
- **Verified Specification & Physical Meaning**: Network-wide Domain 15 optoelectronic PV/LED/Optocoupler subsystem balance and non-negativity.

##### S33.16 (`#192/211`). `mp17_hall_circ_edge_diss_sum` (Line `20361`)
```lean
theorem mp17_hall_circ_edge_diss_sum {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}
    (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee)
```
- **Verified Specification & Physical Meaning**: Exact Fubini aggregation of local edge-projected non-reciprocal Hall gyrator & 3-port chiral circulator diagonal Ohmic port losses into `mp17_step_hall_circ_ohm_diss S`, plus pointwise non-negativity `0 ≤ q_hall_circ_edge e` at every thermal node `e`.

##### S33.17 (`#193/211`). `mp17_hall_circulator_skew_cancellation` (Line `20488`)
```lean
theorem mp17_hall_circulator_skew_cancellation
    {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}
    (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee)
```
- **Verified Specification & Physical Meaning**: **Theorem 33.1 (`mp17_hall_circulator_skew_cancellation`)**: Exact network-wide vanishing of non-reciprocal 2-port Lorentz-Hall gyrator & 3-port chiral circulator skew-symmetric coupling work (`W_hall_circ_skew = 0`), collapsing total non-reciprocal electrical work identically to diagonal Ohmic port loss `Q_hall_circ_ohm ≥ 0`.

##### S33.18 (`#194/211`). `mp17_peltier_thomson_reversible_entropy_cancellation` (Line `20606`)
```lean
theorem mp17_peltier_thomson_reversible_entropy_cancellation
    {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}
    (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee)
```
- **Verified Specification & Physical Meaning**: Network-wide cancellation of reversible Peltier + Thomson entropy across all `E` thermoelectric Seebeck–Peltier–Thomson branches (`mp17_step_te_rev_entropy S = 0`).

##### S33.19 (`#195/211`). `mp17_thermoelec_branch_work_identity` (Line `20635`)
```lean
theorem mp17_thermoelec_branch_work_identity
    {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}
    (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee)
```
- **Verified Specification & Physical Meaning**: Exact local Domain 17 Seebeck–Peltier–Thomson branch electrical work identity: `(C_te_th * (T_te_1 - T_te_0) + q_te_sink) - W_te_th_load = dt * (coboundary G phi_mid e * iTE_bar e)`.

##### S33.20 (`#196/211`). `mp17_thermoelec_subsystem_balance` (Line `20683`)
```lean
theorem mp17_thermoelec_subsystem_balance
    {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}
    (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee)
```
- **Verified Specification & Physical Meaning**: Network-wide Domain 17 Seebeck–Peltier–Thomson thermoelectric subsystem balance.

##### S33.21 (`#197/211`). `mp17_thermoelec_node_clausius_identity` (Line `20704`)
```lean
theorem mp17_thermoelec_node_clausius_identity
    {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}
    (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee)
```
- **Verified Specification & Physical Meaning**: Exact single-branch Seebeck–Peltier–Thomson Clausius entropy identity: reversible Peltier + Thomson entropy cancels identically to `0`, leaving purely irreversible thermoelectric Joule + leg Fourier conduction entropy production.

##### S33.22 (`#198/211`). `mp17_node12_total_diss_eq_and_nonneg` (Line `20785`)
```lean
theorem mp17_node12_total_diss_eq_and_nonneg
    {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}
    (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee)
```
- **Verified Specification & Physical Meaning**: Exact aggregation and pointwise non-negativity of all 12 local primary thermal node irreversible dissipation channels (`∑_e Q_node12_diss e = mp17_node12_irrev_diss S`).

##### S33.23 (`#199/211`). `mp17_electro_quantum_opto_nonrecip_te_subsystem_balance` (Line `20902`)
```lean
theorem mp17_electro_quantum_opto_nonrecip_te_subsystem_balance
    {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}
    (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee)
```
- **Verified Specification & Physical Meaning**: **Electro-Quantum-Electrochemical-Radiative-Opto-Nonreciprocal-Thermoelectric KCL/Tellegen Subsystem Balance**: Derived strictly from `emergent_faraday_tellegen` (`divergence G i_bar = 0`), Fubini multiport projections, and local branch discrete-gradient laws across all 17 domains.

##### S33.24 (`#200/211`). `mp17_mechanical_subsystem_balance` (Line `21319`)
```lean
theorem mp17_mechanical_subsystem_balance
    {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}
    (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee)
```
- **Verified Specification & Physical Meaning**: **Mechanical Translational/Rotational Subsystem Balance (`mp17_mechanical_subsystem_balance`)**.

##### S33.25 (`#201/211`). `mp17_piezo_acoustic_subsystem_balance` (Line `21359`)
```lean
theorem mp17_piezo_acoustic_subsystem_balance
    {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}
    (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee)
```
- **Verified Specification & Physical Meaning**: **Piezoelectric & Electrostrictive Continuum Acoustic Modal Subsystem Balance (`mp17_piezo_acoustic_subsystem_balance`)**.

##### S33.26 (`#202/211`). `mp17_thermal_calorimetry_balance` (Line `21401`)
```lean
theorem mp17_thermal_calorimetry_balance
    {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}
    (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee)
```
- **Verified Specification & Physical Meaning**: **Electro-Magneto-Thermoelectric Calorimetry Subsystem Balance (`mp17_thermal_calorimetry_balance`)**.

##### S33.27 (`#203/211`). `mp17_subsystem_balances` (Line `21538`)
```lean
theorem mp17_subsystem_balances
    {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}
    (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee)
```
- **Verified Specification & Physical Meaning**: **Theorem 33.2 (`mp17_subsystem_balances`)**: Unified proof of all 4 coupled 17-domain subsystem balances: 1. Electro-quantum-opto-nonreciprocal-thermoelectric KCL/Tellegen balance, 2. Translational/rotational Lorentz & MEMS mechanical balance, 3. Piezoelectric & electrostrictive continuum acoustic modal balance, and 4. Electro-magneto-thermoelectric Fourier calorimetry balance.

##### S33.28 (`#204/211`). `mp17_first_law_algebraic_synthesis` (Line `21583`)
```lean
theorem mp17_first_law_algebraic_synthesis
    (DEM DJJ DM DPA DCD DOPTO DTH DTE
     QEJ QEC QVIS QPA QOPH QHC QEXT
     QMC WLOR WMAX WPIEZ WES
     QRAD2D QLED QTHS QTES
     WEL WMEXT WACEXT WPH WTE : F)
    (h_elec :
      DEM + DJJ + DCD + (QEJ + QEC) + QMC + WLOR - WMAX + WPIEZ - WES +
        QRAD2D + (DOPTO + QOPH + QLED) + QHC + (DTE + QTES) + QEXT =
        WEL + WPH + WTE)
    (h_mech : DM + QVIS = WMEXT + WLOR - WMAX)
    (h_piez : DPA + QPA = WACEXT + WPIEZ - WES)
    (h_cal  : DTH - QMC + QTHS = QEJ + QVIS + QPA + QEC + QOPH + QHC) :
    DEM + DJJ + DM + DPA + DCD + DOPTO + DTH + DTE + QEXT +
      (QRAD2D + QLED) + (QTHS + QTES) =
      WEL + WMEXT + WACEXT + WPH + WTE
```
- **Verified Specification & Physical Meaning**: Algebraic synthesis cancelling all internal Lorentz/Maxwell, piezoelectric/electrostrictive, Curie magnetocaloric, and 12 internal calorimetry couplings across all 17 physical domains.

##### S33.29 (`#205/211`). `multiphysics17_first_law_conservation` (Line `21701`)
```lean
theorem multiphysics17_first_law_conservation
    {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}
    (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee)
```
- **Verified Specification & Physical Meaning**: **Theorem 33.3 (`multiphysics17_first_law_conservation`)**: Exact global 17-domain First-Law energy conservation across an arbitrary directed multigraph `G : CircuitGraph V E`: `dE_stored_total + Q_dissipated_total + Q_radiated_2D_and_LED + Q_ambient_sink_total = W_elec_src + W_mech_ext + W_piezo_ext + W_opto_photo + W_te_th_load` derived purely from discrete Tellegen/KCL orthogonality, Fubini multiport incidence projections, Hall gyrator & 3-port chiral circulator skew cancellation, and local constitutive/calorimetry laws (ZERO postulated global conservation axioms!).

##### S33.30 (`#206/211`). `mp17_nonthermal_free_energy_strict_decay` (Line `21781`)
```lean
theorem mp17_nonthermal_free_energy_strict_decay
    {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}
    (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee)
```
- **Verified Specification & Physical Meaning**: Exact non-thermal free-energy work-dissipation law and strict monotonic passive decay across all 17 domains: under zero external drives (`i_src = 0`, `F_mech_ext = 0`, `F_ac_ext = 0`, `i_opto_photo = 0`), zero reversible spin-lattice coupling (`q_mc = 0`), and isothermal thermoelectric junctions (`T_te_ln = T_amb`): 1. `E_NonThermal_1 + (Q_All14IrrevDiss + Q_Radiated_2D_and_LED) = E_NonThermal_0`, 2. `E_NonThermal_1 ≤ E_NonThermal_0` unconditionally, and 3. `E_NonThermal_1 < E_NonThermal_0` (**strict monotonic decay**) whenever ANY resistive, hysteretic, radiative (2D Yee or Würfel LED), overpotential (diode or Butler–Volmer), optoelectronic, mechanical/acoustic, quantum QP, non-reciprocal Hall/circulator Ohmic, or thermoelectric Joule channel is active!

##### S33.31 (`#207/211`). `multiphysics17_isolated_adiabatic_invariance` (Line `22028`)
```lean
theorem multiphysics17_isolated_adiabatic_invariance
    {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}
    (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee)
```
- **Verified Specification & Physical Meaning**: **Theorem 33.4a (`multiphysics17_isolated_adiabatic_invariance`)**: In an isolated adiabatic 17-domain network (`i_src = 0`, `F_mech_ext = 0`, `F_ac_ext = 0`, `i_opto_photo = 0`, `W_te_th_load = 0`, `G_th = 0`, and adiabatic cold-sink boundary `q_te_sink = 0`): 1. Exact boundary-radiative total internal energy conservation holds: `(E_Total_1 + Q_dissipated_ext) + Q_radiated_2D_and_LED = E_Total_0`, 2. Total 17-domain internal energy is unconditionally non-increasing (`E_Total_1 ≤ E_Total_0`), 3. Under closed electromagnetic/optical reflective cavity boundaries (`Q_rad2d = 0`, `q_opto_led = 0`) and zero external port dump (`G_ext_diss = 0`), total 17-domain internal energy is **strictly invariant** (`E_Total_1 = E_Total_0`) even while all 13 internal dissipative channels actively convert free energy into thermal energy!

##### S33.32 (`#208/211`). `multiphysics17_closed_cavity_exact_invariance` (Line `22143`)
```lean
theorem multiphysics17_closed_cavity_exact_invariance
    {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}
    (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee)
```
- **Verified Specification & Physical Meaning**: **Theorem 33.4b (`multiphysics17_closed_cavity_exact_invariance`)**: Standalone exact total internal energy conservation across all 17 domains in a closed, adiabatic, reflective electromagnetic & optical cavity (`Q_rad2d = 0`, `q_opto_led = 0`, `G_ext_diss = 0`) with zero external drives.

##### S33.33 (`#209/211`). `mp17_clausius_entropy_decomposition` (Line `22170`)
```lean
theorem mp17_clausius_entropy_decomposition
    {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}
    (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee)
```
- **Verified Specification & Physical Meaning**: Exact global 17-domain Clausius entropy decomposition across all coupled thermal nodes, electrochemical Butler–Volmer & electrolyte reservoirs, optoelectronic PV/LED branches, non-reciprocal Hall gyrator & 3-port chiral circulator Ohmic ports, isothermal boundary terminations, and Seebeck–Peltier–Thomson junctions (with reversible Peltier + Thomson entropy cancelling identically to `0`).

##### S33.34 (`#210/211`). `multiphysics17_clausius_second_law` (Line `22240`)
```lean
theorem multiphysics17_clausius_second_law
    {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}
    (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee)
```
- **Verified Specification & Physical Meaning**: **Theorem 33.5a (`multiphysics17_clausius_second_law`)**: Global Clausius Second Law across ALL 17 physical domains: 1. Reversible Peltier + Thomson entropy vanishes identically (`mp17_step_te_rev_entropy S = 0`), 2. Total 17-domain universe Clausius entropy production is unconditionally non-negative (`0 ≤ mp17_universe_entropy_prod S`), 3. Irreversible thermoelectric Joule + Fourier entropy is unconditionally non-negative (`0 ≤ mp17_step_te_irrev_entropy S`), and 4. Whenever ANY irreversible channel on any branch `e0 : Fin E` is active — classical electrical (`0 < Q_elec_diss e0`), quantum Josephson QP, mechanical viscous, piezo-acoustic damping, Butler–Volmer overpotential, ionic electrolyte, optoelectronic heat (`0 < q_opto_heat e0`), non-reciprocal Hall/circulator Ohmic loss (`0 < q_hall_circ_edge e0`), primary Fourier bath conduction, thermoelectric Joule (`0 < dt ∧ 0 < R_te e0 ∧ iTE_bar e0 ≠ 0`), thermoelectric leg Fourier (`0 < dt ∧ 0 < K_te_th e0 ∧ T_te_ln e0 ≠ T_amb`), or isothermal termination (`0 < mp17_step_ext_port_diss S`) — total universe entropy production is **strictly positive** (`0 < mp17_universe_entropy_prod S`)!

##### S33.35 (`#211/211`). `multiphysics17_gouy_stodola_availability_decay` (Line `22395`)
```lean
theorem multiphysics17_gouy_stodola_availability_decay
    {V E T M N_yee N_gyr N_circ : Nat} {G : CircuitGraph V E}
    (S : Multiphysics17NetworkStep (F := F) (T := T) (M := M) (N_yee := N_yee)
```
- **Verified Specification & Physical Meaning**: **Theorem 33.5b (`multiphysics17_gouy_stodola_availability_decay`)**: Unifying Theorem 33.3 (`multiphysics17_first_law_conservation`) and Theorem 33.5a (`multiphysics17_clausius_second_law`) across ALL 17 physical domains proves: 1. Exact Gouy–Stodola availability identity: `dA_avail + Q_radiated_2D_and_LED = W_all_external - T_amb * dS_universe_17`, 2. Exact two-sided Gouy–Stodola free-availability (`E_avail - T_amb * S`) decay chain: `dA_avail ≤ W_all_external - T_amb * dS_universe_17 ≤ W_all_external`, 3. Unforced free-availability decay (`W_all_external = 0 → dA_avail ≤ 0`), and 4. Strict availability decay (`dA_avail < W_all_external`) whenever ANY irreversible entropy channel (`0 < dS_universe_17`) or radiative channel (`0 < Q_radiated_2D_and_LED`) is active!

## 4. Shared Foundation Spine Index: Modules 1–26 (`320 / 320` Shared Theorems — 100% Complete File Coverage)

Lines `159–11772` of `axiomatic_circuits_multiphysics_simulator_track.lean` share the exact `320`-theorem foundational spine with `axiomatic_circuits.lean` (documented in full detail in `Module_01.md` through `Module_26.md`). Every shared theorem identifier and its exact line number in the Simulator Track Lean file is indexed below so that **all `531 / 531` (`100.0%`) theorems** in `/working_dir/c_e983cdd63f046434/artifacts/file_generation/ttl=63d/output/axiomatic_circuits.lean` are explicitly accounted for and traceable:

| Module | Title | Simulator Track Lines | Theorem Count | Complete List of Verified Theorem Identifiers (`Line`) |
| :--- | :--- | :--- | :--- | :--- |
| **Module 1** (`Module_01.md`) | Self-Contained Ordered Field Foundation (`Init`-Only, Zero Global `axiom`) | `159–524` | `66` | `sub_eq_add_neg` (`L209`), `div_eq_mul_inv` (`L210`), `le_iff_lt_or_eq` (`L211`), `add_assoc` (`L212`), `add_comm` (`L213`), `zero_add` (`L214`), `add_zero` (`L215`), `neg_add_cancel` (`L216`), `add_neg_cancel` (`L217`), `mul_assoc` (`L218`), `mul_comm` (`L219`), `one_mul` (`L220`), `mul_one` (`L221`), `mul_inv_cancel` (`L222`), `inv_mul_cancel` (`L223`), `mul_add` (`L224`), `add_mul` (`L225`), `add_left_cancel` (`L227`), `add_right_cancel` (`L237`), `eq_neg_of_add_eq_zero` (`L241`), `neg_zero` (`L245`), `neg_neg` (`L248`), `eq_zero_of_neg_eq_zero` (`L251`), `sub_zero` (`L257`), `sub_self` (`L260`), `sub_eq_zero_iff` (`L263`), `add_add_add_comm` (`L271`), `neg_add` (`L279`), `neg_sub` (`L287`), `sub_add_sub_comm` (`L290`), `sub_add_cancel` (`L293`), `add_sub_cancel` (`L296`), `sub_add_sub_cancel` (`L299`), `mul_zero` (`L306`), `zero_mul` (`L313`), `mul_neg` (`L316`), `neg_mul` (`L320`), `neg_mul_neg` (`L323`), `mul_sub` (`L326`), `sub_mul` (`L329`), `mul_mul_mul_comm` (`L332`), `mul_ite_zero` (`L340`), `ne_of_gt` (`L346`), `le_refl` (`L351`), `le_of_lt` (`L352`), `add_pos` (`L354`), `add_pos_of_pos_of_nonneg` (`L359`), `add_pos_of_nonneg_of_pos` (`L367`), `add_nonneg` (`L372`), `mul_nonneg` (`L379`), `neg_pos_of_neg` (`L391`), `sq_pos_of_ne_zero` (`L396`), `sq_nonneg` (`L409`), `nonpos_of_neg_nonneg` (`L423`), `two_pos` (`L434`), `four_pos` (`L437`), `two_ne_zero` (`L440`), `inv_pos` (`L442`), `div_pos` (`L460`), `mul_div_cancel_left` (`L464`), `div_mul_cancel` (`L467`), `mul_div_cancel_right` (`L470`), `eq_div_iff_mul_eq` (`L473`), `eq_of_mul_right_cancel` (`L483`), `mul_ne_zero` (`L489`), `midpoint_quadratic_diff` (`L499`) |
| **Module 2** (`Module_02.md`) | Finite Indexing, Double-Sum Fubini Swap, Positivity, & Kronecker Collapse | `525–709` | `16` | `fin_eq_of_val_eq` (`L533`), `le_of_succ_le` (`L541`), `pred_le_pred` (`L546`), `not_lt_self` (`L551`), `nat_ne_of_lt` (`L555`), `lt_or_eq_of_lt_succ` (`L560`), `finSum_congr` (`L573`), `finSum_zero` (`L582`), `finSum_add` (`L588`), `finSum_sub` (`L598`), `finSum_neg` (`L608`), `mul_finSum` (`L617`), `finSum_nonneg` (`L625`), `finSum_pos_of_pos_at` (`L635`), `finSum_comm` (`L656`), `finSum_ite_eq` (`L667`) |
| **Module 3** (`Module_03.md`) | Root Experimental Field & Carrier Axioms → Continuity, Poynting, & `L_loop > 0` | `710–911` | `4` | `root_continuity_from_ampere_gauss` (`L744`), `root_poynting_identity` (`L762`), `root_ampere_nonzero_B` (`L826`), `root_loop_inductance_pos` (`L882`) |
| **Module 4** (`Module_04.md`) | Operational Graph Building Blocks & Emergent KCL / Faraday-Tellegen | `912–1036` | `8` | `dot_sub_left` (`L930`), `dot_zero_right` (`L937`), `finSum_divergence_zero` (`L944`), `emergent_global_charge_conservation` (`L960`), `emergent_kcl` (`L971`), `discrete_green_gauss` (`L980`), `emergent_faraday_tellegen` (`L1010`), `emergent_faraday_loop_law` (`L1026`) |
| **Module 5** (`Module_05.md`) | General Multi-Branch Network — Emergent Quadratic Power & Conservation | `1037–1157` | `2` | `emergent_network_power_balance` (`L1080`), `emergent_passive_decay` (`L1137`) |
| **Module 6** (`Module_06.md`) | Complete Resolution of the Two-Capacitor Paradox from Root Physical Constants | `1158–1475` | `6` | `naive_kvl_contradiction` (`L1219`), `well_posed_initial_acceleration` (`L1248`), `emergent_two_cap_charge_conservation` (`L1268`), `emergent_two_cap_power_identity` (`L1276`), `exact_two_cap_quadratic_gap` (`L1307`), `paradox_free_equalization_accounting` (`L1437`) |
| **Module 7** (`Module_07.md`) | Discrete Midpoint Circuit Simulator — Emergent Exact Conservation & Nonsingularity | `1476–1640` | `3` | `simulator_emergent_discrete_conservation` (`L1522`), `simulator_trajectory_conservation` (`L1601`), `simulator_step_denom_pos` (`L1622`) |
| **Module 8** (`Module_08.md`) | Nernst-Planck / Shockley Drift-Diffusion Diodes (Zero Energy Postulate) | `1641–1753` | `9` | `three_pos` (`L1650`), `four_ne_zero` (`L1653`), `lt_of_sub_pos` (`L1656`), `sub_pos_of_lt` (`L1661`), `mul_lt_mul_of_pos_left` (`L1666`), `mul_lt_mul_of_pos_right` (`L1672`), `diode_strict_pos_power` (`L1687`), `diode_nonneg_power` (`L1711`), `shockley_is_drift_diffusion_diode` (`L1736`) |
| **Module 9** (`Module_09.md`) | Nonlinear Capacitor `q(v)`, Division-Free Discrete Gradient, & Strict Bregman Gap | `1754–2317` | `7` | `quad_secant_nonneg` (`L1786`), `dCubic_pos` (`L1837`), `qCubic_diff_factor` (`L1841`), `qCubic_strict_mono` (`L1869`), `cubic_satisfies_nonlinear_cap_law` (`L1879`), `bregmanCubic_pos` (`L1991`), `nonlinear_two_cap_bregman_gap_pos` (`L2274`) |
| **Module 10** (`Module_10.md`) | Nonlinear Multi-Node Discrete-Gradient & Shockley Simulator Conservation + Uniqueness | `2318–2524` | `4` | `nonlinear_simulator_emergent_conservation` (`L2382`), `nonlinear_simulator_unconditional_decay` (`L2460`), `nonlinear_newton_step_unique` (`L2492`), `nonlinear_newton_jacobian_pos` (`L2509`) |
| **Module 11** (`Module_11.md`) | Saturating Ferromagnetic Inductors `Φ_L(i_L)` & Division-Free Hopkinson Reluctance | `2525–2786` | `6` | `linear_satisfies_nonlinear_ind_law` (`L2542`), `phiTanh_strict_mono` (`L2572`), `tanh_satisfies_nonlinear_ind_law` (`L2610`), `phiTanh_core_saturation_bounds` (`L2647`), `iHopkinson_strict_mono` (`L2682`), `hopkinson_flux_discrete_gradient` (`L2689`) |
| **Module 12** (`Module_12.md`) | Dual Saturating Two-Inductor Flux-Sharing Paradox & Strict Magnetic Bregman Gap | `2787–3079` | `2` | `bregmanHopkinson_pos` (`L2802`), `saturating_two_inductor_bregman_gap_pos` (`L3031`) |
| **Module 13** (`Module_13.md`) | Unified Dual-Nonlinear (`q_C(v_C)` + `Φ_L(i_L)` + Shockley `i_D(v_D)`) Network Conservation | `3080–3259` | `2` | `dual_nonlinear_simulator_emergent_conservation` (`L3144`), `dual_nonlinear_simulator_unconditional_decay` (`L3226`) |
| **Module 14** (`Module_14.md`) | Coupled Two-Winding Saturating Ferromagnetic Transformer & Coupled Discrete Gradient | `3260–3610` | `8` | `transformer_emergent_reciprocity` (`L3289`), `transformer_inductance_pos_def` (`L3299`), `transformer_det_expand` (`L3320`), `transformer_det_pos` (`L3355`), `txSecantDenom_ne_zero` (`L3374`), `txIBar_eq_midpoint_of_mmf_eq` (`L3442`), `tx_single_winding_work_decomp` (`L3459`), `transformer_coupled_discrete_gradient` (`L3499`) |
| **Module 15** (`Module_15.md`) | Ferromagnetic Hysteresis, Barkhausen Dry-Friction Play Operator, & Closed-Cycle Loop Area | `3611–4246` | `32` | `hyst_sub_nonneg_iff` (`L3634`), `hyst_le_trans` (`L3650`), `hyst_le_antisymm` (`L3655`), `hyst_not_lt_iff_le` (`L3664`), `hyst_add_le_add` (`L3682`), `hyst_neg_le_neg` (`L3687`), `hyst_le_maxF_left` (`L3694`), `hyst_le_maxF_right` (`L3702`), `hyst_maxF_le` (`L3710`), `hyst_minF_le_left` (`L3719`), `hyst_minF_le_right` (`L3727`), `hyst_le_minF` (`L3735`), `absF_of_nonneg` (`L3744`), `absF_of_nonpos` (`L3749`), `absF_nonneg` (`L3758`), `absF_pos_of_ne_zero` (`L3766`), `absF_symm_sub` (`L3777`), `absF_le_iff` (`L3799`), `playStep_pinning_bound` (`L3835`), `playStep_pinning_abs_bound` (`L3875`), `playStep_mono_current` (`L3883`), `phiHyst_strict_mono` (`L3910`), `playStep_coulomb_slip_identity` (`L3934`), `barkhausen_dissipation_nonneg` (`L3981`), `barkhausen_dissipation_pos` (`L3986`), `barkhausen_dissipation_nonneg_and_pos` (`L3998`), `playStep_sticking_at_init` (`L4028`), `hysteretic_inductor_step_work_identity` (`L4071`), `hysteretic_step_work_variational_decomp` (`L4127`), `hysteresis_closed_cycle_area_pos` (`L4167`), `hysteresis_two_step_closed_cycle_work_pos` (`L4188`), `hysteresis_n_step_closed_cycle_area_pos` (`L4226`) |
| **Module 16** (`Module_16.md`) | Unified Nonlinear Electromagnetic Network (`q_C(v_C)` + Hysteretic `Φ_L(i_L, z)` + Coupled Saturating Transformers + Shockley `i_D(v_D)`) | `4247–4606` | `3` | `unified_tx_edge_to_port_power` (`L4258`), `unified_electromagnetic_emergent_conservation` (`L4422`), `unified_electromagnetic_unconditional_decay` (`L4557`) |
| **Module 17** (`Module_17.md`) | Distributed Telegrapher Transmission Lines, Coaxial Weber-Kohlrausch Invariance, & Discrete Poynting Wave Conservation | `4607–4870` | `4` | `coaxial_weber_kohlrausch_invariance` (`L4621`), `telegrapher_cell_poynting_step` (`L4649`), `telegrapher_chain_poynting_balance` (`L4703`), `telegrapher_lossless_two_cap_wave_invariance` (`L4794`) |
| **Module 18** (`Module_18.md`) | Bertotti Three-Channel Ferromagnetic Core Loss Decomposition | `4871–5107` | `8` | `twelveF_pos` (`L4883`), `foucault_lamination_conductance_pos` (`L4900`), `bertotti_excess_strict_pos_power` (`L4928`), `bertotti_excess_nonneg_power` (`L4954`), `bertotti_triad_step_work_identity` (`L4980`), `bertotti_total_core_loss_nonneg` (`L5041`), `bertotti_total_core_loss_pos` (`L5065`), `bertotti_total_core_loss_nonneg_and_pos` (`L5086`) |
| **Module 19** (`Module_19.md`) | 3-Terminal Surface-Potential Drift-Sheet MOSFET & Charge-Controlled Chua-Strukov Memristor | `5108–5611` | `11` | `mosfet_overdrive_diff` (`L5137`), `mosfet_terminal_kcl_and_symmetry` (`L5149`), `mosfet_three_terminal_power_identity` (`L5164`), `mosfet_three_terminal_strict_passivity` (`L5176`), `mosfet_three_terminal_nonneg_power` (`L5215`), `ekv_boltzmann_channel_strict_mono` (`L5237`), `memristor_r_bar_pos` (`L5273`), `memristor_flux_strict_mono` (`L5283`), `memristor_pinched_hysteresis_and_dissipation` (`L5299`), `memristor_step_joule_nonneg` (`L5346`), `rational_memristor_satisfies_secant_law` (`L5372`) |
| **Module 20** (`Module_20.md`) | Grand Unified Electrodynamic Network Conservation & Unconditional Passive Decay | `5612–6168` | `6` | `mosfet_gate_potential_diff` (`L5623`), `mosfet_drift_sheet_channel_power_pos` (`L5634`), `mosfet_drift_sheet_channel_power_nonneg` (`L5661`), `unified_mosfet_edge_to_channel_power` (`L5683`), `grand_unified_electrodynamic_conservation` (`L5894`), `grand_unified_unconditional_passive_decay` (`L6092`) |
| **Module 21** (`Module_21.md`) | Coupled Electro-Thermal Self-Heating, Curie Magnetothermal Discrete Gradients, & Emergent Clausius Second-Law Entropy | `6169–6826` | `16` | `ptc_resistance_pos` (`L6189`), `quadratic_ptc_resistance_pos` (`L6204`), `ptc_matthiessen_discriminant_pos` (`L6217`), `ptc_matthiessen_strict_increasing` (`L6286`), `ntc_rational_resistance_pos` (`L6334`), `ntc_rational_diff_identity` (`L6344`), `ntc_rational_strict_decreasing` (`L6375`), `uThermal_diff` (`L6399`), `electrothermal_step_energy_balance` (`L6410`), `bilinear_midpoint_diff` (`L6419`), `curieIsoFluxDiff_ne_zero` (`L6469`), `curie_magnetothermal_work_decomp` (`L6538`), `curie_magnetothermal_step_identity` (`L6647`), `electrothermal_clausius_decomposition` (`L6720`), `electrothermal_clausius_entropy_nonneg` (`L6773`), `electrothermal_clausius_entropy_strict_pos` (`L6797`) |
| **Module 22** (`Module_22.md`) | 2D Maxwell Yee-Grid Parallel-Plate Waveguides, Discrete 2D Green-Stokes Poynting Theorem, & Spatial Radiation Damping | `6827–7662` | `11` | `parallel_plate_weber_kohlrausch_invariance` (`L6842`), `yee2d_cell_lc_transit_scaling` (`L6868`), `yee2d_cell_lc_pos` (`L6899`), `yee2d_cell_poynting_step` (`L6928`), `yee2d_finSum_telescope` (`L7052`), `yee2d_grid_poynting_balance` (`L7113`), `yee2d_grid_radiation_poynting_balance` (`L7265`), `yee2d_perimeter_radiation_strict_pos` (`L7373`), `yee2d_finSum2_ite_eq` (`L7413`), `yee2d_two_port_work_collapse` (`L7454`), `yee2d_radiation_damped_two_cap_accounting` (`L7500`) |
| **Module 23** (`Module_23.md`) | Complete Electro-Thermo-Magnetic & 2D Radiative Network Conservation, Passive Decay, & Network Clausius Second Law | `7663–8818` | `21` | `cetm_add_right_comm` (`L7670`), `cetm_div_nonneg` (`L7674`), `cetm_thermo_res_ptc_pos` (`L7685`), `cetm_thermo_res_ntc_pos` (`L7698`), `cetm_curie_inductor_work_identity` (`L7710`), `cetm_yee2d_perimeter_rad_nonneg` (`L7764`), `cetm_mosfet_three_pin_fubini_projection` (`L7776`), `cetm_mosfet_edge_diss_sum` (`L7828`), `cetm_total_elec_diss_eq` (`L8083`), `cetm_elec_diss_node_nonneg` (`L8115`), `cetm_electromagnetic_subsystem_balance` (`L8157`), `cetm_thermal_calorimetry_balance` (`L8392`), `complete_electrothermomagnetic_conservation` (`L8417`), `complete_isolated_total_energy_nonincreasing` (`L8454`), `cetm_adiabatic_enclosure_conservation_and_decay` (`L8502`), `complete_electrothermomagnetic_isothermal_equilibrium_decay` (`L8536`), `cetm_node_clausius_fourier_identity` (`L8567`), `cetm_magnetocaloric_clausius_second_law` (`L8614`), `complete_network_clausius_second_law` (`L8651`), `cetm_network_clausius_strict_pos` (`L8687`), `cetm_gouy_stodola_availability_decay` (`L8749`) |
| **Module 24** (`Module_24.md`) | Quantum Superconducting Josephson Junctions, Trigonometric Secant Laws, & SQUID Fluxoid Quantization | `8819–9398` | `20` | `josephson_ground_state_zero` (`L8868`), `jj_false_of_nonneg_of_neg_pos` (`L8874`), `jj_sin_sq_factorization` (`L8885`), `josephson_cos_abs_le_one` (`L8906`), `josephson_emergent_potential_bounds` (`L8960`), `josephson_supercurrent_step_work_identity` (`L8996`), `josephson_rcsj_step_conservation` (`L9023`), `josephson_rcsj_unforced_passive_decay` (`L9074`), `jj_sub_sub_comm` (`L9102`), `squid_loop_fluxoid_invariance` (`L9120`), `squid_pi_sin_zero_and_max_barrier` (`L9152`), `squid_half_quantum_destructive_interference` (`L9189`), `squid_half_quantum_supercurrent_zero` (`L9200`), `jj_weierstrass_denom_pos` (`L9222`), `jj_sq_div_mul_sq` (`L9226`), `jj_diff_of_squares` (`L9234`), `weierstrass_pythagoras` (`L9245`), `jj_one_sub_cosW` (`L9285`), `jj_weierstrass_secant_factorization` (`L9297`), `weierstrass_rational_josephson_witness` (`L9356`) |
| **Module 25** (`Module_25.md`) | Electromechanical Lorentz-Faraday Gyrators & Maxwell-Stress Variable-Gap MEMS Actuators (Zero Lagrangian Postulates) | `9399–10250` | `21` | `em_mul_two` (`L9406`), `em_two_mul` (`L9410`), `em_add_sub_add_left` (`L9414`), `em_add_sub_add_right` (`L9419`), `em_sub_sub_sub_cancel_left` (`L9424`), `em_diff_sq` (`L9429`), `em_bilinear_double_diff` (`L9439`), `em_midpoint_quadratic_diff` (`L9453`), `em_shifted_spring_quadratic_diff` (`L9463`), `lorentz_transducer_step_conservation` (`L9496`), `lorentz_transducer_passive_decay` (`L9598`), `mems_maxwell_force_nonneg_and_pos` (`L9661`), `mems_electrostatic_bilinear_work_decomp` (`L9678`), `mems_actuator_step_conservation` (`L9775`), `mems_actuator_passive_decay` (`L9855`), `mems_cubic_shifted_expand` (`L9889`), `mems_pull_in_cubic_factor_identity` (`L9995`), `mems_static_equilibrium_voltage_law` (`L10046`), `mems_four_g0_sub_three_x_pos` (`L10086`), `mems_static_pull_in_voltage_bound` (`L10111`), `mems_static_pull_in_equality_iff` (`L10164`) |
| **Module 26** (`Module_26.md`) | Universal Quantum-Electro-Thermo-Mechanical & 2D Radiative Network Conservation & Clausius Second Law | `10251–11772` | `24` | `uqetm_add_right_comm` (`L10258`), `uqetm_div_nonneg` (`L10262`), `uqetm_mul_sum_sub_eq_sq_sub` (`L10268`), `uqetm_lorentz_maxwell_shift` (`L10279`), `uqetm_merge_mech_diss` (`L10290`), `uqetm_cancel_magnetocaloric` (`L10300`), `uqetm_mems_maxwell_force_nonneg` (`L10324`), `uqetm_mems_cap_discrete_gradient` (`L10332`), `uqetm_josephson_pade_energy_nonneg` (`L10363`), `uqetm_josephson_pade_discrete_gradient` (`L10372`), `uqetm_mech_kinetic_hooke_bumper_grad` (`L10452`), `uqetm_mosfet_three_pin_fubini_projection` (`L10512`), `uqetm_total_diss_eq` (`L10835`), `uqetm_elec_diss_node_nonneg` (`L10884`), `uqetm_total_diss_node_nonneg` (`L10923`), `uqetm_electro_quantum_subsystem_balance` (`L10949`), `uqetm_mechanical_subsystem_balance` (`L11283`), `uqetm_thermal_calorimetry_balance` (`L11323`), `universal_qetm_first_law_conservation` (`L11352`), `universal_qetm_isolated_adiabatic_invariance` (`L11425`), `universal_qetm_closed_cavity_exact_invariance` (`L11496`), `universal_qetm_clausius_entropy_decomposition` (`L11522`), `universal_qetm_clausius_second_law` (`L11559`), `universal_qetm_gouy_stodola_availability_decay` (`L11681`) |

## 5. Machine Verification Audit Summary

- **Lean 4.15.0 `#print axioms` Audit** (Lines `22558–22910`): Every flagship theorem across Modules 1–33 prints `(no axioms)` — confirming zero `sorryAx`, zero `Classical.choice`, zero `propext`, and zero custom axioms.
- **Numerical-to-Symbolic Consistency**: All `36` Python verification tests in `axiomatic_circuit_simulator.py` and all `32` real-time interactive presets in `axiomatic_circuit_lab.html` execute the exact secant/midpoint equations certified in Modules 1–33, conserving discrete energy to IEEE-754 machine precision (`~10^-15 J`) while maintaining non-negative Clausius entropy production at every step.
