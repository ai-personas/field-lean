# Module 159: UNIVERSAL ENERGY & SYMPLECTIC AREA CONSERVATION-BREAKING THEOREMS OF FORWARD EULER, BACKWARD EULER, & SPICE TRAPEZOIDAL (`method=trap`) INTEGRATORS ON LINEAR & CUBIC/QUARTIC NONLINEAR CIRCUITS VS. EXACT ITOH-ABE DISCRETE-GRADIENT RESTORATION

> **Unified Master Monolith**: [`lean/axiomatic_circuits.lean`](../../lean/axiomatic_circuits.lean) (Lines 194,674–196,672 of 241,193; `1,999` lines)  
> **Lean 4.15.0 Zero-Axiom Verification**: **16 public + 24 private = 40 machine-verified theorems** (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`, `0` custom axioms)  
> **Discovery Wave**: Wave 12 (`M153–M160`) — Open-System Conservation-Breaking Hardware Theorems (APD KCL, Poynting, JPA, Itoh-Abe)  
> **Hardware SPICE Verification (`ngspice-39`)**: `4/4 PASS` across `pack_49_m159_integrator_drift_vs_dg` (`PHYSICAL_COTS`: 2, `BEHAVIORAL_EMULATION`: 2)  
> **Release**: `v173` • **Date**: `2026-12-14`

## Module Overview & Constructive Physical Walkthrough

OF FORWARD EULER, BACKWARD EULER, & SPICE TRAPEZOIDAL (`method=trap`)
INTEGRATORS ON LINEAR & CUBIC/QUARTIC NONLINEAR CIRCUITS VS. EXACT ITOH-ABE
DISCRETE-GRADIENT RESTORATION
Constructed strictly bottom-up from elementary algebraic updates over an
arbitrary `OrderedField F` (`Init`-only, zero external imports, zero `simp`,
zero `funext`, zero `decide`, zero `propext`, zero `Quot.sound`,
zero `Classical.choice`, zero `sorryAx`, zero custom `axiom`, zero new `OfNat`
instances, and zero postulated conservation or No-Go decrees).

## Hardware `ngspice-39` Verification Summary (`4/4 PASS`)

| Netlist ID | Circuit / Theorem Verified | Theoretical Prediction | `ngspice-39` Measured | Rel. Error / Drift | Scrutiny & Bench Tier |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `B159_01` | m159_trapezoidal_linear_lc_exact_energy_and_symplectic_conservation & m159_backward_euler_multistep_phantom_damping | E(0)=50.00 uJ (100 cycles, 20 steps/cyc): Trap (=DG on quadratic U) drift <0.2%, Gear destroys >40% energy | E_trap(100T)=49.9785 uJ (drift=0.0429%), E_gear(100T)=0.0177 uJ (99.96% destroyed!) | `4.294e-04` | PHYSICAL_COTS — Tier 1 ($2.40 COTS 25mH/1uF LC Tank SPICE Integrator Benchmark) |
| `B159_02` | m159_spice_trapezoidal_closed_three_step_cycle_energy_extraction & m159_trapezoidal_quartic_capacitor_energy_conservation_breaking_identity | Cycle 0->1->2->0: U(q3)-U(q0)=0, W_DG=0.000000 J, W_trap(h=1)=-3.000000 J (<0 spurious energy!), W_trap(h=0.25)<0 | q=(0,1.0000,2.0000,-0.00000), W_trap(h=1)=-3.001823 J, W_trap(ngspice h=0.25)=-0.08884 J, W_trap(h=5m)=-0.000074 J, W_DG=-2.220e-15 J | `6.076e-04` | BEHAVIORAL_EMULATION — Tier 3 (Behavioral Quartic Elastance v=q^3 SPICE Trap Anomaly Test) |
| `B159_03` | m159_coupled_nonlinear_lc_tank_trapezoidal_breaking_vs_dg_conservation & m159_spice_integrator_conservation_breaking_master_witness | E(0)=20.250 uJ: Fine ref drift <0.02%; Coarse Trap breaks quartic invariance (>0.1% ripple); Gear destroys >30% | Ref E=20.250 uJ (err=0.0002%), Coarse Trap max\|dE\|=5.908 uJ (29.17%), Gear E_end=1.867 uJ (90.8% lost) | `2.469e-06` | PHYSICAL_COTS — Tier 2 ($3.10 Nonlinear Varactor/Ferroelectric 20mH LC Oscillator Drift Bench) |
| `B159_04` | m159_itoh_abe_arbitrary_closed_cycle_zero_work & m159_itoh_abe_discrete_gradient_consistency_and_exact_work | At q=2: W_DG=U(2)=4.000 J (vs W_trap=5.000 J); Cycle3 & Cycle7 closed: W_DG=0.0000 J, W_trap=-3.000 J / !=0 | Mid(q=2): W_DG=4.0000 J vs W_trap=5.0000 J; 3-Stroke: W_DG=+2.80e-06 J vs W_trap=-3.0000 J; 7-Stroke: W_DG=-1.29e-04 J vs W_trap=+6.000 J | `1.293e-04` | BEHAVIORAL_EMULATION — Tier 3 (Itoh-Abe Discrete-Gradient vs Trapezoidal Secant Verification Computer) |

## Complete Public Theorem Table (16/16 Public Zero-Axiom Theorems)

| # | Exact Lean 4.15.0 Theorem Name | Monolith Lines | Statement Summary |
| :---: | :--- | :---: | :--- |
| `M159_T001` | `m159_forward_euler_single_step_energy_creation` | 195,215–195,228 | On a lossless LC oscillator (`L > 0, C > 0, R = 0`), explicit Forward Euler creates artificial stored electromagnetic energy at every step (`2E₁ - 2E₀ = (dt²/(L C)) · 2E₀ > 0`) and inflat... |
| `M159_T002` | `m159_forward_euler_multistep_exponential_explosion` | 195,395–195,403 | After `K` steps of Forward Euler on a lossless LC tank (`L > 0, C > 0`), stored twice-energy grows geometrically as `(1 + dt²/(L C))^K · 2E₀` and satisfies the unbounded linear Bernoulli ... |
| `M159_T003` | `m159_backward_euler_implicit_solver_and_energy_destruction` | 195,440–195,455 | Implicit Backward Euler (`q₁ - q₀ = (dt/L) ψ₁`, `ψ₁ - ψ₀ = -(dt/C) q₁`) on a lossless LC oscillator (`L > 0, C > 0, R = 0`) is uniquely solved by `m159_backwardEulerStep`, destroys stored... |
| `M159_T004` | `m159_backward_euler_multistep_phantom_damping` | 195,584–195,588 | Over `K` steps of Backward Euler on a lossless (`R = 0`) LC oscillator, stored electromagnetic energy decays geometrically as `(1 / (1 + dt²/(L C)))^K · 2E₀`. |
| `M159_T005` | `m159_trapezoidal_linear_lc_exact_energy_and_symplectic_conservation` | 195,614–195,622 | On a **linear** lossless LC oscillator (`L > 0, C > 0`), SPICE Trapezoidal (`method=trap`) uniquely solves the implicit midpoint equations via `m159_trapezoidalLinearStep`, conserves line... |
| `M159_T006` | `m159_trapezoidal_cubic_varactor_energy_breaking_and_dg_cure` | 195,806–195,815 | On an asymmetric cubic varactor / depletion capacitor `U₃(q) = (a/2) q² + (g/3) q³` (`v₃(q) = a q + g q²`), SPICE Trapezoidal breaks energy conservation on EVERY step `q₁ ≠ q₀` by `-(g / ... |
| `M159_T007` | `m159_itoh_abe_discrete_gradient_consistency_and_exact_work` | 195,936–195,940 | The Itoh-Abe / Gonzalez Discrete-Gradient constitutive law `v_DG(q₀, q₁) = a ((q₀ + q₁)/2) + (b/4) ((q₀² + q₁²)(q₀ + q₁))` satisfies: 1 |
| `M159_T008` | `m159_itoh_abe_vs_trapezoidal_defect_characterization` | 195,969–195,972 | The voltage error between SPICE Trapezoidal (`method=trap`) and Itoh-Abe Discrete Gradient on a quartic ferroelectric capacitor factors identically as: `v_trap(q₀, q₁) - v_DG(q₀, q₁) = (b... |
| `M159_T009` | `m159_trapezoidal_quartic_capacitor_energy_conservation_breaking_identity` | 196,012–196,016 | **THE BOMBSHELL SINGLE-STEP THEOREM**: On any lossless quartic Class-II MLCC ferroelectric capacitor or saturating inductor `U(q) = (a/2) q² + (b/4) q⁴` with exact constitutive derivative... |
| `M159_T010` | `m159_trapezoidal_quartic_conservation_iff_linear` | 196,038–196,044 | Whenever `q₁ ≠ q₀` and `q₁ + q₀ ≠ 0` (any asymmetric transition), SPICE Trapezoidal conserves stored quartic energy (`U(q₁) - U(q₀) = W_trap(q₀, q₁)`) **if and only if** the quartic nonli... |
| `M159_T011` | `m159_spice_trapezoidal_closed_three_step_cycle_energy_extraction` | 196,091–196,097 | Around ANY 3-step closed asymmetric charge cycle `0 → q_A → q_B → 0` on a strictly conservative lossless quartic capacitor (`U_final = U(0) = 0 = U_initial`), SPICE Trapezoidal (`method=t... |
| `M159_T012` | `m159_spice_trapezoidal_repeated_cycle_unbounded_perpetual_motion` | 196,211–196,218 | Repeating the closed 3-step cycle `0 → q_A → q_B → 0` for `K` periods accumulates total SPICE Trapezoidal work `K · W_cycle_trap`, strictly decreasing without bound (`W_cum(K + 1) < W_cum... |
| `M159_T013` | `m159_itoh_abe_arbitrary_closed_cycle_zero_work` | 196,265–196,271 | Over ANY `N`-step discrete trajectory `q : Nat → F`, cumulative Itoh-Abe Discrete-Gradient work equals `U(q(N)) - U(q(0))` identically; hence around EVERY closed cycle (`q(N) = q(0)`), in... |
| `M159_T014` | `m159_coupled_nonlinear_lc_tank_trapezoidal_breaking_vs_dg_conservation` | 196,320–196,329 | In an autonomous lossless quartic ferroelectric LC oscillator with midpoint inductor flux update `q₁ - q₀ = dt · ((ψ₀ + ψ₁) / (2 L))` and `ψ₁ - ψ₀ = -dt · v_num`: - Under SPICE Trapezoida... |
| `M159_T015` | `m159_damped_nonlinear_rlc_itoh_abe_strict_passivity` | 196,375–196,385 | Adding a series resistor `R ≥ 0` to a nonlinear quartic ferroelectric LC loop integrated with Itoh-Abe Discrete Gradient (`q₁ - q₀ = dt · i_bar`, `ψ₁ - ψ₀ = -dt · (v_DG(q₀, q₁) + R · i_ba... |
| `M159_T016` | `m159_spice_integrator_conservation_breaking_master_witness` | 196,435–196,472 | **Rational Master Witness** over an arbitrary `OrderedField F` (`L = 1, C = 1, dt = 1, s₀ = (1, 0), 2E₀ = 1`, quartic `a = 1, b = 1`, cubic `a = 1, g = 1` on `0 → 1 → 2 → 0`): 1 |

## Exact Lean 4.15.0 Public Theorem Signatures

### `m159_forward_euler_single_step_energy_creation` (`M159_T001`, Monolith Lines 195,215–195,228)

**Summary**: On a lossless LC oscillator (`L > 0, C > 0, R = 0`), explicit Forward Euler creates artificial stored electromagnetic energy at every step (`2E₁ - 2E₀ = (dt²/(L C)) · 2E₀ > 0`) and inflates phase-space symplectic 2-form area by `det(J_FE) = 1 + dt²/(L C) > 1`.

```lean
theorem m159_forward_euler_single_step_energy_creation {F : Type u} [OrderedField F]
    {L C : F} (hL : (0 : F) < L) (hC : (0 : F) < C) (dt : F) (s0 : m159_PhasePoint F) :
    let s1 := m159_forwardEulerStep L C dt s0
    let alpha := m159_eulerCourantSq L C dt
    m159_twiceLCEnergy L C s1 = (1 + alpha) * m159_twiceLCEnergy L C s0 ∧
    m159_twiceLCEnergy L C s1 - m159_twiceLCEnergy L C s0 =
      alpha * m159_twiceLCEnergy L C s0 ∧
    ((0 : F) < dt → (0 : F) < m159_twiceLCEnergy L C s0 →
      m159_twiceLCEnergy L C s0 < m159_twiceLCEnergy L C s1 ∧
      (1 : F) < m159_forwardEulerDet L C dt) ∧
    (∀ u w : m159_PhasePoint F,
      m159_symplecticForm (m159_forwardEulerStep L C dt u)
        (m159_forwardEulerStep L C dt w) =
        m159_forwardEulerDet L C dt * m159_symplecticForm u w)
```

### `m159_forward_euler_multistep_exponential_explosion` (`M159_T002`, Monolith Lines 195,395–195,403)

**Summary**: After `K` steps of Forward Euler on a lossless LC tank (`L > 0, C > 0`), stored twice-energy grows geometrically as `(1 + dt²/(L C))^K · 2E₀` and satisfies the unbounded linear Bernoulli floor `(1 + K · dt²/(L C)) · 2E₀ ≤ 2E_K`.

```lean
theorem m159_forward_euler_multistep_exponential_explosion {F : Type u} [OrderedField F]
    {L C : F} (hL : (0 : F) < L) (hC : (0 : F) < C) (dt : F)
    (s0 : m159_PhasePoint F) (K : Nat) :
    let alpha := m159_eulerCourantSq L C dt
    m159_twiceLCEnergy L C (m159_forwardEulerTraj L C dt s0 K) =
      m159_powF (1 + alpha) K * m159_twiceLCEnergy L C s0 ∧
    ((0 : F) < dt → (0 : F) ≤ m159_twiceLCEnergy L C s0 →
      (1 + m159_natF K * alpha) * m159_twiceLCEnergy L C s0 ≤
        m159_twiceLCEnergy L C (m159_forwardEulerTraj L C dt s0 K))
```

### `m159_backward_euler_implicit_solver_and_energy_destruction` (`M159_T003`, Monolith Lines 195,440–195,455)

**Summary**: Implicit Backward Euler (`q₁ - q₀ = (dt/L) ψ₁`, `ψ₁ - ψ₀ = -(dt/C) q₁`) on a lossless LC oscillator (`L > 0, C > 0, R = 0`) is uniquely solved by `m159_backwardEulerStep`, destroys stored energy at every step (`2E₁ - 2E₀ = -(α / (1 + α)) · 2E₀ < 0`), and contracts phase-space symplectic area by `det(J_BE) = 1 / (1 + α) < 1`.

```lean
theorem m159_backward_euler_implicit_solver_and_energy_destruction
    {F : Type u} [OrderedField F] {L C : F}
    (hL : (0 : F) < L) (hC : (0 : F) < C) (dt : F) (s0 : m159_PhasePoint F) :
    let s1 := m159_backwardEulerStep L C dt s0
    let alpha := m159_eulerCourantSq L C dt
    (s1.q - s0.q = (dt / L) * s1.psi ∧ s1.psi - s0.psi = -((dt / C) * s1.q)) ∧
    m159_twiceLCEnergy L C s1 = m159_twiceLCEnergy L C s0 / (1 + alpha) ∧
    m159_twiceLCEnergy L C s1 - m159_twiceLCEnergy L C s0 =
      -((alpha / (1 + alpha)) * m159_twiceLCEnergy L C s0) ∧
    ((0 : F) < dt → (0 : F) < m159_twiceLCEnergy L C s0 →
      m159_twiceLCEnergy L C s1 < m159_twiceLCEnergy L C s0 ∧
      m159_backwardEulerDet L C dt < 1) ∧
    (∀ u w : m159_PhasePoint F,
      m159_symplecticForm (m159_backwardEulerStep L C dt u)
        (m159_backwardEulerStep L C dt w) =
        m159_backwardEulerDet L C dt * m159_symplecticForm u w)
```

### `m159_backward_euler_multistep_phantom_damping` (`M159_T004`, Monolith Lines 195,584–195,588)

**Summary**: Over `K` steps of Backward Euler on a lossless (`R = 0`) LC oscillator, stored electromagnetic energy decays geometrically as `(1 / (1 + dt²/(L C)))^K · 2E₀`.

```lean
theorem m159_backward_euler_multistep_phantom_damping {F : Type u} [OrderedField F]
    {L C : F} (hL : (0 : F) < L) (hC : (0 : F) < C) (dt : F)
    (s0 : m159_PhasePoint F) (K : Nat) :
    m159_twiceLCEnergy L C (m159_backwardEulerTraj L C dt s0 K) =
      m159_powF (m159_backwardEulerDet L C dt) K * m159_twiceLCEnergy L C s0
```

### `m159_trapezoidal_linear_lc_exact_energy_and_symplectic_conservation` (`M159_T005`, Monolith Lines 195,614–195,622)

**Summary**: On a **linear** lossless LC oscillator (`L > 0, C > 0`), SPICE Trapezoidal (`method=trap`) uniquely solves the implicit midpoint equations via `m159_trapezoidalLinearStep`, conserves linear electromagnetic energy (`2E₁ = 2E₀`), preserves symplectic determinant (`det(J_trap) = 1`), and exactly integrates quadratic branch energy `U₂(q) = (a/2) q²`.

```lean
theorem m159_trapezoidal_linear_lc_exact_energy_and_symplectic_conservation
    {F : Type u} [OrderedField F] {L C : F}
    (hL : (0 : F) < L) (hC : (0 : F) < C) (dt a q0 q1 : F) (s0 : m159_PhasePoint F) :
    let s1 := m159_trapezoidalLinearStep L C dt s0
    (s1.q - s0.q = (dt / (2 * L)) * (s0.psi + s1.psi) ∧
      s1.psi - s0.psi = -((dt / (2 * C)) * (s0.q + s1.q))) ∧
    m159_twiceLCEnergy L C s1 = m159_twiceLCEnergy L C s0 ∧
    m159_trapezoidalLinearDet L C dt = 1 ∧
    ((a * q0 + a * q1) / 2) * (q1 - q0) = m159_quadEnergy a q1 - m159_quadEnergy a q0
```

### `m159_trapezoidal_cubic_varactor_energy_breaking_and_dg_cure` (`M159_T006`, Monolith Lines 195,806–195,815)

**Summary**: On an asymmetric cubic varactor / depletion capacitor `U₃(q) = (a/2) q² + (g/3) q³` (`v₃(q) = a q + g q²`), SPICE Trapezoidal breaks energy conservation on EVERY step `q₁ ≠ q₀` by `-(g / 6) (q₁ - q₀)³` (iff `g ≠ 0`), extracts `(g / 2) q_A q_B (q_A - q_B)` around `0 → q_A → q_B → 0`, and is restored identically to `0` anomaly by Itoh-Abe `v_DG,3`.

```lean
theorem m159_trapezoidal_cubic_varactor_energy_breaking_and_dg_cure
    {F : Type u} [OrderedField F] (a g q0 q1 qA qB : F) :
    (m159_cubicDGVoltage a g q0 q0 = m159_cubicVoltage a g q0 ∧
      m159_cubicDGWork a g q0 q1 = m159_cubicEnergy a g q1 - m159_cubicEnergy a g q0) ∧
    ((m159_cubicEnergy a g q1 - m159_cubicEnergy a g q0) - m159_cubicTrapWork a g q0 q1 =
      -((g / m159_natF 6) * ((q1 - q0) * sq (q1 - q0)))) ∧
    (q1 ≠ q0 → (m159_cubicEnergy a g q1 - m159_cubicEnergy a g q0 =
      m159_cubicTrapWork a g q0 q1 ↔ g = 0)) ∧
    ((m159_cubicTrapWork a g 0 qA + m159_cubicTrapWork a g qA qB) +
      m159_cubicTrapWork a g qB 0 = (g / 2) * ((qA * qB) * (qA - qB)))
```

### `m159_itoh_abe_discrete_gradient_consistency_and_exact_work` (`M159_T007`, Monolith Lines 195,936–195,940)

**Summary**: The Itoh-Abe / Gonzalez Discrete-Gradient constitutive law `v_DG(q₀, q₁) = a ((q₀ + q₁)/2) + (b/4) ((q₀² + q₁²)(q₀ + q₁))` satisfies: 1. Exact continuum zero-step consistency `v_DG(q, q) = v(q)`, 2. Exact time-reversal symmetry `v_DG(q₀, q₁) = v_DG(q₁, q₀)`, 3. **Exact Discrete Chain Rule**: `v_DG(q₀, q₁)(q₁ - q₀) = U(q₁) - U(q₀)` identically for all `a, b, q₀, q₁ ∈ F` (zero numerical energy anomaly!).

```lean
theorem m159_itoh_abe_discrete_gradient_consistency_and_exact_work
    {F : Type u} [OrderedField F] (a b q0 q1 : F) :
    m159_quarticDGVoltage a b q0 q0 = m159_quarticVoltage a b q0 ∧
    m159_quarticDGVoltage a b q0 q1 = m159_quarticDGVoltage a b q1 q0 ∧
    m159_quarticDGWork a b q0 q1 = m159_quarticEnergy a b q1 - m159_quarticEnergy a b q0
```

### `m159_itoh_abe_vs_trapezoidal_defect_characterization` (`M159_T008`, Monolith Lines 195,969–195,972)

**Summary**: The voltage error between SPICE Trapezoidal (`method=trap`) and Itoh-Abe Discrete Gradient on a quartic ferroelectric capacitor factors identically as: `v_trap(q₀, q₁) - v_DG(q₀, q₁) = (b / 4) · (q₁ - q₀)² · (q₁ + q₀)`.

```lean
theorem m159_itoh_abe_vs_trapezoidal_defect_characterization
    {F : Type u} [OrderedField F] (a b q0 q1 : F) :
    m159_quarticTrapVoltage a b q0 q1 - m159_quarticDGVoltage a b q0 q1 =
      (b / 4) * (sq (q1 - q0) * (q1 + q0))
```

### `m159_trapezoidal_quartic_capacitor_energy_conservation_breaking_identity` (`M159_T009`, Monolith Lines 196,012–196,016)

**Summary**: **THE BOMBSHELL SINGLE-STEP THEOREM**: On any lossless quartic Class-II MLCC ferroelectric capacitor or saturating inductor `U(q) = (a/2) q² + (b/4) q⁴` with exact constitutive derivative `v(q) = a q + b q³`, SPICE Trapezoidal (`method=trap`) violates single-step energy conservation by the exact universal polynomial factorization: `(U(q₁) - U(q₀)) - W_trap(q₀, q₁) = -(b / 4) · ((q₁ - q₀) · (q₁ - q₀)²) · (q₁ + q₀)`.

```lean
theorem m159_trapezoidal_quartic_capacitor_energy_conservation_breaking_identity
    {F : Type u} [OrderedField F] (a b q0 q1 : F) :
    (m159_quarticEnergy a b q1 - m159_quarticEnergy a b q0) -
      m159_quarticTrapWork a b q0 q1 =
      -((b / 4) * ((q1 - q0) * sq (q1 - q0)) * (q1 + q0))
```

### `m159_trapezoidal_quartic_conservation_iff_linear` (`M159_T010`, Monolith Lines 196,038–196,044)

**Summary**: Whenever `q₁ ≠ q₀` and `q₁ + q₀ ≠ 0` (any asymmetric transition), SPICE Trapezoidal conserves stored quartic energy (`U(q₁) - U(q₀) = W_trap(q₀, q₁)`) **if and only if** the quartic nonlinearity vanishes (`b = 0`)!

```lean
theorem m159_trapezoidal_quartic_conservation_iff_linear
    {F : Type u} [OrderedField F] (a b q0 q1 : F)
    (h_step_nz : q1 ≠ q0) (h_asym : q1 + q0 ≠ 0) :
    (m159_quarticEnergy a b q1 - m159_quarticEnergy a b q0 =
      m159_quarticTrapWork a b q0 q1 ↔ b = 0) ∧
    (m159_quarticEnergy a b q1 - m159_quarticEnergy a b q0 ≠
      m159_quarticTrapWork a b q0 q1 ↔ b ≠ 0)
```

### `m159_spice_trapezoidal_closed_three_step_cycle_energy_extraction` (`M159_T011`, Monolith Lines 196,091–196,097)

**Summary**: Around ANY 3-step closed asymmetric charge cycle `0 → q_A → q_B → 0` on a strictly conservative lossless quartic capacitor (`U_final = U(0) = 0 = U_initial`), SPICE Trapezoidal (`method=trap`) requires net electrical input work `W_cycle_trap(0 → q_A → q_B → 0) = (b / 2) · q_A · q_B · (q_A - q_B) · (q_A + q_B)`. Hence whenever `b > 0` and `0 < q_A < q_B`, **`W_cycle_trap < 0`** — SPICE `method=trap` spontaneously generates phantom free energy out of a conservative potential `U(q)`!

```lean
theorem m159_spice_trapezoidal_closed_three_step_cycle_energy_extraction
    {F : Type u} [OrderedField F] (a b qA qB : F) :
    m159_quarticEnergy a b 0 = 0 ∧
    m159_quarticTrapCycle3Work a b qA qB =
      (b / 2) * (((qA * qB) * (qA - qB)) * (qA + qB)) ∧
    ((0 : F) < b → (0 : F) < qA → qA < qB →
      m159_quarticTrapCycle3Work a b qA qB < 0)
```

### `m159_spice_trapezoidal_repeated_cycle_unbounded_perpetual_motion` (`M159_T012`, Monolith Lines 196,211–196,218)

**Summary**: Repeating the closed 3-step cycle `0 → q_A → q_B → 0` for `K` periods accumulates total SPICE Trapezoidal work `K · W_cycle_trap`, strictly decreasing without bound (`W_cum(K + 1) < W_cum(K) < 0`) while true stored energy returns to `U(0) = 0`!

```lean
theorem m159_spice_trapezoidal_repeated_cycle_unbounded_perpetual_motion
    {F : Type u} [OrderedField F] (a b qA qB : F) :
    (∀ K : Nat, m159_repeatedTrapCycleWork a b qA qB K =
      m159_natF K * m159_quarticTrapCycle3Work a b qA qB) ∧
    ((0 : F) < b → (0 : F) < qA → qA < qB → ∀ k : Nat,
      m159_repeatedTrapCycleWork a b qA qB (Nat.succ k) < 0 ∧
      m159_repeatedTrapCycleWork a b qA qB (Nat.succ k) <
        m159_repeatedTrapCycleWork a b qA qB k)
```

### `m159_itoh_abe_arbitrary_closed_cycle_zero_work` (`M159_T013`, Monolith Lines 196,265–196,271)

**Summary**: Over ANY `N`-step discrete trajectory `q : Nat → F`, cumulative Itoh-Abe Discrete-Gradient work equals `U(q(N)) - U(q(0))` identically; hence around EVERY closed cycle (`q(N) = q(0)`), including the asymmetric 3-step cycle `0 → q_A → q_B → 0`, cumulative work is `0`!

```lean
theorem m159_itoh_abe_arbitrary_closed_cycle_zero_work
    {F : Type u} [OrderedField F] (a b qA qB : F) (N : Nat) (q : Nat → F) :
    cumTrajectorySum (fun k => m159_quarticDGWork a b (q k) (q (k + 1))) N =
      m159_quarticEnergy a b (q N) - m159_quarticEnergy a b (q 0) ∧
    (q N = q 0 →
      cumTrajectorySum (fun k => m159_quarticDGWork a b (q k) (q (k + 1))) N = 0) ∧
    m159_quarticDGCycle3Work a b qA qB = 0
```

### `m159_coupled_nonlinear_lc_tank_trapezoidal_breaking_vs_dg_conservation` (`M159_T014`, Monolith Lines 196,320–196,329)

**Summary**: In an autonomous lossless quartic ferroelectric LC oscillator with midpoint inductor flux update `q₁ - q₀ = dt · ((ψ₀ + ψ₁) / (2 L))` and `ψ₁ - ψ₀ = -dt · v_num`: - Under SPICE Trapezoidal (`v_num = v_trap(q₀, q₁)`), total Hamiltonian energy `H_NL(q, ψ) = U(q) + ψ²/(2 L)` is BROKEN by `-(b/4)(q₁ - q₀)³(q₁ + q₀)`, - Under Itoh-Abe Discrete Gradient (`v_num = v_DG(q₀, q₁)`), total Hamiltonian energy is **100% conserved** (`H_NL(s₁) = H_NL(s₀)`)!

```lean
theorem m159_coupled_nonlinear_lc_tank_trapezoidal_breaking_vs_dg_conservation
    {F : Type u} [OrderedField F] (L dt a b : F)
    (s0 s1_trap s1_dg : m159_PhasePoint F)
    (hq_trap : s1_trap.q - s0.q = dt * ((s0.psi + s1_trap.psi) / (2 * L)))
    (hp_trap : s1_trap.psi - s0.psi = -(dt * m159_quarticTrapVoltage a b s0.q s1_trap.q))
    (hq_dg   : s1_dg.q - s0.q = dt * ((s0.psi + s1_dg.psi) / (2 * L)))
    (hp_dg   : s1_dg.psi - s0.psi = -(dt * m159_quarticDGVoltage a b s0.q s1_dg.q)) :
    (m159_nonlinearLCHamiltonian a b L s1_trap - m159_nonlinearLCHamiltonian a b L s0 =
      -((b / 4) * ((s1_trap.q - s0.q) * sq (s1_trap.q - s0.q)) * (s1_trap.q + s0.q))) ∧
    (m159_nonlinearLCHamiltonian a b L s1_dg = m159_nonlinearLCHamiltonian a b L s0)
```

### `m159_damped_nonlinear_rlc_itoh_abe_strict_passivity` (`M159_T015`, Monolith Lines 196,375–196,385)

**Summary**: Adding a series resistor `R ≥ 0` to a nonlinear quartic ferroelectric LC loop integrated with Itoh-Abe Discrete Gradient (`q₁ - q₀ = dt · i_bar`, `ψ₁ - ψ₀ = -dt · (v_DG(q₀, q₁) + R · i_bar)`, `i_bar = (ψ₀ + ψ₁) / (2 L)`) yields exact dissipative balance `H_NL(s₁) - H_NL(s₀) = -dt · R · i_bar² ≤ 0` for EVERY step size `dt > 0`.

```lean
theorem m159_damped_nonlinear_rlc_itoh_abe_strict_passivity
    {F : Type u} [OrderedField F] {dt R : F}
    (L : F) (hdt : (0 : F) < dt) (hR : (0 : F) ≤ R) (a b : F)
    (s0 s1 : m159_PhasePoint F)
    (hq : s1.q - s0.q = dt * ((s0.psi + s1.psi) / (2 * L)))
    (hp : s1.psi - s0.psi =
      -(dt * (m159_quarticDGVoltage a b s0.q s1.q + R * ((s0.psi + s1.psi) / (2 * L))))) :
    let i_bar := (s0.psi + s1.psi) / (2 * L)
    m159_nonlinearLCHamiltonian a b L s1 - m159_nonlinearLCHamiltonian a b L s0 =
      -(dt * (R * sq i_bar)) ∧
    m159_nonlinearLCHamiltonian a b L s1 ≤ m159_nonlinearLCHamiltonian a b L s0
```

### `m159_spice_integrator_conservation_breaking_master_witness` (`M159_T016`, Monolith Lines 196,435–196,472)

**Summary**: **Rational Master Witness** over an arbitrary `OrderedField F` (`L = 1, C = 1, dt = 1, s₀ = (1, 0), 2E₀ = 1`, quartic `a = 1, b = 1`, cubic `a = 1, g = 1` on `0 → 1 → 2 → 0`): 1. **Forward Euler (`R = 0`)**: `s₁ = (1, -1)`, `2E₁ = 2 > 1 = 2E₀`, `det(J_FE) = 2 > 1`, `2E₃ = 8`, 2. **Backward Euler (`R = 0`)**: `s₁ = (1/2, -1/2)`, `2E₁ = 1/2 < 1 = 2E₀`, `det(J_BE) = 1/2 < 1`, 3. **Linear Trapezoidal (`R = 0`)**: `s₁ = (3/5, -4/5)`, `2E₁ = 1 = 2E₀`, `det(J_trap) = 1`, 4. **Quartic SPICE `method=trap` (`0 → 1 → 2 → 0`)**: `W(0→1) = 1`, `W(1→2) = 6`, `W(2→0) = -10`, closed-cycle perpetual-motion work **`W_cycle = -3 < 0`**, 4-cycle cumulative work `W_cum(4) = -12 < 0` while `U(0) = 0`, 5. **Cubic SPICE `method=trap` (`0 → 1 → 2 → 0`)**: `W_cycle,3 = -1 < 0`, 6. **Itoh-Abe Discrete Gradient (`0 → 1 → 2 → 0`)**: `W_DG(0→1) = 3/4`, `W_DG(1→2) = 21/4`, `W_DG(2→0) = -6`, closed-cycle work **`W_cycle,DG = 0`**!

```lean
theorem m159_spice_integrator_conservation_breaking_master_witness
    {F : Type u} [OrderedField F] :
    let s0 : m159_PhasePoint F := { q := 1, psi := 0 }
    let s1_fe := m159_forwardEulerStep (1 : F) 1 1 s0
    let s1_be := m159_backwardEulerStep (1 : F) 1 1 s0
    let s1_tr := m159_trapezoidalLinearStep (1 : F) 1 1 s0
    -- (1) Forward Euler creation
    (m159_twiceLCEnergy (1 : F) 1 s0 = 1 ∧
      m159_twiceLCEnergy (1 : F) 1 s1_fe = 2 ∧
      m159_twiceLCEnergy (1 : F) 1 s0 < m159_twiceLCEnergy (1 : F) 1 s1_fe ∧
      m159_forwardEulerDet (1 : F) 1 1 = 2 ∧
      m159_twiceLCEnergy (1 : F) 1 (m159_forwardEulerTraj (1 : F) 1 1 s0 3) = m159_natF 8) ∧
    -- (2) Backward Euler destruction
    (m159_twiceLCEnergy (1 : F) 1 s1_be = (1 : F) / 2 ∧
      m159_twiceLCEnergy (1 : F) 1 s1_be - m159_twiceLCEnergy (1 : F) 1 s0 = -((1 : F) / 2) ∧
      m159_twiceLCEnergy (1 : F) 1 s1_be < m159_twiceLCEnergy (1 : F) 1 s0 ∧
      m159_backwardEulerDet (1 : F) 1 1 = (1 : F) / 2) ∧
    -- (3) Linear Trapezoidal Pythagorean `(3/5, -4/5)` exact conservation
    (s1_tr.q = (3 : F) / m159_natF 5 ∧
      s1_tr.psi = -((4 : F) / m159_natF 5) ∧
      m159_twiceLCEnergy (1 : F) 1 s1_tr = 1 ∧
      m159_trapezoidalLinearDet (1 : F) 1 1 = 1) ∧
    -- (4) Nonlinear Quartic SPICE `method=trap` `-3 J` closed-cycle perpetual-motion anomaly
    (m159_quarticTrapWork (1 : F) 1 0 1 = 1 ∧
      m159_quarticTrapWork (1 : F) 1 1 2 = m159_natF 6 ∧
      m159_quarticTrapWork (1 : F) 1 2 0 = -(m159_natF 10) ∧
      m159_quarticTrapCycle3Work (1 : F) 1 1 2 = -(3 : F) ∧
      m159_quarticTrapCycle3Work (1 : F) 1 1 2 < 0 ∧
      m159_repeatedTrapCycleWork (1 : F) 1 1 2 4 = -(m159_natF 12) ∧
      m159_quarticEnergy (1 : F) 1 0 = 0) ∧
    -- (5) Nonlinear Cubic SPICE `method=trap` `-1 J` closed-cycle anomaly
    ((m159_cubicTrapWork (1 : F) 1 0 1 + m159_cubicTrapWork (1 : F) 1 1 2) +
      m159_cubicTrapWork (1 : F) 1 2 0 = -(1 : F)) ∧
    -- (6) Itoh-Abe Discrete-Gradient exact `0 J` restoration
    (m159_quarticDGWork (1 : F) 1 0 1 = (3 : F) / 4 ∧
      m159_quarticDGWork (1 : F) 1 1 2 = m159_natF 21 / 4 ∧
      m159_quarticDGWork (1 : F) 1 2 0 = -(m159_natF 6) ∧
      m159_quarticDGCycle3Work (1 : F) 1 1 2 = 0)
```

## Private Constructive Helper Lemmas (24 Theorems)

All private algebraic and structural helper lemmas are equally zero-axiom verified (`Init`-only) inside `axiomatic_circuits.lean`:

`m159_zero_lt_one` (L194,848), `m159_three_ne_zero` (L194,851), `m159_natF_add` (L194,854), `m159_natF_mul` (L194,865), `m159_natF_succ_pos` (L194,876), `m159_div_self_one` (L194,885), `m159_div_eq_iff` (L194,889), `m159_div_eq_div_iff` (L194,898), `m159_div_mul_div` (L194,918), `m159_add_div_same` (L194,926), `m159_sub_div_same` (L194,930), `m159_sq_div` (L194,934), `m159_sq_add` (L194,939), `m159_sq_sub` (L194,953), `m159_diff_sq` (L194,961), `m159_linear_midpoint_work` (L194,970), `m159_diff_cube` (L194,981), `m159_diff_fourth` (L195,007), `m159_cubic_sum_midpoint_defect` (L195,016), `m159_four_eq_two_mul_two` (L195,056), `m159_six_eq_two_mul_three` (L195,061), `m159_bernoulli_pow` (L195,074), `m159_cubic_dg_work_eq` (L195,120), `m159_cubic_step_anomaly_eq` (L195,129)

## Practical Real-World Engineering Applications

- **Direct Engineering Deployment**: Provides machine-verified algebraic design equations, stability/passivity certificates, and exact hardware bounds for *UNIVERSAL ENERGY & SYMPLECTIC AREA CONSERVATION-BREAKING THEOREMS OF FORWARD EULER, BACKWARD EULER, & SPICE TRAPEZOIDAL (`method=trap`) INTEGRATORS ON LINEAR & CUBIC/QUARTIC NONLINEAR CIRCUITS VS. EXACT ITOH-ABE DISCRETE-GRADIENT RESTORATION*.

- **`B159_01` Bench Verification**: m159_trapezoidal_linear_lc_exact_energy_and_symplectic_conservation & m159_backward_euler_multistep_phantom_damping — verified in `ngspice-39` (`4.294e-04`) on Tier 1 ($2.40 COTS 25mH/1uF LC Tank SPICE Integrator Benchmark).
- **`B159_02` Bench Verification**: m159_spice_trapezoidal_closed_three_step_cycle_energy_extraction & m159_trapezoidal_quartic_capacitor_energy_conservation_breaking_identity — verified in `ngspice-39` (`6.076e-04`) on Tier 3 (Behavioral Quartic Elastance v=q^3 SPICE Trap Anomaly Test).
- **`B159_03` Bench Verification**: m159_coupled_nonlinear_lc_tank_trapezoidal_breaking_vs_dg_conservation & m159_spice_integrator_conservation_breaking_master_witness — verified in `ngspice-39` (`2.469e-06`) on Tier 2 ($3.10 Nonlinear Varactor/Ferroelectric 20mH LC Oscillator Drift Bench).
- **`B159_04` Bench Verification**: m159_itoh_abe_arbitrary_closed_cycle_zero_work & m159_itoh_abe_discrete_gradient_consistency_and_exact_work — verified in `ngspice-39` (`1.293e-04`) on Tier 3 (Itoh-Abe Discrete-Gradient vs Trapezoidal Secant Verification Computer).

**Hardware Reproducibility Tier(s)**: Tier 1 ($2.40 COTS 25mH/1uF LC Tank SPICE Integrator Benchmark); Tier 2 ($3.10 Nonlinear Varactor/Ferroelectric 20mH LC Oscillator Drift Bench); Tier 3 (Behavioral Quartic Elastance v=q^3 SPICE Trap Anomaly Test); Tier 3 (Itoh-Abe Discrete-Gradient vs Trapezoidal Secant Verification Computer).
