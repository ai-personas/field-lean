# Module 172: MULTI-LOOP CAPACITIVE-HODGE NON-LOCAL TIME-DEPENDENT FARADAY FLUX GAUGE ALLOCATION & EXACT CHEBYSHEV 4-JJ / 5-JJ / 6-JJ Z_3 CYCLOTOMIC HARMONIC RESUMMATION

> **Unified Master Monolith**: [`lean/axiomatic_circuits.lean`](../../lean/axiomatic_circuits.lean) (Lines 231,076–233,868 of 241,193; `2,793` lines)  
> **Lean 4.15.0 Zero-Axiom Verification**: **13 public + 35 private = 48 machine-verified theorems** (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`, `0` custom axioms)  
> **Discovery Wave**: Wave 13 (`M161–M172`) — Standout 100% COTS Circuit Breakthroughs (Marx-Farey Zeno, Galois Gap, Electrostatic Catalysis, VPD TLVR)  
> **Hardware SPICE Verification (`ngspice-39`)**: `4/4 PASS` across `pack_62_m172_hodge_flux_gauge_chebyshev_z3` (`PHYSICAL_COTS`: 4)  
> **Release**: `v173` • **Date**: `2026-12-14`

## Module Overview & Constructive Physical Walkthrough

GAUGE ALLOCATION & EXACT CHEBYSHEV 4-JJ / 5-JJ / 6-JJ Z_3 CYCLOTOMIC HARMONIC
RESUMMATION
Constructed strictly bottom-up from raw elementary circuit building blocks
(2-jet Faraday loop electromotive force, capacitive displacement + arbitrary
nonlinear branch conduction, local nodal KCL, and Chebyshev / cyclotomic
polynomial algebra) over an arbitrary `OrderedField F` (`Init`-only, zero
external imports, zero custom axioms, zero `propext`, zero `Quot.sound`,
zero `Classical.choice`, zero `sorryAx`).

## Hardware `ngspice-39` Verification Summary (`4/4 PASS`)

| Netlist ID | Circuit / Theorem Verified | Theoretical Prediction | `ngspice-39` Measured | Rel. Error / Drift | Scrutiny & Bench Tier |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `B172_01` | Multi-Loop Coupled-Toroid Capacitive-Hodge Irrotational Faraday Allocation (W_irr=[2/5,-3/5,-4/15,2/15]) & Non-Local Loop-2 Pickup | W_irr rel_err = 0.000e+00 (exact Faraday-KCL equivalence); non-local \|Phi_3\| > 0.4 \|Phi_1\|; chord error >> 10^4x W_irr | W_irr rel_err = 1.514e-06, chord rel_err = 0.0355 (23454x worse), \|Phi_3\|/\|Phi_1\| = 0.5065 | `1.514e-06` | PHYSICAL_COTS — Tier 1 ($5.50 COTS Coupled Toroid Transformer + 1-9nF Film Caps + 1N4148 Diodes) |
| `B172_02` | Opened-Branch Capacitive-Divider Equivalence (W_irr=[3/4,-1/4,-1/2,1/4]) vs 30.2% Chord & 22.1% Single-Loop (9/10) Failure | W_open = [+0.7500, -0.2500, -0.5000, +0.2500], W_irr rel_err = 0.000e+00; chord & single-loop 9/10 fail (>20%) | W_open = [+0.7500, -0.2500, -0.5000, +0.2500], W_irr err = 2.736e-06, chord err = 30.18%, 1-loop err = 22.12% | `2.736e-06` | PHYSICAL_COTS — Tier 1 ($5.50 COTS Coupled Toroid Transformer + 1-9nF Film Caps + 1N4148 Diodes) |
| `B172_03` | Chebyshev 2-Arm Antipodal 2f0 Survival No-Go vs 90-Deg Quadrature+Shunt f0 & 2f0 Cancellation with Unavoidable 4f0 Doubling | Antipodal: I_1=0, I_2>0; Quad+Shunt: I_1=I_2=0 (>100 dB null), I_3>0, and I_4(Quad+Shunt) = I_4(Antipodal) | Anti [I1,I2,I4]=[4.08e-08, 476.42, 23.6395] uA; Quad+Shunt [I1,I2,I3,I4]=[8.67e-06, 2.93e-03, 114.14, 23.6335] uA | `2.538e-04` | PHYSICAL_COTS — Tier 1 ($5.50 COTS Coupled Toroid Transformer + 1-9nF Film Caps + 1N4148 Diodes) |
| `B172_04` | 3-Arm 120-Deg Z_3 Triskelion 1N4148 Cyclotomic Resummation (>130 dB f0 & 2f0 Annihilation, >100 dB 4f0 Null & Pure 3f0 Extraction) | V_{1,2,4,5}(Z_3 sum) = 0.000 mV (>130 dB f0/2f0 rejection vs 1-arm [316.3, 188.4] mV); pure 3f0 & 6f0 output | Z_3 [10,20,30,40,60 kHz] = [0.00001, 0.00002, 158.15, 0.00011, 28.16] mV (f0/2f0/4f0 rej = 147.6/138.5/101.3 dB) | `9.430e-07` | PHYSICAL_COTS — Tier 1 ($5.50 COTS Coupled Toroid Transformer + 1-9nF Film Caps + 1N4148 Diodes) |

## Complete Public Theorem Table (13/13 Public Zero-Axiom Theorems)

| # | Exact Lean 4.15.0 Theorem Name | Monolith Lines | Statement Summary |
| :---: | :--- | :---: | :--- |
| `M172_T001` | `m172_loop_elastance_spd_and_hodge_right_inverse` | 231,844–231,857 | **Theorem 1 (`m172_loop_elastance_spd_and_hodge_right_inverse`)**: Dual Loop-Elastance Strict Positive-Definiteness, Explicit Hodge Factorization `W_irr = C⁻¹ B^T (B C⁻¹ B^T)⁻¹`, Exact Fa... |
| `M172_T002` | `m172_cutset_spd_and_spurious_faraday_acceleration_iff` | 232,083–232,102 | **Theorem 2 (`m172_cutset_spd_and_spurious_faraday_acceleration_iff`)**: From raw 2-jet Faraday loop law (`a = D^T ddpsi + W a_ext` with `B W = I_2`) and raw nodal KCL (`D (C a + i_nl) = ... |
| `M172_T003` | `m172_pythagorean_kinetic_decoupling_and_thomson_minimum_emf` | 232,238–232,254 | **Theorem 3 (`m172_pythagorean_kinetic_decoupling_and_thomson_minimum_emf`)**: Capacitive-Hodge Pythagorean Electrostatic Kinetic Decoupling & Strict Thomson Minimum-EMF Principle (both o... |
| `M172_T004` | `m172_opened_branch_divider_equals_nonlinear_irrotational_gauge` | 232,351–232,359 | **Theorem 4 (`m172_opened_branch_divider_equals_nonlinear_irrotational_gauge`)**: Algebraic Proof of Opened-Conduction Capacitive-Divider Equivalence: when all nonlinear and inductive con... |
| `M172_T005` | `m172_nonlocal_multiloop_crosstalk_and_single_loop_formula_failure` | 232,422–232,436 | **Theorem 5 (`m172_nonlocal_multiloop_crosstalk_and_single_loop_formula_failure`)**: Non-Local Multi-Loop Capacitive Crosstalk & Failure of Both Chord Gauge and Single-Loop `C2 / (C1 + C2... |
| `M172_T006` | `m172_chebyshev_passive_arm_alternating_signs` | 232,485–232,495 | **Theorem 6 (`m172_chebyshev_passive_arm_alternating_signs`)**: Exact Degree-4 Chebyshev Polynomial Basis Identities & Strict Harmonic Sign Alternation of Any Passive 2-Element Series Arm... |
| `M172_T007` | `m172_four_junction_two_arm_double_harmonic_nogo` | 232,560–232,573 | **Theorem 7 (`m172_four_junction_two_arm_double_harmonic_nogo`)**: Exact 4-Element (Two 2-Element Arms) Double-Harmonic No-Go Theorem: for *any* two passive arms with negative first harmo... |
| `M172_T008` | `m172_five_junction_quadrature_shunt_cancels_m1_m2_forces_m4` | 232,610–232,633 | **Theorem 8 (`m172_five_junction_quadrature_shunt_cancels_m1_m2_forces_m4`)**: 5-Element Quarter-Flux Quadrature + Shunt Breakthrough & Universal `m = 4` Obstruction: 1 |
| `M172_T009` | `m172_z3_rational_cosine_variety_emergent_bounds_and_triality` | 232,728–232,744 | **Theorem 9 (`m172_z3_rational_cosine_variety_emergent_bounds_and_triality`)**: Pure-Rational `Z_3` Fluxoid Cosine Variety `V_{Z_3}(F)`: 1 |
| `M172_T010` | `m172_internal_island_kcl_rational_circle_elimination` | 233,104–233,117 | **Theorem 10 (`m172_internal_island_kcl_rational_circle_elimination`)**: Bottom-Up Rational Unit-Circle Elimination of the Internal Island Phase of a 2-Element Asymmetric Series Arm (`E1 ... |
| `M172_T011` | `m172_six_junction_z3_cyclotomic_resummation` | 233,182–233,195 | **Theorem 11 (`m172_six_junction_z3_cyclotomic_resummation`)**: Exact All-Order 6-Element `Z_3` Cyclotomic Chebyshev Resummation Theorem: for *any* `E1, E2 ∈ F` (`A = E1^2 + E2^2`, `B = 2... |
| `M172_T012` | `m172_six_junction_all_order_t3_strict_monotonicity` | 233,369–233,391 | **Theorem 12 (`m172_six_junction_all_order_t3_strict_monotonicity`)**: Non-Perturbative All-Order Pure-`T_3` Total-Energy State Equation & Strict Ordering Theorem: for positive 6-element ... |
| `M172_T013` | `m172_master_hodge_and_eisenstein_z3_witness` | 233,654–233,656 | **Theorem 13 (`m172_master_hodge_and_eisenstein_z3_witness`)**: Unified Concrete Rational & Eisenstein Master Witness over Arbitrary `OrderedField F`: 1 |

## Exact Lean 4.15.0 Public Theorem Signatures

### `m172_loop_elastance_spd_and_hodge_right_inverse` (`M172_T001`, Monolith Lines 231,844–231,857)

**Summary**: **Theorem 1 (`m172_loop_elastance_spd_and_hodge_right_inverse`)**: Dual Loop-Elastance Strict Positive-Definiteness, Explicit Hodge Factorization `W_irr = C⁻¹ B^T (B C⁻¹ B^T)⁻¹`, Exact Faraday Right-Inverse `B(W_irr e) = e`, and Capacitive-Hodge Cutset Orthogonality `D(C(W_irr e)) = (0, 0)`.

```lean
theorem m172_loop_elastance_spd_and_hodge_right_inverse
    {F : Type u} [OrderedField F]
    (C : m172_CapMesh4 F)
    (h1 : (0 : F) < C.C1) (h2 : (0 : F) < C.C2)
    (h3 : (0 : F) < C.C3) (h4 : (0 : F) < C.C4) :
    (0 : F) < m172_hodgeDenom C ∧
    (∀ y : m172_Vec2 F,
      (0 : F) ≤ m172_loopElastanceQuad C y ∧
      (m172_loopElastanceQuad C y = 0 ↔ (y.u1 = 0 ∧ y.u2 = 0))) ∧
    (∀ e : m172_Vec2 F,
      m172_applyW (m172_wIrr C) e =
        m172_invCap4 C (m172_cycleBT (m172_invLoopElastance C e)) ∧
      m172_cycleB (m172_applyW (m172_wIrr C) e) = e ∧
      m172_cutsetD (m172_mulCap4 C (m172_applyW (m172_wIrr C) e)) = { u1 := 0, u2 := 0 })
```

### `m172_cutset_spd_and_spurious_faraday_acceleration_iff` (`M172_T002`, Monolith Lines 232,083–232,102)

**Summary**: **Theorem 2 (`m172_cutset_spd_and_spurious_faraday_acceleration_iff`)**: From raw 2-jet Faraday loop law (`a = D^T ddpsi + W a_ext` with `B W = I_2`) and raw nodal KCL (`D (C a + i_nl) = 0`), the equations of motion decompose into `D C D^T ddpsi + (D C W) a_ext + D i_nl = 0`, where the spurious inertial Faraday drive `(D C W) a_ext` vanishes for all `a_ext ∈ F^2` **if and only if** `W = W_irr`.

```lean
theorem m172_cutset_spd_and_spurious_faraday_acceleration_iff
    {F : Type u} [OrderedField F]
    (C : m172_CapMesh4 F)
    (h1 : (0 : F) < C.C1) (h2 : (0 : F) < C.C2)
    (h3 : (0 : F) < C.C3) (h4 : (0 : F) < C.C4)
    (W : m172_GaugeMat4x2 F)
    (hBW1 : m172_cycleB W.col1 = { u1 := 1, u2 := 0 })
    (hBW2 : m172_cycleB W.col2 = { u1 := 0, u2 := 1 }) :
    (∀ ddpsi a_ext : m172_Vec2 F, ∀ i_nl : m172_Branch4 F,
      m172_cutsetD (m172_add4 (m172_mulCap4 C
        (m172_add4 (m172_coboundaryDT ddpsi) (m172_applyW W a_ext))) i_nl) =
      { u1 := ((m172_cutsetD (m172_mulCap4 C (m172_coboundaryDT ddpsi))).u1 +
               (m172_cutsetD (m172_mulCap4 C (m172_applyW W a_ext))).u1) +
              (m172_cutsetD i_nl).u1
        u2 := ((m172_cutsetD (m172_mulCap4 C (m172_coboundaryDT ddpsi))).u2 +
               (m172_cutsetD (m172_mulCap4 C (m172_applyW W a_ext))).u2) +
              (m172_cutsetD i_nl).u2 }) ∧
    ((∀ a_ext : m172_Vec2 F,
        m172_cutsetD (m172_mulCap4 C (m172_applyW W a_ext)) = { u1 := 0, u2 := 0 }) ↔
      W = m172_wIrr C)
```

### `m172_pythagorean_kinetic_decoupling_and_thomson_minimum_emf` (`M172_T003`, Monolith Lines 232,238–232,254)

**Summary**: **Theorem 3 (`m172_pythagorean_kinetic_decoupling_and_thomson_minimum_emf`)**: Capacitive-Hodge Pythagorean Electrostatic Kinetic Decoupling & Strict Thomson Minimum-EMF Principle (both on arbitrary finite `CircuitGraph V E` and on the 2-loop 4-branch mesh): every Faraday-admissible branch voltage `v` obeying `B v = v_ext` splits `C`-orthogonally as `v = D^T dpsi + W_irr v_ext` with **zero** gyroscopic `dpsi · v_ext` cross-term: `v^T C v = dpsi^T (D C D^T) dpsi + (W_irr v_ext)^T C (W_irr v_ext)`, uniquely minimizing capacitive EMF kinetic energy at `v = W_irr v_ext`.

```lean
theorem m172_pythagorean_kinetic_decoupling_and_thomson_minimum_emf
    {F : Type u} [OrderedField F]
    (C : m172_CapMesh4 F)
    (h1 : (0 : F) < C.C1) (h2 : (0 : F) < C.C2)
    (h3 : (0 : F) < C.C3) (h4 : (0 : F) < C.C4) :
    (∀ {V E : Nat} (G : CircuitGraph V E) (cap v_irr : Fin E → F) (psi : Fin V → F),
      (∀ w : Fin V, divergence G (fun e => cap e * v_irr e) w = 0) →
      dot (coboundary G psi) (fun e => cap e * v_irr e) = 0) ∧
    (∀ (dpsi v_ext : m172_Vec2 F),
      m172_twoCapEnergy4 C (m172_add4 (m172_coboundaryDT dpsi) (m172_applyW (m172_wIrr C) v_ext)) =
        m172_cutsetCapQuad C dpsi +
        m172_twoCapEnergy4 C (m172_applyW (m172_wIrr C) v_ext)) ∧
    (∀ (v : m172_Branch4 F) (v_ext : m172_Vec2 F),
      m172_cycleB v = v_ext →
      m172_twoCapEnergy4 C (m172_applyW (m172_wIrr C) v_ext) ≤ m172_twoCapEnergy4 C v ∧
      (m172_twoCapEnergy4 C v = m172_twoCapEnergy4 C (m172_applyW (m172_wIrr C) v_ext) ↔
        v = m172_applyW (m172_wIrr C) v_ext))
```

### `m172_opened_branch_divider_equals_nonlinear_irrotational_gauge` (`M172_T004`, Monolith Lines 232,351–232,359)

**Summary**: **Theorem 4 (`m172_opened_branch_divider_equals_nonlinear_irrotational_gauge`)**: Algebraic Proof of Opened-Conduction Capacitive-Divider Equivalence: when all nonlinear and inductive conduction paths are opened (`i_nl = 0`), a branch acceleration / voltage vector `a_open ∈ F^4` satisfies raw nodal KCL `D(C a_open) = 0` and raw Faraday loop EMF `B a_open = a_ext` **if and only if** `a_open = W_irr a_ext`.

```lean
theorem m172_opened_branch_divider_equals_nonlinear_irrotational_gauge
    {F : Type u} [OrderedField F]
    (C : m172_CapMesh4 F)
    (h1 : (0 : F) < C.C1) (h2 : (0 : F) < C.C2)
    (h3 : (0 : F) < C.C3) (h4 : (0 : F) < C.C4)
    (a_open : m172_Branch4 F) (a_ext : m172_Vec2 F) :
    (m172_cycleB a_open = a_ext ∧
     m172_cutsetD (m172_mulCap4 C a_open) = { u1 := 0, u2 := 0 }) ↔
      a_open = m172_applyW (m172_wIrr C) a_ext
```

### `m172_nonlocal_multiloop_crosstalk_and_single_loop_formula_failure` (`M172_T005`, Monolith Lines 232,422–232,436)

**Summary**: **Theorem 5 (`m172_nonlocal_multiloop_crosstalk_and_single_loop_formula_failure`)**: Non-Local Multi-Loop Capacitive Crosstalk & Failure of Both Chord Gauge and Single-Loop `C2 / (C1 + C2)` Gauge: for every `C1, C2, C3, C4 > 0`, 1. Driving Loop 1 alone induces strictly non-zero opposite-sign irrotational weights on remote Loop-2 branches `e3` (`< 0`) and `e4` (`> 0`); 2. Naive chord allocation `W_chord` injects strictly negative spurious inertial current `-C2 < 0` at Node 1; 3. Naive single-loop allocation `(C2/(C1+C2), -C1/(C1+C2), 0, 0)` violates Loop-2 Faraday fluxoid neutrality, and *every* Faraday-valid gauge `w` assigning `w1 = C2 / (C1 + C2)` strictly violates irrotationality because `C2 / (C1 + C2) - (W_irr)_{1,1} = (C2 * C3 * C4) / ((C1 + C2) * Δ_C) > 0`.

```lean
theorem m172_nonlocal_multiloop_crosstalk_and_single_loop_formula_failure
    {F : Type u} [OrderedField F]
    (C : m172_CapMesh4 F)
    (h1 : (0 : F) < C.C1) (h2 : (0 : F) < C.C2)
    (h3 : (0 : F) < C.C3) (h4 : (0 : F) < C.C4) :
    (m172_wIrr C).col1.x3 < 0 ∧
    (0 : F) < (m172_wIrr C).col1.x4 ∧
    (m172_cutsetD (m172_mulCap4 C (m172_wChord (F := F)).col1)).u1 = -(C.C2) ∧
    (m172_cycleB { x1 := C.C2 / (C.C1 + C.C2)
                   x2 := -(C.C1 / (C.C1 + C.C2))
                   x3 := 0
                   x4 := 0 }).u2 = C.C2 / (C.C1 + C.C2) ∧
    C.C2 / (C.C1 + C.C2) - (m172_wIrr C).col1.x1 =
      (C.C2 * (C.C3 * C.C4)) / ((C.C1 + C.C2) * m172_hodgeDenom C) ∧
    (0 : F) < C.C2 / (C.C1 + C.C2) - (m172_wIrr C).col1.x1
```

### `m172_chebyshev_passive_arm_alternating_signs` (`M172_T006`, Monolith Lines 232,485–232,495)

**Summary**: **Theorem 6 (`m172_chebyshev_passive_arm_alternating_signs`)**: Exact Degree-4 Chebyshev Polynomial Basis Identities & Strict Harmonic Sign Alternation of Any Passive 2-Element Series Arm (`W > 0, κ > 0`): `α_1(W, κ) < 0`, `α_2(W, κ) > 0`, `α_3(W, κ) < 0`, `α_4(W, κ) > 0`, with exact monomial to Chebyshev basis conversions `2 x^2 = T_2 + 1`, `4 x^3 = T_3 + 3 T_1`, and `8 x^4 = T_4 + 4 T_2 + 3`.

```lean
theorem m172_chebyshev_passive_arm_alternating_signs
    {F : Type u} [OrderedField F]
    {W kappa : F} (hW : (0 : F) < W) (hk : (0 : F) < kappa) :
    m172_chebAlpha1 W kappa < 0 ∧
    (0 : F) < m172_chebAlpha2 W kappa ∧
    m172_chebAlpha3 W kappa < 0 ∧
    (0 : F) < m172_chebAlpha4 W kappa ∧
    (∀ x : F,
      2 * sq x = m172_chebT2 x + 1 ∧
      4 * (x * sq x) = m172_chebT3 x + 3 * m172_chebT1 x ∧
      m172_natF 8 * sq (sq x) = (m172_chebT4 x + 4 * m172_chebT2 x) + 3)
```

### `m172_four_junction_two_arm_double_harmonic_nogo` (`M172_T007`, Monolith Lines 232,560–232,573)

**Summary**: **Theorem 7 (`m172_four_junction_two_arm_double_harmonic_nogo`)**: Exact 4-Element (Two 2-Element Arms) Double-Harmonic No-Go Theorem: for *any* two passive arms with negative first harmonics (`a1a < 0, a1b < 0`) and positive second harmonics (`0 < a2a, 0 < a2b`) at unit-circle flux biases `ua^2 + va^2 = 1` and `ub^2 + vb^2 = 1`, cancelling the `m = 1` harmonic forces `a1a = a1b` and antipodal half-flux shifts `(ub, vb) = (-ua, -va)`, locking the `m = 2` double-angle vectors into constructive alignment with strictly positive squared norm `(a2a + a2b)^2 > 0`.

```lean
theorem m172_four_junction_two_arm_double_harmonic_nogo
    {F : Type u} [OrderedField F]
    {a1a a1b a2a a2b ua va ub vb : F}
    (ha1a : a1a < 0) (ha1b : a1b < 0)
    (ha2a : (0 : F) < a2a) (ha2b : (0 : F) < a2b)
    (hua : sq ua + sq va = 1) (hub : sq ub + sq vb = 1)
    (hm1x : a1a * ua + a1b * ub = 0) (hm1y : a1a * va + a1b * vb = 0) :
    a1a = a1b ∧
    ub = -ua ∧
    vb = -va ∧
    sq (a2a * m172_cos2 ua + a2b * m172_cos2 ub) +
      sq (a2a * m172_sin2 ua va + a2b * m172_sin2 ub vb) = sq (a2a + a2b) ∧
    (0 : F) < sq (a2a * m172_cos2 ua + a2b * m172_cos2 ub) +
      sq (a2a * m172_sin2 ua va + a2b * m172_sin2 ub vb)
```

### `m172_five_junction_quadrature_shunt_cancels_m1_m2_forces_m4` (`M172_T008`, Monolith Lines 232,610–232,633)

**Summary**: **Theorem 8 (`m172_five_junction_quadrature_shunt_cancels_m1_m2_forces_m4`)**: 5-Element Quarter-Flux Quadrature + Shunt Breakthrough & Universal `m = 4` Obstruction: 1. Placing two passive 2-element arms in `π/2` quadrature `(ub, vb) = (-va, ua)` with `(a1a, a1b) = (-3 g0, -4 g0)`, `a2a = a2b = h`, and adding ONE 5th single-harmonic shunt of amplitude `5 g0` at rational Pythagorean angle `((-3 ua + 4 va)/5, (-3 va - 4 ua)/5)` annihilates **both** `m = 1` and `m = 2` while preserving strictly positive `m = 3` squared norm `a3a^2 + a3b^2 > 0`; 2. **Universal `m = 4` Doubling Obstruction**: for *every* pair of passive arms (`a2a, a2b > 0`, `a4a, a4b > 0`) plus *arbitrary* `m = 1` shunts, cancelling `m = 2` forces `(c2b, s2b) = (-c2a, -s2a)` and hence identical `m = 4` vectors `(c4b, s4b) = (c4a, s4a)` with strictly positive `m = 4` squared norm `(a4a + a4b)^2 > 0`.

```lean
theorem m172_five_junction_quadrature_shunt_cancels_m1_m2_forces_m4
    {F : Type u} [OrderedField F]
    {g0 h a3a a3b ua va : F}
    (hg0 : (0 : F) < g0) (ha3a : a3a < 0) (ha3b : a3b < 0)
    (hua : sq ua + sq va = 1) :
    let ush := ((-(3 : F) * ua) + 4 * va) / m172_natF 5
    let vsh := ((-(3 : F) * va) - 4 * ua) / m172_natF 5
    (sq ush + sq vsh = 1 ∧
     ((-(3 * g0)) * ua + (-(4 * g0)) * (-va)) + (-(m172_natF 5 * g0)) * ush = 0 ∧
     ((-(3 * g0)) * va + (-(4 * g0)) * ua) + (-(m172_natF 5 * g0)) * vsh = 0 ∧
     h * m172_cos2 ua + h * m172_cos2 (-va) = 0 ∧
     h * m172_sin2 ua va + h * m172_sin2 (-va) ua = 0 ∧
     sq (a3a * m172_cos3 ua va + a3b * m172_cos3 (-va) ua) +
       sq (a3a * m172_sin3 ua va + a3b * m172_sin3 (-va) ua) = sq a3a + sq a3b ∧
     (0 : F) < sq a3a + sq a3b) ∧
    (∀ {a2a a2b a4a a4b ub vb : F},
      (0 : F) < a2a → (0 : F) < a2b → (0 : F) < a4a → (0 : F) < a4b →
      sq ub + sq vb = 1 →
      a2a * m172_cos2 ua + a2b * m172_cos2 ub = 0 →
      a2a * m172_sin2 ua va + a2b * m172_sin2 ub vb = 0 →
      sq (a4a * m172_cos2 (m172_cos2 ua) + a4b * m172_cos2 (m172_cos2 ub)) +
        sq (a4a * m172_sin2 (m172_cos2 ua) (m172_sin2 ua va) +
            a4b * m172_sin2 (m172_cos2 ub) (m172_sin2 ub vb)) = sq (a4a + a4b) ∧
      (0 : F) < sq (a4a + a4b))
```

### `m172_z3_rational_cosine_variety_emergent_bounds_and_triality` (`M172_T009`, Monolith Lines 232,728–232,744)

**Summary**: **Theorem 9 (`m172_z3_rational_cosine_variety_emergent_bounds_and_triality`)**: Pure-Rational `Z_3` Fluxoid Cosine Variety `V_{Z_3}(F)`: 1. Every `t ∈ F` maps rationally (with `1 + 3 t^2 > 0`, zero square roots!) into `V_{Z_3}(F)`; 2. **Emergent Unit-Interval Bounds (Zero Premise Inequalities)**: from `V_{Z_3}(F)` alone, `3 (1 - c_k^2) = (c_{k+1} - c_{k+2})^2 ≥ 0`, constructively forcing `-1 ≤ c_k ≤ 1`; 3. **Chebyshev `T_3` Triality & Range**: `T_3(c_0) = T_3(c_1) = T_3(c_2) = 4 c_0 c_1 c_2` with `1 - T_3(c_0) = (1 - c_0)(2 c_0 + 1)^2 ≥ 0` and `1 + T_3(c_0) = (1 + c_0)(2 c_0 - 1)^2 ≥ 0`.

```lean
theorem m172_z3_rational_cosine_variety_emergent_bounds_and_triality
    {F : Type u} [OrderedField F] :
    (∀ t : F,
      (0 : F) < 1 + 3 * sq t ∧
      m172_IsZ3CosineTriple (m172_z3RationalC0 t) (m172_z3RationalC1 t) (m172_z3RationalC2 t)) ∧
    (∀ {c0 c1 c2 : F},
      m172_IsZ3CosineTriple c0 c1 c2 →
      3 * (1 - sq c0) = sq (c1 - c2) ∧
      3 * (1 - sq c1) = sq (c2 - c0) ∧
      3 * (1 - sq c2) = sq (c0 - c1) ∧
      -(1 : F) ≤ c0 ∧ c0 ≤ 1 ∧
      m172_chebT3 c0 = 4 * (c0 * (c1 * c2)) ∧
      m172_chebT3 c1 = m172_chebT3 c0 ∧
      m172_chebT3 c2 = m172_chebT3 c0 ∧
      1 - m172_chebT3 c0 = (1 - c0) * sq (2 * c0 + 1) ∧
      1 + m172_chebT3 c0 = (1 + c0) * sq (2 * c0 - 1) ∧
      -(1 : F) ≤ m172_chebT3 c0 ∧ m172_chebT3 c0 ≤ 1)
```

### `m172_internal_island_kcl_rational_circle_elimination` (`M172_T010`, Monolith Lines 233,104–233,117)

**Summary**: **Theorem 10 (`m172_internal_island_kcl_rational_circle_elimination`)**: Bottom-Up Rational Unit-Circle Elimination of the Internal Island Phase of a 2-Element Asymmetric Series Arm (`E1 > E2 > 0`, `c^2 + s^2 = 1`, `R > 0`, `R^2 = E1^2 + E2^2 + 2 E1 E2 c`): `R^2 ≥ (E1 - E2)^2 > 0`, `(c_σ, s_σ) = ((E1 + E2 c)/R, (E2 s)/R)` lies on the unit circle, satisfies raw internal-island KCL `E1 s_σ = E2 (s c_σ - c s_σ)`, carries terminal supercurrent `(E1 E2 s)/R`, and collapses the two-junction energy `-E1 c_σ - E2 (c c_σ + s s_σ)` to `-R`.

```lean
theorem m172_internal_island_kcl_rational_circle_elimination
    {F : Type u} [OrderedField F]
    {E1 E2 c s R : F}
    (hE2 : (0 : F) < E2) (hGt : E2 < E1)
    (hcs : sq c + sq s = 1)
    (hRpos : (0 : F) < R)
    (hRsq : sq R = (sq E1 + sq E2) + 2 * ((E1 * E2) * c)) :
    (0 : F) < sq (E1 - E2) ∧
    let c_sig := (E1 + E2 * c) / R
    let s_sig := (E2 * s) / R
    (sq c_sig + sq s_sig = 1 ∧
     E1 * s_sig - E2 * (s * c_sig - c * s_sig) = 0 ∧
     E1 * s_sig = ((E1 * E2) * s) / R ∧
     -(E1 * c_sig + E2 * (c * c_sig + s * s_sig)) = -R)
```

### `m172_six_junction_z3_cyclotomic_resummation` (`M172_T011`, Monolith Lines 233,182–233,195)

**Summary**: **Theorem 11 (`m172_six_junction_z3_cyclotomic_resummation`)**: Exact All-Order 6-Element `Z_3` Cyclotomic Chebyshev Resummation Theorem: for *any* `E1, E2 ∈ F` (`A = E1^2 + E2^2`, `B = 2 E1 E2`) and *any* `Z_3` cosine triple `(c0, c1, c2) ∈ V_{Z_3}(F)`, the three arm squared-energies `r_k = A + B c_k` satisfy: 1. `r0 + r1 + r2 = 3 A` (strictly phase-independent); 2. `r0 r1 + r1 r2 + r2 r0 = 3 A^2 - (3 B^2) / 4` (strictly phase-independent); 3. `r0 r1 r2 = E1^6 + E2^6 + 2 E1^3 E2^3 T_3(c0)` (pure `T_3(c0)` to all orders!).

```lean
theorem m172_six_junction_z3_cyclotomic_resummation
    {F : Type u} [OrderedField F]
    (E1 E2 : F) {c0 c1 c2 : F}
    (hZ : m172_IsZ3CosineTriple c0 c1 c2) :
    let A := sq E1 + sq E2
    let B := 2 * (E1 * E2)
    let r0 := A + B * c0
    let r1 := A + B * c1
    let r2 := A + B * c2
    (r0 + r1) + r2 = 3 * A ∧
    (r0 * r1 + r1 * r2) + r2 * r0 = 3 * sq A - (3 * sq B) / 4 ∧
    (r0 * r1) * r2 =
      (sq (E1 * sq E1) + sq (E2 * sq E2)) +
      2 * (((E1 * sq E1) * (E2 * sq E2)) * m172_chebT3 c0)
```

### `m172_six_junction_all_order_t3_strict_monotonicity` (`M172_T012`, Monolith Lines 233,369–233,391)

**Summary**: **Theorem 12 (`m172_six_junction_all_order_t3_strict_monotonicity`)**: Non-Perturbative All-Order Pure-`T_3` Total-Energy State Equation & Strict Ordering Theorem: for positive 6-element `Z_3` arm energies `R0, R1, R2 > 0` (`R_k^2 = A + B c_k`, `E1 > E2 > 0`) and total negative potential `S = R0 + R1 + R2 = -U_tot > 0`: 1. `S^2 - 3 A = 2 (R0 R1 + R1 R2 + R2 R0) > 0` and `G(S) = R0 R1 R2 > 0` with `G(S)^2 = E1^6 + E2^6 + 2 E1^3 E2^3 T_3(c0)`; 2. `G(Sa) - G(Sb) = ((Sa - Sb) * (Sa Sb ((Sa^2 - 3 A) + (Sb^2 - 3 A) + Sa Sb) + 3 (E1 - E2)^2 (E1 + E2)^2)) / (8 Sa Sb)`, proving strict monotonicity `G(Sb) < G(Sa) ↔ Sb < Sa` and `G(Sa) = G(Sb) ↔ Sa = Sb` to **all orders** in `E2 / E1`!

```lean
theorem m172_six_junction_all_order_t3_strict_monotonicity
    {F : Type u} [OrderedField F]
    {E1 E2 : F} (hE2 : (0 : F) < E2) (hGt : E2 < E1) :
    let A := sq E1 + sq E2
    let B := 2 * (E1 * E2)
    (∀ {c0 c1 c2 R0 R1 R2 : F},
      m172_IsZ3CosineTriple c0 c1 c2 →
      (0 : F) < R0 → (0 : F) < R1 → (0 : F) < R2 →
      sq R0 = A + B * c0 → sq R1 = A + B * c1 → sq R2 = A + B * c2 →
      let S := (R0 + R1) + R2
      (0 : F) < sq S - 3 * A ∧
      m172_z3StateG A B S = (R0 * R1) * R2 ∧
      sq (m172_z3StateG A B S) =
        (sq (E1 * sq E1) + sq (E2 * sq E2)) +
        2 * (((E1 * sq E1) * (E2 * sq E2)) * m172_chebT3 c0)) ∧
    (∀ {Sa Sb : F},
      (0 : F) < Sa → (0 : F) < Sb →
      (0 : F) < sq Sa - 3 * A → (0 : F) < sq Sb - 3 * A →
      m172_z3StateG A B Sa - m172_z3StateG A B Sb =
        ((Sa - Sb) * ((Sa * Sb) * (((sq Sa - 3 * A) + (sq Sb - 3 * A)) + Sa * Sb) +
          3 * (sq (E1 - E2) * sq (E1 + E2)))) / (m172_natF 8 * (Sa * Sb)) ∧
      (m172_z3StateG A B Sb < m172_z3StateG A B Sa ↔ Sb < Sa) ∧
      (m172_z3StateG A B Sa = m172_z3StateG A B Sb ↔ Sa = Sb))
```

### `m172_master_hodge_and_eisenstein_z3_witness` (`M172_T013`, Monolith Lines 233,654–233,656)

**Summary**: **Theorem 13 (`m172_master_hodge_and_eisenstein_z3_witness`)**: Unified Concrete Rational & Eisenstein Master Witness over Arbitrary `OrderedField F`: 1. On the asymmetric 2-loop capacitive mesh `C = (1, 9, 3, 6)`, `Δ_C = 108`, `W_irr,1 = (3/4, -1/4, -1/2, 1/4)`, naive chord error is `-9 < 0`, and single-loop `9/10` exceeds `3/4` by `3/20 > 0`; 2. On the 6-element Eisenstein `Z_3` triskelion `(E1, E2) = (8, 3)` (`A = 73, B = 48`), at the rational `Z_3` vacuum `t = 0 ↦ (1, -1/2, -1/2)` (`T_3 = 1`), arm energies are exact integers `(R0, R1, R2) = (11, 7, 7)` with total energy `-S = -25` and `G(25) = 539 = 8^3 + 3^3`, strictly exceeding the barrier peak `t = 1/3 ↦ (1/2, -1, 1/2)` (`T_3 = -1`) where `r0 r1 r2 = 485^2 = (8^3 - 3^3)^2 < 539^2`.

```lean
theorem m172_master_hodge_and_eisenstein_z3_witness
    {F : Type u} [OrderedField F] :
    let C : m172_CapMesh4 F
```

## Private Constructive Helper Lemmas (35 Theorems)

All private algebraic and structural helper lemmas are equally zero-axiom verified (`Init`-only) inside `axiomatic_circuits.lean`:

`m172_natF_add` (L231,315), `m172_natF_mul` (L231,326), `m172_natF_succ_pos` (L231,337), `m172_div_eq_of_mul_eq` (L231,346), `m172_add_div` (L231,350), `m172_sub_div` (L231,354), `m172_neg_div` (L231,358), `m172_mul_div_assoc` (L231,362), `m172_div_mul_assoc` (L231,366), `m172_div_mul_div` (L231,370), `m172_sq_add` (L231,378), `m172_sq_neg` (L231,387), `m172_sq_sub` (L231,392), `m172_sq_mul` (L231,397), `m172_diff_sq` (L231,401), `m172_add_sub_add_right` (L231,406), `m172_diff_cube` (L231,410), `m172_sq_sum3` (L231,428), `m172_sub_sub_sub_comm` (L231,438), `m172_brahmagupta_orth` (L231,450), `m172_parallel_vec_norm` (L231,461), `m172_double_angle_unit` (L231,465), `m172_triple_angle_unit` (L231,493), `m172_same_sign_unit_cancel` (L231,545), `m172_hodgeDenom_pos` (L231,585), `m172_branch4_ext` (L231,593), `m172_vec2_ext` (L231,607), `m172_gauge4x2_ext` (L231,617), `m172_ker_cycleB_eq_im_coboundaryDT` (L231,628), `m172_cutsetCapQuad_eq_inner` (L231,642), `m172_cutset_adjoint_4` (L231,646), `m172_capInner4_coboundary_left` (L231,661), `m172_cutsetCap_spd` (L231,681), `m172_cutsetCap_injective` (L231,749), `m172_wIrr_col_props` (L231,765)

## Practical Real-World Engineering Applications

- **Direct Engineering Deployment**: Provides machine-verified algebraic design equations, stability/passivity certificates, and exact hardware bounds for *MULTI-LOOP CAPACITIVE-HODGE NON-LOCAL TIME-DEPENDENT FARADAY FLUX GAUGE ALLOCATION & EXACT CHEBYSHEV 4-JJ / 5-JJ / 6-JJ Z_3 CYCLOTOMIC HARMONIC RESUMMATION*.

- **`B172_01` Bench Verification**: Multi-Loop Coupled-Toroid Capacitive-Hodge Irrotational Faraday Allocation (W_irr=[2/5,-3/5,-4/15,2/15]) & Non-Local Loop-2 Pickup — verified in `ngspice-39` (`1.514e-06`) on Tier 1 ($5.50 COTS Coupled Toroid Transformer + 1-9nF Film Caps + 1N4148 Diodes).
- **`B172_02` Bench Verification**: Opened-Branch Capacitive-Divider Equivalence (W_irr=[3/4,-1/4,-1/2,1/4]) vs 30.2% Chord & 22.1% Single-Loop (9/10) Failure — verified in `ngspice-39` (`2.736e-06`) on Tier 1 ($5.50 COTS Coupled Toroid Transformer + 1-9nF Film Caps + 1N4148 Diodes).
- **`B172_03` Bench Verification**: Chebyshev 2-Arm Antipodal 2f0 Survival No-Go vs 90-Deg Quadrature+Shunt f0 & 2f0 Cancellation with Unavoidable 4f0 Doubling — verified in `ngspice-39` (`2.538e-04`) on Tier 1 ($5.50 COTS Coupled Toroid Transformer + 1-9nF Film Caps + 1N4148 Diodes).
- **`B172_04` Bench Verification**: 3-Arm 120-Deg Z_3 Triskelion 1N4148 Cyclotomic Resummation (>130 dB f0 & 2f0 Annihilation, >100 dB 4f0 Null & Pure 3f0 Extraction) — verified in `ngspice-39` (`9.430e-07`) on Tier 1 ($5.50 COTS Coupled Toroid Transformer + 1-9nF Film Caps + 1N4148 Diodes).

**Hardware Reproducibility Tier(s)**: Tier 1 ($5.50 COTS Coupled Toroid Transformer + 1-9nF Film Caps + 1N4148 Diodes).
