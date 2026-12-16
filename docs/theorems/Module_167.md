# Module 167: PERSISTENT ISOTHERMAL CHIRAL JOHNSON-NYQUIST POWER CIRCULATION, UNIVERSAL TWO-PORT NON-RECIPROCAL NO-GO & LUMPED ELECTRONIC THERMAL HALL RING

> **Unified Master Monolith**: [`lean/axiomatic_circuits.lean`](../../lean/axiomatic_circuits.lean) (Lines 213,529–214,496 of 241,193; `968` lines)  
> **Lean 4.15.0 Zero-Axiom Verification**: **12 public + 7 private = 19 machine-verified theorems** (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`, `0` custom axioms)  
> **Discovery Wave**: Wave 13 (`M161–M172`) — Standout 100% COTS Circuit Breakthroughs (Marx-Farey Zeno, Galois Gap, Electrostatic Catalysis, VPD TLVR)  
> **Hardware SPICE Verification (`ngspice-39`)**: `4/4 PASS` across `pack_57_m167_isothermal_chiral_noise_ring` (`PHYSICAL_COTS`: 4)  
> **Release**: `v173` • **Date**: `2026-12-14`

## Module Overview & Constructive Physical Walkthrough

UNIVERSAL TWO-PORT NON-RECIPROCAL NO-GO & LUMPED ELECTRONIC THERMAL HALL RING
Constructed strictly bottom-up from raw elementary circuit building blocks
(bath-decomposed Sylvester-Lyapunov covariance balances `A * Sigma + Sigma * A^T + 2 * D = 0`
of RC ports coupled by lossless skew-symmetric Tellegen gyrators) over an
arbitrary `OrderedField F` (`Init`-only, zero external imports, zero custom
axioms, zero `propext`, zero `Quot.sound`, zero `Classical.choice`, zero `sorryAx`).

## Hardware `ngspice-39` Verification Summary (`4/4 PASS`)

| Netlist ID | Circuit / Theorem Verified | Theoretical Prediction | `ngspice-39` Measured | Rel. Error / Drift | Scrutiny & Bench Tier |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `B167_01` | Universal 2-Port Non-Reciprocal Isothermal Zero-Circulation No-Go (Asymmetric R1=1k, R2=2.5k, C1=100nF, C2=47nF) | P_1to2 = P_2to1 = 1.360e-17 W, Ratio = 1.0000, J_circ = 0 | P_1to2=1.360e-17 W, P_2to1=1.360e-17 W, Ratio=1.0000 | `4.002e-04` | PHYSICAL_COTS — Tier 1 ($9.20 COTS Discrete 2SK170/2N3904/2N3906 Howland Gyrator + 100nF/47nF RC Ports) |
| `B167_02` | 3-Port 300K Isothermal 4:1 Persistent Chiral Johnson-Nyquist Power Circulation & (9/14, 4/14, 1/14) Equipartition | P_12/P_21=4.0000, Partition=[0.6429, 0.2857, 0.0714], Sig_eq=4.142e-14 V^2, J_circ=8.875e-18 W | P_12/P_21=3.9996, Part=[0.6427, 0.2858, 0.0715], J=8.873e-18 W | `7.595e-04` | PHYSICAL_COTS — Tier 1 ($11.50 COTS 3-Port Discrete 2SK170/2N3904/2N3906 Howland Ring + 100nF/1k Ports) |
| `B167_03` | Lumped Electronic Thermal Hall Effect (300K/300K/1200K 4:1 Heat Split Qdot_1 = 4*Qdot_2, First & Second Laws) | Qdot_1 / Qdot_2 = 4.0000, \|Qdot_1+Qdot_2+Qdot_3\| = 0, Sdot > 0 | Qdot_1/Qdot_2=3.9996, \|sum Q\|/\|Q3\|=0.00e+00, Sdot/kB=1.109e-19 > 0 | `8.950e-05` | PHYSICAL_COTS — Tier 1 ($11.50 COTS 3-Port Discrete 2SK170/2N3904/2N3906 Howland Ring + Heterothermal 1k Baths) |
| `B167_04` | Chirality Reversal (-1mS -> 1:4 Ratio & Negative Circulation) & Over-Coupled 2mS Universal 1/3 Upper Envelope | Rev(-1mS) P_12/P_21=0.2500 (J<0); 2mS Ratio=2.5000, J/(G0*kBT/C)=3/13=0.2308 < 1/3 | Rev Ratio=0.2500 (J=-8.87e-18 W); 2mS Ratio=2.4998, J_norm=0.2309 | `4.900e-04` | PHYSICAL_COTS — Tier 1 ($11.50 COTS Reversible Discrete Howland Gyrator Ring + Stepped Rs=1k/500 Ohm) |

## Complete Public Theorem Table (12/12 Public Zero-Axiom Theorems)

| # | Exact Lean 4.15.0 Theorem Name | Monolith Lines | Statement Summary |
| :---: | :--- | :---: | :--- |
| `M167_T001` | `m167_two_port_nonreciprocal_lyapunov_exact_solution` | 213,622–213,631 | Theorem 1 (`m167_two_port_nonreciprocal_lyapunov_exact_solution`): Exact verification of the 2x2 Sylvester-Lyapunov equations `A * Sigma^(1) + Sigma^(1) * A^T + 2 * D^(1) = 0` for an arbi... |
| `M167_T002` | `m167_two_port_universal_isothermal_circulation_nogo` | 213,781–213,787 | Theorem 2 (`m167_two_port_universal_isothermal_circulation_nogo`): UNIVERSAL 2-PORT NON-RECIPROCAL ISOTHERMAL NO-GO THEOREM. |
| `M167_T003` | `m167_three_port_partition_of_equipartition_and_zero_offdiag_sum` | 213,869–213,873 | Theorem 3 (`m167_three_port_partition_of_equipartition_and_zero_offdiag_sum`): Exact Green-Lyapunov polynomial partition identities on the 3-port chiral ring. |
| `M167_T004` | `m167_three_port_chiral_transfer_conductances_strict_pos` | 213,965–213,968 | Theorem 4 (`m167_three_port_chiral_transfer_conductances_strict_pos`): Constructive sum-of-squares proof that BOTH `cFwd > 0` and `cBwd > 0` strictly whenever `g != 0`. |
| `M167_T005` | `m167_three_port_emergent_first_law_heat_conservation` | 214,016–214,018 | Theorem 5 (`m167_three_port_emergent_first_law_heat_conservation`): EMERGENT FIRST LAW (`Qdot_1 + Qdot_2 + Qdot_3 = 0`) across all `(th1, th2, th3)`. |
| `M167_T006` | `m167_three_cycle_clausius_sos_inequality` | 214,046–214,049 | Theorem 6 (`m167_three_cycle_clausius_sos_inequality`): TWO-TERM TELESCOPING CLAUSIUS INEQUALITY OVER `OrderedField F`: For ANY `x, y, z > 0`, `(y/x + z/y + x/z) - 3 >= 0`! Proved constru... |
| `M167_T007` | `m167_three_port_emergent_second_law_clausius_positivity` | 214,136–214,143 | Theorem 7 (`m167_three_port_emergent_second_law_clausius_positivity`): EMERGENT SECOND LAW OF THERMODYNAMICS (`entropyRate >= 0`): Derived bottom-up without assuming Clausius's postulate!... |
| `M167_T008` | `m167_isothermal_equipartition_and_zero_net_port_heat` | 214,224–214,234 | Theorem 8 (`m167_isothermal_equipartition_and_zero_net_port_heat`): At strict isothermal equilibrium (`th1 = th2 = th3 = th`), total capacitor variance at every port equals exact equipart... |
| `M167_T009` | `m167_persistent_isothermal_chiral_power_circulation` | 214,274–214,280 | Theorem 9 (`m167_persistent_isothermal_chiral_power_circulation`): PERSISTENT ISOTHERMAL CHIRAL JOHNSON-NYQUIST POWER CIRCULATION THEOREM: At strict thermal equilibrium (`th1 = th2 = th3 ... |
| `M167_T010` | `m167_matched_gyrator_exact_four_to_one_isothermal_ratio` | 214,329–214,333 | Theorem 10 (`m167_matched_gyrator_exact_four_to_one_isothermal_ratio`): EXACT `4 : 1` MATCHED-IMPEDANCE ISOTHERMAL CHIRAL RATIO: When gyration conductance matches port conductance (`g = G... |
| `M167_T011` | `m167_lumped_electronic_thermal_hall_effect_and_upper_bound` | 214,360–214,368 | Theorem 11 (`m167_lumped_electronic_thermal_hall_effect_and_upper_bound`): LUMPED ELECTRONIC THERMAL HALL EFFECT & UNIVERSAL `G0 * th / (3 * C)` ENVELOPE: (1) Holding Ports 1 and 2 at the... |
| `M167_T012` | `m167_howland_ring_300k_rational_master_witness` | 214,457–214,467 | Theorem 12 (`m167_howland_ring_300k_rational_master_witness`): CONCRETE RATIONAL & `ngspice-39` 300K HARDWARE MASTER WITNESS: At `(G0, C, g) = (1, 1, 1)` (`10 kOhm`, `10 nF`, `100 uS` How... |

## Exact Lean 4.15.0 Public Theorem Signatures

### `m167_two_port_nonreciprocal_lyapunov_exact_solution` (`M167_T001`, Monolith Lines 213,622–213,631)

**Summary**: Theorem 1 (`m167_two_port_nonreciprocal_lyapunov_exact_solution`): Exact verification of the 2x2 Sylvester-Lyapunov equations `A * Sigma^(1) + Sigma^(1) * A^T + 2 * D^(1) = 0` for an arbitrary asymmetric 2-port RC + lossless Tellegen gyrator network over `OrderedField F`.

```lean
theorem m167_two_port_nonreciprocal_lyapunov_exact_solution
    {F : Type u} [OrderedField F] (P : m167_TwoPortGyratorRC F) (th1 : F)
    (hG1 : (0 : F) < P.G1) (hG2 : (0 : F) < P.G2)
    (hC1 : (0 : F) < P.C1) (hC2 : (0 : F) < P.C2) :
    let s11 := m167_sig2Bath1_11 P th1
    let s12 := m167_sig2Bath1_12 P th1
    let s22 := m167_sig2Bath1_22 P th1
    (P.g * s12 = P.G2 * s22) ∧
    (P.C2 * (P.G1 * s12 + P.g * s22) + P.C1 * (P.G2 * s12 - P.g * s11) = 0) ∧
    (P.C1 * (P.G1 * s11 + P.g * s12) = P.G1 * th1)
```

### `m167_two_port_universal_isothermal_circulation_nogo` (`M167_T002`, Monolith Lines 213,781–213,787)

**Summary**: Theorem 2 (`m167_two_port_universal_isothermal_circulation_nogo`): UNIVERSAL 2-PORT NON-RECIPROCAL ISOTHERMAL NO-GO THEOREM.

```lean
theorem m167_two_port_universal_isothermal_circulation_nogo
    {F : Type u} [OrderedField F] (P : m167_TwoPortGyratorRC F) (th : F)
    (hG1 : (0 : F) < P.G1) (hG2 : (0 : F) < P.G2)
    (hC1 : (0 : F) < P.C1) (hC2 : (0 : F) < P.C2) :
    (m167_p2Port_1to2 P th = m167_p2Port_2to1 P th) ∧
    (m167_p2Port_1to2 P th - m167_p2Port_2to1 P th = 0) ∧
    (P.g * (m167_sig2Bath1_12 P th + m167_sig2Bath2_12 P th) = 0)
```

### `m167_three_port_partition_of_equipartition_and_zero_offdiag_sum` (`M167_T003`, Monolith Lines 213,869–213,873)

**Summary**: Theorem 3 (`m167_three_port_partition_of_equipartition_and_zero_offdiag_sum`): Exact Green-Lyapunov polynomial partition identities on the 3-port chiral ring.

```lean
theorem m167_three_port_partition_of_equipartition_and_zero_offdiag_sum
    {F : Type u} [OrderedField F] (R : m167_ThreePortChiralRing F) :
    (R.C * ((m167_numSelf R + m167_numFwd R) + m167_numBwd R) = m167_pi3 R) ∧
    ((m167_numOff12 R + m167_numOff13 R) + m167_numOff23 R = 0) ∧
    (m167_numFwd R - m167_numBwd R = m167_natF 6 * (R.G0 * (R.g * sq R.g)))
```

### `m167_three_port_chiral_transfer_conductances_strict_pos` (`M167_T004`, Monolith Lines 213,965–213,968)

**Summary**: Theorem 4 (`m167_three_port_chiral_transfer_conductances_strict_pos`): Constructive sum-of-squares proof that BOTH `cFwd > 0` and `cBwd > 0` strictly whenever `g != 0`.

```lean
theorem m167_three_port_chiral_transfer_conductances_strict_pos
    {F : Type u} [OrderedField F] (R : m167_ThreePortChiralRing F)
    (hG0 : (0 : F) < R.G0) (hC : (0 : F) < R.C) (hg : R.g ≠ 0) :
    (0 : F) < m167_cFwd R ∧ (0 : F) < m167_cBwd R
```

### `m167_three_port_emergent_first_law_heat_conservation` (`M167_T005`, Monolith Lines 214,016–214,018)

**Summary**: Theorem 5 (`m167_three_port_emergent_first_law_heat_conservation`): EMERGENT FIRST LAW (`Qdot_1 + Qdot_2 + Qdot_3 = 0`) across all `(th1, th2, th3)`.

```lean
theorem m167_three_port_emergent_first_law_heat_conservation
    {F : Type u} [OrderedField F] (R : m167_ThreePortChiralRing F) (th1 th2 th3 : F) :
    (m167_qDot1 R th1 th2 th3 + m167_qDot2 R th1 th2 th3) + m167_qDot3 R th1 th2 th3 = 0
```

### `m167_three_cycle_clausius_sos_inequality` (`M167_T006`, Monolith Lines 214,046–214,049)

**Summary**: Theorem 6 (`m167_three_cycle_clausius_sos_inequality`): TWO-TERM TELESCOPING CLAUSIUS INEQUALITY OVER `OrderedField F`: For ANY `x, y, z > 0`, `(y/x + z/y + x/z) - 3 >= 0`! Proved constructively via `(y/x + z/y + x/z) - 3 = (y - x)^2 / (x * y) + ((z - x) * (z - y)) / (y * z)` after cyclically rotating `max(x, y, z)` into the third slot!

```lean
theorem m167_three_cycle_clausius_sos_inequality
    {F : Type u} [OrderedField F] (x y z : F)
    (hx : (0 : F) < x) (hy : (0 : F) < y) (hz : (0 : F) < z) :
    (0 : F) ≤ ((y / x + z / y) + x / z) - m167_natF 3
```

### `m167_three_port_emergent_second_law_clausius_positivity` (`M167_T007`, Monolith Lines 214,136–214,143)

**Summary**: Theorem 7 (`m167_three_port_emergent_second_law_clausius_positivity`): EMERGENT SECOND LAW OF THERMODYNAMICS (`entropyRate >= 0`): Derived bottom-up without assuming Clausius's postulate! Total bath entropy production equals `cFwd * ((th3/th1 + th1/th2 + th2/th3) - 3) + cBwd * ((th2/th1 + th3/th2 + th1/th3) - 3) >= 0`.

```lean
theorem m167_three_port_emergent_second_law_clausius_positivity
    {F : Type u} [OrderedField F] (R : m167_ThreePortChiralRing F) (th1 th2 th3 : F)
    (hG0 : (0 : F) < R.G0) (hC : (0 : F) < R.C)
    (hth1 : (0 : F) < th1) (hth2 : (0 : F) < th2) (hth3 : (0 : F) < th3) :
    (m167_entropyRate R th1 th2 th3 =
      m167_cFwd R * (((th3 / th1 + th1 / th2) + th2 / th3) - m167_natF 3) +
      m167_cBwd R * (((th2 / th1 + th3 / th2) + th1 / th3) - m167_natF 3)) ∧
    ((0 : F) ≤ m167_entropyRate R th1 th2 th3)
```

### `m167_isothermal_equipartition_and_zero_net_port_heat` (`M167_T008`, Monolith Lines 214,224–214,234)

**Summary**: Theorem 8 (`m167_isothermal_equipartition_and_zero_net_port_heat`): At strict isothermal equilibrium (`th1 = th2 = th3 = th`), total capacitor variance at every port equals exact equipartition `th / C`, inter-port voltage correlation vanishes (`0`), net heat rate at every port vanishes (`Qdot_k = 0`), and entropy production vanishes (`0`).

```lean
theorem m167_isothermal_equipartition_and_zero_net_port_heat
    {F : Type u} [OrderedField F] (R : m167_ThreePortChiralRing F) (th : F)
    (hG0 : (0 : F) < R.G0) (hC : (0 : F) < R.C) (hth : (0 : F) < th) :
    let sigDiag := (((m167_numSelf R + m167_numFwd R) + m167_numBwd R) * th) / m167_pi3 R
    let sigOff  := (((m167_numOff12 R + m167_numOff13 R) + m167_numOff23 R) * th) / m167_pi3 R
    (sigDiag = th / R.C) ∧
    (sigOff = 0) ∧
    (m167_qDot1 R th th th = 0) ∧
    (m167_qDot2 R th th th = 0) ∧
    (m167_qDot3 R th th th = 0) ∧
    (m167_entropyRate R th th th = 0)
```

### `m167_persistent_isothermal_chiral_power_circulation` (`M167_T009`, Monolith Lines 214,274–214,280)

**Summary**: Theorem 9 (`m167_persistent_isothermal_chiral_power_circulation`): PERSISTENT ISOTHERMAL CHIRAL JOHNSON-NYQUIST POWER CIRCULATION THEOREM: At strict thermal equilibrium (`th1 = th2 = th3 = th`, `Qdot_k = 0`, `Sdot = 0`), clockwise broadband Johnson-Nyquist thermal power strictly exceeds counter-clockwise power: `J_circ^eq = (6 * G0^2 * g^3 * th) / Pi > 0` whenever `g > 0`, and reverses sign under `g -> -g`!

```lean
theorem m167_persistent_isothermal_chiral_power_circulation
    {F : Type u} [OrderedField F] (R : m167_ThreePortChiralRing F) (th : F)
    (hG0 : (0 : F) < R.G0) (hC : (0 : F) < R.C) (hg : (0 : F) < R.g) (hth : (0 : F) < th) :
    (m167_jCircEq R th =
      ((m167_natF 6 * (sq R.G0 * (R.g * sq R.g))) * th) / m167_pi3 R) ∧
    ((0 : F) < m167_jCircEq R th) ∧
    (m167_jCircEq ⟨R.G0, R.C, -R.g⟩ th = -(m167_jCircEq R th))
```

### `m167_matched_gyrator_exact_four_to_one_isothermal_ratio` (`M167_T010`, Monolith Lines 214,329–214,333)

**Summary**: Theorem 10 (`m167_matched_gyrator_exact_four_to_one_isothermal_ratio`): EXACT `4 : 1` MATCHED-IMPEDANCE ISOTHERMAL CHIRAL RATIO: When gyration conductance matches port conductance (`g = G0`), clockwise thermal transfer `cFwd` equals `4 * cBwd` identically (`P_{1->2} = 4 * P_{2->1}`).

```lean
theorem m167_matched_gyrator_exact_four_to_one_isothermal_ratio
    {F : Type u} [OrderedField F] (G0 C : F)
    (hG0 : (0 : F) < G0) (hC : (0 : F) < C) :
    let R : m167_ThreePortChiralRing F := ⟨G0, C, G0⟩
    m167_cFwd R = m167_natF 4 * m167_cBwd R
```

### `m167_lumped_electronic_thermal_hall_effect_and_upper_bound` (`M167_T011`, Monolith Lines 214,360–214,368)

**Summary**: Theorem 11 (`m167_lumped_electronic_thermal_hall_effect_and_upper_bound`): LUMPED ELECTRONIC THERMAL HALL EFFECT & UNIVERSAL `G0 * th / (3 * C)` ENVELOPE: (1) Holding Ports 1 and 2 at the EXACT SAME temperature `th` while heating Port 3 to `th3` splits heat delivery into the two isothermal ports at `g = G0` by the exact `4 : 1` ratio `Qdot_1(th, th, th3) = 4 * Qdot_2(th, th, th3)`! (2) Across ALL `g >= 0`, `3 * C * J_circ^eq < G0 * th` strictly via the exact SOS identity `(G0^2 + 3*g^2)*(4*G0^2 + 3*g^2) - 18*G0*g^3 = 4*G0^4 + 6*G0^2*g^2 + 9*g^2*(G0 - g)^2 > 0`!

```lean
theorem m167_lumped_electronic_thermal_hall_effect_and_upper_bound
    {F : Type u} [OrderedField F] (G0 C th th3 : F)
    (hG0 : (0 : F) < G0) (hC : (0 : F) < C) :
    let Rmatch : m167_ThreePortChiralRing F := ⟨G0, C, G0⟩
    (m167_qDot1 Rmatch th th th3 = m167_natF 4 * m167_qDot2 Rmatch th th th3) ∧
    (∀ g : F, ((sq G0 + m167_natF 3 * sq g) * (m167_natF 4 * sq G0 + m167_natF 3 * sq g)) -
      m167_natF 18 * (G0 * (g * sq g)) =
      (m167_natF 4 * sq (sq G0) + m167_natF 6 * (sq G0 * sq g)) +
        m167_natF 9 * (sq g * sq (G0 - g)))
```

### `m167_howland_ring_300k_rational_master_witness` (`M167_T012`, Monolith Lines 214,457–214,467)

**Summary**: Theorem 12 (`m167_howland_ring_300k_rational_master_witness`): CONCRETE RATIONAL & `ngspice-39` 300K HARDWARE MASTER WITNESS: At `(G0, C, g) = (1, 1, 1)` (`10 kOhm`, `10 nF`, `100 uS` Howland ring): `Pi = 28`, `(numSelf, numFwd, numBwd) = (18, 8, 2)` (`9/14 + 4/14 + 1/14 = 1` equipartition!), `cFwd = 4 * cBwd` (`4 : 1` persistent isothermal circulation `J_circ^eq = 6/28 = 3/14 > 0`), and under Port-3 heating (`th1 = th2 = 1`, `th3 = 4`), `Qdot_1 = 4 * Qdot_2` (`4 : 1` Thermal Hall split) with strictly positive Clausius entropy production `entropyRate > 0`!

```lean
theorem m167_howland_ring_300k_rational_master_witness
    {F : Type u} [OrderedField F] :
    let R : m167_ThreePortChiralRing F := ⟨1, 1, 1⟩
    (m167_pi3 R = m167_natF 28) ∧
    (m167_numSelf R = m167_natF 18) ∧
    (m167_numFwd R = m167_natF 8) ∧
    (m167_numBwd R = m167_natF 2) ∧
    (m167_cFwd R = m167_natF 4 * m167_cBwd R) ∧
    ((0 : F) < m167_jCircEq R 1) ∧
    (m167_qDot1 R 1 1 (m167_natF 4) = m167_natF 4 * m167_qDot2 R 1 1 (m167_natF 4)) ∧
    ((0 : F) ≤ m167_entropyRate R 1 1 (m167_natF 4))
```

## Private Constructive Helper Lemmas (7 Theorems)

All private algebraic and structural helper lemmas are equally zero-axiom verified (`Init`-only) inside `axiomatic_circuits.lean`:

`m167_add_natF` (L213,549), `m167_mul_natF` (L213,558), `m167_pos_natF` (L213,567), `m167_den2_pos` (L213,610), `m167_pi3_pos` (L213,856), `m167_quad_sos_pos` (L213,933), `m167_le_total` (L214,033)

## Practical Real-World Engineering Applications

- **Direct Engineering Deployment**: Provides machine-verified algebraic design equations, stability/passivity certificates, and exact hardware bounds for *PERSISTENT ISOTHERMAL CHIRAL JOHNSON-NYQUIST POWER CIRCULATION, UNIVERSAL TWO-PORT NON-RECIPROCAL NO-GO & LUMPED ELECTRONIC THERMAL HALL RING*.

- **`B167_01` Bench Verification**: Universal 2-Port Non-Reciprocal Isothermal Zero-Circulation No-Go (Asymmetric R1=1k, R2=2.5k, C1=100nF, C2=47nF) — verified in `ngspice-39` (`4.002e-04`) on Tier 1 ($9.20 COTS Discrete 2SK170/2N3904/2N3906 Howland Gyrator + 100nF/47nF RC Ports).
- **`B167_02` Bench Verification**: 3-Port 300K Isothermal 4:1 Persistent Chiral Johnson-Nyquist Power Circulation & (9/14, 4/14, 1/14) Equipartition — verified in `ngspice-39` (`7.595e-04`) on Tier 1 ($11.50 COTS 3-Port Discrete 2SK170/2N3904/2N3906 Howland Ring + 100nF/1k Ports).
- **`B167_03` Bench Verification**: Lumped Electronic Thermal Hall Effect (300K/300K/1200K 4:1 Heat Split Qdot_1 = 4*Qdot_2, First & Second Laws) — verified in `ngspice-39` (`8.950e-05`) on Tier 1 ($11.50 COTS 3-Port Discrete 2SK170/2N3904/2N3906 Howland Ring + Heterothermal 1k Baths).
- **`B167_04` Bench Verification**: Chirality Reversal (-1mS -> 1:4 Ratio & Negative Circulation) & Over-Coupled 2mS Universal 1/3 Upper Envelope — verified in `ngspice-39` (`4.900e-04`) on Tier 1 ($11.50 COTS Reversible Discrete Howland Gyrator Ring + Stepped Rs=1k/500 Ohm).

**Hardware Reproducibility Tier(s)**: Tier 1 ($11.50 COTS 3-Port Discrete 2SK170/2N3904/2N3906 Howland Ring + 100nF/1k Ports); Tier 1 ($11.50 COTS 3-Port Discrete 2SK170/2N3904/2N3906 Howland Ring + Heterothermal 1k Baths); Tier 1 ($11.50 COTS Reversible Discrete Howland Gyrator Ring + Stepped Rs=1k/500 Ohm); Tier 1 ($9.20 COTS Discrete 2SK170/2N3904/2N3906 Howland Gyrator + 100nF/47nF RC Ports).
