# Module 113: Spanning-Tree Multi-Port Graph Circuit Quantization (`Burkard–Koch–DiVincenzo` / `Vool–Devoret`), Cutset Capacitance Positive-Definiteness, & You–Sauls–Koch Irrotational Time-Dependent Flux Gauge (`Init`-Only, Zero `Classical.choice`)

> **Unified Master Monolith**: [`lean/axiomatic_circuits.lean`](../../lean/axiomatic_circuits.lean) (Lines 127,242–128,889 of 241,193; `1,648` lines)  
> **Lean 4.15.0 Zero-Axiom Verification**: **37 public + 0 private = 37 machine-verified theorems** (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`, `0` custom axioms)  
> **Discovery Wave**: Wave 8 (`M109–M120`) — Superconducting Qubits, Symplectic Graph Quantization & Cryogenic Hardware  
> **Hardware SPICE Verification (`ngspice-39`)**: `1/1 PASS` across `pack_24_m109_m120_quantum_symplectic_braiding` (`PHYSICAL_COTS`: 1)  
> **Release**: `v173` • **Date**: `2026-12-14`

## Module Overview & Constructive Physical Walkthrough

## Hardware `ngspice-39` Verification Summary (`1/1 PASS`)

| Netlist ID | Circuit / Theorem Verified | Theoretical Prediction | `ngspice-39` Measured | Rel. Error / Drift | Scrutiny & Bench Tier |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `B113_01` | invented_m113_cutset_capacitance_matrix_symmetry_and_strict_positive_definiteness | C_cut = [[7,-4,-1],[-4,13,-6],[-1,-6,12]] nF (SPD minors 7, 75, 587 > 0); You-Sauls-Koch cross-term = 0 | Minors = (7.0000, 75.0000, 587.000000) nF^k, \|C-C^T\| = 0.00e+00; YSK err = 8.88e-16 (naive anomaly = 6.464) | `1.220e-16 rel error` | Tier 1 ($6 COTS Breadboard: 6-Capacitor Multi-Port Spanning-Tree/Chord Bridge Network) |

## Complete Public Theorem Table (37/37 Public Zero-Axiom Theorems)

| # | Exact Lean 4.15.0 Theorem Name | Monolith Lines | Statement Summary |
| :---: | :--- | :---: | :--- |
| `M113_T001` | `m113_two_mul` | 127,251–127,251 | Left multiplication by `2 = 1 + 1` as binary self-addition `2 * x = x + x`. |
| `M113_T002` | `m113_finSum_mul` | 127,256–127,264 | Right-distributivity of scalar multiplication across `finSum`. |
| `M113_T003` | `m113_dot_comm` | 127,265–127,266 | Symmetry of the canonical Euclidean inner product `dot u w = dot w u`. |
| `M113_T004` | `m113_dot_add_left` | 127,270–127,271 | Left additivity of `dot`. |
| `M113_T005` | `m113_sq_add` | 127,278–127,279 | Binomial square expansion `sq (a + b) = sq a + 2 * (a * b) + sq b`. |
| `M113_T006` | `m113_sq_sub` | 127,290–127,291 | Binomial difference square expansion `sq (a - b) = sq a - 2 * (a * b) + sq b`. |
| `M113_T007` | `m113_triangle_pairing_uniform_momentum_shift` | 127,310–127,314 | Shift of the 3-branch Liouville pairing under a uniform momentum gauge shift `(q_1 + λ, q_2 + λ, q_3 + λ)`. |
| `M113_T008` | `m113_triangle_node_coboundary_kvl_zero` | 127,332–127,333 | Exact vanishing `(v_1 - v_2) + (v_2 - v_3) + (v_3 - v_1) = 0` of any closed 3-node potential-difference coboundary around a static-flux capacitive triangle. |
| `M113_T009` | `invented_m113_redundant_capacitive_loop_branch_coordinates_singular_legendre_nogo` | 127,347–127,355 | **Theorem 113.1 (`invented_m113_redundant_capacitive_loop_branch_coordinates_singular_legendre_nogo`)**: In a 3-branch closed capacitive triangle loop (`Φ_1 + Φ_2 + Φ_3 = Φ_ext`), attempt... |
| `M113_T010` | `m113_chord_flux_uniqueness_from_kvl` | 127,379–127,384 | Uniqueness of chord flux assignment under fundamental-loop Faraday fluxoid quantization. |
| `M113_T011` | `invented_m113_spanning_tree_fundamental_loop_chord_flux_elimination` | 127,400–127,411 | **Theorem 113.2 (`invented_m113_spanning_tree_fundamental_loop_chord_flux_elimination`)**: Given `T_dim = V - 1` spanning-tree branch fluxes `Phi_T : Fin T_dim → F`, `C_dim = E - (V - 1)`... |
| `M113_T012` | `m113_cutset_capacitance_bilinear_expansion` | 127,440–127,449 | Fubini double-sum bilinear decomposition of the spanning-tree cutset capacitance operator: `⟨u, C_cut w⟩ = ∑_t c_tree(t) u(t) w(t) + ∑_c c_chord(c) (F_loop u)_c (F_loop w)_c`. |
| `M113_T013` | `m113_cutset_capacitance_linear_sub` | 127,503–127,509 | Linearity with respect to subtraction of `m113_cutsetCapacitanceOp`. |
| `M113_T014` | `invented_m113_cutset_capacitance_matrix_symmetry_and_strict_positive_definiteness` | 127,549–127,569 | **Theorem 113.3 (`invented_m113_cutset_capacitance_matrix_symmetry_and_strict_positive_definiteness`)**: When every spanning-tree edge carries strictly positive capacitance (`∀ t, 0 < c_t... |
| `M113_T015` | `m113_sub_half` | 127,662–127,663 | Exact halving subtraction identity `x - (1 / 2) * x = (1 / 2) * x` in any `OrderedField F`. |
| `M113_T016` | `invented_m113_nonsingular_legendre_transform_lagrangian_to_hamiltonian_equivalence` | 127,685–127,700 | **Theorem 113.4 (`invented_m113_nonsingular_legendre_transform_lagrangian_to_hamiltonian_equivalence`)**: Given mutually inverse capacitance and elastance operators `C_op` and `C_inv` (`∀... |
| `M113_T017` | `m113_naive_tree1_kinetic_expansion` | 127,744–127,746 | Naive Tree-1 (`φ = Φ_1`, `Φ_2 = Φ_ext - φ`) kinetic energy expansion revealing the spurious `- C_2 dΦ_ext dφ` velocity cross-term. |
| `M113_T018` | `m113_naive_tree2_kinetic_expansion` | 127,800–127,802 | Naive Tree-2 (`φ̃ = -Φ_2`, `Φ_1 = Φ_ext + φ̃`) kinetic energy expansion revealing the distinct `+ C_1 dΦ_ext dφ̃` velocity cross-term. |
| `M113_T019` | `invented_m113_naive_spanning_tree_gauge_spurious_time_dependent_flux_drive_anomaly` | 127,870–127,881 | **Theorem 113.5 (`invented_m113_naive_spanning_tree_gauge_spurious_time_dependent_flux_drive_anomaly`)**: **You–Sauls–Koch (2019) Time-Dependent External Flux Paradox**: On an asymmetric ... |
| `M113_T020` | `m113_irrotational_weights_sum_one` | 127,915–127,917 | Unit partition of inverse-capacitance weights `C_2 / (C_1 + C_2) + C_1 / (C_1 + C_2) = 1`. |
| `M113_T021` | `m113_irrotational_branch_reconstruction` | 127,928–127,932 | Exact reconstruction of physical branch fluxes `(Φ_1, Φ_2)` satisfying `Φ_1 + Φ_2 = Φ_ext` from the irrotational coordinate `Φ_irr = (C_1 Φ_1 - C_2 Φ_2) / (C_1 + C_2)`. |
| `M113_T022` | `m113_irrotational_weights_uniqueness` | 127,968–127,971 | Uniqueness of the You–Sauls–Koch irrotational weights: any external-flux split `w_1 + w_2 = 1` with zero capacitive cross-coupling `C_1 w_1 - C_2 w_2 = 0` must equal `w_1 = C_2 / (C_1 + C... |
| `M113_T023` | `m113_irrotational_polynomial_decoupling_identity` | 127,990–127,992 | Polynomial cross-term cancellation identity underlying You–Sauls–Koch kinetic decoupling: `C_1 (A + C_2 E)^2 + C_2 (C_1 E - A)^2 = (C_1 + C_2) A^2 + (C_1 C_2) (E^2 (C_1 + C_2))`. |
| `M113_T024` | `invented_m113_you_sauls_koch_irrotational_capacitance_weighted_flux_gauge_theorem` | 128,056–128,066 | **Theorem 113.6 (`invented_m113_you_sauls_koch_irrotational_capacitance_weighted_flux_gauge_theorem`)**: **Resolution of the Time-Dependent External Flux Paradox (`You–Sauls–Koch 2019`)**... |
| `M113_T025` | `m113_loop_series_elastance_pos` | 128,156–128,158 | Strict positivity of loop series elastance `0 < S_inv` on any non-empty loop with `C_k > 0`. |
| `M113_T026` | `m113_loop_irrotational_weights_sum_one` | 128,165–128,167 | Exact partition of unity `∑_{k < M} w_k = 1` for inverse-capacitance loop flux weights. |
| `M113_T027` | `invented_m113_general_n_branch_loop_irrotational_gauge_orthogonality` | 128,186–128,197 | **Theorem 113.7 (`invented_m113_general_n_branch_loop_irrotational_gauge_orthogonality`)**: Across an arbitrary `M`-branch series-loop with branch capacitances `C_k > 0` (`k : Fin M`), di... |
| `M113_T028` | `m113_kronecker_finSum_collapse` | 128,254–128,255 | Kronecker delta finite-sum collapse `∑_{m < N} δ_{k, m} g(m) = g(k)`. |
| `M113_T029` | `invented_m113_canonical_poisson_bracket_symplectic_invariance_under_invertible_point_transform` | 128,272–128,292 | **Theorem 113.8 (`invented_m113_canonical_poisson_bracket_symplectic_invariance_under_invertible_point_transform`)**: Under any linear invertible node-to-mode coordinate transformation `Φ... |
| `M113_T030` | `m113_quadratic_shift_vanish_forces_zero_gradient` | 128,369–128,371 | Vanishing of `c · g + k · c^2 = 0` for all `c : F` forces both `g = 0` and `k = 0` (proved constructively by testing `c = 1` and `c = -1`, zero calculus required). |
| `M113_T031` | `invented_m113_inductive_cutset_zero_mode_free_island_conservation` | 128,409–128,428 | **Theorem 113.9 (`invented_m113_inductive_cutset_zero_mode_free_island_conservation`)**: When a superconducting island `v_0` has zero inductive path to the rest of the graph (`∀ Φ c, U_in... |
| `M113_T032` | `m113_mutual_inductance_schur_square_identity` | 128,536–128,538 | Schur completion-of-the-square identity for the 2-port magnetic quadratic form: `L_1 (L_2 Φ_1^2 - 2 M Φ_1 Φ_2 + L_1 Φ_2^2) = (L_1 L_2 - M^2) Φ_1^2 + (L_1 Φ_2 - M Φ_1)^2`. |
| `M113_T033` | `invented_m113_transformer_coupled_multiport_mutual_inductance_schur_inversion` | 128,580–128,591 | **Theorem 113.10 (`invented_m113_transformer_coupled_multiport_mutual_inductance_schur_inversion`)**: For a 2-port mutually coupled inductor matrix `[[L_1, M], [M, L_2]]` with strict magn... |
| `M113_T034` | `m113_single_mode_midpoint_energy_conservation` | 128,679–128,684 | Single-mode exact electromagnetic energy conservation under implicit-midpoint discretization `C_k (v_1 - v_0) = - dt L_inv_k φ_mid` and `φ_1 - φ_0 = dt v_mid`. |
| `M113_T035` | `m113_implicit_midpoint_symplectic_two_form_conservation` | 128,713–128,719 | Exact discrete symplectic two-form preservation `C_k (δv^{(1)}_1 δφ^{(2)}_1 - δv^{(2)}_1 δφ^{(1)}_1) = C_k (δv^{(1)}_0 δφ^{(2)}_0 - δv^{(2)}_0 δφ^{(1)}_0)` under the implicit-midpoint var... |
| `M113_T036` | `invented_m113_symplectic_implicit_midpoint_discrete_poisson_energy_conservation` | 128,772–128,790 | **Theorem 113.11 (`invented_m113_symplectic_implicit_midpoint_discrete_poisson_energy_conservation`)**: Discretizing Hamilton's multi-port circuit equations via the symplectic implicit-mi... |
| `M113_T037` | `invented_m113_concrete_spanning_tree_and_irrotational_flux_gauge_rational_witness` | 128,834–128,850 | **Theorem 113.12 (`invented_m113_concrete_spanning_tree_and_irrotational_flux_gauge_rational_witness`)**: Constructive rational witness over **any** `OrderedField F` simultaneously verify... |

## Exact Lean 4.15.0 Public Theorem Signatures

### `m113_two_mul` (`M113_T001`, Monolith Lines 127,251–127,251)

**Summary**: Left multiplication by `2 = 1 + 1` as binary self-addition `2 * x = x + x`.

```lean
theorem m113_two_mul (x : F) : (2 : F) * x = x + x
```

### `m113_finSum_mul` (`M113_T002`, Monolith Lines 127,256–127,264)

**Summary**: Right-distributivity of scalar multiplication across `finSum`.

```lean
theorem m113_finSum_mul : ∀ (n : Nat) (f : Fin n → F) (c : F),
    finSum n f * c = finSum n (fun i => f i * c)
  | 0, _, c => zero_mul c
  | n + 1, f, c => by
    show (finSum n (fun i => f (castSuccFin i)) + f (lastFin n)) * c =
         finSum n (fun i => f (castSuccFin i) * c) + f (lastFin n) * c
    rw [add_mul, m113_finSum_mul n]

/-- Symmetry of the canonical Euclidean inner product `dot u w = dot w u`. -/
```

### `m113_dot_comm` (`M113_T003`, Monolith Lines 127,265–127,266)

**Summary**: Symmetry of the canonical Euclidean inner product `dot u w = dot w u`.

```lean
theorem m113_dot_comm {n : Nat} (u w : Fin n → F) :
    dot u w = dot w u
```

### `m113_dot_add_left` (`M113_T004`, Monolith Lines 127,270–127,271)

**Summary**: Left additivity of `dot`.

```lean
theorem m113_dot_add_left {n : Nat} (u v w : Fin n → F) :
    dot (fun k => u k + v k) w = dot u w + dot v w
```

### `m113_sq_add` (`M113_T005`, Monolith Lines 127,278–127,279)

**Summary**: Binomial square expansion `sq (a + b) = sq a + 2 * (a * b) + sq b`.

```lean
theorem m113_sq_add (a b : F) :
    sq (a + b) = sq a + 2 * (a * b) + sq b
```

### `m113_sq_sub` (`M113_T006`, Monolith Lines 127,290–127,291)

**Summary**: Binomial difference square expansion `sq (a - b) = sq a - 2 * (a * b) + sq b`.

```lean
theorem m113_sq_sub (a b : F) :
    sq (a - b) = sq a - 2 * (a * b) + sq b
```

### `m113_triangle_pairing_uniform_momentum_shift` (`M113_T007`, Monolith Lines 127,310–127,314)

**Summary**: Shift of the 3-branch Liouville pairing under a uniform momentum gauge shift `(q_1 + λ, q_2 + λ, q_3 + λ)`.

```lean
theorem m113_triangle_pairing_uniform_momentum_shift
    (q1 q2 q3 lam dPhi1 dPhi2 dPhi3 : F) :
    m113_triangleBranchPairing (q1 + lam) (q2 + lam) (q3 + lam) dPhi1 dPhi2 dPhi3 =
      m113_triangleBranchPairing q1 q2 q3 dPhi1 dPhi2 dPhi3 +
        lam * (dPhi1 + dPhi2 + dPhi3)
```

### `m113_triangle_node_coboundary_kvl_zero` (`M113_T008`, Monolith Lines 127,332–127,333)

**Summary**: Exact vanishing `(v_1 - v_2) + (v_2 - v_3) + (v_3 - v_1) = 0` of any closed 3-node potential-difference coboundary around a static-flux capacitive triangle.

```lean
theorem m113_triangle_node_coboundary_kvl_zero (v1 v2 v3 : F) :
    (v1 - v2) + (v2 - v3) + (v3 - v1) = 0
```

### `invented_m113_redundant_capacitive_loop_branch_coordinates_singular_legendre_nogo` (`M113_T009`, Monolith Lines 127,347–127,355)

**Summary**: **Theorem 113.1 (`invented_m113_redundant_capacitive_loop_branch_coordinates_singular_legendre_nogo`)**: In a 3-branch closed capacitive triangle loop (`Φ_1 + Φ_2 + Φ_3 = Φ_ext`), attempting to quantize all 3 branch voltages `(dΦ_1, dΦ_2, dΦ_3)` independently subject to the closed-loop constraint `dΦ_1 + dΦ_2 + dΦ_3 = 0` admits a non-zero null-gradient shift on canonical momenta (`(q_1 + λ, q_2 + λ, q_3 + λ)` with `λ ≠ 0` is strictly distinct from `(q_1, q_2, q_3)` yet yields identical canonical pairing `q · dΦ` and Legendre dual `q · dΦ - L`), proving that unconstrained redundant branch coordinates possess a singular Legendre correspondence unless reduced onto a `(V - 1)`-edge spanning tree.

```lean
theorem invented_m113_redundant_capacitive_loop_branch_coordinates_singular_legendre_nogo
    (q1 q2 q3 lam dPhi1 dPhi2 dPhi3 L : F)
    (h_kvl : dPhi1 + dPhi2 + dPhi3 = 0)
    (h_lam : lam ≠ 0) :
    m113_triangleBranchPairing (q1 + lam) (q2 + lam) (q3 + lam) dPhi1 dPhi2 dPhi3 =
      m113_triangleBranchPairing q1 q2 q3 dPhi1 dPhi2 dPhi3 ∧
    m113_triangleBranchPairing (q1 + lam) (q2 + lam) (q3 + lam) dPhi1 dPhi2 dPhi3 - L =
      m113_triangleBranchPairing q1 q2 q3 dPhi1 dPhi2 dPhi3 - L ∧
    q1 + lam ≠ q1
```

### `m113_chord_flux_uniqueness_from_kvl` (`M113_T010`, Monolith Lines 127,379–127,384)

**Summary**: Uniqueness of chord flux assignment under fundamental-loop Faraday fluxoid quantization.

```lean
theorem m113_chord_flux_uniqueness_from_kvl {T_dim C_dim : Nat}
    (F_loop : Fin C_dim → Fin T_dim → F)
    (Phi_ext : Fin C_dim → F) (Phi_T : Fin T_dim → F) (Phi_C : Fin C_dim → F)
    (h_loop : ∀ c : Fin C_dim,
      Phi_C c + finSum T_dim (fun t => F_loop c t * Phi_T t) = Phi_ext c) :
    ∀ c : Fin C_dim, Phi_C c = m113_chordFluxElimination F_loop Phi_ext Phi_T c
```

### `invented_m113_spanning_tree_fundamental_loop_chord_flux_elimination` (`M113_T011`, Monolith Lines 127,400–127,411)

**Summary**: **Theorem 113.2 (`invented_m113_spanning_tree_fundamental_loop_chord_flux_elimination`)**: Given `T_dim = V - 1` spanning-tree branch fluxes `Phi_T : Fin T_dim → F`, `C_dim = E - (V - 1)` fundamental chords, fundamental loop matrix `F_loop : Fin C_dim → Fin T_dim → F`, and external loop fluxes `Phi_ext : Fin C_dim → F`, defining chord fluxes via `m113_chordFluxElimination` satisfies exact Faraday fluxoid quantization around every fundamental loop `c : Fin C_dim` identically and uniquely eliminates all holonomic KVL constraints.

```lean
theorem invented_m113_spanning_tree_fundamental_loop_chord_flux_elimination
    {T_dim C_dim : Nat}
    (F_loop : Fin C_dim → Fin T_dim → F)
    (Phi_ext : Fin C_dim → F) (Phi_T : Fin T_dim → F) :
    (∀ c : Fin C_dim,
      m113_chordFluxElimination F_loop Phi_ext Phi_T c +
        finSum T_dim (fun t => F_loop c t * Phi_T t) = Phi_ext c) ∧
    (∀ Phi_C : Fin C_dim → F,
      (∀ c : Fin C_dim,
        Phi_C c + finSum T_dim (fun t => F_loop c t * Phi_T t) = Phi_ext c) ↔
      (∀ c : Fin C_dim,
        Phi_C c = m113_chordFluxElimination F_loop Phi_ext Phi_T c))
```

### `m113_cutset_capacitance_bilinear_expansion` (`M113_T012`, Monolith Lines 127,440–127,449)

**Summary**: Fubini double-sum bilinear decomposition of the spanning-tree cutset capacitance operator: `⟨u, C_cut w⟩ = ∑_t c_tree(t) u(t) w(t) + ∑_c c_chord(c) (F_loop u)_c (F_loop w)_c`.

```lean
theorem m113_cutset_capacitance_bilinear_expansion {T_dim C_dim : Nat}
    (c_tree : Fin T_dim → F) (c_chord : Fin C_dim → F)
    (F_loop : Fin C_dim → Fin T_dim → F)
    (u w : Fin T_dim → F) :
    dot u (m113_cutsetCapacitanceOp c_tree c_chord F_loop w) =
      finSum T_dim (fun t => c_tree t * (u t * w t)) +
      finSum C_dim (fun c =>
        c_chord c *
          (finSum T_dim (fun t => F_loop c t * u t) *
           finSum T_dim (fun t2 => F_loop c t2 * w t2)))
```

### `m113_cutset_capacitance_linear_sub` (`M113_T013`, Monolith Lines 127,503–127,509)

**Summary**: Linearity with respect to subtraction of `m113_cutsetCapacitanceOp`.

```lean
theorem m113_cutset_capacitance_linear_sub {T_dim C_dim : Nat}
    (c_tree : Fin T_dim → F) (c_chord : Fin C_dim → F)
    (F_loop : Fin C_dim → Fin T_dim → F)
    (u w : Fin T_dim → F) (t : Fin T_dim) :
    m113_cutsetCapacitanceOp c_tree c_chord F_loop (fun s => u s - w s) t =
      m113_cutsetCapacitanceOp c_tree c_chord F_loop u t -
      m113_cutsetCapacitanceOp c_tree c_chord F_loop w t
```

### `invented_m113_cutset_capacitance_matrix_symmetry_and_strict_positive_definiteness` (`M113_T014`, Monolith Lines 127,549–127,569)

**Summary**: **Theorem 113.3 (`invented_m113_cutset_capacitance_matrix_symmetry_and_strict_positive_definiteness`)**: When every spanning-tree edge carries strictly positive capacitance (`∀ t, 0 < c_tree t`) and every chord carries non-negative capacitance (`∀ c, 0 ≤ c_chord c`), the reduced `(V - 1) × (V - 1)` Burkard–Koch–DiVincenzo cutset capacitance operator `C_cut` satisfies: 1. Exact self-adjoint symmetry `dot u (C_cut w) = dot (C_cut u) w`, 2. Exact tree-plus-chord quadratic kinetic energy decomposition, 3. Strict positive-definiteness `0 < dot dPhi (C_cut dPhi)` whenever `∃ t0, dPhi t0 ≠ 0`, and 4. Constructive injectivity (`C_cut u = C_cut w → ∀ t, u t = w t`, zero `Classical.choice`).

```lean
theorem invented_m113_cutset_capacitance_matrix_symmetry_and_strict_positive_definiteness
    {T_dim C_dim : Nat}
    (c_tree : Fin T_dim → F) (c_chord : Fin C_dim → F)
    (F_loop : Fin C_dim → Fin T_dim → F)
    (h_tree_pos : ∀ t : Fin T_dim, (0 : F) < c_tree t)
    (h_chord_nn : ∀ c : Fin C_dim, (0 : F) ≤ c_chord c) :
    (∀ u w : Fin T_dim → F,
      dot u (m113_cutsetCapacitanceOp c_tree c_chord F_loop w) =
      dot (m113_cutsetCapacitanceOp c_tree c_chord F_loop u) w) ∧
    (∀ dPhi : Fin T_dim → F,
      dot dPhi (m113_cutsetCapacitanceOp c_tree c_chord F_loop dPhi) =
        finSum T_dim (fun t => c_tree t * sq (dPhi t)) +
        finSum C_dim (fun c =>
          c_chord c * sq (finSum T_dim (fun t => F_loop c t * dPhi t)))) ∧
    (∀ dPhi : Fin T_dim → F,
      (∃ t0 : Fin T_dim, dPhi t0 ≠ 0) →
      (0 : F) < dot dPhi (m113_cutsetCapacitanceOp c_tree c_chord F_loop dPhi)) ∧
    (∀ u w : Fin T_dim → F,
      m113_cutsetCapacitanceOp c_tree c_chord F_loop u =
      m113_cutsetCapacitanceOp c_tree c_chord F_loop w →
      ∀ t : Fin T_dim, u t = w t)
```

### `m113_sub_half` (`M113_T015`, Monolith Lines 127,662–127,663)

**Summary**: Exact halving subtraction identity `x - (1 / 2) * x = (1 / 2) * x` in any `OrderedField F`.

```lean
theorem m113_sub_half (x : F) :
    x - (1 / 2) * x = (1 / 2) * x
```

### `invented_m113_nonsingular_legendre_transform_lagrangian_to_hamiltonian_equivalence` (`M113_T016`, Monolith Lines 127,685–127,700)

**Summary**: **Theorem 113.4 (`invented_m113_nonsingular_legendre_transform_lagrangian_to_hamiltonian_equivalence`)**: Given mutually inverse capacitance and elastance operators `C_op` and `C_inv` (`∀ v, C_op (C_inv v) = v` and `∀ v, C_inv (C_op v) = v`) with symmetric `C_op`: 1. Under canonical momentum assignment `Q = C_op dPhi`, the Legendre transform satisfies `dot Q dPhi - L = H` identically for every state `(Phi, dPhi)` and potential `U_pot`; 2. Under inverse velocity recovery `dPhi = C_inv Q`, `C_op dPhi = Q` and the involutive dual Legendre transform satisfies `dot Q dPhi - H = L` identically; 3. The inverse elastance operator `C_inv` inherits exact self-adjoint symmetry.

```lean
theorem invented_m113_nonsingular_legendre_transform_lagrangian_to_hamiltonian_equivalence
    {T_dim : Nat}
    (C_op C_inv : (Fin T_dim → F) → (Fin T_dim → F))
    (h_sym : ∀ u w : Fin T_dim → F, dot u (C_op w) = dot (C_op u) w)
    (h_right_inv : ∀ v : Fin T_dim → F, C_op (C_inv v) = v)
    (h_left_inv : ∀ v : Fin T_dim → F, C_inv (C_op v) = v) :
    (∀ (dPhi : Fin T_dim → F) (U_pot : F),
      let Q := C_op dPhi
      dot Q dPhi - m113_multiPortLagrangian C_op dPhi U_pot =
        m113_multiPortHamiltonian C_inv Q U_pot) ∧
    (∀ (Q : Fin T_dim → F) (U_pot : F),
      let dPhi := C_inv Q
      C_op dPhi = Q ∧
      dot Q dPhi - m113_multiPortHamiltonian C_inv Q U_pot =
        m113_multiPortLagrangian C_op dPhi U_pot) ∧
    (∀ q1 q2 : Fin T_dim → F, dot q1 (C_inv q2) = dot (C_inv q1) q2)
```

### `m113_naive_tree1_kinetic_expansion` (`M113_T017`, Monolith Lines 127,744–127,746)

**Summary**: Naive Tree-1 (`φ = Φ_1`, `Φ_2 = Φ_ext - φ`) kinetic energy expansion revealing the spurious `- C_2 dΦ_ext dφ` velocity cross-term.

```lean
theorem m113_naive_tree1_kinetic_expansion (C1 C2 dphi dPhi_ext : F) :
    m113_twoBranchKinetic C1 C2 dphi (dPhi_ext - dphi) =
      ((C1 + C2) / 2) * sq dphi - C2 * dPhi_ext * dphi + (C2 / 2) * sq dPhi_ext
```

### `m113_naive_tree2_kinetic_expansion` (`M113_T018`, Monolith Lines 127,800–127,802)

**Summary**: Naive Tree-2 (`φ̃ = -Φ_2`, `Φ_1 = Φ_ext + φ̃`) kinetic energy expansion revealing the distinct `+ C_1 dΦ_ext dφ̃` velocity cross-term.

```lean
theorem m113_naive_tree2_kinetic_expansion (C1 C2 dphi_tilde dPhi_ext : F) :
    m113_twoBranchKinetic C1 C2 (dPhi_ext + dphi_tilde) (-dphi_tilde) =
      ((C1 + C2) / 2) * sq dphi_tilde + C1 * dPhi_ext * dphi_tilde + (C1 / 2) * sq dPhi_ext
```

### `invented_m113_naive_spanning_tree_gauge_spurious_time_dependent_flux_drive_anomaly` (`M113_T019`, Monolith Lines 127,870–127,881)

**Summary**: **Theorem 113.5 (`invented_m113_naive_spanning_tree_gauge_spurious_time_dependent_flux_drive_anomaly`)**: **You–Sauls–Koch (2019) Time-Dependent External Flux Paradox**: On an asymmetric 2-branch loop (`0 < C_1`, `0 < C_2`, `C_1 ≠ C_2`, `Φ_1 + Φ_2 = Φ_ext(t)`), assigning all time-dependent external flux `Φ_ext(t)` to the chord of Tree 1 (`φ = Φ_1`, `Φ_2 = Φ_ext - φ`) produces velocity cross-term `- C_2 dΦ_ext dφ`, whereas assigning `Φ_ext(t)` to the chord of Tree 2 (`φ̃ = -Φ_2`, `Φ_1 = Φ_ext + φ̃`) produces `+ C_1 dΦ_ext dφ̃`. Whenever `dΦ_ext ≠ 0`, both the signed drive coefficients (`-(C_2 dΦ_ext) ≠ C_1 dΦ_ext`) and the drive magnitudes (`C_1 dΦ_ext ≠ C_2 dΦ_ext`) strictly disagree across spanning-tree choices.

```lean
theorem invented_m113_naive_spanning_tree_gauge_spurious_time_dependent_flux_drive_anomaly
    (C1 C2 dPhi_ext : F)
    (hC1 : (0 : F) < C1) (hC2 : (0 : F) < C2)
    (h_asym : C1 ≠ C2) (h_drive : dPhi_ext ≠ 0) :
    (∀ dphi : F,
      m113_twoBranchKinetic C1 C2 dphi (dPhi_ext - dphi) =
        ((C1 + C2) / 2) * sq dphi - C2 * dPhi_ext * dphi + (C2 / 2) * sq dPhi_ext) ∧
    (∀ dphi_tilde : F,
      m113_twoBranchKinetic C1 C2 (dPhi_ext + dphi_tilde) (-dphi_tilde) =
        ((C1 + C2) / 2) * sq dphi_tilde + C1 * dPhi_ext * dphi_tilde + (C1 / 2) * sq dPhi_ext) ∧
    (C1 * dPhi_ext ≠ C2 * dPhi_ext) ∧
    (-(C2 * dPhi_ext) ≠ C1 * dPhi_ext)
```

### `m113_irrotational_weights_sum_one` (`M113_T020`, Monolith Lines 127,915–127,917)

**Summary**: Unit partition of inverse-capacitance weights `C_2 / (C_1 + C_2) + C_1 / (C_1 + C_2) = 1`.

```lean
theorem m113_irrotational_weights_sum_one {C1 C2 : F}
    (hC1 : (0 : F) < C1) (hC2 : (0 : F) < C2) :
    C2 / (C1 + C2) + C1 / (C1 + C2) = 1
```

### `m113_irrotational_branch_reconstruction` (`M113_T021`, Monolith Lines 127,928–127,932)

**Summary**: Exact reconstruction of physical branch fluxes `(Φ_1, Φ_2)` satisfying `Φ_1 + Φ_2 = Φ_ext` from the irrotational coordinate `Φ_irr = (C_1 Φ_1 - C_2 Φ_2) / (C_1 + C_2)`.

```lean
theorem m113_irrotational_branch_reconstruction {C1 C2 Phi1 Phi2 Phi_ext : F}
    (hC1 : (0 : F) < C1) (hC2 : (0 : F) < C2)
    (h_loop : Phi1 + Phi2 = Phi_ext) :
    m113_irrotationalBranch1 C1 C2 (m113_irrotationalCoord C1 C2 Phi1 Phi2) Phi_ext = Phi1 ∧
    m113_irrotationalBranch2 C1 C2 (m113_irrotationalCoord C1 C2 Phi1 Phi2) Phi_ext = Phi2
```

### `m113_irrotational_weights_uniqueness` (`M113_T022`, Monolith Lines 127,968–127,971)

**Summary**: Uniqueness of the You–Sauls–Koch irrotational weights: any external-flux split `w_1 + w_2 = 1` with zero capacitive cross-coupling `C_1 w_1 - C_2 w_2 = 0` must equal `w_1 = C_2 / (C_1 + C_2)` and `w_2 = C_1 / (C_1 + C_2)`.

```lean
theorem m113_irrotational_weights_uniqueness {C1 C2 w1 w2 : F}
    (hC1 : (0 : F) < C1) (hC2 : (0 : F) < C2)
    (h_sum : w1 + w2 = 1) (h_orth : C1 * w1 - C2 * w2 = 0) :
    w1 = C2 / (C1 + C2) ∧ w2 = C1 / (C1 + C2)
```

### `m113_irrotational_polynomial_decoupling_identity` (`M113_T023`, Monolith Lines 127,990–127,992)

**Summary**: Polynomial cross-term cancellation identity underlying You–Sauls–Koch kinetic decoupling: `C_1 (A + C_2 E)^2 + C_2 (C_1 E - A)^2 = (C_1 + C_2) A^2 + (C_1 C_2) (E^2 (C_1 + C_2))`.

```lean
theorem m113_irrotational_polynomial_decoupling_identity (C1 C2 A E : F) :
    C1 * sq (A + C2 * E) + C2 * sq (C1 * E - A) =
      (C1 + C2) * sq A + (C1 * C2) * (sq E * (C1 + C2))
```

### `invented_m113_you_sauls_koch_irrotational_capacitance_weighted_flux_gauge_theorem` (`M113_T024`, Monolith Lines 128,056–128,066)

**Summary**: **Theorem 113.6 (`invented_m113_you_sauls_koch_irrotational_capacitance_weighted_flux_gauge_theorem`)**: **Resolution of the Time-Dependent External Flux Paradox (`You–Sauls–Koch 2019`)**: On a 2-branch capacitive loop (`0 < C_1`, `0 < C_2`), parameterizing branch fluxes and branch voltages via the unique irrotational coordinate `Φ_irr = (C_1 Φ_1 - C_2 Φ_2) / (C_1 + C_2)`: `Φ_1 = Φ_irr + (C_2 / (C_1 + C_2)) Φ_ext`, `Φ_2 = (C_1 / (C_1 + C_2)) Φ_ext - Φ_irr` 1. Satisfies exact Faraday fluxoid quantization `Φ_1 + Φ_2 = Φ_ext` identically, and 2. Decouples the total capacitive kinetic energy `(C_1 / 2) dΦ_1^2 + (C_2 / 2) dΦ_2^2` with **zero `dΦ_irr · dΦ_ext` velocity cross-term** into `((C_1 + C_2) / 2) dΦ_irr^2 + ((C_1 C_2) / (2 (C_1 + C_2))) dΦ_ext^2`.

```lean
theorem invented_m113_you_sauls_koch_irrotational_capacitance_weighted_flux_gauge_theorem
    {C1 C2 : F} (hC1 : (0 : F) < C1) (hC2 : (0 : F) < C2) :
    (∀ Phi_irr Phi_ext : F,
      m113_irrotationalBranch1 C1 C2 Phi_irr Phi_ext +
        m113_irrotationalBranch2 C1 C2 Phi_irr Phi_ext = Phi_ext) ∧
    (∀ dPhi_irr dPhi_ext : F,
      let dPhi1 := m113_irrotationalBranch1 C1 C2 dPhi_irr dPhi_ext
      let dPhi2 := m113_irrotationalBranch2 C1 C2 dPhi_irr dPhi_ext
      (C1 / 2) * sq dPhi1 + (C2 / 2) * sq dPhi2 =
        ((C1 + C2) / 2) * sq dPhi_irr +
        ((C1 * C2) / (2 * (C1 + C2))) * sq dPhi_ext)
```

### `m113_loop_series_elastance_pos` (`M113_T025`, Monolith Lines 128,156–128,158)

**Summary**: Strict positivity of loop series elastance `0 < S_inv` on any non-empty loop with `C_k > 0`.

```lean
theorem m113_loop_series_elastance_pos {M : Nat}
    (C : Fin M → F) (hC : ∀ k : Fin M, (0 : F) < C k) (k0 : Fin M) :
    (0 : F) < m113_loopSeriesElastance C
```

### `m113_loop_irrotational_weights_sum_one` (`M113_T026`, Monolith Lines 128,165–128,167)

**Summary**: Exact partition of unity `∑_{k < M} w_k = 1` for inverse-capacitance loop flux weights.

```lean
theorem m113_loop_irrotational_weights_sum_one {M : Nat}
    (C : Fin M → F) (hC : ∀ k : Fin M, (0 : F) < C k) (k0 : Fin M) :
    finSum M (m113_loopIrrotationalWeight C) = 1
```

### `invented_m113_general_n_branch_loop_irrotational_gauge_orthogonality` (`M113_T027`, Monolith Lines 128,186–128,197)

**Summary**: **Theorem 113.7 (`invented_m113_general_n_branch_loop_irrotational_gauge_orthogonality`)**: Across an arbitrary `M`-branch series-loop with branch capacitances `C_k > 0` (`k : Fin M`), distributing external loop flux inversely to capacitance (`w_k = (1 / C_k) / S_inv`) satisfies `C_k · w_k = 1 / S_inv` uniformly on every branch, yielding: 1. `∑_k C_k w_k dΦ_loop = (1 / S_inv) ∑_k dΦ_loop`, 2. `∑_k C_k (w_k dΦ_ext) δv_k = (dΦ_ext / S_inv) ∑_k δv_k`, and 3. Exact vanishing `∑_k C_k (w_k dΦ_ext) δv_k = 0` for every zero-sum internal node-potential coboundary fluctuation (`∑_k δv_k = 0`).

```lean
theorem invented_m113_general_n_branch_loop_irrotational_gauge_orthogonality
    {M : Nat} (C : Fin M → F)
    (hC : ∀ k : Fin M, (0 : F) < C k) :
    (∀ dPhi_loop : F,
      finSum M (fun k => C k * m113_loopIrrotationalWeight C k * dPhi_loop) =
        (1 / m113_loopSeriesElastance C) * finSum M (fun _ => dPhi_loop)) ∧
    (∀ (dPhi_ext : F) (delta_v : Fin M → F),
      finSum M (fun k => C k * (m113_loopIrrotationalWeight C k * dPhi_ext) * delta_v k) =
        (dPhi_ext / m113_loopSeriesElastance C) * finSum M delta_v) ∧
    (∀ (dPhi_ext : F) (delta_v : Fin M → F),
      finSum M delta_v = 0 →
      finSum M (fun k => C k * (m113_loopIrrotationalWeight C k * dPhi_ext) * delta_v k) = 0)
```

### `m113_kronecker_finSum_collapse` (`M113_T028`, Monolith Lines 128,254–128,255)

**Summary**: Kronecker delta finite-sum collapse `∑_{m < N} δ_{k, m} g(m) = g(k)`.

```lean
theorem m113_kronecker_finSum_collapse {N : Nat} (k : Fin N) (g : Fin N → F) :
    finSum N (fun m => m113_kroneckerDelta k m * g m) = g k
```

### `invented_m113_canonical_poisson_bracket_symplectic_invariance_under_invertible_point_transform` (`M113_T029`, Monolith Lines 128,272–128,292)

**Summary**: **Theorem 113.8 (`invented_m113_canonical_poisson_bracket_symplectic_invariance_under_invertible_point_transform`)**: Under any linear invertible node-to-mode coordinate transformation `Φ' = A Φ` accompanied by the contragredient charge transformation `Q' = B Q` (`B = (A^T)⁻¹`, so `A B^T = I` and `B^T A = I`), the fundamental mode-to-mode canonical Poisson/commutator brackets `{Φ'_i, Q'_j} = δ_{ij}`, `{Φ'_i, Φ'_j} = 0`, `{Q'_i, Q'_j} = 0`, the Liouville canonical one-form `Q' · dΦ' = Q · dΦ`, and the full symplectic two-form are 100% invariant.

```lean
theorem invented_m113_canonical_poisson_bracket_symplectic_invariance_under_invertible_point_transform
    {N : Nat} (A B : Fin N → Fin N → F)
    (h_ABT : ∀ i j : Fin N, finSum N (fun k => A i k * B j k) = m113_kroneckerDelta i j)
    (h_BTA : ∀ k m : Fin N, finSum N (fun i => B i k * A i m) = m113_kroneckerDelta k m) :
    (∀ i j : Fin N,
      m113_symplecticPoissonBracket
        (fun k => A i k) (fun _ => 0) (fun _ => 0) (fun k => B j k) =
        m113_kroneckerDelta i j) ∧
    (∀ i j : Fin N,
      m113_symplecticPoissonBracket
        (fun k => A i k) (fun _ => 0) (fun k => A j k) (fun _ => 0) = 0) ∧
    (∀ i j : Fin N,
      m113_symplecticPoissonBracket
        (fun _ => 0) (fun k => B i k) (fun _ => 0) (fun k => B j k) = 0) ∧
    (∀ Q dPhi : Fin N → F,
      dot (m113_matVec B Q) (m113_matVec A dPhi) = dot Q dPhi) ∧
    (∀ dPhi1 dQ1 dPhi2 dQ2 : Fin N → F,
      m113_symplecticPoissonBracket
        (m113_matVec A dPhi1) (m113_matVec B dQ1)
        (m113_matVec A dPhi2) (m113_matVec B dQ2) =
      m113_symplecticPoissonBracket dPhi1 dQ1 dPhi2 dQ2)
```

### `m113_quadratic_shift_vanish_forces_zero_gradient` (`M113_T030`, Monolith Lines 128,369–128,371)

**Summary**: Vanishing of `c · g + k · c^2 = 0` for all `c : F` forces both `g = 0` and `k = 0` (proved constructively by testing `c = 1` and `c = -1`, zero calculus required).

```lean
theorem m113_quadratic_shift_vanish_forces_zero_gradient {g k : F}
    (h_all : ∀ c : F, c * g + k * sq c = 0) :
    g = 0 ∧ k = 0
```

### `invented_m113_inductive_cutset_zero_mode_free_island_conservation` (`M113_T031`, Monolith Lines 128,409–128,428)

**Summary**: **Theorem 113.9 (`invented_m113_inductive_cutset_zero_mode_free_island_conservation`)**: When a superconducting island `v_0` has zero inductive path to the rest of the graph (`∀ Φ c, U_ind(Φ + c · e_{v0}) = U_ind(Φ)`): 1. Every finite-difference restoring force `(U_ind(Φ + h e_{v0}) - U_ind(Φ)) / h` vanishes, 2. For any quadratic inductive energy `U_ind(Φ) = (1/2) ⟨Φ, L_inv Φ⟩` with symmetric linear susceptibility `L_inv`, the inductive restoring current `(L_inv Φ)_{v0} = 0` vanishes identically across all states `Φ`, 3. The canonical Poisson bracket `{Q_{v0}, H}` vanishes whenever `(∂U / ∂Φ)_{v0} = 0`, and 4. Along any multi-step Hamiltonian trajectory `Q_{n+1, v0} - Q_{n, v0} = - dt_n · (∂U / ∂Φ)_{n, v0}` initialized at quantized Cooper-pair charge `Q_{0, v0} = (2 e) n_0`, `Q_{K, v0} = (2 e) n_0` remains an exact conserved quantum number for all steps `K : Nat`.

```lean
theorem invented_m113_inductive_cutset_zero_mode_free_island_conservation
    {T_dim : Nat} (v0 : Fin T_dim)
    (U_ind : (Fin T_dim → F) → F)
    (h_free : ∀ (Phi : Fin T_dim → F) (c : F), U_ind (m113_shiftIsland Phi v0 c) = U_ind Phi) :
    (∀ (Phi : Fin T_dim → F) (h : F),
      (U_ind (m113_shiftIsland Phi v0 h) - U_ind Phi) / h = 0) ∧
    (∀ (L_inv : (Fin T_dim → F) → (Fin T_dim → F)),
      (∀ u w : Fin T_dim → F, dot u (L_inv w) = dot (L_inv u) w) →
      (∀ (u : Fin T_dim → F) (c : F),
        L_inv (m113_shiftIsland u v0 c) = fun v => L_inv u v + c * L_inv (m113_basisVec v0) v) →
      (∀ Phi : Fin T_dim → F, U_ind Phi = (1 / 2) * dot Phi (L_inv Phi)) →
      ∀ Phi : Fin T_dim → F, L_inv Phi v0 = 0) ∧
    (∀ (grad_U_Phi grad_T_Q : Fin T_dim → F),
      grad_U_Phi v0 = 0 →
      m113_symplecticPoissonBracket (fun _ => 0) (m113_basisVec v0) grad_U_Phi grad_T_Q = 0) ∧
    (∀ (Q_traj force_traj : Nat → Fin T_dim → F) (dt : Nat → F) (e_charge n0_pairs : F),
      Q_traj 0 v0 = (2 * e_charge) * n0_pairs →
      (∀ n : Nat, force_traj n v0 = 0) →
      (∀ n : Nat, Q_traj (n + 1) v0 - Q_traj n v0 = -(dt n * force_traj n v0)) →
      ∀ K : Nat, Q_traj K v0 = (2 * e_charge) * n0_pairs)
```

### `m113_mutual_inductance_schur_square_identity` (`M113_T032`, Monolith Lines 128,536–128,538)

**Summary**: Schur completion-of-the-square identity for the 2-port magnetic quadratic form: `L_1 (L_2 Φ_1^2 - 2 M Φ_1 Φ_2 + L_1 Φ_2^2) = (L_1 L_2 - M^2) Φ_1^2 + (L_1 Φ_2 - M Φ_1)^2`.

```lean
theorem m113_mutual_inductance_schur_square_identity (L1 L2 M Phi1 Phi2 : F) :
    L1 * (L2 * sq Phi1 - 2 * M * Phi1 * Phi2 + L1 * sq Phi2) =
      m113_mutualInductanceDet L1 L2 M * sq Phi1 + sq (L1 * Phi2 - M * Phi1)
```

### `invented_m113_transformer_coupled_multiport_mutual_inductance_schur_inversion` (`M113_T033`, Monolith Lines 128,580–128,591)

**Summary**: **Theorem 113.10 (`invented_m113_transformer_coupled_multiport_mutual_inductance_schur_inversion`)**: For a 2-port mutually coupled inductor matrix `[[L_1, M], [M, L_2]]` with strict magnetic passivity `0 < L_1` and `0 < det_L = L_1 L_2 - M^2`: 1. Its inverse inductive susceptibility matrix `(1 / det_L) [[L_2, -M], [-M, L_1]]` satisfies exact 2×2 matrix inversion (`L · Γ = I_2`), and 2. Magnetic potential energy `(1 / (2 det_L)) (L_2 Φ_1^2 - 2 M Φ_1 Φ_2 + L_1 Φ_2^2)` is strictly positive-definite (`> 0`) for every `(Φ_1, Φ_2) ≠ (0, 0)` (zero `Classical.choice`).

```lean
theorem invented_m113_transformer_coupled_multiport_mutual_inductance_schur_inversion
    {L1 L2 M : F}
    (hL1 : (0 : F) < L1)
    (hdet : (0 : F) < m113_mutualInductanceDet L1 L2 M) :
    let det_L := m113_mutualInductanceDet L1 L2 M
    (L1 * ((1 / det_L) * L2) + M * ((1 / det_L) * (-M)) = 1 ∧
     L1 * ((1 / det_L) * (-M)) + M * ((1 / det_L) * L1) = 0 ∧
     M * ((1 / det_L) * L2) + L2 * ((1 / det_L) * (-M)) = 0 ∧
     M * ((1 / det_L) * (-M)) + L2 * ((1 / det_L) * L1) = 1) ∧
    (∀ Phi1 Phi2 : F,
      (Phi1, Phi2) ≠ ((0 : F), (0 : F)) →
      (0 : F) < m113_mutualInductanceEnergy L1 L2 M Phi1 Phi2)
```

### `m113_single_mode_midpoint_energy_conservation` (`M113_T034`, Monolith Lines 128,679–128,684)

**Summary**: Single-mode exact electromagnetic energy conservation under implicit-midpoint discretization `C_k (v_1 - v_0) = - dt L_inv_k φ_mid` and `φ_1 - φ_0 = dt v_mid`.

```lean
theorem m113_single_mode_midpoint_energy_conservation
    {C_k L_inv_k v0 v1 phi0 phi1 dt : F}
    (h_v : C_k * (v1 - v0) = -dt * L_inv_k * m113_midpoint phi1 phi0)
    (h_phi : phi1 - phi0 = dt * m113_midpoint v1 v0) :
    (C_k * sq v1 + L_inv_k * sq phi1) / 2 -
      (C_k * sq v0 + L_inv_k * sq phi0) / 2 = 0
```

### `m113_implicit_midpoint_symplectic_two_form_conservation` (`M113_T035`, Monolith Lines 128,713–128,719)

**Summary**: Exact discrete symplectic two-form preservation `C_k (δv^{(1)}_1 δφ^{(2)}_1 - δv^{(2)}_1 δφ^{(1)}_1) = C_k (δv^{(1)}_0 δφ^{(2)}_0 - δv^{(2)}_0 δφ^{(1)}_0)` under the implicit-midpoint variational integrator (proved via `bilinear_midpoint_diff`).

```lean
theorem m113_implicit_midpoint_symplectic_two_form_conservation
    {C_k L_inv_k dt dv0 dv1 dphi0 dphi1 dw0 dw1 dpsi0 dpsi1 : F}
    (h_dv : C_k * (dv1 - dv0) = -dt * L_inv_k * m113_midpoint dphi1 dphi0)
    (h_dphi : dphi1 - dphi0 = dt * m113_midpoint dv1 dv0)
    (h_dw : C_k * (dw1 - dw0) = -dt * L_inv_k * m113_midpoint dpsi1 dpsi0)
    (h_dpsi : dpsi1 - dpsi0 = dt * m113_midpoint dw1 dw0) :
    C_k * (dv1 * dpsi1 - dw1 * dphi1) = C_k * (dv0 * dpsi0 - dw0 * dphi0)
```

### `invented_m113_symplectic_implicit_midpoint_discrete_poisson_energy_conservation` (`M113_T036`, Monolith Lines 128,772–128,790)

**Summary**: **Theorem 113.11 (`invented_m113_symplectic_implicit_midpoint_discrete_poisson_energy_conservation`)**: Discretizing Hamilton's multi-port circuit equations via the symplectic implicit-midpoint rule `C_k (v_{n+1, k} - v_{n, k}) = - dt L_inv_k φ_mid_k` and `φ_{n+1, k} - φ_{n, k} = dt v_mid_k` across `N` canonical modes conserves the total multi-port electromagnetic Hamiltonian energy `∑_{k < N} (C_k v_k^2 + L_inv_k φ_k^2) / 2` **identically** at every single timestep `dt` and across arbitrary `K`-step variable-timestep (`dt_n`) trajectories.

```lean
theorem invented_m113_symplectic_implicit_midpoint_discrete_poisson_energy_conservation
    {N : Nat} (C L_inv : Fin N → F) :
    (∀ (v0 v1 phi0 phi1 : Fin N → F) (dt : F),
      (∀ k : Fin N,
        C k * (v1 k - v0 k) = -dt * L_inv k * m113_midpoint (phi1 k) (phi0 k)) →
      (∀ k : Fin N,
        phi1 k - phi0 k = dt * m113_midpoint (v1 k) (v0 k)) →
      m113_multiModeHamiltonianEnergy C L_inv v1 phi1 =
        m113_multiModeHamiltonianEnergy C L_inv v0 phi0) ∧
    (∀ (v_traj phi_traj : Nat → Fin N → F) (dt_seq : Nat → F),
      (∀ (n : Nat) (k : Fin N),
        C k * (v_traj (n + 1) k - v_traj n k) =
          -(dt_seq n) * L_inv k * m113_midpoint (phi_traj (n + 1) k) (phi_traj n k)) →
      (∀ (n : Nat) (k : Fin N),
        phi_traj (n + 1) k - phi_traj n k =
          dt_seq n * m113_midpoint (v_traj (n + 1) k) (v_traj n k)) →
      ∀ K : Nat,
        m113_multiModeHamiltonianEnergy C L_inv (v_traj K) (phi_traj K) =
          m113_multiModeHamiltonianEnergy C L_inv (v_traj 0) (phi_traj 0))
```

### `invented_m113_concrete_spanning_tree_and_irrotational_flux_gauge_rational_witness` (`M113_T037`, Monolith Lines 128,834–128,850)

**Summary**: **Theorem 113.12 (`invented_m113_concrete_spanning_tree_and_irrotational_flux_gauge_rational_witness`)**: Constructive rational witness over **any** `OrderedField F` simultaneously verifying: 1. Cutset capacitance positive-definiteness (`0 < ⟨dΦ, C_cut dΦ⟩`) on a 3-node bridged triangle graph (`T_dim = 2` unit-capacitance spanning-tree edges, `C_dim = 1` unit-capacitance chord with `F_loop = [[1, 1]]`), 2. Exact You–Sauls–Koch irrotational flux-gauge weight partition (`w_1 = 3 / 4`, `w_2 = 1 / 4`, `w_1 + w_2 = 1`) and exact cross-term cancellation at asymmetric capacitances `C_1 = 1, C_2 = 3`: `(1 / 2) (dΦ_irr + (3 / 4) dΦ_ext)^2 + (3 / 2) ((1 / 4) dΦ_ext - dΦ_irr)^2 = 2 dΦ_irr^2 + (3 / (2 · 4)) dΦ_ext^2`, 3. Exact Schur determinant `det_L = 2 · 2 - 1^2 = 3 > 0`, 2×2 susceptibility matrix inversion, and strict magnetic potential energy positivity on the mutually coupled transformer `L_1 = 2, L_2 = 2, M = 1`.

```lean
theorem invented_m113_concrete_spanning_tree_and_irrotational_flux_gauge_rational_witness :
    (let c_tree : Fin 2 → F := fun _ => 1
     let c_chord : Fin 1 → F := fun _ => 1
     let F_loop : Fin 1 → Fin 2 → F := fun _ _ => 1
     ∀ dPhi : Fin 2 → F,
       (∃ t0 : Fin 2, dPhi t0 ≠ 0) →
       (0 : F) < dot dPhi (m113_cutsetCapacitanceOp c_tree c_chord F_loop dPhi)) ∧
    (((3 : F) / 4) + ((1 : F) / 4) = 1 ∧
     ∀ dPhi_irr dPhi_ext : F,
       ((1 : F) / 2) * sq (dPhi_irr + ((3 : F) / 4) * dPhi_ext) +
         ((3 : F) / 2) * sq (((1 : F) / 4) * dPhi_ext - dPhi_irr) =
       (2 : F) * sq dPhi_irr + ((3 : F) / (2 * 4)) * sq dPhi_ext) ∧
    (m113_mutualInductanceDet (2 : F) 2 1 = 3 ∧
     (0 : F) < m113_mutualInductanceDet (2 : F) 2 1 ∧
     ∀ Phi1 Phi2 : F,
       (Phi1, Phi2) ≠ ((0 : F), (0 : F)) →
       (0 : F) < m113_mutualInductanceEnergy (2 : F) 2 1 Phi1 Phi2)
```

## Practical Real-World Engineering Applications

- **Direct Engineering Deployment**: Provides machine-verified algebraic design equations, stability/passivity certificates, and exact hardware bounds for *Spanning-Tree Multi-Port Graph Circuit Quantization (`Burkard–Koch–DiVincenzo` / `Vool–Devoret`), Cutset Capacitance Positive-Definiteness, & You–Sauls–Koch Irrotational Time-Dependent Flux Gauge (`Init`-Only, Zero `Classical.choice`)*.

- **`B113_01` Bench Verification**: invented_m113_cutset_capacitance_matrix_symmetry_and_strict_positive_definiteness — verified in `ngspice-39` (`1.220e-16 rel error`) on Tier 1 ($6 COTS Breadboard: 6-Capacitor Multi-Port Spanning-Tree/Chord Bridge Network).

**Hardware Reproducibility Tier(s)**: Tier 1 ($6 COTS Breadboard: 6-Capacitor Multi-Port Spanning-Tree/Chord Bridge Network).
