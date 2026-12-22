/-! ## Module 113: Spanning-Tree Multi-Port Graph Circuit Quantization (`Burkard–Koch–DiVincenzo` / `Vool–Devoret`), Cutset Capacitance Positive-Definiteness, & You–Sauls–Koch Irrotational Time-Dependent Flux Gauge (`Init`-Only, Zero `Classical.choice`) -/

section SpanningTreeMultiPortSymplecticCircuitQuantizationModule

variable {F : Type u} [OrderedField F]

/-! ### 113.0 Foundational Bilinear, Quadratic, and Finite-Sum Algebraic Lemmas -/

/-- Left multiplication by `2 = 1 + 1` as binary self-addition `2 * x = x + x`. -/
private theorem m113_two_mul (x : F) : (2 : F) * x = x + x := by
  show (1 + 1) * x = x + x
  rw [add_mul, one_mul]

/-- Right-distributivity of scalar multiplication across `finSum`. -/
private theorem m113_finSum_mul : ∀ (n : Nat) (f : Fin n → F) (c : F),
    finSum n f * c = finSum n (fun i => f i * c)
  | 0, _, c => zero_mul c
  | n + 1, f, c => by
    show (finSum n (fun i => f (castSuccFin i)) + f (lastFin n)) * c =
         finSum n (fun i => f (castSuccFin i) * c) + f (lastFin n) * c
    rw [add_mul, m113_finSum_mul n]

/-- Symmetry of the canonical Euclidean inner product `dot u w = dot w u`. -/
private theorem m113_dot_comm {n : Nat} (u w : Fin n → F) :
    dot u w = dot w u :=
  finSum_congr (fun k => mul_comm (u k) (w k))

/-- Left additivity of `dot`. -/
private theorem m113_dot_add_left {n : Nat} (u v w : Fin n → F) :
    dot (fun k => u k + v k) w = dot u w + dot v w := by
  unfold dot
  calc finSum n (fun k => (u k + v k) * w k)
    _ = finSum n (fun k => u k * w k + v k * w k) := finSum_congr (fun k => add_mul _ _ _)
    _ = finSum n (fun k => u k * w k) + finSum n (fun k => v k * w k) := finSum_add n _ _

/-- Binomial square expansion `sq (a + b) = sq a + 2 * (a * b) + sq b`. -/
private theorem m113_sq_add (a b : F) :
    sq (a + b) = sq a + 2 * (a * b) + sq b := by
  unfold sq
  calc (a + b) * (a + b)
    _ = (a + b) * a + (a + b) * b := mul_add (a + b) a b
    _ = (a * a + b * a) + (a * b + b * b) := by rw [add_mul, add_mul]
    _ = (a * a + a * b) + (a * b + b * b) := by rw [mul_comm b a]
    _ = ((a * a + a * b) + a * b) + b * b := (add_assoc _ _ _).symm
    _ = (a * a + (a * b + a * b)) + b * b := by rw [add_assoc (a * a) (a * b) (a * b)]
    _ = (a * a + 2 * (a * b)) + b * b := by rw [← m113_two_mul (a * b)]

/-- Binomial difference square expansion `sq (a - b) = sq a - 2 * (a * b) + sq b`. -/
private theorem m113_sq_sub (a b : F) :
    sq (a - b) = sq a - 2 * (a * b) + sq b := by
  calc sq (a - b)
    _ = sq (a + (-b)) := by rw [sub_eq_add_neg]
    _ = sq a + 2 * (a * (-b)) + sq (-b) := m113_sq_add a (-b)
    _ = (sq a + (-(2 * (a * b)))) + sq b := by
        unfold sq
        rw [mul_neg a b, mul_neg 2 (a * b), neg_mul_neg b b]
    _ = sq a - 2 * (a * b) + sq b := by rw [← sub_eq_add_neg (sq a) (2 * (a * b))]


/-! ### 113.1 Singular Legendre No-Go for Unconstrained Redundant Loop Branch Coordinates -/

/-- Canonical Liouville velocity-momentum pairing `q_1 dΦ_1 + q_2 dΦ_2 + q_3 dΦ_3`
    on an unconstrained 3-branch triangle loop. -/
def m113_triangleBranchPairing (q1 q2 q3 dPhi1 dPhi2 dPhi3 : F) : F :=
  q1 * dPhi1 + q2 * dPhi2 + q3 * dPhi3

/-- Shift of the 3-branch Liouville pairing under a uniform momentum gauge shift
    `(q_1 + λ, q_2 + λ, q_3 + λ)`. -/
theorem m113_triangle_pairing_uniform_momentum_shift
    (q1 q2 q3 lam dPhi1 dPhi2 dPhi3 : F) :
    m113_triangleBranchPairing (q1 + lam) (q2 + lam) (q3 + lam) dPhi1 dPhi2 dPhi3 =
      m113_triangleBranchPairing q1 q2 q3 dPhi1 dPhi2 dPhi3 +
        lam * (dPhi1 + dPhi2 + dPhi3) := by
  unfold m113_triangleBranchPairing
  calc ((q1 + lam) * dPhi1 + (q2 + lam) * dPhi2) + (q3 + lam) * dPhi3
    _ = ((q1 * dPhi1 + lam * dPhi1) + (q2 * dPhi2 + lam * dPhi2)) +
          (q3 * dPhi3 + lam * dPhi3) := by
        rw [add_mul, add_mul, add_mul]
    _ = ((q1 * dPhi1 + q2 * dPhi2) + (lam * dPhi1 + lam * dPhi2)) +
          (q3 * dPhi3 + lam * dPhi3) := by
        rw [add_add_add_comm (q1 * dPhi1) (lam * dPhi1) (q2 * dPhi2) (lam * dPhi2)]
    _ = ((q1 * dPhi1 + q2 * dPhi2) + q3 * dPhi3) +
          ((lam * dPhi1 + lam * dPhi2) + lam * dPhi3) :=
        add_add_add_comm _ _ _ _
    _ = (q1 * dPhi1 + q2 * dPhi2 + q3 * dPhi3) +
          lam * (dPhi1 + dPhi2 + dPhi3) := by
        rw [← mul_add lam dPhi1 dPhi2, ← mul_add lam (dPhi1 + dPhi2) dPhi3]

/-- Exact vanishing `(v_1 - v_2) + (v_2 - v_3) + (v_3 - v_1) = 0` of any closed 3-node
    potential-difference coboundary around a static-flux capacitive triangle. -/
theorem m113_triangle_node_coboundary_kvl_zero (v1 v2 v3 : F) :
    (v1 - v2) + (v2 - v3) + (v3 - v1) = 0 := by
  calc ((v1 - v2) + (v2 - v3)) + (v3 - v1)
    _ = (v1 - v3) + (v3 - v1) := by rw [sub_add_sub_cancel v1 v2 v3]
    _ = v1 - v1 := sub_add_sub_cancel v1 v3 v1
    _ = 0 := sub_self v1

/-- **Theorem 113.1 (`invented_m113_redundant_capacitive_loop_branch_coordinates_singular_legendre_nogo`)**:
    In a 3-branch closed capacitive triangle loop (`Φ_1 + Φ_2 + Φ_3 = Φ_ext`), attempting to
    quantize all 3 branch voltages `(dΦ_1, dΦ_2, dΦ_3)` independently subject to the closed-loop
    constraint `dΦ_1 + dΦ_2 + dΦ_3 = 0` admits a non-zero null-gradient shift on canonical
    momenta (`(q_1 + λ, q_2 + λ, q_3 + λ)` with `λ ≠ 0` is strictly distinct from `(q_1, q_2, q_3)`
    yet yields identical canonical pairing `q · dΦ` and Legendre dual `q · dΦ - L`), proving that
    unconstrained redundant branch coordinates possess a singular Legendre correspondence unless
    reduced onto a `(V - 1)`-edge spanning tree. -/
theorem invented_m113_redundant_capacitive_loop_branch_coordinates_singular_legendre_nogo
    (q1 q2 q3 lam dPhi1 dPhi2 dPhi3 L : F)
    (h_kvl : dPhi1 + dPhi2 + dPhi3 = 0)
    (h_lam : lam ≠ 0) :
    m113_triangleBranchPairing (q1 + lam) (q2 + lam) (q3 + lam) dPhi1 dPhi2 dPhi3 =
      m113_triangleBranchPairing q1 q2 q3 dPhi1 dPhi2 dPhi3 ∧
    m113_triangleBranchPairing (q1 + lam) (q2 + lam) (q3 + lam) dPhi1 dPhi2 dPhi3 - L =
      m113_triangleBranchPairing q1 q2 q3 dPhi1 dPhi2 dPhi3 - L ∧
    q1 + lam ≠ q1 := by
  have h_pair :
      m113_triangleBranchPairing (q1 + lam) (q2 + lam) (q3 + lam) dPhi1 dPhi2 dPhi3 =
        m113_triangleBranchPairing q1 q2 q3 dPhi1 dPhi2 dPhi3 := by
    rw [m113_triangle_pairing_uniform_momentum_shift, h_kvl, mul_zero, add_zero]
  refine ⟨h_pair, ?_, ?_⟩
  · rw [h_pair]
  · intro h_eq
    apply h_lam
    apply add_left_cancel (a := q1)
    rw [h_eq, add_zero]


/-! ### 113.2 Spanning-Tree Fundamental-Loop Chord Flux Elimination (`Burkard–Koch–DiVincenzo`) -/

/-- Burkard–Koch–DiVincenzo / Vool–Devoret chord flux elimination across `C_dim = E - (V - 1)`
    fundamental loops in terms of `T_dim = V - 1` unconstrained spanning-tree branch fluxes:
    `Φ_C(c) = Φ_ext(c) - ∑_{t < T_dim} F_loop(c, t) · Φ_T(t)`. -/
def m113_chordFluxElimination {T_dim C_dim : Nat}
    (F_loop : Fin C_dim → Fin T_dim → F)
    (Phi_ext : Fin C_dim → F) (Phi_T : Fin T_dim → F) (c : Fin C_dim) : F :=
  Phi_ext c - finSum T_dim (fun t => F_loop c t * Phi_T t)

/-- Uniqueness of chord flux assignment under fundamental-loop Faraday fluxoid quantization. -/
theorem m113_chord_flux_uniqueness_from_kvl {T_dim C_dim : Nat}
    (F_loop : Fin C_dim → Fin T_dim → F)
    (Phi_ext : Fin C_dim → F) (Phi_T : Fin T_dim → F) (Phi_C : Fin C_dim → F)
    (h_loop : ∀ c : Fin C_dim,
      Phi_C c + finSum T_dim (fun t => F_loop c t * Phi_T t) = Phi_ext c) :
    ∀ c : Fin C_dim, Phi_C c = m113_chordFluxElimination F_loop Phi_ext Phi_T c := by
  intro c
  unfold m113_chordFluxElimination
  calc Phi_C c
    _ = (Phi_C c + finSum T_dim (fun t => F_loop c t * Phi_T t)) -
          finSum T_dim (fun t => F_loop c t * Phi_T t) :=
        (add_sub_cancel (Phi_C c) _).symm
    _ = Phi_ext c - finSum T_dim (fun t => F_loop c t * Phi_T t) := by rw [h_loop c]

/-- **Theorem 113.2 (`invented_m113_spanning_tree_fundamental_loop_chord_flux_elimination`)**:
    Given `T_dim = V - 1` spanning-tree branch fluxes `Phi_T : Fin T_dim → F`,
    `C_dim = E - (V - 1)` fundamental chords, fundamental loop matrix
    `F_loop : Fin C_dim → Fin T_dim → F`, and external loop fluxes `Phi_ext : Fin C_dim → F`,
    defining chord fluxes via `m113_chordFluxElimination` satisfies exact Faraday fluxoid
    quantization around every fundamental loop `c : Fin C_dim` identically and uniquely
    eliminates all holonomic KVL constraints. -/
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
        Phi_C c = m113_chordFluxElimination F_loop Phi_ext Phi_T c)) := by
  refine ⟨?_, ?_⟩
  · intro c
    unfold m113_chordFluxElimination
    exact sub_add_cancel (Phi_ext c) (finSum T_dim (fun t => F_loop c t * Phi_T t))
  · intro Phi_C
    constructor
    · exact m113_chord_flux_uniqueness_from_kvl F_loop Phi_ext Phi_T Phi_C
    · intro h_def c
      rw [h_def c]
      unfold m113_chordFluxElimination
      exact sub_add_cancel (Phi_ext c) (finSum T_dim (fun t => F_loop c t * Phi_T t))


/-! ### 113.3 Burkard–Koch–DiVincenzo Cutset Capacitance Symmetry & Strict Positive-Definiteness -/

/-- Burkard–Koch–DiVincenzo `(V - 1) × (V - 1)` reduced spanning-tree cutset capacitance operator
    `C_cut = C_tree + F_loop^T C_chord F_loop`:
    `(C_cut dPhi) t = c_tree t * dPhi t + ∑_c c_chord c * F_loop c t * (∑_{t2} F_loop c t2 * dPhi t2)`. -/
def m113_cutsetCapacitanceOp {T_dim C_dim : Nat}
    (c_tree : Fin T_dim → F) (c_chord : Fin C_dim → F)
    (F_loop : Fin C_dim → Fin T_dim → F)
    (dPhi : Fin T_dim → F) (t : Fin T_dim) : F :=
  c_tree t * dPhi t +
    finSum C_dim (fun c =>
      c_chord c * F_loop c t * finSum T_dim (fun t2 => F_loop c t2 * dPhi t2))

/-- Fubini double-sum bilinear decomposition of the spanning-tree cutset capacitance operator:
    `⟨u, C_cut w⟩ = ∑_t c_tree(t) u(t) w(t) + ∑_c c_chord(c) (F_loop u)_c (F_loop w)_c`. -/
theorem m113_cutset_capacitance_bilinear_expansion {T_dim C_dim : Nat}
    (c_tree : Fin T_dim → F) (c_chord : Fin C_dim → F)
    (F_loop : Fin C_dim → Fin T_dim → F)
    (u w : Fin T_dim → F) :
    dot u (m113_cutsetCapacitanceOp c_tree c_chord F_loop w) =
      finSum T_dim (fun t => c_tree t * (u t * w t)) +
      finSum C_dim (fun c =>
        c_chord c *
          (finSum T_dim (fun t => F_loop c t * u t) *
           finSum T_dim (fun t2 => F_loop c t2 * w t2))) := by
  unfold dot m113_cutsetCapacitanceOp
  let Sw : Fin C_dim → F := fun c => finSum T_dim (fun t2 => F_loop c t2 * w t2)
  have h_split :
      finSum T_dim (fun t =>
        u t * (c_tree t * w t + finSum C_dim (fun c => c_chord c * F_loop c t * Sw c))) =
      finSum T_dim (fun t => u t * (c_tree t * w t)) +
      finSum T_dim (fun t => u t * finSum C_dim (fun c => c_chord c * F_loop c t * Sw c)) := by
    calc finSum T_dim (fun t =>
            u t * (c_tree t * w t + finSum C_dim (fun c => c_chord c * F_loop c t * Sw c)))
      _ = finSum T_dim (fun t =>
            u t * (c_tree t * w t) +
            u t * finSum C_dim (fun c => c_chord c * F_loop c t * Sw c)) :=
          finSum_congr (fun t => mul_add _ _ _)
      _ = finSum T_dim (fun t => u t * (c_tree t * w t)) +
          finSum T_dim (fun t => u t * finSum C_dim (fun c => c_chord c * F_loop c t * Sw c)) :=
          finSum_add T_dim _ _
  have h_tree_part :
      finSum T_dim (fun t => u t * (c_tree t * w t)) =
      finSum T_dim (fun t => c_tree t * (u t * w t)) := by
    apply finSum_congr
    intro t
    rw [← mul_assoc (u t) (c_tree t) (w t), mul_comm (u t) (c_tree t), mul_assoc]
  have h_chord_part :
      finSum T_dim (fun t => u t * finSum C_dim (fun c => c_chord c * F_loop c t * Sw c)) =
      finSum C_dim (fun c =>
        c_chord c * (finSum T_dim (fun t => F_loop c t * u t) * Sw c)) := by
    calc finSum T_dim (fun t => u t * finSum C_dim (fun c => c_chord c * F_loop c t * Sw c))
      _ = finSum T_dim (fun t =>
            finSum C_dim (fun c => u t * (c_chord c * F_loop c t * Sw c))) :=
          finSum_congr (fun t => mul_finSum C_dim (u t) _)
      _ = finSum C_dim (fun c =>
            finSum T_dim (fun t => u t * (c_chord c * F_loop c t * Sw c))) :=
          finSum_comm T_dim C_dim _
      _ = finSum C_dim (fun c =>
            finSum T_dim (fun t => c_chord c * ((F_loop c t * u t) * Sw c))) := by
          apply finSum_congr
          intro c
          apply finSum_congr
          intro t
          calc u t * ((c_chord c * F_loop c t) * Sw c)
            _ = (u t * (c_chord c * F_loop c t)) * Sw c := (mul_assoc _ _ _).symm
            _ = (c_chord c * (F_loop c t * u t)) * Sw c := by
                rw [mul_comm (u t) (c_chord c * F_loop c t), mul_assoc (c_chord c) (F_loop c t) (u t)]
            _ = c_chord c * ((F_loop c t * u t) * Sw c) := mul_assoc _ _ _
      _ = finSum C_dim (fun c =>
            c_chord c * finSum T_dim (fun t => (F_loop c t * u t) * Sw c)) :=
          finSum_congr (fun c => (mul_finSum T_dim (c_chord c) _).symm)
      _ = finSum C_dim (fun c =>
            c_chord c * (finSum T_dim (fun t => F_loop c t * u t) * Sw c)) :=
          finSum_congr (fun c => by rw [← m113_finSum_mul T_dim _ (Sw c)])
  rw [h_split, h_tree_part, h_chord_part]

/-- Linearity with respect to subtraction of `m113_cutsetCapacitanceOp`. -/
theorem m113_cutset_capacitance_linear_sub {T_dim C_dim : Nat}
    (c_tree : Fin T_dim → F) (c_chord : Fin C_dim → F)
    (F_loop : Fin C_dim → Fin T_dim → F)
    (u w : Fin T_dim → F) (t : Fin T_dim) :
    m113_cutsetCapacitanceOp c_tree c_chord F_loop (fun s => u s - w s) t =
      m113_cutsetCapacitanceOp c_tree c_chord F_loop u t -
      m113_cutsetCapacitanceOp c_tree c_chord F_loop w t := by
  unfold m113_cutsetCapacitanceOp
  have h_inner : ∀ c : Fin C_dim,
      finSum T_dim (fun t2 => F_loop c t2 * (u t2 - w t2)) =
      finSum T_dim (fun t2 => F_loop c t2 * u t2) -
      finSum T_dim (fun t2 => F_loop c t2 * w t2) := by
    intro c
    calc finSum T_dim (fun t2 => F_loop c t2 * (u t2 - w t2))
      _ = finSum T_dim (fun t2 => F_loop c t2 * u t2 - F_loop c t2 * w t2) :=
          finSum_congr (fun t2 => mul_sub _ _ _)
      _ = finSum T_dim (fun t2 => F_loop c t2 * u t2) -
          finSum T_dim (fun t2 => F_loop c t2 * w t2) := finSum_sub T_dim _ _
  have h_chord :
      finSum C_dim (fun c =>
        c_chord c * F_loop c t * finSum T_dim (fun t2 => F_loop c t2 * (u t2 - w t2))) =
      finSum C_dim (fun c =>
        c_chord c * F_loop c t * finSum T_dim (fun t2 => F_loop c t2 * u t2)) -
      finSum C_dim (fun c =>
        c_chord c * F_loop c t * finSum T_dim (fun t2 => F_loop c t2 * w t2)) := by
    calc finSum C_dim (fun c =>
            c_chord c * F_loop c t * finSum T_dim (fun t2 => F_loop c t2 * (u t2 - w t2)))
      _ = finSum C_dim (fun c =>
            c_chord c * F_loop c t * finSum T_dim (fun t2 => F_loop c t2 * u t2) -
            c_chord c * F_loop c t * finSum T_dim (fun t2 => F_loop c t2 * w t2)) :=
          finSum_congr (fun c => by rw [h_inner c, mul_sub])
      _ = finSum C_dim (fun c =>
            c_chord c * F_loop c t * finSum T_dim (fun t2 => F_loop c t2 * u t2)) -
          finSum C_dim (fun c =>
            c_chord c * F_loop c t * finSum T_dim (fun t2 => F_loop c t2 * w t2)) :=
          finSum_sub C_dim _ _
  rw [mul_sub (c_tree t) (u t) (w t), h_chord, sub_add_sub_comm]

/-- **Theorem 113.3 (`invented_m113_cutset_capacitance_matrix_symmetry_and_strict_positive_definiteness`)**:
    When every spanning-tree edge carries strictly positive capacitance (`∀ t, 0 < c_tree t`)
    and every chord carries non-negative capacitance (`∀ c, 0 ≤ c_chord c`), the reduced
    `(V - 1) × (V - 1)` Burkard–Koch–DiVincenzo cutset capacitance operator `C_cut` satisfies:
    1. Exact self-adjoint symmetry `dot u (C_cut w) = dot (C_cut u) w`,
    2. Exact tree-plus-chord quadratic kinetic energy decomposition,
    3. Strict positive-definiteness `0 < dot dPhi (C_cut dPhi)` whenever `∃ t0, dPhi t0 ≠ 0`, and
    4. Constructive injectivity (`C_cut u = C_cut w → ∀ t, u t = w t`, zero `Classical.choice`). -/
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
      ∀ t : Fin T_dim, u t = w t) := by
  have h_quad : ∀ dPhi : Fin T_dim → F,
      dot dPhi (m113_cutsetCapacitanceOp c_tree c_chord F_loop dPhi) =
        finSum T_dim (fun t => c_tree t * sq (dPhi t)) +
        finSum C_dim (fun c =>
          c_chord c * sq (finSum T_dim (fun t => F_loop c t * dPhi t))) := by
    intro dPhi
    exact m113_cutset_capacitance_bilinear_expansion c_tree c_chord F_loop dPhi dPhi
  have h_pd : ∀ dPhi : Fin T_dim → F,
      (∃ t0 : Fin T_dim, dPhi t0 ≠ 0) →
      (0 : F) < dot dPhi (m113_cutsetCapacitanceOp c_tree c_chord F_loop dPhi) := by
    intro dPhi h_nz
    cases h_nz with
    | intro t0 ht0 =>
      rw [h_quad dPhi]
      have h_t_nn : ∀ t : Fin T_dim, (0 : F) ≤ c_tree t * sq (dPhi t) :=
        fun t => mul_nonneg (le_of_lt (h_tree_pos t)) (sq_nonneg (dPhi t))
      have h_t0_pos : (0 : F) < c_tree t0 * sq (dPhi t0) :=
        OrderedField.mul_pos (h_tree_pos t0) (sq_pos_of_ne_zero ht0)
      have h_sum_tree_pos : (0 : F) < finSum T_dim (fun t => c_tree t * sq (dPhi t)) :=
        finSum_pos_of_pos_at T_dim _ h_t_nn t0 h_t0_pos
      have h_sum_chord_nn :
          (0 : F) ≤ finSum C_dim (fun c =>
            c_chord c * sq (finSum T_dim (fun t => F_loop c t * dPhi t))) :=
        finSum_nonneg C_dim _ (fun c => mul_nonneg (h_chord_nn c) (sq_nonneg _))
      exact add_pos_of_pos_of_nonneg h_sum_tree_pos h_sum_chord_nn
  refine ⟨?_, h_quad, h_pd, ?_⟩
  · intro u w
    rw [m113_dot_comm (m113_cutsetCapacitanceOp c_tree c_chord F_loop u) w,
        m113_cutset_capacitance_bilinear_expansion c_tree c_chord F_loop u w,
        m113_cutset_capacitance_bilinear_expansion c_tree c_chord F_loop w u]
    have h1 :
        finSum T_dim (fun t => c_tree t * (u t * w t)) =
        finSum T_dim (fun t => c_tree t * (w t * u t)) :=
      finSum_congr (fun t => by rw [mul_comm (u t) (w t)])
    have h2 :
        finSum C_dim (fun c =>
          c_chord c *
            (finSum T_dim (fun t => F_loop c t * u t) *
             finSum T_dim (fun t2 => F_loop c t2 * w t2))) =
        finSum C_dim (fun c =>
          c_chord c *
            (finSum T_dim (fun t => F_loop c t * w t) *
             finSum T_dim (fun t2 => F_loop c t2 * u t2))) :=
      finSum_congr (fun c => by
        rw [mul_comm (finSum T_dim (fun t => F_loop c t * u t))
                     (finSum T_dim (fun t2 => F_loop c t2 * w t2))])
    rw [h1, h2]
  · intro u w h_eq t
    let d : Fin T_dim → F := fun s => u s - w s
    have h_zero_op : ∀ s : Fin T_dim,
        m113_cutsetCapacitanceOp c_tree c_chord F_loop d s = 0 := by
      intro s
      rw [m113_cutset_capacitance_linear_sub c_tree c_chord F_loop u w s,
          congrFun h_eq s, sub_self]
    have h_dot_zero :
        dot d (m113_cutsetCapacitanceOp c_tree c_chord F_loop d) = 0 :=
      dot_zero_right d _ h_zero_op
    cases OrderedField.lt_trichotomy (u t) (w t) with
    | inl hlt =>
      have h_ne : d t ≠ 0 := by
        intro hd0
        have heq_ut : u t = w t := sub_eq_zero_iff.mp hd0
        rw [heq_ut] at hlt
        exact OrderedField.lt_irrefl (w t) hlt
      have h_pos : (0 : F) < dot d (m113_cutsetCapacitanceOp c_tree c_chord F_loop d) :=
        h_pd d ⟨t, h_ne⟩
      rw [h_dot_zero] at h_pos
      exact False.elim (OrderedField.lt_irrefl 0 h_pos)
    | inr hrest =>
      cases hrest with
      | inl heq => exact heq
      | inr hgt =>
        have h_ne : d t ≠ 0 := ne_of_gt (sub_pos_of_lt hgt)
        have h_pos : (0 : F) < dot d (m113_cutsetCapacitanceOp c_tree c_chord F_loop d) :=
          h_pd d ⟨t, h_ne⟩
        rw [h_dot_zero] at h_pos
        exact False.elim (OrderedField.lt_irrefl 0 h_pos)


/-! ### 113.4 Non-Singular Legendre Transform Lagrangian-to-Hamiltonian Equivalence -/

/-- Reduced spanning-tree multi-port circuit Lagrangian `L = (1/2) ⟨dΦ, C_op dΦ⟩ - U_pot`. -/
def m113_multiPortLagrangian {T_dim : Nat}
    (C_op : (Fin T_dim → F) → (Fin T_dim → F)) (dPhi : Fin T_dim → F) (U_pot : F) : F :=
  (1 / 2) * dot dPhi (C_op dPhi) - U_pot

/-- Reduced spanning-tree multi-port circuit Hamiltonian `H = (1/2) ⟨Q, C_inv Q⟩ + U_pot`. -/
def m113_multiPortHamiltonian {T_dim : Nat}
    (C_inv : (Fin T_dim → F) → (Fin T_dim → F)) (Q : Fin T_dim → F) (U_pot : F) : F :=
  (1 / 2) * dot Q (C_inv Q) + U_pot

/-- Exact halving subtraction identity `x - (1 / 2) * x = (1 / 2) * x` in any `OrderedField F`. -/
theorem m113_sub_half (x : F) :
    x - (1 / 2) * x = (1 / 2) * x := by
  apply eq_of_mul_right_cancel two_ne_zero
  have h_half : ((1 / 2) * x) * 2 = x := by
    calc ((1 / 2) * x) * 2
      _ = (1 / 2) * (x * 2) := mul_assoc (1 / 2) x 2
      _ = ((1 / 2) * 2) * x := by rw [mul_comm x 2, ← mul_assoc (1 / 2) 2 x]
      _ = 1 * x := by rw [div_mul_cancel 1 two_ne_zero]
      _ = x := one_mul x
  calc (x - (1 / 2) * x) * 2
    _ = x * 2 - ((1 / 2) * x) * 2 := sub_mul x ((1 / 2) * x) 2
    _ = (x + x) - x := by rw [mul_comm x 2, m113_two_mul x, h_half]
    _ = x := add_sub_cancel x x
    _ = ((1 / 2) * x) * 2 := h_half.symm

/-- **Theorem 113.4 (`invented_m113_nonsingular_legendre_transform_lagrangian_to_hamiltonian_equivalence`)**:
    Given mutually inverse capacitance and elastance operators `C_op` and `C_inv`
    (`∀ v, C_op (C_inv v) = v` and `∀ v, C_inv (C_op v) = v`) with symmetric `C_op`:
    1. Under canonical momentum assignment `Q = C_op dPhi`, the Legendre transform satisfies
       `dot Q dPhi - L = H` identically for every state `(Phi, dPhi)` and potential `U_pot`;
    2. Under inverse velocity recovery `dPhi = C_inv Q`, `C_op dPhi = Q` and the involutive dual
       Legendre transform satisfies `dot Q dPhi - H = L` identically;
    3. The inverse elastance operator `C_inv` inherits exact self-adjoint symmetry. -/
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
    (∀ q1 q2 : Fin T_dim → F, dot q1 (C_inv q2) = dot (C_inv q1) q2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro dPhi U_pot
    unfold m113_multiPortLagrangian m113_multiPortHamiltonian
    have h_kin : dot (C_op dPhi) (C_inv (C_op dPhi)) = dot dPhi (C_op dPhi) := by
      rw [h_left_inv dPhi, m113_dot_comm]
    calc dot (C_op dPhi) dPhi - ((1 / 2) * dot dPhi (C_op dPhi) - U_pot)
      _ = dot dPhi (C_op dPhi) - ((1 / 2) * dot dPhi (C_op dPhi) - U_pot) := by
          rw [m113_dot_comm (C_op dPhi) dPhi]
      _ = dot dPhi (C_op dPhi) + (U_pot - (1 / 2) * dot dPhi (C_op dPhi)) := by
          rw [sub_eq_add_neg (dot dPhi (C_op dPhi)), neg_sub]
      _ = (dot dPhi (C_op dPhi) - (1 / 2) * dot dPhi (C_op dPhi)) + U_pot := by
          rw [sub_eq_add_neg U_pot, add_comm U_pot, ← add_assoc, ← sub_eq_add_neg]
      _ = (1 / 2) * dot dPhi (C_op dPhi) + U_pot := by
          rw [m113_sub_half (dot dPhi (C_op dPhi))]
      _ = (1 / 2) * dot (C_op dPhi) (C_inv (C_op dPhi)) + U_pot := by
          rw [h_kin]
  · intro Q U_pot
    refine ⟨h_right_inv Q, ?_⟩
    unfold m113_multiPortLagrangian m113_multiPortHamiltonian
    have h_kin2 : dot (C_inv Q) (C_op (C_inv Q)) = dot Q (C_inv Q) := by
      rw [h_right_inv Q, m113_dot_comm]
    calc dot Q (C_inv Q) - ((1 / 2) * dot Q (C_inv Q) + U_pot)
      _ = (dot Q (C_inv Q) - (1 / 2) * dot Q (C_inv Q)) - U_pot := by
          rw [sub_eq_add_neg, neg_add, ← add_assoc, ← sub_eq_add_neg, ← sub_eq_add_neg]
      _ = (1 / 2) * dot Q (C_inv Q) - U_pot := by
          rw [m113_sub_half (dot Q (C_inv Q))]
      _ = (1 / 2) * dot (C_inv Q) (C_op (C_inv Q)) - U_pot := by
          rw [h_kin2]
  · intro q1 q2
    calc dot q1 (C_inv q2)
      _ = dot (C_op (C_inv q1)) (C_inv q2) := by rw [h_right_inv q1]
      _ = dot (C_inv q1) (C_op (C_inv q2)) := (h_sym (C_inv q1) (C_inv q2)).symm
      _ = dot (C_inv q1) q2 := by rw [h_right_inv q2]


/-! ### 113.5 You–Sauls–Koch (2019) Naive Spanning-Tree Time-Dependent External Flux Anomaly -/

/-- Total 2-branch loop capacitive kinetic energy `(C_1 / 2) dΦ_1^2 + (C_2 / 2) dΦ_2^2`. -/
def m113_twoBranchKinetic (C1 C2 dPhi1 dPhi2 : F) : F :=
  (C1 / 2) * sq dPhi1 + (C2 / 2) * sq dPhi2

/-- Naive Tree-1 (`φ = Φ_1`, `Φ_2 = Φ_ext - φ`) kinetic energy expansion revealing the
    spurious `- C_2 dΦ_ext dφ` velocity cross-term. -/
theorem m113_naive_tree1_kinetic_expansion (C1 C2 dphi dPhi_ext : F) :
    m113_twoBranchKinetic C1 C2 dphi (dPhi_ext - dphi) =
      ((C1 + C2) / 2) * sq dphi - C2 * dPhi_ext * dphi + (C2 / 2) * sq dPhi_ext := by
  unfold m113_twoBranchKinetic
  apply eq_of_mul_right_cancel two_ne_zero
  have h_lhs :
      ((C1 / 2) * sq dphi + (C2 / 2) * sq (dPhi_ext - dphi)) * 2 =
      C1 * sq dphi + C2 * sq (dPhi_ext - dphi) := by
    calc ((C1 / 2) * sq dphi + (C2 / 2) * sq (dPhi_ext - dphi)) * 2
      _ = ((C1 / 2) * sq dphi) * 2 + ((C2 / 2) * sq (dPhi_ext - dphi)) * 2 := add_mul _ _ 2
      _ = ((C1 / 2) * 2) * sq dphi + ((C2 / 2) * 2) * sq (dPhi_ext - dphi) := by
          rw [mul_assoc (C1 / 2) _ 2, mul_comm (sq dphi) 2, ← mul_assoc (C1 / 2) 2 _,
              mul_assoc (C2 / 2) _ 2, mul_comm (sq (dPhi_ext - dphi)) 2, ← mul_assoc (C2 / 2) 2 _]
      _ = C1 * sq dphi + C2 * sq (dPhi_ext - dphi) := by
          rw [div_mul_cancel C1 two_ne_zero, div_mul_cancel C2 two_ne_zero]
  have h_rhs :
      (((C1 + C2) / 2) * sq dphi - C2 * dPhi_ext * dphi + (C2 / 2) * sq dPhi_ext) * 2 =
      ((C1 + C2) * sq dphi - (C2 * dPhi_ext * dphi) * 2) + C2 * sq dPhi_ext := by
    calc (((C1 + C2) / 2) * sq dphi - C2 * dPhi_ext * dphi + (C2 / 2) * sq dPhi_ext) * 2
      _ = (((C1 + C2) / 2) * sq dphi - C2 * dPhi_ext * dphi) * 2 +
            ((C2 / 2) * sq dPhi_ext) * 2 := add_mul _ _ 2
      _ = ((((C1 + C2) / 2) * sq dphi) * 2 - (C2 * dPhi_ext * dphi) * 2) +
            ((C2 / 2) * 2) * sq dPhi_ext := by
          rw [sub_mul, mul_assoc (C2 / 2) _ 2, mul_comm (sq dPhi_ext) 2, ← mul_assoc (C2 / 2) 2 _]
      _ = ((((C1 + C2) / 2) * 2) * sq dphi - (C2 * dPhi_ext * dphi) * 2) +
            C2 * sq dPhi_ext := by
          rw [mul_assoc ((C1 + C2) / 2) _ 2, mul_comm (sq dphi) 2,
              ← mul_assoc ((C1 + C2) / 2) 2 _, div_mul_cancel C2 two_ne_zero]
      _ = ((C1 + C2) * sq dphi - (C2 * dPhi_ext * dphi) * 2) + C2 * sq dPhi_ext := by
          rw [div_mul_cancel (C1 + C2) two_ne_zero]
  have h_poly :
      C1 * sq dphi + C2 * sq (dPhi_ext - dphi) =
      ((C1 + C2) * sq dphi - (C2 * dPhi_ext * dphi) * 2) + C2 * sq dPhi_ext := by
    rw [m113_sq_sub dPhi_ext dphi, mul_add C2, mul_sub C2]
    have h_mid : C2 * (2 * (dPhi_ext * dphi)) = (C2 * dPhi_ext * dphi) * 2 := by
      calc C2 * (2 * (dPhi_ext * dphi))
        _ = (C2 * 2) * (dPhi_ext * dphi) := (mul_assoc _ _ _).symm
        _ = (2 * C2) * (dPhi_ext * dphi) := by rw [mul_comm C2 2]
        _ = 2 * (C2 * (dPhi_ext * dphi)) := mul_assoc 2 C2 _
        _ = 2 * (C2 * dPhi_ext * dphi) := by rw [← mul_assoc C2 dPhi_ext dphi]
        _ = (C2 * dPhi_ext * dphi) * 2 := mul_comm 2 _
    rw [h_mid]
    calc C1 * sq dphi + ((C2 * sq dPhi_ext - (C2 * dPhi_ext * dphi) * 2) + C2 * sq dphi)
      _ = C1 * sq dphi + (C2 * sq dphi + (C2 * sq dPhi_ext - (C2 * dPhi_ext * dphi) * 2)) := by
          rw [add_comm (C2 * sq dPhi_ext - (C2 * dPhi_ext * dphi) * 2) (C2 * sq dphi)]
      _ = (C1 * sq dphi + C2 * sq dphi) + (C2 * sq dPhi_ext - (C2 * dPhi_ext * dphi) * 2) :=
          (add_assoc _ _ _).symm
      _ = (C1 + C2) * sq dphi + ((-( (C2 * dPhi_ext * dphi) * 2)) + C2 * sq dPhi_ext) := by
          rw [← add_mul C1 C2 (sq dphi), sub_eq_add_neg (C2 * sq dPhi_ext),
              add_comm (C2 * sq dPhi_ext)]
      _ = ((C1 + C2) * sq dphi - (C2 * dPhi_ext * dphi) * 2) + C2 * sq dPhi_ext := by
          rw [← add_assoc, ← sub_eq_add_neg]
  exact h_lhs.trans (h_poly.trans h_rhs.symm)

/-- Naive Tree-2 (`φ̃ = -Φ_2`, `Φ_1 = Φ_ext + φ̃`) kinetic energy expansion revealing the
    distinct `+ C_1 dΦ_ext dφ̃` velocity cross-term. -/
theorem m113_naive_tree2_kinetic_expansion (C1 C2 dphi_tilde dPhi_ext : F) :
    m113_twoBranchKinetic C1 C2 (dPhi_ext + dphi_tilde) (-dphi_tilde) =
      ((C1 + C2) / 2) * sq dphi_tilde + C1 * dPhi_ext * dphi_tilde + (C1 / 2) * sq dPhi_ext := by
  unfold m113_twoBranchKinetic
  apply eq_of_mul_right_cancel two_ne_zero
  have h_sq_neg : sq (-dphi_tilde) = sq dphi_tilde := by
    unfold sq
    exact neg_mul_neg dphi_tilde dphi_tilde
  rw [h_sq_neg]
  have h_lhs :
      ((C1 / 2) * sq (dPhi_ext + dphi_tilde) + (C2 / 2) * sq dphi_tilde) * 2 =
      C1 * sq (dPhi_ext + dphi_tilde) + C2 * sq dphi_tilde := by
    calc ((C1 / 2) * sq (dPhi_ext + dphi_tilde) + (C2 / 2) * sq dphi_tilde) * 2
      _ = ((C1 / 2) * sq (dPhi_ext + dphi_tilde)) * 2 +
            ((C2 / 2) * sq dphi_tilde) * 2 := add_mul _ _ 2
      _ = ((C1 / 2) * 2) * sq (dPhi_ext + dphi_tilde) +
            ((C2 / 2) * 2) * sq dphi_tilde := by
          rw [mul_assoc (C1 / 2) _ 2, mul_comm (sq (dPhi_ext + dphi_tilde)) 2,
              ← mul_assoc (C1 / 2) 2 _,
              mul_assoc (C2 / 2) _ 2, mul_comm (sq dphi_tilde) 2, ← mul_assoc (C2 / 2) 2 _]
      _ = C1 * sq (dPhi_ext + dphi_tilde) + C2 * sq dphi_tilde := by
          rw [div_mul_cancel C1 two_ne_zero, div_mul_cancel C2 two_ne_zero]
  have h_rhs :
      (((C1 + C2) / 2) * sq dphi_tilde + C1 * dPhi_ext * dphi_tilde +
        (C1 / 2) * sq dPhi_ext) * 2 =
      ((C1 + C2) * sq dphi_tilde + (C1 * dPhi_ext * dphi_tilde) * 2) + C1 * sq dPhi_ext := by
    calc (((C1 + C2) / 2) * sq dphi_tilde + C1 * dPhi_ext * dphi_tilde +
            (C1 / 2) * sq dPhi_ext) * 2
      _ = (((C1 + C2) / 2) * sq dphi_tilde + C1 * dPhi_ext * dphi_tilde) * 2 +
            ((C1 / 2) * sq dPhi_ext) * 2 := add_mul _ _ 2
      _ = ((((C1 + C2) / 2) * sq dphi_tilde) * 2 + (C1 * dPhi_ext * dphi_tilde) * 2) +
            ((C1 / 2) * 2) * sq dPhi_ext := by
          rw [add_mul, mul_assoc (C1 / 2) _ 2, mul_comm (sq dPhi_ext) 2, ← mul_assoc (C1 / 2) 2 _]
      _ = ((C1 + C2) * sq dphi_tilde + (C1 * dPhi_ext * dphi_tilde) * 2) + C1 * sq dPhi_ext := by
          rw [mul_assoc ((C1 + C2) / 2) _ 2, mul_comm (sq dphi_tilde) 2,
              ← mul_assoc ((C1 + C2) / 2) 2 _,
              div_mul_cancel (C1 + C2) two_ne_zero, div_mul_cancel C1 two_ne_zero]
  have h_poly :
      C1 * sq (dPhi_ext + dphi_tilde) + C2 * sq dphi_tilde =
      ((C1 + C2) * sq dphi_tilde + (C1 * dPhi_ext * dphi_tilde) * 2) + C1 * sq dPhi_ext := by
    rw [m113_sq_add dPhi_ext dphi_tilde, mul_add C1, mul_add C1]
    have h_mid : C1 * (2 * (dPhi_ext * dphi_tilde)) = (C1 * dPhi_ext * dphi_tilde) * 2 := by
      calc C1 * (2 * (dPhi_ext * dphi_tilde))
        _ = (C1 * 2) * (dPhi_ext * dphi_tilde) := (mul_assoc _ _ _).symm
        _ = (2 * C1) * (dPhi_ext * dphi_tilde) := by rw [mul_comm C1 2]
        _ = 2 * (C1 * (dPhi_ext * dphi_tilde)) := mul_assoc 2 C1 _
        _ = 2 * (C1 * dPhi_ext * dphi_tilde) := by rw [← mul_assoc C1 dPhi_ext dphi_tilde]
        _ = (C1 * dPhi_ext * dphi_tilde) * 2 := mul_comm 2 _
    rw [h_mid]
    calc ((C1 * sq dPhi_ext + (C1 * dPhi_ext * dphi_tilde) * 2) + C1 * sq dphi_tilde) +
            C2 * sq dphi_tilde
      _ = (C1 * sq dPhi_ext + (C1 * dPhi_ext * dphi_tilde) * 2) +
            (C1 * sq dphi_tilde + C2 * sq dphi_tilde) := add_assoc _ _ _
      _ = ((C1 + C2) * sq dphi_tilde) +
            ((C1 * dPhi_ext * dphi_tilde) * 2 + C1 * sq dPhi_ext) := by
          rw [← add_mul C1 C2 (sq dphi_tilde),
              add_comm (C1 * sq dPhi_ext) ((C1 * dPhi_ext * dphi_tilde) * 2),
              add_comm _ ((C1 + C2) * sq dphi_tilde)]
      _ = ((C1 + C2) * sq dphi_tilde + (C1 * dPhi_ext * dphi_tilde) * 2) +
            C1 * sq dPhi_ext := (add_assoc _ _ _).symm
  exact h_lhs.trans (h_poly.trans h_rhs.symm)

/-- **Theorem 113.5 (`invented_m113_naive_spanning_tree_gauge_spurious_time_dependent_flux_drive_anomaly`)**:
    **You–Sauls–Koch (2019) Time-Dependent External Flux Paradox**:
    On an asymmetric 2-branch loop (`0 < C_1`, `0 < C_2`, `C_1 ≠ C_2`, `Φ_1 + Φ_2 = Φ_ext(t)`),
    assigning all time-dependent external flux `Φ_ext(t)` to the chord of Tree 1 (`φ = Φ_1`,
    `Φ_2 = Φ_ext - φ`) produces velocity cross-term `- C_2 dΦ_ext dφ`, whereas assigning `Φ_ext(t)`
    to the chord of Tree 2 (`φ̃ = -Φ_2`, `Φ_1 = Φ_ext + φ̃`) produces `+ C_1 dΦ_ext dφ̃`. Whenever
    `dΦ_ext ≠ 0`, both the signed drive coefficients (`-(C_2 dΦ_ext) ≠ C_1 dΦ_ext`) and the
    drive magnitudes (`C_1 dΦ_ext ≠ C_2 dΦ_ext`) strictly disagree across spanning-tree choices. -/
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
    (-(C2 * dPhi_ext) ≠ C1 * dPhi_ext) := by
  refine ⟨fun dphi => m113_naive_tree1_kinetic_expansion C1 C2 dphi dPhi_ext,
          fun dphi_tilde => m113_naive_tree2_kinetic_expansion C1 C2 dphi_tilde dPhi_ext,
          ?_, ?_⟩
  · intro h_eq_mag
    exact h_asym (eq_of_mul_right_cancel h_drive h_eq_mag)
  · intro h_eq_signed
    have h_sum_pos : (0 : F) < C1 + C2 := add_pos hC1 hC2
    have h_sum_zero : (C1 + C2) * dPhi_ext = 0 := by
      calc (C1 + C2) * dPhi_ext
        _ = C1 * dPhi_ext + C2 * dPhi_ext := add_mul C1 C2 dPhi_ext
        _ = (-(C2 * dPhi_ext)) + C2 * dPhi_ext := by rw [← h_eq_signed]
        _ = 0 := neg_add_cancel (C2 * dPhi_ext)
    exact mul_ne_zero (ne_of_gt h_sum_pos) h_drive h_sum_zero


/-! ### 113.6 You–Sauls–Koch Irrotational Capacitance-Weighted Flux Gauge Theorem -/

/-- Unique irrotational canonical coordinate on a 2-branch capacitive loop:
    `Φ_irr = (C_1 Φ_1 - C_2 Φ_2) / (C_1 + C_2)`. -/
def m113_irrotationalCoord (C1 C2 Phi1 Phi2 : F) : F :=
  (C1 * Phi1 - C2 * Phi2) / (C1 + C2)

/-- Branch-1 flux reconstructed from `(Φ_irr, Φ_ext)` under capacitance-weighted irrotational gauge:
    `Φ_1 = Φ_irr + (C_2 / (C_1 + C_2)) Φ_ext`. -/
def m113_irrotationalBranch1 (C1 C2 Phi_irr Phi_ext : F) : F :=
  Phi_irr + (C2 / (C1 + C2)) * Phi_ext

/-- Branch-2 flux reconstructed from `(Φ_irr, Φ_ext)` under capacitance-weighted irrotational gauge:
    `Φ_2 = (C_1 / (C_1 + C_2)) Φ_ext - Φ_irr`. -/
def m113_irrotationalBranch2 (C1 C2 Phi_irr Phi_ext : F) : F :=
  (C1 / (C1 + C2)) * Phi_ext - Phi_irr

/-- Unit partition of inverse-capacitance weights `C_2 / (C_1 + C_2) + C_1 / (C_1 + C_2) = 1`. -/
theorem m113_irrotational_weights_sum_one {C1 C2 : F}
    (hC1 : (0 : F) < C1) (hC2 : (0 : F) < C2) :
    C2 / (C1 + C2) + C1 / (C1 + C2) = 1 := by
  have hS : C1 + C2 ≠ 0 := ne_of_gt (add_pos hC1 hC2)
  apply eq_of_mul_right_cancel hS
  calc (C2 / (C1 + C2) + C1 / (C1 + C2)) * (C1 + C2)
    _ = (C2 / (C1 + C2)) * (C1 + C2) + (C1 / (C1 + C2)) * (C1 + C2) := add_mul _ _ _
    _ = C2 + C1 := by rw [div_mul_cancel C2 hS, div_mul_cancel C1 hS]
    _ = C1 + C2 := add_comm C2 C1
    _ = 1 * (C1 + C2) := (one_mul (C1 + C2)).symm

/-- Exact reconstruction of physical branch fluxes `(Φ_1, Φ_2)` satisfying `Φ_1 + Φ_2 = Φ_ext`
    from the irrotational coordinate `Φ_irr = (C_1 Φ_1 - C_2 Φ_2) / (C_1 + C_2)`. -/
theorem m113_irrotational_branch_reconstruction {C1 C2 Phi1 Phi2 Phi_ext : F}
    (hC1 : (0 : F) < C1) (hC2 : (0 : F) < C2)
    (h_loop : Phi1 + Phi2 = Phi_ext) :
    m113_irrotationalBranch1 C1 C2 (m113_irrotationalCoord C1 C2 Phi1 Phi2) Phi_ext = Phi1 ∧
    m113_irrotationalBranch2 C1 C2 (m113_irrotationalCoord C1 C2 Phi1 Phi2) Phi_ext = Phi2 := by
  have hS : C1 + C2 ≠ 0 := ne_of_gt (add_pos hC1 hC2)
  unfold m113_irrotationalBranch1 m113_irrotationalBranch2 m113_irrotationalCoord
  rw [← h_loop]
  refine ⟨?_, ?_⟩
  · apply eq_of_mul_right_cancel hS
    calc ((C1 * Phi1 - C2 * Phi2) / (C1 + C2) + (C2 / (C1 + C2)) * (Phi1 + Phi2)) * (C1 + C2)
      _ = ((C1 * Phi1 - C2 * Phi2) / (C1 + C2)) * (C1 + C2) +
            (((C2 / (C1 + C2)) * (C1 + C2)) * (Phi1 + Phi2)) := by
          rw [add_mul, mul_assoc (C2 / (C1 + C2)) (Phi1 + Phi2) (C1 + C2),
              mul_comm (Phi1 + Phi2) (C1 + C2), ← mul_assoc (C2 / (C1 + C2)) (C1 + C2) _]
      _ = (C1 * Phi1 - C2 * Phi2) + (C2 * Phi1 + C2 * Phi2) := by
          rw [div_mul_cancel _ hS, div_mul_cancel C2 hS, mul_add C2 Phi1 Phi2]
      _ = ((C1 * Phi1 - C2 * Phi2) + C2 * Phi2) + C2 * Phi1 := by
          rw [add_comm (C2 * Phi1) (C2 * Phi2), ← add_assoc]
      _ = C1 * Phi1 + C2 * Phi1 := by rw [sub_add_cancel]
      _ = Phi1 * (C1 + C2) := by rw [← add_mul C1 C2 Phi1, mul_comm (C1 + C2) Phi1]
  · apply eq_of_mul_right_cancel hS
    calc ((C1 / (C1 + C2)) * (Phi1 + Phi2) - (C1 * Phi1 - C2 * Phi2) / (C1 + C2)) * (C1 + C2)
      _ = (((C1 / (C1 + C2)) * (C1 + C2)) * (Phi1 + Phi2)) -
            ((C1 * Phi1 - C2 * Phi2) / (C1 + C2)) * (C1 + C2) := by
          rw [sub_mul, mul_assoc (C1 / (C1 + C2)) (Phi1 + Phi2) (C1 + C2),
              mul_comm (Phi1 + Phi2) (C1 + C2), ← mul_assoc (C1 / (C1 + C2)) (C1 + C2) _]
      _ = (C1 * Phi1 + C1 * Phi2) - (C1 * Phi1 - C2 * Phi2) := by
          rw [div_mul_cancel C1 hS, div_mul_cancel _ hS, mul_add C1 Phi1 Phi2]
      _ = (C1 * Phi2 + C1 * Phi1) + (C2 * Phi2 - C1 * Phi1) := by
          rw [add_comm (C1 * Phi1) (C1 * Phi2), sub_eq_add_neg, neg_sub]
      _ = C1 * Phi2 + ((C1 * Phi1 + (- (C1 * Phi1))) + C2 * Phi2) := by
          rw [add_assoc (C1 * Phi2), sub_eq_add_neg (C2 * Phi2),
              add_comm (C2 * Phi2) (-(C1 * Phi1)), ← add_assoc (C1 * Phi1)]
      _ = Phi2 * (C1 + C2) := by
          rw [add_neg_cancel, zero_add, ← add_mul C1 C2 Phi2, mul_comm (C1 + C2) Phi2]

/-- Uniqueness of the You–Sauls–Koch irrotational weights: any external-flux split `w_1 + w_2 = 1`
    with zero capacitive cross-coupling `C_1 w_1 - C_2 w_2 = 0` must equal
    `w_1 = C_2 / (C_1 + C_2)` and `w_2 = C_1 / (C_1 + C_2)`. -/
theorem m113_irrotational_weights_uniqueness {C1 C2 w1 w2 : F}
    (hC1 : (0 : F) < C1) (hC2 : (0 : F) < C2)
    (h_sum : w1 + w2 = 1) (h_orth : C1 * w1 - C2 * w2 = 0) :
    w1 = C2 / (C1 + C2) ∧ w2 = C1 / (C1 + C2) := by
  have hS : C1 + C2 ≠ 0 := ne_of_gt (add_pos hC1 hC2)
  have h_cw : C1 * w1 = C2 * w2 := sub_eq_zero_iff.mp h_orth
  refine ⟨?_, ?_⟩
  · apply (eq_div_iff_mul_eq hS).mpr
    calc (C1 + C2) * w1
      _ = C1 * w1 + C2 * w1 := add_mul C1 C2 w1
      _ = C2 * w2 + C2 * w1 := by rw [h_cw]
      _ = C2 * (w1 + w2) := by rw [add_comm (C2 * w2) (C2 * w1), ← mul_add C2 w1 w2]
      _ = C2 := by rw [h_sum, mul_one]
  · apply (eq_div_iff_mul_eq hS).mpr
    calc (C1 + C2) * w2
      _ = C1 * w2 + C2 * w2 := add_mul C1 C2 w2
      _ = C1 * w2 + C1 * w1 := by rw [← h_cw]
      _ = C1 * (w1 + w2) := by rw [add_comm (C1 * w2) (C1 * w1), ← mul_add C1 w1 w2]
      _ = C1 := by rw [h_sum, mul_one]

/-- Polynomial cross-term cancellation identity underlying You–Sauls–Koch kinetic decoupling:
    `C_1 (A + C_2 E)^2 + C_2 (C_1 E - A)^2 = (C_1 + C_2) A^2 + (C_1 C_2) (E^2 (C_1 + C_2))`. -/
theorem m113_irrotational_polynomial_decoupling_identity (C1 C2 A E : F) :
    C1 * sq (A + C2 * E) + C2 * sq (C1 * E - A) =
      (C1 + C2) * sq A + (C1 * C2) * (sq E * (C1 + C2)) := by
  let X : F := (C1 * C2) * (2 * (A * E))
  have h_c1 : C1 * (2 * (A * (C2 * E))) = X := by
    calc C1 * (2 * (A * (C2 * E)))
      _ = C1 * (2 * (C2 * (A * E))) := by
          rw [← mul_assoc A C2 E, mul_comm A C2, mul_assoc C2 A E]
      _ = C1 * ((C2 * 2) * (A * E)) := by
          rw [← mul_assoc 2 C2 (A * E), mul_comm 2 C2]
      _ = C1 * (C2 * (2 * (A * E))) := by rw [mul_assoc C2 2 (A * E)]
      _ = (C1 * C2) * (2 * (A * E)) := (mul_assoc C1 C2 _).symm
  have h_c2 : C2 * (2 * ((C1 * E) * A)) = X := by
    calc C2 * (2 * ((C1 * E) * A))
      _ = C2 * (2 * (C1 * (A * E))) := by
          rw [mul_assoc C1 E A, mul_comm E A]
      _ = C2 * ((C1 * 2) * (A * E)) := by
          rw [← mul_assoc 2 C1 (A * E), mul_comm 2 C1]
      _ = (C2 * C1) * (2 * (A * E)) := by
          rw [mul_assoc C1 2 (A * E), ← mul_assoc C2 C1 _]
      _ = (C1 * C2) * (2 * (A * E)) := by rw [mul_comm C2 C1]
  have h_e1 : C1 * sq (C2 * E) = (C1 * C2) * (sq E * C2) := by
    have h_sq_c2 : sq (C2 * E) = (C2 * C2) * sq E := mul_mul_mul_comm C2 E C2 E
    calc C1 * sq (C2 * E)
      _ = C1 * ((C2 * C2) * sq E) := by rw [h_sq_c2]
      _ = ((C1 * C2) * C2) * sq E := by
          rw [← mul_assoc C1 (C2 * C2) (sq E), ← mul_assoc C1 C2 C2]
      _ = (C1 * C2) * (sq E * C2) := by
          rw [mul_assoc (C1 * C2) C2 (sq E), mul_comm C2 (sq E)]
  have h_e2 : C2 * sq (C1 * E) = (C1 * C2) * (sq E * C1) := by
    have h_sq_c1 : sq (C1 * E) = (C1 * C1) * sq E := mul_mul_mul_comm C1 E C1 E
    calc C2 * sq (C1 * E)
      _ = C2 * ((C1 * C1) * sq E) := by rw [h_sq_c1]
      _ = ((C1 * C2) * C1) * sq E := by
          rw [← mul_assoc C2 (C1 * C1) (sq E), ← mul_assoc C2 C1 C1, mul_comm C2 C1]
      _ = (C1 * C2) * (sq E * C1) := by
          rw [mul_assoc (C1 * C2) C1 (sq E), mul_comm C1 (sq E)]
  rw [m113_sq_add A (C2 * E), m113_sq_sub (C1 * E) A,
      mul_add C1, mul_add C1, mul_add C2, mul_sub C2,
      h_c1, h_c2, h_e1, h_e2]
  calc ((C1 * sq A + X) + (C1 * C2) * (sq E * C2)) +
        (((C1 * C2) * (sq E * C1) - X) + C2 * sq A)
    _ = ((C1 * sq A + X) + ((C1 * C2) * (sq E * C1) - X)) +
        ((C1 * C2) * (sq E * C2) + C2 * sq A) :=
        add_add_add_comm _ _ _ _
    _ = (C1 * sq A + (C1 * C2) * (sq E * C1)) +
        (C2 * sq A + (C1 * C2) * (sq E * C2)) := by
        rw [sub_eq_add_neg ((C1 * C2) * (sq E * C1)) X,
            add_add_add_comm (C1 * sq A) X _ (-X),
            add_neg_cancel X, add_zero,
            add_comm ((C1 * C2) * (sq E * C2)) (C2 * sq A)]
    _ = (C1 * sq A + C2 * sq A) +
        ((C1 * C2) * (sq E * C1) + (C1 * C2) * (sq E * C2)) :=
        add_add_add_comm _ _ _ _
    _ = (C1 + C2) * sq A + (C1 * C2) * (sq E * (C1 + C2)) := by
        rw [← add_mul C1 C2 (sq A), ← mul_add (C1 * C2), ← mul_add (sq E) C1 C2]

/-- **Theorem 113.6 (`invented_m113_you_sauls_koch_irrotational_capacitance_weighted_flux_gauge_theorem`)**:
    **Resolution of the Time-Dependent External Flux Paradox (`You–Sauls–Koch 2019`)**:
    On a 2-branch capacitive loop (`0 < C_1`, `0 < C_2`), parameterizing branch fluxes and
    branch voltages via the unique irrotational coordinate `Φ_irr = (C_1 Φ_1 - C_2 Φ_2) / (C_1 + C_2)`:
    `Φ_1 = Φ_irr + (C_2 / (C_1 + C_2)) Φ_ext`, `Φ_2 = (C_1 / (C_1 + C_2)) Φ_ext - Φ_irr`
    1. Satisfies exact Faraday fluxoid quantization `Φ_1 + Φ_2 = Φ_ext` identically, and
    2. Decouples the total capacitive kinetic energy `(C_1 / 2) dΦ_1^2 + (C_2 / 2) dΦ_2^2`
       with **zero `dΦ_irr · dΦ_ext` velocity cross-term** into
       `((C_1 + C_2) / 2) dΦ_irr^2 + ((C_1 C_2) / (2 (C_1 + C_2))) dΦ_ext^2`. -/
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
        ((C1 * C2) / (2 * (C1 + C2))) * sq dPhi_ext) := by
  let S : F := C1 + C2
  have hS_pos : (0 : F) < S := add_pos hC1 hC2
  have hS : S ≠ 0 := ne_of_gt hS_pos
  refine ⟨?_, ?_⟩
  · intro Phi_irr Phi_ext
    unfold m113_irrotationalBranch1 m113_irrotationalBranch2
    calc (Phi_irr + (C2 / (C1 + C2)) * Phi_ext) + ((C1 / (C1 + C2)) * Phi_ext - Phi_irr)
      _ = (Phi_irr + (-Phi_irr)) + ((C2 / (C1 + C2)) * Phi_ext + (C1 / (C1 + C2)) * Phi_ext) := by
          rw [sub_eq_add_neg ((C1 / (C1 + C2)) * Phi_ext) Phi_irr,
              add_comm ((C1 / (C1 + C2)) * Phi_ext) (-Phi_irr),
              add_add_add_comm]
      _ = (C2 / (C1 + C2) + C1 / (C1 + C2)) * Phi_ext := by
          rw [add_neg_cancel, zero_add, ← add_mul]
      _ = Phi_ext := by rw [m113_irrotational_weights_sum_one hC1 hC2, one_mul]
  · intro dPhi_irr dPhi_ext
    show (C1 / 2) * sq (m113_irrotationalBranch1 C1 C2 dPhi_irr dPhi_ext) +
           (C2 / 2) * sq (m113_irrotationalBranch2 C1 C2 dPhi_irr dPhi_ext) =
         (S / 2) * sq dPhi_irr + ((C1 * C2) / (2 * S)) * sq dPhi_ext
    have h2S_ne : 2 * S ≠ 0 := mul_ne_zero two_ne_zero hS
    have h_denom_ne : 2 * sq S ≠ 0 := mul_ne_zero two_ne_zero (ne_of_gt (sq_pos_of_ne_zero hS))
    apply eq_of_mul_right_cancel h_denom_ne
    have h_sq_mul : ∀ x y : F, sq x * sq y = sq (x * y) :=
      fun x y => mul_mul_mul_comm x x y y
    have h_b1 : m113_irrotationalBranch1 C1 C2 dPhi_irr dPhi_ext * S =
        dPhi_irr * S + C2 * dPhi_ext := by
      unfold m113_irrotationalBranch1
      show (dPhi_irr + (C2 / S) * dPhi_ext) * S = dPhi_irr * S + C2 * dPhi_ext
      calc (dPhi_irr + (C2 / S) * dPhi_ext) * S
        _ = dPhi_irr * S + ((C2 / S) * S) * dPhi_ext := by
            rw [add_mul, mul_assoc (C2 / S) dPhi_ext S, mul_comm dPhi_ext S,
                ← mul_assoc (C2 / S) S dPhi_ext]
        _ = dPhi_irr * S + C2 * dPhi_ext := by rw [div_mul_cancel C2 hS]
    have h_b2 : m113_irrotationalBranch2 C1 C2 dPhi_irr dPhi_ext * S =
        C1 * dPhi_ext - dPhi_irr * S := by
      unfold m113_irrotationalBranch2
      show ((C1 / S) * dPhi_ext - dPhi_irr) * S = C1 * dPhi_ext - dPhi_irr * S
      calc ((C1 / S) * dPhi_ext - dPhi_irr) * S
        _ = ((C1 / S) * S) * dPhi_ext - dPhi_irr * S := by
            rw [sub_mul, mul_assoc (C1 / S) dPhi_ext S, mul_comm dPhi_ext S,
                ← mul_assoc (C1 / S) S dPhi_ext]
        _ = C1 * dPhi_ext - dPhi_irr * S := by rw [div_mul_cancel C1 hS]
    have h_lhs :
        ((C1 / 2) * sq (m113_irrotationalBranch1 C1 C2 dPhi_irr dPhi_ext) +
         (C2 / 2) * sq (m113_irrotationalBranch2 C1 C2 dPhi_irr dPhi_ext)) * (2 * sq S) =
        C1 * sq (dPhi_irr * S + C2 * dPhi_ext) + C2 * sq (C1 * dPhi_ext - dPhi_irr * S) := by
      calc ((C1 / 2) * sq (m113_irrotationalBranch1 C1 C2 dPhi_irr dPhi_ext) +
            (C2 / 2) * sq (m113_irrotationalBranch2 C1 C2 dPhi_irr dPhi_ext)) * (2 * sq S)
        _ = ((C1 / 2) * 2) * (sq (m113_irrotationalBranch1 C1 C2 dPhi_irr dPhi_ext) * sq S) +
            ((C2 / 2) * 2) * (sq (m113_irrotationalBranch2 C1 C2 dPhi_irr dPhi_ext) * sq S) := by
            rw [add_mul, mul_mul_mul_comm (C1 / 2) _ 2 (sq S),
                mul_mul_mul_comm (C2 / 2) _ 2 (sq S)]
        _ = C1 * sq (dPhi_irr * S + C2 * dPhi_ext) +
            C2 * sq (C1 * dPhi_ext - dPhi_irr * S) := by
            rw [div_mul_cancel C1 two_ne_zero, div_mul_cancel C2 two_ne_zero,
                h_sq_mul, h_sq_mul, h_b1, h_b2]
    have h_rhs1 : ((S / 2) * sq dPhi_irr) * (2 * sq S) = S * sq (dPhi_irr * S) := by
      calc ((S / 2) * sq dPhi_irr) * (2 * sq S)
        _ = ((S / 2) * 2) * (sq dPhi_irr * sq S) := mul_mul_mul_comm (S / 2) (sq dPhi_irr) 2 (sq S)
        _ = S * sq (dPhi_irr * S) := by rw [div_mul_cancel S two_ne_zero, h_sq_mul]
    have h_rhs2 : (((C1 * C2) / (2 * S)) * sq dPhi_ext) * (2 * sq S) =
        (C1 * C2) * (sq dPhi_ext * S) := by
      have h2sq : 2 * sq S = (2 * S) * S := by
        unfold sq
        exact (mul_assoc 2 S S).symm
      calc (((C1 * C2) / (2 * S)) * sq dPhi_ext) * (2 * sq S)
        _ = (((C1 * C2) / (2 * S)) * sq dPhi_ext) * ((2 * S) * S) := by rw [h2sq]
        _ = (((C1 * C2) / (2 * S)) * (2 * S)) * (sq dPhi_ext * S) :=
            mul_mul_mul_comm ((C1 * C2) / (2 * S)) (sq dPhi_ext) (2 * S) S
        _ = (C1 * C2) * (sq dPhi_ext * S) := by rw [div_mul_cancel (C1 * C2) h2S_ne]
    have h_rhs :
        ((S / 2) * sq dPhi_irr + ((C1 * C2) / (2 * S)) * sq dPhi_ext) * (2 * sq S) =
        S * sq (dPhi_irr * S) + (C1 * C2) * (sq dPhi_ext * S) := by
      rw [add_mul, h_rhs1, h_rhs2]
    exact h_lhs.trans
      ((m113_irrotational_polynomial_decoupling_identity C1 C2 (dPhi_irr * S) dPhi_ext).trans
        h_rhs.symm)


/-! ### 113.7 General `M`-Branch Series-Loop Irrotational Gauge Orthogonality -/

/-- Total series elastance `S_inv = ∑_{k < M} (1 / C_k)` around an `M`-branch capacitive loop. -/
def m113_loopSeriesElastance {M : Nat} (C : Fin M → F) : F :=
  finSum M (fun k => 1 / C k)

/-- Inverse-capacitance external-flux distribution weight `w_k = (1 / C_k) / S_inv` on branch `k`. -/
def m113_loopIrrotationalWeight {M : Nat} (C : Fin M → F) (k : Fin M) : F :=
  (1 / C k) / m113_loopSeriesElastance C

/-- Strict positivity of loop series elastance `0 < S_inv` on any non-empty loop with `C_k > 0`. -/
theorem m113_loop_series_elastance_pos {M : Nat}
    (C : Fin M → F) (hC : ∀ k : Fin M, (0 : F) < C k) (k0 : Fin M) :
    (0 : F) < m113_loopSeriesElastance C := by
  unfold m113_loopSeriesElastance
  exact finSum_pos_of_pos_at M (fun k => 1 / C k)
    (fun k => le_of_lt (div_pos OrderedField.zero_lt_one (hC k)))
    k0 (div_pos OrderedField.zero_lt_one (hC k0))

/-- Exact partition of unity `∑_{k < M} w_k = 1` for inverse-capacitance loop flux weights. -/
theorem m113_loop_irrotational_weights_sum_one {M : Nat}
    (C : Fin M → F) (hC : ∀ k : Fin M, (0 : F) < C k) (k0 : Fin M) :
    finSum M (m113_loopIrrotationalWeight C) = 1 := by
  have hS_ne : m113_loopSeriesElastance C ≠ 0 :=
    ne_of_gt (m113_loop_series_elastance_pos C hC k0)
  unfold m113_loopIrrotationalWeight
  calc finSum M (fun k => (1 / C k) / m113_loopSeriesElastance C)
    _ = finSum M (fun k => (1 / C k) * inv (m113_loopSeriesElastance C)) :=
        finSum_congr (fun k => div_eq_mul_inv _ _)
    _ = finSum M (fun k => 1 / C k) * inv (m113_loopSeriesElastance C) :=
        (m113_finSum_mul M _ _).symm
    _ = 1 := mul_inv_cancel hS_ne

/-- **Theorem 113.7 (`invented_m113_general_n_branch_loop_irrotational_gauge_orthogonality`)**:
    Across an arbitrary `M`-branch series-loop with branch capacitances `C_k > 0` (`k : Fin M`),
    distributing external loop flux inversely to capacitance (`w_k = (1 / C_k) / S_inv`) satisfies
    `C_k · w_k = 1 / S_inv` uniformly on every branch, yielding:
    1. `∑_k C_k w_k dΦ_loop = (1 / S_inv) ∑_k dΦ_loop`,
    2. `∑_k C_k (w_k dΦ_ext) δv_k = (dΦ_ext / S_inv) ∑_k δv_k`, and
    3. Exact vanishing `∑_k C_k (w_k dΦ_ext) δv_k = 0` for every zero-sum internal node-potential
       coboundary fluctuation (`∑_k δv_k = 0`). -/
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
      finSum M (fun k => C k * (m113_loopIrrotationalWeight C k * dPhi_ext) * delta_v k) = 0) := by
  have h_cw : ∀ k : Fin M,
      C k * m113_loopIrrotationalWeight C k = 1 / m113_loopSeriesElastance C := by
    intro k
    unfold m113_loopIrrotationalWeight
    calc C k * ((1 / C k) / m113_loopSeriesElastance C)
      _ = (C k * (1 / C k)) * inv (m113_loopSeriesElastance C) := by
          rw [div_eq_mul_inv (1 / C k), ← mul_assoc]
      _ = 1 * inv (m113_loopSeriesElastance C) := by
          rw [mul_div_cancel_left 1 (ne_of_gt (hC k))]
      _ = 1 / m113_loopSeriesElastance C := (div_eq_mul_inv 1 _).symm
  have h_cross : ∀ (dPhi_ext : F) (delta_v : Fin M → F),
      finSum M (fun k => C k * (m113_loopIrrotationalWeight C k * dPhi_ext) * delta_v k) =
        (dPhi_ext / m113_loopSeriesElastance C) * finSum M delta_v := by
    intro dPhi_ext delta_v
    calc finSum M (fun k => C k * (m113_loopIrrotationalWeight C k * dPhi_ext) * delta_v k)
      _ = finSum M (fun k => (dPhi_ext / m113_loopSeriesElastance C) * delta_v k) := by
          apply finSum_congr
          intro k
          have h_coef :
              C k * (m113_loopIrrotationalWeight C k * dPhi_ext) =
                dPhi_ext / m113_loopSeriesElastance C := by
            calc C k * (m113_loopIrrotationalWeight C k * dPhi_ext)
              _ = (C k * m113_loopIrrotationalWeight C k) * dPhi_ext := (mul_assoc _ _ _).symm
              _ = (1 / m113_loopSeriesElastance C) * dPhi_ext := by rw [h_cw k]
              _ = dPhi_ext / m113_loopSeriesElastance C := by
                  rw [div_eq_mul_inv, one_mul, mul_comm, ← div_eq_mul_inv]
          rw [h_coef]
      _ = (dPhi_ext / m113_loopSeriesElastance C) * finSum M delta_v :=
          (mul_finSum M _ _).symm
  refine ⟨?_, h_cross, ?_⟩
  · intro dPhi_loop
    calc finSum M (fun k => C k * m113_loopIrrotationalWeight C k * dPhi_loop)
      _ = finSum M (fun _ => (1 / m113_loopSeriesElastance C) * dPhi_loop) :=
          finSum_congr (fun k => by rw [h_cw k])
      _ = (1 / m113_loopSeriesElastance C) * finSum M (fun _ => dPhi_loop) :=
          (mul_finSum M _ _).symm
  · intro dPhi_ext delta_v h_zero
    rw [h_cross dPhi_ext delta_v, h_zero, mul_zero]


/-! ### 113.8 Symplectic & Canonical Poisson Bracket Invariance under Point Transformations -/

/-- Kronecker delta `δ_{i, j}` over `Fin N` valued in `F`. -/
def m113_kroneckerDelta {N : Nat} (i j : Fin N) : F :=
  if i = j then 1 else 0

/-- Matrix-vector linear coordinate transformation `(A v)_i = ∑_{k < N} A_{i, k} v_k`. -/
def m113_matVec {N : Nat} (A : Fin N → Fin N → F) (v : Fin N → F) (i : Fin N) : F :=
  finSum N (fun k => A i k * v k)

/-- Canonical phase-space symplectic / Poisson bilinear form `{f, g} = ⟨u_Φ, v_Q⟩ - ⟨u_Q, v_Φ⟩`. -/
def m113_symplecticPoissonBracket {N : Nat}
    (u_Phi u_Q v_Phi v_Q : Fin N → F) : F :=
  dot u_Phi v_Q - dot u_Q v_Phi

/-- Kronecker delta finite-sum collapse `∑_{m < N} δ_{k, m} g(m) = g(k)`. -/
theorem m113_kronecker_finSum_collapse {N : Nat} (k : Fin N) (g : Fin N → F) :
    finSum N (fun m => m113_kroneckerDelta k m * g m) = g k := by
  unfold m113_kroneckerDelta
  calc finSum N (fun m => (if k = m then (1 : F) else 0) * g m)
    _ = finSum N (fun m => if k = m then g m else 0) := by
        apply finSum_congr
        intro m
        cases (inferInstance : Decidable (k = m)) with
        | isTrue h => rw [if_pos h, if_pos h, one_mul]
        | isFalse h => rw [if_neg h, if_neg h, zero_mul]
    _ = g k := finSum_ite_eq N k g

/-- **Theorem 113.8 (`invented_m113_canonical_poisson_bracket_symplectic_invariance_under_invertible_point_transform`)**:
    Under any linear invertible node-to-mode coordinate transformation `Φ' = A Φ` accompanied by
    the contragredient charge transformation `Q' = B Q` (`B = (A^T)⁻¹`, so `A B^T = I` and
    `B^T A = I`), the fundamental mode-to-mode canonical Poisson/commutator brackets
    `{Φ'_i, Q'_j} = δ_{ij}`, `{Φ'_i, Φ'_j} = 0`, `{Q'_i, Q'_j} = 0`, the Liouville canonical
    one-form `Q' · dΦ' = Q · dΦ`, and the full symplectic two-form are 100% invariant. -/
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
      m113_symplecticPoissonBracket dPhi1 dQ1 dPhi2 dQ2) := by
  have h_liouville : ∀ Q dPhi : Fin N → F,
      dot (m113_matVec B Q) (m113_matVec A dPhi) = dot Q dPhi := by
    intro Q dPhi
    unfold dot m113_matVec
    calc finSum N (fun i =>
            finSum N (fun k => B i k * Q k) * finSum N (fun m => A i m * dPhi m))
      _ = finSum N (fun i =>
            finSum N (fun k =>
              (B i k * Q k) * finSum N (fun m => A i m * dPhi m))) :=
          finSum_congr (fun i => m113_finSum_mul N _ _)
      _ = finSum N (fun k =>
            finSum N (fun i =>
              (B i k * Q k) * finSum N (fun m => A i m * dPhi m))) :=
          finSum_comm N N _
      _ = finSum N (fun k =>
            finSum N (fun i =>
              finSum N (fun m => (B i k * Q k) * (A i m * dPhi m)))) :=
          finSum_congr (fun k => finSum_congr (fun i => mul_finSum N _ _))
      _ = finSum N (fun k =>
            finSum N (fun m =>
              finSum N (fun i => (B i k * A i m) * (Q k * dPhi m)))) := by
          apply finSum_congr
          intro k
          calc finSum N (fun i => finSum N (fun m => (B i k * Q k) * (A i m * dPhi m)))
            _ = finSum N (fun m => finSum N (fun i => (B i k * Q k) * (A i m * dPhi m))) :=
                finSum_comm N N _
            _ = finSum N (fun m => finSum N (fun i => (B i k * A i m) * (Q k * dPhi m))) :=
                finSum_congr (fun m => finSum_congr (fun i =>
                  mul_mul_mul_comm (B i k) (Q k) (A i m) (dPhi m)))
      _ = finSum N (fun k =>
            finSum N (fun m =>
              m113_kroneckerDelta k m * (Q k * dPhi m))) := by
          apply finSum_congr
          intro k
          apply finSum_congr
          intro m
          rw [← m113_finSum_mul N (fun i => B i k * A i m) (Q k * dPhi m), h_BTA k m]
      _ = finSum N (fun k => Q k * dPhi k) :=
          finSum_congr (fun k => m113_kronecker_finSum_collapse k (fun m => Q k * dPhi m))
  refine ⟨?_, ?_, ?_, h_liouville, ?_⟩
  · intro i j
    unfold m113_symplecticPoissonBracket
    rw [dot_zero_right (fun _ => (0 : F)) (fun _ => (0 : F)) (fun _ => rfl), sub_zero]
    exact h_ABT i j
  · intro i j
    unfold m113_symplecticPoissonBracket
    rw [dot_zero_right (fun k => A i k) (fun _ => (0 : F)) (fun _ => rfl),
        m113_dot_comm (fun _ => (0 : F)) (fun k => A j k),
        dot_zero_right (fun k => A j k) (fun _ => (0 : F)) (fun _ => rfl),
        sub_self]
  · intro i j
    unfold m113_symplecticPoissonBracket
    rw [m113_dot_comm (fun _ => (0 : F)) (fun k => B j k),
        dot_zero_right (fun k => B j k) (fun _ => (0 : F)) (fun _ => rfl),
        dot_zero_right (fun k => B i k) (fun _ => (0 : F)) (fun _ => rfl),
        sub_self]
  · intro dPhi1 dQ1 dPhi2 dQ2
    unfold m113_symplecticPoissonBracket
    rw [m113_dot_comm (m113_matVec A dPhi1) (m113_matVec B dQ2),
        h_liouville dQ2 dPhi1, m113_dot_comm dQ2 dPhi1,
        h_liouville dQ1 dPhi2]


/-! ### 113.9 Inductive Cutset Zero-Mode & Free Superconducting Island Charge Conservation -/

/-- Standard basis vector `e_{v0}` along spanning-tree / island node `v0 : Fin T_dim`. -/
def m113_basisVec {T_dim : Nat} (v0 : Fin T_dim) (v : Fin T_dim) : F :=
  if v0 = v then 1 else 0

/-- Coordinate flux translation `Φ + c · e_{v0}` shifting only superconducting island `v0`. -/
def m113_shiftIsland {T_dim : Nat}
    (Phi : Fin T_dim → F) (v0 : Fin T_dim) (c : F) (v : Fin T_dim) : F :=
  Phi v + c * m113_basisVec v0 v

/-- Vanishing of `c · g + k · c^2 = 0` for all `c : F` forces both `g = 0` and `k = 0`
    (proved constructively by testing `c = 1` and `c = -1`, zero calculus required). -/
theorem m113_quadratic_shift_vanish_forces_zero_gradient {g k : F}
    (h_all : ∀ c : F, c * g + k * sq c = 0) :
    g = 0 ∧ k = 0 := by
  have h_pos1 : g + k = 0 := by
    have h1 := h_all 1
    unfold sq at h1
    rw [one_mul, one_mul, mul_one] at h1
    exact h1
  have h_neg1 : (-g) + k = 0 := by
    have hm1 := h_all (-1)
    unfold sq at hm1
    rw [neg_mul_neg 1 1, one_mul, mul_one, neg_mul, one_mul] at hm1
    exact hm1
  have hk_eq_g : k = g := by
    have h := eq_neg_of_add_eq_zero h_neg1
    rw [neg_neg] at h
    exact h
  have hg2 : g * 2 = 0 := by
    rw [hk_eq_g] at h_pos1
    calc g * 2
      _ = 2 * g := mul_comm g 2
      _ = g + g := m113_two_mul g
      _ = 0 := h_pos1
  have hg0 : g = 0 := by
    apply eq_of_mul_right_cancel two_ne_zero
    rw [hg2, zero_mul]
  refine ⟨hg0, ?_⟩
  rw [hk_eq_g, hg0]

/-- **Theorem 113.9 (`invented_m113_inductive_cutset_zero_mode_free_island_conservation`)**:
    When a superconducting island `v_0` has zero inductive path to the rest of the graph
    (`∀ Φ c, U_ind(Φ + c · e_{v0}) = U_ind(Φ)`):
    1. Every finite-difference restoring force `(U_ind(Φ + h e_{v0}) - U_ind(Φ)) / h` vanishes,
    2. For any quadratic inductive energy `U_ind(Φ) = (1/2) ⟨Φ, L_inv Φ⟩` with symmetric linear
       susceptibility `L_inv`, the inductive restoring current `(L_inv Φ)_{v0} = 0` vanishes
       identically across all states `Φ`,
    3. The canonical Poisson bracket `{Q_{v0}, H}` vanishes whenever `(∂U / ∂Φ)_{v0} = 0`, and
    4. Along any multi-step Hamiltonian trajectory `Q_{n+1, v0} - Q_{n, v0} = - dt_n · (∂U / ∂Φ)_{n, v0}`
       initialized at quantized Cooper-pair charge `Q_{0, v0} = (2 e) n_0`, `Q_{K, v0} = (2 e) n_0`
       remains an exact conserved quantum number for all steps `K : Nat`. -/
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
      ∀ K : Nat, Q_traj K v0 = (2 * e_charge) * n0_pairs) := by
  have h_dot_add_right : ∀ u v w : Fin T_dim → F,
      dot u (fun k => v k + w k) = dot u v + dot u w := by
    intro u v w
    rw [m113_dot_comm u, m113_dot_add_left, m113_dot_comm v u, m113_dot_comm w u]
  have h_dot_smul_left : ∀ (c : F) (u w : Fin T_dim → F),
      dot (fun k => c * u k) w = c * dot u w := by
    intro c u w
    unfold dot
    calc finSum T_dim (fun k => (c * u k) * w k)
      _ = finSum T_dim (fun k => c * (u k * w k)) :=
          finSum_congr (fun k => mul_assoc c (u k) (w k))
      _ = c * finSum T_dim (fun k => u k * w k) := (mul_finSum T_dim c _).symm
  have h_dot_basis : ∀ w : Fin T_dim → F, dot (m113_basisVec v0) w = w v0 := by
    intro w
    unfold dot m113_basisVec
    calc finSum T_dim (fun v => (if v0 = v then (1 : F) else 0) * w v)
      _ = finSum T_dim (fun v => if v0 = v then w v else 0) := by
          apply finSum_congr
          intro v
          cases (inferInstance : Decidable (v0 = v)) with
          | isTrue h => rw [if_pos h, if_pos h, one_mul]
          | isFalse h => rw [if_neg h, if_neg h, zero_mul]
      _ = w v0 := finSum_ite_eq T_dim v0 w
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Phi h
    rw [h_free Phi h, sub_self, div_eq_mul_inv, zero_mul]
  · intro L_inv h_sym h_lin h_U_def Phi
    have h_quad_zero : ∀ c : F,
        c * (2 * L_inv Phi v0) + L_inv (m113_basisVec v0) v0 * sq c = 0 := by
      intro c
      have h_eq := h_free Phi c
      rw [h_U_def (m113_shiftIsland Phi v0 c), h_U_def Phi] at h_eq
      have h_dot_eq :
          dot (m113_shiftIsland Phi v0 c) (L_inv (m113_shiftIsland Phi v0 c)) =
          dot Phi (L_inv Phi) := by
        calc dot (m113_shiftIsland Phi v0 c) (L_inv (m113_shiftIsland Phi v0 c))
          _ = (2 * (1 / 2)) *
                dot (m113_shiftIsland Phi v0 c) (L_inv (m113_shiftIsland Phi v0 c)) := by
              rw [mul_div_cancel_left 1 two_ne_zero, one_mul]
          _ = 2 * ((1 / 2) *
                dot (m113_shiftIsland Phi v0 c) (L_inv (m113_shiftIsland Phi v0 c))) :=
              mul_assoc 2 (1 / 2) _
          _ = 2 * ((1 / 2) * dot Phi (L_inv Phi)) := by rw [h_eq]
          _ = (2 * (1 / 2)) * dot Phi (L_inv Phi) := (mul_assoc 2 (1 / 2) _).symm
          _ = dot Phi (L_inv Phi) := by rw [mul_div_cancel_left 1 two_ne_zero, one_mul]
      have h_expand :
          dot (m113_shiftIsland Phi v0 c) (L_inv (m113_shiftIsland Phi v0 c)) =
          dot Phi (L_inv Phi) + (c * (2 * L_inv Phi v0) + L_inv (m113_basisVec v0) v0 * sq c) := by
        rw [h_lin Phi c]
        unfold m113_shiftIsland
        rw [m113_dot_add_left, h_dot_add_right, h_dot_add_right]
        have h_t1 :
            dot Phi (fun v => c * L_inv (m113_basisVec v0) v) = c * L_inv Phi v0 := by
          rw [m113_dot_comm Phi, h_dot_smul_left c, m113_dot_comm _ Phi,
              h_sym Phi (m113_basisVec v0), m113_dot_comm (L_inv Phi) (m113_basisVec v0),
              h_dot_basis (L_inv Phi)]
        have h_t2 :
            dot (fun v => c * m113_basisVec v0 v) (L_inv Phi) = c * L_inv Phi v0 := by
          rw [h_dot_smul_left c, h_dot_basis (L_inv Phi)]
        have h_t3 :
            dot (fun v => c * m113_basisVec v0 v)
                (fun v => c * L_inv (m113_basisVec v0) v) =
            L_inv (m113_basisVec v0) v0 * sq c := by
          rw [h_dot_smul_left c, m113_dot_comm (m113_basisVec v0),
              h_dot_smul_left c, m113_dot_comm _ (m113_basisVec v0),
              h_dot_basis (L_inv (m113_basisVec v0)),
              ← mul_assoc c c _, mul_comm (c * c)]
          rfl
        rw [h_t1, h_t2, h_t3, add_assoc (dot Phi (L_inv Phi)),
            ← add_assoc (c * L_inv Phi v0) (c * L_inv Phi v0),
            ← mul_add c (L_inv Phi v0) (L_inv Phi v0),
            ← m113_two_mul (L_inv Phi v0)]
      apply add_left_cancel (a := dot Phi (L_inv Phi))
      rw [← h_expand, h_dot_eq, add_zero]
    have h2z : (L_inv Phi v0) * 2 = 0 := by
      rw [mul_comm (L_inv Phi v0) 2]
      exact (m113_quadratic_shift_vanish_forces_zero_gradient h_quad_zero).1
    apply eq_of_mul_right_cancel two_ne_zero
    rw [h2z, zero_mul]
  · intro grad_U_Phi grad_T_Q h_grad0
    unfold m113_symplecticPoissonBracket
    rw [m113_dot_comm (fun _ => (0 : F)) grad_T_Q,
        dot_zero_right grad_T_Q (fun _ => (0 : F)) (fun _ => rfl),
        h_dot_basis grad_U_Phi, h_grad0, sub_self]
  · intro Q_traj force_traj dt e_charge n0_pairs h_init h_f0 h_step K
    induction K with
    | zero => exact h_init
    | succ n ih =>
      have hs := h_step n
      rw [h_f0 n, mul_zero, neg_zero] at hs
      rw [sub_eq_zero_iff.mp hs, ih]


/-! ### 113.10 Transformer-Coupled Multi-Port Mutual-Inductance Schur Inversion -/

/-- Magnetic determinant `det_L = L_1 L_2 - M^2` of a 2-port mutually coupled inductor. -/
def m113_mutualInductanceDet (L1 L2 M : F) : F :=
  L1 * L2 - sq M

/-- 2-port inverse-inductance magnetic potential energy
    `U_mag(Φ_1, Φ_2) = (1 / (2 det_L)) (L_2 Φ_1^2 - 2 M Φ_1 Φ_2 + L_1 Φ_2^2)`. -/
def m113_mutualInductanceEnergy (L1 L2 M Phi1 Phi2 : F) : F :=
  (1 / (2 * m113_mutualInductanceDet L1 L2 M)) *
    (L2 * sq Phi1 - 2 * M * Phi1 * Phi2 + L1 * sq Phi2)

/-- Schur completion-of-the-square identity for the 2-port magnetic quadratic form:
    `L_1 (L_2 Φ_1^2 - 2 M Φ_1 Φ_2 + L_1 Φ_2^2) = (L_1 L_2 - M^2) Φ_1^2 + (L_1 Φ_2 - M Φ_1)^2`. -/
theorem m113_mutual_inductance_schur_square_identity (L1 L2 M Phi1 Phi2 : F) :
    L1 * (L2 * sq Phi1 - 2 * M * Phi1 * Phi2 + L1 * sq Phi2) =
      m113_mutualInductanceDet L1 L2 M * sq Phi1 + sq (L1 * Phi2 - M * Phi1) := by
  unfold m113_mutualInductanceDet
  rw [m113_sq_sub (L1 * Phi2) (M * Phi1)]
  have h_sq1 : sq (L1 * Phi2) = L1 * (L1 * sq Phi2) := by
    unfold sq
    calc (L1 * Phi2) * (L1 * Phi2)
      _ = (L1 * L1) * (Phi2 * Phi2) := mul_mul_mul_comm L1 Phi2 L1 Phi2
      _ = L1 * (L1 * (Phi2 * Phi2)) := mul_assoc L1 L1 _
  have h_sq2 : sq (M * Phi1) = sq M * sq Phi1 :=
    mul_mul_mul_comm M Phi1 M Phi1
  have h_cross : 2 * ((L1 * Phi2) * (M * Phi1)) = L1 * (2 * M * Phi1 * Phi2) := by
    calc 2 * ((L1 * Phi2) * (M * Phi1))
      _ = 2 * ((L1 * M) * (Phi2 * Phi1)) := by rw [mul_mul_mul_comm L1 Phi2 M Phi1]
      _ = (2 * (L1 * M)) * (Phi1 * Phi2) := by
          rw [mul_comm Phi2 Phi1, ← mul_assoc 2 (L1 * M) (Phi1 * Phi2)]
      _ = (L1 * (2 * M)) * (Phi1 * Phi2) := by
          rw [← mul_assoc 2 L1 M, mul_comm 2 L1, mul_assoc L1 2 M]
      _ = L1 * ((2 * M) * (Phi1 * Phi2)) := mul_assoc L1 (2 * M) _
      _ = L1 * (2 * M * Phi1 * Phi2) := by rw [← mul_assoc (2 * M) Phi1 Phi2]
  rw [h_sq1, h_sq2, h_cross, mul_add L1, mul_sub L1, ← mul_assoc L1 L2 (sq Phi1), sub_mul]
  apply Eq.symm
  calc (L1 * L2 * sq Phi1 - sq M * sq Phi1) +
        ((L1 * (L1 * sq Phi2) - L1 * (2 * M * Phi1 * Phi2)) + sq M * sq Phi1)
    _ = ((L1 * L2 * sq Phi1 - sq M * sq Phi1) + sq M * sq Phi1) +
        (L1 * (L1 * sq Phi2) - L1 * (2 * M * Phi1 * Phi2)) := by
        rw [add_comm (L1 * (L1 * sq Phi2) - L1 * (2 * M * Phi1 * Phi2)) (sq M * sq Phi1),
            ← add_assoc]
    _ = L1 * L2 * sq Phi1 + (L1 * (L1 * sq Phi2) - L1 * (2 * M * Phi1 * Phi2)) := by
        rw [sub_add_cancel]
    _ = (L1 * L2 * sq Phi1 - L1 * (2 * M * Phi1 * Phi2)) + L1 * (L1 * sq Phi2) := by
        rw [sub_eq_add_neg (L1 * (L1 * sq Phi2)),
            add_comm (L1 * (L1 * sq Phi2)),
            ← add_assoc (L1 * L2 * sq Phi1),
            ← sub_eq_add_neg]

/-- **Theorem 113.10 (`invented_m113_transformer_coupled_multiport_mutual_inductance_schur_inversion`)**:
    For a 2-port mutually coupled inductor matrix `[[L_1, M], [M, L_2]]` with strict magnetic
    passivity `0 < L_1` and `0 < det_L = L_1 L_2 - M^2`:
    1. Its inverse inductive susceptibility matrix `(1 / det_L) [[L_2, -M], [-M, L_1]]` satisfies
       exact 2×2 matrix inversion (`L · Γ = I_2`), and
    2. Magnetic potential energy `(1 / (2 det_L)) (L_2 Φ_1^2 - 2 M Φ_1 Φ_2 + L_1 Φ_2^2)` is
       strictly positive-definite (`> 0`) for every `(Φ_1, Φ_2) ≠ (0, 0)` (zero `Classical.choice`). -/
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
      (0 : F) < m113_mutualInductanceEnergy L1 L2 M Phi1 Phi2) := by
  let det_L := m113_mutualInductanceDet L1 L2 M
  have hdet_ne : det_L ≠ 0 := ne_of_gt hdet
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · calc L1 * ((1 / det_L) * L2) + M * ((1 / det_L) * (-M))
      _ = (1 / det_L) * (L1 * L2) + (1 / det_L) * (M * (-M)) := by
          rw [← mul_assoc L1 (1 / det_L) L2, mul_comm L1 (1 / det_L), mul_assoc (1 / det_L) L1 L2,
              ← mul_assoc M (1 / det_L) (-M), mul_comm M (1 / det_L), mul_assoc (1 / det_L) M (-M)]
      _ = (1 / det_L) * (L1 * L2 - sq M) := by
          unfold sq
          rw [← mul_add (1 / det_L), mul_neg M M, ← sub_eq_add_neg]
      _ = (1 / det_L) * det_L := rfl
      _ = 1 := div_mul_cancel 1 hdet_ne
  · calc L1 * ((1 / det_L) * (-M)) + M * ((1 / det_L) * L1)
      _ = (1 / det_L) * (-(L1 * M)) + (1 / det_L) * (L1 * M) := by
          rw [← mul_assoc L1 (1 / det_L) (-M), mul_comm L1 (1 / det_L), mul_assoc (1 / det_L) L1 (-M),
              mul_neg L1 M,
              ← mul_assoc M (1 / det_L) L1, mul_comm M (1 / det_L), mul_assoc (1 / det_L) M L1,
              mul_comm M L1]
      _ = (1 / det_L) * 0 := by rw [← mul_add (1 / det_L), neg_add_cancel]
      _ = 0 := mul_zero _
  · calc M * ((1 / det_L) * L2) + L2 * ((1 / det_L) * (-M))
      _ = (1 / det_L) * (M * L2) + (1 / det_L) * (-(M * L2)) := by
          rw [← mul_assoc M (1 / det_L) L2, mul_comm M (1 / det_L), mul_assoc (1 / det_L) M L2,
              ← mul_assoc L2 (1 / det_L) (-M), mul_comm L2 (1 / det_L), mul_assoc (1 / det_L) L2 (-M),
              mul_neg L2 M, mul_comm L2 M]
      _ = (1 / det_L) * 0 := by rw [← mul_add (1 / det_L), add_neg_cancel]
      _ = 0 := mul_zero _
  · calc M * ((1 / det_L) * (-M)) + L2 * ((1 / det_L) * L1)
      _ = (1 / det_L) * (-(sq M)) + (1 / det_L) * (L1 * L2) := by
          unfold sq
          rw [← mul_assoc M (1 / det_L) (-M), mul_comm M (1 / det_L), mul_assoc (1 / det_L) M (-M),
              mul_neg M M,
              ← mul_assoc L2 (1 / det_L) L1, mul_comm L2 (1 / det_L), mul_assoc (1 / det_L) L2 L1,
              mul_comm L2 L1]
      _ = (1 / det_L) * det_L := by
          rw [← mul_add (1 / det_L), add_comm (-(sq M)) (L1 * L2), ← sub_eq_add_neg]
          rfl
      _ = 1 := div_mul_cancel 1 hdet_ne
  · intro Phi1 Phi2 h_pair_ne
    unfold m113_mutualInductanceEnergy
    let Q := L2 * sq Phi1 - 2 * M * Phi1 * Phi2 + L1 * sq Phi2
    have hL1_Q_pos : (0 : F) < L1 * Q := by
      rw [m113_mutual_inductance_schur_square_identity L1 L2 M Phi1 Phi2]
      cases OrderedField.lt_trichotomy Phi1 0 with
      | inl hlt1 =>
        have h1_ne : Phi1 ≠ 0 := fun h => OrderedField.lt_irrefl 0 (h ▸ hlt1)
        exact add_pos_of_pos_of_nonneg
          (OrderedField.mul_pos hdet (sq_pos_of_ne_zero h1_ne)) (sq_nonneg _)
      | inr hrest1 =>
        cases hrest1 with
        | inr hgt1 =>
          exact add_pos_of_pos_of_nonneg
            (OrderedField.mul_pos hdet (sq_pos_of_ne_zero (ne_of_gt hgt1))) (sq_nonneg _)
        | inl hPhi1_0 =>
          have h2_ne : Phi2 ≠ 0 := by
            intro hPhi2_0
            apply h_pair_ne
            rw [hPhi1_0, hPhi2_0]
          have h_rem_ne : L1 * Phi2 - M * Phi1 ≠ 0 := by
            rw [hPhi1_0, mul_zero, sub_zero]
            exact mul_ne_zero (ne_of_gt hL1) h2_ne
          exact add_pos_of_nonneg_of_pos
            (mul_nonneg (le_of_lt hdet) (sq_nonneg Phi1))
            (sq_pos_of_ne_zero h_rem_ne)
    have hQ_pos : (0 : F) < Q := by
      have hm := OrderedField.mul_pos (inv_pos hL1) hL1_Q_pos
      rw [← mul_assoc (inv L1) L1 Q, inv_mul_cancel (ne_of_gt hL1), one_mul] at hm
      exact hm
    have h_pref_pos : (0 : F) < 1 / (2 * det_L) :=
      div_pos OrderedField.zero_lt_one (OrderedField.mul_pos two_pos hdet)
    exact OrderedField.mul_pos h_pref_pos hQ_pos


/-! ### 113.11 Multi-Port Symplectic Implicit-Midpoint Discrete Poisson Energy Conservation -/

/-- Implicit-midpoint state average `(x_1 + x_0) / 2`. -/
def m113_midpoint (x1 x0 : F) : F :=
  (x1 + x0) / 2

/-- Total multi-port `N`-mode electromagnetic Hamiltonian energy
    `H_N(v, φ) = ∑_{k < N} (C_k v_k^2 + L_inv_k φ_k^2) / 2`. -/
def m113_multiModeHamiltonianEnergy {N : Nat}
    (C L_inv v phi : Fin N → F) : F :=
  finSum N (fun k => (C k * sq (v k) + L_inv k * sq (phi k)) / 2)

/-- Single-mode exact electromagnetic energy conservation under implicit-midpoint discretization
    `C_k (v_1 - v_0) = - dt L_inv_k φ_mid` and `φ_1 - φ_0 = dt v_mid`. -/
theorem m113_single_mode_midpoint_energy_conservation
    {C_k L_inv_k v0 v1 phi0 phi1 dt : F}
    (h_v : C_k * (v1 - v0) = -dt * L_inv_k * m113_midpoint phi1 phi0)
    (h_phi : phi1 - phi0 = dt * m113_midpoint v1 v0) :
    (C_k * sq v1 + L_inv_k * sq phi1) / 2 -
      (C_k * sq v0 + L_inv_k * sq phi0) / 2 = 0 := by
  have h_split : ∀ a b : F, (a + b) / 2 = a / 2 + b / 2 := by
    intro a b
    apply eq_of_mul_right_cancel two_ne_zero
    rw [div_mul_cancel (a + b) two_ne_zero, add_mul,
        div_mul_cancel a two_ne_zero, div_mul_cancel b two_ne_zero]
  rw [h_split, h_split, ← sub_add_sub_comm,
      midpoint_quadratic_diff C_k v1 v0, midpoint_quadratic_diff L_inv_k phi1 phi0]
  show C_k * (v1 - v0) * m113_midpoint v1 v0 +
         L_inv_k * (phi1 - phi0) * m113_midpoint phi1 phi0 = 0
  rw [h_v, h_phi]
  let vm := m113_midpoint v1 v0
  let pm := m113_midpoint phi1 phi0
  calc ((-dt) * L_inv_k * pm) * vm + L_inv_k * (dt * vm) * pm
    _ = -(((dt * L_inv_k) * pm) * vm) + ((dt * L_inv_k) * pm) * vm := by
        rw [neg_mul dt L_inv_k, neg_mul (dt * L_inv_k) pm, neg_mul ((dt * L_inv_k) * pm) vm]
        have h_comm : L_inv_k * (dt * vm) * pm = ((dt * L_inv_k) * pm) * vm := by
          calc (L_inv_k * (dt * vm)) * pm
            _ = ((dt * L_inv_k) * vm) * pm := by
                rw [← mul_assoc L_inv_k dt vm, mul_comm L_inv_k dt]
            _ = (dt * L_inv_k) * (vm * pm) := mul_assoc (dt * L_inv_k) vm pm
            _ = (dt * L_inv_k) * (pm * vm) := by rw [mul_comm vm pm]
            _ = ((dt * L_inv_k) * pm) * vm := (mul_assoc (dt * L_inv_k) pm vm).symm
        rw [h_comm]
    _ = 0 := neg_add_cancel _

/-- Exact discrete symplectic two-form preservation
    `C_k (δv^{(1)}_1 δφ^{(2)}_1 - δv^{(2)}_1 δφ^{(1)}_1) = C_k (δv^{(1)}_0 δφ^{(2)}_0 - δv^{(2)}_0 δφ^{(1)}_0)`
    under the implicit-midpoint variational integrator (proved via `bilinear_midpoint_diff`). -/
theorem m113_implicit_midpoint_symplectic_two_form_conservation
    {C_k L_inv_k dt dv0 dv1 dphi0 dphi1 dw0 dw1 dpsi0 dpsi1 : F}
    (h_dv : C_k * (dv1 - dv0) = -dt * L_inv_k * m113_midpoint dphi1 dphi0)
    (h_dphi : dphi1 - dphi0 = dt * m113_midpoint dv1 dv0)
    (h_dw : C_k * (dw1 - dw0) = -dt * L_inv_k * m113_midpoint dpsi1 dpsi0)
    (h_dpsi : dpsi1 - dpsi0 = dt * m113_midpoint dw1 dw0) :
    C_k * (dv1 * dpsi1 - dw1 * dphi1) = C_k * (dv0 * dpsi0 - dw0 * dphi0) := by
  have h_sub4 : ∀ a b c d : F, (a - b) - (c - d) = (a - c) - (b - d) := by
    intro a b c d
    calc (a - b) - (c - d)
      _ = (a + (-b)) + ((-c) + d) := by
          rw [sub_eq_add_neg (a - b), neg_sub c d, sub_eq_add_neg a b,
              sub_eq_add_neg d c, add_comm d (-c)]
      _ = (a + (-c)) + (d + (-b)) := by
          rw [add_add_add_comm a (-b) (-c) d, add_comm (-b) d]
      _ = (a - c) - (b - d) := by
          rw [← sub_eq_add_neg a c, ← sub_eq_add_neg d b, ← neg_sub b d, ← sub_eq_add_neg]
  apply sub_eq_zero_iff.mp
  calc C_k * (dv1 * dpsi1 - dw1 * dphi1) - C_k * (dv0 * dpsi0 - dw0 * dphi0)
    _ = C_k * ((dv1 * dpsi1 - dv0 * dpsi0) - (dw1 * dphi1 - dw0 * dphi0)) := by
        rw [← mul_sub C_k, h_sub4]
    _ = C_k * (m113_midpoint dv1 dv0 * (dpsi1 - dpsi0) +
               (dv1 - dv0) * m113_midpoint dpsi1 dpsi0) -
        C_k * (m113_midpoint dw1 dw0 * (dphi1 - dphi0) +
               (dw1 - dw0) * m113_midpoint dphi1 dphi0) := by
        rw [bilinear_midpoint_diff dv0 dv1 dpsi0 dpsi1,
            bilinear_midpoint_diff dw0 dw1 dphi0 dphi1]
        unfold m113_midpoint
        exact mul_sub C_k _ _
    _ = (C_k * (m113_midpoint dv1 dv0 * (dt * m113_midpoint dw1 dw0)) +
         ((-dt * L_inv_k * m113_midpoint dphi1 dphi0) * m113_midpoint dpsi1 dpsi0)) -
        (C_k * (m113_midpoint dw1 dw0 * (dt * m113_midpoint dv1 dv0)) +
         ((-dt * L_inv_k * m113_midpoint dpsi1 dpsi0) * m113_midpoint dphi1 dphi0)) := by
        rw [mul_add C_k, mul_add C_k,
            ← mul_assoc C_k (dv1 - dv0), ← mul_assoc C_k (dw1 - dw0),
            h_dv, h_dphi, h_dw, h_dpsi]
    _ = 0 := by
        have h_t1 :
            m113_midpoint dv1 dv0 * (dt * m113_midpoint dw1 dw0) =
            m113_midpoint dw1 dw0 * (dt * m113_midpoint dv1 dv0) := by
          rw [← mul_assoc, mul_comm (m113_midpoint dv1 dv0) dt,
              mul_assoc dt (m113_midpoint dv1 dv0) (m113_midpoint dw1 dw0),
              mul_comm (m113_midpoint dv1 dv0) (m113_midpoint dw1 dw0),
              ← mul_assoc dt (m113_midpoint dw1 dw0) (m113_midpoint dv1 dv0),
              mul_comm dt (m113_midpoint dw1 dw0), mul_assoc]
        have h_t2 :
            (-dt * L_inv_k * m113_midpoint dphi1 dphi0) * m113_midpoint dpsi1 dpsi0 =
            (-dt * L_inv_k * m113_midpoint dpsi1 dpsi0) * m113_midpoint dphi1 dphi0 := by
          rw [mul_assoc (-dt * L_inv_k),
              mul_comm (m113_midpoint dphi1 dphi0) (m113_midpoint dpsi1 dpsi0),
              ← mul_assoc (-dt * L_inv_k)]
        rw [h_t1, h_t2, sub_self]

/-- **Theorem 113.11 (`invented_m113_symplectic_implicit_midpoint_discrete_poisson_energy_conservation`)**:
    Discretizing Hamilton's multi-port circuit equations via the symplectic implicit-midpoint rule
    `C_k (v_{n+1, k} - v_{n, k}) = - dt L_inv_k φ_mid_k` and `φ_{n+1, k} - φ_{n, k} = dt v_mid_k`
    across `N` canonical modes conserves the total multi-port electromagnetic Hamiltonian energy
    `∑_{k < N} (C_k v_k^2 + L_inv_k φ_k^2) / 2` **identically** at every single timestep `dt`
    and across arbitrary `K`-step variable-timestep (`dt_n`) trajectories. -/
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
          m113_multiModeHamiltonianEnergy C L_inv (v_traj 0) (phi_traj 0)) := by
  have h_one_step :
      ∀ (v0 v1 phi0 phi1 : Fin N → F) (dt : F),
        (∀ k : Fin N,
          C k * (v1 k - v0 k) = -dt * L_inv k * m113_midpoint (phi1 k) (phi0 k)) →
        (∀ k : Fin N,
          phi1 k - phi0 k = dt * m113_midpoint (v1 k) (v0 k)) →
        m113_multiModeHamiltonianEnergy C L_inv v1 phi1 =
          m113_multiModeHamiltonianEnergy C L_inv v0 phi0 := by
    intro v0 v1 phi0 phi1 dt hv hphi
    apply sub_eq_zero_iff.mp
    unfold m113_multiModeHamiltonianEnergy
    calc finSum N (fun k => (C k * sq (v1 k) + L_inv k * sq (phi1 k)) / 2) -
           finSum N (fun k => (C k * sq (v0 k) + L_inv k * sq (phi0 k)) / 2)
      _ = finSum N (fun k =>
            (C k * sq (v1 k) + L_inv k * sq (phi1 k)) / 2 -
            (C k * sq (v0 k) + L_inv k * sq (phi0 k)) / 2) :=
          (finSum_sub N _ _).symm
      _ = finSum N (fun _ => (0 : F)) :=
          finSum_congr (fun k =>
            m113_single_mode_midpoint_energy_conservation (hv k) (hphi k))
      _ = 0 := finSum_zero N
  refine ⟨h_one_step, ?_⟩
  intro v_traj phi_traj dt_seq hv_seq hphi_seq K
  induction K with
  | zero => rfl
  | succ n ih =>
    rw [h_one_step (v_traj n) (v_traj (n + 1)) (phi_traj n) (phi_traj (n + 1)) (dt_seq n)
          (hv_seq n) (hphi_seq n), ih]


/-! ### 113.12 Constructive Rational Witness across Arbitrary `OrderedField F` -/

/-- **Theorem 113.12 (`invented_m113_concrete_spanning_tree_and_irrotational_flux_gauge_rational_witness`)**:
    Constructive rational witness over **any** `OrderedField F` simultaneously verifying:
    1. Cutset capacitance positive-definiteness (`0 < ⟨dΦ, C_cut dΦ⟩`) on a 3-node bridged triangle
       graph (`T_dim = 2` unit-capacitance spanning-tree edges, `C_dim = 1` unit-capacitance chord
       with `F_loop = [[1, 1]]`),
    2. Exact You–Sauls–Koch irrotational flux-gauge weight partition (`w_1 = 3 / 4`, `w_2 = 1 / 4`,
       `w_1 + w_2 = 1`) and exact cross-term cancellation at asymmetric capacitances `C_1 = 1, C_2 = 3`:
       `(1 / 2) (dΦ_irr + (3 / 4) dΦ_ext)^2 + (3 / 2) ((1 / 4) dΦ_ext - dΦ_irr)^2 = 2 dΦ_irr^2 + (3 / (2 · 4)) dΦ_ext^2`,
    3. Exact Schur determinant `det_L = 2 · 2 - 1^2 = 3 > 0`, 2×2 susceptibility matrix inversion,
       and strict magnetic potential energy positivity on the mutually coupled transformer
       `L_1 = 2, L_2 = 2, M = 1`. -/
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
       (0 : F) < m113_mutualInductanceEnergy (2 : F) 2 1 Phi1 Phi2) := by
  have h1_pos : (0 : F) < (1 : F) := OrderedField.zero_lt_one
  have h_13_eq_4 : (1 : F) + 3 = 4 := by
    calc (1 : F) + 3
      _ = 3 + 1 := add_comm 1 3
      _ = 4 := add_assoc 2 1 1
  have h_det_eq_3 : m113_mutualInductanceDet (2 : F) 2 1 = 3 := by
    unfold m113_mutualInductanceDet sq
    have h22 : (2 : F) * 2 = 4 := m113_two_mul 2
    have h31 : (3 : F) + 1 = 4 := add_assoc 2 1 1
    rw [h22, one_mul 1, ← h31, add_sub_cancel]
  refine ⟨?_, ⟨?_, ?_⟩, ⟨h_det_eq_3, ?_, ?_⟩⟩
  · exact (invented_m113_cutset_capacitance_matrix_symmetry_and_strict_positive_definiteness
      (fun _ : Fin 2 => (1 : F)) (fun _ : Fin 1 => (1 : F)) (fun _ _ => (1 : F))
      (fun _ => h1_pos)
      (fun _ => le_of_lt h1_pos)).2.2.1
  · have hw := m113_irrotational_weights_sum_one h1_pos (three_pos (F := F))
    rw [h_13_eq_4] at hw
    exact hw
  · intro dPhi_irr dPhi_ext
    have h_ysk :=
      (invented_m113_you_sauls_koch_irrotational_capacitance_weighted_flux_gauge_theorem
        h1_pos (three_pos (F := F))).2 dPhi_irr dPhi_ext
    dsimp only at h_ysk
    unfold m113_irrotationalBranch1 m113_irrotationalBranch2 at h_ysk
    have h4_div_2 : (4 : F) / 2 = 2 := by
      have h22 : (4 : F) = 2 * 2 := (m113_two_mul 2).symm
      rw [h22, mul_div_cancel_right 2 two_ne_zero]
    rw [h_13_eq_4, one_mul 3, h4_div_2] at h_ysk
    exact h_ysk
  · rw [h_det_eq_3]
    exact three_pos
  · have h_det_pos : (0 : F) < m113_mutualInductanceDet (2 : F) 2 1 := by
      rw [h_det_eq_3]
      exact three_pos
    exact (invented_m113_transformer_coupled_multiport_mutual_inductance_schur_inversion
      two_pos h_det_pos).2

end SpanningTreeMultiPortSymplecticCircuitQuantizationModule
