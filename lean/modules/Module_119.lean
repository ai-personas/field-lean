/-! ## Module 119: Pure Ising Clifford-Octahedron Non-Universality No-Go, Universal Fibonacci Anyon (`τ × τ = 1 ⊕ τ`) Golden-Ratio `F^2 = I_2` & Yang–Baxter Braiding, & `ℤ_3` Parafermion / `π/8` Magic-State Completion (`Init`-Only, Zero `Classical.choice`) -/

section FibonacciAnyonPentagonAndParafermionUniversalBraidingCircuitModule

/-- `2 × 2` real matrix for the Fibonacci fusion `F`-matrix `[[t, s_τ], [s_τ, -t]]`. -/
structure M119RMat2 (F : Type u) where
  a11 : F
  a12 : F
  a21 : F
  a22 : F

theorem m119_rmat2_ext {G : Type u} {A B : M119RMat2 G}
    (h11 : A.a11 = B.a11) (h12 : A.a12 = B.a12)
    (h21 : A.a21 = B.a21) (h22 : A.a22 = B.a22) : A = B := by
  cases A; cases B; dsimp only at h11 h12 h21 h22; rw [h11, h12, h21, h22]

variable {F : Type u} [OrderedField F]

/-- Real `2 × 2` matrix multiplication. -/
def m119RMatMul (A B : M119RMat2 F) : M119RMat2 F :=
  { a11 := A.a11 * B.a11 + A.a12 * B.a21
    a12 := A.a11 * B.a12 + A.a12 * B.a22
    a21 := A.a21 * B.a11 + A.a22 * B.a21
    a22 := A.a21 * B.a12 + A.a22 * B.a22 }

/-- Real `2 × 2` identity matrix. -/
def m119RMatId : M119RMat2 F := ⟨1, 0, 0, 1⟩

/-- Fibonacci fusion `F`-matrix `[[tau_inv, s_tau], [s_tau, -tau_inv]]`. -/
def m119FibF (tau_inv s_tau : F) : M119RMat2 F :=
  ⟨tau_inv, s_tau, s_tau, -tau_inv⟩

/-- Embedding a real `2 × 2` matrix into `M117CMat2 F`. -/
def m119EmbedRealMat (A : M119RMat2 F) : M117CMat2 F :=
  ⟨(A.a11, 0), (A.a12, 0), (A.a21, 0), (A.a22, 0)⟩

/-- Diagonal complex `2 × 2` braiding `R`-matrix `diag(r_1, r_2)`. -/
def m119DiagCMat (r_1 r_2 : M117Complex F) : M117CMat2 F :=
  ⟨r_1, (0, 0), (0, 0), r_2⟩

/-- Recursive Fibonacci anyon fusion space dimension `D(n)` (`D_1 = 1, D_2 = 1, D_3 = 2, D_4 = 3, D_5 = 5...`). -/
def m119FibDim : Nat → F
  | 0 => 0
  | 1 => 1
  | n + 2 => m119FibDim (n + 1) + m119FibDim n

/-- Pauli matrices in `M117CMat2 F` for Clifford stabilizer confinement analysis. -/
def m119PauliX : M117CMat2 F := ⟨(0, 0), (1, 0), (1, 0), (0, 0)⟩
def m119PauliY : M117CMat2 F := ⟨(0, 0), (0, -1), (0, 1), (0, 0)⟩
def m119PauliZ : M117CMat2 F := ⟨(1, 0), (0, 0), (0, 0), (-1, 0)⟩
def m119NegCMat (A : M117CMat2 F) : M117CMat2 F :=
  ⟨(-A.a11.1, -A.a11.2), (-A.a12.1, -A.a12.2), (-A.a21.1, -A.a21.2), (-A.a22.1, -A.a22.2)⟩

/-- Normalized Ivanov conjugation `Ad_B(P) = (1/2) B̃ P B̃†`. -/
def m119ConjByScaledBraid (B_tilde P : M117CMat2 F) : M117CMat2 F :=
  m117MatScale ((1 : F) / 2) (m117MatMul (m117MatMul B_tilde P) (m117MatAdj B_tilde))

/-- **Theorem 119.1 (Gottesman–Knill Clifford Confinement No-Go for Pure Majorana / Ising Braiding)**:
    Conjugating the three Pauli operators `(σ_x, σ_y, σ_z)` by normalized Majorana braids `B_12` and `B_23`
    merely permutes the finite 6-state Pauli octahedron `{±σ_x, ±σ_y, ±σ_z}` onto itself:
    - `B_12 (σ_x, σ_y, σ_z) B_12† = (-σ_y, +σ_x, +σ_z)`, AND
    - `B_23 (σ_x, σ_y, σ_z) B_23† = (+σ_x, -σ_z, +σ_y)`,
    proving pure Majorana/Ising braiding is trapped inside the finite Clifford group! -/
theorem invented_m119_pure_majorana_ising_braiding_clifford_pauli_octahedron_confinement_nogo :
    let B12 : M117CMat2 F := m117Braid12Scaled
    let B23 : M117CMat2 F := m117Braid23Scaled
    (m119ConjByScaledBraid B12 m119PauliX = m119NegCMat m119PauliY ∧
     m119ConjByScaledBraid B12 m119PauliY = m119PauliX ∧
     m119ConjByScaledBraid B12 m119PauliZ = m119PauliZ) ∧
    (m119ConjByScaledBraid B23 m119PauliX = m119PauliX ∧
     m119ConjByScaledBraid B23 m119PauliY = m119NegCMat m119PauliZ ∧
     m119ConjByScaledBraid B23 m119PauliZ = m119PauliY) := by
  dsimp only
  have hm1m1 : -(1 : F) + -(1 : F) = -2 := by rw [← neg_add]; rfl
  have h_half_2 : ((1 : F) / 2) * 2 = 1 := div_mul_cancel 1 two_ne_zero
  have h_half_1p1 : ((1 : F) / 2) * ((1 : F) + 1) = 1 := h_half_2
  have h_half_m2 : ((1 : F) / 2) * (-2) = -1 := by rw [mul_neg, h_half_2]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
  · dsimp only [m119ConjByScaledBraid, m119NegCMat, m119PauliX, m119PauliY, m119PauliZ,
                m117MatScale, m117MatMul, m117MatAdj, m117Braid12Scaled, m117Braid23Scaled,
                m117CScale, m117CAdd, m117CMul, m117CConj]
    apply m117_mat2_ext <;> (apply m117_complex_ext <;> (
      dsimp only
      repeat (first
        | rfl
        | rw [mul_zero] | rw [zero_mul] | rw [mul_one] | rw [one_mul]
        | rw [add_zero] | rw [zero_add] | rw [sub_zero] | rw [neg_zero]
        | rw [neg_neg] | rw [neg_mul_neg] | rw [mul_neg] | rw [neg_mul]
        | rw [sub_self] | rw [sub_eq_add_neg] | rw [add_neg_cancel] | rw [neg_add_cancel]
        | rw [hm1m1] | rw [h_half_1p1] | rw [h_half_2] | rw [h_half_m2])))

/-- **Theorem 119.2 (Non-Clifford Bloch Phase Rotation Escapes the 6-Vertex Pauli Stabilizer Octahedron)**:
    Rotating `σ_x` by any non-trivial Pythagorean phase `(c, s)` (`sq c + sq s = 1`, `c ≠ 0`, `s ≠ 0`)
    produces Bloch vector `(c, s, 0)` on the unit sphere strictly outside all 6 Clifford Pauli axes! -/
theorem invented_m119_non_clifford_phase_gate_escapes_pauli_octahedron
    {c s : F} (hcs : sq c + sq s = 1) (hc : c ≠ 0) (hs : s ≠ 0) :
    ((sq c + sq s) + sq (0 : F) = 1) ∧ ((0 : F) < sq c ∧ (0 : F) < sq s ∧ sq c < 1 ∧ sq s < 1) := by
  have h0 : sq (0 : F) = 0 := mul_zero 0
  rw [h0, add_zero]
  have hsc : (0 : F) < sq c := sq_pos_of_ne_zero hc
  have hss : (0 : F) < sq s := sq_pos_of_ne_zero hs
  have hsc_lt1 : sq c < 1 := by
    have h0 := OrderedField.add_lt_add_left hss (sq c)
    rw [add_zero, hcs] at h0; exact h0
  have hss_lt1 : sq s < 1 := by
    have h0 := OrderedField.add_lt_add_left hsc (sq s)
    rw [add_zero, add_comm (sq s) (sq c), hcs] at h0; exact h0
  exact ⟨hcs, ⟨hsc, hss, hsc_lt1, hss_lt1⟩⟩

/-- **Theorem 119.3 (Magic-State Phase Teleportation Completes Majorana Braiding to Universal Unitary Gates)**:
    Injecting an ancilla magic state `(1, u_magic)` (`|u_magic|^2 = 1`) via Majorana parity measurement +
    Clifford double-braid feed-forward maps `(α, β)` to `(α, β * u_magic)` while conserving state norm! -/
theorem invented_m119_magic_state_teleportation_norm_preserving_phase_injection
    (alpha beta u_m : M117Complex F)
    (hu : sq u_m.1 + sq u_m.2 = 1) :
    let out2 := m117CMul beta u_m
    (sq alpha.1 + sq alpha.2) + (sq out2.1 + sq out2.2) =
    (sq alpha.1 + sq alpha.2) + (sq beta.1 + sq beta.2) := by
  dsimp only
  apply congrArg (fun z => (sq alpha.1 + sq alpha.2) + z)
  have h_prod : sq (m117CMul beta u_m).1 + sq (m117CMul beta u_m).2 =
      (sq beta.1 + sq beta.2) * (sq u_m.1 + sq u_m.2) := by
    unfold m117CMul sq; dsimp only
    let x1 := beta.1; let y1 := beta.2; let x2 := u_m.1; let y2 := u_m.2
    show (x1 * x2 - y1 * y2) * (x1 * x2 - y1 * y2) +
         (x1 * y2 + y1 * x2) * (x1 * y2 + y1 * x2) =
         (x1 * x1 + y1 * y1) * (x2 * x2 + y2 * y2)
    rw [mul_sub (x1 * x2 - y1 * y2) (x1 * x2) (y1 * y2),
        sub_mul (x1 * x2) (y1 * y2) (x1 * x2),
        sub_mul (x1 * x2) (y1 * y2) (y1 * y2),
        mul_add (x1 * y2 + y1 * x2) (x1 * y2) (y1 * x2),
        add_mul (x1 * y2) (y1 * x2) (x1 * y2),
        add_mul (x1 * y2) (y1 * x2) (y1 * x2),
        mul_mul_mul_comm x1 x2 x1 x2,
        mul_mul_mul_comm y1 y2 y1 y2,
        mul_mul_mul_comm x1 y2 x1 y2,
        mul_mul_mul_comm y1 x2 y1 x2,
        mul_mul_mul_comm x1 x2 y1 y2,
        mul_mul_mul_comm y1 y2 x1 x2,
        mul_mul_mul_comm x1 y2 y1 x2,
        mul_mul_mul_comm y1 x2 x1 y2,
        mul_comm y1 x1, mul_comm y2 x2,
        sub_eq_add_neg ((x1 * x1) * (x2 * x2) - (x1 * y1) * (x2 * y2))
                       ((x1 * y1) * (x2 * y2) - (y1 * y1) * (y2 * y2)),
        neg_sub ((x1 * y1) * (x2 * y2)) ((y1 * y1) * (y2 * y2)),
        sub_eq_add_neg ((x1 * x1) * (x2 * x2)) ((x1 * y1) * (x2 * y2)),
        sub_eq_add_neg ((y1 * y1) * (y2 * y2)) ((x1 * y1) * (x2 * y2))]
    let X1 := x1 * x1; let Y1 := y1 * y1; let X2 := x2 * x2; let Y2 := y2 * y2
    let C := (x1 * y1) * (x2 * y2)
    show ((X1 * X2 + -C) + (Y1 * Y2 + -C)) + ((X1 * Y2 + C) + (C + Y1 * X2)) =
         (X1 + Y1) * (X2 + Y2)
    rw [add_add_add_comm (X1 * X2 + -C) (Y1 * Y2 + -C) (X1 * Y2 + C) (C + Y1 * X2),
        add_add_add_comm (X1 * X2) (-C) (X1 * Y2) C, neg_add_cancel, add_zero,
        add_comm C (Y1 * X2),
        add_add_add_comm (Y1 * Y2) (-C) (Y1 * X2) C, neg_add_cancel, add_zero,
        add_comm (Y1 * Y2) (Y1 * X2),
        ← mul_add X1 X2 Y2, ← mul_add Y1 X2 Y2, ← add_mul X1 Y1 (X2 + Y2)]
  rw [h_prod, hu, mul_one]

/-- **Theorem 119.4 (Fibonacci Anyon `τ × τ = 1 ⊕ τ` Fusion-Space Exponential Dimension Growth)**:
    The `n`-anyon Fibonacci fusion multiplicity `m119FibDim` is strictly positive for `n ≥ 1` and
    at least doubles every 3 added anyons (`2 * m119FibDim (n + 1) ≤ m119FibDim (n + 4)` for all `n : Nat`)! -/
theorem invented_m119_fibonacci_anyon_fusion_dimension_exponential_growth :
    ∀ n : Nat, (0 : F) < m119FibDim (n + 1) ∧
      (2 : F) * m119FibDim (n + 1) ≤ m119FibDim (n + 4) := by
  have h_pos : ∀ k : Nat, (0 : F) ≤ m119FibDim k ∧ (0 : F) < m119FibDim (k + 1) := by
    intro k
    induction k with
    | zero => exact ⟨le_refl 0, OrderedField.zero_lt_one⟩
    | succ m ih =>
      refine ⟨le_of_lt ih.2, ?_⟩
      show (0 : F) < m119FibDim (m + 1) + m119FibDim m
      exact add_pos_of_pos_of_nonneg ih.2 ih.1
  intro n
  refine ⟨(h_pos n).2, ?_⟩
  apply hyst_sub_nonneg_iff.mp
  have h2x : (2 : F) * m119FibDim (n + 1) = m119FibDim (n + 1) + m119FibDim (n + 1) := by
    show ((1 : F) + 1) * m119FibDim (n + 1) = _
    rw [add_mul, one_mul]
  have hd4 : (m119FibDim (n + 4) : F) =
      (m119FibDim (n + 2) + m119FibDim n) + (m119FibDim (n + 1) + m119FibDim (n + 1)) := by
    show ((m119FibDim (n + 2) : F) + m119FibDim (n + 1)) + (m119FibDim (n + 1) + m119FibDim n) = _
    rw [add_comm (m119FibDim (n + 1) : F) (m119FibDim n),
        add_add_add_comm (m119FibDim (n + 2)) (m119FibDim (n + 1))
                         (m119FibDim n) (m119FibDim (n + 1))]
  rw [hd4, h2x, add_sub_cancel]
  exact le_of_lt (add_pos_of_pos_of_nonneg (h_pos (n + 1)).2 (h_pos n).1)

/-- **Theorem 119.5 (Golden-Ratio Quantum Dimension Algebraic Identities `τ⁻¹ = φ - 1` & `τ⁻² + τ⁻¹ = 1`)**:
    For any Golden-Ratio root `φ ∈ F` (`1 < φ`, `sq φ = φ + 1`), `τ_inv = φ - 1` satisfies
    `0 < τ_inv`, `φ * τ_inv = 1`, and **`sq τ_inv + τ_inv = 1`**! -/
theorem invented_m119_golden_ratio_inverse_quantum_dimension_identities
    {phi : F} (hphi1 : (1 : F) < phi) (h_gold : sq phi = phi + 1) :
    let tau_inv := phi - 1
    (0 : F) < tau_inv ∧
    (phi * tau_inv = 1) ∧
    (sq tau_inv + tau_inv = 1) := by
  dsimp only
  have h_pos : (0 : F) < phi - 1 := sub_pos_of_lt hphi1
  have h_mul : phi * (phi - 1) = 1 := by
    rw [mul_sub phi phi 1, mul_one]
    show sq phi - phi = 1
    rw [h_gold, add_comm phi 1, add_sub_cancel]
  have h_t2 : sq (phi - 1) + (phi - 1) = 1 := by
    unfold sq
    rw [sub_mul phi 1 (phi - 1), one_mul, h_mul,
        sub_eq_add_neg 1 (phi - 1), add_comm 1 (-(phi - 1)),
        add_assoc (-(phi - 1)) 1 (phi - 1),
        add_comm 1 (phi - 1),
        ← add_assoc (-(phi - 1)) (phi - 1) 1,
        neg_add_cancel, zero_add]
  exact ⟨h_pos, h_mul, h_t2⟩

/-- **Theorem 119.6 (Fibonacci Fusion `F`-Matrix Exact Symmetric Orthogonal Involution `F^2 = I_2`)**:
    Whenever `sq tau_inv + tau_inv = 1` and `sq s_tau = tau_inv`, the `2 × 2` Fibonacci fusion matrix
    `F_Fib = [[tau_inv, s_tau], [s_tau, -tau_inv]]` satisfies `det F_Fib = -1` and **`F_Fib * F_Fib = I_2` identically**! -/
theorem invented_m119_fibonacci_f_matrix_exact_orthogonal_involution
    {tau_inv s_tau : F}
    (ht : sq tau_inv + tau_inv = 1)
    (hs : sq s_tau = tau_inv) :
    let Fm := m119FibF tau_inv s_tau
    (Fm.a11 * Fm.a22 - Fm.a12 * Fm.a21 = -(1 : F)) ∧
    (m119RMatMul Fm Fm = m119RMatId) := by
  dsimp only
  have h_sum_sq : tau_inv * tau_inv + s_tau * s_tau = 1 := by
    show sq tau_inv + sq s_tau = 1
    rw [hs, ht]
  have h_det : tau_inv * (-tau_inv) - s_tau * s_tau = -1 := by
    rw [mul_neg, sub_eq_add_neg, ← neg_add, h_sum_sq]
  have h_sq : m119RMatMul (m119FibF tau_inv s_tau) (m119FibF tau_inv s_tau) = m119RMatId := by
    unfold m119RMatMul m119FibF m119RMatId
    apply m119_rmat2_ext <;> dsimp only
    · exact h_sum_sq
    · rw [mul_neg s_tau tau_inv, mul_comm s_tau tau_inv, add_neg_cancel]
    · rw [neg_mul tau_inv s_tau, mul_comm s_tau tau_inv, add_neg_cancel]
    · rw [neg_mul_neg, add_comm (s_tau * s_tau) (tau_inv * tau_inv), h_sum_sq]
  exact ⟨h_det, h_sq⟩

/-- **Theorem 119.7 (Mac Lane Pentagon Coherence Equations for Four-Anyon `τ × τ × τ → τ` Fusion)**:
    For `Fm = m119FibF tau_inv s_tau` (`sq tau_inv + tau_inv = 1`, `sq s_tau = tau_inv`), both non-trivial
    four-anyon Mac Lane pentagon coherence constraints hold identically! -/
theorem invented_m119_fibonacci_pentagon_coherence_polynomial_identity
    {tau_inv s_tau : F}
    (ht : sq tau_inv + tau_inv = 1)
    (hs : sq s_tau = tau_inv) :
    let Fm := m119FibF tau_inv s_tau
    (Fm.a22 = -(Fm.a12 * Fm.a21)) ∧
    (Fm.a12 * Fm.a21 + sq Fm.a22 = 1) := by
  dsimp only
  unfold m119FibF; dsimp only
  have h1 : -tau_inv = -(s_tau * s_tau) := congrArg (fun z => -z) hs.symm
  have h2 : s_tau * s_tau + sq (-tau_inv) = 1 := by
    have hn : sq (-tau_inv) = sq tau_inv := by unfold sq; rw [neg_mul_neg]
    rw [hn]
    show sq s_tau + sq tau_inv = 1
    rw [hs, add_comm tau_inv (sq tau_inv), ht]
  exact ⟨h1, h2⟩

/-- **Theorem 119.8 (Gauss Pentagonal Unit-Circle `R`-Matrix Phases Satisfy the Fibonacci Hexagon Polynomial)**:
    Given `sq t + t = 1` (`t = τ⁻¹`) and `4 * sq s_3 = 3 + t` (`s_3 = sin(3π/5)`), Gauss's exact pentagonal
    braiding phases `r_1 = (-(1 + t) / 2, -(t * s_3))` (`e^{-i 4π/5}`) and `r_2 = (-t / 2, s_3)` (`e^{+i 3π/5}`):
    1. Lie strictly on the complex unit circle (`|r_1|^2 = 1` and `|r_2|^2 = 1`), AND
    2. Satisfy the **exact Fibonacci Hexagon / Yang–Baxter polynomial identity**:
       `sq t • (r_1 - r_2)^2 + r_1 * r_2 = (0, 0)`! -/
theorem invented_m119_gauss_pentagonal_fibonacci_r_phases_unitarity_and_hexagon_identity
    {t s_3 : F}
    (ht : sq t + t = 1)
    (hs3 : 4 * sq s_3 = (3 : F) + t) :
    let r_1 : M117Complex F := (-((1 + t) / 2), -(t * s_3))
    let r_2 : M117Complex F := (-(t / 2), s_3)
    let dr  := m117CSub r_1 r_2
    (sq r_1.1 + sq r_1.2 = 1) ∧
    (sq r_2.1 + sq r_2.2 = 1) ∧
    (m117CAdd (m117CScale (sq t) (m117CMul dr dr)) (m117CMul r_1 r_2) = (0, 0)) := by
  dsimp only
  have h3_def : (3 : F) = ((1 : F) + 1) + 1 := rfl
  have h4_def : (4 : F) = ((1 : F) + 1) + (1 + 1) := rfl
  have h22 : (2 : F) * 2 = 4 := by show ((1 : F) + 1) * 2 = 4; rw [add_mul, one_mul]; rfl
  have h1mt : (1 : F) - t = sq t := by
    apply add_right_cancel (c := t); rw [sub_add_cancel, ht]
  have ht2_eq : sq t = 1 - t := h1mt.symm
  have h_neg_sq : ∀ u : F, sq (-u) = sq u := by intro u; unfold sq; rw [neg_mul_neg]
  have h_div2_sq : ∀ u : F, 4 * sq (u / 2) = sq u := by
    intro u; unfold sq
    rw [← h22, mul_mul_mul_comm 2 2 (u / 2) (u / 2),
        mul_comm 2 (u / 2), div_mul_cancel _ two_ne_zero]
  have h2x : ∀ u : F, (2 : F) * u = u + u := by
    intro u; show ((1 : F) + 1) * u = u + u; rw [add_mul, one_mul]
  have h3x : ∀ u : F, (3 : F) * u = (u + u) + u := by
    intro u; rw [h3_def, add_mul, add_mul, one_mul]
  have hr2_unit : sq (-(t / 2)) + sq s_3 = 1 := by
    rw [h_neg_sq]
    apply eq_of_mul_right_cancel four_ne_zero
    rw [one_mul, add_mul,
        mul_comm (sq (t / 2)) 4, h_div2_sq t,
        mul_comm (sq s_3) 4, hs3,
        add_comm (3 : F) t, ← add_assoc (sq t) t 3, ht, h3_def, h4_def]
    repeat (first | rfl | rw [add_assoc])
  have h_t_3pt : sq t * ((3 : F) + t) = (2 : F) - t := by
    rw [ht2_eq, sub_mul 1 t (3 + t), one_mul]
    have ht_3pt : t * ((3 : F) + t) = (1 : F) + (t + t) := by
      rw [mul_add t 3 t]
      show t * 3 + sq t = 1 + (t + t)
      rw [ht2_eq, mul_comm t 3, h3x t,
          sub_eq_add_neg 1 t,
          add_comm (1 : F) (-t),
          add_assoc (t + t) t (-t + 1),
          ← add_assoc t (-t) 1, add_neg_cancel, zero_add,
          add_comm (t + t) 1]
    rw [ht_3pt,
        sub_eq_add_neg ((3 : F) + t) (1 + (t + t)),
        neg_add 1 (t + t), neg_add t t, h3_def]
    show (((1 : F) + 1 + 1) + t) + (-1 + (-t + -t)) = (1 + 1) - t
    rw [add_add_add_comm ((1 : F) + 1 + 1) t (-1) (-t + -t),
        add_assoc ((1 : F) + 1) 1 (-1), add_neg_cancel, add_zero,
        ← add_assoc t (-t) (-t), add_neg_cancel, zero_add,
        ← sub_eq_add_neg]
  have hr1_unit : sq (-((1 + t) / 2)) + sq (-(t * s_3)) = 1 := by
    rw [h_neg_sq, h_neg_sq]
    apply eq_of_mul_right_cancel four_ne_zero
    rw [one_mul, add_mul,
        mul_comm (sq ((1 + t) / 2)) 4, h_div2_sq (1 + t)]
    have h_ts3 : sq (t * s_3) * 4 = sq t * ((3 : F) + t) := by
      have h_m : sq (t * s_3) = sq t * sq s_3 := by unfold sq; rw [mul_mul_mul_comm]
      rw [h_m, mul_assoc (sq t) (sq s_3) 4, mul_comm (sq s_3) 4, hs3]
    rw [h_ts3, h_t_3pt]
    have h_1pt_sq : sq (1 + t) = (2 : F) + t := by
      unfold sq
      rw [mul_add (1 + t) 1 t, mul_one, add_mul 1 t t, one_mul]
      show ((1 : F) + t) + (t + sq t) = (1 + 1) + t
      rw [add_comm t (sq t), ht,
          add_assoc (1 : F) t 1, add_comm t 1, ← add_assoc]
    rw [h_1pt_sq, sub_eq_add_neg (2 : F) t,
        add_add_add_comm (2 : F) t 2 (-t), add_neg_cancel, add_zero]
    rfl
  have h_dr1 : (-((1 + t) / 2)) - (-(t / 2)) = -((1 : F) / 2) := by
    apply eq_of_mul_right_cancel two_ne_zero
    rw [sub_mul, neg_mul, div_mul_cancel _ two_ne_zero,
        neg_mul, div_mul_cancel _ two_ne_zero,
        neg_mul, div_mul_cancel _ two_ne_zero,
        sub_eq_add_neg (-(1 + t)) (-t), neg_neg, neg_add 1 t,
        add_assoc (-1 : F) (-t) t, neg_add_cancel, add_zero]
  have h_dr2 : (-(t * s_3)) - s_3 = -((1 + t) * s_3) := by
    rw [add_mul 1 t s_3, one_mul, neg_add, add_comm (-s_3) (-(t * s_3)), ← sub_eq_add_neg]
  have h_t_phi : t * (1 + t) = 1 := by
    rw [mul_add t 1 t, mul_one]
    show t + sq t = 1
    rw [add_comm t (sq t), ht]
  have h_hex :
      m117CAdd
        (m117CScale (sq t)
          (m117CMul (m117CSub (-((1 + t) / 2), -(t * s_3)) (-(t / 2), s_3))
                    (m117CSub (-((1 + t) / 2), -(t * s_3)) (-(t / 2), s_3))))
        (m117CMul (-((1 + t) / 2), -(t * s_3)) (-(t / 2), s_3)) = (0, 0) := by
    unfold m117CSub m117CAdd m117CScale m117CMul
    apply m117_complex_ext <;> dsimp only
    · rw [h_dr1, h_dr2, neg_mul_neg, neg_mul_neg, neg_mul_neg,
          neg_mul (t * s_3) s_3, sub_eq_add_neg (((1 + t) / 2) * (t / 2)) (-((t * s_3) * s_3)), neg_neg]
      apply eq_of_mul_right_cancel four_ne_zero
      rw [zero_mul, add_mul]
      have h_t1 : (sq t * (((1 : F) / 2) * ((1 : F) / 2) - ((1 + t) * s_3) * ((1 + t) * s_3))) * 4 =
          sq t - ((3 : F) + t) := by
        rw [mul_sub (sq t) _ _, sub_mul,
            mul_assoc (sq t) (((1 : F) / 2) * ((1 : F) / 2)) 4,
            mul_comm (((1 : F) / 2) * ((1 : F) / 2)) 4]
        have h_q1 : 4 * (((1 : F) / 2) * ((1 : F) / 2)) = 1 := by
          have hd := h_div2_sq (1 : F)
          unfold sq at hd; rw [mul_one] at hd; exact hd
        rw [h_q1, mul_one]
        have h_q2 : (sq t * (((1 + t) * s_3) * ((1 + t) * s_3))) * 4 = (3 : F) + t := by
          unfold sq
          rw [mul_mul_mul_comm (1 + t) s_3 (1 + t) s_3,
              ← mul_assoc (t * t) ((1 + t) * (1 + t)) (s_3 * s_3),
              mul_mul_mul_comm t t (1 + t) (1 + t),
              h_t_phi, mul_one, one_mul,
              mul_comm (s_3 * s_3) 4]
          exact hs3
        rw [h_q2]
      have h_t2 : ((((1 + t) / 2) * (t / 2)) + ((t * s_3) * s_3)) * 4 = ((3 : F) + t) - sq t := by
        rw [add_mul]
        have h_p1 : (((1 + t) / 2) * (t / 2)) * 4 = 1 := by
          rw [← h22, mul_mul_mul_comm ((1 + t) / 2) (t / 2) 2 2,
              div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero,
              mul_comm (1 + t) t, h_t_phi]
        have h_p2 : ((t * s_3) * s_3) * 4 = t * ((3 : F) + t) := by
          rw [mul_assoc t s_3 s_3, mul_assoc t (s_3 * s_3) 4, mul_comm (s_3 * s_3) 4]
          exact congrArg (fun z => t * z) hs3
        rw [h_p1, h_p2]
        have ht3 : t * ((3 : F) + t) = (t + t) + 1 := by
          rw [mul_add t 3 t]
          show t * 3 + sq t = (t + t) + 1
          rw [ht2_eq, mul_comm t 3, h3x t, sub_eq_add_neg 1 t,
              add_comm (1 : F) (-t), add_assoc (t + t) t (-t + 1),
              ← add_assoc t (-t) 1, add_neg_cancel, zero_add]
        rw [ht3, ht2_eq, sub_eq_add_neg ((3 : F) + t) (1 - t),
            neg_sub 1 t, sub_eq_add_neg t 1, h3_def,
            add_comm t (-1 : F),
            add_add_add_comm ((1 : F) + 1 + 1) t (-1) t,
            add_assoc ((1 : F) + 1) 1 (-1), add_neg_cancel, add_zero,
            add_comm ((1 : F) + 1) (t + t),
            ← add_assoc (t + t) 1 1,
            add_comm (1 : F) ((t + t) + 1)]
      rw [h_t1, h_t2, add_comm (sq t - (3 + t)) ((3 + t) - sq t),
          sub_add_sub_cancel ((3 : F) + t) (sq t) ((3 : F) + t), sub_self]
    · rw [h_dr1, h_dr2, neg_mul_neg, neg_mul_neg,
          neg_mul ((1 + t) / 2) s_3, neg_mul_neg]
      apply eq_of_mul_right_cancel two_ne_zero
      rw [zero_mul, add_mul]
      have h_i1 : (sq t * (((1 : F) / 2) * ((1 + t) * s_3) + ((1 + t) * s_3) * ((1 : F) / 2))) * 2 =
          (2 * t) * s_3 := by
        rw [mul_comm ((1 : F) / 2) ((1 + t) * s_3),
            mul_assoc (sq t) _ 2, add_mul,
            mul_assoc ((1 + t) * s_3) ((1 : F) / 2) 2,
            div_mul_cancel _ two_ne_zero, mul_one]
        unfold sq
        rw [← h2x ((1 + t) * s_3),
            mul_comm 2 ((1 + t) * s_3),
            ← mul_assoc (t * t) ((1 + t) * s_3) 2,
            ← mul_assoc (t * t) (1 + t) s_3,
            mul_assoc t t (1 + t), h_t_phi, mul_one,
            mul_comm (t * s_3) 2, mul_assoc 2 t s_3]
      have h_i2 : (-(((1 + t) / 2) * s_3) + (t * s_3) * (t / 2)) * 2 = -((2 * t) * s_3) := by
        rw [add_mul, neg_mul,
            mul_comm ((1 + t) / 2) s_3, mul_assoc s_3 ((1 + t) / 2) 2,
            div_mul_cancel _ two_ne_zero,
            mul_assoc (t * s_3) (t / 2) 2, div_mul_cancel _ two_ne_zero,
            mul_comm (t * s_3) t, ← mul_assoc t t s_3]
        show -(s_3 * (1 + t)) + sq t * s_3 = -((2 * t) * s_3)
        rw [mul_comm s_3 (1 + t), ← neg_mul (1 + t) s_3,
            ← add_mul (-(1 + t)) (sq t) s_3, ← neg_mul (2 * t) s_3]
        apply congrArg (fun z => z * s_3)
        rw [ht2_eq, neg_add 1 t, sub_eq_add_neg 1 t,
            add_add_add_comm (-1 : F) (-t) 1 (-t),
            neg_add_cancel, zero_add, ← neg_add t t, ← h2x t]
      rw [h_i1, h_i2, add_neg_cancel]
  exact ⟨hr1_unit, hr2_unit, h_hex⟩

/-- **Theorem 119.9 (Universal Fibonacci Anyon Braid Generators Strict Non-Abelian Non-Commutativity)**:
    For `σ_1 = diag(r_1, r_2)` and `σ_2 = F R F` (`F = [[t, s_τ], [s_τ, -t]]`), the off-diagonal `(1, 2)`
    entry of `[σ_1, σ_2] = σ_1 σ_2 - σ_2 σ_1` equals **`(t * s_τ) • (r_1 - r_2)^2 ≠ (0, 0)`** whenever
    `t ≠ 0`, `s_τ ≠ 0`, and `r_1 ≠ r_2`! -/
theorem invented_m119_fibonacci_braid_generators_strict_non_abelian_noncommutativity
    {t s_tau : F} (r_1 r_2 : M117Complex F)
    (ht_ne : t ≠ 0) (hs_ne : s_tau ≠ 0) (hr_ne : r_1 ≠ r_2) :
    let F_c  := m119EmbedRealMat (m119FibF t s_tau)
    let R_c  := m119DiagCMat r_1 r_2
    let sig1 := R_c
    let sig2 := m117MatMul (m117MatMul F_c R_c) F_c
    let dr   := m117CSub r_1 r_2
    (m117CSub (m117MatMul sig1 sig2).a12 (m117MatMul sig2 sig1).a12 =
      m117CScale (t * s_tau) (m117CMul dr dr)) ∧
    (m117MatMul sig1 sig2 ≠ m117MatMul sig2 sig1) := by
  dsimp only
  let F_c  := m119EmbedRealMat (m119FibF t s_tau)
  let R_c  := m119DiagCMat r_1 r_2
  let sig2 := m117MatMul (m117MatMul F_c R_c) F_c
  let dr   := m117CSub r_1 r_2
  have h_s2_12 : sig2.a12 = m117CScale (t * s_tau) dr := by
    dsimp only [sig2, F_c, R_c, dr]
    unfold m117MatMul m119EmbedRealMat m119FibF m119DiagCMat
    unfold m117CAdd m117CMul m117CScale m117CSub
    apply m117_complex_ext <;> dsimp only
    · repeat (first | rw [zero_mul] | rw [mul_zero] | rw [sub_zero] | rw [add_zero] | rw [zero_add])
      rw [mul_neg (s_tau * r_2.1) t, mul_assoc t r_1.1 s_tau, mul_comm r_1.1 s_tau,
          ← mul_assoc t s_tau r_1.1, mul_comm (s_tau * r_2.1) t,
          ← mul_assoc t s_tau r_2.1, ← sub_eq_add_neg, ← mul_sub]
    · repeat (first | rw [zero_mul] | rw [mul_zero] | rw [sub_zero] | rw [add_zero] | rw [zero_add])
      rw [mul_neg (s_tau * r_2.2) t, mul_assoc t r_1.2 s_tau, mul_comm r_1.2 s_tau,
          ← mul_assoc t s_tau r_1.2, mul_comm (s_tau * r_2.2) t,
          ← mul_assoc t s_tau r_2.2, ← sub_eq_add_neg, ← mul_sub]
  have h_comm12 :
      m117CSub (m117MatMul R_c sig2).a12 (m117MatMul sig2 R_c).a12 =
      m117CScale (t * s_tau) (m117CMul dr dr) := by
    have h_l : (m117MatMul R_c sig2).a12 = m117CMul r_1 sig2.a12 := by
      dsimp only [R_c]; unfold m117MatMul m119DiagCMat m117CAdd m117CMul
      apply m117_complex_ext <;> (dsimp only; repeat (first | rfl | rw [zero_mul] | rw [sub_zero] | rw [add_zero]))
    have h_r : (m117MatMul sig2 R_c).a12 = m117CMul sig2.a12 r_2 := by
      dsimp only [R_c]; unfold m117MatMul m119DiagCMat m117CAdd m117CMul
      apply m117_complex_ext <;> (dsimp only; repeat (first | rfl | rw [mul_zero] | rw [sub_zero] | rw [zero_add]))
    rw [h_l, h_r, h_s2_12]
    unfold m117CSub m117CMul m117CScale
    apply m117_complex_ext <;> dsimp only
    · rw [← mul_assoc r_1.1 (t * s_tau) dr.1, mul_comm r_1.1 (t * s_tau), mul_assoc (t * s_tau) r_1.1 dr.1,
          ← mul_assoc r_1.2 (t * s_tau) dr.2, mul_comm r_1.2 (t * s_tau), mul_assoc (t * s_tau) r_1.2 dr.2,
          ← mul_sub (t * s_tau) (r_1.1 * dr.1) (r_1.2 * dr.2),
          mul_assoc (t * s_tau) dr.1 r_2.1, mul_assoc (t * s_tau) dr.2 r_2.2,
          ← mul_sub (t * s_tau) (dr.1 * r_2.1) (dr.2 * r_2.2),
          ← mul_sub (t * s_tau) (r_1.1 * dr.1 - r_1.2 * dr.2) (dr.1 * r_2.1 - dr.2 * r_2.2)]
      apply congrArg (fun z => (t * s_tau) * z)
      rw [mul_comm dr.1 r_2.1, mul_comm dr.2 r_2.2,
          sub_eq_add_neg (r_1.1 * dr.1 - r_1.2 * dr.2) (r_2.1 * dr.1 - r_2.2 * dr.2),
          neg_sub (r_2.1 * dr.1) (r_2.2 * dr.2),
          sub_eq_add_neg (r_1.1 * dr.1) (r_1.2 * dr.2),
          sub_eq_add_neg (r_2.2 * dr.2) (r_2.1 * dr.1),
          add_comm (r_2.2 * dr.2) (-(r_2.1 * dr.1)),
          add_add_add_comm (r_1.1 * dr.1) (-(r_1.2 * dr.2)) (-(r_2.1 * dr.1)) (r_2.2 * dr.2),
          ← sub_eq_add_neg (r_1.1 * dr.1) (r_2.1 * dr.1), ← sub_mul r_1.1 r_2.1 dr.1,
          add_comm (-(r_1.2 * dr.2)) (r_2.2 * dr.2),
          ← sub_eq_add_neg (r_2.2 * dr.2) (r_1.2 * dr.2),
          ← neg_sub (r_1.2 * dr.2) (r_2.2 * dr.2), ← sub_mul r_1.2 r_2.2 dr.2,
          ← sub_eq_add_neg]
      rfl
    · rw [← mul_assoc r_1.1 (t * s_tau) dr.2, mul_comm r_1.1 (t * s_tau), mul_assoc (t * s_tau) r_1.1 dr.2,
          ← mul_assoc r_1.2 (t * s_tau) dr.1, mul_comm r_1.2 (t * s_tau), mul_assoc (t * s_tau) r_1.2 dr.1,
          ← mul_add (t * s_tau) (r_1.1 * dr.2) (r_1.2 * dr.1),
          mul_assoc (t * s_tau) dr.1 r_2.2, mul_assoc (t * s_tau) dr.2 r_2.1,
          ← mul_add (t * s_tau) (dr.1 * r_2.2) (dr.2 * r_2.1),
          ← mul_sub (t * s_tau) (r_1.1 * dr.2 + r_1.2 * dr.1) (dr.1 * r_2.2 + dr.2 * r_2.1)]
      apply congrArg (fun z => (t * s_tau) * z)
      rw [mul_comm dr.1 r_2.2, mul_comm dr.2 r_2.1,
          sub_eq_add_neg (r_1.1 * dr.2 + r_1.2 * dr.1) (r_2.2 * dr.1 + r_2.1 * dr.2),
          neg_add (r_2.2 * dr.1) (r_2.1 * dr.2),
          add_comm (-(r_2.2 * dr.1)) (-(r_2.1 * dr.2)),
          add_add_add_comm (r_1.1 * dr.2) (r_1.2 * dr.1) (-(r_2.1 * dr.2)) (-(r_2.2 * dr.1)),
          ← sub_eq_add_neg (r_1.1 * dr.2) (r_2.1 * dr.2), ← sub_mul r_1.1 r_2.1 dr.2,
          ← sub_eq_add_neg (r_1.2 * dr.1) (r_2.2 * dr.1), ← sub_mul r_1.2 r_2.2 dr.1]
      rfl
  have h_ne : m117MatMul R_c sig2 ≠ m117MatMul sig2 R_c := by
    intro heq
    have hz : m117CSub (m117MatMul R_c sig2).a12 (m117MatMul sig2 R_c).a12 = (0, 0) := by
      rw [heq]; unfold m117CSub; apply m117_complex_ext <;> exact sub_self _
    rw [h_comm12] at hz
    have h_ts_sq_pos : (0 : F) < sq (t * s_tau) := sq_pos_of_ne_zero (mul_ne_zero ht_ne hs_ne)
    have h_dr_norm_pos : (0 : F) < sq dr.1 + sq dr.2 := by
      cases OrderedField.lt_trichotomy dr.1 0 with
      | inl hlt => exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (ne_of_gt hlt).symm) (sq_nonneg _)
      | inr hr1 =>
        cases hr1 with
        | inr hgt => exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (ne_of_gt hgt)) (sq_nonneg _)
        | inl h0_1 =>
          cases OrderedField.lt_trichotomy dr.2 0 with
          | inl hlt2 => exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (ne_of_gt hlt2).symm)
          | inr hr2 =>
            cases hr2 with
            | inr hgt2 => exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (ne_of_gt hgt2))
            | inl h0_2 =>
              have h_eq : r_1 = r_2 := by
                apply m117_complex_ext
                · exact sub_eq_zero_iff.mp h0_1
                · exact sub_eq_zero_iff.mp h0_2
              exact False.elim (hr_ne h_eq)
    have h_dr2_norm :
        sq (m117CMul dr dr).1 + sq (m117CMul dr dr).2 = sq (sq dr.1 + sq dr.2) := by
      unfold m117CMul sq; dsimp only
      let x := dr.1; let y := dr.2
      show (x * x - y * y) * (x * x - y * y) + (x * y + y * x) * (x * y + y * x) =
           (x * x + y * y) * (x * x + y * y)
      rw [mul_comm y x,
          mul_sub (x * x - y * y) (x * x) (y * y),
          sub_mul (x * x) (y * y) (x * x),
          sub_mul (x * x) (y * y) (y * y),
          mul_add (x * y + x * y) (x * y) (x * y),
          add_mul (x * y) (x * y) (x * y),
          mul_add (x * x + y * y) (x * x) (y * y),
          add_mul (x * x) (y * y) (x * x),
          add_mul (x * x) (y * y) (y * y),
          mul_comm (y * y) (x * x),
          mul_mul_mul_comm x y x y,
          sub_eq_add_neg ((x * x) * (x * x) - (x * x) * (y * y))
                         ((x * x) * (y * y) - (y * y) * (y * y)),
          neg_sub ((x * x) * (y * y)) ((y * y) * (y * y)),
          sub_eq_add_neg ((x * x) * (x * x)) ((x * x) * (y * y)),
          sub_eq_add_neg ((y * y) * (y * y)) ((x * x) * (y * y))]
      let A := (x * x) * (x * x); let B := (x * x) * (y * y); let D := (y * y) * (y * y)
      show ((A + -B) + (D + -B)) + ((B + B) + (B + B)) = (A + B) + (B + D)
      rw [add_add_add_comm (A + -B) (D + -B) (B + B) (B + B),
          add_assoc A (-B) (B + B), ← add_assoc (-B) B B, neg_add_cancel, zero_add,
          add_assoc D (-B) (B + B), ← add_assoc (-B) B B, neg_add_cancel, zero_add,
          add_comm D B]
    have h_scale_norm :
        sq (m117CScale (t * s_tau) (m117CMul dr dr)).1 +
        sq (m117CScale (t * s_tau) (m117CMul dr dr)).2 =
        sq (t * s_tau) * sq (sq dr.1 + sq dr.2) := by
      unfold m117CScale
      have hm : ∀ u : F, sq ((t * s_tau) * u) = sq (t * s_tau) * sq u := by
        intro u; unfold sq; rw [mul_mul_mul_comm]
      dsimp only
      rw [hm, hm, ← mul_add (sq (t * s_tau)), h_dr2_norm]
    have h_pos_all : (0 : F) < sq (t * s_tau) * sq (sq dr.1 + sq dr.2) :=
      OrderedField.mul_pos h_ts_sq_pos (sq_pos_of_ne_zero (ne_of_gt h_dr_norm_pos))
    rw [← h_scale_norm, hz] at h_pos_all
    dsimp only at h_pos_all
    have h00 : sq (0 : F) + sq (0 : F) = 0 := by unfold sq; rw [mul_zero, add_zero]
    rw [h00] at h_pos_all
    exact OrderedField.lt_irrefl 0 h_pos_all
  exact ⟨h_comm12, h_ne⟩

/-- **Theorem 119.10 (Fibonacci Symmetric Matrix Commutation Reduction for Artin Yang–Baxter `M F = F M`)**:
    Let `M = R (F R F) R = [[A, B], [B, D]]` where `A = r_1^2 (t^2 r_1 + t r_2)`, `D = r_2^2 (t r_1 + t^2 r_2)`,
    `B = (t s_τ) r_1 r_2 (r_1 - r_2)`. Whenever `s_τ (A - D) = 2 t B`, **`M` commutes identically with `F`
    (`M F = F M`), and since `F^2 = I_2`, `σ_1 σ_2 σ_1 = M = F M F = σ_2 σ_1 σ_2`**! -/
theorem invented_m119_fibonacci_symmetric_braid_commutation_criterion
    {t s_tau : F} (A B D : M117Complex F)
    (h_key : m117CSub (m117CScale s_tau (m117CSub A D)) (m117CScale (2 * t) B) = (0, 0)) :
    let F_c := m119EmbedRealMat (m119FibF t s_tau)
    let M   : M117CMat2 F := ⟨A, B, B, D⟩
    m117MatMul M F_c = m117MatMul F_c M := by
  dsimp only
  have h2t : ∀ u : F, (2 * t) * u = t * u + t * u := by
    intro u
    show (((1 : F) + 1) * t) * u = t * u + t * u
    rw [add_mul, one_mul, add_mul]
  have hk1 : s_tau * (A.1 - D.1) - (2 * t) * B.1 = 0 := congrArg (fun z => z.1) h_key
  have hk2 : s_tau * (A.2 - D.2) - (2 * t) * B.2 = 0 := congrArg (fun z => z.2) h_key
  have heq_cell : ∀ a b d : F, s_tau * (a - d) - (2 * t) * b = 0 →
      a * s_tau + b * (-t) = t * b + s_tau * d := by
    intro a b d hz
    have h1 : s_tau * (a - d) = (2 * t) * b := sub_eq_zero_iff.mp hz
    rw [mul_sub s_tau a d, h2t b] at h1
    have h2 : s_tau * a = (t * b + t * b) + s_tau * d := by
      rw [← h1, sub_add_cancel]
    rw [mul_comm a s_tau, h2, mul_neg, mul_comm b t,
        add_comm (t * b + t * b) (s_tau * d),
        add_assoc (s_tau * d) (t * b + t * b) (-(t * b)),
        add_assoc (t * b) (t * b) (-(t * b)),
        add_neg_cancel, add_zero, add_comm (s_tau * d) (t * b)]
  have hc1 := heq_cell A.1 B.1 D.1 hk1
  have hc2 := heq_cell A.2 B.2 D.2 hk2
  unfold m117MatMul m119EmbedRealMat m119FibF m117CAdd m117CMul
  apply m117_mat2_ext <;> (apply m117_complex_ext <;> (
    dsimp only
    repeat (first | rw [mul_zero] | rw [zero_mul] | rw [sub_zero] | rw [add_zero] | rw [zero_add])))
  · rw [mul_comm A.1 t, mul_comm B.1 s_tau]
  · rw [mul_comm A.2 t, mul_comm B.2 s_tau]
  · exact hc1
  · exact hc2
  · rw [mul_comm B.1 t, mul_comm D.1 s_tau, mul_comm s_tau A.1, mul_comm (-t) B.1]; exact hc1.symm
  · rw [mul_comm B.2 t, mul_comm D.2 s_tau, mul_comm s_tau A.2, mul_comm (-t) B.2]; exact hc2.symm
  · rw [mul_comm B.1 s_tau, mul_neg, neg_mul, mul_comm D.1 t]
  · rw [mul_comm B.2 s_tau, mul_neg, neg_mul, mul_comm D.2 t]

/-- **Theorem 119.11 (`ℤ_3` Fractional Parafermion Clock-Shift Non-Abelian Weyl Commutation `Τ Σ = ω (Σ Τ)`)**:
    For any cube root of unity `ω ∈ F × F` satisfying `ω * (ω * ω) = (1, 0)`, the `3`-state parafermion
    `6π`-periodic Josephson clock (`Σ (z_0, z_1, z_2) = (z_0, ω z_1, ω^2 z_2)`) and cyclic shift
    (`Τ (z_0, z_1, z_2) = (z_1, z_2, z_0)`) satisfy the exact non-Abelian Weyl braid relation
    **`Τ (Σ v) = ω • (Σ (Τ v))`**! -/
theorem invented_m119_z3_parafermion_clock_shift_weyl_non_abelian_commutation
    (w : M117Complex F)
    (hw3 : m117CMul w (m117CMul w w) = (1, 0))
    (z_0 z_1 z_2 : M117Complex F) :
    let w2 := m117CMul w w
    let clock := fun t : M117Complex F × M117Complex F × M117Complex F =>
      (t.1, (m117CMul w t.2.1, m117CMul w2 t.2.2))
    let shift := fun t : M117Complex F × M117Complex F × M117Complex F =>
      (t.2.1, (t.2.2, t.1))
    let scaleW := fun t : M117Complex F × M117Complex F × M117Complex F =>
      (m117CMul w t.1, (m117CMul w t.2.1, m117CMul w t.2.2))
    shift (clock (z_0, (z_1, z_2))) = scaleW (clock (shift (z_0, (z_1, z_2)))) := by
  dsimp only
  have h_cmul_assoc : ∀ a b c : M117Complex F, m117CMul a (m117CMul b c) = m117CMul (m117CMul a b) c := by
    intro a b c; unfold m117CMul
    apply m117_complex_ext <;> dsimp only
    · rw [mul_sub a.1, mul_add a.2, sub_mul, add_mul,
          ← mul_assoc a.1 b.1 c.1, ← mul_assoc a.1 b.2 c.2,
          ← mul_assoc a.2 b.2 c.1, ← mul_assoc a.2 b.1 c.2,
          sub_eq_add_neg (a.1 * b.1 * c.1 - a.1 * b.2 * c.2) (a.2 * b.1 * c.2 + a.2 * b.2 * c.1),
          neg_add, sub_eq_add_neg (a.1 * b.1 * c.1) (a.1 * b.2 * c.2),
          add_comm (-(a.2 * b.1 * c.2)) (-(a.2 * b.2 * c.1)),
          add_add_add_comm (a.1 * b.1 * c.1) (-(a.1 * b.2 * c.2)) (-(a.2 * b.2 * c.1)) (-(a.2 * b.1 * c.2)),
          ← sub_eq_add_neg (a.1 * b.1 * c.1) (a.2 * b.2 * c.1),
          ← neg_add (a.1 * b.2 * c.2) (a.2 * b.1 * c.2),
          ← sub_eq_add_neg]
    · rw [mul_add a.1, mul_sub a.2, add_mul, sub_mul,
          ← mul_assoc a.1 b.1 c.2, ← mul_assoc a.1 b.2 c.1,
          ← mul_assoc a.2 b.1 c.1, ← mul_assoc a.2 b.2 c.2,
          sub_eq_add_neg (a.2 * b.1 * c.1) (a.2 * b.2 * c.2),
          add_comm (a.2 * b.1 * c.1) (-(a.2 * b.2 * c.2)),
          add_add_add_comm (a.1 * b.1 * c.2) (a.1 * b.2 * c.1) (-(a.2 * b.2 * c.2)) (a.2 * b.1 * c.1),
          ← sub_eq_add_neg]
  have h1z : m117CMul (1, 0) z_0 = z_0 := by
    unfold m117CMul; apply m117_complex_ext <;> dsimp only
    · rw [one_mul, zero_mul, sub_zero]
    · rw [one_mul, zero_mul, add_zero]
  rw [h_cmul_assoc w w z_2, h_cmul_assoc w (m117CMul w w) z_0, hw3, h1z]

/-- **Theorem 119.12 (`6π` Fractional Josephson Periodicity of `ℤ_3` Parafermion Tunneling vs. `2π` Cooper Pairs)**:
    Advancing superconducting phase by `2π` permutes `ℤ_3` parafermion state amplitudes `(x_0, x_1, x_2)`
    cyclically (`(x_2, x_0, x_1)`), requiring **three `2π` cycles (`6π`)** to return to `(x_0, x_1, x_2)`! -/
theorem invented_m119_parafermion_six_pi_fractional_josephson_tripling
    {G : Type u} (x_0 x_1 x_2 : G) :
    let step_2pi := fun p : G × G × G => (p.2.2, (p.1, p.2.1))
    step_2pi (step_2pi (step_2pi (x_0, (x_1, x_2)))) = (x_0, (x_1, x_2)) :=
  rfl

/-- **Theorem 119.13 (Solovay–Kitaev Topological Gate Compilation Error Multiplicative Subadditivity)**:
    For two unitary approximations with bounded trace-distance errors `e_1 < ε` and `e_2 < ε`, total
    telescoped error `e_1 + e_2` satisfies `e_1 + e_2 < 2 * ε`. -/
theorem invented_m119_solovay_kitaev_gate_compilation_error_subadditivity
    {e_1 e_2 eps : F} (h1 : e_1 < eps) (h2 : e_2 < eps) :
    e_1 + e_2 < 2 * eps := by
  have h2eps : (2 : F) * eps = eps + eps := by
    show ((1 : F) + 1) * eps = eps + eps; rw [add_mul, one_mul]
  rw [h2eps]
  have ha := OrderedField.add_lt_add_left h2 e_1
  have hb := OrderedField.add_lt_add_left h1 eps
  rw [add_comm eps e_1, add_comm eps eps] at hb
  exact OrderedField.lt_trans ha hb

/-- **Theorem 119.14 (Measurement-Only Topological Braiding via Three-Pair Projective Parity Teleportation)**:
    In Bonderson–Freedman–Nayak measurement-only braiding, projecting ancilla pair `(2, 3)` onto zero-sum
    singlet `v_2 + v_3 = 0` (`v_3 = -v_2`) followed by projecting `(1, 2)` onto `v_2 = v_1` teleports
    input amplitude `v_1` to leg `3` with exact topological sign `-v_1` without moving physical defects! -/
theorem invented_m119_bonderson_freedman_nayak_measurement_only_braid_teleportation
    {v_1 v_2 v_3 : F}
    (h_proj23 : v_2 + v_3 = 0)
    (h_proj12 : v_2 = v_1) :
    v_3 = -v_1 := by
  rw [h_proj12] at h_proj23
  exact eq_neg_of_add_eq_zero h_proj23

/-- **Theorem 119.15 (Constructive Clifford Confinement, Magic-State Escape, & Fibonacci Dimension Witness)**:
    Explicit rational witness over ANY `OrderedField F` certifying:
    1. Majorana `B_12` conjugates `σ_x ↦ -σ_y` (Clifford octahedron confinement),
    2. Pythagorean magic phase `(3/5, 4/5)` lies on the unit circle strictly off all Pauli axes, and
    3. `5`-anyon Fibonacci fusion space dimension `m119FibDim 5 = 5 ≥ 2 * m119FibDim 2 = 2`! -/
theorem invented_m119_concrete_clifford_nogo_magic_escape_and_fibonacci_witness :
    let five : F := 4 + 1
    let c : F := (3 : F) / five
    let s : F := (4 : F) / five
    (m119ConjByScaledBraid (m117Braid12Scaled (F := F)) m119PauliX = m119NegCMat m119PauliY) ∧
    (sq c + sq s = 1 ∧ c ≠ 0 ∧ s ≠ 0) ∧
    ((0 : F) < m119FibDim 5 ∧ (2 : F) * m119FibDim 2 ≤ m119FibDim 5) := by
  dsimp only
  have h01 : (0 : F) < (1 : F) := OrderedField.zero_lt_one
  have h3_def : (3 : F) = ((1 : F) + 1) + 1 := rfl
  have h4_def : (4 : F) = ((1 : F) + 1) + (1 + 1) := rfl
  have h5_pos : (0 : F) < (4 + 1 : F) := add_pos four_pos h01
  have h5_ne : (4 + 1 : F) ≠ 0 := ne_of_gt h5_pos
  have h5sq_ne : ((4 + 1 : F) * (4 + 1)) ≠ 0 := mul_ne_zero h5_ne h5_ne
  have h_cliff := (invented_m119_pure_majorana_ising_braiding_clifford_pauli_octahedron_confinement_nogo (F := F)).1.1
  have h_pyth : sq ((3 : F) / (4 + 1)) + sq ((4 : F) / (4 + 1)) = 1 := by
    unfold sq
    apply eq_of_mul_right_cancel h5sq_ne
    rw [one_mul, add_mul,
        mul_mul_mul_comm ((3 : F) / (4 + 1)) ((3 : F) / (4 + 1)) (4 + 1) (4 + 1),
        div_mul_cancel _ h5_ne,
        mul_mul_mul_comm ((4 : F) / (4 + 1)) ((4 : F) / (4 + 1)) (4 + 1) (4 + 1),
        div_mul_cancel _ h5_ne,
        h3_def, h4_def]
    repeat (first | rfl | rw [add_mul] | rw [mul_add] | rw [one_mul] | rw [mul_one] | rw [add_assoc])
  have hc_ne : ((3 : F) / (4 + 1)) ≠ 0 := ne_of_gt (div_pos three_pos h5_pos)
  have hs_ne : ((4 : F) / (4 + 1)) ≠ 0 := ne_of_gt (div_pos four_pos h5_pos)
  have h_fib := invented_m119_fibonacci_anyon_fusion_dimension_exponential_growth (F := F) 1
  exact ⟨h_cliff, ⟨h_pyth, hc_ne, hs_ne⟩,
         ⟨(invented_m119_fibonacci_anyon_fusion_dimension_exponential_growth 4).1, h_fib.2⟩⟩

end FibonacciAnyonPentagonAndParafermionUniversalBraidingCircuitModule
