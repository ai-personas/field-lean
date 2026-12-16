/-! ## Module 78: Breaking 3D Euclidean Spatial Limits on a Flat 2D PCB via Synthetic Higher-Dimensional (`4D Tesseract` & Arbitrary-`D` Hypercube) Circuit Lattices & `4D` Second-Chern Symplectic Responses (`Init`-Only, Zero `Classical.choice`) -/

section SyntheticHigherDimensional4DTesseractCircuitLatticeModule

variable {F : Type u} [OrderedField F]

/-! ### Section 78.1: Constructive Rational/Integer Field Embeddings, Powers, & Fraction Algebra -/

/-- Canonical embedding of `Nat` into any `OrderedField F` (`0 ↦ 0`, `n + 1 ↦ m78_natCast n + 1`). -/
def m78_natCast {F : Type u} [OrderedField F] : Nat → F
  | 0 => 0
  | n + 1 => m78_natCast n + 1

/-- Canonical embedding of `Int` into any `OrderedField F`. -/
def m78_intCast {F : Type u} [OrderedField F] : Int → F
  | Int.ofNat n => m78_natCast n
  | Int.negSucc n => -(m78_natCast (n + 1))

/-- Natural-number exponentiation in `OrderedField F`. -/
def m78_pow {F : Type u} [OrderedField F] (x : F) : Nat → F
  | 0 => 1
  | n + 1 => m78_pow x n * x

/-- Pure `Nat` exponentiation `base^k`. -/
def m78_natPow (base : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => m78_natPow base k * base

/-- Pure `Nat` power-of-two `2^D`. -/
def m78_natPow2 : Nat → Nat
  | 0 => 1
  | d + 1 => 2 * m78_natPow2 d

/-- Constructive Pascal binomial coefficient `binom(n, k)`. -/
def m78_binom : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => m78_binom n k + m78_binom n (k + 1)

/-- Normalized unit positivity `(0 : F) < 1`, non-zeroness `(1 : F) ≠ 0`, and unity division `x / 1 = x`. -/
theorem m78_unit_pos_ne_div :
    (0 : F) < 1 ∧ (1 : F) ≠ 0 ∧ (∀ x : F, x / 1 = x) := by
  have h01 : (0 : F) < 1 := OrderedField.zero_lt_one
  have h1_ne : (1 : F) ≠ 0 := ne_of_gt h01
  refine ⟨h01, h1_ne, ?_⟩
  intro x
  calc x / 1
    _ = (x * 1) / 1 := by rw [mul_one]
    _ = x := mul_div_cancel_right x h1_ne

/-- Common-denominator addition, subtraction, and unit-numerator factoring in `OrderedField F`. -/
theorem m78_div_add_sub_same (a b c : F) :
    (a / c + b / c = (a + b) / c) ∧
    (a / c - b / c = (a - b) / c) ∧
    (a / c = ((1 : F) / c) * a) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [div_eq_mul_inv a c, div_eq_mul_inv b c, div_eq_mul_inv (a + b) c]
    exact (add_mul a b (inv c)).symm
  · rw [div_eq_mul_inv a c, div_eq_mul_inv b c, div_eq_mul_inv (a - b) c]
    exact (sub_mul a b (inv c)).symm
  · rw [div_eq_mul_inv a c, div_eq_mul_inv 1 c, one_mul, mul_comm]

/-- Common-factor cancellation in fractions: `(a * k) / (b * k) = a / b` for `b ≠ 0, k ≠ 0`. -/
theorem m78_scale_div_scale (a b k : F) (hb : b ≠ 0) (hk : k ≠ 0) :
    (a * k) / (b * k) = a / b := by
  apply Eq.symm
  apply (eq_div_iff_mul_eq (mul_ne_zero hb hk)).mpr
  calc (b * k) * (a / b)
    _ = k * (b * (a / b)) := by rw [mul_comm b k, mul_assoc]
    _ = k * a := by rw [mul_div_cancel_left a hb]
    _ = a * k := mul_comm k a

/-- Homomorphism `m78_natCast (a + b) = m78_natCast a + m78_natCast b`. -/
theorem m78_natCast_add (a : Nat) : ∀ (b : Nat),
    (m78_natCast (a + b) : F) = m78_natCast a + m78_natCast b
  | 0 => (add_zero (m78_natCast a)).symm
  | b + 1 => by
    show (m78_natCast (a + b) : F) + 1 = m78_natCast a + (m78_natCast b + 1)
    rw [m78_natCast_add a b, add_assoc]

/-- Homomorphism `m78_natCast (a * b) = m78_natCast a * m78_natCast b`. -/
theorem m78_natCast_mul (a : Nat) : ∀ (b : Nat),
    (m78_natCast (a * b) : F) = m78_natCast a * m78_natCast b
  | 0 => (mul_zero (m78_natCast a)).symm
  | b + 1 => by
    have h_step : a * (b + 1) = a * b + a := Nat.mul_succ a b
    rw [h_step, m78_natCast_add]
    show (m78_natCast (a * b) : F) + m78_natCast a =
      m78_natCast a * (m78_natCast b + 1)
    rw [m78_natCast_mul a b, mul_add, mul_one]

/-- Every positive `Nat` embeds strictly positively into `OrderedField F`. -/
theorem m78_natCast_pos : ∀ {n : Nat}, 0 < n → (0 : F) < m78_natCast n
  | 0, h => False.elim (by cases h)
  | 1, _ => by
    show (0 : F) < 0 + 1
    rw [zero_add]
    exact m78_unit_pos_ne_div.1
  | n + 2, _ => by
    show (0 : F) < m78_natCast (n + 1) + 1
    exact add_pos (m78_natCast_pos (Nat.zero_lt_succ n)) m78_unit_pos_ne_div.1

/-- Every positive `Nat` embeds as a non-zero scalar in `OrderedField F`. -/
theorem m78_natCast_ne_zero {n : Nat} (hn : 0 < n) : (m78_natCast n : F) ≠ 0 :=
  ne_of_gt (m78_natCast_pos hn)

/-- Strict order preservation `a < b → m78_natCast a < m78_natCast b`. -/
theorem m78_natCast_strict_mono {a b : Nat} (hab : a < b) :
    (m78_natCast a : F) < m78_natCast b := by
  have h_pos_nat : 0 < b - a := Nat.sub_pos_of_lt hab
  have h_decomp : a + (b - a) = b := Nat.add_sub_of_le (Nat.le_of_lt hab)
  have h_cast : (m78_natCast (a + (b - a)) : F) = m78_natCast a + m78_natCast (b - a) :=
    m78_natCast_add a (b - a)
  rw [h_decomp] at h_cast
  have h_pos : (0 : F) < m78_natCast (b - a) := m78_natCast_pos h_pos_nat
  have h_lt := OrderedField.add_lt_add_left h_pos (m78_natCast a)
  rw [add_zero, ← h_cast] at h_lt
  exact h_lt

/-- Cross-multiplication equality for embedded natural fractions:
    `a * d = c * b → a / b = c / d`. -/
theorem m78_natRatio_eq {a b c d : Nat}
    (hb : 0 < b) (hd : 0 < d) (h_cross : a * d = c * b) :
    (m78_natCast a : F) / m78_natCast b = m78_natCast c / m78_natCast d := by
  have hb_ne : (m78_natCast b : F) ≠ 0 := m78_natCast_ne_zero hb
  have hd_ne : (m78_natCast d : F) ≠ 0 := m78_natCast_ne_zero hd
  calc (m78_natCast a : F) / m78_natCast b
    _ = (m78_natCast a * m78_natCast d) / (m78_natCast b * m78_natCast d) :=
        (m78_scale_div_scale (m78_natCast a) (m78_natCast b) (m78_natCast d) hb_ne hd_ne).symm
    _ = (m78_natCast (a * d)) / (m78_natCast b * m78_natCast d) := by
        rw [← m78_natCast_mul a d]
    _ = (m78_natCast (c * b)) / (m78_natCast d * m78_natCast b) := by
        rw [h_cross, mul_comm (m78_natCast b) (m78_natCast d)]
    _ = (m78_natCast c * m78_natCast b) / (m78_natCast d * m78_natCast b) := by
        rw [m78_natCast_mul c b]
    _ = (m78_natCast c : F) / m78_natCast d :=
        m78_scale_div_scale (m78_natCast c) (m78_natCast d) (m78_natCast b) hd_ne hb_ne

/-- Exact addition of embedded natural fractions:
    `a / b + c / d = (a * d + c * b) / (b * d)`. -/
theorem m78_natRatio_add {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) :
    (m78_natCast a : F) / m78_natCast b + m78_natCast c / m78_natCast d =
      m78_natCast (a * d + c * b) / m78_natCast (b * d) := by
  have hb_ne : (m78_natCast b : F) ≠ 0 := m78_natCast_ne_zero hb
  have hd_ne : (m78_natCast d : F) ≠ 0 := m78_natCast_ne_zero hd
  have h1 : (m78_natCast a : F) / m78_natCast b =
      m78_natCast (a * d) / m78_natCast (b * d) := by
    rw [m78_natCast_mul a d, m78_natCast_mul b d]
    exact (m78_scale_div_scale _ _ _ hb_ne hd_ne).symm
  have h2 : (m78_natCast c : F) / m78_natCast d =
      m78_natCast (c * b) / m78_natCast (b * d) := by
    rw [m78_natCast_mul c b, Nat.mul_comm b d, m78_natCast_mul d b]
    exact (m78_scale_div_scale _ _ _ hd_ne hb_ne).symm
  rw [h1, h2, (m78_div_add_sub_same _ _ _).1, ← m78_natCast_add]

/-- Strict cross-multiplication inequality for embedded natural fractions:
    `a * d < c * b → a / b < c / d`. -/
theorem m78_natRatio_lt {a b c d : Nat}
    (hb : 0 < b) (hd : 0 < d) (h_cross : a * d < c * b) :
    (m78_natCast a : F) / m78_natCast b < m78_natCast c / m78_natCast d := by
  have hb_ne : (m78_natCast b : F) ≠ 0 := m78_natCast_ne_zero hb
  have hd_ne : (m78_natCast d : F) ≠ 0 := m78_natCast_ne_zero hd
  have hbd_pos : (0 : F) < m78_natCast (b * d) :=
    m78_natCast_pos (Nat.mul_pos hb hd)
  have h1 : (m78_natCast a : F) / m78_natCast b =
      m78_natCast (a * d) / m78_natCast (b * d) := by
    rw [m78_natCast_mul a d, m78_natCast_mul b d]
    exact (m78_scale_div_scale _ _ _ hb_ne hd_ne).symm
  have h2 : (m78_natCast c : F) / m78_natCast d =
      m78_natCast (c * b) / m78_natCast (b * d) := by
    rw [m78_natCast_mul c b, Nat.mul_comm b d, m78_natCast_mul d b]
    exact (m78_scale_div_scale _ _ _ hd_ne hb_ne).symm
  rw [h1, h2, div_eq_mul_inv, div_eq_mul_inv]
  exact mul_lt_mul_of_pos_right (m78_natCast_strict_mono h_cross) (inv_pos hbd_pos)

/-- Positivity of `m78_pow x n` for `x > 0`. -/
theorem m78_pow_pos {x : F} (hx : (0 : F) < x) : ∀ (n : Nat), (0 : F) < m78_pow x n
  | 0 => m78_unit_pos_ne_div.1
  | n + 1 => OrderedField.mul_pos (m78_pow_pos hx n) hx

/-- Exponent addition law `m78_pow x (a + b) = m78_pow x a * m78_pow x b`. -/
theorem m78_pow_add (x : F) (a : Nat) : ∀ (b : Nat),
    m78_pow x (a + b) = m78_pow x a * m78_pow x b
  | 0 => (mul_one (m78_pow x a)).symm
  | b + 1 => by
    show m78_pow x (a + b) * x = m78_pow x a * (m78_pow x b * x)
    rw [m78_pow_add x a b, mul_assoc]

/-- Compatibility of `m78_natCast` with `m78_natPow` and `m78_pow`. -/
theorem m78_natCast_pow (base : Nat) : ∀ (k : Nat),
    (m78_natCast (m78_natPow base k) : F) = m78_pow (m78_natCast base) k
  | 0 => zero_add (1 : F)
  | k + 1 => by
    show (m78_natCast (m78_natPow base k * base) : F) =
      m78_pow (m78_natCast base) k * m78_natCast base
    rw [m78_natCast_mul, m78_natCast_pow base k]

/-- Reciprocal power cancellation `m78_pow x n * m78_pow (inv x) n = 1` for `x ≠ 0`. -/
theorem m78_pow_inv_mul_cancel {x : F} (hx : x ≠ 0) : ∀ (n : Nat),
    m78_pow x n * m78_pow (inv x) n = 1
  | 0 => one_mul 1
  | n + 1 => by
    calc (m78_pow x n * x) * (m78_pow (inv x) n * inv x)
      _ = (m78_pow x n * m78_pow (inv x) n) * (x * inv x) :=
          mul_mul_mul_comm _ _ _ _
      _ = 1 * 1 := by rw [m78_pow_inv_mul_cancel hx n, mul_inv_cancel hx]
      _ = 1 := one_mul 1

/-- Strict exponential growth `a < b → m78_pow x a < m78_pow x b` whenever `1 < x`. -/
theorem m78_pow_strict_mono_exp {x : F} (hx : (1 : F) < x) :
    ∀ {a b : Nat}, a < b → m78_pow x a < m78_pow x b := by
  have hx_pos : (0 : F) < x := OrderedField.lt_trans m78_unit_pos_ne_div.1 hx
  have h_gt_one : ∀ k : Nat, (1 : F) < m78_pow x (k + 1) := by
    intro k
    induction k with
    | zero =>
      show (1 : F) < 1 * x
      rw [one_mul]
      exact hx
    | succ k ih =>
      show (1 : F) < m78_pow x (k + 1) * x
      have h2 : m78_pow x (k + 1) * 1 < m78_pow x (k + 1) * x :=
        mul_lt_mul_of_pos_left hx (m78_pow_pos hx_pos (k + 1))
      rw [mul_one] at h2
      exact OrderedField.lt_trans ih h2
  intro a b hab
  have h_sub_pos : 0 < b - a := Nat.sub_pos_of_lt hab
  cases h_diff : b - a with
  | zero =>
    rw [h_diff] at h_sub_pos
    exact False.elim (by cases h_sub_pos)
  | succ k =>
    have hb_eq : b = a + (k + 1) := by
      rw [← h_diff]
      exact (Nat.add_sub_of_le (Nat.le_of_lt hab)).symm
    rw [hb_eq, m78_pow_add]
    have h_step := mul_lt_mul_of_pos_left (h_gt_one k) (m78_pow_pos hx_pos a)
    rw [mul_one] at h_step
    exact h_step

/-! ### Section 78.2: Breaking 3D Euclidean Nearest-Neighbor Spatial Bounds via `D`-Dimensional Hypercube PCB Lattices -/

/-- Simple cubic nearest-neighbor coordination number `2 * d` in `d` Euclidean dimensions. -/
def m78_cubicCoordDegree (d : Nat) : Nat :=
  2 * d

/-- Vertex count `V(D) = 2^D` of a `D`-dimensional hypercube circuit `Q_D`. -/
def m78_hypercubeVertices (D : Nat) : Nat :=
  m78_natPow2 D

/-- Inductive multi-layer PCB synthesis edge count `E(D)` of `Q_D`:
    two parallel copies of `Q_d` (`2 * E(d)` traces) linked by `2^d` inter-subcube bus traces. -/
def m78_hypercubeEdges : Nat → Nat
  | 0 => 0
  | d + 1 => 2 * m78_hypercubeEdges d + m78_natPow2 d

/-- Closed-form edge count `D * 2^(D - 1)` for `Q_D` (`0` at `D = 0`, `(d + 1) * 2^d` at `D = d + 1`). -/
def m78_hypercubeEdgesClosed : Nat → Nat
  | 0 => 0
  | d + 1 => (d + 1) * m78_natPow2 d

/-- Euclidean `d ≤ 3` simple cubic nearest-neighbor coordination is capped at `2 * d ≤ 6`. -/
theorem m78_euclidean_3d_cubic_coordination_cap {d : Nat} (hd : d ≤ 3) :
    m78_cubicCoordDegree d ≤ 6 :=
  Nat.mul_le_mul_left 2 hd

/-- Inductive equivalence between recursive multi-layer PCB construction and `D * 2^(D - 1)`. -/
theorem m78_hypercube_edges_closed_form : ∀ (D : Nat),
    m78_hypercubeEdges D = m78_hypercubeEdgesClosed D
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    have ih := m78_hypercube_edges_closed_form (k + 1)
    show 2 * m78_hypercubeEdges (k + 1) + m78_natPow2 (k + 1) =
      (k + 2) * m78_natPow2 (k + 1)
    rw [ih]
    show 2 * ((k + 1) * m78_natPow2 k) + 2 * m78_natPow2 k =
      ((k + 1) + 1) * (2 * m78_natPow2 k)
    calc 2 * ((k + 1) * m78_natPow2 k) + 2 * m78_natPow2 k
      _ = (k + 1) * (2 * m78_natPow2 k) + 1 * (2 * m78_natPow2 k) := by
          rw [← Nat.mul_assoc 2 (k + 1) (m78_natPow2 k),
              Nat.mul_comm 2 (k + 1),
              Nat.mul_assoc (k + 1) 2 (m78_natPow2 k),
              Nat.one_mul (2 * m78_natPow2 k)]
      _ = ((k + 1) + 1) * (2 * m78_natPow2 k) :=
          (Nat.add_mul (k + 1) 1 (2 * m78_natPow2 k)).symm

/-- Exact inductive degree-sum handshaking identity `2 * E(D) = D * V(D)` for `Q_D`. -/
theorem m78_hypercube_handshaking_identity : ∀ (D : Nat),
    2 * m78_hypercubeEdges D = D * m78_hypercubeVertices D
  | 0 => rfl
  | d + 1 => by
    rw [m78_hypercube_edges_closed_form (d + 1)]
    show 2 * ((d + 1) * m78_natPow2 d) = (d + 1) * (2 * m78_natPow2 d)
    rw [← Nat.mul_assoc 2 (d + 1) (m78_natPow2 d),
        Nat.mul_comm 2 (d + 1),
        Nat.mul_assoc (d + 1) 2 (m78_natPow2 d)]

/-- **Flagship Theorem 78.1 (`invented_m78_euclidean_3d_nearest_neighbor_coordination_bound_vs_hypercube`)**:
    Whereas any simple cubic nearest-neighbor lattice in `d ≤ 3` Euclidean spatial dimensions
    caps coordination degree at `2 * d ≤ 6` (and `2 * 2 = 4` in `2D`), a `D`-dimensional hypercube
    circuit `Q_D` synthesized via multi-layer PCB traces achieves `V(D) = 2^D` vertices,
    `E(D) = D * 2^(D - 1)` edges (`V(4) = 16, E(4) = 32` for a `4D` Tesseract;
    `V(5) = 32, E(5) = 80` for a `5D` Penteract; `V(7) = 128, E(7) = 448` for a `7D` Hepteract),
    satisfies exact handshaking `2 * E(D) = D * V(D)`, and achieves arbitrarily large
    synthetic coordination dimension `D > B` beyond `6`! -/
theorem invented_m78_euclidean_3d_nearest_neighbor_coordination_bound_vs_hypercube :
    (∀ d : Nat, d ≤ 3 → m78_cubicCoordDegree d ≤ 6) ∧
    (∀ D : Nat,
      m78_hypercubeVertices D = m78_natPow2 D ∧
      m78_hypercubeEdges D = m78_hypercubeEdgesClosed D ∧
      2 * m78_hypercubeEdges D = D * m78_hypercubeVertices D) ∧
    (m78_hypercubeVertices 4 = 16 ∧ m78_hypercubeEdges 4 = 32) ∧
    (m78_hypercubeVertices 5 = 32 ∧ m78_hypercubeEdges 5 = 80) ∧
    (∀ B : Nat, ∃ D : Nat, B < D ∧ 6 < D ∧ 2 * m78_hypercubeEdges D = D * m78_hypercubeVertices D) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d hd
    exact m78_euclidean_3d_cubic_coordination_cap hd
  · intro D
    exact ⟨rfl, m78_hypercube_edges_closed_form D, m78_hypercube_handshaking_identity D⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · intro B
    refine ⟨B + 7, ?_, ?_, m78_hypercube_handshaking_identity (B + 7)⟩
    · exact Nat.lt_add_of_pos_right (by decide)
    · exact Nat.lt_of_lt_of_le (by decide : 6 < 7) (Nat.le_add_left 7 B)

/-! ### Section 78.3: Out-of-This-World Dimensionality Paradox — Hypercube Antipodal `R_eff(D)` Collapse -/

/-- Exact antipodal effective resistance shell sum on a unit-resistor (`R_0`) `D`-dimensional hypercube `Q_D`:
    `R_eff(D) = ∑_{k=0}^{D-1} R_0 / (D * binom(D - 1, k))`. -/
def m78_hypercubeShellSum {F : Type u} [OrderedField F] (D : Nat) (R_0 : F) : F :=
  match D with
  | 0 => 0
  | d + 1 => finSum (d + 1) (fun k => R_0 / m78_natCast ((d + 1) * m78_binom d k.val))

/-- Pascal absorption identity `(k + 1) * binom(d + 1, k + 1) = (d + 1) * binom(d, k)`:
    the `k + 1` incoming branches at each of `binom(d + 1, k + 1)` nodes in shell `k + 1`
    total `(d + 1) * binom(d, k)` inter-shell edges. -/
theorem m78_binom_absorption : ∀ (d k : Nat),
    (k + 1) * m78_binom (d + 1) (k + 1) = (d + 1) * m78_binom d k
  | 0, 0 => rfl
  | 0, k + 1 => by
    have h0 : ∀ m : Nat, m78_binom 0 (m + 1) = 0 := fun _ => rfl
    show (k + 2) * (m78_binom 0 (k + 1) + m78_binom 0 (k + 2)) = 1 * 0
    rw [h0 k, h0 (k + 1), Nat.mul_zero, Nat.mul_zero]
  | d + 1, 0 => by
    have h1 : ∀ n : Nat, m78_binom n 1 = n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        show m78_binom n 0 + m78_binom n 1 = n + 1
        have h_z : ∀ m : Nat, m78_binom m 0 = 1 := by
          intro m; cases m <;> rfl
        rw [h_z n, ih, Nat.add_comm 1 n]
    show 1 * (m78_binom (d + 1) 0 + m78_binom (d + 1) 1) = (d + 2) * 1
    have hz : m78_binom (d + 1) 0 = 1 := rfl
    rw [hz, h1 (d + 1), Nat.one_mul, Nat.mul_one, Nat.add_comm 1 (d + 1)]
  | d + 1, j + 1 => by
    have ih1 := m78_binom_absorption d j
    have ih2 := m78_binom_absorption d (j + 1)
    show (j + 2) * (m78_binom (d + 1) (j + 1) + m78_binom (d + 1) (j + 2)) =
      (d + 2) * (m78_binom d j + m78_binom d (j + 1))
    calc (j + 2) * (m78_binom (d + 1) (j + 1) + m78_binom (d + 1) (j + 2))
      _ = (j + 2) * m78_binom (d + 1) (j + 1) + (j + 2) * m78_binom (d + 1) (j + 2) :=
          Nat.mul_add _ _ _
      _ = ((j + 1) * m78_binom (d + 1) (j + 1) + 1 * m78_binom (d + 1) (j + 1)) +
            (j + 2) * m78_binom (d + 1) (j + 2) := by
          rw [← Nat.add_mul (j + 1) 1 (m78_binom (d + 1) (j + 1))]
      _ = ((d + 1) * m78_binom d j + 1 * (m78_binom d j + m78_binom d (j + 1))) +
            (d + 1) * m78_binom d (j + 1) := by
          rw [ih1, ih2]; rfl
      _ = ((d + 1) * m78_binom d j + (d + 1) * m78_binom d (j + 1)) +
            1 * (m78_binom d j + m78_binom d (j + 1)) := by
          rw [Nat.add_assoc ((d + 1) * m78_binom d j),
              Nat.add_comm (1 * (m78_binom d j + m78_binom d (j + 1)))
                           ((d + 1) * m78_binom d (j + 1)),
              ← Nat.add_assoc]
      _ = (d + 1) * (m78_binom d j + m78_binom d (j + 1)) +
            1 * (m78_binom d j + m78_binom d (j + 1)) := by
          rw [← Nat.mul_add (d + 1)]
      _ = (d + 2) * (m78_binom d j + m78_binom d (j + 1)) :=
          (Nat.add_mul (d + 1) 1 _).symm

/-- General Hamming-shell KCL balance across arbitrary dimension `D = d + 2`:
    at any interior shell `k + 1` (`1 ≤ k + 1 ≤ d + 1`), each of the `binom(D, k + 1)` nodes has
    `k + 1` incoming edges from shell `k` (each carrying `I / (D * binom(D - 1, k))`) and
    `D - (k + 1)` outgoing edges to shell `k + 2` (each carrying `I / (D * binom(D - 1, k + 1))`),
    whose net KCL node divergence vanishes identically! -/
theorem m78_hypercube_general_shell_kcl_balance
    (d k : Nat) (I : F)
    (h_in_pos : 0 < (d + 2) * m78_binom (d + 1) k)
    (h_out_pos : 0 < (d + 2) * m78_binom (d + 1) (k + 1))
    (h_out_edges : (d + 1 - k) * m78_binom (d + 2) (k + 1) =
      (d + 2) * m78_binom (d + 1) (k + 1)) :
    (m78_natCast (k + 1) : F) * (I / m78_natCast ((d + 2) * m78_binom (d + 1) k)) -
      m78_natCast (d + 1 - k) * (I / m78_natCast ((d + 2) * m78_binom (d + 1) (k + 1))) = 0 := by
  have h_in_edges : (k + 1) * m78_binom (d + 2) (k + 1) =
      (d + 2) * m78_binom (d + 1) k := m78_binom_absorption (d + 1) k
  have h_b_pos : 0 < m78_binom (d + 2) (k + 1) := by
    cases hb : m78_binom (d + 2) (k + 1) with
    | zero =>
      rw [hb, Nat.mul_zero] at h_in_edges
      rw [← h_in_edges] at h_in_pos
      exact False.elim (by cases h_in_pos)
    | succ m => exact Nat.zero_lt_succ m
  have hb_ne : (m78_natCast (m78_binom (d + 2) (k + 1)) : F) ≠ 0 :=
    m78_natCast_ne_zero h_b_pos
  have hk1_ne : (m78_natCast (k + 1) : F) ≠ 0 :=
    m78_natCast_ne_zero (Nat.zero_lt_succ k)
  have hdk_pos : 0 < d + 1 - k := by
    cases hd : d + 1 - k with
    | zero =>
      rw [hd, Nat.zero_mul] at h_out_edges
      rw [← h_out_edges] at h_out_pos
      exact False.elim (by cases h_out_pos)
    | succ m => exact Nat.zero_lt_succ m
  have hdk_ne : (m78_natCast (d + 1 - k) : F) ≠ 0 := m78_natCast_ne_zero hdk_pos
  have h_cancel_left : ∀ (u c b : F), c ≠ 0 → b ≠ 0 → c * (u / (c * b)) = u / b := by
    intro u c b hc hb
    apply eq_of_mul_right_cancel hb
    calc (c * (u / (c * b))) * b
      _ = (c * b) * (u / (c * b)) := by
          rw [mul_assoc c _ b, mul_comm (u / (c * b)) b, ← mul_assoc c b _]
      _ = u := mul_div_cancel_left u (mul_ne_zero hc hb)
      _ = (u / b) * b := (div_mul_cancel u hb).symm
  have h_lhs :
      (m78_natCast (k + 1) : F) * (I / m78_natCast ((d + 2) * m78_binom (d + 1) k)) =
      I / m78_natCast (m78_binom (d + 2) (k + 1)) := by
    rw [← h_in_edges, m78_natCast_mul (k + 1) (m78_binom (d + 2) (k + 1))]
    exact h_cancel_left I _ _ hk1_ne hb_ne
  have h_rhs :
      (m78_natCast (d + 1 - k) : F) * (I / m78_natCast ((d + 2) * m78_binom (d + 1) (k + 1))) =
      I / m78_natCast (m78_binom (d + 2) (k + 1)) := by
    rw [← h_out_edges, m78_natCast_mul (d + 1 - k) (m78_binom (d + 2) (k + 1))]
    exact h_cancel_left I _ _ hdk_ne hb_ne
  rw [h_lhs, h_rhs, sub_self]

/-- Exact antipodal effective resistance for `D = 1` (`R_0`) and `D = 2` (`(1/2 + 1/2) * R_0 = R_0`). -/
theorem m78_hypercube_reff_d1_d2_exact (R_0 : F) :
    m78_hypercubeShellSum 1 R_0 = R_0 ∧
    m78_hypercubeShellSum 2 R_0 = ((1 : F) / 2 + (1 : F) / 2) * R_0 ∧
    m78_hypercubeShellSum 2 R_0 = R_0 := by
  have h_c1 : (m78_natCast 1 : F) = 1 := zero_add 1
  have h_c2 : (m78_natCast 2 : F) = 2 := by
    show ((0 : F) + 1) + 1 = 1 + 1
    rw [zero_add]
  have hd1 : m78_hypercubeShellSum 1 R_0 = R_0 := by
    show (0 : F) + R_0 / m78_natCast 1 = R_0
    rw [zero_add, h_c1, m78_unit_pos_ne_div.2.2]
  have hd2_exp : m78_hypercubeShellSum 2 R_0 = ((1 : F) / 2 + (1 : F) / 2) * R_0 := by
    show ((0 : F) + R_0 / m78_natCast 2) + R_0 / m78_natCast 2 =
      ((1 : F) / 2 + (1 : F) / 2) * R_0
    rw [zero_add, h_c2, (m78_div_add_sub_same R_0 0 2).2.2, ← add_mul]
  have hd2 : m78_hypercubeShellSum 2 R_0 = R_0 := by
    rw [hd2_exp, (m78_div_add_sub_same _ _ _).1]
    have h22 : ((1 : F) + 1) / 2 = 1 := by
      calc ((1 : F) + 1) / 2
        _ = (1 * (2 : F)) / 2 := by rw [one_mul]; rfl
        _ = 1 := mul_div_cancel_right 1 two_ne_zero
    rw [h22, one_mul]
  exact ⟨hd1, hd2_exp, hd2⟩

/-- Exact antipodal effective resistance for `D = 3` (`3D` cube):
    `R_eff(3) = (1/3 + 1/6 + 1/3) * R_0 = (5 / 6) * R_0`. -/
theorem m78_hypercube_reff_d3_exact (R_0 : F) :
    m78_hypercubeShellSum 3 R_0 =
      (((1 : F) / m78_natCast 3 + (1 : F) / m78_natCast 6) + (1 : F) / m78_natCast 3) * R_0 ∧
    m78_hypercubeShellSum 3 R_0 = (m78_natCast 5 / m78_natCast 6) * R_0 := by
  have h_c1 : (1 : F) = m78_natCast 1 := (zero_add 1).symm
  have h_exp : m78_hypercubeShellSum 3 R_0 =
      (((1 : F) / m78_natCast 3 + (1 : F) / m78_natCast 6) + (1 : F) / m78_natCast 3) * R_0 := by
    show (((0 : F) + R_0 / m78_natCast 3) + R_0 / m78_natCast 6) + R_0 / m78_natCast 3 =
      (((1 : F) / m78_natCast 3 + (1 : F) / m78_natCast 6) + (1 : F) / m78_natCast 3) * R_0
    rw [zero_add,
        (m78_div_add_sub_same R_0 0 (m78_natCast 3)).2.2,
        (m78_div_add_sub_same R_0 0 (m78_natCast 6)).2.2,
        ← add_mul, ← add_mul]
  have h_sum :
      (((1 : F) / m78_natCast 3 + (1 : F) / m78_natCast 6) + (1 : F) / m78_natCast 3) =
        m78_natCast 5 / m78_natCast 6 := by
    rw [h_c1,
        m78_natRatio_add (by decide : 0 < 3) (by decide : 0 < 6),
        m78_natRatio_add (by decide : 0 < 18) (by decide : 0 < 3)]
    exact m78_natRatio_eq (by decide : 0 < 54) (by decide : 0 < 6) rfl
  refine ⟨h_exp, ?_⟩
  rw [h_exp, h_sum]

/-- Exact antipodal effective resistance for `D = 4` (`4D` Tesseract):
    `R_eff(4) = (1/4 + 1/12 + 1/12 + 1/4) * R_0 = (2 / 3) * R_0`. -/
theorem m78_hypercube_reff_d4_tesseract_exact (R_0 : F) :
    m78_hypercubeShellSum 4 R_0 =
      ((((1 : F) / m78_natCast 4 + (1 : F) / m78_natCast 12) +
        (1 : F) / m78_natCast 12) + (1 : F) / m78_natCast 4) * R_0 ∧
    m78_hypercubeShellSum 4 R_0 = (m78_natCast 2 / m78_natCast 3) * R_0 := by
  have h_c1 : (1 : F) = m78_natCast 1 := (zero_add 1).symm
  have h_exp : m78_hypercubeShellSum 4 R_0 =
      ((((1 : F) / m78_natCast 4 + (1 : F) / m78_natCast 12) +
        (1 : F) / m78_natCast 12) + (1 : F) / m78_natCast 4) * R_0 := by
    show ((((0 : F) + R_0 / m78_natCast 4) + R_0 / m78_natCast 12) +
          R_0 / m78_natCast 12) + R_0 / m78_natCast 4 = _
    rw [zero_add,
        (m78_div_add_sub_same R_0 0 (m78_natCast 4)).2.2,
        (m78_div_add_sub_same R_0 0 (m78_natCast 12)).2.2,
        ← add_mul, ← add_mul, ← add_mul]
  have h_sum :
      ((((1 : F) / m78_natCast 4 + (1 : F) / m78_natCast 12) +
        (1 : F) / m78_natCast 12) + (1 : F) / m78_natCast 4) =
        m78_natCast 2 / m78_natCast 3 := by
    rw [h_c1,
        m78_natRatio_add (by decide : 0 < 4) (by decide : 0 < 12),
        m78_natRatio_add (by decide : 0 < 48) (by decide : 0 < 12),
        m78_natRatio_add (by decide : 0 < 576) (by decide : 0 < 4)]
    exact m78_natRatio_eq (by decide : 0 < 2304) (by decide : 0 < 3) rfl
  refine ⟨h_exp, ?_⟩
  rw [h_exp, h_sum]

/-- Exact antipodal effective resistance for `D = 5` (`5D` Penteract):
    `R_eff(5) = (1/5 + 1/20 + 1/30 + 1/20 + 1/5) * R_0 = (8 / 15) * R_0`. -/
theorem m78_hypercube_reff_d5_penteract_exact (R_0 : F) :
    m78_hypercubeShellSum 5 R_0 =
      (((((1 : F) / m78_natCast 5 + (1 : F) / m78_natCast 20) +
         (1 : F) / m78_natCast 30) + (1 : F) / m78_natCast 20) +
         (1 : F) / m78_natCast 5) * R_0 ∧
    m78_hypercubeShellSum 5 R_0 = (m78_natCast 8 / m78_natCast 15) * R_0 := by
  have h_c1 : (1 : F) = m78_natCast 1 := (zero_add 1).symm
  have h_exp : m78_hypercubeShellSum 5 R_0 =
      (((((1 : F) / m78_natCast 5 + (1 : F) / m78_natCast 20) +
         (1 : F) / m78_natCast 30) + (1 : F) / m78_natCast 20) +
         (1 : F) / m78_natCast 5) * R_0 := by
    show (((((0 : F) + R_0 / m78_natCast 5) + R_0 / m78_natCast 20) +
          R_0 / m78_natCast 30) + R_0 / m78_natCast 20) + R_0 / m78_natCast 5 = _
    rw [zero_add,
        (m78_div_add_sub_same R_0 0 (m78_natCast 5)).2.2,
        (m78_div_add_sub_same R_0 0 (m78_natCast 20)).2.2,
        (m78_div_add_sub_same R_0 0 (m78_natCast 30)).2.2,
        ← add_mul, ← add_mul, ← add_mul, ← add_mul]
  have h_sum :
      (((((1 : F) / m78_natCast 5 + (1 : F) / m78_natCast 20) +
         (1 : F) / m78_natCast 30) + (1 : F) / m78_natCast 20) +
         (1 : F) / m78_natCast 5) =
        m78_natCast 8 / m78_natCast 15 := by
    rw [h_c1,
        m78_natRatio_add (by decide : 0 < 5) (by decide : 0 < 20),
        m78_natRatio_add (by decide : 0 < 100) (by decide : 0 < 30),
        m78_natRatio_add (by decide : 0 < 3000) (by decide : 0 < 20),
        m78_natRatio_add (by decide : 0 < 60000) (by decide : 0 < 5)]
    exact m78_natRatio_eq (by decide : 0 < 300000) (by decide : 0 < 15) rfl
  refine ⟨h_exp, ?_⟩
  rw [h_exp, h_sum]

/-- **Flagship Theorem 78.2 (`invented_m78_hypercube_antipodal_effective_resistance_exact_dimensional_collapse`)**:
    **Out-of-This-World Dimensionality Paradox!** On a unit-resistor (`R_0 > 0`) `D`-dimensional
    hypercube `Q_D`, even though the corner-to-corner Manhattan path distance from `0...0` to `1...1`
    grows strictly (`1 < 2 < 3 < 4 < 5`), the proliferation of parallel Hamming-shell pathways collapses
    the exact antipodal effective resistance strictly downward:
    `R_eff(5) = (8/15) R_0 < R_eff(4) = (2/3) R_0 < R_eff(3) = (5/6) R_0 < R_eff(2) = R_0 = R_eff(1)`! -/
theorem invented_m78_hypercube_antipodal_effective_resistance_exact_dimensional_collapse
    {R_0 : F} (hR : (0 : F) < R_0) :
    m78_hypercubeShellSum 1 R_0 = R_0 ∧
    m78_hypercubeShellSum 2 R_0 = R_0 ∧
    m78_hypercubeShellSum 3 R_0 = (m78_natCast 5 / m78_natCast 6) * R_0 ∧
    m78_hypercubeShellSum 4 R_0 = (m78_natCast 2 / m78_natCast 3) * R_0 ∧
    m78_hypercubeShellSum 5 R_0 = (m78_natCast 8 / m78_natCast 15) * R_0 ∧
    m78_hypercubeShellSum 5 R_0 < m78_hypercubeShellSum 4 R_0 ∧
    m78_hypercubeShellSum 4 R_0 < m78_hypercubeShellSum 3 R_0 ∧
    m78_hypercubeShellSum 3 R_0 < m78_hypercubeShellSum 2 R_0 := by
  have hd12 := m78_hypercube_reff_d1_d2_exact R_0
  have hd3 := (m78_hypercube_reff_d3_exact R_0).2
  have hd4 := (m78_hypercube_reff_d4_tesseract_exact R_0).2
  have hd5 := (m78_hypercube_reff_d5_penteract_exact R_0).2
  have h54 : m78_hypercubeShellSum 5 R_0 < m78_hypercubeShellSum 4 R_0 := by
    rw [hd5, hd4]
    exact mul_lt_mul_of_pos_right
      (m78_natRatio_lt (by decide : 0 < 15) (by decide : 0 < 3) (by decide : 8 * 3 < 2 * 15))
      hR
  have h43 : m78_hypercubeShellSum 4 R_0 < m78_hypercubeShellSum 3 R_0 := by
    rw [hd4, hd3]
    exact mul_lt_mul_of_pos_right
      (m78_natRatio_lt (by decide : 0 < 3) (by decide : 0 < 6) (by decide : 2 * 6 < 5 * 3))
      hR
  have h32 : m78_hypercubeShellSum 3 R_0 < m78_hypercubeShellSum 2 R_0 := by
    rw [hd3, hd12.2.2]
    have h1_ratio : ((m78_natCast 1 : F) / m78_natCast 1) * R_0 = R_0 := by
      have hc1 : (m78_natCast 1 : F) = 1 := zero_add 1
      rw [hc1, m78_unit_pos_ne_div.2.2, one_mul]
    have h_lt := mul_lt_mul_of_pos_right
      (m78_natRatio_lt (by decide : 0 < 6) (by decide : 0 < 1) (by decide : 5 * 1 < 1 * 6))
      hR
    rw [h1_ratio] at h_lt
    exact h_lt
  exact ⟨hd12.1, hd12.2.2, hd3, hd4, hd5, h54, h43, h32⟩

/-! ### Section 78.4: Explicit `16`-Node `4D` Tesseract KCL/KVL Potential Field Verification -/

/-- Convert a Boolean coordinate `b ∈ {false, true}` to `{0, 1}`. -/
def m78_boolToNat (b : Bool) : Nat :=
  if b then 1 else 0

/-- Hamming weight `w ∈ {0, 1, 2, 3, 4}` of a `4D` Tesseract vertex `(b1, b2, b3, b4)`. -/
def m78_tesseractWeight4 (b1 b2 b3 b4 : Bool) : Nat :=
  m78_boolToNat b1 + m78_boolToNat b2 + m78_boolToNat b3 + m78_boolToNat b4

/-- Exact normalized shell potential numerator `num(w) ∈ {8, 5, 4, 3, 0}` on the `4D` Tesseract:
    `v = (num(w) / 8) * V_0` (`w = 0 ↦ V_0`, `w = 1 ↦ 5/8 V_0`, `w = 2 ↦ 4/8 V_0`,
    `w = 3 ↦ 3/8 V_0`, `w = 4 ↦ 0`). -/
def m78_tesseractShellNumerator : Nat → Nat
  | 0 => 8
  | 1 => 5
  | 2 => 4
  | 3 => 3
  | _ => 0

/-- Explicit `16`-node potential assignment `v(b1, b2, b3, b4)` on the `4D` Tesseract `Q_4`. -/
def m78_tesseractPotential {F : Type u} [OrderedField F]
    (V_0 : F) (b1 b2 b3 b4 : Bool) : F :=
  (m78_natCast (m78_tesseractShellNumerator (m78_tesseractWeight4 b1 b2 b3 b4)) /
    m78_natCast 8) * V_0

/-- Sum of voltage differences `∑_{j=1}^4 (v(u) - v(u ⊕ e_j))` out of `4D` Tesseract vertex `u`. -/
def m78_tesseractPotentialLaplacian4 {F : Type u} [OrderedField F]
    (v : Bool → Bool → Bool → Bool → F) (b1 b2 b3 b4 : Bool) : F :=
  ((v b1 b2 b3 b4 - v (!b1) b2 b3 b4) + (v b1 b2 b3 b4 - v b1 (!b2) b3 b4)) +
    ((v b1 b2 b3 b4 - v b1 b2 (!b3) b4) + (v b1 b2 b3 b4 - v b1 b2 b3 (!b4)))

/-- Net conductive current `∑_{j=1}^4 (v(u) - v(u ⊕ e_j)) / R_0` leaving `4D` Tesseract node `u`. -/
def m78_tesseractNodeNetCurrent {F : Type u} [OrderedField F]
    (V_0 R_0 : F) (b1 b2 b3 b4 : Bool) : F :=
  m78_tesseractPotentialLaplacian4 (m78_tesseractPotential V_0) b1 b2 b3 b4 / R_0

/-- Exact shell potential drops `(3/8) V_0`, `(1/8) V_0`, `(1/8) V_0`, `(3/8) V_0` summing to `V_0`. -/
theorem m78_tesseract_shell_potential_drops (V_0 : F) :
    m78_tesseractPotential V_0 false false false false = V_0 ∧
    m78_tesseractPotential V_0 true true true true = 0 ∧
    (m78_tesseractPotential V_0 false false false false -
       m78_tesseractPotential V_0 true false false false) +
    (m78_tesseractPotential V_0 true false false false -
       m78_tesseractPotential V_0 true true false false) +
    (m78_tesseractPotential V_0 true true false false -
       m78_tesseractPotential V_0 true true true false) +
    (m78_tesseractPotential V_0 true true true false -
       m78_tesseractPotential V_0 true true true true) = V_0 := by
  have h8_ne : (m78_natCast 8 : F) ≠ 0 := m78_natCast_ne_zero (by decide : 0 < 8)
  have h0000 : m78_tesseractPotential V_0 false false false false = V_0 := by
    unfold m78_tesseractPotential
    show (m78_natCast 8 / m78_natCast 8) * V_0 = V_0
    have h88 : (m78_natCast 8 : F) / m78_natCast 8 = 1 := by
      calc (m78_natCast 8 : F) / m78_natCast 8
        _ = (1 * m78_natCast 8) / m78_natCast 8 := by rw [one_mul]
        _ = 1 := mul_div_cancel_right 1 h8_ne
    rw [h88, one_mul]
  have h1111 : m78_tesseractPotential V_0 true true true true = 0 := by
    unfold m78_tesseractPotential
    show ((0 : F) / m78_natCast 8) * V_0 = 0
    rw [div_eq_mul_inv, zero_mul, zero_mul]
  have h_kvl :
      (m78_tesseractPotential V_0 false false false false -
         m78_tesseractPotential V_0 true false false false) +
      (m78_tesseractPotential V_0 true false false false -
         m78_tesseractPotential V_0 true true false false) +
      (m78_tesseractPotential V_0 true true false false -
         m78_tesseractPotential V_0 true true true false) +
      (m78_tesseractPotential V_0 true true true false -
         m78_tesseractPotential V_0 true true true true) = V_0 := by
    rw [sub_add_sub_cancel, sub_add_sub_cancel, sub_add_sub_cancel, h0000, h1111, sub_zero]
  exact ⟨h0000, h1111, h_kvl⟩

/-- **Flagship Theorem 78.3 (`invented_m78_4d_tesseract_exact_kcl_kvl_potential_field_verification`)**:
    On the `16`-node, `32`-branch `4D` Tesseract `Q_4` with branch resistance `R_0 > 0`:
    1. Every single one of the `14` interior vertices `(b1, b2, b3, b4) ∉ {(0,0,0,0), (1,1,1,1)}`
       satisfies **exact node-by-node KCL** (`∑_{j=1}^4 (v(u) - v(u ⊕ e_j)) = 0` and net current `0`),
    2. Source corner `(0,0,0,0)` injects exact total current `I_in = ((3 / 2) * V_0) / R_0`,
    3. Antipodal sink corner `(1,1,1,1)` extracts exact matching current `-I_in` (`I_out = I_in`),
       directly certifying `V_0 = ((2 / 3) * R_0) * I_in` (`R_eff(4) = (2 / 3) * R_0`)! -/
theorem invented_m78_4d_tesseract_exact_kcl_kvl_potential_field_verification
    (V_0 : F) {R_0 : F} (hR : (0 : F) < R_0) :
    (∀ b1 b2 b3 b4 : Bool,
      ¬ (b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false) →
      ¬ (b1 = true ∧ b2 = true ∧ b3 = true ∧ b4 = true) →
      m78_tesseractPotentialLaplacian4 (m78_tesseractPotential V_0) b1 b2 b3 b4 = 0 ∧
      m78_tesseractNodeNetCurrent V_0 R_0 b1 b2 b3 b4 = 0) ∧
    m78_tesseractNodeNetCurrent V_0 R_0 false false false false =
      ((m78_natCast 3 / m78_natCast 2) * V_0) / R_0 ∧
    m78_tesseractNodeNetCurrent V_0 R_0 true true true true =
      -(((m78_natCast 3 / m78_natCast 2) * V_0) / R_0) ∧
    ((m78_natCast 2 / m78_natCast 3) * R_0) *
      (((m78_natCast 3 / m78_natCast 2) * V_0) / R_0) = V_0 := by
  have hR_ne : R_0 ≠ 0 := ne_of_gt hR
  have h_add_div := fun x y : F => (m78_div_add_sub_same x y (m78_natCast 8)).1
  have h_sub_div := fun x y : F => (m78_div_add_sub_same x y (m78_natCast 8)).2.1
  have h_diff_num : ∀ a b : Nat,
      (m78_natCast a / m78_natCast 8) * V_0 - (m78_natCast b / m78_natCast 8) * V_0 =
      ((m78_natCast a - m78_natCast b) / m78_natCast 8) * V_0 := by
    intro a b
    rw [← sub_mul, h_sub_div]
  have h_lap_zero_of_sum : ∀ a n1 n2 n3 n4 : Nat,
      a + a + a + a = n1 + n2 + n3 + n4 →
      ((((m78_natCast a / m78_natCast 8) * V_0 - (m78_natCast n1 / m78_natCast 8) * V_0) +
        ((m78_natCast a / m78_natCast 8) * V_0 - (m78_natCast n2 / m78_natCast 8) * V_0)) +
       (((m78_natCast a / m78_natCast 8) * V_0 - (m78_natCast n3 / m78_natCast 8) * V_0) +
        ((m78_natCast a / m78_natCast 8) * V_0 - (m78_natCast n4 / m78_natCast 8) * V_0))) = 0 := by
    intro a n1 n2 n3 n4 h_eq
    rw [h_diff_num a n1, h_diff_num a n2, h_diff_num a n3, h_diff_num a n4,
        ← add_mul, ← add_mul, ← add_mul,
        h_add_div, h_add_div, h_add_div,
        sub_add_sub_comm, sub_add_sub_comm, sub_add_sub_comm,
        ← m78_natCast_add a a, ← m78_natCast_add (a + a) (a + a),
        ← Nat.add_assoc (a + a) a a,
        ← m78_natCast_add n1 n2, ← m78_natCast_add n3 n4,
        ← m78_natCast_add (n1 + n2) (n3 + n4), ← Nat.add_assoc (n1 + n2) n3 n4,
        h_eq, sub_self, div_eq_mul_inv, zero_mul, zero_mul]
  have h_interior :
      ∀ b1 b2 b3 b4 : Bool,
        ¬ (b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false) →
        ¬ (b1 = true ∧ b2 = true ∧ b3 = true ∧ b4 = true) →
        m78_tesseractPotentialLaplacian4 (m78_tesseractPotential V_0) b1 b2 b3 b4 = 0 ∧
        m78_tesseractNodeNetCurrent V_0 R_0 b1 b2 b3 b4 = 0 := by
    intro b1 b2 b3 b4 h_not_src h_not_dst
    have h_lap : m78_tesseractPotentialLaplacian4 (m78_tesseractPotential V_0) b1 b2 b3 b4 = 0 := by
      cases b1 <;> cases b2 <;> cases b3 <;> cases b4
      · exact False.elim (h_not_src ⟨rfl, rfl, rfl, rfl⟩)
      · exact h_lap_zero_of_sum 5 4 4 4 8 rfl
      · exact h_lap_zero_of_sum 5 4 4 8 4 rfl
      · exact h_lap_zero_of_sum 4 3 3 5 5 rfl
      · exact h_lap_zero_of_sum 5 4 8 4 4 rfl
      · exact h_lap_zero_of_sum 4 3 5 3 5 rfl
      · exact h_lap_zero_of_sum 4 3 5 5 3 rfl
      · exact h_lap_zero_of_sum 3 0 4 4 4 rfl
      · exact h_lap_zero_of_sum 5 8 4 4 4 rfl
      · exact h_lap_zero_of_sum 4 5 3 3 5 rfl
      · exact h_lap_zero_of_sum 4 5 3 5 3 rfl
      · exact h_lap_zero_of_sum 3 4 0 4 4 rfl
      · exact h_lap_zero_of_sum 4 5 5 3 3 rfl
      · exact h_lap_zero_of_sum 3 4 4 0 4 rfl
      · exact h_lap_zero_of_sum 3 4 4 4 0 rfl
      · exact False.elim (h_not_dst ⟨rfl, rfl, rfl, rfl⟩)
    refine ⟨h_lap, ?_⟩
    unfold m78_tesseractNodeNetCurrent
    rw [h_lap, div_eq_mul_inv, zero_mul]
  have h_src :
      m78_tesseractNodeNetCurrent V_0 R_0 false false false false =
        ((m78_natCast 3 / m78_natCast 2) * V_0) / R_0 := by
    unfold m78_tesseractNodeNetCurrent m78_tesseractPotentialLaplacian4 m78_tesseractPotential
    show (((((m78_natCast 8 / m78_natCast 8) * V_0 - (m78_natCast 5 / m78_natCast 8) * V_0) +
            ((m78_natCast 8 / m78_natCast 8) * V_0 - (m78_natCast 5 / m78_natCast 8) * V_0)) +
           (((m78_natCast 8 / m78_natCast 8) * V_0 - (m78_natCast 5 / m78_natCast 8) * V_0) +
            ((m78_natCast 8 / m78_natCast 8) * V_0 - (m78_natCast 5 / m78_natCast 8) * V_0))) / R_0) =
      ((m78_natCast 3 / m78_natCast 2) * V_0) / R_0
    have h85 : (m78_natCast 8 : F) - m78_natCast 5 = m78_natCast 3 := by
      have h53 : (m78_natCast 5 : F) + m78_natCast 3 = m78_natCast 8 :=
        (m78_natCast_add 5 3).symm
      rw [← h53, add_comm (m78_natCast 5) (m78_natCast 3), add_sub_cancel]
    rw [h_diff_num 8 5, h85, ← add_mul, ← add_mul,
        h_add_div, h_add_div,
        ← m78_natCast_add 3 3, ← m78_natCast_add 6 6,
        m78_natRatio_eq (by decide : 0 < 8) (by decide : 0 < 2) (by decide : 12 * 2 = 3 * 8)]
  have h_dst :
      m78_tesseractNodeNetCurrent V_0 R_0 true true true true =
        -(((m78_natCast 3 / m78_natCast 2) * V_0) / R_0) := by
    unfold m78_tesseractNodeNetCurrent m78_tesseractPotentialLaplacian4 m78_tesseractPotential
    show (((((m78_natCast 0 / m78_natCast 8) * V_0 - (m78_natCast 3 / m78_natCast 8) * V_0) +
            ((m78_natCast 0 / m78_natCast 8) * V_0 - (m78_natCast 3 / m78_natCast 8) * V_0)) +
           (((m78_natCast 0 / m78_natCast 8) * V_0 - (m78_natCast 3 / m78_natCast 8) * V_0) +
            ((m78_natCast 0 / m78_natCast 8) * V_0 - (m78_natCast 3 / m78_natCast 8) * V_0))) / R_0) =
      -(((m78_natCast 3 / m78_natCast 2) * V_0) / R_0)
    have h03 :
        ((m78_natCast 0 / m78_natCast 8) * V_0 - (m78_natCast 3 / m78_natCast 8) * V_0) =
          -((m78_natCast 3 / m78_natCast 8) * V_0) := by
      have hz : (m78_natCast 0 / m78_natCast 8 : F) * V_0 = 0 := by
        show ((0 : F) / m78_natCast 8) * V_0 = 0
        rw [div_eq_mul_inv, zero_mul, zero_mul]
      rw [hz, sub_eq_add_neg, zero_add]
    rw [h03, ← neg_add, ← neg_add, ← add_mul, ← add_mul,
        h_add_div, h_add_div,
        ← m78_natCast_add 3 3, ← m78_natCast_add 6 6,
        m78_natRatio_eq (by decide : 0 < 8) (by decide : 0 < 2) (by decide : 12 * 2 = 3 * 8),
        div_eq_mul_inv, neg_mul, ← div_eq_mul_inv]
  have h_ohm :
      ((m78_natCast 2 / m78_natCast 3) * R_0) *
        (((m78_natCast 3 / m78_natCast 2) * V_0) / R_0) = V_0 := by
    have h2_ne : (m78_natCast 2 : F) ≠ 0 := m78_natCast_ne_zero (by decide : 0 < 2)
    have h3_ne : (m78_natCast 3 : F) ≠ 0 := m78_natCast_ne_zero (by decide : 0 < 3)
    have h_rec : (m78_natCast 2 : F) / m78_natCast 3 * (m78_natCast 3 / m78_natCast 2) = 1 := by
      calc (m78_natCast 2 : F) / m78_natCast 3 * (m78_natCast 3 / m78_natCast 2)
        _ = ((m78_natCast 2 * inv (m78_natCast 2)) * (m78_natCast 3 * inv (m78_natCast 3))) := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            calc (m78_natCast 2 * inv (m78_natCast 3)) * (m78_natCast 3 * inv (m78_natCast 2))
              _ = (m78_natCast 2 * m78_natCast 3) * (inv (m78_natCast 3) * inv (m78_natCast 2)) :=
                  mul_mul_mul_comm _ _ _ _
              _ = (m78_natCast 2 * m78_natCast 3) * (inv (m78_natCast 2) * inv (m78_natCast 3)) := by
                  rw [mul_comm (inv (m78_natCast 3)) (inv (m78_natCast 2))]
              _ = (m78_natCast 2 * inv (m78_natCast 2)) * (m78_natCast 3 * inv (m78_natCast 3)) :=
                  mul_mul_mul_comm _ _ _ _
        _ = 1 * 1 := by rw [mul_inv_cancel h2_ne, mul_inv_cancel h3_ne]
        _ = 1 := one_mul 1
    calc ((m78_natCast 2 / m78_natCast 3) * R_0) *
          (((m78_natCast 3 / m78_natCast 2) * V_0) / R_0)
      _ = (m78_natCast 2 / m78_natCast 3) *
            (R_0 * (((m78_natCast 3 / m78_natCast 2) * V_0) / R_0)) := mul_assoc _ _ _
      _ = (m78_natCast 2 / m78_natCast 3) * ((m78_natCast 3 / m78_natCast 2) * V_0) := by
            rw [mul_div_cancel_left _ hR_ne]
      _ = ((m78_natCast 2 / m78_natCast 3) * (m78_natCast 3 / m78_natCast 2)) * V_0 :=
            (mul_assoc _ _ _).symm
      _ = V_0 := by rw [h_rec, one_mul]
  exact ⟨h_interior, h_src, h_dst, h_ohm⟩

/-! ### Section 78.5: `4D` Symplectic Dual-Plane Second-Chern Gyrator vs. `3D` Singular Gyrator No-Go -/

/-- `3D` vector `(x, y, z)`. -/
structure m78_Vec3 (F : Type u) where
  x : F
  y : F
  z : F

/-- General `3×3` matrix over `F`. -/
structure m78_Mat3 (F : Type u) where
  a11 : F
  a12 : F
  a13 : F
  a21 : F
  a22 : F
  a23 : F
  a31 : F
  a32 : F
  a33 : F

/-- `4D` synthetic circuit vector `(x, y, z, w)`. -/
structure m78_Vec4 (F : Type u) where
  x : F
  y : F
  z : F
  w : F

/-- General `4×4` matrix over `F`. -/
structure m78_Mat4 (F : Type u) where
  a11 : F
  a12 : F
  a13 : F
  a14 : F
  a21 : F
  a22 : F
  a23 : F
  a24 : F
  a31 : F
  a32 : F
  a33 : F
  a34 : F
  a41 : F
  a42 : F
  a43 : F
  a44 : F

/-- Zero `3D` vector. -/
def m78_zeroVec3 {F : Type u} [OrderedField F] : m78_Vec3 F :=
  ⟨0, 0, 0⟩

/-- `3D` Euclidean dot product `v · i`. -/
def m78_dotVec3 {F : Type u} [OrderedField F] (u v : m78_Vec3 F) : F :=
  (u.x * v.x + u.y * v.y) + u.z * v.z

/-- `3×3` matrix-vector product `M * v`. -/
def m78_mulMat3Vec3 {F : Type u} [OrderedField F] (M : m78_Mat3 F) (v : m78_Vec3 F) : m78_Vec3 F :=
  { x := (M.a11 * v.x + M.a12 * v.y) + M.a13 * v.z
    y := (M.a21 * v.x + M.a22 * v.y) + M.a23 * v.z
    z := (M.a31 * v.x + M.a32 * v.y) + M.a33 * v.z }

/-- Exact general `3×3` cofactor determinant `det(M)`. -/
def m78_det3 {F : Type u} [OrderedField F] (M : m78_Mat3 F) : F :=
  (M.a11 * (M.a22 * M.a33 - M.a23 * M.a32) -
   M.a12 * (M.a21 * M.a33 - M.a23 * M.a31)) +
   M.a13 * (M.a21 * M.a32 - M.a22 * M.a31)

/-- General `3×3` skew-symmetric lossless gyrator matrix `[[0, g3, -g2], [-g3, 0, g1], [g2, -g1, 0]]`. -/
def m78_skewGyrator3D {F : Type u} [OrderedField F] (g1 g2 g3 : F) : m78_Mat3 F :=
  { a11 := 0,   a12 := g3,  a13 := -g2
    a21 := -g3, a22 := 0,   a23 := g1
    a31 := g2,  a32 := -g1, a33 := 0 }

/-- Zero `4D` vector. -/
def m78_zeroVec4 {F : Type u} [OrderedField F] : m78_Vec4 F :=
  ⟨0, 0, 0, 0⟩

/-- `4D` instantaneous power / inner product `v_x i_x + v_y i_y + v_z i_z + v_w i_w`. -/
def m78_dotVec4 {F : Type u} [OrderedField F] (u v : m78_Vec4 F) : F :=
  ((u.x * v.x + u.y * v.y) + u.z * v.z) + u.w * v.w

/-- `4×4` matrix-vector product `M * v`. -/
def m78_mulMat4Vec4 {F : Type u} [OrderedField F] (M : m78_Mat4 F) (v : m78_Vec4 F) : m78_Vec4 F :=
  { x := ((M.a11 * v.x + M.a12 * v.y) + M.a13 * v.z) + M.a14 * v.w
    y := ((M.a21 * v.x + M.a22 * v.y) + M.a23 * v.z) + M.a24 * v.w
    z := ((M.a31 * v.x + M.a32 * v.y) + M.a33 * v.z) + M.a34 * v.w
    w := ((M.a41 * v.x + M.a42 * v.y) + M.a43 * v.z) + M.a44 * v.w }

/-- Transpose `M^T` of a `4×4` matrix. -/
def m78_transposeMat4 {F : Type u} (M : m78_Mat4 F) : m78_Mat4 F :=
  { a11 := M.a11, a12 := M.a21, a13 := M.a31, a14 := M.a41
    a21 := M.a12, a22 := M.a22, a23 := M.a32, a24 := M.a42
    a31 := M.a13, a32 := M.a23, a33 := M.a33, a34 := M.a43
    a41 := M.a14, a42 := M.a24, a43 := M.a34, a44 := M.a44 }

/-- Entrywise negation `-M` of a `4×4` matrix. -/
def m78_negMat4 {F : Type u} [OrderedField F] (M : m78_Mat4 F) : m78_Mat4 F :=
  { a11 := -M.a11, a12 := -M.a12, a13 := -M.a13, a14 := -M.a14
    a21 := -M.a21, a22 := -M.a22, a23 := -M.a23, a24 := -M.a24
    a31 := -M.a31, a32 := -M.a32, a33 := -M.a33, a34 := -M.a34
    a41 := -M.a41, a42 := -M.a42, a43 := -M.a43, a44 := -M.a44 }

/-- Exact general `4×4` Laplace cofactor determinant `det(M)`. -/
def m78_det4 {F : Type u} [OrderedField F] (M : m78_Mat4 F) : F :=
  ((M.a11 * m78_det3 ⟨M.a22, M.a23, M.a24, M.a32, M.a33, M.a34, M.a42, M.a43, M.a44⟩ -
    M.a12 * m78_det3 ⟨M.a21, M.a23, M.a24, M.a31, M.a33, M.a34, M.a41, M.a43, M.a44⟩) +
    M.a13 * m78_det3 ⟨M.a21, M.a22, M.a24, M.a31, M.a32, M.a34, M.a41, M.a42, M.a44⟩) -
    M.a14 * m78_det3 ⟨M.a21, M.a22, M.a23, M.a31, M.a32, M.a33, M.a41, M.a42, M.a43⟩

/-- Exact `4×4` skew-symmetric Pfaffian / Second-Chern flux invariant:
    `Pf(M) = M_12 M_34 - M_13 M_24 + M_14 M_23`. -/
def m78_pfaffian4 {F : Type u} [OrderedField F] (M : m78_Mat4 F) : F :=
  (M.a12 * M.a34 - M.a13 * M.a24) + M.a14 * M.a23

/-- `4D` symplectic dual-plane Hall/gyrator admittance matrix `G_4D(g_xy, g_zw)` coupling
    orthogonal planes `(x, y)` and `(z, w)`:
    `i_x = g_xy v_y, i_y = -g_xy v_x, i_z = g_zw v_w, i_w = -g_zw v_z`. -/
def m78_dualPlaneGyrator4D {F : Type u} [OrderedField F] (g_xy g_zw : F) : m78_Mat4 F :=
  { a11 := 0,     a12 := g_xy, a13 := 0,     a14 := 0
    a21 := -g_xy, a22 := 0,    a23 := 0,     a24 := 0
    a31 := 0,     a32 := 0,    a33 := 0,     a34 := g_zw
    a41 := 0,     a42 := 0,    a43 := -g_zw, a44 := 0 }

/-- Explicit symplectic inverse impedance operator `Z_4D = G_4D(-1/g_xy, -1/g_zw)`. -/
def m78_dualPlaneImpedance4D {F : Type u} [OrderedField F] (g_xy g_zw : F) : m78_Mat4 F :=
  m78_dualPlaneGyrator4D (-(inv g_xy)) (-(inv g_zw))

/-- Exact componentwise evaluation of `m78_dualPlaneGyrator4D g_xy g_zw * v`. -/
theorem m78_dual_plane_gyrator_apply (g_xy g_zw : F) (v : m78_Vec4 F) :
    m78_mulMat4Vec4 (m78_dualPlaneGyrator4D g_xy g_zw) v =
      ⟨g_xy * v.y, (-g_xy) * v.x, g_zw * v.w, (-g_zw) * v.z⟩ := by
  unfold m78_mulMat4Vec4 m78_dualPlaneGyrator4D
  have h1 : (((0 : F) * v.x + g_xy * v.y) + 0 * v.z) + 0 * v.w = g_xy * v.y := by
    rw [zero_mul, zero_add, zero_mul, add_zero, zero_mul, add_zero]
  have h2 : (((-g_xy) * v.x + (0 : F) * v.y) + 0 * v.z) + 0 * v.w = (-g_xy) * v.x := by
    rw [zero_mul, add_zero, zero_mul, add_zero, zero_mul, add_zero]
  have h3 : (((0 : F) * v.x + 0 * v.y) + 0 * v.z) + g_zw * v.w = g_zw * v.w := by
    rw [zero_mul, zero_mul, add_zero, zero_mul, add_zero, zero_add]
  have h4 : (((0 : F) * v.x + 0 * v.y) + (-g_zw) * v.z) + 0 * v.w = (-g_zw) * v.z := by
    rw [zero_mul, zero_mul, add_zero, zero_add, zero_mul, add_zero]
  rw [h1, h2, h3, h4]

/-- Exact two-sided symplectic invertibility `Z_4D (G_4D v) = v` and `G_4D (Z_4D i) = i`
    whenever both synthetic Hall planes carry non-zero flux (`g_xy ≠ 0, g_zw ≠ 0`). -/
theorem m78_dual_plane_gyrator_symplectic_inverse
    {g_xy g_zw : F} (hxy : g_xy ≠ 0) (hzw : g_zw ≠ 0) (v : m78_Vec4 F) :
    m78_mulMat4Vec4 (m78_dualPlaneImpedance4D g_xy g_zw)
      (m78_mulMat4Vec4 (m78_dualPlaneGyrator4D g_xy g_zw) v) = v ∧
    m78_mulMat4Vec4 (m78_dualPlaneGyrator4D g_xy g_zw)
      (m78_mulMat4Vec4 (m78_dualPlaneImpedance4D g_xy g_zw) v) = v := by
  unfold m78_dualPlaneImpedance4D
  cases v with
  | mk vx vy vz vw =>
    refine ⟨?_, ?_⟩
    · rw [m78_dual_plane_gyrator_apply g_xy g_zw,
          m78_dual_plane_gyrator_apply (-(inv g_xy)) (-(inv g_zw))]
      show m78_Vec4.mk
             ((-(inv g_xy)) * ((-g_xy) * vx))
             ((-(-(inv g_xy))) * (g_xy * vy))
             ((-(inv g_zw)) * ((-g_zw) * vz))
             ((-(-(inv g_zw))) * (g_zw * vw)) = m78_Vec4.mk vx vy vz vw
      rw [neg_neg, neg_neg,
          ← mul_assoc (-(inv g_xy)) (-g_xy) vx,
          neg_mul_neg (inv g_xy) g_xy, inv_mul_cancel hxy, one_mul,
          ← mul_assoc (inv g_xy) g_xy vy, inv_mul_cancel hxy, one_mul,
          ← mul_assoc (-(inv g_zw)) (-g_zw) vz,
          neg_mul_neg (inv g_zw) g_zw, inv_mul_cancel hzw, one_mul,
          ← mul_assoc (inv g_zw) g_zw vw, inv_mul_cancel hzw, one_mul]
    · rw [m78_dual_plane_gyrator_apply (-(inv g_xy)) (-(inv g_zw)),
          m78_dual_plane_gyrator_apply g_xy g_zw]
      show m78_Vec4.mk
             (g_xy * ((-(-(inv g_xy))) * vx))
             ((-g_xy) * ((-(inv g_xy)) * vy))
             (g_zw * ((-(-(inv g_zw))) * vz))
             ((-g_zw) * ((-(inv g_zw)) * vw)) = m78_Vec4.mk vx vy vz vw
      rw [neg_neg, neg_neg,
          ← mul_assoc g_xy (inv g_xy) vx, mul_inv_cancel hxy, one_mul,
          ← mul_assoc (-g_xy) (-(inv g_xy)) vy,
          neg_mul_neg g_xy (inv g_xy), mul_inv_cancel hxy, one_mul,
          ← mul_assoc g_zw (inv g_zw) vz, mul_inv_cancel hzw, one_mul,
          ← mul_assoc (-g_zw) (-(inv g_zw)) vw,
          neg_mul_neg g_zw (inv g_zw), mul_inv_cancel hzw, one_mul]

/-- **Flagship Theorem 78.4 (`invented_m78_4d_symplectic_dual_plane_second_chern_gyrator_cell`)**:
    In `4D` synthetic circuit space `(v_x, v_y, v_z, v_w)`, coupling two orthogonal Hall/gyrator planes
    `G_4D = m78_dualPlaneGyrator4D g_xy g_zw` achieves:
    1. Exact `4D` lossless zero power dissipation `v_x i_x + v_y i_y + v_z i_z + v_w i_w = 0`,
    2. Exact `4D` skew-symmetry `G_4D^T = - G_4D`,
    3. Exact `4D` Second-Chern / Pfaffian topological invariant `Pf(G_4D) = g_xy * g_zw`,
    4. Exact `4×4` determinant factorization `det(G_4D) = sq (g_xy * g_zw) = sq (Pf(G_4D)) > 0`
       whenever both synthetic fluxes are non-zero (`g_xy ≠ 0, g_zw ≠ 0`) — creating a fully
       invertible non-degenerate Second-Chern bulk response impossible in `3D`! -/
theorem invented_m78_4d_symplectic_dual_plane_second_chern_gyrator_cell
    (g_xy g_zw : F) (v : m78_Vec4 F) :
    m78_dotVec4 v (m78_mulMat4Vec4 (m78_dualPlaneGyrator4D g_xy g_zw) v) = 0 ∧
    m78_transposeMat4 (m78_dualPlaneGyrator4D g_xy g_zw) =
      m78_negMat4 (m78_dualPlaneGyrator4D g_xy g_zw) ∧
    m78_pfaffian4 (m78_dualPlaneGyrator4D g_xy g_zw) = g_xy * g_zw ∧
    m78_det4 (m78_dualPlaneGyrator4D g_xy g_zw) = sq (g_xy * g_zw) ∧
    (g_xy ≠ 0 → g_zw ≠ 0 →
      (0 : F) < m78_det4 (m78_dualPlaneGyrator4D g_xy g_zw)) := by
  have h_power :
      m78_dotVec4 v (m78_mulMat4Vec4 (m78_dualPlaneGyrator4D g_xy g_zw) v) = 0 := by
    rw [m78_dual_plane_gyrator_apply]
    unfold m78_dotVec4
    show ((v.x * (g_xy * v.y) + v.y * ((-g_xy) * v.x)) + v.z * (g_zw * v.w)) +
           v.w * ((-g_zw) * v.z) = 0
    rw [neg_mul g_xy v.x, mul_neg v.y (g_xy * v.x),
        ← mul_assoc v.x g_xy v.y, mul_comm v.x g_xy, mul_assoc g_xy v.x v.y,
        ← mul_assoc v.y g_xy v.x, mul_comm v.y g_xy, mul_assoc g_xy v.y v.x,
        mul_comm v.y v.x, add_neg_cancel, zero_add,
        neg_mul g_zw v.z, mul_neg v.w (g_zw * v.z),
        ← mul_assoc v.z g_zw v.w, mul_comm v.z g_zw, mul_assoc g_zw v.z v.w,
        ← mul_assoc v.w g_zw v.z, mul_comm v.w g_zw, mul_assoc g_zw v.w v.z,
        mul_comm v.w v.z, add_neg_cancel]
  have h_skew :
      m78_transposeMat4 (m78_dualPlaneGyrator4D g_xy g_zw) =
        m78_negMat4 (m78_dualPlaneGyrator4D g_xy g_zw) := by
    unfold m78_transposeMat4 m78_negMat4 m78_dualPlaneGyrator4D
    rw [neg_zero, neg_neg, neg_neg]
  have h_pf :
      m78_pfaffian4 (m78_dualPlaneGyrator4D g_xy g_zw) = g_xy * g_zw := by
    unfold m78_pfaffian4 m78_dualPlaneGyrator4D
    show (g_xy * g_zw - (0 : F) * 0) + 0 * 0 = g_xy * g_zw
    rw [zero_mul, sub_zero, add_zero]
  have h_det :
      m78_det4 (m78_dualPlaneGyrator4D g_xy g_zw) = sq (g_xy * g_zw) := by
    unfold m78_det4 m78_dualPlaneGyrator4D
    show (((0 : F) * m78_det3 ⟨0, 0, 0, 0, 0, g_zw, 0, -g_zw, 0⟩ -
           g_xy * m78_det3 ⟨-g_xy, 0, 0, 0, 0, g_zw, 0, -g_zw, 0⟩) +
           0 * m78_det3 ⟨-g_xy, 0, 0, 0, 0, g_zw, 0, 0, 0⟩) -
           0 * m78_det3 ⟨-g_xy, 0, 0, 0, 0, 0, 0, 0, -g_zw⟩ =
         sq (g_xy * g_zw)
    rw [zero_mul, zero_mul, zero_mul, sub_zero, add_zero]
    have hm2 :
        m78_det3 ⟨-g_xy, 0, 0, 0, 0, g_zw, 0, -g_zw, 0⟩ = (-g_xy) * (g_zw * g_zw) := by
      unfold m78_det3
      show ((-g_xy) * ((0 : F) * 0 - g_zw * (-g_zw)) - 0 * (0 * 0 - g_zw * 0)) +
             0 * (0 * (-g_zw) - 0 * 0) = (-g_xy) * (g_zw * g_zw)
      rw [zero_mul, zero_mul, zero_mul, sub_zero, add_zero,
          mul_neg g_zw g_zw, sub_eq_add_neg 0 (-(g_zw * g_zw)), neg_neg, zero_add]
    rw [hm2, sub_eq_add_neg 0 _, zero_add,
        neg_mul g_xy (g_zw * g_zw), mul_neg g_xy (g_xy * (g_zw * g_zw)), neg_neg,
        ← mul_assoc g_xy g_xy (g_zw * g_zw)]
    unfold sq
    exact mul_mul_mul_comm g_xy g_xy g_zw g_zw
  refine ⟨h_power, h_skew, h_pf, h_det, ?_⟩
  intro hxy hzw
  rw [h_det]
  exact sq_pos_of_ne_zero (mul_ne_zero hxy hzw)

/-- Every `3D` skew-symmetric gyrator `G_3D` is lossless (`v · (G_3D v) = 0`). -/
theorem m78_3d_skew_gyrator_zero_power (g1 g2 g3 : F) (v : m78_Vec3 F) :
    m78_dotVec3 v (m78_mulMat3Vec3 (m78_skewGyrator3D g1 g2 g3) v) = 0 := by
  unfold m78_dotVec3 m78_mulMat3Vec3 m78_skewGyrator3D
  show (v.x * ((0 * v.x + g3 * v.y) + (-g2) * v.z) +
        v.y * (((-g3) * v.x + 0 * v.y) + g1 * v.z)) +
        v.z * ((g2 * v.x + (-g1) * v.y) + 0 * v.z) = 0
  rw [zero_mul, zero_add, zero_mul, add_zero, zero_mul, add_zero,
      mul_add, mul_add, mul_add,
      neg_mul g2 v.z, mul_neg v.x (g2 * v.z),
      neg_mul g3 v.x, mul_neg v.y (g3 * v.x),
      neg_mul g1 v.y, mul_neg v.z (g1 * v.y),
      ← mul_assoc v.x g3 v.y, mul_comm v.x g3, mul_assoc g3 v.x v.y,
      ← mul_assoc v.y g3 v.x, mul_comm v.y g3, mul_assoc g3 v.y v.x, mul_comm v.y v.x,
      ← mul_assoc v.x g2 v.z, mul_comm v.x g2, mul_assoc g2 v.x v.z,
      ← mul_assoc v.z g2 v.x, mul_comm v.z g2, mul_assoc g2 v.z v.x, mul_comm v.z v.x,
      ← mul_assoc v.y g1 v.z, mul_comm v.y g1, mul_assoc g1 v.y v.z,
      ← mul_assoc v.z g1 v.y, mul_comm v.z g1, mul_assoc g1 v.z v.y, mul_comm v.z v.y]
  calc ((g3 * (v.x * v.y) + -(g2 * (v.x * v.z))) + (-(g3 * (v.x * v.y)) + g1 * (v.y * v.z))) +
         (g2 * (v.x * v.z) + -(g1 * (v.y * v.z)))
    _ = ((g3 * (v.x * v.y) + -(g3 * (v.x * v.y))) + (-(g2 * (v.x * v.z)) + g1 * (v.y * v.z))) +
          (g2 * (v.x * v.z) + -(g1 * (v.y * v.z))) := by
        rw [add_add_add_comm (g3 * (v.x * v.y)) (-(g2 * (v.x * v.z)))
                             (-(g3 * (v.x * v.y))) (g1 * (v.y * v.z))]
    _ = (-(g2 * (v.x * v.z)) + g2 * (v.x * v.z)) + (g1 * (v.y * v.z) + -(g1 * (v.y * v.z))) := by
        rw [add_neg_cancel, zero_add, add_add_add_comm]
    _ = 0 := by rw [neg_add_cancel, add_neg_cancel, add_zero]

/-- **Flagship Theorem 78.5 (`invented_m78_3d_skew_symmetric_gyrator_singular_determinant_nogo`)**:
    **`3D` vs. `4D` Topological Dimensionality Dichotomy**:
    1. **Every** `3×3` skew-symmetric lossless gyrator matrix `G_3D(g1, g2, g3)` in `3D` has
       identically **zero determinant** (`det G_3D = 0`) AND annihilates the magnetic-axis vector
       `(g1, g2, g3)` (`G_3D * (g1, g2, g3) = (0, 0, 0)`, giving a non-trivial nullvector for any
       non-zero flux `(g1, g2, g3) ≠ 0`),
    2. By contrast, in `4D`, the dual-plane symplectic gyrator `G_4D(g_xy, g_zw)` (`g_xy, g_zw ≠ 0`)
       has strictly positive determinant `sq (g_xy * g_zw) > 0` and **trivial kernel**
       (`G_4D * v = 0 ↔ v = 0`)! -/
theorem invented_m78_3d_skew_symmetric_gyrator_singular_determinant_nogo
    (g1 g2 g3 : F) {g_xy g_zw : F} (hxy : g_xy ≠ 0) (hzw : g_zw ≠ 0) :
    m78_det3 (m78_skewGyrator3D g1 g2 g3) = 0 ∧
    m78_mulMat3Vec3 (m78_skewGyrator3D g1 g2 g3) ⟨g1, g2, g3⟩ = m78_zeroVec3 ∧
    (∀ v : m78_Vec4 F,
      m78_mulMat4Vec4 (m78_dualPlaneGyrator4D g_xy g_zw) v = m78_zeroVec4 ↔
      v = m78_zeroVec4) := by
  have h_det3 : m78_det3 (m78_skewGyrator3D g1 g2 g3) = 0 := by
    unfold m78_det3 m78_skewGyrator3D
    show ((0 : F) * (0 * 0 - g1 * (-g1)) - g3 * ((-g3) * 0 - g1 * g2)) +
           (-g2) * ((-g3) * (-g1) - 0 * g2) = 0
    rw [zero_mul, mul_zero, zero_mul, sub_zero,
        sub_eq_add_neg 0 (g1 * g2), zero_add,
        mul_neg g3 (g1 * g2), sub_eq_add_neg 0 (-(g3 * (g1 * g2))), neg_neg, zero_add,
        neg_mul_neg g3 g1, neg_mul g2 (g3 * g1),
        ← mul_assoc g2 g3 g1, mul_comm g2 g3, mul_assoc g3 g2 g1, mul_comm g2 g1,
        add_neg_cancel]
  have h_null3 :
      m78_mulMat3Vec3 (m78_skewGyrator3D g1 g2 g3) ⟨g1, g2, g3⟩ = m78_zeroVec3 := by
    unfold m78_mulMat3Vec3 m78_skewGyrator3D m78_zeroVec3
    have hc1 : ((0 : F) * g1 + g3 * g2) + (-g2) * g3 = 0 := by
      rw [zero_mul, zero_add, neg_mul, mul_comm g2 g3, add_neg_cancel]
    have hc2 : ((-g3) * g1 + (0 : F) * g2) + g1 * g3 = 0 := by
      rw [zero_mul, add_zero, neg_mul, mul_comm g3 g1, neg_add_cancel]
    have hc3 : (g2 * g1 + (-g1) * g2) + (0 : F) * g3 = 0 := by
      rw [zero_mul, add_zero, neg_mul, mul_comm g1 g2, add_neg_cancel]
    rw [hc1, hc2, hc3]
  have h_zero_map : ∀ a b : F,
      m78_mulMat4Vec4 (m78_dualPlaneGyrator4D a b) m78_zeroVec4 = m78_zeroVec4 := by
    intro a b
    rw [m78_dual_plane_gyrator_apply]
    unfold m78_zeroVec4
    show m78_Vec4.mk (a * 0) ((-a) * 0) (b * 0) ((-b) * 0) = m78_Vec4.mk 0 0 0 0
    rw [mul_zero, mul_zero, mul_zero, mul_zero]
  have h_ker4 :
      ∀ v : m78_Vec4 F,
        m78_mulMat4Vec4 (m78_dualPlaneGyrator4D g_xy g_zw) v = m78_zeroVec4 ↔
        v = m78_zeroVec4 := by
    intro v
    constructor
    · intro hv0
      have h_inv := (m78_dual_plane_gyrator_symplectic_inverse hxy hzw v).1
      rw [hv0] at h_inv
      unfold m78_dualPlaneImpedance4D at h_inv
      rw [h_zero_map] at h_inv
      exact h_inv.symm
    · intro hv
      rw [hv]
      exact h_zero_map g_xy g_zw
  exact ⟨h_det3, h_null3, h_ker4⟩

/-! ### Section 78.6: `4D` Topological Hexadecapole `0D` Hyper-Corner Zero Mode & `(C_2 / C_1)^(8 K)` Gain -/

/-- `4D` topological hexadecapole corner mode `v(n1, n2, n3, n4) = (-r)^(n1 + n2 + n3 + n4) * v_0`. -/
def m78_hexadecapoleMode {F : Type u} [OrderedField F]
    (r v_0 : F) (n1 n2 n3 n4 : Nat) : F :=
  m78_pow (-r) (n1 + n2 + n3 + n4) * v_0

/-- Exact 4-axis tensor-product factorization of the `4D` hexadecapole zero mode. -/
theorem m78_hexadecapole_tensor_factorization
    (r v_0 : F) (n1 n2 n3 n4 : Nat) :
    m78_hexadecapoleMode r v_0 n1 n2 n3 n4 =
      (((m78_pow (-r) n1 * m78_pow (-r) n2) * m78_pow (-r) n3) * m78_pow (-r) n4) * v_0 := by
  unfold m78_hexadecapoleMode
  rw [m78_pow_add (-r) (n1 + n2 + n3) n4,
      m78_pow_add (-r) (n1 + n2) n3,
      m78_pow_add (-r) n1 n2]

/-- Simultaneous 4-axis SSH dimer KCL zero-mode annihilation along all four synthetic axes `(x, y, z, w)`. -/
theorem m78_hexadecapole_4axis_ssh_zero_mode
    (C_1 : F) {C_2 : F} (hC2 : C_2 ≠ 0) (v_0 : F) (n1 n2 n3 n4 : Nat) :
    let r := C_1 / C_2
    C_1 * m78_hexadecapoleMode r v_0 n1 n2 n3 n4 +
      C_2 * m78_hexadecapoleMode r v_0 (n1 + 1) n2 n3 n4 = 0 ∧
    C_1 * m78_hexadecapoleMode r v_0 n1 n2 n3 n4 +
      C_2 * m78_hexadecapoleMode r v_0 n1 (n2 + 1) n3 n4 = 0 ∧
    C_1 * m78_hexadecapoleMode r v_0 n1 n2 n3 n4 +
      C_2 * m78_hexadecapoleMode r v_0 n1 n2 (n3 + 1) n4 = 0 ∧
    C_1 * m78_hexadecapoleMode r v_0 n1 n2 n3 n4 +
      C_2 * m78_hexadecapoleMode r v_0 n1 n2 n3 (n4 + 1) = 0 := by
  have h_step_cancel : ∀ M : Nat,
      C_1 * (m78_pow (-(C_1 / C_2)) M * v_0) +
        C_2 * (m78_pow (-(C_1 / C_2)) (M + 1) * v_0) = 0 := by
    intro M
    show C_1 * (m78_pow (-(C_1 / C_2)) M * v_0) +
           C_2 * ((m78_pow (-(C_1 / C_2)) M * (-(C_1 / C_2))) * v_0) = 0
    have h_c2r : C_2 * ((m78_pow (-(C_1 / C_2)) M * (-(C_1 / C_2))) * v_0) =
        -(C_1 * (m78_pow (-(C_1 / C_2)) M * v_0)) := by
      calc C_2 * ((m78_pow (-(C_1 / C_2)) M * (-(C_1 / C_2))) * v_0)
        _ = C_2 * ((-(C_1 / C_2)) * (m78_pow (-(C_1 / C_2)) M * v_0)) := by
            rw [mul_comm (m78_pow (-(C_1 / C_2)) M) (-(C_1 / C_2)), mul_assoc]
        _ = (C_2 * (-(C_1 / C_2))) * (m78_pow (-(C_1 / C_2)) M * v_0) :=
            (mul_assoc _ _ _).symm
        _ = (-C_1) * (m78_pow (-(C_1 / C_2)) M * v_0) := by
            rw [mul_neg C_2 (C_1 / C_2), mul_div_cancel_left C_1 hC2]
        _ = -(C_1 * (m78_pow (-(C_1 / C_2)) M * v_0)) := neg_mul _ _
    rw [h_c2r, add_neg_cancel]
  have hn1 : (n1 + 1) + n2 + n3 + n4 = (n1 + n2 + n3 + n4) + 1 := by
    rw [Nat.add_right_comm n1 1 n2,
        Nat.add_right_comm (n1 + n2) 1 n3,
        Nat.add_right_comm (n1 + n2 + n3) 1 n4]
  have hn2 : n1 + (n2 + 1) + n3 + n4 = (n1 + n2 + n3 + n4) + 1 := by
    rw [← Nat.add_assoc n1 n2 1,
        Nat.add_right_comm (n1 + n2) 1 n3,
        Nat.add_right_comm (n1 + n2 + n3) 1 n4]
  have hn3 : n1 + n2 + (n3 + 1) + n4 = (n1 + n2 + n3 + n4) + 1 := by
    rw [← Nat.add_assoc (n1 + n2) n3 1,
        Nat.add_right_comm (n1 + n2 + n3) 1 n4]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold m78_hexadecapoleMode
    rw [hn1]
    exact h_step_cancel (n1 + n2 + n3 + n4)
  · unfold m78_hexadecapoleMode
    rw [hn2]
    exact h_step_cancel (n1 + n2 + n3 + n4)
  · unfold m78_hexadecapoleMode
    rw [hn3]
    exact h_step_cancel (n1 + n2 + n3 + n4)
  · unfold m78_hexadecapoleMode
    exact h_step_cancel (n1 + n2 + n3 + n4)

/-- **Flagship Theorem 78.6 (`invented_m78_4d_hexadecapole_0d_corner_localized_zero_mode`)**:
    In a `4D` topological hexadecapole circuit lattice with `0 < C_1 < C_2` (`r = C_1 / C_2 ∈ (0, 1)`):
    1. `v(n1, n2, n3, n4) = (-r)^(n1 + n2 + n3 + n4) * v_0` satisfies exact 4-axis SSH KCL zero-mode
       annihilation at every `4D` unit cell,
    2. For `v_0 ≠ 0`, modal energy/impedance weight concentrates at the single `0D` hyper-corner
       `(0, 0, 0, 0)` (`v(0,0,0,0) = v_0`), decaying exponentially along all four synthetic axes,
    3. Across `K` dimer cells per synthetic axis (`(0,0,0,0)` vs. `(K,K,K,K)`), the `4D` corner
       squared-mode impedance amplification equals **`(C_2 / C_1)^(8 * K)`** — squaring the `2D`
       quadrupole gain `(C_2 / C_1)^(4 * K)` and `4th`-powering the `1D` SSH gain `(C_2 / C_1)^(2 * K)`! -/
theorem invented_m78_4d_hexadecapole_0d_corner_localized_zero_mode
    {C_1 C_2 v_0 : F} (hC1 : (0 : F) < C_1) (hC12 : C_1 < C_2) (hv0 : v_0 ≠ 0) (K : Nat) :
    let r := C_1 / C_2
    let g_inv := C_2 / C_1
    m78_hexadecapoleMode r v_0 0 0 0 0 = v_0 ∧
    (∀ n1 n2 n3 n4 : Nat,
      C_1 * m78_hexadecapoleMode r v_0 n1 n2 n3 n4 +
        C_2 * m78_hexadecapoleMode r v_0 (n1 + 1) n2 n3 n4 = 0 ∧
      C_1 * m78_hexadecapoleMode r v_0 n1 n2 n3 n4 +
        C_2 * m78_hexadecapoleMode r v_0 n1 (n2 + 1) n3 n4 = 0 ∧
      C_1 * m78_hexadecapoleMode r v_0 n1 n2 n3 n4 +
        C_2 * m78_hexadecapoleMode r v_0 n1 n2 (n3 + 1) n4 = 0 ∧
      C_1 * m78_hexadecapoleMode r v_0 n1 n2 n3 n4 +
        C_2 * m78_hexadecapoleMode r v_0 n1 n2 n3 (n4 + 1) = 0) ∧
    sq (m78_hexadecapoleMode r v_0 0 0 0 0) / sq (m78_hexadecapoleMode r v_0 K K K K) =
      m78_pow g_inv (8 * K) ∧
    m78_pow g_inv (8 * K) = sq (m78_pow g_inv (4 * K)) ∧
    m78_pow g_inv (8 * K) = sq (sq (m78_pow g_inv (2 * K))) ∧
    (0 < K → (1 : F) < m78_pow g_inv (8 * K)) := by
  have hC2_pos : (0 : F) < C_2 := OrderedField.lt_trans hC1 hC12
  have hC1_ne : C_1 ≠ 0 := ne_of_gt hC1
  have hC2_ne : C_2 ≠ 0 := ne_of_gt hC2_pos
  have h_corner : m78_hexadecapoleMode (C_1 / C_2) v_0 0 0 0 0 = v_0 := by
    unfold m78_hexadecapoleMode
    show (1 : F) * v_0 = v_0
    exact one_mul v_0
  have h_sq_pow : ∀ (x : F) (m : Nat), sq (m78_pow (-x) m) = m78_pow x (2 * m) := by
    intro x m
    induction m with
    | zero =>
      show (1 : F) * 1 = 1
      exact one_mul 1
    | succ m ih =>
      have h2m : 2 * (m + 1) = 2 * m + 2 := rfl
      rw [h2m, m78_pow_add x (2 * m) 2]
      unfold sq at ih ⊢
      calc (m78_pow (-x) m * (-x)) * (m78_pow (-x) m * (-x))
        _ = (m78_pow (-x) m * m78_pow (-x) m) * ((-x) * (-x)) :=
            mul_mul_mul_comm _ _ _ _
        _ = m78_pow x (2 * m) * ((1 * x) * x) := by
            rw [ih, neg_mul_neg, one_mul]
        _ = m78_pow x (2 * m) * m78_pow x 2 := rfl
  have h_rec_rg : (C_1 / C_2) * (C_2 / C_1) = 1 := by
    calc (C_1 / C_2) * (C_2 / C_1)
      _ = (C_1 * inv C_1) * (C_2 * inv C_2) := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          calc (C_1 * inv C_2) * (C_2 * inv C_1)
            _ = (C_1 * C_2) * (inv C_2 * inv C_1) := mul_mul_mul_comm _ _ _ _
            _ = (C_1 * C_2) * (inv C_1 * inv C_2) := by rw [mul_comm (inv C_2) (inv C_1)]
            _ = (C_1 * inv C_1) * (C_2 * inv C_2) := mul_mul_mul_comm _ _ _ _
      _ = 1 * 1 := by rw [mul_inv_cancel hC1_ne, mul_inv_cancel hC2_ne]
      _ = 1 := one_mul 1
  have h_pow_rg : ∀ m : Nat, m78_pow (C_1 / C_2) m * m78_pow (C_2 / C_1) m = 1 := by
    intro m
    induction m with
    | zero => exact one_mul 1
    | succ m ih =>
      calc (m78_pow (C_1 / C_2) m * (C_1 / C_2)) * (m78_pow (C_2 / C_1) m * (C_2 / C_1))
        _ = (m78_pow (C_1 / C_2) m * m78_pow (C_2 / C_1) m) * ((C_1 / C_2) * (C_2 / C_1)) :=
            mul_mul_mul_comm _ _ _ _
        _ = 1 * 1 := by rw [ih, h_rec_rg]
        _ = 1 := one_mul 1
  have h_8k : 2 * (K + K + K + K) = 8 * K := by
    calc 2 * (((K + K) + K) + K)
      _ = 2 * ((K + K) + K) + 2 * K := Nat.mul_add 2 _ K
      _ = (2 * (K + K) + 2 * K) + 2 * K := by rw [Nat.mul_add 2 (K + K) K]
      _ = ((2 * K + 2 * K) + 2 * K) + 2 * K := by rw [Nat.mul_add 2 K K]
      _ = (((2 + 2) + 2) + 2) * K := by
          rw [← Nat.add_mul 2 2 K, ← Nat.add_mul 4 2 K, ← Nat.add_mul 6 2 K]
      _ = 8 * K := rfl
  have h_gain :
      sq (m78_hexadecapoleMode (C_1 / C_2) v_0 0 0 0 0) /
        sq (m78_hexadecapoleMode (C_1 / C_2) v_0 K K K K) =
      m78_pow (C_2 / C_1) (8 * K) := by
    rw [h_corner]
    unfold m78_hexadecapoleMode
    have h_sq_prod :
        sq (m78_pow (-(C_1 / C_2)) (K + K + K + K) * v_0) =
          m78_pow (C_1 / C_2) (8 * K) * sq v_0 := by
      have hp : sq (m78_pow (-(C_1 / C_2)) (K + K + K + K) * v_0) =
          sq (m78_pow (-(C_1 / C_2)) (K + K + K + K)) * sq v_0 := by
        unfold sq
        exact mul_mul_mul_comm _ _ _ _
      rw [hp, h_sq_pow (C_1 / C_2) (K + K + K + K), h_8k]
    rw [h_sq_prod]
    have hv0_sq_ne : sq v_0 ≠ 0 := ne_of_gt (sq_pos_of_ne_zero hv0)
    have hr_pos : (0 : F) < C_1 / C_2 := div_pos hC1 hC2_pos
    have hr_pow_ne : m78_pow (C_1 / C_2) (8 * K) ≠ 0 :=
      ne_of_gt (m78_pow_pos hr_pos (8 * K))
    have h_cancel_v : sq v_0 / (m78_pow (C_1 / C_2) (8 * K) * sq v_0) =
        (1 : F) / m78_pow (C_1 / C_2) (8 * K) := by
      calc sq v_0 / (m78_pow (C_1 / C_2) (8 * K) * sq v_0)
        _ = (1 * sq v_0) / (m78_pow (C_1 / C_2) (8 * K) * sq v_0) := by rw [one_mul]
        _ = (1 : F) / m78_pow (C_1 / C_2) (8 * K) :=
            m78_scale_div_scale 1 _ (sq v_0) hr_pow_ne hv0_sq_ne
    rw [h_cancel_v]
    apply Eq.symm
    apply (eq_div_iff_mul_eq hr_pow_ne).mpr
    exact h_pow_rg (8 * K)
  have h_sq_2d : m78_pow (C_2 / C_1) (8 * K) = sq (m78_pow (C_2 / C_1) (4 * K)) := by
    have h44 : 8 * K = 4 * K + 4 * K := Nat.add_mul 4 4 K
    rw [h44, m78_pow_add]
    rfl
  have h_sq_1d : m78_pow (C_2 / C_1) (8 * K) = sq (sq (m78_pow (C_2 / C_1) (2 * K))) := by
    have h22 : 4 * K = 2 * K + 2 * K := Nat.add_mul 2 2 K
    rw [h_sq_2d, h22, m78_pow_add]
    rfl
  have h_gt1 : 0 < K → (1 : F) < m78_pow (C_2 / C_1) (8 * K) := by
    intro hK
    have hg_gt1 : (1 : F) < C_2 / C_1 := by
      have hm := mul_lt_mul_of_pos_right hC12 (inv_pos hC1)
      rw [mul_inv_cancel hC1_ne, ← div_eq_mul_inv] at hm
      exact hm
    have h8K_pos : 0 < 8 * K := Nat.mul_pos (by decide : 0 < 8) hK
    have h_p0 : (1 : F) = m78_pow (C_2 / C_1) 0 := rfl
    rw [h_p0]
    exact m78_pow_strict_mono_exp hg_gt1 h8K_pos
  exact ⟨h_corner,
         fun n1 n2 n3 n4 => m78_hexadecapole_4axis_ssh_zero_mode C_1 hC2_ne v_0 n1 n2 n3 n4,
         h_gain, h_sq_2d, h_sq_1d, h_gt1⟩

/-! ### Section 78.7: Arbitrary-`D` Hypercube Laplacian Walsh–Hadamard Eigenmode Spectrum -/

/-- Hamming weight `m = |S|` of a `D`-bit subset mask `S : Fin D → Bool`. -/
def m78_hammingWeight : (D : Nat) → (Fin D → Bool) → Nat
  | 0, _ => 0
  | d + 1, S => m78_hammingWeight d (fun i => S (castSuccFin i)) + m78_boolToNat (S (lastFin d))

/-- Bit-flip neighbor `x ⊕ e_j` along axis `j : Fin D` on `Q_D`. -/
def m78_flipBit {D : Nat} (x : Fin D → Bool) (j : Fin D) : Fin D → Bool :=
  fun i => if i = j then !(x i) else x i

/-- Single-bit Walsh sign factor `(-1)^(s · b) ∈ {+1, -1}`. -/
def m78_walshBitFactor {F : Type u} [OrderedField F] (s b : Bool) : F :=
  if s && b then -(1 : F) else 1

/-- `D`-dimensional Walsh–Hadamard parity character `chi_S(x) = ∏_{i < D} (-1)^(S_i x_i) ∈ {+1, -1}`. -/
def m78_walshParity {F : Type u} [OrderedField F] :
    (D : Nat) → (Fin D → Bool) → (Fin D → Bool) → F
  | 0, _, _ => 1
  | d + 1, S, x =>
    m78_walshParity d (fun i => S (castSuccFin i)) (fun i => x (castSuccFin i)) *
      m78_walshBitFactor (S (lastFin d)) (x (lastFin d))

/-- `D`-dimensional hypercube circuit conductance Laplacian `(L_{Q_D} v)(x) = ∑_{j < D} g_0 (v(x) - v(x ⊕ e_j))`. -/
def m78_hypercubeLaplacian {F : Type u} [OrderedField F]
    (D : Nat) (g_0 : F) (v : (Fin D → Bool) → F) (x : Fin D → Bool) : F :=
  finSum D (fun j => g_0 * (v x - v (m78_flipBit x j)))

/-- Every Walsh parity mode satisfies `chi_S(x) ∈ {+1, -1}` and `sq (chi_S(x)) = 1`. -/
theorem m78_walsh_parity_unit_square_and_values :
    ∀ (D : Nat) (S x : Fin D → Bool),
      ((m78_walshParity D S x : F) = 1 ∨ (m78_walshParity D S x : F) = -1) ∧
      sq (m78_walshParity D S x : F) = 1
  | 0, _, _ => ⟨Or.inl rfl, one_mul 1⟩
  | d + 1, S, x => by
    have ih := m78_walsh_parity_unit_square_and_values d
      (fun i => S (castSuccFin i)) (fun i => x (castSuccFin i))
    have h_bf :
        (m78_walshBitFactor (S (lastFin d)) (x (lastFin d)) : F) = 1 ∨
        (m78_walshBitFactor (S (lastFin d)) (x (lastFin d)) : F) = -1 := by
      unfold m78_walshBitFactor
      cases (S (lastFin d)) <;> cases (x (lastFin d))
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have h_val :
        (m78_walshParity (d + 1) S x : F) = 1 ∨ (m78_walshParity (d + 1) S x : F) = -1 := by
      show (m78_walshParity d (fun i => S (castSuccFin i)) (fun i => x (castSuccFin i)) *
              m78_walshBitFactor (S (lastFin d)) (x (lastFin d)) : F) = 1 ∨
           (m78_walshParity d (fun i => S (castSuccFin i)) (fun i => x (castSuccFin i)) *
              m78_walshBitFactor (S (lastFin d)) (x (lastFin d)) : F) = -1
      cases ih.1 with
      | inl h1 =>
        rw [h1, one_mul]
        exact h_bf
      | inr hm1 =>
        rw [hm1]
        cases h_bf with
        | inl hb1 =>
          rw [hb1, mul_one]
          exact Or.inr rfl
        | inr hbm1 =>
          rw [hbm1, neg_mul_neg, one_mul]
          exact Or.inl rfl
    refine ⟨h_val, ?_⟩
    cases h_val with
    | inl h1 =>
      unfold sq; rw [h1, one_mul]
    | inr hm1 =>
      unfold sq; rw [hm1, neg_mul_neg, one_mul]

/-- Exact bit-flip parity rule: flipping bit `j` negates `chi_S(x)` if `S j = true` and leaves
    `chi_S(x)` invariant if `S j = false`. -/
theorem m78_walsh_parity_bit_flip_sign :
    ∀ (D : Nat) (S x : Fin D → Bool) (j : Fin D),
      (m78_walshParity D S (m78_flipBit x j) : F) =
        if S j then -(m78_walshParity D S x) else m78_walshParity D S x
  | 0, _, _, j => False.elim (by cases j.isLt)
  | d + 1, S, x, j => by
    have h_congr :
        ∀ (m : Nat) (S1 S2 x1 x2 : Fin m → Bool),
          (∀ i : Fin m, S1 i = S2 i) →
          (∀ i : Fin m, x1 i = x2 i) →
          (m78_walshParity m S1 x1 : F) = m78_walshParity m S2 x2 := by
      intro m
      induction m with
      | zero => intro _ _ _ _ _ _; rfl
      | succ k ih_c =>
        intro S1 S2 x1 x2 hS hx
        show m78_walshParity k (fun i => S1 (castSuccFin i)) (fun i => x1 (castSuccFin i)) *
               m78_walshBitFactor (S1 (lastFin k)) (x1 (lastFin k)) =
             m78_walshParity k (fun i => S2 (castSuccFin i)) (fun i => x2 (castSuccFin i)) *
               m78_walshBitFactor (S2 (lastFin k)) (x2 (lastFin k))
        rw [ih_c _ _ _ _ (fun i => hS (castSuccFin i)) (fun i => hx (castSuccFin i)),
            hS (lastFin k), hx (lastFin k)]
    show m78_walshParity d (fun i => S (castSuccFin i))
           (fun i => m78_flipBit x j (castSuccFin i)) *
           m78_walshBitFactor (S (lastFin d)) (m78_flipBit x j (lastFin d)) =
         if S j then
           -(m78_walshParity d (fun i => S (castSuccFin i)) (fun i => x (castSuccFin i)) *
             m78_walshBitFactor (S (lastFin d)) (x (lastFin d)))
         else
           m78_walshParity d (fun i => S (castSuccFin i)) (fun i => x (castSuccFin i)) *
             m78_walshBitFactor (S (lastFin d)) (x (lastFin d))
    cases lt_or_eq_of_lt_succ j.isLt with
    | inl hlt =>
      let j' : Fin d := ⟨j.val, hlt⟩
      have hj_eq : j = castSuccFin j' := fin_eq_of_val_eq rfl
      have hlast_ne : lastFin d ≠ j := fun heq =>
        nat_ne_of_lt hlt (congrArg Fin.val heq).symm
      have h_last_flip : m78_flipBit x j (lastFin d) = x (lastFin d) := by
        unfold m78_flipBit
        exact if_neg hlast_ne
      have h_head_congr :
          (m78_walshParity d (fun i => S (castSuccFin i))
             (fun i => m78_flipBit x j (castSuccFin i)) : F) =
          m78_walshParity d (fun i => S (castSuccFin i))
            (m78_flipBit (fun i => x (castSuccFin i)) j') := by
        apply h_congr
        · intro _; rfl
        · intro i
          unfold m78_flipBit
          cases (inferInstance : Decidable (i = j')) with
          | isTrue hij =>
            have hcs : castSuccFin i = j := (congrArg castSuccFin hij).trans hj_eq.symm
            rw [if_pos hcs, if_pos hij]
          | isFalse hij =>
            have hcs : castSuccFin i ≠ j := by
              intro hc
              have hval : i.val = j'.val :=
                congrArg (Fin.val (n := d + 1)) (hc.trans hj_eq)
              exact hij (fin_eq_of_val_eq hval)
            rw [if_neg hcs, if_neg hij]
      rw [h_head_congr, h_last_flip,
          m78_walsh_parity_bit_flip_sign d (fun i => S (castSuccFin i))
            (fun i => x (castSuccFin i)) j',
          hj_eq]
      cases S (castSuccFin j')
      · rfl
      · exact neg_mul _ _
    | inr heq =>
      have hj_last : j = lastFin d := fin_eq_of_val_eq heq
      have h_last_flip : m78_flipBit x j (lastFin d) = !(x (lastFin d)) := by
        unfold m78_flipBit
        exact if_pos hj_last.symm
      have h_head_unchanged :
          (m78_walshParity d (fun i => S (castSuccFin i))
             (fun i => m78_flipBit x j (castSuccFin i)) : F) =
          m78_walshParity d (fun i => S (castSuccFin i)) (fun i => x (castSuccFin i)) := by
        apply h_congr
        · intro _; rfl
        · intro i
          unfold m78_flipBit
          have hne : castSuccFin i ≠ j := fun hc =>
            nat_ne_of_lt i.isLt ((congrArg Fin.val hc).trans heq)
          exact if_neg hne
      rw [h_head_unchanged, h_last_flip, hj_last]
      cases S (lastFin d)
      · have hbf_f : ∀ b : Bool, (m78_walshBitFactor false b : F) = 1 := fun _ => rfl
        rw [hbf_f (!(x (lastFin d))), hbf_f (x (lastFin d))]
        rfl
      · have hbf_t : ∀ b : Bool,
            (m78_walshBitFactor true (!b) : F) = -(m78_walshBitFactor true b) := by
          intro b
          cases b
          · rfl
          · exact (neg_neg 1).symm
        rw [hbf_t (x (lastFin d)), mul_neg]
        rfl

/-- **Flagship Theorem 78.7 (`invented_m78_arbitrary_d_hypercube_laplacian_walsh_eigenmode_spectrum`)**:
    On the `D`-dimensional hypercube circuit `Q_D` with branch conductance `g_0`:
    1. Every Walsh parity mode `chi_S(x) ∈ {+1, -1}` of Hamming weight `m = m78_hammingWeight D S`
       is an **exact eigenmode** of `m78_hypercubeLaplacian D g_0` with eigenvalue `(2 * m * g_0)`:
       `(L_{Q_D} chi_S)(x) = ((2 * m78_natCast m) * g_0) * chi_S(x)`,
    2. The alternating anti-ferromagnetic mode `S_max = (true, ..., true)` (`m = D`) achieves the
       exact upper band-edge eigenvalue `(2 * D * g_0)`, opening a bandwidth proportional to
       synthetic dimension `D` (`g_0 > 0 → D1 < D2 → 2 * D1 * g_0 < 2 * D2 * g_0`)! -/
theorem invented_m78_arbitrary_d_hypercube_laplacian_walsh_eigenmode_spectrum
    (D : Nat) (g_0 : F) (S x : Fin D → Bool) :
    ((m78_walshParity D S x : F) = 1 ∨ (m78_walshParity D S x : F) = -1) ∧
    m78_hypercubeLaplacian D g_0 (m78_walshParity D S) x =
      (((2 : F) * m78_natCast (m78_hammingWeight D S)) * g_0) * m78_walshParity D S x ∧
    m78_hammingWeight D (fun _ => true) = D ∧
    ((0 : F) < g_0 → ∀ {D1 D2 : Nat}, D1 < D2 →
      ((2 : F) * m78_natCast D1) * g_0 < ((2 : F) * m78_natCast D2) * g_0) := by
  have h_vals : (m78_walshParity D S x : F) = 1 ∨ (m78_walshParity D S x : F) = -1 :=
    (m78_walsh_parity_unit_square_and_values (F := F) D S x).1
  have h_sum_bool : ∀ (n : Nat) (f : Fin n → Bool),
      finSum (F := F) n (fun j => if f j then (1 : F) else 0) =
        m78_natCast (m78_hammingWeight n f) := by
    intro n
    induction n with
    | zero =>
      intro _
      show (0 : F) = 0
      rfl
    | succ n ih =>
      intro f
      show finSum n (fun j => if f (castSuccFin j) then (1 : F) else 0) +
             (if f (lastFin n) then (1 : F) else 0) =
           m78_natCast (m78_hammingWeight n (fun j => f (castSuccFin j)) +
                        m78_boolToNat (f (lastFin n)))
      rw [ih (fun j => f (castSuccFin j)), m78_natCast_add]
      cases f (lastFin n)
      · rfl
      · show m78_natCast (m78_hammingWeight n (fun j => f (castSuccFin j))) + 1 =
             m78_natCast (m78_hammingWeight n (fun j => f (castSuccFin j))) + m78_natCast 1
        have hc1 : (m78_natCast 1 : F) = 1 := zero_add 1
        rw [hc1]
  have h_eig :
      m78_hypercubeLaplacian D g_0 (m78_walshParity D S) x =
        (((2 : F) * m78_natCast (m78_hammingWeight D S)) * g_0) * m78_walshParity D S x := by
    unfold m78_hypercubeLaplacian
    have h_term : ∀ j : Fin D,
        g_0 * (m78_walshParity D S x - m78_walshParity D S (m78_flipBit x j)) =
          ((2 : F) * (g_0 * m78_walshParity D S x)) * (if S j then (1 : F) else 0) := by
      intro j
      rw [m78_walsh_parity_bit_flip_sign D S x j]
      cases S j
      · show g_0 * (m78_walshParity D S x - m78_walshParity D S x) =
             ((2 : F) * (g_0 * m78_walshParity D S x)) * 0
        rw [sub_self, mul_zero, mul_zero]
      · show g_0 * (m78_walshParity D S x - (-(m78_walshParity D S x))) =
             ((2 : F) * (g_0 * m78_walshParity D S x)) * 1
        rw [mul_one, sub_eq_add_neg, neg_neg]
        calc g_0 * (m78_walshParity D S x + m78_walshParity D S x)
          _ = g_0 * m78_walshParity D S x + g_0 * m78_walshParity D S x := mul_add _ _ _
          _ = (1 + 1) * (g_0 * m78_walshParity D S x) := by
              rw [add_mul, one_mul]
          _ = (2 : F) * (g_0 * m78_walshParity D S x) := rfl
    rw [finSum_congr h_term, ← mul_finSum D ((2 : F) * (g_0 * m78_walshParity D S x)),
        h_sum_bool D S]
    calc ((2 : F) * (g_0 * m78_walshParity D S x)) * m78_natCast (m78_hammingWeight D S)
      _ = ((2 : F) * m78_natCast (m78_hammingWeight D S)) * (g_0 * m78_walshParity D S x) := by
          rw [mul_assoc (2 : F) _ _, mul_comm (g_0 * m78_walshParity D S x) _, ← mul_assoc]
      _ = (((2 : F) * m78_natCast (m78_hammingWeight D S)) * g_0) * m78_walshParity D S x :=
          (mul_assoc _ _ _).symm
  have h_all_true : ∀ n : Nat, m78_hammingWeight n (fun _ => true) = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show m78_hammingWeight n (fun _ => true) + 1 = n + 1
      rw [ih]
  refine ⟨h_vals, h_eig, h_all_true D, ?_⟩
  intro hg0 D1 D2 h12
  exact mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left (m78_natCast_strict_mono h12) two_pos)
    hg0

/-! ### Section 78.8: Menger Fault Resilience — `4` Internally Vertex-Disjoint Parallel Paths on `4D` Tesseract -/

/-- `4D` Tesseract vertex record `(b1, b2, b3, b4) ∈ Bool^4`. -/
structure m78_Node4 where
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  deriving DecidableEq

/-- Exact `4D` Tesseract adjacency predicate: Hamming distance equals `1`. -/
def m78_tesseractAdj4 (u v : m78_Node4) : Bool :=
  let d := m78_boolToNat (u.b1 != v.b1) + m78_boolToNat (u.b2 != v.b2) +
           m78_boolToNat (u.b3 != v.b3) + m78_boolToNat (u.b4 != v.b4)
  d == 1

/-- Four canonical cyclic-shift antipodal 4-hop paths `k ∈ {0, 1, 2, 3}`, step `s ∈ {0, 1, 2, 3, 4}`
    from `0000` (`s = 0`) to `1111` (`s = 4`) on the `4D` Tesseract:
    - `k = 0`: `0000 → 1000 → 1100 → 1110 → 1111`
    - `k = 1`: `0000 → 0100 → 0110 → 0111 → 1111`
    - `k = 2`: `0000 → 0010 → 0011 → 1011 → 1111`
    - `k = 3`: `0000 → 0001 → 1001 → 1101 → 1111`. -/
def m78_tesseractDisjointPathNat (k s : Nat) : m78_Node4 :=
  match k, s with
  | _, 0 => ⟨false, false, false, false⟩
  | 0, 1 => ⟨true,  false, false, false⟩
  | 0, 2 => ⟨true,  true,  false, false⟩
  | 0, 3 => ⟨true,  true,  true,  false⟩
  | 1, 1 => ⟨false, true,  false, false⟩
  | 1, 2 => ⟨false, true,  true,  false⟩
  | 1, 3 => ⟨false, true,  true,  true⟩
  | 2, 1 => ⟨false, false, true,  false⟩
  | 2, 2 => ⟨false, false, true,  true⟩
  | 2, 3 => ⟨true,  false, true,  true⟩
  | 3, 1 => ⟨false, false, false, true⟩
  | 3, 2 => ⟨true,  false, false, true⟩
  | 3, 3 => ⟨true,  true,  false, true⟩
  | _, _ => ⟨true,  true,  true,  true⟩

/-- `Fin 4 × Fin 5` wrapper for the `4` canonical cyclic-shift paths on `Q_4`. -/
def m78_tesseractDisjointPath (k : Fin 4) (s : Fin 5) : m78_Node4 :=
  m78_tesseractDisjointPathNat k.val s.val

/-- Constructive survivor selector picking the lowest live channel `k ∈ Fin 4 \ {f1, f2, f3}`. -/
def m78_pickSurvivor4 (f1 f2 f3 : Fin 4) : Fin 4 :=
  if f1.val != 0 && f2.val != 0 && f3.val != 0 then ⟨0, by decide⟩
  else if f1.val != 1 && f2.val != 1 && f3.val != 1 then ⟨1, by decide⟩
  else if f1.val != 2 && f2.val != 2 && f3.val != 2 then ⟨2, by decide⟩
  else ⟨3, by decide⟩

/-- Complete structural verification that all `4` cyclic-shift paths on `Q_4` connect `0000` to `1111`
    via valid nearest-neighbor hops AND are pairwise internally vertex-disjoint across all `12`
    interior nodes! -/
theorem m78_tesseract_four_paths_valid_and_disjoint :
    (∀ k : Fin 4,
      m78_tesseractDisjointPath k ⟨0, by decide⟩ = ⟨false, false, false, false⟩ ∧
      m78_tesseractDisjointPath k ⟨4, by decide⟩ = ⟨true, true, true, true⟩ ∧
      m78_tesseractAdj4 (m78_tesseractDisjointPath k ⟨0, by decide⟩)
                        (m78_tesseractDisjointPath k ⟨1, by decide⟩) = true ∧
      m78_tesseractAdj4 (m78_tesseractDisjointPath k ⟨1, by decide⟩)
                        (m78_tesseractDisjointPath k ⟨2, by decide⟩) = true ∧
      m78_tesseractAdj4 (m78_tesseractDisjointPath k ⟨2, by decide⟩)
                        (m78_tesseractDisjointPath k ⟨3, by decide⟩) = true ∧
      m78_tesseractAdj4 (m78_tesseractDisjointPath k ⟨3, by decide⟩)
                        (m78_tesseractDisjointPath k ⟨4, by decide⟩) = true) ∧
    (∀ k1 k2 : Fin 4, k1 ≠ k2 →
      ∀ s1 s2 : Fin 3,
        m78_tesseractDisjointPath k1 ⟨s1.val + 1, Nat.succ_lt_succ (Nat.le.step s1.isLt)⟩ ≠
        m78_tesseractDisjointPath k2 ⟨s2.val + 1, Nat.succ_lt_succ (Nat.le.step s2.isLt)⟩) := by
  have h_valid_nat : ∀ kv : Nat, kv < 4 →
      m78_tesseractDisjointPathNat kv 0 = ⟨false, false, false, false⟩ ∧
      m78_tesseractDisjointPathNat kv 4 = ⟨true, true, true, true⟩ ∧
      m78_tesseractAdj4 (m78_tesseractDisjointPathNat kv 0)
                        (m78_tesseractDisjointPathNat kv 1) = true ∧
      m78_tesseractAdj4 (m78_tesseractDisjointPathNat kv 1)
                        (m78_tesseractDisjointPathNat kv 2) = true ∧
      m78_tesseractAdj4 (m78_tesseractDisjointPathNat kv 2)
                        (m78_tesseractDisjointPathNat kv 3) = true ∧
      m78_tesseractAdj4 (m78_tesseractDisjointPathNat kv 3)
                        (m78_tesseractDisjointPathNat kv 4) = true := by
    intro kv hkv
    match kv with
    | 0 | 1 | 2 | 3 => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | m + 4 =>
      exact False.elim (Nat.lt_irrefl 4 (Nat.lt_of_le_of_lt (Nat.le_add_left 4 m) hkv))
  have h_disj_nat : ∀ (a b u v : Nat), a < 4 → b < 4 → a ≠ b → u < 3 → v < 3 →
      m78_tesseractDisjointPathNat a (u + 1) ≠ m78_tesseractDisjointPathNat b (v + 1) := by
    intro a b u v ha hb hab hu hv
    match a with
    | 0 | 1 | 2 | 3 =>
      match b with
      | 0 | 1 | 2 | 3 =>
        match u with
        | 0 | 1 | 2 =>
          match v with
          | 0 | 1 | 2 =>
            first
            | decide
            | exact False.elim (hab rfl)
          | m + 3 =>
            exact False.elim (Nat.lt_irrefl 3 (Nat.lt_of_le_of_lt (Nat.le_add_left 3 m) hv))
        | m + 3 =>
          exact False.elim (Nat.lt_irrefl 3 (Nat.lt_of_le_of_lt (Nat.le_add_left 3 m) hu))
      | m + 4 =>
        exact False.elim (Nat.lt_irrefl 4 (Nat.lt_of_le_of_lt (Nat.le_add_left 4 m) hb))
    | m + 4 =>
      exact False.elim (Nat.lt_irrefl 4 (Nat.lt_of_le_of_lt (Nat.le_add_left 4 m) ha))
  refine ⟨fun k => h_valid_nat k.val k.isLt, ?_⟩
  intro k1 k2 hk s1 s2
  have hk_val : k1.val ≠ k2.val := fun hv => hk (fin_eq_of_val_eq hv)
  exact h_disj_nat k1.val k2.val s1.val s2.val k1.isLt k2.isLt hk_val s1.isLt s2.isLt

/-- **Flagship Theorem 78.8 (`invented_m78_hypercube_fault_resilience_d_disjoint_parallel_paths`)**:
    **Menger `4D` Tesseract Triple-Fault Survival**:
    Whereas on a `2D` planar square `Q_2`, opening `2` incident branches at `00` completely
    disconnects `00` from `11`, on the `4D` Tesseract `Q_4`:
    Even if **any `3` incident branches** `{f1, f2, f3}` at `0000` (or any `3` of the `4` disjoint
    channels) burn open simultaneously, there constructively exists a surviving live channel
    `k : Fin 4` (`k ∉ {f1, f2, f3}`) forming an unbroken `4`-hop conductive path from `0000` to `1111`
    with positive surviving conductance `1 / (4 * R_0) > 0`! -/
theorem invented_m78_hypercube_fault_resilience_d_disjoint_parallel_paths
    (f1 f2 f3 : Fin 4) {R_0 : F} (hR : (0 : F) < R_0) :
    ∃ k : Fin 4,
      k ≠ f1 ∧ k ≠ f2 ∧ k ≠ f3 ∧
      m78_tesseractDisjointPath k ⟨0, by decide⟩ = ⟨false, false, false, false⟩ ∧
      m78_tesseractDisjointPath k ⟨4, by decide⟩ = ⟨true, true, true, true⟩ ∧
      m78_tesseractAdj4 (m78_tesseractDisjointPath k ⟨0, by decide⟩)
                        (m78_tesseractDisjointPath k ⟨1, by decide⟩) = true ∧
      m78_tesseractAdj4 (m78_tesseractDisjointPath k ⟨1, by decide⟩)
                        (m78_tesseractDisjointPath k ⟨2, by decide⟩) = true ∧
      m78_tesseractAdj4 (m78_tesseractDisjointPath k ⟨2, by decide⟩)
                        (m78_tesseractDisjointPath k ⟨3, by decide⟩) = true ∧
      m78_tesseractAdj4 (m78_tesseractDisjointPath k ⟨3, by decide⟩)
                        (m78_tesseractDisjointPath k ⟨4, by decide⟩) = true ∧
      (0 : F) < (1 : F) / ((4 : F) * R_0) := by
  let k := m78_pickSurvivor4 f1 f2 f3
  have h_nat : ∀ (a b c : Nat), a < 4 → b < 4 → c < 4 →
      let pick :=
        if a != 0 && b != 0 && c != 0 then 0
        else if a != 1 && b != 1 && c != 1 then 1
        else if a != 2 && b != 2 && c != 2 then 2
        else 3
      pick ≠ a ∧ pick ≠ b ∧ pick ≠ c := by
    intro a b c ha hb hc
    match a with
    | 0 | 1 | 2 | 3 =>
      match b with
      | 0 | 1 | 2 | 3 =>
        match c with
        | 0 | 1 | 2 | 3 => decide
        | m + 4 =>
          exact False.elim (Nat.lt_irrefl 4 (Nat.lt_of_le_of_lt (Nat.le_add_left 4 m) hc))
      | m + 4 =>
        exact False.elim (Nat.lt_irrefl 4 (Nat.lt_of_le_of_lt (Nat.le_add_left 4 m) hb))
    | m + 4 =>
      exact False.elim (Nat.lt_irrefl 4 (Nat.lt_of_le_of_lt (Nat.le_add_left 4 m) ha))
  have hv := h_nat f1.val f2.val f3.val f1.isLt f2.isLt f3.isLt
  have h_val_eq : k.val =
      (if f1.val != 0 && f2.val != 0 && f3.val != 0 then 0
       else if f1.val != 1 && f2.val != 1 && f3.val != 1 then 1
       else if f1.val != 2 && f2.val != 2 && f3.val != 2 then 2
       else 3) := by
    show (m78_pickSurvivor4 f1 f2 f3).val = _
    unfold m78_pickSurvivor4
    cases (f1.val != 0 && f2.val != 0 && f3.val != 0)
    · cases (f1.val != 1 && f2.val != 1 && f3.val != 1)
      · cases (f1.val != 2 && f2.val != 2 && f3.val != 2) <;> rfl
      · rfl
    · rfl
  have hp := (m78_tesseract_four_paths_valid_and_disjoint).1 k
  have h_cond_pos : (0 : F) < (1 : F) / ((4 : F) * R_0) :=
    div_pos m78_unit_pos_ne_div.1 (OrderedField.mul_pos four_pos hR)
  exact ⟨k,
         fun h => hv.1 (h_val_eq ▸ congrArg Fin.val h),
         fun h => hv.2.1 (h_val_eq ▸ congrArg Fin.val h),
         fun h => hv.2.2 (h_val_eq ▸ congrArg Fin.val h),
         hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2, h_cond_pos⟩

/-! ### Section 78.9: Synthetic Frequency-Dimension Floquet Lattice Exact Isomorphism -/

/-- Integer linear combination `∑_{j < D} n_j * Ω_j` mapping synthetic lattice site `n ∈ ℤ^D`
    to sideband frequency offset. -/
def m78_intLinearComb {F : Type u} [OrderedField F] :
    (D : Nat) → (Fin D → Int) → (Fin D → F) → F
  | 0, _, _ => 0
  | d + 1, n, Omega =>
    m78_intLinearComb d (fun i => n (castSuccFin i)) (fun i => Omega (castSuccFin i)) +
      m78_intCast (n (lastFin d)) * Omega (lastFin d)

/-- Shift synthetic lattice coordinate `n : Fin D → Int` along axis `j` by `delta ∈ ℤ` (`n + delta e_j`). -/
def m78_shiftIntVec {D : Nat} (n : Fin D → Int) (j : Fin D) (delta : Int) : Fin D → Int :=
  fun i => if i = j then n i + delta else n i

/-- Algebraic incommensurability (`ℚ`-linear independence) of `D` modulation tones `Ω_1, ..., Ω_D`:
    distinct synthetic lattice coordinates `m1, m2 ∈ ℤ^D` never collide in frequency. -/
def m78_areIncommensurateTones {F : Type u} [OrderedField F]
    (D : Nat) (Omega : Fin D → F) : Prop :=
  ∀ m1 m2 : Fin D → Int,
    m78_intLinearComb D m1 Omega = m78_intLinearComb D m2 Omega →
    (∀ j : Fin D, m1 j = m2 j)

/-- Physical sideband angular frequency `ω(n) = ω_0 + ∑_{j < D} n_j Ω_j` of a single resonator
    modulated by `D` tones `Omega`. -/
def m78_floquetSidebandFreq {F : Type u} [OrderedField F]
    (w_0 : F) (D : Nat) (Omega : Fin D → F) (n : Fin D → Int) : F :=
  w_0 + m78_intLinearComb D n Omega

/-- Coupled-mode Floquet sideband operator of a **single** physical resonator (`w_0`) modulated by
    `D` tones `(Omega j, J j)`:
    `(H_Floquet a)(n) = (w_0 + ∑_j n_j Ω_j) a(n) + ∑_{j < D} J_j (a(n + e_j) + a(n - e_j))`. -/
def m78_floquetSidebandOperator {F : Type u} [OrderedField F]
    (D : Nat) (w_0 : F) (Omega J : Fin D → F)
    (a : (Fin D → Int) → F) (n : Fin D → Int) : F :=
  (w_0 + m78_intLinearComb D n Omega) * a n +
    finSum D (fun j =>
      J j * (a (m78_shiftIntVec n j (Int.ofNat 1)) + a (m78_shiftIntVec n j (Int.negSucc 0))))

/-- `D`-dimensional spatial tight-binding circuit lattice operator on `ℤ^D` with on-site reference `w_0`,
    synthetic Wannier–Stark electric field `E_synth`, and nearest-neighbor hopping `t_hop`:
    `(H_TB ψ)(n) = (w_0 - ∑_j n_j E_synth_j) ψ(n) + ∑_{j < D} t_hop_j (ψ(n + e_j) + ψ(n - e_j))`. -/
def m78_tightBindingLatticeOperator {F : Type u} [OrderedField F]
    (D : Nat) (w_0 : F) (E_synth t_hop : Fin D → F)
    (psi : (Fin D → Int) → F) (n : Fin D → Int) : F :=
  (w_0 - m78_intLinearComb D n E_synth) * psi n +
    finSum D (fun j =>
      t_hop j * (psi (m78_shiftIntVec n j (Int.ofNat 1)) + psi (m78_shiftIntVec n j (Int.negSucc 0))))

/-- Unit step homomorphism `m78_intCast (z + 1) = m78_intCast z + 1` over `ℤ`. -/
theorem m78_intCast_succ (z : Int) :
    (m78_intCast (z + Int.ofNat 1) : F) = m78_intCast z + 1 := by
  cases z with
  | ofNat n => rfl
  | negSucc k =>
    cases k with
    | zero =>
      show (0 : F) = -(0 + 1) + 1
      rw [zero_add, neg_add_cancel]
    | succ m =>
      show -(m78_natCast (m + 1) : F) = -(m78_natCast (m + 1) + 1) + 1
      rw [neg_add, add_assoc, neg_add_cancel, add_zero]

/-- Extensional congruence for `m78_intLinearComb` (zero `funext`). -/
theorem m78_intLinearComb_congr :
    ∀ (D : Nat) (n1 n2 : Fin D → Int) (O1 O2 : Fin D → F),
      (∀ i : Fin D, n1 i = n2 i) →
      (∀ i : Fin D, O1 i = O2 i) →
      m78_intLinearComb D n1 O1 = m78_intLinearComb D n2 O2
  | 0, _, _, _, _, _, _ => rfl
  | d + 1, n1, n2, O1, O2, hn, hO => by
    show m78_intLinearComb d (fun i => n1 (castSuccFin i)) (fun i => O1 (castSuccFin i)) +
           m78_intCast (n1 (lastFin d)) * O1 (lastFin d) =
         m78_intLinearComb d (fun i => n2 (castSuccFin i)) (fun i => O2 (castSuccFin i)) +
           m78_intCast (n2 (lastFin d)) * O2 (lastFin d)
    rw [m78_intLinearComb_congr d _ _ _ _
          (fun i => hn (castSuccFin i)) (fun i => hO (castSuccFin i)),
        hn (lastFin d), hO (lastFin d)]

/-- Exact Wannier–Stark ladder spacing along synthetic axis `j`:
    `ω(n + e_j) - ω(n) = Ω_j` for every site `n ∈ ℤ^D` and tone `j ∈ Fin D`. -/
theorem m78_floquet_wannier_stark_step_spacing
    (w_0 : F) (D : Nat) (Omega : Fin D → F) (n : Fin D → Int) (j : Fin D) :
    m78_floquetSidebandFreq w_0 D Omega (m78_shiftIntVec n j (Int.ofNat 1)) -
      m78_floquetSidebandFreq w_0 D Omega n = Omega j := by
  have h_lin_step :
      ∀ (m : Nat) (nv : Fin m → Int) (Ov : Fin m → F) (idx : Fin m),
        m78_intLinearComb m (m78_shiftIntVec nv idx (Int.ofNat 1)) Ov =
          m78_intLinearComb m nv Ov + Ov idx := by
    intro m
    induction m with
    | zero =>
      intro _ _ idx
      exact False.elim (by cases idx.isLt)
    | succ d ih =>
      intro nv Ov idx
      show m78_intLinearComb d (fun i => m78_shiftIntVec nv idx (Int.ofNat 1) (castSuccFin i))
             (fun i => Ov (castSuccFin i)) +
             m78_intCast (m78_shiftIntVec nv idx (Int.ofNat 1) (lastFin d)) * Ov (lastFin d) =
           (m78_intLinearComb d (fun i => nv (castSuccFin i)) (fun i => Ov (castSuccFin i)) +
             m78_intCast (nv (lastFin d)) * Ov (lastFin d)) + Ov idx
      cases lt_or_eq_of_lt_succ idx.isLt with
      | inl hlt =>
        let idx' : Fin d := ⟨idx.val, hlt⟩
        have h_eq : idx = castSuccFin idx' := fin_eq_of_val_eq rfl
        have h_last_ne : lastFin d ≠ idx := fun hc =>
          nat_ne_of_lt hlt (congrArg Fin.val hc).symm
        have h_last : m78_shiftIntVec nv idx (Int.ofNat 1) (lastFin d) = nv (lastFin d) := by
          unfold m78_shiftIntVec
          exact if_neg h_last_ne
        have h_head :
            m78_intLinearComb d (fun i => m78_shiftIntVec nv idx (Int.ofNat 1) (castSuccFin i))
              (fun i => Ov (castSuccFin i)) =
            m78_intLinearComb d (m78_shiftIntVec (fun i => nv (castSuccFin i)) idx' (Int.ofNat 1))
              (fun i => Ov (castSuccFin i)) := by
          apply m78_intLinearComb_congr
          · intro i
            unfold m78_shiftIntVec
            cases (inferInstance : Decidable (i = idx')) with
            | isTrue hi =>
              have hcs : castSuccFin i = idx := (congrArg castSuccFin hi).trans h_eq.symm
              rw [if_pos hcs, if_pos hi]
            | isFalse hi =>
              have hcs : castSuccFin i ≠ idx := by
                intro hc
                have hval : i.val = idx'.val :=
                  congrArg (Fin.val (n := d + 1)) (hc.trans h_eq)
                exact hi (fin_eq_of_val_eq hval)
              rw [if_neg hcs, if_neg hi]
          · intro _; rfl
        rw [h_head, h_last, ih (fun i => nv (castSuccFin i)) (fun i => Ov (castSuccFin i)) idx', h_eq,
            add_assoc (m78_intLinearComb d _ _),
            add_comm (Ov (castSuccFin idx')) (m78_intCast (nv (lastFin d)) * Ov (lastFin d)),
            ← add_assoc]
      | inr heq =>
        have h_last_eq : idx = lastFin d := fin_eq_of_val_eq heq
        have h_last :
            m78_shiftIntVec nv idx (Int.ofNat 1) (lastFin d) = nv (lastFin d) + Int.ofNat 1 := by
          unfold m78_shiftIntVec
          exact if_pos h_last_eq.symm
        have h_head :
            m78_intLinearComb d (fun i => m78_shiftIntVec nv idx (Int.ofNat 1) (castSuccFin i))
              (fun i => Ov (castSuccFin i)) =
            m78_intLinearComb d (fun i => nv (castSuccFin i)) (fun i => Ov (castSuccFin i)) := by
          apply m78_intLinearComb_congr
          · intro i
            unfold m78_shiftIntVec
            have hcs : castSuccFin i ≠ idx := fun hc =>
              nat_ne_of_lt i.isLt ((congrArg Fin.val hc).trans heq)
            exact if_neg hcs
          · intro _; rfl
        rw [h_head, h_last, h_last_eq, m78_intCast_succ, add_mul, one_mul, ← add_assoc]
  unfold m78_floquetSidebandFreq
  rw [h_lin_step D n Omega j, ← add_assoc, add_comm (w_0 + m78_intLinearComb D n Omega) (Omega j),
      add_sub_cancel]

/-- Why incommensurability is essential: commensurate harmonic tones `Ω_2 = 2 * Ω_1` cause distinct
    `2D` synthetic lattice sites `(2, 0) ≠ (0, 1)` to collide onto the exact same physical frequency! -/
theorem m78_commensurate_tones_fold_synthetic_lattice (w_0 Omega_1 : F) :
    let Omega : Fin 2 → F := fun j => if j.val = 0 then Omega_1 else (2 : F) * Omega_1
    let n1 : Fin 2 → Int := fun j => if j.val = 0 then Int.ofNat 2 else Int.ofNat 0
    let n2 : Fin 2 → Int := fun j => if j.val = 0 then Int.ofNat 0 else Int.ofNat 1
    n1 ⟨0, by decide⟩ ≠ n2 ⟨0, by decide⟩ ∧
    m78_floquetSidebandFreq w_0 2 Omega n1 = m78_floquetSidebandFreq w_0 2 Omega n2 := by
  refine ⟨by decide, ?_⟩
  unfold m78_floquetSidebandFreq
  show w_0 + ((0 + m78_intCast (Int.ofNat 2) * Omega_1) + m78_intCast (Int.ofNat 0) * ((2 : F) * Omega_1)) =
       w_0 + ((0 + m78_intCast (Int.ofNat 0) * Omega_1) + m78_intCast (Int.ofNat 1) * ((2 : F) * Omega_1))
  have hc1 : (m78_intCast (Int.ofNat 1) : F) = 1 := zero_add 1
  have hc2 : (m78_intCast (Int.ofNat 2) : F) = 2 := by
    show ((0 : F) + 1) + 1 = 1 + 1
    rw [zero_add]
  have hc0 : (m78_intCast (Int.ofNat 0) : F) = 0 := rfl
  rw [hc0, hc1, hc2, zero_add, zero_add, zero_mul, add_zero, zero_mul, zero_add, one_mul]

/-- **Flagship Theorem 78.9 (`invented_m78_synthetic_frequency_dimension_floquet_lattice_equivalence`)**:
    **Exact Isomorphism Between a Single Multi-Tone Modulated Resonator and a `D`-Dimensional Lattice**:
    For a single physical resonator (`w_0`) driven by `D` modulation tones `Omega` (`m78_areIncommensurateTones D Omega`)
    with modulation couplings `J : Fin D → F`:
    1. **Injective `ℤ^D` Synthetic Coordinate Addressing**: `ω(n1) = ω(n2) ↔ ∀ j : Fin D, n1 j = n2 j`
       (zero sideband collision across all of `ℤ^D`),
    2. **Exact Operator Intertwining**: Under the synthetic Wannier–Stark gauge `E_synth j = -(Omega j)`
       and hopping `t_hop j = J j`, `m78_floquetSidebandOperator D w_0 Omega J a n` equals
       `m78_tightBindingLatticeOperator D w_0 (fun j => -(Omega j)) J a n` identically at every `n ∈ ℤ^D`,
    3. **Exact `D`-Dimensional Tight-Binding Dispersion**: At zero tilt (`E_synth = 0`), any discrete
       Bloch wave satisfying `psi(n + e_j) + psi(n - e_j) = (2 * c_j) * psi(n)` is an exact eigenstate
       with dispersion eigenvalue `w_0 + 2 * ∑_{j < D} (J_j * c_j)`! -/
theorem invented_m78_synthetic_frequency_dimension_floquet_lattice_equivalence
    (D : Nat) (w_0 : F) (Omega J : Fin D → F)
    (h_incomm : m78_areIncommensurateTones D Omega) :
    (∀ n1 n2 : Fin D → Int,
      m78_floquetSidebandFreq w_0 D Omega n1 = m78_floquetSidebandFreq w_0 D Omega n2 ↔
      (∀ j : Fin D, n1 j = n2 j)) ∧
    (∀ (a : (Fin D → Int) → F) (n : Fin D → Int),
      m78_floquetSidebandOperator D w_0 Omega J a n =
        m78_tightBindingLatticeOperator D w_0 (fun j => -(Omega j)) J a n) ∧
    (∀ (psi : (Fin D → Int) → F) (c : Fin D → F) (n : Fin D → Int),
      (∀ j : Fin D,
        psi (m78_shiftIntVec n j (Int.ofNat 1)) + psi (m78_shiftIntVec n j (Int.negSucc 0)) =
          ((2 : F) * c j) * psi n) →
      m78_tightBindingLatticeOperator D w_0 (fun _ => 0) J psi n =
        (w_0 + (2 : F) * finSum D (fun j => J j * c j)) * psi n) := by
  have h_neg_comb :
      ∀ (m : Nat) (nv : Fin m → Int) (Ov : Fin m → F),
        m78_intLinearComb m nv (fun j => -(Ov j)) = -(m78_intLinearComb m nv Ov) := by
    intro m
    induction m with
    | zero =>
      intro _ _; exact (neg_zero (F := F)).symm
    | succ d ih =>
      intro nv Ov
      show m78_intLinearComb d (fun i => nv (castSuccFin i)) (fun i => -(Ov (castSuccFin i))) +
             m78_intCast (nv (lastFin d)) * (-(Ov (lastFin d))) =
           -(m78_intLinearComb d (fun i => nv (castSuccFin i)) (fun i => Ov (castSuccFin i)) +
             m78_intCast (nv (lastFin d)) * Ov (lastFin d))
      rw [ih (fun i => nv (castSuccFin i)) (fun i => Ov (castSuccFin i)),
          mul_neg, ← neg_add]
  have h_zero_comb :
      ∀ (m : Nat) (nv : Fin m → Int),
        (m78_intLinearComb m nv (fun _ => (0 : F)) : F) = 0 := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ d ih =>
      intro nv
      show m78_intLinearComb d (fun i => nv (castSuccFin i)) (fun _ => (0 : F)) +
             m78_intCast (nv (lastFin d)) * 0 = 0
      rw [ih, mul_zero, add_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro n1 n2
    constructor
    · intro h_freq
      unfold m78_floquetSidebandFreq at h_freq
      exact h_incomm n1 n2 (add_left_cancel h_freq)
    · intro h_eq
      unfold m78_floquetSidebandFreq
      rw [m78_intLinearComb_congr D n1 n2 Omega Omega h_eq (fun _ => rfl)]
  · intro a n
    unfold m78_floquetSidebandOperator m78_tightBindingLatticeOperator
    rw [h_neg_comb D n Omega, sub_eq_add_neg, neg_neg]
  · intro psi c n h_bloch
    unfold m78_tightBindingLatticeOperator
    rw [h_zero_comb D n, sub_zero]
    have h_hop :
        finSum D (fun j =>
          J j * (psi (m78_shiftIntVec n j (Int.ofNat 1)) +
                 psi (m78_shiftIntVec n j (Int.negSucc 0)))) =
        ((2 : F) * finSum D (fun j => J j * c j)) * psi n := by
      have h_each : ∀ j : Fin D,
          J j * (psi (m78_shiftIntVec n j (Int.ofNat 1)) +
                 psi (m78_shiftIntVec n j (Int.negSucc 0))) =
          ((2 : F) * psi n) * (J j * c j) := by
        intro j
        rw [h_bloch j]
        calc J j * (((2 : F) * c j) * psi n)
          _ = (J j * ((2 : F) * c j)) * psi n := (mul_assoc _ _ _).symm
          _ = ((2 : F) * (J j * c j)) * psi n := by
              rw [← mul_assoc (J j) 2 (c j), mul_comm (J j) 2, mul_assoc 2 (J j) (c j)]
          _ = (2 : F) * ((J j * c j) * psi n) := mul_assoc _ _ _
          _ = (2 : F) * (psi n * (J j * c j)) := by rw [mul_comm (J j * c j) (psi n)]
          _ = ((2 : F) * psi n) * (J j * c j) := (mul_assoc _ _ _).symm
      rw [finSum_congr h_each, ← mul_finSum D ((2 : F) * psi n)]
      rw [mul_assoc (2 : F) (psi n) _, mul_comm (psi n) _, ← mul_assoc]
    rw [h_hop, ← add_mul]

/-! ### Section 78.10: `4D` Tesseract `32`-Branch `RLC` + Skew-Gyrator Implicit-Midpoint First & Second Law -/

/-- Source vertex index `src(n) ∈ {0, ..., 15}` of branch `n ∈ {0, ..., 31}` on the `4D` Tesseract:
    `n / 8 ∈ {0, 1, 2, 3}` selects synthetic axis `j`, and `n % 8 ∈ {0, ..., 7}` inserts a `0` bit at `j`. -/
def m78_tesseractSrcNat (n : Nat) : Nat :=
  let j := n / 8
  let m := n % 8
  match j with
  | 0 => 2 * m
  | 1 => (m % 2) + 4 * (m / 2)
  | 2 => (m % 4) + 8 * (m / 4)
  | _ => m

/-- Destination vertex index `dst(n) = src(n) + 2^j ∈ {0, ..., 15}` of branch `n < 32`. -/
def m78_tesseractDstNat (n : Nat) : Nat :=
  let j := n / 8
  match j with
  | 0 => m78_tesseractSrcNat n + 1
  | 1 => m78_tesseractSrcNat n + 2
  | 2 => m78_tesseractSrcNat n + 4
  | _ => m78_tesseractSrcNat n + 8

/-- Proof that every `m78_tesseractSrcNat e.val < m78_tesseractDstNat e.val < 16` across all `32` edges. -/
theorem m78_tesseract_graph_edges_bounds (e : Fin 32) :
    m78_tesseractSrcNat e.val < m78_tesseractDstNat e.val ∧
    m78_tesseractDstNat e.val < 16 := by
  have h_nat : ∀ n : Nat, n < 32 →
      m78_tesseractSrcNat n < m78_tesseractDstNat n ∧ m78_tesseractDstNat n < 16 := by
    intro n hn
    match n with
    | 0  | 1  | 2  | 3  | 4  | 5  | 6  | 7
    | 8  | 9  | 10 | 11 | 12 | 13 | 14 | 15
    | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23
    | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 => decide
    | m + 32 =>
      exact False.elim (Nat.lt_irrefl 32 (Nat.lt_of_le_of_lt (Nat.le_add_left 32 m) hn))
  exact h_nat e.val e.isLt

/-- Explicit `16`-vertex, `32`-edge `CircuitGraph 16 32` of the `4D` Tesseract `Q_4`. -/
def m78_tesseractGraph : CircuitGraph 16 32 where
  src := fun e =>
    ⟨m78_tesseractSrcNat e.val,
     Nat.lt_trans (m78_tesseract_graph_edges_bounds e).1 (m78_tesseract_graph_edges_bounds e).2⟩
  dst := fun e =>
    ⟨m78_tesseractDstNat e.val, (m78_tesseract_graph_edges_bounds e).2⟩

/-- Total stored electromagnetic energy `E_em` of the `16`-node, `32`-branch `4D` Tesseract `RLC` network:
    `∑_{u < 16} (C_u φ_u^2) / 2 + ∑_{e < 32} (L_e i_e^2) / 2`. -/
def m78_tesseractEMEnergy {F : Type u} [OrderedField F]
    (C_node : Fin 16 → F) (L_br : Fin 32 → F)
    (phi : Fin 16 → F) (i_br : Fin 32 → F) : F :=
  finSum 16 (fun u => (C_node u * sq (phi u)) / 2) +
    finSum 32 (fun e => (L_br e * sq (i_br e)) / 2)

/-- General `N × N` skew-symmetric gyrator quadratic form vanishes identically (`∑_u φ_u ∑_w G_{uw} φ_w = 0`). -/
theorem m78_skew_quadratic_form_zero
    (N : Nat) (G_gyr : Fin N → Fin N → F) (phi : Fin N → F)
    (h_skew : ∀ u w : Fin N, G_gyr w u = -(G_gyr u w)) :
    finSum N (fun u => phi u * finSum N (fun w => G_gyr u w * phi w)) = 0 := by
  let S := finSum N (fun u => finSum N (fun w => phi u * (G_gyr u w * phi w)))
  have hS_eq :
      finSum N (fun u => phi u * finSum N (fun w => G_gyr u w * phi w)) = S :=
    finSum_congr (fun u => mul_finSum N (phi u) _)
  have hS_swap :
      S = finSum N (fun u => finSum N (fun w => phi w * (G_gyr w u * phi u))) :=
    finSum_comm N N (fun u w => phi u * (G_gyr u w * phi w))
  have h_double : S + S = 0 := by
    calc S + S
      _ = finSum N (fun u => finSum N (fun w => phi u * (G_gyr u w * phi w))) +
            finSum N (fun u => finSum N (fun w => phi w * (G_gyr w u * phi u))) := by
          rw [← hS_swap]
      _ = finSum N (fun u =>
            finSum N (fun w => phi u * (G_gyr u w * phi w)) +
            finSum N (fun w => phi w * (G_gyr w u * phi u))) :=
          (finSum_add N _ _).symm
      _ = finSum N (fun _ => (0 : F)) := by
          apply finSum_congr
          intro u
          rw [← finSum_add N]
          calc finSum N (fun w => phi u * (G_gyr u w * phi w) + phi w * (G_gyr w u * phi u))
            _ = finSum N (fun _ => (0 : F)) := by
                apply finSum_congr
                intro w
                rw [h_skew u w, neg_mul, mul_neg,
                    ← mul_assoc (phi u) (G_gyr u w) (phi w),
                    mul_comm (phi u) (G_gyr u w),
                    mul_assoc (G_gyr u w) (phi u) (phi w),
                    ← mul_assoc (phi w) (G_gyr u w) (phi u),
                    mul_comm (phi w) (G_gyr u w),
                    mul_assoc (G_gyr u w) (phi w) (phi u),
                    mul_comm (phi w) (phi u),
                    add_neg_cancel]
            _ = 0 := finSum_zero N
      _ = 0 := finSum_zero N
  have h_mul2 : S * 2 = 0 * 2 := by
    calc S * 2
      _ = S * (1 + 1) := rfl
      _ = S + S := by rw [mul_add, mul_one]
      _ = 0 := h_double
      _ = 0 * 2 := (zero_mul 2).symm
  rw [hS_eq]
  exact eq_of_mul_right_cancel two_ne_zero h_mul2

/-- Exact Clausius universe entropy production decomposition into Ohmic + Fourier heat-conduction terms:
    `ΔS_univ = Q_joule / T_ln + ((dt * G_th) * (T_ln - T_amb)^2) / (T_ln * T_amb)`. -/
theorem m78_clausius_entropy_decomposition
    {C_th T0 T1 T_ln dt G_th T_amb Q_joule : F}
    (hT_ln : (0 : F) < T_ln) (hT_amb : (0 : F) < T_amb)
    (h_cal : C_th * (T1 - T0) = Q_joule - dt * (G_th * (T_ln - T_amb))) :
    dSUniverseStep C_th T0 T1 T_ln dt G_th T_amb =
      Q_joule / T_ln + ((dt * G_th) * sq (T_ln - T_amb)) / (T_ln * T_amb) := by
  have hln_ne : T_ln ≠ 0 := ne_of_gt hT_ln
  have hamb_ne : T_amb ≠ 0 := ne_of_gt hT_amb
  have hprod_ne : T_ln * T_amb ≠ 0 := mul_ne_zero hln_ne hamb_ne
  unfold dSUniverseStep dSDeviceStep
  rw [h_cal]
  let qs := dt * (G_th * (T_ln - T_amb))
  have h_split : (Q_joule - qs) / T_ln + qs / T_amb =
      Q_joule / T_ln + (qs / T_amb - qs / T_ln) := by
    rw [← (m78_div_add_sub_same Q_joule qs T_ln).2.1,
        sub_eq_add_neg (Q_joule / T_ln) (qs / T_ln),
        sub_eq_add_neg (qs / T_amb) (qs / T_ln),
        add_assoc (Q_joule / T_ln),
        add_comm (-(qs / T_ln)) (qs / T_amb)]
  have h_qs_mul : qs * (T_ln - T_amb) = (dt * G_th) * sq (T_ln - T_amb) := by
    show (dt * (G_th * (T_ln - T_amb))) * (T_ln - T_amb) =
      (dt * G_th) * ((T_ln - T_amb) * (T_ln - T_amb))
    rw [← mul_assoc dt G_th (T_ln - T_amb), mul_assoc (dt * G_th)]
  have h_fourier : qs / T_amb - qs / T_ln =
      ((dt * G_th) * sq (T_ln - T_amb)) / (T_ln * T_amb) := by
    apply (eq_div_iff_mul_eq hprod_ne).mpr
    calc (T_ln * T_amb) * (qs / T_amb - qs / T_ln)
      _ = (T_ln * T_amb) * (qs / T_amb) - (T_ln * T_amb) * (qs / T_ln) := mul_sub _ _ _
      _ = T_ln * (T_amb * (qs / T_amb)) - T_amb * (T_ln * (qs / T_ln)) := by
          rw [mul_assoc T_ln T_amb (qs / T_amb),
              mul_comm T_ln T_amb, mul_assoc T_amb T_ln (qs / T_ln)]
      _ = T_ln * qs - T_amb * qs := by
          rw [mul_div_cancel_left qs hamb_ne, mul_div_cancel_left qs hln_ne]
      _ = qs * (T_ln - T_amb) := by
          rw [← sub_mul, mul_comm]
      _ = (dt * G_th) * sq (T_ln - T_amb) := h_qs_mul
  show (Q_joule - qs) / T_ln + qs / T_amb = _
  rw [h_split, h_fourier]

/-- **Flagship Theorem 78.10 (`invented_m78_4d_tesseract_implicit_midpoint_first_and_second_law`)**:
    Across the `16`-node, `32`-branch `4D` Tesseract `RLC` + skew-symmetric synthetic gyrator network
    evolved by the implicit midpoint integrator over arbitrary step `dt > 0`:
    1. **Exact Electromagnetic + Calorimetric First-Law Energy Conservation** (zero `O(dt^3)` drift):
       `(E_em(1) - E_em(0)) + Q_joule = dt * ⟨phi_mid, i_ext⟩` and
       `((E_em(1) + U_th(T1)) - (E_em(0) + U_th(T0))) + Q_sink = dt * ⟨phi_mid, i_ext⟩`,
    2. **Exact Clausius Second-Law Entropy Positivity**:
       `0 ≤ ΔS_univ` unconditionally, and `0 < ΔS_univ` strictly whenever any of the `32` Tesseract
       branches carries non-zero midpoint current `i_mid e0 ≠ 0` (`R_br e0 > 0`)! -/
theorem invented_m78_4d_tesseract_implicit_midpoint_first_and_second_law
    (C_node phi0 phi1 i_ext : Fin 16 → F)
    (L_br R_br i0 i1 : Fin 32 → F)
    (G_gyr : Fin 16 → Fin 16 → F)
    (C_th T0 T1 T_ln T_amb G_th dt : F)
    (h_dt : (0 : F) < dt)
    (h_R_nn : ∀ e : Fin 32, (0 : F) ≤ R_br e)
    (h_Gth_nn : (0 : F) ≤ G_th)
    (hT_ln : (0 : F) < T_ln)
    (hT_amb : (0 : F) < T_amb)
    (h_skew : ∀ u w : Fin 16, G_gyr w u = -(G_gyr u w))
    (h_kcl : ∀ u : Fin 16,
      C_node u * (phi1 u - phi0 u) +
        dt * divergence m78_tesseractGraph (fun e => (i1 e + i0 e) / 2) u +
        dt * finSum 16 (fun w => G_gyr u w * ((phi1 w + phi0 w) / 2)) =
      dt * i_ext u)
    (h_kvl : ∀ e : Fin 32,
      L_br e * (i1 e - i0 e) + dt * (R_br e * ((i1 e + i0 e) / 2)) =
        dt * coboundary m78_tesseractGraph (fun u => (phi1 u + phi0 u) / 2) e)
    (h_cal : C_th * (T1 - T0) =
      dt * finSum 32 (fun e => R_br e * sq ((i1 e + i0 e) / 2)) -
        dt * (G_th * (T_ln - T_amb))) :
    let phi_mid := fun u : Fin 16 => (phi1 u + phi0 u) / 2
    let i_mid := fun e : Fin 32 => (i1 e + i0 e) / 2
    let Q_joule := dt * finSum 32 (fun e => R_br e * sq (i_mid e))
    let E1 := m78_tesseractEMEnergy C_node L_br phi1 i1
    let E0 := m78_tesseractEMEnergy C_node L_br phi0 i0
    (E1 - E0) + Q_joule = dt * dot phi_mid i_ext ∧
    ((E1 + uThermal C_th T1 T_amb) - (E0 + uThermal C_th T0 T_amb)) +
      qSinkStep dt G_th T_ln T_amb = dt * dot phi_mid i_ext ∧
    (0 : F) ≤ dSUniverseStep C_th T0 T1 T_ln dt G_th T_amb ∧
    (∀ e0 : Fin 32, (0 : F) < R_br e0 → i_mid e0 ≠ 0 →
      (0 : F) < dSUniverseStep C_th T0 T1 T_ln dt G_th T_amb) := by
  let phi_mid : Fin 16 → F := fun u => (phi1 u + phi0 u) / 2
  let i_mid : Fin 32 → F := fun e => (i1 e + i0 e) / 2
  let Q_joule : F := dt * finSum 32 (fun e => R_br e * sq (i_mid e))
  have h_dCap :
      finSum 16 (fun u => (C_node u * sq (phi1 u)) / 2) -
        finSum 16 (fun u => (C_node u * sq (phi0 u)) / 2) =
      finSum 16 (fun u => phi_mid u * (C_node u * (phi1 u - phi0 u))) := by
    rw [← finSum_sub 16]
    apply finSum_congr
    intro u
    rw [midpoint_quadratic_diff (C_node u) (phi1 u) (phi0 u)]
    show (C_node u * (phi1 u - phi0 u)) * phi_mid u =
         phi_mid u * (C_node u * (phi1 u - phi0 u))
    exact mul_comm _ _
  have h_dInd :
      finSum 32 (fun e => (L_br e * sq (i1 e)) / 2) -
        finSum 32 (fun e => (L_br e * sq (i0 e)) / 2) =
      finSum 32 (fun e => (L_br e * (i1 e - i0 e)) * i_mid e) := by
    rw [← finSum_sub 32]
    apply finSum_congr
    intro e
    exact midpoint_quadratic_diff (L_br e) (i1 e) (i0 e)
  have h_node_work :
      finSum 16 (fun u => phi_mid u * (C_node u * (phi1 u - phi0 u))) +
        dt * dot phi_mid (divergence m78_tesseractGraph i_mid) =
      dt * dot phi_mid i_ext := by
    have h_gyr0 :
        dt * finSum 16 (fun u => phi_mid u * finSum 16 (fun w => G_gyr u w * phi_mid w)) = 0 := by
      rw [m78_skew_quadratic_form_zero 16 G_gyr phi_mid h_skew, mul_zero]
    calc finSum 16 (fun u => phi_mid u * (C_node u * (phi1 u - phi0 u))) +
           dt * dot phi_mid (divergence m78_tesseractGraph i_mid)
      _ = (finSum 16 (fun u => phi_mid u * (C_node u * (phi1 u - phi0 u))) +
            dt * finSum 16 (fun u => phi_mid u * divergence m78_tesseractGraph i_mid u)) +
            dt * finSum 16 (fun u => phi_mid u * finSum 16 (fun w => G_gyr u w * phi_mid w)) := by
          rw [h_gyr0, add_zero]; rfl
      _ = finSum 16 (fun u =>
            phi_mid u * (C_node u * (phi1 u - phi0 u) +
              dt * divergence m78_tesseractGraph i_mid u +
              dt * finSum 16 (fun w => G_gyr u w * phi_mid w))) := by
          rw [mul_finSum 16 dt, mul_finSum 16 dt, ← finSum_add 16, ← finSum_add 16]
          apply finSum_congr
          intro u
          rw [mul_add, mul_add,
              ← mul_assoc (phi_mid u) dt _, mul_comm (phi_mid u) dt, mul_assoc dt (phi_mid u) _,
              ← mul_assoc (phi_mid u) dt _, mul_comm (phi_mid u) dt, mul_assoc dt (phi_mid u) _]
      _ = finSum 16 (fun u => phi_mid u * (dt * i_ext u)) :=
          finSum_congr (fun u => by rw [h_kcl u])
      _ = dt * dot phi_mid i_ext := by
          unfold dot
          rw [mul_finSum 16 dt]
          apply finSum_congr
          intro u
          rw [← mul_assoc (phi_mid u) dt (i_ext u), mul_comm (phi_mid u) dt, mul_assoc]
  have h_branch_work :
      finSum 32 (fun e => (L_br e * (i1 e - i0 e)) * i_mid e) + Q_joule =
        dt * dot (coboundary m78_tesseractGraph phi_mid) i_mid := by
    calc finSum 32 (fun e => (L_br e * (i1 e - i0 e)) * i_mid e) +
           dt * finSum 32 (fun e => R_br e * sq (i_mid e))
      _ = finSum 32 (fun e =>
            (L_br e * (i1 e - i0 e) + dt * (R_br e * i_mid e)) * i_mid e) := by
          rw [mul_finSum 32 dt, ← finSum_add 32]
          apply finSum_congr
          intro e
          unfold sq
          rw [add_mul, ← mul_assoc (R_br e) (i_mid e) (i_mid e),
              mul_assoc dt (R_br e * i_mid e) (i_mid e)]
      _ = finSum 32 (fun e =>
            (dt * coboundary m78_tesseractGraph phi_mid e) * i_mid e) :=
          finSum_congr (fun e => by rw [h_kvl e])
      _ = dt * dot (coboundary m78_tesseractGraph phi_mid) i_mid := by
          unfold dot
          rw [mul_finSum 32 dt]
          exact finSum_congr (fun e => mul_assoc dt _ _)
  have h_em_first :
      (m78_tesseractEMEnergy C_node L_br phi1 i1 -
       m78_tesseractEMEnergy C_node L_br phi0 i0) + Q_joule =
      dt * dot phi_mid i_ext := by
    unfold m78_tesseractEMEnergy
    rw [← sub_add_sub_comm, h_dCap, h_dInd, add_assoc,
        h_branch_work, discrete_green_gauss m78_tesseractGraph phi_mid i_mid]
    exact h_node_work
  have h_total_first :
      ((m78_tesseractEMEnergy C_node L_br phi1 i1 + uThermal C_th T1 T_amb) -
       (m78_tesseractEMEnergy C_node L_br phi0 i0 + uThermal C_th T0 T_amb)) +
       qSinkStep dt G_th T_ln T_amb = dt * dot phi_mid i_ext := by
    rw [← sub_add_sub_comm, add_assoc, electrothermal_step_energy_balance h_cal]
    exact h_em_first
  have h_ent_decomp := m78_clausius_entropy_decomposition hT_ln hT_amb h_cal
  have h_fourier_nn :
      (0 : F) ≤ ((dt * G_th) * sq (T_ln - T_amb)) / (T_ln * T_amb) := by
    rw [div_eq_mul_inv]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (le_of_lt h_dt) h_Gth_nn) (sq_nonneg (T_ln - T_amb)))
      (le_of_lt (inv_pos (OrderedField.mul_pos hT_ln hT_amb)))
  have h_joule_each_nn : ∀ e : Fin 32, (0 : F) ≤ R_br e * sq (i_mid e) :=
    fun e => mul_nonneg (h_R_nn e) (sq_nonneg (i_mid e))
  have h_second_nn : (0 : F) ≤ dSUniverseStep C_th T0 T1 T_ln dt G_th T_amb := by
    rw [h_ent_decomp]
    have hQ_nn : (0 : F) ≤ Q_joule / T_ln := by
      rw [div_eq_mul_inv]
      exact mul_nonneg
        (mul_nonneg (le_of_lt h_dt) (finSum_nonneg 32 _ h_joule_each_nn))
        (le_of_lt (inv_pos hT_ln))
    exact add_nonneg hQ_nn h_fourier_nn
  have h_second_pos :
      ∀ e0 : Fin 32, (0 : F) < R_br e0 → i_mid e0 ≠ 0 →
        (0 : F) < dSUniverseStep C_th T0 T1 T_ln dt G_th T_amb := by
    intro e0 hRe0 hi0
    rw [h_ent_decomp]
    have h_term_pos : (0 : F) < R_br e0 * sq (i_mid e0) :=
      OrderedField.mul_pos hRe0 (sq_pos_of_ne_zero hi0)
    have h_sum_pos : (0 : F) < finSum 32 (fun e => R_br e * sq (i_mid e)) :=
      finSum_pos_of_pos_at 32 _ h_joule_each_nn e0 h_term_pos
    have hQ_pos : (0 : F) < Q_joule / T_ln :=
      div_pos (OrderedField.mul_pos h_dt h_sum_pos) hT_ln
    exact add_pos_of_pos_of_nonneg hQ_pos h_fourier_nn
  exact ⟨h_em_first, h_total_first, h_second_nn, h_second_pos⟩

/-! ### Section 78.11: Hyperdimensional RC Wake-Up / Diffusion Eigenvalue Speedup & Concrete `65,536 ×` Witness -/

/-- Exact RC modal relaxation rate `γ(m) = ((2 * m) * g_0) / C_0` of a Hamming-weight-`m` Walsh mode
    on a `D`-dimensional hypercube `Q_D` with node capacitance `C_0` and branch conductance `g_0`. -/
def m78_rcModalDecayRate {F : Type u} [OrderedField F] (m : Nat) (g_0 C_0 : F) : F :=
  (((2 : F) * m78_natCast m) * g_0) / C_0

/-- Unconditionally contractive implicit-Euler single-step RC damping factor `(1 + dt * γ(m))⁻¹`. -/
def m78_rcImplicitStepFactor {F : Type u} [OrderedField F] (dt : F) (m : Nat) (g_0 C_0 : F) : F :=
  (1 : F) / (1 + dt * m78_rcModalDecayRate m g_0 C_0)

/-- Antipodal RC Elmore / effective-resistance wake-up time constant `τ_antipodal(D) = R_eff(D) * C_0`. -/
def m78_rcAntipodalTimeConstant {F : Type u} [OrderedField F] (D : Nat) (R_0 C_0 : F) : F :=
  m78_hypercubeShellSum D R_0 * C_0

/-- **Flagship Theorem 78.11 (`invented_m78_hyperdimensional_rc_wakeup_diffusion_speedup`)**:
    **Hyperdimensional RC Diffusion & Wake-Up Speedup**:
    On a `2^D`-node grounded-capacitor (`C_0 > 0`) hypercube RC network (`g_0 > 0, R_0 > 0, dt > 0`):
    1. Every non-DC Walsh mode (`1 ≤ m ≤ D`) relaxes with uniform positive spectral gap
       `γ(1) = (2 * g_0) / C_0 ≤ γ(m)` **independent of total array size `N = 2^D`** (shattering
       the `1D` `O(1 / N^2)` wire RC diffusion bottleneck!),
    2. Zone-boundary hyperdimensional equilibration rate `γ(D) = (2 * D * g_0) / C_0` grows
       strictly linearly with synthetic dimension (`D1 < D2 → γ(D1) < γ(D2)`), yielding strictly
       faster single-step implicit-Euler contraction
       `0 < m78_rcImplicitStepFactor dt D2 g_0 C_0 < m78_rcImplicitStepFactor dt D1 g_0 C_0 < 1`,
    3. Antipodal RC wake-up time constant collapses strictly with synthetic dimension:
       `τ_antipodal(5) < τ_antipodal(4) < τ_antipodal(3) < τ_antipodal(2)`! -/
theorem invented_m78_hyperdimensional_rc_wakeup_diffusion_speedup
    {g_0 R_0 C_0 dt : F}
    (hg : (0 : F) < g_0) (hR : (0 : F) < R_0) (hC : (0 : F) < C_0) (hdt : (0 : F) < dt) :
    (0 : F) < m78_rcModalDecayRate 1 g_0 C_0 ∧
    (∀ {m1 m2 : Nat}, m1 < m2 →
      m78_rcModalDecayRate m1 g_0 C_0 < m78_rcModalDecayRate m2 g_0 C_0) ∧
    (∀ {D1 D2 : Nat}, 0 < D1 → D1 < D2 →
      (0 : F) < m78_rcImplicitStepFactor dt D2 g_0 C_0 ∧
      m78_rcImplicitStepFactor dt D2 g_0 C_0 < m78_rcImplicitStepFactor dt D1 g_0 C_0 ∧
      m78_rcImplicitStepFactor dt D1 g_0 C_0 < 1) ∧
    m78_rcAntipodalTimeConstant 5 R_0 C_0 < m78_rcAntipodalTimeConstant 4 R_0 C_0 ∧
    m78_rcAntipodalTimeConstant 4 R_0 C_0 < m78_rcAntipodalTimeConstant 3 R_0 C_0 ∧
    m78_rcAntipodalTimeConstant 3 R_0 C_0 < m78_rcAntipodalTimeConstant 2 R_0 C_0 := by
  have h_gap_pos : (0 : F) < m78_rcModalDecayRate 1 g_0 C_0 := by
    unfold m78_rcModalDecayRate
    exact div_pos
      (OrderedField.mul_pos (OrderedField.mul_pos two_pos (m78_natCast_pos (by decide : 0 < 1))) hg)
      hC
  have h_rate_mono :
      ∀ {m1 m2 : Nat}, m1 < m2 →
        m78_rcModalDecayRate m1 g_0 C_0 < m78_rcModalDecayRate m2 g_0 C_0 := by
    intro m1 m2 h12
    unfold m78_rcModalDecayRate
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_left (m78_natCast_strict_mono h12) two_pos) hg)
      (inv_pos hC)
  have h_inv_anti : ∀ {a b : F}, (0 : F) < a → a < b → (1 : F) / b < (1 : F) / a := by
    intro a b ha hab
    have hb : (0 : F) < b := OrderedField.lt_trans ha hab
    have ha_ne : a ≠ 0 := ne_of_gt ha
    have hb_ne : b ≠ 0 := ne_of_gt hb
    have h1 := mul_lt_mul_of_pos_right hab (inv_pos (OrderedField.mul_pos ha hb))
    have h_lhs : a * inv (a * b) = (1 : F) / b := by
      apply (eq_div_iff_mul_eq hb_ne).mpr
      calc b * (a * inv (a * b))
        _ = (a * b) * inv (a * b) := by rw [← mul_assoc b a _, mul_comm b a]
        _ = 1 := mul_inv_cancel (mul_ne_zero ha_ne hb_ne)
    have h_rhs : b * inv (a * b) = (1 : F) / a := by
      apply (eq_div_iff_mul_eq ha_ne).mpr
      calc a * (b * inv (a * b))
        _ = (a * b) * inv (a * b) := (mul_assoc a b _).symm
        _ = 1 := mul_inv_cancel (mul_ne_zero ha_ne hb_ne)
    rw [h_lhs, h_rhs] at h1
    exact h1
  have h_step_contraction :
      ∀ {D1 D2 : Nat}, 0 < D1 → D1 < D2 →
        (0 : F) < m78_rcImplicitStepFactor dt D2 g_0 C_0 ∧
        m78_rcImplicitStepFactor dt D2 g_0 C_0 < m78_rcImplicitStepFactor dt D1 g_0 C_0 ∧
        m78_rcImplicitStepFactor dt D1 g_0 C_0 < 1 := by
    intro D1 D2 hD1_pos h12
    have h_r1_pos : (0 : F) < m78_rcModalDecayRate D1 g_0 C_0 := by
      unfold m78_rcModalDecayRate
      exact div_pos
        (OrderedField.mul_pos (OrderedField.mul_pos two_pos (m78_natCast_pos hD1_pos)) hg) hC
    have h_r12 : m78_rcModalDecayRate D1 g_0 C_0 < m78_rcModalDecayRate D2 g_0 C_0 :=
      h_rate_mono h12
    have h_d1_gt1 : (1 : F) < 1 + dt * m78_rcModalDecayRate D1 g_0 C_0 := by
      have h_prod : (0 : F) < dt * m78_rcModalDecayRate D1 g_0 C_0 :=
        OrderedField.mul_pos hdt h_r1_pos
      have hp := OrderedField.add_lt_add_left h_prod (1 : F)
      rw [add_zero] at hp
      exact hp
    have h_d1_pos : (0 : F) < 1 + dt * m78_rcModalDecayRate D1 g_0 C_0 :=
      OrderedField.lt_trans m78_unit_pos_ne_div.1 h_d1_gt1
    have h_d12 :
        1 + dt * m78_rcModalDecayRate D1 g_0 C_0 <
        1 + dt * m78_rcModalDecayRate D2 g_0 C_0 :=
      OrderedField.add_lt_add_left (mul_lt_mul_of_pos_left h_r12 hdt) 1
    have h_d2_pos : (0 : F) < 1 + dt * m78_rcModalDecayRate D2 g_0 C_0 :=
      OrderedField.lt_trans h_d1_pos h_d12
    unfold m78_rcImplicitStepFactor
    refine ⟨div_pos m78_unit_pos_ne_div.1 h_d2_pos,
            h_inv_anti h_d1_pos h_d12, ?_⟩
    have h_lt1 := h_inv_anti m78_unit_pos_ne_div.1 h_d1_gt1
    rw [m78_unit_pos_ne_div.2.2 (1 : F)] at h_lt1
    exact h_lt1
  have h_collapse :=
    invented_m78_hypercube_antipodal_effective_resistance_exact_dimensional_collapse hR
  unfold m78_rcAntipodalTimeConstant
  exact ⟨h_gap_pos, h_rate_mono, h_step_contraction,
         mul_lt_mul_of_pos_right h_collapse.2.2.2.2.2.1 hC,
         mul_lt_mul_of_pos_right h_collapse.2.2.2.2.2.2.1 hC,
         mul_lt_mul_of_pos_right h_collapse.2.2.2.2.2.2.2 hC⟩

/-- **Flagship Theorem 78.12 (`invented_m78_concrete_4d_65536x_hexadecapole_corner_gain_witness`)**:
    **Concrete Rational `65,536 ×` `4D` Hexadecapole Hyper-Corner Amplification Witness**:
    Setting `C_1 = 1, C_2 = 2` (`2:1` capacitor dimerization) with just `K = 2` dimer cells per
    synthetic axis (`v_0 = 1`):
    - `1D` SSH end-mode impedance gain (`2^(2*2)`): `16 ×`,
    - `2D` BBH quadrupole corner gain (`(2^4)^2 = 2^8`): `256 ×`,
    - `3D` octupole corner gain (`2^12`): `4,096 ×`,
    - **`4D` hexadecapole hyper-corner gain (`(2^(2*2))^4 = 2^16`): `65,536 ×`**,
      achieved with `(2 * K)^4 = 256` total PCB nodes and strict hierarchy
      `16 < 256 < 4096 < 65536`! -/
theorem invented_m78_concrete_4d_65536x_hexadecapole_corner_gain_witness :
    let C_1 : F := 1
    let C_2 : F := 2
    let r : F := C_1 / C_2
    let g_inv : F := C_2 / C_1
    sq (m78_hexadecapoleMode r 1 0 0 0 0) / sq (m78_hexadecapoleMode r 1 2 2 2 2) =
      m78_natCast 65536 ∧
    m78_pow g_inv (2 * 2) = m78_natCast 16 ∧
    m78_pow g_inv (4 * 2) = m78_natCast 256 ∧
    m78_pow g_inv (6 * 2) = m78_natCast 4096 ∧
    m78_pow g_inv (8 * 2) = m78_natCast 65536 ∧
    (m78_natCast 16 : F) < m78_natCast 256 ∧
    (m78_natCast 256 : F) < m78_natCast 4096 ∧
    (m78_natCast 4096 : F) < m78_natCast 65536 := by
  have h1_lt_2 : (1 : F) < 2 := by
    show (1 : F) < 1 + 1
    have h := OrderedField.add_lt_add_left m78_unit_pos_ne_div.1 (1 : F)
    rw [add_zero] at h
    exact h
  have h_g_eq_2 : ((2 : F) / 1) = m78_natCast 2 := by
    have hc2 : (m78_natCast 2 : F) = 2 := by
      show ((0 : F) + 1) + 1 = 1 + 1
      rw [zero_add]
    rw [m78_unit_pos_ne_div.2.2 (2 : F), hc2]
  have h_hex :=
    invented_m78_4d_hexadecapole_0d_corner_localized_zero_mode
      m78_unit_pos_ne_div.1 h1_lt_2 m78_unit_pos_ne_div.2.1 2
  have hp4 : m78_pow ((2 : F) / 1) (2 * 2) = m78_natCast 16 := by
    rw [h_g_eq_2, ← m78_natCast_pow 2 4]
    rfl
  have hp8 : m78_pow ((2 : F) / 1) (4 * 2) = m78_natCast 256 := by
    rw [h_g_eq_2, ← m78_natCast_pow 2 8]
    rfl
  have hp12 : m78_pow ((2 : F) / 1) (6 * 2) = m78_natCast 4096 := by
    rw [h_g_eq_2, ← m78_natCast_pow 2 12]
    rfl
  have hp16 : m78_pow ((2 : F) / 1) (8 * 2) = m78_natCast 65536 := by
    rw [h_g_eq_2, ← m78_natCast_pow 2 16]
    rfl
  refine ⟨?_, hp4, hp8, hp12, hp16,
          m78_natCast_strict_mono (by decide : 16 < 256),
          m78_natCast_strict_mono (by decide : 256 < 4096),
          m78_natCast_strict_mono (by decide : 4096 < 65536)⟩
  have h_gain_2 :
      sq (m78_hexadecapoleMode ((1 : F) / 2) 1 0 0 0 0) /
        sq (m78_hexadecapoleMode ((1 : F) / 2) 1 2 2 2 2) =
      m78_pow ((2 : F) / 1) (8 * 2) := h_hex.2.2.1
  rw [h_gain_2, hp16]

end SyntheticHigherDimensional4DTesseractCircuitLatticeModule
