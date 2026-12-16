/-! ## Module 173: Self-Dual Zero-Casimir Persistent DC Circulation & Potential Conservation Breaking in Closed Dihedral-Symmetric Lossless Rings -/

section M173SelfDualZeroCasimirPersistentDCModule

variable {F : Type u} [OrderedField F]

/-! ### Part 0: Constructive Indexing, Natural Embedding, & Algebraic Building Blocks -/

def m173_natF : Nat → F
  | 0 => 0
  | n + 1 => m173_natF n + 1

private theorem m173_natF_one : (m173_natF 1 : F) = 1 := by
  show (0 : F) + 1 = 1
  exact zero_add 1

private theorem m173_natF_two : (m173_natF 2 : F) = 2 := by
  show ((0 : F) + 1) + 1 = 2
  rw [zero_add]
  rfl

private theorem m173_natF_three : (m173_natF 3 : F) = 3 := by
  show (((0 : F) + 1) + 1) + 1 = 3
  rw [zero_add]
  rfl

private theorem m173_natF_four : (m173_natF 4 : F) = 4 := by
  show ((((0 : F) + 1) + 1) + 1) + 1 = 4
  rw [zero_add]
  show ((1 : F) + 1 + 1) + 1 = (1 + 1) + (1 + 1)
  rw [add_assoc (1 + 1) 1 1]

private theorem m173_natF_add : ∀ (m n : Nat),
    (m173_natF (m + n) : F) = m173_natF m + m173_natF n
  | m, 0 => (add_zero (m173_natF m)).symm
  | m, n + 1 => by
    show m173_natF (m + n) + 1 = m173_natF m + (m173_natF n + 1)
    rw [m173_natF_add m n, add_assoc]

private theorem m173_natF_sub (m n : Nat) :
    (m173_natF (m + n) : F) - m173_natF n = m173_natF m := by
  rw [m173_natF_add m n, add_sub_cancel]

private theorem m173_natF_mul : ∀ (m n : Nat),
    (m173_natF (m * n) : F) = m173_natF m * m173_natF n
  | m, 0 => (mul_zero (m173_natF m)).symm
  | m, n + 1 => by
    show (m173_natF (m * n + m) : F) = m173_natF m * (m173_natF n + 1)
    rw [m173_natF_add (m * n) m, m173_natF_mul m n, mul_add, mul_one]

private theorem m173_natF_pos : ∀ (n : Nat), (0 : F) < m173_natF (n + 1)
  | 0 => by
    rw [m173_natF_one]
    exact OrderedField.zero_lt_one
  | n + 1 => by
    show (0 : F) < m173_natF (n + 1) + 1
    exact add_pos (m173_natF_pos n) OrderedField.zero_lt_one

private theorem m173_natF_div_exact (m k : Nat) (hk : (m173_natF (k + 1) : F) ≠ 0) :
    (m173_natF (m * (k + 1)) : F) / m173_natF (k + 1) = m173_natF m := by
  rw [m173_natF_mul m (k + 1), mul_div_cancel_right (m173_natF m) hk]

private theorem m173_three_ne_zero : (3 : F) ≠ 0 := ne_of_gt three_pos

private theorem m173_six_eq : (m173_natF 6 : F) = 2 * 3 := by
  rw [← m173_natF_two, ← m173_natF_three, ← m173_natF_mul 2 3]

private theorem m173_eight_eq : (m173_natF 8 : F) = 2 * 4 := by
  rw [← m173_natF_two, ← m173_natF_four, ← m173_natF_mul 2 4]

private theorem m173_twelve_eq : (m173_natF 12 : F) = 3 * 4 := by
  rw [← m173_natF_three, ← m173_natF_four, ← m173_natF_mul 3 4]

def m173_cube (x : F) : F := (x * x) * x

def m173_fourth (x : F) : F := sq (sq x)

def m173_odd_cubic (a b x : F) : F := a * x + b * m173_cube x

def m173_fin3_0 : Fin 3 := ⟨0, Nat.zero_lt_succ 2⟩
def m173_fin3_1 : Fin 3 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
def m173_fin3_2 : Fin 3 := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩

def m173_fin4_0 : Fin 4 := ⟨0, Nat.zero_lt_succ 3⟩
def m173_fin4_1 : Fin 4 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩
def m173_fin4_2 : Fin 4 := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))⟩
def m173_fin4_3 : Fin 4 := ⟨3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0)))⟩

private theorem m173_finSum3_expand (f : Fin 3 → F) :
    finSum 3 f = (f m173_fin3_0 + f m173_fin3_1) + f m173_fin3_2 := by
  show (((0 : F) + f m173_fin3_0) + f m173_fin3_1) + f m173_fin3_2 =
       (f m173_fin3_0 + f m173_fin3_1) + f m173_fin3_2
  rw [zero_add]

private theorem m173_finSum4_expand (f : Fin 4 → F) :
    finSum 4 f = ((f m173_fin4_0 + f m173_fin4_1) + f m173_fin4_2) + f m173_fin4_3 := by
  show ((((0 : F) + f m173_fin4_0) + f m173_fin4_1) + f m173_fin4_2) + f m173_fin4_3 =
       ((f m173_fin4_0 + f m173_fin4_1) + f m173_fin4_2) + f m173_fin4_3
  rw [zero_add]

private theorem m173_cycle3_telescope (a b c : F) :
    ((a - b) + (b - c)) + (c - a) = 0 := by
  rw [sub_add_sub_cancel a b c, sub_add_sub_cancel a c a, sub_self]

private theorem m173_cycle4_telescope (a b c d : F) :
    (((a - b) + (b - c)) + (c - d)) + (d - a) = 0 := by
  rw [sub_add_sub_cancel a b c, sub_add_sub_cancel a c d, sub_add_sub_cancel a d a, sub_self]

private theorem m173_two_mul (x : F) : (2 : F) * x = x + x := by
  show ((1 : F) + 1) * x = x + x
  rw [add_mul, one_mul]

private theorem m173_three_mul (x : F) : (3 : F) * x = (x + x) + x := by
  show ((2 : F) + 1) * x = (x + x) + x
  rw [add_mul, m173_two_mul, one_mul]

private theorem m173_four_mul (x : F) : (4 : F) * x = (x + x) + (x + x) := by
  show ((2 : F) + 2) * x = (x + x) + (x + x)
  rw [add_mul, m173_two_mul]

private theorem m173_neg_sq (x : F) : sq (-x) = sq x := by
  unfold sq
  exact neg_mul_neg x x

private theorem m173_neg_cube (x : F) : m173_cube (-x) = -(m173_cube x) := by
  unfold m173_cube
  rw [neg_mul_neg, mul_neg]

private theorem m173_neg_fourth (x : F) : m173_fourth (-x) = m173_fourth x := by
  unfold m173_fourth
  rw [m173_neg_sq]

private theorem m173_sq_zero : sq (0 : F) = 0 := by
  unfold sq
  exact mul_zero 0

private theorem m173_neg_sub_neg (u v : F) : (-u) - (-v) = -(u - v) := by
  rw [sub_eq_add_neg (-u) (-v), neg_neg, add_comm (-u) v, ← sub_eq_add_neg v u, ← neg_sub u v]

private theorem m173_sq_add (a b : F) :
    sq (a + b) = (sq a + sq b) + 2 * (a * b) := by
  unfold sq
  rw [add_mul, mul_add, mul_add, mul_comm b a, m173_two_mul (a * b)]
  calc (a * a + a * b) + (a * b + b * b)
    _ = a * a + (a * b + (a * b + b * b)) := add_assoc _ _ _
    _ = a * a + ((a * b + a * b) + b * b) := by rw [← add_assoc (a * b) (a * b) (b * b)]
    _ = a * a + (b * b + (a * b + a * b)) := by rw [add_comm (a * b + a * b) (b * b)]
    _ = (a * a + b * b) + (a * b + a * b) := (add_assoc _ _ _).symm

private theorem m173_sq_sub (a b : F) :
    sq (a - b) = (sq a + sq b) - 2 * (a * b) := by
  rw [sub_eq_add_neg a b, m173_sq_add a (-b), m173_neg_sq b, mul_neg, mul_neg, ← sub_eq_add_neg]

private theorem m173_diff_sq (a b : F) :
    (a - b) * (a + b) = sq a - sq b := by
  unfold sq
  calc (a - b) * (a + b)
    _ = (a - b) * a + (a - b) * b := mul_add (a - b) a b
    _ = (a * a - b * a) + (a * b - b * b) := by rw [sub_mul, sub_mul]
    _ = (a * a - a * b) + (a * b - b * b) := by rw [mul_comm b a]
    _ = a * a - b * b := sub_add_sub_cancel (a * a) (a * b) (b * b)

private theorem m173_sq_pair_sum (A B : F) :
    sq (A + B) + sq (A - B) = 2 * (sq A + sq B) := by
  rw [m173_sq_add A B, m173_sq_sub A B, sub_eq_add_neg (sq A + sq B) (2 * (A * B)),
      add_add_add_comm (sq A + sq B) (2 * (A * B)) (sq A + sq B) (-(2 * (A * B))),
      add_neg_cancel, add_zero, ← m173_two_mul (sq A + sq B)]

/-! ### Part 1: Closed Ring Graphs (`C_3` and `C_4`) & Topological Casimir Conservation -/

/-- Explicit closed 3-cycle `CircuitGraph 3 3` with zero external ports:
    edge `k` runs cyclically from node `k` to node `(k + 1) mod 3`. -/
def m173_c3_ring_graph : CircuitGraph 3 3 where
  src := fun e => e
  dst := fun e =>
    match e.val with
    | 0 => m173_fin3_1
    | 1 => m173_fin3_2
    | _ => m173_fin3_0

/-- Explicit closed 4-cycle `CircuitGraph 4 4` with zero external ports:
    edge `k` runs cyclically from node `k` to node `(k + 1) mod 4`. -/
def m173_c4_ring_graph : CircuitGraph 4 4 where
  src := fun e => e
  dst := fun e =>
    match e.val with
    | 0 => m173_fin4_1
    | 1 => m173_fin4_2
    | 2 => m173_fin4_3
    | _ => m173_fin4_0

private theorem m173_c3_coboundary_sum_zero (v : Fin 3 → F) :
    finSum 3 (coboundary m173_c3_ring_graph v) = 0 := by
  rw [m173_finSum3_expand]
  exact m173_cycle3_telescope (v m173_fin3_0) (v m173_fin3_1) (v m173_fin3_2)

private theorem m173_c4_coboundary_sum_zero (v : Fin 4 → F) :
    finSum 4 (coboundary m173_c4_ring_graph v) = 0 := by
  rw [m173_finSum4_expand]
  exact m173_cycle4_telescope (v m173_fin4_0) (v m173_fin4_1) (v m173_fin4_2) (v m173_fin4_3)

private theorem m173_c4_divergence_eval (i_edge : Fin 4 → F) :
    divergence m173_c4_ring_graph i_edge m173_fin4_0 = i_edge m173_fin4_0 - i_edge m173_fin4_3 ∧
    divergence m173_c4_ring_graph i_edge m173_fin4_1 = i_edge m173_fin4_1 - i_edge m173_fin4_0 ∧
    divergence m173_c4_ring_graph i_edge m173_fin4_2 = i_edge m173_fin4_2 - i_edge m173_fin4_1 ∧
    divergence m173_c4_ring_graph i_edge m173_fin4_3 = i_edge m173_fin4_3 - i_edge m173_fin4_2 := by
  have hd0 : divergence m173_c4_ring_graph i_edge m173_fin4_0 =
      i_edge m173_fin4_0 - i_edge m173_fin4_3 := by
    unfold divergence
    rw [m173_finSum4_expand]
    show (((i_edge m173_fin4_0 - 0) + (0 - 0)) + (0 - 0)) + (0 - i_edge m173_fin4_3) =
         i_edge m173_fin4_0 - i_edge m173_fin4_3
    rw [sub_zero, sub_self, add_zero, add_zero, sub_eq_add_neg 0 (i_edge m173_fin4_3),
        zero_add, ← sub_eq_add_neg]
  have hd1 : divergence m173_c4_ring_graph i_edge m173_fin4_1 =
      i_edge m173_fin4_1 - i_edge m173_fin4_0 := by
    unfold divergence
    rw [m173_finSum4_expand]
    show (((0 - i_edge m173_fin4_0) + (i_edge m173_fin4_1 - 0)) + (0 - 0)) + (0 - 0) =
         i_edge m173_fin4_1 - i_edge m173_fin4_0
    rw [sub_zero, sub_self, add_zero, add_zero, sub_eq_add_neg 0 (i_edge m173_fin4_0),
        zero_add, add_comm, ← sub_eq_add_neg]
  have hd2 : divergence m173_c4_ring_graph i_edge m173_fin4_2 =
      i_edge m173_fin4_2 - i_edge m173_fin4_1 := by
    unfold divergence
    rw [m173_finSum4_expand]
    show (((0 - 0) + (0 - i_edge m173_fin4_1)) + (i_edge m173_fin4_2 - 0)) + (0 - 0) =
         i_edge m173_fin4_2 - i_edge m173_fin4_1
    rw [sub_self, zero_add, add_zero, sub_zero, sub_eq_add_neg 0 (i_edge m173_fin4_1),
        zero_add, add_comm, ← sub_eq_add_neg]
  have hd3 : divergence m173_c4_ring_graph i_edge m173_fin4_3 =
      i_edge m173_fin4_3 - i_edge m173_fin4_2 := by
    unfold divergence
    rw [m173_finSum4_expand]
    show (((0 - 0) + (0 - 0)) + (0 - i_edge m173_fin4_2)) + (i_edge m173_fin4_3 - 0) =
         i_edge m173_fin4_3 - i_edge m173_fin4_2
    rw [sub_self, add_zero, zero_add, sub_zero, sub_eq_add_neg 0 (i_edge m173_fin4_2),
        zero_add, add_comm, ← sub_eq_add_neg]
  exact ⟨hd0, hd1, hd2, hd3⟩

/-- **Public Theorem 1 (`m173_c3_closed_ring_casimir_conservation`)**:
    On the closed 3-cycle `m173_c3_ring_graph` (zero external ports):
    1. `(D v)_k = v_k - v_{(k+1) mod 3}` and `(D^T i)_k = i_k - i_{(k-1) mod 3}` emerge directly
       from `coboundary` and `divergence`,
    2. For ANY (even inhomogeneous, asymmetric, nonlinear) constitutive maps `v_map` and `i_map`,
       any step obeying Faraday KVL `ΔΦ = dt · D v̄` and nodal KCL `Δq = -dt · D^T ī` identically
       conserves Total Nodal Charge `∑ q_k` AND Total Loop Flux `∑ Φ_k`,
    3. Dually, linear ring inductors `Δi = (dt / L) · D v̄` conserve `∑ i_k`. -/
theorem m173_c3_closed_ring_casimir_conservation
    (v_node i_edge : Fin 3 → F)
    (v_map i_map : Fin 3 → (F → F))
    (q0 q1 q_bar Phi0 Phi1 Phi_bar i0 i1 : Fin 3 → F)
    (dt L : F)
    (h_kvl : ∀ e : Fin 3,
      Phi1 e - Phi0 e = dt * coboundary m173_c3_ring_graph (fun k => v_map k (q_bar k)) e)
    (h_kcl : ∀ k : Fin 3,
      q1 k - q0 k = -(dt * divergence m173_c3_ring_graph (fun e => i_map e (Phi_bar e)) k))
    (h_dual_ind : ∀ e : Fin 3,
      i1 e - i0 e = (dt / L) * coboundary m173_c3_ring_graph (fun k => v_map k (q_bar k)) e) :
    (coboundary m173_c3_ring_graph v_node m173_fin3_0 = v_node m173_fin3_0 - v_node m173_fin3_1 ∧
     coboundary m173_c3_ring_graph v_node m173_fin3_1 = v_node m173_fin3_1 - v_node m173_fin3_2 ∧
     coboundary m173_c3_ring_graph v_node m173_fin3_2 = v_node m173_fin3_2 - v_node m173_fin3_0) ∧
    (divergence m173_c3_ring_graph i_edge m173_fin3_0 = i_edge m173_fin3_0 - i_edge m173_fin3_2 ∧
     divergence m173_c3_ring_graph i_edge m173_fin3_1 = i_edge m173_fin3_1 - i_edge m173_fin3_0 ∧
     divergence m173_c3_ring_graph i_edge m173_fin3_2 = i_edge m173_fin3_2 - i_edge m173_fin3_1) ∧
    finSum 3 q1 = finSum 3 q0 ∧
    finSum 3 Phi1 = finSum 3 Phi0 ∧
    finSum 3 i1 = finSum 3 i0 := by
  have hd0 : divergence m173_c3_ring_graph i_edge m173_fin3_0 =
      i_edge m173_fin3_0 - i_edge m173_fin3_2 := by
    unfold divergence
    rw [m173_finSum3_expand]
    show ((i_edge m173_fin3_0 - 0) + (0 - 0)) + (0 - i_edge m173_fin3_2) =
         i_edge m173_fin3_0 - i_edge m173_fin3_2
    rw [sub_zero, sub_self, add_zero, sub_eq_add_neg 0 (i_edge m173_fin3_2), zero_add,
        ← sub_eq_add_neg]
  have hd1 : divergence m173_c3_ring_graph i_edge m173_fin3_1 =
      i_edge m173_fin3_1 - i_edge m173_fin3_0 := by
    unfold divergence
    rw [m173_finSum3_expand]
    show ((0 - i_edge m173_fin3_0) + (i_edge m173_fin3_1 - 0)) + (0 - 0) =
         i_edge m173_fin3_1 - i_edge m173_fin3_0
    rw [sub_zero, sub_self, add_zero, sub_eq_add_neg 0 (i_edge m173_fin3_0), zero_add,
        add_comm, ← sub_eq_add_neg]
  have hd2 : divergence m173_c3_ring_graph i_edge m173_fin3_2 =
      i_edge m173_fin3_2 - i_edge m173_fin3_1 := by
    unfold divergence
    rw [m173_finSum3_expand]
    show ((0 - 0) + (0 - i_edge m173_fin3_1)) + (i_edge m173_fin3_2 - 0) =
         i_edge m173_fin3_2 - i_edge m173_fin3_1
    rw [sub_self, zero_add, sub_zero, sub_eq_add_neg 0 (i_edge m173_fin3_1), zero_add,
        add_comm, ← sub_eq_add_neg]
  have hq : finSum 3 q1 = finSum 3 q0 := by
    apply sub_eq_zero_iff.mp
    rw [← finSum_sub 3 q1 q0, finSum_congr h_kcl, finSum_neg, ← mul_finSum,
        finSum_divergence_zero, mul_zero, neg_zero]
  have hPhi : finSum 3 Phi1 = finSum 3 Phi0 := by
    apply sub_eq_zero_iff.mp
    rw [← finSum_sub 3 Phi1 Phi0, finSum_congr h_kvl, ← mul_finSum,
        m173_c3_coboundary_sum_zero, mul_zero]
  have hi : finSum 3 i1 = finSum 3 i0 := by
    apply sub_eq_zero_iff.mp
    rw [← finSum_sub 3 i1 i0, finSum_congr h_dual_ind, ← mul_finSum,
        m173_c3_coboundary_sum_zero, mul_zero]
  exact ⟨⟨rfl, rfl, rfl⟩, ⟨hd0, hd1, hd2⟩, hq, hPhi, hi⟩

/-- **Public Theorem 2 (`m173_c4_closed_ring_casimir_conservation`)**:
    On the closed 4-cycle `m173_c4_ring_graph` (zero external ports):
    1. `(D v)_k = v_k - v_{(k+1) mod 4}` and `(D^T i)_k = i_k - i_{(k-1) mod 4}` emerge directly
       from `coboundary` and `divergence`,
    2. For ANY (even inhomogeneous, asymmetric, nonlinear) constitutive maps `v_map` and `i_map`,
       any step obeying Faraday KVL `ΔΦ = dt · D v̄` and nodal KCL `Δq = -dt · D^T ī` identically
       conserves Total Nodal Charge `∑ q_k` AND Total Loop Flux `∑ Φ_k`,
    3. Dually, linear ring inductors `Δi = (dt / L) · D v̄` conserve `∑ i_k`. -/
theorem m173_c4_closed_ring_casimir_conservation
    (v_node i_edge : Fin 4 → F)
    (v_map i_map : Fin 4 → (F → F))
    (q0 q1 q_bar Phi0 Phi1 Phi_bar i0 i1 : Fin 4 → F)
    (dt L : F)
    (h_kvl : ∀ e : Fin 4,
      Phi1 e - Phi0 e = dt * coboundary m173_c4_ring_graph (fun k => v_map k (q_bar k)) e)
    (h_kcl : ∀ k : Fin 4,
      q1 k - q0 k = -(dt * divergence m173_c4_ring_graph (fun e => i_map e (Phi_bar e)) k))
    (h_dual_ind : ∀ e : Fin 4,
      i1 e - i0 e = (dt / L) * coboundary m173_c4_ring_graph (fun k => v_map k (q_bar k)) e) :
    (coboundary m173_c4_ring_graph v_node m173_fin4_0 = v_node m173_fin4_0 - v_node m173_fin4_1 ∧
     coboundary m173_c4_ring_graph v_node m173_fin4_1 = v_node m173_fin4_1 - v_node m173_fin4_2 ∧
     coboundary m173_c4_ring_graph v_node m173_fin4_2 = v_node m173_fin4_2 - v_node m173_fin4_3 ∧
     coboundary m173_c4_ring_graph v_node m173_fin4_3 = v_node m173_fin4_3 - v_node m173_fin4_0) ∧
    (divergence m173_c4_ring_graph i_edge m173_fin4_0 = i_edge m173_fin4_0 - i_edge m173_fin4_3 ∧
     divergence m173_c4_ring_graph i_edge m173_fin4_1 = i_edge m173_fin4_1 - i_edge m173_fin4_0 ∧
     divergence m173_c4_ring_graph i_edge m173_fin4_2 = i_edge m173_fin4_2 - i_edge m173_fin4_1 ∧
     divergence m173_c4_ring_graph i_edge m173_fin4_3 = i_edge m173_fin4_3 - i_edge m173_fin4_2) ∧
    finSum 4 q1 = finSum 4 q0 ∧
    finSum 4 Phi1 = finSum 4 Phi0 ∧
    finSum 4 i1 = finSum 4 i0 := by
  have hq : finSum 4 q1 = finSum 4 q0 := by
    apply sub_eq_zero_iff.mp
    rw [← finSum_sub 4 q1 q0, finSum_congr h_kcl, finSum_neg, ← mul_finSum,
        finSum_divergence_zero, mul_zero, neg_zero]
  have hPhi : finSum 4 Phi1 = finSum 4 Phi0 := by
    apply sub_eq_zero_iff.mp
    rw [← finSum_sub 4 Phi1 Phi0, finSum_congr h_kvl, ← mul_finSum,
        m173_c4_coboundary_sum_zero, mul_zero]
  have hi : finSum 4 i1 = finSum 4 i0 := by
    apply sub_eq_zero_iff.mp
    rw [← finSum_sub 4 i1 i0, finSum_congr h_dual_ind, ← mul_finSum,
        m173_c4_coboundary_sum_zero, mul_zero]
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, m173_c4_divergence_eval i_edge, hq, hPhi, hi⟩

/-! ### Part 2: Universal Linear No-Go & `N = 2` vs `N = 3` Cauchy Additivity `iff` Dichotomy -/

/-- Cyclic successor `k ↦ (k + 1) mod (N + 1)` on an arbitrary `(N + 1)`-node closed ring
    (constructed via explicit `Decidable` pattern matching, zero `propext`!). -/
def m173_nextCycleFin (N : Nat) (k : Fin (N + 1)) : Fin (N + 1) :=
  match (inferInstance : Decidable (k.val + 1 < N + 1)) with
  | isTrue h => ⟨k.val + 1, h⟩
  | isFalse _ => ⟨0, Nat.zero_lt_succ N⟩

def m173_periodicExtend {N : Nat} (w : Fin (N + 1) → F) (m : Nat) : F :=
  match (inferInstance : Decidable (m < N + 1)) with
  | isTrue h => w ⟨m, h⟩
  | isFalse _ => w ⟨0, Nat.zero_lt_succ N⟩

private theorem m173_finSum_cycle_diff_zero (N : Nat) (w : Fin (N + 1) → F) :
    finSum (N + 1) (fun k => w k - w (m173_nextCycleFin N k)) = 0 := by
  have h_congr : ∀ k : Fin (N + 1),
      w k - w (m173_nextCycleFin N k) =
      m173_periodicExtend w k.val - m173_periodicExtend w (k.val + 1) := by
    intro k
    have hk : m173_periodicExtend w k.val = w k := by
      unfold m173_periodicExtend
      cases (inferInstance : Decidable (k.val < N + 1)) with
      | isTrue hlt =>
        have hfin : (⟨k.val, hlt⟩ : Fin (N + 1)) = k := fin_eq_of_val_eq rfl
        exact congrArg w hfin
      | isFalse hge => exact False.elim (hge k.isLt)
    have hnext : m173_periodicExtend w (k.val + 1) = w (m173_nextCycleFin N k) := by
      unfold m173_periodicExtend m173_nextCycleFin
      cases (inferInstance : Decidable (k.val + 1 < N + 1)) with
      | isTrue _ => rfl
      | isFalse _ => rfl
    rw [hk, hnext]
  have hg0 : m173_periodicExtend w 0 = w ⟨0, Nat.zero_lt_succ N⟩ := by
    unfold m173_periodicExtend
    cases (inferInstance : Decidable (0 < N + 1)) with
    | isTrue hlt =>
      have hfin : (⟨0, hlt⟩ : Fin (N + 1)) = ⟨0, Nat.zero_lt_succ N⟩ := fin_eq_of_val_eq rfl
      exact congrArg w hfin
    | isFalse hge => exact False.elim (hge (Nat.zero_lt_succ N))
  have hgN : m173_periodicExtend w (N + 1) = w ⟨0, Nat.zero_lt_succ N⟩ := by
    unfold m173_periodicExtend
    cases (inferInstance : Decidable (N + 1 < N + 1)) with
    | isTrue hlt => exact False.elim (not_lt_self (N + 1) hlt)
    | isFalse _ => rfl
  rw [finSum_congr h_congr, yee2d_finSum_telescope (N + 1) (m173_periodicExtend w),
      hg0, hgN, sub_self]

/-- **Public Theorem 3 (`m173_linear_constitutive_zero_casimir_forces_zero_observable`)**:
    Universal Linear Constitutive No-Go Theorem across arbitrary `(N + 1)`-node closed rings:
    If the active ring constitutive law is homogeneous linear `f(x) = a * x`, then:
    1. Any zero-Casimir state (`finSum M x = 0`) forces identically zero observable sum (`∑ f(x_k) = 0`),
    2. Even when the conjugate vertex/branch storage elements have arbitrary inhomogeneous,
       asymmetric, nonlinear potentials `v_conj : Fin (N + 1) → (F → F)`, any Faraday/KCL ring step
       `x1 k - x0 k = dt * (v_conj k (y_bar k) - v_conj ((k+1) mod (N+1)) (y_bar ((k+1) mod (N+1))))`
       from `finSum (N + 1) x0 = 0` preserves `finSum (N + 1) x1 = 0` AND forces
       `finSum (N + 1) (fun k => a * x1 k) = 0` identically. -/
theorem m173_linear_constitutive_zero_casimir_forces_zero_observable
    (M N : Nat) (a dt : F) (x : Fin M → F)
    (x0 x1 y_bar : Fin (N + 1) → F) (v_conj : Fin (N + 1) → (F → F))
    (h_step : ∀ k : Fin (N + 1),
      x1 k - x0 k = dt * (v_conj k (y_bar k) - v_conj (m173_nextCycleFin N k) (y_bar (m173_nextCycleFin N k)))) :
    (finSum M x = 0 → finSum M (fun k => a * x k) = 0) ∧
    (finSum (N + 1) x0 = 0 →
      finSum (N + 1) x1 = 0 ∧ finSum (N + 1) (fun k => a * x1 k) = 0) := by
  have h_lin : ∀ (K : Nat) (z : Fin K → F), finSum K z = 0 → finSum K (fun k => a * z k) = 0 := by
    intro K z hz
    rw [← mul_finSum K a z, hz, mul_zero]
  refine ⟨h_lin M x, ?_⟩
  intro hx0
  have hdiff : finSum (N + 1) x1 - finSum (N + 1) x0 = 0 := by
    rw [← finSum_sub (N + 1) x1 x0, finSum_congr h_step, ← mul_finSum,
        m173_finSum_cycle_diff_zero N (fun k => v_conj k (y_bar k)), mul_zero]
  have hx1_eq : finSum (N + 1) x1 = finSum (N + 1) x0 := sub_eq_zero_iff.mp hdiff
  rw [hx0] at hx1_eq
  exact ⟨hx1_eq, h_lin (N + 1) x1 hx1_eq⟩

/-- **Public Theorem 4 (`m173_n2_odd_universal_zero_observable`)**:
    For `N = 2` and ANY odd constitutive law `f(-x) = -f(x)`, zero Casimir `x0 + x1 = 0`
    forces `f(x0) + f(x1) = 0` universally. -/
theorem m173_n2_odd_universal_zero_observable
    (f : F → F) (h_odd : ∀ x : F, f (-x) = -(f x))
    (x0 x1 : F) (h_zero_sum : x0 + x1 = 0) :
    f x0 + f x1 = 0 := by
  have hx1 : x1 = -x0 := eq_neg_of_add_eq_zero h_zero_sum
  rw [hx1, h_odd x0, add_neg_cancel]

/-- **Public Theorem 5 (`m173_c3_zero_observable_iff_cauchy_additive`)**:
    Exact `N = 3` Cauchy Additivity `iff` Dichotomy: for any odd constitutive law `f(-x) = -f(x)`,
    `f(x0) + f(x1) + f(x2) = 0` holds across the entire zero-Casimir subspace `x0 + x1 + x2 = 0`
    if and only if `f` satisfies Cauchy's functional equation `∀ u w, f(u + w) = f(u) + f(w)`. -/
theorem m173_c3_zero_observable_iff_cauchy_additive
    (f : F → F) (h_odd : ∀ x : F, f (-x) = -(f x)) :
    (∀ x0 x1 x2 : F, (x0 + x1) + x2 = 0 → (f x0 + f x1) + f x2 = 0) ↔
    (∀ u w : F, f (u + w) = f u + f w) := by
  constructor
  · intro h_zero u w
    have h_inst := h_zero u w (-(u + w)) (add_neg_cancel (u + w))
    rw [h_odd (u + w), ← sub_eq_add_neg (f u + f w) (f (u + w))] at h_inst
    exact (sub_eq_zero_iff.mp h_inst).symm
  · intro h_add x0 x1 x2 h_sum
    have hx2 : x2 = -(x0 + x1) := eq_neg_of_add_eq_zero h_sum
    rw [hx2, h_odd (x0 + x1), h_add x0 x1, add_neg_cancel]

/-! ### Part 3: `N = 3` Gauss Cubic Identity, Newton 4th-Power Isotropy & `SO(2)` Angular-Momentum Conservation -/

private theorem m173_cube_binomial (v u : F) :
    m173_cube (v + u) = (m173_cube v + 3 * (v * sq u)) + (3 * (sq v * u) + m173_cube u) := by
  unfold m173_cube sq
  have hsq : (v + u) * (v + u) = (v * v + u * u) + 2 * (v * u) := m173_sq_add v u
  rw [hsq, add_mul, add_mul, mul_add (v * v) v u, mul_add (u * u) v u,
      mul_add (2 * (v * u)) v u]
  have h_u2v : (u * u) * v = v * (u * u) := mul_comm (u * u) v
  have h_2vuv : (2 * (v * u)) * v = 2 * ((v * v) * u) := by
    calc (2 * (v * u)) * v
      _ = 2 * ((v * u) * v) := mul_assoc 2 (v * u) v
      _ = 2 * (v * (v * u)) := by rw [mul_comm (v * u) v]
      _ = 2 * ((v * v) * u) := by rw [← mul_assoc v v u]
  have h_2vuu : (2 * (v * u)) * u = 2 * (v * (u * u)) := by
    rw [mul_assoc 2 (v * u) u, mul_assoc v u u]
  rw [h_u2v, h_2vuv, h_2vuu]
  let V3 := (v * v) * v
  let VU2 := v * (u * u)
  let V2U := (v * v) * u
  let U3 := (u * u) * u
  change ((V3 + V2U) + (VU2 + U3)) + (2 * V2U + 2 * VU2) =
         (V3 + 3 * VU2) + (3 * V2U + U3)
  have h3a : VU2 + 2 * VU2 = 3 * VU2 := by
    rw [m173_two_mul VU2, m173_three_mul VU2, add_assoc]
  have h3b : V2U + 2 * V2U = 3 * V2U := by
    rw [m173_two_mul V2U, m173_three_mul V2U, add_assoc]
  calc ((V3 + V2U) + (VU2 + U3)) + (2 * V2U + 2 * VU2)
    _ = ((V3 + VU2) + (V2U + U3)) + (2 * VU2 + 2 * V2U) := by
        rw [add_add_add_comm V3 V2U VU2 U3, add_comm (2 * V2U) (2 * VU2)]
    _ = ((V3 + VU2) + 2 * VU2) + ((V2U + U3) + 2 * V2U) :=
        add_add_add_comm (V3 + VU2) (V2U + U3) (2 * VU2) (2 * V2U)
    _ = (V3 + (VU2 + 2 * VU2)) + ((V2U + 2 * V2U) + U3) := by
        rw [add_assoc V3 VU2 (2 * VU2), add_comm V2U U3,
            add_assoc U3 V2U (2 * V2U), add_comm U3 (V2U + 2 * V2U)]
    _ = (V3 + 3 * VU2) + (3 * V2U + U3) := by rw [h3a, h3b]

private theorem m173_gauss_cubes_zero_sum {x0 x1 x2 : F} (h_sum : (x0 + x1) + x2 = 0) :
    (m173_cube x0 + m173_cube x1) + m173_cube x2 = 3 * ((x0 * x1) * x2) := by
  have hx2 : x2 = -(x0 + x1) := eq_neg_of_add_eq_zero h_sum
  rw [hx2, m173_neg_cube (x0 + x1)]
  have h_expand : m173_cube (x0 + x1) =
      (m173_cube x0 + m173_cube x1) + 3 * ((x0 * x1) * (x0 + x1)) := by
    rw [m173_cube_binomial x0 x1]
    unfold sq
    calc (m173_cube x0 + 3 * (x0 * (x1 * x1))) + (3 * ((x0 * x0) * x1) + m173_cube x1)
      _ = (m173_cube x0 + m173_cube x1) + (3 * (x0 * (x1 * x1)) + 3 * ((x0 * x0) * x1)) := by
          rw [add_comm (3 * ((x0 * x0) * x1)) (m173_cube x1),
              add_add_add_comm (m173_cube x0) (3 * (x0 * (x1 * x1)))
                               (m173_cube x1) (3 * ((x0 * x0) * x1))]
      _ = (m173_cube x0 + m173_cube x1) + 3 * ((x0 * x1) * (x0 + x1)) := by
          rw [← mul_add 3 (x0 * (x1 * x1)) ((x0 * x0) * x1),
              ← mul_assoc x0 x1 x1,
              mul_comm (x0 * x0) x1, ← mul_assoc x1 x0 x0, mul_comm x1 x0,
              add_comm ((x0 * x1) * x1) ((x0 * x1) * x0),
              ← mul_add (x0 * x1) x0 x1]
  rw [h_expand, neg_add, ← add_assoc, add_neg_cancel, zero_add, mul_neg, mul_neg]

/-- **Public Theorem 6 (`m173_c3_gauss_cubic_instantaneous_breaking`)**:
    For `f(x) = a x + b x^3` on `C_3` under zero Casimir `x0 + x1 + x2 = 0`:
    1. `f(x0) + f(x1) + f(x2) = (3 * b) * (x0 * x1 * x2)` (Gauss cubic Vandermonde identity),
    2. Instantaneous zero-Casimir observable breaking occurs if and only if `b ≠ 0` and all
       three components `x0, x1, x2` are non-zero. -/
theorem m173_c3_gauss_cubic_instantaneous_breaking
    (a b x0 x1 x2 : F) (h_sum : (x0 + x1) + x2 = 0) :
    ((m173_odd_cubic a b x0 + m173_odd_cubic a b x1) + m173_odd_cubic a b x2 =
      (3 * b) * ((x0 * x1) * x2)) ∧
    (((m173_odd_cubic a b x0 + m173_odd_cubic a b x1) + m173_odd_cubic a b x2 ≠ 0) ↔
      (b ≠ 0 ∧ x0 ≠ 0 ∧ x1 ≠ 0 ∧ x2 ≠ 0)) := by
  have h_id : (m173_odd_cubic a b x0 + m173_odd_cubic a b x1) + m173_odd_cubic a b x2 =
      (3 * b) * ((x0 * x1) * x2) := by
    unfold m173_odd_cubic
    calc ((a * x0 + b * m173_cube x0) + (a * x1 + b * m173_cube x1)) +
           (a * x2 + b * m173_cube x2)
      _ = ((a * x0 + a * x1) + (b * m173_cube x0 + b * m173_cube x1)) +
           (a * x2 + b * m173_cube x2) := by
            rw [add_add_add_comm (a * x0) (b * m173_cube x0) (a * x1) (b * m173_cube x1)]
      _ = ((a * x0 + a * x1) + a * x2) +
           ((b * m173_cube x0 + b * m173_cube x1) + b * m173_cube x2) := add_add_add_comm _ _ _ _
      _ = a * ((x0 + x1) + x2) + b * ((m173_cube x0 + m173_cube x1) + m173_cube x2) := by
            rw [← mul_add a x0 x1, ← mul_add a (x0 + x1) x2,
                ← mul_add b (m173_cube x0) (m173_cube x1),
                ← mul_add b (m173_cube x0 + m173_cube x1) (m173_cube x2)]
      _ = (3 * b) * ((x0 * x1) * x2) := by
            rw [h_sum, mul_zero, zero_add, m173_gauss_cubes_zero_sum h_sum,
                ← mul_assoc b 3 _, mul_comm b 3]
  refine ⟨h_id, ?_⟩
  rw [h_id]
  constructor
  · intro h_nz
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hb
      apply h_nz
      rw [hb, mul_zero, zero_mul]
    · intro hx0
      apply h_nz
      rw [hx0, zero_mul, zero_mul, mul_zero]
    · intro hx1
      apply h_nz
      rw [hx1, mul_zero, zero_mul, mul_zero]
    · intro hx2
      apply h_nz
      rw [hx2, mul_zero, mul_zero]
  · intro h_all
    exact mul_ne_zero (mul_ne_zero m173_three_ne_zero h_all.1)
      (mul_ne_zero (mul_ne_zero h_all.2.1 h_all.2.2.1) h_all.2.2.2)

/-- **Public Theorem 7 (`m173_c3_newton_fourth_power_isotropic_identity`)**:
    **Newton's Fourth-Power Zero-Sum Identity** over `OrderedField F`:
    `x0 + x1 + x2 = 0 → 2 * (x0^4 + x1^4 + x2^4) = (x0^2 + x1^2 + x2^2)^2`.
    This exact rotational isotropy is the algebraic root of the accidental `SO(2)` symmetry on `C_3`. -/
theorem m173_c3_newton_fourth_power_isotropic_identity
    (x0 x1 x2 : F) (h_sum : (x0 + x1) + x2 = 0) :
    2 * ((m173_fourth x0 + m173_fourth x1) + m173_fourth x2) =
      sq ((sq x0 + sq x1) + sq x2) := by
  have hx2 : x2 = -(x0 + x1) := eq_neg_of_add_eq_zero h_sum
  rw [hx2, m173_neg_fourth (x0 + x1), m173_neg_sq (x0 + x1)]
  let S := sq x0 + sq x1
  let P := x0 * x1
  have h_p2 : sq x0 * sq x1 = sq P := by
    unfold sq
    exact mul_mul_mul_comm x0 x0 x1 x1
  have h_s2 : sq S = (m173_fourth x0 + m173_fourth x1) + 2 * sq P := by
    unfold m173_fourth
    rw [m173_sq_add (sq x0) (sq x1), h_p2]
  have h_x04_x14 : m173_fourth x0 + m173_fourth x1 = sq S - 2 * sq P := by
    calc m173_fourth x0 + m173_fourth x1
      _ = ((m173_fourth x0 + m173_fourth x1) + 2 * sq P) - 2 * sq P :=
          (add_sub_cancel _ _).symm
      _ = sq S - 2 * sq P := by rw [← h_s2]
  have h_x2_sq : sq (x0 + x1) = S + 2 * P := m173_sq_add x0 x1
  have h_2p_sq : sq (2 * P) = 4 * sq P := by
    unfold sq
    calc (2 * P) * (2 * P)
      _ = (2 * 2) * (P * P) := mul_mul_mul_comm 2 P 2 P
      _ = 4 * (P * P) := by
          have h22 : (2 : F) * 2 = 4 := by
            rw [← m173_natF_two, ← m173_natF_four, ← m173_natF_mul 2 2]
          rw [h22]
  have h_x2_4 : m173_fourth (x0 + x1) = (sq S + 4 * sq P) + 4 * (S * P) := by
    unfold m173_fourth
    rw [h_x2_sq, m173_sq_add S (2 * P), h_2p_sq]
    have h_2s2p : 2 * (S * (2 * P)) = 4 * (S * P) := by
      calc 2 * (S * (2 * P))
        _ = 2 * ((S * 2) * P) := by rw [← mul_assoc S 2 P]
        _ = 2 * ((2 * S) * P) := by rw [mul_comm S 2]
        _ = (2 * 2) * (S * P) := by rw [mul_assoc 2 S P, ← mul_assoc 2 2 (S * P)]
        _ = 4 * (S * P) := by
            rw [← m173_natF_two, ← m173_natF_four, ← m173_natF_mul 2 2]
    rw [h_2s2p]
  have h_sum4 : (m173_fourth x0 + m173_fourth x1) + m173_fourth (x0 + x1) =
      2 * ((sq S + sq P) + 2 * (S * P)) := by
    rw [h_x04_x14, h_x2_4]
    have h4p : (4 : F) * sq P = 2 * sq P + 2 * sq P := by
      rw [m173_four_mul (sq P), m173_two_mul (sq P)]
    have h4sp : (4 : F) * (S * P) = 2 * (S * P) + 2 * (S * P) := by
      rw [m173_four_mul (S * P), m173_two_mul (S * P)]
    rw [h4p, h4sp, sub_eq_add_neg (sq S) (2 * sq P)]
    calc (sq S + (-(2 * sq P))) + ((sq S + (2 * sq P + 2 * sq P)) + (2 * (S * P) + 2 * (S * P)))
      _ = ((sq S + (-(2 * sq P))) + (sq S + (2 * sq P + 2 * sq P))) + (2 * (S * P) + 2 * (S * P)) :=
          (add_assoc _ _ _).symm
      _ = ((sq S + sq S) + ((-(2 * sq P)) + (2 * sq P + 2 * sq P))) + (2 * (S * P) + 2 * (S * P)) := by
          rw [add_add_add_comm (sq S) (-(2 * sq P)) (sq S) (2 * sq P + 2 * sq P)]
      _ = ((sq S + sq S) + 2 * sq P) + (2 * (S * P) + 2 * (S * P)) := by
          rw [← add_assoc (-(2 * sq P)) (2 * sq P) (2 * sq P), neg_add_cancel, zero_add]
      _ = 2 * ((sq S + sq P) + 2 * (S * P)) := by
          rw [m173_two_mul ((sq S + sq P) + 2 * (S * P)), m173_two_mul (sq P),
              add_add_add_comm (sq S + sq P) (2 * (S * P)) (sq S + sq P) (2 * (S * P)),
              add_add_add_comm (sq S) (sq P) (sq S) (sq P)]
  have h_rsq : S + sq (x0 + x1) = 2 * (S + P) := by
    rw [h_x2_sq, m173_two_mul (S + P), m173_two_mul P,
        add_add_add_comm S P S P, add_assoc S S (P + P)]
  have h_rsq_sq : sq (S + sq (x0 + x1)) = 2 * (2 * ((sq S + sq P) + 2 * (S * P))) := by
    rw [h_rsq]
    unfold sq
    calc (2 * (S + P)) * (2 * (S + P))
      _ = 2 * (2 * ((S + P) * (S + P))) := by
          rw [mul_mul_mul_comm 2 (S + P) 2 (S + P), mul_assoc 2 2 _]
      _ = 2 * (2 * ((sq S + sq P) + 2 * (S * P))) := by
          rw [← m173_sq_add S P]
          rfl
  change 2 * ((m173_fourth x0 + m173_fourth x1) + m173_fourth (x0 + x1)) = sq (S + sq (x0 + x1))
  rw [h_sum4, h_rsq_sq]

/-- Second-difference Hodge restoring force `R_0(x) = 2 f(x_0) - f(x_1) - f(x_2)` on `C_3`. -/
def m173_c3_R0 (f : F → F) (x0 x1 x2 : F) : F := (2 * f x0 - f x1) - f x2

/-- Second-difference Hodge restoring force `R_1(x) = 2 f(x_1) - f(x_2) - f(x_0)` on `C_3`. -/
def m173_c3_R1 (f : F → F) (x0 x1 x2 : F) : F := (2 * f x1 - f x2) - f x0

/-- Second-difference Hodge restoring force `R_2(x) = 2 f(x_2) - f(x_0) - f(x_1)` on `C_3`. -/
def m173_c3_R2 (f : F → F) (x0 x1 x2 : F) : F := (2 * f x2 - f x0) - f x1

private theorem m173_c3_single_R_collinear {a b u v w : F} (h_sum : (u + v) + w = 0) :
    2 * m173_c3_R0 (m173_odd_cubic a b) u v w =
      (m173_natF 6 * a + 3 * b * ((sq u + sq v) + sq w)) * u := by
  unfold m173_c3_R0
  have h_sub_comb : ∀ p q r : F, (p - q) - r = p - (q + r) := by
    intro p q r
    rw [sub_eq_add_neg p q, sub_eq_add_neg _ r, add_assoc, ← neg_add, ← sub_eq_add_neg]
  rw [h_sub_comb]
  have hw : w = -(u + v) := eq_neg_of_add_eq_zero h_sum
  have h_vw : v + w = -u := by
    rw [hw, add_comm v (-(u + v)), neg_add, add_assoc (-u) (-v) v, neg_add_cancel v, add_zero]
  have h_lin : 2 * (a * u) - (a * v + a * w) = (3 * a) * u := by
    rw [← mul_add a v w, h_vw, mul_neg, sub_eq_add_neg, neg_neg,
        m173_two_mul (a * u), ← m173_three_mul (a * u), ← mul_assoc 3 a u]
  have h_cub_sum : (m173_cube u + m173_cube v) + m173_cube w = 3 * ((u * v) * w) :=
    m173_gauss_cubes_zero_sum h_sum
  have h_vw_cube : m173_cube v + m173_cube w = 3 * ((u * v) * w) - m173_cube u := by
    calc m173_cube v + m173_cube w
      _ = (m173_cube u + (m173_cube v + m173_cube w)) - m173_cube u := by
          rw [add_comm (m173_cube u) _, add_sub_cancel]
      _ = ((m173_cube u + m173_cube v) + m173_cube w) - m173_cube u := by
          rw [add_assoc]
      _ = 3 * ((u * v) * w) - m173_cube u := by rw [h_cub_sum]
  have h_cub : 2 * (b * m173_cube u) - (b * m173_cube v + b * m173_cube w) =
      (3 * b) * (m173_cube u - (u * v) * w) := by
    rw [← mul_add b (m173_cube v) (m173_cube w), h_vw_cube, mul_sub b _ (m173_cube u)]
    have h_flip : ∀ x y z : F, x - (y - z) = (x + z) - y := by
      intro x y z
      rw [sub_eq_add_neg y z, sub_eq_add_neg x _, neg_add, neg_neg,
          add_comm (-y) z, ← add_assoc, ← sub_eq_add_neg]
    rw [h_flip, m173_two_mul (b * m173_cube u)]
    have h3bu : ((b * m173_cube u + b * m173_cube u) + b * m173_cube u) =
        (3 * b) * m173_cube u := by
      rw [← m173_three_mul (b * m173_cube u), ← mul_assoc 3 b _]
    have h3bvw : b * (3 * ((u * v) * w)) = (3 * b) * ((u * v) * w) := by
      rw [← mul_assoc b 3 _, mul_comm b 3]
    rw [h3bu, h3bvw, ← mul_sub (3 * b)]
  have h_split :
      2 * m173_odd_cubic a b u - (m173_odd_cubic a b v + m173_odd_cubic a b w) =
      (2 * (a * u) - (a * v + a * w)) +
      (2 * (b * m173_cube u) - (b * m173_cube v + b * m173_cube w)) := by
    unfold m173_odd_cubic
    rw [mul_add 2 (a * u) (b * m173_cube u),
        add_add_add_comm (a * v) (b * m173_cube v) (a * w) (b * m173_cube w),
        sub_add_sub_comm]
  rw [h_split, h_lin, h_cub, mul_add 2 ((3 * a) * u) _]
  have h_rsq_u : 2 * (m173_cube u - (u * v) * w) = ((sq u + sq v) + sq w) * u := by
    rw [hw, m173_neg_sq (u + v), mul_neg, sub_eq_add_neg, neg_neg]
    unfold m173_cube
    have huv : ((u * v) * (u + v)) = ((u * v) + (v * v)) * u := by
      calc (u * v) * (u + v)
        _ = (u * v) * u + (u * v) * v := mul_add (u * v) u v
        _ = (u * v) * u + (v * v) * u := by rw [mul_assoc u v v, mul_comm u (v * v)]
        _ = (u * v + v * v) * u := (add_mul _ _ u).symm
    rw [huv, ← add_mul (u * u) (u * v + v * v) u, ← mul_assoc 2 _ u]
    apply congrArg (fun z => z * u)
    rw [m173_sq_add u v]
    unfold sq
    rw [m173_two_mul (u * u + (u * v + v * v)), m173_two_mul (u * v)]
    calc (u * u + (u * v + v * v)) + (u * u + (u * v + v * v))
      _ = (u * u + u * u) + ((u * v + v * v) + (u * v + v * v)) := add_add_add_comm _ _ _ _
      _ = (u * u + u * u) + ((u * v + u * v) + (v * v + v * v)) := by
          rw [add_add_add_comm (u * v) (v * v) (u * v) (v * v)]
      _ = (u * u + u * u) + ((v * v + v * v) + (u * v + u * v)) := by
          rw [add_comm (u * v + u * v) (v * v + v * v)]
      _ = ((u * u + v * v) + (u * u + v * v)) + (u * v + u * v) := by
          rw [← add_assoc (u * u + u * u) (v * v + v * v) (u * v + u * v),
              add_add_add_comm (u * u) (u * u) (v * v) (v * v)]
      _ = (u * u + v * v) + ((u * u + v * v) + (u * v + u * v)) := add_assoc _ _ _
  have h_6a : 2 * ((3 * a) * u) = (m173_natF 6 * a) * u := by
    rw [← mul_assoc 2 (3 * a) u, ← mul_assoc 2 3 a, ← m173_six_eq]
  have h_3b : 2 * ((3 * b) * (m173_cube u - (u * v) * w)) =
      (3 * b * ((sq u + sq v) + sq w)) * u := by
    calc 2 * ((3 * b) * (m173_cube u - (u * v) * w))
      _ = (3 * b) * (2 * (m173_cube u - (u * v) * w)) := by
          rw [← mul_assoc 2 (3 * b) _, mul_comm 2 (3 * b), mul_assoc (3 * b) 2 _]
      _ = (3 * b) * (((sq u + sq v) + sq w) * u) := by rw [h_rsq_u]
      _ = (3 * b * ((sq u + sq v) + sq w)) * u := (mul_assoc (3 * b) _ u).symm
  rw [h_6a, h_3b, ← add_mul]

/-- **Public Theorem 8 (`m173_c3_hodge_restoring_force_central_collinearity`)**:
    **Central-Force Hodge Collinearity on `C_3`**:
    Under `x0 + x1 + x2 = 0`, the second-difference restoring force `R_k(x) = 2 f(x_k) - f(x_{k+1}) - f(x_{k+2})`
    for `f(x) = a x + b x^3` satisfies `2 R_k(x) = (6 a + 3 b (x0^2 + x1^2 + x2^2)) x_k` for every `k = 0, 1, 2`,
    making the restoring force vector strictly parallel to the state vector `x` (`x_j R_k - x_k R_j = 0`). -/
theorem m173_c3_hodge_restoring_force_central_collinearity
    (a b x0 x1 x2 : F) (h_sum : (x0 + x1) + x2 = 0) :
    let f := m173_odd_cubic a b
    let r_sq := (sq x0 + sq x1) + sq x2
    let kappa2 := m173_natF 6 * a + 3 * b * r_sq
    2 * m173_c3_R0 f x0 x1 x2 = kappa2 * x0 ∧
    2 * m173_c3_R1 f x0 x1 x2 = kappa2 * x1 ∧
    2 * m173_c3_R2 f x0 x1 x2 = kappa2 * x2 ∧
    x0 * m173_c3_R1 f x0 x1 x2 - x1 * m173_c3_R0 f x0 x1 x2 = 0 ∧
    x1 * m173_c3_R2 f x0 x1 x2 - x2 * m173_c3_R1 f x0 x1 x2 = 0 ∧
    x2 * m173_c3_R0 f x0 x1 x2 - x0 * m173_c3_R2 f x0 x1 x2 = 0 := by
  intro f r_sq kappa2
  have h_sum120 : (x1 + x2) + x0 = 0 := by
    rw [add_comm (x1 + x2) x0, ← add_assoc x0 x1 x2, h_sum]
  have h_sum201 : (x2 + x0) + x1 = 0 := by
    rw [add_assoc x2 x0 x1, add_comm x2 (x0 + x1), h_sum]
  have h_rsq120 : (sq x1 + sq x2) + sq x0 = r_sq := by
    dsimp [r_sq]
    rw [add_comm (sq x1 + sq x2) (sq x0), ← add_assoc (sq x0) (sq x1) (sq x2)]
  have h_rsq201 : (sq x2 + sq x0) + sq x1 = r_sq := by
    dsimp [r_sq]
    rw [add_assoc (sq x2) (sq x0) (sq x1), add_comm (sq x2) (sq x0 + sq x1)]
  have h0 : 2 * m173_c3_R0 f x0 x1 x2 = kappa2 * x0 := m173_c3_single_R_collinear h_sum
  have h1 : 2 * m173_c3_R1 f x0 x1 x2 = kappa2 * x1 := by
    have h := m173_c3_single_R_collinear (a := a) (b := b) h_sum120
    rw [h_rsq120] at h
    exact h
  have h2 : 2 * m173_c3_R2 f x0 x1 x2 = kappa2 * x2 := by
    have h := m173_c3_single_R_collinear (a := a) (b := b) h_sum201
    rw [h_rsq201] at h
    exact h
  have h_cross : ∀ (u v Ru Rv : F),
      2 * Ru = kappa2 * u → 2 * Rv = kappa2 * v → u * Rv - v * Ru = 0 := by
    intro u v Ru Rv hu hv
    apply eq_of_mul_right_cancel two_ne_zero
    rw [zero_mul, sub_mul, mul_assoc u Rv 2, mul_comm Rv 2, hv,
        mul_assoc v Ru 2, mul_comm Ru 2, hu,
        ← mul_assoc u kappa2 v, mul_comm u kappa2, mul_assoc kappa2 u v,
        ← mul_assoc v kappa2 u, mul_comm v kappa2, mul_assoc kappa2 v u,
        mul_comm v u, sub_self]
  exact ⟨h0, h1, h2,
         h_cross x0 x1 _ _ h0 h1,
         h_cross x1 x2 _ _ h1 h2,
         h_cross x2 x0 _ _ h2 h0⟩

/-- Chiral bivector angular momentum `L_3(x, ξ) = x_0 ξ_1 - x_1 ξ_0` on `C_3`. -/
def m173_c3_ang_mom (x0 x1 xi0 xi1 : F) : F := x0 * xi1 - x1 * xi0

/-- Total `C_3` reduced Hamiltonian `H_3(x, ξ) = (C/6) ∑ ξ_k^2 + (a/2) ∑ x_k^2 + (b/8) (∑ x_k^2)^2`. -/
def m173_c3_hamiltonian (C a b x0 x1 x2 xi0 xi1 xi2 : F) : F :=
  ((C / m173_natF 6) * ((sq xi0 + sq xi1) + sq xi2) +
   (a / 2) * ((sq x0 + sq x1) + sq x2)) +
  (b / m173_natF 8) * sq ((sq x0 + sq x1) + sq x2)

/-- **Public Theorem 9 (`m173_c3_continuous_and_discrete_angular_momentum_conservation`)**:
    **Continuous & Discrete `SO(2)` Chiral Angular-Momentum Conservation on `C_3`**:
    1. Under `x0 + x1 + x2 = 0` and `ξ0 + ξ1 + ξ2 = 0`, `L_3` is cyclically `C_3`-invariant:
       `x0 ξ1 - x1 ξ0 = x1 ξ2 - x2 ξ1 = x2 ξ0 - x0 ξ2`,
    2. Along any continuous trajectory `(ẋ_k = ξ_k, C ξ̇_k = -R_k(x))`,
       `dL_3/dt = (ξ0 ξ1 - ξ1 ξ0) - (x0 R_1(x) - x1 R_0(x)) / C = 0` identically,
    3. Any discrete radial-symmetric Itoh-Abe step simultaneously conserves BOTH total Hamiltonian
       energy `H_3(x^(1), ξ^(1)) = H_3(x^(0), ξ^(0))` AND `L_3(x^(1), ξ^(1)) = L_3(x^(0), ξ^(0))`. -/
theorem m173_c3_continuous_and_discrete_angular_momentum_conservation
    (C a b dt : F) (hC : C ≠ 0)
    (x0 x1 x2 xi0 xi1 xi2 : F)
    (hx_sum : (x0 + x1) + x2 = 0)
    (hxi_sum : (xi0 + xi1) + xi2 = 0)
    (x0_0 x1_0 x2_0 xi0_0 xi1_0 xi2_0 x0_1 x1_1 x2_1 xi0_1 xi1_1 xi2_1 : F)
    (h_kin0 : x0_1 - x0_0 = dt * ((xi0_1 + xi0_0) / 2))
    (h_kin1 : x1_1 - x1_0 = dt * ((xi1_1 + xi1_0) / 2))
    (h_kin2 : x2_1 - x2_0 = dt * ((xi2_1 + xi2_0) / 2))
    (h_dyn0 : C * (xi0_1 - xi0_0) =
      -(dt * ((3 * a + ((3 * b) / 4) * (((sq x0_0 + sq x1_0) + sq x2_0) + ((sq x0_1 + sq x1_1) + sq x2_1))) *
        ((x0_1 + x0_0) / 2))))
    (h_dyn1 : C * (xi1_1 - xi1_0) =
      -(dt * ((3 * a + ((3 * b) / 4) * (((sq x0_0 + sq x1_0) + sq x2_0) + ((sq x0_1 + sq x1_1) + sq x2_1))) *
        ((x1_1 + x1_0) / 2))))
    (h_dyn2 : C * (xi2_1 - xi2_0) =
      -(dt * ((3 * a + ((3 * b) / 4) * (((sq x0_0 + sq x1_0) + sq x2_0) + ((sq x0_1 + sq x1_1) + sq x2_1))) *
        ((x2_1 + x2_0) / 2)))) :
    (x0 * xi1 - x1 * xi0 = x1 * xi2 - x2 * xi1 ∧
     x1 * xi2 - x2 * xi1 = x2 * xi0 - x0 * xi2) ∧
    ((xi0 * xi1 - xi1 * xi0) -
      (x0 * m173_c3_R1 (m173_odd_cubic a b) x0 x1 x2 -
       x1 * m173_c3_R0 (m173_odd_cubic a b) x0 x1 x2) / C = 0) ∧
    m173_c3_hamiltonian C a b x0_1 x1_1 x2_1 xi0_1 xi1_1 xi2_1 =
      m173_c3_hamiltonian C a b x0_0 x1_0 x2_0 xi0_0 xi1_0 xi2_0 ∧
    m173_c3_ang_mom x0_1 x1_1 xi0_1 xi1_1 = m173_c3_ang_mom x0_0 x1_0 xi0_0 xi1_0 := by
  have hx2 : x2 = -(x0 + x1) := eq_neg_of_add_eq_zero hx_sum
  have hxi2 : xi2 = -(xi0 + xi1) := eq_neg_of_add_eq_zero hxi_sum
  have h_cyc1 : x0 * xi1 - x1 * xi0 = x1 * xi2 - x2 * xi1 := by
    calc x0 * xi1 - x1 * xi0
      _ = (x0 * xi1 - x1 * xi0) + (x1 * xi1 + (-(x1 * xi1))) := by
          rw [add_neg_cancel, add_zero]
      _ = (-(x1 * xi0) + (-(x1 * xi1))) + (x0 * xi1 + x1 * xi1) := by
          rw [sub_eq_add_neg (x0 * xi1) (x1 * xi0),
              add_comm (x0 * xi1) (-(x1 * xi0)),
              add_comm (x1 * xi1) (-(x1 * xi1)),
              add_add_add_comm (-(x1 * xi0)) (x0 * xi1) (-(x1 * xi1)) (x1 * xi1)]
      _ = (-(x1 * (xi0 + xi1))) - (-(x0 + x1) * xi1) := by
          rw [← neg_add (x1 * xi0) (x1 * xi1), ← mul_add x1 xi0 xi1,
              ← add_mul x0 x1 xi1, neg_mul (x0 + x1) xi1,
              sub_eq_add_neg (-(x1 * (xi0 + xi1))) (-((x0 + x1) * xi1)), neg_neg]
      _ = x1 * xi2 - x2 * xi1 := by rw [hx2, hxi2, mul_neg]
  have h_cyc2 : x1 * xi2 - x2 * xi1 = x2 * xi0 - x0 * xi2 := by
    rw [← h_cyc1]
    calc x0 * xi1 - x1 * xi0
      _ = (-(x0 * xi0) + x0 * xi0) + (x0 * xi1 - x1 * xi0) := by
          rw [neg_add_cancel, zero_add]
      _ = (-(x0 * xi0) + (-(x1 * xi0))) + (x0 * xi0 + x0 * xi1) := by
          rw [sub_eq_add_neg (x0 * xi1) (x1 * xi0),
              add_comm (x0 * xi1) (-(x1 * xi0)),
              add_add_add_comm (-(x0 * xi0)) (x0 * xi0) (-(x1 * xi0)) (x0 * xi1)]
      _ = (-(x0 + x1) * xi0) - (x0 * (-(xi0 + xi1))) := by
          rw [← neg_add (x0 * xi0) (x1 * xi0), ← add_mul x0 x1 xi0, ← neg_mul (x0 + x1) xi0,
              ← mul_add x0 xi0 xi1, mul_neg x0 (xi0 + xi1),
              sub_eq_add_neg _ (-(x0 * (xi0 + xi1))), neg_neg]
      _ = x2 * xi0 - x0 * xi2 := by rw [hx2, hxi2]
  have h_cont :
      (xi0 * xi1 - xi1 * xi0) -
        (x0 * m173_c3_R1 (m173_odd_cubic a b) x0 x1 x2 -
         x1 * m173_c3_R0 (m173_odd_cubic a b) x0 x1 x2) / C = 0 := by
    have h_col := (m173_c3_hodge_restoring_force_central_collinearity a b x0 x1 x2 hx_sum).2.2.2.1
    rw [mul_comm xi1 xi0, sub_self, h_col, div_eq_mul_inv, zero_mul, sub_self]
  let r0_sq := (sq x0_0 + sq x1_0) + sq x2_0
  let r1_sq := (sq x0_1 + sq x1_1) + sq x2_1
  let K_stiff := 3 * a + ((3 * b) / 4) * (r0_sq + r1_sq)
  let c6 : F := m173_natF 6
  let c8 : F := m173_natF 8
  have h6_nz : c6 ≠ 0 := ne_of_gt (m173_natF_pos 5)
  have h8_nz : c8 ≠ 0 := ne_of_gt (m173_natF_pos 7)
  have h_ke_term : ∀ (u0 u1 w0 w1 : F),
      u1 - u0 = dt * ((w1 + w0) / 2) →
      C * (w1 - w0) = -(dt * (K_stiff * ((u1 + u0) / 2))) →
      C * (sq w1 - sq w0) = -(K_stiff * (sq u1 - sq u0)) := by
    intro u0 u1 w0 w1 h_ku h_dw
    have h_wdiff : C * (sq w1 - sq w0) = 2 * ((C * (w1 - w0)) * ((w1 + w0) / 2)) := by
      rw [← m173_diff_sq w1 w0]
      calc C * ((w1 - w0) * (w1 + w0))
        _ = (C * (w1 - w0)) * (w1 + w0) := (mul_assoc C _ _).symm
        _ = (C * (w1 - w0)) * (((w1 + w0) / 2) * 2) := by
            rw [div_mul_cancel (w1 + w0) two_ne_zero]
        _ = 2 * ((C * (w1 - w0)) * ((w1 + w0) / 2)) := by
            rw [← mul_assoc (C * (w1 - w0)) _ 2, mul_comm _ 2]
    have h_udiff : K_stiff * (sq u1 - sq u0) = 2 * ((K_stiff * ((u1 + u0) / 2)) * (u1 - u0)) := by
      rw [← m173_diff_sq u1 u0]
      calc K_stiff * ((u1 - u0) * (u1 + u0))
        _ = K_stiff * ((u1 + u0) * (u1 - u0)) := by rw [mul_comm (u1 - u0) (u1 + u0)]
        _ = (K_stiff * (u1 + u0)) * (u1 - u0) := (mul_assoc K_stiff _ _).symm
        _ = (K_stiff * (((u1 + u0) / 2) * 2)) * (u1 - u0) := by
            rw [div_mul_cancel (u1 + u0) two_ne_zero]
        _ = 2 * ((K_stiff * ((u1 + u0) / 2)) * (u1 - u0)) := by
            rw [← mul_assoc K_stiff _ 2, mul_comm (K_stiff * ((u1 + u0) / 2)) 2, mul_assoc 2 _ _]
    rw [h_wdiff, h_dw, neg_mul, mul_neg, h_udiff]
    apply congrArg Neg.neg
    apply congrArg (fun z => 2 * z)
    rw [mul_assoc dt (K_stiff * ((u1 + u0) / 2)) ((w1 + w0) / 2),
        mul_comm dt _, mul_assoc (K_stiff * ((u1 + u0) / 2)) _ dt,
        mul_comm ((w1 + w0) / 2) dt, ← h_ku]
  have h_ke0 := h_ke_term x0_0 x0_1 xi0_0 xi0_1 h_kin0 h_dyn0
  have h_ke1 := h_ke_term x1_0 x1_1 xi1_0 xi1_1 h_kin1 h_dyn1
  have h_ke2 := h_ke_term x2_0 x2_1 xi2_0 xi2_1 h_kin2 h_dyn2
  have h_s3 : ∀ a1 a2 a3 b1 b2 b3 : F,
      ((a1 + a2) + a3) - ((b1 + b2) + b3) = ((a1 - b1) + (a2 - b2)) + (a3 - b3) := by
    intro a1 a2 a3 b1 b2 b3
    rw [← sub_add_sub_comm (a1 + a2) (b1 + b2) a3 b3, ← sub_add_sub_comm a1 b1 a2 b2]
  have h_H_eq :
      m173_c3_hamiltonian C a b x0_1 x1_1 x2_1 xi0_1 xi1_1 xi2_1 =
      m173_c3_hamiltonian C a b x0_0 x1_0 x2_0 xi0_0 xi1_0 xi2_0 := by
    apply sub_eq_zero_iff.mp
    apply eq_of_mul_right_cancel (mul_ne_zero h6_nz h8_nz)
    rw [zero_mul]
    unfold m173_c3_hamiltonian
    let W0 := (sq xi0_0 + sq xi1_0) + sq xi2_0
    let W1 := (sq xi0_1 + sq xi1_1) + sq xi2_1
    have h_W_diff : C * (W1 - W0) = -(K_stiff * (r1_sq - r0_sq)) := by
      dsimp [W1, W0, r1_sq, r0_sq]
      rw [h_s3, h_s3 (sq x0_1) (sq x1_1) (sq x2_1), mul_add C, mul_add C,
          h_ke0, h_ke1, h_ke2, ← neg_add, ← neg_add, ← mul_add K_stiff, ← mul_add K_stiff]
    have h_H_sub :
        (((C / c6) * W1 + (a / 2) * r1_sq) + (b / c8) * sq r1_sq) -
        (((C / c6) * W0 + (a / 2) * r0_sq) + (b / c8) * sq r0_sq) =
        (((C / c6) * (W1 - W0) + (a / 2) * (r1_sq - r0_sq)) +
         (b / c8) * (sq r1_sq - sq r0_sq)) := by
      rw [h_s3, ← mul_sub (C / c6) W1 W0,
          ← mul_sub (a / 2) r1_sq r0_sq,
          ← mul_sub (b / c8) (sq r1_sq) (sq r0_sq)]
    change ((((C / c6) * W1 + (a / 2) * r1_sq) + (b / c8) * sq r1_sq) -
            (((C / c6) * W0 + (a / 2) * r0_sq) + (b / c8) * sq r0_sq)) *
           (c6 * c8) = 0
    rw [h_H_sub, add_mul, add_mul]
    have h_t1 : ((C / c6) * (W1 - W0)) * (c6 * c8) =
        -(c8 * (K_stiff * (r1_sq - r0_sq))) := by
      calc ((C / c6) * (W1 - W0)) * (c6 * c8)
        _ = (((C / c6) * c6) * (W1 - W0)) * c8 := by
            rw [← mul_assoc _ c6 c8,
                mul_assoc (C / c6) (W1 - W0) c6,
                mul_comm (W1 - W0) c6,
                ← mul_assoc (C / c6) c6 (W1 - W0)]
        _ = (C * (W1 - W0)) * c8 := by rw [div_mul_cancel C h6_nz]
        _ = -(c8 * (K_stiff * (r1_sq - r0_sq))) := by
            rw [h_W_diff, neg_mul, mul_comm _ c8]
    have hc6_eq : c6 = (2 : F) * 3 := m173_six_eq
    have hc8_eq : c8 = (2 : F) * 4 := m173_eight_eq
    have h68_eq : c6 * c8 = 2 * (c8 * 3) := by
      rw [hc6_eq, mul_assoc (2 : F) 3 c8, mul_comm (3 : F) c8]
    have h_t2 : ((a / 2) * (r1_sq - r0_sq)) * (c6 * c8) =
        c8 * ((3 * a) * (r1_sq - r0_sq)) := by
      rw [h68_eq, ← mul_assoc ((a / 2) * (r1_sq - r0_sq)) 2 (c8 * 3),
          mul_assoc (a / 2) (r1_sq - r0_sq) 2, mul_comm (r1_sq - r0_sq) 2,
          ← mul_assoc (a / 2) 2 (r1_sq - r0_sq), div_mul_cancel a two_ne_zero]
      calc (a * (r1_sq - r0_sq)) * (c8 * 3)
        _ = (c8 * 3) * (a * (r1_sq - r0_sq)) := mul_comm _ _
        _ = c8 * ((3 * a) * (r1_sq - r0_sq)) := by
            rw [mul_assoc c8 3 _, ← mul_assoc 3 a _]
    have h_t3 : ((b / c8) * (sq r1_sq - sq r0_sq)) * (c6 * c8) =
        c8 * ((((3 * b) / 4) * (r0_sq + r1_sq)) * (r1_sq - r0_sq)) := by
      rw [← m173_diff_sq r1_sq r0_sq, add_comm r1_sq r0_sq,
          mul_comm c6 c8,
          ← mul_assoc ((b / c8) * _) c8 c6,
          mul_assoc (b / c8) _ c8,
          mul_comm ((r1_sq - r0_sq) * (r0_sq + r1_sq)) c8,
          ← mul_assoc (b / c8) c8 _,
          div_mul_cancel b h8_nz]
      have h8_div4 : c8 * ((3 * b) / 4) = c6 * b := by
        rw [hc8_eq, hc6_eq, mul_comm (2 : F) 4,
            mul_assoc (4 : F) 2 ((3 * b) / 4), mul_comm (2 : F) ((3 * b) / 4),
            ← mul_assoc (4 : F) ((3 * b) / 4) 2, mul_div_cancel_left (3 * b) four_ne_zero,
            mul_comm (3 * b) 2, ← mul_assoc (2 : F) 3 b]
      calc (b * ((r1_sq - r0_sq) * (r0_sq + r1_sq))) * c6
        _ = (c6 * b) * ((r0_sq + r1_sq) * (r1_sq - r0_sq)) := by
            rw [mul_comm _ c6, ← mul_assoc c6 b _,
                mul_comm (r1_sq - r0_sq) (r0_sq + r1_sq)]
        _ = (c8 * ((3 * b) / 4)) * ((r0_sq + r1_sq) * (r1_sq - r0_sq)) := by
            rw [← h8_div4]
        _ = c8 * ((((3 * b) / 4) * (r0_sq + r1_sq)) * (r1_sq - r0_sq)) := by
            rw [mul_assoc c8 ((3 * b) / 4) _,
                ← mul_assoc ((3 * b) / 4) (r0_sq + r1_sq) (r1_sq - r0_sq)]
    rw [h_t1, h_t2, h_t3, add_assoc (-(c8 * (K_stiff * (r1_sq - r0_sq)))),
        ← mul_add c8, ← add_mul (3 * a) _ (r1_sq - r0_sq)]
    exact neg_add_cancel (c8 * (K_stiff * (r1_sq - r0_sq)))
  have h_L_eq :
      m173_c3_ang_mom x0_1 x1_1 xi0_1 xi1_1 = m173_c3_ang_mom x0_0 x1_0 xi0_0 xi1_0 := by
    apply sub_eq_zero_iff.mp
    apply eq_of_mul_right_cancel hC
    rw [zero_mul]
    unfold m173_c3_ang_mom
    have h_dsub :
        (x0_1 * xi1_1 - x1_1 * xi0_1) - (x0_0 * xi1_0 - x1_0 * xi0_0) =
        (x0_1 * xi1_1 - x0_0 * xi1_0) - (x1_1 * xi0_1 - x1_0 * xi0_0) := by
      rw [sub_eq_add_neg (x0_1 * xi1_1 - x1_1 * xi0_1) _,
          sub_eq_add_neg (x0_0 * xi1_0) (x1_0 * xi0_0),
          neg_add, neg_neg, sub_eq_add_neg (x0_1 * xi1_1) (x1_1 * xi0_1),
          add_add_add_comm (x0_1 * xi1_1) (-(x1_1 * xi0_1)) (-(x0_0 * xi1_0)) (x1_0 * xi0_0),
          ← sub_eq_add_neg (x0_1 * xi1_1) (x0_0 * xi1_0),
          add_comm (-(x1_1 * xi0_1)) (x1_0 * xi0_0),
          ← sub_eq_add_neg (x1_0 * xi0_0) (x1_1 * xi0_1),
          ← neg_sub (x1_1 * xi0_1) (x1_0 * xi0_0),
          ← sub_eq_add_neg]
    rw [h_dsub, bilinear_midpoint_diff x0_0 x0_1 xi1_0 xi1_1,
        bilinear_midpoint_diff x1_0 x1_1 xi0_0 xi0_1,
        h_kin0, h_kin1, sub_mul, add_mul, add_mul]
    let xm0 := (x0_1 + x0_0) / 2
    let xm1 := (x1_1 + x1_0) / 2
    let wm0 := (xi0_1 + xi0_0) / 2
    let wm1 := (xi1_1 + xi1_0) / 2
    have hd0' : (xm0 * (xi1_1 - xi1_0)) * C = xm0 * (-(dt * (K_stiff * xm1))) := by
      rw [mul_assoc xm0 _ C, mul_comm (xi1_1 - xi1_0) C, h_dyn1]
    have hd1' : (xm1 * (xi0_1 - xi0_0)) * C = xm1 * (-(dt * (K_stiff * xm0))) := by
      rw [mul_assoc xm1 _ C, mul_comm (xi0_1 - xi0_0) C, h_dyn0]
    change ((xm0 * (xi1_1 - xi1_0)) * C + ((dt * wm0) * wm1) * C) -
           ((xm1 * (xi0_1 - xi0_0)) * C + ((dt * wm1) * wm0) * C) = 0
    rw [hd0', hd1']
    have h_xm_eq : xm0 * (-(dt * (K_stiff * xm1))) = xm1 * (-(dt * (K_stiff * xm0))) := by
      rw [mul_neg, mul_neg]
      apply congrArg Neg.neg
      calc xm0 * (dt * (K_stiff * xm1))
        _ = (dt * K_stiff) * (xm0 * xm1) := by
            rw [← mul_assoc dt K_stiff xm1, ← mul_assoc xm0 (dt * K_stiff) xm1,
                mul_comm xm0 (dt * K_stiff), mul_assoc (dt * K_stiff) xm0 xm1]
        _ = (dt * K_stiff) * (xm1 * xm0) := by rw [mul_comm xm0 xm1]
        _ = xm1 * (dt * (K_stiff * xm0)) := by
            rw [← mul_assoc (dt * K_stiff) xm1 xm0, mul_comm (dt * K_stiff) xm1,
                mul_assoc xm1 (dt * K_stiff) xm0, mul_assoc dt K_stiff xm0]
    have h_wm_eq : ((dt * wm0) * wm1) * C = ((dt * wm1) * wm0) * C := by
      rw [mul_assoc dt wm0 wm1, mul_comm wm0 wm1, ← mul_assoc dt wm1 wm0]
    rw [h_xm_eq, h_wm_eq, sub_self]
  exact ⟨⟨h_cyc1, h_cyc2⟩, h_cont, h_H_eq, h_L_eq⟩

/-! ### Part 4: `N = 4` Dihedral `D_4` Mode Decomposition, Quartic Anisotropy & Angular-Momentum Breaking -/

def m173_c4_x0 (x1 x2 : F) : F := x1 + x2
def m173_c4_x1 (y1 x2 : F) : F := y1 - x2
def m173_c4_x2 (x1 x2 : F) : F := (-x1) + x2
def m173_c4_x3 (y1 x2 : F) : F := (-y1) - x2

def m173_c4_mode_vec (x1 y1 x2 : F) (k : Fin 4) : F :=
  match k.val with
  | 0 => m173_c4_x0 x1 x2
  | 1 => m173_c4_x1 y1 x2
  | 2 => m173_c4_x2 x1 x2
  | _ => m173_c4_x3 y1 x2

private theorem m173_sq_pair_signed (u v : F) :
    sq (u + v) + sq ((-u) + v) = 2 * (sq u + sq v) := by
  have h1 : u + v = v + u := add_comm u v
  have h2 : (-u) + v = v - u := by rw [add_comm (-u) v, ← sub_eq_add_neg]
  rw [h1, h2, m173_sq_pair_sum v u, add_comm (sq v) (sq u)]

private theorem m173_fourth_pair_signed (u v : F) :
    m173_fourth (u + v) + m173_fourth ((-u) + v) =
      2 * (m173_fourth u + m173_fourth v) + m173_natF 12 * (sq v * sq u) := by
  have h1 : u + v = v + u := add_comm u v
  have h2 : (-u) + v = v - u := by rw [add_comm (-u) v, ← sub_eq_add_neg]
  rw [h1, h2]
  unfold m173_fourth
  rw [m173_sq_add v u, m173_sq_sub v u, m173_sq_pair_sum (sq v + sq u) (2 * (v * u)),
      m173_sq_add (sq v) (sq u)]
  have h_2vu_sq : sq (2 * (v * u)) = 4 * (sq v * sq u) := by
    unfold sq
    calc (2 * (v * u)) * (2 * (v * u))
      _ = (2 * 2) * ((v * u) * (v * u)) := mul_mul_mul_comm 2 (v * u) 2 (v * u)
      _ = 4 * ((v * v) * (u * u)) := by
          have h22 : (2 : F) * 2 = 4 := by
            rw [← m173_natF_two, ← m173_natF_four, ← m173_natF_mul 2 2]
          rw [h22, mul_mul_mul_comm v u v u]
  rw [h_2vu_sq, add_comm (sq (sq v)) (sq (sq u)),
      add_assoc (sq (sq u) + sq (sq v)) (2 * (sq v * sq u)) (4 * (sq v * sq u)),
      ← add_mul (2 : F) 4 (sq v * sq u), mul_add (2 : F) (sq (sq u) + sq (sq v)) _,
      ← mul_assoc (2 : F) (2 + 4) (sq v * sq u)]
  have h12 : (2 : F) * (2 + 4) = m173_natF 12 := by
    rw [← m173_natF_two, ← m173_natF_four, ← m173_natF_add 2 4, ← m173_natF_mul 2 6]
  rw [h12]

private theorem m173_cube_pair_signed_sum (u v : F) :
    m173_cube (u + v) + m173_cube ((-u) + v) =
      2 * m173_cube v + m173_natF 6 * (v * sq u) := by
  have h1 : u + v = v + u := add_comm u v
  rw [h1, add_comm (-u) v, m173_cube_binomial v u, m173_cube_binomial v (-u),
      m173_neg_sq u, m173_neg_cube u, mul_neg (sq v) u, mul_neg 3 (sq v * u),
      ← neg_add (3 * (sq v * u)) (m173_cube u),
      add_add_add_comm (m173_cube v + 3 * (v * sq u)) (3 * (sq v * u) + m173_cube u)
                       (m173_cube v + 3 * (v * sq u)) (-(3 * (sq v * u) + m173_cube u)),
      add_neg_cancel, add_zero, ← m173_two_mul (m173_cube v + 3 * (v * sq u)),
      mul_add (2 : F) (m173_cube v) _, ← mul_assoc (2 : F) 3 _, ← m173_six_eq]

private theorem m173_cube_pair_signed_diff (u v : F) :
    m173_cube (u + v) - m173_cube ((-u) + v) =
      2 * (m173_cube u + 3 * (u * sq v)) := by
  have h1 : u + v = v + u := add_comm u v
  rw [h1, add_comm (-u) v, m173_cube_binomial v u, m173_cube_binomial v (-u),
      m173_neg_sq u, m173_neg_cube u, mul_neg (sq v) u, mul_neg 3 (sq v * u),
      ← neg_add (3 * (sq v * u)) (m173_cube u),
      sub_eq_add_neg ((m173_cube v + 3 * (v * sq u)) + (3 * (sq v * u) + m173_cube u)) _,
      neg_add, neg_neg,
      add_add_add_comm (m173_cube v + 3 * (v * sq u)) (3 * (sq v * u) + m173_cube u)
                       (-(m173_cube v + 3 * (v * sq u))) (3 * (sq v * u) + m173_cube u),
      add_neg_cancel, zero_add, ← m173_two_mul,
      add_comm (3 * (sq v * u)) (m173_cube u), mul_comm (sq v) u]

/-- **Public Theorem 10 (`m173_c4_dihedral_zero_casimir_mode_decomposition`)**:
    **`N = 4` Dihedral `D_4` Zero-Casimir Mode Decomposition & Quartic Power-Sum Formula**:
    Parameterizing `C_4` via `z = (x1 + x2, y1 - x2, -x1 + x2, -y1 - x2)`:
    1. `z0 + z1 + z2 + z3 = 0` (`finSum 4 (m173_c4_mode_vec x1 y1 x2) = 0`) identically,
    2. Every zero-Casimir vector `(w0, w1, w2, w3)` (`w0 + w1 + w2 + w3 = 0`) is uniquely reconstructed
       by `x1 = (w0 - w2) / 2`, `y1 = (w1 - w3) / 2`, `x2 = ((w0 - w1) + (w2 - w3)) / 4`,
    3. `z0^2 + z1^2 + z2^2 + z3^2 = 2 * ((x1^2 + y1^2) + 2 * x2^2)`,
    4. `z0^4 + z1^4 + z2^4 + z3^4 = 2 * ((x1^4 + y1^4) + 2 * x2^4) + 12 * (x2^2 * (x1^2 + y1^2))`. -/
theorem m173_c4_dihedral_zero_casimir_mode_decomposition
    (x1 y1 x2 w0 w1 w2 w3 : F)
    (hw_sum : ((w0 + w1) + w2) + w3 = 0) :
    let z0 := m173_c4_x0 x1 x2
    let z1 := m173_c4_x1 y1 x2
    let z2 := m173_c4_x2 x1 x2
    let z3 := m173_c4_x3 y1 x2
    let rx1 := (w0 - w2) / 2
    let ry1 := (w1 - w3) / 2
    let rx2 := ((w0 - w1) + (w2 - w3)) / 4
    (((z0 + z1) + z2) + z3 = 0 ∧ finSum 4 (m173_c4_mode_vec x1 y1 x2) = 0) ∧
    (m173_c4_x0 rx1 rx2 = w0 ∧ m173_c4_x1 ry1 rx2 = w1 ∧
     m173_c4_x2 rx1 rx2 = w2 ∧ m173_c4_x3 ry1 rx2 = w3) ∧
    (((sq z0 + sq z1) + sq z2) + sq z3 = 2 * ((sq x1 + sq y1) + 2 * sq x2)) ∧
    (((m173_fourth z0 + m173_fourth z1) + m173_fourth z2) + m173_fourth z3 =
      2 * ((m173_fourth x1 + m173_fourth y1) + 2 * m173_fourth x2) +
      m173_natF 12 * (sq x2 * (sq x1 + sq y1))) := by
  intro z0 z1 z2 z3 rx1 ry1 rx2
  have h_pair4 : ∀ a b c d : F, ((a + b) + c) + d = (a + c) + (b + d) := by
    intro a b c d
    rw [add_assoc (a + b) c d, add_assoc a b (c + d), ← add_assoc b c d,
        add_comm b c, add_assoc c b d, ← add_assoc a c (b + d)]
  have h_zsum : ((z0 + z1) + z2) + z3 = 0 := by
    dsimp [z0, z1, z2, z3, m173_c4_x0, m173_c4_x1, m173_c4_x2, m173_c4_x3]
    rw [h_pair4, sub_eq_add_neg y1 x2, sub_eq_add_neg (-y1) x2,
        add_add_add_comm x1 x2 (-x1) x2, add_neg_cancel x1, zero_add,
        add_add_add_comm y1 (-x2) (-y1) (-x2), add_neg_cancel y1, zero_add,
        ← neg_add x2 x2, add_neg_cancel]
  have h_fsum : finSum 4 (m173_c4_mode_vec x1 y1 x2) = 0 := by
    rw [m173_finSum4_expand]
    exact h_zsum
  have h22 : (2 : F) * 2 = 4 := by
    rw [← m173_natF_two, ← m173_natF_four, ← m173_natF_mul 2 2]
  have h_rx1_4 : rx1 * 4 = 2 * (w0 - w2) := by
    dsimp [rx1]
    rw [← h22, ← mul_assoc ((w0 - w2) / 2) 2 2, div_mul_cancel _ two_ne_zero, mul_comm _ 2]
  have h_ry1_4 : ry1 * 4 = 2 * (w1 - w3) := by
    dsimp [ry1]
    rw [← h22, ← mul_assoc ((w1 - w3) / 2) 2 2, div_mul_cancel _ two_ne_zero, mul_comm _ 2]
  have h_rx2_4 : rx2 * 4 = (w0 - w1) + (w2 - w3) := div_mul_cancel _ four_ne_zero
  have hw3 : w3 = -((w0 + w1) + w2) := eq_neg_of_add_eq_zero hw_sum
  have h_rec0 : m173_c4_x0 rx1 rx2 = w0 := by
    apply eq_of_mul_right_cancel four_ne_zero
    unfold m173_c4_x0
    rw [add_mul, h_rx1_4, h_rx2_4, hw3, sub_eq_add_neg w2 (-((w0 + w1) + w2)), neg_neg,
        m173_two_mul (w0 - w2)]
    calc ((w0 - w2) + (w0 - w2)) + ((w0 - w1) + (w2 + ((w0 + w1) + w2)))
      _ = ((w0 + w0) - (w2 + w2)) + ((w0 - w1) + ((w0 + w1) + (w2 + w2))) := by
          rw [sub_add_sub_comm w0 w2 w0 w2,
              add_comm w2 ((w0 + w1) + w2), add_assoc (w0 + w1) w2 w2]
      _ = ((w0 + w0) - (w2 + w2)) + ((w0 + w0) + (w2 + w2)) := by
          rw [sub_eq_add_neg w0 w1, add_assoc w0 (-w1) ((w0 + w1) + (w2 + w2)),
              ← add_assoc (-w1) (w0 + w1) (w2 + w2),
              add_comm w0 w1, ← add_assoc (-w1) w1 w0, neg_add_cancel w1, zero_add,
              ← add_assoc w0 w0 (w2 + w2)]
      _ = w0 * 4 := by
          rw [sub_eq_add_neg (w0 + w0) (w2 + w2),
              add_add_add_comm (w0 + w0) (-(w2 + w2)) (w0 + w0) (w2 + w2),
              neg_add_cancel, add_zero, ← m173_four_mul w0, mul_comm 4 w0]
  have h_rec2 : m173_c4_x2 rx1 rx2 = w2 := by
    apply eq_of_mul_right_cancel four_ne_zero
    unfold m173_c4_x2
    rw [add_mul, neg_mul, h_rx1_4, h_rx2_4, hw3, sub_eq_add_neg w2 (-((w0 + w1) + w2)), neg_neg,
        m173_two_mul (w0 - w2), sub_add_sub_comm w0 w2 w0 w2, neg_sub (w0 + w0) (w2 + w2)]
    calc ((w2 + w2) - (w0 + w0)) + ((w0 - w1) + (w2 + ((w0 + w1) + w2)))
      _ = ((w2 + w2) - (w0 + w0)) + ((w0 + w0) + (w2 + w2)) := by
          rw [add_comm w2 ((w0 + w1) + w2), add_assoc (w0 + w1) w2 w2,
              sub_eq_add_neg w0 w1, add_assoc w0 (-w1) ((w0 + w1) + (w2 + w2)),
              ← add_assoc (-w1) (w0 + w1) (w2 + w2),
              add_comm w0 w1, ← add_assoc (-w1) w1 w0, neg_add_cancel w1, zero_add,
              ← add_assoc w0 w0 (w2 + w2)]
      _ = w2 * 4 := by
          rw [sub_eq_add_neg (w2 + w2) (w0 + w0),
              add_comm (w0 + w0) (w2 + w2),
              add_add_add_comm (w2 + w2) (-(w0 + w0)) (w2 + w2) (w0 + w0),
              neg_add_cancel (w0 + w0), add_zero, ← m173_four_mul w2, mul_comm 4 w2]
  have h_rec1 : m173_c4_x1 ry1 rx2 = w1 := by
    apply eq_of_mul_right_cancel four_ne_zero
    unfold m173_c4_x1
    rw [sub_mul, h_ry1_4, h_rx2_4, hw3, sub_eq_add_neg w1 (-((w0 + w1) + w2)), neg_neg,
        sub_eq_add_neg w2 (-((w0 + w1) + w2)), neg_neg]
    have hL : 2 * (w1 + ((w0 + w1) + w2)) = ((w1 + w1) + (w1 + w1)) + ((w0 + w0) + (w2 + w2)) := by
      rw [m173_two_mul, add_add_add_comm w1 ((w0 + w1) + w2) w1 ((w0 + w1) + w2),
          add_add_add_comm (w0 + w1) w2 (w0 + w1) w2,
          add_add_add_comm w0 w1 w0 w1,
          ← add_assoc (w1 + w1) ((w0 + w0) + (w1 + w1)) (w2 + w2),
          add_comm (w0 + w0) (w1 + w1),
          ← add_assoc (w1 + w1) (w1 + w1) (w0 + w0),
          add_assoc ((w1 + w1) + (w1 + w1)) (w0 + w0) (w2 + w2)]
    have hR : (w0 - w1) + (w2 + ((w0 + w1) + w2)) = (w0 + w0) + (w2 + w2) := by
      rw [add_comm w2 ((w0 + w1) + w2), add_assoc (w0 + w1) w2 w2,
          sub_eq_add_neg w0 w1, add_assoc w0 (-w1) ((w0 + w1) + (w2 + w2)),
          ← add_assoc (-w1) (w0 + w1) (w2 + w2),
          add_comm w0 w1, ← add_assoc (-w1) w1 w0, neg_add_cancel w1, zero_add,
          ← add_assoc w0 w0 (w2 + w2)]
    rw [hL, hR, add_sub_cancel, ← m173_four_mul w1, mul_comm 4 w1]
  have h_rec3 : m173_c4_x3 ry1 rx2 = w3 := by
    have h_m_sum : ((m173_c4_x0 rx1 rx2 + m173_c4_x1 ry1 rx2) + m173_c4_x2 rx1 rx2) +
        m173_c4_x3 ry1 rx2 = 0 := by
      unfold m173_c4_x0 m173_c4_x1 m173_c4_x2 m173_c4_x3
      rw [h_pair4, sub_eq_add_neg ry1 rx2, sub_eq_add_neg (-ry1) rx2,
          add_add_add_comm rx1 rx2 (-rx1) rx2, add_neg_cancel rx1, zero_add,
          add_add_add_comm ry1 (-rx2) (-ry1) (-rx2), add_neg_cancel ry1, zero_add,
          ← neg_add rx2 rx2, add_neg_cancel]
    rw [h_rec0, h_rec1, h_rec2] at h_m_sum
    exact (eq_neg_of_add_eq_zero h_m_sum).trans hw3.symm
  have h_sq_tot : ((sq z0 + sq z1) + sq z2) + sq z3 = 2 * ((sq x1 + sq y1) + 2 * sq x2) := by
    rw [h_pair4]
    have hp02 : sq z0 + sq z2 = 2 * (sq x1 + sq x2) := m173_sq_pair_signed x1 x2
    have hp13 : sq z1 + sq z3 = 2 * (sq y1 + sq x2) := by
      dsimp [z1, z3, m173_c4_x1, m173_c4_x3]
      rw [sub_eq_add_neg y1 x2, sub_eq_add_neg (-y1) x2,
          m173_sq_pair_signed y1 (-x2), m173_neg_sq x2]
    rw [hp02, hp13, ← mul_add (2 : F),
        add_add_add_comm (sq x1) (sq x2) (sq y1) (sq x2),
        ← m173_two_mul (sq x2)]
  have h_q4_tot :
      ((m173_fourth z0 + m173_fourth z1) + m173_fourth z2) + m173_fourth z3 =
      2 * ((m173_fourth x1 + m173_fourth y1) + 2 * m173_fourth x2) +
      m173_natF 12 * (sq x2 * (sq x1 + sq y1)) := by
    rw [h_pair4]
    have hq02 : m173_fourth z0 + m173_fourth z2 =
        2 * (m173_fourth x1 + m173_fourth x2) + m173_natF 12 * (sq x2 * sq x1) :=
      m173_fourth_pair_signed x1 x2
    have hq13 : m173_fourth z1 + m173_fourth z3 =
        2 * (m173_fourth y1 + m173_fourth x2) + m173_natF 12 * (sq x2 * sq y1) := by
      dsimp [z1, z3, m173_c4_x1, m173_c4_x3]
      rw [sub_eq_add_neg y1 x2, sub_eq_add_neg (-y1) x2,
          m173_fourth_pair_signed y1 (-x2), m173_neg_fourth x2, m173_neg_sq x2]
    rw [hq02, hq13,
        add_add_add_comm (2 * (m173_fourth x1 + m173_fourth x2))
                         (m173_natF 12 * (sq x2 * sq x1))
                         (2 * (m173_fourth y1 + m173_fourth x2))
                         (m173_natF 12 * (sq x2 * sq y1)),
        ← mul_add (2 : F),
        add_add_add_comm (m173_fourth x1) (m173_fourth x2) (m173_fourth y1) (m173_fourth x2),
        ← m173_two_mul (m173_fourth x2),
        ← mul_add (m173_natF 12), ← mul_add (sq x2)]
  exact ⟨⟨h_zsum, h_fsum⟩, ⟨h_rec0, h_rec1, h_rec2, h_rec3⟩, h_sq_tot, h_q4_tot⟩

/-- Riemannian / zero-Casimir projected `x_1`-mode restoring force `(f(z_0) - f(z_2)) / 2` on `C_4`. -/
def m173_c4_mode_F1 (a b x1 _y1 x2 : F) : F :=
  (m173_odd_cubic a b (m173_c4_x0 x1 x2) - m173_odd_cubic a b (m173_c4_x2 x1 x2)) / 2

/-- Riemannian / zero-Casimir projected `x_2`-mode restoring force
    `((f(z_0) - f(z_1)) + (f(z_2) - f(z_3))) / 4` on `C_4`. -/
def m173_c4_mode_F2 (a b x1 y1 x2 : F) : F :=
  ((m173_odd_cubic a b (m173_c4_x0 x1 x2) - m173_odd_cubic a b (m173_c4_x1 y1 x2)) +
   (m173_odd_cubic a b (m173_c4_x2 x1 x2) - m173_odd_cubic a b (m173_c4_x3 y1 x2))) / 4

/-- **Public Theorem 11 (`m173_c4_quartic_anisotropy_and_angular_momentum_breaking_iff`)**:
    **`N = 4` Quartic Anisotropy & Exact `iff` Shattering of Hidden `SO(2)` Angular Momentum**:
    1. Unlike `N = 3` (`2 ∑ x_k^4 - (∑ x_k^2)^2 = 0`), on `C_4` the quartic isotropy defect equals
       `4 ∑ z_k^4 - (∑ z_k^2)^2 = 4 * ((x1^2 - y1^2)^2 + 8 * (x2^2 * (x1^2 + y1^2))) ≥ 0`
       (failing to factor through `(∑ z_k^2)^2`),
    2. On `y_1 = 0`, the `(x_1, x_2)` restoring-force cross-bivector torque obeys the exact factorization
       `2 * (x1 * F_2(x1, 0, x2) - x2 * F_1(x1, 0, x2)) = b * ((x1 * x2) * ((x1 - 2 * x2) * (x1 + 2 * x2)))`,
       and for non-degenerate modes (`x1 ≠ 0`, `x2 ≠ 0`, `x1 - 2 * x2 ≠ 0`, `x1 + 2 * x2 ≠ 0`) is
       strictly non-zero **if and only if `b ≠ 0`**, shattering `SO(2)` angular-momentum conservation. -/
theorem m173_c4_quartic_anisotropy_and_angular_momentum_breaking_iff
    (a b x1 y1 x2 : F) :
    let z0 := m173_c4_x0 x1 x2
    let z1 := m173_c4_x1 y1 x2
    let z2 := m173_c4_x2 x1 x2
    let z3 := m173_c4_x3 y1 x2
    let sum2 := ((sq z0 + sq z1) + sq z2) + sq z3
    let sum4 := ((m173_fourth z0 + m173_fourth z1) + m173_fourth z2) + m173_fourth z3
    let defect := 4 * (sq (sq x1 - sq y1) + m173_natF 8 * (sq x2 * (sq x1 + sq y1)))
    (4 * sum4 - sq sum2 = defect ∧ (0 : F) ≤ defect) ∧
    (2 * (x1 * m173_c4_mode_F2 a b x1 0 x2 - x2 * m173_c4_mode_F1 a b x1 0 x2) =
      b * ((x1 * x2) * ((x1 - 2 * x2) * (x1 + 2 * x2)))) ∧
    ((x1 ≠ 0 ∧ x2 ≠ 0 ∧ x1 - 2 * x2 ≠ 0 ∧ x1 + 2 * x2 ≠ 0) →
      ((x1 * m173_c4_mode_F2 a b x1 0 x2 - x2 * m173_c4_mode_F1 a b x1 0 x2 ≠ 0) ↔ b ≠ 0)) := by
  intro z0 z1 z2 z3 sum2 sum4 defect
  have h_decomp := m173_c4_dihedral_zero_casimir_mode_decomposition x1 y1 x2 0 0 0 0 (by
    rw [add_zero, add_zero, add_zero])
  have h_s2 : sum2 = 2 * ((sq x1 + sq y1) + 2 * sq x2) := h_decomp.2.2.1
  have h_s4 : sum4 =
      2 * ((m173_fourth x1 + m173_fourth y1) + 2 * m173_fourth x2) +
      m173_natF 12 * (sq x2 * (sq x1 + sq y1)) := h_decomp.2.2.2
  have h22 : (2 : F) * 2 = 4 := by
    rw [← m173_natF_two, ← m173_natF_four, ← m173_natF_mul 2 2]
  have h_defect_nn : (0 : F) ≤ defect := by
    dsimp [defect]
    exact mul_nonneg (le_of_lt four_pos)
      (add_nonneg (sq_nonneg (sq x1 - sq y1))
        (mul_nonneg (le_of_lt (m173_natF_pos 7))
          (mul_nonneg (sq_nonneg x2) (add_nonneg (sq_nonneg x1) (sq_nonneg y1)))))
  have h_aniso : 4 * sum4 - sq sum2 = defect := by
    dsimp [defect]
    rw [h_s2, h_s4]
    let A := sq x1 + sq y1
    let B := sq x2
    have h_sq_sum2 : sq (2 * (A + 2 * B)) =
        4 * ((sq A + 4 * m173_fourth x2) + 4 * (B * A)) := by
      unfold sq m173_fourth
      have h_inner : (A + 2 * B) * (A + 2 * B) =
          (A * A + 4 * ((x2 * x2) * (x2 * x2))) + 4 * (B * A) := by
        have h1 := m173_sq_add A (2 * B)
        unfold sq at h1
        rw [h1]
        have h_b2 : (2 * B) * (2 * B) = 4 * ((x2 * x2) * (x2 * x2)) := by
          rw [mul_mul_mul_comm 2 B 2 B, h22]
          rfl
        have h_ab : 2 * (A * (2 * B)) = 4 * (B * A) := by
          rw [mul_comm A (2 * B), mul_assoc (2 : F) B A, ← mul_assoc (2 : F) 2 (B * A), h22]
        rw [h_b2, h_ab]
      calc (2 * (A + 2 * B)) * (2 * (A + 2 * B))
        _ = (2 * 2) * ((A + 2 * B) * (A + 2 * B)) := mul_mul_mul_comm 2 _ 2 _
        _ = 4 * ((A * A + 4 * ((x2 * x2) * (x2 * x2))) + 4 * (B * A)) := by rw [h22, h_inner]
    have h_4s4 : 4 * (2 * ((m173_fourth x1 + m173_fourth y1) + 2 * m173_fourth x2) +
        m173_natF 12 * (B * A)) =
        4 * ((2 * (m173_fourth x1 + m173_fourth y1) + 4 * m173_fourth x2) +
             m173_natF 12 * (B * A)) := by
      rw [mul_add (2 : F) (m173_fourth x1 + m173_fourth y1) (2 * m173_fourth x2),
          ← mul_assoc (2 : F) 2 (m173_fourth x2), h22]
    change 4 * (2 * ((m173_fourth x1 + m173_fourth y1) + 2 * m173_fourth x2) +
                m173_natF 12 * (B * A)) - sq (2 * (A + 2 * B)) =
           4 * (sq (sq x1 - sq y1) + m173_natF 8 * (B * A))
    rw [h_4s4, h_sq_sum2, ← mul_sub (4 : F)]
    apply congrArg (fun z => (4 : F) * z)
    have h_diff_A : 2 * (m173_fourth x1 + m173_fourth y1) - sq A = sq (sq x1 - sq y1) := by
      dsimp [A]
      unfold m173_fourth
      rw [← m173_sq_pair_sum (sq x1) (sq y1),
          add_comm (sq (sq x1 + sq y1)) (sq (sq x1 - sq y1)), add_sub_cancel]
    have h_12_4 : m173_natF 12 * (B * A) - 4 * (B * A) = m173_natF 8 * (B * A) := by
      rw [← sub_mul (m173_natF 12) 4 (B * A), ← m173_natF_four, m173_natF_sub 8 4]
    rw [← sub_add_sub_comm (2 * (m173_fourth x1 + m173_fourth y1) + 4 * m173_fourth x2)
                           (sq A + 4 * m173_fourth x2)
                           (m173_natF 12 * (B * A)) (4 * (B * A)),
        ← sub_add_sub_comm (2 * (m173_fourth x1 + m173_fourth y1)) (sq A)
                           (4 * m173_fourth x2) (4 * m173_fourth x2),
        sub_self, add_zero, h_diff_A, h_12_4]
  have h_F1_eval :
      m173_c4_mode_F1 a b x1 0 x2 = a * x1 + b * (m173_cube x1 + 3 * (x1 * sq x2)) := by
    unfold m173_c4_mode_F1 m173_odd_cubic m173_c4_x0 m173_c4_x2
    have h_lin : a * (x1 + x2) - a * ((-x1) + x2) = 2 * (a * x1) := by
      rw [← mul_sub a (x1 + x2) ((-x1) + x2),
          sub_eq_add_neg (x1 + x2) ((-x1) + x2), neg_add, neg_neg,
          add_add_add_comm x1 x2 x1 (-x2), add_neg_cancel x2, add_zero,
          ← m173_two_mul x1, ← mul_assoc a 2 x1, mul_comm a 2, mul_assoc 2 a x1]
    have h_cub : b * m173_cube (x1 + x2) - b * m173_cube ((-x1) + x2) =
        2 * (b * (m173_cube x1 + 3 * (x1 * sq x2))) := by
      rw [← mul_sub b, m173_cube_pair_signed_diff x1 x2,
          ← mul_assoc b 2 _, mul_comm b 2, mul_assoc 2 b _]
    rw [← sub_add_sub_comm (a * (x1 + x2)) (a * ((-x1) + x2))
                           (b * m173_cube (x1 + x2)) (b * m173_cube ((-x1) + x2)),
        h_lin, h_cub, ← mul_add (2 : F), mul_comm (2 : F) _,
        mul_div_cancel_right _ two_ne_zero]
  have h_F2_eval :
      2 * m173_c4_mode_F2 a b x1 0 x2 =
      2 * (a * x2) + b * (2 * m173_cube x2 + 3 * (x2 * sq x1)) := by
    apply eq_of_mul_right_cancel two_ne_zero
    unfold m173_c4_mode_F2
    have h_mul4 : ∀ w : F, (2 * (w / 4)) * 2 = w := by
      intro w
      rw [mul_comm (2 : F) (w / 4), mul_assoc (w / 4) 2 2, h22, div_mul_cancel w four_ne_zero]
    rw [h_mul4]
    have h_z10 : m173_c4_x1 0 x2 = -x2 := by
      unfold m173_c4_x1
      rw [sub_eq_add_neg, zero_add]
    have h_z30 : m173_c4_x3 0 x2 = -x2 := by
      unfold m173_c4_x3
      rw [neg_zero, sub_eq_add_neg, zero_add]
    have h_odd_neg : m173_odd_cubic a b (-x2) = -(m173_odd_cubic a b x2) := by
      unfold m173_odd_cubic
      rw [mul_neg, m173_neg_cube, mul_neg, ← neg_add]
    rw [h_z10, h_z30, h_odd_neg,
        sub_eq_add_neg (m173_odd_cubic a b (m173_c4_x0 x1 x2)) (-(m173_odd_cubic a b x2)), neg_neg,
        sub_eq_add_neg (m173_odd_cubic a b (m173_c4_x2 x1 x2)) (-(m173_odd_cubic a b x2)), neg_neg,
        add_add_add_comm (m173_odd_cubic a b (m173_c4_x0 x1 x2)) (m173_odd_cubic a b x2)
                         (m173_odd_cubic a b (m173_c4_x2 x1 x2)) (m173_odd_cubic a b x2)]
    unfold m173_odd_cubic m173_c4_x0 m173_c4_x2
    have h_pair_f :
        (a * (x1 + x2) + b * m173_cube (x1 + x2)) +
        (a * ((-x1) + x2) + b * m173_cube ((-x1) + x2)) =
        a * (2 * x2) + b * (2 * m173_cube x2 + m173_natF 6 * (x2 * sq x1)) := by
      rw [add_add_add_comm (a * (x1 + x2)) (b * m173_cube (x1 + x2))
                           (a * ((-x1) + x2)) (b * m173_cube ((-x1) + x2)),
          ← mul_add a, ← mul_add b, m173_cube_pair_signed_sum x1 x2,
          add_add_add_comm x1 x2 (-x1) x2, add_neg_cancel x1, zero_add, ← m173_two_mul x2]
    have h_rest_f :
        (a * x2 + b * m173_cube x2) + (a * x2 + b * m173_cube x2) =
        a * (2 * x2) + b * (2 * m173_cube x2) := by
      rw [add_add_add_comm, ← mul_add a, ← mul_add b, ← m173_two_mul x2,
          ← m173_two_mul (m173_cube x2)]
    rw [h_pair_f, h_rest_f,
        add_add_add_comm (a * (2 * x2)) (b * (2 * m173_cube x2 + m173_natF 6 * (x2 * sq x1)))
                         (a * (2 * x2)) (b * (2 * m173_cube x2))]
    have h_lin4 : a * (2 * x2) + a * (2 * x2) = (2 * (a * x2)) * 2 := by
      rw [← m173_two_mul (a * (2 * x2)), ← mul_assoc a 2 x2, mul_comm a 2, mul_assoc 2 a x2,
          mul_comm (2 : F) (2 * (a * x2))]
    have h_cub4 :
        b * (2 * m173_cube x2 + m173_natF 6 * (x2 * sq x1)) + b * (2 * m173_cube x2) =
        (b * (2 * m173_cube x2 + 3 * (x2 * sq x1))) * 2 := by
      rw [← mul_add b, add_comm (2 * m173_cube x2) (m173_natF 6 * (x2 * sq x1)),
          add_assoc (m173_natF 6 * (x2 * sq x1)) (2 * m173_cube x2) (2 * m173_cube x2),
          add_comm (m173_natF 6 * (x2 * sq x1)) _,
          m173_six_eq, mul_assoc (2 : F) 3 (x2 * sq x1),
          ← m173_two_mul (2 * m173_cube x2),
          ← mul_add (2 : F) (2 * m173_cube x2) (3 * (x2 * sq x1)),
          mul_comm (2 : F) (2 * m173_cube x2 + 3 * (x2 * sq x1)),
          ← mul_assoc b _ 2]
    rw [h_lin4, h_cub4, ← add_mul]
  have h_torque :
      2 * (x1 * m173_c4_mode_F2 a b x1 0 x2 - x2 * m173_c4_mode_F1 a b x1 0 x2) =
      b * ((x1 * x2) * ((x1 - 2 * x2) * (x1 + 2 * x2))) := by
    rw [mul_sub (2 : F),
        ← mul_assoc (2 : F) x1 _, mul_comm (2 : F) x1, mul_assoc x1 2 _,
        h_F2_eval, h_F1_eval,
        mul_add x1 (2 * (a * x2)) _,
        mul_add x2 (a * x1) _, mul_add (2 : F) (x2 * (a * x1)) _]
    have h_lin_cancel : x1 * (2 * (a * x2)) = 2 * (x2 * (a * x1)) := by
      calc x1 * (2 * (a * x2))
        _ = 2 * (x1 * (a * x2)) := by
            rw [← mul_assoc x1 2 (a * x2), mul_comm x1 2, mul_assoc 2 x1 (a * x2)]
        _ = 2 * (x2 * (a * x1)) := by
            rw [← mul_assoc x1 a x2, mul_comm (x1 * a) x2, mul_comm x1 a]
    rw [h_lin_cancel,
        sub_eq_add_neg (2 * (x2 * (a * x1)) + _) (2 * (x2 * (a * x1)) + _),
        neg_add,
        add_add_add_comm (2 * (x2 * (a * x1))) (x1 * (b * (2 * m173_cube x2 + 3 * (x2 * sq x1))))
                         (-(2 * (x2 * (a * x1)))) (-(2 * (x2 * (b * (m173_cube x1 + 3 * (x1 * sq x2)))))),
        add_neg_cancel, zero_add, ← sub_eq_add_neg]
    have h_b1 : x1 * (b * (2 * m173_cube x2 + 3 * (x2 * sq x1))) =
        b * ((x1 * x2) * (2 * sq x2 + 3 * sq x1)) := by
      unfold m173_cube sq
      have h_x2 : 2 * ((x2 * x2) * x2) + 3 * (x2 * (x1 * x1)) =
          x2 * (2 * (x2 * x2) + 3 * (x1 * x1)) := by
        rw [mul_add x2, mul_comm (x2 * x2) x2,
            ← mul_assoc 2 x2 (x2 * x2), mul_comm 2 x2, mul_assoc x2 2 (x2 * x2),
            ← mul_assoc 3 x2 (x1 * x1), mul_comm 3 x2, mul_assoc x2 3 (x1 * x1)]
      rw [h_x2, ← mul_assoc x1 b _, mul_comm x1 b, mul_assoc b x1 _, ← mul_assoc x1 x2 _]
    have h_b2 : 2 * (x2 * (b * (m173_cube x1 + 3 * (x1 * sq x2)))) =
        b * ((x1 * x2) * (2 * sq x1 + m173_natF 6 * sq x2)) := by
      unfold m173_cube sq
      have h_x1 : (x1 * x1) * x1 + 3 * (x1 * (x2 * x2)) =
          x1 * ((x1 * x1) + 3 * (x2 * x2)) := by
        rw [mul_add x1, mul_assoc x1 x1 x1,
            ← mul_assoc 3 x1 (x2 * x2), mul_comm 3 x1, mul_assoc x1 3 (x2 * x2)]
      rw [h_x1, ← mul_assoc x2 b _, mul_comm x2 b, mul_assoc b x2 _,
          ← mul_assoc x2 x1 _, mul_comm x2 x1,
          ← mul_assoc (2 : F) b _, mul_comm (2 : F) b, mul_assoc b 2 _,
          mul_comm (2 : F) ((x1 * x2) * _), mul_assoc (x1 * x2) _ 2,
          mul_comm _ (2 : F), mul_add (2 : F) (x1 * x1) _, ← mul_assoc (2 : F) 3 _, ← m173_six_eq]
    rw [h_b1, h_b2, ← mul_sub b, ← mul_sub (x1 * x2)]
    apply congrArg (fun z => b * ((x1 * x2) * z))
    have h_diff4 : (x1 - 2 * x2) * (x1 + 2 * x2) = sq x1 - 4 * sq x2 := by
      rw [m173_diff_sq x1 (2 * x2)]
      unfold sq
      rw [mul_mul_mul_comm 2 x2 2 x2, h22]
    rw [h_diff4, add_comm (2 * sq x2) (3 * sq x1),
        ← sub_add_sub_comm (3 * sq x1) (2 * sq x1) (2 * sq x2) (m173_natF 6 * sq x2)]
    have h_3_2 : 3 * sq x1 - 2 * sq x1 = sq x1 := by
      rw [m173_three_mul (sq x1), m173_two_mul (sq x1), add_comm (sq x1 + sq x1) (sq x1),
          add_sub_cancel]
    have h_2_6 : 2 * sq x2 - m173_natF 6 * sq x2 = -(4 * sq x2) := by
      rw [← neg_sub (m173_natF 6 * sq x2) (2 * sq x2), ← sub_mul,
          ← m173_natF_two, m173_natF_sub 4 2, m173_natF_four]
    rw [h_3_2, h_2_6, ← sub_eq_add_neg]
  refine ⟨⟨h_aniso, h_defect_nn⟩, h_torque, ?_⟩
  intro h_nondeg
  constructor
  · intro h_tnz hb0
    apply h_tnz
    apply eq_of_mul_right_cancel two_ne_zero
    rw [zero_mul, mul_comm _ (2 : F), h_torque, hb0, zero_mul]
  · intro hb_nz h_tz
    have h_prod_nz : b * ((x1 * x2) * ((x1 - 2 * x2) * (x1 + 2 * x2))) ≠ 0 :=
      mul_ne_zero hb_nz (mul_ne_zero (mul_ne_zero h_nondeg.1 h_nondeg.2.1)
        (mul_ne_zero h_nondeg.2.2.1 h_nondeg.2.2.2))
    apply h_prod_nz
    rw [← h_torque, h_tz, mul_zero]

/-! ### Part 5: `N = 4` Coupled Cubic Observable Factorization, `2:1` Half-Period Rectification & Chiral Twin -/

def m173_c4_coupled_f0 (a g2 b z0 _z1 z2 _z3 : F) : F := a * z0 + g2 * z2 + b * m173_cube z0
def m173_c4_coupled_f1 (a g2 b _z0 z1 _z2 z3 : F) : F := a * z1 + g2 * z3 + b * m173_cube z1
def m173_c4_coupled_f2 (a g2 b z0 _z1 z2 _z3 : F) : F := a * z2 + g2 * z0 + b * m173_cube z2
def m173_c4_coupled_f3 (a g2 b _z0 z1 _z2 z3 : F) : F := a * z3 + g2 * z1 + b * m173_cube z3

def m173_c4_observable_sum (a g2 b x1 y1 x2 : F) : F :=
  let z0 := m173_c4_x0 x1 x2
  let z1 := m173_c4_x1 y1 x2
  let z2 := m173_c4_x2 x1 x2
  let z3 := m173_c4_x3 y1 x2
  ((m173_c4_coupled_f0 a g2 b z0 z1 z2 z3 + m173_c4_coupled_f1 a g2 b z0 z1 z2 z3) +
   m173_c4_coupled_f2 a g2 b z0 z1 z2 z3) +
  m173_c4_coupled_f3 a g2 b z0 z1 z2 z3

def m173_c4_obs_2mode (b x1 x2 : F) : F :=
  (m173_natF 6 * b) * (x2 * sq x1)

def m173_c4_potential_2mode (a g2 b x1 x2 : F) : F :=
  ((a - g2) * sq x1 + 2 * (a + g2) * sq x2) +
  b * ((m173_fourth x1 / 2 + 3 * (sq x1 * sq x2)) + m173_fourth x2)

def m173_c4_hamiltonian_2mode (C a g2 b x1 x2 p1 p2 : F) : F :=
  (sq p1 + sq p2) / (2 * C) + m173_c4_potential_2mode a g2 b x1 x2

/-- **Public Theorem 12 (`m173_c4_coupled_cubic_observable_factorization`)**:
    **Exact Zero-Casimir Observable Factorization on `C_4`**:
    For the general `D_4`-symmetric odd cubic law `f_k(z) = a z_k + g_2 z_{(k+2) mod 4} + b z_k^3`
    (covering both `g_2 = 0` uncoupled and `g_2 ≠ 0` opposite-coupled rings):
    1. On the zero-Casimir subspace `z = z(x1, y1, x2)`,
       `∑_{k=0}^3 f_k(z) = (6 * b) * (x2 * (x1^2 - y1^2))` (independent of `a` and `g_2`!),
    2. On the mirror-invariant submanifold `y_1 = 0`, `∑_{k=0}^3 f_k(z) = (6 * b) * (x2 * x1^2)`,
    3. At any quarter-period zero-crossing state `(x1 = 0, y1 = 0, x2)` (even for `x2 ≠ 0`),
       BOTH initial sums vanish identically: `∑_{k=0}^3 z_k = 0` AND `∑_{k=0}^3 f_k(z) = 0`. -/
theorem m173_c4_coupled_cubic_observable_factorization
    (a g2 b x1 y1 x2 : F) :
    (m173_c4_observable_sum a g2 b x1 y1 x2 = (m173_natF 6 * b) * (x2 * (sq x1 - sq y1))) ∧
    (m173_c4_observable_sum a g2 b x1 0 x2 = m173_c4_obs_2mode b x1 x2) ∧
    ((((m173_c4_x0 0 x2 + m173_c4_x1 0 x2) + m173_c4_x2 0 x2) + m173_c4_x3 0 x2 = 0) ∧
     m173_c4_observable_sum a g2 b 0 0 x2 = 0) := by
  have h_pair4 : ∀ p q r s : F, ((p + q) + r) + s = (p + r) + (q + s) := by
    intro p q r s
    rw [add_assoc (p + q) r s, add_assoc p q (r + s), ← add_assoc q r s,
        add_comm q r, add_assoc r q s, ← add_assoc p r (q + s)]
  have h_fac : ∀ u1 v1 u2 : F,
      m173_c4_observable_sum a g2 b u1 v1 u2 = (m173_natF 6 * b) * (u2 * (sq u1 - sq v1)) := by
    intro u1 v1 u2
    unfold m173_c4_observable_sum m173_c4_coupled_f0 m173_c4_coupled_f1
           m173_c4_coupled_f2 m173_c4_coupled_f3
    let z0 := m173_c4_x0 u1 u2
    let z1 := m173_c4_x1 v1 u2
    let z2 := m173_c4_x2 u1 u2
    let z3 := m173_c4_x3 v1 u2
    have h_zsum : ((z0 + z1) + z2) + z3 = 0 :=
      (m173_c4_dihedral_zero_casimir_mode_decomposition u1 v1 u2 0 0 0 0 (by
        rw [add_zero, add_zero, add_zero])).1.1
    rw [h_pair4]
    have hc02 : m173_cube z0 + m173_cube z2 = 2 * m173_cube u2 + m173_natF 6 * (u2 * sq u1) :=
      m173_cube_pair_signed_sum u1 u2
    have h02 : (a * z0 + g2 * z2 + b * m173_cube z0) + (a * z2 + g2 * z0 + b * m173_cube z2) =
        (a + g2) * (z0 + z2) + b * (2 * m173_cube u2 + m173_natF 6 * (u2 * sq u1)) := by
      rw [add_add_add_comm (a * z0 + g2 * z2) (b * m173_cube z0)
                           (a * z2 + g2 * z0) (b * m173_cube z2),
          add_add_add_comm (a * z0) (g2 * z2) (a * z2) (g2 * z0),
          ← mul_add a z0 z2, ← mul_add g2 z2 z0, add_comm z2 z0,
          ← add_mul a g2 (z0 + z2), ← mul_add b, hc02]
    have h13 : (a * z1 + g2 * z3 + b * m173_cube z1) + (a * z3 + g2 * z1 + b * m173_cube z3) =
        (a + g2) * (z1 + z3) + b * (-(2 * m173_cube u2) - m173_natF 6 * (u2 * sq v1)) := by
      rw [add_add_add_comm (a * z1 + g2 * z3) (b * m173_cube z1)
                           (a * z3 + g2 * z1) (b * m173_cube z3),
          add_add_add_comm (a * z1) (g2 * z3) (a * z3) (g2 * z1),
          ← mul_add a z1 z3, ← mul_add g2 z3 z1, add_comm z3 z1,
          ← add_mul a g2 (z1 + z3), ← mul_add b]
      have hc13 : m173_cube z1 + m173_cube z3 =
          -(2 * m173_cube u2) - m173_natF 6 * (u2 * sq v1) := by
        dsimp [z1, z3, m173_c4_x1, m173_c4_x3]
        rw [sub_eq_add_neg v1 u2, sub_eq_add_neg (-v1) u2,
            m173_cube_pair_signed_sum v1 (-u2),
            m173_neg_cube u2, mul_neg (2 : F), neg_mul u2 (sq v1),
            mul_neg (m173_natF 6), ← sub_eq_add_neg]
      rw [hc13]
    rw [h02, h13,
        add_add_add_comm ((a + g2) * (z0 + z2)) _ ((a + g2) * (z1 + z3)) _,
        ← mul_add (a + g2) (z0 + z2) (z1 + z3), ← h_pair4 z0 z1 z2 z3, h_zsum,
        mul_zero, zero_add, ← mul_add b,
        sub_eq_add_neg (-(2 * m173_cube u2)) (m173_natF 6 * (u2 * sq v1)),
        add_add_add_comm (2 * m173_cube u2) (m173_natF 6 * (u2 * sq u1))
                         (-(2 * m173_cube u2)) (-(m173_natF 6 * (u2 * sq v1))),
        add_neg_cancel, zero_add, ← sub_eq_add_neg,
        ← mul_sub (m173_natF 6), ← mul_sub u2,
        ← mul_assoc b (m173_natF 6) _, mul_comm b (m173_natF 6)]
  have h_y0 : m173_c4_observable_sum a g2 b x1 0 x2 = m173_c4_obs_2mode b x1 x2 := by
    rw [h_fac x1 0 x2, m173_sq_zero, sub_zero]
    rfl
  have h_init_z : ((m173_c4_x0 0 x2 + m173_c4_x1 0 x2) + m173_c4_x2 0 x2) + m173_c4_x3 0 x2 = 0 :=
    (m173_c4_dihedral_zero_casimir_mode_decomposition 0 0 x2 0 0 0 0 (by
      rw [add_zero, add_zero, add_zero])).1.1
  have h_init_obs : m173_c4_observable_sum a g2 b 0 0 x2 = 0 := by
    rw [h_fac 0 0 x2, sub_self, mul_zero, mul_zero]
  exact ⟨h_fac x1 y1 x2, h_y0, h_init_z, h_init_obs⟩

/-- **Public Theorem 13 (`m173_c4_two_to_one_half_period_rectification_and_strict_dc_positivity`)**:
    **`2:1` Half-Period Rectification Invariance & Strict Cycle-Summed DC Positivity on `C_4`**:
    Under the `2:1` half-period involution `S : (x1, x2, p1, p2) ↦ (-x1, +x2, -p1, +p2)` on `y_1 = 0`:
    1. `H_4(-x1, x2, -p1, p2) = H_4(x1, x2, p1, p2)` (Hamiltonian symmetry),
    2. `finSum 4 (m173_c4_mode_vec (-x1) 0 x2) = 0` (zero-Casimir invariance),
    3. `I_obs(-x1, x2) = +I_obs(x1, x2)` (even rectification, preventing half-period cancellation!),
    4. Over any `2M`-sample symmetric `2:1` orbit (`second_half = S(first_half)`), the full-cycle
       observable sum equals `2 * ∑_{m < M} I_obs(x1(m), x2(m))`, which is **strictly positive (`> 0`)**
       whenever `b > 0`, `x2(m) ≥ 0` on the half-orbit, and some active sample `m0` has `x1(m0) ≠ 0`
       and `x2(m0) > 0`. -/
theorem m173_c4_two_to_one_half_period_rectification_and_strict_dc_positivity
    (C a g2 b x1 x2 p1 p2 : F)
    (M : Nat) (x1_half x2_half : Fin M → F)
    (hb_pos : (0 : F) < b)
    (hx2_nonneg : ∀ m : Fin M, (0 : F) ≤ x2_half m)
    (m0 : Fin M) (hx1_m0 : x1_half m0 ≠ 0) (hx2_m0 : (0 : F) < x2_half m0) :
    m173_c4_hamiltonian_2mode C a g2 b (-x1) x2 (-p1) p2 =
      m173_c4_hamiltonian_2mode C a g2 b x1 x2 p1 p2 ∧
    finSum 4 (m173_c4_mode_vec (-x1) 0 x2) = 0 ∧
    m173_c4_observable_sum a g2 b (-x1) 0 x2 = m173_c4_observable_sum a g2 b x1 0 x2 ∧
    (finSum M (fun m => m173_c4_observable_sum a g2 b (x1_half m) 0 (x2_half m)) +
     finSum M (fun m => m173_c4_observable_sum a g2 b (-(x1_half m)) 0 (x2_half m)) =
     2 * finSum M (fun m => m173_c4_observable_sum a g2 b (x1_half m) 0 (x2_half m))) ∧
    (0 : F) < 2 * finSum M (fun m => m173_c4_observable_sum a g2 b (x1_half m) 0 (x2_half m)) := by
  have h_H : m173_c4_hamiltonian_2mode C a g2 b (-x1) x2 (-p1) p2 =
      m173_c4_hamiltonian_2mode C a g2 b x1 x2 p1 p2 := by
    unfold m173_c4_hamiltonian_2mode m173_c4_potential_2mode
    rw [m173_neg_sq p1, m173_neg_sq x1, m173_neg_fourth x1]
  have h_cas : finSum 4 (m173_c4_mode_vec (-x1) 0 x2) = 0 :=
    (m173_c4_dihedral_zero_casimir_mode_decomposition (-x1) 0 x2 0 0 0 0 (by
      rw [add_zero, add_zero, add_zero])).1.2
  have h_even_pt : ∀ u1 u2 : F,
      m173_c4_observable_sum a g2 b (-u1) 0 u2 = m173_c4_observable_sum a g2 b u1 0 u2 := by
    intro u1 u2
    rw [(m173_c4_coupled_cubic_observable_factorization a g2 b (-u1) 0 u2).2.1,
        (m173_c4_coupled_cubic_observable_factorization a g2 b u1 0 u2).2.1]
    unfold m173_c4_obs_2mode
    rw [m173_neg_sq u1]
  have h_double :
      finSum M (fun m => m173_c4_observable_sum a g2 b (x1_half m) 0 (x2_half m)) +
      finSum M (fun m => m173_c4_observable_sum a g2 b (-(x1_half m)) 0 (x2_half m)) =
      2 * finSum M (fun m => m173_c4_observable_sum a g2 b (x1_half m) 0 (x2_half m)) := by
    rw [finSum_congr (fun m => h_even_pt (x1_half m) (x2_half m)), ← m173_two_mul]
  have h6b_pos : (0 : F) < m173_natF 6 * b :=
    OrderedField.mul_pos (m173_natF_pos 5) hb_pos
  have h_term_nn : ∀ m : Fin M,
      (0 : F) ≤ m173_c4_observable_sum a g2 b (x1_half m) 0 (x2_half m) := by
    intro m
    rw [(m173_c4_coupled_cubic_observable_factorization a g2 b (x1_half m) 0 (x2_half m)).2.1]
    unfold m173_c4_obs_2mode
    exact mul_nonneg (le_of_lt h6b_pos)
      (mul_nonneg (hx2_nonneg m) (sq_nonneg (x1_half m)))
  have h_term_pos :
      (0 : F) < m173_c4_observable_sum a g2 b (x1_half m0) 0 (x2_half m0) := by
    rw [(m173_c4_coupled_cubic_observable_factorization a g2 b (x1_half m0) 0 (x2_half m0)).2.1]
    unfold m173_c4_obs_2mode
    exact OrderedField.mul_pos h6b_pos
      (OrderedField.mul_pos hx2_m0 (sq_pos_of_ne_zero hx1_m0))
  have h_sum_pos :
      (0 : F) < finSum M (fun m => m173_c4_observable_sum a g2 b (x1_half m) 0 (x2_half m)) :=
    finSum_pos_of_pos_at M _ h_term_nn m0 h_term_pos
  exact ⟨h_H, h_cas, h_even_pt x1 x2, h_double, OrderedField.mul_pos two_pos h_sum_pos⟩

/-- Full 4-node conjugate capacitor-charge / dual-momentum mode embedding on `y_1 = 0, ẏ_1 = 0`:
    `q(p1, p2) = ((p1 + p2)/2, -(p1 + p2)/2, (-p1 + p2)/2, (p1 - p2)/2)`. -/
def m173_c4_q_vec (p1 p2 : F) (k : Fin 4) : F :=
  match k.val with
  | 0 => (p1 + p2) / 2
  | 1 => (-(p1 + p2)) / 2
  | 2 => ((-p1) + p2) / 2
  | _ => (p1 - p2) / 2

private theorem m173_c4_q_vec_sum_zero (p1 p2 : F) :
    finSum 4 (m173_c4_q_vec p1 p2) = 0 := by
  apply eq_of_mul_right_cancel two_ne_zero
  rw [zero_mul, m173_finSum4_expand]
  unfold m173_c4_q_vec
  show ((((p1 + p2) / 2 + (-(p1 + p2)) / 2) + ((-p1) + p2) / 2) + (p1 - p2) / 2) * 2 = 0
  rw [add_mul, add_mul, add_mul,
      div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero,
      div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero,
      add_neg_cancel (p1 + p2), zero_add, sub_eq_add_neg p1 p2,
      add_add_add_comm (-p1) p2 p1 (-p2), neg_add_cancel p1, add_neg_cancel p2, add_zero]

/-- **Public Theorem 14 (`m173_c4_chiral_twin_isoenergetic_opposite_dc`)**:
    **Iso-Energetic Chiral Twin Sign-Reversal Theorem on `C_4`**:
    Under chiral inversion `C_twin : (x1, x2, p1, p2) ↦ (x1, -x2, p1, -p2)`:
    1. Total Hamiltonian energy is **100% identical**: `H_4(x1, -x2, p1, -p2) = H_4(x1, x2, p1, p2)`,
    2. Both 4-branch state Casimir `∑ z_k = 0` and 4-node momentum/charge Casimir `∑ q_k = 0` hold,
    3. At `x1 = 0`, the initial observable of the chiral twin still vanishes (`I_obs(0, -x2) = 0`),
    4. Pointwise and over any `M`-sample trajectory, the observable flips sign identically:
       `I_obs(x1, -x2) = -I_obs(x1, x2)` and `∑_{m < M} I_obs(x1_m, -x2_m) = -∑_{m < M} I_obs(x1_m, x2_m)`. -/
theorem m173_c4_chiral_twin_isoenergetic_opposite_dc
    (C a g2 b x1 x2 p1 p2 : F)
    (M : Nat) (x1_seq x2_seq : Fin M → F) :
    m173_c4_hamiltonian_2mode C a g2 b x1 (-x2) p1 (-p2) =
      m173_c4_hamiltonian_2mode C a g2 b x1 x2 p1 p2 ∧
    (finSum 4 (m173_c4_mode_vec x1 0 (-x2)) = 0 ∧
     finSum 4 (m173_c4_q_vec p1 (-p2)) = 0) ∧
    m173_c4_observable_sum a g2 b 0 0 (-x2) = 0 ∧
    m173_c4_observable_sum a g2 b x1 0 (-x2) = -(m173_c4_observable_sum a g2 b x1 0 x2) ∧
    finSum M (fun m => m173_c4_observable_sum a g2 b (x1_seq m) 0 (-(x2_seq m))) =
      -(finSum M (fun m => m173_c4_observable_sum a g2 b (x1_seq m) 0 (x2_seq m))) := by
  have h_H : m173_c4_hamiltonian_2mode C a g2 b x1 (-x2) p1 (-p2) =
      m173_c4_hamiltonian_2mode C a g2 b x1 x2 p1 p2 := by
    unfold m173_c4_hamiltonian_2mode m173_c4_potential_2mode
    rw [m173_neg_sq p2, m173_neg_sq x2, m173_neg_fourth x2]
  have h_cas_z : finSum 4 (m173_c4_mode_vec x1 0 (-x2)) = 0 :=
    (m173_c4_dihedral_zero_casimir_mode_decomposition x1 0 (-x2) 0 0 0 0 (by
      rw [add_zero, add_zero, add_zero])).1.2
  have h_cas_q : finSum 4 (m173_c4_q_vec p1 (-p2)) = 0 := m173_c4_q_vec_sum_zero p1 (-p2)
  have h_init0 : m173_c4_observable_sum a g2 b 0 0 (-x2) = 0 :=
    (m173_c4_coupled_cubic_observable_factorization a g2 b 0 0 (-x2)).2.2.2
  have h_pt : ∀ u1 u2 : F,
      m173_c4_observable_sum a g2 b u1 0 (-u2) = -(m173_c4_observable_sum a g2 b u1 0 u2) := by
    intro u1 u2
    rw [(m173_c4_coupled_cubic_observable_factorization a g2 b u1 0 (-u2)).2.1,
        (m173_c4_coupled_cubic_observable_factorization a g2 b u1 0 u2).2.1]
    unfold m173_c4_obs_2mode
    rw [neg_mul u2 (sq u1), mul_neg (m173_natF 6 * b) (u2 * sq u1)]
  have h_seq :
      finSum M (fun m => m173_c4_observable_sum a g2 b (x1_seq m) 0 (-(x2_seq m))) =
      -(finSum M (fun m => m173_c4_observable_sum a g2 b (x1_seq m) 0 (x2_seq m))) := by
    rw [finSum_congr (fun m => h_pt (x1_seq m) (x2_seq m)), finSum_neg]
  exact ⟨h_H, ⟨h_cas_z, h_cas_q⟩, h_init0, h_pt x1 x2, h_seq⟩

/-! ### Part 6: Exact Itoh-Abe Discrete-Gradient Dynamics & Self-Dual Rational Master Witness -/

/-- Branch-wise 1D Itoh-Abe difference-quotient constitutive current/voltage for `u^(0) → u^(1)`
    paired with opposite branch `w^(0) → w^(1)`:
    `f̄(u0, u1, w0, w1) = a * ((u0 + u1)/2) + g2 * ((w0 + w1)/2) + b * ((u0^2 + u1^2)/2) * ((u0 + u1)/2)`. -/
def m173_c4_branch_fbar (a g2 b u0 u1 w0 w1 : F) : F :=
  (a * ((u0 + u1) / 2) + g2 * ((w0 + w1) / 2)) +
  b * (((sq u0 + sq u1) / 2) * ((u0 + u1) / 2))

def m173_c4_fbar_vec (a g2 b x1_0 x2_0 x1_1 x2_1 : F) (e : Fin 4) : F :=
  let z0_0 := x1_0 + x2_0
  let z1_0 := -x2_0
  let z2_0 := (-x1_0) + x2_0
  let z0_1 := x1_1 + x2_1
  let z1_1 := -x2_1
  let z2_1 := (-x1_1) + x2_1
  match e.val with
  | 0 => m173_c4_branch_fbar a g2 b z0_0 z0_1 z2_0 z2_1
  | 1 => m173_c4_branch_fbar a g2 b z1_0 z1_1 z1_0 z1_1
  | 2 => m173_c4_branch_fbar a g2 b z2_0 z2_1 z0_0 z0_1
  | _ => m173_c4_branch_fbar a g2 b z1_0 z1_1 z1_0 z1_1

def m173_c4_itoh_abe_G1 (a g2 b x1_0 x2_0 x1_1 x2_1 : F) : F :=
  m173_c4_fbar_vec a g2 b x1_0 x2_0 x1_1 x2_1 m173_fin4_0 -
  m173_c4_fbar_vec a g2 b x1_0 x2_0 x1_1 x2_1 m173_fin4_2

def m173_c4_itoh_abe_G2 (a g2 b x1_0 x2_0 x1_1 x2_1 : F) : F :=
  (m173_c4_fbar_vec a g2 b x1_0 x2_0 x1_1 x2_1 m173_fin4_0 +
   m173_c4_fbar_vec a g2 b x1_0 x2_0 x1_1 x2_1 m173_fin4_2) -
  2 * m173_c4_fbar_vec a g2 b x1_0 x2_0 x1_1 x2_1 m173_fin4_1

def m173_c4_itoh_abe_step_obs (a g2 b x1_0 x2_0 x1_1 x2_1 : F) : F :=
  finSum 4 (m173_c4_fbar_vec a g2 b x1_0 x2_0 x1_1 x2_1)

def m173_c4_xi_vec (C p1 p2 : F) (e : Fin 4) : F :=
  coboundary m173_c4_ring_graph (fun k => m173_c4_q_vec p1 p2 k / C) e

/-- Exact Itoh-Abe Discrete-Gradient step predicate on the `D_4` 2-mode Hamiltonian `H_4`. -/
structure m173_c4_itoh_abe_step
    (C a g2 b dt x1_0 x2_0 p1_0 p2_0 x1_1 x2_1 p1_1 p2_1 : F) : Prop where
  kin_x1 : x1_1 - x1_0 = dt * ((p1_1 + p1_0) / (2 * C))
  kin_x2 : x2_1 - x2_0 = dt * ((p2_1 + p2_0) / (2 * C))
  dyn_p1 : p1_1 - p1_0 = -(dt * m173_c4_itoh_abe_G1 a g2 b x1_0 x2_0 x1_1 x2_1)
  dyn_p2 : p2_1 - p2_0 = -(dt * m173_c4_itoh_abe_G2 a g2 b x1_0 x2_0 x1_1 x2_1)

def m173_c4_ang_mom (x1 x2 p1 p2 : F) : F := x1 * p2 - x2 * p1

private theorem m173_fourth_diff_1d (u1 u0 : F) :
    (b : F) →
    (b * m173_fourth u1) / 4 - (b * m173_fourth u0) / 4 =
      (b * (((sq u0 + sq u1) / 2) * ((u0 + u1) / 2))) * (u1 - u0) := by
  intro b
  have h22 : (2 : F) * 2 = 4 := by
    rw [← m173_natF_two, ← m173_natF_four, ← m173_natF_mul 2 2]
  apply eq_of_mul_right_cancel four_ne_zero
  rw [sub_mul, div_mul_cancel _ four_ne_zero, div_mul_cancel _ four_ne_zero, ← mul_sub b]
  unfold m173_fourth
  rw [← m173_diff_sq (sq u1) (sq u0), ← m173_diff_sq u1 u0,
      add_comm (sq u1) (sq u0), add_comm u1 u0]
  calc b * (((u1 - u0) * (u0 + u1)) * (sq u0 + sq u1))
    _ = (b * (((sq u0 + sq u1) / 2) * ((u0 + u1) / 2)) * (u1 - u0)) * (2 * 2) := by
        have h_r :
            (((sq u0 + sq u1) / 2) * ((u0 + u1) / 2)) * (2 * 2) =
            (sq u0 + sq u1) * (u0 + u1) := by
          rw [mul_mul_mul_comm ((sq u0 + sq u1) / 2) ((u0 + u1) / 2) 2 2,
              div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero]
        rw [mul_assoc (b * _) (u1 - u0) (2 * 2), mul_comm (u1 - u0) (2 * 2),
            ← mul_assoc (b * _) (2 * 2) (u1 - u0),
            mul_assoc b _ (2 * 2), h_r, mul_assoc b _ (u1 - u0),
            mul_comm ((sq u0 + sq u1) * (u0 + u1)) (u1 - u0),
            mul_comm (sq u0 + sq u1) (u0 + u1), mul_assoc (u1 - u0) (u0 + u1) (sq u0 + sq u1)]
    _ = ((b * (((sq u0 + sq u1) / 2) * ((u0 + u1) / 2))) * (u1 - u0)) * 4 := by rw [h22]

private theorem m173_c4_full_branch_potential_eq_2mode (a g2 b x1 x2 : F) :
    let z0 := x1 + x2
    let z1 := -x2
    let z2 := (-x1) + x2
    ((a * ((sq z0 + sq z1) + (sq z2 + sq z1))) / 2 +
     (g2 * ((z0 * z2 + z1 * z1) + (z2 * z0 + z1 * z1))) / 2) +
    (b * ((m173_fourth z0 + m173_fourth z1) + (m173_fourth z2 + m173_fourth z1))) / 4 =
    m173_c4_potential_2mode a g2 b x1 x2 := by
  intro z0 z1 z2
  unfold m173_c4_potential_2mode
  have h22 : (2 : F) * 2 = 4 := by
    rw [← m173_natF_two, ← m173_natF_four, ← m173_natF_mul 2 2]
  have h_sq_sum : (sq z0 + sq z1) + (sq z2 + sq z1) = 2 * (sq x1 + 2 * sq x2) := by
    rw [add_add_add_comm (sq z0) (sq z1) (sq z2) (sq z1),
        m173_sq_pair_signed x1 x2, m173_neg_sq x2, ← m173_two_mul (sq x2),
        ← mul_add (2 : F) (sq x1 + sq x2) (sq x2), add_assoc (sq x1) (sq x2) (sq x2),
        ← m173_two_mul (sq x2)]
  have h_g2_sum : (z0 * z2 + z1 * z1) + (z2 * z0 + z1 * z1) = 2 * (2 * sq x2 - sq x1) := by
    have hz02 : z0 * z2 = sq x2 - sq x1 := by
      dsimp [z0, z2]
      rw [add_comm x1 x2, add_comm (-x1) x2, ← sub_eq_add_neg x2 x1,
          mul_comm (x2 + x1) (x2 - x1), m173_diff_sq x2 x1]
    have hz11 : z1 * z1 = sq x2 := m173_neg_sq x2
    rw [mul_comm z2 z0, hz02, hz11, ← m173_two_mul ((sq x2 - sq x1) + sq x2)]
    apply congrArg (fun u => (2 : F) * u)
    rw [sub_eq_add_neg (sq x2) (sq x1), add_assoc (sq x2) (-(sq x1)) (sq x2),
        add_comm (-(sq x1)) (sq x2), ← add_assoc (sq x2) (sq x2) (-(sq x1)),
        ← m173_two_mul (sq x2), ← sub_eq_add_neg]
  have h_q4_sum :
      (m173_fourth z0 + m173_fourth z1) + (m173_fourth z2 + m173_fourth z1) =
      4 * ((m173_fourth x1 / 2 + 3 * (sq x1 * sq x2)) + m173_fourth x2) := by
    rw [add_add_add_comm (m173_fourth z0) (m173_fourth z1) (m173_fourth z2) (m173_fourth z1),
        m173_fourth_pair_signed x1 x2, m173_neg_fourth x2, ← m173_two_mul (m173_fourth x2)]
    rw [mul_add (4 : F), mul_add (4 : F)]
    have h4_half : (4 : F) * (m173_fourth x1 / 2) = 2 * m173_fourth x1 := by
      rw [← h22, mul_assoc (2 : F) 2 (m173_fourth x1 / 2),
          mul_div_cancel_left _ two_ne_zero]
    have h4_3 : (4 : F) * (3 * (sq x1 * sq x2)) = m173_natF 12 * (sq x2 * sq x1) := by
      rw [← mul_assoc (4 : F) 3 _, mul_comm (4 : F) 3, ← m173_twelve_eq,
          mul_comm (sq x1) (sq x2)]
    rw [h4_half, h4_3, mul_add (2 : F) (m173_fourth x1) (m173_fourth x2),
        add_assoc (2 * m173_fourth x1) (2 * m173_fourth x2) _,
        add_comm (2 * m173_fourth x2) (m173_natF 12 * (sq x2 * sq x1)),
        ← add_assoc (2 * m173_fourth x1) (m173_natF 12 * (sq x2 * sq x1)) (2 * m173_fourth x2),
        add_assoc _ (2 * m173_fourth x2) (2 * m173_fourth x2),
        ← add_mul (2 : F) 2 (m173_fourth x2)]
    rfl
  rw [h_sq_sum, h_g2_sum, h_q4_sum]
  have h_div2 : ∀ c w : F, (c * (2 * w)) / 2 = c * w := by
    intro c w
    rw [← mul_assoc c 2 w, mul_comm c 2, mul_assoc 2 c w, mul_comm (2 : F) (c * w),
        mul_div_cancel_right _ two_ne_zero]
  have h_div4 : ∀ c w : F, (c * (4 * w)) / 4 = c * w := by
    intro c w
    rw [← mul_assoc c 4 w, mul_comm c 4, mul_assoc 4 c w, mul_comm (4 : F) (c * w),
        mul_div_cancel_right _ four_ne_zero]
  rw [h_div2, h_div2, h_div4]
  apply congrArg (fun u => u + b * ((m173_fourth x1 / 2 + 3 * (sq x1 * sq x2)) + m173_fourth x2))
  rw [mul_add a (sq x1) (2 * sq x2), mul_sub g2 (2 * sq x2) (sq x1),
      sub_eq_add_neg (g2 * (2 * sq x2)) (g2 * sq x1),
      add_comm (g2 * (2 * sq x2)) (-(g2 * sq x1)),
      add_add_add_comm (a * sq x1) (a * (2 * sq x2)) (-(g2 * sq x1)) (g2 * (2 * sq x2)),
      ← sub_eq_add_neg (a * sq x1) (g2 * sq x1), ← sub_mul a g2 (sq x1),
      ← add_mul a g2 (2 * sq x2), ← mul_assoc (a + g2) 2 (sq x2), mul_comm (a + g2) 2,
      mul_assoc 2 (a + g2) (sq x2)]

private theorem m173_c4_potential_discrete_gradient_identity
    (a g2 b x1_0 x2_0 x1_1 x2_1 : F) :
    m173_c4_potential_2mode a g2 b x1_1 x2_1 - m173_c4_potential_2mode a g2 b x1_0 x2_0 =
      m173_c4_itoh_abe_G1 a g2 b x1_0 x2_0 x1_1 x2_1 * (x1_1 - x1_0) +
      m173_c4_itoh_abe_G2 a g2 b x1_0 x2_0 x1_1 x2_1 * (x2_1 - x2_0) := by
  rw [← m173_c4_full_branch_potential_eq_2mode a g2 b x1_1 x2_1,
      ← m173_c4_full_branch_potential_eq_2mode a g2 b x1_0 x2_0]
  let z0_0 := x1_0 + x2_0
  let z1_0 := -x2_0
  let z2_0 := (-x1_0) + x2_0
  let z0_1 := x1_1 + x2_1
  let z1_1 := -x2_1
  let z2_1 := (-x1_1) + x2_1
  let fb0 := m173_c4_branch_fbar a g2 b z0_0 z0_1 z2_0 z2_1
  let fb1 := m173_c4_branch_fbar a g2 b z1_0 z1_1 z1_0 z1_1
  let fb2 := m173_c4_branch_fbar a g2 b z2_0 z2_1 z0_0 z0_1
  have h_s3 : ∀ a1 a2 a3 b1 b2 b3 : F,
      ((a1 + a2) + a3) - ((b1 + b2) + b3) = ((a1 - b1) + (a2 - b2)) + (a3 - b3) := by
    intro a1 a2 a3 b1 b2 b3
    rw [← sub_add_sub_comm (a1 + a2) (b1 + b2) a3 b3, ← sub_add_sub_comm a1 b1 a2 b2]
  have h_s4 : ∀ a1 a2 a3 a4 b1 b2 b3 b4 : F,
      ((a1 + a2) + (a3 + a4)) - ((b1 + b2) + (b3 + b4)) =
      ((a1 - b1) + (a2 - b2)) + ((a3 - b3) + (a4 - b4)) := by
    intro a1 a2 a3 a4 b1 b2 b3 b4
    rw [← sub_add_sub_comm (a1 + a2) (b1 + b2) (a3 + a4) (b3 + b4),
        ← sub_add_sub_comm a1 b1 a2 b2, ← sub_add_sub_comm a3 b3 a4 b4]
  have h_a_part :
      (a * ((sq z0_1 + sq z1_1) + (sq z2_1 + sq z1_1))) / 2 -
      (a * ((sq z0_0 + sq z1_0) + (sq z2_0 + sq z1_0))) / 2 =
      ((a * ((z0_0 + z0_1) / 2)) * (z0_1 - z0_0) +
       (a * ((z1_0 + z1_1) / 2)) * (z1_1 - z1_0)) +
      ((a * ((z2_0 + z2_1) / 2)) * (z2_1 - z2_0) +
       (a * ((z1_0 + z1_1) / 2)) * (z1_1 - z1_0)) := by
    have h_quad : ∀ u0 u1 : F,
        (a * sq u1) / 2 - (a * sq u0) / 2 = (a * ((u0 + u1) / 2)) * (u1 - u0) := by
      intro u0 u1
      rw [midpoint_quadratic_diff a u1 u0, add_comm u1 u0,
          mul_assoc a (u1 - u0) ((u0 + u1) / 2), mul_comm (u1 - u0) ((u0 + u1) / 2),
          ← mul_assoc a ((u0 + u1) / 2) (u1 - u0)]
    rw [← h_quad z0_0 z0_1, ← h_quad z1_0 z1_1, ← h_quad z2_0 z2_1, ← h_s4]
    have h_dist2 : ∀ u v w y : F,
        (a * ((u + v) + (w + y))) / 2 =
        ((a * u) / 2 + (a * v) / 2) + ((a * w) / 2 + (a * y) / 2) := by
      intro u v w y
      apply eq_of_mul_right_cancel two_ne_zero
      rw [div_mul_cancel _ two_ne_zero, add_mul, add_mul, add_mul,
          div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero,
          div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero,
          mul_add a, mul_add a, mul_add a]
    rw [h_dist2 (sq z0_1) (sq z1_1) (sq z2_1) (sq z1_1),
        h_dist2 (sq z0_0) (sq z1_0) (sq z2_0) (sq z1_0)]
  have h_g2_part :
      (g2 * ((z0_1 * z2_1 + z1_1 * z1_1) + (z2_1 * z0_1 + z1_1 * z1_1))) / 2 -
      (g2 * ((z0_0 * z2_0 + z1_0 * z1_0) + (z2_0 * z0_0 + z1_0 * z1_0))) / 2 =
      ((g2 * ((z2_0 + z2_1) / 2)) * (z0_1 - z0_0) +
       (g2 * ((z1_0 + z1_1) / 2)) * (z1_1 - z1_0)) +
      ((g2 * ((z0_0 + z0_1) / 2)) * (z2_1 - z2_0) +
       (g2 * ((z1_0 + z1_1) / 2)) * (z1_1 - z1_0)) := by
    have h_dbl : ∀ p q : F, (g2 * ((p + q) + (p + q))) / 2 = g2 * (p + q) := by
      intro p q
      rw [← m173_two_mul (p + q), ← mul_assoc g2 2 (p + q), mul_comm g2 2,
          mul_assoc 2 g2 (p + q), mul_comm (2 : F) (g2 * (p + q)),
          mul_div_cancel_right _ two_ne_zero]
    rw [mul_comm z2_1 z0_1, mul_comm z2_0 z0_0, h_dbl, h_dbl,
        ← mul_sub g2, ← sub_add_sub_comm (z0_1 * z2_1) (z0_0 * z2_0) (z1_1 * z1_1) (z1_0 * z1_0),
        bilinear_midpoint_diff z0_0 z0_1 z2_0 z2_1,
        bilinear_midpoint_diff z1_0 z1_1 z1_0 z1_1,
        add_comm z0_1 z0_0, add_comm z2_1 z2_0, add_comm z1_1 z1_0,
        mul_comm (z0_1 - z0_0) ((z2_0 + z2_1) / 2),
        mul_comm (z1_1 - z1_0) ((z1_0 + z1_1) / 2),
        mul_add g2, mul_add g2, mul_add g2,
        ← mul_assoc g2 _ (z2_1 - z2_0), ← mul_assoc g2 _ (z0_1 - z0_0),
        ← mul_assoc g2 _ (z1_1 - z1_0),
        add_comm ((g2 * ((z0_0 + z0_1) / 2)) * (z2_1 - z2_0))
                 ((g2 * ((z2_0 + z2_1) / 2)) * (z0_1 - z0_0)),
        add_add_add_comm]
  have h_b_part :
      (b * ((m173_fourth z0_1 + m173_fourth z1_1) + (m173_fourth z2_1 + m173_fourth z1_1))) / 4 -
      (b * ((m173_fourth z0_0 + m173_fourth z1_0) + (m173_fourth z2_0 + m173_fourth z1_0))) / 4 =
      ((b * (((sq z0_0 + sq z0_1) / 2) * ((z0_0 + z0_1) / 2))) * (z0_1 - z0_0) +
       (b * (((sq z1_0 + sq z1_1) / 2) * ((z1_0 + z1_1) / 2))) * (z1_1 - z1_0)) +
      ((b * (((sq z2_0 + sq z2_1) / 2) * ((z2_0 + z2_1) / 2))) * (z2_1 - z2_0) +
       (b * (((sq z1_0 + sq z1_1) / 2) * ((z1_0 + z1_1) / 2))) * (z1_1 - z1_0)) := by
    rw [← m173_fourth_diff_1d z0_1 z0_0 b, ← m173_fourth_diff_1d z1_1 z1_0 b,
        ← m173_fourth_diff_1d z2_1 z2_0 b, ← h_s4]
    have h_dist4 : ∀ u v w y : F,
        (b * ((u + v) + (w + y))) / 4 =
        ((b * u) / 4 + (b * v) / 4) + ((b * w) / 4 + (b * y) / 4) := by
      intro u v w y
      apply eq_of_mul_right_cancel four_ne_zero
      rw [div_mul_cancel _ four_ne_zero, add_mul, add_mul, add_mul,
          div_mul_cancel _ four_ne_zero, div_mul_cancel _ four_ne_zero,
          div_mul_cancel _ four_ne_zero, div_mul_cancel _ four_ne_zero,
          mul_add b, mul_add b, mul_add b]
    rw [h_dist4 (m173_fourth z0_1) (m173_fourth z1_1) (m173_fourth z2_1) (m173_fourth z1_1),
        h_dist4 (m173_fourth z0_0) (m173_fourth z1_0) (m173_fourth z2_0) (m173_fourth z1_0)]
  rw [h_s3, h_a_part, h_g2_part, h_b_part]
  have h_group4 : ∀ a0 a1 a2 a3 c0 c1 c2 c3 d0 d1 d2 d3 : F,
      (((a0 + a1) + (a2 + a3)) + ((c0 + c1) + (c2 + c3))) + ((d0 + d1) + (d2 + d3)) =
      (((a0 + c0) + d0) + ((a1 + c1) + d1)) + (((a2 + c2) + d2) + ((a3 + c3) + d3)) := by
    intro a0 a1 a2 a3 c0 c1 c2 c3 d0 d1 d2 d3
    rw [add_add_add_comm (a0 + a1) (a2 + a3) (c0 + c1) (c2 + c3),
        add_add_add_comm a0 a1 c0 c1, add_add_add_comm a2 a3 c2 c3,
        add_add_add_comm ((a0 + c0) + (a1 + c1)) ((a2 + c2) + (a3 + c3)) (d0 + d1) (d2 + d3),
        add_add_add_comm (a0 + c0) (a1 + c1) d0 d1,
        add_add_add_comm (a2 + c2) (a3 + c3) d2 d3]
  have h_lin_mul : ∀ p q r s : F, (p * s + q * s) + r * s = ((p + q) + r) * s := by
    intro p q r s
    rw [← add_mul p q s, ← add_mul (p + q) r s]
  rw [h_group4, h_lin_mul, h_lin_mul, h_lin_mul]
  change (fb0 * (z0_1 - z0_0) + fb1 * (z1_1 - z1_0)) +
         (fb2 * (z2_1 - z2_0) + fb1 * (z1_1 - z1_0)) =
         (fb0 - fb2) * (x1_1 - x1_0) + ((fb0 + fb2) - 2 * fb1) * (x2_1 - x2_0)
  let dx1 := x1_1 - x1_0
  let dx2 := x2_1 - x2_0
  have hdz0 : z0_1 - z0_0 = dx1 + dx2 := by
    dsimp [z0_1, z0_0, dx1, dx2]
    exact (sub_add_sub_comm x1_1 x1_0 x2_1 x2_0).symm
  have hdz1 : z1_1 - z1_0 = -dx2 := m173_neg_sub_neg x2_1 x2_0
  have hdz2 : z2_1 - z2_0 = (-dx1) + dx2 := by
    dsimp [z2_1, z2_0, dx1, dx2]
    rw [← sub_add_sub_comm (-x1_1) (-x1_0) x2_1 x2_0, m173_neg_sub_neg x1_1 x1_0]
  rw [hdz0, hdz1, hdz2,
      mul_add fb0 dx1 dx2, mul_neg fb1 dx2, mul_add fb2 (-dx1) dx2, mul_neg fb2 dx1,
      add_add_add_comm (fb0 * dx1 + fb0 * dx2) (-(fb1 * dx2))
                       (-(fb2 * dx1) + fb2 * dx2) (-(fb1 * dx2)),
      add_add_add_comm (fb0 * dx1) (fb0 * dx2) (-(fb2 * dx1)) (fb2 * dx2),
      ← sub_eq_add_neg (fb0 * dx1) (fb2 * dx1), ← sub_mul fb0 fb2 dx1,
      ← add_mul fb0 fb2 dx2, ← neg_add (fb1 * dx2) (fb1 * dx2),
      ← m173_two_mul (fb1 * dx2), ← mul_assoc (2 : F) fb1 dx2,
      add_assoc ((fb0 - fb2) * dx1) ((fb0 + fb2) * dx2) (-((2 * fb1) * dx2)),
      ← sub_eq_add_neg ((fb0 + fb2) * dx2) ((2 * fb1) * dx2),
      ← sub_mul (fb0 + fb2) (2 * fb1) dx2]

/-- **Public Theorem 15 (`m173_c4_itoh_abe_exact_energy_and_zero_casimir_step`)**:
    **Exact Itoh-Abe Discrete-Gradient Energy & Zero-Casimir Conservation on `C_4`**:
    For any `C ≠ 0`, any step `(x1_0, x2_0, p1_0, p2_0) → (x1_1, x2_1, p1_1, p2_1)` satisfying
    `m173_c4_itoh_abe_step C a g2 b dt`:
    1. Conserves discrete Hamiltonian energy with **exact zero drift**:
       `H_4(x1_1, x2_1, p1_1, p2_1) = H_4(x1_0, x2_0, p1_0, p2_0)`,
    2. Preserves all 4-node / 4-edge Casimirs identically:
       `finSum 4 (m173_c4_mode_vec x1_1 0 x2_1) = 0`,
       `finSum 4 (m173_c4_xi_vec C p1_1 p2_1) = 0`, and
       `finSum 4 (m173_c4_q_vec p1_1 p2_1) = 0`,
    3. Satisfies the full 4-edge Faraday KVL (`coboundary m173_c4_ring_graph`) and 4-node KCL
       (`divergence m173_c4_ring_graph`) equations on `m173_c4_ring_graph`! -/
theorem m173_c4_itoh_abe_exact_energy_and_zero_casimir_step
    (C a g2 b dt x1_0 x2_0 p1_0 p2_0 x1_1 x2_1 p1_1 p2_1 : F)
    (hC : C ≠ 0)
    (h_step : m173_c4_itoh_abe_step C a g2 b dt x1_0 x2_0 p1_0 p2_0 x1_1 x2_1 p1_1 p2_1) :
    m173_c4_hamiltonian_2mode C a g2 b x1_1 x2_1 p1_1 p2_1 =
      m173_c4_hamiltonian_2mode C a g2 b x1_0 x2_0 p1_0 p2_0 ∧
    (finSum 4 (m173_c4_mode_vec x1_1 0 x2_1) = 0 ∧
     finSum 4 (m173_c4_xi_vec C p1_1 p2_1) = 0 ∧
     finSum 4 (m173_c4_q_vec p1_1 p2_1) = 0) ∧
    (∀ e : Fin 4,
      m173_c4_mode_vec x1_1 0 x2_1 e - m173_c4_mode_vec x1_0 0 x2_0 e =
        dt * coboundary m173_c4_ring_graph
          (fun k => ((m173_c4_q_vec p1_0 p2_0 k + m173_c4_q_vec p1_1 p2_1 k) / 2) / C) e) ∧
    (∀ k : Fin 4,
      m173_c4_q_vec p1_1 p2_1 k - m173_c4_q_vec p1_0 p2_0 k =
        -(dt * divergence m173_c4_ring_graph
          (m173_c4_fbar_vec a g2 b x1_0 x2_0 x1_1 x2_1) k)) := by
  have h2C_nz : (2 : F) * C ≠ 0 := mul_ne_zero two_ne_zero hC
  have h_ke_diff :
      (sq p1_1 + sq p2_1) / (2 * C) - (sq p1_0 + sq p2_0) / (2 * C) =
      -(m173_c4_itoh_abe_G1 a g2 b x1_0 x2_0 x1_1 x2_1 * (x1_1 - x1_0) +
        m173_c4_itoh_abe_G2 a g2 b x1_0 x2_0 x1_1 x2_1 * (x2_1 - x2_0)) := by
    apply eq_of_mul_right_cancel h2C_nz
    rw [sub_mul, div_mul_cancel _ h2C_nz, div_mul_cancel _ h2C_nz,
        ← sub_add_sub_comm (sq p1_1) (sq p1_0) (sq p2_1) (sq p2_0),
        ← m173_diff_sq p1_1 p1_0, ← m173_diff_sq p2_1 p2_0,
        h_step.dyn_p1, h_step.dyn_p2, neg_mul, neg_mul, ← neg_add, neg_mul]
    apply congrArg Neg.neg
    rw [add_mul]
    have h_p_term : ∀ (G p0 p1 x0 x1 : F),
        x1 - x0 = dt * ((p1 + p0) / (2 * C)) →
        (dt * G) * (p1 + p0) = (G * (x1 - x0)) * (2 * C) := by
      intro G p0 p1 x0 x1 h_kin
      rw [h_kin, ← mul_assoc G dt _, mul_comm G dt,
          mul_assoc (dt * G) _ (2 * C), div_mul_cancel _ h2C_nz]
    rw [h_p_term _ p1_0 p1_1 x1_0 x1_1 h_step.kin_x1,
        h_p_term _ p2_0 p2_1 x2_0 x2_1 h_step.kin_x2]
  have h_H_eq :
      m173_c4_hamiltonian_2mode C a g2 b x1_1 x2_1 p1_1 p2_1 =
      m173_c4_hamiltonian_2mode C a g2 b x1_0 x2_0 p1_0 p2_0 := by
    apply sub_eq_zero_iff.mp
    unfold m173_c4_hamiltonian_2mode
    rw [← sub_add_sub_comm, h_ke_diff,
        m173_c4_potential_discrete_gradient_identity a g2 b x1_0 x2_0 x1_1 x2_1,
        neg_add_cancel]
  have h_cas_x : finSum 4 (m173_c4_mode_vec x1_1 0 x2_1) = 0 :=
    (m173_c4_dihedral_zero_casimir_mode_decomposition x1_1 0 x2_1 0 0 0 0 (by
      rw [add_zero, add_zero, add_zero])).1.2
  have h_cas_xi : finSum 4 (m173_c4_xi_vec C p1_1 p2_1) = 0 :=
    m173_c4_coboundary_sum_zero (fun k => m173_c4_q_vec p1_1 p2_1 k / C)
  have h_cas_q : finSum 4 (m173_c4_q_vec p1_1 p2_1) = 0 :=
    m173_c4_q_vec_sum_zero p1_1 p2_1
  have h22 : (2 : F) * 2 = 4 := by
    rw [← m173_natF_two, ← m173_natF_four, ← m173_natF_mul 2 2]
  have h4C_nz : (4 : F) * C ≠ 0 := mul_ne_zero four_ne_zero hC
  have h_half_mid : ∀ u v : F, (u / 2 + v / 2) / 2 = (u + v) / 4 := by
    intro u v
    apply eq_of_mul_right_cancel four_ne_zero
    rw [div_mul_cancel _ four_ne_zero, ← h22,
        ← mul_assoc _ 2 2, div_mul_cancel _ two_ne_zero,
        add_mul, div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero]
  have h_mul_4C : ∀ u : F, ((u / 4) / C) * (4 * C) = u := by
    intro u
    rw [mul_comm (4 : F) C, ← mul_assoc ((u / 4) / C) C 4,
        div_mul_cancel _ hC, div_mul_cancel _ four_ne_zero]
  have h_2C_times_2 : ∀ u : F, (u / (2 * C)) * (4 * C) = u * 2 := by
    intro u
    rw [← h22, mul_assoc (2 : F) 2 C, mul_comm (2 : F) (2 * C),
        ← mul_assoc (u / (2 * C)) (2 * C) 2, div_mul_cancel _ h2C_nz]
  let pm1 := p1_1 + p1_0
  let pm2 := p2_1 + p2_0
  have h_qm01 :
      (((m173_c4_q_vec p1_0 p2_0 m173_fin4_0 + m173_c4_q_vec p1_1 p2_1 m173_fin4_0) / 2) / C) -
      (((m173_c4_q_vec p1_0 p2_0 m173_fin4_1 + m173_c4_q_vec p1_1 p2_1 m173_fin4_1) / 2) / C) =
      pm1 / (2 * C) + pm2 / (2 * C) := by
    unfold m173_c4_q_vec
    show (((p1_0 + p2_0) / 2 + (p1_1 + p2_1) / 2) / 2) / C -
         (((-(p1_0 + p2_0)) / 2 + (-(p1_1 + p2_1)) / 2) / 2) / C =
         pm1 / (2 * C) + pm2 / (2 * C)
    apply eq_of_mul_right_cancel h4C_nz
    rw [sub_mul, h_half_mid, h_half_mid, h_mul_4C, h_mul_4C,
        add_mul, h_2C_times_2, h_2C_times_2, ← add_mul pm1 pm2 2]
    dsimp [pm1, pm2]
    rw [← neg_add (p1_0 + p2_0) (p1_1 + p2_1),
        sub_eq_add_neg _ (-((p1_0 + p2_0) + (p1_1 + p2_1))), neg_neg,
        ← m173_two_mul ((p1_0 + p2_0) + (p1_1 + p2_1)), mul_comm (2 : F) _,
        add_comm (p1_0 + p2_0) (p1_1 + p2_1), add_add_add_comm p1_1 p2_1 p1_0 p2_0]
  have h_qm12 :
      (((m173_c4_q_vec p1_0 p2_0 m173_fin4_1 + m173_c4_q_vec p1_1 p2_1 m173_fin4_1) / 2) / C) -
      (((m173_c4_q_vec p1_0 p2_0 m173_fin4_2 + m173_c4_q_vec p1_1 p2_1 m173_fin4_2) / 2) / C) =
      -(pm2 / (2 * C)) := by
    unfold m173_c4_q_vec
    show (((-(p1_0 + p2_0)) / 2 + (-(p1_1 + p2_1)) / 2) / 2) / C -
         ((((-p1_0) + p2_0) / 2 + ((-p1_1) + p2_1) / 2) / 2) / C =
         -(pm2 / (2 * C))
    apply eq_of_mul_right_cancel h4C_nz
    rw [sub_mul, h_half_mid, h_half_mid, h_mul_4C, h_mul_4C,
        neg_mul, h_2C_times_2]
    dsimp [pm2]
    rw [neg_add p1_0 p2_0, neg_add p1_1 p2_1,
        add_add_add_comm (-p1_0) (-p2_0) (-p1_1) (-p2_1),
        add_add_add_comm (-p1_0) p2_0 (-p1_1) p2_1,
        ← sub_add_sub_comm (-p1_0 + -p1_1) (-p1_0 + -p1_1) (-p2_0 + -p2_1) (p2_0 + p2_1),
        sub_self, zero_add, ← neg_add p2_0 p2_1, add_comm p2_0 p2_1,
        sub_eq_add_neg (-(p2_1 + p2_0)) (p2_1 + p2_0), ← neg_add,
        ← m173_two_mul (p2_1 + p2_0), mul_comm (2 : F) (p2_1 + p2_0)]
  have h_qm23 :
      (((m173_c4_q_vec p1_0 p2_0 m173_fin4_2 + m173_c4_q_vec p1_1 p2_1 m173_fin4_2) / 2) / C) -
      (((m173_c4_q_vec p1_0 p2_0 m173_fin4_3 + m173_c4_q_vec p1_1 p2_1 m173_fin4_3) / 2) / C) =
      (-(pm1 / (2 * C))) + pm2 / (2 * C) := by
    unfold m173_c4_q_vec
    show ((((-p1_0) + p2_0) / 2 + ((-p1_1) + p2_1) / 2) / 2) / C -
         (((p1_0 - p2_0) / 2 + (p1_1 - p2_1) / 2) / 2) / C =
         (-(pm1 / (2 * C))) + pm2 / (2 * C)
    apply eq_of_mul_right_cancel h4C_nz
    rw [sub_mul, h_half_mid, h_half_mid, h_mul_4C, h_mul_4C,
        add_mul, neg_mul, h_2C_times_2, h_2C_times_2]
    dsimp [pm1, pm2]
    rw [sub_eq_add_neg p1_0 p2_0, sub_eq_add_neg p1_1 p2_1,
        add_add_add_comm (-p1_0) p2_0 (-p1_1) p2_1,
        add_add_add_comm p1_0 (-p2_0) p1_1 (-p2_1),
        ← sub_add_sub_comm (-p1_0 + -p1_1) (p1_0 + p1_1) (p2_0 + p2_1) (-p2_0 + -p2_1),
        ← neg_add p1_0 p1_1, ← neg_add p2_0 p2_1,
        add_comm p1_0 p1_1, add_comm p2_0 p2_1,
        sub_eq_add_neg (-(p1_1 + p1_0)) (p1_1 + p1_0), ← neg_add,
        sub_eq_add_neg (p2_1 + p2_0) (-(p2_1 + p2_0)), neg_neg,
        ← m173_two_mul (p1_1 + p1_0), ← m173_two_mul (p2_1 + p2_0),
        mul_comm (2 : F) (p1_1 + p1_0), mul_comm (2 : F) (p2_1 + p2_0)]
  have h_qm30 :
      (((m173_c4_q_vec p1_0 p2_0 m173_fin4_3 + m173_c4_q_vec p1_1 p2_1 m173_fin4_3) / 2) / C) -
      (((m173_c4_q_vec p1_0 p2_0 m173_fin4_0 + m173_c4_q_vec p1_1 p2_1 m173_fin4_0) / 2) / C) =
      -(pm2 / (2 * C)) := by
    unfold m173_c4_q_vec
    show (((p1_0 - p2_0) / 2 + (p1_1 - p2_1) / 2) / 2) / C -
         (((p1_0 + p2_0) / 2 + (p1_1 + p2_1) / 2) / 2) / C =
         -(pm2 / (2 * C))
    apply eq_of_mul_right_cancel h4C_nz
    rw [sub_mul, h_half_mid, h_half_mid, h_mul_4C, h_mul_4C,
        neg_mul, h_2C_times_2]
    dsimp [pm2]
    rw [sub_eq_add_neg p1_0 p2_0, sub_eq_add_neg p1_1 p2_1,
        add_add_add_comm p1_0 (-p2_0) p1_1 (-p2_1),
        add_add_add_comm p1_0 p2_0 p1_1 p2_1,
        ← sub_add_sub_comm (p1_0 + p1_1) (p1_0 + p1_1) (-p2_0 + -p2_1) (p2_0 + p2_1),
        sub_self, zero_add, ← neg_add p2_0 p2_1, add_comm p2_0 p2_1,
        sub_eq_add_neg (-(p2_1 + p2_0)) (p2_1 + p2_0), ← neg_add,
        ← m173_two_mul (p2_1 + p2_0), mul_comm (2 : F) (p2_1 + p2_0)]
  have h_kvl_all : ∀ e : Fin 4,
      m173_c4_mode_vec x1_1 0 x2_1 e - m173_c4_mode_vec x1_0 0 x2_0 e =
        dt * coboundary m173_c4_ring_graph
          (fun k => ((m173_c4_q_vec p1_0 p2_0 k + m173_c4_q_vec p1_1 p2_1 k) / 2) / C) e := by
    intro e
    cases lt_or_eq_of_lt_succ e.isLt with
    | inl hlt3 =>
      cases lt_or_eq_of_lt_succ hlt3 with
      | inl hlt2 =>
        cases lt_or_eq_of_lt_succ hlt2 with
        | inl hlt1 =>
          have he0 : e = m173_fin4_0 := by
            cases hv : e.val with
            | zero => exact fin_eq_of_val_eq hv
            | succ m =>
              rw [hv] at hlt1
              exact False.elim (not_lt_zero (pred_le_pred hlt1))
          rw [he0]
          have h_cb0 :
              coboundary m173_c4_ring_graph
                (fun k => ((m173_c4_q_vec p1_0 p2_0 k + m173_c4_q_vec p1_1 p2_1 k) / 2) / C)
                m173_fin4_0 =
              pm1 / (2 * C) + pm2 / (2 * C) := h_qm01
          rw [h_cb0]
          show (x1_1 + x2_1) - (x1_0 + x2_0) = dt * (pm1 / (2 * C) + pm2 / (2 * C))
          rw [← sub_add_sub_comm x1_1 x1_0 x2_1 x2_0,
              h_step.kin_x1, h_step.kin_x2, ← mul_add dt]
        | inr heq1 =>
          have he1 : e = m173_fin4_1 := fin_eq_of_val_eq heq1
          rw [he1]
          have h_cb1 :
              coboundary m173_c4_ring_graph
                (fun k => ((m173_c4_q_vec p1_0 p2_0 k + m173_c4_q_vec p1_1 p2_1 k) / 2) / C)
                m173_fin4_1 =
              -(pm2 / (2 * C)) := h_qm12
          rw [h_cb1]
          show (0 - x2_1) - (0 - x2_0) = dt * (-(pm2 / (2 * C)))
          rw [sub_eq_add_neg 0 x2_1, zero_add, sub_eq_add_neg 0 x2_0, zero_add,
              m173_neg_sub_neg x2_1 x2_0, h_step.kin_x2, mul_neg]
      | inr heq2 =>
        have he2 : e = m173_fin4_2 := fin_eq_of_val_eq heq2
        rw [he2]
        have h_cb2 :
            coboundary m173_c4_ring_graph
              (fun k => ((m173_c4_q_vec p1_0 p2_0 k + m173_c4_q_vec p1_1 p2_1 k) / 2) / C)
              m173_fin4_2 =
            (-(pm1 / (2 * C))) + pm2 / (2 * C) := h_qm23
        rw [h_cb2]
        show ((-x1_1) + x2_1) - ((-x1_0) + x2_0) = dt * ((-(pm1 / (2 * C))) + pm2 / (2 * C))
        rw [← sub_add_sub_comm (-x1_1) (-x1_0) x2_1 x2_0,
            m173_neg_sub_neg x1_1 x1_0, h_step.kin_x1, h_step.kin_x2, mul_add dt, mul_neg]
    | inr heq3 =>
      have he3 : e = m173_fin4_3 := fin_eq_of_val_eq heq3
      rw [he3]
      have h_cb3 :
          coboundary m173_c4_ring_graph
            (fun k => ((m173_c4_q_vec p1_0 p2_0 k + m173_c4_q_vec p1_1 p2_1 k) / 2) / C)
            m173_fin4_3 =
          -(pm2 / (2 * C)) := h_qm30
      rw [h_cb3]
      show ((-0) - x2_1) - ((-0) - x2_0) = dt * (-(pm2 / (2 * C)))
      rw [neg_zero, sub_eq_add_neg 0 x2_1, zero_add, sub_eq_add_neg 0 x2_0, zero_add,
          m173_neg_sub_neg x2_1 x2_0, h_step.kin_x2, mul_neg]
  have h_div_f := m173_c4_divergence_eval (m173_c4_fbar_vec a g2 b x1_0 x2_0 x1_1 x2_1)
  let fb0 := m173_c4_fbar_vec a g2 b x1_0 x2_0 x1_1 x2_1 m173_fin4_0
  let fb1 := m173_c4_fbar_vec a g2 b x1_0 x2_0 x1_1 x2_1 m173_fin4_1
  let fb2 := m173_c4_fbar_vec a g2 b x1_0 x2_0 x1_1 x2_1 m173_fin4_2
  have h_fb31 : m173_c4_fbar_vec a g2 b x1_0 x2_0 x1_1 x2_1 m173_fin4_3 = fb1 := rfl
  have h_half_diff : ∀ u v : F, u / 2 - v / 2 = (u - v) / 2 := by
    intro u v
    apply eq_of_mul_right_cancel two_ne_zero
    rw [sub_mul, div_mul_cancel _ two_ne_zero, div_mul_cancel _ two_ne_zero,
        div_mul_cancel _ two_ne_zero]
  have h_kcl_all : ∀ k : Fin 4,
      m173_c4_q_vec p1_1 p2_1 k - m173_c4_q_vec p1_0 p2_0 k =
        -(dt * divergence m173_c4_ring_graph
          (m173_c4_fbar_vec a g2 b x1_0 x2_0 x1_1 x2_1) k) := by
    intro k
    have h_G_sum :
        m173_c4_itoh_abe_G1 a g2 b x1_0 x2_0 x1_1 x2_1 +
        m173_c4_itoh_abe_G2 a g2 b x1_0 x2_0 x1_1 x2_1 = 2 * (fb0 - fb1) := by
      unfold m173_c4_itoh_abe_G1 m173_c4_itoh_abe_G2
      change (fb0 - fb2) + ((fb0 + fb2) - 2 * fb1) = 2 * (fb0 - fb1)
      rw [add_comm fb0 fb2, sub_eq_add_neg (fb2 + fb0) (2 * fb1),
          ← add_assoc (fb0 - fb2) (fb2 + fb0) (-(2 * fb1)),
          ← add_assoc (fb0 - fb2) fb2 fb0, sub_add_cancel fb0 fb2,
          ← m173_two_mul fb0, ← sub_eq_add_neg (2 * fb0) (2 * fb1), ← mul_sub (2 : F) fb0 fb1]
    have h_G_dif :
        m173_c4_itoh_abe_G1 a g2 b x1_0 x2_0 x1_1 x2_1 -
        m173_c4_itoh_abe_G2 a g2 b x1_0 x2_0 x1_1 x2_1 = 2 * (fb1 - fb2) := by
      unfold m173_c4_itoh_abe_G1 m173_c4_itoh_abe_G2
      change (fb0 - fb2) - ((fb0 + fb2) - 2 * fb1) = 2 * (fb1 - fb2)
      calc (fb0 - fb2) - ((fb0 + fb2) - 2 * fb1)
        _ = 2 * fb1 + ((fb0 - fb2) - (fb0 + fb2)) := by
            rw [sub_eq_add_neg (fb0 - fb2) _, sub_eq_add_neg (fb0 + fb2) (2 * fb1),
                neg_add, neg_neg, add_comm (-(fb0 + fb2)) (2 * fb1),
                ← add_assoc (fb0 - fb2) (2 * fb1) (-(fb0 + fb2)),
                add_comm (fb0 - fb2) (2 * fb1), add_assoc (2 * fb1) (fb0 - fb2) (-(fb0 + fb2)),
                ← sub_eq_add_neg (fb0 - fb2) (fb0 + fb2)]
        _ = 2 * (fb1 - fb2) := by
            rw [sub_eq_add_neg (fb0 - fb2) (fb0 + fb2), sub_eq_add_neg fb0 fb2, neg_add,
                add_add_add_comm fb0 (-fb2) (-fb0) (-fb2), add_neg_cancel fb0, zero_add,
                ← neg_add fb2 fb2, ← m173_two_mul fb2,
                ← sub_eq_add_neg (2 * fb1) (2 * fb2), ← mul_sub (2 : F) fb1 fb2]
    cases lt_or_eq_of_lt_succ k.isLt with
    | inl hlt3 =>
      cases lt_or_eq_of_lt_succ hlt3 with
      | inl hlt2 =>
        cases lt_or_eq_of_lt_succ hlt2 with
        | inl hlt1 =>
          have hk0 : k = m173_fin4_0 := by
            cases hv : k.val with
            | zero => exact fin_eq_of_val_eq hv
            | succ m =>
              rw [hv] at hlt1
              exact False.elim (not_lt_zero (pred_le_pred hlt1))
          rw [hk0, h_div_f.1, h_fb31]
          unfold m173_c4_q_vec
          show (p1_1 + p2_1) / 2 - (p1_0 + p2_0) / 2 = -(dt * (fb0 - fb1))
          apply eq_of_mul_right_cancel two_ne_zero
          rw [h_half_diff, div_mul_cancel _ two_ne_zero,
              ← sub_add_sub_comm p1_1 p1_0 p2_1 p2_0,
              h_step.dyn_p1, h_step.dyn_p2, ← neg_add, ← mul_add dt, h_G_sum,
              neg_mul, mul_comm _ (2 : F), ← mul_assoc (2 : F) dt _,
              mul_comm (2 : F) dt, mul_assoc dt 2 (fb0 - fb1)]
        | inr heq1 =>
          have hk1 : k = m173_fin4_1 := fin_eq_of_val_eq heq1
          rw [hk1, h_div_f.2.1]
          unfold m173_c4_q_vec
          show (-(p1_1 + p2_1)) / 2 - (-(p1_0 + p2_0)) / 2 = -(dt * (fb1 - fb0))
          apply eq_of_mul_right_cancel two_ne_zero
          rw [h_half_diff, div_mul_cancel _ two_ne_zero,
              m173_neg_sub_neg (p1_1 + p2_1) (p1_0 + p2_0),
              ← sub_add_sub_comm p1_1 p1_0 p2_1 p2_0,
              h_step.dyn_p1, h_step.dyn_p2, ← neg_add, neg_neg, ← mul_add dt, h_G_sum,
              ← neg_sub fb0 fb1, mul_neg dt (fb0 - fb1), neg_neg,
              mul_comm (2 : F) (fb0 - fb1), ← mul_assoc dt (fb0 - fb1) 2]
      | inr heq2 =>
        have hk2 : k = m173_fin4_2 := fin_eq_of_val_eq heq2
        rw [hk2, h_div_f.2.2.1]
        unfold m173_c4_q_vec
        show ((-p1_1) + p2_1) / 2 - ((-p1_0) + p2_0) / 2 = -(dt * (fb2 - fb1))
        apply eq_of_mul_right_cancel two_ne_zero
        rw [h_half_diff, div_mul_cancel _ two_ne_zero,
            ← sub_add_sub_comm (-p1_1) (-p1_0) p2_1 p2_0,
            m173_neg_sub_neg p1_1 p1_0,
            h_step.dyn_p1, h_step.dyn_p2, neg_neg,
            ← sub_eq_add_neg, ← mul_sub dt, h_G_dif,
            ← neg_sub fb1 fb2, mul_neg dt (fb1 - fb2), neg_neg,
            mul_comm (2 : F) (fb1 - fb2), ← mul_assoc dt (fb1 - fb2) 2]
    | inr heq3 =>
      have hk3 : k = m173_fin4_3 := fin_eq_of_val_eq heq3
      rw [hk3, h_div_f.2.2.2, h_fb31]
      unfold m173_c4_q_vec
      show (p1_1 - p2_1) / 2 - (p1_0 - p2_0) / 2 = -(dt * (fb1 - fb2))
      apply eq_of_mul_right_cancel two_ne_zero
      rw [h_half_diff, div_mul_cancel _ two_ne_zero,
          sub_eq_add_neg p1_1 p2_1, sub_eq_add_neg p1_0 p2_0,
          ← sub_add_sub_comm p1_1 p1_0 (-p2_1) (-p2_0),
          m173_neg_sub_neg p2_1 p2_0,
          h_step.dyn_p1, h_step.dyn_p2, neg_neg,
          add_comm (-(dt * m173_c4_itoh_abe_G1 a g2 b x1_0 x2_0 x1_1 x2_1)) _,
          ← sub_eq_add_neg (dt * m173_c4_itoh_abe_G2 a g2 b x1_0 x2_0 x1_1 x2_1) _,
          ← neg_sub (dt * m173_c4_itoh_abe_G1 a g2 b x1_0 x2_0 x1_1 x2_1) _,
          ← mul_sub dt, h_G_dif,
          mul_comm (2 : F) (fb1 - fb2), ← mul_assoc dt (fb1 - fb2) 2, neg_mul]
  exact ⟨h_H_eq, ⟨h_cas_x, h_cas_xi, h_cas_q⟩, h_kvl_all, h_kcl_all⟩

private theorem m173_c4_branch_fbar_symm (a g2 b u0 u1 w0 w1 : F) :
    m173_c4_branch_fbar a g2 b u1 u0 w1 w0 = m173_c4_branch_fbar a g2 b u0 u1 w0 w1 := by
  unfold m173_c4_branch_fbar
  rw [add_comm u1 u0, add_comm w1 w0, add_comm (sq u1) (sq u0)]

private theorem m173_c4_branch_fbar_neg (a g2 b u0 u1 w0 w1 : F) :
    m173_c4_branch_fbar a g2 b (-u0) (-u1) (-w0) (-w1) =
      -(m173_c4_branch_fbar a g2 b u0 u1 w0 w1) := by
  unfold m173_c4_branch_fbar
  have h_neg_mid : ∀ p q : F, ((-p) + (-q)) / 2 = -((p + q) / 2) := by
    intro p q
    apply eq_of_mul_right_cancel two_ne_zero
    rw [div_mul_cancel _ two_ne_zero, neg_mul, div_mul_cancel _ two_ne_zero, ← neg_add]
  rw [h_neg_mid u0 u1, h_neg_mid w0 w1, m173_neg_sq u0, m173_neg_sq u1,
      mul_neg a, mul_neg g2, mul_neg ((sq u0 + sq u1) / 2), mul_neg b,
      ← neg_add, ← neg_add]

private theorem m173_c4_itoh_abe_G_symm (a g2 b x1_0 x2_0 x1_1 x2_1 : F) :
    m173_c4_itoh_abe_G1 a g2 b x1_1 x2_1 x1_0 x2_0 =
      m173_c4_itoh_abe_G1 a g2 b x1_0 x2_0 x1_1 x2_1 ∧
    m173_c4_itoh_abe_G2 a g2 b x1_1 x2_1 x1_0 x2_0 =
      m173_c4_itoh_abe_G2 a g2 b x1_0 x2_0 x1_1 x2_1 ∧
    m173_c4_itoh_abe_step_obs a g2 b x1_1 x2_1 x1_0 x2_0 =
      m173_c4_itoh_abe_step_obs a g2 b x1_0 x2_0 x1_1 x2_1 := by
  have h0 : m173_c4_fbar_vec a g2 b x1_1 x2_1 x1_0 x2_0 m173_fin4_0 =
      m173_c4_fbar_vec a g2 b x1_0 x2_0 x1_1 x2_1 m173_fin4_0 :=
    m173_c4_branch_fbar_symm a g2 b _ _ _ _
  have h1 : m173_c4_fbar_vec a g2 b x1_1 x2_1 x1_0 x2_0 m173_fin4_1 =
      m173_c4_fbar_vec a g2 b x1_0 x2_0 x1_1 x2_1 m173_fin4_1 :=
    m173_c4_branch_fbar_symm a g2 b _ _ _ _
  have h2 : m173_c4_fbar_vec a g2 b x1_1 x2_1 x1_0 x2_0 m173_fin4_2 =
      m173_c4_fbar_vec a g2 b x1_0 x2_0 x1_1 x2_1 m173_fin4_2 :=
    m173_c4_branch_fbar_symm a g2 b _ _ _ _
  have h3 : m173_c4_fbar_vec a g2 b x1_1 x2_1 x1_0 x2_0 m173_fin4_3 =
      m173_c4_fbar_vec a g2 b x1_0 x2_0 x1_1 x2_1 m173_fin4_3 :=
    m173_c4_branch_fbar_symm a g2 b _ _ _ _
  refine ⟨?_, ?_, ?_⟩
  · unfold m173_c4_itoh_abe_G1
    rw [h0, h2]
  · unfold m173_c4_itoh_abe_G2
    rw [h0, h1, h2]
  · unfold m173_c4_itoh_abe_step_obs
    rw [m173_finSum4_expand, m173_finSum4_expand, h0, h1, h2, h3]

private theorem m173_c4_itoh_abe_chiral_twin_step
    (C a g2 b dt x1_0 x2_0 p1_0 p2_0 x1_1 x2_1 p1_1 p2_1 : F)
    (h_step : m173_c4_itoh_abe_step C a g2 b dt x1_0 x2_0 p1_0 p2_0 x1_1 x2_1 p1_1 p2_1) :
    m173_c4_itoh_abe_step C a g2 b dt x1_0 (-x2_0) p1_0 (-p2_0) x1_1 (-x2_1) p1_1 (-p2_1) ∧
    m173_c4_itoh_abe_step_obs a g2 b x1_0 (-x2_0) x1_1 (-x2_1) =
      -(m173_c4_itoh_abe_step_obs a g2 b x1_0 x2_0 x1_1 x2_1) := by
  have hz0 : ∀ u1 u2 : F, u1 + (-u2) = -((-u1) + u2) := by
    intro u1 u2
    rw [neg_add, neg_neg]
  have hz2 : ∀ u1 u2 : F, (-u1) + (-u2) = -(u1 + u2) := by
    intro u1 u2
    exact (neg_add u1 u2).symm
  have hfb0 :
      m173_c4_fbar_vec a g2 b x1_0 (-x2_0) x1_1 (-x2_1) m173_fin4_0 =
      -(m173_c4_fbar_vec a g2 b x1_0 x2_0 x1_1 x2_1 m173_fin4_2) := by
    unfold m173_c4_fbar_vec
    show m173_c4_branch_fbar a g2 b (x1_0 + (-x2_0)) (x1_1 + (-x2_1))
           ((-x1_0) + (-x2_0)) ((-x1_1) + (-x2_1)) = _
    rw [hz0 x1_0 x2_0, hz0 x1_1 x2_1, hz2 x1_0 x2_0, hz2 x1_1 x2_1,
        m173_c4_branch_fbar_neg]
    rfl
  have hfb2 :
      m173_c4_fbar_vec a g2 b x1_0 (-x2_0) x1_1 (-x2_1) m173_fin4_2 =
      -(m173_c4_fbar_vec a g2 b x1_0 x2_0 x1_1 x2_1 m173_fin4_0) := by
    unfold m173_c4_fbar_vec
    show m173_c4_branch_fbar a g2 b ((-x1_0) + (-x2_0)) ((-x1_1) + (-x2_1))
           (x1_0 + (-x2_0)) (x1_1 + (-x2_1)) = _
    rw [hz0 x1_0 x2_0, hz0 x1_1 x2_1, hz2 x1_0 x2_0, hz2 x1_1 x2_1,
        m173_c4_branch_fbar_neg]
    rfl
  have hfb1 :
      m173_c4_fbar_vec a g2 b x1_0 (-x2_0) x1_1 (-x2_1) m173_fin4_1 =
      -(m173_c4_fbar_vec a g2 b x1_0 x2_0 x1_1 x2_1 m173_fin4_1) := by
    show m173_c4_branch_fbar a g2 b (-(-x2_0)) (-(-x2_1)) (-(-x2_0)) (-(-x2_1)) =
         -(m173_c4_branch_fbar a g2 b (-x2_0) (-x2_1) (-x2_0) (-x2_1))
    exact m173_c4_branch_fbar_neg a g2 b (-x2_0) (-x2_1) (-x2_0) (-x2_1)
  have hfb3 :
      m173_c4_fbar_vec a g2 b x1_0 (-x2_0) x1_1 (-x2_1) m173_fin4_3 =
      -(m173_c4_fbar_vec a g2 b x1_0 x2_0 x1_1 x2_1 m173_fin4_3) := hfb1
  have hG1 :
      m173_c4_itoh_abe_G1 a g2 b x1_0 (-x2_0) x1_1 (-x2_1) =
      m173_c4_itoh_abe_G1 a g2 b x1_0 x2_0 x1_1 x2_1 := by
    unfold m173_c4_itoh_abe_G1
    rw [hfb0, hfb2, sub_eq_add_neg, neg_neg, add_comm, ← sub_eq_add_neg]
  have hG2 :
      m173_c4_itoh_abe_G2 a g2 b x1_0 (-x2_0) x1_1 (-x2_1) =
      -(m173_c4_itoh_abe_G2 a g2 b x1_0 x2_0 x1_1 x2_1) := by
    unfold m173_c4_itoh_abe_G2
    let f0 := m173_c4_fbar_vec a g2 b x1_0 x2_0 x1_1 x2_1 m173_fin4_0
    let f1 := m173_c4_fbar_vec a g2 b x1_0 x2_0 x1_1 x2_1 m173_fin4_1
    let f2 := m173_c4_fbar_vec a g2 b x1_0 x2_0 x1_1 x2_1 m173_fin4_2
    rw [hfb0, hfb2, hfb1]
    change ((-f2) + (-f0)) - 2 * (-f1) = -((f0 + f2) - 2 * f1)
    rw [add_comm (-f2) (-f0), ← neg_add f0 f2, mul_neg (2 : F) f1,
        m173_neg_sub_neg (f0 + f2) (2 * f1)]
  have h_obs_neg :
      m173_c4_itoh_abe_step_obs a g2 b x1_0 (-x2_0) x1_1 (-x2_1) =
      -(m173_c4_itoh_abe_step_obs a g2 b x1_0 x2_0 x1_1 x2_1) := by
    unfold m173_c4_itoh_abe_step_obs
    rw [m173_finSum4_expand, m173_finSum4_expand, hfb0, hfb1, hfb2, hfb3]
    let f0 := m173_c4_fbar_vec a g2 b x1_0 x2_0 x1_1 x2_1 m173_fin4_0
    let f1 := m173_c4_fbar_vec a g2 b x1_0 x2_0 x1_1 x2_1 m173_fin4_1
    let f2 := m173_c4_fbar_vec a g2 b x1_0 x2_0 x1_1 x2_1 m173_fin4_2
    let f3 := m173_c4_fbar_vec a g2 b x1_0 x2_0 x1_1 x2_1 m173_fin4_3
    change (((-f2) + (-f1)) + (-f0)) + (-f3) = -(((f0 + f1) + f2) + f3)
    rw [← neg_add f2 f1, ← neg_add (f2 + f1) f0, ← neg_add ((f2 + f1) + f0) f3]
    apply congrArg Neg.neg
    rw [add_comm f2 f1, add_assoc f1 f2 f0, add_comm f2 f0, ← add_assoc f1 f0 f2, add_comm f1 f0]
  refine ⟨⟨h_step.kin_x1, ?_, ?_, ?_⟩, h_obs_neg⟩
  · rw [m173_neg_sub_neg x2_1 x2_0, h_step.kin_x2, ← neg_add p2_1 p2_0,
        div_eq_mul_inv (-(p2_1 + p2_0)) (2 * C), neg_mul, ← div_eq_mul_inv, mul_neg]
  · rw [hG1]
    exact h_step.dyn_p1
  · rw [hG2, m173_neg_sub_neg p2_1 p2_0, h_step.dyn_p2, mul_neg, neg_neg]

/-- **Public Theorem 16 (`m173_self_dual_primal_magnetic_and_dual_varactor_master_witness`)**:
    **Self-Dual Primal Magnetic & Dual COTS Varactor Rational Master Witness (`N = 3` vs `N = 4`)**:
    Constructively instantiates over ANY `OrderedField F`:
    - **Part A (`N = 3` Radial-Symmetric Witness)**: `C_3 = 3, a_3 = 1, b_3 = 1, dt = 1`,
      `x^(0) = (4, -4, 0) → x^(1) = (4, 0, -4)`, `ξ^(0) = (34, -13, -21) → ξ^(1) = (-34, 21, 13)`,
      proving `0 < C_3 ∧ 0 < a_3 ∧ 0 < b_3`, zero Casimirs, exact Itoh-Abe discrete energy
      conservation `H_3(1) = H_3(0)`, AND exact angular-momentum conservation `L_3(1) - L_3(0) = 0`.
    - **Part B (`N = 4` 2-Step Multi-Step Itoh-Abe Chiral Witness A & Iso-Energetic Chiral Twin B)**:
      `C = 8, a = 5, g_2 = 2, b = 1, dt = 1` (`0 < C ∧ 0 < g_2 ∧ g_2 < a ∧ 0 < b`),
      Witness A: `(0, -1, 32, 64) → (2, 3, 0, 0) → (0, -1, -32, -64)` and
      Chiral Twin B: `(0, 1, 32, -64) → (2, -3, 0, 0) → (0, 1, -32, 64)`:
      1. Zero Casimirs (`∑ x_k = 0`, `∑ ξ_k = 0`, `∑ q_k = 0`) at all steps `n ∈ {0, 1, 2}` AND
         vanishing initial observable `I^(0)(A) = 0`, `I^(0)(B) = 0`,
      2. Exact multi-step Itoh-Abe energy balance `H_4(A, 0) = H_4(A, 1) = H_4(A, 2) = H_4(B, 0) = H_4(B, 1) = H_4(B, 2)`
         and full 4-node KCL / 4-edge Faraday KVL on `m173_c4_ring_graph`,
      3. Simultaneous shattering of `N = 4` angular momentum (`L_4(A, 1) - L_4(A, 0) ≠ 0` and
         `L_4(A, 2) - L_4(A, 0) ≠ 0`),
      4. Strictly positive net DC observable for Witness A (`0 < I_step_cum(A)` and `0 < I_node_cum(A)`)
         and exact opposite strictly negative net DC observable for iso-energetic Twin B
         (`I_step_cum(B) = -I_step_cum(A) < 0` and `I_node_cum(B) = -I_node_cum(A) < 0`),
         simultaneously witnessing BOTH the **Magnetic Primal** (`Φ_loop ≡ 0, Ī_loop ≠ 0`) and
         **Electrostatic COTS Varactor Dual** (`Q_tot ≡ 0, V̄_cm ≠ 0`, `Δi = (dt / L) D v̄` with `L = C = 8`)! -/
theorem m173_self_dual_primal_magnetic_and_dual_varactor_master_witness :
    -- N = 3 parameters & states:
    let C3 : F := 3
    let a3 : F := 1
    let b3 : F := 1
    let dt : F := 1
    let x3_00 : F := 4
    let x3_10 : F := -(4 : F)
    let x3_20 : F := 0
    let x3_01 : F := 4
    let x3_11 : F := 0
    let x3_21 : F := -(4 : F)
    let xi3_00 : F := m173_natF 34
    let xi3_10 : F := -(m173_natF 13)
    let xi3_20 : F := -(m173_natF 21)
    let xi3_01 : F := -(m173_natF 34)
    let xi3_11 : F := m173_natF 21
    let xi3_21 : F := m173_natF 13
    -- N = 4 parameters & 3-state (2-step) trajectories A and B:
    let C4 : F := m173_natF 8
    let a4 : F := m173_natF 5
    let g2 : F := 2
    let b4 : F := 1
    let x1_A0 : F := 0
    let x2_A0 : F := -(1 : F)
    let p1_A0 : F := m173_natF 32
    let p2_A0 : F := m173_natF 64
    let x1_A1 : F := 2
    let x2_A1 : F := 3
    let p1_A1 : F := 0
    let p2_A1 : F := 0
    let x1_A2 : F := 0
    let x2_A2 : F := -(1 : F)
    let p1_A2 : F := -(m173_natF 32)
    let p2_A2 : F := -(m173_natF 64)
    let I_step_cum_A :=
      m173_c4_itoh_abe_step_obs a4 g2 b4 x1_A0 x2_A0 x1_A1 x2_A1 +
      m173_c4_itoh_abe_step_obs a4 g2 b4 x1_A1 x2_A1 x1_A2 x2_A2
    let I_step_cum_B :=
      m173_c4_itoh_abe_step_obs a4 g2 b4 x1_A0 (-x2_A0) x1_A1 (-x2_A1) +
      m173_c4_itoh_abe_step_obs a4 g2 b4 x1_A1 (-x2_A1) x1_A2 (-x2_A2)
    let I_node_cum_A :=
      (m173_c4_observable_sum a4 g2 b4 x1_A0 0 x2_A0 +
       m173_c4_observable_sum a4 g2 b4 x1_A1 0 x2_A1) +
      m173_c4_observable_sum a4 g2 b4 x1_A2 0 x2_A2
    let I_node_cum_B :=
      (m173_c4_observable_sum a4 g2 b4 x1_A0 0 (-x2_A0) +
       m173_c4_observable_sum a4 g2 b4 x1_A1 0 (-x2_A1)) +
      m173_c4_observable_sum a4 g2 b4 x1_A2 0 (-x2_A2)
    -- Clause 1: N = 3 zero Casimir, exact Itoh-Abe energy balance, & exact L_3 conservation
    ((0 : F) < C3 ∧ (0 : F) < a3 ∧ (0 : F) < b3 ∧
     (x3_00 + x3_10) + x3_20 = 0 ∧ (x3_01 + x3_11) + x3_21 = 0 ∧
     (xi3_00 + xi3_10) + xi3_20 = 0 ∧ (xi3_01 + xi3_11) + xi3_21 = 0 ∧
     m173_c3_hamiltonian C3 a3 b3 x3_01 x3_11 x3_21 xi3_01 xi3_11 xi3_21 =
       m173_c3_hamiltonian C3 a3 b3 x3_00 x3_10 x3_20 xi3_00 xi3_10 xi3_20 ∧
     m173_c3_ang_mom x3_01 x3_11 xi3_01 xi3_11 -
       m173_c3_ang_mom x3_00 x3_10 xi3_00 xi3_10 = 0) ∧
    -- Clause 2: N = 4 strict passivity, initial zero-Casimirs, & zero initial observable
    ((0 : F) < C4 ∧ (0 : F) < g2 ∧ g2 < a4 ∧ (0 : F) < b4 ∧ (0 : F) < dt ∧
     finSum 4 (m173_c4_mode_vec x1_A0 0 x2_A0) = 0 ∧
     finSum 4 (m173_c4_xi_vec C4 p1_A0 p2_A0) = 0 ∧
     finSum 4 (m173_c4_q_vec p1_A0 p2_A0) = 0 ∧
     m173_c4_observable_sum a4 g2 b4 x1_A0 0 x2_A0 = 0 ∧
     m173_c4_observable_sum a4 g2 b4 x1_A0 0 (-x2_A0) = 0) ∧
    -- Clause 3: Exact 2-step Itoh-Abe Discrete-Gradient trajectories & iso-energetic zero-drift balance
    (m173_c4_itoh_abe_step C4 a4 g2 b4 dt x1_A0 x2_A0 p1_A0 p2_A0 x1_A1 x2_A1 p1_A1 p2_A1 ∧
     m173_c4_itoh_abe_step C4 a4 g2 b4 dt x1_A1 x2_A1 p1_A1 p2_A1 x1_A2 x2_A2 p1_A2 p2_A2 ∧
     m173_c4_itoh_abe_step C4 a4 g2 b4 dt x1_A0 (-x2_A0) p1_A0 (-p2_A0) x1_A1 (-x2_A1) p1_A1 (-p2_A1) ∧
     m173_c4_itoh_abe_step C4 a4 g2 b4 dt x1_A1 (-x2_A1) p1_A1 (-p2_A1) x1_A2 (-x2_A2) p1_A2 (-p2_A2) ∧
     m173_c4_hamiltonian_2mode C4 a4 g2 b4 x1_A1 x2_A1 p1_A1 p2_A1 =
       m173_c4_hamiltonian_2mode C4 a4 g2 b4 x1_A0 x2_A0 p1_A0 p2_A0 ∧
     m173_c4_hamiltonian_2mode C4 a4 g2 b4 x1_A2 x2_A2 p1_A2 p2_A2 =
       m173_c4_hamiltonian_2mode C4 a4 g2 b4 x1_A0 x2_A0 p1_A0 p2_A0 ∧
     m173_c4_hamiltonian_2mode C4 a4 g2 b4 x1_A0 (-x2_A0) p1_A0 (-p2_A0) =
       m173_c4_hamiltonian_2mode C4 a4 g2 b4 x1_A0 x2_A0 p1_A0 p2_A0) ∧
    -- Clause 4: Angular-momentum shattering on N = 4 + strict positive/negative self-dual DC observables
    (m173_c4_ang_mom x1_A1 x2_A1 p1_A1 p2_A1 - m173_c4_ang_mom x1_A0 x2_A0 p1_A0 p2_A0 ≠ 0 ∧
     m173_c4_ang_mom x1_A2 x2_A2 p1_A2 p2_A2 - m173_c4_ang_mom x1_A0 x2_A0 p1_A0 p2_A0 ≠ 0 ∧
     (0 : F) < I_step_cum_A ∧ I_step_cum_B = -I_step_cum_A ∧ I_step_cum_B < 0 ∧
     (0 : F) < I_node_cum_A ∧ I_node_cum_B = -I_node_cum_A ∧ I_node_cum_B < 0) := by
  intro C3 a3 b3 dt x3_00 x3_10 x3_20 x3_01 x3_11 x3_21
        xi3_00 xi3_10 xi3_20 xi3_01 xi3_11 xi3_21
        C4 a4 g2 b4 x1_A0 x2_A0 p1_A0 p2_A0 x1_A1 x2_A1 p1_A1 p2_A1 x1_A2 x2_A2 p1_A2 p2_A2
        I_step_cum_A I_step_cum_B I_node_cum_A I_node_cum_B
  have h2_nat : (2 : F) = m173_natF 2 := m173_natF_two.symm
  have h3_nat : (3 : F) = m173_natF 3 := m173_natF_three.symm
  have h4_nat : (4 : F) = m173_natF 4 := m173_natF_four.symm
  have h1_nat : (1 : F) = m173_natF 1 := m173_natF_one.symm
  have h2_nz_nat : (m173_natF 2 : F) ≠ 0 := ne_of_gt (m173_natF_pos 1)
  have h4_nz_nat : (m173_natF 4 : F) ≠ 0 := ne_of_gt (m173_natF_pos 3)
  have h16_nz_nat : (m173_natF 16 : F) ≠ 0 := ne_of_gt (m173_natF_pos 15)
  -- Part A: N = 3 radial-symmetric Itoh-Abe witness
  have hx3_s0 : (x3_00 + x3_10) + x3_20 = 0 := by
    dsimp [x3_00, x3_10, x3_20]
    rw [add_neg_cancel, add_zero]
  have hx3_s1 : (x3_01 + x3_11) + x3_21 = 0 := by
    dsimp [x3_01, x3_11, x3_21]
    rw [add_zero, add_neg_cancel]
  have hxi3_s0 : (xi3_00 + xi3_10) + xi3_20 = 0 := by
    dsimp [xi3_00, xi3_10, xi3_20]
    rw [add_assoc, ← neg_add, ← m173_natF_add 13 21, add_neg_cancel]
  have hxi3_s1 : (xi3_01 + xi3_11) + xi3_21 = 0 := by
    dsimp [xi3_01, xi3_11, xi3_21]
    rw [add_assoc, ← m173_natF_add 21 13, neg_add_cancel]
  have h_n3_kin0 : x3_01 - x3_00 = dt * ((xi3_01 + xi3_00) / 2) := by
    dsimp [x3_01, x3_00, dt, xi3_01, xi3_00]
    rw [sub_self, neg_add_cancel, one_mul, div_eq_mul_inv, zero_mul]
  have h_n3_kin1 : x3_11 - x3_10 = dt * ((xi3_11 + xi3_10) / 2) := by
    dsimp [x3_11, x3_10, dt, xi3_11, xi3_10]
    rw [sub_eq_add_neg 0 (-(4 : F)), neg_neg, zero_add, one_mul,
        ← sub_eq_add_neg (m173_natF 21) (m173_natF 13), m173_natF_sub 8 13,
        h2_nat, m173_natF_div_exact 4 1 h2_nz_nat, ← h4_nat]
  have h_n3_kin2 : x3_21 - x3_20 = dt * ((xi3_21 + xi3_20) / 2) := by
    dsimp [x3_21, x3_20, dt, xi3_21, xi3_20]
    rw [sub_zero, one_mul, ← sub_eq_add_neg (m173_natF 13) (m173_natF 21),
        ← neg_sub (m173_natF 21) (m173_natF 13), m173_natF_sub 8 13,
        div_eq_mul_inv (-(m173_natF 8)) 2, neg_mul, ← div_eq_mul_inv,
        h2_nat, m173_natF_div_exact 4 1 h2_nz_nat, ← h4_nat]
  have h_n3_stiff :
      3 * a3 + ((3 * b3) / 4) * (((sq x3_00 + sq x3_10) + sq x3_20) +
                                  ((sq x3_01 + sq x3_11) + sq x3_21)) = m173_natF 51 := by
    dsimp [a3, b3, x3_00, x3_10, x3_20, x3_01, x3_11, x3_21]
    rw [mul_one, m173_neg_sq 4, m173_sq_zero, add_zero, add_zero]
    unfold sq
    rw [h4_nat, ← m173_natF_mul 4 4, ← m173_natF_add 16 16, ← m173_natF_add 32 32,
        h3_nat, div_eq_mul_inv (m173_natF 3) (m173_natF 4),
        mul_assoc (m173_natF 3) (inv (m173_natF 4)) (m173_natF 64),
        mul_comm (inv (m173_natF 4)) (m173_natF 64), ← div_eq_mul_inv,
        m173_natF_div_exact 16 3 h4_nz_nat,
        ← m173_natF_mul 3 16, ← m173_natF_add 3 48]
  have h_n3_dyn0 :
      C3 * (xi3_01 - xi3_00) =
      -(dt * ((3 * a3 + ((3 * b3) / 4) * (((sq x3_00 + sq x3_10) + sq x3_20) +
                                           ((sq x3_01 + sq x3_11) + sq x3_21))) *
        ((x3_01 + x3_00) / 2))) := by
    rw [h_n3_stiff]
    dsimp [C3, dt, xi3_01, xi3_00, x3_01, x3_00]
    rw [one_mul, sub_eq_add_neg (-(m173_natF 34)) (m173_natF 34), ← neg_add,
        ← m173_natF_add 34 34, mul_neg, h3_nat, ← m173_natF_mul 3 68,
        h4_nat, ← m173_natF_add 4 4, h2_nat, m173_natF_div_exact 4 1 h2_nz_nat,
        ← m173_natF_mul 51 4]
  have h_n3_dyn1 :
      C3 * (xi3_11 - xi3_10) =
      -(dt * ((3 * a3 + ((3 * b3) / 4) * (((sq x3_00 + sq x3_10) + sq x3_20) +
                                           ((sq x3_01 + sq x3_11) + sq x3_21))) *
        ((x3_11 + x3_10) / 2))) := by
    rw [h_n3_stiff]
    dsimp [C3, dt, xi3_11, xi3_10, x3_11, x3_10]
    rw [one_mul, sub_eq_add_neg (m173_natF 21) (-(m173_natF 13)), neg_neg,
        ← m173_natF_add 21 13, zero_add, h3_nat, ← m173_natF_mul 3 34,
        div_eq_mul_inv (-(4 : F)) 2, neg_mul, ← div_eq_mul_inv,
        h4_nat, h2_nat, m173_natF_div_exact 2 1 h2_nz_nat,
        mul_neg, neg_neg, ← m173_natF_mul 51 2]
  have h_n3_dyn2 :
      C3 * (xi3_21 - xi3_20) =
      -(dt * ((3 * a3 + ((3 * b3) / 4) * (((sq x3_00 + sq x3_10) + sq x3_20) +
                                           ((sq x3_01 + sq x3_11) + sq x3_21))) *
        ((x3_21 + x3_20) / 2))) := by
    rw [h_n3_stiff]
    dsimp [C3, dt, xi3_21, xi3_20, x3_21, x3_20]
    rw [one_mul, sub_eq_add_neg (m173_natF 13) (-(m173_natF 21)), neg_neg,
        ← m173_natF_add 13 21, add_zero, h3_nat, ← m173_natF_mul 3 34,
        div_eq_mul_inv (-(4 : F)) 2, neg_mul, ← div_eq_mul_inv,
        h4_nat, h2_nat, m173_natF_div_exact 2 1 h2_nz_nat,
        mul_neg, neg_neg, ← m173_natF_mul 51 2]
  have h_n3_thm := m173_c3_continuous_and_discrete_angular_momentum_conservation
    C3 a3 b3 dt m173_three_ne_zero
    x3_00 x3_10 x3_20 xi3_00 xi3_10 xi3_20 hx3_s0 hxi3_s0
    x3_00 x3_10 x3_20 xi3_00 xi3_10 xi3_20
    x3_01 x3_11 x3_21 xi3_01 xi3_11 xi3_21
    h_n3_kin0 h_n3_kin1 h_n3_kin2 h_n3_dyn0 h_n3_dyn1 h_n3_dyn2
  have h_L3_diff0 :
      m173_c3_ang_mom x3_01 x3_11 xi3_01 xi3_11 -
      m173_c3_ang_mom x3_00 x3_10 xi3_00 xi3_10 = 0 :=
    sub_eq_zero_iff.mpr h_n3_thm.2.2.2

  -- Part B: N = 4 2-step Itoh-Abe witness A & Chiral Twin B
  have h_fb0_01 :
      m173_c4_fbar_vec a4 g2 b4 x1_A0 x2_A0 x1_A1 x2_A1 m173_fin4_0 = m173_natF 36 := by
    show m173_c4_branch_fbar a4 g2 b4 (x1_A0 + x2_A0) (x1_A1 + x2_A1)
           ((-x1_A0) + x2_A0) ((-x1_A1) + x2_A1) = m173_natF 36
    unfold m173_c4_branch_fbar
    dsimp [a4, g2, b4, x1_A0, x2_A0, x1_A1, x2_A1]
    have hz00 : (0 : F) + (-(1 : F)) = -(m173_natF 1) := by rw [zero_add, h1_nat]
    have hz01 : (2 : F) + 3 = m173_natF 5 := by rw [h2_nat, h3_nat, ← m173_natF_add 2 3]
    have hz20 : (-(0 : F)) + (-(1 : F)) = -(1 : F) := by rw [neg_zero, zero_add]
    have hz21 : (-(2 : F)) + 3 = 1 := by
      rw [add_comm (-(2 : F)) 3, ← sub_eq_add_neg 3 2, h3_nat, h2_nat, m173_natF_sub 1 2, ← h1_nat]
    rw [hz00, hz01, hz20, hz21, neg_add_cancel, div_eq_mul_inv 0 2, zero_mul, mul_zero, add_zero,
        one_mul, m173_neg_sq (m173_natF 1),
        add_comm (-(m173_natF 1)) (m173_natF 5), ← sub_eq_add_neg (m173_natF 5) (m173_natF 1),
        m173_natF_sub 4 1]
    unfold sq
    rw [← m173_natF_mul 1 1, ← m173_natF_mul 5 5, ← m173_natF_add 1 25,
        h2_nat, m173_natF_div_exact 2 1 h2_nz_nat, m173_natF_div_exact 13 1 h2_nz_nat,
        ← m173_natF_mul 5 2, ← m173_natF_mul 13 2, ← m173_natF_add 10 26]
  have h_fb1_01 :
      m173_c4_fbar_vec a4 g2 b4 x1_A0 x2_A0 x1_A1 x2_A1 m173_fin4_1 = -(m173_natF 12) := by
    show m173_c4_branch_fbar a4 g2 b4 (-x2_A0) (-x2_A1) (-x2_A0) (-x2_A1) = -(m173_natF 12)
    unfold m173_c4_branch_fbar
    dsimp [a4, g2, b4, x2_A0, x2_A1]
    rw [neg_neg, one_mul, m173_neg_sq 3,
        ← sub_eq_add_neg (1 : F) 3, ← neg_sub (3 : F) 1,
        h3_nat, h1_nat, m173_natF_sub 2 1,
        div_eq_mul_inv (-(m173_natF 2)) 2, neg_mul, ← div_eq_mul_inv,
        h2_nat, m173_natF_div_exact 1 1 h2_nz_nat]
    unfold sq
    rw [← m173_natF_mul 1 1, ← m173_natF_mul 3 3, ← m173_natF_add 1 9,
        m173_natF_div_exact 5 1 h2_nz_nat,
        mul_neg, mul_neg, ← neg_add, ← neg_add,
        ← m173_natF_mul 5 1, ← m173_natF_mul 2 1,
        ← m173_natF_add 5 2, ← m173_natF_add 7 5]
  have h_fb2_01 :
      m173_c4_fbar_vec a4 g2 b4 x1_A0 x2_A0 x1_A1 x2_A1 m173_fin4_2 = m173_natF 4 := by
    show m173_c4_branch_fbar a4 g2 b4 ((-x1_A0) + x2_A0) ((-x1_A1) + x2_A1)
           (x1_A0 + x2_A0) (x1_A1 + x2_A1) = m173_natF 4
    unfold m173_c4_branch_fbar
    dsimp [a4, g2, b4, x1_A0, x2_A0, x1_A1, x2_A1]
    have hz00 : (0 : F) + (-(1 : F)) = -(m173_natF 1) := by rw [zero_add, h1_nat]
    have hz01 : (2 : F) + 3 = m173_natF 5 := by rw [h2_nat, h3_nat, ← m173_natF_add 2 3]
    have hz20 : (-(0 : F)) + (-(1 : F)) = -(1 : F) := by rw [neg_zero, zero_add]
    have hz21 : (-(2 : F)) + 3 = 1 := by
      rw [add_comm (-(2 : F)) 3, ← sub_eq_add_neg 3 2, h3_nat, h2_nat, m173_natF_sub 1 2, ← h1_nat]
    rw [hz00, hz01, hz20, hz21, neg_add_cancel, div_eq_mul_inv 0 2, zero_mul,
        mul_zero (m173_natF 5), zero_add,
        mul_zero (((sq (-(1 : F)) + sq 1) / 2)), mul_zero (1 : F), add_zero,
        add_comm (-(m173_natF 1)) (m173_natF 5), ← sub_eq_add_neg (m173_natF 5) (m173_natF 1),
        m173_natF_sub 4 1, h2_nat, m173_natF_div_exact 2 1 h2_nz_nat, ← m173_natF_mul 2 2]
  have h_G1_01 : m173_c4_itoh_abe_G1 a4 g2 b4 x1_A0 x2_A0 x1_A1 x2_A1 = m173_natF 32 := by
    unfold m173_c4_itoh_abe_G1
    rw [h_fb0_01, h_fb2_01, m173_natF_sub 32 4]
  have h_G2_01 : m173_c4_itoh_abe_G2 a4 g2 b4 x1_A0 x2_A0 x1_A1 x2_A1 = m173_natF 64 := by
    unfold m173_c4_itoh_abe_G2
    rw [h_fb0_01, h_fb2_01, h_fb1_01, ← m173_natF_add 36 4,
        mul_neg (2 : F) (m173_natF 12), sub_eq_add_neg (m173_natF 40) _, neg_neg,
        h2_nat, ← m173_natF_mul 2 12, ← m173_natF_add 40 24]
  have h_obs_01 : m173_c4_itoh_abe_step_obs a4 g2 b4 x1_A0 x2_A0 x1_A1 x2_A1 = m173_natF 16 := by
    unfold m173_c4_itoh_abe_step_obs
    have h_fb3_01 : m173_c4_fbar_vec a4 g2 b4 x1_A0 x2_A0 x1_A1 x2_A1 m173_fin4_3 = -(m173_natF 12) :=
      h_fb1_01
    rw [m173_finSum4_expand, h_fb0_01, h_fb1_01, h_fb2_01, h_fb3_01,
        ← sub_eq_add_neg (m173_natF 36) (m173_natF 12), m173_natF_sub 24 12,
        ← m173_natF_add 24 4, ← sub_eq_add_neg (m173_natF 28) (m173_natF 12),
        m173_natF_sub 16 12]
  have h_2C4 : (2 : F) * C4 = m173_natF 16 := by
    dsimp [C4]
    rw [h2_nat, ← m173_natF_mul 2 8]
  have h_stepA_01 :
      m173_c4_itoh_abe_step C4 a4 g2 b4 dt x1_A0 x2_A0 p1_A0 p2_A0 x1_A1 x2_A1 p1_A1 p2_A1 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp [x1_A1, x1_A0, dt, p1_A1, p1_A0]
      rw [sub_zero, one_mul, zero_add, h_2C4, m173_natF_div_exact 2 15 h16_nz_nat, ← h2_nat]
    · dsimp [x2_A1, x2_A0, dt, p2_A1, p2_A0]
      rw [sub_eq_add_neg 3 (-(1 : F)), neg_neg, one_mul, zero_add, h_2C4,
          m173_natF_div_exact 4 15 h16_nz_nat, h3_nat, h1_nat, ← m173_natF_add 3 1]
    · rw [h_G1_01]
      dsimp [p1_A1, p1_A0, dt]
      rw [one_mul, sub_eq_add_neg, zero_add]
    · rw [h_G2_01]
      dsimp [p2_A1, p2_A0, dt]
      rw [one_mul, sub_eq_add_neg, zero_add]
  have h_sym := m173_c4_itoh_abe_G_symm a4 g2 b4 x1_A0 x2_A0 x1_A1 x2_A1
  have h_stepA_12 :
      m173_c4_itoh_abe_step C4 a4 g2 b4 dt x1_A1 x2_A1 p1_A1 p2_A1 x1_A2 x2_A2 p1_A2 p2_A2 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp [x1_A2, x1_A1, dt, p1_A2, p1_A1]
      rw [sub_eq_add_neg 0 2, zero_add, one_mul, add_zero, h_2C4,
          div_eq_mul_inv (-(m173_natF 32)) (m173_natF 16), neg_mul, ← div_eq_mul_inv,
          m173_natF_div_exact 2 15 h16_nz_nat, ← h2_nat]
    · dsimp [x2_A2, x2_A1, dt, p2_A2, p2_A1]
      rw [one_mul, add_zero, h_2C4,
          div_eq_mul_inv (-(m173_natF 64)) (m173_natF 16), neg_mul, ← div_eq_mul_inv,
          m173_natF_div_exact 4 15 h16_nz_nat,
          sub_eq_add_neg (-(1 : F)) 3, ← neg_add, h1_nat, h3_nat, ← m173_natF_add 1 3]
    · dsimp [x1_A2, x2_A2]
      change p1_A2 - p1_A1 = -(dt * m173_c4_itoh_abe_G1 a4 g2 b4 x1_A1 x2_A1 x1_A0 x2_A0)
      rw [h_sym.1, h_G1_01]
      dsimp [p1_A2, p1_A1, dt]
      rw [sub_zero, one_mul]
    · dsimp [x1_A2, x2_A2]
      change p2_A2 - p2_A1 = -(dt * m173_c4_itoh_abe_G2 a4 g2 b4 x1_A1 x2_A1 x1_A0 x2_A0)
      rw [h_sym.2.1, h_G2_01]
      dsimp [p2_A2, p2_A1, dt]
      rw [sub_zero, one_mul]
  have h_twin_01 := m173_c4_itoh_abe_chiral_twin_step
    C4 a4 g2 b4 dt x1_A0 x2_A0 p1_A0 p2_A0 x1_A1 x2_A1 p1_A1 p2_A1 h_stepA_01
  have h_twin_12 := m173_c4_itoh_abe_chiral_twin_step
    C4 a4 g2 b4 dt x1_A1 x2_A1 p1_A1 p2_A1 x1_A2 x2_A2 p1_A2 p2_A2 h_stepA_12
  have hC4_nz : C4 ≠ 0 := ne_of_gt (m173_natF_pos 7)
  have h_en_01 := (m173_c4_itoh_abe_exact_energy_and_zero_casimir_step
    C4 a4 g2 b4 dt x1_A0 x2_A0 p1_A0 p2_A0 x1_A1 x2_A1 p1_A1 p2_A1 hC4_nz h_stepA_01).1
  have h_en_12 := (m173_c4_itoh_abe_exact_energy_and_zero_casimir_step
    C4 a4 g2 b4 dt x1_A1 x2_A1 p1_A1 p2_A1 x1_A2 x2_A2 p1_A2 p2_A2 hC4_nz h_stepA_12).1
  have h_en_02 :
      m173_c4_hamiltonian_2mode C4 a4 g2 b4 x1_A2 x2_A2 p1_A2 p2_A2 =
      m173_c4_hamiltonian_2mode C4 a4 g2 b4 x1_A0 x2_A0 p1_A0 p2_A0 :=
    h_en_12.trans h_en_01
  have h_en_twin0 := (m173_c4_chiral_twin_isoenergetic_opposite_dc
    C4 a4 g2 b4 x1_A0 x2_A0 p1_A0 p2_A0 0 (fun i => False.elim (not_lt_zero i.isLt))
    (fun i => False.elim (not_lt_zero i.isLt))).1
  -- Angular momentum breaking on N = 4:
  have h_LA0 : m173_c4_ang_mom x1_A0 x2_A0 p1_A0 p2_A0 = m173_natF 32 := by
    unfold m173_c4_ang_mom
    dsimp [x1_A0, x2_A0, p1_A0, p2_A0]
    rw [zero_mul, neg_mul, one_mul, sub_eq_add_neg, neg_neg, zero_add]
  have h_LA1 : m173_c4_ang_mom x1_A1 x2_A1 p1_A1 p2_A1 = 0 := by
    unfold m173_c4_ang_mom
    dsimp [x1_A1, x2_A1, p1_A1, p2_A1]
    rw [mul_zero, mul_zero, sub_self]
  have h_LA2 : m173_c4_ang_mom x1_A2 x2_A2 p1_A2 p2_A2 = -(m173_natF 32) := by
    unfold m173_c4_ang_mom
    dsimp [x1_A2, x2_A2, p1_A2, p2_A2]
    rw [zero_mul, neg_mul_neg, one_mul, sub_eq_add_neg, zero_add]
  have h_dL01_nz :
      m173_c4_ang_mom x1_A1 x2_A1 p1_A1 p2_A1 - m173_c4_ang_mom x1_A0 x2_A0 p1_A0 p2_A0 ≠ 0 := by
    rw [h_LA1, h_LA0, sub_eq_add_neg, zero_add]
    intro h0
    exact ne_of_gt (m173_natF_pos 31) (eq_zero_of_neg_eq_zero h0)
  have h_dL02_nz :
      m173_c4_ang_mom x1_A2 x2_A2 p1_A2 p2_A2 - m173_c4_ang_mom x1_A0 x2_A0 p1_A0 p2_A0 ≠ 0 := by
    rw [h_LA2, h_LA0, sub_eq_add_neg, ← neg_add, ← m173_natF_add 32 32]
    intro h0
    exact ne_of_gt (m173_natF_pos 63) (eq_zero_of_neg_eq_zero h0)
  -- Cumulative observables (step-sum & node-sum) for Witness A and Twin B:
  have h_obs_12 : m173_c4_itoh_abe_step_obs a4 g2 b4 x1_A1 x2_A1 x1_A2 x2_A2 = m173_natF 16 := by
    dsimp [x1_A2, x2_A2]
    change m173_c4_itoh_abe_step_obs a4 g2 b4 x1_A1 x2_A1 x1_A0 x2_A0 = m173_natF 16
    rw [h_sym.2.2, h_obs_01]
  have h_I_step_A_eq : I_step_cum_A = m173_natF 32 := by
    dsimp [I_step_cum_A]
    rw [h_obs_01, h_obs_12, ← m173_natF_add 16 16]
  have h_I_step_A_pos : (0 : F) < I_step_cum_A := by
    rw [h_I_step_A_eq]
    exact m173_natF_pos 31
  have h_I_step_B_opp : I_step_cum_B = -I_step_cum_A := by
    dsimp [I_step_cum_B, I_step_cum_A]
    rw [h_twin_01.2, h_twin_12.2, ← neg_add]
  have h_neg_lt_zero : ∀ u : F, (0 : F) < u → -u < 0 := by
    intro u hu
    have h1 := OrderedField.add_lt_add_left hu (-u)
    rw [add_zero, neg_add_cancel] at h1
    exact h1
  have h_I_step_B_neg : I_step_cum_B < 0 := by
    rw [h_I_step_B_opp]
    exact h_neg_lt_zero I_step_cum_A h_I_step_A_pos
  have h_In0 : m173_c4_observable_sum a4 g2 b4 0 0 (-(1 : F)) = 0 :=
    (m173_c4_coupled_cubic_observable_factorization a4 g2 b4 0 0 (-(1 : F))).2.2.2
  have h_In1 : m173_c4_observable_sum a4 g2 b4 x1_A1 0 x2_A1 = m173_natF 72 := by
    rw [(m173_c4_coupled_cubic_observable_factorization a4 g2 b4 x1_A1 0 x2_A1).2.1]
    unfold m173_c4_obs_2mode sq
    dsimp [b4, x1_A1, x2_A1]
    rw [mul_one, h2_nat, h3_nat, ← m173_natF_mul 2 2, ← m173_natF_mul 3 4, ← m173_natF_mul 6 12]
  have h_I_node_A_eq : I_node_cum_A = m173_natF 72 := by
    dsimp [I_node_cum_A, x1_A0, x2_A0, x1_A2, x2_A2]
    rw [h_In0, h_In1, zero_add, add_zero]
  have h_I_node_A_pos : (0 : F) < I_node_cum_A := by
    rw [h_I_node_A_eq]
    exact m173_natF_pos 71
  have h_I_node_B_opp : I_node_cum_B = -I_node_cum_A := by
    dsimp [I_node_cum_B, I_node_cum_A]
    have h_flip : ∀ u1 u2 : F,
        m173_c4_observable_sum a4 g2 b4 u1 0 (-u2) = -(m173_c4_observable_sum a4 g2 b4 u1 0 u2) :=
      fun u1 u2 => (m173_c4_chiral_twin_isoenergetic_opposite_dc
        C4 a4 g2 b4 u1 u2 0 0 0 (fun i => False.elim (not_lt_zero i.isLt))
        (fun i => False.elim (not_lt_zero i.isLt))).2.2.2.1
    rw [h_flip, h_flip, h_flip, ← neg_add, ← neg_add]
  have h_I_node_B_neg : I_node_cum_B < 0 := by
    rw [h_I_node_B_opp]
    exact h_neg_lt_zero I_node_cum_A h_I_node_A_pos
  have hg2_lt_a4 : g2 < a4 := by
    apply lt_of_sub_pos
    dsimp [a4, g2]
    rw [h2_nat, m173_natF_sub 3 2]
    exact m173_natF_pos 2
  refine ⟨⟨three_pos, OrderedField.zero_lt_one, OrderedField.zero_lt_one,
           hx3_s0, hx3_s1, hxi3_s0, hxi3_s1, h_n3_thm.2.2.1, h_L3_diff0⟩,
          ⟨m173_natF_pos 7, two_pos, hg2_lt_a4, OrderedField.zero_lt_one, OrderedField.zero_lt_one,
           (m173_c4_dihedral_zero_casimir_mode_decomposition x1_A0 0 x2_A0 0 0 0 0 (by
             rw [add_zero, add_zero, add_zero])).1.2,
           m173_c4_coboundary_sum_zero (fun k => m173_c4_q_vec p1_A0 p2_A0 k / C4),
           m173_c4_q_vec_sum_zero p1_A0 p2_A0,
           h_In0,
           (m173_c4_coupled_cubic_observable_factorization a4 g2 b4 0 0 (-x2_A0)).2.2.2⟩,
          ⟨h_stepA_01, h_stepA_12, h_twin_01.1, h_twin_12.1, h_en_01, h_en_02, h_en_twin0⟩,
          ⟨h_dL01_nz, h_dL02_nz,
           h_I_step_A_pos, h_I_step_B_opp, h_I_step_B_neg,
           h_I_node_A_pos, h_I_node_B_opp, h_I_node_B_neg⟩⟩

end M173SelfDualZeroCasimirPersistentDCModule
