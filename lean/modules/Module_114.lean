/-! ## Module 114: Symplectic Group `Sp(2N, F)` Multi-Port Algebra, Williamson Normal-Mode Invariants, Bogoliubov `SU(1, 1)` `JTWPA` Two-Mode Squeezing, & Caves' Quantum Amplifier Noise Theorem (`Init`-Only, Zero `Classical.choice`) -/

section SymplecticGroupWilliamsonNormalModesAndBogoliubovAmplifierModule

variable {F : Type u} [OrderedField F]

/-! ### 114.0 Rational Numerals & Constructive Field / Bilinear Helper Identities -/

local instance m114_instOfNat5 : OfNat F (nat_lit 5) where
  ofNat := ((OrderedField.one + OrderedField.one) + (OrderedField.one + OrderedField.one)) +
    OrderedField.one

local instance m114_instOfNat9 : OfNat F (nat_lit 9) where
  ofNat := ((OrderedField.one + OrderedField.one) + OrderedField.one) *
    ((OrderedField.one + OrderedField.one) + OrderedField.one)

local instance m114_instOfNat16 : OfNat F (nat_lit 16) where
  ofNat := ((OrderedField.one + OrderedField.one) + (OrderedField.one + OrderedField.one)) *
    ((OrderedField.one + OrderedField.one) + (OrderedField.one + OrderedField.one))

local instance m114_instOfNat25 : OfNat F (nat_lit 25) where
  ofNat := (((OrderedField.one + OrderedField.one) + (OrderedField.one + OrderedField.one)) +
    OrderedField.one) *
    (((OrderedField.one + OrderedField.one) + (OrderedField.one + OrderedField.one)) +
    OrderedField.one)

/-- Exact difference-of-squares factorization `sq a - sq b = (a - b) * (a + b)` over any `OrderedField F`. -/
private theorem m114_diff_sq (a b : F) : sq a - sq b = (a - b) * (a + b) := by
  unfold sq
  apply Eq.symm
  calc (a - b) * (a + b)
    _ = (a - b) * a + (a - b) * b := mul_add (a - b) a b
    _ = (a * a - b * a) + (a * b - b * b) := by rw [sub_mul, sub_mul]
    _ = (a * a - a * b) + (a * b - b * b) := by rw [mul_comm b a]
    _ = a * a - b * b := sub_add_sub_cancel (a * a) (a * b) (b * b)

/-- Sign invariance of quadratic squares: `sq (-a) = sq a`. -/
private theorem m114_sq_neg (a : F) : sq (-a) = sq a := by
  unfold sq
  exact neg_mul_neg a a

/-- Multiplicativity of squares: `sq (a * b) = sq a * sq b`. -/
private theorem m114_sq_mul (a b : F) : sq (a * b) = sq a * sq b := by
  unfold sq
  exact mul_mul_mul_comm a b a b

/-- Multiplicative inverse distribution over non-zero field products: `inv (a * b) = inv a * inv b`. -/
private theorem m114_inv_mul_distrib {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    inv (a * b) = inv a * inv b := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  apply eq_of_mul_right_cancel hab
  calc inv (a * b) * (a * b)
    _ = 1 := inv_mul_cancel hab
    _ = (inv a * a) * (inv b * b) := by rw [inv_mul_cancel ha, inv_mul_cancel hb, mul_one]
    _ = (inv a * inv b) * (a * b) := mul_mul_mul_comm (inv a) a (inv b) b

/-- Product rule for fractions `(a / b) * (c / d) = (a * c) / (b * d)`. -/
private theorem m114_div_mul_div_comm (a b c d : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  rw [div_eq_mul_inv a b, div_eq_mul_inv c d, div_eq_mul_inv (a * c) (b * d),
      m114_inv_mul_distrib hb hd]
  exact mul_mul_mul_comm a (inv b) c (inv d)

/-- Square of a fraction: `sq (a / b) = sq a / sq b`. -/
private theorem m114_sq_div (a b : F) (hb : b ≠ 0) : sq (a / b) = sq a / sq b := by
  unfold sq
  exact m114_div_mul_div_comm a b a b hb hb

/-- Right-distributivity of division over addition: `(a + b) / c = a / c + b / c`. -/
private theorem m114_add_div (a b c : F) : (a + b) / c = a / c + b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, add_mul]

/-- Right-distributivity of division over subtraction: `(a - b) / c = a / c - b / c`. -/
private theorem m114_sub_div (a b c : F) : (a - b) / c = a / c - b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, sub_mul]

/-- Division upper-bound characterization for strictly positive denominators: `a / b < c ↔ a < c * b`. -/
private theorem m114_div_lt_iff_lt_mul {a b c : F} (hb : (0 : F) < b) :
    a / b < c ↔ a < c * b := by
  have hne : b ≠ 0 := ne_of_gt hb
  constructor
  · intro h
    have hm := mul_lt_mul_of_pos_right h hb
    rw [div_mul_cancel a hne] at hm
    exact hm
  · intro h
    have hinv : (0 : F) < inv b := inv_pos hb
    have hm := mul_lt_mul_of_pos_right h hinv
    rw [← div_eq_mul_inv a b, ← div_eq_mul_inv (c * b) b, mul_div_cancel_right c hne] at hm
    exact hm

/-- Division lower-bound characterization for strictly positive denominators: `c < a / b ↔ c * b < a`. -/
private theorem m114_lt_div_iff_mul_lt {a b c : F} (hb : (0 : F) < b) :
    c < a / b ↔ c * b < a := by
  have hne : b ≠ 0 := ne_of_gt hb
  constructor
  · intro h
    have hm := mul_lt_mul_of_pos_right h hb
    rw [div_mul_cancel a hne] at hm
    exact hm
  · intro h
    have hinv : (0 : F) < inv b := inv_pos hb
    have hm := mul_lt_mul_of_pos_right h hinv
    rw [← div_eq_mul_inv (c * b) b, mul_div_cancel_right c hne, ← div_eq_mul_inv a b] at hm
    exact hm

/-- Strict super-unitarity of squares: `1 < x → 1 < sq x`. -/
private theorem m114_one_lt_sq_of_one_lt {x : F} (hx : (1 : F) < x) : (1 : F) < sq x := by
  have hx_pos : (0 : F) < x := OrderedField.lt_trans OrderedField.zero_lt_one hx
  have h1 : (1 : F) * x < x * x := mul_lt_mul_of_pos_right hx hx_pos
  rw [one_mul] at h1
  unfold sq
  exact OrderedField.lt_trans hx h1

/-! ### 114.1 Caves' (1982) Noiseless Phase-Insensitive Quantum Amplifier No-Go Theorem -/

/-- Effective output bosonic commutator coefficient `[b, b†]` of a linear Bogoliubov mode map
    `b = u * a_s + v * a_i†` given canonical input commutator weight `comm_in` (`[a, a†] = comm_in`). -/
def m114_bosonicBogoliubovCommutator (u v comm_in : F) : F :=
  (sq u - sq v) * comm_in

/-- **Theorem 114.1 (`invented_m114_noiseless_phase_insensitive_quantum_amplifier_impossibility_nogo`)**:
    **Carlton Caves' (1982) Noiseless Phase-Insensitive Quantum Amplifier No-Go Theorem**.
    1. If a 1-mode linear scattering map `b = g * a + 0` (`v = 0`, canonical input `[a, a†] = 1`)
       attempts noiseless phase-insensitive amplification with power gain `G = sq g > 1`, then its
       output commutator equals `G * 1 = G > 1` and strictly satisfies `[b, b†] ≠ 1`, violating
       canonical bosonic unitarity.
    2. Conversely, restoring canonical bosonic unitarity `m114_bosonicBogoliubovCommutator g v 1 = 1`
       at gain `G = sq g > 1` algebraically forces `sq v = G - 1 > 0` and non-vanishing idler
       coupling `v ≠ 0`. -/
theorem invented_m114_noiseless_phase_insensitive_quantum_amplifier_impossibility_nogo
    (g : F) (hG : (1 : F) < sq g) :
    m114_bosonicBogoliubovCommutator g 0 1 = sq g * 1 ∧
    m114_bosonicBogoliubovCommutator g 0 1 = sq g ∧
    (1 : F) < m114_bosonicBogoliubovCommutator g 0 1 ∧
    m114_bosonicBogoliubovCommutator g 0 1 ≠ 1 ∧
    (∀ v : F, m114_bosonicBogoliubovCommutator g v 1 = 1 →
      sq v = sq g - 1 ∧ (0 : F) < sq v ∧ v ≠ 0) := by
  have h_eval1 : m114_bosonicBogoliubovCommutator g 0 1 = sq g * 1 := by
    unfold m114_bosonicBogoliubovCommutator sq
    rw [mul_zero, sub_zero]
  have h_eval : m114_bosonicBogoliubovCommutator g 0 1 = sq g := by
    rw [h_eval1, mul_one]
  have h_gt : (1 : F) < m114_bosonicBogoliubovCommutator g 0 1 := by
    rw [h_eval]
    exact hG
  refine ⟨h_eval1, h_eval, h_gt, ne_of_gt h_gt, ?_⟩
  intro v h_unit
  unfold m114_bosonicBogoliubovCommutator at h_unit
  rw [mul_one] at h_unit
  have hv_sq : sq v = sq g - 1 := by
    calc sq v
      _ = (sq v + 1) - 1 := (add_sub_cancel (sq v) 1).symm
      _ = (sq v + (sq g - sq v)) - 1 := by rw [← h_unit]
      _ = (((sq g - sq v) + sq v)) - 1 := by rw [add_comm (sq v) (sq g - sq v)]
      _ = sq g - 1 := by rw [sub_add_cancel]
  have hv_pos : (0 : F) < sq v := by
    rw [hv_sq]
    exact sub_pos_of_lt hG
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h0 : sq v = 0 := by
      unfold sq
      rw [hv0, mul_zero]
    rw [h0] at hv_pos
    exact OrderedField.lt_irrefl 0 hv_pos
  exact ⟨hv_sq, hv_pos, hv_ne⟩

/-! ### 114.2 Multi-Port `2N`-Dimensional Phase Space, Symplectic Form `ω_N`, & Complex Structure `J` -/

/-- Zero vector in `N`-port coordinate or momentum space `Fin N → F`. -/
def m114_vecZero {N : Nat} : Fin N → F :=
  fun _ => 0

/-- Componentwise vector negation `-x` on `Fin N → F`. -/
def m114_vecNeg {N : Nat} (x : Fin N → F) : Fin N → F :=
  fun i => -(x i)

/-- Componentwise vector addition `x + y` on `Fin N → F`. -/
def m114_vecAdd {N : Nat} (x y : Fin N → F) : Fin N → F :=
  fun i => x i + y i

/-- Componentwise vector subtraction `x - y` on `Fin N → F`. -/
def m114_vecSub {N : Nat} (x y : Fin N → F) : Fin N → F :=
  fun i => x i - y i

/-- Kronecker canonical basis vector `e_j` in `Fin N → F`. -/
def m114_basisVec {N : Nat} (j : Fin N) : Fin N → F :=
  fun k => if j = k then 1 else 0

/-- Phase-space negation `-z = (-q, -p)` on `(Fin N → F) × (Fin N → F)`. -/
def m114_phaseNeg {N : Nat} (z : (Fin N → F) × (Fin N → F)) : (Fin N → F) × (Fin N → F) :=
  (m114_vecNeg z.1, m114_vecNeg z.2)

/-- Euclidean inner product `⟨(q1, p1), (q2, p2)⟩ = dot q1 q2 + dot p1 p2` on `2N` phase space. -/
def m114_phaseDot {N : Nat} (z1 z2 : (Fin N → F) × (Fin N → F)) : F :=
  dot z1.1 z2.1 + dot z1.2 z2.2

/-- Canonical `2N`-dimensional phase-space symplectic bilinear form:
    `ω_N((q_1, p_1), (q_2, p_2)) = ⟨q_1, p_2⟩ - ⟨p_1, q_2⟩`. -/
def m114_omegaN {N : Nat} (z1 z2 : (Fin N → F) × (Fin N → F)) : F :=
  dot z1.1 z2.2 - dot z1.2 z2.1

/-- Canonical symplectic complex-structure operator `J_op(q, p) = (-p, q)` (`J^2 = -I_{2N}`). -/
def m114_J_op {N : Nat} (z : (Fin N → F) × (Fin N → F)) : (Fin N → F) × (Fin N → F) :=
  (m114_vecNeg z.2, z.1)

/-- Symmetry of the `N`-port inner product `dot x y = dot y x`. -/
private theorem m114_dot_comm {N : Nat} (x y : Fin N → F) : dot x y = dot y x := by
  unfold dot
  exact finSum_congr (fun k => mul_comm (x k) (y k))

/-- Left negation extraction for `dot`: `dot (-x) y = - dot x y`. -/
theorem m114_dot_neg_left {N : Nat} (x y : Fin N → F) :
    dot (m114_vecNeg x) y = -(dot x y) := by
  unfold dot m114_vecNeg
  calc finSum N (fun k => -(x k) * y k)
    _ = finSum N (fun k => -(x k * y k)) := finSum_congr (fun k => neg_mul (x k) (y k))
    _ = -(finSum N (fun k => x k * y k)) := finSum_neg N _

/-- Right negation extraction for `dot`: `dot x (-y) = - dot x y`. -/
theorem m114_dot_neg_right {N : Nat} (x y : Fin N → F) :
    dot x (m114_vecNeg y) = -(dot x y) := by
  rw [m114_dot_comm x (m114_vecNeg y), m114_dot_neg_left, m114_dot_comm y x]

/-- Left additivity of `dot`: `dot (x + y) z = dot x z + dot y z`. -/
theorem m114_dot_add_left {N : Nat} (x y z : Fin N → F) :
    dot (m114_vecAdd x y) z = dot x z + dot y z := by
  unfold dot m114_vecAdd
  calc finSum N (fun k => (x k + y k) * z k)
    _ = finSum N (fun k => x k * z k + y k * z k) := finSum_congr (fun k => add_mul _ _ _)
    _ = finSum N (fun k => x k * z k) + finSum N (fun k => y k * z k) := finSum_add N _ _

/-- Right additivity of `dot`: `dot x (y + z) = dot x y + dot x z`. -/
theorem m114_dot_add_right {N : Nat} (x y z : Fin N → F) :
    dot x (m114_vecAdd y z) = dot x y + dot x z := by
  rw [m114_dot_comm x (m114_vecAdd y z), m114_dot_add_left, m114_dot_comm y x, m114_dot_comm z x]

/-- **Theorem 114.2 (`invented_m114_canonical_symplectic_form_skew_symmetry_and_complex_structure_involution`)**:
    For all `N : Nat` and phase-space states `z1, z2 ∈ (Fin N → F) × (Fin N → F)`:
    1. `m114_omegaN` is skew-symmetric: `ω_N(z_1, z_2) = - ω_N(z_2, z_1)`,
    2. `m114_omegaN` vanishes identically along the diagonal: `ω_N(z_1, z_1) = 0`,
    3. `m114_J_op` is an anti-involution (`J^2 = -I_{2N}`): `J_op (J_op z_1) = -z_1`, and
    4. `m114_J_op` is a symplectic isometry: `ω_N(J_op z_1, J_op z_2) = ω_N(z_1, z_2)`. -/
theorem invented_m114_canonical_symplectic_form_skew_symmetry_and_complex_structure_involution
    {N : Nat} (z1 z2 : (Fin N → F) × (Fin N → F)) :
    m114_omegaN z1 z2 = -(m114_omegaN z2 z1) ∧
    m114_omegaN z1 z1 = 0 ∧
    m114_J_op (m114_J_op z1) = m114_phaseNeg z1 ∧
    m114_omegaN (m114_J_op z1) (m114_J_op z2) = m114_omegaN z1 z2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold m114_omegaN
    rw [m114_dot_comm z2.1 z1.2, m114_dot_comm z2.2 z1.1, neg_sub]
  · unfold m114_omegaN
    rw [m114_dot_comm z1.1 z1.2, sub_self]
  · unfold m114_J_op m114_phaseNeg
    rfl
  · unfold m114_omegaN m114_J_op
    dsimp only []
    rw [m114_dot_neg_left, m114_dot_neg_right, sub_eq_add_neg (-(dot z1.2 z2.1)) (-(dot z1.1 z2.2)),
        neg_neg, add_comm, ← sub_eq_add_neg]

/-! ### 114.3 Symplectic Group `Sp(2N, F)` Block Operator Algebra, Composition, & Explicit Adjoint Inverse -/

/-- `N × N` Kronecker identity matrix `I_N`. -/
def m114_matId (N : Nat) : Fin N → Fin N → F :=
  fun i j => if i = j then 1 else 0

/-- `N × N` zero matrix `0_N`. -/
def m114_matZero (N : Nat) : Fin N → Fin N → F :=
  fun _ _ => 0

/-- `N × N` matrix transpose `M^T`. -/
def m114_matTrans {N : Nat} (M : Fin N → Fin N → F) : Fin N → Fin N → F :=
  fun i j => M j i

/-- `N × N` matrix negation `-M`. -/
def m114_matNeg {N : Nat} (M : Fin N → Fin N → F) : Fin N → Fin N → F :=
  fun i j => -(M i j)

/-- `N × N` matrix addition `M + K`. -/
def m114_matAdd {N : Nat} (M K : Fin N → Fin N → F) : Fin N → Fin N → F :=
  fun i j => M i j + K i j

/-- `N × N` matrix subtraction `M - K`. -/
def m114_matSub {N : Nat} (M K : Fin N → Fin N → F) : Fin N → Fin N → F :=
  fun i j => M i j - K i j

/-- Matrix-vector action `(M x)_i = ∑_j M_{i,j} x_j`. -/
def m114_matVec {N : Nat} (M : Fin N → Fin N → F) (x : Fin N → F) : Fin N → F :=
  fun i => finSum N (fun j => M i j * x j)

/-- `N × N` matrix multiplication `(M K)_{i,j} = ∑_k M_{i,k} K_{k,j}`. -/
def m114_matMul {N : Nat} (M K : Fin N → Fin N → F) : Fin N → Fin N → F :=
  fun i j => finSum N (fun k => M i k * K k j)

/-- `2N × 2N` phase-space block matrix `S = [[A, B], [C, D]]`. -/
structure m114_BlockMat2N (F : Type u) (N : Nat) where
  A : Fin N → Fin N → F
  B : Fin N → Fin N → F
  C : Fin N → Fin N → F
  D : Fin N → Fin N → F

/-- Phase-space action of a `2N × 2N` block operator `S(q, p) = (A q + B p, C q + D p)`. -/
def m114_blockApply {N : Nat} (S : m114_BlockMat2N F N)
    (z : (Fin N → F) × (Fin N → F)) : (Fin N → F) × (Fin N → F) :=
  (m114_vecAdd (m114_matVec S.A z.1) (m114_matVec S.B z.2),
   m114_vecAdd (m114_matVec S.C z.1) (m114_matVec S.D z.2))

/-- Block matrix transpose `S^T = [[A^T, C^T], [B^T, D^T]]`. -/
def m114_blockTrans {N : Nat} (S : m114_BlockMat2N F N) : m114_BlockMat2N F N where
  A := m114_matTrans S.A
  B := m114_matTrans S.C
  C := m114_matTrans S.B
  D := m114_matTrans S.D

/-- Explicit symplectic adjoint / group inverse candidate
    `S_inv = - J_op ∘ S^T ∘ J_op = [[D^T, -B^T], [-C^T, A^T]]`. -/
def m114_symplecticAdjoint {N : Nat} (S : m114_BlockMat2N F N) : m114_BlockMat2N F N where
  A := m114_matTrans S.D
  B := m114_matNeg (m114_matTrans S.B)
  C := m114_matNeg (m114_matTrans S.C)
  D := m114_matTrans S.A

/-- Block matrix composition `S_1 S_2` of two `2N × 2N` phase-space operators. -/
def m114_blockComp {N : Nat} (S1 S2 : m114_BlockMat2N F N) : m114_BlockMat2N F N where
  A := m114_matAdd (m114_matMul S1.A S2.A) (m114_matMul S1.B S2.C)
  B := m114_matAdd (m114_matMul S1.A S2.B) (m114_matMul S1.B S2.D)
  C := m114_matAdd (m114_matMul S1.C S2.A) (m114_matMul S1.D S2.C)
  D := m114_matAdd (m114_matMul S1.C S2.B) (m114_matMul S1.D S2.D)

/-- Membership predicate in the multi-port symplectic group `Sp(2N, F)`:
    `∀ z_1 z_2, ω_N(S z_1, S z_2) = ω_N(z_1, z_2)`. -/
def m114_IsSymplectic2N {N : Nat} (S : m114_BlockMat2N F N) : Prop :=
  ∀ z1 z2 : (Fin N → F) × (Fin N → F),
    m114_omegaN (m114_blockApply S z1) (m114_blockApply S z2) = m114_omegaN z1 z2

/-- Exact `N × N` Lagrangian-subspace block symplectic identities (entrywise on `Fin N × Fin N`):
    `A^T C = C^T A`, `B^T D = D^T B`, and `A^T D - C^T B = I_N`. -/
def m114_BlockSymplecticIdentities {N : Nat} (S : m114_BlockMat2N F N) : Prop :=
  (∀ i j : Fin N, m114_matMul (m114_matTrans S.A) S.C i j = m114_matMul (m114_matTrans S.C) S.A i j) ∧
  (∀ i j : Fin N, m114_matMul (m114_matTrans S.B) S.D i j = m114_matMul (m114_matTrans S.D) S.B i j) ∧
  (∀ i j : Fin N, m114_matSub (m114_matMul (m114_matTrans S.A) S.D)
    (m114_matMul (m114_matTrans S.C) S.B) i j = m114_matId N i j)

/-- Fubini transpose-adjoint identity `⟨M x, y⟩ = ⟨x, M^T y⟩` for `N × N` matrices. -/
theorem m114_dot_matVec_adjoint {N : Nat} (M : Fin N → Fin N → F) (x y : Fin N → F) :
    dot (m114_matVec M x) y = dot x (m114_matVec (m114_matTrans M) y) := by
  unfold dot m114_matVec m114_matTrans
  have h_right : ∀ (c : F) (f : Fin N → F), finSum N f * c = finSum N (fun j => f j * c) := by
    intro c f
    rw [mul_comm (finSum N f) c, mul_finSum]
    exact finSum_congr (fun j => mul_comm c (f j))
  calc finSum N (fun i => finSum N (fun j => M i j * x j) * y i)
    _ = finSum N (fun i => finSum N (fun j => (M i j * x j) * y i)) :=
        finSum_congr (fun i => h_right (y i) _)
    _ = finSum N (fun j => finSum N (fun i => (M i j * x j) * y i)) := finSum_comm N N _
    _ = finSum N (fun j => finSum N (fun i => x j * (M i j * y i))) :=
        finSum_congr (fun j => finSum_congr (fun i => by
          rw [mul_comm (M i j) (x j), mul_assoc]))
    _ = finSum N (fun j => x j * finSum N (fun i => M i j * y i)) :=
        finSum_congr (fun j => (mul_finSum N (x j) _).symm)

/-- Pointwise associativity of matrix-vector multiplication: `(M (K x))_i = ((M K) x)_i`. -/
theorem m114_matVec_comp {N : Nat} (M K : Fin N → Fin N → F) (x : Fin N → F) (i : Fin N) :
    m114_matVec M (m114_matVec K x) i = m114_matVec (m114_matMul M K) x i := by
  unfold m114_matVec m114_matMul
  have h_right : ∀ (c : F) (f : Fin N → F), finSum N f * c = finSum N (fun j => f j * c) := by
    intro c f
    rw [mul_comm (finSum N f) c, mul_finSum]
    exact finSum_congr (fun j => mul_comm c (f j))
  calc finSum N (fun k => M i k * finSum N (fun j => K k j * x j))
    _ = finSum N (fun k => finSum N (fun j => M i k * (K k j * x j))) :=
        finSum_congr (fun k => mul_finSum N (M i k) _)
    _ = finSum N (fun j => finSum N (fun k => (M i k * K k j) * x j)) := by
        rw [finSum_comm N N]
        exact finSum_congr (fun j => finSum_congr (fun k => (mul_assoc (M i k) (K k j) (x j)).symm))
    _ = finSum N (fun j => finSum N (fun k => M i k * K k j) * x j) :=
        finSum_congr (fun j => (h_right (x j) _).symm)

/-- Pointwise identity matrix action on `Fin N → F`: `(I_N x)_i = x_i`. -/
theorem m114_matVec_id {N : Nat} (x : Fin N → F) (i : Fin N) :
    m114_matVec (m114_matId N) x i = x i := by
  unfold m114_matVec m114_matId
  calc finSum N (fun j => (if i = j then (1 : F) else 0) * x j)
    _ = finSum N (fun j => if i = j then x j else 0) := by
        apply finSum_congr
        intro j
        cases (inferInstance : Decidable (i = j)) with
        | isTrue h => rw [if_pos h, if_pos h, one_mul]
        | isFalse h => rw [if_neg h, if_neg h, zero_mul]
    _ = x i := finSum_ite_eq N i x

/-- Column extraction via Kronecker basis vectors: `(M e_j)_i = M_{i,j}`. -/
theorem m114_matVec_basisVec {N : Nat} (M : Fin N → Fin N → F) (i j : Fin N) :
    m114_matVec M (m114_basisVec j) i = M i j := by
  unfold m114_matVec m114_basisVec
  calc finSum N (fun k => M i k * (if j = k then (1 : F) else 0))
    _ = finSum N (fun k => if j = k then M i k else 0) := by
        apply finSum_congr
        intro k
        cases (inferInstance : Decidable (j = k)) with
        | isTrue h => rw [if_pos h, if_pos h, mul_one]
        | isFalse h => rw [if_neg h, if_neg h, mul_zero]
    _ = M i j := finSum_ite_eq N j (fun k => M i k)

/-- Fundamental symplectic adjoint identity on `2N` phase space:
    `ω_N(S z_1, S z_2) = ω_N(S_inv (S z_1), z_2)` for every block operator `S`. -/
theorem m114_omegaN_blockApply_adjoint {N : Nat} (S : m114_BlockMat2N F N)
    (z1 z2 : (Fin N → F) × (Fin N → F)) :
    m114_omegaN (m114_blockApply S z1) (m114_blockApply S z2) =
    m114_omegaN (m114_blockApply (m114_symplecticAdjoint S) (m114_blockApply S z1)) z2 := by
  have h_omega_dot : ∀ u v : (Fin N → F) × (Fin N → F),
      m114_omegaN u v = m114_phaseDot (m114_J_op u) v := by
    intro u v
    unfold m114_omegaN m114_phaseDot m114_J_op
    dsimp only []
    rw [m114_dot_neg_left, add_comm, ← sub_eq_add_neg]
  have h_phase_symm : ∀ u v : (Fin N → F) × (Fin N → F),
      m114_phaseDot u v = m114_phaseDot v u := by
    intro u v
    unfold m114_phaseDot
    rw [m114_dot_comm u.1 v.1, m114_dot_comm u.2 v.2]
  have h_phase_adj : ∀ (T : m114_BlockMat2N F N) (u v : (Fin N → F) × (Fin N → F)),
      m114_phaseDot (m114_blockApply T u) v =
      m114_phaseDot u (m114_blockApply (m114_blockTrans T) v) := by
    intro T u v
    unfold m114_phaseDot m114_blockApply m114_blockTrans
    dsimp only []
    rw [m114_dot_add_left, m114_dot_add_left,
        m114_dot_matVec_adjoint, m114_dot_matVec_adjoint,
        m114_dot_matVec_adjoint, m114_dot_matVec_adjoint,
        add_add_add_comm, ← m114_dot_add_right, ← m114_dot_add_right]
  have h_matVec_neg : ∀ (M : Fin N → Fin N → F) (x : Fin N → F) (i : Fin N),
      m114_matVec (m114_matNeg M) x i = m114_vecNeg (m114_matVec M x) i := by
    intro M x i
    unfold m114_matVec m114_matNeg m114_vecNeg
    calc finSum N (fun j => -(M i j) * x j)
      _ = finSum N (fun j => -(M i j * x j)) := finSum_congr (fun j => neg_mul _ _)
      _ = -(finSum N (fun j => M i j * x j)) := finSum_neg N _
  have h_matVec_vecNeg : ∀ (M : Fin N → Fin N → F) (x : Fin N → F) (i : Fin N),
      m114_matVec M (m114_vecNeg x) i = m114_vecNeg (m114_matVec M x) i := by
    intro M x i
    unfold m114_matVec m114_vecNeg
    calc finSum N (fun j => M i j * -(x j))
      _ = finSum N (fun j => -(M i j * x j)) := finSum_congr (fun j => mul_neg _ _)
      _ = -(finSum N (fun j => M i j * x j)) := finSum_neg N _
  have h_J_Sinv : ∀ (u : (Fin N → F) × (Fin N → F)) (i : Fin N),
      (m114_J_op (m114_blockApply (m114_symplecticAdjoint S) u)).1 i =
        (m114_blockApply (m114_blockTrans S) (m114_J_op u)).1 i ∧
      (m114_J_op (m114_blockApply (m114_symplecticAdjoint S) u)).2 i =
        (m114_blockApply (m114_blockTrans S) (m114_J_op u)).2 i := by
    intro u i
    unfold m114_J_op m114_blockApply m114_symplecticAdjoint m114_blockTrans
    dsimp only []
    constructor
    · change -(m114_matVec (m114_matNeg (m114_matTrans S.C)) u.1 i +
               m114_matVec (m114_matTrans S.A) u.2 i) =
             m114_matVec (m114_matTrans S.A) (m114_vecNeg u.2) i +
               m114_matVec (m114_matTrans S.C) u.1 i
      rw [h_matVec_neg, h_matVec_vecNeg]
      unfold m114_vecNeg
      rw [neg_add, neg_neg, add_comm]
    · change m114_matVec (m114_matTrans S.D) u.1 i +
               m114_matVec (m114_matNeg (m114_matTrans S.B)) u.2 i =
             m114_matVec (m114_matTrans S.B) (m114_vecNeg u.2) i +
               m114_matVec (m114_matTrans S.D) u.1 i
      rw [h_matVec_neg, h_matVec_vecNeg]
      unfold m114_vecNeg
      rw [add_comm]
  have h_phaseDot_congr_left : ∀ (u1 u2 v : (Fin N → F) × (Fin N → F)),
      (∀ i : Fin N, u1.1 i = u2.1 i ∧ u1.2 i = u2.2 i) →
      m114_phaseDot u1 v = m114_phaseDot u2 v := by
    intro u1 u2 v huv
    unfold m114_phaseDot dot
    have h1 : finSum N (fun i => u1.1 i * v.1 i) = finSum N (fun i => u2.1 i * v.1 i) :=
      finSum_congr (fun i => by rw [(huv i).1])
    have h2 : finSum N (fun i => u1.2 i * v.2 i) = finSum N (fun i => u2.2 i * v.2 i) :=
      finSum_congr (fun i => by rw [(huv i).2])
    rw [h1, h2]
  calc m114_omegaN (m114_blockApply S z1) (m114_blockApply S z2)
    _ = m114_phaseDot (m114_J_op (m114_blockApply S z1)) (m114_blockApply S z2) :=
        h_omega_dot _ _
    _ = m114_phaseDot (m114_blockApply (m114_blockTrans S) (m114_J_op (m114_blockApply S z1))) z2 := by
        rw [h_phase_symm (m114_J_op (m114_blockApply S z1)) (m114_blockApply S z2),
            h_phase_adj S z2 (m114_J_op (m114_blockApply S z1)),
            h_phase_symm z2 _]
    _ = m114_phaseDot (m114_J_op (m114_blockApply (m114_symplecticAdjoint S) (m114_blockApply S z1))) z2 :=
        h_phaseDot_congr_left _ _ z2 (fun i => ⟨(h_J_Sinv _ i).1.symm, (h_J_Sinv _ i).2.symm⟩)
    _ = m114_omegaN (m114_blockApply (m114_symplecticAdjoint S) (m114_blockApply S z1)) z2 :=
        (h_omega_dot _ _).symm

/-- **Theorem 114.3 (`invented_m114_symplectic_group_sp2n_composition_and_explicit_inverse_closure`)**:
    Multi-Port `Sp(2N, F)` Group Composition & Explicit Symplectic Adjoint Inverse Theorem:
    1. Composition of any two symplectic `2N × 2N` block operators in `Sp(2N, F)` is symplectic.
    2. The explicit symplectic adjoint `S_inv = [[D^T, -B^T], [-C^T, A^T]]` equals `- J_op ∘ S^T ∘ J_op` componentwise.
    3. `S` satisfies the exact block symplectic identities (`A^T C = C^T A`, `B^T D = D^T B`,
       `A^T D - C^T B = I_N`) **if and only if** `S_inv ∘ S = id` componentwise, and **if and only if** `S ∈ Sp(2N, F)`. -/
theorem invented_m114_symplectic_group_sp2n_composition_and_explicit_inverse_closure
    {N : Nat} (S S1 S2 : m114_BlockMat2N F N) :
    (m114_IsSymplectic2N S1 → m114_IsSymplectic2N S2 →
      m114_IsSymplectic2N (m114_blockComp S1 S2)) ∧
    (∀ (z : (Fin N → F) × (Fin N → F)) (i : Fin N),
      (m114_blockApply (m114_symplecticAdjoint S) z).1 i =
        (m114_phaseNeg (m114_J_op (m114_blockApply (m114_blockTrans S) (m114_J_op z)))).1 i ∧
      (m114_blockApply (m114_symplecticAdjoint S) z).2 i =
        (m114_phaseNeg (m114_J_op (m114_blockApply (m114_blockTrans S) (m114_J_op z)))).2 i) ∧
    (m114_BlockSymplecticIdentities S ↔
      ∀ (z : (Fin N → F) × (Fin N → F)) (i : Fin N),
        (m114_blockApply (m114_symplecticAdjoint S) (m114_blockApply S z)).1 i = z.1 i ∧
        (m114_blockApply (m114_symplecticAdjoint S) (m114_blockApply S z)).2 i = z.2 i) ∧
    (m114_IsSymplectic2N S ↔ m114_BlockSymplecticIdentities S) := by
  have h_omegaN_congr : ∀ (u1 u2 v1 v2 : (Fin N → F) × (Fin N → F)),
      (∀ i : Fin N, u1.1 i = u2.1 i ∧ u1.2 i = u2.2 i) →
      (∀ i : Fin N, v1.1 i = v2.1 i ∧ v1.2 i = v2.2 i) →
      m114_omegaN u1 v1 = m114_omegaN u2 v2 := by
    intro u1 u2 v1 v2 hu hv
    unfold m114_omegaN dot
    have h1 : finSum N (fun i => u1.1 i * v1.2 i) = finSum N (fun i => u2.1 i * v2.2 i) :=
      finSum_congr (fun i => by rw [(hu i).1, (hv i).2])
    have h2 : finSum N (fun i => u1.2 i * v1.1 i) = finSum N (fun i => u2.2 i * v2.1 i) :=
      finSum_congr (fun i => by rw [(hu i).2, (hv i).1])
    rw [h1, h2]
  have h_matVec_add : ∀ (M K : Fin N → Fin N → F) (x : Fin N → F) (i : Fin N),
      m114_matVec (m114_matAdd M K) x i = m114_vecAdd (m114_matVec M x) (m114_matVec K x) i := by
    intro M K x i
    unfold m114_matVec m114_matAdd m114_vecAdd
    calc finSum N (fun j => (M i j + K i j) * x j)
      _ = finSum N (fun j => M i j * x j + K i j * x j) := finSum_congr (fun j => add_mul _ _ _)
      _ = finSum N (fun j => M i j * x j) + finSum N (fun j => K i j * x j) := finSum_add N _ _
  have h_matVec_vecAdd : ∀ (M : Fin N → Fin N → F) (x y : Fin N → F) (i : Fin N),
      m114_matVec M (m114_vecAdd x y) i = m114_vecAdd (m114_matVec M x) (m114_matVec M y) i := by
    intro M x y i
    unfold m114_matVec m114_vecAdd
    calc finSum N (fun j => M i j * (x j + y j))
      _ = finSum N (fun j => M i j * x j + M i j * y j) := finSum_congr (fun j => mul_add _ _ _)
      _ = finSum N (fun j => M i j * x j) + finSum N (fun j => M i j * y j) := finSum_add N _ _
  have h_comp_apply : ∀ (T1 T2 : m114_BlockMat2N F N) (z : (Fin N → F) × (Fin N → F)) (i : Fin N),
      (m114_blockApply (m114_blockComp T1 T2) z).1 i =
        (m114_blockApply T1 (m114_blockApply T2 z)).1 i ∧
      (m114_blockApply (m114_blockComp T1 T2) z).2 i =
        (m114_blockApply T1 (m114_blockApply T2 z)).2 i := by
    intro T1 T2 z i
    unfold m114_blockApply m114_blockComp
    dsimp only []
    constructor
    · change m114_matVec (m114_matAdd (m114_matMul T1.A T2.A) (m114_matMul T1.B T2.C)) z.1 i +
               m114_matVec (m114_matAdd (m114_matMul T1.A T2.B) (m114_matMul T1.B T2.D)) z.2 i =
             m114_matVec T1.A (m114_vecAdd (m114_matVec T2.A z.1) (m114_matVec T2.B z.2)) i +
               m114_matVec T1.B (m114_vecAdd (m114_matVec T2.C z.1) (m114_matVec T2.D z.2)) i
      rw [h_matVec_add, h_matVec_add, h_matVec_vecAdd, h_matVec_vecAdd]
      unfold m114_vecAdd
      rw [← m114_matVec_comp, ← m114_matVec_comp, ← m114_matVec_comp, ← m114_matVec_comp]
      exact add_add_add_comm _ _ _ _
    · change m114_matVec (m114_matAdd (m114_matMul T1.C T2.A) (m114_matMul T1.D T2.C)) z.1 i +
               m114_matVec (m114_matAdd (m114_matMul T1.C T2.B) (m114_matMul T1.D T2.D)) z.2 i =
             m114_matVec T1.C (m114_vecAdd (m114_matVec T2.A z.1) (m114_matVec T2.B z.2)) i +
               m114_matVec T1.D (m114_vecAdd (m114_matVec T2.C z.1) (m114_matVec T2.D z.2)) i
      rw [h_matVec_add, h_matVec_add, h_matVec_vecAdd, h_matVec_vecAdd]
      unfold m114_vecAdd
      rw [← m114_matVec_comp, ← m114_matVec_comp, ← m114_matVec_comp, ← m114_matVec_comp]
      exact add_add_add_comm _ _ _ _
  have h_closure : m114_IsSymplectic2N S1 → m114_IsSymplectic2N S2 →
      m114_IsSymplectic2N (m114_blockComp S1 S2) := by
    intro h1 h2 z1 z2
    rw [h_omegaN_congr _ _ _ _ (h_comp_apply S1 S2 z1) (h_comp_apply S1 S2 z2), h1, h2]
  have h_adj_formula : ∀ (z : (Fin N → F) × (Fin N → F)) (i : Fin N),
      (m114_blockApply (m114_symplecticAdjoint S) z).1 i =
        (m114_phaseNeg (m114_J_op (m114_blockApply (m114_blockTrans S) (m114_J_op z)))).1 i ∧
      (m114_blockApply (m114_symplecticAdjoint S) z).2 i =
        (m114_phaseNeg (m114_J_op (m114_blockApply (m114_blockTrans S) (m114_J_op z)))).2 i := by
    intro z i
    unfold m114_blockApply m114_symplecticAdjoint m114_blockTrans m114_phaseNeg m114_J_op
    dsimp only []
    constructor
    · unfold m114_vecAdd m114_vecNeg m114_matVec m114_matNeg m114_matTrans
      dsimp only []
      have h1 : finSum N (fun j => -(S.B j i) * z.2 j) =
                finSum N (fun j => S.B j i * -(z.2 j)) :=
        finSum_congr (fun j => by rw [neg_mul, mul_neg])
      rw [h1, add_comm, neg_neg]
    · unfold m114_vecAdd m114_vecNeg m114_matVec m114_matNeg m114_matTrans
      dsimp only []
      have h1 : finSum N (fun j => -(S.C j i) * z.1 j) =
                -(finSum N (fun j => S.C j i * z.1 j)) := by
        rw [← finSum_neg]
        exact finSum_congr (fun j => neg_mul _ _)
      have h2 : finSum N (fun j => S.A j i * -(z.2 j)) =
                -(finSum N (fun j => S.A j i * z.2 j)) := by
        rw [← finSum_neg]
        exact finSum_congr (fun j => mul_neg _ _)
      rw [h1, h2, neg_add, neg_neg, add_comm]
  have h_matMul_neg_left : ∀ (M K : Fin N → Fin N → F) (i j : Fin N),
      m114_matMul (m114_matNeg M) K i j = -(m114_matMul M K i j) := by
    intro M K i j
    unfold m114_matMul m114_matNeg
    rw [← finSum_neg]
    exact finSum_congr (fun k => neg_mul _ _)
  have h_matVec_congr_mat : ∀ (M1 M2 : Fin N → Fin N → F) (x : Fin N → F) (i : Fin N),
      (∀ j : Fin N, M1 i j = M2 i j) → m114_matVec M1 x i = m114_matVec M2 x i := by
    intro M1 M2 x i hM
    unfold m114_matVec
    exact finSum_congr (fun j => by rw [hM j])
  have h_matVec_zero : ∀ (x : Fin N → F) (i : Fin N), m114_matVec (m114_matZero N) x i = 0 := by
    intro x i
    unfold m114_matVec m114_matZero
    calc finSum N (fun j => (0 : F) * x j)
      _ = finSum N (fun _ => (0 : F)) := finSum_congr (fun j => zero_mul (x j))
      _ = 0 := finSum_zero N
  have h_matVec_zero_arg : ∀ (M : Fin N → Fin N → F) (i : Fin N),
      m114_matVec M m114_vecZero i = 0 := by
    intro M i
    unfold m114_matVec m114_vecZero
    calc finSum N (fun j => M i j * (0 : F))
      _ = finSum N (fun _ => (0 : F)) := finSum_congr (fun j => mul_zero (M i j))
      _ = 0 := finSum_zero N
  have h_ident_iff_inv :
      m114_BlockSymplecticIdentities S ↔
      ∀ (z : (Fin N → F) × (Fin N → F)) (i : Fin N),
        (m114_blockApply (m114_symplecticAdjoint S) (m114_blockApply S z)).1 i = z.1 i ∧
        (m114_blockApply (m114_symplecticAdjoint S) (m114_blockApply S z)).2 i = z.2 i := by
    let K := m114_blockComp (m114_symplecticAdjoint S) S
    have hKA : ∀ i j : Fin N, K.A i j =
        m114_matSub (m114_matMul (m114_matTrans S.D) S.A)
          (m114_matMul (m114_matTrans S.B) S.C) i j := by
      intro i j
      show m114_matMul (m114_matTrans S.D) S.A i j +
             m114_matMul (m114_matNeg (m114_matTrans S.B)) S.C i j = _
      rw [h_matMul_neg_left]
      exact (sub_eq_add_neg _ _).symm
    have hKB : ∀ i j : Fin N, K.B i j =
        m114_matSub (m114_matMul (m114_matTrans S.D) S.B)
          (m114_matMul (m114_matTrans S.B) S.D) i j := by
      intro i j
      show m114_matMul (m114_matTrans S.D) S.B i j +
             m114_matMul (m114_matNeg (m114_matTrans S.B)) S.D i j = _
      rw [h_matMul_neg_left]
      exact (sub_eq_add_neg _ _).symm
    have hKC : ∀ i j : Fin N, K.C i j =
        m114_matSub (m114_matMul (m114_matTrans S.A) S.C)
          (m114_matMul (m114_matTrans S.C) S.A) i j := by
      intro i j
      show m114_matMul (m114_matNeg (m114_matTrans S.C)) S.A i j +
             m114_matMul (m114_matTrans S.A) S.C i j = _
      rw [h_matMul_neg_left]
      unfold m114_matSub
      rw [add_comm, ← sub_eq_add_neg]
    have hKD : ∀ i j : Fin N, K.D i j =
        m114_matSub (m114_matMul (m114_matTrans S.A) S.D)
          (m114_matMul (m114_matTrans S.C) S.B) i j := by
      intro i j
      show m114_matMul (m114_matNeg (m114_matTrans S.C)) S.B i j +
             m114_matMul (m114_matTrans S.A) S.D i j = _
      rw [h_matMul_neg_left]
      unfold m114_matSub
      rw [add_comm, ← sub_eq_add_neg]
    have hKA_trans : ∀ i j : Fin N, K.A i j = K.D j i := by
      intro i j
      rw [hKA i j, hKD j i]
      unfold m114_matSub m114_matMul m114_matTrans
      have h1 : finSum N (fun k => S.D k i * S.A k j) = finSum N (fun k => S.A k j * S.D k i) :=
        finSum_congr (fun k => mul_comm _ _)
      have h2 : finSum N (fun k => S.B k i * S.C k j) = finSum N (fun k => S.C k j * S.B k i) :=
        finSum_congr (fun k => mul_comm _ _)
      rw [h1, h2]
    constructor
    · intro h_id z i
      rcases h_id with ⟨hAC, hBD, hAD⟩
      have hKB0 : ∀ r c : Fin N, K.B r c = m114_matZero N r c := by
        intro r c
        rw [hKB r c]
        unfold m114_matSub m114_matZero
        rw [hBD r c]
        exact sub_self _
      have hKC0 : ∀ r c : Fin N, K.C r c = m114_matZero N r c := by
        intro r c
        rw [hKC r c]
        unfold m114_matSub m114_matZero
        rw [hAC r c]
        exact sub_self _
      have hKDI : ∀ r c : Fin N, K.D r c = m114_matId N r c := by
        intro r c
        rw [hKD r c]
        exact hAD r c
      have hKAI : ∀ r c : Fin N, K.A r c = m114_matId N r c := by
        intro r c
        rw [hKA_trans r c, hKDI c r]
        unfold m114_matId
        cases (inferInstance : Decidable (r = c)) with
        | isTrue h => rw [if_pos h, if_pos h.symm]
        | isFalse h =>
          have hcr : c ≠ r := fun h' => h h'.symm
          rw [if_neg hcr, if_neg h]
      constructor
      · rw [← (h_comp_apply (m114_symplecticAdjoint S) S z i).1]
        change m114_matVec K.A z.1 i + m114_matVec K.B z.2 i = z.1 i
        rw [h_matVec_congr_mat K.A (m114_matId N) z.1 i (hKAI i),
            h_matVec_congr_mat K.B (m114_matZero N) z.2 i (hKB0 i),
            m114_matVec_id z.1 i, h_matVec_zero z.2 i, add_zero]
      · rw [← (h_comp_apply (m114_symplecticAdjoint S) S z i).2]
        change m114_matVec K.C z.1 i + m114_matVec K.D z.2 i = z.2 i
        rw [h_matVec_congr_mat K.C (m114_matZero N) z.1 i (hKC0 i),
            h_matVec_congr_mat K.D (m114_matId N) z.2 i (hKDI i),
            h_matVec_zero z.1 i, m114_matVec_id z.2 i, zero_add]
    · intro h_all
      have hK_all : ∀ (z : (Fin N → F) × (Fin N → F)) (i : Fin N),
          (m114_blockApply K z).1 i = z.1 i ∧ (m114_blockApply K z).2 i = z.2 i := by
        intro z i
        exact ⟨(h_comp_apply (m114_symplecticAdjoint S) S z i).1.trans (h_all z i).1,
               (h_comp_apply (m114_symplecticAdjoint S) S z i).2.trans (h_all z i).2⟩
      have hAC : ∀ i j : Fin N,
          m114_matMul (m114_matTrans S.A) S.C i j = m114_matMul (m114_matTrans S.C) S.A i j := by
        intro i j
        have hz2 : (m114_blockApply K (m114_basisVec j, m114_vecZero)).2 i = (0 : F) :=
          (hK_all (m114_basisVec j, m114_vecZero) i).2
        unfold m114_blockApply at hz2
        dsimp only [] at hz2
        unfold m114_vecAdd at hz2
        rw [h_matVec_zero_arg K.D i, add_zero, m114_matVec_basisVec, hKC i j] at hz2
        exact sub_eq_zero_iff.mp hz2
      have hBD : ∀ i j : Fin N,
          m114_matMul (m114_matTrans S.B) S.D i j = m114_matMul (m114_matTrans S.D) S.B i j := by
        intro i j
        have hz1 : (m114_blockApply K (m114_vecZero, m114_basisVec j)).1 i = (0 : F) :=
          (hK_all (m114_vecZero, m114_basisVec j) i).1
        unfold m114_blockApply at hz1
        dsimp only [] at hz1
        unfold m114_vecAdd at hz1
        rw [h_matVec_zero_arg K.A i, zero_add, m114_matVec_basisVec, hKB i j] at hz1
        exact (sub_eq_zero_iff.mp hz1).symm
      have hAD : ∀ i j : Fin N,
          m114_matSub (m114_matMul (m114_matTrans S.A) S.D)
            (m114_matMul (m114_matTrans S.C) S.B) i j = m114_matId N i j := by
        intro i j
        have hz2 : (m114_blockApply K (m114_vecZero, m114_basisVec j)).2 i = m114_basisVec j i :=
          (hK_all (m114_vecZero, m114_basisVec j) i).2
        unfold m114_blockApply at hz2
        dsimp only [] at hz2
        unfold m114_vecAdd at hz2
        rw [h_matVec_zero_arg K.C i, zero_add, m114_matVec_basisVec, hKD i j] at hz2
        rw [hz2]
        unfold m114_basisVec m114_matId
        cases (inferInstance : Decidable (i = j)) with
        | isTrue h => rw [if_pos h.symm, if_pos h]
        | isFalse h =>
          have hji : j ≠ i := fun h' => h h'.symm
          rw [if_neg hji, if_neg h]
      exact ⟨hAC, hBD, hAD⟩
  have h_symp_iff_inv :
      m114_IsSymplectic2N S ↔
      ∀ (z : (Fin N → F) × (Fin N → F)) (i : Fin N),
        (m114_blockApply (m114_symplecticAdjoint S) (m114_blockApply S z)).1 i = z.1 i ∧
        (m114_blockApply (m114_symplecticAdjoint S) (m114_blockApply S z)).2 i = z.2 i := by
    constructor
    · intro h_symp z j
      let w := m114_blockApply (m114_symplecticAdjoint S) (m114_blockApply S z)
      have hw_om : ∀ z2, m114_omegaN w z2 = m114_omegaN z z2 := by
        intro z2
        rw [← m114_omegaN_blockApply_adjoint S z z2]
        exact h_symp z z2
      have h_dot_basis : ∀ (x : Fin N → F) (k : Fin N), dot x (m114_basisVec k) = x k := by
        intro x k
        unfold dot m114_basisVec
        calc finSum N (fun m => x m * (if k = m then (1 : F) else 0))
          _ = finSum N (fun m => if k = m then x m else 0) := by
              apply finSum_congr
              intro m
              cases (inferInstance : Decidable (k = m)) with
              | isTrue h => rw [if_pos h, if_pos h, mul_one]
              | isFalse h => rw [if_neg h, if_neg h, mul_zero]
          _ = x k := finSum_ite_eq N k x
      have h_dot_zero : ∀ x : Fin N → F, dot x m114_vecZero = 0 :=
        fun x => dot_zero_right x m114_vecZero (fun _ => rfl)
      constructor
      · have h1 := hw_om (m114_vecZero, m114_basisVec j)
        unfold m114_omegaN at h1
        dsimp only [] at h1
        rw [h_dot_basis w.1 j, h_dot_zero w.2, sub_zero,
            h_dot_basis z.1 j, h_dot_zero z.2, sub_zero] at h1
        exact h1
      · have h2 := hw_om (m114_basisVec j, m114_vecZero)
        unfold m114_omegaN at h2
        dsimp only [] at h2
        rw [h_dot_zero w.1, h_dot_basis w.2 j,
            h_dot_zero z.1, h_dot_basis z.2 j,
            sub_eq_add_neg 0 (w.2 j), zero_add,
            sub_eq_add_neg 0 (z.2 j), zero_add] at h2
        calc w.2 j
          _ = -(-(w.2 j)) := (neg_neg (w.2 j)).symm
          _ = -(-(z.2 j)) := by rw [h2]
          _ = z.2 j := neg_neg (z.2 j)
    · intro h_inv z1 z2
      rw [m114_omegaN_blockApply_adjoint S z1 z2]
      exact h_omegaN_congr _ z1 z2 z2 (h_inv z1) (fun _ => ⟨rfl, rfl⟩)
  exact ⟨h_closure, h_adj_formula, h_ident_iff_inv, h_symp_iff_inv.trans h_ident_iff_inv.symm⟩

/-! ### 114.4 Single-Mode `Sp(2, F) = SL(2, F)` Equivalence & Parametric Degenerate Squeezing -/

/-- Single-mode 2D canonical symplectic area form `ω_1((q_1, p_1), (q_2, p_2)) = q_1 p_2 - p_1 q_2`. -/
def m114_omega1 (z1 z2 : F × F) : F :=
  z1.1 * z2.2 - z1.2 * z2.1

/-- `2 × 2` single-mode phase-space linear operator `[[a, b], [c, d]]`. -/
def m114_mat2Apply (a b c d : F) (z : F × F) : F × F :=
  (a * z.1 + b * z.2, c * z.1 + d * z.2)

/-- Determinant `a d - b c` of a `2 × 2` single-mode phase-space matrix. -/
def m114_det2 (a b c d : F) : F :=
  a * d - b * c

/-- **Theorem 114.4 (`invented_m114_sp2_symplectic_iff_unit_determinant_sl2_equivalence`)**:
    Single-Mode `Sp(2, F) = SL(2, F)` Liouville Phase-Space Area Conservation Theorem:
    1. Every `2 × 2` linear operator scales `ω_1` identically by its determinant `a d - b c`.
    2. `[[a, b], [c, d]]` preserves `m114_omega1` on all phase-space pairs `z1, z2`
       **if and only if** `a * d - b * c = 1`. -/
theorem invented_m114_sp2_symplectic_iff_unit_determinant_sl2_equivalence
    (a b c d : F) :
    (∀ z1 z2 : F × F,
      m114_omega1 (m114_mat2Apply a b c d z1) (m114_mat2Apply a b c d z2) =
      (a * d - b * c) * m114_omega1 z1 z2) ∧
    ((∀ z1 z2 : F × F,
      m114_omega1 (m114_mat2Apply a b c d z1) (m114_mat2Apply a b c d z2) =
      m114_omega1 z1 z2) ↔ a * d - b * c = 1) := by
  have h_cancel_left : ∀ P Q R : F, (P + Q) - (P + R) = Q - R := by
    intro P Q R
    calc (P + Q) - (P + R)
      _ = (P - P) + (Q - R) := by
          rw [sub_add_sub_comm P P Q R]
      _ = Q - R := by rw [sub_self, zero_add]
  have h_scale : ∀ z1 z2 : F × F,
      m114_omega1 (m114_mat2Apply a b c d z1) (m114_mat2Apply a b c d z2) =
      (a * d - b * c) * m114_omega1 z1 z2 := by
    intro z1 z2
    unfold m114_omega1 m114_mat2Apply
    dsimp only []
    have h1 : (a * z1.1 + b * z1.2) * (c * z2.1 + d * z2.2) =
        ((a * z1.1) * (c * z2.1) + (b * z1.2) * (d * z2.2)) +
        ((a * d) * (z1.1 * z2.2) + (b * c) * (z1.2 * z2.1)) := by
      rw [add_mul, mul_add, mul_add, add_add_add_comm]
      have ha1 : (a * z1.1) * (d * z2.2) = (a * d) * (z1.1 * z2.2) :=
        mul_mul_mul_comm a z1.1 d z2.2
      have hb1 : (b * z1.2) * (c * z2.1) = (b * c) * (z1.2 * z2.1) :=
        mul_mul_mul_comm b z1.2 c z2.1
      rw [ha1, hb1,
          add_comm ((a * d) * (z1.1 * z2.2)) ((b * z1.2) * (d * z2.2)),
          add_add_add_comm ((a * z1.1) * (c * z2.1)) ((b * c) * (z1.2 * z2.1))
            ((b * z1.2) * (d * z2.2)) ((a * d) * (z1.1 * z2.2)),
          add_comm ((b * c) * (z1.2 * z2.1)) ((a * d) * (z1.1 * z2.2))]
    have h2 : (c * z1.1 + d * z1.2) * (a * z2.1 + b * z2.2) =
        ((a * z1.1) * (c * z2.1) + (b * z1.2) * (d * z2.2)) +
        ((b * c) * (z1.1 * z2.2) + (a * d) * (z1.2 * z2.1)) := by
      rw [add_mul, mul_add, mul_add]
      have hc1 : (c * z1.1) * (a * z2.1) = (a * z1.1) * (c * z2.1) := by
        rw [mul_mul_mul_comm c z1.1 a z2.1, mul_comm c a, mul_mul_mul_comm a c z1.1 z2.1]
      have hd1 : (d * z1.2) * (b * z2.2) = (b * z1.2) * (d * z2.2) := by
        rw [mul_mul_mul_comm d z1.2 b z2.2, mul_comm d b, mul_mul_mul_comm b d z1.2 z2.2]
      have hc2 : (c * z1.1) * (b * z2.2) = (b * c) * (z1.1 * z2.2) := by
        rw [mul_mul_mul_comm c z1.1 b z2.2, mul_comm c b]
      have hd2 : (d * z1.2) * (a * z2.1) = (a * d) * (z1.2 * z2.1) := by
        rw [mul_mul_mul_comm d z1.2 a z2.1, mul_comm d a]
      rw [hc1, hd1, hc2, hd2, add_add_add_comm,
          add_comm ((b * c) * (z1.1 * z2.2)) ((b * z1.2) * (d * z2.2)),
          add_add_add_comm ((a * z1.1) * (c * z2.1)) ((a * d) * (z1.2 * z2.1))
            ((b * z1.2) * (d * z2.2)) ((b * c) * (z1.1 * z2.2)),
          add_comm ((a * d) * (z1.2 * z2.1)) ((b * c) * (z1.1 * z2.2))]
    rw [h1, h2, h_cancel_left]
    calc ((a * d) * (z1.1 * z2.2) + (b * c) * (z1.2 * z2.1)) -
          ((b * c) * (z1.1 * z2.2) + (a * d) * (z1.2 * z2.1))
      _ = ((a * d) * (z1.1 * z2.2) - (b * c) * (z1.1 * z2.2)) +
          ((b * c) * (z1.2 * z2.1) - (a * d) * (z1.2 * z2.1)) := by
          rw [sub_add_sub_comm]
      _ = (a * d - b * c) * (z1.1 * z2.2) - (a * d - b * c) * (z1.2 * z2.1) := by
          rw [← sub_mul, ← sub_mul, ← neg_sub (a * d) (b * c), neg_mul, ← sub_eq_add_neg]
      _ = (a * d - b * c) * (z1.1 * z2.2 - z1.2 * z2.1) := (mul_sub _ _ _).symm
  refine ⟨h_scale, ?_⟩
  constructor
  · intro h_pres
    have h01 := h_pres (1, 0) (0, 1)
    rw [h_scale (1, 0) (0, 1)] at h01
    have hom01 : m114_omega1 (1, (0 : F)) (0, 1) = 1 := by
      unfold m114_omega1
      dsimp only []
      rw [mul_one, zero_mul, sub_zero]
    rw [hom01, mul_one] at h01
    exact h01
  · intro h_det z1 z2
    rw [h_scale, h_det, one_mul]

/-- Degenerate single-mode parametric squeezing map `(q, p) ↦ (q / r, r * p)`. -/
def m114_singleModeSqueeze (r : F) (z : F × F) : F × F :=
  (z.1 / r, r * z.2)

/-- **Theorem 114.5 (`invented_m114_single_mode_parametric_squeezing_below_vacuum_and_uncertainty_invariance`)**:
    Under single-mode degenerate Josephson parametric squeezing `(q', p') = (q / r, r * p)` (`r > 1`)
    acting on a vacuum / minimum-uncertainty input of variance `V_vac > 0`:
    1. The squeezing map lies in `Sp(2, F)` (`ω_1(z_1', z_2') = ω_1(z_1, z_2)`),
    2. Signal quadrature variance drops strictly below vacuum: `0 < V_vac / sq r < V_vac`,
    3. Conjugate anti-squeezed variance expands strictly above vacuum: `V_vac < sq r * V_vac`, and
    4. The Heisenberg–Robertson uncertainty product `(V_vac / sq r) * (sq r * V_vac) = sq V_vac` is 100% invariant. -/
theorem invented_m114_single_mode_parametric_squeezing_below_vacuum_and_uncertainty_invariance
    (r V_vac : F) (hr : (1 : F) < r) (hV : (0 : F) < V_vac) :
    (∀ z1 z2 : F × F,
      m114_omega1 (m114_singleModeSqueeze r z1) (m114_singleModeSqueeze r z2) =
      m114_omega1 z1 z2) ∧
    (0 : F) < V_vac / sq r ∧
    V_vac / sq r < V_vac ∧
    V_vac < sq r * V_vac ∧
    (V_vac / sq r) * (sq r * V_vac) = sq V_vac := by
  have hr_pos : (0 : F) < r := OrderedField.lt_trans OrderedField.zero_lt_one hr
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have h_sqr_gt1 : (1 : F) < sq r := m114_one_lt_sq_of_one_lt hr
  have h_sqr_pos : (0 : F) < sq r := OrderedField.lt_trans OrderedField.zero_lt_one h_sqr_gt1
  have h_sqr_ne : sq r ≠ 0 := ne_of_gt h_sqr_pos
  have h_sp2 : ∀ z1 z2 : F × F,
      m114_omega1 (m114_singleModeSqueeze r z1) (m114_singleModeSqueeze r z2) =
      m114_omega1 z1 z2 := by
    intro z1 z2
    have h_mat : ∀ z : F × F, m114_singleModeSqueeze r z = m114_mat2Apply (inv r) 0 0 r z := by
      intro z
      unfold m114_singleModeSqueeze m114_mat2Apply
      apply Prod.ext
      · dsimp only []
        rw [zero_mul, add_zero, div_eq_mul_inv, mul_comm]
      · dsimp only []
        rw [zero_mul, zero_add]
    rw [h_mat z1, h_mat z2]
    apply (invented_m114_sp2_symplectic_iff_unit_determinant_sl2_equivalence (inv r) 0 0 r).2.mpr
    rw [inv_mul_cancel hr_ne, zero_mul, sub_zero]
  have h_pos : (0 : F) < V_vac / sq r := div_pos hV h_sqr_pos
  have h_anti : V_vac < sq r * V_vac := by
    have hm := mul_lt_mul_of_pos_right h_sqr_gt1 hV
    rw [one_mul] at hm
    exact hm
  have h_sub : V_vac / sq r < V_vac := by
    apply (m114_div_lt_iff_lt_mul h_sqr_pos).mpr
    rw [mul_comm V_vac (sq r)]
    exact h_anti
  have h_prod : (V_vac / sq r) * (sq r * V_vac) = sq V_vac := by
    rw [← mul_assoc (V_vac / sq r) (sq r) V_vac, div_mul_cancel V_vac h_sqr_ne]
    rfl
  exact ⟨h_sp2, h_pos, h_sub, h_anti, h_prod⟩

/-! ### 114.5 Two-Mode Bogoliubov `JTWPA` Amplifier, `Sp(4, F)` Closure, Caves Limit, & EPR Entanglement -/

/-- Explicit 4D two-mode phase-space state `(q_s, p_s, q_i, p_i)` for signal `s` and idler `i`. -/
structure m114_TwoModePhase (F : Type u) where
  q_s : F
  p_s : F
  q_i : F
  p_i : F

/-- Canonical two-mode `Sp(4, F)` symplectic bilinear form
    `ω_2(z_1, z_2) = (q_{s1} p_{s2} - p_{s1} q_{s2}) + (q_{i1} p_{i2} - p_{i1} q_{i2})`. -/
def m114_omega2 (z1 z2 : m114_TwoModePhase F) : F :=
  (z1.q_s * z2.p_s - z1.p_s * z2.q_s) + (z1.q_i * z2.p_i - z1.p_i * z2.q_i)

/-- Non-degenerate two-mode Josephson Traveling-Wave Parametric Amplifier (`JPA` / `JTWPA`)
    Bogoliubov phase-space map (`SU(1, 1) ⊂ Sp(4, F)` when `sq u - sq v = 1`). -/
def m114_jtwpaBogoliubov (u v : F) (z : m114_TwoModePhase F) : m114_TwoModePhase F where
  q_s := u * z.q_s + v * z.q_i
  p_s := u * z.p_s - v * z.p_i
  q_i := u * z.q_i + v * z.q_s
  p_i := u * z.p_i - v * z.p_s

/-- Output signal quadrature noise variance `V_out = u^2 V_s + v^2 V_i` for uncorrelated signal/idler inputs. -/
def m114_jtwpaOutputVariance (u v V_s V_i : F) : F :=
  sq u * V_s + sq v * V_i

/-- Universal `4 × 4` Bogoliubov symplectic scaling law:
    `ω_2(B(u, v) z_1, B(u, v) z_2) = (sq u - sq v) * ω_2(z_1, z_2)` for all `u, v` and 4D vectors `z_1, z_2`. -/
theorem m114_omega2_jtwpaBogoliubov_scale (u v : F) (z1 z2 : m114_TwoModePhase F) :
    m114_omega2 (m114_jtwpaBogoliubov u v z1) (m114_jtwpaBogoliubov u v z2) =
    (sq u - sq v) * m114_omega2 z1 z2 := by
  have h_sub_swap : ∀ A X Y B : F, (A - X) + (Y - B) = (A - B) + (Y - X) := by
    intro A X Y B
    rw [sub_add_sub_comm A X Y B, add_comm X B, ← sub_add_sub_comm A B Y X]
  have h_pair : ∀ a1 b1 c2 d2 : F,
      (u * a1 + v * b1) * (u * c2 - v * d2) + (u * b1 + v * a1) * (u * d2 - v * c2) =
      (sq u - sq v) * (a1 * c2 + b1 * d2) := by
    intro a1 b1 c2 d2
    have p1 : (u * a1 + v * b1) * (u * c2 - v * d2) =
        (sq u * (a1 * c2) - sq v * (b1 * d2)) +
        ((u * v) * (b1 * c2) - (u * v) * (a1 * d2)) := by
      unfold sq
      rw [add_mul, mul_sub, mul_sub,
          mul_mul_mul_comm u a1 u c2, mul_mul_mul_comm u a1 v d2,
          mul_mul_mul_comm v b1 u c2, mul_mul_mul_comm v b1 v d2,
          mul_comm v u]
      exact h_sub_swap ((u * u) * (a1 * c2)) ((u * v) * (a1 * d2))
        ((u * v) * (b1 * c2)) ((v * v) * (b1 * d2))
    have p2 : (u * b1 + v * a1) * (u * d2 - v * c2) =
        (sq u * (b1 * d2) - sq v * (a1 * c2)) +
        ((u * v) * (a1 * d2) - (u * v) * (b1 * c2)) := by
      unfold sq
      rw [add_mul, mul_sub, mul_sub,
          mul_mul_mul_comm u b1 u d2, mul_mul_mul_comm u b1 v c2,
          mul_mul_mul_comm v a1 u d2, mul_mul_mul_comm v a1 v c2,
          mul_comm v u]
      exact h_sub_swap ((u * u) * (b1 * d2)) ((u * v) * (b1 * c2))
        ((u * v) * (a1 * d2)) ((v * v) * (a1 * c2))
    have h_cross_zero :
        ((u * v) * (b1 * c2) - (u * v) * (a1 * d2)) +
        ((u * v) * (a1 * d2) - (u * v) * (b1 * c2)) = 0 := by
      rw [sub_add_sub_cancel, sub_self]
    rw [p1, p2, add_add_add_comm, h_cross_zero, add_zero, sub_add_sub_comm,
        add_comm (sq v * (b1 * d2)) (sq v * (a1 * c2)),
        ← mul_add (sq u), ← mul_add (sq v), ← sub_mul]
  unfold m114_omega2 m114_jtwpaBogoliubov
  dsimp only []
  rw [sub_add_sub_comm, sub_add_sub_comm (z1.q_s * z2.p_s)]
  have h_first := h_pair z1.q_s z1.q_i z2.p_s z2.p_i
  have h_second :
      (u * z1.p_s - v * z1.p_i) * (u * z2.q_s + v * z2.q_i) +
      (u * z1.p_i - v * z1.p_s) * (u * z2.q_i + v * z2.q_s) =
      (sq u - sq v) * (z1.p_s * z2.q_s + z1.p_i * z2.q_i) := by
    rw [mul_comm (u * z1.p_s - v * z1.p_i), mul_comm (u * z1.p_i - v * z1.p_s),
        h_pair z2.q_s z2.q_i z1.p_s z1.p_i,
        mul_comm z2.q_s z1.p_s, mul_comm z2.q_i z1.p_i]
  rw [h_first, h_second, ← mul_sub]

/-- **Theorem 114.6 (`invented_m114_two_mode_bogoliubov_jtwpa_symplectic_commutator_and_caves_added_noise`)**:
    Two-Mode Bogoliubov `JTWPA` `Sp(4, F)` Symplectic Preservation & Caves' Quantum Limit Theorem:
    Under `sq u - sq v = 1` with `u > 1` (`G = sq u`):
    1. `m114_jtwpaBogoliubov u v` lies strictly in `Sp(4, F)` (`ω_2(z_1', z_2') = ω_2(z_1, z_2)` identically).
    2. Signal power gain satisfies `1 < G = sq u`.
    3. On vacuum inputs (`V_s = V_i = 1 / 2`), output signal variance equals
       `(sq u + sq v) * (1 / 2) = G * (1 / 2) + (G - 1) * (1 / 2)` (certifying Caves' exact
       quantum limit of `G - 1 > 0` added half-quanta).
    4. Input-referred added noise `V_out / G - 1 / 2` equals `(G - 1) / (2 * G)` and satisfies
       `0 < (G - 1) / (2 * G) < 1 / 2` (asymptotically approaching `1 / 2` quantum at high gain). -/
theorem invented_m114_two_mode_bogoliubov_jtwpa_symplectic_commutator_and_caves_added_noise
    (u v : F) (h_unit : sq u - sq v = 1) (hu : (1 : F) < u) :
    (∀ z1 z2 : m114_TwoModePhase F,
      m114_omega2 (m114_jtwpaBogoliubov u v z1) (m114_jtwpaBogoliubov u v z2) =
      m114_omega2 z1 z2) ∧
    (1 : F) < sq u ∧
    m114_jtwpaOutputVariance u v ((1 : F) / 2) ((1 : F) / 2) =
      (sq u + sq v) * ((1 : F) / 2) ∧
    m114_jtwpaOutputVariance u v ((1 : F) / 2) ((1 : F) / 2) =
      sq u * ((1 : F) / 2) + (sq u - 1) * ((1 : F) / 2) ∧
    m114_jtwpaOutputVariance u v ((1 : F) / 2) ((1 : F) / 2) / sq u - ((1 : F) / 2) =
      (sq u - 1) / (2 * sq u) ∧
    (0 : F) < (sq u - 1) / (2 * sq u) ∧
    (sq u - 1) / (2 * sq u) < ((1 : F) / 2) := by
  have h_sp4 : ∀ z1 z2 : m114_TwoModePhase F,
      m114_omega2 (m114_jtwpaBogoliubov u v z1) (m114_jtwpaBogoliubov u v z2) =
      m114_omega2 z1 z2 := by
    intro z1 z2
    rw [m114_omega2_jtwpaBogoliubov_scale, h_unit, one_mul]
  have hG_gt1 : (1 : F) < sq u := m114_one_lt_sq_of_one_lt hu
  have hG_pos : (0 : F) < sq u := OrderedField.lt_trans OrderedField.zero_lt_one hG_gt1
  have hG_ne : sq u ≠ 0 := ne_of_gt hG_pos
  have hv_sq : sq v = sq u - 1 := by
    calc sq v
      _ = (sq v + 1) - 1 := (add_sub_cancel (sq v) 1).symm
      _ = (sq v + (sq u - sq v)) - 1 := by rw [← h_unit]
      _ = ((sq u - sq v) + sq v) - 1 := by rw [add_comm (sq v) (sq u - sq v)]
      _ = sq u - 1 := by rw [sub_add_cancel]
  have h_vout1 : m114_jtwpaOutputVariance u v ((1 : F) / 2) ((1 : F) / 2) =
      (sq u + sq v) * ((1 : F) / 2) := by
    unfold m114_jtwpaOutputVariance
    exact (add_mul (sq u) (sq v) ((1 : F) / 2)).symm
  have h_vout2 : m114_jtwpaOutputVariance u v ((1 : F) / 2) ((1 : F) / 2) =
      sq u * ((1 : F) / 2) + (sq u - 1) * ((1 : F) / 2) := by
    unfold m114_jtwpaOutputVariance
    rw [hv_sq]
  have h_in_ref :
      m114_jtwpaOutputVariance u v ((1 : F) / 2) ((1 : F) / 2) / sq u - ((1 : F) / 2) =
      (sq u - 1) / (2 * sq u) := by
    rw [h_vout2, m114_add_div,
        mul_comm (sq u) ((1 : F) / 2), mul_div_cancel_right ((1 : F) / 2) hG_ne]
    have h_cancel : (((1 : F) / 2) + ((sq u - 1) * ((1 : F) / 2)) / sq u) - ((1 : F) / 2) =
        ((sq u - 1) * ((1 : F) / 2)) / sq u := by
      rw [add_comm ((1 : F) / 2), add_sub_cancel]
    rw [h_cancel]
    calc ((sq u - 1) * ((1 : F) / 2)) / sq u
      _ = ((sq u - 1) / sq u) * ((1 : F) / 2) := by
          rw [div_eq_mul_inv ((sq u - 1) * ((1 : F) / 2)) (sq u),
              div_eq_mul_inv (sq u - 1) (sq u),
              mul_assoc (sq u - 1) ((1 : F) / 2) (inv (sq u)),
              mul_comm ((1 : F) / 2) (inv (sq u)),
              ← mul_assoc (sq u - 1) (inv (sq u)) ((1 : F) / 2)]
      _ = ((sq u - 1) * 1) / (sq u * 2) := m114_div_mul_div_comm (sq u - 1) (sq u) 1 2 hG_ne two_ne_zero
      _ = (sq u - 1) / (2 * sq u) := by rw [mul_one, mul_comm (sq u) 2]
  have h_2G_pos : (0 : F) < 2 * sq u := OrderedField.mul_pos two_pos hG_pos
  have h_noise_pos : (0 : F) < (sq u - 1) / (2 * sq u) :=
    div_pos (sub_pos_of_lt hG_gt1) h_2G_pos
  have h_noise_lt_half : (sq u - 1) / (2 * sq u) < ((1 : F) / 2) := by
    apply (m114_div_lt_iff_lt_mul h_2G_pos).mpr
    have h_rhs : ((1 : F) / 2) * (2 * sq u) = sq u := by
      rw [← mul_assoc ((1 : F) / 2) 2 (sq u), div_mul_cancel 1 two_ne_zero, one_mul]
    rw [h_rhs]
    apply lt_of_sub_pos
    have h_diff : sq u - (sq u - 1) = 1 := by
      rw [sub_eq_add_neg (sq u) (sq u - 1), neg_sub, add_comm, sub_add_cancel]
    rw [h_diff]
    exact OrderedField.zero_lt_one
  exact ⟨h_sp4, hG_gt1, h_vout1, h_vout2, h_in_ref, h_noise_pos, h_noise_lt_half⟩

/-- **Theorem 114.7 (`invented_m114_two_mode_epr_entangled_quadrature_squeezing_duality`)**:
    Two-Mode Einstein–Podolsky–Rosen (`EPR`) Joint-Quadrature Entanglement Squeezing Duality:
    For any `JTWPA` Bogoliubov transformation (`sq u - sq v = 1`, `u > 1`, `v > 0`):
    1. Both commuting joint EPR quadratures `q_s' - q_i'` and `p_s' + p_i'` squeeze simultaneously:
       `q_s' - q_i' = (u - v) * (q_s - q_i)` and `p_s' + p_i' = (u - v) * (p_s + p_i)`.
    2. The EPR amplitude squeeze factor obeys `u - v = 1 / (u + v)` with `0 < u - v < 1`.
    3. Both joint EPR variances (and their Duan–Simon continuous-variable entanglement witness sum)
       shrink strictly below any positive separable vacuum bound `V_sep > 0` by
       `sq (u - v) = 1 / sq (u + v) < 1`. -/
theorem invented_m114_two_mode_epr_entangled_quadrature_squeezing_duality
    (u v V_sep : F) (h_unit : sq u - sq v = 1) (hu : (1 : F) < u) (hv : (0 : F) < v)
    (hV : (0 : F) < V_sep) (z : m114_TwoModePhase F) :
    (m114_jtwpaBogoliubov u v z).q_s - (m114_jtwpaBogoliubov u v z).q_i =
      (u - v) * (z.q_s - z.q_i) ∧
    (m114_jtwpaBogoliubov u v z).p_s + (m114_jtwpaBogoliubov u v z).p_i =
      (u - v) * (z.p_s + z.p_i) ∧
    u - v = (1 : F) / (u + v) ∧
    (0 : F) < u - v ∧
    u - v < 1 ∧
    sq (u - v) = (1 : F) / sq (u + v) ∧
    sq (u - v) < 1 ∧
    sq (u - v) * V_sep < V_sep := by
  have h_q_diff :
      (m114_jtwpaBogoliubov u v z).q_s - (m114_jtwpaBogoliubov u v z).q_i =
      (u - v) * (z.q_s - z.q_i) := by
    unfold m114_jtwpaBogoliubov
    dsimp only []
    calc (u * z.q_s + v * z.q_i) - (u * z.q_i + v * z.q_s)
      _ = (u * z.q_s + v * z.q_i) - (v * z.q_s + u * z.q_i) := by
          rw [add_comm (u * z.q_i) (v * z.q_s)]
      _ = (u * z.q_s - v * z.q_s) + (v * z.q_i - u * z.q_i) := by
          rw [sub_add_sub_comm]
      _ = (u - v) * z.q_s - (u - v) * z.q_i := by
          rw [← sub_mul, ← sub_mul, ← neg_sub u v, neg_mul, ← sub_eq_add_neg]
      _ = (u - v) * (z.q_s - z.q_i) := (mul_sub _ _ _).symm
  have h_p_sum :
      (m114_jtwpaBogoliubov u v z).p_s + (m114_jtwpaBogoliubov u v z).p_i =
      (u - v) * (z.p_s + z.p_i) := by
    unfold m114_jtwpaBogoliubov
    dsimp only []
    calc (u * z.p_s - v * z.p_i) + (u * z.p_i - v * z.p_s)
      _ = (u * z.p_s + u * z.p_i) - (v * z.p_i + v * z.p_s) := sub_add_sub_comm _ _ _ _
      _ = u * (z.p_s + z.p_i) - v * (z.p_s + z.p_i) := by
          rw [add_comm (v * z.p_i) (v * z.p_s), ← mul_add, ← mul_add]
      _ = (u - v) * (z.p_s + z.p_i) := (sub_mul u v _).symm
  have huv_gt1 : (1 : F) < u + v := by
    have h1 : u + 0 < u + v := OrderedField.add_lt_add_left hv u
    rw [add_zero] at h1
    exact OrderedField.lt_trans hu h1
  have huv_pos : (0 : F) < u + v := OrderedField.lt_trans OrderedField.zero_lt_one huv_gt1
  have huv_ne : u + v ≠ 0 := ne_of_gt huv_pos
  have h_inv_rel : u - v = (1 : F) / (u + v) := by
    apply (eq_div_iff_mul_eq huv_ne).mpr
    rw [mul_comm (u + v) (u - v), ← m114_diff_sq]
    exact h_unit
  have h_pos : (0 : F) < u - v := by
    rw [h_inv_rel]
    exact div_pos OrderedField.zero_lt_one huv_pos
  have h_lt1 : u - v < 1 := by
    rw [h_inv_rel]
    apply (m114_div_lt_iff_lt_mul huv_pos).mpr
    rw [one_mul]
    exact huv_gt1
  have h_sq_inv : sq (u - v) = (1 : F) / sq (u + v) := by
    rw [h_inv_rel, m114_sq_div 1 (u + v) huv_ne]
    unfold sq
    rw [mul_one]
  have h_sq_lt1 : sq (u - v) < 1 := by
    rw [h_sq_inv]
    have h_sq_uv_gt1 : (1 : F) < sq (u + v) := m114_one_lt_sq_of_one_lt huv_gt1
    have h_sq_uv_pos : (0 : F) < sq (u + v) :=
      OrderedField.lt_trans OrderedField.zero_lt_one h_sq_uv_gt1
    apply (m114_div_lt_iff_lt_mul h_sq_uv_pos).mpr
    rw [one_mul]
    exact h_sq_uv_gt1
  have h_duan : sq (u - v) * V_sep < V_sep := by
    have hm := mul_lt_mul_of_pos_right h_sq_lt1 hV
    rw [one_mul] at hm
    exact hm
  exact ⟨h_q_diff, h_p_sum, h_inv_rel, h_pos, h_lt1, h_sq_inv, h_sq_lt1, h_duan⟩

/-! ### 114.6 Rational Hyperbolic Bogoliubov Parametrization Over Arbitrary `OrderedField F` -/

/-- Rational hyperbolic cosine weight `u(t) = (1 + t^2) / (1 - t^2)` (zero square roots). -/
def m114_bogoliubovU (t : F) : F :=
  (1 + sq t) / (1 - sq t)

/-- Rational hyperbolic sine weight `v(t) = (2 t) / (1 - t^2)` (zero square roots). -/
def m114_bogoliubovV (t : F) : F :=
  (2 * t) / (1 - sq t)

/-- Exact rational EPR squeeze factor `u(t) - v(t) = (1 - t) / (1 + t)` for `-1 < t < 1`. -/
theorem m114_bogoliubov_rational_epr_factor (t : F) (ht_low : -(1 : F) < t) (ht_high : t < 1) :
    m114_bogoliubovU t - m114_bogoliubovV t = (1 - t) / (1 + t) := by
  have h_1mt_pos : (0 : F) < 1 - t := sub_pos_of_lt ht_high
  have h_1pt_pos : (0 : F) < 1 + t := by
    have h := OrderedField.add_lt_add_left ht_low 1
    rw [add_neg_cancel] at h
    exact h
  have h_1mt_ne : 1 - t ≠ 0 := ne_of_gt h_1mt_pos
  have h_1pt_ne : 1 + t ≠ 0 := ne_of_gt h_1pt_pos
  have h_denom_fact : 1 - sq t = (1 - t) * (1 + t) := by
    have h1 : sq (1 : F) = 1 := mul_one 1
    rw [← h1, m114_diff_sq 1 t, h1]
  have h_num_fact : (1 + sq t) - 2 * t = (1 - t) * (1 - t) := by
    unfold sq
    have h2t : (2 : F) * t = t + t := by
      show (1 + 1) * t = t + t
      rw [add_mul, one_mul]
    calc (1 + t * t) - 2 * t
      _ = ((1 + t * t) - t) - t := by
          rw [h2t, sub_eq_add_neg (1 + t * t) (t + t), neg_add,
              ← add_assoc, ← sub_eq_add_neg, ← sub_eq_add_neg]
      _ = (1 - t) + (t * t - t) := by
          rw [add_comm 1 (t * t), sub_eq_add_neg (t * t + 1) t, add_assoc, ← sub_eq_add_neg 1 t,
              add_comm (t * t) (1 - t), sub_eq_add_neg (1 - t + t * t) t, add_assoc,
              ← sub_eq_add_neg (t * t) t]
      _ = (1 - t) * 1 - (1 - t) * t := by
          have htt : t * t - t = -((1 - t) * t) := by
            rw [sub_mul, one_mul, neg_sub]
          rw [mul_one, htt, ← sub_eq_add_neg]
      _ = (1 - t) * (1 - t) := (mul_sub (1 - t) 1 t).symm
  unfold m114_bogoliubovU m114_bogoliubovV
  rw [← m114_sub_div, h_num_fact, h_denom_fact,
      ← m114_div_mul_div_comm (1 - t) (1 - t) (1 - t) (1 + t) h_1mt_ne h_1pt_ne,
      div_eq_mul_inv (1 - t) (1 - t), mul_inv_cancel h_1mt_ne, one_mul]

/-- **Theorem 114.8 (`invented_m114_rational_hyperbolic_bogoliubov_parametrization`)**:
    Exact Rational Weierstrass–Hyperbolic `SU(1, 1) ⊂ Sp(4, F)` Bogoliubov Parametrization:
    For every squeezing parameter `t ∈ F` with `-1 < t < 1` and `t ≠ 0`,
    `u(t) = (1 + sq t) / (1 - sq t)` and `v(t) = (2 * t) / (1 - sq t)` satisfy:
    1. `0 < 1 - sq t`,
    2. `sq (u(t)) - sq (v(t)) = 1` identically,
    3. `1 < u(t)` and `v(t) ≠ 0`, and
    4. Exact `Sp(4, F)` symplectic preservation for `m114_jtwpaBogoliubov (u(t)) (v(t))` with zero square roots. -/
theorem invented_m114_rational_hyperbolic_bogoliubov_parametrization
    (t : F) (ht_low : -(1 : F) < t) (ht_high : t < 1) (ht_ne : t ≠ 0) :
    (0 : F) < 1 - sq t ∧
    sq (m114_bogoliubovU t) - sq (m114_bogoliubovV t) = 1 ∧
    (1 : F) < m114_bogoliubovU t ∧
    m114_bogoliubovV t ≠ 0 ∧
    (∀ z1 z2 : m114_TwoModePhase F,
      m114_omega2 (m114_jtwpaBogoliubov (m114_bogoliubovU t) (m114_bogoliubovV t) z1)
        (m114_jtwpaBogoliubov (m114_bogoliubovU t) (m114_bogoliubovV t) z2) =
      m114_omega2 z1 z2) := by
  have h_1mt_pos : (0 : F) < 1 - t := sub_pos_of_lt ht_high
  have h_1pt_pos : (0 : F) < 1 + t := by
    have h := OrderedField.add_lt_add_left ht_low 1
    rw [add_neg_cancel] at h
    exact h
  have h_denom_pos : (0 : F) < 1 - sq t := by
    have h1 : sq (1 : F) = 1 := mul_one 1
    have h_fact : 1 - sq t = (1 - t) * (1 + t) := by
      rw [← h1, m114_diff_sq 1 t, h1]
    rw [h_fact]
    exact OrderedField.mul_pos h_1mt_pos h_1pt_pos
  have h_denom_ne : 1 - sq t ≠ 0 := ne_of_gt h_denom_pos
  have h_sq_denom_ne : sq (1 - sq t) ≠ 0 := mul_ne_zero h_denom_ne h_denom_ne
  have h_num_pyth : sq (1 + sq t) - sq (2 * t) = sq (1 - sq t) := by
    have h_diff_4 : sq (1 + sq t) - sq (1 - sq t) = sq (2 * t) := by
      rw [m114_diff_sq (1 + sq t) (1 - sq t)]
      have h_l : (1 + sq t) - (1 - sq t) = 2 * sq t := by
        rw [sub_eq_add_neg (1 + sq t) (1 - sq t), neg_sub, add_comm 1 (sq t),
            add_assoc, add_comm 1 (sq t - 1), sub_add_cancel]
        show sq t + sq t = (1 + 1) * sq t
        rw [add_mul, one_mul]
      have h_r : (1 + sq t) + (1 - sq t) = 2 := by
        rw [add_comm (1 : F) (sq t), add_assoc (sq t) 1 (1 - sq t),
            add_comm (1 : F) (1 - sq t), ← add_assoc (sq t) (1 - sq t) 1,
            add_comm (sq t) (1 - sq t), sub_add_cancel]
        rfl
      rw [h_l, h_r]
      unfold sq
      rw [mul_mul_mul_comm 2 t 2 t, mul_assoc 2 (t * t) 2, mul_comm (t * t) 2,
          ← mul_assoc 2 2 (t * t)]
    calc sq (1 + sq t) - sq (2 * t)
      _ = sq (1 + sq t) - (sq (1 + sq t) - sq (1 - sq t)) := by rw [← h_diff_4]
      _ = sq (1 - sq t) := by
          rw [sub_eq_add_neg, neg_sub, add_comm, sub_add_cancel]
  have h_unit : sq (m114_bogoliubovU t) - sq (m114_bogoliubovV t) = 1 := by
    unfold m114_bogoliubovU m114_bogoliubovV
    rw [m114_sq_div _ _ h_denom_ne, m114_sq_div _ _ h_denom_ne,
        ← m114_sub_div, h_num_pyth, div_eq_mul_inv, mul_inv_cancel h_sq_denom_ne]
  have h_u_gt1 : (1 : F) < m114_bogoliubovU t := by
    unfold m114_bogoliubovU
    apply (m114_lt_div_iff_mul_lt h_denom_pos).mpr
    rw [one_mul]
    have h_sqt_pos : (0 : F) < sq t := sq_pos_of_ne_zero ht_ne
    apply lt_of_sub_pos
    have h_diff : (1 + sq t) - (1 - sq t) = sq t + sq t := by
      rw [sub_eq_add_neg (1 + sq t) (1 - sq t), neg_sub, add_comm 1 (sq t),
          add_assoc, add_comm 1 (sq t - 1), sub_add_cancel]
    rw [h_diff]
    exact add_pos h_sqt_pos h_sqt_pos
  have h_v_ne : m114_bogoliubovV t ≠ 0 := by
    unfold m114_bogoliubovV
    rw [div_eq_mul_inv]
    have hinv_ne : inv (1 - sq t) ≠ 0 := ne_of_gt (inv_pos h_denom_pos)
    exact mul_ne_zero (mul_ne_zero two_ne_zero ht_ne) hinv_ne
  have h_sp4 : ∀ z1 z2 : m114_TwoModePhase F,
      m114_omega2 (m114_jtwpaBogoliubov (m114_bogoliubovU t) (m114_bogoliubovV t) z1)
        (m114_jtwpaBogoliubov (m114_bogoliubovU t) (m114_bogoliubovV t) z2) =
      m114_omega2 z1 z2 := by
    intro z1 z2
    rw [m114_omega2_jtwpaBogoliubov_scale, h_unit, one_mul]
  exact ⟨h_denom_pos, h_unit, h_u_gt1, h_v_ne, h_sp4⟩

/-! ### 114.7 Williamson Normal-Mode Coupled Oscillator Diagonalization -/

/-- Coupled symmetric 2-resonator reactive circuit Hamiltonian:
    `H(q_1, q_2, p_1, p_2) = (1/2)(p_1^2 + p_2^2) + (ω_0^2 / 2)(q_1^2 + q_2^2) + g_cpl q_1 q_2`. -/
def m114_coupledOscillatorHamiltonian (omega0_sq g_cpl q1 q2 p1 p2 : F) : F :=
  ((1 : F) / 2) * (sq p1 + sq p2) + (omega0_sq / 2) * (sq q1 + sq q2) + g_cpl * (q1 * q2)

/-- Uncoupled single harmonic normal-mode Hamiltonian `H_mode(ω^2, Q, P) = (1/2) P^2 + (ω^2 / 2) Q^2`. -/
def m114_normalModeHamiltonian (omega_sq Q P : F) : F :=
  ((1 : F) / 2) * sq P + (omega_sq / 2) * sq Q

/-- **Theorem 114.9 (`invented_m114_williamson_normal_mode_oscillator_hamiltonian_diagonalization`)**:
    Williamson Normal-Mode Coupled Oscillator Diagonalization & Symplectic Eigenfrequency Theorem:
    For a symmetric coupled 2-resonator circuit with `0 < g_cpl < ω_0_sq`:
    1. Under the `45°` symmetric/antisymmetric normal-mode coordinates `Q_± = q_1 ± q_2`, `P_± = p_1 ± p_2`,
       `2 * H(q_1, q_2, p_1, p_2)` decomposes identically into two uncoupled harmonic oscillators
       `H_mode(ω_+^2, q_1 + q_2, p_1 + p_2) + H_mode(ω_-^2, q_1 - q_2, p_1 - p_2)` with zero square roots.
    2. Both squared normal-mode eigenfrequencies are strictly positive and split cleanly:
       `0 < ω_minus_sq = ω_0_sq - g_cpl < ω_plus_sq = ω_0_sq + g_cpl`.
    3. Spectral trace and Williamson determinant invariants satisfy
       `ω_plus_sq + ω_minus_sq = 2 * ω_0_sq` and `ω_plus_sq * ω_minus_sq = sq ω_0_sq - sq g_cpl > 0`. -/
theorem invented_m114_williamson_normal_mode_oscillator_hamiltonian_diagonalization
    (omega0_sq g_cpl q1 q2 p1 p2 : F)
    (hg_pos : (0 : F) < g_cpl) (hg_sub : g_cpl < omega0_sq) :
    2 * m114_coupledOscillatorHamiltonian omega0_sq g_cpl q1 q2 p1 p2 =
      m114_normalModeHamiltonian (omega0_sq + g_cpl) (q1 + q2) (p1 + p2) +
      m114_normalModeHamiltonian (omega0_sq - g_cpl) (q1 - q2) (p1 - p2) ∧
    (0 : F) < omega0_sq - g_cpl ∧
    omega0_sq - g_cpl < omega0_sq + g_cpl ∧
    (omega0_sq + g_cpl) + (omega0_sq - g_cpl) = 2 * omega0_sq ∧
    (omega0_sq + g_cpl) * (omega0_sq - g_cpl) = sq omega0_sq - sq g_cpl ∧
    (0 : F) < (omega0_sq + g_cpl) * (omega0_sq - g_cpl) := by
  have h_para : ∀ a b : F, sq (a + b) + sq (a - b) = 2 * (sq a + sq b) := by
    intro a b
    unfold sq
    have h1 : (a + b) * (a + b) = (a * a + b * b) + (a * b + b * a) := by
      rw [add_mul, mul_add, mul_add,
          add_comm (b * a) (b * b),
          add_add_add_comm (a * a) (a * b) (b * b) (b * a)]
    have h2 : (a - b) * (a - b) = (a * a + b * b) - (a * b + b * a) := by
      rw [sub_mul, mul_sub, mul_sub]
      calc (a * a - a * b) - (b * a - b * b)
        _ = (a * a - a * b) + (b * b - b * a) := by
            rw [sub_eq_add_neg (a * a - a * b), neg_sub]
        _ = (a * a + b * b) - (a * b + b * a) := sub_add_sub_comm _ _ _ _
    rw [h1, h2]
    calc ((a * a + b * b) + (a * b + b * a)) + ((a * a + b * b) - (a * b + b * a))
      _ = (a * a + b * b) + (((a * a + b * b) - (a * b + b * a)) + (a * b + b * a)) := by
          rw [add_assoc, add_comm (a * b + b * a)]
      _ = (a * a + b * b) + (a * a + b * b) := by rw [sub_add_cancel]
      _ = 2 * (a * a + b * b) := by
          show _ = (1 + 1) * (a * a + b * b)
          rw [add_mul, one_mul]
  have h_polar : ∀ a b : F, sq (a + b) - sq (a - b) = 2 * (2 * (a * b)) := by
    intro a b
    rw [m114_diff_sq (a + b) (a - b)]
    have hl : (a + b) - (a - b) = 2 * b := by
      rw [sub_eq_add_neg (a + b) (a - b), neg_sub, add_comm a b, add_assoc,
          add_comm a (b - a), sub_add_cancel]
      show b + b = (1 + 1) * b
      rw [add_mul, one_mul]
    have hr : (a + b) + (a - b) = 2 * a := by
      rw [add_comm a b, add_assoc b a (a - b), add_comm a (a - b),
          ← add_assoc b (a - b) a, add_comm b (a - b), sub_add_cancel]
      show a + a = (1 + 1) * a
      rw [add_mul, one_mul]
    rw [hl, hr, mul_mul_mul_comm 2 b 2 a, mul_comm b a, mul_assoc 2 2 (a * b)]
  have h_diag :
      2 * m114_coupledOscillatorHamiltonian omega0_sq g_cpl q1 q2 p1 p2 =
      m114_normalModeHamiltonian (omega0_sq + g_cpl) (q1 + q2) (p1 + p2) +
      m114_normalModeHamiltonian (omega0_sq - g_cpl) (q1 - q2) (p1 - p2) := by
    unfold m114_coupledOscillatorHamiltonian m114_normalModeHamiltonian
    have h_lhs :
        2 * (((1 : F) / 2) * (sq p1 + sq p2) + (omega0_sq / 2) * (sq q1 + sq q2) + g_cpl * (q1 * q2)) =
        ((sq p1 + sq p2) + omega0_sq * (sq q1 + sq q2)) + 2 * (g_cpl * (q1 * q2)) := by
      rw [mul_add, mul_add, ← mul_assoc 2 ((1 : F) / 2), ← mul_assoc 2 (omega0_sq / 2),
          mul_div_cancel_left 1 two_ne_zero, one_mul, mul_div_cancel_left omega0_sq two_ne_zero]
    have h_rhs_kin :
        ((1 : F) / 2) * sq (p1 + p2) + ((1 : F) / 2) * sq (p1 - p2) = sq p1 + sq p2 := by
      rw [← mul_add, h_para, ← mul_assoc ((1 : F) / 2) 2, div_mul_cancel 1 two_ne_zero, one_mul]
    have h_rhs_pot :
        ((omega0_sq + g_cpl) / 2) * sq (q1 + q2) + ((omega0_sq - g_cpl) / 2) * sq (q1 - q2) =
        omega0_sq * (sq q1 + sq q2) + 2 * (g_cpl * (q1 * q2)) := by
      rw [m114_add_div omega0_sq g_cpl 2, m114_sub_div omega0_sq g_cpl 2,
          add_mul, sub_mul]
      calc ((omega0_sq / 2) * sq (q1 + q2) + (g_cpl / 2) * sq (q1 + q2)) +
            ((omega0_sq / 2) * sq (q1 - q2) - (g_cpl / 2) * sq (q1 - q2))
        _ = ((omega0_sq / 2) * sq (q1 + q2) + (omega0_sq / 2) * sq (q1 - q2)) +
            ((g_cpl / 2) * sq (q1 + q2) - (g_cpl / 2) * sq (q1 - q2)) := by
            rw [sub_eq_add_neg ((omega0_sq / 2) * sq (q1 - q2)), add_add_add_comm, ← sub_eq_add_neg]
        _ = (omega0_sq / 2) * (sq (q1 + q2) + sq (q1 - q2)) +
            (g_cpl / 2) * (sq (q1 + q2) - sq (q1 - q2)) := by
            rw [← mul_add, ← mul_sub]
        _ = omega0_sq * (sq q1 + sq q2) + 2 * (g_cpl * (q1 * q2)) := by
            rw [h_para, h_polar,
                ← mul_assoc (omega0_sq / 2) 2, div_mul_cancel omega0_sq two_ne_zero,
                ← mul_assoc (g_cpl / 2) 2, div_mul_cancel g_cpl two_ne_zero,
                ← mul_assoc g_cpl 2 (q1 * q2), mul_comm g_cpl 2, mul_assoc 2 g_cpl (q1 * q2)]
    rw [h_lhs, add_add_add_comm (((1 : F) / 2) * sq (p1 + p2)), h_rhs_kin, h_rhs_pot, ← add_assoc]
  have hw_minus_pos : (0 : F) < omega0_sq - g_cpl := sub_pos_of_lt hg_sub
  have hw_split : omega0_sq - g_cpl < omega0_sq + g_cpl := by
    apply lt_of_sub_pos
    have h_diff : (omega0_sq + g_cpl) - (omega0_sq - g_cpl) = g_cpl + g_cpl := by
      rw [sub_eq_add_neg (omega0_sq + g_cpl), neg_sub, add_comm omega0_sq g_cpl,
          add_assoc, add_comm omega0_sq (g_cpl - omega0_sq), sub_add_cancel]
    rw [h_diff]
    exact add_pos hg_pos hg_pos
  have hw_trace : (omega0_sq + g_cpl) + (omega0_sq - g_cpl) = 2 * omega0_sq := by
    rw [add_comm omega0_sq g_cpl, add_assoc g_cpl omega0_sq (omega0_sq - g_cpl),
        add_comm omega0_sq (omega0_sq - g_cpl), ← add_assoc g_cpl (omega0_sq - g_cpl) omega0_sq,
        add_comm g_cpl (omega0_sq - g_cpl), sub_add_cancel]
    show omega0_sq + omega0_sq = (1 + 1) * omega0_sq
    rw [add_mul, one_mul]
  have hw_det : (omega0_sq + g_cpl) * (omega0_sq - g_cpl) = sq omega0_sq - sq g_cpl := by
    rw [mul_comm, ← m114_diff_sq]
  have hw_plus_pos : (0 : F) < omega0_sq + g_cpl :=
    OrderedField.lt_trans hw_minus_pos hw_split
  have hw_det_pos : (0 : F) < (omega0_sq + g_cpl) * (omega0_sq - g_cpl) :=
    OrderedField.mul_pos hw_plus_pos hw_minus_pos
  exact ⟨h_diag, hw_minus_pos, hw_split, hw_trace, hw_det, hw_det_pos⟩

/-! ### 114.8 Cascaded `K`-Stage `JTWPA` Hyperbolic Addition & Exponential Gain Law -/

/-- Recursive `K`-stage matched `JTWPA` Bogoliubov chain coefficients `(U_K, V_K)`. -/
def m114_jtwpaChain : Nat → F → F → F × F
  | 0, _, _ => (1, 0)
  | k + 1, u, v =>
      let prev := m114_jtwpaChain k u v
      (prev.1 * u + prev.2 * v, prev.1 * v + prev.2 * u)

/-- Exact Brahmagupta–Fibonacci hyperbolic determinant identity:
    `sq (u_1 u_2 + v_1 v_2) - sq (u_1 v_2 + v_1 u_2) = (sq u_1 - sq v_1) * (sq u_2 - sq v_2)`. -/
private theorem m114_brahmagupta_fibonacci_hyperbolic_identity (u1 v1 u2 v2 : F) :
    sq (u1 * u2 + v1 * v2) - sq (u1 * v2 + v1 * u2) =
    (sq u1 - sq v1) * (sq u2 - sq v2) := by
  rw [m114_diff_sq (u1 * u2 + v1 * v2) (u1 * v2 + v1 * u2)]
  have hl : (u1 * u2 + v1 * v2) - (u1 * v2 + v1 * u2) = (u1 - v1) * (u2 - v2) := by
    calc (u1 * u2 + v1 * v2) - (u1 * v2 + v1 * u2)
      _ = (u1 * u2 - u1 * v2) + (v1 * v2 - v1 * u2) := (sub_add_sub_comm _ _ _ _).symm
      _ = u1 * (u2 - v2) - v1 * (u2 - v2) := by
          rw [← mul_sub, ← mul_sub, ← neg_sub u2 v2, mul_neg, ← sub_eq_add_neg]
      _ = (u1 - v1) * (u2 - v2) := (sub_mul u1 v1 (u2 - v2)).symm
  have hr : (u1 * u2 + v1 * v2) + (u1 * v2 + v1 * u2) = (u1 + v1) * (u2 + v2) := by
    calc (u1 * u2 + v1 * v2) + (u1 * v2 + v1 * u2)
      _ = (u1 * u2 + u1 * v2) + (v1 * v2 + v1 * u2) := add_add_add_comm _ _ _ _
      _ = u1 * (u2 + v2) + v1 * (u2 + v2) := by
          rw [add_comm (v1 * v2) (v1 * u2), ← mul_add, ← mul_add]
      _ = (u1 + v1) * (u2 + v2) := (add_mul u1 v1 (u2 + v2)).symm
  rw [hl, hr, mul_mul_mul_comm (u1 - v1) (u2 - v2) (u1 + v1) (u2 + v2),
      ← m114_diff_sq u1 v1, ← m114_diff_sq u2 v2]

/-- Inductive `SU(1, 1)` unitarity conservation across an arbitrary `K`-stage `JTWPA` chain:
    `sq u - sq v = 1 → sq U_K - sq V_K = 1` for all `K : Nat`. -/
theorem m114_jtwpa_k_stage_chain_unitarity (u v : F) (h_unit : sq u - sq v = 1) :
    ∀ K : Nat, sq (m114_jtwpaChain K u v).1 - sq (m114_jtwpaChain K u v).2 = 1
  | 0 => by
      show sq (1 : F) - sq (0 : F) = 1
      unfold sq
      rw [mul_one, mul_zero, sub_zero]
  | k + 1 => by
      show sq ((m114_jtwpaChain k u v).1 * u + (m114_jtwpaChain k u v).2 * v) -
           sq ((m114_jtwpaChain k u v).1 * v + (m114_jtwpaChain k u v).2 * u) = 1
      rw [m114_brahmagupta_fibonacci_hyperbolic_identity,
          m114_jtwpa_k_stage_chain_unitarity u v h_unit k, h_unit, mul_one]

/-- **Theorem 114.10 (`invented_m114_cascaded_k_stage_jtwpa_hyperbolic_addition_gain_law`)**:
    Cascaded Multi-Stage `JTWPA` Hyperbolic Addition & Super-Multiplicative Gain Law:
    Cascading two matched Bogoliubov stages `(u_1, v_1)` and `(u_2, v_2)` (`sq u_1 - sq v_1 = 1`,
    `sq u_2 - sq v_2 = 1`, `u_1, u_2 > 1`, `v_1, v_2 > 0`) yields composite weights
    `u_12 = u_1 * u_2 + v_1 * v_2` and `v_12 = u_1 * v_2 + v_1 * u_2` satisfying:
    1. Exact operator composition: `B(u_2, v_2) (B(u_1, v_1) z) = B(u_12, v_12) z`,
    2. Exact `SU(1, 1)` closure: `sq u_12 - sq v_12 = 1`,
    3. Super-multiplicative hyperbolic amplitude gain growth `1 < u_1 * u_2 < u_12` and `0 < v_12`, and
    4. Exact inductive `K`-stage chain unitarity `sq U_K - sq V_K = 1` for every `K : Nat`. -/
theorem invented_m114_cascaded_k_stage_jtwpa_hyperbolic_addition_gain_law
    (u1 v1 u2 v2 : F)
    (h1 : sq u1 - sq v1 = 1) (h2 : sq u2 - sq v2 = 1)
    (hu1 : (1 : F) < u1) (hu2 : (1 : F) < u2)
    (hv1 : (0 : F) < v1) (hv2 : (0 : F) < v2)
    (K : Nat) (z : m114_TwoModePhase F) :
    m114_jtwpaBogoliubov u2 v2 (m114_jtwpaBogoliubov u1 v1 z) =
      m114_jtwpaBogoliubov (u1 * u2 + v1 * v2) (u1 * v2 + v1 * u2) z ∧
    sq (u1 * u2 + v1 * v2) - sq (u1 * v2 + v1 * u2) = 1 ∧
    (1 : F) < u1 * u2 ∧
    u1 * u2 < u1 * u2 + v1 * v2 ∧
    (0 : F) < u1 * v2 + v1 * u2 ∧
    sq (m114_jtwpaChain K u1 v1).1 - sq (m114_jtwpaChain K u1 v1).2 = 1 := by
  have h_comp :
      m114_jtwpaBogoliubov u2 v2 (m114_jtwpaBogoliubov u1 v1 z) =
      m114_jtwpaBogoliubov (u1 * u2 + v1 * v2) (u1 * v2 + v1 * u2) z := by
    unfold m114_jtwpaBogoliubov
    dsimp only []
    have hq_s :
        u2 * (u1 * z.q_s + v1 * z.q_i) + v2 * (u1 * z.q_i + v1 * z.q_s) =
        (u1 * u2 + v1 * v2) * z.q_s + (u1 * v2 + v1 * u2) * z.q_i := by
      rw [mul_add, mul_add, ← mul_assoc u2 u1, ← mul_assoc u2 v1,
          ← mul_assoc v2 u1, ← mul_assoc v2 v1,
          mul_comm u2 u1, mul_comm u2 v1, mul_comm v2 u1, mul_comm v2 v1,
          add_comm ((u1 * v2) * z.q_i) ((v1 * v2) * z.q_s),
          add_add_add_comm, add_comm ((v1 * u2) * z.q_i) ((u1 * v2) * z.q_i),
          ← add_mul, ← add_mul]
    have hp_s :
        u2 * (u1 * z.p_s - v1 * z.p_i) - v2 * (u1 * z.p_i - v1 * z.p_s) =
        (u1 * u2 + v1 * v2) * z.p_s - (u1 * v2 + v1 * u2) * z.p_i := by
      rw [mul_sub, mul_sub, ← mul_assoc u2 u1, ← mul_assoc u2 v1,
          ← mul_assoc v2 u1, ← mul_assoc v2 v1,
          mul_comm u2 u1, mul_comm u2 v1, mul_comm v2 u1, mul_comm v2 v1,
          sub_eq_add_neg ((u1 * u2) * z.p_s - (v1 * u2) * z.p_i),
          neg_sub, sub_add_sub_comm,
          add_comm ((v1 * u2) * z.p_i) ((u1 * v2) * z.p_i),
          ← add_mul, ← add_mul]
    have hq_i :
        u2 * (u1 * z.q_i + v1 * z.q_s) + v2 * (u1 * z.q_s + v1 * z.q_i) =
        (u1 * u2 + v1 * v2) * z.q_i + (u1 * v2 + v1 * u2) * z.q_s := by
      rw [mul_add, mul_add, ← mul_assoc u2 u1, ← mul_assoc u2 v1,
          ← mul_assoc v2 u1, ← mul_assoc v2 v1,
          mul_comm u2 u1, mul_comm u2 v1, mul_comm v2 u1, mul_comm v2 v1,
          add_comm ((u1 * v2) * z.q_s) ((v1 * v2) * z.q_i),
          add_add_add_comm, add_comm ((v1 * u2) * z.q_s) ((u1 * v2) * z.q_s),
          ← add_mul, ← add_mul]
    have hp_i :
        u2 * (u1 * z.p_i - v1 * z.p_s) - v2 * (u1 * z.p_s - v1 * z.p_i) =
        (u1 * u2 + v1 * v2) * z.p_i - (u1 * v2 + v1 * u2) * z.p_s := by
      rw [mul_sub, mul_sub, ← mul_assoc u2 u1, ← mul_assoc u2 v1,
          ← mul_assoc v2 u1, ← mul_assoc v2 v1,
          mul_comm u2 u1, mul_comm u2 v1, mul_comm v2 u1, mul_comm v2 v1,
          sub_eq_add_neg ((u1 * u2) * z.p_i - (v1 * u2) * z.p_s),
          neg_sub, sub_add_sub_comm,
          add_comm ((v1 * u2) * z.p_s) ((u1 * v2) * z.p_s),
          ← add_mul, ← add_mul]
    rw [hq_s, hp_s, hq_i, hp_i]
  have h_unit12 : sq (u1 * u2 + v1 * v2) - sq (u1 * v2 + v1 * u2) = 1 := by
    rw [m114_brahmagupta_fibonacci_hyperbolic_identity, h1, h2, mul_one]
  have hu2_pos : (0 : F) < u2 := OrderedField.lt_trans OrderedField.zero_lt_one hu2
  have hu1_pos : (0 : F) < u1 := OrderedField.lt_trans OrderedField.zero_lt_one hu1
  have h_prod_gt1 : (1 : F) < u1 * u2 := by
    have hm := mul_lt_mul_of_pos_right hu1 hu2_pos
    rw [one_mul] at hm
    exact OrderedField.lt_trans hu2 hm
  have h_u12_gt : u1 * u2 < u1 * u2 + v1 * v2 := by
    have hv12_pos : (0 : F) < v1 * v2 := OrderedField.mul_pos hv1 hv2
    have h := OrderedField.add_lt_add_left hv12_pos (u1 * u2)
    rw [add_zero] at h
    exact h
  have h_v12_pos : (0 : F) < u1 * v2 + v1 * u2 :=
    add_pos (OrderedField.mul_pos hu1_pos hv2) (OrderedField.mul_pos hv1 hu2_pos)
  exact ⟨h_comp, h_unit12, h_prod_gt1, h_u12_gt, h_v12_pos,
         m114_jtwpa_k_stage_chain_unitarity u1 v1 h1 K⟩

/-! ### 114.9 Passive `SO(2) ⊂ Sp(4, F)` Energy Conservation vs. Active `SU(1, 1)` Manley–Rowe Pump Accounting -/

/-- Passive `SO(2) ⊂ Sp(4, F)` 2-port directional coupler / beam-splitter (`sq c + sq s = 1`). -/
def m114_passiveBeamSplitter (c s : F) (z : m114_TwoModePhase F) : m114_TwoModePhase F where
  q_s := c * z.q_s + s * z.q_i
  p_s := c * z.p_s + s * z.p_i
  q_i := c * z.q_i - s * z.q_s
  p_i := c * z.p_i - s * z.p_s

/-- Signal-port quadrature energy `E_s = q_s^2 + p_s^2`. -/
def m114_modeEnergySignal (z : m114_TwoModePhase F) : F :=
  sq z.q_s + sq z.p_s

/-- Idler-port quadrature energy `E_i = q_i^2 + p_i^2`. -/
def m114_modeEnergyIdler (z : m114_TwoModePhase F) : F :=
  sq z.q_i + sq z.p_i

/-- Total two-mode quadrature energy `E_tot = E_s + E_i = q_s^2 + p_s^2 + q_i^2 + p_i^2`. -/
def m114_twoModeEnergy (z : m114_TwoModePhase F) : F :=
  m114_modeEnergySignal z + m114_modeEnergyIdler z

/-- **Theorem 114.11 (`invented_m114_passive_beamsplitter_photon_number_conservation_vs_active_pump_energy`)**:
    Passive `SO(2) ⊂ Sp(4, F)` Photon-Number Conservation vs. Active `SU(1, 1) ⊂ Sp(4, F)`
    Manley–Rowe Parametric Pump Energy Injection Theorem:
    1. A passive directional coupler (`sq c + sq s = 1`) lies in `Sp(4, F)` and conserves total
       two-mode quadrature energy `E_tot(B_pass z) = E_tot(z)` identically for every state `z`.
    2. An active `JTWPA` parametric amplifier (`sq u - sq v = 1`) preserves the exact Manley–Rowe
       difference invariant `E_s' - E_i' = E_s - E_i` (equivalently `(E_s' - E_s) - (E_i' - E_i) = 0`:
       equal signal and idler energy increments from `2ω = ω_s + ω_i` pump down-conversion).
    3. With unseeded idler (`q_i = 0, p_i = 0`) and non-zero signal energy `0 < E_s` (`v ≠ 0`),
       total output signal+idler energy increases strictly by `E_tot' - E_tot = 2 * sq v * E_s > 0`
       supplied by the classical pump tone. -/
theorem invented_m114_passive_beamsplitter_photon_number_conservation_vs_active_pump_energy
    (c s u v : F) (h_rot : sq c + sq s = 1) (h_unit : sq u - sq v = 1) (hv_ne : v ≠ 0)
    (z z1 z2 : m114_TwoModePhase F)
    (q_s0 p_s0 : F) (hE0 : (0 : F) < sq q_s0 + sq p_s0) :
    m114_omega2 (m114_passiveBeamSplitter c s z1) (m114_passiveBeamSplitter c s z2) =
      m114_omega2 z1 z2 ∧
    m114_twoModeEnergy (m114_passiveBeamSplitter c s z) = m114_twoModeEnergy z ∧
    m114_modeEnergySignal (m114_jtwpaBogoliubov u v z) -
      m114_modeEnergyIdler (m114_jtwpaBogoliubov u v z) =
      m114_modeEnergySignal z - m114_modeEnergyIdler z ∧
    (m114_modeEnergySignal (m114_jtwpaBogoliubov u v z) - m114_modeEnergySignal z) -
      (m114_modeEnergyIdler (m114_jtwpaBogoliubov u v z) - m114_modeEnergyIdler z) = 0 ∧
    m114_twoModeEnergy (m114_jtwpaBogoliubov u v ⟨q_s0, p_s0, 0, 0⟩) -
      m114_twoModeEnergy ⟨q_s0, p_s0, 0, 0⟩ =
      2 * sq v * (sq q_s0 + sq p_s0) ∧
    (0 : F) < m114_twoModeEnergy (m114_jtwpaBogoliubov u v ⟨q_s0, p_s0, 0, 0⟩) -
      m114_twoModeEnergy ⟨q_s0, p_s0, 0, 0⟩ := by
  have h_orth_pair : ∀ a1 b1 c2 d2 : F,
      (c * a1 + s * b1) * (c * c2 + s * d2) + (c * b1 - s * a1) * (c * d2 - s * c2) =
      (sq c + sq s) * (a1 * c2 + b1 * d2) := by
    intro a1 b1 c2 d2
    have p1 : (c * a1 + s * b1) * (c * c2 + s * d2) =
        (sq c * (a1 * c2) + sq s * (b1 * d2)) +
        ((c * s) * (a1 * d2) + (c * s) * (b1 * c2)) := by
      unfold sq
      rw [add_mul, mul_add, mul_add,
          mul_mul_mul_comm c a1 c c2, mul_mul_mul_comm c a1 s d2,
          mul_mul_mul_comm s b1 c c2, mul_mul_mul_comm s b1 s d2,
          mul_comm s c, add_add_add_comm,
          add_comm ((c * s) * (a1 * d2)) ((s * s) * (b1 * d2)),
          add_add_add_comm ((c * c) * (a1 * c2)) ((c * s) * (b1 * c2))
            ((s * s) * (b1 * d2)) ((c * s) * (a1 * d2)),
          add_comm ((c * s) * (b1 * c2)) ((c * s) * (a1 * d2))]
    have p2 : (c * b1 - s * a1) * (c * d2 - s * c2) =
        (sq c * (b1 * d2) + sq s * (a1 * c2)) -
        ((c * s) * (a1 * d2) + (c * s) * (b1 * c2)) := by
      unfold sq
      rw [sub_mul, mul_sub, mul_sub,
          mul_mul_mul_comm c b1 c d2, mul_mul_mul_comm c b1 s c2,
          mul_mul_mul_comm s a1 c d2, mul_mul_mul_comm s a1 s c2,
          mul_comm s c]
      calc ((c * c) * (b1 * d2) - (c * s) * (b1 * c2)) -
            ((c * s) * (a1 * d2) - (s * s) * (a1 * c2))
        _ = ((c * c) * (b1 * d2) - (c * s) * (b1 * c2)) +
            ((s * s) * (a1 * c2) - (c * s) * (a1 * d2)) := by
            rw [sub_eq_add_neg (((c * c) * (b1 * d2)) - ((c * s) * (b1 * c2))), neg_sub]
        _ = ((c * c) * (b1 * d2) + (s * s) * (a1 * c2)) -
            ((c * s) * (b1 * c2) + (c * s) * (a1 * d2)) := sub_add_sub_comm _ _ _ _
        _ = ((c * c) * (b1 * d2) + (s * s) * (a1 * c2)) -
            ((c * s) * (a1 * d2) + (c * s) * (b1 * c2)) := by
            rw [add_comm ((c * s) * (b1 * c2))]
    rw [p1, p2]
    have h_cancel : ∀ A B X : F, (A + X) + (B - X) = A + B := by
      intro A B X
      calc (A + X) + (B - X)
        _ = A + ((B - X) + X) := by rw [add_assoc, add_comm X (B - X)]
        _ = A + B := by rw [sub_add_cancel]
    rw [h_cancel, add_add_add_comm, add_comm (sq s * (b1 * d2)) (sq s * (a1 * c2)),
        ← mul_add (sq c), ← mul_add (sq s), ← add_mul]
  have h_pass_sp4 :
      m114_omega2 (m114_passiveBeamSplitter c s z1) (m114_passiveBeamSplitter c s z2) =
      m114_omega2 z1 z2 := by
    unfold m114_omega2 m114_passiveBeamSplitter
    dsimp only []
    rw [sub_add_sub_comm, sub_add_sub_comm (z1.q_s * z2.p_s),
        h_orth_pair z1.q_s z1.q_i z2.p_s z2.p_i,
        h_orth_pair z1.p_s z1.p_i z2.q_s z2.q_i,
        h_rot, one_mul, one_mul]
  have h_pass_energy :
      m114_twoModeEnergy (m114_passiveBeamSplitter c s z) = m114_twoModeEnergy z := by
    unfold m114_twoModeEnergy m114_modeEnergySignal m114_modeEnergyIdler m114_passiveBeamSplitter
    dsimp only []
    rw [add_add_add_comm, add_add_add_comm (sq z.q_s)]
    have hq := h_orth_pair z.q_s z.q_i z.q_s z.q_i
    have hp := h_orth_pair z.p_s z.p_i z.p_s z.p_i
    unfold sq at h_rot ⊢
    unfold sq at hq hp
    rw [hq, hp, h_rot, one_mul, one_mul]
  have h_mr :
      m114_modeEnergySignal (m114_jtwpaBogoliubov u v z) -
      m114_modeEnergyIdler (m114_jtwpaBogoliubov u v z) =
      m114_modeEnergySignal z - m114_modeEnergyIdler z := by
    unfold m114_modeEnergySignal m114_modeEnergyIdler m114_jtwpaBogoliubov
    dsimp only []
    rw [← sub_add_sub_comm]
    have hq := m114_brahmagupta_fibonacci_hyperbolic_identity u v z.q_s z.q_i
    have hp : sq (u * z.p_s - v * z.p_i) - sq (u * z.p_i - v * z.p_s) =
        (sq u - sq v) * (sq z.p_s - sq z.p_i) := by
      have h_neg := m114_brahmagupta_fibonacci_hyperbolic_identity u (-v) z.p_s z.p_i
      rw [m114_sq_neg v, neg_mul, neg_mul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h_neg
      exact h_neg
    rw [hq, hp, h_unit, one_mul, one_mul, sub_add_sub_comm]
  have h_mr_zero :
      (m114_modeEnergySignal (m114_jtwpaBogoliubov u v z) - m114_modeEnergySignal z) -
      (m114_modeEnergyIdler (m114_jtwpaBogoliubov u v z) - m114_modeEnergyIdler z) = 0 := by
    calc (m114_modeEnergySignal (m114_jtwpaBogoliubov u v z) - m114_modeEnergySignal z) -
          (m114_modeEnergyIdler (m114_jtwpaBogoliubov u v z) - m114_modeEnergyIdler z)
      _ = (m114_modeEnergySignal (m114_jtwpaBogoliubov u v z) - m114_modeEnergySignal z) +
          (m114_modeEnergyIdler z - m114_modeEnergyIdler (m114_jtwpaBogoliubov u v z)) := by
          rw [sub_eq_add_neg (m114_modeEnergySignal _ - _), neg_sub]
      _ = (m114_modeEnergySignal (m114_jtwpaBogoliubov u v z) + m114_modeEnergyIdler z) -
          (m114_modeEnergySignal z + m114_modeEnergyIdler (m114_jtwpaBogoliubov u v z)) :=
          sub_add_sub_comm _ _ _ _
      _ = (m114_modeEnergySignal (m114_jtwpaBogoliubov u v z) -
            m114_modeEnergyIdler (m114_jtwpaBogoliubov u v z)) -
          (m114_modeEnergySignal z - m114_modeEnergyIdler z) := by
          rw [add_comm (m114_modeEnergySignal z), ← sub_add_sub_comm,
              sub_eq_add_neg _ (m114_modeEnergySignal z - _), neg_sub]
      _ = 0 := by rw [h_mr, sub_self]
  have h_pump_gain :
      m114_twoModeEnergy (m114_jtwpaBogoliubov u v ⟨q_s0, p_s0, 0, 0⟩) -
      m114_twoModeEnergy ⟨q_s0, p_s0, 0, 0⟩ =
      2 * sq v * (sq q_s0 + sq p_s0) := by
    unfold m114_twoModeEnergy m114_modeEnergySignal m114_modeEnergyIdler m114_jtwpaBogoliubov
    dsimp only []
    have h_sq0 : sq (0 : F) = 0 := mul_zero 0
    rw [mul_zero v, mul_zero u, add_zero, sub_zero, zero_add,
        sub_eq_add_neg 0 (v * p_s0), zero_add,
        h_sq0, add_zero, add_zero, m114_sq_neg (v * p_s0),
        m114_sq_mul u q_s0, m114_sq_mul u p_s0,
        m114_sq_mul v q_s0, m114_sq_mul v p_s0,
        ← mul_add (sq u), ← mul_add (sq v), ← add_mul]
    have hu_sq : sq u = 1 + sq v := by
      calc sq u
        _ = (sq u - sq v) + sq v := (sub_add_cancel (sq u) (sq v)).symm
        _ = 1 + sq v := by rw [h_unit]
    rw [hu_sq, add_assoc 1 (sq v) (sq v)]
    have h2v : sq v + sq v = 2 * sq v := by
      show sq v + sq v = (1 + 1) * sq v
      rw [add_mul, one_mul]
    rw [h2v, add_mul 1 (2 * sq v), one_mul, add_comm (sq q_s0 + sq p_s0), add_sub_cancel]
  have h_pump_pos :
      (0 : F) < m114_twoModeEnergy (m114_jtwpaBogoliubov u v ⟨q_s0, p_s0, 0, 0⟩) -
        m114_twoModeEnergy ⟨q_s0, p_s0, 0, 0⟩ := by
    rw [h_pump_gain]
    exact OrderedField.mul_pos (OrderedField.mul_pos two_pos (sq_pos_of_ne_zero hv_ne)) hE0
  exact ⟨h_pass_sp4, h_pass_energy, h_mr, h_mr_zero, h_pump_gain, h_pump_pos⟩

/-! ### 114.10 Concrete Rational `JTWPA` Amplifier & 9× EPR Squeezing Witness (`t = 1 / 2`) -/

/-- **Theorem 114.12 (`invented_m114_concrete_jtwpa_squeezing_and_caves_noise_rational_witness`)**:
    Constructive Rational `JTWPA` Bogoliubov & Caves Quantum Limit Witness over ANY `OrderedField F`:
    At rational squeezing parameter `t = 1 / 2`:
    1. `u(1 / 2) = 5 / 3` and `v(1 / 2) = 4 / 3`,
    2. `sq (5 / 3) = 25 / 9`, `sq (4 / 3) = 16 / 9`, and `sq (5 / 3) - sq (4 / 3) = 1`,
    3. Signal power gain `G = 25 / 9 > 1` with Caves' exact added noise `G - 1 = 16 / 9` half-quanta,
    4. Two-mode EPR joint-quadrature variance reduction factor `sq (5 / 3 - 4 / 3) = 1 / 9 < 1`
       (exact `9×` two-mode continuous-variable entanglement squeezing below vacuum), and
    5. Exact `Sp(4, F)` phase-space symplectic invariance for `m114_jtwpaBogoliubov (5 / 3) (4 / 3)`. -/
theorem invented_m114_concrete_jtwpa_squeezing_and_caves_noise_rational_witness :
    m114_bogoliubovU ((1 : F) / 2) = (5 : F) / 3 ∧
    m114_bogoliubovV ((1 : F) / 2) = (4 : F) / 3 ∧
    sq ((5 : F) / 3) = (25 : F) / 9 ∧
    sq ((4 : F) / 3) = (16 : F) / 9 ∧
    sq ((5 : F) / 3) - sq ((4 : F) / 3) = 1 ∧
    (1 : F) < ((25 : F) / 9) ∧
    ((25 : F) / 9) - 1 = (16 : F) / 9 ∧
    sq (((5 : F) / 3) - ((4 : F) / 3)) = (1 : F) / 9 ∧
    ((1 : F) / 9) < 1 ∧
    (∀ z1 z2 : m114_TwoModePhase F,
      m114_omega2 (m114_jtwpaBogoliubov ((5 : F) / 3) ((4 : F) / 3) z1)
        (m114_jtwpaBogoliubov ((5 : F) / 3) ((4 : F) / 3) z2) =
      m114_omega2 z1 z2) := by
  have h3_ne : (3 : F) ≠ 0 := ne_of_gt three_pos
  have h9_pos : (0 : F) < (9 : F) := OrderedField.mul_pos three_pos three_pos
  have h9_ne : (9 : F) ≠ 0 := ne_of_gt h9_pos
  have h_2sq : sq (2 : F) = 4 := by
    show (1 + 1 : F) * (1 + 1) = (1 + 1) + (1 + 1)
    rw [mul_add, mul_one]
  have h_3p1 : (3 : F) + 1 = 4 := by
    show ((1 + 1 : F) + 1) + 1 = (1 + 1) + (1 + 1)
    rw [add_assoc (1 + 1 : F) 1 1]
  have h_4m1 : (4 : F) - 1 = 3 := by
    rw [← h_3p1, add_sub_cancel]
  have h_5m4 : (5 : F) - 4 = 1 := by
    show ((4 : F) + 1) - 4 = 1
    rw [add_comm (4 : F) 1, add_sub_cancel (1 : F) 4]
  have h_sq_half : sq ((1 : F) / 2) = (1 : F) / 4 := by
    rw [m114_sq_div 1 2 two_ne_zero, h_2sq]
    unfold sq
    rw [mul_one]
  have h_1p_quarter : (1 : F) + ((1 : F) / 4) = (5 : F) / 4 := by
    have h44 : (1 : F) = (4 : F) / 4 := by
      rw [div_eq_mul_inv, mul_inv_cancel four_ne_zero]
    calc (1 : F) + ((1 : F) / 4)
      _ = ((4 : F) / 4) + ((1 : F) / 4) := by rw [← h44]
      _ = ((4 : F) + 1) / 4 := (m114_add_div 4 1 4).symm
      _ = (5 : F) / 4 := rfl
  have h_1m_quarter : (1 : F) - ((1 : F) / 4) = (3 : F) / 4 := by
    have h44 : (1 : F) = (4 : F) / 4 := by
      rw [div_eq_mul_inv, mul_inv_cancel four_ne_zero]
    calc (1 : F) - ((1 : F) / 4)
      _ = ((4 : F) / 4) - ((1 : F) / 4) := by rw [← h44]
      _ = ((4 : F) - 1) / 4 := (m114_sub_div 4 1 4).symm
      _ = (3 : F) / 4 := by rw [h_4m1]
  have h_34_ne : ((3 : F) / 4) ≠ 0 := ne_of_gt (div_pos three_pos four_pos)
  have h_u_eval : m114_bogoliubovU ((1 : F) / 2) = (5 : F) / 3 := by
    unfold m114_bogoliubovU
    rw [h_sq_half, h_1p_quarter, h_1m_quarter]
    apply Eq.symm
    apply (eq_div_iff_mul_eq h_34_ne).mpr
    rw [m114_div_mul_div_comm 3 4 5 3 four_ne_zero h3_ne,
        mul_comm (4 : F) 3, ← m114_div_mul_div_comm 3 3 5 4 h3_ne four_ne_zero,
        div_eq_mul_inv (3 : F) 3, mul_inv_cancel h3_ne, one_mul]
  have h_v_eval : m114_bogoliubovV ((1 : F) / 2) = (4 : F) / 3 := by
    unfold m114_bogoliubovV
    rw [h_sq_half, h_1m_quarter, mul_div_cancel_left 1 two_ne_zero]
    apply Eq.symm
    apply (eq_div_iff_mul_eq h_34_ne).mpr
    rw [m114_div_mul_div_comm 3 4 4 3 four_ne_zero h3_ne,
        mul_comm (4 : F) 3, ← m114_div_mul_div_comm 3 3 4 4 h3_ne four_ne_zero,
        div_eq_mul_inv (3 : F) 3, mul_inv_cancel h3_ne, one_mul,
        div_eq_mul_inv (4 : F) 4, mul_inv_cancel four_ne_zero]
  have h_sq_53 : sq ((5 : F) / 3) = (25 : F) / 9 := by
    rw [m114_sq_div 5 3 h3_ne]
    rfl
  have h_sq_43 : sq ((4 : F) / 3) = (16 : F) / 9 := by
    rw [m114_sq_div 4 3 h3_ne]
    rfl
  have h_5p4_eq_9 : (5 : F) + 4 = 9 := by
    have h33 : (9 : F) = (3 + 3) + 3 := by
      show (3 : F) * ((1 + 1) + 1) = (3 + 3) + 3
      rw [mul_add, mul_add, mul_one]
    have h3p3 : (3 : F) + 3 = 4 + 2 := by
      show ((2 : F) + 1) + (2 + 1) = (2 + 2) + (1 + 1)
      exact add_add_add_comm 2 1 2 1
    have h2p3 : (2 : F) + 3 = 1 + 4 := by
      calc (2 : F) + 3
        _ = 3 + (1 + 1) := add_comm (2 : F) 3
        _ = (3 + 1) + 1 := (add_assoc (3 : F) 1 1).symm
        _ = 4 + 1 := by rw [h_3p1]
        _ = 1 + 4 := add_comm (4 : F) 1
    rw [h33, h3p3, add_assoc (4 : F) 2 3, h2p3, ← add_assoc (4 : F) 1 4]
    rfl
  have h_25_m_16 : (25 : F) - 16 = 9 := by
    have hd : sq (5 : F) - sq (4 : F) = ((5 : F) - 4) * ((5 : F) + 4) := m114_diff_sq 5 4
    rw [h_5m4, h_5p4_eq_9, one_mul] at hd
    exact hd
  have h_unit_54 : sq ((5 : F) / 3) - sq ((4 : F) / 3) = 1 := by
    rw [h_sq_53, h_sq_43, ← m114_sub_div, h_25_m_16, div_eq_mul_inv, mul_inv_cancel h9_ne]
  have h_16_pos : (0 : F) < (16 : F) := OrderedField.mul_pos four_pos four_pos
  have h_25_m_9 : (25 : F) - 9 = 16 := by
    calc (25 : F) - 9
      _ = (25 : F) - ((25 : F) - 16) := by rw [← h_25_m_16]
      _ = 16 := by rw [sub_eq_add_neg 25, neg_sub, add_comm, sub_add_cancel]
  have h_G_gt1 : (1 : F) < ((25 : F) / 9) := by
    apply (m114_lt_div_iff_mul_lt h9_pos).mpr
    rw [one_mul]
    apply lt_of_sub_pos
    rw [h_25_m_9]
    exact h_16_pos
  have h_caves_16_9 : ((25 : F) / 9) - 1 = (16 : F) / 9 := by
    have h99 : (1 : F) = (9 : F) / 9 := by
      rw [div_eq_mul_inv, mul_inv_cancel h9_ne]
    calc ((25 : F) / 9) - 1
      _ = ((25 : F) / 9) - ((9 : F) / 9) := by rw [← h99]
      _ = ((25 : F) - 9) / 9 := (m114_sub_div 25 9 9).symm
      _ = (16 : F) / 9 := by rw [h_25_m_9]
  have h_epr_19 : sq (((5 : F) / 3) - ((4 : F) / 3)) = (1 : F) / 9 := by
    have h_diff : ((5 : F) / 3) - ((4 : F) / 3) = (1 : F) / 3 := by
      rw [← m114_sub_div, h_5m4]
    rw [h_diff, m114_sq_div 1 3 h3_ne]
    unfold sq
    rw [mul_one]
    rfl
  have h_19_lt1 : ((1 : F) / 9) < 1 := by
    apply (m114_div_lt_iff_lt_mul h9_pos).mpr
    rw [one_mul]
    have h_9m1 : (9 : F) - 1 = 4 + 4 := by
      rw [← h_5p4_eq_9]
      show (((4 : F) + 1) + 4) - 1 = 4 + 4
      rw [add_comm ((4 : F) + 1) 4, ← add_assoc (4 : F) 4 1, add_sub_cancel]
    apply lt_of_sub_pos
    rw [h_9m1]
    exact add_pos four_pos four_pos
  have h_sp4 : ∀ z1 z2 : m114_TwoModePhase F,
      m114_omega2 (m114_jtwpaBogoliubov ((5 : F) / 3) ((4 : F) / 3) z1)
        (m114_jtwpaBogoliubov ((5 : F) / 3) ((4 : F) / 3) z2) =
      m114_omega2 z1 z2 := by
    intro z1 z2
    rw [m114_omega2_jtwpaBogoliubov_scale, h_unit_54, one_mul]
  exact ⟨h_u_eval, h_v_eval, h_sq_53, h_sq_43, h_unit_54, h_G_gt1, h_caves_16_9,
         h_epr_19, h_19_lt1, h_sp4⟩

end SymplecticGroupWilliamsonNormalModesAndBogoliubovAmplifierModule
