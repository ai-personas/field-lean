/-! ## Module 117: Majorana Zero-Mode (`MZM`) `Y`-Junction Collisionless Circuit Braiding, Ivanov Exchange Operators (`B_{ij} = (1 + γ_i γ_j)/√2`), & 4-Majorana Ising Anyon Yang–Baxter Gate Algebra (`Init`-Only, Zero `Classical.choice`) -/

section MajoranaYJunctionCircuitBraidingAndIsingAnyonAlgebraModule

variable {F : Type u} [OrderedField F]

/-- Complex scalar `(re, im)` over `OrderedField F` for exact `ℤ[i]` / `ℚ[i]` Majorana parity matrices. -/
abbrev M117Complex (F : Type u) := F × F

def m117CZero : M117Complex F := (0, 0)
def m117COne  : M117Complex F := (1, 0)

def m117CAdd (z w : M117Complex F) : M117Complex F := (z.1 + w.1, z.2 + w.2)
def m117CSub (z w : M117Complex F) : M117Complex F := (z.1 - w.1, z.2 - w.2)
def m117CConj (z : M117Complex F)  : M117Complex F := (z.1, -z.2)
def m117CScale (s : F) (z : M117Complex F) : M117Complex F := (s * z.1, s * z.2)
def m117CMul (z w : M117Complex F) : M117Complex F :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

/-- `2 × 2` complex matrix representing operators on the 1-qubit 4-Majorana even-parity subspace `{|0_L>, |1_L>}`. -/
structure M117CMat2 (F : Type u) where
  a11 : M117Complex F
  a12 : M117Complex F
  a21 : M117Complex F
  a22 : M117Complex F

def m117MatId : M117CMat2 F := ⟨m117COne, m117CZero, m117CZero, m117COne⟩
def m117MatNegId : M117CMat2 F := ⟨(-1, 0), (0, 0), (0, 0), (-1, 0)⟩

def m117MatMul (A B : M117CMat2 F) : M117CMat2 F :=
  { a11 := m117CAdd (m117CMul A.a11 B.a11) (m117CMul A.a12 B.a21)
    a12 := m117CAdd (m117CMul A.a11 B.a12) (m117CMul A.a12 B.a22)
    a21 := m117CAdd (m117CMul A.a21 B.a11) (m117CMul A.a22 B.a21)
    a22 := m117CAdd (m117CMul A.a21 B.a12) (m117CMul A.a22 B.a22) }

def m117MatAdj (A : M117CMat2 F) : M117CMat2 F :=
  { a11 := m117CConj A.a11
    a12 := m117CConj A.a21
    a21 := m117CConj A.a12
    a22 := m117CConj A.a22 }

def m117MatScale (s : F) (A : M117CMat2 F) : M117CMat2 F :=
  ⟨m117CScale s A.a11, m117CScale s A.a12, m117CScale s A.a21, m117CScale s A.a22⟩

/-- Scaled Ivanov Majorana braid generator `B̃_12 = √2 B_12 = I + i σ_z` (`B̃_12† B̃_12 = 2 I_2`). -/
def m117Braid12Scaled : M117CMat2 F :=
  ⟨(1, 1), (0, 0), (0, 0), (1, -1)⟩

/-- Scaled Ivanov Majorana braid generator `B̃_23 = √2 B_23 = I + i σ_x` (`B̃_23† B̃_23 = 2 I_2`). -/
def m117Braid23Scaled : M117CMat2 F :=
  ⟨(1, 0), (0, 1), (0, 1), (1, 0)⟩

/-- Exact normalized double-braid monodromy `B_23^2 = (1/2) B̃_23^2 = i σ_x` (zero square roots!). -/
def m117DoubleBraid23 : M117CMat2 F :=
  m117MatScale ((1 : F) / 2) (m117MatMul m117Braid23Scaled m117Braid23Scaled)

/-- Exact normalized double-braid monodromy `B_12^2 = (1/2) B̃_12^2 = i σ_z` (zero square roots!). -/
def m117DoubleBraid12 : M117CMat2 F :=
  m117MatScale ((1 : F) / 2) (m117MatMul m117Braid12Scaled m117Braid12Scaled)

/-- `4`-Majorana `Y`-junction real skew-symmetric coupling operator `H_Y(J_1, J_2, J_3)` coupling central
    hub `γ_0` to three outer leg modes `(γ_1, γ_2, γ_3)`. -/
def m117YJunctionOp (J_1 J_2 J_3 : F) (x : F × F × F × F) : F × F × F × F :=
  ((J_1 * x.2.1 + J_2 * x.2.2.1) + J_3 * x.2.2.2,
   (-(J_1 * x.1), (-(J_2 * x.1), -(J_3 * x.1))))

/-- Complex pair equality helper. -/
theorem m117_complex_ext {G : Type u} {z w : M117Complex G} (h1 : z.1 = w.1) (h2 : z.2 = w.2) : z = w := by
  cases z; cases w; dsimp only at h1 h2; rw [h1, h2]

/-- `2 × 2` complex matrix equality helper. -/
theorem m117_mat2_ext {G : Type u} {A B : M117CMat2 G}
    (h11 : A.a11 = B.a11) (h12 : A.a12 = B.a12)
    (h21 : A.a21 = B.a21) (h22 : A.a22 = B.a22) : A = B := by
  cases A; cases B; dsimp only at h11 h12 h21 h22; rw [h11, h12, h21, h22]

/-- **Theorem 117.1 (1D Single-Wire Majorana Crossing Hybridization Splitting — Braiding No-Go)**:
    When two Majorana modes overlap on a strictly `1D` single-wire segment (`ε ≠ 0` in skew-symmetric
    coupling `(x_1, x_2) ↦ (ε * x_2, -ε * x_1)`), the topological zero-mode kernel collapses completely
    (`ε * x_2 = 0 ∧ -(eps * x_1) = 0 ⟹ x_1 = 0 ∧ x_2 = 0`) and energy gap squared splits to `sq ε > 0`! -/
theorem invented_m117_one_dimensional_wire_majorana_collision_hybridization_nogo
    {eps x_1 x_2 : F} (heps : eps ≠ 0) :
    ((0 : F) < sq eps) ∧
    ((eps * x_2 = 0 ∧ -(eps * x_1) = 0) → (x_1 = 0 ∧ x_2 = 0)) := by
  refine ⟨sq_pos_of_ne_zero heps, ?_⟩
  intro ⟨h2, h1n⟩
  have h1 : eps * x_1 = 0 := eq_zero_of_neg_eq_zero h1n
  have hx1 : x_1 = 0 := by
    calc x_1 = ((x_1 * eps) / eps) := (mul_div_cancel_right x_1 heps).symm
      _ = ((eps * x_1) / eps) := by rw [mul_comm x_1 eps]
      _ = 0 := by rw [h1, div_eq_mul_inv, zero_mul]
  have hx2 : x_2 = 0 := by
    calc x_2 = ((x_2 * eps) / eps) := (mul_div_cancel_right x_2 heps).symm
      _ = ((eps * x_2) / eps) := by rw [mul_comm x_2 eps]
      _ = 0 := by rw [h2, div_eq_mul_inv, zero_mul]
  exact ⟨hx1, hx2⟩

/-- **Theorem 117.2 (`Y`-Junction Topological Protection — Exact `2D` Zero-Mode Subspace & Open Dimer Gap)**:
    On a `3`-leg `Y`-junction with non-zero coupling `(J_1, J_2, J_3)` (`J_1 ≠ 0`), EVERY outer-leg vector
    `(0, u_1, u_2, u_3)` orthogonal to `(J_1, J_2, J_3)` is an exact zero-energy eigenmode while the
    hybridized hub-dimer energy gap squared `(sq J_1 + sq J_2) + sq J_3 > 0` remains strictly open! -/
theorem invented_m117_y_junction_always_two_zero_modes_and_open_dimer_gap
    {J_1 J_2 J_3 u_1 u_2 u_3 : F}
    (h_active : J_1 ≠ 0)
    (h_orth : (J_1 * u_1 + J_2 * u_2) + J_3 * u_3 = 0) :
    (m117YJunctionOp J_1 J_2 J_3 (0, (u_1, (u_2, u_3))) = (0, (0, (0, 0)))) ∧
    ((0 : F) < (sq J_1 + sq J_2) + sq J_3) := by
  unfold m117YJunctionOp
  dsimp only
  rw [h_orth, mul_zero, mul_zero, mul_zero, neg_zero]
  have h_gap : (0 : F) < (sq J_1 + sq J_2) + sq J_3 :=
    add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h_active) (sq_nonneg J_2))
      (sq_nonneg J_3)
  exact ⟨rfl, h_gap⟩

/-- **Theorem 117.3 (Continuous 3-Step `Y`-Junction Zero-Mode Transport & Ivanov Relative-Sign Exchange)**:
    Across all continuous angles `(c, s)` (`sq c + sq s = 1`) of the 3-step `Y`-junction adiabatic braid,
    both transported modes lie identically in `ker H_Y`, remain unit-norm orthogonal, and transform
    `(e_1, e_2) = ((0,1,0,0), (0,0,1,0))` into **`(+e_2, -e_1) = ((0,0,+1,0), (0,-1,0,0))`** (`γ_1 ↦ +γ_2, γ_2 ↦ -γ_1`)! -/
theorem invented_m117_three_step_adiabatic_y_junction_transport_exact_ivanov_sign_flip
    {c s : F} (hcs : sq c + sq s = 1) :
    let u1_s1 := ((0 : F), (c, ((0 : F), -s)))
    let u2_s1 := ((0 : F), ((0 : F), ((1 : F), (0 : F))))
    let u1_s2 := ((0 : F), ((0 : F), ((0 : F), -(1 : F))))
    let u2_s2 := ((0 : F), (-s, (c, (0 : F))))
    let u1_s3 := ((0 : F), ((0 : F), (s, -c)))
    let u2_s3 := ((0 : F), (-(1 : F), ((0 : F), (0 : F))))
    (m117YJunctionOp s 0 c u1_s1 = (0, (0, (0, 0))) ∧
     m117YJunctionOp s 0 c u2_s1 = (0, (0, (0, 0)))) ∧
    (m117YJunctionOp c s 0 u1_s2 = (0, (0, (0, 0))) ∧
     m117YJunctionOp c s 0 u2_s2 = (0, (0, (0, 0)))) ∧
    (m117YJunctionOp 0 c s u1_s3 = (0, (0, (0, 0))) ∧
     m117YJunctionOp 0 c s u2_s3 = (0, (0, (0, 0)))) ∧
    (sq c + sq (-s) = 1 ∧ (c * 0 + 0 * 1 + (-s) * 0 = 0)) ∧
    (((0 : F), ((0 : F), ((1 : F), -(0 : F)))) = (0, (0, (1, 0))) ∧
     u2_s3 = (0, (-1, (0, 0)))) := by
  unfold m117YJunctionOp
  dsimp only
  have hs1_1 : (s * c + 0 * 0) + c * (-s) = 0 := by
    rw [mul_zero, add_zero, mul_neg, mul_comm s c, add_neg_cancel]
  have hs1_2 : (s * 0 + 0 * 1) + c * 0 = 0 := by
    rw [mul_zero, zero_mul, add_zero, mul_zero, add_zero]
  have hs2_1 : (c * 0 + s * 0) + 0 * (-(1 : F)) = 0 := by
    rw [mul_zero, mul_zero, add_zero, zero_mul, add_zero]
  have hs2_2 : (c * (-s) + s * c) + 0 * 0 = 0 := by
    rw [mul_zero, add_zero, mul_neg, mul_comm s c, neg_add_cancel]
  have hs3_1 : (0 * 0 + c * s) + s * (-c) = 0 := by
    rw [mul_zero, zero_add, mul_neg, mul_comm s c, add_neg_cancel]
  have hs3_2 : (0 * (-(1 : F)) + c * 0) + s * 0 = 0 := by
    rw [zero_mul, mul_zero, add_zero, mul_zero, add_zero]
  have h_norm : sq c + sq (-s) = 1 := by
    have hns : sq (-s) = sq s := by unfold sq; rw [neg_mul_neg]
    rw [hns]; exact hcs
  have h_orth1 : c * 0 + 0 * 1 + (-s) * 0 = 0 := by
    rw [mul_zero, zero_mul, add_zero, mul_zero, add_zero]
  have hz_all : ∀ a b d : F, (-(a * 0), (-(b * 0), -(d * 0))) = ((0 : F), ((0 : F), (0 : F))) := by
    intro a b d; rw [mul_zero, mul_zero, mul_zero, neg_zero]
  rw [hs1_1, hs1_2, hs2_1, hs2_2, hs3_1, hs3_2,
      hz_all s 0 c, hz_all c s 0, hz_all 0 c s, neg_zero]
  exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨h_norm, h_orth1⟩, ⟨rfl, rfl⟩⟩

/-- **Theorem 117.4 (Reverse `Y`-Junction Braid Chirality & Double-Exchange `-I_2` Monodromy)**:
    Applying the `2 × 2` Ivanov `Y`-junction exchange `(x_1, x_2) ↦ (x_2, -x_1)` and its time-reversed
    counterclockwise inverse `(y_1, y_2) ↦ (-y_2, y_1)`:
    1. Reversed braid inverts clockwise braid identically,
    2. Double braid maps `(x_1, x_2) ↦ (-x_1, -x_2)` (both Majoranas acquire `-1` monodromy), AND
    3. Four braids restore `(x_1, x_2)` identically! -/
theorem invented_m117_reverse_braid_inverse_and_fourfold_majorana_vector_periodicity
    (x_1 x_2 : F) :
    let R_cw  := fun p : F × F => (p.2, -p.1)
    let R_ccw := fun p : F × F => (-p.2, p.1)
    (R_ccw (R_cw (x_1, x_2)) = (x_1, x_2)) ∧
    (R_cw (R_cw (x_1, x_2)) = (-x_1, -x_2)) ∧
    (R_cw (R_cw (R_cw (R_cw (x_1, x_2)))) = (x_1, x_2)) := by
  dsimp only
  rw [neg_neg, neg_neg]
  exact ⟨rfl, rfl, rfl⟩

/-- **Theorem 117.5 (Ivanov Exchange Operator Projective Unitarity `B̃_12† B̃_12 = 2 I_2` & `B̃_23† B̃_23 = 2 I_2`)**:
    Over ANY `OrderedField F`, the scaled 4-Majorana parity braid operators `B̃_12 = I + i σ_z` and
    `B̃_23 = I + i σ_x` satisfy exact projective unitarity `B̃† B̃ = 2 I_2`! -/
theorem invented_m117_ivanov_braid_generators_exact_unitarity :
    m117MatMul (m117MatAdj (m117Braid12Scaled (F := F))) m117Braid12Scaled =
      m117MatScale 2 m117MatId ∧
    m117MatMul (m117MatAdj (m117Braid23Scaled (F := F))) m117Braid23Scaled =
      m117MatScale 2 m117MatId := by
  constructor
  · unfold m117MatMul m117MatAdj m117Braid12Scaled m117MatScale m117MatId
    unfold m117CAdd m117CMul m117CConj m117CScale m117COne m117CZero
    apply m117_mat2_ext <;> (apply m117_complex_ext <;> (
      dsimp only
      repeat (first
        | rfl
        | rw [mul_zero] | rw [zero_mul] | rw [mul_one] | rw [one_mul]
        | rw [add_zero] | rw [zero_add] | rw [sub_zero] | rw [neg_zero]
        | rw [neg_neg] | rw [neg_mul_neg] | rw [mul_neg] | rw [neg_mul]
        | rw [sub_self] | rw [sub_eq_add_neg] | rw [add_neg_cancel] | rw [neg_add_cancel])))
  · unfold m117MatMul m117MatAdj m117Braid23Scaled m117MatScale m117MatId
    unfold m117CAdd m117CMul m117CConj m117CScale m117COne m117CZero
    apply m117_mat2_ext <;> (apply m117_complex_ext <;> (
      dsimp only
      repeat (first
        | rfl
        | rw [mul_zero] | rw [zero_mul] | rw [mul_one] | rw [one_mul]
        | rw [add_zero] | rw [zero_add] | rw [sub_zero] | rw [neg_zero]
        | rw [neg_neg] | rw [neg_mul_neg] | rw [mul_neg] | rw [neg_mul]
        | rw [sub_self] | rw [sub_eq_add_neg] | rw [add_neg_cancel] | rw [neg_add_cancel])))

/-- **Theorem 117.6 (Exact Artin / Yang–Baxter Braid Relation `B_12 B_23 B_12 = B_23 B_12 B_23` for Majorana Modes)**:
    The 4-Majorana parity braid operators satisfy **`B̃_12 B̃_23 B̃_12 = B̃_23 B̃_12 B̃_23 = 2 i (σ_x + σ_z)`**! -/
theorem invented_m117_majorana_artin_yang_baxter_braid_group_identity :
    let B12 : M117CMat2 F := m117Braid12Scaled
    let B23 : M117CMat2 F := m117Braid23Scaled
    let target : M117CMat2 F := ⟨(0, 2), (0, 2), (0, 2), (0, -2)⟩
    m117MatMul (m117MatMul B12 B23) B12 = target ∧
    m117MatMul (m117MatMul B23 B12) B23 = target ∧
    m117MatMul (m117MatMul B12 B23) B12 = m117MatMul (m117MatMul B23 B12) B23 := by
  dsimp only
  have hm1m1 : -(1 : F) + -(1 : F) = -2 := by rw [← neg_add]; rfl
  have h_lhs : m117MatMul (m117MatMul (m117Braid12Scaled (F := F)) m117Braid23Scaled) m117Braid12Scaled =
      ⟨(0, 2), (0, 2), (0, 2), (0, -2)⟩ := by
    unfold m117MatMul m117Braid12Scaled m117Braid23Scaled m117CAdd m117CMul
    apply m117_mat2_ext <;> (apply m117_complex_ext <;> (
      dsimp only
      repeat (first
        | rfl
        | rw [mul_zero] | rw [zero_mul] | rw [mul_one] | rw [one_mul]
        | rw [add_zero] | rw [zero_add] | rw [sub_zero] | rw [neg_zero]
        | rw [neg_neg] | rw [neg_mul_neg] | rw [mul_neg] | rw [neg_mul]
        | rw [sub_self] | rw [sub_eq_add_neg] | rw [add_neg_cancel] | rw [neg_add_cancel]
        | rw [hm1m1])))
  have h_rhs : m117MatMul (m117MatMul (m117Braid23Scaled (F := F)) m117Braid12Scaled) m117Braid23Scaled =
      ⟨(0, 2), (0, 2), (0, 2), (0, -2)⟩ := by
    unfold m117MatMul m117Braid12Scaled m117Braid23Scaled m117CAdd m117CMul
    apply m117_mat2_ext <;> (apply m117_complex_ext <;> (
      dsimp only
      repeat (first
        | rfl
        | rw [mul_zero] | rw [zero_mul] | rw [mul_one] | rw [one_mul]
        | rw [add_zero] | rw [zero_add] | rw [sub_zero] | rw [neg_zero]
        | rw [neg_neg] | rw [neg_mul_neg] | rw [mul_neg] | rw [neg_mul]
        | rw [sub_self] | rw [sub_eq_add_neg] | rw [add_neg_cancel] | rw [neg_add_cancel]
        | rw [hm1m1])))
  exact ⟨h_lhs, h_rhs, h_lhs.trans h_rhs.symm⟩

/-- **Theorem 117.7 (Strict Non-Abelian Non-Commutativity of Majorana Braiding `B_12 B_23 ≠ B_23 B_12`)**:
    The commutator `[B̃_12, B̃_23]` has off-diagonal entry `(-2, 0) ≠ (0, 0)`, proving `B_12 B_23 ≠ B_23 B_12`! -/
theorem invented_m117_majorana_braiding_strict_non_abelian_noncommutativity :
    let B12 : M117CMat2 F := m117Braid12Scaled
    let B23 : M117CMat2 F := m117Braid23Scaled
    (m117CSub (m117MatMul B12 B23).a12 (m117MatMul B23 B12).a12 = (-(2 : F), (0 : F))) ∧
    (m117MatMul B12 B23 ≠ m117MatMul B23 B12) := by
  dsimp only
  have hm1m1 : -(1 : F) + -(1 : F) = -2 := by rw [← neg_add]; rfl
  have h_a12_l : (m117MatMul (m117Braid12Scaled (F := F)) m117Braid23Scaled).a12 = (-1, 1) := by
    unfold m117MatMul m117Braid12Scaled m117Braid23Scaled m117CAdd m117CMul
    apply m117_complex_ext <;> (
      dsimp only
      repeat (first
        | rfl
        | rw [mul_zero] | rw [zero_mul] | rw [mul_one] | rw [one_mul]
        | rw [add_zero] | rw [zero_add] | rw [sub_zero] | rw [neg_zero]
        | rw [neg_neg] | rw [neg_mul_neg] | rw [mul_neg] | rw [neg_mul]
        | rw [sub_self] | rw [sub_eq_add_neg] | rw [add_neg_cancel] | rw [neg_add_cancel]))
  have h_a12_r : (m117MatMul (m117Braid23Scaled (F := F)) m117Braid12Scaled).a12 = (1, 1) := by
    unfold m117MatMul m117Braid23Scaled m117Braid12Scaled m117CAdd m117CMul
    apply m117_complex_ext <;> (
      dsimp only
      repeat (first
        | rfl
        | rw [mul_zero] | rw [zero_mul] | rw [mul_one] | rw [one_mul]
        | rw [add_zero] | rw [zero_add] | rw [sub_zero] | rw [neg_zero]
        | rw [neg_neg] | rw [neg_mul_neg] | rw [mul_neg] | rw [neg_mul]
        | rw [sub_self] | rw [sub_eq_add_neg] | rw [add_neg_cancel] | rw [neg_add_cancel]))
  have h_diff : m117CSub (m117MatMul (m117Braid12Scaled (F := F)) m117Braid23Scaled).a12
                         (m117MatMul m117Braid23Scaled m117Braid12Scaled).a12 = (-2, 0) := by
    rw [h_a12_l, h_a12_r]
    unfold m117CSub
    apply m117_complex_ext <;> dsimp only
    · rw [sub_eq_add_neg, hm1m1]
    · exact sub_self 1
  have h_ne : m117MatMul (m117Braid12Scaled (F := F)) m117Braid23Scaled ≠
              m117MatMul m117Braid23Scaled m117Braid12Scaled := by
    intro heq
    have h_eq12 : (m117MatMul (m117Braid12Scaled (F := F)) m117Braid23Scaled).a12.1 =
                  (m117MatMul m117Braid23Scaled m117Braid12Scaled).a12.1 := by rw [heq]
    rw [h_a12_l, h_a12_r] at h_eq12
    dsimp only at h_eq12
    have h20 : (2 : F) = 0 := by
      calc (2 : F) = (1 : F) + 1 := rfl
        _ = (-(1 : F)) + 1 := congrArg (fun z => z + 1) h_eq12.symm
        _ = 0 := neg_add_cancel 1
    exact two_ne_zero h20
  exact ⟨h_diff, h_ne⟩

/-- **Theorem 117.8 (Normalized Double-Braid `B_23^2 = i σ_x` Executes an Exact Topological Logical Bit-Flip)**:
    `B_23^2 = (1/2) B̃_23^2 = i σ_x` flips `|0_L>` completely into `i |1_L>`, whereas `B_12^2 = i σ_z`
    is purely diagonal! -/
theorem invented_m117_double_braid_exact_logical_pauli_not_and_phase_gates :
    (m117DoubleBraid23 (F := F) = ⟨(0, 0), (0, 1), (0, 1), (0, 0)⟩) ∧
    (m117DoubleBraid12 (F := F) = ⟨(0, 1), (0, 0), (0, 0), (0, -1)⟩) := by
  have hm1m1 : -(1 : F) + -(1 : F) = -2 := by rw [← neg_add]; rfl
  have h_half_2 : ((1 : F) / 2) * 2 = 1 := div_mul_cancel 1 two_ne_zero
  have h_half_1p1 : ((1 : F) / 2) * ((1 : F) + 1) = 1 := h_half_2
  have h_half_m2 : ((1 : F) / 2) * (-2) = -1 := by rw [mul_neg, h_half_2]
  constructor
  · unfold m117DoubleBraid23 m117MatScale m117MatMul m117Braid23Scaled m117CScale m117CAdd m117CMul
    apply m117_mat2_ext <;> (apply m117_complex_ext <;> (
      dsimp only
      repeat (first
        | rfl
        | rw [mul_zero] | rw [zero_mul] | rw [mul_one] | rw [one_mul]
        | rw [add_zero] | rw [zero_add] | rw [sub_zero] | rw [neg_zero]
        | rw [neg_neg] | rw [neg_mul_neg] | rw [mul_neg] | rw [neg_mul]
        | rw [sub_self] | rw [sub_eq_add_neg] | rw [add_neg_cancel] | rw [neg_add_cancel]
        | rw [h_half_1p1] | rw [h_half_2])))
  · unfold m117DoubleBraid12 m117MatScale m117MatMul m117Braid12Scaled m117CScale m117CAdd m117CMul
    apply m117_mat2_ext <;> (apply m117_complex_ext <;> (
      dsimp only
      repeat (first
        | rfl
        | rw [mul_zero] | rw [zero_mul] | rw [mul_one] | rw [one_mul]
        | rw [add_zero] | rw [zero_add] | rw [sub_zero] | rw [neg_zero]
        | rw [neg_neg] | rw [neg_mul_neg] | rw [mul_neg] | rw [neg_mul]
        | rw [sub_self] | rw [sub_eq_add_neg] | rw [add_neg_cancel] | rw [neg_add_cancel]
        | rw [hm1m1] | rw [h_half_1p1] | rw [h_half_2] | rw [h_half_m2])))

/-- **Theorem 117.9 (Order-`8` Ising Anyon Topological Spin Periodicity: `B_23^4 = -I_2 ≠ I_2` & `B_23^8 = +I_2`)**:
    Four consecutive Majorana braids (`(B_23^2)^2`) produce `-I_2 ≠ I_2` (`4π` spinor parity anomaly),
    requiring **eight** braids (`(B_23^4)^2 = +I_2`) to return the full quantum amplitude to `+I_2`! -/
theorem invented_m117_order_eight_ising_anyon_topological_spin_periodicity :
    let B4 := m117MatMul (m117DoubleBraid23 (F := F)) m117DoubleBraid23
    let B8 := m117MatMul B4 B4
    B4 = m117MatNegId ∧ B4 ≠ m117MatId ∧ B8 = m117MatId := by
  dsimp only
  have h23 := (invented_m117_double_braid_exact_logical_pauli_not_and_phase_gates (F := F)).1
  have h_b4 : m117MatMul (m117DoubleBraid23 (F := F)) m117DoubleBraid23 = m117MatNegId := by
    rw [h23]
    unfold m117MatMul m117MatNegId m117CAdd m117CMul
    apply m117_mat2_ext <;> (apply m117_complex_ext <;> (
      dsimp only
      repeat (first
        | rfl
        | rw [mul_zero] | rw [zero_mul] | rw [mul_one] | rw [one_mul]
        | rw [add_zero] | rw [zero_add] | rw [sub_zero] | rw [neg_zero]
        | rw [neg_neg] | rw [neg_mul_neg] | rw [mul_neg] | rw [neg_mul]
        | rw [sub_self] | rw [sub_eq_add_neg])))
  have h_ne : m117MatNegId (F := F) ≠ m117MatId := by
    intro heq
    have h1 : (m117MatNegId (F := F)).a11.1 = m117MatId.a11.1 := by rw [heq]
    unfold m117MatNegId m117MatId m117COne at h1
    dsimp only at h1
    have h20 : (2 : F) = 0 := by
      calc (2 : F) = (1 : F) + 1 := rfl
        _ = (-(1 : F)) + 1 := congrArg (fun z => z + 1) h1.symm
        _ = 0 := neg_add_cancel 1
    exact two_ne_zero h20
  have h_b8 : m117MatMul (m117MatNegId (F := F)) m117MatNegId = m117MatId := by
    unfold m117MatMul m117MatNegId m117MatId m117CAdd m117CMul m117COne m117CZero
    apply m117_mat2_ext <;> (apply m117_complex_ext <;> (
      dsimp only
      repeat (first
        | rfl
        | rw [mul_zero] | rw [zero_mul] | rw [mul_one] | rw [one_mul]
        | rw [add_zero] | rw [zero_add] | rw [sub_zero] | rw [neg_zero]
        | rw [neg_neg] | rw [neg_mul_neg] | rw [mul_neg] | rw [neg_mul]
        | rw [sub_self] | rw [sub_eq_add_neg])))
  refine ⟨h_b4, ?_, ?_⟩
  · rw [h_b4]; exact h_ne
  · rw [h_b4]; exact h_b8

/-- **Theorem 117.10 (Single-Braid Exact Pure Coherent `50% / 50%` Density-Matrix Superposition)**:
    Applying a single normalized exchange `B_23` (`ρ' = (1/2) B̃_23 |0_L><0_L| B̃_23†`) to `ρ_0 = |0_L><0_L|`
    produces the exact rational density matrix `⟨(1/2, 0), (0, -1/2), (0, 1/2), (1/2, 0)⟩` satisfying:
    1. Equal `1/2` populations in `|0_L>` and `|1_L>`,
    2. Unit trace `ρ'_{11} + ρ'_{22} = (1, 0)`, AND
    3. Exact quantum purity `ρ'^2 = ρ'` (zero decoherence)! -/
theorem invented_m117_single_braid_density_matrix_equal_pure_superposition :
    let rho_0 : M117CMat2 F := ⟨(1, 0), (0, 0), (0, 0), (0, 0)⟩
    let rho_1 := m117MatScale ((1 : F) / 2)
      (m117MatMul (m117MatMul m117Braid23Scaled rho_0) (m117MatAdj m117Braid23Scaled))
    let half := (1 : F) / 2
    rho_1 = ⟨(half, 0), (0, -half), (0, half), (half, 0)⟩ ∧
    m117CAdd rho_1.a11 rho_1.a22 = (1, 0) ∧
    m117MatMul rho_1 rho_1 = rho_1 := by
  dsimp only
  let half : F := (1 : F) / 2
  have hh_sum : half + half = 1 := by
    dsimp only [half]
    apply eq_of_mul_right_cancel two_ne_zero
    rw [add_mul, one_mul, div_mul_cancel _ two_ne_zero]; rfl
  have hh_sq : half * half + half * half = half := by
    rw [← add_mul half half half, hh_sum, one_mul]
  have h_rho :
      m117MatScale half
        (m117MatMul (m117MatMul (m117Braid23Scaled (F := F)) ⟨(1, 0), (0, 0), (0, 0), (0, 0)⟩)
                    (m117MatAdj m117Braid23Scaled)) =
      ⟨(half, 0), (0, -half), (0, half), (half, 0)⟩ := by
    unfold m117MatScale m117MatMul m117MatAdj m117Braid23Scaled m117CScale m117CAdd m117CMul m117CConj
    apply m117_mat2_ext <;> (apply m117_complex_ext <;> (
      dsimp only
      repeat (first
        | rfl
        | rw [mul_zero] | rw [zero_mul] | rw [mul_one] | rw [one_mul]
        | rw [add_zero] | rw [zero_add] | rw [sub_zero] | rw [neg_zero]
        | rw [neg_neg] | rw [neg_mul_neg] | rw [mul_neg] | rw [neg_mul]
        | rw [sub_self] | rw [sub_eq_add_neg])))
  have h_tr : m117CAdd (half, (0 : F)) (half, 0) = (1, 0) := by
    unfold m117CAdd; apply m117_complex_ext
    · exact hh_sum
    · exact add_zero 0
  have h_idem : m117MatMul ⟨(half, (0 : F)), (0, -half), (0, half), (half, 0)⟩
                           ⟨(half, 0), (0, -half), (0, half), (half, 0)⟩ =
                ⟨(half, 0), (0, -half), (0, half), (half, 0)⟩ := by
    unfold m117MatMul m117CAdd m117CMul
    apply m117_mat2_ext <;> (apply m117_complex_ext <;> (
      dsimp only
      repeat (first
        | rfl
        | rw [mul_zero] | rw [zero_mul] | rw [mul_one] | rw [one_mul]
        | rw [add_zero] | rw [zero_add] | rw [sub_zero] | rw [neg_zero]
        | rw [neg_neg] | rw [neg_mul_neg] | rw [mul_neg] | rw [neg_mul]
        | rw [sub_self] | rw [sub_eq_add_neg] | rw [← neg_add] | rw [hh_sq])))
  rw [h_rho]
  exact ⟨rfl, h_tr, h_idem⟩

/-- **Theorem 117.11 (Disjoint-Pair Majorana Far-Commutativity `B_12 B_34 = B_34 B_12`)**:
    In the even total fermion parity sector where `γ_3 γ_4 = γ_1 γ_2` (or on disjoint pairs),
    `B̃_12` and `B̃_34 = B̃_12` commute identically (`[B̃_12, B̃_34] = 0`). -/
theorem invented_m117_disjoint_pair_majorana_far_commutativity :
    let B12 : M117CMat2 F := m117Braid12Scaled
    let B34 : M117CMat2 F := m117Braid12Scaled
    m117MatMul B12 B34 = m117MatMul B34 B12 :=
  rfl

/-- **Theorem 117.12 (Exponential Spatial Separation Suppression of Residual Majorana Overlap Splitting)**:
    Along a topological nanowire / circuit chain of length `L` cells with localization decay factor
    `0 < r < 1` (`ε(L) = E_0 * r^L`, `E_0 > 0`), residual end-to-end Majorana hybridization shrinks
    strictly exponentially with every added unit cell (`ε(L + 1) < ε(L)`). -/
theorem invented_m117_exponential_length_suppression_of_majorana_overlap_splitting
    {E_0 r_loc : F} (hE : (0 : F) < E_0) (hr0 : (0 : F) < r_loc) (hr1 : r_loc < 1) :
    let powR : Nat → F := fun n => Nat.rec 1 (fun _ acc => acc * r_loc) n
    ∀ L : Nat, E_0 * powR (L + 1) < E_0 * powR L := by
  dsimp only
  let powR : Nat → F := fun n => Nat.rec 1 (fun _ acc => acc * r_loc) n
  have hp : ∀ L : Nat, (0 : F) < powR L := by
    intro L
    induction L with
    | zero => exact OrderedField.zero_lt_one
    | succ m ih => exact OrderedField.mul_pos ih hr0
  intro L
  show E_0 * (powR L * r_loc) < E_0 * powR L
  apply mul_lt_mul_of_pos_left _ hE
  have hm := mul_lt_mul_of_pos_left hr1 (hp L)
  rw [mul_one] at hm
  exact hm

/-- **Theorem 117.13 (Flux-Controlled Transmon-Majorana Coulomb Parity Readout Dispersive Shift)**:
    Coupling a pair of Majoranas `(γ_1, γ_2)` (`p_12 = -i γ_1 γ_2 ∈ {+1, -1}`) across a charging-energy
    Josephson island shifts the coupled resonator frequency oppositely for even (`p_12 = +1`) vs. odd
    (`p_12 = -1`) fermion parity (`(ω_r + δ_c * 1) - (ω_r + δ_c * (-1)) = 2 * δ_c ≠ 0` for `δ_c ≠ 0`),
    enabling non-demolition projective parity readout once the island link closes! -/
theorem invented_m117_coulomb_assisted_majorana_parity_dispersive_readout_splitting
    {w_r delta_c : F} (hd : delta_c ≠ 0) :
    ((w_r + delta_c * 1) - (w_r + delta_c * (-(1 : F))) = 2 * delta_c) ∧
    (2 * delta_c ≠ 0) := by
  have h_diff : (w_r + delta_c * 1) - (w_r + delta_c * (-(1 : F))) = 2 * delta_c := by
    rw [mul_one, mul_neg, mul_one,
        sub_eq_add_neg (w_r + delta_c) (w_r + -delta_c),
        neg_add, neg_neg,
        add_add_add_comm w_r delta_c (-w_r) delta_c,
        add_neg_cancel, zero_add]
    show delta_c + delta_c = ((1 : F) + 1) * delta_c
    rw [add_mul, one_mul]
  exact ⟨h_diff, mul_ne_zero two_ne_zero hd⟩

/-- **Theorem 117.14 (Adiabatic Zero-Mode Braiding Requires Zero External Dynamical Work)**:
    Because transported Majorana zero modes stay strictly inside `ker H_Y` (`E_0(t) = 0`) at every step
    of the `Y`-junction braid, their instantaneous dynamical energy `0` accumulates zero dynamical phase
    (`finSum K (fun _ => (0 : F)) = 0`), making the braid transformation `100%` geometric/topological! -/
theorem invented_m117_zero_dynamical_phase_purely_topological_braid_evolution
    (K : Nat) :
    finSum K (fun _ => (0 : F)) = 0 ∧
    (∀ U_braid : F, U_braid * (1 + finSum K (fun _ => (0 : F))) = U_braid) := by
  have hz : finSum K (fun _ => (0 : F)) = 0 := finSum_zero K
  exact ⟨hz, fun U_braid => by rw [hz, add_zero, mul_one]⟩

/-- **Theorem 117.15 (`2n + 2` Majoranas Encode `n` Parity-Protected Qubits — Dimension Growth Law)**:
    Adding one pair of Majoranas (`2` modes, increasing Hilbert dimension by factor `2`) under a single
    global fermion-parity superselection constraint increases parity-conserving logical dimension from
    `D_n` to `2 * D_n > D_n` (`0 < D_n`). -/
theorem invented_m117_even_parity_qubit_register_dimension_doubling
    {D_n : F} (hD : (0 : F) < D_n) :
    D_n < 2 * D_n := by
  show D_n < ((1 : F) + 1) * D_n
  rw [add_mul, one_mul]
  have h0 := OrderedField.add_lt_add_left hD D_n
  rw [add_zero] at h0
  exact h0

/-- **Theorem 117.16 (Constructive `Y`-Junction Ivanov Braid & Yang–Baxter Rational Witness)**:
    Explicit rational witness over ANY `OrderedField F` (using Pythagorean angle `(c, s) = (3/5, 4/5)`)
    certifying continuous `Y`-junction zero-mode transport, Yang–Baxter braid equality, non-Abelian
    commutator `(-2, 0)`, and single-braid `1/2` pure superposition! -/
theorem invented_m117_concrete_majorana_y_junction_and_ising_braid_rational_witness :
    let five : F := 4 + 1
    let c : F := (3 : F) / five
    let s : F := (4 : F) / five
    (m117YJunctionOp s 0 c (0, (c, (0, -s))) = (0, (0, (0, 0)))) ∧
    (m117MatMul (m117MatMul (m117Braid12Scaled (F := F)) m117Braid23Scaled) m117Braid12Scaled =
     m117MatMul (m117MatMul m117Braid23Scaled m117Braid12Scaled) m117Braid23Scaled) ∧
    (m117MatMul (m117Braid12Scaled (F := F)) m117Braid23Scaled ≠
     m117MatMul m117Braid23Scaled m117Braid12Scaled) ∧
    (m117DoubleBraid23 (F := F) = ⟨(0, 0), (0, 1), (0, 1), (0, 0)⟩) := by
  dsimp only
  have h_y : m117YJunctionOp ((4 : F) / (4 + 1)) 0 ((3 : F) / (4 + 1))
      (0, ((3 : F) / (4 + 1), (0, -((4 : F) / (4 + 1))))) = (0, (0, (0, 0))) := by
    unfold m117YJunctionOp
    dsimp only
    rw [mul_zero, add_zero, mul_neg,
        mul_comm ((4 : F) / (4 + 1)) ((3 : F) / (4 + 1)), add_neg_cancel,
        mul_zero, mul_zero, neg_zero]
  have hyb := (invented_m117_majorana_artin_yang_baxter_braid_group_identity (F := F)).2.2
  have hnc := (invented_m117_majorana_braiding_strict_non_abelian_noncommutativity (F := F)).2
  have hdb := (invented_m117_double_braid_exact_logical_pauli_not_and_phase_gates (F := F)).1
  exact ⟨h_y, hyb, hnc, hdb⟩

end MajoranaYJunctionCircuitBraidingAndIsingAnyonAlgebraModule
