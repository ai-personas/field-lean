/-! ## Module 81: Zero-Dynamical-Phase Non-Abelian Geometric Holonomy (`Wilczek–Zee` Matrix Berry Phase) in Degenerate Dark-State Tripod `LC`/Transformer Circuits (`Init`-Only, Zero `Classical.choice`) -/

section NonAbelianGaugeHolonomyAndGeometricBerryPhaseCircuitModule

variable {F : Type u} [OrderedField F]

/-! ### Part 1: Algebraic & Rational Constants + Single-Mode Abelian Loop No-Go -/

/-- Exact field integer constants `5, 7, 8, 9, 16, 18, 24, 25, 128, 625` over any `OrderedField F`. -/
def m81_n5 : F := (4 : F) + 1
def m81_n7 : F := (4 : F) + 3
def m81_n8 : F := (4 : F) + 4
def m81_n9 : F := (4 : F) + ((4 : F) + 1)
def m81_n16 : F := (4 : F) * 4
def m81_n18 : F := (2 : F) * ((4 : F) + ((4 : F) + 1))
def m81_n24 : F := (2 : F) * ((3 : F) * 4)
def m81_n25 : F := ((4 : F) + 1) * ((4 : F) + 1)
def m81_n128 : F := ((4 : F) + 4) * ((4 : F) * 4)
def m81_n625 : F := (((4 : F) + 1) * ((4 : F) + 1)) * (((4 : F) + 1) * ((4 : F) + 1))

private theorem m81_two_mul (a : F) : (2 : F) * a = a + a := by
  show ((1 : F) + 1) * a = a + a
  rw [add_mul, one_mul]

theorem m81_const_pos_and_ne_zero :
    (0 : F) < m81_n5 ∧ (m81_n5 : F) ≠ 0 ∧
    (0 : F) < m81_n8 ∧ (0 : F) < m81_n9 ∧ (m81_n9 : F) ≠ 0 ∧
    (0 : F) < m81_n16 ∧ (m81_n16 : F) ≠ 0 ∧
    (0 : F) < m81_n18 ∧ (m81_n18 : F) ≠ 0 ∧
    (0 : F) < m81_n25 ∧ (m81_n25 : F) ≠ 0 ∧
    (0 : F) < m81_n625 ∧ (m81_n625 : F) ≠ 0 := by
  have h5 : (0 : F) < m81_n5 := add_pos four_pos OrderedField.zero_lt_one
  have h8 : (0 : F) < m81_n8 := add_pos four_pos four_pos
  have h9 : (0 : F) < m81_n9 := add_pos four_pos h5
  have h16 : (0 : F) < m81_n16 := OrderedField.mul_pos four_pos four_pos
  have h18 : (0 : F) < m81_n18 := OrderedField.mul_pos two_pos h9
  have h25 : (0 : F) < m81_n25 := OrderedField.mul_pos h5 h5
  have h625 : (0 : F) < m81_n625 := OrderedField.mul_pos h25 h25
  exact ⟨h5, ne_of_gt h5, h8, h9, ne_of_gt h9, h16, ne_of_gt h16,
         h18, ne_of_gt h18, h25, ne_of_gt h25, h625, ne_of_gt h625⟩

private theorem m81_div_self {a : F} (ha : a ≠ 0) : a / a = 1 := by
  apply eq_of_mul_right_cancel ha
  rw [div_mul_cancel _ ha, one_mul]

theorem m81_div_linear_ops (a b c : F) :
    (0 : F) / c = 0 ∧
    (a + b) / c = a / c + b / c ∧
    (a - b) / c = a / c - b / c ∧
    (-a) / c = -(a / c) ∧
    a * (b / c) = (a * b) / c ∧
    (a / c) * b = (a * b) / c := by
  refine ⟨by rw [div_eq_mul_inv, zero_mul],
          by rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, add_mul],
          by rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, sub_mul],
          by rw [div_eq_mul_inv, div_eq_mul_inv, neg_mul],
          by rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc],
          ?_⟩
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc a (inv c) b,
      mul_comm (inv c) b, ← mul_assoc a b (inv c)]

private theorem m81_div_mul_div {a b c d : F} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  apply eq_of_mul_right_cancel (mul_ne_zero hb hd)
  rw [div_mul_cancel _ (mul_ne_zero hb hd),
      mul_mul_mul_comm (a / b) (c / d) b d,
      div_mul_cancel a hb, div_mul_cancel c hd]

theorem m81_sq_ops (a b : F) :
    sq (-a) = sq a ∧ sq (a * b) = sq a * sq b := by
  unfold sq
  exact ⟨neg_mul_neg a a, mul_mul_mul_comm a b a b⟩

private theorem m81_eq_zero_of_add_nonneg_eq_zero {a b : F}
    (ha : (0 : F) ≤ a) (hb : (0 : F) ≤ b) (hab : a + b = 0) :
    a = 0 ∧ b = 0 := by
  cases (le_iff_lt_or_eq 0 a).mp ha with
  | inl hal =>
    have hpos : (0 : F) < a + b := add_pos_of_pos_of_nonneg hal hb
    rw [hab] at hpos
    exact False.elim (OrderedField.lt_irrefl 0 hpos)
  | inr ha0 =>
    have ha_eq : a = 0 := ha0.symm
    rw [ha_eq, zero_add] at hab
    exact ⟨ha_eq, hab⟩

private theorem m81_sq_eq_zero_iff {a : F} : sq a = 0 ↔ a = 0 := by
  constructor
  · intro h
    cases OrderedField.lt_trichotomy a 0 with
    | inl hlt =>
      have hne : a ≠ 0 := fun heq => OrderedField.lt_irrefl 0 (heq ▸ hlt)
      have hpos : (0 : F) < sq a := sq_pos_of_ne_zero hne
      rw [h] at hpos
      exact False.elim (OrderedField.lt_irrefl 0 hpos)
    | inr hrest =>
      cases hrest with
      | inl heq => exact heq
      | inr hgt =>
        have hpos : (0 : F) < sq a := sq_pos_of_ne_zero (ne_of_gt hgt)
        rw [h] at hpos
        exact False.elim (OrderedField.lt_irrefl 0 hpos)
  · intro h
    unfold sq
    rw [h, mul_zero]

/-- Fundamental integer & Pythagorean identities in `OrderedField F`:
    `2*2 = 4`, `3+1 = 4`, `3*3 = 9`, `4*4 = 8 + 8`, `3*3 + 4*4 = 25`, `4*4 - 3*3 = 7`. -/
theorem m81_pyth_small_identities :
    (2 : F) * 2 = 4 ∧
    (3 : F) + 1 = 4 ∧
    (1 : F) + 3 = 4 ∧
    (3 : F) * 3 = m81_n9 ∧
    (4 : F) * 4 = m81_n8 + m81_n8 ∧
    (3 : F) * 3 + (4 : F) * 4 = m81_n25 ∧
    (4 : F) * 4 - (3 : F) * 3 = m81_n7 := by
  have h22 : (2 : F) * 2 = 4 := by rw [m81_two_mul]; rfl
  have h31 : (3 : F) + 1 = 4 := by
    show ((1 : F) + 1 + 1) + 1 = (1 + 1) + (1 + 1)
    exact add_assoc ((1 : F) + 1) 1 1
  have h13 : (1 : F) + 3 = 4 := by
    rw [add_comm (1 : F) 3, h31]
  have h33 : (3 : F) * 3 = m81_n9 := by
    unfold m81_n9
    show ((2 : F) + 1) * (2 + 1) = 4 + (4 + 1)
    rw [mul_add, add_mul, add_mul, h22, one_mul, mul_one, mul_one,
        add_assoc (4 : F) 2 (2 + 1), ← add_assoc (2 : F) 2 1]
    rfl
  have h44 : (4 : F) * 4 = m81_n8 + m81_n8 := by
    unfold m81_n8
    show ((2 : F) + 2) * (2 + 2) = (4 + 4) + (4 + 4)
    rw [mul_add, add_mul, h22]
  have h25_exp : m81_n25 = ((4 : F) * 4 + 4) + (4 + 1) := by
    unfold m81_n25
    rw [mul_add, add_mul, add_mul, mul_one, one_mul, mul_one]
  have h_pyth : (3 : F) * 3 + (4 : F) * 4 = m81_n25 := by
    rw [h33, h25_exp]
    unfold m81_n9
    rw [add_comm ((4 : F) + (4 + 1)) ((4 : F) * 4), ← add_assoc ((4 : F) * 4) 4 (4 + 1)]
  have h_diff : (4 : F) * 4 - (3 : F) * 3 = m81_n7 := by
    apply add_right_cancel (c := (3 : F) * 3)
    rw [sub_add_cancel, h44, h33]
    unfold m81_n7 m81_n8 m81_n9
    rw [add_add_add_comm (4 : F) 3 4 (4 + 1),
        add_comm (3 : F) (4 + 1), add_assoc (4 : F) 1 3, h13]
  exact ⟨h22, h31, h13, h33, h44, h_pyth, h_diff⟩

/-- Sequential scalar `1D` phase/gain loop multiplier product across a finite parameter schedule. -/
def m81_scalar_loop : List F → F → F
  | [], v => v
  | a :: rest, v => m81_scalar_loop rest (a * v)

theorem m81_scalar_loop_mul : ∀ (L : List F) (c v : F),
    m81_scalar_loop L (c * v) = c * m81_scalar_loop L v
  | [], _, _ => rfl
  | a :: rest, c, v => by
    show m81_scalar_loop rest (a * (c * v)) = c * m81_scalar_loop rest (a * v)
    rw [← mul_assoc a c v, mul_comm a c, mul_assoc c a v]
    exact m81_scalar_loop_mul rest c (a * v)

/-- **Theorem 81.1 (`invented_m81_scalar_single_mode_abelian_loop_commutativity_nogo`)**:
    Any two scalar `1D` phase/gain loop multipliers `a, b : F` commute (`a * b = b * a`),
    produce zero loop commutator `(a * (b * v)) - (b * (a * v)) = 0`, and commute across
    arbitrary multi-step scalar parameter loops `L1, L2 : List F` — proving single-mode `1D`
    circuits can never realize universal non-Abelian matrix logic gates via parameter loops! -/
theorem invented_m81_scalar_single_mode_abelian_loop_commutativity_nogo
    (a b v : F) (L1 L2 : List F) :
    a * b = b * a ∧
    a * (b * v) = b * (a * v) ∧
    a * (b * v) - b * (a * v) = 0 ∧
    m81_scalar_loop L1 (m81_scalar_loop L2 v) =
      m81_scalar_loop L2 (m81_scalar_loop L1 v) := by
  have hab : a * b = b * a := mul_comm a b
  have habv : a * (b * v) = b * (a * v) := by
    rw [← mul_assoc a b v, hab, mul_assoc b a v]
  have hcomm0 : a * (b * v) - b * (a * v) = 0 := by
    rw [habv, sub_self]
  have hloops :
      ∀ (xs : List F) (w : F),
        m81_scalar_loop xs (m81_scalar_loop L2 w) =
          m81_scalar_loop L2 (m81_scalar_loop xs w) := by
    intro xs
    induction xs with
    | nil => intro w; rfl
    | cons x rest ih =>
      intro w
      show m81_scalar_loop rest (x * m81_scalar_loop L2 w) =
           m81_scalar_loop L2 (m81_scalar_loop rest (x * w))
      rw [← m81_scalar_loop_mul L2 x w]
      exact ih (x * w)
  exact ⟨hab, habv, hcomm0, hloops L1 v⟩

/-! ### Part 2: `2×2` Holonomy Matrices & `3`-Pod Tripod Vector Algebra -/

/-- `2D` dark-qubit logical voltage vector `(v_1, v_2)`. -/
structure m81_Vec2 (F : Type u) where
  x1 : F
  x2 : F

/-- `2×2` holonomy gate matrix acting on the `2D` dark-state capacitor subspace. -/
structure m81_Mat2 (F : Type u) where
  m11 : F
  m12 : F
  m21 : F
  m22 : F

def m81_mat2_vec (M : m81_Mat2 F) (v : m81_Vec2 F) : m81_Vec2 F :=
  ⟨M.m11 * v.x1 + M.m12 * v.x2, M.m21 * v.x1 + M.m22 * v.x2⟩

def m81_mat2_mul (A B : m81_Mat2 F) : m81_Mat2 F :=
  ⟨A.m11 * B.m11 + A.m12 * B.m21,
   A.m11 * B.m12 + A.m12 * B.m22,
   A.m21 * B.m11 + A.m22 * B.m21,
   A.m21 * B.m12 + A.m22 * B.m22⟩

def m81_mat2_sub (A B : m81_Mat2 F) : m81_Mat2 F :=
  ⟨A.m11 - B.m11, A.m12 - B.m12, A.m21 - B.m21, A.m22 - B.m22⟩

def m81_mat2_commutator (A B : m81_Mat2 F) : m81_Mat2 F :=
  m81_mat2_sub (m81_mat2_mul A B) (m81_mat2_mul B A)

def m81_mat2_det (M : m81_Mat2 F) : F :=
  M.m11 * M.m22 - M.m12 * M.m21

def m81_mat2_frob_sq (M : m81_Mat2 F) : F :=
  ((sq M.m11 + sq M.m12) + sq M.m21) + sq M.m22

omit [OrderedField F] in
theorem m81_mat2_ext {A B : m81_Mat2 F}
    (h11 : A.m11 = B.m11) (h12 : A.m12 = B.m12)
    (h21 : A.m21 = B.m21) (h22 : A.m22 = B.m22) : A = B := by
  cases A; cases B; dsimp at h11 h12 h21 h22; rw [h11, h12, h21, h22]

/-- `3D` capacitor voltage / transformer turns-ratio vector `(x_1, x_2, x_3)`. -/
structure m81_Vec3 (F : Type u) where
  x1 : F
  x2 : F
  x3 : F

def m81_zero3 : m81_Vec3 F := ⟨0, 0, 0⟩

def m81_add3 (u v : m81_Vec3 F) : m81_Vec3 F :=
  ⟨u.x1 + v.x1, u.x2 + v.x2, u.x3 + v.x3⟩

def m81_sub3 (u v : m81_Vec3 F) : m81_Vec3 F :=
  ⟨u.x1 - v.x1, u.x2 - v.x2, u.x3 - v.x3⟩

def m81_neg3 (u : m81_Vec3 F) : m81_Vec3 F :=
  ⟨-u.x1, -u.x2, -u.x3⟩

def m81_smul3 (c : F) (u : m81_Vec3 F) : m81_Vec3 F :=
  ⟨c * u.x1, c * u.x2, c * u.x3⟩

def m81_dot3 (u v : m81_Vec3 F) : F :=
  (u.x1 * v.x1 + u.x2 * v.x2) + u.x3 * v.x3

def m81_e1_3 : m81_Vec3 F := ⟨1, 0, 0⟩
def m81_e2_3 : m81_Vec3 F := ⟨0, 1, 0⟩
def m81_e3_3 : m81_Vec3 F := ⟨0, 0, 1⟩

omit [OrderedField F] in
theorem m81_vec3_ext {u v : m81_Vec3 F}
    (h1 : u.x1 = v.x1) (h2 : u.x2 = v.x2) (h3 : u.x3 = v.x3) : u = v := by
  cases u; cases v; dsimp at h1 h2 h3; rw [h1, h2, h3]

theorem m81_add3_comm (u v : m81_Vec3 F) : m81_add3 u v = m81_add3 v u :=
  m81_vec3_ext (add_comm _ _) (add_comm _ _) (add_comm _ _)

theorem m81_vec3_basic_ops (v w : m81_Vec3 F) (c : F) :
    m81_sub3 v m81_zero3 = v ∧
    m81_smul3 (0 : F) v = m81_zero3 ∧
    m81_smul3 (1 : F) v = v ∧
    m81_smul3 (-c) v = m81_neg3 (m81_smul3 c v) ∧
    m81_sub3 (m81_sub3 v w) (m81_neg3 w) = v := by
  refine ⟨m81_vec3_ext (sub_zero _) (sub_zero _) (sub_zero _),
          m81_vec3_ext (zero_mul _) (zero_mul _) (zero_mul _),
          m81_vec3_ext (one_mul _) (one_mul _) (one_mul _),
          m81_vec3_ext (neg_mul _ _) (neg_mul _ _) (neg_mul _ _), ?_⟩
  apply m81_vec3_ext
  · show (v.x1 - w.x1) - (-w.x1) = v.x1
    rw [sub_eq_add_neg (v.x1 - w.x1) (-w.x1), neg_neg, sub_add_cancel]
  · show (v.x2 - w.x2) - (-w.x2) = v.x2
    rw [sub_eq_add_neg (v.x2 - w.x2) (-w.x2), neg_neg, sub_add_cancel]
  · show (v.x3 - w.x3) - (-w.x3) = v.x3
    rw [sub_eq_add_neg (v.x3 - w.x3) (-w.x3), neg_neg, sub_add_cancel]

theorem m81_dot3_comm (u v : m81_Vec3 F) : m81_dot3 u v = m81_dot3 v u := by
  unfold m81_dot3
  rw [mul_comm u.x1 v.x1, mul_comm u.x2 v.x2, mul_comm u.x3 v.x3]

theorem m81_dot3_add_right (u v w : m81_Vec3 F) :
    m81_dot3 u (m81_add3 v w) = m81_dot3 u v + m81_dot3 u w := by
  unfold m81_dot3 m81_add3; dsimp
  rw [mul_add, mul_add, mul_add,
      add_add_add_comm (u.x1 * v.x1) (u.x1 * w.x1) (u.x2 * v.x2) (u.x2 * w.x2),
      add_add_add_comm (u.x1 * v.x1 + u.x2 * v.x2) (u.x1 * w.x1 + u.x2 * w.x2)
        (u.x3 * v.x3) (u.x3 * w.x3)]

theorem m81_dot3_sub_ops (u v w : m81_Vec3 F) :
    m81_dot3 u (m81_sub3 v w) = m81_dot3 u v - m81_dot3 u w ∧
    m81_dot3 (m81_sub3 u v) w = m81_dot3 u w - m81_dot3 v w := by
  have hr : ∀ (a b c : m81_Vec3 F),
      m81_dot3 a (m81_sub3 b c) = m81_dot3 a b - m81_dot3 a c := by
    intro a b c
    unfold m81_dot3 m81_sub3; dsimp
    rw [mul_sub, mul_sub, mul_sub,
        sub_add_sub_comm (a.x1 * b.x1) (a.x1 * c.x1) (a.x2 * b.x2) (a.x2 * c.x2),
        sub_add_sub_comm (a.x1 * b.x1 + a.x2 * b.x2) (a.x1 * c.x1 + a.x2 * c.x2)
          (a.x3 * b.x3) (a.x3 * c.x3)]
  refine ⟨hr u v w, ?_⟩
  rw [m81_dot3_comm, hr w u v, m81_dot3_comm w u, m81_dot3_comm w v]

theorem m81_dot3_smul_and_neg (c : F) (u v : m81_Vec3 F) :
    m81_dot3 u (m81_smul3 c v) = c * m81_dot3 u v ∧
    m81_dot3 (m81_smul3 c u) v = c * m81_dot3 u v ∧
    m81_dot3 (m81_neg3 u) v = -(m81_dot3 u v) ∧
    m81_dot3 m81_zero3 v = 0 := by
  have h_right : ∀ (k : F) (a b : m81_Vec3 F),
      m81_dot3 a (m81_smul3 k b) = k * m81_dot3 a b := by
    intro k a b
    unfold m81_dot3 m81_smul3; dsimp
    have h1 : a.x1 * (k * b.x1) = k * (a.x1 * b.x1) := by
      rw [← mul_assoc, mul_comm a.x1 k, mul_assoc]
    have h2 : a.x2 * (k * b.x2) = k * (a.x2 * b.x2) := by
      rw [← mul_assoc, mul_comm a.x2 k, mul_assoc]
    have h3 : a.x3 * (k * b.x3) = k * (a.x3 * b.x3) := by
      rw [← mul_assoc, mul_comm a.x3 k, mul_assoc]
    rw [h1, h2, h3, ← mul_add, ← mul_add]
  have h_left : ∀ (k : F) (a b : m81_Vec3 F),
      m81_dot3 (m81_smul3 k a) b = k * m81_dot3 a b := by
    intro k a b
    rw [m81_dot3_comm, h_right, m81_dot3_comm]
  have h_neg : m81_dot3 (m81_neg3 u) v = -(m81_dot3 u v) := by
    have hn : m81_neg3 u = m81_smul3 (-(1 : F)) u := by
      apply m81_vec3_ext
      · show -u.x1 = (-(1 : F)) * u.x1; rw [neg_mul, one_mul]
      · show -u.x2 = (-(1 : F)) * u.x2; rw [neg_mul, one_mul]
      · show -u.x3 = (-(1 : F)) * u.x3; rw [neg_mul, one_mul]
    rw [hn, h_left, neg_mul, one_mul]
  have h_zero : m81_dot3 m81_zero3 v = 0 := by
    unfold m81_dot3 m81_zero3; dsimp
    rw [zero_mul, zero_mul, zero_mul, add_zero, add_zero]
  exact ⟨h_right c u v, h_left c u v, h_neg, h_zero⟩

theorem m81_dot3_self_nonneg (u : m81_Vec3 F) : (0 : F) ≤ m81_dot3 u u :=
  add_nonneg (add_nonneg (sq_nonneg u.x1) (sq_nonneg u.x2)) (sq_nonneg u.x3)

theorem m81_dot3_self_eq_zero_iff (u : m81_Vec3 F) :
    m81_dot3 u u = 0 ↔ u = m81_zero3 := by
  constructor
  · intro h
    have h12_3 := m81_eq_zero_of_add_nonneg_eq_zero
      (add_nonneg (sq_nonneg u.x1) (sq_nonneg u.x2)) (sq_nonneg u.x3) h
    have h1_2 := m81_eq_zero_of_add_nonneg_eq_zero (sq_nonneg u.x1) (sq_nonneg u.x2) h12_3.1
    exact m81_vec3_ext (m81_sq_eq_zero_iff.mp h1_2.1)
      (m81_sq_eq_zero_iff.mp h1_2.2) (m81_sq_eq_zero_iff.mp h12_3.2)
  · intro h
    rw [h]
    exact (m81_dot3_smul_and_neg (0 : F) m81_zero3 m81_zero3).2.2.2

theorem m81_basis3_dots :
    m81_dot3 (m81_e1_3 : m81_Vec3 F) m81_e1_3 = 1 ∧
    m81_dot3 (m81_e2_3 : m81_Vec3 F) m81_e2_3 = 1 ∧
    m81_dot3 (m81_e3_3 : m81_Vec3 F) m81_e3_3 = 1 ∧
    m81_dot3 (m81_e1_3 : m81_Vec3 F) m81_e2_3 = 0 ∧
    m81_dot3 (m81_e3_3 : m81_Vec3 F) m81_e1_3 = 0 ∧
    m81_dot3 (m81_e3_3 : m81_Vec3 F) m81_e2_3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold m81_dot3 m81_e1_3; dsimp; rw [mul_one, mul_zero, add_zero, add_zero]
  · unfold m81_dot3 m81_e2_3; dsimp; rw [mul_zero, zero_add, mul_one, add_zero]
  · unfold m81_dot3 m81_e3_3; dsimp; rw [mul_zero, add_zero, zero_add, mul_one]
  · unfold m81_dot3 m81_e1_3 m81_e2_3; dsimp; rw [mul_zero, zero_mul, zero_mul, add_zero, add_zero]
  · unfold m81_dot3 m81_e3_3 m81_e1_3; dsimp; rw [zero_mul, zero_mul, mul_zero, add_zero, add_zero]
  · unfold m81_dot3 m81_e3_3 m81_e2_3; dsimp; rw [zero_mul, zero_mul, mul_zero, add_zero, add_zero]

/-! ### Part 3: Tripod `LC`/Transformer Circuit Physics, Householder Parallel Transport & `2D` Dark Subspace -/

/-- `3`-capacitor tripod `LC`/transformer hub parameters (`C_0` storage capacitors, `L_hub` hub inductor, `G_hub` hub resistor). -/
structure m81_TripodCircuit (F : Type u) where
  C_0 : F
  L_hub : F
  G_hub : F

/-- Central transformer hub voltage `v_hub = g_1 * v_1 + g_2 * v_2 + g_3 * v_3`. -/
def m81_hub_voltage (g v : m81_Vec3 F) : F :=
  m81_dot3 g v

/-- Total stored electrostatic energy across the `3` equal storage capacitors `C_0`:
    `E_cap(v) = (C_0 / 2) * (v_1^2 + v_2^2 + v_3^2)`. -/
def m81_tripod_cap_energy (C_0 : F) (v : m81_Vec3 F) : F :=
  (C_0 / 2) * m81_dot3 v v

/-- Instantaneous hub resistor Joule dissipation power `P_hub = G_hub * v_hub^2`. -/
def m81_hub_resistor_power (G_hub v_hub : F) : F :=
  G_hub * sq v_hub

/-- Discrete Faraday hub inductor current increment `Δi_hub = dt * (v_hub / L_hub)`. -/
def m81_hub_current_step (L_hub dt : F) (g v : m81_Vec3 F) : F :=
  dt * (m81_hub_voltage g v / L_hub)

/-- Discrete KCL capacitor dynamical step under hub current `i_hub`: `v' = v - ((dt * i_hub) / C_0) • g`. -/
def m81_cap_dynamical_step (C_0 dt i_hub : F) (g v : m81_Vec3 F) : m81_Vec3 F :=
  m81_sub3 v (m81_smul3 ((dt * i_hub) / C_0) g)

/-- Householder dark-subspace reflection / parallel-transport operator:
    `R_u(v) = v - ((2 * dot3 u v) / dot3 u u) • u`. -/
def m81_householder3 (u v : m81_Vec3 F) : m81_Vec3 F :=
  m81_sub3 v (m81_smul3 (((2 : F) * m81_dot3 u v) / m81_dot3 u u) u)

theorem m81_householder3_zero (v : m81_Vec3 F) :
    m81_householder3 m81_zero3 v = v := by
  unfold m81_householder3
  rw [(m81_dot3_smul_and_neg (0 : F) m81_zero3 v).2.2.2,
      mul_zero, (m81_div_linear_ops 0 0 (m81_dot3 m81_zero3 m81_zero3)).1,
      (m81_vec3_basic_ops m81_zero3 m81_zero3 0).2.1,
      (m81_vec3_basic_ops v m81_zero3 0).1]

theorem m81_householder3_self {u : m81_Vec3 F} (huu : m81_dot3 u u ≠ 0) :
    m81_householder3 u u = m81_neg3 u := by
  unfold m81_householder3
  rw [mul_div_cancel_right (2 : F) huu]
  apply m81_vec3_ext
  · show u.x1 - (2 : F) * u.x1 = -u.x1
    rw [m81_two_mul, sub_eq_add_neg, neg_add, ← add_assoc, add_neg_cancel, zero_add]
  · show u.x2 - (2 : F) * u.x2 = -u.x2
    rw [m81_two_mul, sub_eq_add_neg, neg_add, ← add_assoc, add_neg_cancel, zero_add]
  · show u.x3 - (2 : F) * u.x3 = -u.x3
    rw [m81_two_mul, sub_eq_add_neg, neg_add, ← add_assoc, add_neg_cancel, zero_add]

theorem m81_householder3_of_scale (u v : m81_Vec3 F) (s : F)
    (huu : m81_dot3 u u ≠ 0)
    (hs : s * m81_dot3 u u = (2 : F) * m81_dot3 u v) :
    m81_householder3 u v = m81_sub3 v (m81_smul3 s u) := by
  unfold m81_householder3
  have hs_eq : ((2 : F) * m81_dot3 u v) / m81_dot3 u u = s := by
    apply eq_of_mul_right_cancel huu
    rw [div_mul_cancel _ huu, hs]
  rw [hs_eq]

/-- **Theorem 81.3 (`invented_m81_householder_parallel_transport_orthogonal_energy_preservation`)**:
    For every reflection vector `u : m81_Vec3 F` (explicitly when `m81_dot3 u u ≠ 0`, and unconditionally
    for all `u`), `R_u(v) = v - ((2 * dot3 u v) / dot3 u u) • u` is:
    1. **Strictly orthogonal** (`m81_dot3 (R_u v) (R_u w) = m81_dot3 v w`),
    2. **Self-inverse** (`R_u (R_u v) = v`),
    3. **Sign-inverting along `u`** (`dot3 u u ≠ 0 → R_u u = -u`), and
    4. **Identically zero-error energy conserving** on total stored capacitor energy `(C_0 / 2) * (v_1^2 + v_2^2 + v_3^2)`! -/
theorem invented_m81_householder_parallel_transport_orthogonal_energy_preservation
    (C_0 : F) (u v w : m81_Vec3 F) :
    m81_dot3 (m81_householder3 u v) (m81_householder3 u w) = m81_dot3 v w ∧
    m81_householder3 u (m81_householder3 u v) = v ∧
    (m81_dot3 u u ≠ 0 → m81_householder3 u u = m81_neg3 u) ∧
    m81_tripod_cap_energy C_0 (m81_householder3 u v) = m81_tripod_cap_energy C_0 v := by
  cases OrderedField.lt_trichotomy (0 : F) (m81_dot3 u u) with
  | inl hpos =>
    have huu : m81_dot3 u u ≠ 0 := ne_of_gt hpos
    have h_orth : ∀ (a b : m81_Vec3 F),
        m81_dot3 (m81_householder3 u a) (m81_householder3 u b) = m81_dot3 a b := by
      intro a b
      unfold m81_householder3
      let sa := ((2 : F) * m81_dot3 u a) / m81_dot3 u u
      let sb := ((2 : F) * m81_dot3 u b) / m81_dot3 u u
      show m81_dot3 (m81_sub3 a (m81_smul3 sa u)) (m81_sub3 b (m81_smul3 sb u)) = m81_dot3 a b
      rw [(m81_dot3_sub_ops a (m81_smul3 sa u) (m81_sub3 b (m81_smul3 sb u))).2,
          (m81_dot3_sub_ops a b (m81_smul3 sb u)).1,
          (m81_dot3_sub_ops (m81_smul3 sa u) b (m81_smul3 sb u)).1,
          (m81_dot3_smul_and_neg sb a u).1,
          (m81_dot3_smul_and_neg sa u b).2.1,
          (m81_dot3_smul_and_neg sa u (m81_smul3 sb u)).2.1,
          (m81_dot3_smul_and_neg sb u u).1]
      have h_sb_uu : sb * m81_dot3 u u = (2 : F) * m81_dot3 u b := div_mul_cancel _ huu
      have h_quad : sa * (sb * m81_dot3 u u) = (sa * m81_dot3 u b) + (sa * m81_dot3 u b) := by
        rw [h_sb_uu, ← mul_assoc sa 2 (m81_dot3 u b), mul_comm sa 2,
            mul_assoc 2 sa (m81_dot3 u b), m81_two_mul]
      have h_symm : sb * m81_dot3 a u = sa * m81_dot3 u b := by
        dsimp [sa, sb]
        rw [m81_dot3_comm a u,
            (m81_div_linear_ops ((2 : F) * m81_dot3 u b) (m81_dot3 u a) (m81_dot3 u u)).2.2.2.2.2,
            (m81_div_linear_ops ((2 : F) * m81_dot3 u a) (m81_dot3 u b) (m81_dot3 u u)).2.2.2.2.2,
            mul_assoc (2 : F) (m81_dot3 u b) (m81_dot3 u a),
            mul_comm (m81_dot3 u b) (m81_dot3 u a),
            ← mul_assoc (2 : F) (m81_dot3 u a) (m81_dot3 u b)]
      rw [h_quad, h_symm]
      let q := sa * m81_dot3 u b
      show (m81_dot3 a b - q) - (q - (q + q)) = m81_dot3 a b
      have hqq : q - (q + q) = -q := by
        rw [sub_eq_add_neg, neg_add, ← add_assoc, add_neg_cancel, zero_add]
      rw [hqq, sub_eq_add_neg (m81_dot3 a b - q) (-q), neg_neg, sub_add_cancel]
    have h_inv : m81_householder3 u (m81_householder3 u v) = v := by
      have h_du : m81_dot3 u (m81_householder3 u v) = -(m81_dot3 u v) := by
        unfold m81_householder3
        rw [(m81_dot3_sub_ops u v _).1,
            (m81_dot3_smul_and_neg (((2 : F) * m81_dot3 u v) / m81_dot3 u u) u u).1,
            div_mul_cancel _ huu,
            m81_two_mul, sub_eq_add_neg, neg_add, ← add_assoc, add_neg_cancel, zero_add]
      show m81_sub3 (m81_householder3 u v)
        (m81_smul3 (((2 : F) * m81_dot3 u (m81_householder3 u v)) / m81_dot3 u u) u) = v
      rw [h_du, mul_neg (2 : F) (m81_dot3 u v),
          (m81_div_linear_ops ((2 : F) * m81_dot3 u v) 0 (m81_dot3 u u)).2.2.2.1,
          (m81_vec3_basic_ops u u (((2 : F) * m81_dot3 u v) / m81_dot3 u u)).2.2.2.1]
      exact (m81_vec3_basic_ops v
        (m81_smul3 (((2 : F) * m81_dot3 u v) / m81_dot3 u u) u) 0).2.2.2.2
    have h_en : m81_tripod_cap_energy C_0 (m81_householder3 u v) = m81_tripod_cap_energy C_0 v := by
      unfold m81_tripod_cap_energy
      rw [h_orth v v]
    exact ⟨h_orth v w, h_inv, fun _ => m81_householder3_self huu, h_en⟩
  | inr hrest =>
    cases hrest with
    | inl heq0 =>
      have hu0 : u = m81_zero3 := (m81_dot3_self_eq_zero_iff u).mp heq0.symm
      rw [hu0, m81_householder3_zero v, m81_householder3_zero w, m81_householder3_zero v]
      refine ⟨rfl, rfl, ?_, rfl⟩
      intro hne
      rw [← hu0] at hne
      exact False.elim (hne heq0.symm)
    | inr hneg =>
      exact False.elim (hyst_not_lt_iff_le.mpr (m81_dot3_self_nonneg u) hneg)

/-- Linearity of `m81_householder3 u` in its second argument (`R_u(c1 • a + c2 • b) = c1 • R_u a + c2 • R_u b`). -/
theorem m81_householder3_linear (u a b : m81_Vec3 F) (c1 c2 : F) :
    m81_householder3 u (m81_add3 (m81_smul3 c1 a) (m81_smul3 c2 b)) =
      m81_add3 (m81_smul3 c1 (m81_householder3 u a)) (m81_smul3 c2 (m81_householder3 u b)) := by
  unfold m81_householder3
  rw [m81_dot3_add_right,
      (m81_dot3_smul_and_neg c1 u a).1,
      (m81_dot3_smul_and_neg c2 u b).1,
      mul_add (2 : F) _ _,
      (m81_div_linear_ops _ _ (m81_dot3 u u)).2.1,
      ← mul_assoc (2 : F) c1 _, mul_comm (2 : F) c1, mul_assoc c1 (2 : F) _,
      ← mul_assoc (2 : F) c2 _, mul_comm (2 : F) c2, mul_assoc c2 (2 : F) _,
      ← (m81_div_linear_ops c1 ((2 : F) * m81_dot3 u a) (m81_dot3 u u)).2.2.2.2.1,
      ← (m81_div_linear_ops c2 ((2 : F) * m81_dot3 u b) (m81_dot3 u u)).2.2.2.2.1]
  let sa := ((2 : F) * m81_dot3 u a) / m81_dot3 u u
  let sb := ((2 : F) * m81_dot3 u b) / m81_dot3 u u
  apply m81_vec3_ext
  · show (c1 * a.x1 + c2 * b.x1) - (c1 * sa + c2 * sb) * u.x1 =
         c1 * (a.x1 - sa * u.x1) + c2 * (b.x1 - sb * u.x1)
    rw [add_mul, mul_assoc c1 sa u.x1, mul_assoc c2 sb u.x1,
        mul_sub c1 a.x1 (sa * u.x1), mul_sub c2 b.x1 (sb * u.x1), sub_add_sub_comm]
  · show (c1 * a.x2 + c2 * b.x2) - (c1 * sa + c2 * sb) * u.x2 =
         c1 * (a.x2 - sa * u.x2) + c2 * (b.x2 - sb * u.x2)
    rw [add_mul, mul_assoc c1 sa u.x2, mul_assoc c2 sb u.x2,
        mul_sub c1 a.x2 (sa * u.x2), mul_sub c2 b.x2 (sb * u.x2), sub_add_sub_comm]
  · show (c1 * a.x3 + c2 * b.x3) - (c1 * sa + c2 * sb) * u.x3 =
         c1 * (a.x3 - sa * u.x3) + c2 * (b.x3 - sb * u.x3)
    rw [add_mul, mul_assoc c1 sa u.x3, mul_assoc c2 sb u.x3,
        mul_sub c1 a.x3 (sa * u.x3), mul_sub c2 b.x3 (sb * u.x3), sub_add_sub_comm]

/-- Explicit stereographic Householder orthonormal dark-mode basis vectors on the unit coupling sphere
    when `1 + g_3 ≠ 0`: `d_1(g) = R_{g + e_3}(e_1)` and `d_2(g) = R_{g + e_3}(e_2)`. -/
def m81_stereo_dark_d1 (g : m81_Vec3 F) : m81_Vec3 F :=
  m81_householder3 (m81_add3 g m81_e3_3) m81_e1_3

def m81_stereo_dark_d2 (g : m81_Vec3 F) : m81_Vec3 F :=
  m81_householder3 (m81_add3 g m81_e3_3) m81_e2_3

theorem m81_stereo_dark_frame_properties {g : m81_Vec3 F}
    (hg_unit : m81_dot3 g g = 1) (h_north : (1 : F) + g.x3 ≠ 0) :
    let d1 := m81_stereo_dark_d1 g
    let d2 := m81_stereo_dark_d2 g
    m81_dot3 g d1 = 0 ∧
    m81_dot3 g d2 = 0 ∧
    m81_dot3 d1 d1 = 1 ∧
    m81_dot3 d2 d2 = 1 ∧
    m81_dot3 d1 d2 = 0 ∧
    (∀ c1 c2 : F, m81_add3 (m81_smul3 c1 d1) (m81_smul3 c2 d2) = m81_zero3 → c1 = 0 ∧ c2 = 0) ∧
    (∀ v : m81_Vec3 F, m81_dot3 g v = 0 →
      v = m81_add3 (m81_smul3 (m81_dot3 d1 v) d1) (m81_smul3 (m81_dot3 d2 v) d2)) := by
  dsimp only
  let u : m81_Vec3 F := m81_add3 g m81_e3_3
  have hge3 : m81_dot3 g m81_e3_3 = g.x3 := by
    unfold m81_dot3 m81_e3_3; dsimp
    rw [mul_zero, mul_zero, add_zero, zero_add, mul_one]
  have he3g : m81_dot3 m81_e3_3 g = g.x3 := by rw [m81_dot3_comm, hge3]
  have h_b := m81_basis3_dots (F := F)
  have h_uu_eq : m81_dot3 u u = (2 : F) * ((1 : F) + g.x3) := by
    dsimp only [u]
    rw [m81_dot3_add_right,
        m81_dot3_comm (m81_add3 g m81_e3_3) g, m81_dot3_add_right,
        m81_dot3_comm (m81_add3 g m81_e3_3) m81_e3_3, m81_dot3_add_right,
        hg_unit, hge3, he3g, h_b.2.2.1, m81_two_mul, add_comm g.x3 1]
  have huu_ne : m81_dot3 u u ≠ 0 := by
    rw [h_uu_eq]
    exact mul_ne_zero two_ne_zero h_north
  have h_Ru_e3 : m81_householder3 u m81_e3_3 = m81_neg3 g := by
    have hs : (1 : F) * m81_dot3 u u = (2 : F) * m81_dot3 u m81_e3_3 := by
      rw [one_mul, h_uu_eq]
      have hue3 : m81_dot3 u m81_e3_3 = (1 : F) + g.x3 := by
        dsimp only [u]
        rw [m81_dot3_comm, m81_dot3_add_right, he3g, h_b.2.2.1, add_comm]
      rw [hue3]
    rw [m81_householder3_of_scale u m81_e3_3 1 huu_ne hs,
        (m81_vec3_basic_ops u u 0).2.2.1]
    apply m81_vec3_ext
    · show (0 : F) - (g.x1 + 0) = -g.x1
      rw [add_zero, sub_eq_add_neg, zero_add]
    · show (0 : F) - (g.x2 + 0) = -g.x2
      rw [add_zero, sub_eq_add_neg, zero_add]
    · show (1 : F) - (g.x3 + 1) = -g.x3
      rw [sub_eq_add_neg, neg_add, add_comm (-g.x3) (-1), ← add_assoc, add_neg_cancel, zero_add]
  have h_orth := fun a b =>
    (invented_m81_householder_parallel_transport_orthogonal_energy_preservation (1 : F) u a b).1
  have h_inv := fun a =>
    (invented_m81_householder_parallel_transport_orthogonal_energy_preservation (1 : F) u a m81_zero3).2.1
  have hgd1 : m81_dot3 g (m81_stereo_dark_d1 g) = 0 := by
    apply eq_zero_of_neg_eq_zero
    rw [← (m81_dot3_smul_and_neg 0 g (m81_stereo_dark_d1 g)).2.2.1, ← h_Ru_e3]
    exact (h_orth m81_e3_3 m81_e1_3).trans h_b.2.2.2.2.1
  have hgd2 : m81_dot3 g (m81_stereo_dark_d2 g) = 0 := by
    apply eq_zero_of_neg_eq_zero
    rw [← (m81_dot3_smul_and_neg 0 g (m81_stereo_dark_d2 g)).2.2.1, ← h_Ru_e3]
    exact (h_orth m81_e3_3 m81_e2_3).trans h_b.2.2.2.2.2
  have hd11 : m81_dot3 (m81_stereo_dark_d1 g) (m81_stereo_dark_d1 g) = 1 :=
    (h_orth m81_e1_3 m81_e1_3).trans h_b.1
  have hd22 : m81_dot3 (m81_stereo_dark_d2 g) (m81_stereo_dark_d2 g) = 1 :=
    (h_orth m81_e2_3 m81_e2_3).trans h_b.2.1
  have hd12 : m81_dot3 (m81_stereo_dark_d1 g) (m81_stereo_dark_d2 g) = 0 :=
    (h_orth m81_e1_3 m81_e2_3).trans h_b.2.2.2.1
  have h_lin_indep :
      ∀ c1 c2 : F,
        m81_add3 (m81_smul3 c1 (m81_stereo_dark_d1 g))
                 (m81_smul3 c2 (m81_stereo_dark_d2 g)) = m81_zero3 →
        c1 = 0 ∧ c2 = 0 := by
    intro c1 c2 hcomb
    have hc1 : m81_dot3 (m81_stereo_dark_d1 g)
        (m81_add3 (m81_smul3 c1 (m81_stereo_dark_d1 g))
                  (m81_smul3 c2 (m81_stereo_dark_d2 g))) = 0 := by
      rw [hcomb, m81_dot3_comm, (m81_dot3_smul_and_neg 0 m81_zero3 _).2.2.2]
    rw [m81_dot3_add_right,
        (m81_dot3_smul_and_neg c1 (m81_stereo_dark_d1 g) _).1,
        (m81_dot3_smul_and_neg c2 (m81_stereo_dark_d1 g) _).1,
        hd11, hd12, mul_one, mul_zero, add_zero] at hc1
    have hc2 : m81_dot3 (m81_stereo_dark_d2 g)
        (m81_add3 (m81_smul3 c1 (m81_stereo_dark_d1 g))
                  (m81_smul3 c2 (m81_stereo_dark_d2 g))) = 0 := by
      rw [hcomb, m81_dot3_comm, (m81_dot3_smul_and_neg 0 m81_zero3 _).2.2.2]
    rw [m81_dot3_add_right,
        (m81_dot3_smul_and_neg c1 (m81_stereo_dark_d2 g) _).1,
        (m81_dot3_smul_and_neg c2 (m81_stereo_dark_d2 g) _).1,
        m81_dot3_comm (m81_stereo_dark_d2 g) (m81_stereo_dark_d1 g),
        hd12, hd22, mul_zero, mul_one, zero_add] at hc2
    exact ⟨hc1, hc2⟩
  have h_span :
      ∀ v : m81_Vec3 F, m81_dot3 g v = 0 →
        v = m81_add3 (m81_smul3 (m81_dot3 (m81_stereo_dark_d1 g) v) (m81_stereo_dark_d1 g))
                     (m81_smul3 (m81_dot3 (m81_stereo_dark_d2 g) v) (m81_stereo_dark_d2 g)) := by
    intro v hgv
    let w := m81_householder3 u v
    have hw1 : w.x1 = m81_dot3 (m81_stereo_dark_d1 g) v := by
      have h1 : m81_dot3 m81_e1_3 w = w.x1 := by
        unfold m81_dot3 m81_e1_3; dsimp; rw [one_mul, zero_mul, zero_mul, add_zero, add_zero]
      rw [← h1, ← h_orth m81_e1_3 w, h_inv v]
      rfl
    have hw2 : w.x2 = m81_dot3 (m81_stereo_dark_d2 g) v := by
      have h2 : m81_dot3 m81_e2_3 w = w.x2 := by
        unfold m81_dot3 m81_e2_3; dsimp; rw [zero_mul, one_mul, zero_mul, zero_add, add_zero]
      rw [← h2, ← h_orth m81_e2_3 w, h_inv v]
      rfl
    have hw3 : w.x3 = 0 := by
      have h3 : m81_dot3 m81_e3_3 w = w.x3 := by
        unfold m81_dot3 m81_e3_3; dsimp; rw [zero_mul, zero_mul, one_mul, add_zero, zero_add]
      rw [← h3, ← h_orth m81_e3_3 w, h_inv v, h_Ru_e3,
          (m81_dot3_smul_and_neg 0 g v).2.2.1, hgv, neg_zero]
    have hw_decomp : w = m81_add3 (m81_smul3 w.x1 m81_e1_3) (m81_smul3 w.x2 m81_e2_3) := by
      apply m81_vec3_ext
      · show w.x1 = w.x1 * 1 + w.x2 * 0; rw [mul_one, mul_zero, add_zero]
      · show w.x2 = w.x1 * 0 + w.x2 * 1; rw [mul_zero, mul_one, zero_add]
      · show w.x3 = w.x1 * 0 + w.x2 * 0; rw [hw3, mul_zero, mul_zero, add_zero]
    calc v
      _ = m81_householder3 u w := (h_inv v).symm
      _ = m81_householder3 u (m81_add3 (m81_smul3 w.x1 m81_e1_3) (m81_smul3 w.x2 m81_e2_3)) := by
          rw [← hw_decomp]
      _ = m81_add3 (m81_smul3 w.x1 (m81_stereo_dark_d1 g))
                   (m81_smul3 w.x2 (m81_stereo_dark_d2 g)) :=
          m81_householder3_linear u m81_e1_3 m81_e2_3 w.x1 w.x2
      _ = m81_add3 (m81_smul3 (m81_dot3 (m81_stereo_dark_d1 g) v) (m81_stereo_dark_d1 g))
                   (m81_smul3 (m81_dot3 (m81_stereo_dark_d2 g) v) (m81_stereo_dark_d2 g)) := by
          rw [hw1, hw2]
  exact ⟨hgd1, hgd2, hd11, hd22, hd12, h_lin_indep, h_span⟩

/-- **Theorem 81.2 (`invented_m81_tripod_circuit_exact_zero_energy_dark_mode_subspace`)**:
    In a `3`-capacitor tripod (`C_0 > 0`) coupled to a central inductor/resistor hub through turns
    vector `g = (g_1, g_2, g_3)`:
    1. **Zero Hub Excitation & Zero Dissipation**: Every state orthogonal to `g` (`m81_dot3 g v = 0`)
       induces identically `0` hub voltage, `0` hub inductor current increment, `0` dynamical capacitor
       oscillation, and `0` hub resistor Joule dissipation (`G_hub * sq v_hub = 0`);
    2. **Complete `2D` Dark-Mode Basis**: For every `g ≠ (0, 0, 0)`, there exist two explicit linearly
       independent dark-mode basis vectors `(b_1, b_2)` spanning `{v | m81_dot3 g v = 0}`, and on every
       unit turns vector (`sq g_1 + sq g_2 + sq g_3 = 1`), there exist two explicit **orthonormal**
       dark-mode basis vectors `(d_1, d_2)` spanning the entire `2D` zero-dynamical-phase dark subspace! -/
theorem invented_m81_tripod_circuit_exact_zero_energy_dark_mode_subspace
    (ckt : m81_TripodCircuit F) (dt : F) (g : m81_Vec3 F) :
    (∀ v : m81_Vec3 F, m81_dot3 g v = 0 →
      m81_hub_voltage g v = 0 ∧
      m81_hub_current_step ckt.L_hub dt g v = 0 ∧
      m81_cap_dynamical_step ckt.C_0 dt 0 g v = v ∧
      m81_hub_resistor_power ckt.G_hub (m81_hub_voltage g v) = 0) ∧
    (g ≠ m81_zero3 →
      ∃ b1 b2 : m81_Vec3 F,
        m81_dot3 g b1 = 0 ∧
        m81_dot3 g b2 = 0 ∧
        (∀ c1 c2 : F, m81_add3 (m81_smul3 c1 b1) (m81_smul3 c2 b2) = m81_zero3 → c1 = 0 ∧ c2 = 0) ∧
        (∀ v : m81_Vec3 F, m81_dot3 g v = 0 →
          ∃ c1 c2 : F, v = m81_add3 (m81_smul3 c1 b1) (m81_smul3 c2 b2))) ∧
    (m81_dot3 g g = 1 →
      ∃ d1 d2 : m81_Vec3 F,
        m81_dot3 g d1 = 0 ∧
        m81_dot3 g d2 = 0 ∧
        m81_dot3 d1 d1 = 1 ∧
        m81_dot3 d2 d2 = 1 ∧
        m81_dot3 d1 d2 = 0 ∧
        (∀ c1 c2 : F, m81_add3 (m81_smul3 c1 d1) (m81_smul3 c2 d2) = m81_zero3 → c1 = 0 ∧ c2 = 0) ∧
        (∀ v : m81_Vec3 F, m81_dot3 g v = 0 →
          v = m81_add3 (m81_smul3 (m81_dot3 d1 v) d1) (m81_smul3 (m81_dot3 d2 v) d2))) := by
  have h_part1 :
      ∀ v : m81_Vec3 F, m81_dot3 g v = 0 →
        m81_hub_voltage g v = 0 ∧
        m81_hub_current_step ckt.L_hub dt g v = 0 ∧
        m81_cap_dynamical_step ckt.C_0 dt 0 g v = v ∧
        m81_hub_resistor_power ckt.G_hub (m81_hub_voltage g v) = 0 := by
    intro v hgv
    have hv_hub : m81_hub_voltage g v = 0 := hgv
    have hi_step : m81_hub_current_step ckt.L_hub dt g v = 0 := by
      unfold m81_hub_current_step
      rw [hv_hub, (m81_div_linear_ops 0 0 ckt.L_hub).1, mul_zero]
    have hv_step : m81_cap_dynamical_step ckt.C_0 dt 0 g v = v := by
      unfold m81_cap_dynamical_step
      rw [mul_zero, (m81_div_linear_ops 0 0 ckt.C_0).1,
          (m81_vec3_basic_ops g g 0).2.1,
          (m81_vec3_basic_ops v g 0).1]
    have hp_hub : m81_hub_resistor_power ckt.G_hub (m81_hub_voltage g v) = 0 := by
      unfold m81_hub_resistor_power sq
      rw [hv_hub, mul_zero, mul_zero]
    exact ⟨hv_hub, hi_step, hv_step, hp_hub⟩
  have h_part2 :
      g ≠ m81_zero3 →
        ∃ b1 b2 : m81_Vec3 F,
          m81_dot3 g b1 = 0 ∧
          m81_dot3 g b2 = 0 ∧
          (∀ c1 c2 : F, m81_add3 (m81_smul3 c1 b1) (m81_smul3 c2 b2) = m81_zero3 → c1 = 0 ∧ c2 = 0) ∧
          (∀ v : m81_Vec3 F, m81_dot3 g v = 0 →
            ∃ c1 c2 : F, v = m81_add3 (m81_smul3 c1 b1) (m81_smul3 c2 b2)) := by
    intro hg_ne
    have h_case_g3 : g.x3 ≠ 0 →
        ∃ b1 b2 : m81_Vec3 F,
          m81_dot3 g b1 = 0 ∧ m81_dot3 g b2 = 0 ∧
          (∀ c1 c2 : F, m81_add3 (m81_smul3 c1 b1) (m81_smul3 c2 b2) = m81_zero3 → c1 = 0 ∧ c2 = 0) ∧
          (∀ v : m81_Vec3 F, m81_dot3 g v = 0 →
            ∃ c1 c2 : F, v = m81_add3 (m81_smul3 c1 b1) (m81_smul3 c2 b2)) := by
      intro hg3
      refine ⟨⟨-g.x3, 0, g.x1⟩, ⟨0, -g.x3, g.x2⟩, ?_, ?_, ?_, ?_⟩
      · unfold m81_dot3; dsimp
        rw [mul_neg, mul_zero, add_zero, mul_comm g.x3 g.x1, neg_add_cancel]
      · unfold m81_dot3; dsimp
        rw [mul_zero, zero_add, mul_neg, mul_comm g.x3 g.x2, neg_add_cancel]
      · intro c1 c2 hc
        have hx1 : c1 * (-g.x3) + c2 * 0 = 0 := congrArg m81_Vec3.x1 hc
        have hx2 : c1 * 0 + c2 * (-g.x3) = 0 := congrArg m81_Vec3.x2 hc
        rw [mul_zero, add_zero, mul_neg] at hx1
        rw [mul_zero, zero_add, mul_neg] at hx2
        exact ⟨eq_of_mul_right_cancel hg3 ((eq_zero_of_neg_eq_zero hx1).trans (zero_mul g.x3).symm),
               eq_of_mul_right_cancel hg3 ((eq_zero_of_neg_eq_zero hx2).trans (zero_mul g.x3).symm)⟩
      · intro v hgv
        refine ⟨-(v.x1 / g.x3), -(v.x2 / g.x3), ?_⟩
        apply m81_vec3_ext
        · show v.x1 = (-(v.x1 / g.x3)) * (-g.x3) + (-(v.x2 / g.x3)) * 0
          rw [mul_zero, add_zero, neg_mul_neg, div_mul_cancel _ hg3]
        · show v.x2 = (-(v.x1 / g.x3)) * 0 + (-(v.x2 / g.x3)) * (-g.x3)
          rw [mul_zero, zero_add, neg_mul_neg, div_mul_cancel _ hg3]
        · show v.x3 = (-(v.x1 / g.x3)) * g.x1 + (-(v.x2 / g.x3)) * g.x2
          apply eq_of_mul_right_cancel hg3
          rw [add_mul,
              neg_mul (v.x1 / g.x3) g.x1, neg_mul ((v.x1 / g.x3) * g.x1) g.x3,
              neg_mul (v.x2 / g.x3) g.x2, neg_mul ((v.x2 / g.x3) * g.x2) g.x3,
              mul_comm (v.x1 / g.x3) g.x1, mul_assoc g.x1 (v.x1 / g.x3) g.x3,
              div_mul_cancel _ hg3,
              mul_comm (v.x2 / g.x3) g.x2, mul_assoc g.x2 (v.x2 / g.x3) g.x3,
              div_mul_cancel _ hg3, ← neg_add, mul_comm v.x3 g.x3]
          exact eq_neg_of_add_eq_zero hgv
    have h_case_g1 : g.x1 ≠ 0 →
        ∃ b1 b2 : m81_Vec3 F,
          m81_dot3 g b1 = 0 ∧ m81_dot3 g b2 = 0 ∧
          (∀ c1 c2 : F, m81_add3 (m81_smul3 c1 b1) (m81_smul3 c2 b2) = m81_zero3 → c1 = 0 ∧ c2 = 0) ∧
          (∀ v : m81_Vec3 F, m81_dot3 g v = 0 →
            ∃ c1 c2 : F, v = m81_add3 (m81_smul3 c1 b1) (m81_smul3 c2 b2)) := by
      intro hg1
      refine ⟨⟨g.x2, -g.x1, 0⟩, ⟨g.x3, 0, -g.x1⟩, ?_, ?_, ?_, ?_⟩
      · unfold m81_dot3; dsimp
        rw [mul_zero, add_zero, mul_neg, mul_comm g.x2 g.x1, add_neg_cancel]
      · unfold m81_dot3; dsimp
        rw [mul_zero, add_zero, mul_neg, mul_comm g.x3 g.x1, add_neg_cancel]
      · intro c1 c2 hc
        have hx2 : c1 * (-g.x1) + c2 * 0 = 0 := congrArg m81_Vec3.x2 hc
        have hx3 : c1 * 0 + c2 * (-g.x1) = 0 := congrArg m81_Vec3.x3 hc
        rw [mul_zero, add_zero, mul_neg] at hx2
        rw [mul_zero, zero_add, mul_neg] at hx3
        exact ⟨eq_of_mul_right_cancel hg1 ((eq_zero_of_neg_eq_zero hx2).trans (zero_mul g.x1).symm),
               eq_of_mul_right_cancel hg1 ((eq_zero_of_neg_eq_zero hx3).trans (zero_mul g.x1).symm)⟩
      · intro v hgv
        refine ⟨-(v.x2 / g.x1), -(v.x3 / g.x1), ?_⟩
        apply m81_vec3_ext
        · show v.x1 = (-(v.x2 / g.x1)) * g.x2 + (-(v.x3 / g.x1)) * g.x3
          apply eq_of_mul_right_cancel hg1
          rw [add_mul,
              neg_mul (v.x2 / g.x1) g.x2, neg_mul ((v.x2 / g.x1) * g.x2) g.x1,
              neg_mul (v.x3 / g.x1) g.x3, neg_mul ((v.x3 / g.x1) * g.x3) g.x1,
              mul_comm (v.x2 / g.x1) g.x2, mul_assoc g.x2 (v.x2 / g.x1) g.x1,
              div_mul_cancel _ hg1,
              mul_comm (v.x3 / g.x1) g.x3, mul_assoc g.x3 (v.x3 / g.x1) g.x1,
              div_mul_cancel _ hg1, ← neg_add, mul_comm v.x1 g.x1]
          apply eq_neg_of_add_eq_zero
          rw [add_comm (g.x2 * v.x2 + g.x3 * v.x3) (g.x1 * v.x1),
              ← add_assoc (g.x1 * v.x1) (g.x2 * v.x2) (g.x3 * v.x3)]
          exact hgv
        · show v.x2 = (-(v.x2 / g.x1)) * (-g.x1) + (-(v.x3 / g.x1)) * 0
          rw [mul_zero, add_zero, neg_mul_neg, div_mul_cancel _ hg1]
        · show v.x3 = (-(v.x2 / g.x1)) * 0 + (-(v.x3 / g.x1)) * (-g.x1)
          rw [mul_zero, zero_add, neg_mul_neg, div_mul_cancel _ hg1]
    have h_case_g2 : g.x2 ≠ 0 →
        ∃ b1 b2 : m81_Vec3 F,
          m81_dot3 g b1 = 0 ∧ m81_dot3 g b2 = 0 ∧
          (∀ c1 c2 : F, m81_add3 (m81_smul3 c1 b1) (m81_smul3 c2 b2) = m81_zero3 → c1 = 0 ∧ c2 = 0) ∧
          (∀ v : m81_Vec3 F, m81_dot3 g v = 0 →
            ∃ c1 c2 : F, v = m81_add3 (m81_smul3 c1 b1) (m81_smul3 c2 b2)) := by
      intro hg2
      refine ⟨⟨-g.x2, g.x1, 0⟩, ⟨0, g.x3, -g.x2⟩, ?_, ?_, ?_, ?_⟩
      · unfold m81_dot3; dsimp
        rw [mul_zero, add_zero, mul_neg, mul_comm g.x2 g.x1, neg_add_cancel]
      · unfold m81_dot3; dsimp
        rw [mul_zero, zero_add, mul_neg, mul_comm g.x3 g.x2, add_neg_cancel]
      · intro c1 c2 hc
        have hx1 : c1 * (-g.x2) + c2 * 0 = 0 := congrArg m81_Vec3.x1 hc
        have hx3 : c1 * 0 + c2 * (-g.x2) = 0 := congrArg m81_Vec3.x3 hc
        rw [mul_zero, add_zero, mul_neg] at hx1
        rw [mul_zero, zero_add, mul_neg] at hx3
        exact ⟨eq_of_mul_right_cancel hg2 ((eq_zero_of_neg_eq_zero hx1).trans (zero_mul g.x2).symm),
               eq_of_mul_right_cancel hg2 ((eq_zero_of_neg_eq_zero hx3).trans (zero_mul g.x2).symm)⟩
      · intro v hgv
        refine ⟨-(v.x1 / g.x2), -(v.x3 / g.x2), ?_⟩
        apply m81_vec3_ext
        · show v.x1 = (-(v.x1 / g.x2)) * (-g.x2) + (-(v.x3 / g.x2)) * 0
          rw [mul_zero, add_zero, neg_mul_neg, div_mul_cancel _ hg2]
        · show v.x2 = (-(v.x1 / g.x2)) * g.x1 + (-(v.x3 / g.x2)) * g.x3
          apply eq_of_mul_right_cancel hg2
          rw [add_mul,
              neg_mul (v.x1 / g.x2) g.x1, neg_mul ((v.x1 / g.x2) * g.x1) g.x2,
              neg_mul (v.x3 / g.x2) g.x3, neg_mul ((v.x3 / g.x2) * g.x3) g.x2,
              mul_comm (v.x1 / g.x2) g.x1, mul_assoc g.x1 (v.x1 / g.x2) g.x2,
              div_mul_cancel _ hg2,
              mul_comm (v.x3 / g.x2) g.x3, mul_assoc g.x3 (v.x3 / g.x2) g.x2,
              div_mul_cancel _ hg2, ← neg_add, mul_comm v.x2 g.x2]
          apply eq_neg_of_add_eq_zero
          rw [add_assoc (g.x1 * v.x1) (g.x3 * v.x3) (g.x2 * v.x2),
              add_comm (g.x3 * v.x3) (g.x2 * v.x2),
              ← add_assoc (g.x1 * v.x1) (g.x2 * v.x2) (g.x3 * v.x3)]
          exact hgv
        · show v.x3 = (-(v.x1 / g.x2)) * 0 + (-(v.x3 / g.x2)) * (-g.x2)
          rw [mul_zero, zero_add, neg_mul_neg, div_mul_cancel _ hg2]
    cases OrderedField.lt_trichotomy g.x3 0 with
    | inl hlt => exact h_case_g3 (fun h => OrderedField.lt_irrefl 0 (h ▸ hlt))
    | inr hrest3 =>
      cases hrest3 with
      | inr hgt => exact h_case_g3 (ne_of_gt hgt)
      | inl hx3_0 =>
        cases OrderedField.lt_trichotomy g.x1 0 with
        | inl hlt => exact h_case_g1 (fun h => OrderedField.lt_irrefl 0 (h ▸ hlt))
        | inr hrest1 =>
          cases hrest1 with
          | inr hgt => exact h_case_g1 (ne_of_gt hgt)
          | inl hx1_0 =>
            cases OrderedField.lt_trichotomy g.x2 0 with
            | inl hlt => exact h_case_g2 (fun h => OrderedField.lt_irrefl 0 (h ▸ hlt))
            | inr hrest2 =>
              cases hrest2 with
              | inr hgt => exact h_case_g2 (ne_of_gt hgt)
              | inl hx2_0 =>
                exact False.elim (hg_ne (m81_vec3_ext hx1_0 hx2_0 hx3_0))
  have h_part3 :
      m81_dot3 g g = 1 →
        ∃ d1 d2 : m81_Vec3 F,
          m81_dot3 g d1 = 0 ∧
          m81_dot3 g d2 = 0 ∧
          m81_dot3 d1 d1 = 1 ∧
          m81_dot3 d2 d2 = 1 ∧
          m81_dot3 d1 d2 = 0 ∧
          (∀ c1 c2 : F, m81_add3 (m81_smul3 c1 d1) (m81_smul3 c2 d2) = m81_zero3 → c1 = 0 ∧ c2 = 0) ∧
          (∀ v : m81_Vec3 F, m81_dot3 g v = 0 →
            v = m81_add3 (m81_smul3 (m81_dot3 d1 v) d1) (m81_smul3 (m81_dot3 d2 v) d2)) := by
    intro hg_unit
    cases OrderedField.lt_trichotomy ((1 : F) + g.x3) 0 with
    | inl hlt =>
      have h_ne : (1 : F) + g.x3 ≠ 0 := fun h => OrderedField.lt_irrefl 0 (h ▸ hlt)
      exact ⟨m81_stereo_dark_d1 g, m81_stereo_dark_d2 g,
             m81_stereo_dark_frame_properties hg_unit h_ne⟩
    | inr hrest =>
      cases hrest with
      | inr hgt =>
        exact ⟨m81_stereo_dark_d1 g, m81_stereo_dark_d2 g,
               m81_stereo_dark_frame_properties hg_unit (ne_of_gt hgt)⟩
      | inl heq0 =>
        have hgx3 : g.x3 = -(1 : F) := eq_neg_of_add_eq_zero heq0
        have hsq3 : sq g.x3 = 1 := by
          rw [hgx3, (m81_sq_ops 1 1).1]
          unfold sq; exact mul_one 1
        have h12_zero : sq g.x1 + sq g.x2 = 0 := by
          unfold m81_dot3 at hg_unit
          change (sq g.x1 + sq g.x2) + sq g.x3 = 1 at hg_unit
          rw [hsq3] at hg_unit
          apply add_right_cancel (c := (1 : F))
          rw [hg_unit, zero_add]
        have h12 := m81_eq_zero_of_add_nonneg_eq_zero (sq_nonneg g.x1) (sq_nonneg g.x2) h12_zero
        have hg1 : g.x1 = 0 := m81_sq_eq_zero_iff.mp h12.1
        have hg2 : g.x2 = 0 := m81_sq_eq_zero_iff.mp h12.2
        have h_b := m81_basis3_dots (F := F)
        refine ⟨m81_e1_3, m81_e2_3, ?_, ?_, h_b.1, h_b.2.1, h_b.2.2.2.1, ?_, ?_⟩
        · unfold m81_dot3 m81_e1_3; dsimp; rw [hg1, mul_one, mul_zero, mul_zero, add_zero, add_zero]
        · unfold m81_dot3 m81_e2_3; dsimp; rw [hg2, mul_zero, mul_one, mul_zero, add_zero, add_zero]
        · intro c1 c2 hc
          have hc1 : c1 * 1 + c2 * 0 = 0 := congrArg m81_Vec3.x1 hc
          have hc2 : c1 * 0 + c2 * 1 = 0 := congrArg m81_Vec3.x2 hc
          rw [mul_one, mul_zero, add_zero] at hc1
          rw [mul_zero, mul_one, zero_add] at hc2
          exact ⟨hc1, hc2⟩
        · intro v hgv
          unfold m81_dot3 at hgv
          rw [hg1, hg2, hgx3, zero_mul, zero_mul, add_zero, zero_add, neg_mul, one_mul] at hgv
          have hv3 : v.x3 = 0 := eq_zero_of_neg_eq_zero hgv
          have hd1v : m81_dot3 m81_e1_3 v = v.x1 := by
            unfold m81_dot3 m81_e1_3; dsimp; rw [one_mul, zero_mul, zero_mul, add_zero, add_zero]
          have hd2v : m81_dot3 m81_e2_3 v = v.x2 := by
            unfold m81_dot3 m81_e2_3; dsimp; rw [zero_mul, one_mul, zero_mul, zero_add, add_zero]
          rw [hd1v, hd2v]
          apply m81_vec3_ext
          · show v.x1 = v.x1 * 1 + v.x2 * 0; rw [mul_one, mul_zero, add_zero]
          · show v.x2 = v.x1 * 0 + v.x2 * 1; rw [mul_zero, mul_one, zero_add]
          · show v.x3 = v.x1 * 0 + v.x2 * 0; rw [hv3, mul_zero, mul_zero, add_zero]
  exact ⟨h_part1, h_part2, h_part3⟩

/-! ### Part 4: Discrete Geodesic Parallel Transport, Pancharatnam Cycle Group & Loop-Reversal Inversion -/

/-- Single geodesic dark-subspace parallel-transport step from coupling vector `g` to `g'`. -/
def m81_transport_step (g g' : m81_Vec3 F) (v : m81_Vec3 F) : m81_Vec3 F :=
  m81_householder3 (m81_add3 g g') v

/-- Multi-step parallel transport starting at coupling vector `g_curr` through `targets : List (m81_Vec3 F)`. -/
def m81_transport_from : m81_Vec3 F → List (m81_Vec3 F) → m81_Vec3 F → m81_Vec3 F
  | _, [], v => v
  | g, g' :: rest, v => m81_transport_from g' rest (m81_transport_step g g' v)

/-- Closed cyclic parameter loop holonomy based at `g_base`, traversing `waypoints` and returning to `g_base`. -/
def m81_closed_loop_holonomy (g_base : m81_Vec3 F) (waypoints : List (m81_Vec3 F))
    (v : m81_Vec3 F) : m81_Vec3 F :=
  m81_transport_from g_base (waypoints ++ [g_base]) v

/-- Waypoint list reversal for time-reversed parameter paths. -/
def m81_reverse_waypoints {α : Type u} : List α → List α
  | [] => []
  | x :: xs => m81_reverse_waypoints xs ++ [x]

theorem m81_transport_step_orth (g g' v w : m81_Vec3 F) :
    m81_dot3 (m81_transport_step g g' v) (m81_transport_step g g' w) = m81_dot3 v w :=
  (invented_m81_householder_parallel_transport_orthogonal_energy_preservation
    (1 : F) (m81_add3 g g') v w).1

theorem m81_transport_step_symm_inv (g g' v : m81_Vec3 F) :
    m81_transport_step g' g (m81_transport_step g g' v) = v := by
  unfold m81_transport_step
  rw [m81_add3_comm g' g]
  exact (invented_m81_householder_parallel_transport_orthogonal_energy_preservation
    (1 : F) (m81_add3 g g') v m81_zero3).2.1

/-- Every geodesic transport step between unit turns vectors `g, g'` maps `D(g)` (`dot3 g v = 0`)
    into `D(g')` (`dot3 g' (step g g' v) = 0`) while conserving capacitor energy identically! -/
theorem m81_transport_step_preserves_dark_subspace {g g' v : m81_Vec3 F}
    (hg : m81_dot3 g g = 1) (hg' : m81_dot3 g' g' = 1) (hdark : m81_dot3 g v = 0) :
    m81_dot3 g' (m81_transport_step g g' v) = 0 := by
  unfold m81_transport_step
  let u := m81_add3 g g'
  cases OrderedField.lt_trichotomy (0 : F) (m81_dot3 u u) with
  | inl hpos =>
    have huu_ne : m81_dot3 u u ≠ 0 := ne_of_gt hpos
    have h_uu_eq : m81_dot3 u u = (2 : F) * m81_dot3 u g' := by
      show m81_dot3 (m81_add3 g g') (m81_add3 g g') = (2 : F) * m81_dot3 (m81_add3 g g') g'
      rw [m81_dot3_add_right, m81_dot3_comm (m81_add3 g g') g, m81_dot3_add_right,
          m81_dot3_comm (m81_add3 g g') g', m81_dot3_add_right,
          hg, hg', m81_dot3_comm g' g, add_comm (m81_dot3 g g') 1, m81_two_mul]
    have h_Ru_g' : m81_householder3 u g' = m81_neg3 g := by
      have hs : (1 : F) * m81_dot3 u u = (2 : F) * m81_dot3 u g' := by
        rw [one_mul, h_uu_eq]
      rw [m81_householder3_of_scale u g' 1 huu_ne hs,
          (m81_vec3_basic_ops u u 0).2.2.1]
      apply m81_vec3_ext
      · show g'.x1 - (g.x1 + g'.x1) = -g.x1
        rw [sub_eq_add_neg, neg_add, add_comm (-g.x1) (-g'.x1), ← add_assoc, add_neg_cancel, zero_add]
      · show g'.x2 - (g.x2 + g'.x2) = -g.x2
        rw [sub_eq_add_neg, neg_add, add_comm (-g.x2) (-g'.x2), ← add_assoc, add_neg_cancel, zero_add]
      · show g'.x3 - (g.x3 + g'.x3) = -g.x3
        rw [sub_eq_add_neg, neg_add, add_comm (-g.x3) (-g'.x3), ← add_assoc, add_neg_cancel, zero_add]
    have h_orth := (invented_m81_householder_parallel_transport_orthogonal_energy_preservation
      (1 : F) u g' (m81_householder3 u v)).1
    have h_inv := (invented_m81_householder_parallel_transport_orthogonal_energy_preservation
      (1 : F) u v m81_zero3).2.1
    rw [← h_orth, h_Ru_g', h_inv, (m81_dot3_smul_and_neg 0 g v).2.2.1, hdark, neg_zero]
  | inr hrest =>
    cases hrest with
    | inl heq0 =>
      have hu0 : u = m81_zero3 := (m81_dot3_self_eq_zero_iff u).mp heq0.symm
      have hg'_eq : g' = m81_neg3 g := by
        apply m81_vec3_ext
        · exact eq_neg_of_add_eq_zero (congrArg m81_Vec3.x1 hu0)
        · exact eq_neg_of_add_eq_zero (congrArg m81_Vec3.x2 hu0)
        · exact eq_neg_of_add_eq_zero (congrArg m81_Vec3.x3 hu0)
      show m81_dot3 g' (m81_householder3 u v) = 0
      rw [hu0, m81_householder3_zero, hg'_eq, (m81_dot3_smul_and_neg 0 g v).2.2.1, hdark, neg_zero]
    | inr hneg =>
      exact False.elim (hyst_not_lt_iff_le.mpr (m81_dot3_self_nonneg u) hneg)

theorem m81_transport_from_orth : ∀ (L : List (m81_Vec3 F)) (g v w : m81_Vec3 F),
    m81_dot3 (m81_transport_from g L v) (m81_transport_from g L w) = m81_dot3 v w
  | [], _, _, _ => rfl
  | g' :: rest, g, v, w => by
    show m81_dot3 (m81_transport_from g' rest (m81_transport_step g g' v))
                  (m81_transport_from g' rest (m81_transport_step g g' w)) = m81_dot3 v w
    rw [m81_transport_from_orth rest g', m81_transport_step_orth]

theorem m81_transport_from_append_end :
    ∀ (xs : List (m81_Vec3 F)) (g g_mid : m81_Vec3 F) (ys : List (m81_Vec3 F)) (v : m81_Vec3 F),
      m81_transport_from g ((xs ++ [g_mid]) ++ ys) v =
        m81_transport_from g_mid ys (m81_transport_from g (xs ++ [g_mid]) v)
  | [], _, _, _, _ => rfl
  | x :: rest, g, g_mid, ys, v =>
    m81_transport_from_append_end rest x g_mid ys (m81_transport_step g x v)

theorem m81_transport_from_reverse_cancel :
    ∀ (W : List (m81_Vec3 F)) (g_start g_end v : m81_Vec3 F),
      m81_transport_from g_end (m81_reverse_waypoints W ++ [g_start])
        (m81_transport_from g_start (W ++ [g_end]) v) = v
  | [], g_start, g_end, v => m81_transport_step_symm_inv g_start g_end v
  | x :: rest, g_start, g_end, v => by
    show m81_transport_from g_end ((m81_reverse_waypoints rest ++ [x]) ++ [g_start])
           (m81_transport_from x (rest ++ [g_end]) (m81_transport_step g_start x v)) = v
    rw [m81_transport_from_append_end (m81_reverse_waypoints rest) g_end x [g_start],
        m81_transport_from_reverse_cancel rest x g_end (m81_transport_step g_start x v)]
    exact m81_transport_step_symm_inv g_start x v

theorem m81_reverse_waypoints_involutive {α : Type u} (xs : List α) :
    m81_reverse_waypoints (m81_reverse_waypoints xs) = xs := by
  have h_app : ∀ (ys : List α) (y : α),
      m81_reverse_waypoints (ys ++ [y]) = y :: m81_reverse_waypoints ys := by
    intro ys
    induction ys with
    | nil => intro _; rfl
    | cons a rest ih =>
      intro y
      show m81_reverse_waypoints (rest ++ [y]) ++ [a] = y :: (m81_reverse_waypoints rest ++ [a])
      rw [ih y]
      rfl
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    show m81_reverse_waypoints (m81_reverse_waypoints rest ++ [x]) = x :: rest
    rw [h_app, ih]

/-- **Theorem 81.9 (`invented_m81_pancharatnam_geodesic_discrete_cycle_composition`)**:
    Discrete Pancharatnam geodesic cycle group structure for arbitrary closed coupling loops
    `W1, W2, W` based at `g_base`:
    1. **Exact Cycle Composition**: `U_{W1 ++ (g_base :: W2)} = U_{W2} ∘ U_{W1}`,
    2. **Time-Reversal Loop Inversion**: `U_{W_rev} (U_W v) = v` and `U_W (U_{W_rev} v) = v` (`U_{W_rev} = U_W⁻¹`),
    3. **Orthogonal Adjoint / Transpose Duality**: `dot3 (U_W v) w = dot3 v (U_{W_rev} w)` (`U_{W_rev} = U_W^T`),
    4. **Multi-Step Energy Conservation**: `E_cap(U_W v) = E_cap(v)`! -/
theorem invented_m81_pancharatnam_geodesic_discrete_cycle_composition
    (C_0 : F) (g_base : m81_Vec3 F) (W1 W2 W : List (m81_Vec3 F)) (v w : m81_Vec3 F) :
    m81_closed_loop_holonomy g_base (W1 ++ (g_base :: W2)) v =
      m81_closed_loop_holonomy g_base W2 (m81_closed_loop_holonomy g_base W1 v) ∧
    m81_closed_loop_holonomy g_base (m81_reverse_waypoints W)
      (m81_closed_loop_holonomy g_base W v) = v ∧
    m81_closed_loop_holonomy g_base W
      (m81_closed_loop_holonomy g_base (m81_reverse_waypoints W) v) = v ∧
    m81_dot3 (m81_closed_loop_holonomy g_base W v) w =
      m81_dot3 v (m81_closed_loop_holonomy g_base (m81_reverse_waypoints W) w) ∧
    m81_tripod_cap_energy C_0 (m81_closed_loop_holonomy g_base W v) =
      m81_tripod_cap_energy C_0 v := by
  have h_comp :
      m81_closed_loop_holonomy g_base (W1 ++ (g_base :: W2)) v =
        m81_closed_loop_holonomy g_base W2 (m81_closed_loop_holonomy g_base W1 v) := by
    unfold m81_closed_loop_holonomy
    have h_list : (W1 ++ (g_base :: W2)) ++ [g_base] = (W1 ++ [g_base]) ++ (W2 ++ [g_base]) := by
      induction W1 with
      | nil => rfl
      | cons a rest ih =>
        show a :: ((rest ++ (g_base :: W2)) ++ [g_base]) =
             a :: ((rest ++ [g_base]) ++ (W2 ++ [g_base]))
        rw [ih]
    rw [h_list]
    exact m81_transport_from_append_end W1 g_base g_base (W2 ++ [g_base]) v
  have h_left_inv : ∀ (u : m81_Vec3 F),
      m81_closed_loop_holonomy g_base (m81_reverse_waypoints W)
        (m81_closed_loop_holonomy g_base W u) = u := by
    intro u
    unfold m81_closed_loop_holonomy
    exact m81_transport_from_reverse_cancel W g_base g_base u
  have h_right_inv :
      m81_closed_loop_holonomy g_base W
        (m81_closed_loop_holonomy g_base (m81_reverse_waypoints W) v) = v := by
    have h1 := m81_transport_from_reverse_cancel (m81_reverse_waypoints W) g_base g_base v
    rw [m81_reverse_waypoints_involutive W] at h1
    exact h1
  have h_adj :
      m81_dot3 (m81_closed_loop_holonomy g_base W v) w =
        m81_dot3 v (m81_closed_loop_holonomy g_base (m81_reverse_waypoints W) w) := by
    unfold m81_closed_loop_holonomy
    rw [← m81_transport_from_orth (m81_reverse_waypoints W ++ [g_base]) g_base
          (m81_transport_from g_base (W ++ [g_base]) v) w,
        m81_transport_from_reverse_cancel W g_base g_base v]
  have h_en :
      m81_tripod_cap_energy C_0 (m81_closed_loop_holonomy g_base W v) =
        m81_tripod_cap_energy C_0 v := by
    unfold m81_tripod_cap_energy m81_closed_loop_holonomy
    rw [m81_transport_from_orth (W ++ [g_base]) g_base v v]
  exact ⟨h_comp, h_left_inv v, h_right_inv, h_adj, h_en⟩

/-! ### Part 5: Non-Abelian Wilczek–Zee Circuit Holonomy (`Loop_A` vs. `Loop_B`) -/

/-- Reference initial coupling vector `g_init = (0, 0, 1)` where dark-state qubit lives on `(v_1, v_2, 0)`. -/
def m81_g_init : m81_Vec3 F := ⟨0, 0, 1⟩

/-- Closed cyclic octant loop `Loop_A`: `(0,0,1) → (1,0,0) → (0,1,0) → (0,0,1)`. -/
def m81_loop_A : List (m81_Vec3 F) := [⟨1, 0, 0⟩, ⟨0, 1, 0⟩]

/-- Closed cyclic projective Grassmannian meridian loop `Loop_B`: `(0,0,1) → (1,0,0) → (0,0,-1) → (0,0,1)`. -/
def m81_loop_B : List (m81_Vec3 F) := [⟨1, 0, 0⟩, ⟨0, 0, -(1 : F)⟩]

/-- `2×2` dark-subspace holonomy matrices `U_A = [[0, -1], [1, 0]] ∈ SO(2, F)` and `U_B = [[-1, 0], [0, 1]] ∈ O(2, F)`. -/
def m81_mat_UA : m81_Mat2 F := ⟨0, -(1 : F), 1, 0⟩
def m81_mat_UB : m81_Mat2 F := ⟨-(1 : F), 0, 0, 1⟩

theorem m81_step_e3_to_e1 (v1 v2 : F) :
    m81_householder3 (m81_add3 (⟨0, 0, 1⟩ : m81_Vec3 F) ⟨1, 0, 0⟩) ⟨v1, v2, 0⟩ = ⟨0, v2, -v1⟩ := by
  let u1 : m81_Vec3 F := m81_add3 ⟨0, 0, 1⟩ ⟨1, 0, 0⟩
  have hu1 : m81_dot3 u1 u1 = 2 := by
    dsimp only [u1]; unfold m81_dot3 m81_add3; dsimp
    rw [zero_add, add_zero, add_zero, mul_one, mul_zero, add_zero]; rfl
  have hne1 : m81_dot3 u1 u1 ≠ 0 := by rw [hu1]; exact two_ne_zero
  have hs1 : v1 * m81_dot3 u1 u1 = (2 : F) * m81_dot3 u1 ⟨v1, v2, 0⟩ := by
    rw [hu1, mul_comm v1 2]
    have hd : m81_dot3 u1 ⟨v1, v2, 0⟩ = v1 := by
      dsimp only [u1]; unfold m81_dot3 m81_add3; dsimp
      rw [zero_add, add_zero, add_zero, one_mul, zero_mul, mul_zero, add_zero, add_zero]
    rw [hd]
  rw [m81_householder3_of_scale u1 ⟨v1, v2, 0⟩ v1 hne1 hs1]
  apply m81_vec3_ext
  · show v1 - v1 * (0 + 1) = 0; rw [zero_add, mul_one, sub_self]
  · show v2 - v1 * (0 + 0) = v2; rw [add_zero, mul_zero, sub_zero]
  · show (0 : F) - v1 * (1 + 0) = -v1; rw [add_zero, mul_one, sub_eq_add_neg, zero_add]

theorem m81_eval_loop_A (v1 v2 : F) :
    m81_closed_loop_holonomy m81_g_init m81_loop_A ⟨v1, v2, 0⟩ = ⟨-v2, v1, 0⟩ := by
  unfold m81_closed_loop_holonomy m81_loop_A m81_g_init m81_transport_from m81_transport_step
  have h2 : m81_householder3 (m81_add3 (⟨1, 0, 0⟩ : m81_Vec3 F) ⟨0, 1, 0⟩) ⟨0, v2, -v1⟩ =
      ⟨-v2, 0, -v1⟩ := by
    let u2 : m81_Vec3 F := m81_add3 ⟨1, 0, 0⟩ ⟨0, 1, 0⟩
    have hu2 : m81_dot3 u2 u2 = 2 := by
      dsimp only [u2]; unfold m81_dot3 m81_add3; dsimp
      rw [add_zero, zero_add, add_zero, mul_one, mul_zero, add_zero]; rfl
    have hne2 : m81_dot3 u2 u2 ≠ 0 := by rw [hu2]; exact two_ne_zero
    have hs2 : v2 * m81_dot3 u2 u2 = (2 : F) * m81_dot3 u2 ⟨0, v2, -v1⟩ := by
      rw [hu2, mul_comm v2 2]
      have hd : m81_dot3 u2 ⟨0, v2, -v1⟩ = v2 := by
        dsimp only [u2]; unfold m81_dot3 m81_add3; dsimp
        rw [add_zero, zero_add, add_zero, mul_zero, one_mul, zero_mul, zero_add, add_zero]
      rw [hd]
    rw [m81_householder3_of_scale u2 ⟨0, v2, -v1⟩ v2 hne2 hs2]
    apply m81_vec3_ext
    · show (0 : F) - v2 * (1 + 0) = -v2; rw [add_zero, mul_one, sub_eq_add_neg, zero_add]
    · show v2 - v2 * (0 + 1) = 0; rw [zero_add, mul_one, sub_self]
    · show -v1 - v2 * (0 + 0) = -v1; rw [add_zero, mul_zero, sub_zero]
  have h3 : m81_householder3 (m81_add3 (⟨0, 1, 0⟩ : m81_Vec3 F) ⟨0, 0, 1⟩) ⟨-v2, 0, -v1⟩ =
      ⟨-v2, v1, 0⟩ := by
    let u3 : m81_Vec3 F := m81_add3 ⟨0, 1, 0⟩ ⟨0, 0, 1⟩
    have hu3 : m81_dot3 u3 u3 = 2 := by
      dsimp only [u3]; unfold m81_dot3 m81_add3; dsimp
      rw [add_zero, add_zero, zero_add, zero_mul, mul_one, zero_add]; rfl
    have hne3 : m81_dot3 u3 u3 ≠ 0 := by rw [hu3]; exact two_ne_zero
    have hs3 : (-v1) * m81_dot3 u3 u3 = (2 : F) * m81_dot3 u3 ⟨-v2, 0, -v1⟩ := by
      rw [hu3, mul_comm (-v1) 2]
      have hd : m81_dot3 u3 ⟨-v2, 0, -v1⟩ = -v1 := by
        dsimp only [u3]; unfold m81_dot3 m81_add3; dsimp
        rw [add_zero, add_zero, zero_add, zero_mul, mul_zero, one_mul, add_zero, zero_add]
      rw [hd]
    rw [m81_householder3_of_scale u3 ⟨-v2, 0, -v1⟩ (-v1) hne3 hs3]
    apply m81_vec3_ext
    · show -v2 - (-v1) * (0 + 0) = -v2; rw [add_zero, mul_zero, sub_zero]
    · show (0 : F) - (-v1) * (1 + 0) = v1
      rw [add_zero, mul_one, sub_eq_add_neg, zero_add, neg_neg]
    · show -v1 - (-v1) * (0 + 1) = 0; rw [zero_add, mul_one, sub_self]
  show m81_householder3 (m81_add3 ⟨0, 1, 0⟩ ⟨0, 0, 1⟩)
         (m81_householder3 (m81_add3 ⟨1, 0, 0⟩ ⟨0, 1, 0⟩)
           (m81_householder3 (m81_add3 ⟨0, 0, 1⟩ ⟨1, 0, 0⟩) ⟨v1, v2, 0⟩)) = ⟨-v2, v1, 0⟩
  rw [m81_step_e3_to_e1, h2, h3]

theorem m81_eval_loop_B (v1 v2 : F) :
    m81_closed_loop_holonomy m81_g_init m81_loop_B ⟨v1, v2, 0⟩ = ⟨-v1, v2, 0⟩ := by
  unfold m81_closed_loop_holonomy m81_loop_B m81_g_init m81_transport_from m81_transport_step
  have h2 : m81_householder3 (m81_add3 (⟨1, 0, 0⟩ : m81_Vec3 F) ⟨0, 0, -(1 : F)⟩) ⟨0, v2, -v1⟩ =
      ⟨-v1, v2, 0⟩ := by
    let u2 : m81_Vec3 F := m81_add3 ⟨1, 0, 0⟩ ⟨0, 0, -(1 : F)⟩
    have hu2 : m81_dot3 u2 u2 = 2 := by
      dsimp only [u2]; unfold m81_dot3 m81_add3; dsimp
      rw [add_zero, add_zero, zero_add, mul_one, mul_zero, add_zero, neg_mul_neg, mul_one]; rfl
    have hne2 : m81_dot3 u2 u2 ≠ 0 := by rw [hu2]; exact two_ne_zero
    have hs2 : v1 * m81_dot3 u2 u2 = (2 : F) * m81_dot3 u2 ⟨0, v2, -v1⟩ := by
      rw [hu2, mul_comm v1 2]
      have hd : m81_dot3 u2 ⟨0, v2, -v1⟩ = v1 := by
        dsimp only [u2]; unfold m81_dot3 m81_add3; dsimp
        rw [add_zero, add_zero, zero_add, mul_zero, zero_mul, add_zero, zero_add, neg_mul_neg, one_mul]
      rw [hd]
    rw [m81_householder3_of_scale u2 ⟨0, v2, -v1⟩ v1 hne2 hs2]
    apply m81_vec3_ext
    · show (0 : F) - v1 * (1 + 0) = -v1; rw [add_zero, mul_one, sub_eq_add_neg, zero_add]
    · show v2 - v1 * (0 + 0) = v2; rw [add_zero, mul_zero, sub_zero]
    · show -v1 - v1 * (0 + (-(1 : F))) = 0
      rw [zero_add, mul_neg, mul_one, sub_eq_add_neg (-v1) (-v1), neg_neg, neg_add_cancel]
  have h3 : m81_householder3 (m81_add3 (⟨0, 0, -(1 : F)⟩ : m81_Vec3 F) ⟨0, 0, 1⟩) ⟨-v1, v2, 0⟩ =
      ⟨-v1, v2, 0⟩ := by
    have hz : m81_add3 (⟨0, 0, -(1 : F)⟩ : m81_Vec3 F) ⟨0, 0, 1⟩ = m81_zero3 :=
      m81_vec3_ext (add_zero 0) (add_zero 0) (neg_add_cancel 1)
    rw [hz, m81_householder3_zero]
  show m81_householder3 (m81_add3 ⟨0, 0, -(1 : F)⟩ ⟨0, 0, 1⟩)
         (m81_householder3 (m81_add3 ⟨1, 0, 0⟩ ⟨0, 0, -(1 : F)⟩)
           (m81_householder3 (m81_add3 ⟨0, 0, 1⟩ ⟨1, 0, 0⟩) ⟨v1, v2, 0⟩)) = ⟨-v1, v2, 0⟩
  rw [m81_step_e3_to_e1, h2, h3]

/-- **Theorem 81.4 (`invented_m81_wilczek_zee_non_abelian_holonomy_noncommutativity`)**:
    **Non-Abelian Wilczek–Zee Circuit Holonomy Theorem!**
    For the two closed cyclic parameter loops `m81_loop_A` and `m81_loop_B` in the `3`-capacitor tripod
    coupling space `(g_1, g_2, g_3)` (both returning `g` to the exact initial coupling `g_init = (0, 0, 1)`):
    1. Both `U_A` and `U_B` map the zero-frequency dark subspace `v_3 = 0` back onto `v_3 = 0`
       (`U_A(v_1, v_2, 0) = (-v_2, v_1, 0)`, `U_B(v_1, v_2, 0) = (-v_1, v_2, 0)`), conserve dark-state
       energy `sq v_1 + sq v_2`, and act via `2×2` orthogonal holonomy matrices `m81_mat_UA ∈ SO(2, F)`
       (`det = +1`) and `m81_mat_UB ∈ O(2, F)` (`det = -1`);
    2. **Non-Commutativity**: For every non-zero dark capacitor state `(v_1, v_2, 0) ≠ (0, 0, 0)`,
       **`U_A (U_B v) ≠ U_B (U_A v)`** — sweeping Loop B then Loop A performs a strictly different
       matrix computation `(-v_2, -v_1, 0)` vs. `(v_2, v_1, 0)` despite identically `0` dynamical phase! -/
theorem invented_m81_wilczek_zee_non_abelian_holonomy_noncommutativity
    (v1 v2 : F) :
    let U_A := m81_closed_loop_holonomy m81_g_init m81_loop_A
    let U_B := m81_closed_loop_holonomy m81_g_init m81_loop_B
    U_A ⟨v1, v2, 0⟩ = ⟨-v2, v1, 0⟩ ∧
    U_B ⟨v1, v2, 0⟩ = ⟨-v1, v2, 0⟩ ∧
    m81_hub_voltage m81_g_init (U_A ⟨v1, v2, 0⟩) = 0 ∧
    m81_hub_voltage m81_g_init (U_B ⟨v1, v2, 0⟩) = 0 ∧
    sq (-v2) + sq v1 = sq v1 + sq v2 ∧
    sq (-v1) + sq v2 = sq v1 + sq v2 ∧
    m81_mat2_det (m81_mat_UA : m81_Mat2 F) = 1 ∧
    m81_mat2_det (m81_mat_UB : m81_Mat2 F) = -(1 : F) ∧
    U_A (U_B ⟨v1, v2, 0⟩) = ⟨-v2, -v1, 0⟩ ∧
    U_B (U_A ⟨v1, v2, 0⟩) = ⟨v2, v1, 0⟩ ∧
    ((⟨v1, v2, 0⟩ : m81_Vec3 F) ≠ m81_zero3 → U_A (U_B ⟨v1, v2, 0⟩) ≠ U_B (U_A ⟨v1, v2, 0⟩)) := by
  dsimp only
  have hA : m81_closed_loop_holonomy m81_g_init m81_loop_A ⟨v1, v2, 0⟩ = ⟨-v2, v1, 0⟩ :=
    m81_eval_loop_A v1 v2
  have hB : m81_closed_loop_holonomy m81_g_init m81_loop_B ⟨v1, v2, 0⟩ = ⟨-v1, v2, 0⟩ :=
    m81_eval_loop_B v1 v2
  have hhubA : m81_hub_voltage m81_g_init (m81_closed_loop_holonomy m81_g_init m81_loop_A ⟨v1, v2, 0⟩) = 0 := by
    rw [hA]; unfold m81_hub_voltage m81_dot3 m81_g_init; dsimp
    rw [zero_mul, zero_mul, mul_zero, add_zero, add_zero]
  have hhubB : m81_hub_voltage m81_g_init (m81_closed_loop_holonomy m81_g_init m81_loop_B ⟨v1, v2, 0⟩) = 0 := by
    rw [hB]; unfold m81_hub_voltage m81_dot3 m81_g_init; dsimp
    rw [zero_mul, zero_mul, mul_zero, add_zero, add_zero]
  have henA : sq (-v2) + sq v1 = sq v1 + sq v2 := by rw [(m81_sq_ops v2 1).1, add_comm]
  have henB : sq (-v1) + sq v2 = sq v1 + sq v2 := by rw [(m81_sq_ops v1 1).1]
  have hdetA : m81_mat2_det (m81_mat_UA : m81_Mat2 F) = 1 := by
    unfold m81_mat2_det m81_mat_UA; dsimp
    rw [zero_mul, neg_mul, one_mul, sub_eq_add_neg, neg_neg, zero_add]
  have hdetB : m81_mat2_det (m81_mat_UB : m81_Mat2 F) = -(1 : F) := by
    unfold m81_mat2_det m81_mat_UB; dsimp
    rw [neg_mul, one_mul, zero_mul, sub_zero]
  have hAB : m81_closed_loop_holonomy m81_g_init m81_loop_A
               (m81_closed_loop_holonomy m81_g_init m81_loop_B ⟨v1, v2, 0⟩) = ⟨-v2, -v1, 0⟩ := by
    rw [hB, m81_eval_loop_A (-v1) v2]
  have hBA : m81_closed_loop_holonomy m81_g_init m81_loop_B
               (m81_closed_loop_holonomy m81_g_init m81_loop_A ⟨v1, v2, 0⟩) = ⟨v2, v1, 0⟩ := by
    rw [hA, m81_eval_loop_B (-v2) v1, neg_neg]
  have h_neq :
      (⟨v1, v2, 0⟩ : m81_Vec3 F) ≠ m81_zero3 →
        m81_closed_loop_holonomy m81_g_init m81_loop_A
          (m81_closed_loop_holonomy m81_g_init m81_loop_B ⟨v1, v2, 0⟩) ≠
        m81_closed_loop_holonomy m81_g_init m81_loop_B
          (m81_closed_loop_holonomy m81_g_init m81_loop_A ⟨v1, v2, 0⟩) := by
    intro hv_ne heq
    rw [hAB, hBA] at heq
    have hx1 : -v2 = v2 := congrArg m81_Vec3.x1 heq
    have hx2 : -v1 = v1 := congrArg m81_Vec3.x2 heq
    have hv2_0 : v2 = 0 := by
      have h2v2 : (2 : F) * v2 = 0 := by
        rw [m81_two_mul]
        calc v2 + v2
          _ = (-v2) + v2 := by rw [hx1]
          _ = 0 := neg_add_cancel v2
      exact eq_of_mul_right_cancel two_ne_zero
        ((mul_comm v2 2).trans (h2v2.trans (zero_mul 2).symm))
    have hv1_0 : v1 = 0 := by
      have h2v1 : (2 : F) * v1 = 0 := by
        rw [m81_two_mul]
        calc v1 + v1
          _ = (-v1) + v1 := by rw [hx2]
          _ = 0 := neg_add_cancel v1
      exact eq_of_mul_right_cancel two_ne_zero
        ((mul_comm v1 2).trans (h2v1.trans (zero_mul 2).symm))
    exact hv_ne (m81_vec3_ext hv1_0 hv2_0 rfl)
  exact ⟨hA, hB, hhubA, hhubB, henA, henB, hdetA, hdetB, hAB, hBA, h_neq⟩

/-! ### Part 6: Continuous Rational Pythagorean `SO(2, F)` Solid-Angle Berry Holonomy (`3/5, 4/5` & `7/25, 24/25`) -/

/-- Rational Pythagorean unit coupling vector `g_pyth = (3/5, 4/5, 0)`. -/
def m81_g_pyth : m81_Vec3 F := ⟨(3 : F) / m81_n5, (4 : F) / m81_n5, 0⟩

/-- Spherical-triangle loop `[(1,0,0), (3/5, 4/5, 0)]` producing `SO(2, F)` rotation `[[3/5, -4/5], [4/5, 3/5]]`. -/
def m81_loop_pyth_3_4_5 : List (m81_Vec3 F) := [⟨1, 0, 0⟩, m81_g_pyth]

/-- Complementary octant spherical-triangle loop `[(3/5, 4/5, 0), (0, 1, 0)]` producing `[[4/5, -3/5], [3/5, 4/5]]`,
    whose double traversal yields `[[7/25, -24/25], [24/25, 7/25]]`! -/
def m81_loop_pyth_comp : List (m81_Vec3 F) := [m81_g_pyth, ⟨0, 1, 0⟩]

def m81_mat_berry_5 : m81_Mat2 F :=
  ⟨(3 : F) / m81_n5, -((4 : F) / m81_n5), (4 : F) / m81_n5, (3 : F) / m81_n5⟩

def m81_mat_berry_25 : m81_Mat2 F :=
  ⟨m81_n7 / m81_n25, -(m81_n24 / m81_n25), m81_n24 / m81_n25, m81_n7 / m81_n25⟩

theorem m81_g_pyth_unit : m81_dot3 (m81_g_pyth : m81_Vec3 F) m81_g_pyth = 1 := by
  have hc := m81_const_pos_and_ne_zero (F := F)
  have hp := m81_pyth_small_identities (F := F)
  unfold m81_dot3 m81_g_pyth; dsimp
  rw [mul_zero, add_zero,
      m81_div_mul_div hc.2.1 hc.2.1,
      m81_div_mul_div hc.2.1 hc.2.1]
  change ((3 : F) * 3) / m81_n25 + ((4 : F) * 4) / m81_n25 = 1
  rw [← (m81_div_linear_ops ((3 : F) * 3) ((4 : F) * 4) m81_n25).2.1,
      hp.2.2.2.2.2.1, m81_div_self hc.2.2.2.2.2.2.2.2.2.2.1]

theorem m81_eval_loop_pyth_3_4_5 (v1 v2 : F) :
    m81_closed_loop_holonomy m81_g_init m81_loop_pyth_3_4_5 ⟨v1, v2, 0⟩ =
      ⟨((3 : F) / m81_n5) * v1 - ((4 : F) / m81_n5) * v2,
       ((4 : F) / m81_n5) * v1 + ((3 : F) / m81_n5) * v2,
       0⟩ := by
  have hc := m81_const_pos_and_ne_zero (F := F)
  have hp := m81_pyth_small_identities (F := F)
  have h5_ne : (m81_n5 : F) ≠ 0 := hc.2.1
  unfold m81_closed_loop_holonomy m81_loop_pyth_3_4_5 m81_g_init m81_transport_from m81_transport_step
  have h2 : m81_householder3 (m81_add3 (⟨1, 0, 0⟩ : m81_Vec3 F) m81_g_pyth) ⟨0, v2, -v1⟩ =
      ⟨-(((4 : F) / m81_n5) * v2), ((3 : F) / m81_n5) * v2, -v1⟩ := by
    let u2 : m81_Vec3 F := m81_add3 ⟨1, 0, 0⟩ m81_g_pyth
    have h8_5 : (1 : F) + (3 : F) / m81_n5 = m81_n8 / m81_n5 := by
      rw [← m81_div_self h5_ne, ← (m81_div_linear_ops m81_n5 3 m81_n5).2.1]
      have h53 : (m81_n5 : F) + 3 = m81_n8 := by
        unfold m81_n5 m81_n8
        rw [add_assoc (4 : F) 1 3, hp.2.2.1]
      rw [h53]
    have hu2 : m81_dot3 u2 u2 = m81_n16 / m81_n5 := by
      dsimp only [u2]
      rw [m81_dot3_add_right,
          m81_dot3_comm (m81_add3 ⟨1, 0, 0⟩ m81_g_pyth) ⟨1, 0, 0⟩, m81_dot3_add_right,
          m81_dot3_comm (m81_add3 ⟨1, 0, 0⟩ m81_g_pyth) m81_g_pyth, m81_dot3_add_right,
          m81_g_pyth_unit]
      have he11 : m81_dot3 (⟨1, 0, 0⟩ : m81_Vec3 F) ⟨1, 0, 0⟩ = 1 := (m81_basis3_dots (F := F)).1
      have he1g : m81_dot3 (⟨1, 0, 0⟩ : m81_Vec3 F) m81_g_pyth = (3 : F) / m81_n5 := by
        unfold m81_dot3 m81_g_pyth; dsimp; rw [one_mul, zero_mul, zero_mul, add_zero, add_zero]
      have hge1 : m81_dot3 (m81_g_pyth : m81_Vec3 F) ⟨1, 0, 0⟩ = (3 : F) / m81_n5 := by
        rw [m81_dot3_comm, he1g]
      rw [he11, he1g, hge1, add_comm ((3 : F) / m81_n5) 1, h8_5,
          ← (m81_div_linear_ops m81_n8 m81_n8 m81_n5).2.1]
      unfold m81_n16
      rw [hp.2.2.2.2.1]
    have hne2 : m81_dot3 u2 u2 ≠ 0 := by
      rw [hu2]; exact ne_of_gt (div_pos hc.2.2.2.2.2.1 hc.1)
    have h2_8 : (2 : F) * m81_n8 = m81_n16 := by
      rw [m81_two_mul]; unfold m81_n16; exact hp.2.2.2.2.1.symm
    have hs2 : (v2 / 2) * m81_dot3 u2 u2 = (2 : F) * m81_dot3 u2 ⟨0, v2, -v1⟩ := by
      rw [hu2]
      have hd : m81_dot3 u2 ⟨0, v2, -v1⟩ = ((4 : F) / m81_n5) * v2 := by
        dsimp only [u2]; unfold m81_dot3 m81_add3 m81_g_pyth; dsimp
        rw [mul_zero, zero_add, zero_add, add_zero, zero_mul, add_zero]
      rw [hd]
      have h_lhs : (v2 / 2) * (m81_n16 / m81_n5) = (m81_n8 / m81_n5) * v2 := by
        rw [← h2_8, m81_div_mul_div two_ne_zero h5_ne,
            mul_comm (2 : F) m81_n8, ← mul_assoc v2 m81_n8 2,
            mul_comm (2 : F) m81_n5,
            ← m81_div_mul_div h5_ne two_ne_zero,
            m81_div_self two_ne_zero, mul_one, mul_comm v2 m81_n8,
            ← (m81_div_linear_ops m81_n8 v2 m81_n5).2.2.2.2.2]
      have h_rhs : (2 : F) * (((4 : F) / m81_n5) * v2) = (m81_n8 / m81_n5) * v2 := by
        rw [← mul_assoc (2 : F) ((4 : F) / m81_n5) v2,
            (m81_div_linear_ops (2 : F) 4 m81_n5).2.2.2.2.1,
            m81_two_mul 4]
        rfl
      rw [h_lhs, h_rhs]
    rw [m81_householder3_of_scale u2 ⟨0, v2, -v1⟩ (v2 / 2) hne2 hs2]
    apply m81_vec3_ext
    · show (0 : F) - (v2 / 2) * (1 + (3 : F) / m81_n5) = -(((4 : F) / m81_n5) * v2)
      rw [h8_5, sub_eq_add_neg, zero_add]
      apply congrArg Neg.neg
      have h24_8 : (2 : F) * 4 = m81_n8 := by rw [m81_two_mul]; rfl
      rw [← h24_8, m81_div_mul_div two_ne_zero h5_ne,
          mul_comm (2 : F) 4, ← mul_assoc v2 4 2, mul_comm (2 : F) m81_n5,
          ← m81_div_mul_div h5_ne two_ne_zero,
          m81_div_self two_ne_zero, mul_one, mul_comm v2 4,
          ← (m81_div_linear_ops (4 : F) v2 m81_n5).2.2.2.2.2]
    · show v2 - (v2 / 2) * (0 + (4 : F) / m81_n5) = ((3 : F) / m81_n5) * v2
      rw [zero_add]
      have h_sub_term : (v2 / 2) * ((4 : F) / m81_n5) = ((2 : F) / m81_n5) * v2 := by
        rw [← hp.1, m81_div_mul_div two_ne_zero h5_ne,
            ← mul_assoc v2 2 2, mul_comm (2 : F) m81_n5,
            ← m81_div_mul_div h5_ne two_ne_zero,
            m81_div_self two_ne_zero, mul_one, mul_comm v2 2,
            ← (m81_div_linear_ops (2 : F) v2 m81_n5).2.2.2.2.2]
      rw [h_sub_term]
      have h52 : (m81_n5 : F) - 2 = 3 := by
        apply add_right_cancel (c := (2 : F))
        rw [sub_add_cancel]
        unfold m81_n5
        show (4 : F) + 1 = (2 + 1) + 2
        rw [add_assoc (2 : F) 1 2, add_comm (1 : F) 2, ← add_assoc (2 : F) 2 1]
        rfl
      calc v2 - ((2 : F) / m81_n5) * v2
        _ = (m81_n5 / m81_n5) * v2 - ((2 : F) / m81_n5) * v2 := by
            rw [m81_div_self h5_ne, one_mul]
        _ = ((m81_n5 - 2) / m81_n5) * v2 := by
            rw [← sub_mul, ← (m81_div_linear_ops m81_n5 2 m81_n5).2.2.1]
        _ = ((3 : F) / m81_n5) * v2 := by rw [h52]
    · show -v1 - (v2 / 2) * (0 + 0) = -v1
      rw [add_zero, mul_zero, sub_zero]
  have h3 : m81_householder3 (m81_add3 (m81_g_pyth : m81_Vec3 F) ⟨0, 0, 1⟩)
      ⟨-(((4 : F) / m81_n5) * v2), ((3 : F) / m81_n5) * v2, -v1⟩ =
      ⟨((3 : F) / m81_n5) * v1 - ((4 : F) / m81_n5) * v2,
       ((4 : F) / m81_n5) * v1 + ((3 : F) / m81_n5) * v2,
       0⟩ := by
    let u3 : m81_Vec3 F := m81_add3 m81_g_pyth ⟨0, 0, 1⟩
    let w2 : m81_Vec3 F := ⟨-(((4 : F) / m81_n5) * v2), ((3 : F) / m81_n5) * v2, -v1⟩
    have hu3 : m81_dot3 u3 u3 = 2 := by
      dsimp only [u3]
      rw [m81_dot3_add_right,
          m81_dot3_comm (m81_add3 m81_g_pyth ⟨0, 0, 1⟩) m81_g_pyth, m81_dot3_add_right,
          m81_dot3_comm (m81_add3 m81_g_pyth ⟨0, 0, 1⟩) ⟨0, 0, 1⟩, m81_dot3_add_right,
          m81_g_pyth_unit]
      have hge3 : m81_dot3 (m81_g_pyth : m81_Vec3 F) ⟨0, 0, 1⟩ = 0 := by
        unfold m81_dot3 m81_g_pyth; dsimp; rw [mul_zero, mul_zero, zero_mul, add_zero, add_zero]
      have he3g : m81_dot3 (⟨0, 0, 1⟩ : m81_Vec3 F) m81_g_pyth = 0 := by rw [m81_dot3_comm, hge3]
      have he33 : m81_dot3 (⟨0, 0, 1⟩ : m81_Vec3 F) ⟨0, 0, 1⟩ = 1 := (m81_basis3_dots (F := F)).2.2.1
      rw [hge3, he3g, he33, add_zero, zero_add]; rfl
    have hne3 : m81_dot3 u3 u3 ≠ 0 := by rw [hu3]; exact two_ne_zero
    have hs3 : (-v1) * m81_dot3 u3 u3 = (2 : F) * m81_dot3 u3 w2 := by
      rw [hu3, mul_comm (-v1) 2]
      have hd : m81_dot3 u3 w2 = -v1 := by
        dsimp only [u3, w2]; unfold m81_dot3 m81_add3 m81_g_pyth; dsimp
        rw [add_zero, add_zero, zero_add, one_mul,
            mul_neg ((3 : F) / m81_n5) _,
            ← mul_assoc ((3 : F) / m81_n5) ((4 : F) / m81_n5) v2,
            ← mul_assoc ((4 : F) / m81_n5) ((3 : F) / m81_n5) v2,
            mul_comm ((4 : F) / m81_n5) ((3 : F) / m81_n5),
            neg_add_cancel, zero_add]
      rw [hd]
    rw [m81_householder3_of_scale u3 w2 (-v1) hne3 hs3]
    apply m81_vec3_ext
    · show -(((4 : F) / m81_n5) * v2) - (-v1) * ((3 : F) / m81_n5 + 0) =
           ((3 : F) / m81_n5) * v1 - ((4 : F) / m81_n5) * v2
      rw [add_zero, neg_mul, sub_eq_add_neg (-(((4 : F) / m81_n5) * v2)) _, neg_neg,
          mul_comm v1 ((3 : F) / m81_n5), add_comm, ← sub_eq_add_neg]
    · show ((3 : F) / m81_n5) * v2 - (-v1) * ((4 : F) / m81_n5 + 0) =
           ((4 : F) / m81_n5) * v1 + ((3 : F) / m81_n5) * v2
      rw [add_zero, neg_mul, sub_eq_add_neg, neg_neg,
          mul_comm v1 ((4 : F) / m81_n5), add_comm]
    · show -v1 - (-v1) * (0 + 1) = 0
      rw [zero_add, mul_one, sub_self]
  show m81_householder3 (m81_add3 m81_g_pyth ⟨0, 0, 1⟩)
         (m81_householder3 (m81_add3 ⟨1, 0, 0⟩ m81_g_pyth)
           (m81_householder3 (m81_add3 ⟨0, 0, 1⟩ ⟨1, 0, 0⟩) ⟨v1, v2, 0⟩)) = _
  rw [m81_step_e3_to_e1, h2, h3]

theorem m81_eval_loop_pyth_comp (v1 v2 : F) :
    m81_closed_loop_holonomy m81_g_init m81_loop_pyth_comp ⟨v1, v2, 0⟩ =
      ⟨((4 : F) / m81_n5) * v1 - ((3 : F) / m81_n5) * v2,
       ((3 : F) / m81_n5) * v1 + ((4 : F) / m81_n5) * v2,
       0⟩ := by
  have hc := m81_const_pos_and_ne_zero (F := F)
  have hp := m81_pyth_small_identities (F := F)
  have h5_ne : (m81_n5 : F) ≠ 0 := hc.2.1
  have h9_ne : (m81_n9 : F) ≠ 0 := hc.2.2.2.2.1
  have h25_ne : (m81_n25 : F) ≠ 0 := hc.2.2.2.2.2.2.2.2.2.2.1
  unfold m81_closed_loop_holonomy m81_loop_pyth_comp m81_g_init m81_transport_from m81_transport_step
  let s1 : F := ((3 : F) / m81_n5) * v1 + ((4 : F) / m81_n5) * v2
  have h1 : m81_householder3 (m81_add3 (⟨0, 0, 1⟩ : m81_Vec3 F) m81_g_pyth) ⟨v1, v2, 0⟩ =
      ⟨v1 - ((3 : F) / m81_n5) * s1, v2 - ((4 : F) / m81_n5) * s1, -s1⟩ := by
    let u1 : m81_Vec3 F := m81_add3 ⟨0, 0, 1⟩ m81_g_pyth
    have hu1 : m81_dot3 u1 u1 = 2 := by
      dsimp only [u1]
      rw [m81_dot3_add_right,
          m81_dot3_comm (m81_add3 ⟨0, 0, 1⟩ m81_g_pyth) ⟨0, 0, 1⟩, m81_dot3_add_right,
          m81_dot3_comm (m81_add3 ⟨0, 0, 1⟩ m81_g_pyth) m81_g_pyth, m81_dot3_add_right,
          m81_g_pyth_unit]
      have he33 : m81_dot3 (⟨0, 0, 1⟩ : m81_Vec3 F) ⟨0, 0, 1⟩ = 1 := (m81_basis3_dots (F := F)).2.2.1
      have he3g : m81_dot3 (⟨0, 0, 1⟩ : m81_Vec3 F) m81_g_pyth = 0 := by
        unfold m81_dot3 m81_g_pyth; dsimp; rw [zero_mul, zero_mul, mul_zero, add_zero, add_zero]
      have hge3 : m81_dot3 (m81_g_pyth : m81_Vec3 F) ⟨0, 0, 1⟩ = 0 := by rw [m81_dot3_comm, he3g]
      rw [he33, he3g, hge3, add_zero, zero_add]; rfl
    have hne1 : m81_dot3 u1 u1 ≠ 0 := by rw [hu1]; exact two_ne_zero
    have hs1 : s1 * m81_dot3 u1 u1 = (2 : F) * m81_dot3 u1 ⟨v1, v2, 0⟩ := by
      rw [hu1, mul_comm s1 2]
      have hd : m81_dot3 u1 ⟨v1, v2, 0⟩ = s1 := by
        dsimp only [u1]; unfold m81_dot3 m81_add3 m81_g_pyth; dsimp
        rw [zero_add, zero_add, mul_zero, add_zero]
      rw [hd]
    rw [m81_householder3_of_scale u1 ⟨v1, v2, 0⟩ s1 hne1 hs1]
    apply m81_vec3_ext
    · show v1 - s1 * (0 + (3 : F) / m81_n5) = v1 - ((3 : F) / m81_n5) * s1
      rw [zero_add, mul_comm s1 _]
    · show v2 - s1 * (0 + (4 : F) / m81_n5) = v2 - ((4 : F) / m81_n5) * s1
      rw [zero_add, mul_comm s1 _]
    · show (0 : F) - s1 * (1 + 0) = -s1
      rw [add_zero, mul_one, sub_eq_add_neg, zero_add]
  let w1 : m81_Vec3 F := ⟨v1 - ((3 : F) / m81_n5) * s1, v2 - ((4 : F) / m81_n5) * s1, -s1⟩
  have h2 : m81_householder3 (m81_add3 (m81_g_pyth : m81_Vec3 F) ⟨0, 1, 0⟩) w1 =
      ⟨((4 : F) / m81_n5) * v1 - ((3 : F) / m81_n5) * v2, 0, -s1⟩ := by
    let u2 : m81_Vec3 F := m81_add3 m81_g_pyth ⟨0, 1, 0⟩
    have h45_1 : (4 : F) / m81_n5 + 1 = m81_n9 / m81_n5 := by
      rw [← m81_div_self h5_ne, ← (m81_div_linear_ops 4 m81_n5 m81_n5).2.1]; rfl
    have hu2 : m81_dot3 u2 u2 = m81_n18 / m81_n5 := by
      dsimp only [u2]
      rw [m81_dot3_add_right,
          m81_dot3_comm (m81_add3 m81_g_pyth ⟨0, 1, 0⟩) m81_g_pyth, m81_dot3_add_right,
          m81_dot3_comm (m81_add3 m81_g_pyth ⟨0, 1, 0⟩) ⟨0, 1, 0⟩, m81_dot3_add_right,
          m81_g_pyth_unit]
      have hge2 : m81_dot3 (m81_g_pyth : m81_Vec3 F) ⟨0, 1, 0⟩ = (4 : F) / m81_n5 := by
        unfold m81_dot3 m81_g_pyth; dsimp; rw [mul_zero, mul_one, zero_mul, zero_add, add_zero]
      have he2g : m81_dot3 (⟨0, 1, 0⟩ : m81_Vec3 F) m81_g_pyth = (4 : F) / m81_n5 := by
        rw [m81_dot3_comm, hge2]
      have he22 : m81_dot3 (⟨0, 1, 0⟩ : m81_Vec3 F) ⟨0, 1, 0⟩ = 1 := (m81_basis3_dots (F := F)).2.1
      rw [hge2, he2g, he22, add_comm (1 : F) ((4 : F) / m81_n5), h45_1,
          ← (m81_div_linear_ops m81_n9 m81_n9 m81_n5).2.1]
      unfold m81_n18; rw [m81_two_mul]; rfl
    have hne2 : m81_dot3 u2 u2 ≠ 0 := by
      rw [hu2]; exact ne_of_gt (div_pos hc.2.2.2.2.2.2.2.1 hc.1)
    have hw1_dark : m81_dot3 m81_g_pyth w1 = 0 := by
      have hg_init_unit : m81_dot3 (⟨0, 0, 1⟩ : m81_Vec3 F) ⟨0, 0, 1⟩ = 1 :=
        (m81_basis3_dots (F := F)).2.2.1
      have hv_dark : m81_dot3 (⟨0, 0, 1⟩ : m81_Vec3 F) ⟨v1, v2, 0⟩ = 0 := by
        unfold m81_dot3; dsimp; rw [zero_mul, zero_mul, mul_zero, add_zero, add_zero]
      have h_tr := m81_transport_step_preserves_dark_subspace hg_init_unit m81_g_pyth_unit hv_dark
      unfold m81_transport_step at h_tr
      rw [h1] at h_tr
      exact h_tr
    let s2 : F := (m81_n5 / m81_n9) * (v2 - ((4 : F) / m81_n5) * s1)
    have hs2 : s2 * m81_dot3 u2 u2 = (2 : F) * m81_dot3 u2 w1 := by
      rw [hu2]
      have hd : m81_dot3 u2 w1 = v2 - ((4 : F) / m81_n5) * s1 := by
        dsimp only [u2]
        rw [m81_dot3_comm, m81_dot3_add_right, m81_dot3_comm w1 m81_g_pyth, hw1_dark, zero_add]
        unfold m81_dot3; dsimp [w1]
        rw [mul_zero, mul_one, mul_zero, zero_add, add_zero]
      rw [hd]
      dsimp only [s2]
      change ((m81_n5 / m81_n9) * (v2 - ((4 : F) / m81_n5) * s1)) * (((2 : F) * m81_n9) / m81_n5) = _
      rw [mul_assoc (m81_n5 / m81_n9) _ (((2 : F) * m81_n9) / m81_n5),
          mul_comm (v2 - ((4 : F) / m81_n5) * s1) (((2 : F) * m81_n9) / m81_n5),
          ← mul_assoc (m81_n5 / m81_n9) (((2 : F) * m81_n9) / m81_n5) _,
          m81_div_mul_div h9_ne h5_ne,
          mul_comm (2 : F) m81_n9, ← mul_assoc m81_n5 m81_n9 2,
          mul_comm m81_n5 m81_n9,
          mul_comm (m81_n9 * m81_n5) 2,
          mul_div_cancel_right (2 : F) (mul_ne_zero h9_ne h5_ne)]
    have hw1_y : v2 - ((4 : F) / m81_n5) * s1 =
        (m81_n9 / m81_n25) * v2 - (((3 : F) * 4) / m81_n25) * v1 := by
      dsimp only [s1]
      rw [mul_add ((4 : F) / m81_n5) _ _,
          ← mul_assoc ((4 : F) / m81_n5) ((3 : F) / m81_n5) v1,
          ← mul_assoc ((4 : F) / m81_n5) ((4 : F) / m81_n5) v2,
          m81_div_mul_div h5_ne h5_ne,
          m81_div_mul_div h5_ne h5_ne]
      change v2 - ((((4 : F) * 3) / m81_n25) * v1 + (((4 : F) * 4) / m81_n25) * v2) = _
      rw [mul_comm (4 : F) 3,
          sub_eq_add_neg, neg_add, add_comm (-((((3 : F) * 4) / m81_n25) * v1)) _,
          ← add_assoc v2 _ _, ← sub_eq_add_neg v2 _, ← sub_eq_add_neg _ _]
      apply congrArg (fun t => t - (((3 : F) * 4) / m81_n25) * v1)
      have h25_16 : m81_n25 - (4 : F) * 4 = m81_n9 := by
        rw [← hp.2.2.2.2.2.1, add_sub_cancel, hp.2.2.2.1]
      calc v2 - (((4 : F) * 4) / m81_n25) * v2
        _ = (m81_n25 / m81_n25) * v2 - (((4 : F) * 4) / m81_n25) * v2 := by
            rw [m81_div_self h25_ne, one_mul]
        _ = ((m81_n25 - (4 : F) * 4) / m81_n25) * v2 := by
            rw [← sub_mul, ← (m81_div_linear_ops m81_n25 ((4 : F) * 4) m81_n25).2.2.1]
        _ = (m81_n9 / m81_n25) * v2 := by rw [h25_16]
    rw [m81_householder3_of_scale u2 w1 s2 hne2 hs2]
    apply m81_vec3_ext
    · show (v1 - ((3 : F) / m81_n5) * s1) - s2 * ((3 : F) / m81_n5 + 0) =
           ((4 : F) / m81_n5) * v1 - ((3 : F) / m81_n5) * v2
      rw [add_zero]
      have hs2_mul35 : s2 * ((3 : F) / m81_n5) =
          ((3 : F) / m81_n9) * (v2 - ((4 : F) / m81_n5) * s1) := by
        dsimp only [s2]
        rw [mul_comm (_ * _) ((3 : F) / m81_n5),
            ← mul_assoc ((3 : F) / m81_n5) (m81_n5 / m81_n9) _,
            m81_div_mul_div h5_ne h9_ne,
            mul_comm m81_n5 m81_n9,
            ← m81_div_mul_div h9_ne h5_ne,
            m81_div_self h5_ne, mul_one]
      rw [hs2_mul35, hw1_y, mul_sub ((3 : F) / m81_n9) _ _,
          ← mul_assoc ((3 : F) / m81_n9) (m81_n9 / m81_n25) v2,
          ← mul_assoc ((3 : F) / m81_n9) (((3 : F) * 4) / m81_n25) v1]
      have hc1 : ((3 : F) / m81_n9) * (m81_n9 / m81_n25) = (3 : F) / m81_n25 := by
        rw [m81_div_mul_div h9_ne h25_ne, mul_comm m81_n9 m81_n25,
            ← m81_div_mul_div h25_ne h9_ne, m81_div_self h9_ne, mul_one]
      have hc2 : ((3 : F) / m81_n9) * (((3 : F) * 4) / m81_n25) = (4 : F) / m81_n25 := by
        rw [m81_div_mul_div h9_ne h25_ne, ← mul_assoc (3 : F) 3 4, hp.2.2.2.1,
            mul_comm m81_n9 4, mul_comm m81_n9 m81_n25,
            ← m81_div_mul_div h25_ne h9_ne, m81_div_self h9_ne, mul_one]
      rw [hc1, hc2]
      dsimp only [s1]
      rw [mul_add ((3 : F) / m81_n5) _ _,
          ← mul_assoc ((3 : F) / m81_n5) ((3 : F) / m81_n5) v1,
          ← mul_assoc ((3 : F) / m81_n5) ((4 : F) / m81_n5) v2,
          m81_div_mul_div h5_ne h5_ne,
          m81_div_mul_div h5_ne h5_ne]
      change (v1 - ((((3 : F) * 3) / m81_n25) * v1 + (((3 : F) * 4) / m81_n25) * v2)) -
               (((3 : F) / m81_n25) * v2 - ((4 : F) / m81_n25) * v1) =
             ((4 : F) / m81_n5) * v1 - ((3 : F) / m81_n5) * v2
      apply eq_of_mul_right_cancel h25_ne
      rw [sub_mul, sub_mul, add_mul, sub_mul, sub_mul]
      have h_d25 : ∀ a x : F, ((a / m81_n25) * x) * m81_n25 = a * x := by
        intro a x
        rw [mul_comm (a / m81_n25) x, mul_assoc x (a / m81_n25) m81_n25,
            div_mul_cancel a h25_ne, mul_comm]
      have h_d5 : ∀ a x : F, ((a / m81_n5) * x) * m81_n25 = (a * m81_n5) * x := by
        intro a x
        change ((a / m81_n5) * x) * (m81_n5 * m81_n5) = (a * m81_n5) * x
        calc ((a / m81_n5) * x) * (m81_n5 * m81_n5)
          _ = (x * ((a / m81_n5) * m81_n5)) * m81_n5 := by
              rw [mul_comm (a / m81_n5) x,
                  ← mul_assoc (x * (a / m81_n5)) m81_n5 m81_n5,
                  mul_assoc x (a / m81_n5) m81_n5]
          _ = (x * a) * m81_n5 := by rw [div_mul_cancel a h5_ne]
          _ = (a * m81_n5) * x := by
              rw [mul_comm x a, mul_assoc a x m81_n5, mul_comm x m81_n5, ← mul_assoc]
      rw [h_d25 ((3 : F) * 3) v1, h_d25 ((3 : F) * 4) v2,
          h_d25 (3 : F) v2, h_d25 (4 : F) v1,
          h_d5 (4 : F) v1, h_d5 (3 : F) v2, mul_comm v1 m81_n25]
      have h45_20 : (4 : F) * m81_n5 = (m81_n25 - (3 : F) * 3) + 4 := by
        rw [← hp.2.2.2.2.2.1, add_comm ((3 : F) * 3) ((4 : F) * 4), add_sub_cancel]
        unfold m81_n5; rw [mul_add, mul_one]
      have h35_15 : (3 : F) * m81_n5 = (3 : F) * 4 + 3 := by
        unfold m81_n5; rw [mul_add, mul_one]
      rw [h45_20, h35_15, add_mul, sub_mul, add_mul,
          sub_eq_add_neg (m81_n25 * v1 - ((3 : F) * 3 * v1 + (3 : F) * 4 * v2)) _,
          neg_sub,
          sub_eq_add_neg (m81_n25 * v1) ((3 : F) * 3 * v1 + (3 : F) * 4 * v2),
          neg_add,
          sub_eq_add_neg ((4 : F) * v1) ((3 : F) * v2),
          add_add_add_comm (m81_n25 * v1) (-((3 : F) * 3 * v1) + -((3 : F) * 4 * v2))
            ((4 : F) * v1) (-((3 : F) * v2)),
          add_assoc (-((3 : F) * 3 * v1)) (-((3 : F) * 4 * v2)) (-((3 : F) * v2)),
          ← neg_add ((3 : F) * 4 * v2) ((3 : F) * v2),
          ← add_assoc (m81_n25 * v1 + (4 : F) * v1) (-((3 : F) * 3 * v1)) _,
          add_assoc (m81_n25 * v1) ((4 : F) * v1) (-((3 : F) * 3 * v1)),
          add_comm ((4 : F) * v1) (-((3 : F) * 3 * v1)),
          ← add_assoc (m81_n25 * v1) (-((3 : F) * 3 * v1)) ((4 : F) * v1),
          ← sub_eq_add_neg (m81_n25 * v1) ((3 : F) * 3 * v1),
          ← sub_eq_add_neg]
    · show (v2 - ((4 : F) / m81_n5) * s1) - s2 * ((4 : F) / m81_n5 + 1) = 0
      rw [h45_1]
      dsimp only [s2]
      rw [mul_comm (m81_n5 / m81_n9) _, mul_assoc _ (m81_n5 / m81_n9) (m81_n9 / m81_n5),
          m81_div_mul_div h9_ne h5_ne, mul_comm m81_n5 m81_n9,
          m81_div_self (mul_ne_zero h9_ne h5_ne), mul_one, sub_self]
    · show -s1 - s2 * (0 + 0) = -s1
      rw [add_zero, mul_zero, sub_zero]
  let w2 : m81_Vec3 F := ⟨((4 : F) / m81_n5) * v1 - ((3 : F) / m81_n5) * v2, 0, -s1⟩
  have h3 : m81_householder3 (m81_add3 (⟨0, 1, 0⟩ : m81_Vec3 F) ⟨0, 0, 1⟩) w2 =
      ⟨((4 : F) / m81_n5) * v1 - ((3 : F) / m81_n5) * v2, s1, 0⟩ := by
    let u3 : m81_Vec3 F := m81_add3 ⟨0, 1, 0⟩ ⟨0, 0, 1⟩
    have hu3 : m81_dot3 u3 u3 = 2 := by
      dsimp only [u3]; unfold m81_dot3 m81_add3; dsimp
      rw [add_zero, add_zero, zero_add, zero_mul, mul_one, zero_add]; rfl
    have hne3 : m81_dot3 u3 u3 ≠ 0 := by rw [hu3]; exact two_ne_zero
    have hs3 : (-s1) * m81_dot3 u3 u3 = (2 : F) * m81_dot3 u3 w2 := by
      rw [hu3, mul_comm (-s1) 2]
      have hd : m81_dot3 u3 w2 = -s1 := by
        dsimp only [u3, w2]; unfold m81_dot3 m81_add3; dsimp
        rw [add_zero, add_zero, zero_add, zero_mul, mul_zero, one_mul, add_zero, zero_add]
      rw [hd]
    rw [m81_householder3_of_scale u3 w2 (-s1) hne3 hs3]
    apply m81_vec3_ext
    · show ((4 : F) / m81_n5) * v1 - ((3 : F) / m81_n5) * v2 - (-s1) * (0 + 0) = _
      rw [add_zero, mul_zero, sub_zero]
    · show (0 : F) - (-s1) * (1 + 0) = s1
      rw [add_zero, mul_one, sub_eq_add_neg, zero_add, neg_neg]
    · show -s1 - (-s1) * (0 + 1) = 0
      rw [zero_add, mul_one, sub_self]
  show m81_householder3 (m81_add3 ⟨0, 1, 0⟩ ⟨0, 0, 1⟩)
         (m81_householder3 (m81_add3 m81_g_pyth ⟨0, 1, 0⟩)
           (m81_householder3 (m81_add3 ⟨0, 0, 1⟩ m81_g_pyth) ⟨v1, v2, 0⟩)) = _
  rw [h1, h2, h3]

/-- **Theorem 81.5 (`invented_m81_rational_pythagorean_so2_continuous_berry_angle_holonomy`)**:
    Using rational unit coupling vectors `(3/5, 4/5, 0)`, `(0, 1, 0)`, `(1, 0, 0)`, and `(0, 0, 1)`,
    closed spherical-triangle tripod loops rotate the `(v_1, v_2, 0)` dark-capacitor state by exact
    non-trivial continuous rational `SO(2, F)` Berry angles:
    1. `m81_loop_pyth_3_4_5` realizes `m81_mat_berry_5 = [[3/5, -4/5], [4/5, 3/5]]` (`det = +1`, `(3/5)^2 + (4/5)^2 = 1`),
    2. Double traversal of `m81_loop_pyth_comp` (`[(3/5, 4/5, 0), (0, 1, 0), (0, 0, 1), (3/5, 4/5, 0), (0, 1, 0)]`,
       using ONLY `(3/5, 4/5, 0)`, `(0, 1, 0)`, `(0, 0, 1)`) realizes `m81_mat_berry_25 = [[7/25, -24/25], [24/25, 7/25]]`
       with **`det = +1`** and **`sq (7/25) + sq (24/25) = 625/625 = 1`**! -/
theorem invented_m81_rational_pythagorean_so2_continuous_berry_angle_holonomy
    (v1 v2 : F) :
    let loop_25 := m81_loop_pyth_comp ++ (m81_g_init :: m81_loop_pyth_comp)
    m81_dot3 (m81_g_pyth : m81_Vec3 F) m81_g_pyth = 1 ∧
    m81_closed_loop_holonomy m81_g_init m81_loop_pyth_3_4_5 ⟨v1, v2, 0⟩ =
      ⟨(m81_mat2_vec m81_mat_berry_5 ⟨v1, v2⟩).x1,
       (m81_mat2_vec m81_mat_berry_5 ⟨v1, v2⟩).x2,
       0⟩ ∧
    m81_mat2_det (m81_mat_berry_5 : m81_Mat2 F) = 1 ∧
    m81_closed_loop_holonomy m81_g_init loop_25 ⟨v1, v2, 0⟩ =
      ⟨(m81_mat2_vec m81_mat_berry_25 ⟨v1, v2⟩).x1,
       (m81_mat2_vec m81_mat_berry_25 ⟨v1, v2⟩).x2,
       0⟩ ∧
    m81_mat2_det (m81_mat_berry_25 : m81_Mat2 F) = 1 ∧
    sq ((m81_n7 : F) / m81_n25) + sq ((m81_n24 : F) / m81_n25) = (m81_n625 : F) / m81_n625 ∧
    (m81_n625 : F) / m81_n625 = 1 := by
  dsimp only
  have hc := m81_const_pos_and_ne_zero (F := F)
  have hp := m81_pyth_small_identities (F := F)
  have h5_ne : (m81_n5 : F) ≠ 0 := hc.2.1
  have h25_ne : (m81_n25 : F) ≠ 0 := hc.2.2.2.2.2.2.2.2.2.2.1
  have h625_ne : (m81_n625 : F) ≠ 0 := hc.2.2.2.2.2.2.2.2.2.2.2.2
  have h_b5_vec :
      m81_closed_loop_holonomy m81_g_init m81_loop_pyth_3_4_5 ⟨v1, v2, 0⟩ =
        ⟨(m81_mat2_vec m81_mat_berry_5 ⟨v1, v2⟩).x1,
         (m81_mat2_vec m81_mat_berry_5 ⟨v1, v2⟩).x2,
         0⟩ := by
    rw [m81_eval_loop_pyth_3_4_5]
    unfold m81_mat2_vec m81_mat_berry_5; dsimp
    apply m81_vec3_ext
    · rw [neg_mul, ← sub_eq_add_neg]
    · rfl
    · rfl
  have h_det5 : m81_mat2_det (m81_mat_berry_5 : m81_Mat2 F) = 1 := by
    unfold m81_mat2_det m81_mat_berry_5; dsimp
    rw [neg_mul, sub_eq_add_neg, neg_neg,
        m81_div_mul_div h5_ne h5_ne,
        m81_div_mul_div h5_ne h5_ne]
    change ((3 : F) * 3) / m81_n25 + ((4 : F) * 4) / m81_n25 = 1
    rw [← (m81_div_linear_ops ((3 : F) * 3) ((4 : F) * 4) m81_n25).2.1,
        hp.2.2.2.2.2.1, m81_div_self h25_ne]
  have h_b25_all : ∀ a b : F,
      m81_closed_loop_holonomy m81_g_init
        (m81_loop_pyth_comp ++ (m81_g_init :: m81_loop_pyth_comp)) ⟨a, b, 0⟩ =
        ⟨(m81_mat2_vec m81_mat_berry_25 ⟨a, b⟩).x1,
         (m81_mat2_vec m81_mat_berry_25 ⟨a, b⟩).x2,
         0⟩ := by
    intro a b
    rw [(invented_m81_pancharatnam_geodesic_discrete_cycle_composition
          (1 : F) m81_g_init m81_loop_pyth_comp m81_loop_pyth_comp [] ⟨a, b, 0⟩ m81_zero3).1,
        m81_eval_loop_pyth_comp a b,
        m81_eval_loop_pyth_comp (((4 : F) / m81_n5) * a - ((3 : F) / m81_n5) * b)
                                (((3 : F) / m81_n5) * a + ((4 : F) / m81_n5) * b)]
    unfold m81_mat2_vec m81_mat_berry_25; dsimp
    apply m81_vec3_ext
    · show ((4 : F) / m81_n5) * (((4 : F) / m81_n5) * a - ((3 : F) / m81_n5) * b) -
             ((3 : F) / m81_n5) * (((3 : F) / m81_n5) * a + ((4 : F) / m81_n5) * b) =
           (m81_n7 / m81_n25) * a + (-(m81_n24 / m81_n25)) * b
      rw [mul_sub, mul_add,
          ← mul_assoc ((4 : F) / m81_n5) ((4 : F) / m81_n5) a,
          ← mul_assoc ((4 : F) / m81_n5) ((3 : F) / m81_n5) b,
          ← mul_assoc ((3 : F) / m81_n5) ((3 : F) / m81_n5) a,
          ← mul_assoc ((3 : F) / m81_n5) ((4 : F) / m81_n5) b,
          m81_div_mul_div h5_ne h5_ne,
          m81_div_mul_div h5_ne h5_ne,
          m81_div_mul_div h5_ne h5_ne,
          m81_div_mul_div h5_ne h5_ne]
      change ((((4 : F) * 4) / m81_n25) * a - (((4 : F) * 3) / m81_n25) * b) -
               ((((3 : F) * 3) / m81_n25) * a + (((3 : F) * 4) / m81_n25) * b) = _
      rw [mul_comm (4 : F) 3,
          sub_eq_add_neg ((((4 : F) * 4) / m81_n25) * a - (((3 : F) * 4) / m81_n25) * b) _,
          neg_add,
          sub_eq_add_neg ((((4 : F) * 4) / m81_n25) * a) ((((3 : F) * 4) / m81_n25) * b),
          add_add_add_comm,
          ← sub_eq_add_neg ((((4 : F) * 4) / m81_n25) * a) ((((3 : F) * 3) / m81_n25) * a),
          ← sub_mul, ← (m81_div_linear_ops ((4 : F) * 4) ((3 : F) * 3) m81_n25).2.2.1,
          hp.2.2.2.2.2.2,
          ← neg_add ((((3 : F) * 4) / m81_n25) * b) ((((3 : F) * 4) / m81_n25) * b),
          ← add_mul, ← (m81_div_linear_ops ((3 : F) * 4) ((3 : F) * 4) m81_n25).2.1,
          ← m81_two_mul ((3 : F) * 4), neg_mul]
      rfl
    · show ((3 : F) / m81_n5) * (((4 : F) / m81_n5) * a - ((3 : F) / m81_n5) * b) +
             ((4 : F) / m81_n5) * (((3 : F) / m81_n5) * a + ((4 : F) / m81_n5) * b) =
           (m81_n24 / m81_n25) * a + (m81_n7 / m81_n25) * b
      rw [mul_sub, mul_add,
          ← mul_assoc ((3 : F) / m81_n5) ((4 : F) / m81_n5) a,
          ← mul_assoc ((3 : F) / m81_n5) ((3 : F) / m81_n5) b,
          ← mul_assoc ((4 : F) / m81_n5) ((3 : F) / m81_n5) a,
          ← mul_assoc ((4 : F) / m81_n5) ((4 : F) / m81_n5) b,
          m81_div_mul_div h5_ne h5_ne,
          m81_div_mul_div h5_ne h5_ne,
          m81_div_mul_div h5_ne h5_ne,
          m81_div_mul_div h5_ne h5_ne]
      change ((((3 : F) * 4) / m81_n25) * a - (((3 : F) * 3) / m81_n25) * b) +
               ((((4 : F) * 3) / m81_n25) * a + (((4 : F) * 4) / m81_n25) * b) = _
      rw [mul_comm (4 : F) 3,
          sub_eq_add_neg ((((3 : F) * 4) / m81_n25) * a) ((((3 : F) * 3) / m81_n25) * b),
          add_add_add_comm,
          ← add_mul, ← (m81_div_linear_ops ((3 : F) * 4) ((3 : F) * 4) m81_n25).2.1,
          ← m81_two_mul ((3 : F) * 4),
          add_comm (-((((3 : F) * 3) / m81_n25) * b)) ((((4 : F) * 4) / m81_n25) * b),
          ← sub_eq_add_neg, ← sub_mul,
          ← (m81_div_linear_ops ((4 : F) * 4) ((3 : F) * 3) m81_n25).2.2.1,
          hp.2.2.2.2.2.2]
      rfl
    · rfl
  have h_norm_b25 : sq ((m81_n7 : F) / m81_n25) + sq ((m81_n24 : F) / m81_n25) = 1 := by
    let loop_25 : List (m81_Vec3 F) := m81_loop_pyth_comp ++ (m81_g_init :: m81_loop_pyth_comp)
    have h_orth := m81_transport_from_orth (loop_25 ++ [m81_g_init]) m81_g_init m81_e1_3 m81_e1_3
    change m81_dot3 (m81_closed_loop_holonomy m81_g_init loop_25 ⟨1, 0, 0⟩)
                    (m81_closed_loop_holonomy m81_g_init loop_25 ⟨1, 0, 0⟩) =
           m81_dot3 m81_e1_3 m81_e1_3 at h_orth
    rw [h_b25_all 1 0, (m81_basis3_dots (F := F)).1] at h_orth
    unfold m81_mat2_vec m81_mat_berry_25 m81_dot3 at h_orth; dsimp at h_orth
    rw [mul_one, mul_zero, add_zero, mul_one, mul_zero, add_zero, mul_zero, add_zero] at h_orth
    exact h_orth
  have h_det25 : m81_mat2_det (m81_mat_berry_25 : m81_Mat2 F) = 1 := by
    unfold m81_mat2_det m81_mat_berry_25; dsimp
    rw [neg_mul, sub_eq_add_neg, neg_neg]
    exact h_norm_b25
  have h_625_div : (m81_n625 : F) / m81_n625 = 1 := m81_div_self h625_ne
  exact ⟨m81_g_pyth_unit, h_b5_vec, h_det5, h_b25_all v1 v2, h_det25,
         h_norm_b25.trans h_625_div.symm, h_625_div⟩

/-! ### Part 7: Clock-Jitter Speed Invariance & Amplitude-Droop Immunity -/

/-- Scale invariance of a Householder reflection axis: `R_{λ • u}(v) = R_u(v)` for every `λ ≠ 0`. -/
theorem m81_householder3_scale_invariant {lam : F} (hlam : lam ≠ 0) (u v : m81_Vec3 F) :
    m81_householder3 (m81_smul3 lam u) v = m81_householder3 u v := by
  cases OrderedField.lt_trichotomy (0 : F) (m81_dot3 u u) with
  | inl hpos =>
    have huu_ne : m81_dot3 u u ≠ 0 := ne_of_gt hpos
    have hlam_sq_ne : sq lam ≠ 0 := ne_of_gt (sq_pos_of_ne_zero hlam)
    have h_uu_lam : m81_dot3 (m81_smul3 lam u) (m81_smul3 lam u) = sq lam * m81_dot3 u u := by
      rw [(m81_dot3_smul_and_neg lam u (m81_smul3 lam u)).2.1,
          (m81_dot3_smul_and_neg lam u u).1, ← mul_assoc]; rfl
    have hne_lam : m81_dot3 (m81_smul3 lam u) (m81_smul3 lam u) ≠ 0 := by
      rw [h_uu_lam]; exact mul_ne_zero hlam_sq_ne huu_ne
    let q : F := ((2 : F) * m81_dot3 u v) / m81_dot3 u u
    let s : F := q / lam
    have hs : s * m81_dot3 (m81_smul3 lam u) (m81_smul3 lam u) =
        (2 : F) * m81_dot3 (m81_smul3 lam u) v := by
      rw [h_uu_lam, (m81_dot3_smul_and_neg lam u v).2.1]
      dsimp only [s, q]; unfold sq
      calc ((((2 : F) * m81_dot3 u v) / m81_dot3 u u) / lam) * ((lam * lam) * m81_dot3 u u)
        _ = ((((((2 : F) * m81_dot3 u v) / m81_dot3 u u) / lam) * lam) * lam) * m81_dot3 u u := by
            rw [← mul_assoc _ (lam * lam) (m81_dot3 u u), ← mul_assoc _ lam lam]
        _ = ((((2 : F) * m81_dot3 u v) / m81_dot3 u u) * m81_dot3 u u) * lam := by
            rw [div_mul_cancel _ hlam, mul_assoc, mul_comm lam (m81_dot3 u u), ← mul_assoc]
        _ = ((2 : F) * m81_dot3 u v) * lam := by rw [div_mul_cancel _ huu_ne]
        _ = (2 : F) * (lam * m81_dot3 u v) := by
            rw [mul_assoc (2 : F) _ lam, mul_comm (m81_dot3 u v) lam]
    rw [m81_householder3_of_scale (m81_smul3 lam u) v s hne_lam hs]
    unfold m81_householder3
    apply m81_vec3_ext
    · show v.x1 - s * (lam * u.x1) = v.x1 - q * u.x1
      dsimp only [s]; rw [← mul_assoc (q / lam) lam u.x1, div_mul_cancel _ hlam]
    · show v.x2 - s * (lam * u.x2) = v.x2 - q * u.x2
      dsimp only [s]; rw [← mul_assoc (q / lam) lam u.x2, div_mul_cancel _ hlam]
    · show v.x3 - s * (lam * u.x3) = v.x3 - q * u.x3
      dsimp only [s]; rw [← mul_assoc (q / lam) lam u.x3, div_mul_cancel _ hlam]
  | inr hrest =>
    cases hrest with
    | inl heq0 =>
      have hu0 : u = m81_zero3 := (m81_dot3_self_eq_zero_iff u).mp heq0.symm
      have hlu0 : m81_smul3 lam m81_zero3 = m81_zero3 :=
        m81_vec3_ext (mul_zero lam) (mul_zero lam) (mul_zero lam)
      rw [hu0, hlu0]
    | inr hneg =>
      exact False.elim (hyst_not_lt_iff_le.mpr (m81_dot3_self_nonneg u) hneg)

/-- Coupled dynamical-plus-geometric step over step duration `dt_k` and unnormalized coupling pair
    `(g_raw, norm_g) → (g'_raw, norm_g')`. -/
def m81_timed_scaled_step (C_0 L_hub dt_k : F)
    (g_raw : m81_Vec3 F) (norm_g : F) (g'_raw : m81_Vec3 F) (norm_g' : F)
    (v : m81_Vec3 F) : m81_Vec3 F :=
  let hat_g := m81_smul3 ((1 : F) / norm_g) g_raw
  let hat_g' := m81_smul3 ((1 : F) / norm_g') g'_raw
  let i_step := m81_hub_current_step L_hub dt_k hat_g v
  let v_dyn := m81_cap_dynamical_step C_0 dt_k i_step hat_g v
  m81_transport_step hat_g hat_g' v_dyn

/-- **Theorem 81.6 (`invented_m81_speed_invariance_jitter_immunity_of_geometric_holonomy`)**:
    On every dark-subspace state (`m81_dot3 hat_g v = 0`), the coupled dynamical-plus-geometric
    evolution `m81_timed_scaled_step` depends **ONLY on the normalized coupling directions `g / ||g||`**
    and is **100% invariant** under:
    1. Arbitrary clock-speed / timing-jitter rescaling `dt_k → alpha_k * dt_k`,
    2. Arbitrary non-zero coupling-amplitude droop/rescaling `(g, ||g||) → (lambda_k • g, lambda_k * ||g||)`
       (`lambda_k ≠ 0`), AND
    3. Direct axis rescaling `R_{lambda_k • u}(v) = R_u(v)`! -/
theorem invented_m81_speed_invariance_jitter_immunity_of_geometric_holonomy
    (C_0 L_hub dt_k alpha_k lam1 lam2 norm1 norm2 : F)
    (g1 g2 u v : m81_Vec3 F)
    (hn1 : norm1 ≠ 0) (hn2 : norm2 ≠ 0)
    (hlam1 : lam1 ≠ 0) (hlam2 : lam2 ≠ 0)
    (hdark : m81_dot3 (m81_smul3 ((1 : F) / norm1) g1) v = 0) :
    m81_timed_scaled_step C_0 L_hub (alpha_k * dt_k)
      (m81_smul3 lam1 g1) (lam1 * norm1)
      (m81_smul3 lam2 g2) (lam2 * norm2) v =
    m81_timed_scaled_step C_0 L_hub dt_k g1 norm1 g2 norm2 v ∧
    m81_timed_scaled_step C_0 L_hub dt_k g1 norm1 g2 norm2 v =
      m81_transport_step (m81_smul3 ((1 : F) / norm1) g1)
                         (m81_smul3 ((1 : F) / norm2) g2) v ∧
    m81_householder3 (m81_smul3 lam1 u) v = m81_householder3 u v := by
  have h_norm_scale : ∀ (lam norm : F) (hl : lam ≠ 0) (hn : norm ≠ 0) (g : m81_Vec3 F),
      m81_smul3 ((1 : F) / (lam * norm)) (m81_smul3 lam g) = m81_smul3 ((1 : F) / norm) g := by
    intro lam norm hl hn g
    have h_coeff : ((1 : F) / (lam * norm)) * lam = (1 : F) / norm := by
      apply eq_of_mul_right_cancel hn
      rw [div_mul_cancel _ hn, mul_assoc ((1 : F) / (lam * norm)) lam norm,
          div_mul_cancel _ (mul_ne_zero hl hn)]
    apply m81_vec3_ext
    · show ((1 : F) / (lam * norm)) * (lam * g.x1) = ((1 : F) / norm) * g.x1
      rw [← mul_assoc, h_coeff]
    · show ((1 : F) / (lam * norm)) * (lam * g.x2) = ((1 : F) / norm) * g.x2
      rw [← mul_assoc, h_coeff]
    · show ((1 : F) / (lam * norm)) * (lam * g.x3) = ((1 : F) / norm) * g.x3
      rw [← mul_assoc, h_coeff]
  have h_eval_base : ∀ (dt : F),
      m81_timed_scaled_step C_0 L_hub dt g1 norm1 g2 norm2 v =
        m81_transport_step (m81_smul3 ((1 : F) / norm1) g1)
                           (m81_smul3 ((1 : F) / norm2) g2) v := by
    intro dt
    unfold m81_timed_scaled_step m81_hub_current_step m81_hub_voltage m81_cap_dynamical_step
    dsimp only
    rw [hdark, (m81_div_linear_ops 0 0 L_hub).1, mul_zero, mul_zero,
        (m81_div_linear_ops 0 0 C_0).1,
        (m81_vec3_basic_ops (m81_smul3 ((1 : F) / norm1) g1) m81_zero3 0).2.1,
        (m81_vec3_basic_ops v m81_zero3 0).1]
  have h_scaled :
      m81_timed_scaled_step C_0 L_hub (alpha_k * dt_k)
        (m81_smul3 lam1 g1) (lam1 * norm1)
        (m81_smul3 lam2 g2) (lam2 * norm2) v =
      m81_transport_step (m81_smul3 ((1 : F) / norm1) g1)
                         (m81_smul3 ((1 : F) / norm2) g2) v := by
    unfold m81_timed_scaled_step
    dsimp only
    rw [h_norm_scale lam1 norm1 hlam1 hn1 g1,
        h_norm_scale lam2 norm2 hlam2 hn2 g2]
    exact h_eval_base (alpha_k * dt_k)
  exact ⟨h_scaled.trans (h_eval_base dt_k).symm,
         h_eval_base dt_k,
         m81_householder3_scale_invariant hlam1 u v⟩

/-! ### Part 8: `4`-Capacitor Tetrapod Universal Holonomic Gates (`Pauli-Z`, `Pauli-X`, & Pythagorean `Hadamard`) -/

/-- `4D` capacitor voltage / turns-ratio vector `(x_1, x_2, x_3, x_4)` (`3`-pod dark `(x_1, x_2, x_3, 0)` + bright node `x_4`). -/
structure m81_Vec4 (F : Type u) where
  x1 : F
  x2 : F
  x3 : F
  x4 : F

def m81_add4 (u v : m81_Vec4 F) : m81_Vec4 F :=
  ⟨u.x1 + v.x1, u.x2 + v.x2, u.x3 + v.x3, u.x4 + v.x4⟩

def m81_sub4 (u v : m81_Vec4 F) : m81_Vec4 F :=
  ⟨u.x1 - v.x1, u.x2 - v.x2, u.x3 - v.x3, u.x4 - v.x4⟩

def m81_smul4 (c : F) (u : m81_Vec4 F) : m81_Vec4 F :=
  ⟨c * u.x1, c * u.x2, c * u.x3, c * u.x4⟩

def m81_dot4 (u v : m81_Vec4 F) : F :=
  ((u.x1 * v.x1 + u.x2 * v.x2) + u.x3 * v.x3) + u.x4 * v.x4

def m81_householder4 (u v : m81_Vec4 F) : m81_Vec4 F :=
  m81_sub4 v (m81_smul4 (((2 : F) * m81_dot4 u v) / m81_dot4 u u) u)

def m81_transport_step4 (g g' : m81_Vec4 F) (v : m81_Vec4 F) : m81_Vec4 F :=
  m81_householder4 (m81_add4 g g') v

def m81_transport_from4 : m81_Vec4 F → List (m81_Vec4 F) → m81_Vec4 F → m81_Vec4 F
  | _, [], v => v
  | g, g' :: rest, v => m81_transport_from4 g' rest (m81_transport_step4 g g' v)

def m81_closed_loop_holonomy4 (g_base : m81_Vec4 F) (waypoints : List (m81_Vec4 F))
    (v : m81_Vec4 F) : m81_Vec4 F :=
  m81_transport_from4 g_base (waypoints ++ [g_base]) v

def m81_g_init4 : m81_Vec4 F := ⟨0, 0, 0, 1⟩

omit [OrderedField F] in
theorem m81_vec4_ext {u v : m81_Vec4 F}
    (h1 : u.x1 = v.x1) (h2 : u.x2 = v.x2) (h3 : u.x3 = v.x3) (h4 : u.x4 = v.x4) : u = v := by
  cases u; cases v; dsimp at h1 h2 h3 h4; rw [h1, h2, h3, h4]

/-- Embeddings of `3`-pod couplings & states into active `3`-pod sub-tripods of the `4`-pod tetrapod. -/
def m81_embed_124 (g : m81_Vec3 F) : m81_Vec4 F := ⟨g.x1, g.x2, 0, g.x3⟩
def m81_embed_134 (g : m81_Vec3 F) : m81_Vec4 F := ⟨g.x1, 0, g.x2, g.x3⟩
def m81_embed_234 (g : m81_Vec3 F) : m81_Vec4 F := ⟨0, g.x1, g.x2, g.x3⟩

def m81_vec4_from_124 (c : F) (w : m81_Vec3 F) : m81_Vec4 F := ⟨w.x1, w.x2, c, w.x3⟩
def m81_vec4_from_134 (b : F) (w : m81_Vec3 F) : m81_Vec4 F := ⟨w.x1, b, w.x2, w.x3⟩
def m81_vec4_from_234 (a : F) (w : m81_Vec3 F) : m81_Vec4 F := ⟨a, w.x1, w.x2, w.x3⟩

def m81_tetrapod_octant_23 : List (m81_Vec4 F) := [⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩]
def m81_tetrapod_octant_13 : List (m81_Vec4 F) := [⟨1, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩]
def m81_tetrapod_octant_12 : List (m81_Vec4 F) := [⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩]
def m81_tetrapod_pyth_12 : List (m81_Vec4 F) :=
  [⟨1, 0, 0, 0⟩, ⟨(3 : F) / m81_n5, (4 : F) / m81_n5, 0, 0⟩]

def m81_tetrapod_loop_Z : List (m81_Vec4 F) :=
  m81_tetrapod_octant_23 ++ (m81_g_init4 :: m81_tetrapod_octant_23)

def m81_tetrapod_loop_X : List (m81_Vec4 F) :=
  m81_tetrapod_octant_12 ++
    (m81_g_init4 :: (m81_tetrapod_octant_13 ++ (m81_g_init4 :: m81_tetrapod_octant_13)))

def m81_tetrapod_loop_H_pyth : List (m81_Vec4 F) :=
  m81_tetrapod_loop_Z ++ (m81_g_init4 :: m81_tetrapod_pyth_12)

theorem m81_closed_loop_holonomy4_comp (g_base : m81_Vec4 F)
    (W1 W2 : List (m81_Vec4 F)) (v : m81_Vec4 F) :
    m81_closed_loop_holonomy4 g_base (W1 ++ (g_base :: W2)) v =
      m81_closed_loop_holonomy4 g_base W2 (m81_closed_loop_holonomy4 g_base W1 v) := by
  have h_app : ∀ (xs : List (m81_Vec4 F)) (g g_mid : m81_Vec4 F)
      (ys : List (m81_Vec4 F)) (u : m81_Vec4 F),
      m81_transport_from4 g ((xs ++ [g_mid]) ++ ys) u =
        m81_transport_from4 g_mid ys (m81_transport_from4 g (xs ++ [g_mid]) u) := by
    intro xs
    induction xs with
    | nil => intro _ _ _ _; rfl
    | cons x rest ih =>
      intro g g_mid ys u
      exact ih x g_mid ys (m81_transport_step4 g x u)
  unfold m81_closed_loop_holonomy4
  have h_list : (W1 ++ (g_base :: W2)) ++ [g_base] = (W1 ++ [g_base]) ++ (W2 ++ [g_base]) := by
    induction W1 with
    | nil => rfl
    | cons a rest ih =>
      show a :: ((rest ++ (g_base :: W2)) ++ [g_base]) =
           a :: ((rest ++ [g_base]) ++ (W2 ++ [g_base]))
      rw [ih]
  rw [h_list]
  exact h_app W1 g_base g_base (W2 ++ [g_base]) v

theorem m81_tetrapod_subtripod_embeddings (g g' w : m81_Vec3 F) (a : F) :
    m81_transport_step4 (m81_embed_124 g) (m81_embed_124 g') (m81_vec4_from_124 a w) =
      m81_vec4_from_124 a (m81_transport_step g g' w) ∧
    m81_transport_step4 (m81_embed_134 g) (m81_embed_134 g') (m81_vec4_from_134 a w) =
      m81_vec4_from_134 a (m81_transport_step g g' w) ∧
    m81_transport_step4 (m81_embed_234 g) (m81_embed_234 g') (m81_vec4_from_234 a w) =
      m81_vec4_from_234 a (m81_transport_step g g' w) := by
  have hd124_uv : m81_dot4 (m81_add4 (m81_embed_124 g) (m81_embed_124 g')) (m81_vec4_from_124 a w) =
      m81_dot3 (m81_add3 g g') w := by
    unfold m81_dot4 m81_add4 m81_embed_124 m81_vec4_from_124 m81_dot3 m81_add3; dsimp
    rw [add_zero, zero_mul, add_zero]
  have hd124_uu : m81_dot4 (m81_add4 (m81_embed_124 g) (m81_embed_124 g'))
                           (m81_add4 (m81_embed_124 g) (m81_embed_124 g')) =
      m81_dot3 (m81_add3 g g') (m81_add3 g g') := by
    unfold m81_dot4 m81_add4 m81_embed_124 m81_dot3 m81_add3; dsimp
    rw [add_zero, zero_mul, add_zero]
  have hd134_uv : m81_dot4 (m81_add4 (m81_embed_134 g) (m81_embed_134 g')) (m81_vec4_from_134 a w) =
      m81_dot3 (m81_add3 g g') w := by
    unfold m81_dot4 m81_add4 m81_embed_134 m81_vec4_from_134 m81_dot3 m81_add3; dsimp
    rw [add_zero, zero_mul, add_zero]
  have hd134_uu : m81_dot4 (m81_add4 (m81_embed_134 g) (m81_embed_134 g'))
                           (m81_add4 (m81_embed_134 g) (m81_embed_134 g')) =
      m81_dot3 (m81_add3 g g') (m81_add3 g g') := by
    unfold m81_dot4 m81_add4 m81_embed_134 m81_dot3 m81_add3; dsimp
    rw [add_zero, zero_mul, add_zero]
  have hd234_uv : m81_dot4 (m81_add4 (m81_embed_234 g) (m81_embed_234 g')) (m81_vec4_from_234 a w) =
      m81_dot3 (m81_add3 g g') w := by
    unfold m81_dot4 m81_add4 m81_embed_234 m81_vec4_from_234 m81_dot3 m81_add3; dsimp
    rw [add_zero, zero_mul, zero_add]
  have hd234_uu : m81_dot4 (m81_add4 (m81_embed_234 g) (m81_embed_234 g'))
                           (m81_add4 (m81_embed_234 g) (m81_embed_234 g')) =
      m81_dot3 (m81_add3 g g') (m81_add3 g g') := by
    unfold m81_dot4 m81_add4 m81_embed_234 m81_dot3 m81_add3; dsimp
    rw [add_zero, zero_mul, zero_add]
  refine ⟨?_, ?_, ?_⟩
  · unfold m81_transport_step4 m81_householder4
    rw [hd124_uv, hd124_uu]
    unfold m81_transport_step m81_householder3 m81_embed_124 m81_vec4_from_124
    unfold m81_add4 m81_add3 m81_sub4 m81_sub3 m81_smul4 m81_smul3; dsimp
    apply m81_vec4_ext
    · rfl
    · rfl
    · rw [add_zero, mul_zero, sub_zero]
    · rfl
  · unfold m81_transport_step4 m81_householder4
    rw [hd134_uv, hd134_uu]
    unfold m81_transport_step m81_householder3 m81_embed_134 m81_vec4_from_134
    unfold m81_add4 m81_add3 m81_sub4 m81_sub3 m81_smul4 m81_smul3; dsimp
    apply m81_vec4_ext
    · rfl
    · rw [add_zero, mul_zero, sub_zero]
    · rfl
    · rfl
  · unfold m81_transport_step4 m81_householder4
    rw [hd234_uv, hd234_uu]
    unfold m81_transport_step m81_householder3 m81_embed_234 m81_vec4_from_234
    unfold m81_add4 m81_add3 m81_sub4 m81_sub3 m81_smul4 m81_smul3; dsimp
    apply m81_vec4_ext
    · rw [add_zero, mul_zero, sub_zero]
    · rfl
    · rfl
    · rfl

/-- **Theorem 81.7 (`invented_m81_four_pod_tetrapod_hadamard_and_pauli_universal_holonomic_gates`)**:
    In the `4`-capacitor tetrapod (`3`-pod zero-frequency dark subspace `(v_1, v_2, v_3, 0)` + bright node `v_4`
    at `g_init4 = (0, 0, 0, 1)`), closed smooth geodesic transformer-ratio loops synthesize:
    1. **Holonomic Pauli-`Z`** (`m81_tetrapod_loop_Z`): `(v_1, v_2, 0, 0) ↦ (v_1, -v_2, 0, 0)` (`Z^2 = I`),
    2. **Holonomic Pauli-`X`** (`m81_tetrapod_loop_X`): `(v_1, v_2, 0, 0) ↦ (v_2, v_1, 0, 0)` (`X^2 = I`,
       anticommuting with `Z`: `X(Z(v_1, v_2, 0, 0)) = (-v_2, v_1, 0, 0)` vs. `Z(X(v_1, v_2, 0, 0)) = (v_2, -v_1, 0, 0)`),
    3. **Holonomic Pythagorean Hadamard-like `O(2, F)` Superposition Gate** (`m81_tetrapod_loop_H_pyth`):
       `(v_1, v_2, 0, 0) ↦ ((3/5) v_1 + (4/5) v_2, (4/5) v_1 - (3/5) v_2, 0, 0)`, which is involutory
       (`H_pyth (H_pyth (v_1, v_2, 0, 0)) = (v_1, v_2, 0, 0)`) and maps `(1, 0, 0, 0)` to `(3/5, 4/5, 0, 0)`! -/
theorem invented_m81_four_pod_tetrapod_hadamard_and_pauli_universal_holonomic_gates
    (v1 v2 : F) :
    let U_Z := m81_closed_loop_holonomy4 m81_g_init4 m81_tetrapod_loop_Z
    let U_X := m81_closed_loop_holonomy4 m81_g_init4 m81_tetrapod_loop_X
    let U_H := m81_closed_loop_holonomy4 m81_g_init4 m81_tetrapod_loop_H_pyth
    U_Z ⟨v1, v2, 0, 0⟩ = ⟨v1, -v2, 0, 0⟩ ∧
    U_X ⟨v1, v2, 0, 0⟩ = ⟨v2, v1, 0, 0⟩ ∧
    U_X (U_Z ⟨v1, v2, 0, 0⟩) = ⟨-v2, v1, 0, 0⟩ ∧
    U_Z (U_X ⟨v1, v2, 0, 0⟩) = ⟨v2, -v1, 0, 0⟩ ∧
    U_H ⟨v1, v2, 0, 0⟩ =
      ⟨((3 : F) / m81_n5) * v1 + ((4 : F) / m81_n5) * v2,
       ((4 : F) / m81_n5) * v1 - ((3 : F) / m81_n5) * v2,
       0, 0⟩ ∧
    U_H (U_H ⟨v1, v2, 0, 0⟩) = ⟨v1, v2, 0, 0⟩ ∧
    U_H ⟨1, 0, 0, 0⟩ = ⟨(3 : F) / m81_n5, (4 : F) / m81_n5, 0, 0⟩ := by
  dsimp only
  have h_oct23 : ∀ a b c : F,
      m81_closed_loop_holonomy4 m81_g_init4 m81_tetrapod_octant_23 ⟨a, b, c, 0⟩ = ⟨a, -c, b, 0⟩ := by
    intro a b c
    change m81_transport_step4 (m81_embed_234 ⟨0, 1, 0⟩) (m81_embed_234 ⟨0, 0, 1⟩)
             (m81_transport_step4 (m81_embed_234 ⟨1, 0, 0⟩) (m81_embed_234 ⟨0, 1, 0⟩)
               (m81_transport_step4 (m81_embed_234 ⟨0, 0, 1⟩) (m81_embed_234 ⟨1, 0, 0⟩)
                 (m81_vec4_from_234 a ⟨b, c, 0⟩))) = m81_vec4_from_234 a ⟨-c, b, 0⟩
    rw [(m81_tetrapod_subtripod_embeddings _ _ _ a).2.2,
        (m81_tetrapod_subtripod_embeddings _ _ _ a).2.2,
        (m81_tetrapod_subtripod_embeddings _ _ _ a).2.2]
    exact congrArg (m81_vec4_from_234 a) (m81_eval_loop_A b c)
  have h_oct13 : ∀ a b c : F,
      m81_closed_loop_holonomy4 m81_g_init4 m81_tetrapod_octant_13 ⟨a, b, c, 0⟩ = ⟨-c, b, a, 0⟩ := by
    intro a b c
    change m81_transport_step4 (m81_embed_134 ⟨0, 1, 0⟩) (m81_embed_134 ⟨0, 0, 1⟩)
             (m81_transport_step4 (m81_embed_134 ⟨1, 0, 0⟩) (m81_embed_134 ⟨0, 1, 0⟩)
               (m81_transport_step4 (m81_embed_134 ⟨0, 0, 1⟩) (m81_embed_134 ⟨1, 0, 0⟩)
                 (m81_vec4_from_134 b ⟨a, c, 0⟩))) = m81_vec4_from_134 b ⟨-c, a, 0⟩
    rw [(m81_tetrapod_subtripod_embeddings _ _ _ b).2.1,
        (m81_tetrapod_subtripod_embeddings _ _ _ b).2.1,
        (m81_tetrapod_subtripod_embeddings _ _ _ b).2.1]
    exact congrArg (m81_vec4_from_134 b) (m81_eval_loop_A a c)
  have h_oct12 : ∀ a b c : F,
      m81_closed_loop_holonomy4 m81_g_init4 m81_tetrapod_octant_12 ⟨a, b, c, 0⟩ = ⟨-b, a, c, 0⟩ := by
    intro a b c
    change m81_transport_step4 (m81_embed_124 ⟨0, 1, 0⟩) (m81_embed_124 ⟨0, 0, 1⟩)
             (m81_transport_step4 (m81_embed_124 ⟨1, 0, 0⟩) (m81_embed_124 ⟨0, 1, 0⟩)
               (m81_transport_step4 (m81_embed_124 ⟨0, 0, 1⟩) (m81_embed_124 ⟨1, 0, 0⟩)
                 (m81_vec4_from_124 c ⟨a, b, 0⟩))) = m81_vec4_from_124 c ⟨-b, a, 0⟩
    rw [(m81_tetrapod_subtripod_embeddings _ _ _ c).1,
        (m81_tetrapod_subtripod_embeddings _ _ _ c).1,
        (m81_tetrapod_subtripod_embeddings _ _ _ c).1]
    exact congrArg (m81_vec4_from_124 c) (m81_eval_loop_A a b)
  have h_pyth12 : ∀ a b c : F,
      m81_closed_loop_holonomy4 m81_g_init4 m81_tetrapod_pyth_12 ⟨a, b, c, 0⟩ =
        ⟨((3 : F) / m81_n5) * a - ((4 : F) / m81_n5) * b,
         ((4 : F) / m81_n5) * a + ((3 : F) / m81_n5) * b,
         c, 0⟩ := by
    intro a b c
    change m81_transport_step4 (m81_embed_124 m81_g_pyth) (m81_embed_124 ⟨0, 0, 1⟩)
             (m81_transport_step4 (m81_embed_124 ⟨1, 0, 0⟩) (m81_embed_124 m81_g_pyth)
               (m81_transport_step4 (m81_embed_124 ⟨0, 0, 1⟩) (m81_embed_124 ⟨1, 0, 0⟩)
                 (m81_vec4_from_124 c ⟨a, b, 0⟩))) =
           m81_vec4_from_124 c
             ⟨((3 : F) / m81_n5) * a - ((4 : F) / m81_n5) * b,
              ((4 : F) / m81_n5) * a + ((3 : F) / m81_n5) * b,
              0⟩
    rw [(m81_tetrapod_subtripod_embeddings _ _ _ c).1,
        (m81_tetrapod_subtripod_embeddings _ _ _ c).1,
        (m81_tetrapod_subtripod_embeddings _ _ _ c).1]
    exact congrArg (m81_vec4_from_124 c) (m81_eval_loop_pyth_3_4_5 a b)
  have hZ : ∀ a b : F,
      m81_closed_loop_holonomy4 m81_g_init4 m81_tetrapod_loop_Z ⟨a, b, 0, 0⟩ = ⟨a, -b, 0, 0⟩ := by
    intro a b
    unfold m81_tetrapod_loop_Z
    rw [m81_closed_loop_holonomy4_comp, h_oct23, neg_zero, h_oct23]
  have hX : ∀ a b : F,
      m81_closed_loop_holonomy4 m81_g_init4 m81_tetrapod_loop_X ⟨a, b, 0, 0⟩ = ⟨b, a, 0, 0⟩ := by
    intro a b
    unfold m81_tetrapod_loop_X
    rw [m81_closed_loop_holonomy4_comp, h_oct12,
        m81_closed_loop_holonomy4_comp, h_oct13, neg_zero, h_oct13, neg_neg]
  have hH : ∀ a b : F,
      m81_closed_loop_holonomy4 m81_g_init4 m81_tetrapod_loop_H_pyth ⟨a, b, 0, 0⟩ =
        ⟨((3 : F) / m81_n5) * a + ((4 : F) / m81_n5) * b,
         ((4 : F) / m81_n5) * a - ((3 : F) / m81_n5) * b,
         0, 0⟩ := by
    intro a b
    unfold m81_tetrapod_loop_H_pyth
    rw [m81_closed_loop_holonomy4_comp, hZ, h_pyth12]
    apply m81_vec4_ext
    · show ((3 : F) / m81_n5) * a - ((4 : F) / m81_n5) * (-b) = _
      rw [mul_neg, sub_eq_add_neg, neg_neg]
    · show ((4 : F) / m81_n5) * a + ((3 : F) / m81_n5) * (-b) = _
      rw [mul_neg, ← sub_eq_add_neg]
    · rfl
    · rfl
  have hH_inv :
      m81_closed_loop_holonomy4 m81_g_init4 m81_tetrapod_loop_H_pyth
        (m81_closed_loop_holonomy4 m81_g_init4 m81_tetrapod_loop_H_pyth ⟨v1, v2, 0, 0⟩) =
        ⟨v1, v2, 0, 0⟩ := by
    rw [hH v1 v2, hH]
    have h_3sq_4sq : sq ((3 : F) / m81_n5) + sq ((4 : F) / m81_n5) = 1 := by
      have hg := m81_g_pyth_unit (F := F)
      unfold m81_dot3 m81_g_pyth at hg; dsimp at hg
      rw [mul_zero, add_zero] at hg
      exact hg
    apply m81_vec4_ext
    · show ((3 : F) / m81_n5) * (((3 : F) / m81_n5) * v1 + ((4 : F) / m81_n5) * v2) +
             ((4 : F) / m81_n5) * (((4 : F) / m81_n5) * v1 - ((3 : F) / m81_n5) * v2) = v1
      rw [mul_add, mul_sub,
          ← mul_assoc ((3 : F) / m81_n5) ((3 : F) / m81_n5) v1,
          ← mul_assoc ((3 : F) / m81_n5) ((4 : F) / m81_n5) v2,
          ← mul_assoc ((4 : F) / m81_n5) ((4 : F) / m81_n5) v1,
          ← mul_assoc ((4 : F) / m81_n5) ((3 : F) / m81_n5) v2,
          mul_comm ((4 : F) / m81_n5) ((3 : F) / m81_n5),
          sub_eq_add_neg, add_add_add_comm, add_neg_cancel, add_zero, ← add_mul]
      change (sq ((3 : F) / m81_n5) + sq ((4 : F) / m81_n5)) * v1 = v1
      rw [h_3sq_4sq, one_mul]
    · show ((4 : F) / m81_n5) * (((3 : F) / m81_n5) * v1 + ((4 : F) / m81_n5) * v2) -
             ((3 : F) / m81_n5) * (((4 : F) / m81_n5) * v1 - ((3 : F) / m81_n5) * v2) = v2
      rw [mul_add, mul_sub,
          ← mul_assoc ((4 : F) / m81_n5) ((3 : F) / m81_n5) v1,
          ← mul_assoc ((4 : F) / m81_n5) ((4 : F) / m81_n5) v2,
          ← mul_assoc ((3 : F) / m81_n5) ((4 : F) / m81_n5) v1,
          ← mul_assoc ((3 : F) / m81_n5) ((3 : F) / m81_n5) v2,
          mul_comm ((3 : F) / m81_n5) ((4 : F) / m81_n5),
          sub_eq_add_neg (_ + _) (_ - _),
          sub_eq_add_neg (_ * v1) (_ * v2),
          neg_add, neg_neg,
          add_add_add_comm, add_neg_cancel, zero_add, ← add_mul]
      change (sq ((4 : F) / m81_n5) + sq ((3 : F) / m81_n5)) * v2 = v2
      rw [add_comm (sq ((4 : F) / m81_n5)) (sq ((3 : F) / m81_n5)), h_3sq_4sq, one_mul]
    · rfl
    · rfl
  have hH_e1 : m81_closed_loop_holonomy4 m81_g_init4 m81_tetrapod_loop_H_pyth ⟨1, 0, 0, 0⟩ =
      ⟨(3 : F) / m81_n5, (4 : F) / m81_n5, 0, 0⟩ := by
    rw [hH 1 0]
    apply m81_vec4_ext
    · show ((3 : F) / m81_n5) * 1 + ((4 : F) / m81_n5) * 0 = (3 : F) / m81_n5
      rw [mul_one, mul_zero, add_zero]
    · show ((4 : F) / m81_n5) * 1 - ((3 : F) / m81_n5) * 0 = (4 : F) / m81_n5
      rw [mul_one, mul_zero, sub_zero]
    · rfl
    · rfl
  exact ⟨hZ v1 v2, hX v1 v2,
         by rw [hZ, hX],
         by rw [hX, hZ],
         hH v1 v2, hH_inv, hH_e1⟩

/-! ### Part 9: Decoherence-Free Subspace (`DFS`) Hub-Resistor Immunity & First-Law Zero-Work Transport -/

/-- **Theorem 81.8 (`invented_m81_dark_state_hub_dissipation_decoherence_free_subspace_immunity`)**:
    When the central hub contains an arbitrarily lossy noisy resistor `G_hub > 0`:
    1. **Zero Dark-Subspace Decay (`DFS`)**: Every dark-subspace state (`m81_dot3 g v = 0`) suffers
       identically `0` instantaneous Joule power (`m81_hub_resistor_power G_hub (m81_hub_voltage g v) = 0`)
       and `0` cumulative Joule loss across an arbitrary `K`-step dark trajectory (`cumTrajectorySum = 0`);
    2. **Active Bright-Mode Error Damping**: Every bright-mode leakage state (`m81_dot3 g v ≠ 0`)
       dissipates strictly positive Joule power (`0 < G_hub * sq v_hub`), and under resistive hub
       relaxation `v_hub_next = (1 - r) * v_hub` (`0 < r < 2`, `r = dt * G_hub / C_eff`), strictly
       contracts bright-mode squared voltage `sq v_hub_next < sq v_hub`! -/
theorem invented_m81_dark_state_hub_dissipation_decoherence_free_subspace_immunity
    {G_hub r : F} (hG : (0 : F) < G_hub) (hr_pos : (0 : F) < r) (hr_lt2 : r < 2)
    (K : Nat) (g_traj v_traj : Nat → m81_Vec3 F)
    (h_dark_traj : ∀ k : Nat, m81_dot3 (g_traj k) (v_traj k) = 0)
    (g : m81_Vec3 F) (v_leak : m81_Vec3 F) (h_leak : m81_dot3 g v_leak ≠ 0) :
    (∀ k : Nat, m81_hub_resistor_power G_hub (m81_hub_voltage (g_traj k) (v_traj k)) = 0) ∧
    cumTrajectorySum (fun k => m81_hub_resistor_power G_hub (m81_hub_voltage (g_traj k) (v_traj k))) K = 0 ∧
    (0 : F) < m81_hub_resistor_power G_hub (m81_hub_voltage g v_leak) ∧
    sq (((1 : F) - r) * m81_hub_voltage g v_leak) < sq (m81_hub_voltage g v_leak) := by
  have h_step0 : ∀ k : Nat,
      m81_hub_resistor_power G_hub (m81_hub_voltage (g_traj k) (v_traj k)) = 0 := by
    intro k
    unfold m81_hub_resistor_power m81_hub_voltage sq
    rw [h_dark_traj k, mul_zero, mul_zero]
  have h_cum0 : ∀ n : Nat,
      cumTrajectorySum (fun k => m81_hub_resistor_power G_hub (m81_hub_voltage (g_traj k) (v_traj k))) n = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih =>
      show cumTrajectorySum _ m + m81_hub_resistor_power G_hub (m81_hub_voltage (g_traj m) (v_traj m)) = 0
      rw [ih, h_step0 m, add_zero]
  have h_bright_pos : (0 : F) < m81_hub_resistor_power G_hub (m81_hub_voltage g v_leak) := by
    unfold m81_hub_resistor_power m81_hub_voltage
    exact OrderedField.mul_pos hG (sq_pos_of_ne_zero h_leak)
  have h_damp : sq (((1 : F) - r) * m81_hub_voltage g v_leak) < sq (m81_hub_voltage g v_leak) := by
    rw [(m81_sq_ops ((1 : F) - r) (m81_hub_voltage g v_leak)).2]
    have h_diff_pos : (0 : F) < (1 : F) - sq ((1 : F) - r) := by
      have h_id : (1 : F) - sq ((1 : F) - r) = r * ((2 : F) - r) := by
        unfold sq
        rw [mul_sub ((1 : F) - r) 1 r, mul_one, sub_mul 1 r r, one_mul,
            sub_eq_add_neg (1 : F) ((1 - r) - (r - r * r)),
            sub_eq_add_neg ((1 : F) - r) (r - r * r),
            sub_eq_add_neg r (r * r),
            neg_add, neg_neg,
            sub_eq_add_neg (1 : F) r,
            neg_add, neg_neg,
            ← add_assoc (1 : F) ((-1) + r) (r + -(r * r)),
            ← add_assoc (1 : F) (-1) r, add_neg_cancel, zero_add,
            ← add_assoc r r (-(r * r)), ← m81_two_mul r, ← sub_eq_add_neg,
            mul_sub r 2 r, mul_comm (2 : F) r]
      rw [h_id]
      exact OrderedField.mul_pos hr_pos (sub_pos_of_lt hr_lt2)
    have h_lt1 : sq ((1 : F) - r) < 1 := lt_of_sub_pos h_diff_pos
    have h_mul := mul_lt_mul_of_pos_right h_lt1 (sq_pos_of_ne_zero h_leak)
    rw [one_mul] at h_mul
    exact h_mul
  exact ⟨h_step0, h_cum0 K, h_bright_pos, h_damp⟩

/-- Parametric transformer turns-ratio actuator work over step `g_k → g_{k+1}` with shunt hub parasitic
    capacitance `C_hub` and hub current `i_hub`. -/
def m81_parametric_turns_work_step (C_hub i_hub : F) (g g' v v' : m81_Vec3 F) : F :=
  (C_hub / 2) * (sq (m81_dot3 g' v') - sq (m81_dot3 g v)) +
    i_hub * m81_dot3 (m81_sub3 g' g) v

/-- Total tripod + hub stored electromagnetic energy:
    `E_total = E_cap(v) + (L_hub / 2) * sq i_hub + (C_hub / 2) * sq (g · v)`. -/
def m81_tripod_total_energy (C_0 L_hub C_hub i_hub : F) (g v : m81_Vec3 F) : F :=
  (m81_tripod_cap_energy C_0 v + (L_hub / 2) * sq i_hub) + (C_hub / 2) * sq (m81_dot3 g v)

/-- **Theorem 81.10 (`invented_m81_first_law_zero_work_adiabatic_dark_transport`)**:
    Along every `K`-step dark-state parallel-transport trajectory (`v_{k+1} = m81_transport_step g_k g_{k+1} v_k`
    with unit turns vectors `m81_dot3 (g_k) (g_k) = 1`, `m81_dot3 (g_0) (v_0) = 0`, and unexcited hub `i_hub = 0`):
    1. `m81_dot3 (g_k) (v_k) = 0` at every step `k` (bright hub remains completely unexcited!),
    2. Parametric pump work `m81_parametric_turns_work_step` is **identically `0`** at every step and
       cumulatively (`cumTrajectorySum W_param K = 0`), and
    3. Total First-Law circuit energy is conserved with zero pump work and zero Joule heat (`E_total K = E_total 0`)! -/
theorem invented_m81_first_law_zero_work_adiabatic_dark_transport
    (C_0 L_hub C_hub G_hub dt : F) (K : Nat)
    (g : Nat → m81_Vec3 F) (v : Nat → m81_Vec3 F)
    (hg_unit : ∀ k : Nat, m81_dot3 (g k) (g k) = 1)
    (hv0_dark : m81_dot3 (g 0) (v 0) = 0)
    (hv_evol : ∀ k : Nat, v (k + 1) = m81_transport_step (g k) (g (k + 1)) (v k)) :
    (∀ k : Nat, m81_dot3 (g k) (v k) = 0) ∧
    (∀ k : Nat, m81_parametric_turns_work_step C_hub 0 (g k) (g (k + 1)) (v k) (v (k + 1)) = 0) ∧
    cumTrajectorySum
      (fun k => m81_parametric_turns_work_step C_hub 0 (g k) (g (k + 1)) (v k) (v (k + 1))) K = 0 ∧
    (m81_tripod_total_energy C_0 L_hub C_hub 0 (g K) (v K) -
     m81_tripod_total_energy C_0 L_hub C_hub 0 (g 0) (v 0)) +
    cumTrajectorySum
      (fun k => dt * m81_hub_resistor_power G_hub (m81_hub_voltage (g k) (v k))) K =
    cumTrajectorySum
      (fun k => m81_parametric_turns_work_step C_hub 0 (g k) (g (k + 1)) (v k) (v (k + 1))) K ∧
    m81_tripod_total_energy C_0 L_hub C_hub 0 (g K) (v K) =
      m81_tripod_total_energy C_0 L_hub C_hub 0 (g 0) (v 0) := by
  have h_dark_all : ∀ k : Nat, m81_dot3 (g k) (v k) = 0 := by
    intro k
    induction k with
    | zero => exact hv0_dark
    | succ m ih =>
      rw [hv_evol m]
      exact m81_transport_step_preserves_dark_subspace (hg_unit m) (hg_unit (m + 1)) ih
  have h_work0 : ∀ k : Nat,
      m81_parametric_turns_work_step C_hub 0 (g k) (g (k + 1)) (v k) (v (k + 1)) = 0 := by
    intro k
    unfold m81_parametric_turns_work_step sq
    rw [h_dark_all k, h_dark_all (k + 1), mul_zero, sub_self, mul_zero, zero_mul, add_zero]
  have h_cum_work0 : ∀ n : Nat,
      cumTrajectorySum
        (fun k => m81_parametric_turns_work_step C_hub 0 (g k) (g (k + 1)) (v k) (v (k + 1))) n = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih =>
      show cumTrajectorySum _ m + m81_parametric_turns_work_step _ _ _ _ _ _ = 0
      rw [ih, h_work0 m, add_zero]
  have h_E_step : ∀ k : Nat,
      m81_tripod_total_energy C_0 L_hub C_hub 0 (g (k + 1)) (v (k + 1)) =
      m81_tripod_total_energy C_0 L_hub C_hub 0 (g k) (v k) := by
    intro k
    unfold m81_tripod_total_energy m81_tripod_cap_energy sq
    rw [h_dark_all (k + 1), h_dark_all k, mul_zero, mul_zero, add_zero, add_zero,
        hv_evol k, m81_transport_step_orth]
  have h_E_all : ∀ n : Nat,
      m81_tripod_total_energy C_0 L_hub C_hub 0 (g n) (v n) =
      m81_tripod_total_energy C_0 L_hub C_hub 0 (g 0) (v 0) := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih => rw [h_E_step m, ih]
  let U_fn : Nat → F := fun k => m81_tripod_total_energy C_0 L_hub C_hub 0 (g k) (v k)
  let dJ_fn : Nat → F := fun k => dt * m81_hub_resistor_power G_hub (m81_hub_voltage (g k) (v k))
  let dW_fn : Nat → F := fun k => m81_parametric_turns_work_step C_hub 0 (g k) (g (k + 1)) (v k) (v (k + 1))
  have h_step_law : ∀ k : Nat, (U_fn (k + 1) - U_fn k) + dJ_fn k = dW_fn k := by
    intro k
    dsimp only [U_fn, dJ_fn, dW_fn]
    rw [h_E_step k, sub_self, zero_add, h_work0 k]
    unfold m81_hub_resistor_power m81_hub_voltage sq
    rw [h_dark_all k, mul_zero, mul_zero, mul_zero]
  exact ⟨h_dark_all, h_work0, h_cum_work0 K,
         simulator_trajectory_conservation K U_fn dJ_fn dW_fn h_step_law,
         h_E_all K⟩

/-! ### Part 10: Non-Abelian Commutator Frobenius Norm Lower Bounds & End-to-End Rational Witness -/

/-- **Theorem 81.11 (`invented_m81_non_abelian_commutator_norm_lower_bound`)**:
    Exact non-zero matrix commutators `[U, V] = U V - V U` and strict squared Frobenius norm bounds:
    1. On our octant/meridian tripod holonomy pair `(m81_mat_UA, m81_mat_UB)`,
       `[U_A, U_B] = [[0, -2], [-2, 0]]` with **`m81_mat2_frob_sq [U_A, U_B] = 8 > 0`**;
    2. On our continuous rational Pythagorean Berry holonomy pair `(m81_mat_berry_5, m81_mat_UB)`,
       `[U_pyth, U_B] = [[0, -8/5], [-8/5, 0]]` with **`m81_mat2_frob_sq [U_pyth, U_B] = 128/25 > 4 > 0`**! -/
theorem invented_m81_non_abelian_commutator_norm_lower_bound :
    let comm_AB := m81_mat2_commutator (m81_mat_UA : m81_Mat2 F) m81_mat_UB
    let comm_pyth := m81_mat2_commutator (m81_mat_berry_5 : m81_Mat2 F) m81_mat_UB
    comm_AB = ⟨0, -(2 : F), -(2 : F), 0⟩ ∧
    m81_mat2_frob_sq comm_AB = m81_n8 ∧
    (0 : F) < m81_mat2_frob_sq comm_AB ∧
    comm_pyth = ⟨0, -(m81_n8 / m81_n5), -(m81_n8 / m81_n5), 0⟩ ∧
    m81_mat2_frob_sq comm_pyth = m81_n128 / m81_n25 ∧
    (4 : F) < m81_mat2_frob_sq comm_pyth ∧
    (0 : F) < m81_mat2_frob_sq comm_pyth := by
  dsimp only
  have hc := m81_const_pos_and_ne_zero (F := F)
  have hp := m81_pyth_small_identities (F := F)
  have h5_ne : (m81_n5 : F) ≠ 0 := hc.2.1
  have h25_pos : (0 : F) < m81_n25 := hc.2.2.2.2.2.2.2.2.2.1
  have h25_ne : (m81_n25 : F) ≠ 0 := hc.2.2.2.2.2.2.2.2.2.2.1
  have h_comm_AB : m81_mat2_commutator (m81_mat_UA : m81_Mat2 F) m81_mat_UB =
      ⟨0, -(2 : F), -(2 : F), 0⟩ := by
    apply m81_mat2_ext
    · show ((0 : F) * (-(1 : F)) + (-(1 : F)) * 0) - ((-(1 : F)) * 0 + 0 * 1) = 0
      rw [zero_mul, mul_zero, zero_mul, add_zero, sub_self]
    · show ((0 : F) * 0 + (-(1 : F)) * 1) - ((-(1 : F)) * (-(1 : F)) + 0 * 0) = -(2 : F)
      rw [mul_zero, zero_add, neg_mul, one_mul, neg_mul_neg, mul_one, add_zero,
          sub_eq_add_neg (-(1 : F)) 1, ← neg_add]; rfl
    · show ((1 : F) * (-(1 : F)) + 0 * 0) - (0 * 0 + 1 * 1) = -(2 : F)
      rw [one_mul, mul_zero, add_zero, zero_add, mul_one,
          sub_eq_add_neg (-(1 : F)) 1, ← neg_add]; rfl
    · show ((1 : F) * 0 + 0 * 1) - (0 * (-(1 : F)) + 1 * 0) = 0
      rw [mul_zero, zero_mul, zero_mul, add_zero, sub_self]
  have h_frob_AB : m81_mat2_frob_sq (⟨0, -(2 : F), -(2 : F), 0⟩ : m81_Mat2 F) = m81_n8 := by
    unfold m81_mat2_frob_sq; dsimp
    have h0 : sq (0 : F) = 0 := by unfold sq; exact mul_zero 0
    have h2 : sq (-(2 : F)) = 4 := by
      rw [(m81_sq_ops 2 1).1]; unfold sq; exact hp.1
    rw [h0, h2, zero_add, add_zero]; rfl
  have h_comm_pyth : m81_mat2_commutator (m81_mat_berry_5 : m81_Mat2 F) m81_mat_UB =
      ⟨0, -(m81_n8 / m81_n5), -(m81_n8 / m81_n5), 0⟩ := by
    apply m81_mat2_ext
    · show (((3 : F) / m81_n5) * (-(1 : F)) + (-((4 : F) / m81_n5)) * 0) -
           ((-(1 : F)) * ((3 : F) / m81_n5) + 0 * ((4 : F) / m81_n5)) = 0
      rw [mul_zero, zero_mul, add_zero, add_zero, mul_comm ((3 : F) / m81_n5) (-(1 : F)), sub_self]
    · show (((3 : F) / m81_n5) * 0 + (-((4 : F) / m81_n5)) * 1) -
           ((-(1 : F)) * (-((4 : F) / m81_n5)) + 0 * ((3 : F) / m81_n5)) = -(m81_n8 / m81_n5)
      rw [mul_zero, zero_add, mul_one, zero_mul, add_zero, neg_mul_neg, one_mul,
          sub_eq_add_neg, ← neg_add, ← (m81_div_linear_ops (4 : F) 4 m81_n5).2.1]; rfl
    · show (((4 : F) / m81_n5) * (-(1 : F)) + ((3 : F) / m81_n5) * 0) -
           (0 * ((3 : F) / m81_n5) + 1 * ((4 : F) / m81_n5)) = -(m81_n8 / m81_n5)
      rw [mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_neg, mul_one,
          sub_eq_add_neg, ← neg_add, ← (m81_div_linear_ops (4 : F) 4 m81_n5).2.1]; rfl
    · show (((4 : F) / m81_n5) * 0 + ((3 : F) / m81_n5) * 1) -
           (0 * (-((4 : F) / m81_n5)) + 1 * ((3 : F) / m81_n5)) = 0
      rw [mul_zero, zero_mul, zero_add, zero_add, mul_one, one_mul, sub_self]
  have h_frob_pyth :
      m81_mat2_frob_sq (⟨0, -(m81_n8 / m81_n5), -(m81_n8 / m81_n5), 0⟩ : m81_Mat2 F) =
      m81_n128 / m81_n25 := by
    unfold m81_mat2_frob_sq; dsimp
    have h0 : sq (0 : F) = 0 := by unfold sq; exact mul_zero 0
    rw [h0, (m81_sq_ops (m81_n8 / m81_n5) 1).1, zero_add, add_zero]
    unfold sq
    rw [m81_div_mul_div h5_ne h5_ne]
    change ((m81_n8 : F) * m81_n8) / m81_n25 + ((m81_n8 : F) * m81_n8) / m81_n25 = m81_n128 / m81_n25
    rw [← (m81_div_linear_ops ((m81_n8 : F) * m81_n8) ((m81_n8 : F) * m81_n8) m81_n25).2.1,
        ← m81_two_mul ((m81_n8 : F) * m81_n8)]
    have h2_64 : (2 : F) * ((m81_n8 : F) * m81_n8) = m81_n128 := by
      rw [← mul_assoc (2 : F) m81_n8 m81_n8, mul_comm (2 : F) m81_n8,
          mul_assoc (m81_n8 : F) 2 m81_n8, m81_two_mul, ← hp.2.2.2.2.1]
      rfl
    rw [h2_64]
  have h_4_lt : (4 : F) < m81_n128 / m81_n25 := by
    have h100_lt_128 : (4 : F) * m81_n25 < m81_n128 := by
      have h25_eq : (m81_n25 : F) = m81_n16 + (3 : F) * 3 := by
        rw [← hp.2.2.2.2.2.1, add_comm]; rfl
      have h9_lt_16 : (3 : F) * 3 < m81_n16 := by
        apply lt_of_sub_pos
        unfold m81_n16
        rw [hp.2.2.2.2.2.2]
        exact add_pos four_pos three_pos
      have h_4_9_lt : (4 : F) * ((3 : F) * 3) < (4 : F) * m81_n16 :=
        mul_lt_mul_of_pos_left h9_lt_16 four_pos
      have h_add := OrderedField.add_lt_add_left h_4_9_lt ((4 : F) * m81_n16)
      have h_lhs : (4 : F) * m81_n25 = (4 : F) * m81_n16 + (4 : F) * ((3 : F) * 3) := by
        rw [h25_eq, mul_add]
      have h_rhs : (m81_n128 : F) = (4 : F) * m81_n16 + (4 : F) * m81_n16 := by
        unfold m81_n128 m81_n16; rw [add_mul]
      rw [← h_lhs, ← h_rhs] at h_add
      exact h_add
    have h_div := mul_lt_mul_of_pos_right h100_lt_128 (inv_pos h25_pos)
    rw [mul_assoc (4 : F) m81_n25 (inv m81_n25), mul_inv_cancel h25_ne, mul_one,
        ← div_eq_mul_inv] at h_div
    exact h_div
  have hfAB_eq : m81_mat2_frob_sq (m81_mat2_commutator (m81_mat_UA : m81_Mat2 F) m81_mat_UB) = m81_n8 := by
    rw [h_comm_AB, h_frob_AB]
  have hfPyth_eq :
      m81_mat2_frob_sq (m81_mat2_commutator (m81_mat_berry_5 : m81_Mat2 F) m81_mat_UB) =
      m81_n128 / m81_n25 := by
    rw [h_comm_pyth, h_frob_pyth]
  exact ⟨h_comm_AB,
         hfAB_eq,
         by rw [hfAB_eq]; exact hc.2.2.1,
         h_comm_pyth,
         hfPyth_eq,
         by rw [hfPyth_eq]; exact h_4_lt,
         by rw [hfPyth_eq]; exact OrderedField.lt_trans four_pos h_4_lt⟩

/-- **Theorem 81.12 (`invented_m81_concrete_tripod_wilczek_zee_non_abelian_gate_witness`)**:
    End-to-end concrete rational witness on the `3`-capacitor tripod (`C_0 = 2`, `L_hub = 1`,
    lossy hub `G_hub = 3`, initial dark state `v_0 = (1, 0, 0)`, initial coupling `g_init = (0, 0, 1)`)
    simultaneously certifying:
    1. `v_hub = 0` (`m81_hub_voltage m81_g_init v_0 = 0`),
    2. `ΔE = 0` (`E_cap(U_A v_0) - E_cap(v_0) = 0`, `E_cap(U_B v_0) - E_cap(v_0) = 0`),
    3. `W_param = 0` and `P_hub = 0` despite `G_hub = 3 > 0`,
    4. `det U_Berry = 1` (`m81_mat2_det m81_mat_berry_25 = 1` and `m81_mat2_det m81_mat_berry_5 = 1`), and
    5. Non-Abelian holonomy gate action `[U_A, U_B] (1, 0, 0) = (0, -2, 0) ≠ (0, 0, 0)`! -/
theorem invented_m81_concrete_tripod_wilczek_zee_non_abelian_gate_witness :
    let C_0 : F := 2
    let G_hub : F := 3
    let v0 : m81_Vec3 F := ⟨1, 0, 0⟩
    let U_A := m81_closed_loop_holonomy m81_g_init m81_loop_A
    let U_B := m81_closed_loop_holonomy m81_g_init m81_loop_B
    m81_hub_voltage m81_g_init v0 = 0 ∧
    m81_hub_resistor_power G_hub (m81_hub_voltage m81_g_init v0) = 0 ∧
    m81_tripod_cap_energy C_0 (U_A v0) - m81_tripod_cap_energy C_0 v0 = 0 ∧
    m81_tripod_cap_energy C_0 (U_B v0) - m81_tripod_cap_energy C_0 v0 = 0 ∧
    m81_parametric_turns_work_step (1 : F) 0 m81_g_init ⟨1, 0, 0⟩ v0
      (m81_transport_step m81_g_init ⟨1, 0, 0⟩ v0) = 0 ∧
    m81_mat2_det (m81_mat_berry_5 : m81_Mat2 F) = 1 ∧
    m81_mat2_det (m81_mat_berry_25 : m81_Mat2 F) = 1 ∧
    m81_sub3 (U_A (U_B v0)) (U_B (U_A v0)) = ⟨0, -(2 : F), 0⟩ ∧
    m81_sub3 (U_A (U_B v0)) (U_B (U_A v0)) ≠ m81_zero3 := by
  dsimp only
  have hv0_dot : m81_dot3 (m81_g_init : m81_Vec3 F) ⟨1, 0, 0⟩ = 0 := by
    unfold m81_dot3 m81_g_init; dsimp
    rw [zero_mul, zero_mul, mul_zero, add_zero, add_zero]
  have hv0_dark : m81_hub_voltage (m81_g_init : m81_Vec3 F) ⟨1, 0, 0⟩ = 0 := hv0_dot
  have hp0 : m81_hub_resistor_power (3 : F)
      (m81_hub_voltage (m81_g_init : m81_Vec3 F) ⟨1, 0, 0⟩) = 0 := by
    rw [hv0_dark]; unfold m81_hub_resistor_power sq; rw [mul_zero, mul_zero]
  have hdEA :
      m81_tripod_cap_energy (2 : F) (m81_closed_loop_holonomy m81_g_init m81_loop_A ⟨1, 0, 0⟩) -
      m81_tripod_cap_energy (2 : F) ⟨1, 0, 0⟩ = 0 := by
    rw [(invented_m81_pancharatnam_geodesic_discrete_cycle_composition
          (2 : F) m81_g_init [] [] m81_loop_A ⟨1, 0, 0⟩ m81_zero3).2.2.2.2,
        sub_self]
  have hdEB :
      m81_tripod_cap_energy (2 : F) (m81_closed_loop_holonomy m81_g_init m81_loop_B ⟨1, 0, 0⟩) -
      m81_tripod_cap_energy (2 : F) ⟨1, 0, 0⟩ = 0 := by
    rw [(invented_m81_pancharatnam_geodesic_discrete_cycle_composition
          (2 : F) m81_g_init [] [] m81_loop_B ⟨1, 0, 0⟩ m81_zero3).2.2.2.2,
        sub_self]
  have hw0 :
      m81_parametric_turns_work_step (1 : F) 0 m81_g_init ⟨1, 0, 0⟩ ⟨1, 0, 0⟩
        (m81_transport_step m81_g_init ⟨1, 0, 0⟩ ⟨1, 0, 0⟩) = 0 := by
    have hg0_u : m81_dot3 (m81_g_init : m81_Vec3 F) m81_g_init = 1 :=
      (m81_basis3_dots (F := F)).2.2.1
    have hg1_u : m81_dot3 (⟨1, 0, 0⟩ : m81_Vec3 F) ⟨1, 0, 0⟩ = 1 :=
      (m81_basis3_dots (F := F)).1
    have h_next := m81_transport_step_preserves_dark_subspace hg0_u hg1_u hv0_dot
    unfold m81_parametric_turns_work_step sq
    rw [hv0_dot, h_next, mul_zero, sub_self, mul_zero, zero_mul, add_zero]
  have hberry := invented_m81_rational_pythagorean_so2_continuous_berry_angle_holonomy (1 : F) 0
  have hcomm_vec :
      m81_sub3
        (m81_closed_loop_holonomy m81_g_init m81_loop_A
          (m81_closed_loop_holonomy m81_g_init m81_loop_B ⟨1, 0, 0⟩))
        (m81_closed_loop_holonomy m81_g_init m81_loop_B
          (m81_closed_loop_holonomy m81_g_init m81_loop_A ⟨1, 0, 0⟩)) = ⟨0, -(2 : F), 0⟩ := by
    have h_nc := invented_m81_wilczek_zee_non_abelian_holonomy_noncommutativity (1 : F) 0
    rw [h_nc.2.2.2.2.2.2.2.2.1, h_nc.2.2.2.2.2.2.2.2.2.1]
    apply m81_vec3_ext
    · show -(0 : F) - 0 = 0; rw [neg_zero, sub_zero]
    · show -(1 : F) - 1 = -(2 : F); rw [sub_eq_add_neg (-(1 : F)) 1, ← neg_add]; rfl
    · show (0 : F) - 0 = 0; rw [sub_zero]
  have h_ne_zero : (⟨0, -(2 : F), 0⟩ : m81_Vec3 F) ≠ m81_zero3 := by
    intro h
    have hy : -(2 : F) = 0 := congrArg m81_Vec3.x2 h
    exact two_ne_zero (eq_zero_of_neg_eq_zero hy)
  exact ⟨hv0_dark, hp0, hdEA, hdEB, hw0, hberry.2.2.1, hberry.2.2.2.2.1,
         hcomm_vec, fun hc => h_ne_zero (hcomm_vec.symm.trans hc)⟩


private theorem m81_sq_neg (a : F) : sq (-a) = sq a := by
  unfold sq
  exact neg_mul_neg a a

private theorem m81_sq_mul (a b : F) : sq (a * b) = sq a * sq b := by
  unfold sq
  exact mul_mul_mul_comm a b a b

theorem m81_dot3_sub_right (u v w : m81_Vec3 F) :
    m81_dot3 u (m81_sub3 v w) = m81_dot3 u v - m81_dot3 u w := by
  unfold m81_dot3 m81_sub3; dsimp
  rw [mul_sub, mul_sub, mul_sub,
      sub_add_sub_comm (u.x1 * v.x1) (u.x1 * w.x1) (u.x2 * v.x2) (u.x2 * w.x2),
      sub_add_sub_comm (u.x1 * v.x1 + u.x2 * v.x2) (u.x1 * w.x1 + u.x2 * w.x2)
        (u.x3 * v.x3) (u.x3 * w.x3)]

theorem m81_dot3_sub_left (u v w : m81_Vec3 F) :
    m81_dot3 (m81_sub3 u v) w = m81_dot3 u w - m81_dot3 v w := by
  rw [m81_dot3_comm, m81_dot3_sub_right, m81_dot3_comm w u, m81_dot3_comm w v]

end NonAbelianGaugeHolonomyAndGeometricBerryPhaseCircuitModule
