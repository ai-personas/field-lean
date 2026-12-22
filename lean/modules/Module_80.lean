/-! ## Module 80: Shattering Disorder Back-Reflection (`S_11 = 0` Identically!) & Anderson Localization via Fermionic Kramers Time-Reversal (`J_2^2 = -I_2`) Helical Symplectic Circuit Waveguides -/

section KramersSymplecticTimeReversalBackscatteringImmunityModule

variable {F : Type u} [OrderedField F]

/-! ### Part 1: Ordered-Field Algebraic Foundations & Characteristic-Zero Skew Cancellation -/

private theorem m80_one_ne_zero : (1 : F) ≠ 0 :=
  ne_of_gt OrderedField.zero_lt_one

private theorem m80_two_mul (x : F) : (2 : F) * x = x + x := by
  show ((1 : F) + 1) * x = x + x
  rw [add_mul, one_mul]

private theorem m80_two_mul_two : (2 : F) * 2 = 4 := by
  show ((1 : F) + 1) * ((1 : F) + 1) = ((1 : F) + 1) + ((1 : F) + 1)
  rw [add_mul, one_mul]

private theorem m80_eq_zero_of_two_mul_eq_zero {x : F} (h : (2 : F) * x = 0) : x = 0 := by
  have hdiv : ((2 : F) * x) / 2 = (0 : F) / 2 := congrArg (fun t => t / 2) h
  rw [mul_comm (2 : F) x, mul_div_cancel_right x two_ne_zero, div_eq_mul_inv, zero_mul] at hdiv
  exact hdiv

/-- Fundamental Kramers destructive self-interference lemma:
    in any `OrderedField F`, skew-symmetry `x = -x` forces `2 * x = 0` and hence `x = 0` identically. -/
private theorem m80_eq_zero_of_eq_neg_self {x : F} (h : x = -x) : x = 0 := by
  have hadd : x + x = 0 := by
    calc x + x
      _ = (-x) + x := congrArg (fun t => t + x) h
      _ = 0 := neg_add_cancel x
  apply m80_eq_zero_of_two_mul_eq_zero
  rw [m80_two_mul]
  exact hadd

private theorem m80_sq_neg (x : F) : sq (-x) = sq x := by
  unfold sq
  exact neg_mul_neg x x

private theorem m80_sq_mul (a b : F) : sq (a * b) = sq a * sq b := by
  unfold sq
  exact mul_mul_mul_comm a b a b

private theorem m80_diff_of_squares (a b : F) : (a - b) * (a + b) = sq a - sq b := by
  unfold sq
  calc (a - b) * (a + b)
    _ = (a - b) * a + (a - b) * b := mul_add (a - b) a b
    _ = (a * a - b * a) + (a * b - b * b) := by rw [sub_mul, sub_mul]
    _ = (a * a - a * b) + (a * b - b * b) := by rw [mul_comm b a]
    _ = a * a - b * b := sub_add_sub_cancel (a * a) (a * b) (b * b)

private theorem m80_inv_mul_distrib {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    inv (a * b) = inv a * inv b := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  apply eq_of_mul_right_cancel hab
  calc inv (a * b) * (a * b)
    _ = 1 := inv_mul_cancel hab
    _ = (inv a * a) * (inv b * b) := by rw [inv_mul_cancel ha, inv_mul_cancel hb, mul_one]
    _ = (inv a * inv b) * (a * b) := (mul_mul_mul_comm (inv a) (inv b) a b).symm

private theorem m80_div_self {a : F} (ha : a ≠ 0) : a / a = 1 := by
  rw [div_eq_mul_inv, mul_inv_cancel ha]

private theorem m80_neg_div (a b : F) : (-a) / b = -(a / b) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, neg_mul]

private theorem m80_div_add_div_same (a b c : F) : (a / c) + (b / c) = (a + b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← add_mul]

private theorem m80_div_mul_div_comm {a b c d : F} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  rw [div_eq_mul_inv a b, div_eq_mul_inv c d, div_eq_mul_inv (a * c) (b * d),
      m80_inv_mul_distrib hb hd]
  exact mul_mul_mul_comm a (inv b) c (inv d)

private theorem m80_sq_div {a b : F} (hb : b ≠ 0) : sq (a / b) = sq a / sq b := by
  unfold sq
  exact m80_div_mul_div_comm hb hb

private theorem m80_div_ne_zero {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : a / b ≠ 0 := by
  rw [div_eq_mul_inv]
  have hinv : inv b ≠ 0 := by
    intro h0
    have h1 : b * inv b = 0 := by rw [h0, mul_zero]
    rw [mul_inv_cancel hb] at h1
    exact m80_one_ne_zero h1
  exact mul_ne_zero ha hinv

private theorem m80_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) :
    (0 : F) ≤ a / b := by
  rw [div_eq_mul_inv]
  exact mul_nonneg ha (le_of_lt (inv_pos hb))

theorem m80_lt_of_add_pos {a p b : F} (hp : (0 : F) < p) (hsum : a + p = b) : a < b := by
  have hlt : a + 0 < a + p := OrderedField.add_lt_add_left hp a
  rw [add_zero, hsum] at hlt
  exact hlt

/-! ### Part 2: 2D Symplectic Kramers Algebra, `2×2` Scattering Matrices, & Bosonic No-Go -/

structure m80_Vec2 (F : Type u) where
  x1 : F
  x2 : F

omit [OrderedField F] in
theorem m80_vec2_ext {u v : m80_Vec2 F} (h1 : u.x1 = v.x1) (h2 : u.x2 = v.x2) : u = v := by
  cases u with
  | mk a b =>
    cases v with
    | mk c d =>
      cases h1
      cases h2
      rfl

def m80_vec2Zero : m80_Vec2 F := ⟨0, 0⟩

def m80_vec2Add (u v : m80_Vec2 F) : m80_Vec2 F :=
  ⟨u.x1 + v.x1, u.x2 + v.x2⟩

def m80_vec2Neg (v : m80_Vec2 F) : m80_Vec2 F :=
  ⟨-v.x1, -v.x2⟩

def m80_vec2Scale (c : F) (v : m80_Vec2 F) : m80_Vec2 F :=
  ⟨c * v.x1, c * v.x2⟩

def m80_vec2Dot (u v : m80_Vec2 F) : F :=
  u.x1 * v.x1 + u.x2 * v.x2

def m80_vec2NormSq (v : m80_Vec2 F) : F :=
  sq v.x1 + sq v.x2

def m80_det2Cols (u v : m80_Vec2 F) : F :=
  u.x1 * v.x2 - u.x2 * v.x1

structure m80_Mat2 (F : Type u) where
  m11 : F
  m12 : F
  m21 : F
  m22 : F

omit [OrderedField F] in
theorem m80_mat2_ext {A B : m80_Mat2 F}
    (h11 : A.m11 = B.m11) (h12 : A.m12 = B.m12)
    (h21 : A.m21 = B.m21) (h22 : A.m22 = B.m22) : A = B := by
  cases A with
  | mk a11 a12 a21 a22 =>
    cases B with
    | mk b11 b12 b21 b22 =>
      cases h11
      cases h12
      cases h21
      cases h22
      rfl

def m80_mat2Id : m80_Mat2 F := ⟨1, 0, 0, 1⟩

def m80_mat2Neg (A : m80_Mat2 F) : m80_Mat2 F :=
  ⟨-A.m11, -A.m12, -A.m21, -A.m22⟩

def m80_mat2Transpose (A : m80_Mat2 F) : m80_Mat2 F :=
  ⟨A.m11, A.m21, A.m12, A.m22⟩

def m80_mat2Mul (A B : m80_Mat2 F) : m80_Mat2 F :=
  ⟨A.m11 * B.m11 + A.m12 * B.m21,
   A.m11 * B.m12 + A.m12 * B.m22,
   A.m21 * B.m11 + A.m22 * B.m21,
   A.m21 * B.m12 + A.m22 * B.m22⟩

def m80_mat2Apply (A : m80_Mat2 F) (v : m80_Vec2 F) : m80_Vec2 F :=
  ⟨A.m11 * v.x1 + A.m12 * v.x2,
   A.m21 * v.x1 + A.m22 * v.x2⟩

/-- Shunt defect reflection coefficient `S_11 = - Y_def / (2 * G_0 + Y_def)` on an ordinary
    bosonic reciprocal transmission line of characteristic conductance `G_0`. -/
def m80_bosonicShuntS11 (G0 Y_def : F) : F :=
  (-Y_def) / (2 * G0 + Y_def)

/-- Shunt defect transmission coefficient `S_21 = (2 * G_0) / (2 * G_0 + Y_def)` on an ordinary
    bosonic reciprocal transmission line of characteristic conductance `G_0`. -/
def m80_bosonicShuntS21 (G0 Y_def : F) : F :=
  (2 * G0) / (2 * G0 + Y_def)

/-- Full `2×2` scattering matrix of a shunt defect `Y_def` on a bosonic transmission line. -/
def m80_bosonicShuntScatter (G0 Y_def : F) : m80_Mat2 F :=
  ⟨m80_bosonicShuntS11 G0 Y_def, m80_bosonicShuntS21 G0 Y_def,
   m80_bosonicShuntS21 G0 Y_def, m80_bosonicShuntS11 G0 Y_def⟩

/-- First-principles KVL + KCL junction derivation of `(S_11, S_21)` for a shunt admittance
    `Y_def` across a bosonic transmission line (`V_1 = 1 + S_11 = S_21`, `I_1 + I_2 = Y_def * S_21`). -/
theorem m80_bosonic_shunt_kvl_kcl_derivation {G0 Y_def : F}
    (hden : 2 * G0 + Y_def ≠ 0) :
    1 + m80_bosonicShuntS11 G0 Y_def = m80_bosonicShuntS21 G0 Y_def ∧
    G0 * (1 - m80_bosonicShuntS11 G0 Y_def) - G0 * m80_bosonicShuntS21 G0 Y_def =
      Y_def * m80_bosonicShuntS21 G0 Y_def := by
  unfold m80_bosonicShuntS11 m80_bosonicShuntS21
  have h1 : 1 + (-Y_def) / (2 * G0 + Y_def) = (2 * G0) / (2 * G0 + Y_def) := by
    calc 1 + (-Y_def) / (2 * G0 + Y_def)
      _ = ((2 * G0 + Y_def) / (2 * G0 + Y_def)) + ((-Y_def) / (2 * G0 + Y_def)) := by
            rw [m80_div_self hden]
      _ = ((2 * G0 + Y_def) + (-Y_def)) / (2 * G0 + Y_def) := m80_div_add_div_same _ _ _
      _ = (2 * G0) / (2 * G0 + Y_def) := by
            rw [← sub_eq_add_neg (2 * G0 + Y_def) Y_def, add_sub_cancel]
  refine ⟨h1, ?_⟩
  have hminus : 1 - (-Y_def) / (2 * G0 + Y_def) = (2 * G0 + 2 * Y_def) / (2 * G0 + Y_def) := by
    calc 1 - (-Y_def) / (2 * G0 + Y_def)
      _ = ((2 * G0 + Y_def) / (2 * G0 + Y_def)) + (Y_def / (2 * G0 + Y_def)) := by
            rw [m80_div_self hden, sub_eq_add_neg, m80_neg_div, neg_neg]
      _ = ((2 * G0 + Y_def) + Y_def) / (2 * G0 + Y_def) := m80_div_add_div_same _ _ _
      _ = (2 * G0 + 2 * Y_def) / (2 * G0 + Y_def) := by
            rw [add_assoc (2 * G0) Y_def Y_def, ← m80_two_mul Y_def]
  apply eq_of_mul_right_cancel hden
  calc (G0 * (1 - (-Y_def) / (2 * G0 + Y_def)) - G0 * ((2 * G0) / (2 * G0 + Y_def))) *
          (2 * G0 + Y_def)
    _ = (G0 * ((2 * G0 + 2 * Y_def) / (2 * G0 + Y_def))) * (2 * G0 + Y_def) -
        (G0 * ((2 * G0) / (2 * G0 + Y_def))) * (2 * G0 + Y_def) := by
          rw [hminus, sub_mul]
    _ = G0 * (2 * G0 + 2 * Y_def) - G0 * (2 * G0) := by
          rw [mul_assoc G0 _ (2 * G0 + Y_def), div_mul_cancel _ hden,
              mul_assoc G0 _ (2 * G0 + Y_def), div_mul_cancel _ hden]
    _ = G0 * (2 * Y_def) := by
          rw [mul_add G0 (2 * G0) (2 * Y_def), add_comm (G0 * (2 * G0)) (G0 * (2 * Y_def)),
              add_sub_cancel]
    _ = Y_def * (2 * G0) := by
          rw [← mul_assoc G0 2 Y_def, mul_comm G0 2, mul_comm (2 * G0) Y_def]
    _ = (Y_def * ((2 * G0) / (2 * G0 + Y_def))) * (2 * G0 + Y_def) := by
          rw [mul_assoc Y_def _ (2 * G0 + Y_def), div_mul_cancel _ hden]

/-- Exact power decomposition of a bosonic shunt defect:
    `sq S_21 + sq S_11 + (4 * G_0 * Y_def) / sq (2 * G_0 + Y_def) = 1`. -/
theorem m80_bosonic_shunt_power_identity {G0 Y_def : F}
    (hden : 2 * G0 + Y_def ≠ 0) :
    sq (m80_bosonicShuntS21 G0 Y_def) +
      (sq (m80_bosonicShuntS11 G0 Y_def) +
        (4 * (G0 * Y_def)) / sq (2 * G0 + Y_def)) = 1 := by
  unfold m80_bosonicShuntS21 m80_bosonicShuntS11
  rw [m80_sq_div hden, m80_sq_div hden, m80_sq_neg,
      m80_div_add_div_same (sq Y_def) (4 * (G0 * Y_def)) (sq (2 * G0 + Y_def)),
      m80_div_add_div_same (sq (2 * G0)) (sq Y_def + 4 * (G0 * Y_def)) (sq (2 * G0 + Y_def))]
  have hsq_den : sq (2 * G0 + Y_def) ≠ 0 := mul_ne_zero hden hden
  have hnum : sq (2 * G0) + (sq Y_def + 4 * (G0 * Y_def)) = sq (2 * G0 + Y_def) := by
    unfold sq
    calc (2 * G0) * (2 * G0) + (Y_def * Y_def + 4 * (G0 * Y_def))
      _ = ((2 * G0) * (2 * G0) + 4 * (G0 * Y_def)) + Y_def * Y_def := by
            rw [add_comm (Y_def * Y_def) (4 * (G0 * Y_def)), add_assoc]
      _ = ((2 * G0) * (2 * G0) + (2 * 2) * (G0 * Y_def)) + Y_def * Y_def := by
            rw [← m80_two_mul_two]
      _ = ((2 * G0) * (2 * G0) + (2 * G0) * (2 * Y_def)) + Y_def * Y_def := by
            rw [mul_mul_mul_comm 2 2 G0 Y_def]
      _ = ((2 * G0) * (2 * G0) + ((2 * G0) * Y_def + (2 * G0) * Y_def)) + Y_def * Y_def := by
            rw [m80_two_mul Y_def, mul_add (2 * G0) Y_def Y_def]
      _ = (((2 * G0) * (2 * G0) + (2 * G0) * Y_def) +
            (Y_def * (2 * G0) + Y_def * Y_def)) := by
            rw [← add_assoc ((2 * G0) * (2 * G0)) ((2 * G0) * Y_def) ((2 * G0) * Y_def),
                add_assoc ((2 * G0) * (2 * G0) + (2 * G0) * Y_def) ((2 * G0) * Y_def)
                  (Y_def * Y_def),
                mul_comm (2 * G0) Y_def]
      _ = (2 * G0) * (2 * G0 + Y_def) + Y_def * (2 * G0 + Y_def) := by
            rw [← mul_add (2 * G0) (2 * G0) Y_def, ← mul_add Y_def (2 * G0) Y_def]
      _ = (2 * G0 + Y_def) * (2 * G0 + Y_def) :=
            (add_mul (2 * G0) Y_def (2 * G0 + Y_def)).symm
  rw [hnum]
  exact m80_div_self hsq_den

/-- **Flagship 1 (`invented_m80_bosonic_reciprocal_waveguide_impurity_backscattering_nogo`)**:
    On an ordinary bosonic reciprocal transmission line (`S^T = S`, `Θ^2 = +I`), placing ANY
    non-zero shunt defect admittance `Y_def ≠ 0` (with `2 * G_0 + Y_def ≠ 0`) produces strictly
    non-zero back-reflection `S_11 = - (Y_def / (2 * G_0 + Y_def)) ≠ 0`, and for `G_0 > 0, Y_def > 0`
    strictly degrades power transmission `sq S_21 < 1`. -/
theorem invented_m80_bosonic_reciprocal_waveguide_impurity_backscattering_nogo
    {G0 Y_def : F} :
    m80_mat2Transpose (m80_bosonicShuntScatter G0 Y_def) =
      m80_bosonicShuntScatter G0 Y_def ∧
    m80_bosonicShuntS11 G0 Y_def = -(Y_def / (2 * G0 + Y_def)) ∧
    (2 * G0 + Y_def ≠ 0 → Y_def ≠ 0 → m80_bosonicShuntS11 G0 Y_def ≠ 0) ∧
    ((0 : F) < G0 → (0 : F) < Y_def →
      m80_bosonicShuntS11 G0 Y_def ≠ 0 ∧
      (0 : F) < sq (m80_bosonicShuntS11 G0 Y_def) ∧
      sq (m80_bosonicShuntS21 G0 Y_def) < 1) := by
  refine ⟨rfl, m80_neg_div Y_def (2 * G0 + Y_def), ?_, ?_⟩
  · intro hden hY
    unfold m80_bosonicShuntS11
    have hny : -Y_def ≠ 0 := fun h0 => hY (eq_zero_of_neg_eq_zero h0)
    exact m80_div_ne_zero hny hden
  · intro hG0 hY
    have hden_pos : (0 : F) < 2 * G0 + Y_def :=
      add_pos (OrderedField.mul_pos two_pos hG0) hY
    have hden_ne : 2 * G0 + Y_def ≠ 0 := ne_of_gt hden_pos
    have hY_ne : Y_def ≠ 0 := ne_of_gt hY
    have hny : -Y_def ≠ 0 := fun h0 => hY_ne (eq_zero_of_neg_eq_zero h0)
    have hs11_ne : m80_bosonicShuntS11 G0 Y_def ≠ 0 := m80_div_ne_zero hny hden_ne
    have hs11_sq_pos : (0 : F) < sq (m80_bosonicShuntS11 G0 Y_def) :=
      sq_pos_of_ne_zero hs11_ne
    have hloss_pos : (0 : F) < (4 * (G0 * Y_def)) / sq (2 * G0 + Y_def) :=
      div_pos (OrderedField.mul_pos four_pos (OrderedField.mul_pos hG0 hY))
              (sq_pos_of_ne_zero hden_ne)
    have hgap_pos :
        (0 : F) < sq (m80_bosonicShuntS11 G0 Y_def) +
          (4 * (G0 * Y_def)) / sq (2 * G0 + Y_def) :=
      add_pos hs11_sq_pos hloss_pos
    have hs21_lt : sq (m80_bosonicShuntS21 G0 Y_def) < 1 :=
      m80_lt_of_add_pos hgap_pos (m80_bosonic_shunt_power_identity hden_ne)
    exact ⟨hs11_ne, hs11_sq_pos, hs21_lt⟩

/-! ### Part 3: Classical Symplectic Spin-`1/2` Kramers Operator `J_2` & Kramers Degeneracy -/

/-- Classical 2-wire cross-inverted symplectic Kramers operator `J_2 (u, v) = (-v, u)`
    synthesized by a passive `1:-1` differential transformer crossover. -/
def m80_J2Vec (w : m80_Vec2 F) : m80_Vec2 F :=
  ⟨-w.x2, w.x1⟩

/-- Matrix representation `[[0, -1], [1, 0]]` of the symplectic Kramers operator `J_2`. -/
def m80_J2Mat : m80_Mat2 F :=
  ⟨0, -1, 1, 0⟩

/-- **Flagship 2 (`invented_m80_classical_circuit_fermionic_spin_half_operator_synthesis`)**:
    Classical 2-wire transformer crossover `J_2 (u, v) = (-v, u)` (`[[0, -1], [1, 0]]`) realizes:
    1. Exact matrix-vector action `m80_mat2Apply m80_J2Mat ⟨u, v⟩ = ⟨-v, u⟩`,
    2. Fermionic spin-`1/2` time-reversal square `J_2 (J_2 (u, v)) = (-u, -v)` and `J_2^2 = -I_2`,
    3. Symplectic norm preservation `sq (-v) + sq u = sq u + sq v` (`J_2^T * J_2 = I_2`),
    4. Strict Kramers self-orthogonality `u * (-v) + v * u = 0` (`⟨ψ, Θ ψ⟩ = 0` identically). -/
theorem invented_m80_classical_circuit_fermionic_spin_half_operator_synthesis (u v : F) :
    m80_mat2Apply m80_J2Mat ⟨u, v⟩ = m80_J2Vec ⟨u, v⟩ ∧
    m80_J2Vec (m80_J2Vec ⟨u, v⟩) = ⟨-u, -v⟩ ∧
    m80_mat2Mul (m80_J2Mat (F := F)) m80_J2Mat = m80_mat2Neg m80_mat2Id ∧
    sq (-v) + sq u = sq u + sq v ∧
    m80_mat2Mul (m80_mat2Transpose (m80_J2Mat (F := F))) m80_J2Mat = m80_mat2Id ∧
    u * (-v) + v * u = 0 ∧
    m80_vec2Dot ⟨u, v⟩ (m80_J2Vec ⟨u, v⟩) = 0 := by
  have happ : m80_mat2Apply m80_J2Mat ⟨u, v⟩ = m80_J2Vec ⟨u, v⟩ := by
    apply m80_vec2_ext
    · show (0 : F) * u + (-1) * v = -v
      rw [zero_mul, zero_add, neg_mul, one_mul]
    · show (1 : F) * u + (0 : F) * v = u
      rw [one_mul, zero_mul, add_zero]
  have hsq_vec : m80_J2Vec (m80_J2Vec ⟨u, v⟩) = ⟨-u, -v⟩ := rfl
  have hsq_mat : m80_mat2Mul (m80_J2Mat (F := F)) m80_J2Mat = m80_mat2Neg m80_mat2Id := by
    apply m80_mat2_ext
    · show (0 : F) * 0 + (-1) * 1 = -(1 : F)
      rw [mul_zero, zero_add, mul_one]
    · show (0 : F) * (-1) + (-1) * 0 = -(0 : F)
      rw [zero_mul, mul_zero, add_zero, neg_zero (F := F)]
    · show (1 : F) * 0 + (0 : F) * 1 = -(0 : F)
      rw [mul_zero, zero_mul, add_zero, neg_zero (F := F)]
    · show (1 : F) * (-1) + (0 : F) * 0 = -(1 : F)
      rw [one_mul, mul_zero, add_zero]
  have hnorm : sq (-v) + sq u = sq u + sq v := by
    rw [m80_sq_neg, add_comm (sq v) (sq u)]
  have horth_mat : m80_mat2Mul (m80_mat2Transpose (m80_J2Mat (F := F))) m80_J2Mat = m80_mat2Id := by
    apply m80_mat2_ext
    · show (0 : F) * 0 + (1 : F) * 1 = 1
      rw [mul_zero, one_mul, zero_add]
    · show (0 : F) * (-1) + (1 : F) * 0 = 0
      rw [zero_mul, mul_zero, add_zero]
    · show (-1 : F) * 0 + (0 : F) * 1 = 0
      rw [mul_zero, zero_mul, add_zero]
    · show (-1 : F) * (-1) + (0 : F) * 0 = 1
      rw [neg_mul_neg, one_mul, mul_zero, add_zero]
  have hdot : u * (-v) + v * u = 0 := by
    rw [mul_neg, mul_comm v u, neg_add_cancel]
  exact ⟨happ, hsq_vec, hsq_mat, hnorm, horth_mat, hdot, hdot⟩

theorem m80_J2_scale_comm (c : F) (v : m80_Vec2 F) :
    m80_J2Vec (m80_vec2Scale c v) = m80_vec2Scale c (m80_J2Vec v) := by
  apply m80_vec2_ext
  · show -(c * v.x2) = c * (-v.x2)
    exact (mul_neg c v.x2).symm
  · rfl

theorem m80_vec2_normSq_pos_of_ne_zero {v : m80_Vec2 F} (hv : v ≠ m80_vec2Zero) :
    (0 : F) < m80_vec2NormSq v := by
  unfold m80_vec2NormSq
  cases OrderedField.lt_trichotomy v.x1 0 with
  | inl hlt1 =>
    have hne1 : v.x1 ≠ 0 := fun h0 => OrderedField.lt_irrefl 0 (h0 ▸ hlt1)
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hne1) (sq_nonneg v.x2)
  | inr hrest1 =>
    cases hrest1 with
    | inr hgt1 =>
      exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (ne_of_gt hgt1)) (sq_nonneg v.x2)
    | inl heq1 =>
      cases OrderedField.lt_trichotomy v.x2 0 with
      | inl hlt2 =>
        have hne2 : v.x2 ≠ 0 := fun h0 => OrderedField.lt_irrefl 0 (h0 ▸ hlt2)
        exact add_pos_of_nonneg_of_pos (sq_nonneg v.x1) (sq_pos_of_ne_zero hne2)
      | inr hrest2 =>
        cases hrest2 with
        | inr hgt2 =>
          exact add_pos_of_nonneg_of_pos (sq_nonneg v.x1) (sq_pos_of_ne_zero (ne_of_gt hgt2))
        | inl heq2 =>
          exfalso
          exact hv (m80_vec2_ext heq1 heq2)

theorem m80_kramers_pair_linear_independence {v : m80_Vec2 F} (hv : v ≠ m80_vec2Zero)
    {c1 c2 : F} (hlin : m80_vec2Add (m80_vec2Scale c1 v) (m80_vec2Scale c2 (m80_J2Vec v)) =
      m80_vec2Zero) :
    c1 = 0 ∧ c2 = 0 := by
  have heq1 : c1 * v.x1 + c2 * (-v.x2) = 0 := congrArg m80_Vec2.x1 hlin
  have heq2 : c1 * v.x2 + c2 * v.x1 = 0 := congrArg m80_Vec2.x2 hlin
  have hnorm_pos : (0 : F) < m80_vec2NormSq v := m80_vec2_normSq_pos_of_ne_zero hv
  have hnorm_ne : m80_vec2NormSq v ≠ 0 := ne_of_gt hnorm_pos
  have hc1_mul : c1 * m80_vec2NormSq v = 0 := by
    unfold m80_vec2NormSq sq
    calc c1 * (v.x1 * v.x1 + v.x2 * v.x2)
      _ = (c1 * v.x1) * v.x1 + (c1 * v.x2) * v.x2 := by
            rw [mul_add, ← mul_assoc c1 v.x1 v.x1, ← mul_assoc c1 v.x2 v.x2]
      _ = ((c1 * v.x1 + c2 * (-v.x2)) * v.x1) + ((c1 * v.x2 + c2 * v.x1) * v.x2) := by
            rw [add_mul (c1 * v.x1) (c2 * (-v.x2)) v.x1,
                add_mul (c1 * v.x2) (c2 * v.x1) v.x2,
                add_add_add_comm,
                mul_neg c2 v.x2, neg_mul (c2 * v.x2) v.x1,
                mul_assoc c2 v.x2 v.x1, mul_comm v.x2 v.x1, ← mul_assoc c2 v.x1 v.x2,
                neg_add_cancel ((c2 * v.x1) * v.x2), add_zero]
      _ = 0 := by rw [heq1, heq2, zero_mul, zero_mul, add_zero]
  have hc2_mul : c2 * m80_vec2NormSq v = 0 := by
    unfold m80_vec2NormSq sq
    calc c2 * (v.x1 * v.x1 + v.x2 * v.x2)
      _ = (c2 * v.x1) * v.x1 + (c2 * v.x2) * v.x2 := by
            rw [mul_add, ← mul_assoc c2 v.x1 v.x1, ← mul_assoc c2 v.x2 v.x2]
      _ = ((c1 * v.x2 + c2 * v.x1) * v.x1) - ((c1 * v.x1 + c2 * (-v.x2)) * v.x2) := by
            rw [add_mul (c1 * v.x2) (c2 * v.x1) v.x1,
                add_mul (c1 * v.x1) (c2 * (-v.x2)) v.x2,
                mul_neg c2 v.x2, neg_mul (c2 * v.x2) v.x2,
                sub_eq_add_neg ((c1 * v.x2) * v.x1 + (c2 * v.x1) * v.x1),
                neg_add ((c1 * v.x1) * v.x2) (-((c2 * v.x2) * v.x2)),
                neg_neg ((c2 * v.x2) * v.x2),
                add_add_add_comm,
                mul_assoc c1 v.x2 v.x1, mul_comm v.x2 v.x1, ← mul_assoc c1 v.x1 v.x2,
                add_neg_cancel ((c1 * v.x1) * v.x2), zero_add]
      _ = 0 := by rw [heq2, heq1, zero_mul, zero_mul, sub_self]
  have hc1 : c1 = 0 := by
    apply eq_of_mul_right_cancel hnorm_ne
    rw [hc1_mul, zero_mul]
  have hc2 : c2 = 0 := by
    apply eq_of_mul_right_cancel hnorm_ne
    rw [hc2_mul, zero_mul]
  exact ⟨hc1, hc2⟩

/-- `J_2` has no 1D real invariant subspace: for every non-zero state `v ≠ (0, 0)` and
    every scalar `alpha : F`, `J_2 v ≠ alpha • v`. -/
theorem m80_J2_no_parallel_eigenvector {v : m80_Vec2 F} (hv : v ≠ m80_vec2Zero) (alpha : F) :
    m80_J2Vec v ≠ m80_vec2Scale alpha v := by
  intro hpar
  have hlin :
      m80_vec2Add (m80_vec2Scale (-alpha) v) (m80_vec2Scale 1 (m80_J2Vec v)) = m80_vec2Zero := by
    apply m80_vec2_ext
    · show (-alpha) * v.x1 + (1 : F) * (m80_J2Vec v).x1 = 0
      rw [one_mul, hpar]
      show (-alpha) * v.x1 + alpha * v.x1 = 0
      rw [neg_mul, neg_add_cancel]
    · show (-alpha) * v.x2 + (1 : F) * (m80_J2Vec v).x2 = 0
      rw [one_mul, hpar]
      show (-alpha) * v.x2 + alpha * v.x2 = 0
      rw [neg_mul, neg_add_cancel]
  have hzero := m80_kramers_pair_linear_independence hv hlin
  exact m80_one_ne_zero hzero.2

/-- Exact characterization of `2×2` circuit operators commuting with `J_2`:
    `A * J_2 = J_2 * A ↔ A.m11 = A.m22 ∧ A.m12 = -A.m21`. -/
theorem m80_mat2_commutes_with_J2_iff (A : m80_Mat2 F) :
    m80_mat2Mul A m80_J2Mat = m80_mat2Mul m80_J2Mat A ↔
      (A.m11 = A.m22 ∧ A.m12 = -A.m21) := by
  constructor
  · intro hcomm
    have h11 : A.m11 * 0 + A.m12 * 1 = (0 : F) * A.m11 + (-1) * A.m21 :=
      congrArg m80_Mat2.m11 hcomm
    have h12 : A.m11 * (-1) + A.m12 * 0 = (0 : F) * A.m12 + (-1) * A.m22 :=
      congrArg m80_Mat2.m12 hcomm
    rw [mul_zero, zero_add, mul_one, zero_mul, zero_add, neg_mul, one_mul] at h11
    rw [mul_neg, mul_one, mul_zero, add_zero, zero_mul, zero_add, neg_mul, one_mul] at h12
    have hdiag : A.m11 = A.m22 := by
      calc A.m11
        _ = -(-A.m11) := (neg_neg A.m11).symm
        _ = -(-A.m22) := by rw [h12]
        _ = A.m22 := neg_neg A.m22
    exact ⟨hdiag, h11⟩
  · intro hcond
    apply m80_mat2_ext
    · show A.m11 * 0 + A.m12 * 1 = (0 : F) * A.m11 + (-1) * A.m21
      rw [mul_zero, zero_add, mul_one, zero_mul, zero_add, neg_mul, one_mul, hcond.2]
    · show A.m11 * (-1) + A.m12 * 0 = (0 : F) * A.m12 + (-1) * A.m22
      rw [mul_neg, mul_one, mul_zero, add_zero, zero_mul, zero_add, neg_mul, one_mul, hcond.1]
    · show A.m21 * 0 + A.m22 * 1 = (1 : F) * A.m11 + (0 : F) * A.m21
      rw [mul_zero, zero_add, mul_one, one_mul, zero_mul, add_zero, hcond.1]
    · show A.m21 * (-1) + A.m22 * 0 = (1 : F) * A.m12 + (0 : F) * A.m22
      rw [mul_neg, mul_one, mul_zero, add_zero, one_mul, zero_mul, add_zero, hcond.2]

/-- **Flagship 3 (`invented_m80_kramers_degeneracy_no_nondegenerate_eigenstate_theorem`)**:
    **Algebraic Kramers Degeneracy Theorem**: For ANY homogeneous linear circuit operator
    `H : m80_Vec2 F → m80_Vec2 F` commuting with `J_2` (`H ∘ J_2 = J_2 ∘ H`), if `v ≠ (0, 0)`
    is an eigenmode with eigenvalue `lam` (`H v = lam • v`), then:
    1. `J_2 v` is ALSO an eigenmode with the EXACT SAME eigenvalue `lam`,
    2. `v` and `J_2 v` are strictly orthogonal (`⟨v, J_2 v⟩ = 0`),
    3. `det [v, J_2 v] = sq v_1 + sq v_2 > 0` (`(v, J_2 v)` are strictly linearly independent
       and `J_2 v` is never parallel to `v`). -/
theorem invented_m80_kramers_degeneracy_no_nondegenerate_eigenstate_theorem
    (H : m80_Vec2 F → m80_Vec2 F)
    (h_comm : ∀ w : m80_Vec2 F, H (m80_J2Vec w) = m80_J2Vec (H w))
    {v : m80_Vec2 F} {lam : F}
    (hv_ne : v ≠ m80_vec2Zero)
    (h_eig : H v = m80_vec2Scale lam v) :
    H (m80_J2Vec v) = m80_vec2Scale lam (m80_J2Vec v) ∧
    m80_vec2Dot v (m80_J2Vec v) = 0 ∧
    m80_det2Cols v (m80_J2Vec v) = sq v.x1 + sq v.x2 ∧
    (0 : F) < m80_det2Cols v (m80_J2Vec v) ∧
    (∀ c1 c2 : F,
      m80_vec2Add (m80_vec2Scale c1 v) (m80_vec2Scale c2 (m80_J2Vec v)) = m80_vec2Zero →
      c1 = 0 ∧ c2 = 0) := by
  have heig_partner : H (m80_J2Vec v) = m80_vec2Scale lam (m80_J2Vec v) := by
    rw [h_comm v, h_eig, m80_J2_scale_comm]
  have horth : m80_vec2Dot v (m80_J2Vec v) = 0 :=
    (invented_m80_classical_circuit_fermionic_spin_half_operator_synthesis v.x1 v.x2).2.2.2.2.2.2
  have hdet : m80_det2Cols v (m80_J2Vec v) = sq v.x1 + sq v.x2 := by
    unfold m80_det2Cols m80_J2Vec sq
    rw [sub_eq_add_neg, mul_neg, neg_neg]
  have hdet_pos : (0 : F) < m80_det2Cols v (m80_J2Vec v) := by
    rw [hdet]
    exact m80_vec2_normSq_pos_of_ne_zero hv_ne
  exact ⟨heig_partner, horth, hdet, hdet_pos,
         fun _ _ hlin => m80_kramers_pair_linear_independence hv_ne hlin⟩

/-! ### Part 4: Exact Zero-Backscattering Theorem (`S_11 = S_22 = 0`, `sq S_21 = 1`) -/

def m80_IsKramersSkewSymmetric2 (S : m80_Mat2 F) : Prop :=
  m80_mat2Transpose S = m80_mat2Neg S

def m80_IsLosslessOrthogonal2 (S : m80_Mat2 F) : Prop :=
  m80_mat2Mul (m80_mat2Transpose S) S = m80_mat2Id

/-- First-principles derivation of `S^T = -S` from helical Kramers wave time-reversal duality:
    if `S` is lossless (`S^T * S = I_2`) and for every wave pair `(a, b = S a)` the Kramers
    time-reversed wave pair `(a' = -b, b' = a)` also satisfies `b' = S a'`, then `S^T = -S`. -/
theorem m80_helical_tr_wave_duality_implies_skew_symmetric
    {S : m80_Mat2 F}
    (h_lossless : m80_IsLosslessOrthogonal2 S)
    (h_tr_wave : ∀ a : m80_Vec2 F, m80_mat2Apply S (m80_vec2Neg (m80_mat2Apply S a)) = a) :
    m80_IsKramersSkewSymmetric2 S := by
  have he1 := h_tr_wave ⟨1, 0⟩
  have he2 := h_tr_wave ⟨0, 1⟩
  have hs2_11 : S.m11 * S.m11 + S.m12 * S.m21 = -1 := by
    have h1 : S.m11 * (-(S.m11 * 1 + S.m12 * 0)) + S.m12 * (-(S.m21 * 1 + S.m22 * 0)) = 1 :=
      congrArg m80_Vec2.x1 he1
    rw [mul_one, mul_zero, add_zero, mul_one, mul_zero, add_zero,
        mul_neg, mul_neg, ← neg_add] at h1
    have hn := congrArg Neg.neg h1
    rw [neg_neg] at hn
    exact hn
  have hs2_21 : S.m21 * S.m11 + S.m22 * S.m21 = 0 := by
    have h1 : S.m21 * (-(S.m11 * 1 + S.m12 * 0)) + S.m22 * (-(S.m21 * 1 + S.m22 * 0)) = 0 :=
      congrArg m80_Vec2.x2 he1
    rw [mul_one, mul_zero, add_zero, mul_one, mul_zero, add_zero,
        mul_neg, mul_neg, ← neg_add] at h1
    exact eq_zero_of_neg_eq_zero h1
  have hs2_12 : S.m11 * S.m12 + S.m12 * S.m22 = 0 := by
    have h2 : S.m11 * (-(S.m11 * 0 + S.m12 * 1)) + S.m12 * (-(S.m21 * 0 + S.m22 * 1)) = 0 :=
      congrArg m80_Vec2.x1 he2
    rw [mul_zero, zero_add, mul_one, mul_zero, zero_add, mul_one,
        mul_neg, mul_neg, ← neg_add] at h2
    exact eq_zero_of_neg_eq_zero h2
  have hs2_22 : S.m21 * S.m12 + S.m22 * S.m22 = -1 := by
    have h2 : S.m21 * (-(S.m11 * 0 + S.m12 * 1)) + S.m22 * (-(S.m21 * 0 + S.m22 * 1)) = 1 :=
      congrArg m80_Vec2.x2 he2
    rw [mul_zero, zero_add, mul_one, mul_zero, zero_add, mul_one,
        mul_neg, mul_neg, ← neg_add] at h2
    have hn := congrArg Neg.neg h2
    rw [neg_neg] at hn
    exact hn
  have hS2 : m80_mat2Mul S S = m80_mat2Neg m80_mat2Id := by
    apply m80_mat2_ext
    · exact hs2_11
    · show S.m11 * S.m12 + S.m12 * S.m22 = -(0 : F)
      rw [hs2_12, neg_zero (F := F)]
    · show S.m21 * S.m11 + S.m22 * S.m21 = -(0 : F)
      rw [hs2_21, neg_zero (F := F)]
    · exact hs2_22
  have hmul_assoc2 :
      m80_mat2Mul (m80_mat2Mul (m80_mat2Transpose S) S) S =
      m80_mat2Mul (m80_mat2Transpose S) (m80_mat2Mul S S) := by
    apply m80_mat2_ext
    · show (S.m11 * S.m11 + S.m21 * S.m21) * S.m11 +
           (S.m11 * S.m12 + S.m21 * S.m22) * S.m21 =
           S.m11 * (S.m11 * S.m11 + S.m12 * S.m21) +
           S.m21 * (S.m21 * S.m11 + S.m22 * S.m21)
      rw [add_mul, add_mul, mul_add, mul_add,
          mul_assoc S.m11 S.m11 S.m11, mul_assoc S.m11 S.m12 S.m21,
          mul_assoc S.m21 S.m21 S.m11, mul_assoc S.m21 S.m22 S.m21,
          add_add_add_comm]
    · show (S.m11 * S.m11 + S.m21 * S.m21) * S.m12 +
           (S.m11 * S.m12 + S.m21 * S.m22) * S.m22 =
           S.m11 * (S.m11 * S.m12 + S.m12 * S.m22) +
           S.m21 * (S.m21 * S.m12 + S.m22 * S.m22)
      rw [add_mul, add_mul, mul_add, mul_add,
          mul_assoc S.m11 S.m11 S.m12, mul_assoc S.m11 S.m12 S.m22,
          mul_assoc S.m21 S.m21 S.m12, mul_assoc S.m21 S.m22 S.m22,
          add_add_add_comm]
    · show (S.m12 * S.m11 + S.m22 * S.m21) * S.m11 +
           (S.m12 * S.m12 + S.m22 * S.m22) * S.m21 =
           S.m12 * (S.m11 * S.m11 + S.m12 * S.m21) +
           S.m22 * (S.m21 * S.m11 + S.m22 * S.m21)
      rw [add_mul, add_mul, mul_add, mul_add,
          mul_assoc S.m12 S.m11 S.m11, mul_assoc S.m12 S.m12 S.m21,
          mul_assoc S.m22 S.m21 S.m11, mul_assoc S.m22 S.m22 S.m21,
          add_add_add_comm]
    · show (S.m12 * S.m11 + S.m22 * S.m21) * S.m12 +
           (S.m12 * S.m12 + S.m22 * S.m22) * S.m22 =
           S.m12 * (S.m11 * S.m12 + S.m12 * S.m22) +
           S.m22 * (S.m21 * S.m12 + S.m22 * S.m22)
      rw [add_mul, add_mul, mul_add, mul_add,
          mul_assoc S.m12 S.m11 S.m12, mul_assoc S.m12 S.m12 S.m22,
          mul_assoc S.m22 S.m21 S.m12, mul_assoc S.m22 S.m22 S.m22,
          add_add_add_comm]
  unfold m80_IsLosslessOrthogonal2 at h_lossless
  rw [h_lossless, hS2] at hmul_assoc2
  have hlhs : m80_mat2Mul m80_mat2Id S = S := by
    apply m80_mat2_ext
    · show (1 : F) * S.m11 + 0 * S.m21 = S.m11
      rw [one_mul, zero_mul, add_zero]
    · show (1 : F) * S.m12 + 0 * S.m22 = S.m12
      rw [one_mul, zero_mul, add_zero]
    · show (0 : F) * S.m11 + 1 * S.m21 = S.m21
      rw [zero_mul, one_mul, zero_add]
    · show (0 : F) * S.m12 + 1 * S.m22 = S.m22
      rw [zero_mul, one_mul, zero_add]
  have hrhs : m80_mat2Mul (m80_mat2Transpose S) (m80_mat2Neg m80_mat2Id) =
      m80_mat2Neg (m80_mat2Transpose S) := by
    apply m80_mat2_ext
    · show S.m11 * (-1) + S.m21 * (-(0 : F)) = -S.m11
      rw [neg_zero, mul_zero, add_zero, mul_neg, mul_one]
    · show S.m11 * (-(0 : F)) + S.m21 * (-1) = -S.m21
      rw [neg_zero, mul_zero, zero_add, mul_neg, mul_one]
    · show S.m12 * (-1) + S.m22 * (-(0 : F)) = -S.m12
      rw [neg_zero, mul_zero, add_zero, mul_neg, mul_one]
    · show S.m12 * (-(0 : F)) + S.m22 * (-1) = -S.m22
      rw [neg_zero, mul_zero, zero_add, mul_neg, mul_one]
  rw [hlhs, hrhs] at hmul_assoc2
  have h11 : S.m11 = -S.m11 := congrArg m80_Mat2.m11 hmul_assoc2
  have h12 : S.m12 = -S.m21 := congrArg m80_Mat2.m12 hmul_assoc2
  have h21 : S.m21 = -S.m12 := congrArg m80_Mat2.m21 hmul_assoc2
  have h22 : S.m22 = -S.m22 := congrArg m80_Mat2.m22 hmul_assoc2
  exact m80_mat2_ext h11 h21 h12 h22

theorem m80_kramers_scatter_diagonal_zero {S : m80_Mat2 F}
    (h_skew : m80_IsKramersSkewSymmetric2 S) :
    S.m11 = 0 ∧ S.m22 = 0 ∧ S.m12 = -S.m21 ∧ S.m21 = -S.m12 := by
  unfold m80_IsKramersSkewSymmetric2 at h_skew
  have h11 : S.m11 = -S.m11 := congrArg m80_Mat2.m11 h_skew
  have h12 : S.m21 = -S.m12 := congrArg m80_Mat2.m12 h_skew
  have h21 : S.m12 = -S.m21 := congrArg m80_Mat2.m21 h_skew
  have h22 : S.m22 = -S.m22 := congrArg m80_Mat2.m22 h_skew
  exact ⟨m80_eq_zero_of_eq_neg_self h11, m80_eq_zero_of_eq_neg_self h22, h21, h12⟩

/-- **Flagship 4 (`invented_m80_helical_kramers_edge_exact_zero_backscattering_theorem`)**:
    **Exact Helical Kramers Zero-Backscattering Theorem**:
    For ANY 2-port helical Kramers scatterer `S = [[s11, s12], [s21, s22]]`, Fermionic
    Time-Reversal Symmetry `S^T = -S` combined with lossless wave power conservation `S^T * S = I_2`
    forces:
    1. `S.m11 = 0` AND `S.m22 = 0` IDENTICALLY (zero back-reflection at both ports!), AND
    2. `sq S.m21 = 1` AND `sq S.m12 = 1` (`100%` reflectionless power transmission across the defect!). -/
theorem invented_m80_helical_kramers_edge_exact_zero_backscattering_theorem
    {S : m80_Mat2 F}
    (h_skew : m80_IsKramersSkewSymmetric2 S)
    (h_lossless : m80_IsLosslessOrthogonal2 S) :
    S.m11 = 0 ∧ S.m22 = 0 ∧ S.m12 = -S.m21 ∧ sq S.m21 = 1 ∧ sq S.m12 = 1 := by
  have hdiag := m80_kramers_scatter_diagonal_zero h_skew
  unfold m80_IsLosslessOrthogonal2 at h_lossless
  have hnorm1 : S.m11 * S.m11 + S.m21 * S.m21 = 1 := congrArg m80_Mat2.m11 h_lossless
  have hnorm2 : S.m12 * S.m12 + S.m22 * S.m22 = 1 := congrArg m80_Mat2.m22 h_lossless
  rw [hdiag.1, mul_zero, zero_add] at hnorm1
  rw [hdiag.2.1, mul_zero, add_zero] at hnorm2
  exact ⟨hdiag.1, hdiag.2.1, hdiag.2.2.1, hnorm1, hnorm2⟩

theorem m80_kramers_scatter_square_eq_neg_id
    {S : m80_Mat2 F}
    (h_skew : m80_IsKramersSkewSymmetric2 S)
    (h_lossless : m80_IsLosslessOrthogonal2 S) :
    m80_mat2Mul S S = m80_mat2Neg m80_mat2Id := by
  have hz := invented_m80_helical_kramers_edge_exact_zero_backscattering_theorem h_skew h_lossless
  have hsq : S.m21 * S.m21 = 1 := hz.2.2.2.1
  apply m80_mat2_ext
  · show S.m11 * S.m11 + S.m12 * S.m21 = -1
    rw [hz.1, hz.2.2.1, mul_zero, zero_add, neg_mul, hsq]
  · show S.m11 * S.m12 + S.m12 * S.m22 = -(0 : F)
    rw [hz.1, hz.2.1, zero_mul, mul_zero, add_zero, neg_zero (F := F)]
  · show S.m21 * S.m11 + S.m22 * S.m21 = -(0 : F)
    rw [hz.1, hz.2.1, mul_zero, zero_mul, add_zero, neg_zero (F := F)]
  · show S.m21 * S.m12 + S.m22 * S.m22 = -1
    rw [hz.2.1, hz.2.2.1, mul_zero, add_zero, mul_neg, hsq]

/-! ### Part 5: Symplectic Redheffer Star-Product Cascade & `K`-Defect Absence of Localization -/

/-- Standard unsigned-basis 2-port Redheffer star product (`a_{1,B} = b_{2,A}`, `a_{2,A} = b_{1,B}`). -/
def m80_redhefferStarUnsigned (SA SB : m80_Mat2 F) : m80_Mat2 F :=
  let denom := 1 - SA.m22 * SB.m11
  ⟨SA.m11 + (SA.m12 * SB.m11 * SA.m21) / denom,
   (SA.m12 * SB.m12) / denom,
   (SB.m21 * SA.m21) / denom,
   SB.m22 + (SB.m21 * SA.m22 * SB.m12) / denom⟩

/-- Symplectic gauge map `S = S_unsigned * diag(1, -1)` transforming unsigned Kramers scatterers
    (`D S_u^T D = -S_u`) into the canonical skew-symmetric Kramers gauge (`S^T = -S`). -/
def m80_kramersGaugeToSkew (Su : m80_Mat2 F) : m80_Mat2 F :=
  ⟨Su.m11, -Su.m12, Su.m21, -Su.m22⟩

/-- Canonical skew-symmetric Kramers-gauge Redheffer star product (`a_{1,B} = b_{2,A}`,
    `a_{2,A} = -b_{1,B}`, corresponding to `Port 1: (+right_↑, +left_↓)`,
    `Port 2: (-left_↓, +right_↑)` where `Θ` maps `(a, b) ↦ (-b, a)` uniformly at both ports). -/
def m80_kramersRedhefferStar (SA SB : m80_Mat2 F) : m80_Mat2 F :=
  let denom := 1 + SA.m22 * SB.m11
  ⟨SA.m11 - (SA.m12 * SB.m11 * SA.m21) / denom,
   (-(SA.m12 * SB.m12)) / denom,
   (SB.m21 * SA.m21) / denom,
   SB.m22 - (SB.m21 * SA.m22 * SB.m12) / denom⟩

/-- Ideal zero-defect helical Kramers wire segment (`S = J_2 = [[0, -1], [1, 0]]`),
    which acts as the exact monoid identity of `m80_kramersRedhefferStar`. -/
def m80_identityKramersScatter : m80_Mat2 F :=
  m80_J2Mat

theorem m80_identity_kramers_is_lossless_skew :
    m80_IsKramersSkewSymmetric2 (m80_identityKramersScatter (F := F)) ∧
    m80_IsLosslessOrthogonal2 (m80_identityKramersScatter (F := F)) := by
  refine ⟨?_, ?_⟩
  · apply m80_mat2_ext
    · show (0 : F) = -(0 : F)
      exact (neg_zero (F := F)).symm
    · show (1 : F) = -(-1 : F)
      exact (neg_neg (1 : F)).symm
    · rfl
    · show (0 : F) = -(0 : F)
      exact (neg_zero (F := F)).symm
  · unfold m80_IsLosslessOrthogonal2 m80_identityKramersScatter
    exact (invented_m80_classical_circuit_fermionic_spin_half_operator_synthesis
      (0 : F) (0 : F)).2.2.2.2.1

/-- First-principles wave-continuity derivation of `m80_kramersRedhefferStar`:
    connecting `b_A = S_A a_A` and `b_B = S_B a_B` via Kramers-gauge junction continuity
    `a_{1,B} = b_{2,A}` and `a_{2,A} = -b_{1,B}` yields `(b_{1,A}, b_{2,B}) = S_{AB} (a_{1,A}, a_{2,B})`. -/
theorem m80_kramers_redheffer_interconnect_derivation
    {SA SB : m80_Mat2 F} {aA bA aB bB : m80_Vec2 F}
    (h_SA : bA = m80_mat2Apply SA aA)
    (h_SB : bB = m80_mat2Apply SB aB)
    (h_fwd : aB.x1 = bA.x2)
    (h_bwd : aA.x2 = -bB.x1)
    (h_s22A : SA.m22 = 0)
    (h_s11B : SB.m11 = 0) :
    (⟨bA.x1, bB.x2⟩ : m80_Vec2 F) =
      m80_mat2Apply (m80_kramersRedhefferStar SA SB) ⟨aA.x1, aB.x2⟩ := by
  have hbA2 : bA.x2 = SA.m21 * aA.x1 := by
    rw [congrArg m80_Vec2.x2 h_SA]
    show SA.m21 * aA.x1 + SA.m22 * aA.x2 = SA.m21 * aA.x1
    rw [h_s22A, zero_mul, add_zero]
  have hbB1 : bB.x1 = SB.m12 * aB.x2 := by
    rw [congrArg m80_Vec2.x1 h_SB]
    show SB.m11 * aB.x1 + SB.m12 * aB.x2 = SB.m12 * aB.x2
    rw [h_s11B, zero_mul, zero_add]
  have hout1 : bA.x1 = SA.m11 * aA.x1 + (-(SA.m12 * SB.m12)) * aB.x2 := by
    rw [congrArg m80_Vec2.x1 h_SA]
    show SA.m11 * aA.x1 + SA.m12 * aA.x2 = SA.m11 * aA.x1 + (-(SA.m12 * SB.m12)) * aB.x2
    rw [h_bwd, hbB1, mul_neg, ← mul_assoc SA.m12 SB.m12 aB.x2, neg_mul]
  have hout2 : bB.x2 = (SB.m21 * SA.m21) * aA.x1 + SB.m22 * aB.x2 := by
    rw [congrArg m80_Vec2.x2 h_SB]
    show SB.m21 * aB.x1 + SB.m22 * aB.x2 = (SB.m21 * SA.m21) * aA.x1 + SB.m22 * aB.x2
    rw [h_fwd, hbA2, mul_assoc]
  have hden1 : 1 + SA.m22 * SB.m11 = 1 := by
    rw [h_s22A, zero_mul, add_zero]
  have hdiv1 : ∀ x : F, x / (1 : F) = x := by
    intro x
    rw [div_eq_mul_inv, ← one_mul (inv (1 : F)), mul_inv_cancel m80_one_ne_zero, mul_one]
  apply m80_vec2_ext
  · show bA.x1 =
      (SA.m11 - (SA.m12 * SB.m11 * SA.m21) / (1 + SA.m22 * SB.m11)) * aA.x1 +
      ((-(SA.m12 * SB.m12)) / (1 + SA.m22 * SB.m11)) * aB.x2
    rw [hden1, h_s11B, mul_zero, zero_mul, div_eq_mul_inv (0 : F) 1, zero_mul, sub_zero,
        hdiv1, hout1]
  · show bB.x2 =
      ((SB.m21 * SA.m21) / (1 + SA.m22 * SB.m11)) * aA.x1 +
      (SB.m22 - (SB.m21 * SA.m22 * SB.m12) / (1 + SA.m22 * SB.m11)) * aB.x2
    rw [hden1, h_s22A, mul_zero, zero_mul, div_eq_mul_inv (0 : F) 1, zero_mul, sub_zero,
        hdiv1, hout2]

/-- Exact gauge homomorphism between `m80_redhefferStarUnsigned` and `m80_kramersRedhefferStar`. -/
theorem m80_kramers_redheffer_gauge_homomorphism (SAu SBu : m80_Mat2 F) :
    m80_kramersGaugeToSkew (m80_redhefferStarUnsigned SAu SBu) =
      m80_kramersRedhefferStar (m80_kramersGaugeToSkew SAu) (m80_kramersGaugeToSkew SBu) := by
  have hden : 1 + (-SAu.m22) * SBu.m11 = 1 - SAu.m22 * SBu.m11 := by
    rw [neg_mul, ← sub_eq_add_neg]
  apply m80_mat2_ext
  · show SAu.m11 + (SAu.m12 * SBu.m11 * SAu.m21) / (1 - SAu.m22 * SBu.m11) =
         SAu.m11 - ((-SAu.m12) * SBu.m11 * SAu.m21) / (1 + (-SAu.m22) * SBu.m11)
    rw [hden, neg_mul, neg_mul, m80_neg_div,
        sub_eq_add_neg SAu.m11 (-((SAu.m12 * SBu.m11 * SAu.m21) / (1 - SAu.m22 * SBu.m11))),
        neg_neg]
  · show -((SAu.m12 * SBu.m12) / (1 - SAu.m22 * SBu.m11)) =
         (-((-SAu.m12) * (-SBu.m12))) / (1 + (-SAu.m22) * SBu.m11)
    rw [hden, neg_mul_neg, m80_neg_div]
  · show (SBu.m21 * SAu.m21) / (1 - SAu.m22 * SBu.m11) =
         (SBu.m21 * SAu.m21) / (1 + (-SAu.m22) * SBu.m11)
    rw [hden]
  · show -(SBu.m22 + (SBu.m21 * SAu.m22 * SBu.m12) / (1 - SAu.m22 * SBu.m11)) =
         (-SBu.m22) - (SBu.m21 * (-SAu.m22) * (-SBu.m12)) / (1 + (-SAu.m22) * SBu.m11)
    rw [hden, mul_neg SBu.m21 SAu.m22, neg_mul_neg, neg_add, ← sub_eq_add_neg (-SBu.m22)]

/-- **Flagship 5 (`invented_m80_redheffer_star_product_preserves_kramers_skew_unitarity`)**:
    **Absence of Anderson Localization Across Disordered Kramers Cascades**:
    Given ANY two lossless helical Kramers scatterers `S_A` and `S_B` (`S_A^T = -S_A`,
    `S_A^T S_A = I_2`, `S_B^T = -S_B`, `S_B^T S_B = I_2`), their Fabry–Pérot cavity denominator
    has zero singularity (`1 - S_A.m22 * S_B.m11 = 1 ≠ 0` and `1 + S_A.m22 * S_B.m11 = 1 ≠ 0`),
    and their Kramers Redheffer star-product cascade `S_{AB}` satisfies:
    `S_{AB}.m11 = 0`, `S_{AB}.m22 = 0`, `S_{AB}.m21 = S_B.m21 * S_A.m21`,
    `S_{AB}.m12 = -(S_A.m12 * S_B.m12) = -S_{AB}.m21`, `S_{AB}^T = -S_{AB}`,
    `S_{AB}^T * S_{AB} = I_2`, and `sq S_{AB}.m21 = 1`. -/
theorem invented_m80_redheffer_star_product_preserves_kramers_skew_unitarity
    {SA SB : m80_Mat2 F}
    (hA_skew : m80_IsKramersSkewSymmetric2 SA)
    (hA_loss : m80_IsLosslessOrthogonal2 SA)
    (hB_skew : m80_IsKramersSkewSymmetric2 SB)
    (hB_loss : m80_IsLosslessOrthogonal2 SB) :
    1 - SA.m22 * SB.m11 = 1 ∧
    (1 - SA.m22 * SB.m11) ≠ 0 ∧
    (m80_kramersRedhefferStar SA SB).m11 = 0 ∧
    (m80_kramersRedhefferStar SA SB).m22 = 0 ∧
    (m80_kramersRedhefferStar SA SB).m21 = SB.m21 * SA.m21 ∧
    (m80_kramersRedhefferStar SA SB).m12 = -(SA.m12 * SB.m12) ∧
    (m80_kramersRedhefferStar SA SB).m12 = -(m80_kramersRedhefferStar SA SB).m21 ∧
    m80_IsKramersSkewSymmetric2 (m80_kramersRedhefferStar SA SB) ∧
    m80_IsLosslessOrthogonal2 (m80_kramersRedhefferStar SA SB) ∧
    sq (m80_kramersRedhefferStar SA SB).m21 = 1 := by
  have hA := invented_m80_helical_kramers_edge_exact_zero_backscattering_theorem hA_skew hA_loss
  have hB := invented_m80_helical_kramers_edge_exact_zero_backscattering_theorem hB_skew hB_loss
  have hdiv1 : ∀ x : F, x / (1 : F) = x := by
    intro x
    rw [div_eq_mul_inv, ← one_mul (inv (1 : F)), mul_inv_cancel m80_one_ne_zero, mul_one]
  have hfp : 1 - SA.m22 * SB.m11 = 1 := by
    rw [hA.2.1, zero_mul, sub_zero]
  have hdenp : 1 + SA.m22 * SB.m11 = 1 := by
    rw [hA.2.1, zero_mul, add_zero]
  have hfp_ne : (1 - SA.m22 * SB.m11) ≠ 0 := by
    rw [hfp]
    exact m80_one_ne_zero
  have hs11 : (m80_kramersRedhefferStar SA SB).m11 = 0 := by
    show SA.m11 - (SA.m12 * SB.m11 * SA.m21) / (1 + SA.m22 * SB.m11) = 0
    rw [hdenp, hA.1, hB.1, mul_zero, zero_mul, hdiv1, sub_self]
  have hs22 : (m80_kramersRedhefferStar SA SB).m22 = 0 := by
    show SB.m22 - (SB.m21 * SA.m22 * SB.m12) / (1 + SA.m22 * SB.m11) = 0
    rw [hdenp, hB.2.1, hA.2.1, mul_zero, zero_mul, hdiv1, sub_self]
  have hs21 : (m80_kramersRedhefferStar SA SB).m21 = SB.m21 * SA.m21 := by
    show (SB.m21 * SA.m21) / (1 + SA.m22 * SB.m11) = SB.m21 * SA.m21
    rw [hdenp, hdiv1]
  have hs12 : (m80_kramersRedhefferStar SA SB).m12 = -(SA.m12 * SB.m12) := by
    show (-(SA.m12 * SB.m12)) / (1 + SA.m22 * SB.m11) = -(SA.m12 * SB.m12)
    rw [hdenp, hdiv1]
  have hs12_neg :
      (m80_kramersRedhefferStar SA SB).m12 = -(m80_kramersRedhefferStar SA SB).m21 := by
    rw [hs12, hs21, hA.2.2.1, hB.2.2.1, neg_mul_neg, mul_comm SA.m21 SB.m21]
  have hsq21 : sq (m80_kramersRedhefferStar SA SB).m21 = 1 := by
    rw [hs21, m80_sq_mul, hB.2.2.2.1, hA.2.2.2.1, one_mul]
  have hskewAB : m80_IsKramersSkewSymmetric2 (m80_kramersRedhefferStar SA SB) := by
    apply m80_mat2_ext
    · show (m80_kramersRedhefferStar SA SB).m11 = -(m80_kramersRedhefferStar SA SB).m11
      rw [hs11, neg_zero (F := F)]
    · show (m80_kramersRedhefferStar SA SB).m21 = -(m80_kramersRedhefferStar SA SB).m12
      rw [hs12_neg, neg_neg]
    · show (m80_kramersRedhefferStar SA SB).m12 = -(m80_kramersRedhefferStar SA SB).m21
      exact hs12_neg
    · show (m80_kramersRedhefferStar SA SB).m22 = -(m80_kramersRedhefferStar SA SB).m22
      rw [hs22, neg_zero (F := F)]
  have hlossAB : m80_IsLosslessOrthogonal2 (m80_kramersRedhefferStar SA SB) := by
    have hsq_raw : (m80_kramersRedhefferStar SA SB).m21 *
        (m80_kramersRedhefferStar SA SB).m21 = 1 := hsq21
    apply m80_mat2_ext
    · show (m80_kramersRedhefferStar SA SB).m11 * (m80_kramersRedhefferStar SA SB).m11 +
           (m80_kramersRedhefferStar SA SB).m21 * (m80_kramersRedhefferStar SA SB).m21 = 1
      rw [hs11, mul_zero, zero_add, hsq_raw]
    · show (m80_kramersRedhefferStar SA SB).m11 * (m80_kramersRedhefferStar SA SB).m12 +
           (m80_kramersRedhefferStar SA SB).m21 * (m80_kramersRedhefferStar SA SB).m22 = 0
      rw [hs11, hs22, zero_mul, mul_zero, add_zero]
    · show (m80_kramersRedhefferStar SA SB).m12 * (m80_kramersRedhefferStar SA SB).m11 +
           (m80_kramersRedhefferStar SA SB).m22 * (m80_kramersRedhefferStar SA SB).m21 = 0
      rw [hs11, hs22, mul_zero, zero_mul, add_zero]
    · show (m80_kramersRedhefferStar SA SB).m12 * (m80_kramersRedhefferStar SA SB).m12 +
           (m80_kramersRedhefferStar SA SB).m22 * (m80_kramersRedhefferStar SA SB).m22 = 1
      rw [hs22, hs12_neg, mul_zero, add_zero, neg_mul_neg, hsq_raw]
  exact ⟨hfp, hfp_ne, hs11, hs22, hs21, hs12, hs12_neg, hskewAB, hlossAB, hsq21⟩

theorem m80_kramers_redheffer_left_id {S : m80_Mat2 F}
    (h_skew : m80_IsKramersSkewSymmetric2 S)
    (h_loss : m80_IsLosslessOrthogonal2 S) :
    m80_kramersRedhefferStar m80_identityKramersScatter S = S := by
  have hid := m80_identity_kramers_is_lossless_skew (F := F)
  have hstar := invented_m80_redheffer_star_product_preserves_kramers_skew_unitarity
    hid.1 hid.2 h_skew h_loss
  have hS := invented_m80_helical_kramers_edge_exact_zero_backscattering_theorem h_skew h_loss
  apply m80_mat2_ext
  · rw [hstar.2.2.1, hS.1]
  · rw [hstar.2.2.2.2.2.2.1, hstar.2.2.2.2.1]
    show -(S.m21 * 1) = S.m12
    rw [mul_one, hS.2.2.1]
  · rw [hstar.2.2.2.2.1]
    exact mul_one S.m21
  · rw [hstar.2.2.2.1, hS.2.1]

/-- Recursive `K`-scatterer disordered helical waveguide cascade. -/
def m80_cascadeKChain (stage : Nat → m80_Mat2 F) : Nat → m80_Mat2 F
  | 0 => m80_identityKramersScatter
  | k + 1 => m80_kramersRedhefferStar (m80_cascadeKChain stage k) (stage k)

/-- **Flagship 6 (`invented_m80_arbitrary_k_defect_chain_hundred_percent_transmission_by_induction`)**:
    By induction over `K : Nat` arbitrarily strong, non-uniform Kramers-preserving lossless
    scatterers (`stage k` satisfying `(stage k)^T = -(stage k)` and `(stage k)^T * (stage k) = I_2`
    for all `k < K`), the total `K`-defect cascade `S_total(K)` satisfies:
    1. `S_total(K)^T = -S_total(K)` and `S_total(K)^T * S_total(K) = I_2`,
    2. `S_total_11(K) = 0` and `S_total_22(K) = 0` identically (zero reflection!),
    3. `sq (S_total_21(K)) = 1` and `sq (S_total_12(K)) = 1` (`100%` wave power transmission
       with ZERO Anderson localization for arbitrary `K : Nat`!). -/
theorem invented_m80_arbitrary_k_defect_chain_hundred_percent_transmission_by_induction
    (K : Nat) (stage : Nat → m80_Mat2 F)
    (h_stages : ∀ k : Nat, k < K →
      m80_IsKramersSkewSymmetric2 (stage k) ∧ m80_IsLosslessOrthogonal2 (stage k)) :
    m80_IsKramersSkewSymmetric2 (m80_cascadeKChain stage K) ∧
    m80_IsLosslessOrthogonal2 (m80_cascadeKChain stage K) ∧
    (m80_cascadeKChain stage K).m11 = 0 ∧
    (m80_cascadeKChain stage K).m22 = 0 ∧
    sq (m80_cascadeKChain stage K).m21 = 1 ∧
    sq (m80_cascadeKChain stage K).m12 = 1 := by
  induction K with
  | zero =>
    have hid := m80_identity_kramers_is_lossless_skew (F := F)
    have hz := invented_m80_helical_kramers_edge_exact_zero_backscattering_theorem hid.1 hid.2
    exact ⟨hid.1, hid.2, hz.1, hz.2.1, hz.2.2.2.1, hz.2.2.2.2⟩
  | succ k ih =>
    have hprev := ih (fun j hj => h_stages j (Nat.le.step hj))
    have hcur := h_stages k Nat.le.refl
    have hcomb := invented_m80_redheffer_star_product_preserves_kramers_skew_unitarity
      hprev.1 hprev.2.1 hcur.1 hcur.2
    have hz := invented_m80_helical_kramers_edge_exact_zero_backscattering_theorem
      hcomb.2.2.2.2.2.2.2.1 hcomb.2.2.2.2.2.2.2.2.1
    exact ⟨hcomb.2.2.2.2.2.2.2.1, hcomb.2.2.2.2.2.2.2.2.1,
           hz.1, hz.2.1, hz.2.2.2.1, hz.2.2.2.2⟩

/-- Explicit specialization to `K = 1,000,000` random Kramers defects: `100%` wave power
    transmission and `0` back-reflection across one million non-uniform impurities. -/
theorem m80_million_defect_chain_zero_localization
    (stage : Nat → m80_Mat2 F)
    (h_stages : ∀ k : Nat, k < 1000000 →
      m80_IsKramersSkewSymmetric2 (stage k) ∧ m80_IsLosslessOrthogonal2 (stage k)) :
    (m80_cascadeKChain stage 1000000).m11 = 0 ∧
    (m80_cascadeKChain stage 1000000).m22 = 0 ∧
    sq (m80_cascadeKChain stage 1000000).m21 = 1 := by
  have h := invented_m80_arbitrary_k_defect_chain_hundred_percent_transmission_by_induction
    1000000 stage h_stages
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

/-! ### Part 6: Converse Sharp Boundary — Magnetic / Gyrator `Θ`-Breaking Topological Valve -/

/-- Lossless rational Cayley scattering matrix of a `Θ`-breaking magnetic / Tellegen gyrator
    impurity of strength `g_mag`:
    - At `g_mag = 0`: `S = J_2` (`100%` Kramers-protected transmission, `s11 = 0, s21 = 1`).
    - For `g_mag ≠ 0`: breaks `S^T = -S` and opens tunable reflection `s11 ≠ 0`.
    - At `g_mag = 1`: `s11 = 1, s21 = 0` (`100%` magnetic valve shutoff!). -/
def m80_magneticValveScatter (g_mag : F) : m80_Mat2 F :=
  let d := 1 + sq g_mag
  ⟨(2 * g_mag) / d, -((1 - sq g_mag) / d),
   (1 - sq g_mag) / d, (2 * g_mag) / d⟩

theorem m80_magnetic_valve_zero_restores_kramers :
    m80_magneticValveScatter (0 : F) = m80_identityKramersScatter := by
  have hsq0 : sq (0 : F) = 0 := mul_zero 0
  have hd : (1 : F) + sq (0 : F) = 1 := by
    rw [hsq0, add_zero]
  have h1 : ((2 : F) * 0) / ((1 : F) + sq (0 : F)) = 0 := by
    rw [mul_zero, div_eq_mul_inv, zero_mul]
  have h2 : ((1 : F) - sq (0 : F)) / ((1 : F) + sq (0 : F)) = 1 := by
    rw [hd, hsq0, sub_zero, m80_div_self m80_one_ne_zero]
  apply m80_mat2_ext
  · exact h1
  · show -(((1 : F) - sq (0 : F)) / ((1 : F) + sq (0 : F))) = -1
    rw [h2]
  · exact h2
  · exact h1

theorem m80_magnetic_valve_unit_full_shutoff :
    (m80_magneticValveScatter (1 : F)).m11 = 1 ∧
    (m80_magneticValveScatter (1 : F)).m21 = 0 := by
  unfold m80_magneticValveScatter
  have hsq1 : sq (1 : F) = 1 := mul_one 1
  have hd : (1 : F) + sq (1 : F) = 2 := by
    rw [hsq1]
    rfl
  refine ⟨?_, ?_⟩
  · show ((2 : F) * 1) / ((1 : F) + sq (1 : F)) = 1
    rw [mul_one, hd]
    exact m80_div_self two_ne_zero
  · show ((1 : F) - sq (1 : F)) / ((1 : F) + sq (1 : F)) = 0
    rw [hsq1, sub_self, div_eq_mul_inv, zero_mul]

/-- **Flagship 7 (`invented_m80_magnetic_gyrator_perturbation_breaks_kramers_and_opens_reflection`)**:
    Converse sharp physical boundary: introducing ANY non-zero `Θ`-breaking magnetic / gyrator
    impurity `g_mag ≠ 0` strictly violates Kramers skew-symmetry (`S^T ≠ -S`), immediately opens
    controllable back-reflection `s11 ≠ 0` (`0 < sq s11`), and strictly conserves lossless wave
    power (`S^T * S = I_2` and `sq s11 + sq s21 = 1`). -/
theorem invented_m80_magnetic_gyrator_perturbation_breaks_kramers_and_opens_reflection
    (g_mag : F) :
    m80_IsLosslessOrthogonal2 (m80_magneticValveScatter g_mag) ∧
    sq (m80_magneticValveScatter g_mag).m11 + sq (m80_magneticValveScatter g_mag).m21 = 1 ∧
    (g_mag ≠ 0 →
      ¬ m80_IsKramersSkewSymmetric2 (m80_magneticValveScatter g_mag) ∧
      (m80_magneticValveScatter g_mag).m11 ≠ 0 ∧
      (0 : F) < sq (m80_magneticValveScatter g_mag).m11 ∧
      sq (m80_magneticValveScatter g_mag).m21 < 1) := by
  have hd_pos : (0 : F) < 1 + sq g_mag :=
    add_pos_of_pos_of_nonneg OrderedField.zero_lt_one (sq_nonneg g_mag)
  have hd_ne : 1 + sq g_mag ≠ 0 := ne_of_gt hd_pos
  have hcayley : sq (2 * g_mag) + sq (1 - sq g_mag) = sq (1 + sq g_mag) := by
    have hdiff_ab : (1 + sq g_mag) - (1 - sq g_mag) = 2 * sq g_mag := by
      calc (1 + sq g_mag) - (1 - sq g_mag)
        _ = (1 + sq g_mag) + (-(1 - sq g_mag)) := sub_eq_add_neg _ _
        _ = (1 + sq g_mag) + (sq g_mag - 1) := by rw [neg_sub]
        _ = (1 + (-1)) + (sq g_mag + sq g_mag) := by
              rw [sub_eq_add_neg (sq g_mag) 1, add_comm (sq g_mag) (-1), add_add_add_comm]
        _ = 2 * sq g_mag := by rw [add_neg_cancel, zero_add, ← m80_two_mul]
    have hsum_ab : (1 + sq g_mag) + (1 - sq g_mag) = 2 := by
      calc (1 + sq g_mag) + (1 - sq g_mag)
        _ = (1 + 1) + (sq g_mag + (-sq g_mag)) := by
              rw [sub_eq_add_neg 1 (sq g_mag), add_add_add_comm]
        _ = 2 := by
              rw [add_neg_cancel, add_zero]
              rfl
    have hdsq := m80_diff_of_squares (1 + sq g_mag) (1 - sq g_mag)
    rw [hdiff_ab, hsum_ab] at hdsq
    have h4g : (2 * sq g_mag) * 2 = sq (2 * g_mag) := by
      calc (2 * sq g_mag) * 2
        _ = (2 * 2) * sq g_mag := by
              rw [mul_comm (2 * sq g_mag) 2, ← mul_assoc 2 2 (sq g_mag)]
        _ = sq 2 * sq g_mag := rfl
        _ = sq (2 * g_mag) := (m80_sq_mul 2 g_mag).symm
    rw [h4g] at hdsq
    rw [hdsq]
    exact sub_add_cancel (sq (1 + sq g_mag)) (sq (1 - sq g_mag))
  have hpower :
      sq (m80_magneticValveScatter g_mag).m11 + sq (m80_magneticValveScatter g_mag).m21 = 1 := by
    unfold m80_magneticValveScatter
    show sq ((2 * g_mag) / (1 + sq g_mag)) + sq ((1 - sq g_mag) / (1 + sq g_mag)) = 1
    rw [m80_sq_div hd_ne, m80_sq_div hd_ne, m80_div_add_div_same, hcayley]
    exact m80_div_self (mul_ne_zero hd_ne hd_ne)
  have hloss : m80_IsLosslessOrthogonal2 (m80_magneticValveScatter g_mag) := by
    apply m80_mat2_ext
    · exact hpower
    · show ((2 * g_mag) / (1 + sq g_mag)) * (-((1 - sq g_mag) / (1 + sq g_mag))) +
           ((1 - sq g_mag) / (1 + sq g_mag)) * ((2 * g_mag) / (1 + sq g_mag)) = 0
      rw [mul_neg, mul_comm ((1 - sq g_mag) / (1 + sq g_mag)) ((2 * g_mag) / (1 + sq g_mag)),
          neg_add_cancel]
    · show (-((1 - sq g_mag) / (1 + sq g_mag))) * ((2 * g_mag) / (1 + sq g_mag)) +
           ((2 * g_mag) / (1 + sq g_mag)) * ((1 - sq g_mag) / (1 + sq g_mag)) = 0
      rw [neg_mul, mul_comm ((1 - sq g_mag) / (1 + sq g_mag)) ((2 * g_mag) / (1 + sq g_mag)),
          neg_add_cancel]
    · show (-((1 - sq g_mag) / (1 + sq g_mag))) * (-((1 - sq g_mag) / (1 + sq g_mag))) +
           ((2 * g_mag) / (1 + sq g_mag)) * ((2 * g_mag) / (1 + sq g_mag)) = 1
      rw [neg_mul_neg, add_comm]
      exact hpower
  refine ⟨hloss, hpower, ?_⟩
  intro hg_ne
  have h2g_ne : 2 * g_mag ≠ 0 := mul_ne_zero two_ne_zero hg_ne
  have hs11_ne : (m80_magneticValveScatter g_mag).m11 ≠ 0 :=
    m80_div_ne_zero h2g_ne hd_ne
  have hnot_skew : ¬ m80_IsKramersSkewSymmetric2 (m80_magneticValveScatter g_mag) := by
    intro hskew
    have hz := m80_kramers_scatter_diagonal_zero hskew
    exact hs11_ne hz.1
  have hs11_sq_pos : (0 : F) < sq (m80_magneticValveScatter g_mag).m11 :=
    sq_pos_of_ne_zero hs11_ne
  have hs21_lt : sq (m80_magneticValveScatter g_mag).m21 < 1 := by
    apply m80_lt_of_add_pos hs11_sq_pos
    rw [add_comm]
    exact hpower
  exact ⟨hnot_skew, hs11_ne, hs11_sq_pos, hs21_lt⟩

/-! ### Part 7: Passive 4-Wire `(I_+, I_-, Q_+, Q_-)` Twisted-Pair Kramers Plaquette Realization -/

structure m80_Vec4 (F : Type u) where
  x1 : F
  x2 : F
  x3 : F
  x4 : F

def m80_vec4Dot (u v : m80_Vec4 F) : F :=
  (u.x1 * v.x1 + u.x2 * v.x2) + (u.x3 * v.x3 + u.x4 * v.x4)

def m80_vec4Neg (v : m80_Vec4 F) : m80_Vec4 F :=
  ⟨-v.x1, -v.x2, -v.x3, -v.x4⟩

/-- 4-wire symplectic Kramers operator `J_4 (I_+, I_-, Q_+, Q_-) = (-Q_+, -Q_-, I_+, I_-)`
    realized by swapping wire pairs `I ↔ Q` with a passive `1:-1` differential polarity inversion. -/
def m80_J4Vec (v : m80_Vec4 F) : m80_Vec4 F :=
  ⟨-v.x3, -v.x4, v.x1, v.x2⟩

/-- Adjoint / transpose `J_4^T = -J_4`: `J_4^T (v_1, v_2, v_3, v_4) = (v_3, v_4, -v_1, -v_2)`. -/
def m80_J4TransposeVec (v : m80_Vec4 F) : m80_Vec4 F :=
  ⟨v.x3, v.x4, -v.x1, -v.x2⟩

theorem m80_four_wire_J4_square_eq_neg_id (v : m80_Vec4 F) :
    m80_J4Vec (m80_J4Vec v) = m80_vec4Neg v ∧
    m80_vec4Dot v (m80_J4Vec v) = 0 := by
  refine ⟨rfl, ?_⟩
  unfold m80_vec4Dot m80_J4Vec
  rw [mul_neg, mul_neg, mul_comm v.x3 v.x1, mul_comm v.x4 v.x2,
      ← neg_add (v.x1 * v.x3) (v.x2 * v.x4), neg_add_cancel]

/-- Explicit passive 4-wire `(I_+, I_-, Q_+, Q_-)` Möbius/symplectic plaquette admittance
    operator `Y_4` built exclusively from:
    - 4 grounded shunt elements `y_0` on wires `1, 2, 3, 4`,
    - 2 intra-pair differential branches `y_mut` across `(1, 2)` and `(3, 4)`,
    - 1 direct inter-pair branch `y_twist` between wire `1` and wire `4` (`v_1 - v_4`),
    - 1 `1:-1` cross-wired twisted-pair branch `y_twist` between wire `2` and wire `3` (`v_2 + v_3`).
    Zero magnets, zero gyrators, zero active power! -/
def m80_plaquetteY4Apply (y0 y_mut y_twist : F) (v : m80_Vec4 F) : m80_Vec4 F :=
  ⟨y0 * v.x1 + y_mut * (v.x1 - v.x2) + y_twist * (v.x1 - v.x4),
   y0 * v.x2 + y_mut * (v.x2 - v.x1) + y_twist * (v.x2 + v.x3),
   y0 * v.x3 + y_mut * (v.x3 - v.x4) + y_twist * (v.x2 + v.x3),
   y0 * v.x4 + y_mut * (v.x4 - v.x3) - y_twist * (v.x1 - v.x4)⟩

theorem m80_four_wire_plaquette_quadratic_form_nonneg
    {y0 y_mut y_twist : F}
    (hy0 : (0 : F) ≤ y0) (hym : (0 : F) ≤ y_mut) (hyt : (0 : F) ≤ y_twist)
    (v : m80_Vec4 F) :
    m80_vec4Dot v (m80_plaquetteY4Apply y0 y_mut y_twist v) =
      y0 * ((sq v.x1 + sq v.x2) + (sq v.x3 + sq v.x4)) +
      y_mut * (sq (v.x1 - v.x2) + sq (v.x3 - v.x4)) +
      y_twist * (sq (v.x1 - v.x4) + sq (v.x2 + v.x3)) ∧
    (0 : F) ≤ m80_vec4Dot v (m80_plaquetteY4Apply y0 y_mut y_twist v) := by
  have hdiff_pair : ∀ a b c : F, a * (c * (a - b)) + b * (c * (b - a)) = c * sq (a - b) := by
    intro a b c
    unfold sq
    calc a * (c * (a - b)) + b * (c * (b - a))
      _ = c * (a * (a - b)) + c * (b * (b - a)) := by
            rw [← mul_assoc a c (a - b), mul_comm a c, mul_assoc c a (a - b),
                ← mul_assoc b c (b - a), mul_comm b c, mul_assoc c b (b - a)]
      _ = c * (a * (a - b) + (-(b * (a - b)))) := by
            rw [← mul_add, ← neg_sub a b, mul_neg b (a - b)]
      _ = c * ((a - b) * (a - b)) := by
            rw [← sub_eq_add_neg, ← sub_mul]
  have hsum_pair : ∀ a b c : F, a * (c * (a + b)) + b * (c * (a + b)) = c * sq (a + b) := by
    intro a b c
    unfold sq
    calc a * (c * (a + b)) + b * (c * (a + b))
      _ = (a + b) * (c * (a + b)) := (add_mul a b (c * (a + b))).symm
      _ = c * ((a + b) * (a + b)) := by
            rw [← mul_assoc (a + b) c (a + b), mul_comm (a + b) c, mul_assoc]
  have hdiff_minus : ∀ a b c : F, a * (c * (a - b)) + b * (-(c * (a - b))) = c * sq (a - b) := by
    intro a b c
    unfold sq
    calc a * (c * (a - b)) + b * (-(c * (a - b)))
      _ = (a - b) * (c * (a - b)) := by
            rw [mul_neg b (c * (a - b)), ← sub_eq_add_neg, ← sub_mul]
      _ = c * ((a - b) * (a - b)) := by
            rw [← mul_assoc (a - b) c (a - b), mul_comm (a - b) c, mul_assoc]
  have hq :
      m80_vec4Dot v (m80_plaquetteY4Apply y0 y_mut y_twist v) =
      y0 * ((sq v.x1 + sq v.x2) + (sq v.x3 + sq v.x4)) +
      y_mut * (sq (v.x1 - v.x2) + sq (v.x3 - v.x4)) +
      y_twist * (sq (v.x1 - v.x4) + sq (v.x2 + v.x3)) := by
    unfold m80_vec4Dot m80_plaquetteY4Apply
    rw [sub_eq_add_neg (y0 * v.x4 + y_mut * (v.x4 - v.x3)) (y_twist * (v.x1 - v.x4)),
        mul_add v.x1, mul_add v.x1 (y0 * v.x1),
        mul_add v.x2, mul_add v.x2 (y0 * v.x2),
        mul_add v.x3, mul_add v.x3 (y0 * v.x3),
        mul_add v.x4, mul_add v.x4 (y0 * v.x4),
        add_add_add_comm (v.x1 * (y0 * v.x1) + v.x1 * (y_mut * (v.x1 - v.x2))) _
                         (v.x2 * (y0 * v.x2) + v.x2 * (y_mut * (v.x2 - v.x1))) _,
        add_add_add_comm (v.x3 * (y0 * v.x3) + v.x3 * (y_mut * (v.x3 - v.x4))) _
                         (v.x4 * (y0 * v.x4) + v.x4 * (y_mut * (v.x4 - v.x3))) _,
        add_add_add_comm (v.x1 * (y0 * v.x1)) (v.x1 * (y_mut * (v.x1 - v.x2)))
                         (v.x2 * (y0 * v.x2)) (v.x2 * (y_mut * (v.x2 - v.x1))),
        add_add_add_comm (v.x3 * (y0 * v.x3)) (v.x3 * (y_mut * (v.x3 - v.x4)))
                         (v.x4 * (y0 * v.x4)) (v.x4 * (y_mut * (v.x4 - v.x3))),
        hdiff_pair v.x1 v.x2 y_mut, hdiff_pair v.x3 v.x4 y_mut,
        add_add_add_comm
          ((v.x1 * (y0 * v.x1) + v.x2 * (y0 * v.x2)) + y_mut * sq (v.x1 - v.x2))
          (v.x1 * (y_twist * (v.x1 - v.x4)) + v.x2 * (y_twist * (v.x2 + v.x3)))
          ((v.x3 * (y0 * v.x3) + v.x4 * (y0 * v.x4)) + y_mut * sq (v.x3 - v.x4))
          (v.x3 * (y_twist * (v.x2 + v.x3)) + v.x4 * (-(y_twist * (v.x1 - v.x4)))),
        add_add_add_comm
          (v.x1 * (y0 * v.x1) + v.x2 * (y0 * v.x2)) (y_mut * sq (v.x1 - v.x2))
          (v.x3 * (y0 * v.x3) + v.x4 * (y0 * v.x4)) (y_mut * sq (v.x3 - v.x4)),
        add_comm (v.x3 * (y_twist * (v.x2 + v.x3))) (v.x4 * (-(y_twist * (v.x1 - v.x4)))),
        add_add_add_comm
          (v.x1 * (y_twist * (v.x1 - v.x4))) (v.x2 * (y_twist * (v.x2 + v.x3)))
          (v.x4 * (-(y_twist * (v.x1 - v.x4)))) (v.x3 * (y_twist * (v.x2 + v.x3))),
        hdiff_minus v.x1 v.x4 y_twist, hsum_pair v.x2 v.x3 y_twist,
        ← mul_add y_mut, ← mul_add y_twist]
    have hy0_term :
        (v.x1 * (y0 * v.x1) + v.x2 * (y0 * v.x2)) +
        (v.x3 * (y0 * v.x3) + v.x4 * (y0 * v.x4)) =
        y0 * ((sq v.x1 + sq v.x2) + (sq v.x3 + sq v.x4)) := by
      unfold sq
      rw [mul_add y0, mul_add y0 (v.x1 * v.x1), mul_add y0 (v.x3 * v.x3),
          ← mul_assoc v.x1 y0 v.x1, mul_comm v.x1 y0, mul_assoc y0 v.x1 v.x1,
          ← mul_assoc v.x2 y0 v.x2, mul_comm v.x2 y0, mul_assoc y0 v.x2 v.x2,
          ← mul_assoc v.x3 y0 v.x3, mul_comm v.x3 y0, mul_assoc y0 v.x3 v.x3,
          ← mul_assoc v.x4 y0 v.x4, mul_comm v.x4 y0, mul_assoc y0 v.x4 v.x4]
    rw [hy0_term]
  refine ⟨hq, ?_⟩
  rw [hq]
  have ht1 : (0 : F) ≤ y0 * ((sq v.x1 + sq v.x2) + (sq v.x3 + sq v.x4)) :=
    mul_nonneg hy0 (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
                               (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  have ht2 : (0 : F) ≤ y_mut * (sq (v.x1 - v.x2) + sq (v.x3 - v.x4)) :=
    mul_nonneg hym (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have ht3 : (0 : F) ≤ y_twist * (sq (v.x1 - v.x4) + sq (v.x2 + v.x3)) :=
    mul_nonneg hyt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  exact add_nonneg (add_nonneg ht1 ht2) ht3

/-- **Flagship 8 (`invented_m80_four_wire_dual_polarization_kramers_plaquette_circuit_realization`)**:
    The passive 4-wire `(I_+, I_-, Q_+, Q_-)` twisted-pair symplectic lattice cell `Y_4`
    (using only standard passive `LC` branches and a `1:-1` cross-wired twisted pair — zero magnets,
    zero active sources!) simultaneously satisfies:
    1. Fermionic spin-`1/2` structure `J_4^2 = -I_4`,
    2. Exact reciprocal symmetry `⟨u, Y_4 v⟩ = ⟨Y_4 u, v⟩` (`Y_4^T = Y_4` — magnet-free reciprocity!),
    3. Exact symplectic Kramers invariance `J_4^T (Y_4 (J_4 v)) = Y_4 v` and `Y_4 (J_4 v) = J_4 (Y_4 v)`,
    4. Exact passive branch-decomposition non-negativity `0 ≤ ⟨v, Y_4 v⟩` for `y_0, y_mut, y_twist ≥ 0`. -/
theorem invented_m80_four_wire_dual_polarization_kramers_plaquette_circuit_realization
    (y0 y_mut y_twist : F) (u v : m80_Vec4 F) :
    m80_J4Vec (m80_J4Vec v) = m80_vec4Neg v ∧
    m80_vec4Dot u (m80_plaquetteY4Apply y0 y_mut y_twist v) =
      m80_vec4Dot (m80_plaquetteY4Apply y0 y_mut y_twist u) v ∧
    m80_J4TransposeVec (m80_plaquetteY4Apply y0 y_mut y_twist (m80_J4Vec v)) =
      m80_plaquetteY4Apply y0 y_mut y_twist v ∧
    m80_plaquetteY4Apply y0 y_mut y_twist (m80_J4Vec v) =
      m80_J4Vec (m80_plaquetteY4Apply y0 y_mut y_twist v) ∧
    ((0 : F) ≤ y0 → (0 : F) ≤ y_mut → (0 : F) ≤ y_twist →
      (0 : F) ≤ m80_vec4Dot v (m80_plaquetteY4Apply y0 y_mut y_twist v)) := by
  have hrecip :
      m80_vec4Dot u (m80_plaquetteY4Apply y0 y_mut y_twist v) =
      m80_vec4Dot (m80_plaquetteY4Apply y0 y_mut y_twist u) v := by
    have hbil_diff : ∀ a1 a2 b1 b2 c : F,
        a1 * (c * (b1 - b2)) + a2 * (c * (b2 - b1)) =
        (c * (a1 - a2)) * b1 + (c * (a2 - a1)) * b2 := by
      intro a1 a2 b1 b2 c
      calc a1 * (c * (b1 - b2)) + a2 * (c * (b2 - b1))
        _ = c * (a1 * (b1 - b2) - a2 * (b1 - b2)) := by
              rw [← mul_assoc a1 c, mul_comm a1 c, mul_assoc c a1,
                  ← mul_assoc a2 c, mul_comm a2 c, mul_assoc c a2,
                  ← neg_sub b1 b2, mul_neg a2 (b1 - b2), ← mul_add, ← sub_eq_add_neg]
        _ = c * ((a1 - a2) * b1 - (a1 - a2) * b2) := by
              rw [← sub_mul a1 a2 (b1 - b2), mul_sub (a1 - a2) b1 b2]
        _ = (c * (a1 - a2)) * b1 + (c * (a2 - a1)) * b2 := by
              rw [mul_sub c, ← mul_assoc c (a1 - a2) b1, ← mul_assoc c (a1 - a2) b2,
                  sub_eq_add_neg ((c * (a1 - a2)) * b1), ← neg_mul (c * (a1 - a2)) b2,
                  ← mul_neg c (a1 - a2), neg_sub a1 a2]
    have hbil_sum : ∀ a1 a2 b1 b2 c : F,
        a1 * (c * (b1 + b2)) + a2 * (c * (b1 + b2)) =
        (c * (a1 + a2)) * b1 + (c * (a1 + a2)) * b2 := by
      intro a1 a2 b1 b2 c
      calc a1 * (c * (b1 + b2)) + a2 * (c * (b1 + b2))
        _ = (a1 + a2) * (c * (b1 + b2)) := (add_mul a1 a2 _).symm
        _ = (c * (a1 + a2)) * (b1 + b2) := by
              rw [← mul_assoc (a1 + a2) c, mul_comm (a1 + a2) c]
        _ = (c * (a1 + a2)) * b1 + (c * (a1 + a2)) * b2 := mul_add _ b1 b2
    have hbil_minus : ∀ a1 a2 b1 b2 c : F,
        a1 * (c * (b1 - b2)) + a2 * (-(c * (b1 - b2))) =
        (c * (a1 - a2)) * b1 + (-(c * (a1 - a2))) * b2 := by
      intro a1 a2 b1 b2 c
      calc a1 * (c * (b1 - b2)) + a2 * (-(c * (b1 - b2)))
        _ = (a1 - a2) * (c * (b1 - b2)) := by
              rw [mul_neg a2, ← sub_eq_add_neg, ← sub_mul]
        _ = (c * (a1 - a2)) * (b1 - b2) := by
              rw [← mul_assoc (a1 - a2) c, mul_comm (a1 - a2) c]
        _ = (c * (a1 - a2)) * b1 + (-(c * (a1 - a2))) * b2 := by
              rw [mul_sub, sub_eq_add_neg, neg_mul]
    unfold m80_vec4Dot m80_plaquetteY4Apply
    rw [sub_eq_add_neg (y0 * v.x4 + y_mut * (v.x4 - v.x3)) (y_twist * (v.x1 - v.x4)),
        sub_eq_add_neg (y0 * u.x4 + y_mut * (u.x4 - u.x3)) (y_twist * (u.x1 - u.x4)),
        mul_add u.x1, mul_add u.x1 (y0 * v.x1),
        mul_add u.x2, mul_add u.x2 (y0 * v.x2),
        mul_add u.x3, mul_add u.x3 (y0 * v.x3),
        mul_add u.x4, mul_add u.x4 (y0 * v.x4),
        add_mul _ _ v.x1, add_mul (y0 * u.x1) _ v.x1,
        add_mul _ _ v.x2, add_mul (y0 * u.x2) _ v.x2,
        add_mul _ _ v.x3, add_mul (y0 * u.x3) _ v.x3,
        add_mul _ _ v.x4, add_mul (y0 * u.x4) _ v.x4,
        add_add_add_comm (u.x1 * (y0 * v.x1) + u.x1 * (y_mut * (v.x1 - v.x2))) _
                         (u.x2 * (y0 * v.x2) + u.x2 * (y_mut * (v.x2 - v.x1))) _,
        add_add_add_comm (u.x3 * (y0 * v.x3) + u.x3 * (y_mut * (v.x3 - v.x4))) _
                         (u.x4 * (y0 * v.x4) + u.x4 * (y_mut * (v.x4 - v.x3))) _,
        add_add_add_comm (u.x1 * (y0 * v.x1)) (u.x1 * (y_mut * (v.x1 - v.x2)))
                         (u.x2 * (y0 * v.x2)) (u.x2 * (y_mut * (v.x2 - v.x1))),
        add_add_add_comm (u.x3 * (y0 * v.x3)) (u.x3 * (y_mut * (v.x3 - v.x4)))
                         (u.x4 * (y0 * v.x4)) (u.x4 * (y_mut * (v.x4 - v.x3))),
        add_add_add_comm ((y0 * u.x1) * v.x1 + (y_mut * (u.x1 - u.x2)) * v.x1) _
                         ((y0 * u.x2) * v.x2 + (y_mut * (u.x2 - u.x1)) * v.x2) _,
        add_add_add_comm ((y0 * u.x3) * v.x3 + (y_mut * (u.x3 - u.x4)) * v.x3) _
                         ((y0 * u.x4) * v.x4 + (y_mut * (u.x4 - u.x3)) * v.x4) _,
        add_add_add_comm ((y0 * u.x1) * v.x1) ((y_mut * (u.x1 - u.x2)) * v.x1)
                         ((y0 * u.x2) * v.x2) ((y_mut * (u.x2 - u.x1)) * v.x2),
        add_add_add_comm ((y0 * u.x3) * v.x3) ((y_mut * (u.x3 - u.x4)) * v.x3)
                         ((y0 * u.x4) * v.x4) ((y_mut * (u.x4 - u.x3)) * v.x4),
        hbil_diff u.x1 u.x2 v.x1 v.x2 y_mut, hbil_diff u.x3 u.x4 v.x3 v.x4 y_mut,
        add_add_add_comm
          ((u.x1 * (y0 * v.x1) + u.x2 * (y0 * v.x2)) + _)
          (u.x1 * (y_twist * (v.x1 - v.x4)) + u.x2 * (y_twist * (v.x2 + v.x3)))
          ((u.x3 * (y0 * v.x3) + u.x4 * (y0 * v.x4)) + _)
          (u.x3 * (y_twist * (v.x2 + v.x3)) + u.x4 * (-(y_twist * (v.x1 - v.x4)))),
        add_add_add_comm
          (((y0 * u.x1) * v.x1 + (y0 * u.x2) * v.x2) + _)
          ((y_twist * (u.x1 - u.x4)) * v.x1 + (y_twist * (u.x2 + u.x3)) * v.x2)
          (((y0 * u.x3) * v.x3 + (y0 * u.x4) * v.x4) + _)
          ((y_twist * (u.x2 + u.x3)) * v.x3 + (-(y_twist * (u.x1 - u.x4))) * v.x4),
        add_comm (u.x3 * (y_twist * (v.x2 + v.x3))) (u.x4 * (-(y_twist * (v.x1 - v.x4)))),
        add_comm ((y_twist * (u.x2 + u.x3)) * v.x3) ((-(y_twist * (u.x1 - u.x4))) * v.x4),
        add_add_add_comm
          (u.x1 * (y_twist * (v.x1 - v.x4))) (u.x2 * (y_twist * (v.x2 + v.x3)))
          (u.x4 * (-(y_twist * (v.x1 - v.x4)))) (u.x3 * (y_twist * (v.x2 + v.x3))),
        add_add_add_comm
          ((y_twist * (u.x1 - u.x4)) * v.x1) ((y_twist * (u.x2 + u.x3)) * v.x2)
          ((-(y_twist * (u.x1 - u.x4))) * v.x4) ((y_twist * (u.x2 + u.x3)) * v.x3),
        hbil_minus u.x1 u.x4 v.x1 v.x4 y_twist, hbil_sum u.x2 u.x3 v.x2 v.x3 y_twist,
        ← mul_assoc u.x1 y0 v.x1, mul_comm u.x1 y0,
        ← mul_assoc u.x2 y0 v.x2, mul_comm u.x2 y0,
        ← mul_assoc u.x3 y0 v.x3, mul_comm u.x3 y0,
        ← mul_assoc u.x4 y0 v.x4, mul_comm u.x4 y0]
  have hcomm :
      m80_plaquetteY4Apply y0 y_mut y_twist (m80_J4Vec v) =
      m80_J4Vec (m80_plaquetteY4Apply y0 y_mut y_twist v) := by
    unfold m80_plaquetteY4Apply m80_J4Vec
    have c1 :
        y0 * (-v.x3) + y_mut * ((-v.x3) - (-v.x4)) + y_twist * ((-v.x3) - v.x2) =
        -(y0 * v.x3 + y_mut * (v.x3 - v.x4) + y_twist * (v.x2 + v.x3)) := by
      have hm1 : (-v.x3) - (-v.x4) = -(v.x3 - v.x4) := by
        rw [sub_eq_add_neg (-v.x3) (-v.x4), neg_neg, add_comm (-v.x3) v.x4,
            ← sub_eq_add_neg v.x4 v.x3, ← neg_sub v.x3 v.x4]
      have ht1 : (-v.x3) - v.x2 = -(v.x2 + v.x3) := by
        rw [sub_eq_add_neg, add_comm (-v.x3) (-v.x2), ← neg_add]
      rw [mul_neg y0 v.x3, hm1, mul_neg y_mut, ht1, mul_neg y_twist,
          ← neg_add (y0 * v.x3) (y_mut * (v.x3 - v.x4)),
          ← neg_add (y0 * v.x3 + y_mut * (v.x3 - v.x4))]
    have c2 :
        y0 * (-v.x4) + y_mut * ((-v.x4) - (-v.x3)) + y_twist * ((-v.x4) + v.x1) =
        -(y0 * v.x4 + y_mut * (v.x4 - v.x3) - y_twist * (v.x1 - v.x4)) := by
      have hm2 : (-v.x4) - (-v.x3) = -(v.x4 - v.x3) := by
        rw [sub_eq_add_neg (-v.x4) (-v.x3), neg_neg, add_comm (-v.x4) v.x3,
            ← sub_eq_add_neg v.x3 v.x4, ← neg_sub v.x4 v.x3]
      have ht2 : (-v.x4) + v.x1 = v.x1 - v.x4 := by
        rw [add_comm (-v.x4) v.x1, ← sub_eq_add_neg]
      rw [mul_neg y0 v.x4, hm2, mul_neg y_mut, ht2,
          sub_eq_add_neg (y0 * v.x4 + y_mut * (v.x4 - v.x3)) (y_twist * (v.x1 - v.x4)),
          neg_add (y0 * v.x4 + y_mut * (v.x4 - v.x3)) (-(y_twist * (v.x1 - v.x4))),
          neg_neg, neg_add (y0 * v.x4) (y_mut * (v.x4 - v.x3))]
    have c3 :
        y0 * v.x1 + y_mut * (v.x1 - v.x2) + y_twist * ((-v.x4) + v.x1) =
        y0 * v.x1 + y_mut * (v.x1 - v.x2) + y_twist * (v.x1 - v.x4) := by
      rw [add_comm (-v.x4) v.x1, ← sub_eq_add_neg]
    have c4 :
        y0 * v.x2 + y_mut * (v.x2 - v.x1) - y_twist * ((-v.x3) - v.x2) =
        y0 * v.x2 + y_mut * (v.x2 - v.x1) + y_twist * (v.x2 + v.x3) := by
      have ht4 : (-v.x3) - v.x2 = -(v.x2 + v.x3) := by
        rw [sub_eq_add_neg, add_comm (-v.x3) (-v.x2), ← neg_add]
      rw [ht4, mul_neg, sub_eq_add_neg, neg_neg]
    rw [c1, c2, c3, c4]
  have hsymp :
      m80_J4TransposeVec (m80_plaquetteY4Apply y0 y_mut y_twist (m80_J4Vec v)) =
      m80_plaquetteY4Apply y0 y_mut y_twist v := by
    rw [hcomm]
    cases m80_plaquetteY4Apply y0 y_mut y_twist v with
    | mk a b c d =>
      unfold m80_J4TransposeVec m80_J4Vec
      show (⟨a, b, -(-c), -(-d)⟩ : m80_Vec4 F) = ⟨a, b, c, d⟩
      rw [neg_neg, neg_neg]
  exact ⟨(m80_four_wire_J4_square_eq_neg_id v).1, hrecip, hsymp, hcomm,
         fun hy0 hym hyt => (m80_four_wire_plaquette_quadratic_form_nonneg hy0 hym hyt v).2⟩

/-! ### Part 8: Weak Anti-Localization Loop Interference & Quantized Two-Terminal Conductance -/

/-- Multi-loop Weak Anti-Localization: across ANY finite collection of `M : Nat` self-intersecting
    clockwise scattering loops `A_cw k` paired with their Kramers time-reversed counter-clockwise
    partners `A_ccw k = -(A_cw k)`, the total coherent backscattering return amplitude vanishes! -/
theorem m80_multi_loop_weak_antilocalization_sum_zero
    (M : Nat) (A_cw A_ccw : Fin M → F)
    (h_kramers_loops : ∀ k : Fin M, A_ccw k = -(A_cw k)) :
    finSum M (fun k => A_cw k + A_ccw k) = 0 := by
  calc finSum M (fun k => A_cw k + A_ccw k)
    _ = finSum M (fun _ => (0 : F)) := by
          apply finSum_congr
          intro k
          rw [h_kramers_loops k, add_neg_cancel]
    _ = 0 := finSum_zero M

/-- **Flagship 9 (`invented_m80_destructive_time_reversed_loop_interference_weak_antilocalization`)**:
    Exact destructive interference between any clockwise self-intersecting scattering loop
    amplitude `A_cw` and its Kramers time-reversed counter-clockwise partner `A_ccw = -A_cw`
    (`A_cw + A_ccw = 0`, coherent return power `sq (A_cw + A_ccw) = 0`), in sharp contrast to
    bosonic Weak Localization (`A_ccw_bos = A_cw`) where `A_cw + A_cw = 2 * A_cw` enhances
    coherent backscattering return power to `sq (A_cw + A_cw) = 4 * sq A_cw > 2 * sq A_cw > 0`
    whenever `A_cw ≠ 0`! -/
theorem invented_m80_destructive_time_reversed_loop_interference_weak_antilocalization
    {A_cw A_ccw : F} (h_kramers_loop : A_ccw = -A_cw) :
    A_cw + A_ccw = 0 ∧
    sq (A_cw + A_ccw) = 0 ∧
    A_cw + A_cw = 2 * A_cw ∧
    sq (A_cw + A_cw) = 4 * sq A_cw ∧
    (A_cw ≠ 0 →
      (0 : F) < 2 * sq A_cw ∧
      2 * sq A_cw < sq (A_cw + A_cw)) := by
  have hcancel : A_cw + A_ccw = 0 := by
    rw [h_kramers_loop, add_neg_cancel]
  have hsq0 : sq (A_cw + A_ccw) = 0 := by
    rw [hcancel]
    exact mul_zero 0
  have hbos_amp : A_cw + A_cw = 2 * A_cw :=
    (m80_two_mul A_cw).symm
  have hbos_pow : sq (A_cw + A_cw) = 4 * sq A_cw := by
    rw [hbos_amp, m80_sq_mul]
    have hsq2 : sq (2 : F) = 4 := m80_two_mul_two
    rw [hsq2]
  refine ⟨hcancel, hsq0, hbos_amp, hbos_pow, ?_⟩
  intro hne
  have hsq_pos : (0 : F) < sq A_cw := sq_pos_of_ne_zero hne
  have h2_pos : (0 : F) < 2 * sq A_cw := OrderedField.mul_pos two_pos hsq_pos
  have h4_split : 2 * sq A_cw + 2 * sq A_cw = sq (A_cw + A_cw) := by
    rw [hbos_pow, ← add_mul (2 : F) (2 : F) (sq A_cw)]
    rfl
  exact ⟨h2_pos, m80_lt_of_add_pos h2_pos h4_split⟩

/-- Landauer–Büttiker / wave-port two-terminal conductance of a topological circuit strip with
    two opposite helical boundary channels (`S_top` and `S_bot`), each of modal conductance `G_mode`:
    `G_2term = G_mode * (sq S_top.m21 + sq S_bot.m21)`. -/
def m80_twoTerminalHelicalConductance (G_mode : F) (S_top S_bot : m80_Mat2 F) : F :=
  G_mode * (sq S_top.m21 + sq S_bot.m21)

/-- Total drain current `I_total = I_top + I_bot` driven by source bias `V_s` (drain at `0`). -/
def m80_twoTerminalHelicalCurrent (G_mode Vs : F) (S_top S_bot : m80_Mat2 F) : F :=
  (G_mode * sq S_top.m21) * Vs + (G_mode * sq S_bot.m21) * Vs

/-- **Flagship 10 (`invented_m80_quantized_two_terminal_helical_conductance_g_quantum`)**:
    Connecting two opposite helical boundaries `(top edge with K_top defects + bottom edge with
    K_bot independent asymmetric defects)` between source `V_s` and drain `0` yields exact
    disorder-independent quantized two-terminal conductance `G_2term = 2 * G_mode`, zero edge
    back-reflection on both boundaries, and exact Ohm/Landauer current `I_total = (2 * G_mode) * V_s`. -/
theorem invented_m80_quantized_two_terminal_helical_conductance_g_quantum
    (G_mode Vs : F)
    (K_top K_bot : Nat)
    (stage_top stage_bot : Nat → m80_Mat2 F)
    (h_top : ∀ k : Nat, k < K_top →
      m80_IsKramersSkewSymmetric2 (stage_top k) ∧ m80_IsLosslessOrthogonal2 (stage_top k))
    (h_bot : ∀ k : Nat, k < K_bot →
      m80_IsKramersSkewSymmetric2 (stage_bot k) ∧ m80_IsLosslessOrthogonal2 (stage_bot k)) :
    (m80_cascadeKChain stage_top K_top).m11 = 0 ∧
    (m80_cascadeKChain stage_bot K_bot).m11 = 0 ∧
    m80_twoTerminalHelicalConductance G_mode
      (m80_cascadeKChain stage_top K_top) (m80_cascadeKChain stage_bot K_bot) =
      2 * G_mode ∧
    m80_twoTerminalHelicalCurrent G_mode Vs
      (m80_cascadeKChain stage_top K_top) (m80_cascadeKChain stage_bot K_bot) =
      (2 * G_mode) * Vs ∧
    ((0 : F) < G_mode →
      (0 : F) < m80_twoTerminalHelicalConductance G_mode
        (m80_cascadeKChain stage_top K_top) (m80_cascadeKChain stage_bot K_bot)) := by
  have ht := invented_m80_arbitrary_k_defect_chain_hundred_percent_transmission_by_induction
    K_top stage_top h_top
  have hb := invented_m80_arbitrary_k_defect_chain_hundred_percent_transmission_by_induction
    K_bot stage_bot h_bot
  have hcond :
      m80_twoTerminalHelicalConductance G_mode
        (m80_cascadeKChain stage_top K_top) (m80_cascadeKChain stage_bot K_bot) =
      2 * G_mode := by
    unfold m80_twoTerminalHelicalConductance
    rw [ht.2.2.2.2.1, hb.2.2.2.2.1]
    show G_mode * 2 = 2 * G_mode
    exact mul_comm G_mode 2
  have hcurr :
      m80_twoTerminalHelicalCurrent G_mode Vs
        (m80_cascadeKChain stage_top K_top) (m80_cascadeKChain stage_bot K_bot) =
      (2 * G_mode) * Vs := by
    unfold m80_twoTerminalHelicalCurrent
    rw [ht.2.2.2.2.1, hb.2.2.2.2.1, mul_one, ← add_mul, ← m80_two_mul G_mode]
  refine ⟨ht.2.2.1, hb.2.2.1, hcond, hcurr, ?_⟩
  intro hG
  rw [hcond]
  exact OrderedField.mul_pos two_pos hG

/-! ### Part 9: Discrete Implicit-Midpoint Symplectic Energy Conservation & Clausius Positivity -/

def m80_mid (a0 a1 : F) : F :=
  (a1 + a0) / 2

/-- Stored electromagnetic energy of the 4-wire passive symplectic Kramers `LC` plaquette:
    `4` grounded wire capacitances `C_0` + direct inductor `L_twist` (`i_14`) + `1:-1`
    cross-wired twisted-pair inductor `L_twist` (`i_23`). -/
def m80_plaquetteStoredEnergy (C0 L_twist : F) (v : m80_Vec4 F) (i14 i23 : F) : F :=
  (((C0 * sq v.x1) / 2 + (C0 * sq v.x2) / 2) +
   ((C0 * sq v.x3) / 2 + (C0 * sq v.x4) / 2)) +
  ((L_twist * sq i14) / 2 + (L_twist * sq i23) / 2)

/-- Step Joule energy dissipated in matched passive waveguide load conductances `G_load` over `dt`. -/
def m80_plaquetteStepJoule (G_load dt : F) (v0 v1 : m80_Vec4 F) : F :=
  dt * (G_load *
    ((sq (m80_mid v0.x1 v1.x1) + sq (m80_mid v0.x2 v1.x2)) +
     (sq (m80_mid v0.x3 v1.x3) + sq (m80_mid v0.x4 v1.x4))))

/-- Operational implicit-midpoint KCL + Faraday step laws of the 4-wire symplectic `LC` plaquette
    terminated in matched port loads `G_load`. -/
structure m80_PlaquetteMidpointStep
    (C0 L_twist G_load dt : F)
    (v0 v1 : m80_Vec4 F) (i14_0 i14_1 i23_0 i23_1 : F) : Prop where
  kcl1 : C0 * (v1.x1 - v0.x1) = dt * (-(m80_mid i14_0 i14_1) - G_load * m80_mid v0.x1 v1.x1)
  kcl2 : C0 * (v1.x2 - v0.x2) = dt * (-(m80_mid i23_0 i23_1) - G_load * m80_mid v0.x2 v1.x2)
  kcl3 : C0 * (v1.x3 - v0.x3) = dt * (-(m80_mid i23_0 i23_1) - G_load * m80_mid v0.x3 v1.x3)
  kcl4 : C0 * (v1.x4 - v0.x4) = dt * (m80_mid i14_0 i14_1 - G_load * m80_mid v0.x4 v1.x4)
  faraday14 : L_twist * (i14_1 - i14_0) = dt * (m80_mid v0.x1 v1.x1 - m80_mid v0.x4 v1.x4)
  faraday23 : L_twist * (i23_1 - i23_0) = dt * (m80_mid v0.x2 v1.x2 + m80_mid v0.x3 v1.x3)

theorem m80_plaquette_energy_kramers_invariant
    (C0 L_twist : F) (v : m80_Vec4 F) (i14 i23 : F) :
    m80_plaquetteStoredEnergy C0 L_twist (m80_J4Vec v) (-i23) i14 =
      m80_plaquetteStoredEnergy C0 L_twist v i14 i23 := by
  unfold m80_plaquetteStoredEnergy m80_J4Vec
  rw [m80_sq_neg, m80_sq_neg, m80_sq_neg,
      add_comm ((C0 * sq v.x3) / 2 + (C0 * sq v.x4) / 2)
               ((C0 * sq v.x1) / 2 + (C0 * sq v.x2) / 2),
      add_comm ((L_twist * sq i23) / 2) ((L_twist * sq i14) / 2)]

theorem m80_plaquette_energy_nonneg
    {C0 L_twist : F} (hC : (0 : F) ≤ C0) (hL : (0 : F) ≤ L_twist)
    (v : m80_Vec4 F) (i14 i23 : F) :
    (0 : F) ≤ m80_plaquetteStoredEnergy C0 L_twist v i14 i23 := by
  unfold m80_plaquetteStoredEnergy
  have hc : ∀ x : F, (0 : F) ≤ (C0 * sq x) / 2 :=
    fun x => m80_div_nonneg (mul_nonneg hC (sq_nonneg x)) two_pos
  have hl : ∀ i : F, (0 : F) ≤ (L_twist * sq i) / 2 :=
    fun i => m80_div_nonneg (mul_nonneg hL (sq_nonneg i)) two_pos
  exact add_nonneg (add_nonneg (add_nonneg (hc v.x1) (hc v.x2))
                               (add_nonneg (hc v.x3) (hc v.x4)))
                   (add_nonneg (hl i14) (hl i23))

/-- **Flagship 11 (`invented_m80_helical_waveguide_implicit_midpoint_energy_and_clausius`)**:
    Exact discrete time-domain energy balance and Clausius entropy positivity for the 4-wire
    passive symplectic Kramers `LC` plaquette:
    1. `(U_1 - U_0) + Q_diss = 0` for ANY step size `dt` (zero symplectic numerical energy drift!),
    2. Unloaded (`G_load = 0`) exact conservation `U_1 = U_0`,
    3. Matched-load (`dt ≥ 0, G_load ≥ 0`) passivity `0 ≤ Q_diss` and `U_1 ≤ U_0`,
    4. Clausius Second-Law positivity `0 ≤ Q_diss / T_load` for any reservoir temperature `T_load > 0`. -/
theorem invented_m80_helical_waveguide_implicit_midpoint_energy_and_clausius
    {C0 L_twist G_load dt T_load : F}
    {v0 v1 : m80_Vec4 F} {i14_0 i14_1 i23_0 i23_1 : F}
    (h_step : m80_PlaquetteMidpointStep C0 L_twist G_load dt v0 v1 i14_0 i14_1 i23_0 i23_1) :
    (m80_plaquetteStoredEnergy C0 L_twist v1 i14_1 i23_1 -
     m80_plaquetteStoredEnergy C0 L_twist v0 i14_0 i23_0) +
      m80_plaquetteStepJoule G_load dt v0 v1 = 0 ∧
    (G_load = 0 →
      m80_plaquetteStoredEnergy C0 L_twist v1 i14_1 i23_1 =
      m80_plaquetteStoredEnergy C0 L_twist v0 i14_0 i23_0) ∧
    ((0 : F) ≤ dt → (0 : F) ≤ G_load →
      (0 : F) ≤ m80_plaquetteStepJoule G_load dt v0 v1 ∧
      m80_plaquetteStoredEnergy C0 L_twist v1 i14_1 i23_1 ≤
        m80_plaquetteStoredEnergy C0 L_twist v0 i14_0 i23_0) ∧
    ((0 : F) ≤ dt → (0 : F) ≤ G_load → (0 : F) < T_load →
      (0 : F) ≤ m80_plaquetteStepJoule G_load dt v0 v1 / T_load) := by
  have h_pair14 : ∀ vm1 vm4 im14 : F,
      (((dt * (-im14 - G_load * vm1)) * vm1 + (dt * (im14 - G_load * vm4)) * vm4) +
       (dt * (vm1 - vm4)) * im14) +
      dt * (G_load * (sq vm1 + sq vm4)) = 0 := by
    intro vm1 vm4 im14
    unfold sq
    calc (((dt * (-im14 - G_load * vm1)) * vm1 + (dt * (im14 - G_load * vm4)) * vm4) +
          (dt * (vm1 - vm4)) * im14) + dt * (G_load * (vm1 * vm1 + vm4 * vm4))
      _ = dt * ((((-im14 - G_load * vm1) * vm1 + (im14 - G_load * vm4) * vm4) +
                  (vm1 - vm4) * im14) + G_load * (vm1 * vm1 + vm4 * vm4)) := by
            rw [mul_assoc dt (-im14 - G_load * vm1) vm1,
                mul_assoc dt (im14 - G_load * vm4) vm4,
                mul_assoc dt (vm1 - vm4) im14,
                ← mul_add dt, ← mul_add dt, ← mul_add dt]
      _ = dt * 0 := by
            apply congrArg (fun t => dt * t)
            have h1 : (-im14 - G_load * vm1) * vm1 = -(im14 * vm1) + (-(G_load * (vm1 * vm1))) := by
              rw [sub_mul, neg_mul, sub_eq_add_neg, mul_assoc G_load vm1 vm1]
            have h2 : (im14 - G_load * vm4) * vm4 = im14 * vm4 + (-(G_load * (vm4 * vm4))) := by
              rw [sub_mul, sub_eq_add_neg, mul_assoc G_load vm4 vm4]
            have h3 : (vm1 - vm4) * im14 = im14 * vm1 + (-(im14 * vm4)) := by
              rw [sub_mul, mul_comm vm1 im14, mul_comm vm4 im14, sub_eq_add_neg]
            rw [h1, h2, h3,
                add_add_add_comm (-(im14 * vm1)) (-(G_load * (vm1 * vm1)))
                                 (im14 * vm4) (-(G_load * (vm4 * vm4))),
                ← neg_add (G_load * (vm1 * vm1)) (G_load * (vm4 * vm4)),
                ← mul_add G_load (vm1 * vm1) (vm4 * vm4),
                add_comm (-(im14 * vm1) + im14 * vm4) (-(G_load * (vm1 * vm1 + vm4 * vm4))),
                add_assoc (-(G_load * (vm1 * vm1 + vm4 * vm4)))
                          (-(im14 * vm1) + im14 * vm4)
                          (im14 * vm1 + (-(im14 * vm4))),
                add_add_add_comm (-(im14 * vm1)) (im14 * vm4) (im14 * vm1) (-(im14 * vm4)),
                neg_add_cancel (im14 * vm1), add_neg_cancel (im14 * vm4),
                add_zero, add_zero,
                neg_add_cancel (G_load * (vm1 * vm1 + vm4 * vm4))]
      _ = 0 := mul_zero dt
  have h_pair23 : ∀ vm2 vm3 im23 : F,
      (((dt * (-im23 - G_load * vm2)) * vm2 + (dt * (-im23 - G_load * vm3)) * vm3) +
       (dt * (vm2 + vm3)) * im23) +
      dt * (G_load * (sq vm2 + sq vm3)) = 0 := by
    intro vm2 vm3 im23
    unfold sq
    calc (((dt * (-im23 - G_load * vm2)) * vm2 + (dt * (-im23 - G_load * vm3)) * vm3) +
          (dt * (vm2 + vm3)) * im23) + dt * (G_load * (vm2 * vm2 + vm3 * vm3))
      _ = dt * ((((-im23 - G_load * vm2) * vm2 + (-im23 - G_load * vm3) * vm3) +
                  (vm2 + vm3) * im23) + G_load * (vm2 * vm2 + vm3 * vm3)) := by
            rw [mul_assoc dt (-im23 - G_load * vm2) vm2,
                mul_assoc dt (-im23 - G_load * vm3) vm3,
                mul_assoc dt (vm2 + vm3) im23,
                ← mul_add dt, ← mul_add dt, ← mul_add dt]
      _ = dt * 0 := by
            apply congrArg (fun t => dt * t)
            have h1 : (-im23 - G_load * vm2) * vm2 = -(im23 * vm2) + (-(G_load * (vm2 * vm2))) := by
              rw [sub_mul, neg_mul, sub_eq_add_neg, mul_assoc G_load vm2 vm2]
            have h2 : (-im23 - G_load * vm3) * vm3 = -(im23 * vm3) + (-(G_load * (vm3 * vm3))) := by
              rw [sub_mul, neg_mul, sub_eq_add_neg, mul_assoc G_load vm3 vm3]
            have h3 : (vm2 + vm3) * im23 = im23 * vm2 + im23 * vm3 := by
              rw [add_mul, mul_comm vm2 im23, mul_comm vm3 im23]
            rw [h1, h2, h3,
                add_add_add_comm (-(im23 * vm2)) (-(G_load * (vm2 * vm2)))
                                 (-(im23 * vm3)) (-(G_load * (vm3 * vm3))),
                ← neg_add (G_load * (vm2 * vm2)) (G_load * (vm3 * vm3)),
                ← mul_add G_load (vm2 * vm2) (vm3 * vm3),
                add_comm (-(im23 * vm2) + (-(im23 * vm3))) (-(G_load * (vm2 * vm2 + vm3 * vm3))),
                add_assoc (-(G_load * (vm2 * vm2 + vm3 * vm3)))
                          (-(im23 * vm2) + (-(im23 * vm3)))
                          (im23 * vm2 + im23 * vm3),
                add_add_add_comm (-(im23 * vm2)) (-(im23 * vm3)) (im23 * vm2) (im23 * vm3),
                neg_add_cancel (im23 * vm2), neg_add_cancel (im23 * vm3),
                add_zero, add_zero,
                neg_add_cancel (G_load * (vm2 * vm2 + vm3 * vm3))]
      _ = 0 := mul_zero dt
  have h_group8 : ∀ a1 a2 a3 a4 b14 b23 j14 j23 : F,
      (((a1 + a2) + (a3 + a4)) + (b14 + b23)) + (j14 + j23) =
      (((a1 + a4) + b14) + j14) + (((a2 + a3) + b23) + j23) := by
    intro a1 a2 a3 a4 b14 b23 j14 j23
    calc (((a1 + a2) + (a3 + a4)) + (b14 + b23)) + (j14 + j23)
      _ = (((a1 + a4) + (a2 + a3)) + (b14 + b23)) + (j14 + j23) := by
            rw [add_comm a3 a4, add_add_add_comm a1 a2 a4 a3]
      _ = (((a1 + a4) + b14) + ((a2 + a3) + b23)) + (j14 + j23) := by
            rw [add_add_add_comm (a1 + a4) (a2 + a3) b14 b23]
      _ = (((a1 + a4) + b14) + j14) + (((a2 + a3) + b23) + j23) :=
            add_add_add_comm ((a1 + a4) + b14) ((a2 + a3) + b23) j14 j23
  have h_balance :
      (m80_plaquetteStoredEnergy C0 L_twist v1 i14_1 i23_1 -
       m80_plaquetteStoredEnergy C0 L_twist v0 i14_0 i23_0) +
        m80_plaquetteStepJoule G_load dt v0 v1 = 0 := by
    unfold m80_plaquetteStoredEnergy
    rw [← sub_add_sub_comm
          (((C0 * sq v1.x1) / 2 + (C0 * sq v1.x2) / 2) +
           ((C0 * sq v1.x3) / 2 + (C0 * sq v1.x4) / 2))
          (((C0 * sq v0.x1) / 2 + (C0 * sq v0.x2) / 2) +
           ((C0 * sq v0.x3) / 2 + (C0 * sq v0.x4) / 2))
          ((L_twist * sq i14_1) / 2 + (L_twist * sq i23_1) / 2)
          ((L_twist * sq i14_0) / 2 + (L_twist * sq i23_0) / 2),
        ← sub_add_sub_comm
          ((C0 * sq v1.x1) / 2 + (C0 * sq v1.x2) / 2)
          ((C0 * sq v0.x1) / 2 + (C0 * sq v0.x2) / 2)
          ((C0 * sq v1.x3) / 2 + (C0 * sq v1.x4) / 2)
          ((C0 * sq v0.x3) / 2 + (C0 * sq v0.x4) / 2),
        ← sub_add_sub_comm ((C0 * sq v1.x1) / 2) ((C0 * sq v0.x1) / 2)
                           ((C0 * sq v1.x2) / 2) ((C0 * sq v0.x2) / 2),
        ← sub_add_sub_comm ((C0 * sq v1.x3) / 2) ((C0 * sq v0.x3) / 2)
                           ((C0 * sq v1.x4) / 2) ((C0 * sq v0.x4) / 2),
        ← sub_add_sub_comm ((L_twist * sq i14_1) / 2) ((L_twist * sq i14_0) / 2)
                           ((L_twist * sq i23_1) / 2) ((L_twist * sq i23_0) / 2),
        midpoint_quadratic_diff C0 v1.x1 v0.x1,
        midpoint_quadratic_diff C0 v1.x2 v0.x2,
        midpoint_quadratic_diff C0 v1.x3 v0.x3,
        midpoint_quadratic_diff C0 v1.x4 v0.x4,
        midpoint_quadratic_diff L_twist i14_1 i14_0,
        midpoint_quadratic_diff L_twist i23_1 i23_0]
    show (((C0 * (v1.x1 - v0.x1)) * m80_mid v0.x1 v1.x1 +
           (C0 * (v1.x2 - v0.x2)) * m80_mid v0.x2 v1.x2) +
          ((C0 * (v1.x3 - v0.x3)) * m80_mid v0.x3 v1.x3 +
           (C0 * (v1.x4 - v0.x4)) * m80_mid v0.x4 v1.x4)) +
         ((L_twist * (i14_1 - i14_0)) * m80_mid i14_0 i14_1 +
          (L_twist * (i23_1 - i23_0)) * m80_mid i23_0 i23_1) +
         m80_plaquetteStepJoule G_load dt v0 v1 = 0
    rw [h_step.kcl1, h_step.kcl2, h_step.kcl3, h_step.kcl4,
        h_step.faraday14, h_step.faraday23]
    have hjoule_split :
        m80_plaquetteStepJoule G_load dt v0 v1 =
        dt * (G_load * (sq (m80_mid v0.x1 v1.x1) + sq (m80_mid v0.x4 v1.x4))) +
        dt * (G_load * (sq (m80_mid v0.x2 v1.x2) + sq (m80_mid v0.x3 v1.x3))) := by
      unfold m80_plaquetteStepJoule
      rw [← mul_add dt, ← mul_add G_load,
          add_add_add_comm (sq (m80_mid v0.x1 v1.x1)) (sq (m80_mid v0.x4 v1.x4))
                           (sq (m80_mid v0.x2 v1.x2)) (sq (m80_mid v0.x3 v1.x3)),
          add_comm (sq (m80_mid v0.x4 v1.x4)) (sq (m80_mid v0.x3 v1.x3))]
    rw [hjoule_split, h_group8, h_pair14, h_pair23, add_zero]
  have h_unloaded :
      G_load = 0 →
      m80_plaquetteStoredEnergy C0 L_twist v1 i14_1 i23_1 =
      m80_plaquetteStoredEnergy C0 L_twist v0 i14_0 i23_0 := by
    intro hG0
    have hq0 : m80_plaquetteStepJoule G_load dt v0 v1 = 0 := by
      unfold m80_plaquetteStepJoule
      rw [hG0, zero_mul, mul_zero]
    have hb := h_balance
    rw [hq0, add_zero] at hb
    exact sub_eq_zero_iff.mp hb
  have h_jq_nonneg :
      (0 : F) ≤ dt → (0 : F) ≤ G_load →
      (0 : F) ≤ m80_plaquetteStepJoule G_load dt v0 v1 := by
    intro hdt hG
    unfold m80_plaquetteStepJoule
    exact mul_nonneg hdt (mul_nonneg hG
      (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
                  (add_nonneg (sq_nonneg _) (sq_nonneg _))))
  refine ⟨h_balance, h_unloaded, ?_, ?_⟩
  · intro hdt hG
    have hq_nn := h_jq_nonneg hdt hG
    have hdiff_eq :
        m80_plaquetteStoredEnergy C0 L_twist v0 i14_0 i23_0 -
        m80_plaquetteStoredEnergy C0 L_twist v1 i14_1 i23_1 =
        m80_plaquetteStepJoule G_load dt v0 v1 := by
      have hneg := eq_neg_of_add_eq_zero h_balance
      rw [neg_sub] at hneg
      exact hneg.symm
    have hle :
        m80_plaquetteStoredEnergy C0 L_twist v1 i14_1 i23_1 ≤
        m80_plaquetteStoredEnergy C0 L_twist v0 i14_0 i23_0 := by
      apply hyst_sub_nonneg_iff.mp
      rw [hdiff_eq]
      exact hq_nn
    exact ⟨hq_nn, hle⟩
  · intro hdt hG hT
    exact m80_div_nonneg (h_jq_nonneg hdt hG) hT

/-! ### Part 10: Concrete Rational Disordered Helical vs. Bosonic Transmission Witness -/

def m80_sixteen : F :=
  (4 : F) * 4

def m80_powNat (x : F) : Nat → F
  | 0 => 1
  | k + 1 => m80_powNat x k * x

/-- Concrete non-uniform disordered Kramers defect chain alternating between `+J_2` and `-J_2`
    phase-inverting strong scatterers (`s21_k = (-1)^k`). -/
def m80_concreteAltKramersStage (k : Nat) : m80_Mat2 F :=
  if k % 2 = 0 then m80_J2Mat else m80_mat2Neg m80_J2Mat

theorem m80_neg_J2_is_lossless_skew :
    m80_IsKramersSkewSymmetric2 (m80_mat2Neg (m80_J2Mat (F := F))) ∧
    m80_IsLosslessOrthogonal2 (m80_mat2Neg (m80_J2Mat (F := F))) := by
  refine ⟨?_, ?_⟩
  · apply m80_mat2_ext
    · exact (neg_zero (F := F)).trans (neg_neg (0 : F)).symm
    · exact (neg_neg (-1 : F)).symm
    · rfl
    · exact (neg_zero (F := F)).trans (neg_neg (0 : F)).symm
  · apply m80_mat2_ext
    · show (-(0 : F)) * (-(0 : F)) + (-(1 : F)) * (-(1 : F)) = 1
      rw [neg_zero, mul_zero, zero_add, neg_mul_neg, one_mul]
    · show (-(0 : F)) * (-(-1 : F)) + (-(1 : F)) * (-(0 : F)) = 0
      rw [neg_zero, zero_mul, mul_zero, add_zero]
    · show (-(-1 : F)) * (-(0 : F)) + (-(0 : F)) * (-(1 : F)) = 0
      rw [neg_zero, mul_zero, zero_mul, add_zero]
    · show (-(-1 : F)) * (-(-1 : F)) + (-(0 : F)) * (-(0 : F)) = 1
      rw [neg_neg, one_mul, neg_zero, mul_zero, add_zero]

theorem m80_concrete_alt_stage_is_lossless_skew (k : Nat) :
    m80_IsKramersSkewSymmetric2 (m80_concreteAltKramersStage (F := F) k) ∧
    m80_IsLosslessOrthogonal2 (m80_concreteAltKramersStage (F := F) k) := by
  unfold m80_concreteAltKramersStage
  cases Nat.decEq (k % 2) 0 with
  | isTrue h0 =>
    rw [if_pos h0]
    exact m80_identity_kramers_is_lossless_skew
  | isFalse hne =>
    rw [if_neg hne]
    exact m80_neg_J2_is_lossless_skew

/-- **Flagship 12 (`invented_m80_concrete_disordered_helical_vs_bosonic_transmission_witness`)**:
    Concrete rational comparison across `K = 4` strong defects:
    - On the bosonic transmission line (`G_0 = 1, Y_def = 2`), each defect reflects
      `S_11 = -1/2 ≠ 0` and transmits `S_21 = 1/2`, collapsing 4-stage transmission to
      `(1/2)^4 = 1/16 < 1` (`15/16 = 93.75%` loss!).
    - On the Kramers helical waveguide across `K = 4` non-uniform strong defects, total back-reflection
      is `0` identically and total power transmission is `1 = 16/16` (`16×` the bosonic `1/16`!). -/
theorem invented_m80_concrete_disordered_helical_vs_bosonic_transmission_witness :
    m80_bosonicShuntS11 (1 : F) 2 = -((1 : F) / 2) ∧
    m80_bosonicShuntS11 (1 : F) 2 ≠ 0 ∧
    m80_bosonicShuntS21 (1 : F) 2 = (1 : F) / 2 ∧
    m80_powNat (m80_bosonicShuntS21 (1 : F) 2) 4 = (1 : F) / m80_sixteen ∧
    (m80_cascadeKChain (m80_concreteAltKramersStage (F := F)) 4).m11 = 0 ∧
    (m80_cascadeKChain (m80_concreteAltKramersStage (F := F)) 4).m22 = 0 ∧
    sq (m80_cascadeKChain (m80_concreteAltKramersStage (F := F)) 4).m21 = 1 ∧
    (1 : F) = m80_sixteen / m80_sixteen ∧
    sq (m80_cascadeKChain (m80_concreteAltKramersStage (F := F)) 4).m21 =
      m80_sixteen * m80_powNat (m80_bosonicShuntS21 (1 : F) 2) 4 ∧
    m80_powNat (m80_bosonicShuntS21 (1 : F) 2) 4 <
      sq (m80_cascadeKChain (m80_concreteAltKramersStage (F := F)) 4).m21 := by
  have h16_pos : (0 : F) < m80_sixteen := OrderedField.mul_pos four_pos four_pos
  have h16_ne : (m80_sixteen : F) ≠ 0 := ne_of_gt h16_pos
  have hden4 : (2 : F) * 1 + 2 = (2 : F) * 2 := by
    rw [mul_one, m80_two_mul_two]
    rfl
  have h2_over_4 : (2 : F) / ((2 : F) * 2) = (1 : F) / 2 := by
    calc (2 : F) / ((2 : F) * 2)
      _ = ((1 : F) * 2) / ((2 : F) * 2) := by rw [one_mul]
      _ = ((1 : F) / 2) * ((2 : F) / 2) := (m80_div_mul_div_comm two_ne_zero two_ne_zero).symm
      _ = (1 : F) / 2 := by rw [m80_div_self two_ne_zero, mul_one]
  have hbs21 : m80_bosonicShuntS21 (1 : F) 2 = (1 : F) / 2 := by
    unfold m80_bosonicShuntS21
    rw [hden4, mul_one, h2_over_4]
  have hbs11 : m80_bosonicShuntS11 (1 : F) 2 = -((1 : F) / 2) := by
    unfold m80_bosonicShuntS11
    rw [hden4, m80_neg_div, h2_over_4]
  have hbs11_ne : m80_bosonicShuntS11 (1 : F) 2 ≠ 0 :=
    (invented_m80_bosonic_reciprocal_waveguide_impurity_backscattering_nogo.2.2.2
      OrderedField.zero_lt_one two_pos).1
  have hpow2 : m80_powNat ((1 : F) / 2) 2 = (1 : F) / 4 := by
    show ((1 * ((1 : F) / 2)) * ((1 : F) / 2)) = (1 : F) / 4
    rw [one_mul, m80_div_mul_div_comm two_ne_zero two_ne_zero, mul_one, m80_two_mul_two]
  have hpow4 : m80_powNat (m80_bosonicShuntS21 (1 : F) 2) 4 = (1 : F) / m80_sixteen := by
    rw [hbs21]
    show (((m80_powNat ((1 : F) / 2) 2) * ((1 : F) / 2)) * ((1 : F) / 2)) = (1 : F) / m80_sixteen
    rw [mul_assoc (m80_powNat ((1 : F) / 2) 2) ((1 : F) / 2) ((1 : F) / 2),
        m80_div_mul_div_comm two_ne_zero two_ne_zero, mul_one, m80_two_mul_two,
        hpow2, m80_div_mul_div_comm four_ne_zero four_ne_zero, mul_one]
    rfl
  have hhel := invented_m80_arbitrary_k_defect_chain_hundred_percent_transmission_by_induction
    4 (m80_concreteAltKramersStage (F := F))
    (fun k _ => m80_concrete_alt_stage_is_lossless_skew k)
  have h16_div : (1 : F) = m80_sixteen / m80_sixteen := (m80_div_self h16_ne).symm
  have hratio :
      sq (m80_cascadeKChain (m80_concreteAltKramersStage (F := F)) 4).m21 =
      m80_sixteen * m80_powNat (m80_bosonicShuntS21 (1 : F) 2) 4 := by
    rw [hhel.2.2.2.2.1, hpow4, mul_div_cancel_left 1 h16_ne]
  have hlt :
      m80_powNat (m80_bosonicShuntS21 (1 : F) 2) 4 <
      sq (m80_cascadeKChain (m80_concreteAltKramersStage (F := F)) 4).m21 := by
    rw [hpow4, hhel.2.2.2.2.1]
    have h15_pos : (0 : F) < ((3 : F) + 4 * 3) / m80_sixteen :=
      div_pos (add_pos three_pos (OrderedField.mul_pos four_pos three_pos)) h16_pos
    have hsum16 : (1 : F) + ((3 : F) + 4 * 3) = m80_sixteen := by
      have h13 : (1 : F) + 3 = 4 := by
        show (1 : F) + (((1 : F) + 1) + 1) = ((1 : F) + 1) + ((1 : F) + 1)
        rw [← add_assoc 1 ((1 : F) + 1) 1, add_comm (1 : F) ((1 : F) + 1), add_assoc]
      calc (1 : F) + ((3 : F) + 4 * 3)
        _ = ((1 : F) + 3) + 4 * 3 := (add_assoc 1 3 (4 * 3)).symm
        _ = (4 : F) * 1 + 4 * 3 := by rw [h13, mul_one]
        _ = (4 : F) * (1 + 3) := (mul_add 4 1 3).symm
        _ = m80_sixteen := by rw [h13]; rfl
    apply m80_lt_of_add_pos h15_pos
    rw [m80_div_add_div_same, hsum16, m80_div_self h16_ne]
  exact ⟨hbs11, hbs11_ne, hbs21, hpow4, hhel.2.2.1, hhel.2.2.2.1,
         hhel.2.2.2.2.1, h16_div, hratio, hlt⟩


omit [OrderedField F] in
private theorem m80_nof_sub_self {K : Type u} [NonOrderedField K] (a : K) :
    a - a = NonOrderedField.zero := by
  rw [NonOrderedField.sub_def]
  exact NonOrderedField.add_neg_cancel a

omit [OrderedField F] in
private theorem m80_nof_neg_zero {K : Type u} [NonOrderedField K] :
    -(NonOrderedField.zero : K) = NonOrderedField.zero := by
  have h := NonOrderedField.add_neg_cancel (NonOrderedField.zero : K)
  rw [NonOrderedField.zero_add] at h
  exact h

omit [OrderedField F] in
private theorem m80_nof_neg_neg {K : Type u} [NonOrderedField K] (a : K) : -(-a) = a := by
  have h1 : (-a) + (-(-a)) = NonOrderedField.zero := NonOrderedField.add_neg_cancel (-a)
  have h2 : (-a) + a = NonOrderedField.zero := NonOrderedField.neg_add_cancel a
  have h3 : a + ((-a) + (-(-a))) = a + ((-a) + a) := by rw [h1, h2]
  rw [← NonOrderedField.add_assoc, ← NonOrderedField.add_assoc,
      NonOrderedField.add_neg_cancel, NonOrderedField.zero_add, NonOrderedField.zero_add] at h3
  exact h3

omit [OrderedField F] in
private theorem m80_nof_zero_mul {K : Type u} [NonOrderedField K] (a : K) :
    NonOrderedField.zero * a = NonOrderedField.zero := by
  have h : NonOrderedField.zero * a + NonOrderedField.zero * a =
      NonOrderedField.zero * a + NonOrderedField.zero := by
    rw [← NonOrderedField.right_distrib, NonOrderedField.zero_add, NonOrderedField.add_zero]
  have h2 := congrArg (fun x => (-(NonOrderedField.zero * a)) + x) h
  dsimp only at h2
  rw [← NonOrderedField.add_assoc, ← NonOrderedField.add_assoc,
      NonOrderedField.neg_add_cancel, NonOrderedField.zero_add, NonOrderedField.zero_add] at h2
  exact h2

omit [OrderedField F] in
private theorem m80_nof_mul_zero {K : Type u} [NonOrderedField K] (a : K) :
    a * NonOrderedField.zero = NonOrderedField.zero := by
  rw [NonOrderedField.mul_comm, m80_nof_zero_mul]

omit [OrderedField F] in
/-- Redheffer star-product right-identity & gauge equivalence lifted to arbitrary `NonOrderedField K`. -/
theorem m80_redheffer_gauge_equiv_nof
    {K : Type u} [NonOrderedField K] (SA : m80_Mat2 K) :
    let S_id : m80_Mat2 K := ⟨NonOrderedField.zero, NonOrderedField.one, NonOrderedField.one, NonOrderedField.zero⟩
    (NonOrderedField.one - SA.m22 * S_id.m11 = NonOrderedField.one) ∧
    (SA.m11 + (SA.m12 * S_id.m11) * SA.m21 = SA.m11) ∧
    ((SA.m12 * NonOrderedField.one) * S_id.m12 = SA.m12) ∧
    ((S_id.m21 * NonOrderedField.one) * SA.m21 = SA.m21) ∧
    ((-(-SA.m11)) - SA.m11 = NonOrderedField.zero) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [m80_nof_mul_zero, NonOrderedField.sub_def, m80_nof_neg_zero, NonOrderedField.add_zero]
  · rw [m80_nof_mul_zero, m80_nof_zero_mul, NonOrderedField.add_zero]
  · rw [NonOrderedField.mul_one, NonOrderedField.mul_one]
  · rw [NonOrderedField.mul_one, NonOrderedField.one_mul]
  · rw [m80_nof_neg_neg, m80_nof_sub_self]

#print axioms m80_redheffer_gauge_equiv_nof

end KramersSymplecticTimeReversalBackscatteringImmunityModule
