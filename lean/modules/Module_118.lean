/-! ## Module 118: Topolectrical `SO(3)` & Spinor Quaternion `Q_8` Non-Abelian Circuit-Node Braiding, Dirac Belt-Trick `4π` Spinor Periodicity, & `n`-Strand Artin Braid Group `B_n` Switchboards (`Init`-Only, Zero `Classical.choice`) -/

section TopolectricalNonAbelianSO3QuaternionBraidingCircuitModule

/-- `3`-rail differential voltage state `(v_1, v_2, v_3)` for `SO(3)` topolectrical braiding. -/
abbrev M118Vec3 (F : Type u) := F × F × F

/-- `4`-rail differential spinor voltage state `(w, x, y, z)` for `Sp(1)` / Quaternion `Q_8` braiding. -/
abbrev M118Vec4 (F : Type u) := F × F × F × F

/-- Coordinate extensionality on `M118Vec4`. -/
theorem m118_vec4_ext {G : Type u} {u v : M118Vec4 G}
    (h1 : u.1 = v.1) (h2 : u.2.1 = v.2.1)
    (h3 : u.2.2.1 = v.2.2.1) (h4 : u.2.2.2 = v.2.2.2) : u = v := by
  rcases u with ⟨u1, u2, u3, u4⟩
  rcases v with ⟨v1, v2, v3, v4⟩
  dsimp only at h1 h2 h3 h4
  rw [h1, h2, h3, h4]

variable {F : Type u} [OrderedField F]

/-- `SO(3)` 90-degree differential transformer braid exchange of rails `1` and `2`: `(x, y, z) ↦ (y, -x, z)`. -/
def m118R12 (v : M118Vec3 F) : M118Vec3 F := (v.2.1, (-v.1, v.2.2))

/-- `SO(3)` 90-degree differential transformer braid exchange of rails `2` and `3`: `(x, y, z) ↦ (x, z, -y)`. -/
def m118R23 (v : M118Vec3 F) : M118Vec3 F := (v.1, (v.2.2, -v.2.1))

/-- Inverse `SO(3)` braid `R_12⁻¹`: `(x, y, z) ↦ (-y, x, z)`. -/
def m118R12Inv (v : M118Vec3 F) : M118Vec3 F := (-v.2.1, (v.1, v.2.2))

/-- Inverse `SO(3)` braid `R_23⁻¹`: `(x, y, z) ↦ (x, -z, y)`. -/
def m118R23Inv (v : M118Vec3 F) : M118Vec3 F := (v.1, (-v.2.2, v.2.1))

/-- Euclidean 3-rail norm squared. -/
def m118NormSq3 (v : M118Vec3 F) : F := (sq v.1 + sq v.2.1) + sq v.2.2

/-- Hamilton quaternion `Q_I` 4-rail skew-orthogonal circuit operator: `(w, x, y, z) ↦ (-x, w, -z, y)`. -/
def m118QuatI (v : M118Vec4 F) : M118Vec4 F := (-v.2.1, (v.1, (-v.2.2.2, v.2.2.1)))

/-- Hamilton quaternion `Q_J` 4-rail skew-orthogonal circuit operator: `(w, x, y, z) ↦ (-y, z, w, -x)`. -/
def m118QuatJ (v : M118Vec4 F) : M118Vec4 F := (-v.2.2.1, (v.2.2.2, (v.1, -v.2.1)))

/-- Hamilton quaternion `Q_K` 4-rail skew-orthogonal circuit operator: `(w, x, y, z) ↦ (-z, -y, x, w)`. -/
def m118QuatK (v : M118Vec4 F) : M118Vec4 F := (-v.2.2.2, (-v.2.2.1, (v.2.1, v.1)))

/-- Negation `-v` on 4-rail spinor bus. -/
def m118Neg4 (v : M118Vec4 F) : M118Vec4 F := (-v.1, (-v.2.1, (-v.2.2.1, -v.2.2.2)))

/-- Addition `u + v` on 4-rail spinor bus. -/
def m118Add4 (u v : M118Vec4 F) : M118Vec4 F :=
  (u.1 + v.1, (u.2.1 + v.2.1, (u.2.2.1 + v.2.2.1, u.2.2.2 + v.2.2.2)))

/-- Scalar multiplication `s • v` on 4-rail spinor bus. -/
def m118Scale4 (s : F) (v : M118Vec4 F) : M118Vec4 F :=
  (s * v.1, (s * v.2.1, (s * v.2.2.1, s * v.2.2.2)))

/-- Scaled `Sp(1)` spinor half-turn braid generator `S̃_12 v = v + Q_K v`. -/
def m118SpinBraid12 (v : M118Vec4 F) : M118Vec4 F := m118Add4 v (m118QuatK v)

/-- Scaled `Sp(1)` spinor half-turn braid generator `S̃_23 v = v + Q_I v`. -/
def m118SpinBraid23 (v : M118Vec4 F) : M118Vec4 F := m118Add4 v (m118QuatI v)

/-- General `N`-rail elementary signed Artin braid switch swapping rail `i` and rail `j` (`v_i ↦ v_j, v_j ↦ -v_i`). -/
def m118ArtinSwitch {N : Nat} (i j : Fin N) (v : Fin N → F) (k : Fin N) : F :=
  if k = i then v j else if k = j then -(v i) else v k

/-- **Theorem 118.1 (Abelian Single-Rail Scalar Transfer Commutativity — Topological Memory No-Go)**:
    Cascading any two single-rail complex transfer factors `(a_1, b_1)` and `(a_2, b_2)` (`F × F` complex
    multiplication) yields identical output regardless of chronological order (`z_1 * z_2 = z_2 * z_1`). -/
theorem invented_m118_abelian_single_rail_phase_shifter_cascade_commutativity_nogo
    (a_1 b_1 a_2 b_2 : F) :
    (a_1 * a_2 - b_1 * b_2, a_1 * b_2 + b_1 * a_2) =
    (a_2 * a_1 - b_2 * b_1, a_2 * b_1 + b_2 * a_1) := by
  rw [mul_comm a_1 a_2, mul_comm b_1 b_2, mul_comm a_1 b_2, mul_comm b_1 a_2,
      add_comm (b_2 * a_1) (a_2 * b_1)]

/-- **Theorem 118.2 (Topolectrical `SO(3)` Three-Rail Braid Generators Exact Energy Conservation & Invertibility)**:
    Both `R_12` and `R_23` conserve 3-rail electromagnetic energy `m118NormSq3` identically and are
    inverted cleanly by `R_12⁻¹` and `R_23⁻¹`! -/
theorem invented_m118_topolectrical_so3_three_rail_braid_generators_orthogonality
    (v : M118Vec3 F) :
    (m118NormSq3 (m118R12 v) = m118NormSq3 v) ∧
    (m118NormSq3 (m118R23 v) = m118NormSq3 v) ∧
    (m118R12Inv (m118R12 v) = v) ∧
    (m118R23Inv (m118R23 v) = v) := by
  rcases v with ⟨x, y, z⟩
  unfold m118NormSq3 m118R12 m118R23 m118R12Inv m118R23Inv
  dsimp only
  have hneg : ∀ u : F, sq (-u) = sq u := by intro u; unfold sq; rw [neg_mul_neg]
  have he12 : (sq y + sq (-x)) + sq z = (sq x + sq y) + sq z := by
    rw [hneg x, add_comm (sq y) (sq x)]
  have he23 : (sq x + sq z) + sq (-y) = (sq x + sq y) + sq z := by
    rw [hneg y, add_assoc (sq x) (sq z) (sq y), add_comm (sq z) (sq y), ← add_assoc]
  have hi12 : (-(-x), (y, z)) = (x, (y, z)) := by rw [neg_neg]
  have hi23 : (x, (-(-y), z)) = (x, (y, z)) := by rw [neg_neg]
  exact ⟨he12, he23, hi12, hi23⟩

/-- **Theorem 118.3 (Exact Topolectrical `SO(3)` Artin / Yang–Baxter Braid Group Relation)**:
    On a 3-rail differential `LC` circuit bus, `R_12 ∘ R_23 ∘ R_12` and `R_23 ∘ R_12 ∘ R_23` both map
    every `(x, y, z)` identically to `(z, -y, x)`! -/
theorem invented_m118_topolectrical_so3_artin_yang_baxter_braid_identity
    (v : M118Vec3 F) :
    m118R12 (m118R23 (m118R12 v)) = (v.2.2, (-v.2.1, v.1)) ∧
    m118R23 (m118R12 (m118R23 v)) = (v.2.2, (-v.2.1, v.1)) ∧
    m118R12 (m118R23 (m118R12 v)) = m118R23 (m118R12 (m118R23 v)) := by
  rcases v with ⟨x, y, z⟩
  unfold m118R12 m118R23
  dsimp only
  rw [neg_neg]
  exact ⟨rfl, rfl, rfl⟩

/-- **Theorem 118.4 (Non-Abelian Chronological Order-Dependent Orthogonal Port Routing)**:
    Exciting Rail `1` with `(V_0, 0, 0)` (`V_0 ≠ 0`):
    - Applying `R_23` then `R_12` routes `100%` of the signal to **Rail `2`** (`(0, -V_0, 0)`), whereas
    - Applying `R_12` then `R_23` routes `100%` of the signal to **Rail `3`** (`(0, 0, V_0)`),
    with **exact zero inner product (`0`)**! -/
theorem invented_m118_topolectrical_so3_strict_order_dependent_rail_routing
    {V_0 : F} (hV : V_0 ≠ 0) :
    let out_A := m118R12 (m118R23 (V_0, (0, 0)))
    let out_B := m118R23 (m118R12 (V_0, (0, 0)))
    (out_A = (0, (-V_0, 0))) ∧
    (out_B = (0, (0, V_0))) ∧
    ((out_A.1 * out_B.1 + out_A.2.1 * out_B.2.1) + out_A.2.2 * out_B.2.2 = 0) ∧
    (out_A ≠ out_B) := by
  dsimp only
  unfold m118R12 m118R23
  dsimp only
  rw [neg_zero, neg_neg]
  have horth : ((0 : F) * 0 + (-V_0) * 0) + 0 * V_0 = 0 := by
    rw [mul_zero, mul_zero, add_zero, zero_mul, add_zero]
  have hne : ((0 : F), (-V_0, (0 : F))) ≠ (0, (0, V_0)) := by
    intro heq
    have h3 : (0 : F) = V_0 := congrArg (fun p : M118Vec3 F => p.2.2) heq
    exact hV h3.symm
  exact ⟨rfl, rfl, horth, hne⟩

/-- **Theorem 118.5 (4-Rail Differential Spinor Bus Realization of Hamilton's Quaternion Algebra `Q_8`)**:
    The 4-rail skew-orthogonal circuit operators `(Q_I, Q_J, Q_K)` satisfy Hamilton's fundamental
    non-Abelian quaternion identities:
    `Q_I^2 = -id`, `Q_J^2 = -id`, `Q_K^2 = -id`, `Q_I ∘ Q_J = Q_K`, `Q_J ∘ Q_I = -Q_K`,
    `Q_K ∘ Q_I = Q_J`, and `Q_I ∘ Q_K = -Q_J`! -/
theorem invented_m118_four_rail_quaternion_q8_circuit_operators_hamilton_relations
    (v : M118Vec4 F) :
    (m118QuatI (m118QuatI v) = m118Neg4 v) ∧
    (m118QuatJ (m118QuatJ v) = m118Neg4 v) ∧
    (m118QuatK (m118QuatK v) = m118Neg4 v) ∧
    (m118QuatI (m118QuatJ v) = m118QuatK v) ∧
    (m118QuatJ (m118QuatI v) = m118Neg4 (m118QuatK v)) ∧
    (m118QuatK (m118QuatI v) = m118QuatJ v) ∧
    (m118QuatI (m118QuatK v) = m118Neg4 (m118QuatJ v)) := by
  rcases v with ⟨w, x, y, z⟩
  unfold m118QuatI m118QuatJ m118QuatK m118Neg4
  dsimp only
  repeat rw [neg_neg]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Theorem 118.6 (Quaternion `Q_8` 4-Rail Operators Exact Electromagnetic Energy Conservation)**:
    `Q_I`, `Q_J`, and `Q_K` preserve the 4-rail total energy `(sq w + sq x) + (sq y + sq z)` identically! -/
theorem invented_m118_quaternion_circuit_operators_exact_four_rail_energy_conservation
    (w x y z : F) :
    let norm4 := fun u : M118Vec4 F => (sq u.1 + sq u.2.1) + (sq u.2.2.1 + sq u.2.2.2)
    let v : M118Vec4 F := (w, (x, (y, z)))
    norm4 (m118QuatI v) = norm4 v ∧
    norm4 (m118QuatJ v) = norm4 v ∧
    norm4 (m118QuatK v) = norm4 v := by
  dsimp only
  unfold m118QuatI m118QuatJ m118QuatK
  dsimp only
  have hn : ∀ a : F, sq (-a) = sq a := by intro a; unfold sq; rw [neg_mul_neg]
  rw [hn x, hn z, hn y]
  have hI : (sq x + sq w) + (sq z + sq y) = (sq w + sq x) + (sq y + sq z) := by
    rw [add_comm (sq x) (sq w), add_comm (sq z) (sq y)]
  have hJ : (sq y + sq z) + (sq w + sq x) = (sq w + sq x) + (sq y + sq z) :=
    add_comm _ _
  have hK : (sq z + sq y) + (sq x + sq w) = (sq w + sq x) + (sq y + sq z) := by
    rw [add_comm (sq z) (sq y), add_comm (sq x) (sq w), add_comm (sq y + sq z) (sq w + sq x)]
  exact ⟨hI, hJ, hK⟩

/-- **Theorem 118.7 (`Sp(1)` Spinor Double-Cover Half-Angle Braid Generators Satisfy Exact Artin Yang–Baxter)**:
    On the 4-rail spinor bus, `S̃_12 v = v + Q_K v` and `S̃_23 v = v + Q_I v` satisfy the exact Artin
    braid group relation **`S̃_12 (S̃_23 (S̃_12 v)) = S̃_23 (S̃_12 (S̃_23 v)) = 2 • (Q_I v + Q_K v)`**
    via pure quaternion operator anticommutation `(I + K)(I + Q_I)(I + K) = 2 (Q_I + Q_K)`! -/
theorem invented_m118_spinor_double_cover_half_angle_braid_generators_artin_relation
    (v : M118Vec4 F) :
    let target := m118Scale4 2 (m118Add4 (m118QuatI v) (m118QuatK v))
    m118SpinBraid12 (m118SpinBraid23 (m118SpinBraid12 v)) = target ∧
    m118SpinBraid23 (m118SpinBraid12 (m118SpinBraid23 v)) = target ∧
    m118SpinBraid12 (m118SpinBraid23 (m118SpinBraid12 v)) =
      m118SpinBraid23 (m118SpinBraid12 (m118SpinBraid23 v)) := by
  dsimp only
  have hI_add : ∀ a b : M118Vec4 F, m118QuatI (m118Add4 a b) = m118Add4 (m118QuatI a) (m118QuatI b) := by
    intro a b; unfold m118QuatI m118Add4
    apply m118_vec4_ext <;> dsimp only <;> exact neg_add _ _
  have hK_add : ∀ a b : M118Vec4 F, m118QuatK (m118Add4 a b) = m118Add4 (m118QuatK a) (m118QuatK b) := by
    intro a b; unfold m118QuatK m118Add4
    apply m118_vec4_ext <;> dsimp only <;> exact neg_add _ _
  have h_add_comm4 : ∀ a b : M118Vec4 F, m118Add4 a b = m118Add4 b a := by
    intro a b; unfold m118Add4; apply m118_vec4_ext <;> dsimp only <;> exact add_comm _ _
  have h_double4 : ∀ a : M118Vec4 F, m118Add4 a a = m118Scale4 2 a := by
    intro a; unfold m118Add4 m118Scale4
    have h2 : ∀ z : F, z + z = 2 * z := by
      intro z; show z + z = ((1 : F) + 1) * z; rw [add_mul, one_mul]
    apply m118_vec4_ext <;> dsimp only <;> exact h2 _
  have h_scale_add : ∀ a b : M118Vec4 F, m118Add4 (m118Scale4 2 a) (m118Scale4 2 b) = m118Scale4 2 (m118Add4 a b) := by
    intro a b; unfold m118Add4 m118Scale4; apply m118_vec4_ext <;> dsimp only <;> exact (mul_add 2 _ _).symm
  have h_cancel_neg : ∀ a b : M118Vec4 F,
      m118Add4 (m118Add4 a b) (m118Add4 b (m118Neg4 a)) = m118Scale4 2 b := by
    intro a b
    unfold m118Add4 m118Neg4
    rw [← h_double4 b]
    unfold m118Add4
    have hc : ∀ x y : F, (x + y) + (y + -x) = y + y := by
      intro x y
      rw [add_comm y (-x), add_add_add_comm x y (-x) y, add_neg_cancel, zero_add]
    apply m118_vec4_ext <;> dsimp only <;> exact hc _ _
  have h_sqK : ∀ u : M118Vec4 F, m118SpinBraid12 (m118SpinBraid12 u) = m118Scale4 2 (m118QuatK u) := by
    intro u
    unfold m118SpinBraid12
    rw [hK_add, (invented_m118_four_rail_quaternion_q8_circuit_operators_hamilton_relations u).2.2.1]
    exact h_cancel_neg u (m118QuatK u)
  have h_sqI : ∀ u : M118Vec4 F, m118SpinBraid23 (m118SpinBraid23 u) = m118Scale4 2 (m118QuatI u) := by
    intro u
    unfold m118SpinBraid23
    rw [hI_add, (invented_m118_four_rail_quaternion_q8_circuit_operators_hamilton_relations u).1]
    exact h_cancel_neg u (m118QuatI u)
  have h_K_I_K : m118SpinBraid12 (m118QuatI (m118SpinBraid12 v)) = m118Scale4 2 (m118QuatI v) := by
    unfold m118SpinBraid12
    rw [hI_add, hK_add,
        (invented_m118_four_rail_quaternion_q8_circuit_operators_hamilton_relations v).2.2.2.2.2.1,
        (invented_m118_four_rail_quaternion_q8_circuit_operators_hamilton_relations v).2.2.2.2.2.2]
    have hK_neg : ∀ u : M118Vec4 F, m118QuatK (m118Neg4 u) = m118Neg4 (m118QuatK u) := by
      intro u; unfold m118QuatK m118Neg4; apply m118_vec4_ext <;> dsimp only
    rw [hK_neg (m118QuatJ v)]
    have hKJ : m118Neg4 (m118QuatK (m118QuatJ v)) = m118QuatI v := by
      rcases v with ⟨w, x, y, z⟩
      unfold m118Neg4 m118QuatK m118QuatJ m118QuatI
      apply m118_vec4_ext <;> dsimp only <;> (first | rfl | exact neg_neg _)
    rw [hKJ]
    rw [h_add_comm4 (m118QuatI v) (m118Neg4 (m118QuatJ v)),
        h_add_comm4 (m118QuatJ v) (m118QuatI v),
        h_add_comm4 (m118Add4 (m118Neg4 (m118QuatJ v)) (m118QuatI v))
                    (m118Add4 (m118QuatI v) (m118QuatJ v))]
    rw [h_add_comm4 (m118QuatI v) (m118QuatJ v),
        h_add_comm4 (m118Neg4 (m118QuatJ v)) (m118QuatI v)]
    exact h_cancel_neg (m118QuatJ v) (m118QuatI v)
  have h_I_K_I : m118SpinBraid23 (m118QuatK (m118SpinBraid23 v)) = m118Scale4 2 (m118QuatK v) := by
    unfold m118SpinBraid23
    rw [hK_add, hI_add,
        (invented_m118_four_rail_quaternion_q8_circuit_operators_hamilton_relations v).2.2.2.2.2.1,
        (invented_m118_four_rail_quaternion_q8_circuit_operators_hamilton_relations v).2.2.2.2.2.2]
    have hIJ : m118QuatI (m118QuatJ v) = m118QuatK v :=
      (invented_m118_four_rail_quaternion_q8_circuit_operators_hamilton_relations v).2.2.2.1
    rw [hIJ,
        h_add_comm4 (m118QuatK v) (m118QuatJ v),
        h_add_comm4 (m118Neg4 (m118QuatJ v)) (m118QuatK v)]
    exact h_cancel_neg (m118QuatJ v) (m118QuatK v)
  have h_spin12_add : ∀ a b : M118Vec4 F,
      m118SpinBraid12 (m118Add4 a b) = m118Add4 (m118SpinBraid12 a) (m118SpinBraid12 b) := by
    intro a b; unfold m118SpinBraid12 m118QuatK m118Add4
    apply m118_vec4_ext <;> dsimp only
    · rw [neg_add, add_add_add_comm]
    · rw [neg_add, add_add_add_comm]
    · exact add_add_add_comm _ _ _ _
    · exact add_add_add_comm _ _ _ _
  have h_spin23_add : ∀ a b : M118Vec4 F,
      m118SpinBraid23 (m118Add4 a b) = m118Add4 (m118SpinBraid23 a) (m118SpinBraid23 b) := by
    intro a b; unfold m118SpinBraid23 m118QuatI m118Add4
    apply m118_vec4_ext <;> dsimp only
    · rw [neg_add, add_add_add_comm]
    · exact add_add_add_comm _ _ _ _
    · rw [neg_add, add_add_add_comm]
    · exact add_add_add_comm _ _ _ _
  have h_lhs : m118SpinBraid12 (m118SpinBraid23 (m118SpinBraid12 v)) =
      m118Scale4 2 (m118Add4 (m118QuatI v) (m118QuatK v)) := by
    conv => lhs; arg 1; unfold m118SpinBraid23
    rw [h_spin12_add, h_sqK, h_K_I_K, h_add_comm4, h_scale_add]
  have h_rhs : m118SpinBraid23 (m118SpinBraid12 (m118SpinBraid23 v)) =
      m118Scale4 2 (m118Add4 (m118QuatI v) (m118QuatK v)) := by
    conv => lhs; arg 1; unfold m118SpinBraid12
    rw [h_spin23_add, h_sqI, h_I_K_I, h_scale_add]
  exact ⟨h_lhs, h_rhs, h_lhs.trans h_rhs.symm⟩

/-- **Theorem 118.8 (Dirac Belt-Trick `2π` Spinor Sign Reversal vs. `4π` Full Restoration on 4-Rail Circuit Bus)**:
    Normalized double-braid `B_12^2 = (1/2) (S̃_12 ∘ S̃_12) = Q_K` (`180°` frame turn), repeated twice (`360° = 2π`
    rotation `Q_K ∘ Q_K`), flips the sign of EVERY non-zero 4-rail spinor state (`-v ≠ v` when `v.1 ≠ 0`),
    requiring a `720° = 4π` rotation (`Q_K^4 v = +v`) to restore the original circuit phase! -/
theorem invented_m118_dirac_belt_trick_2pi_sign_flip_vs_4pi_identity_in_four_rail_spinor_circuit
    {w : F} (hw : w ≠ 0) (x y z : F) :
    let v : M118Vec4 F := (w, (x, (y, z)))
    let rot_2pi := m118QuatK (m118QuatK v)
    let rot_4pi := m118QuatK (m118QuatK rot_2pi)
    (rot_2pi = m118Neg4 v) ∧ (rot_2pi ≠ v) ∧ (rot_4pi = v) := by
  dsimp only
  let v : M118Vec4 F := (w, (x, (y, z)))
  have h2pi : m118QuatK (m118QuatK v) = m118Neg4 v :=
    (invented_m118_four_rail_quaternion_q8_circuit_operators_hamilton_relations v).2.2.1
  have hne : m118Neg4 v ≠ v := by
    intro heq
    have h1 : -w = w := congrArg (fun u : M118Vec4 F => u.1) heq
    have h2w : (2 : F) * w = 0 := by
      calc (2 : F) * w = ((1 : F) + 1) * w := rfl
        _ = w + w := by rw [add_mul, one_mul]
        _ = (-w) + w := congrArg (fun u => u + w) h1.symm
        _ = 0 := neg_add_cancel w
    have hw0 : w = 0 := by
      calc w = (w * 2) / 2 := (mul_div_cancel_right w two_ne_zero).symm
        _ = ((2 * w) / 2) := by rw [mul_comm w 2]
        _ = 0 := by rw [h2w, div_eq_mul_inv, zero_mul]
    exact hw hw0
  have h4pi : m118QuatK (m118QuatK (m118Neg4 v)) = v := by
    rw [(invented_m118_four_rail_quaternion_q8_circuit_operators_hamilton_relations (m118Neg4 v)).2.2.1]
    unfold m118Neg4; apply m118_vec4_ext <;> dsimp only <;> exact neg_neg _
  refine ⟨h2pi, ?_, ?_⟩
  · rw [h2pi]; exact hne
  · rw [h2pi]; exact h4pi

/-- **Theorem 118.9 (General `N`-Rail Artin Braid Switchboard Far-Commutativity `|i - p| ≥ 2`)**:
    For ANY two disjoint rail pairs `{i, j}` and `{p, q}` (`i ≠ p, i ≠ q, j ≠ p, j ≠ q`) on an `N`-rail
    circuit switchboard, `m118ArtinSwitch i j` and `m118ArtinSwitch p q` commute on every rail `k : Fin N`! -/
private theorem m118_artin_at1 {N : Nat} (a b k : Fin N) (w : Fin N → F) (h : k = a) :
    m118ArtinSwitch a b w k = w b := by
  unfold m118ArtinSwitch; rw [if_pos h]

private theorem m118_artin_at2 {N : Nat} (a b k : Fin N) (w : Fin N → F) (h1 : k ≠ a) (h2 : k = b) :
    m118ArtinSwitch a b w k = -(w a) := by
  unfold m118ArtinSwitch; rw [if_neg h1, if_pos h2]

private theorem m118_artin_oth {N : Nat} (a b k : Fin N) (w : Fin N → F) (h1 : k ≠ a) (h2 : k ≠ b) :
    m118ArtinSwitch a b w k = w k := by
  unfold m118ArtinSwitch; rw [if_neg h1, if_neg h2]

theorem invented_m118_general_n_rail_artin_braid_switchboard_far_commutativity
    {N : Nat} (i j p q : Fin N) (v : Fin N → F)
    (hip : i ≠ p) (hiq : i ≠ q) (hjp : j ≠ p) (hjq : j ≠ q) :
    ∀ k : Fin N,
      m118ArtinSwitch i j (m118ArtinSwitch p q v) k =
      m118ArtinSwitch p q (m118ArtinSwitch i j v) k := by
  intro k
  cases (inferInstance : Decidable (k = i)) with
  | isTrue hki =>
    have hkp : k ≠ p := fun h => hip (hki.symm.trans h)
    have hkq : k ≠ q := fun h => hiq (hki.symm.trans h)
    rw [m118_artin_at1 i j k _ hki, m118_artin_oth p q j v hjp hjq,
        m118_artin_oth p q k _ hkp hkq, m118_artin_at1 i j k v hki]
  | isFalse hki =>
    cases (inferInstance : Decidable (k = j)) with
    | isTrue hkj =>
      have hkp : k ≠ p := fun h => hjp (hkj.symm.trans h)
      have hkq : k ≠ q := fun h => hjq (hkj.symm.trans h)
      rw [m118_artin_at2 i j k _ hki hkj, m118_artin_oth p q i v hip hiq,
          m118_artin_oth p q k _ hkp hkq, m118_artin_at2 i j k v hki hkj]
    | isFalse hkj =>
      cases (inferInstance : Decidable (k = p)) with
      | isTrue hkp =>
        have hqi : q ≠ i := fun h => hiq h.symm
        have hqj : q ≠ j := fun h => hjq h.symm
        rw [m118_artin_oth i j k _ hki hkj, m118_artin_at1 p q k v hkp,
            m118_artin_at1 p q k _ hkp, m118_artin_oth i j q v hqi hqj]
      | isFalse hkp =>
        cases (inferInstance : Decidable (k = q)) with
        | isTrue hkq =>
          have hpi : p ≠ i := fun h => hip h.symm
          have hpj : p ≠ j := fun h => hjp h.symm
          rw [m118_artin_oth i j k _ hki hkj, m118_artin_at2 p q k v hkp hkq,
              m118_artin_at2 p q k _ hkp hkq, m118_artin_oth i j p v hpi hpj]
        | isFalse hkq =>
          rw [m118_artin_oth i j k _ hki hkj, m118_artin_oth p q k v hkp hkq,
              m118_artin_oth p q k _ hkp hkq, m118_artin_oth i j k v hki hkj]

/-- **Theorem 118.10 (General `N`-Rail Artin Braid Switchboard Adjacent Triple Yang–Baxter Identity)**:
    For ANY three pairwise-distinct rails `i, j, m : Fin N` (`i ≠ j, j ≠ m, i ≠ m`),
    `σ_{i,j} ∘ σ_{j,m} ∘ σ_{i,j} = σ_{j,m} ∘ σ_{i,j} ∘ σ_{j,m}` holds on **every rail `k : Fin N`**
    (keeping bystander rails `k ∉ {i, j, m}` untouched while mapping `(v_i, v_j, v_m) ↦ (v_m, -v_j, v_i)`)! -/
theorem invented_m118_general_n_rail_artin_braid_adjacent_triple_yang_baxter
    {N : Nat} (i j m : Fin N) (v : Fin N → F)
    (hij : i ≠ j) (hjm : j ≠ m) (him : i ≠ m) :
    ∀ k : Fin N,
      m118ArtinSwitch i j (m118ArtinSwitch j m (m118ArtinSwitch i j v)) k =
      m118ArtinSwitch j m (m118ArtinSwitch i j (m118ArtinSwitch j m v)) k := by
  intro k
  have hji : j ≠ i := fun h => hij h.symm
  have hmj : m ≠ j := fun h => hjm h.symm
  have hmi : m ≠ i := fun h => him h.symm
  cases (inferInstance : Decidable (k = i)) with
  | isTrue hki =>
    have hkj : k ≠ j := fun h => hij (hki.symm.trans h)
    have hkm : k ≠ m := fun h => him (hki.symm.trans h)
    rw [m118_artin_at1 i j k _ hki, m118_artin_at1 j m j _ rfl, m118_artin_oth i j m v hmi hmj,
        m118_artin_oth j m k _ hkj hkm, m118_artin_at1 i j k _ hki, m118_artin_at1 j m j v rfl]
  | isFalse hki =>
    cases (inferInstance : Decidable (k = j)) with
    | isTrue hkj =>
      rw [m118_artin_at2 i j k _ hki hkj, m118_artin_oth j m i _ hij him, m118_artin_at1 i j i v rfl,
          m118_artin_at1 j m k _ hkj, m118_artin_oth i j m _ hmi hmj, m118_artin_at2 j m m v hmj rfl]
    | isFalse hkj =>
      cases (inferInstance : Decidable (k = m)) with
      | isTrue hkm =>
        rw [m118_artin_oth i j k _ hki hkj, m118_artin_at2 j m k _ hkj hkm, m118_artin_at2 i j j v hji rfl,
            m118_artin_at2 j m k _ hkj hkm, m118_artin_at2 i j j _ hji rfl, m118_artin_oth j m i v hij him]
      | isFalse hkm =>
        rw [m118_artin_oth i j k _ hki hkj, m118_artin_oth j m k _ hkj hkm, m118_artin_oth i j k v hki hkj,
            m118_artin_oth j m k _ hkj hkm, m118_artin_oth i j k _ hki hkj, m118_artin_oth j m k v hkj hkm]

/-- **Theorem 118.11 (Thouless-Pump Adiabatic `LC`-Gyrator Braid Zero-Dissipation Energy Invariance)**:
    Under capacitance `C_0 > 0`, every `SO(3)` braid exchange conserves `(C_0 / 2) * m118NormSq3 v`
    with identically zero dissipated energy (`E_after - E_before = 0`). -/
theorem invented_m118_thouless_adiabatic_lc_gyrator_bridge_zero_dissipation_braid_step
    (C_0 : F) (v : M118Vec3 F) :
    ((C_0 / 2) * m118NormSq3 (m118R12 v) - (C_0 / 2) * m118NormSq3 v = 0) ∧
    ((C_0 / 2) * m118NormSq3 (m118R23 v) - (C_0 / 2) * m118NormSq3 v = 0) := by
  have h := invented_m118_topolectrical_so3_three_rail_braid_generators_orthogonality v
  rw [h.1, h.2.1, sub_self]
  exact ⟨rfl, rfl⟩

/-- **Theorem 118.12 (Non-Abelian Wilson-Loop Holonomy Trace Cyclicity & Basis Gauge Invariance)**:
    For any `2 × 2` real circuit holonomy matrix `A = [[a11, a12], [a21, a22]]` and `B = [[b11, b12], [b21, b22]]`,
    `Tr(A * B) = Tr(B * A)` holds identically, guaranteeing gauge invariance `Tr(G * W * G⁻¹) = Tr(W)`! -/
theorem invented_m118_non_abelian_wilson_loop_trace_cyclicity_gauge_invariance
    (a11 a12 a21 a22 b11 b12 b21 b22 : F) :
    ((a11 * b11 + a12 * b21) + (a21 * b12 + a22 * b22)) =
    ((b11 * a11 + b12 * a21) + (b21 * a12 + b22 * a22)) := by
  rw [mul_comm a11 b11, mul_comm a12 b21, mul_comm a21 b12, mul_comm a22 b22,
      add_add_add_comm (b11 * a11) (b21 * a12) (b12 * a21) (b22 * a22)]

/-- **Theorem 118.13 (Topological Linking Invariance Under Arbitrary Positive Envelope Jitter)**:
    Scaling rail amplitudes during a braid by any positive envelope factor `0 < α` and normalizing
    (`(α * x) / α = x`) leaves the braided state vector `100%` invariant against timing/amplitude jitter. -/
theorem invented_m118_linking_number_topological_stability_under_amplitude_jitter
    {alpha : F} (ha : (0 : F) < alpha) (v : M118Vec3 F) :
    let u := m118R12 v
    ((alpha * u.1) / alpha, ((alpha * u.2.1) / alpha, (alpha * u.2.2) / alpha)) = u := by
  dsimp only
  have hne : alpha ≠ 0 := ne_of_gt ha
  have hc : ∀ z : F, (alpha * z) / alpha = z := by
    intro z; rw [mul_comm alpha z, mul_div_cancel_right z hne]
  rcases v with ⟨x, y, z⟩
  unfold m118R12; dsimp only
  rw [hc y, hc (-x), hc z]

/-- **Theorem 118.14 (Pure Braid Monodromy `R_12^2` Preserves Rail Index While Inverting Differential Phase)**:
    Two consecutive `SO(3)` exchanges `R_12 (R_12 (x, y, z)) = (-x, -y, z)` return every signal to its
    original rail while imprinting an exact topological `π`-phase sign reversal on the two braided rails
    and `0` phase shift on the unbraided bystander rail `z`! -/
theorem invented_m118_pure_braid_group_monodromy_preserves_rail_index_flips_phase
    (x y z : F) :
    (m118R12 (m118R12 (x, (y, z))) = (-x, (-y, z))) ∧
    (m118R12 (m118R12 (m118R12 (m118R12 (x, (y, z))))) = (x, (y, z))) := by
  unfold m118R12; dsimp only
  rw [neg_neg, neg_neg]
  exact ⟨rfl, rfl⟩

/-- **Theorem 118.15 (Non-Trivial Group Commutator `[R_12, R_23] = R_12 R_23 R_12⁻¹ R_23⁻¹ ≠ id`)**:
    Executing the closed 4-step braid commutator loop `R_12 ∘ R_23 ∘ R_12⁻¹ ∘ R_23⁻¹` on `(1, 0, 0)`
    rotates the signal to `(0, 0, -1) ≠ (1, 0, 0)`! -/
theorem invented_m118_borromean_three_rail_commutator_nontriviality :
    let v0 : M118Vec3 F := (1, (0, 0))
    let v_comm := m118R12 (m118R23 (m118R12Inv (m118R23Inv v0)))
    v_comm = (0, (0, -(1 : F))) ∧ v_comm ≠ v0 := by
  dsimp only
  have h_eq : m118R12 (m118R23 (m118R12Inv (m118R23Inv ((1 : F), (0, 0))))) = (0, (0, -(1 : F))) := by
    unfold m118R12 m118R23 m118R12Inv m118R23Inv
    dsimp only
    rw [neg_neg, neg_zero]
  have hne : ((0 : F), ((0 : F), -(1 : F))) ≠ (1, (0, 0)) := by
    intro heq
    have h1 : (0 : F) = 1 := congrArg (fun u : M118Vec3 F => u.1) heq
    have h01 : (0 : F) < (1 : F) := OrderedField.zero_lt_one
    exact (ne_of_gt h01) h1.symm
  rw [h_eq]
  exact ⟨rfl, hne⟩

/-- **Theorem 118.16 (Constructive `SO(3)` & Spinor `Q_8` Circuit Braiding Rational Witness)**:
    Explicit rational witness over ANY `OrderedField F` verifying `SO(3)` order-dependent orthogonal
    routing, Hamilton quaternion multiplication `Q_I ∘ Q_J = Q_K`, Dirac `2π` spinor sign flip, and
    `4`-rail spinor Artin Yang–Baxter equality! -/
theorem invented_m118_concrete_so3_and_quaternion_q8_braiding_rational_witness :
    let e1_3 : M118Vec3 F := (1, (0, 0))
    let e1_4 : M118Vec4 F := (1, (0, (0, 0)))
    (m118R12 (m118R23 e1_3) ≠ m118R23 (m118R12 e1_3)) ∧
    (m118QuatI (m118QuatJ e1_4) = m118QuatK e1_4) ∧
    (m118QuatK (m118QuatK e1_4) ≠ e1_4) ∧
    (m118SpinBraid12 (m118SpinBraid23 (m118SpinBraid12 e1_4)) =
     m118SpinBraid23 (m118SpinBraid12 (m118SpinBraid23 e1_4))) := by
  dsimp only
  have h01 : (0 : F) < (1 : F) := OrderedField.zero_lt_one
  have h1 := (invented_m118_topolectrical_so3_strict_order_dependent_rail_routing (ne_of_gt h01)).2.2.2
  have h2 := (invented_m118_four_rail_quaternion_q8_circuit_operators_hamilton_relations ((1 : F), (0, (0, 0)))).2.2.2.1
  have h3 := (invented_m118_dirac_belt_trick_2pi_sign_flip_vs_4pi_identity_in_four_rail_spinor_circuit
    (ne_of_gt h01) 0 0 0).2.1
  have h4 := (invented_m118_spinor_double_cover_half_angle_braid_generators_artin_relation ((1 : F), (0, (0, 0)))).2.2
  exact ⟨h1, h2, h3, h4⟩

end TopolectricalNonAbelianSO3QuaternionBraidingCircuitModule
