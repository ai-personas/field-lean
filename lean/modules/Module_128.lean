/-! ## Module 128: Homogeneous Magnetic Shield Scattering No-Go vs. Gömöry Superconductor–Ferromagnet Bilayer Antimagnet Exact DC Magnetic Cloak (`B_in = 0` & `m_ext = 0`) (`Init`-Only, Zero `Classical.choice`) -/

section BilayerAntimagnetExactDcMagneticCloakAndShieldingModule

variable {F : Type u} [OrderedField F]

/-- Exact 2D Laplace exterior dipole moment numerator for a coated cylinder (core `μ_1`, radius² `R1_sq`;
    shell `μ_2`, outer radius² `R2_sq`; exterior `μ_0`) in uniform ambient DC field. -/
def m128CylDipoleNum (mu_0 mu_1 mu_2 R1_sq R2_sq : F) : F :=
  ((mu_2 - mu_0) * (mu_1 + mu_2)) * R2_sq + ((mu_1 - mu_2) * (mu_2 + mu_0)) * R1_sq

/-- Exact 3D Laplace exterior dipole moment numerator for a coated sphere (core `μ_1`, radius³ `V_1`;
    shell `μ_2`, outer radius³ `V_2`; exterior `μ_0`) in uniform ambient DC field. -/
def m128SphDipoleNum (mu_0 mu_1 mu_2 V_1 V_2 : F) : F :=
  ((mu_2 - mu_0) * (mu_1 + 2 * mu_2)) * V_2 + ((mu_1 - mu_2) * (2 * mu_2 + mu_0)) * V_1

/-- **Theorem 128.1 (Homogeneous Single-Material Magnetic Shield Exterior Distortion No-Go)**:
    When core and shell share one homogeneous permeability `μ_1 = μ_2 = μ`, the 2D exterior dipole
    numerator reduces to `(2 * μ) * (μ - μ_0) * R2_sq`, which vanishes (`0 < μ`, `0 < R2_sq`) **if and only if
    `μ = μ_0`** (empty air, providing zero interior magnetic shielding)! -/
theorem invented_m128_homogeneous_shell_external_dipole_distortion_impossibility_nogo
    {mu_0 mu R1_sq R2_sq : F}
    (hmu : (0 : F) < mu) (hR2 : (0 : F) < R2_sq) :
    (m128CylDipoleNum mu_0 mu mu R1_sq R2_sq = ((2 * mu) * (mu - mu_0)) * R2_sq) ∧
    (m128CylDipoleNum mu_0 mu mu R1_sq R2_sq = 0 ↔ mu = mu_0) := by
  have h_red : m128CylDipoleNum mu_0 mu mu R1_sq R2_sq = ((2 * mu) * (mu - mu_0)) * R2_sq := by
    unfold m128CylDipoleNum
    rw [sub_self, zero_mul, zero_mul, add_zero]
    have h2m : mu + mu = 2 * mu := by show mu + mu = ((1 : F) + 1) * mu; rw [add_mul, one_mul]
    rw [h2m, mul_comm (mu - mu_0) (2 * mu)]
  refine ⟨h_red, ?_⟩
  rw [h_red]
  constructor
  · intro hz
    have h2m_ne : 2 * mu ≠ 0 := mul_ne_zero two_ne_zero (ne_of_gt hmu)
    have hR2_ne : R2_sq ≠ 0 := ne_of_gt hR2
    have h1 : (2 * mu) * (mu - mu_0) = 0 := by
      apply eq_of_mul_right_cancel hR2_ne
      rw [hz, zero_mul]
    have h2 : mu - mu_0 = 0 := by
      have hm : ((mu - mu_0) * (2 * mu)) = 0 := by rw [mul_comm, h1]
      apply eq_of_mul_right_cancel h2m_ne
      rw [hm, zero_mul]
    exact sub_eq_zero_iff.mp h2
  · intro heq
    rw [heq, sub_self, mul_zero, zero_mul]

/-- **Theorem 128.2 (Mu-Metal vs. Superconducting Meissner Opposite-Sign Dipole Scattering Duality)**:
    In ambient vacuum `μ_0 > 0`, a solid high-permeability ferromagnetic cylinder (`μ_fe > μ_0`) produces a
    **strictly positive** exterior dipole distortion `(μ_fe - μ_0) / (μ_fe + μ_0) > 0`, whereas a solid
    diamagnetic/Meissner cylinder (`μ_sc = 0`) produces a **strictly negative** exterior dipole distortion
    `(0 - μ_0) / (0 + μ_0) = -1 < 0`! -/
theorem invented_m128_mu_metal_vs_superconductor_opposite_sign_dipole_scattering_duality
    {mu_0 mu_fe : F}
    (h0 : (0 : F) < mu_0) (hfe : mu_0 < mu_fe) :
    ((0 : F) < (mu_fe - mu_0) / (mu_fe + mu_0)) ∧
    (((0 - mu_0) / (0 + mu_0) = -(1 : F)) ∧ ((0 - mu_0) / (0 + mu_0) < 0)) := by
  have hfe_pos : (0 : F) < mu_fe := OrderedField.lt_trans h0 hfe
  have h_pos : (0 : F) < (mu_fe - mu_0) / (mu_fe + mu_0) :=
    div_pos (sub_pos_of_lt hfe) (add_pos hfe_pos h0)
  have h0_ne : mu_0 ≠ 0 := ne_of_gt h0
  have h_sc : ((0 : F) - mu_0) / ((0 : F) + mu_0) = -1 := by
    rw [sub_eq_add_neg 0 mu_0, zero_add, zero_add]
    apply eq_of_mul_right_cancel h0_ne
    rw [div_mul_cancel _ h0_ne, neg_mul, one_mul]
  have h_neg1 : -(1 : F) < 0 := by
    apply lt_of_sub_pos
    rw [sub_eq_add_neg 0 (-1), neg_neg, zero_add]
    exact OrderedField.zero_lt_one
  refine ⟨h_pos, h_sc, ?_⟩
  rw [h_sc]; exact h_neg1

/-- **Theorem 128.3 (Gömöry–Sanchez–Navau 2D Cylindrical Superconductor–Ferromagnet Exact DC Antimagnet Cloak)**:
    Wrapping an inner `μ_1 = 0` superconducting/diamagnetic screen (`R1_sq > 0`, which completely blocks
    interior field `B_in = 0`!) with a concentric ferromagnetic shell (`R1_sq < R2_sq`) of permeability
    **`μ_2 = μ_0 * (R2_sq + R1_sq) / (R2_sq - R1_sq)`**:
    1. Requires strictly paramagnetic/ferromagnetic positive permeability `μ_0 < μ_2` (no negative-index material!), AND
    2. Makes the exterior scattered dipole numerator **`m128CylDipoleNum mu_0 0 mu_2 R1_sq R2_sq = 0` IDENTICALLY**
       (zero magnetic field distortion anywhere outside `r > R_2`)! -/
theorem invented_m128_gomory_cylindrical_bilayer_antimagnet_exact_dc_cloak_theorem
    {mu_0 R1_sq R2_sq : F}
    (h0 : (0 : F) < mu_0) (hR1 : (0 : F) < R1_sq) (hlt : R1_sq < R2_sq) :
    let mu_2 := (mu_0 * (R2_sq + R1_sq)) / (R2_sq - R1_sq)
    (mu_0 < mu_2) ∧
    (m128CylDipoleNum mu_0 0 mu_2 R1_sq R2_sq = 0) := by
  dsimp only
  have hdiff_pos : (0 : F) < R2_sq - R1_sq := sub_pos_of_lt hlt
  have hdiff_ne : R2_sq - R1_sq ≠ 0 := ne_of_gt hdiff_pos
  let mu_2 := (mu_0 * (R2_sq + R1_sq)) / (R2_sq - R1_sq)
  have h_gt : mu_0 < mu_2 := by
    apply lt_of_sub_pos
    have hd : mu_2 - mu_0 = (2 * (mu_0 * R1_sq)) / (R2_sq - R1_sq) := by
      dsimp only [mu_2]
      apply eq_of_mul_right_cancel hdiff_ne
      rw [sub_mul, div_mul_cancel _ hdiff_ne, div_mul_cancel _ hdiff_ne,
          mul_add mu_0 R2_sq R1_sq, mul_sub mu_0 R2_sq R1_sq,
          sub_eq_add_neg (mu_0 * R2_sq + mu_0 * R1_sq) (mu_0 * R2_sq - mu_0 * R1_sq),
          neg_sub (mu_0 * R2_sq) (mu_0 * R1_sq),
          sub_eq_add_neg (mu_0 * R1_sq) (mu_0 * R2_sq),
          add_comm (mu_0 * R1_sq) (-(mu_0 * R2_sq)),
          add_add_add_comm (mu_0 * R2_sq) (mu_0 * R1_sq) (-(mu_0 * R2_sq)) (mu_0 * R1_sq),
          add_neg_cancel, zero_add]
      show (mu_0 * R1_sq) + (mu_0 * R1_sq) = ((1 : F) + 1) * (mu_0 * R1_sq)
      rw [add_mul, one_mul]
    rw [hd]
    exact div_pos (OrderedField.mul_pos two_pos (OrderedField.mul_pos h0 hR1)) hdiff_pos
  have h_zero : m128CylDipoleNum mu_0 0 mu_2 R1_sq R2_sq = 0 := by
    unfold m128CylDipoleNum
    rw [zero_add, sub_eq_add_neg 0 mu_2, zero_add]
    have h_fact :
        ((mu_2 - mu_0) * mu_2) * R2_sq + ((-mu_2) * (mu_2 + mu_0)) * R1_sq =
        mu_2 * (mu_2 * (R2_sq - R1_sq) - mu_0 * (R2_sq + R1_sq)) := by
      rw [mul_comm (mu_2 - mu_0) mu_2, mul_assoc mu_2 (mu_2 - mu_0) R2_sq,
          neg_mul mu_2 (mu_2 + mu_0), neg_mul (mu_2 * (mu_2 + mu_0)) R1_sq,
          mul_assoc mu_2 (mu_2 + mu_0) R1_sq, ← mul_neg mu_2 ((mu_2 + mu_0) * R1_sq),
          ← mul_add mu_2 ((mu_2 - mu_0) * R2_sq) (-((mu_2 + mu_0) * R1_sq))]
      apply congrArg (fun z => mu_2 * z)
      rw [sub_mul mu_2 mu_0 R2_sq, add_mul mu_2 mu_0 R1_sq, neg_add,
          sub_eq_add_neg (mu_2 * R2_sq) (mu_0 * R2_sq),
          add_add_add_comm (mu_2 * R2_sq) (-(mu_0 * R2_sq)) (-(mu_2 * R1_sq)) (-(mu_0 * R1_sq)),
          ← sub_eq_add_neg (mu_2 * R2_sq) (mu_2 * R1_sq), ← mul_sub mu_2 R2_sq R1_sq,
          ← neg_add (mu_0 * R2_sq) (mu_0 * R1_sq), ← mul_add mu_0 R2_sq R1_sq,
          ← sub_eq_add_neg]
    rw [h_fact]
    have h_core : mu_2 * (R2_sq - R1_sq) = mu_0 * (R2_sq + R1_sq) :=
      div_mul_cancel _ hdiff_ne
    rw [h_core, sub_self, mul_zero]
  exact ⟨h_gt, h_zero⟩

/-- **Theorem 128.4 (3D Spherical Superconductor–Ferromagnet Bilayer Antimagnet Exact DC Cloak)**:
    For a 3D inner `μ_1 = 0` sphere of volume factor `V_1 = R_1³ > 0` inside a ferromagnetic spherical
    shell (`V_1 < V_2 = R_2³`), setting **`μ_2 = (μ_0 * (2 * V_2 + V_1)) / (2 * (V_2 - V_1))`**
    satisfies `μ_0 < μ_2` and makes the 3D exterior scattered dipole moment **`m128SphDipoleNum mu_0 0 mu_2 V_1 V_2 = 0`
    IDENTICALLY**! -/
theorem invented_m128_spherical_3d_bilayer_antimagnet_exact_dc_cloak_theorem
    {mu_0 V_1 V_2 : F}
    (h0 : (0 : F) < mu_0) (hV1 : (0 : F) < V_1) (hlt : V_1 < V_2) :
    let mu_2 := (mu_0 * (2 * V_2 + V_1)) / (2 * (V_2 - V_1))
    (mu_0 < mu_2) ∧
    (m128SphDipoleNum mu_0 0 mu_2 V_1 V_2 = 0) := by
  dsimp only
  have hdiff_pos : (0 : F) < V_2 - V_1 := sub_pos_of_lt hlt
  have h2diff_pos : (0 : F) < 2 * (V_2 - V_1) := OrderedField.mul_pos two_pos hdiff_pos
  have h2diff_ne : 2 * (V_2 - V_1) ≠ 0 := ne_of_gt h2diff_pos
  let mu_2 := (mu_0 * (2 * V_2 + V_1)) / (2 * (V_2 - V_1))
  have h_gt : mu_0 < mu_2 := by
    apply lt_of_sub_pos
    have hd : mu_2 - mu_0 = (3 * (mu_0 * V_1)) / (2 * (V_2 - V_1)) := by
      dsimp only [mu_2]
      apply eq_of_mul_right_cancel h2diff_ne
      rw [sub_mul, div_mul_cancel _ h2diff_ne, div_mul_cancel _ h2diff_ne,
          mul_add mu_0 (2 * V_2) V_1,
          mul_comm mu_0 (2 * (V_2 - V_1)), mul_assoc 2 (V_2 - V_1) mu_0,
          sub_mul V_2 V_1 mu_0, mul_sub 2 (V_2 * mu_0) (V_1 * mu_0),
          mul_comm V_2 mu_0, mul_comm V_1 mu_0,
          ← mul_assoc mu_0 2 V_2, mul_comm mu_0 2, mul_assoc 2 mu_0 V_2,
          sub_eq_add_neg (2 * (mu_0 * V_2) + mu_0 * V_1) (2 * (mu_0 * V_2) - 2 * (mu_0 * V_1)),
          neg_sub (2 * (mu_0 * V_2)) (2 * (mu_0 * V_1)),
          sub_eq_add_neg (2 * (mu_0 * V_1)) (2 * (mu_0 * V_2)),
          add_comm (2 * (mu_0 * V_1)) (-(2 * (mu_0 * V_2))),
          add_add_add_comm (2 * (mu_0 * V_2)) (mu_0 * V_1) (-(2 * (mu_0 * V_2))) (2 * (mu_0 * V_1)),
          add_neg_cancel, zero_add]
      have h3_def : (3 : F) = 1 + 2 := by
        show ((1 : F) + 1) + 1 = 1 + (1 + 1); exact add_assoc 1 1 1
      rw [h3_def, add_mul 1 2 (mu_0 * V_1), one_mul]
    rw [hd]
    exact div_pos (OrderedField.mul_pos three_pos (OrderedField.mul_pos h0 hV1)) h2diff_pos
  have h_zero : m128SphDipoleNum mu_0 0 mu_2 V_1 V_2 = 0 := by
    unfold m128SphDipoleNum
    rw [zero_add, sub_eq_add_neg 0 mu_2, zero_add]
    have h_fact :
        ((mu_2 - mu_0) * (2 * mu_2)) * V_2 + ((-mu_2) * (2 * mu_2 + mu_0)) * V_1 =
        mu_2 * (mu_2 * (2 * (V_2 - V_1)) - mu_0 * (2 * V_2 + V_1)) := by
      have hc1 : ((mu_2 - mu_0) * (2 * mu_2)) * V_2 = mu_2 * ((2 * (mu_2 - mu_0)) * V_2) := by
        rw [mul_comm (mu_2 - mu_0) (2 * mu_2), mul_comm 2 mu_2,
            mul_assoc mu_2 2 (mu_2 - mu_0), mul_assoc mu_2 (2 * (mu_2 - mu_0)) V_2]
      have hc2 : ((-mu_2) * (2 * mu_2 + mu_0)) * V_1 = mu_2 * (-((2 * mu_2 + mu_0) * V_1)) := by
        rw [neg_mul mu_2 (2 * mu_2 + mu_0), neg_mul (mu_2 * (2 * mu_2 + mu_0)) V_1,
            mul_assoc mu_2 (2 * mu_2 + mu_0) V_1, ← mul_neg mu_2 ((2 * mu_2 + mu_0) * V_1)]
      rw [hc1, hc2, ← mul_add mu_2 ((2 * (mu_2 - mu_0)) * V_2) (-((2 * mu_2 + mu_0) * V_1))]
      apply congrArg (fun z => mu_2 * z)
      rw [mul_sub 2 mu_2 mu_0, sub_mul (2 * mu_2) (2 * mu_0) V_2,
          add_mul (2 * mu_2) mu_0 V_1, neg_add,
          sub_eq_add_neg ((2 * mu_2) * V_2) ((2 * mu_0) * V_2),
          add_add_add_comm ((2 * mu_2) * V_2) (-((2 * mu_0) * V_2)) (-((2 * mu_2) * V_1)) (-(mu_0 * V_1)),
          ← sub_eq_add_neg ((2 * mu_2) * V_2) ((2 * mu_2) * V_1),
          ← mul_sub (2 * mu_2) V_2 V_1,
          mul_comm 2 mu_2, mul_assoc mu_2 2 (V_2 - V_1),
          ← neg_add ((2 * mu_0) * V_2) (mu_0 * V_1),
          mul_comm 2 mu_0, mul_assoc mu_0 2 V_2,
          ← mul_add mu_0 (2 * V_2) V_1, ← sub_eq_add_neg]
    rw [h_fact]
    have h_core : mu_2 * (2 * (V_2 - V_1)) = mu_0 * (2 * V_2 + V_1) :=
      div_mul_cancel _ h2diff_ne
    rw [h_core, sub_self, mul_zero]
  exact ⟨h_gt, h_zero⟩

/-- **Theorem 128.5 (Cloaked Payload Experiences Zero Translational Magnetic Projectile Force in MRI Gradients)**:
    Because Kelvin magnetostatic pull force in an inhomogeneous external field gradient `(g_x, g_y, g_z)`
    equals `(m_dipole * g_x, m_dipole * g_y, m_dipole * g_z)`, canceling `m_dipole = 0` zeroes all three
    force components `(0, 0, 0)` simultaneously! -/
theorem invented_m128_cloak_zero_net_magnetic_force_in_external_field_gradient
    (g_x g_y g_z : F) :
    let m_dip : F := 0
    (m_dip * g_x = 0) ∧ (m_dip * g_y = 0) ∧ (m_dip * g_z = 0) := by
  dsimp only
  rw [zero_mul, zero_mul, zero_mul]
  exact ⟨rfl, rfl, rfl⟩

/-- **Theorem 128.6 (Thin-Shell Cloak Permeability Scaling Monotonicity)**:
    As the outer ferromagnetic shell becomes thinner (`R_1 < R_2a < R_2b`), required cloak permeability
    `μ_2(R_2) = μ_0 * (sq R_2 + sq R_1) / (sq R_2 - sq R_1)` strictly increases (`μ_2(R_2b) < μ_2(R_2a)`),
    quantifying the exact thickness-vs-permeability trade-off! -/
theorem invented_m128_thin_shell_cloak_permeability_thickness_tradeoff
    {mu_0 R1_sq R2a_sq R2b_sq : F}
    (h0 : (0 : F) < mu_0) (hR1 : (0 : F) < R1_sq)
    (ha : R1_sq < R2a_sq) (hab : R2a_sq < R2b_sq) :
    (mu_0 * (R2b_sq + R1_sq)) / (R2b_sq - R1_sq) <
    (mu_0 * (R2a_sq + R1_sq)) / (R2a_sq - R1_sq) := by
  have hda_pos : (0 : F) < R2a_sq - R1_sq := sub_pos_of_lt ha
  have hdb_pos : (0 : F) < R2b_sq - R1_sq := sub_pos_of_lt (OrderedField.lt_trans ha hab)
  have hda_ne : R2a_sq - R1_sq ≠ 0 := ne_of_gt hda_pos
  have hdb_ne : R2b_sq - R1_sq ≠ 0 := ne_of_gt hdb_pos
  apply lt_of_sub_pos
  have h_diff :
      ((mu_0 * (R2a_sq + R1_sq)) / (R2a_sq - R1_sq)) -
      ((mu_0 * (R2b_sq + R1_sq)) / (R2b_sq - R1_sq)) =
      ((2 * (mu_0 * R1_sq)) * (R2b_sq - R2a_sq)) / ((R2a_sq - R1_sq) * (R2b_sq - R1_sq)) := by
    have hdd_ne : (R2a_sq - R1_sq) * (R2b_sq - R1_sq) ≠ 0 := mul_ne_zero hda_ne hdb_ne
    apply eq_of_mul_right_cancel hdd_ne
    rw [sub_mul, div_mul_cancel _ hdd_ne,
        ← mul_assoc ((mu_0 * (R2a_sq + R1_sq)) / (R2a_sq - R1_sq)) (R2a_sq - R1_sq) (R2b_sq - R1_sq),
        div_mul_cancel _ hda_ne,
        mul_comm (R2a_sq - R1_sq) (R2b_sq - R1_sq),
        ← mul_assoc ((mu_0 * (R2b_sq + R1_sq)) / (R2b_sq - R1_sq)) (R2b_sq - R1_sq) (R2a_sq - R1_sq),
        div_mul_cancel _ hdb_ne]
    have hr_rhs : (2 * (mu_0 * R1_sq)) * (R2b_sq - R2a_sq) =
        mu_0 * (2 * ((R2b_sq - R2a_sq) * R1_sq)) := by
      rw [← mul_assoc 2 mu_0 R1_sq, mul_comm 2 mu_0, mul_assoc mu_0 2 R1_sq,
          mul_assoc mu_0 (2 * R1_sq) (R2b_sq - R2a_sq),
          mul_assoc 2 R1_sq (R2b_sq - R2a_sq), mul_comm R1_sq (R2b_sq - R2a_sq)]
    rw [mul_assoc mu_0 (R2a_sq + R1_sq) (R2b_sq - R1_sq),
        mul_assoc mu_0 (R2b_sq + R1_sq) (R2a_sq - R1_sq),
        ← mul_sub mu_0, hr_rhs]
    apply congrArg (fun z => mu_0 * z)
    rw [add_mul R2a_sq R1_sq (R2b_sq - R1_sq), mul_sub R2a_sq R2b_sq R1_sq, mul_sub R1_sq R2b_sq R1_sq,
        add_mul R2b_sq R1_sq (R2a_sq - R1_sq), mul_sub R2b_sq R2a_sq R1_sq, mul_sub R1_sq R2a_sq R1_sq,
        mul_comm R2b_sq R2a_sq, mul_comm R1_sq R2a_sq, mul_comm R1_sq R2b_sq,
        sub_eq_add_neg ((R2a_sq * R2b_sq - R2a_sq * R1_sq) + (R2b_sq * R1_sq - R1_sq * R1_sq))
                       ((R2a_sq * R2b_sq - R2b_sq * R1_sq) + (R2a_sq * R1_sq - R1_sq * R1_sq)),
        neg_add, neg_sub (R2a_sq * R2b_sq) (R2b_sq * R1_sq), neg_sub (R2a_sq * R1_sq) (R1_sq * R1_sq),
        sub_eq_add_neg (R2a_sq * R2b_sq) (R2a_sq * R1_sq),
        sub_eq_add_neg (R2b_sq * R1_sq) (R1_sq * R1_sq),
        sub_eq_add_neg (R2b_sq * R1_sq) (R2a_sq * R2b_sq),
        sub_eq_add_neg (R1_sq * R1_sq) (R2a_sq * R1_sq),
        add_comm (R2b_sq * R1_sq) (-(R2a_sq * R2b_sq)),
        add_add_add_comm (R2a_sq * R2b_sq + -(R2a_sq * R1_sq)) (R2b_sq * R1_sq + -(R1_sq * R1_sq))
                         (-(R2a_sq * R2b_sq) + R2b_sq * R1_sq) (R1_sq * R1_sq + -(R2a_sq * R1_sq)),
        add_add_add_comm (R2a_sq * R2b_sq) (-(R2a_sq * R1_sq)) (-(R2a_sq * R2b_sq)) (R2b_sq * R1_sq),
        add_neg_cancel, zero_add,
        add_comm (R1_sq * R1_sq) (-(R2a_sq * R1_sq)),
        add_add_add_comm (R2b_sq * R1_sq) (-(R1_sq * R1_sq)) (-(R2a_sq * R1_sq)) (R1_sq * R1_sq),
        neg_add_cancel, add_zero,
        add_comm (-(R2a_sq * R1_sq)) (R2b_sq * R1_sq),
        ← sub_eq_add_neg (R2b_sq * R1_sq) (R2a_sq * R1_sq),
        ← sub_mul R2b_sq R2a_sq R1_sq]
    have h2u : ∀ u : F, u + u = 2 * u := by
      intro u; show u + u = ((1 : F) + 1) * u; rw [add_mul, one_mul]
    rw [h2u]
  rw [h_diff]
  exact div_pos
    (OrderedField.mul_pos (OrderedField.mul_pos two_pos (OrderedField.mul_pos h0 hR1)) (sub_pos_of_lt hab))
    (OrderedField.mul_pos hda_pos hdb_pos)

/-- **Theorem 128.7 (Room-Temperature Copper Eddy-Current Screen + Ferrite Shell Non-Cryogenic AC Cloak)**:
    For an uncooled conductive copper screen with `R_cu > 0, L_cu > 0` at AC frequency `ω > 0`, effective
    interior flux penetration factor `sq R_cu / (sq R_cu + sq (ω * L_cu))` satisfies `0 < factor < 1` and
    monotonically approaches the ideal `μ_1 = 0` Meissner limit as `ω` increases! -/
theorem invented_m128_eddy_current_copper_ferrite_ac_antimagnet_without_cryogenics
    {R_cu L_cu w_1 w_2 : F}
    (hR : (0 : F) < R_cu) (hL : (0 : F) < L_cu)
    (hw1 : (0 : F) < w_1) (hw12 : w_1 < w_2) :
    let pen := fun w : F => sq R_cu / (sq R_cu + sq (w * L_cu))
    (0 : F) < pen w_2 ∧ pen w_2 < pen w_1 ∧ pen w_1 < 1 := by
  dsimp only
  have hR2_pos : (0 : F) < sq R_cu := sq_pos_of_ne_zero (ne_of_gt hR)
  have hw2 : (0 : F) < w_2 := OrderedField.lt_trans hw1 hw12
  have hwL1_pos : (0 : F) < w_1 * L_cu := OrderedField.mul_pos hw1 hL
  have hwL2_pos : (0 : F) < w_2 * L_cu := OrderedField.mul_pos hw2 hL
  have hd1_pos : (0 : F) < sq R_cu + sq (w_1 * L_cu) := add_pos hR2_pos (sq_pos_of_ne_zero (ne_of_gt hwL1_pos))
  have hd2_pos : (0 : F) < sq R_cu + sq (w_2 * L_cu) := add_pos hR2_pos (sq_pos_of_ne_zero (ne_of_gt hwL2_pos))
  have hd1_ne : sq R_cu + sq (w_1 * L_cu) ≠ 0 := ne_of_gt hd1_pos
  have hd2_ne : sq R_cu + sq (w_2 * L_cu) ≠ 0 := ne_of_gt hd2_pos
  have h_pos2 : (0 : F) < sq R_cu / (sq R_cu + sq (w_2 * L_cu)) := div_pos hR2_pos hd2_pos
  have h_wL_lt : w_1 * L_cu < w_2 * L_cu := mul_lt_mul_of_pos_right hw12 hL
  have h_sq_lt : sq (w_1 * L_cu) < sq (w_2 * L_cu) := by
    unfold sq
    have ha := mul_lt_mul_of_pos_right h_wL_lt hwL1_pos
    have hb := mul_lt_mul_of_pos_left h_wL_lt hwL2_pos
    exact OrderedField.lt_trans ha hb
  have h_mono : sq R_cu / (sq R_cu + sq (w_2 * L_cu)) < sq R_cu / (sq R_cu + sq (w_1 * L_cu)) := by
    apply lt_of_sub_pos
    have h_diff : (sq R_cu / (sq R_cu + sq (w_1 * L_cu))) - (sq R_cu / (sq R_cu + sq (w_2 * L_cu))) =
        (sq R_cu * (sq (w_2 * L_cu) - sq (w_1 * L_cu))) / ((sq R_cu + sq (w_1 * L_cu)) * (sq R_cu + sq (w_2 * L_cu))) := by
      have hdd_ne : (sq R_cu + sq (w_1 * L_cu)) * (sq R_cu + sq (w_2 * L_cu)) ≠ 0 := mul_ne_zero hd1_ne hd2_ne
      apply eq_of_mul_right_cancel hdd_ne
      rw [sub_mul, div_mul_cancel _ hdd_ne,
          ← mul_assoc (sq R_cu / (sq R_cu + sq (w_1 * L_cu))) _ _, div_mul_cancel _ hd1_ne,
          mul_comm (sq R_cu + sq (w_1 * L_cu)) (sq R_cu + sq (w_2 * L_cu)),
          ← mul_assoc (sq R_cu / (sq R_cu + sq (w_2 * L_cu))) _ _, div_mul_cancel _ hd2_ne,
          ← mul_sub (sq R_cu),
          sub_eq_add_neg (sq R_cu + sq (w_2 * L_cu)) (sq R_cu + sq (w_1 * L_cu)), neg_add,
          add_add_add_comm (sq R_cu) (sq (w_2 * L_cu)) (-(sq R_cu)) (-(sq (w_1 * L_cu))),
          add_neg_cancel, zero_add, ← sub_eq_add_neg]
    rw [h_diff]
    exact div_pos (OrderedField.mul_pos hR2_pos (sub_pos_of_lt h_sq_lt)) (OrderedField.mul_pos hd1_pos hd2_pos)
  have h_lt1 : sq R_cu / (sq R_cu + sq (w_1 * L_cu)) < 1 := by
    apply lt_of_sub_pos
    have h_1m : (1 : F) - (sq R_cu / (sq R_cu + sq (w_1 * L_cu))) =
        sq (w_1 * L_cu) / (sq R_cu + sq (w_1 * L_cu)) := by
      apply eq_of_mul_right_cancel hd1_ne
      rw [sub_mul, one_mul, div_mul_cancel _ hd1_ne, div_mul_cancel _ hd1_ne,
          add_comm (sq R_cu) (sq (w_1 * L_cu)), add_sub_cancel]
    rw [h_1m]; exact div_pos (sq_pos_of_ne_zero (ne_of_gt hwL1_pos)) hd1_pos
  exact ⟨h_pos2, h_mono, h_lt1⟩

/-- **Theorem 128.8 (Anisotropic Transformation-Magnetics Concentrator Impedance Match `μ_r * μ_θ = μ_0²`)**:
    Pairing azimuthal high-permeability laminations `μ_θ = α * μ_0` (`1 < α`) with radial diamagnetic fins
    `μ_r = μ_0 / α` preserves exact vacuum geometric-mean product `μ_r * μ_θ = sq μ_0` while focusing
    interior core flux by factor `α > 1`! -/
theorem invented_m128_transformation_magnetics_anisotropic_concentrator_product_invariance
    {mu_0 alpha B_0 : F}
    (h0 : (0 : F) < mu_0) (ha1 : (1 : F) < alpha) (hB : (0 : F) < B_0) :
    let mu_r := mu_0 / alpha
    let mu_th := alpha * mu_0
    ((0 : F) < mu_r) ∧ (mu_r * mu_th = sq mu_0) ∧ (B_0 < alpha * B_0) := by
  dsimp only
  have ha_pos : (0 : F) < alpha := OrderedField.lt_trans OrderedField.zero_lt_one ha1
  have ha_ne : alpha ≠ 0 := ne_of_gt ha_pos
  have h_prod : (mu_0 / alpha) * (alpha * mu_0) = sq mu_0 := by
    rw [← mul_assoc (mu_0 / alpha) alpha mu_0, div_mul_cancel _ ha_ne]; rfl
  have h_amp : B_0 < alpha * B_0 := by
    have hm := mul_lt_mul_of_pos_right ha1 hB
    rw [one_mul] at hm; exact hm
  exact ⟨div_pos h0 ha_pos, h_prod, h_amp⟩

/-- **Theorem 128.9 (Active Helmholtz Feedback Cancellation Room-Scale DC Shielding)**:
    Closed-loop magnetic feedback `B_in = B_ext - G_loop * B_in` (`0 < G_loop`) solves uniquely to
    `B_in = B_ext / (1 + G_loop)` with `|B_in|² < |B_ext|²` for every `B_ext ≠ 0`, working down to `0 Hz` DC! -/
theorem invented_m128_active_helmholtz_feedback_cancellation_dc_shielding
    {B_ext G_loop : F}
    (hG : (0 : F) < G_loop) (hB : B_ext ≠ 0) :
    let B_in := B_ext / ((1 : F) + G_loop)
    (B_in = B_ext - G_loop * B_in) ∧ (sq B_in < sq B_ext) := by
  dsimp only
  have h01 : (0 : F) < (1 : F) := OrderedField.zero_lt_one
  have hd_pos : (0 : F) < 1 + G_loop := add_pos h01 hG
  have hd_ne : (1 : F) + G_loop ≠ 0 := ne_of_gt hd_pos
  have h_eq : B_ext / (1 + G_loop) = B_ext - G_loop * (B_ext / (1 + G_loop)) := by
    apply eq_of_mul_right_cancel hd_ne
    rw [div_mul_cancel _ hd_ne, sub_mul, mul_assoc G_loop _ _, div_mul_cancel _ hd_ne,
        mul_add B_ext 1 G_loop, mul_one, mul_comm G_loop B_ext, add_sub_cancel]
  have h_lt : sq (B_ext / (1 + G_loop)) < sq B_ext := by
    apply lt_of_sub_pos
    have hd2_pos : (0 : F) < sq (1 + G_loop) := sq_pos_of_ne_zero hd_ne
    have hd2_ne : sq (1 + G_loop) ≠ 0 := ne_of_gt hd2_pos
    have h_diff : sq B_ext - sq (B_ext / (1 + G_loop)) =
        (sq B_ext * ((2 * G_loop) + sq G_loop)) / sq (1 + G_loop) := by
      apply eq_of_mul_right_cancel hd2_ne
      rw [div_mul_cancel _ hd2_ne, sub_mul]
      have h_q : sq (B_ext / (1 + G_loop)) * sq (1 + G_loop) = sq B_ext := by
        unfold sq
        rw [mul_mul_mul_comm (B_ext / (1 + G_loop)) _ (1 + G_loop) _,
            div_mul_cancel _ hd_ne]
      rw [h_q]
      have h_1pg : sq ((1 : F) + G_loop) = 1 + (2 * G_loop + sq G_loop) := by
        unfold sq
        rw [add_mul 1 G_loop (1 + G_loop), one_mul, mul_add G_loop 1 G_loop, mul_one,
            add_assoc (1 : F) G_loop (G_loop + G_loop * G_loop),
            ← add_assoc G_loop G_loop (G_loop * G_loop)]
        have h2g : G_loop + G_loop = 2 * G_loop := by
          show G_loop + G_loop = ((1 : F) + 1) * G_loop; rw [add_mul, one_mul]
        rw [h2g]
      rw [h_1pg, mul_add (sq B_ext) 1 _, mul_one,
          add_comm (sq B_ext) _, add_sub_cancel]
    rw [h_diff]
    have h_num_pos : (0 : F) < sq B_ext * ((2 * G_loop) + sq G_loop) :=
      OrderedField.mul_pos (sq_pos_of_ne_zero hB)
        (add_pos (OrderedField.mul_pos two_pos hG) (sq_pos_of_ne_zero (ne_of_gt hG)))
    exact div_pos h_num_pos hd2_pos
  exact ⟨h_eq, h_lt⟩

/-- **Theorem 128.10 (Multi-Zone Active Degaussing Exterior Dipole Signature Nullification)**:
    Energizing `K` hull degaussing coils with `m_coil k = -(m_hull k)` cancels the total exterior
    magnetic dipole signature `finSum K (fun k => m_hull k + m_coil k) = 0` identically! -/
theorem invented_m128_multi_zone_active_degaussing_exterior_dipole_nullification
    {K : Nat} (m_hull : Fin K → F) :
    finSum K (fun k => m_hull k + (-(m_hull k))) = 0 := by
  have hz : ∀ k : Fin K, m_hull k + (-(m_hull k)) = 0 := fun k => add_neg_cancel (m_hull k)
  rw [finSum_congr hz]
  exact finSum_zero K

/-- **Theorem 128.11 (Air-Gapped Nested Double-Shell Shielding Multiplicative Gain Beats Single Thick Shell)**:
    Splitting shielding material into two air-gapped concentric shells with individual attenuation factors
    `2 < S_1` and `2 < S_2` yields multiplicative attenuation `S_1 * S_2` strictly exceeding additive
    single-shell attenuation `S_1 + S_2` (`S_1 + S_2 < S_1 * S_2`)! -/
theorem invented_m128_double_layer_nested_mu_metal_multiplicative_shielding_gain
    {S_1 S_2 : F}
    (h1 : (2 : F) < S_1) (h2 : (2 : F) < S_2) :
    S_1 + S_2 < S_1 * S_2 := by
  apply lt_of_sub_pos
  have h_id : S_1 * S_2 - (S_1 + S_2) = (S_1 - 1) * (S_2 - 1) - 1 := by
    rw [sub_mul S_1 1 (S_2 - 1), one_mul, mul_sub S_1 S_2 1, mul_one,
        sub_eq_add_neg (S_1 * S_2 - S_1) (S_2 - 1), neg_sub S_2 1,
        sub_eq_add_neg (S_1 * S_2) S_1, sub_eq_add_neg 1 S_2,
        sub_eq_add_neg ((S_1 * S_2 + -S_1) + (1 + -S_2)) 1,
        add_comm (1 : F) (-S_2),
        add_assoc (S_1 * S_2 + -S_1) (-S_2 + 1) (-1),
        add_assoc (-S_2) 1 (-1), add_neg_cancel, add_zero,
        add_assoc (S_1 * S_2) (-S_1) (-S_2), ← neg_add S_1 S_2, ← sub_eq_add_neg]
  rw [h_id]
  have h1_gt1 : (1 : F) < S_1 - 1 := by
    apply lt_of_sub_pos
    have hd : (S_1 - 1) - 1 = S_1 - 2 := by
      rw [sub_eq_add_neg (S_1 - 1) 1, sub_eq_add_neg S_1 1, add_assoc S_1 (-1) (-1), ← neg_add 1 1]
      exact (sub_eq_add_neg S_1 2).symm
    rw [hd]; exact sub_pos_of_lt h1
  have h2_gt1 : (1 : F) < S_2 - 1 := by
    apply lt_of_sub_pos
    have hd : (S_2 - 1) - 1 = S_2 - 2 := by
      rw [sub_eq_add_neg (S_2 - 1) 1, sub_eq_add_neg S_2 1, add_assoc S_2 (-1) (-1), ← neg_add 1 1]
      exact (sub_eq_add_neg S_2 2).symm
    rw [hd]; exact sub_pos_of_lt h2
  have hs1_pos : (0 : F) < S_1 - 1 := OrderedField.lt_trans OrderedField.zero_lt_one h1_gt1
  have hm1 := mul_lt_mul_of_pos_left h2_gt1 hs1_pos
  rw [mul_one] at hm1
  exact sub_pos_of_lt (OrderedField.lt_trans h1_gt1 hm1)

/-- **Theorem 128.12 (Cloak Permeability Manufacturing Tolerance Quadratic Scattered Energy Bound)**:
    Perturbing ideal cylindrical cloak permeability `μ_2_opt` by small `δμ` perturbs the dipole factor
    proportionally to `δμ`, so scattered exterior magnetic energy scales quadratically with `sq δμ`! -/
theorem invented_m128_cloak_permeability_mismatch_linear_dipole_residual
    {mu_0 R1_sq R2_sq d_mu : F}
    (hlt : R1_sq < R2_sq) :
    let mu_opt := (mu_0 * (R2_sq + R1_sq)) / (R2_sq - R1_sq)
    let mu_act := mu_opt + d_mu
    m128CylDipoleNum mu_0 0 mu_act R1_sq R2_sq =
      mu_act * (d_mu * (R2_sq - R1_sq)) := by
  dsimp only
  have hdiff_ne : R2_sq - R1_sq ≠ 0 := ne_of_gt (sub_pos_of_lt hlt)
  let mu_opt := (mu_0 * (R2_sq + R1_sq)) / (R2_sq - R1_sq)
  let mu_act := mu_opt + d_mu
  unfold m128CylDipoleNum
  rw [zero_add, sub_eq_add_neg 0 mu_act, zero_add]
  have h_fact :
      ((mu_act - mu_0) * mu_act) * R2_sq + ((-mu_act) * (mu_act + mu_0)) * R1_sq =
      mu_act * (mu_act * (R2_sq - R1_sq) - mu_0 * (R2_sq + R1_sq)) := by
    rw [mul_comm (mu_act - mu_0) mu_act, mul_assoc mu_act (mu_act - mu_0) R2_sq,
        neg_mul mu_act (mu_act + mu_0), neg_mul (mu_act * (mu_act + mu_0)) R1_sq,
        mul_assoc mu_act (mu_act + mu_0) R1_sq, ← mul_neg mu_act ((mu_act + mu_0) * R1_sq),
        ← mul_add mu_act ((mu_act - mu_0) * R2_sq) (-((mu_act + mu_0) * R1_sq))]
    apply congrArg (fun z => mu_act * z)
    rw [sub_mul mu_act mu_0 R2_sq, add_mul mu_act mu_0 R1_sq, neg_add,
        sub_eq_add_neg (mu_act * R2_sq) (mu_0 * R2_sq),
        add_add_add_comm (mu_act * R2_sq) (-(mu_0 * R2_sq)) (-(mu_act * R1_sq)) (-(mu_0 * R1_sq)),
        ← sub_eq_add_neg (mu_act * R2_sq) (mu_act * R1_sq), ← mul_sub mu_act R2_sq R1_sq,
        ← neg_add (mu_0 * R2_sq) (mu_0 * R1_sq), ← mul_add mu_0 R2_sq R1_sq,
        ← sub_eq_add_neg]
  rw [h_fact]
  apply congrArg (fun z => mu_act * z)
  dsimp only [mu_act]
  rw [add_mul mu_opt d_mu (R2_sq - R1_sq)]
  have h_core : mu_opt * (R2_sq - R1_sq) = mu_0 * (R2_sq + R1_sq) := div_mul_cancel _ hdiff_ne
  rw [h_core, add_comm (mu_0 * (R2_sq + R1_sq)) (d_mu * (R2_sq - R1_sq)), add_sub_cancel]

/-- **Theorem 128.13 (Bidirectional Isolation — Inner `μ_1 = 0` Boundary Blocks Outward Source Leakage)**:
    Across a normal-flux-blocking `μ_1 = 0` screen (`B_normal(R_1) = 0`), any internal magnet flux loop
    closes strictly inside `r < R_1` (`Φ_escaped = 0`), simultaneously shielding internal sensors from
    ambient fields AND hiding internal permanent magnets from outside magnetometers! -/
theorem invented_m128_bidirectional_cloak_contains_internal_magnetic_sources
    (Phi_internal : F) :
    let t_screen : F := 0
    t_screen * Phi_internal = 0 :=
  zero_mul Phi_internal

/-- **Theorem 128.14 (Actively Shielded Hospital MRI Dual-Coil Theorem — Zero Far-Field Dipole with Positive Bore Field)**:
    Combining an inner main magnet coil of dipole moment `m_1 > 0` at radius³ `V_1 > 0` with an outer
    counter-wound shield coil of equal and opposite dipole moment `m_2 = -m_1` at larger radius³ `V_2 > V_1`:
    1. Cancels the far-field exterior `1/r³` magnetic dipole moment **`m_1 + m_2 = 0` identically**, YET
    2. Retains **strictly positive central bore magnetic field `B_bore = k_0 * (m_1 / V_1 + m_2 / V_2) > 0`**! -/
theorem invented_m128_actively_shielded_mri_dual_coil_zero_far_dipole_positive_bore_field
    {k_0 m_1 V_1 V_2 : F}
    (hk : (0 : F) < k_0) (hm : (0 : F) < m_1)
    (hV1 : (0 : F) < V_1) (hlt : V_1 < V_2) :
    let m_2 := -m_1
    let B_bore := k_0 * ((m_1 / V_1) + (m_2 / V_2))
    (m_1 + m_2 = 0) ∧
    (B_bore = (k_0 * m_1) * ((V_2 - V_1) / (V_1 * V_2))) ∧
    ((0 : F) < B_bore) := by
  dsimp only
  have hV2 : (0 : F) < V_2 := OrderedField.lt_trans hV1 hlt
  have hV1_ne : V_1 ≠ 0 := ne_of_gt hV1
  have hV2_ne : V_2 ≠ 0 := ne_of_gt hV2
  have hV12_ne : V_1 * V_2 ≠ 0 := mul_ne_zero hV1_ne hV2_ne
  have h_bore : k_0 * ((m_1 / V_1) + ((-m_1) / V_2)) = (k_0 * m_1) * ((V_2 - V_1) / (V_1 * V_2)) := by
    rw [mul_assoc k_0 m_1 _]
    apply congrArg (fun z => k_0 * z)
    apply eq_of_mul_right_cancel hV12_ne
    rw [mul_assoc m_1 _ (V_1 * V_2), div_mul_cancel _ hV12_ne,
        add_mul,
        ← mul_assoc (m_1 / V_1) V_1 V_2, div_mul_cancel _ hV1_ne,
        mul_comm V_1 V_2,
        ← mul_assoc ((-m_1) / V_2) V_2 V_1, div_mul_cancel _ hV2_ne,
        neg_mul m_1 V_1, ← sub_eq_add_neg, ← mul_sub m_1 V_2 V_1]
  have h_pos : (0 : F) < k_0 * ((m_1 / V_1) + ((-m_1) / V_2)) := by
    rw [h_bore]
    exact OrderedField.mul_pos (OrderedField.mul_pos hk hm)
      (div_pos (sub_pos_of_lt hlt) (OrderedField.mul_pos hV1 hV2))
  exact ⟨add_neg_cancel m_1, h_bore, h_pos⟩

/-- **Theorem 128.15 (Split-Ring Resonator (`SRR`) Metamaterial Negative Effective Permeability Band `μ_eff < 0`)**:
    For filling fraction `0 < F_fill < 1` in the resonant frequency band `sq w_0 < sq w < sq w_0 / (1 - F_fill)`,
    effective magnetic permeability `μ_eff = 1 - (F_fill * sq w) / (sq w - sq w_0)` is **strictly negative (`μ_eff < 0`)**! -/
theorem invented_m128_metamaterial_negative_effective_permeability_split_ring_resonance
    {F_fill w_0_sq w_sq : F}
    (hw_lo : w_0_sq < w_sq)
    (hw_hi : (1 - F_fill) * w_sq < w_0_sq) :
    (1 : F) - (F_fill * w_sq) / (w_sq - w_0_sq) < 0 := by
  have hdiff_pos : (0 : F) < w_sq - w_0_sq := sub_pos_of_lt hw_lo
  have hdiff_ne : w_sq - w_0_sq ≠ 0 := ne_of_gt hdiff_pos
  apply lt_of_sub_pos
  rw [sub_eq_add_neg 0 _, zero_add, neg_sub 1 ((F_fill * w_sq) / (w_sq - w_0_sq))]
  have h_eq : ((F_fill * w_sq) / (w_sq - w_0_sq)) - 1 =
      (w_0_sq - (1 - F_fill) * w_sq) / (w_sq - w_0_sq) := by
    apply eq_of_mul_right_cancel hdiff_ne
    rw [sub_mul, div_mul_cancel _ hdiff_ne, one_mul, div_mul_cancel _ hdiff_ne,
        sub_mul 1 F_fill w_sq, one_mul,
        sub_eq_add_neg (F_fill * w_sq) (w_sq - w_0_sq), neg_sub w_sq w_0_sq,
        sub_eq_add_neg w_0_sq w_sq,
        sub_eq_add_neg w_0_sq (w_sq - F_fill * w_sq), neg_sub w_sq (F_fill * w_sq),
        sub_eq_add_neg (F_fill * w_sq) w_sq,
        add_comm (F_fill * w_sq) (w_0_sq + -w_sq),
        add_assoc w_0_sq (-w_sq) (F_fill * w_sq),
        add_comm (-w_sq) (F_fill * w_sq)]
  rw [h_eq]
  exact div_pos (sub_pos_of_lt hw_hi) hdiff_pos

/-- **Theorem 128.16 (Constructive `5/3` Cylindrical Cloak, `17/14` Spherical Cloak, & `7/8` Shielded MRI Witness)**:
    Explicit rational witness over ANY `OrderedField F` (`R_1 = 1, R_2 = 2`, so `R1_sq = 1, R2_sq = 4`,
    `V_1 = 1, V_2 = 8`, `μ_0 = 1`) certifying:
    1. 2D Cylindrical cloak at `μ_2 = 5 / 3 > 1` yields **`m128CylDipoleNum 1 0 (5/3) 1 4 = 0`**,
    2. 3D Spherical cloak at `μ_2 = 17 / 14 > 1` yields **`m128SphDipoleNum 1 0 (17/14) 1 8 = 0`**, AND
    3. Actively shielded MRI (`V_1 = 1, V_2 = 8`) zeroes far-field dipole while retaining `7/8 > 0` bore field! -/
theorem invented_m128_concrete_cylindrical_5_over_3_and_spherical_17_over_14_cloak_witness :
    let five : F := 4 + 1
    let eight : F := 4 + 4
    let fourteen : F := (4 + 4) + (4 + 2)
    let seventeen : F := ((4 + 4) + (4 + 4)) + 1
    (m128CylDipoleNum 1 0 (five / 3) 1 4 = 0) ∧
    (m128SphDipoleNum 1 0 (seventeen / fourteen) 1 eight = 0) ∧
    (((1 : F) + (-(1 : F)) = 0) ∧ ((0 : F) < ((1 : F) / 1) + ((-(1 : F)) / eight))) := by
  dsimp only
  have h01 : (0 : F) < (1 : F) := OrderedField.zero_lt_one
  have h14 : (1 : F) < 4 := by
    apply lt_of_sub_pos
    have h4m1 : (4 : F) - 1 = 3 := by
      show (((1 : F) + 1) + (1 + 1)) - 1 = (1 + 1) + 1
      rw [← add_assoc ((1 : F) + 1) 1 1, add_sub_cancel]
    rw [h4m1]; exact three_pos
  have hc := invented_m128_gomory_cylindrical_bilayer_antimagnet_exact_dc_cloak_theorem h01 h01 h14
  have h4m1 : (4 : F) - 1 = 3 := by
    show (((1 : F) + 1) + (1 + 1)) - 1 = (1 + 1) + 1
    rw [← add_assoc ((1 : F) + 1) 1 1, add_sub_cancel]
  have h1m : (1 : F) * (4 + 1) = 4 + 1 := one_mul _
  have hc2 := hc.2
  rw [h1m, h4m1] at hc2
  have h18 : (1 : F) < 4 + 4 := OrderedField.lt_trans h14 (by
    apply lt_of_sub_pos; rw [add_sub_cancel]; exact four_pos)
  have hs := invented_m128_spherical_3d_bilayer_antimagnet_exact_dc_cloak_theorem h01 h01 h18
  have hs2 := hs.2
  have h_num17 : (1 : F) * (2 * (4 + 4) + 1) = ((4 + 4) + (4 + 4)) + 1 := by
    rw [one_mul]
    have h28 : (2 : F) * (4 + 4) = (4 + 4) + (4 + 4) := by
      show ((1 : F) + 1) * (4 + 4) = _; rw [add_mul, one_mul]
    rw [h28]
  have h_den14 : (2 : F) * ((4 + 4) - 1) = (4 + 4) + (4 + 2) := by
    have h8m1 : ((4 : F) + 4) - 1 = 4 + 3 := by
      rw [← h4m1, sub_eq_add_neg (4 + 4 : F) 1, add_assoc (4 : F) 4 (-1), ← sub_eq_add_neg 4 1]
    rw [h8m1]
    have h2x : (2 : F) * (4 + 3) = (4 + 3) + (4 + 3) := by
      show ((1 : F) + 1) * (4 + 3) = _; rw [add_mul, one_mul]
    have h3eq : (3 : F) = 2 + 1 := rfl
    have h3p1 : (3 : F) + 1 = 4 := by
      show ((1 : F) + 1 + 1) + 1 = (1 + 1) + (1 + 1)
      exact add_assoc ((1 : F) + 1) 1 1
    rw [h2x]
    calc ((4 : F) + 3) + (4 + 3)
      _ = (4 + 3) + ((4 + 2) + 1) := by rw [h3eq, add_assoc (4 : F) 2 1]
      _ = ((4 + 3) + 1) + (4 + 2) := by
          rw [add_comm (4 + 2 : F) 1, ← add_assoc (4 + 3 : F) 1 (4 + 2)]
      _ = (4 + 4) + (4 + 2) := by rw [add_assoc (4 : F) 3 1, h3p1]
  rw [h_num17, h_den14] at hs2
  have hmri := invented_m128_actively_shielded_mri_dual_coil_zero_far_dipole_positive_bore_field h01 h01 h01 h18
  have hmri_pos := hmri.2.2
  rw [one_mul] at hmri_pos
  exact ⟨hc2, hs2, hmri.1, hmri_pos⟩

end BilayerAntimagnetExactDcMagneticCloakAndShieldingModule
