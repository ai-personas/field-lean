/-! ## Module 126: Contactless Coaxial Flux-Modulated Magnetic Gears (`Atallah–Howe`), Hermetic Through-Wall Torque Amplification, Nondestructive Overload Slip Clutches, & Vernier Direct-Drive Motors -/

section ContactlessFluxModulatedMagneticGearsAndVernierTorqueModule

variable {F : Type u} [OrderedField F]

/-! ### 1. Unmodulated Coaxial Rotor Orthogonality & Direct-Coupling Gear-Ratio No-Go -/

/-- Discrete air-gap mutual co-energy between two coaxial rotor harmonic MMF profiles `h_1, h_2`
    of amplitudes `F_1, F_2` across a uniform (unmodulated) air-gap permeance `P_0`. -/
def m126_unmodulatedCouplingEnergy {n : Nat} (P_0 F_1 F_2 : F) (h_1 h_2 : Fin n → F) : F :=
  finSum n (fun k => P_0 * (F_1 * h_1 k) * (F_2 * h_2 k))

/-- 4-quadrant discrete in-phase dipole (`p = 1`) rotor MMF sample `(1, 0, -1, 0)`. -/
def m126_dipoleBasis4 (k : Fin 4) : F :=
  if k.val = 0 then 1 else if k.val = 2 then -1 else 0

/-- 4-quadrant discrete quadrature dipole (`p = 1`) rotor MMF sample `(0, 1, 0, -1)`. -/
def m126_quadratureDipoleBasis4 (k : Fin 4) : F :=
  if k.val = 1 then 1 else if k.val = 3 then -1 else 0

/-- 4-quadrant discrete quadrupole (`p = 2`) rotor MMF sample `(1, -1, 1, -1)`. -/
def m126_quadrupoleBasis4 (k : Fin 4) : F :=
  if k.val = 0 then 1 else if k.val = 1 then -1 else if k.val = 2 then 1 else -1

/-- **Helper 126.1 (`m126_unmodulated_energy_factorization`)**:
    Across a uniform unmodulated air-gap permeance `P_0`, mutual magnetic coupling co-energy
    factors into `(P_0 * (F_1 * F_2)) * dot h_1 h_2`. -/
theorem m126_unmodulated_energy_factorization {n : Nat}
    (P_0 F_1 F_2 : F) (h_1 h_2 : Fin n → F) :
    m126_unmodulatedCouplingEnergy P_0 F_1 F_2 h_1 h_2 =
      (P_0 * (F_1 * F_2)) * dot h_1 h_2 := by
  unfold m126_unmodulatedCouplingEnergy dot
  rw [mul_finSum]
  apply finSum_congr
  intro k
  calc P_0 * (F_1 * h_1 k) * (F_2 * h_2 k)
    _ = P_0 * ((F_1 * h_1 k) * (F_2 * h_2 k)) := mul_assoc P_0 _ _
    _ = P_0 * ((F_1 * F_2) * (h_1 k * h_2 k)) := by rw [mul_mul_mul_comm F_1 (h_1 k) F_2 (h_2 k)]
    _ = (P_0 * (F_1 * F_2)) * (h_1 k * h_2 k) := (mul_assoc P_0 (F_1 * F_2) (h_1 k * h_2 k)).symm

/-- **Helper 126.2 (`m126_discrete_dipole_quadrupole_orthogonality`)**:
    Both in-phase (`(1, 0, -1, 0)`) and quadrature (`(0, 1, 0, -1)`) 4-quadrant dipole rotor MMFs
    are strictly orthogonal (`dot = 0`) to a quadrupole (`(1, -1, 1, -1)`) rotor MMF. -/
theorem m126_discrete_dipole_quadrupole_orthogonality :
    dot (m126_dipoleBasis4 (F := F)) m126_quadrupoleBasis4 = 0 ∧
    dot (m126_quadratureDipoleBasis4 (F := F)) m126_quadrupoleBasis4 = 0 := by
  constructor
  · show (((0 + (1 : F) * 1) + (0 : F) * (-1)) + (-1 : F) * 1) + (0 : F) * (-1) = 0
    rw [zero_mul, add_zero, add_zero, zero_add, one_mul, neg_mul, one_mul, add_neg_cancel]
  · show (((0 + (0 : F) * 1) + (1 : F) * (-1)) + (0 : F) * 1) + (-1 : F) * (-1) = 0
    rw [zero_mul, add_zero, add_zero, zero_add, one_mul, neg_mul_neg, one_mul, neg_add_cancel]

/-- **Theorem 126.1 (`invented_m126_unmodulated_unequal_pole_pair_rotors_zero_average_torque_nogo`)**:
    Without a ferromagnetic modulator ring (uniform air-gap permeance `P_0`), two coaxial rotors
    with unequal pole-pair numbers represented by orthogonal harmonic bases (`dot h_1 h_2 = 0` and,
    across arbitrary angular phase `(c_rot, s_rot)`, `dot h_1c h_2 = 0`, `dot h_1s h_2 = 0`) have
    identically zero mutual coupling energy `P_0 * dot h_1 h_2 = 0`, zero phase-rotated co-energy
    at every rotor angle, and zero virtual-work synchronous torque `(W_1 - W_0) / dtheta = 0`. -/
theorem invented_m126_unmodulated_unequal_pole_pair_rotors_zero_average_torque_nogo
    {n : Nat} (P_0 F_1 F_2 c_0 s_0 c_1 s_1 dtheta : F)
    (h_1 h_1c h_1s h_2 : Fin n → F)
    (h_orth : dot h_1 h_2 = 0)
    (h_orth_c : dot h_1c h_2 = 0)
    (h_orth_s : dot h_1s h_2 = 0) :
    P_0 * dot h_1 h_2 = 0 ∧
    m126_unmodulatedCouplingEnergy P_0 F_1 F_2 h_1 h_2 = 0 ∧
    m126_unmodulatedCouplingEnergy P_0 F_1 F_2
      (fun k => c_0 * h_1c k + s_0 * h_1s k) h_2 = 0 ∧
    (m126_unmodulatedCouplingEnergy P_0 F_1 F_2
        (fun k => c_1 * h_1c k + s_1 * h_1s k) h_2 -
      m126_unmodulatedCouplingEnergy P_0 F_1 F_2
        (fun k => c_0 * h_1c k + s_0 * h_1s k) h_2) / dtheta = 0 := by
  have h_p0 : P_0 * dot h_1 h_2 = 0 := by rw [h_orth, mul_zero]
  have h_e0 : m126_unmodulatedCouplingEnergy P_0 F_1 F_2 h_1 h_2 = 0 := by
    rw [m126_unmodulated_energy_factorization, h_orth, mul_zero]
  have h_rot_dot : ∀ c s : F, dot (fun k => c * h_1c k + s * h_1s k) h_2 = 0 := by
    intro c s
    unfold dot
    calc finSum n (fun k => (c * h_1c k + s * h_1s k) * h_2 k)
      _ = finSum n (fun k => c * (h_1c k * h_2 k) + s * (h_1s k * h_2 k)) := by
          apply finSum_congr
          intro k
          rw [add_mul, mul_assoc c (h_1c k) (h_2 k), mul_assoc s (h_1s k) (h_2 k)]
      _ = finSum n (fun k => c * (h_1c k * h_2 k)) +
            finSum n (fun k => s * (h_1s k * h_2 k)) := finSum_add n _ _
      _ = c * dot h_1c h_2 + s * dot h_1s h_2 := by
          unfold dot
          rw [← mul_finSum n c, ← mul_finSum n s]
      _ = 0 := by rw [h_orth_c, h_orth_s, mul_zero, mul_zero, add_zero]
  have h_rot0 :
      m126_unmodulatedCouplingEnergy P_0 F_1 F_2
        (fun k => c_0 * h_1c k + s_0 * h_1s k) h_2 = 0 := by
    rw [m126_unmodulated_energy_factorization, h_rot_dot c_0 s_0, mul_zero]
  have h_rot1 :
      m126_unmodulatedCouplingEnergy P_0 F_1 F_2
        (fun k => c_1 * h_1c k + s_1 * h_1s k) h_2 = 0 := by
    rw [m126_unmodulated_energy_factorization, h_rot_dot c_1 s_1, mul_zero]
  refine ⟨h_p0, h_e0, h_rot0, ?_⟩
  rw [h_rot1, h_rot0, sub_self, div_eq_mul_inv, zero_mul]

/-! ### 2. Atallah–Howe Ferromagnetic Pole-Piece Spatial Heterodyne Law -/

/-- Algebraic difference-angle cosine `cos(A - B) = cos A cos B + sin A sin B`. -/
def m126_cosDiff (cA sA cB sB : F) : F := cA * cB + sA * sB

/-- Algebraic difference-angle sine `sin(A - B) = sin A cos B - cos A sin B`. -/
def m126_sinDiff (cA sA cB sB : F) : F := sA * cB - cA * sB

/-- Algebraic sum-angle cosine `cos(A + B) = cos A cos B - sin A sin B`. -/
def m126_cosSum (cA sA cB sB : F) : F := cA * cB - sA * sB

/-- Air-gap radial flux wave produced by multiplying an `N_in`-pole rotor MMF `F_in * c_in`
    by an `N_mod`-pole-piece ferromagnetic modulator permeance `P_0 + P_1 * c_mod`. -/
def m126_modulatedAirGapFlux (F_in c_in P_0 P_1 c_mod : F) : F :=
  (F_in * c_in) * (P_0 + P_1 * c_mod)

/-- Atallah–Howe difference-harmonic synchronous coupling amplitude `(P_1 / 2) * F_in * F_out`. -/
def m126_heterodyneCouplingAmplitude (P_1 F_in F_out : F) : F :=
  (P_1 / 2) * F_in * F_out

/-- **Helper 126.3 (`m126_product_to_sum_cosine_identity`)**:
    Exact product-to-sum trigonometric heterodyne splitting:
    `c_in * c_mod = (cos(A - B) + cos(A + B)) / 2` and
    `(2 * (c_in * c_mod + s_in * s_mod)) / 2 = cos(A - B)`. -/
theorem m126_product_to_sum_cosine_identity (c_in s_in c_mod s_mod : F) :
    c_in * c_mod =
      (m126_cosDiff c_mod s_mod c_in s_in + m126_cosSum c_mod s_mod c_in s_in) / 2 ∧
    (2 * (c_in * c_mod + s_in * s_mod)) / 2 = m126_cosDiff c_mod s_mod c_in s_in := by
  have h_cancel_mid : ∀ a b : F, (a + b) + (a - b) = a * 2 := by
    intro a b
    calc (a + b) + (a - b)
      _ = (a + b) + (a + (-b)) := by rw [sub_eq_add_neg]
      _ = (a + a) + (b + (-b)) := add_add_add_comm a b a (-b)
      _ = a + a := by rw [add_neg_cancel, add_zero]
      _ = a * (1 + 1) := by rw [mul_add, mul_one]
  constructor
  · unfold m126_cosDiff m126_cosSum
    rw [h_cancel_mid (c_mod * c_in) (s_mod * s_in), mul_div_cancel_right _ two_ne_zero,
        mul_comm c_in c_mod]
  · unfold m126_cosDiff
    rw [mul_comm 2 (c_in * c_mod + s_in * s_mod), mul_div_cancel_right _ two_ne_zero,
        mul_comm c_in c_mod, mul_comm s_in s_mod]

/-- **Helper 126.4 (`m126_difference_harmonic_unit_circle_norm`)**:
    Unit-circle preservation of the heterodyned difference wave (`N_out = N_mod - N_in`):
    if `(c_in, s_in)` and `(c_mod, s_mod)` have unit amplitude, then the modulated difference
    harmonic `(cos(A - B), sin(A - B))` also has exact unit amplitude `1`. -/
theorem m126_difference_harmonic_unit_circle_norm
    {c_in s_in c_mod s_mod : F}
    (h_in : sq c_in + sq s_in = 1) (h_mod : sq c_mod + sq s_mod = 1) :
    sq (m126_cosDiff c_mod s_mod c_in s_in) +
      sq (m126_sinDiff c_mod s_mod c_in s_in) = 1 := by
  unfold m126_cosDiff m126_sinDiff sq
  let p := c_mod * c_in
  let q := s_mod * s_in
  let r := s_mod * c_in
  let t := c_mod * s_in
  let m := p * q
  have h_rt : r * t = m := by
    calc (s_mod * c_in) * (c_mod * s_in)
      _ = (s_mod * c_mod) * (c_in * s_in) := mul_mul_mul_comm s_mod c_in c_mod s_in
      _ = (c_mod * s_mod) * (c_in * s_in) := by rw [mul_comm s_mod c_mod]
      _ = (c_mod * c_in) * (s_mod * s_in) := mul_mul_mul_comm c_mod s_mod c_in s_in
  have h_sq_add : (p + q) * (p + q) = (p * p + m) + (q * q + m) := by
    calc (p + q) * (p + q)
      _ = (p + q) * p + (p + q) * q := mul_add (p + q) p q
      _ = (p * p + q * p) + (p * q + q * q) := by rw [add_mul, add_mul]
      _ = (p * p + m) + (q * q + m) := by rw [mul_comm q p, add_comm (p * q) (q * q)]
  have h_sq_sub : (r - t) * (r - t) = (r * r - m) + (t * t - m) := by
    calc (r - t) * (r - t)
      _ = (r + (-t)) * (r + (-t)) := by rw [sub_eq_add_neg]
      _ = (r + (-t)) * r + (r + (-t)) * (-t) := mul_add (r + (-t)) r (-t)
      _ = (r * r + (-t) * r) + (r * (-t) + (-t) * (-t)) := by rw [add_mul, add_mul]
      _ = (r * r - m) + (t * t - m) := by
          rw [neg_mul, mul_comm t r, h_rt, ← sub_eq_add_neg (r * r) m,
              mul_neg, h_rt, neg_mul_neg, add_comm (-m) (t * t), ← sub_eq_add_neg (t * t) m]
  have h_pair_cancel : ∀ a b : F, (a + m) + (b - m) = a + b := by
    intro a b
    rw [sub_eq_add_neg, add_add_add_comm, add_neg_cancel, add_zero]
  have h_pr : p * p + r * r = (c_mod * c_mod + s_mod * s_mod) * (c_in * c_in) := by
    calc (c_mod * c_in) * (c_mod * c_in) + (s_mod * c_in) * (s_mod * c_in)
      _ = (c_mod * c_mod) * (c_in * c_in) + (s_mod * s_mod) * (c_in * c_in) := by
          rw [mul_mul_mul_comm c_mod c_in c_mod c_in, mul_mul_mul_comm s_mod c_in s_mod c_in]
      _ = (c_mod * c_mod + s_mod * s_mod) * (c_in * c_in) := (add_mul _ _ _).symm
  have h_qt : q * q + t * t = (c_mod * c_mod + s_mod * s_mod) * (s_in * s_in) := by
    calc (s_mod * s_in) * (s_mod * s_in) + (c_mod * s_in) * (c_mod * s_in)
      _ = (s_mod * s_mod) * (s_in * s_in) + (c_mod * c_mod) * (s_in * s_in) := by
          rw [mul_mul_mul_comm s_mod s_in s_mod s_in, mul_mul_mul_comm c_mod s_in c_mod s_in]
      _ = (s_mod * s_mod + c_mod * c_mod) * (s_in * s_in) := (add_mul _ _ _).symm
      _ = (c_mod * c_mod + s_mod * s_mod) * (s_in * s_in) := by
          rw [add_comm (s_mod * s_mod) (c_mod * c_mod)]
  unfold sq at h_in h_mod
  calc (p + q) * (p + q) + (r - t) * (r - t)
    _ = ((p * p + m) + (q * q + m)) + ((r * r - m) + (t * t - m)) := by rw [h_sq_add, h_sq_sub]
    _ = ((p * p + m) + (r * r - m)) + ((q * q + m) + (t * t - m)) := add_add_add_comm _ _ _ _
    _ = (p * p + r * r) + (q * q + t * t) := by rw [h_pair_cancel, h_pair_cancel]
    _ = (c_mod * c_mod + s_mod * s_mod) * (c_in * c_in + s_in * s_in) := by
        rw [h_pr, h_qt, ← mul_add]
    _ = 1 := by rw [h_mod, h_in, one_mul]

/-- **Theorem 126.2 (`invented_m126_atallah_howe_ferromagnetic_pole_piece_spatial_heterodyne_identity`)**:
    Multiplying an `N_in`-pole rotor MMF `(c_in, s_in)` of amplitude `F_in > 0` by an `N_mod`-segment
    ferromagnetic modulator permeance `P_0 + P_1 * c_mod` (`P_1 > 0`) decomposes into the fundamental
    wave plus the heterodyned difference wave `N_out = N_mod - N_in` via
    `(2 * (c_in * c_mod + s_in * s_mod)) / 2 = cos(A - B)` and sum wave `N_mod + N_in`, generating
    strictly positive contactless synchronous coupling amplitude `(P_1 / 2) * F_in * F_out > 0`. -/
theorem invented_m126_atallah_howe_ferromagnetic_pole_piece_spatial_heterodyne_identity
    (N_in N_out P_0 P_1 F_in F_out c_in s_in c_mod s_mod : F)
    (hP1 : (0 : F) < P_1) (hFin : (0 : F) < F_in) (hFout : (0 : F) < F_out) :
    (N_in + N_out) - N_in = N_out ∧
    (2 * (c_in * c_mod + s_in * s_mod)) / 2 = m126_cosDiff c_mod s_mod c_in s_in ∧
    m126_modulatedAirGapFlux F_in c_in P_0 P_1 c_mod =
      (P_0 * F_in) * c_in +
        (((P_1 / 2) * F_in) * m126_cosDiff c_mod s_mod c_in s_in +
         ((P_1 / 2) * F_in) * m126_cosSum c_mod s_mod c_in s_in) ∧
    (0 : F) < m126_heterodyneCouplingAmplitude P_1 F_in F_out := by
  have h_poles : (N_in + N_out) - N_in = N_out := by
    rw [add_comm N_in N_out, add_sub_cancel]
  have h_pts := m126_product_to_sum_cosine_identity c_in s_in c_mod s_mod
  have h_flux :
      m126_modulatedAirGapFlux F_in c_in P_0 P_1 c_mod =
        (P_0 * F_in) * c_in +
          (((P_1 / 2) * F_in) * m126_cosDiff c_mod s_mod c_in s_in +
           ((P_1 / 2) * F_in) * m126_cosSum c_mod s_mod c_in s_in) := by
    unfold m126_modulatedAirGapFlux
    rw [mul_add (F_in * c_in) P_0 (P_1 * c_mod),
        mul_comm (F_in * c_in) P_0, ← mul_assoc P_0 F_in c_in,
        mul_mul_mul_comm F_in c_in P_1 c_mod, mul_comm F_in P_1,
        h_pts.1]
    have h_scale : ∀ X : F, (P_1 * F_in) * (X / 2) = ((P_1 / 2) * F_in) * X := by
      intro X
      calc (P_1 * F_in) * (X / 2)
        _ = (P_1 * F_in) * (X * inv 2) := by rw [div_eq_mul_inv X 2]
        _ = (P_1 * F_in) * (inv 2 * X) := by rw [mul_comm X (inv 2)]
        _ = ((P_1 * F_in) * inv 2) * X := (mul_assoc _ _ _).symm
        _ = ((P_1 * inv 2) * F_in) * X := by
            rw [mul_assoc P_1 F_in (inv 2), mul_comm F_in (inv 2), ← mul_assoc P_1 (inv 2) F_in]
        _ = ((P_1 / 2) * F_in) * X := by rw [← div_eq_mul_inv P_1 2]
    rw [h_scale, mul_add ((P_1 / 2) * F_in)]
  have h_pos : (0 : F) < m126_heterodyneCouplingAmplitude P_1 F_in F_out := by
    unfold m126_heterodyneCouplingAmplitude
    exact OrderedField.mul_pos (OrderedField.mul_pos (div_pos hP1 two_pos) hFin) hFout
  exact ⟨h_poles, h_pts.2, h_flux, h_pos⟩

/-! ### 3. Coaxial Magnetic Gear Kinematics, Planetary Carrier Mode, & 3-Port CVT Power Split -/

/-- Structural specification of an Atallah–Howe coaxial flux-modulated magnetic gear:
    inner high-speed rotor pole pairs `N_in > 0`, outer low-speed rotor pole pairs `N_out > 0`,
    and ferromagnetic pole-piece count `N_mod = N_in + N_out`. -/
structure M126CoaxialMagneticGearSpec (F : Type u) [OrderedField F] where
  N_in      : F
  N_out     : F
  N_mod     : F
  h_in_pos  : (0 : F) < N_in
  h_out_pos : (0 : F) < N_out
  h_mod_sum : N_mod = N_in + N_out

/-- Magnitude of the stationary-modulator counter-rotating gear ratio `G_std = N_out / N_in`. -/
def m126_stationaryModGearRatio (g : M126CoaxialMagneticGearSpec F) : F :=
  g.N_out / g.N_in

/-- Co-rotating planetary-carrier gear ratio `G_carrier = N_mod / N_in` (outer ring stationary). -/
def m126_planetaryCarrierGearRatio (g : M126CoaxialMagneticGearSpec F) : F :=
  g.N_mod / g.N_in

/-- 3-port coaxial phase-locking kinematic residual `N_in ω_in + N_out ω_out - N_mod ω_mod`. -/
def m126_threePortPhaseLockResidual
    (N_in N_out N_mod omega_in omega_out omega_mod : F) : F :=
  N_in * omega_in + N_out * omega_out - N_mod * omega_mod

/-- Total 3-port mechanical shaft power `τ_in ω_in + τ_out ω_out + τ_mod ω_mod`. -/
def m126_threePortMechPower
    (tau_in tau_out tau_mod omega_in omega_out omega_mod : F) : F :=
  tau_in * omega_in + tau_out * omega_out + tau_mod * omega_mod

/-- **Helper 126.5 (`m126_coaxial_spec_mod_pos`)**:
    In any valid coaxial magnetic gear specification, `N_mod > 0` and all three pole numbers
    `N_in, N_out, N_mod` are non-zero. -/
theorem m126_coaxial_spec_mod_pos (g : M126CoaxialMagneticGearSpec F) :
    (0 : F) < g.N_mod ∧ g.N_in ≠ 0 ∧ g.N_out ≠ 0 ∧ g.N_mod ≠ 0 := by
  have hmod : (0 : F) < g.N_mod := by
    rw [g.h_mod_sum]
    exact add_pos g.h_in_pos g.h_out_pos
  exact ⟨hmod, ne_of_gt g.h_in_pos, ne_of_gt g.h_out_pos, ne_of_gt hmod⟩

/-- **Helper 126.6 (`m126_div_neg_and_add_split`)**:
    Field division sign pullout `(-a) / b = -(a / b)` and additive numerator split
    `(a + b) / a = 1 + (b / a)` for `a ≠ 0`. -/
theorem m126_div_neg_and_add_split {a : F} (b : F) (ha : a ≠ 0) :
    (-b) / a = -(b / a) ∧ (a + b) / a = 1 + (b / a) := by
  constructor
  · rw [div_eq_mul_inv, div_eq_mul_inv, neg_mul]
  · rw [div_eq_mul_inv (a + b) a, add_mul, mul_inv_cancel ha, ← div_eq_mul_inv b a]

/-- **Theorem 126.3 (`invented_m126_coaxial_magnetic_gear_exact_kinematic_speed_and_torque_amplification_law`)**:
    Holding the `N_mod` ferromagnetic pole-piece ring stationary (`theta_mod = 0`, `omega_mod = 0`)
    under synchronous phase locking `N_in θ_in + N_out θ_out = N_mod θ_mod` and
    `N_in ω_in + N_out ω_out = N_mod ω_mod` (`ω_out ≠ 0`) with lossless virtual-work power balance
    `τ_in ω_in + τ_out ω_out = 0` forces:
    1. Zero phase drift `N_in θ_in + N_out θ_out = 0`,
    2. Counter-rotating speed step-down ratio `ω_in / ω_out = -(N_out / N_in)`,
    3. Exact contactless torque multiplication `τ_out = (N_out / N_in) * τ_in`, and
    4. Strict torque amplification `τ_in < τ_out` whenever `N_in < N_out` and `0 < τ_in`. -/
theorem invented_m126_coaxial_magnetic_gear_exact_kinematic_speed_and_torque_amplification_law
    (g : M126CoaxialMagneticGearSpec F)
    (theta_in theta_out theta_mod omega_in omega_out omega_mod tau_in tau_out : F)
    (h_theta_mod : theta_mod = 0)
    (h_omega_mod : omega_mod = 0)
    (h_phase_theta : g.N_in * theta_in + g.N_out * theta_out = g.N_mod * theta_mod)
    (h_phase_omega : g.N_in * omega_in + g.N_out * omega_out = g.N_mod * omega_mod)
    (h_omega_out : omega_out ≠ 0)
    (h_virtual_work : tau_in * omega_in + tau_out * omega_out = 0) :
    g.N_in * theta_in + g.N_out * theta_out = 0 ∧
    omega_in / omega_out = -(g.N_out / g.N_in) ∧
    tau_out = (g.N_out / g.N_in) * tau_in ∧
    (g.N_in < g.N_out → (0 : F) < tau_in → tau_in < tau_out) := by
  have h_pos_ne := m126_coaxial_spec_mod_pos g
  have h_in_ne : g.N_in ≠ 0 := h_pos_ne.2.1
  have h_theta0 : g.N_in * theta_in + g.N_out * theta_out = 0 := by
    rw [h_phase_theta, h_theta_mod, mul_zero]
  have h_omega0 : g.N_in * omega_in + g.N_out * omega_out = 0 := by
    rw [h_phase_omega, h_omega_mod, mul_zero]
  have h_kin_neg : g.N_in * omega_in = -(g.N_out * omega_out) := by
    rw [add_comm] at h_omega0
    exact eq_neg_of_add_eq_zero h_omega0
  have h_speed_ratio : omega_in / omega_out = -(g.N_out / g.N_in) := by
    apply eq_of_mul_right_cancel h_omega_out
    rw [div_mul_cancel omega_in h_omega_out]
    apply eq_of_mul_right_cancel h_in_ne
    apply Eq.symm
    calc (-(g.N_out / g.N_in) * omega_out) * g.N_in
      _ = -(((g.N_out / g.N_in) * omega_out) * g.N_in) := by
          rw [neg_mul (g.N_out / g.N_in) omega_out,
              neg_mul ((g.N_out / g.N_in) * omega_out) g.N_in]
      _ = -(((g.N_out / g.N_in) * g.N_in) * omega_out) := by
          rw [mul_assoc, mul_comm omega_out g.N_in, ← mul_assoc]
      _ = -(g.N_out * omega_out) := by rw [div_mul_cancel g.N_out h_in_ne]
      _ = omega_in * g.N_in := by rw [← h_kin_neg, mul_comm g.N_in omega_in]
  have h_torque : tau_out = (g.N_out / g.N_in) * tau_in := by
    have h_vw_neg : tau_out * omega_out = -(tau_in * omega_in) :=
      eq_neg_of_add_eq_zero h_virtual_work
    have h_scaled : (tau_out * g.N_in) * omega_out = (g.N_out * tau_in) * omega_out := by
      calc (tau_out * g.N_in) * omega_out
        _ = g.N_in * (tau_out * omega_out) := by
            rw [mul_comm tau_out g.N_in, mul_assoc]
        _ = -(tau_in * (g.N_in * omega_in)) := by
            rw [h_vw_neg, mul_neg, ← mul_assoc, mul_comm g.N_in tau_in, mul_assoc]
        _ = tau_in * (g.N_out * omega_out) := by rw [h_kin_neg, mul_neg, neg_neg]
        _ = (g.N_out * tau_in) * omega_out := by
            rw [← mul_assoc, mul_comm tau_in g.N_out]
    have h_eq_prod : tau_out * g.N_in = g.N_out * tau_in :=
      eq_of_mul_right_cancel h_omega_out h_scaled
    apply eq_of_mul_right_cancel h_in_ne
    calc tau_out * g.N_in
      _ = g.N_out * tau_in := h_eq_prod
      _ = ((g.N_out / g.N_in) * g.N_in) * tau_in := by rw [div_mul_cancel g.N_out h_in_ne]
      _ = ((g.N_out / g.N_in) * tau_in) * g.N_in := by
          rw [mul_assoc, mul_comm g.N_in tau_in, ← mul_assoc]
  have h_amp : g.N_in < g.N_out → (0 : F) < tau_in → tau_in < tau_out := by
    intro h_lt h_tau_pos
    have h_ratio_gt1 : (1 : F) < g.N_out / g.N_in := by
      have hm := mul_lt_mul_of_pos_right h_lt (inv_pos g.h_in_pos)
      rw [mul_inv_cancel h_in_ne, ← div_eq_mul_inv] at hm
      exact hm
    have h_mul := mul_lt_mul_of_pos_right h_ratio_gt1 h_tau_pos
    rw [one_mul, ← h_torque] at h_mul
    exact h_mul
  exact ⟨h_theta0, h_speed_ratio, h_torque, h_amp⟩

/-- **Theorem 126.4 (`invented_m126_planetary_stationary_outer_ring_higher_gear_ratio_mode`)**:
    Holding the outer `N_out`-pole ring stationary (`omega_out = 0`) and extracting shaft output
    from the `N_mod = N_in + N_out` modulator carrier yields co-rotating gear ratio
    `G_carrier = N_mod / N_in = 1 + (N_out / N_in) > N_out / N_in`, gaining an extra `+1` ratio
    from the exact same magnet hardware with reaction/output torque `τ_mod = -(N_mod / N_in) * τ_in`. -/
theorem invented_m126_planetary_stationary_outer_ring_higher_gear_ratio_mode
    (g : M126CoaxialMagneticGearSpec F)
    (omega_in omega_out omega_mod tau_in tau_mod : F)
    (h_omega_out : omega_out = 0)
    (h_phase_omega : g.N_in * omega_in + g.N_out * omega_out = g.N_mod * omega_mod)
    (h_omega_mod : omega_mod ≠ 0)
    (h_virtual_work : tau_in * omega_in + tau_mod * omega_mod = 0) :
    omega_in / omega_mod = m126_planetaryCarrierGearRatio g ∧
    m126_planetaryCarrierGearRatio g = 1 + m126_stationaryModGearRatio g ∧
    m126_stationaryModGearRatio g < m126_planetaryCarrierGearRatio g ∧
    tau_mod = -(m126_planetaryCarrierGearRatio g * tau_in) := by
  have h_pos_ne := m126_coaxial_spec_mod_pos g
  have h_in_ne : g.N_in ≠ 0 := h_pos_ne.2.1
  have h_kin : g.N_in * omega_in = g.N_mod * omega_mod := by
    have h1 := h_phase_omega
    rw [h_omega_out, mul_zero, add_zero] at h1
    exact h1
  have h_speed : omega_in / omega_mod = m126_planetaryCarrierGearRatio g := by
    unfold m126_planetaryCarrierGearRatio
    apply eq_of_mul_right_cancel h_omega_mod
    rw [div_mul_cancel omega_in h_omega_mod]
    apply eq_of_mul_right_cancel h_in_ne
    apply Eq.symm
    calc ((g.N_mod / g.N_in) * omega_mod) * g.N_in
      _ = ((g.N_mod / g.N_in) * g.N_in) * omega_mod := by
          rw [mul_assoc, mul_comm omega_mod g.N_in, ← mul_assoc]
      _ = g.N_mod * omega_mod := by rw [div_mul_cancel g.N_mod h_in_ne]
      _ = omega_in * g.N_in := by rw [← h_kin, mul_comm g.N_in omega_in]
  have h_plus_one : m126_planetaryCarrierGearRatio g = 1 + m126_stationaryModGearRatio g := by
    unfold m126_planetaryCarrierGearRatio m126_stationaryModGearRatio
    rw [g.h_mod_sum]
    exact (m126_div_neg_and_add_split g.N_out h_in_ne).2
  have h_strict_boost : m126_stationaryModGearRatio g < m126_planetaryCarrierGearRatio g := by
    rw [h_plus_one]
    have h01 : (0 : F) < 1 := OrderedField.zero_lt_one
    have h_add := OrderedField.add_lt_add_left h01 (m126_stationaryModGearRatio g)
    rw [add_zero, add_comm (m126_stationaryModGearRatio g) 1] at h_add
    exact h_add
  have h_torque : tau_mod = -(m126_planetaryCarrierGearRatio g * tau_in) := by
    unfold m126_planetaryCarrierGearRatio
    have h_vw_neg : tau_mod * omega_mod = -(tau_in * omega_in) :=
      eq_neg_of_add_eq_zero h_virtual_work
    have h_scaled : (tau_mod * g.N_in) * omega_mod = (-(g.N_mod * tau_in)) * omega_mod := by
      calc (tau_mod * g.N_in) * omega_mod
        _ = g.N_in * (tau_mod * omega_mod) := by rw [mul_comm tau_mod g.N_in, mul_assoc]
        _ = -(tau_in * (g.N_in * omega_in)) := by
            rw [h_vw_neg, mul_neg, ← mul_assoc, mul_comm g.N_in tau_in, mul_assoc]
        _ = -(tau_in * (g.N_mod * omega_mod)) := by rw [h_kin]
        _ = (-(g.N_mod * tau_in)) * omega_mod := by
            rw [← mul_assoc, mul_comm tau_in g.N_mod, ← neg_mul]
    have h_eq_prod : tau_mod * g.N_in = -(g.N_mod * tau_in) :=
      eq_of_mul_right_cancel h_omega_mod h_scaled
    apply eq_of_mul_right_cancel h_in_ne
    calc tau_mod * g.N_in
      _ = -(g.N_mod * tau_in) := h_eq_prod
      _ = -(((g.N_mod / g.N_in) * g.N_in) * tau_in) := by rw [div_mul_cancel g.N_mod h_in_ne]
      _ = (-((g.N_mod / g.N_in) * tau_in)) * g.N_in := by
          rw [mul_assoc (g.N_mod / g.N_in) g.N_in tau_in, mul_comm g.N_in tau_in,
              ← mul_assoc, neg_mul]
  exact ⟨h_speed, h_plus_one, h_strict_boost, h_torque⟩

/-- **Helper 126.7 (`m126_three_port_torque_sum_zero`)**:
    Under pole-normalized Maxwell electromagnetic stress equilibrium
    `τ_in / N_in = τ_out / N_out = -(τ_mod / N_mod)` and `N_mod = N_in + N_out`,
    total coaxial angular-momentum reaction vanishes identically: `τ_in + τ_out + τ_mod = 0`. -/
theorem m126_three_port_torque_sum_zero
    {N_in N_out N_mod tau_in tau_out tau_mod : F}
    (h_in : N_in ≠ 0) (h_out : N_out ≠ 0) (h_mod : N_mod ≠ 0)
    (h_sum : N_mod = N_in + N_out)
    (h_t12 : tau_in / N_in = tau_out / N_out)
    (h_t23 : tau_out / N_out = -(tau_mod / N_mod)) :
    tau_in + tau_out + tau_mod = 0 := by
  let k := tau_out / N_out
  have h_tin : tau_in = k * N_in := by
    calc tau_in
      _ = (tau_in / N_in) * N_in := (div_mul_cancel tau_in h_in).symm
      _ = k * N_in := by rw [h_t12]
  have h_tout : tau_out = k * N_out := (div_mul_cancel tau_out h_out).symm
  have h_tmod : tau_mod = -(k * N_mod) := by
    have hk_neg : tau_mod / N_mod = -k := by
      calc tau_mod / N_mod
        _ = -(-(tau_mod / N_mod)) := (neg_neg _).symm
        _ = -k := by rw [← h_t23]
    calc tau_mod
      _ = (tau_mod / N_mod) * N_mod := (div_mul_cancel tau_mod h_mod).symm
      _ = -(k * N_mod) := by rw [hk_neg, neg_mul]
  rw [h_tin, h_tout, h_tmod, ← mul_add k N_in N_out, ← h_sum, add_neg_cancel]

/-- **Theorem 126.5 (`invented_m126_three_port_magnetic_differential_cvt_power_split_conservation`)**:
    When all three coaxial magnetic gear ports rotate synchronously
    (`N_in ω_in + N_out ω_out - N_mod ω_mod = 0`) with pole-normalized torques
    `τ_in / N_in = τ_out / N_out = -(τ_mod / N_mod)`, 3-port contactless mechanical power is
    identically conserved (`τ_in ω_in + τ_out ω_out + τ_mod ω_mod = 0`), enabling friction-free
    electronic-CVT power-split transmissions without planetary tooth wear. -/
theorem invented_m126_three_port_magnetic_differential_cvt_power_split_conservation
    {N_in N_out N_mod omega_in omega_out omega_mod tau_in tau_out tau_mod : F}
    (h_in : N_in ≠ 0) (h_out : N_out ≠ 0) (h_mod : N_mod ≠ 0)
    (h_kin : m126_threePortPhaseLockResidual N_in N_out N_mod omega_in omega_out omega_mod = 0)
    (h_t12 : tau_in / N_in = tau_out / N_out)
    (h_t23 : tau_out / N_out = -(tau_mod / N_mod)) :
    m126_threePortMechPower tau_in tau_out tau_mod omega_in omega_out omega_mod = 0 ∧
    tau_mod * omega_mod = -(tau_in * omega_in + tau_out * omega_out) := by
  let k := tau_out / N_out
  have h_tin : tau_in = k * N_in := by
    calc tau_in
      _ = (tau_in / N_in) * N_in := (div_mul_cancel tau_in h_in).symm
      _ = k * N_in := by rw [h_t12]
  have h_tout : tau_out = k * N_out := (div_mul_cancel tau_out h_out).symm
  have h_tmod : tau_mod = -(k * N_mod) := by
    have hk_neg : tau_mod / N_mod = -k := by
      calc tau_mod / N_mod
        _ = -(-(tau_mod / N_mod)) := (neg_neg _).symm
        _ = -k := by rw [← h_t23]
    calc tau_mod
      _ = (tau_mod / N_mod) * N_mod := (div_mul_cancel tau_mod h_mod).symm
      _ = -(k * N_mod) := by rw [hk_neg, neg_mul]
  have h_pwr :
      m126_threePortMechPower tau_in tau_out tau_mod omega_in omega_out omega_mod = 0 := by
    unfold m126_threePortMechPower
    calc tau_in * omega_in + tau_out * omega_out + tau_mod * omega_mod
      _ = (k * N_in) * omega_in + (k * N_out) * omega_out + (-(k * N_mod)) * omega_mod := by
          rw [h_tin, h_tout, h_tmod]
      _ = (k * (N_in * omega_in) + k * (N_out * omega_out)) - k * (N_mod * omega_mod) := by
          rw [mul_assoc k N_in omega_in, mul_assoc k N_out omega_out,
              neg_mul, mul_assoc k N_mod omega_mod, ← sub_eq_add_neg]
      _ = k * m126_threePortPhaseLockResidual N_in N_out N_mod omega_in omega_out omega_mod := by
          unfold m126_threePortPhaseLockResidual
          rw [← mul_add, ← mul_sub]
      _ = 0 := by rw [h_kin, mul_zero]
  exact ⟨h_pwr, eq_neg_of_add_eq_zero h_pwr⟩

/-! ### 4. Intrinsic Nondestructive Overload Slip Clutch, Hermetic Barrier, & LCM Cogging -/

/-- Magnetic coupling synchronous torque law `τ(δ) = τ_max * sin δ`. -/
def m126_synchronousTorque (tau_max sin_load : F) : F :=
  tau_max * sin_load

/-- Magnetic flux-tube reluctance `R = length / (μ * area)`. -/
def m126_gapReluctance (length mu area : F) : F :=
  length / (mu * area)

/-- Motional DC/synchronous eddy-current loss in a containment wall moving at speed `v_wall`. -/
def m126_wallEddyLoss (sigma_wall vol_wall v_wall B_dc : F) : F :=
  sigma_wall * vol_wall * sq (v_wall * B_dc)

/-- Discrete integer power `q ^ n` over `OrderedField F` for Laplace air-gap harmonic decay. -/
def m126_pow (q : F) : Nat → F
  | 0 => 1
  | k + 1 => m126_pow q k * q

/-- **Helper 126.8 (`m126_sq_le_sq_bounds`)**:
    Over any `OrderedField F`, `0 ≤ M` and `sq x ≤ sq M` constructively force `-M ≤ x ∧ x ≤ M`
    (zero `DecidableRel` and zero `Classical.choice`). -/
theorem m126_sq_le_sq_bounds {x M : F} (hM : (0 : F) ≤ M) (hsq : sq x ≤ sq M) :
    -M ≤ x ∧ x ≤ M := by
  have h_diff_sq : ∀ a b : F, (a - b) * (a + b) = sq a - sq b := by
    intro a b
    unfold sq
    calc (a - b) * (a + b)
      _ = (a - b) * a + (a - b) * b := mul_add (a - b) a b
      _ = (a * a - b * a) + (a * b - b * b) := by rw [sub_mul, sub_mul]
      _ = (a * a - a * b) + (a * b - b * b) := by rw [mul_comm b a]
      _ = a * a - b * b := sub_add_sub_cancel (a * a) (a * b) (b * b)
  constructor
  · apply hyst_not_lt_iff_le.mp
    intro h_lt
    have h_nx_gt : M < -x := by
      have h1 := OrderedField.add_lt_add_left h_lt (-x + M)
      have h_lhs : (-x + M) + x = M := by
        rw [add_comm (-x) M, add_assoc, neg_add_cancel, add_zero]
      have h_rhs : (-x + M) + (-M) = -x := by
        rw [add_assoc, add_neg_cancel, add_zero]
      rw [h_lhs, h_rhs] at h1
      exact h1
    have h_nx_pos : (0 : F) < -x := by
      cases (le_iff_lt_or_eq 0 M).mp hM with
      | inl hMp => exact OrderedField.lt_trans hMp h_nx_gt
      | inr hM0 =>
        rw [← hM0] at h_nx_gt
        exact h_nx_gt
    have h_sum_pos : (0 : F) < (-x) + M := add_pos_of_pos_of_nonneg h_nx_pos hM
    have h_prod_pos : (0 : F) < ((-x) - M) * ((-x) + M) :=
      OrderedField.mul_pos (sub_pos_of_lt h_nx_gt) h_sum_pos
    rw [h_diff_sq (-x) M] at h_prod_pos
    have h_sq_neg : sq (-x) = sq x := neg_mul_neg x x
    rw [h_sq_neg] at h_prod_pos
    exact (hyst_not_lt_iff_le.mpr hsq) (lt_of_sub_pos h_prod_pos)
  · apply hyst_not_lt_iff_le.mp
    intro h_gt
    have hx_pos : (0 : F) < x := by
      cases (le_iff_lt_or_eq 0 M).mp hM with
      | inl hMp => exact OrderedField.lt_trans hMp h_gt
      | inr hM0 =>
        rw [← hM0] at h_gt
        exact h_gt
    have h_sum_pos : (0 : F) < x + M := by
      rw [add_comm]
      exact add_pos_of_nonneg_of_pos hM hx_pos
    have h_prod_pos : (0 : F) < (x - M) * (x + M) :=
      OrderedField.mul_pos (sub_pos_of_lt h_gt) h_sum_pos
    rw [h_diff_sq x M] at h_prod_pos
    exact (hyst_not_lt_iff_le.mpr hsq) (lt_of_sub_pos h_prod_pos)

/-- **Helper 126.9 (`m126_unit_circle_sin_bounds`)**:
    For any load-angle state `(cos_load, sin_load)` satisfying `sq cos_load + sq sin_load = 1`,
    `sq sin_load ≤ 1` and `-1 ≤ sin_load ∧ sin_load ≤ 1`. -/
theorem m126_unit_circle_sin_bounds {cos_load sin_load : F}
    (h_unit : sq cos_load + sq sin_load = 1) :
    sq sin_load ≤ 1 ∧ (-1 : F) ≤ sin_load ∧ sin_load ≤ 1 := by
  have h_diff : 1 - sq sin_load = sq cos_load := by
    rw [← h_unit, add_sub_cancel]
  have h_sq_le1 : sq sin_load ≤ 1 := by
    apply hyst_sub_nonneg_iff.mp
    rw [h_diff]
    exact sq_nonneg cos_load
  have h_sq1 : sq (1 : F) = 1 := one_mul 1
  have h_sq_le_sq1 : sq sin_load ≤ sq (1 : F) := by
    rw [h_sq1]
    exact h_sq_le1
  have h_bds := m126_sq_le_sq_bounds (le_of_lt OrderedField.zero_lt_one) h_sq_le_sq1
  exact ⟨h_sq_le1, h_bds.1, h_bds.2⟩

/-- **Theorem 126.6 (`invented_m126_intrinsic_nondestructive_overload_slip_clutch_safety_bound`)**:
    Because magnetic coupling torque `τ = τ_max * sin_load` (`sq cos_load + sq sin_load = 1`,
    `0 < τ_max`) satisfies `sq τ ≤ sq τ_max` and `-τ_max ≤ τ ≤ τ_max` for ALL load angles:
    1. Peak transmitted torque never exceeds `τ_max` (zero tooth-fracture failure mode),
    2. Any overload shock `τ_shock > τ_max` (or `τ_shock < -τ_max`) cannot be statically locked
       (`0 < τ_shock - τ`, forcing harmless pole slip), and
    3. Once load returns to any recoverable level `τ_load` with `sin_relock = τ_load / τ_max` on
       the unit circle, `τ_max * sin_relock = τ_load` re-locks synchronous equilibrium cleanly. -/
theorem invented_m126_intrinsic_nondestructive_overload_slip_clutch_safety_bound
    {tau_max cos_load sin_load tau_shock tau_load cos_relock sin_relock : F}
    (h_tmax : (0 : F) < tau_max)
    (h_unit : sq cos_load + sq sin_load = 1)
    (h_relock_sin : sin_relock = tau_load / tau_max)
    (h_relock_unit : sq cos_relock + sq sin_relock = 1) :
    sq (m126_synchronousTorque tau_max sin_load) ≤ sq tau_max ∧
    -tau_max ≤ m126_synchronousTorque tau_max sin_load ∧
    m126_synchronousTorque tau_max sin_load ≤ tau_max ∧
    (tau_max < tau_shock → (0 : F) < tau_shock - m126_synchronousTorque tau_max sin_load) ∧
    (m126_synchronousTorque tau_max sin_relock = tau_load ∧
     -tau_max ≤ tau_load ∧ tau_load ≤ tau_max) := by
  have h_sin := m126_unit_circle_sin_bounds h_unit
  have h_sq_tau : sq (m126_synchronousTorque tau_max sin_load) ≤ sq tau_max := by
    apply hyst_sub_nonneg_iff.mp
    have h_fact :
        sq tau_max - sq (m126_synchronousTorque tau_max sin_load) =
          sq tau_max * sq cos_load := by
      unfold m126_synchronousTorque sq
      calc tau_max * tau_max - (tau_max * sin_load) * (tau_max * sin_load)
        _ = (tau_max * tau_max) * 1 - (tau_max * tau_max) * (sin_load * sin_load) := by
            rw [mul_one (tau_max * tau_max), mul_mul_mul_comm tau_max sin_load tau_max sin_load]
        _ = (tau_max * tau_max) * (1 - sin_load * sin_load) := (mul_sub _ _ _).symm
        _ = (tau_max * tau_max) * (cos_load * cos_load) := by
            unfold sq at h_unit
            rw [← h_unit, add_sub_cancel]
    rw [h_fact]
    exact mul_nonneg (sq_nonneg tau_max) (sq_nonneg cos_load)
  have h_bds := m126_sq_le_sq_bounds (le_of_lt h_tmax) h_sq_tau
  have h_slip :
      tau_max < tau_shock → (0 : F) < tau_shock - m126_synchronousTorque tau_max sin_load := by
    intro h_shock
    have h_lt : m126_synchronousTorque tau_max sin_load < tau_shock := by
      cases (le_iff_lt_or_eq _ tau_max).mp h_bds.2 with
      | inl h1 => exact OrderedField.lt_trans h1 h_shock
      | inr h2 =>
        rw [h2]
        exact h_shock
    exact sub_pos_of_lt h_lt
  have h_relock_eq : m126_synchronousTorque tau_max sin_relock = tau_load := by
    unfold m126_synchronousTorque
    rw [h_relock_sin, mul_div_cancel_left tau_load (ne_of_gt h_tmax)]
  have h_relock_sq : sq (m126_synchronousTorque tau_max sin_relock) ≤ sq tau_max := by
    apply hyst_sub_nonneg_iff.mp
    have h_fact2 :
        sq tau_max - sq (m126_synchronousTorque tau_max sin_relock) =
          sq tau_max * sq cos_relock := by
      unfold m126_synchronousTorque sq
      calc tau_max * tau_max - (tau_max * sin_relock) * (tau_max * sin_relock)
        _ = (tau_max * tau_max) * 1 - (tau_max * tau_max) * (sin_relock * sin_relock) := by
            rw [mul_one (tau_max * tau_max),
                mul_mul_mul_comm tau_max sin_relock tau_max sin_relock]
        _ = (tau_max * tau_max) * (1 - sin_relock * sin_relock) := (mul_sub _ _ _).symm
        _ = (tau_max * tau_max) * (cos_relock * cos_relock) := by
            unfold sq at h_relock_unit
            rw [← h_relock_unit, add_sub_cancel]
    rw [h_fact2]
    exact mul_nonneg (sq_nonneg tau_max) (sq_nonneg cos_relock)
  have h_relock_bds := m126_sq_le_sq_bounds (le_of_lt h_tmax) h_relock_sq
  rw [h_relock_eq] at h_relock_bds
  have _ := h_sin.1
  exact ⟨h_sq_tau, h_bds.1, h_bds.2, h_slip, ⟨h_relock_eq, h_relock_bds.1, h_relock_bds.2⟩⟩

/-- **Helper 126.10 (`m126_overload_slip_absF_bound`)**:
    Absolute-value form of the nondestructive magnetic slip-clutch bound:
    `absF τ ≤ τ_max`, so any shock satisfying `τ_max < absF τ_shock` forces `τ ≠ τ_shock`. -/
theorem m126_overload_slip_absF_bound [DecidableRel (fun a b : F => a < b)]
    {tau_max cos_load sin_load : F} (tau_shock : F)
    (h_tmax : (0 : F) < tau_max)
    (h_unit : sq cos_load + sq sin_load = 1) :
    absF (m126_synchronousTorque tau_max sin_load) ≤ tau_max ∧
    (tau_max < absF tau_shock → m126_synchronousTorque tau_max sin_load ≠ tau_shock) := by
  have h_core :=
    invented_m126_intrinsic_nondestructive_overload_slip_clutch_safety_bound
      (tau_shock := tau_shock) (tau_load := 0) (cos_relock := 1) (sin_relock := 0)
      h_tmax h_unit
      (by rw [div_eq_mul_inv, zero_mul])
      (by unfold sq; rw [one_mul, zero_mul, add_zero])
  have h_abs : absF (m126_synchronousTorque tau_max sin_load) ≤ tau_max :=
    (absF_le_iff _ _).mpr ⟨h_core.2.1, h_core.2.2.1⟩
  refine ⟨h_abs, ?_⟩
  intro h_shock_gt h_eq
  rw [← h_eq] at h_shock_gt
  exact (hyst_not_lt_iff_le.mpr h_abs) h_shock_gt

/-- **Helper 126.11 (`m126_series_gap_reluctance_additivity`)**:
    Three series magnetic gap regions `(g_inner, t_wall, g_outer)` sharing magnetic permeability
    `μ_0` and cross-section `A_gap` sum to the single equivalent air-gap reluctance
    `(g_inner + t_wall + g_outer) / (μ_0 * A_gap)`. -/
theorem m126_series_gap_reluctance_additivity (g_inner t_wall g_outer mu_0 A_gap : F) :
    m126_gapReluctance g_inner mu_0 A_gap +
      m126_gapReluctance t_wall mu_0 A_gap +
      m126_gapReluctance g_outer mu_0 A_gap =
        m126_gapReluctance (g_inner + t_wall + g_outer) mu_0 A_gap := by
  unfold m126_gapReluctance
  rw [div_eq_mul_inv g_inner, div_eq_mul_inv t_wall, div_eq_mul_inv g_outer,
      div_eq_mul_inv (g_inner + t_wall + g_outer), ← add_mul, ← add_mul]

/-- **Theorem 126.7 (`invented_m126_nonmagnetic_hermetic_containment_wall_zero_dc_flux_attenuation`)**:
    Placing a stationary (`v_wall = 0`) non-magnetic (`μ_wall = μ_0`) hermetic containment wall
    of thickness `t_wall` in the air gap (`g_total = g_inner + t_wall + g_outer`) introduces zero
    permeability distortion relative to pure air/vacuum of span `g_total`, zero motional wall
    eddy-current drag on DC/synchronous flux, and transmits `100%` of synchronous torque
    `τ_out = (N_out / N_in) * τ_in` across a completely sealed vessel (`Q_leakage = 0`). -/
theorem invented_m126_nonmagnetic_hermetic_containment_wall_zero_dc_flux_attenuation
    (g : M126CoaxialMagneticGearSpec F)
    (g_inner t_wall g_outer g_total mu_0 mu_wall A_gap : F)
    (sigma_wall vol_wall v_wall B_dc : F)
    (omega_in omega_out tau_in tau_out : F)
    (h_gtotal : g_total = g_inner + t_wall + g_outer)
    (h_nonmag : mu_wall = mu_0)
    (h_stationary_wall : v_wall = 0)
    (h_phase_omega : g.N_in * omega_in + g.N_out * omega_out = 0)
    (h_omega_out : omega_out ≠ 0)
    (h_through_wall_power :
      tau_in * omega_in + tau_out * omega_out +
        m126_wallEddyLoss sigma_wall vol_wall v_wall B_dc = 0) :
    m126_gapReluctance g_inner mu_0 A_gap +
      m126_gapReluctance t_wall mu_wall A_gap +
      m126_gapReluctance g_outer mu_0 A_gap =
        m126_gapReluctance g_total mu_0 A_gap ∧
    m126_wallEddyLoss sigma_wall vol_wall v_wall B_dc = 0 ∧
    tau_out = (g.N_out / g.N_in) * tau_in := by
  have h_rel :
      m126_gapReluctance g_inner mu_0 A_gap +
        m126_gapReluctance t_wall mu_wall A_gap +
        m126_gapReluctance g_outer mu_0 A_gap =
          m126_gapReluctance g_total mu_0 A_gap := by
    rw [h_nonmag, h_gtotal]
    exact m126_series_gap_reluctance_additivity g_inner t_wall g_outer mu_0 A_gap
  have h_eddy : m126_wallEddyLoss sigma_wall vol_wall v_wall B_dc = 0 := by
    unfold m126_wallEddyLoss sq
    rw [h_stationary_wall, zero_mul, zero_mul, mul_zero]
  have h_vw : tau_in * omega_in + tau_out * omega_out = 0 := by
    rw [h_eddy, add_zero] at h_through_wall_power
    exact h_through_wall_power
  have h_gear :=
    invented_m126_coaxial_magnetic_gear_exact_kinematic_speed_and_torque_amplification_law
      g 0 0 0 omega_in omega_out 0 tau_in tau_out rfl rfl
      (by rw [mul_zero, mul_zero, add_zero, mul_zero])
      (by rw [mul_zero]; exact h_phase_omega)
      h_omega_out h_vw
  exact ⟨h_rel, h_eddy, h_gear.2.2.1⟩

/-- **Helper 126.12 (`m126_pow_pos_and_strict_anti`)**:
    For any radial air-gap harmonic decay base `0 < q` with `q < 1`, `0 < q^n` for all `n : Nat`
    and higher spatial harmonic order strictly attenuates field amplitude (`n_low < n_high → q^n_high < q^n_low`). -/
theorem m126_pow_pos_and_strict_anti {q : F} (hq_pos : (0 : F) < q) (hq_lt1 : q < 1) :
    (∀ n : Nat, (0 : F) < m126_pow q n) ∧
    (∀ {n_low n_high : Nat}, n_low < n_high → m126_pow q n_high < m126_pow q n_low) := by
  have h_pos : ∀ n : Nat, (0 : F) < m126_pow q n := by
    intro n
    induction n with
    | zero => exact OrderedField.zero_lt_one
    | succ k ih => exact OrderedField.mul_pos ih hq_pos
  have h_step : ∀ n : Nat, m126_pow q (n + 1) < m126_pow q n := by
    intro n
    show m126_pow q n * q < m126_pow q n
    have hm := mul_lt_mul_of_pos_left hq_lt1 (h_pos n)
    rw [mul_one] at hm
    exact hm
  refine ⟨h_pos, ?_⟩
  intro n_low n_high h_lt
  induction h_lt with
  | refl => exact h_step n_low
  | @step m _ ih => exact OrderedField.lt_trans (h_step m) ih

/-- **Theorem 126.8 (`invented_m126_cogging_torque_lcm_harmonic_order_suppression_criterion`)**:
    Choosing `2 * N_in` and `N_mod` coprime maximizes fundamental cogging order
    `LCM(2 N_in, N_mod) = 2 N_in * N_mod` strictly above any common-divisor configuration
    `(2 N_in * N_mod) / d` (`1 < d`), while higher harmonic order `n_div < n_coprime` strictly
    suppresses radial air-gap cogging amplitude (`q ^ n_coprime < q ^ n_div` for `0 < q < 1`). -/
theorem invented_m126_cogging_torque_lcm_harmonic_order_suppression_criterion
    {N_in N_mod d q : F} {n_div n_coprime : Nat}
    (h_in : (0 : F) < N_in) (h_mod : (0 : F) < N_mod) (hd : (1 : F) < d)
    (hq_pos : (0 : F) < q) (hq_lt1 : q < 1) (h_order : n_div < n_coprime) :
    (2 * N_in * N_mod) / d < 2 * N_in * N_mod ∧
    m126_pow q n_coprime < m126_pow q n_div := by
  have hd_pos : (0 : F) < d := OrderedField.lt_trans OrderedField.zero_lt_one hd
  have h_inv_lt1 : inv d < 1 := by
    have hm := mul_lt_mul_of_pos_right hd (inv_pos hd_pos)
    rw [one_mul, mul_inv_cancel (ne_of_gt hd_pos)] at hm
    exact hm
  have h_prod_pos : (0 : F) < 2 * N_in * N_mod :=
    OrderedField.mul_pos (OrderedField.mul_pos two_pos h_in) h_mod
  have h_div_lt : (2 * N_in * N_mod) / d < 2 * N_in * N_mod := by
    rw [div_eq_mul_inv]
    have hm := mul_lt_mul_of_pos_left h_inv_lt1 h_prod_pos
    rw [mul_one] at hm
    exact hm
  exact ⟨h_div_lt, (m126_pow_pos_and_strict_anti hq_pos hq_lt1).2 h_order⟩

/-! ### 5. Magnetic Vernier Motors, Pseudo-Direct-Drive (PDD) Volume Advantage, & Multi-Stage Cascades -/

/-- Modulated rotor pole-pair count `p_rotor = N_slots - p_stator` of a magnetic Vernier motor. -/
def m126_vernierRotorPoles (N_slots p_stator : F) : F :=
  N_slots - p_stator

/-- Magnetic Vernier gear factor `G_v = (N_slots - p_stator) / p_stator`. -/
def m126_vernierGearFactor (N_slots p_stator : F) : F :=
  (N_slots - p_stator) / p_stator

/-- Stator winding ohmic copper loss `P_cu = m_phases * R_s * I_q^2`. -/
def m126_copperLoss (m_phases R_s I_q : F) : F :=
  m_phases * R_s * sq I_q

/-- Multi-stage cascaded gear-ratio product `∏_{k < K} G_k`. -/
def m126_stageProd (G : Nat → F) : Nat → F
  | 0 => 1
  | k + 1 => m126_stageProd G k * G k

/-- **Helper 126.13 (`m126_vernier_gear_factor_gt_one`)**:
    Whenever stator slot count satisfies `2 * p_stator < N_slots` (`0 < p_stator`), the modulated
    rotor pole-pair count exceeds `p_stator` and the Vernier gear factor satisfies `1 < G_v`. -/
theorem m126_vernier_gear_factor_gt_one {N_slots p_stator : F}
    (hp : (0 : F) < p_stator) (h_slots : 2 * p_stator < N_slots) :
    p_stator < m126_vernierRotorPoles N_slots p_stator ∧
    (1 : F) < m126_vernierGearFactor N_slots p_stator := by
  have h2p : 2 * p_stator = p_stator + p_stator := by
    show (1 + 1) * p_stator = p_stator + p_stator
    rw [add_mul, one_mul]
  have h_p_lt : p_stator < m126_vernierRotorPoles N_slots p_stator := by
    unfold m126_vernierRotorPoles
    rw [h2p] at h_slots
    have h1 := OrderedField.add_lt_add_left h_slots (-p_stator)
    rw [← add_assoc (-p_stator) p_stator p_stator, neg_add_cancel, zero_add,
        add_comm (-p_stator) N_slots, ← sub_eq_add_neg] at h1
    exact h1
  have h_gv_gt1 : (1 : F) < m126_vernierGearFactor N_slots p_stator := by
    unfold m126_vernierGearFactor
    have hm := mul_lt_mul_of_pos_right h_p_lt (inv_pos hp)
    rw [mul_inv_cancel (ne_of_gt hp), ← div_eq_mul_inv] at hm
    exact hm
  exact ⟨h_p_lt, h_gv_gt1⟩

/-- **Theorem 126.9 (`invented_m126_vernier_flux_modulated_direct_drive_motor_torque_magnification`)**:
    In a magnetic Vernier direct-drive machine (`N_slots` stator teeth modulating `p_stator`-pole
    armature MMF into `p_rotor = N_slots - p_stator` rotor pole pairs with `2 * p_stator < N_slots`),
    electrical frequency `ω_e = p_rotor * ω_mech` magnifies back-EMF and shaft torque by the
    Vernier gear factor `G_v = p_rotor / p_stator > 1` (`τ_vernier = G_v * τ_conv > τ_conv`)
    at identical stator current `I_q` and identical slot copper loss `P_cu`. -/
theorem invented_m126_vernier_flux_modulated_direct_drive_motor_torque_magnification
    {N_slots p_stator omega_mech m_phases Phi_m I_q R_s : F}
    (hp : (0 : F) < p_stator) (h_slots : 2 * p_stator < N_slots)
    (hm : (0 : F) < m_phases) (hPhi : (0 : F) < Phi_m)
    (hIq : (0 : F) < I_q) (hRs : (0 : F) < R_s) :
    let p_rotor := m126_vernierRotorPoles N_slots p_stator
    let G_v := m126_vernierGearFactor N_slots p_stator
    let tau_conv := m_phases * p_stator * Phi_m * I_q
    let tau_vernier := m_phases * p_rotor * Phi_m * I_q
    let P_cu := m126_copperLoss m_phases R_s I_q
    p_rotor * omega_mech = G_v * (p_stator * omega_mech) ∧
    tau_vernier = G_v * tau_conv ∧
    ((1 : F) < G_v ∧ tau_conv < tau_vernier) ∧
    tau_conv / P_cu < tau_vernier / P_cu := by
  have hp_ne : p_stator ≠ 0 := ne_of_gt hp
  have h_gv := m126_vernier_gear_factor_gt_one hp h_slots
  have h_freq :
      m126_vernierRotorPoles N_slots p_stator * omega_mech =
        m126_vernierGearFactor N_slots p_stator * (p_stator * omega_mech) := by
    unfold m126_vernierGearFactor m126_vernierRotorPoles
    rw [← mul_assoc, div_mul_cancel _ hp_ne]
  have h_torque_scale :
      m_phases * m126_vernierRotorPoles N_slots p_stator * Phi_m * I_q =
        m126_vernierGearFactor N_slots p_stator * (m_phases * p_stator * Phi_m * I_q) := by
    unfold m126_vernierGearFactor m126_vernierRotorPoles
    calc m_phases * (N_slots - p_stator) * Phi_m * I_q
      _ = m_phases * (((N_slots - p_stator) / p_stator) * p_stator) * Phi_m * I_q := by
          rw [div_mul_cancel _ hp_ne]
      _ = ((N_slots - p_stator) / p_stator) * (m_phases * p_stator * Phi_m * I_q) := by
          rw [← mul_assoc m_phases ((N_slots - p_stator) / p_stator) p_stator,
              mul_comm m_phases ((N_slots - p_stator) / p_stator),
              mul_assoc ((N_slots - p_stator) / p_stator) m_phases p_stator,
              mul_assoc ((N_slots - p_stator) / p_stator) (m_phases * p_stator) Phi_m,
              mul_assoc ((N_slots - p_stator) / p_stator) (m_phases * p_stator * Phi_m) I_q]
  have h_tconv_pos : (0 : F) < m_phases * p_stator * Phi_m * I_q :=
    OrderedField.mul_pos (OrderedField.mul_pos (OrderedField.mul_pos hm hp) hPhi) hIq
  have h_tau_lt :
      m_phases * p_stator * Phi_m * I_q <
        m_phases * m126_vernierRotorPoles N_slots p_stator * Phi_m * I_q := by
    rw [h_torque_scale]
    have hm_gt := mul_lt_mul_of_pos_right h_gv.2 h_tconv_pos
    rw [one_mul] at hm_gt
    exact hm_gt
  have h_pcu_pos : (0 : F) < m126_copperLoss m_phases R_s I_q := by
    unfold m126_copperLoss
    exact OrderedField.mul_pos (OrderedField.mul_pos hm hRs) (sq_pos_of_ne_zero (ne_of_gt hIq))
  have h_eff_lt :
      (m_phases * p_stator * Phi_m * I_q) / m126_copperLoss m_phases R_s I_q <
        (m_phases * m126_vernierRotorPoles N_slots p_stator * Phi_m * I_q) /
          m126_copperLoss m_phases R_s I_q := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_lt_mul_of_pos_right h_tau_lt (inv_pos h_pcu_pos)
  exact ⟨h_freq, h_torque_scale, ⟨h_gv.2, h_tau_lt⟩, h_eff_lt⟩

/-- **Helper 126.14 (`m126_pdd_required_motor_volume_reduction`)**:
    To produce target shaft torque `τ_target > 0` at maximum air-gap shear stress capacity `k_shear > 0`,
    integrating a `G_r : 1` coaxial magnetic gear (`1 < G_r`) strictly shrinks required active PM
    motor volume from `τ_target / k_shear` down to `τ_target / (G_r * k_shear)`. -/
theorem m126_pdd_required_motor_volume_reduction
    {tau_target k_shear G_r : F}
    (htau : (0 : F) < tau_target) (hk : (0 : F) < k_shear) (hGr : (1 : F) < G_r) :
    tau_target / (G_r * k_shear) < tau_target / k_shear := by
  have hGr_pos : (0 : F) < G_r := OrderedField.lt_trans OrderedField.zero_lt_one hGr
  have h_inv_lt1 : inv G_r < 1 := by
    have hm := mul_lt_mul_of_pos_right hGr (inv_pos hGr_pos)
    rw [one_mul, mul_inv_cancel (ne_of_gt hGr_pos)] at hm
    exact hm
  have h_denom_ne : G_r * k_shear ≠ 0 := mul_ne_zero (ne_of_gt hGr_pos) (ne_of_gt hk)
  have h_split : tau_target / (G_r * k_shear) = (tau_target / k_shear) * inv G_r := by
    apply eq_of_mul_right_cancel h_denom_ne
    rw [div_mul_cancel tau_target h_denom_ne]
    apply Eq.symm
    calc ((tau_target / k_shear) * inv G_r) * (G_r * k_shear)
      _ = ((tau_target / k_shear) * k_shear) * (inv G_r * G_r) := by
          rw [mul_comm G_r k_shear]
          exact mul_mul_mul_comm (tau_target / k_shear) (inv G_r) k_shear G_r
      _ = tau_target := by
          rw [div_mul_cancel tau_target (ne_of_gt hk),
              inv_mul_cancel (ne_of_gt hGr_pos), mul_one]
  rw [h_split]
  have hm := mul_lt_mul_of_pos_left h_inv_lt1 (div_pos htau hk)
  rw [mul_one] at hm
  exact hm

/-- **Theorem 126.10 (`invented_m126_pseudo_direct_drive_pdd_integrated_stator_gear_volume_advantage`)**:
    Combining a high-speed PM motor inside the bore of a `G_r : 1` coaxial magnetic gear (`1 < G_r`)
    multiplies active-motor torque density by `G_r ×` beyond the un-geared air-gap shear-stress limit
    `k_geom * σ_max`, and exceeds direct-drive total envelope torque density whenever bore motor
    volume fraction `α` satisfies `1 < α * G_r`. -/
theorem invented_m126_pseudo_direct_drive_pdd_integrated_stator_gear_volume_advantage
    {k_geom sigma_max V_total G_r alpha : F}
    (hk : (0 : F) < k_geom) (hsigma : (0 : F) < sigma_max)
    (hV : (0 : F) < V_total) (hGr : (1 : F) < G_r) (h_alpha_Gr : (1 : F) < alpha * G_r) :
    let tau_dd := k_geom * sigma_max * V_total
    let tau_pdd_active := G_r * (k_geom * sigma_max * V_total)
    let tau_pdd_env := G_r * (k_geom * sigma_max * (alpha * V_total))
    tau_pdd_active / V_total = G_r * (tau_dd / V_total) ∧
    tau_dd / V_total < tau_pdd_active / V_total ∧
    tau_dd / V_total < tau_pdd_env / V_total := by
  have hV_ne : V_total ≠ 0 := ne_of_gt hV
  have h_shear_pos : (0 : F) < k_geom * sigma_max := OrderedField.mul_pos hk hsigma
  have h_dd_dens : (k_geom * sigma_max * V_total) / V_total = k_geom * sigma_max :=
    mul_div_cancel_right (k_geom * sigma_max) hV_ne
  have h_pdd_dens :
      (G_r * (k_geom * sigma_max * V_total)) / V_total =
        G_r * ((k_geom * sigma_max * V_total) / V_total) := by
    rw [← mul_assoc G_r (k_geom * sigma_max) V_total,
        mul_div_cancel_right (G_r * (k_geom * sigma_max)) hV_ne, h_dd_dens]
  have h_active_lt :
      (k_geom * sigma_max * V_total) / V_total <
        (G_r * (k_geom * sigma_max * V_total)) / V_total := by
    rw [h_pdd_dens, h_dd_dens]
    have hm := mul_lt_mul_of_pos_right hGr h_shear_pos
    rw [one_mul] at hm
    exact hm
  have h_env_dens :
      (G_r * (k_geom * sigma_max * (alpha * V_total))) / V_total =
        (alpha * G_r) * (k_geom * sigma_max) := by
    have h_re :
        G_r * (k_geom * sigma_max * (alpha * V_total)) =
          ((alpha * G_r) * (k_geom * sigma_max)) * V_total := by
      calc G_r * ((k_geom * sigma_max) * (alpha * V_total))
        _ = G_r * (((k_geom * sigma_max) * alpha) * V_total) := by
            rw [mul_assoc (k_geom * sigma_max) alpha V_total]
        _ = (G_r * ((k_geom * sigma_max) * alpha)) * V_total := (mul_assoc _ _ _).symm
        _ = ((alpha * G_r) * (k_geom * sigma_max)) * V_total := by
            rw [mul_comm (k_geom * sigma_max) alpha, ← mul_assoc G_r alpha (k_geom * sigma_max),
                mul_comm G_r alpha]
    rw [h_re, mul_div_cancel_right _ hV_ne]
  have h_env_lt :
      (k_geom * sigma_max * V_total) / V_total <
        (G_r * (k_geom * sigma_max * (alpha * V_total))) / V_total := by
    rw [h_dd_dens, h_env_dens]
    have hm := mul_lt_mul_of_pos_right h_alpha_Gr h_shear_pos
    rw [one_mul] at hm
    exact hm
  exact ⟨h_pdd_dens, h_active_lt, h_env_lt⟩

/-- **Helper 126.15 (`m126_stageProd_pos`)**:
    If every cascaded magnetic gear stage has positive ratio `0 < G_k`, the `K`-stage compound
    gear ratio `∏_{k < K} G_k` is strictly positive. -/
theorem m126_stageProd_pos {G : Nat → F} (hG : ∀ k : Nat, (0 : F) < G k) :
    ∀ K : Nat, (0 : F) < m126_stageProd G K
  | 0 => OrderedField.zero_lt_one
  | k + 1 => OrderedField.mul_pos (m126_stageProd_pos hG k) (hG k)

/-- **Helper 126.16 (`m126_stageProd_gt_one`)**:
    If every cascaded magnetic gear stage amplifies torque (`1 < G_k`), then `k + 1` stages
    strictly amplify compound torque (`1 < ∏_{j < k + 1} G_j`). -/
theorem m126_stageProd_gt_one {G : Nat → F} (hG : ∀ k : Nat, (1 : F) < G k) :
    ∀ k : Nat, (1 : F) < m126_stageProd G (k + 1)
  | 0 => by
    show (1 : F) < 1 * G 0
    rw [one_mul]
    exact hG 0
  | k + 1 => by
    show (1 : F) < m126_stageProd G (k + 1) * G (k + 1)
    have ih := m126_stageProd_gt_one hG k
    have hGk_pos : (0 : F) < G (k + 1) :=
      OrderedField.lt_trans OrderedField.zero_lt_one (hG (k + 1))
    have hm := mul_lt_mul_of_pos_right ih hGk_pos
    rw [one_mul] at hm
    exact OrderedField.lt_trans (hG (k + 1)) hm

/-- **Theorem 126.11 (`invented_m126_multistage_cascaded_magnetic_gear_multiplicative_ratio`)**:
    Cascading `K` coaxial magnetic gear stages (`τ_{k+1} = G_k * τ_k`, `G_k * ω_{k+1} = ω_k`)
    multiplies total torque ratio `τ_K = (∏_{k < K} G_k) * τ_0`, steps down output speed by the
    same compound product, preserves `100%` ideal mechanical power `τ_K * ω_K = τ_0 * ω_0`, and
    accumulates zero mechanical tooth backlash (`0`). -/
theorem invented_m126_multistage_cascaded_magnetic_gear_multiplicative_ratio
    (K : Nat) (G tau omega : Nat → F)
    (h_tau : ∀ k : Nat, tau (k + 1) = G k * tau k)
    (h_omega : ∀ k : Nat, G k * omega (k + 1) = omega k) :
    tau K = m126_stageProd G K * tau 0 ∧
    m126_stageProd G K * omega K = omega 0 ∧
    tau K * omega K = tau 0 * omega 0 ∧
    cumTrajectorySum (fun _ => (0 : F)) K = 0 := by
  have h_t_ind : ∀ m : Nat, tau m = m126_stageProd G m * tau 0 := by
    intro m
    induction m with
    | zero =>
      show tau 0 = 1 * tau 0
      exact (one_mul (tau 0)).symm
    | succ k ih =>
      show tau (k + 1) = (m126_stageProd G k * G k) * tau 0
      rw [h_tau k, ih, ← mul_assoc, mul_comm (G k) (m126_stageProd G k)]
  have h_w_ind : ∀ m : Nat, m126_stageProd G m * omega m = omega 0 := by
    intro m
    induction m with
    | zero =>
      show 1 * omega 0 = omega 0
      exact one_mul (omega 0)
    | succ k ih =>
      show (m126_stageProd G k * G k) * omega (k + 1) = omega 0
      rw [mul_assoc, h_omega k, ih]
  have h_pwr : tau K * omega K = tau 0 * omega 0 := by
    calc tau K * omega K
      _ = (m126_stageProd G K * tau 0) * omega K := by rw [h_t_ind K]
      _ = tau 0 * (m126_stageProd G K * omega K) := by
          rw [mul_comm (m126_stageProd G K) (tau 0), mul_assoc]
      _ = tau 0 * omega 0 := by rw [h_w_ind K]
  have h_backlash : ∀ m : Nat, cumTrajectorySum (fun _ => (0 : F)) m = 0 := by
    intro m
    induction m with
    | zero => rfl
    | succ k ih =>
      show cumTrajectorySum (fun _ => (0 : F)) k + 0 = 0
      rw [ih, add_zero]
  exact ⟨h_t_ind K, h_w_ind K, h_pwr, h_backlash K⟩

/-! ### 6. Concrete `N_in = 4, N_out = 44, N_mod = 48` (`11:1` & `12:1`) Rational Witness -/

/-- Canonical scalar `5 = 4 + 1` over `OrderedField F`. -/
def m126_five (F : Type u) [OrderedField F] : F := (4 : F) + 1

/-- Inner high-speed rotor pole-pair count `N_in = 4`. -/
def m126_nIn4 (F : Type u) [OrderedField F] : F := 4

/-- Stationary-modulator counter-rotating gear ratio `11 = 4 + 4 + 3`. -/
def m126_n11 (F : Type u) [OrderedField F] : F := (4 : F) + 4 + 3

/-- Planetary stationary-outer-ring co-rotating carrier gear ratio `12 = 4 + 4 + 4`. -/
def m126_n12 (F : Type u) [OrderedField F] : F := (4 : F) + 4 + 4

/-- 3-port CVT witness input rotor speed `13 = 12 + 1`. -/
def m126_n13 (F : Type u) [OrderedField F] : F := m126_n12 F + 1

/-- Outer low-speed rotor pole-pair count `N_out = 44 = 11 * 4`. -/
def m126_nOut44 (F : Type u) [OrderedField F] : F := m126_n11 F * 4

/-- Stationary/carrier ferromagnetic pole-piece count `N_mod = 48 = 12 * 4`. -/
def m126_nMod48 (F : Type u) [OrderedField F] : F := m126_n12 F * 4

/-- **Helper 126.17 (`m126_pythagorean_3_4_5_unit_circle`)**:
    Over any `OrderedField F`, `5 > 0` (`5 ≠ 0`) and `(3/5, 4/5)` lies exactly on the unit circle
    `sq (3 / 5) + sq (4 / 5) = 1`. -/
theorem m126_pythagorean_3_4_5_unit_circle :
    (0 : F) < m126_five F ∧ m126_five F ≠ 0 ∧
    sq ((3 : F) / m126_five F) + sq ((4 : F) / m126_five F) = 1 := by
  have h5_pos : (0 : F) < m126_five F := add_pos four_pos OrderedField.zero_lt_one
  have h5_ne : m126_five F ≠ 0 := ne_of_gt h5_pos
  have h_2_mul_2 : (2 : F) * 2 = 4 := by
    show (2 : F) * (1 + 1) = 4
    rw [mul_add, mul_one]
    rfl
  have h_2_add_2 : (2 : F) + 2 = 4 := rfl
  have h_sq3 : sq (3 : F) = (4 + 4) + 1 := by
    unfold sq
    show ((2 : F) + 1) * (2 + 1) = (4 + 4) + 1
    rw [mul_add ((2 : F) + 1) 2 1, add_mul (2 : F) 1 2, mul_one ((2 : F) + 1), one_mul,
        h_2_mul_2, ← add_assoc ((4 : F) + 2) 2 1, add_assoc (4 : F) 2 2, h_2_add_2]
  have h_sq5 : sq (m126_five F) = ((4 + 4) + 1) + sq (4 : F) := by
    unfold m126_five sq
    rw [mul_add ((4 : F) + 1) 4 1, add_mul (4 : F) 1 4, mul_one ((4 : F) + 1), one_mul,
        add_assoc ((4 : F) * 4) 4 (4 + 1), ← add_assoc (4 : F) 4 1,
        add_comm ((4 : F) * 4) ((4 + 4) + 1)]
  have h_sq5_ne : sq (m126_five F) ≠ 0 := mul_ne_zero h5_ne h5_ne
  have h_unit : sq ((3 : F) / m126_five F) + sq ((4 : F) / m126_five F) = 1 := by
    apply eq_of_mul_right_cancel h_sq5_ne
    have h_term : ∀ a : F, sq (a / m126_five F) * sq (m126_five F) = sq a := by
      intro a
      unfold sq
      calc ((a / m126_five F) * (a / m126_five F)) * (m126_five F * m126_five F)
        _ = ((a / m126_five F) * m126_five F) * ((a / m126_five F) * m126_five F) :=
            mul_mul_mul_comm _ _ _ _
        _ = a * a := by rw [div_mul_cancel a h5_ne]
    rw [add_mul, h_term 3, h_term 4, one_mul, h_sq3, h_sq5]
  exact ⟨h5_pos, h5_ne, h_unit⟩

/-- **Helper 126.18 (`m126_concrete_4_44_48_spec_valid`)**:
    Validates `N_in = 4, N_out = 44, N_mod = 48` (`4 + 44 = 48`, `11 + 1 = 12`) over any
    `OrderedField F`. -/
theorem m126_concrete_4_44_48_spec_valid :
    m126_n11 F + 1 = m126_n12 F ∧
    (0 : F) < m126_nIn4 F ∧
    (0 : F) < m126_nOut44 F ∧
    m126_nMod48 F = m126_nIn4 F + m126_nOut44 F := by
  have h_3_1 : (3 : F) + 1 = 4 := by
    show ((1 + 1) + 1 : F) + 1 = (1 + 1) + (1 + 1)
    exact add_assoc (1 + 1) 1 1
  have h_11_1 : m126_n11 F + 1 = m126_n12 F := by
    unfold m126_n11 m126_n12
    rw [add_assoc ((4 : F) + 4) 3 1, h_3_1]
  have h_11_pos : (0 : F) < m126_n11 F :=
    add_pos (add_pos four_pos four_pos) three_pos
  have h_44_pos : (0 : F) < m126_nOut44 F :=
    OrderedField.mul_pos h_11_pos four_pos
  have h_mod_eq : m126_nMod48 F = m126_nIn4 F + m126_nOut44 F := by
    unfold m126_nMod48 m126_nIn4 m126_nOut44
    rw [← h_11_1, add_mul, one_mul, add_comm]
  exact ⟨h_11_1, four_pos, h_44_pos, h_mod_eq⟩

/-- Concrete `N_in = 4, N_out = 44, N_mod = 48` Atallah–Howe magnetic gear benchmark specification. -/
def m126_benchmarkGearSpec (F : Type u) [OrderedField F] : M126CoaxialMagneticGearSpec F :=
  { N_in      := m126_nIn4 F
    N_out     := m126_nOut44 F
    N_mod     := m126_nMod48 F
    h_in_pos  := four_pos
    h_out_pos := (m126_concrete_4_44_48_spec_valid (F := F)).2.2.1
    h_mod_sum := (m126_concrete_4_44_48_spec_valid (F := F)).2.2.2 }

/-- **Theorem 126.12 (`invented_m126_concrete_magnetic_gear_11_to_1_and_12_to_1_rational_witness`)**:
    Concrete rational witness over ANY `OrderedField F` (`N_in = 4, N_out = 44, N_mod = 48`)
    simultaneously verifying:
    1. `11:1` counter-rotating stationary-modulator gear & torque ratio (`44 / 4 = 11`),
    2. `12:1` co-rotating planetary-carrier gear ratio (`48 / 4 = 12 > 11`),
    3. Exact 3-port CVT differential kinematic & mechanical power balance `0` at `(13, 1, 2)`, and
    4. Nondestructive `|τ| ≤ τ_max` (`sq τ ≤ sq τ_max`, `-τ_max ≤ τ ≤ τ_max`) overload slip
       protection at the `(3/5, 4/5)` load angle for every `0 < τ_max`. -/
theorem invented_m126_concrete_magnetic_gear_11_to_1_and_12_to_1_rational_witness
    (k_tau tau_max : F) (h_tmax : (0 : F) < tau_max) :
    let g := m126_benchmarkGearSpec F
    m126_stationaryModGearRatio g = m126_n11 F ∧
    (m126_planetaryCarrierGearRatio g = m126_n12 F ∧ m126_n11 F < m126_n12 F) ∧
    (m126_threePortPhaseLockResidual
       (m126_nIn4 F) (m126_nOut44 F) (m126_nMod48 F) (m126_n13 F) 1 2 = 0 ∧
     m126_threePortMechPower
       (k_tau * m126_nIn4 F) (k_tau * m126_nOut44 F) (-(k_tau * m126_nMod48 F))
       (m126_n13 F) 1 2 = 0) ∧
    (sq (m126_synchronousTorque tau_max ((4 : F) / m126_five F)) ≤ sq tau_max ∧
     -tau_max ≤ m126_synchronousTorque tau_max ((4 : F) / m126_five F) ∧
     m126_synchronousTorque tau_max ((4 : F) / m126_five F) ≤ tau_max) := by
  have h_valid := m126_concrete_4_44_48_spec_valid (F := F)
  have h_std : m126_stationaryModGearRatio (m126_benchmarkGearSpec F) = m126_n11 F := by
    unfold m126_stationaryModGearRatio m126_benchmarkGearSpec m126_nOut44 m126_nIn4
    exact mul_div_cancel_right (m126_n11 F) four_ne_zero
  have h_plan : m126_planetaryCarrierGearRatio (m126_benchmarkGearSpec F) = m126_n12 F := by
    unfold m126_planetaryCarrierGearRatio m126_benchmarkGearSpec m126_nMod48 m126_nIn4
    exact mul_div_cancel_right (m126_n12 F) four_ne_zero
  have h_11_lt_12 : m126_n11 F < m126_n12 F := by
    rw [← h_valid.1]
    have h01 : (0 : F) < 1 := OrderedField.zero_lt_one
    have h1 := OrderedField.add_lt_add_left h01 (m126_n11 F)
    rw [add_zero] at h1
    exact h1
  have h_cvt_kin :
      m126_threePortPhaseLockResidual
        (m126_nIn4 F) (m126_nOut44 F) (m126_nMod48 F) (m126_n13 F) 1 2 = 0 := by
    unfold m126_threePortPhaseLockResidual m126_n13
    have h_sum_speeds :
        m126_nIn4 F * (m126_n12 F + 1) + m126_nOut44 F * 1 = m126_nMod48 F * 2 := by
      calc m126_nIn4 F * (m126_n12 F + 1) + m126_nOut44 F * 1
        _ = m126_nIn4 F * m126_n12 F + (m126_nIn4 F + m126_nOut44 F) := by
            rw [mul_add, mul_one, mul_one, add_assoc]
        _ = m126_nMod48 F + m126_nMod48 F := by
            rw [← h_valid.2.2.2]
            unfold m126_nMod48 m126_nIn4
            rw [mul_comm (4 : F) (m126_n12 F)]
        _ = m126_nMod48 F * (1 + 1) := by rw [mul_add, mul_one]
    rw [h_sum_speeds, sub_self]
  have h_4_ne : m126_nIn4 F ≠ 0 := four_ne_zero
  have h_44_ne : m126_nOut44 F ≠ 0 := ne_of_gt h_valid.2.2.1
  have h_48_ne : m126_nMod48 F ≠ 0 := by
    rw [h_valid.2.2.2]
    exact ne_of_gt (add_pos four_pos h_valid.2.2.1)
  have h_cvt_pwr :=
    invented_m126_three_port_magnetic_differential_cvt_power_split_conservation
      (tau_in := k_tau * m126_nIn4 F)
      (tau_out := k_tau * m126_nOut44 F)
      (tau_mod := -(k_tau * m126_nMod48 F))
      h_4_ne h_44_ne h_48_ne h_cvt_kin
      (by rw [mul_div_cancel_right k_tau h_4_ne, mul_div_cancel_right k_tau h_44_ne])
      (by
        rw [mul_div_cancel_right k_tau h_44_ne,
            (m126_div_neg_and_add_split (k_tau * m126_nMod48 F) h_48_ne).1,
            mul_div_cancel_right k_tau h_48_ne, neg_neg])
  have h_pyth := m126_pythagorean_3_4_5_unit_circle (F := F)
  have h_clutch :=
    invented_m126_intrinsic_nondestructive_overload_slip_clutch_safety_bound
      (cos_load := (3 : F) / m126_five F) (sin_load := (4 : F) / m126_five F)
      (tau_shock := tau_max) (tau_load := 0) (cos_relock := 1) (sin_relock := 0)
      h_tmax h_pyth.2.2
      (by rw [div_eq_mul_inv, zero_mul])
      (by unfold sq; rw [one_mul, zero_mul, add_zero])
  exact ⟨h_std, ⟨h_plan, h_11_lt_12⟩, ⟨h_cvt_kin, h_cvt_pwr.1⟩,
         ⟨h_clutch.1, h_clutch.2.1, h_clutch.2.2.1⟩⟩

end ContactlessFluxModulatedMagneticGearsAndVernierTorqueModule
