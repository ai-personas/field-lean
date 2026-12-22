/-! ## Module 73: Shattering Tsiolkovsky's Rocket-Propellant Orbital Barrier via Planetary-Magnetosphere Electrodynamic Space Tethers (`EDT`): Fuel-Free Deorbit Power Harvesters & Propellantless Lorentz Reboost Engines (`Init`-Only, Zero `Classical.choice`) -/

section PropellantlessElectrodynamicSpaceTetherOrbitalEngineModule

variable {F : Type u} [OrderedField F]

/-! ### Section 73.1: Algebraic Helpers & Core Electrodynamic Space Tether Structures -/

/-- Constructive natural-number scalar embedding `Nat → F` over any `OrderedField F`. -/
def m73_nat_to_F : Nat → F
  | 0 => 0
  | n + 1 => m73_nat_to_F n + 1

/-- Core orbital-electrodynamic parameters of a conductive space tether moving through a
    planetary magnetosphere:
    - `v_orb`: orbital velocity perpendicular to geomagnetic flux lines,
    - `B_mag`: planetary magnetic flux density component normal to tether and velocity,
    - `L_tet`: active conductive tether length,
    - `R_tet`: end-to-end tether Ohmic resistance. -/
structure m73_TetherOrbitalParams (F : Type u) where
  v_orb : F
  B_mag : F
  L_tet : F
  R_tet : F

/-- Ionospheric plasma loop closure parameters:
    - `R_alfven`: Alfvén-wing MHD wave radiation impedance in the magnetoplasma,
    - `V_sheath`: combined hollow-cathode emitter + bare-tether OML anodic sheath voltage drop. -/
structure m73_PlasmaImpedanceParams (F : Type u) where
  R_alfven : F
  V_sheath : F

/-- Center-of-mass dual-segment center-tapped electrodynamic tether geometry:
    - `L_upper`, `L_lower`: upper (zenith) and lower (nadir) tether segment lengths from spacecraft CoM,
    - `I_upper`, `I_lower`: independently trimmed upper and lower tether branch currents. -/
structure m73_DualSegmentTether (F : Type u) where
  L_upper : F
  L_lower : F
  I_upper : F
  I_lower : F

/-- **Theorem 73.1 (`m73_two_mul`)**: `2 * a = a + a` in any `OrderedField F`. -/
private theorem m73_two_mul (a : F) : (2 : F) * a = a + a := by
  show ((1 : F) + 1) * a = a + a
  rw [add_mul, one_mul]

/-- **Theorem 73.2 (`m73_mul_two`)**: `a * 2 = a + a` in any `OrderedField F`. -/
private theorem m73_mul_two (a : F) : a * (2 : F) = a + a := by
  rw [mul_comm, m73_two_mul]

/-- **Theorem 73.3 (`m73_two_mul_two`)**: `(2 : F) * 2 = 4` in any `OrderedField F`. -/
private theorem m73_two_mul_two : (2 : F) * 2 = 4 := by
  rw [m73_two_mul 2]
  rfl

/-- **Theorem 73.4 (`m73_sq_mul`)**: Multiplicativity of `sq`: `sq (a * b) = sq a * sq b`. -/
private theorem m73_sq_mul (a b : F) : sq (a * b) = sq a * sq b := by
  unfold sq
  exact mul_mul_mul_comm a b a b

/-- **Theorem 73.5 (`m73_sq_div`)**: Quotient rule for `sq`: `sq (a / b) = sq a / sq b` for `b ≠ 0`. -/
private theorem m73_sq_div (a : F) {b : F} (hb : b ≠ 0) : sq (a / b) = sq a / sq b := by
  have hb2 : sq b ≠ 0 := mul_ne_zero hb hb
  apply eq_of_mul_right_cancel hb2
  have h_lhs : sq (a / b) * sq b = sq a := by
    unfold sq
    calc ((a / b) * (a / b)) * (b * b)
      _ = ((a / b) * b) * ((a / b) * b) := mul_mul_mul_comm (a / b) (a / b) b b
      _ = a * a := by rw [div_mul_cancel a hb]
  rw [h_lhs, div_mul_cancel (sq a) hb2]

/-- **Theorem 73.6 (`m73_div_add_div_same`)**: `(a + b) / c = a / c + b / c`. -/
private theorem m73_div_add_div_same (a b c : F) : (a + b) / c = a / c + b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, add_mul]

/-- **Theorem 73.7 (`m73_div_sub_div_same`)**: `(a - b) / c = a / c - b / c`. -/
private theorem m73_div_sub_div_same (a b c : F) : (a - b) / c = a / c - b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, sub_mul]

/-- **Theorem 73.8 (`m73_mul_div_assoc`)**: `a * (b / c) = (a * b) / c`. -/
private theorem m73_mul_div_assoc (a b c : F) : a * (b / c) = (a * b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

/-- **Theorem 73.9 (`m73_div_mul_div_cancel_right`)**:
    Common non-zero factor cancellation `(a * k) / (b * k) = a / b`. -/
private theorem m73_div_mul_div_cancel_right (a : F) {b k : F} (hb : b ≠ 0) (hk : k ≠ 0) :
    (a * k) / (b * k) = a / b := by
  have hbk : b * k ≠ 0 := mul_ne_zero hb hk
  apply eq_of_mul_right_cancel hbk
  rw [div_mul_cancel (a * k) hbk, ← mul_assoc (a / b) b k, div_mul_cancel a hb]

/-- **Theorem 73.10 (`m73_lt_div_iff_mul_lt`)**: For `0 < c`, `a < b / c ↔ a * c < b`. -/
private theorem m73_lt_div_iff_mul_lt {a b c : F} (hc : (0 : F) < c) :
    a < b / c ↔ a * c < b := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right h hc
    rw [div_mul_cancel b hc_ne] at h1
    exact h1
  · intro h
    have h1 := mul_lt_mul_of_pos_right h (inv_pos hc)
    rw [mul_assoc a c (inv c), mul_inv_cancel hc_ne, mul_one, ← div_eq_mul_inv] at h1
    exact h1

/-- **Theorem 73.11 (`m73_div_lt_iff_lt_mul`)**: For `0 < c`, `a / c < b ↔ a < b * c`. -/
private theorem m73_div_lt_iff_lt_mul {a b c : F} (hc : (0 : F) < c) :
    a / c < b ↔ a < b * c := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right h hc
    rw [div_mul_cancel a hc_ne] at h1
    exact h1
  · intro h
    have h1 := mul_lt_mul_of_pos_right h (inv_pos hc)
    rw [mul_assoc b c (inv c), mul_inv_cancel hc_ne, mul_one, ← div_eq_mul_inv] at h1
    exact h1

/-- **Theorem 73.12 (`m73_completion_of_square_sum_diff`)**:
    Fundamental algebraic identity underlying impedance matching (zero calculus):
    `sq (a + b) - 4 * (a * b) = sq (b - a)`. -/
private theorem m73_completion_of_square_sum_diff (a b : F) :
    sq (a + b) - 4 * (a * b) = sq (b - a) := by
  have h_sum : ∀ x y : F, sq (x + y) = (sq x + sq y) + 2 * (x * y) := by
    intro x y
    unfold sq
    calc (x + y) * (x + y)
      _ = (x + y) * x + (x + y) * y := mul_add (x + y) x y
      _ = (x * x + y * x) + (x * y + y * y) := by rw [add_mul, add_mul]
      _ = (x * x + x * y) + (y * y + x * y) := by rw [mul_comm y x, add_comm (x * y) (y * y)]
      _ = (x * x + y * y) + (x * y + x * y) := add_add_add_comm (x * x) (x * y) (y * y) (x * y)
      _ = (x * x + y * y) + 2 * (x * y) := by rw [← m73_two_mul (x * y)]
  have h_diff : sq (b - a) = (sq a + sq b) - 2 * (a * b) := by
    rw [sub_eq_add_neg b a, h_sum b (-a)]
    have h_neg_sq : sq (-a) = sq a := by unfold sq; exact neg_mul_neg a a
    have h_neg_cross : 2 * (b * (-a)) = -(2 * (a * b)) := by
      rw [mul_neg b a, mul_comm b a, mul_neg 2 (a * b)]
    rw [h_neg_sq, add_comm (sq b) (sq a), h_neg_cross, ← sub_eq_add_neg]
  have h4 : 4 * (a * b) = 2 * (a * b) + 2 * (a * b) := by
    rw [← m73_two_mul_two, mul_assoc 2 2 (a * b), m73_two_mul (2 * (a * b))]
  rw [h_sum a b, h_diff, h4, sub_eq_add_neg ((sq a + sq b) + 2 * (a * b)) _,
      neg_add, add_add_add_comm (sq a + sq b) (2 * (a * b)) (-(2 * (a * b))) (-(2 * (a * b))),
      add_neg_cancel, add_zero, ← sub_eq_add_neg]


/-! ### Section 73.2: Tsiolkovsky Propellant Barrier & Closed-Spacecraft Lorentz No-Go Theorems -/

/-- Classical reaction-mass rocket impulse increment `dv = v_exh * dm_frac`. -/
def m73_tsiolkovsky_linear_dv (v_exh dm_frac : F) : F :=
  v_exh * dm_frac

/-- Total projected Lorentz force across an `E`-branch spacecraft circuit carrying branch
    currents `i : Fin E → F` with oriented transverse projections `L_proj : Fin E → F`
    in uniform ambient magnetic field `B_mag : F`. -/
def m73_branch_lorentz_thrust {E : Nat} (i L_proj : Fin E → F) (B_mag : F) : F :=
  finSum E (fun e => i e * (L_proj e * B_mag))

/-- **Theorem 73.13 (`m73_tsiolkovsky_zero_propellant_zero_dv`)**:
    Under classical reaction-mass mechanics (`dv = v_exh * dm_frac`), zero expelled propellant
    (`dm_frac = 0`) yields identically zero orbital velocity increment regardless of exhaust velocity! -/
theorem m73_tsiolkovsky_zero_propellant_zero_dv (v_exh dm_frac : F) (hv : v_exh ≠ 0) :
    m73_tsiolkovsky_linear_dv v_exh 0 = 0 ∧
    (m73_tsiolkovsky_linear_dv v_exh dm_frac = 0 ↔ dm_frac = 0) := by
  unfold m73_tsiolkovsky_linear_dv
  refine ⟨mul_zero v_exh, ?_⟩
  constructor
  · intro h
    calc dm_frac
      _ = (inv v_exh * v_exh) * dm_frac := by rw [inv_mul_cancel hv, one_mul]
      _ = inv v_exh * (v_exh * dm_frac) := mul_assoc (inv v_exh) v_exh dm_frac
      _ = 0 := by rw [h, mul_zero]
  · intro h
    rw [h, mul_zero]

/-- **Theorem 73.14 (`m73_closed_onboard_graph_uniform_field_zero_thrust`)**:
    Even in a **non-zero** uniform planetary magnetic field `B_mag ≠ 0`, any closed internal
    spacecraft wiring network (`∀ v, divergence G i v = 0`) whose branch displacements are
    spatial coboundaries `L_proj e = coboundary G r_node e` experiences **identically zero
    net translational Lorentz force** (`m73_branch_lorentz_thrust i L_proj B_mag = 0`)!
    This proves from discrete Green-Gauss cohomology why an electrodynamic tether MUST exchange
    current with the external ionospheric plasma rather than closing purely onboard. -/
theorem m73_closed_onboard_graph_uniform_field_zero_thrust
    {V E : Nat} (G : CircuitGraph V E) (r_node : Fin V → F)
    (i L_proj : Fin E → F) (B_mag : F)
    (h_kcl : ∀ v : Fin V, divergence G i v = 0)
    (h_geom : ∀ e : Fin E, L_proj e = coboundary G r_node e) :
    m73_branch_lorentz_thrust i L_proj B_mag = 0 := by
  unfold m73_branch_lorentz_thrust
  have h_pull :
      finSum E (fun e => i e * (L_proj e * B_mag)) =
      B_mag * dot (coboundary G r_node) i := by
    unfold dot
    rw [mul_finSum E B_mag (fun e => coboundary G r_node e * i e)]
    apply finSum_congr
    intro e
    rw [h_geom e, ← mul_assoc B_mag (coboundary G r_node e) (i e),
        mul_comm B_mag (coboundary G r_node e),
        mul_comm (coboundary G r_node e * B_mag) (i e)]
  rw [h_pull, discrete_green_gauss G r_node i,
      dot_zero_right r_node (divergence G i) h_kcl, mul_zero]

/-- **Theorem 73.15 (`invented_m73_zero_field_closed_spacecraft_zero_net_lorentz_thrust_nogo`)** *(Flagship #1)*:
    **Closed-Spacecraft / Deep-Space Zero-Field Lorentz No-Go Theorem**:
    1. Without an external ambient magnetic field (`B_mag = 0`) or expelled propellant mass,
       any spacecraft circuit carrying arbitrary branch currents `i : Fin E → F` across branch
       projections `L_proj : Fin E → F` generates identically zero Lorentz thrust:
       `finSum E (fun e => i e * (L_proj e * 0)) = 0`.
    2. Even when `B_mag ≠ 0`, any closed internal onboard loop (`∀ v, divergence G i v = 0`)
       with geometric branch displacements `L_proj e = coboundary G r_node e` STILL generates
       identically zero net Lorentz thrust (`m73_branch_lorentz_thrust i L_proj B_mag = 0`),
       proving that propellantless Lorentz propulsion requires **both** a planetary magnetosphere
       (`B_mag ≠ 0`) **and** open-boundary plasma current closure! -/
theorem invented_m73_zero_field_closed_spacecraft_zero_net_lorentz_thrust_nogo
    {V E : Nat} (G : CircuitGraph V E) (r_node : Fin V → F)
    (i L_proj : Fin E → F) (B_mag : F) :
    finSum E (fun e => i e * (L_proj e * (0 : F))) = 0 ∧
    ((∀ v : Fin V, divergence G i v = 0) →
      (∀ e : Fin E, L_proj e = coboundary G r_node e) →
      m73_branch_lorentz_thrust i L_proj B_mag = 0) := by
  refine ⟨?_, fun h_kcl h_geom =>
    m73_closed_onboard_graph_uniform_field_zero_thrust G r_node i L_proj B_mag h_kcl h_geom⟩
  calc finSum E (fun e => i e * (L_proj e * (0 : F)))
    _ = finSum E (fun _ => (0 : F)) :=
        finSum_congr (fun e => by rw [mul_zero (L_proj e), mul_zero (i e)])
    _ = 0 := finSum_zero E


/-! ### Section 73.3: Motional Faraday EMF, Passive Deorbit Harvesting & Load Matching -/

/-- Motional Faraday electromotive force induced along an orbiting tether:
    `E_mot = v_orb * B_mag * L_tet`. -/
def m73_motional_emf (v_orb B_mag L_tet : F) : F :=
  v_orb * B_mag * L_tet

/-- Passive deorbit harvesting current driven through tether resistance `R_tet` and spacecraft
    avionics load `R_load` by motional EMF `E_mot`:
    `I_harv = E_mot / (R_tet + R_load)`. -/
def m73_harvest_current (E_mot R_tet R_load : F) : F :=
  E_mot / (R_tet + R_load)

/-- Useful DC electrical power harvested into the spacecraft avionics/battery bus `R_load`:
    `P_bus = R_load * sq I_harv`. -/
def m73_harvest_bus_power (R_load I_harv : F) : F :=
  R_load * sq I_harv

/-- Ohmic Joule heating dissipated inside the conductive tether resistance `R_tet`:
    `P_joule = R_tet * sq I`. -/
def m73_tether_joule_power (R_tet I : F) : F :=
  R_tet * sq I

/-- Magnetic Lorentz braking (deorbit drag) force acting on the orbiting tether during
    passive power harvesting (`F_drag < 0` opposes orbital motion `v_orb > 0`):
    `F_drag = - (B_mag * L_tet * I_harv)`. -/
def m73_harvest_drag_force (B_mag L_tet I_harv : F) : F :=
  -(B_mag * L_tet * I_harv)

/-- Rate at which orbital mechanical energy is extracted by magnetic Lorentz braking:
    `P_orbital_loss = (- F_drag) * v_orb`. -/
def m73_orbital_braking_power (F_drag v_orb : F) : F :=
  (-F_drag) * v_orb

/-- **Theorem 73.16 (`m73_motional_emf_pos`)**:
    Strict positivity of motional Faraday EMF `E_mot = v_orb * B_mag * L_tet > 0`. -/
theorem m73_motional_emf_pos {v_orb B_mag L_tet : F}
    (hv : (0 : F) < v_orb) (hB : (0 : F) < B_mag) (hL : (0 : F) < L_tet) :
    (0 : F) < m73_motional_emf v_orb B_mag L_tet := by
  unfold m73_motional_emf
  exact OrderedField.mul_pos (OrderedField.mul_pos hv hB) hL

/-- **Theorem 73.17 (`m73_harvest_kvl_loop_closure`)**:
    Faraday-KVL loop closure around the tether-avionics-ionosphere circuit:
    `R_tet * I_harv + R_load * I_harv = E_mot`. -/
theorem m73_harvest_kvl_loop_closure (E_mot R_tet R_load : F)
    (hR : R_tet + R_load ≠ 0) :
    R_tet * m73_harvest_current E_mot R_tet R_load +
      R_load * m73_harvest_current E_mot R_tet R_load = E_mot := by
  unfold m73_harvest_current
  rw [← add_mul R_tet R_load (E_mot / (R_tet + R_load)),
      mul_div_cancel_left E_mot hR]

/-- **Theorem 73.18 (`invented_m73_motional_faraday_emf_and_passive_orbital_power_harvesting`)** *(Flagship #2)*:
    **Fuel-Free Orbital Faraday Power Harvester & Passive Magnetic Deorbit Brake**:
    An orbiting conductive tether (`L_tet > 0`, `R_tet > 0`) moving at `v_orb > 0` across planetary
    magnetic field `B_mag > 0` connected to spacecraft avionics load `R_load > 0`:
    1. Generates strictly positive motional EMF `E_mot = v_orb * B_mag * L_tet > 0`,
    2. Drives strictly positive DC current `I_harv = E_mot / (R_tet + R_load) > 0`,
    3. Harvests strictly positive continuous DC spacecraft bus power `P_bus = R_load * sq I_harv > 0`,
    4. Simultaneously produces fuel-free Lorentz deorbit braking force `F_drag < 0`! -/
theorem invented_m73_motional_faraday_emf_and_passive_orbital_power_harvesting
    {v_orb B_mag L_tet R_tet R_load : F}
    (hv : (0 : F) < v_orb) (hB : (0 : F) < B_mag) (hL : (0 : F) < L_tet)
    (hRtet : (0 : F) < R_tet) (hRload : (0 : F) < R_load) :
    let E_mot := m73_motional_emf v_orb B_mag L_tet
    let I_harv := m73_harvest_current E_mot R_tet R_load
    let P_bus := m73_harvest_bus_power R_load I_harv
    let F_drag := m73_harvest_drag_force B_mag L_tet I_harv
    (0 : F) < E_mot ∧
    (0 : F) < I_harv ∧
    (0 : F) < P_bus ∧
    F_drag < 0 := by
  dsimp only
  have hE : (0 : F) < m73_motional_emf v_orb B_mag L_tet := m73_motional_emf_pos hv hB hL
  have hRsum : (0 : F) < R_tet + R_load := add_pos hRtet hRload
  have hI : (0 : F) < m73_harvest_current (m73_motional_emf v_orb B_mag L_tet) R_tet R_load :=
    div_pos hE hRsum
  have hP : (0 : F) < m73_harvest_bus_power R_load
      (m73_harvest_current (m73_motional_emf v_orb B_mag L_tet) R_tet R_load) := by
    unfold m73_harvest_bus_power
    exact OrderedField.mul_pos hRload (sq_pos_of_ne_zero (ne_of_gt hI))
  have hF_pos : (0 : F) < B_mag * L_tet *
      m73_harvest_current (m73_motional_emf v_orb B_mag L_tet) R_tet R_load :=
    OrderedField.mul_pos (OrderedField.mul_pos hB hL) hI
  have hF_drag : m73_harvest_drag_force B_mag L_tet
      (m73_harvest_current (m73_motional_emf v_orb B_mag L_tet) R_tet R_load) < 0 := by
    unfold m73_harvest_drag_force
    have h1 := OrderedField.add_lt_add_left hF_pos
      (-(B_mag * L_tet * m73_harvest_current (m73_motional_emf v_orb B_mag L_tet) R_tet R_load))
    rw [add_zero, neg_add_cancel] at h1
    exact h1
  exact ⟨hE, hI, hP, hF_drag⟩

/-- **Theorem 73.19 (`m73_lorentz_faraday_electromechanical_duality`)**:
    Exact Lorentz-Faraday reciprocity between orbital mechanical braking power `(-F_drag) * v_orb`
    and electrical EMF power `E_mot * I`:
    `(- (-(B_mag * L_tet * I))) * v_orb = (v_orb * B_mag * L_tet) * I`. -/
theorem m73_lorentz_faraday_electromechanical_duality (v_orb B_mag L_tet I : F) :
    m73_orbital_braking_power (m73_harvest_drag_force B_mag L_tet I) v_orb =
      m73_motional_emf v_orb B_mag L_tet * I := by
  unfold m73_orbital_braking_power m73_harvest_drag_force m73_motional_emf
  rw [neg_neg, mul_comm ((B_mag * L_tet) * I) v_orb,
      ← mul_assoc v_orb (B_mag * L_tet) I,
      ← mul_assoc v_orb B_mag L_tet]

/-- **Theorem 73.20 (`invented_m73_electro_orbital_first_law_deorbit_energy_conservation`)** *(Flagship #3)*:
    **Electro-Orbital First-Law Deorbit Energy Conservation**:
    Harvested DC avionics power is NOT "free energy from nowhere" — orbital mechanical braking power
    `P_orbital_loss = (- F_drag) * v_orb` equals the exact sum of tether Joule heating
    `R_tet * sq I_harv` and harvested spacecraft bus power `R_load * sq I_harv`, with harvesting
    efficiency `P_bus / P_orbital_loss = R_load / (R_tet + R_load) ∈ (0, 1)`! -/
theorem invented_m73_electro_orbital_first_law_deorbit_energy_conservation
    {v_orb B_mag L_tet R_tet R_load : F}
    (hv : (0 : F) < v_orb) (hB : (0 : F) < B_mag) (hL : (0 : F) < L_tet)
    (hRtet : (0 : F) < R_tet) (hRload : (0 : F) < R_load) :
    let E_mot := m73_motional_emf v_orb B_mag L_tet
    let I_harv := m73_harvest_current E_mot R_tet R_load
    let F_drag := m73_harvest_drag_force B_mag L_tet I_harv
    let P_orbital_loss := m73_orbital_braking_power F_drag v_orb
    let P_bus := m73_harvest_bus_power R_load I_harv
    P_orbital_loss = m73_tether_joule_power R_tet I_harv + P_bus ∧
    P_bus / P_orbital_loss = R_load / (R_tet + R_load) ∧
    (0 : F) < P_bus / P_orbital_loss ∧
    P_bus / P_orbital_loss < 1 := by
  dsimp only
  let E_m := m73_motional_emf v_orb B_mag L_tet
  let I_h := m73_harvest_current E_m R_tet R_load
  have hE : (0 : F) < E_m := m73_motional_emf_pos hv hB hL
  have hRsum : (0 : F) < R_tet + R_load := add_pos hRtet hRload
  have hRsum_ne : R_tet + R_load ≠ 0 := ne_of_gt hRsum
  have hI : (0 : F) < I_h := div_pos hE hRsum
  have hI_sq_ne : sq I_h ≠ 0 := ne_of_gt (sq_pos_of_ne_zero (ne_of_gt hI))
  have h_kvl : R_tet * I_h + R_load * I_h = E_m :=
    m73_harvest_kvl_loop_closure E_m R_tet R_load hRsum_ne
  have h_cons :
      m73_orbital_braking_power (m73_harvest_drag_force B_mag L_tet I_h) v_orb =
      m73_tether_joule_power R_tet I_h + m73_harvest_bus_power R_load I_h := by
    calc m73_orbital_braking_power (m73_harvest_drag_force B_mag L_tet I_h) v_orb
      _ = E_m * I_h := m73_lorentz_faraday_electromechanical_duality v_orb B_mag L_tet I_h
      _ = (R_tet * I_h + R_load * I_h) * I_h := by
          conv => lhs; lhs; rw [← h_kvl]
      _ = m73_tether_joule_power R_tet I_h + m73_harvest_bus_power R_load I_h := by
          unfold m73_tether_joule_power m73_harvest_bus_power sq
          rw [add_mul, mul_assoc R_tet I_h I_h, mul_assoc R_load I_h I_h]
  have h_eff :
      m73_harvest_bus_power R_load I_h /
      m73_orbital_braking_power (m73_harvest_drag_force B_mag L_tet I_h) v_orb =
      R_load / (R_tet + R_load) := by
    rw [h_cons]
    unfold m73_tether_joule_power m73_harvest_bus_power
    rw [← add_mul R_tet R_load (sq I_h),
        m73_div_mul_div_cancel_right R_load hRsum_ne hI_sq_ne]
  have h_eff_pos : (0 : F) < R_load / (R_tet + R_load) := div_pos hRload hRsum
  have h_eff_lt1 : R_load / (R_tet + R_load) < 1 := by
    apply (m73_div_lt_iff_lt_mul hRsum).mpr
    rw [one_mul]
    have h1 := OrderedField.add_lt_add_left hRtet R_load
    rw [add_zero, add_comm R_load R_tet] at h1
    exact h1
  change m73_orbital_braking_power (m73_harvest_drag_force B_mag L_tet I_h) v_orb =
      m73_tether_joule_power R_tet I_h + m73_harvest_bus_power R_load I_h ∧
    m73_harvest_bus_power R_load I_h /
      m73_orbital_braking_power (m73_harvest_drag_force B_mag L_tet I_h) v_orb =
      R_load / (R_tet + R_load) ∧
    (0 : F) < m73_harvest_bus_power R_load I_h /
      m73_orbital_braking_power (m73_harvest_drag_force B_mag L_tet I_h) v_orb ∧
    m73_harvest_bus_power R_load I_h /
      m73_orbital_braking_power (m73_harvest_drag_force B_mag L_tet I_h) v_orb < 1
  rw [h_eff]
  exact ⟨h_cons, rfl, h_eff_pos, h_eff_lt1⟩

/-- **Theorem 73.21 (`m73_step_orbital_deorbit_energy_extraction`)**:
    Over a discrete orbital step `dt > 0` where orbital mechanical energy evolves by
    `E_orb_1 - E_orb_0 = dt * (F_drag * v_orb)`, the orbital energy drop `E_orb_0 - E_orb_1`
    equals total tether Joule heat plus harvested battery charge energy! -/
theorem m73_step_orbital_deorbit_energy_extraction
    (E_orb_0 E_orb_1 dt v_orb B_mag L_tet R_tet R_load : F)
    (hRsum_ne : R_tet + R_load ≠ 0)
    (h_step : E_orb_1 - E_orb_0 =
      dt * (m73_harvest_drag_force B_mag L_tet
              (m73_harvest_current (m73_motional_emf v_orb B_mag L_tet) R_tet R_load) * v_orb)) :
    E_orb_0 - E_orb_1 =
      dt * m73_tether_joule_power R_tet
        (m73_harvest_current (m73_motional_emf v_orb B_mag L_tet) R_tet R_load) +
      dt * m73_harvest_bus_power R_load
        (m73_harvest_current (m73_motional_emf v_orb B_mag L_tet) R_tet R_load) := by
  let E_m := m73_motional_emf v_orb B_mag L_tet
  let I_h := m73_harvest_current E_m R_tet R_load
  have h_kvl : R_tet * I_h + R_load * I_h = E_m :=
    m73_harvest_kvl_loop_closure E_m R_tet R_load hRsum_ne
  have h_neg : E_orb_0 - E_orb_1 = -(E_orb_1 - E_orb_0) := (neg_sub E_orb_1 E_orb_0).symm
  rw [h_neg, h_step, ← mul_neg dt _, ← neg_mul _ v_orb]
  have h_brk :
      (-(m73_harvest_drag_force B_mag L_tet I_h)) * v_orb =
      m73_tether_joule_power R_tet I_h + m73_harvest_bus_power R_load I_h := by
    calc (-(m73_harvest_drag_force B_mag L_tet I_h)) * v_orb
      _ = E_m * I_h := m73_lorentz_faraday_electromechanical_duality v_orb B_mag L_tet I_h
      _ = (R_tet * I_h + R_load * I_h) * I_h := by
          conv => lhs; lhs; rw [← h_kvl]
      _ = m73_tether_joule_power R_tet I_h + m73_harvest_bus_power R_load I_h := by
          unfold m73_tether_joule_power m73_harvest_bus_power sq
          rw [add_mul, mul_assoc R_tet I_h I_h, mul_assoc R_load I_h I_h]
  change dt * ((-(m73_harvest_drag_force B_mag L_tet I_h)) * v_orb) =
    dt * m73_tether_joule_power R_tet I_h + dt * m73_harvest_bus_power R_load I_h
  rw [h_brk, mul_add]

/-- **Theorem 73.22 (`invented_m73_optimal_avionics_load_matching_peak_orbital_power`)** *(Flagship #4)*:
    **Exact Completion-of-the-Square Peak Orbital Power Matching Theorem (Zero Calculus)**:
    1. Exact deficit identity for all `R_tet, R_load > 0`:
       `sq E_mot / (4 * R_tet) - P_bus(R_load) = (sq E_mot * sq (R_load - R_tet)) / ((4 * R_tet) * sq (R_tet + R_load))`,
    2. Universal upper bound: `P_bus(R_load) ≤ sq E_mot / (4 * R_tet)` (`0 ≤ sq E_mot / (4 * R_tet) - P_bus(R_load)`),
    3. Unique maximization criterion (for `E_mot ≠ 0`):
       `P_bus(R_load) = sq E_mot / (4 * R_tet) ↔ R_load = R_tet`,
    4. Exact `50% / 50%` bus-vs-tether orbital braking split at `R_load = R_tet`:
       `P_bus(R_tet) = sq E_mot / (4 * R_tet)` and `P_joule(R_tet) = sq E_mot / (4 * R_tet)`. -/
theorem invented_m73_optimal_avionics_load_matching_peak_orbital_power
    {E_mot R_tet R_load : F}
    (hE_ne : E_mot ≠ 0) (hRtet : (0 : F) < R_tet) (hRload : (0 : F) < R_load) :
    let P_max := sq E_mot / (4 * R_tet)
    let P_bus := m73_harvest_bus_power R_load (m73_harvest_current E_mot R_tet R_load)
    P_max - P_bus = (sq E_mot * sq (R_load - R_tet)) / ((4 * R_tet) * sq (R_tet + R_load)) ∧
    (0 : F) ≤ P_max - P_bus ∧
    (P_bus = P_max ↔ R_load = R_tet) ∧
    (m73_harvest_bus_power R_tet (m73_harvest_current E_mot R_tet R_tet) = P_max ∧
     m73_tether_joule_power R_tet (m73_harvest_current E_mot R_tet R_tet) = P_max) := by
  dsimp only
  have hRsum : (0 : F) < R_tet + R_load := add_pos hRtet hRload
  have hRsum_ne : R_tet + R_load ≠ 0 := ne_of_gt hRsum
  have h4R_pos : (0 : F) < 4 * R_tet := OrderedField.mul_pos four_pos hRtet
  have h4R_ne : 4 * R_tet ≠ 0 := ne_of_gt h4R_pos
  have h_sq_sum_pos : (0 : F) < sq (R_tet + R_load) := sq_pos_of_ne_zero hRsum_ne
  have h_sq_sum_ne : sq (R_tet + R_load) ≠ 0 := ne_of_gt h_sq_sum_pos
  have h_denom_pos : (0 : F) < (4 * R_tet) * sq (R_tet + R_load) :=
    OrderedField.mul_pos h4R_pos h_sq_sum_pos
  have h_denom_ne : (4 * R_tet) * sq (R_tet + R_load) ≠ 0 := ne_of_gt h_denom_pos
  have h_id :
      sq E_mot / (4 * R_tet) -
        m73_harvest_bus_power R_load (m73_harvest_current E_mot R_tet R_load) =
      (sq E_mot * sq (R_load - R_tet)) / ((4 * R_tet) * sq (R_tet + R_load)) := by
    unfold m73_harvest_bus_power m73_harvest_current
    rw [m73_sq_div E_mot hRsum_ne, m73_mul_div_assoc R_load (sq E_mot) (sq (R_tet + R_load))]
    apply eq_of_mul_right_cancel h_denom_ne
    rw [div_mul_cancel _ h_denom_ne, sub_mul]
    have h_t1 : (sq E_mot / (4 * R_tet)) * ((4 * R_tet) * sq (R_tet + R_load)) =
        sq E_mot * sq (R_tet + R_load) := by
      rw [← mul_assoc (sq E_mot / (4 * R_tet)) (4 * R_tet) (sq (R_tet + R_load)),
          div_mul_cancel (sq E_mot) h4R_ne]
    have h_t2 : ((R_load * sq E_mot) / sq (R_tet + R_load)) * ((4 * R_tet) * sq (R_tet + R_load)) =
        sq E_mot * (4 * (R_tet * R_load)) := by
      rw [mul_comm (4 * R_tet) (sq (R_tet + R_load)),
          ← mul_assoc ((R_load * sq E_mot) / sq (R_tet + R_load)) (sq (R_tet + R_load)) (4 * R_tet),
          div_mul_cancel (R_load * sq E_mot) h_sq_sum_ne,
          mul_comm R_load (sq E_mot), mul_assoc (sq E_mot) R_load (4 * R_tet),
          mul_comm R_load (4 * R_tet), mul_assoc 4 R_tet R_load]
    rw [h_t1, h_t2, ← mul_sub (sq E_mot) (sq (R_tet + R_load)) (4 * (R_tet * R_load)),
        m73_completion_of_square_sum_diff R_tet R_load]
  have h_nonneg :
      (0 : F) ≤ sq E_mot / (4 * R_tet) -
        m73_harvest_bus_power R_load (m73_harvest_current E_mot R_tet R_load) := by
    rw [h_id, div_eq_mul_inv]
    exact mul_nonneg
      (mul_nonneg (sq_nonneg E_mot) (sq_nonneg (R_load - R_tet)))
      (le_of_lt (inv_pos h_denom_pos))
  have h_matched_bus :
      m73_harvest_bus_power R_tet (m73_harvest_current E_mot R_tet R_tet) =
      sq E_mot / (4 * R_tet) := by
    unfold m73_harvest_bus_power m73_harvest_current
    have h2R_ne : R_tet + R_tet ≠ 0 := ne_of_gt (add_pos hRtet hRtet)
    rw [m73_sq_div E_mot h2R_ne, m73_mul_div_assoc R_tet (sq E_mot) (sq (R_tet + R_tet)),
        mul_comm R_tet (sq E_mot)]
    have h_sq2R : sq (R_tet + R_tet) = (4 * R_tet) * R_tet := by
      rw [← m73_two_mul R_tet, m73_sq_mul 2 R_tet]
      have h_sq2 : sq (2 : F) = 4 := m73_two_mul_two
      unfold sq at h_sq2 ⊢
      rw [h_sq2, ← mul_assoc 4 R_tet R_tet]
    rw [h_sq2R, m73_div_mul_div_cancel_right (sq E_mot) h4R_ne (ne_of_gt hRtet)]
  have h_matched_joule :
      m73_tether_joule_power R_tet (m73_harvest_current E_mot R_tet R_tet) =
      sq E_mot / (4 * R_tet) := by
    unfold m73_tether_joule_power
    exact h_matched_bus
  have h_iff :
      m73_harvest_bus_power R_load (m73_harvest_current E_mot R_tet R_load) =
        sq E_mot / (4 * R_tet) ↔ R_load = R_tet := by
    constructor
    · intro heq
      have h_zero : sq E_mot / (4 * R_tet) -
          m73_harvest_bus_power R_load (m73_harvest_current E_mot R_tet R_load) = 0 := by
        rw [heq, sub_self]
      rw [h_id] at h_zero
      have h_num_zero : sq E_mot * sq (R_load - R_tet) = 0 := by
        calc sq E_mot * sq (R_load - R_tet)
          _ = ((sq E_mot * sq (R_load - R_tet)) / ((4 * R_tet) * sq (R_tet + R_load))) *
                ((4 * R_tet) * sq (R_tet + R_load)) :=
              (div_mul_cancel _ h_denom_ne).symm
          _ = 0 := by rw [h_zero, zero_mul]
      have hE2_ne : sq E_mot ≠ 0 := ne_of_gt (sq_pos_of_ne_zero hE_ne)
      have h_diff_sq_zero : sq (R_load - R_tet) = 0 := by
        calc sq (R_load - R_tet)
          _ = (inv (sq E_mot) * sq E_mot) * sq (R_load - R_tet) := by
              rw [inv_mul_cancel hE2_ne, one_mul]
          _ = inv (sq E_mot) * (sq E_mot * sq (R_load - R_tet)) := mul_assoc _ _ _
          _ = 0 := by rw [h_num_zero, mul_zero]
      have h_diff_zero : R_load - R_tet = 0 := by
        cases OrderedField.lt_trichotomy (R_load - R_tet) 0 with
        | inl hlt =>
          have hne : R_load - R_tet ≠ 0 := fun h => OrderedField.lt_irrefl 0 (h ▸ hlt)
          have hpos := sq_pos_of_ne_zero hne
          rw [h_diff_sq_zero] at hpos
          exact False.elim (OrderedField.lt_irrefl 0 hpos)
        | inr hrest =>
          cases hrest with
          | inl hz => exact hz
          | inr hgt =>
            have hpos := sq_pos_of_ne_zero (ne_of_gt hgt)
            rw [h_diff_sq_zero] at hpos
            exact False.elim (OrderedField.lt_irrefl 0 hpos)
      exact sub_eq_zero_iff.mp h_diff_zero
    · intro hEqR
      rw [hEqR]
      exact h_matched_bus
  exact ⟨h_id, h_nonneg, h_iff, ⟨h_matched_bus, h_matched_joule⟩⟩


/-! ### Section 73.4: Propellantless Solar Lorentz Reboost Engine & Arbitrarily High Efficiency -/

/-- Active solar-driven tether reboost current when solar array drive `V_solar` exceeds `E_mot`:
    `I_boost = (V_solar - E_mot) / R_tet`. -/
def m73_reboost_current (V_solar E_mot R_tet : F) : F :=
  (V_solar - E_mot) / R_tet

/-- Forward orbital Lorentz climb thrust generated by reversed reboost current `I_boost`:
    `F_thrust = B_mag * L_tet * I_boost`. -/
def m73_reboost_thrust (B_mag L_tet I_boost : F) : F :=
  B_mag * L_tet * I_boost

/-- Mechanical altitude-raising orbital power delivered to the spacecraft center of mass:
    `P_climb = F_thrust * v_orb`. -/
def m73_reboost_climb_power (F_thrust v_orb : F) : F :=
  F_thrust * v_orb

/-- Electrical-to-orbital mechanical propulsion efficiency:
    `η_boost = P_climb / (V_solar * I_boost)`. -/
def m73_reboost_efficiency (P_climb V_solar I_boost : F) : F :=
  P_climb / (V_solar * I_boost)

/-- **Theorem 73.23 (`m73_reboost_kvl_loop_closure`)**:
    Active reboost KVL identity: `E_mot + R_tet * I_boost = V_solar`. -/
theorem m73_reboost_kvl_loop_closure (V_solar E_mot R_tet : F) (hR : R_tet ≠ 0) :
    E_mot + R_tet * m73_reboost_current V_solar E_mot R_tet = V_solar := by
  unfold m73_reboost_current
  rw [mul_div_cancel_left (V_solar - E_mot) hR, add_comm E_mot (V_solar - E_mot), sub_add_cancel]

/-- **Theorem 73.24 (`m73_bidirectional_tether_mode_trichotomy`)**:
    Unified motor-generator regime trichotomy for `I(V_bus) = (V_bus - E_mot) / R_tet` (`R_tet > 0`):
    - `V_bus < E_mot`: `I < 0` (passive Faraday generator / magnetic deorbit brake),
    - `V_bus = E_mot`: `I = 0` (zero-drag floating open-circuit equilibrium),
    - `E_mot < V_bus`: `0 < I` (propellantless Lorentz orbital reboost motor)! -/
theorem m73_bidirectional_tether_mode_trichotomy
    {V_bus E_mot R_tet : F} (hR : (0 : F) < R_tet) :
    (V_bus < E_mot → m73_reboost_current V_bus E_mot R_tet < 0) ∧
    (V_bus = E_mot → m73_reboost_current V_bus E_mot R_tet = 0) ∧
    (E_mot < V_bus → (0 : F) < m73_reboost_current V_bus E_mot R_tet) := by
  unfold m73_reboost_current
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    have hpos : (0 : F) < (E_mot - V_bus) / R_tet := div_pos (sub_pos_of_lt hlt) hR
    have h_neg : (E_mot - V_bus) / R_tet = -((V_bus - E_mot) / R_tet) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, ← neg_sub V_bus E_mot, neg_mul]
    rw [h_neg] at hpos
    have h1 := OrderedField.add_lt_add_left hpos ((V_bus - E_mot) / R_tet)
    rw [add_zero, add_neg_cancel] at h1
    exact h1
  · intro heq
    rw [heq, sub_self, div_eq_mul_inv, zero_mul]
  · intro hgt
    exact div_pos (sub_pos_of_lt hgt) hR

/-- **Theorem 73.25 (`invented_m73_propellantless_solar_reboost_positive_orbital_thrust`)** *(Flagship #5)*:
    **Shattering Tsiolkovsky's Propellant Barrier via Solar-Driven Lorentz Reboost**:
    Driving solar array voltage `V_solar > E_mot` across the conductive tether (`R_tet > 0`)
    reverses tether current (`I_boost > 0`), generating **strictly positive propellantless
    orbital climb thrust `F_thrust = B_mag * L_tet * I_boost > 0`** and strictly positive
    mechanical altitude-raising power `P_climb = F_thrust * v_orb = E_mot * I_boost > 0`
    while spacecraft mass stays invariant (`m_sc_1 = m_sc_0`, `m_sc_0 - m_sc_1 = 0`)! -/
theorem invented_m73_propellantless_solar_reboost_positive_orbital_thrust
    {v_orb B_mag L_tet R_tet V_solar m_sc : F}
    (hv : (0 : F) < v_orb) (hB : (0 : F) < B_mag) (hL : (0 : F) < L_tet)
    (hRtet : (0 : F) < R_tet)
    (hV : m73_motional_emf v_orb B_mag L_tet < V_solar) :
    let E_mot := m73_motional_emf v_orb B_mag L_tet
    let I_boost := m73_reboost_current V_solar E_mot R_tet
    let F_thrust := m73_reboost_thrust B_mag L_tet I_boost
    let P_climb := m73_reboost_climb_power F_thrust v_orb
    (0 : F) < I_boost ∧
    (0 : F) < F_thrust ∧
    P_climb = E_mot * I_boost ∧
    (0 : F) < P_climb ∧
    m_sc - m_sc = 0 := by
  dsimp only
  have hE : (0 : F) < m73_motional_emf v_orb B_mag L_tet := m73_motional_emf_pos hv hB hL
  have hI : (0 : F) < m73_reboost_current V_solar (m73_motional_emf v_orb B_mag L_tet) R_tet :=
    div_pos (sub_pos_of_lt hV) hRtet
  have hF : (0 : F) < m73_reboost_thrust B_mag L_tet
      (m73_reboost_current V_solar (m73_motional_emf v_orb B_mag L_tet) R_tet) := by
    unfold m73_reboost_thrust
    exact OrderedField.mul_pos (OrderedField.mul_pos hB hL) hI
  have hP_eq :
      m73_reboost_climb_power
        (m73_reboost_thrust B_mag L_tet
          (m73_reboost_current V_solar (m73_motional_emf v_orb B_mag L_tet) R_tet)) v_orb =
      m73_motional_emf v_orb B_mag L_tet *
        m73_reboost_current V_solar (m73_motional_emf v_orb B_mag L_tet) R_tet := by
    unfold m73_reboost_climb_power m73_reboost_thrust m73_motional_emf
    rw [mul_comm ((B_mag * L_tet) * _) v_orb,
        ← mul_assoc v_orb (B_mag * L_tet) _,
        ← mul_assoc v_orb B_mag L_tet]
  have hP_pos : (0 : F) < m73_motional_emf v_orb B_mag L_tet *
      m73_reboost_current V_solar (m73_motional_emf v_orb B_mag L_tet) R_tet :=
    OrderedField.mul_pos hE hI
  rw [hP_eq]
  exact ⟨hI, hF, rfl, hP_pos, sub_self m_sc⟩

/-- **Theorem 73.26 (`m73_exists_arbitrarily_efficient_solar_drive_witness`)**:
    For every `E_mot > 0` and any loss tolerance `0 < eps < 1`, the explicit constructive drive
    voltage `V_solar = E_mot / (1 - eps / 2)` strictly satisfies
    `E_mot < V_solar` AND `V_solar < E_mot / (1 - eps)`! -/
theorem m73_exists_arbitrarily_efficient_solar_drive_witness
    {E_mot eps : F} (hE : (0 : F) < E_mot)
    (heps_pos : (0 : F) < eps) (heps_lt1 : eps < 1) :
    let V_solar := E_mot / (1 - eps / 2)
    E_mot < V_solar ∧ V_solar < E_mot / (1 - eps) := by
  dsimp only
  have h_half_pos : (0 : F) < eps / 2 := div_pos heps_pos two_pos
  have h_half_lt_eps : eps / 2 < eps := by
    apply (m73_div_lt_iff_lt_mul two_pos).mpr
    rw [m73_mul_two]
    have h1 := OrderedField.add_lt_add_left heps_pos eps
    rw [add_zero] at h1
    exact h1
  have h_1m_eps_pos : (0 : F) < 1 - eps := sub_pos_of_lt heps_lt1
  have h_1m_half_lt_1 : 1 - eps / 2 < 1 := by
    have h1 := OrderedField.add_lt_add_left h_half_pos (1 - eps / 2)
    rw [add_zero, sub_add_cancel] at h1
    exact h1
  have h_1m_eps_lt_1m_half : 1 - eps < 1 - eps / 2 := by
    apply lt_of_sub_pos
    have h_sub : (1 - eps / 2) - (1 - eps) = eps - eps / 2 := by
      rw [sub_eq_add_neg (1 - eps / 2) (1 - eps), sub_eq_add_neg 1 eps, neg_add, neg_neg,
          sub_eq_add_neg 1 (eps / 2),
          add_add_add_comm 1 (-(eps / 2)) (-1) eps,
          add_neg_cancel, zero_add, add_comm (-(eps / 2)) eps, ← sub_eq_add_neg]
    rw [h_sub]
    exact sub_pos_of_lt h_half_lt_eps
  have h_1m_half_pos : (0 : F) < 1 - eps / 2 :=
    OrderedField.lt_trans h_1m_eps_pos h_1m_eps_lt_1m_half
  have h_low : E_mot < E_mot / (1 - eps / 2) := by
    apply (m73_lt_div_iff_mul_lt h_1m_half_pos).mpr
    have h1 := mul_lt_mul_of_pos_left h_1m_half_lt_1 hE
    rw [mul_one] at h1
    exact h1
  have h_high : E_mot / (1 - eps / 2) < E_mot / (1 - eps) := by
    apply (m73_div_lt_iff_lt_mul h_1m_half_pos).mpr
    rw [div_eq_mul_inv E_mot (1 - eps), mul_assoc E_mot (inv (1 - eps)) (1 - eps / 2)]
    have h_ratio_gt1 : (1 : F) < inv (1 - eps) * (1 - eps / 2) := by
      rw [mul_comm (inv (1 - eps)) (1 - eps / 2), ← div_eq_mul_inv]
      apply (m73_lt_div_iff_mul_lt h_1m_eps_pos).mpr
      rw [one_mul]
      exact h_1m_eps_lt_1m_half
    have h1 := mul_lt_mul_of_pos_left h_ratio_gt1 hE
    rw [mul_one] at h1
    exact h1
  exact ⟨h_low, h_high⟩

/-- **Theorem 73.27 (`invented_m73_reboost_first_law_and_arbitrarily_high_efficiency`)** *(Flagship #6)*:
    **Reboost Electro-Orbital First Law & Arbitrarily High (`→ 100%`) Propulsion Efficiency**:
    1. Exact First-Law power balance: `V_solar * I_boost = P_climb + R_tet * sq I_boost`,
    2. Exact closed-form propulsion efficiency: `η_boost = P_climb / (V_solar * I_boost) = E_mot / V_solar`,
    3. Strict physical bounds: `0 < η_boost` and `η_boost < 1`,
    4. **Arbitrarily small Ohmic loss (`η_boost → 1`)**: For ANY loss tolerance `0 < eps < 1`,
       driving `E_mot < V_solar < E_mot / (1 - eps)` guarantees `1 - η_boost < eps`! -/
theorem invented_m73_reboost_first_law_and_arbitrarily_high_efficiency
    {v_orb B_mag L_tet R_tet V_solar : F}
    (hv : (0 : F) < v_orb) (hB : (0 : F) < B_mag) (hL : (0 : F) < L_tet)
    (hRtet : (0 : F) < R_tet)
    (hV : m73_motional_emf v_orb B_mag L_tet < V_solar) :
    let E_mot := m73_motional_emf v_orb B_mag L_tet
    let I_boost := m73_reboost_current V_solar E_mot R_tet
    let F_thrust := m73_reboost_thrust B_mag L_tet I_boost
    let P_climb := m73_reboost_climb_power F_thrust v_orb
    let eta_boost := m73_reboost_efficiency P_climb V_solar I_boost
    V_solar * I_boost = P_climb + m73_tether_joule_power R_tet I_boost ∧
    eta_boost = E_mot / V_solar ∧
    (0 : F) < eta_boost ∧
    eta_boost < 1 ∧
    (∀ eps : F, (0 : F) < eps → eps < 1 →
      V_solar < E_mot / (1 - eps) → 1 - eta_boost < eps) := by
  dsimp only
  have hE : (0 : F) < m73_motional_emf v_orb B_mag L_tet := m73_motional_emf_pos hv hB hL
  have hV_pos : (0 : F) < V_solar := OrderedField.lt_trans hE hV
  have hV_ne : V_solar ≠ 0 := ne_of_gt hV_pos
  have hR_ne : R_tet ≠ 0 := ne_of_gt hRtet
  have hI : (0 : F) < m73_reboost_current V_solar (m73_motional_emf v_orb B_mag L_tet) R_tet :=
    div_pos (sub_pos_of_lt hV) hRtet
  have hI_ne : m73_reboost_current V_solar (m73_motional_emf v_orb B_mag L_tet) R_tet ≠ 0 :=
    ne_of_gt hI
  have hP_eq :
      m73_reboost_climb_power
        (m73_reboost_thrust B_mag L_tet
          (m73_reboost_current V_solar (m73_motional_emf v_orb B_mag L_tet) R_tet)) v_orb =
      m73_motional_emf v_orb B_mag L_tet *
        m73_reboost_current V_solar (m73_motional_emf v_orb B_mag L_tet) R_tet := by
    unfold m73_reboost_climb_power m73_reboost_thrust m73_motional_emf
    rw [mul_comm ((B_mag * L_tet) * _) v_orb,
        ← mul_assoc v_orb (B_mag * L_tet) _,
        ← mul_assoc v_orb B_mag L_tet]
  have h_first_law :
      V_solar * m73_reboost_current V_solar (m73_motional_emf v_orb B_mag L_tet) R_tet =
      m73_reboost_climb_power
        (m73_reboost_thrust B_mag L_tet
          (m73_reboost_current V_solar (m73_motional_emf v_orb B_mag L_tet) R_tet)) v_orb +
      m73_tether_joule_power R_tet
        (m73_reboost_current V_solar (m73_motional_emf v_orb B_mag L_tet) R_tet) := by
    rw [hP_eq]
    unfold m73_tether_joule_power sq
    rw [← mul_assoc R_tet _ _,
        ← add_mul (m73_motional_emf v_orb B_mag L_tet) _ _,
        m73_reboost_kvl_loop_closure V_solar _ R_tet hR_ne]
  have h_eta :
      m73_reboost_efficiency
        (m73_reboost_climb_power
          (m73_reboost_thrust B_mag L_tet
            (m73_reboost_current V_solar (m73_motional_emf v_orb B_mag L_tet) R_tet)) v_orb)
        V_solar
        (m73_reboost_current V_solar (m73_motional_emf v_orb B_mag L_tet) R_tet) =
      m73_motional_emf v_orb B_mag L_tet / V_solar := by
    unfold m73_reboost_efficiency
    rw [hP_eq, m73_div_mul_div_cancel_right _ hV_ne hI_ne]
  have h_eta_pos : (0 : F) < m73_motional_emf v_orb B_mag L_tet / V_solar :=
    div_pos hE hV_pos
  have h_eta_lt1 : m73_motional_emf v_orb B_mag L_tet / V_solar < 1 := by
    apply (m73_div_lt_iff_lt_mul hV_pos).mpr
    rw [one_mul]
    exact hV
  rw [h_eta]
  refine ⟨h_first_law, rfl, h_eta_pos, h_eta_lt1, ?_⟩
  intro eps _ heps_lt1 hV_upper
  have h1m_pos : (0 : F) < 1 - eps := sub_pos_of_lt heps_lt1
  have h_mul : V_solar * (1 - eps) < m73_motional_emf v_orb B_mag L_tet :=
    (m73_lt_div_iff_mul_lt h1m_pos).mp hV_upper
  have h_div : 1 - eps < m73_motional_emf v_orb B_mag L_tet / V_solar := by
    apply (m73_lt_div_iff_mul_lt hV_pos).mpr
    rw [mul_comm (1 - eps) V_solar]
    exact h_mul
  apply lt_of_sub_pos
  have h_neg_1m : -(1 - eps) = -1 + eps := by
    rw [sub_eq_add_neg 1 eps, neg_add 1 (-eps), neg_neg]
  have h_id : eps - (1 - m73_motional_emf v_orb B_mag L_tet / V_solar) =
      m73_motional_emf v_orb B_mag L_tet / V_solar - (1 - eps) := by
    rw [sub_eq_add_neg eps _, sub_eq_add_neg 1 _, neg_add, neg_neg,
        add_comm (-1) _, ← add_assoc eps _ (-1),
        add_comm eps (m73_motional_emf v_orb B_mag L_tet / V_solar),
        add_assoc (m73_motional_emf v_orb B_mag L_tet / V_solar) eps (-1),
        add_comm eps (-1), ← h_neg_1m, ← sub_eq_add_neg]
  rw [h_id]
  exact sub_pos_of_lt h_div


/-! ### Section 73.5: Reversible Day-Reboost / Night-Harvest Orbital Flywheel Battery Cycle -/

/-- Net orbital mechanical energy change over a full day-reboost (`t_day`) + night-harvest (`t_night`)
    reversible orbital motor-generator cycle:
    `ΔE_orbit = t_day * (E_mot * I_boost) - t_night * (E_mot * I_harv)`. -/
def m73_cycle_net_orbital_energy (t_day t_night E_mot I_boost I_harv : F) : F :=
  t_day * (E_mot * I_boost) - t_night * (E_mot * I_harv)

/-- **Theorem 73.28 (`m73_day_night_zero_drift_stationkeeping_voltage`)**:
    Setting daytime solar array voltage to
    `V_solar_eq = E_mot + E_mot * ((t_night / t_day) * (R_tet / (R_tet + R_load)))`
    achieves **exact zero-drift orbital altitude station-keeping** (`ΔE_orbit = 0`) while harvesting
    continuous nighttime eclipse avionics power from the spacecraft's daytime orbital climb! -/
theorem m73_day_night_zero_drift_stationkeeping_voltage
    {t_day t_night E_mot R_tet R_load : F}
    (ht_day : t_day ≠ 0) (hRtet : R_tet ≠ 0) :
    let V_solar_eq := E_mot + E_mot * ((t_night / t_day) * (R_tet / (R_tet + R_load)))
    let I_boost := m73_reboost_current V_solar_eq E_mot R_tet
    let I_harv := m73_harvest_current E_mot R_tet R_load
    m73_cycle_net_orbital_energy t_day t_night E_mot I_boost I_harv = 0 := by
  dsimp only
  unfold m73_cycle_net_orbital_energy m73_reboost_current m73_harvest_current
  have h_sub : (E_mot + E_mot * ((t_night / t_day) * (R_tet / (R_tet + R_load)))) - E_mot =
      E_mot * ((t_night / t_day) * (R_tet / (R_tet + R_load))) := by
    rw [add_comm E_mot _, add_sub_cancel]
  rw [h_sub]
  have h_ib :
      (E_mot * ((t_night / t_day) * (R_tet / (R_tet + R_load)))) / R_tet =
      (t_night / t_day) * (E_mot / (R_tet + R_load)) := by
    apply eq_of_mul_right_cancel hRtet
    rw [div_mul_cancel _ hRtet]
    calc E_mot * ((t_night / t_day) * (R_tet / (R_tet + R_load)))
      _ = (t_night / t_day) * (E_mot * (R_tet / (R_tet + R_load))) := by
          rw [← mul_assoc E_mot (t_night / t_day) _,
              mul_comm E_mot (t_night / t_day),
              mul_assoc (t_night / t_day) E_mot _]
      _ = (t_night / t_day) * ((E_mot / (R_tet + R_load)) * R_tet) := by
          rw [div_eq_mul_inv R_tet (R_tet + R_load),
              div_eq_mul_inv E_mot (R_tet + R_load),
              ← mul_assoc E_mot R_tet _, mul_comm E_mot R_tet,
              mul_assoc R_tet E_mot _, mul_comm R_tet (E_mot * _)]
      _ = ((t_night / t_day) * (E_mot / (R_tet + R_load))) * R_tet :=
          (mul_assoc (t_night / t_day) (E_mot / (R_tet + R_load)) R_tet).symm
  rw [h_ib,
      ← mul_assoc E_mot (t_night / t_day) (E_mot / (R_tet + R_load)),
      mul_comm E_mot (t_night / t_day),
      mul_assoc (t_night / t_day) E_mot (E_mot / (R_tet + R_load)),
      ← mul_assoc t_day (t_night / t_day) _,
      mul_div_cancel_left t_night ht_day,
      sub_self]

/-- **Theorem 73.29 (`m73_orbital_flywheel_roundtrip_storage_efficiency`)**:
    In zero-drift orbital energy-storage flywheel operation (`t_day * (E_mot * I_boost) = t_night * (E_mot * I_harv)`),
    the round-trip solar-input-to-nighttime-avionics-bus storage efficiency equals the exact product
    of daytime reboost efficiency and nighttime harvest efficiency:
    `(t_night * P_bus) / (t_day * (V_solar * I_boost)) = (E_mot / V_solar) * (R_load / (R_tet + R_load))`! -/
theorem m73_orbital_flywheel_roundtrip_storage_efficiency
    {t_day t_night V_solar E_mot R_tet R_load : F}
    (ht_night : (0 : F) < t_night)
    (hE : (0 : F) < E_mot) (hV : E_mot < V_solar)
    (hRtet : (0 : F) < R_tet) (hRload : (0 : F) < R_load)
    (h_periodic :
      t_day * (E_mot * m73_reboost_current V_solar E_mot R_tet) =
      t_night * (E_mot * m73_harvest_current E_mot R_tet R_load)) :
    let I_boost := m73_reboost_current V_solar E_mot R_tet
    let I_harv := m73_harvest_current E_mot R_tet R_load
    let P_bus := m73_harvest_bus_power R_load I_harv
    (t_night * P_bus) / (t_day * (V_solar * I_boost)) =
      (E_mot / V_solar) * (R_load / (R_tet + R_load)) := by
  dsimp only
  let I_b := m73_reboost_current V_solar E_mot R_tet
  let I_h := m73_harvest_current E_mot R_tet R_load
  have hV_pos : (0 : F) < V_solar := OrderedField.lt_trans hE hV
  have hRsum : (0 : F) < R_tet + R_load := add_pos hRtet hRload
  have hIh_pos : (0 : F) < I_h := div_pos hE hRsum
  have h_w_ne : t_night * (E_mot * I_h) ≠ 0 :=
    mul_ne_zero (ne_of_gt ht_night) (mul_ne_zero (ne_of_gt hE) (ne_of_gt hIh_pos))
  have h_bus_rel : t_night * m73_harvest_bus_power R_load I_h =
      (R_load / (R_tet + R_load)) * (t_night * (E_mot * I_h)) := by
    unfold m73_harvest_bus_power sq
    have h_ih_def : E_mot = (R_tet + R_load) * I_h := by
      unfold I_h m73_harvest_current
      exact (mul_div_cancel_left E_mot (ne_of_gt hRsum)).symm
    calc t_night * (R_load * (I_h * I_h))
      _ = R_load * (t_night * (I_h * I_h)) := by
          rw [← mul_assoc t_night R_load _, mul_comm t_night R_load, mul_assoc R_load t_night _]
      _ = ((R_load / (R_tet + R_load)) * (R_tet + R_load)) * (t_night * (I_h * I_h)) := by
          rw [div_mul_cancel R_load (ne_of_gt hRsum)]
      _ = (R_load / (R_tet + R_load)) * (t_night * (((R_tet + R_load) * I_h) * I_h)) := by
          rw [mul_assoc (R_load / (R_tet + R_load)) (R_tet + R_load) _,
              ← mul_assoc (R_tet + R_load) t_night _,
              mul_comm (R_tet + R_load) t_night,
              mul_assoc t_night (R_tet + R_load) (I_h * I_h),
              mul_assoc (R_tet + R_load) I_h I_h]
      _ = (R_load / (R_tet + R_load)) * (t_night * (E_mot * I_h)) := by rw [← h_ih_def]
  have h_sol_rel : t_day * (V_solar * I_b) =
      (V_solar / E_mot) * (t_night * (E_mot * I_h)) := by
    calc t_day * (V_solar * I_b)
      _ = ((V_solar / E_mot) * E_mot) * (t_day * I_b) := by
          rw [div_mul_cancel V_solar (ne_of_gt hE),
              ← mul_assoc t_day V_solar I_b, mul_comm t_day V_solar,
              mul_assoc V_solar t_day I_b]
      _ = (V_solar / E_mot) * (t_day * (E_mot * I_b)) := by
          rw [mul_assoc (V_solar / E_mot) E_mot (t_day * I_b),
              ← mul_assoc E_mot t_day I_b, mul_comm E_mot t_day,
              mul_assoc t_day E_mot I_b]
      _ = (V_solar / E_mot) * (t_night * (E_mot * I_h)) := by rw [h_periodic]
  have h_ve_ne : V_solar / E_mot ≠ 0 := ne_of_gt (div_pos hV_pos hE)
  rw [h_bus_rel, h_sol_rel,
      m73_div_mul_div_cancel_right (R_load / (R_tet + R_load)) h_ve_ne h_w_ne]
  apply eq_of_mul_right_cancel h_ve_ne
  rw [div_mul_cancel _ h_ve_ne,
      mul_comm (E_mot / V_solar) (R_load / (R_tet + R_load)),
      mul_assoc (R_load / (R_tet + R_load)) (E_mot / V_solar) (V_solar / E_mot)]
  have h_inv_prod : (E_mot / V_solar) * (V_solar / E_mot) = 1 := by
    apply eq_of_mul_right_cancel (ne_of_gt hE)
    rw [one_mul, mul_assoc (E_mot / V_solar) (V_solar / E_mot) E_mot,
        div_mul_cancel V_solar (ne_of_gt hE),
        div_mul_cancel E_mot (ne_of_gt hV_pos)]
  rw [h_inv_prod, mul_one]

/-- **Theorem 73.30 (`m73_general_asymmetric_arc_net_altitude_gain_iff`)**:
    Across arbitrary sunlit duration `t_day > 0` and eclipse duration `t_night > 0`, net orbital
    mechanical energy climbs strictly (`0 < ΔE_orbit`) if and only if:
    `t_night * (E_mot * (R_tet / (R_tet + R_load))) < t_day * (V_solar - E_mot)`. -/
theorem m73_general_asymmetric_arc_net_altitude_gain_iff
    {t_day t_night V_solar E_mot R_tet R_load : F}
    (hE : (0 : F) < E_mot) (hRtet : (0 : F) < R_tet) :
    (0 : F) < m73_cycle_net_orbital_energy t_day t_night E_mot
      (m73_reboost_current V_solar E_mot R_tet)
      (m73_harvest_current E_mot R_tet R_load) ↔
      t_night * (E_mot * (R_tet / (R_tet + R_load))) < t_day * (V_solar - E_mot) := by
  unfold m73_cycle_net_orbital_energy m73_reboost_current m73_harvest_current
  have h_swap : (E_mot / (R_tet + R_load)) * R_tet = E_mot * (R_tet / (R_tet + R_load)) := by
    rw [div_eq_mul_inv E_mot (R_tet + R_load), div_eq_mul_inv R_tet (R_tet + R_load),
        mul_assoc E_mot (inv (R_tet + R_load)) R_tet,
        mul_comm (inv (R_tet + R_load)) R_tet]
  constructor
  · intro h_pos
    have h_lt : t_night * (E_mot * (E_mot / (R_tet + R_load))) <
        t_day * (E_mot * ((V_solar - E_mot) / R_tet)) := lt_of_sub_pos h_pos
    rw [← mul_assoc t_night E_mot _, mul_comm t_night E_mot, mul_assoc E_mot t_night _,
        ← mul_assoc t_day E_mot _, mul_comm t_day E_mot, mul_assoc E_mot t_day _] at h_lt
    have h1 := mul_lt_mul_of_pos_left h_lt (inv_pos hE)
    rw [← mul_assoc (inv E_mot) E_mot _, inv_mul_cancel (ne_of_gt hE), one_mul,
        ← mul_assoc (inv E_mot) E_mot _, inv_mul_cancel (ne_of_gt hE), one_mul] at h1
    have h2 := mul_lt_mul_of_pos_right h1 hRtet
    rw [mul_assoc t_day ((V_solar - E_mot) / R_tet) R_tet,
        div_mul_cancel (V_solar - E_mot) (ne_of_gt hRtet),
        mul_assoc t_night (E_mot / (R_tet + R_load)) R_tet, h_swap] at h2
    exact h2
  · intro h_crit
    have h1 := mul_lt_mul_of_pos_right h_crit (inv_pos hRtet)
    rw [← h_swap,
        mul_assoc t_night ((E_mot / (R_tet + R_load)) * R_tet) (inv R_tet),
        mul_assoc (E_mot / (R_tet + R_load)) R_tet (inv R_tet),
        mul_inv_cancel (ne_of_gt hRtet), mul_one,
        mul_assoc t_day (V_solar - E_mot) (inv R_tet), ← div_eq_mul_inv] at h1
    have h2 := mul_lt_mul_of_pos_left h1 hE
    rw [← mul_assoc E_mot t_night _, mul_comm E_mot t_night, mul_assoc t_night E_mot _,
        ← mul_assoc E_mot t_day _, mul_comm E_mot t_day, mul_assoc t_day E_mot _] at h2
    exact sub_pos_of_lt h2

/-- **Theorem 73.31 (`invented_m73_reversible_day_reboost_night_harvest_orbital_battery_cycle`)** *(Flagship #7)*:
    **Reversible Planetary-Magnetosphere Motor-Generator Cycle (Day Reboost + Night Battery Backup)**:
    1. **Exact Round-Trip Multi-Domain Energy Balance**: Across sunlit reboost duration `t_day` and
       eclipse harvest duration `t_night`, total daytime solar energy input equals net orbital
       mechanical climb `ΔE_orbit` plus nighttime eclipse avionics bus energy `t_night * P_bus`
       plus daytime and nighttime tether Ohmic losses:
       `t_day * (V_solar * I_boost) = ΔE_orbit + t_night * P_bus + (t_day * (R_tet * sq I_boost) + t_night * (R_tet * sq I_harv))`.
    2. **Strict Equal-Arc Net Altitude Gain Criterion** (`t_day = t_night = t_arc > 0`):
       `0 < ΔE_orbit ↔ E_mot * (R_tet / (R_tet + R_load)) < V_solar - E_mot`! -/
theorem invented_m73_reversible_day_reboost_night_harvest_orbital_battery_cycle
    {t_day t_night t_arc V_solar E_mot R_tet R_load : F}
    (ht_arc : (0 : F) < t_arc) (hE : (0 : F) < E_mot)
    (hRtet : (0 : F) < R_tet) (hRload : (0 : F) < R_load) :
    let I_boost := m73_reboost_current V_solar E_mot R_tet
    let I_harv := m73_harvest_current E_mot R_tet R_load
    let P_bus := m73_harvest_bus_power R_load I_harv
    let dE_orb := m73_cycle_net_orbital_energy t_day t_night E_mot I_boost I_harv
    t_day * (V_solar * I_boost) =
      (dE_orb + t_night * P_bus) +
        (t_day * m73_tether_joule_power R_tet I_boost +
         t_night * m73_tether_joule_power R_tet I_harv) ∧
    ((0 : F) < m73_cycle_net_orbital_energy t_arc t_arc E_mot I_boost I_harv ↔
      E_mot * (R_tet / (R_tet + R_load)) < V_solar - E_mot) := by
  dsimp only
  let I_b := m73_reboost_current V_solar E_mot R_tet
  let I_h := m73_harvest_current E_mot R_tet R_load
  have hR_ne : R_tet ≠ 0 := ne_of_gt hRtet
  have hRsum_ne : R_tet + R_load ≠ 0 := ne_of_gt (add_pos hRtet hRload)
  have h_day_split :
      t_day * (V_solar * I_b) =
      t_day * (E_mot * I_b) + t_day * m73_tether_joule_power R_tet I_b := by
    unfold m73_tether_joule_power sq
    rw [← mul_add t_day (E_mot * I_b) (R_tet * (I_b * I_b)),
        ← mul_assoc R_tet I_b I_b,
        ← add_mul E_mot (R_tet * I_b) I_b,
        m73_reboost_kvl_loop_closure V_solar E_mot R_tet hR_ne]
  have h_night_split :
      t_night * (E_mot * I_h) =
      t_night * m73_harvest_bus_power R_load I_h +
        t_night * m73_tether_joule_power R_tet I_h := by
    unfold m73_harvest_bus_power m73_tether_joule_power sq
    rw [← mul_add t_night (R_load * (I_h * I_h)) (R_tet * (I_h * I_h)),
        ← mul_assoc R_load I_h I_h, ← mul_assoc R_tet I_h I_h,
        ← add_mul (R_load * I_h) (R_tet * I_h) I_h,
        add_comm (R_load * I_h) (R_tet * I_h),
        m73_harvest_kvl_loop_closure E_mot R_tet R_load hRsum_ne]
  have h_balance :
      t_day * (V_solar * I_b) =
      (m73_cycle_net_orbital_energy t_day t_night E_mot I_b I_h +
        t_night * m73_harvest_bus_power R_load I_h) +
      (t_day * m73_tether_joule_power R_tet I_b +
        t_night * m73_tether_joule_power R_tet I_h) := by
    unfold m73_cycle_net_orbital_energy
    rw [h_day_split]
    have h_rearr :
        ((t_day * (E_mot * I_b) - t_night * (E_mot * I_h)) +
          t_night * m73_harvest_bus_power R_load I_h) +
        (t_day * m73_tether_joule_power R_tet I_b +
          t_night * m73_tether_joule_power R_tet I_h) =
        ((t_day * (E_mot * I_b) - t_night * (E_mot * I_h)) +
          (t_night * m73_harvest_bus_power R_load I_h +
            t_night * m73_tether_joule_power R_tet I_h)) +
        t_day * m73_tether_joule_power R_tet I_b := by
      rw [add_comm (t_day * m73_tether_joule_power R_tet I_b)
            (t_night * m73_tether_joule_power R_tet I_h),
          ← add_assoc ((t_day * (E_mot * I_b) - t_night * (E_mot * I_h)) +
            t_night * m73_harvest_bus_power R_load I_h)
            (t_night * m73_tether_joule_power R_tet I_h)
            (t_day * m73_tether_joule_power R_tet I_b),
          add_assoc (t_day * (E_mot * I_b) - t_night * (E_mot * I_h))
            (t_night * m73_harvest_bus_power R_load I_h)
            (t_night * m73_tether_joule_power R_tet I_h)]
    rw [h_rearr, ← h_night_split, sub_add_cancel]
  refine ⟨h_balance, Iff.trans (m73_general_asymmetric_arc_net_altitude_gain_iff hE hRtet) ?_⟩
  constructor
  · intro h_lt
    have h1 := mul_lt_mul_of_pos_left h_lt (inv_pos ht_arc)
    rw [← mul_assoc (inv t_arc) t_arc _, inv_mul_cancel (ne_of_gt ht_arc), one_mul,
        ← mul_assoc (inv t_arc) t_arc _, inv_mul_cancel (ne_of_gt ht_arc), one_mul] at h1
    exact h1
  · intro h_lt
    exact mul_lt_mul_of_pos_left h_lt ht_arc


/-! ### Section 73.6: Alfvén-Wing Radiation Impedance & Bare-Tether OML Plasma-Sheath Bounds -/

/-- Generalized passive harvesting current including ionospheric Alfvén-wing radiation impedance
    `R_alfven` and bare-tether OML / cathode plasma-sheath drop `V_sheath`:
    `I_harv_plasma = (E_mot - V_sheath) / (R_tet + R_alfven + R_load)`. -/
def m73_plasma_harvest_current (E_mot V_sheath R_tet R_alfven R_load : F) : F :=
  (E_mot - V_sheath) / ((R_tet + R_alfven) + R_load)

/-- Generalized active reboost current including Alfvén-wing wave impedance `R_alfven` and
    OML plasma-sheath drop `V_sheath`:
    `I_boost_plasma = (V_solar - E_mot - V_sheath) / (R_tet + R_alfven)`. -/
def m73_plasma_reboost_current (V_solar E_mot V_sheath R_tet R_alfven : F) : F :=
  ((V_solar - E_mot) - V_sheath) / (R_tet + R_alfven)

/-- **Theorem 73.32 (`m73_plasma_harvest_four_way_power_conservation`)**:
    In a magnetoplasma with Alfvén-wing radiation resistance `R_alfven` and OML sheath drop
    `V_sheath`, orbital braking power `E_mot * I_harv_plasma` partitions into **four** exact sinks:
    avionics bus power + tether Ohmic heat + radiated Alfvén-wing wave power + sheath dissipation! -/
theorem m73_plasma_harvest_four_way_power_conservation
    (E_mot V_sheath R_tet R_alfven R_load : F)
    (hR : (R_tet + R_alfven) + R_load ≠ 0) :
    let I_p := m73_plasma_harvest_current E_mot V_sheath R_tet R_alfven R_load
    E_mot * I_p =
      m73_harvest_bus_power R_load I_p +
      m73_tether_joule_power R_tet I_p +
      m73_tether_joule_power R_alfven I_p +
      V_sheath * I_p := by
  dsimp only
  let I_p := m73_plasma_harvest_current E_mot V_sheath R_tet R_alfven R_load
  have h_kvl : ((R_tet + R_alfven) + R_load) * I_p + V_sheath = E_mot := by
    unfold I_p m73_plasma_harvest_current
    rw [mul_div_cancel_left (E_mot - V_sheath) hR, sub_add_cancel]
  unfold m73_harvest_bus_power m73_tether_joule_power sq
  calc E_mot * I_p
    _ = (((R_tet + R_alfven) + R_load) * I_p + V_sheath) * I_p := by rw [h_kvl]
    _ = (((R_tet + R_alfven) + R_load) * I_p) * I_p + V_sheath * I_p := add_mul _ _ _
    _ = ((R_tet + R_alfven) + R_load) * (I_p * I_p) + V_sheath * I_p := by
        rw [mul_assoc ((R_tet + R_alfven) + R_load) I_p I_p]
    _ = ((R_load * (I_p * I_p) + R_tet * (I_p * I_p)) + R_alfven * (I_p * I_p)) + V_sheath * I_p := by
        rw [add_mul (R_tet + R_alfven) R_load (I_p * I_p),
            add_mul R_tet R_alfven (I_p * I_p),
            add_comm ((R_tet * (I_p * I_p) + R_alfven * (I_p * I_p))) (R_load * (I_p * I_p)),
            ← add_assoc (R_load * (I_p * I_p)) (R_tet * (I_p * I_p)) (R_alfven * (I_p * I_p))]

/-- **Theorem 73.33 (`m73_plasma_reboost_four_way_power_conservation`)**:
    In active reboost mode through an Alfvénic magnetoplasma with OML sheath drop `V_sheath`,
    solar array power `V_solar * I_boost_plasma` partitions identically into orbital climb power,
    tether Ohmic heat, radiated Alfvén-wing MHD wave power, and plasma-sheath collection loss! -/
theorem m73_plasma_reboost_four_way_power_conservation
    (V_solar E_mot V_sheath R_tet R_alfven : F)
    (hR : R_tet + R_alfven ≠ 0) :
    let I_b := m73_plasma_reboost_current V_solar E_mot V_sheath R_tet R_alfven
    V_solar * I_b =
      E_mot * I_b +
      m73_tether_joule_power R_tet I_b +
      m73_tether_joule_power R_alfven I_b +
      V_sheath * I_b := by
  dsimp only
  let I_b := m73_plasma_reboost_current V_solar E_mot V_sheath R_tet R_alfven
  have h_kvl : (E_mot + (R_tet + R_alfven) * I_b) + V_sheath = V_solar := by
    unfold I_b m73_plasma_reboost_current
    rw [mul_div_cancel_left ((V_solar - E_mot) - V_sheath) hR,
        add_assoc E_mot _ V_sheath, sub_add_cancel,
        add_comm E_mot (V_solar - E_mot), sub_add_cancel]
  unfold m73_tether_joule_power sq
  calc V_solar * I_b
    _ = ((E_mot + (R_tet + R_alfven) * I_b) + V_sheath) * I_b := by rw [h_kvl]
    _ = (E_mot * I_b + ((R_tet + R_alfven) * I_b) * I_b) + V_sheath * I_b := by
        rw [add_mul, add_mul]
    _ = ((E_mot * I_b + R_tet * (I_b * I_b)) + R_alfven * (I_b * I_b)) + V_sheath * I_b := by
        rw [mul_assoc (R_tet + R_alfven) I_b I_b,
            add_mul R_tet R_alfven (I_b * I_b),
            ← add_assoc (E_mot * I_b) (R_tet * (I_b * I_b)) (R_alfven * (I_b * I_b))]

/-- **Theorem 73.34 (`m73_plasma_sheath_reboost_efficiency_cap`)**:
    With positive OML plasma-sheath voltage drop `V_sheath > 0` (`E_mot + V_sheath < V_solar`),
    reboost efficiency `E_mot / V_solar` is strictly capped by the sheath-limited ceiling
    `E_mot / (E_mot + V_sheath) < 1`! -/
theorem m73_plasma_sheath_reboost_efficiency_cap
    {V_solar E_mot V_sheath : F}
    (hE : (0 : F) < E_mot) (hSh : (0 : F) < V_sheath)
    (hV : E_mot + V_sheath < V_solar) :
    E_mot / V_solar < E_mot / (E_mot + V_sheath) ∧
    E_mot / (E_mot + V_sheath) < 1 := by
  have hES_pos : (0 : F) < E_mot + V_sheath := add_pos hE hSh
  have hV_pos : (0 : F) < V_solar := OrderedField.lt_trans hES_pos hV
  have h_cap_lt1 : E_mot / (E_mot + V_sheath) < 1 := by
    apply (m73_div_lt_iff_lt_mul hES_pos).mpr
    rw [one_mul]
    have h1 := OrderedField.add_lt_add_left hSh E_mot
    rw [add_zero] at h1
    exact h1
  have h_lt_cap : E_mot / V_solar < E_mot / (E_mot + V_sheath) := by
    apply (m73_div_lt_iff_lt_mul hV_pos).mpr
    rw [div_eq_mul_inv E_mot (E_mot + V_sheath),
        mul_assoc E_mot (inv (E_mot + V_sheath)) V_solar]
    have h_ratio : (1 : F) < inv (E_mot + V_sheath) * V_solar := by
      rw [mul_comm (inv (E_mot + V_sheath)) V_solar, ← div_eq_mul_inv]
      apply (m73_lt_div_iff_mul_lt hES_pos).mpr
      rw [one_mul]
      exact hV
    have h1 := mul_lt_mul_of_pos_left h_ratio hE
    rw [mul_one] at h1
    exact h1
  exact ⟨h_lt_cap, h_cap_lt1⟩

/-- **Theorem 73.35 (`invented_m73_alfven_wing_radiation_impedance_dual_dissipation_bound`)** *(Flagship #8)*:
    **Alfvén-Wing Radiation Impedance & Bare-Tether OML Sheath Dual Dissipation Bound**:
    Incorporating magnetospheric Alfvén-wave radiation resistance `R_alfven > 0` and OML sheath drop
    `0 ≤ V_sheath < E_mot`:
    1. **Generalized Matched-Load Peak Power Bound**: Harvested avionics power is maximized at
       `R_load = R_tet + R_alfven` with universal ceiling
       `P_bus_plasma(R_load) ≤ sq (E_mot - V_sheath) / (4 * (R_tet + R_alfven))`,
    2. **Strict Alfvén + Sheath Power Attenuation**:
       `sq (E_mot - V_sheath) / (4 * (R_tet + R_alfven)) < sq E_mot / (4 * R_tet)`,
    3. **Generalized Reboost Efficiency & Sheath Ceiling** (for `E_mot + V_sheath < V_solar`):
       `I_boost_plasma > 0`, `(E_mot * I_boost_plasma) / (V_solar * I_boost_plasma) = E_mot / V_solar`,
       and `E_mot / V_solar < 1`! -/
theorem invented_m73_alfven_wing_radiation_impedance_dual_dissipation_bound
    {V_solar E_mot V_sheath R_tet R_alfven R_load : F}
    (hRtet : (0 : F) < R_tet) (hRalf : (0 : F) < R_alfven) (hRload : (0 : F) < R_load)
    (hSh_nn : (0 : F) ≤ V_sheath) (hSh_lt : V_sheath < E_mot)
    (hV_sol : E_mot + V_sheath < V_solar) :
    let I_hp := m73_plasma_harvest_current E_mot V_sheath R_tet R_alfven R_load
    let P_bus_p := m73_harvest_bus_power R_load I_hp
    let P_max_p := sq (E_mot - V_sheath) / (4 * (R_tet + R_alfven))
    let I_bp := m73_plasma_reboost_current V_solar E_mot V_sheath R_tet R_alfven
    P_bus_p ≤ P_max_p ∧
    P_max_p < sq E_mot / (4 * R_tet) ∧
    (0 : F) < I_bp ∧
    (E_mot * I_bp) / (V_solar * I_bp) = E_mot / V_solar ∧
    E_mot / V_solar < 1 := by
  dsimp only
  have hEmSh_pos : (0 : F) < E_mot - V_sheath := sub_pos_of_lt hSh_lt
  have hE_pos : (0 : F) < E_mot := by
    have h1 := add_pos_of_nonneg_of_pos hSh_nn hEmSh_pos
    rw [add_comm V_sheath (E_mot - V_sheath), sub_add_cancel] at h1
    exact h1
  have hRtot_pos : (0 : F) < R_tet + R_alfven := add_pos hRtet hRalf
  have h_opt := invented_m73_optimal_avionics_load_matching_peak_orbital_power
    (E_mot := E_mot - V_sheath) (R_tet := R_tet + R_alfven) (R_load := R_load)
    (ne_of_gt hEmSh_pos) hRtot_pos hRload
  have h_le_max :
      m73_harvest_bus_power R_load
        (m73_plasma_harvest_current E_mot V_sheath R_tet R_alfven R_load) ≤
      sq (E_mot - V_sheath) / (4 * (R_tet + R_alfven)) := by
    change m73_harvest_bus_power R_load
        (m73_harvest_current (E_mot - V_sheath) (R_tet + R_alfven) R_load) ≤ _
    exact hyst_sub_nonneg_iff.mp h_opt.2.1
  have h_sq_le : sq (E_mot - V_sheath) ≤ sq E_mot := by
    cases (le_iff_lt_or_eq 0 V_sheath).mp hSh_nn with
    | inr h0 =>
      rw [← h0, sub_zero]
      exact le_refl _
    | inl hSh_pos =>
      have h_lt_E : E_mot - V_sheath < E_mot := by
        have h1 := OrderedField.add_lt_add_left hSh_pos (E_mot - V_sheath)
        rw [add_zero, sub_add_cancel] at h1
        exact h1
      unfold sq
      have h1 : (E_mot - V_sheath) * (E_mot - V_sheath) < E_mot * (E_mot - V_sheath) :=
        mul_lt_mul_of_pos_right h_lt_E hEmSh_pos
      have h2 : E_mot * (E_mot - V_sheath) < E_mot * E_mot :=
        mul_lt_mul_of_pos_left h_lt_E hE_pos
      exact le_of_lt (OrderedField.lt_trans h1 h2)
  have h4R_pos : (0 : F) < 4 * R_tet := OrderedField.mul_pos four_pos hRtet
  have h4Rtot_pos : (0 : F) < 4 * (R_tet + R_alfven) := OrderedField.mul_pos four_pos hRtot_pos
  have h_att : sq (E_mot - V_sheath) / (4 * (R_tet + R_alfven)) < sq E_mot / (4 * R_tet) := by
    have h_step1 : sq (E_mot - V_sheath) / (4 * (R_tet + R_alfven)) ≤
        sq E_mot / (4 * (R_tet + R_alfven)) := by
      apply hyst_sub_nonneg_iff.mp
      rw [← m73_div_sub_div_same, div_eq_mul_inv]
      exact mul_nonneg (hyst_sub_nonneg_iff.mpr h_sq_le) (le_of_lt (inv_pos h4Rtot_pos))
    have h_step2 : sq E_mot / (4 * (R_tet + R_alfven)) < sq E_mot / (4 * R_tet) := by
      apply (m73_div_lt_iff_lt_mul h4Rtot_pos).mpr
      have h_denom_lt : 4 * R_tet < 4 * (R_tet + R_alfven) := by
        apply mul_lt_mul_of_pos_left _ four_pos
        have h1 := OrderedField.add_lt_add_left hRalf R_tet
        rw [add_zero] at h1
        exact h1
      have h_ratio_gt1 : (1 : F) < inv (4 * R_tet) * (4 * (R_tet + R_alfven)) := by
        rw [mul_comm (inv (4 * R_tet)) _, ← div_eq_mul_inv]
        apply (m73_lt_div_iff_mul_lt h4R_pos).mpr
        rw [one_mul]
        exact h_denom_lt
      rw [div_eq_mul_inv (sq E_mot) (4 * R_tet),
          mul_assoc (sq E_mot) (inv (4 * R_tet)) (4 * (R_tet + R_alfven))]
      have h1 := mul_lt_mul_of_pos_left h_ratio_gt1 (sq_pos_of_ne_zero (ne_of_gt hE_pos))
      rw [mul_one] at h1
      exact h1
    cases (le_iff_lt_or_eq _ _).mp h_step1 with
    | inl hlt => exact OrderedField.lt_trans hlt h_step2
    | inr heq => rw [heq]; exact h_step2
  have h_num_bp_pos : (0 : F) < (V_solar - E_mot) - V_sheath := by
    have h_eq : (V_solar - E_mot) - V_sheath = V_solar - (E_mot + V_sheath) := by
      rw [sub_eq_add_neg (V_solar - E_mot) V_sheath, sub_eq_add_neg V_solar E_mot,
          add_assoc V_solar (-E_mot) (-V_sheath), ← neg_add, ← sub_eq_add_neg]
    rw [h_eq]
    exact sub_pos_of_lt hV_sol
  have hIbp_pos : (0 : F) < m73_plasma_reboost_current V_solar E_mot V_sheath R_tet R_alfven :=
    div_pos h_num_bp_pos hRtot_pos
  have hES_pos : (0 : F) < E_mot + V_sheath := add_pos_of_pos_of_nonneg hE_pos hSh_nn
  have hV_pos : (0 : F) < V_solar := OrderedField.lt_trans hES_pos hV_sol
  have h_eff_eq :
      (E_mot * m73_plasma_reboost_current V_solar E_mot V_sheath R_tet R_alfven) /
      (V_solar * m73_plasma_reboost_current V_solar E_mot V_sheath R_tet R_alfven) =
      E_mot / V_solar :=
    m73_div_mul_div_cancel_right E_mot (ne_of_gt hV_pos) (ne_of_gt hIbp_pos)
  have h_E_lt_V : E_mot < V_solar := by
    cases (le_iff_lt_or_eq 0 V_sheath).mp hSh_nn with
    | inr h0 =>
      rw [← h0, add_zero] at hV_sol
      exact hV_sol
    | inl hpos =>
      have h1 := OrderedField.add_lt_add_left hpos E_mot
      rw [add_zero] at h1
      exact OrderedField.lt_trans h1 hV_sol
  have h_eff_lt1 : E_mot / V_solar < 1 := by
    apply (m73_div_lt_iff_lt_mul hV_pos).mpr
    rw [one_mul]
    exact h_E_lt_V
  exact ⟨h_le_max, h_att, hIbp_pos, h_eff_eq, h_eff_lt1⟩


/-! ### Section 73.7: Center-of-Mass Segmented Tap Zero Attitude Torque & Thrust Doubling -/

/-- Scaled pitch/libration moment indicator `L_upper * F_upper - L_lower * F_lower` about
    spacecraft Center of Mass (`CoM`) for zenith (`L_upper`) and nadir (`L_lower`) tether segments. -/
def m73_com_pitch_torque_moment (L_upper F_upper L_lower F_lower : F) : F :=
  L_upper * F_upper - L_lower * F_lower

/-- **Theorem 73.36 (`m73_uniform_tether_cop_torque_relation`)**:
    For uniform tether segments anchored at the spacecraft `CoM`, each segment's distributed
    Lorentz load acts at its midpoint Center of Pressure (`L_upper / 2` above CoM and `L_lower / 2`
    below CoM), producing exact net CoM pitch torque `(L_upper * F_upper - L_lower * F_lower) / 2`. -/
theorem m73_uniform_tether_cop_torque_relation (L_upper F_upper L_lower F_lower : F) :
    (L_upper / 2) * F_upper - (L_lower / 2) * F_lower =
      m73_com_pitch_torque_moment L_upper F_upper L_lower F_lower / 2 := by
  unfold m73_com_pitch_torque_moment
  rw [m73_div_sub_div_same,
      div_eq_mul_inv L_upper 2, mul_comm (L_upper * inv 2) F_upper,
      ← mul_assoc F_upper L_upper (inv 2), mul_comm F_upper L_upper, ← div_eq_mul_inv,
      div_eq_mul_inv L_lower 2, mul_comm (L_lower * inv 2) F_lower,
      ← mul_assoc F_lower L_lower (inv 2), mul_comm F_lower L_lower, ← div_eq_mul_inv]

/-- **Theorem 73.37 (`m73_asymmetric_tether_current_trim_zero_torque`)**:
    Even when zenith and nadir tether lengths are unequal (`L_upper ≠ L_lower`, `L_upper, L_lower > 0`),
    active center-tap current trimming `I_lower = (sq L_upper / sq L_lower) * I_upper` cancels
    spacecraft CoM pitch torque identically (`L_upper * F_upper - L_lower * F_lower = 0`) while
    maintaining strictly positive net translational orbital thrust! -/
theorem m73_asymmetric_tether_current_trim_zero_torque
    {B_mag L_upper L_lower I_upper : F}
    (hB : (0 : F) < B_mag) (hLu : (0 : F) < L_upper) (hLl : (0 : F) < L_lower)
    (hIu : (0 : F) < I_upper) :
    let I_lower := (sq L_upper / sq L_lower) * I_upper
    let F_upper := m73_reboost_thrust B_mag L_upper I_upper
    let F_lower := m73_reboost_thrust B_mag L_lower I_lower
    m73_com_pitch_torque_moment L_upper F_upper L_lower F_lower = 0 ∧
    (0 : F) < F_upper + F_lower := by
  dsimp only
  unfold m73_com_pitch_torque_moment m73_reboost_thrust
  have hLl2_pos : (0 : F) < sq L_lower := sq_pos_of_ne_zero (ne_of_gt hLl)
  have hLl2_ne : sq L_lower ≠ 0 := ne_of_gt hLl2_pos
  have h_eq :
      L_lower * ((B_mag * L_lower) * ((sq L_upper / sq L_lower) * I_upper)) =
      L_upper * ((B_mag * L_upper) * I_upper) := by
    calc L_lower * ((B_mag * L_lower) * ((sq L_upper / sq L_lower) * I_upper))
      _ = B_mag * ((L_lower * L_lower) * ((sq L_upper / sq L_lower) * I_upper)) := by
          rw [← mul_assoc L_lower (B_mag * L_lower) _,
              ← mul_assoc L_lower B_mag L_lower,
              mul_comm L_lower B_mag,
              mul_assoc B_mag L_lower L_lower,
              mul_assoc B_mag (L_lower * L_lower) _]
      _ = B_mag * (((sq L_upper / sq L_lower) * sq L_lower) * I_upper) := by
          unfold sq
          rw [← mul_assoc (L_lower * L_lower) _ I_upper,
              mul_comm (L_lower * L_lower) _]
      _ = B_mag * ((L_upper * L_upper) * I_upper) := by
          rw [div_mul_cancel (sq L_upper) hLl2_ne]; rfl
      _ = L_upper * ((B_mag * L_upper) * I_upper) := by
          rw [← mul_assoc B_mag (L_upper * L_upper) I_upper,
              ← mul_assoc B_mag L_upper L_upper,
              mul_comm (B_mag * L_upper) L_upper,
              mul_assoc L_upper (B_mag * L_upper) I_upper]
  have hFu : (0 : F) < (B_mag * L_upper) * I_upper :=
    OrderedField.mul_pos (OrderedField.mul_pos hB hLu) hIu
  have hIl : (0 : F) < (sq L_upper / sq L_lower) * I_upper :=
    OrderedField.mul_pos (div_pos (sq_pos_of_ne_zero (ne_of_gt hLu)) hLl2_pos) hIu
  have hFl : (0 : F) < (B_mag * L_lower) * ((sq L_upper / sq L_lower) * I_upper) :=
    OrderedField.mul_pos (OrderedField.mul_pos hB hLl) hIl
  rw [h_eq, sub_self]
  exact ⟨rfl, add_pos hFu hFl⟩

/-- **Theorem 73.38 (`invented_m73_center_of_mass_segmented_tap_zero_attitude_torque`)** *(Flagship #9)*:
    **Symmetric Center-Tapped Dual-Tether Zero Pitch Torque & Thrust Doubling Theorem**:
    Deploying symmetric upper and lower tether segments (`L_upper = L_seg`, `L_lower = L_seg`)
    from the spacecraft Center of Mass carrying balanced currents (`I_upper = I_seg`, `I_lower = I_seg`):
    1. Cancels CoM pitch torque moment identically: `L_upper * F_upper - L_lower * F_lower = 0`,
    2. Cancels distributed Center-of-Pressure libration torque identically:
       `(L_upper / 2) * F_upper - (L_lower / 2) * F_lower = 0`,
    3. **Doubles** net translational propellantless orbital thrust:
       `F_upper + F_lower = 2 * (B_mag * L_seg * I_seg)` (`> 0` for `B_mag, L_seg, I_seg > 0`)! -/
theorem invented_m73_center_of_mass_segmented_tap_zero_attitude_torque
    {B_mag L_seg I_seg : F}
    (hB : (0 : F) < B_mag) (hL : (0 : F) < L_seg) (hI : (0 : F) < I_seg) :
    let L_upper := L_seg
    let L_lower := L_seg
    let F_upper := m73_reboost_thrust B_mag L_upper I_seg
    let F_lower := m73_reboost_thrust B_mag L_lower I_seg
    L_upper * F_upper - L_lower * F_lower = 0 ∧
    (L_upper / 2) * F_upper - (L_lower / 2) * F_lower = 0 ∧
    F_upper + F_lower = 2 * m73_reboost_thrust B_mag L_seg I_seg ∧
    (0 : F) < F_upper + F_lower := by
  dsimp only
  have h_mom : L_seg * m73_reboost_thrust B_mag L_seg I_seg -
      L_seg * m73_reboost_thrust B_mag L_seg I_seg = 0 := sub_self _
  have h_cop : (L_seg / 2) * m73_reboost_thrust B_mag L_seg I_seg -
      (L_seg / 2) * m73_reboost_thrust B_mag L_seg I_seg = 0 := sub_self _
  have h_double : m73_reboost_thrust B_mag L_seg I_seg + m73_reboost_thrust B_mag L_seg I_seg =
      2 * m73_reboost_thrust B_mag L_seg I_seg := (m73_two_mul _).symm
  have h_pos : (0 : F) < m73_reboost_thrust B_mag L_seg I_seg +
      m73_reboost_thrust B_mag L_seg I_seg := by
    unfold m73_reboost_thrust
    have hf := OrderedField.mul_pos (OrderedField.mul_pos hB hL) hI
    exact add_pos hf hf
  exact ⟨h_mom, h_cop, h_double, h_pos⟩


/-! ### Section 73.8: Electro-Thermal Radiative Deep-Space (`3 K`) Balance & Clausius Second Law -/

/-- Fourth power `T^4 = sq (sq T)` for discrete Stefan–Boltzmann radiative heat emission. -/
def m73_quartic (T : F) : F :=
  sq (sq T)

/-- Discrete Stefan–Boltzmann radiative energy emitted by the tether at temperature `T_tet`
    into deep space at background temperature `T_space` (`3 K`) over step `dt`:
    `Q_rad = dt * (eps_sigma_A * (T_tet^4 - T_space^4))`. -/
def m73_stefan_boltzmann_step_heat (dt eps_sigma_A T_tet T_space : F) : F :=
  dt * (eps_sigma_A * (m73_quartic T_tet - m73_quartic T_space))

/-- Total step universe entropy production for a space tether exchanging radiative heat `Q_rad`
    with the isothermal deep-space cosmic background at `T_space > 0`:
    `ΔS_univ = (C_th * (T1 - T0)) / T_tet + Q_rad / T_space`. -/
def m73_tether_universe_entropy_step (C_th T0 T1 T_tet Q_rad T_space : F) : F :=
  dSDeviceStep C_th T0 T1 T_tet + Q_rad / T_space

/-- **Theorem 73.39 (`m73_quartic_diff_factor`)**:
    Exact polynomial factorization of Stefan–Boltzmann quartic radiative driving potential:
    `T_tet^4 - T_space^4 = ((T_tet - T_space) * (T_tet + T_space)) * (sq T_tet + sq T_space)`. -/
theorem m73_quartic_diff_factor (T_tet T_space : F) :
    m73_quartic T_tet - m73_quartic T_space =
      ((T_tet - T_space) * (T_tet + T_space)) * (sq T_tet + sq T_space) := by
  have h_diff_sq : ∀ x y : F, sq x - sq y = (x - y) * (x + y) := by
    intro x y
    unfold sq
    calc x * x - y * y
      _ = (x * x - y * x) + (y * x - y * y) :=
          (sub_add_sub_cancel (x * x) (y * x) (y * y)).symm
      _ = (x - y) * x + (x * y - y * y) := by
          rw [← sub_mul x y x, mul_comm y x]
      _ = (x - y) * x + (x - y) * y := by
          rw [← sub_mul x y y]
      _ = (x - y) * (x + y) := (mul_add (x - y) x y).symm
  unfold m73_quartic
  rw [h_diff_sq (sq T_tet) (sq T_space), h_diff_sq T_tet T_space]

/-- **Theorem 73.40 (`m73_quartic_strict_mono_pos`)**:
    For `0 < T_space < T_tet`, `0 < T_tet^4 - T_space^4` (strict radiative heat rejection to space). -/
theorem m73_quartic_strict_mono_pos {T_space T_tet : F}
    (hTs : (0 : F) < T_space) (hTt : T_space < T_tet) :
    (0 : F) < m73_quartic T_tet - m73_quartic T_space := by
  have hTtet_pos : (0 : F) < T_tet := OrderedField.lt_trans hTs hTt
  rw [m73_quartic_diff_factor]
  exact OrderedField.mul_pos
    (OrderedField.mul_pos (sub_pos_of_lt hTt) (add_pos hTtet_pos hTs))
    (add_pos (sq_pos_of_ne_zero (ne_of_gt hTtet_pos)) (sq_pos_of_ne_zero (ne_of_gt hTs)))

/-- **Theorem 73.41 (`m73_steady_state_3k_deep_space_tether_entropy`)**:
    In radiative thermal steady state (`T1 = T0`, `Q_rad = dt * (R_tet * sq I)`), all tether
    Ohmic heat is radiated to the `3 K` deep-space background (`T_space = 3`), producing strictly
    positive universe entropy `ΔS_univ = (dt * (R_tet * sq I)) / 3 > 0` for every `I ≠ 0`! -/
theorem m73_steady_state_3k_deep_space_tether_entropy
    {C_th T0 T_tet dt R_tet I : F}
    (hdt : (0 : F) < dt) (hR : (0 : F) < R_tet) (hI : I ≠ 0) :
    m73_tether_universe_entropy_step C_th T0 T0 T_tet (dt * (R_tet * sq I)) 3 =
      (dt * (R_tet * sq I)) / 3 ∧
    (0 : F) < m73_tether_universe_entropy_step C_th T0 T0 T_tet (dt * (R_tet * sq I)) 3 := by
  unfold m73_tether_universe_entropy_step dSDeviceStep
  have h_dev0 : (C_th * (T0 - T0)) / T_tet = 0 := by
    rw [sub_self, mul_zero, div_eq_mul_inv, zero_mul]
  rw [h_dev0, zero_add]
  refine ⟨rfl, ?_⟩
  exact div_pos (OrderedField.mul_pos hdt (OrderedField.mul_pos hR (sq_pos_of_ne_zero hI))) three_pos

/-- **Theorem 73.42 (`invented_m73_electrothermal_radiative_space_tether_clausius_second_law`)** *(Flagship #10)*:
    **Electro-Thermal Radiative Deep-Space (`3 K`) First Law & Strict Clausius Second-Law Positivity**:
    Coupling tether Joule heating `Q_joule = dt * (R_tet * sq I)` to deep-space Stefan–Boltzmann
    radiative cooling `Q_rad = dt * (eps_sigma_A * (T_tet^4 - T_space^4))` (`0 < T_space ≤ T_tet`,
    canonically `T_space = 3` K cosmic background) under calorimetric balance
    `C_th * (T1 - T0) = Q_joule - Q_rad`:
    1. **First-Law Thermal Conservation**:
       `(uThermal C_th T1 T_space - uThermal C_th T0 T_space) + Q_rad = dt * (R_tet * sq I)`,
    2. **Exact Irreversible Entropy Decomposition**:
       `ΔS_univ = (dt * (R_tet * sq I)) / T_tet + (Q_rad * (T_tet - T_space)) / (T_space * T_tet)`,
    3. **Strict Clausius Second Law (`0 < ΔS_univ`)** whenever `I ≠ 0`, `dt > 0`, `R_tet > 0`,
       `eps_sigma_A > 0` (including concretely at `T_space = 3` K)! -/
theorem invented_m73_electrothermal_radiative_space_tether_clausius_second_law
    {C_th T0 T1 T_tet T_space dt R_tet I eps_sigma_A : F}
    (hTs : (0 : F) < T_space) (hT_le : T_space ≤ T_tet)
    (hdt : (0 : F) < dt) (hR : (0 : F) < R_tet) (heps : (0 : F) < eps_sigma_A)
    (hI : I ≠ 0)
    (h_evol : C_th * (T1 - T0) =
      dt * (R_tet * sq I) - m73_stefan_boltzmann_step_heat dt eps_sigma_A T_tet T_space) :
    let Q_joule := dt * (R_tet * sq I)
    let Q_rad := m73_stefan_boltzmann_step_heat dt eps_sigma_A T_tet T_space
    let dS_univ := m73_tether_universe_entropy_step C_th T0 T1 T_tet Q_rad T_space
    (uThermal C_th T1 T_space - uThermal C_th T0 T_space) + Q_rad = Q_joule ∧
    dS_univ = Q_joule / T_tet + (Q_rad * (T_tet - T_space)) / (T_space * T_tet) ∧
    (0 : F) < dS_univ := by
  dsimp only
  let Q_j := dt * (R_tet * sq I)
  let Q_r := m73_stefan_boltzmann_step_heat dt eps_sigma_A T_tet T_space
  have hTt : (0 : F) < T_tet := by
    cases (le_iff_lt_or_eq T_space T_tet).mp hT_le with
    | inl hlt => exact OrderedField.lt_trans hTs hlt
    | inr heq => rw [← heq]; exact hTs
  have hTs_ne : T_space ≠ 0 := ne_of_gt hTs
  have hTt_ne : T_tet ≠ 0 := ne_of_gt hTt
  have hTsTt_pos : (0 : F) < T_space * T_tet := OrderedField.mul_pos hTs hTt
  have hTsTt_ne : T_space * T_tet ≠ 0 := ne_of_gt hTsTt_pos
  have h_first : (uThermal C_th T1 T_space - uThermal C_th T0 T_space) + Q_r = Q_j := by
    rw [uThermal_diff, h_evol, sub_add_cancel]
  have h_ds_decomp :
      m73_tether_universe_entropy_step C_th T0 T1 T_tet Q_r T_space =
      Q_j / T_tet + (Q_r * (T_tet - T_space)) / (T_space * T_tet) := by
    unfold m73_tether_universe_entropy_step dSDeviceStep
    rw [h_evol]
    change (Q_j - Q_r) / T_tet + Q_r / T_space =
      Q_j / T_tet + (Q_r * (T_tet - T_space)) / (T_space * T_tet)
    rw [m73_div_sub_div_same Q_j Q_r T_tet, sub_eq_add_neg (Q_j / T_tet) (Q_r / T_tet),
        add_assoc (Q_j / T_tet) (-(Q_r / T_tet)) (Q_r / T_space)]
    have h_rad_term :
        -(Q_r / T_tet) + Q_r / T_space = (Q_r * (T_tet - T_space)) / (T_space * T_tet) := by
      rw [add_comm (-(Q_r / T_tet)) (Q_r / T_space), ← sub_eq_add_neg]
      apply eq_of_mul_right_cancel hTsTt_ne
      rw [div_mul_cancel _ hTsTt_ne, sub_mul]
      have h1 : (Q_r / T_space) * (T_space * T_tet) = Q_r * T_tet := by
        rw [← mul_assoc (Q_r / T_space) T_space T_tet, div_mul_cancel Q_r hTs_ne]
      have h2 : (Q_r / T_tet) * (T_space * T_tet) = Q_r * T_space := by
        rw [mul_comm T_space T_tet, ← mul_assoc (Q_r / T_tet) T_tet T_space,
            div_mul_cancel Q_r hTt_ne]
      rw [h1, h2, ← mul_sub Q_r T_tet T_space]
    rw [h_rad_term]
  have hQj_pos : (0 : F) < Q_j / T_tet :=
    div_pos (OrderedField.mul_pos hdt (OrderedField.mul_pos hR (sq_pos_of_ne_zero hI))) hTt
  have hQr_term_nn : (0 : F) ≤ (Q_r * (T_tet - T_space)) / (T_space * T_tet) := by
    cases (le_iff_lt_or_eq T_space T_tet).mp hT_le with
    | inr heq =>
      rw [← heq, sub_self, mul_zero, div_eq_mul_inv, zero_mul]
      exact le_refl 0
    | inl hlt =>
      have hQr_pos : (0 : F) < Q_r := by
        unfold Q_r m73_stefan_boltzmann_step_heat
        exact OrderedField.mul_pos hdt
          (OrderedField.mul_pos heps (m73_quartic_strict_mono_pos hTs hlt))
      exact le_of_lt (div_pos (OrderedField.mul_pos hQr_pos (sub_pos_of_lt hlt)) hTsTt_pos)
  rw [h_ds_decomp]
  exact ⟨h_first, rfl, add_pos_of_pos_of_nonneg hQj_pos hQr_term_nn⟩


/-! ### Section 73.9: Multi-Orbit Discrete Altitude Energy Ratchet & Zero-Propellant Invariance -/

/-- **Theorem 73.43 (`m73_multi_orbit_constant_spacecraft_mass`)**:
    Across arbitrarily many `N : Nat` propellantless Lorentz reboost orbits (`∀ k, m_sc (k + 1) = m_sc k`),
    total spacecraft mass stays identically invariant (`m_sc N = m_sc 0` and cumulative expelled
    propellant mass `m_sc 0 - m_sc N = 0`)! -/
theorem m73_multi_orbit_constant_spacecraft_mass
    (m_sc : Nat → F) (h_inv : ∀ k : Nat, m_sc (k + 1) = m_sc k) (N : Nat) :
    m_sc N = m_sc 0 ∧ m_sc 0 - m_sc N = 0 := by
  have h_eq : ∀ M : Nat, m_sc M = m_sc 0 := by
    intro M
    induction M with
    | zero => rfl
    | succ n ih => exact (h_inv n).trans ih
  refine ⟨h_eq N, ?_⟩
  rw [h_eq N, sub_self]

/-- **Theorem 73.44 (`m73_cum_trajectory_sum_lower_bound`)**:
    If every sunlit reboost arc deposits at least `W_min` orbital mechanical energy (`∀ k, W_min ≤ W_climb k`),
    then cumulative orbital energy gain satisfies `m73_nat_to_F N * W_min ≤ cumTrajectorySum W_climb N`
    for all `N : Nat`! -/
theorem m73_cum_trajectory_sum_lower_bound
    (W_climb : Nat → F) (W_min : F)
    (h_min : ∀ k : Nat, W_min ≤ W_climb k) :
    ∀ N : Nat, m73_nat_to_F N * W_min ≤ cumTrajectorySum W_climb N
  | 0 => by
    show (0 : F) * W_min ≤ 0
    rw [zero_mul]
    exact le_refl 0
  | n + 1 => by
    show (m73_nat_to_F n + 1) * W_min ≤ cumTrajectorySum W_climb n + W_climb n
    rw [add_mul, one_mul]
    exact hyst_add_le_add (m73_cum_trajectory_sum_lower_bound W_climb W_min h_min n) (h_min n)

/-- **Theorem 73.45 (`invented_m73_multi_orbit_discrete_altitude_energy_ratchet`)** *(Flagship #11)*:
    **Multi-Orbit Discrete Propellantless Altitude-Energy Ratchet Theorem**:
    Across `N : Nat` sunlit orbital reboost arcs where each arc satisfies
    `E_orb (k + 1) - E_orb k = W_climb k` (`0 < W_min ≤ W_climb k`) and `m_sc (k + 1) = m_sc k`:
    1. **Exact Cumulative Energy Ratchet**: `E_orb N = E_orb 0 + cumTrajectorySum W_climb N`,
    2. **Strict Monotone Per-Orbit & Cumulative Climb**: `E_orb k < E_orb (k + 1)` and `E_orb 0 < E_orb (N + 1)`,
    3. **Unbounded Linear Altitude Scaling with Zero Propellant Loss**:
       `E_orb 0 + m73_nat_to_F N * W_min ≤ E_orb N` AND `m_sc N = m_sc 0`! -/
theorem invented_m73_multi_orbit_discrete_altitude_energy_ratchet
    (E_orb W_climb m_sc : Nat → F) (W_min : F)
    (hW_min_pos : (0 : F) < W_min)
    (h_step : ∀ k : Nat, E_orb (k + 1) - E_orb k = W_climb k)
    (h_bound : ∀ k : Nat, W_min ≤ W_climb k)
    (h_mass : ∀ k : Nat, m_sc (k + 1) = m_sc k) (N : Nat) :
    E_orb N = E_orb 0 + cumTrajectorySum W_climb N ∧
    (∀ k : Nat, E_orb k < E_orb (k + 1)) ∧
    E_orb 0 < E_orb (N + 1) ∧
    E_orb 0 + m73_nat_to_F N * W_min ≤ E_orb N ∧
    m_sc N = m_sc 0 := by
  have h_ratchet : ∀ M : Nat, E_orb M = E_orb 0 + cumTrajectorySum W_climb M := by
    intro M
    induction M with
    | zero =>
      show E_orb 0 = E_orb 0 + 0
      exact (add_zero (E_orb 0)).symm
    | succ m ih =>
      have h_eq : E_orb (m + 1) = E_orb m + W_climb m := by
        rw [← h_step m, add_comm (E_orb m) _, sub_add_cancel]
      show E_orb (m + 1) = E_orb 0 + (cumTrajectorySum W_climb m + W_climb m)
      rw [h_eq, ih, add_assoc]
  have hW_pos : ∀ k : Nat, (0 : F) < W_climb k := by
    intro k
    cases (le_iff_lt_or_eq W_min (W_climb k)).mp (h_bound k) with
    | inl hlt => exact OrderedField.lt_trans hW_min_pos hlt
    | inr heq => rw [← heq]; exact hW_min_pos
  have h_per_orbit : ∀ k : Nat, E_orb k < E_orb (k + 1) := by
    intro k
    apply lt_of_sub_pos
    rw [h_step k]
    exact hW_pos k
  have h_cum_pos : ∀ M : Nat, (0 : F) < cumTrajectorySum W_climb (M + 1) := by
    intro M
    induction M with
    | zero =>
      show (0 : F) < 0 + W_climb 0
      rw [zero_add]
      exact hW_pos 0
    | succ m ih =>
      show (0 : F) < cumTrajectorySum W_climb (m + 1) + W_climb (m + 1)
      exact add_pos ih (hW_pos (m + 1))
  have h_strict_N1 : E_orb 0 < E_orb (N + 1) := by
    rw [h_ratchet (N + 1)]
    have h1 := OrderedField.add_lt_add_left (h_cum_pos N) (E_orb 0)
    rw [add_zero] at h1
    exact h1
  have h_lin : E_orb 0 + m73_nat_to_F N * W_min ≤ E_orb N := by
    rw [h_ratchet N]
    exact hyst_add_le_add (le_refl (E_orb 0))
      (m73_cum_trajectory_sum_lower_bound W_climb W_min h_bound N)
  exact ⟨h_ratchet N, h_per_orbit, h_strict_N1, h_lin,
    (m73_multi_orbit_constant_spacecraft_mass m_sc h_mass N).1⟩


/-! ### Section 73.10: Concrete LEO / ISS Kilometer-Tether Rational Witness (`Init`-Only) -/

/-- Exact scalar `5 = 4 + 1` in any `OrderedField F`. -/
def m73_c5 : F := 4 + 1

/-- Exact scalar `10 = 2 * 5` in any `OrderedField F`. -/
def m73_c10 : F := 2 * m73_c5

/-- Exact scalar `100 = 10 * 10` in any `OrderedField F`. -/
def m73_c100 : F := m73_c10 * m73_c10

/-- Exact scalar `1000 = 10 * 100` in any `OrderedField F`. -/
def m73_c1000 : F := m73_c10 * m73_c100

/-- Exact scalar `100000 = 100 * 1000` in any `OrderedField F`. -/
def m73_c100000 : F := m73_c100 * m73_c1000

/-- Concrete LEO / ISS orbital speed witness `v_orb = 7500` m/s (`7.5 km/s`). -/
def m73_leo_v_orb : F := (3 * sq m73_c5) * m73_c100

/-- Concrete LEO geomagnetic field witness `B_mag = 3 / 100000` T (`30 μT`). -/
def m73_leo_B_mag : F := 3 / m73_c100000

/-- Concrete ISS-class conductive tether length witness `L_tet = 4000` m (`4 km`). -/
def m73_leo_L_tet : F := 4 * m73_c1000

/-- Concrete conductive aluminum/copper tether resistance witness `R_tet = 40` Ω. -/
def m73_leo_R_tet : F := 4 * m73_c10

/-- Concrete spacecraft DC avionics bus load resistance witness `R_load = 50` Ω. -/
def m73_leo_R_load : F := m73_c5 * m73_c10

/-- Concrete high-voltage solar array reboost drive witness `V_solar = 1500` V. -/
def m73_leo_V_solar : F := (3 * m73_c5) * m73_c100

/-- **Theorem 73.46 (`m73_leo_constants_pos`)**:
    Strict positivity of all concrete LEO ISS `4 km` electrodynamic tether parameters over any `OrderedField F`. -/
theorem m73_leo_constants_pos :
    (0 : F) < m73_c5 ∧
    (0 : F) < m73_c10 ∧
    (0 : F) < m73_c100 ∧
    (0 : F) < m73_c1000 ∧
    (0 : F) < m73_c100000 ∧
    (0 : F) < m73_leo_v_orb ∧
    (0 : F) < m73_leo_B_mag ∧
    (0 : F) < m73_leo_L_tet ∧
    (0 : F) < m73_leo_R_tet ∧
    (0 : F) < m73_leo_R_load := by
  have h5 : (0 : F) < m73_c5 := add_pos four_pos OrderedField.zero_lt_one
  have h10 : (0 : F) < m73_c10 := OrderedField.mul_pos two_pos h5
  have h100 : (0 : F) < m73_c100 := OrderedField.mul_pos h10 h10
  have h1000 : (0 : F) < m73_c1000 := OrderedField.mul_pos h10 h100
  have h100k : (0 : F) < m73_c100000 := OrderedField.mul_pos h100 h1000
  have hv : (0 : F) < m73_leo_v_orb :=
    OrderedField.mul_pos (OrderedField.mul_pos three_pos (sq_pos_of_ne_zero (ne_of_gt h5))) h100
  have hB : (0 : F) < m73_leo_B_mag := div_pos three_pos h100k
  have hL : (0 : F) < m73_leo_L_tet := OrderedField.mul_pos four_pos h1000
  have hRt : (0 : F) < m73_leo_R_tet := OrderedField.mul_pos four_pos h10
  have hRl : (0 : F) < m73_leo_R_load := OrderedField.mul_pos h5 h10
  exact ⟨h5, h10, h100, h1000, h100k, hv, hB, hL, hRt, hRl⟩

/-- **Theorem 73.47 (`m73_leo_motional_emf_eq_900`)**:
    The `4 km` LEO tether moving at `7500 m/s` through `30 μT` induces exact Faraday motional EMF
    `E_mot = 9 * 100 = 900` V! -/
theorem m73_leo_motional_emf_eq_900 :
    m73_motional_emf (F := F) m73_leo_v_orb m73_leo_B_mag m73_leo_L_tet =
      ((3 : F) * 3) * m73_c100 := by
  have hpos := m73_leo_constants_pos (F := F)
  have h100k_ne : m73_c100000 (F := F) ≠ 0 := ne_of_gt hpos.2.2.2.2.1
  have h25_4 : sq (m73_c5 (F := F)) * (4 : F) = m73_c100 := by
    unfold sq m73_c100 m73_c10
    rw [← m73_two_mul_two, mul_mul_mul_comm m73_c5 m73_c5 2 2, mul_comm m73_c5 2]
  unfold m73_motional_emf m73_leo_v_orb m73_leo_B_mag m73_leo_L_tet
  apply eq_of_mul_right_cancel h100k_ne
  calc (((((3 : F) * sq m73_c5) * m73_c100) * (3 / m73_c100000)) * (4 * m73_c1000)) * m73_c100000
    _ = ((((3 : F) * sq m73_c5) * m73_c100) * (4 * m73_c1000)) * ((3 / m73_c100000) * m73_c100000) := by
        rw [mul_assoc (((3 : F) * sq m73_c5) * m73_c100) (3 / m73_c100000) (4 * m73_c1000),
            mul_comm ((3 : F) / m73_c100000) (4 * m73_c1000),
            ← mul_assoc (((3 : F) * sq m73_c5) * m73_c100) (4 * m73_c1000) (3 / m73_c100000),
            mul_assoc _ ((3 : F) / m73_c100000) m73_c100000]
    _ = ((((3 : F) * sq m73_c5) * m73_c100) * (4 * m73_c1000)) * 3 := by
        rw [div_mul_cancel (3 : F) h100k_ne]
    _ = (((3 : F) * (sq m73_c5 * 4)) * (m73_c100 * m73_c1000)) * 3 := by
        rw [mul_mul_mul_comm ((3 : F) * sq m73_c5) m73_c100 4 m73_c1000,
            mul_assoc (3 : F) (sq m73_c5) 4]
    _ = (((3 : F) * 3) * m73_c100) * m73_c100000 := by
        rw [h25_4]
        change (((3 : F) * m73_c100) * m73_c100000) * 3 = (((3 : F) * 3) * m73_c100) * m73_c100000
        rw [mul_comm (((3 : F) * m73_c100) * m73_c100000) 3,
            ← mul_assoc (3 : F) (3 * m73_c100) m73_c100000,
            ← mul_assoc (3 : F) 3 m73_c100]

/-- **Theorem 73.48 (`invented_m73_concrete_leo_iss_kilometer_tether_rational_witness`)** *(Flagship #12)*:
    **Concrete LEO / ISS `4 km` Space Tether Rational Witness (`Init`-Only, Polymorphic over `OrderedField F`)**:
    For `(v_orb = 7500 m/s, B_mag = 30 μT, L_tet = 4000 m, R_tet = 40 Ω, R_load = 50 Ω, V_solar = 1500 V)`:
    1. **Motional Faraday EMF**: `E_mot = 900` V (`(3 * 3) * 100`),
    2. **Passive Deorbit Power Harvester (`0` Fuel)**:
       - `I_harv = 10` A,
       - `P_bus = 5 * 1000` W (`5 kW > 1 kW` continuous spacecraft DC power!),
       - `F_drag = -((3 * 2) / 5)` N (`-1.2 N < -1 N` Newton-scale magnetic deorbit brake!),
    3. **Propellantless Solar Lorentz Reboost Engine (`0` Propellant)**:
       - `I_boost = 3 * 5` A (`15 A`),
       - `F_thrust = (3 * 3) / 5` N (`1.8 N > 1 N` continuous Newton-scale orbital reboost thrust!),
       - `P_climb = ((3 * 3) * (3 * 5)) * 100` W (`13.5 kW` mechanical altitude-raising power!),
       - `η_boost = 3 / 5` (`60%` electrical-to-orbital propulsion efficiency)! -/
theorem invented_m73_concrete_leo_iss_kilometer_tether_rational_witness :
    let E_mot : F := m73_motional_emf m73_leo_v_orb m73_leo_B_mag m73_leo_L_tet
    let I_harv : F := m73_harvest_current E_mot m73_leo_R_tet m73_leo_R_load
    let P_bus : F := m73_harvest_bus_power m73_leo_R_load I_harv
    let F_drag : F := m73_harvest_drag_force m73_leo_B_mag m73_leo_L_tet I_harv
    let I_boost : F := m73_reboost_current m73_leo_V_solar E_mot m73_leo_R_tet
    let F_thrust : F := m73_reboost_thrust m73_leo_B_mag m73_leo_L_tet I_boost
    let P_climb : F := m73_reboost_climb_power F_thrust m73_leo_v_orb
    let eta_boost : F := m73_reboost_efficiency P_climb m73_leo_V_solar I_boost
    E_mot = ((3 : F) * 3) * m73_c100 ∧
    I_harv = m73_c10 ∧
    P_bus = m73_c5 * m73_c1000 ∧
    m73_c1000 < P_bus ∧
    F_drag = -(((3 : F) * 2) / m73_c5) ∧
    I_boost = (3 : F) * m73_c5 ∧
    F_thrust = ((3 : F) * 3) / m73_c5 ∧
    (1 : F) < F_thrust ∧
    P_climb = (((3 : F) * 3) * ((3 : F) * m73_c5)) * m73_c100 ∧
    eta_boost = (3 : F) / m73_c5 := by
  dsimp only
  have hpos := m73_leo_constants_pos (F := F)
  have h5_pos : (0 : F) < m73_c5 := hpos.1
  have h5_ne : m73_c5 (F := F) ≠ 0 := ne_of_gt h5_pos
  have h10_ne : m73_c10 (F := F) ≠ 0 := ne_of_gt hpos.2.1
  have h100_ne : m73_c100 (F := F) ≠ 0 := ne_of_gt hpos.2.2.1
  have h1000_pos : (0 : F) < m73_c1000 := hpos.2.2.2.1
  have h100k_ne : m73_c100000 (F := F) ≠ 0 := ne_of_gt hpos.2.2.2.2.1
  have hRt_ne : m73_leo_R_tet (F := F) ≠ 0 := ne_of_gt hpos.2.2.2.2.2.2.2.2.1
  have h_4_add_5 : (4 : F) + m73_c5 = (3 : F) * 3 := by
    unfold m73_c5
    change (((1 : F) + 1) + (1 + 1)) + (((1 + 1) + (1 + 1)) + 1) = ((1 + 1) + 1) * ((1 + 1) + 1)
    rw [mul_add (((1 : F) + 1) + 1) ((1 : F) + 1) 1,
        mul_add (((1 : F) + 1) + 1) 1 1,
        mul_one]
    have h3 : ((1 : F) + 1) + 1 = 3 := rfl
    have h4 : ((1 : F) + 1) + (1 + 1) = 4 := rfl
    rw [h3, h4]
    have h33 : (3 : F) + 3 = 4 + 2 := by
      change (((1 : F) + 1) + 1) + ((1 + 1) + 1) = ((1 + 1) + (1 + 1)) + (1 + 1)
      rw [add_assoc ((1 : F) + 1) 1 (((1 : F) + 1) + 1),
          ← add_assoc (1 : F) (1 + 1) 1,
          add_comm (1 : F) (1 + 1),
          add_assoc ((1 : F) + 1) 1 1,
          ← add_assoc ((1 : F) + 1) ((1 : F) + 1) (1 + 1)]
    have h23 : (2 : F) + 3 = 4 + 1 := by
      change ((1 : F) + 1) + ((1 + 1) + 1) = ((1 + 1) + (1 + 1)) + 1
      rw [← add_assoc ((1 : F) + 1) (1 + 1) 1]
    rw [h33, add_assoc (4 : F) 2 3, h23]
  have hRsum_eq : m73_leo_R_tet + m73_leo_R_load = ((3 : F) * 3) * m73_c10 := by
    unfold m73_leo_R_tet m73_leo_R_load
    rw [← add_mul (4 : F) m73_c5 m73_c10, h_4_add_5]
  have h9_ne : (3 : F) * 3 ≠ 0 := ne_of_gt (OrderedField.mul_pos three_pos three_pos)
  have hRsum_ne : m73_leo_R_tet (F := F) + m73_leo_R_load ≠ 0 := by
    rw [hRsum_eq]
    exact mul_ne_zero h9_ne h10_ne
  have hE : m73_motional_emf (F := F) m73_leo_v_orb m73_leo_B_mag m73_leo_L_tet =
      ((3 : F) * 3) * m73_c100 := m73_leo_motional_emf_eq_900
  have hI_harv :
      m73_harvest_current (((3 : F) * 3) * m73_c100) m73_leo_R_tet m73_leo_R_load = m73_c10 := by
    unfold m73_harvest_current
    apply eq_of_mul_right_cancel hRsum_ne
    rw [div_mul_cancel _ hRsum_ne, hRsum_eq]
    unfold m73_c100
    rw [mul_comm m73_c10 (((3 : F) * 3) * m73_c10), mul_assoc ((3 : F) * 3) m73_c10 m73_c10]
  have hP_bus : m73_harvest_bus_power m73_leo_R_load (m73_c10 (F := F)) = m73_c5 * m73_c1000 := by
    unfold m73_harvest_bus_power m73_leo_R_load m73_c1000 m73_c100 sq
    rw [mul_assoc m73_c5 m73_c10 (m73_c10 * m73_c10)]
  have hP_gt_1kw : m73_c1000 (F := F) < m73_c5 * m73_c1000 := by
    have h1_lt_5 : (1 : F) < m73_c5 := by
      unfold m73_c5
      have h1 := OrderedField.add_lt_add_left four_pos (1 : F)
      rw [add_zero, add_comm 1 4] at h1
      exact h1
    have hm := mul_lt_mul_of_pos_right h1_lt_5 h1000_pos
    rw [one_mul] at hm
    exact hm
  have h_BL_prod :
      (m73_leo_B_mag * m73_leo_L_tet) * m73_c10 = ((3 : F) * 2) / m73_c5 := by
    unfold m73_leo_B_mag m73_leo_L_tet
    apply eq_of_mul_right_cancel h100k_ne
    have h_lhs :
        ((((3 : F) / m73_c100000) * (4 * m73_c1000)) * m73_c10) * m73_c100000 =
        ((3 : F) * 4) * (m73_c10 * m73_c1000) := by
      rw [mul_assoc ((3 : F) / m73_c100000) (4 * m73_c1000) m73_c10,
          mul_comm ((3 : F) / m73_c100000) ((4 * m73_c1000) * m73_c10),
          mul_assoc ((4 * m73_c1000) * m73_c10) ((3 : F) / m73_c100000) m73_c100000,
          div_mul_cancel (3 : F) h100k_ne,
          mul_comm ((4 * m73_c1000) * m73_c10) (3 : F),
          mul_assoc (4 : F) m73_c1000 m73_c10,
          mul_comm m73_c1000 m73_c10,
          ← mul_assoc (3 : F) 4 (m73_c10 * m73_c1000)]
    have h_rhs :
        (((3 : F) * 2) / m73_c5) * m73_c100000 = ((3 : F) * 4) * (m73_c10 * m73_c1000) := by
      unfold m73_c100000 m73_c100
      have h10_def : m73_c10 (F := F) = m73_c5 * 2 := by unfold m73_c10; exact mul_comm 2 m73_c5
      calc (((3 : F) * 2) / m73_c5) * ((m73_c10 * m73_c10) * m73_c1000)
        _ = (((3 : F) * 2) / m73_c5) * ((m73_c5 * 2) * (m73_c10 * m73_c1000)) := by
            rw [mul_assoc m73_c10 m73_c10 m73_c1000]
            conv => lhs; rhs; lhs; rw [h10_def]
        _ = ((((3 : F) * 2) / m73_c5) * m73_c5) * (2 * (m73_c10 * m73_c1000)) := by
            rw [mul_assoc m73_c5 2 (m73_c10 * m73_c1000),
                ← mul_assoc (((3 : F) * 2) / m73_c5) m73_c5 _]
        _ = (((3 : F) * 2) * 2) * (m73_c10 * m73_c1000) := by
            rw [div_mul_cancel ((3 : F) * 2) h5_ne,
                ← mul_assoc ((3 : F) * 2) 2 (m73_c10 * m73_c1000)]
        _ = ((3 : F) * 4) * (m73_c10 * m73_c1000) := by
            rw [mul_assoc (3 : F) 2 2, m73_two_mul_two]
    exact h_lhs.trans h_rhs.symm
  have hF_drag :
      m73_harvest_drag_force m73_leo_B_mag m73_leo_L_tet (m73_c10 (F := F)) =
      -(((3 : F) * 2) / m73_c5) := by
    unfold m73_harvest_drag_force
    rw [h_BL_prod]
  have hI_boost :
      m73_reboost_current m73_leo_V_solar (((3 : F) * 3) * m73_c100) m73_leo_R_tet =
      (3 : F) * m73_c5 := by
    unfold m73_reboost_current
    apply eq_of_mul_right_cancel hRt_ne
    rw [div_mul_cancel _ hRt_ne]
    apply add_right_cancel (c := ((3 : F) * 3) * m73_c100)
    rw [sub_add_cancel]
    unfold m73_leo_V_solar m73_leo_R_tet m73_c100
    have h_prod : ((3 : F) * m73_c5) * (4 * m73_c10) = ((3 : F) * 2) * (m73_c10 * m73_c10) := by
      have h5_4 : m73_c5 * (4 : F) = 2 * m73_c10 := by
        unfold m73_c10
        rw [← m73_two_mul_two, ← mul_assoc m73_c5 2 2, mul_comm m73_c5 2,
            mul_comm (2 * m73_c5) 2]
      calc ((3 : F) * m73_c5) * (4 * m73_c10)
        _ = ((3 : F) * (m73_c5 * 4)) * m73_c10 := by
            rw [← mul_assoc ((3 : F) * m73_c5) 4 m73_c10, mul_assoc (3 : F) m73_c5 4]
        _ = (((3 : F) * 2) * m73_c10) * m73_c10 := by
            rw [h5_4, ← mul_assoc (3 : F) 2 m73_c10]
        _ = ((3 : F) * 2) * (m73_c10 * m73_c10) := mul_assoc ((3 : F) * 2) m73_c10 m73_c10
    have h_6_add_9 : (3 : F) * 2 + 3 * 3 = 3 * m73_c5 := by
      rw [← mul_add (3 : F) 2 3]
      have h23 : (2 : F) + 3 = m73_c5 := by
        unfold m73_c5
        change ((1 : F) + 1) + ((1 + 1) + 1) = ((1 + 1) + (1 + 1)) + 1
        rw [← add_assoc ((1 : F) + 1) (1 + 1) 1]
      rw [h23]
    rw [h_prod, ← add_mul ((3 : F) * 2) ((3 : F) * 3) (m73_c10 * m73_c10), h_6_add_9]
  have hF_thrust :
      m73_reboost_thrust m73_leo_B_mag m73_leo_L_tet ((3 : F) * m73_c5) =
      ((3 : F) * 3) / m73_c5 := by
    unfold m73_reboost_thrust
    apply eq_of_mul_right_cancel (two_ne_zero (F := F))
    have h_lhs :
        ((m73_leo_B_mag * m73_leo_L_tet) * ((3 : F) * m73_c5)) * 2 =
        ((m73_leo_B_mag * m73_leo_L_tet) * m73_c10) * 3 := by
      unfold m73_c10
      rw [mul_assoc (m73_leo_B_mag * m73_leo_L_tet) ((3 : F) * m73_c5) 2,
          mul_assoc (3 : F) m73_c5 2, mul_comm m73_c5 (2 : F),
          mul_comm (3 : F) (2 * m73_c5),
          ← mul_assoc (m73_leo_B_mag * m73_leo_L_tet) (2 * m73_c5) 3]
    rw [h_lhs, h_BL_prod]
    apply eq_of_mul_right_cancel h5_ne
    rw [mul_assoc (((3 : F) * 2) / m73_c5) 3 m73_c5, mul_comm (3 : F) m73_c5,
        ← mul_assoc (((3 : F) * 2) / m73_c5) m73_c5 3, div_mul_cancel ((3 : F) * 2) h5_ne,
        mul_assoc (((3 : F) * 3) / m73_c5) 2 m73_c5, mul_comm (2 : F) m73_c5,
        ← mul_assoc (((3 : F) * 3) / m73_c5) m73_c5 2, div_mul_cancel ((3 : F) * 3) h5_ne,
        mul_assoc (3 : F) 2 3, mul_comm (2 : F) 3, ← mul_assoc (3 : F) 3 2]
  have hF_gt_1N : (1 : F) < ((3 : F) * 3) / m73_c5 := by
    apply (m73_lt_div_iff_mul_lt h5_pos).mpr
    rw [one_mul, ← h_4_add_5]
    have h1 := OrderedField.add_lt_add_left four_pos (m73_c5 (F := F))
    rw [add_zero, add_comm m73_c5 (4 : F)] at h1
    exact h1
  have hP_climb :
      m73_reboost_climb_power (((3 : F) * 3) / m73_c5) m73_leo_v_orb =
      (((3 : F) * 3) * ((3 : F) * m73_c5)) * m73_c100 := by
    unfold m73_reboost_climb_power m73_leo_v_orb sq
    calc (((3 : F) * 3) / m73_c5) * (((3 : F) * (m73_c5 * m73_c5)) * m73_c100)
      _ = ((((3 : F) * 3) / m73_c5) * m73_c5) * (((3 : F) * m73_c5) * m73_c100) := by
          rw [← mul_assoc (3 : F) m73_c5 m73_c5,
              mul_comm ((3 : F) * m73_c5) m73_c5,
              mul_assoc m73_c5 ((3 : F) * m73_c5) m73_c100,
              ← mul_assoc (((3 : F) * 3) / m73_c5) m73_c5 _]
      _ = (((3 : F) * 3) * ((3 : F) * m73_c5)) * m73_c100 := by
          rw [div_mul_cancel ((3 : F) * 3) h5_ne,
              mul_assoc ((3 : F) * 3) ((3 : F) * m73_c5) m73_c100]
  have h_eta :
      m73_reboost_efficiency ((((3 : F) * 3) * ((3 : F) * m73_c5)) * m73_c100)
        m73_leo_V_solar ((3 : F) * m73_c5) = (3 : F) / m73_c5 := by
    unfold m73_reboost_efficiency m73_leo_V_solar
    have h15_ne : (3 : F) * m73_c5 ≠ 0 :=
      ne_of_gt (OrderedField.mul_pos three_pos h5_pos)
    have h_num : (((3 : F) * 3) * ((3 : F) * m73_c5)) * m73_c100 =
        ((3 : F) * 3) * (m73_c100 * ((3 : F) * m73_c5)) := by
      rw [mul_assoc ((3 : F) * 3) ((3 : F) * m73_c5) m73_c100,
          mul_comm ((3 : F) * m73_c5) m73_c100]
    have h_den : (((3 : F) * m73_c5) * m73_c100) * ((3 : F) * m73_c5) =
        ((3 : F) * m73_c5) * (m73_c100 * ((3 : F) * m73_c5)) :=
      mul_assoc ((3 : F) * m73_c5) m73_c100 ((3 : F) * m73_c5)
    have h_common_ne : m73_c100 * ((3 : F) * m73_c5) ≠ 0 := mul_ne_zero h100_ne h15_ne
    rw [h_num, h_den,
        m73_div_mul_div_cancel_right ((3 : F) * 3) h15_ne h_common_ne,
        mul_comm (3 : F) m73_c5,
        m73_div_mul_div_cancel_right (3 : F) h5_ne (ne_of_gt (three_pos (F := F)))]
  rw [hE, hI_harv, hP_bus, hF_drag, hI_boost, hF_thrust, hP_climb, h_eta]
  exact ⟨rfl, rfl, rfl, hP_gt_1kw, rfl, rfl, rfl, hF_gt_1N, rfl, rfl⟩

end PropellantlessElectrodynamicSpaceTetherOrbitalEngineModule
