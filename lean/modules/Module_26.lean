/-! ## Module 26: Universal Quantum-Electro-Thermo-Mechanical & 2D Radiative Network Conservation & Clausius Second Law -/

section UniversalQuantumElectroThermoMechanicalNetworkModule

variable {F : Type u} [OrderedField F]

/-- Right-commutativity of addition `(a + b) + c = (a + c) + b` over `OrderedField F`. -/
private theorem uqetm_add_right_comm (a b c : F) : (a + b) + c = (a + c) + b := by
  rw [add_assoc a b c, add_comm b c, ← add_assoc a c b]

/-- Non-negative quotient `0 ≤ a / b` for `0 ≤ a` and `0 < b` over `OrderedField F`. -/
private theorem uqetm_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) :
    (0 : F) ≤ a / b := by
  rw [div_eq_mul_inv]
  exact mul_nonneg ha (le_of_lt (inv_pos hb))

/-- Algebraic difference-of-squares factorization `(a + b) * (a - b) = sq a - sq b`. -/
private theorem uqetm_mul_sum_sub_eq_sq_sub (a b : F) :
    (a + b) * (a - b) = sq a - sq b := by
  unfold sq
  calc (a + b) * (a - b)
    _ = a * (a - b) + b * (a - b) := add_mul a b (a - b)
    _ = (a * a - a * b) + (b * a - b * b) := by rw [mul_sub, mul_sub]
    _ = (a * a - a * b) + (a * b - b * b) := by rw [mul_comm b a]
    _ = a * a - b * b := sub_add_sub_cancel (a * a) (a * b) (b * b)

/-- Cross-domain Lorentz-Maxwell cancellation shift identity:
    `((X + WL) - WM) + WE = X + ((WE + WL) - WM)`. -/
theorem uqetm_lorentz_maxwell_shift (X WL WM WE : F) :
    ((X + WL) - WM) + WE = X + ((WE + WL) - WM) := by
  rw [sub_eq_add_neg (X + WL) WM,
      sub_eq_add_neg (WE + WL) WM,
      uqetm_add_right_comm (X + WL) (-WM) WE,
      add_assoc X WL WE,
      add_comm WL WE,
      add_assoc X (WE + WL) (-WM)]

/-- Subsystem mechanical-dissipation merge identity:
    `((A + QEJ) + QMC) + (DEM + QVIS) = ((A + DEM) + (QEJ + QVIS)) + QMC`. -/
theorem uqetm_merge_mech_diss (A QEJ QMC DEM QVIS : F) :
    ((A + QEJ) + QMC) + (DEM + QVIS) = ((A + DEM) + (QEJ + QVIS)) + QMC := by
  rw [← add_assoc ((A + QEJ) + QMC) DEM QVIS,
      uqetm_add_right_comm (A + QEJ) QMC DEM,
      uqetm_add_right_comm ((A + QEJ) + DEM) QMC QVIS,
      uqetm_add_right_comm A QEJ DEM,
      add_assoc (A + DEM) QEJ QVIS]

/-- Subsystem reversible magnetocaloric cancellation identity:
    `(B + ((DUTH - QMC) + QSINK)) + QMC = (B + DUTH) + QSINK`. -/
theorem uqetm_cancel_magnetocaloric (B DUTH QMC QSINK : F) :
    (B + ((DUTH - QMC) + QSINK)) + QMC = (B + DUTH) + QSINK := by
  rw [add_assoc B ((DUTH - QMC) + QSINK) QMC,
      uqetm_add_right_comm (DUTH - QMC) QSINK QMC,
      sub_add_cancel DUTH QMC,
      ← add_assoc B DUTH QSINK]

/-- Concrete MEMS parallel-plate variable-gap electrostatic stored energy
    `U_MEMS(q, x) = (inv2EpsA * x) * q^2` (`inv2EpsA = 1 / (2 * ε * A)` and gap `x`). -/
def uqetmMemsCapEnergy (inv2EpsA x q : F) : F :=
  (inv2EpsA * x) * sq q

/-- Exact two-state MEMS variable-gap secant branch voltage
    `v_bar_MEMS = (inv2EpsA * ((x1 + x0) / 2)) * (q1 + q0)`. -/
def uqetmMemsCapVBar (inv2EpsA x0 x1 q0 q1 : F) : F :=
  (inv2EpsA * ((x1 + x0) / 2)) * (q1 + q0)

/-- Attractive Maxwell electrostatic gap force magnitude
    `f_Maxwell = inv2EpsA * ((q1^2 + q0^2) / 2) ≥ 0` (pulling plates toward smaller gap `x`,
    exerting mechanical gap force `- f_Maxwell`). -/
def uqetmMemsMaxwellForce (inv2EpsA q0 q1 : F) : F :=
  inv2EpsA * ((sq q1 + sq q0) / 2)

/-- Unconditional non-negativity of the attractive Maxwell electrostatic gap force magnitude. -/
theorem uqetm_mems_maxwell_force_nonneg {inv2EpsA : F} (q0 q1 : F)
    (hEps : (0 : F) ≤ inv2EpsA) :
    (0 : F) ≤ uqetmMemsMaxwellForce inv2EpsA q0 q1 := by
  unfold uqetmMemsMaxwellForce
  exact mul_nonneg hEps (uqetm_div_nonneg (add_nonneg (sq_nonneg q1) (sq_nonneg q0)) two_pos)

/-- Exact two-variable `(q, x)` discrete-gradient identity for a MEMS variable-gap electrostatic
    transducer (`ΔU_MEMS = v_bar * Δq + f_Maxwell * Δx`, with zero truncation error). -/
theorem uqetm_mems_cap_discrete_gradient (inv2EpsA x0 x1 q0 q1 : F) :
    uqetmMemsCapEnergy inv2EpsA x1 q1 - uqetmMemsCapEnergy inv2EpsA x0 q0 =
      uqetmMemsCapVBar inv2EpsA x0 x1 q0 q1 * (q1 - q0) +
      uqetmMemsMaxwellForce inv2EpsA q0 q1 * (x1 - x0) := by
  unfold uqetmMemsCapEnergy uqetmMemsCapVBar uqetmMemsMaxwellForce
  calc (inv2EpsA * x1) * sq q1 - (inv2EpsA * x0) * sq q0
    _ = inv2EpsA * (x1 * sq q1 - x0 * sq q0) := by
        rw [mul_assoc inv2EpsA x1 (sq q1), mul_assoc inv2EpsA x0 (sq q0), ← mul_sub]
    _ = inv2EpsA * (((x1 + x0) / 2) * (sq q1 - sq q0) +
                    (x1 - x0) * ((sq q1 + sq q0) / 2)) := by
        rw [bilinear_midpoint_diff x0 x1 (sq q0) (sq q1)]
    _ = ((inv2EpsA * ((x1 + x0) / 2)) * (q1 + q0)) * (q1 - q0) +
        (inv2EpsA * ((sq q1 + sq q0) / 2)) * (x1 - x0) := by
        rw [← uqetm_mul_sum_sub_eq_sq_sub q1 q0,
            mul_add inv2EpsA,
            ← mul_assoc inv2EpsA ((x1 + x0) / 2) ((q1 + q0) * (q1 - q0)),
            ← mul_assoc (inv2EpsA * ((x1 + x0) / 2)) (q1 + q0) (q1 - q0),
            mul_comm (x1 - x0) ((sq q1 + sq q0) / 2),
            ← mul_assoc inv2EpsA ((sq q1 + sq q0) / 2) (x1 - x0)]

/-- Algebraic Padé-rational Cooper-pair Josephson phase potential
    `U_JJ(θ) = E_J * ((2 * θ^2) / (4 + θ^2))` approximating `E_J (1 - cos θ)` smoothly over any
    `OrderedField F` with `0 ≤ U_JJ(θ) < 2 E_J`. -/
def uqetmJosephsonPadeEnergy (EJ theta : F) : F :=
  EJ * ((2 * sq theta) / (4 + sq theta))

/-- Exact discrete-gradient Cooper-pair supercurrent for `uqetmJosephsonPadeEnergy`. -/
def uqetmJosephsonPadeSupercurrent (EJ phi0_red theta0 theta1 : F) : F :=
  (EJ * (((2 * 4) * (theta1 + theta0)) / ((4 + sq theta1) * (4 + sq theta0)))) / phi0_red

/-- Unconditional non-negativity `0 ≤ U_JJ(θ)` of the Cooper-pair Josephson phase energy. -/
theorem uqetm_josephson_pade_energy_nonneg {EJ : F} (theta : F) (hEJ : (0 : F) ≤ EJ) :
    (0 : F) ≤ uqetmJosephsonPadeEnergy EJ theta := by
  unfold uqetmJosephsonPadeEnergy
  have h_num : (0 : F) ≤ 2 * sq theta := mul_nonneg (le_of_lt two_pos) (sq_nonneg theta)
  have h_den : (0 : F) < 4 + sq theta := add_pos_of_pos_of_nonneg four_pos (sq_nonneg theta)
  exact mul_nonneg hEJ (uqetm_div_nonneg h_num h_den)

/-- Exact discrete-gradient law `U_JJ(θ₁) - U_JJ(θ₀) = i_JJ_sc * (φ₀_red * (θ₁ - θ₀))` for
    quantum Josephson Cooper-pair phase storage over any `OrderedField F`. -/
theorem uqetm_josephson_pade_discrete_gradient (EJ phi0_red theta0 theta1 : F)
    (hphi0 : phi0_red ≠ 0) :
    uqetmJosephsonPadeEnergy EJ theta1 - uqetmJosephsonPadeEnergy EJ theta0 =
      uqetmJosephsonPadeSupercurrent EJ phi0_red theta0 theta1 *
        (phi0_red * (theta1 - theta0)) := by
  unfold uqetmJosephsonPadeEnergy uqetmJosephsonPadeSupercurrent
  let D1 := (4 : F) + sq theta1
  let D0 := (4 : F) + sq theta0
  have hD1_ne : D1 ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg four_pos (sq_nonneg theta1))
  have hD0_ne : D0 ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg four_pos (sq_nonneg theta0))
  have hD_prod : D1 * D0 ≠ 0 := mul_ne_zero hD1_ne hD0_ne
  have h_phi_cancel :
      ((EJ * (((2 * 4) * (theta1 + theta0)) / (D1 * D0))) / phi0_red) *
        (phi0_red * (theta1 - theta0)) =
      EJ * ((((2 * 4) * (theta1 + theta0)) / (D1 * D0)) * (theta1 - theta0)) := by
    rw [← mul_assoc _ phi0_red (theta1 - theta0),
        div_mul_cancel _ hphi0,
        mul_assoc EJ _ (theta1 - theta0)]
  rw [h_phi_cancel, ← mul_sub EJ]
  have h_frac :
      (2 * sq theta1) / D1 - (2 * sq theta0) / D0 =
        (((2 * 4) * (theta1 + theta0)) / (D1 * D0)) * (theta1 - theta0) := by
    apply eq_of_mul_right_cancel hD_prod
    have h_lhs :
        ((2 * sq theta1) / D1 - (2 * sq theta0) / D0) * (D1 * D0) =
          (2 * 4) * (sq theta1 - sq theta0) := by
      calc ((2 * sq theta1) / D1 - (2 * sq theta0) / D0) * (D1 * D0)
        _ = ((2 * sq theta1) / D1) * (D1 * D0) - ((2 * sq theta0) / D0) * (D1 * D0) :=
            sub_mul _ _ _
        _ = (((2 * sq theta1) / D1) * D1) * D0 - (((2 * sq theta0) / D0) * D0) * D1 := by
            rw [← mul_assoc ((2 * sq theta1) / D1) D1 D0,
                mul_comm D1 D0,
                ← mul_assoc ((2 * sq theta0) / D0) D0 D1]
        _ = (2 * sq theta1) * (4 + sq theta0) - (2 * sq theta0) * (4 + sq theta1) := by
            rw [div_mul_cancel _ hD1_ne, div_mul_cancel _ hD0_ne]
        _ = ((2 * sq theta1) * 4 + (2 * sq theta1) * sq theta0) -
            ((2 * sq theta0) * 4 + (2 * sq theta0) * sq theta1) := by
            rw [mul_add, mul_add]
        _ = ((2 * sq theta1) * 4 - (2 * sq theta0) * 4) +
            ((2 * sq theta1) * sq theta0 - (2 * sq theta0) * sq theta1) := by
            rw [sub_add_sub_comm]
        _ = (2 * 4) * (sq theta1 - sq theta0) := by
            have h_cross : (2 * sq theta1) * sq theta0 = (2 * sq theta0) * sq theta1 := by
              rw [mul_assoc 2 (sq theta1) (sq theta0),
                  mul_comm (sq theta1) (sq theta0),
                  ← mul_assoc 2 (sq theta0) (sq theta1)]
            rw [h_cross, sub_self, add_zero,
                mul_assoc 2 (sq theta1) 4, mul_comm (sq theta1) 4, ← mul_assoc 2 4 (sq theta1),
                mul_assoc 2 (sq theta0) 4, mul_comm (sq theta0) 4, ← mul_assoc 2 4 (sq theta0),
                ← mul_sub (2 * 4)]
    have h_rhs :
        ((((2 * 4) * (theta1 + theta0)) / (D1 * D0)) * (theta1 - theta0)) * (D1 * D0) =
          (2 * 4) * (sq theta1 - sq theta0) := by
      calc ((((2 * 4) * (theta1 + theta0)) / (D1 * D0)) * (theta1 - theta0)) * (D1 * D0)
        _ = ((((2 * 4) * (theta1 + theta0)) / (D1 * D0)) * (D1 * D0)) * (theta1 - theta0) := by
            rw [mul_assoc _ (theta1 - theta0) (D1 * D0),
                mul_comm (theta1 - theta0) (D1 * D0),
                ← mul_assoc _ (D1 * D0) (theta1 - theta0)]
        _ = ((2 * 4) * (theta1 + theta0)) * (theta1 - theta0) := by
            rw [div_mul_cancel _ hD_prod]
        _ = (2 * 4) * (sq theta1 - sq theta0) := by
            rw [mul_assoc (2 * 4) (theta1 + theta0) (theta1 - theta0),
                uqetm_mul_sum_sub_eq_sq_sub theta1 theta0]
    exact h_lhs.trans h_rhs.symm
  rw [h_frac]

/-- Total conservative mechanical stored energy of translational/rotational mass `m_mech`,
    Hooke linear spring `k_hooke`, and quartic contact-bumper stop `k_bump`:
    `U_mech(v, x) = (m * v^2) / 2 + (k_hooke * (x - x_eq)^2) / 2 + (k_bump * ((x - x_eq)^2)^2) / 4`. -/
def uqetmMechKineticHookeBumperEnergy (m_mech k_hooke k_bump x_eq v x : F) : F :=
  ((m_mech * sq v) / 2 + (k_hooke * sq (x - x_eq)) / 2) +
  (k_bump * sq (sq (x - x_eq))) / 4

/-- Exact discrete-gradient restoring force for Hooke linear elasticity + quartic contact bumper. -/
def uqetmMechHookeBumperForceBar (k_hooke k_bump x_eq x0 x1 : F) : F :=
  k_hooke * (((x1 - x_eq) + (x0 - x_eq)) / 2) +
  (k_bump * ((sq (x1 - x_eq) + sq (x0 - x_eq)) * ((x1 - x_eq) + (x0 - x_eq)))) / 4

/-- Exact discrete-gradient mechanical conservation identity for translational/rotational kinetic
    energy + Hooke spring + quartic contact bumper at midpoint velocity `u_bar = (v1 + v0) / 2`. -/
theorem uqetm_mech_kinetic_hooke_bumper_grad (m_mech k_hooke k_bump x_eq v0 v1 x0 x1 : F) :
    uqetmMechKineticHookeBumperEnergy m_mech k_hooke k_bump x_eq v1 x1 -
    uqetmMechKineticHookeBumperEnergy m_mech k_hooke k_bump x_eq v0 x0 =
      (m_mech * (v1 - v0)) * ((v1 + v0) / 2) +
      uqetmMechHookeBumperForceBar k_hooke k_bump x_eq x0 x1 * (x1 - x0) := by
  unfold uqetmMechKineticHookeBumperEnergy uqetmMechHookeBumperForceBar
  let d1 := x1 - x_eq
  let d0 := x0 - x_eq
  have hd_sub : d1 - d0 = x1 - x0 := by
    show (x1 - x_eq) - (x0 - x_eq) = x1 - x0
    rw [sub_eq_add_neg (x1 - x_eq) (x0 - x_eq), neg_sub, sub_add_sub_cancel x1 x_eq x0]
  have h_kin : (m_mech * sq v1) / 2 - (m_mech * sq v0) / 2 =
               (m_mech * (v1 - v0)) * ((v1 + v0) / 2) :=
    midpoint_quadratic_diff m_mech v1 v0
  have h_hooke : (k_hooke * sq d1) / 2 - (k_hooke * sq d0) / 2 =
                 (k_hooke * ((d1 + d0) / 2)) * (x1 - x0) := by
    rw [midpoint_quadratic_diff k_hooke d1 d0, hd_sub,
        mul_assoc k_hooke (x1 - x0) ((d1 + d0) / 2),
        mul_comm (x1 - x0) ((d1 + d0) / 2),
        ← mul_assoc k_hooke ((d1 + d0) / 2) (x1 - x0)]
  have h4_ne : (4 : F) ≠ 0 := ne_of_gt four_pos
  have h_bump : (k_bump * sq (sq d1)) / 4 - (k_bump * sq (sq d0)) / 4 =
                ((k_bump * ((sq d1 + sq d0) * (d1 + d0))) / 4) * (x1 - x0) := by
    apply eq_of_mul_right_cancel h4_ne
    have h_bl : ((k_bump * sq (sq d1)) / 4 - (k_bump * sq (sq d0)) / 4) * 4 =
                k_bump * (sq (sq d1) - sq (sq d0)) := by
      rw [sub_mul, div_mul_cancel _ h4_ne, div_mul_cancel _ h4_ne, ← mul_sub]
    have h_br : (((k_bump * ((sq d1 + sq d0) * (d1 + d0))) / 4) * (x1 - x0)) * 4 =
                k_bump * (sq (sq d1) - sq (sq d0)) := by
      calc ((((k_bump * ((sq d1 + sq d0) * (d1 + d0))) / 4) * (x1 - x0)) * 4)
        _ = (((k_bump * ((sq d1 + sq d0) * (d1 + d0))) / 4) * 4) * (x1 - x0) := by
            rw [mul_assoc _ (x1 - x0) 4, mul_comm (x1 - x0) 4, ← mul_assoc _ 4 (x1 - x0)]
        _ = (k_bump * ((sq d1 + sq d0) * (d1 + d0))) * (d1 - d0) := by
            rw [div_mul_cancel _ h4_ne, hd_sub]
        _ = k_bump * ((sq d1 + sq d0) * ((d1 + d0) * (d1 - d0))) := by
            rw [mul_assoc k_bump _ (d1 - d0), mul_assoc (sq d1 + sq d0) (d1 + d0) (d1 - d0)]
        _ = k_bump * (sq (sq d1) - sq (sq d0)) := by
            rw [uqetm_mul_sum_sub_eq_sq_sub d1 d0,
                uqetm_mul_sum_sub_eq_sq_sub (sq d1) (sq d0)]
    exact h_bl.trans h_br.symm
  have h_sub_pair : ∀ a b c d : F, (a + b) - (c + d) = (a - c) + (b - d) :=
    fun a b c d => (sub_add_sub_comm a c b d).symm
  rw [h_sub_pair, h_sub_pair]
  change (((m_mech * sq v1) / 2 - (m_mech * sq v0) / 2) +
          ((k_hooke * sq d1) / 2 - (k_hooke * sq d0) / 2)) +
         ((k_bump * sq (sq d1)) / 4 - (k_bump * sq (sq d0)) / 4) =
         (m_mech * (v1 - v0)) * ((v1 + v0) / 2) +
         (k_hooke * ((d1 + d0) / 2) + (k_bump * ((sq d1 + sq d0) * (d1 + d0))) / 4) * (x1 - x0)
  rw [h_kin, h_hooke, h_bump,
      add_assoc ((m_mech * (v1 - v0)) * ((v1 + v0) / 2)) _ _,
      ← add_mul (k_hooke * ((d1 + d0) / 2))
                ((k_bump * ((sq d1 + sq d0) * (d1 + d0))) / 4)
                (x1 - x0)]

/-- First-principles 3-pin cochain projection (`uqetm_mosfet_three_pin_fubini_projection`) for
    `M` 3-terminal MOSFETs with arbitrary gate, drain, and source vertex pins
    `gatePin, drainPin, srcPin : Fin M → Fin V` and insulated-oxide terminal currents
    `(I_G = 0, I_D = iDS_bar m, I_S = -iDS_bar m)`:
    Proved purely by double-sum Fubini commutation (`finSum_comm`) and Kronecker delta collapse
    (`finSum_ite_eq`), reducing 3-pin nodal power identically to `∑_m (vD_m - vS_m) * iDS_m`. -/
theorem uqetm_mosfet_three_pin_fubini_projection {V M : Nat}
    (phi_mid : Fin V → F)
    (gatePin drainPin srcPin : Fin M → Fin V)
    (iDS_bar : Fin M → F)
    (iMos_pin : Fin V → F)
    (h_pin : ∀ v : Fin V,
      iMos_pin v = finSum M (fun m =>
        ((if v = gatePin m then mosfetIG else 0) +
         (if v = drainPin m then iDS_bar m else 0)) +
        (if v = srcPin m then -(iDS_bar m) else 0))) :
    finSum V (fun v => phi_mid v * iMos_pin v) =
      finSum M (fun m => (phi_mid (drainPin m) - phi_mid (srcPin m)) * iDS_bar m) ∧
    finSum M (fun m => phi_mid (gatePin m) * mosfetIG) = 0 := by
  refine ⟨cetm_mosfet_three_pin_fubini_projection phi_mid gatePin drainPin srcPin iDS_bar iMos_pin h_pin, ?_⟩
  have hz : ∀ m : Fin M, phi_mid (gatePin m) * mosfetIG = 0 := fun m => by
    unfold mosfetIG
    exact mul_zero _
  exact (finSum_congr hz).trans (finSum_zero M)

/-- Universal discrete Quantum-Electro-Thermo-Mechanical & 2D Radiative network step over
    `G : CircuitGraph V E`, unifying ALL 12 physical domains on an arbitrary graph from purely
    local KCL, Faraday, AC/DC Josephson, Lorentz/Maxwell electromechanical discrete-gradient,
    Newton mechanical, 2D Maxwell-Yee Poynting, and Fourier-calorimetry laws (ZERO postulated
    global First-Law or Second-Law identities!):
    1. Linear & nonlinear dielectric / MEMS variable-gap electric storage (`u_elec_0`, `u_elec_1`),
    2. Linear, saturating, Barkhausen, `T` multi-winding transformers, & Curie magnetothermal
       magnetic storage (`u_mag_0`, `u_mag_1`, `U_tx`, magnetocaloric exchange `q_mc e`),
    3. Quantum Josephson junction Cooper-pair tunneling phase storage (`u_jj_0 e`, `u_jj_1 e`)
       + normal quasiparticle tunneling dissipation (`G_jj_qp e * sq (coboundary G phi_mid e)`),
    4. Mechanical translational/rotational kinetic + elastic Hooke + contact-bumper storage
       (`u_mech_0 e`, `u_mech_1 e`, coupled via Lorentz back-EMF `K_BL e * u_mech_bar e` and
       Maxwell electrostatic gap force `- f_maxwell e * u_mech_bar e`) + viscous dashpot heating
       (`b_visc e * sq (u_mech_bar e)`) + external mechanical work (`F_mech_ext e * u_mech_bar e`),
    5. Ohmic/PTC/NTC `ThermoResistor`, `ShockleyDiode`, Barkhausen pinning, Bertotti eddy/excess,
       `M` 3-terminal `MOSFET` channels (3-pin Fubini projection), and `Memristor` branches,
    6. 2D Maxwell-Yee radiative plane storage (`uYee_0`, `uYee_1`) & perimeter radiation `0 ≤ Q_rad2d`,
    7. Coupled local thermal nodes receiving ALL 8 irreversible dissipation channels:
       `Q_total_diss e = Q_elec_diss e + dt * G_jj_qp e * sq (coboundary G phi_mid e) + dt * b_visc e * sq (u_mech_bar e)`
       with `C_th e * (T1 e - T0 e) - q_mc e + dt * (G_th e * (T_ln e - T_amb)) = Q_total_diss e`. -/
structure UniversalQETMStep {V E T M N_yee : Nat} (G : CircuitGraph V E) where
  dt             : F
  -- (1) Linear & nonlinear dielectric / MEMS variable-gap electric storage:
  q_elec_0       : Fin E → F
  q_elec_1       : Fin E → F
  u_elec_0       : Fin E → F
  u_elec_1       : Fin E → F
  f_maxwell      : Fin E → F
  -- (2) Linear, saturating, Barkhausen, multi-winding transformer, & Curie magnetic storage:
  phi_mag_0      : Fin E → F
  phi_mag_1      : Fin E → F
  u_mag_0        : Fin E → F
  u_mag_1        : Fin E → F
  q_hyst_step    : Fin E → F
  q_mc           : Fin E → F
  priEdge        : Fin T → Fin E
  secEdge        : Fin T → Fin E
  Phi_tx1        : Fin T → (F → F → F)
  Phi_tx2        : Fin T → (F → F → F)
  U_tx           : Fin T → (F → F → F)
  iTx1_0         : Fin T → F
  iTx1_1         : Fin T → F
  iTx2_0         : Fin T → F
  iTx2_1         : Fin T → F
  -- (3) Quantum Josephson junction Cooper-pair phase storage + quasiparticle tunneling:
  phi0_red       : F
  theta_jj_0     : Fin E → F
  theta_jj_1     : Fin E → F
  u_jj_0         : Fin E → F
  u_jj_1         : Fin E → F
  G_jj_qp        : Fin E → F
  -- (4) Mechanical translational/rotational kinetic + Hooke + bumper + Lorentz + Maxwell + dashpot:
  K_BL           : Fin E → F
  m_mech         : Fin E → F
  x_mech_0       : Fin E → F
  x_mech_1       : Fin E → F
  v_mech_0       : Fin E → F
  v_mech_1       : Fin E → F
  u_mech_bar     : Fin E → F
  f_restore_bar  : Fin E → F
  u_mech_0       : Fin E → F
  u_mech_1       : Fin E → F
  b_visc         : Fin E → F
  F_mech_ext     : Fin E → F
  -- (5) ThermoResistor, ShockleyDiode, Bertotti eddy/excess, 3-pin MOSFETs, & Memristors:
  R_th           : Fin E → F
  i_D            : Fin E → (F → F)
  G_eddy         : Fin E → F
  i_exc          : Fin E → (F → F)
  gatePin        : Fin M → Fin V
  dsEdge         : Fin M → Fin E
  F_ch           : Fin M → (F → F)
  R_mem_bar      : Fin E → (F → F → F)
  qM_0           : Fin E → F
  qM_1           : Fin E → F
  -- (6) 2D Maxwell-Yee radiative plane storage & outgoing perimeter wave radiation:
  uYee_0         : Fin N_yee → F
  uYee_1         : Fin N_yee → F
  Q_rad2d        : F
  -- (7) Coupled local thermal nodes (calorimetry + logarithmic-mean Fourier sink to T_amb):
  C_th           : Fin E → F
  G_th           : Fin E → F
  T_amb          : F
  T0             : Fin E → F
  T1             : Fin E → F
  T_ln           : Fin E → F
  Q_elec_diss    : Fin E → F
  Q_total_diss   : Fin E → F
  -- Step nodal midpoint potentials & branch/port currents:
  phi_mid        : Fin V → F
  iC_bar         : Fin E → F
  iR_bar         : Fin E → F
  iD_bar         : Fin E → F
  iL_bar         : Fin E → F
  vL_bar         : Fin E → F
  iEddy_bar      : Fin E → F
  iExc_bar       : Fin E → F
  iTx1_bar       : Fin T → F
  iTx2_bar       : Fin T → F
  vTx1_bar       : Fin T → F
  vTx2_bar       : Fin T → F
  iTx_bar        : Fin E → F
  vG_bar         : Fin M → F
  vD_bar         : Fin M → F
  vS_bar         : Fin M → F
  vDS_bar        : Fin M → F
  iDS_bar        : Fin M → F
  iMos_bar       : Fin E → F
  vM_bar         : Fin E → F
  iM_bar         : Fin E → F
  iJJ_sc_bar     : Fin E → F
  iJJ_qp_bar     : Fin E → F
  iMot_bar       : Fin E → F
  iYee_bar       : Fin E → F
  i_src          : Fin E → F
  i_bar          : Fin E → F
  -- Purely local constitutive, Faraday, Josephson, Newton, Poynting, & calorimetry equations:
  h_cap_step       : ∀ e : Fin E, q_elec_1 e - q_elec_0 e = dt * iC_bar e
  h_elec_mems_grad : ∀ e : Fin E,
    u_elec_1 e - u_elec_0 e =
      coboundary G phi_mid e * (q_elec_1 e - q_elec_0 e) +
      f_maxwell e * (x_mech_1 e - x_mech_0 e)
  h_ind_work       : ∀ e : Fin E,
    iL_bar e * (phi_mag_1 e - phi_mag_0 e) =
      ((u_mag_1 e - u_mag_0 e) + q_hyst_step e) + q_mc e
  h_ind_step       : ∀ e : Fin E, phi_mag_1 e - phi_mag_0 e = dt * vL_bar e
  h_eddy_bar       : ∀ e : Fin E, iEddy_bar e = G_eddy e * vL_bar e
  h_exc_bar        : ∀ e : Fin E, iExc_bar e = i_exc e (vL_bar e)
  h_ind_pot        : ∀ e : Fin E,
    vL_bar e = coboundary G phi_mid e ∨ (vL_bar e = 0 ∧ iL_bar e = 0 ∧ iExc_bar e = 0)
  h_iTx_edge       : ∀ e : Fin E,
    iTx_bar e = finSum T (fun t =>
      (if e = priEdge t then iTx1_bar t else 0) +
      (if e = secEdge t then iTx2_bar t else 0))
  h_vTx1_pot       : ∀ t : Fin T, vTx1_bar t = coboundary G phi_mid (priEdge t)
  h_vTx2_pot       : ∀ t : Fin T, vTx2_bar t = coboundary G phi_mid (secEdge t)
  h_tx1_step       : ∀ t : Fin T,
    Phi_tx1 t (iTx1_1 t) (iTx2_1 t) - Phi_tx1 t (iTx1_0 t) (iTx2_0 t) = dt * vTx1_bar t
  h_tx2_step       : ∀ t : Fin T,
    Phi_tx2 t (iTx1_1 t) (iTx2_1 t) - Phi_tx2 t (iTx1_0 t) (iTx2_0 t) = dt * vTx2_bar t
  h_tx_grad        : ∀ t : Fin T,
    iTx1_bar t * (Phi_tx1 t (iTx1_1 t) (iTx2_1 t) - Phi_tx1 t (iTx1_0 t) (iTx2_0 t)) +
    iTx2_bar t * (Phi_tx2 t (iTx1_1 t) (iTx2_1 t) - Phi_tx2 t (iTx1_0 t) (iTx2_0 t)) =
      U_tx t (iTx1_1 t) (iTx2_1 t) - U_tx t (iTx1_0 t) (iTx2_0 t)
  h_jj_ac_phase    : ∀ e : Fin E,
    phi0_red * (theta_jj_1 e - theta_jj_0 e) = dt * coboundary G phi_mid e
  h_jj_dc_grad     : ∀ e : Fin E,
    u_jj_1 e - u_jj_0 e = iJJ_sc_bar e * (phi0_red * (theta_jj_1 e - theta_jj_0 e))
  h_jj_qp_bar      : ∀ e : Fin E, iJJ_qp_bar e = G_jj_qp e * coboundary G phi_mid e
  h_lorentz_emf    : ∀ e : Fin E,
    coboundary G phi_mid e = K_BL e * u_mech_bar e ∨ iMot_bar e = 0
  h_mech_kin       : ∀ e : Fin E, x_mech_1 e - x_mech_0 e = dt * u_mech_bar e
  h_mech_grad      : ∀ e : Fin E,
    u_mech_1 e - u_mech_0 e =
      (m_mech e * (v_mech_1 e - v_mech_0 e)) * u_mech_bar e +
      f_restore_bar e * (x_mech_1 e - x_mech_0 e)
  h_mech_newton    : ∀ e : Fin E,
    (m_mech e * (v_mech_1 e - v_mech_0 e) + dt * f_restore_bar e) +
      dt * (b_visc e * u_mech_bar e) =
        dt * ((F_mech_ext e + K_BL e * iMot_bar e) - f_maxwell e)
  h_R_th_pos       : ∀ e : Fin E, (0 : F) < R_th e
  h_thermo_res     : ∀ e : Fin E, coboundary G phi_mid e = R_th e * iR_bar e ∨ iR_bar e = 0
  h_diode_bar      : ∀ e : Fin E, iD_bar e = i_D e (coboundary G phi_mid e)
  h_vG_pin         : ∀ m : Fin M, vG_bar m = phi_mid (gatePin m)
  h_vD_pin         : ∀ m : Fin M, vD_bar m = phi_mid (G.src (dsEdge m))
  h_vS_pin         : ∀ m : Fin M, vS_bar m = phi_mid (G.dst (dsEdge m))
  h_vDS_def        : ∀ m : Fin M, vDS_bar m = vD_bar m - vS_bar m
  h_mos_ids        : ∀ m : Fin M,
    iDS_bar m = F_ch m (vG_bar m - vS_bar m) - F_ch m (vG_bar m - vD_bar m)
  h_iMos_edge      : ∀ e : Fin E,
    iMos_bar e = finSum M (fun m => if e = dsEdge m then iDS_bar m else 0)
  h_mem_pot        : ∀ e : Fin E, vM_bar e = coboundary G phi_mid e
  h_mem_step       : ∀ e : Fin E, qM_1 e - qM_0 e = dt * iM_bar e
  h_mem_power      : ∀ e : Fin E,
    vM_bar e * iM_bar e = R_mem_bar e (qM_0 e) (qM_1 e) * sq (iM_bar e)
  h_yee2d_poynting :
    (finSum N_yee uYee_1 - finSum N_yee uYee_0) + Q_rad2d =
      dt * finSum E (fun e => coboundary G phi_mid e * iYee_bar e)
  h_rad2d_nonneg   : (0 : F) ≤ Q_rad2d
  h_elec_diss_def  : ∀ e : Fin E,
    Q_elec_diss e =
      ((((dt * (R_th e * sq (iR_bar e)) +
          dt * (coboundary G phi_mid e * i_D e (coboundary G phi_mid e))) +
         q_hyst_step e) +
        dt * (G_eddy e * sq (vL_bar e) + vL_bar e * i_exc e (vL_bar e))) +
       dt * finSum M (fun m => if e = dsEdge m then vDS_bar m * iDS_bar m else 0)) +
      dt * (R_mem_bar e (qM_0 e) (qM_1 e) * sq (iM_bar e))
  h_total_diss_def : ∀ e : Fin E,
    Q_total_diss e =
      (Q_elec_diss e + dt * (G_jj_qp e * sq (coboundary G phi_mid e))) +
      dt * (b_visc e * sq (u_mech_bar e))
  h_thermal_balance : ∀ e : Fin E,
    C_th e * (T1 e - T0 e) - q_mc e + dt * (G_th e * (T_ln e - T_amb)) = Q_total_diss e
  h_channel_sum    : ∀ e : Fin E,
    i_bar e =
      (((((((((((iC_bar e + iL_bar e) + iTx_bar e) + iYee_bar e) + iJJ_sc_bar e) +
              iR_bar e) + iD_bar e) + (iEddy_bar e + iExc_bar e)) +
            iMos_bar e) + iM_bar e) + iJJ_qp_bar e) + iMot_bar e) - i_src e
  h_continuity     : ∀ w : Fin V, divergence G i_bar w = 0

/-- Prefixed alias for `UniversalQETMStep`. -/
abbrev uqetmNetworkStep {V E T M N_yee : Nat} (G : CircuitGraph V E) :=
  UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G

/-- Total reversible classical electromagnetic stored energy across dielectric/MEMS capacitors,
    Curie-Barkhausen-saturating inductors, multi-winding transformers, and 2D Maxwell-Yee cells. -/
def uqetmStoredEM {E T N_yee : Nat}
    (u_elec u_mag : Fin E → F)
    (U_tx : Fin T → (F → F → F))
    (iTx1 iTx2 : Fin T → F)
    (uYee : Fin N_yee → F) : F :=
  ((finSum E u_elec + finSum E u_mag) +
   finSum T (fun t => U_tx t (iTx1 t) (iTx2 t))) +
  finSum N_yee uYee

/-- Total reversible quantum Josephson Cooper-pair tunneling phase energy `∑_e u_jj(e)`. -/
def uqetmStoredQuantumJJ {E : Nat} (u_jj : Fin E → F) : F :=
  finSum E u_jj

/-- Total reversible mechanical kinetic + Hooke + contact-bumper stored energy `∑_e u_mech(e)`. -/
def uqetmStoredMech {E : Nat} (u_mech : Fin E → F) : F :=
  finSum E u_mech

/-- Total internal thermal phonon energy across all coupled local thermal nodes `∑_e C_th(e) * T(e)`. -/
def uqetmStoredThermal {E : Nat} (C_th T_node : Fin E → F) : F :=
  finSum E (fun e => C_th e * T_node e)

def uqetmStepJoule {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  S.dt * finSum E (fun e => S.R_th e * sq (S.iR_bar e))

def uqetmStepDiodeDiss {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  S.dt * finSum E (fun e => coboundary G S.phi_mid e * S.i_D e (coboundary G S.phi_mid e))

def uqetmStepBarkhausen {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  finSum E S.q_hyst_step

def uqetmStepBertotti {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  S.dt * finSum E (fun e =>
    S.G_eddy e * sq (S.vL_bar e) + S.vL_bar e * S.i_exc e (S.vL_bar e))

def uqetmStepMosfetDiss {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  S.dt * finSum M (fun m => S.vDS_bar m * S.iDS_bar m)

def uqetmStepMemristorDiss {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  S.dt * finSum E (fun e => S.R_mem_bar e (S.qM_0 e) (S.qM_1 e) * sq (S.iM_bar e))

def uqetmStepElecDiss {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  ((((uqetmStepJoule S + uqetmStepDiodeDiss S) + uqetmStepBarkhausen S) +
     uqetmStepBertotti S) + uqetmStepMosfetDiss S) + uqetmStepMemristorDiss S

def uqetmStepJosephsonQPDiss {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  S.dt * finSum E (fun e => S.G_jj_qp e * sq (coboundary G S.phi_mid e))

def uqetmStepViscousDiss {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  S.dt * finSum E (fun e => S.b_visc e * sq (S.u_mech_bar e))

/-- Sum of all 8 network irreversible dissipation channels (Joule, Shockley diode, Barkhausen,
    Bertotti eddy/excess, 3-pin MOSFET, memristor, Josephson quasiparticle, mechanical viscous). -/
def uqetmTotalIrrevDiss {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  (uqetmStepElecDiss S + uqetmStepJosephsonQPDiss S) + uqetmStepViscousDiss S

def uqetmStepMagnetocaloric {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  finSum E S.q_mc

def uqetmStepLorentzWork {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  S.dt * finSum E (fun e => (S.K_BL e * S.iMot_bar e) * S.u_mech_bar e)

def uqetmStepMaxwellWork {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  S.dt * finSum E (fun e => S.f_maxwell e * S.u_mech_bar e)

def uqetmStepAmbientSink {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  S.dt * finSum E (fun e => S.G_th e * (S.T_ln e - S.T_amb))

def uqetmStepRad2D {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  S.Q_rad2d

def uqetmStepElecSourceWork {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  S.dt * finSum E (fun e => coboundary G S.phi_mid e * S.i_src e)

def uqetmStepMechExtWork {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  S.dt * finSum E (fun e => S.F_mech_ext e * S.u_mech_bar e)

/-- Total universe Clausius entropy production across all coupled electro-thermo-mechanical-quantum
    thermal nodes (including spin-lattice magnetocaloric exchange `-q_mc / T_ln`) and ambient bath. -/
def uqetmUniverseEntropyProd {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) : F :=
  finSum E (fun e =>
    (S.C_th e * (S.T1 e - S.T0 e) - S.q_mc e) / S.T_ln e +
    (S.dt * S.G_th e * (S.T_ln e - S.T_amb)) / S.T_amb)

/-- Exact aggregation of local node heat sources `∑_e Q_total_diss(e)` into all 8 global
    irreversible dissipation channels `uqetmTotalIrrevDiss S`. -/
theorem uqetm_total_diss_eq {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) :
    finSum E S.Q_total_diss = uqetmTotalIrrevDiss S := by
  have h_elec : finSum E S.Q_elec_diss = uqetmStepElecDiss S := by
    calc finSum E S.Q_elec_diss
      _ = finSum E (fun e =>
            ((((S.dt * (S.R_th e * sq (S.iR_bar e)) +
                S.dt * (coboundary G S.phi_mid e * S.i_D e (coboundary G S.phi_mid e))) +
               S.q_hyst_step e) +
              S.dt * (S.G_eddy e * sq (S.vL_bar e) + S.vL_bar e * S.i_exc e (S.vL_bar e))) +
             S.dt * finSum M (fun m => if e = S.dsEdge m then S.vDS_bar m * S.iDS_bar m else 0)) +
            S.dt * (S.R_mem_bar e (S.qM_0 e) (S.qM_1 e) * sq (S.iM_bar e))) :=
          finSum_congr S.h_elec_diss_def
      _ = ((((finSum E (fun e => S.dt * (S.R_th e * sq (S.iR_bar e))) +
              finSum E (fun e =>
                S.dt * (coboundary G S.phi_mid e * S.i_D e (coboundary G S.phi_mid e)))) +
             finSum E S.q_hyst_step) +
            finSum E (fun e =>
              S.dt * (S.G_eddy e * sq (S.vL_bar e) + S.vL_bar e * S.i_exc e (S.vL_bar e)))) +
           finSum E (fun e => S.dt * finSum M (fun m =>
             if e = S.dsEdge m then S.vDS_bar m * S.iDS_bar m else 0))) +
          finSum E (fun e => S.dt * (S.R_mem_bar e (S.qM_0 e) (S.qM_1 e) * sq (S.iM_bar e))) := by
          rw [finSum_add, finSum_add, finSum_add, finSum_add, finSum_add]
      _ = uqetmStepElecDiss S := by
          unfold uqetmStepElecDiss uqetmStepJoule uqetmStepDiodeDiss uqetmStepBarkhausen
                 uqetmStepBertotti uqetmStepMosfetDiss uqetmStepMemristorDiss
          rw [← mul_finSum E S.dt (fun e => S.R_th e * sq (S.iR_bar e)),
              ← mul_finSum E S.dt (fun e =>
                  coboundary G S.phi_mid e * S.i_D e (coboundary G S.phi_mid e)),
              ← mul_finSum E S.dt (fun e =>
                  S.G_eddy e * sq (S.vL_bar e) + S.vL_bar e * S.i_exc e (S.vL_bar e)),
              cetm_mosfet_edge_diss_sum S.dt S.dsEdge S.vDS_bar S.iDS_bar,
              ← mul_finSum E S.dt (fun e => S.R_mem_bar e (S.qM_0 e) (S.qM_1 e) * sq (S.iM_bar e))]
  calc finSum E S.Q_total_diss
    _ = finSum E (fun e =>
          (S.Q_elec_diss e + S.dt * (S.G_jj_qp e * sq (coboundary G S.phi_mid e))) +
          S.dt * (S.b_visc e * sq (S.u_mech_bar e))) :=
        finSum_congr S.h_total_diss_def
    _ = (finSum E S.Q_elec_diss +
         finSum E (fun e => S.dt * (S.G_jj_qp e * sq (coboundary G S.phi_mid e)))) +
        finSum E (fun e => S.dt * (S.b_visc e * sq (S.u_mech_bar e))) := by
        rw [finSum_add, finSum_add]
    _ = uqetmTotalIrrevDiss S := by
        unfold uqetmTotalIrrevDiss uqetmStepJosephsonQPDiss uqetmStepViscousDiss
        rw [h_elec,
            ← mul_finSum E S.dt (fun e => S.G_jj_qp e * sq (coboundary G S.phi_mid e)),
            ← mul_finSum E S.dt (fun e => S.b_visc e * sq (S.u_mech_bar e))]

/-- Pointwise non-negativity `0 ≤ Q_elec_diss e` of the 6 classical electrical dissipation channels. -/
theorem uqetm_elec_diss_node_nonneg {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
    (hdt    : (0 : F) ≤ S.dt)
    (hD     : ∀ e : Fin E, IsDriftDiffusionDiode (S.i_D e))
    (hB     : ∀ e : Fin E, (0 : F) ≤ S.q_hyst_step e)
    (hGeddy : ∀ e : Fin E, (0 : F) ≤ S.G_eddy e)
    (hExc   : ∀ e : Fin E, ∀ v : F, (0 : F) ≤ v * S.i_exc e v)
    (hMos   : ∀ m : Fin M, ∀ u1 u2 : F, u1 < u2 → S.F_ch m u1 < S.F_ch m u2)
    (hMem   : ∀ e : Fin E, (0 : F) ≤ S.R_mem_bar e (S.qM_0 e) (S.qM_1 e))
    (e : Fin E) :
    (0 : F) ≤ S.Q_elec_diss e := by
  rw [S.h_elec_diss_def e]
  have hJ : (0 : F) ≤ S.dt * (S.R_th e * sq (S.iR_bar e)) :=
    mul_nonneg hdt (mul_nonneg (le_of_lt (S.h_R_th_pos e)) (sq_nonneg (S.iR_bar e)))
  have hDiode : (0 : F) ≤ S.dt * (coboundary G S.phi_mid e * S.i_D e (coboundary G S.phi_mid e)) :=
    mul_nonneg hdt (diode_nonneg_power (hD e) (coboundary G S.phi_mid e))
  have hBark : (0 : F) ≤ S.q_hyst_step e := hB e
  have hBert :
      (0 : F) ≤ S.dt * (S.G_eddy e * sq (S.vL_bar e) + S.vL_bar e * S.i_exc e (S.vL_bar e)) :=
    mul_nonneg hdt
      (add_nonneg (mul_nonneg (hGeddy e) (sq_nonneg (S.vL_bar e))) (hExc e (S.vL_bar e)))
  have hMosE :
      (0 : F) ≤ S.dt * finSum M (fun m => if e = S.dsEdge m then S.vDS_bar m * S.iDS_bar m else 0) := by
    apply mul_nonneg hdt
    apply finSum_nonneg M
    intro m
    cases (inferInstance : Decidable (e = S.dsEdge m)) with
    | isTrue h =>
      rw [if_pos h, S.h_vDS_def m, S.h_mos_ids m]
      exact mosfet_drift_sheet_channel_power_nonneg (hMos m) (S.vG_bar m) (S.vD_bar m) (S.vS_bar m)
    | isFalse h =>
      rw [if_neg h]
      exact le_refl 0
  have hMemE : (0 : F) ≤ S.dt * (S.R_mem_bar e (S.qM_0 e) (S.qM_1 e) * sq (S.iM_bar e)) :=
    mul_nonneg hdt (mul_nonneg (hMem e) (sq_nonneg (S.iM_bar e)))
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg hJ hDiode) hBark) hBert) hMosE) hMemE

/-- Pointwise non-negativity `0 ≤ Q_total_diss e` of all 8 local irreversible dissipation channels
    (electrical + Josephson quasiparticle + mechanical viscous dashpot) at every thermal node `e`. -/
theorem uqetm_total_diss_node_nonneg {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
    (hdt     : (0 : F) ≤ S.dt)
    (hD      : ∀ e : Fin E, IsDriftDiffusionDiode (S.i_D e))
    (hB      : ∀ e : Fin E, (0 : F) ≤ S.q_hyst_step e)
    (hGeddy  : ∀ e : Fin E, (0 : F) ≤ S.G_eddy e)
    (hExc    : ∀ e : Fin E, ∀ v : F, (0 : F) ≤ v * S.i_exc e v)
    (hMos    : ∀ m : Fin M, ∀ u1 u2 : F, u1 < u2 → S.F_ch m u1 < S.F_ch m u2)
    (hMem    : ∀ e : Fin E, (0 : F) ≤ S.R_mem_bar e (S.qM_0 e) (S.qM_1 e))
    (hG_jj   : ∀ e : Fin E, (0 : F) ≤ S.G_jj_qp e)
    (hb_visc : ∀ e : Fin E, (0 : F) ≤ S.b_visc e)
    (e : Fin E) :
    (0 : F) ≤ S.Q_total_diss e := by
  rw [S.h_total_diss_def e]
  have hE := uqetm_elec_diss_node_nonneg S hdt hD hB hGeddy hExc hMos hMem e
  have hQP : (0 : F) ≤ S.dt * (S.G_jj_qp e * sq (coboundary G S.phi_mid e)) :=
    mul_nonneg hdt (mul_nonneg (hG_jj e) (sq_nonneg (coboundary G S.phi_mid e)))
  have hVisc : (0 : F) ≤ S.dt * (S.b_visc e * sq (S.u_mech_bar e)) :=
    mul_nonneg hdt (mul_nonneg (hb_visc e) (sq_nonneg (S.u_mech_bar e)))
  exact add_nonneg (add_nonneg hE hQP) hVisc

/-- **Electro-Quantum-Radiative Subsystem Balance (`uqetm_electro_quantum_subsystem_balance`)**:
    Derived strictly from `emergent_faraday_tellegen` (`divergence G i_bar = 0`), Fubini 2-port
    transformer and 3-pin MOSFET projections, AC/DC Josephson discrete-gradient laws, Lorentz
    motional back-EMF, MEMS variable-gap electrostatic gradient, and 2D Maxwell-Yee Poynting balance:
    `((((((E_EM_1 - E_EM_0) + (E_QuantumJJ_1 - E_QuantumJJ_0)) + (Q_ElecDiss + Q_JJ_QP)) + Q_Magnetocaloric) + W_Lorentz) - W_Maxwell) + Q_Rad2D = W_ElecSource`. -/
theorem uqetm_electro_quantum_subsystem_balance {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) :
    (((((((uqetmStoredEM S.u_elec_1 S.u_mag_1 S.U_tx S.iTx1_1 S.iTx2_1 S.uYee_1 -
           uqetmStoredEM S.u_elec_0 S.u_mag_0 S.U_tx S.iTx1_0 S.iTx2_0 S.uYee_0) +
          (uqetmStoredQuantumJJ S.u_jj_1 - uqetmStoredQuantumJJ S.u_jj_0)) +
         (uqetmStepElecDiss S + uqetmStepJosephsonQPDiss S)) +
        uqetmStepMagnetocaloric S) +
       uqetmStepLorentzWork S) -
      uqetmStepMaxwellWork S) +
     uqetmStepRad2D S) = uqetmStepElecSourceWork S := by
  have h_tellegen :
      dot (coboundary G S.phi_mid) S.i_bar + dot (fun _ => (0 : F)) S.i_bar = 0 :=
    emergent_faraday_tellegen G S.phi_mid (coboundary G S.phi_mid) (fun _ => (0 : F))
      S.i_bar S.h_continuity (fun e => (sub_zero (coboundary G S.phi_mid e)).symm)
  have h_zero_dphi : dot (fun _ => (0 : F)) S.i_bar = 0 := by
    unfold dot
    calc finSum E (fun e => (0 : F) * S.i_bar e)
      _ = finSum E (fun _ => (0 : F)) := finSum_congr (fun e => zero_mul (S.i_bar e))
      _ = 0 := finSum_zero E
  rw [h_zero_dphi, add_zero] at h_tellegen
  have h_orth : S.dt * dot (coboundary G S.phi_mid) S.i_bar = 0 := by
    rw [h_tellegen, mul_zero]
  have h_cap_mems :
      (finSum E S.u_elec_1 - finSum E S.u_elec_0) - uqetmStepMaxwellWork S =
        finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iC_bar e)) := by
    unfold uqetmStepMaxwellWork
    rw [mul_finSum E S.dt (fun e => S.f_maxwell e * S.u_mech_bar e),
        ← finSum_sub, ← finSum_sub]
    apply finSum_congr
    intro e
    rw [S.h_elec_mems_grad e, S.h_cap_step e, S.h_mech_kin e,
        ← mul_assoc (coboundary G S.phi_mid e) S.dt (S.iC_bar e),
        mul_comm (coboundary G S.phi_mid e) S.dt,
        mul_assoc S.dt (coboundary G S.phi_mid e) (S.iC_bar e),
        ← mul_assoc (S.f_maxwell e) S.dt (S.u_mech_bar e),
        mul_comm (S.f_maxwell e) S.dt,
        mul_assoc S.dt (S.f_maxwell e) (S.u_mech_bar e),
        add_sub_cancel]
  have h_ind_diff :
      ((finSum E S.u_mag_1 - finSum E S.u_mag_0) + uqetmStepBarkhausen S) +
      uqetmStepMagnetocaloric S =
        finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iL_bar e)) := by
    unfold uqetmStepBarkhausen uqetmStepMagnetocaloric
    rw [← finSum_sub, ← finSum_add, ← finSum_add]
    apply finSum_congr
    intro e
    rw [← S.h_ind_work e, S.h_ind_step e]
    cases S.h_ind_pot e with
    | inl hv =>
      rw [hv, ← mul_assoc (S.iL_bar e) S.dt (coboundary G S.phi_mid e),
          mul_comm (S.iL_bar e) S.dt, mul_assoc S.dt (S.iL_bar e) (coboundary G S.phi_mid e),
          mul_comm (S.iL_bar e) (coboundary G S.phi_mid e)]
    | inr h0 =>
      rw [h0.2.1, zero_mul, mul_zero, mul_zero]
  have h_tx_diff :
      finSum T (fun t => S.U_tx t (S.iTx1_1 t) (S.iTx2_1 t)) -
      finSum T (fun t => S.U_tx t (S.iTx1_0 t) (S.iTx2_0 t)) =
        finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iTx_bar e)) := by
    calc finSum T (fun t => S.U_tx t (S.iTx1_1 t) (S.iTx2_1 t)) -
         finSum T (fun t => S.U_tx t (S.iTx1_0 t) (S.iTx2_0 t))
      _ = finSum T (fun t =>
            S.dt * (S.vTx1_bar t * S.iTx1_bar t + S.vTx2_bar t * S.iTx2_bar t)) := by
          rw [← finSum_sub]
          apply finSum_congr
          intro t
          rw [← S.h_tx_grad t, S.h_tx1_step t, S.h_tx2_step t, mul_add,
              ← mul_assoc (S.iTx1_bar t) S.dt (S.vTx1_bar t),
              mul_comm (S.iTx1_bar t) S.dt,
              mul_assoc S.dt (S.iTx1_bar t) (S.vTx1_bar t),
              mul_comm (S.iTx1_bar t) (S.vTx1_bar t),
              ← mul_assoc (S.iTx2_bar t) S.dt (S.vTx2_bar t),
              mul_comm (S.iTx2_bar t) S.dt,
              mul_assoc S.dt (S.iTx2_bar t) (S.vTx2_bar t),
              mul_comm (S.iTx2_bar t) (S.vTx2_bar t)]
      _ = S.dt * finSum T (fun t =>
            S.vTx1_bar t * S.iTx1_bar t + S.vTx2_bar t * S.iTx2_bar t) :=
          (mul_finSum T S.dt _).symm
      _ = S.dt * finSum E (fun e => coboundary G S.phi_mid e * S.iTx_bar e) := by
          rw [← unified_tx_edge_to_port_power G S.phi_mid S.priEdge S.secEdge
                S.iTx1_bar S.iTx2_bar S.vTx1_bar S.vTx2_bar S.iTx_bar
                S.h_iTx_edge S.h_vTx1_pot S.h_vTx2_pot]
      _ = finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iTx_bar e)) :=
          mul_finSum E S.dt _
  have h_yee_diff :
      (finSum N_yee S.uYee_1 - finSum N_yee S.uYee_0) + uqetmStepRad2D S =
        finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iYee_bar e)) := by
    unfold uqetmStepRad2D
    rw [S.h_yee2d_poynting, mul_finSum E S.dt]
  have h_jj_sc_diff :
      uqetmStoredQuantumJJ S.u_jj_1 - uqetmStoredQuantumJJ S.u_jj_0 =
        finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iJJ_sc_bar e)) := by
    unfold uqetmStoredQuantumJJ
    rw [← finSum_sub]
    apply finSum_congr
    intro e
    rw [S.h_jj_dc_grad e, S.h_jj_ac_phase e,
        ← mul_assoc (S.iJJ_sc_bar e) S.dt (coboundary G S.phi_mid e),
        mul_comm (S.iJJ_sc_bar e) S.dt,
        mul_assoc S.dt (S.iJJ_sc_bar e) (coboundary G S.phi_mid e),
        mul_comm (S.iJJ_sc_bar e) (coboundary G S.phi_mid e)]
  have h_res_sum :
      uqetmStepJoule S =
        finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iR_bar e)) := by
    unfold uqetmStepJoule
    rw [mul_finSum E S.dt]
    apply finSum_congr
    intro e
    cases S.h_thermo_res e with
    | inl hv =>
      unfold sq
      rw [hv, mul_assoc (S.R_th e) (S.iR_bar e) (S.iR_bar e)]
    | inr hi0 =>
      unfold sq
      rw [hi0, mul_zero (0 : F), mul_zero (S.R_th e), mul_zero (coboundary G S.phi_mid e), mul_zero S.dt]
  have h_diode_sum :
      uqetmStepDiodeDiss S =
        finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iD_bar e)) := by
    unfold uqetmStepDiodeDiss
    rw [mul_finSum E S.dt]
    apply finSum_congr
    intro e
    rw [S.h_diode_bar e]
  have h_bertotti_sum :
      uqetmStepBertotti S =
        finSum E (fun e => S.dt * (coboundary G S.phi_mid e * (S.iEddy_bar e + S.iExc_bar e))) := by
    unfold uqetmStepBertotti
    rw [mul_finSum E S.dt]
    apply finSum_congr
    intro e
    cases S.h_ind_pot e with
    | inl hv =>
      have heddy : S.vL_bar e * S.iEddy_bar e = S.G_eddy e * sq (S.vL_bar e) := by
        unfold sq
        rw [S.h_eddy_bar e, ← mul_assoc, mul_comm (S.vL_bar e) (S.G_eddy e), mul_assoc]
      rw [← hv, mul_add (S.vL_bar e), heddy, S.h_exc_bar e]
    | inr h0 =>
      have heddy0 : S.iEddy_bar e = 0 := by
        rw [S.h_eddy_bar e, h0.1, mul_zero]
      unfold sq
      rw [h0.1, heddy0, h0.2.2, mul_zero, mul_zero, zero_mul, add_zero, mul_zero, mul_zero, mul_zero]
  have h_mos_sum :
      uqetmStepMosfetDiss S =
        finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iMos_bar e)) := by
    unfold uqetmStepMosfetDiss
    have h_vds_cob : ∀ m : Fin M, S.vDS_bar m = coboundary G S.phi_mid (S.dsEdge m) := by
      intro m
      rw [S.h_vDS_def m, S.h_vD_pin m, S.h_vS_pin m]
      rfl
    rw [← unified_mosfet_edge_to_channel_power G S.phi_mid S.dsEdge
          S.iDS_bar S.vDS_bar S.iMos_bar S.h_iMos_edge h_vds_cob,
        mul_finSum E S.dt]
  have h_mem_sum :
      uqetmStepMemristorDiss S =
        finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iM_bar e)) := by
    unfold uqetmStepMemristorDiss
    rw [mul_finSum E S.dt]
    apply finSum_congr
    intro e
    rw [← S.h_mem_power e, S.h_mem_pot e]
  have h_jj_qp_sum :
      uqetmStepJosephsonQPDiss S =
        finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iJJ_qp_bar e)) := by
    unfold uqetmStepJosephsonQPDiss
    rw [mul_finSum E S.dt]
    apply finSum_congr
    intro e
    unfold sq
    rw [S.h_jj_qp_bar e,
        ← mul_assoc (coboundary G S.phi_mid e) (S.G_jj_qp e) (coboundary G S.phi_mid e),
        mul_comm (coboundary G S.phi_mid e) (S.G_jj_qp e),
        mul_assoc (S.G_jj_qp e) (coboundary G S.phi_mid e) (coboundary G S.phi_mid e)]
  have h_lorentz_sum :
      uqetmStepLorentzWork S =
        finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iMot_bar e)) := by
    unfold uqetmStepLorentzWork
    rw [mul_finSum E S.dt]
    apply finSum_congr
    intro e
    cases S.h_lorentz_emf e with
    | inl hv =>
      rw [hv,
          mul_assoc (S.K_BL e) (S.u_mech_bar e) (S.iMot_bar e),
          mul_comm (S.u_mech_bar e) (S.iMot_bar e),
          ← mul_assoc (S.K_BL e) (S.iMot_bar e) (S.u_mech_bar e)]
    | inr hi0 =>
      rw [hi0, mul_zero (S.K_BL e), zero_mul (S.u_mech_bar e),
          mul_zero (coboundary G S.phi_mid e), mul_zero S.dt]
  have h_branch : ∀ e : Fin E,
      S.dt * (coboundary G S.phi_mid e * S.i_bar e) =
        (((((((((((S.dt * (coboundary G S.phi_mid e * S.iC_bar e) +
                   S.dt * (coboundary G S.phi_mid e * S.iL_bar e)) +
                  S.dt * (coboundary G S.phi_mid e * S.iTx_bar e)) +
                 S.dt * (coboundary G S.phi_mid e * S.iYee_bar e)) +
                S.dt * (coboundary G S.phi_mid e * S.iJJ_sc_bar e)) +
               S.dt * (coboundary G S.phi_mid e * S.iR_bar e)) +
              S.dt * (coboundary G S.phi_mid e * S.iD_bar e)) +
             S.dt * (coboundary G S.phi_mid e * (S.iEddy_bar e + S.iExc_bar e))) +
            S.dt * (coboundary G S.phi_mid e * S.iMos_bar e)) +
           S.dt * (coboundary G S.phi_mid e * S.iM_bar e)) +
          S.dt * (coboundary G S.phi_mid e * S.iJJ_qp_bar e)) +
         S.dt * (coboundary G S.phi_mid e * S.iMot_bar e)) -
        S.dt * (coboundary G S.phi_mid e * S.i_src e) := by
    intro e
    rw [S.h_channel_sum e,
        mul_sub, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add,
        mul_add, mul_add, mul_add, mul_add, mul_add,
        mul_sub, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add,
        mul_add, mul_add, mul_add, mul_add, mul_add]
  have h_zero_expand :
      (((((((((((finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iC_bar e)) +
                 finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iL_bar e))) +
                finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iTx_bar e))) +
               finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iYee_bar e))) +
              finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iJJ_sc_bar e))) +
             finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iR_bar e))) +
            finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iD_bar e))) +
           finSum E (fun e => S.dt * (coboundary G S.phi_mid e * (S.iEddy_bar e + S.iExc_bar e)))) +
          finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iMos_bar e))) +
         finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iM_bar e))) +
        finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iJJ_qp_bar e))) +
       finSum E (fun e => S.dt * (coboundary G S.phi_mid e * S.iMot_bar e))) -
      uqetmStepElecSourceWork S = 0 := by
    rw [← h_orth]
    unfold dot uqetmStepElecSourceWork
    rw [mul_finSum E S.dt (fun e => coboundary G S.phi_mid e * S.i_src e),
        mul_finSum E S.dt (fun e => coboundary G S.phi_mid e * S.i_bar e),
        ← finSum_add, ← finSum_add, ← finSum_add, ← finSum_add, ← finSum_add, ← finSum_add,
        ← finSum_add, ← finSum_add, ← finSum_add, ← finSum_add, ← finSum_add, ← finSum_sub]
    exact (finSum_congr h_branch).symm
  have h_eq := sub_eq_zero_iff.mp h_zero_expand
  rw [← h_cap_mems, ← h_ind_diff, ← h_tx_diff, ← h_yee_diff, ← h_jj_sc_diff,
      ← h_res_sum, ← h_diode_sum, ← h_bertotti_sum, ← h_mos_sum, ← h_mem_sum,
      ← h_jj_qp_sum, ← h_lorentz_sum] at h_eq
  unfold uqetmStoredEM uqetmStepElecDiss
  have h_sub_pair : ∀ a b c d : F, (a + b) - (c + d) = (a - c) + (b - d) :=
    fun a b c d => (sub_add_sub_comm a c b d).symm
  rw [h_sub_pair, h_sub_pair, h_sub_pair]
  let DU_C   := finSum E S.u_elec_1 - finSum E S.u_elec_0
  let DU_L   := finSum E S.u_mag_1 - finSum E S.u_mag_0
  let DU_T   := finSum T (fun t => S.U_tx t (S.iTx1_1 t) (S.iTx2_1 t)) -
                finSum T (fun t => S.U_tx t (S.iTx1_0 t) (S.iTx2_0 t))
  let DU_Y   := finSum N_yee S.uYee_1 - finSum N_yee S.uYee_0
  let DU_JJ  := uqetmStoredQuantumJJ S.u_jj_1 - uqetmStoredQuantumJJ S.u_jj_0
  let QJ     := uqetmStepJoule S
  let QD     := uqetmStepDiodeDiss S
  let QB     := uqetmStepBarkhausen S
  let QBE    := uqetmStepBertotti S
  let QMOS   := uqetmStepMosfetDiss S
  let QMEM   := uqetmStepMemristorDiss S
  let QQP    := uqetmStepJosephsonQPDiss S
  let QMC    := uqetmStepMagnetocaloric S
  let WLOR   := uqetmStepLorentzWork S
  let WMAX   := uqetmStepMaxwellWork S
  let QRAD   := uqetmStepRad2D S
  show (((((((((DU_C + DU_L) + DU_T) + DU_Y) + DU_JJ) +
             ((((((QJ + QD) + QB) + QBE) + QMOS) + QMEM) + QQP)) + QMC) + WLOR) - WMAX) + QRAD) =
       uqetmStepElecSourceWork S
  have h_head :
      ((((DU_C - WMAX) + ((DU_L + QB) + QMC)) + DU_T) + (DU_Y + QRAD)) + DU_JJ =
        ((((((((DU_C + DU_L) + DU_T) + DU_Y) + DU_JJ) + QB) + QMC) - WMAX) + QRAD) := by
    have h1 : (DU_C - WMAX) + ((DU_L + QB) + QMC) =
              (((DU_C + DU_L) + QB) + QMC) - WMAX := by
      rw [sub_eq_add_neg DU_C WMAX, sub_eq_add_neg _ WMAX,
          uqetm_add_right_comm DU_C (-WMAX) ((DU_L + QB) + QMC),
          ← add_assoc DU_C (DU_L + QB) QMC,
          ← add_assoc DU_C DU_L QB]
    have h_sub_sh : ∀ x y z : F, (x - y) + z = (x + z) - y := by
      intro x y z
      rw [sub_eq_add_neg x y, sub_eq_add_neg (x + z) y, uqetm_add_right_comm x (-y) z]
    rw [h1, h_sub_sh, h_sub_sh, h_sub_sh]
    rw [← add_assoc ((((DU_C + DU_L) + QB) + QMC) + DU_T) DU_Y QRAD,
        uqetm_add_right_comm (((((DU_C + DU_L) + QB) + QMC) + DU_T) + DU_Y) QRAD DU_JJ,
        h_sub_sh _ WMAX QRAD]
    have h_inner :
        (((((DU_C + DU_L) + QB) + QMC) + DU_T) + DU_Y) + DU_JJ =
          (((((DU_C + DU_L) + DU_T) + DU_Y) + DU_JJ) + QB) + QMC := by
      rw [uqetm_add_right_comm ((DU_C + DU_L) + QB) QMC DU_T,
          uqetm_add_right_comm (((DU_C + DU_L) + QB) + DU_T) QMC DU_Y,
          uqetm_add_right_comm ((((DU_C + DU_L) + QB) + DU_T) + DU_Y) QMC DU_JJ,
          uqetm_add_right_comm (DU_C + DU_L) QB DU_T,
          uqetm_add_right_comm ((DU_C + DU_L) + DU_T) QB DU_Y,
          uqetm_add_right_comm (((DU_C + DU_L) + DU_T) + DU_Y) QB DU_JJ]
    rw [h_inner]
  have h_sub_sh : ∀ x y z : F, (x - y) + z = (x + z) - y := by
    intro x y z
    rw [sub_eq_add_neg x y, sub_eq_add_neg (x + z) y, uqetm_add_right_comm x (-y) z]
  have h_lhs_align :
      (((((((((DU_C - WMAX) + ((DU_L + QB) + QMC)) + DU_T) + (DU_Y + QRAD)) + DU_JJ) +
            QJ) + QD) + QBE) + QMOS) + QMEM + QQP + WLOR =
        (((((((((DU_C + DU_L) + DU_T) + DU_Y) + DU_JJ) +
              ((((((QJ + QD) + QB) + QBE) + QMOS) + QMEM) + QQP)) + QMC) + WLOR) - WMAX) + QRAD) := by
    rw [h_head]
    let B0 := (((DU_C + DU_L) + DU_T) + DU_Y) + DU_JJ
    change ((((((((((B0 + QB) + QMC) - WMAX) + QRAD) + QJ) + QD) + QBE) + QMOS) + QMEM) + QQP) + WLOR =
           (((((B0 + ((((((QJ + QD) + QB) + QBE) + QMOS) + QMEM) + QQP)) + QMC) + WLOR) - WMAX) + QRAD)
    rw [uqetm_add_right_comm (((B0 + QB) + QMC) - WMAX) QRAD QJ,
        uqetm_add_right_comm ((((B0 + QB) + QMC) - WMAX) + QJ) QRAD QD,
        uqetm_add_right_comm (((((B0 + QB) + QMC) - WMAX) + QJ) + QD) QRAD QBE,
        uqetm_add_right_comm ((((((B0 + QB) + QMC) - WMAX) + QJ) + QD) + QBE) QRAD QMOS,
        uqetm_add_right_comm (((((((B0 + QB) + QMC) - WMAX) + QJ) + QD) + QBE) + QMOS) QRAD QMEM,
        uqetm_add_right_comm ((((((((B0 + QB) + QMC) - WMAX) + QJ) + QD) + QBE) + QMOS) + QMEM) QRAD QQP,
        uqetm_add_right_comm (((((((((B0 + QB) + QMC) - WMAX) + QJ) + QD) + QBE) + QMOS) + QMEM) + QQP) QRAD WLOR]
    rw [h_sub_sh ((B0 + QB) + QMC) WMAX QJ,
        h_sub_sh (((B0 + QB) + QMC) + QJ) WMAX QD,
        h_sub_sh ((((B0 + QB) + QMC) + QJ) + QD) WMAX QBE,
        h_sub_sh (((((B0 + QB) + QMC) + QJ) + QD) + QBE) WMAX QMOS,
        h_sub_sh ((((((B0 + QB) + QMC) + QJ) + QD) + QBE) + QMOS) WMAX QMEM,
        h_sub_sh (((((((B0 + QB) + QMC) + QJ) + QD) + QBE) + QMOS) + QMEM) WMAX QQP,
        h_sub_sh ((((((((B0 + QB) + QMC) + QJ) + QD) + QBE) + QMOS) + QMEM) + QQP) WMAX WLOR]
    have h_diss_ord :
        ((((((((B0 + QB) + QMC) + QJ) + QD) + QBE) + QMOS) + QMEM) + QQP) =
          (B0 + ((((((QJ + QD) + QB) + QBE) + QMOS) + QMEM) + QQP)) + QMC := by
      rw [uqetm_add_right_comm (B0 + QB) QMC QJ,
          uqetm_add_right_comm ((B0 + QB) + QJ) QMC QD,
          uqetm_add_right_comm (((B0 + QB) + QJ) + QD) QMC QBE,
          uqetm_add_right_comm ((((B0 + QB) + QJ) + QD) + QBE) QMC QMOS,
          uqetm_add_right_comm (((((B0 + QB) + QJ) + QD) + QBE) + QMOS) QMC QMEM,
          uqetm_add_right_comm ((((((B0 + QB) + QJ) + QD) + QBE) + QMOS) + QMEM) QMC QQP]
      rw [uqetm_add_right_comm B0 QB QJ,
          uqetm_add_right_comm (B0 + QJ) QB QD,
          add_assoc B0 QJ QD,
          add_assoc B0 (QJ + QD) QB,
          add_assoc B0 ((QJ + QD) + QB) QBE,
          add_assoc B0 (((QJ + QD) + QB) + QBE) QMOS,
          add_assoc B0 ((((QJ + QD) + QB) + QBE) + QMOS) QMEM,
          add_assoc B0 (((((QJ + QD) + QB) + QBE) + QMOS) + QMEM) QQP]
    rw [h_diss_ord]
  rw [← h_lhs_align]
  exact h_eq

/-- **Mechanical Translational/Rotational Subsystem Balance (`uqetm_mechanical_subsystem_balance`)**:
    Derived strictly from Newton's Second Law (`h_mech_newton`), kinematic velocity step
    (`h_mech_kin`), and kinetic + Hooke + contact-bumper discrete-gradient storage (`h_mech_grad`):
    `(E_Mech_1 - E_Mech_0) + Q_Viscous = (W_MechExt + W_Lorentz) - W_Maxwell`. -/
theorem uqetm_mechanical_subsystem_balance {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) :
    (uqetmStoredMech S.u_mech_1 - uqetmStoredMech S.u_mech_0) + uqetmStepViscousDiss S =
      (uqetmStepMechExtWork S + uqetmStepLorentzWork S) - uqetmStepMaxwellWork S := by
  unfold uqetmStoredMech uqetmStepViscousDiss uqetmStepMechExtWork
         uqetmStepLorentzWork uqetmStepMaxwellWork
  rw [mul_finSum E S.dt (fun e => S.b_visc e * sq (S.u_mech_bar e)),
      mul_finSum E S.dt (fun e => S.F_mech_ext e * S.u_mech_bar e),
      mul_finSum E S.dt (fun e => (S.K_BL e * S.iMot_bar e) * S.u_mech_bar e),
      mul_finSum E S.dt (fun e => S.f_maxwell e * S.u_mech_bar e),
      ← finSum_sub, ← finSum_add, ← finSum_add, ← finSum_sub]
  apply finSum_congr
  intro e
  have h_newt := congrArg (fun z => z * S.u_mech_bar e) (S.h_mech_newton e)
  have h_lhs :
      ((S.m_mech e * (S.v_mech_1 e - S.v_mech_0 e) + S.dt * S.f_restore_bar e) +
       S.dt * (S.b_visc e * S.u_mech_bar e)) * S.u_mech_bar e =
        (S.u_mech_1 e - S.u_mech_0 e) + S.dt * (S.b_visc e * sq (S.u_mech_bar e)) := by
    have h_rest :
        (S.dt * S.f_restore_bar e) * S.u_mech_bar e =
          S.f_restore_bar e * (S.x_mech_1 e - S.x_mech_0 e) := by
      rw [mul_comm S.dt (S.f_restore_bar e),
          mul_assoc (S.f_restore_bar e) S.dt (S.u_mech_bar e),
          ← S.h_mech_kin e]
    unfold sq
    rw [add_mul, add_mul, h_rest, ← S.h_mech_grad e,
        mul_assoc S.dt (S.b_visc e * S.u_mech_bar e) (S.u_mech_bar e),
        mul_assoc (S.b_visc e) (S.u_mech_bar e) (S.u_mech_bar e)]
  have h_rhs :
      (S.dt * ((S.F_mech_ext e + S.K_BL e * S.iMot_bar e) - S.f_maxwell e)) * S.u_mech_bar e =
        (S.dt * (S.F_mech_ext e * S.u_mech_bar e) +
         S.dt * ((S.K_BL e * S.iMot_bar e) * S.u_mech_bar e)) -
        S.dt * (S.f_maxwell e * S.u_mech_bar e) := by
    rw [mul_assoc S.dt _ (S.u_mech_bar e),
        sub_mul, add_mul, mul_sub S.dt, mul_add S.dt]
  exact h_lhs.symm.trans (h_newt.trans h_rhs)

/-- **Thermal Subsystem Calorimetry-Fourier Balance (`uqetm_thermal_calorimetry_balance`)**:
    Summing the local calorimetry-Fourier balances across all `E` coupled thermal nodes yields
    `((U_Thermal_1 - U_Thermal_0) - Q_Magnetocaloric) + Q_AmbientSink = Q_TotalIrrevDiss`. -/
theorem uqetm_thermal_calorimetry_balance {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) :
    ((uqetmStoredThermal S.C_th S.T1 - uqetmStoredThermal S.C_th S.T0) -
     uqetmStepMagnetocaloric S) +
    uqetmStepAmbientSink S = uqetmTotalIrrevDiss S := by
  rw [← uqetm_total_diss_eq S]
  unfold uqetmStoredThermal uqetmStepMagnetocaloric uqetmStepAmbientSink
  have h_dU :
      finSum E (fun e => S.C_th e * S.T1 e) - finSum E (fun e => S.C_th e * S.T0 e) =
        finSum E (fun e => S.C_th e * (S.T1 e - S.T0 e)) := by
    rw [← finSum_sub]
    exact finSum_congr (fun e => (mul_sub (S.C_th e) (S.T1 e) (S.T0 e)).symm)
  rw [h_dU,
      mul_finSum E S.dt (fun e => S.G_th e * (S.T_ln e - S.T_amb)),
      ← finSum_sub, ← finSum_add]
  exact finSum_congr S.h_thermal_balance

/-- **Theorem 26.1 (`universal_qetm_first_law_conservation`)**:
    From raw KCL (`emergent_faraday_tellegen`), branch/Josephson/Lorentz/MEMS discrete-gradient
    laws, Newton mechanical balances, 2D Maxwell-Yee discrete Poynting balance, and local
    calorimetry-Fourier balances ALONE (with ZERO postulated global energy laws!), ALL internal
    cross-domain couplings:
    - Lorentz motional power `± K_BL * i * u`,
    - Maxwell electrostatic actuator work `± F_Maxwell * u`,
    - Curie magnetocaloric spin-lattice work `± q_mc`, and
    - ALL 8 irreversible dissipation channels (Joule, diode, Barkhausen, Bertotti, 3-pin MOSFET,
      memristor, Josephson quasiparticle, and mechanical viscous dashpot) transferring into thermal nodes
    cancel **identically**, yielding exact universal First-Law conservation for EVERY `dt`:
    `(E_EM_1 + E_QuantumJJ_1 + E_Mech_1 + U_Thermal_1) - (E_EM_0 + E_QuantumJJ_0 + E_Mech_0 + U_Thermal_0) + Q_AmbientSink + Q_Rad2D = W_ElecSource + W_MechExt`! -/
theorem universal_qetm_first_law_conservation {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G) :
    (uqetmStoredEM S.u_elec_1 S.u_mag_1 S.U_tx S.iTx1_1 S.iTx2_1 S.uYee_1 +
     uqetmStoredQuantumJJ S.u_jj_1 +
     uqetmStoredMech S.u_mech_1 +
     uqetmStoredThermal S.C_th S.T1) -
    (uqetmStoredEM S.u_elec_0 S.u_mag_0 S.U_tx S.iTx1_0 S.iTx2_0 S.uYee_0 +
     uqetmStoredQuantumJJ S.u_jj_0 +
     uqetmStoredMech S.u_mech_0 +
     uqetmStoredThermal S.C_th S.T0) +
    uqetmStepAmbientSink S +
    uqetmStepRad2D S =
      uqetmStepElecSourceWork S + uqetmStepMechExtWork S := by
  let E_EM_1 := uqetmStoredEM S.u_elec_1 S.u_mag_1 S.U_tx S.iTx1_1 S.iTx2_1 S.uYee_1
  let E_EM_0 := uqetmStoredEM S.u_elec_0 S.u_mag_0 S.U_tx S.iTx1_0 S.iTx2_0 S.uYee_0
  let E_JJ_1 := uqetmStoredQuantumJJ S.u_jj_1
  let E_JJ_0 := uqetmStoredQuantumJJ S.u_jj_0
  let E_M_1  := uqetmStoredMech S.u_mech_1
  let E_M_0  := uqetmStoredMech S.u_mech_0
  let U_TH_1 := uqetmStoredThermal S.C_th S.T1
  let U_TH_0 := uqetmStoredThermal S.C_th S.T0
  let QEJ    := uqetmStepElecDiss S + uqetmStepJosephsonQPDiss S
  let QVIS   := uqetmStepViscousDiss S
  let QMC    := uqetmStepMagnetocaloric S
  let WLOR   := uqetmStepLorentzWork S
  let WMAX   := uqetmStepMaxwellWork S
  let QSINK  := uqetmStepAmbientSink S
  let QRAD   := uqetmStepRad2D S
  let WSRC   := uqetmStepElecSourceWork S
  let WMEXT  := uqetmStepMechExtWork S
  have h_eq_rad := congrArg (fun z => z + WMEXT) (uqetm_electro_quantum_subsystem_balance S)
  have h_mech : (E_M_1 - E_M_0) + QVIS = (WMEXT + WLOR) - WMAX :=
    uqetm_mechanical_subsystem_balance S
  have h_therm : ((U_TH_1 - U_TH_0) - QMC) + QSINK = QEJ + QVIS :=
    uqetm_thermal_calorimetry_balance S
  calc ((((((E_EM_1 + E_JJ_1) + E_M_1) + U_TH_1) -
          (((E_EM_0 + E_JJ_0) + E_M_0) + U_TH_0)) + QSINK) + QRAD)
    _ = ((((((E_EM_1 - E_EM_0) + (E_JJ_1 - E_JJ_0)) + (E_M_1 - E_M_0)) +
           (U_TH_1 - U_TH_0)) + QSINK) + QRAD) := by
        rw [sub_add_sub_comm E_EM_1 E_EM_0 E_JJ_1 E_JJ_0,
            sub_add_sub_comm (E_EM_1 + E_JJ_1) (E_EM_0 + E_JJ_0) E_M_1 E_M_0,
            sub_add_sub_comm ((E_EM_1 + E_JJ_1) + E_M_1) ((E_EM_0 + E_JJ_0) + E_M_0) U_TH_1 U_TH_0]
    _ = ((((((E_EM_1 - E_EM_0) + (E_JJ_1 - E_JJ_0)) + (E_M_1 - E_M_0)) +
           (((U_TH_1 - U_TH_0) - QMC) + QSINK)) + QMC) + QRAD) := by
        rw [uqetm_cancel_magnetocaloric
              (((E_EM_1 - E_EM_0) + (E_JJ_1 - E_JJ_0)) + (E_M_1 - E_M_0))
              (U_TH_1 - U_TH_0) QMC QSINK]
    _ = ((((((E_EM_1 - E_EM_0) + (E_JJ_1 - E_JJ_0)) + (E_M_1 - E_M_0)) +
           (QEJ + QVIS)) + QMC) + QRAD) := by
        rw [h_therm]
    _ = (((((E_EM_1 - E_EM_0) + (E_JJ_1 - E_JJ_0)) + QEJ) + QMC) +
          ((E_M_1 - E_M_0) + QVIS)) + QRAD := by
        rw [uqetm_merge_mech_diss
              ((E_EM_1 - E_EM_0) + (E_JJ_1 - E_JJ_0))
              QEJ QMC (E_M_1 - E_M_0) QVIS]
    _ = (((((E_EM_1 - E_EM_0) + (E_JJ_1 - E_JJ_0)) + QEJ) + QMC) +
          ((WMEXT + WLOR) - WMAX)) + QRAD := by
        rw [h_mech]
    _ = (((((((((E_EM_1 - E_EM_0) + (E_JJ_1 - E_JJ_0)) + QEJ) + QMC) + WLOR) - WMAX) +
           QRAD) + WMEXT)) := by
        rw [← uqetm_lorentz_maxwell_shift
              ((((E_EM_1 - E_EM_0) + (E_JJ_1 - E_JJ_0)) + QEJ) + QMC)
              WLOR WMAX WMEXT,
            uqetm_add_right_comm _ WMEXT QRAD]
    _ = WSRC + WMEXT := h_eq_rad

/-- **Theorem 26.2 (`universal_qetm_isolated_adiabatic_invariance`)**:
    When `i_src = 0`, `F_mech_ext = 0`, and `G_th = 0` (isolated adiabatic enclosure):
    1. Exact radiative invariance holds:
       `(E_EM_1 + E_QuantumJJ_1 + E_Mech_1 + U_Thermal_1) + Q_Rad2D = E_EM_0 + E_QuantumJJ_0 + E_Mech_0 + U_Thermal_0`,
    2. Since `0 ≤ Q_Rad2D`, total internal Quantum-Electro-Thermo-Mechanical energy is
       unconditionally non-increasing (`E_Total_1 ≤ E_Total_0`, and identically conserved when
       `Q_Rad2D = 0`)! -/
theorem universal_qetm_isolated_adiabatic_invariance {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
    (h_no_elec_src : ∀ e : Fin E, S.i_src e = 0)
    (h_no_mech_ext : ∀ e : Fin E, S.F_mech_ext e = 0)
    (h_adiabatic   : ∀ e : Fin E, S.G_th e = 0) :
    ((uqetmStoredEM S.u_elec_1 S.u_mag_1 S.U_tx S.iTx1_1 S.iTx2_1 S.uYee_1 +
      uqetmStoredQuantumJJ S.u_jj_1 +
      uqetmStoredMech S.u_mech_1 +
      uqetmStoredThermal S.C_th S.T1) +
     uqetmStepRad2D S =
       uqetmStoredEM S.u_elec_0 S.u_mag_0 S.U_tx S.iTx1_0 S.iTx2_0 S.uYee_0 +
       uqetmStoredQuantumJJ S.u_jj_0 +
       uqetmStoredMech S.u_mech_0 +
       uqetmStoredThermal S.C_th S.T0) ∧
    ((uqetmStoredEM S.u_elec_1 S.u_mag_1 S.U_tx S.iTx1_1 S.iTx2_1 S.uYee_1 +
      uqetmStoredQuantumJJ S.u_jj_1 +
      uqetmStoredMech S.u_mech_1 +
      uqetmStoredThermal S.C_th S.T1) ≤
       uqetmStoredEM S.u_elec_0 S.u_mag_0 S.U_tx S.iTx1_0 S.iTx2_0 S.uYee_0 +
       uqetmStoredQuantumJJ S.u_jj_0 +
       uqetmStoredMech S.u_mech_0 +
       uqetmStoredThermal S.C_th S.T0) := by
  let E1 := uqetmStoredEM S.u_elec_1 S.u_mag_1 S.U_tx S.iTx1_1 S.iTx2_1 S.uYee_1 +
            uqetmStoredQuantumJJ S.u_jj_1 +
            uqetmStoredMech S.u_mech_1 +
            uqetmStoredThermal S.C_th S.T1
  let E0 := uqetmStoredEM S.u_elec_0 S.u_mag_0 S.U_tx S.iTx1_0 S.iTx2_0 S.uYee_0 +
            uqetmStoredQuantumJJ S.u_jj_0 +
            uqetmStoredMech S.u_mech_0 +
            uqetmStoredThermal S.C_th S.T0
  have h_src0 : uqetmStepElecSourceWork S = 0 := by
    unfold uqetmStepElecSourceWork
    have h0 : finSum E (fun e => coboundary G S.phi_mid e * S.i_src e) = 0 := by
      calc finSum E (fun e => coboundary G S.phi_mid e * S.i_src e)
        _ = finSum E (fun _ => (0 : F)) := finSum_congr (fun e => by rw [h_no_elec_src e, mul_zero])
        _ = 0 := finSum_zero E
    rw [h0, mul_zero]
  have h_mech0 : uqetmStepMechExtWork S = 0 := by
    unfold uqetmStepMechExtWork
    have h0 : finSum E (fun e => S.F_mech_ext e * S.u_mech_bar e) = 0 := by
      calc finSum E (fun e => S.F_mech_ext e * S.u_mech_bar e)
        _ = finSum E (fun _ => (0 : F)) := finSum_congr (fun e => by rw [h_no_mech_ext e, zero_mul])
        _ = 0 := finSum_zero E
    rw [h0, mul_zero]
  have h_sink0 : uqetmStepAmbientSink S = 0 := by
    unfold uqetmStepAmbientSink
    have h0 : finSum E (fun e => S.G_th e * (S.T_ln e - S.T_amb)) = 0 := by
      calc finSum E (fun e => S.G_th e * (S.T_ln e - S.T_amb))
        _ = finSum E (fun _ => (0 : F)) := finSum_congr (fun e => by rw [h_adiabatic e, zero_mul])
        _ = 0 := finSum_zero E
    rw [h0, mul_zero]
  have h_first := universal_qetm_first_law_conservation S
  change ((E1 - E0) + uqetmStepAmbientSink S) + uqetmStepRad2D S =
         uqetmStepElecSourceWork S + uqetmStepMechExtWork S at h_first
  rw [h_sink0, add_zero (E1 - E0), h_src0, h_mech0, add_zero (0 : F)] at h_first
  have h_inv : E1 + uqetmStepRad2D S = E0 := by
    calc E1 + uqetmStepRad2D S
      _ = ((E1 - E0) + E0) + uqetmStepRad2D S := by rw [sub_add_cancel E1 E0]
      _ = ((E1 - E0) + uqetmStepRad2D S) + E0 := uqetm_add_right_comm (E1 - E0) E0 (uqetmStepRad2D S)
      _ = 0 + E0 := by rw [h_first]
      _ = E0 := zero_add E0
  refine ⟨h_inv, ?_⟩
  apply hyst_sub_nonneg_iff.mp
  have h_diff : E0 - E1 = uqetmStepRad2D S := by
    rw [← h_inv, add_comm E1 (uqetmStepRad2D S), add_sub_cancel (uqetmStepRad2D S) E1]
  rw [h_diff]
  exact S.h_rad2d_nonneg

/-- Exact closed-cavity (`Q_Rad2D = 0`) adiabatic energy conservation corollary:
    when `i_src = 0`, `F_mech_ext = 0`, `G_th = 0`, and `Q_rad2d = 0`, total internal
    Quantum + Electromagnetic + Mechanical + Thermal energy is **strictly invariant**! -/
theorem universal_qetm_closed_cavity_exact_invariance {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
    (h_no_elec_src : ∀ e : Fin E, S.i_src e = 0)
    (h_no_mech_ext : ∀ e : Fin E, S.F_mech_ext e = 0)
    (h_adiabatic   : ∀ e : Fin E, S.G_th e = 0)
    (h_closed_cav  : S.Q_rad2d = 0) :
    uqetmStoredEM S.u_elec_1 S.u_mag_1 S.U_tx S.iTx1_1 S.iTx2_1 S.uYee_1 +
    uqetmStoredQuantumJJ S.u_jj_1 +
    uqetmStoredMech S.u_mech_1 +
    uqetmStoredThermal S.C_th S.T1 =
      uqetmStoredEM S.u_elec_0 S.u_mag_0 S.U_tx S.iTx1_0 S.iTx2_0 S.uYee_0 +
      uqetmStoredQuantumJJ S.u_jj_0 +
      uqetmStoredMech S.u_mech_0 +
      uqetmStoredThermal S.C_th S.T0 := by
  have h_inv := (universal_qetm_isolated_adiabatic_invariance
    S h_no_elec_src h_no_mech_ext h_adiabatic).1
  unfold uqetmStepRad2D at h_inv
  rw [h_closed_cav, add_zero] at h_inv
  exact h_inv

/-- Exact 9-channel Clausius-Fourier universe entropy production decomposition across all coupled
    electro-thermo-mechanical-quantum nodes:
    transforms `uqetmUniverseEntropyProd S` identically into the sum of electrical (`Q_elec_diss / T_ln`),
    quantum Josephson quasiparticle (`(dt * G_jj_qp * v_e^2) / T_ln`), mechanical viscous dashpot
    (`(dt * b_visc * u_mech_bar^2) / T_ln`), and Fourier thermal-bath (`(dt * G_th * (T_ln - T_amb)^2) / (T_ln * T_amb)`)
    irreversible entropy production! -/
theorem universal_qetm_clausius_entropy_decomposition
    {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
    (hT_ln  : ∀ e : Fin E, (0 : F) < S.T_ln e)
    (hT_amb : (0 : F) < S.T_amb) :
    uqetmUniverseEntropyProd S =
      finSum E (fun e =>
        (((S.Q_elec_diss e / S.T_ln e +
           (S.dt * (S.G_jj_qp e * sq (coboundary G S.phi_mid e))) / S.T_ln e) +
          (S.dt * (S.b_visc e * sq (S.u_mech_bar e))) / S.T_ln e) +
         (S.dt * S.G_th e * sq (S.T_ln e - S.T_amb)) / (S.T_ln e * S.T_amb))) := by
  unfold uqetmUniverseEntropyProd
  apply finSum_congr
  intro e
  have h_ne_ln : S.T_ln e ≠ 0 := ne_of_gt (hT_ln e)
  rw [cetm_node_clausius_fourier_identity h_ne_ln (ne_of_gt hT_amb) (S.h_thermal_balance e),
      S.h_total_diss_def e]
  have h_add_div : ∀ a b : F, (a + b) / S.T_ln e = a / S.T_ln e + b / S.T_ln e := by
    intro a b
    rw [div_eq_mul_inv (a + b) (S.T_ln e),
        add_mul a b (inv (S.T_ln e)),
        ← div_eq_mul_inv a (S.T_ln e),
        ← div_eq_mul_inv b (S.T_ln e)]
  rw [h_add_div, h_add_div]

/-- **Theorem 26.3 (`universal_qetm_clausius_second_law`)**:
    Across ALL coupled electro-thermo-mechanical-quantum nodes (for arbitrary Curie magnetocaloric
    exchange `q_mc e`, as well as the `q_mc e = 0` specialization, at `0 < T_ln e` and `0 < T_amb`):
    1. Total universe Clausius entropy production — uniting Joule, Shockley diode, Barkhausen,
       Bertotti, 3-pin MOSFET, memristor, **Josephson quasiparticle**, **mechanical viscous dashpot**,
       and **Fourier bath conduction** entropy — is unconditionally non-negative (`0 ≤ σ_univ`),
    2. When `∀ e, q_mc e = 0`, `0 ≤ ∑_e ((C_th(e) * (T1(e) - T0(e))) / T_ln(e) + (dt * G_th(e) * (T_ln(e) - T_amb)) / T_amb)`,
    3. Whenever ANY branch `e0 : Fin E` has non-zero electrical dissipation (`0 < Q_elec_diss e0`),
       non-zero Josephson quasiparticle dissipation (`0 < dt ∧ 0 < G_jj_qp e0 ∧ coboundary G phi_mid e0 ≠ 0`),
       non-zero mechanical viscous dashpot dissipation (`0 < dt ∧ 0 < b_visc e0 ∧ u_mech_bar e0 ≠ 0`),
       or a non-zero Fourier thermal gradient (`0 < dt ∧ 0 < G_th e0 ∧ T_ln e0 ≠ T_amb`),
       total universe Clausius entropy production is **strictly positive** (`0 < σ_univ`)! -/
theorem universal_qetm_clausius_second_law
    {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
    (hdt     : (0 : F) ≤ S.dt)
    (hG_th   : ∀ e : Fin E, (0 : F) ≤ S.G_th e)
    (hT_ln   : ∀ e : Fin E, (0 : F) < S.T_ln e)
    (hT_amb  : (0 : F) < S.T_amb)
    (hD      : ∀ e : Fin E, IsDriftDiffusionDiode (S.i_D e))
    (hB      : ∀ e : Fin E, (0 : F) ≤ S.q_hyst_step e)
    (hGeddy  : ∀ e : Fin E, (0 : F) ≤ S.G_eddy e)
    (hExc    : ∀ e : Fin E, ∀ v : F, (0 : F) ≤ v * S.i_exc e v)
    (hMos    : ∀ m : Fin M, ∀ u1 u2 : F, u1 < u2 → S.F_ch m u1 < S.F_ch m u2)
    (hMem    : ∀ e : Fin E, (0 : F) ≤ S.R_mem_bar e (S.qM_0 e) (S.qM_1 e))
    (hG_jj   : ∀ e : Fin E, (0 : F) ≤ S.G_jj_qp e)
    (hb_visc : ∀ e : Fin E, (0 : F) ≤ S.b_visc e) :
    ((0 : F) ≤ uqetmUniverseEntropyProd S) ∧
    ((∀ e : Fin E, S.q_mc e = 0) →
      (0 : F) ≤ finSum E (fun e =>
        (S.C_th e * (S.T1 e - S.T0 e)) / S.T_ln e +
        (S.dt * S.G_th e * (S.T_ln e - S.T_amb)) / S.T_amb)) ∧
    (∀ (e0 : Fin E),
      ((0 : F) < S.Q_elec_diss e0 ∨
       ((0 : F) < S.dt ∧ (0 : F) < S.G_jj_qp e0 ∧ coboundary G S.phi_mid e0 ≠ 0) ∨
       ((0 : F) < S.dt ∧ (0 : F) < S.b_visc e0 ∧ S.u_mech_bar e0 ≠ 0) ∨
       ((0 : F) < S.dt ∧ (0 : F) < S.G_th e0 ∧ S.T_ln e0 ≠ S.T_amb)) →
      (0 : F) < uqetmUniverseEntropyProd S) := by
  let term : Fin E → F := fun e =>
    (((S.Q_elec_diss e / S.T_ln e +
       (S.dt * (S.G_jj_qp e * sq (coboundary G S.phi_mid e))) / S.T_ln e) +
      (S.dt * (S.b_visc e * sq (S.u_mech_bar e))) / S.T_ln e) +
     (S.dt * S.G_th e * sq (S.T_ln e - S.T_amb)) / (S.T_ln e * S.T_amb))
  have h_decomp : uqetmUniverseEntropyProd S = finSum E term :=
    universal_qetm_clausius_entropy_decomposition S hT_ln hT_amb
  have h_e_nn : ∀ e : Fin E, (0 : F) ≤ S.Q_elec_diss e / S.T_ln e := fun e =>
    uqetm_div_nonneg (uqetm_elec_diss_node_nonneg S hdt hD hB hGeddy hExc hMos hMem e) (hT_ln e)
  have h_qp_nn : ∀ e : Fin E,
      (0 : F) ≤ (S.dt * (S.G_jj_qp e * sq (coboundary G S.phi_mid e))) / S.T_ln e := fun e =>
    uqetm_div_nonneg
      (mul_nonneg hdt (mul_nonneg (hG_jj e) (sq_nonneg (coboundary G S.phi_mid e))))
      (hT_ln e)
  have h_visc_nn : ∀ e : Fin E,
      (0 : F) ≤ (S.dt * (S.b_visc e * sq (S.u_mech_bar e))) / S.T_ln e := fun e =>
    uqetm_div_nonneg
      (mul_nonneg hdt (mul_nonneg (hb_visc e) (sq_nonneg (S.u_mech_bar e))))
      (hT_ln e)
  have h_four_nn : ∀ e : Fin E,
      (0 : F) ≤ (S.dt * S.G_th e * sq (S.T_ln e - S.T_amb)) / (S.T_ln e * S.T_amb) := fun e =>
    uqetm_div_nonneg
      (mul_nonneg (mul_nonneg hdt (hG_th e)) (sq_nonneg (S.T_ln e - S.T_amb)))
      (OrderedField.mul_pos (hT_ln e) hT_amb)
  have h_term_nn : ∀ e : Fin E, (0 : F) ≤ term e := fun e =>
    add_nonneg (add_nonneg (add_nonneg (h_e_nn e) (h_qp_nn e)) (h_visc_nn e)) (h_four_nn e)
  have h_univ_nn : (0 : F) ≤ uqetmUniverseEntropyProd S := by
    rw [h_decomp]
    exact finSum_nonneg E term h_term_nn
  refine ⟨h_univ_nn, ?_, ?_⟩
  · intro hq_mc
    have h_mc0 :
        uqetmUniverseEntropyProd S =
          finSum E (fun e =>
            (S.C_th e * (S.T1 e - S.T0 e)) / S.T_ln e +
            (S.dt * S.G_th e * (S.T_ln e - S.T_amb)) / S.T_amb) := by
      unfold uqetmUniverseEntropyProd
      apply finSum_congr
      intro e
      rw [hq_mc e, sub_zero]
    rw [← h_mc0]
    exact h_univ_nn
  · intro e0 h_act
    rw [h_decomp]
    apply finSum_pos_of_pos_at E term h_term_nn e0
    show (0 : F) <
      (((S.Q_elec_diss e0 / S.T_ln e0 +
         (S.dt * (S.G_jj_qp e0 * sq (coboundary G S.phi_mid e0))) / S.T_ln e0) +
        (S.dt * (S.b_visc e0 * sq (S.u_mech_bar e0))) / S.T_ln e0) +
       (S.dt * S.G_th e0 * sq (S.T_ln e0 - S.T_amb)) / (S.T_ln e0 * S.T_amb))
    cases h_act with
    | inl hE_pos =>
      have h1 : (0 : F) < S.Q_elec_diss e0 / S.T_ln e0 := div_pos hE_pos (hT_ln e0)
      exact add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg h1 (h_qp_nn e0)) (h_visc_nn e0))
        (h_four_nn e0)
    | inr h_rest1 =>
      cases h_rest1 with
      | inl hQP =>
        have h_qp_pos :
            (0 : F) < (S.dt * (S.G_jj_qp e0 * sq (coboundary G S.phi_mid e0))) / S.T_ln e0 :=
          div_pos
            (OrderedField.mul_pos hQP.1 (OrderedField.mul_pos hQP.2.1 (sq_pos_of_ne_zero hQP.2.2)))
            (hT_ln e0)
        exact add_pos_of_pos_of_nonneg
          (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (h_e_nn e0) h_qp_pos) (h_visc_nn e0))
          (h_four_nn e0)
      | inr h_rest2 =>
        cases h_rest2 with
        | inl hVisc =>
          have h_visc_pos :
              (0 : F) < (S.dt * (S.b_visc e0 * sq (S.u_mech_bar e0))) / S.T_ln e0 :=
            div_pos
              (OrderedField.mul_pos hVisc.1 (OrderedField.mul_pos hVisc.2.1 (sq_pos_of_ne_zero hVisc.2.2)))
              (hT_ln e0)
          exact add_pos_of_pos_of_nonneg
            (add_pos_of_nonneg_of_pos (add_nonneg (h_e_nn e0) (h_qp_nn e0)) h_visc_pos)
            (h_four_nn e0)
        | inr hFour =>
          have h_dT_ne : S.T_ln e0 - S.T_amb ≠ 0 :=
            fun h0 => hFour.2.2 (sub_eq_zero_iff.mp h0)
          have h_four_pos :
              (0 : F) < (S.dt * S.G_th e0 * sq (S.T_ln e0 - S.T_amb)) / (S.T_ln e0 * S.T_amb) :=
            div_pos
              (OrderedField.mul_pos (OrderedField.mul_pos hFour.1 hFour.2.1) (sq_pos_of_ne_zero h_dT_ne))
              (OrderedField.mul_pos (hT_ln e0) hT_amb)
          exact add_pos_of_nonneg_of_pos
            (add_nonneg (add_nonneg (h_e_nn e0) (h_qp_nn e0)) (h_visc_nn e0))
            h_four_pos

/-- **Theorem 26.4 (`universal_qetm_gouy_stodola_availability_decay`)**:
    Unifying Theorem 26.1 (Universal First Law) and Theorem 26.3 (Universal Clausius Second Law)
    at ANY positive node and bath temperatures `0 < T_ln e`, `0 < T_amb` proves the exact
    Gouy-Stodola exergy / Helmholtz free-availability dissipation bound across all 12 physical
    domains: in any unforced network (`i_src = 0`, `F_mech_ext = 0`),
    `((E_EM_1 + E_QuantumJJ_1 + E_Mech_1 + U_Thermal_1) - (E_EM_0 + E_QuantumJJ_0 + E_Mech_0 + U_Thermal_0)) - T_amb * ΔS_Internal ≤ 0`! -/
theorem universal_qetm_gouy_stodola_availability_decay
    {V E T M N_yee : Nat} {G : CircuitGraph V E}
    (S : UniversalQETMStep (F := F) (T := T) (M := M) (N_yee := N_yee) G)
    (hdt           : (0 : F) ≤ S.dt)
    (hG_th         : ∀ e : Fin E, (0 : F) ≤ S.G_th e)
    (hT_ln         : ∀ e : Fin E, (0 : F) < S.T_ln e)
    (hT_amb        : (0 : F) < S.T_amb)
    (hD            : ∀ e : Fin E, IsDriftDiffusionDiode (S.i_D e))
    (hB            : ∀ e : Fin E, (0 : F) ≤ S.q_hyst_step e)
    (hGeddy        : ∀ e : Fin E, (0 : F) ≤ S.G_eddy e)
    (hExc          : ∀ e : Fin E, ∀ v : F, (0 : F) ≤ v * S.i_exc e v)
    (hMos          : ∀ m : Fin M, ∀ u1 u2 : F, u1 < u2 → S.F_ch m u1 < S.F_ch m u2)
    (hMem          : ∀ e : Fin E, (0 : F) ≤ S.R_mem_bar e (S.qM_0 e) (S.qM_1 e))
    (hG_jj         : ∀ e : Fin E, (0 : F) ≤ S.G_jj_qp e)
    (hb_visc       : ∀ e : Fin E, (0 : F) ≤ S.b_visc e)
    (h_no_elec_src : ∀ e : Fin E, S.i_src e = 0)
    (h_no_mech_ext : ∀ e : Fin E, S.F_mech_ext e = 0) :
    ((uqetmStoredEM S.u_elec_1 S.u_mag_1 S.U_tx S.iTx1_1 S.iTx2_1 S.uYee_1 +
      uqetmStoredQuantumJJ S.u_jj_1 +
      uqetmStoredMech S.u_mech_1 +
      uqetmStoredThermal S.C_th S.T1) -
     (uqetmStoredEM S.u_elec_0 S.u_mag_0 S.U_tx S.iTx1_0 S.iTx2_0 S.uYee_0 +
      uqetmStoredQuantumJJ S.u_jj_0 +
      uqetmStoredMech S.u_mech_0 +
      uqetmStoredThermal S.C_th S.T0)) -
    S.T_amb * finSum E (fun e => (S.C_th e * (S.T1 e - S.T0 e) - S.q_mc e) / S.T_ln e) ≤ 0 := by
  let DE :=
    (uqetmStoredEM S.u_elec_1 S.u_mag_1 S.U_tx S.iTx1_1 S.iTx2_1 S.uYee_1 +
     uqetmStoredQuantumJJ S.u_jj_1 +
     uqetmStoredMech S.u_mech_1 +
     uqetmStoredThermal S.C_th S.T1) -
    (uqetmStoredEM S.u_elec_0 S.u_mag_0 S.U_tx S.iTx1_0 S.iTx2_0 S.uYee_0 +
     uqetmStoredQuantumJJ S.u_jj_0 +
     uqetmStoredMech S.u_mech_0 +
     uqetmStoredThermal S.C_th S.T0)
  let DS := finSum E (fun e => (S.C_th e * (S.T1 e - S.T0 e) - S.q_mc e) / S.T_ln e)
  let SIG := uqetmUniverseEntropyProd S
  have h_sig_nn : (0 : F) ≤ SIG :=
    (universal_qetm_clausius_second_law
      S hdt hG_th hT_ln hT_amb hD hB hGeddy hExc hMos hMem hG_jj hb_visc).1
  have h_tamb_ne : S.T_amb ≠ 0 := ne_of_gt hT_amb
  have h_tamb_sig : S.T_amb * SIG = S.T_amb * DS + uqetmStepAmbientSink S := by
    unfold SIG uqetmUniverseEntropyProd DS uqetmStepAmbientSink
    rw [finSum_add, mul_add]
    have h_sink_cancel :
        S.T_amb * finSum E (fun e => (S.dt * S.G_th e * (S.T_ln e - S.T_amb)) / S.T_amb) =
          S.dt * finSum E (fun e => S.G_th e * (S.T_ln e - S.T_amb)) := by
      rw [mul_finSum E S.T_amb, mul_finSum E S.dt]
      apply finSum_congr
      intro e
      rw [mul_div_cancel_left _ h_tamb_ne, mul_assoc S.dt (S.G_th e) (S.T_ln e - S.T_amb)]
    rw [h_sink_cancel]
  have h_src0 : uqetmStepElecSourceWork S = 0 := by
    unfold uqetmStepElecSourceWork
    have h0 : finSum E (fun e => coboundary G S.phi_mid e * S.i_src e) = 0 := by
      calc finSum E (fun e => coboundary G S.phi_mid e * S.i_src e)
        _ = finSum E (fun _ => (0 : F)) := finSum_congr (fun e => by rw [h_no_elec_src e, mul_zero])
        _ = 0 := finSum_zero E
    rw [h0, mul_zero]
  have h_mech0 : uqetmStepMechExtWork S = 0 := by
    unfold uqetmStepMechExtWork
    have h0 : finSum E (fun e => S.F_mech_ext e * S.u_mech_bar e) = 0 := by
      calc finSum E (fun e => S.F_mech_ext e * S.u_mech_bar e)
        _ = finSum E (fun _ => (0 : F)) := finSum_congr (fun e => by rw [h_no_mech_ext e, zero_mul])
        _ = 0 := finSum_zero E
    rw [h0, mul_zero]
  have h_first : (DE + uqetmStepAmbientSink S) + uqetmStepRad2D S = 0 := by
    have h1 := universal_qetm_first_law_conservation S
    change (DE + uqetmStepAmbientSink S) + uqetmStepRad2D S =
           uqetmStepElecSourceWork S + uqetmStepMechExtWork S at h1
    rw [h_src0, h_mech0, add_zero] at h1
    exact h1
  have h_gouy : (DE - S.T_amb * DS) + (S.T_amb * SIG + uqetmStepRad2D S) = 0 := by
    calc (DE - S.T_amb * DS) + (S.T_amb * SIG + uqetmStepRad2D S)
      _ = ((DE - S.T_amb * DS) + (S.T_amb * DS + uqetmStepAmbientSink S)) + uqetmStepRad2D S := by
          rw [h_tamb_sig,
              ← add_assoc (DE - S.T_amb * DS) (S.T_amb * DS + uqetmStepAmbientSink S) (uqetmStepRad2D S)]
      _ = (((DE - S.T_amb * DS) + S.T_amb * DS) + uqetmStepAmbientSink S) + uqetmStepRad2D S := by
          rw [← add_assoc (DE - S.T_amb * DS) (S.T_amb * DS) (uqetmStepAmbientSink S)]
      _ = (DE + uqetmStepAmbientSink S) + uqetmStepRad2D S := by
          rw [sub_add_cancel DE (S.T_amb * DS)]
      _ = 0 := h_first
  have h_neg : -(DE - S.T_amb * DS) = S.T_amb * SIG + uqetmStepRad2D S :=
    (eq_neg_of_add_eq_zero h_gouy).symm
  have h_rhs_nn : (0 : F) ≤ S.T_amb * SIG + uqetmStepRad2D S :=
    add_nonneg (mul_nonneg (le_of_lt hT_amb) h_sig_nn) S.h_rad2d_nonneg
  rw [← h_neg] at h_rhs_nn
  exact nonpos_of_neg_nonneg h_rhs_nn

end UniversalQuantumElectroThermoMechanicalNetworkModule
