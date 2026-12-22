/-! ## Module 34: Emergent Incremental Tellegen Orthogonality, Two-Trajectory L² Contraction of Forced Nonlinear R-L-C-Diode-MOSFET Networks (No-Chaos / Incremental Passivity), & Multi-Node Implicit-Step Uniqueness -/

section IncrementalContractionAndUniquenessModule

variable {F : Type u} [OrderedField F]

/-- Constructive chord monotonicity helper: any strictly increasing one-port law `f : F → F`
    satisfies `0 < (vA - vB) * (f vA - f vB)` around arbitrary distinct operating points `vA ≠ vB`,
    without requiring `f 0 = 0`. -/
theorem m31_strict_mono_incremental_pos {f : F → F}
    (h_mono : ∀ v1 v2 : F, v1 < v2 → f v1 < f v2)
    {vA vB : F} (hne : vA ≠ vB) :
    (0 : F) < (vA - vB) * (f vA - f vB) := by
  cases OrderedField.lt_trichotomy vA vB with
  | inl hlt =>
    have hv : (0 : F) < vB - vA := sub_pos_of_lt hlt
    have hi : (0 : F) < f vB - f vA := sub_pos_of_lt (h_mono vA vB hlt)
    have hp : (0 : F) < (vB - vA) * (f vB - f vA) := OrderedField.mul_pos hv hi
    rw [← neg_sub vA vB, ← neg_sub (f vA) (f vB), neg_mul_neg] at hp
    exact hp
  | inr hrest =>
    cases hrest with
    | inl heq => exact False.elim (hne heq)
    | inr hgt =>
      exact OrderedField.mul_pos (sub_pos_of_lt hgt) (sub_pos_of_lt (h_mono vB vA hgt))

/-- Nonnegative chord monotonicity helper: any strictly increasing law `f : F → F` satisfies
    `0 ≤ (vA - vB) * (f vA - f vB)` for all `vA, vB : F`. -/
theorem m31_strict_mono_incremental_nonneg {f : F → F}
    (h_mono : ∀ v1 v2 : F, v1 < v2 → f v1 < f v2) (vA vB : F) :
    (0 : F) ≤ (vA - vB) * (f vA - f vB) := by
  cases OrderedField.lt_trichotomy vA vB with
  | inl hlt =>
    have hne : vA ≠ vB := fun h => OrderedField.lt_irrefl vB (h ▸ hlt)
    exact le_of_lt (m31_strict_mono_incremental_pos h_mono hne)
  | inr hrest =>
    cases hrest with
    | inl heq =>
      rw [heq, sub_self, zero_mul]
      exact le_refl 0
    | inr hgt =>
      exact le_of_lt (m31_strict_mono_incremental_pos h_mono (ne_of_gt hgt))

/-- **Theorem 34.1a (`diode_incremental_strict_monotone_power`)**:
    From Module 8's `IsDriftDiffusionDiode i_D` ALONE (zero energy or small-signal calculus axioms),
    for ALL distinct operating voltages `vA ≠ vB` (arbitrary DC/AC bias regimes, forward or reverse),
    incremental chord power is strictly positive: `0 < (vA - vB) * (i_D vA - i_D vB)`. -/
theorem diode_incremental_strict_monotone_power {i_D : F → F}
    (hd : IsDriftDiffusionDiode i_D) {vA vB : F} (hne : vA ≠ vB) :
    (0 : F) < (vA - vB) * (i_D vA - i_D vB) :=
  m31_strict_mono_incremental_pos hd.strict_mono hne

/-- **Theorem 34.1b (`diode_incremental_nonneg_power`)**:
    From Module 8's `IsDriftDiffusionDiode i_D` ALONE, for ALL operating voltages `vA, vB : F`,
    `0 ≤ (vA - vB) * (i_D vA - i_D vB)` (unconditional incremental chord passivity). -/
theorem diode_incremental_nonneg_power {i_D : F → F}
    (hd : IsDriftDiffusionDiode i_D) (vA vB : F) :
    (0 : F) ≤ (vA - vB) * (i_D vA - i_D vB) :=
  m31_strict_mono_incremental_nonneg hd.strict_mono vA vB

private theorem m31_sub_lt_sub_right {a b : F} (hab : a < b) (c : F) : a - c < b - c := by
  rw [sub_eq_add_neg, sub_eq_add_neg, add_comm a (-c), add_comm b (-c)]
  exact OrderedField.add_lt_add_left hab (-c)

theorem m31_sub_lt_sub_left {a b : F} (hab : a < b) (c : F) : c - b < c - a := by
  apply lt_of_sub_pos
  rw [← sub_add_sub_cancel c b a, add_comm (c - b) (b - a), add_sub_cancel]
  exact sub_pos_of_lt hab

/-- **Theorem 34.1c (`diode_connected_mosfet_is_drift_diffusion`)**:
    Every diode-connected (`v_G = v_D`, grounded-source) surface-potential / EKV drift-sheet MOSFET
    `v ↦ F_ch(v) - F_ch(0)` with strictly monotone channel sheet integral `F_ch` satisfies
    `IsDriftDiffusionDiode` and therefore inherits strict incremental chord passivity. -/
theorem diode_connected_mosfet_is_drift_diffusion {F_ch : F → F}
    (h_mono : ∀ u1 u2 : F, u1 < u2 → F_ch u1 < F_ch u2) :
    IsDriftDiffusionDiode (fun v => F_ch v - F_ch 0) :=
  ⟨sub_self (F_ch 0), fun v1 v2 hlt => m31_sub_lt_sub_right (h_mono v1 v2 hlt) (F_ch 0)⟩

/-- **Theorem 34.1d (`mosfet_driven_gate_incremental_passivity`)**:
    For any drift-sheet MOSFET channel `I_DS(v_D) = F_ch(v_G - v_S) - F_ch(v_G - v_D)` driven by an
    arbitrary shared time-varying gate potential `v_G` at common source bias `v_S` (even though
    `I_DS(0) ≠ 0` when `v_S ≠ 0`), two trajectories at drain potentials `vD_A, vD_B` satisfy
    unconditional incremental chord passivity `0 ≤ (vD_A - vD_B) * (I_DS(vD_A) - I_DS(vD_B))`,
    and strict positivity whenever `vD_A ≠ vD_B`. -/
theorem mosfet_driven_gate_incremental_passivity {F_ch : F → F}
    (h_mono : ∀ u1 u2 : F, u1 < u2 → F_ch u1 < F_ch u2)
    (vG vS vD_A vD_B : F) :
    (0 : F) ≤
      (vD_A - vD_B) *
        ((F_ch (vG - vS) - F_ch (vG - vD_A)) - (F_ch (vG - vS) - F_ch (vG - vD_B))) ∧
    (vD_A ≠ vD_B →
      (0 : F) <
        (vD_A - vD_B) *
          ((F_ch (vG - vS) - F_ch (vG - vD_A)) - (F_ch (vG - vS) - F_ch (vG - vD_B)))) := by
  have h_ch_mono : ∀ x y : F, x < y →
      F_ch (vG - vS) - F_ch (vG - x) < F_ch (vG - vS) - F_ch (vG - y) :=
    fun x y hxy =>
      m31_sub_lt_sub_left (h_mono (vG - y) (vG - x) (m31_sub_lt_sub_left hxy vG)) (F_ch (vG - vS))
  exact ⟨m31_strict_mono_incremental_nonneg h_ch_mono vD_A vD_B,
         fun hne => m31_strict_mono_incremental_pos h_ch_mono hne⟩

/-- General incremental chord passivity predicate `(vA - vB) * (f vA - f vB) ≥ 0`, unifying:
    (1) Shockley / drift-diffusion diodes (`diode_incremental_nonneg_power`),
    (2) Open / diode-free RLC branches (`f = fun _ => 0`),
    (3) Diode-connected MOSFETs (`diode_connected_mosfet_is_drift_diffusion`), and
    (4) Externally-clocked common-source MOSFET pass-gates (`mosfet_driven_gate_incremental_passivity`). -/
def IsIncrementallyPassiveChannel (f : F → F) : Prop :=
  ∀ vA vB : F, (0 : F) ≤ (vA - vB) * (f vA - f vB)

theorem m31_open_channel_incrementally_passive :
    IsIncrementallyPassiveChannel (fun _ : F => (0 : F)) := by
  intro vA vB
  rw [sub_self, mul_zero]
  exact le_refl 0

private theorem m31_sub_sub_sub_comm (a b c d : F) :
    (a - b) - (c - d) = (a - c) - (b - d) := by
  calc (a - b) - (c - d)
    _ = (a + (-b)) + ((-c) + d) := by
        rw [sub_eq_add_neg (a - b) (c - d), sub_eq_add_neg a b,
            sub_eq_add_neg c d, neg_add, neg_neg]
    _ = (a + (-c)) + ((-b) + d) := add_add_add_comm a (-b) (-c) d
    _ = (a - c) - (b - d) := by
        have hbd : (-b) + d = -(b - d) := by
          rw [sub_eq_add_neg b d, neg_add, neg_neg]
        rw [← sub_eq_add_neg a c, hbd, ← sub_eq_add_neg]

theorem m31_coboundary_sub {V E : Nat} (G : CircuitGraph V E)
    (phi_A phi_B : Fin V → F) (e : Fin E) :
    coboundary G phi_A e - coboundary G phi_B e =
      coboundary G (fun v => phi_A v - phi_B v) e :=
  m31_sub_sub_sub_comm (phi_A (G.src e)) (phi_A (G.dst e))
                       (phi_B (G.src e)) (phi_B (G.dst e))

private theorem m31_ite_sub (p : Prop) [inst : Decidable p] (a b : F) :
    (if p then a - b else (0 : F)) = (if p then a else 0) - (if p then b else 0) := by
  cases inst with
  | isFalse _ => exact (sub_zero 0).symm
  | isTrue _  => rfl

private theorem m31_divergence_sub {V E : Nat} (G : CircuitGraph V E)
    (i_A i_B : Fin E → F) (w : Fin V) :
    divergence G (fun e => i_A e - i_B e) w =
      divergence G i_A w - divergence G i_B w := by
  unfold divergence
  rw [← finSum_sub]
  apply finSum_congr
  intro e
  rw [m31_ite_sub (G.src e = w) (i_A e) (i_B e),
      m31_ite_sub (G.dst e = w) (i_A e) (i_B e)]
  exact m31_sub_sub_sub_comm _ _ _ _

/-- **Theorem 34.2 (`emergent_incremental_tellegen_identity`)**:
    Given ANY two branch states `(phi_A, i_A)` and `(phi_B, i_B)` on `G : CircuitGraph V E`
    sharing the same nodal divergence (`∀ w, divergence G i_A w = divergence G i_B w`),
    their voltage-difference coboundary and current-difference vector are identically orthogonal:
    `dot (fun e => coboundary G phi_A e - coboundary G phi_B e) (fun e => i_A e - i_B e) = 0`,
    derived purely from `discrete_green_gauss` with zero energy postulates. -/
theorem emergent_incremental_tellegen_identity {V E : Nat}
    (G : CircuitGraph V E) (phi_A phi_B : Fin V → F) (i_A i_B : Fin E → F)
    (h_div_eq : ∀ w : Fin V, divergence G i_A w = divergence G i_B w) :
    dot (fun e => coboundary G phi_A e - coboundary G phi_B e)
        (fun e => i_A e - i_B e) = 0 := by
  have h_cob :
      dot (fun e => coboundary G phi_A e - coboundary G phi_B e) (fun e => i_A e - i_B e) =
      dot (coboundary G (fun v => phi_A v - phi_B v)) (fun e => i_A e - i_B e) :=
    finSum_congr (fun e => congrArg (fun x => x * (i_A e - i_B e))
      (m31_coboundary_sub G phi_A phi_B e))
  rw [h_cob, discrete_green_gauss G (fun v => phi_A v - phi_B v) (fun e => i_A e - i_B e)]
  apply dot_zero_right
  intro w
  rw [m31_divergence_sub, h_div_eq w, sub_self]

/-- General multi-node, multi-branch Implicit-Midpoint step on `CircuitGraph V E` combining:
    - Linear shunt capacitances `C : Fin E → F` and shunt conductances `G_ohm : Fin E → F`,
    - Linear series inductances `L : Fin E → F` with winding resistances `R_L : Fin E → F`
      (reducing to Module 7's ideal parallel inductor branch when `R_L e = 0`),
    - Nonlinear drift-diffusion / Shockley diodes or monotone MOSFET channels `i_D : Fin E → (F → F)`,
    - Arbitrary time-varying external current forcing `iS_bar : Fin E → F`, and
    - Nodal current continuity `divergence G i_mid w = 0`. -/
structure ForcedNonlinearRLCDiodeStep {V E : Nat} (G : CircuitGraph V E) where
  dt      : F
  C       : Fin E → F
  L       : Fin E → F
  G_ohm   : Fin E → F
  R_L     : Fin E → F
  i_D     : Fin E → (F → F)
  iS_bar  : Fin E → F
  vC_0    : Fin E → F
  vC_1    : Fin E → F
  iL_0    : Fin E → F
  iL_1    : Fin E → F
  phi_mid : Fin V → F
  iC_mid  : Fin E → F
  iR_mid  : Fin E → F
  iD_mid  : Fin E → F
  iL_mid  : Fin E → F
  i_mid   : Fin E → F
  h_iL_mid      : ∀ e : Fin E, iL_mid e = (iL_1 e + iL_0 e) / 2
  h_pot_mid     : ∀ e : Fin E, coboundary G phi_mid e = (vC_1 e + vC_0 e) / 2
  h_channel_sum : ∀ e : Fin E, i_mid e = (((iC_mid e + iR_mid e) + iD_mid e) + iL_mid e) - iS_bar e
  h_continuity  : ∀ w : Fin V, divergence G i_mid w = 0
  h_cap_step    : ∀ e : Fin E, C e * (vC_1 e - vC_0 e) = dt * iC_mid e
  h_ind_step    : ∀ e : Fin E, L e * (iL_1 e - iL_0 e) = dt * (coboundary G phi_mid e - R_L e * iL_mid e)
  h_ohm_mid     : ∀ e : Fin E, iR_mid e = G_ohm e * coboundary G phi_mid e
  h_diode_mid   : ∀ e : Fin E, iD_mid e = i_D e (coboundary G phi_mid e)

/-- Two-trajectory incremental $L^2$ reactive energy distance:
    `E_diff = ∑_e [ (C e * (vC_A e - vC_B e)²) / 2 + (L e * (iL_A e - iL_B e)²) / 2 ]`. -/
def incrementalStoredEnergy {E : Nat} (C L vC_A vC_B iL_A iL_B : Fin E → F) : F :=
  finSum E (fun e =>
    (C e * sq (vC_A e - vC_B e)) / 2 + (L e * sq (iL_A e - iL_B e)) / 2)

/-- Incremental ohmic Joule dissipation (`Q_ohm_diff`) across shunt conductances `G_ohm`
    and series inductor winding resistances `R_L` between trajectories `S_A` and `S_B`. -/
def incrementalStepOhmDiss {V E : Nat} {G : CircuitGraph V E}
    (S_A S_B : ForcedNonlinearRLCDiodeStep (F := F) G) : F :=
  S_A.dt * finSum E (fun e =>
    S_A.G_ohm e * sq (coboundary G S_A.phi_mid e - coboundary G S_B.phi_mid e) +
    S_A.R_L e * sq (S_A.iL_mid e - S_B.iL_mid e))

/-- Incremental nonlinear chord dissipation (`Q_diode_diff`) across `i_D` channels
    between trajectories `S_A` and `S_B`. -/
def incrementalStepDiodeDiss {V E : Nat} {G : CircuitGraph V E}
    (S_A S_B : ForcedNonlinearRLCDiodeStep (F := F) G) : F :=
  S_A.dt * finSum E (fun e =>
    (coboundary G S_A.phi_mid e - coboundary G S_B.phi_mid e) *
      (S_A.i_D e (coboundary G S_A.phi_mid e) - S_A.i_D e (coboundary G S_B.phi_mid e)))

private theorem m31_sub_div (a b c : F) : (a - b) / c = a / c - b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, sub_mul]

private theorem m31_sub_right_cancel_diff (x y s : F) : (x - s) - (y - s) = x - y := by
  rw [sub_eq_add_neg (x - s) (y - s), neg_sub, sub_add_sub_cancel]

theorem m31_five_term_rearrange (a b c d e : F) :
    ((a + b) + (c + d)) + e = ((a + c) + e) + (b + d) := by
  rw [add_add_add_comm a b c d,
      add_assoc (a + c) (b + d) e,
      add_comm (b + d) e,
      ← add_assoc (a + c) e (b + d)]

/-- **Theorem 34.3 (`emergent_two_trajectory_incremental_balance`)**:
    For ANY two trajectories `S_A` and `S_B` sharing the same network parameters
    `(C, L, G_ohm, R_L, i_D, dt)` and driven by the **EXACT SAME arbitrary external source**
    `S_A.iS_bar = S_B.iS_bar`, external source work cancels **identically** (`0` remainder!)
    and the exact incremental energy balance emerges:
    `(E_diff_1 - E_diff_0) + Q_ohm_diff + Q_diode_diff = 0`. -/
theorem emergent_two_trajectory_incremental_balance {V E : Nat} {G : CircuitGraph V E}
    (S_A S_B : ForcedNonlinearRLCDiodeStep (F := F) G)
    (h_dt  : S_A.dt = S_B.dt)
    (h_C   : S_A.C = S_B.C)
    (h_L   : S_A.L = S_B.L)
    (h_G   : S_A.G_ohm = S_B.G_ohm)
    (h_RL  : S_A.R_L = S_B.R_L)
    (h_iD  : S_A.i_D = S_B.i_D)
    (h_src : S_A.iS_bar = S_B.iS_bar) :
    (incrementalStoredEnergy S_A.C S_A.L S_A.vC_1 S_B.vC_1 S_A.iL_1 S_B.iL_1 -
     incrementalStoredEnergy S_A.C S_A.L S_A.vC_0 S_B.vC_0 S_A.iL_0 S_B.iL_0) +
    incrementalStepOhmDiss S_A S_B +
    incrementalStepDiodeDiss S_A S_B = 0 := by
  have h_orth :
      S_A.dt * dot (fun e => coboundary G S_A.phi_mid e - coboundary G S_B.phi_mid e)
                   (fun e => S_A.i_mid e - S_B.i_mid e) = 0 := by
    rw [emergent_incremental_tellegen_identity G S_A.phi_mid S_B.phi_mid S_A.i_mid S_B.i_mid
          (fun w => (S_A.h_continuity w).trans (S_B.h_continuity w).symm),
        mul_zero]
  have h_edge : ∀ e : Fin E,
      ((((S_A.C e * sq (S_A.vC_1 e - S_B.vC_1 e)) / 2 +
         (S_A.L e * sq (S_A.iL_1 e - S_B.iL_1 e)) / 2) -
        ((S_A.C e * sq (S_A.vC_0 e - S_B.vC_0 e)) / 2 +
         (S_A.L e * sq (S_A.iL_0 e - S_B.iL_0 e)) / 2)) +
       S_A.dt * (S_A.G_ohm e * sq (coboundary G S_A.phi_mid e - coboundary G S_B.phi_mid e) +
                 S_A.R_L e * sq (S_A.iL_mid e - S_B.iL_mid e))) +
      S_A.dt * ((coboundary G S_A.phi_mid e - coboundary G S_B.phi_mid e) *
                (S_A.i_D e (coboundary G S_A.phi_mid e) -
                 S_A.i_D e (coboundary G S_B.phi_mid e))) =
      S_A.dt * ((coboundary G S_A.phi_mid e - coboundary G S_B.phi_mid e) *
                (S_A.i_mid e - S_B.i_mid e)) := by
    intro e
    let dv_mid := coboundary G S_A.phi_mid e - coboundary G S_B.phi_mid e
    let dvC_1 := S_A.vC_1 e - S_B.vC_1 e
    let dvC_0 := S_A.vC_0 e - S_B.vC_0 e
    let diL_1 := S_A.iL_1 e - S_B.iL_1 e
    let diL_0 := S_A.iL_0 e - S_B.iL_0 e
    let diC_mid := S_A.iC_mid e - S_B.iC_mid e
    let diR_mid := S_A.iR_mid e - S_B.iR_mid e
    let diD_mid := S_A.iD_mid e - S_B.iD_mid e
    let diL_mid := S_A.iL_mid e - S_B.iL_mid e
    have h_pot_avg : (dvC_1 + dvC_0) / 2 = dv_mid := by
      show ((S_A.vC_1 e - S_B.vC_1 e) + (S_A.vC_0 e - S_B.vC_0 e)) / 2 =
           coboundary G S_A.phi_mid e - coboundary G S_B.phi_mid e
      rw [sub_add_sub_comm, m31_sub_div, ← S_A.h_pot_mid e, ← S_B.h_pot_mid e]
    have h_iL_avg : (diL_1 + diL_0) / 2 = diL_mid := by
      show ((S_A.iL_1 e - S_B.iL_1 e) + (S_A.iL_0 e - S_B.iL_0 e)) / 2 =
           S_A.iL_mid e - S_B.iL_mid e
      rw [sub_add_sub_comm, m31_sub_div, ← S_A.h_iL_mid e, ← S_B.h_iL_mid e]
    have h_cap_diff :
        (S_A.C e * sq dvC_1) / 2 - (S_A.C e * sq dvC_0) / 2 = S_A.dt * (dv_mid * diC_mid) := by
      have h_step : S_A.C e * (dvC_1 - dvC_0) = S_A.dt * diC_mid := by
        show S_A.C e * ((S_A.vC_1 e - S_B.vC_1 e) - (S_A.vC_0 e - S_B.vC_0 e)) =
             S_A.dt * (S_A.iC_mid e - S_B.iC_mid e)
        rw [m31_sub_sub_sub_comm, mul_sub]
        have hB_cap : S_A.C e * (S_B.vC_1 e - S_B.vC_0 e) = S_A.dt * S_B.iC_mid e := by
          rw [h_C, h_dt]
          exact S_B.h_cap_step e
        rw [S_A.h_cap_step e, hB_cap, ← mul_sub]
      rw [midpoint_quadratic_diff (S_A.C e) dvC_1 dvC_0, h_step, h_pot_avg,
          mul_assoc S_A.dt diC_mid dv_mid, mul_comm diC_mid dv_mid]
    have h_ind_plus_rl :
        ((S_A.L e * sq diL_1) / 2 - (S_A.L e * sq diL_0) / 2) +
          S_A.dt * (S_A.R_L e * sq diL_mid) =
        S_A.dt * (dv_mid * diL_mid) := by
      have h_step : S_A.L e * (diL_1 - diL_0) = S_A.dt * (dv_mid - S_A.R_L e * diL_mid) := by
        show S_A.L e * ((S_A.iL_1 e - S_B.iL_1 e) - (S_A.iL_0 e - S_B.iL_0 e)) =
             S_A.dt * ((coboundary G S_A.phi_mid e - coboundary G S_B.phi_mid e) -
                       S_A.R_L e * (S_A.iL_mid e - S_B.iL_mid e))
        rw [m31_sub_sub_sub_comm, mul_sub]
        have hB_ind :
            S_A.L e * (S_B.iL_1 e - S_B.iL_0 e) =
              S_A.dt * (coboundary G S_B.phi_mid e - S_A.R_L e * S_B.iL_mid e) := by
          rw [h_L, h_dt, h_RL]
          exact S_B.h_ind_step e
        rw [S_A.h_ind_step e, hB_ind, ← mul_sub S_A.dt,
            m31_sub_sub_sub_comm, ← mul_sub (S_A.R_L e)]
      rw [midpoint_quadratic_diff (S_A.L e) diL_1 diL_0, h_step, h_iL_avg,
          mul_assoc S_A.dt (dv_mid - S_A.R_L e * diL_mid) diL_mid,
          sub_mul, mul_assoc (S_A.R_L e) diL_mid diL_mid]
      have hsq : diL_mid * diL_mid = sq diL_mid := rfl
      rw [hsq, mul_sub S_A.dt (dv_mid * diL_mid) (S_A.R_L e * sq diL_mid), sub_add_cancel]
    have h_ohm_diff :
        S_A.dt * (S_A.G_ohm e * sq dv_mid) = S_A.dt * (dv_mid * diR_mid) := by
      have hR : dv_mid * diR_mid = S_A.G_ohm e * sq dv_mid := by
        show dv_mid * (S_A.iR_mid e - S_B.iR_mid e) = S_A.G_ohm e * (dv_mid * dv_mid)
        have hB_ohm : S_B.iR_mid e = S_A.G_ohm e * coboundary G S_B.phi_mid e := by
          rw [h_G]
          exact S_B.h_ohm_mid e
        rw [S_A.h_ohm_mid e, hB_ohm, ← mul_sub (S_A.G_ohm e),
            ← mul_assoc dv_mid (S_A.G_ohm e) dv_mid,
            mul_comm dv_mid (S_A.G_ohm e),
            mul_assoc (S_A.G_ohm e) dv_mid dv_mid]
      rw [hR]
    have h_diode_diff :
        S_A.dt * (dv_mid * (S_A.i_D e (coboundary G S_A.phi_mid e) -
                            S_A.i_D e (coboundary G S_B.phi_mid e))) =
        S_A.dt * (dv_mid * diD_mid) := by
      have hB_d : S_B.iD_mid e = S_A.i_D e (coboundary G S_B.phi_mid e) := by
        rw [h_iD]
        exact S_B.h_diode_mid e
      show _ = S_A.dt * (dv_mid * (S_A.iD_mid e - S_B.iD_mid e))
      rw [S_A.h_diode_mid e, hB_d]
    have h_ch_diff :
        S_A.i_mid e - S_B.i_mid e = ((diC_mid + diR_mid) + diD_mid) + diL_mid := by
      have hB_ch :
          S_B.i_mid e =
            (((S_B.iC_mid e + S_B.iR_mid e) + S_B.iD_mid e) + S_B.iL_mid e) - S_A.iS_bar e := by
        rw [h_src]
        exact S_B.h_channel_sum e
      rw [S_A.h_channel_sum e, hB_ch, m31_sub_right_cancel_diff,
          ← sub_add_sub_comm _ _ (S_A.iL_mid e) (S_B.iL_mid e),
          ← sub_add_sub_comm _ _ (S_A.iD_mid e) (S_B.iD_mid e),
          ← sub_add_sub_comm (S_A.iC_mid e) (S_B.iC_mid e) (S_A.iR_mid e) (S_B.iR_mid e)]
    have h_sub_pair : ∀ a b c d : F, (a + b) - (c + d) = (a - c) + (b - d) :=
      fun a b c d => (sub_add_sub_comm a c b d).symm
    rw [h_sub_pair,
        mul_add S_A.dt (S_A.G_ohm e * sq dv_mid) (S_A.R_L e * sq diL_mid),
        m31_five_term_rearrange,
        h_cap_diff, h_ohm_diff, h_diode_diff, h_ind_plus_rl,
        h_ch_diff,
        mul_add dv_mid ((diC_mid + diR_mid) + diD_mid) diL_mid,
        mul_add dv_mid (diC_mid + diR_mid) diD_mid,
        mul_add dv_mid diC_mid diR_mid,
        mul_add S_A.dt _ (dv_mid * diL_mid),
        mul_add S_A.dt _ (dv_mid * diD_mid),
        mul_add S_A.dt (dv_mid * diC_mid) (dv_mid * diR_mid)]
  rw [← h_orth]
  unfold incrementalStoredEnergy incrementalStepOhmDiss incrementalStepDiodeDiss dot
  rw [← finSum_sub,
      mul_finSum E S_A.dt,
      mul_finSum E S_A.dt,
      mul_finSum E S_A.dt,
      ← finSum_add,
      ← finSum_add]
  exact finSum_congr h_edge

/-- **Theorem 34.4a (`emergent_two_trajectory_l2_contraction`)**:
    **Unconditional Two-Trajectory $L^2$ Contraction (No-Chaos / Incremental Passivity)**:
    For ANY two trajectories `S_A` and `S_B` sharing `(C, L, G_ohm, R_L, i_D, dt)` and driven by
    the **EXACT SAME arbitrary external waveform** `S_A.iS_bar = S_B.iS_bar`, whenever `0 ≤ dt`,
    `0 ≤ G_ohm e`, `0 ≤ R_L e`, and each nonlinear channel `i_D e` is incrementally passive
    (e.g. `IsDriftDiffusionDiode`, open RLC branch, diode-connected MOSFET, or driven-gate MOSFET),
    the $L^2$ reactive distance contracts unconditionally: `E_diff_1 ≤ E_diff_0`! -/
theorem emergent_two_trajectory_l2_contraction {V E : Nat} {G : CircuitGraph V E}
    (S_A S_B : ForcedNonlinearRLCDiodeStep (F := F) G)
    (h_dt  : S_A.dt = S_B.dt)
    (h_C   : S_A.C = S_B.C)
    (h_L   : S_A.L = S_B.L)
    (h_G   : S_A.G_ohm = S_B.G_ohm)
    (h_RL  : S_A.R_L = S_B.R_L)
    (h_iD  : S_A.i_D = S_B.i_D)
    (h_src : S_A.iS_bar = S_B.iS_bar)
    (hdt   : (0 : F) ≤ S_A.dt)
    (hG    : ∀ e : Fin E, (0 : F) ≤ S_A.G_ohm e)
    (hRL   : ∀ e : Fin E, (0 : F) ≤ S_A.R_L e)
    (hD    : ∀ e : Fin E, IsIncrementallyPassiveChannel (S_A.i_D e)) :
    incrementalStoredEnergy S_A.C S_A.L S_A.vC_1 S_B.vC_1 S_A.iL_1 S_B.iL_1 ≤
    incrementalStoredEnergy S_A.C S_A.L S_A.vC_0 S_B.vC_0 S_A.iL_0 S_B.iL_0 := by
  have h_bal :=
    emergent_two_trajectory_incremental_balance S_A S_B h_dt h_C h_L h_G h_RL h_iD h_src
  rw [add_assoc] at h_bal
  have h_diff_eq :
      incrementalStoredEnergy S_A.C S_A.L S_A.vC_0 S_B.vC_0 S_A.iL_0 S_B.iL_0 -
      incrementalStoredEnergy S_A.C S_A.L S_A.vC_1 S_B.vC_1 S_A.iL_1 S_B.iL_1 =
        incrementalStepOhmDiss S_A S_B + incrementalStepDiodeDiss S_A S_B := by
    rw [← neg_sub (incrementalStoredEnergy S_A.C S_A.L S_A.vC_1 S_B.vC_1 S_A.iL_1 S_B.iL_1)]
    exact (eq_neg_of_add_eq_zero h_bal).symm
  have h_ohm_nn : (0 : F) ≤ incrementalStepOhmDiss S_A S_B :=
    mul_nonneg hdt (finSum_nonneg E _ (fun e =>
      add_nonneg (mul_nonneg (hG e) (sq_nonneg _))
                 (mul_nonneg (hRL e) (sq_nonneg _))))
  have h_diode_nn : (0 : F) ≤ incrementalStepDiodeDiss S_A S_B :=
    mul_nonneg hdt (finSum_nonneg E _ (fun e => hD e _ _))
  apply hyst_sub_nonneg_iff.mp
  rw [h_diff_eq]
  exact add_nonneg h_ohm_nn h_diode_nn

/-- Direct specialization of `emergent_two_trajectory_l2_contraction` when every branch carries
    a `IsDriftDiffusionDiode` (matching Module 10's `hD : ∀ e, IsDriftDiffusionDiode (S.i_D e)`). -/
theorem emergent_two_trajectory_diode_network_contraction {V E : Nat} {G : CircuitGraph V E}
    (S_A S_B : ForcedNonlinearRLCDiodeStep (F := F) G)
    (h_dt  : S_A.dt = S_B.dt)
    (h_C   : S_A.C = S_B.C)
    (h_L   : S_A.L = S_B.L)
    (h_G   : S_A.G_ohm = S_B.G_ohm)
    (h_RL  : S_A.R_L = S_B.R_L)
    (h_iD  : S_A.i_D = S_B.i_D)
    (h_src : S_A.iS_bar = S_B.iS_bar)
    (hdt   : (0 : F) ≤ S_A.dt)
    (hG    : ∀ e : Fin E, (0 : F) ≤ S_A.G_ohm e)
    (hRL   : ∀ e : Fin E, (0 : F) ≤ S_A.R_L e)
    (hD    : ∀ e : Fin E, IsDriftDiffusionDiode (S_A.i_D e)) :
    incrementalStoredEnergy S_A.C S_A.L S_A.vC_1 S_B.vC_1 S_A.iL_1 S_B.iL_1 ≤
    incrementalStoredEnergy S_A.C S_A.L S_A.vC_0 S_B.vC_0 S_A.iL_0 S_B.iL_0 :=
  emergent_two_trajectory_l2_contraction S_A S_B h_dt h_C h_L h_G h_RL h_iD h_src
    hdt hG hRL (fun e => diode_incremental_nonneg_power (hD e))

/-- **Theorem 34.4b (`emergent_two_trajectory_strict_l2_contraction`)**:
    **Strict Two-Trajectory $L^2$ Contraction**:
    Whenever `0 < dt` and at least one active diode or resistor branch `e0 : Fin E` experiences
    a non-zero midpoint voltage difference `coboundary G S_A.phi_mid e0 ≠ coboundary G S_B.phi_mid e0`
    (i.e. `dv_mid e0 ≠ 0`), the $L^2$ reactive distance contracts STRICTLY (`E_diff_1 < E_diff_0`),
    forcing asymptotic synchronization of forced trajectories! -/
theorem emergent_two_trajectory_strict_l2_contraction {V E : Nat} {G : CircuitGraph V E}
    (S_A S_B : ForcedNonlinearRLCDiodeStep (F := F) G)
    (h_dt      : S_A.dt = S_B.dt)
    (h_C       : S_A.C = S_B.C)
    (h_L       : S_A.L = S_B.L)
    (h_G       : S_A.G_ohm = S_B.G_ohm)
    (h_RL      : S_A.R_L = S_B.R_L)
    (h_iD      : S_A.i_D = S_B.i_D)
    (h_src     : S_A.iS_bar = S_B.iS_bar)
    (hdt_pos   : (0 : F) < S_A.dt)
    (hG        : ∀ e : Fin E, (0 : F) ≤ S_A.G_ohm e)
    (hRL       : ∀ e : Fin E, (0 : F) ≤ S_A.R_L e)
    (hD        : ∀ e : Fin E, IsIncrementallyPassiveChannel (S_A.i_D e))
    (e0        : Fin E)
    (hdv_ne    : coboundary G S_A.phi_mid e0 - coboundary G S_B.phi_mid e0 ≠ 0)
    (h_active  : IsDriftDiffusionDiode (S_A.i_D e0) ∨ (0 : F) < S_A.G_ohm e0) :
    incrementalStoredEnergy S_A.C S_A.L S_A.vC_1 S_B.vC_1 S_A.iL_1 S_B.iL_1 <
    incrementalStoredEnergy S_A.C S_A.L S_A.vC_0 S_B.vC_0 S_A.iL_0 S_B.iL_0 := by
  have h_bal :=
    emergent_two_trajectory_incremental_balance S_A S_B h_dt h_C h_L h_G h_RL h_iD h_src
  rw [add_assoc] at h_bal
  have h_diff_eq :
      incrementalStoredEnergy S_A.C S_A.L S_A.vC_0 S_B.vC_0 S_A.iL_0 S_B.iL_0 -
      incrementalStoredEnergy S_A.C S_A.L S_A.vC_1 S_B.vC_1 S_A.iL_1 S_B.iL_1 =
        incrementalStepOhmDiss S_A S_B + incrementalStepDiodeDiss S_A S_B := by
    rw [← neg_sub (incrementalStoredEnergy S_A.C S_A.L S_A.vC_1 S_B.vC_1 S_A.iL_1 S_B.iL_1)]
    exact (eq_neg_of_add_eq_zero h_bal).symm
  have hdt : (0 : F) ≤ S_A.dt := le_of_lt hdt_pos
  have h_ohm_term_nn : ∀ e : Fin E,
      (0 : F) ≤ S_A.G_ohm e * sq (coboundary G S_A.phi_mid e - coboundary G S_B.phi_mid e) +
                S_A.R_L e * sq (S_A.iL_mid e - S_B.iL_mid e) :=
    fun e => add_nonneg (mul_nonneg (hG e) (sq_nonneg _)) (mul_nonneg (hRL e) (sq_nonneg _))
  have h_diode_term_nn : ∀ e : Fin E,
      (0 : F) ≤ (coboundary G S_A.phi_mid e - coboundary G S_B.phi_mid e) *
                (S_A.i_D e (coboundary G S_A.phi_mid e) -
                 S_A.i_D e (coboundary G S_B.phi_mid e)) :=
    fun e => hD e _ _
  apply lt_of_sub_pos
  rw [h_diff_eq]
  cases h_active with
  | inl hd_e0 =>
    have h_ohm_nn : (0 : F) ≤ incrementalStepOhmDiss S_A S_B :=
      mul_nonneg hdt (finSum_nonneg E _ h_ohm_term_nn)
    have h_v_ne : coboundary G S_A.phi_mid e0 ≠ coboundary G S_B.phi_mid e0 :=
      fun heq => hdv_ne (sub_eq_zero_iff.mpr heq)
    have h_d0_pos :
        (0 : F) < (coboundary G S_A.phi_mid e0 - coboundary G S_B.phi_mid e0) *
                  (S_A.i_D e0 (coboundary G S_A.phi_mid e0) -
                   S_A.i_D e0 (coboundary G S_B.phi_mid e0)) :=
      diode_incremental_strict_monotone_power hd_e0 h_v_ne
    have h_diode_pos : (0 : F) < incrementalStepDiodeDiss S_A S_B :=
      OrderedField.mul_pos hdt_pos (finSum_pos_of_pos_at E _ h_diode_term_nn e0 h_d0_pos)
    exact add_pos_of_nonneg_of_pos h_ohm_nn h_diode_pos
  | inr hG_e0 =>
    have h_diode_nn : (0 : F) ≤ incrementalStepDiodeDiss S_A S_B :=
      mul_nonneg hdt (finSum_nonneg E _ h_diode_term_nn)
    have h_o0_pos :
        (0 : F) < S_A.G_ohm e0 * sq (coboundary G S_A.phi_mid e0 - coboundary G S_B.phi_mid e0) +
                  S_A.R_L e0 * sq (S_A.iL_mid e0 - S_B.iL_mid e0) :=
      add_pos_of_pos_of_nonneg
        (OrderedField.mul_pos hG_e0 (sq_pos_of_ne_zero hdv_ne))
        (mul_nonneg (hRL e0) (sq_nonneg _))
    have h_ohm_pos : (0 : F) < incrementalStepOhmDiss S_A S_B :=
      OrderedField.mul_pos hdt_pos (finSum_pos_of_pos_at E _ h_ohm_term_nn e0 h_o0_pos)
    exact add_pos_of_pos_of_nonneg h_ohm_pos h_diode_nn

private theorem m31_cumTrajectorySum_zero :
    ∀ (K : Nat), cumTrajectorySum (fun _ => (0 : F)) K = 0
  | 0 => rfl
  | k + 1 => by
    show cumTrajectorySum (fun _ => (0 : F)) k + 0 = 0
    rw [m31_cumTrajectorySum_zero k, add_zero]

private theorem m31_cumTrajectorySum_nonneg (Q : Nat → F) (hQ : ∀ k : Nat, (0 : F) ≤ Q k) :
    ∀ (K : Nat), (0 : F) ≤ cumTrajectorySum Q K
  | 0 => le_refl 0
  | k + 1 => add_nonneg (m31_cumTrajectorySum_nonneg Q hQ k) (hQ k)

/-- **Theorem 34.4c (`emergent_multi_step_trajectory_l2_contraction`)**:
    Telescoping multi-step induction over `K : Nat` variable-`dt_k` steps proves that for ANY two
    forced trajectories driven by the same arbitrary `K`-step waveform (`(E_diff (k+1) - E_diff k) + Q_diff k = 0`
    with `0 ≤ Q_diff k`), cumulative incremental dissipation equals `E_diff 0 - E_diff K` identically
    and `E_diff K ≤ E_diff 0` holds across ALL horizons `K : Nat` (global absence of sensitivity to initial conditions). -/
theorem emergent_multi_step_trajectory_l2_contraction
    (K : Nat) (E_diff Q_diff : Nat → F)
    (h_step : ∀ k : Nat, (E_diff (k + 1) - E_diff k) + Q_diff k = 0)
    (h_diss_nn : ∀ k : Nat, (0 : F) ≤ Q_diff k) :
    (E_diff K - E_diff 0) + cumTrajectorySum Q_diff K = 0 ∧
    E_diff K ≤ E_diff 0 := by
  have h_cons : (E_diff K - E_diff 0) + cumTrajectorySum Q_diff K = 0 := by
    rw [simulator_trajectory_conservation K E_diff Q_diff (fun _ => (0 : F)) h_step,
        m31_cumTrajectorySum_zero K]
  have h_le : E_diff K ≤ E_diff 0 := by
    apply hyst_sub_nonneg_iff.mp
    rw [← neg_sub (E_diff K) (E_diff 0), ← eq_neg_of_add_eq_zero h_cons]
    exact m31_cumTrajectorySum_nonneg Q_diff h_diss_nn K
  exact ⟨h_cons, h_le⟩

private theorem m31_add_eq_zero_of_nonneg {a b : F}
    (ha : (0 : F) ≤ a) (hb : (0 : F) ≤ b) (hab : a + b = 0) :
    a = 0 ∧ b = 0 := by
  cases (le_iff_lt_or_eq 0 a).mp ha with
  | inl hlt =>
    have hpos : (0 : F) < a + b := add_pos_of_pos_of_nonneg hlt hb
    rw [hab] at hpos
    exact False.elim (OrderedField.lt_irrefl 0 hpos)
  | inr heq =>
    have ha0 : a = 0 := heq.symm
    rw [ha0, zero_add] at hab
    exact ⟨ha0, hab⟩

/-- **Helper (`m31_finSum_eq_zero_of_nonneg`)**:
    Constructive zero-sum collapse over `OrderedField F`: if `∀ k, 0 ≤ f k` and `finSum n f = 0`,
    then every summand vanishes identically (`∀ k, f k = 0`). -/
private theorem m31_finSum_eq_zero_of_nonneg :
    ∀ (n : Nat) (f : Fin n → F),
      (∀ k : Fin n, (0 : F) ≤ f k) → finSum n f = 0 → ∀ k : Fin n, f k = 0
  | 0, _, _, _, k => False.elim (by cases k.isLt)
  | n + 1, f, hf, hsum, k => by
    have h_head_nn : (0 : F) ≤ finSum n (fun i => f (castSuccFin i)) :=
      finSum_nonneg n _ (fun i => hf (castSuccFin i))
    have h_split := m31_add_eq_zero_of_nonneg h_head_nn (hf (lastFin n)) hsum
    cases lt_or_eq_of_lt_succ k.isLt with
    | inl hlt =>
      let w : Fin n := ⟨k.val, hlt⟩
      have hk : k = castSuccFin w := fin_eq_of_val_eq rfl
      rw [hk]
      exact m31_finSum_eq_zero_of_nonneg n (fun i => f (castSuccFin i))
        (fun i => hf (castSuccFin i)) h_split.1 w
    | inr heq =>
      have hk : k = lastFin n := fin_eq_of_val_eq heq
      rw [hk]
      exact h_split.2

theorem m31_half_weighted_sq_nonneg {M : F} (hM : (0 : F) < M) (x : F) :
    (0 : F) ≤ (M * sq x) / 2 := by
  rw [div_eq_mul_inv]
  exact mul_nonneg (mul_nonneg (le_of_lt hM) (sq_nonneg x)) (le_of_lt (inv_pos two_pos))

theorem m31_eq_of_half_weighted_sq_eq_zero {M a b : F}
    (hM : (0 : F) < M) (h0 : (M * sq (a - b)) / 2 = 0) :
    a = b := by
  cases OrderedField.lt_trichotomy a b with
  | inl hlt =>
    have hne : a - b ≠ 0 := fun hz => OrderedField.lt_irrefl b ((sub_eq_zero_iff.mp hz) ▸ hlt)
    have hpos : (0 : F) < (M * sq (a - b)) / 2 :=
      div_pos (OrderedField.mul_pos hM (sq_pos_of_ne_zero hne)) two_pos
    rw [h0] at hpos
    exact False.elim (OrderedField.lt_irrefl 0 hpos)
  | inr hrest =>
    cases hrest with
    | inl heq => exact heq
    | inr hgt =>
      have hne : a - b ≠ 0 := ne_of_gt (sub_pos_of_lt hgt)
      have hpos : (0 : F) < (M * sq (a - b)) / 2 :=
        div_pos (OrderedField.mul_pos hM (sq_pos_of_ne_zero hne)) two_pos
      rw [h0] at hpos
      exact False.elim (OrderedField.lt_irrefl 0 hpos)

/-- **Theorem 34.5a (`emergent_multi_node_implicit_step_uniqueness`)**:
    **Global Uniqueness of the Multi-Node Nonlinear Implicit-Midpoint MNA Step**:
    As an immediate corollary of `emergent_two_trajectory_l2_contraction`, if `S_A` and `S_B`
    start from the **same initial state** (`∀ e, S_A.vC_0 e = S_B.vC_0 e ∧ S_A.iL_0 e = S_B.iL_0 e`)
    under the **same external source** (`S_A.iS_bar = S_B.iS_bar`) with `0 < C e`, `0 < L e`,
    `0 ≤ G_ohm e`, `0 ≤ R_L e`, and `0 ≤ dt`, then `E_diff_1 = 0` AND every post-step capacitor
    voltage and inductor current is uniquely determined across the entire arbitrary graph `G`:
    `∀ e : Fin E, S_A.vC_1 e = S_B.vC_1 e ∧ S_A.iL_1 e = S_B.iL_1 e`! -/
theorem emergent_multi_node_implicit_step_uniqueness {V E : Nat} {G : CircuitGraph V E}
    (S_A S_B : ForcedNonlinearRLCDiodeStep (F := F) G)
    (h_dt    : S_A.dt = S_B.dt)
    (h_C     : S_A.C = S_B.C)
    (h_L     : S_A.L = S_B.L)
    (h_G     : S_A.G_ohm = S_B.G_ohm)
    (h_RL    : S_A.R_L = S_B.R_L)
    (h_iD    : S_A.i_D = S_B.i_D)
    (h_src   : S_A.iS_bar = S_B.iS_bar)
    (hdt     : (0 : F) ≤ S_A.dt)
    (hCL_pos : ∀ e : Fin E, (0 : F) < S_A.C e ∧ (0 : F) < S_A.L e)
    (hG      : ∀ e : Fin E, (0 : F) ≤ S_A.G_ohm e)
    (hRL     : ∀ e : Fin E, (0 : F) ≤ S_A.R_L e)
    (hD      : ∀ e : Fin E, IsIncrementallyPassiveChannel (S_A.i_D e))
    (h_init  : ∀ e : Fin E, S_A.vC_0 e = S_B.vC_0 e ∧ S_A.iL_0 e = S_B.iL_0 e) :
    incrementalStoredEnergy S_A.C S_A.L S_A.vC_1 S_B.vC_1 S_A.iL_1 S_B.iL_1 = 0 ∧
    (∀ e : Fin E, S_A.vC_1 e = S_B.vC_1 e ∧ S_A.iL_1 e = S_B.iL_1 e) := by
  have h_e0 : incrementalStoredEnergy S_A.C S_A.L S_A.vC_0 S_B.vC_0 S_A.iL_0 S_B.iL_0 = 0 := by
    unfold incrementalStoredEnergy
    calc finSum E (fun e =>
            (S_A.C e * sq (S_A.vC_0 e - S_B.vC_0 e)) / 2 +
            (S_A.L e * sq (S_A.iL_0 e - S_B.iL_0 e)) / 2)
      _ = finSum E (fun _ => (0 : F)) := by
          apply finSum_congr
          intro e
          unfold sq
          rw [(h_init e).1, (h_init e).2, sub_self, sub_self,
              mul_zero, mul_zero, mul_zero, div_eq_mul_inv, zero_mul, add_zero]
      _ = 0 := finSum_zero E
  have h_le :
      incrementalStoredEnergy S_A.C S_A.L S_A.vC_1 S_B.vC_1 S_A.iL_1 S_B.iL_1 ≤ 0 := by
    rw [← h_e0]
    exact emergent_two_trajectory_l2_contraction S_A S_B h_dt h_C h_L h_G h_RL h_iD h_src
      hdt hG hRL hD
  have h_term_nn : ∀ e : Fin E,
      (0 : F) ≤ (S_A.C e * sq (S_A.vC_1 e - S_B.vC_1 e)) / 2 +
                (S_A.L e * sq (S_A.iL_1 e - S_B.iL_1 e)) / 2 :=
    fun e => add_nonneg
      (m31_half_weighted_sq_nonneg (hCL_pos e).1 _)
      (m31_half_weighted_sq_nonneg (hCL_pos e).2 _)
  have h_ge :
      (0 : F) ≤ incrementalStoredEnergy S_A.C S_A.L S_A.vC_1 S_B.vC_1 S_A.iL_1 S_B.iL_1 :=
    finSum_nonneg E _ h_term_nn
  have h_e1_zero :
      incrementalStoredEnergy S_A.C S_A.L S_A.vC_1 S_B.vC_1 S_A.iL_1 S_B.iL_1 = 0 :=
    hyst_le_antisymm h_le h_ge
  refine ⟨h_e1_zero, ?_⟩
  intro e
  have h_edge_zero :=
    m31_finSum_eq_zero_of_nonneg E _ h_term_nn h_e1_zero e
  have h_pair_zero :=
    m31_add_eq_zero_of_nonneg
      (m31_half_weighted_sq_nonneg (hCL_pos e).1 _)
      (m31_half_weighted_sq_nonneg (hCL_pos e).2 _)
      h_edge_zero
  exact ⟨m31_eq_of_half_weighted_sq_eq_zero (hCL_pos e).1 h_pair_zero.1,
         m31_eq_of_half_weighted_sq_eq_zero (hCL_pos e).2 h_pair_zero.2⟩

/-- **Theorem 34.5b (`emergent_multi_node_implicit_branch_observables_unique`)**:
    When `0 < dt`, global uniqueness of the post-step reactive state `(vC_1, iL_1)` further forces
    uniqueness of EVERY midpoint branch potential drop `coboundary G phi_mid e` and EVERY midpoint
    branch current (`iC_mid`, `iR_mid`, `iD_mid`, `iL_mid`, and total `i_mid`) across the entire
    nonlinear network `G`. -/
theorem emergent_multi_node_implicit_branch_observables_unique {V E : Nat} {G : CircuitGraph V E}
    (S_A S_B : ForcedNonlinearRLCDiodeStep (F := F) G)
    (h_dt    : S_A.dt = S_B.dt)
    (h_C     : S_A.C = S_B.C)
    (h_L     : S_A.L = S_B.L)
    (h_G     : S_A.G_ohm = S_B.G_ohm)
    (h_RL    : S_A.R_L = S_B.R_L)
    (h_iD    : S_A.i_D = S_B.i_D)
    (h_src   : S_A.iS_bar = S_B.iS_bar)
    (hdt_pos : (0 : F) < S_A.dt)
    (hCL_pos : ∀ e : Fin E, (0 : F) < S_A.C e ∧ (0 : F) < S_A.L e)
    (hG      : ∀ e : Fin E, (0 : F) ≤ S_A.G_ohm e)
    (hRL     : ∀ e : Fin E, (0 : F) ≤ S_A.R_L e)
    (hD      : ∀ e : Fin E, IsIncrementallyPassiveChannel (S_A.i_D e))
    (h_init  : ∀ e : Fin E, S_A.vC_0 e = S_B.vC_0 e ∧ S_A.iL_0 e = S_B.iL_0 e) :
    ∀ e : Fin E,
      coboundary G S_A.phi_mid e = coboundary G S_B.phi_mid e ∧
      S_A.iC_mid e = S_B.iC_mid e ∧
      S_A.iR_mid e = S_B.iR_mid e ∧
      S_A.iD_mid e = S_B.iD_mid e ∧
      S_A.iL_mid e = S_B.iL_mid e ∧
      S_A.i_mid e = S_B.i_mid e := by
  have h_uniq :=
    (emergent_multi_node_implicit_step_uniqueness S_A S_B h_dt h_C h_L h_G h_RL h_iD h_src
      (le_of_lt hdt_pos) hCL_pos hG hRL hD h_init).2
  intro e
  have hv1 : S_A.vC_1 e = S_B.vC_1 e := (h_uniq e).1
  have hi1 : S_A.iL_1 e = S_B.iL_1 e := (h_uniq e).2
  have hv0 : S_A.vC_0 e = S_B.vC_0 e := (h_init e).1
  have hi0 : S_A.iL_0 e = S_B.iL_0 e := (h_init e).2
  have h_cob : coboundary G S_A.phi_mid e = coboundary G S_B.phi_mid e := by
    rw [S_A.h_pot_mid e, S_B.h_pot_mid e, hv1, hv0]
  have h_iL : S_A.iL_mid e = S_B.iL_mid e := by
    rw [S_A.h_iL_mid e, S_B.h_iL_mid e, hi1, hi0]
  have h_iR : S_A.iR_mid e = S_B.iR_mid e := by
    rw [S_A.h_ohm_mid e, S_B.h_ohm_mid e, ← h_G, h_cob]
  have h_iD_eq : S_A.iD_mid e = S_B.iD_mid e := by
    rw [S_A.h_diode_mid e, S_B.h_diode_mid e, ← h_iD, h_cob]
  have h_iC : S_A.iC_mid e = S_B.iC_mid e := by
    apply eq_of_mul_right_cancel (ne_of_gt hdt_pos)
    have h1 : S_A.iC_mid e * S_A.dt = S_A.C e * (S_A.vC_1 e - S_A.vC_0 e) := by
      rw [mul_comm, ← S_A.h_cap_step e]
    have h2 : S_B.iC_mid e * S_A.dt = S_A.C e * (S_A.vC_1 e - S_A.vC_0 e) := by
      rw [mul_comm, h_dt, ← S_B.h_cap_step e, ← h_C, hv1, hv0]
    exact h1.trans h2.symm
  have h_i : S_A.i_mid e = S_B.i_mid e := by
    rw [S_A.h_channel_sum e, S_B.h_channel_sum e, h_iC, h_iR, h_iD_eq, h_iL, h_src]
  exact ⟨h_cob, h_iC, h_iR, h_iD_eq, h_iL, h_i⟩

end IncrementalContractionAndUniquenessModule
