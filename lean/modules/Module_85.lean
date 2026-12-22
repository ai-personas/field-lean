/-! ## Module 85: Ambient Evaporation-Driven Hydrovoltaic Streaming-Potential Nanogenerators — Shattering "Pure Room-Temperature Water Without Dams, Light, or Fuel Cannot Generate Continuous DC Electricity" (`Init`-Only, Zero `Classical.choice`) -/

section HydrovoltaicStreamingPotentialEvaporationElectricityModule

variable {F : Type u} [OrderedField F]

/-! ### Part I: Constructive Ordered-Field Rational & Quadratic Transport Helpers -/

/-- Doubling over any `OrderedField F`: `2 * a = a + a`. -/
private theorem m85_two_mul (a : F) : (2 : F) * a = a + a := by
  calc (2 : F) * a = ((1 : F) + 1) * a := rfl
    _ = 1 * a + 1 * a := add_mul 1 1 a
    _ = a + a := by rw [one_mul]

/-- Parity invariance of `sq`: `sq (-a) = sq a`. -/
private theorem m85_sq_neg (a : F) : sq (-a) = sq a := neg_mul_neg a a

/-- Multiplicativity of `sq`: `sq (a * b) = sq a * sq b`. -/
private theorem m85_sq_mul (a b : F) : sq (a * b) = sq a * sq b := mul_mul_mul_comm a b a b

/-- Quotient rule for `sq`: `sq (a / b) = sq a / sq b` for `b ≠ 0`. -/
private theorem m85_sq_div (a b : F) (hb : b ≠ 0) : sq (a / b) = sq a / sq b := by
  have hb2 : sq b ≠ 0 := mul_ne_zero hb hb
  apply eq_of_mul_right_cancel hb2
  rw [div_mul_cancel _ hb2]
  unfold sq
  rw [mul_mul_mul_comm (a / b) (a / b) b b, div_mul_cancel a hb]

/-- Associativity of multiplication with division: `a * (b / c) = (a * b) / c`. -/
private theorem m85_mul_div_assoc (a b c : F) : a * (b / c) = (a * b) / c := by
  rw [div_eq_mul_inv, ← mul_assoc, ← div_eq_mul_inv]

/-- Common-denominator subtraction: `a / c - b / c = (a - b) / c`. -/
private theorem m85_div_sub_div_same (a b c : F) : a / c - b / c = (a - b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ← sub_mul, ← div_eq_mul_inv]

/-- Non-negative quotient over a strictly positive denominator. -/
private theorem m85_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) : (0 : F) ≤ a / b := by
  rw [div_eq_mul_inv]
  exact mul_nonneg ha (le_of_lt (inv_pos hb))

/-- Strict division monotonicity for a positive denominator: `a < b → 0 < c → a / c < b / c`. -/
private theorem m85_div_lt_div_of_pos_right {a b c : F} (hab : a < b) (hc : (0 : F) < c) :
    a / c < b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_lt_mul_of_pos_right hab (inv_pos hc)

/-- Binomial square expansion of a sum: `sq (a + b) = (sq a + sq b) + (a * b + a * b)`. -/
private theorem m85_sq_add (a b : F) : sq (a + b) = (sq a + sq b) + (a * b + a * b) := by
  unfold sq
  rw [add_mul, mul_add, mul_add, mul_comm b a,
      add_comm (a * b) (b * b), add_add_add_comm]

/-- Binomial square expansion of a difference: `sq (a - b) = (sq a + sq b) - (a * b + a * b)`. -/
private theorem m85_sq_sub (a b : F) : sq (a - b) = (sq a + sq b) - (a * b + a * b) := by
  unfold sq
  rw [sub_mul, mul_sub, mul_sub, mul_comm b a,
      sub_eq_add_neg (a * a - a * b) (a * b - b * b), neg_sub (a * b) (b * b),
      sub_eq_add_neg (a * a) (a * b), sub_eq_add_neg (b * b) (a * b),
      add_add_add_comm (a * a) (-(a * b)) (b * b) (-(a * b)),
      ← neg_add (a * b) (a * b), ← sub_eq_add_neg (a * a + b * b) (a * b + a * b)]

/-- Exact algebraic completion-of-the-square kernel (zero calculus!):
    `sq (a + b) - (4 * a) * b = sq (b - a)`. -/
private theorem m85_add_sq_sub_four_mul (a b : F) : sq (a + b) - (4 * a) * b = sq (b - a) := by
  have h4 : (4 * a) * b = (a * b + a * b) + (a * b + a * b) := by
    show (((2 : F) + 2) * a) * b = (a * b + a * b) + (a * b + a * b)
    rw [add_mul 2 2 a, m85_two_mul a, add_mul (a + a) (a + a) b, add_mul a a b]
  rw [m85_sq_add a b, m85_sq_sub b a, add_comm (sq b) (sq a), mul_comm b a, h4]
  let S := sq a + sq b
  let P := a * b + a * b
  show (S + P) - (P + P) = S - P
  rw [sub_eq_add_neg (S + P) (P + P), neg_add P P, ← add_assoc (S + P) (-P) (-P),
      add_assoc S P (-P), add_neg_cancel P, add_zero, ← sub_eq_add_neg S P]

/-- Constructive natural-number embedding into any `OrderedField F`. -/
def m85_nat_embed : Nat → F
  | 0 => 0
  | n + 1 => m85_nat_embed n + 1

/-- Non-negativity of embedded natural numbers: `0 ≤ m85_nat_embed n`. -/
theorem m85_nat_embed_nonneg : ∀ n : Nat, (0 : F) ≤ m85_nat_embed n
  | 0 => le_refl 0
  | n + 1 => add_nonneg (m85_nat_embed_nonneg n) (le_of_lt OrderedField.zero_lt_one)

/-- Strict positivity of any positive embedded natural number `n + 1`: `0 < m85_nat_embed (n + 1)`. -/
theorem m85_nat_embed_succ_pos (n : Nat) : (0 : F) < m85_nat_embed (n + 1) :=
  add_pos_of_nonneg_of_pos (m85_nat_embed_nonneg n) OrderedField.zero_lt_one

/-! ### Part II: Coupled Nanopore Onsager Electrokinetic Matrix & Equilibrium No-Go -/

/-- Linearized two-port Onsager electrokinetic transport coefficients of a water-filled pore:
    `L_pp` (hydraulic permeability), `L_pe` (electro-osmotic mobility), `L_ep` (streaming-current
    coupling), and `L_ee` (total nanopore ionic conductance). -/
structure m85_OnsagerNanopore (F : Type u) where
  L_pp : F
  L_pe : F
  L_ep : F
  L_ee : F

/-- Thermodynamic determinant `det L = L_pp * L_ee - L_ep^2` of the Onsager streaming matrix. -/
def m85_onsager_det (cell : m85_OnsagerNanopore F) : F := cell.L_pp * cell.L_ee - sq cell.L_ep

/-- Physical admissibility of a passive isothermal Onsager electrokinetic nanopore:
    Onsager reciprocity `L_pe = L_ep`, `L_pp > 0`, `L_ee > 0`, and `L_pp * L_ee - sq L_ep > 0`. -/
structure m85_ValidOnsagerNanopore (cell : m85_OnsagerNanopore F) : Prop where
  reciprocity : cell.L_pe = cell.L_ep
  L_pp_pos    : (0 : F) < cell.L_pp
  L_ee_pos    : (0 : F) < cell.L_ee
  det_pos     : (0 : F) < cell.L_pp * cell.L_ee - sq cell.L_ep

/-- Coupled volumetric water flux `J_vol = L_pp * dP + L_pe * (-V)`. -/
def m85_volumetric_flow (cell : m85_OnsagerNanopore F) (dP V : F) : F :=
  cell.L_pp * dP + cell.L_pe * (-V)

/-- Coupled net ionic electric current `I_ion = L_ep * dP + L_ee * (-V)`. -/
def m85_ionic_current (cell : m85_OnsagerNanopore F) (dP V : F) : F :=
  cell.L_ep * dP + cell.L_ee * (-V)

/-- Internal irreversible thermodynamic dissipation rate `P_diss_int = dP * J_vol + (-V) * I_ion`. -/
def m85_internal_dissipation (cell : m85_OnsagerNanopore F) (dP V : F) : F :=
  dP * m85_volumetric_flow cell dP V + (-V) * m85_ionic_current cell dP V

/-- Electrokinetic open-circuit streaming voltage (`I_ion = 0`): `V_oc = (L_ep / L_ee) * dP`. -/
def m85_open_circuit_voltage (cell : m85_OnsagerNanopore F) (dP : F) : F :=
  (cell.L_ep / cell.L_ee) * dP

/-- Electrokinetic short-circuit streaming current (`V = 0`): `I_sc = L_ep * dP`. -/
def m85_short_circuit_current (cell : m85_OnsagerNanopore F) (dP : F) : F := cell.L_ep * dP

/-- Steady-state DC terminal voltage across an external passive load `G_load`:
    `V_load = (L_ep * dP) / (L_ee + G_load)`. -/
def m85_operating_voltage (cell : m85_OnsagerNanopore F) (dP G_load : F) : F :=
  (cell.L_ep * dP) / (cell.L_ee + G_load)

/-- Continuous DC electrical power delivered into external load `G_load` at voltage `V`. -/
def m85_dc_load_power (G_load V : F) : F := G_load * sq V

/-- Continuous DC electrical power harvested into `G_load` at the KCL operating voltage. -/
def m85_harvested_dc_power (cell : m85_OnsagerNanopore F) (dP G_load : F) : F :=
  G_load * sq ((cell.L_ep * dP) / (cell.L_ee + G_load))

/-- Matched-load peak hydrovoltaic DC electrical power (`G_load = L_ee`):
    `P_DC_max = sq (L_ep * dP) / (4 * L_ee)`. -/
def m85_peak_dc_power (cell : m85_OnsagerNanopore F) (dP : F) : F :=
  sq (cell.L_ep * dP) / (4 * cell.L_ee)

/-- Evaporation-driven hydraulic capillary pump power entering the nanopore: `P_hyd = dP * J_vol`. -/
def m85_hydraulic_pump_power (cell : m85_OnsagerNanopore F) (dP V : F) : F :=
  dP * m85_volumetric_flow cell dP V

/-- Dimensionless electrokinetic energy-conversion figure of merit `alpha_ek = sq L_ep / (L_pp * L_ee)`. -/
def m85_electrokinetic_coupling (cell : m85_OnsagerNanopore F) : F :=
  sq cell.L_ep / (cell.L_pp * cell.L_ee)

/-- Instantaneous hydraulic-to-electrical DC conversion efficiency `eta_ek = P_DC / P_hyd`. -/
def m85_electrokinetic_efficiency (P_DC P_hyd : F) : F := P_DC / P_hyd

/-- Nanopore isothermal Clausius universe entropy production rate `dS_univ = (P_hyd - P_DC) / T_amb`. -/
def m85_clausius_entropy_rate (P_hyd P_DC T_amb : F) : F := (P_hyd - P_DC) / T_amb

/-- Unpumped passive KCL (`I_ion = G_load * V` with `L_ep * dP = 0`, `L_ee > 0`, `G_load ≥ 0`)
    forces unique equilibrium terminal voltage `V = 0`. -/
theorem m85_equilibrium_kcl_unique_zero_voltage
    (cell : m85_OnsagerNanopore F) {dP G_load V : F}
    (h_lee : (0 : F) < cell.L_ee) (h_gload : (0 : F) ≤ G_load)
    (h_src_zero : cell.L_ep * dP = 0)
    (h_kcl : m85_ionic_current cell dP V = G_load * V) : V = 0 := by
  unfold m85_ionic_current at h_kcl
  rw [h_src_zero, zero_add, mul_neg] at h_kcl
  have h_sum_ne : cell.L_ee + G_load ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg h_lee h_gload)
  have h_prod_zero : V * (cell.L_ee + G_load) = 0 * (cell.L_ee + G_load) := by
    rw [zero_mul, mul_add, mul_comm V G_load, ← h_kcl, mul_comm V cell.L_ee, add_neg_cancel]
  exact eq_of_mul_right_cancel h_sum_ne h_prod_zero

/-- **Theorem 85.1 (Flagship 1 — Sealed Saturated Equilibrium or Uncharged Pore Zero-Power No-Go)**:
    In a sealed `100%`-RH vapor-saturated isothermal vessel (`dP_evap = 0`) OR an uncharged neutral
    pore (`cell.L_ep = 0`), open-circuit voltage `V_oc = 0` and short-circuit current `I_sc = 0`
    vanish, KCL across any passive load `G_load > 0` forces `V = 0` (`P_DC = 0`), and at `dP_evap = 0`
    channel output power satisfies `V_any * I_ion(0, V_any) ≤ 0` for all `V_any`. -/
theorem invented_m85_sealed_saturated_equilibrium_water_zero_power_nogo
    (cell : m85_OnsagerNanopore F) {dP_evap G_load V : F}
    (h_lee : (0 : F) < cell.L_ee) (h_gload : (0 : F) < G_load)
    (h_eq_or_neutral : dP_evap = 0 ∨ cell.L_ep = 0) :
    m85_open_circuit_voltage cell dP_evap = 0 ∧
    m85_short_circuit_current cell dP_evap = 0 ∧
    (m85_ionic_current cell dP_evap V = G_load * V →
      V = 0 ∧ m85_dc_load_power G_load V = 0) ∧
    (∀ V_any : F, V_any * m85_ionic_current cell 0 V_any ≤ 0) := by
  have h_vi : m85_open_circuit_voltage cell dP_evap = 0 ∧
      m85_short_circuit_current cell dP_evap = 0 := by
    unfold m85_open_circuit_voltage m85_short_circuit_current
    cases h_eq_or_neutral with
    | inl hdP => rw [hdP, mul_zero, mul_zero]; exact ⟨rfl, rfl⟩
    | inr hLep => rw [hLep, div_eq_mul_inv, zero_mul, zero_mul]; exact ⟨rfl, rfl⟩
  refine ⟨h_vi.1, h_vi.2, ?_, ?_⟩
  · intro h_kcl
    have hV0 : V = 0 :=
      m85_equilibrium_kcl_unique_zero_voltage cell h_lee (le_of_lt h_gload) h_vi.2 h_kcl
    refine ⟨hV0, ?_⟩
    unfold m85_dc_load_power sq
    rw [hV0, mul_zero, mul_zero]
  · intro V_any
    unfold m85_ionic_current
    rw [mul_zero, zero_add, mul_neg, mul_neg, mul_comm cell.L_ee V_any,
        ← mul_assoc V_any V_any cell.L_ee, mul_comm (V_any * V_any) cell.L_ee]
    apply nonpos_of_neg_nonneg
    rw [neg_neg]
    exact mul_nonneg (le_of_lt h_lee) (sq_nonneg V_any)

/-- Under Onsager reciprocity `L_pe = L_ep`, internal nanopore dissipation expands into
    `(L_pp * sq dP - 2 * L_ep * dP * V) + L_ee * sq V`. -/
theorem m85_onsager_symmetric_dissipation_expansion
    (cell : m85_OnsagerNanopore F) (h_rec : cell.L_pe = cell.L_ep) (dP V : F) :
    m85_internal_dissipation cell dP V =
      (cell.L_pp * sq dP - ((cell.L_ep * dP) * V + (cell.L_ep * dP) * V)) +
        cell.L_ee * sq V := by
  unfold m85_internal_dissipation m85_volumetric_flow m85_ionic_current sq
  rw [h_rec, mul_add dP (cell.L_pp * dP) (cell.L_ep * (-V)),
      mul_add (-V) (cell.L_ep * dP) (cell.L_ee * (-V)),
      ← mul_assoc dP cell.L_pp dP, mul_comm dP cell.L_pp, mul_assoc cell.L_pp dP dP,
      mul_neg cell.L_ep V, mul_neg dP (cell.L_ep * V),
      ← mul_assoc dP cell.L_ep V, mul_comm dP cell.L_ep,
      neg_mul V (cell.L_ep * dP), mul_comm V (cell.L_ep * dP),
      mul_neg cell.L_ee V, neg_mul_neg V (cell.L_ee * V),
      ← mul_assoc V cell.L_ee V, mul_comm V cell.L_ee, mul_assoc cell.L_ee V V,
      ← add_assoc, add_assoc (cell.L_pp * (dP * dP)) (-((cell.L_ep * dP) * V)) (-((cell.L_ep * dP) * V)),
      ← neg_add ((cell.L_ep * dP) * V) ((cell.L_ep * dP) * V),
      ← sub_eq_add_neg (cell.L_pp * (dP * dP)) _]

/-- **Theorem 85.2 (Flagship 2 — Onsager Electrokinetic Coupled Transport & Positive-Definite Entropy Dissipation)**:
    For any valid Onsager nanopore (`L_pe = L_ep`, `L_pp > 0`, `L_ee > 0`, `L_pp * L_ee - sq L_ep > 0`):
    1. Exact completion-of-the-square dissipation decomposition:
       `dP * J_vol + (-V) * I_ion = L_pp * sq (dP - (L_ep / L_pp) * V) + ((L_pp * L_ee - sq L_ep) / L_pp) * sq V`,
    2. Global Second-Law non-negativity: `0 ≤ dP * J_vol + (-V) * I_ion` for all `(dP, V)`,
    3. Strict positive definiteness: for every non-zero thermodynamic force `(dP ≠ 0 ∨ V ≠ 0)`,
       `0 < dP * J_vol + (-V) * I_ion`! -/
theorem invented_m85_onsager_electrokinetic_coupled_transport_and_positivity
    (cell : m85_OnsagerNanopore F) (hv : m85_ValidOnsagerNanopore cell) (dP V : F) :
    let J_vol := cell.L_pp * dP + cell.L_pe * (-V)
    let I_ion := cell.L_ep * dP + cell.L_ee * (-V)
    let P_quad :=
      cell.L_pp * sq (dP - (cell.L_ep / cell.L_pp) * V) +
        ((cell.L_pp * cell.L_ee - sq cell.L_ep) / cell.L_pp) * sq V
    dP * J_vol + (-V) * I_ion = P_quad ∧
    (0 : F) ≤ dP * J_vol + (-V) * I_ion ∧
    ((dP ≠ 0 ∨ V ≠ 0) → (0 : F) < dP * J_vol + (-V) * I_ion) := by
  dsimp only
  have hpp_ne : cell.L_pp ≠ 0 := ne_of_gt hv.L_pp_pos
  have h_id :
      dP * (cell.L_pp * dP + cell.L_pe * (-V)) + (-V) * (cell.L_ep * dP + cell.L_ee * (-V)) =
      cell.L_pp * sq (dP - (cell.L_ep / cell.L_pp) * V) +
        ((cell.L_pp * cell.L_ee - sq cell.L_ep) / cell.L_pp) * sq V := by
    change m85_internal_dissipation cell dP V = _
    rw [m85_onsager_symmetric_dissipation_expansion cell hv.reciprocity dP V]
    apply eq_of_mul_right_cancel hpp_ne
    have h_rhs1 :
        (cell.L_pp * sq (dP - (cell.L_ep / cell.L_pp) * V)) * cell.L_pp =
        sq (cell.L_pp * dP - cell.L_ep * V) := by
      calc (cell.L_pp * sq (dP - (cell.L_ep / cell.L_pp) * V)) * cell.L_pp
        _ = sq cell.L_pp * sq (dP - (cell.L_ep / cell.L_pp) * V) := by
            rw [mul_comm (cell.L_pp * _) cell.L_pp, ← mul_assoc]; rfl
        _ = sq (cell.L_pp * (dP - (cell.L_ep / cell.L_pp) * V)) := (m85_sq_mul cell.L_pp _).symm
        _ = sq (cell.L_pp * dP - cell.L_ep * V) := by
            rw [mul_sub, ← mul_assoc cell.L_pp (cell.L_ep / cell.L_pp) V,
                mul_div_cancel_left cell.L_ep hpp_ne]
    have h_rhs2 :
        (((cell.L_pp * cell.L_ee - sq cell.L_ep) / cell.L_pp) * sq V) * cell.L_pp =
        (cell.L_pp * cell.L_ee) * sq V - sq cell.L_ep * sq V := by
      rw [mul_assoc, mul_comm (sq V) cell.L_pp, ← mul_assoc, div_mul_cancel _ hpp_ne, sub_mul]
    rw [add_mul (cell.L_pp * sq (dP - (cell.L_ep / cell.L_pp) * V)) _ cell.L_pp,
        h_rhs1, h_rhs2, m85_sq_sub (cell.L_pp * dP) (cell.L_ep * V),
        m85_sq_mul cell.L_pp dP, m85_sq_mul cell.L_ep V]
    have h_cross : (cell.L_pp * dP) * (cell.L_ep * V) = ((cell.L_ep * dP) * V) * cell.L_pp := by
      rw [mul_mul_mul_comm cell.L_pp dP cell.L_ep V, mul_comm cell.L_pp cell.L_ep,
          mul_comm (cell.L_ep * cell.L_pp) (dP * V), ← mul_assoc (dP * V) cell.L_ep cell.L_pp,
          mul_comm (dP * V) cell.L_ep, mul_assoc cell.L_ep dP V]
    rw [h_cross, ← add_mul ((cell.L_ep * dP) * V) ((cell.L_ep * dP) * V) cell.L_pp]
    let A := sq cell.L_pp * sq dP
    let B := sq cell.L_ep * sq V
    let C := ((cell.L_ep * dP) * V + (cell.L_ep * dP) * V) * cell.L_pp
    let D := (cell.L_pp * cell.L_ee) * sq V
    have h_cancel_B : ((A + B) - C) + (D - B) = (A - C) + D := by
      rw [sub_eq_add_neg (A + B) C, sub_eq_add_neg D B, add_assoc A B (-C),
          add_comm B (-C), ← add_assoc A (-C) B, add_add_add_comm (A + (-C)) B D (-B),
          add_neg_cancel B, add_zero, ← sub_eq_add_neg A C]
    rw [add_mul (cell.L_pp * sq dP - ((cell.L_ep * dP) * V + (cell.L_ep * dP) * V)) (cell.L_ee * sq V) cell.L_pp]
    change (cell.L_pp * sq dP - ((cell.L_ep * dP) * V + (cell.L_ep * dP) * V)) * cell.L_pp +
            (cell.L_ee * sq V) * cell.L_pp = ((A + B) - C) + (D - B)
    rw [h_cancel_B, sub_mul (cell.L_pp * sq dP) _ cell.L_pp]
    have hA : (cell.L_pp * sq dP) * cell.L_pp = A := by
      rw [mul_comm (cell.L_pp * sq dP) cell.L_pp, ← mul_assoc]; rfl
    have hD : (cell.L_ee * sq V) * cell.L_pp = D := by
      rw [mul_comm (cell.L_ee * sq V) cell.L_pp, ← mul_assoc]
    rw [hA, hD]
  have h_c2_pos : (0 : F) < (cell.L_pp * cell.L_ee - sq cell.L_ep) / cell.L_pp :=
    div_pos hv.det_pos hv.L_pp_pos
  have h_t1_nn : (0 : F) ≤ cell.L_pp * sq (dP - (cell.L_ep / cell.L_pp) * V) :=
    mul_nonneg (le_of_lt hv.L_pp_pos) (sq_nonneg _)
  have h_t2_nn : (0 : F) ≤ ((cell.L_pp * cell.L_ee - sq cell.L_ep) / cell.L_pp) * sq V :=
    mul_nonneg (le_of_lt h_c2_pos) (sq_nonneg V)
  refine ⟨h_id, by rw [h_id]; exact add_nonneg h_t1_nn h_t2_nn, ?_⟩
  intro h_nz
  rw [h_id]
  cases OrderedField.lt_trichotomy V 0 with
  | inl hV_lt =>
    have hV_ne : V ≠ 0 := fun h => OrderedField.lt_irrefl 0 (h ▸ hV_lt)
    exact add_pos_of_nonneg_of_pos h_t1_nn (OrderedField.mul_pos h_c2_pos (sq_pos_of_ne_zero hV_ne))
  | inr hV_rest =>
    cases hV_rest with
    | inr hV_gt =>
      exact add_pos_of_nonneg_of_pos h_t1_nn
        (OrderedField.mul_pos h_c2_pos (sq_pos_of_ne_zero (ne_of_gt hV_gt)))
    | inl hV0 =>
      cases h_nz with
      | inr hV_ne => exact False.elim (hV_ne hV0)
      | inl hdP_ne =>
        rw [hV0, mul_zero, sub_zero]
        exact add_pos_of_pos_of_nonneg
          (OrderedField.mul_pos hv.L_pp_pos (sq_pos_of_ne_zero hdP_ne))
          (by unfold sq; rw [mul_zero, mul_zero]; exact le_refl 0)

/-- Converse Second-Law necessity of `det L > 0`: positive internal dissipation along the
    zero-flow counter-pressure line `dP = L_ep / L_pp` at `V = 1` forces `L_pp * L_ee - sq L_ep > 0`. -/
theorem m85_onsager_second_law_forces_positive_determinant
    (cell : m85_OnsagerNanopore F)
    (h_rec : cell.L_pe = cell.L_ep) (h_pp : (0 : F) < cell.L_pp)
    (h_pos_def : ∀ dP V : F, V ≠ 0 → (0 : F) < m85_internal_dissipation cell dP V) :
    (0 : F) < cell.L_pp * cell.L_ee - sq cell.L_ep := by
  have hpp_ne : cell.L_pp ≠ 0 := ne_of_gt h_pp
  let dP0 := cell.L_ep / cell.L_pp
  have h_eval : m85_internal_dissipation cell dP0 1 =
      (cell.L_pp * cell.L_ee - sq cell.L_ep) / cell.L_pp := by
    unfold m85_internal_dissipation m85_volumetric_flow m85_ionic_current
    have h_j0 : cell.L_pp * dP0 + cell.L_pe * (-(1 : F)) = 0 := by
      rw [h_rec, mul_div_cancel_left cell.L_ep hpp_ne, mul_neg, mul_one, ← sub_eq_add_neg, sub_self]
    rw [h_j0, mul_zero, zero_add, neg_mul, one_mul, mul_neg, mul_one]
    apply eq_of_mul_right_cancel hpp_ne
    rw [div_mul_cancel _ hpp_ne, neg_mul, add_mul,
        mul_assoc cell.L_ep dP0 cell.L_pp, div_mul_cancel _ hpp_ne,
        neg_mul cell.L_ee cell.L_pp, neg_add, neg_neg, add_comm,
        mul_comm cell.L_ee cell.L_pp, ← sub_eq_add_neg]
    rfl
  have h_d_pos : (0 : F) < (cell.L_pp * cell.L_ee - sq cell.L_ep) / cell.L_pp := by
    rw [← h_eval]
    exact h_pos_def dP0 1 (ne_of_gt OrderedField.zero_lt_one)
  have h_mul := OrderedField.mul_pos h_d_pos h_pp
  rw [div_mul_cancel _ hpp_ne] at h_mul
  exact h_mul

/-! ### Part III: Ambient Evaporation Capillary Suction, Continuous DC Generation & Load Matching -/

/-- Young–Laplace capillary meniscus suction pressure `dP_cap = (2 * gamma_lv * cos_theta) / r_pore`. -/
def m85_laplace_capillary_pressure (gamma_lv cos_theta r_pore : F) : F :=
  ((2 * gamma_lv) * cos_theta) / r_pore

/-- Steady-state ambient unsaturated evaporation volumetric demand `J_evap = k_evap * (1 - RH)`. -/
def m85_evaporation_demand (k_evap RH : F) : F := k_evap * (1 - RH)

/-- Hydrophilic nanopores (`gamma_lv > 0`, `cos_theta > 0`, `r_pore > 0`) in unsaturated ambient air
    (`RH < 1`, `k_evap > 0`) sustain `dP_cap > 0` and `J_evap > 0` without dams, light, or fuel. -/
theorem m85_young_laplace_evaporation_capillary_pressure_pos
    {gamma_lv cos_theta r_pore k_evap RH : F}
    (h_gam : (0 : F) < gamma_lv) (h_cos : (0 : F) < cos_theta) (h_r : (0 : F) < r_pore)
    (h_kevap : (0 : F) < k_evap) (h_rh_lt1 : RH < 1) :
    (0 : F) < m85_laplace_capillary_pressure gamma_lv cos_theta r_pore ∧
    (0 : F) < m85_evaporation_demand k_evap RH :=
  ⟨div_pos (OrderedField.mul_pos (OrderedField.mul_pos two_pos h_gam) h_cos) h_r,
   OrderedField.mul_pos h_kevap (sub_pos_of_lt h_rh_lt1)⟩

/-- Exact Thévenin–Norton nanopore-load KCL operating-point equivalence:
    `I_ion(dP, V) = G_load * V ↔ V = (L_ep * dP) / (L_ee + G_load) = V_oc * (L_ee / (L_ee + G_load))`. -/
theorem m85_kcl_thevenin_norton_operating_point
    (cell : m85_OnsagerNanopore F) {dP G_load V : F}
    (h_lee : (0 : F) < cell.L_ee) (h_sum_ne : cell.L_ee + G_load ≠ 0) :
    (m85_ionic_current cell dP V = G_load * V ↔ V = m85_operating_voltage cell dP G_load) ∧
    m85_operating_voltage cell dP G_load =
      m85_open_circuit_voltage cell dP * (cell.L_ee / (cell.L_ee + G_load)) := by
  have h_lee_ne : cell.L_ee ≠ 0 := ne_of_gt h_lee
  refine ⟨?_, ?_⟩
  · unfold m85_ionic_current m85_operating_voltage
    apply Iff.trans _ (eq_div_iff_mul_eq h_sum_ne).symm
    constructor
    · intro h_kcl
      calc (cell.L_ee + G_load) * V = cell.L_ee * V + G_load * V := add_mul cell.L_ee G_load V
        _ = cell.L_ee * V + (cell.L_ep * dP + cell.L_ee * (-V)) := by rw [← h_kcl]
        _ = cell.L_ep * dP := by
            rw [mul_neg, add_comm (cell.L_ep * dP) (-(cell.L_ee * V)),
                ← add_assoc (cell.L_ee * V) (-(cell.L_ee * V)) (cell.L_ep * dP),
                add_neg_cancel, zero_add]
    · intro h_prod
      calc cell.L_ep * dP + cell.L_ee * (-V)
        _ = (cell.L_ee * V + G_load * V) + (-(cell.L_ee * V)) := by
            rw [← add_mul cell.L_ee G_load V, h_prod, mul_neg]
        _ = G_load * V := by
            rw [add_comm (cell.L_ee * V) (G_load * V),
                add_assoc (G_load * V) (cell.L_ee * V) (-(cell.L_ee * V)),
                add_neg_cancel, add_zero]
  · unfold m85_operating_voltage m85_open_circuit_voltage
    apply eq_of_mul_right_cancel h_sum_ne
    rw [div_mul_cancel _ h_sum_ne, mul_assoc _ (cell.L_ee / (cell.L_ee + G_load)) _,
        div_mul_cancel _ h_sum_ne, mul_comm ((cell.L_ep / cell.L_ee) * dP) cell.L_ee,
        ← mul_assoc cell.L_ee (cell.L_ep / cell.L_ee) dP, mul_div_cancel_left cell.L_ep h_lee_ne]

/-- **Theorem 85.3 (Flagship 3 — Continuous DC Electricity Generation from Pure Room-Temperature Water Evaporation)**:
    In unsaturated ambient air (`dP_evap > 0`) across surface-charged nanopores (`cell.L_ep ≠ 0`,
    `cell.L_ee > 0`) connected to any passive electrical load `G_load > 0`:
    1. Open-circuit streaming voltage is non-zero: `V_oc = (L_ep / L_ee) * dP_evap ≠ 0`,
    2. Short-circuit streaming current is non-zero: `I_sc = L_ep * dP_evap ≠ 0`,
    3. Steady-state KCL operating voltage `V_load = (L_ep * dP_evap) / (L_ee + G_load) ≠ 0` is unique,
    4. Continuous DC electrical power delivered to `G_load` is **strictly positive**:
       `P_DC = G_load * sq ((L_ep * dP_evap) / (L_ee + G_load)) > 0`! -/
theorem invented_m85_evaporation_capillary_continuous_dc_electricity_generation
    (cell : m85_OnsagerNanopore F) {dP_evap G_load : F}
    (h_lee : (0 : F) < cell.L_ee) (h_gload : (0 : F) < G_load)
    (h_dp : (0 : F) < dP_evap) (h_lep : cell.L_ep ≠ 0) :
    let V_oc := m85_open_circuit_voltage cell dP_evap
    let I_sc := m85_short_circuit_current cell dP_evap
    let V_load := m85_operating_voltage cell dP_evap G_load
    let P_DC := G_load * sq ((cell.L_ep * dP_evap) / (cell.L_ee + G_load))
    (V_oc = (cell.L_ep / cell.L_ee) * dP_evap ∧ V_oc ≠ 0) ∧
    (I_sc = cell.L_ep * dP_evap ∧ I_sc ≠ 0) ∧
    (m85_ionic_current cell dP_evap V_load = G_load * V_load ∧ V_load ≠ 0) ∧
    (V_load * (G_load * V_load) = P_DC ∧ (0 : F) < P_DC) := by
  dsimp only
  have h_dp_ne : dP_evap ≠ 0 := ne_of_gt h_dp
  have h_sum_pos : (0 : F) < cell.L_ee + G_load := add_pos h_lee h_gload
  have h_sum_ne : cell.L_ee + G_load ≠ 0 := ne_of_gt h_sum_pos
  have h_isc_ne : cell.L_ep * dP_evap ≠ 0 := mul_ne_zero h_lep h_dp_ne
  have h_voc_ne : m85_open_circuit_voltage cell dP_evap ≠ 0 := by
    unfold m85_open_circuit_voltage
    rw [div_eq_mul_inv]
    exact mul_ne_zero (mul_ne_zero h_lep (ne_of_gt (inv_pos h_lee))) h_dp_ne
  have h_vload_ne : m85_operating_voltage cell dP_evap G_load ≠ 0 := by
    unfold m85_operating_voltage
    rw [div_eq_mul_inv]
    exact mul_ne_zero h_isc_ne (ne_of_gt (inv_pos h_sum_pos))
  have h_kcl : m85_ionic_current cell dP_evap (m85_operating_voltage cell dP_evap G_load) =
      G_load * m85_operating_voltage cell dP_evap G_load :=
    ((m85_kcl_thevenin_norton_operating_point cell h_lee h_sum_ne).1).mpr rfl
  have h_pdc_eq : m85_operating_voltage cell dP_evap G_load *
      (G_load * m85_operating_voltage cell dP_evap G_load) =
      G_load * sq ((cell.L_ep * dP_evap) / (cell.L_ee + G_load)) := by
    unfold m85_operating_voltage sq
    rw [← mul_assoc, mul_comm _ G_load, mul_assoc]
  exact ⟨⟨rfl, h_voc_ne⟩, ⟨rfl, h_isc_ne⟩, ⟨h_kcl, h_vload_ne⟩,
    ⟨h_pdc_eq, OrderedField.mul_pos h_gload (sq_pos_of_ne_zero h_vload_ne)⟩⟩

/-- Surface-charge zeta-potential polarity symmetry: reversing nanopore wall charge `L_ep ↦ -L_ep`
    flips `V_oc` and `I_sc` while leaving harvested DC load power `P_DC` strictly invariant. -/
theorem m85_polarity_reversal_surface_charge_sign_symmetry
    (cell : m85_OnsagerNanopore F) (dP_evap G_load : F) :
    let cell_flip : m85_OnsagerNanopore F :=
      { L_pp := cell.L_pp, L_pe := -cell.L_pe, L_ep := -cell.L_ep, L_ee := cell.L_ee }
    m85_open_circuit_voltage cell_flip dP_evap = -(m85_open_circuit_voltage cell dP_evap) ∧
    m85_short_circuit_current cell_flip dP_evap = -(m85_short_circuit_current cell dP_evap) ∧
    m85_harvested_dc_power cell_flip dP_evap G_load =
      m85_harvested_dc_power cell dP_evap G_load := by
  dsimp only
  refine ⟨?_, neg_mul cell.L_ep dP_evap, ?_⟩
  · unfold m85_open_circuit_voltage
    rw [div_eq_mul_inv (-cell.L_ep), div_eq_mul_inv cell.L_ep, neg_mul, neg_mul]
  · unfold m85_harvested_dc_power
    have h_neg_q : ((-cell.L_ep) * dP_evap) / (cell.L_ee + G_load) =
        -((cell.L_ep * dP_evap) / (cell.L_ee + G_load)) := by
      rw [neg_mul, div_eq_mul_inv (-(cell.L_ep * dP_evap)),
          div_eq_mul_inv (cell.L_ep * dP_evap), neg_mul]
    rw [h_neg_q, m85_sq_neg]

/-- **Theorem 85.4 (Flagship 4 — Optimal Load Conductance Matching & Peak Hydrovoltaic DC Power)**:
    Via pure algebraic completion of the square (zero calculus!), for any `L_ee > 0`, `G_load > 0`:
    1. `P_DC_max - P_DC(G_load) = (sq (L_ep * dP_evap) * sq (G_load - L_ee)) / (4 * L_ee * sq (L_ee + G_load)) ≥ 0`,
    2. `P_DC(G_load) ≤ P_DC_max = sq (L_ep * dP_evap) / (4 * L_ee)`,
    3. Exact peak attainment at matched conductance `G_load = L_ee`, and
    4. Strict uniqueness `P_DC(G_load) < P_DC_max` whenever `L_ep ≠ 0`, `dP_evap ≠ 0`, `G_load ≠ L_ee`! -/
theorem invented_m85_optimal_load_conductance_matching_peak_hydrovoltaic_power
    (cell : m85_OnsagerNanopore F) {dP_evap G_load : F}
    (h_lee : (0 : F) < cell.L_ee) (h_gload : (0 : F) < G_load) :
    let P_max := sq (cell.L_ep * dP_evap) / (4 * cell.L_ee)
    let P_load := G_load * sq ((cell.L_ep * dP_evap) / (cell.L_ee + G_load))
    let P_gap :=
      (sq (cell.L_ep * dP_evap) * sq (G_load - cell.L_ee)) /
        ((4 * cell.L_ee) * sq (cell.L_ee + G_load))
    P_max - P_load = P_gap ∧
    (0 : F) ≤ P_gap ∧
    P_load ≤ P_max ∧
    cell.L_ee * sq ((cell.L_ep * dP_evap) / (cell.L_ee + cell.L_ee)) = P_max ∧
    (cell.L_ep ≠ 0 → dP_evap ≠ 0 → G_load ≠ cell.L_ee → P_load < P_max) := by
  dsimp only
  have h_4lee_pos : (0 : F) < 4 * cell.L_ee := OrderedField.mul_pos four_pos h_lee
  have h_4lee_ne : 4 * cell.L_ee ≠ 0 := ne_of_gt h_4lee_pos
  have h_sum_ne : cell.L_ee + G_load ≠ 0 := ne_of_gt (add_pos h_lee h_gload)
  have h_sq_sum_pos : (0 : F) < sq (cell.L_ee + G_load) := sq_pos_of_ne_zero h_sum_ne
  have h_sq_sum_ne : sq (cell.L_ee + G_load) ≠ 0 := ne_of_gt h_sq_sum_pos
  have h_den_pos : (0 : F) < (4 * cell.L_ee) * sq (cell.L_ee + G_load) :=
    OrderedField.mul_pos h_4lee_pos h_sq_sum_pos
  have h_den_ne : (4 * cell.L_ee) * sq (cell.L_ee + G_load) ≠ 0 := ne_of_gt h_den_pos
  let S_src := sq (cell.L_ep * dP_evap)
  have h_diff_id :
      S_src / (4 * cell.L_ee) - G_load * sq ((cell.L_ep * dP_evap) / (cell.L_ee + G_load)) =
      (S_src * sq (G_load - cell.L_ee)) / ((4 * cell.L_ee) * sq (cell.L_ee + G_load)) := by
    rw [m85_sq_div (cell.L_ep * dP_evap) (cell.L_ee + G_load) h_sum_ne]
    apply eq_of_mul_right_cancel h_den_ne
    rw [div_mul_cancel _ h_den_ne, sub_mul,
        ← mul_assoc (S_src / (4 * cell.L_ee)) (4 * cell.L_ee) _, div_mul_cancel _ h_4lee_ne,
        mul_comm (4 * cell.L_ee) (sq (cell.L_ee + G_load)),
        ← mul_assoc (G_load * _) (sq (cell.L_ee + G_load)) (4 * cell.L_ee),
        mul_assoc G_load (S_src / sq (cell.L_ee + G_load)) (sq (cell.L_ee + G_load)),
        div_mul_cancel _ h_sq_sum_ne, mul_comm G_load S_src,
        mul_assoc S_src G_load (4 * cell.L_ee), mul_comm G_load (4 * cell.L_ee),
        ← mul_sub S_src (sq (cell.L_ee + G_load)) ((4 * cell.L_ee) * G_load),
        m85_add_sq_sub_four_mul cell.L_ee G_load]
  have h_gap_nn : (0 : F) ≤ (S_src * sq (G_load - cell.L_ee)) /
      ((4 * cell.L_ee) * sq (cell.L_ee + G_load)) :=
    m85_div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) h_den_pos
  have h_le_max : G_load * sq ((cell.L_ep * dP_evap) / (cell.L_ee + G_load)) ≤
      S_src / (4 * cell.L_ee) := by
    apply hyst_sub_nonneg_iff.mp; rw [h_diff_id]; exact h_gap_nn
  have h_match : cell.L_ee * sq ((cell.L_ep * dP_evap) / (cell.L_ee + cell.L_ee)) =
      S_src / (4 * cell.L_ee) := by
    have h_2lee_ne : cell.L_ee + cell.L_ee ≠ 0 := ne_of_gt (add_pos h_lee h_lee)
    have h_sq_2lee : sq (cell.L_ee + cell.L_ee) = (4 * cell.L_ee) * cell.L_ee := by
      rw [← m85_two_mul cell.L_ee, m85_sq_mul 2 cell.L_ee]
      have h22 : sq (2 : F) = 4 := by unfold sq; rw [m85_two_mul 2]; rfl
      rw [h22]; unfold sq; rw [mul_assoc 4 cell.L_ee cell.L_ee]
    have h_den2_ne : (4 * cell.L_ee) * cell.L_ee ≠ 0 := mul_ne_zero h_4lee_ne (ne_of_gt h_lee)
    rw [m85_sq_div _ _ h_2lee_ne, h_sq_2lee]
    apply eq_of_mul_right_cancel h_4lee_ne
    rw [div_mul_cancel _ h_4lee_ne, mul_comm cell.L_ee _,
        mul_assoc _ cell.L_ee (4 * cell.L_ee), mul_comm cell.L_ee (4 * cell.L_ee),
        div_mul_cancel _ h_den2_ne]
  refine ⟨h_diff_id, h_gap_nn, h_le_max, h_match, ?_⟩
  intro h_lep h_dp h_gne
  apply lt_of_sub_pos
  rw [h_diff_id]
  exact div_pos
    (OrderedField.mul_pos (sq_pos_of_ne_zero (mul_ne_zero h_lep h_dp))
      (sq_pos_of_ne_zero (fun hz => h_gne (sub_eq_zero_iff.mp hz))))
    h_den_pos

/-- At conductance matching `G_load = L_ee`, terminal voltage equals `V_oc / 2`, load current
    equals `I_sc / 2`, and peak DC power equals `(V_oc * I_sc) / 4`. -/
theorem m85_matched_load_half_voc_half_isc_quarter_product
    (cell : m85_OnsagerNanopore F) {dP_evap : F} (h_lee : (0 : F) < cell.L_ee) :
    m85_operating_voltage cell dP_evap cell.L_ee = m85_open_circuit_voltage cell dP_evap / 2 ∧
    cell.L_ee * m85_operating_voltage cell dP_evap cell.L_ee =
      m85_short_circuit_current cell dP_evap / 2 ∧
    m85_peak_dc_power cell dP_evap =
      (m85_open_circuit_voltage cell dP_evap * m85_short_circuit_current cell dP_evap) / 4 := by
  have h_lee_ne : cell.L_ee ≠ 0 := ne_of_gt h_lee
  have h_2lee_ne : cell.L_ee + cell.L_ee ≠ 0 := ne_of_gt (add_pos h_lee h_lee)
  have h_v : m85_operating_voltage cell dP_evap cell.L_ee =
      m85_open_circuit_voltage cell dP_evap / 2 := by
    unfold m85_operating_voltage m85_open_circuit_voltage
    apply eq_of_mul_right_cancel h_2lee_ne
    rw [div_mul_cancel _ h_2lee_ne, ← m85_two_mul cell.L_ee,
        ← mul_assoc (_ / 2) 2 cell.L_ee, div_mul_cancel _ two_ne_zero,
        mul_comm ((cell.L_ep / cell.L_ee) * dP_evap) cell.L_ee,
        ← mul_assoc cell.L_ee (cell.L_ep / cell.L_ee) dP_evap,
        mul_div_cancel_left cell.L_ep h_lee_ne]
  have h_i : cell.L_ee * m85_operating_voltage cell dP_evap cell.L_ee =
      m85_short_circuit_current cell dP_evap / 2 := by
    rw [h_v]
    unfold m85_open_circuit_voltage m85_short_circuit_current
    apply eq_of_mul_right_cancel two_ne_zero
    rw [div_mul_cancel _ two_ne_zero, mul_assoc cell.L_ee _ 2, div_mul_cancel _ two_ne_zero,
        ← mul_assoc cell.L_ee (cell.L_ep / cell.L_ee) dP_evap,
        mul_div_cancel_left cell.L_ep h_lee_ne]
  have h_p : m85_peak_dc_power cell dP_evap =
      (m85_open_circuit_voltage cell dP_evap * m85_short_circuit_current cell dP_evap) / 4 := by
    unfold m85_peak_dc_power m85_open_circuit_voltage m85_short_circuit_current sq
    have h_4lee_ne : 4 * cell.L_ee ≠ 0 := ne_of_gt (OrderedField.mul_pos four_pos h_lee)
    apply eq_of_mul_right_cancel h_4lee_ne
    rw [div_mul_cancel _ h_4lee_ne, ← mul_assoc (_ / 4) 4 cell.L_ee,
        div_mul_cancel _ four_ne_zero,
        mul_comm (((cell.L_ep / cell.L_ee) * dP_evap) * (cell.L_ep * dP_evap)) cell.L_ee,
        ← mul_assoc cell.L_ee ((cell.L_ep / cell.L_ee) * dP_evap) (cell.L_ep * dP_evap),
        ← mul_assoc cell.L_ee (cell.L_ep / cell.L_ee) dP_evap,
        mul_div_cancel_left cell.L_ep h_lee_ne]
  exact ⟨h_v, h_i, h_p⟩

/-! ### Part IV: Electro-Viscous Flow Retardation, First-Law Conservation, Figure of Merit & Clausius Second Law -/

/-- **Theorem 85.5 (Flagship 5 — Electrokinetic Back-Streaming Electro-Viscous Flow Retardation Law)**:
    In any valid surface-charged Onsager nanopore (`cell.L_ep ≠ 0`) under `dP_evap > 0`, building
    open-circuit streaming voltage `V_oc = (L_ep / L_ee) * dP_evap` (`V_oc > 0` for `L_ep > 0`)
    induces electro-osmotic counter-flow slowing capillary flow relative to short circuit while
    keeping flow strictly positive:
    `0 < J_vol(V_oc) = ((L_pp * L_ee - sq L_ep) / L_ee) * dP_evap < L_pp * dP_evap = J_vol(0)`! -/
theorem invented_m85_electrokinetic_back_streaming_flow_retardation_law
    (cell : m85_OnsagerNanopore F) (hv : m85_ValidOnsagerNanopore cell)
    {dP_evap : F} (h_dp : (0 : F) < dP_evap) (h_lep : cell.L_ep ≠ 0) :
    let V_oc := m85_open_circuit_voltage cell dP_evap
    let J_sc := m85_volumetric_flow cell dP_evap 0
    let J_oc := m85_volumetric_flow cell dP_evap V_oc
    J_sc = cell.L_pp * dP_evap ∧
    J_oc = ((cell.L_pp * cell.L_ee - sq cell.L_ep) / cell.L_ee) * dP_evap ∧
    (0 : F) < J_oc ∧
    J_oc < J_sc ∧
    ((0 : F) < cell.L_ep → (0 : F) < V_oc) := by
  dsimp only
  have h_lee_ne : cell.L_ee ≠ 0 := ne_of_gt hv.L_ee_pos
  have h_jsc : m85_volumetric_flow cell dP_evap 0 = cell.L_pp * dP_evap := by
    unfold m85_volumetric_flow; rw [neg_zero, mul_zero, add_zero]
  have h_joc : m85_volumetric_flow cell dP_evap (m85_open_circuit_voltage cell dP_evap) =
      ((cell.L_pp * cell.L_ee - sq cell.L_ep) / cell.L_ee) * dP_evap := by
    unfold m85_volumetric_flow m85_open_circuit_voltage
    rw [hv.reciprocity]
    apply eq_of_mul_right_cancel h_lee_ne
    rw [add_mul, mul_comm ((_ / cell.L_ee) * dP_evap) cell.L_ee,
        ← mul_assoc cell.L_ee (_ / cell.L_ee) dP_evap, mul_div_cancel_left _ h_lee_ne,
        sub_mul, mul_comm (cell.L_pp * dP_evap) cell.L_ee,
        ← mul_assoc cell.L_ee cell.L_pp dP_evap, mul_comm cell.L_ee cell.L_pp,
        mul_neg, neg_mul, ← mul_assoc cell.L_ep (cell.L_ep / cell.L_ee) dP_evap,
        mul_comm (cell.L_ep * (cell.L_ep / cell.L_ee) * dP_evap) cell.L_ee,
        ← mul_assoc cell.L_ee (cell.L_ep * (cell.L_ep / cell.L_ee)) dP_evap,
        mul_comm cell.L_ee (cell.L_ep * (cell.L_ep / cell.L_ee)),
        mul_assoc cell.L_ep (cell.L_ep / cell.L_ee) cell.L_ee,
        div_mul_cancel _ h_lee_ne, ← sub_eq_add_neg]
    rfl
  have h_joc_lt_jsc :
      m85_volumetric_flow cell dP_evap (m85_open_circuit_voltage cell dP_evap) <
      m85_volumetric_flow cell dP_evap 0 := by
    rw [h_joc, h_jsc]
    apply mul_lt_mul_of_pos_right _ h_dp
    apply lt_of_sub_pos
    have h_gap : cell.L_pp - (cell.L_pp * cell.L_ee - sq cell.L_ep) / cell.L_ee =
        sq cell.L_ep / cell.L_ee := by
      apply eq_of_mul_right_cancel h_lee_ne
      rw [sub_mul, div_mul_cancel _ h_lee_ne, div_mul_cancel _ h_lee_ne,
          sub_eq_add_neg (cell.L_pp * cell.L_ee) _, neg_sub,
          add_comm (cell.L_pp * cell.L_ee) _, sub_add_cancel]
    rw [h_gap]
    exact div_pos (sq_pos_of_ne_zero h_lep) hv.L_ee_pos
  exact ⟨h_jsc, h_joc,
    by rw [h_joc]; exact OrderedField.mul_pos (div_pos hv.det_pos hv.L_ee_pos) h_dp,
    h_joc_lt_jsc,
    fun h_pos => OrderedField.mul_pos (div_pos h_pos hv.L_ee_pos) h_dp⟩

/-- Loaded electro-viscous flow interpolation: for any finite passive load `G_load > 0`
    (`dP_evap > 0`, `L_ep ≠ 0`), `J_vol(V_oc) < J_vol(V_load) < J_vol(0)`. -/
theorem m85_loaded_electroviscous_flow_monotone_interpolation
    (cell : m85_OnsagerNanopore F) (hv : m85_ValidOnsagerNanopore cell)
    {dP_evap G_load : F}
    (h_dp : (0 : F) < dP_evap) (h_lep : cell.L_ep ≠ 0) (h_gload : (0 : F) < G_load) :
    let V_oc := m85_open_circuit_voltage cell dP_evap
    let V_load := m85_operating_voltage cell dP_evap G_load
    m85_volumetric_flow cell dP_evap V_oc < m85_volumetric_flow cell dP_evap V_load ∧
    m85_volumetric_flow cell dP_evap V_load < m85_volumetric_flow cell dP_evap 0 := by
  dsimp only
  have h_lee_ne : cell.L_ee ≠ 0 := ne_of_gt hv.L_ee_pos
  have h_sum_pos : (0 : F) < cell.L_ee + G_load := add_pos hv.L_ee_pos h_gload
  have h_sum_ne : cell.L_ee + G_load ≠ 0 := ne_of_gt h_sum_pos
  have h_sq_pos : (0 : F) < sq cell.L_ep := sq_pos_of_ne_zero h_lep
  refine ⟨?_, ?_⟩
  · apply lt_of_sub_pos
    unfold m85_volumetric_flow m85_operating_voltage m85_open_circuit_voltage
    rw [hv.reciprocity]
    have h_diff1 :
        (cell.L_pp * dP_evap + cell.L_ep * (-((cell.L_ep * dP_evap) / (cell.L_ee + G_load)))) -
          (cell.L_pp * dP_evap + cell.L_ep * (-((cell.L_ep / cell.L_ee) * dP_evap))) =
        ((sq cell.L_ep * dP_evap) * G_load) / (cell.L_ee * (cell.L_ee + G_load)) := by
      have h_den_ne : cell.L_ee * (cell.L_ee + G_load) ≠ 0 := mul_ne_zero h_lee_ne h_sum_ne
      rw [mul_neg, mul_neg,
          sub_eq_add_neg (cell.L_pp * dP_evap + _) (cell.L_pp * dP_evap + _),
          neg_add, neg_neg, add_add_add_comm (cell.L_pp * dP_evap) _ (-(cell.L_pp * dP_evap)) _,
          add_neg_cancel, zero_add, add_comm, ← sub_eq_add_neg]
      apply eq_of_mul_right_cancel h_den_ne
      rw [div_mul_cancel _ h_den_ne, sub_mul]
      have h_a : (cell.L_ep * ((cell.L_ep / cell.L_ee) * dP_evap)) *
          (cell.L_ee * (cell.L_ee + G_load)) = (sq cell.L_ep * dP_evap) * (cell.L_ee + G_load) := by
        unfold sq
        rw [← mul_assoc (cell.L_ep * _) cell.L_ee (cell.L_ee + G_load),
            mul_comm (cell.L_ep * ((cell.L_ep / cell.L_ee) * dP_evap)) cell.L_ee,
            ← mul_assoc cell.L_ee cell.L_ep ((cell.L_ep / cell.L_ee) * dP_evap),
            mul_comm cell.L_ee cell.L_ep,
            mul_assoc cell.L_ep cell.L_ee ((cell.L_ep / cell.L_ee) * dP_evap),
            ← mul_assoc cell.L_ee (cell.L_ep / cell.L_ee) dP_evap,
            mul_div_cancel_left cell.L_ep h_lee_ne, ← mul_assoc cell.L_ep cell.L_ep dP_evap]
      have h_b : (cell.L_ep * ((cell.L_ep * dP_evap) / (cell.L_ee + G_load))) *
          (cell.L_ee * (cell.L_ee + G_load)) = (sq cell.L_ep * dP_evap) * cell.L_ee := by
        unfold sq
        rw [mul_comm cell.L_ee (cell.L_ee + G_load),
            ← mul_assoc (cell.L_ep * _) (cell.L_ee + G_load) cell.L_ee,
            mul_assoc cell.L_ep ((cell.L_ep * dP_evap) / (cell.L_ee + G_load)) (cell.L_ee + G_load),
            div_mul_cancel _ h_sum_ne, ← mul_assoc cell.L_ep cell.L_ep dP_evap]
      rw [h_a, h_b, ← mul_sub (sq cell.L_ep * dP_evap) (cell.L_ee + G_load) cell.L_ee,
          add_comm cell.L_ee G_load, add_sub_cancel]
    rw [h_diff1]
    exact div_pos (OrderedField.mul_pos (OrderedField.mul_pos h_sq_pos h_dp) h_gload)
      (OrderedField.mul_pos hv.L_ee_pos h_sum_pos)
  · apply lt_of_sub_pos
    unfold m85_volumetric_flow m85_operating_voltage
    rw [hv.reciprocity, neg_zero, mul_zero, add_zero, mul_neg,
        sub_eq_add_neg (cell.L_pp * dP_evap) _, neg_add, neg_neg,
        ← add_assoc (cell.L_pp * dP_evap) (-(cell.L_pp * dP_evap)) _,
        add_neg_cancel, zero_add, m85_mul_div_assoc, ← mul_assoc]
    exact div_pos (OrderedField.mul_pos h_sq_pos h_dp) h_sum_pos

/-- **Theorem 85.6 (Flagship 6 — Hydrovoltaic First-Law Hydraulic-to-Electrical Energy Conservation)**:
    For any valid Onsager nanopore under capillary suction `dP_evap > 0` driving terminal current
    `I_load = m85_ionic_current cell dP_evap V` at voltage `V`:
    capillary hydraulic pump power `P_hyd = dP_evap * J_vol` splits identically into harvested DC
    electrical power `P_DC = V * I_load` PLUS strictly positive internal viscous + Joule dissipation
    `P_diss_int > 0` (`P_hyd = P_DC + P_diss_int`), with `P_DC > 0` and `P_hyd > 0` under load! -/
theorem invented_m85_hydrovoltaic_first_law_hydraulic_to_electrical_conservation
    (cell : m85_OnsagerNanopore F) (hv : m85_ValidOnsagerNanopore cell)
    {dP_evap V I_load : F} (h_dp : (0 : F) < dP_evap)
    (h_term : I_load = m85_ionic_current cell dP_evap V) :
    let P_hyd := m85_hydraulic_pump_power cell dP_evap V
    let P_DC := V * I_load
    let P_diss_int := m85_internal_dissipation cell dP_evap V
    P_hyd = P_DC + P_diss_int ∧
    (0 : F) < P_diss_int ∧
    (∀ G_load : F, (0 : F) < G_load → cell.L_ep ≠ 0 →
      V = m85_operating_voltage cell dP_evap G_load →
      (0 : F) < P_DC ∧ (0 : F) < P_hyd) := by
  dsimp only
  have h_balance : m85_hydraulic_pump_power cell dP_evap V =
      V * I_load + m85_internal_dissipation cell dP_evap V := by
    unfold m85_hydraulic_pump_power m85_internal_dissipation
    rw [h_term, neg_mul,
        add_comm (dP_evap * m85_volumetric_flow cell dP_evap V) (-(V * m85_ionic_current cell dP_evap V)),
        ← add_assoc (V * m85_ionic_current cell dP_evap V) (-(V * m85_ionic_current cell dP_evap V)) _,
        add_neg_cancel, zero_add]
  have h_diss_pos : (0 : F) < m85_internal_dissipation cell dP_evap V :=
    (invented_m85_onsager_electrokinetic_coupled_transport_and_positivity cell hv dP_evap V).2.2
      (Or.inl (ne_of_gt h_dp))
  refine ⟨h_balance, h_diss_pos, ?_⟩
  intro G_load h_gload h_lep hV_op
  have h_gen := invented_m85_evaporation_capillary_continuous_dc_electricity_generation
      cell hv.L_ee_pos h_gload h_dp h_lep
  have h_pdc_pos : (0 : F) < V * I_load := by
    rw [h_term, hV_op, h_gen.2.2.1.1, h_gen.2.2.2.1]
    exact h_gen.2.2.2.2
  exact ⟨h_pdc_pos, by rw [h_balance]; exact add_pos h_pdc_pos h_diss_pos⟩

/-- **Theorem 85.7 (Flagship 7 — Dimensionless Electrokinetic Figure of Merit & Strict Sub-Unity Efficiency Bound)**:
    For any valid surface-charged Onsager nanopore (`cell.L_ep ≠ 0`), dimensionless electrokinetic
    coupling `alpha_ek = sq L_ep / (L_pp * L_ee)` obeys **`0 < alpha_ek < 1`**, and at EVERY
    operating voltage `V` under `dP_evap > 0`, **`P_DC < P_hyd`** (`eta_ek = P_DC / P_hyd < 1`
    whenever `P_hyd > 0`), guaranteeing zero violation of the First or Second Law! -/
theorem invented_m85_electrokinetic_figure_of_merit_strict_sub_unity_efficiency_bound
    (cell : m85_OnsagerNanopore F) (hv : m85_ValidOnsagerNanopore cell)
    (h_lep : cell.L_ep ≠ 0) :
    let alpha_ek := m85_electrokinetic_coupling cell
    (0 : F) < alpha_ek ∧
    alpha_ek < 1 ∧
    (∀ dP_evap V : F, (0 : F) < dP_evap →
      V * m85_ionic_current cell dP_evap V < m85_hydraulic_pump_power cell dP_evap V) ∧
    (∀ dP_evap V : F, (0 : F) < dP_evap → (0 : F) < m85_hydraulic_pump_power cell dP_evap V →
      m85_electrokinetic_efficiency (V * m85_ionic_current cell dP_evap V)
        (m85_hydraulic_pump_power cell dP_evap V) < 1) := by
  dsimp only
  have h_diag_pos : (0 : F) < cell.L_pp * cell.L_ee :=
    OrderedField.mul_pos hv.L_pp_pos hv.L_ee_pos
  have h_diag_ne : cell.L_pp * cell.L_ee ≠ 0 := ne_of_gt h_diag_pos
  have h_a_lt1 : m85_electrokinetic_coupling cell < 1 := by
    unfold m85_electrokinetic_coupling
    apply lt_of_sub_pos
    have h_one_sub : (1 : F) - sq cell.L_ep / (cell.L_pp * cell.L_ee) =
        (cell.L_pp * cell.L_ee - sq cell.L_ep) / (cell.L_pp * cell.L_ee) := by
      apply eq_of_mul_right_cancel h_diag_ne
      rw [sub_mul, one_mul, div_mul_cancel _ h_diag_ne, div_mul_cancel _ h_diag_ne]
    rw [h_one_sub]
    exact div_pos hv.det_pos h_diag_pos
  have h_pdc_lt_phyd : ∀ dP_evap V : F, (0 : F) < dP_evap →
      V * m85_ionic_current cell dP_evap V < m85_hydraulic_pump_power cell dP_evap V := by
    intro dP_evap V h_dp
    have h_fl := invented_m85_hydrovoltaic_first_law_hydraulic_to_electrical_conservation
      cell hv h_dp (rfl : m85_ionic_current cell dP_evap V = m85_ionic_current cell dP_evap V)
    apply lt_of_sub_pos
    rw [h_fl.1, add_comm (V * _) _, add_sub_cancel]
    exact h_fl.2.1
  refine ⟨div_pos (sq_pos_of_ne_zero h_lep) h_diag_pos, h_a_lt1, h_pdc_lt_phyd, ?_⟩
  intro dP_evap V h_dp h_phyd_pos
  unfold m85_electrokinetic_efficiency
  have h_lt := m85_div_lt_div_of_pos_right (h_pdc_lt_phyd dP_evap V h_dp) h_phyd_pos
  rw [div_eq_mul_inv (m85_hydraulic_pump_power cell dP_evap V),
      mul_inv_cancel (ne_of_gt h_phyd_pos)] at h_lt
  exact h_lt

/-- Closed-form matched-load electrokinetic efficiency law in terms of `alpha_ek`:
    At `G_load = L_ee` (`dP_evap > 0`, `L_ep ≠ 0`), `eta_ek(L_ee) = alpha_ek / (4 - 2 * alpha_ek)`
    and satisfies `0 < eta_ek(L_ee) < 1 / 2`. -/
theorem m85_matched_load_efficiency_closed_form
    (cell : m85_OnsagerNanopore F) (hv : m85_ValidOnsagerNanopore cell)
    {dP_evap : F} (h_dp : (0 : F) < dP_evap) (h_lep : cell.L_ep ≠ 0) :
    let V_m := m85_operating_voltage cell dP_evap cell.L_ee
    let P_DC_m := m85_peak_dc_power cell dP_evap
    let P_hyd_m := m85_hydraulic_pump_power cell dP_evap V_m
    let alpha_ek := m85_electrokinetic_coupling cell
    m85_electrokinetic_efficiency P_DC_m P_hyd_m = alpha_ek / (4 - 2 * alpha_ek) ∧
    (0 : F) < alpha_ek / (4 - 2 * alpha_ek) ∧
    alpha_ek / (4 - 2 * alpha_ek) < (1 : F) / 2 := by
  dsimp only
  have h_fom :=
    invented_m85_electrokinetic_figure_of_merit_strict_sub_unity_efficiency_bound cell hv h_lep
  have ha_pos : (0 : F) < m85_electrokinetic_coupling cell := h_fom.1
  have ha_lt1 : m85_electrokinetic_coupling cell < 1 := h_fom.2.1
  have h_diag_ne : cell.L_pp * cell.L_ee ≠ 0 :=
    mul_ne_zero (ne_of_gt hv.L_pp_pos) (ne_of_gt hv.L_ee_pos)
  have h_dp2_pos : (0 : F) < sq dP_evap := sq_pos_of_ne_zero (ne_of_gt h_dp)
  have h_2lee_ne : cell.L_ee + cell.L_ee ≠ 0 := ne_of_gt (add_pos hv.L_ee_pos hv.L_ee_pos)
  have h_4m2a_gt2 : (2 : F) < 4 - 2 * m85_electrokinetic_coupling cell := by
    have h_2a_lt2 : 2 * m85_electrokinetic_coupling cell < 2 := by
      have h1 := mul_lt_mul_of_pos_left ha_lt1 two_pos
      rw [mul_one] at h1; exact h1
    apply lt_of_sub_pos
    have h_id : ((4 : F) - 2 * m85_electrokinetic_coupling cell) - 2 =
        2 - 2 * m85_electrokinetic_coupling cell := by
      show (((2 : F) + 2) - 2 * m85_electrokinetic_coupling cell) - 2 =
        2 - 2 * m85_electrokinetic_coupling cell
      rw [sub_eq_add_neg ((2 : F) + 2) _, add_assoc (2 : F) 2 _,
          add_comm (2 : F) (-((2 : F) * m85_electrokinetic_coupling cell)),
          ← add_assoc (2 : F) _ 2, add_sub_cancel, ← sub_eq_add_neg]
    rw [h_id]; exact sub_pos_of_lt h_2a_lt2
  have h_4m2a_pos : (0 : F) < 4 - 2 * m85_electrokinetic_coupling cell :=
    OrderedField.lt_trans two_pos h_4m2a_gt2
  have h_4m2a_ne : 4 - 2 * m85_electrokinetic_coupling cell ≠ 0 := ne_of_gt h_4m2a_pos
  have h_phyd_eq :
      m85_hydraulic_pump_power cell dP_evap (m85_operating_voltage cell dP_evap cell.L_ee) =
      ((cell.L_pp * sq dP_evap) * (4 - 2 * m85_electrokinetic_coupling cell)) / 4 := by
    unfold m85_hydraulic_pump_power m85_volumetric_flow m85_operating_voltage
      m85_electrokinetic_coupling
    rw [hv.reciprocity]
    have h_den_ne : (4 : F) * (cell.L_pp * cell.L_ee) ≠ 0 := mul_ne_zero four_ne_zero h_diag_ne
    apply eq_of_mul_right_cancel h_den_ne
    have h_r :
        ((((cell.L_pp * sq dP_evap) * (4 - 2 * (sq cell.L_ep / (cell.L_pp * cell.L_ee)))) / 4) *
          (4 * (cell.L_pp * cell.L_ee))) =
        sq dP_evap * ((4 * (cell.L_pp * cell.L_ee) - 2 * sq cell.L_ep) * cell.L_pp) := by
      rw [← mul_assoc (_ / 4) 4 (cell.L_pp * cell.L_ee), div_mul_cancel _ four_ne_zero,
          mul_comm (cell.L_pp * sq dP_evap) _,
          mul_assoc _ (cell.L_pp * sq dP_evap) (cell.L_pp * cell.L_ee),
          mul_comm (cell.L_pp * sq dP_evap) (cell.L_pp * cell.L_ee),
          ← mul_assoc _ (cell.L_pp * cell.L_ee) (cell.L_pp * sq dP_evap),
          sub_mul 4 _ (cell.L_pp * cell.L_ee),
          mul_assoc 2 (sq cell.L_ep / (cell.L_pp * cell.L_ee)) (cell.L_pp * cell.L_ee),
          div_mul_cancel _ h_diag_ne, mul_comm cell.L_pp (sq dP_evap),
          ← mul_assoc _ (sq dP_evap) cell.L_pp, mul_comm _ (sq dP_evap),
          mul_assoc (sq dP_evap) _ cell.L_pp]
    have h_l :
        (dP_evap * (cell.L_pp * dP_evap +
          cell.L_ep * (-((cell.L_ep * dP_evap) / (cell.L_ee + cell.L_ee))))) *
          (4 * (cell.L_pp * cell.L_ee)) =
        sq dP_evap * ((4 * (cell.L_pp * cell.L_ee) - 2 * sq cell.L_ep) * cell.L_pp) := by
      have h4_22 : (4 : F) = 2 * 2 := (m85_two_mul 2).symm
      rw [mul_add dP_evap (cell.L_pp * dP_evap) _,
          ← mul_assoc dP_evap cell.L_pp dP_evap, mul_comm dP_evap cell.L_pp,
          mul_assoc cell.L_pp dP_evap dP_evap, mul_neg cell.L_ep _, mul_neg dP_evap _,
          ← sub_eq_add_neg, sub_mul _ _ (4 * (cell.L_pp * cell.L_ee))]
      have h_l1 : (cell.L_pp * (dP_evap * dP_evap)) * (4 * (cell.L_pp * cell.L_ee)) =
          sq dP_evap * ((4 * (cell.L_pp * cell.L_ee)) * cell.L_pp) := by
        unfold sq
        rw [mul_comm cell.L_pp (dP_evap * dP_evap), mul_assoc (dP_evap * dP_evap) cell.L_pp _,
            mul_comm cell.L_pp (4 * (cell.L_pp * cell.L_ee))]
      have h_l2 : (dP_evap * (cell.L_ep * ((cell.L_ep * dP_evap) / (cell.L_ee + cell.L_ee)))) *
          (4 * (cell.L_pp * cell.L_ee)) = sq dP_evap * ((2 * sq cell.L_ep) * cell.L_pp) := by
        unfold sq
        rw [← m85_two_mul cell.L_ee, h4_22, mul_mul_mul_comm 2 2 cell.L_pp cell.L_ee,
            mul_comm (2 * cell.L_pp) (2 * cell.L_ee),
            ← mul_assoc (dP_evap * _) (2 * cell.L_ee) (2 * cell.L_pp),
            mul_assoc dP_evap _ (2 * cell.L_ee), mul_assoc cell.L_ep _ (2 * cell.L_ee),
            div_mul_cancel _ (by rw [m85_two_mul]; exact h_2lee_ne),
            ← mul_assoc cell.L_ep cell.L_ep dP_evap,
            ← mul_assoc dP_evap (cell.L_ep * cell.L_ep) dP_evap,
            mul_comm dP_evap (cell.L_ep * cell.L_ep),
            mul_assoc (cell.L_ep * cell.L_ep) dP_evap dP_evap,
            mul_comm (cell.L_ep * cell.L_ep) (dP_evap * dP_evap),
            mul_assoc (dP_evap * dP_evap) (cell.L_ep * cell.L_ep) (2 * cell.L_pp),
            ← mul_assoc (cell.L_ep * cell.L_ep) 2 cell.L_pp,
            mul_comm (cell.L_ep * cell.L_ep) 2]
      rw [h_l1, h_l2, ← mul_sub (sq dP_evap), ← sub_mul _ _ cell.L_pp]
    rw [h_l, h_r]
  have h_phyd_ne : m85_hydraulic_pump_power cell dP_evap
      (m85_operating_voltage cell dP_evap cell.L_ee) ≠ 0 := by
    rw [h_phyd_eq]
    exact ne_of_gt (div_pos (OrderedField.mul_pos
      (OrderedField.mul_pos hv.L_pp_pos h_dp2_pos) h_4m2a_pos) four_pos)
  have h_eta_eq :
      m85_electrokinetic_efficiency (m85_peak_dc_power cell dP_evap)
        (m85_hydraulic_pump_power cell dP_evap (m85_operating_voltage cell dP_evap cell.L_ee)) =
      m85_electrokinetic_coupling cell / (4 - 2 * m85_electrokinetic_coupling cell) := by
    unfold m85_electrokinetic_efficiency
    apply eq_of_mul_right_cancel h_phyd_ne
    rw [div_mul_cancel _ h_phyd_ne, h_phyd_eq]
    have h_4lee_ne : 4 * cell.L_ee ≠ 0 := ne_of_gt (OrderedField.mul_pos four_pos hv.L_ee_pos)
    apply eq_of_mul_right_cancel h_4lee_ne
    unfold m85_peak_dc_power
    rw [div_mul_cancel _ h_4lee_ne, m85_sq_mul cell.L_ep dP_evap,
        mul_assoc (_ / (4 - 2 * _)) _ (4 * cell.L_ee),
        ← mul_assoc (_ / 4) 4 cell.L_ee, div_mul_cancel _ four_ne_zero,
        mul_comm (cell.L_pp * sq dP_evap) (4 - 2 * _),
        mul_assoc (4 - 2 * _) (cell.L_pp * sq dP_evap) cell.L_ee,
        mul_comm cell.L_pp (sq dP_evap), mul_assoc (sq dP_evap) cell.L_pp cell.L_ee,
        mul_comm (sq dP_evap) (cell.L_pp * cell.L_ee),
        ← mul_assoc (_ / (4 - 2 * _)) (4 - 2 * _) _, div_mul_cancel _ h_4m2a_ne]
    unfold m85_electrokinetic_coupling
    rw [← mul_assoc (sq cell.L_ep / (cell.L_pp * cell.L_ee)) (cell.L_pp * cell.L_ee) (sq dP_evap),
        div_mul_cancel _ h_diag_ne]
  have h_lt_half :
      m85_electrokinetic_coupling cell / (4 - 2 * m85_electrokinetic_coupling cell) <
      (1 : F) / 2 := by
    apply lt_of_sub_pos
    have h_half_gap : (1 : F) / 2 - m85_electrokinetic_coupling cell /
        (4 - 2 * m85_electrokinetic_coupling cell) =
        (4 * (1 - m85_electrokinetic_coupling cell)) /
          (2 * (4 - 2 * m85_electrokinetic_coupling cell)) := by
      have h_2den_ne : 2 * (4 - 2 * m85_electrokinetic_coupling cell) ≠ 0 :=
        mul_ne_zero two_ne_zero h_4m2a_ne
      apply eq_of_mul_right_cancel h_2den_ne
      rw [div_mul_cancel _ h_2den_ne, sub_mul,
          ← mul_assoc ((1 : F) / 2) 2 _, div_mul_cancel _ two_ne_zero, one_mul,
          mul_comm 2 (4 - 2 * m85_electrokinetic_coupling cell),
          ← mul_assoc _ (4 - 2 * m85_electrokinetic_coupling cell) 2,
          div_mul_cancel _ h_4m2a_ne, mul_sub 4 1 _, mul_one,
          sub_eq_add_neg (4 - 2 * _) (m85_electrokinetic_coupling cell * 2),
          mul_comm (m85_electrokinetic_coupling cell) 2,
          sub_eq_add_neg 4 _, add_assoc 4 _ _, ← neg_add,
          ← add_mul (2 : F) 2 _, ← sub_eq_add_neg 4 _]
      rfl
    rw [h_half_gap]
    exact div_pos (OrderedField.mul_pos four_pos (sub_pos_of_lt ha_lt1))
      (OrderedField.mul_pos two_pos h_4m2a_pos)
  exact ⟨h_eta_eq, div_pos ha_pos h_4m2a_pos, h_lt_half⟩

/-- **Theorem 85.8 (Flagship 8 — Ambient Unsaturated Chemical-Potential Gibbs Exergy & Clausius Second Law)**:
    Coupling latent evaporation chemical-potential drop `dMu_evap > 0` at molar rate `J_molar > 0`
    and ambient temperature `T_amb > 0` (`P_hyd ≤ dMu_evap * J_molar`): nanopore universe entropy
    production `dS_univ = (P_hyd - P_DC) / T_amb > 0` and total Gibbs-to-DC entropy production
    `(dMu_evap * J_molar - P_DC) / T_amb ≥ dS_univ > 0` are strictly positive (`P_DC < P_gibbs`)! -/
theorem invented_m85_ambient_humidity_chemical_potential_clausius_second_law
    (cell : m85_OnsagerNanopore F) (hv : m85_ValidOnsagerNanopore cell)
    {dP_evap V dMu_evap J_molar T_amb : F}
    (h_dp : (0 : F) < dP_evap) (h_dmu : (0 : F) < dMu_evap)
    (h_jmol : (0 : F) < J_molar) (h_tamb : (0 : F) < T_amb)
    (h_meniscus_second_law : m85_hydraulic_pump_power cell dP_evap V ≤ dMu_evap * J_molar) :
    let P_hyd := m85_hydraulic_pump_power cell dP_evap V
    let P_DC := V * m85_ionic_current cell dP_evap V
    let P_gibbs := dMu_evap * J_molar
    let dS_univ := m85_clausius_entropy_rate P_hyd P_DC T_amb
    let dS_total := m85_clausius_entropy_rate P_gibbs P_DC T_amb
    (0 : F) < P_gibbs ∧
    dS_univ = m85_internal_dissipation cell dP_evap V / T_amb ∧
    (0 : F) < dS_univ ∧
    dS_univ ≤ dS_total ∧
    P_DC < P_gibbs := by
  dsimp only
  have h_fl := invented_m85_hydrovoltaic_first_law_hydraulic_to_electrical_conservation
    cell hv h_dp (rfl : m85_ionic_current cell dP_evap V = m85_ionic_current cell dP_evap V)
  have h_ds_eq : m85_clausius_entropy_rate (m85_hydraulic_pump_power cell dP_evap V)
      (V * m85_ionic_current cell dP_evap V) T_amb =
      m85_internal_dissipation cell dP_evap V / T_amb := by
    unfold m85_clausius_entropy_rate
    rw [h_fl.1, add_comm (V * _) _, add_sub_cancel]
  have h_ds_le : m85_clausius_entropy_rate (m85_hydraulic_pump_power cell dP_evap V)
      (V * m85_ionic_current cell dP_evap V) T_amb ≤
      m85_clausius_entropy_rate (dMu_evap * J_molar)
      (V * m85_ionic_current cell dP_evap V) T_amb := by
    apply hyst_sub_nonneg_iff.mp
    unfold m85_clausius_entropy_rate
    rw [m85_div_sub_div_same,
        sub_eq_add_neg (dMu_evap * J_molar - _) (m85_hydraulic_pump_power cell dP_evap V - _),
        neg_sub, sub_add_sub_cancel]
    exact m85_div_nonneg (hyst_sub_nonneg_iff.mpr h_meniscus_second_law) h_tamb
  have h_pdc_lt_hyd : V * m85_ionic_current cell dP_evap V <
      m85_hydraulic_pump_power cell dP_evap V := by
    apply lt_of_sub_pos
    rw [h_fl.1, add_comm (V * _) _, add_sub_cancel]; exact h_fl.2.1
  have h_pdc_lt_gibbs : V * m85_ionic_current cell dP_evap V < dMu_evap * J_molar := by
    cases (le_iff_lt_or_eq _ _).mp h_meniscus_second_law with
    | inl hlt => exact OrderedField.lt_trans h_pdc_lt_hyd hlt
    | inr heq => rw [← heq]; exact h_pdc_lt_hyd
  exact ⟨OrderedField.mul_pos h_dmu h_jmol, h_ds_eq,
    by rw [h_ds_eq]; exact div_pos h_fl.2.1 h_tamb, h_ds_le, h_pdc_lt_gibbs⟩

/-- Chemical-equilibrium converse: at `100%` RH saturation (`dMu_evap = 0`), Clausius non-negativity
    `(0 * J_molar - P_DC) / T_amb ≥ 0` at `T_amb > 0` forbids positive DC extraction (`P_DC ≤ 0`). -/
theorem m85_saturated_humidity_chemical_equilibrium_halts_harvesting
    {J_molar P_DC T_amb : F} (h_tamb : (0 : F) < T_amb)
    (h_clausius : (0 : F) ≤ m85_clausius_entropy_rate ((0 : F) * J_molar) P_DC T_amb) :
    P_DC ≤ 0 := by
  unfold m85_clausius_entropy_rate at h_clausius
  rw [zero_mul, sub_eq_add_neg, zero_add] at h_clausius
  have h_mul := mul_nonneg h_clausius (le_of_lt h_tamb)
  rw [div_mul_cancel (-P_DC) (ne_of_gt h_tamb)] at h_mul
  exact nonpos_of_neg_nonneg h_mul

/-! ### Part V: Debye-Layer Overlap Nanopore Physics, Series-Parallel Array Scaling, Multi-Hour Accumulation & 1 V Carbon-Nanopore Witness -/

/-- Nanopore model decomposing ionic conductance `L_ee = G_surf + G_bulk` into unipolar EDL
    surface counter-ion conductance `G_surf > 0` plus neutral-core bulk shunt `G_bulk ≥ 0`. -/
def m85_debye_shunted_nanopore (L_pp L_ep G_surf G_bulk : F) : m85_OnsagerNanopore F :=
  { L_pp := L_pp, L_pe := L_ep, L_ep := L_ep, L_ee := G_surf + G_bulk }

/-- **Theorem 85.9 (Flagship 9 — Debye-Layer Overlap vs. Bulk Conductance Shunt Pore-Size Law)**:
    Comparing Debye-overlapped nanopores (`r_pore ≤ lambda_D`, suppressed bulk shunt `0 ≤ G_bulk_nano`)
    against wide pores (`r_pore ≫ lambda_D`, `G_bulk_nano < G_bulk_wide`) at `G_surf > 0`, `L_ep > 0`,
    `dP_evap > 0`: bulk core shunt acts as a parasitic divider
    `V_oc(G_bulk) = V_oc(0) * (G_surf / (G_surf + G_bulk))` collapsing both streaming voltage and
    peak power (`V_oc(G_bulk_wide) < V_oc(G_bulk_nano) ≤ V_oc(0)` and
    `P_DC_max(G_bulk_wide) < P_DC_max(G_bulk_nano)`)! -/
theorem invented_m85_debye_overlap_surface_conductance_optimal_pore_coupling
    {L_pp L_ep G_surf G_bulk_nano G_bulk_wide dP_evap : F}
    (h_gsurf : (0 : F) < G_surf) (h_lep : (0 : F) < L_ep) (h_dp : (0 : F) < dP_evap)
    (h_bn_nn : (0 : F) ≤ G_bulk_nano) (h_wide : G_bulk_nano < G_bulk_wide) :
    let cell_ideal := m85_debye_shunted_nanopore L_pp L_ep G_surf 0
    let cell_nano := m85_debye_shunted_nanopore L_pp L_ep G_surf G_bulk_nano
    let cell_wide := m85_debye_shunted_nanopore L_pp L_ep G_surf G_bulk_wide
    m85_open_circuit_voltage cell_ideal dP_evap = (L_ep / G_surf) * dP_evap ∧
    m85_open_circuit_voltage cell_nano dP_evap =
      m85_open_circuit_voltage cell_ideal dP_evap * (G_surf / (G_surf + G_bulk_nano)) ∧
    m85_open_circuit_voltage cell_wide dP_evap < m85_open_circuit_voltage cell_nano dP_evap ∧
    m85_open_circuit_voltage cell_nano dP_evap ≤ m85_open_circuit_voltage cell_ideal dP_evap ∧
    m85_peak_dc_power cell_wide dP_evap < m85_peak_dc_power cell_nano dP_evap := by
  dsimp only
  have h_gs_ne : G_surf ≠ 0 := ne_of_gt h_gsurf
  have h_gn_pos : (0 : F) < G_surf + G_bulk_nano := add_pos_of_pos_of_nonneg h_gsurf h_bn_nn
  have h_gn_ne : G_surf + G_bulk_nano ≠ 0 := ne_of_gt h_gn_pos
  have h_bw_pos : (0 : F) < G_bulk_wide := by
    cases (le_iff_lt_or_eq 0 G_bulk_nano).mp h_bn_nn with
    | inl hlt => exact OrderedField.lt_trans hlt h_wide
    | inr heq => rw [← heq] at h_wide; exact h_wide
  have h_gw_pos : (0 : F) < G_surf + G_bulk_wide := add_pos h_gsurf h_bw_pos
  have h_ideal_eq :
      m85_open_circuit_voltage (m85_debye_shunted_nanopore L_pp L_ep G_surf 0) dP_evap =
      (L_ep / G_surf) * dP_evap := by
    unfold m85_open_circuit_voltage m85_debye_shunted_nanopore; dsimp only; rw [add_zero]
  have h_div_law :
      m85_open_circuit_voltage (m85_debye_shunted_nanopore L_pp L_ep G_surf G_bulk_nano) dP_evap =
      m85_open_circuit_voltage (m85_debye_shunted_nanopore L_pp L_ep G_surf 0) dP_evap *
        (G_surf / (G_surf + G_bulk_nano)) := by
    rw [h_ideal_eq]
    unfold m85_open_circuit_voltage m85_debye_shunted_nanopore; dsimp only
    apply eq_of_mul_right_cancel h_gn_ne
    rw [mul_assoc _ (G_surf / (G_surf + G_bulk_nano)) _, div_mul_cancel _ h_gn_ne,
        mul_comm (L_ep / (G_surf + G_bulk_nano)) dP_evap,
        mul_assoc dP_evap _ (G_surf + G_bulk_nano), div_mul_cancel _ h_gn_ne,
        mul_comm ((L_ep / G_surf) * dP_evap) G_surf,
        ← mul_assoc G_surf (L_ep / G_surf) dP_evap,
        mul_div_cancel_left L_ep h_gs_ne, mul_comm dP_evap L_ep]
  have h_inv_diff : ∀ {A B : F}, (0 : F) < A → (0 : F) < B → A < B → inv B < inv A := by
    intro A B hA hB hAB
    have hAB_pos : (0 : F) < A * B := OrderedField.mul_pos hA hB
    have hAB_ne : A * B ≠ 0 := ne_of_gt hAB_pos
    apply lt_of_sub_pos
    have h_eq : inv A - inv B = (B - A) / (A * B) := by
      apply eq_of_mul_right_cancel hAB_ne
      rw [div_mul_cancel _ hAB_ne, sub_mul, ← mul_assoc (inv A) A B,
          inv_mul_cancel (ne_of_gt hA), one_mul, mul_comm A B,
          ← mul_assoc (inv B) B A, inv_mul_cancel (ne_of_gt hB), one_mul]
    rw [h_eq]; exact div_pos (sub_pos_of_lt hAB) hAB_pos
  have h_gn_lt_gw : G_surf + G_bulk_nano < G_surf + G_bulk_wide :=
    OrderedField.add_lt_add_left h_wide G_surf
  have h_voc_lt :
      m85_open_circuit_voltage (m85_debye_shunted_nanopore L_pp L_ep G_surf G_bulk_wide) dP_evap <
      m85_open_circuit_voltage (m85_debye_shunted_nanopore L_pp L_ep G_surf G_bulk_nano) dP_evap := by
    unfold m85_open_circuit_voltage m85_debye_shunted_nanopore; dsimp only
    rw [div_eq_mul_inv L_ep (G_surf + G_bulk_wide), div_eq_mul_inv L_ep (G_surf + G_bulk_nano)]
    exact mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_left (h_inv_diff h_gn_pos h_gw_pos h_gn_lt_gw) h_lep) h_dp
  have h_voc_le_ideal :
      m85_open_circuit_voltage (m85_debye_shunted_nanopore L_pp L_ep G_surf G_bulk_nano) dP_evap ≤
      m85_open_circuit_voltage (m85_debye_shunted_nanopore L_pp L_ep G_surf 0) dP_evap := by
    cases (le_iff_lt_or_eq 0 G_bulk_nano).mp h_bn_nn with
    | inr heq => rw [← heq]; exact le_refl _
    | inl h_bn_pos =>
      apply le_of_lt
      rw [h_ideal_eq]
      unfold m85_open_circuit_voltage m85_debye_shunted_nanopore; dsimp only
      have h_gs_lt_gn : G_surf < G_surf + G_bulk_nano := by
        have h0 := OrderedField.add_lt_add_left h_bn_pos G_surf
        rw [add_zero] at h0; exact h0
      rw [div_eq_mul_inv L_ep (G_surf + G_bulk_nano), div_eq_mul_inv L_ep G_surf]
      exact mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_left (h_inv_diff h_gsurf h_gn_pos h_gs_lt_gn) h_lep) h_dp
  have h_pmax_lt :
      m85_peak_dc_power (m85_debye_shunted_nanopore L_pp L_ep G_surf G_bulk_wide) dP_evap <
      m85_peak_dc_power (m85_debye_shunted_nanopore L_pp L_ep G_surf G_bulk_nano) dP_evap := by
    unfold m85_peak_dc_power m85_debye_shunted_nanopore; dsimp only
    rw [div_eq_mul_inv (sq (L_ep * dP_evap)) _, div_eq_mul_inv (sq (L_ep * dP_evap)) _]
    exact mul_lt_mul_of_pos_left
      (h_inv_diff (OrderedField.mul_pos four_pos h_gn_pos)
        (OrderedField.mul_pos four_pos h_gw_pos) (mul_lt_mul_of_pos_left h_gn_lt_gw four_pos))
      (sq_pos_of_ne_zero (ne_of_gt (OrderedField.mul_pos h_lep h_dp)))
  exact ⟨h_ideal_eq, h_div_law, h_voc_lt, h_voc_le_ideal, h_pmax_lt⟩

/-- Quantitative Dukhin-number macroscopic pipe collapse: when bulk shunt `K_shunt * G_surf < G_bulk`
    (`K_shunt > 0`), open-circuit voltage collapses strictly below `V_oc_ideal / (1 + K_shunt)`. -/
theorem m85_dukhin_bulk_shunt_macroscopic_pipe_voltage_collapse
    {L_pp L_ep G_surf G_bulk K_shunt dP_evap : F}
    (h_gsurf : (0 : F) < G_surf) (h_lep : (0 : F) < L_ep) (h_dp : (0 : F) < dP_evap)
    (h_kpos : (0 : F) < K_shunt) (h_shunt : K_shunt * G_surf < G_bulk) :
    let cell_ideal := m85_debye_shunted_nanopore L_pp L_ep G_surf 0
    let cell_pipe := m85_debye_shunted_nanopore L_pp L_ep G_surf G_bulk
    m85_open_circuit_voltage cell_pipe dP_evap <
      m85_open_circuit_voltage cell_ideal dP_evap / (1 + K_shunt) := by
  dsimp only
  unfold m85_open_circuit_voltage m85_debye_shunted_nanopore; dsimp only; rw [add_zero]
  have h_1pk_pos : (0 : F) < 1 + K_shunt := add_pos OrderedField.zero_lt_one h_kpos
  have h_1pk_ne : 1 + K_shunt ≠ 0 := ne_of_gt h_1pk_pos
  have h_gs_ne : G_surf ≠ 0 := ne_of_gt h_gsurf
  have h_sum_pos : (0 : F) < G_surf + G_bulk :=
    add_pos h_gsurf (OrderedField.lt_trans (OrderedField.mul_pos h_kpos h_gsurf) h_shunt)
  have h_sum_ne : G_surf + G_bulk ≠ 0 := ne_of_gt h_sum_pos
  have h_kprod_pos : (0 : F) < (1 + K_shunt) * G_surf := OrderedField.mul_pos h_1pk_pos h_gsurf
  have h_kprod_ne : (1 + K_shunt) * G_surf ≠ 0 := ne_of_gt h_kprod_pos
  have h_rhs_eq : ((L_ep / G_surf) * dP_evap) / (1 + K_shunt) =
      (L_ep / ((1 + K_shunt) * G_surf)) * dP_evap := by
    apply eq_of_mul_right_cancel h_kprod_ne
    rw [← mul_assoc (_ / (1 + K_shunt)) (1 + K_shunt) G_surf, div_mul_cancel _ h_1pk_ne,
        mul_comm ((L_ep / G_surf) * dP_evap) G_surf, ← mul_assoc G_surf (L_ep / G_surf) dP_evap,
        mul_div_cancel_left L_ep h_gs_ne, mul_comm (_ * dP_evap) ((1 + K_shunt) * G_surf),
        ← mul_assoc ((1 + K_shunt) * G_surf) _ dP_evap, mul_div_cancel_left L_ep h_kprod_ne]
  rw [h_rhs_eq]
  apply mul_lt_mul_of_pos_right _ h_dp
  apply lt_of_sub_pos
  have h_frac_diff : L_ep / ((1 + K_shunt) * G_surf) - L_ep / (G_surf + G_bulk) =
      (L_ep * ((G_surf + G_bulk) - (1 + K_shunt) * G_surf)) /
        (((1 + K_shunt) * G_surf) * (G_surf + G_bulk)) := by
    have h_p2_ne : ((1 + K_shunt) * G_surf) * (G_surf + G_bulk) ≠ 0 :=
      mul_ne_zero h_kprod_ne h_sum_ne
    apply eq_of_mul_right_cancel h_p2_ne
    rw [div_mul_cancel _ h_p2_ne, sub_mul,
        ← mul_assoc (L_ep / ((1 + K_shunt) * G_surf)) ((1 + K_shunt) * G_surf) _,
        div_mul_cancel _ h_kprod_ne, mul_comm ((1 + K_shunt) * G_surf) (G_surf + G_bulk),
        ← mul_assoc (L_ep / (G_surf + G_bulk)) (G_surf + G_bulk) _,
        div_mul_cancel _ h_sum_ne, ← mul_sub]
  rw [h_frac_diff]
  have h_den_lt : (1 + K_shunt) * G_surf < G_surf + G_bulk := by
    rw [add_mul 1 K_shunt G_surf, one_mul]
    exact OrderedField.add_lt_add_left h_shunt G_surf
  exact div_pos (OrderedField.mul_pos h_lep (sub_pos_of_lt h_den_lt))
    (OrderedField.mul_pos h_kprod_pos h_sum_pos)

/-- Macroscopic equivalent Onsager nanopore sheet formed by wiring `M_ser > 0` capillary
    evaporation banks electrically in series, each comprising `N_par > 0` parallel nanopores. -/
def m85_series_parallel_array (cell : m85_OnsagerNanopore F) (M_ser N_par : F) :
    m85_OnsagerNanopore F :=
  { L_pp := (M_ser * N_par) * cell.L_pp
    L_pe := N_par * cell.L_pe
    L_ep := N_par * cell.L_ep
    L_ee := (N_par / M_ser) * cell.L_ee }

/-- **Theorem 85.10 (Flagship 10 — Series-Parallel Nanopore Sheet Architectural Kilowatt Scaling Laws)**:
    Connecting `M_ser > 0` series capillary banks × `N_par > 0` parallel nanopore channels preserves
    Onsager admissibility while scaling open-circuit voltage as `M_ser * V_oc`, short-circuit current
    as `N_par * I_sc`, and matched peak DC power as `(M_ser * N_par) * P_cell_max`! -/
theorem invented_m85_series_parallel_nanopore_sheet_kilowatt_scaling_laws
    (cell : m85_OnsagerNanopore F) (hv : m85_ValidOnsagerNanopore cell)
    {M_ser N_par : F} (hM : (0 : F) < M_ser) (hN : (0 : F) < N_par) (dP_evap : F) :
    let arr := m85_series_parallel_array cell M_ser N_par
    m85_ValidOnsagerNanopore arr ∧
    m85_open_circuit_voltage arr dP_evap = M_ser * m85_open_circuit_voltage cell dP_evap ∧
    m85_short_circuit_current arr dP_evap = N_par * m85_short_circuit_current cell dP_evap ∧
    m85_peak_dc_power arr dP_evap = (M_ser * N_par) * m85_peak_dc_power cell dP_evap := by
  dsimp only
  have hM_ne : M_ser ≠ 0 := ne_of_gt hM
  have hN_ne : N_par ≠ 0 := ne_of_gt hN
  have h_lee_ne : cell.L_ee ≠ 0 := ne_of_gt hv.L_ee_pos
  have h_arr_lee_pos : (0 : F) < (N_par / M_ser) * cell.L_ee :=
    OrderedField.mul_pos (div_pos hN hM) hv.L_ee_pos
  have h_arr_lee_ne : (N_par / M_ser) * cell.L_ee ≠ 0 := ne_of_gt h_arr_lee_pos
  have h_det_scale :
      ((M_ser * N_par) * cell.L_pp) * ((N_par / M_ser) * cell.L_ee) - sq (N_par * cell.L_ep) =
      sq N_par * (cell.L_pp * cell.L_ee - sq cell.L_ep) := by
    have h_prod : ((M_ser * N_par) * cell.L_pp) * ((N_par / M_ser) * cell.L_ee) =
        sq N_par * (cell.L_pp * cell.L_ee) := by
      unfold sq
      rw [mul_mul_mul_comm (M_ser * N_par) cell.L_pp (N_par / M_ser) cell.L_ee,
          mul_comm M_ser N_par, mul_assoc N_par M_ser (N_par / M_ser),
          mul_div_cancel_left N_par hM_ne]
    rw [h_prod, m85_sq_mul N_par cell.L_ep, ← mul_sub]
  have h_valid : m85_ValidOnsagerNanopore (m85_series_parallel_array cell M_ser N_par) :=
    ⟨by show N_par * cell.L_pe = N_par * cell.L_ep; rw [hv.reciprocity],
     OrderedField.mul_pos (OrderedField.mul_pos hM hN) hv.L_pp_pos,
     h_arr_lee_pos,
     by show (0 : F) < ((M_ser * N_par) * cell.L_pp) * ((N_par / M_ser) * cell.L_ee) -
          sq (N_par * cell.L_ep)
        rw [h_det_scale]
        exact OrderedField.mul_pos (sq_pos_of_ne_zero hN_ne) hv.det_pos⟩
  have h_voc_scale : m85_open_circuit_voltage (m85_series_parallel_array cell M_ser N_par) dP_evap =
      M_ser * m85_open_circuit_voltage cell dP_evap := by
    unfold m85_open_circuit_voltage m85_series_parallel_array; dsimp only
    have h_ratio : (N_par * cell.L_ep) / ((N_par / M_ser) * cell.L_ee) =
        M_ser * (cell.L_ep / cell.L_ee) := by
      apply eq_of_mul_right_cancel h_arr_lee_ne
      rw [div_mul_cancel _ h_arr_lee_ne,
          mul_mul_mul_comm M_ser (cell.L_ep / cell.L_ee) (N_par / M_ser) cell.L_ee,
          mul_div_cancel_left N_par hM_ne, div_mul_cancel _ h_lee_ne]
    rw [h_ratio, mul_assoc]
  have h_pmax_scale : m85_peak_dc_power (m85_series_parallel_array cell M_ser N_par) dP_evap =
      (M_ser * N_par) * m85_peak_dc_power cell dP_evap := by
    unfold m85_peak_dc_power m85_series_parallel_array; dsimp only
    have h_4arr_ne : 4 * ((N_par / M_ser) * cell.L_ee) ≠ 0 :=
      mul_ne_zero four_ne_zero h_arr_lee_ne
    have h_4cell_ne : 4 * cell.L_ee ≠ 0 := mul_ne_zero four_ne_zero h_lee_ne
    apply eq_of_mul_right_cancel h_4arr_ne
    rw [div_mul_cancel _ h_4arr_ne, mul_assoc N_par cell.L_ep dP_evap,
        m85_sq_mul N_par (cell.L_ep * dP_evap)]
    have h_rhs : ((M_ser * N_par) * (sq (cell.L_ep * dP_evap) / (4 * cell.L_ee))) *
        (4 * ((N_par / M_ser) * cell.L_ee)) = sq N_par * sq (cell.L_ep * dP_evap) := by
      unfold sq
      rw [mul_comm 4 ((N_par / M_ser) * cell.L_ee), mul_assoc (N_par / M_ser) cell.L_ee 4,
          mul_comm cell.L_ee 4, mul_mul_mul_comm (M_ser * N_par) _ (N_par / M_ser) (4 * cell.L_ee),
          div_mul_cancel _ h_4cell_ne, mul_assoc M_ser N_par (N_par / M_ser),
          mul_comm N_par (N_par / M_ser), ← mul_assoc M_ser (N_par / M_ser) N_par,
          mul_div_cancel_left N_par hM_ne]
    rw [h_rhs]
  exact ⟨h_valid, h_voc_scale, mul_assoc N_par cell.L_ep dP_evap, h_pmax_scale⟩

/-- Discrete `(m + 1) × (n + 1)` integer bank-by-channel array scaling instantiation over `Nat`. -/
theorem m85_discrete_bank_channel_array_scaling
    (cell : m85_OnsagerNanopore F) (hv : m85_ValidOnsagerNanopore cell)
    (m n : Nat) (dP_evap : F) :
    let M_ser := m85_nat_embed (m + 1)
    let N_par := m85_nat_embed (n + 1)
    let arr := m85_series_parallel_array cell M_ser N_par
    m85_open_circuit_voltage arr dP_evap = M_ser * m85_open_circuit_voltage cell dP_evap ∧
    m85_short_circuit_current arr dP_evap = N_par * m85_short_circuit_current cell dP_evap ∧
    m85_peak_dc_power arr dP_evap = (M_ser * N_par) * m85_peak_dc_power cell dP_evap := by
  dsimp only
  have h := invented_m85_series_parallel_nanopore_sheet_kilowatt_scaling_laws
    cell hv (m85_nat_embed_succ_pos m) (m85_nat_embed_succ_pos n) dP_evap
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

/-- **Theorem 85.11 (Flagship 11 — Multi-Hour Continuous Evaporation Battery Energy Accumulation)**:
    Across `K : Nat` discrete evaporation steps (`dt k > 0`, `dP k > 0`, `G_load k > 0`, `L_ep ≠ 0`),
    stored reservoir energy `E_batt (k + 1) - E_batt k = dt k * P_DC(k)` grows strictly monotonically
    (`k1 < k2 → E_batt k1 < E_batt k2`) and telescopes identically to `cumTrajectorySum`! -/
theorem invented_m85_multi_hour_continuous_evaporation_energy_accumulation
    (cell : m85_OnsagerNanopore F) (h_lee : (0 : F) < cell.L_ee) (h_lep : cell.L_ep ≠ 0)
    (dt dP G_load E_batt : Nat → F)
    (h_dt : ∀ k : Nat, (0 : F) < dt k)
    (h_dp : ∀ k : Nat, (0 : F) < dP k)
    (h_gl : ∀ k : Nat, (0 : F) < G_load k)
    (h_evol : ∀ k : Nat,
      E_batt (k + 1) - E_batt k = dt k * m85_harvested_dc_power cell (dP k) (G_load k)) :
    (∀ k : Nat, E_batt k < E_batt (k + 1)) ∧
    (∀ k1 k2 : Nat, k1 < k2 → E_batt k1 < E_batt k2) ∧
    (∀ K : Nat,
      E_batt K - E_batt 0 =
        cumTrajectorySum (fun k => dt k * m85_harvested_dc_power cell (dP k) (G_load k)) K) := by
  have h_step_pos : ∀ k : Nat, E_batt k < E_batt (k + 1) := by
    intro k
    apply lt_of_sub_pos
    rw [h_evol k]
    exact OrderedField.mul_pos (h_dt k)
      (invented_m85_evaporation_capillary_continuous_dc_electricity_generation
        cell h_lee (h_gl k) (h_dp k) h_lep).2.2.2.2
  have h_strict_mono : ∀ k1 k2 : Nat, k1 < k2 → E_batt k1 < E_batt k2 := by
    intro k1 k2 h_lt
    induction h_lt with
    | refl => exact h_step_pos k1
    | step _ ih => exact OrderedField.lt_trans ih (h_step_pos _)
  have h_tele : ∀ K : Nat, E_batt K - E_batt 0 =
      cumTrajectorySum (fun k => dt k * m85_harvested_dc_power cell (dP k) (G_load k)) K := by
    intro K
    have h_sim := simulator_trajectory_conservation K E_batt (fun _ => (0 : F))
      (fun k => dt k * m85_harvested_dc_power cell (dP k) (G_load k))
      (fun k => by rw [add_zero]; exact h_evol k)
    have h_zsum : ∀ N : Nat, cumTrajectorySum (fun _ => (0 : F)) N = 0 := by
      intro N
      induction N with
      | zero => rfl
      | succ m ih => show cumTrajectorySum (fun _ => (0 : F)) m + 0 = 0; rw [ih, add_zero]
    rw [h_zsum K, add_zero] at h_sim
    exact h_sim
  exact ⟨h_step_pos, h_strict_mono, h_tele⟩

/-- Linear lower bound under sustained minimum ambient dryness (`E_step_min ≤ E_batt(k+1) - E_batt k`),
    surpassing any finite static EDL self-capacitance energy bound as `K` grows. -/
theorem m85_sustained_evaporation_surpasses_any_finite_edl_capacitance_bound
    (E_batt : Nat → F) {E_step_min : F}
    (h_floor : ∀ k : Nat, E_step_min ≤ E_batt (k + 1) - E_batt k) :
    ∀ K : Nat, E_batt 0 + m85_nat_embed K * E_step_min ≤ E_batt K := by
  intro K
  induction K with
  | zero =>
    show E_batt 0 + 0 * E_step_min ≤ E_batt 0
    rw [zero_mul, add_zero]; exact le_refl (E_batt 0)
  | succ k ih =>
    show E_batt 0 + (m85_nat_embed k + 1) * E_step_min ≤ E_batt (k + 1)
    rw [add_mul (m85_nat_embed k) 1 E_step_min, one_mul,
        ← add_assoc (E_batt 0) (m85_nat_embed k * E_step_min) E_step_min]
    have h_add := hyst_add_le_add ih (h_floor k)
    rw [add_comm (E_batt k) (E_batt (k + 1) - E_batt k), sub_add_cancel] at h_add
    exact h_add

/-- Concrete carbon-black nanopore ambient water-evaporation hardware witness (`L_pp = 1`,
    `L_pe = L_ep = 1`, `L_ee = 2`), generating `1.0 V` open-circuit DC at `dP_evap = 2`. -/
def m85_carbon_nanopore_1v_cell : m85_OnsagerNanopore F :=
  { L_pp := 1, L_pe := 1, L_ep := 1, L_ee := 2 }

/-- **Theorem 85.12 (Flagship 12 — Concrete Carbon-Nanopore Room-Temperature Water Evaporation `1 V` DC Witness)**:
    Over ANY `OrderedField F`, `m85_carbon_nanopore_1v_cell` at `dP_evap = 2`, matched load `G_load = 2`,
    and `T_amb = 3` certifies Onsager admissibility (`det L = 1 > 0`), **`V_oc = 1 > 0` (`1 V` DC)**,
    `V_load = 1 / 2`, **`P_DC = 1 / 2 > 0`**, `P_hyd = 3 = P_DC + P_diss_int`, **`eta_ek = 1 / 6`
    (`0 < eta_ek < 1`)**, and positive Clausius entropy production **`dS_univ = 5 / 6 > 0`**! -/
theorem invented_m85_concrete_carbon_nanopore_water_evaporation_1v_dc_witness :
    let cell := (m85_carbon_nanopore_1v_cell : m85_OnsagerNanopore F)
    let dP_evap : F := 2
    let G_load : F := 2
    let T_amb : F := 3
    let V_oc := m85_open_circuit_voltage cell dP_evap
    let V_load := m85_operating_voltage cell dP_evap G_load
    let P_DC := m85_harvested_dc_power cell dP_evap G_load
    let P_hyd := m85_hydraulic_pump_power cell dP_evap V_load
    let eta_ek := m85_electrokinetic_efficiency P_DC P_hyd
    let dS_univ := m85_clausius_entropy_rate P_hyd P_DC T_amb
    m85_ValidOnsagerNanopore cell ∧
    (V_oc = 1 ∧ (0 : F) < V_oc) ∧
    (V_load = (1 : F) / 2 ∧ P_DC = (1 : F) / 2 ∧ (0 : F) < P_DC) ∧
    (P_hyd = 3 ∧ P_hyd = P_DC + m85_internal_dissipation cell dP_evap V_load) ∧
    (eta_ek = (1 : F) / (4 + 2) ∧ (0 : F) < eta_ek ∧ eta_ek < 1) ∧
    (dS_univ = (4 + 1) / (4 + 2) ∧ (0 : F) < dS_univ) := by
  dsimp only
  have h1_pos : (0 : F) < 1 := OrderedField.zero_lt_one
  have h3_ne : (3 : F) ≠ 0 := ne_of_gt three_pos
  have h5_pos : (0 : F) < (4 : F) + 1 := add_pos four_pos h1_pos
  have h6_pos : (0 : F) < (4 : F) + 2 := add_pos four_pos two_pos
  have h6_ne : (4 : F) + 2 ≠ 0 := ne_of_gt h6_pos
  have h_valid : m85_ValidOnsagerNanopore (m85_carbon_nanopore_1v_cell : m85_OnsagerNanopore F) := by
    refine ⟨rfl, h1_pos, two_pos, ?_⟩
    show (0 : F) < (1 : F) * 2 - sq (1 : F)
    unfold sq; rw [one_mul, mul_one]
    have h2m1 : (2 : F) - 1 = 1 := add_sub_cancel 1 1
    rw [h2m1]; exact h1_pos
  have h_voc :
      m85_open_circuit_voltage (m85_carbon_nanopore_1v_cell : m85_OnsagerNanopore F) 2 = 1 :=
    div_mul_cancel 1 two_ne_zero
  have h_vload :
      m85_operating_voltage (m85_carbon_nanopore_1v_cell : m85_OnsagerNanopore F) 2 2 =
      (1 : F) / 2 := by
    have h_m := (m85_matched_load_half_voc_half_isc_quarter_product
      (m85_carbon_nanopore_1v_cell : m85_OnsagerNanopore F) (dP_evap := 2) two_pos).1
    change m85_operating_voltage m85_carbon_nanopore_1v_cell 2 2 =
      m85_open_circuit_voltage m85_carbon_nanopore_1v_cell 2 / 2 at h_m
    rw [h_m, h_voc]
  have h_pdc :
      m85_harvested_dc_power (m85_carbon_nanopore_1v_cell : m85_OnsagerNanopore F) 2 2 =
      (1 : F) / 2 := by
    change (2 : F) * sq (m85_operating_voltage m85_carbon_nanopore_1v_cell 2 2) = (1 : F) / 2
    rw [h_vload]; unfold sq
    rw [← mul_assoc 2 ((1 : F) / 2) ((1 : F) / 2),
        mul_comm 2 ((1 : F) / 2), div_mul_cancel 1 two_ne_zero, one_mul]
  have h_phyd :
      m85_hydraulic_pump_power (m85_carbon_nanopore_1v_cell : m85_OnsagerNanopore F) 2
        (m85_operating_voltage m85_carbon_nanopore_1v_cell 2 2) = 3 := by
    rw [h_vload]
    unfold m85_hydraulic_pump_power m85_volumetric_flow m85_carbon_nanopore_1v_cell; dsimp only
    rw [one_mul, one_mul, mul_add 2 2 (-(1 / 2)),
        mul_neg 2 ((1 : F) / 2), mul_comm 2 ((1 : F) / 2), div_mul_cancel 1 two_ne_zero]
    have h22 : (2 : F) * 2 = 3 + 1 := by
      rw [m85_two_mul 2]
      show ((1 : F) + 1) + (1 + 1) = ((1 + 1) + 1) + 1
      rw [← add_assoc (1 + 1) 1 1]
    rw [h22, ← sub_eq_add_neg (3 + 1) 1, add_sub_cancel]
  have h_fl_witness :
      m85_hydraulic_pump_power (m85_carbon_nanopore_1v_cell : m85_OnsagerNanopore F) 2
        (m85_operating_voltage m85_carbon_nanopore_1v_cell 2 2) =
      m85_harvested_dc_power m85_carbon_nanopore_1v_cell 2 2 +
        m85_internal_dissipation m85_carbon_nanopore_1v_cell 2
          (m85_operating_voltage m85_carbon_nanopore_1v_cell 2 2) := by
    have h_kcl_m :
        (2 : F) * m85_operating_voltage (m85_carbon_nanopore_1v_cell : m85_OnsagerNanopore F) 2 2 =
        m85_ionic_current m85_carbon_nanopore_1v_cell 2
          (m85_operating_voltage m85_carbon_nanopore_1v_cell 2 2) :=
      (((m85_kcl_thevenin_norton_operating_point
        (m85_carbon_nanopore_1v_cell : m85_OnsagerNanopore F) two_pos four_ne_zero).1).mpr rfl).symm
    have h_fl := (invented_m85_hydrovoltaic_first_law_hydraulic_to_electrical_conservation
      (m85_carbon_nanopore_1v_cell : m85_OnsagerNanopore F) h_valid two_pos h_kcl_m).1
    have h_vi : m85_operating_voltage (m85_carbon_nanopore_1v_cell : m85_OnsagerNanopore F) 2 2 *
        (2 * m85_operating_voltage m85_carbon_nanopore_1v_cell 2 2) =
        m85_harvested_dc_power m85_carbon_nanopore_1v_cell 2 2 := by
      unfold m85_harvested_dc_power m85_operating_voltage m85_carbon_nanopore_1v_cell sq; dsimp only
      rw [← mul_assoc, mul_comm _ 2, mul_assoc]
    rw [h_vi] at h_fl; exact h_fl
  have h6_23 : (4 : F) + 2 = 2 * 3 := by
    show (4 : F) + 2 = 2 * (2 + 1)
    rw [mul_add 2 2 1, mul_one, m85_two_mul 2]; rfl
  have h_eta : m85_electrokinetic_efficiency
      (m85_harvested_dc_power (m85_carbon_nanopore_1v_cell : m85_OnsagerNanopore F) 2 2)
      (m85_hydraulic_pump_power m85_carbon_nanopore_1v_cell 2
        (m85_operating_voltage m85_carbon_nanopore_1v_cell 2 2)) = (1 : F) / (4 + 2) := by
    unfold m85_electrokinetic_efficiency
    rw [h_pdc, h_phyd]
    apply eq_of_mul_right_cancel h6_ne
    rw [div_mul_cancel _ h6_ne, h6_23, mul_comm 2 3,
        ← mul_assoc (((1 : F) / 2) / 3) 3 2, div_mul_cancel _ h3_ne, div_mul_cancel _ two_ne_zero]
  have h_eta_lt1 : m85_electrokinetic_efficiency
      (m85_harvested_dc_power (m85_carbon_nanopore_1v_cell : m85_OnsagerNanopore F) 2 2)
      (m85_hydraulic_pump_power m85_carbon_nanopore_1v_cell 2
        (m85_operating_voltage m85_carbon_nanopore_1v_cell 2 2)) < 1 := by
    rw [h_eta]; apply lt_of_sub_pos
    have h_sub : (1 : F) - (1 : F) / (4 + 2) = (4 + 1) / (4 + 2) := by
      apply eq_of_mul_right_cancel h6_ne
      rw [sub_mul, one_mul, div_mul_cancel _ h6_ne, div_mul_cancel _ h6_ne]
      show ((4 : F) + (1 + 1)) - 1 = 4 + 1
      rw [← add_assoc 4 1 1, add_sub_cancel]
    rw [h_sub]; exact div_pos h5_pos h6_pos
  have h_ds : m85_clausius_entropy_rate
      (m85_hydraulic_pump_power (m85_carbon_nanopore_1v_cell : m85_OnsagerNanopore F) 2
        (m85_operating_voltage m85_carbon_nanopore_1v_cell 2 2))
      (m85_harvested_dc_power m85_carbon_nanopore_1v_cell 2 2) 3 = (4 + 1) / (4 + 2) := by
    unfold m85_clausius_entropy_rate
    rw [h_phyd, h_pdc]
    apply eq_of_mul_right_cancel h6_ne
    rw [div_mul_cancel _ h6_ne, h6_23, mul_comm 2 3,
        ← mul_assoc ((3 - (1 : F) / 2) / 3) 3 2, div_mul_cancel _ h3_ne,
        sub_mul, div_mul_cancel _ two_ne_zero, mul_comm (3 : F) 2, m85_two_mul 3]
    show (((2 : F) + 1) + (2 + 1)) - 1 = 4 + 1
    rw [← add_assoc ((2 : F) + 1) 2 1, add_sub_cancel, add_comm (2 : F) 1, add_assoc (1 : F) 2 2]
    show (1 : F) + (2 + 2) = 4 + 1
    rw [add_comm]; rfl
  exact ⟨h_valid, ⟨h_voc, by rw [h_voc]; exact h1_pos⟩,
    ⟨h_vload, h_pdc, by rw [h_pdc]; exact div_pos h1_pos two_pos⟩,
    ⟨h_phyd, h_fl_witness⟩,
    ⟨h_eta, by rw [h_eta]; exact div_pos h1_pos h6_pos, h_eta_lt1⟩,
    ⟨h_ds, by rw [h_ds]; exact div_pos h5_pos h6_pos⟩⟩


/-! ### Wave 2/3 Slice 05 Zero-Axiom Cross-Domain Lemmas (M85 × M97 × M186) -/

private theorem w2s05_two_mul_eq (x : F) : (2 : F) * x = x + x := by
  show ((1 : F) + 1) * x = x + x
  rw [add_mul, one_mul]

private theorem w2s05_two_mul_two_eq : (2 : F) * 2 = (4 : F) := by
  rw [w2s05_two_mul_eq]; rfl

/-- **New Lemma (`m85_onsager_reciprocity_implies_positive_schur_conductance`)**:
    Links `M85` symmetric Onsager nanopore reciprocity (`L_pe = L_ep`, `L_pp > 0`, `det L > 0`)
    to a strictly positive Schur-complement effective conductance `L_ee - L_pe² / L_pp > 0`. -/
theorem m85_onsager_reciprocity_implies_positive_schur_conductance
    (cell : m85_OnsagerNanopore F)
    (h_rec : cell.L_pe = cell.L_ep)
    (h_pp  : (0 : F) < cell.L_pp)
    (h_det : (0 : F) < cell.L_pp * cell.L_ee - cell.L_pe * cell.L_ep) :
    (0 : F) < cell.L_ee - sq cell.L_pe / cell.L_pp := by
  have hpp_ne : cell.L_pp ≠ 0 := ne_of_gt h_pp
  have h_eq : cell.L_ee - sq cell.L_pe / cell.L_pp =
      (cell.L_pp * cell.L_ee - cell.L_pe * cell.L_ep) / cell.L_pp := by
    apply eq_of_mul_right_cancel hpp_ne
    rw [sub_mul, div_mul_cancel _ hpp_ne, div_mul_cancel _ hpp_ne, mul_comm cell.L_ee cell.L_pp]
    unfold sq; rw [h_rec]
  rw [h_eq]; exact div_pos h_det h_pp

/-- **New Lemma (`m85_wheatstone_symmetric_drift_quadratic_null`)**:
    Self-dual Wheatstone Weil 2-jet quadratic null stability: under symmetric differential
    conductance drift `(1+δ, 1-δ, 1-δ, 1+δ)`, the normalized null power equals `δ²` identically. -/
theorem m85_wheatstone_symmetric_drift_quadratic_null
    (R δ : F) (hR : (0 : F) < R) :
    let G1 := R * (1 + δ); let G2 := R * (1 - δ)
    let G3 := R * (1 - δ); let G4 := R * (1 + δ)
    (G1 * G4 - G2 * G3 = (4 : F) * sq R * δ) ∧
    (sq (G1 * G4 - G2 * G3) / sq ((G1 + G2) * (G3 + G4)) = sq δ) := by
  dsimp only
  have hR_ne : R ≠ 0 := ne_of_gt hR
  have h1p_add : (1 + δ) + (1 - δ) = (2 : F) := by
    calc (1 + δ) + (1 - δ)
      _ = (1 + 1) + (δ - δ) := by
            rw [add_assoc 1 δ (1 - δ), sub_eq_add_neg 1 δ, ← add_assoc δ 1 (-δ),
                add_comm δ 1, add_assoc 1 δ (-δ), ← sub_eq_add_neg, ← add_assoc]
      _ = (2 : F) := by rw [sub_self, add_zero]; rfl
  have h_num : (R * (1 + δ)) * (R * (1 + δ)) - (R * (1 - δ)) * (R * (1 - δ)) =
      (4 : F) * sq R * δ := by
    have h1 : (R * (1 + δ)) * (R * (1 + δ)) = sq R * sq (1 + δ) := by unfold sq; rw [mul_mul_mul_comm]
    have h2 : (R * (1 - δ)) * (R * (1 - δ)) = sq R * sq (1 - δ) := by unfold sq; rw [mul_mul_mul_comm]
    rw [h1, h2, ← mul_sub]
    have hdiff : sq (1 + δ) - sq (1 - δ) = (4 : F) * δ := by
      have ha : sq (1 + δ) = (1 + sq δ) + (2 : F) * δ := by
        unfold sq; rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, w2s05_two_mul_eq]
        calc (1 + δ) + (δ + δ * δ)
          _ = 1 + (δ + (δ + δ * δ)) := add_assoc 1 δ (δ + δ * δ)
          _ = 1 + ((δ + δ) + δ * δ) := by rw [add_assoc δ δ (δ * δ)]
          _ = 1 + (δ * δ + (δ + δ)) := by rw [add_comm (δ + δ) (δ * δ)]
          _ = (1 + δ * δ) + (δ + δ) := (add_assoc 1 (δ * δ) (δ + δ)).symm
      have hb : sq (1 - δ) = (1 + sq δ) - (2 : F) * δ := by
        unfold sq; rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, w2s05_two_mul_eq]
        rw [sub_eq_add_neg (1 - δ) (δ - δ * δ), neg_sub, sub_eq_add_neg 1 δ,
            sub_eq_add_neg (1 + δ * δ) (δ + δ), neg_add, sub_eq_add_neg (δ * δ) δ]
        calc (1 + -δ) + (δ * δ + -δ)
          _ = 1 + (-δ + (δ * δ + -δ)) := add_assoc 1 (-δ) (δ * δ + -δ)
          _ = 1 + (-δ + (-δ + δ * δ)) := by rw [add_comm (δ * δ) (-δ)]
          _ = 1 + ((-δ + -δ) + δ * δ) := by rw [← add_assoc (-δ) (-δ) (δ * δ)]
          _ = 1 + (δ * δ + (-δ + -δ)) := by rw [add_comm (-δ + -δ) (δ * δ)]
          _ = (1 + δ * δ) + (-δ + -δ) := (add_assoc 1 (δ * δ) (-δ + -δ)).symm
      rw [ha, hb, sub_eq_add_neg, neg_sub, sub_eq_add_neg ((2 : F) * δ) (1 + sq δ)]
      calc ((1 + sq δ) + (2 : F) * δ) + ((2 : F) * δ + -(1 + sq δ))
        _ = ((1 + sq δ) + -(1 + sq δ)) + ((2 : F) * δ + (2 : F) * δ) := by
              rw [add_assoc (1 + sq δ) ((2 : F) * δ), ← add_assoc ((2 : F) * δ) ((2 : F) * δ),
                  add_comm ((2 : F) * δ + (2 : F) * δ) (-(1 + sq δ)),
                  ← add_assoc (1 + sq δ) (-(1 + sq δ))]
        _ = (4 : F) * δ := by rw [add_neg_cancel, zero_add, ← add_mul]; rfl
    rw [hdiff, ← mul_assoc, mul_comm (sq R) (4 : F)]
  have h_den : (R * (1 + δ) + R * (1 - δ)) * (R * (1 - δ) + R * (1 + δ)) =
      (4 : F) * sq R := by
    have hsum1 : R * (1 + δ) + R * (1 - δ) = (2 : F) * R := by rw [← mul_add, h1p_add, mul_comm]
    have hsum2 : R * (1 - δ) + R * (1 + δ) = (2 : F) * R := by rw [add_comm, hsum1]
    rw [hsum1, hsum2, mul_mul_mul_comm]; unfold sq; rw [w2s05_two_mul_two_eq]
  refine ⟨h_num, ?_⟩
  rw [h_num, h_den]
  have h4R_ne : (4 : F) * sq R ≠ 0 := mul_ne_zero four_ne_zero (mul_ne_zero hR_ne hR_ne)
  have hsq4R_ne : sq ((4 : F) * sq R) ≠ 0 := mul_ne_zero h4R_ne h4R_ne
  have h_sq_num : sq ((4 : F) * sq R * δ) = sq ((4 : F) * sq R) * sq δ := by unfold sq; rw [mul_mul_mul_comm]
  rw [h_sq_num]
  apply eq_of_mul_right_cancel hsq4R_ne
  rw [div_mul_cancel _ hsq4R_ne, mul_comm]

#print axioms m85_onsager_reciprocity_implies_positive_schur_conductance
#print axioms m85_wheatstone_symmetric_drift_quadratic_null

end HydrovoltaicStreamingPotentialEvaporationElectricityModule
