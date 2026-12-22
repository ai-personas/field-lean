/-! ## Module 86: Shattering "'Electricity From Thin Air' Is Impossible Without Light, Wind, or Temperature Difference" via Asymmetric Moisture-Sorption Hygroelectric (`Air-Gen` / `MEG`) Proton-Gradient Generators (`Init`-Only, Zero `Classical.choice`) -/

section HygroelectricAtmosphericHumidityGradientMoistureGeneratorModule

variable {F : Type u} [OrderedField F]

/-! ### Section 86.1: Constructive Natural-Number Scaling & Ordered-Field Algebraic Foundations -/

/-- Constructive embedding `Nat → F` for arbitrary `N_s × N_p` 3D-stacked `Air-Gen` arrays. -/
def m86_ofNat : Nat → F
  | 0 => 0
  | n + 1 => m86_ofNat n + 1

/-- Doubling identity `2 * x = x + x` over any `OrderedField F`. -/
private theorem m86_two_mul (x : F) : (2 : F) * x = x + x := by
  calc (2 : F) * x
    _ = ((1 : F) + 1) * x := rfl
    _ = 1 * x + 1 * x := add_mul 1 1 x
    _ = x + x := by rw [one_mul]
/-- Right-doubling identity `x * 2 = x + x` over any `OrderedField F`. -/
private theorem m86_mul_two (x : F) : x * (2 : F) = x + x := by
  rw [mul_comm, m86_two_mul]
/-- Non-negativity of `m86_ofNat n` for every `n : Nat`. -/
theorem m86_ofNat_nonneg : ∀ (n : Nat), (0 : F) ≤ m86_ofNat n
  | 0 => le_refl 0
  | n + 1 => add_nonneg (m86_ofNat_nonneg n) (le_of_lt OrderedField.zero_lt_one)
/-- Strict positivity of `m86_ofNat (n + 1)` for every `n : Nat`. -/
theorem m86_ofNat_succ_pos (n : Nat) : (0 : F) < m86_ofNat (n + 1) :=
  add_pos_of_nonneg_of_pos (m86_ofNat_nonneg n) OrderedField.zero_lt_one
/-- Additive homomorphism `m86_ofNat (m + n) = m86_ofNat m + m86_ofNat n`. -/
theorem m86_ofNat_add (m : Nat) : ∀ (n : Nat),
    m86_ofNat (m + n) = (m86_ofNat m : F) + m86_ofNat n
  | 0 => (add_zero (m86_ofNat m)).symm
  | n + 1 => by
    change m86_ofNat (m + n) + 1 = m86_ofNat m + (m86_ofNat n + 1)
    rw [m86_ofNat_add m n, add_assoc]
/-- Multiplicative homomorphism `m86_ofNat (m * n) = m86_ofNat m * m86_ofNat n`. -/
theorem m86_ofNat_mul (m : Nat) : ∀ (n : Nat),
    m86_ofNat (m * n) = (m86_ofNat m : F) * m86_ofNat n
  | 0 => (mul_zero (m86_ofNat m)).symm
  | n + 1 => by
    rw [Nat.mul_succ m n, m86_ofNat_add (m * n) m, m86_ofNat_mul m n]
    change m86_ofNat m * m86_ofNat n + m86_ofNat m = m86_ofNat m * (m86_ofNat n + 1)
    rw [mul_add, mul_one]
/-- Quotient non-negativity `0 ≤ a / b` whenever `0 ≤ a` and `0 < b`. -/
private theorem m86_div_nonneg {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) : (0 : F) ≤ a / b := by
  rw [div_eq_mul_inv]
  exact mul_nonneg ha (le_of_lt (inv_pos hb))
/-- Order preservation under left multiplication by a non-negative scalar `0 ≤ c`. -/
private theorem m86_mul_le_mul_of_nonneg_left {a b c : F} (hab : a ≤ b) (hc : (0 : F) ≤ c) :
    c * a ≤ c * b := by
  apply hyst_sub_nonneg_iff.mp
  rw [← mul_sub]
  exact mul_nonneg hc (hyst_sub_nonneg_iff.mpr hab)
/-- Common-denominator addition `a / c + b / c = (a + b) / c`. -/
private theorem m86_div_add_div_same (a b c : F) : a / c + b / c = (a + b) / c := by
  rw [div_eq_mul_inv a c, div_eq_mul_inv b c, div_eq_mul_inv (a + b) c, ← add_mul]
/-- Common-denominator subtraction `a / c - b / c = (a - b) / c`. -/
private theorem m86_div_sub_div_same (a b c : F) : a / c - b / c = (a - b) / c := by
  rw [div_eq_mul_inv a c, div_eq_mul_inv b c, div_eq_mul_inv (a - b) c, ← sub_mul]
/-- Exact square of a quotient `sq (a / b) = sq a / sq b` for `b ≠ 0`. -/
private theorem m86_sq_div {a b : F} (hb : b ≠ 0) : sq (a / b) = sq a / sq b := by
  have h_sqb_ne : sq b ≠ 0 := mul_ne_zero hb hb
  apply eq_of_mul_right_cancel h_sqb_ne
  rw [div_mul_cancel _ h_sqb_ne]
  unfold sq
  rw [mul_mul_mul_comm (a / b) (a / b) b b, div_mul_cancel _ hb]
/-- Completion-of-the-square algebraic kernel: `sq (a + b) - 4 * (a * b) = sq (b - a)`. -/
private theorem m86_sum_sq_sub_four_mul (a b : F) :
    sq (a + b) - (4 : F) * (a * b) = sq (b - a) := by
  have h_4ab : (4 : F) * (a * b) = (a * b + a * b) + (a * b + a * b) := by
    show ((2 : F) + 2) * (a * b) = (a * b + a * b) + (a * b + a * b)
    rw [add_mul, m86_two_mul]
  have h_plus : sq (a + b) = (sq a + sq b) + (a * b + a * b) := by
    unfold sq
    rw [mul_add (a + b) a b, add_mul a b a, add_mul a b b, mul_comm b a,
        add_comm (a * b) (b * b), add_add_add_comm]
  have h_minus : sq (b - a) + ((a * b + a * b) + (a * b + a * b)) = sq (a + b) := by
    have h_sub_exp : sq (b - a) = (sq b + sq a) - (a * b + a * b) := by
      unfold sq
      rw [mul_sub (b - a) b a, sub_mul b a b, sub_mul b a a, mul_comm b a,
          sub_eq_add_neg (b * b - a * b) _, sub_eq_add_neg (b * b) _,
          sub_eq_add_neg (a * b) (a * a), neg_add, neg_neg,
          add_comm (-(a * b)) (a * a), add_add_add_comm, ← neg_add, ← sub_eq_add_neg]
    rw [h_sub_exp, add_comm (sq b) (sq a), ← add_assoc, sub_add_cancel, h_plus]
  rw [← h_minus, h_4ab, add_sub_cancel]

/-! ### Section 86.2: Asymmetric Moisture-Sorption Hygroelectric (`Air-Gen` / `MEG`) Physics -/

/-- Operational hygroelectric thin-film state (`Geobacter` protein nanowires, sulfonated
    graphene oxide `GO-SO3H`, or `PSS/PVA` nanoporous polyelectrolyte) in ambient indoor air:
    `c_H_top, c_H_bot` (mobile dissociated proton concentrations at top air-exposed vs. bottom
    sealed electrode), `dmu_H` (proton chemical-potential drop `μ_H(top) - μ_H(bot)`),
    `q_H > 0` (proton charge), `R_ionic > 0` (nanopore Grotthuss proton-hopping resistance),
    and `Phi_light, v_wind, dT_thermal` (all `0` in dark, windless, isothermal air). -/
structure m86_HygroelectricFilm (F : Type u) where
  c_H_top    : F
  c_H_bot    : F
  dmu_H      : F
  q_H        : F
  R_ionic    : F
  Phi_light  : F
  v_wind     : F
  dT_thermal : F

/-- Open-circuit Nernst proton-diffusion hygroelectric EMF: `V_oc = dmu_H / q_H`. -/
def m86_nernstOpenCircuitEmf (dmu_H q_H : F) : F := dmu_H / q_H
/-- Continuous DC proton-driven loop current into external load `R_load`. -/
def m86_filmLoopCurrent (V_oc R_ionic R_load : F) : F := V_oc / (R_ionic + R_load)
/-- Terminal DC voltage across the external load resistor `R_load`. -/
def m86_externalLoadVoltage (V_oc R_ionic R_load : F) : F :=
  R_load * m86_filmLoopCurrent V_oc R_ionic R_load

/-- Continuous DC electrical power harvested by external load `R_load`. -/
def m86_externalLoadPower (V_oc R_ionic R_load : F) : F :=
  R_load * sq (m86_filmLoopCurrent V_oc R_ionic R_load)

/-- Internal Grotthuss proton-migration Joule heating power inside the nanopore network. -/
def m86_internalIonicJouleHeat (V_oc R_ionic R_load : F) : F :=
  R_ionic * sq (m86_filmLoopCurrent V_oc R_ionic R_load)

/-- Net proton molar/particle transport rate across the film: `J_H = I_load / q_H`. -/
def m86_protonMolarFluxCurrent (I_load q_H : F) : F := I_load / q_H
/-- Moisture sorption-diffusion chemical Gibbs free-energy release rate: `(I_load / q_H) * dmu_H`. -/
def m86_chemicalSorptionFreeEnergyPower (I_load q_H dmu_H : F) : F :=
  m86_protonMolarFluxCurrent I_load q_H * dmu_H

/-- Canonical index `0 : Fin 2` matching `finSum 2` expansion. -/
def m86_fin2_0 : Fin 2 := castSuccFin (lastFin 0)
/-- Canonical index `1 : Fin 2` matching `finSum 2` expansion. -/
def m86_fin2_1 : Fin 2 := lastFin 1
/-- Two-term expansion `finSum 2 f = f 0 + f 1` for 2-branch loop circuit graphs. -/
theorem m86_finSum_two (f : Fin 2 → F) : finSum 2 f = f m86_fin2_0 + f m86_fin2_1 := by
  show (0 + f m86_fin2_0) + f m86_fin2_1 = f m86_fin2_0 + f m86_fin2_1
  rw [zero_add]
/-- Two-node (`0` = bottom sealed electrode, `1` = top porous air electrode) directed graph
    coupling the active hygroelectric nanopore channel (`edge 0`) to external load (`edge 1`). -/
def m86_twoNodeHygroGraph : CircuitGraph 2 2 where
  src := fun e => if e.val = 0 then m86_fin2_0 else m86_fin2_1
  dst := fun e => if e.val = 0 then m86_fin2_1 else m86_fin2_0

/-- For any single-valued chemical-potential law `mu_fn`, `c_H_top = c_H_bot` forces `dmu_H = 0`. -/
theorem m86_chemical_potential_zero_of_symmetric_concentration
    (mu_fn : F → F) {c_H_top c_H_bot : F} (h_sym : c_H_top = c_H_bot) :
    mu_fn c_H_top - mu_fn c_H_bot = 0 := by
  rw [h_sym, sub_self]
/-- For any strictly increasing chemical-potential law `mu_fn`, `c_H_bot < c_H_top` yields `0 < dmu_H`. -/
theorem m86_strict_monotone_activity_asymmetric_dmu_pos
    (mu_fn : F → F) (h_mono : ∀ c1 c2 : F, c1 < c2 → mu_fn c1 < mu_fn c2)
    {c_H_top c_H_bot : F} (h_asym : c_H_bot < c_H_top) :
    (0 : F) < mu_fn c_H_top - mu_fn c_H_bot :=
  sub_pos_of_lt (h_mono c_H_bot c_H_top h_asym)

/-- Graph-theoretic Faraday-Tellegen loop realization of the hygroelectric `Air-Gen` circuit:
    uniform loop current `i = (I_loop, I_loop)` satisfies `divergence = 0` (`KCL`) and
    `dot v i + dot dPhi i = 0`, showing non-conservative Nernst chemical EMF drives steady DC power. -/
theorem m86_hygroelectric_graph_tellegen_loop_balance
    (phi : Fin 2 → F) (v dPhi : Fin 2 → F) (I_loop : F)
    (h_faraday : ∀ e : Fin 2, v e = coboundary m86_twoNodeHygroGraph phi e - dPhi e) :
    let i_edge : Fin 2 → F := fun _ => I_loop
    (∀ w : Fin 2, divergence m86_twoNodeHygroGraph i_edge w = 0) ∧
    dot v i_edge + dot dPhi i_edge = 0 := by
  dsimp only
  have h01 : m86_fin2_0 ≠ m86_fin2_1 := fun h => by
    have hv : (0 : Nat) = 1 := congrArg Fin.val h
    exact Nat.noConfusion hv
  have h10 : m86_fin2_1 ≠ m86_fin2_0 := fun h => h01 h.symm
  have h_div : ∀ w : Fin 2, divergence m86_twoNodeHygroGraph (fun _ => I_loop) w = 0 := by
    intro w
    unfold divergence
    rw [m86_finSum_two]
    cases lt_or_eq_of_lt_succ w.isLt with
    | inl h0 =>
      cases lt_or_eq_of_lt_succ h0 with
      | inl h_imp => exact False.elim (by cases h_imp)
      | inr hw0 =>
        have hw : w = m86_fin2_0 := fin_eq_of_val_eq hw0
        rw [hw]
        show ((if m86_fin2_0 = m86_fin2_0 then I_loop else 0) -
              (if m86_fin2_1 = m86_fin2_0 then I_loop else 0)) +
             ((if m86_fin2_1 = m86_fin2_0 then I_loop else 0) -
              (if m86_fin2_0 = m86_fin2_0 then I_loop else 0)) = 0
        rw [if_pos rfl, if_neg h10, sub_add_sub_cancel, sub_self]
    | inr hw1 =>
      have hw : w = m86_fin2_1 := fin_eq_of_val_eq hw1
      rw [hw]
      show ((if m86_fin2_0 = m86_fin2_1 then I_loop else 0) -
            (if m86_fin2_1 = m86_fin2_1 then I_loop else 0)) +
           ((if m86_fin2_1 = m86_fin2_1 then I_loop else 0) -
            (if m86_fin2_0 = m86_fin2_1 then I_loop else 0)) = 0
      rw [if_neg h01, if_pos rfl, sub_add_sub_cancel, sub_self]
  exact ⟨h_div, emergent_faraday_tellegen m86_twoNodeHygroGraph phi v dPhi _ h_div h_faraday⟩

/-- **Flagship Theorem 86.1 (`invented_m86_symmetric_moisture_film_zero_emf_nogo`)**:
    Any chemically symmetric polymer or graphene-oxide film (`c_H_top = c_H_bot`, zero proton
    chemical-potential difference `dmu_H = 0`) generates identically zero Nernst diffusion EMF
    (`V_meg = 0`), zero current (`I_load = 0`), and zero positive load power (`P_load = 0`, `P_load ≤ 0`). -/
theorem invented_m86_symmetric_moisture_film_zero_emf_nogo
    (film : m86_HygroelectricFilm F) (mu_fn : F → F) (R_load : F)
    (h_sym_conc : film.c_H_top = film.c_H_bot)
    (h_mu_law : film.dmu_H = mu_fn film.c_H_top - mu_fn film.c_H_bot) :
    let V_meg := m86_nernstOpenCircuitEmf film.dmu_H film.q_H
    let I_load := m86_filmLoopCurrent V_meg film.R_ionic R_load
    let P_load := m86_externalLoadPower V_meg film.R_ionic R_load
    film.dmu_H = 0 ∧ V_meg = 0 ∧ I_load = 0 ∧ P_load = 0 ∧ P_load ≤ 0 := by
  dsimp only
  have h_dmu0 : film.dmu_H = 0 := by
    rw [h_mu_law]
    exact m86_chemical_potential_zero_of_symmetric_concentration mu_fn h_sym_conc
  have h_vmeg0 : m86_nernstOpenCircuitEmf film.dmu_H film.q_H = 0 := by
    unfold m86_nernstOpenCircuitEmf
    rw [h_dmu0, div_eq_mul_inv, zero_mul]
  have h_iload0 :
      m86_filmLoopCurrent (m86_nernstOpenCircuitEmf film.dmu_H film.q_H) film.R_ionic R_load = 0 := by
    unfold m86_filmLoopCurrent
    rw [h_vmeg0, div_eq_mul_inv, zero_mul]
  have h_pload0 :
      m86_externalLoadPower (m86_nernstOpenCircuitEmf film.dmu_H film.q_H) film.R_ionic R_load = 0 := by
    unfold m86_externalLoadPower sq
    rw [h_iload0, mul_zero, mul_zero]
  have h_pload_nonpos :
      m86_externalLoadPower (m86_nernstOpenCircuitEmf film.dmu_H film.q_H) film.R_ionic R_load ≤ 0 := by
    rw [h_pload0]
    exact le_refl 0
  exact ⟨h_dmu0, h_vmeg0, h_iload0, h_pload0, h_pload_nonpos⟩

/-- **Flagship Theorem 86.2 (`invented_m86_asymmetric_sulfonic_proton_dissociation_nernst_emf`)**:
    When ambient atmospheric moisture adsorbs onto an asymmetric functional-group gradient
    (`dmu_H > 0` across immobilized anions and mobile protons `q_H > 0`), open-circuit hygroelectric
    voltage `V_oc = dmu_H / q_H > 0` and continuous DC load power
    `P_DC = R_load * sq (V_oc / (R_ionic + R_load)) > 0` emerge in **complete darkness
    (`Phi_light = 0`), zero wind (`v_wind = 0`), and isothermal air (`dT_thermal = 0`)**! -/
theorem invented_m86_asymmetric_sulfonic_proton_dissociation_nernst_emf
    (film : m86_HygroelectricFilm F) {R_load : F}
    (h_dark : film.Phi_light = 0)
    (h_still : film.v_wind = 0)
    (h_isothermal : film.dT_thermal = 0)
    (h_dmu_pos : (0 : F) < film.dmu_H)
    (h_qH_pos : (0 : F) < film.q_H)
    (h_Rion_pos : (0 : F) < film.R_ionic)
    (h_Rload_pos : (0 : F) < R_load) : let V_oc := m86_nernstOpenCircuitEmf film.dmu_H film.q_H
    let I_dc := m86_filmLoopCurrent V_oc film.R_ionic R_load
    let P_dc := m86_externalLoadPower V_oc film.R_ionic R_load
    (film.Phi_light = 0 ∧ film.v_wind = 0 ∧ film.dT_thermal = 0) ∧
    V_oc = film.dmu_H / film.q_H ∧
    (0 : F) < V_oc ∧
    (0 : F) < I_dc ∧
    P_dc = R_load * sq (V_oc / (film.R_ionic + R_load)) ∧
    (0 : F) < P_dc := by
  dsimp only
  have h_voc_pos : (0 : F) < m86_nernstOpenCircuitEmf film.dmu_H film.q_H :=
    div_pos h_dmu_pos h_qH_pos
  have h_idc_pos : (0 : F) < m86_filmLoopCurrent (m86_nernstOpenCircuitEmf film.dmu_H film.q_H)
        film.R_ionic R_load :=
    div_pos h_voc_pos (add_pos h_Rion_pos h_Rload_pos)
  have h_pdc_pos :
      (0 : F) < m86_externalLoadPower (m86_nernstOpenCircuitEmf film.dmu_H film.q_H)
        film.R_ionic R_load :=
    OrderedField.mul_pos h_Rload_pos (sq_pos_of_ne_zero (ne_of_gt h_idc_pos))
  exact ⟨⟨h_dark, h_still, h_isothermal⟩, rfl, h_voc_pos, h_idc_pos, rfl, h_pdc_pos⟩

/-! ### Section 86.3: Exact Chemical-to-Electrical First-Law Conservation & Matched-Impedance Peak Power -/

/-- **Flagship Theorem 86.3 (`invented_m86_hygroelectric_chemical_to_electrical_first_law_balance`)**:
    Exact First-Law power conservation between moisture sorption-diffusion Gibbs free-energy
    release `P_chem = (I_load / q_H) * dmu_H`, external harvested DC electrical power
    `R_load * sq I_load`, and internal proton-migration resistance heat `R_ionic * sq I_load`:
    `P_chem = R_load * sq I_load + R_ionic * sq I_load`! -/
theorem invented_m86_hygroelectric_chemical_to_electrical_first_law_balance
    {dmu_H q_H R_ionic R_load : F}
    (h_qH_ne : q_H ≠ 0)
    (h_Rsum_ne : R_ionic + R_load ≠ 0) : let V_oc := m86_nernstOpenCircuitEmf dmu_H q_H
    let I_load := m86_filmLoopCurrent V_oc R_ionic R_load
    let P_chem := m86_chemicalSorptionFreeEnergyPower I_load q_H dmu_H
    P_chem = (I_load / q_H) * dmu_H ∧
    P_chem = R_load * sq I_load + R_ionic * sq I_load ∧
    P_chem = m86_externalLoadPower V_oc R_ionic R_load +
             m86_internalIonicJouleHeat V_oc R_ionic R_load := by
  dsimp only
  let V_oc := m86_nernstOpenCircuitEmf dmu_H q_H
  let I_load := m86_filmLoopCurrent V_oc R_ionic R_load
  have h_flux_emf : (I_load / q_H) * dmu_H = I_load * V_oc := by
    unfold V_oc m86_nernstOpenCircuitEmf
    apply eq_of_mul_right_cancel h_qH_ne
    calc ((I_load / q_H) * dmu_H) * q_H
      _ = ((I_load / q_H) * q_H) * dmu_H := by
          rw [mul_assoc (I_load / q_H) dmu_H q_H, mul_comm dmu_H q_H,
              ← mul_assoc (I_load / q_H) q_H dmu_H]
      _ = I_load * dmu_H := by rw [div_mul_cancel _ h_qH_ne]
      _ = I_load * ((dmu_H / q_H) * q_H) := by rw [div_mul_cancel _ h_qH_ne]
      _ = (I_load * (dmu_H / q_H)) * q_H := (mul_assoc I_load (dmu_H / q_H) q_H).symm
  have h_kvl : V_oc = (R_ionic + R_load) * I_load := by
    unfold I_load m86_filmLoopCurrent
    exact (mul_div_cancel_left V_oc h_Rsum_ne).symm
  have h_balance : m86_chemicalSorptionFreeEnergyPower I_load q_H dmu_H =
      R_load * sq I_load + R_ionic * sq I_load := by
    unfold m86_chemicalSorptionFreeEnergyPower m86_protonMolarFluxCurrent sq
    rw [h_flux_emf, h_kvl, mul_comm I_load ((R_ionic + R_load) * I_load),
        mul_assoc (R_ionic + R_load) I_load I_load, add_mul R_ionic R_load (I_load * I_load),
        add_comm (R_ionic * (I_load * I_load)) (R_load * (I_load * I_load))]
  exact ⟨rfl, h_balance, h_balance⟩
/-- Exact chemical-to-electrical conversion efficiency law:
    `η_hygro = P_load / P_chem = R_load / (R_ionic + R_load) ∈ (0, 1)`. -/
theorem m86_hygroelectric_voltage_divider_efficiency
    {dmu_H q_H R_ionic R_load : F}
    (h_dmu_pos : (0 : F) < dmu_H)
    (h_qH_pos : (0 : F) < q_H)
    (h_Rion_pos : (0 : F) < R_ionic)
    (h_Rload_pos : (0 : F) < R_load) : let V_oc := m86_nernstOpenCircuitEmf dmu_H q_H
    let I_load := m86_filmLoopCurrent V_oc R_ionic R_load
    let P_chem := m86_chemicalSorptionFreeEnergyPower I_load q_H dmu_H
    let P_load := m86_externalLoadPower V_oc R_ionic R_load
    P_load / P_chem = R_load / (R_ionic + R_load) ∧
    (0 : F) < P_load / P_chem ∧
    P_load / P_chem < 1 := by
  dsimp only
  let V_oc := m86_nernstOpenCircuitEmf dmu_H q_H
  let I_load := m86_filmLoopCurrent V_oc R_ionic R_load
  have h_qH_ne : q_H ≠ 0 := ne_of_gt h_qH_pos
  have h_Rsum_pos : (0 : F) < R_ionic + R_load := add_pos h_Rion_pos h_Rload_pos
  have h_Rsum_ne : R_ionic + R_load ≠ 0 := ne_of_gt h_Rsum_pos
  have h_iload_pos : (0 : F) < I_load := div_pos (div_pos h_dmu_pos h_qH_pos) h_Rsum_pos
  have h_sq_ne : sq I_load ≠ 0 := ne_of_gt (sq_pos_of_ne_zero (ne_of_gt h_iload_pos))
  have h_fl := (invented_m86_hygroelectric_chemical_to_electrical_first_law_balance
    (dmu_H := dmu_H) h_qH_ne h_Rsum_ne).2.1
  have h_pchem_eq :
      m86_chemicalSorptionFreeEnergyPower I_load q_H dmu_H = (R_ionic + R_load) * sq I_load := by
    rw [h_fl, add_comm (R_load * sq I_load) (R_ionic * sq I_load), ← add_mul]
  have h_pchem_ne : m86_chemicalSorptionFreeEnergyPower I_load q_H dmu_H ≠ 0 := by
    rw [h_pchem_eq]
    exact mul_ne_zero h_Rsum_ne h_sq_ne
  have h_eff : m86_externalLoadPower V_oc R_ionic R_load /
        m86_chemicalSorptionFreeEnergyPower I_load q_H dmu_H =
      R_load / (R_ionic + R_load) := by
    apply eq_of_mul_right_cancel h_pchem_ne
    rw [div_mul_cancel _ h_pchem_ne, h_pchem_eq]
    unfold m86_externalLoadPower
    change R_load * sq I_load = (R_load / (R_ionic + R_load)) * ((R_ionic + R_load) * sq I_load)
    rw [← mul_assoc, div_mul_cancel _ h_Rsum_ne]
  have h_eff_pos : (0 : F) < m86_externalLoadPower V_oc R_ionic R_load /
        m86_chemicalSorptionFreeEnergyPower I_load q_H dmu_H := by
    rw [h_eff]
    exact div_pos h_Rload_pos h_Rsum_pos
  have h_eff_lt1 : m86_externalLoadPower V_oc R_ionic R_load /
        m86_chemicalSorptionFreeEnergyPower I_load q_H dmu_H < 1 := by
    rw [h_eff]
    have h_diff : (1 : F) - R_load / (R_ionic + R_load) = R_ionic / (R_ionic + R_load) := by
      apply eq_of_mul_right_cancel h_Rsum_ne
      rw [sub_mul, one_mul, div_mul_cancel _ h_Rsum_ne, div_mul_cancel _ h_Rsum_ne, add_sub_cancel]
    apply lt_of_sub_pos
    rw [h_diff]
    exact div_pos h_Rion_pos h_Rsum_pos
  exact ⟨h_eff, h_eff_pos, h_eff_lt1⟩
/-- Completion-of-the-square power deficit identity for atmospheric moisture harvesting:
    `sq V_oc / (4 * R_ionic) - P_load(R_load) = (sq V_oc * sq (R_load - R_ionic)) / ((4 * R_ionic) * sq (R_ionic + R_load))`. -/
theorem m86_matched_power_completion_of_square
    (V_oc : F) {R_ionic R_load : F}
    (h_Rion_ne : R_ionic ≠ 0)
    (h_Rsum_ne : R_ionic + R_load ≠ 0) :
    sq V_oc / ((4 : F) * R_ionic) - m86_externalLoadPower V_oc R_ionic R_load =
      (sq V_oc * sq (R_load - R_ionic)) / (((4 : F) * R_ionic) * sq (R_ionic + R_load)) := by
  have h_4R_ne : (4 : F) * R_ionic ≠ 0 := mul_ne_zero four_ne_zero h_Rion_ne
  have h_sqSum_ne : sq (R_ionic + R_load) ≠ 0 := mul_ne_zero h_Rsum_ne h_Rsum_ne
  have h_den_ne : ((4 : F) * R_ionic) * sq (R_ionic + R_load) ≠ 0 :=
    mul_ne_zero h_4R_ne h_sqSum_ne
  apply eq_of_mul_right_cancel h_den_ne
  rw [div_mul_cancel _ h_den_ne, sub_mul]
  have h_t1 : (sq V_oc / ((4 : F) * R_ionic)) * (((4 : F) * R_ionic) * sq (R_ionic + R_load)) =
      sq V_oc * sq (R_ionic + R_load) := by
    rw [← mul_assoc, div_mul_cancel _ h_4R_ne]
  have h_t2 :
      m86_externalLoadPower V_oc R_ionic R_load * (((4 : F) * R_ionic) * sq (R_ionic + R_load)) =
      sq V_oc * ((4 : F) * (R_ionic * R_load)) := by
    unfold m86_externalLoadPower m86_filmLoopCurrent
    rw [m86_sq_div h_Rsum_ne]
    calc (R_load * (sq V_oc / sq (R_ionic + R_load))) *
           (((4 : F) * R_ionic) * sq (R_ionic + R_load))
      _ = (R_load * ((4 : F) * R_ionic)) *
           ((sq V_oc / sq (R_ionic + R_load)) * sq (R_ionic + R_load)) :=
          mul_mul_mul_comm R_load _ ((4 : F) * R_ionic) _
      _ = (R_load * ((4 : F) * R_ionic)) * sq V_oc := by rw [div_mul_cancel _ h_sqSum_ne]
      _ = sq V_oc * ((4 : F) * (R_ionic * R_load)) := by
          rw [mul_comm (R_load * ((4 : F) * R_ionic)) (sq V_oc),
              mul_comm R_load ((4 : F) * R_ionic), mul_assoc (4 : F) R_ionic R_load]
  rw [h_t1, h_t2, ← mul_sub, m86_sum_sq_sub_four_mul R_ionic R_load]

/-- **Flagship Theorem 86.4 (`invented_m86_hygroelectric_matched_impedance_peak_power`)**:
    Completion of the square proves that `R_load = R_ionic` uniquely maximizes harvested
    atmospheric-moisture power at `P_max = sq V_oc / (4 * R_ionic)`, with strict inequality
    `P_load < P_max` for every mismatched `R_load ≠ R_ionic` whenever `V_oc ≠ 0`! -/
theorem invented_m86_hygroelectric_matched_impedance_peak_power
    {V_oc R_ionic R_load : F}
    (h_Rion_pos : (0 : F) < R_ionic)
    (h_Rload_nonneg : (0 : F) ≤ R_load) :
    m86_externalLoadPower V_oc R_ionic R_ionic = sq V_oc / ((4 : F) * R_ionic) ∧
    m86_externalLoadPower V_oc R_ionic R_load ≤ sq V_oc / ((4 : F) * R_ionic) ∧
    (V_oc ≠ 0 → R_load ≠ R_ionic →
      m86_externalLoadPower V_oc R_ionic R_load < sq V_oc / ((4 : F) * R_ionic)) := by
  have h_Rion_ne : R_ionic ≠ 0 := ne_of_gt h_Rion_pos
  have h_2R_ne : R_ionic + R_ionic ≠ 0 := ne_of_gt (add_pos h_Rion_pos h_Rion_pos)
  have h_Rsum_ne : R_ionic + R_load ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg h_Rion_pos h_Rload_nonneg)
  have h_peak_at_match :
      m86_externalLoadPower V_oc R_ionic R_ionic = sq V_oc / ((4 : F) * R_ionic) := by
    have h0 := m86_matched_power_completion_of_square V_oc h_Rion_ne h_2R_ne
    unfold sq at h0
    rw [sub_self, mul_zero, mul_zero, div_eq_mul_inv 0 _, zero_mul] at h0
    exact (sub_eq_zero_iff.mp h0).symm
  have h_den_pos : (0 : F) < ((4 : F) * R_ionic) * sq (R_ionic + R_load) :=
    OrderedField.mul_pos (OrderedField.mul_pos four_pos h_Rion_pos) (sq_pos_of_ne_zero h_Rsum_ne)
  have h_comp := m86_matched_power_completion_of_square V_oc h_Rion_ne h_Rsum_ne
  have h_upper : m86_externalLoadPower V_oc R_ionic R_load ≤ sq V_oc / ((4 : F) * R_ionic) := by
    apply hyst_sub_nonneg_iff.mp
    rw [h_comp]
    exact m86_div_nonneg (mul_nonneg (sq_nonneg V_oc) (sq_nonneg (R_load - R_ionic))) h_den_pos
  have h_strict : V_oc ≠ 0 → R_load ≠ R_ionic →
        m86_externalLoadPower V_oc R_ionic R_load < sq V_oc / ((4 : F) * R_ionic) := by
    intro h_voc_ne h_mismatch
    apply lt_of_sub_pos
    rw [h_comp]
    have h_diff_ne : R_load - R_ionic ≠ 0 := fun h0 => h_mismatch (sub_eq_zero_iff.mp h0)
    exact div_pos
      (OrderedField.mul_pos (sq_pos_of_ne_zero h_voc_ne) (sq_pos_of_ne_zero h_diff_ne))
      h_den_pos
  exact ⟨h_peak_at_match, h_upper, h_strict⟩

/-! ### Section 86.4: Coupled Proton Double-Layer Capacitance (`C_dl`) Implicit-Midpoint Transient Dynamics -/

/-- Parallel Thévenin resistance `R_th = (R_ionic * R_load) / (R_ionic + R_load)`. -/
def m86_theveninResistance (R_ionic R_load : F) : F := (R_ionic * R_load) / (R_ionic + R_load)
/-- Stored electrostatic energy in the proton double-layer capacitance: `(C_dl * sq v) / 2`. -/
def m86_dlStoredEnergy (C_dl v : F) : F := (C_dl * sq v) / 2
/-- Steady-state DC terminal voltage across the double-layer capacitor and load resistor. -/
def m86_dlSteadyStateVoltage (V_oc R_ionic R_load : F) : F := (R_load * V_oc) / (R_ionic + R_load)
/-- Exact implicit-midpoint error contraction factor for double-layer relaxation:
    `ρ = (2 C_dl R_ionic R_load - dt (R_ionic + R_load)) / (2 C_dl R_ionic R_load + dt (R_ionic + R_load))`. -/
def m86_dlMidpointContractionFactor (C_dl R_ionic R_load dt : F) : F :=
  ((2 : F) * (C_dl * (R_ionic * R_load)) - dt * (R_ionic + R_load)) /
    ((2 : F) * (C_dl * (R_ionic * R_load)) + dt * (R_ionic + R_load))

/-- Discrete implicit-midpoint state transition of coupled `(C_dl, V_oc, R_ionic, R_load)`. -/
structure m86_DoubleLayerTransientStep (F : Type u) where
  C_dl    : F
  V_oc    : F
  R_ionic : F
  R_load  : F
  dt      : F
  v0      : F
  v1      : F

/-- Exact Thévenin relaxation error relation: under implicit-midpoint KCL
    `C_dl * (v1 - v0) = dt * ((V_oc - v_mid) / R_ionic - v_mid / R_load)`,
    steady-state deviation updates linearly via `v1 - V_ss = ρ * (v0 - V_ss)`. -/
theorem m86_thevenin_kcl_error_identity
    {C_dl V_oc R_ionic R_load dt v0 v1 : F}
    (h_C_pos : (0 : F) < C_dl)
    (h_Rion_pos : (0 : F) < R_ionic)
    (h_Rload_pos : (0 : F) < R_load)
    (h_dt_pos : (0 : F) < dt)
    (h_kcl : C_dl * (v1 - v0) =
      dt * ((V_oc - ((v1 + v0) / 2)) / R_ionic - ((v1 + v0) / 2) / R_load)) :
    let V_ss := m86_dlSteadyStateVoltage V_oc R_ionic R_load
    v1 - V_ss = m86_dlMidpointContractionFactor C_dl R_ionic R_load dt * (v0 - V_ss) := by
  dsimp only
  let V_ss := m86_dlSteadyStateVoltage V_oc R_ionic R_load
  let RR := R_ionic * R_load
  let Rsum := R_ionic + R_load
  let tau2 := (2 : F) * (C_dl * RR)
  let gdt := dt * Rsum
  have h_Rion_ne : R_ionic ≠ 0 := ne_of_gt h_Rion_pos
  have h_Rload_ne : R_load ≠ 0 := ne_of_gt h_Rload_pos
  have h_Rsum_pos : (0 : F) < Rsum := add_pos h_Rion_pos h_Rload_pos
  have h_Rsum_ne : Rsum ≠ 0 := ne_of_gt h_Rsum_pos
  have h_tau2_pos : (0 : F) < tau2 := OrderedField.mul_pos two_pos
      (OrderedField.mul_pos h_C_pos (OrderedField.mul_pos h_Rion_pos h_Rload_pos))
  have h_gdt_pos : (0 : F) < gdt := OrderedField.mul_pos h_dt_pos h_Rsum_pos
  have h_den_ne : tau2 + gdt ≠ 0 := ne_of_gt (add_pos h_tau2_pos h_gdt_pos)
  have h_curr_clear : ∀ vm : F,
      ((V_oc - vm) / R_ionic - vm / R_load) * RR = Rsum * (V_ss - vm) := by
    intro vm
    have h_lhs : ((V_oc - vm) / R_ionic - vm / R_load) * RR = R_load * V_oc - Rsum * vm := by
      unfold RR Rsum
      rw [sub_mul,
          ← mul_assoc ((V_oc - vm) / R_ionic) R_ionic R_load, div_mul_cancel _ h_Rion_ne,
          mul_comm R_ionic R_load,
          ← mul_assoc (vm / R_load) R_load R_ionic, div_mul_cancel _ h_Rload_ne,
          sub_mul V_oc vm R_load, mul_comm V_oc R_load,
          sub_eq_add_neg (R_load * V_oc - vm * R_load) (vm * R_ionic),
          sub_eq_add_neg (R_load * V_oc) (vm * R_load),
          add_assoc (R_load * V_oc) (-(vm * R_load)) (-(vm * R_ionic)),
          ← neg_add, mul_comm vm R_load, mul_comm vm R_ionic,
          add_comm (R_load * vm) (R_ionic * vm), ← add_mul, ← sub_eq_add_neg]
    have h_vss_mul : Rsum * V_ss = R_load * V_oc :=
      mul_div_cancel_left (R_load * V_oc) h_Rsum_ne
    rw [h_lhs, mul_sub Rsum V_ss vm, h_vss_mul]
  have h_scaled : tau2 * ((v1 - V_ss) - (v0 - V_ss)) =
      -(gdt * ((v1 - V_ss) + (v0 - V_ss))) := by
    have h_diff_e : (v1 - V_ss) - (v0 - V_ss) = v1 - v0 := by
      rw [sub_eq_add_neg (v1 - V_ss) (v0 - V_ss), neg_sub, sub_add_sub_cancel]
    have h_sum_e : (v1 - V_ss) + (v0 - V_ss) = (v1 + v0) - (2 : F) * V_ss := by
      rw [sub_add_sub_comm, m86_two_mul]
    rw [h_diff_e, h_sum_e]
    calc ((2 : F) * (C_dl * RR)) * (v1 - v0)
      _ = (2 : F) * ((C_dl * RR) * (v1 - v0)) := mul_assoc 2 (C_dl * RR) (v1 - v0)
      _ = ((C_dl * RR) * (v1 - v0)) * 2 := mul_comm 2 _
      _ = (C_dl * (RR * (v1 - v0))) * 2 := by rw [mul_assoc C_dl RR (v1 - v0)]
      _ = (C_dl * ((v1 - v0) * RR)) * 2 := by rw [mul_comm RR (v1 - v0)]
      _ = ((C_dl * (v1 - v0)) * RR) * 2 := by rw [← mul_assoc C_dl (v1 - v0) RR]
      _ = ((dt * ((V_oc - ((v1 + v0) / 2)) / R_ionic - ((v1 + v0) / 2) / R_load)) * RR) * 2 := by
          rw [h_kcl]
      _ = (dt * Rsum) * ((V_ss - ((v1 + v0) / 2)) * 2) := by
          rw [mul_assoc dt _ RR, h_curr_clear ((v1 + v0) / 2),
              ← mul_assoc dt Rsum _, mul_assoc (dt * Rsum) _ 2]
      _ = -(gdt * ((v1 + v0) - (2 : F) * V_ss)) := by
          have h_inner : (V_ss - ((v1 + v0) / 2)) * 2 = -((v1 + v0) - (2 : F) * V_ss) := by
            rw [sub_mul, div_mul_cancel _ two_ne_zero, mul_comm V_ss 2, ← neg_sub]
          rw [h_inner, mul_neg]
  have h_lin : (tau2 + gdt) * (v1 - V_ss) = (tau2 - gdt) * (v0 - V_ss) := by
    apply add_right_cancel (c := gdt * (v0 - V_ss) - tau2 * (v0 - V_ss))
    calc (tau2 + gdt) * (v1 - V_ss) + (gdt * (v0 - V_ss) - tau2 * (v0 - V_ss))
      _ = (tau2 * (v1 - V_ss) - tau2 * (v0 - V_ss)) +
          (gdt * (v1 - V_ss) + gdt * (v0 - V_ss)) := by
          rw [add_mul tau2 gdt (v1 - V_ss),
              sub_eq_add_neg (gdt * (v0 - V_ss)) (tau2 * (v0 - V_ss)),
              add_comm (gdt * (v0 - V_ss)) (-(tau2 * (v0 - V_ss))),
              add_add_add_comm, ← sub_eq_add_neg]
      _ = tau2 * ((v1 - V_ss) - (v0 - V_ss)) + gdt * ((v1 - V_ss) + (v0 - V_ss)) := by
          rw [← mul_sub, ← mul_add]
      _ = 0 := by rw [h_scaled, neg_add_cancel]
      _ = (tau2 - gdt) * (v0 - V_ss) + (gdt - tau2) * (v0 - V_ss) := by
          rw [← add_mul, sub_add_sub_cancel, sub_self, zero_mul]
      _ = (tau2 - gdt) * (v0 - V_ss) + (gdt * (v0 - V_ss) - tau2 * (v0 - V_ss)) := by
          rw [sub_mul gdt tau2 (v0 - V_ss)]
  unfold m86_dlMidpointContractionFactor
  apply eq_of_mul_right_cancel h_den_ne
  calc (v1 - V_ss) * (tau2 + gdt)
    _ = (tau2 + gdt) * (v1 - V_ss) := mul_comm _ _
    _ = (tau2 - gdt) * (v0 - V_ss) := h_lin
    _ = (((tau2 - gdt) / (tau2 + gdt)) * (tau2 + gdt)) * (v0 - V_ss) := by
        rw [div_mul_cancel _ h_den_ne]
    _ = (((tau2 - gdt) / (tau2 + gdt)) * (v0 - V_ss)) * (tau2 + gdt) := by
        rw [mul_assoc ((tau2 - gdt) / (tau2 + gdt)) (tau2 + gdt) (v0 - V_ss),
            mul_comm (tau2 + gdt) (v0 - V_ss), ← mul_assoc]

/-- Unconditional A-stability of the implicit-midpoint double-layer contraction factor (`sq ρ < 1`). -/
theorem m86_midpoint_contraction_sq_lt_one
    {C_dl R_ionic R_load dt : F}
    (h_C_pos : (0 : F) < C_dl)
    (h_Rion_pos : (0 : F) < R_ionic)
    (h_Rload_pos : (0 : F) < R_load)
    (h_dt_pos : (0 : F) < dt) :
    sq (m86_dlMidpointContractionFactor C_dl R_ionic R_load dt) < 1 := by
  let a := (2 : F) * (C_dl * (R_ionic * R_load))
  let b := dt * (R_ionic + R_load)
  have ha_pos : (0 : F) < a := OrderedField.mul_pos two_pos
      (OrderedField.mul_pos h_C_pos (OrderedField.mul_pos h_Rion_pos h_Rload_pos))
  have hb_pos : (0 : F) < b := OrderedField.mul_pos h_dt_pos (add_pos h_Rion_pos h_Rload_pos)
  have hab_ne : a + b ≠ 0 := ne_of_gt (add_pos ha_pos hb_pos)
  have h_sq_pos : (0 : F) < sq (a + b) := sq_pos_of_ne_zero hab_ne
  have h_sq_ne : sq (a + b) ≠ 0 := ne_of_gt h_sq_pos
  have h_diff : (1 : F) - sq (m86_dlMidpointContractionFactor C_dl R_ionic R_load dt) =
        ((4 : F) * (a * b)) / sq (a + b) := by
    unfold m86_dlMidpointContractionFactor
    change (1 : F) - sq ((a - b) / (a + b)) = ((4 : F) * (a * b)) / sq (a + b)
    rw [m86_sq_div hab_ne]
    apply eq_of_mul_right_cancel h_sq_ne
    rw [sub_mul, one_mul, div_mul_cancel _ h_sq_ne, div_mul_cancel _ h_sq_ne]
    have h_id := m86_sum_sq_sub_four_mul b a
    rw [add_comm b a, mul_comm b a] at h_id
    have h_sum_eq : sq (a + b) = sq (a - b) + (4 : F) * (a * b) := by
      rw [← h_id, sub_add_cancel]
    rw [h_sum_eq, add_comm (sq (a - b)) ((4 : F) * (a * b)), add_sub_cancel]
  apply lt_of_sub_pos
  rw [h_diff]
  exact div_pos (OrderedField.mul_pos four_pos (OrderedField.mul_pos ha_pos hb_pos)) h_sq_pos

/-- **Flagship Theorem 86.5 (`invented_m86_double_layer_interfacial_capacitance_transient_harvesting`)**:
    Coupling the proton electric double-layer capacitance `C_dl > 0` with the diffusion source
    `(V_oc, R_ionic)` and load `R_load` under implicit-midpoint dynamics proves:
    1. Positive DC steady-state load voltage `0 < V_ss < V_oc`,
    2. **Exact discrete First-Law energy conservation** across every time step `dt > 0`,
    3. **Unconditional quadratic Lyapunov contraction** `sq (v₁ - V_ss) < sq (v₀ - V_ss)`, and
    4. **Strict monotonic convergence** (`v₀ < v₁ < V_ss`) from any `v₀ < V_ss` whenever
       `dt * (R_ionic + R_load) < 2 * (C_dl * (R_ionic * R_load))`! -/
theorem invented_m86_double_layer_interfacial_capacitance_transient_harvesting
    (s : m86_DoubleLayerTransientStep F)
    (h_C_pos : (0 : F) < s.C_dl)
    (h_Voc_pos : (0 : F) < s.V_oc)
    (h_Rion_pos : (0 : F) < s.R_ionic)
    (h_Rload_pos : (0 : F) < s.R_load)
    (h_dt_pos : (0 : F) < s.dt)
    (h_kcl : s.C_dl * (s.v1 - s.v0) =
      s.dt * ((s.V_oc - ((s.v1 + s.v0) / 2)) / s.R_ionic - ((s.v1 + s.v0) / 2) / s.R_load)) :
    let v_mid := (s.v1 + s.v0) / 2
    let i_ion := (s.V_oc - v_mid) / s.R_ionic
    let i_load := v_mid / s.R_load
    let V_ss := m86_dlSteadyStateVoltage s.V_oc s.R_ionic s.R_load
    ((0 : F) < V_ss ∧ V_ss < s.V_oc) ∧
    ((m86_dlStoredEnergy s.C_dl s.v1 - m86_dlStoredEnergy s.C_dl s.v0) +
      s.dt * (s.R_load * sq i_load + s.R_ionic * sq i_ion) =
      s.dt * (s.V_oc * i_ion)) ∧
    (s.v0 ≠ V_ss → sq (s.v1 - V_ss) < sq (s.v0 - V_ss)) ∧
    (s.dt * (s.R_ionic + s.R_load) < (2 : F) * (s.C_dl * (s.R_ionic * s.R_load)) →
      s.v0 < V_ss → (s.v0 < s.v1 ∧ s.v1 < V_ss)) := by
  dsimp only
  let v_mid := (s.v1 + s.v0) / 2
  let i_ion := (s.V_oc - v_mid) / s.R_ionic
  let i_load := v_mid / s.R_load
  let V_ss := m86_dlSteadyStateVoltage s.V_oc s.R_ionic s.R_load
  let rho := m86_dlMidpointContractionFactor s.C_dl s.R_ionic s.R_load s.dt
  have h_Rion_ne : s.R_ionic ≠ 0 := ne_of_gt h_Rion_pos
  have h_Rload_ne : s.R_load ≠ 0 := ne_of_gt h_Rload_pos
  have h_Rsum_pos : (0 : F) < s.R_ionic + s.R_load := add_pos h_Rion_pos h_Rload_pos
  have h_Rsum_ne : s.R_ionic + s.R_load ≠ 0 := ne_of_gt h_Rsum_pos
  have h_vss_pos : (0 : F) < V_ss :=
    div_pos (OrderedField.mul_pos h_Rload_pos h_Voc_pos) h_Rsum_pos
  have h_vss_lt_voc : V_ss < s.V_oc := by
    have h_diff : s.V_oc - V_ss = (s.R_ionic * s.V_oc) / (s.R_ionic + s.R_load) := by
      unfold V_ss m86_dlSteadyStateVoltage
      apply eq_of_mul_right_cancel h_Rsum_ne
      rw [sub_mul, div_mul_cancel _ h_Rsum_ne, div_mul_cancel _ h_Rsum_ne,
          mul_comm s.V_oc (s.R_ionic + s.R_load), add_mul, add_sub_cancel]
    apply lt_of_sub_pos
    rw [h_diff]
    exact div_pos (OrderedField.mul_pos h_Rion_pos h_Voc_pos) h_Rsum_pos
  have h_energy : (m86_dlStoredEnergy s.C_dl s.v1 - m86_dlStoredEnergy s.C_dl s.v0) +
        s.dt * (s.R_load * sq i_load + s.R_ionic * sq i_ion) =
      s.dt * (s.V_oc * i_ion) := by
    have h_dl_diff : m86_dlStoredEnergy s.C_dl s.v1 - m86_dlStoredEnergy s.C_dl s.v0 =
        s.dt * ((i_ion - i_load) * v_mid) := by
      unfold m86_dlStoredEnergy
      rw [midpoint_quadratic_diff s.C_dl s.v1 s.v0]
      change (s.C_dl * (s.v1 - s.v0)) * v_mid = s.dt * ((i_ion - i_load) * v_mid)
      rw [h_kcl]
      exact mul_assoc s.dt (i_ion - i_load) v_mid
    have h_load_vm : s.R_load * sq i_load = i_load * v_mid := by
      unfold sq
      rw [← mul_assoc s.R_load i_load i_load, mul_div_cancel_left v_mid h_Rload_ne,
          mul_comm v_mid i_load]
    have h_ion_vm : i_ion * v_mid + s.R_ionic * sq i_ion = s.V_oc * i_ion := by
      unfold sq
      rw [← mul_assoc s.R_ionic i_ion i_ion, mul_div_cancel_left (s.V_oc - v_mid) h_Rion_ne,
          mul_comm i_ion v_mid, add_comm (v_mid * i_ion) ((s.V_oc - v_mid) * i_ion),
          ← add_mul, sub_add_cancel]
    rw [h_dl_diff, h_load_vm, ← mul_add s.dt ((i_ion - i_load) * v_mid) _,
        sub_mul, ← add_assoc, sub_add_cancel, h_ion_vm]
  have h_err := m86_thevenin_kcl_error_identity h_C_pos h_Rion_pos h_Rload_pos h_dt_pos h_kcl
  have h_rho_sq_lt1 := m86_midpoint_contraction_sq_lt_one h_C_pos h_Rion_pos h_Rload_pos h_dt_pos
  have h_lyap : s.v0 ≠ V_ss → sq (s.v1 - V_ss) < sq (s.v0 - V_ss) := by
    intro h_ne
    have h_sq_e0_pos : (0 : F) < sq (s.v0 - V_ss) :=
      sq_pos_of_ne_zero (fun h0 => h_ne (sub_eq_zero_iff.mp h0))
    have h_sq_prod : sq (s.v1 - V_ss) = sq rho * sq (s.v0 - V_ss) := by
      change sq (s.v1 - V_ss) = sq rho * sq (s.v0 - V_ss)
      rw [h_err]
      unfold sq
      exact mul_mul_mul_comm rho (s.v0 - V_ss) rho (s.v0 - V_ss)
    rw [h_sq_prod]
    have h_lt := mul_lt_mul_of_pos_right h_rho_sq_lt1 h_sq_e0_pos
    rw [one_mul] at h_lt
    exact h_lt
  have h_mono : s.dt * (s.R_ionic + s.R_load) < (2 : F) * (s.C_dl * (s.R_ionic * s.R_load)) →
        s.v0 < V_ss → (s.v0 < s.v1 ∧ s.v1 < V_ss) := by
    intro h_dt_small h_v0_lt
    let tau2 := (2 : F) * (s.C_dl * (s.R_ionic * s.R_load))
    let gdt := s.dt * (s.R_ionic + s.R_load)
    have h_tau2_pos : (0 : F) < tau2 := OrderedField.mul_pos two_pos
        (OrderedField.mul_pos h_C_pos (OrderedField.mul_pos h_Rion_pos h_Rload_pos))
    have h_gdt_pos : (0 : F) < gdt := OrderedField.mul_pos h_dt_pos h_Rsum_pos
    have h_den_pos : (0 : F) < tau2 + gdt := add_pos h_tau2_pos h_gdt_pos
    have h_den_ne : tau2 + gdt ≠ 0 := ne_of_gt h_den_pos
    have h_rho_pos : (0 : F) < rho := div_pos (sub_pos_of_lt h_dt_small) h_den_pos
    have h_one_sub_rho : (1 : F) - rho = ((2 : F) * gdt) / (tau2 + gdt) := by
      unfold rho m86_dlMidpointContractionFactor
      change (1 : F) - (tau2 - gdt) / (tau2 + gdt) = ((2 : F) * gdt) / (tau2 + gdt)
      apply eq_of_mul_right_cancel h_den_ne
      rw [sub_mul, one_mul, div_mul_cancel _ h_den_ne, div_mul_cancel _ h_den_ne,
          sub_eq_add_neg (tau2 + gdt) (tau2 - gdt), sub_eq_add_neg tau2 gdt,
          neg_add, neg_neg, add_add_add_comm tau2 gdt (-tau2) gdt,
          add_neg_cancel, zero_add, ← m86_two_mul]
    have h_one_sub_rho_pos : (0 : F) < (1 : F) - rho := by
      rw [h_one_sub_rho]
      exact div_pos (OrderedField.mul_pos two_pos h_gdt_pos) h_den_pos
    have h_gap_pos : (0 : F) < V_ss - s.v0 := sub_pos_of_lt h_v0_lt
    have h_vss_sub_v1 : V_ss - s.v1 = rho * (V_ss - s.v0) := by
      rw [← neg_sub s.v1 V_ss, h_err, ← mul_neg, neg_sub]
    have h_v1_lt_vss : s.v1 < V_ss := by
      apply lt_of_sub_pos
      rw [h_vss_sub_v1]
      exact OrderedField.mul_pos h_rho_pos h_gap_pos
    have h_v1_sub_v0 : s.v1 - s.v0 = ((1 : F) - rho) * (V_ss - s.v0) := by
      calc s.v1 - s.v0
        _ = (V_ss - s.v0) - (V_ss - s.v1) := by
            rw [sub_eq_add_neg (V_ss - s.v0) (V_ss - s.v1), neg_sub,
                add_comm (V_ss - s.v0) (s.v1 - V_ss), sub_add_sub_cancel]
        _ = (1 : F) * (V_ss - s.v0) - rho * (V_ss - s.v0) := by rw [one_mul, h_vss_sub_v1]
        _ = ((1 : F) - rho) * (V_ss - s.v0) := (sub_mul 1 rho (V_ss - s.v0)).symm
    have h_v0_lt_v1 : s.v0 < s.v1 := by
      apply lt_of_sub_pos
      rw [h_v1_sub_v0]
      exact OrderedField.mul_pos h_one_sub_rho_pos h_gap_pos
    exact ⟨h_v0_lt_v1, h_v1_lt_vss⟩
  exact ⟨⟨h_vss_pos, h_vss_lt_voc⟩, h_energy, h_lyap, h_mono⟩

/-! ### Section 86.5: Critical Thermodynamic Integrity — Finite Sealed Sorption vs. Open-Air Vapor Turnover -/

/-- Non-negativity of `cumTrajectorySum d K` whenever every step increment satisfies `0 ≤ d k`. -/
private theorem m86_cumTrajectorySum_nonneg (d : Nat → F) (hd : ∀ k : Nat, (0 : F) ≤ d k) :
    ∀ (K : Nat), (0 : F) ≤ cumTrajectorySum d K
  | 0 => le_refl 0
  | k + 1 => add_nonneg (m86_cumTrajectorySum_nonneg d hd k) (hd k)

/-- Strict positivity of `cumTrajectorySum d (K + 1)` whenever `0 < d 0` and `∀ k, 0 ≤ d k`. -/
theorem m86_cumTrajectorySum_pos_of_initial_pos
    (d : Nat → F) (hd_nn : ∀ k : Nat, (0 : F) ≤ d k) (hd0 : (0 : F) < d 0) :
    ∀ (K : Nat), (0 : F) < cumTrajectorySum d (K + 1)
  | 0 => by show (0 : F) < (0 : F) + d 0; rw [zero_add]; exact hd0
  | k + 1 =>
    add_pos_of_pos_of_nonneg (m86_cumTrajectorySum_pos_of_initial_pos d hd_nn hd0 k) (hd_nn (k + 1))

/-- Open-air continuous vapor-turnover linear cumulative energy law:
    when open atmospheric adsorption/desorption continuously replenishes the nanopore moisture
    gradient (`P_vapor_replenish = P_chem`, so `E_chem (k + 1) = E_chem k`), stored free energy
    never depletes (`E_chem K = E_chem 0`) while harvested electrical work grows as `K * dt * P_elec`. -/
theorem m86_open_air_steady_vapor_turnover_linear_energy_growth
    (E_chem : Nat → F) (dt P_chem P_elec : F)
    (h_open_balance : ∀ k : Nat, E_chem (k + 1) - E_chem k = dt * (P_chem - P_chem)) :
    ∀ (K : Nat),
      E_chem K = E_chem 0 ∧
      cumTrajectorySum (fun _ => dt * P_elec) K = m86_ofNat K * (dt * P_elec) := by
  intro K
  induction K with
  | zero =>
    refine ⟨rfl, ?_⟩
    show (0 : F) = (0 : F) * (dt * P_elec)
    exact (zero_mul _).symm
  | succ k ih =>
    have h_step0 : E_chem (k + 1) - E_chem k = 0 := by
      rw [h_open_balance k, sub_self, mul_zero]
    have h_ek1 : E_chem (k + 1) = E_chem 0 := (sub_eq_zero_iff.mp h_step0).trans ih.1
    have h_sum1 :
        cumTrajectorySum (fun _ => dt * P_elec) (k + 1) = m86_ofNat (k + 1) * (dt * P_elec) := by
      show cumTrajectorySum (fun _ => dt * P_elec) k + dt * P_elec = (m86_ofNat k + 1) * (dt * P_elec)
      rw [ih.2, add_mul, one_mul]
    exact ⟨h_ek1, h_sum1⟩

/-- **Flagship Theorem 86.6 (`invented_m86_finite_sorption_saturation_finite_energy_no_perpetual_motion`)**:
    **Critical Thermodynamic Integrity Theorem**:
    If ambient moisture supply stops or a sealed film saturates toward uniform hydration
    (`E_chem 0 > 0` finite dry-film sorption Gibbs free-energy reservoir depleting via
    `E_chem (k + 1) - E_chem k = -(dt * P_chem k)` with `P_chem k = P_elec k + R_ionic * sq (I_load k)`
    and `0 ≤ E_chem K`), then across ALL `K` steps:
    1. Exact telescoping First-Law balance holds:
       `cumTrajectorySum W_elec K + cumTrajectorySum Q_joule K = E_chem 0 - E_chem K`,
    2. Total cumulative harvested electrical energy satisfies `cumTrajectorySum W_elec K ≤ E_chem 0`, and
    3. Whenever current flows (`I_load 0 ≠ 0`), cumulative electrical energy is **strictly bounded
       above** by initial sorption Gibbs free energy (`cumTrajectorySum W_elec (K' + 1) < E_chem 0`) —
       refuting "infinite perpetual free energy from static sealed air" while showing why open-air
       adsorption/desorption nanopore vapor turnover is essential for sustained continuous power! -/
theorem invented_m86_finite_sorption_saturation_finite_energy_no_perpetual_motion
    (E_chem P_chem P_elec I_load : Nat → F)
    {dt R_ionic : F} (K : Nat)
    (h_dt_pos : (0 : F) < dt)
    (h_Rion_pos : (0 : F) < R_ionic)
    (h_deplete : ∀ k : Nat, E_chem (k + 1) - E_chem k = -(dt * P_chem k))
    (h_first_law : ∀ k : Nat, P_chem k = P_elec k + R_ionic * sq (I_load k))
    (h_floor : (0 : F) ≤ E_chem K) : let W_elec : Nat → F := fun k => dt * P_elec k
    let Q_joule : Nat → F := fun k => dt * (R_ionic * sq (I_load k))
    (cumTrajectorySum W_elec K + cumTrajectorySum Q_joule K = E_chem 0 - E_chem K) ∧
    (cumTrajectorySum W_elec K ≤ E_chem 0) ∧
    (∀ K' : Nat, (0 : F) ≤ E_chem (K' + 1) → I_load 0 ≠ 0 →
      cumTrajectorySum W_elec (K' + 1) < E_chem 0) := by
  dsimp only
  let W_elec : Nat → F := fun k => dt * P_elec k
  let Q_joule : Nat → F := fun k => dt * (R_ionic * sq (I_load k))
  have h_step_cons : ∀ k : Nat, (E_chem (k + 1) - E_chem k) + (W_elec k + Q_joule k) = 0 := by
    intro k
    unfold W_elec Q_joule
    rw [h_deplete k, h_first_law k, mul_add, neg_add_cancel]
  have h_traj : ∀ N : Nat,
      cumTrajectorySum W_elec N + cumTrajectorySum Q_joule N = E_chem 0 - E_chem N := by
    intro N
    induction N with
    | zero => show (0 : F) + 0 = E_chem 0 - E_chem 0; rw [add_zero, sub_self]
    | succ n ih =>
      show (cumTrajectorySum W_elec n + W_elec n) + (cumTrajectorySum Q_joule n + Q_joule n) =
        E_chem 0 - E_chem (n + 1)
      have h_step_n : W_elec n + Q_joule n = E_chem n - E_chem (n + 1) := by
        rw [eq_neg_of_add_eq_zero (h_step_cons n), neg_sub]
      rw [add_add_add_comm, ih, h_step_n, sub_add_sub_cancel]
  have h_q_nn : ∀ k : Nat, (0 : F) ≤ Q_joule k := fun k =>
    mul_nonneg (le_of_lt h_dt_pos) (mul_nonneg (le_of_lt h_Rion_pos) (sq_nonneg (I_load k)))
  have h_diff_id : ∀ N : Nat,
      E_chem 0 - cumTrajectorySum W_elec N = cumTrajectorySum Q_joule N + E_chem N := by
    intro N
    apply add_right_cancel (c := cumTrajectorySum W_elec N)
    rw [sub_add_cancel, add_comm (cumTrajectorySum Q_joule N) (E_chem N),
        add_assoc (E_chem N) _ _, add_comm (cumTrajectorySum Q_joule N) _,
        h_traj N, add_comm (E_chem N) _, sub_add_cancel]
  have h_bound : cumTrajectorySum W_elec K ≤ E_chem 0 := by
    apply hyst_sub_nonneg_iff.mp
    rw [h_diff_id K]
    exact add_nonneg (m86_cumTrajectorySum_nonneg Q_joule h_q_nn K) h_floor
  have h_strict : ∀ K' : Nat, (0 : F) ≤ E_chem (K' + 1) → I_load 0 ≠ 0 →
      cumTrajectorySum W_elec (K' + 1) < E_chem 0 := by
    intro K' h_fl_k h_i0_ne
    apply lt_of_sub_pos
    rw [h_diff_id (K' + 1)]
    have h_q0_pos : (0 : F) < Q_joule 0 :=
      OrderedField.mul_pos h_dt_pos (OrderedField.mul_pos h_Rion_pos (sq_pos_of_ne_zero h_i0_ne))
    exact add_pos_of_pos_of_nonneg
      (m86_cumTrajectorySum_pos_of_initial_pos Q_joule h_q_nn h_q0_pos K') h_fl_k
  exact ⟨h_traj K, h_bound, h_strict⟩

/-! ### Section 86.6: Cyclic Humidity-Breathing (`RH_high ↔ RH_low`) Full-Wave Rectifier Ratchet -/

/-- Two-phase cyclic humidity-breathing (`RH_high ↔ RH_low`) sorption/desorption cycle parameters. -/
structure m86_CyclicHumidityRectifierCycle (F : Type u) where
  dmu_sorp   : F
  dmu_desorp : F
  q_H        : F
  R_ionic    : F
  V_bat      : F
  dt_sorp    : F
  dt_desorp  : F

/-- Full-wave bridge-rectified DC battery charging current `(|dmu / q_H| - V_bat) / R_ionic`. -/
def m86_rectifiedChargingCurrent [DecidableRel (fun a b : F => a < b)]
    (dmu q_H V_bat R_ionic : F) : F :=
  (absF (m86_nernstOpenCircuitEmf dmu q_H) - V_bat) / R_ionic

/-- DC battery energy harvested during a humidity half-cycle of duration `dt`. -/
def m86_rectifiedBatteryEnergyStep [DecidableRel (fun a b : F => a < b)]
    (dt dmu q_H V_bat R_ionic : F) : F :=
  dt * (V_bat * m86_rectifiedChargingCurrent dmu q_H V_bat R_ionic)

/-- **Flagship Theorem 86.7 (`invented_m86_cyclic_humidity_breathing_self_recharge_ratchet`)**:
    Under diurnal or breath-driven relative-humidity swings (`RH_high ↔ RH_low`, reversing `dmu_H`
    between `dmu_sorp > 0` and `dmu_desorp < 0`), an unrectified desorption stroke would discharge
    the DC battery (`I_unrect_desorp < 0`), whereas a full-wave rectifier / charge-pump harvests
    **strictly positive DC battery energy on EVERY sorption AND desorption half-cycle**! -/
theorem invented_m86_cyclic_humidity_breathing_self_recharge_ratchet
    [DecidableRel (fun a b : F => a < b)]
    (cyc : m86_CyclicHumidityRectifierCycle F)
    (h_qH_pos : (0 : F) < cyc.q_H)
    (h_Rion_pos : (0 : F) < cyc.R_ionic)
    (h_Vbat_pos : (0 : F) < cyc.V_bat)
    (h_dt_s_pos : (0 : F) < cyc.dt_sorp)
    (h_dt_d_pos : (0 : F) < cyc.dt_desorp)
    (h_sorp_exceeds : cyc.V_bat < cyc.dmu_sorp / cyc.q_H)
    (h_desorp_neg : cyc.dmu_desorp < 0)
    (h_desorp_exceeds : cyc.V_bat < -(cyc.dmu_desorp / cyc.q_H)) :
    let E_sorp := m86_rectifiedBatteryEnergyStep
      cyc.dt_sorp cyc.dmu_sorp cyc.q_H cyc.V_bat cyc.R_ionic
    let E_desorp := m86_rectifiedBatteryEnergyStep
      cyc.dt_desorp cyc.dmu_desorp cyc.q_H cyc.V_bat cyc.R_ionic
    let I_unrect_desorp := ((cyc.dmu_desorp / cyc.q_H) - cyc.V_bat) / cyc.R_ionic
    I_unrect_desorp < 0 ∧
    (0 : F) < E_sorp ∧
    (0 : F) < E_desorp ∧
    E_sorp < E_sorp + E_desorp ∧
    E_desorp < E_sorp + E_desorp := by
  dsimp only
  let vd := cyc.dmu_desorp / cyc.q_H
  have h_vdes_neg : vd < 0 := by
    have h_pos_neg : (0 : F) < (-cyc.dmu_desorp) / cyc.q_H :=
      div_pos (neg_pos_of_neg h_desorp_neg) h_qH_pos
    have h_neg_div : (-cyc.dmu_desorp) / cyc.q_H = -vd := by
      unfold vd
      rw [div_eq_mul_inv (-cyc.dmu_desorp) cyc.q_H, div_eq_mul_inv cyc.dmu_desorp cyc.q_H, neg_mul]
    rw [h_neg_div] at h_pos_neg
    have h1 := OrderedField.add_lt_add_left h_pos_neg vd
    rw [add_zero, add_neg_cancel] at h1
    exact h1
  have h_unrect_neg : (vd - cyc.V_bat) / cyc.R_ionic < 0 := by
    have h_q_pos : (0 : F) < (cyc.V_bat - vd) / cyc.R_ionic :=
      div_pos (sub_pos_of_lt (OrderedField.lt_trans h_vdes_neg h_Vbat_pos)) h_Rion_pos
    have h_neg_eq : (cyc.V_bat - vd) / cyc.R_ionic = -((vd - cyc.V_bat) / cyc.R_ionic) := by
      rw [← neg_sub vd cyc.V_bat, div_eq_mul_inv (-(vd - cyc.V_bat)) cyc.R_ionic,
          div_eq_mul_inv (vd - cyc.V_bat) cyc.R_ionic, neg_mul]
    rw [h_neg_eq] at h_q_pos
    have h1 := OrderedField.add_lt_add_left h_q_pos ((vd - cyc.V_bat) / cyc.R_ionic)
    rw [add_zero, add_neg_cancel] at h1
    exact h1
  have h_isorp_pos :
      (0 : F) < m86_rectifiedChargingCurrent cyc.dmu_sorp cyc.q_H cyc.V_bat cyc.R_ionic := by
    unfold m86_rectifiedChargingCurrent m86_nernstOpenCircuitEmf
    rw [absF_of_nonneg (le_of_lt (OrderedField.lt_trans h_Vbat_pos h_sorp_exceeds))]
    exact div_pos (sub_pos_of_lt h_sorp_exceeds) h_Rion_pos
  have h_esorp_pos : (0 : F) < m86_rectifiedBatteryEnergyStep
        cyc.dt_sorp cyc.dmu_sorp cyc.q_H cyc.V_bat cyc.R_ionic :=
    OrderedField.mul_pos h_dt_s_pos (OrderedField.mul_pos h_Vbat_pos h_isorp_pos)
  have h_idesorp_pos :
      (0 : F) < m86_rectifiedChargingCurrent cyc.dmu_desorp cyc.q_H cyc.V_bat cyc.R_ionic := by
    unfold m86_rectifiedChargingCurrent m86_nernstOpenCircuitEmf
    rw [absF_of_nonpos (le_of_lt h_vdes_neg)]
    exact div_pos (sub_pos_of_lt h_desorp_exceeds) h_Rion_pos
  have h_edesorp_pos : (0 : F) < m86_rectifiedBatteryEnergyStep
        cyc.dt_desorp cyc.dmu_desorp cyc.q_H cyc.V_bat cyc.R_ionic :=
    OrderedField.mul_pos h_dt_d_pos (OrderedField.mul_pos h_Vbat_pos h_idesorp_pos)
  have h_lt_sum1 :
      m86_rectifiedBatteryEnergyStep cyc.dt_sorp cyc.dmu_sorp cyc.q_H cyc.V_bat cyc.R_ionic <
      m86_rectifiedBatteryEnergyStep cyc.dt_sorp cyc.dmu_sorp cyc.q_H cyc.V_bat cyc.R_ionic +
      m86_rectifiedBatteryEnergyStep cyc.dt_desorp cyc.dmu_desorp cyc.q_H cyc.V_bat cyc.R_ionic := by
    have h1 := OrderedField.add_lt_add_left h_edesorp_pos
      (m86_rectifiedBatteryEnergyStep cyc.dt_sorp cyc.dmu_sorp cyc.q_H cyc.V_bat cyc.R_ionic)
    rw [add_zero] at h1
    exact h1
  have h_lt_sum2 :
      m86_rectifiedBatteryEnergyStep cyc.dt_desorp cyc.dmu_desorp cyc.q_H cyc.V_bat cyc.R_ionic <
      m86_rectifiedBatteryEnergyStep cyc.dt_sorp cyc.dmu_sorp cyc.q_H cyc.V_bat cyc.R_ionic +
      m86_rectifiedBatteryEnergyStep cyc.dt_desorp cyc.dmu_desorp cyc.q_H cyc.V_bat cyc.R_ionic := by
    have h1 := OrderedField.add_lt_add_left h_esorp_pos
      (m86_rectifiedBatteryEnergyStep cyc.dt_desorp cyc.dmu_desorp cyc.q_H cyc.V_bat cyc.R_ionic)
    rw [add_zero, add_comm] at h1
    exact h1
  exact ⟨h_unrect_neg, h_esorp_pos, h_edesorp_pos, h_lt_sum1, h_lt_sum2⟩

/-! ### Section 86.7: Bilayer Opposite-Charge Cation/Anion (`+H^+` / `-OH^-`) Tandem Voltage Doubling -/

/-- Series tandem open-circuit EMF of a complementary cation/anion bilayer: `V_cation + V_anion`. -/
def m86_tandemEmf (V_cation V_anion : F) : F := V_cation + V_anion
/-- Sign-inversion Nernst lemma: an anion-donating layer (`q_an = -q_H < 0`) with inverted gradient
    (`dmu_an = -dmu_OH < 0`) generates positive Nernst EMF `(-dmu_OH) / (-q_H) = dmu_OH / q_H > 0`. -/
theorem m86_anion_negative_charge_inverted_gradient_constructive_emf
    {dmu_OH q_H : F} (h_dmu_pos : (0 : F) < dmu_OH) (h_qH_pos : (0 : F) < q_H) :
    m86_nernstOpenCircuitEmf (-dmu_OH) (-q_H) = m86_nernstOpenCircuitEmf dmu_OH q_H ∧
    (0 : F) < m86_nernstOpenCircuitEmf (-dmu_OH) (-q_H) := by
  unfold m86_nernstOpenCircuitEmf
  have h_qH_ne : q_H ≠ 0 := ne_of_gt h_qH_pos
  have h_nqH_ne : -q_H ≠ 0 := fun hz => h_qH_ne (eq_zero_of_neg_eq_zero hz)
  have h_eq : (-dmu_OH) / (-q_H) = dmu_OH / q_H := by
    apply eq_of_mul_right_cancel h_nqH_ne
    rw [div_mul_cancel _ h_nqH_ne, mul_neg, div_mul_cancel _ h_qH_ne]
  rw [h_eq]
  exact ⟨rfl, div_pos h_dmu_pos h_qH_pos⟩
/-- Companion series-resistance comparison: doubling both EMF (`2 V_0`) and series resistance (`2 R_0`)
    doubles matched power (`sq (2 V_0) / (4 (2 R_0)) = 2 * (sq V_0 / (4 R_0))`). -/
theorem m86_tandem_series_resistance_doubling_power_doubling
    (V_0 : F) {R_0 : F} (h_R0_ne : R_0 ≠ 0) :
    sq ((2 : F) * V_0) / ((4 : F) * ((2 : F) * R_0)) =
      (2 : F) * (sq V_0 / ((4 : F) * R_0)) := by
  have h_4R_ne : (4 : F) * R_0 ≠ 0 := mul_ne_zero four_ne_zero h_R0_ne
  have h_8R_ne : (4 : F) * ((2 : F) * R_0) ≠ 0 :=
    mul_ne_zero four_ne_zero (mul_ne_zero two_ne_zero h_R0_ne)
  apply eq_of_mul_right_cancel h_8R_ne
  rw [div_mul_cancel _ h_8R_ne]
  have h_22 : (2 : F) * 2 = 4 := by rw [m86_two_mul]; rfl
  have h_lhs : sq ((2 : F) * V_0) = (4 : F) * sq V_0 := by
    unfold sq
    rw [mul_mul_mul_comm 2 V_0 2 V_0, h_22]
  have h_rhs : ((2 : F) * (sq V_0 / ((4 : F) * R_0))) * ((4 : F) * ((2 : F) * R_0)) =
      (4 : F) * sq V_0 := by
    have h_8_reord : (4 : F) * ((2 : F) * R_0) = ((4 : F) * R_0) * 2 := by
      rw [← mul_assoc 4 2 R_0, mul_comm (4 : F) 2, mul_assoc 2 4 R_0, mul_comm (2 : F) _]
    rw [h_8_reord, mul_assoc (2 : F) _ (((4 : F) * R_0) * 2),
        ← mul_assoc (sq V_0 / ((4 : F) * R_0)) ((4 : F) * R_0) 2,
        div_mul_cancel _ h_4R_ne, ← mul_assoc 2 (sq V_0) 2,
        mul_comm (2 * sq V_0) 2, ← mul_assoc 2 2 (sq V_0), h_22]
  rw [h_lhs, h_rhs]

/-- **Flagship Theorem 86.8 (`invented_m86_bilayer_opposite_charge_cation_anion_tandem_voltage_doubling`)**:
    Pairing a proton-donating (`+H^+` mobile) top layer with an inverted-gradient hydroxide/anion-donating
    (`-OH^-` mobile) bottom layer adds their Nernst EMFs constructively (`V_tandem = V_cation + V_anion > V_cation`),
    doubles open-circuit voltage (`2 * V_0`), and **quadruples (`4×`) matched peak power at equal
    total internal resistance `R_0`**: `P_max(tandem, R_0) = 4 * P_max(single, R_0)`! -/
theorem invented_m86_bilayer_opposite_charge_cation_anion_tandem_voltage_doubling
    {V_cation V_anion V_0 R_0 : F}
    (h_Vcat_pos : (0 : F) < V_cation)
    (h_Van_pos : (0 : F) < V_anion)
    (h_R0_pos : (0 : F) < R_0) : let V_tandem := m86_tandemEmf V_cation V_anion
    (V_tandem = V_cation + V_anion ∧ V_cation < V_tandem ∧ V_anion < V_tandem) ∧
    (m86_tandemEmf V_0 V_0 = (2 : F) * V_0) ∧
    (m86_externalLoadPower (m86_tandemEmf V_0 V_0) R_0 R_0 =
      (4 : F) * m86_externalLoadPower V_0 R_0 R_0) := by
  dsimp only
  have h_gt_cat : V_cation < m86_tandemEmf V_cation V_anion := by
    unfold m86_tandemEmf
    have h1 := OrderedField.add_lt_add_left h_Van_pos V_cation
    rw [add_zero] at h1
    exact h1
  have h_gt_an : V_anion < m86_tandemEmf V_cation V_anion := by
    unfold m86_tandemEmf
    have h1 := OrderedField.add_lt_add_left h_Vcat_pos V_anion
    rw [add_zero, add_comm V_anion V_cation] at h1
    exact h1
  have h_double : m86_tandemEmf V_0 V_0 = (2 : F) * V_0 := (m86_two_mul V_0).symm
  have h_4R_ne : (4 : F) * R_0 ≠ 0 := mul_ne_zero four_ne_zero (ne_of_gt h_R0_pos)
  have h_p_single := (invented_m86_hygroelectric_matched_impedance_peak_power
      (V_oc := V_0) h_R0_pos (le_of_lt h_R0_pos)).1
  have h_p_tandem := (invented_m86_hygroelectric_matched_impedance_peak_power
      (V_oc := m86_tandemEmf V_0 V_0) h_R0_pos (le_of_lt h_R0_pos)).1
  have h_quad : m86_externalLoadPower (m86_tandemEmf V_0 V_0) R_0 R_0 =
      (4 : F) * m86_externalLoadPower V_0 R_0 R_0 := by
    rw [h_p_tandem, h_p_single, h_double]
    apply eq_of_mul_right_cancel h_4R_ne
    rw [div_mul_cancel _ h_4R_ne,
        mul_assoc (4 : F) (sq V_0 / ((4 : F) * R_0)) ((4 : F) * R_0),
        div_mul_cancel _ h_4R_ne]
    unfold sq
    have h_22 : (2 : F) * 2 = 4 := by rw [m86_two_mul]; rfl
    rw [mul_mul_mul_comm 2 V_0 2 V_0, h_22]
  exact ⟨⟨rfl, h_gt_cat, h_gt_an⟩, h_double, h_quad⟩

/-! ### Section 86.8: Isothermal Clausius Second-Law Universe Entropy Positivity -/

/-- Step irreversible universe entropy production `(dt * R_ionic * sq I_load) / T_amb` at `T_amb > 0`. -/
def m86_hygroelectricEntropyProd (dt R_ionic I_load T_amb : F) : F :=
  (dt * R_ionic * sq I_load) / T_amb

/-- **Flagship Theorem 86.9 (`invented_m86_hygroelectric_clausius_second_law_entropy_positivity`)**:
    Isothermal (`T_amb > 0`, `ΔT = 0`) hygroelectric generation obeys strict Clausius Second-Law
    entropy production `ΔS_univ = (dt * R_ionic * sq I_load) / T_amb ≥ 0`, with `ΔS_univ > 0`
    whenever `I_load ≠ 0`, `ΔS_univ = 0 ↔ I_load = 0`, and exact Gibbs free-energy dissipation match
    `(dt * P_chem - dt * (R_load * sq I_load)) / T_amb = ΔS_univ`! -/
theorem invented_m86_hygroelectric_clausius_second_law_entropy_positivity
    {dt R_ionic R_load P_chem I_load T_amb : F}
    (h_dt_pos : (0 : F) < dt)
    (h_Rion_pos : (0 : F) < R_ionic)
    (h_Tamb_pos : (0 : F) < T_amb)
    (h_first_law : P_chem = R_load * sq I_load + R_ionic * sq I_load) :
    let dS_univ := m86_hygroelectricEntropyProd dt R_ionic I_load T_amb
    dS_univ = (dt * R_ionic * sq I_load) / T_amb ∧
    (0 : F) ≤ dS_univ ∧
    (I_load ≠ 0 → (0 : F) < dS_univ) ∧
    (dS_univ = 0 ↔ I_load = 0) ∧
    ((dt * P_chem - dt * (R_load * sq I_load)) / T_amb = dS_univ) := by
  dsimp only
  have h_dtR_pos : (0 : F) < dt * R_ionic := OrderedField.mul_pos h_dt_pos h_Rion_pos
  have h_nn : (0 : F) ≤ m86_hygroelectricEntropyProd dt R_ionic I_load T_amb :=
    m86_div_nonneg (mul_nonneg (le_of_lt h_dtR_pos) (sq_nonneg I_load)) h_Tamb_pos
  have h_pos_if_ne :
      I_load ≠ 0 → (0 : F) < m86_hygroelectricEntropyProd dt R_ionic I_load T_amb :=
    fun h_ne => div_pos (OrderedField.mul_pos h_dtR_pos (sq_pos_of_ne_zero h_ne)) h_Tamb_pos
  have h_zero_iff : m86_hygroelectricEntropyProd dt R_ionic I_load T_amb = 0 ↔ I_load = 0 := by
    constructor
    · intro h_z
      cases OrderedField.lt_trichotomy I_load 0 with
      | inl h_lt =>
        have hp := h_pos_if_ne (fun h0 => OrderedField.lt_irrefl 0 (h0 ▸ h_lt))
        rw [h_z] at hp
        exact False.elim (OrderedField.lt_irrefl 0 hp)
      | inr hrest =>
        cases hrest with
        | inl heq => exact heq
        | inr h_gt =>
          have hp := h_pos_if_ne (ne_of_gt h_gt)
          rw [h_z] at hp
          exact False.elim (OrderedField.lt_irrefl 0 hp)
    · intro h0
      unfold m86_hygroelectricEntropyProd sq
      rw [h0, mul_zero, mul_zero, div_eq_mul_inv, zero_mul]
  have h_gibbs_match : (dt * P_chem - dt * (R_load * sq I_load)) / T_amb =
      m86_hygroelectricEntropyProd dt R_ionic I_load T_amb := by
    unfold m86_hygroelectricEntropyProd
    rw [h_first_law, mul_add, add_comm (dt * (R_load * sq I_load)) _,
        add_sub_cancel, ← mul_assoc dt R_ionic (sq I_load)]
  exact ⟨rfl, h_nn, h_pos_if_ne, h_zero_iff, h_gibbs_match⟩

/-! ### Section 86.9: Parasitic Electronic Shunt Conductivity & Internal Crossover Loss -/

/-- Mixed ionic-electronic conductor (`MIEC`) hygroelectric film (`G_ionic`, `G_elec_leak`, `V_oc`). -/
structure m86_MixedIonicElectronicFilm (F : Type u) where
  G_ionic     : F
  G_elec_leak : F
  V_oc        : F

/-- Wagner ionic transference number `t_ion = G_ionic / (G_ionic + G_elec_leak)`. -/
def m86_ionicTransferenceNumber (G_ionic G_elec_leak : F) : F := G_ionic / (G_ionic + G_elec_leak)
/-- Effective reduced open-circuit terminal voltage `V_oc_eff = t_ion * V_oc`. -/
def m86_effectiveLeakyOpenCircuitEmf (G_ionic G_elec_leak V_oc : F) : F :=
  m86_ionicTransferenceNumber G_ionic G_elec_leak * V_oc

/-- Parasitic internal crossover power dissipated at external open circuit (`I_ext = 0`). -/
def m86_openCircuitCrossoverPower (G_ionic G_elec_leak V_oc : F) : F :=
  ((G_ionic * G_elec_leak) / (G_ionic + G_elec_leak)) * sq V_oc

/-- **Flagship Theorem 86.10 (`invented_m86_leakage_electronic_shunt_crossover_efficiency_degradation`)**:
    Parasitic electronic film conductivity `G_elec_leak > 0` shunting the ionic EMF reduces
    open-circuit voltage to `V_oc_eff = (G_ionic / (G_ionic + G_elec_leak)) * V_oc` (`0 < t_ion < 1`,
    `0 < V_oc_eff < V_oc`) and causes strictly positive open-circuit internal crossover loss
    `G_ionic * sq (V_oc - V_oc_eff) + G_elec_leak * sq V_oc_eff = ((G_ionic * G_elec_leak) / (G_ionic + G_elec_leak)) * sq V_oc > 0`! -/
theorem invented_m86_leakage_electronic_shunt_crossover_efficiency_degradation
    (m : m86_MixedIonicElectronicFilm F)
    (h_Gion_pos : (0 : F) < m.G_ionic)
    (h_Gelec_pos : (0 : F) < m.G_elec_leak)
    (h_Voc_pos : (0 : F) < m.V_oc) :
    let t_ion := m86_ionicTransferenceNumber m.G_ionic m.G_elec_leak
    let V_oc_eff := m86_effectiveLeakyOpenCircuitEmf m.G_ionic m.G_elec_leak m.V_oc
    let P_cross := m86_openCircuitCrossoverPower m.G_ionic m.G_elec_leak m.V_oc
    (∀ V_term : F,
      m.G_ionic * (m.V_oc - V_term) - m.G_elec_leak * V_term = 0 ↔ V_term = V_oc_eff) ∧
    ((0 : F) < t_ion ∧ t_ion < 1) ∧
    ((0 : F) < V_oc_eff ∧ V_oc_eff < m.V_oc) ∧
    (m.G_ionic * sq (m.V_oc - V_oc_eff) + m.G_elec_leak * sq V_oc_eff = P_cross) ∧
    ((0 : F) < P_cross) := by
  dsimp only
  let Gsum := m.G_ionic + m.G_elec_leak
  let t_ion := m86_ionicTransferenceNumber m.G_ionic m.G_elec_leak
  let V_oc_eff := m86_effectiveLeakyOpenCircuitEmf m.G_ionic m.G_elec_leak m.V_oc
  have h_Gsum_pos : (0 : F) < Gsum := add_pos h_Gion_pos h_Gelec_pos
  have h_Gsum_ne : Gsum ≠ 0 := ne_of_gt h_Gsum_pos
  have h_kcl_form : ∀ V_term : F,
      m.G_ionic * (m.V_oc - V_term) - m.G_elec_leak * V_term =
      m.G_ionic * m.V_oc - Gsum * V_term := by
    intro V_term
    unfold Gsum
    rw [mul_sub, sub_eq_add_neg (m.G_ionic * m.V_oc - m.G_ionic * V_term) _,
        sub_eq_add_neg (m.G_ionic * m.V_oc) _, add_assoc, ← neg_add, ← add_mul, ← sub_eq_add_neg]
  have h_veff_mul : Gsum * V_oc_eff = m.G_ionic * m.V_oc := by
    unfold V_oc_eff m86_effectiveLeakyOpenCircuitEmf m86_ionicTransferenceNumber
    rw [← mul_assoc Gsum (m.G_ionic / Gsum) m.V_oc, mul_div_cancel_left m.G_ionic h_Gsum_ne]
  have h_oc_iff : ∀ V_term : F,
      m.G_ionic * (m.V_oc - V_term) - m.G_elec_leak * V_term = 0 ↔ V_term = V_oc_eff := by
    intro V_term
    rw [h_kcl_form V_term]
    refine Iff.trans sub_eq_zero_iff ⟨?_, ?_⟩
    · intro h_eq
      apply eq_of_mul_right_cancel h_Gsum_ne
      rw [mul_comm V_term Gsum, ← h_eq, ← h_veff_mul, mul_comm Gsum V_oc_eff]
    · intro h_vt
      rw [h_vt, h_veff_mul]
  have h_tion_pos : (0 : F) < t_ion := div_pos h_Gion_pos h_Gsum_pos
  have h_one_sub_tion : (1 : F) - t_ion = m.G_elec_leak / Gsum := by
    unfold t_ion m86_ionicTransferenceNumber
    apply eq_of_mul_right_cancel h_Gsum_ne
    rw [sub_mul, one_mul, div_mul_cancel _ h_Gsum_ne, div_mul_cancel _ h_Gsum_ne]
    unfold Gsum
    rw [add_comm m.G_ionic m.G_elec_leak, add_sub_cancel]
  have h_tion_lt1 : t_ion < 1 := by
    apply lt_of_sub_pos
    rw [h_one_sub_tion]
    exact div_pos h_Gelec_pos h_Gsum_pos
  have h_veff_pos : (0 : F) < V_oc_eff := OrderedField.mul_pos h_tion_pos h_Voc_pos
  have h_veff_lt_voc : V_oc_eff < m.V_oc := by
    unfold V_oc_eff m86_effectiveLeakyOpenCircuitEmf
    have h_lt := mul_lt_mul_of_pos_right h_tion_lt1 h_Voc_pos
    rw [one_mul] at h_lt
    exact h_lt
  have h_drop : m.V_oc - V_oc_eff = (m.G_elec_leak / Gsum) * m.V_oc := by
    calc m.V_oc - V_oc_eff
      _ = (1 : F) * m.V_oc - t_ion * m.V_oc := by rw [one_mul]; rfl
      _ = ((1 : F) - t_ion) * m.V_oc := (sub_mul 1 t_ion m.V_oc).symm
      _ = (m.G_elec_leak / Gsum) * m.V_oc := by rw [h_one_sub_tion]
  have h_sqG_ne : sq Gsum ≠ 0 := mul_ne_zero h_Gsum_ne h_Gsum_ne
  have h_cross_eq : m.G_ionic * sq (m.V_oc - V_oc_eff) + m.G_elec_leak * sq V_oc_eff =
      m86_openCircuitCrossoverPower m.G_ionic m.G_elec_leak m.V_oc := by
    rw [h_drop]
    unfold V_oc_eff m86_effectiveLeakyOpenCircuitEmf m86_ionicTransferenceNumber
      m86_openCircuitCrossoverPower
    have h_sq_prod : ∀ a : F, sq (a * m.V_oc) = sq a * sq m.V_oc := fun a =>
      mul_mul_mul_comm a m.V_oc a m.V_oc
    rw [h_sq_prod (m.G_elec_leak / Gsum), h_sq_prod (m.G_ionic / Gsum),
        m86_sq_div h_Gsum_ne, m86_sq_div h_Gsum_ne,
        ← mul_assoc m.G_ionic _ (sq m.V_oc), ← mul_assoc m.G_elec_leak _ (sq m.V_oc), ← add_mul]
    have h_coeff :
        m.G_ionic * (sq m.G_elec_leak / sq Gsum) + m.G_elec_leak * (sq m.G_ionic / sq Gsum) =
        (m.G_ionic * m.G_elec_leak) / Gsum := by
      apply eq_of_mul_right_cancel h_sqG_ne
      rw [add_mul,
          mul_assoc m.G_ionic _ (sq Gsum), div_mul_cancel _ h_sqG_ne,
          mul_assoc m.G_elec_leak _ (sq Gsum), div_mul_cancel _ h_sqG_ne]
      unfold sq
      rw [← mul_assoc ((m.G_ionic * m.G_elec_leak) / Gsum) Gsum Gsum, div_mul_cancel _ h_Gsum_ne]
      unfold Gsum
      rw [mul_add (m.G_ionic * m.G_elec_leak) m.G_ionic m.G_elec_leak,
          add_comm (m.G_ionic * (m.G_elec_leak * m.G_elec_leak)) _,
          mul_assoc m.G_ionic m.G_elec_leak m.G_elec_leak,
          mul_comm m.G_ionic m.G_elec_leak,
          mul_assoc m.G_elec_leak m.G_ionic m.G_ionic]
    rw [h_coeff]
  have h_cross_pos :
      (0 : F) < m86_openCircuitCrossoverPower m.G_ionic m.G_elec_leak m.V_oc := by
    unfold m86_openCircuitCrossoverPower
    exact OrderedField.mul_pos
      (div_pos (OrderedField.mul_pos h_Gion_pos h_Gelec_pos) h_Gsum_pos)
      (sq_pos_of_ne_zero (ne_of_gt h_Voc_pos))
  exact ⟨h_oc_iff, ⟨h_tion_pos, h_tion_lt1⟩, ⟨h_veff_pos, h_veff_lt_voc⟩, h_cross_eq, h_cross_pos⟩

/-! ### Section 86.10: 3D-Stacked `N_s × N_p` Thin-Film `Air-Gen` High-Voltage Bus Synthesis -/

/-- Open-circuit DC bus voltage `∑_{i < N_s} V_film` across `N_s` series `Air-Gen` films. -/
def m86_bankBusVoltage (N_s : Nat) (V_film : F) : F := finSum N_s (fun _ => V_film)
/-- Equivalent internal resistance `(N_s * R_cell) / N_p` of an `N_s × N_p` series-parallel bank. -/
def m86_bankInternalResistance (N_s N_p : Nat) (R_cell : F) : F :=
  (m86_ofNat N_s * R_cell) / m86_ofNat N_p

/-- Exact finite-sum constant scaling lemma: `finSum n (fun _ => c) = m86_ofNat n * c`. -/
theorem m86_finSum_const : ∀ (n : Nat) (c : F), finSum n (fun _ => c) = m86_ofNat n * c
  | 0, c => (zero_mul c).symm
  | n + 1, c => by
    show finSum n (fun _ => c) + c = (m86_ofNat n + 1) * c
    rw [m86_finSum_const n c, add_mul, one_mul]

/-- **Flagship Theorem 86.11 (`invented_m86_3d_stacked_meg_bank_high_voltage_bus_synthesis`)**:
    Series-parallel `(N_s + 1) × (N_p + 1)` thin-film `Air-Gen` stacking scales sub-volt single
    films (`V_film > 0`, e.g. `1 / 2 V`) up to `V_bus = (N_s + 1) * V_film` (synthesizing ANY
    industrial integer DC bus voltage `V_target` via `N_s_total = 2 * V_target` half-volt films)
    while multiplying matched peak power linearly by `(N_s + 1) * (N_p + 1)`! -/
theorem invented_m86_3d_stacked_meg_bank_high_voltage_bus_synthesis
    (N_s N_p V_target : Nat) {V_film R_cell : F}
    (h_Vfilm_pos : (0 : F) < V_film)
    (h_Rcell_pos : (0 : F) < R_cell) : let Ns_F := m86_ofNat (N_s + 1)
    let Np_F := m86_ofNat (N_p + 1)
    let V_bus := m86_bankBusVoltage (N_s + 1) V_film
    let R_bank := m86_bankInternalResistance (N_s + 1) (N_p + 1) R_cell
    (V_bus = Ns_F * V_film ∧ (0 : F) < V_bus) ∧
    ((0 : F) < R_bank) ∧
    (m86_externalLoadPower V_bus R_bank R_bank =
      (Ns_F * Np_F) * (sq V_film / ((4 : F) * R_cell))) ∧
    (m86_bankBusVoltage (2 * V_target) ((1 : F) / 2) = m86_ofNat V_target) := by
  dsimp only
  let Ns_F : F := m86_ofNat (N_s + 1)
  let Np_F : F := m86_ofNat (N_p + 1)
  have h_Ns_pos : (0 : F) < Ns_F := m86_ofNat_succ_pos N_s
  have h_Np_pos : (0 : F) < Np_F := m86_ofNat_succ_pos N_p
  have h_Np_ne : Np_F ≠ 0 := ne_of_gt h_Np_pos
  have h_4Rcell_ne : (4 : F) * R_cell ≠ 0 := mul_ne_zero four_ne_zero (ne_of_gt h_Rcell_pos)
  have h_vbus_eq : m86_bankBusVoltage (N_s + 1) V_film = Ns_F * V_film :=
    m86_finSum_const (N_s + 1) V_film
  have h_vbus_pos : (0 : F) < m86_bankBusVoltage (N_s + 1) V_film := by
    rw [h_vbus_eq]; exact OrderedField.mul_pos h_Ns_pos h_Vfilm_pos
  have h_rbank_pos : (0 : F) < m86_bankInternalResistance (N_s + 1) (N_p + 1) R_cell :=
    div_pos (OrderedField.mul_pos h_Ns_pos h_Rcell_pos) h_Np_pos
  have h_pbank_match := (invented_m86_hygroelectric_matched_impedance_peak_power
      (V_oc := m86_bankBusVoltage (N_s + 1) V_film) h_rbank_pos (le_of_lt h_rbank_pos)).1
  have h_4Rbank_ne : (4 : F) * m86_bankInternalResistance (N_s + 1) (N_p + 1) R_cell ≠ 0 :=
    mul_ne_zero four_ne_zero (ne_of_gt h_rbank_pos)
  have h_power_scale : m86_externalLoadPower
        (m86_bankBusVoltage (N_s + 1) V_film)
        (m86_bankInternalResistance (N_s + 1) (N_p + 1) R_cell)
        (m86_bankInternalResistance (N_s + 1) (N_p + 1) R_cell) =
      (Ns_F * Np_F) * (sq V_film / ((4 : F) * R_cell)) := by
    rw [h_pbank_match, h_vbus_eq]
    apply eq_of_mul_right_cancel h_4Rbank_ne
    rw [div_mul_cancel _ h_4Rbank_ne]
    unfold m86_bankInternalResistance
    change sq (Ns_F * V_film) =
      ((Ns_F * Np_F) * (sq V_film / ((4 : F) * R_cell))) * ((4 : F) * ((Ns_F * R_cell) / Np_F))
    have h_den_simp :
        (4 : F) * ((Ns_F * R_cell) / Np_F) = (((4 : F) * R_cell) * Ns_F) / Np_F := by
      apply eq_of_mul_right_cancel h_Np_ne
      rw [mul_assoc (4 : F) _ Np_F, div_mul_cancel _ h_Np_ne, div_mul_cancel _ h_Np_ne,
          mul_comm Ns_F R_cell, mul_assoc (4 : F) R_cell Ns_F]
    rw [h_den_simp]
    have h_rhs_simp : ((Ns_F * Np_F) * (sq V_film / ((4 : F) * R_cell))) *
          ((((4 : F) * R_cell) * Ns_F) / Np_F) =
        (Ns_F * Ns_F) * sq V_film := by
      calc ((Ns_F * Np_F) * (sq V_film / ((4 : F) * R_cell))) *
             ((((4 : F) * R_cell) * Ns_F) / Np_F)
        _ = ((sq V_film / ((4 : F) * R_cell)) * Ns_F) *
             (((((4 : F) * R_cell) * Ns_F) / Np_F) * Np_F) := by
            rw [mul_comm Ns_F Np_F,
                mul_comm (Np_F * Ns_F) (sq V_film / ((4 : F) * R_cell)),
                ← mul_assoc (sq V_film / ((4 : F) * R_cell)) Np_F Ns_F,
                mul_comm ((sq V_film / ((4 : F) * R_cell)) * Np_F) Ns_F,
                ← mul_assoc Ns_F (sq V_film / ((4 : F) * R_cell)) Np_F,
                mul_comm Ns_F (sq V_film / ((4 : F) * R_cell)),
                mul_assoc ((sq V_film / ((4 : F) * R_cell)) * Ns_F) Np_F _,
                mul_comm Np_F ((((4 : F) * R_cell) * Ns_F) / Np_F)]
        _ = ((sq V_film / ((4 : F) * R_cell)) * ((4 : F) * R_cell)) * (Ns_F * Ns_F) := by
            rw [div_mul_cancel _ h_Np_ne]
            exact mul_mul_mul_comm _ Ns_F ((4 : F) * R_cell) Ns_F
        _ = (Ns_F * Ns_F) * sq V_film := by rw [div_mul_cancel _ h_4Rcell_ne, mul_comm]
    rw [h_rhs_simp]
    unfold sq
    exact mul_mul_mul_comm Ns_F V_film Ns_F V_film
  have h_arb_bus : m86_bankBusVoltage (2 * V_target) ((1 : F) / 2) = m86_ofNat V_target := by
    unfold m86_bankBusVoltage
    rw [m86_finSum_const (2 * V_target) ((1 : F) / 2), m86_ofNat_mul 2 V_target]
    have h_of2 : (m86_ofNat 2 : F) = 2 := by show ((0 : F) + 1) + 1 = 1 + 1; rw [zero_add]
    rw [h_of2, mul_comm (2 : F) (m86_ofNat V_target),
        mul_assoc (m86_ofNat V_target) (2 : F) ((1 : F) / 2),
        mul_div_cancel_left (1 : F) two_ne_zero, mul_one]
  exact ⟨⟨h_vbus_eq, h_vbus_pos⟩, h_rbank_pos, h_power_scale, h_arb_bus⟩

/-! ### Section 86.11: Concrete `Geobacter` Protein-Nanowire `1/2 V` (`10`-Layer `5 V` USB Bus) Rational Witness -/

/-- **Flagship Theorem 86.12 (`invented_m86_concrete_protein_nanowire_half_volt_airgen_rational_witness`)**:
    Constructive rational witness over ANY `OrderedField F` modeling experimental `Geobacter`
    protein-nanowire `Air-Gen` films (`V_oc = 1/2 V`, `N_s = 10` → `5 V` USB-level DC supply in
    complete darkness `Phi_light = 0`, zero wind `v_wind = 0`, isothermal `dT_thermal = 0` at `T_amb = 300 K`),
    certifying `100×` (`25 / 4`) matched `10 × 10` stack power and exact First/Second-Law compliance! -/
theorem invented_m86_concrete_protein_nanowire_half_volt_airgen_rational_witness :
    let film1 : m86_HygroelectricFilm F := {
      c_H_top := 2, c_H_bot := 1, dmu_H := (1 : F) / 2, q_H := 1,
      R_ionic := 1, Phi_light := 0, v_wind := 0, dT_thermal := 0
    }
    let V_oc_1 := m86_nernstOpenCircuitEmf film1.dmu_H film1.q_H
    let I_1 := m86_filmLoopCurrent V_oc_1 film1.R_ionic 1
    let P_load_1 := m86_externalLoadPower V_oc_1 film1.R_ionic 1
    let P_chem_1 := m86_chemicalSorptionFreeEnergyPower I_1 film1.q_H film1.dmu_H
    let V_usb_bus := m86_bankBusVoltage 10 V_oc_1
    let R_usb_bank := m86_bankInternalResistance 10 10 film1.R_ionic
    let P_usb_max := m86_externalLoadPower V_usb_bus R_usb_bank R_usb_bank
    let I_usb := m86_filmLoopCurrent V_usb_bus R_usb_bank R_usb_bank
    let dS_usb := m86_hygroelectricEntropyProd 1 R_usb_bank I_usb (m86_ofNat 300)
    (film1.Phi_light = 0 ∧ film1.v_wind = 0 ∧ film1.dT_thermal = 0) ∧
    (V_oc_1 = (1 : F) / 2 ∧ (0 : F) < V_oc_1) ∧
    (P_load_1 = (1 : F) / ((4 : F) * 4) ∧ (0 : F) < P_load_1) ∧
    (P_chem_1 = P_load_1 + m86_internalIonicJouleHeat V_oc_1 film1.R_ionic 1) ∧
    (V_usb_bus = m86_ofNat 5 ∧ m86_ofNat 5 = (4 : F) + 1 ∧ (0 : F) < V_usb_bus) ∧
    (R_usb_bank = 1 ∧ P_usb_max = m86_ofNat 25 / 4 ∧ (0 : F) < P_usb_max) ∧
    ((0 : F) < dS_usb) := by
  dsimp only
  have h1_pos : (0 : F) < (1 : F) := OrderedField.zero_lt_one
  have h1_ne : (1 : F) ≠ 0 := ne_of_gt h1_pos
  have h16_pos : (0 : F) < (4 : F) * 4 := OrderedField.mul_pos four_pos four_pos
  have h16_ne : (4 : F) * 4 ≠ 0 := ne_of_gt h16_pos
  have h_voc1 : m86_nernstOpenCircuitEmf ((1 : F) / 2) 1 = (1 : F) / 2 := by
    unfold m86_nernstOpenCircuitEmf
    apply eq_of_mul_right_cancel h1_ne
    rw [div_mul_cancel _ h1_ne, mul_one]
  have h_voc1_pos : (0 : F) < m86_nernstOpenCircuitEmf ((1 : F) / 2) 1 := by
    rw [h_voc1]; exact div_pos h1_pos two_pos
  have h_pload1 : m86_externalLoadPower (m86_nernstOpenCircuitEmf ((1 : F) / 2) 1) 1 1 =
      (1 : F) / ((4 : F) * 4) := by
    have h_m := (invented_m86_hygroelectric_matched_impedance_peak_power
      (V_oc := m86_nernstOpenCircuitEmf ((1 : F) / 2) 1) h1_pos (le_of_lt h1_pos)).1
    rw [h_m, h_voc1, mul_one]
    apply eq_of_mul_right_cancel h16_ne
    rw [div_mul_cancel _ h16_ne,
        ← mul_assoc (sq ((1 : F) / 2) / 4) 4 4, div_mul_cancel _ four_ne_zero]
    have h_22 : (2 : F) * 2 = 4 := by rw [m86_two_mul]; rfl
    rw [← h_22]; unfold sq
    rw [mul_mul_mul_comm ((1 : F) / 2) ((1 : F) / 2) 2 2, div_mul_cancel _ two_ne_zero, mul_one]
  have h_pload1_pos :
      (0 : F) < m86_externalLoadPower (m86_nernstOpenCircuitEmf ((1 : F) / 2) 1) 1 1 := by
    rw [h_pload1]; exact div_pos h1_pos h16_pos
  have h_fl1 : m86_chemicalSorptionFreeEnergyPower
        (m86_filmLoopCurrent (m86_nernstOpenCircuitEmf ((1 : F) / 2) 1) 1 1)
        1 ((1 : F) / 2) =
      m86_externalLoadPower (m86_nernstOpenCircuitEmf ((1 : F) / 2) 1) 1 1 +
      m86_internalIonicJouleHeat (m86_nernstOpenCircuitEmf ((1 : F) / 2) 1) 1 1 :=
    (invented_m86_hygroelectric_chemical_to_electrical_first_law_balance
      (dmu_H := (1 : F) / 2) h1_ne two_ne_zero).2.2
  have h_bus_synth :=
    invented_m86_3d_stacked_meg_bank_high_voltage_bus_synthesis 9 9 5 h_voc1_pos h1_pos
  have h_vusb :
      m86_bankBusVoltage 10 (m86_nernstOpenCircuitEmf ((1 : F) / 2) 1) = m86_ofNat 5 := by
    rw [h_voc1]; exact h_bus_synth.2.2.2
  have h_of5 : (m86_ofNat 5 : F) = (4 : F) + 1 := by
    show (((((0 : F) + 1) + 1) + 1) + 1) + 1 = ((1 + 1) + (1 + 1)) + 1
    rw [zero_add, add_assoc (1 + 1) 1 1]
  have h_vusb_pos :
      (0 : F) < m86_bankBusVoltage 10 (m86_nernstOpenCircuitEmf ((1 : F) / 2) 1) :=
    h_bus_synth.1.2
  have h_Ns10_ne : (m86_ofNat 10 : F) ≠ 0 := ne_of_gt (m86_ofNat_succ_pos 9)
  have h_rusb : m86_bankInternalResistance 10 10 1 = (1 : F) := by
    unfold m86_bankInternalResistance; rw [mul_one]
    apply eq_of_mul_right_cancel h_Ns10_ne
    rw [div_mul_cancel _ h_Ns10_ne, one_mul]
  have h_rusb_pos : (0 : F) < m86_bankInternalResistance 10 10 1 := by rw [h_rusb]; exact h1_pos
  have h_pusb : m86_externalLoadPower
        (m86_bankBusVoltage 10 (m86_nernstOpenCircuitEmf ((1 : F) / 2) 1))
        (m86_bankInternalResistance 10 10 1)
        (m86_bankInternalResistance 10 10 1) =
      m86_ofNat 25 / 4 := by
    have h_m := (invented_m86_hygroelectric_matched_impedance_peak_power
      (V_oc := m86_bankBusVoltage 10 (m86_nernstOpenCircuitEmf ((1 : F) / 2) 1))
      h_rusb_pos (le_of_lt h_rusb_pos)).1
    rw [h_m, h_vusb, h_rusb, mul_one]; unfold sq; rw [← m86_ofNat_mul 5 5]
  have h_pusb_pos : (0 : F) < m86_externalLoadPower
        (m86_bankBusVoltage 10 (m86_nernstOpenCircuitEmf ((1 : F) / 2) 1))
        (m86_bankInternalResistance 10 10 1)
        (m86_bankInternalResistance 10 10 1) := by
    rw [h_pusb]; exact div_pos (m86_ofNat_succ_pos 24) four_pos
  have h_iusb_pos : (0 : F) < m86_filmLoopCurrent
        (m86_bankBusVoltage 10 (m86_nernstOpenCircuitEmf ((1 : F) / 2) 1))
        (m86_bankInternalResistance 10 10 1)
        (m86_bankInternalResistance 10 10 1) :=
    div_pos h_vusb_pos (add_pos h_rusb_pos h_rusb_pos)
  have h_ds_pos : (0 : F) < m86_hygroelectricEntropyProd
        1 (m86_bankInternalResistance 10 10 1)
        (m86_filmLoopCurrent
          (m86_bankBusVoltage 10 (m86_nernstOpenCircuitEmf ((1 : F) / 2) 1))
          (m86_bankInternalResistance 10 10 1)
          (m86_bankInternalResistance 10 10 1))
        (m86_ofNat 300) := by
    unfold m86_hygroelectricEntropyProd
    exact div_pos
      (OrderedField.mul_pos (OrderedField.mul_pos h1_pos h_rusb_pos)
        (sq_pos_of_ne_zero (ne_of_gt h_iusb_pos)))
      (m86_ofNat_succ_pos 299)
  exact ⟨⟨rfl, rfl, rfl⟩, ⟨h_voc1, h_voc1_pos⟩, ⟨h_pload1, h_pload1_pos⟩, h_fl1,
         ⟨h_vusb, h_of5, h_vusb_pos⟩, ⟨h_rusb, h_pusb, h_pusb_pos⟩, h_ds_pos⟩

end HygroelectricAtmosphericHumidityGradientMoistureGeneratorModule
