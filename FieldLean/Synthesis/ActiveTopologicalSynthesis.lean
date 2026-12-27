import FieldLean.Algebra.HochschildAndMultiSystem
import FieldLean.Circuits.TopolectricAndWaveguides
import FieldLean.Core.DiracSheafTheory

set_option autoImplicit false

namespace AxiomaticCircuits

universe u

/-!
================================================================================
BRIDGE B03 (`FieldLean.Bridges.B03_ActiveTopological`):
ZOBEL MEMORYLESS DIPLEXER IN `OpenPortECat`, COHERENT PERFECT ABSORBER (`CPA`)
OVER `smc_CommRingCore R` (`GF5` & `ComplexExt F`), AND `M81` `Vec3` HOLONOMY
(`Modules M56–M84` ↔ `FieldLean.UniversalMath` & `FieldLean.Categorical`)
================================================================================
-/

def b03_cpaReflectionFactor {R : Type u} (C : smc_CommRingCore R) (G0 Gs : R) : R :=
  C.sub (C.mul (C.add C.one C.one) G0) Gs

theorem b03_universal_cpa_zero_reflection_iff_matched_shunt
    {R : Type u} (C : smc_CommRingCore R) (G0 Gs : R) :
    b03_cpaReflectionFactor C G0 Gs = C.zero ↔
      Gs = C.mul (C.add C.one C.one) G0 := by
  unfold b03_cpaReflectionFactor
  constructor
  · intro h
    rw [C.sub_def] at h
    have h1 := congrArg (fun t => C.add t Gs) h
    dsimp at h1
    rw [C.add_assoc, C.neg_add_cancel, C.add_zero, C.zero_add] at h1
    exact h1.symm
  · intro h
    rw [h, C.sub_def, C.add_neg_cancel]

def b03_zobelMemorylessPort {K : Type u} [NonOrderedField K] (R0 : K) :
    smc_ExtOpenPortRel K 1 1 where
  toRel :=
    { rel := fun vIn iIn vOut iOut =>
        let idx : Fin 1 := ⟨0, Nat.lt_succ_self 0⟩
        vIn idx = R0 * iIn idx ∧ vOut idx = 0 ∧ iOut idx = 0 }
  ext_congr := fun hv1 hi1 hv2 hi2 ⟨h1, h2, h3⟩ => by
    let idx : Fin 1 := ⟨0, Nat.lt_succ_self 0⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← hv1 idx, ← hi1 idx]; exact h1
    · rw [← hv2 idx]; exact h2
    · rw [← hi2 idx]; exact h3

theorem b03_w03_zobel_cpa_and_holonomy_categorical_bridge
    {F : Type u} [OrderedField F]
    {R_0 C_d L_d dt v_mid G_0 G_s w_0 : F}
    (hR0 : (0 : F) < R_0) (hCd : (0 : F) < C_d) (hLd : (0 : F) < L_d) (hdt : (0 : F) < dt)
    (hv_ne : v_mid ≠ 0) (st : zobel_ZobelDiplexerStep R_0 C_d L_d dt v_mid)
    (hv0 : st.v_C0 = 0) (hi0 : st.i_L0 = 0)
    (hG0 : (0 : F) < G_0) (hGs : (0 : F) < G_s) (hw0 : w_0 ≠ 0)
    (u v w : wilZee_Vec3 F) :
    (st.i_total_mid = v_mid / R_0 ↔ L_d = sq R_0 * C_d) ∧
    ((cpaAbs_cpaScatteredWave1 G_0 G_s w_0 w_0 = 0 ∧
      cpaAbs_cpaScatteredWave2 G_0 G_s w_0 w_0 = 0) ↔ G_s = 2 * G_0) ∧
    (b03_cpaReflectionFactor univGF5CommRingCore GF5.z3 GF5.z1 = GF5.z0) ∧
    (wilZee_dot3 (wilZee_sub3 u v) w = wilZee_dot3 u w - wilZee_dot3 v w) ∧
    (sq ((4 + 1 : F) / 3) - sq ((4 : F) / 3) = 1) :=
  ⟨invented_zobel_time_domain_constant_resistance_iff hR0 hCd hLd hdt hv_ne st hv0 hi0,
   (invented_two_port_coherent_perfect_absorber_antilaser_hundred_percent hG0 hGs hw0).2.2.2.1,
   rfl,
   wilZee_dot3_sub_left u v w,
   (invented_exgPoy_constructive_multidomain_consistency_rational_witness (F := F)).1.1⟩

/-- **Theorem B03.2 (`b03_coupled_zobel_cpa_scattering_cascade`)**:
    Shared-variable cross-domain cascade between `M56` Zobel constant-resistance diplexer
    and `M70` Coherent Perfect Absorber (`CPA`): using the exact same `st.i_total_mid` current
    as the CPA incident wave amplitude `w_0` (with `G_0 * R_0 = 1`), constant-resistance
    matching `L_d = sq R_0 * C_d` and CPA shunt matching `G_s = 2 * G_0` jointly drive:
    1. `st.i_total_mid = G_0 * v_mid`,
    2. both CPA scattered waves driven by `st.i_total_mid` vanish identically, and
    3. `b03_zobelMemorylessPort R_0` realizes the exact matched-port relation on `(v_mid, st.i_total_mid)`! -/
theorem b03_coupled_zobel_cpa_scattering_cascade
    {F : Type u} [OrderedField F]
    {R_0 C_d L_d dt v_mid G_0 G_s : F}
    (hR0 : (0 : F) < R_0) (hCd : (0 : F) < C_d) (hLd : (0 : F) < L_d) (hdt : (0 : F) < dt)
    (hv_ne : v_mid ≠ 0) (st : zobel_ZobelDiplexerStep R_0 C_d L_d dt v_mid)
    (hv0 : st.v_C0 = 0) (hi0 : st.i_L0 = 0)
    (hG0 : (0 : F) < G_0) (hGs : (0 : F) < G_s)
    (h_GR : G_0 * R_0 = 1)
    (h_zobel : L_d = sq R_0 * C_d)
    (h_cpa : b03_cpaReflectionFactor (univOrderedCommRingCore F) G_0 G_s = 0) :
    st.i_total_mid = G_0 * v_mid ∧
    cpaAbs_cpaScatteredWave1 G_0 G_s st.i_total_mid st.i_total_mid = 0 ∧
    cpaAbs_cpaScatteredWave2 G_0 G_s st.i_total_mid st.i_total_mid = 0 ∧
    (b03_zobelMemorylessPort R_0).toRel.rel
      (fun _ => v_mid) (fun _ => st.i_total_mid) (fun _ => 0) (fun _ => 0) := by
  have hR0_ne : R_0 ≠ 0 := ne_of_gt hR0
  have h_i_div : st.i_total_mid = v_mid / R_0 :=
    (invented_zobel_time_domain_constant_resistance_iff hR0 hCd hLd hdt hv_ne st hv0 hi0).mpr h_zobel
  have h_G0_eq : G_0 = (1 : F) / R_0 := by
    have h := congrArg (fun t => t * OrderedField.inv R_0) h_GR
    dsimp at h
    rw [mul_assoc, OrderedField.mul_inv_cancel hR0_ne, OrderedField.mul_one, ← OrderedField.div_def] at h
    exact h
  have h_i_mul : st.i_total_mid = G_0 * v_mid := by
    rw [h_i_div, h_G0_eq, OrderedField.div_def, OrderedField.div_def, one_mul, mul_comm]
  have h_i_ne : st.i_total_mid ≠ 0 := by
    rw [h_i_mul]
    intro hz
    have h_v : v_mid = 0 := by
      have h1 := congrArg (fun t => R_0 * t) hz
      dsimp at h1
      rw [← mul_assoc, mul_comm R_0 G_0, h_GR, one_mul, mul_zero] at h1
      exact h1
    exact hv_ne h_v
  have h_Gs_eq : G_s = 2 * G_0 := by
    have h := (b03_universal_cpa_zero_reflection_iff_matched_shunt (univOrderedCommRingCore F) G_0 G_s).mp h_cpa
    exact h
  have h_cpa_waves := (invented_two_port_coherent_perfect_absorber_antilaser_hundred_percent
    hG0 hGs h_i_ne).2.2.2.1.mpr h_Gs_eq
  have h_port : v_mid = R_0 * st.i_total_mid := by
    rw [h_i_mul, ← mul_assoc, mul_comm R_0 G_0, h_GR, one_mul]
  exact ⟨h_i_mul, h_cpa_waves.1, h_cpa_waves.2, ⟨h_port, rfl, rfl⟩⟩

/-! ### 3. Two-Port Shunt Scattering Matrix Coherent Perfect Absorption (`det S = 0`) -/

/-- Symmetric shunt-admittance 2-port reflection coefficient `r = -G_s / (2 G_0 + G_s)`. -/
def b03_shuntS11 {F : Type u} [OrderedField F] (G0 Gs : F) : F :=
  (-Gs) / ((G0 + G0) + Gs)

/-- Symmetric shunt-admittance 2-port transmission coefficient `t = 2 G_0 / (2 G_0 + G_s)`. -/
def b03_shuntS21 {F : Type u} [OrderedField F] (G0 Gs : F) : F :=
  (G0 + G0) / ((G0 + G0) + Gs)

/-- Determinant of the symmetric 2-port shunt scattering matrix `S = [[r, t], [t, r]]`. -/
def b03_shuntScatDet {F : Type u} [OrderedField F] (G0 Gs : F) : F :=
  let r := b03_shuntS11 G0 Gs
  let t := b03_shuntS21 G0 Gs
  r * r - t * t

/-- **Theorem B03.3 (`b03_two_port_shunt_cpa_scattering_det_zero_and_zero_outgoing_energy`)**:
    Under shunt admittance matching `b03_cpaReflectionFactor (univOrderedCommRingCore F) G0 Gs = 0`
    (equivalently `Gs = 2 * G0`), the symmetric 2-port scattering matrix `S = [[r, t], [t, r]]`
    satisfies:
    1. `r + t = 0` (exact destructive interference of reflected and transmitted waves);
    2. `det S = r² - t² = 0` (scattering-matrix CPA zero on the real frequency axis);
    3. For any symmetric coherent incident wave `a₁ = a₂ = w₀`, both outgoing waves vanish
       (`b₁ = b₂ = 0`) and total outgoing wave energy `sq b₁ + sq b₂ = 0`. -/
theorem b03_two_port_shunt_cpa_scattering_det_zero_and_zero_outgoing_energy
    {F : Type u} [OrderedField F] {G0 Gs w0 : F}
    (h_cpa : b03_cpaReflectionFactor (univOrderedCommRingCore F) G0 Gs = 0) :
    let r := b03_shuntS11 G0 Gs
    let t := b03_shuntS21 G0 Gs
    let b1 := r * w0 + t * w0
    let b2 := t * w0 + r * w0
    r + t = 0 ∧
    b03_shuntScatDet G0 Gs = 0 ∧
    b1 = 0 ∧
    b2 = 0 ∧
    sq b1 + sq b2 = 0 := by
  intro r t b1 b2
  have h_gs : Gs = (1 + 1) * G0 :=
    (b03_universal_cpa_zero_reflection_iff_matched_shunt (univOrderedCommRingCore F) G0 Gs).mp h_cpa
  have h_gs_add : Gs = G0 + G0 := by
    rw [h_gs, add_mul, one_mul]
  have h_rt_sum : r + t = 0 := by
    dsimp [r, t, b03_shuntS11, b03_shuntS21]
    rw [div_eq_mul_inv, div_eq_mul_inv, ← add_mul, h_gs_add, neg_add_cancel, zero_mul]
  have h_r_eq_neg_t : r = -t := by
    have h1 := congrArg (fun x => x + (-t)) h_rt_sum
    dsimp at h1
    rw [add_assoc, add_neg_cancel, add_zero, zero_add] at h1
    exact h1
  have h_det : b03_shuntScatDet G0 Gs = 0 := by
    change r * r - t * t = 0
    rw [h_r_eq_neg_t, neg_mul, mul_neg, neg_neg, sub_eq_add_neg, add_neg_cancel]
  have h_b1 : b1 = 0 := by
    dsimp [b1]
    rw [← add_mul, h_rt_sum, zero_mul]
  have h_b2 : b2 = 0 := by
    dsimp [b2]
    rw [add_comm (t * w0) (r * w0)]
    exact h_b1
  have h_en : sq b1 + sq b2 = 0 := by
    rw [h_b1, h_b2]
    unfold sq
    rw [mul_zero, add_zero]
  exact ⟨h_rt_sum, h_det, h_b1, h_b2, h_en⟩

/-- **Theorem B03.4 (`b03_matched_shunt_denom_pos_and_exact_cpa_zero`)**:
    Under strictly positive port conductance `0 < G0` and CPA shunt matching `Gs = 2 * G0`
    (equivalently `b03_cpaReflectionFactor (univOrderedCommRingCore F) G0 Gs = 0`),
    the 2-port shunt scattering denominator `(G0 + G0) + Gs` is strictly positive
    (hence nonzero, never invoking Lean's totalized `0 / 0 = 0`), and the exact
    reflection/transmission coefficients satisfy `r = -(1 / 2)`, `t = 1 / 2`,
    `r + t = 0`, and `det S = r² - t² = 0`. -/
theorem b03_matched_shunt_denom_pos_and_exact_cpa_zero
    {F : Type u} [OrderedField F] {G0 Gs : F}
    (hG0 : (0 : F) < G0)
    (h_match : Gs = 2 * G0) :
    (0 : F) < (G0 + G0) + Gs ∧
    (G0 + G0) + Gs ≠ 0 ∧
    b03_shuntS11 G0 Gs = -((1 : F) / 2) ∧
    b03_shuntS21 G0 Gs = (1 : F) / 2 ∧
    b03_shuntS11 G0 Gs + b03_shuntS21 G0 Gs = 0 ∧
    b03_shuntScatDet G0 Gs = 0 := by
  have h2G0_pos : (0 : F) < G0 + G0 := add_pos hG0 hG0
  have hGs_eq : Gs = G0 + G0 := by
    rw [h_match]
    change ((1 : F) + 1) * G0 = G0 + G0
    rw [add_mul, one_mul]
  have hden_eq : (G0 + G0) + Gs = 2 * (G0 + G0) := by
    rw [hGs_eq]
    change (G0 + G0) + (G0 + G0) = ((1 : F) + 1) * (G0 + G0)
    rw [add_mul, one_mul]
  have hden_pos : (0 : F) < (G0 + G0) + Gs := by
    rw [hGs_eq]
    exact add_pos h2G0_pos h2G0_pos
  have hden_ne : (G0 + G0) + Gs ≠ 0 := ne_of_gt hden_pos
  have h2_ne : (2 : F) ≠ 0 := ne_of_gt two_pos
  have h2G0_ne : G0 + G0 ≠ 0 := ne_of_gt h2G0_pos
  have ht : b03_shuntS21 G0 Gs = (1 : F) / 2 := by
    unfold b03_shuntS21
    rw [hden_eq, div_eq_mul_inv, div_eq_mul_inv, one_mul]
    have h_inv_mul : inv (2 * (G0 + G0)) = inv 2 * inv (G0 + G0) := by
      have hp_ne : (2 : F) * (G0 + G0) ≠ 0 := by
        intro hz
        have h1 : (2 : F) = 0 := by
          have := congrArg (fun x => x * inv (G0 + G0)) hz
          dsimp at this
          rw [mul_assoc, mul_inv_cancel h2G0_ne, mul_one, zero_mul] at this
          exact this
        exact h2_ne h1
      calc inv (2 * (G0 + G0))
        _ = inv (2 * (G0 + G0)) * 1 := (mul_one _).symm
        _ = inv (2 * (G0 + G0)) * (2 * inv 2) := by rw [mul_inv_cancel h2_ne]
        _ = inv (2 * (G0 + G0)) * (2 * (inv 2 * 1)) := by rw [mul_one]
        _ = inv (2 * (G0 + G0)) * (2 * (inv 2 * ((G0 + G0) * inv (G0 + G0)))) := by
              rw [mul_inv_cancel h2G0_ne]
        _ = inv (2 * (G0 + G0)) * ((2 * (G0 + G0)) * (inv 2 * inv (G0 + G0))) := by
              rw [← mul_assoc (inv 2) (G0 + G0), mul_comm (inv 2) (G0 + G0),
                  mul_assoc (G0 + G0) (inv 2), ← mul_assoc 2 (G0 + G0)]
        _ = (inv (2 * (G0 + G0)) * (2 * (G0 + G0))) * (inv 2 * inv (G0 + G0)) :=
              (mul_assoc _ _ _).symm
        _ = 1 * (inv 2 * inv (G0 + G0)) := by rw [inv_mul_cancel hp_ne]
        _ = inv 2 * inv (G0 + G0) := one_mul _
    rw [h_inv_mul, mul_comm (inv 2) (inv (G0 + G0)), ← mul_assoc,
        mul_inv_cancel h2G0_ne, one_mul]
  have hr : b03_shuntS11 G0 Gs = -((1 : F) / 2) := by
    unfold b03_shuntS11
    rw [hGs_eq]
    have ht' : (G0 + G0) / ((G0 + G0) + (G0 + G0)) = (1 : F) / 2 := by
      unfold b03_shuntS21 at ht
      rwa [hGs_eq] at ht
    rw [div_eq_mul_inv, neg_mul, ← div_eq_mul_inv]
    exact congrArg (fun x => -x) ht'
  have hsum : b03_shuntS11 G0 Gs + b03_shuntS21 G0 Gs = 0 := by
    rw [hr, ht, neg_add_cancel]
  have hdet : b03_shuntScatDet G0 Gs = 0 := by
    unfold b03_shuntScatDet
    dsimp
    rw [hr, ht, neg_mul, mul_neg, neg_neg, sub_eq_add_neg, add_neg_cancel]
  exact ⟨hden_pos, hden_ne, hr, ht, hsum, hdet⟩

/-- Universal Core Cramer adjugate null-off-diagonal law over `UGrothIntRing` paired with
    Coherent Perfect Absorber (`CPA`) shunt scattering determinant vanishing (`Gs = G0 + G0`). -/
theorem b03_universal_core_cpa_scattering_and_cramer_adjugate
    {F : Type u} [OrderedField F] (G0 : F) (hG0 : (0 : F) < G0)
    (M : FieldLean.Core.UMat2 (FieldLean.Core.UGrothPair Nat)) :
    (0 : F) < (G0 + G0) + (G0 + G0) ∧
    b03_shuntScatDet G0 (G0 + G0) = 0 ∧
    FieldLean.Core.UGrothIntSetoid.equiv
      (FieldLean.Core.uMat2Mul FieldLean.Core.UGrothIntRing M
        (FieldLean.Core.uMat2Adj FieldLean.Core.UGrothIntRing M)).m01
      FieldLean.Core.UGrothIntRing.zero := by
  have h2G0 : (0 : F) < G0 + G0 := add_pos hG0 hG0
  have hden_pos : (0 : F) < (G0 + G0) + (G0 + G0) := add_pos h2G0 h2G0
  have hsum : b03_shuntS21 G0 (G0 + G0) + b03_shuntS11 G0 (G0 + G0) = 0 := by
    unfold b03_shuntS11 b03_shuntS21
    rw [div_eq_mul_inv, div_eq_mul_inv, ← add_mul, add_neg_cancel, zero_mul]
  have hr_eq_neg_t : b03_shuntS11 G0 (G0 + G0) = -(b03_shuntS21 G0 (G0 + G0)) :=
    eq_neg_of_add_eq_zero hsum
  have hdet : b03_shuntScatDet G0 (G0 + G0) = 0 := by
    unfold b03_shuntScatDet
    dsimp
    rw [hr_eq_neg_t, neg_mul, mul_neg, neg_neg, sub_eq_add_neg, add_neg_cancel]
  exact ⟨hden_pos, hdet, (FieldLean.Core.uMat2_det_mul_and_cramer FieldLean.Core.UGrothIntRing M M).2.2.1⟩

end AxiomaticCircuits
