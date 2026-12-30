import FieldLean.Hardware.TracedMonoidalRtlRouter
import FieldLean.Hardware.TurnkeyPcbaSynthesis
import FieldLean.Analysis.QuadraticExtension
import FieldLean.Circuits.ThreePhaseAndPowerStages

set_option autoImplicit false

/-!
# Traced Feedback Desensitization, Zobel/Twin-T/Sallen-Key Filters & Synchronous Buck Foundations

Zero-axiom (`0` axioms) formal verification uniting traced monoidal feedback sensitivity theory,
constant-resistance Zobel cascades, ComplexExt Twin-T notch networks, `QuadExt F 2` Butterworth
active filters, and synchronous buck power-stage optimization:

1. **Schur–Black Traced Feedback Desensitization & Nested Two-Loop Composition**:
   - `blacks_feedback_gain_perturbation_desensitization`
   - `nested_feedback_loop_equivalent_beta_sum`
   - `schur_blacks_feedback_desensitization_and_nested_trace_composition`
2. **Constant-Resistance Zobel Bridged-T Driving-Point Impedance & `N`-Stage Power Attenuation**:
   - `zobel_bridged_t_input_impedance_invariance`
   - `zobel_bridged_t_matched_transfer_ratio`
   - `zobel_bridged_t_cascade_exact_power_attenuation`
3. **Symmetric Two-SKU Twin-T Short-Circuit Transfer Admittance & Notch Null Equivalence**:
   - `twin_t_lowpass_transfer_admittance_closed_form`
   - `twin_t_highpass_transfer_admittance_closed_form`
   - `symmetric_twin_t_transfer_admittance_iff_notch_frequency`
4. **Sallen-Key Routh–Hurwitz Damping, Critical Damping & `QuadExt F 2` Butterworth Synthesis**:
   - `sallen_key_routh_hurwitz_damping_criterion`
   - `sallen_key_unity_gain_critical_damping_discriminant_zero`
   - `sallen_key_butterworth_maximally_flat_quad_ext_response`
5. **Synchronous Buck Effective `R_DS(on)` Convex Enclosure & AM-GM Peak-Efficiency Load Current**:
   - `sync_buck_effective_rdson_convex_enclosure`
   - `sync_buck_loss_am_gm_optimal_load_current`
   - `sync_buck_power_stage_efficiency_optimization`
-/

namespace AxiomaticCircuits

/-! ## Part 2: Schur–Black Traced Feedback Desensitization & Nested Two-Loop Composition -/

section SchurBlacksFeedbackTheory

universe u v

private theorem blacks_feedback_block_schur_gain_eq
    {K : Type u} [NonOrderedField K] (A β : K) :
    rtlTr_schurClosedLoopGain (rtlTr_blacksFeedbackBlock A β) =
      A / (1 + A * β) := by
  unfold rtlTr_schurClosedLoopGain rtlTr_blacksFeedbackBlock
  dsimp only
  rw [sub_eq_add_neg 1 (-(A * β)), neg_neg (A * β), mul_one A, zero_add]

private theorem nested_return_difference_chain_factorization
    {K : Type u} [NonOrderedField K] (A β1 β2 : K)
    (h_inner : 1 + A * β1 ≠ 0) :
    (1 + A * β1) * (1 + (A / (1 + A * β1)) * β2) =
      1 + A * (β1 + β2) := by
  calc (1 + A * β1) * (1 + (A / (1 + A * β1)) * β2)
    _ = (1 + A * β1) * 1 + (1 + A * β1) * ((A / (1 + A * β1)) * β2) :=
      mul_add (1 + A * β1) 1 ((A / (1 + A * β1)) * β2)
    _ = (1 + A * β1) + ((1 + A * β1) * (A / (1 + A * β1))) * β2 := by
      rw [mul_one (1 + A * β1), ← mul_assoc (1 + A * β1) (A / (1 + A * β1)) β2]
    _ = (1 + A * β1) + A * β2 := by
      rw [NonOrderedField.mul_div_cancel_left A h_inner]
    _ = 1 + (A * β1 + A * β2) := add_assoc 1 (A * β1) (A * β2)
    _ = 1 + A * (β1 + β2) := by rw [← mul_add A β1 β2]

/-- Exact finite-perturbation Harold Black negative-feedback desensitization identity over `[NonOrderedField K]`. -/
theorem blacks_feedback_gain_perturbation_desensitization
    {K : Type u} [NonOrderedField K]
    (A A' β : K)
    (h_ret : 1 + A * β ≠ 0)
    (h_ret' : 1 + A' * β ≠ 0) :
    A' / (1 + A' * β) - A / (1 + A * β) =
      (A' - A) / ((1 + A' * β) * (1 + A * β)) := by
  have h_num_pert : A' * (1 + A * β) = A' + (A' * A) * β := by
    calc A' * (1 + A * β)
      _ = A' * 1 + A' * (A * β) := mul_add A' 1 (A * β)
      _ = A' + (A' * A) * β := by rw [mul_one A', ← mul_assoc A' A β]
  have h_num_nom : (1 + A' * β) * A = A + (A' * A) * β := by
    calc (1 + A' * β) * A
      _ = 1 * A + (A' * β) * A := add_mul 1 (A' * β) A
      _ = A + A' * (β * A) := by rw [one_mul A, mul_assoc A' β A]
      _ = A + A' * (A * β) := by rw [mul_comm β A]
      _ = A + (A' * A) * β := by rw [← mul_assoc A' A β]
  have h_num_cancel : (A' + (A' * A) * β) - (A + (A' * A) * β) = A' - A := by
    calc (A' + (A' * A) * β) - (A + (A' * A) * β)
      _ = (A' - A) + ((A' * A) * β - (A' * A) * β) :=
        (sub_add_sub_comm A' A ((A' * A) * β) ((A' * A) * β)).symm
      _ = (A' - A) + 0 := by rw [sub_self ((A' * A) * β)]
      _ = A' - A := add_zero (A' - A)
  calc A' / (1 + A' * β) - A / (1 + A * β)
    _ = (A' * (1 + A * β) - (1 + A' * β) * A) / ((1 + A' * β) * (1 + A * β)) :=
      NonOrderedField.div_sub_div A' A h_ret' h_ret
    _ = ((A' + (A' * A) * β) - (A + (A' * A) * β)) / ((1 + A' * β) * (1 + A * β)) := by
      rw [h_num_pert, h_num_nom]
    _ = (A' - A) / ((1 + A' * β) * (1 + A * β)) := by
      rw [h_num_cancel]

/-- Nested two-loop negative-feedback composition law over `[NonOrderedField K]`. -/
theorem nested_feedback_loop_equivalent_beta_sum
    {K : Type u} [NonOrderedField K]
    (A β1 β2 : K)
    (h_inner : 1 + A * β1 ≠ 0)
    (h_total : 1 + A * (β1 + β2) ≠ 0) :
    (A / (1 + A * β1)) / (1 + (A / (1 + A * β1)) * β2) =
      A / (1 + A * (β1 + β2)) := by
  have h_ret_chain := nested_return_difference_chain_factorization A β1 β2 h_inner
  have h_outer : 1 + (A / (1 + A * β1)) * β2 ≠ 0 := by
    intro h0; apply h_total; rw [← h_ret_chain, h0, mul_zero]
  calc (A / (1 + A * β1)) / (1 + (A / (1 + A * β1)) * β2)
    _ = A / ((1 + A * β1) * (1 + (A / (1 + A * β1)) * β2)) :=
      NonOrderedField.div_div A h_inner h_outer
    _ = A / (1 + A * (β1 + β2)) := by rw [h_ret_chain]

/-- Schur–Black traced feedback desensitization, fractional Bode return-difference sensitivity,
    nested two-loop additive feedback action, and `smc_FieldHom` base-change naturality. -/
theorem schur_blacks_feedback_desensitization_and_nested_trace_composition
    {K : Type u} [NonOrderedField K] :
    (∀ (A A' β : K),
      1 + A * β ≠ 0 → 1 + A' * β ≠ 0 →
      rtlTr_schurClosedLoopGain (rtlTr_blacksFeedbackBlock A' β) -
          rtlTr_schurClosedLoopGain (rtlTr_blacksFeedbackBlock A β) =
        (A' - A) / ((1 + A' * β) * (1 + A * β)) ∧
      (A ≠ 0 →
        rtlTr_schurClosedLoopGain (rtlTr_blacksFeedbackBlock A β) ≠ 0 ∧
        (rtlTr_schurClosedLoopGain (rtlTr_blacksFeedbackBlock A' β) -
            rtlTr_schurClosedLoopGain (rtlTr_blacksFeedbackBlock A β)) /
          rtlTr_schurClosedLoopGain (rtlTr_blacksFeedbackBlock A β) =
          ((A' - A) / A) / (1 + A' * β))) ∧
    (∀ (A β1 β2 : K),
      1 + A * β1 ≠ 0 →
      (1 + A * β1) * (1 + (A / (1 + A * β1)) * β2) = 1 + A * (β1 + β2) ∧
      (1 + (A / (1 + A * β1)) * β2 ≠ 0 ↔ 1 + A * (β1 + β2) ≠ 0) ∧
      (1 + A * (β1 + β2) ≠ 0 →
        let T_inner := rtlTr_schurClosedLoopGain (rtlTr_blacksFeedbackBlock A β1)
        rtlTr_schurClosedLoopGain (rtlTr_blacksFeedbackBlock T_inner β2) =
          rtlTr_schurClosedLoopGain (rtlTr_blacksFeedbackBlock A (β1 + β2)) ∧
        (∀ u y : K,
          rtlTr_tracedBlockRel (rtlTr_blacksFeedbackBlock T_inner β2) u y ↔
          rtlTr_tracedBlockRel (rtlTr_blacksFeedbackBlock A (β1 + β2)) u y))) ∧
    ((∀ A : K,
        rtlTr_schurClosedLoopGain (rtlTr_blacksFeedbackBlock A 0) = A) ∧
     (∀ (A β : K), 1 + A * β ≠ 0 →
        rtlTr_schurClosedLoopGain
          (rtlTr_blacksFeedbackBlock
            (rtlTr_schurClosedLoopGain (rtlTr_blacksFeedbackBlock A β)) (-β)) = A) ∧
     (∀ (A β1 β2 : K),
        1 + A * β1 ≠ 0 → 1 + A * β2 ≠ 0 → 1 + A * (β1 + β2) ≠ 0 →
        rtlTr_schurClosedLoopGain
          (rtlTr_blacksFeedbackBlock
            (rtlTr_schurClosedLoopGain (rtlTr_blacksFeedbackBlock A β1)) β2) =
        rtlTr_schurClosedLoopGain
          (rtlTr_blacksFeedbackBlock
            (rtlTr_schurClosedLoopGain (rtlTr_blacksFeedbackBlock A β2)) β1))) ∧
    (∀ {L : Type v} [NonOrderedField L] (φ : smc_FieldHom K L),
      (∀ (A β : K), 1 + A * β ≠ 0 →
        φ.toFun (rtlTr_schurClosedLoopGain (rtlTr_blacksFeedbackBlock A β)) =
          rtlTr_schurClosedLoopGain (rtlTr_blacksFeedbackBlock (φ.toFun A) (φ.toFun β))) ∧
      (∀ (A A' β : K), 1 + A * β ≠ 0 → 1 + A' * β ≠ 0 →
        φ.toFun
          (rtlTr_schurClosedLoopGain (rtlTr_blacksFeedbackBlock A' β) -
            rtlTr_schurClosedLoopGain (rtlTr_blacksFeedbackBlock A β)) =
          (φ.toFun A' - φ.toFun A) /
            ((1 + φ.toFun A' * φ.toFun β) * (1 + φ.toFun A * φ.toFun β))) ∧
      (∀ (A β1 β2 : K), 1 + A * β1 ≠ 0 → 1 + A * (β1 + β2) ≠ 0 →
        φ.toFun
          (rtlTr_schurClosedLoopGain
            (rtlTr_blacksFeedbackBlock
              (rtlTr_schurClosedLoopGain (rtlTr_blacksFeedbackBlock A β1)) β2)) =
          rtlTr_schurClosedLoopGain
            (rtlTr_blacksFeedbackBlock (φ.toFun A) (φ.toFun β1 + φ.toFun β2)))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A A' β h_ret h_ret'
    have hT : rtlTr_schurClosedLoopGain (rtlTr_blacksFeedbackBlock A β) =
        A / (1 + A * β) := blacks_feedback_block_schur_gain_eq A β
    have hT' : rtlTr_schurClosedLoopGain (rtlTr_blacksFeedbackBlock A' β) =
        A' / (1 + A' * β) := blacks_feedback_block_schur_gain_eq A' β
    have h_diff :
        rtlTr_schurClosedLoopGain (rtlTr_blacksFeedbackBlock A' β) -
          rtlTr_schurClosedLoopGain (rtlTr_blacksFeedbackBlock A β) =
        (A' - A) / ((1 + A' * β) * (1 + A * β)) := by
      rw [hT', hT]
      exact blacks_feedback_gain_perturbation_desensitization A A' β h_ret h_ret'
    refine ⟨h_diff, fun hA => ?_⟩
    have hT_ne : rtlTr_schurClosedLoopGain (rtlTr_blacksFeedbackBlock A β) ≠ 0 := by
      rw [hT, NonOrderedField.div_def]
      exact NonOrderedField.mul_ne_zero hA (NonOrderedField.inv_ne_zero h_ret)
    refine ⟨hT_ne, ?_⟩
    apply Eq.symm
    apply (NonOrderedField.eq_div_iff_mul_eq hT_ne).mpr
    rw [h_diff, hT, NonOrderedField.div_div (A' - A) hA h_ret']
    have h_aden_ne : A * (1 + A' * β) ≠ 0 := NonOrderedField.mul_ne_zero hA h_ret'
    have h_prod_ne : (1 + A' * β) * (1 + A * β) ≠ 0 :=
      NonOrderedField.mul_ne_zero h_ret' h_ret
    rw [NonOrderedField.div_mul_div A (A' - A) h_ret h_aden_ne]
    apply (NonOrderedField.div_eq_div_iff
      (NonOrderedField.mul_ne_zero h_ret h_aden_ne) h_prod_ne).mpr
    calc (A * (A' - A)) * ((1 + A' * β) * (1 + A * β))
      _ = ((A' - A) * A) * ((1 + A' * β) * (1 + A * β)) := by rw [mul_comm A (A' - A)]
      _ = (A' - A) * (A * ((1 + A' * β) * (1 + A * β))) :=
        mul_assoc (A' - A) A ((1 + A' * β) * (1 + A * β))
      _ = (A' - A) * ((1 + A * β) * (A * (1 + A' * β))) := by
        rw [mul_comm (1 + A' * β) (1 + A * β),
            ← mul_assoc A (1 + A * β) (1 + A' * β),
            mul_comm A (1 + A * β),
            mul_assoc (1 + A * β) A (1 + A' * β)]
  · intro A β1 β2 h_inner
    have h_chain := nested_return_difference_chain_factorization A β1 β2 h_inner
    have h_iff :
        1 + (A / (1 + A * β1)) * β2 ≠ 0 ↔ 1 + A * (β1 + β2) ≠ 0 := by
      constructor
      · intro h_out; rw [← h_chain]; exact NonOrderedField.mul_ne_zero h_inner h_out
      · intro h_tot h0; apply h_tot; rw [← h_chain, h0, mul_zero]
    refine ⟨h_chain, h_iff, fun h_total => ?_⟩
    dsimp only
    have h_inner_gain :
        rtlTr_schurClosedLoopGain (rtlTr_blacksFeedbackBlock A β1) =
          A / (1 + A * β1) := blacks_feedback_block_schur_gain_eq A β1
    have h_nested_gain :
        rtlTr_schurClosedLoopGain
          (rtlTr_blacksFeedbackBlock
            (rtlTr_schurClosedLoopGain (rtlTr_blacksFeedbackBlock A β1)) β2) =
        rtlTr_schurClosedLoopGain (rtlTr_blacksFeedbackBlock A (β1 + β2)) := by
      rw [blacks_feedback_block_schur_gain_eq
            (rtlTr_schurClosedLoopGain (rtlTr_blacksFeedbackBlock A β1)) β2,
          h_inner_gain,
          blacks_feedback_block_schur_gain_eq A (β1 + β2)]
      exact nested_feedback_loop_equivalent_beta_sum A β1 β2 h_inner h_total
    refine ⟨h_nested_gain, fun u y => ?_⟩
    let emptySig : rtlTr_OpenPrimSignature K :=
      { Cell := fun _ _ => PEmpty.{u + 1}
        sem := fun c => nomatch c
        sem_ext := fun c => nomatch c }
    have h_coh := (rtl_traced_monoidal_feedback_yanking_vanishing_and_superposing_coherence emptySig).2.1
    have h_outer_ne :
        1 + rtlTr_schurClosedLoopGain (rtlTr_blacksFeedbackBlock A β1) * β2 ≠ 0 := by
      rw [h_inner_gain]; exact h_iff.mpr h_total
    have h_tr_outer :=
      (h_coh (rtlTr_schurClosedLoopGain (rtlTr_blacksFeedbackBlock A β1)) β2 h_outer_ne).2 u y
    have h_tr_single := (h_coh A (β1 + β2) h_total).2 u y
    have h_rhs_eq :
        (rtlTr_schurClosedLoopGain (rtlTr_blacksFeedbackBlock A β1) /
          (1 + rtlTr_schurClosedLoopGain (rtlTr_blacksFeedbackBlock A β1) * β2)) * u =
        (A / (1 + A * (β1 + β2))) * u := by
      rw [h_inner_gain, nested_feedback_loop_equivalent_beta_sum A β1 β2 h_inner h_total]
    exact ⟨fun hL => h_tr_single.mpr ((h_tr_outer.mp hL).trans h_rhs_eq),
           fun hR => h_tr_outer.mpr ((h_tr_single.mp hR).trans h_rhs_eq.symm)⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro A
      rw [blacks_feedback_block_schur_gain_eq A 0, mul_zero A, add_zero 1,
          NonOrderedField.div_one A]
    · intro A β h_ret
      have h_sum_zero : (1 : K) + A * (β + (-β)) = 1 := by
        rw [add_neg_cancel β, mul_zero A, add_zero 1]
      have h_tot : 1 + A * (β + (-β)) ≠ 0 := by
        rw [h_sum_zero]; exact NonOrderedField.one_ne_zero
      rw [blacks_feedback_block_schur_gain_eq
            (rtlTr_schurClosedLoopGain (rtlTr_blacksFeedbackBlock A β)) (-β),
          blacks_feedback_block_schur_gain_eq A β,
          nested_feedback_loop_equivalent_beta_sum A β (-β) h_ret h_tot,
          h_sum_zero, NonOrderedField.div_one A]
    · intro A β1 β2 h1 h2 h12
      have h21 : 1 + A * (β2 + β1) ≠ 0 := by rw [add_comm β2 β1]; exact h12
      rw [blacks_feedback_block_schur_gain_eq
            (rtlTr_schurClosedLoopGain (rtlTr_blacksFeedbackBlock A β1)) β2,
          blacks_feedback_block_schur_gain_eq A β1,
          nested_feedback_loop_equivalent_beta_sum A β1 β2 h1 h12,
          blacks_feedback_block_schur_gain_eq
            (rtlTr_schurClosedLoopGain (rtlTr_blacksFeedbackBlock A β2)) β1,
          blacks_feedback_block_schur_gain_eq A β2,
          nested_feedback_loop_equivalent_beta_sum A β2 β1 h2 h21,
          add_comm β1 β2]
  · intro L _ φ
    have hbase := smc_fieldHom_preserves_neg_sub_nonzero_and_inv φ
    have hdiv := (smc_fieldHom_preserves_div_sq_finSum_and_dot φ).1
    have h_map_gain : ∀ (A β : K), 1 + A * β ≠ 0 →
        φ.toFun (rtlTr_schurClosedLoopGain (rtlTr_blacksFeedbackBlock A β)) =
          rtlTr_schurClosedLoopGain (rtlTr_blacksFeedbackBlock (φ.toFun A) (φ.toFun β)) := by
      intro A β h_ret
      rw [blacks_feedback_block_schur_gain_eq A β,
          blacks_feedback_block_schur_gain_eq (φ.toFun A) (φ.toFun β),
          hdiv A h_ret, φ.map_add, φ.map_one, φ.map_mul]
    refine ⟨h_map_gain, ?_, ?_⟩
    · intro A A' β h_ret h_ret'
      have h_ret_L : (1 : L) + φ.toFun A * φ.toFun β ≠ 0 := by
        have hm : φ.toFun (1 + A * β) = 1 + φ.toFun A * φ.toFun β := by
          rw [φ.map_add, φ.map_one, φ.map_mul]
        rw [← hm]; exact hbase.2.2.1 h_ret
      have h_ret'_L : (1 : L) + φ.toFun A' * φ.toFun β ≠ 0 := by
        have hm : φ.toFun (1 + A' * β) = 1 + φ.toFun A' * φ.toFun β := by
          rw [φ.map_add, φ.map_one, φ.map_mul]
        rw [← hm]; exact hbase.2.2.1 h_ret'
      rw [hbase.2.1, h_map_gain A' β h_ret', h_map_gain A β h_ret,
          blacks_feedback_block_schur_gain_eq (φ.toFun A') (φ.toFun β),
          blacks_feedback_block_schur_gain_eq (φ.toFun A) (φ.toFun β)]
      exact blacks_feedback_gain_perturbation_desensitization
        (φ.toFun A) (φ.toFun A') (φ.toFun β) h_ret_L h_ret'_L
    · intro A β1 β2 h_inner h_total
      rw [blacks_feedback_block_schur_gain_eq
            (rtlTr_schurClosedLoopGain (rtlTr_blacksFeedbackBlock A β1)) β2,
          blacks_feedback_block_schur_gain_eq A β1,
          nested_feedback_loop_equivalent_beta_sum A β1 β2 h_inner h_total,
          ← blacks_feedback_block_schur_gain_eq A (β1 + β2),
          h_map_gain A (β1 + β2) h_total,
          φ.map_add β1 β2]

end SchurBlacksFeedbackTheory

/-! ## Part 3: Constant-Resistance Zobel Bridged-T Cascade, Symmetric Twin-T & `QuadExt F 2` Sallen-Key -/

namespace TurnkeyPcba

section ZobelTwinTAndSallenKeyFoundations

universe u

/-- Numerator of the driving-point input impedance of a symmetric-arm Bridged-T network `(R0, R0, Z1, Z2)` terminated in `ZL`. -/
def bridgedTDrivingPointNum {K : Type u} [NonOrderedField K] (R0 Z1 Z2 ZL : K) : K :=
  ((R0 * R0) * (Z1 + ZL) +
    R0 * ((Z1 * Z2 + Z1 * Z2) + Z1 * ZL + (Z2 * ZL + Z2 * ZL))) +
  (Z1 * Z2) * ZL

/-- Denominator of the driving-point input impedance of a symmetric-arm Bridged-T network `(R0, R0, Z1, Z2)` terminated in `ZL`. -/
def bridgedTDrivingPointDen {K : Type u} [NonOrderedField K] (R0 Z1 Z2 ZL : K) : K :=
  (R0 * R0 + R0 * (Z1 + (Z2 + Z2) + (ZL + ZL))) + Z1 * (Z2 + ZL)

/-- Driving-point input impedance `Z_in(R0, Z1, Z2, ZL)` of a symmetric-arm Bridged-T section. -/
def bridgedTInputImpedance {K : Type u} [NonOrderedField K] (R0 Z1 Z2 ZL : K) : K :=
  bridgedTDrivingPointNum R0 Z1 Z2 ZL / bridgedTDrivingPointDen R0 Z1 Z2 ZL

/-- Numerator of the loaded port-to-port voltage transfer ratio `V_out / V_in` of a symmetric-arm Bridged-T section. -/
def bridgedTTransferNum {K : Type u} [NonOrderedField K] (R0 Z1 Z2 ZL : K) : K :=
  ZL * ((R0 * R0 + (R0 * Z2 + R0 * Z2)) + Z1 * Z2)

/-- Loaded port-to-port voltage transfer ratio `V_out / V_in` of a symmetric-arm Bridged-T section. -/
def bridgedTTransferRatio {K : Type u} [NonOrderedField K] (R0 Z1 Z2 ZL : K) : K :=
  bridgedTTransferNum R0 Z1 Z2 ZL / bridgedTDrivingPointNum R0 Z1 Z2 ZL

/-- Port voltage reflection coefficient `(Z_in - R0) / (Z_in + R0)` relative to `R0`. -/
def portReflectionCoeff {K : Type u} [NonOrderedField K] (Zin R0 : K) : K :=
  (Zin - R0) / (Zin + R0)

/-- Natural-number multiplicative stage power `x^n` over `[NonOrderedField K]`. -/
def zobelFieldNatPow {K : Type u} [NonOrderedField K] (x : K) : Nat → K
  | 0     => 1
  | n + 1 => x * zobelFieldNatPow x n

/-- Recursive `n`-stage Bridged-T cascade driving-point input impedance terminated in `R0`. -/
def bridgedTCascadeInputImpedance {K : Type u} [NonOrderedField K] (R0 Z1 Z2 : K) : Nat → K
  | 0     => R0
  | n + 1 => bridgedTInputImpedance R0 Z1 Z2 (bridgedTCascadeInputImpedance R0 Z1 Z2 n)

/-- Recursive `n`-stage Bridged-T cascade end-to-end voltage transfer ratio terminated in `R0`. -/
def bridgedTCascadeTransferRatio {K : Type u} [NonOrderedField K] (R0 Z1 Z2 : K) : Nat → K
  | 0     => 1
  | n + 1 =>
    bridgedTTransferRatio R0 Z1 Z2 (bridgedTCascadeInputImpedance R0 Z1 Z2 n) *
      bridgedTCascadeTransferRatio R0 Z1 Z2 n

private theorem bridgedT_matched_den_canonical {K : Type u} [NonOrderedField K]
    {R0 Z1 Z2 : K} (hDual : Z1 * Z2 = R0 * R0) :
    bridgedTDrivingPointDen R0 Z1 Z2 R0 =
      (((R0 * R0) + (R0 * R0)) + ((R0 * R0) + (R0 * R0))) +
        (((R0 * Z1) + (R0 * Z1)) + ((R0 * Z2) + (R0 * Z2))) := by
  unfold bridgedTDrivingPointDen
  let a : K := R0 * R0
  let b : K := R0 * Z1
  let c : K := R0 * Z2
  calc (R0 * R0 + R0 * (Z1 + (Z2 + Z2) + (R0 + R0))) + Z1 * (Z2 + R0)
    _ = (a + ((b + (c + c)) + (a + a))) + (a + b) := by
      rw [mul_add R0 (Z1 + (Z2 + Z2)) (R0 + R0),
          mul_add R0 Z1 (Z2 + Z2),
          mul_add R0 Z2 Z2,
          mul_add R0 R0 R0,
          mul_add Z1 Z2 R0,
          hDual, mul_comm Z1 R0]
    _ = (a + (a + a)) + ((b + (c + c)) + (a + b)) := by
      rw [add_comm (b + (c + c)) (a + a),
          ← add_assoc a (a + a) (b + (c + c)),
          add_assoc (a + (a + a)) (b + (c + c)) (a + b)]
    _ = (a + (a + a)) + (a + ((b + b) + (c + c))) := by
      rw [add_comm a b,
          add_add_add_comm b (c + c) b a,
          add_comm (c + c) a,
          ← add_assoc (b + b) a (c + c),
          add_comm (b + b) a,
          add_assoc a (b + b) (c + c)]
    _ = ((a + a) + (a + a)) + ((b + b) + (c + c)) := by
      rw [← add_assoc (a + (a + a)) a ((b + b) + (c + c)),
          add_comm a (a + a),
          add_assoc (a + a) a a]

private theorem bridgedT_matched_den_factor {K : Type u} [NonOrderedField K]
    {R0 Z1 Z2 : K} (hDual : Z1 * Z2 = R0 * R0) :
    bridgedTDrivingPointDen R0 Z1 Z2 R0 = (2 : K) * ((R0 + Z1) * (R0 + Z2)) := by
  let a : K := R0 * R0
  let b : K := R0 * Z1
  let c : K := R0 * Z2
  have twoMul : ∀ x : K, (2 : K) * x = x + x := fun x => by
    show ((1 : K) + 1) * x = x + x; rw [add_mul, one_mul]
  have hRhs :
      (2 : K) * ((R0 + Z1) * (R0 + Z2)) =
        ((a + a) + (a + a)) + ((b + b) + (c + c)) := by
    calc (2 : K) * ((R0 + Z1) * (R0 + Z2))
      _ = (R0 + Z1) * (R0 + Z2) + (R0 + Z1) * (R0 + Z2) := twoMul _
      _ = ((a + c) + (b + a)) + ((a + c) + (b + a)) := by
        rw [add_mul R0 Z1 (R0 + Z2), mul_add R0 R0 Z2, mul_add Z1 R0 Z2,
            mul_comm Z1 R0, hDual]
      _ = ((a + c) + (a + c)) + ((b + a) + (b + a)) :=
        add_add_add_comm (a + c) (b + a) (a + c) (b + a)
      _ = ((a + a) + (c + c)) + ((a + a) + (b + b)) := by
        rw [add_add_add_comm a c a c, add_add_add_comm b a b a, add_comm (b + b) (a + a)]
      _ = ((a + a) + (a + a)) + ((c + c) + (b + b)) :=
        add_add_add_comm (a + a) (c + c) (a + a) (b + b)
      _ = ((a + a) + (a + a)) + ((b + b) + (c + c)) := by
        rw [add_comm (c + c) (b + b)]
  exact (bridgedT_matched_den_canonical hDual).trans hRhs.symm

private theorem bridgedT_matched_num_eq {K : Type u} [NonOrderedField K]
    {R0 Z1 Z2 : K} (hDual : Z1 * Z2 = R0 * R0) :
    bridgedTDrivingPointNum R0 Z1 Z2 R0 = R0 * bridgedTDrivingPointDen R0 Z1 Z2 R0 := by
  let a : K := R0 * R0
  let b : K := R0 * Z1
  let c : K := R0 * Z2
  have hFactor :
      bridgedTDrivingPointNum R0 Z1 Z2 R0 =
        R0 * (((b + a) + (((a + a) + b) + (c + c))) + a) := by
    unfold bridgedTDrivingPointNum
    rw [hDual,
        mul_assoc R0 R0 (Z1 + R0),
        mul_add R0 Z1 R0,
        mul_comm Z1 R0,
        mul_comm Z2 R0,
        mul_assoc R0 R0 R0,
        ← mul_add R0 (b + a) (((a + a) + b) + (c + c)),
        ← mul_add R0 ((b + a) + (((a + a) + b) + (c + c))) a]
  rw [hFactor, bridgedT_matched_den_canonical hDual]
  apply congrArg (fun z => R0 * z)
  calc ((b + a) + (((a + a) + b) + (c + c))) + a
    _ = (((b + a) + ((a + a) + b)) + (c + c)) + a := by
      rw [← add_assoc (b + a) ((a + a) + b) (c + c)]
    _ = (((b + b) + (a + (a + a))) + (c + c)) + a := by
      rw [add_comm (a + a) b, add_add_add_comm b a b (a + a)]
    _ = ((b + b) + (a + (a + a))) + (a + (c + c)) := by
      rw [add_assoc ((b + b) + (a + (a + a))) (c + c) a, add_comm (c + c) a]
    _ = ((b + b) + a) + ((a + (a + a)) + (c + c)) :=
      add_add_add_comm (b + b) (a + (a + a)) a (c + c)
    _ = (a + (a + (a + a))) + ((b + b) + (c + c)) := by
      rw [add_comm (b + b) a, add_add_add_comm a (b + b) (a + (a + a)) (c + c)]
    _ = ((a + a) + (a + a)) + ((b + b) + (c + c)) := by
      rw [← add_assoc a a (a + a)]

/-- Constant-resistance driving-point input impedance invariance of a Zobel Bridged-T section. -/
theorem zobel_bridged_t_input_impedance_invariance
    {K : Type u} [NonOrderedField K]
    {R0 Z1 Z2 : K}
    (hDual : Z1 * Z2 = R0 * R0)
    (hDen : bridgedTDrivingPointDen R0 Z1 Z2 R0 ≠ 0) :
    bridgedTInputImpedance R0 Z1 Z2 R0 = R0 := by
  unfold bridgedTInputImpedance
  rw [bridgedT_matched_num_eq hDual]
  exact NonOrderedField.mul_div_cancel_right R0 hDen

/-- Matched port-to-port voltage transfer ratio `R0 / (R0 + Z1)` of a Zobel Bridged-T section. -/
theorem zobel_bridged_t_matched_transfer_ratio
    {K : Type u} [NonOrderedField K]
    {R0 Z1 Z2 : K}
    (hDual : Z1 * Z2 = R0 * R0)
    (hR0 : R0 ≠ 0)
    (hDen : bridgedTDrivingPointDen R0 Z1 Z2 R0 ≠ 0) :
    bridgedTTransferRatio R0 Z1 Z2 R0 = R0 / (R0 + Z1) := by
  unfold bridgedTTransferRatio
  have twoMul : ∀ x : K, (2 : K) * x = x + x := fun x => by
    show ((1 : K) + 1) * x = x + x; rw [add_mul, one_mul]
  have hNumEq : bridgedTDrivingPointNum R0 Z1 Z2 R0 = R0 * bridgedTDrivingPointDen R0 Z1 Z2 R0 :=
    bridgedT_matched_num_eq hDual
  have hNumNe : bridgedTDrivingPointNum R0 Z1 Z2 R0 ≠ 0 := by
    rw [hNumEq]; exact NonOrderedField.mul_ne_zero hR0 hDen
  have hDenFactor : bridgedTDrivingPointDen R0 Z1 Z2 R0 = (2 : K) * ((R0 + Z1) * (R0 + Z2)) :=
    bridgedT_matched_den_factor hDual
  have hProdNe : (R0 + Z1) * (R0 + Z2) ≠ 0 := by
    intro hb; apply hDen; rw [hDenFactor, hb, mul_zero]
  have hSumNe : R0 + Z1 ≠ 0 := by
    intro ha; apply hProdNe; rw [ha, zero_mul]
  apply (NonOrderedField.div_eq_div_iff hNumNe hSumNe).mpr
  have hTransNum :
      bridgedTTransferNum R0 Z1 Z2 R0 = R0 * ((2 : K) * (R0 * (R0 + Z2))) := by
    unfold bridgedTTransferNum; rw [hDual]
    apply congrArg (fun z => R0 * z)
    calc (R0 * R0 + (R0 * Z2 + R0 * Z2)) + R0 * R0
      _ = (R0 * R0 + R0 * Z2) + (R0 * R0 + R0 * Z2) := by
        rw [add_comm (R0 * R0) (R0 * Z2 + R0 * Z2),
            add_assoc (R0 * Z2 + R0 * Z2) (R0 * R0) (R0 * R0),
            add_add_add_comm (R0 * Z2) (R0 * Z2) (R0 * R0) (R0 * R0),
            add_comm (R0 * Z2) (R0 * R0)]
      _ = R0 * (R0 + Z2) + R0 * (R0 + Z2) := by rw [← mul_add R0 R0 Z2]
      _ = (2 : K) * (R0 * (R0 + Z2)) := (twoMul _).symm
  rw [hTransNum, hNumEq, hDenFactor]
  calc (R0 * ((2 : K) * (R0 * (R0 + Z2)))) * (R0 + Z1)
    _ = R0 * (((2 : K) * (R0 * (R0 + Z2))) * (R0 + Z1)) :=
      mul_assoc R0 ((2 : K) * (R0 * (R0 + Z2))) (R0 + Z1)
    _ = R0 * ((R0 + Z1) * ((2 : K) * (R0 * (R0 + Z2)))) := by
      rw [mul_comm ((2 : K) * (R0 * (R0 + Z2))) (R0 + Z1)]
    _ = R0 * (((R0 + Z1) * (2 : K)) * (R0 * (R0 + Z2))) := by
      rw [← mul_assoc (R0 + Z1) (2 : K) (R0 * (R0 + Z2))]
    _ = R0 * (((2 : K) * (R0 + Z1)) * (R0 * (R0 + Z2))) := by
      rw [mul_comm (R0 + Z1) (2 : K)]
    _ = R0 * (((2 : K) * R0) * ((R0 + Z1) * (R0 + Z2))) := by
      rw [mul_mul_mul_comm (2 : K) (R0 + Z1) R0 (R0 + Z2)]
    _ = R0 * ((R0 * (2 : K)) * ((R0 + Z1) * (R0 + Z2))) := by
      rw [mul_comm (2 : K) R0]
    _ = R0 * (R0 * ((2 : K) * ((R0 + Z1) * (R0 + Z2)))) := by
      rw [mul_assoc R0 (2 : K) ((R0 + Z1) * (R0 + Z2))]

private theorem zobelFieldNatPow_sq_comm {K : Type u} [NonOrderedField K] (x : K) (n : Nat) :
    sq (zobelFieldNatPow x n) = zobelFieldNatPow (sq x) n := by
  induction n with
  | zero => unfold zobelFieldNatPow sq; exact one_mul 1
  | succ m ih =>
    change sq (x * zobelFieldNatPow x m) = sq x * zobelFieldNatPow (sq x) m
    rw [← ih]; unfold sq
    exact mul_mul_mul_comm x (zobelFieldNatPow x m) x (zobelFieldNatPow x m)

private theorem zobelFieldNatPow_pos {F : Type u} [OrderedField F] {x : F}
    (hx : (0 : F) < x) (n : Nat) :
    (0 : F) < zobelFieldNatPow x n := by
  induction n with
  | zero => exact OrderedField.zero_lt_one
  | succ _ ih => exact OrderedField.mul_pos hx ih

private theorem zobelFieldNatPow_succ_lt_self {F : Type u} [OrderedField F] {x : F}
    (hxPos : (0 : F) < x) (hxLt1 : x < 1) (n : Nat) :
    zobelFieldNatPow x (n + 1) < zobelFieldNatPow x n := by
  have hMul := mul_lt_mul_of_pos_right hxLt1 (zobelFieldNatPow_pos hxPos n)
  rw [one_mul] at hMul; exact hMul

private theorem zobelFieldNatPow_le_one {F : Type u} [OrderedField F] {x : F}
    (hxPos : (0 : F) < x) (hxLt1 : x < 1) (n : Nat) :
    zobelFieldNatPow x n ≤ (1 : F) := by
  induction n with
  | zero => exact le_refl (1 : F)
  | succ m ih =>
    exact le_of_lt (_root_.AxiomaticCircuits.ord_lt_of_lt_of_le
      (zobelFieldNatPow_succ_lt_self hxPos hxLt1 m) ih)

private theorem zobelFieldNatPow_mono_nonneg {F : Type u} [OrderedField F]
    {a b : F} (ha : (0 : F) ≤ a) (hab : a ≤ b) (n : Nat) :
    zobelFieldNatPow a n ≤ zobelFieldNatPow b n := by
  have mulLeMulNn : ∀ {u1 u2 v1 v2 : F}, (0 : F) ≤ u1 → u1 ≤ u2 → (0 : F) ≤ v1 → v1 ≤ v2 →
      u1 * v1 ≤ u2 * v2 := by
    intro u1 u2 v1 v2 hu1 hu v1nn hv
    exact _root_.AxiomaticCircuits.hyst_le_trans
      (_root_.AxiomaticCircuits.radSky_mul_le_mul_of_nonneg_right v1nn hu)
      (_root_.AxiomaticCircuits.radSky_mul_le_mul_of_nonneg_left
        (_root_.AxiomaticCircuits.hyst_le_trans hu1 hu) hv)
  induction n with
  | zero => exact le_refl (1 : F)
  | succ m ih =>
    have hPowNonneg : (0 : F) ≤ zobelFieldNatPow a m := by
      clear ih hab b
      induction m with
      | zero => exact le_of_lt OrderedField.zero_lt_one
      | succ _ ihk => exact mul_nonneg ha ihk
    exact mulLeMulNn ha hab hPowNonneg ih

/-- Multi-stage constant-resistance Zobel Bridged-T cascade impedance invariance, zero reflection,
    multiplicative voltage transfer, and exact load power attenuation. -/
theorem zobel_bridged_t_cascade_exact_power_attenuation :
    (∀ {K : Type u} [NonOrderedField K] {R0 Z1 Z2 : K},
      Z1 * Z2 = R0 * R0 →
      R0 ≠ 0 →
      bridgedTDrivingPointDen R0 Z1 Z2 R0 ≠ 0 →
      ∀ (n : Nat),
        bridgedTCascadeInputImpedance R0 Z1 Z2 n = R0 ∧
        portReflectionCoeff (bridgedTCascadeInputImpedance R0 Z1 Z2 n) R0 = 0 ∧
        bridgedTCascadeTransferRatio R0 Z1 Z2 n = zobelFieldNatPow (R0 / (R0 + Z1)) n ∧
        (∀ (vIn : K),
          let vOut := bridgedTCascadeTransferRatio R0 Z1 Z2 n * vIn
          let pIn  := sq vIn / R0
          let pOut := sq vOut / R0
          pOut = sq (zobelFieldNatPow (R0 / (R0 + Z1)) n) * pIn ∧
          sq (zobelFieldNatPow (R0 / (R0 + Z1)) n) = zobelFieldNatPow (sq (R0 / (R0 + Z1))) n)) ∧
    (∀ {F : Type u} [OrderedField F] {R0 Z1 Z2 : F},
      (0 : F) < R0 →
      (0 : F) < Z1 →
      Z1 * Z2 = R0 * R0 →
      (0 : F) < Z2 ∧
      (0 : F) < bridgedTDrivingPointDen R0 Z1 Z2 R0 ∧
      bridgedTTransferRatio R0 Z1 Z2 R0 = attenuatorGain Z1 R0 ∧
      (∀ (n : Nat),
        bridgedTCascadeInputImpedance R0 Z1 Z2 n = R0 ∧
        bridgedTCascadeTransferRatio R0 Z1 Z2 n = zobelFieldNatPow (attenuatorGain Z1 R0) n ∧
        (0 : F) < zobelFieldNatPow (attenuatorGain Z1 R0) n ∧
        zobelFieldNatPow (attenuatorGain Z1 R0) (n + 1) < zobelFieldNatPow (attenuatorGain Z1 R0) n ∧
        zobelFieldNatPow (attenuatorGain Z1 R0) n ≤ (1 : F) ∧
        (∀ (vIn : F),
          let pIn  := sq vIn / R0
          let pOut := sq (bridgedTCascadeTransferRatio R0 Z1 Z2 n * vIn) / R0
          (0 : F) ≤ pOut ∧ pOut ≤ pIn) ∧
        (∀ (vIn : F), vIn ≠ 0 →
          sq (bridgedTCascadeTransferRatio R0 Z1 Z2 (n + 1) * vIn) / R0 < sq vIn / R0) ∧
        (∀ (IZ1 IR0 : PosInterval F), IZ1.mem Z1 → IR0.mem R0 →
          zobelFieldNatPow (attenuatorGain IZ1.hi IR0.lo) n ≤
            bridgedTCascadeTransferRatio R0 Z1 Z2 n ∧
          bridgedTCascadeTransferRatio R0 Z1 Z2 n ≤
            zobelFieldNatPow (attenuatorGain IZ1.lo IR0.hi) n))) := by
  have hNof :
      ∀ {K : Type u} [NonOrderedField K] {R0 Z1 Z2 : K},
        Z1 * Z2 = R0 * R0 → R0 ≠ 0 → bridgedTDrivingPointDen R0 Z1 Z2 R0 ≠ 0 →
        ∀ (n : Nat),
          bridgedTCascadeInputImpedance R0 Z1 Z2 n = R0 ∧
          bridgedTCascadeTransferRatio R0 Z1 Z2 n = zobelFieldNatPow (R0 / (R0 + Z1)) n := by
    intro K _ R0 Z1 Z2 hDual hR0 hDen n
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ m ih =>
      have hZinSucc : bridgedTCascadeInputImpedance R0 Z1 Z2 (m + 1) = R0 := by
        change bridgedTInputImpedance R0 Z1 Z2 (bridgedTCascadeInputImpedance R0 Z1 Z2 m) = R0
        rw [ih.1]; exact zobel_bridged_t_input_impedance_invariance hDual hDen
      have hTransSucc :
          bridgedTCascadeTransferRatio R0 Z1 Z2 (m + 1) = zobelFieldNatPow (R0 / (R0 + Z1)) (m + 1) := by
        change bridgedTTransferRatio R0 Z1 Z2 (bridgedTCascadeInputImpedance R0 Z1 Z2 m) *
          bridgedTCascadeTransferRatio R0 Z1 Z2 m =
          (R0 / (R0 + Z1)) * zobelFieldNatPow (R0 / (R0 + Z1)) m
        rw [ih.1, ih.2, zobel_bridged_t_matched_transfer_ratio hDual hR0 hDen]
      exact ⟨hZinSucc, hTransSucc⟩
  constructor
  · intro K _ R0 Z1 Z2 hDual hR0 hDen n
    have ⟨hZin, hTrans⟩ := hNof hDual hR0 hDen n
    have hRefl : portReflectionCoeff (bridgedTCascadeInputImpedance R0 Z1 Z2 n) R0 = 0 := by
      rw [hZin]; unfold portReflectionCoeff; rw [sub_self R0]
      exact NonOrderedField.zero_div (R0 + R0)
    refine ⟨hZin, hRefl, hTrans, ?_⟩
    intro vIn; dsimp only
    refine ⟨?_, zobelFieldNatPow_sq_comm (R0 / (R0 + Z1)) n⟩
    rw [hTrans]
    let g : K := zobelFieldNatPow (R0 / (R0 + Z1)) n
    change sq (g * vIn) / R0 = sq g * (sq vIn / R0)
    have hSqMul : sq (g * vIn) = sq g * sq vIn := by
      unfold sq; exact mul_mul_mul_comm g vIn g vIn
    rw [hSqMul, div_eq_mul_inv (sq g * sq vIn) R0,
        div_eq_mul_inv (sq vIn) R0, mul_assoc (sq g) (sq vIn) (inv R0)]
  · intro F _ R0 Z1 Z2 hR0 hZ1 hDual
    have mulLeMulNn : ∀ {u1 u2 v1 v2 : F}, (0 : F) ≤ u1 → u1 ≤ u2 → (0 : F) ≤ v1 → v1 ≤ v2 →
        u1 * v1 ≤ u2 * v2 := by
      intro u1 u2 v1 v2 hu1 hu v1nn hv
      exact _root_.AxiomaticCircuits.hyst_le_trans
        (_root_.AxiomaticCircuits.radSky_mul_le_mul_of_nonneg_right v1nn hu)
        (_root_.AxiomaticCircuits.radSky_mul_le_mul_of_nonneg_left
          (_root_.AxiomaticCircuits.hyst_le_trans hu1 hu) hv)
    have hR0Ne : R0 ≠ 0 := ne_of_gt hR0
    have hZ1Ne : Z1 ≠ 0 := ne_of_gt hZ1
    have hZ2Eq : Z2 = inv Z1 * (R0 * R0) := by
      calc Z2
        _ = 1 * Z2 := (one_mul Z2).symm
        _ = (inv Z1 * Z1) * Z2 := by rw [inv_mul_cancel hZ1Ne]
        _ = inv Z1 * (Z1 * Z2) := mul_assoc (inv Z1) Z1 Z2
        _ = inv Z1 * (R0 * R0) := by rw [hDual]
    have hZ2Pos : (0 : F) < Z2 := by
      rw [hZ2Eq]; exact OrderedField.mul_pos (inv_pos hZ1) (OrderedField.mul_pos hR0 hR0)
    have hSum1Pos : (0 : F) < R0 + Z1 := add_pos hR0 hZ1
    have hSum2Pos : (0 : F) < R0 + Z2 := add_pos hR0 hZ2Pos
    have hDenPos : (0 : F) < bridgedTDrivingPointDen R0 Z1 Z2 R0 := by
      rw [bridgedT_matched_den_factor hDual]
      exact OrderedField.mul_pos two_pos (OrderedField.mul_pos hSum1Pos hSum2Pos)
    have hDenNe : bridgedTDrivingPointDen R0 Z1 Z2 R0 ≠ 0 := ne_of_gt hDenPos
    have hGainEq : R0 / (R0 + Z1) = attenuatorGain Z1 R0 := by
      unfold attenuatorGain; rw [add_comm Z1 R0]
    have hTransRatio : bridgedTTransferRatio R0 Z1 Z2 R0 = attenuatorGain Z1 R0 :=
      (zobel_bridged_t_matched_transfer_ratio hDual hR0Ne hDenNe).trans hGainEq
    have hGainPos : (0 : F) < attenuatorGain Z1 R0 := by
      rw [← hGainEq]; exact div_pos hR0 hSum1Pos
    have hGainLt1 : attenuatorGain Z1 R0 < (1 : F) := by
      rw [← hGainEq, div_eq_mul_inv]
      have hR0LtSum : R0 < R0 + Z1 := by
        have h := OrderedField.add_lt_add_left hZ1 R0; rw [add_zero R0] at h; exact h
      have hMul := mul_lt_mul_of_pos_right hR0LtSum (inv_pos hSum1Pos)
      rw [mul_inv_cancel (ne_of_gt hSum1Pos)] at hMul; exact hMul
    refine ⟨hZ2Pos, hDenPos, hTransRatio, ?_⟩
    intro n
    have ⟨hZin, hTransK⟩ := hNof hDual hR0Ne hDenNe n
    have hTransAtten : bridgedTCascadeTransferRatio R0 Z1 Z2 n = zobelFieldNatPow (attenuatorGain Z1 R0) n := by
      rw [hTransK, hGainEq]
    have hPowPos : (0 : F) < zobelFieldNatPow (attenuatorGain Z1 R0) n :=
      zobelFieldNatPow_pos hGainPos n
    have hPowStepLt :
        zobelFieldNatPow (attenuatorGain Z1 R0) (n + 1) < zobelFieldNatPow (attenuatorGain Z1 R0) n :=
      zobelFieldNatPow_succ_lt_self hGainPos hGainLt1 n
    have hPowLe1 : zobelFieldNatPow (attenuatorGain Z1 R0) n ≤ (1 : F) :=
      zobelFieldNatPow_le_one hGainPos hGainLt1 n
    refine ⟨hZin, hTransAtten, hPowPos, hPowStepLt, hPowLe1, ?_, ?_, ?_⟩
    · intro vIn; dsimp only
      let g : F := zobelFieldNatPow (attenuatorGain Z1 R0) n
      have hpOutNonneg :
          (0 : F) ≤ sq (bridgedTCascadeTransferRatio R0 Z1 Z2 n * vIn) / R0 := by
        rw [div_eq_mul_inv]; exact mul_nonneg (sq_nonneg _) (le_of_lt (inv_pos hR0))
      have hpInNonneg : (0 : F) ≤ sq vIn / R0 := by
        rw [div_eq_mul_inv]; exact mul_nonneg (sq_nonneg vIn) (le_of_lt (inv_pos hR0))
      have hSqLe1 : sq g ≤ (1 : F) := by
        have h := mulLeMulNn (le_of_lt hPowPos) hPowLe1 (le_of_lt hPowPos) hPowLe1
        rw [one_mul] at h; exact h
      have hPowRel :
          sq (bridgedTCascadeTransferRatio R0 Z1 Z2 n * vIn) / R0 = sq g * (sq vIn / R0) := by
        rw [hTransAtten]
        have hSqMul : sq (g * vIn) = sq g * sq vIn := by
          unfold sq; exact mul_mul_mul_comm g vIn g vIn
        rw [hSqMul, div_eq_mul_inv (sq g * sq vIn) R0,
            div_eq_mul_inv (sq vIn) R0, mul_assoc (sq g) (sq vIn) (inv R0)]
      have hpOutLe : sq (bridgedTCascadeTransferRatio R0 Z1 Z2 n * vIn) / R0 ≤ sq vIn / R0 := by
        rw [hPowRel]
        have h := mulLeMulNn (sq_nonneg g) hSqLe1 hpInNonneg (le_refl (sq vIn / R0))
        rw [one_mul] at h; exact h
      exact ⟨hpOutNonneg, hpOutLe⟩
    · intro vIn hvIn
      have ⟨_, hTransSuccK⟩ := hNof hDual hR0Ne hDenNe (n + 1)
      have hTransSuccAtten :
          bridgedTCascadeTransferRatio R0 Z1 Z2 (n + 1) =
            zobelFieldNatPow (attenuatorGain Z1 R0) (n + 1) := by
        rw [hTransSuccK, hGainEq]
      let g1 : F := zobelFieldNatPow (attenuatorGain Z1 R0) (n + 1)
      have hg1Pos : (0 : F) < g1 := zobelFieldNatPow_pos hGainPos (n + 1)
      have hg1Lt1 : g1 < (1 : F) :=
        _root_.AxiomaticCircuits.ord_lt_of_lt_of_le hPowStepLt hPowLe1
      have hSqLt1 : sq g1 < (1 : F) := by
        have h1 : g1 * g1 < (1 : F) * g1 := mul_lt_mul_of_pos_right hg1Lt1 hg1Pos
        rw [one_mul] at h1; exact OrderedField.lt_trans h1 hg1Lt1
      have hpInPos : (0 : F) < sq vIn / R0 := div_pos (sq_pos_of_ne_zero hvIn) hR0
      have hPowRel1 :
          sq (bridgedTCascadeTransferRatio R0 Z1 Z2 (n + 1) * vIn) / R0 =
            sq g1 * (sq vIn / R0) := by
        rw [hTransSuccAtten]
        have hSqMul : sq (g1 * vIn) = sq g1 * sq vIn := by
          unfold sq; exact mul_mul_mul_comm g1 vIn g1 vIn
        rw [hSqMul, div_eq_mul_inv (sq g1 * sq vIn) R0,
            div_eq_mul_inv (sq vIn) R0, mul_assoc (sq g1) (sq vIn) (inv R0)]
      rw [hPowRel1]
      have hLt := mul_lt_mul_of_pos_right hSqLt1 hpInPos
      rw [one_mul] at hLt; exact hLt
    · intro IZ1 IR0 hMemZ1 hMemR0
      have hSaddle := passiveAttenuator_saddle_corner_exact_enclosure IZ1 IR0 hMemZ1 hMemR0
      have hLoPos : (0 : F) < attenuatorGain IZ1.hi IR0.lo := by
        unfold attenuatorGain
        have hZ1HiPos : (0 : F) < IZ1.hi :=
          _root_.AxiomaticCircuits.ord_lt_of_lt_of_le IZ1.hPos IZ1.hLe
        exact div_pos IR0.hPos (add_pos hZ1HiPos IR0.hPos)
      rw [hTransAtten]
      exact ⟨zobelFieldNatPow_mono_nonneg (le_of_lt hLoPos) hSaddle.1 n,
             zobelFieldNatPow_mono_nonneg (le_of_lt hGainPos) hSaddle.2 n⟩

/-! ### Symmetric Two-SKU Twin-T Short-Circuit Transfer Admittance & Notch Null Equivalence -/

/-- Short-circuit forward transfer admittance `Y_21 = -((Y_left * Y_right) / (Y_left + Y_right + Y_shunt))`. -/
def tNetworkTransferAdmittance {F : Type u} [OrderedField F]
    (yLeft yRight yShunt : ComplexExt F) : ComplexExt F :=
  -((yLeft * yRight) / (yLeft + yRight + yShunt))

/-- Short-circuit forward transfer admittance `Y_21,lowT(ω)` of the symmetric Twin-T low-pass T-branch. -/
def twinTLowPassTransferAdmittance {F : Type u} [OrderedField F] (R C ω : F) : ComplexExt F :=
  let G : F := (1 : F) / R
  tNetworkTransferAdmittance
    (ComplexExt.ofReal G)
    (ComplexExt.ofReal G)
    (ComplexExt.I * ComplexExt.ofReal (2 * ω * C))

/-- Short-circuit forward transfer admittance `Y_21,highT(ω)` of the symmetric Twin-T high-pass T-branch. -/
def twinTHighPassTransferAdmittance {F : Type u} [OrderedField F] (R C ω : F) : ComplexExt F :=
  let G : F := (1 : F) / R
  let yCap : ComplexExt F := ComplexExt.I * ComplexExt.ofReal (ω * C)
  tNetworkTransferAdmittance yCap yCap (ComplexExt.ofReal (2 * G))

private theorem twin_t_common_denom_ne_zero {F : Type u} [OrderedField F]
    {R : F} (C ω : F) (hR : R ≠ 0) :
    ComplexExt.ofReal (2 * R) *
      (ComplexExt.one + ComplexExt.I * ComplexExt.ofReal (ω * R * C)) ≠
    ComplexExt.zero := by
  have h2R : (2 : F) * R ≠ 0 := mul_ne_zero two_ne_zero hR
  have hOf2R : ComplexExt.ofReal (2 * R) ≠ ComplexExt.zero :=
    fun h => h2R (congrArg ComplexExt.re h)
  have hFactor :
      ComplexExt.one + ComplexExt.I * ComplexExt.ofReal (ω * R * C) ≠ ComplexExt.zero := by
    intro h
    have hre : (ComplexExt.one + ComplexExt.I * ComplexExt.ofReal (ω * R * C)).re = 0 :=
      congrArg ComplexExt.re h
    change (1 : F) + ((0 : F) * (ω * R * C) - (1 : F) * 0) = 0 at hre
    rw [zero_mul, mul_zero, sub_self, add_zero] at hre
    exact NonOrderedField.zero_ne_one hre.symm
  exact mul_ne_zero (F := ComplexExt F) hOf2R hFactor

/-- Closed-form short-circuit forward transfer admittance of the symmetric Twin-T low-pass T-branch. -/
theorem twin_t_lowpass_transfer_admittance_closed_form
    {F : Type u} [OrderedField F] {R : F} (C ω : F) (hR : R ≠ 0) :
    twinTLowPassTransferAdmittance R C ω =
      (-ComplexExt.one) /
        (ComplexExt.ofReal (2 * R) *
          (ComplexExt.one + ComplexExt.I * ComplexExt.ofReal (ω * R * C))) := by
  have twoMul : ∀ x : F, (2 : F) * x = x + x := fun x => by
    show ((1 : F) + 1) * x = x + x; rw [add_mul, one_mul]
  have cNegDiv : ∀ (a b : ComplexExt F), b ≠ ComplexExt.zero → -(a / b) = (-a) / b := by
    intro a b hb
    apply (eq_div_iff_mul_eq (F := ComplexExt F) hb).mpr
    calc b * (-(a / b))
      _ = -(b * (a / b)) := mul_neg (F := ComplexExt F) b (a / b)
      _ = -a := by rw [mul_div_cancel_left (F := ComplexExt F) a hb]
  have cDivEqDiv : ∀ {a b c d : ComplexExt F}, b ≠ ComplexExt.zero → d ≠ ComplexExt.zero →
      a * d = b * c → a / b = c / d := by
    intro a b c d hb hd h
    apply (eq_div_iff_mul_eq (F := ComplexExt F) hd).mpr
    apply eq_of_mul_right_cancel (F := ComplexExt F) hb
    calc (d * (a / b)) * b
      _ = d * ((a / b) * b) := mul_assoc (F := ComplexExt F) d (a / b) b
      _ = d * a := by rw [div_mul_cancel (F := ComplexExt F) a hb]
      _ = a * d := mul_comm (F := ComplexExt F) d a
      _ = b * c := h
      _ = c * b := mul_comm (F := ComplexExt F) b c
  let G : F := (1 : F) / R
  have hGR : G * R = 1 := div_mul_cancel (1 : F) hR
  have hG_ne : G ≠ 0 := by
    intro h0
    have h1 : (0 : F) = 1 :=
      (zero_mul R).symm.trans ((congrArg (· * R) h0.symm).trans hGR)
    exact NonOrderedField.zero_ne_one h1
  let denL : ComplexExt F :=
    ComplexExt.ofReal G + ComplexExt.ofReal G + ComplexExt.I * ComplexExt.ofReal (2 * ω * C)
  have hDenL_re : denL.re = 2 * G := by
    show (G + G) + ((0 : F) * (2 * ω * C) - (1 : F) * 0) = 2 * G
    rw [zero_mul, mul_zero, sub_self, add_zero, ← twoMul G]
  have hDenL_im : denL.im = 2 * ω * C := by
    show ((0 : F) + 0) + ((0 : F) * 0 + (1 : F) * (2 * ω * C)) = 2 * ω * C
    rw [add_zero, zero_mul, one_mul, zero_add, zero_add]
  have hDenL_ne : denL ≠ ComplexExt.zero := by
    intro h; have hre : denL.re = 0 := congrArg ComplexExt.re h
    rw [hDenL_re] at hre; exact mul_ne_zero two_ne_zero hG_ne hre
  let denR : ComplexExt F :=
    ComplexExt.ofReal (2 * R) *
      (ComplexExt.one + ComplexExt.I * ComplexExt.ofReal (ω * R * C))
  have hDenR_ne : denR ≠ ComplexExt.zero := twin_t_common_denom_ne_zero C ω hR
  unfold twinTLowPassTransferAdmittance tNetworkTransferAdmittance
  change -((ComplexExt.ofReal G * ComplexExt.ofReal G) / denL) = (-ComplexExt.one) / denR
  rw [cNegDiv _ denL hDenL_ne]
  apply cDivEqDiv hDenL_ne hDenR_ne
  have hG2_2R : (G * G) * (2 * R) = 2 * G := by
    calc (G * G) * (2 * R)
      _ = (G * 2) * (G * R) := mul_mul_mul_comm G G 2 R
      _ = (G * 2) * 1 := by rw [hGR]
      _ = 2 * G := by rw [mul_one, mul_comm G 2]
  have h2G_u : (2 * G) * (ω * R * C) = 2 * ω * C := by
    calc (2 * G) * ((ω * R) * C)
      _ = (2 * (G * (ω * R))) * C := by rw [← mul_assoc (2 * G) (ω * R) C, mul_assoc 2 G (ω * R)]
      _ = (2 * (ω * (G * R))) * C := by rw [← mul_assoc G ω R, mul_comm G ω, mul_assoc ω G R]
      _ = (2 * ω) * C := by rw [hGR, mul_one]
  have hProd : (ComplexExt.ofReal G * ComplexExt.ofReal G) * denR = denL := by
    calc (ComplexExt.ofReal G * ComplexExt.ofReal G) * denR
      _ = ((ComplexExt.ofReal G * ComplexExt.ofReal G) * ComplexExt.ofReal (2 * R)) *
            (ComplexExt.one + ComplexExt.I * ComplexExt.ofReal (ω * R * C)) :=
          (mul_assoc (F := ComplexExt F) _ _ _).symm
      _ = ComplexExt.ofReal (2 * G) *
            (ComplexExt.one + ComplexExt.I * ComplexExt.ofReal (ω * R * C)) := by
          rw [← ComplexExt.ofReal_mul G G, ← ComplexExt.ofReal_mul (G * G) (2 * R), hG2_2R]
      _ = denL := by
          apply ComplexExt.ext
          · show (2 * G) * ((1 : F) + ((0 : F) * (ω * R * C) - (1 : F) * 0)) -
                   (0 : F) * ((0 : F) + ((0 : F) * 0 + (1 : F) * (ω * R * C))) = denL.re
            rw [zero_mul, mul_zero, sub_self, add_zero, mul_one, zero_mul, sub_zero, hDenL_re]
          · show (2 * G) * ((0 : F) + ((0 : F) * 0 + (1 : F) * (ω * R * C))) +
                   (0 : F) * ((1 : F) + ((0 : F) * (ω * R * C) - (1 : F) * 0)) = denL.im
            rw [zero_mul, one_mul, zero_add, zero_add, zero_mul, add_zero, h2G_u, hDenL_im]
  calc (-(ComplexExt.ofReal G * ComplexExt.ofReal G)) * denR
    _ = -((ComplexExt.ofReal G * ComplexExt.ofReal G) * denR) := neg_mul (F := ComplexExt F) _ denR
    _ = -denL := by rw [hProd]
    _ = -(denL * ComplexExt.one) := by rw [ComplexExt.mul_one denL]
    _ = denL * (-ComplexExt.one) := (mul_neg (F := ComplexExt F) denL ComplexExt.one).symm

/-- Closed-form short-circuit forward transfer admittance of the symmetric Twin-T high-pass T-branch. -/
theorem twin_t_highpass_transfer_admittance_closed_form
    {F : Type u} [OrderedField F] {R : F} (C ω : F) (hR : R ≠ 0) :
    twinTHighPassTransferAdmittance R C ω =
      ComplexExt.ofReal (sq (ω * R * C)) /
        (ComplexExt.ofReal (2 * R) *
          (ComplexExt.one + ComplexExt.I * ComplexExt.ofReal (ω * R * C))) := by
  have twoMul : ∀ x : F, (2 : F) * x = x + x := fun x => by
    show ((1 : F) + 1) * x = x + x; rw [add_mul, one_mul]
  have cNegDiv : ∀ (a b : ComplexExt F), b ≠ ComplexExt.zero → -(a / b) = (-a) / b := by
    intro a b hb
    apply (eq_div_iff_mul_eq (F := ComplexExt F) hb).mpr
    calc b * (-(a / b))
      _ = -(b * (a / b)) := mul_neg (F := ComplexExt F) b (a / b)
      _ = -a := by rw [mul_div_cancel_left (F := ComplexExt F) a hb]
  have cDivEqDiv : ∀ {a b c d : ComplexExt F}, b ≠ ComplexExt.zero → d ≠ ComplexExt.zero →
      a * d = b * c → a / b = c / d := by
    intro a b c d hb hd h
    apply (eq_div_iff_mul_eq (F := ComplexExt F) hd).mpr
    apply eq_of_mul_right_cancel (F := ComplexExt F) hb
    calc (d * (a / b)) * b
      _ = d * ((a / b) * b) := mul_assoc (F := ComplexExt F) d (a / b) b
      _ = d * a := by rw [div_mul_cancel (F := ComplexExt F) a hb]
      _ = a * d := mul_comm (F := ComplexExt F) d a
      _ = b * c := h
      _ = c * b := mul_comm (F := ComplexExt F) b c
  let G : F := (1 : F) / R
  have hGR : G * R = 1 := div_mul_cancel (1 : F) hR
  have hG_ne : G ≠ 0 := by
    intro h0
    have h1 : (0 : F) = 1 :=
      (zero_mul R).symm.trans ((congrArg (· * R) h0.symm).trans hGR)
    exact NonOrderedField.zero_ne_one h1
  let yCap : ComplexExt F := ComplexExt.I * ComplexExt.ofReal (ω * C)
  let denH : ComplexExt F := yCap + yCap + ComplexExt.ofReal (2 * G)
  have hDenH_re : denH.re = 2 * G := by
    show (((0 : F) * (ω * C) - (1 : F) * 0) + ((0 : F) * (ω * C) - (1 : F) * 0)) + 2 * G = 2 * G
    rw [zero_mul, mul_zero, sub_self, add_zero, zero_add]
  have hDenH_im : denH.im = 2 * ω * C := by
    show (((0 : F) * 0 + (1 : F) * (ω * C)) + ((0 : F) * 0 + (1 : F) * (ω * C))) + 0 = 2 * ω * C
    rw [zero_mul, one_mul, zero_add, add_zero, ← add_mul ω ω C, ← twoMul ω]
  have hDenH_ne : denH ≠ ComplexExt.zero := by
    intro h; have hre : denH.re = 0 := congrArg ComplexExt.re h
    rw [hDenH_re] at hre; exact mul_ne_zero two_ne_zero hG_ne hre
  let denR : ComplexExt F :=
    ComplexExt.ofReal (2 * R) *
      (ComplexExt.one + ComplexExt.I * ComplexExt.ofReal (ω * R * C))
  have hDenR_ne : denR ≠ ComplexExt.zero := twin_t_common_denom_ne_zero C ω hR
  unfold twinTHighPassTransferAdmittance tNetworkTransferAdmittance
  change -((yCap * yCap) / denH) = ComplexExt.ofReal (sq (ω * R * C)) / denR
  rw [cNegDiv _ denH hDenH_ne]
  apply cDivEqDiv hDenH_ne hDenR_ne
  have hNegCapSq : -(yCap * yCap) = ComplexExt.ofReal (sq (ω * C)) := by
    calc -(yCap * yCap)
      _ = -((ComplexExt.I * ComplexExt.I) *
              (ComplexExt.ofReal (ω * C) * ComplexExt.ofReal (ω * C))) := by
          rw [mul_mul_mul_comm (F := ComplexExt F)
                ComplexExt.I (ComplexExt.ofReal (ω * C))
                ComplexExt.I (ComplexExt.ofReal (ω * C))]
      _ = -((-ComplexExt.one) * ComplexExt.ofReal (sq (ω * C))) := by
          rw [ComplexExt.I_mul_I, ← ComplexExt.ofReal_mul (ω * C) (ω * C)]; rfl
      _ = -(-(ComplexExt.one * ComplexExt.ofReal (sq (ω * C)))) := by
          rw [neg_mul (F := ComplexExt F)]
      _ = ComplexExt.ofReal (sq (ω * C)) := by
          rw [neg_neg (F := ComplexExt F), ComplexExt.one_mul]
  have hScale : sq (ω * C) * (2 * R) = (2 * G) * sq (ω * R * C) := by
    unfold sq
    have h_u : (ω * R) * C = R * (ω * C) := by rw [mul_comm ω R, mul_assoc R ω C]
    rw [h_u]
    calc ((ω * C) * (ω * C)) * (2 * R)
      _ = 1 * (((ω * C) * (ω * C)) * (2 * R)) := (one_mul _).symm
      _ = (G * R) * ((2 * R) * ((ω * C) * (ω * C))) := by
          rw [hGR, mul_comm ((ω * C) * (ω * C)) (2 * R)]
      _ = ((G * R) * (2 * R)) * ((ω * C) * (ω * C)) :=
          (mul_assoc (G * R) (2 * R) ((ω * C) * (ω * C))).symm
      _ = ((2 * G) * (R * R)) * ((ω * C) * (ω * C)) := by
          rw [mul_mul_mul_comm G R 2 R, mul_comm G 2]
      _ = (2 * G) * ((R * R) * ((ω * C) * (ω * C))) :=
          mul_assoc (2 * G) (R * R) ((ω * C) * (ω * C))
      _ = (2 * G) * ((R * (ω * C)) * (R * (ω * C))) := by
          rw [mul_mul_mul_comm R R (ω * C) (ω * C)]
  have h2G_u : (2 * G) * (ω * R * C) = 2 * ω * C := by
    calc (2 * G) * ((ω * R) * C)
      _ = (2 * (G * (ω * R))) * C := by rw [← mul_assoc (2 * G) (ω * R) C, mul_assoc 2 G (ω * R)]
      _ = (2 * (ω * (G * R))) * C := by rw [← mul_assoc G ω R, mul_comm G ω, mul_assoc ω G R]
      _ = (2 * ω) * C := by rw [hGR, mul_one]
  have hDenEq :
      ComplexExt.ofReal (2 * G) *
        (ComplexExt.one + ComplexExt.I * ComplexExt.ofReal (ω * R * C)) = denH := by
    apply ComplexExt.ext
    · show (2 * G) * ((1 : F) + ((0 : F) * (ω * R * C) - (1 : F) * 0)) -
             (0 : F) * ((0 : F) + ((0 : F) * 0 + (1 : F) * (ω * R * C))) = denH.re
      rw [zero_mul, mul_zero, sub_self, add_zero, mul_one, zero_mul, sub_zero, hDenH_re]
    · show (2 * G) * ((0 : F) + ((0 : F) * 0 + (1 : F) * (ω * R * C))) +
             (0 : F) * ((1 : F) + ((0 : F) * (ω * R * C) - (1 : F) * 0)) = denH.im
      rw [zero_mul, one_mul, zero_add, zero_add, zero_mul, add_zero, h2G_u, hDenH_im]
  calc (-(yCap * yCap)) * denR
    _ = (ComplexExt.ofReal (sq (ω * C)) * ComplexExt.ofReal (2 * R)) *
          (ComplexExt.one + ComplexExt.I * ComplexExt.ofReal (ω * R * C)) := by
        rw [hNegCapSq, ← mul_assoc (F := ComplexExt F)]
    _ = (ComplexExt.ofReal (2 * G) * ComplexExt.ofReal (sq (ω * R * C))) *
          (ComplexExt.one + ComplexExt.I * ComplexExt.ofReal (ω * R * C)) := by
        rw [← ComplexExt.ofReal_mul (sq (ω * C)) (2 * R), hScale,
            ComplexExt.ofReal_mul (2 * G) (sq (ω * R * C))]
    _ = (ComplexExt.ofReal (2 * G) *
          (ComplexExt.one + ComplexExt.I * ComplexExt.ofReal (ω * R * C))) *
          ComplexExt.ofReal (sq (ω * R * C)) := by
        rw [mul_assoc (F := ComplexExt F),
            mul_comm (F := ComplexExt F) (ComplexExt.ofReal (sq (ω * R * C))) _,
            ← mul_assoc (F := ComplexExt F)]
    _ = denH * ComplexExt.ofReal (sq (ω * R * C)) := by rw [hDenEq]

/-- Short-circuit forward transfer-admittance null equivalence for the symmetric Twin-T notch network. -/
theorem symmetric_twin_t_transfer_admittance_iff_notch_frequency
    {F : Type u} [OrderedField F] {R : F} (C ω : F) (hR : R ≠ 0) :
    twinTLowPassTransferAdmittance R C ω + twinTHighPassTransferAdmittance R C ω =
      ComplexExt.zero ↔
    sq (ω * R * C) = 1 := by
  let denR : ComplexExt F :=
    ComplexExt.ofReal (2 * R) *
      (ComplexExt.one + ComplexExt.I * ComplexExt.ofReal (ω * R * C))
  have hDenR_ne : denR ≠ ComplexExt.zero := twin_t_common_denom_ne_zero C ω hR
  rw [twin_t_lowpass_transfer_admittance_closed_form C ω hR,
      twin_t_highpass_transfer_admittance_closed_form C ω hR]
  have hSum :
      (-ComplexExt.one) / denR + ComplexExt.ofReal (sq (ω * R * C)) / denR =
        ComplexExt.ofReal (sq (ω * R * C) - 1) / denR := by
    calc (-ComplexExt.one) / denR + ComplexExt.ofReal (sq (ω * R * C)) / denR
      _ = (-ComplexExt.one) * inv denR + ComplexExt.ofReal (sq (ω * R * C)) * inv denR := by
          rw [div_eq_mul_inv (F := ComplexExt F), div_eq_mul_inv (F := ComplexExt F)]
      _ = ((-ComplexExt.one) + ComplexExt.ofReal (sq (ω * R * C))) * inv denR :=
          (add_mul (F := ComplexExt F) _ _ (inv denR)).symm
      _ = (ComplexExt.ofReal (sq (ω * R * C)) - ComplexExt.one) / denR := by
          rw [add_comm (F := ComplexExt F) (-ComplexExt.one) _,
              ← sub_eq_add_neg (F := ComplexExt F),
              ← div_eq_mul_inv (F := ComplexExt F)]
      _ = ComplexExt.ofReal (sq (ω * R * C) - 1) / denR := by
          rw [← ComplexExt.ofReal_one, ← ComplexExt.ofReal_sub]
  rw [hSum]
  constructor
  · intro hZero
    have hNum : ComplexExt.ofReal (sq (ω * R * C) - 1) = ComplexExt.zero := by
      calc ComplexExt.ofReal (sq (ω * R * C) - 1)
        _ = (ComplexExt.ofReal (sq (ω * R * C) - 1) / denR) * denR :=
            (div_mul_cancel (F := ComplexExt F) _ hDenR_ne).symm
        _ = ComplexExt.zero * denR := by rw [hZero]
        _ = ComplexExt.zero := zero_mul (F := ComplexExt F) denR
    exact sub_eq_zero_iff.mp (congrArg ComplexExt.re hNum)
  · intro hNotch
    have hSub : sq (ω * R * C) - 1 = 0 := sub_eq_zero_iff.mpr hNotch
    rw [hSub, ComplexExt.ofReal_zero, div_eq_mul_inv (F := ComplexExt F)]
    exact zero_mul (F := ComplexExt F) (inv denR)

/-! ### Sallen-Key Routh–Hurwitz Damping, Critical Damping & `QuadExt F 2` Butterworth Synthesis -/

/-- Routh–Hurwitz strict damping criterion and imaginary-axis passband curvature decomposition
    for the normalized equal-component Sallen-Key second-order active filter `s^2 + (3 - K) * s + 1`. -/
theorem sallen_key_routh_hurwitz_damping_criterion
    {F : Type u} [OrderedField F] (K : F) :
    ((0 : F) < 3 - K ↔ K < 3) ∧
    ((3 : F) - 3 = 0) ∧
    (∀ omega : F,
      sq (1 - sq omega) + sq (3 - K) * sq omega =
        (1 + sq (sq omega)) + (sq (3 - K) - 2) * sq omega) := by
  refine ⟨⟨lt_of_sub_pos, sub_pos_of_lt⟩, sub_self (3 : F), ?_⟩
  intro omega
  rw [shared_917_sq_sub_expand (1 : F) (sq omega)]
  have hSq1 : sq (1 : F) = 1 := one_mul 1
  rw [hSq1, one_mul (sq omega), sub_mul (sq (3 - K)) 2 (sq omega)]
  calc ((1 : F) - 2 * sq omega + sq (sq omega)) + sq (3 - K) * sq omega
    _ = ((1 : F) + -(2 * sq omega) + sq (sq omega)) + sq (3 - K) * sq omega := by
      rw [sub_eq_add_neg (1 : F) (2 * sq omega)]
    _ = ((1 : F) + sq (sq omega) + -(2 * sq omega)) + sq (3 - K) * sq omega := by
      rw [add_assoc (1 : F) (-(2 * sq omega)) (sq (sq omega)),
          add_comm (-(2 * sq omega)) (sq (sq omega)),
          ← add_assoc (1 : F) (sq (sq omega)) (-(2 * sq omega))]
    _ = ((1 : F) + sq (sq omega)) + (-(2 * sq omega) + sq (3 - K) * sq omega) :=
      add_assoc _ _ _
    _ = ((1 : F) + sq (sq omega)) + (sq (3 - K) * sq omega - 2 * sq omega) := by
      rw [add_comm (-(2 * sq omega)) (sq (3 - K) * sq omega), ← sub_eq_add_neg]

/-- Unity-gain follower (`K = 1`) critical-damping characterization (`Q = 1/2`, discriminant `0`). -/
theorem sallen_key_unity_gain_critical_damping_discriminant_zero
    {F : Type u} [OrderedField F] :
    ((0 : F) < (3 : F) - 1) ∧
    ((3 : F) - 1 = 2) ∧
    ((1 : F) / ((3 : F) - 1) = (1 : F) / 2) ∧
    (sq ((3 : F) - 1) - (4 : F) * 1 * 1 = 0) ∧
    (∀ s : F, sq s + ((3 : F) - 1) * s + 1 = sq (s + 1)) ∧
    (∀ omega : F, sq (1 - sq omega) + sq ((3 : F) - 1) * sq omega = sq (1 + sq omega)) := by
  have hDamp : (3 : F) - 1 = 2 := add_sub_cancel (2 : F) 1
  have hPos : (0 : F) < (3 : F) - 1 := by rw [hDamp]; exact two_pos
  have hQ : (1 : F) / ((3 : F) - 1) = (1 : F) / 2 := by rw [hDamp]
  have hSq2Eq22 : sq (2 : F) = (2 : F) + 2 := by
    unfold sq; change (2 : F) * ((1 : F) + 1) = 2 + 2; rw [mul_add (2 : F) 1 1, mul_one]
  have hDisc : sq ((3 : F) - 1) - (4 : F) * 1 * 1 = 0 := by
    rw [hDamp, mul_one, mul_one, hSq2Eq22, ← ptSym_four_eq_two_add_two]
    exact sub_self (4 : F)
  have hPole : ∀ s : F, sq s + ((3 : F) - 1) * s + 1 = sq (s + 1) := by
    intro s; rw [hDamp, shared_664_p01_add_sq s 1, mul_one s]
    have hSq1 : sq (1 : F) = 1 := one_mul 1; rw [hSq1]
  have hMag : ∀ omega : F, sq (1 - sq omega) + sq ((3 : F) - 1) * sq omega = sq (1 + sq omega) := by
    intro omega
    rw [(sallen_key_routh_hurwitz_damping_criterion (1 : F)).2.2 omega,
        hDamp, hSq2Eq22, add_sub_cancel (2 : F) 2,
        shared_664_p01_add_sq (1 : F) (sq omega)]
    have hSq1 : sq (1 : F) = 1 := one_mul 1
    rw [hSq1, one_mul (sq omega),
        add_assoc (1 : F) (2 * sq omega) (sq (sq omega)),
        add_comm (2 * sq omega) (sq (sq omega)),
        ← add_assoc (1 : F) (sq (sq omega)) (2 * sq omega)]
  exact ⟨hPos, hDamp, hQ, hDisc, hPole, hMag⟩

/-- Exact maximally-flat second-order Butterworth synthesis (`K = 3 - √2`, `|H(jω)|² = 1/(1 + ω⁴)`)
    over the real quadratic extension `QuadExt F (2 : F)`. -/
theorem sallen_key_butterworth_maximally_flat_quad_ext_response
    {F : Type u} [OrderedField F] [FactNonSq : NonSquarePosClass F (2 : F)] :
    let K : QuadExt F (2 : F) := ⟨3, -1⟩
    (∀ K0 : F, sq ((3 : F) - K0) ≠ 2) ∧
    ((3 : QuadExt F (2 : F)) - K = QuadExt.rad) ∧
    ((0 : QuadExt F (2 : F)) < (3 : QuadExt F (2 : F)) - K ∧
      (1 : QuadExt F (2 : F)) < K ∧ K < 3) ∧
    (sq ((3 : QuadExt F (2 : F)) - K) = 2 ∧
      (1 : QuadExt F (2 : F)) / ((3 : QuadExt F (2 : F)) - K) = QuadExt.rad / 2) ∧
    (∀ omega : QuadExt F (2 : F),
      sq (1 - sq omega) + sq ((3 : QuadExt F (2 : F)) - K) * sq omega = 1 + sq (sq omega) ∧
      (0 : QuadExt F (2 : F)) < 1 + sq (sq omega) ∧
      (1 : QuadExt F (2 : F)) /
          (sq (1 - sq omega) + sq ((3 : QuadExt F (2 : F)) - K) * sq omega) =
        (1 : QuadExt F (2 : F)) / (1 + sq (sq omega))) ∧
    ((1 : QuadExt F (2 : F)) /
        (sq (1 - sq (1 : QuadExt F (2 : F))) +
          sq ((3 : QuadExt F (2 : F)) - K) * sq (1 : QuadExt F (2 : F))) =
      (1 : QuadExt F (2 : F)) / 2) ∧
    (∀ K' : QuadExt F (2 : F),
      K' < 3 →
      (∀ omega : QuadExt F (2 : F),
        sq (1 - sq omega) + sq ((3 : QuadExt F (2 : F)) - K') * sq omega = 1 + sq (sq omega)) →
      K' = K) := by
  let K : QuadExt F (2 : F) := ⟨3, -1⟩
  have hNoBase : ∀ K0 : F, sq ((3 : F) - K0) ≠ 2 :=
    fun K0 => FactNonSq.proof.non_sq ((3 : F) - K0)
  have hThreeQ : (3 : QuadExt F (2 : F)) = ⟨3, 0⟩ :=
    QuadExt.ext rfl (by change ((0 : F) + 0) + 0 = 0; rw [add_zero, add_zero])
  have hTwoQ : (2 : QuadExt F (2 : F)) = QuadExt.ofBase (2 : F) :=
    QuadExt.ext rfl (add_zero (0 : F))
  have hDamp : (3 : QuadExt F (2 : F)) - K = QuadExt.rad := by
    rw [hThreeQ]
    apply QuadExt.ext
    · exact sub_self (3 : F)
    · change (0 : F) - (-1) = 1; rw [sub_eq_add_neg, zero_add, neg_neg]
  have hDampPos : (0 : QuadExt F (2 : F)) < (3 : QuadExt F (2 : F)) - K := by
    rw [hDamp]; exact QuadExt.rad_pos
  have hKLt3 : K < (3 : QuadExt F (2 : F)) :=
    (sallen_key_routh_hurwitz_damping_criterion K).1.mp hDampPos
  have hSqRad2 : sq (QuadExt.rad : QuadExt F (2 : F)) = 2 :=
    QuadExt.sq_rad.trans hTwoQ.symm
  have hDampSq : sq ((3 : QuadExt F (2 : F)) - K) = 2 := by rw [hDamp, hSqRad2]
  have hOneLtK : (1 : QuadExt F (2 : F)) < K := by
    have hRadLt2 : (QuadExt.rad : QuadExt F (2 : F)) < 2 := by
      apply shared_548_lt_of_sq_lt_sq_nonneg (le_of_lt (two_pos (F := QuadExt F (2 : F))))
      rw [hSqRad2]
      have hSq2 : sq (2 : QuadExt F (2 : F)) = 2 + 2 := by
        unfold sq; change (2 : QuadExt F (2 : F)) * (1 + 1) = 2 + 2; rw [mul_add, mul_one]
      rw [hSq2]
      have h2pos := OrderedField.add_lt_add_left (two_pos (F := QuadExt F (2 : F))) (2 : QuadExt F (2 : F))
      rwa [add_zero] at h2pos
    have hDiff : K - (1 : QuadExt F (2 : F)) = (2 : QuadExt F (2 : F)) - QuadExt.rad := by
      apply QuadExt.ext
      · change (3 : F) - 1 = 2 - 0; rw [sub_zero]; exact add_sub_cancel (2 : F) 1
      · change (-1 : F) - 0 = (0 + 0) - 1; rw [sub_zero, add_zero, sub_eq_add_neg, zero_add]
    apply lt_of_sub_pos; rw [hDiff]; exact sub_pos_of_lt hRadLt2
  have hQ : (1 : QuadExt F (2 : F)) / ((3 : QuadExt F (2 : F)) - K) = QuadExt.rad / 2 := by
    rw [hDamp]
    have hRadNe : (QuadExt.rad : QuadExt F (2 : F)) ≠ 0 := ne_of_gt QuadExt.rad_pos
    apply eq_of_mul_right_cancel hRadNe
    rw [div_mul_cancel (1 : QuadExt F (2 : F)) hRadNe]
    apply Eq.symm
    calc ((QuadExt.rad : QuadExt F (2 : F)) / 2) * QuadExt.rad
      _ = (QuadExt.rad * inv (2 : QuadExt F (2 : F))) * QuadExt.rad := rfl
      _ = (QuadExt.rad * QuadExt.rad) * inv (2 : QuadExt F (2 : F)) := by
        rw [mul_assoc QuadExt.rad (inv 2) QuadExt.rad,
            mul_comm (inv (2 : QuadExt F (2 : F))) QuadExt.rad, ← mul_assoc]
      _ = (2 : QuadExt F (2 : F)) * inv 2 := by
        change sq (QuadExt.rad : QuadExt F (2 : F)) * inv 2 = 2 * inv 2; rw [hSqRad2]
      _ = 1 := mul_inv_cancel (two_ne_zero (F := QuadExt F (2 : F)))
  have hButterworthEq : ∀ omega : QuadExt F (2 : F),
      sq (1 - sq omega) + sq ((3 : QuadExt F (2 : F)) - K) * sq omega = 1 + sq (sq omega) := by
    intro omega
    rw [(sallen_key_routh_hurwitz_damping_criterion K).2.2 omega,
        hDampSq, sub_self (2 : QuadExt F (2 : F)), zero_mul, add_zero]
  have hButterworthFull : ∀ omega : QuadExt F (2 : F),
      sq (1 - sq omega) + sq ((3 : QuadExt F (2 : F)) - K) * sq omega = 1 + sq (sq omega) ∧
      (0 : QuadExt F (2 : F)) < 1 + sq (sq omega) ∧
      (1 : QuadExt F (2 : F)) /
          (sq (1 - sq omega) + sq ((3 : QuadExt F (2 : F)) - K) * sq omega) =
        (1 : QuadExt F (2 : F)) / (1 + sq (sq omega)) := by
    intro omega
    have hEq := hButterworthEq omega
    have hPos : (0 : QuadExt F (2 : F)) < 1 + sq (sq omega) :=
      add_pos_of_pos_of_nonneg OrderedField.zero_lt_one (sq_nonneg (sq omega))
    refine ⟨hEq, hPos, ?_⟩; rw [hEq]
  have hHalfPower :
      (1 : QuadExt F (2 : F)) /
        (sq (1 - sq (1 : QuadExt F (2 : F))) +
          sq ((3 : QuadExt F (2 : F)) - K) * sq (1 : QuadExt F (2 : F))) =
      (1 : QuadExt F (2 : F)) / 2 := by
    rw [hButterworthEq 1]
    have hSq1 : sq (1 : QuadExt F (2 : F)) = 1 := one_mul 1
    rw [hSq1, hSq1]; rfl
  have hUnique : ∀ K' : QuadExt F (2 : F),
      K' < 3 →
      (∀ omega : QuadExt F (2 : F),
        sq (1 - sq omega) + sq ((3 : QuadExt F (2 : F)) - K') * sq omega = 1 + sq (sq omega)) →
      K' = K := by
    intro K' hK'Lt hFlat
    have hAt1 := hFlat 1
    rw [(sallen_key_routh_hurwitz_damping_criterion K').2.2 1] at hAt1
    have hSq1 : sq (1 : QuadExt F (2 : F)) = 1 := one_mul 1
    rw [hSq1, mul_one] at hAt1
    have hDiffZero : sq ((3 : QuadExt F (2 : F)) - K') - 2 = 0 :=
      add_left_cancel (a := (1 : QuadExt F (2 : F)) + sq 1) (hAt1.trans (add_zero _).symm)
    have hSqEq : sq ((3 : QuadExt F (2 : F)) - K') = sq (QuadExt.rad : QuadExt F (2 : F)) :=
      (sub_eq_zero_iff.mp hDiffZero).trans hSqRad2.symm
    have hDamp'Pos : (0 : QuadExt F (2 : F)) < (3 : QuadExt F (2 : F)) - K' :=
      (sallen_key_routh_hurwitz_damping_criterion K').1.mpr hK'Lt
    have hDamp'Eq : (3 : QuadExt F (2 : F)) - K' = QuadExt.rad := by
      cases OrderedField.lt_trichotomy ((3 : QuadExt F (2 : F)) - K') QuadExt.rad with
      | inl hlt =>
        have hSqLt := shared_401_sq_strict_mono_pos (le_of_lt hDamp'Pos) hlt
        rw [hSqEq] at hSqLt; exact False.elim (OrderedField.lt_irrefl _ hSqLt)
      | inr hor =>
        cases hor with
        | inl heq => exact heq
        | inr hgt =>
          have hSqGt := shared_401_sq_strict_mono_pos (le_of_lt QuadExt.rad_pos) hgt
          rw [hSqEq] at hSqGt; exact False.elim (OrderedField.lt_irrefl _ hSqGt)
    have hSubEq : (3 : QuadExt F (2 : F)) - K' = (3 : QuadExt F (2 : F)) - K :=
      hDamp'Eq.trans hDamp.symm
    have hNegEq : -K' = -K := by
      apply add_left_cancel (a := (3 : QuadExt F (2 : F)))
      rw [← sub_eq_add_neg, ← sub_eq_add_neg]; exact hSubEq
    exact (neg_neg K').symm.trans ((congrArg Neg.neg hNegEq).trans (neg_neg K))
  exact ⟨hNoBase, hDamp, ⟨hDampPos, hOneLtK, hKLt3⟩, ⟨hDampSq, hQ⟩,
    hButterworthFull, hHalfPower, hUnique⟩

end ZobelTwinTAndSallenKeyFoundations

end TurnkeyPcba

/-! ## Part 4: Synchronous Buck Effective `R_DS(on)` Enclosure & AM-GM Peak-Efficiency Load Current -/

section SynchronousBuckPowerStageOptimization

universe u

variable {F : Type u} [OrderedField F]

/-- Synchronous buck duty-cycle weighted effective MOSFET on-resistance convex enclosure. -/
theorem sync_buck_effective_rdson_convex_enclosure
    [DecidableRel (fun a b : F => a < b)]
    {V_in V_out : F} (R_hs R_ls : F)
    (hVin : (0 : F) < V_in)
    (hVout_nn : (0 : F) ≤ V_out)
    (hVout_le : V_out ≤ V_in) :
    let D := V_out / V_in
    let R_eff := D * R_hs + (1 - D) * R_ls
    (0 : F) ≤ D ∧
    D ≤ 1 ∧
    R_eff = (R_hs * V_out + R_ls * (V_in - V_out)) / V_in ∧
    R_eff = R_ls + D * (R_hs - R_ls) ∧
    minF R_hs R_ls ≤ R_eff ∧
    R_eff ≤ maxF R_hs R_ls := by
  intro D R_eff
  have hVin_ne : V_in ≠ 0 := ne_of_gt hVin
  have hD_nn : (0 : F) ≤ D := by
    show (0 : F) ≤ V_out / V_in; rw [div_eq_mul_inv]
    exact mul_nonneg hVout_nn (le_of_lt (inv_pos hVin))
  have hD_le1 : D ≤ 1 := by
    apply (efuse_div_le_iff_of_pos hVin).mpr; rw [one_mul]; exact hVout_le
  have h1mD_nn : (0 : F) ≤ 1 - D := hyst_sub_nonneg_iff.mpr hD_le1
  have h_rail_eq : R_eff = (R_hs * V_out + R_ls * (V_in - V_out)) / V_in := by
    apply (eq_div_iff_mul_eq hVin_ne).mpr
    have hVD : V_in * D = V_out := mul_div_cancel_left V_out hVin_ne
    have hV1mD : V_in * (1 - D) = V_in - V_out := by rw [mul_sub, mul_one, hVD]
    calc V_in * (D * R_hs + (1 - D) * R_ls)
      _ = (V_in * D) * R_hs + (V_in * (1 - D)) * R_ls := by
          rw [mul_add, ← mul_assoc V_in D R_hs, ← mul_assoc V_in (1 - D) R_ls]
      _ = V_out * R_hs + (V_in - V_out) * R_ls := by rw [hVD, hV1mD]
      _ = R_hs * V_out + R_ls * (V_in - V_out) := by
          rw [mul_comm V_out R_hs, mul_comm (V_in - V_out) R_ls]
  have h_affine_eq : R_eff = R_ls + D * (R_hs - R_ls) := by
    show D * R_hs + (1 - D) * R_ls = R_ls + D * (R_hs - R_ls)
    calc D * R_hs + (1 - D) * R_ls
      _ = D * R_hs + (R_ls - D * R_ls) := by rw [sub_mul 1 D R_ls, one_mul]
      _ = R_ls + (D * R_hs - D * R_ls) := by
          rw [sub_eq_add_neg R_ls (D * R_ls),
              ← add_assoc (D * R_hs) R_ls (-(D * R_ls)),
              add_comm (D * R_hs) R_ls,
              add_assoc R_ls (D * R_hs) (-(D * R_ls)),
              ← sub_eq_add_neg (D * R_hs) (D * R_ls)]
      _ = R_ls + D * (R_hs - R_ls) := by rw [← mul_sub D R_hs R_ls]
  have h_part_unity : ∀ R : F, D * R + (1 - D) * R = R := by
    intro R; rw [← add_mul D (1 - D) R, add_comm D (1 - D), sub_add_cancel 1 D, one_mul]
  have h_min_le : minF R_hs R_ls ≤ R_eff := by
    rw [← h_part_unity (minF R_hs R_ls)]
    exact hyst_add_le_add
      (ord_mul_le_mul_of_nonneg_left (hyst_minF_le_left R_hs R_ls) hD_nn)
      (ord_mul_le_mul_of_nonneg_left (hyst_minF_le_right R_hs R_ls) h1mD_nn)
  have h_le_max : R_eff ≤ maxF R_hs R_ls := by
    rw [← h_part_unity (maxF R_hs R_ls)]
    exact hyst_add_le_add
      (ord_mul_le_mul_of_nonneg_left (hyst_le_maxF_left R_hs R_ls) hD_nn)
      (ord_mul_le_mul_of_nonneg_left (hyst_le_maxF_right R_hs R_ls) h1mD_nn)
  exact ⟨hD_nn, hD_le1, h_rail_eq, h_affine_eq, h_min_le, h_le_max⟩

/-- Synchronous buck AM-GM per-ampere loss envelope and optimal load-current equipartition. -/
theorem sync_buck_loss_am_gm_optimal_load_current
    {P_fixed R_eff B I : F}
    (hR : (0 : F) < R_eff)
    (hB : (0 : F) ≤ B)
    (hB_sq : sq B = P_fixed * R_eff)
    (hI : (0 : F) < I) :
    let P_cond := R_eff * sq I
    let P_loss := P_fixed + P_cond
    P_loss / I - 2 * B = sq (R_eff * I - B) / (R_eff * I) ∧
    2 * B ≤ P_loss / I ∧
    (P_loss / I = 2 * B ↔ P_cond = P_fixed) ∧
    (P_cond ≠ P_fixed → 2 * B < P_loss / I) := by
  intro P_cond P_loss
  have hR_ne : R_eff ≠ 0 := ne_of_gt hR
  have hI_ne : I ≠ 0 := ne_of_gt hI
  have hRI_pos : (0 : F) < R_eff * I := OrderedField.mul_pos hR hI
  have hRI_ne : R_eff * I ≠ 0 := ne_of_gt hRI_pos
  have h_sq_ri : sq (R_eff * I) = P_cond * R_eff := by
    show (R_eff * I) * (R_eff * I) = (R_eff * (I * I)) * R_eff
    rw [mul_mul_mul_comm R_eff I R_eff I,
        mul_comm (R_eff * R_eff) (I * I),
        ← mul_assoc (I * I) R_eff R_eff,
        mul_comm (I * I) R_eff]
  have h_sq_id : P_loss / I - 2 * B = sq (R_eff * I - B) / (R_eff * I) := by
    apply (eq_div_iff_mul_eq hRI_ne).mpr
    have h_term1 : (R_eff * I) * (P_loss / I) = sq (R_eff * I) + sq B := by
      calc (R_eff * I) * (P_loss / I)
        _ = R_eff * (I * (P_loss / I)) := mul_assoc R_eff I (P_loss / I)
        _ = R_eff * (P_fixed + P_cond) := by rw [mul_div_cancel_left P_loss hI_ne]
        _ = P_fixed * R_eff + P_cond * R_eff := by
            rw [mul_add, mul_comm R_eff P_fixed, mul_comm R_eff P_cond]
        _ = sq B + sq (R_eff * I) := by rw [← hB_sq, ← h_sq_ri]
        _ = sq (R_eff * I) + sq B := add_comm (sq B) (sq (R_eff * I))
    have h_term2 : (R_eff * I) * (2 * B) = 2 * ((R_eff * I) * B) := by
      rw [← mul_assoc (R_eff * I) 2 B, mul_comm (R_eff * I) 2, mul_assoc 2 (R_eff * I) B]
    calc (R_eff * I) * (P_loss / I - 2 * B)
      _ = (R_eff * I) * (P_loss / I) - (R_eff * I) * (2 * B) := mul_sub _ _ _
      _ = (sq (R_eff * I) + sq B) - 2 * ((R_eff * I) * B) := by rw [h_term1, h_term2]
      _ = (sq (R_eff * I) - 2 * ((R_eff * I) * B)) + sq B := by
          rw [sub_eq_add_neg (sq (R_eff * I) + sq B) _,
              add_assoc (sq (R_eff * I)) (sq B) _,
              add_comm (sq B) _,
              ← add_assoc (sq (R_eff * I)) _ (sq B),
              ← sub_eq_add_neg]
      _ = sq (R_eff * I - B) := (shared_917_sq_sub_expand (R_eff * I) B).symm
  have h_ge : 2 * B ≤ P_loss / I := by
    apply hyst_sub_nonneg_iff.mp
    rw [h_sq_id, div_eq_mul_inv]
    exact mul_nonneg (sq_nonneg (R_eff * I - B)) (le_of_lt (inv_pos hRI_pos))
  have h_iff : P_loss / I = 2 * B ↔ P_cond = P_fixed := by
    constructor
    · intro h_eq
      have h_sub0 : P_loss / I - 2 * B = 0 := sub_eq_zero_iff.mpr h_eq
      rw [h_sq_id] at h_sub0
      have h_sq0 : sq (R_eff * I - B) = 0 := by
        calc sq (R_eff * I - B)
          _ = (R_eff * I) * (sq (R_eff * I - B) / (R_eff * I)) :=
              (mul_div_cancel_left _ hRI_ne).symm
          _ = (R_eff * I) * 0 := by rw [h_sub0]
          _ = 0 := mul_zero _
      have h_rib : R_eff * I = B :=
        sub_eq_zero_iff.mp (shared_847_p177f1_eq_zero_of_sq_eq_zero h_sq0)
      have h_pr_eq : P_cond * R_eff = P_fixed * R_eff := by rw [← h_sq_ri, h_rib, hB_sq]
      exact eq_of_mul_right_cancel hR_ne h_pr_eq
    · intro h_peq
      have h_sq_eq : sq (R_eff * I) = sq B := by rw [h_sq_ri, h_peq, ← hB_sq]
      have h_prod0 : (R_eff * I - B) * (R_eff * I + B) = 0 := by
        rw [← shared_528_p09_diff_of_sq (R_eff * I) B, h_sq_eq, sub_self]
      have h_sum_pos : (0 : F) < R_eff * I + B := add_pos_of_pos_of_nonneg hRI_pos hB
      have h_diff0 : R_eff * I - B = 0 := by
        apply eq_of_mul_right_cancel (ne_of_gt h_sum_pos); rw [h_prod0, zero_mul]
      have h_sub0 : P_loss / I - 2 * B = 0 := by
        rw [h_sq_id, h_diff0]; show ((0 : F) * 0) / (R_eff * I) = 0
        rw [mul_zero, div_eq_mul_inv, zero_mul]
      exact sub_eq_zero_iff.mp h_sub0
  have h_strict : P_cond ≠ P_fixed → 2 * B < P_loss / I := by
    intro hne
    cases (le_iff_lt_or_eq (2 * B) (P_loss / I)).mp h_ge with
    | inl hlt => exact hlt
    | inr heq => exact False.elim (hne (h_iff.mp heq.symm))
  exact ⟨h_sq_id, h_ge, h_iff, h_strict⟩

/-- Synchronous buck power-stage converter efficiency optimization and loss-envelope theorem. -/
theorem sync_buck_power_stage_efficiency_optimization
    [DecidableRel (fun a b : F => a < b)]
    {V_in V_out R_hs R_ls P_fixed B I : F}
    (hVout : (0 : F) < V_out)
    (hVout_le : V_out ≤ V_in)
    (hRhs : (0 : F) < R_hs)
    (hRls : (0 : F) < R_ls)
    (hB : (0 : F) ≤ B)
    (hB_sq : sq B = P_fixed * ((V_out / V_in) * R_hs + (1 - V_out / V_in) * R_ls))
    (hI : (0 : F) < I) :
    let D := V_out / V_in
    let R_eff := D * R_hs + (1 - D) * R_ls
    let P_cond := R_eff * sq I
    let P_loss := P_fixed + P_cond
    let eta := (V_out * I) / (V_out * I + P_loss)
    let eta_peak := V_out / (V_out + 2 * B)
    eta = V_out / (V_out + P_loss / I) ∧
    P_fixed + minF R_hs R_ls * sq I ≤ P_loss ∧
    P_loss ≤ P_fixed + maxF R_hs R_ls * sq I ∧
    eta_peak - eta =
      (V_out * sq (R_eff * I - B)) /
        ((R_eff * I) * ((V_out + 2 * B) * (V_out + P_loss / I))) ∧
    eta ≤ eta_peak ∧
    (eta = eta_peak ↔ P_cond = P_fixed) ∧
    (P_cond ≠ P_fixed → eta < eta_peak) := by
  intro D R_eff P_cond P_loss eta eta_peak
  have hVin : (0 : F) < V_in := by
    cases (le_iff_lt_or_eq V_out V_in).mp hVout_le with
    | inl hlt => exact OrderedField.lt_trans hVout hlt
    | inr heq => rw [← heq]; exact hVout
  have hRdson :=
    sync_buck_effective_rdson_convex_enclosure R_hs R_ls hVin (le_of_lt hVout) hVout_le
  have hMin_le : minF R_hs R_ls ≤ R_eff := hRdson.2.2.2.2.1
  have hLe_max : R_eff ≤ maxF R_hs R_ls := hRdson.2.2.2.2.2
  have hMin_pos : (0 : F) < minF R_hs R_ls := by
    unfold minF
    cases (inferInstance : Decidable (R_ls < R_hs)) with
    | isTrue h => rw [if_pos h]; exact hRls
    | isFalse h => rw [if_neg h]; exact hRhs
  have hReff_pos : (0 : F) < R_eff := by
    cases (le_iff_lt_or_eq (minF R_hs R_ls) R_eff).mp hMin_le with
    | inl hlt => exact OrderedField.lt_trans hMin_pos hlt
    | inr heq => rw [← heq]; exact hMin_pos
  have hAmGm :=
    sync_buck_loss_am_gm_optimal_load_current hReff_pos hB hB_sq hI
  have h_drop_diff : P_loss / I - 2 * B = sq (R_eff * I - B) / (R_eff * I) := hAmGm.1
  have h_drop_ge : 2 * B ≤ P_loss / I := hAmGm.2.1
  have h_drop_iff : P_loss / I = 2 * B ↔ P_cond = P_fixed := hAmGm.2.2.1
  have hI_ne : I ≠ 0 := ne_of_gt hI
  have hRI_pos : (0 : F) < R_eff * I := OrderedField.mul_pos hReff_pos hI
  have hRI_ne : R_eff * I ≠ 0 := ne_of_gt hRI_pos
  have h2B_nn : (0 : F) ≤ 2 * B := mul_nonneg (le_of_lt two_pos) hB
  have hDenPeak_pos : (0 : F) < V_out + 2 * B := add_pos_of_pos_of_nonneg hVout h2B_nn
  have hDenPeak_ne : V_out + 2 * B ≠ 0 := ne_of_gt hDenPeak_pos
  have hDrop_nn : (0 : F) ≤ P_loss / I := hyst_le_trans h2B_nn h_drop_ge
  have hDenEta_pos : (0 : F) < V_out + P_loss / I := add_pos_of_pos_of_nonneg hVout hDrop_nn
  have hDenEta_ne : V_out + P_loss / I ≠ 0 := ne_of_gt hDenEta_pos
  have h_eta_eq : eta = V_out / (V_out + P_loss / I) := by
    have h_num : V_out * I = I * V_out := mul_comm V_out I
    have h_den : I * V_out + P_loss = I * (V_out + P_loss / I) := by
      rw [mul_add, mul_div_cancel_left P_loss hI_ne]
    show (V_out * I) / (V_out * I + P_loss) = V_out / (V_out + P_loss / I)
    rw [h_num, h_den]
    exact shared_215_mul_div_mul_left V_out (V_out + P_loss / I) hI_ne hDenEta_ne
  have h_loss_lo : P_fixed + minF R_hs R_ls * sq I ≤ P_loss := by
    have h_mul : minF R_hs R_ls * sq I ≤ R_eff * sq I := by
      rw [mul_comm (minF R_hs R_ls) (sq I), mul_comm R_eff (sq I)]
      exact ord_mul_le_mul_of_nonneg_left hMin_le (sq_nonneg I)
    exact hyst_add_le_add (le_refl P_fixed) h_mul
  have h_loss_hi : P_loss ≤ P_fixed + maxF R_hs R_ls * sq I := by
    have h_mul : R_eff * sq I ≤ maxF R_hs R_ls * sq I := by
      rw [mul_comm R_eff (sq I), mul_comm (maxF R_hs R_ls) (sq I)]
      exact ord_mul_le_mul_of_nonneg_left hLe_max (sq_nonneg I)
    exact hyst_add_le_add (le_refl P_fixed) h_mul
  have hDenProd_pos : (0 : F) < (V_out + 2 * B) * (V_out + P_loss / I) :=
    OrderedField.mul_pos hDenPeak_pos hDenEta_pos
  have hDenProd_ne : (V_out + 2 * B) * (V_out + P_loss / I) ≠ 0 := ne_of_gt hDenProd_pos
  have h_eff_step :
      eta_peak - eta =
        (V_out * (P_loss / I - 2 * B)) / ((V_out + 2 * B) * (V_out + P_loss / I)) := by
    show V_out / (V_out + 2 * B) - eta = _
    rw [h_eta_eq, shared_999_p185g_div_sub_div hDenPeak_ne hDenEta_ne,
        ← mul_sub V_out (V_out + P_loss / I) (V_out + 2 * B),
        shared_151_nof_add_sub_add_left V_out (P_loss / I) (2 * B)]
  have h_eff_diff :
      eta_peak - eta =
        (V_out * sq (R_eff * I - B)) /
          ((R_eff * I) * ((V_out + 2 * B) * (V_out + P_loss / I))) := by
    rw [h_eff_step, h_drop_diff,
        shared_403_p02_mul_div_assoc V_out (sq (R_eff * I - B)) (R_eff * I),
        shared_79_div_div (V_out * sq (R_eff * I - B)) hRI_ne hDenProd_ne]
  have hFullDen_pos : (0 : F) < (R_eff * I) * ((V_out + 2 * B) * (V_out + P_loss / I)) :=
    OrderedField.mul_pos hRI_pos hDenProd_pos
  have h_eta_le : eta ≤ eta_peak := by
    apply hyst_sub_nonneg_iff.mp
    rw [h_eff_diff, div_eq_mul_inv]
    exact mul_nonneg
      (mul_nonneg (le_of_lt hVout) (sq_nonneg (R_eff * I - B)))
      (le_of_lt (inv_pos hFullDen_pos))
  have h_eta_iff : eta = eta_peak ↔ P_cond = P_fixed := by
    constructor
    · intro h_eq
      have h_sub0 : eta_peak - eta = 0 := sub_eq_zero_iff.mpr h_eq.symm
      rw [h_eff_step] at h_sub0
      have h_num0 : V_out * (P_loss / I - 2 * B) = 0 := by
        calc V_out * (P_loss / I - 2 * B)
          _ = ((V_out + 2 * B) * (V_out + P_loss / I)) *
                ((V_out * (P_loss / I - 2 * B)) / ((V_out + 2 * B) * (V_out + P_loss / I))) :=
              (mul_div_cancel_left _ hDenProd_ne).symm
          _ = ((V_out + 2 * B) * (V_out + P_loss / I)) * 0 := by rw [h_sub0]
          _ = 0 := mul_zero _
      have h_drop0 : P_loss / I - 2 * B = 0 := by
        apply ord_mul_left_cancel (ne_of_gt hVout); rw [h_num0, mul_zero]
      exact h_drop_iff.mp (sub_eq_zero_iff.mp h_drop0)
    · intro h_peq
      have h_drop_eq : P_loss / I = 2 * B := h_drop_iff.mpr h_peq
      have h_sub0 : eta_peak - eta = 0 := by
        rw [h_eff_step, sub_eq_zero_iff.mpr h_drop_eq, mul_zero, div_eq_mul_inv, zero_mul]
      exact (sub_eq_zero_iff.mp h_sub0).symm
  have h_eta_strict : P_cond ≠ P_fixed → eta < eta_peak := by
    intro hne
    cases (le_iff_lt_or_eq eta eta_peak).mp h_eta_le with
    | inl hlt => exact hlt
    | inr heq => exact False.elim (hne (h_eta_iff.mp heq))
  exact ⟨h_eta_eq, h_loss_lo, h_loss_hi, h_eff_diff, h_eta_le, h_eta_iff, h_eta_strict⟩

end SynchronousBuckPowerStageOptimization


end AxiomaticCircuits
