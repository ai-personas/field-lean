import FieldLean.UniversalMath
import FieldLean.Waves.W04

set_option autoImplicit false

namespace AxiomaticCircuits

universe u

/-!
================================================================================
BRIDGE B04 (`FieldLean.Bridges.B04_EnergyQuantumGraph`):
ONSAGER TRANSDUCERS IN `OpenPortECat`, UNIVERSAL RING WHEATSTONE DETERMINANT
NULLITY, AND BRAESS PARADOX BRIDGE (`Modules M85–M108` ↔ `UniversalMath`)
================================================================================
-/

/-- Universal 2×2 Onsager / Wheatstone cross-product nullity `G1 * G4 - G2 * G3`
    over ANY `m177_CommRingCore R` (`ZPair`, `GF5`, `ComplexExt F`, `OrderedField F`). -/
def b04_ringWheatstoneCross {R : Type u} (C : m177_CommRingCore R)
    (G1 G2 G3 G4 : R) : R :=
  C.sub (C.mul G1 G4) (C.mul G2 G3)

/-- **Theorem B04.1 (`b04_universal_ring_wheatstone_balance_iff`)**:
    Over ANY `m177_CommRingCore R`, the Wheatstone bridge cross-defect vanishes
    (`G1 * G4 - G2 * G3 = 0`) iff `G1 * G4 = G2 * G3`, uniting `M97` Wheatstone balance
    across integer, `GF5`, `ComplexExt F` AC impedance bridges, and `OrderedField F`! -/
theorem b04_universal_ring_wheatstone_balance_iff
    {R : Type u} (C : m177_CommRingCore R) (G1 G2 G3 G4 : R) :
    b04_ringWheatstoneCross C G1 G2 G3 G4 = C.zero ↔
      C.mul G1 G4 = C.mul G2 G3 := by
  unfold b04_ringWheatstoneCross
  constructor
  · intro h
    rw [C.sub_def] at h
    have h1 := congrArg (fun t => C.add t (C.mul G2 G3)) h
    dsimp at h1
    rw [C.add_assoc, C.neg_add_cancel, C.add_zero, C.zero_add] at h1
    exact h1
  · intro h
    rw [h, C.sub_def, C.add_neg_cancel]

/-- Categorical 1-port->1-port Onsager electrokinetic transducer morphism in `m177_ExtOpenPortRel K 1 1`
    mapping hydraulic `(ΔP, J_vol)` port to electrical `(-V, I_ion)` port over `[NonOrderedField K]`. -/
def b04_onsagerTransducerPort {K : Type u} [NonOrderedField K] (Lpp Lpe Lep Lee : K) :
    m177_ExtOpenPortRel K 1 1 where
  toRel :=
    { rel := fun pIn fIn vOut iOut =>
        let idx : Fin 1 := ⟨0, Nat.lt_succ_self 0⟩
        fIn idx = Lpp * pIn idx + Lpe * vOut idx ∧
        iOut idx = Lep * pIn idx + Lee * vOut idx }
  ext_congr := fun hp1 hf1 hv2 hi2 ⟨h1, h2⟩ => by
    let idx : Fin 1 := ⟨0, Nat.lt_succ_self 0⟩
    refine ⟨?_, ?_⟩
    · rw [← hf1 idx, ← hp1 idx, ← hv2 idx]; exact h1
    · rw [← hi2 idx, ← hp1 idx, ← hv2 idx]; exact h2

/-- **Theorem B04.2 (`b04_w04_onsager_wheatstone_and_braess_categorical_bridge`)**:
    Connects `W04a` `M85` Onsager electrokinetic positivity & sealed equilibrium No-Go
    and `W04` `M97` Wheatstone bridge & linear transfer-current Braess paradox directly
    into `FieldLean.UniversalMath` across `GF5`, `ComplexExt F`, and `OrderedField F`! -/
theorem b04_w04_onsager_wheatstone_and_braess_categorical_bridge
    {F : Type u} [OrderedField F]
    (cell : m85_OnsagerNanopore F) (hv : m85_ValidOnsagerNanopore cell)
    (dP V : F)
    {V_s R_s R_target G_base G_new : F}
    (hVs : (0 : F) < V_s) (hRs : (0 : F) < R_s) (hRt : (0 : F) < R_target)
    (hGb : (0 : F) ≤ G_base) (hGn : (0 : F) < G_new) :
    ((0 : F) ≤ dP * (cell.L_pp * dP + cell.L_pe * (-V)) +
               (-V) * (cell.L_ep * dP + cell.L_ee * (-V))) ∧
    (m97_linearDividerTargetPower V_s R_s R_target G_base G_new <
     m97_linearDividerTargetPower V_s R_s R_target G_base 0) ∧
    (b04_ringWheatstoneCross univGF5CommRingCore GF5.z2 GF5.z3 GF5.z4 GF5.z1 = GF5.z0) ∧
    ((b04_onsagerTransducerPort cell.L_pp cell.L_pe cell.L_ep cell.L_ee).toRel.rel
      (fun _ => dP) (fun _ => cell.L_pp * dP + cell.L_pe * (-V))
      (fun _ => -V) (fun _ => cell.L_ep * dP + cell.L_ee * (-V))) :=
  ⟨(invented_m85_onsager_electrokinetic_coupled_transport_and_positivity cell hv dP V).2.1,
   (invented_m97_purely_linear_transfer_current_braess_paradox hVs hRs hRt hGb hGn).2.2.2,
   rfl,
   ⟨rfl, rfl⟩⟩

/-- **Theorem B04.3 (`b04_coupled_wheatstone_onsager_reciprocity_balance`)**:
    Shared-variable cross-domain coupling uniting `M85` Onsager electrokinetic transport
    with `M97` universal ring Wheatstone balance over the exact same matrix entries
    `(cell.L_pp, cell.L_pe, cell.L_ep, cell.L_ee)` and port state `(dP, -V)`:
    1. `(dP, fIn)` and `(-V, iOut)` belong to `b04_onsagerTransducerPort` with nonnegative
       Onsager entropy production `0 ≤ dP * fIn + (-V) * iOut`;
    2. The Wheatstone cross-defect `b04_ringWheatstoneCross` on `(cell.L_pp, cell.L_pe, cell.L_ep, cell.L_ee)`
       vanishes iff `cell.L_pp * cell.L_ee = cell.L_pe * cell.L_ep` (degenerate Onsager determinant)! -/
theorem b04_coupled_wheatstone_onsager_reciprocity_balance
    {F : Type u} [OrderedField F]
    (cell : m85_OnsagerNanopore F) (hv : m85_ValidOnsagerNanopore cell)
    (dP V : F) :
    let fIn := cell.L_pp * dP + cell.L_pe * (-V)
    let iOut := cell.L_ep * dP + cell.L_ee * (-V)
    (b04_onsagerTransducerPort cell.L_pp cell.L_pe cell.L_ep cell.L_ee).toRel.rel
      (fun _ => dP) (fun _ => fIn) (fun _ => -V) (fun _ => iOut) ∧
    ((0 : F) ≤ dP * fIn + (-V) * iOut) ∧
    (b04_ringWheatstoneCross (univOrderedCommRingCore F)
      cell.L_pp cell.L_pe cell.L_ep cell.L_ee = 0 ↔
      cell.L_pp * cell.L_ee = cell.L_pe * cell.L_ep) :=
  ⟨⟨rfl, rfl⟩,
   (invented_m85_onsager_electrokinetic_coupled_transport_and_positivity cell hv dP V).2.1,
   b04_universal_ring_wheatstone_balance_iff (univOrderedCommRingCore F)
     cell.L_pp cell.L_pe cell.L_ep cell.L_ee⟩

/-! ### 4. Rayleigh Conductance Monotonicity of Effective Bridge Conductance -/

/-- Dirichlet dissipation energy of a 4-branch Wheatstone bridge with outer conductances
    `(G1, G2, G3, G4)`, cross-bridge conductance `Gb`, source voltage `Vs`, and internal
    node potentials `(vA, vB)`. -/
def b04_bridgeDirichletEnergy {F : Type u} [OrderedField F]
    (G1 G2 G3 G4 Gb Vs vA vB : F) : F :=
  (G1 * sq (Vs - vA) + G2 * sq vA + G3 * sq (Vs - vB) + G4 * sq vB) +
  Gb * sq (vA - vB)

/-- Series-combined conductance `G_ser(G1, G2) = (G1 * G2) / (G1 + G2)`. -/
def b04_seriesCond {F : Type u} [OrderedField F] (G1 G2 : F) : F :=
  (G1 * G2) / (G1 + G2)

/-- **Theorem B04.4 (`b04_rayleigh_conductance_monotonicity_effective_bridge`)**:
    1. **Dirichlet Rayleigh monotonicity**: For any fixed potentials `(Vs, vA, vB)` and
       cross-bridge conductances `Gb1 ≤ Gb2`, `bridgeDirichletEnergy` is monotonically
       non-decreasing (`E(Gb1) ≤ E(Gb2)`) with exact increment `(Gb2 - Gb1) * (vA - vB)²`.
    2. **Strict increase off balance**: If `Gb1 < Gb2` and `vA ≠ vB`, then `E(Gb1) < E(Gb2)`.
    3. **Balanced-bridge invariance**: If `vA = vB`, `E(Gb1) = E(Gb2)` regardless of `Gb1, Gb2`.
    4. **Series-path effective conductance monotonicity**: For `0 < G1`, `0 < G2`, `G2 ≤ G2'`,
       `b04_seriesCond G1 G2 ≤ b04_seriesCond G1 G2'`. -/
theorem b04_rayleigh_conductance_monotonicity_effective_bridge
    {F : Type u} [OrderedField F]
    (G1 G2 G3 G4 Gb1 Gb2 Vs vA vB : F)
    (hGb : Gb1 ≤ Gb2)
    (hG1_pos : (0 : F) < G1) (hG2_pos : (0 : F) < G2) (hG2_le : G2 ≤ Gb2) :
    let E1 := b04_bridgeDirichletEnergy G1 G2 G3 G4 Gb1 Vs vA vB
    let E2 := b04_bridgeDirichletEnergy G1 G2 G3 G4 Gb2 Vs vA vB
    (E2 - E1 = (Gb2 - Gb1) * sq (vA - vB)) ∧
    (E1 ≤ E2) ∧
    (Gb1 < Gb2 → vA ≠ vB → E1 < E2) ∧
    (vA = vB → E1 = E2) ∧
    (b04_seriesCond G1 G2 ≤ b04_seriesCond G1 Gb2) := by
  intro E1 E2
  have h_diff : E2 - E1 = (Gb2 - Gb1) * sq (vA - vB) := by
    dsimp [E1, E2, b04_bridgeDirichletEnergy]
    let base := G1 * sq (Vs - vA) + G2 * sq vA + G3 * sq (Vs - vB) + G4 * sq vB
    change (base + Gb2 * sq (vA - vB)) - (base + Gb1 * sq (vA - vB)) = (Gb2 - Gb1) * sq (vA - vB)
    rw [sub_eq_add_neg, neg_add, add_assoc base,
        add_comm (Gb2 * sq (vA - vB)) (-base + -(Gb1 * sq (vA - vB))),
        add_assoc (-base) (-(Gb1 * sq (vA - vB))) (Gb2 * sq (vA - vB)),
        ← add_assoc base (-base), add_neg_cancel, zero_add,
        add_comm (-(Gb1 * sq (vA - vB))) (Gb2 * sq (vA - vB)),
        ← neg_mul, ← add_mul, ← sub_eq_add_neg]
  have h_le : E1 ≤ E2 := by
    apply hyst_sub_nonneg_iff.mp
    rw [h_diff]
    exact mul_nonneg (hyst_sub_nonneg_iff.mpr hGb) (sq_nonneg (vA - vB))
  have h_strict : Gb1 < Gb2 → vA ≠ vB → E1 < E2 := by
    intro hlt hne
    apply lt_of_sub_pos
    rw [h_diff]
    have h1 : (0 : F) < Gb2 - Gb1 := sub_pos_of_lt hlt
    have hsub_ne : vA - vB ≠ 0 := by
      intro hz
      apply hne
      calc vA = vA + 0 := (add_zero vA).symm
        _ = vA + (-vB + vB) := by rw [neg_add_cancel]
        _ = (vA + -vB) + vB := (add_assoc vA (-vB) vB).symm
        _ = (vA - vB) + vB := by rw [sub_eq_add_neg]
        _ = 0 + vB := by rw [hz]
        _ = vB := zero_add vB
    have h2 : (0 : F) < sq (vA - vB) := sq_pos_of_ne_zero hsub_ne
    have hm := mul_lt_mul_of_pos_left h2 h1
    rw [mul_zero] at hm
    exact hm
  have h_bal : vA = vB → E1 = E2 := by
    intro heq
    have hd : E2 - E1 = 0 := by
      rw [h_diff, heq, sub_self]
      unfold sq
      rw [mul_zero, mul_zero]
    calc E1 = 0 + E1 := (zero_add E1).symm
      _ = (E2 - E1) + E1 := by rw [hd]
      _ = E2 + (-E1 + E1) := by rw [sub_eq_add_neg, add_assoc]
      _ = E2 + 0 := by rw [neg_add_cancel]
      _ = E2 := add_zero E2
  have h_ser : b04_seriesCond G1 G2 ≤ b04_seriesCond G1 Gb2 := by
    have hGb2_pos : (0 : F) < Gb2 := by
      rcases (le_iff_lt_or_eq G2 Gb2).mp hG2_le with hlt | heq
      · exact OrderedField.lt_trans hG2_pos hlt
      · rwa [← heq]
    have hd1 : (0 : F) < G1 + G2 := add_pos hG1_pos hG2_pos
    have hd2 : (0 : F) < G1 + Gb2 := add_pos hG1_pos hGb2_pos
    have h_den_pos : (0 : F) < (G1 + G2) * (G1 + Gb2) := by
      have hm := mul_lt_mul_of_pos_left hd2 hd1
      rw [mul_zero] at hm
      exact hm
    have h_eq :
        b04_seriesCond G1 Gb2 - b04_seriesCond G1 G2 =
        (sq G1 * (Gb2 - G2)) / ((G1 + G2) * (G1 + Gb2)) := by
      unfold b04_seriesCond
      have hd1_ne : G1 + G2 ≠ 0 := ne_of_gt hd1
      have hd2_ne : G1 + Gb2 ≠ 0 := ne_of_gt hd2
      have h_num : (G1 * Gb2) * (G1 + G2) - (G1 * G2) * (G1 + Gb2) = sq G1 * (Gb2 - G2) := by
        rw [mul_add, mul_add, sub_eq_add_neg, neg_add]
        have hmid : G1 * Gb2 * G2 = G1 * G2 * Gb2 := by
          rw [mul_assoc, mul_comm Gb2 G2, ← mul_assoc]
        rw [hmid, add_comm (-(G1 * G2 * G1)) (-(G1 * G2 * Gb2)),
            add_assoc (G1 * Gb2 * G1) (G1 * G2 * Gb2),
            ← add_assoc (G1 * G2 * Gb2) (-(G1 * G2 * Gb2)),
            add_neg_cancel, zero_add]
        -- clean match
        have h1 : G1 * Gb2 * G1 = sq G1 * Gb2 := by
          unfold sq; rw [mul_assoc, mul_comm Gb2 G1, ← mul_assoc]
        have h2 : G1 * G2 * G1 = sq G1 * G2 := by
          unfold sq; rw [mul_assoc, mul_comm G2 G1, ← mul_assoc]
        rw [h1, h2, ← mul_neg, ← mul_add, ← sub_eq_add_neg]
      have hprod_ne : (G1 + G2) * (G1 + Gb2) ≠ 0 := ne_of_gt h_den_pos
      have h_inv_prod : inv ((G1 + G2) * (G1 + Gb2)) = inv (G1 + G2) * inv (G1 + Gb2) := by
        calc inv ((G1 + G2) * (G1 + Gb2))
            = inv ((G1 + G2) * (G1 + Gb2)) * 1 := (mul_one _).symm
          _ = inv ((G1 + G2) * (G1 + Gb2)) * ((G1 + G2) * inv (G1 + G2)) := by rw [mul_inv_cancel hd1_ne]
          _ = inv ((G1 + G2) * (G1 + Gb2)) * ((G1 + G2) * (inv (G1 + G2) * 1)) := by rw [mul_one]
          _ = inv ((G1 + G2) * (G1 + Gb2)) * ((G1 + G2) * (inv (G1 + G2) * ((G1 + Gb2) * inv (G1 + Gb2)))) := by
                rw [mul_inv_cancel hd2_ne]
          _ = inv ((G1 + G2) * (G1 + Gb2)) * (((G1 + G2) * (G1 + Gb2)) * (inv (G1 + G2) * inv (G1 + Gb2))) := by
                rw [← mul_assoc (inv (G1 + G2)) (G1 + Gb2) (inv (G1 + Gb2)),
                    mul_comm (inv (G1 + G2)) (G1 + Gb2),
                    mul_assoc (G1 + Gb2) (inv (G1 + G2)) (inv (G1 + Gb2)),
                    ← mul_assoc (G1 + G2) (G1 + Gb2)]
          _ = (inv ((G1 + G2) * (G1 + Gb2)) * ((G1 + G2) * (G1 + Gb2))) * (inv (G1 + G2) * inv (G1 + Gb2)) :=
                (mul_assoc _ _ _).symm
          _ = 1 * (inv (G1 + G2) * inv (G1 + Gb2)) := by rw [inv_mul_cancel hprod_ne]
          _ = inv (G1 + G2) * inv (G1 + Gb2) := one_mul _
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, sub_eq_add_neg]
      have hf1 : (G1 * Gb2) * (G1 + G2) * inv ((G1 + G2) * (G1 + Gb2)) = (G1 * Gb2) * inv (G1 + Gb2) := by
        rw [h_inv_prod, mul_assoc (G1 * Gb2) (G1 + G2), ← mul_assoc (G1 + G2) (inv (G1 + G2)),
            mul_inv_cancel hd1_ne, one_mul]
      have hf2 : (G1 * G2) * (G1 + Gb2) * inv ((G1 + G2) * (G1 + Gb2)) = (G1 * G2) * inv (G1 + G2) := by
        rw [h_inv_prod, mul_comm (inv (G1 + G2)) (inv (G1 + Gb2)),
            mul_assoc (G1 * G2) (G1 + Gb2), ← mul_assoc (G1 + Gb2) (inv (G1 + Gb2)),
            mul_inv_cancel hd2_ne, one_mul]
      rw [← hf1, ← hf2, ← neg_mul, ← add_mul, ← sub_eq_add_neg, h_num]
    apply hyst_sub_nonneg_iff.mp
    rw [h_eq, div_eq_mul_inv]
    exact mul_nonneg (mul_nonneg (sq_nonneg G1) (hyst_sub_nonneg_iff.mpr hG2_le))
      (le_of_lt (inv_pos h_den_pos))
  exact ⟨h_diff, h_le, h_strict, h_bal, h_ser⟩

#print axioms b04_universal_ring_wheatstone_balance_iff
#print axioms b04_w04_onsager_wheatstone_and_braess_categorical_bridge
#print axioms b04_coupled_wheatstone_onsager_reciprocity_balance
#print axioms b04_rayleigh_conductance_monotonicity_effective_bridge

end AxiomaticCircuits
