import FieldLean.Algebra.HochschildAndMultiSystem
import FieldLean.Circuits.GraphHodgeAndSynthesis
import FieldLean.Core.DiracSheafTheory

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
    over ANY `smc_CommRingCore R` (`ZPair`, `GF5`, `ComplexExt F`, `OrderedField F`). -/
def b04_ringWheatstoneCross {R : Type u} (C : smc_CommRingCore R)
    (G1 G2 G3 G4 : R) : R :=
  C.sub (C.mul G1 G4) (C.mul G2 G3)

/-- **Theorem B04.1 (`b04_universal_ring_wheatstone_balance_iff`)**:
    Over ANY `smc_CommRingCore R`, the Wheatstone bridge cross-defect vanishes
    (`G1 * G4 - G2 * G3 = 0`) iff `G1 * G4 = G2 * G3`, uniting `M97` Wheatstone balance
    across integer, `GF5`, `ComplexExt F` AC impedance bridges, and `OrderedField F`! -/
theorem b04_universal_ring_wheatstone_balance_iff
    {R : Type u} (C : smc_CommRingCore R) (G1 G2 G3 G4 : R) :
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

/-- Categorical 1-port->1-port Onsager electrokinetic transducer morphism in `smc_ExtOpenPortRel K 1 1`
    mapping hydraulic `(ΔP, J_vol)` port to electrical `(-V, I_ion)` port over `[NonOrderedField K]`. -/
def b04_onsagerTransducerPort {K : Type u} [NonOrderedField K] (Lpp Lpe Lep Lee : K) :
    smc_ExtOpenPortRel K 1 1 where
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
    (cell : hydroV_OnsagerNanopore F) (hv : hydroV_ValidOnsagerNanopore cell)
    (dP V : F)
    {V_s R_s R_target G_base G_new : F}
    (hVs : (0 : F) < V_s) (hRs : (0 : F) < R_s) (hRt : (0 : F) < R_target)
    (hGb : (0 : F) ≤ G_base) (hGn : (0 : F) < G_new) :
    ((0 : F) ≤ dP * (cell.L_pp * dP + cell.L_pe * (-V)) +
               (-V) * (cell.L_ep * dP + cell.L_ee * (-V))) ∧
    (braess_linearDividerTargetPower V_s R_s R_target G_base G_new <
     braess_linearDividerTargetPower V_s R_s R_target G_base 0) ∧
    (b04_ringWheatstoneCross univGF5CommRingCore GF5.z2 GF5.z3 GF5.z4 GF5.z1 = GF5.z0) ∧
    ((b04_onsagerTransducerPort cell.L_pp cell.L_pe cell.L_ep cell.L_ee).toRel.rel
      (fun _ => dP) (fun _ => cell.L_pp * dP + cell.L_pe * (-V))
      (fun _ => -V) (fun _ => cell.L_ep * dP + cell.L_ee * (-V))) :=
  ⟨(invented_hydroV_onsager_electrokinetic_coupled_transport_and_positivity cell hv dP V).2.1,
   (invented_braess_purely_linear_transfer_current_braess_paradox hVs hRs hRt hGb hGn).2.2.2,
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
    (cell : hydroV_OnsagerNanopore F) (hv : hydroV_ValidOnsagerNanopore cell)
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
   (invented_hydroV_onsager_electrokinetic_coupled_transport_and_positivity cell hv dP V).2.1,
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
    (G1 G2 G2' G3 G4 Gb1 Gb2 Vs vA vB : F)
    (hGb : Gb1 ≤ Gb2)
    (hG1_pos : (0 : F) < G1) (hG2_pos : (0 : F) < G2) (hG2_le : G2 ≤ G2') :
    let E1 := b04_bridgeDirichletEnergy G1 G2 G3 G4 Gb1 Vs vA vB
    let E2 := b04_bridgeDirichletEnergy G1 G2 G3 G4 Gb2 Vs vA vB
    (E2 - E1 = (Gb2 - Gb1) * sq (vA - vB)) ∧
    (E1 ≤ E2) ∧
    (Gb1 < Gb2 → vA ≠ vB → E1 < E2) ∧
    (vA = vB → E1 = E2) ∧
    (b04_seriesCond G1 G2 ≤ b04_seriesCond G1 G2') := by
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
  have h_ser : b04_seriesCond G1 G2 ≤ b04_seriesCond G1 G2' := by
    have hG2'_pos : (0 : F) < G2' := by
      rcases (le_iff_lt_or_eq G2 G2').mp hG2_le with hlt | heq
      · exact OrderedField.lt_trans hG2_pos hlt
      · rwa [← heq]
    have hd1 : (0 : F) < G1 + G2 := add_pos hG1_pos hG2_pos
    have hd2 : (0 : F) < G1 + G2' := add_pos hG1_pos hG2'_pos
    have h_den_pos : (0 : F) < (G1 + G2) * (G1 + G2') := by
      have hm := mul_lt_mul_of_pos_left hd2 hd1
      rw [mul_zero] at hm
      exact hm
    have h_eq :
        b04_seriesCond G1 G2' - b04_seriesCond G1 G2 =
        (sq G1 * (G2' - G2)) / ((G1 + G2) * (G1 + G2')) := by
      unfold b04_seriesCond
      have hd1_ne : G1 + G2 ≠ 0 := ne_of_gt hd1
      have hd2_ne : G1 + G2' ≠ 0 := ne_of_gt hd2
      have h_num : (G1 * G2') * (G1 + G2) - (G1 * G2) * (G1 + G2') = sq G1 * (G2' - G2) := by
        rw [mul_add, mul_add, sub_eq_add_neg, neg_add]
        have hmid : G1 * G2' * G2 = G1 * G2 * G2' := by
          rw [mul_assoc, mul_comm G2' G2, ← mul_assoc]
        rw [hmid, add_comm (-(G1 * G2 * G1)) (-(G1 * G2 * G2')),
            add_assoc (G1 * G2' * G1) (G1 * G2 * G2'),
            ← add_assoc (G1 * G2 * G2') (-(G1 * G2 * G2')),
            add_neg_cancel, zero_add]
        have h1 : G1 * G2' * G1 = sq G1 * G2' := by
          unfold sq; rw [mul_assoc, mul_comm G2' G1, ← mul_assoc]
        have h2 : G1 * G2 * G1 = sq G1 * G2 := by
          unfold sq; rw [mul_assoc, mul_comm G2 G1, ← mul_assoc]
        rw [h1, h2, ← mul_neg, ← mul_add, ← sub_eq_add_neg]
      have hprod_ne : (G1 + G2) * (G1 + G2') ≠ 0 := ne_of_gt h_den_pos
      have h_inv_prod : inv ((G1 + G2) * (G1 + G2')) = inv (G1 + G2) * inv (G1 + G2') := by
        calc inv ((G1 + G2) * (G1 + G2'))
            = inv ((G1 + G2) * (G1 + G2')) * 1 := (mul_one _).symm
          _ = inv ((G1 + G2) * (G1 + G2')) * ((G1 + G2) * inv (G1 + G2)) := by rw [mul_inv_cancel hd1_ne]
          _ = inv ((G1 + G2) * (G1 + G2')) * ((G1 + G2) * (inv (G1 + G2) * 1)) := by rw [mul_one]
          _ = inv ((G1 + G2) * (G1 + G2')) * ((G1 + G2) * (inv (G1 + G2) * ((G1 + G2') * inv (G1 + G2')))) := by
                rw [mul_inv_cancel hd2_ne]
          _ = inv ((G1 + G2) * (G1 + G2')) * (((G1 + G2) * (G1 + G2')) * (inv (G1 + G2) * inv (G1 + G2'))) := by
                rw [← mul_assoc (inv (G1 + G2)) (G1 + G2') (inv (G1 + G2')),
                    mul_comm (inv (G1 + G2)) (G1 + G2'),
                    mul_assoc (G1 + G2') (inv (G1 + G2)) (inv (G1 + G2')),
                    ← mul_assoc (G1 + G2) (G1 + G2')]
          _ = (inv ((G1 + G2) * (G1 + G2')) * ((G1 + G2) * (G1 + G2'))) * (inv (G1 + G2) * inv (G1 + G2')) :=
                (mul_assoc _ _ _).symm
          _ = 1 * (inv (G1 + G2) * inv (G1 + G2')) := by rw [inv_mul_cancel hprod_ne]
          _ = inv (G1 + G2) * inv (G1 + G2') := one_mul _
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, sub_eq_add_neg]
      have hf1 : (G1 * G2') * (G1 + G2) * inv ((G1 + G2) * (G1 + G2')) = (G1 * G2') * inv (G1 + G2') := by
        rw [h_inv_prod, mul_assoc (G1 * G2') (G1 + G2), ← mul_assoc (G1 + G2) (inv (G1 + G2)),
            mul_inv_cancel hd1_ne, one_mul]
      have hf2 : (G1 * G2) * (G1 + G2') * inv ((G1 + G2) * (G1 + G2')) = (G1 * G2) * inv (G1 + G2) := by
        rw [h_inv_prod, mul_comm (inv (G1 + G2)) (inv (G1 + G2')),
            mul_assoc (G1 * G2) (G1 + G2'), ← mul_assoc (G1 + G2') (inv (G1 + G2')),
            mul_inv_cancel hd2_ne, one_mul]
      rw [← hf1, ← hf2, ← neg_mul, ← add_mul, ← sub_eq_add_neg, h_num]
    apply hyst_sub_nonneg_iff.mp
    rw [h_eq, div_eq_mul_inv]
    exact mul_nonneg (mul_nonneg (sq_nonneg G1) (hyst_sub_nonneg_iff.mpr hG2_le))
      (le_of_lt (inv_pos h_den_pos))
  exact ⟨h_diff, h_le, h_strict, h_bal, h_ser⟩

/-! ### 5. True Variational Thomson/Dirichlet Rayleigh Effective-Conductance Monotonicity -/

/-- Dirichlet dissipation energy of a 2-branch series divider `(G1, G2)` with terminal
    potentials `(vA, vB)` and arbitrary internal node potential `vm`. -/
def b04_seriesDirichletEnergy {F : Type u} [OrderedField F]
    (G1 G2 vA vB vm : F) : F :=
  G1 * sq (vA - vm) + G2 * sq (vm - vB)

/-- Exact KCL harmonic equilibrium internal node potential `vm* = (G1 vA + G2 vB) / (G1 + G2)`. -/
def b04_seriesOptMid {F : Type u} [OrderedField F]
    (G1 G2 vA vB : F) : F :=
  (G1 * vA + G2 * vB) / (G1 + G2)

/-- **Theorem B04.5 (`b04_variational_rayleigh_effective_conductance_monotonicity`)**:
    True variational Thomson/Dirichlet principle for series effective conductance:
    1. **Exact quadratic completion around `vm*`**: for every internal node potential `vm`,
       `E(G1, G2, vA, vB, vm) = G_eff · (vA - vB)² + (G1 + G2) · (vm - vm*)²`;
    2. **Dirichlet variational lower bound**: `G_eff · (vA - vB)² ≤ E(G1, G2, vA, vB, vm)`
       for all `vm`;
    3. **Exact attainment**: `E(G1, G2, vA, vB, vm*) = G_eff · (vA - vB)²`;
    4. **Variational Rayleigh monotonicity**: whenever `0 < G1 ≤ G1'` and `0 < G2 ≤ G2'`,
       evaluating the lower bound at the primed minimizer `vm'*` for unit voltage `(1, 0)`
       directly proves `b04_seriesCond G1 G2 ≤ b04_seriesCond G1' G2'`! -/
theorem b04_variational_rayleigh_effective_conductance_monotonicity
    {F : Type u} [OrderedField F]
    (G1 G2 G1' G2' vA vB : F)
    (hG1_pos : (0 : F) < G1) (hG2_pos : (0 : F) < G2)
    (hG1_le : G1 ≤ G1') (hG2_le : G2 ≤ G2') :
    let Geff := b04_seriesCond G1 G2
    let vmStar := b04_seriesOptMid G1 G2 vA vB
    (∀ vm : F,
      b04_seriesDirichletEnergy G1 G2 vA vB vm =
        Geff * sq (vA - vB) + (G1 + G2) * sq (vm - vmStar)) ∧
    (∀ vm : F, Geff * sq (vA - vB) ≤ b04_seriesDirichletEnergy G1 G2 vA vB vm) ∧
    (b04_seriesDirichletEnergy G1 G2 vA vB vmStar = Geff * sq (vA - vB)) ∧
    (b04_seriesCond G1 G2 ≤ b04_seriesCond G1' G2') := by
  intro Geff vmStar
  have h_complete : ∀ (g1 g2 a b m : F), (0 : F) < g1 + g2 →
      b04_seriesDirichletEnergy g1 g2 a b m =
        b04_seriesCond g1 g2 * sq (a - b) + (g1 + g2) * sq (m - b04_seriesOptMid g1 g2 a b) := by
    intro g1 g2 a b m hpos
    let s := g1 + g2
    have hs_ne : s ≠ 0 := ne_of_gt hpos
    have h_mul : s * b04_seriesDirichletEnergy g1 g2 a b m =
        (g1 * g2) * sq (a - b) + sq (s * m - (g1 * a + g2 * b)) := by
      unfold b04_seriesDirichletEnergy sq
      -- Compare coefficients directly via the Lagrange identity:
      -- (g1 + g2)(g1 u^2 + g2 w^2) = g1 g2 (u + w)^2 + (g1 u - g2 w)^2
      let u := a - m
      let w := m - b
      have huw : u + w = a - b := by
        dsimp [u, w]
        rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc a (-m),
            ← add_assoc (-m) m (-b), neg_add_cancel, zero_add]
      have hdiff : g1 * u - g2 * w = (g1 * a + g2 * b) - s * m := by
        dsimp [u, w, s]
        rw [mul_sub, mul_sub, add_mul,
            sub_eq_add_neg (g1 * a - g1 * m),
            sub_eq_add_neg (g1 * a) (g1 * m),
            sub_eq_add_neg (g2 * m) (g2 * b),
            sub_eq_add_neg (g1 * a + g2 * b) (g1 * m + g2 * m),
            neg_add, neg_add, neg_neg]
        calc (g1 * a + -(g1 * m)) + (-(g2 * m) + g2 * b)
          _ = (g1 * a + g2 * b) + (-(g1 * m) + -(g2 * m)) := by
                rw [add_assoc (g1 * a), ← add_assoc (-(g1 * m)) (-(g2 * m)) (g2 * b),
                    add_comm (-(g1 * m) + -(g2 * m)) (g2 * b), ← add_assoc (g1 * a)]
      have hlag : s * (g1 * (u * u) + g2 * (w * w)) =
          (g1 * g2) * ((u + w) * (u + w)) + (g1 * u - g2 * w) * (g1 * u - g2 * w) := by
        dsimp [s]
        rw [add_mul, mul_add, mul_add, add_mul, mul_add, mul_add, mul_add,
            sub_eq_add_neg, add_mul, mul_add, mul_add, mul_add, mul_add,
            neg_mul, mul_neg, mul_neg, neg_mul, neg_neg]
        have h1 : g1 * (g1 * (u * u)) = g1 * u * (g1 * u) := by
          calc g1 * (g1 * (u * u))
            _ = (g1 * g1) * (u * u) := (mul_assoc g1 g1 (u * u)).symm
            _ = g1 * (g1 * u) * u := by rw [← mul_assoc (g1 * g1) u u, mul_assoc g1 g1 u]
            _ = g1 * (u * g1) * u := by rw [mul_comm g1 u]
            _ = (g1 * u) * (g1 * u) := by rw [← mul_assoc g1 u g1, mul_assoc (g1 * u) g1 u]
        have h2 : g2 * (g2 * (w * w)) = g2 * w * (g2 * w) := by
          calc g2 * (g2 * (w * w))
            _ = (g2 * g2) * (w * w) := (mul_assoc g2 g2 (w * w)).symm
            _ = g2 * (g2 * w) * w := by rw [← mul_assoc (g2 * g2) w w, mul_assoc g2 g2 w]
            _ = g2 * (w * g2) * w := by rw [mul_comm g2 w]
            _ = (g2 * w) * (g2 * w) := by rw [← mul_assoc g2 w g2, mul_assoc (g2 * w) g2 w]
        have hc1 : g1 * g2 * (u * w) = g1 * u * (g2 * w) := by
          rw [mul_assoc g1 g2, ← mul_assoc g2 u w, mul_comm g2 u, mul_assoc u g2 w, ← mul_assoc g1 u]
        have hc2 : g1 * g2 * (w * u) = g1 * u * (g2 * w) := by
          rw [mul_comm w u]; exact hc1
        have hc3 : g2 * w * (g1 * u) = g1 * u * (g2 * w) := mul_comm _ _
        have h_u2 : g1 * g2 * (u * u) = g2 * (g1 * (u * u)) := by
          rw [← mul_assoc g2 g1, mul_comm g2 g1]
        have h_w2 : g1 * g2 * (w * w) = g1 * (g2 * (w * w)) := mul_assoc g1 g2 (w * w)
        rw [h1, h2, h_u2, h_w2, hc1, hc2, hc3]
        -- Cancel cross terms g1u*g2w + g1u*g2w with -(g1u*g2w) + -(g1u*g2w)
        let A := g1 * u * (g1 * u)
        let B := g2 * (g1 * (u * u))
        let C := g1 * (g2 * (w * w))
        let D := g2 * w * (g2 * w)
        let X := g1 * u * (g2 * w)
        change (A + C) + (B + D) = ((B + X) + (X + C)) + ((A + -X) + (-X + D))
        have h4 : ∀ p q r t : F, (p + q) + (r + t) = (p + r) + (t + q) := by
          intro p q r t
          rw [add_assoc p q, ← add_assoc q r t, add_comm q r, add_assoc r q t,
              add_comm q t, ← add_assoc p r]
        calc (A + C) + (B + D)
          _ = (B + C) + (A + D) := by
                rw [h4 A C B D, add_comm A B, add_comm D C, add_comm (B + A) (C + D),
                    h4 C D B A, add_comm C B, add_comm A D]
          _ = ((B + C) + (X + X)) + ((A + D) + (-X + -X)) := by
                rw [add_assoc (B + C) (X + X) ((A + D) + (-X + -X)),
                    ← add_assoc (X + X) (A + D) (-X + -X),
                    add_comm (X + X) (A + D),
                    add_assoc (A + D) (X + X) (-X + -X),
                    add_comm X X, add_assoc X X (-X + -X), ← add_assoc X (-X) (-X),
                    add_neg_cancel, zero_add, add_neg_cancel, add_zero, ← add_assoc]
          _ = ((B + X) + (X + C)) + ((A + -X) + (-X + D)) := by
                rw [h4 B C X X, h4 A D (-X) (-X)]
      have hsq_neg : ∀ x : F, (-x) * (-x) = x * x := by
        intro x; rw [neg_mul, mul_neg, neg_neg]
      have hsq_diff : (g1 * u - g2 * w) * (g1 * u - g2 * w) =
          (s * m - (g1 * a + g2 * b)) * (s * m - (g1 * a + g2 * b)) := by
        rw [hdiff]
        have hn : (g1 * a + g2 * b) - s * m = -(s * m - (g1 * a + g2 * b)) := by
          rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]
        rw [hn, hsq_neg]
      rw [← huw, ← hsq_diff]
      exact hlag
    have hs_inv : inv s * s = 1 := inv_mul_cancel hs_ne
    have h_step := congrArg (fun t => inv s * t) h_mul
    dsimp at h_step
    rw [← mul_assoc (inv s) s, hs_inv, one_mul, mul_add] at h_step
    rw [h_step]
    unfold b04_seriesCond b04_seriesOptMid
    rw [div_eq_mul_inv (g1 * g2) s, div_eq_mul_inv (g1 * a + g2 * b) s]
    have h_t1 : inv s * ((g1 * g2) * sq (a - b)) = (g1 * g2) * inv s * sq (a - b) := by
      rw [← mul_assoc (inv s) (g1 * g2), mul_comm (inv s) (g1 * g2)]
    have h_t2 : inv s * sq (s * m - (g1 * a + g2 * b)) =
        s * sq (m - (g1 * a + g2 * b) * inv s) := by
      have h_fac : s * m - (g1 * a + g2 * b) = s * (m - (g1 * a + g2 * b) * inv s) := by
        rw [mul_sub, mul_comm (g1 * a + g2 * b) (inv s), ← mul_assoc s (inv s),
            mul_inv_cancel hs_ne, one_mul]
      rw [h_fac]
      unfold sq
      calc inv s * ((s * (m - (g1 * a + g2 * b) * inv s)) * (s * (m - (g1 * a + g2 * b) * inv s)))
        _ = (inv s * s) * ((m - (g1 * a + g2 * b) * inv s) * (s * (m - (g1 * a + g2 * b) * inv s))) := by
              rw [mul_assoc s, ← mul_assoc (inv s) s]
        _ = (m - (g1 * a + g2 * b) * inv s) * (s * (m - (g1 * a + g2 * b) * inv s)) := by
              rw [hs_inv, one_mul]
        _ = s * ((m - (g1 * a + g2 * b) * inv s) * (m - (g1 * a + g2 * b) * inv s)) := by
              rw [← mul_assoc, mul_comm (m - (g1 * a + g2 * b) * inv s) s, mul_assoc]
    rw [h_t1, h_t2]
  have hsum_pos : (0 : F) < G1 + G2 := add_pos hG1_pos hG2_pos
  have h1 : ∀ vm : F,
      b04_seriesDirichletEnergy G1 G2 vA vB vm =
        Geff * sq (vA - vB) + (G1 + G2) * sq (vm - vmStar) :=
    fun vm => h_complete G1 G2 vA vB vm hsum_pos
  have h2 : ∀ vm : F, Geff * sq (vA - vB) ≤ b04_seriesDirichletEnergy G1 G2 vA vB vm := by
    intro vm
    rw [h1 vm]
    apply hyst_sub_nonneg_iff.mp
    rw [sub_eq_add_neg, add_comm (Geff * sq (vA - vB)), add_assoc, add_neg_cancel, add_zero]
    exact mul_nonneg (le_of_lt hsum_pos) (sq_nonneg (vm - vmStar))
  have h3 : b04_seriesDirichletEnergy G1 G2 vA vB vmStar = Geff * sq (vA - vB) := by
    rw [h1 vmStar, sub_self]
    unfold sq
    rw [mul_zero, mul_zero, add_zero]
  have h4 : b04_seriesCond G1 G2 ≤ b04_seriesCond G1' G2' := by
    have hG1'_pos : (0 : F) < G1' := by
      rcases (le_iff_lt_or_eq G1 G1').mp hG1_le with hlt | heq
      · exact OrderedField.lt_trans hG1_pos hlt
      · rwa [← heq]
    have hG2'_pos : (0 : F) < G2' := by
      rcases (le_iff_lt_or_eq G2 G2').mp hG2_le with hlt | heq
      · exact OrderedField.lt_trans hG2_pos hlt
      · rwa [← heq]
    have hsum'_pos : (0 : F) < G1' + G2' := add_pos hG1'_pos hG2'_pos
    let vm' := b04_seriesOptMid G1' G2' 1 0
    have h_low : b04_seriesCond G1 G2 * sq ((1 : F) - 0) ≤
        b04_seriesDirichletEnergy G1 G2 1 0 vm' := by
      rw [h_complete G1 G2 1 0 vm' hsum_pos]
      apply hyst_sub_nonneg_iff.mp
      rw [sub_eq_add_neg, add_comm (b04_seriesCond G1 G2 * sq ((1 : F) - 0)), add_assoc, add_neg_cancel, add_zero]
      exact mul_nonneg (le_of_lt hsum_pos) (sq_nonneg _)
    have h_mono : b04_seriesDirichletEnergy G1 G2 1 0 vm' ≤
        b04_seriesDirichletEnergy G1' G2' 1 0 vm' := by
      unfold b04_seriesDirichletEnergy
      apply hyst_sub_nonneg_iff.mp
      have hd :
          (G1' * sq (1 - vm') + G2' * sq (vm' - 0)) -
          (G1 * sq (1 - vm') + G2 * sq (vm' - 0)) =
          (G1' - G1) * sq (1 - vm') + (G2' - G2) * sq (vm' - 0) := by
        rw [sub_eq_add_neg, neg_add, sub_eq_add_neg G1' G1, sub_eq_add_neg G2' G2,
            add_mul, add_mul, neg_mul, neg_mul]
        rw [add_assoc (G1' * sq (1 - vm')),
            add_comm (G2' * sq (vm' - 0)),
            add_assoc (-(G1 * sq (1 - vm'))) (-(G2 * sq (vm' - 0))),
            ← add_assoc (G1' * sq (1 - vm')) (-(G1 * sq (1 - vm'))),
            add_comm (-(G2 * sq (vm' - 0))) (G2' * sq (vm' - 0))]
      rw [hd]
      have ha : (0 : F) ≤ (G1' - G1) * sq (1 - vm') :=
        mul_nonneg (hyst_sub_nonneg_iff.mpr hG1_le) (sq_nonneg _)
      have hb : (0 : F) ≤ (G2' - G2) * sq (vm' - 0) :=
        mul_nonneg (hyst_sub_nonneg_iff.mpr hG2_le) (sq_nonneg _)
      exact add_nonneg ha hb
    have h_att : b04_seriesDirichletEnergy G1' G2' 1 0 vm' =
        b04_seriesCond G1' G2' * sq ((1 : F) - 0) := by
      rw [h_complete G1' G2' 1 0 vm' hsum'_pos, sub_self]
      unfold sq
      rw [mul_zero, mul_zero, add_zero]
    have h_sq1 : sq ((1 : F) - 0) = 1 := by
      rw [sub_zero]; unfold sq; exact mul_one 1
    have h_comb : b04_seriesCond G1 G2 * sq ((1 : F) - 0) ≤
        b04_seriesCond G1' G2' * sq ((1 : F) - 0) := by
      rw [← h_att]
      rcases (le_iff_lt_or_eq _ _).mp h_low with hlt1 | heq1
      · rcases (le_iff_lt_or_eq _ _).mp h_mono with hlt2 | heq2
        · exact le_of_lt (OrderedField.lt_trans hlt1 hlt2)
        · rw [← heq2]; exact le_of_lt hlt1
      · rwa [heq1]
    rwa [h_sq1, mul_one, mul_one] at h_comb
  exact ⟨h1, h2, h3, h4⟩

/-- Universal Core Rule-1 Wheatstone–Braess 4-arm balance over `UGrothIntRing` paired with
    `b04_seriesDirichletEnergy` at equal endpoint potentials (`vA = vB`). -/
theorem b04_universal_core_wheatstone_braess_and_dirichlet_rest
    {F : Type u} [OrderedField F] (G1 G2 v0 : F)
    (g1 g2 g3 g4 vDrive : FieldLean.Core.UGrothPair Nat) :
    b04_seriesDirichletEnergy G1 G2 v0 v0 v0 = 0 ∧
    FieldLean.Core.UGrothIntSetoid.equiv
      (FieldLean.Core.UGrothIntRing.sub
        (FieldLean.Core.UGrothIntRing.mul (FieldLean.Core.UGrothIntRing.mul g1 vDrive)
          (FieldLean.Core.UGrothIntRing.add g3 g4))
        (FieldLean.Core.UGrothIntRing.mul (FieldLean.Core.UGrothIntRing.mul g3 vDrive)
          (FieldLean.Core.UGrothIntRing.add g1 g2)))
      (FieldLean.Core.UGrothIntRing.mul vDrive
        (FieldLean.Core.UGrothIntRing.sub
          (FieldLean.Core.UGrothIntRing.mul g1 g4)
          (FieldLean.Core.UGrothIntRing.mul g2 g3))) := by
  refine ⟨?_, (FieldLean.Core.uBoucherot_and_wheatstone_braess_identities
    FieldLean.Core.UGrothIntRing FieldLean.Core.UGrothIntRing.one FieldLean.Core.UGrothIntRing.one
    (FieldLean.Core.UGrothIntRing.one_mul FieldLean.Core.UGrothIntRing.one)
    g1 g2 g3 g4 vDrive).2⟩
  unfold b04_seriesDirichletEnergy
  rw [sub_self]
  unfold sq
  rw [mul_zero 0, mul_zero G1, mul_zero G2, add_zero]

end AxiomaticCircuits
