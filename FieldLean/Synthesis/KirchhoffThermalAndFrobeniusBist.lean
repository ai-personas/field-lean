import FieldLean.Topology.KirchhoffMatrixTreeHomology
import FieldLean.Physics.RadiativeSkyWindowCooling
import FieldLean.Synthesis.UniversalCoreBridge

set_option autoImplicit false

/-!
# Multilinear Kirchhoff Euler–Foster Law, Coupled Radiative Equilibrium & `UGF25` Frobenius BIST

Zero-axiom (`0` axioms) cross-domain synthesis uniting multilinear Kirchhoff spanning-tree
deletion–contraction and Euler–Foster marginal identities, parallel thermal-via coupled
conductive–radiative package equilibrium uniqueness, and `UGF25` Frobenius fifth-power
anisotropic-norm BIST syndrome compression:

1. **Multilinear Kirchhoff Spanning-Tree Deletion–Contraction, Monotonicity & Euler–Foster Law**:
   - `kirchhoffTreePoly_monotone_in_edge_conductances`
   - `kirchhoffTreePoly_edge_deletion_contraction_split`
   - `kirchhoffTreePoly_homogeneity_euler_marginal_and_laplacian_monotonicity`
2. **Parallel Thermal-Via Power-Headroom Expansion & Coupled Conductive–Radiative Uniqueness**:
   - `thermal_via_array_power_budget_expansion`
   - `coupled_conduction_radiative_rejection_strict_monotone`
   - `electrothermal_radiative_equilibrium_strict_uniqueness`
3. **Frobenius Fifth-Power Automorphism, Anisotropic Norm & `UGF25` / `GF5` BIST Compression**:
   - `ugf25_frobenius_conjugation_automorphism`
   - `ugf25_anisotropic_norm_zero_iff_zero`
   - `ugf25_frobenius_bist_syndrome_compression`
   - `ugf25_discrete_gf5_bist_signature_zero_iff_eq`
-/

namespace AxiomaticCircuits

open FieldLean.Core

/-! ## Part 5: Multilinear Kirchhoff Spanning-Tree Deletion–Contraction & Euler–Foster Law -/

namespace CwKirchhoffHodge

section KirchhoffMultilinearEulerFoster

universe u

/-- Pointwise single-edge conductance update replacing the weight at edge `e0` by `w`. -/
def updateEdgeConductance {F : Type u} {E : Nat}
    (g : Fin E → F) (e0 : Fin E) (w : F) (e : Fin E) : F :=
  if e = e0 then w else g e

/-- Edge-subset filter retaining masks in `isTree` that exclude edge `e0`. -/
def maskAvoidingEdge {E : Nat} (isTree : (Fin E → Bool) → Bool) (e0 : Fin E)
    (m : Fin E → Bool) : Bool :=
  isTree m && !(m e0)

/-- Edge-subset filter retaining masks in `isTree` that contain edge `e0`. -/
def maskContainingEdge {E : Nat} (isTree : (Fin E → Bool) → Bool) (e0 : Fin E)
    (m : Fin E → Bool) : Bool :=
  isTree m && m e0

/-- Natural-number scalar embedding `k ↦ 1 + ⋯ + 1` into `[OrderedField F]`. -/
def kirchhoffFieldNatCast {F : Type u} [OrderedField F] : Nat → F
  | 0 => 0
  | k + 1 => kirchhoffFieldNatCast k + 1

/-- Natural-number exponentiation `c ^ k` in `[OrderedField F]`. -/
def kirchhoffFieldNatPow {F : Type u} [OrderedField F] (c : F) : Nat → F
  | 0 => 1
  | k + 1 => kirchhoffFieldNatPow c k * c

private theorem sumSubsets_add_split {F : Type u} [OrderedField F] :
    ∀ (E : Nat) (f1 f2 : (Fin E → Bool) → F),
      sumSubsets E (fun m => f1 m + f2 m) = sumSubsets E f1 + sumSubsets E f2
  | 0, _, _ => rfl
  | E + 1, f1, f2 => by
    unfold sumSubsets
    rw [sumSubsets_add_split E (fun m => f1 (extendMask m false)) (fun m => f2 (extendMask m false)),
        sumSubsets_add_split E (fun m => f1 (extendMask m true)) (fun m => f2 (extendMask m true))]
    exact add_add_add_comm _ _ _ _

private theorem maskWeightProd_nonneg_and_mono {F : Type u} [OrderedField F] :
    ∀ (E : Nat) (g1 g2 : Fin E → F) (m : Fin E → Bool),
      (∀ e : Fin E, (0 : F) ≤ g1 e) →
      (∀ e : Fin E, g1 e ≤ g2 e) →
      (0 : F) ≤ maskWeightProd E g1 m ∧
      maskWeightProd E g1 m ≤ maskWeightProd E g2 m
  | 0, _, _, _, _, _ => ⟨le_of_lt OrderedField.zero_lt_one, le_refl 1⟩
  | E + 1, g1, g2, m, hNonneg, hLe => by
    unfold maskWeightProd
    obtain ⟨hP1, hPM⟩ := maskWeightProd_nonneg_and_mono E
      (fun i => g1 (castSuccFin i)) (fun i => g2 (castSuccFin i)) (fun i => m (castSuccFin i))
      (fun i => hNonneg (castSuccFin i)) (fun i => hLe (castSuccFin i))
    cases m (lastFin E) with
    | false =>
      rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, mul_one, mul_one]
      exact ⟨hP1, hPM⟩
    | true =>
      rw [if_pos rfl, if_pos rfl]
      have hw1 : (0 : F) ≤ g1 (lastFin E) := hNonneg (lastFin E)
      have hwM : g1 (lastFin E) ≤ g2 (lastFin E) := hLe (lastFin E)
      have hP2 : (0 : F) ≤ maskWeightProd E (fun i => g2 (castSuccFin i)) (fun i => m (castSuccFin i)) :=
        hyst_le_trans hP1 hPM
      refine ⟨mul_nonneg hP1 hw1, ?_⟩
      exact hyst_le_trans
        (radSky_mul_le_mul_of_nonneg_right hw1 hPM)
        (radSky_mul_le_mul_of_nonneg_left hP2 hwM)

private theorem sumSubsets_nonneg_and_mono {F : Type u} [OrderedField F] :
    ∀ (E : Nat) (f1 f2 : (Fin E → Bool) → F),
      (∀ m : Fin E → Bool, (0 : F) ≤ f1 m) →
      (∀ m : Fin E → Bool, f1 m ≤ f2 m) →
      (0 : F) ≤ sumSubsets E f1 ∧ sumSubsets E f1 ≤ sumSubsets E f2
  | 0, f1, f2, hNonneg, hLe =>
    ⟨hNonneg (fun i => nomatch i), hLe (fun i => nomatch i)⟩
  | E + 1, f1, f2, hNonneg, hLe => by
    unfold sumSubsets
    obtain ⟨hN0, hM0⟩ := sumSubsets_nonneg_and_mono E
      (fun m => f1 (extendMask m false)) (fun m => f2 (extendMask m false))
      (fun m => hNonneg (extendMask m false)) (fun m => hLe (extendMask m false))
    obtain ⟨hN1, hM1⟩ := sumSubsets_nonneg_and_mono E
      (fun m => f1 (extendMask m true)) (fun m => f2 (extendMask m true))
      (fun m => hNonneg (extendMask m true)) (fun m => hLe (extendMask m true))
    exact ⟨add_nonneg hN0 hN1, hyst_add_le_add hM0 hM1⟩

/-- Non-negativity and edge-conductance monotonicity of `kirchhoffTreePoly`. -/
theorem kirchhoffTreePoly_monotone_in_edge_conductances
    {F : Type u} [OrderedField F] (E : Nat)
    (isTree : (Fin E → Bool) → Bool)
    (g1 g2 : Fin E → F)
    (hNonneg : ∀ e : Fin E, (0 : F) ≤ g1 e)
    (hLe : ∀ e : Fin E, g1 e ≤ g2 e) :
    (0 : F) ≤ kirchhoffTreePoly E isTree g1 ∧
    kirchhoffTreePoly E isTree g1 ≤ kirchhoffTreePoly E isTree g2 := by
  unfold kirchhoffTreePoly
  exact sumSubsets_nonneg_and_mono E
    (fun m => if isTree m then maskWeightProd E g1 m else 0)
    (fun m => if isTree m then maskWeightProd E g2 m else 0)
    (fun m => by
      dsimp only []
      cases isTree m with
      | false => rw [if_neg Bool.false_ne_true]; exact le_refl 0
      | true => rw [if_pos rfl]; exact (maskWeightProd_nonneg_and_mono E g1 g2 m hNonneg hLe).1)
    (fun m => by
      dsimp only []
      cases isTree m with
      | false => rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]; exact le_refl 0
      | true => rw [if_pos rfl, if_pos rfl]; exact (maskWeightProd_nonneg_and_mono E g1 g2 m hNonneg hLe).2)

private theorem maskWeightProd_congr_active {F : Type u} [OrderedField F] :
    ∀ (E : Nat) {g1 g2 : Fin E → F} (m : Fin E → Bool),
      (∀ e : Fin E, m e = true → g1 e = g2 e) →
      maskWeightProd E g1 m = maskWeightProd E g2 m
  | 0, _, _, _, _ => rfl
  | E + 1, _, _, m, h => by
    unfold maskWeightProd
    rw [maskWeightProd_congr_active E (fun i => m (castSuccFin i))
          (fun i hi => h (castSuccFin i) hi)]
    cases hm : m (lastFin E) with
    | false => rfl
    | true => rw [h (lastFin E) hm]

private theorem maskWeightProd_factor_at_edge {F : Type u} [OrderedField F] :
    ∀ (E : Nat) (e0 : Fin E) (g1 g0 : Fin E → F) (w : F) (m : Fin E → Bool),
      m e0 = true →
      g1 e0 = w →
      g0 e0 = 1 →
      (∀ e : Fin E, e ≠ e0 → g1 e = g0 e) →
      maskWeightProd E g1 m = w * maskWeightProd E g0 m
  | 0, e0, _, _, _, _, _, _, _, _ => nomatch e0
  | k + 1, e0, g1, g0, w, m, hm, hg1, hg0, hRest => by
    unfold maskWeightProd
    rcases lt_or_eq_of_lt_succ e0.isLt with hlt | heq
    · let e0' : Fin k := ⟨e0.val, hlt⟩
      have hCastEq : castSuccFin e0' = e0 := fin_eq_of_val_eq rfl
      have hLastNe : lastFin k ≠ e0 := fun hc => Nat.ne_of_gt hlt (congrArg Fin.val hc)
      have ih := maskWeightProd_factor_at_edge k e0'
        (fun i => g1 (castSuccFin i)) (fun i => g0 (castSuccFin i)) w (fun i => m (castSuccFin i))
        (by dsimp only []; rw [hCastEq]; exact hm)
        (by dsimp only []; rw [hCastEq]; exact hg1)
        (by dsimp only []; rw [hCastEq]; exact hg0)
        (fun i hi => hRest (castSuccFin i) (fun hc => hi (fin_eq_of_val_eq (by
          have hv : (castSuccFin i).val = e0.val := congrArg Fin.val hc; exact hv))))
      rw [ih, hRest (lastFin k) hLastNe, mul_assoc]
    · have heLast : e0 = lastFin k := fin_eq_of_val_eq heq
      have hInitEq : maskWeightProd k (fun i => g1 (castSuccFin i)) (fun i => m (castSuccFin i)) =
          maskWeightProd k (fun i => g0 (castSuccFin i)) (fun i => m (castSuccFin i)) :=
        maskWeightProd_congr_active k (fun i => m (castSuccFin i)) (fun i _ =>
          hRest (castSuccFin i) (fun hc => Nat.ne_of_lt i.isLt (by
            have hv : (castSuccFin i).val = e0.val := congrArg Fin.val hc
            exact hv.trans heq)))
      have hmLast : m (lastFin k) = true := heLast ▸ hm
      have hg1Last : g1 (lastFin k) = w := heLast ▸ hg1
      have hg0Last : g0 (lastFin k) = 1 := heLast ▸ hg0
      rw [hInitEq, hmLast, if_pos rfl, if_pos rfl, hg1Last, hg0Last, mul_one, mul_comm]

/-- Chosen-edge deletion–contraction and multilinear affine decomposition of `kirchhoffTreePoly`. -/
theorem kirchhoffTreePoly_edge_deletion_contraction_split
    {F : Type u} [OrderedField F] (E : Nat)
    (isTree : (Fin E → Bool) → Bool)
    (g : Fin E → F) (e0 : Fin E) :
    let gUnit := updateEdgeConductance g e0 1
    let gOpen := updateEdgeConductance g e0 0
    kirchhoffTreePoly E isTree g =
      kirchhoffTreePoly E (maskAvoidingEdge isTree e0) g +
      g e0 * kirchhoffTreePoly E (maskContainingEdge isTree e0) gUnit ∧
    kirchhoffTreePoly E isTree gOpen =
      kirchhoffTreePoly E (maskAvoidingEdge isTree e0) g ∧
    (∀ w : F,
      kirchhoffTreePoly E isTree (updateEdgeConductance g e0 w) =
        kirchhoffTreePoly E (maskAvoidingEdge isTree e0) g +
        w * kirchhoffTreePoly E (maskContainingEdge isTree e0) gUnit) ∧
    (∀ w1 w2 : F,
      kirchhoffTreePoly E isTree (updateEdgeConductance g e0 w1) -
        kirchhoffTreePoly E isTree (updateEdgeConductance g e0 w2) =
        (w1 - w2) * kirchhoffTreePoly E (maskContainingEdge isTree e0) gUnit) := by
  let gUnit := updateEdgeConductance g e0 1
  have hAffine : ∀ w : F,
      kirchhoffTreePoly E isTree (updateEdgeConductance g e0 w) =
        kirchhoffTreePoly E (maskAvoidingEdge isTree e0) g +
        w * kirchhoffTreePoly E (maskContainingEdge isTree e0) gUnit := by
    intro w
    let gw := updateEdgeConductance g e0 w
    have hPointwise : ∀ m : Fin E → Bool,
        (if isTree m then maskWeightProd E gw m else 0) =
          (if maskAvoidingEdge isTree e0 m then maskWeightProd E g m else 0) +
          w * (if maskContainingEdge isTree e0 m then maskWeightProd E gUnit m else 0) := by
      intro m; unfold maskAvoidingEdge maskContainingEdge
      cases ht : isTree m with
      | false =>
        rw [if_neg Bool.false_ne_true, Bool.false_and, Bool.false_and,
            if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, mul_zero, add_zero]
      | true =>
        rw [Bool.true_and, Bool.true_and, if_pos rfl]
        cases hm : m e0 with
        | false =>
          have hNotFalse : (!false) = true := rfl
          rw [hNotFalse, if_pos rfl, if_neg Bool.false_ne_true, mul_zero, add_zero]
          exact maskWeightProd_congr_active E m (fun e he => by
            unfold gw updateEdgeConductance
            cases (inferInstance : Decidable (e = e0)) with
            | isFalse hne => exact if_neg hne
            | isTrue heq => rw [heq] at he; exact False.elim (Bool.noConfusion (he.symm.trans hm)))
        | true =>
          have hNotTrue : (!true) = false := rfl
          rw [hNotTrue, if_neg Bool.false_ne_true, if_pos rfl, zero_add]
          exact maskWeightProd_factor_at_edge E e0 gw gUnit w m hm
            (by unfold gw updateEdgeConductance; exact if_pos rfl)
            (by unfold gUnit updateEdgeConductance; exact if_pos rfl)
            (fun e hne => by unfold gw gUnit updateEdgeConductance; rw [if_neg hne, if_neg hne])
    unfold kirchhoffTreePoly
    rw [sumSubsets_congr E hPointwise, sumSubsets_add_split, sumSubsets_mul_left]
  have hAtG : kirchhoffTreePoly E isTree g =
      kirchhoffTreePoly E (maskAvoidingEdge isTree e0) g +
      g e0 * kirchhoffTreePoly E (maskContainingEdge isTree e0) gUnit := by
    have hSelf : kirchhoffTreePoly E isTree g =
        kirchhoffTreePoly E isTree (updateEdgeConductance g e0 (g e0)) :=
      sumSubsets_congr E (fun m => by
        cases isTree m with
        | false => rfl
        | true =>
          rw [if_pos rfl, if_pos rfl]
          exact maskWeightProd_congr_active E m (fun e _ => by
            unfold updateEdgeConductance
            cases (inferInstance : Decidable (e = e0)) with
            | isFalse hne => exact (if_neg hne).symm
            | isTrue heq => rw [if_pos heq, heq]))
    exact hSelf.trans (hAffine (g e0))
  have hAtOpen : kirchhoffTreePoly E isTree (updateEdgeConductance g e0 0) =
      kirchhoffTreePoly E (maskAvoidingEdge isTree e0) g := by
    rw [hAffine 0, zero_mul, add_zero]
  have hDiff : ∀ w1 w2 : F,
      kirchhoffTreePoly E isTree (updateEdgeConductance g e0 w1) -
        kirchhoffTreePoly E isTree (updateEdgeConductance g e0 w2) =
        (w1 - w2) * kirchhoffTreePoly E (maskContainingEdge isTree e0) gUnit := by
    intro w1 w2; rw [hAffine w1, hAffine w2]
    let A := kirchhoffTreePoly E (maskAvoidingEdge isTree e0) g
    let B := kirchhoffTreePoly E (maskContainingEdge isTree e0) gUnit
    calc (A + w1 * B) - (A + w2 * B)
        = (w1 * B + A) - (w2 * B + A) := by rw [add_comm A (w1 * B), add_comm A (w2 * B)]
      _ = (w1 * B - w2 * B) + (A - A) := (sub_add_sub_comm (w1 * B) (w2 * B) A A).symm
      _ = w1 * B - w2 * B := by rw [sub_self A, add_zero]
      _ = (w1 - w2) * B := (sub_mul w1 w2 B).symm
  exact ⟨hAtG, hAtOpen, hAffine, hDiff⟩

private theorem maskWeightProd_smul {F : Type u} [OrderedField F] (c : F) :
    ∀ (E : Nat) (g : Fin E → F) (m : Fin E → Bool),
      maskWeightProd E (fun e => c * g e) m =
        kirchhoffFieldNatPow c (maskEdgeCount E m) * maskWeightProd E g m
  | 0, _, _ => (one_mul 1).symm
  | E + 1, g, m => by
    unfold maskWeightProd maskEdgeCount
    have ih := maskWeightProd_smul c E (fun i => g (castSuccFin i)) (fun i => m (castSuccFin i))
    rw [ih]
    cases m (lastFin E) with
    | false =>
      rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true,
          Nat.add_zero, mul_one, mul_one]
    | true =>
      rw [if_pos rfl, if_pos rfl, if_pos rfl]
      exact mul_mul_mul_comm _ _ _ _

private theorem finSum_sumSubsets_comm {F : Type u} [OrderedField F] (k : Nat) :
    ∀ (E : Nat) (f : Fin k → (Fin E → Bool) → F),
      finSum k (fun i => sumSubsets E (fun m => f i m)) =
      sumSubsets E (fun m => finSum k (fun i => f i m))
  | 0, _ => rfl
  | E + 1, f => by
    change finSum k (fun i =>
        sumSubsets E (fun m => f i (extendMask m false)) +
        sumSubsets E (fun m => f i (extendMask m true))) =
      sumSubsets E (fun m => finSum k (fun i => f i (extendMask m false))) +
      sumSubsets E (fun m => finSum k (fun i => f i (extendMask m true)))
    rw [finSum_add,
        finSum_sumSubsets_comm k E (fun i m => f i (extendMask m false)),
        finSum_sumSubsets_comm k E (fun i m => f i (extendMask m true))]

private theorem finSum_mask_indicator_eq_fieldNatCast {F : Type u} [OrderedField F] :
    ∀ (E : Nat) (m : Fin E → Bool),
      finSum E (fun e => if m e then (1 : F) else 0) = kirchhoffFieldNatCast (maskEdgeCount E m)
  | 0, _ => rfl
  | E + 1, m => by
    unfold maskEdgeCount
    change finSum E (fun i => if m (castSuccFin i) then (1 : F) else 0) +
        (if m (lastFin E) then (1 : F) else 0) =
      kirchhoffFieldNatCast (maskEdgeCount E (fun i => m (castSuccFin i)) +
        if m (lastFin E) then 1 else 0)
    rw [finSum_mask_indicator_eq_fieldNatCast E (fun i => m (castSuccFin i))]
    cases m (lastFin E) with
    | false => rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, Nat.add_zero, add_zero]
    | true => rw [if_pos rfl, if_pos rfl]; rfl

private theorem isGraphSpanningTree_imp_maskEdgeCount_eq {n E : Nat}
    (G : CircuitGraph (n + 1) E) (m : Fin E → Bool)
    (h : isGraphSpanningTree G m = true) :
    maskEdgeCount E m = n := by
  unfold isGraphSpanningTree at h
  cases hCnt : (maskEdgeCount E m == n) with
  | false => rw [hCnt, Bool.false_and] at h; exact Bool.noConfusion h
  | true => exact of_decide_eq_true hCnt

/-- Spanning-tree polynomial degree-`n` homogeneity, Euler–Foster marginal conservation,
    arbitrary-edge rank-one determinant split, and grounded-Laplacian determinant monotonicity. -/
theorem kirchhoffTreePoly_homogeneity_euler_marginal_and_laplacian_monotonicity
    {F : Type u} [OrderedField F] {n E : Nat}
    (G : CircuitGraph (n + 1) E) :
    (∀ (c : F) (g : Fin E → F),
      kirchhoffTreePoly E (isGraphSpanningTree G) (fun e => c * g e) =
        kirchhoffFieldNatPow c n * kirchhoffTreePoly E (isGraphSpanningTree G) g ∧
      detMat n (groundedLaplacian G (fun e => c * g e)) =
        kirchhoffFieldNatPow c n * detMat n (groundedLaplacian G g)) ∧
    (∀ (g : Fin E → F),
      finSum E (fun e0 =>
        g e0 * kirchhoffTreePoly E (maskContainingEdge (isGraphSpanningTree G) e0)
          (updateEdgeConductance g e0 1)) =
        kirchhoffFieldNatCast n * kirchhoffTreePoly E (isGraphSpanningTree G) g) ∧
    (∀ (g : Fin E → F) (e0 : Fin E) (w : F),
      detMat n (groundedLaplacian G (updateEdgeConductance g e0 w)) =
        detMat n (groundedLaplacian G (updateEdgeConductance g e0 0)) +
        w * kirchhoffTreePoly E (maskContainingEdge (isGraphSpanningTree G) e0)
          (updateEdgeConductance g e0 1)) ∧
    (∀ (g1 g2 : Fin E → F),
      (∀ e : Fin E, (0 : F) ≤ g1 e) →
      (∀ e : Fin E, g1 e ≤ g2 e) →
      (0 : F) ≤ detMat n (groundedLaplacian G g1) ∧
      detMat n (groundedLaplacian G g1) ≤ detMat n (groundedLaplacian G g2)) ∧
    (∀ (g : Fin E → F),
      (∀ e : Fin E, (0 : F) ≤ g e) →
      ∀ e0 : Fin E,
        (0 : F) ≤ g e0 * kirchhoffTreePoly E (maskContainingEdge (isGraphSpanningTree G) e0)
          (updateEdgeConductance g e0 1) ∧
        g e0 * kirchhoffTreePoly E (maskContainingEdge (isGraphSpanningTree G) e0)
          (updateEdgeConductance g e0 1) ≤
          kirchhoffTreePoly E (isGraphSpanningTree G) g) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c g
    have hTreeScale : kirchhoffTreePoly E (isGraphSpanningTree G) (fun e => c * g e) =
        kirchhoffFieldNatPow c n * kirchhoffTreePoly E (isGraphSpanningTree G) g := by
      unfold kirchhoffTreePoly
      rw [← sumSubsets_mul_left (kirchhoffFieldNatPow c n) E]
      refine sumSubsets_congr E (fun m => ?_)
      cases ht : isGraphSpanningTree G m with
      | false => rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, mul_zero]
      | true =>
        rw [if_pos rfl, if_pos rfl, maskWeightProd_smul c E g m,
            isGraphSpanningTree_imp_maskEdgeCount_eq G m ht]
    have hDetScale : detMat n (groundedLaplacian G (fun e => c * g e)) =
        kirchhoffFieldNatPow c n * detMat n (groundedLaplacian G g) := by
      rw [kirchhoff_matrix_tree_det_groundedLaplacian E n G (fun e => c * g e),
          kirchhoff_matrix_tree_det_groundedLaplacian E n G g]
      exact hTreeScale
    exact ⟨hTreeScale, hDetScale⟩
  · intro g
    have hEachEdge : ∀ e0 : Fin E,
        g e0 * kirchhoffTreePoly E (maskContainingEdge (isGraphSpanningTree G) e0)
          (updateEdgeConductance g e0 1) =
        sumSubsets E (fun m =>
          if maskContainingEdge (isGraphSpanningTree G) e0 m then maskWeightProd E g m else 0) := by
      intro e0; unfold kirchhoffTreePoly
      rw [← sumSubsets_mul_left (g e0) E]
      refine sumSubsets_congr E (fun m => ?_)
      dsimp only [maskContainingEdge]
      cases ht : isGraphSpanningTree G m with
      | false => rw [Bool.false_and, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, mul_zero]
      | true =>
        rw [Bool.true_and]
        cases hm : m e0 with
        | false => rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, mul_zero]
        | true =>
          rw [if_pos rfl, if_pos rfl]
          exact (maskWeightProd_factor_at_edge E e0 g (updateEdgeConductance g e0 1) (g e0) m
            hm rfl (by unfold updateEdgeConductance; exact if_pos rfl)
            (fun e hne => by unfold updateEdgeConductance; rw [if_neg hne])).symm
    rw [finSum_congr hEachEdge, finSum_sumSubsets_comm E E]
    unfold kirchhoffTreePoly
    rw [← sumSubsets_mul_left (kirchhoffFieldNatCast n) E]
    refine sumSubsets_congr E (fun m => ?_)
    dsimp only [maskContainingEdge]
    cases ht : isGraphSpanningTree G m with
    | false =>
      rw [if_neg Bool.false_ne_true, mul_zero]
      calc finSum E (fun e0 => if (false && m e0) = true then maskWeightProd E g m else 0)
          = finSum E (fun _ => (0 : F)) := finSum_congr (fun _ => rfl)
        _ = 0 := finSum_zero E
    | true =>
      rw [if_pos rfl]
      have hFactor : finSum E (fun e0 => if (true && m e0) = true then maskWeightProd E g m else 0) =
          finSum E (fun e0 => (if m e0 then (1 : F) else 0) * maskWeightProd E g m) :=
        finSum_congr (fun e0 => by
          rw [Bool.true_and]
          cases m e0 with
          | false => rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, zero_mul]
          | true => rw [if_pos rfl, if_pos rfl, one_mul])
      rw [hFactor, ← finSum_mul_right (maskWeightProd E g m) E,
          finSum_mask_indicator_eq_fieldNatCast E m,
          isGraphSpanningTree_imp_maskEdgeCount_eq G m ht]
  · intro g e0 w
    have hSplit := kirchhoffTreePoly_edge_deletion_contraction_split E (isGraphSpanningTree G) g e0
    rw [kirchhoff_matrix_tree_det_groundedLaplacian E n G (updateEdgeConductance g e0 w),
        kirchhoff_matrix_tree_det_groundedLaplacian E n G (updateEdgeConductance g e0 0),
        hSplit.2.1]
    exact hSplit.2.2.1 w
  · intro g1 g2 hNonneg hLe
    rw [kirchhoff_matrix_tree_det_groundedLaplacian E n G g1,
        kirchhoff_matrix_tree_det_groundedLaplacian E n G g2]
    exact kirchhoffTreePoly_monotone_in_edge_conductances E (isGraphSpanningTree G) g1 g2 hNonneg hLe
  · intro g hg e0
    let gUnit := updateEdgeConductance g e0 1
    have hgUnitNonneg : ∀ e : Fin E, (0 : F) ≤ gUnit e := fun e => by
      unfold gUnit updateEdgeConductance
      cases (inferInstance : Decidable (e = e0)) with
      | isTrue heq => rw [if_pos heq]; exact le_of_lt OrderedField.zero_lt_one
      | isFalse hne => rw [if_neg hne]; exact hg e
    have hContainNonneg :
        (0 : F) ≤ kirchhoffTreePoly E (maskContainingEdge (isGraphSpanningTree G) e0) gUnit :=
      (kirchhoffTreePoly_monotone_in_edge_conductances E
        (maskContainingEdge (isGraphSpanningTree G) e0)
        gUnit gUnit hgUnitNonneg (fun e => le_refl (gUnit e))).1
    have hAvoidNonneg :
        (0 : F) ≤ kirchhoffTreePoly E (maskAvoidingEdge (isGraphSpanningTree G) e0) g :=
      (kirchhoffTreePoly_monotone_in_edge_conductances E
        (maskAvoidingEdge (isGraphSpanningTree G) e0)
        g g hg (fun e => le_refl (g e))).1
    have hProdNonneg :
        (0 : F) ≤ g e0 * kirchhoffTreePoly E (maskContainingEdge (isGraphSpanningTree G) e0) gUnit :=
      mul_nonneg (hg e0) hContainNonneg
    have hSplit := (kirchhoffTreePoly_edge_deletion_contraction_split E
      (isGraphSpanningTree G) g e0).1
    have hUpper :
        g e0 * kirchhoffTreePoly E (maskContainingEdge (isGraphSpanningTree G) e0) gUnit ≤
          kirchhoffTreePoly E (isGraphSpanningTree G) g := by
      have hAdd := hyst_add_le_add hAvoidNonneg
        (le_refl (g e0 * kirchhoffTreePoly E (maskContainingEdge (isGraphSpanningTree G) e0) gUnit))
      rw [zero_add, ← hSplit] at hAdd; exact hAdd
    exact ⟨hProdNonneg, hUpper⟩

end KirchhoffMultilinearEulerFoster

end CwKirchhoffHodge

/-! ## Part 6: Parallel Thermal-Via Power-Headroom Expansion & Coupled Conductive–Radiative Uniqueness -/

section ElectrothermalAndRadiativeEquilibrium

universe u

/-- Steady-state package junction temperature `T_J = T_amb + P_diss * R_thetaJA`. -/
def junctionSteadyTemp {F : Type u} [OrderedField F]
    (T_amb P_diss R_thetaJA : F) : F :=
  T_amb + P_diss * R_thetaJA

/-- Maximum safe package power-dissipation headroom `P_max(T_amb) = (T_Jmax - T_amb) / R_thetaJA`. -/
def maxSafePowerHeadroom {F : Type u} [OrderedField F]
    (T_Jmax T_amb R_thetaJA : F) : F :=
  (T_Jmax - T_amb) / R_thetaJA

/-- Effective parallel junction-to-ambient thermal resistance `(R_pkg * R_via) / (R_via + N_via * R_pkg)`. -/
def parallelViaThermalResistance {F : Type u} [OrderedField F]
    (R_pkg R_via N_via : F) : F :=
  (R_pkg * R_via) / (R_via + N_via * R_pkg)

/-- Coupled Newton-conduction and Stefan–Boltzmann radiative heat rejection
    `Q_out(T) = G_th * (T - T_amb) + eps * sigma * (T⁴ - T_sky⁴)`. -/
def coupledElectrothermalRejection {F : Type u} [OrderedField F]
    (G_th T_amb eps sigma T_sky T : F) : F :=
  G_th * (T - T_amb) + eps * sigma * (rsw_pow4 T - rsw_pow4 T_sky)

private theorem quartic_flux_diff_factorization {F : Type u} [OrderedField F]
    (a b c : F) :
    (rsw_pow4 b - rsw_pow4 c) - (rsw_pow4 a - rsw_pow4 c) =
      (b - a) * ((b + a) * (sq b + sq a)) := by
  have h_cancel :
      (rsw_pow4 b - rsw_pow4 c) - (rsw_pow4 a - rsw_pow4 c) =
        rsw_pow4 b - rsw_pow4 a := by
    rw [sub_eq_add_neg (rsw_pow4 b - rsw_pow4 c) (rsw_pow4 a - rsw_pow4 c),
        neg_sub (rsw_pow4 a) (rsw_pow4 c)]
    exact sub_add_sub_cancel (rsw_pow4 b) (rsw_pow4 c) (rsw_pow4 a)
  have h_sq_diff : ∀ u v : F, sq u - sq v = (u - v) * (u + v) := by
    intro u v; unfold sq
    calc u * u - v * v
      _ = (u * u - v * u) + (v * u - v * v) := (sub_add_sub_cancel (u * u) (v * u) (v * v)).symm
      _ = (u * u - v * u) + (u * v - v * v) := by rw [mul_comm v u]
      _ = (u - v) * u + (u - v) * v := by rw [← sub_mul u v u, ← sub_mul u v v]
      _ = (u - v) * (u + v) := (mul_add (u - v) u v).symm
  calc (rsw_pow4 b - rsw_pow4 c) - (rsw_pow4 a - rsw_pow4 c)
    _ = sq (sq b) - sq (sq a) := h_cancel
    _ = (sq b - sq a) * (sq b + sq a) := h_sq_diff (sq b) (sq a)
    _ = ((b - a) * (b + a)) * (sq b + sq a) := by rw [h_sq_diff b a]
    _ = (b - a) * ((b + a) * (sq b + sq a)) := mul_assoc (b - a) (b + a) (sq b + sq a)

/-- Safe power-dissipation headroom antitonicity and parallel copper thermal-via expansion. -/
theorem thermal_via_array_power_budget_expansion
    {F : Type u} [OrderedField F]
    (T_Jmax T_amb R_pkg R_via N_via : F)
    (h_headroom : T_amb < T_Jmax)
    (hR_pkg : (0 : F) < R_pkg)
    (hR_via : (0 : F) < R_via)
    (hN_via : (0 : F) < N_via) :
    let R_via_eff := parallelViaThermalResistance R_pkg R_via N_via
    (∀ (T_a P_diss R_thetaJA : F), (0 : F) < R_thetaJA →
      (junctionSteadyTemp T_a P_diss R_thetaJA ≤ T_Jmax ↔
        P_diss ≤ maxSafePowerHeadroom T_Jmax T_a R_thetaJA)) ∧
    (∀ (T_amb1 T_amb2 R_thetaJA : F), (0 : F) < R_thetaJA → T_amb1 < T_amb2 →
      maxSafePowerHeadroom T_Jmax T_amb2 R_thetaJA <
        maxSafePowerHeadroom T_Jmax T_amb1 R_thetaJA) ∧
    (∀ (T_a R_theta1 R_theta2 : F), T_a < T_Jmax →
      (0 : F) < R_theta1 → R_theta1 < R_theta2 →
      maxSafePowerHeadroom T_Jmax T_a R_theta2 <
        maxSafePowerHeadroom T_Jmax T_a R_theta1) ∧
    ((0 : F) < R_via_eff ∧
     R_via_eff < R_pkg ∧
     (1 : F) / R_via_eff = (1 : F) / R_pkg + N_via / R_via) ∧
    (∀ (R_eff : F), R_eff ≠ 0 →
      (1 : F) / R_eff = (1 : F) / R_pkg + N_via / R_via →
      (0 : F) < R_eff ∧
      R_eff < R_pkg ∧
      maxSafePowerHeadroom T_Jmax T_amb R_eff =
        maxSafePowerHeadroom T_Jmax T_amb R_pkg + (T_Jmax - T_amb) * N_via / R_via ∧
      maxSafePowerHeadroom T_Jmax T_amb R_eff -
        maxSafePowerHeadroom T_Jmax T_amb R_pkg =
        (T_Jmax - T_amb) * N_via / R_via ∧
      maxSafePowerHeadroom T_Jmax T_amb R_pkg <
        maxSafePowerHeadroom T_Jmax T_amb R_eff) := by
  intro R_via_eff
  have posOfInvPos : ∀ {x : F}, x ≠ 0 → (0 : F) < inv x → (0 : F) < x := by
    intro x hne hinv
    cases OrderedField.lt_trichotomy 0 x with
    | inl hpos => exact hpos
    | inr hrest =>
      cases hrest with
      | inl heq => exact False.elim (hne heq.symm)
      | inr hneg =>
        have hm : (0 : F) < (-x) * inv x := OrderedField.mul_pos (neg_pos_of_neg hneg) hinv
        rw [neg_mul, mul_inv_cancel hne] at hm
        have h10 := OrderedField.add_lt_add_left hm 1
        rw [add_zero, add_neg_cancel] at h10
        exact False.elim (OrderedField.lt_irrefl 0 (OrderedField.lt_trans OrderedField.zero_lt_one h10))
  have invLtInv : ∀ {a b : F}, (0 : F) < a → a < b → inv b < inv a := by
    intro a b ha hab
    have hb : (0 : F) < b := OrderedField.lt_trans ha hab
    have ha_ne : a ≠ 0 := ne_of_gt ha
    have hb_ne : b ≠ 0 := ne_of_gt hb
    have h_diff : inv a - inv b = (b - a) * (inv a * inv b) := by
      calc inv a - inv b
        _ = inv a * (b * inv b) - (a * inv a) * inv b := by
          rw [mul_inv_cancel hb_ne, mul_one, mul_inv_cancel ha_ne, one_mul]
        _ = b * (inv a * inv b) - a * (inv a * inv b) := by
          rw [← mul_assoc (inv a) b (inv b), mul_comm (inv a) b,
              mul_assoc b (inv a) (inv b), mul_assoc a (inv a) (inv b)]
        _ = (b - a) * (inv a * inv b) := (sub_mul b a (inv a * inv b)).symm
    apply lt_of_sub_pos; rw [h_diff]
    exact OrderedField.mul_pos (sub_pos_of_lt hab) (OrderedField.mul_pos (inv_pos ha) (inv_pos hb))
  have h_safety_iff :
      ∀ (T_a P_diss R_thetaJA : F), (0 : F) < R_thetaJA →
        (junctionSteadyTemp T_a P_diss R_thetaJA ≤ T_Jmax ↔
          P_diss ≤ maxSafePowerHeadroom T_Jmax T_a R_thetaJA) := by
    intro T_a P_diss R_thetaJA hR
    unfold junctionSteadyTemp maxSafePowerHeadroom
    have hR_ne : R_thetaJA ≠ 0 := ne_of_gt hR
    have h_diff_rearr :
        T_Jmax - (T_a + P_diss * R_thetaJA) = (T_Jmax - T_a) - P_diss * R_thetaJA := by
      rw [sub_eq_add_neg T_Jmax (T_a + P_diss * R_thetaJA), neg_add,
          ← add_assoc T_Jmax (-T_a) (-(P_diss * R_thetaJA)),
          ← sub_eq_add_neg T_Jmax T_a, ← sub_eq_add_neg]
    constructor
    · intro hTJ
      have h_nn : (0 : F) ≤ (T_Jmax - T_a) - P_diss * R_thetaJA := by
        rw [← h_diff_rearr]; exact efuse_sub_nonneg_of_le hTJ
      have h_div_nn :
          (0 : F) ≤ ((T_Jmax - T_a) - P_diss * R_thetaJA) * inv R_thetaJA :=
        mul_nonneg h_nn (le_of_lt (inv_pos hR))
      rw [sub_mul, ← div_eq_mul_inv (T_Jmax - T_a) R_thetaJA,
          mul_assoc P_diss R_thetaJA (inv R_thetaJA),
          mul_inv_cancel hR_ne, mul_one] at h_div_nn
      exact efuse_le_of_sub_nonneg h_div_nn
    · intro hP
      have h_nn : (0 : F) ≤ (T_Jmax - T_a) / R_thetaJA - P_diss :=
        efuse_sub_nonneg_of_le hP
      have h_mul_nn :
          (0 : F) ≤ ((T_Jmax - T_a) / R_thetaJA - P_diss) * R_thetaJA :=
        mul_nonneg h_nn (le_of_lt hR)
      rw [sub_mul, div_mul_cancel (T_Jmax - T_a) hR_ne, ← h_diff_rearr] at h_mul_nn
      exact efuse_le_of_sub_nonneg h_mul_nn
  have h_antitone_amb :
      ∀ (T_amb1 T_amb2 R_thetaJA : F), (0 : F) < R_thetaJA → T_amb1 < T_amb2 →
        maxSafePowerHeadroom T_Jmax T_amb2 R_thetaJA <
          maxSafePowerHeadroom T_Jmax T_amb1 R_thetaJA := by
    intro T_amb1 T_amb2 R_thetaJA hR h12
    unfold maxSafePowerHeadroom
    apply lt_of_sub_pos
    have h_diff :
        (T_Jmax - T_amb1) / R_thetaJA - (T_Jmax - T_amb2) / R_thetaJA =
          (T_amb2 - T_amb1) * inv R_thetaJA := by
      rw [div_eq_mul_inv, div_eq_mul_inv, ← sub_mul]
      apply congrArg (fun z => z * inv R_thetaJA)
      rw [sub_eq_add_neg (T_Jmax - T_amb1) (T_Jmax - T_amb2),
          neg_sub T_Jmax T_amb2,
          add_comm (T_Jmax - T_amb1) (T_amb2 - T_Jmax),
          sub_add_sub_cancel T_amb2 T_Jmax T_amb1]
    rw [h_diff]
    exact OrderedField.mul_pos (sub_pos_of_lt h12) (inv_pos hR)
  have h_antitone_res :
      ∀ (T_a R_theta1 R_theta2 : F), T_a < T_Jmax →
        (0 : F) < R_theta1 → R_theta1 < R_theta2 →
        maxSafePowerHeadroom T_Jmax T_a R_theta2 <
          maxSafePowerHeadroom T_Jmax T_a R_theta1 := by
    intro T_a R_theta1 R_theta2 hTa hR1 h12
    unfold maxSafePowerHeadroom
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_lt_mul_of_pos_left (invLtInv hR1 h12) (sub_pos_of_lt hTa)
  have h_par_any :
      ∀ (R_eff : F), R_eff ≠ 0 →
        (1 : F) / R_eff = (1 : F) / R_pkg + N_via / R_via →
        (0 : F) < R_eff ∧
        R_eff < R_pkg ∧
        maxSafePowerHeadroom T_Jmax T_amb R_eff =
          maxSafePowerHeadroom T_Jmax T_amb R_pkg + (T_Jmax - T_amb) * N_via / R_via ∧
        maxSafePowerHeadroom T_Jmax T_amb R_eff -
          maxSafePowerHeadroom T_Jmax T_amb R_pkg =
          (T_Jmax - T_amb) * N_via / R_via ∧
        maxSafePowerHeadroom T_Jmax T_amb R_pkg <
          maxSafePowerHeadroom T_Jmax T_amb R_eff := by
    intro R_eff hReff_ne h_par
    have h_gpkg_pos : (0 : F) < (1 : F) / R_pkg := div_pos OrderedField.zero_lt_one hR_pkg
    have h_gvia_pos : (0 : F) < N_via / R_via := div_pos hN_via hR_via
    have h_inv_eq : ∀ x : F, (1 : F) / x = inv x := fun x => by rw [div_eq_mul_inv, one_mul]
    have h_inv_pos : (0 : F) < inv R_eff := by
      rw [← h_inv_eq R_eff, h_par]; exact add_pos h_gpkg_pos h_gvia_pos
    have hReff_pos : (0 : F) < R_eff := posOfInvPos hReff_ne h_inv_pos
    have h_inv_lt : inv R_pkg < inv R_eff := by
      apply lt_of_sub_pos
      rw [← h_inv_eq R_eff, ← h_inv_eq R_pkg, h_par,
          add_comm ((1 : F) / R_pkg) (N_via / R_via), add_sub_cancel]
      exact h_gvia_pos
    have hReff_lt_pkg : R_eff < R_pkg := by
      have hm := mul_lt_mul_of_pos_right h_inv_lt (OrderedField.mul_pos hReff_pos hR_pkg)
      have hL : inv R_pkg * (R_eff * R_pkg) = R_eff := by
        rw [mul_comm R_eff R_pkg, ← mul_assoc (inv R_pkg) R_pkg R_eff,
            inv_mul_cancel (ne_of_gt hR_pkg), one_mul]
      have hR : inv R_eff * (R_eff * R_pkg) = R_pkg := by
        rw [← mul_assoc (inv R_eff) R_eff R_pkg, inv_mul_cancel hReff_ne, one_mul]
      rw [hL, hR] at hm; exact hm
    have h_budget_eq :
        maxSafePowerHeadroom T_Jmax T_amb R_eff =
          maxSafePowerHeadroom T_Jmax T_amb R_pkg + (T_Jmax - T_amb) * N_via / R_via := by
      unfold maxSafePowerHeadroom
      calc (T_Jmax - T_amb) / R_eff
        _ = (T_Jmax - T_amb) * ((1 : F) / R_eff) := by
          rw [h_inv_eq R_eff, ← div_eq_mul_inv]
        _ = (T_Jmax - T_amb) * ((1 : F) / R_pkg + N_via / R_via) := by rw [h_par]
        _ = (T_Jmax - T_amb) * ((1 : F) / R_pkg) + (T_Jmax - T_amb) * (N_via / R_via) :=
          mul_add (T_Jmax - T_amb) ((1 : F) / R_pkg) (N_via / R_via)
        _ = (T_Jmax - T_amb) / R_pkg + (T_Jmax - T_amb) * N_via / R_via := by
          rw [h_inv_eq R_pkg, ← div_eq_mul_inv (T_Jmax - T_amb) R_pkg,
              div_eq_mul_inv N_via R_via,
              ← mul_assoc (T_Jmax - T_amb) N_via (inv R_via),
              ← div_eq_mul_inv ((T_Jmax - T_amb) * N_via) R_via]
    have h_budget_diff :
        maxSafePowerHeadroom T_Jmax T_amb R_eff -
          maxSafePowerHeadroom T_Jmax T_amb R_pkg =
          (T_Jmax - T_amb) * N_via / R_via := by
      rw [h_budget_eq,
          add_comm (maxSafePowerHeadroom T_Jmax T_amb R_pkg) ((T_Jmax - T_amb) * N_via / R_via),
          add_sub_cancel]
    have h_gain_pos : (0 : F) < (T_Jmax - T_amb) * N_via / R_via :=
      div_pos (OrderedField.mul_pos (sub_pos_of_lt h_headroom) hN_via) hR_via
    have h_budget_lt :
        maxSafePowerHeadroom T_Jmax T_amb R_pkg <
          maxSafePowerHeadroom T_Jmax T_amb R_eff := by
      apply lt_of_sub_pos; rw [h_budget_diff]; exact h_gain_pos
    exact ⟨hReff_pos, hReff_lt_pkg, h_budget_eq, h_budget_diff, h_budget_lt⟩
  have h_num_pos : (0 : F) < R_pkg * R_via := OrderedField.mul_pos hR_pkg hR_via
  have h_den_pos : (0 : F) < R_via + N_via * R_pkg :=
    add_pos hR_via (OrderedField.mul_pos hN_via hR_pkg)
  have h_via_eff_pos : (0 : F) < R_via_eff := div_pos h_num_pos h_den_pos
  have h_via_eff_ne : R_via_eff ≠ 0 := ne_of_gt h_via_eff_pos
  have h_via_eff_par : (1 : F) / R_via_eff = (1 : F) / R_pkg + N_via / R_via := by
    apply eq_of_mul_right_cancel h_via_eff_ne
    rw [div_mul_cancel 1 h_via_eff_ne]
    apply Eq.symm
    change ((1 : F) / R_pkg + N_via / R_via) * ((R_pkg * R_via) / (R_via + N_via * R_pkg)) = 1
    have h_cross :
        ((1 : F) / R_pkg + N_via / R_via) * (R_pkg * R_via) = R_via + N_via * R_pkg := by
      rw [add_mul]
      have h1 : ((1 : F) / R_pkg) * (R_pkg * R_via) = R_via := by
        rw [← mul_assoc ((1 : F) / R_pkg) R_pkg R_via,
            div_mul_cancel 1 (ne_of_gt hR_pkg), one_mul]
      have h2 : (N_via / R_via) * (R_pkg * R_via) = N_via * R_pkg := by
        rw [mul_comm R_pkg R_via, ← mul_assoc (N_via / R_via) R_via R_pkg,
            div_mul_cancel N_via (ne_of_gt hR_via)]
      rw [h1, h2]
    rw [div_eq_mul_inv (R_pkg * R_via) (R_via + N_via * R_pkg),
        ← mul_assoc ((1 : F) / R_pkg + N_via / R_via) (R_pkg * R_via) _,
        h_cross, mul_inv_cancel (ne_of_gt h_den_pos)]
  have h_via_eff_lt : R_via_eff < R_pkg :=
    (h_par_any R_via_eff h_via_eff_ne h_via_eff_par).2.1
  exact ⟨h_safety_iff, h_antitone_amb, h_antitone_res,
         ⟨h_via_eff_pos, h_via_eff_lt, h_via_eff_par⟩, h_par_any⟩

/-- Coupled Newton-conduction and Stefan–Boltzmann radiative heat rejection secant factorization
    and strict monotonicity on `0 < T_1 < T_2`. -/
theorem coupled_conduction_radiative_rejection_strict_monotone
    {F : Type u} [OrderedField F]
    (G_th T_amb eps sigma T_sky : F)
    (hG_nn : (0 : F) ≤ G_th)
    (heps_nn : (0 : F) ≤ eps)
    (hsigma_nn : (0 : F) ≤ sigma)
    (h_active : (0 : F) < G_th ∨ ((0 : F) < eps ∧ (0 : F) < sigma)) :
    (∀ (T_1 T_2 : F),
      coupledElectrothermalRejection G_th T_amb eps sigma T_sky T_2 -
        coupledElectrothermalRejection G_th T_amb eps sigma T_sky T_1 =
      (T_2 - T_1) * (G_th + eps * sigma * ((T_2 + T_1) * (sq T_2 + sq T_1)))) ∧
    (∀ (T_1 T_2 : F), (0 : F) ≤ T_1 → T_1 < T_2 → rsw_pow4 T_1 < rsw_pow4 T_2) ∧
    (∀ (T_1 T_2 : F), (0 : F) < T_1 → T_1 < T_2 →
      coupledElectrothermalRejection G_th T_amb eps sigma T_sky T_1 <
        coupledElectrothermalRejection G_th T_amb eps sigma T_sky T_2 ∧
      G_th * (T_2 - T_1) ≤
        coupledElectrothermalRejection G_th T_amb eps sigma T_sky T_2 -
          coupledElectrothermalRejection G_th T_amb eps sigma T_sky T_1) := by
  have ltOfLeOfLt : ∀ {a b c : F}, a ≤ b → b < c → a < c := by
    intro a b c hab hbc
    cases (le_iff_lt_or_eq a b).mp hab with
    | inl hlt => exact OrderedField.lt_trans hlt hbc
    | inr heq => rw [heq]; exact hbc
  have h_secant :
      ∀ (T_1 T_2 : F),
        coupledElectrothermalRejection G_th T_amb eps sigma T_sky T_2 -
          coupledElectrothermalRejection G_th T_amb eps sigma T_sky T_1 =
        (T_2 - T_1) * (G_th + eps * sigma * ((T_2 + T_1) * (sq T_2 + sq T_1))) := by
    intro T_1 T_2
    unfold coupledElectrothermalRejection
    have h_split : ∀ (a b c d : F), (a + b) - (c + d) = (a - c) + (b - d) := fun a b c d => by
      rw [sub_eq_add_neg (a + b) (c + d), neg_add,
          add_add_add_comm a b (-c) (-d),
          ← sub_eq_add_neg a c, ← sub_eq_add_neg b d]
    have h_cond :
        G_th * (T_2 - T_amb) - G_th * (T_1 - T_amb) = (T_2 - T_1) * G_th := by
      rw [← mul_sub G_th (T_2 - T_amb) (T_1 - T_amb)]
      have h_t : (T_2 - T_amb) - (T_1 - T_amb) = T_2 - T_1 := by
        rw [sub_eq_add_neg (T_2 - T_amb) (T_1 - T_amb),
            neg_sub T_1 T_amb, sub_add_sub_cancel T_2 T_amb T_1]
      rw [h_t, mul_comm G_th (T_2 - T_1)]
    have h_rad :
        eps * sigma * (rsw_pow4 T_2 - rsw_pow4 T_sky) -
          eps * sigma * (rsw_pow4 T_1 - rsw_pow4 T_sky) =
        (T_2 - T_1) * (eps * sigma * ((T_2 + T_1) * (sq T_2 + sq T_1))) := by
      rw [← mul_sub (eps * sigma) (rsw_pow4 T_2 - rsw_pow4 T_sky) (rsw_pow4 T_1 - rsw_pow4 T_sky),
          quartic_flux_diff_factorization T_1 T_2 T_sky,
          ← mul_assoc (eps * sigma) (T_2 - T_1) _,
          mul_comm (eps * sigma) (T_2 - T_1),
          mul_assoc (T_2 - T_1) (eps * sigma) _]
    rw [h_split, h_cond, h_rad, ← mul_add (T_2 - T_1) G_th _]
  have h_pow4_mono :
      ∀ (T_1 T_2 : F), (0 : F) ≤ T_1 → T_1 < T_2 → rsw_pow4 T_1 < rsw_pow4 T_2 := by
    intro T_1 T_2 hT1_nn h12
    have hT2_pos : (0 : F) < T_2 := ltOfLeOfLt hT1_nn h12
    apply lt_of_sub_pos
    have h_fact := quartic_flux_diff_factorization T_1 T_2 0
    have h_p4_0 : rsw_pow4 (0 : F) = 0 := by unfold rsw_pow4 sq; rw [mul_zero, mul_zero]
    rw [h_p4_0, sub_zero, sub_zero] at h_fact
    rw [h_fact]
    exact OrderedField.mul_pos (sub_pos_of_lt h12)
      (OrderedField.mul_pos
        (add_pos_of_pos_of_nonneg hT2_pos hT1_nn)
        (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (ne_of_gt hT2_pos)) (sq_nonneg T_1)))
  have h_strict :
      ∀ (T_1 T_2 : F), (0 : F) < T_1 → T_1 < T_2 →
        coupledElectrothermalRejection G_th T_amb eps sigma T_sky T_1 <
          coupledElectrothermalRejection G_th T_amb eps sigma T_sky T_2 ∧
        G_th * (T_2 - T_1) ≤
          coupledElectrothermalRejection G_th T_amb eps sigma T_sky T_2 -
            coupledElectrothermalRejection G_th T_amb eps sigma T_sky T_1 := by
    intro T_1 T_2 hT1 h12
    have hT2 : (0 : F) < T_2 := OrderedField.lt_trans hT1 h12
    have hdT_pos : (0 : F) < T_2 - T_1 := sub_pos_of_lt h12
    let K4 := (T_2 + T_1) * (sq T_2 + sq T_1)
    have hK4_pos : (0 : F) < K4 :=
      OrderedField.mul_pos (add_pos hT2 hT1)
        (add_pos (sq_pos_of_ne_zero (ne_of_gt hT2)) (sq_pos_of_ne_zero (ne_of_gt hT1)))
    have h_es_nn : (0 : F) ≤ eps * sigma := mul_nonneg heps_nn hsigma_nn
    have h_rad_slope_nn : (0 : F) ≤ eps * sigma * K4 := mul_nonneg h_es_nn (le_of_lt hK4_pos)
    have h_tot_slope_pos : (0 : F) < G_th + eps * sigma * K4 := by
      cases h_active with
      | inl hG_pos => exact add_pos_of_pos_of_nonneg hG_pos h_rad_slope_nn
      | inr h_rad_pos =>
        exact add_pos_of_nonneg_of_pos hG_nn
          (OrderedField.mul_pos (OrderedField.mul_pos h_rad_pos.1 h_rad_pos.2) hK4_pos)
    have h_q_lt :
        coupledElectrothermalRejection G_th T_amb eps sigma T_sky T_1 <
          coupledElectrothermalRejection G_th T_amb eps sigma T_sky T_2 := by
      apply lt_of_sub_pos; rw [h_secant T_1 T_2]
      exact OrderedField.mul_pos hdT_pos h_tot_slope_pos
    have h_lin_lb :
        G_th * (T_2 - T_1) ≤
          coupledElectrothermalRejection G_th T_amb eps sigma T_sky T_2 -
            coupledElectrothermalRejection G_th T_amb eps sigma T_sky T_1 := by
      apply efuse_le_of_sub_nonneg
      rw [h_secant T_1 T_2, mul_add (T_2 - T_1) G_th (eps * sigma * K4),
          mul_comm (T_2 - T_1) G_th,
          add_comm (G_th * (T_2 - T_1)) ((T_2 - T_1) * (eps * sigma * K4)),
          add_sub_cancel]
      exact mul_nonneg (le_of_lt hdT_pos) h_rad_slope_nn
    exact ⟨h_q_lt, h_lin_lb⟩
  exact ⟨h_secant, h_pow4_mono, h_strict⟩

/-- Coupled electro-thermal-radiative equilibrium strict uniqueness, dissipative restoring feedback,
    and thermal-via power capacity expansion. -/
theorem electrothermal_radiative_equilibrium_strict_uniqueness
    {F : Type u} [OrderedField F]
    (G_th T_amb eps sigma T_sky : F)
    (hG_nn : (0 : F) ≤ G_th)
    (heps_nn : (0 : F) ≤ eps)
    (hsigma_nn : (0 : F) ≤ sigma)
    (h_active : (0 : F) < G_th ∨ ((0 : F) < eps ∧ (0 : F) < sigma)) :
    let Q_out := coupledElectrothermalRejection G_th T_amb eps sigma T_sky
    (∀ (T_1 T_2 : F), (0 : F) < T_1 → T_1 < T_2 → Q_out T_1 < Q_out T_2) ∧
    (∀ (P_diss T_eq1 T_eq2 : F),
      (0 : F) < T_eq1 → (0 : F) < T_eq2 →
      Q_out T_eq1 = P_diss → Q_out T_eq2 = P_diss → T_eq1 = T_eq2) ∧
    (∀ (P_diss T_eq T : F),
      (0 : F) < T_eq → (0 : F) < T → Q_out T_eq = P_diss →
      (T < T_eq ↔ Q_out T < P_diss) ∧
      (T_eq < T ↔ P_diss < Q_out T) ∧
      (T_eq ≤ T ↔ P_diss ≤ Q_out T) ∧
      ((0 : F) ≤ (Q_out T - P_diss) * (T - T_eq)) ∧
      (T ≠ T_eq → (0 : F) < (Q_out T - P_diss) * (T - T_eq))) ∧
    (∀ (T_Jmax R_pkg R_via N_via R_eff : F),
      T_amb < T_Jmax →
      (0 : F) < R_pkg → (0 : F) < R_via → (0 : F) < N_via →
      R_eff ≠ 0 →
      (1 : F) / R_eff = (1 : F) / R_pkg + N_via / R_via →
      G_th = (1 : F) / R_eff →
      Q_out T_Jmax =
        maxSafePowerHeadroom T_Jmax T_amb R_pkg +
          (T_Jmax - T_amb) * N_via / R_via +
          eps * sigma * (rsw_pow4 T_Jmax - rsw_pow4 T_sky) ∧
      ((0 : F) ≤ T_sky → T_sky < T_Jmax → (0 : F) < eps → (0 : F) < sigma →
        maxSafePowerHeadroom T_Jmax T_amb R_pkg < maxSafePowerHeadroom T_Jmax T_amb R_eff ∧
        maxSafePowerHeadroom T_Jmax T_amb R_eff < Q_out T_Jmax ∧
        (∀ (P_diss T_eq : F), (0 : F) < T_eq → Q_out T_eq = P_diss →
          (T_eq ≤ T_Jmax ↔ P_diss ≤ Q_out T_Jmax)))) := by
  intro Q_out
  have ltOfLeOfLt : ∀ {a b c : F}, a ≤ b → b < c → a < c := by
    intro a b c hab hbc
    cases (le_iff_lt_or_eq a b).mp hab with
    | inl hlt => exact OrderedField.lt_trans hlt hbc
    | inr heq => rw [heq]; exact hbc
  have h_mono_pack :=
    coupled_conduction_radiative_rejection_strict_monotone
      G_th T_amb eps sigma T_sky hG_nn heps_nn hsigma_nn h_active
  have h_strict_mono :
      ∀ (T_1 T_2 : F), (0 : F) < T_1 → T_1 < T_2 → Q_out T_1 < Q_out T_2 :=
    fun T_1 T_2 hT1 h12 => (h_mono_pack.2.2 T_1 T_2 hT1 h12).1
  have h_unique :
      ∀ (P_diss T_eq1 T_eq2 : F),
        (0 : F) < T_eq1 → (0 : F) < T_eq2 →
        Q_out T_eq1 = P_diss → Q_out T_eq2 = P_diss → T_eq1 = T_eq2 := by
    intro P_diss T_eq1 T_eq2 hT1 hT2 hQ1 hQ2
    have hQ_eq : Q_out T_eq1 = Q_out T_eq2 := hQ1.trans hQ2.symm
    cases OrderedField.lt_trichotomy T_eq1 T_eq2 with
    | inl h12 =>
      have hlt : Q_out T_eq1 < Q_out T_eq2 := h_strict_mono T_eq1 T_eq2 hT1 h12
      rw [hQ_eq] at hlt; exact False.elim (OrderedField.lt_irrefl (Q_out T_eq2) hlt)
    | inr hrest =>
      cases hrest with
      | inl heq => exact heq
      | inr h21 =>
        have hlt : Q_out T_eq2 < Q_out T_eq1 := h_strict_mono T_eq2 T_eq1 hT2 h21
        rw [hQ_eq] at hlt; exact False.elim (OrderedField.lt_irrefl (Q_out T_eq2) hlt)
  have h_feedback :
      ∀ (P_diss T_eq T : F),
        (0 : F) < T_eq → (0 : F) < T → Q_out T_eq = P_diss →
        (T < T_eq ↔ Q_out T < P_diss) ∧
        (T_eq < T ↔ P_diss < Q_out T) ∧
        (T_eq ≤ T ↔ P_diss ≤ Q_out T) ∧
        ((0 : F) ≤ (Q_out T - P_diss) * (T - T_eq)) ∧
        (T ≠ T_eq → (0 : F) < (Q_out T - P_diss) * (T - T_eq)) := by
    intro P_diss T_eq T hTeq hT hQeq
    have h_lt_left : T < T_eq ↔ Q_out T < P_diss := by
      constructor
      · intro hlt; rw [← hQeq]; exact h_strict_mono T T_eq hT hlt
      · intro hQlt
        cases OrderedField.lt_trichotomy T T_eq with
        | inl hlt => exact hlt
        | inr hrest =>
          cases hrest with
          | inl heq => rw [heq, hQeq] at hQlt; exact False.elim (OrderedField.lt_irrefl P_diss hQlt)
          | inr hgt =>
            have hQgt : P_diss < Q_out T := by rw [← hQeq]; exact h_strict_mono T_eq T hTeq hgt
            exact False.elim (OrderedField.lt_irrefl (Q_out T) (OrderedField.lt_trans hQlt hQgt))
    have h_lt_right : T_eq < T ↔ P_diss < Q_out T := by
      constructor
      · intro hgt; rw [← hQeq]; exact h_strict_mono T_eq T hTeq hgt
      · intro hQgt
        cases OrderedField.lt_trichotomy T_eq T with
        | inl hgt => exact hgt
        | inr hrest =>
          cases hrest with
          | inl heq => rw [← heq, hQeq] at hQgt; exact False.elim (OrderedField.lt_irrefl P_diss hQgt)
          | inr hlt =>
            have hQlt : Q_out T < P_diss := h_lt_left.mp hlt
            exact False.elim (OrderedField.lt_irrefl P_diss (OrderedField.lt_trans hQgt hQlt))
    have h_le_right : T_eq ≤ T ↔ P_diss ≤ Q_out T := by
      constructor
      · intro hle
        cases (le_iff_lt_or_eq T_eq T).mp hle with
        | inl hgt => exact le_of_lt (h_lt_right.mp hgt)
        | inr heq => rw [← heq, hQeq]; exact le_refl P_diss
      · intro hQle
        cases OrderedField.lt_trichotomy T T_eq with
        | inl hlt =>
          exact False.elim (OrderedField.lt_irrefl P_diss (ltOfLeOfLt hQle (h_lt_left.mp hlt)))
        | inr hrest =>
          cases hrest with
          | inl heq => rw [heq]; exact le_refl T_eq
          | inr hgt => exact le_of_lt hgt
    have h_restoring_strict :
        T ≠ T_eq → (0 : F) < (Q_out T - P_diss) * (T - T_eq) := by
      intro hne
      cases OrderedField.lt_trichotomy T T_eq with
      | inl hlt =>
        have hQlt : Q_out T < P_diss := h_lt_left.mp hlt
        have hprod : (0 : F) < (P_diss - Q_out T) * (T_eq - T) :=
          OrderedField.mul_pos (sub_pos_of_lt hQlt) (sub_pos_of_lt hlt)
        have h_neg_eq :
            (P_diss - Q_out T) * (T_eq - T) = (Q_out T - P_diss) * (T - T_eq) := by
          rw [← neg_sub (Q_out T) P_diss, ← neg_sub T T_eq, neg_mul_neg]
        rw [← h_neg_eq]; exact hprod
      | inr hrest =>
        cases hrest with
        | inl heq => exact False.elim (hne heq)
        | inr hgt => exact OrderedField.mul_pos (sub_pos_of_lt (h_lt_right.mp hgt)) (sub_pos_of_lt hgt)
    have h_restoring_nn : (0 : F) ≤ (Q_out T - P_diss) * (T - T_eq) := by
      cases OrderedField.lt_trichotomy T T_eq with
      | inl hlt =>
        exact le_of_lt (h_restoring_strict (fun heq => OrderedField.lt_irrefl T_eq (heq ▸ hlt)))
      | inr hrest =>
        cases hrest with
        | inl heq => rw [heq, sub_self, mul_zero]; exact le_refl 0
        | inr hgt =>
          exact le_of_lt (h_restoring_strict (fun heq => OrderedField.lt_irrefl T_eq (heq ▸ hgt)))
    exact ⟨h_lt_left, h_lt_right, h_le_right, h_restoring_nn, h_restoring_strict⟩
  have h_via_rad :
      ∀ (T_Jmax R_pkg R_via N_via R_eff : F),
        T_amb < T_Jmax →
        (0 : F) < R_pkg → (0 : F) < R_via → (0 : F) < N_via →
        R_eff ≠ 0 →
        (1 : F) / R_eff = (1 : F) / R_pkg + N_via / R_via →
        G_th = (1 : F) / R_eff →
        Q_out T_Jmax =
          maxSafePowerHeadroom T_Jmax T_amb R_pkg +
            (T_Jmax - T_amb) * N_via / R_via +
            eps * sigma * (rsw_pow4 T_Jmax - rsw_pow4 T_sky) ∧
        ((0 : F) ≤ T_sky → T_sky < T_Jmax → (0 : F) < eps → (0 : F) < sigma →
          maxSafePowerHeadroom T_Jmax T_amb R_pkg < maxSafePowerHeadroom T_Jmax T_amb R_eff ∧
          maxSafePowerHeadroom T_Jmax T_amb R_eff < Q_out T_Jmax ∧
          (∀ (P_diss T_eq : F), (0 : F) < T_eq → Q_out T_eq = P_diss →
            (T_eq ≤ T_Jmax ↔ P_diss ≤ Q_out T_Jmax))) := by
    intro T_Jmax R_pkg R_via N_via R_eff h_head hR_pkg hR_via hN_via hReff_ne h_par hG_eq
    have h_via_pack :=
      (thermal_via_array_power_budget_expansion
        T_Jmax T_amb R_pkg R_via N_via h_head hR_pkg hR_via hN_via).2.2.2.2
        R_eff hReff_ne h_par
    have h_cond_eq :
        G_th * (T_Jmax - T_amb) = maxSafePowerHeadroom T_Jmax T_amb R_eff := by
      unfold maxSafePowerHeadroom
      rw [hG_eq, div_eq_mul_inv 1 R_eff, one_mul,
          mul_comm (inv R_eff) (T_Jmax - T_amb),
          ← div_eq_mul_inv (T_Jmax - T_amb) R_eff]
    have h_decomp :
        Q_out T_Jmax =
          maxSafePowerHeadroom T_Jmax T_amb R_pkg +
            (T_Jmax - T_amb) * N_via / R_via +
            eps * sigma * (rsw_pow4 T_Jmax - rsw_pow4 T_sky) := by
      show G_th * (T_Jmax - T_amb) + eps * sigma * (rsw_pow4 T_Jmax - rsw_pow4 T_sky) = _
      rw [h_cond_eq, h_via_pack.2.2.1]
    refine ⟨h_decomp, ?_⟩
    intro hT_sky_nn hT_sky_lt heps_pos hsigma_pos
    have hTJ_pos : (0 : F) < T_Jmax := ltOfLeOfLt hT_sky_nn hT_sky_lt
    have h_p4_lt : rsw_pow4 T_sky < rsw_pow4 T_Jmax :=
      h_mono_pack.2.1 T_sky T_Jmax hT_sky_nn hT_sky_lt
    have h_rad_pos : (0 : F) < eps * sigma * (rsw_pow4 T_Jmax - rsw_pow4 T_sky) :=
      OrderedField.mul_pos (OrderedField.mul_pos heps_pos hsigma_pos) (sub_pos_of_lt h_p4_lt)
    have h_eff_lt_q : maxSafePowerHeadroom T_Jmax T_amb R_eff < Q_out T_Jmax := by
      apply lt_of_sub_pos
      show (0 : F) <
        (G_th * (T_Jmax - T_amb) + eps * sigma * (rsw_pow4 T_Jmax - rsw_pow4 T_sky)) -
          maxSafePowerHeadroom T_Jmax T_amb R_eff
      rw [h_cond_eq,
          add_comm (maxSafePowerHeadroom T_Jmax T_amb R_eff)
            (eps * sigma * (rsw_pow4 T_Jmax - rsw_pow4 T_sky)),
          add_sub_cancel]
      exact h_rad_pos
    exact ⟨h_via_pack.2.2.2.2, h_eff_lt_q,
      fun P_diss T_eq hTeq hQeq => (h_feedback P_diss T_eq T_Jmax hTeq hTJ_pos hQeq).2.2.1⟩
  exact ⟨h_strict_mono, h_unique, h_feedback, h_via_rad⟩

end ElectrothermalAndRadiativeEquilibrium

/-! ## Part 7: `UGF25` Frobenius Conjugation Automorphism, Anisotropic Norm & `GF5` BIST Compression -/

section Ugf25FrobeniusAndBistCompression

universe u

private def uPow5 {S : SetoidCarrier.{u}} (R : USetoidCommRing S) (x : S.Carrier) : S.Carrier :=
  R.mul (R.mul (R.mul (R.mul x x) x) x) x

private theorem uPow5_congr {S : SetoidCarrier.{u}} (R : USetoidCommRing S)
    {x y : S.Carrier} (h : S.equiv x y) : S.equiv (uPow5 R x) (uPow5 R y) :=
  R.mul_congr (R.mul_congr (R.mul_congr (R.mul_congr h h) h) h) h

/-- Frobenius fifth-power endomorphism `φ(z) = z⁵` on `UGF25` (`𝔽₂₅ = 𝔽₅[α]/(α² - 2)`). -/
def ugf25Frobenius (z : (SetoidProd (UZModSetoid 5) (UZModSetoid 5)).Carrier) :
    (SetoidProd (UZModSetoid 5) (UZModSetoid 5)).Carrier :=
  uPow5 UGF25.toUSetoidCommRing z

/-- Frobenius field norm `N(z) = z · φ(z) = z⁶` on `UGF25`, taking values in `(𝔽₅, 0)`. -/
def ugf25FrobeniusNorm (z : (SetoidProd (UZModSetoid 5) (UZModSetoid 5)).Carrier) :
    (SetoidProd (UZModSetoid 5) (UZModSetoid 5)).Carrier :=
  UGF25.mul z (ugf25Frobenius z)

/-- Compressed 1-symbol `UGF5` (`𝔽₅`) BIST syndrome signature `σ(obs, ref) = (N(obs - ref)).1`. -/
def ugf25BistSyndromeSignature
    (obs ref : (SetoidProd (UZModSetoid 5) (UZModSetoid 5)).Carrier) :
    (UZModSetoid 5).Carrier :=
  (ugf25FrobeniusNorm (UGF25.sub obs ref)).1

private theorem uCommRing_char5_pow5_laws {S : SetoidCarrier.{u}}
    (R : USetoidCommRing S)
    (h5 : S.equiv (R.add (R.add (R.add (R.add R.one R.one) R.one) R.one) R.one) R.zero) :
    (∀ x y : S.Carrier, S.equiv (uPow5 R (R.add x y)) (R.add (uPow5 R x) (uPow5 R y))) ∧
    (∀ x y : S.Carrier, S.equiv (uPow5 R (R.mul x y)) (R.mul (uPow5 R x) (uPow5 R y))) ∧
    (∀ x : S.Carrier, S.equiv (uPow5 R (R.neg x)) (R.neg (uPow5 R x))) ∧
    S.equiv (uPow5 R R.zero) R.zero ∧
    S.equiv (uPow5 R R.one) R.one := by
  let CS := R.toUCommSemiring
  let RG := R.toUSetoidRing
  let five := R.add (R.add (R.add (R.add R.one R.one) R.one) R.one) R.one
  let two := R.add R.one R.one
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    let s := R.add x y
    let a := R.add (R.mul x x) (R.mul y y)
    let b := R.mul x y
    let s2 := R.add a (R.mul two b)
    let alt4 := R.add (R.sub (R.add (R.sub (R.mul (R.mul (R.mul x x) x) x)
                                           (R.mul (R.mul (R.mul x x) x) y))
                                    (R.mul (R.mul x x) (R.mul y y)))
                             (R.mul x (R.mul (R.mul y y) y)))
                      (R.mul (R.mul (R.mul y y) y) y)
    let q4 := R.mul b (R.add a b)
    have hs2 : S.equiv (R.mul s s) s2 :=
      uCommRingNorm_decide R (uListEnv R.zero [x, y])
        (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1)))
        (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
              (.mul (.add .one .one) (.mul (.var 0) (.var 1))))
        rfl
    have hs3 : S.equiv (R.mul (R.mul (R.mul s s) s) s) (R.mul s2 s2) :=
      S.trans (R.mul_congr (R.mul_congr hs2 (S.refl s)) (S.refl s))
        (S.trans (R.mul_assoc s2 s s) (R.mul_congr (S.refl s2) hs2))
    have hs4_decomp : S.equiv (R.mul s2 s2) (R.add alt4 (R.mul five q4)) :=
      uCommRingNorm_decide R (uListEnv R.zero [x, y])
        (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
                    (.mul (.add .one .one) (.mul (.var 0) (.var 1))))
              (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
                    (.mul (.add .one .one) (.mul (.var 0) (.var 1)))))
        (.add
          (.add (.sub (.add (.sub (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0))
                                  (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 1)))
                            (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))))
                      (.mul (.var 0) (.mul (.mul (.var 1) (.var 1)) (.var 1))))
                (.mul (.mul (.mul (.var 1) (.var 1)) (.var 1)) (.var 1)))
          (.mul (.add (.add (.add (.add .one .one) .one) .one) .one)
                (.mul (.mul (.var 0) (.var 1))
                      (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
                            (.mul (.var 0) (.var 1))))))
        rfl
    have hs4 : S.equiv (R.mul (R.mul (R.mul s s) s) s) alt4 :=
      S.trans hs3
        (S.trans hs4_decomp
          (S.trans (R.add_congr (S.refl alt4)
                     (S.trans (R.mul_congr h5 (S.refl q4)) (R.zero_mul q4)))
                   (R.add_zero alt4)))
    have htele : S.equiv (R.mul alt4 s) (R.add (uPow5 R x) (uPow5 R y)) :=
      uCommRingNorm_decide R (uListEnv R.zero [x, y])
        (.mul
          (.add (.sub (.add (.sub (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0))
                                  (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 1)))
                            (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))))
                      (.mul (.var 0) (.mul (.mul (.var 1) (.var 1)) (.var 1))))
                (.mul (.mul (.mul (.var 1) (.var 1)) (.var 1)) (.var 1)))
          (.add (.var 0) (.var 1)))
        (.add (.mul (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)) (.var 0))
              (.mul (.mul (.mul (.mul (.var 1) (.var 1)) (.var 1)) (.var 1)) (.var 1)))
        rfl
    exact S.trans (R.mul_congr hs4 (S.refl s)) htele
  · intro x y
    let x2 := R.mul x x; let y2 := R.mul y y
    let x3 := R.mul x2 x; let y3 := R.mul y2 y
    let x4 := R.mul x3 x; let y4 := R.mul y3 y
    have m2 : S.equiv (R.mul (R.mul x y) (R.mul x y)) (R.mul x2 y2) :=
      uCommSemiring_mul4_swap CS x y x y
    have m3 : S.equiv (R.mul (R.mul (R.mul x y) (R.mul x y)) (R.mul x y)) (R.mul x3 y3) :=
      S.trans (R.mul_congr m2 (S.refl _)) (uCommSemiring_mul4_swap CS x2 y2 x y)
    have m4 : S.equiv (R.mul (R.mul (R.mul (R.mul x y) (R.mul x y)) (R.mul x y)) (R.mul x y))
                      (R.mul x4 y4) :=
      S.trans (R.mul_congr m3 (S.refl _)) (uCommSemiring_mul4_swap CS x3 y3 x y)
    exact S.trans (R.mul_congr m4 (S.refl _)) (uCommSemiring_mul4_swap CS x4 y4 x y)
  · intro x
    let nx := R.neg x; let x2 := R.mul x x; let x3 := R.mul x2 x; let x4 := R.mul x3 x
    have n2 : S.equiv (R.mul nx nx) x2 := uRing_neg_mul_neg RG x x
    have n3 : S.equiv (R.mul (R.mul nx nx) nx) (R.neg x3) :=
      S.trans (R.mul_congr n2 (S.refl nx)) (uRing_mul_neg RG x2 x)
    have n4 : S.equiv (R.mul (R.mul (R.mul nx nx) nx) nx) x4 :=
      S.trans (R.mul_congr n3 (S.refl nx)) (uRing_neg_mul_neg RG x3 x)
    exact S.trans (R.mul_congr n4 (S.refl nx)) (uRing_mul_neg RG x4 x)
  · exact R.mul_zero _
  · have o2 : S.equiv (R.mul R.one R.one) R.one := R.mul_one R.one
    have o3 : S.equiv (R.mul (R.mul R.one R.one) R.one) R.one := S.trans (R.mul_congr o2 (S.refl _)) o2
    have o4 : S.equiv (R.mul (R.mul (R.mul R.one R.one) R.one) R.one) R.one :=
      S.trans (R.mul_congr o3 (S.refl _)) o2
    exact S.trans (R.mul_congr o4 (S.refl _)) o2

/-- Frobenius fifth-power conjugation automorphism on `UGF25` (`φ(a, b) ≈ (a, -b)`). -/
theorem ugf25_frobenius_conjugation_automorphism
    (z w : (SetoidProd (UZModSetoid 5) (UZModSetoid 5)).Carrier) :
    (SetoidProd (UZModSetoid 5) (UZModSetoid 5)).equiv
      (ugf25Frobenius z) (z.1, (UZModCommRing 5).neg z.2) ∧
    (SetoidProd (UZModSetoid 5) (UZModSetoid 5)).equiv
      (ugf25Frobenius (UGF25.add z w))
      (UGF25.add (ugf25Frobenius z) (ugf25Frobenius w)) ∧
    (SetoidProd (UZModSetoid 5) (UZModSetoid 5)).equiv
      (ugf25Frobenius (UGF25.mul z w))
      (UGF25.mul (ugf25Frobenius z) (ugf25Frobenius w)) ∧
    (SetoidProd (UZModSetoid 5) (UZModSetoid 5)).equiv
      (ugf25Frobenius (ugf25Frobenius z)) z := by
  let S5 := UZModSetoid 5
  let R5 := UZModCommRing 5
  let S25 := SetoidProd S5 S5
  let R25 := UGF25.toUSetoidCommRing
  have h5_R5 : S5.equiv (R5.add (R5.add (R5.add (R5.add R5.one R5.one) R5.one) R5.one) R5.one) R5.zero :=
    ⟨⟨1, 0⟩, rfl⟩
  have h5_R25 : S25.equiv (R25.add (R25.add (R25.add (R25.add R25.one R25.one) R25.one) R25.one) R25.one) R25.zero :=
    ⟨h5_R5, S5.refl R5.zero⟩
  have laws5 := uCommRing_char5_pow5_laws R5 h5_R5
  have laws25 := uCommRing_char5_pow5_laws R25 h5_R25
  have h_nat_fermat : ∀ n : Nat, S5.equiv (uPow5 R5 ⟨n, 0⟩) ⟨n, 0⟩ := fun n => by
    induction n with
    | zero => exact laws5.2.2.2.1
    | succ k ih => exact S5.trans (laws5.1 ⟨k, 0⟩ R5.one) (R5.add_congr ih laws5.2.2.2.2)
  have h_fermat : ∀ x : S5.Carrier, S5.equiv (uPow5 R5 x) x := fun x => by
    have hx_split : S5.equiv x (R5.add ⟨x.pos, 0⟩ (R5.neg ⟨x.neg, 0⟩)) :=
      uQuotientRing_coarsens UGrothIntRing (uIntModIdeal 5)
        (by show x.pos + (0 + x.neg) = (x.pos + 0) + x.neg; rw [uNat_zero_add x.neg]; rfl)
    exact S5.trans (uPow5_congr R5 hx_split)
      (S5.trans (laws5.1 ⟨x.pos, 0⟩ (R5.neg ⟨x.neg, 0⟩))
        (S5.trans
          (R5.add_congr (h_nat_fermat x.pos)
            (S5.trans (laws5.2.2.1 ⟨x.neg, 0⟩) (R5.neg_congr (h_nat_fermat x.neg))))
          (S5.symm hx_split)))
  have h_embed_mul : ∀ a b : S5.Carrier,
      S25.equiv (R25.mul (a, R5.zero) (b, R5.zero)) (R5.mul a b, R5.zero) := fun a b =>
    ⟨S5.trans (R5.add_congr (S5.refl _)
        (S5.trans (R5.mul_congr (S5.refl _) (R5.zero_mul R5.zero)) (R5.mul_zero _)))
        (R5.add_zero _),
     S5.trans (R5.add_congr
       (S5.trans (R5.add_congr (R5.mul_zero a) (R5.zero_mul b)) (R5.add_zero R5.zero))
       (S5.trans (R5.mul_congr (S5.refl _) (R5.zero_mul R5.zero)) (R5.mul_zero _)))
       (R5.add_zero R5.zero)⟩
  have h_scalar_frob : ∀ a : S5.Carrier, S25.equiv (ugf25Frobenius (a, R5.zero)) (a, R5.zero) := fun a =>
    have s2 : S25.equiv (R25.mul (a, R5.zero) (a, R5.zero)) (R5.mul a a, R5.zero) := h_embed_mul a a
    have s3 : S25.equiv (R25.mul (R25.mul (a, R5.zero) (a, R5.zero)) (a, R5.zero))
                        (R5.mul (R5.mul a a) a, R5.zero) :=
      S25.trans (R25.mul_congr s2 (S25.refl _)) (h_embed_mul (R5.mul a a) a)
    have s4 : S25.equiv (R25.mul (R25.mul (R25.mul (a, R5.zero) (a, R5.zero)) (a, R5.zero)) (a, R5.zero))
                        (R5.mul (R5.mul (R5.mul a a) a) a, R5.zero) :=
      S25.trans (R25.mul_congr s3 (S25.refl _)) (h_embed_mul _ a)
    have s5 : S25.equiv (ugf25Frobenius (a, R5.zero)) (uPow5 R5 a, R5.zero) :=
      S25.trans (R25.mul_congr s4 (S25.refl _)) (h_embed_mul _ a)
    S25.trans s5 ⟨h_fermat a, S5.refl R5.zero⟩
  have h_alpha_frob : S25.equiv (ugf25Frobenius (R5.zero, R5.one)) (R5.zero, R5.neg R5.one) := by
    let al : S25.Carrier := (R5.zero, R5.one)
    have a2 : S25.equiv (R25.mul al al) (⟨2, 0⟩, R5.zero) := ⟨⟨⟨0, 0⟩, rfl⟩, ⟨⟨0, 0⟩, rfl⟩⟩
    have a3 : S25.equiv (R25.mul (R25.mul al al) al) (R5.zero, ⟨2, 0⟩) :=
      S25.trans (R25.mul_congr a2 (S25.refl al)) ⟨⟨⟨0, 0⟩, rfl⟩, ⟨⟨0, 0⟩, rfl⟩⟩
    have a4 : S25.equiv (R25.mul (R25.mul (R25.mul al al) al) al) (⟨4, 0⟩, R5.zero) :=
      S25.trans (R25.mul_congr a3 (S25.refl al)) ⟨⟨⟨0, 0⟩, rfl⟩, ⟨⟨0, 0⟩, rfl⟩⟩
    exact S25.trans (R25.mul_congr a4 (S25.refl al)) ⟨⟨⟨0, 0⟩, rfl⟩, ⟨⟨1, 0⟩, rfl⟩⟩
  have h_conj : ∀ u : S25.Carrier, S25.equiv (ugf25Frobenius u) (u.1, R5.neg u.2) := fun u => by
    have hu_decomp : S25.equiv u (R25.add (u.1, R5.zero) (R25.mul (u.2, R5.zero) (R5.zero, R5.one))) :=
      ⟨S5.symm (S5.trans
        (R5.add_congr (S5.refl u.1)
          (S5.trans (R5.add_congr (R5.mul_zero u.2)
            (S5.trans (R5.mul_congr (S5.refl _) (R5.zero_mul R5.one)) (R5.mul_zero _)))
            (R5.add_zero R5.zero)))
        (R5.add_zero u.1)),
       S5.symm (S5.trans (R5.zero_add _)
         (S5.trans (R5.add_congr
           (S5.trans (R5.add_congr (R5.mul_one u.2) (R5.zero_mul R5.one)) (R5.add_zero u.2))
           (R5.zero_mul _))
           (R5.add_zero u.2)))⟩
    have h_term2 : S25.equiv (R25.mul (u.2, R5.zero) (R5.zero, R5.neg R5.one))
                             (R5.zero, R5.neg u.2) :=
      ⟨S5.trans (R5.add_congr (R5.mul_zero u.2)
        (S5.trans (R5.mul_congr (S5.refl _) (R5.zero_mul _)) (R5.mul_zero _)))
        (R5.add_zero R5.zero),
       S5.trans (R5.add_congr
         (S5.trans (R5.add_congr
           (S5.trans (uRing_mul_neg R5.toUSetoidRing u.2 R5.one) (R5.neg_congr (R5.mul_one u.2)))
           (R5.zero_mul (R5.neg R5.one)))
           (R5.add_zero (R5.neg u.2)))
         (R5.zero_mul _))
         (R5.add_zero (R5.neg u.2))⟩
    exact S25.trans (uPow5_congr R25 hu_decomp)
      (S25.trans (laws25.1 (u.1, R5.zero) (R25.mul (u.2, R5.zero) (R5.zero, R5.one)))
        (S25.trans
          (R25.add_congr (h_scalar_frob u.1)
            (S25.trans (laws25.2.1 (u.2, R5.zero) (R5.zero, R5.one))
              (S25.trans (R25.mul_congr (h_scalar_frob u.2) h_alpha_frob) h_term2)))
          ⟨R5.add_zero u.1, R5.zero_add (R5.neg u.2)⟩))
  have h_mid : S25.equiv ((ugf25Frobenius z).1, R5.neg (ugf25Frobenius z).2)
                         (z.1, R5.neg (R5.neg z.2)) :=
    ⟨(h_conj z).1, R5.neg_congr (h_conj z).2⟩
  have h_invol : S25.equiv (ugf25Frobenius (ugf25Frobenius z)) z :=
    S25.trans (h_conj (ugf25Frobenius z))
      (S25.trans h_mid ⟨S5.refl z.1, uRing_neg_neg R5.toUSetoidRing z.2⟩)
  exact ⟨h_conj z, laws25.1 z w, laws25.2.1 z w, h_invol⟩

/-- Anisotropic Frobenius norm (`N(z) ≈ (a² - 2b², 0)`) and prime-subfield zero-iff-zero descent on `UGF25`. -/
theorem ugf25_anisotropic_norm_zero_iff_zero
    (z w : (SetoidProd (UZModSetoid 5) (UZModSetoid 5)).Carrier) :
    (SetoidProd (UZModSetoid 5) (UZModSetoid 5)).equiv
      (ugf25FrobeniusNorm z)
      ((UZModCommRing 5).sub ((UZModCommRing 5).mul z.1 z.1)
         ((UZModCommRing 5).mul ⟨2, 0⟩ ((UZModCommRing 5).mul z.2 z.2)),
       (UZModCommRing 5).zero) ∧
    (SetoidProd (UZModSetoid 5) (UZModSetoid 5)).equiv
      (ugf25FrobeniusNorm (UGF25.mul z w))
      (UGF25.mul (ugf25FrobeniusNorm z) (ugf25FrobeniusNorm w)) ∧
    ((SetoidProd (UZModSetoid 5) (UZModSetoid 5)).equiv (ugf25FrobeniusNorm z) UGF25.zero ↔
      (SetoidProd (UZModSetoid 5) (UZModSetoid 5)).equiv z UGF25.zero) ∧
    ((UZModSetoid 5).equiv (ugf25FrobeniusNorm z).1 (UZModCommRing 5).zero ↔
      (SetoidProd (UZModSetoid 5) (UZModSetoid 5)).equiv z UGF25.zero) := by
  let S5 := UZModSetoid 5
  let R5 := UZModCommRing 5
  let S25 := SetoidProd S5 S5
  let R25 := UGF25.toUSetoidCommRing
  have hfrob := ugf25_frobenius_conjugation_automorphism z w
  have h_to_gconj : S25.equiv (ugf25Frobenius z) (uGaloisQuadConj R5 ⟨0, 0⟩ z) :=
    S25.trans hfrob.1
      ⟨S5.symm (S5.trans (R5.add_congr (S5.refl z.1) (R5.zero_mul z.2)) (R5.add_zero z.1)),
       S5.refl (R5.neg z.2)⟩
  have h_gnorm_simp : S5.equiv (uGaloisQuadNorm R5 ⟨0, 0⟩ ⟨2, 0⟩ z)
      (R5.sub (R5.mul z.1 z.1) (R5.mul ⟨2, 0⟩ (R5.mul z.2 z.2))) :=
    uRing_sub_congr R5.toUSetoidRing
      (S5.trans (R5.add_congr (S5.refl _) (R5.zero_mul (R5.mul z.1 z.2))) (R5.add_zero _))
      (S5.refl _)
  have h_form : S25.equiv (ugf25FrobeniusNorm z)
      (R5.sub (R5.mul z.1 z.1) (R5.mul ⟨2, 0⟩ (R5.mul z.2 z.2)), R5.zero) :=
    S25.trans (R25.mul_congr (S25.refl z) h_to_gconj)
      (S25.trans (uGaloisQuad_mul_conj_and_norm_mul R5 ⟨0, 0⟩ ⟨2, 0⟩ z z).1
        ⟨h_gnorm_simp, S5.refl R5.zero⟩)
  have h_mul : S25.equiv (ugf25FrobeniusNorm (UGF25.mul z w))
      (UGF25.mul (ugf25FrobeniusNorm z) (ugf25FrobeniusNorm w)) :=
    S25.trans (R25.mul_congr (S25.refl (UGF25.mul z w)) hfrob.2.2.1)
      (uCommSemiring_mul4_swap R25.toUCommSemiring z w (ugf25Frobenius z) (ugf25Frobenius w))
  have h_zero_of_norm : S25.equiv (ugf25FrobeniusNorm z) UGF25.zero → S25.equiv z UGF25.zero := by
    intro hN0
    apply UGF25.apart_tight z UGF25.zero
    intro hz_sub
    have hsub_eq : S25.equiv (UGF25.sub z UGF25.zero) z :=
      S25.trans (R25.sub_def z R25.zero)
        (S25.trans (R25.add_congr (S25.refl z) (uRing_neg_zero R25.toUSetoidRing))
          (R25.add_zero z))
    have hz : UGF25.apartZero z := UGF25.apart_congr hsub_eq hz_sub
    let zi := UGF25.inv z hz
    have hfrob0 : S25.equiv (ugf25Frobenius z) R25.zero :=
      S25.trans (S25.symm (R25.one_mul (ugf25Frobenius z)))
        (S25.trans
          (R25.mul_congr (S25.symm (uHeytingField_inv_mul_cancel UGF25 z hz)) (S25.refl _))
          (S25.trans (R25.mul_assoc zi z (ugf25Frobenius z))
            (S25.trans (R25.mul_congr (S25.refl zi) hN0) (R25.mul_zero zi))))
    have hz0 : S25.equiv z R25.zero :=
      S25.trans (S25.symm hfrob.2.2.2)
        (S25.trans (uPow5_congr R25 hfrob0) (R25.mul_zero _))
    exact uLocalRing_unit_not_equiv_zero UGF25.toLocalRing hz hz0
  have h_norm_of_zero : S25.equiv z UGF25.zero → S25.equiv (ugf25FrobeniusNorm z) UGF25.zero :=
    fun hz0 => S25.trans (R25.mul_congr hz0 (S25.refl _)) (R25.zero_mul _)
  have h_scalar_iff : S5.equiv (ugf25FrobeniusNorm z).1 R5.zero ↔ S25.equiv z UGF25.zero :=
    ⟨fun hN1 => h_zero_of_norm ⟨hN1, h_form.2⟩,
     fun hz0 => (h_norm_of_zero hz0).1⟩
  exact ⟨h_form, h_mul, ⟨h_zero_of_norm, h_norm_of_zero⟩, h_scalar_iff⟩

/-- Algebraic `UGF25` Frobenius BIST syndrome compression and Galois lane-fault localization. -/
theorem ugf25_frobenius_bist_syndrome_compression
    (obs ref : (SetoidProd (UZModSetoid 5) (UZModSetoid 5)).Carrier) :
    ((UZModSetoid 5).equiv (ugf25BistSyndromeSignature obs ref) (UZModCommRing 5).zero ↔
      (SetoidProd (UZModSetoid 5) (UZModSetoid 5)).equiv obs ref) ∧
    ((SetoidProd (UZModSetoid 5) (UZModSetoid 5)).equiv
      (ugf25Frobenius (UGF25.sub obs ref)) (UGF25.sub obs ref) ↔
      (UZModSetoid 5).equiv obs.2 ref.2) ∧
    ((SetoidProd (UZModSetoid 5) (UZModSetoid 5)).equiv
      (UGF25.add (UGF25.sub obs ref) (ugf25Frobenius (UGF25.sub obs ref))) UGF25.zero ↔
      (UZModSetoid 5).equiv obs.1 ref.1) ∧
    (¬ (SetoidProd (UZModSetoid 5) (UZModSetoid 5)).equiv obs ref →
      ∃ invSig : (UZModSetoid 5).Carrier,
        (UZModSetoid 5).equiv
          ((UZModCommRing 5).mul (ugf25BistSyndromeSignature obs ref) invSig)
          (UZModCommRing 5).one) ∧
    (UZModSetoid 5).equiv
      (ugf25FrobeniusNorm (UGF25.mul obs ref)).1
      ((UZModCommRing 5).mul (ugf25FrobeniusNorm obs).1 (ugf25FrobeniusNorm ref).1) := by
  let S5 := UZModSetoid 5
  let R5 := UZModCommRing 5
  let S25 := SetoidProd S5 S5
  let e := UGF25.sub obs ref
  have h_sub5_zero_iff : ∀ a b : S5.Carrier, S5.equiv (R5.sub a b) R5.zero ↔ S5.equiv a b :=
    fun a b =>
      ⟨fun h0 =>
        have hadd : S5.equiv (R5.add (R5.sub a b) b) (R5.add R5.zero b) :=
          R5.add_congr h0 (S5.refl b)
        have hL : S5.equiv (R5.add (R5.sub a b) b) a :=
          S5.trans (R5.add_congr (R5.sub_def a b) (S5.refl b))
            (S5.trans (R5.add_assoc a (R5.neg b) b)
              (S5.trans (R5.add_congr (S5.refl a) (R5.neg_add_cancel b)) (R5.add_zero a)))
        S5.trans (S5.symm hL) (S5.trans hadd (R5.zero_add b)),
       fun hab =>
        S5.trans (uRing_sub_congr R5.toUSetoidRing hab (S5.refl b))
          (S5.trans (R5.sub_def b b) (R5.add_neg_cancel b))⟩
  have h_e_zero_iff : S25.equiv e UGF25.zero ↔ S25.equiv obs ref :=
    ⟨fun he => ⟨(h_sub5_zero_iff obs.1 ref.1).mp he.1, (h_sub5_zero_iff obs.2 ref.2).mp he.2⟩,
     fun h => ⟨(h_sub5_zero_iff obs.1 ref.1).mpr h.1, (h_sub5_zero_iff obs.2 ref.2).mpr h.2⟩⟩
  have h_double_zero : ∀ d : S5.Carrier, S5.equiv (R5.add d d) R5.zero → S5.equiv d R5.zero := by
    intro d h2d
    have h6_1 : S5.equiv (R5.mul ⟨3, 0⟩ (R5.add R5.one R5.one)) R5.one := ⟨⟨1, 0⟩, rfl⟩
    have h2d_mul : S5.equiv (R5.mul (R5.add R5.one R5.one) d) (R5.add d d) :=
      S5.trans (R5.right_distrib R5.one R5.one d)
        (R5.add_congr (R5.one_mul d) (R5.one_mul d))
    exact S5.trans (S5.symm (R5.one_mul d))
      (S5.trans (R5.mul_congr (S5.symm h6_1) (S5.refl d))
        (S5.trans (R5.mul_assoc ⟨3, 0⟩ (R5.add R5.one R5.one) d)
          (S5.trans (R5.mul_congr (S5.refl ⟨3, 0⟩) (S5.trans h2d_mul h2d))
            (R5.mul_zero ⟨3, 0⟩))))
  have h_frob_e := (ugf25_frobenius_conjugation_automorphism e e).1
  have h_norm_e := (ugf25_anisotropic_norm_zero_iff_zero e e).2.2.2
  have h_sig_iff : S5.equiv (ugf25BistSyndromeSignature obs ref) R5.zero ↔ S25.equiv obs ref :=
    ⟨fun hs => h_e_zero_iff.mp (h_norm_e.mp hs),
     fun h => h_norm_e.mpr (h_e_zero_iff.mpr h)⟩
  have h_lane2_iff : S25.equiv (ugf25Frobenius e) e ↔ S5.equiv obs.2 ref.2 := by
    constructor
    · intro hfix
      have hneg_eq : S5.equiv (R5.neg e.2) e.2 := S5.trans (S5.symm h_frob_e.2) hfix.2
      have h2e : S5.equiv (R5.add e.2 e.2) R5.zero :=
        S5.trans (R5.add_congr (S5.symm hneg_eq) (S5.refl e.2)) (R5.neg_add_cancel e.2)
      exact (h_sub5_zero_iff obs.2 ref.2).mp (h_double_zero e.2 h2e)
    · intro h2
      have he2_0 : S5.equiv e.2 R5.zero := (h_sub5_zero_iff obs.2 ref.2).mpr h2
      have hneg_e2 : S5.equiv (R5.neg e.2) e.2 :=
        S5.trans (R5.neg_congr he2_0)
          (S5.trans (uRing_neg_zero R5.toUSetoidRing) (S5.symm he2_0))
      exact S25.trans h_frob_e ⟨S5.refl e.1, hneg_e2⟩
  have h_lane1_iff : S25.equiv (UGF25.add e (ugf25Frobenius e)) UGF25.zero ↔ S5.equiv obs.1 ref.1 := by
    have htr : S25.equiv (UGF25.add e (ugf25Frobenius e)) (R5.add e.1 e.1, R5.zero) :=
      S25.trans (UGF25.toUSetoidCommRing.add_congr (S25.refl e) h_frob_e)
        ⟨S5.refl (R5.add e.1 e.1), R5.add_neg_cancel e.2⟩
    constructor
    · intro h0
      have h2e1 : S5.equiv (R5.add e.1 e.1) R5.zero := S5.trans (S5.symm htr.1) h0.1
      exact (h_sub5_zero_iff obs.1 ref.1).mp (h_double_zero e.1 h2e1)
    · intro h1
      have he1_0 : S5.equiv e.1 R5.zero := (h_sub5_zero_iff obs.1 ref.1).mpr h1
      have h2e1 : S5.equiv (R5.add e.1 e.1) R5.zero :=
        S5.trans (R5.add_congr he1_0 he1_0) (R5.add_zero R5.zero)
      exact S25.trans htr ⟨h2e1, S5.refl R5.zero⟩
  have h_inv_sig : ¬ S25.equiv obs ref →
      ∃ invSig : S5.Carrier, S5.equiv (R5.mul (ugf25BistSyndromeSignature obs ref) invSig) R5.one := by
    intro hne
    let sig := ugf25BistSyndromeSignature obs ref
    cases hv : uGrothModVal 5 sig with
    | zero =>
      have hs0 : S5.equiv sig R5.zero :=
        (uGrothModVal_eq_zero_iff (Nat.zero_lt_succ 4) sig).mp hv
      exact False.elim (hne (h_sig_iff.mp hs0))
    | succ k =>
      have hapart : UGF5.apartZero sig := ⟨by rw [hv]; exact Nat.zero_lt_succ k⟩
      exact ⟨UGF5.inv sig hapart, UGF5.mul_inv_cancel sig hapart⟩
  have h_hom_norm : S5.equiv (ugf25FrobeniusNorm (UGF25.mul obs ref)).1
      (R5.mul (ugf25FrobeniusNorm obs).1 (ugf25FrobeniusNorm ref).1) := by
    have hm := (ugf25_anisotropic_norm_zero_iff_zero obs ref).2.1
    have ho2 := (ugf25_anisotropic_norm_zero_iff_zero obs obs).1.2
    have hr2 := (ugf25_anisotropic_norm_zero_iff_zero ref ref).1.2
    have hprod_re : S5.equiv (UGF25.mul (ugf25FrobeniusNorm obs) (ugf25FrobeniusNorm ref)).1
        (R5.mul (ugf25FrobeniusNorm obs).1 (ugf25FrobeniusNorm ref).1) :=
      S5.trans
        (R5.add_congr (S5.refl _)
          (S5.trans (R5.mul_congr (S5.refl ⟨2, 0⟩)
            (S5.trans (R5.mul_congr ho2 hr2) (R5.zero_mul R5.zero)))
            (R5.mul_zero ⟨2, 0⟩)))
        (R5.add_zero _)
    exact S5.trans hm.1 hprod_re
  exact ⟨h_sig_iff, h_lane2_iff, h_lane1_iff, h_inv_sig, h_hom_norm⟩

/-- Discrete `GF5 × GF5 → GF5` 2-to-1 symbol BIST signature compressor induced by `UGF25`. -/
def ugf25DiscreteGF5BistSignature (obs ref : GF5 × GF5) : GF5 :=
  uZMod5IsoGF5.fwd.toFun
    (ugf25BistSyndromeSignature
      (uZMod5IsoGF5.bwd.toFun obs.1, uZMod5IsoGF5.bwd.toFun obs.2)
      (uZMod5IsoGF5.bwd.toFun ref.1, uZMod5IsoGF5.bwd.toFun ref.2))

/-- Discrete `GF5 × GF5 → GF5` anisotropic BIST signature compression theorem (`σ(obs, ref) = z0 ↔ obs = ref`). -/
theorem ugf25_discrete_gf5_bist_signature_zero_iff_eq (obs ref : GF5 × GF5) :
    ugf25DiscreteGF5BistSignature obs ref = GF5.z0 ↔ obs = ref := by
  let obsU : (SetoidProd (UZModSetoid 5) (UZModSetoid 5)).Carrier :=
    (uZMod5IsoGF5.bwd.toFun obs.1, uZMod5IsoGF5.bwd.toFun obs.2)
  let refU : (SetoidProd (UZModSetoid 5) (UZModSetoid 5)).Carrier :=
    (uZMod5IsoGF5.bwd.toFun ref.1, uZMod5IsoGF5.bwd.toFun ref.2)
  let sig := ugf25BistSyndromeSignature obsU refU
  have h_core := (ugf25_frobenius_bist_syndrome_compression obsU refU).1
  constructor
  · intro h0
    have hbwd : (UZModSetoid 5).equiv (uZMod5IsoGF5.bwd.toFun (uZMod5IsoGF5.fwd.toFun sig))
                                      (uZMod5IsoGF5.bwd.toFun GF5.z0) :=
      uZMod5IsoGF5.bwd.congr h0
    have hsig0 : (UZModSetoid 5).equiv sig (UZModCommRing 5).zero :=
      (UZModSetoid 5).trans ((UZModSetoid 5).symm (uZMod5IsoGF5.left_inv sig)) hbwd
    have heqU := h_core.mp hsig0
    have h1 : obs.1 = ref.1 :=
      (uZMod5IsoGF5.right_inv obs.1).symm.trans
        ((uZMod5IsoGF5.fwd.congr heqU.1).trans (uZMod5IsoGF5.right_inv ref.1))
    have h2 : obs.2 = ref.2 :=
      (uZMod5IsoGF5.right_inv obs.2).symm.trans
        ((uZMod5IsoGF5.fwd.congr heqU.2).trans (uZMod5IsoGF5.right_inv ref.2))
    cases obs; cases ref; dsimp only at h1 h2; rw [h1, h2]
  · intro heq; rw [heq]
    have h0U : (UZModSetoid 5).equiv (ugf25BistSyndromeSignature refU refU) (UZModCommRing 5).zero :=
      (ugf25_frobenius_bist_syndrome_compression refU refU).1.mpr
        ((SetoidProd (UZModSetoid 5) (UZModSetoid 5)).refl refU)
    exact uZMod5IsoGF5.fwd.congr h0U

end Ugf25FrobeniusAndBistCompression

end AxiomaticCircuits
