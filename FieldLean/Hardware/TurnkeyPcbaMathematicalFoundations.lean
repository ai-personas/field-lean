import FieldLean.Hardware.TurnkeyPcbaComplexSystems

set_option autoImplicit false

/-!
# Turnkey PCBA Mathematical, Geometric, Homological & Categorical Foundations

Zero-axiom (`0` axioms) mathematical foundations for automated printed-circuit-board synthesis,
multi-layer geometry, cross-scale foundry serialization, and parametric component-catalog
optimization:

1. **Submodular SMT Feeder Diminishing Returns & Tropical `UTrop Nat` Bellman Monotonicity**:
   - `skuMaskSubset_refl_and_trans`
   - `turnkeyCost_marginal_feeder_antitone`
   - `skuFeederFee_submodular_diminishing_returns`
   - `turnkeyTropicalBellman_stage_selection_monotone`
2. **Semilattice Two-Cocycle (`δ² Δ = 0`) & Two-Coboundary Trivialization of Shared-Feeder Defect**:
   - `skuMaskUnion_semilattice_assoc`
   - `skuMaskInter_union_cocycle_balance`
   - `feederDefect_semilattice_two_cocycle_identity`
3. **Antitone Galois `%LPC*%` Antipad Plane Excision & Sweep-Line Pruning Soundness**:
   - `pourTouchesBotFeature_antitone_in_antipad_cover`
   - `boxDisjoint_of_strict_x_separation`
   - `excisedPlane_galois_antitone_and_sweepLine_pruning_soundness`
4. **Cyclic `ℤ/4ℤ` Orthogonal `Rot90` Group Action & Minkowski Clearance Invariance**:
   - `rotatePt90_fourfold_identity`
   - `rotatePt90_norm_sq_invariance`
   - `rotateDim90_area_and_perimeter_invariance`
   - `rot90_cyclic_action_and_minkowski_clearance_invariance`
5. **Cross-Scale `1 nm` SKY130 GDSII to `1 µm` RS-274X Gerber `FSLAX33Y33` Quantization**:
   - `nm_to_um_euclid_ediv_emod_decomp`
   - `nm_bbox_enclosed_by_outward_um_pad`
   - `nm_to_um_gerber_quantization_enclosure_and_monotonicity`
6. **Setoid-Enriched Grothendieck Fibration (`UGrothendieck`) & Contravariant Catalog Cost Cocycle**:
   - `feasibleSchematic_covariant_under_catalog_inclusion`
   - `optimal_turnkey_cost_antitone_under_catalog_inclusion`
   - `catalogDesignFiber_grothendieck_fibration_and_contravariant_cost_cocycle`
-/

namespace AxiomaticCircuits

namespace TurnkeyPcba

/-! ## Part 1: Submodular SMT Feeder Diminishing Returns & Tropical `UTrop Nat` Bellman Monotonicity -/

/-- Pointwise SMT feeder-set inclusion `A ⊆ B` on `SkuMask` (padding shorter masks with `false`,
    so every active catalog SKU slot in `A` is also active in `B`). -/
def skuMaskSubset : SkuMask → SkuMask → Prop
  | [], _ => True
  | x :: xs, [] => x = false ∧ skuMaskSubset xs []
  | x :: xs, y :: ys => (x = true → y = true) ∧ skuMaskSubset xs ys

/-- Pointwise relative complement `S \ A` on `SkuMask`: retains solely the active SKU feeder
    slots in stage `S` that are not yet loaded on upstream mask `A`. -/
def skuMaskDiff : SkuMask → SkuMask → SkuMask
  | [], _ => []
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x && !y) :: skuMaskDiff xs ys

/-- Marginal turnkey assembly cost (additive unit placement price + newly introduced SMT feeder
    setup fees `stage.activeSkus \ loadedSkus`) of attaching `stage` onto `loadedSkus`. -/
def turnkeyMarginalStageMicroUsd (fees : List Nat) (loadedSkus : SkuMask)
    (stage : TurnkeyCostVal) : Nat :=
  stage.unitMicroUsd + skuFeederFee fees (skuMaskDiff stage.activeSkus loadedSkus)

/-- Tropical min-plus (`UTrop Nat`) optimal marginal stage-selection valuation over a list of
    candidate downstream circuit stages (`inf` when the candidate set is empty). -/
def turnkeyTropicalMarginalStageSelect (fees : List Nat) (loadedSkus : SkuMask) :
    List TurnkeyCostVal → FieldLean.Core.UTrop Nat
  | [] => .inf
  | stage :: rest =>
    FieldLean.Core.uTropAdd FieldLean.Core.uNatTropValueMonoid
      (.fin (turnkeyMarginalStageMicroUsd fees loadedSkus stage))
      (turnkeyTropicalMarginalStageSelect fees loadedSkus rest)

/-- Tropical min-plus (`UTrop Nat`) Bellman stage-transition valuation minimizing integrated
    turnkey PCBA cost `turnkeyTropicalValuation fees (upstream.combine stage)` over `candidates`. -/
def turnkeyTropicalBellmanTransition (fees : List Nat) (upstream : TurnkeyCostVal) :
    List TurnkeyCostVal → FieldLean.Core.UTrop Nat
  | [] => .inf
  | stage :: rest =>
    FieldLean.Core.uTropAdd FieldLean.Core.uNatTropValueMonoid
      (turnkeyTropicalValuation fees (TurnkeyCostVal.combine upstream stage))
      (turnkeyTropicalBellmanTransition fees upstream rest)

/-- Preorder, union-inclusion, and SMT feeder-fee monotonicity laws for `skuMaskSubset`. -/
theorem skuMaskSubset_refl_and_trans (fees : List Nat) (A B C S : SkuMask) :
    skuMaskSubset A A ∧
    (skuMaskSubset A B → skuMaskSubset B C → skuMaskSubset A C) ∧
    skuMaskSubset A (skuMaskUnion A S) ∧
    (skuMaskSubset A B →
      skuFeederFee fees A + skuFeederFee fees (skuMaskDiff B A) = skuFeederFee fees B ∧
      skuFeederFee fees A ≤ skuFeederFee fees B) := by
  have hRefl : ∀ (M : SkuMask), skuMaskSubset M M := by
    intro M
    induction M with
    | nil => exact trivial
    | cons x xs ih => exact ⟨fun hx => hx, ih⟩
  have hTrans : ∀ {M1 M2 M3 : SkuMask},
      skuMaskSubset M1 M2 → skuMaskSubset M2 M3 → skuMaskSubset M1 M3 := by
    intro M1
    induction M1 with
    | nil => intro _ _ _ _; exact trivial
    | cons x xs ih =>
      intro M2 M3 h12 h23
      cases M2 with
      | nil =>
        cases M3 with
        | nil => exact h12
        | cons z zs =>
          refine ⟨fun hx => ?_, ih h12.2 (trivial : skuMaskSubset [] zs)⟩
          rw [h12.1] at hx; exact nomatch hx
      | cons y ys =>
        cases M3 with
        | nil =>
          refine ⟨?_, ih h12.2 h23.2⟩
          cases x with
          | false => rfl
          | true =>
            have hy : y = true := h12.1 rfl
            rw [h23.1] at hy; exact nomatch hy
        | cons z zs =>
          exact ⟨fun hx => h23.1 (h12.1 hx), ih h12.2 h23.2⟩
  have hUnionLeft : ∀ (M T : SkuMask), skuMaskSubset M (skuMaskUnion M T) := by
    intro M
    induction M with
    | nil => intro _; exact trivial
    | cons x xs ih =>
      intro T
      cases T with
      | nil => exact ⟨fun hx => hx, hRefl xs⟩
      | cons t ts =>
        refine ⟨fun hx => ?_, ih ts⟩
        rw [hx]; rfl
  have hNilR : ∀ (fs : List Nat), skuFeederFee fs [] = 0 := fun fs => by cases fs <;> rfl
  have hEmptySubZero : ∀ (fs : List Nat) (M : SkuMask),
      skuMaskSubset M [] → skuFeederFee fs M = 0 := by
    intro fs M
    induction M generalizing fs with
    | nil => intro _; exact hNilR fs
    | cons x xs ih =>
      intro hm
      cases fs with
      | nil => rfl
      | cons w ws =>
        change (if x then w else 0) + skuFeederFee ws xs = 0
        rw [hm.1]; change 0 + skuFeederFee ws xs = 0
        rw [Nat.zero_add]; exact ih ws hm.2
  have hFeeDecomp : ∀ (fs : List Nat) {M1 M2 : SkuMask},
      skuMaskSubset M1 M2 →
        skuFeederFee fs M1 + skuFeederFee fs (skuMaskDiff M2 M1) = skuFeederFee fs M2 := by
    intro fs M1
    induction M1 generalizing fs with
    | nil =>
      intro M2 _
      cases M2 with
      | nil =>
        change skuFeederFee fs [] + skuFeederFee fs [] = skuFeederFee fs []
        rw [hNilR fs, Nat.zero_add]
      | cons y ys =>
        change skuFeederFee fs [] + skuFeederFee fs (y :: ys) = skuFeederFee fs (y :: ys)
        rw [hNilR fs, Nat.zero_add]
    | cons x xs ih =>
      intro M2 h12
      cases M2 with
      | nil =>
        change skuFeederFee fs (x :: xs) + skuFeederFee fs [] = skuFeederFee fs []
        rw [hEmptySubZero fs (x :: xs) h12, hNilR fs, Nat.zero_add]
      | cons y ys =>
        cases fs with
        | nil => rfl
        | cons w ws =>
          change ((if x then w else 0) + skuFeederFee ws xs) +
              ((if (y && !x) then w else 0) + skuFeederFee ws (skuMaskDiff ys xs)) =
            (if y then w else 0) + skuFeederFee ws ys
          rw [_root_.AxiomaticCircuits.shared_248_n_swap_inner_b
                (if x then w else 0) (skuFeederFee ws xs)
                (if (y && !x) then w else 0) (skuFeederFee ws (skuMaskDiff ys xs)),
              ih ws h12.2]
          have hBit : (if x then w else 0) + (if (y && !x) then w else 0) = (if y then w else 0) := by
            cases x with
            | false => cases y with | false => rfl | true => exact Nat.zero_add w
            | true => cases y with | false => exact nomatch (h12.1 rfl) | true => exact Nat.add_zero w
          rw [hBit]
  refine ⟨hRefl A, hTrans, hUnionLeft A S, fun hAB => ?_⟩
  have hEq := hFeeDecomp fees hAB
  refine ⟨hEq, ?_⟩
  rw [← hEq]
  exact _root_.FieldLean.Core.uNat_le_add_right_param
    (skuFeederFee fees A) (skuFeederFee fees (skuMaskDiff B A))

/-- Exact marginal feeder decomposition and antitonicity of incremental SMT feeder setup fees. -/
theorem turnkeyCost_marginal_feeder_antitone (fees : List Nat) (A B S : SkuMask) :
    (skuFeederFee fees A + skuFeederFee fees (skuMaskDiff S A) =
      skuFeederFee fees (skuMaskUnion A S)) ∧
    (∀ (upstream stage : TurnkeyCostVal),
      turnkeyTotalMicroUsd fees (TurnkeyCostVal.combine upstream stage) =
        turnkeyTotalMicroUsd fees upstream +
          turnkeyMarginalStageMicroUsd fees upstream.activeSkus stage) ∧
    (skuMaskSubset A B →
      skuFeederFee fees (skuMaskDiff S B) +
        skuFeederFee fees (skuMaskInter (skuMaskDiff B A) S) =
          skuFeederFee fees (skuMaskDiff S A) ∧
      skuFeederFee fees (skuMaskDiff S B) ≤ skuFeederFee fees (skuMaskDiff S A) ∧
      ∀ (stage : TurnkeyCostVal),
        turnkeyMarginalStageMicroUsd fees B stage ≤
          turnkeyMarginalStageMicroUsd fees A stage) := by
  have hNilR : ∀ (fs : List Nat), skuFeederFee fs [] = 0 := fun fs => by cases fs <;> rfl
  have hInterNilL : ∀ (m : SkuMask), skuMaskInter [] m = [] := fun m => by cases m <;> rfl
  have hDiffNilR : ∀ (m : SkuMask), skuMaskDiff m [] = m := fun m => by cases m <;> rfl
  have hUnionDiff : ∀ (fs : List Nat) (M T : SkuMask),
      skuFeederFee fs M + skuFeederFee fs (skuMaskDiff T M) =
        skuFeederFee fs (skuMaskUnion M T) := by
    intro fs M
    induction M generalizing fs with
    | nil =>
      intro T
      cases T with
      | nil =>
        change skuFeederFee fs [] + skuFeederFee fs [] = skuFeederFee fs []
        rw [hNilR fs, Nat.add_zero]
      | cons t ts =>
        change skuFeederFee fs [] + skuFeederFee fs (t :: ts) = skuFeederFee fs (t :: ts)
        rw [hNilR fs, Nat.zero_add]
    | cons m ms ih =>
      intro T
      cases T with
      | nil =>
        change skuFeederFee fs (m :: ms) + skuFeederFee fs [] = skuFeederFee fs (m :: ms)
        rw [hNilR fs, Nat.add_zero]
      | cons t ts =>
        cases fs with
        | nil => rfl
        | cons w ws =>
          change ((if m then w else 0) + skuFeederFee ws ms) +
              ((if (t && !m) then w else 0) + skuFeederFee ws (skuMaskDiff ts ms)) =
            (if (m || t) then w else 0) + skuFeederFee ws (skuMaskUnion ms ts)
          rw [_root_.AxiomaticCircuits.shared_248_n_swap_inner_b
                (if m then w else 0) (skuFeederFee ws ms)
                (if (t && !m) then w else 0) (skuFeederFee ws (skuMaskDiff ts ms)),
              ih ws ts]
          have hBit : (if m then w else 0) + (if (t && !m) then w else 0) =
              (if (m || t) then w else 0) := by
            cases m with
            | false => cases t with | false => rfl | true => exact Nat.zero_add w
            | true => cases t with | false => exact Nat.add_zero w | true => exact Nat.add_zero w
          rw [hBit]
  have hCombineSplit : ∀ (upstream stage : TurnkeyCostVal),
      turnkeyTotalMicroUsd fees (TurnkeyCostVal.combine upstream stage) =
        turnkeyTotalMicroUsd fees upstream +
          turnkeyMarginalStageMicroUsd fees upstream.activeSkus stage := by
    intro upstream stage
    unfold turnkeyTotalMicroUsd TurnkeyCostVal.combine turnkeyMarginalStageMicroUsd
    change (upstream.unitMicroUsd + stage.unitMicroUsd) +
        skuFeederFee fees (skuMaskUnion upstream.activeSkus stage.activeSkus) =
      (upstream.unitMicroUsd + skuFeederFee fees upstream.activeSkus) +
        (stage.unitMicroUsd + skuFeederFee fees (skuMaskDiff stage.activeSkus upstream.activeSkus))
    rw [← hUnionDiff fees upstream.activeSkus stage.activeSkus]
    exact _root_.AxiomaticCircuits.shared_248_n_swap_inner_b
      upstream.unitMicroUsd stage.unitMicroUsd
      (skuFeederFee fees upstream.activeSkus)
      (skuFeederFee fees (skuMaskDiff stage.activeSkus upstream.activeSkus))
  have hDiffAnti : ∀ (T : SkuMask) (fs : List Nat) {M1 M2 : SkuMask},
      skuMaskSubset M1 M2 →
        skuFeederFee fs (skuMaskDiff T M2) +
          skuFeederFee fs (skuMaskInter (skuMaskDiff M2 M1) T) =
            skuFeederFee fs (skuMaskDiff T M1) := by
    intro T
    induction T with
    | nil =>
      intro fs M1 M2 _
      cases skuMaskDiff M2 M1 <;>
        (change skuFeederFee fs [] + skuFeederFee fs [] = skuFeederFee fs []; rw [hNilR fs, Nat.add_zero])
    | cons s ss ih =>
      intro fs M1 M2 h12
      cases M2 with
      | nil =>
        cases M1 with
        | nil =>
          change skuFeederFee fs (s :: ss) + skuFeederFee fs [] = skuFeederFee fs (s :: ss)
          rw [hNilR fs, Nat.add_zero]
        | cons a as_ =>
          cases fs with
          | nil => rfl
          | cons w ws =>
            change ((if s then w else 0) + skuFeederFee ws ss) + 0 =
              (if (s && !a) then w else 0) + skuFeederFee ws (skuMaskDiff ss as_)
            rw [Nat.add_zero, h12.1]
            have hSBool : (s && !false) = s := by cases s <;> rfl
            rw [hSBool]
            have hTail := ih ws (M1 := as_) (M2 := []) h12.2
            change skuFeederFee ws (skuMaskDiff ss []) +
                skuFeederFee ws (skuMaskInter [] ss) =
              skuFeederFee ws (skuMaskDiff ss as_) at hTail
            rw [hDiffNilR ss, hInterNilL ss, hNilR ws, Nat.add_zero] at hTail
            rw [hTail]
      | cons b bs =>
        cases M1 with
        | nil =>
          cases fs with
          | nil => rfl
          | cons w ws =>
            change ((if (s && !b) then w else 0) + skuFeederFee ws (skuMaskDiff ss bs)) +
                ((if (b && s) then w else 0) + skuFeederFee ws (skuMaskInter bs ss)) =
              (if s then w else 0) + skuFeederFee ws ss
            have hTail := ih ws (M1 := []) (M2 := bs) (trivial : skuMaskSubset [] bs)
            rw [hDiffNilR bs, hDiffNilR ss] at hTail
            rw [_root_.AxiomaticCircuits.shared_248_n_swap_inner_b
                  (if (s && !b) then w else 0) (skuFeederFee ws (skuMaskDiff ss bs))
                  (if (b && s) then w else 0) (skuFeederFee ws (skuMaskInter bs ss)),
                hTail]
            have hBit : (if (s && !b) then w else 0) + (if (b && s) then w else 0) =
                (if s then w else 0) := by
              cases s with
              | false => cases b <;> rfl
              | true => cases b with | false => exact Nat.add_zero w | true => exact Nat.zero_add w
            rw [hBit]
        | cons a as_ =>
          cases fs with
          | nil => rfl
          | cons w ws =>
            change ((if (s && !b) then w else 0) + skuFeederFee ws (skuMaskDiff ss bs)) +
                ((if ((b && !a) && s) then w else 0) +
                  skuFeederFee ws (skuMaskInter (skuMaskDiff bs as_) ss)) =
              (if (s && !a) then w else 0) + skuFeederFee ws (skuMaskDiff ss as_)
            rw [_root_.AxiomaticCircuits.shared_248_n_swap_inner_b
                  (if (s && !b) then w else 0) (skuFeederFee ws (skuMaskDiff ss bs))
                  (if ((b && !a) && s) then w else 0)
                  (skuFeederFee ws (skuMaskInter (skuMaskDiff bs as_) ss)),
                ih ws h12.2]
            have hBit : (if (s && !b) then w else 0) + (if ((b && !a) && s) then w else 0) =
                (if (s && !a) then w else 0) := by
              cases a with
              | false =>
                cases b with
                | false => cases s with | false => rfl | true => exact Nat.add_zero w
                | true => cases s with | false => rfl | true => exact Nat.zero_add w
              | true =>
                cases b with
                | false => exact nomatch (h12.1 rfl)
                | true => cases s <;> rfl
            rw [hBit]
  refine ⟨hUnionDiff fees A S, hCombineSplit, fun hAB => ?_⟩
  have hEqS := hDiffAnti S fees hAB
  have hLeS : skuFeederFee fees (skuMaskDiff S B) ≤ skuFeederFee fees (skuMaskDiff S A) := by
    rw [← hEqS]
    exact _root_.FieldLean.Core.uNat_le_add_right_param _ _
  refine ⟨hEqS, hLeS, fun stage => ?_⟩
  unfold turnkeyMarginalStageMicroUsd
  have hEqStg := hDiffAnti stage.activeSkus fees hAB
  have hLeStg :
      skuFeederFee fees (skuMaskDiff stage.activeSkus B) ≤
        skuFeederFee fees (skuMaskDiff stage.activeSkus A) := by
    rw [← hEqStg]; exact _root_.FieldLean.Core.uNat_le_add_right_param _ _
  exact Nat.add_le_add (Nat.le_refl stage.unitMicroUsd) hLeStg

/-- Discrete submodular diminishing-marginal-returns theorem for SMT feeder setup fees and turnkey BOMs. -/
theorem skuFeederFee_submodular_diminishing_returns
    (fees : List Nat) {A B : SkuMask} (hSub : skuMaskSubset A B) (S : SkuMask) :
    let amortizedFee := skuFeederFee fees (skuMaskInter (skuMaskDiff B A) S)
    (skuFeederFee fees (skuMaskUnion B S) + skuFeederFee fees A ≤
      skuFeederFee fees (skuMaskUnion A S) + skuFeederFee fees B) ∧
    ((skuFeederFee fees (skuMaskUnion B S) + skuFeederFee fees A) + amortizedFee =
      skuFeederFee fees (skuMaskUnion A S) + skuFeederFee fees B) ∧
    (0 < amortizedFee →
      skuFeederFee fees (skuMaskUnion B S) + skuFeederFee fees A <
        skuFeederFee fees (skuMaskUnion A S) + skuFeederFee fees B) ∧
    (∀ (uA uB uS : Nat),
      turnkeyTotalMicroUsd fees (TurnkeyCostVal.combine ⟨uB, B⟩ ⟨uS, S⟩) +
        turnkeyTotalMicroUsd fees ⟨uA, A⟩ ≤
      turnkeyTotalMicroUsd fees (TurnkeyCostVal.combine ⟨uA, A⟩ ⟨uS, S⟩) +
        turnkeyTotalMicroUsd fees ⟨uB, B⟩) := by
  intro amortizedFee
  have hUnionA := (turnkeyCost_marginal_feeder_antitone fees A B S).1
  have hUnionB := (turnkeyCost_marginal_feeder_antitone fees B B S).1
  have hAntiEq := ((turnkeyCost_marginal_feeder_antitone fees A B S).2.2 hSub).1
  have hExact :
      (skuFeederFee fees (skuMaskUnion B S) + skuFeederFee fees A) + amortizedFee =
        skuFeederFee fees (skuMaskUnion A S) + skuFeederFee fees B := by
    calc (skuFeederFee fees (skuMaskUnion B S) + skuFeederFee fees A) + amortizedFee
      _ = (skuFeederFee fees B + skuFeederFee fees (skuMaskDiff S B)) +
            (skuFeederFee fees A + amortizedFee) := by
          rw [← hUnionB,
              Nat.add_assoc (skuFeederFee fees B + skuFeederFee fees (skuMaskDiff S B))
                (skuFeederFee fees A) amortizedFee]
      _ = (skuFeederFee fees B + skuFeederFee fees A) +
            (skuFeederFee fees (skuMaskDiff S B) + amortizedFee) :=
          _root_.AxiomaticCircuits.shared_248_n_swap_inner_b
            (skuFeederFee fees B) (skuFeederFee fees (skuMaskDiff S B))
            (skuFeederFee fees A) amortizedFee
      _ = (skuFeederFee fees A + skuFeederFee fees B) + skuFeederFee fees (skuMaskDiff S A) := by
          rw [Nat.add_comm (skuFeederFee fees B) (skuFeederFee fees A), hAntiEq]
      _ = (skuFeederFee fees A + skuFeederFee fees (skuMaskDiff S A)) + skuFeederFee fees B := by
          rw [Nat.add_assoc (skuFeederFee fees A) (skuFeederFee fees B) (skuFeederFee fees (skuMaskDiff S A)),
              Nat.add_comm (skuFeederFee fees B) (skuFeederFee fees (skuMaskDiff S A)),
              ← Nat.add_assoc (skuFeederFee fees A) (skuFeederFee fees (skuMaskDiff S A)) (skuFeederFee fees B)]
      _ = skuFeederFee fees (skuMaskUnion A S) + skuFeederFee fees B := by
          rw [hUnionA]
  have hDim :
      skuFeederFee fees (skuMaskUnion B S) + skuFeederFee fees A ≤
        skuFeederFee fees (skuMaskUnion A S) + skuFeederFee fees B := by
    rw [← hExact]; exact _root_.FieldLean.Core.uNat_le_add_right_param _ _
  have hStrict :
      0 < amortizedFee →
        skuFeederFee fees (skuMaskUnion B S) + skuFeederFee fees A <
          skuFeederFee fees (skuMaskUnion A S) + skuFeederFee fees B := by
    intro hPos; rw [← hExact]
    cases hAm : amortizedFee with
    | zero => rw [hAm] at hPos; exact nomatch hPos
    | succ d =>
      rw [Nat.add_succ]
      exact Nat.succ_le_succ (_root_.FieldLean.Core.uNat_le_add_right_param _ d)
  have hTurnkeyLift :
      ∀ (uA uB uS : Nat),
        turnkeyTotalMicroUsd fees (TurnkeyCostVal.combine ⟨uB, B⟩ ⟨uS, S⟩) +
          turnkeyTotalMicroUsd fees ⟨uA, A⟩ ≤
        turnkeyTotalMicroUsd fees (TurnkeyCostVal.combine ⟨uA, A⟩ ⟨uS, S⟩) +
          turnkeyTotalMicroUsd fees ⟨uB, B⟩ := by
    intro uA uB uS
    unfold turnkeyTotalMicroUsd TurnkeyCostVal.combine
    change ((uB + uS) + skuFeederFee fees (skuMaskUnion B S)) + (uA + skuFeederFee fees A) ≤
      ((uA + uS) + skuFeederFee fees (skuMaskUnion A S)) + (uB + skuFeederFee fees B)
    rw [_root_.AxiomaticCircuits.shared_248_n_swap_inner_b
          (uB + uS) (skuFeederFee fees (skuMaskUnion B S)) uA (skuFeederFee fees A),
        _root_.AxiomaticCircuits.shared_248_n_swap_inner_b
          (uA + uS) (skuFeederFee fees (skuMaskUnion A S)) uB (skuFeederFee fees B)]
    have hUnitEq : (uB + uS) + uA = (uA + uS) + uB := by
      rw [Nat.add_comm uB uS, Nat.add_assoc uS uB uA, Nat.add_comm uB uA,
          ← Nat.add_assoc uS uA uB, Nat.add_comm uS uA]
    rw [hUnitEq]
    exact Nat.add_le_add (Nat.le_refl ((uA + uS) + uB)) hDim
  exact ⟨hDim, hExact, hStrict, hTurnkeyLift⟩

/-- Tropical min-plus (`UTrop Nat`) dynamic-programming stage-selection monotonicity theorem. -/
theorem turnkeyTropicalBellman_stage_selection_monotone
    (fees : List Nat) {cA cB : TurnkeyCostVal}
    (hSub : skuMaskSubset cA.activeSkus cB.activeSkus)
    (candidates : List TurnkeyCostVal) :
    let M := FieldLean.Core.uNatTropValueMonoid
    let T := FieldLean.Core.UTropNatIdempSemiring
    (turnkeyTropicalBellmanTransition fees cB candidates =
      FieldLean.Core.uTropMul M
        (turnkeyTropicalValuation fees cB)
        (turnkeyTropicalMarginalStageSelect fees cB.activeSkus candidates)) ∧
    FieldLean.Core.uIdempLe T
      (turnkeyTropicalMarginalStageSelect fees cB.activeSkus candidates)
      (turnkeyTropicalMarginalStageSelect fees cA.activeSkus candidates) ∧
    FieldLean.Core.uIdempLe T
      (FieldLean.Core.uTropMul M
        (turnkeyTropicalBellmanTransition fees cB candidates)
        (turnkeyTropicalValuation fees cA))
      (FieldLean.Core.uTropMul M
        (turnkeyTropicalBellmanTransition fees cA candidates)
        (turnkeyTropicalValuation fees cB)) ∧
    (FieldLean.Core.uIdempLe T
        (turnkeyTropicalValuation fees cB)
        (turnkeyTropicalValuation fees cA) →
      FieldLean.Core.uIdempLe T
        (turnkeyTropicalBellmanTransition fees cB candidates)
        (turnkeyTropicalBellmanTransition fees cA candidates)) := by
  intro M T
  let S := FieldLean.Core.UTropSetoid (FieldLean.Core.DiscreteSetoid Nat)
  have hFact : ∀ (u : TurnkeyCostVal) (cs : List TurnkeyCostVal),
      turnkeyTropicalBellmanTransition fees u cs =
        FieldLean.Core.uTropMul M
          (turnkeyTropicalValuation fees u)
          (turnkeyTropicalMarginalStageSelect fees u.activeSkus cs) := by
    intro u cs
    induction cs with
    | nil => rfl
    | cons stage rest ih =>
      unfold turnkeyTropicalBellmanTransition turnkeyTropicalMarginalStageSelect
      rw [ih]
      have hSplit :=
        (turnkeyCost_marginal_feeder_antitone fees u.activeSkus u.activeSkus stage.activeSkus).2.1
          u stage
      cases turnkeyTropicalMarginalStageSelect fees u.activeSkus rest with
      | inf =>
        unfold turnkeyTropicalValuation
        exact congrArg FieldLean.Core.UTrop.fin hSplit
      | fin r =>
        unfold turnkeyTropicalValuation
        change FieldLean.Core.UTrop.fin
            (FieldLean.Core.uNatMin
              (turnkeyTotalMicroUsd fees (TurnkeyCostVal.combine u stage))
              (turnkeyTotalMicroUsd fees u + r)) =
          FieldLean.Core.UTrop.fin
            (turnkeyTotalMicroUsd fees u +
              FieldLean.Core.uNatMin (turnkeyMarginalStageMicroUsd fees u.activeSkus stage) r)
        rw [hSplit]
        exact congrArg FieldLean.Core.UTrop.fin
          (FieldLean.Core.uNat_add_min_left
            (turnkeyTotalMicroUsd fees u)
            (turnkeyMarginalStageMicroUsd fees u.activeSkus stage) r).symm
  have hNatMinLe : ∀ {a b : Nat}, a ≤ b → FieldLean.Core.uNatMin a b = a := by
    intro a
    induction a with
    | zero => intro _ _; rfl
    | succ a' iha =>
      intro b hab
      cases b with
      | zero => exact nomatch hab
      | succ b' => exact congrArg Nat.succ (iha (Nat.le_of_succ_le_succ hab))
  have hTropAddMono : ∀ {x1 y1 x2 y2 : FieldLean.Core.UTrop Nat},
      FieldLean.Core.uIdempLe T x1 y1 →
      FieldLean.Core.uIdempLe T x2 y2 →
      FieldLean.Core.uIdempLe T (FieldLean.Core.uTropAdd M x1 x2) (FieldLean.Core.uTropAdd M y1 y2) := by
    intro x1 y1 x2 y2 hx hy
    unfold FieldLean.Core.uIdempLe at *
    exact S.trans (T.add_assoc x1 x2 (T.add y1 y2))
      (S.trans
        (T.add_congr (S.refl x1)
          (S.trans (S.symm (T.add_assoc x2 y1 y2))
            (S.trans (T.add_congr (T.add_comm x2 y1) (S.refl y2))
              (T.add_assoc y1 x2 y2))))
        (S.trans (S.symm (T.add_assoc x1 y1 (T.add x2 y2)))
          (T.add_congr hx hy)))
  have hTropMulMono : ∀ {x1 y1 x2 y2 : FieldLean.Core.UTrop Nat},
      FieldLean.Core.uIdempLe T x1 y1 →
      FieldLean.Core.uIdempLe T x2 y2 →
      FieldLean.Core.uIdempLe T (FieldLean.Core.uTropMul M x1 x2) (FieldLean.Core.uTropMul M y1 y2) := by
    intro x1 y1 x2 y2 hx hy
    have hLeft : FieldLean.Core.uIdempLe T (T.mul x1 x2) (T.mul y1 x2) :=
      S.trans (S.symm (T.right_distrib x1 y1 x2)) (T.mul_congr hx (S.refl x2))
    have hRight : FieldLean.Core.uIdempLe T (T.mul y1 x2) (T.mul y1 y2) :=
      S.trans (S.symm (T.left_distrib y1 x2 y2)) (T.mul_congr (S.refl y1) hy)
    exact (FieldLean.Core.uIdempLe_preorder T).2.1 hLeft hRight
  have hMargMono :
      FieldLean.Core.uIdempLe T
        (turnkeyTropicalMarginalStageSelect fees cB.activeSkus candidates)
        (turnkeyTropicalMarginalStageSelect fees cA.activeSkus candidates) := by
    induction candidates with
    | nil => exact (FieldLean.Core.uIdempLe_preorder T).1 .inf
    | cons stage rest ih =>
      unfold turnkeyTropicalMarginalStageSelect
      have hStgLe :=
        ((turnkeyCost_marginal_feeder_antitone fees cA.activeSkus cB.activeSkus stage.activeSkus).2.2 hSub).2.2
          stage
      exact hTropAddMono (hNatMinLe hStgLe) ih
  have hCrossMono :
      FieldLean.Core.uIdempLe T
        (FieldLean.Core.uTropMul M
          (turnkeyTropicalBellmanTransition fees cB candidates)
          (turnkeyTropicalValuation fees cA))
        (FieldLean.Core.uTropMul M
          (turnkeyTropicalBellmanTransition fees cA candidates)
          (turnkeyTropicalValuation fees cB)) := by
    rw [hFact cB candidates, hFact cA candidates]
    let totA := turnkeyTotalMicroUsd fees cA
    let totB := turnkeyTotalMicroUsd fees cB
    let mA := turnkeyTropicalMarginalStageSelect fees cA.activeSkus candidates
    let mB := turnkeyTropicalMarginalStageSelect fees cB.activeSkus candidates
    have hSwapB :
        FieldLean.Core.uTropMul M
          (FieldLean.Core.uTropMul M (turnkeyTropicalValuation fees cB) mB)
          (turnkeyTropicalValuation fees cA) =
        FieldLean.Core.uTropMul M (.fin (totA + totB)) mB := by
      cases mB with
      | inf => rfl
      | fin x =>
        unfold turnkeyTropicalValuation
        change FieldLean.Core.UTrop.fin ((totB + x) + totA) =
          FieldLean.Core.UTrop.fin ((totA + totB) + x)
        apply congrArg FieldLean.Core.UTrop.fin
        rw [Nat.add_comm (totB + x) totA, ← Nat.add_assoc totA totB x]
    have hSwapA :
        FieldLean.Core.uTropMul M
          (FieldLean.Core.uTropMul M (turnkeyTropicalValuation fees cA) mA)
          (turnkeyTropicalValuation fees cB) =
        FieldLean.Core.uTropMul M (.fin (totA + totB)) mA := by
      cases mA with
      | inf => rfl
      | fin y =>
        unfold turnkeyTropicalValuation
        change FieldLean.Core.UTrop.fin ((totA + y) + totB) =
          FieldLean.Core.UTrop.fin ((totA + totB) + y)
        apply congrArg FieldLean.Core.UTrop.fin
        rw [Nat.add_assoc totA y totB, Nat.add_comm y totB, ← Nat.add_assoc totA totB y]
    rw [hSwapB, hSwapA]
    exact hTropMulMono ((FieldLean.Core.uIdempLe_preorder T).1 (.fin (totA + totB))) hMargMono
  have hDomMono :
      FieldLean.Core.uIdempLe T
        (turnkeyTropicalValuation fees cB)
        (turnkeyTropicalValuation fees cA) →
      FieldLean.Core.uIdempLe T
        (turnkeyTropicalBellmanTransition fees cB candidates)
        (turnkeyTropicalBellmanTransition fees cA candidates) := by
    intro hDom; rw [hFact cB candidates, hFact cA candidates]; exact hTropMulMono hDom hMargMono
  exact ⟨hFact cB candidates, hMargMono, hCrossMono, hDomMono⟩

/-! ## Part 2: Semilattice Two-Cocycle (`δ² Δ = 0`) & Two-Coboundary Trivialization -/

/-- Strict associativity of the join-semilattice `(SkuMask, skuMaskUnion)` across masks of
    arbitrary lengths, ensuring well-definedness of the semilattice bar-resolution differential. -/
theorem skuMaskUnion_semilattice_assoc :
    ∀ (m1 m2 m3 : SkuMask),
      skuMaskUnion (skuMaskUnion m1 m2) m3 = skuMaskUnion m1 (skuMaskUnion m2 m3)
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl
  | x :: xs, y :: ys, z :: zs => by
    have hHead : ((x || y) || z) = (x || (y || z)) := by
      cases x <;> cases y <;> cases z <;> rfl
    change ((x || y) || z) :: skuMaskUnion (skuMaskUnion xs ys) zs =
      (x || (y || z)) :: skuMaskUnion xs (skuMaskUnion ys zs)
    rw [hHead, skuMaskUnion_semilattice_assoc xs ys zs]

/-- Subtraction-free associative 2-cocycle balance on `(SkuMask, skuMaskUnion)`
    for the shared-feeder defect `Δ(A, B) = skuFeederFee fees (skuMaskInter A B)`. -/
theorem skuMaskInter_union_cocycle_balance (fees : List Nat) (m1 m2 m3 : SkuMask) :
    skuFeederFee fees (skuMaskInter m2 m3) +
      skuFeederFee fees (skuMaskInter m1 (skuMaskUnion m2 m3)) =
    skuFeederFee fees (skuMaskInter m1 m2) +
      skuFeederFee fees (skuMaskInter (skuMaskUnion m1 m2) m3) := by
  have hRight :
      skuFeederFee fees (skuMaskUnion m1 (skuMaskUnion m2 m3)) +
          (skuFeederFee fees (skuMaskInter m2 m3) +
            skuFeederFee fees (skuMaskInter m1 (skuMaskUnion m2 m3))) =
        (skuFeederFee fees m1 + skuFeederFee fees m2) + skuFeederFee fees m3 := by
    rw [Nat.add_comm
          (skuFeederFee fees (skuMaskInter m2 m3))
          (skuFeederFee fees (skuMaskInter m1 (skuMaskUnion m2 m3))),
        ← Nat.add_assoc,
        skuFeederFee_modular_inclusion_exclusion fees m1 (skuMaskUnion m2 m3),
        Nat.add_assoc,
        skuFeederFee_modular_inclusion_exclusion fees m2 m3,
        ← Nat.add_assoc]
  have hLeft :
      skuFeederFee fees (skuMaskUnion m1 (skuMaskUnion m2 m3)) +
          (skuFeederFee fees (skuMaskInter m1 m2) +
            skuFeederFee fees (skuMaskInter (skuMaskUnion m1 m2) m3)) =
        (skuFeederFee fees m1 + skuFeederFee fees m2) + skuFeederFee fees m3 := by
    rw [← skuMaskUnion_semilattice_assoc m1 m2 m3,
        Nat.add_comm
          (skuFeederFee fees (skuMaskInter m1 m2))
          (skuFeederFee fees (skuMaskInter (skuMaskUnion m1 m2) m3)),
        ← Nat.add_assoc,
        skuFeederFee_modular_inclusion_exclusion fees (skuMaskUnion m1 m2) m3,
        Nat.add_assoc,
        Nat.add_comm (skuFeederFee fees m3) (skuFeederFee fees (skuMaskInter m1 m2)),
        ← Nat.add_assoc,
        skuFeederFee_modular_inclusion_exclusion fees m1 m2]
  have cancelAddLeft : ∀ (k a b : Nat), k + a = k + b → a = b := by
    intro k; induction k with
    | zero => intro a b h; rw [Nat.zero_add a, Nat.zero_add b] at h; exact h
    | succ k0 ih =>
      intro a b h; rw [Nat.succ_add k0 a, Nat.succ_add k0 b] at h
      exact ih a b (Nat.succ.inj h)
  exact cancelAddLeft
    (skuFeederFee fees (skuMaskUnion m1 (skuMaskUnion m2 m3)))
    (skuFeederFee fees (skuMaskInter m2 m3) +
      skuFeederFee fees (skuMaskInter m1 (skuMaskUnion m2 m3)))
    (skuFeederFee fees (skuMaskInter m1 m2) +
      skuFeederFee fees (skuMaskInter (skuMaskUnion m1 m2) m3))
    (hRight.trans hLeft.symm)

/-- Associative 2-cocycle identity (`δ² Δ = 0`) and exact 2-coboundary trivialization
    (`Δ = δ¹(skuFeederFee fees)`) for the lax monoidal SMT feeder-consolidation defect. -/
theorem feederDefect_semilattice_two_cocycle_identity
    (fees : List Nat) (m1 m2 m3 : SkuMask) :
    (skuFeederFee fees m1 + skuFeederFee fees m2 -
        skuFeederFee fees (skuMaskUnion m1 m2) =
      skuFeederFee fees (skuMaskInter m1 m2)) ∧
    (Int.ofNat (skuFeederFee fees (skuMaskInter m1 m2)) =
      Int.ofNat (skuFeederFee fees m1) + Int.ofNat (skuFeederFee fees m2) -
        Int.ofNat (skuFeederFee fees (skuMaskUnion m1 m2))) ∧
    (skuFeederFee fees (skuMaskInter m2 m3) +
        skuFeederFee fees (skuMaskInter m1 (skuMaskUnion m2 m3)) =
      skuFeederFee fees (skuMaskInter m1 m2) +
        skuFeederFee fees (skuMaskInter (skuMaskUnion m1 m2) m3)) ∧
    ((Int.ofNat (skuFeederFee fees (skuMaskInter m2 m3)) -
        Int.ofNat (skuFeederFee fees (skuMaskInter (skuMaskUnion m1 m2) m3))) +
      (Int.ofNat (skuFeederFee fees (skuMaskInter m1 (skuMaskUnion m2 m3))) -
        Int.ofNat (skuFeederFee fees (skuMaskInter m1 m2))) = (0 : Int)) ∧
    (skuFeederFee fees (skuMaskUnion m1 (skuMaskUnion m2 m3)) +
        (skuFeederFee fees (skuMaskInter m2 m3) +
          skuFeederFee fees (skuMaskInter m1 (skuMaskUnion m2 m3))) =
      skuFeederFee fees m1 + skuFeederFee fees m2 + skuFeederFee fees m3) ∧
    (∀ (u1 u2 : Nat),
      turnkeyTotalMicroUsd fees ⟨u1, m1⟩ + turnkeyTotalMicroUsd fees ⟨u2, m2⟩ -
          turnkeyTotalMicroUsd fees (TurnkeyCostVal.combine ⟨u1, m1⟩ ⟨u2, m2⟩) =
        skuFeederFee fees (skuMaskInter m1 m2)) := by
  have addSubCancelRight : ∀ (d u : Nat), (d + u) - u = d := by
    intro d u; induction u with
    | zero => rfl
    | succ u0 ih =>
      change ((d + u0) + 1) - (u0 + 1) = d
      rw [_root_.FieldLean.Core.uNat_succ_sub_succ (d + u0) u0]
      exact ih
  have ofNatSubEqSubNatNat : ∀ (p n : Nat),
      Int.ofNat p - Int.ofNat n = Int.subNatNat p n := by
    intro p n; cases n with
    | zero => exact (_root_.FieldLean.Core.uInt_subNatNat_zero_right p).symm
    | succ _ => cases p <;> rfl
  have hMod12 := skuFeederFee_modular_inclusion_exclusion fees m1 m2
  have hNatCob :
      skuFeederFee fees m1 + skuFeederFee fees m2 -
          skuFeederFee fees (skuMaskUnion m1 m2) =
        skuFeederFee fees (skuMaskInter m1 m2) := by
    rw [← hMod12,
        Nat.add_comm (skuFeederFee fees (skuMaskUnion m1 m2)) (skuFeederFee fees (skuMaskInter m1 m2))]
    exact addSubCancelRight
      (skuFeederFee fees (skuMaskInter m1 m2))
      (skuFeederFee fees (skuMaskUnion m1 m2))
  have hIntCob :
      Int.ofNat (skuFeederFee fees (skuMaskInter m1 m2)) =
        Int.ofNat (skuFeederFee fees m1) + Int.ofNat (skuFeederFee fees m2) -
          Int.ofNat (skuFeederFee fees (skuMaskUnion m1 m2)) := by
    change Int.ofNat (skuFeederFee fees (skuMaskInter m1 m2)) =
      Int.ofNat (skuFeederFee fees m1 + skuFeederFee fees m2) -
        Int.ofNat (skuFeederFee fees (skuMaskUnion m1 m2))
    rw [ofNatSubEqSubNatNat,
        ← _root_.FieldLean.Core.uInt_subNatNat_zero_right
            (skuFeederFee fees (skuMaskInter m1 m2))]
    apply _root_.FieldLean.Core.uGrothToInt_congr
    rw [Nat.add_comm
          (skuFeederFee fees (skuMaskInter m1 m2))
          (skuFeederFee fees (skuMaskUnion m1 m2)), hMod12]
    rfl
  have hCocycleNat := skuMaskInter_union_cocycle_balance fees m1 m2 m3
  have hCocycleInt :
      (Int.ofNat (skuFeederFee fees (skuMaskInter m2 m3)) -
          Int.ofNat (skuFeederFee fees (skuMaskInter (skuMaskUnion m1 m2) m3))) +
        (Int.ofNat (skuFeederFee fees (skuMaskInter m1 (skuMaskUnion m2 m3))) -
          Int.ofNat (skuFeederFee fees (skuMaskInter m1 m2))) = (0 : Int) := by
    rw [ofNatSubEqSubNatNat, ofNatSubEqSubNatNat,
        _root_.FieldLean.Core.uInt_subNatNat_add]
    change Int.subNatNat _ _ = Int.subNatNat 0 0
    apply _root_.FieldLean.Core.uGrothToInt_congr
    rw [Nat.zero_add,
        Nat.add_comm
          (skuFeederFee fees (skuMaskInter (skuMaskUnion m1 m2) m3))
          (skuFeederFee fees (skuMaskInter m1 m2))]
    exact hCocycleNat
  have hTelescope :
      skuFeederFee fees (skuMaskUnion m1 (skuMaskUnion m2 m3)) +
          (skuFeederFee fees (skuMaskInter m2 m3) +
            skuFeederFee fees (skuMaskInter m1 (skuMaskUnion m2 m3))) =
        skuFeederFee fees m1 + skuFeederFee fees m2 + skuFeederFee fees m3 := by
    rw [Nat.add_comm
          (skuFeederFee fees (skuMaskInter m2 m3))
          (skuFeederFee fees (skuMaskInter m1 (skuMaskUnion m2 m3))),
        ← Nat.add_assoc,
        skuFeederFee_modular_inclusion_exclusion fees m1 (skuMaskUnion m2 m3),
        Nat.add_assoc,
        skuFeederFee_modular_inclusion_exclusion fees m2 m3,
        ← Nat.add_assoc]
  have hTurnkeyCob :
      ∀ (u1 u2 : Nat),
        turnkeyTotalMicroUsd fees ⟨u1, m1⟩ + turnkeyTotalMicroUsd fees ⟨u2, m2⟩ -
            turnkeyTotalMicroUsd fees (TurnkeyCostVal.combine ⟨u1, m1⟩ ⟨u2, m2⟩) =
          skuFeederFee fees (skuMaskInter m1 m2) := by
    intro u1 u2
    have hDef :=
      (turnkeyCost_lax_monoidal_defect_and_strict_feeder_consolidation fees ⟨u1, m1⟩ ⟨u2, m2⟩).1
    rw [← hDef,
        Nat.add_comm
          (turnkeyTotalMicroUsd fees (TurnkeyCostVal.combine ⟨u1, m1⟩ ⟨u2, m2⟩))
          (skuFeederFee fees (skuMaskInter m1 m2))]
    exact addSubCancelRight
      (skuFeederFee fees (skuMaskInter m1 m2))
      (turnkeyTotalMicroUsd fees (TurnkeyCostVal.combine ⟨u1, m1⟩ ⟨u2, m2⟩))
  exact ⟨hNatCob, hIntCob, hCocycleNat, hCocycleInt, hTelescope, hTurnkeyCob⟩

/-! ## Part 3: Antitone Galois `%LPC*%` Antipad Plane Excision & Sweep-Line Pruning Soundness -/

/-- Antitone Galois excision monotonicity of clear-polarity (`%LPC*%`) antipad planes. -/
theorem pourTouchesBotFeature_antitone_in_antipad_cover
    (pourBox : Box2DUm) (aps1 aps2 : List Box2DUm) (b : Box2DUm)
    (hSub : aps1 ⊆ aps2) :
    (pourTouchesBotFeatureBool pourBox aps2 b = true →
      pourTouchesBotFeatureBool pourBox aps1 b = true) ∧
    (pourTouchesBotFeatureBool pourBox aps1 b = false →
      pourTouchesBotFeatureBool pourBox aps2 b = false) := by
  let p : Box2DUm → Bool := fun ap => boxContainedBool b ap
  have hMemAny : ∀ (ys : List Box2DUm) {x : Box2DUm}, x ∈ ys → p x = true → ys.any p = true := by
    intro ys
    induction ys with
    | nil => intro _ hMem _; exact nomatch hMem
    | cons a rest ih =>
      intro x hMem hpx; unfold List.any
      cases hMem with
      | head _ => rw [hpx]; rfl
      | tail _ hTail => cases p a with | true => rfl | false => exact ih hTail hpx
  have hMonoAny : ∀ (xs : List Box2DUm), xs ⊆ aps2 → xs.any p = true → aps2.any p = true := by
    intro xs
    induction xs with
    | nil => intro _ hAny; exact nomatch hAny
    | cons a rest ih =>
      intro hSubXs hAny; unfold List.any at hAny
      cases hpa : p a with
      | true => exact hMemAny aps2 (hSubXs (.head rest)) hpa
      | false => rw [hpa] at hAny; exact ih (fun _ hx => hSubXs (.tail a hx)) hAny
  refine ⟨?_, ?_⟩
  · intro hTouchDst
    unfold pourTouchesBotFeatureBool at hTouchDst ⊢
    cases hd : boxDisjointBool pourBox b with
    | true => rw [hd] at hTouchDst; exact nomatch hTouchDst
    | false =>
      cases haSrc : aps1.any (fun ap => boxContainedBool b ap) with
      | false => rfl
      | true =>
        have haDst : aps2.any (fun ap => boxContainedBool b ap) = true := hMonoAny aps1 hSub haSrc
        rw [hd, haDst] at hTouchDst; exact nomatch hTouchDst
  · intro hIsoSrc
    unfold pourTouchesBotFeatureBool at hIsoSrc ⊢
    cases hd : boxDisjointBool pourBox b with
    | true => rfl
    | false =>
      cases haSrc : aps1.any (fun ap => boxContainedBool b ap) with
      | true =>
        have haDst : aps2.any (fun ap => boxContainedBool b ap) = true := hMonoAny aps1 hSub haSrc
        rw [haDst]; rfl
      | false => rw [hd, haSrc] at hIsoSrc; exact nomatch hIsoSrc

/-- Soundness of strict X-axis interval separation for axis-aligned micrometer bounding boxes. -/
theorem boxDisjoint_of_strict_x_separation
    (q t : Box2DUm)
    (hSep : intLtBool q.x2 t.x1 = true ∨ intLtBool t.x2 q.x1 = true) :
    boxDisjointBool q t = true := by
  unfold boxDisjointBool
  cases hSep with
  | inl hLeft => rw [hLeft]; rfl
  | inr hRight => rw [hRight]; cases intLtBool q.x2 t.x1 <;> rfl

/-- Joint Galois antipad-excision monotonicity and X-ordered sweep-line pruning soundness. -/
theorem excisedPlane_galois_antitone_and_sweepLine_pruning_soundness
    (pourBox q t : Box2DUm) :
    (∀ (aps1 aps2 : List Box2DUm) (p : BlindCuPrim),
      aps1 ⊆ aps2 →
      (blindCuTouchesBool p (.excisedBotPlane pourBox aps2) = true →
        blindCuTouchesBool p (.excisedBotPlane pourBox aps1) = true) ∧
      (blindCuTouchesBool p (.excisedBotPlane pourBox aps1) = false →
        blindCuTouchesBool p (.excisedBotPlane pourBox aps2) = false) ∧
      (blindCuTouchesBool (.excisedBotPlane pourBox aps2) p = true →
        blindCuTouchesBool (.excisedBotPlane pourBox aps1) p = true) ∧
      (blindCuTouchesBool (.excisedBotPlane pourBox aps1) p = false →
        blindCuTouchesBool (.excisedBotPlane pourBox aps2) p = false)) ∧
    (∀ (aps extraAps : List Box2DUm) (prims : List BlindCuPrim),
      (∀ p, p ∈ prims → blindCuTouchesBool p (.excisedBotPlane pourBox aps) = false) →
      ∀ p, p ∈ prims → blindCuTouchesBool p (.excisedBotPlane pourBox (aps ++ extraAps)) = false) ∧
    (∀ (b : Box2DUm) (aps : List Box2DUm),
      pourTouchesBotFeatureBool pourBox aps b = false ↔
        (boxDisjointBool pourBox b = true ∨ ∃ ap, ap ∈ aps ∧ boxContainedBool b ap = true)) ∧
    (∀ (targets : List Box2DUm),
      intLtBool q.x2 t.x1 = true →
      (∀ t', t' ∈ targets → intLeBool t.x1 t'.x1 = true) →
      ∀ t', t' ∈ t :: targets → boxDisjointBool q t' = true) ∧
    (∀ (queries : List Box2DUm),
      intLtBool t.x2 q.x1 = true →
      (∀ q', q' ∈ queries → intLeBool q.x1 q'.x1 = true) →
      ∀ q', q' ∈ q :: queries → boxDisjointBool q' t = true) ∧
    (∀ (restAps : List Box2DUm),
      intLtBool q.x1 t.x1 = true →
      (∀ ap', ap' ∈ restAps → intLeBool t.x1 ap'.x1 = true) →
      ∀ ap', ap' ∈ t :: restAps → boxContainedBool q ap' = false) := by
  have hNatBleTrans :
      ∀ (x y z : Nat), Nat.ble x y = true → Nat.ble y z = true → Nat.ble x z = true := by
    intro x
    induction x with
    | zero => intro _ z _ _; cases z <;> rfl
    | succ x' ih =>
      intro y z hxy hyz
      cases y with
      | zero => exact nomatch hxy
      | succ y' => cases z with | zero => exact nomatch hyz | succ z' => exact ih y' z' hxy hyz
  have hNatBleAsym :
      ∀ (x y : Nat), Nat.ble (x + 1) y = true → Nat.ble y x = false := by
    intro x
    induction x with
    | zero => intro y h; cases y with | zero => exact nomatch h | succ _ => rfl
    | succ x' ih => intro y h; cases y with | zero => exact nomatch h | succ y' => exact ih y' h
  have hIntLtLeTrans :
      ∀ (a b c : Int), intLtBool a b = true → intLeBool b c = true → intLtBool a c = true := by
    intro a b c hLt hLe
    cases a with
    | ofNat m =>
      cases b with
      | ofNat n =>
        cases c with
        | ofNat k => exact hNatBleTrans (m + 1) n k hLt hLe
        | negSucc _ => exact nomatch hLe
      | negSucc _ => exact nomatch hLt
    | negSucc m =>
      cases b with
      | ofNat _ => cases c with | ofNat _ => rfl | negSucc _ => exact nomatch hLe
      | negSucc n =>
        cases c with
        | ofNat _ => rfl
        | negSucc k => exact hNatBleTrans (k + 1) (n + 1) m hLe hLt
  have hIntLeFalseOfLt :
      ∀ (a b : Int), intLtBool a b = true → intLeBool b a = false := by
    intro a b h
    cases a with
    | ofNat m => cases b with | ofNat n => exact hNatBleAsym m n h | negSucc _ => exact nomatch h
    | negSucc m => cases b with | ofNat _ => rfl | negSucc n => exact hNatBleAsym n m h
  have hSubAppend : ∀ (xs ys : List Box2DUm), xs ⊆ xs ++ ys := by
    intro xs ys
    induction xs with
    | nil => intro _ hMem; exact nomatch hMem
    | cons a rest ih =>
      intro _ hMem
      cases hMem with
      | head _ => exact .head (rest ++ ys)
      | tail _ hTail => exact .tail a (ih hTail)
  have hPrimExcision :
      ∀ (aps1 aps2 : List Box2DUm) (p : BlindCuPrim),
        aps1 ⊆ aps2 →
        (blindCuTouchesBool p (.excisedBotPlane pourBox aps2) = true →
          blindCuTouchesBool p (.excisedBotPlane pourBox aps1) = true) ∧
        (blindCuTouchesBool p (.excisedBotPlane pourBox aps1) = false →
          blindCuTouchesBool p (.excisedBotPlane pourBox aps2) = false) ∧
        (blindCuTouchesBool (.excisedBotPlane pourBox aps2) p = true →
          blindCuTouchesBool (.excisedBotPlane pourBox aps1) p = true) ∧
        (blindCuTouchesBool (.excisedBotPlane pourBox aps1) p = false →
          blindCuTouchesBool (.excisedBotPlane pourBox aps2) p = false) := by
    intro aps1 aps2 p hSub
    cases p with
    | topCuRect _ => exact ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩
    | botCuRect bx =>
      have hAnt := pourTouchesBotFeature_antitone_in_antipad_cover pourBox aps1 aps2 bx hSub
      exact ⟨hAnt.1, hAnt.2, hAnt.1, hAnt.2⟩
    | platedBarrel _ bb =>
      have hAnt := pourTouchesBotFeature_antitone_in_antipad_cover pourBox aps1 aps2 bb hSub
      exact ⟨hAnt.1, hAnt.2, hAnt.1, hAnt.2⟩
    | excisedBotPlane _ _ => exact ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩
  refine ⟨hPrimExcision, ?_, ?_, ?_, ?_, ?_⟩
  · intro aps extraAps prims hCert p hMem
    exact (hPrimExcision aps (aps ++ extraAps) p (hSubAppend aps extraAps)).2.1 (hCert p hMem)
  · intro b aps
    refine ⟨?_, ?_⟩
    · intro hIso
      unfold pourTouchesBotFeatureBool at hIso
      cases hd : boxDisjointBool pourBox b with
      | true => exact .inl rfl
      | false =>
        have hExistsOfAny :
            ∀ (xs : List Box2DUm),
              xs.any (fun ap => boxContainedBool b ap) = true →
              ∃ ap, ap ∈ xs ∧ boxContainedBool b ap = true := by
          intro xs
          induction xs with
          | nil => intro hAny; exact nomatch hAny
          | cons a rest ih =>
            intro hAny
            change (boxContainedBool b a || rest.any (fun ap => boxContainedBool b ap)) = true at hAny
            cases hpa : boxContainedBool b a with
            | true => exact ⟨a, .head rest, hpa⟩
            | false =>
              rw [hpa] at hAny
              have ⟨w, hMem, hpw⟩ := ih hAny
              exact ⟨w, .tail a hMem, hpw⟩
        cases ha : aps.any (fun ap => boxContainedBool b ap) with
        | true => exact .inr (hExistsOfAny aps ha)
        | false => rw [hd, ha] at hIso; exact nomatch hIso
    · intro hCov
      cases hCov with
      | inl hd => unfold pourTouchesBotFeatureBool; rw [hd]; rfl
      | inr hEx =>
        have ⟨ap, hMem, hEnc⟩ := hEx
        have hSingIso : pourTouchesBotFeatureBool pourBox [ap] b = false := by
          change (!(boxDisjointBool pourBox b) && !(boxContainedBool b ap || false)) = false
          rw [hEnc]; cases boxDisjointBool pourBox b <;> rfl
        have hSingSub : [ap] ⊆ aps := by
          intro _ hx; cases hx with | head _ => exact hMem | tail _ hNil => exact nomatch hNil
        exact (pourTouchesBotFeature_antitone_in_antipad_cover pourBox [ap] aps b hSingSub).2 hSingIso
  · intro targets hLt hSorted t' hMem
    cases hMem with
    | head _ => exact boxDisjoint_of_strict_x_separation q t (.inl hLt)
    | tail _ hTail =>
      have hTrans : intLtBool q.x2 t'.x1 = true :=
        hIntLtLeTrans q.x2 t.x1 t'.x1 hLt (hSorted t' hTail)
      exact boxDisjoint_of_strict_x_separation q t' (.inl hTrans)
  · intro queries hLt hSorted q' hMem
    cases hMem with
    | head _ => exact boxDisjoint_of_strict_x_separation q t (.inr hLt)
    | tail _ hTail =>
      have hTrans : intLtBool t.x2 q'.x1 = true :=
        hIntLtLeTrans t.x2 q.x1 q'.x1 hLt (hSorted q' hTail)
      exact boxDisjoint_of_strict_x_separation q' t (.inr hTrans)
  · intro restAps hLt hSorted ap' hMem
    cases hMem with
    | head _ => unfold boxContainedBool; rw [hIntLeFalseOfLt q.x1 t.x1 hLt]; rfl
    | tail _ hTail =>
      have hTrans : intLtBool q.x1 ap'.x1 = true :=
        hIntLtLeTrans q.x1 t.x1 ap'.x1 hLt (hSorted ap' hTail)
      unfold boxContainedBool; rw [hIntLeFalseOfLt q.x1 ap'.x1 hTrans]; rfl

/-! ## Part 4: Cyclic `ℤ/4ℤ` Orthogonal `Rot90` Group Action & Minkowski Clearance Invariance -/

/-- Group composition in the cyclic 90-degree orthogonal rotation group `ℤ/4ℤ` (`r2` after `r1`). -/
def Rot90.comp (r1 r2 : Rot90) : Rot90 :=
  match r1 with
  | .r0 => r2
  | .r90 =>
    match r2 with | .r0 => .r90 | .r90 => .r180 | .r180 => .r270 | .r270 => .r0
  | .r180 =>
    match r2 with | .r0 => .r180 | .r90 => .r270 | .r180 => .r0 | .r270 => .r90
  | .r270 =>
    match r2 with | .r0 => .r270 | .r90 => .r0 | .r180 => .r90 | .r270 => .r180

/-- Group inverse in the cyclic 90-degree orthogonal rotation group `ℤ/4ℤ`. -/
def Rot90.inv : Rot90 → Rot90
  | .r0   => .r0
  | .r90  => .r270
  | .r180 => .r180
  | .r270 => .r90

/-- Orthogonal 90-degree rotation of an axis-aligned Manhattan bounding box `Box2DUm` around `(0, 0)`. -/
def rotateBox90 (rot : Rot90) (b : Box2DUm) : Box2DUm :=
  match rot with
  | .r0   => b
  | .r90  => { x1 := -b.y2, y1 := b.x1,  x2 := -b.y1, y2 := b.x2 }
  | .r180 => { x1 := -b.x2, y1 := -b.y2, x2 := -b.x1, y2 := -b.y1 }
  | .r270 => { x1 := b.y1,  y1 := -b.x2, x2 := b.y2,  y2 := -b.x1 }

/-- Orthogonal 90-degree rotation of an IPC-7351B `FootprintPad` around package centroid `(0, 0)`. -/
def rotateFootprintPad90 (rot : Rot90) (p : FootprintPad) : FootprintPad :=
  let pt := rotatePt90 rot p.dxUm p.dyUm
  let dm := rotateDim90 rot p.padWUm p.padHUm
  { p with dxUm := pt.1, dyUm := pt.2, padWUm := dm.1, padHUm := dm.2 }

private theorem rotatePt90_comp_action (r1 r2 : Rot90) (dx dy : Int) :
    let p1 := rotatePt90 r1 dx dy
    rotatePt90 r2 p1.1 p1.2 = rotatePt90 (r1.comp r2) dx dy := by
  cases r1 <;> cases r2 <;> dsimp only [rotatePt90, Rot90.comp]
  all_goals try rw [_root_.AxiomaticCircuits.shared_713_zi_neg_neg dx]
  all_goals try rw [_root_.AxiomaticCircuits.shared_713_zi_neg_neg dy]
  all_goals rfl

/-- Four-fold periodicity of `rotatePt90` across all elements of `Rot90`. -/
theorem rotatePt90_fourfold_identity (rot : Rot90) (dx dy : Int) :
    let p1 := rotatePt90 rot dx dy
    let p2 := rotatePt90 rot p1.1 p1.2
    let p3 := rotatePt90 rot p2.1 p2.2
    rotatePt90 rot p3.1 p3.2 = (dx, dy) := by
  dsimp only
  rw [rotatePt90_comp_action rot rot dx dy,
      rotatePt90_comp_action (rot.comp rot) rot dx dy,
      rotatePt90_comp_action ((rot.comp rot).comp rot) rot dx dy]
  cases rot <;> rfl

/-- Euclidean squared-norm preservation (`rx^2 + ry^2 = dx^2 + dy^2`) of `rotatePt90` on `ℤ × ℤ`. -/
theorem rotatePt90_norm_sq_invariance (rot : Rot90) (dx dy : Int) :
    let rx := (rotatePt90 rot dx dy).1
    let ry := (rotatePt90 rot dx dy).2
    rx ^ 2 + ry ^ 2 = dx ^ 2 + dy ^ 2 := by
  have hNegSq : ∀ a : Int, (-a) ^ 2 = a ^ 2 := fun a => by
    change (1 * (-a)) * (-a) = (1 * a) * a
    rw [_root_.AxiomaticCircuits.shared_663_i_one_mul (-a),
        _root_.AxiomaticCircuits.shared_663_i_one_mul a,
        _root_.FieldLean.Core.uInt_neg_mul_neg a a]
  dsimp only
  cases rot with
  | r0 => rfl
  | r90 =>
    dsimp only [rotatePt90]
    rw [hNegSq dy, _root_.AxiomaticCircuits.shared_235_ib_add_comm (dy ^ 2) (dx ^ 2)]
  | r180 =>
    dsimp only [rotatePt90]
    rw [hNegSq dx, hNegSq dy]
  | r270 =>
    dsimp only [rotatePt90]
    rw [hNegSq dx, _root_.AxiomaticCircuits.shared_235_ib_add_comm (dy ^ 2) (dx ^ 2)]

/-- Area (`rw * rh = w * h`) and half-perimeter (`rw + rh = w + h`) invariance of `rotateDim90`. -/
theorem rotateDim90_area_and_perimeter_invariance (rot : Rot90) (w h : Nat) :
    let rw := (rotateDim90 rot w h).1
    let rh := (rotateDim90 rot w h).2
    rw * rh = w * h ∧ rw + rh = w + h := by
  dsimp only
  cases rot with
  | r0   => exact ⟨rfl, rfl⟩
  | r90  => exact ⟨Nat.mul_comm h w, Nat.add_comm h w⟩
  | r180 => exact ⟨rfl, rfl⟩
  | r270 => exact ⟨Nat.mul_comm h w, Nat.add_comm h w⟩

/-- Cyclic `ℤ/4ℤ` group action laws of `Rot90` on 2D footprint pads and Manhattan bounding boxes,
    commutativity of Minkowski clearance bloating with 90-degree rotation, and rotation invariance
    of Manhattan DRC separation and courtyard containment. -/
theorem rot90_cyclic_action_and_minkowski_clearance_invariance
    (r1 r2 : Rot90) (p1 p2 : FootprintPad) (b1 b2 : Box2DUm) (m1 m2 : Nat) :
    let rp1 := rotateFootprintPad90 r1 p1
    ((r1.comp r2).toDeg = (r1.toDeg + r2.toDeg) % 360 ∧ r1.comp r1.inv = .r0) ∧
    rotateBox90 r2 (rotateBox90 r1 b1) = rotateBox90 (r1.comp r2) b1 ∧
    rotateFootprintPad90 r2 rp1 = rotateFootprintPad90 (r1.comp r2) p1 ∧
    rotateFootprintPad90 r1 (rotateFootprintPad90 r1 (rotateFootprintPad90 r1 rp1)) = p1 ∧
    rp1.dxUm ^ 2 + rp1.dyUm ^ 2 = p1.dxUm ^ 2 + p1.dyUm ^ 2 ∧
    (rp1.padWUm * rp1.padHUm = p1.padWUm * p1.padHUm ∧
     rp1.padWUm + rp1.padHUm = p1.padWUm + p1.padHUm) ∧
    expandBox2D (expandBox2D b1 m1) m2 = expandBox2D b1 (m1 + m2) ∧
    expandBox2D (rotateBox90 r1 b1) m1 = rotateBox90 r1 (expandBox2D b1 m1) ∧
    padExpandedBox rp1 m1 = rotateBox90 r1 (padExpandedBox p1 m1) ∧
    padExpandedBox rp1 m1 = expandBox2D (rotateBox90 r1 (padExpandedBox p1 0)) m1 ∧
    boxDisjointBool (rotateBox90 r1 b1) (rotateBox90 r1 b2) = boxDisjointBool b1 b2 ∧
    boxContainedBool (rotateBox90 r1 b1) (rotateBox90 r1 b2) = boxContainedBool b1 b2 ∧
    boxDisjointBool (padExpandedBox rp1 m1) (padExpandedBox (rotateFootprintPad90 r1 p2) m1) =
      boxDisjointBool (padExpandedBox p1 m1) (padExpandedBox p2 m1) := by
  dsimp only
  have hNegAdd : ∀ u v : Int, -(u + v) = (-u) - v := fun u v =>
    Eq.trans (_root_.AxiomaticCircuits.shared_781_zi_neg_add u v)
      (_root_.AxiomaticCircuits.shared_276_zi_sub_eq (-u) v).symm
  have hNegSub : ∀ u v : Int, -(u - v) = (-u) + v := fun u v =>
    Eq.trans (congrArg Neg.neg (_root_.AxiomaticCircuits.shared_276_zi_sub_eq u v))
      (Eq.trans (_root_.AxiomaticCircuits.shared_781_zi_neg_add u (-v))
        (congrArg (fun z => (-u) + z) (_root_.AxiomaticCircuits.shared_713_zi_neg_neg v)))
  have hSubSub : ∀ u a c : Int, (u - a) - c = u - (a + c) := fun u a c => by
    rw [_root_.AxiomaticCircuits.shared_276_zi_sub_eq u a,
        _root_.AxiomaticCircuits.shared_276_zi_sub_eq (u + (-a)) c,
        _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc u (-a) (-c),
        ← _root_.AxiomaticCircuits.shared_781_zi_neg_add a c,
        ← _root_.AxiomaticCircuits.shared_276_zi_sub_eq u (a + c)]
  have hIntLtNeg : ∀ u v : Int, intLtBool (-u) (-v) = intLtBool v u := by
    intro u v
    cases u with
    | ofNat mu =>
      cases mu with
      | zero => cases v with | ofNat mv => cases mv <;> rfl | negSucc nv => cases nv <;> rfl
      | succ mu' =>
        cases v with
        | ofNat mv => cases mv with | zero => cases mu' <;> rfl | succ _ => rfl
        | negSucc _ => rfl
    | negSucc _ => cases v with | ofNat mv => cases mv <;> rfl | negSucc _ => rfl
  have hIntLeNeg : ∀ u v : Int, intLeBool (-u) (-v) = intLeBool v u := by
    intro u v
    cases u with
    | ofNat mu =>
      cases mu with
      | zero => cases v with | ofNat mv => cases mv <;> rfl | negSucc nv => cases nv <;> rfl
      | succ mu' =>
        cases v with
        | ofNat mv => cases mv with | zero => cases mu' <;> rfl | succ _ => rfl
        | negSucc _ => rfl
    | negSucc _ => cases v with | ofNat mv => cases mv <;> rfl | negSucc _ => rfl
  have hBoxRotExp : ∀ (r : Rot90) (bx : Box2DUm) (k : Nat),
      expandBox2D (rotateBox90 r bx) k = rotateBox90 r (expandBox2D bx k) := fun r bx k => by
    cases r with
    | r0 => rfl
    | r90 =>
      unfold expandBox2D rotateBox90; dsimp only
      rw [hNegAdd bx.y2 (Int.ofNat k), hNegSub bx.y1 (Int.ofNat k)]
    | r180 =>
      unfold expandBox2D rotateBox90; dsimp only
      rw [hNegAdd bx.x2 (Int.ofNat k), hNegAdd bx.y2 (Int.ofNat k),
          hNegSub bx.x1 (Int.ofNat k), hNegSub bx.y1 (Int.ofNat k)]
    | r270 =>
      unfold expandBox2D rotateBox90; dsimp only
      rw [hNegAdd bx.x2 (Int.ofNat k), hNegSub bx.x1 (Int.ofNat k)]
  have hPadRotBox : ∀ (r : Rot90) (p : FootprintPad) (k : Nat),
      padExpandedBox (rotateFootprintPad90 r p) k = rotateBox90 r (padExpandedBox p k) := fun r p k => by
    cases r with
    | r0 => cases p; rfl
    | r90 =>
      unfold padExpandedBox rotateFootprintPad90 rotateBox90 rotatePt90 rotateDim90; dsimp only
      rw [hNegAdd p.dyUm (Int.ofNat (p.padHUm / 2 + k)),
          hNegSub p.dyUm (Int.ofNat (p.padHUm / 2 + k))]
    | r180 =>
      unfold padExpandedBox rotateFootprintPad90 rotateBox90 rotatePt90 rotateDim90; dsimp only
      rw [hNegAdd p.dxUm (Int.ofNat (p.padWUm / 2 + k)),
          hNegAdd p.dyUm (Int.ofNat (p.padHUm / 2 + k)),
          hNegSub p.dxUm (Int.ofNat (p.padWUm / 2 + k)),
          hNegSub p.dyUm (Int.ofNat (p.padHUm / 2 + k))]
    | r270 =>
      unfold padExpandedBox rotateFootprintPad90 rotateBox90 rotatePt90 rotateDim90; dsimp only
      rw [hNegAdd p.dxUm (Int.ofNat (p.padWUm / 2 + k)),
          hNegSub p.dxUm (Int.ofNat (p.padWUm / 2 + k))]
  have hDisjRot : ∀ (r : Rot90) (u v : Box2DUm),
      boxDisjointBool (rotateBox90 r u) (rotateBox90 r v) = boxDisjointBool u v := fun r u v => by
    cases r with
    | r0 => rfl
    | r90 =>
      unfold boxDisjointBool rotateBox90; dsimp only
      rw [hIntLtNeg u.y1 v.y2, hIntLtNeg v.y1 u.y2]
      cases intLtBool u.x2 v.x1 <;> cases intLtBool v.x2 u.x1 <;>
        cases intLtBool u.y2 v.y1 <;> cases intLtBool v.y2 u.y1 <;> rfl
    | r180 =>
      unfold boxDisjointBool rotateBox90; dsimp only
      rw [hIntLtNeg u.x1 v.x2, hIntLtNeg v.x1 u.x2,
          hIntLtNeg u.y1 v.y2, hIntLtNeg v.y1 u.y2]
      cases intLtBool u.x2 v.x1 <;> cases intLtBool v.x2 u.x1 <;>
        cases intLtBool u.y2 v.y1 <;> cases intLtBool v.y2 u.y1 <;> rfl
    | r270 =>
      unfold boxDisjointBool rotateBox90; dsimp only
      rw [hIntLtNeg u.x1 v.x2, hIntLtNeg v.x1 u.x2]
      cases intLtBool u.x2 v.x1 <;> cases intLtBool v.x2 u.x1 <;>
        cases intLtBool u.y2 v.y1 <;> cases intLtBool v.y2 u.y1 <;> rfl
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_,
          rotatePt90_norm_sq_invariance r1 p1.dxUm p1.dyUm,
          rotateDim90_area_and_perimeter_invariance r1 p1.padWUm p1.padHUm,
          ?_, hBoxRotExp r1 b1 m1, hPadRotBox r1 p1 m1, ?_, hDisjRot r1 b1 b2, ?_, ?_⟩
  · cases r1 <;> cases r2 <;> rfl
  · cases r1 <;> rfl
  · cases b1 with
    | mk x1 y1 x2 y2 =>
      cases r1 <;> cases r2 <;> dsimp only [rotateBox90, Rot90.comp]
      all_goals try rw [_root_.AxiomaticCircuits.shared_713_zi_neg_neg x1]
      all_goals try rw [_root_.AxiomaticCircuits.shared_713_zi_neg_neg x2]
      all_goals try rw [_root_.AxiomaticCircuits.shared_713_zi_neg_neg y1]
      all_goals try rw [_root_.AxiomaticCircuits.shared_713_zi_neg_neg y2]
      all_goals rfl
  · cases p1 with
    | mk pinNum pinNm dx dy pw ph dr lk =>
      unfold rotateFootprintPad90; dsimp only
      rw [rotatePt90_comp_action r1 r2 dx dy]
      have hDimComp :
          rotateDim90 r2 (rotateDim90 r1 pw ph).1 (rotateDim90 r1 pw ph).2 =
            rotateDim90 (r1.comp r2) pw ph := by
        cases r1 <;> cases r2 <;> rfl
      rw [hDimComp]
  · cases p1 with
    | mk pinNum pinNm dx dy pw ph dr lk =>
      unfold rotateFootprintPad90; dsimp only
      have hPt4 := rotatePt90_fourfold_identity r1 dx dy
      dsimp only at hPt4; rw [hPt4]
      have hDim4 :
          let d1 := rotateDim90 r1 pw ph
          let d2 := rotateDim90 r1 d1.1 d1.2
          let d3 := rotateDim90 r1 d2.1 d2.2
          rotateDim90 r1 d3.1 d3.2 = (pw, ph) := by
        cases r1 <;> rfl
      dsimp only at hDim4; rw [hDim4]
  · cases b1 with
    | mk x1 y1 x2 y2 =>
      unfold expandBox2D; dsimp only
      have hOfNatAdd : Int.ofNat m1 + Int.ofNat m2 = Int.ofNat (m1 + m2) := rfl
      rw [hSubSub x1 (Int.ofNat m1) (Int.ofNat m2),
          hSubSub y1 (Int.ofNat m1) (Int.ofNat m2),
          _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc x2 (Int.ofNat m1) (Int.ofNat m2),
          _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc y2 (Int.ofNat m1) (Int.ofNat m2),
          hOfNatAdd]
  · rw [hPadRotBox r1 p1 m1, hBoxRotExp r1 (padExpandedBox p1 0) m1]
    have hPadZeroExp : expandBox2D (padExpandedBox p1 0) m1 = padExpandedBox p1 m1 := by
      unfold expandBox2D padExpandedBox; dsimp only
      rw [Nat.add_zero (p1.padWUm / 2), Nat.add_zero (p1.padHUm / 2),
          hSubSub p1.dxUm (Int.ofNat (p1.padWUm / 2)) (Int.ofNat m1),
          hSubSub p1.dyUm (Int.ofNat (p1.padHUm / 2)) (Int.ofNat m1),
          _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc
            p1.dxUm (Int.ofNat (p1.padWUm / 2)) (Int.ofNat m1),
          _root_.AxiomaticCircuits.shared_472_fl_int_add_assoc
            p1.dyUm (Int.ofNat (p1.padHUm / 2)) (Int.ofNat m1)]
      rfl
    rw [hPadZeroExp]
  · cases r1 with
    | r0 => rfl
    | r90 =>
      unfold boxContainedBool rotateBox90; dsimp only
      rw [hIntLeNeg b2.y2 b1.y2, hIntLeNeg b1.y1 b2.y1]
      cases intLeBool b2.x1 b1.x1 <;> cases intLeBool b1.x2 b2.x2 <;>
        cases intLeBool b2.y1 b1.y1 <;> cases intLeBool b1.y2 b2.y2 <;> rfl
    | r180 =>
      unfold boxContainedBool rotateBox90; dsimp only
      rw [hIntLeNeg b2.x2 b1.x2, hIntLeNeg b1.x1 b2.x1,
          hIntLeNeg b2.y2 b1.y2, hIntLeNeg b1.y1 b2.y1]
      cases intLeBool b2.x1 b1.x1 <;> cases intLeBool b1.x2 b2.x2 <;>
        cases intLeBool b2.y1 b1.y1 <;> cases intLeBool b1.y2 b2.y2 <;> rfl
    | r270 =>
      unfold boxContainedBool rotateBox90; dsimp only
      rw [hIntLeNeg b2.x2 b1.x2, hIntLeNeg b1.x1 b2.x1]
      cases intLeBool b2.x1 b1.x1 <;> cases intLeBool b1.x2 b2.x2 <;>
        cases intLeBool b2.y1 b1.y1 <;> cases intLeBool b1.y2 b2.y2 <;> rfl
  · rw [hPadRotBox r1 p1 m1, hPadRotBox r1 p2 m1, hDisjRot r1 (padExpandedBox p1 m1) (padExpandedBox p2 m1)]

/-! ## Part 5: Cross-Scale SKY130 GDSII (`1 nm`) to RS-274X Gerber `FSLAX33Y33` (`1 µm`) Quantization -/

/-- Inward (floor) cross-scale quantization from `1 nm` SKY130 GDSII units to `1 µm` Gerber units. -/
def quantizeNmFloorUm (nm : Nat) : Nat :=
  VerifiedFoundry.ediv nm 1000

/-- Sub-micrometer nanometer residual in `[0, 1000)` via zero-axiom `VerifiedFoundry.emod`. -/
def quantizeNmRem (nm : Nat) : Nat :=
  VerifiedFoundry.emod nm 1000

/-- Outward (ceiling) cross-scale quantization from `1 nm` SKY130 GDSII units to `1 µm` Gerber units. -/
def quantizeNmCeilUm (nm : Nat) : Nat :=
  if VerifiedFoundry.emod nm 1000 == 0 then
    VerifiedFoundry.ediv nm 1000
  else
    VerifiedFoundry.ediv nm 1000 + 1

/-- Axis-aligned 2D package/interposer land pad in `1 µm` RS-274X Gerber `FSLAX33Y33` coordinates. -/
structure GerberFs33PadUm where
  netId : Nat
  xLoUm : Nat
  yLoUm : Nat
  xHiUm : Nat
  yHiUm : Nat
deriving Repr, DecidableEq

/-- Project a `1 µm` `GerberFs33PadUm` land pad into the signed micrometer `Box2DUm` geometry IR. -/
def GerberFs33PadUm.toBox2DUm (p : GerberFs33PadUm) : Box2DUm where
  x1 := Int.ofNat p.xLoUm
  y1 := Int.ofNat p.yLoUm
  x2 := Int.ofNat p.xHiUm
  y2 := Int.ofNat p.yHiUm

/-- Lift a `1 µm` `GerberFs33PadUm` land pad back into `1 nm` SKY130 GDSII database units. -/
def GerberFs33PadUm.toNmPlacedRect (layer datatype : Nat) (p : GerberFs33PadUm) :
    VerifiedFoundry.PlacedRect where
  layer    := layer
  datatype := datatype
  netId    := p.netId
  xLo      := 1000 * p.xLoUm
  yLo      := 1000 * p.yLoUm
  xHi      := 1000 * p.xHiUm
  yHi      := 1000 * p.yHiUm

/-- Outward silicon-to-package bounding-box quantizer (`[⌊xLo/1000⌋, ⌈xHi/1000⌉] × [⌊yLo/1000⌋, ⌈yHi/1000⌉]`). -/
def quantizeGdsRectOutwardUm (r : VerifiedFoundry.PlacedRect) : GerberFs33PadUm where
  netId := r.netId
  xLoUm := quantizeNmFloorUm r.xLo
  yLoUm := quantizeNmFloorUm r.yLo
  xHiUm := quantizeNmCeilUm r.xHi
  yHiUm := quantizeNmCeilUm r.yHi

/-- Fixed-width 6-digit big-endian Ucamco RS-274X `%FSLAX33Y33*%` (`%MOMM*%`) millimeter serializer. -/
def emitGerberFs33Mm (um : Nat) : String :=
  match encodeFixedDecDigits 6 um with
  | [u0, u1, u2, m0, m1, m2] => String.mk [m2, m1, m0, u2, u1, u0]
  | _ => "000000"

/-- Inverse parser for 6-digit Ucamco RS-274X `%FSLAX33Y33*%` (`%MOMM*%`) millimeter coordinate tokens. -/
def parseGerberFs33Mm (s : String) : Option Nat :=
  match s.data with
  | [m2, m1, m0, u2, u1, u0] => decodeFixedDecDigits [u0, u1, u2, m0, m1, m2]
  | _ => none

/-- Inward (floor) `1 nm` SKY130 GDSII coordinate serializer to RS-274X `%FSLAX33Y33*%` millimeters. -/
def emitNmFloorGerberFs33Mm (nm : Nat) : String :=
  emitGerberFs33Mm (quantizeNmFloorUm nm)

/-- Outward (ceiling) `1 nm` SKY130 GDSII coordinate serializer to RS-274X `%FSLAX33Y33*%` millimeters. -/
def emitNmCeilGerberFs33Mm (nm : Nat) : String :=
  emitGerberFs33Mm (quantizeNmCeilUm nm)

/-- Big-endian ASCII lexicographic order `≤` on serialized character lists. -/
def asciiCharsLexLe : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | c1 :: cs1, c2 :: cs2 =>
    if c1.toNat < c2.toNat then true
    else if c2.toNat < c1.toNat then false
    else asciiCharsLexLe cs1 cs2

private def asciiCharsLexLt : List Char → List Char → Bool
  | [], _ => false
  | _ :: _, [] => false
  | c1 :: cs1, c2 :: cs2 =>
    if c1.toNat < c2.toNat then true
    else if c2.toNat < c1.toNat then false
    else asciiCharsLexLt cs1 cs2

/-- Exact Euclidean division-remainder decomposition (`nm = 1000 * ediv nm 1000 + emod nm 1000`),
    sub-micrometer residual bound (`emod nm 1000 < 1000`), and tight inward/outward `1 µm` brackets. -/
theorem nm_to_um_euclid_ediv_emod_decomp (nm : Nat) :
    nm = 1000 * VerifiedFoundry.ediv nm 1000 + VerifiedFoundry.emod nm 1000 ∧
    VerifiedFoundry.emod nm 1000 < 1000 ∧
    1000 * quantizeNmFloorUm nm ≤ nm ∧
    nm < 1000 * (quantizeNmFloorUm nm + 1) ∧
    nm ≤ 1000 * quantizeNmCeilUm nm ∧
    1000 * quantizeNmCeilUm nm < nm + 1000 := by
  have h1000 : 0 < 1000 := by decide
  have hSpecFwd : 1000 * VerifiedFoundry.ediv nm 1000 + VerifiedFoundry.emod nm 1000 = nm :=
    VerifiedFoundry.ediv_mod_spec nm 1000 h1000
  have hRem : VerifiedFoundry.emod nm 1000 < 1000 :=
    VerifiedFoundry.emod_lt nm 1000 h1000
  have hFloorLo : 1000 * quantizeNmFloorUm nm ≤ nm := by
    unfold quantizeNmFloorUm
    have hle : 1000 * VerifiedFoundry.ediv nm 1000 ≤
        1000 * VerifiedFoundry.ediv nm 1000 + VerifiedFoundry.emod nm 1000 :=
      Nat.le_add_right _ _
    rwa [hSpecFwd] at hle
  have hFloorHi : nm < 1000 * (quantizeNmFloorUm nm + 1) := by
    unfold quantizeNmFloorUm
    have hlt : 1000 * VerifiedFoundry.ediv nm 1000 + VerifiedFoundry.emod nm 1000 <
        1000 * VerifiedFoundry.ediv nm 1000 + 1000 :=
      Nat.add_lt_add_left hRem _
    rw [hSpecFwd] at hlt
    have hmul : 1000 * (VerifiedFoundry.ediv nm 1000 + 1) =
        1000 * VerifiedFoundry.ediv nm 1000 + 1000 := by
      rw [Nat.mul_add, Nat.mul_one]
    rwa [hmul]
  have hCeil : nm ≤ 1000 * quantizeNmCeilUm nm ∧ 1000 * quantizeNmCeilUm nm < nm + 1000 := by
    unfold quantizeNmCeilUm
    cases hEq0 : (VerifiedFoundry.emod nm 1000 == 0) with
    | true =>
      rw [if_pos rfl]
      have hr0 : VerifiedFoundry.emod nm 1000 = 0 := of_decide_eq_true hEq0
      have hExact : 1000 * VerifiedFoundry.ediv nm 1000 = nm := by
        have hs := hSpecFwd; rw [hr0, Nat.add_zero] at hs; exact hs
      rw [hExact]
      exact ⟨Nat.le_refl nm, Nat.lt_add_of_pos_right h1000⟩
    | false =>
      rw [if_neg Bool.noConfusion]
      have hNe0 : VerifiedFoundry.emod nm 1000 ≠ 0 := of_decide_eq_false hEq0
      have hPosRem : 0 < VerifiedFoundry.emod nm 1000 := by
        cases hrc : VerifiedFoundry.emod nm 1000 with
        | zero => exact False.elim (hNe0 hrc)
        | succ m => exact Nat.succ_pos m
      have hmul : 1000 * (VerifiedFoundry.ediv nm 1000 + 1) =
          1000 * VerifiedFoundry.ediv nm 1000 + 1000 := by
        rw [Nat.mul_add, Nat.mul_one]
      rw [hmul]
      refine ⟨?_, ?_⟩
      · have hlt : 1000 * VerifiedFoundry.ediv nm 1000 + VerifiedFoundry.emod nm 1000 <
            1000 * VerifiedFoundry.ediv nm 1000 + 1000 :=
          Nat.add_lt_add_left hRem _
        rw [hSpecFwd] at hlt; exact Nat.le_of_lt hlt
      · have hlt1 : 1000 * VerifiedFoundry.ediv nm 1000 <
            1000 * VerifiedFoundry.ediv nm 1000 + VerifiedFoundry.emod nm 1000 :=
          Nat.lt_add_of_pos_right hPosRem
        rw [hSpecFwd] at hlt1; exact Nat.add_lt_add_right hlt1 1000
  exact ⟨hSpecFwd.symm, hRem, hFloorLo, hFloorHi, hCeil.1, hCeil.2⟩

/-- Outward cross-scale silicon-to-package pad-enclosure soundness for `1 nm` SKY130 GDSII rectangles. -/
theorem nm_bbox_enclosed_by_outward_um_pad
    (r : VerifiedFoundry.PlacedRect) (hx : r.xLo ≤ r.xHi) (hy : r.yLo ≤ r.yHi) :
    let pad := quantizeGdsRectOutwardUm r
    pad.netId = r.netId ∧
    pad.xLoUm ≤ pad.xHiUm ∧
    pad.yLoUm ≤ pad.yHiUm ∧
    1000 * pad.xLoUm ≤ r.xLo ∧
    r.xHi ≤ 1000 * pad.xHiUm ∧
    1000 * pad.yLoUm ≤ r.yLo ∧
    r.yHi ≤ 1000 * pad.yHiUm ∧
    r.xLo < 1000 * (pad.xLoUm + 1) ∧
    1000 * pad.xHiUm < r.xHi + 1000 ∧
    r.yLo < 1000 * (pad.yLoUm + 1) ∧
    1000 * pad.yHiUm < r.yHi + 1000 ∧
    (∀ xNm yNm : Nat,
      VerifiedFoundry.pointInRect r xNm yNm = true →
      VerifiedFoundry.pointInRect (pad.toNmPlacedRect r.layer r.datatype) xNm yNm = true) ∧
    boxContainedBool
      { x1 := Int.ofNat (quantizeNmFloorUm r.xLo)
        y1 := Int.ofNat (quantizeNmFloorUm r.yLo)
        x2 := Int.ofNat (quantizeNmFloorUm r.xHi)
        y2 := Int.ofNat (quantizeNmFloorUm r.yHi) }
      pad.toBox2DUm = true := by
  intro pad
  have natBleTrueOfLe : ∀ (a b : Nat), a ≤ b → Nat.ble a b = true := by
    intro a; induction a with
    | zero => intro b _; cases b <;> rfl
    | succ _ ih =>
      intro b h; cases b with
      | zero => exact nomatch h
      | succ b0 => exact ih b0 (Nat.le_of_succ_le_succ h)
  have natLeOfBleTrue : ∀ (a b : Nat), Nat.ble a b = true → a ≤ b := by
    intro a; induction a with
    | zero => intro b _; exact Nat.zero_le b
    | succ _ ih =>
      intro b h; cases b with
      | zero => exact nomatch h
      | succ b0 => exact Nat.succ_le_succ (ih b0 h)
  have leOfMulPosLe : ∀ {d a b : Nat}, 0 < d → d * a ≤ d * b → a ≤ b := by
    intro d a b hd h
    cases Nat.lt_or_ge b a with
    | inl hlt =>
      have h1 : d * (b + 1) ≤ d * a := Nat.mul_le_mul_left d hlt
      have h2 : d * b + d ≤ d * b := by
        have hm : d * (b + 1) = d * b + d := by rw [Nat.mul_add, Nat.mul_one]
        exact Nat.le_trans (hm ▸ h1) h
      exact False.elim (Nat.not_lt_of_ge h2 (Nat.lt_add_of_pos_right hd))
    | inr hge => exact hge
  have boolAndIntro : ∀ {a b : Bool}, a = true → b = true → (a && b) = true := by
    intro a b ha hb; rw [ha, hb]; rfl
  have h1000 : 0 < 1000 := by decide
  have ⟨_, _, hfxLo1, hfxLo2, _, _⟩ := nm_to_um_euclid_ediv_emod_decomp r.xLo
  have ⟨_, _, hfxHi1, _, hcxHi1, hcxHi2⟩ := nm_to_um_euclid_ediv_emod_decomp r.xHi
  have ⟨_, _, hfyLo1, hfyLo2, _, _⟩ := nm_to_um_euclid_ediv_emod_decomp r.yLo
  have ⟨_, _, hfyHi1, _, hcyHi1, hcyHi2⟩ := nm_to_um_euclid_ediv_emod_decomp r.yHi
  have hxPad : pad.xLoUm ≤ pad.xHiUm :=
    leOfMulPosLe h1000 (Nat.le_trans hfxLo1 (Nat.le_trans hx hcxHi1))
  have hyPad : pad.yLoUm ≤ pad.yHiUm :=
    leOfMulPosLe h1000 (Nat.le_trans hfyLo1 (Nat.le_trans hy hcyHi1))
  have hPt : ∀ xNm yNm : Nat,
      VerifiedFoundry.pointInRect r xNm yNm = true →
      VerifiedFoundry.pointInRect (pad.toNmPlacedRect r.layer r.datatype) xNm yNm = true := by
    intro xNm yNm hIn
    unfold VerifiedFoundry.pointInRect at hIn ⊢
    have ⟨h123, h4⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hIn
    have ⟨h12, h3⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h123
    have ⟨h1, h2⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h12
    have hxLoPt : 1000 * pad.xLoUm ≤ xNm := Nat.le_trans hfxLo1 (natLeOfBleTrue _ _ h1)
    have hxHiPt : xNm ≤ 1000 * pad.xHiUm := Nat.le_trans (natLeOfBleTrue _ _ h2) hcxHi1
    have hyLoPt : 1000 * pad.yLoUm ≤ yNm := Nat.le_trans hfyLo1 (natLeOfBleTrue _ _ h3)
    have hyHiPt : yNm ≤ 1000 * pad.yHiUm := Nat.le_trans (natLeOfBleTrue _ _ h4) hcyHi1
    exact boolAndIntro
      (boolAndIntro
        (boolAndIntro (natBleTrueOfLe _ _ hxLoPt) (natBleTrueOfLe _ _ hxHiPt))
        (natBleTrueOfLe _ _ hyLoPt))
      (natBleTrueOfLe _ _ hyHiPt)
  have hBox :
      boxContainedBool
        { x1 := Int.ofNat (quantizeNmFloorUm r.xLo)
          y1 := Int.ofNat (quantizeNmFloorUm r.yLo)
          x2 := Int.ofNat (quantizeNmFloorUm r.xHi)
          y2 := Int.ofNat (quantizeNmFloorUm r.yHi) }
        pad.toBox2DUm = true := by
    unfold boxContainedBool GerberFs33PadUm.toBox2DUm intLeBool; dsimp only
    have hfxHi : quantizeNmFloorUm r.xHi ≤ pad.xHiUm :=
      leOfMulPosLe h1000 (Nat.le_trans hfxHi1 hcxHi1)
    have hfyHi : quantizeNmFloorUm r.yHi ≤ pad.yHiUm :=
      leOfMulPosLe h1000 (Nat.le_trans hfyHi1 hcyHi1)
    exact boolAndIntro
      (boolAndIntro
        (boolAndIntro (natBleTrueOfLe _ _ (Nat.le_refl pad.xLoUm)) (natBleTrueOfLe _ _ hfxHi))
        (natBleTrueOfLe _ _ (Nat.le_refl pad.yLoUm)))
      (natBleTrueOfLe _ _ hfyHi)
  exact ⟨rfl, hxPad, hyPad,
    hfxLo1, hcxHi1, hfyLo1, hcyHi1,
    hfxLo2, hcxHi2, hfyLo2, hcyHi2,
    hPt, hBox⟩

private theorem quantizeNmFloorUm_mono {nm1 nm2 : Nat} (h : nm1 ≤ nm2) :
    quantizeNmFloorUm nm1 ≤ quantizeNmFloorUm nm2 := by
  have ⟨_, _, hf1Lo, _, _, _⟩ := nm_to_um_euclid_ediv_emod_decomp nm1
  have ⟨_, _, _, hf2Hi, _, _⟩ := nm_to_um_euclid_ediv_emod_decomp nm2
  cases Nat.lt_or_ge (quantizeNmFloorUm nm2) (quantizeNmFloorUm nm1) with
  | inl hlt =>
    have h1 : 1000 * (quantizeNmFloorUm nm2 + 1) ≤ 1000 * quantizeNmFloorUm nm1 :=
      Nat.mul_le_mul_left 1000 hlt
    have h2 : nm2 < nm1 := Nat.lt_of_lt_of_le hf2Hi (Nat.le_trans h1 hf1Lo)
    exact False.elim (Nat.not_lt_of_ge h h2)
  | inr hge => exact hge

private theorem quantizeNmCeilUm_mono {nm1 nm2 : Nat} (h : nm1 ≤ nm2) :
    quantizeNmCeilUm nm1 ≤ quantizeNmCeilUm nm2 := by
  have ⟨_, _, _, _, _, hc1Hi⟩ := nm_to_um_euclid_ediv_emod_decomp nm1
  have ⟨_, _, _, _, hc2Lo, _⟩ := nm_to_um_euclid_ediv_emod_decomp nm2
  cases Nat.lt_or_ge (quantizeNmCeilUm nm2) (quantizeNmCeilUm nm1) with
  | inl hlt =>
    have h1 : 1000 * (quantizeNmCeilUm nm2 + 1) ≤ 1000 * quantizeNmCeilUm nm1 :=
      Nat.mul_le_mul_left 1000 hlt
    have hmul : 1000 * (quantizeNmCeilUm nm2 + 1) = 1000 * quantizeNmCeilUm nm2 + 1000 := by
      rw [Nat.mul_add, Nat.mul_one]
    have h2 : nm1 + 1000 ≤ 1000 * quantizeNmCeilUm nm2 + 1000 :=
      Nat.add_le_add_right (Nat.le_trans h hc2Lo) 1000
    have h3 : nm1 + 1000 ≤ 1000 * quantizeNmCeilUm nm1 :=
      Nat.le_trans h2 (hmul ▸ h1)
    exact False.elim (Nat.not_lt_of_ge h3 hc1Hi)
  | inr hge => exact hge

private theorem decDigitChar_toNat_eq {u : Nat} (hu : u < 10) :
    (decDigitChar u).toNat = 48 + u := by
  revert hu
  cases u with | zero => intro _; rfl | succ u =>
  cases u with | zero => intro _; rfl | succ u =>
  cases u with | zero => intro _; rfl | succ u =>
  cases u with | zero => intro _; rfl | succ u =>
  cases u with | zero => intro _; rfl | succ u =>
  cases u with | zero => intro _; rfl | succ u =>
  cases u with | zero => intro _; rfl | succ u =>
  cases u with | zero => intro _; rfl | succ u =>
  cases u with | zero => intro _; rfl | succ u =>
  cases u with | zero => intro _; rfl | succ u =>
  intro h; exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 10 u) h)

private theorem ediv10_lt_pow10_step {k v : Nat} (hv : v < pow10Nat (k + 1)) :
    VerifiedFoundry.ediv v 10 < pow10Nat k := by
  have hmul : 10 * VerifiedFoundry.ediv v 10 ≤ v := by
    have hle : 10 * VerifiedFoundry.ediv v 10 ≤
        10 * VerifiedFoundry.ediv v 10 + VerifiedFoundry.emod v 10 := Nat.le_add_right _ _
    rwa [VerifiedFoundry.ediv_mod_spec v 10 (by decide)] at hle
  cases Nat.lt_or_ge (VerifiedFoundry.ediv v 10) (pow10Nat k) with
  | inl hlt => exact hlt
  | inr hge =>
    have hbig : 10 * pow10Nat k ≤ 10 * VerifiedFoundry.ediv v 10 := Nat.mul_le_mul_left 10 hge
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans hbig hmul) hv)

private theorem asciiCharsLexLe_refl : ∀ (xs : List Char), asciiCharsLexLe xs xs = true
  | [] => rfl
  | c :: cs => by
    unfold asciiCharsLexLe
    rw [if_neg (Nat.lt_irrefl c.toNat), if_neg (Nat.lt_irrefl c.toNat)]
    exact asciiCharsLexLe_refl cs

private theorem asciiCharsLexLt_imp_le_and_not_rev :
    ∀ (xs ys : List Char),
      asciiCharsLexLt xs ys = true →
      asciiCharsLexLe xs ys = true ∧ asciiCharsLexLe ys xs = false
  | [], _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | a :: as, b :: bs, h => by
    unfold asciiCharsLexLt at h
    unfold asciiCharsLexLe
    cases Nat.lt_or_ge a.toNat b.toNat with
    | inl hab =>
      have hnotba : ¬(b.toNat < a.toNat) := Nat.not_lt_of_ge (Nat.le_of_lt hab)
      rw [if_pos hab, if_neg hnotba, if_pos hab]
      exact ⟨rfl, rfl⟩
    | inr hba_ge =>
      have hnotab : ¬(a.toNat < b.toNat) := Nat.not_lt_of_ge hba_ge
      rw [if_neg hnotab] at h ⊢
      cases Nat.lt_or_ge b.toNat a.toNat with
      | inl hba => rw [if_pos hba] at h; exact nomatch h
      | inr hab_ge =>
        have hnotba : ¬(b.toNat < a.toNat) := Nat.not_lt_of_ge hab_ge
        rw [if_neg hnotba] at h ⊢
        rw [if_neg hnotba, if_neg hnotab]
        exact asciiCharsLexLt_imp_le_and_not_rev as bs h

private theorem asciiCharsLexLt_append_of_lt :
    ∀ (xs ys t1 t2 : List Char),
      asciiCharsLexLt xs ys = true →
      asciiCharsLexLt (xs ++ t1) (ys ++ t2) = true
  | [], _, _, _, h => nomatch h
  | _ :: _, [], _, _, h => nomatch h
  | a :: as, b :: bs, t1, t2, h => by
    unfold asciiCharsLexLt at h
    change asciiCharsLexLt (a :: (as ++ t1)) (b :: (bs ++ t2)) = true
    unfold asciiCharsLexLt
    cases Nat.lt_or_ge a.toNat b.toNat with
    | inl hab => rw [if_pos hab]
    | inr hba_ge =>
      have hnotab : ¬(a.toNat < b.toNat) := Nat.not_lt_of_ge hba_ge
      rw [if_neg hnotab] at h ⊢
      cases Nat.lt_or_ge b.toNat a.toNat with
      | inl hba => rw [if_pos hba] at h; exact nomatch h
      | inr hab_ge =>
        have hnotba : ¬(b.toNat < a.toNat) := Nat.not_lt_of_ge hab_ge
        rw [if_neg hnotba] at h ⊢
        exact asciiCharsLexLt_append_of_lt as bs t1 t2 h

private theorem asciiCharsLexLt_same_prefix :
    ∀ (xs t1 t2 : List Char),
      asciiCharsLexLt (xs ++ t1) (xs ++ t2) = asciiCharsLexLt t1 t2
  | [], _, _ => rfl
  | c :: cs, t1, t2 => by
    change (if c.toNat < c.toNat then true
            else if c.toNat < c.toNat then false
            else asciiCharsLexLt (cs ++ t1) (cs ++ t2)) = asciiCharsLexLt t1 t2
    rw [if_neg (Nat.lt_irrefl c.toNat), if_neg (Nat.lt_irrefl c.toNat)]
    exact asciiCharsLexLt_same_prefix cs t1 t2

private theorem encodeFixedDecDigits_rev_lexLt :
    ∀ (k u1 u2 : Nat),
      u1 < pow10Nat k → u2 < pow10Nat k → u1 < u2 →
      asciiCharsLexLt (encodeFixedDecDigits k u1).reverse (encodeFixedDecDigits k u2).reverse = true
  | 0, u1, u2, h1, h2, hlt => by
    dsimp only [pow10Nat] at h1 h2
    cases u1 with
    | zero =>
      cases u2 with
      | zero => exact False.elim (Nat.lt_irrefl 0 hlt)
      | succ m => exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le m)) h2)
    | succ m => exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le m)) h1)
  | k + 1, u1, u2, h1, u2h, hlt => by
    have charsAppAssoc : ∀ (xs ys zs : List Char), (xs ++ ys) ++ zs = xs ++ (ys ++ zs) := by
      intro xs; induction xs with
      | nil => intro _ _; rfl
      | cons c cs ih => intro ys zs; exact congrArg (c :: ·) (ih ys zs)
    have charsRevAuxEq : ∀ (xs acc : List Char), List.reverseAux xs acc = xs.reverse ++ acc := by
      intro xs; induction xs with
      | nil => intro _; rfl
      | cons c cs ih =>
        intro acc; change List.reverseAux cs (c :: acc) = List.reverseAux cs [c] ++ acc
        rw [ih (c :: acc), ih [c], charsAppAssoc]; rfl
    have charsRevCons : ∀ (c : Char) (cs : List Char), (c :: cs).reverse = cs.reverse ++ [c] :=
      fun c cs => charsRevAuxEq cs [c]
    dsimp only [encodeFixedDecDigits]
    rw [charsRevCons, charsRevCons]
    let q1 := VerifiedFoundry.ediv u1 10
    let r1 := VerifiedFoundry.emod u1 10
    let q2 := VerifiedFoundry.ediv u2 10
    let r2 := VerifiedFoundry.emod u2 10
    have hSpec1 : 10 * q1 + r1 = u1 := VerifiedFoundry.ediv_mod_spec u1 10 (by decide)
    have hSpec2 : 10 * q2 + r2 = u2 := VerifiedFoundry.ediv_mod_spec u2 10 (by decide)
    have hr1 : r1 < 10 := VerifiedFoundry.emod_lt u1 10 (by decide)
    have hr2 : r2 < 10 := VerifiedFoundry.emod_lt u2 10 (by decide)
    cases Nat.lt_or_ge q1 q2 with
    | inl hqlt =>
      exact asciiCharsLexLt_append_of_lt _ _ _ _
        (encodeFixedDecDigits_rev_lexLt k q1 q2 (ediv10_lt_pow10_step h1) (ediv10_lt_pow10_step u2h) hqlt)
    | inr hqge =>
      cases Nat.lt_or_ge q2 q1 with
      | inl hqgt =>
        have hstep1 : 10 * q2 + r2 < 10 * q2 + 10 := Nat.add_lt_add_left hr2 (10 * q2)
        have hmul : 10 * (q2 + 1) = 10 * q2 + 10 := by rw [Nat.mul_add, Nat.mul_one]
        have hstep2 : 10 * (q2 + 1) ≤ 10 * q1 := Nat.mul_le_mul_left 10 hqgt
        have hstep3 : 10 * q1 ≤ 10 * q1 + r1 := Nat.le_add_right _ _
        have hu2lt : u2 < u1 := by
          rw [← hSpec2, ← hSpec1]
          exact Nat.lt_of_lt_of_le (hmul ▸ hstep1) (Nat.le_trans hstep2 hstep3)
        exact False.elim (Nat.not_lt_of_ge (Nat.le_of_lt hlt) hu2lt)
      | inr hqle =>
        have hqeq : q1 = q2 := Nat.le_antisymm hqle hqge
        change asciiCharsLexLt ((encodeFixedDecDigits k q1).reverse ++ [decDigitChar r1])
          ((encodeFixedDecDigits k q2).reverse ++ [decDigitChar r2]) = true
        rw [← hqeq, asciiCharsLexLt_same_prefix]
        have hrlt : r1 < r2 := by
          have hlt' : 10 * q1 + r1 < 10 * q1 + r2 := by
            have hs2 := hSpec2; rw [← hqeq] at hs2; rw [hSpec1, hs2]; exact hlt
          exact Nat.lt_of_add_lt_add_left hlt'
        unfold asciiCharsLexLt
        have hc : (decDigitChar r1).toNat < (decDigitChar r2).toNat := by
          rw [decDigitChar_toNat_eq hr1, decDigitChar_toNat_eq hr2]
          exact Nat.add_lt_add_left hrlt 48
        rw [if_pos hc]

private theorem parseGerberFs33Mm_emitGerberFs33Mm {um : Nat} (hBound : um < 1000000) :
    parseGerberFs33Mm (emitGerberFs33Mm um) = some um := by
  have decDigitRoundtrip : ∀ {u : Nat}, u < 10 → decodeDecDigitChar (decDigitChar u) = some u := by
    intro u hu; revert hu
    cases u with | zero => intro _; decide | succ u =>
    cases u with | zero => intro _; decide | succ u =>
    cases u with | zero => intro _; decide | succ u =>
    cases u with | zero => intro _; decide | succ u =>
    cases u with | zero => intro _; decide | succ u =>
    cases u with | zero => intro _; decide | succ u =>
    cases u with | zero => intro _; decide | succ u =>
    cases u with | zero => intro _; decide | succ u =>
    cases u with | zero => intro _; decide | succ u =>
    cases u with | zero => intro _; decide | succ u =>
    intro h; exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 10 u) h)
  have fixedDigitsRoundtrip : ∀ (k v : Nat),
      v < pow10Nat k → decodeFixedDecDigits (encodeFixedDecDigits k v) = some v := by
    intro k; induction k with
    | zero =>
      intro v hv; dsimp only [pow10Nat] at hv
      cases v with
      | zero => rfl
      | succ m => exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le m)) hv)
    | succ k0 ih =>
      intro v hv; dsimp only [encodeFixedDecDigits, decodeFixedDecDigits]
      have hRem := decDigitRoundtrip (VerifiedFoundry.emod_lt v 10 (by decide))
      rw [hRem, ih (VerifiedFoundry.ediv v 10) (ediv10_lt_pow10_step hv)]
      dsimp only
      rw [Nat.add_comm (VerifiedFoundry.emod v 10) (10 * VerifiedFoundry.ediv v 10),
          VerifiedFoundry.ediv_mod_spec v 10 (by decide)]
  let d0 := VerifiedFoundry.emod um 10
  let q0 := VerifiedFoundry.ediv um 10
  let d1 := VerifiedFoundry.emod q0 10
  let q1 := VerifiedFoundry.ediv q0 10
  let d2 := VerifiedFoundry.emod q1 10
  let q2 := VerifiedFoundry.ediv q1 10
  let d3 := VerifiedFoundry.emod q2 10
  let q3 := VerifiedFoundry.ediv q2 10
  let d4 := VerifiedFoundry.emod q3 10
  let q4 := VerifiedFoundry.ediv q3 10
  let d5 := VerifiedFoundry.emod q4 10
  have hEnc6 : encodeFixedDecDigits 6 um =
      [decDigitChar d0, decDigitChar d1, decDigitChar d2,
       decDigitChar d3, decDigitChar d4, decDigitChar d5] := rfl
  unfold emitGerberFs33Mm parseGerberFs33Mm
  rw [hEnc6]; dsimp only; rw [← hEnc6]
  have hPow : pow10Nat 6 = 1000000 := rfl
  exact fixedDigitsRoundtrip 6 um (hPow.symm ▸ hBound)

private theorem emitGerberFs33Mm_lexLe_iff {u1 u2 : Nat}
    (h1 : u1 < 1000000) (h2 : u2 < 1000000) :
    u1 ≤ u2 ↔ asciiCharsLexLe (emitGerberFs33Mm u1).data (emitGerberFs33Mm u2).data = true := by
  have hPow : pow10Nat 6 = 1000000 := rfl
  have hData1 : (emitGerberFs33Mm u1).data = (encodeFixedDecDigits 6 u1).reverse := rfl
  have hData2 : (emitGerberFs33Mm u2).data = (encodeFixedDecDigits 6 u2).reverse := rfl
  rw [hData1, hData2]
  cases Nat.lt_or_ge u1 u2 with
  | inl hlt =>
    have hlex := asciiCharsLexLt_imp_le_and_not_rev _ _
      (encodeFixedDecDigits_rev_lexLt 6 u1 u2 (hPow.symm ▸ h1) (hPow.symm ▸ h2) hlt)
    exact ⟨fun _ => hlex.1, fun _ => Nat.le_of_lt hlt⟩
  | inr hge =>
    cases Nat.lt_or_ge u2 u1 with
    | inl hgt =>
      have hlex := asciiCharsLexLt_imp_le_and_not_rev _ _
        (encodeFixedDecDigits_rev_lexLt 6 u2 u1 (hPow.symm ▸ h2) (hPow.symm ▸ h1) hgt)
      refine ⟨fun hle => False.elim (Nat.not_lt_of_ge hle hgt), fun htrue => ?_⟩
      rw [hlex.2] at htrue; exact nomatch htrue
    | inr hle =>
      have heq : u1 = u2 := Nat.le_antisymm hle hge
      rw [heq]
      exact ⟨fun _ => asciiCharsLexLe_refl _, fun _ => Nat.le_refl u2⟩

/-- Cross-scale silicon-to-package foundry coordinate quantization, outward pad enclosure,
    guard-band DRC clearance preservation, and RS-274X Gerber `FSLAX33Y33` round-trip and
    ASCII lexicographic order-monotonicity. -/
theorem nm_to_um_gerber_quantization_enclosure_and_monotonicity
    (r1 r2 : VerifiedFoundry.PlacedRect) (clearUm : Nat)
    (hx1 : r1.xLo ≤ r1.xHi) (hy1 : r1.yLo ≤ r1.yHi) :
    let pad1 := quantizeGdsRectOutwardUm r1
    let pad2 := quantizeGdsRectOutwardUm r2
    (1000 * pad1.xLoUm ≤ r1.xLo ∧ r1.xHi ≤ 1000 * pad1.xHiUm ∧
     1000 * pad1.yLoUm ≤ r1.yLo ∧ r1.yHi ≤ 1000 * pad1.yHiUm ∧
     (∀ xNm yNm : Nat,
       VerifiedFoundry.pointInRect r1 xNm yNm = true →
       VerifiedFoundry.pointInRect (pad1.toNmPlacedRect r1.layer r1.datatype) xNm yNm = true)) ∧
    (r1.xHi + 1000 * (clearUm + 1) ≤ r2.xLo → pad1.xHiUm + clearUm ≤ pad2.xLoUm) ∧
    (∀ (nm1 nm2 u1 u2 : Nat),
      (nm1 = 1000 * VerifiedFoundry.ediv nm1 1000 + VerifiedFoundry.emod nm1 1000 ∧
       VerifiedFoundry.emod nm1 1000 < 1000) ∧
      (u1 < 1000000 →
        parseGerberFs33Mm (emitGerberFs33Mm u1) = some u1 ∧
        parseUmFromMmDec3 (emitUmAsMmDec3 u1) = some u1) ∧
      (u1 < 1000000 → u2 < 1000000 →
        (u1 ≤ u2 ↔ asciiCharsLexLe (emitGerberFs33Mm u1).data (emitGerberFs33Mm u2).data = true)) ∧
      (nm1 ≤ nm2 → nm2 < 1000000000 →
        quantizeNmFloorUm nm1 ≤ quantizeNmFloorUm nm2 ∧
        asciiCharsLexLe (emitNmFloorGerberFs33Mm nm1).data (emitNmFloorGerberFs33Mm nm2).data = true ∧
        parseGerberFs33Mm (emitNmFloorGerberFs33Mm nm1) = some (quantizeNmFloorUm nm1) ∧
        parseUmFromMmDec3 (emitUmAsMmDec3 (quantizeNmFloorUm nm1)) = some (quantizeNmFloorUm nm1)) ∧
      (nm1 ≤ nm2 → nm2 ≤ 999999000 →
        quantizeNmCeilUm nm1 ≤ quantizeNmCeilUm nm2 ∧
        asciiCharsLexLe (emitNmCeilGerberFs33Mm nm1).data (emitNmCeilGerberFs33Mm nm2).data = true ∧
        parseGerberFs33Mm (emitNmCeilGerberFs33Mm nm2) = some (quantizeNmCeilUm nm2))) := by
  intro pad1 pad2
  have ltOfMulPosLt : ∀ {d a b : Nat}, d * a < d * b → a < b := by
    intro d a b h
    cases Nat.lt_or_ge a b with
    | inl hlt => exact hlt
    | inr hge => exact False.elim (Nat.not_lt_of_ge (Nat.mul_le_mul_left d hge) h)
  have ⟨_, _, _, hxLoE, hxHiE, hyLoE, hyHiE, _, _, _, _, hPtE, _⟩ :=
    nm_bbox_enclosed_by_outward_um_pad r1 hx1 hy1
  have hSep : r1.xHi + 1000 * (clearUm + 1) ≤ r2.xLo → pad1.xHiUm + clearUm ≤ pad2.xLoUm := by
    intro hGap
    have ⟨_, _, _, _, _, hcHi⟩ := nm_to_um_euclid_ediv_emod_decomp r1.xHi
    have ⟨_, _, _, hfLo, _, _⟩ := nm_to_um_euclid_ediv_emod_decomp r2.xLo
    have hL : 1000 * (pad1.xHiUm + clearUm) < r1.xHi + 1000 * (clearUm + 1) := by
      have hm1 : 1000 * (pad1.xHiUm + clearUm) = 1000 * pad1.xHiUm + 1000 * clearUm :=
        Nat.mul_add 1000 pad1.xHiUm clearUm
      have hm2 : r1.xHi + 1000 * (clearUm + 1) = (r1.xHi + 1000) + 1000 * clearUm := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.add_comm (1000 * clearUm) 1000, ← Nat.add_assoc]
      rw [hm1, hm2]
      exact Nat.add_lt_add_right hcHi (1000 * clearUm)
    have hLtMul : 1000 * (pad1.xHiUm + clearUm) < 1000 * (pad2.xLoUm + 1) :=
      Nat.lt_trans (Nat.lt_of_lt_of_le hL hGap) hfLo
    exact Nat.le_of_lt_succ (ltOfMulPosLt hLtMul)
  refine ⟨⟨hxLoE, hxHiE, hyLoE, hyHiE, hPtE⟩, hSep, fun nm1 nm2 u1 u2 => ?_⟩
  refine ⟨let ⟨hSpec, hRem, _, _, _, _⟩ := nm_to_um_euclid_ediv_emod_decomp nm1
          ⟨hSpec, hRem⟩,
    fun hUm => ⟨parseGerberFs33Mm_emitGerberFs33Mm hUm,
      parseUmFromMmDec3_emitUmAsMmDec3_roundtrip (Nat.lt_trans hUm (by decide : 1000000 < 10000000))⟩,
    fun h1 h2 => emitGerberFs33Mm_lexLe_iff h1 h2,
    ?_, ?_⟩
  · intro hle hBound2
    have hMono := quantizeNmFloorUm_mono hle
    have hq2Lt : quantizeNmFloorUm nm2 < 1000000 := by
      have ⟨_, _, hf2Lo, _, _, _⟩ := nm_to_um_euclid_ediv_emod_decomp nm2
      exact ltOfMulPosLt (Nat.lt_of_le_of_lt hf2Lo hBound2)
    have hq1Lt : quantizeNmFloorUm nm1 < 1000000 := Nat.lt_of_le_of_lt hMono hq2Lt
    exact ⟨hMono,
      (emitGerberFs33Mm_lexLe_iff hq1Lt hq2Lt).1 hMono,
      parseGerberFs33Mm_emitGerberFs33Mm hq1Lt,
      parseUmFromMmDec3_emitUmAsMmDec3_roundtrip (Nat.lt_trans hq1Lt (by decide : 1000000 < 10000000))⟩
  · intro hle hBound2
    have hMono := quantizeNmCeilUm_mono hle
    have hq2Lt : quantizeNmCeilUm nm2 < 1000000 := by
      have ⟨_, _, _, _, _, hc2Hi⟩ := nm_to_um_euclid_ediv_emod_decomp nm2
      have hAdd : nm2 + 1000 ≤ 1000 * 1000000 :=
        Nat.le_trans (Nat.add_le_add_right hBound2 1000) (by decide : 999999000 + 1000 ≤ 1000 * 1000000)
      exact ltOfMulPosLt (Nat.lt_of_lt_of_le hc2Hi hAdd)
    have hq1Lt : quantizeNmCeilUm nm1 < 1000000 := Nat.lt_of_le_of_lt hMono hq2Lt
    exact ⟨hMono,
      (emitGerberFs33Mm_lexLe_iff hq1Lt hq2Lt).1 hMono,
      parseGerberFs33Mm_emitGerberFs33Mm hq2Lt⟩

/-! ## Part 6: Setoid-Enriched Grothendieck Fibration (`UGrothendieck`) & Contravariant Catalog Cost Cocycle -/

section CatalogGrothendieckFibration

universe u v w

/-- Total-space object `(base, fiber)` of the Grothendieck construction `∫ F` for any covariant
    Setoid-valued functor `F : FieldLean.Core.UFunctor C FieldLean.Core.SetoidUCat`. -/
structure UGrothendieckObj {ObjC : Type u} {C : FieldLean.Core.UCategory.{u, v} ObjC}
    (F : FieldLean.Core.UFunctor C FieldLean.Core.SetoidUCat.{w}) : Type (max u w) where
  base  : ObjC
  fiber : (F.obj base).Carrier

/-- Total-space morphism `(X.base, X.fiber) ⟶ (Y.base, Y.fiber)` in `∫ F`. -/
structure UGrothendieckHom {ObjC : Type u} {C : FieldLean.Core.UCategory.{u, v} ObjC}
    (F : FieldLean.Core.UFunctor C FieldLean.Core.SetoidUCat.{w})
    (X Y : UGrothendieckObj F) : Type v where
  baseHom        : C.Hom X.base Y.base
  fiberTransport : (F.obj Y.base).equiv ((F.map baseHom).toFun X.fiber) Y.fiber

/-- Setoid-enriched Grothendieck total category `UGrothendieck F` (`∫ F`) over `FieldLean.Core.UCategory`. -/
def UGrothendieck {ObjC : Type u} {C : FieldLean.Core.UCategory.{u, v} ObjC}
    (F : FieldLean.Core.UFunctor C FieldLean.Core.SetoidUCat.{w}) :
    FieldLean.Core.UCategory.{max u w, v} (UGrothendieckObj F) where
  Hom   := UGrothendieckHom F
  equiv := fun f g => C.equiv f.baseHom g.baseHom
  id    := fun X =>
    { baseHom        := C.id X.base
      fiberTransport := (F.map_id X.base) X.fiber }
  comp  := fun {X _ Z} f g =>
    { baseHom        := C.comp f.baseHom g.baseHom
      fiberTransport :=
        (F.obj Z.base).trans
          ((F.map_comp f.baseHom g.baseHom) X.fiber)
          ((F.obj Z.base).trans
            ((F.map g.baseHom).congr f.fiberTransport)
            g.fiberTransport) }
  equiv_refl  := fun f => C.equiv_refl f.baseHom
  equiv_symm  := fun h => C.equiv_symm h
  equiv_trans := fun h1 h2 => C.equiv_trans h1 h2
  comp_congr  := fun hf hg => C.comp_congr hf hg
  id_comp     := fun f => C.id_comp f.baseHom
  comp_id     := fun f => C.comp_id f.baseHom
  assoc       := fun f g h => C.assoc f.baseHom g.baseHom h.baseHom

/-- Canonical fibration projection functor `π_F : UGrothendieck F ⥤ C`. -/
def uGrothendieckProjFunctor {ObjC : Type u} {C : FieldLean.Core.UCategory.{u, v} ObjC}
    (F : FieldLean.Core.UFunctor C FieldLean.Core.SetoidUCat.{w}) :
    FieldLean.Core.UFunctor (UGrothendieck F) C where
  obj       := fun X => X.base
  map       := fun f => f.baseHom
  map_congr := fun h => h
  map_id    := fun X => C.equiv_refl (C.id X.base)
  map_comp  := fun f g => C.equiv_refl (C.comp f.baseHom g.baseHom)

/-- Target total-space object `(B, (F.map u)(X.fiber))` of the opcartesian cleavage lift along `u`. -/
def uGrothendieckOpcartesianObj {ObjC : Type u} {C : FieldLean.Core.UCategory.{u, v} ObjC}
    (F : FieldLean.Core.UFunctor C FieldLean.Core.SetoidUCat.{w})
    (X : UGrothendieckObj F) {B : ObjC} (u : C.Hom X.base B) : UGrothendieckObj F where
  base  := B
  fiber := (F.map u).toFun X.fiber

/-- Canonical opcartesian lift morphism `X ⟶ u_*(X)` in `UGrothendieck F` over `u`. -/
def uGrothendieckOpcartesianLift {ObjC : Type u} {C : FieldLean.Core.UCategory.{u, v} ObjC}
    (F : FieldLean.Core.UFunctor C FieldLean.Core.SetoidUCat.{w})
    (X : UGrothendieckObj F) {B : ObjC} (u : C.Hom X.base B) :
    (UGrothendieck F).Hom X (uGrothendieckOpcartesianObj F X u) where
  baseHom        := u
  fiberTransport := (F.obj B).refl ((F.map u).toFun X.fiber)

/-- Universal opcartesian factorization morphism `u_*(X) ⟶ Z` in `UGrothendieck F`. -/
def uGrothendieckOpcartesianFactor {ObjC : Type u} {C : FieldLean.Core.UCategory.{u, v} ObjC}
    (F : FieldLean.Core.UFunctor C FieldLean.Core.SetoidUCat.{w})
    {X Z : UGrothendieckObj F} {B : ObjC}
    (u : C.Hom X.base B) (k : (UGrothendieck F).Hom X Z) (v : C.Hom B Z.base)
    (hFactor : C.equiv (C.comp u v) k.baseHom) :
    (UGrothendieck F).Hom (uGrothendieckOpcartesianObj F X u) Z where
  baseHom        := v
  fiberTransport :=
    (F.obj Z.base).trans
      ((F.obj Z.base).symm ((F.map_comp u v) X.fiber))
      ((F.obj Z.base).trans
        ((F.map_congr hFactor) X.fiber)
        k.fiberTransport)

/-- Morphism in `CatalogInclusionUCat`: sub-catalog inclusion witness `∀ p ∈ cat1, p ∈ cat2`. -/
structure CatalogInclusionHom (cat1 cat2 : List OrderableCotsPart) : Type where
  subcatalog : ∀ p, p ∈ cat1 → p ∈ cat2

/-- Thin Setoid-enriched base category `CatalogInclusionUCat` of COTS component catalogs. -/
def CatalogInclusionUCat : FieldLean.Core.UCategory.{0, 0} (List OrderableCotsPart) where
  Hom         := CatalogInclusionHom
  equiv       := fun _ _ => True
  id          := fun _ => ⟨fun _ hp => hp⟩
  comp        := fun f g => ⟨fun p hp => g.subcatalog p (f.subcatalog p hp)⟩
  equiv_refl  := fun _ => trivial
  equiv_symm  := fun _ => trivial
  equiv_trans := fun _ _ => trivial
  comp_congr  := fun _ _ => trivial
  id_comp     := fun _ => trivial
  comp_id     := fun _ => trivial
  assoc       := fun _ _ _ => trivial

/-- The empty catalog `[]` is initial in `CatalogInclusionUCat`. -/
def catalogInclusionUCat_initial : FieldLean.Core.UInitialObj CatalogInclusionUCat where
  bot    := []
  toObj  := fun _ => ⟨fun _ h => nomatch h⟩
  unique := fun _ => trivial

/-- Covariant preservation of schematic feasibility and post-layout board catalog provenance
    under sub-catalog inclusion `∀ p ∈ cat1, p ∈ cat2`. -/
theorem feasibleSchematic_covariant_under_catalog_inclusion
    (sys : SystemGraphSpec) {cat1 cat2 : List OrderableCotsPart}
    (hSub : ∀ p, p ∈ cat1 → p ∈ cat2) :
    (∀ s : SynthesizedSchematic,
      checkComplexSchemValidWithCatalogBool cat1 sys s = true →
      checkComplexSchemValidWithCatalogBool cat2 sys s = true) ∧
    (∀ b : RoutedPcbaBoard,
      checkBoardPlacedFromCatalogBool cat1 b = true →
      checkBoardPlacedFromCatalogBool cat2 b = true) := by
  have memMapSku : ∀ {xs : List OrderableCotsPart} {a : OrderableCotsPart},
      a ∈ xs → a.skuIndex ∈ xs.map (·.skuIndex) := by
    intro xs; induction xs with
    | nil => intro _ h; exact nomatch h
    | cons _ _ ih =>
      intro _ h; cases h with
      | head => exact List.Mem.head _
      | tail _ htl => exact List.Mem.tail _ (ih htl)
  have elemTrueOfMem : ∀ (k : Nat) {ys : List Nat} {y : Nat},
      y ∈ ys → (k == y) = true → List.elem k ys = true := by
    intro k ys; induction ys with
    | nil => intro _ hmem _; exact nomatch hmem
    | cons b _ ih =>
      intro _ hmem heq; unfold List.elem
      cases hmem with
      | head => rw [heq]
      | tail _ htl =>
        have hRest := ih htl heq
        cases k == b with | true => rfl | false => exact hRest
  have elemMonoSubset : ∀ (k : Nat) {xs ys : List Nat},
      (∀ x, x ∈ xs → x ∈ ys) → List.elem k xs = true → List.elem k ys = true := by
    intro k xs; induction xs with
    | nil => intro _ _ h; exact nomatch h
    | cons a _ ih =>
      intro _ hS hEl; unfold List.elem at hEl
      cases hka : (k == a) with
      | true => exact elemTrueOfMem k (hS a (List.Mem.head _)) hka
      | false =>
        rw [hka] at hEl
        exact ih (fun x hx => hS x (List.Mem.tail _ hx)) hEl
  have anyTrueOfMem : ∀ (p : OrderableCotsPart → Bool) {ys : List OrderableCotsPart} {y : OrderableCotsPart},
      y ∈ ys → p y = true → ys.any p = true := by
    intro p ys; induction ys with
    | nil => intro _ hmem _; exact nomatch hmem
    | cons b _ ih =>
      intro _ hmem hpy; dsimp only [List.any]
      cases hmem with
      | head => rw [hpy]; rfl
      | tail _ htl => rw [ih htl hpy]; cases p b <;> rfl
  have anyMonoSubset : ∀ (p : OrderableCotsPart → Bool) {xs ys : List OrderableCotsPart},
      (∀ x, x ∈ xs → x ∈ ys) → xs.any p = true → ys.any p = true := by
    intro p xs; induction xs with
    | nil => intro _ _ h; exact nomatch h
    | cons a _ ih =>
      intro _ hS hAny; dsimp only [List.any] at hAny
      cases hpa : p a with
      | true => exact anyTrueOfMem p (hS a (List.Mem.head _)) hpa
      | false =>
        rw [hpa] at hAny
        exact ih (fun x hx => hS x (List.Mem.tail _ hx)) hAny
  have allMonoComp : ∀ {p q : SynthesizedCompInst → Bool},
      (∀ x, p x = true → q x = true) →
      ∀ {xs : List SynthesizedCompInst}, xs.all p = true → xs.all q = true := by
    intro p q hpq xs; induction xs with
    | nil => intro _; rfl
    | cons a _ ih =>
      intro hall; unfold List.all at hall ⊢
      cases hpa : p a with
      | false => rw [hpa] at hall; exact nomatch hall
      | true => rw [hpa] at hall; rw [hpq a hpa]; exact ih hall
  have allMonoPlaced : ∀ {p q : PlacedPcbaComp → Bool},
      (∀ x, p x = true → q x = true) →
      ∀ {xs : List PlacedPcbaComp}, xs.all p = true → xs.all q = true := by
    intro p q hpq xs; induction xs with
    | nil => intro _; rfl
    | cons a _ ih =>
      intro hall; unfold List.all at hall ⊢
      cases hpa : p a with
      | false => rw [hpa] at hall; exact nomatch hall
      | true => rw [hpa] at hall; rw [hpq a hpa]; exact ih hall
  have hMapSub : ∀ k, k ∈ cat1.map (·.skuIndex) → k ∈ cat2.map (·.skuIndex) := by
    intro k hk
    have go : ∀ {xs : List OrderableCotsPart},
        (∀ p, p ∈ xs → p ∈ cat2) → k ∈ xs.map (·.skuIndex) → k ∈ cat2.map (·.skuIndex) := by
      intro xs; induction xs with
      | nil => intro _ h; exact nomatch h
      | cons a _ ih =>
        intro hS hMem; cases hMem with
        | head => exact memMapSku (hS a (List.Mem.head _))
        | tail _ htl => exact ih (fun p hp => hS p (List.Mem.tail _ hp)) htl
    exact go hSub hk
  refine ⟨?_, ?_⟩
  · intro s hValid
    unfold checkComplexSchemValidWithCatalogBool at hValid ⊢
    dsimp only at hValid ⊢
    have ⟨h12, hStruct⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hValid
    have ⟨hBase, hSkus1⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h12
    have hSkus2 : s.components.all (fun c => (cat2.map (·.skuIndex)).contains c.part.skuIndex) = true :=
      allMonoComp (fun c hc => elemMonoSubset c.part.skuIndex hMapSub hc) hSkus1
    rw [hBase, hSkus2, hStruct]; rfl
  · intro b hPlaced
    unfold checkBoardPlacedFromCatalogBool at hPlaced ⊢
    exact allMonoPlaced
      (fun pc hAny => anyMonoSubset
        (fun p => (p.skuIndex == pc.compInst.part.skuIndex) && (p == pc.compInst.part))
        hSub hAny)
      hPlaced

/-- Fiber `SetoidCarrier` over `cat` of feasible schematics for `sys`. -/
def CatalogFeasibleDesignSetoid (cat : List OrderableCotsPart) (sys : SystemGraphSpec) :
    FieldLean.Core.SetoidCarrier.{0} where
  Carrier := { s : SynthesizedSchematic // checkComplexSchemValidWithCatalogBool cat sys s = true }
  equiv   := fun d1 d2 => d1.1 = d2.1
  refl    := fun _ => rfl
  symm    := Eq.symm
  trans   := Eq.trans

/-- Covariant fiber functor `CatalogInclusionUCat ⥤ SetoidUCat` sending each catalog `cat` to its
    feasible schematic design fiber `CatalogFeasibleDesignSetoid cat sys`. -/
def catalogFeasibleFiberFunctor (sys : SystemGraphSpec) :
    FieldLean.Core.UFunctor CatalogInclusionUCat FieldLean.Core.SetoidUCat.{0} where
  obj := fun cat => CatalogFeasibleDesignSetoid cat sys
  map := fun f =>
    { toFun := fun d =>
        ⟨d.1, (feasibleSchematic_covariant_under_catalog_inclusion sys f.subcatalog).1 d.1 d.2⟩
      congr := fun h => h }
  map_congr := fun _ _ => rfl
  map_id    := fun _ _ => rfl
  map_comp  := fun _ _ _ => rfl

/-- Object `(cat, ⟨schem, hValid⟩)` of the Grothendieck total category `CatalogDesignFiberUCat sys`. -/
abbrev CatalogDesignFiberObj (sys : SystemGraphSpec) : Type :=
  UGrothendieckObj (catalogFeasibleFiberFunctor sys)

/-- Total Setoid-enriched Grothendieck category `CatalogDesignFiberUCat sys` (`∫ F_sys`). -/
def CatalogDesignFiberUCat (sys : SystemGraphSpec) :
    FieldLean.Core.UCategory.{0, 0} (CatalogDesignFiberObj sys) :=
  UGrothendieck (catalogFeasibleFiberFunctor sys)

/-- Canonical fibration projection functor `CatalogDesignFiberUCat sys ⥤ CatalogInclusionUCat`. -/
def catalogDesignFiberProjFunctor (sys : SystemGraphSpec) :
    FieldLean.Core.UFunctor (CatalogDesignFiberUCat sys) CatalogInclusionUCat :=
  uGrothendieckProjFunctor (catalogFeasibleFiberFunctor sys)

/-- Standalone turnkey cost (unit price + SMT feeder setup fee, in micro-USD) of a single COTS part. -/
def partStandaloneTurnkeyMicroUsd (p : OrderableCotsPart) : Nat :=
  p.unitMicroUsd + p.feederMicroUsd

/-- Signed turnkey cost variation `(cost(s1), cost(s2)) ∈ UGrothIntRing`. -/
def grothendieckTurnkeyCostDelta (s1 s2 : SynthesizedSchematic) :
    FieldLean.Core.UGrothPair Nat :=
  ⟨schemDynamicTurnkeyCostMicroUsd s1, schemDynamicTurnkeyCostMicroUsd s2⟩

private def evalCheapestPartFrom (best : OrderableCotsPart)
    (xs : List OrderableCotsPart) : OrderableCotsPart :=
  match findCheapestCatalogPart (best :: xs) (fun _ => true) with
  | some x => x
  | none   => best

private theorem findCheapestCatalogPart_eq_evalCheapest (cat : List OrderableCotsPart)
    (pred : OrderableCotsPart → Bool) :
    findCheapestCatalogPart cat pred =
      match cat.filter pred with
      | []      => none
      | p :: ps => some (evalCheapestPartFrom p ps) := by
  have filtTrue : ∀ (xs : List OrderableCotsPart), xs.filter (fun _ => true) = xs := by
    intro xs; induction xs with
    | nil => rfl
    | cons x xs ih => exact congrArg (List.cons x) ih
  unfold evalCheapestPartFrom findCheapestCatalogPart
  cases cat.filter pred with
  | nil => rfl
  | cons _ ps => dsimp only [List.filter]; rw [filtTrue ps]

private theorem evalCheapestPartFrom_cons (best q : OrderableCotsPart)
    (qs : List OrderableCotsPart) :
    evalCheapestPartFrom best (q :: qs) =
      if Nat.ble (partStandaloneTurnkeyMicroUsd q + 1) (partStandaloneTurnkeyMicroUsd best) then
        evalCheapestPartFrom q qs
      else
        evalCheapestPartFrom best qs := by
  have filtTrue : ∀ (xs : List OrderableCotsPart), xs.filter (fun _ => true) = xs := by
    intro xs; induction xs with
    | nil => rfl
    | cons x xs ih => exact congrArg (List.cons x) ih
  unfold evalCheapestPartFrom findCheapestCatalogPart partStandaloneTurnkeyMicroUsd
  dsimp only [List.filter]; rw [filtTrue qs]; rfl

private theorem evalCheapestPartFrom_mem (best : OrderableCotsPart)
    (xs : List OrderableCotsPart) : evalCheapestPartFrom best xs ∈ best :: xs := by
  induction xs generalizing best with
  | nil => exact List.Mem.head _
  | cons q qs ih =>
    rw [evalCheapestPartFrom_cons best q qs]
    cases Nat.ble (partStandaloneTurnkeyMicroUsd q + 1) (partStandaloneTurnkeyMicroUsd best) with
    | true => exact List.Mem.tail _ (ih q)
    | false => exact list_mem_insert_second (ih best)

private theorem evalCheapestPartFrom_le_best (best : OrderableCotsPart)
    (xs : List OrderableCotsPart) :
    partStandaloneTurnkeyMicroUsd (evalCheapestPartFrom best xs) ≤ partStandaloneTurnkeyMicroUsd best := by
  have ltOfBleSucc : ∀ {a b : Nat}, Nat.ble (a + 1) b = true → a < b := by
    intro a; induction a with
    | zero => intro b h; cases b with | zero => exact nomatch h | succ b0 => exact Nat.zero_lt_succ b0
    | succ _ ih => intro b h; cases b with | zero => exact nomatch h | succ _ => exact Nat.succ_lt_succ (ih h)
  induction xs generalizing best with
  | nil => exact Nat.le_refl _
  | cons q qs ih =>
    rw [evalCheapestPartFrom_cons best q qs]
    cases hBle : Nat.ble (partStandaloneTurnkeyMicroUsd q + 1) (partStandaloneTurnkeyMicroUsd best) with
    | true => exact Nat.le_trans (ih q) (Nat.le_of_lt (ltOfBleSucc hBle))
    | false => exact ih best

private theorem evalCheapestPartFrom_le_all (best : OrderableCotsPart)
    (xs : List OrderableCotsPart) :
    ∀ q, q ∈ best :: xs →
      partStandaloneTurnkeyMicroUsd (evalCheapestPartFrom best xs) ≤ partStandaloneTurnkeyMicroUsd q := by
  have ltOfBleSucc : ∀ {a b : Nat}, Nat.ble (a + 1) b = true → a < b := by
    intro a; induction a with
    | zero => intro b h; cases b with | zero => exact nomatch h | succ b0 => exact Nat.zero_lt_succ b0
    | succ _ ih => intro b h; cases b with | zero => exact nomatch h | succ _ => exact Nat.succ_lt_succ (ih h)
  have leOfBleSuccFalse : ∀ {a b : Nat}, Nat.ble (a + 1) b = false → b ≤ a := by
    intro a; induction a with
    | zero =>
      intro b h; cases b with
      | zero => exact Nat.le_refl 0
      | succ b0 => cases b0 <;> exact nomatch h
    | succ _ ih =>
      intro b h; cases b with
      | zero => exact Nat.zero_le _
      | succ _ => exact Nat.succ_le_succ (ih h)
  induction xs generalizing best with
  | nil =>
    intro q hq
    cases hq with
    | head => exact Nat.le_refl _
    | tail _ hnil => exact nomatch hnil
  | cons c cs ih =>
    intro q hq
    rw [evalCheapestPartFrom_cons best c cs]
    cases hBle : Nat.ble (partStandaloneTurnkeyMicroUsd c + 1) (partStandaloneTurnkeyMicroUsd best) with
    | true =>
      cases hq with
      | head => exact Nat.le_trans (evalCheapestPartFrom_le_best c cs) (Nat.le_of_lt (ltOfBleSucc hBle))
      | tail _ hmem => exact ih c q hmem
    | false =>
      have hBestLeC : partStandaloneTurnkeyMicroUsd best ≤ partStandaloneTurnkeyMicroUsd c :=
        leOfBleSuccFalse hBle
      cases hq with
      | head => exact evalCheapestPartFrom_le_best best cs
      | tail _ hmem =>
        cases hmem with
        | head => exact Nat.le_trans (evalCheapestPartFrom_le_best best cs) hBestLeC
        | tail _ hrest => exact ih best q (List.Mem.tail _ hrest)

private theorem selectMinDynamicCostSchem_sound_and_le_all
    (S : List SynthesizedSchematic) (opt : SynthesizedSchematic)
    (hSel : selectMinDynamicCostSchem S = some opt) :
    opt ∈ S ∧ ∀ cand, cand ∈ S →
      schemDynamicTurnkeyCostMicroUsd opt ≤ schemDynamicTurnkeyCostMicroUsd cand := by
  have auxMem : ∀ (best : SynthesizedSchematic) (cs : List SynthesizedSchematic),
      selectMinDynamicCostSchemAux best cs ∈ best :: cs := by
    intro best cs; induction cs generalizing best with
    | nil => exact List.Mem.head _
    | cons c rest ih =>
      unfold selectMinDynamicCostSchemAux
      cases Nat.decLt (schemDynamicTurnkeyCostMicroUsd c) (schemDynamicTurnkeyCostMicroUsd best) with
      | isTrue hlt => rw [if_pos hlt]; exact List.Mem.tail _ (ih c)
      | isFalse hge => rw [if_neg hge]; exact list_mem_insert_second (ih best)
  have auxLeBest : ∀ (best : SynthesizedSchematic) (cs : List SynthesizedSchematic),
      schemDynamicTurnkeyCostMicroUsd (selectMinDynamicCostSchemAux best cs) ≤
        schemDynamicTurnkeyCostMicroUsd best := by
    intro best cs; induction cs generalizing best with
    | nil => exact Nat.le_refl _
    | cons c rest ih =>
      unfold selectMinDynamicCostSchemAux
      cases Nat.decLt (schemDynamicTurnkeyCostMicroUsd c) (schemDynamicTurnkeyCostMicroUsd best) with
      | isTrue hlt => rw [if_pos hlt]; exact Nat.le_trans (ih c) (Nat.le_of_lt hlt)
      | isFalse hge => rw [if_neg hge]; exact ih best
  have auxLeAll : ∀ (best : SynthesizedSchematic) (cs : List SynthesizedSchematic)
      (x : SynthesizedSchematic), x ∈ best :: cs →
      schemDynamicTurnkeyCostMicroUsd (selectMinDynamicCostSchemAux best cs) ≤
        schemDynamicTurnkeyCostMicroUsd x := by
    intro best cs; induction cs generalizing best with
    | nil =>
      intro x hx; cases hx with
      | head => exact Nat.le_refl _
      | tail _ hnil => exact nomatch hnil
    | cons c rest ih =>
      intro x hx; unfold selectMinDynamicCostSchemAux
      cases Nat.decLt (schemDynamicTurnkeyCostMicroUsd c) (schemDynamicTurnkeyCostMicroUsd best) with
      | isTrue hlt =>
        rw [if_pos hlt]
        cases hx with
        | head => exact Nat.le_trans (auxLeBest c rest) (Nat.le_of_lt hlt)
        | tail _ hmem => exact ih c x hmem
      | isFalse hge =>
        rw [if_neg hge]
        have hBestLeC : schemDynamicTurnkeyCostMicroUsd best ≤ schemDynamicTurnkeyCostMicroUsd c :=
          match Nat.lt_or_ge (schemDynamicTurnkeyCostMicroUsd c) (schemDynamicTurnkeyCostMicroUsd best) with
          | .inl h => False.elim (hge h)
          | .inr h => h
        cases hx with
        | head => exact auxLeBest best rest
        | tail _ hmem =>
          cases hmem with
          | head => exact Nat.le_trans (auxLeBest best rest) hBestLeC
          | tail _ hrest => exact ih best x (List.Mem.tail _ hrest)
  cases S with
  | nil => exact nomatch hSel
  | cons first rest =>
    dsimp only [selectMinDynamicCostSchem] at hSel
    have hEq : selectMinDynamicCostSchemAux first rest = opt := Option.some.inj hSel
    rw [← hEq]; exact ⟨auxMem first rest, auxLeAll first rest⟩

/-- Contravariant (antitone) turnkey cost monotonicity under sub-catalog inclusion `∀ p ∈ cat1, p ∈ cat2`
    and candidate-pool inclusion `S1 ⊆ S2`. -/
theorem optimal_turnkey_cost_antitone_under_catalog_inclusion :
    (∀ {cat1 cat2 : List OrderableCotsPart}, (∀ p, p ∈ cat1 → p ∈ cat2) →
       ∀ (pred : OrderableCotsPart → Bool) {p1 : OrderableCotsPart},
         findCheapestCatalogPart cat1 pred = some p1 →
         ∃ p2, findCheapestCatalogPart cat2 pred = some p2 ∧
           p2 ∈ cat2 ∧ pred p2 = true ∧
           partStandaloneTurnkeyMicroUsd p2 ≤ partStandaloneTurnkeyMicroUsd p1) ∧
    (∀ {S1 S2 : List SynthesizedSchematic}, (∀ s, s ∈ S1 → s ∈ S2) →
       ∀ {opt1 : SynthesizedSchematic},
         selectMinDynamicCostSchem S1 = some opt1 →
         ∃ opt2, selectMinDynamicCostSchem S2 = some opt2 ∧
           opt2 ∈ S2 ∧
           schemDynamicTurnkeyCostMicroUsd opt2 ≤ schemDynamicTurnkeyCostMicroUsd opt1) ∧
    (∀ {cat1 cat2 : List OrderableCotsPart} (sys : SystemGraphSpec),
       (∀ p, p ∈ cat1 → p ∈ cat2) →
       ∀ {opt1 opt2 : SynthesizedSchematic},
         synthesizeComplexSystemWithCatalog cat1 sys = some opt1 →
         synthesizeComplexSystemWithCatalog cat2 sys = some opt2 →
         (∀ s, s ∈ enumerateSystemGraphWithCatalog cat1 sys →
           checkComplexSchemValidWithCatalogBool cat1 sys s = true →
           s ∈ enumerateSystemGraphWithCatalog cat2 sys) →
         schemDynamicTurnkeyCostMicroUsd opt2 ≤ schemDynamicTurnkeyCostMicroUsd opt1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro cat1 cat2 hSub pred p1 hFind1
    rw [findCheapestCatalogPart_eq_evalCheapest cat1 pred] at hFind1
    cases hf1 : cat1.filter pred with
    | nil => rw [hf1] at hFind1; exact nomatch hFind1
    | cons first1 rest1 =>
      rw [hf1] at hFind1
      have hEq1 : evalCheapestPartFrom first1 rest1 = p1 := Option.some.inj hFind1
      have hMemFilt1 : p1 ∈ cat1.filter pred := by
        rw [hf1, ← hEq1]; exact evalCheapestPartFrom_mem first1 rest1
      have ⟨hInCat1, hPred1⟩ := mem_filter_pred pred cat1 hMemFilt1
      have hMemFilt2 : p1 ∈ cat2.filter pred :=
        filter_mem_of_mem_pred pred cat2 (hSub p1 hInCat1) hPred1
      cases hf2 : cat2.filter pred with
      | nil => rw [hf2] at hMemFilt2; exact nomatch hMemFilt2
      | cons first2 rest2 =>
        let p2 := evalCheapestPartFrom first2 rest2
        have hFind2 : findCheapestCatalogPart cat2 pred = some p2 := by
          rw [findCheapestCatalogPart_eq_evalCheapest cat2 pred, hf2]
        have hP2InFilt2 : p2 ∈ cat2.filter pred := by
          rw [hf2]; exact evalCheapestPartFrom_mem first2 rest2
        have ⟨hP2InCat2, hP2Pred⟩ := mem_filter_pred pred cat2 hP2InFilt2
        rw [hf2] at hMemFilt2
        exact ⟨p2, hFind2, hP2InCat2, hP2Pred, evalCheapestPartFrom_le_all first2 rest2 p1 hMemFilt2⟩
  · intro S1 S2 hCandSub opt1 hSel1
    have ⟨hOpt1Mem1, _⟩ := selectMinDynamicCostSchem_sound_and_le_all S1 opt1 hSel1
    have hOpt1Mem2 : opt1 ∈ S2 := hCandSub opt1 hOpt1Mem1
    cases S2 with
    | nil => exact nomatch hOpt1Mem2
    | cons first2 rest2 =>
      let opt2 := selectMinDynamicCostSchemAux first2 rest2
      have hSel2 : selectMinDynamicCostSchem (first2 :: rest2) = some opt2 := rfl
      have ⟨hOpt2Mem2, hOpt2LeAll⟩ :=
        selectMinDynamicCostSchem_sound_and_le_all (first2 :: rest2) opt2 hSel2
      exact ⟨opt2, hSel2, hOpt2Mem2, hOpt2LeAll opt1 hOpt1Mem2⟩
  · intro cat1 cat2 sys hSub opt1 opt2 hSynth1 hSynth2 hCandSub
    have hOpt1Enum1 : opt1 ∈ enumerateSystemGraphWithCatalog cat1 sys := by
      unfold synthesizeComplexSystemWithCatalog at hSynth1
      cases hValidCat1 : validCatalogInputBool cat1 with
      | false => rw [hValidCat1] at hSynth1; exact nomatch hSynth1
      | true =>
        rw [hValidCat1, if_pos rfl] at hSynth1
        have ⟨hInFilt1, _⟩ :=
          selectMinDynamicCostSchem_sound_and_le_all
            ((enumerateSystemGraphWithCatalog cat1 sys).filter
              (checkComplexSchemValidWithCatalogBool cat1 sys))
            opt1 hSynth1
        exact (mem_filter_pred (checkComplexSchemValidWithCatalogBool cat1 sys)
          (enumerateSystemGraphWithCatalog cat1 sys) hInFilt1).1
    have ⟨_, hOpt1Valid1, _⟩ :=
      synthesizeComplexSystemWithCatalog_sound_and_cost_optimal cat1 sys opt1 hSynth1
    have hOpt1Enum2 : opt1 ∈ enumerateSystemGraphWithCatalog cat2 sys :=
      hCandSub opt1 hOpt1Enum1 hOpt1Valid1
    have hOpt1Valid2 : checkComplexSchemValidWithCatalogBool cat2 sys opt1 = true :=
      (feasibleSchematic_covariant_under_catalog_inclusion sys hSub).1 opt1 hOpt1Valid1
    have ⟨_, _, hOpt2Min⟩ :=
      synthesizeComplexSystemWithCatalog_sound_and_cost_optimal cat2 sys opt2 hSynth2
    exact hOpt2Min opt1 hOpt1Enum2 hOpt1Valid2

/-- Grothendieck fibration coherence and contravariant turnkey cost cocycle theorem for
    parametric COTS hardware synthesis. -/
theorem catalogDesignFiber_grothendieck_fibration_and_contravariant_cost_cocycle
    (sys : SystemGraphSpec) {cat1 cat2 : List OrderableCotsPart}
    (incl : CatalogInclusionHom cat1 cat2)
    {opt1 opt2 : SynthesizedSchematic}
    (hSynth1 : synthesizeComplexSystemWithCatalog cat1 sys = some opt1)
    (hSynth2 : synthesizeComplexSystemWithCatalog cat2 sys = some opt2)
    (hCandSub : ∀ s, s ∈ enumerateSystemGraphWithCatalog cat1 sys →
      checkComplexSchemValidWithCatalogBool cat1 sys s = true →
      s ∈ enumerateSystemGraphWithCatalog cat2 sys)
    (s3 : SynthesizedSchematic) :
    let F := catalogFeasibleFiberFunctor sys
    let hValid1 := (synthesizeComplexSystemWithCatalog_sound_and_cost_optimal cat1 sys opt1 hSynth1).2.1
    let X1 : CatalogDesignFiberObj sys := ⟨cat1, ⟨opt1, hValid1⟩⟩
    let Y1 := uGrothendieckOpcartesianObj F X1 incl
    let liftHom := uGrothendieckOpcartesianLift F X1 incl
    let opBase := FieldLean.Core.OppositeUCat CatalogInclusionUCat
    let opIncl : opBase.Hom cat2 cat1 := incl
    let unitHom := FieldLean.Core.uGrothUnitHom FieldLean.Core.uNatCancellativeSemiring
    let savingsMicroUsd :=
      schemDynamicTurnkeyCostMicroUsd opt1 - schemDynamicTurnkeyCostMicroUsd opt2
    ((catalogDesignFiberProjFunctor sys).map liftHom = opIncl ∧
     checkComplexSchemValidWithCatalogBool cat2 sys Y1.fiber.1 = true ∧
     FieldLean.Core.UGrothIntSetoid.equiv
       (grothendieckTurnkeyCostDelta X1.fiber.1 Y1.fiber.1)
       FieldLean.Core.UGrothIntRing.zero ∧
     ∀ (Z : CatalogDesignFiberObj sys) (k : (CatalogDesignFiberUCat sys).Hom X1 Z)
       (v : CatalogInclusionHom cat2 Z.base),
       (CatalogDesignFiberUCat sys).equiv
         ((CatalogDesignFiberUCat sys).comp liftHom
           (@uGrothendieckOpcartesianFactor _ CatalogInclusionUCat F X1 Z cat2 incl k v trivial)) k) ∧
    schemDynamicTurnkeyCostMicroUsd opt2 ≤ schemDynamicTurnkeyCostMicroUsd opt1 ∧
    FieldLean.Core.UGrothIntSetoid.equiv
      (grothendieckTurnkeyCostDelta opt1 opt2)
      (FieldLean.Core.UGrothIntRing.sub
        (unitHom.map.toFun (schemDynamicTurnkeyCostMicroUsd opt1))
        (unitHom.map.toFun (schemDynamicTurnkeyCostMicroUsd opt2))) ∧
    FieldLean.Core.UGrothIntSetoid.equiv
      (FieldLean.Core.UGrothIntRing.add
        (grothendieckTurnkeyCostDelta opt1 opt2)
        (grothendieckTurnkeyCostDelta opt2 s3))
      (grothendieckTurnkeyCostDelta opt1 s3) ∧
    FieldLean.Core.UGrothIntSetoid.equiv
      (grothendieckTurnkeyCostDelta opt1 opt2)
      (unitHom.map.toFun savingsMicroUsd) ∧
    FieldLean.Core.uGrothInt_iso_discreteInt.fwd.toFun
      (grothendieckTurnkeyCostDelta opt1 opt2) = Int.ofNat savingsMicroUsd := by
  intro F hValid1 X1 Y1 liftHom opBase opIncl unitHom savingsMicroUsd
  have subAddCancelOfLe : ∀ {a b : Nat}, b ≤ a → (a - b) + b = a := by
    intro a b; induction b generalizing a with
    | zero => intro _; rfl
    | succ b0 ih =>
      intro h; cases a with
      | zero => exact nomatch h
      | succ a0 =>
        rw [FieldLean.Core.uNat_succ_sub_succ a0 b0]
        show (a0 - b0) + b0 + 1 = a0 + 1
        exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ h))
  have hCostLe : schemDynamicTurnkeyCostMicroUsd opt2 ≤ schemDynamicTurnkeyCostMicroUsd opt1 :=
    optimal_turnkey_cost_antitone_under_catalog_inclusion.2.2
      sys incl.subcatalog hSynth1 hSynth2 hCandSub
  have hZeroDrift :
      FieldLean.Core.UGrothIntSetoid.equiv
        (grothendieckTurnkeyCostDelta X1.fiber.1 Y1.fiber.1)
        FieldLean.Core.UGrothIntRing.zero := by
    change schemDynamicTurnkeyCostMicroUsd opt1 + 0 = 0 + schemDynamicTurnkeyCostMicroUsd opt1
    exact (FieldLean.Core.uNat_zero_add (schemDynamicTurnkeyCostMicroUsd opt1)).symm
  have hSubRep :
      FieldLean.Core.UGrothIntSetoid.equiv
        (grothendieckTurnkeyCostDelta opt1 opt2)
        (FieldLean.Core.UGrothIntRing.sub
          (unitHom.map.toFun (schemDynamicTurnkeyCostMicroUsd opt1))
          (unitHom.map.toFun (schemDynamicTurnkeyCostMicroUsd opt2))) := by
    change schemDynamicTurnkeyCostMicroUsd opt1 + (0 + schemDynamicTurnkeyCostMicroUsd opt2) =
           (schemDynamicTurnkeyCostMicroUsd opt1 + 0) + schemDynamicTurnkeyCostMicroUsd opt2
    rw [FieldLean.Core.uNat_zero_add (schemDynamicTurnkeyCostMicroUsd opt2)]
    rfl
  have hCocycle :
      FieldLean.Core.UGrothIntSetoid.equiv
        (FieldLean.Core.UGrothIntRing.add
          (grothendieckTurnkeyCostDelta opt1 opt2)
          (grothendieckTurnkeyCostDelta opt2 s3))
        (grothendieckTurnkeyCostDelta opt1 s3) := by
    change (schemDynamicTurnkeyCostMicroUsd opt1 + schemDynamicTurnkeyCostMicroUsd opt2) +
             schemDynamicTurnkeyCostMicroUsd s3 =
           schemDynamicTurnkeyCostMicroUsd opt1 +
             (schemDynamicTurnkeyCostMicroUsd opt2 + schemDynamicTurnkeyCostMicroUsd s3)
    exact FieldLean.Core.uNatSemiring.add_assoc
      (schemDynamicTurnkeyCostMicroUsd opt1)
      (schemDynamicTurnkeyCostMicroUsd opt2)
      (schemDynamicTurnkeyCostMicroUsd s3)
  have hPosCone :
      FieldLean.Core.UGrothIntSetoid.equiv
        (grothendieckTurnkeyCostDelta opt1 opt2)
        (unitHom.map.toFun savingsMicroUsd) := by
    change schemDynamicTurnkeyCostMicroUsd opt1 + 0 =
           savingsMicroUsd + schemDynamicTurnkeyCostMicroUsd opt2
    exact (subAddCancelOfLe hCostLe).symm
  have hIntIso :
      FieldLean.Core.uGrothInt_iso_discreteInt.fwd.toFun
        (grothendieckTurnkeyCostDelta opt1 opt2) = Int.ofNat savingsMicroUsd := by
    have hCongr :
        FieldLean.Core.uGrothInt_iso_discreteInt.fwd.toFun (grothendieckTurnkeyCostDelta opt1 opt2) =
        FieldLean.Core.uGrothInt_iso_discreteInt.fwd.toFun (unitHom.map.toFun savingsMicroUsd) :=
      FieldLean.Core.uGrothInt_iso_discreteInt.fwd.congr hPosCone
    exact hCongr.trans (FieldLean.Core.uInt_subNatNat_zero_right savingsMicroUsd)
  exact ⟨⟨rfl, Y1.fiber.2, hZeroDrift, fun _ _ _ => trivial⟩,
         hCostLe, hSubRep, hCocycle, hPosCone, hIntIso⟩

end CatalogGrothendieckFibration

end TurnkeyPcba

end AxiomaticCircuits
