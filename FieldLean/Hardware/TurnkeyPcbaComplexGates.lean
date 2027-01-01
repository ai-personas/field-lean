import FieldLean.Hardware.TurnkeyPcbaFoundryCodecs
import FieldLean.Hardware.TurnkeyPcbaQuotientLvs

set_option autoImplicit false

/-!
# Turnkey PCBA Multi-Stage Complex Systems, Dynamic Input-Catalog Cost Synthesis & Industry-Above-and-Beyond Signoff

Zero-axiom (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`, `0 simp`, `0 funext`)
extension of the Turnkey PCBA Hardware Synthesis & Foundry Compiler to multi-rail, multi-stage,
multi-channel industrial systems parameterized over user-supplied component & cost catalogs:

1. **Multi-Stage Lax Monoidal Feeder Telescoping & Signoff Cone E-Category (`Part 1`)**:
   - `multiStageTree_feeder_telescoping_defect_and_core_trop_hom` (`Theorem TKP-X1`): $N$-stage
     SMT feeder telescoping, subadditivity, strict shared-SKU savings, and `uNatTropValueMonoid` absorption.
   - `IndustrySignoffConeECat` & `industrySignoffCone_core_ufunctor_and_opposite_coherence` (`Theorem TKP-X2`):
     Post-layout IR-drop (µV) + SMEMA fiducial E-category lifted to `FieldLean.Core.UCategory` / `OppositeUCat`.
2. **Industry-Above-and-Beyond 7-Gate Manufacturing & Power-Integrity Signoff (`Part 2`)**:
   - `1.000 mm` copper edge keepout, `≥ 0.500 mm` drill-to-drill FR-4 web, `3×` asymmetric `2.0 × 2.0 mm`
     SMEMA optical fiducials, Manhattan `≥ 0.250 mm` acid-trap-free traces, and post-layout IR drop
     `≤ max(45 mV, 1.5% V_rail)` combined with IPC DRC + Tag-Blind 3D LVS (`Theorem TKP-X3`).
3. **Dynamic Input-Catalog & Input-Cost Multi-Stage System Graph Compiler (`Part 3`)**:
   - Accepts `(catalog : List OrderableCotsPart)` (components + unit prices + SMT feeder fees) as an
     explicit input parameter, dynamically discovering parts by `CotsPartCategory` and compiling
     `SystemGraphSpec` trees into globally cost-optimal 13-file foundry + SPICE bundles (`Theorem TKP-X4`).
4. **Kernel-Verified Multi-Stage Industrial Systems & Input Cost-Adaptation Witnesses (`Part 4`)**:
   - Certifies all 7 base boards (`Theorem TKP-X5`), 41-component Dual-Rail Mixed-Signal DAQ + PWM
     (retaining full Buck `C_OUT1`+`C_OUT2` ripple bank and `AMS1117` `0.47 Ω` ESR damping) and
     39-component Two-Stage Cascaded Twin-T Notch $\to$ Sallen-Key AFE (`Theorem TKP-X6`), plus
     31-component Dual-Channel PWM with Extended feeder savings & dynamic cost adaptation (`Theorem TKP-X7`).
-/

namespace AxiomaticCircuits

namespace TurnkeyPcba

/-! ## Part 1: Multi-Stage Lax Monoidal Feeder Telescoping & Industry-Signoff Cone E-Category -/

/-- Fold an $N$-stage list of `TurnkeyCostVal` BOM valuations via `TurnkeyCostVal.combine`. -/
def foldTurnkeyCost : List TurnkeyCostVal → TurnkeyCostVal
  | [] => TurnkeyCostVal.zero
  | c :: cs => TurnkeyCostVal.combine c (foldTurnkeyCost cs)

/-- Sum of standalone turnkey PCBA assembly costs across a list of circuit stages. -/
def sumStandaloneTurnkeyMicroUsd (fees : List Nat) : List TurnkeyCostVal → Nat
  | [] => 0
  | c :: cs => turnkeyTotalMicroUsd fees c + sumStandaloneTurnkeyMicroUsd fees cs

/-- Cumulative shared Extended-SKU SMT feeder setup savings telescoped across an $N$-stage tree. -/
def cumulativeSharedFeederSavings (fees : List Nat) : List TurnkeyCostVal → Nat
  | [] => 0
  | c :: cs =>
    skuFeederFee fees (skuMaskInter c.activeSkus (foldTurnkeyCost cs).activeSkus) +
      cumulativeSharedFeederSavings fees cs

private theorem uNatMin_left_add_right :
    ∀ (a d : Nat), FieldLean.Core.uNatMin a (a + d) = a
  | 0, _ => rfl
  | a + 1, d => by rw [Nat.succ_add]; exact congrArg Nat.succ (uNatMin_left_add_right a d)

/-- **Theorem TKP-X1 (`multiStageTree_feeder_telescoping_defect_and_core_trop_hom`)**:
    For every SMT feeder fee table `fees : List Nat` and $N$-stage list `stages : List TurnkeyCostVal`:
    1. Exact $N$-stage telescoping law:
       `turnkeyTotalMicroUsd fees (foldTurnkeyCost stages) + cumulativeSharedFeederSavings fees stages = sumStandaloneTurnkeyMicroUsd fees stages`,
    2. Subadditivity: `turnkeyTotalMicroUsd fees (foldTurnkeyCost stages) ≤ sumStandaloneTurnkeyMicroUsd fees stages`,
    3. Strict multi-stage cost reduction whenever `0 < cumulativeSharedFeederSavings fees stages`,
    4. Tropical `FieldLean.Core.uNatTropValueMonoid` absorption (`0` axioms). -/
theorem multiStageTree_feeder_telescoping_defect_and_core_trop_hom
    (fees : List Nat) (stages : List TurnkeyCostVal) :
    (turnkeyTotalMicroUsd fees (foldTurnkeyCost stages) +
      cumulativeSharedFeederSavings fees stages =
        sumStandaloneTurnkeyMicroUsd fees stages) ∧
    (turnkeyTotalMicroUsd fees (foldTurnkeyCost stages) ≤
      sumStandaloneTurnkeyMicroUsd fees stages) ∧
    (0 < cumulativeSharedFeederSavings fees stages →
      turnkeyTotalMicroUsd fees (foldTurnkeyCost stages) <
        sumStandaloneTurnkeyMicroUsd fees stages) ∧
    (FieldLean.Core.uTropAdd FieldLean.Core.uNatTropValueMonoid
      (turnkeyTropicalValuation fees (foldTurnkeyCost stages))
      (.fin (sumStandaloneTurnkeyMicroUsd fees stages)) =
        turnkeyTropicalValuation fees (foldTurnkeyCost stages)) := by
  have hTel :
      turnkeyTotalMicroUsd fees (foldTurnkeyCost stages) +
        cumulativeSharedFeederSavings fees stages =
          sumStandaloneTurnkeyMicroUsd fees stages := by
    induction stages with
    | nil => cases fees <;> rfl
    | cons c cs ih =>
      let cRest := foldTurnkeyCost cs
      let sh := skuFeederFee fees (skuMaskInter c.activeSkus cRest.activeSkus)
      let savRest := cumulativeSharedFeederSavings fees cs
      have hTwo := (turnkeyCost_lax_monoidal_defect_and_strict_feeder_consolidation fees c cRest).1
      change turnkeyTotalMicroUsd fees (TurnkeyCostVal.combine c cRest) + (sh + savRest) =
        turnkeyTotalMicroUsd fees c + sumStandaloneTurnkeyMicroUsd fees cs
      rw [← Nat.add_assoc (turnkeyTotalMicroUsd fees (TurnkeyCostVal.combine c cRest)) sh savRest,
          hTwo, Nat.add_assoc (turnkeyTotalMicroUsd fees c) (turnkeyTotalMicroUsd fees cRest) savRest, ih]
  have hSub :
      turnkeyTotalMicroUsd fees (foldTurnkeyCost stages) ≤ sumStandaloneTurnkeyMicroUsd fees stages := by
    rw [← hTel]
    exact _root_.FieldLean.Core.uNat_le_add_right_param
      (turnkeyTotalMicroUsd fees (foldTurnkeyCost stages)) (cumulativeSharedFeederSavings fees stages)
  have hStrict :
      0 < cumulativeSharedFeederSavings fees stages →
        turnkeyTotalMicroUsd fees (foldTurnkeyCost stages) < sumStandaloneTurnkeyMicroUsd fees stages := by
    intro hPos; rw [← hTel]
    cases hSav : cumulativeSharedFeederSavings fees stages with
    | zero => rw [hSav] at hPos; exact nomatch hPos
    | succ d =>
      rw [Nat.add_succ]
      exact Nat.succ_le_succ (_root_.FieldLean.Core.uNat_le_add_right_param _ d)
  have hTrop :
      FieldLean.Core.uTropAdd FieldLean.Core.uNatTropValueMonoid
        (turnkeyTropicalValuation fees (foldTurnkeyCost stages))
        (.fin (sumStandaloneTurnkeyMicroUsd fees stages)) =
          turnkeyTropicalValuation fees (foldTurnkeyCost stages) := by
    unfold turnkeyTropicalValuation FieldLean.Core.uTropAdd FieldLean.Core.uNatTropValueMonoid
    dsimp only; rw [← hTel]
    exact congrArg FieldLean.Core.UTrop.fin (uNatMin_left_add_right _ _)
  exact ⟨hTel, hSub, hStrict, hTrop⟩

/-- Morphism in `IndustrySignoffConeECat`: physical board tile enriched with post-layout copper
    IR-drop budget witness (`peakIrDropUv`) and SMEMA optical alignment fiducial count (`fiducialCount`). -/
structure IndustrySignoffHom (A B : PcbaPortSig) where
  widthUm         : Nat
  copperPrimCount : Nat
  seriesTraceMohm : Nat
  peakIrDropUv    : Nat
  fiducialCount   : Nat
  cost            : TurnkeyCostVal

/-- Boundary nominal port voltage span `(A.nominalVoltageMv + B.nominalVoltageMv)` touching `A, B : PcbaPortSig`. -/
def IndustrySignoffHom.portVoltageSumMv {A B : PcbaPortSig} (_ : IndustrySignoffHom A B) : Nat :=
  A.nominalVoltageMv + B.nominalVoltageMv

/-- Setoid-enriched E-Category of industry-signoff-certified physical PCBA stages (`0` axioms). -/
def IndustrySignoffConeECat : smc_ECategory PcbaPortSig where
  Hom := IndustrySignoffHom
  equiv := fun f g =>
    f.widthUm = g.widthUm ∧ f.copperPrimCount = g.copperPrimCount ∧
    f.seriesTraceMohm = g.seriesTraceMohm ∧ f.peakIrDropUv = g.peakIrDropUv ∧
    f.fiducialCount = g.fiducialCount ∧ f.cost.unitMicroUsd = g.cost.unitMicroUsd ∧
    skuMaskEquiv f.cost.activeSkus g.cost.activeSkus
  id := fun _ =>
    { widthUm := 0, copperPrimCount := 0, seriesTraceMohm := 0
      peakIrDropUv := 0, fiducialCount := 0, cost := TurnkeyCostVal.zero }
  comp := fun f g =>
    { widthUm := f.widthUm + g.widthUm, copperPrimCount := f.copperPrimCount + g.copperPrimCount
      seriesTraceMohm := f.seriesTraceMohm + g.seriesTraceMohm
      peakIrDropUv := f.peakIrDropUv + g.peakIrDropUv, fiducialCount := f.fiducialCount + g.fiducialCount
      cost := TurnkeyCostVal.combine f.cost g.cost }
  equiv_refl := fun f => ⟨rfl, rfl, rfl, rfl, rfl, rfl, skuMaskEquiv_refl f.cost.activeSkus⟩
  equiv_symm := fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ =>
    ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, skuMaskEquiv_symm h7⟩
  equiv_trans := fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ⟨k1, k2, k3, k4, k5, k6, k7⟩ =>
    ⟨h1.trans k1, h2.trans k2, h3.trans k3, h4.trans k4, h5.trans k5, h6.trans k6, skuMaskEquiv_trans h7 k7⟩
  comp_congr := fun {_ _ _} {_ _ _ _} ⟨hw1, hc1, hr1, hi1, hf1, hu1, hm1⟩ ⟨hw2, hc2, hr2, hi2, hf2, hu2, hm2⟩ => by
    dsimp only [TurnkeyCostVal.combine]
    rw [hw1, hw2, hc1, hc2, hr1, hr2, hi1, hi2, hf1, hf2, hu1, hu2]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, skuMaskUnion_congr hm1 hm2⟩
  id_comp := fun f => by
    dsimp only [TurnkeyCostVal.combine, TurnkeyCostVal.zero]
    exact ⟨Nat.zero_add f.widthUm, Nat.zero_add f.copperPrimCount, Nat.zero_add f.seriesTraceMohm,
           Nat.zero_add f.peakIrDropUv, Nat.zero_add f.fiducialCount, Nat.zero_add f.cost.unitMicroUsd,
           skuMaskEquiv_refl f.cost.activeSkus⟩
  comp_id := fun f => by
    dsimp only [TurnkeyCostVal.combine, TurnkeyCostVal.zero]
    refine ⟨Nat.add_zero f.widthUm, Nat.add_zero f.copperPrimCount, Nat.add_zero f.seriesTraceMohm,
            Nat.add_zero f.peakIrDropUv, Nat.add_zero f.fiducialCount, Nat.add_zero f.cost.unitMicroUsd, ?_⟩
    rw [skuMaskUnion_right_nil f.cost.activeSkus]; exact skuMaskEquiv_refl _
  assoc := fun f g h => by
    dsimp only [TurnkeyCostVal.combine]
    exact ⟨Nat.add_assoc f.widthUm g.widthUm h.widthUm,
           Nat.add_assoc f.copperPrimCount g.copperPrimCount h.copperPrimCount,
           Nat.add_assoc f.seriesTraceMohm g.seriesTraceMohm h.seriesTraceMohm,
           Nat.add_assoc f.peakIrDropUv g.peakIrDropUv h.peakIrDropUv,
           Nat.add_assoc f.fiducialCount g.fiducialCount h.fiducialCount,
           Nat.add_assoc f.cost.unitMicroUsd g.cost.unitMicroUsd h.cost.unitMicroUsd,
           skuMaskUnion_assoc_equiv f.cost.activeSkus g.cost.activeSkus h.cost.activeSkus⟩

/-- Forgetful E-Functor `IndustrySignoffConeECat ⥤ PcbaPhysicalFabECat` (`0` axioms). -/
def forgetSignoffToPhysicalEFunctor :
    smc_EFunctor IndustrySignoffConeECat PcbaPhysicalFabECat where
  obj := fun P => P
  map := fun f =>
    { widthUm := f.widthUm, copperPrimCount := f.copperPrimCount
      seriesTraceMohm := f.seriesTraceMohm, cost := f.cost }
  map_congr := fun ⟨hw, hc, hr, _, _, hu, hm⟩ => ⟨hw, hc, hr, hu, hm⟩
  map_id := fun _ => ⟨rfl, rfl, rfl, rfl, skuMaskEquiv_refl []⟩
  map_comp := fun _ _ => ⟨rfl, rfl, rfl, rfl, skuMaskEquiv_refl _⟩

/-- **Theorem TKP-X2 (`industrySignoffCone_core_ufunctor_and_opposite_coherence`)**:
    `IndustrySignoffConeECat` and `forgetSignoffToPhysicalEFunctor` lift via `smcToCoreUCat` and
    `smcToCoreUFunctor` into `FieldLean.Core.UCategory` / `UFunctor`, preserving composition into
    `PcbaPhysicalFabECat` and contravariant reversal in `FieldLean.Core.OppositeUCat` (`0` axioms). -/
theorem industrySignoffCone_core_ufunctor_and_opposite_coherence
    {P Q R : PcbaPortSig} (f : IndustrySignoffHom P Q) (g : IndustrySignoffHom Q R) :
    let coreCone := smcToCoreUCat IndustrySignoffConeECat
    let coreFab := smcToCoreUCat PcbaPhysicalFabECat
    let coreForget := smcToCoreUFunctor forgetSignoffToPhysicalEFunctor
    let opCone := FieldLean.Core.OppositeUCat coreCone
    coreFab.equiv (coreForget.map (coreCone.comp f g)) (coreFab.comp (coreForget.map f) (coreForget.map g)) ∧
    opCone.equiv (opCone.comp g f) (coreCone.comp f g) ∧
    (coreCone.comp f g).portVoltageSumMv = P.nominalVoltageMv + R.nominalVoltageMv := by
  intro coreCone coreFab coreForget opCone
  exact ⟨coreForget.map_comp f g, coreCone.equiv_refl (coreCone.comp f g), rfl⟩

/-! ## Part 2: Industry-Above-and-Beyond 7-Gate IPC / JLCPCB / SMEMA / PI Signoff -/

private def strictNatK {β : Type} (n : Nat) (k : Nat → β) : β :=
  match n with | 0 => k 0 | m + 1 => k (m + 1)
private theorem strictNatK_eq {β : Type} (n : Nat) (k : Nat → β) : strictNatK n k = k n := by
  cases n <;> rfl

private def strictBoolK {β : Type} (b : Bool) (k : Bool → β) : β :=
  match b with | false => k false | true => k true
private theorem strictBoolK_eq {β : Type} (b : Bool) (k : Bool → β) : strictBoolK b k = k b := by
  cases b <;> rfl

private def strictIntK {β : Type} (x : Int) (k : Int → β) : β :=
  match x with
  | .ofNat 0 => k (.ofNat 0) | .ofNat (n + 1) => k (.ofNat (n + 1))
  | .negSucc 0 => k (.negSucc 0) | .negSucc (n + 1) => k (.negSucc (n + 1))
private theorem strictIntK_eq {β : Type} (x : Int) (k : Int → β) : strictIntK x k = k x := by
  cases x with | ofNat m => cases m <;> rfl | negSucc m => cases m <;> rfl

/-- Force all 4 coordinate fields of a `Box2DUm` to weak-head normal form before passing to `k`. -/
def strictBoxK {β : Type} (b : Box2DUm) (k : Box2DUm → β) : β :=
  match b with
  | .mk rx1 ry1 rx2 ry2 =>
    strictIntK rx1 fun x1 => strictIntK ry1 fun y1 =>
    strictIntK rx2 fun x2 => strictIntK ry2 fun y2 =>
      k { x1 := x1, y1 := y1, x2 := x2, y2 := y2 }

/-- Exact continuation identity for `strictBoxK` (`0` axioms). -/
theorem strictBoxK_eq {β : Type} (b : Box2DUm) (k : Box2DUm → β) : strictBoxK b k = k b := by
  cases b; unfold strictBoxK; dsimp only; rw [strictIntK_eq, strictIntK_eq, strictIntK_eq, strictIntK_eq]

private def strictLineSegK {β : Type} (s : LineSeg2DUm) (k : LineSeg2DUm → β) : β :=
  match s with
  | .mk rx1 ry1 rx2 ry2 rw =>
    strictIntK rx1 fun x1 => strictIntK ry1 fun y1 =>
    strictIntK rx2 fun x2 => strictIntK ry2 fun y2 =>
    strictNatK rw fun w => k { x1 := x1, y1 := y1, x2 := x2, y2 := y2, widthUm := w }
private theorem strictLineSegK_eq {β : Type} (s : LineSeg2DUm) (k : LineSeg2DUm → β) :
    strictLineSegK s k = k s := by
  cases s; unfold strictLineSegK; dsimp only
  rw [strictIntK_eq, strictIntK_eq, strictIntK_eq, strictIntK_eq, strictNatK_eq]

private def strictLayerKindK {β : Type} (lk : PadLayerKind) (k : PadLayerKind → β) : β :=
  match lk with | .topSmd => k .topSmd | .botSmd => k .botSmd | .thtPlated => k .thtPlated | .npthMech => k .npthMech
private theorem strictLayerKindK_eq {β : Type} (lk : PadLayerKind) (k : PadLayerKind → β) :
    strictLayerKindK lk k = k lk := by cases lk <;> rfl

private def strictCuLayerK {β : Type} (ly : CuLayer) (k : CuLayer → β) : β :=
  match ly with | .topCu => k .topCu | .botCu => k .botCu
private theorem strictCuLayerK_eq {β : Type} (ly : CuLayer) (k : CuLayer → β) :
    strictCuLayerK ly k = k ly := by cases ly <;> rfl

private def strictWorldPadK {β : Type} (p : PlacedWorldPad) (k : PlacedWorldPad → β) : β :=
  match p with
  | .mk rcIdx rd rpNum rnid rcx rcy rpw rph rdr rlk =>
    strictNatK rcIdx fun cIdx => strictNatK rpNum fun pNum => strictNatK rnid fun nid =>
    strictIntK rcx fun cx => strictIntK rcy fun cy =>
    strictNatK rpw fun pw => strictNatK rph fun ph => strictNatK rdr fun dr =>
    strictLayerKindK rlk fun lk =>
      k { compIdx := cIdx, refDes := rd, pinNumber := pNum, netId := nid
          cxUm := cx, cyUm := cy, padWUm := pw, padHUm := ph, drillUm := dr, layerKind := lk }
private theorem strictWorldPadK_eq {β : Type} (p : PlacedWorldPad) (k : PlacedWorldPad → β) :
    strictWorldPadK p k = k p := by
  cases p; unfold strictWorldPadK; dsimp only
  rw [strictNatK_eq, strictNatK_eq, strictNatK_eq, strictIntK_eq, strictIntK_eq,
      strictNatK_eq, strictNatK_eq, strictNatK_eq, strictLayerKindK_eq]

private def strictTraceSegK {β : Type} (t : RoutedTraceSeg) (k : RoutedTraceSeg → β) : β :=
  match t with
  | .mk rnid rly rx1 ry1 rx2 ry2 rw =>
    strictNatK rnid fun nid => strictCuLayerK rly fun ly =>
    strictIntK rx1 fun x1 => strictIntK ry1 fun y1 =>
    strictIntK rx2 fun x2 => strictIntK ry2 fun y2 =>
    strictNatK rw fun w =>
      k { netId := nid, layer := ly, x1Um := x1, y1Um := y1, x2Um := x2, y2Um := y2, widthUm := w }
private theorem strictTraceSegK_eq {β : Type} (t : RoutedTraceSeg) (k : RoutedTraceSeg → β) :
    strictTraceSegK t k = k t := by
  cases t; unfold strictTraceSegK; dsimp only
  rw [strictNatK_eq, strictCuLayerK_eq, strictIntK_eq, strictIntK_eq, strictIntK_eq, strictIntK_eq, strictNatK_eq]

private def strictViaK {β : Type} (v : PlatedVia) (k : PlatedVia → β) : β :=
  match v with
  | .mk rnid rcx rcy rpd rdr =>
    strictNatK rnid fun nid => strictIntK rcx fun cx => strictIntK rcy fun cy =>
    strictNatK rpd fun pd => strictNatK rdr fun dr =>
      k { netId := nid, cxUm := cx, cyUm := cy, padDiaUm := pd, drillUm := dr }
private theorem strictViaK_eq {β : Type} (v : PlatedVia) (k : PlatedVia → β) :
    strictViaK v k = k v := by
  cases v; unfold strictViaK; dsimp only; rw [strictNatK_eq, strictIntK_eq, strictIntK_eq, strictNatK_eq, strictNatK_eq]

private def strictDrillK {β : Type} (d : ExcellonDrillHit) (k : ExcellonDrillHit → β) : β :=
  match d with
  | .mk rcx rcy rdr rpl =>
    strictIntK rcx fun cx => strictIntK rcy fun cy =>
    strictNatK rdr fun dr => strictBoolK rpl fun pl =>
      k { cxUm := cx, cyUm := cy, drillUm := dr, isPlated := pl }
private theorem strictDrillK_eq {β : Type} (d : ExcellonDrillHit) (k : ExcellonDrillHit → β) :
    strictDrillK d k = k d := by
  cases d; unfold strictDrillK; dsimp only; rw [strictIntK_eq, strictIntK_eq, strictNatK_eq, strictBoolK_eq]

private def strictListRevOpt {α : Type} (fElem : α → (α → Option α) → Option α) :
    List α → List α → Option (List α)
  | [], acc => some acc
  | x :: xs, acc =>
    match fElem x Option.some with
    | none => none
    | some vx => strictListRevOpt fElem xs (vx :: acc)

private theorem strictListRevOpt_eq {α : Type} (fElem : α → (α → Option α) → Option α)
    (hf : ∀ (x : α), fElem x Option.some = some x) :
    ∀ (xs acc : List α), strictListRevOpt fElem xs acc = some (List.reverseAux xs acc)
  | [], _ => rfl
  | x :: xs, acc => by
    unfold strictListRevOpt
    rw [hf x]
    exact strictListRevOpt_eq fElem hf xs (x :: acc)

private theorem reverseAux_reverseAux_nil {α : Type} :
    ∀ (xs acc : List α), List.reverseAux (List.reverseAux xs acc) [] = List.reverseAux acc xs
  | [], _ => rfl
  | x :: xs, acc => reverseAux_reverseAux_nil xs (x :: acc)

/-- Force every element of `xs : List α` via `fElem` in CPS before invoking `k`. -/
def strictListK {α β : Type} (fElem : {γ : Type} → α → (α → γ) → γ) (xs : List α) (k : List α → β) : β :=
  match strictListRevOpt (fun x kx => fElem x kx) xs [] with
  | none => k xs
  | some rev =>
    match strictListRevOpt (fun y ky => ky y) rev [] with
    | none => k xs
    | some fxs => k fxs

/-- Exact continuation identity for `strictListK` (`0` axioms). -/
theorem strictListK_eq {α β : Type} (fElem : {γ : Type} → α → (α → γ) → γ)
    (hf : ∀ {γ : Type} (x : α) (k : α → γ), fElem x k = k x) (xs : List α) (k : List α → β) :
    strictListK fElem xs k = k xs := by
  unfold strictListK
  rw [strictListRevOpt_eq (fun x kx => fElem x kx) (fun x => hf x Option.some) xs []]
  dsimp only
  rw [strictListRevOpt_eq (fun y ky => ky y) (fun _ => rfl) (List.reverseAux xs []) []]
  dsimp only
  rw [reverseAux_reverseAux_nil xs []]
  rfl

/-- Force every `Box2DUm` in `xs` to weak-head normal form before invoking `k`. -/
def strictBoxListK {β : Type} (xs : List Box2DUm) (k : List Box2DUm → β) : β :=
  strictListK strictBoxK xs k

/-- Exact continuation identity for `strictBoxListK` (`0` axioms). -/
theorem strictBoxListK_eq {β : Type} (xs : List Box2DUm) (k : List Box2DUm → β) :
    strictBoxListK xs k = k xs :=
  strictListK_eq strictBoxK strictBoxK_eq xs k
private def strictRot90K {β : Type} (r : Rot90) (k : Rot90 → β) : β :=
  match r with | .r0 => k .r0 | .r90 => k .r90 | .r180 => k .r180 | .r270 => k .r270
private theorem strictRot90K_eq {β : Type} (r : Rot90) (k : Rot90 → β) : strictRot90K r k = k r := by
  cases r <;> rfl
private def strictNatPairK {β : Type} (p : Nat × Nat) (k : (Nat × Nat) → β) : β :=
  match p with | (ra, rb) => strictNatK ra fun a => strictNatK rb fun b => k (a, b)
private theorem strictNatPairK_eq {β : Type} (p : Nat × Nat) (k : (Nat × Nat) → β) :
    strictNatPairK p k = k p := by
  cases p; unfold strictNatPairK; dsimp only; rw [strictNatK_eq, strictNatK_eq]
private def strictFpPadK {β : Type} (p : FootprintPad) (k : FootprintPad → β) : β :=
  match p with
  | .mk rpn nm rdx rdy rpw rph rdr rlk =>
    strictNatK rpn fun pn => strictIntK rdx fun dx => strictIntK rdy fun dy =>
    strictNatK rpw fun pw => strictNatK rph fun ph => strictNatK rdr fun dr => strictLayerKindK rlk fun lk =>
      k { pinNumber := pn, pinName := nm, dxUm := dx, dyUm := dy, padWUm := pw, padHUm := ph, drillUm := dr, layerKind := lk }
private theorem strictFpPadK_eq {β : Type} (p : FootprintPad) (k : FootprintPad → β) : strictFpPadK p k = k p := by
  cases p; unfold strictFpPadK; dsimp only
  rw [strictNatK_eq, strictIntK_eq, strictIntK_eq, strictNatK_eq, strictNatK_eq, strictNatK_eq, strictLayerKindK_eq]
private def strictFootprintK {β : Type} (fp : PcbaFootprint) (k : PcbaFootprint → β) : β :=
  match fp with
  | .mk nm rsmd rrot rcw rch rp1x rp1y rpads rsilks =>
    strictBoolK rsmd fun smd => strictNatK rcw fun cw => strictNatK rch fun ch =>
    strictListK strictFpPadK rpads fun pads => strictListK strictLineSegK rsilks fun silks =>
      k { footprintName := nm, isSmdAssembly := smd, jlcpcbRotOffsetDeg := rrot, courtyardHalfWUm := cw
          courtyardHalfHUm := ch, pin1DotDxUm := rp1x, pin1DotDyUm := rp1y, pads := pads, silkSegments := silks }
private theorem strictFootprintK_eq {β : Type} (fp : PcbaFootprint) (k : PcbaFootprint → β) :
    strictFootprintK fp k = k fp := by
  cases fp; unfold strictFootprintK; dsimp only
  rw [strictBoolK_eq, strictNatK_eq, strictNatK_eq,
      strictListK_eq strictFpPadK strictFpPadK_eq, strictListK_eq strictLineSegK strictLineSegK_eq]
private def strictPartK {β : Type} (pt : OrderableCotsPart) (k : OrderableCotsPart → β) : β :=
  match pt with
  | .mk rsku mpn mfg lcsc desc rbas runit rfeed cat rfp rpc rtol rv ri rpw rrth rtj rldo =>
    strictNatK rsku fun sku => strictFootprintK rfp fun fp =>
      k { skuIndex := sku, mpn := mpn, manufacturer := mfg, lcscPart := lcsc, description := desc
          isBasicJlcpcb := rbas, unitMicroUsd := runit, feederMicroUsd := rfeed, category := cat, footprint := fp
          pinCount := rpc, tolPermille := rtol, vMaxMv := rv, iMaxMa := ri, pMaxMw := rpw,
          rThetaJaCPerW := rrth, tJMaxC := rtj, ldoPlantSpec := rldo }
private theorem strictPartK_eq {β : Type} (pt : OrderableCotsPart) (k : OrderableCotsPart → β) :
    strictPartK pt k = k pt := by
  cases pt; unfold strictPartK; dsimp only; rw [strictNatK_eq, strictFootprintK_eq]
private def strictCompInstK {β : Type} (c : SynthesizedCompInst) (k : SynthesizedCompInst → β) : β :=
  match c with
  | .mk rd rpt rv ri rpw rpns =>
    strictPartK rpt fun pt => strictListK strictNatPairK rpns fun pns =>
      k { refDes := rd, part := pt, vOpPeakMv := rv, iOpPeakMa := ri, pOpPeakMw := rpw, pinNets := pns }
private theorem strictCompInstK_eq {β : Type} (c : SynthesizedCompInst) (k : SynthesizedCompInst → β) :
    strictCompInstK c k = k c := by
  cases c; unfold strictCompInstK; dsimp only; rw [strictPartK_eq, strictListK_eq strictNatPairK strictNatPairK_eq]
private def strictSchemNetK {β : Type} (n : SchemNet) (k : SchemNet → β) : β :=
  match n with
  | .mk rnid nm rvp rip =>
    strictNatK rnid fun nid => strictNatK rvp fun vp => strictNatK rip fun ip =>
      k { netId := nid, netName := nm, vPeakMv := vp, iPeakMa := ip }
private theorem strictSchemNetK_eq {β : Type} (n : SchemNet) (k : SchemNet → β) : strictSchemNetK n k = k n := by
  cases n; unfold strictSchemNetK; dsimp only; rw [strictNatK_eq, strictNatK_eq, strictNatK_eq]
/-- CPS strict normalizer forcing `SynthesizedSchematic` net and component lists to normal form. -/
def strictSchemK {β : Type} (s : SynthesizedSchematic) (k : SynthesizedSchematic → β) : β :=
  match s with
  | .mk ttl ak rnets rcomps vmin vmax rip fmin fmax tj cv =>
    strictListK strictSchemNetK rnets fun nets => strictListK strictCompInstK rcomps fun comps =>
      k { boardTitle := ttl, archKind := ak, nets := nets, components := comps, vOutWorstMinMv := vmin
          vOutWorstMaxMv := vmax, rippleWorstMv := rip, fCharWorstMinHz := fmin, fCharWorstMaxHz := fmax
          maxJunctionTempMc := tj, costVal := cv }
/-- `strictSchemK` evaluates directly to `k s`. -/
theorem strictSchemK_eq {β : Type} (s : SynthesizedSchematic) (k : SynthesizedSchematic → β) :
    strictSchemK s k = k s := by
  cases s; unfold strictSchemK; dsimp only
  rw [strictListK_eq strictSchemNetK strictSchemNetK_eq, strictListK_eq strictCompInstK strictCompInstK_eq]
private def strictPlacedCompK {β : Type} (pc : PlacedPcbaComp) (k : PlacedPcbaComp → β) : β :=
  match pc with
  | .mk ci rcx rcy rrot =>
    strictIntK rcx fun cx => strictIntK rcy fun cy => strictRot90K rrot fun rot =>
      k { compInst := ci, cxUm := cx, cyUm := cy, rot := rot }
private theorem strictPlacedCompK_eq {β : Type} (pc : PlacedPcbaComp) (k : PlacedPcbaComp → β) :
    strictPlacedCompK pc k = k pc := by
  cases pc; unfold strictPlacedCompK; dsimp only; rw [strictIntK_eq, strictIntK_eq, strictRot90K_eq]

/-- CPS strict normalizer forcing `RoutedPcbaBoard` geometry, pours, drills, and silkscreen to normal form. -/
def strictRoutedBoardK {β : Type} (b : RoutedPcbaBoard) (k : RoutedPcbaBoard → β) : β :=
  match b with
  | .mk sch rbw rbh rpc rmh rwp rtr rvs (.mk rgpNid rpb raps) rdr rsk =>
    strictNatK rbw fun bw => strictNatK rbh fun bh =>
    strictListK strictPlacedCompK rpc fun pc =>
    strictListK strictBoxK rmh fun mh =>
    strictListK strictWorldPadK rwp fun wp =>
    strictListK strictTraceSegK rtr fun tr =>
    strictListK strictViaK rvs fun vs =>
    strictNatK rgpNid fun gpNid => strictBoxK rpb fun pb =>
    strictListK strictBoxK raps fun aps =>
    strictListK strictDrillK rdr fun dr =>
    strictListK strictLineSegK rsk fun sk =>
      k { schem := sch, boardWUm := bw, boardHUm := bh, placedComps := pc
          mountingHoles := mh, worldPads := wp, traces := tr, vias := vs
          gndPour := { netId := gpNid, pourBox := pb, antipadBoxes := aps }
          drills := dr, silkTopSegs := sk }

/-- `strictRoutedBoardK` evaluates directly to `k b`. -/
theorem strictRoutedBoardK_eq {β : Type} (b : RoutedPcbaBoard) (k : RoutedPcbaBoard → β) :
    strictRoutedBoardK b k = k b := by
  cases b with
  | mk sch bw bh pc mh wp tr vs gp dr sk =>
    cases gp; unfold strictRoutedBoardK; dsimp only
    rw [strictNatK_eq, strictNatK_eq, strictListK_eq strictPlacedCompK strictPlacedCompK_eq,
        strictListK_eq strictBoxK strictBoxK_eq,
        strictListK_eq strictWorldPadK strictWorldPadK_eq, strictListK_eq strictTraceSegK strictTraceSegK_eq,
        strictListK_eq strictViaK strictViaK_eq, strictNatK_eq, strictBoxK_eq,
        strictListK_eq strictBoxK strictBoxK_eq, strictListK_eq strictDrillK strictDrillK_eq,
        strictListK_eq strictLineSegK strictLineSegK_eq]

def strictLvsOnlyBoardK {β : Type} (b : RoutedPcbaBoard) (k : RoutedPcbaBoard → β) : β :=
  match b with
  | .mk sch rbw rbh rpc rmh rwp rtr rvs (.mk rgpNid rpb raps) rdr rsk =>
    strictListK strictWorldPadK rwp fun wp =>
    strictListK strictTraceSegK rtr fun tr =>
    strictListK strictViaK rvs fun vs =>
    strictNatK rgpNid fun gpNid => strictBoxK rpb fun pb =>
    strictListK strictBoxK raps fun aps =>
      k { schem := sch, boardWUm := rbw, boardHUm := rbh, placedComps := rpc
          mountingHoles := rmh, worldPads := wp, traces := tr, vias := vs
          gndPour := { netId := gpNid, pourBox := pb, antipadBoxes := aps }
          drills := rdr, silkTopSegs := rsk }

theorem strictLvsOnlyBoardK_eq {β : Type} (b : RoutedPcbaBoard) (k : RoutedPcbaBoard → β) :
    strictLvsOnlyBoardK b k = k b := by
  cases b with
  | mk sch bw bh pc mh wp tr vs gp dr sk =>
    cases gp; unfold strictLvsOnlyBoardK; dsimp only
    rw [strictListK_eq strictWorldPadK strictWorldPadK_eq, strictListK_eq strictTraceSegK strictTraceSegK_eq,
        strictListK_eq strictViaK strictViaK_eq, strictNatK_eq, strictBoxK_eq,
        strictListK_eq strictBoxK strictBoxK_eq]

/-- Extract tag-erased 3D copper primitives from a `RoutedPcbaBoard` (`0` `.netId` fields). -/
def boardBlindCuPrims (b : RoutedPcbaBoard) : List BlindCuPrim :=
  (boardToTaggedCuPrims b).map eraseCuNetTag

private def indexBoardPadsGo :
    Nat → List PlacedWorldPad → List (Nat × Nat) → List (Nat × Nat)
  | _, [], acc => acc.reverse
  | i, p :: ps, acc => indexBoardPadsGo (i + 1) ps ((i, p.netId) :: acc)

/-- Extract `(padPrimIdx, expectedSchemNetId)` pin-partition pairs for tag-blind 3D copper LVS. -/
def boardPinNetPairs (b : RoutedPcbaBoard) : List (Nat × Nat) :=
  indexBoardPadsGo 0 b.worldPads []

/-- Exact definitional equivalence between `boardPinNetPairs` and `(enumeratePadsWithIdx 0 b.worldPads).map` (`0` axioms). -/
theorem boardPinNetPairs_eq_enumerate_map (b : RoutedPcbaBoard) :
    boardPinNetPairs b = (enumeratePadsWithIdx 0 b.worldPads).map (fun (i, p) => (i, p.netId)) := by
  have mapRevAux : ∀ (xs acc : List (Nat × PlacedWorldPad)),
      (List.reverseAux xs acc).map (fun (i, p) => (i, p.netId)) =
      List.reverseAux (xs.map (fun (i, p) => (i, p.netId))) (acc.map (fun (i, p) => (i, p.netId))) := by
    intro xs; induction xs with | nil => intro _; rfl | cons a r ih => intro acc; exact ih (a :: acc)
  have goEq : ∀ (i : Nat) (ps : List PlacedWorldPad) (acc : List (Nat × PlacedWorldPad)),
      indexBoardPadsGo i ps (acc.map (fun (j, p) => (j, p.netId))) =
      (enumeratePadsWithIdxGo i ps acc).map (fun (j, p) => (j, p.netId)) := by
    intro i ps; induction ps generalizing i with
    | nil => intro acc; exact (mapRevAux acc []).symm
    | cons p rest ih => intro acc; exact ih (i + 1) ((i, p) :: acc)
  exact goEq 0 b.worldPads []

/-- Board-edge CNC router / V-score copper keepout bounding box inset by `insetUm` on all 4 edges. -/
def boardEdgeInsetBox (boardWUm boardHUm insetUm : Nat) : Box2DUm :=
  let ins : Int := Int.ofNat insetUm
  { x1 := ins, y1 := ins, x2 := Int.ofNat boardWUm - ins, y2 := Int.ofNat boardHUm - ins }

/-- **Gate 3 (`checkBoardEdgeCopperKeepoutBool`)**: `insetUm` (`1000 µm`) board-edge copper keepout
    enclosing all copper pads (`layerKind != .npthMech`), traces, plated vias, and `gndPour.pourBox`. -/
def checkBoardEdgeCopperKeepoutBool (b : RoutedPcbaBoard) (insetUm : Nat) : Bool :=
  strictBoxK (boardEdgeInsetBox b.boardWUm b.boardHUm insetUm) fun insetBox =>
    let padsIn := b.worldPads.all fun p =>
      (p.layerKind == .npthMech) || boxContainedBool (worldPadBox p 0) insetBox
    let tracesIn := b.traces.all fun t => boxContainedBool (traceSegBox t 0) insetBox
    let viasIn := b.vias.all fun v => boxContainedBool (viaPadBox v 0) insetBox
    let pourIn := boxContainedBool b.gndPour.pourBox insetBox
    padsIn && tracesIn && viasIn && pourIn

/-- Bounding box of an Excellon drill hit expanded by `halfWebUm` (`minWebUm / 2`). -/
def drillExpandedWebBox (d : ExcellonDrillHit) (halfWebUm : Nat) : Box2DUm :=
  let r : Int := Int.ofNat (d.drillUm / 2 + halfWebUm)
  { x1 := d.cxUm - r, y1 := d.cyUm - r, x2 := d.cxUm + r, y2 := d.cyUm + r }

/-- **Gate 4 (`checkDrillToDrillWebClearanceBool`)**: Pairwise `≥ minWebUm` (`500 µm`) edge-to-edge
    FR-4 web separation across all Excellon drills (`b.drills`). -/
def checkDrillToDrillWebClearanceBool (b : RoutedPcbaBoard) (minWebUm : Nat) : Bool :=
  let halfWeb := minWebUm / 2
  strictBoxListK (b.drills.map (fun d => drillExpandedWebBox d halfWeb)) fun dBoxes =>
    checkPairwiseBoxesDisjoint dBoxes

/-- `2000 × 2000 µm` (`r = 1000 µm`) solder-mask & copper keepout boxes for the 3 SMEMA fiducials,
    reusing the single canonical `smemaFiducialCentersUm` definition from `TurnkeyPcbaLayoutLvs`! -/
def smemaFiducialKeepoutBoxes (b : RoutedPcbaBoard) : List Box2DUm :=
  (smemaFiducialCentersUm b.boardWUm b.boardHUm).map fun (fx, fy) =>
    { x1 := fx - 1000, y1 := fy - 1000, x2 := fx + 1000, y2 := fy + 1000 }

/-- **Gate 5 (`checkSmemaOpticalFiducialsBool`)**: Verifies all 3 SMEMA fiducial `2000 × 2000 µm`
    keepouts sit inside the `1000 µm` board-edge keepout, are pairwise disjoint, and are strictly
    disjoint from every component courtyard, mounting hole, copper pad, `F_Cu` trace, via, AND
    every top silkscreen (`F_SilkS`) body outline & RefDes/Pin-1 overlay envelope box! -/
def checkSmemaOpticalFiducialsBool (b : RoutedPcbaBoard) : Bool :=
  strictBoxK (boardEdgeInsetBox b.boardWUm b.boardHUm 1000) fun insetBox =>
  strictBoxListK (smemaFiducialKeepoutBoxes b) fun fidBoxes =>
    let insideAndDisjoint :=
      (fidBoxes.length == 3) &&
      fidBoxes.all (fun fb => boxContainedBool fb insetBox) &&
      checkPairwiseBoxesDisjoint fidBoxes
    if !insideAndDisjoint then false
    else
      let cyOk := b.placedComps.all fun pc =>
        let cb := placedCourtyardBox pc; fidBoxes.all (fun fb => boxDisjointBool fb cb)
      let mhOk := b.mountingHoles.all fun mb => fidBoxes.all (fun fb => boxDisjointBool fb mb)
      let padOk := b.worldPads.all fun p =>
        (p.layerKind == .npthMech) ||
        (let pb := worldPadBox p 0; fidBoxes.all (fun fb => boxDisjointBool fb pb))
      let topTrOk := b.traces.all fun t =>
        (t.layer != .topCu) ||
        (let tb := traceSegBox t 0; fidBoxes.all (fun fb => boxDisjointBool fb tb))
      let viaOk := b.vias.all fun v =>
        let vb := viaPadBox v 0; fidBoxes.all (fun fb => boxDisjointBool fb vb)
      let topSilkBodyOk := b.silkTopSegs.all fun s =>
        let sb := segBoundingBox s; fidBoxes.all (fun fb => boxDisjointBool fb sb)
      let topSilkOverlayOk := (topSilkOverlayBoxes b.placedComps).all fun sb =>
        fidBoxes.all (fun fb => boxDisjointBool fb sb)
      cyOk && mhOk && padOk && topTrOk && viaOk && topSilkBodyOk && topSilkOverlayOk

/-- **Gate 6 (`checkZeroAcidTrapOrthogonalTracesBool`)**: Strictly Manhattan orthogonal, non-zero
    segment length, `widthUm ≥ 250 µm` (`0` acute-angle acid traps). -/
def checkZeroAcidTrapOrthogonalTracesBool (b : RoutedPcbaBoard) : Bool :=
  b.traces.all fun t =>
    ((t.x1Um == t.x2Um) || (t.y1Um == t.y2Um)) &&
    !((t.x1Um == t.x2Um) && (t.y1Um == t.y2Um)) &&
    Nat.ble 250 t.widthUm

/-- Per-branch post-layout copper trace series resistance (in mΩ) for net `nid`, identical to
    the single canonical `netStarBranchResMohm` emitted by `emitPinTraceParasitic`! -/
def netBranchTraceResMohm (b : RoutedPcbaBoard) (nid : Nat) : Nat :=
  netStarBranchResMohm b nid

/-- **Gate 7 (`checkPostLayoutIrDropBudgetBool`)**: Every non-`GND` net (`n.netId != 0`) satisfies
    the **full 2-branch pin-to-pin SPICE series IR-drop bound**
    `n.iPeakMa * (2 * netBranchTraceResMohm b n.netId) ≤ max(45,000 µV, 15 * n.vPeakMv)`
    (`≤ max(45 mV, 1.5% V_rail)`), matching `emitPinTraceParasitic` identically (`0` divergence!). -/
def checkPostLayoutIrDropBudgetBool (b : RoutedPcbaBoard) : Bool :=
  b.schem.nets.all fun n =>
    if n.netId == 0 then true
    else
      let irDropUv := n.iPeakMa * (2 * netBranchTraceResMohm b n.netId)
      let budgetUv := if Nat.ble (n.vPeakMv * 15) 45000 then 45000 else n.vPeakMv * 15
      Nat.ble irDropUv budgetUv

/-- **Theorem TKP-X0 (`gate7_certifies_exact_spice_pin_to_pin_ir_drop_and_copper_conservation`)**:
    Whenever `checkPostLayoutIrDropBudgetBool b = true`, for EVERY non-`GND` net `n ∈ b.schem.nets`
    with at least 1 connected pad:
    1. The exact pin-to-pin series trace resistance `2 * netStarBranchResMohm b n.netId` emitted
       into `board_post_layout.cir` by `emitPinTraceParasitic` satisfies
       `n.iPeakMa * (2 * netStarBranchResMohm b n.netId) ≤ max(45000, 15 * n.vPeakMv)`, AND
    2. Total routed copper resistance is conserved across the star branches
       (`netExtractedTraceResMohm b n.netId ≤ pinCnt * netStarBranchResMohm b n.netId`) (`0` axioms). -/
theorem gate7_certifies_exact_spice_pin_to_pin_ir_drop_and_copper_conservation
    (b : RoutedPcbaBoard) (hGate7 : checkPostLayoutIrDropBudgetBool b = true)
    (n : SchemNet) (hnMem : n ∈ b.schem.nets) (hnNonZero : n.netId ≠ 0)
    (hPins : 1 ≤ (b.worldPads.filter (fun p => p.netId == n.netId)).length) :
    n.iPeakMa * (2 * netStarBranchResMohm b n.netId) ≤
      (if Nat.ble (n.vPeakMv * 15) 45000 then 45000 else n.vPeakMv * 15) ∧
    netExtractedTraceResMohm b n.netId ≤
      (b.worldPads.filter (fun p => p.netId == n.netId)).length * netStarBranchResMohm b n.netId := by
  have hBleToLe : ∀ (a c : Nat), Nat.ble a c = true → a ≤ c := by
    intro a; induction a with
    | zero => intro c _; exact Nat.zero_le c
    | succ a ih => intro c h; cases c with | zero => exact nomatch h | succ c => exact Nat.succ_le_succ (ih c h)
  have hAnd : ∀ {a c : Bool}, (a && c) = true → a = true ∧ c = true := by
    intro a c h; cases a with | false => exact nomatch h | true => exact ⟨rfl, h⟩
  have hAllMem : ∀ (xs : List SchemNet) (p : SchemNet → Bool),
      xs.all p = true → ∀ x, x ∈ xs → p x = true := by
    intro xs p; induction xs with
    | nil => intro _ _ hx; exact nomatch hx
    | cons a rest ih =>
      intro hAll x hx
      have ⟨ha, hr⟩ := hAnd hAll
      cases hx with | head => exact ha | tail _ ht => exact ih hr x ht
  have hNet := hAllMem b.schem.nets _ hGate7 n hnMem
  dsimp only at hNet
  have hBeqFalse : (n.netId == 0) = false := by
    cases hEq : (n.netId == 0) with
    | false => rfl
    | true => exact False.elim (hnNonZero (of_decide_eq_true hEq))
  rw [hBeqFalse] at hNet
  dsimp only [netBranchTraceResMohm] at hNet
  exact ⟨hBleToLe _ _ hNet, (netStarBranchResMohm_conserves_extracted_trace_res b n.netId (fun _ => true) hPins).2.1⟩

/-- Master 7-Gate Industry-Above-and-Beyond Physical & Electrical Signoff Predicate (`Bool`). -/
def checkIndustryAboveAndBeyondSignoffBool (b : RoutedPcbaBoard) : Bool :=
  strictRoutedBoardK b fun fb =>
    checkMultiLayerCopperDrcBool fb &&
    checkBlindPinPartitionLvsBool (boardBlindCuPrims fb) (fb.schem.nets.map (·.netId)) (boardPinNetPairs fb) &&
    checkBoardEdgeCopperKeepoutBool fb 1000 &&
    checkDrillToDrillWebClearanceBool fb 500 &&
    checkSmemaOpticalFiducialsBool fb &&
    checkZeroAcidTrapOrthogonalTracesBool fb &&
    checkPostLayoutIrDropBudgetBool fb

/-- **Theorem TKP-X3 (`industryAboveAndBeyondSignoff_entails_all_seven_gates`)**:
    Passing `checkIndustryAboveAndBeyondSignoffBool b = true` simultaneously certifies all 7
    physical DFM, full-board tag-blind 3D LVS (`checkBlindPinPartitionLvsBool` over 100% of
    `b.schem.nets`), SMEMA fiducial, acid-trap, and IR-drop invariants (`0` axioms). -/
theorem industryAboveAndBeyondSignoff_entails_all_seven_gates
    (b : RoutedPcbaBoard)
    (hSignoff : checkIndustryAboveAndBeyondSignoffBool b = true) :
    checkMultiLayerCopperDrcBool b = true ∧
    checkBlindPinPartitionLvsBool (boardBlindCuPrims b) (b.schem.nets.map (·.netId)) (boardPinNetPairs b) = true ∧
    checkBoardEdgeCopperKeepoutBool b 1000 = true ∧
    checkDrillToDrillWebClearanceBool b 500 = true ∧
    checkSmemaOpticalFiducialsBool b = true ∧
    checkZeroAcidTrapOrthogonalTracesBool b = true ∧
    checkPostLayoutIrDropBudgetBool b = true := by
  unfold checkIndustryAboveAndBeyondSignoffBool at hSignoff
  rw [strictRoutedBoardK_eq] at hSignoff
  have ⟨h16, g7⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hSignoff
  have ⟨h15, g6⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h16
  have ⟨h14, g5⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h15
  have ⟨h13, g4⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h14
  have ⟨h12, g3⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h13
  have ⟨g1, g2⟩  := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h12
  exact ⟨g1, g2, g3, g4, g5, g6, g7⟩

/-! ## Part 3: Dynamic Input-Catalog & Input-Cost Multi-Stage System Graph DSL & Compiler -/

/-- Compositional multi-rail, multi-stage, multi-channel practical system graph DSL.
    Uses `stageId : Nat` (`"S1"`, `"S2"`, ...) so `deriving Repr, DecidableEq` pulls `0` axioms (`0 propext`). -/
inductive SystemGraphSpec where
  | baseBoard           (spec : BoardRequirementSpec)
  | subLdoPostRail      (parent : SystemGraphSpec) (stageId : Nat) (subReq : PowerRegulatorReq)
  | poweredAfeChannel   (parent : SystemGraphSpec) (stageId : Nat) (afe : AnalogFilterAfeReq)
  | cascadedAfeStage    (parent : SystemGraphSpec) (stageId : Nat) (nextAfe : AnalogFilterAfeReq)
  | digitalTimerChannel (parent : SystemGraphSpec) (stageId : Nat) (tmr : DigitalTimerIoReq)
deriving Repr, DecidableEq

/-- Validate an arbitrary user-supplied input component & cost catalog (`List OrderableCotsPart`):
    enforces non-emptiness, `O(N log N)` distinctness of BOTH `skuIndex` and `lcscPart` SKU strings,
    pin-to-pad consistency, and positive electrical/thermal ratings. -/
def validCatalogInputBool (catalog : List OrderableCotsPart) : Bool :=
  !catalog.isEmpty &&
  isAdjacentNatStrictBool (fastMergeSortNat (catalog.map (·.skuIndex))) &&
  isAdjacentStrLexStrictBool (sortStringsLexAsc (catalog.map (·.lcscPart))) &&
  catalog.all fun p =>
    !p.lcscPart.isEmpty && Nat.ble 1 p.pinCount &&
    (p.footprint.pads.length == p.pinCount) &&
    Nat.ble 1 p.vMaxMv && Nat.ble 1 p.iMaxMa &&
    Nat.ble 1 p.pMaxMw && Nat.ble 1 p.rThetaJaCPerW && Nat.ble 41 p.tJMaxC

/-- **Theorem (`validCatalogInputBool_certifies_distinct_skuIndex_and_lcscPart`)**:
    Acceptance by the `O(N log N)` catalog input validator certifies pairwise distinctness of BOTH
    integer `skuIndex` identifiers AND `lcscPart` LCSC SKU strings (`0` axioms). -/
theorem validCatalogInputBool_certifies_distinct_skuIndex_and_lcscPart
    (catalog : List OrderableCotsPart) (hVal : validCatalogInputBool catalog = true) :
    allDistinctNat (catalog.map (·.skuIndex)) = true ∧
    allDistinctStr (catalog.map (·.lcscPart)) = true := by
  have hAnd : ∀ {a b : Bool}, (a && b) = true → a = true ∧ b = true := by
    intro a b h; cases a with | false => exact nomatch h | true => exact ⟨rfl, h⟩
  unfold validCatalogInputBool at hVal
  have ⟨h123, _⟩ := hAnd hVal
  have ⟨h12, hStrAdj⟩ := hAnd h123
  have ⟨_, hNatAdj⟩ := hAnd h12
  exact ⟨sorted_adjacent_natLt_certifies_allDistinctNat _ hNatAdj,
         sorted_adjacent_strLexLt_certifies_allDistinctStr _ hStrAdj⟩

/-- Deduplicate placed catalog parts by `skuIndex` so each unique SKU pays its `feederMicroUsd` once. -/
def dynamicUniqueUsedParts : List OrderableCotsPart → List OrderableCotsPart
  | [] => []
  | p :: ps =>
    let rest := dynamicUniqueUsedParts ps
    if rest.any (fun q => q.skuIndex == p.skuIndex) then rest else p :: rest

/-- Total turnkey PCBA assembly cost (in micro-USD) computed directly from placed components' input
    `unitMicroUsd` and deduplicated `feederMicroUsd` fees (works for any user-supplied input catalog). -/
def dynamicCatalogTurnkeyCostMicroUsd (placedParts : List OrderableCotsPart) : Nat :=
  let unitSum := placedParts.foldl (fun acc p => acc + p.unitMicroUsd) 0
  let feederSum := (dynamicUniqueUsedParts placedParts).foldl (fun acc p => acc + p.feederMicroUsd) 0
  unitSum + feederSum

/-- Dynamic turnkey BOM + Extended feeder cost of a `SynthesizedSchematic`. -/
def schemDynamicTurnkeyCostMicroUsd (s : SynthesizedSchematic) : Nat :=
  dynamicCatalogTurnkeyCostMicroUsd (s.components.map (·.part))

/-! ### Dynamic Category-Driven Part Discovery from Input `catalog : List OrderableCotsPart` -/

def catalogResistors (cat : List OrderableCotsPart) : List OrderableCotsPart :=
  cat.filter fun p => match p.category with | .resistor _ => true | _ => false
def catalogC0gCaps (cat : List OrderableCotsPart) : List OrderableCotsPart :=
  cat.filter fun p => match p.category with | .capacitorC0g _ _ => true | _ => false
def catalogMlccCaps (cat : List OrderableCotsPart) : List OrderableCotsPart :=
  cat.filter fun p => match p.category with | .capacitorMlccX _ _ _ => true | _ => false
def catalogInductors (cat : List OrderableCotsPart) : List OrderableCotsPart :=
  cat.filter fun p => match p.category with | .powerInductor _ _ _ => true | _ => false
def catalogPtcFuses (cat : List OrderableCotsPart) : List OrderableCotsPart :=
  cat.filter fun p => match p.category with | .ptcResetFuse _ _ => true | _ => false
def catalogLdos (cat : List OrderableCotsPart) : List OrderableCotsPart :=
  cat.filter fun p => match p.category with | .ldoFixedReg _ _ _ => true | _ => false
def catalogSyncBucks (cat : List OrderableCotsPart) : List OrderableCotsPart :=
  cat.filter fun p => match p.category with | .syncBuckReg _ _ _ _ => true | _ => false
def catalogOpAmps (cat : List OrderableCotsPart) : List OrderableCotsPart :=
  cat.filter fun p => match p.category with | .dualRailOpAmp _ _ => true | _ => false
def catalogTimers555 (cat : List OrderableCotsPart) : List OrderableCotsPart :=
  cat.filter fun p => match p.category with | .cmosTimer555 _ => true | _ => false

private def pickCheapestPartAux (best : OrderableCotsPart) :
    List OrderableCotsPart → OrderableCotsPart
  | [] => best
  | p :: ps =>
    if Nat.ble (p.unitMicroUsd + p.feederMicroUsd + 1) (best.unitMicroUsd + best.feederMicroUsd) then
      pickCheapestPartAux p ps
    else pickCheapestPartAux best ps

/-- Select the lowest standalone turnkey-cost part in `cat` satisfying `pred` (`none` if absent). -/
def findCheapestCatalogPart (cat : List OrderableCotsPart)
    (pred : OrderableCotsPart → Bool) : Option OrderableCotsPart :=
  match cat.filter pred with
  | [] => none
  | p :: ps => some (pickCheapestPartAux p ps)

private def isHfDecouplingMlccBool (p : OrderableCotsPart) : Bool :=
  match p.category with | .capacitorMlccX nomPf _ _ => Nat.ble 80000 nomPf && Nat.ble nomPf 250000 | _ => false

private def isBulkMlccBool (p : OrderableCotsPart) : Bool :=
  match p.category with | .capacitorMlccX nomPf _ _ => Nat.ble 4700000 nomPf | _ => false

private def mkInst (ref : String) (p : OrderableCotsPart) (v i pw : Nat)
    (pins : List (Nat × Nat)) : SynthesizedCompInst :=
  { refDes := ref, part := p, vOpPeakMv := v, iOpPeakMa := i, pOpPeakMw := pw, pinNets := pins }
private def mkNet (id : Nat) (nm : String) (vp ip : Nat) : SchemNet :=
  { netId := id, netName := nm, vPeakMv := vp, iPeakMa := ip }

/-- Dynamically construct an LDO regulator candidate purely from parts in `cat`, including
    the mandatory `0.2–1.5 Ω` series ESR damping resistor `rDamp` stabilizing `AMS1117` + MLCC. -/
def buildDynLdoCandidate (req : PowerRegulatorReq)
    (uLdo fPtc dTvs dRev cInBulk cHf rDamp cOutBulk rLed dLed jTerm : OrderableCotsPart) :
    Option SynthesizedSchematic :=
  match uLdo.category, fPtc.category with
  | .ldoFixedReg vNomMv dropoutMv iqUa, .ptcResetFuse _ rColdMohm =>
    let vSchottkyMv := 420; let vFuseDropMv := (req.iLoadMaxMa * rColdMohm) / 1000
    if req.vInMinMv < vNomMv + dropoutMv + vSchottkyMv + vFuseDropMv then none
    else
      let vOutMin := (vNomMv * (1000 - uLdo.tolPermille)) / 1000
      let vOutMax := (vNomMv * (1000 + uLdo.tolPermille) + 999) / 1000
      let cEffOutPf := effectiveCapacitancePf cOutBulk vOutMax
      let rEffEsrMohm := resistorMilliOhm rDamp + capacitorEsrMohm cOutBulk
      let rLedOhm := resistorMilliOhm rLed / 1000
      if (cEffOutPf < 4500000) || (rEffEsrMohm < 200) || (rEffEsrMohm > 1500) || (rLedOhm < 330) then none
      else
        let iLedMa := if vOutMax > 2100 then (vOutMax - 2100) / rLedOhm + 1 else 1
        let iTotalInMa := req.iLoadMaxMa + iLedMa + iqUa / 1000 + 1
        let vInProtMax := if req.vInMaxMv > 300 then req.vInMaxMv - 300 else req.vInMaxMv
        let pLdoMw := ((vInProtMax - vOutMin) * (req.iLoadMaxMa + iLedMa)) / 1000 + 10
        let pSchottkyMw := (vSchottkyMv * iTotalInMa) / 1000 + 5
        let pFuseMw := (iTotalInMa * iTotalInMa * rColdMohm) / 1000000 + 2
        let pLedResMw := (iLedMa * iLedMa * rLedOhm) / 1000 + 1
        let tjLdoMc := req.tAmbMaxC * 1000 + pLdoMw * uLdo.rThetaJaCPerW
        let nets := [ mkNet 0 "GND" 0 iTotalInMa, mkNet 1 "VIN_RAW" req.vInMaxMv iTotalInMa
                    , mkNet 2 "VIN_FUSE" req.vInMaxMv iTotalInMa, mkNet 3 "VIN_PROT" vInProtMax iTotalInMa
                    , mkNet 4 "VOUT_REG" vOutMax (req.iLoadMaxMa + iLedMa), mkNet 5 "LED_MID" 2200 iLedMa
                    , mkNet 6 "LDO_DAMP" vOutMax 150 ]
        let comps :=
          [ mkInst "J_IN" jTerm req.vInMaxMv iTotalInMa 5 [(1, 1), (2, 0)]
          , mkInst "F1" fPtc req.vInMaxMv iTotalInMa pFuseMw [(1, 1), (2, 2)]
          , mkInst "D_TVS" dTvs req.vInMaxMv 5 5 [(1, 2), (2, 0)]
          , mkInst "D_REV" dRev req.vInMaxMv iTotalInMa pSchottkyMw [(1, 3), (2, 2)]
          , mkInst "C_IN1" cInBulk vInProtMax 100 5 [(1, 3), (2, 0)], mkInst "C_IN2" cHf vInProtMax 50 2 [(1, 3), (2, 0)]
          , mkInst "U1" uLdo vInProtMax (req.iLoadMaxMa + iLedMa) pLdoMw [(1, 0), (2, 4), (3, 3), (4, 4)]
          , mkInst "R_DAMP" rDamp vOutMax 150 11 [(1, 4), (2, 6)]
          , mkInst "C_OUT1" cOutBulk vOutMax 150 5 [(1, 6), (2, 0)], mkInst "C_OUT2" cHf vOutMax 50 2 [(1, 4), (2, 0)]
          , mkInst "R_LED" rLed vOutMax iLedMa pLedResMw [(1, 4), (2, 5)]
          , mkInst "D_LED" dLed 2200 iLedMa ((2100 * iLedMa) / 1000 + 1) [(1, 0), (2, 5)]
          , mkInst "J_OUT" jTerm vOutMax req.iLoadMaxMa 5 [(1, 4), (2, 0)] ]
        some { boardTitle := "Turnkey Low-Noise Protected Linear LDO Power Supply"
               archKind := .archLowDropoutLinear, nets := nets, components := comps
               vOutWorstMinMv := vOutMin, vOutWorstMaxMv := vOutMax, rippleWorstMv := 5
               fCharWorstMinHz := 0, fCharWorstMaxHz := 0, maxJunctionTempMc := tjLdoMc
               costVal := partsListTurnkeyCost (comps.map (·.part)) }
  | _, _ => none

/-- Dynamically construct a Synchronous Buck regulator candidate purely from parts in `cat`. -/
def buildDynSyncBuckCandidate (req : PowerRegulatorReq)
    (uBuck fPtc dTvs dRev cInBulk cHf lPwr rTop rBot cOutBulk rLed dLed jTerm : OrderableCotsPart) :
    Option SynthesizedSchematic :=
  match uBuck.category, fPtc.category, lPwr.category with
  | .syncBuckReg vRefMv fSwKhz rHiMohm rLoMohm, .ptcResetFuse _ rColdMohm, .powerInductor indNh dcrMohm _ =>
    let vSchottkyMv := 420
    let vInMinReg := if req.vInMinMv > vSchottkyMv + 100 then req.vInMinMv - vSchottkyMv - 100 else 0
    let rTopM := resistorMilliOhm rTop
    let rBotM := resistorMilliOhm rBot
    if (vInMinReg < 4500) || (vInMinReg < req.vOutTargetMv + 1200) || (rTopM == 0) || (rBotM == 0) then none
    else
      let vRefMinUm := vRefMv * (1000 - uBuck.tolPermille)
      let vRefMaxUm := vRefMv * (1000 + uBuck.tolPermille)
      let aLo := (rTopM / 1000) * (1000 - rTop.tolPermille)
      let aHi := (rTopM / 1000) * (1000 + rTop.tolPermille)
      let bLo := (rBotM / 1000) * (1000 - rBot.tolPermille)
      let bHi := (rBotM / 1000) * (1000 + rBot.tolPermille)
      if (bLo == 0) || (bHi == 0) then none
      else
        let vOutMin := (vRefMinUm * (aLo + bHi)) / (1000 * bHi)
        let vOutMax := (vRefMaxUm * (aHi + bLo) + 1000 * bLo - 1) / (1000 * bLo)
        let vInProtMax := if req.vInMaxMv > 300 then req.vInMaxMv - 300 else req.vInMaxMv
        let dIlMa :=
          if vInProtMax > vOutMax then
            (vOutMax * (vInProtMax - vOutMax) * 1000) / ((indNh / 1000) * fSwKhz * vInProtMax) + 25
          else 150
        let rLedOhm := resistorMilliOhm rLed / 1000
        let cOutEffPf := 2 * effectiveCapacitancePf cOutBulk vOutMax
        if (rLedOhm < 330) || (cOutEffPf < 6000000) then none
        else
          let iLedMa := if vOutMax > 2100 then (vOutMax - 2100) / rLedOhm + 1 else 1
          let iLoadTotMa := req.iLoadMaxMa + iLedMa + 2
          let iIndPeakMa := iLoadTotMa + dIlMa / 2
          let esrParMohm := (capacitorEsrMohm cOutBulk + 1) / 2
          let vRippleTotMv := (dIlMa * esrParMohm) / 1000 + 1 +
                              (dIlMa * 1000000) / (8 * fSwKhz * (cOutEffPf / 1000)) + 2
          let iInAvgMa := (iLoadTotMa * vOutMax) / vInMinReg + 35
          let rEffMohm := (rHiMohm * vOutMax + rLoMohm * (vInProtMax - vOutMax)) / vInProtMax
          let pBuckTotMw := (iLoadTotMa * iLoadTotMa * rEffMohm) / 1000000 +
                            (vInProtMax * iLoadTotMa * fSwKhz) / 150000000 + 65
          let pIndMw := (iLoadTotMa * iLoadTotMa * dcrMohm) / 1000000 + 15
          let pSchottkyMw := (vSchottkyMv * iInAvgMa) / 1000 + 5
          let pFuseMw := (iInAvgMa * iInAvgMa * rColdMohm) / 1000000 + 2
          let tjBuckMc := req.tAmbMaxC * 1000 + pBuckTotMw * uBuck.rThetaJaCPerW
          let nets :=
            [ mkNet 0 "GND" 0 iIndPeakMa, mkNet 1 "VIN_RAW" req.vInMaxMv iInAvgMa
            , mkNet 2 "VIN_FUSE" req.vInMaxMv iInAvgMa, mkNet 3 "VIN_PROT" vInProtMax iIndPeakMa
            , mkNet 4 "SW_NODE" vInProtMax iIndPeakMa, mkNet 5 "VBST" (vInProtMax + 5500) 50
            , mkNet 6 "VFB" 900 2, mkNet 7 "VOUT_REG" vOutMax iLoadTotMa, mkNet 8 "LED_MID" 2200 iLedMa ]
          let comps :=
            [ mkInst "J_IN" jTerm req.vInMaxMv iInAvgMa 8 [(1, 1), (2, 0)]
            , mkInst "F1" fPtc req.vInMaxMv iInAvgMa pFuseMw [(1, 1), (2, 2)]
            , mkInst "D_TVS" dTvs req.vInMaxMv 5 5 [(1, 2), (2, 0)]
            , mkInst "D_REV" dRev req.vInMaxMv iInAvgMa pSchottkyMw [(1, 3), (2, 2)]
            , mkInst "C_IN1" cInBulk vInProtMax 600 15 [(1, 3), (2, 0)], mkInst "C_IN2" cHf vInProtMax 150 5 [(1, 3), (2, 0)]
            , mkInst "U1" uBuck vInProtMax iIndPeakMa pBuckTotMw [(1, 0), (2, 4), (3, 3), (4, 6), (5, 3), (6, 5)]
            , mkInst "C_BST" cHf 6000 50 2 [(1, 5), (2, 4)], mkInst "L1" lPwr vInProtMax iIndPeakMa pIndMw [(1, 4), (2, 7)]
            , mkInst "C_OUT1" cOutBulk vOutMax dIlMa 12 [(1, 7), (2, 0)], mkInst "C_OUT2" cOutBulk vOutMax dIlMa 12 [(1, 7), (2, 0)]
            , mkInst "R_FBT" rTop vOutMax 1 2 [(1, 7), (2, 6)], mkInst "R_FBB" rBot 900 1 1 [(1, 6), (2, 0)]
            , mkInst "R_LED" rLed vOutMax iLedMa ((iLedMa * iLedMa * rLedOhm) / 1000 + 1) [(1, 7), (2, 8)]
            , mkInst "D_LED" dLed 2200 iLedMa ((2100 * iLedMa) / 1000 + 1) [(1, 0), (2, 8)]
            , mkInst "J_OUT" jTerm vOutMax req.iLoadMaxMa 8 [(1, 7), (2, 0)] ]
          some { boardTitle := "Turnkey High-Efficiency Protected Synchronous Buck Power Supply"
                 archKind := .archSynchronousBuck, nets := nets, components := comps
                 vOutWorstMinMv := vOutMin, vOutWorstMaxMv := vOutMax, rippleWorstMv := vRippleTotMv
                 fCharWorstMinHz := 0, fCharWorstMaxHz := 0, maxJunctionTempMc := tjBuckMc
                 costVal := partsListTurnkeyCost (comps.map (·.part)) }
  | _, _, _ => none

/-- Single-pass category-partitioned COTS catalog index (eliminates `36×` redundant linear catalog scans). -/
structure IndexedCotsCatalog where
  resistors : List OrderableCotsPart
  c0gCaps   : List OrderableCotsPart
  hfMlccs   : List OrderableCotsPart
  bulkMlccs : List OrderableCotsPart
  inductors : List OrderableCotsPart
  fuses     : List OrderableCotsPart
  tvsDiodes : List OrderableCotsPart
  schottkys : List OrderableCotsPart
  esdDiodes : List OrderableCotsPart
  ldos      : List OrderableCotsPart
  syncBucks : List OrderableCotsPart
  opAmps    : List OrderableCotsPart
  timers555 : List OrderableCotsPart
  greenLeds : List OrderableCotsPart
  terms2P   : List OrderableCotsPart
  gpios4P   : List OrderableCotsPart

private def emptyIndexedCatalog : IndexedCotsCatalog :=
  ⟨[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []⟩

/-- Partition an arbitrary input `catalog : List OrderableCotsPart` by category in a single linear pass. -/
def indexCatalogParts : List OrderableCotsPart → IndexedCotsCatalog
  | [] => emptyIndexedCatalog
  | p :: ps =>
    let r := indexCatalogParts ps
    match p.category with
    | .resistor _            => { r with resistors := p :: r.resistors }
    | .capacitorC0g _ _      => { r with c0gCaps   := p :: r.c0gCaps }
    | .capacitorMlccX nf _ _ =>
      if Nat.ble 4700000 nf then { r with bulkMlccs := p :: r.bulkMlccs }
      else if Nat.ble 80000 nf && Nat.ble nf 250000 then { r with hfMlccs := p :: r.hfMlccs }
      else r
    | .powerInductor _ _ _   => { r with inductors := p :: r.inductors }
    | .ptcResetFuse _ _      => { r with fuses     := p :: r.fuses }
    | .tvsClampDiode _ _     => { r with tvsDiodes := p :: r.tvsDiodes }
    | .schottkyDiode _       => { r with schottkys := p :: r.schottkys }
    | .dualEsdDiode _        => { r with esdDiodes := p :: r.esdDiodes }
    | .ldoFixedReg _ _ _     => { r with ldos      := p :: r.ldos }
    | .syncBuckReg _ _ _ _   => { r with syncBucks := p :: r.syncBucks }
    | .dualRailOpAmp _ _     => { r with opAmps    := p :: r.opAmps }
    | .cmosTimer555 _        => { r with timers555 := p :: r.timers555 }
    | .statusLedGreen _      => { r with greenLeds := p :: r.greenLeds }
    | .screwTerm2P           => { r with terms2P   := p :: r.terms2P }
    | .gpioHeader4P          => { r with gpios4P   := p :: r.gpios4P }

private def cheapestInBucket (xs : List OrderableCotsPart) : Option OrderableCotsPart :=
  findCheapestCatalogPart xs (fun _ => true)

/-- General Pareto-front dominance pruning engine over any preorder `dom` (parameterizing both
    `pruneSubmodPartPairsAux` and `pruneSubmodPartTriplesAux`). -/
private theorem pareto_front_pruning_preserves_dom {α : Type} (dom : α → α → Bool)
    (P : α → Prop)
    (hRefl : ∀ x, P x → dom x x = true)
    (hTrans : ∀ x y z, P x → P y → P z → dom x y = true → dom y z = true → dom x z = true)
    (step : List α → List α → List α)
    (hStepEq : ∀ front xs, step front xs =
      match xs with
      | [] => front.reverse
      | x :: rest =>
        if front.any (fun d => dom d x) then step front rest
        else step (x :: front.filter (fun d => !(dom x d))) rest) :
    ∀ (xs front : List α),
      (∀ f, f ∈ front → P f) → (∀ x, x ∈ xs → P x) →
      ∀ y, (y ∈ front ∨ y ∈ xs) → ∃ q, q ∈ step front xs ∧ dom q y = true := by
  have hRevMem : ∀ (ls : List α) (a : α), a ∈ ls.reverse ↔ a ∈ ls := by
    intro ls a
    have hAux : ∀ (u v : List α), a ∈ List.reverseAux u v ↔ (a ∈ u ∨ a ∈ v) := by
      intro u; induction u with
      | nil => intro _; exact Iff.intro (fun h => Or.inr h) (fun h => match h with | .inl hn => nomatch hn | .inr hv => hv)
      | cons hd tl ih =>
        intro v
        exact (ih (hd :: v)).trans (Iff.intro
          (fun h => match h with
            | .inl htl => Or.inl (.tail hd htl)
            | .inr (.head _) => Or.inl (.head tl)
            | .inr (.tail _ hv) => Or.inr hv)
          (fun h => match h with
            | .inl (.head _) => Or.inr (.head v)
            | .inl (.tail _ htl) => Or.inl htl
            | .inr hv => Or.inr (.tail hd hv)))
    exact (hAux ls []).trans (Iff.intro (fun h => match h with | .inl hu => hu | .inr hn => nomatch hn) (fun h => Or.inl h))
  have hAnyMem : ∀ (p : α → Bool) (ls : List α), ls.any p = true → ∃ a, a ∈ ls ∧ p a = true := by
    intro p ls; induction ls with
    | nil => intro h; exact nomatch h
    | cons hd tl ih =>
      intro h; cases hHd : p hd with
      | true => exact ⟨hd, .head _, hHd⟩
      | false =>
        change (p hd || tl.any p) = true at h
        rw [hHd] at h
        have ⟨a, ha, hpa⟩ := ih h
        exact ⟨a, .tail _ ha, hpa⟩
  have hFiltMem : ∀ (p : α → Bool) (ls : List α) (a : α), a ∈ ls.filter p ↔ (a ∈ ls ∧ p a = true) := by
    intro p ls a; induction ls with
    | nil => exact Iff.intro (fun h => nomatch h) (fun ⟨h, _⟩ => nomatch h)
    | cons hd tl ih =>
      dsimp only [List.filter]
      cases hp : p hd with
      | true =>
        exact Iff.intro
          (fun h => match h with | .head _ => ⟨.head _, hp⟩ | .tail _ ht => let ⟨h1, h2⟩ := ih.1 ht; ⟨.tail _ h1, h2⟩)
          (fun ⟨h1, h2⟩ => match h1 with | .head _ => .head _ | .tail _ ht => .tail _ (ih.2 ⟨ht, h2⟩))
      | false =>
        exact Iff.intro
          (fun h => let ⟨h1, h2⟩ := ih.1 h; ⟨.tail _ h1, h2⟩)
          (fun ⟨h1, h2⟩ => match h1 with
            | .head _ => by rw [hp] at h2; exact nomatch h2
            | .tail _ ht => ih.2 ⟨ht, h2⟩)
  have hInv : ∀ (xs front : List α),
      (∀ f, f ∈ front → P f) → (∀ x, x ∈ xs → P x) →
      (∀ z, z ∈ front → ∃ q, q ∈ step front xs ∧ P q ∧ dom q z = true) ∧
      (∀ z, z ∈ xs → ∃ q, q ∈ step front xs ∧ P q ∧ dom q z = true) := by
    intro xs; induction xs with
    | nil =>
      intro front hPf _
      rw [hStepEq front []]; dsimp only
      exact ⟨fun z hz => ⟨z, (hRevMem front z).2 hz, hPf z hz, hRefl z (hPf z hz)⟩,
             fun _ hz => nomatch hz⟩
    | cons x rest ih =>
      intro front hPf hPx
      have hPx0 : P x := hPx x (.head _)
      have hPxs : ∀ r, r ∈ rest → P r := fun r hr => hPx r (.tail _ hr)
      rw [hStepEq front (x :: rest)]; dsimp only
      cases hAny : front.any (fun d => dom d x) with
      | true =>
        rw [if_pos rfl]
        have ⟨hF, hR⟩ := ih front hPf hPxs
        refine ⟨hF, fun z hz => ?_⟩
        cases hz with
        | head =>
          have ⟨d, hdMem, hdDom⟩ := hAnyMem (fun d => dom d x) front hAny
          have ⟨q, hqMem, hPq, hqd⟩ := hF d hdMem
          exact ⟨q, hqMem, hPq, hTrans q d x hPq (hPf d hdMem) hPx0 hqd hdDom⟩
        | tail _ hzt => exact hR z hzt
      | false =>
        rw [if_neg Bool.noConfusion]
        let front' := x :: front.filter (fun d => !(dom x d))
        have hPf' : ∀ f, f ∈ front' → P f := by
          intro f hf; dsimp only [front'] at hf; cases hf with
          | head => exact hPx0
          | tail _ ht => exact hPf f ((hFiltMem _ front f).1 ht).1
        have ⟨hF', hR'⟩ := ih front' hPf' hPxs
        refine ⟨fun z hz => ?_, fun z hz => ?_⟩
        · cases hDomXZ : dom x z with
          | true =>
            have ⟨q, hqMem, hPq, hqx⟩ := hF' x (.head _)
            exact ⟨q, hqMem, hPq, hTrans q x z hPq hPx0 (hPf z hz) hqx hDomXZ⟩
          | false =>
            have hzInF' : z ∈ front' := .tail x ((hFiltMem _ front z).2 ⟨hz, by rw [hDomXZ]; rfl⟩)
            exact hF' z hzInF'
        · cases hz with
          | head => exact hF' x (.head _)
          | tail _ hzt => exact hR' z hzt
  intro xs front hPf hPx y hy
  have ⟨hF, hR⟩ := hInv xs front hPf hPx
  cases hy with
  | inl hf => have ⟨q, hq, _, hd⟩ := hF y hf; exact ⟨q, hq, hd⟩
  | inr hx => have ⟨q, hq, _, hd⟩ := hR y hx; exact ⟨q, hq, hd⟩

private theorem dynamicUniqueUsedParts_feederSum_le_of_paid_subset
    (hSkuFeeder : ∀ p q : OrderableCotsPart,
      p.skuIndex = q.skuIndex → p.feederMicroUsd = q.feederMicroUsd) :
    ∀ (xs ys : List OrderableCotsPart),
      (∀ p, p ∈ xs → p.feederMicroUsd = 0 ∨ ∃ q, q ∈ ys ∧ p.skuIndex = q.skuIndex) →
      (dynamicUniqueUsedParts xs).foldl (fun acc x => acc + x.feederMicroUsd) 0 ≤
        (dynamicUniqueUsedParts ys).foldl (fun acc x => acc + x.feederMicroUsd) 0 := by
  have hFoldAdd : ∀ (ls : List OrderableCotsPart) (a b : Nat),
      ls.foldl (fun acc x => acc + x.feederMicroUsd) (a + b) =
        ls.foldl (fun acc x => acc + x.feederMicroUsd) a + b := by
    intro ls; induction ls with
    | nil => intro _ _; rfl
    | cons x rest ih =>
      intro a b
      change rest.foldl (fun acc y => acc + y.feederMicroUsd) (a + b + x.feederMicroUsd) =
        rest.foldl (fun acc y => acc + y.feederMicroUsd) (a + x.feederMicroUsd) + b
      rw [Nat.add_assoc a b x.feederMicroUsd, Nat.add_comm b x.feederMicroUsd, ← Nat.add_assoc a x.feederMicroUsd b]
      exact ih (a + x.feederMicroUsd) b
  have hFoldCons : ∀ (x : OrderableCotsPart) (ls : List OrderableCotsPart),
      (x :: ls).foldl (fun acc y => acc + y.feederMicroUsd) 0 =
        ls.foldl (fun acc y => acc + y.feederMicroUsd) 0 + x.feederMicroUsd := by
    intro x ls; change ls.foldl (fun acc y => acc + y.feederMicroUsd) (0 + x.feederMicroUsd) = _
    exact hFoldAdd ls 0 x.feederMicroUsd
  have hAnyIff : ∀ (k : Nat) (ls : List OrderableCotsPart),
      ls.any (fun q => q.skuIndex == k) = true ↔ ∃ q, q ∈ ls ∧ q.skuIndex = k := by
    intro k ls; induction ls with
    | nil => exact Iff.intro (fun h => nomatch h) (fun ⟨_, h, _⟩ => nomatch h)
    | cons hd tl ih =>
      change (hd.skuIndex == k || tl.any (fun q => q.skuIndex == k)) = true ↔ _
      cases hEq : (hd.skuIndex == k) with
      | true =>
        exact Iff.intro (fun _ => ⟨hd, .head _, of_decide_eq_true hEq⟩) (fun _ => rfl)
      | false =>
        exact ih.trans (Iff.intro
          (fun ⟨q, hq, heq⟩ => ⟨q, .tail _ hq, heq⟩)
          (fun ⟨q, hq, heq⟩ => match hq with
            | .head _ => by
              rw [heq] at hEq
              have hR : (k == k) = true := decide_eq_true rfl
              rw [hR] at hEq; exact nomatch hEq
            | .tail _ ht => ⟨q, ht, heq⟩))
  have hUniqMemIff : ∀ (ls : List OrderableCotsPart) (k : Nat),
      (∃ q, q ∈ dynamicUniqueUsedParts ls ∧ q.skuIndex = k) ↔ (∃ q, q ∈ ls ∧ q.skuIndex = k) := by
    intro ls k; induction ls with
    | nil => exact Iff.intro (fun h => h) (fun h => h)
    | cons x rest ih =>
      dsimp only [dynamicUniqueUsedParts]
      cases hHas : (dynamicUniqueUsedParts rest).any (fun q => q.skuIndex == x.skuIndex) with
      | true =>
        rw [if_pos rfl]
        exact ih.trans (Iff.intro
          (fun ⟨q, hq, heq⟩ => ⟨q, .tail _ hq, heq⟩)
          (fun ⟨q, hq, heq⟩ => by
            cases hq with
            | head =>
              have ⟨w, hw, hwSku⟩ := (hAnyIff x.skuIndex (dynamicUniqueUsedParts rest)).1 hHas
              exact ih.1 ⟨w, hw, hwSku.trans heq⟩
            | tail _ ht => exact ⟨q, ht, heq⟩))
      | false =>
        rw [if_neg Bool.noConfusion]
        exact Iff.intro
          (fun ⟨q, hq, heq⟩ => by
            cases hq with
            | head => exact ⟨x, .head _, heq⟩
            | tail _ ht =>
              have ⟨w, hw, hwSku⟩ := ih.1 ⟨q, ht, heq⟩
              exact ⟨w, .tail _ hw, hwSku⟩)
          (fun ⟨q, hq, heq⟩ => by
            cases hq with
            | head => exact ⟨x, .head _, heq⟩
            | tail _ ht =>
              have ⟨w, hw, hwSku⟩ := ih.2 ⟨q, ht, heq⟩
              exact ⟨w, .tail _ hw, hwSku⟩)
  have hUniqMemSub : ∀ (ls : List OrderableCotsPart) (p : OrderableCotsPart),
      p ∈ dynamicUniqueUsedParts ls → p ∈ ls := by
    intro ls; induction ls with
    | nil => intro _ h; exact nomatch h
    | cons x rest ih =>
      intro p hp; dsimp only [dynamicUniqueUsedParts] at hp
      cases hHas : (dynamicUniqueUsedParts rest).any (fun q => q.skuIndex == x.skuIndex) with
      | true => rw [hHas, if_pos rfl] at hp; exact .tail _ (ih p hp)
      | false =>
        rw [hHas, if_neg Bool.noConfusion] at hp
        cases hp with | head => exact .head _ | tail _ ht => exact .tail _ (ih p ht)
  have hNoDupList : ∀ (u : List OrderableCotsPart),
      (∀ (a : OrderableCotsPart) (tl : List OrderableCotsPart),
        (∃ pre, pre ++ (a :: tl) = u) → ¬(∃ w, w ∈ tl ∧ w.skuIndex = a.skuIndex)) →
      ∀ (v : List OrderableCotsPart),
        (∀ p, p ∈ u → p.feederMicroUsd = 0 ∨ ∃ q, q ∈ v ∧ p.skuIndex = q.skuIndex) →
        u.foldl (fun acc x => acc + x.feederMicroUsd) 0 ≤
          v.foldl (fun acc x => acc + x.feederMicroUsd) 0 := by
    intro u; induction u with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons a tl ih =>
      intro hNd v hSub
      have hNdTl : ∀ (a0 : OrderableCotsPart) (tl0 : List OrderableCotsPart),
          (∃ pre, pre ++ (a0 :: tl0) = tl) → ¬(∃ w, w ∈ tl0 ∧ w.skuIndex = a0.skuIndex) := by
        intro a0 tl0 ⟨pre, hpre⟩
        exact hNd a0 tl0 ⟨a :: pre, congrArg (a :: ·) hpre⟩
      rw [hFoldCons a tl]
      cases hSub a (.head _) with
      | inl ha0 =>
        rw [ha0, Nat.add_zero]
        exact ih hNdTl v (fun p hp => hSub p (.tail _ hp))
      | inr hEx =>
        have ⟨q, hqMem, hqSku⟩ := hEx
        have hRemove : ∀ (ws : List OrderableCotsPart), q ∈ ws →
            ∃ ws' : List OrderableCotsPart,
              (∀ w, w ∈ ws → w.skuIndex ≠ a.skuIndex → w ∈ ws') ∧
              ws.foldl (fun acc x => acc + x.feederMicroUsd) 0 =
                ws'.foldl (fun acc x => acc + x.feederMicroUsd) 0 + q.feederMicroUsd := by
          intro ws; induction ws with
          | nil => intro h; exact nomatch h
          | cons hd rest ihW =>
            intro hqm
            cases hqm with
            | head =>
              exact ⟨rest, fun w hw hne => match hw with
                | .head _ => False.elim (hne hqSku.symm)
                | .tail _ ht => ht, hFoldCons q rest⟩
            | tail _ hqt =>
              have ⟨r', hMem', hSum'⟩ := ihW hqt
              refine ⟨hd :: r', fun w hw hne => ?_, ?_⟩
              · cases hw with
                | head => exact .head _
                | tail _ ht => exact .tail _ (hMem' w ht hne)
              · rw [hFoldCons hd rest, hSum', hFoldCons hd r',
                    Nat.add_assoc, Nat.add_comm q.feederMicroUsd hd.feederMicroUsd, ← Nat.add_assoc]
        have ⟨v', hv'Mem, hv'Sum⟩ := hRemove v hqMem
        have hSubTl : ∀ p, p ∈ tl → p.feederMicroUsd = 0 ∨ ∃ q', q' ∈ v' ∧ p.skuIndex = q'.skuIndex := by
          intro p hp
          cases hSub p (.tail _ hp) with
          | inl hp0 => exact Or.inl hp0
          | inr hW =>
            have ⟨w, hwMem, hwSku⟩ := hW
            have hNotA : w.skuIndex ≠ a.skuIndex := by
              intro hEqA
              exact hNd a tl ⟨[], rfl⟩ ⟨p, hp, hwSku.trans hEqA⟩
            exact Or.inr ⟨w, hv'Mem w hwMem hNotA, hwSku⟩
        rw [hv'Sum, hSkuFeeder a q hqSku]
        exact Nat.add_le_add_right (ih hNdTl v' hSubTl) q.feederMicroUsd
  have hUniqAllNoDup : ∀ (ls : List OrderableCotsPart),
      ∀ (a : OrderableCotsPart) (tl : List OrderableCotsPart),
        (∃ pre, pre ++ (a :: tl) = dynamicUniqueUsedParts ls) →
        ¬(∃ w, w ∈ tl ∧ w.skuIndex = a.skuIndex) := by
    intro ls; induction ls with
    | nil =>
      intro a tl ⟨pre, hpre⟩
      cases pre <;> exact nomatch hpre
    | cons x rest ih =>
      intro a tl ⟨pre, hpre⟩
      dsimp only [dynamicUniqueUsedParts] at hpre
      cases hHas : (dynamicUniqueUsedParts rest).any (fun q => q.skuIndex == x.skuIndex) with
      | true => rw [hHas, if_pos rfl] at hpre; exact ih a tl ⟨pre, hpre⟩
      | false =>
        rw [hHas, if_neg Bool.noConfusion] at hpre
        cases pre with
        | nil =>
          have ⟨hEqX, hEqTl⟩ := List.cons.inj hpre
          intro hEx
          have hT := (hAnyIff x.skuIndex (dynamicUniqueUsedParts rest)).2 (by rw [← hEqX, ← hEqTl]; exact hEx)
          rw [hT] at hHas; exact nomatch hHas
        | cons p0 ps =>
          have hTail : ps ++ (a :: tl) = dynamicUniqueUsedParts rest := (List.cons.inj hpre).2
          exact ih a tl ⟨ps, hTail⟩
  intro xs ys hSub
  refine hNoDupList (dynamicUniqueUsedParts xs) (hUniqAllNoDup xs) (dynamicUniqueUsedParts ys) ?_
  intro p hp
  cases hSub p (hUniqMemSub xs p hp) with
  | inl hp0 => exact Or.inl hp0
  | inr hEx =>
    have ⟨q, hqMem, hqSku⟩ := hEx
    have ⟨w, hwMem, hwSku⟩ := (hUniqMemIff ys p.skuIndex).2 ⟨q, hqMem, hqSku.symm⟩
    exact Or.inr ⟨w, hwMem, hwSku.symm⟩

/-- **Theorem TKP-X3C (`submodular_part_pair_dominance_pruning_sound`)**:
    For every distinct-SKU catalog (`∀ p q, p.skuIndex = q.skuIndex → p.feederMicroUsd = q.feederMicroUsd`),
    multiplicities `nA nB : Nat`, candidate pair list `rawPairs`, arbitrary external multi-stage context
    `ctx`, and any candidate pair `(a, b) ∈ rawPairs`:
    there exists a retained pair `(a', b') ∈ pruneSubmodPartPairsAux nA nB [] rawPairs` achieving
    lower-or-equal dynamic turnkey BOM + deduplicated feeder cost (`0` axioms — certifies Buck `(rt, rb)`
    and AFE `(r, c)` pair pruning globally!). -/
theorem submodular_part_pair_dominance_pruning_sound
    (hSkuFeeder : ∀ p q : OrderableCotsPart,
      p.skuIndex = q.skuIndex → p.feederMicroUsd = q.feederMicroUsd)
    (nA nB : Nat) (rawPairs : List (OrderableCotsPart × OrderableCotsPart))
    (ctx : List OrderableCotsPart) (a b : OrderableCotsPart)
    (hMem : (a, b) ∈ rawPairs) :
    ∃ p, p ∈ pruneSubmodPartPairsAux nA nB [] rawPairs ∧
      dynamicCatalogTurnkeyCostMicroUsd (List.replicate nA p.1 ++ List.replicate nB p.2 ++ ctx) ≤
        dynamicCatalogTurnkeyCostMicroUsd (List.replicate nA a ++ List.replicate nB b ++ ctx) := by
  have hAnd : ∀ {u v : Bool}, (u && v) = true → u = true ∧ v = true := by
    intro u v h; cases u with | false => exact nomatch h | true => exact ⟨rfl, h⟩
  have hOr : ∀ {u v : Bool}, (u || v) = true → u = true ∨ v = true := by
    intro u v h; cases u with | true => exact Or.inl rfl | false => exact Or.inr h
  have hBleToLe : ∀ (x y : Nat), Nat.ble x y = true → x ≤ y := by
    intro x; induction x with
    | zero => intro y _; exact Nat.zero_le y
    | succ x ih => intro y h; cases y with | zero => exact nomatch h | succ y => exact Nat.succ_le_succ (ih y h)
  have hLeToBle : ∀ (x y : Nat), x ≤ y → Nat.ble x y = true := by
    intro x; induction x with
    | zero => intro y _; cases y <;> rfl
    | succ x ih => intro y h; cases y with | zero => exact nomatch h | succ y => exact ih y (Nat.le_of_succ_le_succ h)
  have hBeqEq : ∀ (x y : Nat), Nat.beq x y = true → x = y := by
    intro x; induction x with
    | zero => intro y h; cases y with | zero => rfl | succ _ => exact nomatch h
    | succ x ih => intro y h; cases y with | zero => exact nomatch h | succ y => exact congrArg Nat.succ (ih y h)
  have hBeqRefl : ∀ (x : Nat), Nat.beq x x = true := by
    intro x; induction x with | zero => rfl | succ x ih => exact ih
  have hDomRefl : ∀ (x : OrderableCotsPart × OrderableCotsPart),
      True → partPairSubmodDominatesBool nA nB x.1 x.2 x.1 x.2 = true := by
    intro ⟨x1, x2⟩ _
    unfold partPairSubmodDominatesBool
    rw [hLeToBle _ _ (Nat.le_refl _), hBeqRefl x1.skuIndex, hBeqRefl x2.skuIndex]
    cases Nat.beq x1.feederMicroUsd 0 <;> cases Nat.beq nA 0 <;>
      cases Nat.beq x2.feederMicroUsd 0 <;> cases Nat.beq nB 0 <;>
      cases (Nat.ble 1 nB && Nat.beq x1.skuIndex x2.skuIndex) <;>
      cases (Nat.ble 1 nA && Nat.beq x2.skuIndex x1.skuIndex) <;> rfl
  have hDomTrans : ∀ (x y z : OrderableCotsPart × OrderableCotsPart),
      True → True → True →
      partPairSubmodDominatesBool nA nB x.1 x.2 y.1 y.2 = true →
      partPairSubmodDominatesBool nA nB y.1 y.2 z.1 z.2 = true →
      partPairSubmodDominatesBool nA nB x.1 x.2 z.1 z.2 = true := by
    intro ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨z1, z2⟩ _ _ _ h12 h23
    unfold partPairSubmodDominatesBool at h12 h23 ⊢
    have ⟨h12a, h12b⟩ := hAnd h12; have ⟨h12u, h12x⟩ := hAnd h12a
    have ⟨h23a, h23b⟩ := hAnd h23; have ⟨h23u, h23x⟩ := hAnd h23a
    have hU : Nat.ble (nA * x1.unitMicroUsd + nB * x2.unitMicroUsd)
                      (nA * z1.unitMicroUsd + nB * z2.unitMicroUsd) = true :=
      hLeToBle _ _ (Nat.le_trans (hBleToLe _ _ h12u) (hBleToLe _ _ h23u))
    have hOr1 : ∀ (b1 b2 b3 b4 : Bool), b1 = true → (b1 || b2 || b3 || b4) = true := by
      intro b1 b2 b3 b4 h; rw [h]; rfl
    have hOr2 : ∀ (b1 b2 b3 b4 : Bool), b2 = true → (b1 || b2 || b3 || b4) = true := by
      intro b1 b2 b3 b4 h; rw [h]; cases b1 <;> rfl
    have hOr3 : ∀ (b1 b2 b3 b4 : Bool), b3 = true → (b1 || b2 || b3 || b4) = true := by
      intro b1 b2 b3 b4 h; rw [h]; cases b1 <;> cases b2 <;> rfl
    have hOr4 : ∀ (b1 b2 b3 b4 : Bool), b4 = true → (b1 || b2 || b3 || b4) = true := by
      intro b1 b2 b3 b4 h; rw [h]; cases b1 <;> cases b2 <;> cases b3 <;> rfl
    have hBoolAnd : ∀ {u v : Bool}, u = true → v = true → (u && v) = true := by
      intro u v hu hv; rw [hu, hv]; rfl
    have hNotZeroToGe1 : ∀ (k : Nat), Nat.beq k 0 = false → Nat.ble 1 k = true := by
      intro k hk; cases k with | zero => exact nomatch hk | succ m => cases m <;> rfl
    have hGe1ToNotZero : ∀ (k : Nat), Nat.ble 1 k = true → Nat.beq k 0 = false := by
      intro k hk; cases k with | zero => exact nomatch hk | succ _ => rfl
    have hStepA :
        (Nat.beq x1.feederMicroUsd 0 || Nat.beq nA 0 ||
          Nat.beq x1.skuIndex z1.skuIndex || (Nat.ble 1 nB && Nat.beq x1.skuIndex z2.skuIndex)) = true := by
      cases h1 : Nat.beq x1.feederMicroUsd 0 with
      | true => exact hOr1 _ _ _ _ rfl
      | false =>
        cases h2 : Nat.beq nA 0 with
        | true => exact hOr2 _ _ _ _ rfl
        | false =>
          rw [h1, h2] at h12x
          cases hOr h12x with
          | inl hEqY1 =>
            have hSku := hBeqEq _ _ hEqY1
            have hF : y1.feederMicroUsd = x1.feederMicroUsd := (hSkuFeeder x1 y1 hSku).symm
            rw [hF, h1, h2] at h23x
            cases hOr h23x with
            | inl hY1Z1 =>
              exact hOr3 _ _ _ _ (by rw [hSku]; exact hY1Z1)
            | inr hY1Z2 =>
              have ⟨hnB, hSkuZ2⟩ := hAnd hY1Z2
              exact hOr4 _ _ _ _ (hBoolAnd hnB (by rw [hSku]; exact hSkuZ2))
          | inr hEqY2 =>
            have ⟨hnB, hSkuY2⟩ := hAnd hEqY2
            have hSku := hBeqEq _ _ hSkuY2
            have hF : y2.feederMicroUsd = x1.feederMicroUsd := (hSkuFeeder x1 y2 hSku).symm
            rw [hF, h1, hGe1ToNotZero nB hnB] at h23b
            cases hOr h23b with
            | inl hY2Z2 =>
              exact hOr4 _ _ _ _ (hBoolAnd hnB (by rw [hSku]; exact hY2Z2))
            | inr hY2Z1 =>
              have ⟨_, hSkuZ1⟩ := hAnd hY2Z1
              exact hOr3 _ _ _ _ (by rw [hSku]; exact hSkuZ1)
    have hStepB :
        (Nat.beq x2.feederMicroUsd 0 || Nat.beq nB 0 ||
          Nat.beq x2.skuIndex z2.skuIndex || (Nat.ble 1 nA && Nat.beq x2.skuIndex z1.skuIndex)) = true := by
      cases h1 : Nat.beq x2.feederMicroUsd 0 with
      | true => exact hOr1 _ _ _ _ rfl
      | false =>
        cases h2 : Nat.beq nB 0 with
        | true => exact hOr2 _ _ _ _ rfl
        | false =>
          rw [h1, h2] at h12b
          cases hOr h12b with
          | inl hEqY2 =>
            have hSku := hBeqEq _ _ hEqY2
            have hF : y2.feederMicroUsd = x2.feederMicroUsd := (hSkuFeeder x2 y2 hSku).symm
            rw [hF, h1, h2] at h23b
            cases hOr h23b with
            | inl hY2Z2 =>
              exact hOr3 _ _ _ _ (by rw [hSku]; exact hY2Z2)
            | inr hY2Z1 =>
              have ⟨hnA, hSkuZ1⟩ := hAnd hY2Z1
              exact hOr4 _ _ _ _ (hBoolAnd hnA (by rw [hSku]; exact hSkuZ1))
          | inr hEqY1 =>
            have ⟨hnA, hSkuY1⟩ := hAnd hEqY1
            have hSku := hBeqEq _ _ hSkuY1
            have hF : y1.feederMicroUsd = x2.feederMicroUsd := (hSkuFeeder x2 y1 hSku).symm
            rw [hF, h1, hGe1ToNotZero nA hnA] at h23x
            cases hOr h23x with
            | inl hY1Z1 =>
              exact hOr4 _ _ _ _ (hBoolAnd hnA (by rw [hSku]; exact hY1Z1))
            | inr hY1Z2 =>
              have ⟨_, hSkuZ2⟩ := hAnd hY1Z2
              exact hOr3 _ _ _ _ (by rw [hSku]; exact hSkuZ2)
    exact hBoolAnd (hBoolAnd hU hStepA) hStepB
  have ⟨p, hpMem, hpDom⟩ :=
    pareto_front_pruning_preserves_dom
      (fun p q => partPairSubmodDominatesBool nA nB p.1 p.2 q.1 q.2)
      (fun _ => True) hDomRefl hDomTrans (pruneSubmodPartPairsAux nA nB)
      (fun front xs => by cases xs with | nil => rfl | cons ab rest => cases ab; rfl)
      rawPairs [] (fun _ _ => trivial) (fun _ _ => trivial) (a, b) (Or.inr hMem)
  refine ⟨p, hpMem, ?_⟩
  have hFoldAdd : ∀ (xs : List OrderableCotsPart) (u v : Nat),
      xs.foldl (fun acc x => acc + x.unitMicroUsd) (u + v) =
        xs.foldl (fun acc x => acc + x.unitMicroUsd) u + v := by
    intro xs; induction xs with
    | nil => intro _ _; rfl
    | cons x rest ih =>
      intro u v
      change rest.foldl (fun acc y => acc + y.unitMicroUsd) (u + v + x.unitMicroUsd) =
        rest.foldl (fun acc y => acc + y.unitMicroUsd) (u + x.unitMicroUsd) + v
      rw [Nat.add_assoc u v x.unitMicroUsd, Nat.add_comm v x.unitMicroUsd, ← Nat.add_assoc u x.unitMicroUsd v]
      exact ih (u + x.unitMicroUsd) v
  have hFoldCons : ∀ (x : OrderableCotsPart) (xs : List OrderableCotsPart),
      (x :: xs).foldl (fun acc y => acc + y.unitMicroUsd) 0 =
        xs.foldl (fun acc y => acc + y.unitMicroUsd) 0 + x.unitMicroUsd := by
    intro x xs; change xs.foldl (fun acc y => acc + y.unitMicroUsd) (0 + x.unitMicroUsd) = _
    exact hFoldAdd xs 0 x.unitMicroUsd
  have hUnitRep : ∀ (x : OrderableCotsPart) (m : Nat) (tail : List OrderableCotsPart),
      (List.replicate m x ++ tail).foldl (fun acc y => acc + y.unitMicroUsd) 0 =
        tail.foldl (fun acc y => acc + y.unitMicroUsd) 0 + m * x.unitMicroUsd := by
    intro x m tail; induction m with
    | zero =>
      change tail.foldl (fun acc y => acc + y.unitMicroUsd) 0 = _ + 0 * x.unitMicroUsd
      rw [Nat.zero_mul, Nat.add_zero]
    | succ m ih =>
      change (x :: (List.replicate m x ++ tail)).foldl (fun acc y => acc + y.unitMicroUsd) 0 = _
      rw [hFoldCons x (List.replicate m x ++ tail), ih, Nat.add_assoc, Nat.succ_mul]
  have hMemAppend : ∀ (xs ys : List OrderableCotsPart) (z : OrderableCotsPart),
      z ∈ xs ++ ys ↔ (z ∈ xs ∨ z ∈ ys) := by
    intro xs ys z; induction xs with
    | nil => exact Iff.intro (fun h => Or.inr h) (fun h => match h with | .inl hn => nomatch hn | .inr hy => hy)
    | cons hd tl ih =>
      exact Iff.intro
        (fun h => match h with | .head _ => Or.inl (.head _) | .tail _ ht => match ih.1 ht with | .inl h1 => Or.inl (.tail _ h1) | .inr h2 => Or.inr h2)
        (fun h => match h with | .inl (.head _) => .head _ | .inl (.tail _ h1) => .tail _ (ih.2 (Or.inl h1)) | .inr h2 => .tail _ (ih.2 (Or.inr h2)))
  have hMemRep : ∀ (m : Nat) (x z : OrderableCotsPart), z ∈ List.replicate m x → z = x ∧ 1 ≤ m := by
    intro m x z hz; induction m with
    | zero => exact nomatch hz
    | succ m ih =>
      cases hz with
      | head => exact ⟨rfl, Nat.succ_le_succ (Nat.zero_le m)⟩
      | tail _ ht => exact ⟨(ih ht).1, Nat.succ_le_succ (Nat.zero_le m)⟩
  have hInRep : ∀ (m : Nat) (x : OrderableCotsPart), 1 ≤ m → x ∈ List.replicate m x := by
    intro m x hm; cases m with | zero => exact nomatch hm | succ _ => exact .head _
  unfold partPairSubmodDominatesBool at hpDom
  have ⟨hDomA, hDomB⟩ := hAnd hpDom
  have ⟨hDomU, hDom1⟩ := hAnd hDomA
  unfold dynamicCatalogTurnkeyCostMicroUsd
  have hAppendAssoc : ∀ (xs ys zs : List OrderableCotsPart), (xs ++ ys) ++ zs = xs ++ (ys ++ zs) := by
    intro xs; induction xs with
    | nil => intros; rfl
    | cons hd tl ih => intro ys zs; exact congrArg (hd :: ·) (ih ys zs)
  have hUnitsLe :
      (List.replicate nA p.1 ++ List.replicate nB p.2 ++ ctx).foldl (fun acc y => acc + y.unitMicroUsd) 0 ≤
        (List.replicate nA a ++ List.replicate nB b ++ ctx).foldl (fun acc y => acc + y.unitMicroUsd) 0 := by
    rw [hAppendAssoc, hAppendAssoc, hUnitRep p.1 nA, hUnitRep p.2 nB,
        hUnitRep a nA, hUnitRep b nB, Nat.add_assoc, Nat.add_assoc,
        Nat.add_comm (nB * p.2.unitMicroUsd) (nA * p.1.unitMicroUsd),
        Nat.add_comm (nB * b.unitMicroUsd) (nA * a.unitMicroUsd)]
    exact Nat.add_le_add_left (hBleToLe _ _ hDomU) _
  have hFeederLe :
      (dynamicUniqueUsedParts (List.replicate nA p.1 ++ List.replicate nB p.2 ++ ctx)).foldl
        (fun acc y => acc + y.feederMicroUsd) 0 ≤
      (dynamicUniqueUsedParts (List.replicate nA a ++ List.replicate nB b ++ ctx)).foldl
        (fun acc y => acc + y.feederMicroUsd) 0 := by
    refine dynamicUniqueUsedParts_feederSum_le_of_paid_subset hSkuFeeder _ _ ?_
    intro z hz
    cases (hMemAppend (List.replicate nA p.1 ++ List.replicate nB p.2) ctx z).1 hz with
    | inr hCtx =>
      exact Or.inr ⟨z, (hMemAppend _ ctx z).2 (Or.inr hCtx), rfl⟩
    | inl hAB =>
      cases (hMemAppend (List.replicate nA p.1) (List.replicate nB p.2) z).1 hAB with
      | inl hzA =>
        have ⟨hzEq, hnAPos⟩ := hMemRep nA p.1 z hzA
        rw [hzEq]
        cases hF0 : Nat.beq p.1.feederMicroUsd 0 with
        | true => exact Or.inl (hBeqEq _ _ hF0)
        | false =>
          have hnANz : Nat.beq nA 0 = false := by cases nA with | zero => exact nomatch hnAPos | succ _ => rfl
          rw [hF0, hnANz] at hDom1
          cases hOr hDom1 with
          | inl hSkuA =>
            exact Or.inr ⟨a, (hMemAppend _ ctx a).2 (Or.inl ((hMemAppend _ _ a).2 (Or.inl (hInRep nA a hnAPos)))), hBeqEq _ _ hSkuA⟩
          | inr hSkuB =>
            have ⟨hnB1, hEqB⟩ := hAnd hSkuB
            exact Or.inr ⟨b, (hMemAppend _ ctx b).2 (Or.inl ((hMemAppend _ _ b).2 (Or.inr (hInRep nB b (hBleToLe 1 nB hnB1))))), hBeqEq _ _ hEqB⟩
      | inr hzB =>
        have ⟨hzEq, hnBPos⟩ := hMemRep nB p.2 z hzB
        rw [hzEq]
        cases hF0 : Nat.beq p.2.feederMicroUsd 0 with
        | true => exact Or.inl (hBeqEq _ _ hF0)
        | false =>
          have hnBNz : Nat.beq nB 0 = false := by cases nB with | zero => exact nomatch hnBPos | succ _ => rfl
          rw [hF0, hnBNz] at hDomB
          cases hOr hDomB with
          | inl hSkuB =>
            exact Or.inr ⟨b, (hMemAppend _ ctx b).2 (Or.inl ((hMemAppend _ _ b).2 (Or.inr (hInRep nB b hnBPos)))), hBeqEq _ _ hSkuB⟩
          | inr hSkuA =>
            have ⟨hnA1, hEqA⟩ := hAnd hSkuA
            exact Or.inr ⟨a, (hMemAppend _ ctx a).2 (Or.inl ((hMemAppend _ _ a).2 (Or.inl (hInRep nA a (hBleToLe 1 nA hnA1))))), hBeqEq _ _ hEqA⟩
  exact Nat.add_le_add hUnitsLe hFeederLe

/-- Submodular component-triple Pareto dominance (`a1, b1, c1` dominates `a2, b2, c2` when sum of
    unit costs is `≤` and every positive-feeder SKU in `(a1, b1, c1)` already appears in `(a2, b2, c2)`). -/
def partTripleSubmodDominatesBool (a1 b1 c1 a2 b2 c2 : OrderableCotsPart) : Bool :=
  Nat.ble (a1.unitMicroUsd + b1.unitMicroUsd + c1.unitMicroUsd)
          (a2.unitMicroUsd + b2.unitMicroUsd + c2.unitMicroUsd) &&
  (Nat.beq a1.feederMicroUsd 0 || Nat.beq a1.skuIndex a2.skuIndex ||
   Nat.beq a1.skuIndex b2.skuIndex || Nat.beq a1.skuIndex c2.skuIndex) &&
  (Nat.beq b1.feederMicroUsd 0 || Nat.beq b1.skuIndex a2.skuIndex ||
   Nat.beq b1.skuIndex b2.skuIndex || Nat.beq b1.skuIndex c2.skuIndex) &&
  (Nat.beq c1.feederMicroUsd 0 || Nat.beq c1.skuIndex a2.skuIndex ||
   Nat.beq c1.skuIndex b2.skuIndex || Nat.beq c1.skuIndex c2.skuIndex)

def pruneSubmodPartTriplesAux
    (front : List (OrderableCotsPart × OrderableCotsPart × OrderableCotsPart)) :
    List (OrderableCotsPart × OrderableCotsPart × OrderableCotsPart) →
      List (OrderableCotsPart × OrderableCotsPart × OrderableCotsPart)
  | [] => front.reverse
  | (a, b, c) :: rest =>
    if front.any (fun (ad, bd, cd) => partTripleSubmodDominatesBool ad bd cd a b c) then
      pruneSubmodPartTriplesAux front rest
    else
      pruneSubmodPartTriplesAux
        ((a, b, c) :: front.filter (fun (ad, bd, cd) => !(partTripleSubmodDominatesBool a b c ad bd cd))) rest

/-- **Theorem TKP-X3D (`submodular_part_triple_dominance_pruning_sound`)**:
    For every distinct-SKU catalog (`∀ p q, p.skuIndex = q.skuIndex → p.feederMicroUsd = q.feederMicroUsd`),
    candidate triple list `rawTriples`, arbitrary external multi-stage context `ctx`, and any candidate
    `(a, b, c) ∈ rawTriples`:
    there exists a retained triple `(a', b', c') ∈ pruneSubmodPartTriplesAux [] rawTriples` achieving
    lower-or-equal dynamic turnkey BOM + deduplicated feeder cost (`0` axioms — certifies CMOS 555
    timer `(rA, rB, cT)` triple pruning globally across arbitrary user catalogs!). -/
theorem submodular_part_triple_dominance_pruning_sound
    (hSkuFeeder : ∀ p q : OrderableCotsPart,
      p.skuIndex = q.skuIndex → p.feederMicroUsd = q.feederMicroUsd)
    (rawTriples : List (OrderableCotsPart × OrderableCotsPart × OrderableCotsPart))
    (ctx : List OrderableCotsPart) (a b c : OrderableCotsPart)
    (hMem : (a, b, c) ∈ rawTriples) :
    ∃ t, t ∈ pruneSubmodPartTriplesAux [] rawTriples ∧
      dynamicCatalogTurnkeyCostMicroUsd (t.1 :: t.2.1 :: t.2.2 :: ctx) ≤
        dynamicCatalogTurnkeyCostMicroUsd (a :: b :: c :: ctx) := by
  have hAnd : ∀ {u v : Bool}, (u && v) = true → u = true ∧ v = true := by
    intro u v h; cases u with | false => exact nomatch h | true => exact ⟨rfl, h⟩
  have hOr : ∀ {u v : Bool}, (u || v) = true → u = true ∨ v = true := by
    intro u v h; cases u with | true => exact Or.inl rfl | false => exact Or.inr h
  have hBoolAnd : ∀ {u v : Bool}, u = true → v = true → (u && v) = true := by
    intro u v hu hv; rw [hu, hv]; rfl
  have hBleToLe : ∀ (x y : Nat), Nat.ble x y = true → x ≤ y := by
    intro x; induction x with
    | zero => intro y _; exact Nat.zero_le y
    | succ x ih => intro y h; cases y with | zero => exact nomatch h | succ y => exact Nat.succ_le_succ (ih y h)
  have hLeToBle : ∀ (x y : Nat), x ≤ y → Nat.ble x y = true := by
    intro x; induction x with
    | zero => intro y _; cases y <;> rfl
    | succ x ih => intro y h; cases y with | zero => exact nomatch h | succ y => exact ih y (Nat.le_of_succ_le_succ h)
  have hBeqEq : ∀ (x y : Nat), Nat.beq x y = true → x = y := by
    intro x; induction x with
    | zero => intro y h; cases y with | zero => rfl | succ _ => exact nomatch h
    | succ x ih => intro y h; cases y with | zero => exact nomatch h | succ y => exact congrArg Nat.succ (ih y h)
  have hBeqRefl : ∀ (x : Nat), Nat.beq x x = true := by
    intro x; induction x with | zero => rfl | succ x ih => exact ih
  have hOr1 : ∀ (b1 b2 b3 b4 : Bool), b1 = true → (b1 || b2 || b3 || b4) = true := by
    intro b1 b2 b3 b4 h; rw [h]; rfl
  have hOr2 : ∀ (b1 b2 b3 b4 : Bool), b2 = true → (b1 || b2 || b3 || b4) = true := by
    intro b1 b2 b3 b4 h; rw [h]; cases b1 <;> rfl
  have hOr3 : ∀ (b1 b2 b3 b4 : Bool), b3 = true → (b1 || b2 || b3 || b4) = true := by
    intro b1 b2 b3 b4 h; rw [h]; cases b1 <;> cases b2 <;> rfl
  have hOr4 : ∀ (b1 b2 b3 b4 : Bool), b4 = true → (b1 || b2 || b3 || b4) = true := by
    intro b1 b2 b3 b4 h; rw [h]; cases b1 <;> cases b2 <;> cases b3 <;> rfl
  have hDomRefl : ∀ (x : OrderableCotsPart × OrderableCotsPart × OrderableCotsPart),
      True → partTripleSubmodDominatesBool x.1 x.2.1 x.2.2 x.1 x.2.1 x.2.2 = true := by
    intro ⟨x1, x2, x3⟩ _
    unfold partTripleSubmodDominatesBool
    refine hBoolAnd (hBoolAnd (hBoolAnd (hLeToBle _ _ (Nat.le_refl _))
      (hOr2 _ _ _ _ (hBeqRefl x1.skuIndex)))
      (hOr3 _ _ _ _ (hBeqRefl x2.skuIndex)))
      (hOr4 _ _ _ _ (hBeqRefl x3.skuIndex))
  have hDomTrans : ∀ (x y z : OrderableCotsPart × OrderableCotsPart × OrderableCotsPart),
      True → True → True →
      partTripleSubmodDominatesBool x.1 x.2.1 x.2.2 y.1 y.2.1 y.2.2 = true →
      partTripleSubmodDominatesBool y.1 y.2.1 y.2.2 z.1 z.2.1 z.2.2 = true →
      partTripleSubmodDominatesBool x.1 x.2.1 x.2.2 z.1 z.2.1 z.2.2 = true := by
    intro ⟨x1, x2, x3⟩ ⟨y1, y2, y3⟩ ⟨z1, z2, z3⟩ _ _ _ h12 h23
    unfold partTripleSubmodDominatesBool at h12 h23 ⊢
    have ⟨h12ab, h12c⟩ := hAnd h12; have ⟨h12a, h12b⟩ := hAnd h12ab; have ⟨h12u, h12x⟩ := hAnd h12a
    have ⟨h23ab, h23c⟩ := hAnd h23; have ⟨h23a, h23b⟩ := hAnd h23ab; have ⟨h23u, h23x⟩ := hAnd h23a
    have hChain : ∀ (p : OrderableCotsPart),
        (Nat.beq p.feederMicroUsd 0 || Nat.beq p.skuIndex y1.skuIndex ||
         Nat.beq p.skuIndex y2.skuIndex || Nat.beq p.skuIndex y3.skuIndex) = true →
        (Nat.beq p.feederMicroUsd 0 || Nat.beq p.skuIndex z1.skuIndex ||
         Nat.beq p.skuIndex z2.skuIndex || Nat.beq p.skuIndex z3.skuIndex) = true := by
      intro p hp
      cases hF : Nat.beq p.feederMicroUsd 0 with
      | true => exact hOr1 _ _ _ _ rfl
      | false =>
        rw [hF] at hp
        cases hOr hp with
        | inr hEqY3 =>
          have hSku := hBeqEq _ _ hEqY3
          have hFy : y3.feederMicroUsd = p.feederMicroUsd := (hSkuFeeder p y3 hSku).symm
          rw [hFy, hF] at h23c; rw [hSku]; exact h23c
        | inl h12p =>
          cases hOr h12p with
          | inr hEqY2 =>
            have hSku := hBeqEq _ _ hEqY2
            have hFy : y2.feederMicroUsd = p.feederMicroUsd := (hSkuFeeder p y2 hSku).symm
            rw [hFy, hF] at h23b; rw [hSku]; exact h23b
          | inl hEqY1 =>
            have hSku := hBeqEq _ _ hEqY1
            have hFy : y1.feederMicroUsd = p.feederMicroUsd := (hSkuFeeder p y1 hSku).symm
            rw [hFy, hF] at h23x; rw [hSku]; exact h23x
    exact hBoolAnd (hBoolAnd (hBoolAnd
      (hLeToBle _ _ (Nat.le_trans (hBleToLe _ _ h12u) (hBleToLe _ _ h23u)))
      (hChain x1 h12x)) (hChain x2 h12b)) (hChain x3 h12c)
  have ⟨t, htMem, htDom⟩ :=
    pareto_front_pruning_preserves_dom
      (fun p q => partTripleSubmodDominatesBool p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2)
      (fun _ => True) hDomRefl hDomTrans pruneSubmodPartTriplesAux
      (fun front xs => by cases xs with | nil => rfl | cons t0 rest => cases t0 with | mk a0 bc => cases bc; rfl)
      rawTriples [] (fun _ _ => trivial) (fun _ _ => trivial) (a, b, c) (Or.inr hMem)
  refine ⟨t, htMem, ?_⟩
  have hFoldAdd : ∀ (xs : List OrderableCotsPart) (u v : Nat),
      xs.foldl (fun acc x => acc + x.unitMicroUsd) (u + v) =
        xs.foldl (fun acc x => acc + x.unitMicroUsd) u + v := by
    intro xs; induction xs with
    | nil => intro _ _; rfl
    | cons x rest ih =>
      intro u v
      change rest.foldl (fun acc y => acc + y.unitMicroUsd) (u + v + x.unitMicroUsd) =
        rest.foldl (fun acc y => acc + y.unitMicroUsd) (u + x.unitMicroUsd) + v
      rw [Nat.add_assoc u v x.unitMicroUsd, Nat.add_comm v x.unitMicroUsd, ← Nat.add_assoc u x.unitMicroUsd v]
      exact ih (u + x.unitMicroUsd) v
  have hFoldCons : ∀ (x : OrderableCotsPart) (xs : List OrderableCotsPart),
      (x :: xs).foldl (fun acc y => acc + y.unitMicroUsd) 0 =
        xs.foldl (fun acc y => acc + y.unitMicroUsd) 0 + x.unitMicroUsd := by
    intro x xs; change xs.foldl (fun acc y => acc + y.unitMicroUsd) (0 + x.unitMicroUsd) = _
    exact hFoldAdd xs 0 x.unitMicroUsd
  unfold partTripleSubmodDominatesBool at htDom
  have ⟨hDab, hDc⟩ := hAnd htDom; have ⟨hDa, hDb⟩ := hAnd hDab; have ⟨hDu, hDx⟩ := hAnd hDa
  unfold dynamicCatalogTurnkeyCostMicroUsd
  have hUnitsLe :
      (t.1 :: t.2.1 :: t.2.2 :: ctx).foldl (fun acc y => acc + y.unitMicroUsd) 0 ≤
        (a :: b :: c :: ctx).foldl (fun acc y => acc + y.unitMicroUsd) 0 := by
    rw [hFoldCons t.1, hFoldCons t.2.1, hFoldCons t.2.2,
        hFoldCons a, hFoldCons b, hFoldCons c,
        Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]
    have hReord : ∀ (u v w : Nat), w + (v + u) = u + v + w := fun u v w => by
      rw [Nat.add_comm w (v + u), Nat.add_comm v u]
    rw [hReord t.1.unitMicroUsd t.2.1.unitMicroUsd t.2.2.unitMicroUsd,
        hReord a.unitMicroUsd b.unitMicroUsd c.unitMicroUsd]
    exact Nat.add_le_add_left (hBleToLe _ _ hDu) _
  have hPickTarget : ∀ (p : OrderableCotsPart),
      (Nat.beq p.feederMicroUsd 0 || Nat.beq p.skuIndex a.skuIndex ||
       Nat.beq p.skuIndex b.skuIndex || Nat.beq p.skuIndex c.skuIndex) = true →
      p.feederMicroUsd = 0 ∨ ∃ q, q ∈ (a :: b :: c :: ctx) ∧ p.skuIndex = q.skuIndex := by
    intro p hp
    cases hF : Nat.beq p.feederMicroUsd 0 with
    | true => exact Or.inl (hBeqEq _ _ hF)
    | false =>
      rw [hF] at hp
      cases hOr hp with
      | inr hC => exact Or.inr ⟨c, .tail _ (.tail _ (.head _)), hBeqEq _ _ hC⟩
      | inl hAB =>
        cases hOr hAB with
        | inr hB => exact Or.inr ⟨b, .tail _ (.head _), hBeqEq _ _ hB⟩
        | inl hA => exact Or.inr ⟨a, .head _, hBeqEq _ _ hA⟩
  have hFeederLe :
      (dynamicUniqueUsedParts (t.1 :: t.2.1 :: t.2.2 :: ctx)).foldl (fun acc y => acc + y.feederMicroUsd) 0 ≤
        (dynamicUniqueUsedParts (a :: b :: c :: ctx)).foldl (fun acc y => acc + y.feederMicroUsd) 0 := by
    refine dynamicUniqueUsedParts_feederSum_le_of_paid_subset hSkuFeeder _ _ ?_
    intro z hz
    cases hz with
    | head => exact hPickTarget t.1 hDx
    | tail _ h1 =>
      cases h1 with
      | head => exact hPickTarget t.2.1 hDb
      | tail _ h2 =>
        cases h2 with
        | head => exact hPickTarget t.2.2 hDc
        | tail _ hCtx => exact Or.inr ⟨z, .tail _ (.tail _ (.tail _ hCtx)), rfl⟩
  exact Nat.add_le_add hUnitsLe hFeederLe

private def pickCheapestBasicUnitAux (best : OrderableCotsPart) :
    List OrderableCotsPart → OrderableCotsPart
  | [] => best
  | p :: ps =>
    if Nat.ble (p.unitMicroUsd + 1) best.unitMicroUsd then pickCheapestBasicUnitAux p ps
    else pickCheapestBasicUnitAux best ps

/-- Find the lowest-unit-cost Basic (`feederMicroUsd == 0`) part in `cands`, if any exists. -/
def findCheapestBasicPartOpt (cands : List OrderableCotsPart) : Option OrderableCotsPart :=
  match cands.filter (fun p => Nat.beq p.feederMicroUsd 0) with
  | [] => none
  | p :: ps => some (pickCheapestBasicUnitAux p ps)

/-- **Exact Submodular Slot Dominance Pruning (`pruneSlotSubmodExact`)**:
    Keeps the single cheapest Basic (`$0`-feeder) candidate `pB` PLUS every Extended candidate
    whose `unitMicroUsd < pB.unitMicroUsd` (the only Extended parts that can ever beat `pB` under
    arbitrary multi-stage feeder sharing!). When no Basic candidate exists, retains all `cands`. -/
def pruneSlotSubmodExact (cands : List OrderableCotsPart) : List OrderableCotsPart :=
  match findCheapestBasicPartOpt cands with
  | none => cands
  | some pB =>
    pB :: cands.filter (fun p => !(Nat.beq p.feederMicroUsd 0) && Nat.ble (p.unitMicroUsd + 1) pB.unitMicroUsd)

/-- **Theorem TKP-X3B (`submodular_basic_dominance_pruning_sound`)**:
    For every slot candidate set `cands : List OrderableCotsPart`, arbitrary external multi-stage
    context `ctx : List OrderableCotsPart`, placement multiplicity `k : Nat`, and candidate
    `p ∈ cands`, there exists a retained candidate `q ∈ pruneSlotSubmodExact cands` whose total
    dynamic turnkey BOM + deduplicated feeder cost satisfies
    `dynamicCatalogTurnkeyCostMicroUsd (List.replicate k q ++ ctx) ≤ dynamicCatalogTurnkeyCostMicroUsd (List.replicate k p ++ ctx)`
    (`0` axioms — exact across arbitrary user catalogs and arbitrary multi-stage feeder sharing!). -/
theorem submodular_basic_dominance_pruning_sound
    (cands ctx : List OrderableCotsPart) (k : Nat) (p : OrderableCotsPart)
    (hp : p ∈ cands) :
    ∃ q, q ∈ pruneSlotSubmodExact cands ∧
      dynamicCatalogTurnkeyCostMicroUsd (List.replicate k q ++ ctx) ≤
        dynamicCatalogTurnkeyCostMicroUsd (List.replicate k p ++ ctx) := by
  have hFoldAdd : ∀ (f : OrderableCotsPart → Nat) (xs : List OrderableCotsPart) (a b : Nat),
      xs.foldl (fun acc x => acc + f x) (a + b) = xs.foldl (fun acc x => acc + f x) a + b := by
    intro f xs
    induction xs with
    | nil => intro _ _; rfl
    | cons x rest ih =>
      intro a b
      change rest.foldl (fun acc y => acc + f y) (a + b + f x) =
        rest.foldl (fun acc y => acc + f y) (a + f x) + b
      rw [Nat.add_assoc a b (f x), Nat.add_comm b (f x), ← Nat.add_assoc a (f x) b]
      exact ih (a + f x) b
  have hFoldCons : ∀ (f : OrderableCotsPart → Nat) (x : OrderableCotsPart) (xs : List OrderableCotsPart),
      (x :: xs).foldl (fun acc y => acc + f y) 0 = xs.foldl (fun acc y => acc + f y) 0 + f x := by
    intro f x xs
    change xs.foldl (fun acc y => acc + f y) (0 + f x) = _
    exact hFoldAdd f xs 0 (f x)
  have hUnitRep : ∀ (x : OrderableCotsPart) (m : Nat),
      (List.replicate m x ++ ctx).foldl (fun acc y => acc + y.unitMicroUsd) 0 =
        ctx.foldl (fun acc y => acc + y.unitMicroUsd) 0 + m * x.unitMicroUsd := by
    intro x m
    induction m with
    | zero =>
      change ctx.foldl (fun acc y => acc + y.unitMicroUsd) 0 =
        ctx.foldl (fun acc y => acc + y.unitMicroUsd) 0 + 0 * x.unitMicroUsd
      rw [Nat.zero_mul]; exact (Nat.add_zero _).symm
    | succ m ih =>
      change (x :: (List.replicate m x ++ ctx)).foldl (fun acc y => acc + y.unitMicroUsd) 0 = _
      rw [hFoldCons (·.unitMicroUsd) x (List.replicate m x ++ ctx), ih,
          Nat.add_assoc, Nat.succ_mul]
  have hFeedConsZero : ∀ (x : OrderableCotsPart) (xs : List OrderableCotsPart),
      x.feederMicroUsd = 0 →
      (dynamicUniqueUsedParts (x :: xs)).foldl (fun acc y => acc + y.feederMicroUsd) 0 =
        (dynamicUniqueUsedParts xs).foldl (fun acc y => acc + y.feederMicroUsd) 0 := by
    intro x xs hx0
    change (if (dynamicUniqueUsedParts xs).any (fun q => q.skuIndex == x.skuIndex) then
              dynamicUniqueUsedParts xs else x :: dynamicUniqueUsedParts xs).foldl
            (fun acc y => acc + y.feederMicroUsd) 0 =
      (dynamicUniqueUsedParts xs).foldl (fun acc y => acc + y.feederMicroUsd) 0
    cases (dynamicUniqueUsedParts xs).any (fun q => q.skuIndex == x.skuIndex) with
    | true => rw [if_pos rfl]
    | false =>
      rw [if_neg Bool.noConfusion, hFoldCons (·.feederMicroUsd) x (dynamicUniqueUsedParts xs), hx0, Nat.add_zero]
  have hFeedConsGe : ∀ (x : OrderableCotsPart) (xs : List OrderableCotsPart),
      (dynamicUniqueUsedParts xs).foldl (fun acc y => acc + y.feederMicroUsd) 0 ≤
        (dynamicUniqueUsedParts (x :: xs)).foldl (fun acc y => acc + y.feederMicroUsd) 0 := by
    intro x xs
    change (dynamicUniqueUsedParts xs).foldl (fun acc y => acc + y.feederMicroUsd) 0 ≤
      (if (dynamicUniqueUsedParts xs).any (fun q => q.skuIndex == x.skuIndex) then
         dynamicUniqueUsedParts xs else x :: dynamicUniqueUsedParts xs).foldl
       (fun acc y => acc + y.feederMicroUsd) 0
    cases (dynamicUniqueUsedParts xs).any (fun q => q.skuIndex == x.skuIndex) with
    | true => rw [if_pos rfl]; exact Nat.le_refl _
    | false =>
      rw [if_neg Bool.noConfusion, hFoldCons (·.feederMicroUsd) x (dynamicUniqueUsedParts xs)]
      exact _root_.FieldLean.Core.uNat_le_add_right_param _ x.feederMicroUsd
  have hFeedRepZero : ∀ (x : OrderableCotsPart) (m : Nat),
      x.feederMicroUsd = 0 →
      (dynamicUniqueUsedParts (List.replicate m x ++ ctx)).foldl (fun acc y => acc + y.feederMicroUsd) 0 =
        (dynamicUniqueUsedParts ctx).foldl (fun acc y => acc + y.feederMicroUsd) 0 := by
    intro x m hx0
    induction m with
    | zero => rfl
    | succ m ih =>
      change (dynamicUniqueUsedParts (x :: (List.replicate m x ++ ctx))).foldl (fun acc y => acc + y.feederMicroUsd) 0 = _
      rw [hFeedConsZero x _ hx0, ih]
  have hFeedRepGe : ∀ (x : OrderableCotsPart) (m : Nat),
      (dynamicUniqueUsedParts ctx).foldl (fun acc y => acc + y.feederMicroUsd) 0 ≤
        (dynamicUniqueUsedParts (List.replicate m x ++ ctx)).foldl (fun acc y => acc + y.feederMicroUsd) 0 := by
    intro x m
    induction m with
    | zero => exact Nat.le_refl _
    | succ m ih =>
      exact Nat.le_trans ih (hFeedConsGe x (List.replicate m x ++ ctx))
  have hBleToLe : ∀ (a b : Nat), Nat.ble a b = true → a ≤ b := by
    intro a; induction a with
    | zero => intro b _; exact Nat.zero_le b
    | succ a ih => intro b h; cases b with | zero => exact nomatch h | succ b => exact Nat.succ_le_succ (ih b h)
  have hBleFalseToLe : ∀ (a b : Nat), Nat.ble (a + 1) b = false → b ≤ a := by
    intro a; induction a with
    | zero => intro b h; cases b with | zero => exact Nat.le_refl 0 | succ b0 => cases b0 <;> exact nomatch h
    | succ a ih => intro b h; cases b with | zero => exact Nat.zero_le _ | succ b => exact Nat.succ_le_succ (ih b h)
  have hBeqZero : ∀ (n : Nat), Nat.beq n 0 = true → n = 0 := by
    intro n h; cases n with | zero => rfl | succ _ => exact nomatch h
  have hPickMem : ∀ (best : OrderableCotsPart) (xs : List OrderableCotsPart),
      pickCheapestBasicUnitAux best xs ∈ best :: xs := by
    intro best xs
    induction xs generalizing best with
    | nil => exact List.Mem.head _
    | cons x rest ih =>
      unfold pickCheapestBasicUnitAux
      cases Nat.ble (x.unitMicroUsd + 1) best.unitMicroUsd with
      | true => exact List.Mem.tail _ (ih x)
      | false => exact list_mem_insert_second (ih best)
  have hPickLeBest : ∀ (best : OrderableCotsPart) (xs : List OrderableCotsPart),
      (pickCheapestBasicUnitAux best xs).unitMicroUsd ≤ best.unitMicroUsd := by
    intro best xs
    induction xs generalizing best with
    | nil => exact Nat.le_refl _
    | cons x rest ih =>
      unfold pickCheapestBasicUnitAux
      cases hLt : Nat.ble (x.unitMicroUsd + 1) best.unitMicroUsd with
      | true => exact Nat.le_trans (ih x) (Nat.le_trans (Nat.le_succ _) (hBleToLe _ _ hLt))
      | false => exact ih best
  have hPickLeAll : ∀ (best : OrderableCotsPart) (xs : List OrderableCotsPart) (y : OrderableCotsPart),
      y ∈ best :: xs → (pickCheapestBasicUnitAux best xs).unitMicroUsd ≤ y.unitMicroUsd := by
    intro best xs
    induction xs generalizing best with
    | nil =>
      intro y hy; cases hy with | head => exact Nat.le_refl _ | tail _ hn => exact nomatch hn
    | cons x rest ih =>
      intro y hy; unfold pickCheapestBasicUnitAux
      cases hLt : Nat.ble (x.unitMicroUsd + 1) best.unitMicroUsd with
      | true =>
        cases hy with
        | head => exact Nat.le_trans (hPickLeBest x rest) (Nat.le_trans (Nat.le_succ _) (hBleToLe _ _ hLt))
        | tail _ hmem => exact ih x y hmem
      | false =>
        have hBestLeX : best.unitMicroUsd ≤ x.unitMicroUsd := hBleFalseToLe _ _ hLt
        cases hy with
        | head => exact hPickLeBest best rest
        | tail _ hmem =>
          cases hmem with
          | head => exact Nat.le_trans (hPickLeBest best rest) hBestLeX
          | tail _ hrest => exact ih best y (List.Mem.tail _ hrest)
  have hDomOfBasicLe : ∀ (q : OrderableCotsPart),
      q.feederMicroUsd = 0 → q.unitMicroUsd ≤ p.unitMicroUsd →
      dynamicCatalogTurnkeyCostMicroUsd (List.replicate k q ++ ctx) ≤
        dynamicCatalogTurnkeyCostMicroUsd (List.replicate k p ++ ctx) := by
    intro q hq0 hqLe
    unfold dynamicCatalogTurnkeyCostMicroUsd
    rw [hUnitRep q k, hUnitRep p k, hFeedRepZero q k hq0]
    have hMulLe : k * q.unitMicroUsd ≤ k * p.unitMicroUsd := Nat.mul_le_mul (Nat.le_refl k) hqLe
    exact Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) hMulLe) (hFeedRepGe p k)
  unfold pruneSlotSubmodExact
  cases hBas : findCheapestBasicPartOpt cands with
  | none => exact ⟨p, hp, Nat.le_refl _⟩
  | some pB =>
    unfold findCheapestBasicPartOpt at hBas
    cases hFilt : cands.filter (fun x => Nat.beq x.feederMicroUsd 0) with
    | nil => rw [hFilt] at hBas; exact nomatch hBas
    | cons b0 bs =>
      rw [hFilt] at hBas
      have hPbEq : pickCheapestBasicUnitAux b0 bs = pB := Option.some.inj hBas
      have hPbMemFilt : pB ∈ cands.filter (fun x => Nat.beq x.feederMicroUsd 0) := by
        rw [hFilt, ← hPbEq]; exact hPickMem b0 bs
      have hPbZero : pB.feederMicroUsd = 0 :=
        hBeqZero _ (mem_filter_pred (fun x => Nat.beq x.feederMicroUsd 0) cands hPbMemFilt).2
      cases hPf : Nat.beq p.feederMicroUsd 0 with
      | true =>
        have hpInFilt : p ∈ b0 :: bs := by
          rw [← hFilt]; exact filter_mem_of_mem_pred (fun x => Nat.beq x.feederMicroUsd 0) cands hp hPf
        have hLe : pB.unitMicroUsd ≤ p.unitMicroUsd := by
          rw [← hPbEq]; exact hPickLeAll b0 bs p hpInFilt
        exact ⟨pB, List.Mem.head _, hDomOfBasicLe pB hPbZero hLe⟩
      | false =>
        cases hUnitLt : Nat.ble (p.unitMicroUsd + 1) pB.unitMicroUsd with
        | true =>
          have hPredTrue : (!(Nat.beq p.feederMicroUsd 0) && Nat.ble (p.unitMicroUsd + 1) pB.unitMicroUsd) = true := by
            rw [hPf, hUnitLt]; rfl
          exact ⟨p, List.Mem.tail pB (filter_mem_of_mem_pred _ cands hp hPredTrue), Nat.le_refl _⟩
        | false =>
          exact ⟨pB, List.Mem.head _, hDomOfBasicLe pB hPbZero (hBleFalseToLe _ _ hUnitLt)⟩

/-- Enumerate candidate DC power regulator schematics from pre-indexed catalog `ic` with early
    exact saddle-corner voltage/thermal guards, exact submodular basic-dominance slot pruning
    (`Theorem TKP-X3B`), and mixed-tolerance feedback-pair support. -/
def enumerateIndexedPowerCandidates (ic : IndexedCotsCatalog)
    (req : PowerRegulatorReq) : List SynthesizedSchematic :=
  let tvsList  := pruneSlotSubmodExact ic.tvsDiodes
  let revList  := pruneSlotSubmodExact ic.schottkys
  let ledList  := pruneSlotSubmodExact ic.greenLeds
  let termList := pruneSlotSubmodExact ic.terms2P
  let hfList   := pruneSlotSubmodExact ic.hfMlccs
  let cInList  := pruneSlotSubmodExact (ic.bulkMlccs.filter (fun p => Nat.ble (5 * req.vInMaxMv) (4 * p.vMaxMv)))
  let rLedList := pruneSlotSubmodExact (ic.resistors.filter fun p =>
    let rOhm := resistorMilliOhm p / 1000
    if Nat.ble 4500 req.vOutTargetMv then Nat.ble 3300 rOhm && Nat.ble rOhm 10000
    else Nat.ble 1500 rOhm && Nat.ble rOhm 4700)
  let rDampList := pruneSlotSubmodExact (ic.resistors.filter fun p =>
    let rMohm := resistorMilliOhm p
    Nat.ble 200 rMohm && Nat.ble rMohm 1400)
  let vLoAllow := (req.vOutTargetMv * (1000 - req.vOutTolPermille)) / 1000
  let vHiAllow := (req.vOutTargetMv * (1000 + req.vOutTolPermille) + 999) / 1000
  let bulkOuts := ic.bulkMlccs.filter (fun p => Nat.ble (5 * req.vOutTargetMv) (4 * p.vMaxMv))
  let selFuses := pruneSlotSubmodExact (ic.fuses.filter fun f =>
    Nat.ble (5 * req.vInMaxMv) (4 * f.vMaxMv) &&
    Nat.ble (5 * ((req.iLoadMaxMa * req.vOutTargetMv) / (if req.vInMinMv == 0 then 1 else req.vInMinMv) + 50)) (4 * f.iMaxMa))
  let selOuts  := pruneSlotSubmodExact (bulkOuts.filter fun c =>
    Nat.ble 6000000 (2 * effectiveCapacitancePf c req.vOutTargetMv))
  let ldoCands :=
    tvsList.foldr (fun dTvs accT =>
      revList.foldr (fun dRev accRv =>
        ledList.foldr (fun dLed accLd =>
          termList.foldr (fun jTerm accTm =>
            hfList.foldr (fun cHf accHf =>
              cInList.foldr (fun cInBulk accCi =>
                rLedList.foldr (fun rLed accRl =>
                  rDampList.foldr (fun rDamp accRd =>
                    collectValidOptions (ic.ldos.foldr (fun uLdo acc1 =>
                      match uLdo.category with
                      | .ldoFixedReg vNomMv dropoutMv iqUa =>
                        if !(Nat.ble (req.vOutTargetMv * 90) (vNomMv * 100) && Nat.ble (vNomMv * 100) (req.vOutTargetMv * 110)) then acc1
                        else
                          let vOutMin := (vNomMv * (1000 - uLdo.tolPermille)) / 1000
                          let vOutMax := (vNomMv * (1000 + uLdo.tolPermille) + 999) / 1000
                          if !(Nat.ble vLoAllow vOutMin && Nat.ble vOutMax vHiAllow && Nat.ble 5 req.vRippleMaxMv) then acc1
                          else
                            let rLedOhm := resistorMilliOhm rLed / 1000
                            let iLedMa := if vOutMax > 2100 then (vOutMax - 2100) / rLedOhm + 1 else 1
                            let iTotalInMa := req.iLoadMaxMa + iLedMa + iqUa / 1000 + 1
                            let vInProtMax := if req.vInMaxMv > 300 then req.vInMaxMv - 300 else req.vInMaxMv
                            let pLdoMw := ((vInProtMax - vOutMin) * (req.iLoadMaxMa + iLedMa)) / 1000 + 10
                            if !(Nat.ble (req.tAmbMaxC * 1000 + pLdoMw * uLdo.rThetaJaCPerW) 125000 &&
                                 Nat.ble (4 * pLdoMw) (3 * uLdo.pMaxMw) &&
                                 Nat.ble (5 * (req.iLoadMaxMa + iLedMa)) (4 * uLdo.iMaxMa) &&
                                 Nat.ble (5 * vInProtMax) (4 * uLdo.vMaxMv)) then acc1
                            else
                              selFuses.foldr (fun fPtc acc2 =>
                                match fPtc.category with
                                | .ptcResetFuse _ rColdMohm =>
                                  if req.vInMinMv < vNomMv + dropoutMv + 420 + (req.iLoadMaxMa * rColdMohm) / 1000 ||
                                     !(Nat.ble (5 * iTotalInMa) (4 * fPtc.iMaxMa) && Nat.ble (5 * req.vInMaxMv) (4 * fPtc.vMaxMv)) then acc2
                                  else selOuts.foldr (fun cOut acc3 =>
                                    buildDynLdoCandidate req uLdo fPtc dTvs dRev cInBulk cHf rDamp cOut rLed dLed jTerm :: acc3) acc2
                                | _ => acc2) acc1
                      | _ => acc1) []) ++ accRd) accRl) accCi) accHf) accTm) accLd) accRv) accT) []
  let vInMinReg := if req.vInMinMv > 520 then req.vInMinMv - 520 else 0
  let buckCands :=
    if (vInMinReg < 4500) || (vInMinReg < req.vOutTargetMv + 1200) then []
    else
      let botRes := ic.resistors.filter fun p => let r := resistorMilliOhm p / 1000; Nat.ble 8000 r && Nat.ble r 15000
      let selInds := pruneSlotSubmodExact (ic.inductors.filter fun l =>
        match l.category with
        | .powerInductor _ _ iSat => Nat.ble (5 * (req.iLoadMaxMa + 700)) (4 * iSat) && Nat.ble (5 * (req.iLoadMaxMa + 700)) (4 * l.iMaxMa)
        | _ => false)
      tvsList.foldr (fun dTvs accT =>
        revList.foldr (fun dRev accRv =>
          ledList.foldr (fun dLed accLd =>
            termList.foldr (fun jTerm accTm =>
              hfList.foldr (fun cHf accHf =>
                cInList.foldr (fun cInBulk accCi =>
                  rLedList.foldr (fun rLed accRl =>
                    collectValidOptions (ic.syncBucks.foldr (fun uBuck accB =>
                      match uBuck.category with
                      | .syncBuckReg vRefMv _ _ _ =>
                        let vRefMinUm := vRefMv * (1000 - uBuck.tolPermille)
                        let vRefMaxUm := vRefMv * (1000 + uBuck.tolPermille)
                        let rawPairs := ic.resistors.foldr (fun rt accRt =>
                          let rTopM := resistorMilliOhm rt
                          if rTopM == 0 then accRt
                          else
                            let aLo := (rTopM / 1000) * (1000 - rt.tolPermille)
                            let aHi := (rTopM / 1000) * (1000 + rt.tolPermille)
                            botRes.foldr (fun rb accRb =>
                              let rBotM := resistorMilliOhm rb
                              let bLo := (rBotM / 1000) * (1000 - rb.tolPermille)
                              let bHi := (rBotM / 1000) * (1000 + rb.tolPermille)
                              if (bLo == 0) || (bHi == 0) then accRb
                              else
                                let vOutMin := (vRefMinUm * (aLo + bHi)) / (1000 * bHi)
                                let vOutMax := (vRefMaxUm * (aHi + bLo) + 1000 * bLo - 1) / (1000 * bLo)
                                if Nat.ble vLoAllow vOutMin && Nat.ble vOutMin vOutMax && Nat.ble vOutMax vHiAllow then
                                  (rt, rb) :: accRb
                                else accRb) accRt) []
                        let fbPairs := pruneSubmodPartPairsAux 1 1 [] rawPairs
                        selFuses.foldr (fun fPtc accF =>
                          selInds.foldr (fun lPwr accL =>
                            selOuts.foldr (fun cOut accC =>
                              fbPairs.foldr (fun (rt, rb) accP =>
                                buildDynSyncBuckCandidate req uBuck fPtc dTvs dRev cInBulk cHf lPwr rt rb cOut rLed dLed jTerm :: accP)
                                accC) accL) accF) accB
                      | _ => accB) []) ++ accRl) accCi) accHf) accTm) accLd) accRv) accT) []
  ldoCands ++ buckCands

/-- Enumerate candidate DC power regulator schematics discovered dynamically from `cat`. -/
def enumerateDynPowerCandidates (cat : List OrderableCotsPart)
    (req : PowerRegulatorReq) : List SynthesizedSchematic :=
  enumerateIndexedPowerCandidates (indexCatalogParts cat) req

/-- Construct a single onboard secondary post-regulator LDO stage (`subLdoPostRail`) with
    mandatory `0.2–1.5 Ω` series ESR damping resistor `rDamp` stabilizing `AMS1117` + MLCC. -/
def buildDynSubLdoPostCandidate (req : PowerRegulatorReq)
    (uLdo cHf rDamp cOutBulk jTerm : OrderableCotsPart) : Option SynthesizedSchematic :=
  match uLdo.category with
  | .ldoFixedReg vNomMv dropoutMv iqUa =>
    if req.vInMinMv < vNomMv + dropoutMv then none
    else
      let vOutMin := (vNomMv * (1000 - uLdo.tolPermille)) / 1000
      let vOutMax := (vNomMv * (1000 + uLdo.tolPermille) + 999) / 1000
      let cEffOutPf := effectiveCapacitancePf cOutBulk vOutMax
      let rEffEsrMohm := resistorMilliOhm rDamp + capacitorEsrMohm cOutBulk
      if (cEffOutPf < 4500000) || (rEffEsrMohm < 200) || (rEffEsrMohm > 1500) then none
      else
        let iInMa := req.iLoadMaxMa + iqUa / 1000 + 2
        let pLdoMw := ((req.vInMaxMv - vOutMin) * req.iLoadMaxMa) / 1000 + 8
        let tjLdoMc := req.tAmbMaxC * 1000 + pLdoMw * uLdo.rThetaJaCPerW
        let vLoAllow := (req.vOutTargetMv * (1000 - req.vOutTolPermille)) / 1000
        let vHiAllow := (req.vOutTargetMv * (1000 + req.vOutTolPermille) + 999) / 1000
        if !(Nat.ble vLoAllow vOutMin && Nat.ble vOutMax vHiAllow &&
             Nat.ble 5 req.vRippleMaxMv && Nat.ble tjLdoMc 125000) then none
        else
          let nets := [ mkNet 0 "GND" 0 iInMa, mkNet 1 "VIN_SUB" req.vInMaxMv iInMa
                      , mkNet 2 "VOUT_REG" vOutMax (req.iLoadMaxMa + 2)
                      , mkNet 3 "LDO_DAMP" vOutMax 120 ]
          let comps :=
            [ mkInst "C_IN" cHf req.vInMaxMv 50 2 [(1, 1), (2, 0)]
            , mkInst "U_LDO" uLdo req.vInMaxMv req.iLoadMaxMa pLdoMw [(1, 0), (2, 2), (3, 1), (4, 2)]
            , mkInst "R_DAMP" rDamp vOutMax 120 8 [(1, 2), (2, 3)]
            , mkInst "C_OUT1" cOutBulk vOutMax 120 4 [(1, 3), (2, 0)]
            , mkInst "J_OUT" jTerm vOutMax req.iLoadMaxMa 4 [(1, 2), (2, 0)] ]
          some { boardTitle := "Post-Regulated Low-Noise Secondary LDO Rail"
                 archKind := .archLowDropoutLinear, nets := nets, components := comps
                 vOutWorstMinMv := vOutMin, vOutWorstMaxMv := vOutMax, rippleWorstMv := 5
                 fCharWorstMinHz := 0, fCharWorstMaxHz := 0, maxJunctionTempMc := tjLdoMc
                 costVal := partsListTurnkeyCost (comps.map (·.part)) }
  | _ => none

/-- Enumerate onboard secondary post-regulator LDO candidates from pre-indexed catalog `ic`
    using exact submodular basic-dominance slot pruning (`Theorem TKP-X3B`). -/
def enumerateIndexedSubLdoPostCandidates (ic : IndexedCotsCatalog)
    (req : PowerRegulatorReq) : List SynthesizedSchematic :=
  let termList := pruneSlotSubmodExact ic.terms2P
  let hfList   := pruneSlotSubmodExact ic.hfMlccs
  let rDampList := pruneSlotSubmodExact (ic.resistors.filter fun p =>
    let rMohm := resistorMilliOhm p; Nat.ble 200 rMohm && Nat.ble rMohm 1400)
  let cOutList := pruneSlotSubmodExact (ic.bulkMlccs.filter fun p =>
    Nat.ble (5 * req.vOutTargetMv) (4 * p.vMaxMv) &&
    Nat.ble 4500000 (effectiveCapacitancePf p req.vOutTargetMv))
  let ldoList := pruneSlotSubmodExact (ic.ldos.filter fun p =>
    match p.category with
    | .ldoFixedReg vNom _ _ => Nat.ble (req.vOutTargetMv * 94) (vNom * 100) && Nat.ble (vNom * 100) (req.vOutTargetMv * 106)
    | _ => false)
  termList.foldr (fun jTerm accTm =>
    hfList.foldr (fun cHf accHf =>
      rDampList.foldr (fun rDamp accRd =>
        cOutList.foldr (fun cOutBulk accCo =>
          collectValidOptions (ldoList.map fun uLdo =>
            buildDynSubLdoPostCandidate req uLdo cHf rDamp cOutBulk jTerm) ++ accCo) accRd) accHf) accTm) []

/-- Enumerate onboard secondary post-regulator LDO candidates discovered dynamically from `cat`. -/
def enumerateDynSubLdoPostCandidates (cat : List OrderableCotsPart)
    (req : PowerRegulatorReq) : List SynthesizedSchematic :=
  enumerateIndexedSubLdoPostCandidates (indexCatalogParts cat) req

/-- Dynamically construct an active or passive Analog Filter / AFE candidate purely from parts in `cat`. -/
def buildDynAnalogAfeCandidate (req : AnalogFilterAfeReq)
    (rMain cMain dEsd cHf cBulk rAcIn : OrderableCotsPart)
    (uOpOpt : Option OrderableCotsPart) (jTerm : OrderableCotsPart) :
    Option SynthesizedSchematic :=
  let rOhm := resistorMilliOhm rMain / 1000
  let cPf  := effectiveCapacitancePf cMain (req.vSupplyMv / 2 + 1000)
  let vRail := if req.vSupplyMv == 0 then 3300 else req.vSupplyMv
  match req.afeKind with
  | .sallenKeyLowPass2ndOrder | .sallenKeyHighPass2ndOrder =>
    match uOpOpt with
    | none => none
    | some uOp =>
      if (rOhm == 0) || (cPf == 0) || (req.vSupplyMv < 2700) || (req.vSupplyMv > 5500) then none
      else
        let rLo := (rOhm * (1000 - rMain.tolPermille)) / 1000
        let rHi := (rOhm * (1000 + rMain.tolPermille) + 999) / 1000
        let cLo := (cPf * (1000 - cMain.tolPermille)) / 1000
        let cHi := (cPf * (1000 + cMain.tolPermille) + 999) / 1000
        if (rLo * cLo == 0) || (rHi * cHi == 0) then none
        else
          let fMinHz := 159154943000 / (rHi * cHi)
          let fMaxHz := (159154943000 + rLo * cLo - 1) / (rLo * cLo)
          let isLp := (req.afeKind == .sallenKeyLowPass2ndOrder)
          let rBias := rMain
          let nets :=
            [ mkNet 0 "GND" 0 25, mkNet 1 "VDD_AFE" req.vSupplyMv 25, mkNet 2 "AFE_IN" req.vSupplyMv 10
            , mkNet 3 "VBIAS_DIV" (req.vSupplyMv / 2 + 100) 2, mkNet 4 "VBIAS_BUF" (req.vSupplyMv / 2 + 100) 5
            , mkNet 5 "SK_AC_IN" req.vSupplyMv 5, mkNet 6 "SK_MID" req.vSupplyMv 5
            , mkNet 7 "SK_POS_IN" req.vSupplyMv 5, mkNet 8 "AFE_OUT" req.vSupplyMv 15 ]
          let skComps :=
            if isLp then
              [ mkInst "R_SK1" rMain req.vSupplyMv 2 2 [(1, 5), (2, 6)], mkInst "R_SK2" rMain req.vSupplyMv 2 2 [(1, 6), (2, 7)]
              , mkInst "C_SK1" cMain req.vSupplyMv 2 1 [(1, 6), (2, 8)], mkInst "C_SK2" cMain req.vSupplyMv 2 1 [(1, 7), (2, 4)] ]
            else
              [ mkInst "C_SK1" cMain req.vSupplyMv 2 1 [(1, 5), (2, 6)], mkInst "C_SK2" cMain req.vSupplyMv 2 1 [(1, 6), (2, 7)]
              , mkInst "R_SK1" rMain req.vSupplyMv 2 2 [(1, 6), (2, 8)], mkInst "R_SK2" rMain req.vSupplyMv 2 2 [(1, 7), (2, 4)] ]
          let comps :=
            [ mkInst "J_PWR" jTerm req.vSupplyMv 25 2 [(1, 1), (2, 0)], mkInst "J_SIG" jTerm req.vSupplyMv 10 2 [(1, 2), (2, 0)]
            , mkInst "D_ESD" dEsd req.vSupplyMv 5 2 [(1, 0), (2, 1), (3, 2)]
            , mkInst "C_DEC1" cHf req.vSupplyMv 15 1 [(1, 1), (2, 0)], mkInst "C_DEC2" cBulk req.vSupplyMv 25 2 [(1, 1), (2, 0)]
            , mkInst "R_VB1" rBias req.vSupplyMv 1 2 [(1, 1), (2, 3)], mkInst "R_VB2" rBias req.vSupplyMv 1 2 [(1, 3), (2, 0)]
            , mkInst "C_VB" cHf req.vSupplyMv 5 1 [(1, 3), (2, 0)]
            , mkInst "C_CIN" cBulk req.vSupplyMv 5 1 [(1, 2), (2, 5)], mkInst "R_BIN" rAcIn req.vSupplyMv 1 1 [(1, 5), (2, 4)]
            , mkInst "U_AFE" uOp req.vSupplyMv 12 45 [(1, 4), (2, 4), (3, 3), (4, 0), (5, 7), (6, 8), (7, 8), (8, 1)] ] ++
            skComps ++ [ mkInst "J_OUT" jTerm req.vSupplyMv 15 2 [(1, 8), (2, 0)] ]
          some { boardTitle := if isLp then "Turnkey Single-Supply Sallen-Key 2nd-Order Low-Pass AFE"
                               else "Turnkey Single-Supply Sallen-Key 2nd-Order High-Pass AFE"
                 archKind := if isLp then .archActiveSallenKeyLowPass else .archActiveSallenKeyHighPass
                 nets := nets, components := comps
                 vOutWorstMinMv := req.vSupplyMv / 2 - 50, vOutWorstMaxMv := req.vSupplyMv / 2 + 50
                 rippleWorstMv := 2, fCharWorstMinHz := fMinHz, fCharWorstMaxHz := fMaxHz
                 maxJunctionTempMc := 45000 + 45 * uOp.rThetaJaCPerW
                 costVal := partsListTurnkeyCost (comps.map (·.part)) }
  | .passiveTwinTNotch =>
    if (rOhm == 0) || (cPf == 0) then none
    else
      let rLo := (rOhm * (1000 - rMain.tolPermille)) / 1000
      let rHi := (rOhm * (1000 + rMain.tolPermille) + 999) / 1000
      let cLo := (cPf * (1000 - cMain.tolPermille)) / 1000
      let cHi := (cPf * (1000 + cMain.tolPermille) + 999) / 1000
      if (rLo * cLo == 0) || (rHi * cHi == 0) then none
      else
        let fMinHz := 159154943000 / (rHi * cHi)
        let fMaxHz := (159154943000 + rLo * cLo - 1) / (rLo * cLo)
        let nets := [ mkNet 0 "GND" 0 20, mkNet 1 "NOTCH_IN" vRail 15, mkNet 2 "TT_LOW_MID" vRail 10
                    , mkNet 3 "TT_HI_MID" vRail 10, mkNet 4 "NOTCH_OUT" vRail 15, mkNet 5 "ESD_CLAMP" vRail 10 ]
        let comps :=
          [ mkInst "J_IN" jTerm vRail 15 2 [(1, 1), (2, 0)], mkInst "D_ESD" dEsd vRail 5 2 [(1, 0), (2, 5), (3, 1)]
          , mkInst "C_ESD" cHf vRail 10 1 [(1, 5), (2, 0)], mkInst "R_TT1" rMain vRail 5 5 [(1, 1), (2, 2)]
          , mkInst "R_TT2" rMain vRail 5 5 [(1, 2), (2, 4)], mkInst "C_TT3A" cMain vRail 5 1 [(1, 2), (2, 0)]
          , mkInst "C_TT3B" cMain vRail 5 1 [(1, 2), (2, 0)], mkInst "C_TT1" cMain vRail 5 1 [(1, 1), (2, 3)]
          , mkInst "C_TT2" cMain vRail 5 1 [(1, 3), (2, 4)], mkInst "R_TT3A" rMain vRail 5 5 [(1, 3), (2, 0)]
          , mkInst "R_TT3B" rMain vRail 5 5 [(1, 3), (2, 0)], mkInst "J_OUT" jTerm vRail 15 2 [(1, 4), (2, 0)] ]
        some { boardTitle := "Turnkey Matched Single-SKU Twin-T Interference Notch & ESD AFE"
               archKind := .archPassiveTwinTNotch, nets := nets, components := comps
               vOutWorstMinMv := 0, vOutWorstMaxMv := 0, rippleWorstMv := 0
               fCharWorstMinHz := fMinHz, fCharWorstMaxHz := fMaxHz, maxJunctionTempMc := 46000
               costVal := partsListTurnkeyCost (comps.map (·.part)) }
  | .constantZBridgedT =>
    if rOhm != req.z0Ohm then none
    else
      let rLo := (rOhm * (1000 - rMain.tolPermille)) / 1000
      let rHi := (rOhm * (1000 + rMain.tolPermille) + 999) / 1000
      if rLo + rHi == 0 then none
      else
        let gMinPermille := (1000 * rLo) / (rHi + rLo)
        let gMaxPermille := (1000 * rHi + rLo + rHi - 1) / (rLo + rHi)
        let nets := [ mkNet 0 "GND" 0 50, mkNet 1 "RF_IN" vRail 50, mkNet 2 "BT_MID" 3500 35
                    , mkNet 3 "RF_OUT" 2600 30, mkNet 4 "ESD_CLAMP" vRail 10 ]
        let comps :=
          [ mkInst "J_IN" jTerm vRail 50 2 [(1, 1), (2, 0)], mkInst "D_ESD" dEsd vRail 5 2 [(1, 0), (2, 4), (3, 1)]
          , mkInst "C_ESD" cHf vRail 10 1 [(1, 4), (2, 0)], mkInst "R_ARM1" rMain 2500 25 25 [(1, 1), (2, 2)]
          , mkInst "R_ARM2" rMain 2500 25 25 [(1, 2), (2, 3)], mkInst "R_BRDG" rMain 2500 25 25 [(1, 1), (2, 3)]
          , mkInst "R_SHNT" rMain 2500 25 25 [(1, 2), (2, 0)], mkInst "R_TERM" rMain 2500 25 25 [(1, 3), (2, 0)]
          , mkInst "J_OUT" jTerm 2600 30 2 [(1, 3), (2, 0)] ]
        some { boardTitle := "Turnkey Constant-Resistance Zobel Bridged-T Precision RF/Sensor AFE"
               archKind := .archConstantZBridgedT, nets := nets, components := comps
               vOutWorstMinMv := gMinPermille, vOutWorstMaxMv := gMaxPermille, rippleWorstMv := 0
               fCharWorstMinHz := req.fCharHz, fCharWorstMaxHz := req.fCharHz
               maxJunctionTempMc := 45000 + 25 * rMain.rThetaJaCPerW
               costVal := partsListTurnkeyCost (comps.map (·.part)) }

/-- Enumerate candidate Analog Filter / AFE schematics from pre-indexed catalog `ic`. -/
def enumerateIndexedAnalogAfeCandidates (ic : IndexedCotsCatalog)
    (req : AnalogFilterAfeReq) : List SynthesizedSchematic :=
  let esdOpt  := cheapestInBucket ic.esdDiodes
  let termOpt := cheapestInBucket ic.terms2P
  let hfOpt   := cheapestInBucket ic.hfMlccs
  let bulkOpt := cheapestInBucket ic.bulkMlccs
  let acInOpt := findCheapestCatalogPart ic.resistors (fun p => Nat.ble 47000 (resistorMilliOhm p / 1000))
  let opOpt   := findCheapestCatalogPart ic.opAmps (fun p => Nat.ble (5 * req.vSupplyMv) (4 * p.vMaxMv))
  match esdOpt, termOpt, hfOpt, bulkOpt, acInOpt with
  | some dEsd, some jTerm, some cHf, some cBulk, some rAcIn =>
    match req.afeKind with
    | .constantZBridgedT =>
      match ic.c0gCaps with
      | [] => []
      | c0 :: _ =>
        let gLo := (req.attenPermille * (1000 - req.tolPermille)) / 1000
        let gHi := (req.attenPermille * (1000 + req.tolPermille) + 999) / 1000
        let zRes := ic.resistors.filter fun r =>
          let rOhm := resistorMilliOhm r / 1000
          if rOhm != req.z0Ohm then false
          else
            let rLo := (rOhm * (1000 - r.tolPermille)) / 1000
            let rHi := (rOhm * (1000 + r.tolPermille) + 999) / 1000
            if rLo + rHi == 0 then false
            else Nat.ble gLo ((1000 * rLo) / (rHi + rLo)) && Nat.ble ((1000 * rHi + rLo + rHi - 1) / (rLo + rHi)) gHi
        let pairs := pruneSubmodPartPairsAux 5 0 [] (zRes.map fun r => (r, c0))
        collectValidOptions (pairs.map fun (r, c) =>
          buildDynAnalogAfeCandidate req r c dEsd cHf cBulk rAcIn opOpt jTerm)
    | _ =>
      let fLo := (req.fCharHz * (1000 - req.tolPermille)) / 1000
      let fHi := (req.fCharHz * (1000 + req.tolPermille) + 999) / 1000
      let maxSigResOhm := if Nat.ble 400 req.fCharHz then 47000 else 100000
      let sigRes := ic.resistors.filter (fun r => let ro := resistorMilliOhm r / 1000; Nat.ble 1000 ro && Nat.ble ro maxSigResOhm)
      let vBias := req.vSupplyMv / 2 + 1000
      let rcPairs := sigRes.foldr (fun r accR =>
        let rOhm := resistorMilliOhm r / 1000
        let rLo := (rOhm * (1000 - r.tolPermille)) / 1000
        let rHi := (rOhm * (1000 + r.tolPermille) + 999) / 1000
        ic.c0gCaps.foldr (fun c accC =>
          let cPf := effectiveCapacitancePf c vBias
          let rcProd := rOhm * cPf
          if rcProd == 0 then accC
          else if !(Nat.ble (req.fCharHz * 92 * rcProd) 15915494300000 &&
                    Nat.ble 15915494300000 (req.fCharHz * 108 * rcProd)) then accC
          else
            let cLo := (cPf * (1000 - c.tolPermille)) / 1000
            let cHi := (cPf * (1000 + c.tolPermille) + 999) / 1000
            if (rLo * cLo == 0) || (rHi * cHi == 0) then accC
            else
              let fMin := 159154943000 / (rHi * cHi)
              let fMax := (159154943000 + rLo * cLo - 1) / (rLo * cLo)
              if Nat.ble fLo fMin && Nat.ble fMin fMax && Nat.ble fMax fHi then (r, c) :: accC
              else accC) accR) []
      let (nR, nC) := match req.afeKind with | .passiveTwinTNotch => (4, 4) | _ => (4, 2)
      let bestPairs := pruneSubmodPartPairsAux nR nC [] rcPairs
      collectValidOptions (bestPairs.map fun (r, c) =>
        buildDynAnalogAfeCandidate req r c dEsd cHf cBulk rAcIn opOpt jTerm)
  | _, _, _, _, _ => []

/-- Enumerate candidate Analog Filter / AFE schematics discovered dynamically from `cat`. -/
def enumerateDynAnalogAfeCandidates (cat : List OrderableCotsPart)
    (req : AnalogFilterAfeReq) : List SynthesizedSchematic :=
  enumerateIndexedAnalogAfeCandidates (indexCatalogParts cat) req

/-- Construct a single standalone CMOS 555 Timer channel core schematic. -/
def buildDynTimerChannelCoreCandidate (vddMaxMv : Nat) (req : DigitalTimerIoReq)
    (u555 rPor rA rB cT cCont cDec dEsd jTerm jGpio : OrderableCotsPart) :
    Option SynthesizedSchematic :=
  let fLoAllow := (req.fClockHz * (1000 - req.freqTolPermille)) / 1000
  let fHiAllow := (req.fClockHz * (1000 + req.freqTolPermille) + 999) / 1000
  let raOhm := resistorMilliOhm rA / 1000
  let rbOhm := resistorMilliOhm rB / 1000
  let ctPf  := effectiveCapacitancePf cT vddMaxMv
  let rSumLo := ((raOhm * (1000 - rA.tolPermille)) + 2 * (rbOhm * (1000 - rB.tolPermille))) / 1000
  let rSumHi := ((raOhm * (1000 + rA.tolPermille)) + 2 * (rbOhm * (1000 + rB.tolPermille)) + 999) / 1000
  let cLo := (ctPf * (1000 - cT.tolPermille)) / 1000
  let cHi := (ctPf * (1000 + cT.tolPermille) + 999) / 1000
  if (rSumLo * cLo == 0) || (rSumHi * cHi == 0) then none
  else
    let fMinHz := (1442695040889 * (1000 - u555.tolPermille)) / (1000 * rSumHi * cHi)
    let fMaxHz := (1442695040889 * (1000 + u555.tolPermille) + 1000 * rSumLo * cLo - 1) / (1000 * rSumLo * cLo)
    if !(Nat.ble fLoAllow fMinHz && Nat.ble fMaxHz fHiAllow) then none
    else
      let comps :=
        [ mkInst "J_PWR" jTerm vddMaxMv 20 1 [(1, 1), (2, 0)], mkInst "C_UDEC" cDec vddMaxMv 20 1 [(1, 1), (2, 0)]
        , mkInst "R_POR" rPor vddMaxMv 1 2 [(1, 1), (2, 2)], mkInst "R_TMRA" rA vddMaxMv 3 5 [(1, 1), (2, 3)]
        , mkInst "R_TMRB" rB vddMaxMv 3 5 [(1, 3), (2, 4)], mkInst "C_TMRC" cT vddMaxMv 3 1 [(1, 4), (2, 0)]
        , mkInst "C_CONT" cCont vddMaxMv 1 1 [(1, 5), (2, 0)]
        , mkInst "U_TMR" u555 vddMaxMv (req.iGpioMaxMa + 5) 55 [(1, 0), (2, 4), (3, 6), (4, 2), (5, 5), (6, 4), (7, 3), (8, 1)]
        , mkInst "D_ESD" dEsd vddMaxMv 5 2 [(1, 0), (2, 1), (3, 6)]
        , mkInst "J_GPIO" jGpio vddMaxMv req.iGpioMaxMa 5 [(1, 1), (2, 6), (3, 4), (4, 0)] ]
      some { boardTitle := "CMOS 555 Timer Channel Core"
             archKind := .archRegulatedCmosTimerIo
             nets := [ mkNet 0 "GND" 0 (req.iGpioMaxMa + 20), mkNet 1 "VDD_LOGIC" vddMaxMv (req.iGpioMaxMa + 20)
                     , mkNet 2 "TMR_RST" vddMaxMv 2, mkNet 3 "TMR_DISCH" vddMaxMv 10, mkNet 4 "TMR_TANK" vddMaxMv 5
                     , mkNet 5 "TMR_CONT" vddMaxMv 2, mkNet 6 "CLK_PWM" vddMaxMv req.iGpioMaxMa ]
             components := comps, vOutWorstMinMv := vddMaxMv, vOutWorstMaxMv := vddMaxMv
             rippleWorstMv := 0, fCharWorstMinHz := fMinHz, fCharWorstMaxHz := fMaxHz
             maxJunctionTempMc := req.tAmbMaxC * 1000 + 55 * u555.rThetaJaCPerW
             costVal := partsListTurnkeyCost (comps.map (·.part)) }

private def natAbsDiff (a b : Nat) : Nat := if Nat.ble a b then b - a else a - b

private def insertTimerTripleByFreqDiff (targetHz : Nat)
    (x : Nat × OrderableCotsPart × OrderableCotsPart × OrderableCotsPart) :
    List (Nat × OrderableCotsPart × OrderableCotsPart × OrderableCotsPart) →
      List (Nat × OrderableCotsPart × OrderableCotsPart × OrderableCotsPart)
  | [] => [x]
  | y :: ys =>
    if Nat.ble (natAbsDiff x.1 targetHz) (natAbsDiff y.1 targetHz) then x :: y :: ys
    else y :: insertTimerTripleByFreqDiff targetHz x ys

private def sortTimerTriplesByFreqDiff (targetHz : Nat) :
    List (Nat × OrderableCotsPart × OrderableCotsPart × OrderableCotsPart) →
      List (Nat × OrderableCotsPart × OrderableCotsPart × OrderableCotsPart)
  | [] => []
  | x :: xs => insertTimerTripleByFreqDiff targetHz x (sortTimerTriplesByFreqDiff targetHz xs)

/-- Enumerate standalone CMOS 555 Timer channel cores from pre-indexed catalog `ic` using
    frequency-closest tie-ordering followed by exact proved-sound submodular triple dominance
    pruning (`Theorem TKP-X3D`, `0` heuristic candidate drops!). -/
def enumerateIndexedTimerChannelCores (ic : IndexedCotsCatalog)
    (vddMaxMv : Nat) (req : DigitalTimerIoReq) : List SynthesizedSchematic :=
  let u555Opt  := findCheapestCatalogPart ic.timers555 (fun p => Nat.ble (5 * vddMaxMv) (4 * p.vMaxMv))
  let rPorOpt  := findCheapestCatalogPart ic.resistors (fun p => let r := resistorMilliOhm p / 1000; Nat.ble 4700 r && Nat.ble r 47000)
  let cContOpt := findCheapestCatalogPart ic.c0gCaps (fun p => Nat.ble 4700 (effectiveCapacitancePf p vddMaxMv))
  let cDecOpt  := cheapestInBucket ic.hfMlccs
  let esdOpt   := cheapestInBucket ic.esdDiodes
  let termOpt  := cheapestInBucket ic.terms2P
  let gpioOpt  := cheapestInBucket ic.gpios4P
  match u555Opt, rPorOpt, cContOpt, cDecOpt, esdOpt, termOpt, gpioOpt with
  | some u555, some rPor, some cCont, some cDec, some dEsd, some jTerm, some jGpio =>
    let raList := ic.resistors.filter (fun p => let r := resistorMilliOhm p / 1000; Nat.ble 2000 r && Nat.ble r 10000)
    let rbList := ic.resistors.filter (fun p => let r := resistorMilliOhm p / 1000; Nat.ble 10000 r && Nat.ble r 75000)
    let rawTriples := raList.foldr (fun rA accA =>
      let raOhm := resistorMilliOhm rA / 1000
      rbList.foldr (fun rB accB =>
        let sumOhm := raOhm + 2 * (resistorMilliOhm rB / 1000)
        ic.c0gCaps.foldr (fun cT accC =>
          let denom := sumOhm * effectiveCapacitancePf cT vddMaxMv
          if denom == 0 then accC
          else if Nat.ble (req.fClockHz * 92 * denom) 144269504088900 &&
                  Nat.ble 144269504088900 (req.fClockHz * 108 * denom) then
            (1442695040889 / denom, rA, rB, cT) :: accC
          else accC) accB) accA) []
    let sortedTriples := (sortTimerTriplesByFreqDiff req.fClockHz rawTriples).map (·.2)
    let prunedChosen := pruneSubmodPartTriplesAux [] sortedTriples
    collectValidOptions (prunedChosen.map fun (rA, rB, cT) =>
      buildDynTimerChannelCoreCandidate vddMaxMv req u555 rPor rA rB cT cCont cDec dEsd jTerm jGpio)
  | _, _, _, _, _, _, _ => []

/-- Enumerate standalone CMOS 555 Timer channel cores discovered dynamically from `cat`. -/
def enumerateDynTimerChannelCores (cat : List OrderableCotsPart)
    (vddMaxMv : Nat) (req : DigitalTimerIoReq) : List SynthesizedSchematic :=
  enumerateIndexedTimerChannelCores (indexCatalogParts cat) vddMaxMv req

/-! ### Zero-Axiom Structural Provenance: Every Indexed Enumerator Draws Exclusively from `cat` -/

/-- Predicate asserting every bucket of an `IndexedCotsCatalog` contains only parts from `cat`. -/
structure IndexedPartsInCat (cat : List OrderableCotsPart) (ic : IndexedCotsCatalog) : Prop where
  hRes   : ∀ p, p ∈ ic.resistors → p ∈ cat
  hC0g   : ∀ p, p ∈ ic.c0gCaps   → p ∈ cat
  hHf    : ∀ p, p ∈ ic.hfMlccs   → p ∈ cat
  hBulk  : ∀ p, p ∈ ic.bulkMlccs → p ∈ cat
  hInd   : ∀ p, p ∈ ic.inductors → p ∈ cat
  hFuse  : ∀ p, p ∈ ic.fuses     → p ∈ cat
  hTvs   : ∀ p, p ∈ ic.tvsDiodes → p ∈ cat
  hSch   : ∀ p, p ∈ ic.schottkys → p ∈ cat
  hEsd   : ∀ p, p ∈ ic.esdDiodes → p ∈ cat
  hLdo   : ∀ p, p ∈ ic.ldos      → p ∈ cat
  hBuck  : ∀ p, p ∈ ic.syncBucks → p ∈ cat
  hOp    : ∀ p, p ∈ ic.opAmps    → p ∈ cat
  hTmr   : ∀ p, p ∈ ic.timers555 → p ∈ cat
  hLed   : ∀ p, p ∈ ic.greenLeds → p ∈ cat
  hTerm  : ∀ p, p ∈ ic.terms2P   → p ∈ cat
  hGpio  : ∀ p, p ∈ ic.gpios4P   → p ∈ cat

private theorem cg_mem_app_elim {α : Type} (l1 l2 : List α) (x : α) :
    x ∈ l1 ++ l2 → x ∈ l1 ∨ x ∈ l2 := by
  induction l1 with
  | nil => intro h; exact .inr h
  | cons a tl ih =>
    intro h; cases h with
    | head => exact .inl (.head tl)
    | tail _ ht => exact (ih ht).elim (fun h1 => .inl (.tail a h1)) .inr

private theorem cg_mem_filter_mem {α : Type} (p : α → Bool) (xs : List α) (x : α) :
    x ∈ xs.filter p → x ∈ xs := by
  induction xs with
  | nil => intro h; exact nomatch h
  | cons a tl ih =>
    intro h; dsimp only [List.filter] at h
    cases hpa : p a with
    | true =>
      rw [hpa] at h
      cases h with | head => exact .head tl | tail _ ht => exact .tail a (ih ht)
    | false => rw [hpa] at h; exact .tail a (ih h)

private theorem cg_mem_map_inv {α β : Type} (f : α → β) (xs : List α) (y : β) :
    y ∈ xs.map f → ∃ x, x ∈ xs ∧ f x = y := by
  induction xs with
  | nil => intro h; exact nomatch h
  | cons a tl ih =>
    intro h; cases h with
    | head => exact ⟨a, .head tl, rfl⟩
    | tail _ ht => have ⟨x, hx, hfx⟩ := ih ht; exact ⟨x, .tail a hx, hfx⟩

private theorem cg_mem_reverse {α : Type} (xs : List α) (x : α) : x ∈ xs.reverse → x ∈ xs := by
  have hRevAux : ∀ (l acc : List α), x ∈ l.reverseAux acc → x ∈ l ∨ x ∈ acc := by
    intro l; induction l with
    | nil => intro acc h; exact .inr h
    | cons a tl ih =>
      intro acc h
      cases ih (a :: acc) h with
      | inl ht => exact .inl (.tail a ht)
      | inr ha =>
        cases ha with | head => exact .inl (.head tl) | tail _ hacc => exact .inr hacc
  intro h; exact (hRevAux xs [] h).elim (fun h1 => h1) (fun hn => nomatch hn)

private theorem cg_collectValidOptions_mem {α : Type} (xs : List (Option α)) (x : α) :
    x ∈ collectValidOptions xs → some x ∈ xs := by
  induction xs with
  | nil => intro h; exact nomatch h
  | cons o tl ih =>
    cases o with
    | none => intro h; exact .tail none (ih h)
    | some a =>
      intro h; cases h with
      | head => exact .head tl
      | tail _ ht => exact .tail (some a) (ih ht)

private theorem cg_foldr_in_all {α β : Type} {f : α → List β → List β} {xs : List α}
    {init : List β} (P : β → Prop) {b : β}
    (hb : b ∈ xs.foldr f init)
    (hInit : ∀ y, y ∈ init → P y)
    (hStep : ∀ a acc, a ∈ xs → (∀ y, y ∈ acc → P y) → ∀ y, y ∈ f a acc → P y) :
    P b := by
  have hAll : ∀ (ls : List α),
      (∀ a acc, a ∈ ls → (∀ y, y ∈ acc → P y) → ∀ y, y ∈ f a acc → P y) →
      ∀ y, y ∈ ls.foldr f init → P y := by
    intro ls; induction ls with
    | nil => intro _; exact hInit
    | cons a tl ih =>
      intro hs
      exact hs a (tl.foldr f init) (.head tl) (ih (fun x acc hx => hs x acc (.tail a hx)))
  exact hAll xs hStep b hb

private theorem cg_mem_insert_second {α : Type} {a b x : α} {xs : List α}
    (h : x ∈ a :: xs) : x ∈ a :: b :: xs := by
  cases h with | head => exact .head _ | tail _ ht => exact .tail a (.tail b ht)

private theorem pickCheapestPartAux_mem (best : OrderableCotsPart) (xs : List OrderableCotsPart) :
    pickCheapestPartAux best xs ∈ best :: xs := by
  induction xs generalizing best with
  | nil => exact .head []
  | cons p ps ih =>
    unfold pickCheapestPartAux
    split
    · exact .tail best (ih p)
    · exact cg_mem_insert_second (ih best)

private theorem findCheapestCatalogPart_mem (xs : List OrderableCotsPart)
    (pred : OrderableCotsPart → Bool) (p : OrderableCotsPart)
    (h : findCheapestCatalogPart xs pred = some p) : p ∈ xs := by
  unfold findCheapestCatalogPart at h
  cases hf : xs.filter pred with
  | nil => rw [hf] at h; exact nomatch h
  | cons a tl =>
    rw [hf] at h
    have hEq := Option.some.inj h
    have hMemF : p ∈ a :: tl := hEq ▸ pickCheapestPartAux_mem a tl
    exact cg_mem_filter_mem pred xs p (hf ▸ hMemF)

private theorem pickCheapestBasicUnitAux_mem (best : OrderableCotsPart) (xs : List OrderableCotsPart) :
    pickCheapestBasicUnitAux best xs ∈ best :: xs := by
  induction xs generalizing best with
  | nil => exact .head []
  | cons p ps ih =>
    unfold pickCheapestBasicUnitAux
    split
    · exact .tail best (ih p)
    · exact cg_mem_insert_second (ih best)

private theorem pruneSlotSubmodExact_mem (xs : List OrderableCotsPart) (q : OrderableCotsPart)
    (hq : q ∈ pruneSlotSubmodExact xs) : q ∈ xs := by
  unfold pruneSlotSubmodExact at hq
  cases hf : findCheapestBasicPartOpt xs with
  | none => rw [hf] at hq; exact hq
  | some pB =>
    rw [hf] at hq
    cases hq with
    | head =>
      unfold findCheapestBasicPartOpt at hf
      cases hff : xs.filter (fun p => Nat.beq p.feederMicroUsd 0) with
      | nil => rw [hff] at hf; exact nomatch hf
      | cons a tl =>
        rw [hff] at hf
        have hEq := Option.some.inj hf
        exact cg_mem_filter_mem _ xs q (hff ▸ (hEq ▸ pickCheapestBasicUnitAux_mem a tl))
    | tail _ ht => exact cg_mem_filter_mem _ xs q ht

private theorem pruneSubmodPartPairsAux_mem (nA nB : Nat)
    (front xs : List (OrderableCotsPart × OrderableCotsPart))
    (P : OrderableCotsPart × OrderableCotsPart → Prop)
    (hF : ∀ z, z ∈ front → P z) (hX : ∀ z, z ∈ xs → P z) :
    ∀ z, z ∈ pruneSubmodPartPairsAux nA nB front xs → P z := by
  induction xs generalizing front with
  | nil => intro z hz; exact hF z (cg_mem_reverse front z hz)
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    intro z hz; unfold pruneSubmodPartPairsAux at hz
    split at hz
    · exact ih front hF (fun w hw => hX w (.tail _ hw)) z hz
    · apply ih _ _ (fun w hw => hX w (.tail _ hw)) z hz
      intro w hw; cases hw with
      | head => exact hX (a, b) (.head rest)
      | tail _ hwf => exact hF w (cg_mem_filter_mem _ front w hwf)

private theorem pruneSubmodPartTriplesAux_mem
    (front xs : List (OrderableCotsPart × OrderableCotsPart × OrderableCotsPart))
    (P : OrderableCotsPart × OrderableCotsPart × OrderableCotsPart → Prop)
    (hF : ∀ z, z ∈ front → P z) (hX : ∀ z, z ∈ xs → P z) :
    ∀ z, z ∈ pruneSubmodPartTriplesAux front xs → P z := by
  induction xs generalizing front with
  | nil => intro z hz; exact hF z (cg_mem_reverse front z hz)
  | cons abc rest ih =>
    rcases abc with ⟨a, b, c⟩
    intro z hz; unfold pruneSubmodPartTriplesAux at hz
    split at hz
    · exact ih front hF (fun w hw => hX w (.tail _ hw)) z hz
    · apply ih _ _ (fun w hw => hX w (.tail _ hw)) z hz
      intro w hw; cases hw with
      | head => exact hX (a, b, c) (.head rest)
      | tail _ hwf => exact hF w (cg_mem_filter_mem _ front w hwf)

private theorem sortTimerTriplesByFreqDiff_mem (targetHz : Nat)
    (xs : List (Nat × OrderableCotsPart × OrderableCotsPart × OrderableCotsPart))
    (z : Nat × OrderableCotsPart × OrderableCotsPart × OrderableCotsPart) :
    z ∈ sortTimerTriplesByFreqDiff targetHz xs → z ∈ xs := by
  have hIns : ∀ x ys, z ∈ insertTimerTripleByFreqDiff targetHz x ys → z = x ∨ z ∈ ys := by
    intro x ys; induction ys with
    | nil => intro h; cases h with | head => exact .inl rfl | tail _ hn => exact nomatch hn
    | cons y tl ih =>
      intro h; unfold insertTimerTripleByFreqDiff at h
      split at h
      · cases h with | head => exact .inl rfl | tail _ ht => exact .inr ht
      · cases h with
        | head => exact .inr (.head tl)
        | tail _ ht => exact (ih ht).elim .inl (fun hy => .inr (.tail y hy))
  induction xs with
  | nil => intro h; exact nomatch h
  | cons x tl ih =>
    intro h; cases hIns x (sortTimerTriplesByFreqDiff targetHz tl) h with
    | inl hEq => rw [hEq]; exact .head tl
    | inr htl => exact .tail x (ih htl)

/-- Every bucket of `indexCatalogParts cat` is a strict subset of `cat` (`0` axioms). -/
theorem indexCatalogParts_mem_cat (cat : List OrderableCotsPart) :
    IndexedPartsInCat cat (indexCatalogParts cat) := by
  induction cat with
  | nil =>
    exact
      { hRes  := (fun _ h => nomatch h), hC0g  := (fun _ h => nomatch h)
        hHf   := (fun _ h => nomatch h), hBulk := (fun _ h => nomatch h)
        hInd  := (fun _ h => nomatch h), hFuse := (fun _ h => nomatch h)
        hTvs  := (fun _ h => nomatch h), hSch  := (fun _ h => nomatch h)
        hEsd  := (fun _ h => nomatch h), hLdo  := (fun _ h => nomatch h)
        hBuck := (fun _ h => nomatch h), hOp   := (fun _ h => nomatch h)
        hTmr  := (fun _ h => nomatch h), hLed  := (fun _ h => nomatch h)
        hTerm := (fun _ h => nomatch h), hGpio := (fun _ h => nomatch h) }
  | cons p ps ih =>
    have lift : ∀ {xs : List OrderableCotsPart}, (∀ q, q ∈ xs → q ∈ ps) → ∀ q, q ∈ xs → q ∈ p :: ps :=
      fun h q hq => .tail p (h q hq)
    have liftC : ∀ {xs : List OrderableCotsPart}, (∀ q, q ∈ xs → q ∈ ps) → ∀ q, q ∈ p :: xs → q ∈ p :: ps :=
      fun h q hq => by cases hq with | head => exact .head ps | tail _ ht => exact .tail p (h q ht)
    unfold indexCatalogParts
    cases p.category with
    | resistor _ =>
      exact ⟨liftC ih.hRes, lift ih.hC0g, lift ih.hHf, lift ih.hBulk, lift ih.hInd, lift ih.hFuse,
             lift ih.hTvs, lift ih.hSch, lift ih.hEsd, lift ih.hLdo, lift ih.hBuck, lift ih.hOp,
             lift ih.hTmr, lift ih.hLed, lift ih.hTerm, lift ih.hGpio⟩
    | capacitorC0g _ _ =>
      exact ⟨lift ih.hRes, liftC ih.hC0g, lift ih.hHf, lift ih.hBulk, lift ih.hInd, lift ih.hFuse,
             lift ih.hTvs, lift ih.hSch, lift ih.hEsd, lift ih.hLdo, lift ih.hBuck, lift ih.hOp,
             lift ih.hTmr, lift ih.hLed, lift ih.hTerm, lift ih.hGpio⟩
    | capacitorMlccX nf _ _ =>
      dsimp only
      split
      · exact ⟨lift ih.hRes, lift ih.hC0g, lift ih.hHf, liftC ih.hBulk, lift ih.hInd, lift ih.hFuse,
               lift ih.hTvs, lift ih.hSch, lift ih.hEsd, lift ih.hLdo, lift ih.hBuck, lift ih.hOp,
               lift ih.hTmr, lift ih.hLed, lift ih.hTerm, lift ih.hGpio⟩
      · split
        · exact ⟨lift ih.hRes, lift ih.hC0g, liftC ih.hHf, lift ih.hBulk, lift ih.hInd, lift ih.hFuse,
                 lift ih.hTvs, lift ih.hSch, lift ih.hEsd, lift ih.hLdo, lift ih.hBuck, lift ih.hOp,
                 lift ih.hTmr, lift ih.hLed, lift ih.hTerm, lift ih.hGpio⟩
        · exact ⟨lift ih.hRes, lift ih.hC0g, lift ih.hHf, lift ih.hBulk, lift ih.hInd, lift ih.hFuse,
                 lift ih.hTvs, lift ih.hSch, lift ih.hEsd, lift ih.hLdo, lift ih.hBuck, lift ih.hOp,
                 lift ih.hTmr, lift ih.hLed, lift ih.hTerm, lift ih.hGpio⟩
    | powerInductor _ _ _ =>
      exact ⟨lift ih.hRes, lift ih.hC0g, lift ih.hHf, lift ih.hBulk, liftC ih.hInd, lift ih.hFuse,
             lift ih.hTvs, lift ih.hSch, lift ih.hEsd, lift ih.hLdo, lift ih.hBuck, lift ih.hOp,
             lift ih.hTmr, lift ih.hLed, lift ih.hTerm, lift ih.hGpio⟩
    | ptcResetFuse _ _ =>
      exact ⟨lift ih.hRes, lift ih.hC0g, lift ih.hHf, lift ih.hBulk, lift ih.hInd, liftC ih.hFuse,
             lift ih.hTvs, lift ih.hSch, lift ih.hEsd, lift ih.hLdo, lift ih.hBuck, lift ih.hOp,
             lift ih.hTmr, lift ih.hLed, lift ih.hTerm, lift ih.hGpio⟩
    | tvsClampDiode _ _ =>
      exact ⟨lift ih.hRes, lift ih.hC0g, lift ih.hHf, lift ih.hBulk, lift ih.hInd, lift ih.hFuse,
             liftC ih.hTvs, lift ih.hSch, lift ih.hEsd, lift ih.hLdo, lift ih.hBuck, lift ih.hOp,
             lift ih.hTmr, lift ih.hLed, lift ih.hTerm, lift ih.hGpio⟩
    | schottkyDiode _ =>
      exact ⟨lift ih.hRes, lift ih.hC0g, lift ih.hHf, lift ih.hBulk, lift ih.hInd, lift ih.hFuse,
             lift ih.hTvs, liftC ih.hSch, lift ih.hEsd, lift ih.hLdo, lift ih.hBuck, lift ih.hOp,
             lift ih.hTmr, lift ih.hLed, lift ih.hTerm, lift ih.hGpio⟩
    | dualEsdDiode _ =>
      exact ⟨lift ih.hRes, lift ih.hC0g, lift ih.hHf, lift ih.hBulk, lift ih.hInd, lift ih.hFuse,
             lift ih.hTvs, lift ih.hSch, liftC ih.hEsd, lift ih.hLdo, lift ih.hBuck, lift ih.hOp,
             lift ih.hTmr, lift ih.hLed, lift ih.hTerm, lift ih.hGpio⟩
    | ldoFixedReg _ _ _ =>
      exact ⟨lift ih.hRes, lift ih.hC0g, lift ih.hHf, lift ih.hBulk, lift ih.hInd, lift ih.hFuse,
             lift ih.hTvs, lift ih.hSch, lift ih.hEsd, liftC ih.hLdo, lift ih.hBuck, lift ih.hOp,
             lift ih.hTmr, lift ih.hLed, lift ih.hTerm, lift ih.hGpio⟩
    | syncBuckReg _ _ _ _ =>
      exact ⟨lift ih.hRes, lift ih.hC0g, lift ih.hHf, lift ih.hBulk, lift ih.hInd, lift ih.hFuse,
             lift ih.hTvs, lift ih.hSch, lift ih.hEsd, lift ih.hLdo, liftC ih.hBuck, lift ih.hOp,
             lift ih.hTmr, lift ih.hLed, lift ih.hTerm, lift ih.hGpio⟩
    | dualRailOpAmp _ _ =>
      exact ⟨lift ih.hRes, lift ih.hC0g, lift ih.hHf, lift ih.hBulk, lift ih.hInd, lift ih.hFuse,
             lift ih.hTvs, lift ih.hSch, lift ih.hEsd, lift ih.hLdo, lift ih.hBuck, liftC ih.hOp,
             lift ih.hTmr, lift ih.hLed, lift ih.hTerm, lift ih.hGpio⟩
    | cmosTimer555 _ =>
      exact ⟨lift ih.hRes, lift ih.hC0g, lift ih.hHf, lift ih.hBulk, lift ih.hInd, lift ih.hFuse,
             lift ih.hTvs, lift ih.hSch, lift ih.hEsd, lift ih.hLdo, lift ih.hBuck, lift ih.hOp,
             liftC ih.hTmr, lift ih.hLed, lift ih.hTerm, lift ih.hGpio⟩
    | statusLedGreen _ =>
      exact ⟨lift ih.hRes, lift ih.hC0g, lift ih.hHf, lift ih.hBulk, lift ih.hInd, lift ih.hFuse,
             lift ih.hTvs, lift ih.hSch, lift ih.hEsd, lift ih.hLdo, lift ih.hBuck, lift ih.hOp,
             lift ih.hTmr, liftC ih.hLed, lift ih.hTerm, lift ih.hGpio⟩
    | screwTerm2P =>
      exact ⟨lift ih.hRes, lift ih.hC0g, lift ih.hHf, lift ih.hBulk, lift ih.hInd, lift ih.hFuse,
             lift ih.hTvs, lift ih.hSch, lift ih.hEsd, lift ih.hLdo, lift ih.hBuck, lift ih.hOp,
             lift ih.hTmr, lift ih.hLed, liftC ih.hTerm, lift ih.hGpio⟩
    | gpioHeader4P =>
      exact ⟨lift ih.hRes, lift ih.hC0g, lift ih.hHf, lift ih.hBulk, lift ih.hInd, lift ih.hFuse,
             lift ih.hTvs, lift ih.hSch, lift ih.hEsd, lift ih.hLdo, lift ih.hBuck, lift ih.hOp,
             lift ih.hTmr, lift ih.hLed, lift ih.hTerm, liftC ih.hGpio⟩

private theorem cg_mem_list_cons_elim {α : Type} {P : α → Prop} {a : α} {tl : List α}
    (ha : P a) (htl : ∀ x, x ∈ tl → P x) : ∀ x, x ∈ a :: tl → P x := by
  intro x hx; cases hx with | head => exact ha | tail _ ht => exact htl x ht

private theorem cg_mem_nil_elim {α : Type} {P : α → Prop} : ∀ x, x ∈ ([] : List α) → P x :=
  fun _ h => nomatch h

private theorem cg_mem_if_bool {α : Type} {b : Bool} {l1 l2 : List α} {x : α}
    (h : x ∈ if b = true then l1 else l2) : x ∈ l1 ∨ x ∈ l2 := by
  cases b with | true => exact .inl h | false => exact .inr h

private theorem buildDynLdoCandidate_parts_mem {cat : List OrderableCotsPart}
    (req : PowerRegulatorReq)
    (uLdo fPtc dTvs dRev cInBulk cHf rDamp cOutBulk rLed dLed jTerm : OrderableCotsPart)
    (h1 : uLdo ∈ cat) (h2 : fPtc ∈ cat) (h3 : dTvs ∈ cat) (h4 : dRev ∈ cat)
    (h5 : cInBulk ∈ cat) (h6 : cHf ∈ cat) (h7 : rDamp ∈ cat) (h8 : cOutBulk ∈ cat)
    (h9 : rLed ∈ cat) (h10 : dLed ∈ cat) (h11 : jTerm ∈ cat)
    (s : SynthesizedSchematic)
    (hs : buildDynLdoCandidate req uLdo fPtc dTvs dRev cInBulk cHf rDamp cOutBulk rLed dLed jTerm = some s) :
    ∀ c, c ∈ s.components → c.part ∈ cat := by
  unfold buildDynLdoCandidate at hs
  cases hu : uLdo.category with
  | ldoFixedReg vNomMv dropoutMv iqUa =>
    rw [hu] at hs
    cases hf : fPtc.category with
    | ptcResetFuse iHold rColdMohm =>
      rw [hf] at hs; dsimp only at hs
      split at hs; · exact nomatch hs
      split at hs; · exact nomatch hs
      have hEq := Option.some.inj hs
      rw [← hEq]
      exact cg_mem_list_cons_elim h11 (cg_mem_list_cons_elim h2 (cg_mem_list_cons_elim h3
        (cg_mem_list_cons_elim h4 (cg_mem_list_cons_elim h5 (cg_mem_list_cons_elim h6
        (cg_mem_list_cons_elim h1 (cg_mem_list_cons_elim h7 (cg_mem_list_cons_elim h8
        (cg_mem_list_cons_elim h6 (cg_mem_list_cons_elim h9 (cg_mem_list_cons_elim h10
        (cg_mem_list_cons_elim h11 (fun _ h => nomatch h)))))))))))))
    | _ => rw [hf] at hs; exact nomatch hs
  | _ => rw [hu] at hs; exact nomatch hs

private theorem buildDynSyncBuckCandidate_parts_mem {cat : List OrderableCotsPart}
    (req : PowerRegulatorReq)
    (uBuck fPtc dTvs dRev cInBulk cHf lPwr rTop rBot cOutBulk rLed dLed jTerm : OrderableCotsPart)
    (h1 : uBuck ∈ cat) (h2 : fPtc ∈ cat) (h3 : dTvs ∈ cat) (h4 : dRev ∈ cat)
    (h5 : cInBulk ∈ cat) (h6 : cHf ∈ cat) (h7 : lPwr ∈ cat) (h8 : rTop ∈ cat)
    (h9 : rBot ∈ cat) (h10 : cOutBulk ∈ cat) (h11 : rLed ∈ cat) (h12 : dLed ∈ cat) (h13 : jTerm ∈ cat)
    (s : SynthesizedSchematic)
    (hs : buildDynSyncBuckCandidate req uBuck fPtc dTvs dRev cInBulk cHf lPwr rTop rBot cOutBulk rLed dLed jTerm = some s) :
    ∀ c, c ∈ s.components → c.part ∈ cat := by
  have hIfNone : ∀ {α : Type} {b : Bool} {y : Option α} {z : α},
      (if b = true then none else y) = some z → y = some z := by
    intro α b y z h; cases b with | true => exact nomatch h | false => exact h
  unfold buildDynSyncBuckCandidate at hs
  cases hu : uBuck.category with
  | syncBuckReg vRefMv fSwKhz rHiMohm rLoMohm =>
    rw [hu] at hs
    cases hf : fPtc.category with
    | ptcResetFuse iHold rColdMohm =>
      rw [hf] at hs
      cases hl : lPwr.category with
      | powerInductor indNh dcrMohm iSat =>
        rw [hl] at hs; dsimp only at hs
        have hs1 := hIfNone hs
        have hs2 := hIfNone hs1
        have hs3 := hIfNone hs2
        have hEq := Option.some.inj hs3
        rw [← hEq]
        exact cg_mem_list_cons_elim (P := fun c : SynthesizedCompInst => c.part ∈ cat) h13
          (cg_mem_list_cons_elim h2 (cg_mem_list_cons_elim h3
          (cg_mem_list_cons_elim h4 (cg_mem_list_cons_elim h5 (cg_mem_list_cons_elim h6
          (cg_mem_list_cons_elim h1 (cg_mem_list_cons_elim h6 (cg_mem_list_cons_elim h7
          (cg_mem_list_cons_elim h10 (cg_mem_list_cons_elim h10 (cg_mem_list_cons_elim h8
          (cg_mem_list_cons_elim h9 (cg_mem_list_cons_elim h11 (cg_mem_list_cons_elim h12
          (cg_mem_list_cons_elim h13 (fun _ h => nomatch h))))))))))))))))
      | _ => rw [hl] at hs; exact nomatch hs
    | _ => rw [hf] at hs; exact nomatch hs
  | _ => rw [hu] at hs; exact nomatch hs

private theorem buildDynSubLdoPostCandidate_parts_mem {cat : List OrderableCotsPart}
    (req : PowerRegulatorReq)
    (uLdo cHf rDamp cOutBulk jTerm : OrderableCotsPart)
    (h1 : uLdo ∈ cat) (h2 : cHf ∈ cat) (h3 : rDamp ∈ cat) (h4 : cOutBulk ∈ cat) (h5 : jTerm ∈ cat)
    (s : SynthesizedSchematic)
    (hs : buildDynSubLdoPostCandidate req uLdo cHf rDamp cOutBulk jTerm = some s) :
    ∀ c, c ∈ s.components → c.part ∈ cat := by
  unfold buildDynSubLdoPostCandidate at hs
  cases hu : uLdo.category with
  | ldoFixedReg vNomMv dropoutMv iqUa =>
    rw [hu] at hs; dsimp only at hs
    split at hs; · exact nomatch hs
    split at hs; · exact nomatch hs
    split at hs; · exact nomatch hs
    have hEq := Option.some.inj hs
    rw [← hEq]
    exact cg_mem_list_cons_elim h2 (cg_mem_list_cons_elim h1 (cg_mem_list_cons_elim h3
      (cg_mem_list_cons_elim h4 (cg_mem_list_cons_elim h5 (fun _ h => nomatch h)))))
  | _ => rw [hu] at hs; exact nomatch hs

private theorem buildDynAnalogAfeCandidate_parts_mem {cat : List OrderableCotsPart}
    (req : AnalogFilterAfeReq)
    (rMain cMain dEsd cHf cBulk rAcIn : OrderableCotsPart)
    (uOpOpt : Option OrderableCotsPart) (jTerm : OrderableCotsPart)
    (h1 : rMain ∈ cat) (h2 : cMain ∈ cat) (h3 : dEsd ∈ cat) (h4 : cHf ∈ cat)
    (h5 : cBulk ∈ cat) (h6 : rAcIn ∈ cat) (hOp : ∀ u, uOpOpt = some u → u ∈ cat) (h7 : jTerm ∈ cat)
    (s : SynthesizedSchematic)
    (hs : buildDynAnalogAfeCandidate req rMain cMain dEsd cHf cBulk rAcIn uOpOpt jTerm = some s) :
    ∀ c, c ∈ s.components → c.part ∈ cat := by
  have hSkCase : ∀ (uOp : OrderableCotsPart) (hUIn : uOp ∈ cat) (isLp : Bool),
      ∀ c, c ∈ (([ mkInst "J_PWR" jTerm req.vSupplyMv 25 2 [(1, 1), (2, 0)]
                 , mkInst "J_SIG" jTerm req.vSupplyMv 10 2 [(1, 2), (2, 0)]
                 , mkInst "D_ESD" dEsd req.vSupplyMv 5 2 [(1, 0), (2, 1), (3, 2)]
                 , mkInst "C_DEC1" cHf req.vSupplyMv 15 1 [(1, 1), (2, 0)]
                 , mkInst "C_DEC2" cBulk req.vSupplyMv 25 2 [(1, 1), (2, 0)]
                 , mkInst "R_VB1" rMain req.vSupplyMv 1 2 [(1, 1), (2, 3)]
                 , mkInst "R_VB2" rMain req.vSupplyMv 1 2 [(1, 3), (2, 0)]
                 , mkInst "C_VB" cHf req.vSupplyMv 5 1 [(1, 3), (2, 0)]
                 , mkInst "C_CIN" cBulk req.vSupplyMv 5 1 [(1, 2), (2, 5)]
                 , mkInst "R_BIN" rAcIn req.vSupplyMv 1 1 [(1, 5), (2, 4)]
                 , mkInst "U_AFE" uOp req.vSupplyMv 12 45 [(1, 4), (2, 4), (3, 3), (4, 0), (5, 7), (6, 8), (7, 8), (8, 1)] ] ++
                (if isLp = true then
                  [ mkInst "R_SK1" rMain req.vSupplyMv 2 2 [(1, 5), (2, 6)], mkInst "R_SK2" rMain req.vSupplyMv 2 2 [(1, 6), (2, 7)]
                  , mkInst "C_SK1" cMain req.vSupplyMv 2 1 [(1, 6), (2, 8)], mkInst "C_SK2" cMain req.vSupplyMv 2 1 [(1, 7), (2, 4)] ]
                else
                  [ mkInst "C_SK1" cMain req.vSupplyMv 2 1 [(1, 5), (2, 6)], mkInst "C_SK2" cMain req.vSupplyMv 2 1 [(1, 6), (2, 7)]
                  , mkInst "R_SK1" rMain req.vSupplyMv 2 2 [(1, 6), (2, 8)], mkInst "R_SK2" rMain req.vSupplyMv 2 2 [(1, 7), (2, 4)] ])) ++
                [ mkInst "J_OUT" jTerm req.vSupplyMv 15 2 [(1, 8), (2, 0)] ]) → c.part ∈ cat := by
    intro uOp hUIn isLp c hc
    cases cg_mem_app_elim _ _ c hc with
    | inr hOut =>
      exact cg_mem_list_cons_elim (P := fun x : SynthesizedCompInst => x.part ∈ cat) h7 cg_mem_nil_elim c hOut
    | inl hFront =>
      cases cg_mem_app_elim _ _ c hFront with
      | inl hHead =>
        exact cg_mem_list_cons_elim (P := fun x : SynthesizedCompInst => x.part ∈ cat) h7
          (cg_mem_list_cons_elim h7 (cg_mem_list_cons_elim h3
          (cg_mem_list_cons_elim h4 (cg_mem_list_cons_elim h5 (cg_mem_list_cons_elim h1
          (cg_mem_list_cons_elim h1 (cg_mem_list_cons_elim h4 (cg_mem_list_cons_elim h5
          (cg_mem_list_cons_elim h6 (cg_mem_list_cons_elim hUIn cg_mem_nil_elim)))))))))) c hHead
      | inr hSk =>
        cases isLp with
        | true =>
          exact cg_mem_list_cons_elim (P := fun x : SynthesizedCompInst => x.part ∈ cat) h1
            (cg_mem_list_cons_elim h1 (cg_mem_list_cons_elim h2 (cg_mem_list_cons_elim h2 cg_mem_nil_elim))) c hSk
        | false =>
          exact cg_mem_list_cons_elim (P := fun x : SynthesizedCompInst => x.part ∈ cat) h2
            (cg_mem_list_cons_elim h2 (cg_mem_list_cons_elim h1 (cg_mem_list_cons_elim h1 cg_mem_nil_elim))) c hSk
  unfold buildDynAnalogAfeCandidate at hs
  cases hKind : req.afeKind with
  | sallenKeyLowPass2ndOrder =>
    rw [hKind] at hs; dsimp only at hs
    cases hU : uOpOpt with
    | none => rw [hU] at hs; exact nomatch hs
    | some uOp =>
      rw [hU] at hs; dsimp only at hs
      split at hs; · exact nomatch hs
      split at hs; · exact nomatch hs
      have hEq := Option.some.inj hs
      rw [← hEq]; exact hSkCase uOp (hOp uOp hU) _
  | sallenKeyHighPass2ndOrder =>
    rw [hKind] at hs; dsimp only at hs
    cases hU : uOpOpt with
    | none => rw [hU] at hs; exact nomatch hs
    | some uOp =>
      rw [hU] at hs; dsimp only at hs
      split at hs; · exact nomatch hs
      split at hs; · exact nomatch hs
      have hEq := Option.some.inj hs
      rw [← hEq]; exact hSkCase uOp (hOp uOp hU) _
  | passiveTwinTNotch =>
    rw [hKind] at hs; dsimp only at hs
    split at hs; · exact nomatch hs
    split at hs; · exact nomatch hs
    have hEq := Option.some.inj hs
    rw [← hEq]
    exact cg_mem_list_cons_elim h7 (cg_mem_list_cons_elim h3 (cg_mem_list_cons_elim h4
      (cg_mem_list_cons_elim h1 (cg_mem_list_cons_elim h1 (cg_mem_list_cons_elim h2
      (cg_mem_list_cons_elim h2 (cg_mem_list_cons_elim h2 (cg_mem_list_cons_elim h2
      (cg_mem_list_cons_elim h1 (cg_mem_list_cons_elim h1
      (cg_mem_list_cons_elim h7 (fun _ h => nomatch h))))))))))))
  | constantZBridgedT =>
    rw [hKind] at hs; dsimp only at hs
    split at hs; · exact nomatch hs
    split at hs; · exact nomatch hs
    have hEq := Option.some.inj hs
    rw [← hEq]
    exact cg_mem_list_cons_elim h7 (cg_mem_list_cons_elim h3 (cg_mem_list_cons_elim h4
      (cg_mem_list_cons_elim h1 (cg_mem_list_cons_elim h1 (cg_mem_list_cons_elim h1
      (cg_mem_list_cons_elim h1 (cg_mem_list_cons_elim h1
      (cg_mem_list_cons_elim h7 (fun _ h => nomatch h)))))))))

private theorem buildDynTimerChannelCoreCandidate_parts_mem {cat : List OrderableCotsPart}
    (vddMaxMv : Nat) (req : DigitalTimerIoReq)
    (u555 rPor rA rB cT cCont cDec dEsd jTerm jGpio : OrderableCotsPart)
    (h1 : u555 ∈ cat) (h2 : rPor ∈ cat) (h3 : rA ∈ cat) (h4 : rB ∈ cat) (h5 : cT ∈ cat)
    (h6 : cCont ∈ cat) (h7 : cDec ∈ cat) (h8 : dEsd ∈ cat) (h9 : jTerm ∈ cat) (h10 : jGpio ∈ cat)
    (s : SynthesizedSchematic)
    (hs : buildDynTimerChannelCoreCandidate vddMaxMv req u555 rPor rA rB cT cCont cDec dEsd jTerm jGpio = some s) :
    ∀ c, c ∈ s.components → c.part ∈ cat := by
  unfold buildDynTimerChannelCoreCandidate at hs
  dsimp only at hs
  split at hs; · exact nomatch hs
  split at hs; · exact nomatch hs
  have hEq := Option.some.inj hs
  rw [← hEq]
  exact cg_mem_list_cons_elim h9 (cg_mem_list_cons_elim h7 (cg_mem_list_cons_elim h2
    (cg_mem_list_cons_elim h3 (cg_mem_list_cons_elim h4 (cg_mem_list_cons_elim h5
    (cg_mem_list_cons_elim h6 (cg_mem_list_cons_elim h1 (cg_mem_list_cons_elim h8
    (cg_mem_list_cons_elim h10 (fun _ h => nomatch h))))))))))

theorem enumerateIndexedPowerCandidates_parts_mem {cat : List OrderableCotsPart}
    {ic : IndexedCotsCatalog} (hIc : IndexedPartsInCat cat ic) (req : PowerRegulatorReq) :
    ∀ s, s ∈ enumerateIndexedPowerCandidates ic req → ∀ c, c ∈ s.components → c.part ∈ cat := by
  let PS : SynthesizedSchematic → Prop := fun x => ∀ c, c ∈ x.components → c.part ∈ cat
  let PO : Option SynthesizedSchematic → Prop := fun o => ∀ z, o = some z → PS z
  let PP : OrderableCotsPart × OrderableCotsPart → Prop := fun w => w.1 ∈ cat ∧ w.2 ∈ cat
  intro s hs
  unfold enumerateIndexedPowerCandidates at hs
  dsimp only at hs
  cases cg_mem_app_elim _ _ s hs with
  | inl hLdo =>
    refine cg_foldr_in_all PS hLdo (fun _ h => nomatch h) ?_
    intro dTvs accT hTvs hAccT y hy
    refine cg_foldr_in_all PS hy hAccT ?_
    intro dRev accRv hRev hAccRv y hy
    refine cg_foldr_in_all PS hy hAccRv ?_
    intro dLed accLd hLed hAccLd y hy
    refine cg_foldr_in_all PS hy hAccLd ?_
    intro jTerm accTm hTerm hAccTm y hy
    refine cg_foldr_in_all PS hy hAccTm ?_
    intro cHf accHf hHf hAccHf y hy
    refine cg_foldr_in_all PS hy hAccHf ?_
    intro cInBulk accCi hCi hAccCi y hy
    refine cg_foldr_in_all PS hy hAccCi ?_
    intro rLed accRl hRl hAccRl y hy
    refine cg_foldr_in_all PS hy hAccRl ?_
    intro rDamp accRd hRd hAccRd x hx
    cases cg_mem_app_elim _ _ x hx with
    | inr hTail => exact hAccRd x hTail
    | inl hxHere =>
      have hxOpt := cg_collectValidOptions_mem _ x hxHere
      refine cg_foldr_in_all PO hxOpt (fun _ h => nomatch h) ?_ x rfl
      intro uLdo acc1 hU hAcc1 o ho
      cases huCat : uLdo.category with
      | ldoFixedReg vNomMv dropoutMv iqUa =>
        rw [huCat] at ho; dsimp only at ho
        split at ho; · exact hAcc1 o ho
        split at ho; · exact hAcc1 o ho
        cases hTh : (Nat.ble (req.tAmbMaxC * 1000 +
            (((if req.vInMaxMv > 300 then req.vInMaxMv - 300 else req.vInMaxMv) -
              (vNomMv * (1000 - uLdo.tolPermille)) / 1000) *
             (req.iLoadMaxMa +
              (if (vNomMv * (1000 + uLdo.tolPermille) + 999) / 1000 > 2100 then
                ((vNomMv * (1000 + uLdo.tolPermille) + 999) / 1000 - 2100) / (resistorMilliOhm rLed / 1000) + 1
               else 1)) / 1000 + 10) * uLdo.rThetaJaCPerW) 125000 &&
          Nat.ble (4 * (((if req.vInMaxMv > 300 then req.vInMaxMv - 300 else req.vInMaxMv) -
              (vNomMv * (1000 - uLdo.tolPermille)) / 1000) *
             (req.iLoadMaxMa +
              (if (vNomMv * (1000 + uLdo.tolPermille) + 999) / 1000 > 2100 then
                ((vNomMv * (1000 + uLdo.tolPermille) + 999) / 1000 - 2100) / (resistorMilliOhm rLed / 1000) + 1
               else 1)) / 1000 + 10)) (3 * uLdo.pMaxMw) &&
          Nat.ble (5 * (req.iLoadMaxMa +
              (if (vNomMv * (1000 + uLdo.tolPermille) + 999) / 1000 > 2100 then
                ((vNomMv * (1000 + uLdo.tolPermille) + 999) / 1000 - 2100) / (resistorMilliOhm rLed / 1000) + 1
               else 1))) (4 * uLdo.iMaxMa) &&
          Nat.ble (5 * (if req.vInMaxMv > 300 then req.vInMaxMv - 300 else req.vInMaxMv)) (4 * uLdo.vMaxMv)) with
        | false => rw [hTh] at ho; exact hAcc1 o ho
        | true =>
        rw [hTh] at ho
        refine cg_foldr_in_all PO ho hAcc1 ?_
        intro fPtc acc2 hF hAcc2 o ho
        cases hfCat : fPtc.category with
        | ptcResetFuse iHold rColdMohm =>
          rw [hfCat] at ho; dsimp only at ho
          cases cg_mem_if_bool ho with
          | inl hAcc => exact hAcc2 o hAcc
          | inr ho' =>
          refine cg_foldr_in_all PO ho' hAcc2 ?_
          intro cOut acc3 hCo hAcc3 o ho
          cases ho with
          | head =>
            intro z hz
            exact buildDynLdoCandidate_parts_mem req uLdo fPtc dTvs dRev cInBulk cHf rDamp cOut rLed dLed jTerm
              (hIc.hLdo _ hU)
              (hIc.hFuse _ (cg_mem_filter_mem _ _ _ (pruneSlotSubmodExact_mem _ _ hF)))
              (hIc.hTvs _ (pruneSlotSubmodExact_mem _ _ hTvs))
              (hIc.hSch _ (pruneSlotSubmodExact_mem _ _ hRev))
              (hIc.hBulk _ (cg_mem_filter_mem _ _ _ (pruneSlotSubmodExact_mem _ _ hCi)))
              (hIc.hHf _ (pruneSlotSubmodExact_mem _ _ hHf))
              (hIc.hRes _ (cg_mem_filter_mem _ _ _ (pruneSlotSubmodExact_mem _ _ hRd)))
              (hIc.hBulk _ (cg_mem_filter_mem _ _ _ (cg_mem_filter_mem _ _ _ (pruneSlotSubmodExact_mem _ _ hCo))))
              (hIc.hRes _ (cg_mem_filter_mem _ _ _ (pruneSlotSubmodExact_mem _ _ hRl)))
              (hIc.hLed _ (pruneSlotSubmodExact_mem _ _ hLed))
              (hIc.hTerm _ (pruneSlotSubmodExact_mem _ _ hTerm)) z hz
          | tail _ ht => exact hAcc3 o ht
        | _ => rw [hfCat] at ho; exact hAcc2 o ho
      | _ => rw [huCat] at ho; exact hAcc1 o ho
  | inr hBuck =>
    cases hSkip : ((if req.vInMinMv > 520 then req.vInMinMv - 520 else 0) < 4500 ||
                   (if req.vInMinMv > 520 then req.vInMinMv - 520 else 0) < req.vOutTargetMv + 1200) with
    | true => rw [hSkip] at hBuck; exact nomatch hBuck
    | false =>
    rw [hSkip] at hBuck
    refine cg_foldr_in_all PS hBuck (fun _ h => nomatch h) ?_
    intro dTvs accT hTvs hAccT y hy
    refine cg_foldr_in_all PS hy hAccT ?_
    intro dRev accRv hRev hAccRv y hy
    refine cg_foldr_in_all PS hy hAccRv ?_
    intro dLed accLd hLed hAccLd y hy
    refine cg_foldr_in_all PS hy hAccLd ?_
    intro jTerm accTm hTerm hAccTm y hy
    refine cg_foldr_in_all PS hy hAccTm ?_
    intro cHf accHf hHf hAccHf y hy
    refine cg_foldr_in_all PS hy hAccHf ?_
    intro cInBulk accCi hCi hAccCi y hy
    refine cg_foldr_in_all PS hy hAccCi ?_
    intro rLed accRl hRl hAccRl x hx
    cases cg_mem_app_elim _ _ x hx with
    | inr hTail => exact hAccRl x hTail
    | inl hxHere =>
      have hxOpt := cg_collectValidOptions_mem _ x hxHere
      refine cg_foldr_in_all PO hxOpt (fun _ h => nomatch h) ?_ x rfl
      intro uBuck accB hU hAccB o ho
      cases huCat : uBuck.category with
      | syncBuckReg vRefMv fSwKhz rHiMohm rLoMohm =>
        rw [huCat] at ho; dsimp only at ho
        refine cg_foldr_in_all PO ho hAccB ?_
        intro fPtc accF hF hAccF o ho
        refine cg_foldr_in_all PO ho hAccF ?_
        intro lPwr accL hL hAccL o ho
        refine cg_foldr_in_all PO ho hAccL ?_
        intro cOut accC hCo hAccC o ho
        refine cg_foldr_in_all PO ho hAccC ?_
        intro rtrb accP hPair hAccP o ho
        rcases rtrb with ⟨rt, rb⟩
        have hPairCat : PP (rt, rb) := by
          refine pruneSubmodPartPairsAux_mem 1 1 [] _ PP (fun _ h => nomatch h) (fun z hz => ?_) (rt, rb) hPair
          refine cg_foldr_in_all PP hz (fun _ h => nomatch h) ?_
          intro rt0 accRt hRt0 hAccRt w hw
          split at hw; · exact hAccRt w hw
          refine cg_foldr_in_all PP hw hAccRt ?_
          intro rb0 accRb hRb0 hAccRb w hw
          split at hw; · exact hAccRb w hw
          split at hw
          · cases hw with
            | head => exact ⟨hIc.hRes rt0 hRt0, hIc.hRes rb0 (cg_mem_filter_mem _ _ rb0 hRb0)⟩
            | tail _ ht => exact hAccRb w ht
          · exact hAccRb w hw
        cases ho with
        | head =>
          intro z hz
          exact buildDynSyncBuckCandidate_parts_mem req uBuck fPtc dTvs dRev cInBulk cHf lPwr rt rb cOut rLed dLed jTerm
            (hIc.hBuck _ hU)
            (hIc.hFuse _ (cg_mem_filter_mem _ _ _ (pruneSlotSubmodExact_mem _ _ hF)))
            (hIc.hTvs _ (pruneSlotSubmodExact_mem _ _ hTvs))
            (hIc.hSch _ (pruneSlotSubmodExact_mem _ _ hRev))
            (hIc.hBulk _ (cg_mem_filter_mem _ _ _ (pruneSlotSubmodExact_mem _ _ hCi)))
            (hIc.hHf _ (pruneSlotSubmodExact_mem _ _ hHf))
            (hIc.hInd _ (cg_mem_filter_mem _ _ _ (pruneSlotSubmodExact_mem _ _ hL)))
            hPairCat.1 hPairCat.2
            (hIc.hBulk _ (cg_mem_filter_mem _ _ _ (cg_mem_filter_mem _ _ _ (pruneSlotSubmodExact_mem _ _ hCo))))
            (hIc.hRes _ (cg_mem_filter_mem _ _ _ (pruneSlotSubmodExact_mem _ _ hRl)))
            (hIc.hLed _ (pruneSlotSubmodExact_mem _ _ hLed))
            (hIc.hTerm _ (pruneSlotSubmodExact_mem _ _ hTerm)) z hz
        | tail _ ht => exact hAccP o ht
      | _ => rw [huCat] at ho; exact hAccB o ho

theorem enumerateIndexedSubLdoPostCandidates_parts_mem {cat : List OrderableCotsPart}
    {ic : IndexedCotsCatalog} (hIc : IndexedPartsInCat cat ic) (req : PowerRegulatorReq) :
    ∀ s, s ∈ enumerateIndexedSubLdoPostCandidates ic req → ∀ c, c ∈ s.components → c.part ∈ cat := by
  let PS : SynthesizedSchematic → Prop := fun x => ∀ c, c ∈ x.components → c.part ∈ cat
  intro s hs
  unfold enumerateIndexedSubLdoPostCandidates at hs
  dsimp only at hs
  refine cg_foldr_in_all PS hs (fun _ h => nomatch h) ?_
  intro jTerm accTm hTerm hAccTm y hy
  refine cg_foldr_in_all PS hy hAccTm ?_
  intro cHf accHf hHf hAccHf y hy
  refine cg_foldr_in_all PS hy hAccHf ?_
  intro rDamp accRd hRd hAccRd y hy
  refine cg_foldr_in_all PS hy hAccRd ?_
  intro cOutBulk accCo hCo hAccCo x hx
  cases cg_mem_app_elim _ _ x hx with
  | inr hTail => exact hAccCo x hTail
  | inl hxHere =>
    have ⟨uLdo, hU, hEq⟩ := cg_mem_map_inv _ _ (some x) (cg_collectValidOptions_mem _ x hxHere)
    exact buildDynSubLdoPostCandidate_parts_mem req uLdo cHf rDamp cOutBulk jTerm
      (hIc.hLdo _ (cg_mem_filter_mem _ _ _ (pruneSlotSubmodExact_mem _ _ hU)))
      (hIc.hHf _ (pruneSlotSubmodExact_mem _ _ hHf))
      (hIc.hRes _ (cg_mem_filter_mem _ _ _ (pruneSlotSubmodExact_mem _ _ hRd)))
      (hIc.hBulk _ (cg_mem_filter_mem _ _ _ (pruneSlotSubmodExact_mem _ _ hCo)))
      (hIc.hTerm _ (pruneSlotSubmodExact_mem _ _ hTerm)) x hEq

theorem enumerateIndexedAnalogAfeCandidates_parts_mem {cat : List OrderableCotsPart}
    {ic : IndexedCotsCatalog} (hIc : IndexedPartsInCat cat ic) (req : AnalogFilterAfeReq) :
    ∀ s, s ∈ enumerateIndexedAnalogAfeCandidates ic req → ∀ c, c ∈ s.components → c.part ∈ cat := by
  let PP : OrderableCotsPart × OrderableCotsPart → Prop := fun w => w.1 ∈ cat ∧ w.2 ∈ cat
  intro s hs
  unfold enumerateIndexedAnalogAfeCandidates at hs
  dsimp only at hs
  cases hEsd : cheapestInBucket ic.esdDiodes with
  | none => rw [hEsd] at hs; exact nomatch hs
  | some dEsd =>
    rw [hEsd] at hs
    cases hTerm : cheapestInBucket ic.terms2P with
    | none => rw [hTerm] at hs; exact nomatch hs
    | some jTerm =>
      rw [hTerm] at hs
      cases hHf : cheapestInBucket ic.hfMlccs with
      | none => rw [hHf] at hs; exact nomatch hs
      | some cHf =>
        rw [hHf] at hs
        cases hBulk : cheapestInBucket ic.bulkMlccs with
        | none => rw [hBulk] at hs; exact nomatch hs
        | some cBulk =>
          rw [hBulk] at hs
          cases hAc : findCheapestCatalogPart ic.resistors (fun p => Nat.ble 47000 (resistorMilliOhm p / 1000)) with
          | none => rw [hAc] at hs; exact nomatch hs
          | some rAcIn =>
            rw [hAc] at hs; dsimp only at hs
            have hD := hIc.hEsd dEsd (findCheapestCatalogPart_mem _ _ dEsd hEsd)
            have hT := hIc.hTerm jTerm (findCheapestCatalogPart_mem _ _ jTerm hTerm)
            have hH := hIc.hHf cHf (findCheapestCatalogPart_mem _ _ cHf hHf)
            have hB := hIc.hBulk cBulk (findCheapestCatalogPart_mem _ _ cBulk hBulk)
            have hA := hIc.hRes rAcIn (findCheapestCatalogPart_mem _ _ rAcIn hAc)
            have hOp : ∀ u, findCheapestCatalogPart ic.opAmps (fun p => Nat.ble (5 * req.vSupplyMv) (4 * p.vMaxMv)) = some u → u ∈ cat :=
              fun u hu => hIc.hOp u (findCheapestCatalogPart_mem _ _ u hu)
            cases hKind : req.afeKind with
            | sallenKeyLowPass2ndOrder =>
              rw [hKind] at hs; dsimp only at hs
              have ⟨⟨r, c⟩, hPair, hEq⟩ := cg_mem_map_inv _ _ (some s) (cg_collectValidOptions_mem _ s hs)
              have ⟨hr, hc⟩ : PP (r, c) := by
                refine pruneSubmodPartPairsAux_mem _ _ [] _ PP (fun _ h => nomatch h) (fun z hz => ?_) (r, c) hPair
                refine cg_foldr_in_all PP hz (fun _ h => nomatch h) ?_
                intro r0 accR hR0 hAccR w hw
                refine cg_foldr_in_all PP hw hAccR ?_
                intro c0 accC hC0 hAccC w hw
                split at hw; · exact hAccC w hw
                split at hw; · exact hAccC w hw
                split at hw; · exact hAccC w hw
                split at hw
                · cases hw with
                  | head => exact ⟨hIc.hRes r0 (cg_mem_filter_mem _ _ r0 hR0), hIc.hC0g c0 hC0⟩
                  | tail _ ht => exact hAccC w ht
                · exact hAccC w hw
              exact buildDynAnalogAfeCandidate_parts_mem req r c dEsd cHf cBulk rAcIn _ jTerm hr hc hD hH hB hA hOp hT s hEq
            | sallenKeyHighPass2ndOrder =>
              rw [hKind] at hs; dsimp only at hs
              have ⟨⟨r, c⟩, hPair, hEq⟩ := cg_mem_map_inv _ _ (some s) (cg_collectValidOptions_mem _ s hs)
              have ⟨hr, hc⟩ : PP (r, c) := by
                refine pruneSubmodPartPairsAux_mem _ _ [] _ PP (fun _ h => nomatch h) (fun z hz => ?_) (r, c) hPair
                refine cg_foldr_in_all PP hz (fun _ h => nomatch h) ?_
                intro r0 accR hR0 hAccR w hw
                refine cg_foldr_in_all PP hw hAccR ?_
                intro c0 accC hC0 hAccC w hw
                split at hw; · exact hAccC w hw
                split at hw; · exact hAccC w hw
                split at hw; · exact hAccC w hw
                split at hw
                · cases hw with
                  | head => exact ⟨hIc.hRes r0 (cg_mem_filter_mem _ _ r0 hR0), hIc.hC0g c0 hC0⟩
                  | tail _ ht => exact hAccC w ht
                · exact hAccC w hw
              exact buildDynAnalogAfeCandidate_parts_mem req r c dEsd cHf cBulk rAcIn _ jTerm hr hc hD hH hB hA hOp hT s hEq
            | passiveTwinTNotch =>
              rw [hKind] at hs; dsimp only at hs
              have ⟨⟨r, c⟩, hPair, hEq⟩ := cg_mem_map_inv _ _ (some s) (cg_collectValidOptions_mem _ s hs)
              have ⟨hr, hc⟩ : PP (r, c) := by
                refine pruneSubmodPartPairsAux_mem _ _ [] _ PP (fun _ h => nomatch h) (fun z hz => ?_) (r, c) hPair
                refine cg_foldr_in_all PP hz (fun _ h => nomatch h) ?_
                intro r0 accR hR0 hAccR w hw
                refine cg_foldr_in_all PP hw hAccR ?_
                intro c0 accC hC0 hAccC w hw
                split at hw; · exact hAccC w hw
                split at hw; · exact hAccC w hw
                split at hw; · exact hAccC w hw
                split at hw
                · cases hw with
                  | head => exact ⟨hIc.hRes r0 (cg_mem_filter_mem _ _ r0 hR0), hIc.hC0g c0 hC0⟩
                  | tail _ ht => exact hAccC w ht
                · exact hAccC w hw
              exact buildDynAnalogAfeCandidate_parts_mem req r c dEsd cHf cBulk rAcIn _ jTerm hr hc hD hH hB hA hOp hT s hEq
            | constantZBridgedT =>
              rw [hKind] at hs; dsimp only at hs
              cases hc0 : ic.c0gCaps with
              | nil => rw [hc0] at hs; exact nomatch hs
              | cons c0 cs0 =>
                rw [hc0] at hs; dsimp only at hs
                have ⟨⟨r, c⟩, hPair, hEq⟩ := cg_mem_map_inv _ _ (some s) (cg_collectValidOptions_mem _ s hs)
                have ⟨hr, hc⟩ : PP (r, c) := by
                  refine pruneSubmodPartPairsAux_mem 5 0 [] _ PP (fun _ h => nomatch h) (fun z hz => ?_) (r, c) hPair
                  have ⟨r0, hr0, hEqZ⟩ := cg_mem_map_inv _ _ z hz
                  rw [← hEqZ]
                  exact ⟨hIc.hRes r0 (cg_mem_filter_mem _ _ r0 hr0), hIc.hC0g c0 (hc0 ▸ .head cs0)⟩
                exact buildDynAnalogAfeCandidate_parts_mem req r c dEsd cHf cBulk rAcIn _ jTerm hr hc hD hH hB hA hOp hT s hEq

theorem enumerateIndexedTimerChannelCores_parts_mem {cat : List OrderableCotsPart}
    {ic : IndexedCotsCatalog} (hIc : IndexedPartsInCat cat ic)
    (vddMaxMv : Nat) (req : DigitalTimerIoReq) :
    ∀ s, s ∈ enumerateIndexedTimerChannelCores ic vddMaxMv req → ∀ c, c ∈ s.components → c.part ∈ cat := by
  let PT : Nat × OrderableCotsPart × OrderableCotsPart × OrderableCotsPart → Prop :=
    fun q => q.2.1 ∈ cat ∧ q.2.2.1 ∈ cat ∧ q.2.2.2 ∈ cat
  intro s hs
  unfold enumerateIndexedTimerChannelCores at hs
  dsimp only at hs
  cases hU : findCheapestCatalogPart ic.timers555 (fun p => Nat.ble (5 * vddMaxMv) (4 * p.vMaxMv)) with
  | none => rw [hU] at hs; exact nomatch hs
  | some u555 =>
    rw [hU] at hs
    cases hPor : findCheapestCatalogPart ic.resistors (fun p => let r := resistorMilliOhm p / 1000; Nat.ble 4700 r && Nat.ble r 47000) with
    | none => rw [hPor] at hs; exact nomatch hs
    | some rPor =>
      rw [hPor] at hs
      cases hCont : findCheapestCatalogPart ic.c0gCaps (fun p => Nat.ble 4700 (effectiveCapacitancePf p vddMaxMv)) with
      | none => rw [hCont] at hs; exact nomatch hs
      | some cCont =>
        rw [hCont] at hs
        cases hDec : cheapestInBucket ic.hfMlccs with
        | none => rw [hDec] at hs; exact nomatch hs
        | some cDec =>
          rw [hDec] at hs
          cases hEsd : cheapestInBucket ic.esdDiodes with
          | none => rw [hEsd] at hs; exact nomatch hs
          | some dEsd =>
            rw [hEsd] at hs
            cases hTerm : cheapestInBucket ic.terms2P with
            | none => rw [hTerm] at hs; exact nomatch hs
            | some jTerm =>
              rw [hTerm] at hs
              cases hGpio : cheapestInBucket ic.gpios4P with
              | none => rw [hGpio] at hs; exact nomatch hs
              | some jGpio =>
                rw [hGpio] at hs; dsimp only at hs
                have ⟨⟨rA, rB, cT⟩, hTrip, hEq⟩ := cg_mem_map_inv _ _ (some s) (cg_collectValidOptions_mem _ s hs)
                have ⟨hA, hB, hC⟩ : rA ∈ cat ∧ rB ∈ cat ∧ cT ∈ cat := by
                  refine pruneSubmodPartTriplesAux_mem [] _
                    (fun w => w.1 ∈ cat ∧ w.2.1 ∈ cat ∧ w.2.2 ∈ cat)
                    (fun _ h => nomatch h) (fun w hw => ?_) (rA, rB, cT) hTrip
                  have ⟨z, hzS, hzEq⟩ := cg_mem_map_inv _ _ w hw
                  rw [← hzEq]
                  have hzRaw := sortTimerTriplesByFreqDiff_mem req.fClockHz _ z hzS
                  refine cg_foldr_in_all PT hzRaw (fun _ h => nomatch h) ?_
                  intro rA0 accA hRA0 hAccA q hq
                  refine cg_foldr_in_all PT hq hAccA ?_
                  intro rB0 accB hRB0 hAccB q hq
                  refine cg_foldr_in_all PT hq hAccB ?_
                  intro cT0 accC hCT0 hAccC q hq
                  split at hq; · exact hAccC q hq
                  split at hq
                  · cases hq with
                    | head =>
                      exact ⟨hIc.hRes rA0 (cg_mem_filter_mem _ _ rA0 hRA0),
                             hIc.hRes rB0 (cg_mem_filter_mem _ _ rB0 hRB0),
                             hIc.hC0g cT0 hCT0⟩
                    | tail _ ht => exact hAccC q ht
                  · exact hAccC q hq
                exact buildDynTimerChannelCoreCandidate_parts_mem vddMaxMv req u555 rPor rA rB cT cCont cDec dEsd jTerm jGpio
                  (hIc.hTmr u555 (findCheapestCatalogPart_mem _ _ u555 hU))
                  (hIc.hRes rPor (findCheapestCatalogPart_mem _ _ rPor hPor))
                  hA hB hC
                  (hIc.hC0g cCont (findCheapestCatalogPart_mem _ _ cCont hCont))
                  (hIc.hHf cDec (findCheapestCatalogPart_mem _ _ cDec hDec))
                  (hIc.hEsd dEsd (findCheapestCatalogPart_mem _ _ dEsd hEsd))
                  (hIc.hTerm jTerm (findCheapestCatalogPart_mem _ _ jTerm hTerm))
                  (hIc.hGpio jGpio (findCheapestCatalogPart_mem _ _ jGpio hGpio)) s hEq

end TurnkeyPcba

end AxiomaticCircuits
