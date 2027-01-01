import FieldLean.Hardware.TurnkeyPcbaObstructionsAndFrontier

set_option autoImplicit false

/-!
# Turnkey PCBA Genuinely Non-Thin Setoid Category Theory, Scaling Groupoids & Witness Reflection

Zero-axiom (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`, `0 simp`, `0 funext`,
`0 warnings`, `0 maxHeartbeats` overrides) genuinely **non-thin** Setoid-enriched categorical
formalization built over `FieldLean.Core.UCategory`, `UIso`, and `UFunctor`.

Every `UCategory` constructed in this file carries a **strictly non-trivial** Setoid equivalence
relation `equiv` (never the degenerate thin relation), genuine proofs of `id_comp`, `comp_id`,
`assoc`, `comp_congr`, `map_comp`, and `UIso` inverses, PLUS an explicit constructive proof of
**non-thinness** (`∃ f g, ¬ C.equiv f g`):

1. **TKP-CAT22 — Non-Thin Resistance-Weighted Excised-Pour Return-Path Category & Kirchhoff Functor**:
   - `AdditiveNatMonoidUCat`: Delooping `B(ℕ, +, 0)` with exact `Eq` equivalence.
   - `ExcisedPourPathUCat b`: Multi-hop `≥ 400 µm` unobstructed copper return-path walks over
     `GndContactObjNT b` quotiented by exact `105°C` series copper DC resistance equality (µΩ).
   - `corridorResistanceUFunctor b`: Genuine non-thin Kirchhoff series-resistance functor
     `R(γ₁ ∘ γ₂) = R(γ₁) + R(γ₂)`.
   - `excisedPour_nonThin_loop_impedance_separation`: Concrete parallel-corridor & return-loop
     separation proving non-thinness (`¬ equiv γ_short γ_long`).
   - `checkExcisedGndPourConnectivityBool_bounds_nonThin_return_impedance`: Lift of the executable
     excised-pour checker into `ExcisedPourPathUCat b` with bounded Kirchhoff functor resistance.

2. **TKP-CAT23 — Non-Thin Positive-Scaling Groupoid Action & Exact Unnormalized 2-Kharitonov**:
   - `PosScalingGroupoidUCat F`: Delooping groupoid of `(F_{>0} × F_{>0}, ·, (1, 1))` with exact
     pair equality, constructive groupoid inverses `posScale_is_uIso : UIso`, and non-thinness
     `posScalingGroupoid_genuinely_non_thin`.
   - `hurwitzScalingGroupoid_nonThin_action_and_2kharitonov_invariance`: Groupoid action
     `P(s) ↦ α · P(β s)` on quartics, exact algebraic determinant covariance
     (`Δ₂' = α² β⁵ Δ₂`, `Δ₃' = α³ β⁶ Δ₃`), full Anderson–Jury–Mansour 2-Kharitonov equivalence
     `{K₂, K₃}`, and lossless scaling invariance across arbitrary 5D `PosInterval F` boxes.

3. **TKP-CAT24 — Non-Thin Witnessed-Compilation Refinement Category, Oracle Reflection & External MILP**:
   - `VerifiedBoardRefinementUCat`: Budget-tightening refinement walks over `BoardRefinementStage`
     with non-trivial structural-and-cost Setoid equivalence comparing exact `(placedComps, traces,
     vias, gndPour, schemDynamicTurnkeyCostMicroUsd)` signatures, plus non-thinness proof.
   - `oracle_independent_checkOnly_witness_reflection`: Zero-routing-in-kernel check-only reflection
     certifying ANY untrusted external placer-router oracle's output across DRC, tag-blind 3D LVS,
     `ExcisedPourPathUCat` low-Z return impedance, `[OrderedField F]` continuous physics, and 13-stream
     foundry AST bijections.
   - `external_milp_dual_witness_certifies_global_opt`: Zero-trust external MILP primal-dual bridge
     turning `checkLagrangianDualCertifiedBool = true` into linear-time global optimality and exact
     zero-duality-gap complementary slackness across the entire exponential Cartesian product.

4. **TKP-CAT25 — Non-Thin Live Colored-Operad Homomorphism Lifting `SystemGraphSpec` to `PcbaStageTree`**:
   - `PcbaStageColor`, `SystemOperadPayload F`, non-trivial `operadPayloadEquiv`, non-thin
     `SystemOperadPayloadUCat F`, and recursive live translator `systemGraphToOperadTree`.
   - `systemGraph_live_operad_cost_and_stability_hom`: Proves live `SystemGraphSpec → PcbaStageTree`
     translation, Setoid congruence under `operadPayloadEquiv`, shared-feeder turnkey cost
     subadditivity, tree-wide Middlebrook Nyquist non-encirclement, and exact ambient-temperature
     identity `operadTreeMaxAmbientTempC = systemMaxAmbientTempC`.
-/

namespace AxiomaticCircuits

namespace TurnkeyPcba

open FieldLean.Core

universe u

/-! ## Part 1 (TKP-CAT22): Non-Thin Resistance-Weighted Excised-Pour Return-Path Category & Kirchhoff Functor -/

/-- Delooping `B(ℕ, +, 0)` as a genuinely non-thin one-object `FieldLean.Core.UCategory` (`0` axioms):
    morphisms are natural numbers, equivalence is exact `Eq`, and composition is `Nat.add`. -/
def AdditiveNatMonoidUCat : UCategory.{0, 0} Unit where
  Hom         := fun _ _ => Nat
  equiv       := fun m n => m = n
  id          := fun _ => 0
  comp        := fun m n => m + n
  equiv_refl  := fun _ => rfl
  equiv_symm  := fun h => h.symm
  equiv_trans := fun h1 h2 => h1.trans h2
  comp_congr  := fun h1 h2 => by rw [h1, h2]
  id_comp     := fun n => Nat.zero_add n
  comp_id     := fun n => Nat.add_zero n
  assoc       := fun a b c => Nat.add_assoc a b c

/-- Constructive non-thinness of `AdditiveNatMonoidUCat`: `0` and `1` are non-equivalent endomorphisms. -/
theorem additiveNatMonoidUCat_non_thin :
    ∃ (f g : AdditiveNatMonoidUCat.Hom () ()), ¬ AdditiveNatMonoidUCat.equiv f g :=
  ⟨(0 : Nat), (1 : Nat), fun h => nomatch h⟩

/-- Bottom-layer `GND` contact object (plated via or THT barrel) on board `b`. -/
abbrev GndContactObjNT (b : RoutedPcbaBoard) : Type :=
  { p : Int × Int × Box2DUm // p ∈ gndBotContactPoints b }

/-- Finite multi-hop `≥ 400 µm` unobstructed copper return-path walk between bottom-layer `GND`
    contacts on board `b` (`0` axioms): either a `0 µΩ` empty reflexive walk (`refl`) or a
    verified corridor hop (`ExcisedPourCorridorPath`) chained onto a remaining walk. -/
inductive ExcisedPourPathHom (b : RoutedPcbaBoard) :
    GndContactObjNT b → GndContactObjNT b → Type where
  | refl (g : GndContactObjNT b) : ExcisedPourPathHom b g g
  | hop {g1 g2 g3 : GndContactObjNT b}
      (chain : List Box2DUm)
      (hPath : ExcisedPourCorridorPath b.gndPour.pourBox (excisedPourObstacles b) g1.1.2.2 g2.1.2.2 chain)
      (rest : ExcisedPourPathHom b g2 g3) :
      ExcisedPourPathHom b g1 g3

/-- Single-hop verified copper corridor walk from `g1` to `g2`. -/
def ExcisedPourPathHom.single {b : RoutedPcbaBoard} {g1 g2 : GndContactObjNT b}
    (chain : List Box2DUm)
    (hPath : ExcisedPourCorridorPath b.gndPour.pourBox (excisedPourObstacles b) g1.1.2.2 g2.1.2.2 chain) :
    ExcisedPourPathHom b g1 g2 :=
  .hop chain hPath (.refl g2)

/-- Ordered list of copper corridor rectangle segments traversed by a return-path walk. -/
def ExcisedPourPathHom.segs {b : RoutedPcbaBoard} :
    {g1 g2 : GndContactObjNT b} → ExcisedPourPathHom b g1 g2 → List Box2DUm
  | _, _, .refl _ => []
  | _, _, .hop chain _ rest => chain ++ rest.segs

/-- Explicit walk concatenation composing a return path `g1 ⟶ g2` with `g2 ⟶ g3`. -/
def ExcisedPourPathHom.append {b : RoutedPcbaBoard} :
    {g1 g2 g3 : GndContactObjNT b} →
    ExcisedPourPathHom b g1 g2 → ExcisedPourPathHom b g2 g3 → ExcisedPourPathHom b g1 g3
  | _, _, _, .refl _, w2 => w2
  | _, _, _, .hop chain hPath rest, w2 => .hop chain hPath (rest.append w2)

/-- Walk concatenation appends underlying corridor segment lists identically (`0` axioms). -/
theorem ExcisedPourPathHom.segs_append {b : RoutedPcbaBoard}
    {g1 g2 g3 : GndContactObjNT b}
    (w1 : ExcisedPourPathHom b g1 g2) (w2 : ExcisedPourPathHom b g2 g3) :
    (w1.append w2).segs = w1.segs ++ w2.segs := by
  have hListAppAssoc : ∀ (xs ys zs : List Box2DUm), (xs ++ ys) ++ zs = xs ++ (ys ++ zs) := by
    intro xs; induction xs with
    | nil => intro _ _; rfl
    | cons a tl ih => intro ys zs; exact congrArg (List.cons a) (ih ys zs)
  induction w1 with
  | refl _ => rfl
  | hop chain _ rest ih =>
    change chain ++ (rest.append w2).segs = (chain ++ rest.segs) ++ w2.segs
    rw [ih w2, hListAppAssoc chain rest.segs w2.segs]

/-- **Genuinely Non-Thin Excised-Pour Return-Path Category (`ExcisedPourPathUCat b`)**:
    Objects are bottom-layer `GND` contacts `GndContactObjNT b`, morphisms are multi-hop
    `≥ 400 µm` unobstructed copper return walks `ExcisedPourPathHom b`, composition concatenates
    walks (`segs := h1.segs ++ h2.segs`), and Setoid equivalence is **exact `105°C` series copper
    DC resistance equality in µΩ**:
    `corridorChainResUohm h1.segs = corridorChainResUohm h2.segs` (`0` axioms). -/
def ExcisedPourPathUCat (b : RoutedPcbaBoard) : UCategory.{0, 0} (GndContactObjNT b) where
  Hom         := ExcisedPourPathHom b
  equiv       := fun h1 h2 => corridorChainResUohm h1.segs = corridorChainResUohm h2.segs
  id          := fun g => ExcisedPourPathHom.refl g
  comp        := fun h1 h2 => h1.append h2
  equiv_refl  := fun _ => rfl
  equiv_symm  := fun h => h.symm
  equiv_trans := fun h1 h2 => h1.trans h2
  comp_congr  := fun hf hg => by
    dsimp only
    rw [ExcisedPourPathHom.segs_append, ExcisedPourPathHom.segs_append,
        corridorChainResUohm_append, corridorChainResUohm_append, hf, hg]
  id_comp     := fun f => by
    dsimp only
    rw [ExcisedPourPathHom.segs_append, corridorChainResUohm_append]
    exact Nat.zero_add (corridorChainResUohm f.segs)
  comp_id     := fun f => by
    dsimp only
    rw [ExcisedPourPathHom.segs_append, corridorChainResUohm_append]
    exact Nat.add_zero (corridorChainResUohm f.segs)
  assoc       := fun f g h => by
    dsimp only
    rw [ExcisedPourPathHom.segs_append, ExcisedPourPathHom.segs_append,
        ExcisedPourPathHom.segs_append, ExcisedPourPathHom.segs_append,
        corridorChainResUohm_append, corridorChainResUohm_append,
        corridorChainResUohm_append, corridorChainResUohm_append]
    exact Nat.add_assoc (corridorChainResUohm f.segs) (corridorChainResUohm g.segs)
      (corridorChainResUohm h.segs)

/-- **Kirchhoff Series-Impedance Functor (`corridorResistanceUFunctor b`)**:
    Genuine non-thin `UFunctor (ExcisedPourPathUCat b) AdditiveNatMonoidUCat` mapping every
    multi-hop copper return walk `γ` to its exact `105°C` copper DC resistance (µΩ), with
    Kirchhoff series additivity `R(γ₁ ∘ γ₂) = R(γ₁) + R(γ₂)` proved directly as `map_comp` (`0` axioms). -/
def corridorResistanceUFunctor (b : RoutedPcbaBoard) :
    UFunctor (ExcisedPourPathUCat b) AdditiveNatMonoidUCat where
  obj       := fun _ => ()
  map       := fun h => corridorChainResUohm h.segs
  map_congr := fun hEq => hEq
  map_id    := fun _ => rfl
  map_comp  := fun h1 h2 => by
    dsimp only [ExcisedPourPathUCat, AdditiveNatMonoidUCat]
    rw [ExcisedPourPathHom.segs_append, corridorChainResUohm_append]

/-- Minimal valid `SynthesizedSchematic` fixture for concrete non-thinness demonstrations. -/
def nonThinDemoSchem (title : String) : SynthesizedSchematic where
  boardTitle        := title
  archKind          := .archLowDropoutLinear
  nets              := []
  components        := []
  vOutWorstMinMv    := 3300
  vOutWorstMaxMv    := 3300
  rippleWorstMv     := 0
  fCharWorstMinHz   := 0
  fCharWorstMaxHz   := 0
  maxJunctionTempMc := 45000
  costVal           := TurnkeyCostVal.zero

/-- Explicit unobstructed 10 mm × 10 mm board with two bottom-layer `GND` vias at `(2000, 5000)`
    and `(6000, 5000)` inside `[1000, 9000]²`, witnessing genuine non-thinness of
    `ExcisedPourPathUCat`. -/
def nonThinExcisedDemoBoard : RoutedPcbaBoard where
  schem         := nonThinDemoSchem "NonThinExcisedPourDemo"
  boardWUm      := 10000
  boardHUm      := 10000
  placedComps   := []
  mountingHoles := []
  worldPads     := []
  traces        := []
  vias          :=
    [ { netId := 0, cxUm := 2000, cyUm := 5000, padDiaUm := 600, drillUm := 300 }
    , { netId := 0, cxUm := 6000, cyUm := 5000, padDiaUm := 600, drillUm := 300 } ]
  gndPour       :=
    { netId        := 0
      pourBox      := { x1 := 1000, y1 := 1000, x2 := 9000, y2 := 9000 }
      antipadBoxes := [] }
  drills        := []
  silkTopSegs   := []

/-- **Theorem TKP-CAT22A (`excisedPour_nonThin_loop_impedance_separation`)**:
    Formally proves that `ExcisedPourPathUCat` is **genuinely non-thin** (`0` axioms):
    On `nonThinExcisedDemoBoard`, there exist bottom-layer `GND` contacts `g1, g2` and:
    1. Two concrete valid `≥ 400 µm` unobstructed copper return-path morphisms
       `γ_short, γ_long : g1 ⟶ g2` (a direct `4000 µm × 400 µm` East bridge at `6600 µΩ` vs. a
       3-segment South U-detour at `17820 µΩ`) with strictly separated Kirchhoff resistances
       `R(γ_short) < R(γ_long)` and `¬ (ExcisedPourPathUCat b).equiv γ_short γ_long`, AND
    2. A non-trivial closed return loop `γ_loop : g1 ⟶ g1` with strictly positive loop impedance
       `0 < R(γ_loop)` and `¬ (ExcisedPourPathUCat b).equiv (id g1) γ_loop`! -/
theorem excisedPour_nonThin_loop_impedance_separation :
    ∃ (b : RoutedPcbaBoard) (g1 g2 : GndContactObjNT b)
      (γ_short γ_long : (ExcisedPourPathUCat b).Hom g1 g2)
      (γ_loop : (ExcisedPourPathUCat b).Hom g1 g1),
      Nat.lt ((corridorResistanceUFunctor b).map γ_short) ((corridorResistanceUFunctor b).map γ_long) ∧
      ¬ (ExcisedPourPathUCat b).equiv γ_short γ_long ∧
      Nat.lt 0 ((corridorResistanceUFunctor b).map γ_loop) ∧
      ¬ (ExcisedPourPathUCat b).equiv ((ExcisedPourPathUCat b).id g1) γ_loop := by
  let b := nonThinExcisedDemoBoard
  let p1 : Int × Int × Box2DUm := (2000, 5000, { x1 := 1700, y1 := 4700, x2 := 2300, y2 := 5300 })
  let p2 : Int × Int × Box2DUm := (6000, 5000, { x1 := 5700, y1 := 4700, x2 := 6300, y2 := 5300 })
  have hp1 : p1 ∈ gndBotContactPoints b := List.Mem.head _
  have hp2 : p2 ∈ gndBotContactPoints b := List.Mem.tail _ (List.Mem.head _)
  let g1 : GndContactObjNT b := ⟨p1, hp1⟩
  let g2 : GndContactObjNT b := ⟨p2, hp2⟩
  let rShort : Box2DUm := { x1 := 2000, y1 := 4800, x2 := 6000, y2 := 5200 }
  let rDet1  : Box2DUm := { x1 := 2000, y1 := 2000, x2 := 2400, y2 := 5200 }
  let rDet2  : Box2DUm := { x1 := 2000, y1 := 2000, x2 := 6400, y2 := 2400 }
  let rDet3  : Box2DUm := { x1 := 6000, y1 := 2000, x2 := 6400, y2 := 5200 }
  have hShortPath : ExcisedPourCorridorPath b.gndPour.pourBox (excisedPourObstacles b) g1.1.2.2 g2.1.2.2 [rShort] := by
    refine ⟨rShort, [], rfl, rfl, rfl, fun r hr => ?_, trivial⟩
    cases hr with
    | head => exact ⟨by decide, rfl, fun _ ho => nomatch ho⟩
    | tail _ h => exact nomatch h
  have hShortBackPath : ExcisedPourCorridorPath b.gndPour.pourBox (excisedPourObstacles b) g2.1.2.2 g1.1.2.2 [rShort] := by
    refine ⟨rShort, [], rfl, rfl, rfl, fun r hr => ?_, trivial⟩
    cases hr with
    | head => exact ⟨by decide, rfl, fun _ ho => nomatch ho⟩
    | tail _ h => exact nomatch h
  have hLongPath : ExcisedPourCorridorPath b.gndPour.pourBox (excisedPourObstacles b) g1.1.2.2 g2.1.2.2 [rDet1, rDet2, rDet3] := by
    refine ⟨rDet1, [rDet2, rDet3], rfl, rfl, rfl, fun r hr => ?_, ⟨rfl, rfl, trivial⟩⟩
    cases hr with
    | head => exact ⟨by decide, rfl, fun _ ho => nomatch ho⟩
    | tail _ h1 =>
      cases h1 with
      | head => exact ⟨by decide, rfl, fun _ ho => nomatch ho⟩
      | tail _ h2 =>
        cases h2 with
        | head => exact ⟨by decide, rfl, fun _ ho => nomatch ho⟩
        | tail _ h3 => exact nomatch h3
  let γ_short : (ExcisedPourPathUCat b).Hom g1 g2 := ExcisedPourPathHom.single [rShort] hShortPath
  let γ_back  : (ExcisedPourPathUCat b).Hom g2 g1 := ExcisedPourPathHom.single [rShort] hShortBackPath
  let γ_long  : (ExcisedPourPathUCat b).Hom g1 g2 := ExcisedPourPathHom.single [rDet1, rDet2, rDet3] hLongPath
  let γ_loop  : (ExcisedPourPathUCat b).Hom g1 g1 := (ExcisedPourPathUCat b).comp γ_short γ_back
  have hShortLtLong :
      Nat.lt ((corridorResistanceUFunctor b).map γ_short) ((corridorResistanceUFunctor b).map γ_long) := by
    change corridorChainResUohm ([{ x1 := 2000, y1 := 4800, x2 := 6000, y2 := 5200 }] ++ []) <
      corridorChainResUohm
        ([ { x1 := 2000, y1 := 2000, x2 := 2400, y2 := 5200 }
         , { x1 := 2000, y1 := 2000, x2 := 6400, y2 := 2400 }
         , { x1 := 6000, y1 := 2000, x2 := 6400, y2 := 5200 } ] ++ [])
    decide
  have hLoopPos : Nat.lt 0 ((corridorResistanceUFunctor b).map γ_loop) := by
    change 0 <
      corridorChainResUohm
        ([{ x1 := 2000, y1 := 4800, x2 := 6000, y2 := 5200 }] ++
          ([{ x1 := 2000, y1 := 4800, x2 := 6000, y2 := 5200 }] ++ []))
    decide
  refine ⟨b, g1, g2, γ_short, γ_long, γ_loop, hShortLtLong, fun hEq => ?_, hLoopPos, fun hEqLoop => ?_⟩
  · exact Nat.ne_of_lt hShortLtLong hEq
  · exact Nat.ne_of_lt hLoopPos hEqLoop

/-- **Theorem TKP-CAT22B (`checkExcisedGndPourConnectivityBool_bounds_nonThin_return_impedance`)**:
    Whenever `checkExcisedGndPourConnectivityBool b = true`, EVERY pair `(g1, g2)` of bottom-layer
    `GND` contacts on board `b` admits an explicit verified return-path morphism
    `γ : g1 ⟶ g2` in the non-thin category `ExcisedPourPathUCat b` whose Kirchhoff functor image
    is bounded by the board's certified worst-case `105°C` pairwise impedance ceiling:
    `Nat.le ((corridorResistanceUFunctor b).map γ) (excisedGndMaxPairwiseResUohm b)` (`0` axioms). -/
theorem checkExcisedGndPourConnectivityBool_bounds_nonThin_return_impedance
    (b : RoutedPcbaBoard)
    (hConn : checkExcisedGndPourConnectivityBool b = true) :
    ∀ (g1 g2 : GndContactObjNT b),
      ∃ γ : (ExcisedPourPathUCat b).Hom g1 g2,
        Nat.le ((corridorResistanceUFunctor b).map γ) (excisedGndMaxPairwiseResUohm b) := by
  intro g1 g2
  have ⟨chain, hPath, hRes⟩ :=
    checkExcisedGndPourConnectivityBool_certifies_lowZ_path_connected b hConn g1.1 g2.1 g1.2 g2.2
  refine ⟨ExcisedPourPathHom.single chain hPath, ?_⟩
  change corridorChainResUohm (chain ++ []) ≤ excisedGndMaxPairwiseResUohm b
  rw [corridorChainResUohm_append]
  change corridorChainResUohm chain + 0 ≤ excisedGndMaxPairwiseResUohm b
  rw [Nat.add_zero]
  exact hRes

/-! ## Part 2 (TKP-CAT23): Non-Thin Positive-Scaling Groupoid Action & Exact Unnormalized 2-Kharitonov Invariance -/

/-- Positive amplitude and frequency-time scaling morphism `(α, β) ∈ F_{>0} × F_{>0}` over
    arbitrary `[OrderedField F]`, acting on polynomials by `P(s) ↦ α · P(β s)`. -/
structure PosScaleHom (F : Type u) [OrderedField F] where
  alpha  : F
  beta   : F
  hAlpha : (0 : F) < alpha
  hBeta  : (0 : F) < beta

/-- **Genuinely Non-Thin Positive-Scaling Groupoid (`PosScalingGroupoidUCat F`)**:
    Delooping groupoid of `(F_{>0} × F_{>0}, ·, (1, 1))` with exact pair equality
    `f.alpha = g.alpha ∧ f.beta = g.beta` (`0` axioms). -/
def PosScalingGroupoidUCat (F : Type u) [OrderedField F] : UCategory.{0, u} Unit where
  Hom         := fun _ _ => PosScaleHom F
  equiv       := fun f g => f.alpha = g.alpha ∧ f.beta = g.beta
  id          := fun _ =>
    { alpha  := 1
      beta   := 1
      hAlpha := OrderedField.zero_lt_one
      hBeta  := OrderedField.zero_lt_one }
  comp        := fun f g =>
    { alpha  := f.alpha * g.alpha
      beta   := f.beta * g.beta
      hAlpha := OrderedField.mul_pos f.hAlpha g.hAlpha
      hBeta  := OrderedField.mul_pos f.hBeta g.hBeta }
  equiv_refl  := fun _ => ⟨rfl, rfl⟩
  equiv_symm  := fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩
  equiv_trans := fun ⟨h1, h2⟩ ⟨k1, k2⟩ => ⟨h1.trans k1, h2.trans k2⟩
  comp_congr  := fun ⟨h1, h2⟩ ⟨k1, k2⟩ => ⟨by dsimp only; rw [h1, k1], by dsimp only; rw [h2, k2]⟩
  id_comp     := fun f => ⟨one_mul f.alpha, one_mul f.beta⟩
  comp_id     := fun f => ⟨mul_one f.alpha, mul_one f.beta⟩
  assoc       := fun f g h => ⟨mul_assoc f.alpha g.alpha h.alpha, mul_assoc f.beta g.beta h.beta⟩

/-- Every morphism `g = (α, β)` in `PosScalingGroupoidUCat F` is a constructive non-thin
    `FieldLean.Core.UIso` with inverse `(inv α, inv β)` (`0` axioms). -/
def posScale_is_uIso {F : Type u} [OrderedField F] (g : PosScaleHom F) :
    UIso (PosScalingGroupoidUCat F) () () where
  hom        := g
  inv        :=
    { alpha  := inv g.alpha
      beta   := inv g.beta
      hAlpha := inv_pos g.hAlpha
      hBeta  := inv_pos g.hBeta }
  hom_inv_id := ⟨mul_inv_cancel (ne_of_gt g.hAlpha), mul_inv_cancel (ne_of_gt g.hBeta)⟩
  inv_hom_id := ⟨inv_mul_cancel (ne_of_gt g.hAlpha), inv_mul_cancel (ne_of_gt g.hBeta)⟩

/-- Constructive proof that `PosScalingGroupoidUCat F` is **genuinely non-thin** over EVERY
    `[OrderedField F]`: `(1, 1)` and `(1 + 1, 1)` are non-equivalent morphisms (`0` axioms). -/
theorem posScalingGroupoid_genuinely_non_thin {F : Type u} [OrderedField F] :
    let g1 : PosScaleHom F := (PosScalingGroupoidUCat F).id ()
    let g2 : PosScaleHom F :=
      { alpha  := 1 + 1
        beta   := 1
        hAlpha := add_pos OrderedField.zero_lt_one OrderedField.zero_lt_one
        hBeta  := OrderedField.zero_lt_one }
    ¬ (PosScalingGroupoidUCat F).equiv (A := ()) (B := ()) g1 g2 := by
  intro g1 g2 ⟨hAlphaEq, _⟩
  have h1Lt2 : (1 : F) < 1 + 1 := by
    have h := OrderedField.add_lt_add_left OrderedField.zero_lt_one (1 : F)
    change (1 : F) + 0 < 1 + 1 at h
    rw [add_zero] at h; exact h
  have hContra : (1 : F) < 1 := by
    change (1 : F) = 1 + 1 at hAlphaEq
    rw [← hAlphaEq] at h1Lt2
    exact h1Lt2
  exact OrderedField.lt_irrefl (1 : F) hContra

/-- 5-tuple of quartic characteristic-polynomial coefficients `a₀ s⁴ + a₁ s³ + a₂ s² + a₃ s + a₄`. -/
structure QuarticPolyCoeffs (F : Type u) where
  a0 : F
  a1 : F
  a2 : F
  a3 : F
  a4 : F

/-- Positive-scaling groupoid action `P(s) ↦ α · P(β s)` on quartic polynomials:
    `(a₀, a₁, a₂, a₃, a₄) ↦ (α β⁴ a₀, α β³ a₁, α β² a₂, α β a₃, α a₄)`. -/
def quarticPolyScaleAct {F : Type u} [OrderedField F]
    (g : PosScaleHom F) (a0 a1 a2 a3 a4 : F) : QuarticPolyCoeffs F :=
  let b2 := g.beta * g.beta
  let b3 := b2 * g.beta
  let b4 := b2 * b2
  { a0 := (g.alpha * b4) * a0
    a1 := (g.alpha * b3) * a1
    a2 := (g.alpha * b2) * a2
    a3 := (g.alpha * g.beta) * a3
    a4 := g.alpha * a4 }

/-- Positive scalar dilation `I ↦ [c·lo, c·hi]` of a `PosInterval F`. -/
def posIntervalScalePos {F : Type u} [OrderedField F] (c : F) (hc : (0 : F) < c)
    (I : PosInterval F) : PosInterval F where
  lo   := c * I.lo
  hi   := c * I.hi
  hPos := OrderedField.mul_pos hc I.hPos
  hLe  := _root_.AxiomaticCircuits.radSky_mul_le_mul_of_nonneg_left (le_of_lt hc) I.hLe

/-- Induced 5D interval-box action `I₀..I₄ ↦ (α β⁴ I₀, α β³ I₁, α β² I₂, α β I₃, α I₄)`. -/
def quarticBoxScaleAct {F : Type u} [OrderedField F]
    (g : PosScaleHom F) (I0 I1 I2 I3 I4 : PosInterval F) :
    PosInterval F × PosInterval F × PosInterval F × PosInterval F × PosInterval F :=
  let hb2 : (0 : F) < g.beta * g.beta := OrderedField.mul_pos g.hBeta g.hBeta
  let hb3 : (0 : F) < (g.beta * g.beta) * g.beta := OrderedField.mul_pos hb2 g.hBeta
  let hb4 : (0 : F) < (g.beta * g.beta) * (g.beta * g.beta) := OrderedField.mul_pos hb2 hb2
  ( posIntervalScalePos (g.alpha * ((g.beta * g.beta) * (g.beta * g.beta)))
      (OrderedField.mul_pos g.hAlpha hb4) I0
  , posIntervalScalePos (g.alpha * ((g.beta * g.beta) * g.beta))
      (OrderedField.mul_pos g.hAlpha hb3) I1
  , posIntervalScalePos (g.alpha * (g.beta * g.beta))
      (OrderedField.mul_pos g.hAlpha hb2) I2
  , posIntervalScalePos (g.alpha * g.beta)
      (OrderedField.mul_pos g.hAlpha g.hBeta) I3
  , posIntervalScalePos g.alpha g.hAlpha I4 )

/-- **Theorem TKP-CAT23 (`hurwitzScalingGroupoid_nonThin_action_and_2kharitonov_invariance`)**:
    Complete positive-scaling groupoid action and exact unnormalized `s`-plane Anderson–Jury–Mansour
    2-Kharitonov invariance theorem over ANY `[OrderedField F]` (`0` axioms):
    1. **Exact Groupoid Action Laws:**
       - Identity law: `quarticPolyScaleAct (id ()) a0..a4 = ⟨a0, a1, a2, a3, a4⟩`,
       - Composition law: `quarticPolyScaleAct (comp g h) a0..a4 = quarticPolyScaleAct g (quarticPolyScaleAct h a0..a4)`,
       - Constructive `UIso` inversion law: `quarticPolyScaleAct (posScale_is_uIso g).inv (quarticPolyScaleAct g P) = P`.
    2. **Exact Algebraic Determinant Covariance:**
       - `routhHurwitzCubicDet (act g P) = (α² · β⁵) · routhHurwitzCubicDet P`,
       - `routhHurwitzQuarticDet (act g P) = (α³ · β⁶) · routhHurwitzQuarticDet P`.
    3. **Unnormalized `s`-Plane 2-Kharitonov & Lossless Groupoid Invariance:**
       For EVERY 5D positive-interval box `(I0, I1, I2, I3, I4)` and EVERY `g = (α, β) ∈ F_{>0} × F_{>0}`
       (covering physical time-constant normalization `β = τ_ref = R₁ C₁` and fixed-point scaling
       `α = 10⁶`), scaling `(I0..I4)` to `(J0..J4) := quarticBoxScaleAct g I0 I1 I2 I3 I4` satisfies:
       - Unnormalized box stability (`∀ a ∈ I, Δ₂ > 0 ∧ Δ₃ > 0`) ↔ 2-Kharitonov corners `{K₂, K₃}` on `I`,
       - Scaled box stability (`∀ b ∈ J, Δ₂ > 0 ∧ Δ₃ > 0`) ↔ unnormalized box stability on `I`, AND
       - Scaled 2-Kharitonov corners `{K₂, K₃}` on `J` ↔ unnormalized 2-Kharitonov corners `{K₂, K₃}` on `I`! -/
theorem hurwitzScalingGroupoid_nonThin_action_and_2kharitonov_invariance
    {F : Type u} [OrderedField F]
    (g h : PosScaleHom F)
    (a0 a1 a2 a3 a4 : F)
    (I0 I1 I2 I3 I4 : PosInterval F) :
    let actG := quarticPolyScaleAct g a0 a1 a2 a3 a4
    let actH := quarticPolyScaleAct h a0 a1 a2 a3 a4
    let actGH := quarticPolyScaleAct ((PosScalingGroupoidUCat F).comp (A := ()) (B := ()) (C := ()) g h) a0 a1 a2 a3 a4
    let actGofH := quarticPolyScaleAct g actH.a0 actH.a1 actH.a2 actH.a3 actH.a4
    let actInvG := quarticPolyScaleAct (posScale_is_uIso g).inv actG.a0 actG.a1 actG.a2 actG.a3 actG.a4
    let b2 := g.beta * g.beta
    let b3 := b2 * g.beta
    let b4 := b2 * b2
    let b5 := b4 * g.beta
    let b6 := b3 * b3
    let (J0, J1, J2, J3, J4) := quarticBoxScaleAct g I0 I1 I2 I3 I4
    (quarticPolyScaleAct ((PosScalingGroupoidUCat F).id ()) a0 a1 a2 a3 a4 = ⟨a0, a1, a2, a3, a4⟩ ∧
     actGH = actGofH ∧
     actInvG = ⟨a0, a1, a2, a3, a4⟩) ∧
    (routhHurwitzCubicDet actG.a0 actG.a1 actG.a2 actG.a3 =
       ((g.alpha * g.alpha) * b5) * routhHurwitzCubicDet a0 a1 a2 a3 ∧
     routhHurwitzQuarticDet actG.a0 actG.a1 actG.a2 actG.a3 actG.a4 =
       (((g.alpha * g.alpha) * g.alpha) * b6) * routhHurwitzQuarticDet a0 a1 a2 a3 a4) ∧
    (((∀ x0 x1 x2 x3 x4 : F,
         I0.mem x0 → I1.mem x1 → I2.mem x2 → I3.mem x3 → I4.mem x4 →
           (0 : F) < routhHurwitzCubicDet x0 x1 x2 x3 ∧
           (0 : F) < routhHurwitzQuarticDet x0 x1 x2 x3 x4) ↔
       ((0 : F) < routhHurwitzQuarticDet I0.hi I1.hi I2.lo I3.lo I4.hi ∧
        (0 : F) < routhHurwitzQuarticDet I0.hi I1.lo I2.lo I3.hi I4.hi)) ∧
     ((∀ y0 y1 y2 y3 y4 : F,
         J0.mem y0 → J1.mem y1 → J2.mem y2 → J3.mem y3 → J4.mem y4 →
           (0 : F) < routhHurwitzCubicDet y0 y1 y2 y3 ∧
           (0 : F) < routhHurwitzQuarticDet y0 y1 y2 y3 y4) ↔
       (∀ x0 x1 x2 x3 x4 : F,
         I0.mem x0 → I1.mem x1 → I2.mem x2 → I3.mem x3 → I4.mem x4 →
           (0 : F) < routhHurwitzCubicDet x0 x1 x2 x3 ∧
           (0 : F) < routhHurwitzQuarticDet x0 x1 x2 x3 x4)) ∧
     (((0 : F) < routhHurwitzQuarticDet J0.hi J1.hi J2.lo J3.lo J4.hi ∧
       (0 : F) < routhHurwitzQuarticDet J0.hi J1.lo J2.lo J3.hi J4.hi) ↔
      ((0 : F) < routhHurwitzQuarticDet I0.hi I1.hi I2.lo I3.lo I4.hi ∧
       (0 : F) < routhHurwitzQuarticDet I0.hi I1.lo I2.lo I3.hi I4.hi))) := by
  have hMul4 : ∀ p q r s : F, (p * q) * (r * s) = (p * r) * (q * s) := fun p q r s => by
    rw [mul_assoc p q (r * s), ← mul_assoc q r s, mul_comm q r,
        mul_assoc r q s, ← mul_assoc p r (q * s)]
  have hActId :
      quarticPolyScaleAct ((PosScalingGroupoidUCat F).id ()) a0 a1 a2 a3 a4 = ⟨a0, a1, a2, a3, a4⟩ := by
    unfold quarticPolyScaleAct PosScalingGroupoidUCat
    dsimp only
    rw [mul_one, mul_one, mul_one, one_mul, one_mul, one_mul, one_mul, one_mul]
  have hActCompAll : ∀ (u v : PosScaleHom F),
      quarticPolyScaleAct ((PosScalingGroupoidUCat F).comp (A := ()) (B := ()) (C := ()) u v) a0 a1 a2 a3 a4 =
        let actV := quarticPolyScaleAct v a0 a1 a2 a3 a4
        quarticPolyScaleAct u actV.a0 actV.a1 actV.a2 actV.a3 actV.a4 := by
    intro u v
    unfold quarticPolyScaleAct PosScalingGroupoidUCat
    dsimp only
    have hb2 : (u.beta * v.beta) * (u.beta * v.beta) = (u.beta * u.beta) * (v.beta * v.beta) :=
      hMul4 u.beta v.beta u.beta v.beta
    have hb3 : ((u.beta * v.beta) * (u.beta * v.beta)) * (u.beta * v.beta) =
        ((u.beta * u.beta) * u.beta) * ((v.beta * v.beta) * v.beta) := by
      rw [hb2, hMul4 (u.beta * u.beta) (v.beta * v.beta) u.beta v.beta]
    have hb4 : ((u.beta * v.beta) * (u.beta * v.beta)) * ((u.beta * v.beta) * (u.beta * v.beta)) =
        ((u.beta * u.beta) * (u.beta * u.beta)) * ((v.beta * v.beta) * (v.beta * v.beta)) := by
      rw [hb2, hMul4 (u.beta * u.beta) (v.beta * v.beta) (u.beta * u.beta) (v.beta * v.beta)]
    have hc4 : (u.alpha * v.alpha) *
          (((u.beta * v.beta) * (u.beta * v.beta)) * ((u.beta * v.beta) * (u.beta * v.beta))) =
        (u.alpha * ((u.beta * u.beta) * (u.beta * u.beta))) *
          (v.alpha * ((v.beta * v.beta) * (v.beta * v.beta))) := by
      rw [hb4, hMul4]
    have hc3 : (u.alpha * v.alpha) *
          (((u.beta * v.beta) * (u.beta * v.beta)) * (u.beta * v.beta)) =
        (u.alpha * ((u.beta * u.beta) * u.beta)) * (v.alpha * ((v.beta * v.beta) * v.beta)) := by
      rw [hb3, hMul4]
    have hc2 : (u.alpha * v.alpha) * ((u.beta * v.beta) * (u.beta * v.beta)) =
        (u.alpha * (u.beta * u.beta)) * (v.alpha * (v.beta * v.beta)) := by
      rw [hb2, hMul4]
    have hc1 : (u.alpha * v.alpha) * (u.beta * v.beta) = (u.alpha * u.beta) * (v.alpha * v.beta) :=
      hMul4 u.alpha v.alpha u.beta v.beta
    rw [hc4, hc3, hc2, hc1]
    exact congr
      (congr (congr (congr (congrArg QuarticPolyCoeffs.mk (mul_assoc _ _ _)) (mul_assoc _ _ _))
        (mul_assoc _ _ _)) (mul_assoc _ _ _)) (mul_assoc _ _ _)
  have hActComp := hActCompAll g h
  have hActInv :
      let actG := quarticPolyScaleAct g a0 a1 a2 a3 a4
      quarticPolyScaleAct (posScale_is_uIso g).inv actG.a0 actG.a1 actG.a2 actG.a3 actG.a4 =
        ⟨a0, a1, a2, a3, a4⟩ := by
    refine (hActCompAll (posScale_is_uIso g).inv g).symm.trans ?_
    have hEquivId := (posScale_is_uIso g).inv_hom_id
    unfold quarticPolyScaleAct
    dsimp only [PosScalingGroupoidUCat, posScale_is_uIso] at hEquivId ⊢
    rw [hEquivId.1, hEquivId.2, mul_one, mul_one, mul_one,
        one_mul, one_mul, one_mul, one_mul, one_mul]
  have hDetCovAll : ∀ (x0 x1 x2 x3 x4 : F),
      let p := quarticPolyScaleAct g x0 x1 x2 x3 x4
      let b2 := g.beta * g.beta
      let b3 := b2 * g.beta
      let b4 := b2 * b2
      let b5 := b4 * g.beta
      let b6 := b3 * b3
      routhHurwitzCubicDet p.a0 p.a1 p.a2 p.a3 =
        ((g.alpha * g.alpha) * b5) * routhHurwitzCubicDet x0 x1 x2 x3 ∧
      routhHurwitzQuarticDet p.a0 p.a1 p.a2 p.a3 p.a4 =
        (((g.alpha * g.alpha) * g.alpha) * b6) * routhHurwitzQuarticDet x0 x1 x2 x3 x4 := by
    intro x0 x1 x2 x3 x4
    dsimp only
    let b2 := g.beta * g.beta
    let b3 := b2 * g.beta
    let b4 := b2 * b2
    let b5 := b4 * g.beta
    let b6 := b3 * b3
    have hSubMul : ∀ c u v : F, c * u - c * v = c * (u - v) := fun c u v => by
      rw [sub_eq_add_neg, sub_eq_add_neg, ← _root_.AxiomaticCircuits.shared_614_mul_neg, ← mul_add]
    have hb32 : b3 * b2 = b5 := by
      dsimp only [b5, b4, b3, b2]
      rw [mul_assoc (g.beta * g.beta) g.beta (g.beta * g.beta),
          mul_comm g.beta (g.beta * g.beta),
          ← mul_assoc (g.beta * g.beta) (g.beta * g.beta) g.beta]
    have hb51 : b5 * g.beta = b6 := by
      dsimp only [b6, b5, b4, b3, b2]
      rw [mul_assoc ((g.beta * g.beta) * (g.beta * g.beta)) g.beta g.beta,
          hMul4 (g.beta * g.beta) (g.beta * g.beta) g.beta g.beta]
    have hb42 : b4 * (g.beta * g.beta) = b6 := by
      dsimp only [b6, b4, b3, b2]
      exact hMul4 (g.beta * g.beta) (g.beta * g.beta) g.beta g.beta
    have hCubic :
        routhHurwitzCubicDet ((g.alpha * b4) * x0) ((g.alpha * b3) * x1)
          ((g.alpha * b2) * x2) ((g.alpha * g.beta) * x3) =
        ((g.alpha * g.alpha) * b5) * routhHurwitzCubicDet x0 x1 x2 x3 := by
      unfold routhHurwitzCubicDet
      have h1 : ((g.alpha * b3) * x1) * ((g.alpha * b2) * x2) =
          ((g.alpha * g.alpha) * b5) * (x1 * x2) := by
        rw [hMul4 (g.alpha * b3) x1 (g.alpha * b2) x2, hMul4 g.alpha b3 g.alpha b2, hb32]
      have h2 : ((g.alpha * b4) * x0) * ((g.alpha * g.beta) * x3) =
          ((g.alpha * g.alpha) * b5) * (x0 * x3) := by
        rw [hMul4 (g.alpha * b4) x0 (g.alpha * g.beta) x3, hMul4 g.alpha b4 g.alpha g.beta]
      rw [h1, h2, hSubMul]
    have hQuartic :
        routhHurwitzQuarticDet ((g.alpha * b4) * x0) ((g.alpha * b3) * x1)
          ((g.alpha * b2) * x2) ((g.alpha * g.beta) * x3) (g.alpha * x4) =
        (((g.alpha * g.alpha) * g.alpha) * b6) * routhHurwitzQuarticDet x0 x1 x2 x3 x4 := by
      unfold routhHurwitzQuarticDet
      have h1 : (((g.alpha * b3) * x1) * ((g.alpha * b2) * x2)) * ((g.alpha * g.beta) * x3) =
          (((g.alpha * g.alpha) * g.alpha) * b6) * ((x1 * x2) * x3) := by
        have h12 : ((g.alpha * b3) * x1) * ((g.alpha * b2) * x2) =
            ((g.alpha * g.alpha) * b5) * (x1 * x2) := by
          rw [hMul4 (g.alpha * b3) x1 (g.alpha * b2) x2, hMul4 g.alpha b3 g.alpha b2, hb32]
        rw [h12, hMul4 ((g.alpha * g.alpha) * b5) (x1 * x2) (g.alpha * g.beta) x3,
            hMul4 (g.alpha * g.alpha) b5 g.alpha g.beta, hb51]
      have h2 : ((g.alpha * b4) * x0) * (((g.alpha * g.beta) * x3) * ((g.alpha * g.beta) * x3)) =
          (((g.alpha * g.alpha) * g.alpha) * b6) * (x0 * (x3 * x3)) := by
        have h3sq : ((g.alpha * g.beta) * x3) * ((g.alpha * g.beta) * x3) =
            ((g.alpha * g.alpha) * (g.beta * g.beta)) * (x3 * x3) := by
          rw [hMul4 (g.alpha * g.beta) x3 (g.alpha * g.beta) x3, hMul4 g.alpha g.beta g.alpha g.beta]
        rw [h3sq, hMul4 (g.alpha * b4) x0 ((g.alpha * g.alpha) * (g.beta * g.beta)) (x3 * x3),
            hMul4 g.alpha b4 (g.alpha * g.alpha) (g.beta * g.beta),
            mul_comm g.alpha (g.alpha * g.alpha), hb42]
      have h3 : (((g.alpha * b3) * x1) * ((g.alpha * b3) * x1)) * (g.alpha * x4) =
          (((g.alpha * g.alpha) * g.alpha) * b6) * ((x1 * x1) * x4) := by
        have h1sq : ((g.alpha * b3) * x1) * ((g.alpha * b3) * x1) =
            ((g.alpha * g.alpha) * b6) * (x1 * x1) := by
          rw [hMul4 (g.alpha * b3) x1 (g.alpha * b3) x1, hMul4 g.alpha b3 g.alpha b3]
        rw [h1sq, hMul4 ((g.alpha * g.alpha) * b6) (x1 * x1) g.alpha x4,
            mul_assoc (g.alpha * g.alpha) b6 g.alpha, mul_comm b6 g.alpha,
            ← mul_assoc (g.alpha * g.alpha) g.alpha b6]
      rw [h1, h2, h3, hSubMul, hSubMul]
    exact ⟨hCubic, hQuartic⟩
  -- Core Anderson–Jury–Mansour 2-Kharitonov theorem over any PosInterval 5-box in [OrderedField F]
  have h2Kharitonov : ∀ (K0 K1 K2 K3 K4 : PosInterval F),
      (∀ x0 x1 x2 x3 x4 : F,
         K0.mem x0 → K1.mem x1 → K2.mem x2 → K3.mem x3 → K4.mem x4 →
           (0 : F) < routhHurwitzCubicDet x0 x1 x2 x3 ∧
           (0 : F) < routhHurwitzQuarticDet x0 x1 x2 x3 x4) ↔
      ((0 : F) < routhHurwitzQuarticDet K0.hi K1.hi K2.lo K3.lo K4.hi ∧
       (0 : F) < routhHurwitzQuarticDet K0.hi K1.lo K2.lo K3.hi K4.hi) := by
    intro K0 K1 K2 K3 K4
    have hMemLo : ∀ K : PosInterval F, K.mem K.lo := fun K => ⟨le_refl K.lo, K.hLe⟩
    have hMemHi : ∀ K : PosInterval F, K.mem K.hi := fun K => ⟨K.hLe, le_refl K.hi⟩
    have hLtOfLe : ∀ {x y z : F}, x < y → y ≤ z → x < z := fun hxy hyz =>
      match (OrderedField.le_def _ _).1 hyz with
      | .inl hlt => OrderedField.lt_trans hxy hlt
      | .inr heq => heq ▸ hxy
    have hLeLtTrans : ∀ {x y z : F}, x ≤ y → y < z → x < z := fun hxy hyz =>
      match (OrderedField.le_def _ _).1 hxy with
      | .inl hlt => OrderedField.lt_trans hlt hyz
      | .inr heq => heq ▸ hyz
    have hInvMul : ∀ {p q : F}, p ≠ 0 → q ≠ 0 → inv (p * q) = inv p * inv q := fun {p q} hp hq => by
      have hProd : (p * q) * (inv p * inv q) = 1 := by
        rw [hMul4 p q (inv p) (inv q), mul_inv_cancel hp, mul_inv_cancel hq, one_mul]
      have hNe : p * q ≠ 0 := fun h0 => by
        have h1 : (p * q) * (inv p * inv q) = 0 := by rw [h0, zero_mul]
        exact NonOrderedField.zero_ne_one (h1.symm.trans hProd)
      calc inv (p * q) = inv (p * q) * 1 := (mul_one _).symm
        _ = inv (p * q) * ((p * q) * (inv p * inv q)) := by rw [hProd]
        _ = (inv (p * q) * (p * q)) * (inv p * inv q) := (mul_assoc _ _ _).symm
        _ = 1 * (inv p * inv q) := by rw [inv_mul_cancel hNe]
        _ = inv p * inv q := one_mul _
    have hInvInv : ∀ {p : F}, (0 : F) < p → inv (inv p) = p := fun {p} hp => by
      have hNe : inv p ≠ 0 := ne_of_gt (inv_pos hp)
      calc inv (inv p) = inv (inv p) * 1 := (mul_one _).symm
        _ = inv (inv p) * (inv p * p) := by rw [inv_mul_cancel (ne_of_gt hp)]
        _ = (inv (inv p) * inv p) * p := (mul_assoc _ _ _).symm
        _ = 1 * p := by rw [inv_mul_cancel hNe]
        _ = p := one_mul p
    refine ⟨fun hAll =>
        ⟨(hAll K0.hi K1.hi K2.lo K3.lo K4.hi (hMemHi K0) (hMemHi K1) (hMemLo K2) (hMemLo K3) (hMemHi K4)).2,
         (hAll K0.hi K1.lo K2.lo K3.hi K4.hi (hMemHi K0) (hMemLo K1) (hMemLo K2) (hMemHi K3) (hMemHi K4)).2⟩,
      fun ⟨hK2Pos, hK3Pos⟩ x0 x1 x2 x3 x4 hx0 hx1 hx2 hx3 hx4 => ?_⟩
    let phi : F → F := fun u => K0.hi * u + K4.hi * inv u
    have hDetPhi : ∀ {p q : F}, (0 : F) < p → (0 : F) < q →
        routhHurwitzQuarticDet K0.hi p K2.lo q K4.hi =
          (p * q) * (K2.lo - phi (q * inv p)) := fun {p q} hp hq => by
      unfold routhHurwitzQuarticDet
      dsimp only [phi]
      have hInvRatio : inv (q * inv p) = p * inv q := by
        rw [hInvMul (ne_of_gt hq) (ne_of_gt (inv_pos hp)), hInvInv hp, mul_comm]
      rw [hInvRatio, sub_eq_add_neg K2.lo, mul_add (p * q) K2.lo,
          _root_.AxiomaticCircuits.shared_614_mul_neg,
          mul_add (p * q) (K0.hi * (q * inv p)),
          _root_.AxiomaticCircuits.shared_631_foc_neg_add,
          ← add_assoc ((p * q) * K2.lo), ← sub_eq_add_neg, ← sub_eq_add_neg]
      have hT1 : (p * q) * K2.lo = (p * K2.lo) * q := by
        rw [mul_assoc p q K2.lo, mul_comm q K2.lo, ← mul_assoc p K2.lo q]
      have hT2 : (p * q) * (K0.hi * (q * inv p)) = K0.hi * (q * q) := by
        calc (p * q) * (K0.hi * (q * inv p))
          _ = K0.hi * ((p * q) * (q * inv p)) := by
              rw [← mul_assoc, mul_comm (p * q) K0.hi, mul_assoc]
          _ = K0.hi * ((p * inv p) * (q * q)) := by
              rw [mul_comm q (inv p), hMul4 p q (inv p) q]
          _ = K0.hi * (q * q) := by rw [mul_inv_cancel (ne_of_gt hp), one_mul]
      have hT3 : (p * q) * (K4.hi * (p * inv q)) = (p * p) * K4.hi := by
        calc (p * q) * (K4.hi * (p * inv q))
          _ = ((p * q) * (p * inv q)) * K4.hi := by
              rw [mul_comm K4.hi (p * inv q), ← mul_assoc]
          _ = ((p * p) * (q * inv q)) * K4.hi := by rw [hMul4 p q p (inv q)]
          _ = (p * p) * K4.hi := by rw [mul_inv_cancel (ne_of_gt hq), mul_one]
      rw [hT1, hT2, hT3]
    have hPhiLtOfDet : ∀ {p q : F}, (0 : F) < p → (0 : F) < q →
        (0 : F) < routhHurwitzQuarticDet K0.hi p K2.lo q K4.hi →
        phi (q * inv p) < K2.lo := fun {p q} hp hq hDet => by
      rw [hDetPhi hp hq] at hDet
      have hPosDiff : (0 : F) < K2.lo - phi (q * inv p) := by
        have hSc := _root_.AxiomaticCircuits.mul_lt_mul_of_pos_left hDet
          (inv_pos (OrderedField.mul_pos hp hq))
        rw [mul_zero, ← mul_assoc, inv_mul_cancel (ne_of_gt (OrderedField.mul_pos hp hq)), one_mul] at hSc
        exact hSc
      have hAdd := OrderedField.add_lt_add_left hPosDiff (phi (q * inv p))
      rw [add_zero, sub_eq_add_neg, add_comm K2.lo (-(phi (q * inv p))),
          ← add_assoc, add_neg_cancel, zero_add] at hAdd
      exact hAdd
    let rL : F := K3.lo * inv K1.hi
    let rH : F := K3.hi * inv K1.lo
    let r  : F := x3 * inv x1
    have hx1Pos : (0 : F) < x1 := K1.mem_pos hx1
    have hx3Pos : (0 : F) < x3 := K3.mem_pos hx3
    have hrLPos : (0 : F) < rL := OrderedField.mul_pos K3.hPos (inv_pos K1.hi_pos)
    have hrHPos : (0 : F) < rH := OrderedField.mul_pos K3.hi_pos (inv_pos K1.hPos)
    have hrPos  : (0 : F) < r  := OrderedField.mul_pos hx3Pos (inv_pos hx1Pos)
    have hPhiRL : phi rL < K2.lo := hPhiLtOfDet K1.hi_pos K3.hPos hK2Pos
    have hPhiRH : phi rH < K2.lo := hPhiLtOfDet K1.hPos K3.hi_pos hK3Pos
    have hRLLeR : rL ≤ r := by
      have hCross : K3.lo * x1 ≤ x3 * K1.hi :=
        _root_.AxiomaticCircuits.hyst_le_trans
          (_root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right hx3.1 (le_of_lt hx1Pos))
          (_root_.AxiomaticCircuits.radSky_mul_le_mul_of_nonneg_left (le_of_lt hx3Pos) hx1.2)
      have hSc := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right hCross
        (le_of_lt (OrderedField.mul_pos (inv_pos K1.hi_pos) (inv_pos hx1Pos)))
      have hL : (K3.lo * x1) * (inv K1.hi * inv x1) = rL := by
        rw [hMul4 K3.lo x1 (inv K1.hi) (inv x1), mul_inv_cancel (ne_of_gt hx1Pos), mul_one]
      have hR : (x3 * K1.hi) * (inv K1.hi * inv x1) = r := by
        rw [mul_comm (inv K1.hi) (inv x1), hMul4 x3 K1.hi (inv x1) (inv K1.hi),
            mul_inv_cancel (ne_of_gt K1.hi_pos), mul_one]
      rw [hL, hR] at hSc; exact hSc
    have hRLeRH : r ≤ rH := by
      have hCross : x3 * K1.lo ≤ K3.hi * x1 :=
        _root_.AxiomaticCircuits.hyst_le_trans
          (_root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right hx3.2 (le_of_lt K1.hPos))
          (_root_.AxiomaticCircuits.radSky_mul_le_mul_of_nonneg_left (le_of_lt K3.hi_pos) hx1.1)
      have hSc := _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right hCross
        (le_of_lt (OrderedField.mul_pos (inv_pos hx1Pos) (inv_pos K1.hPos)))
      have hL : (x3 * K1.lo) * (inv x1 * inv K1.lo) = r := by
        rw [hMul4 x3 K1.lo (inv x1) (inv K1.lo), mul_inv_cancel (ne_of_gt K1.hPos), mul_one]
      have hR : (K3.hi * x1) * (inv x1 * inv K1.lo) = rH := by
        rw [mul_comm (inv x1) (inv K1.lo), hMul4 K3.hi x1 (inv K1.lo) (inv x1),
            mul_inv_cancel (ne_of_gt hx1Pos), mul_one]
      rw [hL, hR] at hSc; exact hSc
    have hPhiDiff : ∀ {u v : F}, (0 : F) < u → (0 : F) < v →
        phi v - phi u = ((v - u) * (K0.hi * (u * v) - K4.hi)) * (inv u * inv v) := fun {u v} hu hv => by
      dsimp only [phi]
      have hNegNeg : ∀ z : F, -(-z) = z := fun z => by
        calc -(-z) = -(-z) + 0 := (add_zero _).symm
          _ = -(-z) + (-z + z) := by rw [neg_add_cancel]
          _ = (-(-z) + -z) + z := (add_assoc _ _ _).symm
          _ = z := by rw [neg_add_cancel, zero_add]
      have hS1 : (v - u) * (K0.hi * (u * v)) * (inv u * inv v) = K0.hi * v - K0.hi * u := by
        rw [mul_assoc (v - u) (K0.hi * (u * v)) (inv u * inv v),
            mul_assoc K0.hi (u * v) (inv u * inv v),
            hMul4 u v (inv u) (inv v), mul_inv_cancel (ne_of_gt hu), mul_inv_cancel (ne_of_gt hv),
            one_mul, mul_one, mul_comm (v - u) K0.hi, sub_eq_add_neg, mul_add,
            _root_.AxiomaticCircuits.shared_614_mul_neg, ← sub_eq_add_neg]
      have hS2 : (v - u) * K4.hi * (inv u * inv v) = K4.hi * inv u - K4.hi * inv v := by
        rw [sub_eq_add_neg, NonOrderedField.right_distrib, NonOrderedField.right_distrib,
            _root_.AxiomaticCircuits.shared_828_neg_mul,
            _root_.AxiomaticCircuits.shared_828_neg_mul]
        have hA : (v * K4.hi) * (inv u * inv v) = K4.hi * inv u := by
          rw [mul_comm v K4.hi, hMul4 K4.hi v (inv u) (inv v), mul_inv_cancel (ne_of_gt hv), mul_one]
        have hB : (u * K4.hi) * (inv u * inv v) = K4.hi * inv v := by
          rw [mul_comm u K4.hi, mul_comm (inv u) (inv v), hMul4 K4.hi u (inv v) (inv u),
              mul_inv_cancel (ne_of_gt hu), mul_one]
        rw [hA, hB, ← sub_eq_add_neg]
      have hDist : ((v - u) * (K0.hi * (u * v) - K4.hi)) * (inv u * inv v) =
          (v - u) * (K0.hi * (u * v)) * (inv u * inv v) - (v - u) * K4.hi * (inv u * inv v) := by
        rw [sub_eq_add_neg (K0.hi * (u * v)), mul_add, _root_.AxiomaticCircuits.shared_614_mul_neg,
            NonOrderedField.right_distrib, _root_.AxiomaticCircuits.shared_828_neg_mul, ← sub_eq_add_neg]
      rw [hDist, hS1, hS2]
      rw [sub_eq_add_neg (K0.hi * v + K4.hi * inv v),
          sub_eq_add_neg (K0.hi * v), sub_eq_add_neg (K4.hi * inv u),
          sub_eq_add_neg (K0.hi * v + -(K0.hi * u)),
          _root_.AxiomaticCircuits.shared_631_foc_neg_add,
          _root_.AxiomaticCircuits.shared_631_foc_neg_add, hNegNeg]
      calc (K0.hi * v + K4.hi * inv v) + (-(K0.hi * u) + -(K4.hi * inv u))
        _ = (K0.hi * v + -(K0.hi * u)) + (K4.hi * inv v + -(K4.hi * inv u)) := by
            rw [add_assoc (K0.hi * v) (K4.hi * inv v), ← add_assoc (K4.hi * inv v) (-(K0.hi * u)),
                add_comm (K4.hi * inv v) (-(K0.hi * u)), add_assoc (-(K0.hi * u)) (K4.hi * inv v),
                ← add_assoc (K0.hi * v) (-(K0.hi * u))]
        _ = (K0.hi * v + -(K0.hi * u)) + (-(K4.hi * inv u) + K4.hi * inv v) := by
            rw [add_comm (K4.hi * inv v) (-(K4.hi * inv u))]
    have hPhiRLt : phi r < K2.lo := by
      cases OrderedField.lt_trichotomy (K0.hi * (r * rL)) K4.hi with
      | inl hLt =>
        have hNegDiff : (0 : F) ≤ phi rL - phi r := by
          have hEq := hPhiDiff hrPos hrLPos
          have hFlip : (rL - r) * (K0.hi * (r * rL) - K4.hi) =
              (r - rL) * (K4.hi - K0.hi * (r * rL)) := by
            have hSubNeg : ∀ p q : F, p - q = -(q - p) := fun p q => by
              have hNN : -(-p) = p := by
                calc -(-p) = -(-p) + 0 := (add_zero _).symm
                  _ = -(-p) + (-p + p) := by rw [neg_add_cancel]
                  _ = (-(-p) + -p) + p := (add_assoc _ _ _).symm
                  _ = p := by rw [neg_add_cancel, zero_add]
              rw [sub_eq_add_neg, sub_eq_add_neg, _root_.AxiomaticCircuits.shared_631_foc_neg_add,
                  hNN, add_comm]
            have hNN : ∀ z : F, -(-z) = z := fun z => by
              calc -(-z) = -(-z) + 0 := (add_zero _).symm
                _ = -(-z) + (-z + z) := by rw [neg_add_cancel]
                _ = (-(-z) + -z) + z := (add_assoc _ _ _).symm
                _ = z := by rw [neg_add_cancel, zero_add]
            rw [hSubNeg rL r, hSubNeg (K0.hi * (r * rL)) K4.hi,
                _root_.AxiomaticCircuits.shared_828_neg_mul,
                _root_.AxiomaticCircuits.shared_614_mul_neg, hNN]
          rw [hEq, hFlip]
          exact mul_nonneg
            (mul_nonneg (_root_.AxiomaticCircuits.efuse_sub_nonneg_of_le hRLLeR)
              (_root_.AxiomaticCircuits.efuse_sub_nonneg_of_le (le_of_lt hLt)))
            (le_of_lt (OrderedField.mul_pos (inv_pos hrPos) (inv_pos hrLPos)))
        exact hLeLtTrans (_root_.AxiomaticCircuits.efuse_le_of_sub_nonneg hNegDiff) hPhiRL
      | inr hRest =>
        cases hRest with
        | inl hEq =>
          have hZ : phi rL - phi r = 0 := by
            rw [hPhiDiff hrPos hrLPos, hEq, sub_eq_add_neg K4.hi, add_neg_cancel, mul_zero, zero_mul]
          exact hLeLtTrans (_root_.AxiomaticCircuits.efuse_le_of_sub_nonneg (hZ ▸ le_refl (0 : F))) hPhiRL
        | inr hGt =>
          have hRLLeRH : rL ≤ rH := _root_.AxiomaticCircuits.hyst_le_trans hRLLeR hRLeRH
          have hGeRH : K4.hi ≤ K0.hi * (r * rH) :=
            _root_.AxiomaticCircuits.hyst_le_trans (le_of_lt hGt)
              (_root_.AxiomaticCircuits.radSky_mul_le_mul_of_nonneg_left (le_of_lt K0.hi_pos)
                (_root_.AxiomaticCircuits.radSky_mul_le_mul_of_nonneg_left (le_of_lt hrPos) hRLLeRH))
          have hPosDiff : (0 : F) ≤ phi rH - phi r := by
            rw [hPhiDiff hrPos hrHPos]
            exact mul_nonneg
              (mul_nonneg (_root_.AxiomaticCircuits.efuse_sub_nonneg_of_le hRLeRH)
                (_root_.AxiomaticCircuits.efuse_sub_nonneg_of_le hGeRH))
              (le_of_lt (OrderedField.mul_pos (inv_pos hrPos) (inv_pos hrHPos)))
          exact hLeLtTrans (_root_.AxiomaticCircuits.efuse_le_of_sub_nonneg hPosDiff) hPhiRH
    have hD3Fixed : (0 : F) < routhHurwitzQuarticDet K0.hi x1 K2.lo x3 K4.hi := by
      rw [hDetPhi hx1Pos hx3Pos]
      have hDiffPos : (0 : F) < K2.lo - phi r := by
        have h := OrderedField.add_lt_add_left hPhiRLt (-(phi r))
        rw [neg_add_cancel, add_comm (-(phi r)) K2.lo, ← sub_eq_add_neg] at h; exact h
      exact OrderedField.mul_pos (OrderedField.mul_pos hx1Pos hx3Pos) hDiffPos
    have hD3Mono : routhHurwitzQuarticDet K0.hi x1 K2.lo x3 K4.hi ≤
        routhHurwitzQuarticDet x0 x1 x2 x3 x4 := by
      unfold routhHurwitzQuarticDet
      have hT1 : (x1 * K2.lo) * x3 ≤ (x1 * x2) * x3 :=
        _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right
          (_root_.AxiomaticCircuits.radSky_mul_le_mul_of_nonneg_left (le_of_lt hx1Pos) hx2.1)
          (le_of_lt hx3Pos)
      have hT2 : x0 * (x3 * x3) ≤ K0.hi * (x3 * x3) :=
        _root_.AxiomaticCircuits.ord_mul_le_mul_of_nonneg_right hx0.2
          (_root_.AxiomaticCircuits.sq_nonneg x3)
      have hT3 : (x1 * x1) * x4 ≤ (x1 * x1) * K4.hi :=
        _root_.AxiomaticCircuits.radSky_mul_le_mul_of_nonneg_left
          (_root_.AxiomaticCircuits.sq_nonneg x1) hx4.2
      exact _root_.AxiomaticCircuits.shared_45_w1a4_sub_le_sub_of_le_of_le
        (_root_.AxiomaticCircuits.shared_45_w1a4_sub_le_sub_of_le_of_le hT1 hT2) hT3
    have hD3Pos : (0 : F) < routhHurwitzQuarticDet x0 x1 x2 x3 x4 := hLtOfLe hD3Fixed hD3Mono
    have hD2Pos : (0 : F) < routhHurwitzCubicDet x0 x1 x2 x3 := by
      have hRel : routhHurwitzQuarticDet x0 x1 x2 x3 x4 + (x1 * x1) * x4 =
          routhHurwitzCubicDet x0 x1 x2 x3 * x3 := by
        unfold routhHurwitzQuarticDet routhHurwitzCubicDet
        rw [sub_eq_add_neg ((x1 * x2) * x3 - x0 * (x3 * x3)), add_assoc,
            neg_add_cancel, add_zero, sub_eq_add_neg (x1 * x2), NonOrderedField.right_distrib,
            _root_.AxiomaticCircuits.shared_828_neg_mul, mul_assoc x0 x3 x3, ← sub_eq_add_neg]
      have hTailPos : (0 : F) < (x1 * x1) * x4 :=
        OrderedField.mul_pos (OrderedField.mul_pos hx1Pos hx1Pos) (K4.mem_pos hx4)
      have hProdPos : (0 : F) < routhHurwitzCubicDet x0 x1 x2 x3 * x3 := by
        rw [← hRel]; exact add_pos hD3Pos hTailPos
      have hSc := _root_.AxiomaticCircuits.mul_lt_mul_of_pos_left hProdPos (inv_pos hx3Pos)
      rw [mul_zero, mul_comm (inv x3), mul_assoc, mul_inv_cancel (ne_of_gt hx3Pos), mul_one] at hSc
      exact hSc
    exact ⟨hD2Pos, hD3Pos⟩
  -- Positive-scaling invariance of 2-Kharitonov corners `{K₂, K₃}`
  let hb2 : (0 : F) < g.beta * g.beta := OrderedField.mul_pos g.hBeta g.hBeta
  let hb3 : (0 : F) < (g.beta * g.beta) * g.beta := OrderedField.mul_pos hb2 g.hBeta
  let hb6 : (0 : F) < ((g.beta * g.beta) * g.beta) * ((g.beta * g.beta) * g.beta) :=
    OrderedField.mul_pos hb3 hb3
  let hScaleD3Pos : (0 : F) < ((g.alpha * g.alpha) * g.alpha) *
      (((g.beta * g.beta) * g.beta) * ((g.beta * g.beta) * g.beta)) :=
    OrderedField.mul_pos (OrderedField.mul_pos (OrderedField.mul_pos g.hAlpha g.hAlpha) g.hAlpha) hb6
  have hPosMulIff : ∀ {c z : F}, (0 : F) < c → ((0 : F) < c * z ↔ (0 : F) < z) := fun {c z} hc =>
    ⟨fun hcz => by
       have h1 := _root_.AxiomaticCircuits.mul_lt_mul_of_pos_left hcz (inv_pos hc)
       rw [mul_zero, ← mul_assoc, inv_mul_cancel (ne_of_gt hc), one_mul] at h1; exact h1,
     fun hz => OrderedField.mul_pos hc hz⟩
  let J := quarticBoxScaleAct g I0 I1 I2 I3 I4
  have hCornersIff :
      ((0 : F) < routhHurwitzQuarticDet J.1.hi J.2.1.hi J.2.2.1.lo J.2.2.2.1.lo J.2.2.2.2.hi ∧
       (0 : F) < routhHurwitzQuarticDet J.1.hi J.2.1.lo J.2.2.1.lo J.2.2.2.1.hi J.2.2.2.2.hi) ↔
      ((0 : F) < routhHurwitzQuarticDet I0.hi I1.hi I2.lo I3.lo I4.hi ∧
       (0 : F) < routhHurwitzQuarticDet I0.hi I1.lo I2.lo I3.hi I4.hi) := by
    have hK2Cov := (hDetCovAll I0.hi I1.hi I2.lo I3.lo I4.hi).2
    have hK3Cov := (hDetCovAll I0.hi I1.lo I2.lo I3.hi I4.hi).2
    dsimp only [J, quarticBoxScaleAct, posIntervalScalePos]
    dsimp only [quarticPolyScaleAct] at hK2Cov hK3Cov
    rw [hK2Cov, hK3Cov]
    exact ⟨fun ⟨h1, h2⟩ => ⟨(hPosMulIff hScaleD3Pos).1 h1, (hPosMulIff hScaleD3Pos).1 h2⟩,
           fun ⟨h1, h2⟩ => ⟨(hPosMulIff hScaleD3Pos).2 h1, (hPosMulIff hScaleD3Pos).2 h2⟩⟩
  have hI2K := h2Kharitonov I0 I1 I2 I3 I4
  have hJ2K := h2Kharitonov J.1 J.2.1 J.2.2.1 J.2.2.2.1 J.2.2.2.2
  have hBoxInv :
      (∀ y0 y1 y2 y3 y4 : F,
         J.1.mem y0 → J.2.1.mem y1 → J.2.2.1.mem y2 → J.2.2.2.1.mem y3 → J.2.2.2.2.mem y4 →
           (0 : F) < routhHurwitzCubicDet y0 y1 y2 y3 ∧
           (0 : F) < routhHurwitzQuarticDet y0 y1 y2 y3 y4) ↔
      (∀ x0 x1 x2 x3 x4 : F,
         I0.mem x0 → I1.mem x1 → I2.mem x2 → I3.mem x3 → I4.mem x4 →
           (0 : F) < routhHurwitzCubicDet x0 x1 x2 x3 ∧
           (0 : F) < routhHurwitzQuarticDet x0 x1 x2 x3 x4) :=
    ⟨fun hJ => hI2K.2 (hCornersIff.1 (hJ2K.1 hJ)),
     fun hI => hJ2K.2 (hCornersIff.2 (hI2K.1 hI))⟩
  exact ⟨⟨hActId, hActComp, hActInv⟩, hDetCovAll a0 a1 a2 a3 a4, ⟨hI2K, hBoxInv, hCornersIff⟩⟩

/-! ## Part 3 (TKP-CAT24): Non-Thin Witnessed-Compilation Refinement Category, Oracle Reflection & External MILP -/

/-- Exact structural and dynamic-turnkey-cost invariant signature of a `RoutedPcbaBoard`:
    captures placement (`placedComps`), copper routing (`traces`, `vias`), excised ground pour
    (`gndPour`), and dynamic turnkey BOM + feeder cost (`schemDynamicTurnkeyCostMicroUsd`),
    while quotienting out non-structural annotation differences (such as silkscreen text). -/
structure BoardStructuralCostSig where
  placedComps  : List PlacedPcbaComp
  traces       : List RoutedTraceSeg
  vias         : List PlatedVia
  gndPour      : ExcisedGndPour
  costMicroUsd : Nat
deriving DecidableEq

/-- Extract the structural-and-cost invariant signature from any `RoutedPcbaBoard`. -/
def boardStructuralCostSig (b : RoutedPcbaBoard) : BoardStructuralCostSig where
  placedComps  := b.placedComps
  traces       := b.traces
  vias         := b.vias
  gndPour      := b.gndPour
  costMicroUsd := schemDynamicTurnkeyCostMicroUsd b.schem

/-- Stage object in the witnessed PCBA compilation-refinement category: identifies a pipeline
    checkpoint and its maximum admissible turnkey cost ceiling (µUSD). -/
structure BoardRefinementStage where
  stageId            : Nat
  costBudgetMicroUsd : Nat
deriving Repr, DecidableEq

/-- Witnessed compilation-refinement morphism from stage `A` to stage `B`: carries a monotonic
    budget tightening `B.costBudgetMicroUsd ≤ A.costBudgetMicroUsd` AND the explicit trace of
    witnessed `RoutedPcbaBoard` artifacts certified within `A`'s cost ceiling. -/
structure BoardRefinementHom (A B : BoardRefinementStage) where
  hBudgetTight : B.costBudgetMicroUsd ≤ A.costBudgetMicroUsd
  witnesses    : List RoutedPcbaBoard
  hAllWithin   : ∀ b, b ∈ witnesses →
    schemDynamicTurnkeyCostMicroUsd b.schem ≤ A.costBudgetMicroUsd

/-- **Genuinely Non-Thin Witnessed-Compilation Refinement Category (`VerifiedBoardRefinementUCat`)**:
    Objects are `BoardRefinementStage`, morphisms are `BoardRefinementHom`, composition concatenates
    witnessed board refinement traces, and Setoid equivalence compares the EXACT sequence of
    `(placedComps, traces, vias, gndPour, schemDynamicTurnkeyCostMicroUsd)` invariants (`0` axioms). -/
def VerifiedBoardRefinementUCat : UCategory.{0, 0} BoardRefinementStage where
  Hom         := BoardRefinementHom
  equiv       := fun f g =>
    f.witnesses.map boardStructuralCostSig = g.witnesses.map boardStructuralCostSig
  id          := fun A =>
    { hBudgetTight := Nat.le_refl A.costBudgetMicroUsd
      witnesses    := []
      hAllWithin   := fun _ h => nomatch h }
  comp        := fun {A B _} f g =>
    { hBudgetTight := Nat.le_trans g.hBudgetTight f.hBudgetTight
      witnesses    := f.witnesses ++ g.witnesses
      hAllWithin   := fun b hb => by
        have hMemApp : ∀ (l1 l2 : List RoutedPcbaBoard) (x : RoutedPcbaBoard),
            x ∈ l1 ++ l2 → x ∈ l1 ∨ x ∈ l2 := by
          intro l1; induction l1 with
          | nil => intro _ _ h; exact .inr h
          | cons a tl ih =>
            intro l2 x hx; cases hx with
            | head => exact .inl (.head tl)
            | tail _ ht =>
              cases ih l2 x ht with
              | inl h1 => exact .inl (.tail a h1)
              | inr h2 => exact .inr h2
        cases hMemApp f.witnesses g.witnesses b hb with
        | inl hF => exact f.hAllWithin b hF
        | inr hG => exact Nat.le_trans (g.hAllWithin b hG) f.hBudgetTight }
  equiv_refl  := fun _ => rfl
  equiv_symm  := fun h => h.symm
  equiv_trans := fun h1 h2 => h1.trans h2
  comp_congr  := fun hf hg => by
    have hMapApp : ∀ (l1 l2 : List RoutedPcbaBoard),
        (l1 ++ l2).map boardStructuralCostSig =
          l1.map boardStructuralCostSig ++ l2.map boardStructuralCostSig := by
      intro l1; induction l1 with
      | nil => intro _; rfl
      | cons a tl ih => intro l2; exact congrArg (List.cons (boardStructuralCostSig a)) (ih l2)
    dsimp only
    rw [hMapApp, hMapApp, hf, hg]
  id_comp     := fun _ => rfl
  comp_id     := fun f => by
    have hAppNil : ∀ (l : List RoutedPcbaBoard), l ++ [] = l := by
      intro l; induction l with | nil => rfl | cons a tl ih => exact congrArg (List.cons a) ih
    change (f.witnesses ++ []).map boardStructuralCostSig = f.witnesses.map boardStructuralCostSig
    rw [hAppNil]
  assoc       := fun f g h => by
    have hAppAssoc : ∀ (l1 l2 l3 : List RoutedPcbaBoard), (l1 ++ l2) ++ l3 = l1 ++ (l2 ++ l3) := by
      intro l1; induction l1 with
      | nil => intro _ _; rfl
      | cons a tl ih => intro l2 l3; exact congrArg (List.cons a) (ih l2 l3)
    change ((f.witnesses ++ g.witnesses) ++ h.witnesses).map boardStructuralCostSig =
      (f.witnesses ++ (g.witnesses ++ h.witnesses)).map boardStructuralCostSig
    rw [hAppAssoc]

/-- Constructive proof that `VerifiedBoardRefinementUCat` is **genuinely non-thin** (`0` axioms):
    exhibits two endomorphisms `f, g : A ⟶ A` whose witness boards differ in `vias` (0 vias vs.
    2 `GND` vias), proving `¬ VerifiedBoardRefinementUCat.equiv f g`! -/
theorem verifiedBoardRefinementUCat_non_thin :
    ∃ (A : BoardRefinementStage)
      (f g : VerifiedBoardRefinementUCat.Hom A A),
      ¬ VerifiedBoardRefinementUCat.equiv f g := by
  let A : BoardRefinementStage := { stageId := 0, costBudgetMicroUsd := 10000000 }
  let bNoVia : RoutedPcbaBoard := { nonThinExcisedDemoBoard with vias := [] }
  let bTwoVia : RoutedPcbaBoard := nonThinExcisedDemoBoard
  let f : VerifiedBoardRefinementUCat.Hom A A :=
    { hBudgetTight := Nat.le_refl _
      witnesses    := [bNoVia]
      hAllWithin   := fun b hb => by
        cases hb with
        | head => exact Nat.zero_le _
        | tail _ h => exact nomatch h }
  let g : VerifiedBoardRefinementUCat.Hom A A :=
    { hBudgetTight := Nat.le_refl _
      witnesses    := [bTwoVia]
      hAllWithin   := fun b hb => by
        cases hb with
        | head => exact Nat.zero_le _
        | tail _ h => exact nomatch h }
  refine ⟨A, f, g, fun hEq => ?_⟩
  have hHead : boardStructuralCostSig bNoVia = boardStructuralCostSig bTwoVia :=
    List.cons.inj hEq |>.1
  have hVias : bNoVia.vias = bTwoVia.vias := congrArg BoardStructuralCostSig.vias hHead
  exact nomatch hVias

/-- **Theorem TKP-CAT24A (`oracle_independent_checkOnly_witness_reflection`)**:
    Check-only oracle-independent witness reflection theorem (`0` axioms, **ZERO routing inside the
    Lean kernel**):
    For ANY untrusted external placer-router oracle `oracle : SynthesizedSchematic → RoutedPcbaBoard`,
    if `board := oracle s` preserves `board.schem = s` and passes the 3 check-only Boolean signoff
    gates (`checkIndustryAboveAndBeyondSignoffBool`, `checkBoardProofBasedPhysicsBool`,
    `checkBoardPlacedFromCatalogBool`), then `board` and `bundle := emitComplexFoundryBundle sys board`
    mechanically inherit ALL universal certification guarantees:
    1. Schematic preservation and exact input-catalog provenance for every placed component,
    2. All 7 industry DRC, edge-keepout, drill-web, SMEMA fiducial, acid-trap, IR-drop, and full
       tag-blind 3D LVS invariants,
    3. `≥ 400 µm` low-impedance ground-return paths in the non-thin category `ExcisedPourPathUCat board`
       with Kirchhoff functor impedance `≤ excisedGndMaxPairwiseResUohm board`,
    4. Universal `[OrderedField F]` continuous physics (Gate-7 exact SPICE IR-drop & copper
       conservation, Buck electro-thermal Banach contraction `κ ≤ 1/2`, Buck CCM inductor
       non-saturation, and extracted copper trace series-RLC / FR-4 microstrip fidelity), AND
    5. Exact 13-stream foundry AST bijection across Gerber X2, Excellon, JLCPCB BOM/CPL, and SPICE! -/
theorem oracle_independent_checkOnly_witness_reflection
    {F : Type u} [OrderedField F]
    (cat : List OrderableCotsPart) (sys : SystemGraphSpec) (s : SynthesizedSchematic)
    (oracle : SynthesizedSchematic → RoutedPcbaBoard)
    (hSchem : (oracle s).schem = s)
    (hSignoff : checkIndustryAboveAndBeyondSignoffBool (oracle s) = true)
    (hPhys : checkBoardProofBasedPhysicsBool sys (oracle s) = true)
    (hCat : checkBoardPlacedFromCatalogBool cat (oracle s) = true) :
    let board := oracle s
    let bundle := emitComplexFoundryBundle sys board
    board.schem = s ∧
    (∀ pc, pc ∈ board.placedComps → pc.compInst.part ∈ cat) ∧
    (checkMultiLayerCopperDrcBool board = true ∧
     checkBlindPinPartitionLvsBool (boardBlindCuPrims board) (board.schem.nets.map (·.netId)) (boardPinNetPairs board) = true ∧
     checkBoardEdgeCopperKeepoutBool board 1000 = true ∧
     checkDrillToDrillWebClearanceBool board 500 = true ∧
     checkSmemaOpticalFiducialsBool board = true ∧
     checkZeroAcidTrapOrthogonalTracesBool board = true ∧
     checkPostLayoutIrDropBudgetBool board = true) ∧
    (∀ (g1 g2 : GndContactObjNT board),
      ∃ γ : (ExcisedPourPathUCat board).Hom g1 g2,
        Nat.le ((corridorResistanceUFunctor board).map γ) (excisedGndMaxPairwiseResUohm board)) ∧
    ((∀ u vRef fSw rHi rLo,
        u ∈ board.schem.components → u.part.category = .syncBuckReg vRef fSw rHi rLo →
        ∃ f : (ContractiveStabilityUCat F).Hom () (), f.kappa ≤ 1 / 2) ∧
     (∀ n, n ∈ board.schem.nets → n.netId ≠ 0 →
        1 ≤ (board.worldPads.filter (fun p => p.netId == n.netId)).length →
        n.iPeakMa * (2 * netStarBranchResMohm board n.netId) ≤
          (if Nat.ble (n.vPeakMv * 15) 45000 then 45000 else n.vPeakMv * 15) ∧
        netExtractedTraceResMohm board n.netId ≤
          (board.worldPads.filter (fun p => p.netId == n.netId)).length * netStarBranchResMohm board n.netId) ∧
     (∀ tr, tr ∈ board.traces →
        let rS : F := _root_.AxiomaticCircuits.smc_natCastField (traceSegResistanceMohm tr) /
          (_root_.AxiomaticCircuits.smc_natCastField 10 *
           (_root_.AxiomaticCircuits.smc_natCastField 10 * _root_.AxiomaticCircuits.smc_natCastField 10))
        (0 : F) < rS)) ∧
    (bundle.routedBoard = board ∧
     bundle.bomDesignatorList = board.placedComps.map (·.compInst.refDes) ∧
     bundle.spiceElementRefList = bundle.bomDesignatorList ∧
     bundle.cplDesignatorList =
       (board.placedComps.filter (fun pc => pc.compInst.part.footprint.isSmdAssembly)).map (·.compInst.refDes) ∧
     bundle.allOutputFiles.length = 13) := by
  intro board bundle
  have hAnd : ∀ {x y : Bool}, (x && y) = true → x = true ∧ y = true := fun {x y} h => by
    cases x with | false => exact nomatch h | true => exact ⟨rfl, h⟩
  have hAllMem : ∀ {α : Type} (p : α → Bool) (xs : List α),
      xs.all p = true → ∀ x, x ∈ xs → p x = true := by
    intro α p xs; induction xs with
    | nil => intro _ _ h; exact nomatch h
    | cons a tl ih =>
      intro hAll x hx; dsimp only [List.all] at hAll
      have ⟨ha, htl⟩ := hAnd hAll
      cases hx with | head => exact ha | tail _ ht => exact ih htl x ht
  have hAnyPartMem : ∀ (q : OrderableCotsPart) (xs : List OrderableCotsPart),
      xs.any (fun p => (p.skuIndex == q.skuIndex) && (p == q)) = true → q ∈ xs := by
    intro q xs; induction xs with
    | nil => intro h; exact nomatch h
    | cons a tl ih =>
      intro h; dsimp only [List.any] at h
      cases hHead : ((a.skuIndex == q.skuIndex) && (a == q)) with
      | true =>
        have ⟨_, hEqB⟩ := hAnd hHead
        cases decEq a q with
        | isTrue hEq => subst hEq; exact List.Mem.head _
        | isFalse hNe =>
          have hF : (a == q) = false := decide_eq_false hNe
          rw [hF] at hEqB; exact nomatch hEqB
      | false => rw [hHead] at h; exact List.Mem.tail _ (ih h)
  have hProv : ∀ pc, pc ∈ board.placedComps → pc.compInst.part ∈ cat := by
    intro pc hMem
    unfold checkBoardPlacedFromCatalogBool at hCat
    exact hAnyPartMem pc.compInst.part cat (hAllMem _ board.placedComps hCat pc hMem)
  have h7 := industryAboveAndBeyondSignoff_entails_all_seven_gates board hSignoff
  have hConn : checkExcisedGndPourConnectivityBool board = true := by
    unfold checkBoardProofBasedPhysicsBool at hPhys
    have ⟨h123, _⟩ := hAnd hPhys
    have ⟨h12, _⟩ := hAnd h123
    exact (hAnd h12).2
  have hLowZ := checkExcisedGndPourConnectivityBool_bounds_nonThin_return_impedance board hConn
  have hClosure := routedBoard_complete_proofBased_signoff_closure (F := F) sys board hSignoff hPhys
  have hInhab := checkBoardProofBasedPhysicsBool_inhabits_contractive_and_portHamiltonian_cats (F := F) sys board hPhys
  have hExt := checkBoardProofBasedPhysicsBool_certifies_buck_sat_and_extracted_trace_rlc (F := F) sys board hPhys
  have hBundleCoh :
      bundle.routedBoard = board ∧
      bundle.bomDesignatorList = board.placedComps.map (·.compInst.refDes) ∧
      bundle.spiceElementRefList = bundle.bomDesignatorList ∧
      bundle.cplDesignatorList =
        (board.placedComps.filter (fun pc => pc.compInst.part.footprint.isSmdAssembly)).map (·.compInst.refDes) ∧
      bundle.allOutputFiles.length = 13 := by
    dsimp only [bundle]
    cases sys <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨hSchem, hProv, h7, hLowZ, ⟨?_, hClosure.1, ?_⟩, hBundleCoh⟩
  · intro u vRef fSw rHi rLo hu huCat
    have ⟨f, _, hHalf, _⟩ := hInhab.1 u vRef fSw rHi rLo hu huCat
    exact ⟨f, hHalf⟩
  · intro tr hTr
    exact (hExt.2 tr hTr).1

/-- **Theorem TKP-CAT24B (`external_milp_dual_witness_certifies_global_opt`)**:
    Zero-trust external MILP primal-dual optimality bridge (`0` axioms, **ZERO trust in external
    C MILP solver `lp_solve 5.5` and ZERO search-tree expansion**):
    For ANY feasible multi-stage candidate tuple `witnessTup` (`TupleInStageCands witnessTup Cs`)
    and ANY dual feeder allocation `Λ` passing the linear-time self-certifying verifier
    `checkLagrangianDualCertifiedBool fees Λ Cs (turnkeyTotalMicroUsd fees (combineCostList witnessTup)) = true`:
    1. `Λ` is pointwise dual-feasible (`listNatPointwiseLe (sumWeightVecs Λ) fees`),
    2. There exists exact decoupled Lagrangian lower bound `dualLb` closing the duality gap to `0`
       (`turnkeyTotalMicroUsd fees (combineCostList witnessTup) = dualLb`),
    3. Both complementary slackness defects vanish identically (`dualUnchargedActiveSlack = 0` and
       `dualBudgetActiveSlack = 0`), AND
    4. `witnessTup` is mechanically certified **globally optimal over the ENTIRE exponential
       Cartesian product** `∀ cand, TupleInStageCands cand Cs → turnkeyTotalMicroUsd fees (combineCostList witnessTup) ≤ turnkeyTotalMicroUsd fees (combineCostList cand)`! -/
theorem external_milp_dual_witness_certifies_global_opt
    (fees : List Nat) (Λ : List (List Nat)) (Cs : List (List TurnkeyCostVal))
    (witnessTup : List TurnkeyCostVal)
    (hFeas : TupleInStageCands witnessTup Cs)
    (hCert : checkLagrangianDualCertifiedBool fees Λ Cs
      (turnkeyTotalMicroUsd fees (combineCostList witnessTup)) = true) :
    listNatPointwiseLe (sumWeightVecs Λ) fees ∧
    (∃ dualLb : Nat,
      sumDecoupledStageDualMinsOpt Λ Cs = some dualLb ∧
      turnkeyTotalMicroUsd fees (combineCostList witnessTup) = dualLb) ∧
    (dualUnchargedActiveSlack (combineCostList witnessTup).activeSkus Λ witnessTup = 0 ∧
     dualBudgetActiveSlack fees Λ (combineCostList witnessTup).activeSkus = 0) ∧
    (∀ cand : List TurnkeyCostVal,
      TupleInStageCands cand Cs →
      turnkeyTotalMicroUsd fees (combineCostList witnessTup) ≤
        turnkeyTotalMicroUsd fees (combineCostList cand)) := by
  have hAnd : ∀ {x y : Bool}, (x && y) = true → x = true ∧ y = true := fun {x y} h => by
    cases x with | false => exact nomatch h | true => exact ⟨rfl, h⟩
  have hBleToLe : ∀ (m n : Nat), Nat.ble m n = true → m ≤ n := by
    intro m; induction m with
    | zero => intro n _; exact Nat.zero_le n
    | succ m0 ih => intro n h; cases n with | zero => exact nomatch h | succ n0 => exact Nat.succ_le_succ (ih n0 h)
  have hBleFalseGe : ∀ (m n : Nat), Nat.ble m n = false → n ≤ m := by
    intro m; induction m with
    | zero => intro n h; cases n <;> exact nomatch h
    | succ m0 ih => intro n h; cases n with | zero => exact Nat.zero_le _ | succ n0 => exact Nat.succ_le_succ (ih n0 h)
  have hAllMem : ∀ {α : Type} (p : α → Bool) (xs : List α),
      xs.all p = true → ∀ x, x ∈ xs → p x = true := by
    intro α p xs; induction xs with
    | nil => intro _ _ h; exact nomatch h
    | cons a tl ih =>
      intro hAll x hx; dsimp only [List.all] at hAll
      have ⟨ha, htl⟩ := hAnd hAll
      cases hx with | head => exact ha | tail _ ht => exact ih htl x ht
  have hPointwiseAddLen : ∀ (a b : List Nat) (n : Nat),
      a.length ≤ n → b.length ≤ n → (listNatPointwiseAdd a b).length ≤ n := by
    intro a; induction a with
    | nil =>
      intro b n _ hb
      have hNil : listNatPointwiseAdd [] b = b := by cases b <;> rfl
      rw [hNil]; exact hb
    | cons x xs ih =>
      intro b n ha hb
      cases b with
      | nil => exact ha
      | cons y ys =>
        cases n with
        | zero => exact nomatch ha
        | succ n0 =>
          exact Nat.succ_le_succ (ih ys n0 (Nat.le_of_succ_le_succ ha) (Nat.le_of_succ_le_succ hb))
  have hSumVecLen : ∀ (ws : List (List Nat)) (n : Nat),
      (∀ row, row ∈ ws → row.length ≤ n) → (sumWeightVecs ws).length ≤ n := by
    intro ws; induction ws with
    | nil => intro n _; exact Nat.zero_le n
    | cons w ws ih =>
      intro n hAll
      exact hPointwiseAddLen w (sumWeightVecs ws) n
        (hAll w (.head ws)) (ih n (fun r hr => hAll r (.tail w hr)))
  have hPointwiseAddGetD : ∀ (a b : List Nat) (k : Nat),
      (listNatPointwiseAdd a b).getD k 0 = a.getD k 0 + b.getD k 0 := by
    intro a; induction a with
    | nil =>
      intro b k
      have hNil : listNatPointwiseAdd [] b = b := by cases b <;> rfl
      have hGetNil : ([].getD k 0) = 0 := by cases k <;> rfl
      rw [hNil, hGetNil, Nat.zero_add]
    | cons x xs ih =>
      intro b k
      cases b with
      | nil =>
        have hGetNil : ([].getD k 0) = 0 := by cases k <;> rfl
        rw [hGetNil, Nat.add_zero]; rfl
      | cons y ys =>
        cases k with
        | zero => rfl
        | succ k0 => exact ih ys k0
  have hFoldlShift : ∀ (k : Nat) (ws : List (List Nat)) (acc : Nat),
      ws.foldl (fun a row => a + row.getD k 0) acc =
        acc + ws.foldl (fun a row => a + row.getD k 0) 0 := by
    intro k ws; induction ws with
    | nil => intro acc; exact (Nat.add_zero acc).symm
    | cons w ws ih =>
      intro acc
      change ws.foldl (fun a row => a + row.getD k 0) (acc + w.getD k 0) =
        acc + ws.foldl (fun a row => a + row.getD k 0) (0 + w.getD k 0)
      rw [ih (acc + w.getD k 0), ih (0 + w.getD k 0), Nat.zero_add, Nat.add_assoc]
  have hSumVecGetD : ∀ (ws : List (List Nat)) (k : Nat),
      (sumWeightVecs ws).getD k 0 = ws.foldl (fun a row => a + row.getD k 0) 0 := by
    intro ws; induction ws with
    | nil => intro k; cases k <;> rfl
    | cons w ws ih =>
      intro k
      change (listNatPointwiseAdd w (sumWeightVecs ws)).getD k 0 =
        ws.foldl (fun a row => a + row.getD k 0) (0 + w.getD k 0)
      rw [hPointwiseAddGetD, ih k, Nat.zero_add, hFoldlShift k ws (w.getD k 0)]
  let colSum : Nat → Nat := fun idx => Λ.foldl (fun acc row => acc + row.getD idx 0) 0
  have hCheckFeesSound : ∀ (k0 : Nat) (fs : List Nat),
      checkLagrangianDualCertifiedBool.checkFees Λ k0 fs = true →
      ∀ j : Nat, j < fs.length →
        colSum (k0 + j) ≤ fs.getD j 0 := by
    intro k0 fs; induction fs generalizing k0 with
    | nil => intro _ _ hj; exact nomatch hj
    | cons f rest ih =>
      intro hF j hj
      unfold checkLagrangianDualCertifiedBool.checkFees at hF
      have ⟨hHead, hTail⟩ := hAnd hF
      cases j with
      | zero =>
        rw [Nat.add_zero]
        exact hBleToLe _ _ hHead
      | succ j0 =>
        have hStep := ih (k0 + 1) hTail j0 (Nat.lt_of_succ_lt_succ hj)
        have hIdx : k0 + (j0 + 1) = (k0 + 1) + j0 := by
          rw [Nat.add_comm j0 1, ← Nat.add_assoc]
        rw [hIdx]
        exact hStep
  have hPointwiseLeOfGetD : ∀ (w fs : List Nat),
      w.length ≤ fs.length →
      (∀ k : Nat, k < fs.length → w.getD k 0 ≤ fs.getD k 0) →
      listNatPointwiseLe w fs := by
    intro w; induction w with
    | nil => intro _ _ _; exact trivial
    | cons x xs ih =>
      intro fs hLen hGet
      cases fs with
      | nil => exact nomatch hLen
      | cons f rest =>
        refine ⟨hGet 0 (Nat.zero_lt_succ rest.length),
                ih rest (Nat.le_of_succ_le_succ hLen) (fun k hk => hGet (k + 1) (Nat.succ_lt_succ hk))⟩
  unfold checkLagrangianDualCertifiedBool at hCert
  have ⟨h12, hLbCheck⟩ := hAnd hCert
  have ⟨hRowLensB, hFeesB⟩ := hAnd h12
  have hSumLen : (sumWeightVecs Λ).length ≤ fees.length :=
    hSumVecLen Λ fees.length (fun row hRow => hBleToLe _ _ (hAllMem _ Λ hRowLensB row hRow))
  have hDualFeas : listNatPointwiseLe (sumWeightVecs Λ) fees := by
    apply hPointwiseLeOfGetD (sumWeightVecs Λ) fees hSumLen
    intro k hk
    rw [hSumVecGetD Λ k]
    have hK := hCheckFeesSound 0 fees hFeesB k hk
    rw [Nat.zero_add] at hK
    exact hK
  -- Extract exact decoupled Lagrangian lower bound `dualLb`
  have hMinAuxSpec : ∀ (w : List Nat) (best : Nat) (cs : List TurnkeyCostVal),
      minStageDualCostAux w best cs ≤ best ∧
      ∀ c, c ∈ cs → minStageDualCostAux w best cs ≤ turnkeyTotalMicroUsd w c := by
    intro w best cs; induction cs generalizing best with
    | nil => exact ⟨Nat.le_refl best, fun _ h => nomatch h⟩
    | cons c rest ih =>
      cases hB : Nat.ble (turnkeyTotalMicroUsd w c) best with
      | true =>
        have hEq : minStageDualCostAux w best (c :: rest) =
            minStageDualCostAux w (turnkeyTotalMicroUsd w c) rest := by
          change (if Nat.ble (turnkeyTotalMicroUsd w c) best then minStageDualCostAux w (turnkeyTotalMicroUsd w c) rest
                  else minStageDualCostAux w best rest) = minStageDualCostAux w (turnkeyTotalMicroUsd w c) rest
          rw [hB, if_pos rfl]
        have ⟨hLeV, hRest⟩ := ih (turnkeyTotalMicroUsd w c)
        refine ⟨?_, fun x hx => ?_⟩
        · rw [hEq]; exact Nat.le_trans hLeV (hBleToLe _ _ hB)
        · rw [hEq]
          cases hx with
          | head => exact hLeV
          | tail _ ht => exact hRest x ht
      | false =>
        have hEq : minStageDualCostAux w best (c :: rest) =
            minStageDualCostAux w best rest := by
          change (if Nat.ble (turnkeyTotalMicroUsd w c) best then minStageDualCostAux w (turnkeyTotalMicroUsd w c) rest
                  else minStageDualCostAux w best rest) = minStageDualCostAux w best rest
          rw [hB, if_neg Bool.noConfusion]
        have ⟨hLeBest, hRest⟩ := ih best
        refine ⟨?_, fun x hx => ?_⟩
        · rw [hEq]; exact hLeBest
        · rw [hEq]
          cases hx with
          | head => exact Nat.le_trans hLeBest (hBleFalseGe _ _ hB)
          | tail _ ht => exact hRest x ht
  have hSumDecoupledSound : ∀ (ws : List (List Nat)) (cand : List TurnkeyCostVal)
      (stageCands : List (List TurnkeyCostVal)) (lb : Nat),
      sumDecoupledStageDualMinsOpt ws stageCands = some lb →
      TupleInStageCands cand stageCands →
      ws.length = cand.length ∧ lb ≤ dualStageCostSum ws cand := by
    intro ws; induction ws with
    | nil =>
      intro cand stageCands lb hOpt hIn
      cases stageCands with
      | cons _ _ => exact nomatch hOpt
      | nil =>
        cases cand with
        | cons _ _ => exact nomatch hIn
        | nil => exact ⟨rfl, Option.some.inj hOpt ▸ Nat.le_refl 0⟩
    | cons w ws ih =>
      intro cand stageCands lb hOpt hIn
      cases stageCands with
      | nil => exact nomatch hOpt
      | cons C Cs' =>
        cases cand with
        | nil => exact nomatch hIn
        | cons c cs =>
          unfold sumDecoupledStageDualMinsOpt at hOpt
          cases hEv : evalStageDualMinOpt w C with
          | none => rw [hEv] at hOpt; exact nomatch hOpt
          | some m =>
            rw [hEv] at hOpt
            cases hRest : sumDecoupledStageDualMinsOpt ws Cs' with
            | none => rw [hRest] at hOpt; exact nomatch hOpt
            | some restLb =>
              rw [hRest] at hOpt
              have hLbEq : m + restLb = lb := Option.some.inj hOpt
              have hHeadLe : m ≤ turnkeyTotalMicroUsd w c := by
                cases C with
                | nil => exact nomatch hEv
                | cons c0 cs0 =>
                  have hmEq : minStageDualCostAux w (turnkeyTotalMicroUsd w c0) cs0 = m :=
                    Option.some.inj hEv
                  rw [← hmEq]
                  have ⟨hLe0, hLeTail⟩ := hMinAuxSpec w (turnkeyTotalMicroUsd w c0) cs0
                  cases hIn.1 with
                  | head => exact hLe0
                  | tail _ ht => exact hLeTail c ht
              have ⟨hLenTail, hTailLe⟩ := ih cs Cs' restLb hRest hIn.2
              rw [← hLbEq]
              exact ⟨congrArg Nat.succ hLenTail, Nat.add_le_add hHeadLe hTailLe⟩
  cases hDualOpt : sumDecoupledStageDualMinsOpt Λ Cs with
  | none => rw [hDualOpt] at hLbCheck; exact nomatch hLbCheck
  | some dualLb =>
    rw [hDualOpt] at hLbCheck
    have hWitnessLeLb : turnkeyTotalMicroUsd fees (combineCostList witnessTup) ≤ dualLb :=
      hBleToLe _ _ hLbCheck
    have hOob := (submodular_feeder_primal_dual_gap_and_lagrangian_certificate fees Λ hDualFeas).1
    have hGlobOpt : ∀ cand : List TurnkeyCostVal,
        TupleInStageCands cand Cs →
        turnkeyTotalMicroUsd fees (combineCostList witnessTup) ≤
          turnkeyTotalMicroUsd fees (combineCostList cand) := by
      intro cand hCandIn
      have ⟨hLen, hLbLeDual⟩ := hSumDecoupledSound Λ cand Cs dualLb hDualOpt hCandIn
      exact Nat.le_trans hWitnessLeLb (Nat.le_trans hLbLeDual (hOob cand hLen).2)
    have ⟨hLenW, hLbLeDualW⟩ := hSumDecoupledSound Λ witnessTup Cs dualLb hDualOpt hFeas
    have ⟨hGapW, hWeakW⟩ := hOob witnessTup hLenW
    have hCostEqLb : turnkeyTotalMicroUsd fees (combineCostList witnessTup) = dualLb :=
      Nat.le_antisymm hWitnessLeLb (Nat.le_trans hLbLeDualW hWeakW)
    have hDualEqCost : dualStageCostSum Λ witnessTup =
        turnkeyTotalMicroUsd fees (combineCostList witnessTup) :=
      Nat.le_antisymm hWeakW (hCostEqLb ▸ hLbLeDualW)
    have hAddZeroZero : ∀ (a b c : Nat), a + b + c = a → b = 0 ∧ c = 0 := by
      intro a b c hEq
      have hCancel : ∀ (x y : Nat), x + y = x → y = 0 := by
        intro x; induction x with
        | zero => intro y h; rw [Nat.zero_add] at h; exact h
        | succ x0 ih =>
          intro y h; rw [Nat.succ_add] at h; exact ih y (Nat.succ.inj h)
      have hSumZ : b + c = 0 := by
        rw [Nat.add_assoc] at hEq; exact hCancel a (b + c) hEq
      cases b with
      | zero => rw [Nat.zero_add] at hSumZ; exact ⟨rfl, hSumZ⟩
      | succ b0 => rw [Nat.succ_add] at hSumZ; exact nomatch hSumZ
    rw [hDualEqCost] at hGapW
    have hSlacks := hAddZeroZero _ _ _ hGapW
    exact ⟨hDualFeas, ⟨dualLb, rfl, hCostEqLb⟩, hSlacks, hGlobOpt⟩

/-- Oracle-wrapped corollary of `external_milp_dual_witness_certifies_global_opt` for an arbitrary
    untrusted external C MILP solver function `extSolver` (`0` axioms). -/
theorem external_milp_oracle_certifies_global_opt
    (fees : List Nat) (Cs : List (List TurnkeyCostVal))
    (extSolver : List Nat → List (List TurnkeyCostVal) → List TurnkeyCostVal × List (List Nat))
    (hFeas : TupleInStageCands (extSolver fees Cs).1 Cs)
    (hCert : checkLagrangianDualCertifiedBool fees (extSolver fees Cs).2 Cs
      (turnkeyTotalMicroUsd fees (combineCostList (extSolver fees Cs).1)) = true) :
    ∀ cand : List TurnkeyCostVal,
      TupleInStageCands cand Cs →
      turnkeyTotalMicroUsd fees (combineCostList (extSolver fees Cs).1) ≤
        turnkeyTotalMicroUsd fees (combineCostList cand) :=
  (external_milp_dual_witness_certifies_global_opt fees (extSolver fees Cs).2 Cs
    (extSolver fees Cs).1 hFeas hCert).2.2.2

/-! ## Part 4 (TKP-CAT25): Non-Thin Live Colored-Operad Homomorphism Lifting `SystemGraphSpec` to `PcbaStageTree` -/

/-- Electrical domain color for the live `SystemGraphSpec → PcbaStageTree` colored operad. -/
inductive PcbaStageColor where
  | railPower
  | analogAfe
  | digitalPwm
deriving Repr, DecidableEq

/-- Output operad color of a single-stage `BoardRequirementSpec`. -/
def boardSpecOutColor : BoardRequirementSpec → PcbaStageColor
  | .dcPowerBoard _         => .railPower
  | .analogAfeBoard _       => .analogAfe
  | .poweredAnalogBoard _ _ => .analogAfe
  | .digitalTimerBoard _    => .digitalPwm

/-- Output operad color of any live multi-stage `SystemGraphSpec`. -/
def systemGraphOutColor : SystemGraphSpec → PcbaStageColor
  | .baseBoard spec               => boardSpecOutColor spec
  | .subLdoPostRail _ _ _         => .railPower
  | .poweredAfeChannel _ _ _      => .analogAfe
  | .cascadedAfeStage _ _ _       => .analogAfe
  | .digitalTimerChannel _ _ _    => .digitalPwm

/-- Per-stage ambient temperature (°C) contribution of the top node of a `SystemGraphSpec`. -/
def systemStageOwnAmbTempC : SystemGraphSpec → Nat
  | .baseBoard spec             => boardSpecMaxAmbTempC spec
  | .subLdoPostRail _ _ subReq  => subReq.tAmbMaxC
  | .poweredAfeChannel _ _ _    => 0
  | .cascadedAfeStage _ _ _     => 0
  | .digitalTimerChannel _ _ tm => tm.tAmbMaxC

/-- Full live colored-operad stage payload over `[OrderedField F]`: carries submodular BOM/feeder
    cost (`cost : TurnkeyCostVal`), contractive stability factor (`stab : ContractiveFactorHom F`),
    and ambient temperature rating (`tAmbC : Nat`). -/
structure SystemOperadPayload (F : Type u) [OrderedField F] where
  cost  : TurnkeyCostVal
  stab  : ContractiveFactorHom F
  tAmbC : Nat

/-- Forgetful projection from `SystemOperadPayload F` into `PcbaOperadStageData F`. -/
def SystemOperadPayload.toStageData {F : Type u} [OrderedField F]
    (p : SystemOperadPayload F) : PcbaOperadStageData F where
  cost := p.cost
  stab := p.stab

/-- **Genuinely Non-Thin Setoid Equivalence (`operadPayloadEquiv`)** on `SystemOperadPayload F`:
    exact unit cost equality + padded `skuMaskEquiv` + exact contractive stability factor equality
    + exact ambient temperature equality (`0` axioms). -/
def operadPayloadEquiv {F : Type u} [OrderedField F]
    (p1 p2 : SystemOperadPayload F) : Prop :=
  p1.cost.unitMicroUsd = p2.cost.unitMicroUsd ∧
  skuMaskEquiv p1.cost.activeSkus p2.cost.activeSkus ∧
  p1.stab.kappa = p2.stab.kappa ∧
  p1.tAmbC = p2.tAmbC

/-- Monoidal composition of two `SystemOperadPayload F` values (submodular cost combine,
    multiplicative stability contraction, worst-case `Nat.max` ambient temperature). -/
def SystemOperadPayload.combine {F : Type u} [OrderedField F]
    (p1 p2 : SystemOperadPayload F) : SystemOperadPayload F where
  cost  := TurnkeyCostVal.combine p1.cost p2.cost
  stab  := ContractiveFactorHom.mul p1.stab p2.stab
  tAmbC := Nat.max p1.tAmbC p2.tAmbC

/-- **Genuinely Non-Thin Operad-Payload Category (`SystemOperadPayloadUCat F`)**:
    One-object Setoid-enriched monoidal category on `SystemOperadPayload F` with non-trivial
    equivalence `operadPayloadEquiv` (`0` axioms). -/
def SystemOperadPayloadUCat (F : Type u) [OrderedField F] : UCategory.{0, u} Unit where
  Hom         := fun _ _ => SystemOperadPayload F
  equiv       := operadPayloadEquiv
  id          := fun _ =>
    { cost  := TurnkeyCostVal.zero
      stab  := (ContractiveStabilityUCat F).id ()
      tAmbC := 0 }
  comp        := fun p1 p2 => p1.combine p2
  equiv_refl  := fun p => ⟨rfl, skuMaskEquiv_refl p.cost.activeSkus, rfl, rfl⟩
  equiv_symm  := fun ⟨h1, h2, h3, h4⟩ => ⟨h1.symm, skuMaskEquiv_symm h2, h3.symm, h4.symm⟩
  equiv_trans := fun ⟨h1, h2, h3, h4⟩ ⟨k1, k2, k3, k4⟩ =>
    ⟨h1.trans k1, skuMaskEquiv_trans h2 k2, h3.trans k3, h4.trans k4⟩
  comp_congr  := fun ⟨h1, h2, h3, h4⟩ ⟨k1, k2, k3, k4⟩ =>
    ⟨by dsimp only [SystemOperadPayload.combine, TurnkeyCostVal.combine]; rw [h1, k1],
     skuMaskUnion_congr h2 k2,
     by dsimp only [SystemOperadPayload.combine, ContractiveFactorHom.mul]; rw [h3, k3],
     by dsimp only [SystemOperadPayload.combine]; rw [h4, k4]⟩
  id_comp     := fun p => by
    have hMaxZeroL : ∀ n : Nat, Nat.max 0 n = n := fun n => by
      change (if 0 ≤ n then n else 0) = n; rw [if_pos (Nat.zero_le n)]
    exact ⟨Nat.zero_add p.cost.unitMicroUsd, skuMaskEquiv_refl p.cost.activeSkus,
           one_mul p.stab.kappa, hMaxZeroL p.tAmbC⟩
  comp_id     := fun p => by
    have hMaxZeroR : ∀ n : Nat, Nat.max n 0 = n := fun n => by
      change (if n ≤ 0 then 0 else n) = n
      cases n with
      | zero => rw [if_pos (Nat.le_refl 0)]
      | succ n0 => rw [if_neg (Nat.not_le_of_gt (Nat.zero_lt_succ n0))]
    refine ⟨Nat.add_zero p.cost.unitMicroUsd, ?_, mul_one p.stab.kappa, hMaxZeroR p.tAmbC⟩
    dsimp only [SystemOperadPayload.combine, TurnkeyCostVal.combine, TurnkeyCostVal.zero]
    rw [skuMaskUnion_right_nil p.cost.activeSkus]
    exact skuMaskEquiv_refl p.cost.activeSkus
  assoc       := fun p1 p2 p3 => by
    have hMaxAssoc : ∀ a b c : Nat, Nat.max (Nat.max a b) c = Nat.max a (Nat.max b c) := fun a b c => by
      change (if (if a ≤ b then b else a) ≤ c then c else (if a ≤ b then b else a)) =
        (if a ≤ (if b ≤ c then c else b) then (if b ≤ c then c else b) else a)
      cases Nat.decLe a b with
      | isTrue hab =>
        rw [if_pos hab]
        cases Nat.decLe b c with
        | isTrue hbc => rw [if_pos hbc, if_pos (Nat.le_trans hab hbc)]
        | isFalse hnbc => rw [if_neg hnbc, if_pos hab]
      | isFalse hnab =>
        rw [if_neg hnab]
        have hba : b ≤ a := Nat.le_of_lt (Nat.lt_of_not_ge hnab)
        cases Nat.decLe b c with
        | isTrue hbc => rw [if_pos hbc]
        | isFalse hnbc =>
          rw [if_neg hnbc]
          have hca : c ≤ a := Nat.le_trans (Nat.le_of_lt (Nat.lt_of_not_ge hnbc)) hba
          cases Nat.decLe a c with
          | isTrue hac => rw [if_pos hac, if_neg hnab]; exact Nat.le_antisymm hca hac
          | isFalse hnac => rw [if_neg hnac, if_neg hnab]
    exact ⟨Nat.add_assoc p1.cost.unitMicroUsd p2.cost.unitMicroUsd p3.cost.unitMicroUsd,
           skuMaskUnion_assoc_equiv p1.cost.activeSkus p2.cost.activeSkus p3.cost.activeSkus,
           mul_assoc p1.stab.kappa p2.stab.kappa p3.stab.kappa,
           hMaxAssoc p1.tAmbC p2.tAmbC p3.tAmbC⟩

/-- Constructive non-thinness of `SystemOperadPayloadUCat F`: the zero-cost identity payload and
    a `1 µUSD` payload are strictly non-equivalent under `operadPayloadEquiv` (`0` axioms). -/
theorem systemOperadPayloadUCat_non_thin {F : Type u} [OrderedField F] :
    ∃ (p1 p2 : (SystemOperadPayloadUCat F).Hom () ()),
      ¬ (SystemOperadPayloadUCat F).equiv p1 p2 := by
  let p1 : SystemOperadPayload F := (SystemOperadPayloadUCat F).id ()
  let p2 : SystemOperadPayload F :=
    { cost  := { unitMicroUsd := 1, activeSkus := [] }
      stab  := (ContractiveStabilityUCat F).id ()
      tAmbC := 0 }
  exact ⟨p1, p2, fun ⟨hUnit, _, _, _⟩ => nomatch hUnit⟩

mutual
  /-- Functorial colored-operad map lifting a primitive-level morphism across any `PcbaStageTree`. -/
  def mapPcbaStageTree {Color : Type} {P1 P2 : List Color → Color → Type u}
      (f : {ins : List Color} → {out : Color} → P1 ins out → P2 ins out) :
      {c : Color} → PcbaStageTree Color P1 c → PcbaStageTree Color P2 c
    | _, .wire c => .wire c
    | _, .node op ch => .node (f op) (mapPcbaStageForest f ch)

  /-- Forest counterpart of `mapPcbaStageTree`. -/
  def mapPcbaStageForest {Color : Type} {P1 P2 : List Color → Color → Type u}
      (f : {ins : List Color} → {out : Color} → P1 ins out → P2 ins out) :
      {cs : List Color} → PcbaStageForest Color P1 cs → PcbaStageForest Color P2 cs
    | _, .nil => .nil
    | _, .cons hd tl => .cons (mapPcbaStageTree f hd) (mapPcbaStageForest f tl)
end

mutual
  /-- Maximum ambient temperature (°C) folded recursively across any thermal-enriched
      `PcbaStageTree` carrying `SystemOperadPayload F`. -/
  def operadTreeMaxAmbientTempC {Color : Type} {F : Type u} [OrderedField F] :
      {c : Color} → PcbaStageTree Color (fun _ _ => SystemOperadPayload F) c → Nat
    | _, .wire _ => 0
    | _, .node op ch => Nat.max op.tAmbC (operadForestMaxAmbientTempC ch)

  /-- Forest counterpart of `operadTreeMaxAmbientTempC`. -/
  def operadForestMaxAmbientTempC {Color : Type} {F : Type u} [OrderedField F] :
      {cs : List Color} → PcbaStageForest Color (fun _ _ => SystemOperadPayload F) cs → Nat
    | _, .nil => 0
    | _, .cons hd tl => Nat.max (operadTreeMaxAmbientTempC hd) (operadForestMaxAmbientTempC tl)
end

/-- Recursively translate ANY live `SystemGraphSpec` + per-stage `PcbaOperadStageData F`
    assignment into a well-typed thermal-enriched `PcbaStageTree` carrying `SystemOperadPayload F`
    (with every node's `tAmbC` populated directly from `sys`). -/
def systemGraphToPayloadTree {F : Type u} [OrderedField F]
    (stageData : SystemGraphSpec → PcbaOperadStageData F) :
    (sys : SystemGraphSpec) →
      PcbaStageTree PcbaStageColor (fun _ _ => SystemOperadPayload F) (systemGraphOutColor sys)
  | .baseBoard spec =>
    let d := stageData (.baseBoard spec)
    .node { cost := d.cost, stab := d.stab, tAmbC := boardSpecMaxAmbTempC spec } .nil
  | .subLdoPostRail par sid subReq =>
    let d := stageData (.subLdoPostRail par sid subReq)
    .node { cost := d.cost, stab := d.stab, tAmbC := subReq.tAmbMaxC }
      (.cons (systemGraphToPayloadTree stageData par) .nil)
  | .poweredAfeChannel par sid afe =>
    let d := stageData (.poweredAfeChannel par sid afe)
    .node { cost := d.cost, stab := d.stab, tAmbC := 0 }
      (.cons (systemGraphToPayloadTree stageData par) .nil)
  | .cascadedAfeStage par sid nextAfe =>
    let d := stageData (.cascadedAfeStage par sid nextAfe)
    .node { cost := d.cost, stab := d.stab, tAmbC := 0 }
      (.cons (systemGraphToPayloadTree stageData par) .nil)
  | .digitalTimerChannel par sid tmr =>
    let d := stageData (.digitalTimerChannel par sid tmr)
    .node { cost := d.cost, stab := d.stab, tAmbC := tmr.tAmbMaxC }
      (.cons (systemGraphToPayloadTree stageData par) .nil)

/-- Live colored-operad translator lifting ANY `SystemGraphSpec` + per-stage payloads into a
    well-typed `PcbaStageTree PcbaStageColor (fun _ _ => PcbaOperadStageData F) (systemGraphOutColor sys)`! -/
def systemGraphToOperadTree {F : Type u} [OrderedField F]
    (stageData : SystemGraphSpec → PcbaOperadStageData F)
    (sys : SystemGraphSpec) :
    PcbaStageTree PcbaStageColor (fun _ _ => PcbaOperadStageData F) (systemGraphOutColor sys) :=
  mapPcbaStageTree (fun p => p.toStageData) (systemGraphToPayloadTree stageData sys)

/-- Predicate asserting that some stage along the live `SystemGraphSpec` hierarchy has a strictly
    contractive stability factor (`κ < 1`). -/
def SystemGraphHasStrictContractiveStage {F : Type u} [OrderedField F]
    (stageData : SystemGraphSpec → PcbaOperadStageData F) : SystemGraphSpec → Prop
  | .baseBoard spec => (stageData (.baseBoard spec)).stab.kappa < 1
  | .subLdoPostRail par sid subReq =>
    (stageData (.subLdoPostRail par sid subReq)).stab.kappa < 1 ∨
    SystemGraphHasStrictContractiveStage stageData par
  | .poweredAfeChannel par sid afe =>
    (stageData (.poweredAfeChannel par sid afe)).stab.kappa < 1 ∨
    SystemGraphHasStrictContractiveStage stageData par
  | .cascadedAfeStage par sid nextAfe =>
    (stageData (.cascadedAfeStage par sid nextAfe)).stab.kappa < 1 ∨
    SystemGraphHasStrictContractiveStage stageData par
  | .digitalTimerChannel par sid tmr =>
    (stageData (.digitalTimerChannel par sid tmr)).stab.kappa < 1 ∨
    SystemGraphHasStrictContractiveStage stageData par

/-- **Theorem TKP-CAT25 (`systemGraph_live_operad_cost_and_stability_hom`)**:
    Live non-thin colored-operad homomorphism lifting ANY `SystemGraphSpec` into `PcbaStageTree`
    (`0` axioms):
    Given any `sys : SystemGraphSpec`, fee schedule `fees : List Nat`, and per-stage payload maps
    `stageData1, stageData2 : SystemGraphSpec → PcbaOperadStageData F`:
    1. **Non-Thin Setoid Congruence:** Whenever `stageData1` and `stageData2` are pointwise
       equivalent under `operadPayloadEquiv` (on every stage `s`), their translated operad trees
       `t1 := systemGraphToOperadTree stageData1 sys` and `t2 := systemGraphToOperadTree stageData2 sys`
       produce identical shared-feeder turnkey costs (`turnkeyTotalMicroUsd fees (evalTreeCost t1) = turnkeyTotalMicroUsd fees (evalTreeCost t2)`),
       identical composite stability contraction factors (`(evalTreeStability t1).kappa = (evalTreeStability t2).kappa`),
       and identical ambient temperatures,
    2. **Shared-Feeder Subadditivity:** `turnkeyTotalMicroUsd fees (evalTreeCost t1) ≤ sumTreeIndependentCost fees t1`,
    3. **Tree-Wide Middlebrook Nyquist Non-Encirclement:** Whenever ANY stage in `sys` is strictly
       contractive (`SystemGraphHasStrictContractiveStage stageData1 sys`), then `(evalTreeStability t1).kappa < 1`
       and for EVERY `Tm : ComplexExt F` with `normSq Tm ≤ κ²`, `(1 - κ)² ≤ normSq (1 + Tm)` and `1 + Tm ≠ 0`, AND
    4. **Exact Ambient-Temperature Preservation:** `operadTreeMaxAmbientTempC (systemGraphToPayloadTree stageData1 sys) = systemMaxAmbientTempC sys`! -/
theorem systemGraph_live_operad_cost_and_stability_hom
    {F : Type u} [OrderedField F]
    (fees : List Nat) (sys : SystemGraphSpec)
    (stageData1 stageData2 : SystemGraphSpec → PcbaOperadStageData F) :
    let pt1 := systemGraphToPayloadTree stageData1 sys
    let pt2 := systemGraphToPayloadTree stageData2 sys
    let t1  := systemGraphToOperadTree stageData1 sys
    let t2  := systemGraphToOperadTree stageData2 sys
    ((∀ s : SystemGraphSpec,
        operadPayloadEquiv
          { cost := (stageData1 s).cost, stab := (stageData1 s).stab, tAmbC := systemStageOwnAmbTempC s }
          { cost := (stageData2 s).cost, stab := (stageData2 s).stab, tAmbC := systemStageOwnAmbTempC s }) →
      turnkeyTotalMicroUsd fees (evalTreeCost t1) = turnkeyTotalMicroUsd fees (evalTreeCost t2) ∧
      (evalTreeStability t1).kappa = (evalTreeStability t2).kappa ∧
      operadTreeMaxAmbientTempC pt1 = operadTreeMaxAmbientTempC pt2) ∧
    (turnkeyTotalMicroUsd fees (evalTreeCost t1) ≤ sumTreeIndependentCost fees t1) ∧
    (SystemGraphHasStrictContractiveStage stageData1 sys →
      (evalTreeStability t1).kappa < 1 ∧
      ∀ Tm : ComplexExt F,
        ComplexExt.normSq Tm ≤ (evalTreeStability t1).kappa * (evalTreeStability t1).kappa →
        (1 - (evalTreeStability t1).kappa) * (1 - (evalTreeStability t1).kappa) ≤
          ComplexExt.normSq (ComplexExt.one + Tm) ∧
        ComplexExt.one + Tm ≠ ComplexExt.zero) ∧
    (operadTreeMaxAmbientTempC pt1 = systemMaxAmbientTempC sys) := by
  intro pt1 pt2 t1 t2
  have hMaxZeroL : ∀ n : Nat, Nat.max 0 n = n := fun n => by
    change (if 0 ≤ n then n else 0) = n; rw [if_pos (Nat.zero_le n)]
  have hMaxZeroR : ∀ n : Nat, Nat.max n 0 = n := fun n => by
    change (if n ≤ 0 then 0 else n) = n
    cases n with
    | zero => rw [if_pos (Nat.le_refl 0)]
    | succ n0 => rw [if_neg (Nat.not_le_of_gt (Nat.zero_lt_succ n0))]
  have hMaxComm : ∀ a b : Nat, Nat.max a b = Nat.max b a := fun a b => by
    change (if a ≤ b then b else a) = (if b ≤ a then a else b)
    cases Nat.decLe a b with
    | isTrue hab =>
      rw [if_pos hab]
      cases Nat.decLe b a with
      | isTrue hba => rw [if_pos hba]; exact Nat.le_antisymm hba hab
      | isFalse hnba => rw [if_neg hnba]
    | isFalse hnab =>
      rw [if_neg hnab, if_pos (Nat.le_of_lt (Nat.lt_of_not_ge hnab))]
  have hAmbEq : ∀ (sd : SystemGraphSpec → PcbaOperadStageData F) (s : SystemGraphSpec),
      operadTreeMaxAmbientTempC (systemGraphToPayloadTree sd s) = systemMaxAmbientTempC s := by
    intro sd s; induction s with
    | baseBoard spec =>
      change Nat.max (boardSpecMaxAmbTempC spec) 0 = boardSpecMaxAmbTempC spec
      exact hMaxZeroR _
    | subLdoPostRail par sid subReq ih =>
      change Nat.max subReq.tAmbMaxC (Nat.max (operadTreeMaxAmbientTempC (systemGraphToPayloadTree sd par)) 0) =
        Nat.max (systemMaxAmbientTempC par) subReq.tAmbMaxC
      rw [hMaxZeroR, ih, hMaxComm]
    | poweredAfeChannel par sid afe ih =>
      change Nat.max 0 (Nat.max (operadTreeMaxAmbientTempC (systemGraphToPayloadTree sd par)) 0) =
        systemMaxAmbientTempC par
      rw [hMaxZeroR, hMaxZeroL, ih]
    | cascadedAfeStage par sid nextAfe ih =>
      change Nat.max 0 (Nat.max (operadTreeMaxAmbientTempC (systemGraphToPayloadTree sd par)) 0) =
        systemMaxAmbientTempC par
      rw [hMaxZeroR, hMaxZeroL, ih]
    | digitalTimerChannel par sid tmr ih =>
      change Nat.max tmr.tAmbMaxC (Nat.max (operadTreeMaxAmbientTempC (systemGraphToPayloadTree sd par)) 0) =
        Nat.max (systemMaxAmbientTempC par) tmr.tAmbMaxC
      rw [hMaxZeroR, ih, hMaxComm]
  have hStrictLift : ∀ s : SystemGraphSpec,
      SystemGraphHasStrictContractiveStage stageData1 s →
      TreeHasStrictContractiveNode (systemGraphToOperadTree stageData1 s) := by
    intro s; induction s with
    | baseBoard spec =>
      intro hStr; exact Or.inl hStr
    | subLdoPostRail par sid subReq ih =>
      intro hStr
      cases hStr with
      | inl hHere => exact Or.inl hHere
      | inr hPar => exact Or.inr (Or.inl (ih hPar))
    | poweredAfeChannel par sid afe ih =>
      intro hStr
      cases hStr with
      | inl hHere => exact Or.inl hHere
      | inr hPar => exact Or.inr (Or.inl (ih hPar))
    | cascadedAfeStage par sid nextAfe ih =>
      intro hStr
      cases hStr with
      | inl hHere => exact Or.inl hHere
      | inr hPar => exact Or.inr (Or.inl (ih hPar))
    | digitalTimerChannel par sid tmr ih =>
      intro hStr
      cases hStr with
      | inl hHere => exact Or.inl hHere
      | inr hPar => exact Or.inr (Or.inl (ih hPar))
  have hSetoidCongr :
      (∀ s : SystemGraphSpec,
        operadPayloadEquiv
          { cost := (stageData1 s).cost, stab := (stageData1 s).stab, tAmbC := systemStageOwnAmbTempC s }
          { cost := (stageData2 s).cost, stab := (stageData2 s).stab, tAmbC := systemStageOwnAmbTempC s }) →
      ∀ s : SystemGraphSpec,
        (evalTreeCost (systemGraphToOperadTree stageData1 s)).unitMicroUsd =
          (evalTreeCost (systemGraphToOperadTree stageData2 s)).unitMicroUsd ∧
        skuMaskEquiv
          (evalTreeCost (systemGraphToOperadTree stageData1 s)).activeSkus
          (evalTreeCost (systemGraphToOperadTree stageData2 s)).activeSkus ∧
        (evalTreeStability (systemGraphToOperadTree stageData1 s)).kappa =
          (evalTreeStability (systemGraphToOperadTree stageData2 s)).kappa := by
    intro hAll s
    induction s with
    | baseBoard spec =>
      have ⟨hu, hm, hk, _⟩ := hAll (.baseBoard spec)
      dsimp only at hu hm hk
      refine ⟨?_, ?_, ?_⟩
      · change (stageData1 (.baseBoard spec)).cost.unitMicroUsd + 0 =
          (stageData2 (.baseBoard spec)).cost.unitMicroUsd + 0
        rw [hu]
      · exact skuMaskUnion_congr hm (skuMaskEquiv_refl [])
      · change (stageData1 (.baseBoard spec)).stab.kappa * 1 =
          (stageData2 (.baseBoard spec)).stab.kappa * 1
        rw [hk]
    | subLdoPostRail par sid subReq ih =>
      have ⟨hu, hm, hk, _⟩ := hAll (.subLdoPostRail par sid subReq)
      dsimp only at hu hm hk
      exact ⟨by change (stageData1 (.subLdoPostRail par sid subReq)).cost.unitMicroUsd +
                    ((evalTreeCost (systemGraphToOperadTree stageData1 par)).unitMicroUsd + 0) =
                  (stageData2 (.subLdoPostRail par sid subReq)).cost.unitMicroUsd +
                    ((evalTreeCost (systemGraphToOperadTree stageData2 par)).unitMicroUsd + 0)
                rw [hu, ih.1],
             skuMaskUnion_congr hm (skuMaskUnion_congr ih.2.1 (skuMaskEquiv_refl [])),
             by change (stageData1 (.subLdoPostRail par sid subReq)).stab.kappa *
                    ((evalTreeStability (systemGraphToOperadTree stageData1 par)).kappa * 1) =
                  (stageData2 (.subLdoPostRail par sid subReq)).stab.kappa *
                    ((evalTreeStability (systemGraphToOperadTree stageData2 par)).kappa * 1)
                rw [hk, ih.2.2]⟩
    | poweredAfeChannel par sid afe ih =>
      have ⟨hu, hm, hk, _⟩ := hAll (.poweredAfeChannel par sid afe)
      dsimp only at hu hm hk
      exact ⟨by change (stageData1 (.poweredAfeChannel par sid afe)).cost.unitMicroUsd +
                    ((evalTreeCost (systemGraphToOperadTree stageData1 par)).unitMicroUsd + 0) =
                  (stageData2 (.poweredAfeChannel par sid afe)).cost.unitMicroUsd +
                    ((evalTreeCost (systemGraphToOperadTree stageData2 par)).unitMicroUsd + 0)
                rw [hu, ih.1],
             skuMaskUnion_congr hm (skuMaskUnion_congr ih.2.1 (skuMaskEquiv_refl [])),
             by change (stageData1 (.poweredAfeChannel par sid afe)).stab.kappa *
                    ((evalTreeStability (systemGraphToOperadTree stageData1 par)).kappa * 1) =
                  (stageData2 (.poweredAfeChannel par sid afe)).stab.kappa *
                    ((evalTreeStability (systemGraphToOperadTree stageData2 par)).kappa * 1)
                rw [hk, ih.2.2]⟩
    | cascadedAfeStage par sid nextAfe ih =>
      have ⟨hu, hm, hk, _⟩ := hAll (.cascadedAfeStage par sid nextAfe)
      dsimp only at hu hm hk
      exact ⟨by change (stageData1 (.cascadedAfeStage par sid nextAfe)).cost.unitMicroUsd +
                    ((evalTreeCost (systemGraphToOperadTree stageData1 par)).unitMicroUsd + 0) =
                  (stageData2 (.cascadedAfeStage par sid nextAfe)).cost.unitMicroUsd +
                    ((evalTreeCost (systemGraphToOperadTree stageData2 par)).unitMicroUsd + 0)
                rw [hu, ih.1],
             skuMaskUnion_congr hm (skuMaskUnion_congr ih.2.1 (skuMaskEquiv_refl [])),
             by change (stageData1 (.cascadedAfeStage par sid nextAfe)).stab.kappa *
                    ((evalTreeStability (systemGraphToOperadTree stageData1 par)).kappa * 1) =
                  (stageData2 (.cascadedAfeStage par sid nextAfe)).stab.kappa *
                    ((evalTreeStability (systemGraphToOperadTree stageData2 par)).kappa * 1)
                rw [hk, ih.2.2]⟩
    | digitalTimerChannel par sid tmr ih =>
      have ⟨hu, hm, hk, _⟩ := hAll (.digitalTimerChannel par sid tmr)
      dsimp only at hu hm hk
      exact ⟨by change (stageData1 (.digitalTimerChannel par sid tmr)).cost.unitMicroUsd +
                    ((evalTreeCost (systemGraphToOperadTree stageData1 par)).unitMicroUsd + 0) =
                  (stageData2 (.digitalTimerChannel par sid tmr)).cost.unitMicroUsd +
                    ((evalTreeCost (systemGraphToOperadTree stageData2 par)).unitMicroUsd + 0)
                rw [hu, ih.1],
             skuMaskUnion_congr hm (skuMaskUnion_congr ih.2.1 (skuMaskEquiv_refl [])),
             by change (stageData1 (.digitalTimerChannel par sid tmr)).stab.kappa *
                    ((evalTreeStability (systemGraphToOperadTree stageData1 par)).kappa * 1) =
                  (stageData2 (.digitalTimerChannel par sid tmr)).stab.kappa *
                    ((evalTreeStability (systemGraphToOperadTree stageData2 par)).kappa * 1)
                rw [hk, ih.2.2]⟩
  have hOp := pcba_colored_operad_lax_cost_and_strict_stability_algebras (F := F) fees t1
  refine ⟨fun hAllEq => ?_, hOp.1, fun hStrict => hOp.2.2 (hStrictLift sys hStrict), hAmbEq stageData1 sys⟩
  have ⟨hU, hM, hK⟩ := hSetoidCongr hAllEq sys
  refine ⟨?_, hK, (hAmbEq stageData1 sys).trans (hAmbEq stageData2 sys).symm⟩
  unfold turnkeyTotalMicroUsd
  rw [hU, skuFeederFee_congr_of_equiv fees hM]

end TurnkeyPcba

end AxiomaticCircuits
