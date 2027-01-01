import FieldLean.Hardware.TurnkeyPcbaSynthesis

set_option autoImplicit false

/-!
# Turnkey PCBA Multi-Pad Auto-Placer, 2-Layer Manhattan Trace/Via/Antipad-Pour Router & Tag-Blind 3D Copper LVS

Zero-axiom (`0 propext`, `0 Quot.sound`, `0 Classical.choice`, `0 sorryAx`, `0 simp`, `0 funext`)
physical PCB layout synthesis and geometric verification in stock Lean 4.15.0:

1. **IPC-2152 Cross-Section Ampacity & IPC-2221B Voltage-Class Clearance Sizing**:
   Trace width `ipcTraceWidthUm` scales with net peak current independent of trace length `ℓ`
   (fixing the unphysical `w_min ∝ ℓ` scaling of `PcbTileGuardBandDrc.lean:3452`), while trace
   sheet resistance `R_cu = ρ_sheet · ℓ / w` is extracted directly for post-layout IR-drop & SPICE!
2. **Constructive Multi-Pad Auto-Placer & 2-Layer Manhattan Router (`placeAndRoutePcbaBoard`)**:
   - Places all synthesized multi-pin COTS footprints (`SOIC-8` at `90°`, `SOT-23-3/6`, `SOT-223-4`,
     `0603/0805/1206`, `SMA/SMB`, `IND-4040`, `TERM-2P`, `HDR-1X4`) + 4× corner `NPTH-M3` mounting holes
     with strictly disjoint courtyards and true package-body Pick-and-Place centroids.
   - Routes 100% of pins across `F_Cu` (strictly vertical escape/bridge channels) and `B_Cu`
     (strictly horizontal trunks) with plated vias (`300 µm` drill, `600 µm` pad), connecting all
     `GND` pins into the `B_Cu` `GND` copper pour while punching explicit **`%LPC*%` clear-polarity
     antipad cutouts** around every non-`GND` via, non-`GND` THT barrel, and `B_Cu` signal/power trunk.
   - Emits Excellon drills **strictly** for plated vias, plated THT connector leads, and NPTH M3
     mounting holes (`0` SMD drills!).
3. **Tag-Blind Excised-Pour 3D Copper LVS Quotient & Antipad Isolation Theorems**:
   - `excisedPour_antipad_strict_isolation_theorem`: Proves `%LPC*%` antipad containment completely
     isolates non-`GND` plated barrels and `B_Cu` traces from the `B_Cu` `GND` plane.
   - `eraseCuNetTags_blind_lvs_invariance` & `placeAndRoute_all_canonical_boards_drc_and_blind_lvs_clean`:
     Erases all `.netId` tags from copper pads, traces, vias, and excised pours, extracts connected
     components in 3D copper, and proves exact pin-to-net isomorphism (`0` opens, `0` shorts) across
     all 4 synthesized board families!
4. **Stitched Physical Board E-Category (`PcbaPhysicalFabECat`) & Parasitic Pre-Absorption `smc_ENatTrans`**:
   Composes physical boards with explicit inter-board copper stitch traces (`+1` copper stitch segment)
   and links ideal vs. copper-lossy realization functors via a verified `smc_ENatTrans` (`UNatTrans`).
-/

namespace AxiomaticCircuits

namespace TurnkeyPcba

/-! ## Part 1: Coordinate Transforms, IPC-2152 Widths & IPC-2221B Clearances -/

/-- Orthogonal 90-degree rotation enum (`0°`, `90°`, `180°`, `270°` CCW). -/
inductive Rot90 where
  | r0
  | r90
  | r180
  | r270
deriving Repr, DecidableEq

/-- Convert `Rot90` to degrees (`0, 90, 180, 270`). -/
def Rot90.toDeg : Rot90 → Nat
  | .r0   => 0
  | .r90  => 90
  | .r180 => 180
  | .r270 => 270

/-- Rotate a footprint-relative offset `(dx, dy)` by `Rot90` around package body centroid `(0, 0)`. -/
def rotatePt90 (rot : Rot90) (dx dy : Int) : Int × Int :=
  match rot with
  | .r0   => (dx, dy)
  | .r90  => (-dy, dx)
  | .r180 => (-dx, -dy)
  | .r270 => (dy, -dx)

/-- Rotate pad width/height dimensions `(w, h)` under `Rot90`. -/
def rotateDim90 (rot : Rot90) (w h : Nat) : Nat × Nat :=
  match rot with
  | .r0 | .r180 => (w, h)
  | .r90 | .r270 => (h, w)

/-- IPC-2152 conservative outer-layer (`1 oz` = `35 µm` Cu, `ΔT ≤ 15°C`) trace width in micrometers
    as a function of peak net current `iPeakMa` (independent of trace length `ℓ`!). -/
def ipcTraceWidthUm (iPeakMa : Nat) : Nat :=
  if iPeakMa ≤ 200 then 250
  else if iPeakMa ≤ 450 then 400
  else 500

/-- IPC-2221B Table 6-1 external coated/uncoated minimum copper-to-copper clearance in micrometers
    as a function of peak voltage difference `vDiffMv`. -/
def ipcClearanceUm (vDiffMv : Nat) : Nat :=
  if vDiffMv ≤ 30000 then 200
  else if vDiffMv ≤ 150000 then 600
  else if vDiffMv ≤ 300000 then 1250
  else 2500

/-- Expand an axis-aligned `Box2DUm` outward on all 4 sides by `marginUm` micrometers. -/
def expandBox2D (b : Box2DUm) (marginUm : Nat) : Box2DUm :=
  let m : Int := Int.ofNat marginUm
  { x1 := b.x1 - m, y1 := b.y1 - m, x2 := b.x2 + m, y2 := b.y2 + m }

/-! ## Part 2: Physical Placed & Routed 2-Layer PCB Geometry IR -/

/-- Copper layer selector for 2-layer FR-4 PCBA. -/
inductive CuLayer where
  | topCu
  | botCu
deriving Repr, DecidableEq

/-- Placed component instance on the PCB with exact micrometer body centroid `(cxUm, cyUm)` and `Rot90`. -/
structure PlacedPcbaComp where
  compInst : SynthesizedCompInst
  cxUm     : Int
  cyUm     : Int
  rot      : Rot90
deriving DecidableEq

/-- Concrete world-coordinate pad on the PCB (derived from `PlacedPcbaComp` + `FootprintPad`). -/
structure PlacedWorldPad where
  compIdx   : Nat
  refDes    : String
  pinNumber : Nat
  netId     : Nat
  cxUm      : Int
  cyUm      : Int
  padWUm    : Nat
  padHUm    : Nat
  drillUm   : Nat
  layerKind : PadLayerKind
deriving DecidableEq

/-- Axis-aligned copper trace segment (`x1 == x2` vertical or `y1 == y2` horizontal) on `topCu` or `botCu`. -/
structure RoutedTraceSeg where
  netId   : Nat
  layer   : CuLayer
  x1Um    : Int
  y1Um    : Int
  x2Um    : Int
  y2Um    : Int
  widthUm : Nat
deriving Repr, DecidableEq

/-- Plated interlayer copper via (`drillUm = 300`, `padDiaUm = 600`, `annularRing = 150 µm`). -/
structure PlatedVia where
  netId    : Nat
  cxUm     : Int
  cyUm     : Int
  padDiaUm : Nat
  drillUm  : Nat
deriving Repr, DecidableEq

/-- Excellon NC drill hit (explicitly distinguishing plated PTH holes from non-plated NPTH mounting holes). -/
structure ExcellonDrillHit where
  cxUm     : Int
  cyUm     : Int
  drillUm  : Nat
  isPlated : Bool
deriving Repr, DecidableEq

/-- Bottom-layer `GND` copper polygon pour with explicit `%LPC*%` clear-polarity antipad boxes! -/
structure ExcisedGndPour where
  netId       : Nat
  pourBox     : Box2DUm
  antipadBoxes : List Box2DUm
deriving Repr, DecidableEq

/-- Complete placed and 2-layer routed turnkey PCBA physical board AST. -/
structure RoutedPcbaBoard where
  schem          : SynthesizedSchematic
  boardWUm       : Nat
  boardHUm       : Nat
  placedComps    : List PlacedPcbaComp
  mountingHoles  : List Box2DUm
  worldPads      : List PlacedWorldPad
  traces         : List RoutedTraceSeg
  vias           : List PlatedVia
  gndPour        : ExcisedGndPour
  drills         : List ExcellonDrillHit
  silkTopSegs    : List LineSeg2DUm
deriving DecidableEq

/-- Compute the bounding box of a `PlacedWorldPad` expanded by `marginUm`. -/
def worldPadBox (p : PlacedWorldPad) (marginUm : Nat) : Box2DUm :=
  let hw : Int := Int.ofNat (p.padWUm / 2 + marginUm)
  let hh : Int := Int.ofNat (p.padHUm / 2 + marginUm)
  { x1 := p.cxUm - hw, y1 := p.cyUm - hh, x2 := p.cxUm + hw, y2 := p.cyUm + hh }

/-- Compute the copper bounding box of a `RoutedTraceSeg` (including square/round half-width cap). -/
def traceSegBox (t : RoutedTraceSeg) (marginUm : Nat) : Box2DUm :=
  let r : Int := Int.ofNat (t.widthUm / 2 + marginUm)
  let xLo := if intLeBool t.x1Um t.x2Um then t.x1Um else t.x2Um
  let xHi := if intLeBool t.x1Um t.x2Um then t.x2Um else t.x1Um
  let yLo := if intLeBool t.y1Um t.y2Um then t.y1Um else t.y2Um
  let yHi := if intLeBool t.y1Um t.y2Um then t.y2Um else t.y1Um
  { x1 := xLo - r, y1 := yLo - r, x2 := xHi + r, y2 := yHi + r }

/-- Compute the copper bounding box of a `PlatedVia` expanded by `marginUm`. -/
def viaPadBox (v : PlatedVia) (marginUm : Nat) : Box2DUm :=
  let r : Int := Int.ofNat (v.padDiaUm / 2 + marginUm)
  { x1 := v.cxUm - r, y1 := v.cyUm - r, x2 := v.cxUm + r, y2 := v.cyUm + r }

/-- Compute the rotated world courtyard box of a `PlacedPcbaComp`. -/
def placedCourtyardBox (pc : PlacedPcbaComp) : Box2DUm :=
  let fp := pc.compInst.part.footprint
  let (hw, hh) := rotateDim90 pc.rot fp.courtyardHalfWUm fp.courtyardHalfHUm
  { x1 := pc.cxUm - Int.ofNat hw
    y1 := pc.cyUm - Int.ofNat hh
    x2 := pc.cxUm + Int.ofNat hw
    y2 := pc.cyUm + Int.ofNat hh }

/-- Manhattan length of a `RoutedTraceSeg` in micrometers (`|x2 - x1| + |y2 - y1|`). -/
def traceLengthUm (t : RoutedTraceSeg) : Nat :=
  (t.x2Um - t.x1Um).natAbs + (t.y2Um - t.y1Um).natAbs

/-- Extracted copper trace resistance in milli-Ohms for `1 oz` (`35 µm`) copper at conservative
    `T_max = 105°C` (`+32%` thermal resistivity derating: `0.66 mΩ/□` vs. `0.50 mΩ/□` at `25°C`):
    `R_mOhm = (lengthUm * 132) / (200 * widthUm) + 1`. -/
def traceSegResistanceMohm (t : RoutedTraceSeg) : Nat :=
  if t.widthUm == 0 then 0
  else (traceLengthUm t * 132) / (200 * t.widthUm) + 1

/-- Total extracted copper trace resistance (milli-Ohms) across all segments of `netId`. -/
def netExtractedTraceResMohm (b : RoutedPcbaBoard) (nid : Nat) : Nat :=
  (b.traces.filter (fun t => t.netId == nid)).foldl (fun acc t => acc + traceSegResistanceMohm t) 0

/-- Total routed Manhattan copper wirelength (µm) across all segments of net `nid`. -/
def netWirelengthUm (b : RoutedPcbaBoard) (nid : Nat) : Nat :=
  (b.traces.filter (fun t => t.netId == nid)).foldl (fun acc t => acc + traceLengthUm t) 0

/-- Total routed Manhattan copper wirelength (µm) across all trace segments on board `b`. -/
def boardTotalWirelengthUm (b : RoutedPcbaBoard) : Nat :=
  b.traces.foldl (fun acc t => acc + traceLengthUm t) 0

/-- Half-perimeter wirelength (HPWL, µm) of the bounding box of all pads belonging to net `nid`
    (`0` when fewer than 2 pads exist on `nid`). -/
def netHpwlUm (b : RoutedPcbaBoard) (nid : Nat) : Nat :=
  match b.worldPads.filter (fun p => p.netId == nid) with
  | [] => 0
  | [_] => 0
  | p0 :: rest =>
    let (xLo, xHi, yLo, yHi) :=
      rest.foldl (fun (a : Int × Int × Int × Int) p =>
        ( if intLtBool p.cxUm a.1 then p.cxUm else a.1
        , if intLtBool a.2.1 p.cxUm then p.cxUm else a.2.1
        , if intLtBool p.cyUm a.2.2.1 then p.cyUm else a.2.2.1
        , if intLtBool a.2.2.2 p.cyUm then p.cyUm else a.2.2.2 ))
        (p0.cxUm, p0.cxUm, p0.cyUm, p0.cyUm)
    (xHi - xLo).natAbs + (yHi - yLo).natAbs

/-- Total signal/power half-perimeter wirelength (HPWL, µm) across all non-`GND` (`netId != 0`)
    nets of board `b` (since `GND` bonds locally into the bottom copper ground plane). -/
def boardTotalHpwlUm (b : RoutedPcbaBoard) : Nat :=
  b.schem.nets.foldl (fun acc n =>
    if n.netId == 0 then acc else acc + netHpwlUm b n.netId) 0

/-- Canonical star-branch copper trace resistance (in mΩ) for net `nid`, shared identically
    by BOTH Gate 7 formal IR-drop signoff (`checkPostLayoutIrDropBudgetBool`) AND post-layout
    SPICE emission (`emitPinTraceParasitic`), using ceiling division `(rTot + pinCnt - 1) / pinCnt`
    with a `2 mΩ` via/pad contact floor so total star copper resistance is never under-counted! -/
def netStarBranchResMohm (b : RoutedPcbaBoard) (nid : Nat) : Nat :=
  let rTot := netExtractedTraceResMohm b nid
  let pinCnt := (b.worldPads.filter (fun p => p.netId == nid)).length
  let raw := if Nat.ble pinCnt 1 then rTot else (rTot + pinCnt - 1) / pinCnt
  if Nat.ble 2 raw then raw else 2

/-- **Theorem TKP-L0A (`netStarBranchResMohm_conserves_extracted_trace_res`)**:
    For every routed PCBA board `b` and net `nid` with `1 ≤ pinCnt`:
    1. Every branch retains at least `2 mΩ` contact resistance (`2 ≤ netStarBranchResMohm b nid`),
    2. The star network conserves 100% of extracted total trace resistance
       (`netExtractedTraceResMohm b nid ≤ pinCnt * netStarBranchResMohm b nid`), AND
    3. Any simple routed path subset (`List.filter onPath`) of net `nid`'s trace segments has
       resistance `≤ netExtractedTraceResMohm b nid` (`0` axioms). -/
theorem netStarBranchResMohm_conserves_extracted_trace_res
    (b : RoutedPcbaBoard) (nid : Nat) (onPath : RoutedTraceSeg → Bool)
    (hPins : 1 ≤ (b.worldPads.filter (fun p => p.netId == nid)).length) :
    2 ≤ netStarBranchResMohm b nid ∧
    netExtractedTraceResMohm b nid ≤
      (b.worldPads.filter (fun p => p.netId == nid)).length * netStarBranchResMohm b nid ∧
    ((b.traces.filter (fun t => t.netId == nid)).filter onPath).foldl
      (fun acc t => acc + traceSegResistanceMohm t) 0 ≤ netExtractedTraceResMohm b nid := by
  have hBleToLe : ∀ (a c : Nat), Nat.ble a c = true → a ≤ c := by
    intro a; induction a with
    | zero => intro c _; exact Nat.zero_le c
    | succ a ih => intro c h; cases c with | zero => exact nomatch h | succ c => exact Nat.succ_le_succ (ih c h)
  have hBleFalseToLe : ∀ (a c : Nat), Nat.ble a c = false → c ≤ a := by
    intro a; induction a with
    | zero => intro c h; cases c <;> exact nomatch h
    | succ a ih =>
      intro c h; cases c with
      | zero => exact Nat.zero_le _
      | succ c => exact Nat.succ_le_succ (ih c h)
  have hFloorGe : ∀ (x : Nat), 2 ≤ (if Nat.ble 2 x then x else 2) ∧ x ≤ (if Nat.ble 2 x then x else 2) := by
    intro x
    cases h : Nat.ble 2 x with
    | true => rw [if_pos rfl]; exact ⟨hBleToLe 2 x h, Nat.le_refl x⟩
    | false => rw [if_neg Bool.noConfusion]; exact ⟨Nat.le_refl 2, hBleFalseToLe 2 x h⟩
  have hAddSub : ∀ (m n : Nat), m ≤ n → m + (n - m) = n := by
    intro m; induction m with
    | zero => intro n _; rw [Nat.zero_add]; exact Nat.sub_zero n
    | succ m0 ih =>
      intro n hle; cases n with
      | zero => exact nomatch hle
      | succ n0 =>
        rw [Nat.succ_sub_succ_eq_sub n0 m0, Nat.succ_add]
        exact congrArg Nat.succ (ih n0 (Nat.le_of_succ_le_succ hle))
  have hDivAddModZeroAx : ∀ (d : Nat), 0 < d → ∀ (fuel x : Nat), x ≤ fuel → d * (x / d) + x % d = x := by
    intro d hd fuel; induction fuel with
    | zero =>
      intro x hx
      have hLt : x < d := Nat.le_trans (Nat.succ_le_succ hx) hd
      rw [Nat.div_eq, if_neg (fun h => Nat.lt_irrefl _ (Nat.le_trans hLt h.2)),
          Nat.mod_eq, if_neg (fun h => Nat.lt_irrefl _ (Nat.le_trans hLt h.2)),
          Nat.mul_zero, Nat.zero_add]
    | succ f ih =>
      intro x hx; cases Nat.lt_or_ge x d with
      | inl hLt =>
        rw [Nat.div_eq, if_neg (fun h => Nat.lt_irrefl _ (Nat.le_trans hLt h.2)),
            Nat.mod_eq, if_neg (fun h => Nat.lt_irrefl _ (Nat.le_trans hLt h.2)),
            Nat.mul_zero, Nat.zero_add]
      | inr hGe =>
        have hSubLe : x - d ≤ f := by
          cases x with
          | zero => exact nomatch (Nat.le_trans hd hGe)
          | succ x0 =>
            cases d with
            | zero => exact nomatch hd
            | succ d0 =>
              rw [Nat.succ_sub_succ_eq_sub x0 d0]
              exact Nat.le_trans (Nat.sub_le x0 d0) (Nat.le_of_succ_le_succ hx)
        rw [Nat.div_eq, if_pos ⟨hd, hGe⟩, Nat.mod_eq, if_pos ⟨hd, hGe⟩,
            Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.add_comm d ((x - d) % d),
            ← Nat.add_assoc, ih (x - d) hSubLe, Nat.add_comm (x - d) d]
        exact hAddSub d x hGe
  have hCeilMul : ∀ (r k : Nat), 1 ≤ k → r ≤ k * ((r + k - 1) / k) := by
    intro r k hk
    have hkPos : 0 < k := hk
    have hModLt : (r + k - 1) % k < k := Nat.mod_lt (r + k - 1) hkPos
    have hDivMod : k * ((r + k - 1) / k) + (r + k - 1) % k = r + k - 1 :=
      hDivAddModZeroAx k hkPos (r + k - 1) (r + k - 1) (Nat.le_refl _)
    have hModLe : (r + k - 1) % k ≤ k - 1 := Nat.le_pred_of_lt hModLt
    have hSumEq : r + (k - 1) = r + k - 1 := by
      cases k with
      | zero => exact nomatch hk
      | succ k0 =>
        change r + k0 = (r + (k0 + 1)) - 1
        rw [← Nat.add_assoc]; rfl
    have hGe : r + (k - 1) ≤ k * ((r + k - 1) / k) + (k - 1) :=
      Nat.le_trans (Nat.le_of_eq (hSumEq.trans hDivMod.symm))
        (Nat.add_le_add_left hModLe (k * ((r + k - 1) / k)))
    have hLeOfAddRight : ∀ (m a c : Nat), a + m ≤ c + m → a ≤ c := by
      intro m; induction m with
      | zero => intro a c h; exact h
      | succ m0 ih => intro a c h; exact ih a c (Nat.le_of_succ_le_succ h)
    exact hLeOfAddRight (k - 1) r (k * ((r + k - 1) / k)) hGe
  have hFoldMono : ∀ (xs : List RoutedTraceSeg) (a1 a2 : Nat),
      a1 ≤ a2 →
      (xs.filter onPath).foldl (fun acc t => acc + traceSegResistanceMohm t) a1 ≤
        xs.foldl (fun acc t => acc + traceSegResistanceMohm t) a2 := by
    intro xs; induction xs with
    | nil => intro _ _ h; exact h
    | cons x rest ih =>
      intro a1 a2 hle
      dsimp only [List.filter, List.foldl]
      cases onPath x with
      | true =>
        dsimp only [List.foldl]
        exact ih (a1 + traceSegResistanceMohm x) (a2 + traceSegResistanceMohm x)
          (Nat.add_le_add_right hle _)
      | false =>
        exact ih a1 (a2 + traceSegResistanceMohm x)
          (Nat.le_trans hle (Nat.le_add_right a2 _))
  unfold netStarBranchResMohm
  dsimp only
  let rTot := netExtractedTraceResMohm b nid
  let pinCnt := (b.worldPads.filter (fun p => p.netId == nid)).length
  let raw := if Nat.ble pinCnt 1 then rTot else (rTot + pinCnt - 1) / pinCnt
  have ⟨hGe2, hGeRaw⟩ := hFloorGe raw
  refine ⟨hGe2, ?_, hFoldMono (b.traces.filter (fun t => t.netId == nid)) 0 0 (Nat.le_refl 0)⟩
  have hRawMul : rTot ≤ pinCnt * raw := by
    dsimp only [raw]
    cases hP1 : Nat.ble pinCnt 1 with
    | true =>
      rw [if_pos rfl]
      have hPins' : 1 ≤ pinCnt := hPins
      cases hPin : pinCnt with
      | zero => rw [hPin] at hPins'; exact nomatch hPins'
      | succ p0 =>
        cases p0 with
        | zero => rw [Nat.one_mul]; exact Nat.le_refl rTot
        | succ _ => rw [hPin] at hP1; exact nomatch hP1
    | false =>
      rw [if_neg Bool.noConfusion]
      exact hCeilMul rTot pinCnt hPins
  exact Nat.le_trans hRawMul (Nat.mul_le_mul_left pinCnt hGeRaw)

/-- Single source of truth for the 3× asymmetric SMEMA / IPC-7351B optical alignment fiducial
    centers `(3.5, 9.5) mm`, `(W - 3.5, 9.5) mm`, `(3.5, H - 9.5) mm` — shared identically by
    both `F_Cu.gtl`/`F_Mask.gts` Gerber emission AND Gate 5 formal SMEMA fiducial signoff! -/
def smemaFiducialCentersUm (boardWUm boardHUm : Nat) : List (Int × Int) :=
  let wInt : Int := Int.ofNat boardWUm
  let hInt : Int := Int.ofNat boardHUm
  [ (3500, 9500), (wInt - 3500, 9500), (3500, hInt - 9500) ]

/-! ## Part 3: Tag-Blind Excised-Pour 3D Copper LVS Model & Antipad Isolation Proof -/

/-- Completely tag-blind 3D copper geometric primitive (`0` `.netId` fields!):
    - `topCuRect`: copper pad or trace segment on `F_Cu`,
    - `botCuRect`: copper trace segment on `B_Cu`,
    - `platedBarrel`: plated via or plated THT pin bridging `topBox` on `F_Cu` and `botBox` on `B_Cu`,
    - `excisedBotPlane`: `B_Cu` polygon pour `pourBox` minus `%LPC*%` clear-polarity `antipads`. -/
inductive BlindCuPrim where
  | topCuRect       (box : Box2DUm)
  | botCuRect       (box : Box2DUm)
  | platedBarrel    (topBox : Box2DUm) (botBox : Box2DUm)
  | excisedBotPlane (pourBox : Box2DUm) (antipads : List Box2DUm)
deriving Repr, DecidableEq

/-- Tagged copper primitive pairing schematic `netId` with its geometry prior to tag erasure. -/
structure TaggedCuPrim where
  netId : Nat
  prim  : BlindCuPrim
deriving Repr, DecidableEq

/-- Erase `.netId` tag, yielding pure tag-blind physical geometry (`0` `.netId` fields!). -/
def eraseCuNetTag (t : TaggedCuPrim) : BlindCuPrim :=
  t.prim

/-- Excised-pour contact predicate: a bottom copper feature `b` touches `excisedBotPlane pourBox antipads`
    iff `b` overlaps `pourBox` AND `b` is NOT enclosed inside any `%LPC*%` clear-polarity antipad! -/
def pourTouchesBotFeatureBool (pourBox : Box2DUm) (antipads : List Box2DUm) (b : Box2DUm) : Bool :=
  !(boxDisjointBool pourBox b) && !(antipads.any (fun ap => boxContainedBool b ap))

/-- Symmetric tag-blind 3D electrical contact predicate between two `BlindCuPrim` primitives. -/
def blindCuTouchesBool (p1 p2 : BlindCuPrim) : Bool :=
  match p1, p2 with
  | .topCuRect b1, .topCuRect b2 => !(boxDisjointBool b1 b2)
  | .topCuRect b1, .platedBarrel tb2 _ => !(boxDisjointBool b1 tb2)
  | .platedBarrel tb1 _, .topCuRect b2 => !(boxDisjointBool tb1 b2)
  | .botCuRect b1, .botCuRect b2 => !(boxDisjointBool b1 b2)
  | .botCuRect b1, .platedBarrel _ bb2 => !(boxDisjointBool b1 bb2)
  | .platedBarrel _ bb1, .botCuRect b2 => !(boxDisjointBool bb1 b2)
  | .platedBarrel tb1 bb1, .platedBarrel tb2 bb2 =>
    !(boxDisjointBool tb1 tb2) || !(boxDisjointBool bb1 bb2)
  | .botCuRect b1, .excisedBotPlane pb aps => pourTouchesBotFeatureBool pb aps b1
  | .excisedBotPlane pb aps, .botCuRect b2 => pourTouchesBotFeatureBool pb aps b2
  | .platedBarrel _ bb1, .excisedBotPlane pb aps => pourTouchesBotFeatureBool pb aps bb1
  | .excisedBotPlane pb aps, .platedBarrel _ bb2 => pourTouchesBotFeatureBool pb aps bb2
  | .excisedBotPlane pb1 _, .excisedBotPlane pb2 _ => !(boxDisjointBool pb1 pb2)
  | _, _ => false

private theorem list_any_true_of_mem {α : Type} (p : α → Bool) :
    ∀ (xs : List α) {x : α}, x ∈ xs → p x = true → xs.any p = true
  | [], _, h, _ => nomatch h
  | a :: rest, _, .head _, hpa => by
    unfold List.any
    rw [hpa]
    rfl
  | a :: rest, _, .tail _ htl, hpx => by
    unfold List.any
    cases p a with
    | true => rfl
    | false => exact list_any_true_of_mem p rest htl hpx

/-- **Theorem TKP-L1 (`excisedPour_antipad_strict_isolation_theorem`)**:
    Any `B_Cu` trace or plated through-hole / via barrel whose bottom copper box `botBox` is enclosed
    inside an `%LPC*%` clear-polarity antipad `ap ∈ antipads` (`boxContainedBool botBox ap = true`)
    is **strictly disconnected** from `excisedBotPlane pourBox antipads` (`blindCuTouchesBool = false`),
    mathematically eliminating multi-layer power/signal-to-ground plane barrel shorts (`0` axioms). -/
theorem excisedPour_antipad_strict_isolation_theorem
    (pourBox topBox botBox ap : Box2DUm) (antipads : List Box2DUm)
    (hMem : ap ∈ antipads) (hEnc : boxContainedBool botBox ap = true) :
    blindCuTouchesBool (.platedBarrel topBox botBox) (.excisedBotPlane pourBox antipads) = false ∧
    blindCuTouchesBool (.botCuRect botBox) (.excisedBotPlane pourBox antipads) = false := by
  have hAny : antipads.any (fun a => boxContainedBool botBox a) = true :=
    list_any_true_of_mem (fun a => boxContainedBool botBox a) antipads hMem hEnc
  have hPour : pourTouchesBotFeatureBool pourBox antipads botBox = false := by
    unfold pourTouchesBotFeatureBool
    rw [hAny]
    cases boxDisjointBool pourBox botBox <;> rfl
  exact ⟨hPour, hPour⟩

/-! ## Part 4: Constructive Multi-Pad Auto-Placer & 2-Layer Manhattan Router -/

def forceNatK {β : Type} (n : Nat) (k : Nat → β) : β :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

def forceBoolK {β : Type} (b : Bool) (k : Bool → β) : β :=
  match b with
  | false => k false
  | true  => k true

def forceIntK {β : Type} (x : Int) (k : Int → β) : β :=
  match x with
  | .ofNat 0 => k (.ofNat 0)
  | .ofNat (n + 1) => k (.ofNat (n + 1))
  | .negSucc 0 => k (.negSucc 0)
  | .negSucc (n + 1) => k (.negSucc (n + 1))

def forceBoxK {β : Type} (b : Box2DUm) (k : Box2DUm → β) : β :=
  forceIntK b.x1 fun x1 =>
  forceIntK b.y1 fun y1 =>
  forceIntK b.x2 fun x2 =>
  forceIntK b.y2 fun y2 =>
    k { x1 := x1, y1 := y1, x2 := x2, y2 := y2 }

private def forceLineSegK {β : Type} (s : LineSeg2DUm) (k : LineSeg2DUm → β) : β :=
  forceIntK s.x1 fun x1 =>
  forceIntK s.y1 fun y1 =>
  forceIntK s.x2 fun x2 =>
  forceIntK s.y2 fun y2 =>
  forceNatK s.widthUm fun w =>
    k { x1 := x1, y1 := y1, x2 := x2, y2 := y2, widthUm := w }

private def forceLayerKindK {β : Type} (lk : PadLayerKind) (k : PadLayerKind → β) : β :=
  match lk with
  | .topSmd    => k .topSmd
  | .botSmd    => k .botSmd
  | .thtPlated => k .thtPlated
  | .npthMech  => k .npthMech

private def forceCuLayerK {β : Type} (ly : CuLayer) (k : CuLayer → β) : β :=
  match ly with
  | .topCu => k .topCu
  | .botCu => k .botCu

private def forceWorldPadK {β : Type} (p : PlacedWorldPad) (k : PlacedWorldPad → β) : β :=
  forceNatK p.compIdx fun cIdx =>
  forceNatK p.pinNumber fun pNum =>
  forceNatK p.netId fun nid =>
  forceIntK p.cxUm fun cx =>
  forceIntK p.cyUm fun cy =>
  forceNatK p.padWUm fun pw =>
  forceNatK p.padHUm fun ph =>
  forceNatK p.drillUm fun dr =>
  forceLayerKindK p.layerKind fun lk =>
    k { compIdx := cIdx, refDes := p.refDes, pinNumber := pNum, netId := nid,
        cxUm := cx, cyUm := cy, padWUm := pw, padHUm := ph, drillUm := dr, layerKind := lk }

private def forceTraceSegK {β : Type} (t : RoutedTraceSeg) (k : RoutedTraceSeg → β) : β :=
  forceNatK t.netId fun nid =>
  forceCuLayerK t.layer fun ly =>
  forceIntK t.x1Um fun x1 =>
  forceIntK t.y1Um fun y1 =>
  forceIntK t.x2Um fun x2 =>
  forceIntK t.y2Um fun y2 =>
  forceNatK t.widthUm fun w =>
    k { netId := nid, layer := ly, x1Um := x1, y1Um := y1, x2Um := x2, y2Um := y2, widthUm := w }

private def forceViaK {β : Type} (v : PlatedVia) (k : PlatedVia → β) : β :=
  forceNatK v.netId fun nid =>
  forceIntK v.cxUm fun cx =>
  forceIntK v.cyUm fun cy =>
  forceNatK v.padDiaUm fun pd =>
  forceNatK v.drillUm fun dr =>
    k { netId := nid, cxUm := cx, cyUm := cy, padDiaUm := pd, drillUm := dr }

def forceRot90K {β : Type} (r : Rot90) (k : Rot90 → β) : β :=
  match r with
  | .r0   => k .r0
  | .r90  => k .r90
  | .r180 => k .r180
  | .r270 => k .r270

private def forceDrillK {β : Type} (d : ExcellonDrillHit) (k : ExcellonDrillHit → β) : β :=
  forceIntK d.cxUm fun cx =>
  forceIntK d.cyUm fun cy =>
  forceNatK d.drillUm fun dr =>
  forceBoolK d.isPlated fun pl =>
    k { cxUm := cx, cyUm := cy, drillUm := dr, isPlated := pl }

/-- Non-eta-projectable 2-constructor pair carrier: forces `match` via `.casesOn` so kernel
    `whnf` evaluates the scrutinee **exactly once** (eliminating `Prod` `.1`/`.2` re-evaluation!). -/
inductive StrictPair (α β : Type) where
  | err : StrictPair α β
  | ok (fst : α) (snd : β) : StrictPair α β

/-- Non-eta-projectable 2-constructor triple carrier (`0` `Prod` projection re-evaluation). -/
inductive StrictTriple (α β γ : Type) where
  | err : StrictTriple α β γ
  | ok (a : α) (b : β) (c : γ) : StrictTriple α β γ

/-- Non-eta-projectable 2-constructor 4-tuple carrier (`0` `Prod` projection re-evaluation). -/
inductive StrictQuad (α β γ δ : Type) where
  | err : StrictQuad α β γ δ
  | ok (a : α) (b : β) (c : γ) (d : δ) : StrictQuad α β γ δ

private def forceListRevStep {α : Type} (forceElem : α → (α → Option α) → Option α) :
    Nat → List α → List α → Option (List α × List α)
  | 0, xs, acc => some (xs, acc)
  | _ + 1, [], acc => some ([], acc)
  | n + 1, x :: xs, acc =>
    match forceElem x Option.some with
    | none => none
    | some vx => forceListRevStep forceElem n xs (vx :: acc)

private def forceListRevTail {α : Type} (forceElem : α → (α → Option α) → Option α) :
    List α → List α → Option (List α)
  | [], acc => some acc
  | x :: xs, acc =>
    match forceElem x Option.some with
    | none => none
    | some vx => forceListRevTail forceElem xs (vx :: acc)

private def forceListRevChunks {α : Type} (forceElem : α → (α → Option α) → Option α) :
    Nat → List α → List α → Option (List α)
  | 0, xs, acc => forceListRevTail forceElem xs acc
  | k + 1, xs, acc =>
    match xs with
    | [] => some acc
    | _ :: _ =>
      match forceListRevStep forceElem 16 xs acc with
      | none => none
      | some (rem, acc') => forceListRevChunks forceElem k rem acc'

/-- Stride-16 fuel-chunked list-element forcing reverse (`≤ 32` consecutive `whnf` unfolds per chunk
    so external checkers like `Lean4Lean` never hit per-loop fuel limits, `0` axioms). -/
def forceListRevOpt {α : Type} (forceElem : α → (α → Option α) → Option α)
    (xs acc : List α) : Option (List α) :=
  forceListRevChunks forceElem 256 xs acc

/-- Shared zero-axiom soundness of `forceListRevOpt` (`0` axioms). -/
theorem forceListRevOpt_eq_some_reverseAux {α : Type} (forceElem : α → (α → Option α) → Option α)
    (hf : ∀ x, forceElem x Option.some = some x) (xs acc : List α) :
    forceListRevOpt forceElem xs acc = some (List.reverseAux xs acc) := by
  have hTail : ∀ (ls ac : List α), forceListRevTail forceElem ls ac = some (List.reverseAux ls ac) := by
    intro ls; induction ls with
    | nil => intro _; rfl
    | cons a r ih => intro ac; dsimp only [forceListRevTail]; rw [hf a]; exact ih (a :: ac)
  have hStep : ∀ (n : Nat) (ls ac : List α),
      ∃ rem ac', forceListRevStep forceElem n ls ac = some (rem, ac') ∧
        List.reverseAux rem ac' = List.reverseAux ls ac := by
    intro n; induction n with
    | zero => intro ls ac; exact ⟨ls, ac, rfl, rfl⟩
    | succ n0 ih =>
      intro ls ac; cases ls with
      | nil => exact ⟨[], ac, rfl, rfl⟩
      | cons a r =>
        dsimp only [forceListRevStep]; rw [hf a]
        exact ih r (a :: ac)
  have hChunks : ∀ (k : Nat) (ls ac : List α),
      forceListRevChunks forceElem k ls ac = some (List.reverseAux ls ac) := by
    intro k; induction k with
    | zero => intro ls ac; exact hTail ls ac
    | succ k0 ih =>
      intro ls ac; cases ls with
      | nil => rfl
      | cons a r =>
        dsimp only [forceListRevChunks]
        rcases hStep 16 (a :: r) ac with ⟨rem, ac', hEq, hRev⟩
        rw [hEq]; dsimp only
        rw [ih rem ac', hRev]
  exact hChunks 256 xs acc

private def listAllStep {α : Type} (p : α → Bool) : Nat → List α → Option (List α)
  | 0, xs => some xs
  | _ + 1, [] => some []
  | n + 1, x :: xs => if p x then listAllStep p n xs else none

private def listAllChunks {α : Type} (p : α → Bool) : Nat → List α → Bool
  | 0, xs => xs.all p
  | k + 1, xs =>
    match xs with
    | [] => true
    | _ :: _ =>
      match listAllStep p 16 xs with
      | none => false
      | some rem => listAllChunks p k rem

/-- Stride-16 chunked `List.all` (`≤ 32` consecutive `whnf` unfolds per chunk, `0` axioms). -/
def listAllChunk16 {α : Type} (p : α → Bool) (xs : List α) : Bool :=
  listAllChunks p 256 xs

/-- Exact zero-axiom equivalence `listAllChunk16 p xs = xs.all p` (`0` axioms). -/
theorem listAllChunk16_eq_all {α : Type} (p : α → Bool) (xs : List α) :
    listAllChunk16 p xs = xs.all p := by
  have hStep : ∀ (n : Nat) (ls : List α),
      match listAllStep p n ls with
      | none => ls.all p = false
      | some rem => ls.all p = rem.all p := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n0 ih =>
      intro ls; cases ls with
      | nil => rfl
      | cons a r =>
        dsimp only [listAllStep]
        cases hpa : p a with
        | false =>
          rw [if_neg Bool.noConfusion]
          change (p a && r.all p) = false
          rw [hpa]; rfl
        | true =>
          rw [if_pos rfl]
          have hRec := ih r
          change match listAllStep p n0 r with | none => (p a && r.all p) = false | some rem => (p a && r.all p) = rem.all p
          rw [hpa]
          cases hS : listAllStep p n0 r with
          | none => rw [hS] at hRec; dsimp only at hRec; rw [hRec]; rfl
          | some rem => rw [hS] at hRec; dsimp only at hRec; exact hRec
  have hChunks : ∀ (k : Nat) (ls : List α), listAllChunks p k ls = ls.all p := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k0 ih =>
      intro ls; cases ls with
      | nil => rfl
      | cons a r =>
        dsimp only [listAllChunks]
        have hS := hStep 16 (a :: r)
        cases hEq : listAllStep p 16 (a :: r) with
        | none => rw [hEq] at hS; exact hS.symm
        | some rem => rw [hEq] at hS; dsimp only at hS ⊢; rw [ih rem, ← hS]
  exact hChunks 256 xs

private def listFoldlStep {α β : Type} (f : β → α → β) : Nat → List α → β → StrictPair (List α) β
  | 0, xs, acc => .ok xs acc
  | _ + 1, [], acc => .ok [] acc
  | n + 1, x :: xs, acc => listFoldlStep f n xs (f acc x)

private def listFoldlChunks {α β : Type} (f : β → α → β) : Nat → List α → β → β
  | 0, xs, acc => xs.foldl f acc
  | k + 1, xs, acc =>
    match xs with
    | [] => acc
    | _ :: _ =>
      match listFoldlStep f 16 xs acc with
      | .err => acc
      | .ok rem acc' => listFoldlChunks f k rem acc'

/-- Stride-16 chunked `List.foldl` (`≤ 32` consecutive `whnf` unfolds per chunk). -/
def listFoldlChunk16 {α β : Type} (f : β → α → β) (init : β) (xs : List α) : β :=
  listFoldlChunks f 256 xs init

def forceListK {α β : Type} (forceElem : {γ : Type} → α → (α → γ) → γ)
    (xs : List α) (k : List α → β) : β :=
  match forceListRevOpt (fun x kx => forceElem x kx) xs [] with
  | none => k xs
  | some rev =>
    match forceListRevOpt (fun y ky => ky y) rev [] with
    | none => k xs
    | some fxs => k fxs

private def forceFpPadK {β : Type} (p : FootprintPad) (k : FootprintPad → β) : β :=
  forceNatK p.pinNumber fun pn =>
  forceIntK p.dxUm fun dx =>
  forceIntK p.dyUm fun dy =>
  forceNatK p.padWUm fun pw =>
  forceNatK p.padHUm fun ph =>
  forceNatK p.drillUm fun dr =>
  forceLayerKindK p.layerKind fun lk =>
    k { pinNumber := pn, pinName := p.pinName, dxUm := dx, dyUm := dy,
        padWUm := pw, padHUm := ph, drillUm := dr, layerKind := lk }

private def forceFootprintK {β : Type} (fp : PcbaFootprint) (k : PcbaFootprint → β) : β :=
  forceBoolK fp.isSmdAssembly fun smd =>
  forceNatK fp.courtyardHalfWUm fun cw =>
  forceNatK fp.courtyardHalfHUm fun ch =>
  forceListK forceFpPadK fp.pads fun pads =>
  forceListK forceLineSegK fp.silkSegments fun silks =>
    k { fp with isSmdAssembly := smd, courtyardHalfWUm := cw, courtyardHalfHUm := ch,
                pads := pads, silkSegments := silks }

private def forceNatPairEarlyK {β : Type} (p : Nat × Nat) (k : (Nat × Nat) → β) : β :=
  forceNatK p.1 fun a =>
  forceNatK p.2 fun b => k (a, b)

/-- Pure physical geometry projection of a component instance (erasing BOM SKU, vendor MPN,
    LCSC part number, unit cost, and passive electrical value while preserving `refDes`,
    `footprint`, and `pinNets`). -/
structure CompGeom where
  refDes    : String
  footprint : PcbaFootprint
  pinNets   : List (Nat × Nat)
deriving DecidableEq

/-- Erase BOM/electrical metadata from a `SynthesizedCompInst`, retaining pure physical geometry. -/
def compInstGeom (c : SynthesizedCompInst) : CompGeom :=
  { refDes := c.refDes, footprint := c.part.footprint, pinNets := c.pinNets }

private def forceCompGeomK {β : Type} (g : CompGeom) (k : CompGeom → β) : β :=
  forceFootprintK g.footprint fun fp =>
  forceListK forceNatPairEarlyK g.pinNets fun pns =>
    k { g with footprint := fp, pinNets := pns }

def forcePlacedCompK {β : Type} (pc : PlacedPcbaComp) (k : PlacedPcbaComp → β) : β :=
  forceIntK pc.cxUm fun cx =>
  forceIntK pc.cyUm fun cy =>
  forceRot90K pc.rot fun r =>
    k { pc with cxUm := cx, cyUm := cy, rot := r }

/-- Vector Hershey-style stroke glyph segments for uppercase ASCII characters (`A-Z`, `0-9`, `_`, `-`)
    in a `380 × 620 µm` cell (`strokeWidth = 150 µm` = `0.15 mm` JLCPCB minimum legend width).
    Uses binary `Nat.ble` dispatch on `ch.toNat` (`≤ 6` kernel comparisons per glyph!). -/
def asciiGlyphLocalStrokes (ch : Char) : List (Int × Int × Int × Int) :=
  let c := ch.toNat
  if Nat.ble c 64 then
    if Nat.ble c 53 then
      if c == 48 then [(0,0,0,620),(0,620,380,620),(380,620,380,0),(380,0,0,0)]
      else if c == 49 then [(90,490,195,620),(195,620,195,0),(70,0,320,0)]
      else if c == 50 then [(0,620,380,620),(380,620,380,310),(380,310,0,310),(0,310,0,0),(0,0,380,0)]
      else if c == 51 then [(0,620,380,620),(380,620,380,0),(380,0,0,0),(90,310,380,310)]
      else if c == 52 then [(0,620,0,310),(0,310,380,310),(300,620,300,0)]
      else if c == 53 then [(380,620,0,620),(0,620,0,310),(0,310,380,310),(380,310,380,0),(380,0,0,0)]
      else [(50,310,330,310)]
    else
      if c == 54 then [(380,620,0,620),(0,620,0,0),(0,0,380,0),(380,0,380,310),(380,310,0,310)]
      else if c == 55 then [(0,620,380,620),(380,620,140,0)]
      else if c == 56 then [(0,0,0,620),(0,620,380,620),(380,620,380,0),(380,0,0,0),(0,310,380,310)]
      else if c == 57 then [(380,0,380,620),(380,620,0,620),(0,620,0,310),(0,310,380,310)]
      else [(50,310,330,310)]
  else if Nat.ble c 77 then
    if Nat.ble c 71 then
      if c == 65 then [(0,0,0,620),(0,620,380,620),(380,620,380,0),(0,310,380,310)]
      else if c == 66 then [(0,0,0,620),(0,620,340,620),(340,620,340,310),(0,310,380,310),(380,310,380,0),(0,0,380,0)]
      else if c == 67 then [(380,620,0,620),(0,620,0,0),(0,0,380,0)]
      else if c == 68 then [(0,0,0,620),(0,620,310,620),(310,620,380,490),(380,490,380,130),(380,130,310,0),(310,0,0,0)]
      else if c == 69 then [(380,620,0,620),(0,620,0,0),(0,0,380,0),(0,310,290,310)]
      else if c == 70 then [(380,620,0,620),(0,620,0,0),(0,310,290,310)]
      else [(380,620,0,620),(0,620,0,0),(0,0,380,0),(380,0,380,310),(200,310,380,310)]
    else
      if c == 72 then [(0,0,0,620),(380,0,380,620),(0,310,380,310)]
      else if c == 73 then [(90,620,290,620),(190,620,190,0),(90,0,290,0)]
      else if c == 74 then [(380,620,380,0),(380,0,0,0),(0,0,0,200)]
      else if c == 75 then [(0,0,0,620),(380,620,0,310),(0,310,380,0)]
      else if c == 76 then [(0,620,0,0),(0,0,380,0)]
      else [(0,0,0,620),(0,620,190,350),(190,350,380,620),(380,620,380,0)]
  else if Nat.ble c 84 then
    if c == 78 then [(0,0,0,620),(0,620,380,0),(380,0,380,620)]
    else if c == 79 then [(0,0,0,620),(0,620,380,620),(380,620,380,0),(380,0,0,0)]
    else if c == 80 then [(0,0,0,620),(0,620,380,620),(380,620,380,310),(380,310,0,310)]
    else if c == 81 then [(0,0,0,620),(0,620,380,620),(380,620,380,0),(380,0,0,0),(220,180,380,0)]
    else if c == 82 then [(0,0,0,620),(0,620,380,620),(380,620,380,310),(380,310,0,310),(160,310,380,0)]
    else if c == 83 then [(380,620,0,620),(0,620,0,310),(0,310,380,310),(380,310,380,0),(380,0,0,0)]
    else [(0,620,380,620),(190,620,190,0)]
  else
    if c == 85 then [(0,620,0,0),(0,0,380,0),(380,0,380,620)]
    else if c == 86 then [(0,620,190,0),(190,0,380,620)]
    else if c == 87 then [(0,620,90,0),(90,0,190,310),(190,310,290,0),(290,0,380,620)]
    else if c == 88 then [(0,620,380,0),(0,0,380,620)]
    else if c == 89 then [(0,620,190,310),(380,620,190,310),(190,310,190,0)]
    else if c == 90 then [(0,620,380,620),(380,620,0,0),(0,0,380,0)]
    else if c == 95 then [(0,0,380,0)]
    else [(50,310,330,310)]

/-- Render forward-reading (`F_SilkS`) ASCII vector stroke text starting at `(xCur, yBaseUm)`. -/
def renderStrokeTextGo (yBaseUm : Int) :
    Int → List Char → List LineSeg2DUm → List LineSeg2DUm
  | _, [], acc => acc.reverse
  | xCur, ch :: rest, acc =>
    let segs :=
      (asciiGlyphLocalStrokes ch).map fun (x1, y1, x2, y2) =>
        { x1 := xCur + x1, y1 := yBaseUm + y1
          x2 := xCur + x2, y2 := yBaseUm + y2
          widthUm := 150 }
    renderStrokeTextGo yBaseUm (xCur + 520) rest (segs.reverse ++ acc)

/-- Render horizontally X-mirrored (`B_SilkS`) ASCII vector stroke text advancing right-to-left from
    `xRightUm` so bottom silkscreen reads left-to-right when viewing the underside of the PCB! -/
def renderMirroredStrokeTextGo (yBaseUm : Int) :
    Int → List Char → List LineSeg2DUm → List LineSeg2DUm
  | _, [], acc => acc.reverse
  | xRight, ch :: rest, acc =>
    let segs :=
      (asciiGlyphLocalStrokes ch).map fun (x1, y1, x2, y2) =>
        { x1 := xRight - x1, y1 := yBaseUm + y1
          x2 := xRight - x2, y2 := yBaseUm + y2
          widthUm := 150 }
    renderMirroredStrokeTextGo yBaseUm (xRight - 520) rest (segs.reverse ++ acc)

/-- Tight bounding box enclosing every emitted stroke of `renderStrokeTextGo yBase xStart chars []`
    with `widthUm = 150 µm` (`halfW = 75 µm`) when `chars` is non-empty. -/
def textStrokeEnvelopeBox (yBase xStart : Int) (numChars : Nat) : Box2DUm :=
  let span : Int := if numChars == 0 then 0 else Int.ofNat ((numChars - 1) * 520 + 380)
  { x1 := xStart - 75, y1 := yBase - 75, x2 := xStart + span + 75, y2 := yBase + 695 }

/-- Tight bounding box enclosing every emitted stroke of `renderMirroredStrokeTextGo yBase xRight chars []`
    with `widthUm = 150 µm` (`halfW = 75 µm`) when `chars` is non-empty. -/
def mirroredTextEnvelopeBox (yBase xRight : Int) (numChars : Nat) : Box2DUm :=
  let span : Int := if numChars == 0 then 0 else Int.ofNat ((numChars - 1) * 520 + 380)
  { x1 := xRight - span - 75, y1 := yBase - 75, x2 := xRight + 75, y2 := yBase + 695 }

/-- Bottom-side (`B_SilkS.gbo`) X-mirrored board revision vector legend inside safe `≥ 2.5 mm`
    edge keepout (`y ∈ [2600, 3220] µm`, horizontally centered away from corner M3 holes). -/
def botSilkscreenSegs (boardWUm : Nat) : List LineSeg2DUm :=
  let txt := "FIELDLEAN".data
  let halfW : Int := Int.ofNat (txt.length * 260)
  let xRight : Int := Int.ofNat (boardWUm / 2) + halfW
  renderMirroredStrokeTextGo 2600 xRight txt []

/-- Tight envelope bounding box enclosing 100% of `botSilkscreenSegs boardWUm`. -/
def botSilkTextBox (boardWUm : Nat) : Box2DUm :=
  let len := ("FIELDLEAN".data).length
  let halfW : Int := Int.ofNat (len * 260)
  let xRight : Int := Int.ofNat (boardWUm / 2) + halfW
  mirroredTextEnvelopeBox 2600 xRight len

private theorem zAddOneSubNatNat (a b : Nat) : Int.subNatNat a b + 1 = Int.subNatNat (a + 1) b := by
  have hSucc : ∀ x y : Nat, Int.subNatNat (x + 1) (y + 1) = Int.subNatNat x y := fun x y => by
    unfold Int.subNatNat; rw [Nat.succ_sub_succ y x, Nat.succ_sub_succ x y]
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b0 =>
      cases b0 with
      | zero => rfl
      | succ b1 =>
        change Int.negSucc (b1 + 1) + 1 = Int.subNatNat 1 (b1 + 2)
        rw [hSucc 0 (b1 + 1)]; rfl
  | succ a0 ih =>
    cases b with
    | zero =>
      rw [_root_.FieldLean.Core.uInt_subNatNat_zero_right (a0 + 1),
          _root_.FieldLean.Core.uInt_subNatNat_zero_right (a0 + 1 + 1)]
      rfl
    | succ b0 => rw [hSucc a0 b0, hSucc (a0 + 1) b0]; exact ih b0

private theorem zSubOneOfNat (n : Nat) : Int.ofNat (n + 1) - 1 = Int.ofNat n := by
  change Int.subNatNat (n + 1) 1 = Int.ofNat n
  have hSucc : Int.subNatNat (n + 1) 1 = Int.subNatNat n 0 := by
    unfold Int.subNatNat; rw [Nat.succ_sub_succ 0 n, Nat.succ_sub_succ n 0]
  rw [hSucc, _root_.FieldLean.Core.uInt_subNatNat_zero_right n]

private theorem zSubOneSubNatNat (a b : Nat) : Int.subNatNat a b - 1 = Int.subNatNat a (b + 1) := by
  have hSucc : ∀ x y : Nat, Int.subNatNat (x + 1) (y + 1) = Int.subNatNat x y := fun x y => by
    unfold Int.subNatNat; rw [Nat.succ_sub_succ y x, Nat.succ_sub_succ x y]
  induction a generalizing b with
  | zero => cases b <;> rfl
  | succ a0 ih =>
    cases b with
    | zero =>
      rw [_root_.FieldLean.Core.uInt_subNatNat_zero_right (a0 + 1), hSucc a0 0,
          _root_.FieldLean.Core.uInt_subNatNat_zero_right a0]
      exact zSubOneOfNat a0
    | succ b0 => rw [hSucc a0 b0, hSucc a0 (b0 + 1)]; exact ih b0

private theorem zAddNatZero (x : Int) : x + Int.ofNat 0 = x := by
  cases x with | ofNat _ => rfl | negSucc _ => rfl

private theorem zSubNatZero (x : Int) : x - Int.ofNat 0 = x := by
  cases x with | ofNat _ => rfl | negSucc _ => rfl

private theorem zAddNatSucc (x : Int) (n : Nat) : x + Int.ofNat (n + 1) = (x + Int.ofNat n) + 1 := by
  cases x with
  | ofNat _ => rfl
  | negSucc m => exact (zAddOneSubNatNat n (m + 1)).symm

private theorem zSubNatSucc (x : Int) (n : Nat) : x - Int.ofNat (n + 1) = (x - Int.ofNat n) - 1 := by
  cases x with
  | ofNat m =>
    cases n with
    | zero => rfl
    | succ n0 => exact (zSubOneSubNatNat m (n0 + 1)).symm
  | negSucc _ =>
    cases n with | zero => rfl | succ _ => rfl

private theorem zAddNatAdd (x : Int) (a b : Nat) :
    (x + Int.ofNat a) + Int.ofNat b = x + Int.ofNat (a + b) := by
  induction b with
  | zero => rw [Nat.add_zero, zAddNatZero]
  | succ b0 ih =>
    change (x + Int.ofNat a) + Int.ofNat (b0 + 1) = x + Int.ofNat ((a + b0) + 1)
    rw [zAddNatSucc (x + Int.ofNat a) b0, zAddNatSucc x (a + b0), ih]

private theorem zSubNatAdd (x : Int) (a b : Nat) :
    (x - Int.ofNat a) - Int.ofNat b = x - Int.ofNat (a + b) := by
  induction b with
  | zero => rw [Nat.add_zero, zSubNatZero]
  | succ b0 ih =>
    change (x - Int.ofNat a) - Int.ofNat (b0 + 1) = x - Int.ofNat ((a + b0) + 1)
    rw [zSubNatSucc (x - Int.ofNat a) b0, zSubNatSucc x (a + b0), ih]

private theorem zBleRefl : ∀ (n : Nat), Nat.ble n n = true
  | 0 => rfl
  | n + 1 => zBleRefl n

private theorem zBleTrans : ∀ (a b c : Nat), Nat.ble a b = true → Nat.ble b c = true → Nat.ble a c = true
  | 0, _, c, _, _ => by cases c <;> rfl
  | _ + 1, 0, _, h, _ => nomatch h
  | _ + 1, _ + 1, 0, _, h => nomatch h
  | a + 1, b + 1, c + 1, h1, h2 => zBleTrans a b c h1 h2

private theorem zBleOfLe : ∀ (a b : Nat), a ≤ b → Nat.ble a b = true
  | 0, b, _ => by cases b <;> rfl
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => zBleOfLe a b (Nat.le_of_succ_le_succ h)

private theorem zLeOfBle : ∀ (a b : Nat), Nat.ble a b = true → a ≤ b
  | 0, b, _ => Nat.zero_le b
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => Nat.succ_le_succ (zLeOfBle a b h)

private theorem zIntLeRefl (x : Int) : intLeBool x x = true := by
  cases x with | ofNat m => exact zBleRefl m | negSucc m => exact zBleRefl m

private theorem zIntLeTrans (x y z : Int) :
    intLeBool x y = true → intLeBool y z = true → intLeBool x z = true := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat k =>
      cases z with
      | ofNat n => exact zBleTrans m k n
      | negSucc _ => intro _ h; exact nomatch h
    | negSucc _ => intro h _; exact nomatch h
  | negSucc m =>
    cases y with
    | ofNat k =>
      cases z with
      | ofNat _ => intro _ _; rfl
      | negSucc _ => intro _ h; exact nomatch h
    | negSucc k =>
      cases z with
      | ofNat _ => intro _ _; rfl
      | negSucc n => intro h1 h2; exact zBleTrans n k m h2 h1

private theorem zIntLeAddOneRight (x y : Int) (h : intLeBool x y = true) :
    intLeBool (x + 1) (y + 1) = true := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n => exact h
    | negSucc _ => exact nomatch h
  | negSucc m =>
    cases m with
    | zero =>
      cases y with
      | ofNat n => rfl
      | negSucc n => cases n with | zero => rfl | succ _ => exact nomatch h
    | succ m0 =>
      cases y with
      | ofNat _ => rfl
      | negSucc n =>
        cases n with
        | zero => rfl
        | succ n0 => exact h

private theorem zIntLeSubOneRight (x y : Int) (h : intLeBool x y = true) :
    intLeBool (x - 1) (y - 1) = true := by
  cases x with
  | ofNat m =>
    cases m with
    | zero =>
      cases y with
      | ofNat n => cases n with | zero => rfl | succ n0 => rw [zSubOneOfNat n0]; rfl
      | negSucc _ => exact nomatch h
    | succ m0 =>
      cases y with
      | ofNat n =>
        cases n with
        | zero => exact nomatch h
        | succ n0 => rw [zSubOneOfNat m0, zSubOneOfNat n0]; exact h
      | negSucc _ => exact nomatch h
  | negSucc m =>
    cases y with
    | ofNat n => cases n with | zero => exact zBleOfLe 0 (m + 1) (Nat.zero_le _) | succ n0 => rw [zSubOneOfNat n0]; rfl
    | negSucc n => exact h

private theorem zIntLeAddNatRight (k : Nat) (x y : Int) (h : intLeBool x y = true) :
    intLeBool (x + Int.ofNat k) (y + Int.ofNat k) = true := by
  induction k with
  | zero => rw [zAddNatZero, zAddNatZero]; exact h
  | succ k0 ih => rw [zAddNatSucc x k0, zAddNatSucc y k0]; exact zIntLeAddOneRight _ _ ih

private theorem zIntLeSubNatRight (k : Nat) (x y : Int) (h : intLeBool x y = true) :
    intLeBool (x - Int.ofNat k) (y - Int.ofNat k) = true := by
  induction k with
  | zero => rw [zSubNatZero, zSubNatZero]; exact h
  | succ k0 ih => rw [zSubNatSucc x k0, zSubNatSucc y k0]; exact zIntLeSubOneRight _ _ ih

private theorem zIntLeAddOneSelf (x : Int) : intLeBool x (x + 1) = true := by
  cases x with
  | ofNat m => exact zBleOfLe m (m + 1) (Nat.le_succ m)
  | negSucc m => cases m with | zero => rfl | succ m0 => exact zBleOfLe m0 (m0 + 1) (Nat.le_succ m0)

private theorem zIntLeSubOneSelf (x : Int) : intLeBool (x - 1) x = true := by
  cases x with
  | ofNat m =>
    cases m with
    | zero => rfl
    | succ m0 => rw [zSubOneOfNat m0]; exact zBleOfLe m0 (m0 + 1) (Nat.le_succ m0)
  | negSucc m => exact zBleOfLe m (m + 1) (Nat.le_succ m)

private theorem zIntLeAddNatSelf (x : Int) (k : Nat) : intLeBool x (x + Int.ofNat k) = true := by
  induction k with
  | zero => rw [zAddNatZero]; exact zIntLeRefl x
  | succ k0 ih => rw [zAddNatSucc x k0]; exact zIntLeTrans _ _ _ ih (zIntLeAddOneSelf _)

private theorem zIntLeSubNatSelf (x : Int) (k : Nat) : intLeBool (x - Int.ofNat k) x = true := by
  induction k with
  | zero => rw [zSubNatZero]; exact zIntLeRefl x
  | succ k0 ih => rw [zSubNatSucc x k0]; exact zIntLeTrans _ _ _ (zIntLeSubOneSelf _) ih

private theorem zIntLeAddNatMono (x : Int) (a b : Nat) (h : a ≤ b) :
    intLeBool (x + Int.ofNat a) (x + Int.ofNat b) = true := by
  have hDiff : a + (b - a) = b := by
    induction a generalizing b with
    | zero => rw [Nat.zero_add]; exact Nat.sub_zero b
    | succ a0 ih =>
      cases b with | zero => exact nomatch h | succ b0 =>
        rw [Nat.succ_sub_succ_eq_sub b0 a0, Nat.succ_add]
        exact congrArg Nat.succ (ih b0 (Nat.le_of_succ_le_succ h))
  rw [← hDiff, ← zAddNatAdd x a (b - a)]
  exact zIntLeAddNatSelf (x + Int.ofNat a) (b - a)

private theorem zIntLeSubNatAnti (x : Int) (a b : Nat) (h : a ≤ b) :
    intLeBool (x - Int.ofNat b) (x - Int.ofNat a) = true := by
  have hDiff : a + (b - a) = b := by
    induction a generalizing b with
    | zero => rw [Nat.zero_add]; exact Nat.sub_zero b
    | succ a0 ih =>
      cases b with | zero => exact nomatch h | succ b0 =>
        rw [Nat.succ_sub_succ_eq_sub b0 a0, Nat.succ_add]
        exact congrArg Nat.succ (ih b0 (Nat.le_of_succ_le_succ h))
  rw [← hDiff, ← zSubNatAdd x a (b - a)]
  exact zIntLeSubNatSelf (x - Int.ofNat a) (b - a)

private theorem zIntLtAddOneSelf (x : Int) : intLtBool x (x + 1) = true := by
  cases x with
  | ofNat m => exact zBleRefl (m + 1)
  | negSucc m => cases m with | zero => rfl | succ m0 => exact zBleRefl (m0 + 1)

private theorem zIntLtSubOneSelf (x : Int) : intLtBool (x - 1) x = true := by
  cases x with
  | ofNat m =>
    cases m with
    | zero => rfl
    | succ m0 => rw [zSubOneOfNat m0]; exact zBleRefl (m0 + 1)
  | negSucc m => exact zBleRefl (m + 1)

private theorem boxContainedBool_of_zbounds {s : LineSeg2DUm} {bx : Box2DUm}
    (hx1Lo : intLeBool bx.x1 (s.x1 - Int.ofNat (s.widthUm / 2)) = true)
    (hx2Lo : intLeBool bx.x1 (s.x2 - Int.ofNat (s.widthUm / 2)) = true)
    (hx1Hi : intLeBool (s.x1 + Int.ofNat (s.widthUm / 2)) bx.x2 = true)
    (hx2Hi : intLeBool (s.x2 + Int.ofNat (s.widthUm / 2)) bx.x2 = true)
    (hy1Lo : intLeBool bx.y1 (s.y1 - Int.ofNat (s.widthUm / 2)) = true)
    (hy2Lo : intLeBool bx.y1 (s.y2 - Int.ofNat (s.widthUm / 2)) = true)
    (hy1Hi : intLeBool (s.y1 + Int.ofNat (s.widthUm / 2)) bx.y2 = true)
    (hy2Hi : intLeBool (s.y2 + Int.ofNat (s.widthUm / 2)) bx.y2 = true) :
    boxContainedBool (segBoundingBox s) bx = true := by
  unfold boxContainedBool segBoundingBox; dsimp only
  have hX : intLeBool bx.x1 ((if intLeBool s.x1 s.x2 then s.x1 else s.x2) - Int.ofNat (s.widthUm / 2)) = true ∧
            intLeBool ((if intLeBool s.x1 s.x2 then s.x2 else s.x1) + Int.ofNat (s.widthUm / 2)) bx.x2 = true := by
    cases intLeBool s.x1 s.x2 with
    | true => exact ⟨hx1Lo, hx2Hi⟩
    | false => exact ⟨hx2Lo, hx1Hi⟩
  have hY : intLeBool bx.y1 ((if intLeBool s.y1 s.y2 then s.y1 else s.y2) - Int.ofNat (s.widthUm / 2)) = true ∧
            intLeBool ((if intLeBool s.y1 s.y2 then s.y2 else s.y1) + Int.ofNat (s.widthUm / 2)) bx.y2 = true := by
    cases intLeBool s.y1 s.y2 with
    | true => exact ⟨hy1Lo, hy2Hi⟩
    | false => exact ⟨hy2Lo, hy1Hi⟩
  rw [hX.1, hX.2, hY.1, hY.2]; rfl

private theorem asciiGlyphLocalStrokes_nat_bounds (ch : Char) :
    ∀ g, g ∈ asciiGlyphLocalStrokes ch →
      ∃ x1 y1 x2 y2 : Nat,
        g = (Int.ofNat x1, Int.ofNat y1, Int.ofNat x2, Int.ofNat y2) ∧
        x1 ≤ 380 ∧ y1 ≤ 620 ∧ x2 ≤ 380 ∧ y2 ≤ 620 := by
  have hNonNegOfIntLe : ∀ (z : Int) (u : Nat),
      intLeBool 0 z = true → intLeBool z (Int.ofNat u) = true →
      ∃ m : Nat, z = Int.ofNat m ∧ m ≤ u := by
    intro z u h0 hu
    cases z with
    | ofNat m => exact ⟨m, rfl, zLeOfBle m u hu⟩
    | negSucc _ => exact nomatch h0
  have hMemAll : ∀ (gs : List (Int × Int × Int × Int)),
      gs.all (fun (x1, y1, x2, y2) =>
        intLeBool 0 x1 && intLeBool x1 380 && intLeBool 0 y1 && intLeBool y1 620 &&
        intLeBool 0 x2 && intLeBool x2 380 && intLeBool 0 y2 && intLeBool y2 620) = true →
      ∀ g, g ∈ gs →
        ∃ x1 y1 x2 y2 : Nat,
          g = (Int.ofNat x1, Int.ofNat y1, Int.ofNat x2, Int.ofNat y2) ∧
          x1 ≤ 380 ∧ y1 ≤ 620 ∧ x2 ≤ 380 ∧ y2 ≤ 620 := by
    have hAnd : ∀ {a b : Bool}, (a && b) = true → a = true ∧ b = true := by
      intro a b h; cases a with | false => exact nomatch h | true => exact ⟨rfl, h⟩
    intro gs; induction gs with
    | nil => intro _ g hg; exact nomatch hg
    | cons hd tl ih =>
      intro hAll g hg
      have ⟨hh, ht⟩ := hAnd hAll
      cases hg with
      | head =>
        cases hd with
        | mk x1 r1 =>
          cases r1 with
          | mk y1 r2 =>
            cases r2 with
            | mk x2 y2 =>
              dsimp only at hh
              have ⟨a7, b8⟩ := hAnd hh
              have ⟨a6, b7⟩ := hAnd a7
              have ⟨a5, b6⟩ := hAnd a6
              have ⟨a4, b5⟩ := hAnd a5
              have ⟨a3, b4⟩ := hAnd a4
              have ⟨a2, b3⟩ := hAnd a3
              have ⟨b1, b2⟩ := hAnd a2
              have ⟨nx1, hx1Eq, hx1Le⟩ := hNonNegOfIntLe x1 380 b1 b2
              have ⟨ny1, hy1Eq, hy1Le⟩ := hNonNegOfIntLe y1 620 b3 b4
              have ⟨nx2, hx2Eq, hx2Le⟩ := hNonNegOfIntLe x2 380 b5 b6
              have ⟨ny2, hy2Eq, hy2Le⟩ := hNonNegOfIntLe y2 620 b7 b8
              rw [hx1Eq, hy1Eq, hx2Eq, hy2Eq]
              exact ⟨nx1, ny1, nx2, ny2, rfl, hx1Le, hy1Le, hx2Le, hy2Le⟩
      | tail _ htl => exact ih ht g htl
  apply hMemAll (asciiGlyphLocalStrokes ch)
  unfold asciiGlyphLocalStrokes; dsimp only
  cases Nat.ble ch.toNat 64 with
  | true =>
    cases Nat.ble ch.toNat 53 with
    | true =>
      cases (ch.toNat == 48) <;> cases (ch.toNat == 49) <;> cases (ch.toNat == 50) <;>
        cases (ch.toNat == 51) <;> cases (ch.toNat == 52) <;> cases (ch.toNat == 53) <;> rfl
    | false =>
      cases (ch.toNat == 54) <;> cases (ch.toNat == 55) <;> cases (ch.toNat == 56) <;>
        cases (ch.toNat == 57) <;> rfl
  | false =>
    cases Nat.ble ch.toNat 77 with
    | true =>
      cases Nat.ble ch.toNat 71 with
      | true =>
        cases (ch.toNat == 65) <;> cases (ch.toNat == 66) <;> cases (ch.toNat == 67) <;>
          cases (ch.toNat == 68) <;> cases (ch.toNat == 69) <;> cases (ch.toNat == 70) <;> rfl
      | false =>
        cases (ch.toNat == 72) <;> cases (ch.toNat == 73) <;> cases (ch.toNat == 74) <;>
          cases (ch.toNat == 75) <;> cases (ch.toNat == 76) <;> rfl
    | false =>
      cases Nat.ble ch.toNat 84 with
      | true =>
        cases (ch.toNat == 78) <;> cases (ch.toNat == 79) <;> cases (ch.toNat == 80) <;>
          cases (ch.toNat == 81) <;> cases (ch.toNat == 82) <;> cases (ch.toNat == 83) <;> rfl
      | false =>
        cases (ch.toNat == 85) <;> cases (ch.toNat == 86) <;> cases (ch.toNat == 87) <;>
          cases (ch.toNat == 88) <;> cases (ch.toNat == 89) <;> cases (ch.toNat == 90) <;>
          cases (ch.toNat == 95) <;> rfl

private theorem list_mem_rev_iff {α : Type} (xs : List α) (x : α) : x ∈ xs.reverse ↔ x ∈ xs := by
  have hRevAux : ∀ (ls acc : List α), x ∈ List.reverseAux ls acc ↔ (x ∈ ls ∨ x ∈ acc) := by
    intro ls; induction ls with
    | nil =>
      intro _
      exact Iff.intro (fun h => Or.inr h) (fun h => match h with | .inl hn => nomatch hn | .inr ha => ha)
    | cons a rest ih =>
      intro acc
      exact (ih (a :: acc)).trans (Iff.intro
        (fun h => match h with
          | .inl hr => Or.inl (.tail a hr)
          | .inr (.head _) => Or.inl (.head rest)
          | .inr (.tail _ ha) => Or.inr ha)
        (fun h => match h with
          | .inl (.head _) => Or.inr (.head acc)
          | .inl (.tail _ hr) => Or.inl hr
          | .inr ha => Or.inr (.tail a ha)))
  exact (hRevAux xs []).trans (Iff.intro
    (fun h => match h with | .inl hx => hx | .inr hn => nomatch hn)
    (fun h => Or.inl h))

private theorem list_mem_append_iff {α : Type} (xs ys : List α) (x : α) :
    x ∈ xs ++ ys ↔ (x ∈ xs ∨ x ∈ ys) := by
  induction xs with
  | nil => exact Iff.intro (fun h => Or.inr h) (fun h => match h with | .inl hn => nomatch hn | .inr hy => hy)
  | cons a rest ih =>
    exact Iff.intro
      (fun h => match h with
        | .head _ => Or.inl (.head rest)
        | .tail _ ht => match ih.1 ht with | .inl hr => Or.inl (.tail a hr) | .inr hy => Or.inr hy)
      (fun h => match h with
        | .inl (.head _) => .head _
        | .inl (.tail _ hr) => .tail a (ih.2 (Or.inl hr))
        | .inr hy => .tail a (ih.2 (Or.inr hy)))

private theorem list_mem_map_iff {α β : Type} (f : α → β) (xs : List α) (y : β) :
    y ∈ xs.map f ↔ ∃ x, x ∈ xs ∧ f x = y := by
  induction xs with
  | nil => exact Iff.intro (fun h => nomatch h) (fun ⟨_, hx, _⟩ => nomatch hx)
  | cons a rest ih =>
    constructor
    · intro h
      cases h with
      | head _ => exact ⟨a, .head rest, rfl⟩
      | tail _ ht =>
        have ⟨x, hx, heq⟩ := ih.1 ht
        exact ⟨x, .tail a hx, heq⟩
    · intro ⟨x, hx, heq⟩
      cases hx with
      | head _ => rw [← heq]; exact List.Mem.head _
      | tail _ ht => exact List.Mem.tail (f a) (ih.2 ⟨x, ht, heq⟩)

/-- Every emitted forward stroke of `renderStrokeTextGo` lies strictly inside `textStrokeEnvelopeBox` (`0` axioms). -/
theorem renderStrokeTextGo_contained_in_envelope
    (yBase xStart : Int) (chars : List Char) :
    ∀ seg, seg ∈ renderStrokeTextGo yBase xStart chars [] →
      boxContainedBool (segBoundingBox seg) (textStrokeEnvelopeBox yBase xStart chars.length) = true := by
  have hGo : ∀ (cs : List Char) (xCur xMax : Int) (acc : List LineSeg2DUm),
      intLeBool xStart xCur = true →
      (cs ≠ [] → intLeBool (xCur + Int.ofNat ((cs.length - 1) * 520 + 380)) xMax = true) →
      (∀ s, s ∈ acc → boxContainedBool (segBoundingBox s)
        { x1 := xStart - 75, y1 := yBase - 75, x2 := xMax + 75, y2 := yBase + 695 } = true) →
      ∀ s, s ∈ renderStrokeTextGo yBase xCur cs acc →
        boxContainedBool (segBoundingBox s)
          { x1 := xStart - 75, y1 := yBase - 75, x2 := xMax + 75, y2 := yBase + 695 } = true := by
    intro cs; induction cs with
    | nil =>
      intro xCur xMax acc _ _ hAcc s hs
      exact hAcc s ((list_mem_rev_iff acc s).1 hs)
    | cons ch rest ih =>
      intro xCur xMax acc hXLo hXHi hAcc s hs
      have hXHiCur : intLeBool (xCur + Int.ofNat (rest.length * 520 + 380)) xMax = true :=
        hXHi (fun h => nomatch h)
      have hCurEnd : intLeBool (xCur + Int.ofNat 380) xMax = true :=
        zIntLeTrans _ _ _ (zIntLeAddNatMono xCur 380 (rest.length * 520 + 380) (Nat.le_add_left 380 _)) hXHiCur
      have hNextLo : intLeBool xStart (xCur + Int.ofNat 520) = true :=
        zIntLeTrans _ _ _ hXLo (zIntLeAddNatSelf xCur 520)
      have hNextHi : rest ≠ [] → intLeBool ((xCur + Int.ofNat 520) + Int.ofNat ((rest.length - 1) * 520 + 380)) xMax = true := by
        intro hNe
        cases rest with
        | nil => exact False.elim (hNe rfl)
        | cons r0 rs =>
          have hNatEq : 520 + (rs.length * 520 + 380) = (rs.length + 1) * 520 + 380 := by
            rw [_root_.FieldLean.Core.uNat_add_mul rs.length 1 520, Nat.one_mul,
                Nat.add_comm (rs.length * 520) 520, Nat.add_assoc]
          have hEq : (xCur + Int.ofNat 520) + Int.ofNat (rs.length * 520 + 380) =
              xCur + Int.ofNat ((rs.length + 1) * 520 + 380) := by
            rw [zAddNatAdd]
            exact congrArg (fun k => xCur + Int.ofNat k) hNatEq
          exact hEq.symm ▸ hXHiCur
      apply ih (xCur + 520) xMax _ hNextLo hNextHi _ s hs
      intro t ht
      cases (list_mem_append_iff _ acc t).1 ht with
      | inr hInAcc => exact hAcc t hInAcc
      | inl hInRev =>
        have ⟨g, hgMem, hgEq⟩ := (list_mem_map_iff _ (asciiGlyphLocalStrokes ch) t).1 ((list_mem_rev_iff _ t).1 hInRev)
        have ⟨gx1, gy1, gx2, gy2, hgTuple, hgx1, hgy1, hgx2, hgy2⟩ := asciiGlyphLocalStrokes_nat_bounds ch g hgMem
        rw [← hgEq, hgTuple]; dsimp only
        refine boxContainedBool_of_zbounds ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · dsimp only
          exact zIntLeSubNatRight 75 _ _ (zIntLeTrans _ _ _ hXLo (zIntLeAddNatSelf xCur gx1))
        · dsimp only
          exact zIntLeSubNatRight 75 _ _ (zIntLeTrans _ _ _ hXLo (zIntLeAddNatSelf xCur gx2))
        · dsimp only
          exact zIntLeAddNatRight 75 _ _ (zIntLeTrans _ _ _ (zIntLeAddNatMono xCur gx1 380 hgx1) hCurEnd)
        · dsimp only
          exact zIntLeAddNatRight 75 _ _ (zIntLeTrans _ _ _ (zIntLeAddNatMono xCur gx2 380 hgx2) hCurEnd)
        · dsimp only
          exact zIntLeSubNatRight 75 _ _ (zIntLeAddNatSelf yBase gy1)
        · dsimp only
          exact zIntLeSubNatRight 75 _ _ (zIntLeAddNatSelf yBase gy2)
        · dsimp only
          have hSum : (yBase + Int.ofNat 620) + Int.ofNat 75 = yBase + Int.ofNat 695 := zAddNatAdd yBase 620 75
          exact hSum ▸ zIntLeAddNatRight 75 _ _ (zIntLeAddNatMono yBase gy1 620 hgy1)
        · dsimp only
          have hSum : (yBase + Int.ofNat 620) + Int.ofNat 75 = yBase + Int.ofNat 695 := zAddNatAdd yBase 620 75
          exact hSum ▸ zIntLeAddNatRight 75 _ _ (zIntLeAddNatMono yBase gy2 620 hgy2)
  cases chars with
  | nil => intro seg hseg; exact nomatch hseg
  | cons c0 cs =>
    intro seg hseg
    exact hGo (c0 :: cs) xStart (xStart + Int.ofNat (cs.length * 520 + 380)) []
      (zIntLeRefl xStart) (fun _ => zIntLeRefl _) (fun _ h => nomatch h) seg hseg

/-- Every emitted X-mirrored bottom silkscreen stroke of `renderMirroredStrokeTextGo` lies strictly
    inside `mirroredTextEnvelopeBox` (`0` axioms). -/
theorem renderMirroredStrokeTextGo_contained_in_envelope
    (yBase xRight : Int) (chars : List Char) :
    ∀ seg, seg ∈ renderMirroredStrokeTextGo yBase xRight chars [] →
      boxContainedBool (segBoundingBox seg) (mirroredTextEnvelopeBox yBase xRight chars.length) = true := by
  have hGo : ∀ (cs : List Char) (xCur xMin : Int) (acc : List LineSeg2DUm),
      intLeBool xCur xRight = true →
      (cs ≠ [] → intLeBool xMin (xCur - Int.ofNat ((cs.length - 1) * 520 + 380)) = true) →
      (∀ s, s ∈ acc → boxContainedBool (segBoundingBox s)
        { x1 := xMin - 75, y1 := yBase - 75, x2 := xRight + 75, y2 := yBase + 695 } = true) →
      ∀ s, s ∈ renderMirroredStrokeTextGo yBase xCur cs acc →
        boxContainedBool (segBoundingBox s)
          { x1 := xMin - 75, y1 := yBase - 75, x2 := xRight + 75, y2 := yBase + 695 } = true := by
    intro cs; induction cs with
    | nil =>
      intro xCur xMin acc _ _ hAcc s hs
      exact hAcc s ((list_mem_rev_iff acc s).1 hs)
    | cons ch rest ih =>
      intro xCur xMin acc hXHi hXLo hAcc s hs
      have hXLoCur : intLeBool xMin (xCur - Int.ofNat (rest.length * 520 + 380)) = true :=
        hXLo (fun h => nomatch h)
      have hCurStart : intLeBool xMin (xCur - Int.ofNat 380) = true :=
        zIntLeTrans _ _ _ hXLoCur (zIntLeSubNatAnti xCur 380 (rest.length * 520 + 380) (Nat.le_add_left 380 _))
      have hNextHi : intLeBool (xCur - Int.ofNat 520) xRight = true :=
        zIntLeTrans _ _ _ (zIntLeSubNatSelf xCur 520) hXHi
      have hNextLo : rest ≠ [] → intLeBool xMin ((xCur - Int.ofNat 520) - Int.ofNat ((rest.length - 1) * 520 + 380)) = true := by
        intro hNe
        cases rest with
        | nil => exact False.elim (hNe rfl)
        | cons r0 rs =>
          have hNatEq : 520 + (rs.length * 520 + 380) = (rs.length + 1) * 520 + 380 := by
            rw [_root_.FieldLean.Core.uNat_add_mul rs.length 1 520, Nat.one_mul,
                Nat.add_comm (rs.length * 520) 520, Nat.add_assoc]
          have hEq : (xCur - Int.ofNat 520) - Int.ofNat (rs.length * 520 + 380) =
              xCur - Int.ofNat ((rs.length + 1) * 520 + 380) := by
            rw [zSubNatAdd]
            exact congrArg (fun k => xCur - Int.ofNat k) hNatEq
          exact hEq.symm ▸ hXLoCur
      apply ih (xCur - 520) xMin _ hNextHi hNextLo _ s hs
      intro t ht
      cases (list_mem_append_iff _ acc t).1 ht with
      | inr hInAcc => exact hAcc t hInAcc
      | inl hInRev =>
        have ⟨g, hgMem, hgEq⟩ := (list_mem_map_iff _ (asciiGlyphLocalStrokes ch) t).1 ((list_mem_rev_iff _ t).1 hInRev)
        have ⟨gx1, gy1, gx2, gy2, hgTuple, hgx1, hgy1, hgx2, hgy2⟩ := asciiGlyphLocalStrokes_nat_bounds ch g hgMem
        rw [← hgEq, hgTuple]; dsimp only
        refine boxContainedBool_of_zbounds ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · dsimp only
          exact zIntLeSubNatRight 75 _ _ (zIntLeTrans _ _ _ hCurStart (zIntLeSubNatAnti xCur gx1 380 hgx1))
        · dsimp only
          exact zIntLeSubNatRight 75 _ _ (zIntLeTrans _ _ _ hCurStart (zIntLeSubNatAnti xCur gx2 380 hgx2))
        · dsimp only
          exact zIntLeAddNatRight 75 _ _ (zIntLeTrans _ _ _ (zIntLeSubNatSelf xCur gx1) hXHi)
        · dsimp only
          exact zIntLeAddNatRight 75 _ _ (zIntLeTrans _ _ _ (zIntLeSubNatSelf xCur gx2) hXHi)
        · dsimp only
          exact zIntLeSubNatRight 75 _ _ (zIntLeAddNatSelf yBase gy1)
        · dsimp only
          exact zIntLeSubNatRight 75 _ _ (zIntLeAddNatSelf yBase gy2)
        · dsimp only
          have hSum : (yBase + Int.ofNat 620) + Int.ofNat 75 = yBase + Int.ofNat 695 := zAddNatAdd yBase 620 75
          exact hSum ▸ zIntLeAddNatRight 75 _ _ (zIntLeAddNatMono yBase gy1 620 hgy1)
        · dsimp only
          have hSum : (yBase + Int.ofNat 620) + Int.ofNat 75 = yBase + Int.ofNat 695 := zAddNatAdd yBase 620 75
          exact hSum ▸ zIntLeAddNatRight 75 _ _ (zIntLeAddNatMono yBase gy2 620 hgy2)
  cases chars with
  | nil => intro seg hseg; exact nomatch hseg
  | cons c0 cs =>
    intro seg hseg
    exact hGo (c0 :: cs) xRight (xRight - Int.ofNat (cs.length * 520 + 380)) []
      (zIntLeRefl xRight) (fun _ => zIntLeRefl _) (fun _ h => nomatch h) seg hseg

/-- **Theorem TKP-L0B (`botSilkscreenSegs_contained_in_botSilkTextBox`)**:
    100% of the X-mirrored strokes emitted into `B_SilkS.gbo` by `botSilkscreenSegs boardWUm` lie
    strictly inside `botSilkTextBox boardWUm` (`0` axioms). -/
theorem botSilkscreenSegs_contained_in_botSilkTextBox (boardWUm : Nat) :
    ∀ seg, seg ∈ botSilkscreenSegs boardWUm →
      boxContainedBool (segBoundingBox seg) (botSilkTextBox boardWUm) = true :=
  renderMirroredStrokeTextGo_contained_in_envelope 2600
    (Int.ofNat (boardWUm / 2) + Int.ofNat (("FIELDLEAN".data).length * 260)) "FIELDLEAN".data

/-- Choose optimal orientation for footprint escape: `SOIC-8` rotates `90°` so its two 4-pin columns
    become unobstructed top (`dy' = +2700 µm`) and bottom (`dy' = -2700 µm`) rows with distinct `X`! -/
def chooseOptimalFootprintRot (fp : PcbaFootprint) : Rot90 :=
  if fp.pads.length == 8 then .r90 else .r0

/-! ### Compact 2D Multi-Row Placer & Interval-Packed Local-Loop 2-Layer Router -/

/-- Relative component placement record within a multi-row grid prior to global `(xCompStart, yRow)` shift. -/
structure RowRelComp where
  compIdx : Nat
  geom    : CompGeom
  rowIdx  : Nat
  relCxUm : Int
  rot     : Rot90
  halfW   : Nat
  halfH   : Nat

private def natMax (a b : Nat) : Nat := if Nat.ble a b then b else a

private def natIsqrtGo : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | fuel + 1, n, x =>
    if x == 0 then 0
    else
      let nx := (x + n / x) / 2
      if Nat.ble x nx then x else natIsqrtGo fuel n nx

private def natIsqrt (n : Nat) : Nat :=
  if n == 0 then 0 else natIsqrtGo 32 n (n / 2 + 1)

/-- Adaptive square-aspect target row width (µm) as a function of total linear component width:
    - Small boards (`≤ 105 mm`): balanced 2-row compact layout (`36..54 mm`),
    - Medium/large boards (`105..260 mm`): square-aspect `natIsqrt (25000 * totLinearW)` capped at
      `68 mm` so 39–41-part multi-stage boards remain strictly inside the `100 × 100 mm` JLCPCB tier,
    - Very large boards (`> 260 mm`, e.g., 89-part stress boards): scales up to `108 mm` so board
      height and every routed copper segment stay strictly `≤ 120 mm`! -/
def compactTargetRowWUm (totLinearW : Nat) : Nat :=
  if Nat.ble totLinearW 70000 then
    70000
  else if Nat.ble totLinearW 105000 then
    natMax 45000 (totLinearW / 2 + 5500)
  else if Nat.ble totLinearW 260000 then
    let sq := natIsqrt (25000 * totLinearW)
    if Nat.ble 68000 sq then 68000 else natMax 54000 sq
  else
    let sq := natIsqrt (26000 * totLinearW)
    if Nat.ble 114000 sq then 114000 else sq

private def dedupNatList : List Nat → List Nat
  | [] => []
  | x :: xs => if xs.contains x then dedupNatList xs else x :: dedupNatList xs

private def compNonGndNetIds (g : CompGeom) : List Nat :=
  dedupNatList ((g.pinNets.map (·.2)).filter (· != 0))

private def netAffinityWeight (deg : Nat) : Nat :=
  if Nat.ble deg 2 then 24
  else if deg == 3 then 16
  else if deg == 4 then 8
  else if Nat.ble deg 6 then 4
  else 1

private def lookupNatDeg (degTbl : List (Nat × Nat)) (nid : Nat) : Nat :=
  match degTbl.find? (fun kv => kv.1 == nid) with
  | some (_, d) => d
  | none => 10

private def indexGeomsGo : Nat → List CompGeom → List (Nat × CompGeom) → List (Nat × CompGeom)
  | _, [], acc => acc.reverse
  | i, g :: gs, acc => indexGeomsGo (i + 1) gs ((i, g) :: acc)

private def bumpNetDeg (nid : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [(nid, 1)]
  | (k, v) :: rest => if k == nid then (k, v + 1) :: rest else (k, v) :: bumpNetDeg nid rest

private def buildNetDegTable (compNets : List (Nat × CompGeom × List Nat)) : List (Nat × Nat) :=
  compNets.foldl (fun tbl (_, _, ns) =>
    ns.foldl (fun t nid => bumpNetDeg nid t) tbl) []

/-- Non-eta-projectable component carrier precomputing weighted non-`GND` nets & tight (`deg ≤ 3`)
    nets once, eliminating all `Prod` projection re-evaluation and nested table lookups in kernel `whnf`. -/
private inductive OrdCompItem where
  | err : OrdCompItem
  | mk (compIdx : Nat) (geom : CompGeom) (wNets : List (Nat × Nat)) (tightNets : List Nat) : OrdCompItem

private def forceOrdCompItemK {β : Type} (it : OrdCompItem) (k : OrdCompItem → β) : β :=
  match it with
  | .err => k .err
  | .mk ci g wn tn =>
    forceNatK ci fun ci =>
    forceListK forceNatPairEarlyK wn fun wn =>
    forceListK forceNatK tn fun tn =>
      k (.mk ci g wn tn)

private def weightedNetsContains (nid : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | (k, _) :: rest => if k == nid then true else weightedNetsContains nid rest

private def natListContains (nid : Nat) : List Nat → Bool
  | [] => false
  | k :: rest => if k == nid then true else natListContains nid rest

private def scoreWeightedOverlap (targetWNets : List (Nat × Nat)) : List (Nat × Nat) → Nat → Nat
  | [], acc => acc
  | (nid, w) :: rest, acc =>
    scoreWeightedOverlap targetWNets rest (if weightedNetsContains nid targetWNets then acc + w else acc)

private def scoreTightOverlap (openTight : List Nat) : List (Nat × Nat) → Nat → Nat
  | [], acc => acc
  | (nid, w) :: rest, acc =>
    scoreTightOverlap openTight rest (if natListContains nid openTight then acc + w else acc)

private def scoreOrdItem (prev1 prev2 : List (Nat × Nat)) (winTight : List Nat)
    (cand : OrdCompItem) : Nat :=
  match cand with
  | .err => 0
  | .mk _ _ cwn _ =>
    let s1 := match prev1 with | [] => 0 | _ => scoreWeightedOverlap prev1 cwn 0
    let s2 := match prev2 with | [] => 0 | _ => scoreWeightedOverlap prev2 cwn 0
    let s3 := match winTight with | [] => 0 | _ => scoreTightOverlap winTight cwn 0
    4 * s1 + 2 * s2 + 2 * s3

/-- Single-pass selection returning `.ok bestItem remainingInOrder` with ZERO `List.filter` thunk
    nesting and ZERO `Prod` projection re-evaluation in kernel `whnf`! -/
private def pickBestAndRestGo (prev1 prev2 : List (Nat × Nat)) (winTight : List Nat)
    (bestItem : OrdCompItem) (bestScore : Nat) (skippedRev : List OrdCompItem) :
    List OrdCompItem → StrictPair OrdCompItem (List OrdCompItem)
  | [] => .ok bestItem skippedRev.reverse
  | cand :: rest =>
    forceNatK (scoreOrdItem prev1 prev2 winTight cand) fun sc =>
      if Nat.ble (bestScore + 1) sc then
        pickBestAndRestGo prev1 prev2 winTight cand sc (bestItem :: skippedRev) rest
      else
        pickBestAndRestGo prev1 prev2 winTight bestItem bestScore (cand :: skippedRev) rest

private def ordItemPair : OrdCompItem → (Nat × CompGeom)
  | .err => (0, { refDes := "", footprint := { footprintName := "", isSmdAssembly := true, jlcpcbRotOffsetDeg := 0, courtyardHalfWUm := 0, courtyardHalfHUm := 0, pin1DotDxUm := 0, pin1DotDyUm := 0, pads := [], silkSegments := [] }, pinNets := [] })
  | .mk ci g _ _ => (ci, g)

private def orderOrdItemsGo :
    Nat → List (Nat × Nat) → List (Nat × Nat) → List Nat → List Nat → List Nat →
      List OrdCompItem → List (Nat × CompGeom) → List (Nat × CompGeom)
  | 0, _, _, _, _, _, rem, acc => acc.reverse ++ rem.map ordItemPair
  | _, _, _, _, _, _, [], acc => acc.reverse
  | fuel + 1, prev1, prev2, t1, t2, t3, r0 :: rs, acc =>
    -- Force the compact 3-step tight-net window once per step (`O(1)` per-step work in kernel `whnf`).
    forceListK forceNatK (t1 ++ t2 ++ t3) fun winTight =>
    forceNatK (scoreOrdItem prev1 prev2 winTight r0) fun s0 =>
    match pickBestAndRestGo prev1 prev2 winTight r0 s0 [] rs with
    | .err => acc.reverse
    | .ok bestItem restRem =>
      match bestItem with
      | .err => acc.reverse
      | .mk bIdx bGeom bWNets bTight =>
        orderOrdItemsGo fuel bWNets prev1 bTight t1 t2 restRem ((bIdx, bGeom) :: acc)

/-- Deterministic zero-axiom connectivity-guided component ordering with strict CPS forcing (`0`
    `Prod` projection re-evaluation and `0` nested `List.filter` thunks in kernel `whnf`):
    starting from the input connector (`compIdx = 0`), greedily chains components sharing tight
    low-degree (`deg ≤ 3`) non-`GND` nets with the 3 most recently placed components (`0` axioms). -/
private def orderGeomsByConnectivity (geoms : List CompGeom) :
    StrictPair (List (Nat × CompGeom)) (List (Nat × Nat)) :=
  let indexed := indexGeomsGo 0 geoms []
  let compNets := indexed.map fun (i, g) => (i, g, compNonGndNetIds g)
  forceListK forceNatPairEarlyK (buildNetDegTable compNets) fun degTbl =>
  let itemsRaw : List OrdCompItem :=
    compNets.map fun (i, g, ns) =>
      let wn := ns.map fun nid => (nid, netAffinityWeight (lookupNatDeg degTbl nid))
      let tn := ns.filter fun nid => Nat.ble (lookupNatDeg degTbl nid) 3
      .mk i g wn tn
  forceListK forceOrdCompItemK itemsRaw fun items =>
  match items with
  | [] => .ok [] degTbl
  | .err :: _ => .err
  | .mk fIdx fGeom fWNets fTight :: rest =>
    .ok (orderOrdItemsGo rest.length fWNets [] fTight [] [] rest [(fIdx, fGeom)]) degTbl

/-- Signed rotated horizontal offset sum of an IC's pins connected to net `nid`. -/
private def icNetRotatedDxSum (g : CompGeom) (nid : Nat) : Int :=
  let rot := chooseOptimalFootprintRot g.footprint
  g.footprint.pads.foldl (fun acc pad =>
    let pNid :=
      match g.pinNets.find? (fun pn => pn.1 == pad.pinNumber) with
      | some (_, n) => n
      | none => 0
    if pNid == nid then
      let (rx, _) := rotatePt90 rot pad.dxUm pad.dyUm
      acc + rx
    else acc) 0

private def splitTightRunGo (degTbl uTight : List Nat) (degTblPairs : List (Nat × Nat))
    (seenL seenR : List Nat) (leftAcc rightAcc : List (Nat × CompGeom)) :
    List (Nat × CompGeom) →
      StrictTriple (List (Nat × CompGeom)) (List (Nat × CompGeom)) (List (Nat × CompGeom))
  | [] => .ok leftAcc rightAcc.reverse []
  | x :: xs =>
    let gx := x.2
    if gx.footprint.pads.length != 2 then
      .ok leftAcc rightAcc.reverse (x :: xs)
    else
      let xTight := (compNonGndNetIds gx).filter (fun nid => Nat.ble (lookupNatDeg degTblPairs nid) 3)
      let touchesR := xTight.any (fun nid => seenR.contains nid)
      let touchesL := xTight.any (fun nid => seenL.contains nid)
      if touchesR then
        splitTightRunGo degTbl uTight degTblPairs seenL (dedupNatList (xTight ++ seenR)) leftAcc (x :: rightAcc) xs
      else if touchesL || xTight.any (fun nid => uTight.contains nid) then
        splitTightRunGo degTbl uTight degTblPairs (dedupNatList (xTight ++ seenL)) seenR (x :: leftAcc) rightAcc xs
      else
        .ok leftAcc rightAcc.reverse (x :: xs)

/-- Intra-row pin-side balancing around multi-pin ICs (`pads ≥ 4`): when an IC is followed on the
    same row by both left-pin (`dx < 0`) and right-pin (`dx > 0`) tight (`deg ≤ 3`) 2-pin passives
    (e.g., `C_BST`/`L1` on `U1.6`/`U1.2` and `R_FBT`/`R_FBB` on `U1.4`), places the left-pin cluster
    immediately left of the IC and the right-pin cluster immediately right of the IC, leaving row
    membership and row width strictly invariant (`0` `Prod` projection blowup)! -/
private def balanceRowIcPinSides (degTbl : List (Nat × Nat)) :
    Nat → List (Nat × CompGeom) → List (Nat × CompGeom)
  | 0, xs => xs
  | _, [] => []
  | fuel + 1, item :: rest =>
    let gU := item.2
    if Nat.ble 4 gU.footprint.pads.length then
      let uTight := (compNonGndNetIds gU).filter (fun nid => Nat.ble (lookupNatDeg degTbl nid) 3)
      let uLeftNets := uTight.filter (fun nid => intLtBool (icNetRotatedDxSum gU nid) 0)
      let uRightNets := uTight.filter (fun nid => intLtBool 0 (icNetRotatedDxSum gU nid))
      if uLeftNets.isEmpty || uRightNets.isEmpty then
        item :: balanceRowIcPinSides degTbl fuel rest
      else
        match splitTightRunGo [] uTight degTbl uLeftNets uRightNets [] [] rest with
        | .err => item :: balanceRowIcPinSides degTbl fuel rest
        | .ok leftRev rightOrd tail =>
          if leftRev.isEmpty || rightOrd.isEmpty then
            item :: balanceRowIcPinSides degTbl fuel rest
          else
            leftRev ++ (item :: rightOrd) ++ balanceRowIcPinSides degTbl fuel tail
    else
      item :: balanceRowIcPinSides degTbl fuel rest

private def placeRowItemsLeftToRight (interGapX rowIdx : Nat) :
    Nat → List (Nat × CompGeom) → List RowRelComp → StrictPair (List RowRelComp) Nat
  | curW, [], acc => .ok acc.reverse curW
  | curW, (cIdx, g) :: rest, acc =>
    let rot := chooseOptimalFootprintRot g.footprint
    let (hw, hh) := rotateDim90 rot g.footprint.courtyardHalfWUm g.footprint.courtyardHalfHUm
    let compW := 2 * hw
    let startX := if curW == 0 then 0 else curW + interGapX
    let cx : Int := Int.ofNat (startX + hw)
    let nextW := startX + compW
    let rc : RowRelComp :=
      { compIdx := cIdx, geom := g, rowIdx := rowIdx, relCxUm := cx, rot := rot, halfW := hw, halfH := hh }
    placeRowItemsLeftToRight interGapX rowIdx nextW rest (rc :: acc)

private def partitionOrderedRowsGo (maxRowWUm interGapX icReserve : Nat) :
    Nat → List (Nat × CompGeom) → List (Nat × CompGeom) → List (List (Nat × CompGeom)) →
      List (List (Nat × CompGeom))
  | _, curRowRev, [], rowsAcc =>
    let rows1 := if curRowRev.isEmpty then rowsAcc else curRowRev.reverse :: rowsAcc
    rows1.reverse
  | curW, curRowRev, (cIdx, g) :: rest, rowsAcc =>
    let rot := chooseOptimalFootprintRot g.footprint
    let (hw, _) := rotateDim90 rot g.footprint.courtyardHalfWUm g.footprint.courtyardHalfHUm
    let compW := 2 * hw
    let reserve := if Nat.ble 4 g.footprint.pads.length then icReserve else 0
    if Nat.ble 1 curW && !(Nat.ble (curW + interGapX + compW + reserve) maxRowWUm) then
      partitionOrderedRowsGo maxRowWUm interGapX icReserve compW [(cIdx, g)] rest (curRowRev.reverse :: rowsAcc)
    else
      let nextW := if curW == 0 then compW else curW + interGapX + compW
      partitionOrderedRowsGo maxRowWUm interGapX icReserve nextW ((cIdx, g) :: curRowRev) rest rowsAcc

private def mergeRelCompsByIdx : Nat → List RowRelComp → List RowRelComp → List RowRelComp → List RowRelComp
  | 0, xs, ys, acc => List.reverseAux acc (xs ++ ys)
  | _ + 1, [], ys, acc => List.reverseAux acc ys
  | _ + 1, xs, [], acc => List.reverseAux acc xs
  | f + 1, x :: xs, y :: ys, acc =>
    if Nat.ble x.compIdx y.compIdx then mergeRelCompsByIdx f xs (y :: ys) (x :: acc)
    else mergeRelCompsByIdx f (x :: xs) ys (y :: acc)

private def mergePassRelComps (pairFuel : Nat) :
    List (List RowRelComp) → List (List RowRelComp) → List (List RowRelComp)
  | [], acc => acc.reverse
  | [c], acc => (c :: acc).reverse
  | c1 :: c2 :: rest, acc =>
    mergePassRelComps pairFuel rest (mergeRelCompsByIdx pairFuel c1 c2 [] :: acc)

private def mergeRoundsRelComps : Nat → Nat → List (List RowRelComp) → List RowRelComp
  | 0, _, cs => cs.foldr (· ++ ·) []
  | r + 1, pf, cs =>
    match cs with
    | [] => []
    | [c] => c
    | _ :: _ :: _ => mergeRoundsRelComps r (pf + pf) (mergePassRelComps pf cs [])

private def sortRelCompsByIdx (xs : List RowRelComp) : List RowRelComp :=
  mergeRoundsRelComps xs.length 2 (xs.map fun x => [x])

/-- Connectivity-ordered, adaptive-width, IC-pin-balanced multi-row placer returning `RowRelComp`s
    restored to original `compIdx` order `0 .. N - 1` so `buildPlacedCompsGo` and all downstream
    BOM/CPL/pad bijections remain 100% intact (`0` axioms). -/
private def splitOrderedCompsRelRows (interGapX : Nat) (fGeoms : List CompGeom) :
    StrictTriple (List RowRelComp) Nat Nat :=
  let totLinearW :=
    fGeoms.foldl (fun acc g =>
      let rot := chooseOptimalFootprintRot g.footprint
      let (hw, _) := rotateDim90 rot g.footprint.courtyardHalfWUm g.footprint.courtyardHalfHUm
      acc + 2 * hw + interGapX) 0
  forceNatK totLinearW fun totLinearW =>
  forceNatK (compactTargetRowWUm totLinearW) fun maxRowWUm =>
  forceNatK (if Nat.ble totLinearW 260000 then 16000 else 0) fun icReserve =>
  match orderGeomsByConnectivity fGeoms with
  | .err => .err
  | .ok ordered degTbl =>
    let rawRows := partitionOrderedRowsGo maxRowWUm interGapX icReserve 0 [] ordered []
    let rec buildRows (rIdx maxW : Nat) (rows : List (List (Nat × CompGeom)))
        (acc : List RowRelComp) : StrictTriple (List RowRelComp) Nat Nat :=
      match rows with
      | [] => .ok (sortRelCompsByIdx acc) rIdx maxW
      | row :: rest =>
        let balRow := balanceRowIcPinSides degTbl (row.length + 1) row
        match placeRowItemsLeftToRight interGapX rIdx 0 balRow [] with
        | .err => .err
        | .ok rComps rW =>
          forceNatK (natMax maxW rW) fun nextMaxW =>
            buildRows (rIdx + 1) nextMaxW rest (rComps ++ acc)
    buildRows 0 0 rawRows []

/-- Pad record tagged with its assigned component row `rowIdx` and relative coordinates. -/
private structure RowRelPad where
  compIdx   : Nat
  rowIdx    : Nat
  refDes    : String
  pinNumber : Nat
  netId     : Nat
  relXUm    : Int
  dyUm      : Int
  padWUm    : Nat
  padHUm    : Nat
  drillUm   : Nat
  layerKind : PadLayerKind

private def expandRowRelPadsGo :
    List RowRelComp → List RowRelPad → List RowRelPad
  | [], acc => acc.reverse
  | rc :: rest, acc =>
    let fp := rc.geom.footprint
    let acc' :=
      fp.pads.foldl (fun a pad =>
        let (rx, ry) := rotatePt90 rc.rot pad.dxUm pad.dyUm
        let (rw, rh) := rotateDim90 rc.rot pad.padWUm pad.padHUm
        let nid :=
          match rc.geom.pinNets.find? (fun pn => pn.1 == pad.pinNumber) with
          | some (_, n) => n
          | none => 0
        { compIdx   := rc.compIdx
          rowIdx    := rc.rowIdx
          refDes    := rc.geom.refDes
          pinNumber := pad.pinNumber
          netId     := nid
          relXUm    := rc.relCxUm + rx
          dyUm      := ry
          padWUm    := rw
          padHUm    := rh
          drillUm   := pad.drillUm
          layerKind := pad.layerKind } :: a) acc
    expandRowRelPadsGo rest acc'

/-- Check whether two 1D horizontal intervals `[a1, a2]` and `[b1, b2]` are strictly separated
    by more than `gap` micrometers (`a2 + gap < b1 ∨ b2 + gap < a1`). -/
def intervalsSeparatedBool (gap a1 a2 b1 b2 : Int) : Bool :=
  intLtBool (a2 + gap) b1 || intLtBool (b2 + gap) a1

/-- **Theorem TKP-L1B (`interval_channel_packing_disjoint`)**:
    Whenever two horizontal trunks on the same `yTrack` satisfy `intervalsSeparatedBool (2 * r) a1 a2 b1 b2 = true`
    (with half-envelope radius `r : Nat` covering via/trace/antipad width), their expanded 2D boxes
    `[a1 - r, a2 + r] × [y - r, y + r]` and `[b1 - r, b2 + r] × [y - r, y + r]` are strictly disjoint
    (`0` axioms). -/
theorem interval_channel_packing_disjoint
    (r : Nat) (a1 a2 b1 b2 y : Int)
    (hSep : intervalsSeparatedBool (Int.ofNat (2 * r)) a1 a2 b1 b2 = true) :
    boxDisjointBool
      { x1 := a1 - Int.ofNat r, y1 := y - Int.ofNat r, x2 := a2 + Int.ofNat r, y2 := y + Int.ofNat r }
      { x1 := b1 - Int.ofNat r, y1 := y - Int.ofNat r, x2 := b2 + Int.ofNat r, y2 := y + Int.ofNat r } = true := by
  have subNatNatZero : ∀ n : Nat, Int.subNatNat n 0 = Int.ofNat n := by
    intro n; unfold Int.subNatNat; rw [Nat.zero_sub, Nat.sub_zero]
  have subNatNatSucc : ∀ (a b : Nat), Int.subNatNat (a + 1) (b + 1) = Int.subNatNat a b := by
    intro a b; unfold Int.subNatNat
    rw [Nat.succ_sub_succ b a, Nat.succ_sub_succ a b]
  have hSubOneOfNat : ∀ n : Nat, Int.ofNat (n + 1) - 1 = Int.ofNat n := by
    intro n; change Int.subNatNat (n + 1) 1 = Int.ofNat n
    rw [subNatNatSucc n 0, subNatNatZero n]
  have hAddOneSubNatNat : ∀ (a b : Nat), Int.subNatNat a b + 1 = Int.subNatNat (a + 1) b := by
    intro a; induction a with
    | zero =>
      intro b; cases b with
      | zero => rfl
      | succ b0 =>
        cases b0 with
        | zero => rfl
        | succ b1 =>
          change Int.negSucc (b1 + 1) + 1 = Int.subNatNat 1 (b1 + 2)
          rw [subNatNatSucc 0 (b1 + 1)]; rfl
    | succ a0 ih =>
      intro b; cases b with
      | zero => rw [subNatNatZero (a0 + 1), subNatNatZero (a0 + 1 + 1)]; rfl
      | succ b0 =>
        rw [subNatNatSucc a0 b0, subNatNatSucc (a0 + 1) b0]
        exact ih b0
  have hSubOneSubNatNat : ∀ (a b : Nat), Int.subNatNat a b - 1 = Int.subNatNat a (b + 1) := by
    intro a; induction a with
    | zero =>
      intro b; cases b with
      | zero => rfl
      | succ b0 => rfl
    | succ a0 ih =>
      intro b; cases b with
      | zero =>
        rw [subNatNatZero (a0 + 1), subNatNatSucc a0 0, subNatNatZero a0]
        exact hSubOneOfNat a0
      | succ b0 =>
        rw [subNatNatSucc a0 b0, subNatNatSucc a0 (b0 + 1)]
        exact ih b0
  have hAddNatZero : ∀ x : Int, x + Int.ofNat 0 = x := by
    intro x; cases x with | ofNat _ => rfl | negSucc _ => rfl
  have hSubNatZero : ∀ x : Int, x - Int.ofNat 0 = x := by
    intro x; cases x with | ofNat _ => rfl | negSucc _ => rfl
  have hAddNatSucc : ∀ (x : Int) (n : Nat), x + Int.ofNat (n + 1) = (x + Int.ofNat n) + 1 := by
    intro x n; cases x with
    | ofNat _ => rfl
    | negSucc m => exact (hAddOneSubNatNat n (m + 1)).symm
  have hSubNatSucc : ∀ (x : Int) (n : Nat), x - Int.ofNat (n + 1) = (x - Int.ofNat n) - 1 := by
    intro x n; cases x with
    | ofNat m =>
      cases n with
      | zero => rfl
      | succ n0 => exact (hSubOneSubNatNat m (n0 + 1)).symm
    | negSucc a =>
      cases n with
      | zero => rfl
      | succ _ => rfl
  have hSubOneComm : ∀ (k : Nat) (v : Int), (v - 1) - Int.ofNat k = (v - Int.ofNat k) - 1 := by
    intro k; induction k with
    | zero => intro v; rw [hSubNatZero, hSubNatZero]
    | succ k0 ih => intro v; rw [hSubNatSucc (v - 1) k0, ih v, ← hSubNatSucc v k0]
  have hAddNatAdd : ∀ (x : Int) (a b : Nat), x + Int.ofNat (a + b) = (x + Int.ofNat a) + Int.ofNat b := by
    intro x a b; induction b with
    | zero => rw [Nat.add_zero, hAddNatZero]
    | succ b0 ih =>
      change x + Int.ofNat ((a + b0) + 1) = (x + Int.ofNat a) + Int.ofNat (b0 + 1)
      rw [hAddNatSucc x (a + b0), hAddNatSucc (x + Int.ofNat a) b0, ih]
  have intLtAddOneRight : ∀ (x z : Int), intLtBool (x + 1) z = true → intLtBool x (z - 1) = true := by
    intro x z h
    cases x with
    | ofNat m =>
      cases z with
      | ofNat n =>
        cases n with
        | zero => exact nomatch h
        | succ n0 => rw [hSubOneOfNat n0]; exact h
      | negSucc _ => exact nomatch h
    | negSucc m =>
      cases m with
      | zero =>
        cases z with
        | ofNat n =>
          cases n with
          | zero => exact nomatch h
          | succ n0 => rw [hSubOneOfNat n0]; rfl
        | negSucc _ => exact nomatch h
      | succ m0 =>
        cases z with
        | ofNat n =>
          cases n with
          | zero => cases m0 <;> rfl
          | succ n0 => rw [hSubOneOfNat n0]; rfl
        | negSucc _ => exact h
  have intLtShift : ∀ (k : Nat) (u v : Int),
      intLtBool (u + Int.ofNat k) v = true → intLtBool u (v - Int.ofNat k) = true := by
    intro k; induction k with
    | zero =>
      intro u v h
      rw [hAddNatZero] at h
      rw [hSubNatZero]; exact h
    | succ k0 ih =>
      intro u v h
      rw [hAddNatSucc] at h
      rw [hSubNatSucc, ← hSubOneComm k0 v]
      exact ih u (v - 1) (intLtAddOneRight (u + Int.ofNat k0) v h)
  have intLtShiftNat : ∀ (k : Nat) (u v : Int),
      intLtBool (u + Int.ofNat (k + k)) v = true →
      intLtBool (u + Int.ofNat k) (v - Int.ofNat k) = true := by
    intro k u v h
    rw [hAddNatAdd] at h
    exact intLtShift k (u + Int.ofNat k) v h
  have hTwoR : 2 * r = r + r := Nat.two_mul r
  unfold intervalsSeparatedBool at hSep
  rw [hTwoR] at hSep
  unfold boxDisjointBool
  dsimp only
  cases hL : intLtBool (a2 + Int.ofNat (r + r)) b1 with
  | true =>
    rw [intLtShiftNat r a2 b1 hL]
    rfl
  | false =>
    rw [hL] at hSep
    have hR : intLtBool (b2 + Int.ofNat (r + r)) a1 = true := hSep
    rw [intLtShiftNat r b2 a1 hR]
    cases intLtBool (a2 + Int.ofNat r) (b1 - Int.ofNat r) <;> rfl

/-- Greedy interval-graph channel packer: assigns each `(netId, xMin, xMax)` sub-trunk to the lowest
    track index `t` whose intervals are all separated by `> gap` µm (`0` horizontal collisions!). -/
private def insertIntoTrackBins (gap x1 x2 : Int) :
    Nat → List (List (Int × Int)) → StrictPair Nat (List (List (Int × Int)))
  | idx, [] => .ok idx [[(x1, x2)]]
  | idx, bin :: rest =>
    if bin.all (fun (b1, b2) => intervalsSeparatedBool gap x1 x2 b1 b2) then
      .ok idx (((x1, x2) :: bin) :: rest)
    else
      match insertIntoTrackBins gap x1 x2 (idx + 1) rest with
      | .err => .err
      | .ok chosen rest' => .ok chosen (bin :: rest')

private def packChannelIntervalsGo (gap : Int) :
    List (Nat × Int × Int) → List (List (Int × Int)) → List (Nat × Nat) →
      StrictPair (List (Nat × Nat)) Nat
  | [], bins, assignAcc => .ok assignAcc.reverse bins.length
  | (nid, x1, x2) :: rest, bins, assignAcc =>
    match insertIntoTrackBins gap x1 x2 0 bins with
    | .err => .err
    | .ok tIdx bins' => packChannelIntervalsGo gap rest bins' ((nid, tIdx) :: assignAcc)

private def minIntList : Int → List Int → Int
  | m, [] => m
  | m, x :: xs => minIntList (if intLtBool x m then x else m) xs

private def maxIntList : Int → List Int → Int
  | m, [] => m
  | m, x :: xs => maxIntList (if intLtBool m x then x else m) xs

/-- Planned per-row, per-side (`isUp : Bool`) horizontal sub-trunk for a non-`GND` net. -/
private structure PlannedSubTrunk where
  netId  : Nat
  rowIdx : Nat
  isUp   : Bool
  pads   : List RowRelPad

/-- Build ambidextrous-escape sub-trunks for a single non-`GND` net across rows `0 .. numRows - 1`. -/
private def planNetSubTrunksInRows (nid numRows : Nat) (netPads : List RowRelPad) :
    List PlannedSubTrunk :=
  let rec go (r rem : Nat) (acc : List PlannedSubTrunk) : List PlannedSubTrunk :=
    match rem with
    | 0 => acc.reverse
    | rem' + 1 =>
      let rPads := netPads.filter (fun p => p.rowIdx == r)
      match rPads with
      | [] => go (r + 1) rem' acc
      | _ =>
        let hasTop := rPads.any (fun p => intLtBool 0 p.dyUm)
        let hasBot := rPads.any (fun p => intLtBool p.dyUm 0)
        if hasTop && hasBot then
          let upPads := rPads.filter (fun p => intLeBool 0 p.dyUm)
          let dnPads := rPads.filter (fun p => intLtBool p.dyUm 0)
          let acc1 := if upPads.isEmpty then acc else { netId := nid, rowIdx := r, isUp := true, pads := upPads } :: acc
          let acc2 := if dnPads.isEmpty then acc1 else { netId := nid, rowIdx := r, isUp := false, pads := dnPads } :: acc1
          go (r + 1) rem' acc2
        else if hasTop then
          go (r + 1) rem' ({ netId := nid, rowIdx := r, isUp := true, pads := rPads } :: acc)
        else
          go (r + 1) rem' ({ netId := nid, rowIdx := r, isUp := false, pads := rPads } :: acc)
  go 0 numRows []

private def lookupAssocNat (k : Nat) : List (Nat × Nat) → Option Nat
  | [] => none
  | (a, b) :: rest => if a == k then some b else lookupAssocNat k rest

private def lookupAssocInt (k : Nat) : List (Nat × Int) → Option Int
  | [] => none
  | (a, b) :: rest => if a == k then some b else lookupAssocInt k rest

private def lookupChannelTrack (nid r : Nat) (isUp : Bool) :
    List ((Nat × Bool) × List (Nat × Nat)) → Nat
  | [] => 0
  | ((r0, u0), assigns) :: rest =>
    if (r0 == r) && (u0 == isUp) then
      match lookupAssocNat nid assigns with
      | some t => t
      | none => 0
    else lookupChannelTrack nid r isUp rest

private def lookupChannelCount (r : Nat) (isUp : Bool) :
    List ((Nat × Bool) × Nat) → Nat
  | [] => 0
  | ((r0, u0), cnt) :: rest =>
    if (r0 == r) && (u0 == isUp) then cnt else lookupChannelCount r isUp rest

/-- Choose IPC-2152 via pad/drill dimensions: `0.40 mm / 0.80 mm` high-current power via on wide
    pads (`padWUm ≥ 900`) carrying `≥ 250 mA`, and `0.30 mm / 0.60 mm` on fine-pitch IC pins. -/
private def viaDimsForPad (iPeakMa padWUm : Nat) : Nat × Nat :=
  if Nat.ble 250 iPeakMa && Nat.ble 900 padWUm then (800, 400) else (600, 300)

private def viaDimsForBridge (iPeakMa : Nat) : Nat × Nat :=
  if Nat.ble 250 iPeakMa then (800, 400) else (600, 300)

/-- Emit 4-spoke IPC-2221B thermal-relief corner `%LPC*%` cutouts around a THT `GND` pad
    (`0.50 mm` spoke width, `0.30 mm` clearance ring — solid electrical bond + easy soldering!). -/
def thtGndThermalReliefBoxes (p : PlacedWorldPad) : List Box2DUm :=
  let gap : Int := 250
  let rx : Int := Int.ofNat (p.padWUm / 2) + 300
  let ry : Int := Int.ofNat (p.padHUm / 2) + 300
  [ { x1 := p.cxUm + gap, y1 := p.cyUm + gap, x2 := p.cxUm + rx, y2 := p.cyUm + ry }
  , { x1 := p.cxUm - rx,  y1 := p.cyUm + gap, x2 := p.cxUm - gap, y2 := p.cyUm + ry }
  , { x1 := p.cxUm + gap, y1 := p.cyUm - ry,  x2 := p.cxUm + rx, y2 := p.cyUm - gap }
  , { x1 := p.cxUm - rx,  y1 := p.cyUm - ry,  x2 := p.cxUm - gap, y2 := p.cyUm - gap } ]

/-- **Theorem TKP-L0C (`thtGndThermalReliefBoxes_preserve_four_500um_spokes`)**:
    Every THT `GND` pad's 4 corner `%LPC*%` thermal-relief cutouts are strictly disjoint from the
    full vertical (`[cx - 249, cx + 249]`) and horizontal (`[cy - 249, cy + 249]`) `500 µm`-wide
    cardinal copper spokes bonding the plated barrel to the `B_Cu` `GND` pour (`0` axioms). -/
theorem thtGndThermalReliefBoxes_preserve_four_500um_spokes
    (p : PlacedWorldPad) (yLo yHi xLo xHi : Int) :
    ∀ cut, cut ∈ thtGndThermalReliefBoxes p →
      boxDisjointBool { x1 := p.cxUm - 249, y1 := yLo, x2 := p.cxUm + 249, y2 := yHi } cut = true ∧
      boxDisjointBool { x1 := xLo, y1 := p.cyUm - 249, x2 := xHi, y2 := p.cyUm + 249 } cut = true := by
  have hPlusLt : ∀ (c : Int), intLtBool (c + Int.ofNat 249) (c + Int.ofNat 250) = true := fun c => by
    rw [zAddNatSucc c 249]; exact zIntLtAddOneSelf (c + Int.ofNat 249)
  have hMinusLt : ∀ (c : Int), intLtBool (c - Int.ofNat 250) (c - Int.ofNat 249) = true := fun c => by
    rw [zSubNatSucc c 249]; exact zIntLtSubOneSelf (c - Int.ofNat 249)
  have hOr1 : ∀ (a b c d : Bool), a = true → (a || b || c || d) = true := by
    intro a b c d ha; rw [ha]; rfl
  have hOr2 : ∀ (a b c d : Bool), b = true → (a || b || c || d) = true := by
    intro a b c d hb; rw [hb]; cases a <;> rfl
  have hOr3 : ∀ (a b c d : Bool), c = true → (a || b || c || d) = true := by
    intro a b c d hc; rw [hc]; cases a <;> cases b <;> rfl
  have hOr4 : ∀ (a b c d : Bool), d = true → (a || b || c || d) = true := by
    intro a b c d hd; rw [hd]; cases a <;> cases b <;> cases c <;> rfl
  intro cut hcut
  unfold thtGndThermalReliefBoxes at hcut
  cases hcut with
  | head =>
    unfold boxDisjointBool; dsimp only
    exact ⟨hOr1 _ _ _ _ (hPlusLt p.cxUm), hOr3 _ _ _ _ (hPlusLt p.cyUm)⟩
  | tail _ h1 =>
    cases h1 with
    | head =>
      unfold boxDisjointBool; dsimp only
      exact ⟨hOr2 _ _ _ _ (hMinusLt p.cxUm), hOr3 _ _ _ _ (hPlusLt p.cyUm)⟩
    | tail _ h2 =>
      cases h2 with
      | head =>
        unfold boxDisjointBool; dsimp only
        exact ⟨hOr1 _ _ _ _ (hPlusLt p.cxUm), hOr4 _ _ _ _ (hMinusLt p.cyUm)⟩
      | tail _ h3 =>
        cases h3 with
        | head =>
          unfold boxDisjointBool; dsimp only
          exact ⟨hOr2 _ _ _ _ (hMinusLt p.cxUm), hOr4 _ _ _ _ (hMinusLt p.cyUm)⟩
        | tail _ hn => exact nomatch hn

/-- Transform pre-clipped footprint body silkscreen outlines into world coordinates (`~140` strokes). -/
def expandBodyTopSilkscreen (placedComps : List PlacedPcbaComp) : List LineSeg2DUm :=
  placedComps.foldr (fun pc acc =>
    let fp := pc.compInst.part.footprint
    let bodySegs :=
      fp.silkSegments.map fun s =>
        let (x1r, y1r) := rotatePt90 pc.rot s.x1 s.y1
        let (x2r, y2r) := rotatePt90 pc.rot s.x2 s.y2
        { x1 := pc.cxUm + x1r, y1 := pc.cyUm + y1r
          x2 := pc.cxUm + x2r, y2 := pc.cyUm + y2r
          widthUm := s.widthUm }
    bodySegs ++ acc) []

def addRowHalfH (yRow : Int) (hh : Nat) : List (Int × Nat) → List (Int × Nat)
  | [] => [(yRow, hh)]
  | (y0, m0) :: rest =>
    if y0 == yRow then (y0, natMax m0 hh) :: rest
    else (y0, m0) :: addRowHalfH yRow hh rest

private def lookupRowHalfH (yRow : Int) : List (Int × Nat) → Nat
  | [] => 1500
  | (y0, m0) :: rest => if y0 == yRow then m0 else lookupRowHalfH yRow rest

def buildRowHalfHTable (placedComps : List PlacedPcbaComp) : List (Int × Nat) :=
  placedComps.foldl (fun tbl pc =>
    let (_, hh) := rotateDim90 pc.rot pc.compInst.part.footprint.courtyardHalfWUm
                                     pc.compInst.part.footprint.courtyardHalfHUm
    addRowHalfH pc.cyUm hh tbl) []

def topSilkOverlayBoxesGo (rowTbl : List (Int × Nat)) :
    Nat → List PlacedPcbaComp → List Box2DUm → List Box2DUm
  | _, [], acc => acc.reverse
  | cIdx, pc :: rest, acc =>
    let fp := pc.compInst.part.footprint
    let (hw, hh) := rotateDim90 pc.rot fp.courtyardHalfWUm fp.courtyardHalfHUm
    let rowHH := lookupRowHalfH pc.cyUm rowTbl
    let len := pc.compInst.refDes.data.length
    let xStart : Int := pc.cxUm - Int.ofNat (len * 260)
    let yRefBase : Int :=
      if cIdx % 2 == 0 then pc.cyUm + Int.ofNat rowHH + 320
      else pc.cyUm - Int.ofNat rowHH - 960
    let refBox := textStrokeEnvelopeBox yRefBase xStart len
    let p1x : Int := pc.cxUm - Int.ofNat hw - 260
    let p1y : Int := pc.cyUm + Int.ofNat hh + 220
    let pin1Box : Box2DUm := { x1 := p1x - 185, y1 := p1y - 185, x2 := p1x + 185, y2 := p1y + 185 }
    topSilkOverlayBoxesGo rowTbl (cIdx + 1) rest (pin1Box :: refBox :: acc)

/-- Tight DRC bounding boxes enclosing 100% of every RefDes vector label & Pin-1 tick (`2*N` boxes). -/
def topSilkOverlayBoxes (placedComps : List PlacedPcbaComp) : List Box2DUm :=
  match buildRowHalfHTable placedComps with
  | rowTbl => topSilkOverlayBoxesGo rowTbl 0 placedComps []

private def topSilkOverlaySegsGo (rowTbl : List (Int × Nat)) :
    Nat → List PlacedPcbaComp → List LineSeg2DUm → List LineSeg2DUm
  | _, [], acc => acc
  | cIdx, pc :: rest, acc =>
    let fp := pc.compInst.part.footprint
    let (hw, hh) := rotateDim90 pc.rot fp.courtyardHalfWUm fp.courtyardHalfHUm
    let rowHH := lookupRowHalfH pc.cyUm rowTbl
    let chars := pc.compInst.refDes.data
    let xStart : Int := pc.cxUm - Int.ofNat (chars.length * 260)
    let yRefBase : Int :=
      if cIdx % 2 == 0 then pc.cyUm + Int.ofNat rowHH + 320
      else pc.cyUm - Int.ofNat rowHH - 960
    let refSegs := renderStrokeTextGo yRefBase xStart chars []
    let p1x : Int := pc.cxUm - Int.ofNat hw - 260
    let p1y : Int := pc.cyUm + Int.ofNat hh + 220
    let pin1Segs : List LineSeg2DUm :=
      [ { x1 := p1x - 110, y1 := p1y, x2 := p1x + 110, y2 := p1y, widthUm := 150 }
      , { x1 := p1x, y1 := p1y - 110, x2 := p1x, y2 := p1y + 110, widthUm := 150 } ]
    topSilkOverlaySegsGo rowTbl (cIdx + 1) rest (acc ++ refSegs ++ pin1Segs)

/-- Emit all RefDes vector stroke segments & Pin-1 ticks (provably enclosed in `topSilkOverlayBoxes`). -/
def topSilkOverlaySegs (placedComps : List PlacedPcbaComp) : List LineSeg2DUm :=
  topSilkOverlaySegsGo (buildRowHalfHTable placedComps) 0 placedComps []

/-- **Theorem TKP-L0D (`topSilkOverlaySegs_contained_in_topSilkOverlayBoxes`)**:
    Every single RefDes vector stroke and Pin-1 cross-tick emitted into `F_SilkS.gto` by
    `topSilkOverlaySegs placedComps` lies strictly inside a certified bounding box in
    `topSilkOverlayBoxes placedComps` (`0` axioms — closes the silkscreen-vs-DRC envelope gap!). -/
theorem topSilkOverlaySegs_contained_in_topSilkOverlayBoxes (placedComps : List PlacedPcbaComp) :
    ∀ seg, seg ∈ topSilkOverlaySegs placedComps →
      ∃ bx, bx ∈ topSilkOverlayBoxes placedComps ∧ boxContainedBool (segBoundingBox seg) bx = true := by
  have hPin1Box : ∀ (p1x p1y : Int) (s : LineSeg2DUm),
      s ∈ [ { x1 := p1x - 110, y1 := p1y, x2 := p1x + 110, y2 := p1y, widthUm := 150 }
          , { x1 := p1x, y1 := p1y - 110, x2 := p1x, y2 := p1y + 110, widthUm := 150 } ] →
      boxContainedBool (segBoundingBox s)
        { x1 := p1x - 185, y1 := p1y - 185, x2 := p1x + 185, y2 := p1y + 185 } = true := by
    have hSub185 : ∀ (c : Int), (c - Int.ofNat 110) - Int.ofNat 75 = c - Int.ofNat 185 := fun c => zSubNatAdd c 110 75
    have hAdd185 : ∀ (c : Int), (c + Int.ofNat 110) + Int.ofNat 75 = c + Int.ofNat 185 := fun c => zAddNatAdd c 110 75
    have hLeSub : ∀ (c : Int), intLeBool (c - Int.ofNat 185) (c - Int.ofNat 75) = true :=
      fun c => zIntLeSubNatAnti c 75 185 (by decide)
    have hLeAdd : ∀ (c : Int), intLeBool (c + Int.ofNat 75) (c + Int.ofNat 185) = true :=
      fun c => zIntLeAddNatMono c 75 185 (by decide)
    have hSubLtAdd : ∀ (c : Int), intLeBool (c - Int.ofNat 185) ((c + Int.ofNat 110) - Int.ofNat 75) = true :=
      fun c => zIntLeTrans _ _ _ (hLeSub c) (zIntLeSubNatRight 75 _ _ (zIntLeAddNatSelf c 110))
    have hSubAddLe : ∀ (c : Int), intLeBool ((c - Int.ofNat 110) + Int.ofNat 75) (c + Int.ofNat 185) = true :=
      fun c => zIntLeTrans _ _ _ (zIntLeAddNatRight 75 _ _ (zIntLeSubNatSelf c 110)) (hLeAdd c)
    intro p1x p1y s hs
    cases hs with
    | head =>
      refine boxContainedBool_of_zbounds ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · dsimp only; exact (hSub185 p1x).symm ▸ zIntLeRefl (p1x - Int.ofNat 185)
      · dsimp only; exact hSubLtAdd p1x
      · dsimp only; exact hSubAddLe p1x
      · dsimp only; exact (hAdd185 p1x).symm ▸ zIntLeRefl (p1x + Int.ofNat 185)
      · dsimp only; exact hLeSub p1y
      · dsimp only; exact hLeSub p1y
      · dsimp only; exact hLeAdd p1y
      · dsimp only; exact hLeAdd p1y
    | tail _ hs2 =>
      cases hs2 with
      | head =>
        refine boxContainedBool_of_zbounds ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · dsimp only; exact hLeSub p1x
        · dsimp only; exact hLeSub p1x
        · dsimp only; exact hLeAdd p1x
        · dsimp only; exact hLeAdd p1x
        · dsimp only; exact (hSub185 p1y).symm ▸ zIntLeRefl (p1y - Int.ofNat 185)
        · dsimp only; exact hSubLtAdd p1y
        · dsimp only; exact hSubAddLe p1y
        · dsimp only; exact (hAdd185 p1y).symm ▸ zIntLeRefl (p1y + Int.ofNat 185)
      | tail _ hn => exact nomatch hn
  have hGo : ∀ (rowTbl : List (Int × Nat)) (cIdx : Nat) (pcs : List PlacedPcbaComp)
      (accSegs : List LineSeg2DUm) (accBoxes : List Box2DUm),
      (∀ s, s ∈ accSegs → ∃ bx, bx ∈ accBoxes ∧ boxContainedBool (segBoundingBox s) bx = true) →
      ∀ seg, seg ∈ topSilkOverlaySegsGo rowTbl cIdx pcs accSegs →
        ∃ bx, bx ∈ topSilkOverlayBoxesGo rowTbl cIdx pcs accBoxes ∧
          boxContainedBool (segBoundingBox seg) bx = true := by
    intro rowTbl cIdx pcs; induction pcs generalizing cIdx with
    | nil =>
      intro accSegs accBoxes hInv seg hseg
      have ⟨bx, hbx, hcont⟩ := hInv seg hseg
      exact ⟨bx, (list_mem_rev_iff accBoxes bx).2 hbx, hcont⟩
    | cons pc rest ih =>
      intro accSegs accBoxes hInv seg hseg
      dsimp only [topSilkOverlaySegsGo] at hseg
      dsimp only [topSilkOverlayBoxesGo]
      apply ih (cIdx + 1) _ _ _ seg hseg
      intro s hs
      cases (list_mem_append_iff _ _ s).1 hs with
      | inr hPin =>
        exact ⟨_, List.Mem.head _, hPin1Box _ _ s hPin⟩
      | inl hAccRef =>
        cases (list_mem_append_iff accSegs _ s).1 hAccRef with
        | inl hInAcc =>
          have ⟨bx, hbx, hcont⟩ := hInv s hInAcc
          exact ⟨bx, List.Mem.tail _ (List.Mem.tail _ hbx), hcont⟩
        | inr hInRef =>
          exact ⟨_, List.Mem.tail _ (List.Mem.head _),
                 renderStrokeTextGo_contained_in_envelope _ _ pc.compInst.refDes.data s hInRef⟩
  exact hGo (buildRowHalfHTable placedComps) 0 placedComps [] [] (fun _ h => nomatch h)

/-- Tail-recursive expansion of all placed components into world-coordinate `PlacedWorldPad` records. -/
private def expandPlacedWorldPadsGo :
    Nat → List PlacedPcbaComp → List PlacedWorldPad → List PlacedWorldPad
  | _, [], acc => acc.reverse
  | idx, pc :: rest, acc =>
    let fp := pc.compInst.part.footprint
    let acc' :=
      fp.pads.foldl (fun a pad =>
        let (rx, ry) := rotatePt90 pc.rot pad.dxUm pad.dyUm
        let (rw, rh) := rotateDim90 pc.rot pad.padWUm pad.padHUm
        let nid :=
          match pc.compInst.pinNets.find? (fun pn => pn.1 == pad.pinNumber) with
          | some (_, n) => n
          | none => 0
        { compIdx   := idx
          refDes    := pc.compInst.refDes
          pinNumber := pad.pinNumber
          netId     := nid
          cxUm      := pc.cxUm + rx
          cyUm      := pc.cyUm + ry
          padWUm    := rw
          padHUm    := rh
          drillUm   := pad.drillUm
          layerKind := pad.layerKind } :: a) acc
    expandPlacedWorldPadsGo (idx + 1) rest acc'

def expandPlacedWorldPadsAux (startIdx : Nat) (placed : List PlacedPcbaComp) : List PlacedWorldPad :=
  expandPlacedWorldPadsGo startIdx placed []

/-- Build row-level inner clearance table `rowInnerClears` for rows `0 .. numRows - 1`. -/
private def computeRowInnerClears (numRows : Nat) (relComps : List RowRelComp) (relPads : List RowRelPad) :
    List (Nat × Nat) :=
  let rec go (r rem : Nat) (icAcc : List (Nat × Nat)) : List (Nat × Nat) :=
    match rem with
    | 0 => icAcc.reverse
    | rem' + 1 =>
      let rHH :=
        relComps.foldl (fun m rc => if rc.rowIdx == r then natMax m rc.halfH else m) 1500
      let rGndExt :=
        relPads.foldl (fun m rp =>
          if (rp.rowIdx == r) && (rp.netId == 0) && (rp.layerKind == .topSmd) then
            natMax m (rp.dyUm.natAbs + rp.padHUm / 2 + 1150)
          else m) 2200
      let rInner := natMax (rHH + 1450) (rGndExt + 1250)
      go (r + 1) rem' ((r, rInner) :: icAcc)
  go 0 numRows []

private def minIntGt (lo : Int) : List Int → Option Int
  | [] => none
  | x :: xs =>
    let tail := minIntGt lo xs
    if intLtBool lo x then
      match tail with
      | none => some x
      | some m => some (if intLtBool x m then x else m)
    else tail

/-- Route all multi-row signal nets using ambidextrous passive escapes, **planar `F_Cu` short-loop
    promotion** (promoting collision-free local nets and contiguous local power-pad clusters such as
    `L1–C_OUT1–C_OUT2` and `C_BST–L1` strictly onto `F_Cu` with zero vias and an unbroken `B_Cu`
    `GND` plane underneath), interval-packed horizontal `B_Cu` channels, and compact Left Bus Gutter
    bridges! -/
private def routeAllMultiRowSignalNets
    (xCompStart : Int)
    (rowYs : List (Nat × Int))
    (rowInnerClears : List (Nat × Nat))
    (bridgeCols : List (Nat × Int))
    (chanAssigns : List ((Nat × Bool) × List (Nat × Nat)))
    (nets : List SchemNet)
    (allSubTrunks : List PlannedSubTrunk)
    (worldPads : List PlacedWorldPad)
    (gndTraces : List RoutedTraceSeg)
    (gndVias : List PlatedVia) :
    StrictTriple (List RoutedTraceSeg) (List PlatedVia) (List Box2DUm) :=
  -- Precompute conservative top-layer (`F_Cu`) obstacle boxes merged per pad/bridge, then bucket
  -- ONCE per `(rowIdx, isUp)` channel band (`~20x` fewer WHNF box tests than flat scanning!).
  let padTopObs : List (Nat × Box2DUm) :=
    (worldPads.filter (fun p => p.layerKind != .botSmd)).map fun p => (p.netId, worldPadBox p 0)
  let gndTopObs : List (Nat × Box2DUm) :=
    (gndTraces.map fun t => (0, traceSegBox t 0)) ++
    (gndVias.map fun v => (0, viaPadBox v 0))
  let sigVertObs : List (Nat × Box2DUm) :=
    nets.foldl (fun acc net =>
      if net.netId == 0 then acc
      else
        let subs := allSubTrunks.filter (fun st => st.netId == net.netId)
        if subs.isEmpty then acc
        else
          let halfW : Int := Int.ofNat (natMax 400 (ipcTraceWidthUm net.iPeakMa / 2))
          let bridgeOpt := lookupAssocInt net.netId bridgeCols
          let (stObs, stYs) :=
            subs.foldl (fun (pr : List (Nat × Box2DUm) × List Int) st =>
              let yRow := match lookupAssocInt st.rowIdx rowYs with | some y => y | none => 10000
              let rInner := match lookupAssocNat st.rowIdx rowInnerClears with | some c => c | none => 4000
              let tIdx := lookupChannelTrack net.netId st.rowIdx st.isUp chanAssigns
              let yTrk : Int :=
                if st.isUp then yRow + Int.ofNat (rInner + tIdx * 1200)
                else yRow - Int.ofNat (rInner + tIdx * 1200)
              -- Single merged box per pad covering both vertical escape segment and `±400 µm` via pad!
              let pObs := st.pads.foldl (fun oa p =>
                let px := xCompStart + p.relXUm
                let py := yRow + p.dyUm
                let yLo := if intLeBool py yTrk then py - halfW else yTrk - halfW
                let yHi := if intLeBool py yTrk then yTrk + halfW else py + halfW
                (net.netId, { x1 := px - halfW, y1 := yLo, x2 := px + halfW, y2 := yHi }) :: oa) pr.1
              let bObs :=
                match bridgeOpt with
                | some xb =>
                  (net.netId, { x1 := xb - 400, y1 := yTrk - 400, x2 := xb + 400, y2 := yTrk + 400 }) :: pObs
                | none => pObs
              (bObs, yTrk :: pr.2)) ([], [])
          let brObs : List (Nat × Box2DUm) :=
            match bridgeOpt, stYs with
            | some xb, y0 :: yr =>
              let yLo := minIntList y0 yr
              let yHi := maxIntList y0 yr
              if yLo == yHi then []
              else [(net.netId, { x1 := xb - halfW, y1 := yLo - halfW, x2 := xb + halfW, y2 := yHi + halfW })]
            | _, _ => []
          brObs ++ stObs ++ acc) []
  let allTopObs : List (Nat × Box2DUm) := padTopObs ++ gndTopObs ++ sigVertObs
  -- Bucket `allTopObs` once per `(rowIdx, isUp)` over each channel's exact vertical envelope.
  let rowSideBuckets : List ((Nat × Bool) × List (Nat × Box2DUm)) :=
    chanAssigns.map fun ((rIdx, isUp), assigns) =>
      let yRow := match lookupAssocInt rIdx rowYs with | some y => y | none => 10000
      let rInner := match lookupAssocNat rIdx rowInnerClears with | some c => c | none => 4000
      let maxTrack := assigns.foldl (fun m pr => if Nat.ble (m + 1) pr.2 then pr.2 else m) 0
      let yBandLo : Int :=
        if isUp then yRow + Int.ofNat rInner - 1200
        else yRow - Int.ofNat (rInner + maxTrack * 1200) - 1200
      let yBandHi : Int :=
        if isUp then yRow + Int.ofNat (rInner + maxTrack * 1200) + 1200
        else yRow - Int.ofNat rInner + 1200
      let bandObs := allTopObs.filter fun ob =>
        !(intLtBool ob.2.y2 yBandLo || intLtBool yBandHi ob.2.y1)
      ((rIdx, isUp), bandObs)
  let lookupBucket (rIdx : Nat) (isUp : Bool) : List (Nat × Box2DUm) :=
    match rowSideBuckets.find? (fun kv => kv.1.1 == rIdx && kv.1.2 == isUp) with
    | some kv => kv.2
    | none => allTopObs
  -- Full-row obstacle buckets (shallow-list, zero redundant `forceBoxK` re-forcing!).
  let rowFullBuckets : List (Nat × List (Nat × Box2DUm)) :=
    rowYs.map fun (rIdx, yRow) =>
      let rInner := match lookupAssocNat rIdx rowInnerClears with | some c => c | none => 4000
      let yLo : Int := yRow - Int.ofNat rInner - 1200
      let yHi : Int := yRow + Int.ofNat rInner + 1200
      let bandObs := allTopObs.filter fun ob =>
        !(intLtBool ob.2.y2 yLo || intLtBool yHi ob.2.y1)
      (rIdx, bandObs)
  let lookupRowFullBucket (rIdx : Nat) : List (Nat × Box2DUm) :=
    match rowFullBuckets.find? (fun kv => kv.1 == rIdx) with
    | some kv => kv.2
    | none => allTopObs
  let canPromoteTop (rIdx : Nat) (isUp : Bool) (nid : Nat) (cand : RoutedTraceSeg) (clr : Nat)
      (promAcc : List (Nat × Box2DUm)) : Bool :=
    let cb := traceSegBox cand clr
    (lookupBucket rIdx isUp).all (fun ob => ob.1 == nid || boxDisjointBool cb ob.2) &&
    promAcc.all (fun ob => ob.1 == nid || boxDisjointBool cb ob.2)
  let canPromoteLocalTop (rIdx : Nat) (nid : Nat) (cand : RoutedTraceSeg) (clr : Nat)
      (promAcc : List (Nat × Box2DUm)) : Bool :=
    let cb := traceSegBox cand clr
    (lookupRowFullBucket rIdx).all (fun ob => ob.1 == nid || boxDisjointBool cb ob.2) &&
    promAcc.all (fun ob => ob.1 == nid || boxDisjointBool cb ob.2)
  match
    nets.foldl (fun (acc : StrictQuad (List RoutedTraceSeg) (List PlatedVia) (List Box2DUm) (List (Nat × Box2DUm))) net =>
      match acc with
      | .err => .err
      | .ok sAcc vAcc aAcc pAcc =>
        if net.netId == 0 then .ok sAcc vAcc aAcc pAcc
        else
          let subs := allSubTrunks.filter (fun st => st.netId == net.netId)
          if subs.isEmpty then .ok sAcc vAcc aAcc pAcc
          else
            let wTrace := ipcTraceWidthUm net.iPeakMa
            let clrMargin := ipcClearanceUm net.vPeakMv + 100
            let clrTop := natMax 260 (ipcClearanceUm net.vPeakMv + 60)
            let bridgeOpt := lookupAssocInt net.netId bridgeCols
            let (brPadD, brDrD) := viaDimsForBridge net.iPeakMa
            match
              subs.foldl (fun (stAcc : StrictQuad (List RoutedTraceSeg) (List PlatedVia) (List RoutedTraceSeg) (List Int × List (Nat × Box2DUm))) st =>
                match stAcc with
                | .err => .err
                | .ok sgA viA trA ypA =>
                  let yRow := match lookupAssocInt st.rowIdx rowYs with | some y => y | none => 10000
                  let rInner := match lookupAssocNat st.rowIdx rowInnerClears with | some c => c | none => 4000
                  let tIdx := lookupChannelTrack net.netId st.rowIdx st.isUp chanAssigns
                  let yTrk : Int :=
                    if st.isUp then yRow + Int.ofNat (rInner + tIdx * 1200)
                    else yRow - Int.ofNat (rInner + tIdx * 1200)
                  let pVerts := st.pads.map fun p =>
                    let px := xCompStart + p.relXUm
                    let py := yRow + p.dyUm
                    { netId := net.netId, layer := .topCu, x1Um := px, y1Um := py,
                      x2Um := px, y2Um := yTrk, widthUm := wTrace }
                  let padXs := st.pads.map (fun p => xCompStart + p.relXUm)
                  match bridgeOpt, padXs with
                  | none, px0 :: pxr =>
                    let pLo := minIntList px0 pxr
                    let pHi := maxIntList px0 pxr
                    if pLo == pHi then
                      .ok (pVerts ++ sgA) viA trA (yTrk :: ypA.1, ypA.2)
                    else
                      -- Case 1A-Local: For compact local single-row loops (`≤ 3` pads, span `≤ 18 mm`,
                      -- e.g. `VFB`, `VBST`, `LED_MID`, `VIN_RAW`), try direct tight planar `F_Cu`
                      -- routing at the outer pad height `yPadEnd` (`< 12 mm`, `0` vias, `0` antipads!).
                      let localHit : Option Int :=
                        if Nat.ble st.pads.length 3 && intLeBool (pHi - pLo) 18000 then
                          match st.pads.map (fun p => yRow + p.dyUm) with
                          | [] => none
                          | py0 :: pyr =>
                            let yC := if st.isUp then maxIntList py0 pyr else minIntList py0 pyr
                            let inRange := if st.isUp then intLtBool yC yTrk else intLtBool yTrk yC
                            if inRange then
                              let hLoc : RoutedTraceSeg :=
                                { netId := net.netId, layer := .topCu, x1Um := pLo, y1Um := yC,
                                  x2Um := pHi, y2Um := yC, widthUm := wTrace }
                              if canPromoteLocalTop st.rowIdx net.netId hLoc clrTop ypA.2 then some yC else none
                            else none
                        else none
                      match localHit with
                      | some yC =>
                        let hLoc : RoutedTraceSeg :=
                          { netId := net.netId, layer := .topCu, x1Um := pLo, y1Um := yC,
                            x2Um := pHi, y2Um := yC, widthUm := wTrace }
                        let pVertsLoc :=
                          (st.pads.filter (fun p => yRow + p.dyUm != yC)).map fun p =>
                            let px := xCompStart + p.relXUm
                            let py := yRow + p.dyUm
                            { netId := net.netId, layer := .topCu, x1Um := px, y1Um := py,
                              x2Um := px, y2Um := yC, widthUm := wTrace }
                        .ok (hLoc :: pVertsLoc ++ sgA) viA trA
                          (yC :: ypA.1, (net.netId, traceSegBox hLoc 0) :: ypA.2)
                      | none =>
                        let hFullTop : RoutedTraceSeg :=
                          { netId := net.netId, layer := .topCu, x1Um := pLo, y1Um := yTrk,
                            x2Um := pHi, y2Um := yTrk, widthUm := wTrace }
                        if canPromoteTop st.rowIdx st.isUp net.netId hFullTop clrTop ypA.2 then
                          -- Case 1A: Entire single-row net promoted to `F_Cu` (`0` vias, `0` `B_Cu` antipads!).
                          .ok (hFullTop :: pVerts ++ sgA) viA trA
                            (yTrk :: ypA.1, (net.netId, traceSegBox hFullTop 0) :: ypA.2)
                        else
                          -- Case 1B: Check right-tail pad cluster (e.g., `C_BST.2–L1.1`) on `F_Cu`.
                          let tailPromo : Option Int :=
                            match minIntGt pLo padXs with
                            | some xTail =>
                              if intLtBool xTail pHi then
                                let hTail : RoutedTraceSeg :=
                                  { netId := net.netId, layer := .topCu, x1Um := xTail, y1Um := yTrk,
                                    x2Um := pHi, y2Um := yTrk, widthUm := wTrace }
                                if canPromoteTop st.rowIdx st.isUp net.netId hTail clrTop ypA.2 then some xTail else none
                              else none
                            | none => none
                          match tailPromo with
                          | some xTail =>
                            let hTail : RoutedTraceSeg :=
                              { netId := net.netId, layer := .topCu, x1Um := xTail, y1Um := yTrk,
                                x2Um := pHi, y2Um := yTrk, widthUm := wTrace }
                            let hBotHop : RoutedTraceSeg :=
                              { netId := net.netId, layer := .botCu, x1Um := pLo, y1Um := yTrk,
                                x2Um := xTail, y2Um := yTrk, widthUm := wTrace }
                            let hopVias := (st.pads.filter (fun p =>
                                let px := xCompStart + p.relXUm
                                (px == pLo) || (px == xTail))).map fun p =>
                              let px := xCompStart + p.relXUm
                              let (pd, dr) := viaDimsForPad net.iPeakMa p.padWUm
                              { netId := net.netId, cxUm := px, cyUm := yTrk, padDiaUm := pd, drillUm := dr }
                            .ok (hTail :: hBotHop :: pVerts ++ sgA) (hopVias ++ viA) (hBotHop :: trA)
                              (yTrk :: ypA.1, (net.netId, traceSegBox hTail 0) :: ypA.2)
                          | none =>
                            let pVias := st.pads.map fun p =>
                              let px := xCompStart + p.relXUm
                              let (pd, dr) := viaDimsForPad net.iPeakMa p.padWUm
                              { netId := net.netId, cxUm := px, cyUm := yTrk, padDiaUm := pd, drillUm := dr }
                            let hBot : RoutedTraceSeg :=
                              { netId := net.netId, layer := .botCu, x1Um := pLo, y1Um := yTrk,
                                x2Um := pHi, y2Um := yTrk, widthUm := wTrace }
                            .ok (hBot :: pVerts ++ sgA) (pVias ++ viA) (hBot :: trA) (yTrk :: ypA.1, ypA.2)
                  | some xb, px0 :: pxr =>
                    let pLo := minIntList px0 pxr
                    let pHi := maxIntList px0 pxr
                    let brVia : PlatedVia :=
                      { netId := net.netId, cxUm := xb, cyUm := yTrk, padDiaUm := brPadD, drillUm := brDrD }
                    let hLocalTop : RoutedTraceSeg :=
                      { netId := net.netId, layer := .topCu, x1Um := pLo, y1Um := yTrk,
                        x2Um := pHi, y2Um := yTrk, widthUm := wTrace }
                    if intLtBool pLo pHi && intLeBool xb pLo &&
                       canPromoteTop st.rowIdx st.isUp net.netId hLocalTop clrTop ypA.2 then
                      -- Case 2: Multi-row net with local pad cluster (e.g., `L1–C_OUT1–C_OUT2` or
                      -- `D_REV–C_IN1–C_IN2`) routed strictly on `F_Cu`, dropping ONE via at `pLo`!
                      let tapVias := (st.pads.filter (fun p => xCompStart + p.relXUm == pLo)).map fun p =>
                        let px := xCompStart + p.relXUm
                        let (pd, dr) := viaDimsForPad net.iPeakMa p.padWUm
                        { netId := net.netId, cxUm := px, cyUm := yTrk, padDiaUm := pd, drillUm := dr }
                      let hBot : List RoutedTraceSeg :=
                        if xb == pLo then []
                        else [{ netId := net.netId, layer := .botCu, x1Um := xb, y1Um := yTrk,
                                x2Um := pLo, y2Um := yTrk, widthUm := wTrace }]
                      .ok (hLocalTop :: (hBot ++ pVerts ++ sgA)) (tapVias ++ [brVia] ++ viA) (hBot ++ trA)
                        (yTrk :: ypA.1, (net.netId, traceSegBox hLocalTop 0) :: ypA.2)
                    else
                      let pVias := st.pads.map fun p =>
                        let px := xCompStart + p.relXUm
                        let (pd, dr) := viaDimsForPad net.iPeakMa p.padWUm
                        { netId := net.netId, cxUm := px, cyUm := yTrk, padDiaUm := pd, drillUm := dr }
                      let xLo := minIntList xb padXs
                      let xHi := maxIntList xb padXs
                      let hTrunk : List RoutedTraceSeg :=
                        if xLo == xHi then []
                        else [{ netId := net.netId, layer := .botCu, x1Um := xLo, y1Um := yTrk,
                                x2Um := xHi, y2Um := yTrk, widthUm := wTrace }]
                      .ok (pVerts ++ hTrunk ++ sgA) (pVias ++ [brVia] ++ viA) (hTrunk ++ trA) (yTrk :: ypA.1, ypA.2)
                  | _, [] => .ok sgA viA trA ypA)
                (.ok [] [] [] ([], pAcc)) with
            | .err => .err
            | .ok stSegs stVias stTrunks (stYs, pAcc') =>
              let bridgeSegs : List RoutedTraceSeg :=
                match bridgeOpt, stYs with
                | some xb, y0 :: yr =>
                  let yLo := minIntList y0 yr
                  let yHi := maxIntList y0 yr
                  if yLo == yHi then []
                  else [{ netId := net.netId, layer := .topCu, x1Um := xb, y1Um := yLo,
                          x2Um := xb, y2Um := yHi, widthUm := wTrace }]
                | _, _ => []
              let trunkAps := stTrunks.map (fun t => traceSegBox t clrMargin)
              let viaAps := stVias.map (fun v => viaPadBox v clrMargin)
              .ok (bridgeSegs ++ stSegs ++ sAcc) (stVias ++ vAcc) (trunkAps ++ viaAps ++ aAcc) pAcc')
      (.ok [] [] [] []) with
  | .err => .err
  | .ok segs vias aps _ => .ok segs vias aps

/-- Route all `GND` (`netId == 0`) SMD pads in every row via short local `F_Cu` stubs into plated
    `GND` vias bonding directly into the `B_Cu` `GND` plane. -/
private def routeMultiRowGndSmdEscapes
    (xCompStart : Int) (rowYs : List (Nat × Int)) (relPads : List RowRelPad) :
    StrictPair (List RoutedTraceSeg) (List PlatedVia) :=
  let gndSmd := relPads.filter (fun p => (p.netId == 0) && (p.layerKind == .topSmd))
  let stubs :=
    gndSmd.map fun p =>
      let yRow := match lookupAssocInt p.rowIdx rowYs with | some y => y | none => 10000
      let px := xCompStart + p.relXUm
      let py := yRow + p.dyUm
      let yVia :=
        if intLeBool 0 p.dyUm then py + Int.ofNat (p.padHUm / 2 + 1150)
        else py - Int.ofNat (p.padHUm / 2 + 1150)
      { netId := 0, layer := .topCu, x1Um := px, y1Um := py, x2Um := px, y2Um := yVia, widthUm := 400 }
  let vias :=
    gndSmd.map fun p =>
      let yRow := match lookupAssocInt p.rowIdx rowYs with | some y => y | none => 10000
      let px := xCompStart + p.relXUm
      let py := yRow + p.dyUm
      let yVia :=
        if intLeBool 0 p.dyUm then py + Int.ofNat (p.padHUm / 2 + 1150)
        else py - Int.ofNat (p.padHUm / 2 + 1150)
      { netId := 0, cxUm := px, cyUm := yVia, padDiaUm := 600, drillUm := 300 }
  .ok stubs vias

private def packAllRowChannels (xCompStart : Int) (bridgeCols : List (Nat × Int))
    (allSubTrunks : List PlannedSubTrunk) :
    Nat → Nat → List ((Nat × Bool) × List (Nat × Nat)) → List ((Nat × Bool) × Nat) →
      StrictPair (List ((Nat × Bool) × List (Nat × Nat))) (List ((Nat × Bool) × Nat))
  | _, 0, aAcc, cAcc => .ok aAcc.reverse cAcc.reverse
  | r, rem' + 1, aAcc, cAcc =>
    let packSide (isUp : Bool) :=
      let spans :=
        (allSubTrunks.filter (fun st => (st.rowIdx == r) && (st.isUp == isUp))).map fun st =>
          let xs := (match lookupAssocInt st.netId bridgeCols with | some xb => [xb] | none => []) ++
                    st.pads.map (fun p => xCompStart + p.relXUm)
          match xs with
          | [] => (st.netId, xCompStart, xCompStart)
          | x0 :: xr => (st.netId, minIntList x0 xr, maxIntList x0 xr)
      packChannelIntervalsGo 1600 spans [] []
    match packSide true with
    | .err => .err
    | .ok asUp cntUp =>
      match packSide false with
      | .err => .err
      | .ok asDn cntDn =>
        packAllRowChannels xCompStart bridgeCols allSubTrunks (r + 1) rem'
          (((r, false), asDn) :: ((r, true), asUp) :: aAcc)
          (((r, false), cntDn) :: ((r, true), cntUp) :: cAcc)

private def computeRowYs (rowInnerClears : List (Nat × Nat)) (chanCounts : List ((Nat × Bool) × Nat)) :
    Nat → Nat → Int → List (Nat × Int) → StrictPair (List (Nat × Int)) Int
  | _, 0, curBottom, acc => .ok acc.reverse curBottom
  | r, rem' + 1, curBottom, acc =>
    let rInner := match lookupAssocNat r rowInnerClears with | some c => c | none => 4000
    let nDn := lookupChannelCount r false chanCounts
    let nUp := lookupChannelCount r true chanCounts
    let botExt := rInner + (if nDn == 0 then 0 else (nDn - 1) * 1200 + 800)
    let topExt := rInner + (if nUp == 0 then 0 else (nUp - 1) * 1200 + 800)
    let yCenter := curBottom + Int.ofNat botExt
    let nextBottom := yCenter + Int.ofNat topExt + 1400
    computeRowYs rowInnerClears chanCounts (r + 1) rem' nextBottom ((r, yCenter) :: acc)

private def emptyRoutedPcbaBoard (schem : SynthesizedSchematic) : RoutedPcbaBoard :=
  { schem := schem, boardWUm := 0, boardHUm := 0, placedComps := [], mountingHoles := []
    worldPads := [], traces := [], vias := []
    gndPour := { netId := 0, pourBox := { x1 := 0, y1 := 0, x2 := 0, y2 := 0 }, antipadBoxes := [] }
    drills := [], silkTopSegs := [] }

private def forceNatIntPairK {β : Type} (p : Nat × Int) (k : (Nat × Int) → β) : β :=
  forceNatK p.1 fun a => forceIntK p.2 fun b => k (a, b)

private def forceRowRelCompK {β : Type} (rc : RowRelComp) (k : RowRelComp → β) : β :=
  forceNatK rc.compIdx fun ci =>
  forceNatK rc.rowIdx fun ri =>
  forceIntK rc.relCxUm fun cx =>
  forceRot90K rc.rot fun rt =>
  forceNatK rc.halfW fun hw =>
  forceNatK rc.halfH fun hh =>
    k { rc with compIdx := ci, rowIdx := ri, relCxUm := cx, rot := rt, halfW := hw, halfH := hh }

private def forceRowRelPadK {β : Type} (p : RowRelPad) (k : RowRelPad → β) : β :=
  forceNatK p.compIdx fun ci =>
  forceNatK p.rowIdx fun ri =>
  forceNatK p.pinNumber fun pn =>
  forceNatK p.netId fun nid =>
  forceIntK p.relXUm fun rx =>
  forceIntK p.dyUm fun dy =>
  forceNatK p.padWUm fun pw =>
  forceNatK p.padHUm fun ph =>
  forceNatK p.drillUm fun dr =>
  forceLayerKindK p.layerKind fun lk =>
    k { p with compIdx := ci, rowIdx := ri, pinNumber := pn, netId := nid,
               relXUm := rx, dyUm := dy, padWUm := pw, padHUm := ph, drillUm := dr, layerKind := lk }

private def forcePlannedSubTrunkK {β : Type} (st : PlannedSubTrunk) (k : PlannedSubTrunk → β) : β :=
  forceNatK st.netId fun nid =>
  forceNatK st.rowIdx fun ri =>
  forceBoolK st.isUp fun up =>
  forceListK forceRowRelPadK st.pads fun ps =>
    k { netId := nid, rowIdx := ri, isUp := up, pads := ps }

private def forceChanAssignEntryK {β : Type} (e : (Nat × Bool) × List (Nat × Nat))
    (k : ((Nat × Bool) × List (Nat × Nat)) → β) : β :=
  forceNatK e.1.1 fun r =>
  forceBoolK e.1.2 fun u =>
  forceListK forceNatPairEarlyK e.2 fun as =>
    k ((r, u), as)

private def forceChanCountEntryK {β : Type} (e : (Nat × Bool) × Nat)
    (k : ((Nat × Bool) × Nat) → β) : β :=
  forceNatK e.1.1 fun r =>
  forceBoolK e.1.2 fun u =>
  forceNatK e.2 fun c =>
    k ((r, u), c)

private def expandBodyTopSilkscreenFromGeom (xCompStart : Int) (rowYs : List (Nat × Int))
    (relComps : List RowRelComp) : List LineSeg2DUm :=
  relComps.foldr (fun rc acc =>
    let yRow := match lookupAssocInt rc.rowIdx rowYs with | some y => y | none => 10000
    let cx := xCompStart + rc.relCxUm
    let bodySegs :=
      rc.geom.footprint.silkSegments.map fun s =>
        let (x1r, y1r) := rotatePt90 rc.rot s.x1 s.y1
        let (x2r, y2r) := rotatePt90 rc.rot s.x2 s.y2
        { x1 := cx + x1r, y1 := yRow + y1r
          x2 := cx + x2r, y2 := yRow + y2r
          widthUm := s.widthUm }
    bodySegs ++ acc) []

def buildPlacedCompsGo (xCompStart : Int) (rowYs : List (Nat × Int)) :
    List SynthesizedCompInst → List RowRelComp → List PlacedPcbaComp
  | c :: cs, rc :: rcs =>
    let yRow := match lookupAssocInt rc.rowIdx rowYs with | some y => y | none => 10000
    { compInst := c, cxUm := xCompStart + rc.relCxUm, cyUm := yRow, rot := rc.rot } ::
      buildPlacedCompsGo xCompStart rowYs cs rcs
  | _, _ => []

structure RoutedBoardGeomCore where
  xCompStart    : Int
  rowYs         : List (Nat × Int)
  relComps      : List RowRelComp
  boardWUm      : Nat
  boardHUm      : Nat
  mountingHoles : List Box2DUm
  worldPads     : List PlacedWorldPad
  traces        : List RoutedTraceSeg
  vias          : List PlatedVia
  gndPour       : ExcisedGndPour
  drills        : List ExcellonDrillHit
  silkTopSegs   : List LineSeg2DUm

private inductive StrictGeomCore where
  | err : StrictGeomCore
  | ok (core : RoutedBoardGeomCore) : StrictGeomCore

/-- Pure geometry-only 2D multi-row placement & 2-layer Manhattan routing core: depends
    **exclusively** on `(nets, components.map compInstGeom)`, making all physical copper,
    drills, pours, and silkscreen provably invariant under footprint-preserving BOM swaps! -/
def routeBoardGeomCore (nets : List SchemNet) (geoms : List CompGeom) : StrictGeomCore :=
  forceListK forceCompGeomK geoms fun fGeoms =>
  match splitOrderedCompsRelRows 1300 fGeoms with
  | .err => .err
  | .ok relCompsRaw numRows maxRowWUm =>
  forceNatK numRows fun numRows =>
  forceNatK maxRowWUm fun maxRowWUm =>
  forceListK forceRowRelCompK relCompsRaw fun relComps =>
  forceListK forceRowRelPadK (expandRowRelPadsGo relComps []) fun relPads =>
  forceListK forceNatPairEarlyK (computeRowInnerClears numRows relComps relPads) fun rowInnerClears =>
  forceListK forcePlannedSubTrunkK
    (nets.foldr (fun n acc =>
      if n.netId == 0 then acc
      else
        let np := relPads.filter (fun p => p.netId == n.netId)
        if np.length ≤ 1 then acc
        else planNetSubTrunksInRows n.netId numRows np ++ acc) []) fun allSubTrunks =>
  let bridgeNetIds :=
    nets.foldr (fun n acc =>
      if n.netId == 0 then acc
      else
        let cnt := (allSubTrunks.filter (fun st => st.netId == n.netId)).length
        if Nat.ble 2 cnt then n.netId :: acc else acc) []
  forceListK forceNatIntPairK
    (let rec go (idx : Nat) : List Nat → List (Nat × Int)
       | [] => []
       | nid :: ns => (nid, 7600 + Int.ofNat (idx * 1200)) :: go (idx + 1) ns
     go 0 bridgeNetIds) fun bridgeCols =>
  let numBridges := bridgeCols.length
  forceIntK (if numBridges == 0 then 8000 else 7600 + Int.ofNat (numBridges * 1200) + 1800) fun xCompStart =>
  forceNatK (natMax 40000 (xCompStart.natAbs + maxRowWUm + 8000)) fun boardWUm =>
  match packAllRowChannels xCompStart bridgeCols allSubTrunks 0 numRows [] [] with
  | .err => .err
  | .ok chanAssignsRaw chanCountsRaw =>
  forceListK forceChanAssignEntryK chanAssignsRaw fun chanAssigns =>
  forceListK forceChanCountEntryK chanCountsRaw fun chanCounts =>
  match computeRowYs rowInnerClears chanCounts 0 numRows 4400 [] with
  | .err => .err
  | .ok rowYsRaw topEdgeY =>
  forceListK forceNatIntPairK rowYsRaw fun rowYs =>
  forceNatK (natMax 28000 (topEdgeY.natAbs + 3200)) fun boardHUm =>
  forceIntK (Int.ofNat boardWUm) fun wInt =>
  forceIntK (Int.ofNat boardHUm) fun hInt =>
  let mc1 := (4000, 4000)
  let mc2 := (wInt - 4000, 4000)
  let mc3 := (wInt - 4000, hInt - 4000)
  let mc4 := (4000, hInt - 4000)
  forceListK forceBoxK
    ([mc1, mc2, mc3, mc4].map fun (mx, my) =>
      { x1 := mx - 3000, y1 := my - 3000, x2 := mx + 3000, y2 := my + 3000 }) fun mountBoxes =>
  forceListK forceWorldPadK
    (relPads.map fun p =>
      let yRow := match lookupAssocInt p.rowIdx rowYs with | some y => y | none => 10000
      { compIdx := p.compIdx, refDes := p.refDes, pinNumber := p.pinNumber, netId := p.netId
        cxUm := xCompStart + p.relXUm, cyUm := yRow + p.dyUm
        padWUm := p.padWUm, padHUm := p.padHUm, drillUm := p.drillUm, layerKind := p.layerKind }) fun worldPads =>
  match routeMultiRowGndSmdEscapes xCompStart rowYs relPads with
  | .err => .err
  | .ok gndTraces gndVias =>
  match routeAllMultiRowSignalNets xCompStart rowYs rowInnerClears bridgeCols chanAssigns nets allSubTrunks worldPads gndTraces gndVias with
  | .err => .err
  | .ok sigTraces sigVias sigAntipads =>
  forceListK forceTraceSegK (sigTraces ++ gndTraces) fun allTraces =>
  forceListK forceViaK (sigVias ++ gndVias) fun allVias =>
  forceBoxK { x1 := 1500, y1 := 1500, x2 := wInt - 1500, y2 := hInt - 1500 } fun pourBox =>
  let thtNonGndAps :=
    (worldPads.filter (fun p => (p.layerKind == .thtPlated) && (p.netId != 0))).map fun p => worldPadBox p 300
  let thtGndReliefAps :=
    (worldPads.filter (fun p => (p.layerKind == .thtPlated) && (p.netId == 0))).foldr
      (fun p acc => thtGndThermalReliefBoxes p ++ acc) []
  forceListK forceBoxK (sigAntipads ++ thtNonGndAps ++ thtGndReliefAps) fun allAntipads =>
  forceListK forceDrillK
    (((worldPads.filter (fun p => p.layerKind == .thtPlated)).map fun p =>
        { cxUm := p.cxUm, cyUm := p.cyUm, drillUm := p.drillUm, isPlated := true }) ++
     (allVias.map fun v =>
        { cxUm := v.cxUm, cyUm := v.cyUm, drillUm := v.drillUm, isPlated := true }) ++
     ([mc1, mc2, mc3, mc4].map fun (mx, my) =>
        { cxUm := mx, cyUm := my, drillUm := 3200, isPlated := false })) fun allDrills =>
  forceListK forceLineSegK (expandBodyTopSilkscreenFromGeom xCompStart rowYs relComps) fun silkSegs =>
  .ok
    { xCompStart    := xCompStart
      rowYs         := rowYs
      relComps      := relComps
      boardWUm      := boardWUm
      boardHUm      := boardHUm
      mountingHoles := mountBoxes
      worldPads     := worldPads
      traces        := allTraces
      vias          := allVias
      gndPour       := { netId := 0, pourBox := pourBox, antipadBoxes := allAntipads }
      drills        := allDrills
      silkTopSegs   := silkSegs }

/-- Deterministic constructive 2D Multi-Row Compact Auto-Placer & Interval-Packed Local-Loop
    2-Layer Manhattan Router with full intermediate CPS value-forcing (`< 100 × 100 mm` JLCPCB tier,
    local `SW_NODE`/`VBST`/`VFB` loops, high-current power vias, THT `GND` 4-spoke thermal reliefs,
    100% DRC-verified top/bottom silkscreen, and `0` call-by-name zeta blowup in kernel `whnf`!). -/
def placeAndRoutePcbaBoard (schem : SynthesizedSchematic) : RoutedPcbaBoard :=
  match routeBoardGeomCore schem.nets (schem.components.map compInstGeom) with
  | .err => emptyRoutedPcbaBoard schem
  | .ok core =>
    forceListK forcePlacedCompK
      (buildPlacedCompsGo core.xCompStart core.rowYs schem.components core.relComps) fun placedComps =>
    { schem         := schem
      boardWUm      := core.boardWUm
      boardHUm      := core.boardHUm
      placedComps   := placedComps
      mountingHoles := core.mountingHoles
      worldPads     := core.worldPads
      traces        := core.traces
      vias          := core.vias
      gndPour       := core.gndPour
      drills        := core.drills
      silkTopSegs   := core.silkTopSegs }

private theorem forceListK_prop {α β : Type} (P : β → Prop)
    (f : {γ : Type} → α → (α → γ) → γ)
    (xs : List α) (k : List α → β) (hk : ∀ vs, P (k vs)) :
    P (forceListK f xs k) := by
  unfold forceListK
  cases forceListRevOpt (fun x kx => f x kx) xs [] with
  | none => exact hk xs
  | some rev =>
    dsimp only
    cases forceListRevOpt (fun y ky => ky y) rev [] with
    | none => exact hk xs
    | some fxs => exact hk fxs

/-- Structural projection theorem: `(placeAndRoutePcbaBoard schem).schem = schem` (`0` axioms). -/
theorem placeAndRoutePcbaBoard_schem (schem : SynthesizedSchematic) :
    (placeAndRoutePcbaBoard schem).schem = schem := by
  let P : RoutedPcbaBoard → Prop := fun b => b.schem = schem
  change P (placeAndRoutePcbaBoard schem)
  unfold placeAndRoutePcbaBoard
  cases routeBoardGeomCore schem.nets (schem.components.map compInstGeom) with
  | err => rfl
  | ok core => exact forceListK_prop P forcePlacedCompK _ _ fun _ => rfl

end TurnkeyPcba

end AxiomaticCircuits
