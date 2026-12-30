import FieldLean.Hardware.TurnkeyPcbaLayoutLvs

set_option autoImplicit false

/-!
# Quotient-Pool Tag-Blind 3D Copper LVS Symmetry, Boundary Isolation & Single-Pass Verification

Zero-axiom constructive symmetry, empty-frontier boundary isolation, and connected-component
quotient invariance for single-pass progressive tag-blind 3D copper Layout-Versus-Schematic (LVS).
-/

namespace AxiomaticCircuits

namespace TurnkeyPcba

/-! ### Quotient-Pool Tag-Blind 3D Copper LVS Symmetry, Boundary Isolation & Single-Pass Equivalence -/

/-- Exact geometric symmetry of `boxDisjointBool` across axis-aligned micrometer rectangles (`0` axioms). -/
theorem boxDisjointBool_symm (b1 b2 : Box2DUm) :
    boxDisjointBool b1 b2 = boxDisjointBool b2 b1 := by
  unfold boxDisjointBool
  cases intLtBool b1.x2 b2.x1 <;>
    cases intLtBool b2.x2 b1.x1 <;>
    cases intLtBool b1.y2 b2.y1 <;>
    cases intLtBool b2.y2 b1.y1 <;>
    rfl

/-- Exact geometric symmetry of canonical tag-blind 3D copper contact `blindCuTouchesBool` (`0` axioms). -/
theorem blindCuTouchesBool_symm (p1 p2 : BlindCuPrim) :
    blindCuTouchesBool p1 p2 = blindCuTouchesBool p2 p1 := by
  cases p1 with
  | topCuRect b1 =>
    cases p2 with
    | topCuRect b2 => dsimp only [blindCuTouchesBool]; rw [boxDisjointBool_symm b1 b2]
    | botCuRect _ => rfl
    | platedBarrel tb2 _ => dsimp only [blindCuTouchesBool]; rw [boxDisjointBool_symm b1 tb2]
    | excisedBotPlane _ _ => rfl
  | botCuRect b1 =>
    cases p2 with
    | topCuRect _ => rfl
    | botCuRect b2 => dsimp only [blindCuTouchesBool]; rw [boxDisjointBool_symm b1 b2]
    | platedBarrel _ bb2 => dsimp only [blindCuTouchesBool]; rw [boxDisjointBool_symm b1 bb2]
    | excisedBotPlane _ _ => rfl
  | platedBarrel tb1 bb1 =>
    cases p2 with
    | topCuRect b2 => dsimp only [blindCuTouchesBool]; rw [boxDisjointBool_symm tb1 b2]
    | botCuRect b2 => dsimp only [blindCuTouchesBool]; rw [boxDisjointBool_symm bb1 b2]
    | platedBarrel tb2 bb2 =>
      dsimp only [blindCuTouchesBool]
      rw [boxDisjointBool_symm tb1 tb2, boxDisjointBool_symm bb1 bb2]
    | excisedBotPlane _ _ => rfl
  | excisedBotPlane pb1 _ =>
    cases p2 with
    | topCuRect _ => rfl
    | botCuRect _ => rfl
    | platedBarrel _ _ => rfl
    | excisedBotPlane pb2 _ => dsimp only [blindCuTouchesBool]; rw [boxDisjointBool_symm pb1 pb2]

/-- **Theorem TKP-LVS1 (`fastBlindCuTouchesBool_symm`)**:
    Exact symmetry of the X-sorted-antipad 3D copper adjacency predicate `fastBlindCuTouchesBool`
    across all 16 pairs of `BlindCuPrim` geometric primitives (`0` axioms). -/
theorem fastBlindCuTouchesBool_symm (p1 p2 : BlindCuPrim) :
    fastBlindCuTouchesBool p1 p2 = fastBlindCuTouchesBool p2 p1 := by
  cases p1 with
  | topCuRect b1 =>
    cases p2 with
    | topCuRect b2 => dsimp only [fastBlindCuTouchesBool]; rw [boxDisjointBool_symm b1 b2]
    | botCuRect _ => rfl
    | platedBarrel tb2 _ => dsimp only [fastBlindCuTouchesBool]; rw [boxDisjointBool_symm b1 tb2]
    | excisedBotPlane _ _ => rfl
  | botCuRect b1 =>
    cases p2 with
    | topCuRect _ => rfl
    | botCuRect b2 => dsimp only [fastBlindCuTouchesBool]; rw [boxDisjointBool_symm b1 b2]
    | platedBarrel _ bb2 => dsimp only [fastBlindCuTouchesBool]; rw [boxDisjointBool_symm b1 bb2]
    | excisedBotPlane _ _ => rfl
  | platedBarrel tb1 bb1 =>
    cases p2 with
    | topCuRect b2 => dsimp only [fastBlindCuTouchesBool]; rw [boxDisjointBool_symm tb1 b2]
    | botCuRect b2 => dsimp only [fastBlindCuTouchesBool]; rw [boxDisjointBool_symm bb1 b2]
    | platedBarrel tb2 bb2 =>
      dsimp only [fastBlindCuTouchesBool]
      rw [boxDisjointBool_symm tb1 tb2, boxDisjointBool_symm bb1 bb2]
    | excisedBotPlane _ _ => rfl
  | excisedBotPlane pb1 _ =>
    cases p2 with
    | topCuRect _ => rfl
    | botCuRect _ => rfl
    | platedBarrel _ _ => rfl
    | excisedBotPlane pb2 _ => dsimp only [fastBlindCuTouchesBool]; rw [boxDisjointBool_symm pb1 pb2]

/-- Layer- and 2D-bounding-box-pruned 3D copper adjacency predicate on `IndexedBlindPrim`,
    coinciding identically with the inner frontier-touch test of `partitionFastFrontierGo`. -/
def indexedPrimTouchesBool (fp item : IndexedBlindPrim) : Bool :=
  ((fp.hasTop && item.hasTop) || (fp.hasBot && item.hasBot)) &&
  intLeBool fp.minX item.maxX && intLeBool item.minX fp.maxX &&
  intLeBool fp.minY item.maxY && intLeBool item.minY fp.maxY &&
  fastBlindCuTouchesBool fp.prim item.prim

/-- Exact symmetry of layer- and 2D-envelope-pruned adjacency `indexedPrimTouchesBool` (`0` axioms). -/
theorem indexedPrimTouchesBool_symm (ip1 ip2 : IndexedBlindPrim) :
    indexedPrimTouchesBool ip1 ip2 = indexedPrimTouchesBool ip2 ip1 := by
  have swapEnvConj : ∀ (l1 l2 a b c d t : Bool),
      l1 = l2 →
      (((((l1 && a) && b) && c) && d) && t) = (((((l2 && b) && a) && d) && c) && t) := by
    intro l1 l2 a b c d t hL
    rw [hL]
    cases l2 with
    | false => rfl
    | true => cases a <;> cases b <;> cases c <;> cases d <;> cases t <;> rfl
  have hLayer :
      ((ip1.hasTop && ip2.hasTop) || (ip1.hasBot && ip2.hasBot)) =
      ((ip2.hasTop && ip1.hasTop) || (ip2.hasBot && ip1.hasBot)) := by
    cases ip1.hasTop <;> cases ip2.hasTop <;> cases ip1.hasBot <;> cases ip2.hasBot <;> rfl
  unfold indexedPrimTouchesBool
  rw [fastBlindCuTouchesBool_symm ip1.prim ip2.prim]
  exact swapEnvConj
    ((ip1.hasTop && ip2.hasTop) || (ip1.hasBot && ip2.hasBot))
    ((ip2.hasTop && ip1.hasTop) || (ip2.hasBot && ip1.hasBot))
    (intLeBool ip1.minX ip2.maxX) (intLeBool ip2.minX ip1.maxX)
    (intLeBool ip1.minY ip2.maxY) (intLeBool ip2.minY ip1.maxY)
    (fastBlindCuTouchesBool ip2.prim ip1.prim) hLayer

/-- Coordinate inclusion of a 2D copper box `bx` within the precomputed AABB envelope of `ip`. -/
def BoxEnclosedInEnvelope (bx : Box2DUm) (ip : IndexedBlindPrim) : Prop :=
  intLeBool ip.minX bx.x1 = true ∧ intLeBool bx.x2 ip.maxX = true ∧
  intLeBool ip.minY bx.y1 = true ∧ intLeBool bx.y2 ip.maxY = true

/-- Structural envelope invariant of `mkIndexedBlindPrim`: active copper layer flags (`hasTop`,
    `hasBot`) and bounding box `[minX, maxX] × [minY, maxY]` enclose every feature of `ip.prim`. -/
def ValidIndexedEnvelope (ip : IndexedBlindPrim) : Prop :=
  match ip.prim with
  | .topCuRect bx         => ip.hasTop = true ∧ BoxEnclosedInEnvelope bx ip
  | .botCuRect bx         => ip.hasBot = true ∧ BoxEnclosedInEnvelope bx ip
  | .platedBarrel tb bb   => ip.hasTop = true ∧ ip.hasBot = true ∧
                             BoxEnclosedInEnvelope tb ip ∧ BoxEnclosedInEnvelope bb ip
  | .excisedBotPlane pb _ => ip.hasBot = true ∧ BoxEnclosedInEnvelope pb ip

theorem indexedBlindPrim_envelope_and_coord_laws :
    (∀ (idx : Nat) (p : BlindCuPrim), ValidIndexedEnvelope (mkIndexedBlindPrim idx p)) ∧
    (∀ (ip1 ip2 : IndexedBlindPrim),
      ValidIndexedEnvelope ip1 → ValidIndexedEnvelope ip2 →
      indexedPrimTouchesBool ip1 ip2 = fastBlindCuTouchesBool ip1.prim ip2.prim) ∧
    (∀ (a : Int), intLeBool a a = true) ∧
    (∀ (a b : Int), intLeBool a b = false → intLeBool b a = true) ∧
    (∀ (a b c : Int), intLeBool a b = true → intLeBool b c = true → intLeBool a c = true) := by
  have natBleRefl : ∀ (x : Nat), Nat.ble x x = true := by
    intro x; induction x with | zero => rfl | succ _ ih => exact ih
  have natBleTotal : ∀ (x y : Nat), Nat.ble x y = false → Nat.ble y x = true := by
    intro x; induction x with
    | zero => intro y h; cases y <;> exact nomatch h
    | succ _ ih => intro y h; cases y with | zero => rfl | succ y0 => exact ih y0 h
  have natBleTrans : ∀ (x y z : Nat),
      Nat.ble x y = true → Nat.ble y z = true → Nat.ble x z = true := by
    intro x; induction x with
    | zero => intro _ z _ _; cases z <;> rfl
    | succ _ ih =>
      intro y z hxy hyz; cases y with
      | zero => exact nomatch hxy
      | succ y0 => cases z with | zero => exact nomatch hyz | succ z0 => exact ih y0 z0 hxy hyz
  have natBleOfSuccBleFalse : ∀ (x y : Nat),
      Nat.ble (x + 1) y = false → Nat.ble y x = true := by
    intro x; induction x with
    | zero => intro y h; cases y with | zero => rfl | succ y0 => cases y0 <;> exact nomatch h
    | succ _ ih => intro y h; cases y with | zero => rfl | succ y0 => exact ih y0 h
  have intLeRefl : ∀ (a : Int), intLeBool a a = true := by
    intro a
    cases a with
    | ofNat m => exact natBleRefl m
    | negSucc m => exact natBleRefl m
  have intLeTotal : ∀ (a b : Int), intLeBool a b = false → intLeBool b a = true := by
    intro a b h
    cases a with
    | ofNat m =>
      cases b with
      | ofNat n => exact natBleTotal m n h
      | negSucc _ => rfl
    | negSucc m =>
      cases b with
      | ofNat _ => exact nomatch h
      | negSucc n => exact natBleTotal n m h
  have intLeTrans : ∀ (a b c : Int),
      intLeBool a b = true → intLeBool b c = true → intLeBool a c = true := by
    intro a b c h1 h2
    cases a with
    | ofNat m =>
      cases b with
      | ofNat n =>
        cases c with
        | ofNat k => exact natBleTrans m n k h1 h2
        | negSucc _ => exact nomatch h2
      | negSucc _ => exact nomatch h1
    | negSucc m =>
      cases b with
      | ofNat _ =>
        cases c with
        | ofNat _ => rfl
        | negSucc _ => exact nomatch h2
      | negSucc n =>
        cases c with
        | ofNat _ => rfl
        | negSucc k => exact natBleTrans k n m h2 h1
  have intLeOfLtFalse : ∀ (a b : Int), intLtBool a b = false → intLeBool b a = true := by
    intro a b h
    cases a with
    | ofNat m =>
      cases b with
      | ofNat n => exact natBleOfSuccBleFalse m n h
      | negSucc _ => rfl
    | negSucc m =>
      cases b with
      | ofNat _ => exact nomatch h
      | negSucc n => exact natBleOfSuccBleFalse n m h
  have minLeLeft : ∀ (a b : Int), intLeBool (if intLeBool a b then a else b) a = true := by
    intro a b
    cases h : intLeBool a b with
    | true => exact intLeRefl a
    | false => exact intLeTotal a b h
  have minLeRight : ∀ (a b : Int), intLeBool (if intLeBool a b then a else b) b = true := by
    intro a b
    cases h : intLeBool a b with
    | true => exact h
    | false => exact intLeRefl b
  have maxGeLeft : ∀ (a b : Int), intLeBool a (if intLeBool a b then b else a) = true := by
    intro a b
    cases h : intLeBool a b with
    | true => exact h
    | false => exact intLeRefl a
  have maxGeRight : ∀ (a b : Int), intLeBool b (if intLeBool a b then b else a) = true := by
    intro a b
    cases h : intLeBool a b with
    | true => exact intLeRefl b
    | false => exact intLeTotal a b h
  have hMkValid : ∀ (idx : Nat) (p : BlindCuPrim), ValidIndexedEnvelope (mkIndexedBlindPrim idx p) := by
    intro idx p
    cases p with
    | topCuRect bx =>
      exact ⟨rfl, intLeRefl bx.x1, intLeRefl bx.x2, intLeRefl bx.y1, intLeRefl bx.y2⟩
    | botCuRect bx =>
      exact ⟨rfl, intLeRefl bx.x1, intLeRefl bx.x2, intLeRefl bx.y1, intLeRefl bx.y2⟩
    | platedBarrel tb bb =>
      exact ⟨rfl, rfl,
        ⟨minLeLeft tb.x1 bb.x1, maxGeLeft tb.x2 bb.x2, minLeLeft tb.y1 bb.y1, maxGeLeft tb.y2 bb.y2⟩,
        ⟨minLeRight tb.x1 bb.x1, maxGeRight tb.x2 bb.x2, minLeRight tb.y1 bb.y1, maxGeRight tb.y2 bb.y2⟩⟩
    | excisedBotPlane pb _ =>
      exact ⟨rfl, intLeRefl pb.x1, intLeRefl pb.x2, intLeRefl pb.y1, intLeRefl pb.y2⟩
  have envOfBoxOverlap : ∀ (b1 b2 : Box2DUm) (ip1 ip2 : IndexedBlindPrim),
      (!boxDisjointBool b1 b2) = true →
      BoxEnclosedInEnvelope b1 ip1 →
      BoxEnclosedInEnvelope b2 ip2 →
      intLeBool ip1.minX ip2.maxX = true ∧
      intLeBool ip2.minX ip1.maxX = true ∧
      intLeBool ip1.minY ip2.maxY = true ∧
      intLeBool ip2.minY ip1.maxY = true := by
    intro b1 b2 ip1 ip2 hNotDisj hb1 hb2
    cases hd : boxDisjointBool b1 b2 with
    | true => rw [hd] at hNotDisj; exact nomatch hNotDisj
    | false =>
      unfold boxDisjointBool at hd
      cases hx1 : intLtBool b1.x2 b2.x1 with
      | true => rw [hx1] at hd; exact nomatch hd
      | false =>
        cases hx2 : intLtBool b2.x2 b1.x1 with
        | true => rw [hx1, hx2] at hd; exact nomatch hd
        | false =>
          cases hy1 : intLtBool b1.y2 b2.y1 with
          | true => rw [hx1, hx2, hy1] at hd; exact nomatch hd
          | false =>
            cases hy2 : intLtBool b2.y2 b1.y1 with
            | true => rw [hx1, hx2, hy1, hy2] at hd; exact nomatch hd
            | false =>
              exact ⟨
                intLeTrans ip1.minX b1.x1 ip2.maxX hb1.1
                  (intLeTrans b1.x1 b2.x2 ip2.maxX (intLeOfLtFalse b2.x2 b1.x1 hx2) hb2.2.1),
                intLeTrans ip2.minX b2.x1 ip1.maxX hb2.1
                  (intLeTrans b2.x1 b1.x2 ip1.maxX (intLeOfLtFalse b1.x2 b2.x1 hx1) hb1.2.1),
                intLeTrans ip1.minY b1.y1 ip2.maxY hb1.2.2.1
                  (intLeTrans b1.y1 b2.y2 ip2.maxY (intLeOfLtFalse b2.y2 b1.y1 hy2) hb2.2.2.2),
                intLeTrans ip2.minY b2.y1 ip1.maxY hb2.2.2.1
                  (intLeTrans b2.y1 b1.y2 ip1.maxY (intLeOfLtFalse b1.y2 b2.y1 hy1) hb1.2.2.2)⟩
  have finishEnvTrue : ∀ (ip1 ip2 : IndexedBlindPrim),
      ((ip1.hasTop && ip2.hasTop) || (ip1.hasBot && ip2.hasBot)) = true →
      (intLeBool ip1.minX ip2.maxX = true ∧
       intLeBool ip2.minX ip1.maxX = true ∧
       intLeBool ip1.minY ip2.maxY = true ∧
       intLeBool ip2.minY ip1.maxY = true) →
      (((((((ip1.hasTop && ip2.hasTop) || (ip1.hasBot && ip2.hasBot)) &&
        intLeBool ip1.minX ip2.maxX) && intLeBool ip2.minX ip1.maxX) &&
        intLeBool ip1.minY ip2.maxY) && intLeBool ip2.minY ip1.maxY) && true) = true := by
    intro ip1 ip2 hL ⟨e1, e2, e3, e4⟩
    rw [hL, e1, e2, e3, e4]
    rfl
  have topLay : ∀ (ip1 ip2 : IndexedBlindPrim),
      ip1.hasTop = true → ip2.hasTop = true →
      ((ip1.hasTop && ip2.hasTop) || (ip1.hasBot && ip2.hasBot)) = true := by
    intro ip1 ip2 ht1 ht2
    rw [ht1, ht2]
    rfl
  have botLay : ∀ (ip1 ip2 : IndexedBlindPrim),
      ip1.hasBot = true → ip2.hasBot = true →
      ((ip1.hasTop && ip2.hasTop) || (ip1.hasBot && ip2.hasBot)) = true := by
    intro ip1 ip2 hb1 hb2
    rw [hb1, hb2]
    cases (ip1.hasTop && ip2.hasTop) <;> rfl
  have hTouchEq : ∀ (ip1 ip2 : IndexedBlindPrim),
      ValidIndexedEnvelope ip1 → ValidIndexedEnvelope ip2 →
      indexedPrimTouchesBool ip1 ip2 = fastBlindCuTouchesBool ip1.prim ip2.prim := by
    intro ip1 ip2 hv1 hv2
    cases hFast : fastBlindCuTouchesBool ip1.prim ip2.prim with
    | false =>
      unfold indexedPrimTouchesBool
      rw [hFast]
      cases ((((((ip1.hasTop && ip2.hasTop) || (ip1.hasBot && ip2.hasBot)) &&
        intLeBool ip1.minX ip2.maxX) && intLeBool ip2.minX ip1.maxX) &&
        intLeBool ip1.minY ip2.maxY) && intLeBool ip2.minY ip1.maxY) <;> rfl
    | true =>
      unfold indexedPrimTouchesBool
      rw [hFast]
      cases ip1 with
      | mk _ _ _ _ _ _ _ prim1 =>
        cases ip2 with
        | mk _ _ _ _ _ _ _ prim2 =>
          dsimp only [fastBlindCuTouchesBool, fastPourTouchesBotFeatureBool] at hFast
          cases prim1 with
          | topCuRect b1 =>
            cases prim2 with
            | topCuRect b2 =>
              exact finishEnvTrue _ _ (topLay _ _ hv1.1 hv2.1) (envOfBoxOverlap b1 b2 _ _ hFast hv1.2 hv2.2)
            | botCuRect _ => exact nomatch hFast
            | platedBarrel tb2 _ =>
              exact finishEnvTrue _ _ (topLay _ _ hv1.1 hv2.1) (envOfBoxOverlap b1 tb2 _ _ hFast hv1.2 hv2.2.2.1)
            | excisedBotPlane _ _ => exact nomatch hFast
          | botCuRect b1 =>
            cases prim2 with
            | topCuRect _ => exact nomatch hFast
            | botCuRect b2 =>
              exact finishEnvTrue _ _ (botLay _ _ hv1.1 hv2.1) (envOfBoxOverlap b1 b2 _ _ hFast hv1.2 hv2.2)
            | platedBarrel _ bb2 =>
              exact finishEnvTrue _ _ (botLay _ _ hv1.1 hv2.2.1) (envOfBoxOverlap b1 bb2 _ _ hFast hv1.2 hv2.2.2.2)
            | excisedBotPlane pb2 _ =>
              have hOv : (!boxDisjointBool pb2 b1) = true :=
                (_root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hFast).1
              rw [boxDisjointBool_symm pb2 b1] at hOv
              exact finishEnvTrue _ _ (botLay _ _ hv1.1 hv2.1) (envOfBoxOverlap b1 pb2 _ _ hOv hv1.2 hv2.2)
          | platedBarrel tb1 bb1 =>
            cases prim2 with
            | topCuRect b2 =>
              exact finishEnvTrue _ _ (topLay _ _ hv1.1 hv2.1) (envOfBoxOverlap tb1 b2 _ _ hFast hv1.2.2.1 hv2.2)
            | botCuRect b2 =>
              exact finishEnvTrue _ _ (botLay _ _ hv1.2.1 hv2.1) (envOfBoxOverlap bb1 b2 _ _ hFast hv1.2.2.2 hv2.2)
            | platedBarrel tb2 bb2 =>
              change ((!boxDisjointBool tb1 tb2) || (!boxDisjointBool bb1 bb2)) = true at hFast
              cases hTopOv : (!boxDisjointBool tb1 tb2) with
              | true =>
                exact finishEnvTrue _ _ (topLay _ _ hv1.1 hv2.1)
                  (envOfBoxOverlap tb1 tb2 _ _ hTopOv hv1.2.2.1 hv2.2.2.1)
              | false =>
                rw [hTopOv] at hFast
                exact finishEnvTrue _ _ (botLay _ _ hv1.2.1 hv2.2.1)
                  (envOfBoxOverlap bb1 bb2 _ _ hFast hv1.2.2.2 hv2.2.2.2)
            | excisedBotPlane pb2 _ =>
              have hOv : (!boxDisjointBool pb2 bb1) = true :=
                (_root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hFast).1
              rw [boxDisjointBool_symm pb2 bb1] at hOv
              exact finishEnvTrue _ _ (botLay _ _ hv1.2.1 hv2.1) (envOfBoxOverlap bb1 pb2 _ _ hOv hv1.2.2.2 hv2.2)
          | excisedBotPlane pb1 _ =>
            cases prim2 with
            | topCuRect _ => exact nomatch hFast
            | botCuRect b2 =>
              have hOv : (!boxDisjointBool pb1 b2) = true :=
                (_root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hFast).1
              exact finishEnvTrue _ _ (botLay _ _ hv1.1 hv2.1) (envOfBoxOverlap pb1 b2 _ _ hOv hv1.2 hv2.2)
            | platedBarrel _ bb2 =>
              have hOv : (!boxDisjointBool pb1 bb2) = true :=
                (_root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hFast).1
              exact finishEnvTrue _ _ (botLay _ _ hv1.1 hv2.2.1) (envOfBoxOverlap pb1 bb2 _ _ hOv hv1.2 hv2.2.2.2)
            | excisedBotPlane pb2 _ =>
              exact finishEnvTrue _ _ (botLay _ _ hv1.1 hv2.1) (envOfBoxOverlap pb1 pb2 _ _ hFast hv1.2 hv2.2)
  exact ⟨hMkValid, hTouchEq, intLeRefl, intLeTotal, intLeTrans⟩

def FrontierEnvCovers (fx1 fx2 fy1 fy2 : Int) (fTop fBot : Bool)
    (fp : IndexedBlindPrim) : Prop :=
  intLeBool fx1 fp.minX = true ∧
  intLeBool fp.maxX fx2 = true ∧
  intLeBool fy1 fp.minY = true ∧
  intLeBool fp.maxY fy2 = true ∧
  (fp.hasTop = true → fTop = true) ∧
  (fp.hasBot = true → fBot = true)

theorem frontierEnvelopeK_exists_cover {β : Type} :
    ∀ (acc : List IndexedBlindPrim)
      (minX maxX minY maxY : Int) (hasTop hasBot : Bool)
      (rest : List IndexedBlindPrim)
      (k : Int → Int → Int → Int → Bool → Bool → β),
      (∀ fp, fp ∈ acc → FrontierEnvCovers minX maxX minY maxY hasTop hasBot fp) →
      ∃ fx1 fx2 fy1 fy2 fTop fBot,
        (∀ fp, (fp ∈ acc ∨ fp ∈ rest) → FrontierEnvCovers fx1 fx2 fy1 fy2 fTop fBot fp) ∧
        frontierEnvelopeK minX maxX minY maxY hasTop hasBot rest k =
          k fx1 fx2 fy1 fy2 fTop fBot
  | acc, minX, maxX, minY, maxY, hasTop, hasBot, [], k, hAcc => by
    have forceBoolKEq : ∀ {γ : Type} (b : Bool) (f : Bool → γ), forceBoolK b f = f b :=
      fun b _ => by cases b <;> rfl
    have forceIntKEq : ∀ {γ : Type} (z : Int) (f : Int → γ), forceIntK z f = f z :=
      fun z _ => by cases z with | ofNat m => cases m <;> rfl | negSucc m => cases m <;> rfl
    refine ⟨minX, maxX, minY, maxY, hasTop, hasBot, ?_, ?_⟩
    · intro fp hOr
      cases hOr with
      | inl hInAcc => exact hAcc fp hInAcc
      | inr hInNil => exact nomatch hInNil
    · dsimp only [frontierEnvelopeK]
      rw [forceIntKEq, forceIntKEq, forceIntKEq, forceIntKEq, forceBoolKEq, forceBoolKEq]
  | acc, minX, maxX, minY, maxY, hasTop, hasBot, fp :: rest, k, hAcc => by
    have intLeRefl := indexedBlindPrim_envelope_and_coord_laws.2.2.1
    have intLeTotal := indexedBlindPrim_envelope_and_coord_laws.2.2.2.1
    have intLeTrans := indexedBlindPrim_envelope_and_coord_laws.2.2.2.2
    let nx1 := if intLeBool fp.minX minX then fp.minX else minX
    let nx2 := if intLeBool maxX fp.maxX then fp.maxX else maxX
    let ny1 := if intLeBool fp.minY minY then fp.minY else minY
    let ny2 := if intLeBool maxY fp.maxY then fp.maxY else maxY
    have hNx1Fp : intLeBool nx1 fp.minX = true := by
      change intLeBool (if intLeBool fp.minX minX then fp.minX else minX) fp.minX = true
      cases h : intLeBool fp.minX minX with
      | true => exact intLeRefl fp.minX
      | false => exact intLeTotal fp.minX minX h
    have hNx1Min : intLeBool nx1 minX = true := by
      change intLeBool (if intLeBool fp.minX minX then fp.minX else minX) minX = true
      cases h : intLeBool fp.minX minX with
      | true => exact h
      | false => exact intLeRefl minX
    have hNx2Fp : intLeBool fp.maxX nx2 = true := by
      change intLeBool fp.maxX (if intLeBool maxX fp.maxX then fp.maxX else maxX) = true
      cases h : intLeBool maxX fp.maxX with
      | true => exact intLeRefl fp.maxX
      | false => exact intLeTotal maxX fp.maxX h
    have hNx2Max : intLeBool maxX nx2 = true := by
      change intLeBool maxX (if intLeBool maxX fp.maxX then fp.maxX else maxX) = true
      cases h : intLeBool maxX fp.maxX with
      | true => exact h
      | false => exact intLeRefl maxX
    have hNy1Fp : intLeBool ny1 fp.minY = true := by
      change intLeBool (if intLeBool fp.minY minY then fp.minY else minY) fp.minY = true
      cases h : intLeBool fp.minY minY with
      | true => exact intLeRefl fp.minY
      | false => exact intLeTotal fp.minY minY h
    have hNy1Min : intLeBool ny1 minY = true := by
      change intLeBool (if intLeBool fp.minY minY then fp.minY else minY) minY = true
      cases h : intLeBool fp.minY minY with
      | true => exact h
      | false => exact intLeRefl minY
    have hNy2Fp : intLeBool fp.maxY ny2 = true := by
      change intLeBool fp.maxY (if intLeBool maxY fp.maxY then fp.maxY else maxY) = true
      cases h : intLeBool maxY fp.maxY with
      | true => exact intLeRefl fp.maxY
      | false => exact intLeTotal maxY fp.maxY h
    have hNy2Max : intLeBool maxY ny2 = true := by
      change intLeBool maxY (if intLeBool maxY fp.maxY then fp.maxY else maxY) = true
      cases h : intLeBool maxY fp.maxY with
      | true => exact h
      | false => exact intLeRefl maxY
    have hAccNext : ∀ q, q ∈ fp :: acc →
        FrontierEnvCovers nx1 nx2 ny1 ny2 (hasTop || fp.hasTop) (hasBot || fp.hasBot) q := by
      intro q hq
      cases hq with
      | head _ =>
        refine ⟨hNx1Fp, hNx2Fp, hNy1Fp, hNy2Fp, ?_, ?_⟩
        · intro ht; rw [ht]; cases hasTop <;> rfl
        · intro hb; rw [hb]; cases hasBot <;> rfl
      | tail _ hqAcc =>
        have hc := hAcc q hqAcc
        refine ⟨intLeTrans nx1 minX q.minX hNx1Min hc.1,
                intLeTrans q.maxX maxX nx2 hc.2.1 hNx2Max,
                intLeTrans ny1 minY q.minY hNy1Min hc.2.2.1,
                intLeTrans q.maxY maxY ny2 hc.2.2.2.1 hNy2Max, ?_, ?_⟩
        · intro ht; rw [hc.2.2.2.2.1 ht]; rfl
        · intro hb; rw [hc.2.2.2.2.2 hb]; rfl
    dsimp only [frontierEnvelopeK]
    rcases frontierEnvelopeK_exists_cover (fp :: acc) nx1 nx2 ny1 ny2
      (hasTop || fp.hasTop) (hasBot || fp.hasBot) rest k hAccNext with
      ⟨fx1, fx2, fy1, fy2, fTop, fBot, hCovNext, hEqNext⟩
    refine ⟨fx1, fx2, fy1, fy2, fTop, fBot, ?_, hEqNext⟩
    intro q hOr
    cases hOr with
    | inl hqAcc => exact hCovNext q (Or.inl (.tail fp hqAcc))
    | inr hqFpRest =>
      cases hqFpRest with
      | head _ => exact hCovNext fp (Or.inl (.head acc))
      | tail _ hqRest => exact hCovNext q (Or.inr hqRest)

/-- Pairwise distinctness of `.idx` across a pool of `IndexedBlindPrim` records. -/
inductive NoDupIdx : List IndexedBlindPrim → Prop where
  | nil : NoDupIdx []
  | cons {x : IndexedBlindPrim} {xs : List IndexedBlindPrim} :
      (∀ y, y ∈ xs → x.idx ≠ y.idx) → NoDupIdx xs → NoDupIdx (x :: xs)

def DisjointIdx (xs ys : List IndexedBlindPrim) : Prop :=
  ∀ x, x ∈ xs → ∀ y, y ∈ ys → x.idx ≠ y.idx

private theorem partition_guard_eq_frontier_any
    (fMinX fMaxX fMinY fMaxY : Int) (fTop fBot : Bool)
    (frontier : List IndexedBlindPrim) (item : IndexedBlindPrim)
    (hCov : ∀ fp, fp ∈ frontier → FrontierEnvCovers fMinX fMaxX fMinY fMaxY fTop fBot fp) :
    (((((((fTop && item.hasTop) || (fBot && item.hasBot)) &&
      intLeBool fMinX item.maxX) && intLeBool item.minX fMaxX) &&
      intLeBool fMinY item.maxY) && intLeBool item.minY fMaxY) &&
      frontier.any (fun fp => indexedPrimTouchesBool fp item)) =
    frontier.any (fun fp => indexedPrimTouchesBool fp item) := by
  have existsOfAny : ∀ (fs : List IndexedBlindPrim),
      fs.any (fun fp => indexedPrimTouchesBool fp item) = true →
      ∃ fp, fp ∈ fs ∧ indexedPrimTouchesBool fp item = true := by
    intro fs; induction fs with
    | nil => intro h; exact nomatch h
    | cons a rest ih =>
      intro h; dsimp only [List.any] at h
      cases ha : indexedPrimTouchesBool a item with
      | true => exact ⟨a, .head rest, ha⟩
      | false =>
        rw [ha] at h
        rcases ih h with ⟨w, hwMem, hwT⟩
        exact ⟨w, .tail a hwMem, hwT⟩
  cases hAny : frontier.any (fun fp => indexedPrimTouchesBool fp item) with
  | false =>
    cases ((((((fTop && item.hasTop) || (fBot && item.hasBot)) &&
      intLeBool fMinX item.maxX) && intLeBool item.minX fMaxX) &&
      intLeBool fMinY item.maxY) && intLeBool item.minY fMaxY) <;> rfl
  | true =>
    have intLeTrans := indexedBlindPrim_envelope_and_coord_laws.2.2.2.2
    rcases existsOfAny frontier hAny with ⟨fp, hFpMem, hTouch⟩
    unfold indexedPrimTouchesBool at hTouch
    have ⟨h4, _⟩   := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim hTouch
    have ⟨h3, hy2⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h4
    have ⟨h2, hy1⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h3
    have ⟨h1, hx2⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h2
    have ⟨hL, hx1⟩ := _root_.AxiomaticCircuits.shared_644_vfg_bool_and_elim h1
    have hc := hCov fp hFpMem
    have hEnvLay : ((fTop && item.hasTop) || (fBot && item.hasBot)) = true := by
      cases ht : fp.hasTop with
      | true =>
        rw [hc.2.2.2.2.1 ht]
        rw [ht] at hL
        cases hit : item.hasTop with
        | true => rfl
        | false =>
          rw [hit] at hL
          cases hb : fp.hasBot with
          | false => rw [hb] at hL; exact nomatch hL
          | true => rw [hc.2.2.2.2.2 hb]; rw [hb] at hL; exact hL
      | false =>
        rw [ht] at hL
        cases hb : fp.hasBot with
        | false => rw [hb] at hL; exact nomatch hL
        | true =>
          rw [hc.2.2.2.2.2 hb]
          rw [hb] at hL
          cases hib : item.hasBot with
          | false => rw [hib] at hL; exact nomatch hL
          | true => cases (fTop && item.hasTop) <;> rfl
    rw [hEnvLay,
        intLeTrans fMinX fp.minX item.maxX hc.1 hx1,
        intLeTrans item.minX fp.maxX fMaxX hx2 hc.2.1,
        intLeTrans fMinY fp.minY item.maxY hc.2.2.1 hy1,
        intLeTrans item.minY fp.maxY fMaxY hy2 hc.2.2.2.1]
    rfl

theorem partitionFastFrontierGo_spec
    (fMinX fMaxX fMinY fMaxY : Int) (fTop fBot : Bool)
    (frontier : List IndexedBlindPrim)
    (hCov : ∀ fp, fp ∈ frontier → FrontierEnvCovers fMinX fMaxX fMinY fMaxY fTop fBot fp) :
    ∀ (unreached hitAcc missAcc hits misses : List IndexedBlindPrim),
      partitionFastFrontierGo fMinX fMaxX fMinY fMaxY fTop fBot frontier unreached hitAcc missAcc =
        (hits, misses) →
      (∀ q, q ∈ hits ↔
        (q ∈ hitAcc ∨ (q ∈ unreached ∧ frontier.any (fun fp => indexedPrimTouchesBool fp q) = true))) ∧
      (∀ q, q ∈ misses ↔
        (q ∈ missAcc ∨ (q ∈ unreached ∧ frontier.any (fun fp => indexedPrimTouchesBool fp q) = false))) ∧
      (NoDupIdx unreached → NoDupIdx missAcc → DisjointIdx unreached missAcc → NoDupIdx misses)
  | [], hitAcc, missAcc, hits, misses, hPart => by
    dsimp only [partitionFastFrontierGo] at hPart
    have hH : hitAcc = hits := congrArg Prod.fst hPart
    have hM : missAcc = misses := congrArg Prod.snd hPart
    rw [← hH, ← hM]
    exact ⟨
      fun _ => ⟨fun h => Or.inl h, fun h => match h with | .inl ha => ha | .inr ⟨hn, _⟩ => nomatch hn⟩,
      fun _ => ⟨fun h => Or.inl h, fun h => match h with | .inl ha => ha | .inr ⟨hn, _⟩ => nomatch hn⟩,
      fun _ hNdM _ => hNdM⟩
  | item :: rest, hitAcc, missAcc, hits, misses, hPart => by
    dsimp only [partitionFastFrontierGo] at hPart
    change (if (((((((fTop && item.hasTop) || (fBot && item.hasBot)) &&
              intLeBool fMinX item.maxX) && intLeBool item.minX fMaxX) &&
              intLeBool fMinY item.maxY) && intLeBool item.minY fMaxY) &&
              frontier.any (fun fp => indexedPrimTouchesBool fp item))
            then partitionFastFrontierGo fMinX fMaxX fMinY fMaxY fTop fBot frontier rest (item :: hitAcc) missAcc
            else partitionFastFrontierGo fMinX fMaxX fMinY fMaxY fTop fBot frontier rest hitAcc (item :: missAcc)) =
          (hits, misses) at hPart
    rw [partition_guard_eq_frontier_any fMinX fMaxX fMinY fMaxY fTop fBot frontier item hCov] at hPart
    cases hAny : frontier.any (fun fp => indexedPrimTouchesBool fp item) with
    | true =>
      rw [hAny] at hPart
      have ih := partitionFastFrontierGo_spec fMinX fMaxX fMinY fMaxY fTop fBot frontier hCov
        rest (item :: hitAcc) missAcc hits misses hPart
      refine ⟨?_, ?_, ?_⟩
      · intro q
        refine ⟨fun hq => ?_, fun hq => ?_⟩
        · cases (ih.1 q).1 hq with
          | inl hInHit =>
            cases hInHit with
            | head _ => exact Or.inr ⟨.head rest, hAny⟩
            | tail _ hPrev => exact Or.inl hPrev
          | inr hInRest => exact Or.inr ⟨.tail item hInRest.1, hInRest.2⟩
        · cases hq with
          | inl hPrev => exact (ih.1 q).2 (Or.inl (.tail item hPrev))
          | inr hUnr =>
            cases hUnr.1 with
            | head _ => exact (ih.1 item).2 (Or.inl (.head hitAcc))
            | tail _ hRest => exact (ih.1 q).2 (Or.inr ⟨hRest, hUnr.2⟩)
      · intro q
        refine ⟨fun hq => ?_, fun hq => ?_⟩
        · cases (ih.2.1 q).1 hq with
          | inl hPrev => exact Or.inl hPrev
          | inr hInRest => exact Or.inr ⟨.tail item hInRest.1, hInRest.2⟩
        · cases hq with
          | inl hPrev => exact (ih.2.1 q).2 (Or.inl hPrev)
          | inr hUnr =>
            cases hUnr.1 with
            | head _ =>
              have hF := hUnr.2
              rw [hAny] at hF
              exact nomatch hF
            | tail _ hRest => exact (ih.2.1 q).2 (Or.inr ⟨hRest, hUnr.2⟩)
      · intro hNdUnr hNdMiss hDisj
        cases hNdUnr with
        | cons _ hNdRest =>
          exact ih.2.2 hNdRest hNdMiss (fun x hx y hy => hDisj x (.tail item hx) y hy)
    | false =>
      rw [hAny] at hPart
      have ih := partitionFastFrontierGo_spec fMinX fMaxX fMinY fMaxY fTop fBot frontier hCov
        rest hitAcc (item :: missAcc) hits misses hPart
      refine ⟨?_, ?_, ?_⟩
      · intro q
        refine ⟨fun hq => ?_, fun hq => ?_⟩
        · cases (ih.1 q).1 hq with
          | inl hPrev => exact Or.inl hPrev
          | inr hInRest => exact Or.inr ⟨.tail item hInRest.1, hInRest.2⟩
        · cases hq with
          | inl hPrev => exact (ih.1 q).2 (Or.inl hPrev)
          | inr hUnr =>
            cases hUnr.1 with
            | head _ =>
              have hT := hUnr.2
              rw [hAny] at hT
              exact nomatch hT
            | tail _ hRest => exact (ih.1 q).2 (Or.inr ⟨hRest, hUnr.2⟩)
      · intro q
        refine ⟨fun hq => ?_, fun hq => ?_⟩
        · cases (ih.2.1 q).1 hq with
          | inl hInMiss =>
            cases hInMiss with
            | head _ => exact Or.inr ⟨.head rest, hAny⟩
            | tail _ hPrev => exact Or.inl hPrev
          | inr hInRest => exact Or.inr ⟨.tail item hInRest.1, hInRest.2⟩
        · cases hq with
          | inl hPrev => exact (ih.2.1 q).2 (Or.inl (.tail item hPrev))
          | inr hUnr =>
            cases hUnr.1 with
            | head _ => exact (ih.2.1 item).2 (Or.inl (.head missAcc))
            | tail _ hRest => exact (ih.2.1 q).2 (Or.inr ⟨hRest, hUnr.2⟩)
      · intro hNdUnr hNdMiss hDisj
        cases hNdUnr with
        | cons hItemNotRest hNdRest =>
          have hNdMissNext : NoDupIdx (item :: missAcc) :=
            NoDupIdx.cons (fun y hy => hDisj item (.head rest) y hy) hNdMiss
          have hDisjNext : DisjointIdx rest (item :: missAcc) := by
            intro x hx y hy
            cases hy with
            | head _ => exact fun hEq => hItemNotRest x hx hEq.symm
            | tail _ hyM => exact hDisj x (.tail item hx) y hyM
          exact ih.2.2 hNdRest hNdMissNext hDisjNext

/-- Quotient-pool tag-blind 3D copper BFS returning `some (closedComponent, remainingPool)`
    strictly upon natural empty-frontier closure (`none` if `fuel` expires prior to closure). -/
def expandQuotientBlindBfs :
    Nat → List IndexedBlindPrim → List IndexedBlindPrim → List IndexedBlindPrim →
      Option (List IndexedBlindPrim × List IndexedBlindPrim)
  | 0, _, _, _ => none
  | _ + 1, reached, [], unreached => some (reached, unreached)
  | fuel + 1, reached, fp0 :: fpRest, unreached =>
    frontierEnvelopeK fp0.minX fp0.maxX fp0.minY fp0.maxY fp0.hasTop fp0.hasBot fpRest
      fun fx1 fx2 fy1 fy2 fTop fBot =>
        match partitionFastFrontierGo fx1 fx2 fy1 fy2 fTop fBot (fp0 :: fpRest) unreached [] [] with
        | ([], remUnreached) => some (reached, remUnreached)
        | (h0 :: hs, nextUnreached) =>
          expandQuotientBlindBfs fuel
            ((h0 :: hs) ++ reached)
            (h0 :: hs)
            nextUnreached

private theorem quotientBfs_closed_component_invariant :
    ∀ (fuel : Nat)
      (reached frontier unreached finalReached remPool : List IndexedBlindPrim),
      expandQuotientBlindBfs fuel reached frontier unreached = some (finalReached, remPool) →
      (∀ p, p ∈ reached →
        (∀ q, q ∈ unreached → indexedPrimTouchesBool p q = false) ∨ p ∈ frontier) →
      (∀ p, p ∈ finalReached → ∀ q, q ∈ remPool → indexedPrimTouchesBool p q = false) ∧
      (∀ x, (x ∈ finalReached ∨ x ∈ remPool) ↔ (x ∈ reached ∨ x ∈ unreached)) ∧
      (∀ q, q ∈ remPool → q ∈ unreached) ∧
      (NoDupIdx unreached → NoDupIdx remPool)
  | 0, _, _, _, _, _, hClosed, _ => nomatch hClosed
  | _ + 1, reached, [], unreached, finalReached, remPool, hClosed, hInv => by
    unfold expandQuotientBlindBfs at hClosed
    have hPair := Option.some.inj hClosed
    have hR : reached = finalReached := congrArg Prod.fst hPair
    have hU : unreached = remPool := congrArg Prod.snd hPair
    rw [← hR, ← hU]
    refine ⟨?_, fun _ => Iff.rfl, fun _ hq => hq, fun hNd => hNd⟩
    intro p hp q hq
    cases hInv p hp with
    | inl hDisj => exact hDisj q hq
    | inr hpNil => exact nomatch hpNil
  | fuel + 1, reached, fp0 :: fpRest, unreached, finalReached, remPool, hClosed, hInv => by
    let rec anyFalseImpAllFalse : ∀ (fs : List IndexedBlindPrim) (q : IndexedBlindPrim),
        fs.any (fun fp => indexedPrimTouchesBool fp q) = false →
        ∀ fp, fp ∈ fs → indexedPrimTouchesBool fp q = false
      | [], _, _, _, hMem => nomatch hMem
      | a :: rest, q, hAny, fp, hMem => by
        dsimp only [List.any] at hAny
        cases hTouchA : indexedPrimTouchesBool a q with
        | true => rw [hTouchA] at hAny; exact nomatch hAny
        | false =>
          rw [hTouchA] at hAny
          cases hMem with
          | head _ => exact hTouchA
          | tail _ htl => exact anyFalseImpAllFalse rest q hAny fp htl
    let rec memAppendIff : ∀ (xs ys : List IndexedBlindPrim) (p : IndexedBlindPrim),
        p ∈ xs ++ ys ↔ (p ∈ xs ∨ p ∈ ys)
      | [], _, _ =>
        ⟨fun h => Or.inr h, fun h => match h with | .inl hn => nomatch hn | .inr hy => hy⟩
      | a :: rest, ys, p => ⟨
          fun h => match h with
            | .head _ => Or.inl (.head rest)
            | .tail _ htl => match (memAppendIff rest ys p).1 htl with
              | .inl hl => Or.inl (.tail a hl)
              | .inr hr => Or.inr hr,
          fun h => match h with
            | .inl (.head _) => .head (rest ++ ys)
            | .inl (.tail _ hl) => .tail a ((memAppendIff rest ys p).2 (Or.inl hl))
            | .inr hr => .tail a ((memAppendIff rest ys p).2 (Or.inr hr))⟩
    have hFp0Cov : ∀ fp, fp ∈ [fp0] →
        FrontierEnvCovers fp0.minX fp0.maxX fp0.minY fp0.maxY fp0.hasTop fp0.hasBot fp := by
      intro fp hMem
      cases hMem with
      | head _ =>
        have hRefl := indexedBlindPrim_envelope_and_coord_laws.2.2.1
        exact ⟨hRefl _, hRefl _, hRefl _, hRefl _, fun h => h, fun h => h⟩
      | tail _ hn => exact nomatch hn
    unfold expandQuotientBlindBfs at hClosed
    rcases frontierEnvelopeK_exists_cover [fp0]
      fp0.minX fp0.maxX fp0.minY fp0.maxY fp0.hasTop fp0.hasBot fpRest _ hFp0Cov with
      ⟨fx1, fx2, fy1, fy2, fTop, fBot, hCovOr, hEnvEq⟩
    rw [hEnvEq] at hClosed
    have hCov : ∀ fp, fp ∈ fp0 :: fpRest → FrontierEnvCovers fx1 fx2 fy1 fy2 fTop fBot fp := by
      intro fp hMem
      cases hMem with
      | head _ => exact hCovOr fp0 (Or.inl (.head []))
      | tail _ htl => exact hCovOr fp (Or.inr htl)
    cases hPart : partitionFastFrontierGo fx1 fx2 fy1 fy2 fTop fBot (fp0 :: fpRest) unreached [] [] with
    | mk hits misses =>
      rw [hPart] at hClosed
      have hSpec := partitionFastFrontierGo_spec fx1 fx2 fy1 fy2 fTop fBot (fp0 :: fpRest) hCov
        unreached [] [] hits misses hPart
      cases hits with
      | nil =>
        have hPair := Option.some.inj hClosed
        have hR : reached = finalReached := congrArg Prod.fst hPair
        have hU : misses = remPool := congrArg Prod.snd hPair
        rw [← hR, ← hU]
        have hSubMiss : ∀ q, q ∈ misses → q ∈ unreached := fun q hq =>
          match (hSpec.2.1 q).1 hq with
          | .inl hn => nomatch hn
          | .inr h => h.1
        refine ⟨?_, ?_, hSubMiss,
          fun hNd => hSpec.2.2 hNd NoDupIdx.nil (fun _ _ _ hn => nomatch hn)⟩
        · intro p hp q hq
          cases (hSpec.2.1 q).1 hq with
          | inl hn => exact nomatch hn
          | inr hqU =>
            cases hInv p hp with
            | inl hDisj => exact hDisj q hqU.1
            | inr hpF => exact anyFalseImpAllFalse (fp0 :: fpRest) q hqU.2 p hpF
        · intro x
          refine ⟨fun hx => ?_, fun hx => ?_⟩
          · cases hx with
            | inl hr => exact Or.inl hr
            | inr hm => exact Or.inr (hSubMiss x hm)
          · cases hx with
            | inl hr => exact Or.inl hr
            | inr hu =>
              cases hAnyX : (fp0 :: fpRest).any (fun fp => indexedPrimTouchesBool fp x) with
              | true =>
                have hInNil : x ∈ ([] : List IndexedBlindPrim) :=
                  (hSpec.1 x).2 (Or.inr ⟨hu, hAnyX⟩)
                exact nomatch hInNil
              | false => exact Or.inr ((hSpec.2.1 x).2 (Or.inr ⟨hu, hAnyX⟩))
      | cons h0 hs =>
        have hInvNext : ∀ p, p ∈ (h0 :: hs) ++ reached →
            (∀ q, q ∈ misses → indexedPrimTouchesBool p q = false) ∨ p ∈ h0 :: hs := by
          intro p hp
          cases (memAppendIff (h0 :: hs) reached p).1 hp with
          | inl hpHit => exact Or.inr hpHit
          | inr hpPrev =>
            refine Or.inl (fun q hq => ?_)
            cases (hSpec.2.1 q).1 hq with
            | inl hn => exact nomatch hn
            | inr hqU =>
              cases hInv p hpPrev with
              | inl hDisj => exact hDisj q hqU.1
              | inr hpF => exact anyFalseImpAllFalse (fp0 :: fpRest) q hqU.2 p hpF
        have ih := quotientBfs_closed_component_invariant fuel
          ((h0 :: hs) ++ reached) (h0 :: hs) misses finalReached remPool hClosed hInvNext
        have hSubMiss : ∀ q, q ∈ misses → q ∈ unreached := fun q hq =>
          match (hSpec.2.1 q).1 hq with
          | .inl hn => nomatch hn
          | .inr h => h.1
        have hSubHit : ∀ q, q ∈ h0 :: hs → q ∈ unreached := fun q hq =>
          match (hSpec.1 q).1 hq with
          | .inl hn => nomatch hn
          | .inr h => h.1
        refine ⟨ih.1, ?_, fun q hq => hSubMiss q (ih.2.2.1 q hq),
          fun hNd => ih.2.2.2 (hSpec.2.2 hNd NoDupIdx.nil (fun _ _ _ hn => nomatch hn))⟩
        intro x
        refine ⟨fun hx => ?_, fun hx => ?_⟩
        · cases (ih.2.1 x).1 hx with
          | inl hApp =>
            cases (memAppendIff (h0 :: hs) reached x).1 hApp with
            | inl hHit => exact Or.inr (hSubHit x hHit)
            | inr hR => exact Or.inl hR
          | inr hM => exact Or.inr (hSubMiss x hM)
        · cases hx with
          | inl hR =>
            exact (ih.2.1 x).2 (Or.inl ((memAppendIff (h0 :: hs) reached x).2 (Or.inr hR)))
          | inr hU =>
            cases hAnyX : (fp0 :: fpRest).any (fun fp => indexedPrimTouchesBool fp x) with
            | true =>
              have hHit : x ∈ h0 :: hs := (hSpec.1 x).2 (Or.inr ⟨hU, hAnyX⟩)
              exact (ih.2.1 x).2 (Or.inl ((memAppendIff (h0 :: hs) reached x).2 (Or.inl hHit)))
            | false =>
              have hMiss : x ∈ misses := (hSpec.2.1 x).2 (Or.inr ⟨hU, hAnyX⟩)
              exact (ih.2.1 x).2 (Or.inr hMiss)

/-- **Theorem TKP-LVS2 (`blindBfs_closed_component_boundary_disjoint`)**:
    Whenever `expandQuotientBlindBfs` closes a 3D copper connected component with empty frontier
    `some (finalReached, remainingUnreached)`, every reached primitive `p ∈ finalReached` and every
    unreached primitive `q ∈ remainingUnreached` have strictly zero 3D electrical contact
    (`indexedPrimTouchesBool p q = false` and `fastBlindCuTouchesBool p.prim q.prim = false`) (`0` axioms). -/
theorem blindBfs_closed_component_boundary_disjoint
    (fuel : Nat)
    (reached0 frontier0 unreached0 finalReached remainingUnreached : List IndexedBlindPrim)
    (hClosed : expandQuotientBlindBfs fuel reached0 frontier0 unreached0 =
      some (finalReached, remainingUnreached))
    (hInit : ∀ p, p ∈ reached0 →
      (∀ q, q ∈ unreached0 → indexedPrimTouchesBool p q = false) ∨ p ∈ frontier0) :
    (∀ p, p ∈ finalReached → ∀ q, q ∈ remainingUnreached →
      indexedPrimTouchesBool p q = false) ∧
    ((∀ x, (x ∈ reached0 ∨ x ∈ unreached0) → ValidIndexedEnvelope x) →
      ∀ p, p ∈ finalReached → ∀ q, q ∈ remainingUnreached →
        fastBlindCuTouchesBool p.prim q.prim = false) := by
  have hInv := quotientBfs_closed_component_invariant
    fuel reached0 frontier0 unreached0 finalReached remainingUnreached hClosed hInit
  refine ⟨hInv.1, ?_⟩
  intro hValid p hp q hq
  have hVp : ValidIndexedEnvelope p := hValid p ((hInv.2.1 p).1 (Or.inl hp))
  have hVq : ValidIndexedEnvelope q := hValid q ((hInv.2.1 q).1 (Or.inr hq))
  rw [← indexedBlindPrim_envelope_and_coord_laws.2.1 p q hVp hVq]
  exact hInv.1 p hp q hq

private theorem extractRootAndUnreachedGo_already_found
    (targetIdx : Nat) (r : IndexedBlindPrim) :
    ∀ (xs acc : List IndexedBlindPrim),
      (∀ x, x ∈ xs → x.idx ≠ targetIdx) →
      ∃ out,
        extractRootAndUnreachedGo targetIdx xs (some r) acc = (some r, out) ∧
        (∀ q, q ∈ out ↔ (q ∈ xs ∨ q ∈ acc)) ∧
        (NoDupIdx xs → NoDupIdx acc → DisjointIdx xs acc → NoDupIdx out)
  | [], acc, _ =>
    ⟨acc, rfl,
      fun _ => ⟨fun h => Or.inr h, fun h => match h with | .inl hn => nomatch hn | .inr ha => ha⟩,
      fun _ hAcc _ => hAcc⟩
  | ip :: rest, acc, hNe => by
    have hIpNe : ip.idx ≠ targetIdx := hNe ip (.head rest)
    have hBeqFalse : (ip.idx == targetIdx) = false := decide_eq_false hIpNe
    dsimp only [extractRootAndUnreachedGo]
    rw [hBeqFalse]
    rcases extractRootAndUnreachedGo_already_found targetIdx r rest (ip :: acc)
      (fun x hx => hNe x (.tail ip hx)) with ⟨out, hEq, hMem, hNd⟩
    refine ⟨out, hEq, ?_, ?_⟩
    · intro q
      refine ⟨fun hq => ?_, fun hq => ?_⟩
      · cases (hMem q).1 hq with
        | inl hRest => exact Or.inl (.tail ip hRest)
        | inr hIpAcc =>
          cases hIpAcc with
          | head _ => exact Or.inl (.head rest)
          | tail _ hAcc => exact Or.inr hAcc
      · cases hq with
        | inl hIpRest =>
          cases hIpRest with
          | head _ => exact (hMem ip).2 (Or.inr (.head acc))
          | tail _ hRest => exact (hMem q).2 (Or.inl hRest)
        | inr hAcc => exact (hMem q).2 (Or.inr (.tail ip hAcc))
    · intro hNdXs hNdAcc hDisj
      cases hNdXs with
      | cons hIpNotRest hNdRest =>
        have hNdIpAcc : NoDupIdx (ip :: acc) :=
          NoDupIdx.cons (fun y hy => hDisj ip (.head rest) y hy) hNdAcc
        have hDisjRest : DisjointIdx rest (ip :: acc) := by
          intro x hx y hy
          cases hy with
          | head _ => exact fun hEqIdx => hIpNotRest x hx hEqIdx.symm
          | tail _ hyAcc => exact hDisj x (.tail ip hx) y hyAcc
        exact hNd hNdRest hNdIpAcc hDisjRest

theorem extractRootAndUnreachedGo_spec (targetIdx : Nat) :
    ∀ (xs acc : List IndexedBlindPrim),
      NoDupIdx xs →
      NoDupIdx acc →
      DisjointIdx xs acc →
      (∀ y, y ∈ acc → y.idx ≠ targetIdx) →
      (∀ (r : IndexedBlindPrim) (out : List IndexedBlindPrim),
        extractRootAndUnreachedGo targetIdx xs none acc = (some r, out) →
        r ∈ xs ∧ r.idx = targetIdx ∧
        (∀ q, q ∈ out ↔ ((q ∈ xs ∧ q.idx ≠ targetIdx) ∨ q ∈ acc)) ∧
        NoDupIdx out) ∧
      (∀ (r : IndexedBlindPrim),
        r ∈ xs → r.idx = targetIdx →
        ∃ out,
          extractRootAndUnreachedGo targetIdx xs none acc = (some r, out) ∧
          (∀ q, q ∈ out ↔ ((q ∈ xs ∧ q.idx ≠ targetIdx) ∨ q ∈ acc))) := by
  intro xs
  induction xs with
  | nil =>
    intro _ _ _ _ _
    exact ⟨(fun _ _ h => nomatch h), (fun _ hMem _ => nomatch hMem)⟩
  | cons ip rest ih_xs =>
    intro acc hNdXs hNdAcc hDisj hAccNe
    cases hNdXs with
    | cons hIpNotRest hNdRest =>
      cases Nat.decEq ip.idx targetIdx with
      | isTrue hIpEq =>
        have natBeqRefl : ∀ n : Nat, (n == n) = true := fun _ => decide_eq_true rfl
        have hBeqTrue : (ip.idx == targetIdx) = true := by
          rw [hIpEq]; exact natBeqRefl targetIdx
        have hRestNe : ∀ x, x ∈ rest → x.idx ≠ targetIdx :=
          fun x hx hEq => hIpNotRest x hx (hIpEq.trans hEq.symm)
        rcases extractRootAndUnreachedGo_already_found targetIdx ip rest acc hRestNe with
          ⟨out0, hAlEq, hAlMem, hAlNd⟩
        have hStepEq : extractRootAndUnreachedGo targetIdx (ip :: rest) none acc = (some ip, out0) := by
          dsimp only [extractRootAndUnreachedGo]
          rw [hBeqTrue]
          exact hAlEq
        have hMemEquiv : ∀ q, q ∈ out0 ↔ ((q ∈ ip :: rest ∧ q.idx ≠ targetIdx) ∨ q ∈ acc) := by
          intro q
          refine ⟨fun hq => ?_, fun hq => ?_⟩
          · cases (hAlMem q).1 hq with
            | inl hRest => exact Or.inl ⟨.tail ip hRest, hRestNe q hRest⟩
            | inr hAcc => exact Or.inr hAcc
          · cases hq with
            | inl hIn =>
              cases hIn.1 with
              | head _ => exact False.elim (hIn.2 hIpEq)
              | tail _ hRest => exact (hAlMem q).2 (Or.inl hRest)
            | inr hAcc => exact (hAlMem q).2 (Or.inr hAcc)
        refine ⟨?_, ?_⟩
        · intro r out hCall
          rw [hStepEq] at hCall
          have hrEq : ip = r := Option.some.inj (congrArg Prod.fst hCall)
          have hOutEq : out0 = out := congrArg Prod.snd hCall
          rw [← hrEq, ← hOutEq]
          exact ⟨.head rest, hIpEq, hMemEquiv,
            hAlNd hNdRest hNdAcc (fun x hx y hy => hDisj x (.tail ip hx) y hy)⟩
        · intro r hrMem hrIdx
          cases hrMem with
          | head _ => exact ⟨out0, hStepEq, hMemEquiv⟩
          | tail _ hrRest => exact False.elim (hRestNe r hrRest hrIdx)
      | isFalse hIpNe =>
        have hBeqFalse : (ip.idx == targetIdx) = false := decide_eq_false hIpNe
        have hNdIpAcc : NoDupIdx (ip :: acc) :=
          NoDupIdx.cons (fun y hy => hDisj ip (.head rest) y hy) hNdAcc
        have hDisjRest : DisjointIdx rest (ip :: acc) := by
          intro x hx y hy
          cases hy with
          | head _ => exact fun hEq => hIpNotRest x hx hEq.symm
          | tail _ hyA => exact hDisj x (.tail ip hx) y hyA
        have hAccNeNext : ∀ y, y ∈ ip :: acc → y.idx ≠ targetIdx := by
          intro y hy
          cases hy with
          | head _ => exact hIpNe
          | tail _ hyA => exact hAccNe y hyA
        have ih := ih_xs (ip :: acc) hNdRest hNdIpAcc hDisjRest hAccNeNext
        have hStep : extractRootAndUnreachedGo targetIdx (ip :: rest) none acc =
            extractRootAndUnreachedGo targetIdx rest none (ip :: acc) := by
          dsimp only [extractRootAndUnreachedGo]
          rw [hBeqFalse]
          exact if_neg Bool.noConfusion
        have hRhsEquiv : ∀ q,
            ((q ∈ rest ∧ q.idx ≠ targetIdx) ∨ q ∈ ip :: acc) ↔
              ((q ∈ ip :: rest ∧ q.idx ≠ targetIdx) ∨ q ∈ acc) := by
          intro q
          refine ⟨fun hq => ?_, fun hq => ?_⟩
          · cases hq with
            | inl hIn => exact Or.inl ⟨.tail ip hIn.1, hIn.2⟩
            | inr hIpA =>
              cases hIpA with
              | head _ => exact Or.inl ⟨.head rest, hIpNe⟩
              | tail _ hA => exact Or.inr hA
          · cases hq with
            | inl hIn =>
              cases hIn.1 with
              | head _ => exact Or.inr (.head acc)
              | tail _ hRest => exact Or.inl ⟨hRest, hIn.2⟩
            | inr hA => exact Or.inr (.tail ip hA)
        refine ⟨?_, ?_⟩
        · intro r out hCall
          rw [hStep] at hCall
          rcases ih.1 r out hCall with ⟨hrRest, hrIdx, hOutMem, hOutNd⟩
          exact ⟨.tail ip hrRest, hrIdx, fun q => (hOutMem q).trans (hRhsEquiv q), hOutNd⟩
        · intro r hrMem hrIdx
          cases hrMem with
          | head _ => exact False.elim (hIpNe hrIdx)
          | tail _ hrRest =>
            rcases ih.2 r hrRest hrIdx with ⟨out0, hCall0, hOutMem0⟩
            exact ⟨out0, hStep.trans hCall0, fun q => (hOutMem0 q).trans (hRhsEquiv q)⟩

private theorem quotientBfs_matches_fullShrinkBfs
    (fullPool curPool : List IndexedBlindPrim)
    (hClopen : ∀ p, p ∈ curPool → ∀ q, q ∈ fullPool → indexedPrimTouchesBool p q = true → q ∈ curPool) :
    ∀ (fuel : Nat)
      (qReached qFrontier qUnreached : List IndexedBlindPrim)
      (fReachedIds : List Nat)
      (fFrontier fUnreached : List IndexedBlindPrim)
      (finalReached remPool : List IndexedBlindPrim),
      expandQuotientBlindBfs fuel qReached qFrontier qUnreached = some (finalReached, remPool) →
      (∀ p, p ∈ qFrontier ↔ p ∈ fFrontier) →
      (∀ p, p ∈ qFrontier → p ∈ curPool) →
      (∀ k, k ∈ qReached.map (·.idx) ↔ k ∈ fReachedIds) →
      (∀ q, q ∈ fUnreached → q ∈ fullPool) →
      (∀ q, q ∈ qUnreached ↔ (q ∈ fUnreached ∧ q ∈ curPool)) →
      ∀ k, k ∈ finalReached.map (·.idx) ↔
        k ∈ expandFastBlindShrinkBfs fuel fReachedIds fFrontier fUnreached
  | 0, _, _, _, _, _, _, _, _, hBfs, _, _, _, _, _ => nomatch hBfs
  | _ + 1, qReached, [], qUnreached, fReachedIds, fFrontier, fUnreached,
    finalReached, _, hBfs, hFrontEq, _, hReachedEq, _, _ => by
    cases fFrontier with
    | nil =>
      unfold expandQuotientBlindBfs at hBfs
      have hR : qReached = finalReached := congrArg Prod.fst (Option.some.inj hBfs)
      rw [← hR]
      dsimp only [expandFastBlindShrinkBfs]
      exact hReachedEq
    | cons f0 fRest =>
      exact nomatch ((hFrontEq f0).2 (.head fRest))
  | fuel + 1, qReached, q0 :: qRest, qUnreached, fReachedIds, fFrontier, fUnreached,
    finalReached, remPool, hBfs, hFrontEq, hFrontCur, hReachedEq, hfUnrFull, hUnrEq => by
    cases fFrontier with
    | nil => exact nomatch ((hFrontEq q0).1 (.head qRest))
    | cons f0 fRest =>
      let rec anyTrueOfMem : ∀ (q : IndexedBlindPrim) (ys : List IndexedBlindPrim) (y : IndexedBlindPrim),
          y ∈ ys → indexedPrimTouchesBool y q = true →
          ys.any (fun fp => indexedPrimTouchesBool fp q) = true
        | _, [], _, hMem, _ => nomatch hMem
        | q, b :: rest, _, hMem, hTy => by
          dsimp only [List.any]
          cases hMem with
          | head _ => rw [hTy]; rfl
          | tail _ htl =>
            rw [anyTrueOfMem q rest _ htl hTy]
            cases indexedPrimTouchesBool b q <;> rfl
      have existsOfAny : ∀ (q : IndexedBlindPrim) (xs : List IndexedBlindPrim),
          xs.any (fun fp => indexedPrimTouchesBool fp q) = true →
          ∃ fp, fp ∈ xs ∧ indexedPrimTouchesBool fp q = true := by
        intro q xs; induction xs with
        | nil => intro h; exact nomatch h
        | cons a rest ih =>
          intro h; dsimp only [List.any] at h
          cases ha : indexedPrimTouchesBool a q with
          | true => exact ⟨a, .head rest, ha⟩
          | false =>
            rw [ha] at h
            rcases ih h with ⟨w, hwM, hwT⟩
            exact ⟨w, .tail a hwM, hwT⟩
      let rec memMapIdx : ∀ (xs : List IndexedBlindPrim) (x : IndexedBlindPrim),
          x ∈ xs → x.idx ∈ xs.map (·.idx)
        | [], _, h => nomatch h
        | _ :: _, _, .head _ => .head _
        | _ :: rest, x, .tail _ htl => .tail _ (memMapIdx rest x htl)
      let rec existsOfMemMapIdx : ∀ (xs : List IndexedBlindPrim) (k : Nat),
          k ∈ xs.map (·.idx) → ∃ x, x ∈ xs ∧ x.idx = k
        | [], _, h => nomatch h
        | a :: _, _, .head _ => ⟨a, .head _, rfl⟩
        | a :: rest, k, .tail _ htl => by
          rcases existsOfMemMapIdx rest k htl with ⟨w, hwM, hwI⟩
          exact ⟨w, .tail a hwM, hwI⟩
      let rec memNatAppendIff : ∀ (xs ys : List Nat) (k : Nat),
          k ∈ xs ++ ys ↔ (k ∈ xs ∨ k ∈ ys)
        | [], _, _ =>
          ⟨fun h => Or.inr h, fun h => match h with | .inl hn => nomatch hn | .inr hy => hy⟩
        | a :: rest, ys, k => ⟨
            fun h => match h with
              | .head _ => Or.inl (.head rest)
              | .tail _ htl => match (memNatAppendIff rest ys k).1 htl with
                | .inl hl => Or.inl (.tail a hl)
                | .inr hr => Or.inr hr,
            fun h => match h with
              | .inl (.head _) => .head (rest ++ ys)
              | .inl (.tail _ hl) => .tail a ((memNatAppendIff rest ys k).2 (Or.inl hl))
              | .inr hr => .tail a ((memNatAppendIff rest ys k).2 (Or.inr hr))⟩
      let rec mapAppendIdx : ∀ (xs ys : List IndexedBlindPrim),
          (xs ++ ys).map (·.idx) = xs.map (·.idx) ++ ys.map (·.idx)
        | [], _ => rfl
        | a :: rest, ys => congrArg (List.cons a.idx) (mapAppendIdx rest ys)
      have hRefl := indexedBlindPrim_envelope_and_coord_laws.2.2.1
      have hq0Cov : ∀ fp, fp ∈ [q0] →
          FrontierEnvCovers q0.minX q0.maxX q0.minY q0.maxY q0.hasTop q0.hasBot fp := by
        intro fp hm
        cases hm with
        | head _ => exact ⟨hRefl _, hRefl _, hRefl _, hRefl _, fun h => h, fun h => h⟩
        | tail _ hn => exact nomatch hn
      have hf0Cov : ∀ fp, fp ∈ [f0] →
          FrontierEnvCovers f0.minX f0.maxX f0.minY f0.maxY f0.hasTop f0.hasBot fp := by
        intro fp hm
        cases hm with
        | head _ => exact ⟨hRefl _, hRefl _, hRefl _, hRefl _, fun h => h, fun h => h⟩
        | tail _ hn => exact nomatch hn
      unfold expandQuotientBlindBfs at hBfs
      dsimp only [expandFastBlindShrinkBfs]
      rcases frontierEnvelopeK_exists_cover [q0]
        q0.minX q0.maxX q0.minY q0.maxY q0.hasTop q0.hasBot qRest _ hq0Cov with
        ⟨qx1, qx2, qy1, qy2, qTop, qBot, hqCovOr, hqEnvEq⟩
      rcases frontierEnvelopeK_exists_cover [f0]
        f0.minX f0.maxX f0.minY f0.maxY f0.hasTop f0.hasBot fRest _ hf0Cov with
        ⟨fx1, fx2, fy1, fy2, fTop, fBot, hfCovOr, hfEnvEq⟩
      rw [hqEnvEq] at hBfs
      rw [hfEnvEq]
      have hqCov : ∀ fp, fp ∈ q0 :: qRest → FrontierEnvCovers qx1 qx2 qy1 qy2 qTop qBot fp := by
        intro fp hm
        cases hm with
        | head _ => exact hqCovOr q0 (Or.inl (.head []))
        | tail _ htl => exact hqCovOr fp (Or.inr htl)
      have hfCov : ∀ fp, fp ∈ f0 :: fRest → FrontierEnvCovers fx1 fx2 fy1 fy2 fTop fBot fp := by
        intro fp hm
        cases hm with
        | head _ => exact hfCovOr f0 (Or.inl (.head []))
        | tail _ htl => exact hfCovOr fp (Or.inr htl)
      have hAnyEq : ∀ (q : IndexedBlindPrim),
          (q0 :: qRest).any (fun fp => indexedPrimTouchesBool fp q) =
            (f0 :: fRest).any (fun fp => indexedPrimTouchesBool fp q) := by
        intro q
        cases hqA : (q0 :: qRest).any (fun fp => indexedPrimTouchesBool fp q) with
        | true =>
          rcases existsOfAny q (q0 :: qRest) hqA with ⟨fp, hFpQ, hT⟩
          exact (anyTrueOfMem q (f0 :: fRest) fp ((hFrontEq fp).1 hFpQ) hT).symm
        | false =>
          cases hfA : (f0 :: fRest).any (fun fp => indexedPrimTouchesBool fp q) with
          | false => rfl
          | true =>
            rcases existsOfAny q (f0 :: fRest) hfA with ⟨fp, hFpF, hT⟩
            have hImpossible := anyTrueOfMem q (q0 :: qRest) fp ((hFrontEq fp).2 hFpF) hT
            rw [hqA] at hImpossible
            exact nomatch hImpossible
      cases hqPart : partitionFastFrontierGo qx1 qx2 qy1 qy2 qTop qBot (q0 :: qRest) qUnreached [] [] with
      | mk qHits qMisses =>
        rw [hqPart] at hBfs
        have hqSpec := partitionFastFrontierGo_spec qx1 qx2 qy1 qy2 qTop qBot (q0 :: qRest) hqCov
          qUnreached [] [] qHits qMisses hqPart
        cases hfPart : partitionFastFrontierGo fx1 fx2 fy1 fy2 fTop fBot (f0 :: fRest) fUnreached [] [] with
        | mk fHits fMisses =>
          have hfSpec := partitionFastFrontierGo_spec fx1 fx2 fy1 fy2 fTop fBot (f0 :: fRest) hfCov
            fUnreached [] [] fHits fMisses hfPart
          have hHitsEq : ∀ q, q ∈ qHits ↔ q ∈ fHits := by
            intro q
            refine ⟨fun hq => ?_, fun hq => ?_⟩
            · cases (hqSpec.1 q).1 hq with
              | inl hn => exact nomatch hn
              | inr hqU =>
                have hAnyF : (f0 :: fRest).any (fun fp => indexedPrimTouchesBool fp q) = true := by
                  rw [← hAnyEq q]; exact hqU.2
                exact (hfSpec.1 q).2 (Or.inr ⟨((hUnrEq q).1 hqU.1).1, hAnyF⟩)
            · cases (hfSpec.1 q).1 hq with
              | inl hn => exact nomatch hn
              | inr hfU =>
                rcases existsOfAny q (f0 :: fRest) hfU.2 with ⟨fp, hFpF, hT⟩
                have hFpCur : fp ∈ curPool := hFrontCur fp ((hFrontEq fp).2 hFpF)
                have hqCur : q ∈ curPool := hClopen fp hFpCur q (hfUnrFull q hfU.1) hT
                have hAnyQ : (q0 :: qRest).any (fun fp => indexedPrimTouchesBool fp q) = true := by
                  rw [hAnyEq q]; exact hfU.2
                exact (hqSpec.1 q).2 (Or.inr ⟨(hUnrEq q).2 ⟨hfU.1, hqCur⟩, hAnyQ⟩)
          cases qHits with
          | nil =>
            cases fHits with
            | nil =>
              have hR : qReached = finalReached := congrArg Prod.fst (Option.some.inj hBfs)
              rw [← hR]
              exact hReachedEq
            | cons fh0 fhs =>
              exact nomatch ((hHitsEq fh0).2 (.head fhs))
          | cons qh0 qhs =>
            cases fHits with
            | nil =>
              exact nomatch ((hHitsEq qh0).1 (.head qhs))
            | cons fh0 fhs =>
              have hHitsCur : ∀ p, p ∈ qh0 :: qhs → p ∈ curPool := by
                intro p hp
                cases (hqSpec.1 p).1 hp with
                | inl hn => exact nomatch hn
                | inr hU => exact ((hUnrEq p).1 hU.1).2
              have hNextReachedEq : ∀ k,
                  k ∈ ((qh0 :: qhs) ++ qReached).map (·.idx) ↔
                    k ∈ (fh0 :: fhs).map (·.idx) ++ fReachedIds := by
                intro k
                rw [mapAppendIdx (qh0 :: qhs) qReached]
                refine ⟨fun hk => ?_, fun hk => ?_⟩
                · cases (memNatAppendIff ((qh0 :: qhs).map (·.idx)) (qReached.map (·.idx)) k).1 hk with
                  | inl hkQ =>
                    rcases existsOfMemMapIdx (qh0 :: qhs) k hkQ with ⟨w, hwQ, hwI⟩
                    rw [← hwI]
                    exact (memNatAppendIff ((fh0 :: fhs).map (·.idx)) fReachedIds w.idx).2
                      (Or.inl (memMapIdx (fh0 :: fhs) w ((hHitsEq w).1 hwQ)))
                  | inr hkPrev =>
                    exact (memNatAppendIff ((fh0 :: fhs).map (·.idx)) fReachedIds k).2
                      (Or.inr ((hReachedEq k).1 hkPrev))
                · cases (memNatAppendIff ((fh0 :: fhs).map (·.idx)) fReachedIds k).1 hk with
                  | inl hkF =>
                    rcases existsOfMemMapIdx (fh0 :: fhs) k hkF with ⟨w, hwF, hwI⟩
                    rw [← hwI]
                    exact (memNatAppendIff ((qh0 :: qhs).map (·.idx)) (qReached.map (·.idx)) w.idx).2
                      (Or.inl (memMapIdx (qh0 :: qhs) w ((hHitsEq w).2 hwF)))
                  | inr hkPrev =>
                    exact (memNatAppendIff ((qh0 :: qhs).map (·.idx)) (qReached.map (·.idx)) k).2
                      (Or.inr ((hReachedEq k).2 hkPrev))
              have hfMissFull : ∀ q, q ∈ fMisses → q ∈ fullPool := by
                intro q hq
                cases (hfSpec.2.1 q).1 hq with
                | inl hn => exact nomatch hn
                | inr hU => exact hfUnrFull q hU.1
              have hMissEq : ∀ q, q ∈ qMisses ↔ (q ∈ fMisses ∧ q ∈ curPool) := by
                intro q
                refine ⟨fun hq => ?_, fun hq => ?_⟩
                · cases (hqSpec.2.1 q).1 hq with
                  | inl hn => exact nomatch hn
                  | inr hqU =>
                    have hPairU := (hUnrEq q).1 hqU.1
                    have hAnyF : (f0 :: fRest).any (fun fp => indexedPrimTouchesBool fp q) = false := by
                      rw [← hAnyEq q]; exact hqU.2
                    exact ⟨(hfSpec.2.1 q).2 (Or.inr ⟨hPairU.1, hAnyF⟩), hPairU.2⟩
                · rcases hq with ⟨hfM, hqCur⟩
                  cases (hfSpec.2.1 q).1 hfM with
                  | inl hn => exact nomatch hn
                  | inr hfU =>
                    have hAnyQ : (q0 :: qRest).any (fun fp => indexedPrimTouchesBool fp q) = false := by
                      rw [hAnyEq q]; exact hfU.2
                    exact (hqSpec.2.1 q).2 (Or.inr ⟨(hUnrEq q).2 ⟨hfU.1, hqCur⟩, hAnyQ⟩)
              exact quotientBfs_matches_fullShrinkBfs fullPool curPool hClopen
                fuel ((qh0 :: qhs) ++ qReached) (qh0 :: qhs) qMisses
                ((fh0 :: fhs).map (·.idx) ++ fReachedIds) (fh0 :: fhs) fMisses
                finalReached remPool hBfs hHitsEq hHitsCur hNextReachedEq hfMissFull hMissEq

private def checkProgressiveQuotientNetsGo (fuel : Nat) (fPairs : List (Nat × Nat)) :
    List Nat → List IndexedBlindPrim → List Nat → Bool
  | [], _, _ => true
  | nid :: restNets, curPool, seenNets =>
    if seenNets.contains nid then
      checkProgressiveQuotientNetsGo fuel fPairs restNets curPool seenNets
    else
      match (fPairs.filter (fun pn => pn.2 == nid)).map (·.1) with
      | [] =>
        checkProgressiveQuotientNetsGo fuel fPairs restNets curPool (nid :: seenNets)
      | rootPin :: restNetPins =>
        match extractRootAndUnreachedGo rootPin curPool none [] with
        | (none, _) => false
        | (some rootItem, curUnreached) =>
          match expandQuotientBlindBfs fuel [rootItem] [rootItem] curUnreached with
          | none => false
          | some (reachedPrims, nextPool) =>
            match forceListRevOpt (fun x kx => forceNatK x kx) (reachedPrims.map (·.idx)) [] with
            | none => false
            | some reachedIds =>
              if restNetPins.all (fun p => reachedIds.contains p) &&
                 fPairs.all (fun pn => (pn.2 == nid) || !(reachedIds.contains pn.1)) then
                checkProgressiveQuotientNetsGo fuel fPairs restNets nextPool (nid :: seenNets)
              else
                false

/-- Fast single-pass progressive-quotient tag-blind 3D copper LVS verifier (`O(1)` stack depth):
    Indexes `blindPrims` and sorts `%LPC*%` antipad boxes **once**, then progressively excises each
    verified closed copper connected component from the active primitive pool across `declaredNetIds`
    (removing `GND` and its board-wide `excisedBotPlane` on step 1). -/
def checkProgressiveQuotientBlindLvsBool (blindPrims : List BlindCuPrim)
    (declaredNetIds : List Nat) (pinNetPairs : List (Nat × Nat)) : Bool :=
  match forceListRevOpt (fun x kx => forceIndexedPrimK x kx) (indexBlindPrimsGo 0 blindPrims []) [] with
  | none => false
  | some indexed =>
    match forceListRevOpt (fun x kx => forceNatPairK x kx) pinNetPairs [] with
    | none => false
    | some fPairs =>
      forceNatK (listLenTR 1 blindPrims) fun fuel =>
        checkProgressiveQuotientNetsGo fuel fPairs declaredNetIds indexed []

/-- Shared zero-axiom preservation of `NoDupIdx` across `List.reverseAux` (`0` axioms). -/
theorem noDupIdx_reverseAux : ∀ (xs acc : List IndexedBlindPrim),
    NoDupIdx xs → NoDupIdx acc → DisjointIdx xs acc → NoDupIdx (List.reverseAux xs acc)
  | [], _, _, hAcc, _ => hAcc
  | x :: xs, acc, .cons hxNotXs hNdXs, hNdAcc, hDisj =>
    noDupIdx_reverseAux xs (x :: acc) hNdXs
      (NoDupIdx.cons (fun y hy => hDisj x (.head xs) y hy) hNdAcc)
      (fun u hu y hy =>
        match hy with
        | .head _ => fun hEq => hxNotXs u hu hEq.symm
        | .tail _ hyA => hDisj u (.tail x hu) y hyA)

/-- Shared zero-axiom uniqueness of primitive indices produced by `indexBlindPrimsGo` (`0` axioms). -/
theorem indexBlindPrimsGo_noDupIdx : ∀ (i : Nat) (ps : List BlindCuPrim) (acc : List IndexedBlindPrim),
    NoDupIdx acc →
    (∀ y, y ∈ acc → Nat.ble (y.idx + 1) i = true) →
    NoDupIdx (indexBlindPrimsGo i ps acc)
  | _, [], acc, hNdAcc, _ =>
    noDupIdx_reverseAux acc [] hNdAcc NoDupIdx.nil (fun _ _ _ hNil => nomatch hNil)
  | i, p :: ps, acc, hNdAcc, hLt => by
    have natBleRefl : ∀ (n : Nat), Nat.ble n n = true := by
      intro n; induction n with | zero => rfl | succ _ ih => exact ih
    have natBleSucc : ∀ (n : Nat), Nat.ble n (n + 1) = true := by
      intro n; induction n with | zero => rfl | succ _ ih => exact ih
    have natSuccBleSelfFalse : ∀ (n : Nat), Nat.ble (n + 1) n = false := by
      intro n; induction n with | zero => rfl | succ _ ih => exact ih
    have natBleTrans : ∀ (x y z : Nat), Nat.ble x y = true → Nat.ble y z = true → Nat.ble x z = true := by
      intro x; induction x with
      | zero => intro _ z _ _; cases z <;> rfl
      | succ _ ih =>
        intro y z h1 h2; cases y with
        | zero => exact nomatch h1
        | succ y0 => cases z with | zero => exact nomatch h2 | succ z0 => exact ih y0 z0 h1 h2
    have mkIdxEq : ∀ (j : Nat) (q : BlindCuPrim), (mkIndexedBlindPrim j q).idx = j := by
      intro j q; cases q <;> rfl
    dsimp only [indexBlindPrimsGo]
    have hNewNotAcc : ∀ y, y ∈ acc → (mkIndexedBlindPrim i p).idx ≠ y.idx := by
      intro y hy hEq
      rw [mkIdxEq i p] at hEq
      have hBound := hLt y hy
      rw [← hEq, natSuccBleSelfFalse i] at hBound
      exact nomatch hBound
    have hLtNext : ∀ y, y ∈ mkIndexedBlindPrim i p :: acc → Nat.ble (y.idx + 1) (i + 1) = true := by
      intro y hy
      cases hy with
      | head _ => rw [mkIdxEq i p]; exact natBleRefl i
      | tail _ hyA => exact natBleTrans (y.idx + 1) i (i + 1) (hLt y hyA) (natBleSucc i)
    exact indexBlindPrimsGo_noDupIdx (i + 1) ps (mkIndexedBlindPrim i p :: acc)
      (NoDupIdx.cons hNewNotAcc hNdAcc) hLtNext

/-- **Theorem TKP-LVS3 (`progressive_quotient_blind_lvs_certifies_pin_partition_lvs`)**:
    Soundness and connected-component quotient invariance of `checkProgressiveQuotientBlindLvsBool`:
    progressive excision of closed 3D copper connected components across `declaredNetIds` preserves
    every subsequent net's reachable primitive index set identically, certifying full-pool
    `checkBlindPinPartitionLvsBool blindPrims declaredNetIds pinNetPairs = true` in a single pass
    (`0` axioms). -/
theorem progressive_quotient_blind_lvs_certifies_pin_partition_lvs
    (blindPrims : List BlindCuPrim)
    (declaredNetIds : List Nat)
    (pinNetPairs : List (Nat × Nat))
    (hProg : checkProgressiveQuotientBlindLvsBool blindPrims declaredNetIds pinNetPairs = true) :
    checkBlindPinPartitionLvsBool blindPrims declaredNetIds pinNetPairs = true := by
  have forceNatKEq : ∀ {γ : Type} (n : Nat) (k : Nat → γ), forceNatK n k = k n :=
    fun n _ => by cases n <;> rfl
  have forceBoolKEq : ∀ {γ : Type} (b : Bool) (k : Bool → γ), forceBoolK b k = k b :=
    fun b _ => by cases b <;> rfl
  have forceIntKEq : ∀ {γ : Type} (z : Int) (k : Int → γ), forceIntK z k = k z :=
    fun z _ => by cases z with | ofNat m => cases m <;> rfl | negSucc m => cases m <;> rfl
  have forceBoxKEq : ∀ {γ : Type} (bx : Box2DUm) (k : Box2DUm → γ), forceBoxK bx k = k bx := by
    intro _ bx _
    cases bx
    dsimp only [forceBoxK]
    rw [forceIntKEq, forceIntKEq, forceIntKEq, forceIntKEq]
  have forceListRevOptEq : ∀ {α : Type} (fElem : α → (α → Option α) → Option α)
      (_ : ∀ x, fElem x Option.some = some x) (xs acc : List α),
      forceListRevOpt fElem xs acc = some (List.reverseAux xs acc) :=
    fun fElem hf xs acc => forceListRevOpt_eq_some_reverseAux fElem hf xs acc
  have revAuxRevAuxNil : ∀ {α : Type} (xs acc : List α),
      List.reverseAux (List.reverseAux xs acc) [] = List.reverseAux acc xs := by
    intro _ xs; induction xs with
    | nil => intro _; rfl
    | cons x xs ih => intro acc; exact ih (x :: acc)
  have forceListKBoxEq : ∀ {γ : Type} (xs : List Box2DUm) (k : List Box2DUm → γ),
      forceListK forceBoxK xs k = k xs := by
    intro _ xs _
    dsimp only [forceListK]
    rw [forceListRevOptEq (fun x kx => forceBoxK x kx) (fun x => forceBoxKEq x Option.some) xs []]
    dsimp only
    rw [forceListRevOptEq (fun y ky => ky y) (fun _ => rfl) (List.reverseAux xs []) []]
    dsimp only
    rw [revAuxRevAuxNil xs []]
    rfl
  have forceBlindPrimKEq : ∀ {γ : Type} (p : BlindCuPrim) (k : BlindCuPrim → γ),
      forceBlindPrimK p k = k p := by
    intro _ p _
    cases p with
    | topCuRect _ => dsimp only [forceBlindPrimK]; rw [forceBoxKEq]
    | botCuRect _ => dsimp only [forceBlindPrimK]; rw [forceBoxKEq]
    | platedBarrel _ _ => dsimp only [forceBlindPrimK]; rw [forceBoxKEq, forceBoxKEq]
    | excisedBotPlane _ _ => dsimp only [forceBlindPrimK]; rw [forceBoxKEq, forceListKBoxEq]
  have forceIndexedPrimKEq : ∀ {γ : Type} (ip : IndexedBlindPrim) (k : IndexedBlindPrim → γ),
      forceIndexedPrimK ip k = k ip := by
    intro _ ip _
    cases ip
    dsimp only [forceIndexedPrimK]
    rw [forceNatKEq, forceIntKEq, forceIntKEq, forceIntKEq, forceIntKEq,
        forceBoolKEq, forceBoolKEq, forceBlindPrimKEq]
  have natEqOfBeq : ∀ (a b : Nat), (a == b) = true → a = b := fun _ _ h => of_decide_eq_true h
  let rec noDupIdxUnique : ∀ (xs : List IndexedBlindPrim),
      NoDupIdx xs → ∀ (a b : IndexedBlindPrim),
        a ∈ xs → b ∈ xs → a.idx = b.idx → a = b
    | [], _, _, _, ha, _, _ => nomatch ha
    | _ :: rest, .cons hxNot hNd, a, b, ha, hb, hIdx => by
      cases ha with
      | head _ =>
        cases hb with
        | head _ => rfl
        | tail _ hbRest => exact False.elim (hxNot b hbRest hIdx)
      | tail _ haRest =>
        cases hb with
        | head _ => exact False.elim (hxNot a haRest hIdx.symm)
        | tail _ hbRest => exact noDupIdxUnique rest hNd a b haRest hbRest hIdx
  have natElemImpMem : ∀ (k : Nat) (xs : List Nat), List.elem k xs = true → k ∈ xs := by
    intro k xs; induction xs with
    | nil => intro h; exact nomatch h
    | cons a rest ih =>
      intro h; dsimp only [List.elem] at h
      cases hka : (k == a) with
      | true => rw [natEqOfBeq k a hka]; exact .head rest
      | false => rw [hka] at h; exact .tail a (ih h)
  have elemTrueOfMem : ∀ (k : Nat) (ys : List Nat) (y : Nat),
      y ∈ ys → (k == y) = true → List.elem k ys = true := by
    intro k ys; induction ys with
    | nil => intro _ hMem _; exact nomatch hMem
    | cons b rest ih =>
      intro y hMem hEqB; dsimp only [List.elem]
      cases hMem with
      | head _ => rw [hEqB]
      | tail _ htl =>
        have hRest := ih y htl hEqB
        cases (k == b) with
        | true => rfl
        | false => exact hRest
  have elemMonoSub : ∀ (k : Nat) (xs ys : List Nat),
      (∀ x, x ∈ xs → x ∈ ys) → List.elem k xs = true → List.elem k ys = true := by
    intro k xs; induction xs with
    | nil => intro _ _ h; exact nomatch h
    | cons a rest ih =>
      intro ys hS hEl; dsimp only [List.elem] at hEl
      cases hka : (k == a) with
      | true => exact elemTrueOfMem k ys a (hS a (.head rest)) hka
      | false => rw [hka] at hEl; exact ih ys (fun x hx => hS x (.tail a hx)) hEl
  have memRevAuxIff : ∀ (xs acc : List Nat) (k : Nat),
      k ∈ List.reverseAux xs acc ↔ (k ∈ xs ∨ k ∈ acc) := by
    intro xs; induction xs with
    | nil =>
      intro _ _; exact ⟨fun h => Or.inr h, fun h => match h with | .inl hn => nomatch hn | .inr ha => ha⟩
    | cons a rest ih =>
      intro acc k; exact ⟨
        fun h => match (ih (a :: acc) k).1 h with
          | .inl hR => Or.inl (.tail a hR)
          | .inr (.head _) => Or.inl (.head rest)
          | .inr (.tail _ hA) => Or.inr hA,
        fun h => match h with
          | .inl (.head _) => (ih (k :: acc) k).2 (Or.inr (.head acc))
          | .inl (.tail _ hR) => (ih (a :: acc) k).2 (Or.inl hR)
          | .inr hA => (ih (a :: acc) k).2 (Or.inr (.tail a hA))⟩
  have listAllCongr : ∀ {α : Type} (f g : α → Bool) (xs : List α),
      (∀ x, x ∈ xs → f x = g x) → xs.all f = xs.all g := by
    intro _ f g xs; induction xs with
    | nil => intro _; rfl
    | cons a rest ih =>
      intro hfg; dsimp only [List.all]
      rw [hfg a (.head rest), ih (fun x hx => hfg x (.tail a hx))]
  unfold checkProgressiveQuotientBlindLvsBool at hProg
  dsimp only [checkBlindPinPartitionLvsBool]
  cases hIdxOpt : forceListRevOpt (fun x kx => forceIndexedPrimK x kx) (indexBlindPrimsGo 0 blindPrims []) [] with
  | none => rw [hIdxOpt] at hProg; exact nomatch hProg
  | some indexed =>
    rw [hIdxOpt] at hProg
    dsimp only at hProg ⊢
    have hIdxEq : indexed = List.reverseAux (indexBlindPrimsGo 0 blindPrims []) [] := by
      have hKnown := forceListRevOptEq (fun x kx => forceIndexedPrimK x kx)
        (fun x => forceIndexedPrimKEq x Option.some) (indexBlindPrimsGo 0 blindPrims []) []
      rw [hIdxOpt] at hKnown
      exact Option.some.inj hKnown
    have hFullNoDup : NoDupIdx indexed := by
      rw [hIdxEq]
      exact noDupIdx_reverseAux (indexBlindPrimsGo 0 blindPrims []) []
        (indexBlindPrimsGo_noDupIdx 0 blindPrims [] NoDupIdx.nil (fun _ hn => nomatch hn))
        NoDupIdx.nil (fun _ _ _ hn => nomatch hn)
    cases hPairsOpt : forceListRevOpt (fun x kx => forceNatPairK x kx) pinNetPairs [] with
    | none => rw [hPairsOpt] at hProg; exact nomatch hProg
    | some fPairs =>
      rw [hPairsOpt] at hProg
      dsimp only at hProg ⊢
      rw [forceNatKEq] at hProg ⊢
      let fuel := listLenTR 1 blindPrims
      let rec goNets : ∀ (nets : List Nat) (curPool : List IndexedBlindPrim) (seenNets : List Nat),
          (∀ p, p ∈ curPool → p ∈ indexed) →
          NoDupIdx curPool →
          (∀ p, p ∈ curPool → ∀ q, q ∈ indexed → indexedPrimTouchesBool p q = true → q ∈ curPool) →
          (∀ s, s ∈ seenNets → checkSingleNetBlindLvsBool fuel indexed fPairs s = true) →
          checkProgressiveQuotientNetsGo fuel fPairs nets curPool seenNets = true →
          nets.all (checkSingleNetBlindLvsBool fuel indexed fPairs) = true
        | [], _, _, _, _, _, _, _ => rfl
        | nid :: restNets, curPool, seenNets, hSub, hNdCur, hClopen, hSeen, hGo => by
          unfold checkProgressiveQuotientNetsGo at hGo
          cases hSeenB : seenNets.contains nid with
          | true =>
            rw [hSeenB] at hGo
            have hNidOk : checkSingleNetBlindLvsBool fuel indexed fPairs nid = true :=
              hSeen nid (natElemImpMem nid seenNets hSeenB)
            have hRestOk := goNets restNets curPool seenNets hSub hNdCur hClopen hSeen hGo
            unfold List.all
            rw [hNidOk, hRestOk]
            rfl
          | false =>
            rw [hSeenB] at hGo
            cases hPins : (fPairs.filter (fun pn => pn.2 == nid)).map (·.1) with
            | nil =>
              rw [hPins] at hGo
              have hNidOk : checkSingleNetBlindLvsBool fuel indexed fPairs nid = true := by
                dsimp only [checkSingleNetBlindLvsBool]; rw [hPins]
              have hSeenNext : ∀ s, s ∈ nid :: seenNets →
                  checkSingleNetBlindLvsBool fuel indexed fPairs s = true := by
                intro s hs
                cases hs with
                | head _ => exact hNidOk
                | tail _ htl => exact hSeen s htl
              have hRestOk := goNets restNets curPool (nid :: seenNets) hSub hNdCur hClopen hSeenNext hGo
              unfold List.all
              rw [hNidOk, hRestOk]
              rfl
            | cons rootPin restNetPins =>
              rw [hPins] at hGo
              dsimp only at hGo
              cases hExt : extractRootAndUnreachedGo rootPin curPool none [] with
              | mk foundOpt curUnreached =>
                rw [hExt] at hGo
                cases foundOpt with
                | none => exact nomatch hGo
                | some rootItem =>
                  dsimp only at hGo
                  cases hBfs : expandQuotientBlindBfs fuel [rootItem] [rootItem] curUnreached with
                  | none => rw [hBfs] at hGo; exact nomatch hGo
                  | some bfsPair =>
                    rw [hBfs] at hGo
                    cases bfsPair with
                    | mk reachedPrims nextPool =>
                      dsimp only at hGo
                      cases hForceIds : forceListRevOpt (fun x kx => forceNatK x kx)
                          (reachedPrims.map (·.idx)) [] with
                      | none => rw [hForceIds] at hGo; exact nomatch hGo
                      | some reachedIds =>
                        rw [hForceIds] at hGo
                        dsimp only at hGo
                        cases hPinGate : (restNetPins.all (fun p => reachedIds.contains p) &&
                            fPairs.all (fun pn => (pn.2 == nid) || !(reachedIds.contains pn.1))) with
                        | false => rw [hPinGate] at hGo; exact nomatch hGo
                        | true =>
                          rw [hPinGate] at hGo
                          rcases (extractRootAndUnreachedGo_spec rootPin curPool []
                            hNdCur NoDupIdx.nil (fun _ _ _ hn => nomatch hn)
                            (fun _ hn => nomatch hn)).1 rootItem curUnreached hExt with
                            ⟨hRootCur, hRootIdx, hCurUnrMem, hNdCurUnr⟩
                          rcases (extractRootAndUnreachedGo_spec rootPin indexed []
                            hFullNoDup NoDupIdx.nil (fun _ _ _ hn => nomatch hn)
                            (fun _ hn => nomatch hn)).2 rootItem (hSub rootItem hRootCur) hRootIdx with
                            ⟨fullUnreached, hFullExt, hFullUnrMem⟩
                          have hRootFrontCur : ∀ p, p ∈ [rootItem] → p ∈ curPool := by
                            intro p hp
                            cases hp with
                            | head _ => exact hRootCur
                            | tail _ hn => exact nomatch hn
                          have hInitIdsEq : ∀ k, k ∈ [rootItem].map (·.idx) ↔ k ∈ [rootPin] := by
                            intro k
                            change (k ∈ [rootItem.idx]) ↔ (k ∈ [rootPin])
                            rw [hRootIdx]
                          have hFullUnrSub : ∀ q, q ∈ fullUnreached → q ∈ indexed := by
                            intro q hq
                            cases (hFullUnrMem q).1 hq with
                            | inl h => exact h.1
                            | inr hn => exact nomatch hn
                          have hUnrRestrict : ∀ q, q ∈ curUnreached ↔ (q ∈ fullUnreached ∧ q ∈ curPool) := by
                            intro q
                            refine ⟨fun hq => ?_, fun hq => ?_⟩
                            · cases (hCurUnrMem q).1 hq with
                              | inl h =>
                                exact ⟨(hFullUnrMem q).2 (Or.inl ⟨hSub q h.1, h.2⟩), h.1⟩
                              | inr hn => exact nomatch hn
                            · rcases hq with ⟨hqF, hqC⟩
                              cases (hFullUnrMem q).1 hqF with
                              | inl h => exact (hCurUnrMem q).2 (Or.inl ⟨hqC, h.2⟩)
                              | inr hn => exact nomatch hn
                          have hRawMemEq := quotientBfs_matches_fullShrinkBfs indexed curPool hClopen
                            fuel [rootItem] [rootItem] curUnreached
                            [rootPin] [rootItem] fullUnreached
                            reachedPrims nextPool hBfs
                            (fun _ => Iff.rfl) hRootFrontCur hInitIdsEq hFullUnrSub hUnrRestrict
                          let fullRaw := expandFastBlindShrinkBfs fuel [rootPin] [rootItem] fullUnreached
                          let fullReached := List.reverseAux fullRaw []
                          have hReachedIdsEq : reachedIds = List.reverseAux (reachedPrims.map (·.idx)) [] := by
                            have hKnown := forceListRevOptEq (fun x kx => forceNatK x kx)
                              (fun x => forceNatKEq x Option.some) (reachedPrims.map (·.idx)) []
                            rw [hForceIds] at hKnown
                            exact Option.some.inj hKnown
                          have hFinalMemEq : ∀ k, k ∈ reachedIds ↔ k ∈ fullReached := by
                            intro k
                            rw [hReachedIdsEq]
                            refine ⟨fun hk => ?_, fun hk => ?_⟩
                            · cases (memRevAuxIff (reachedPrims.map (·.idx)) [] k).1 hk with
                              | inl hkM =>
                                exact (memRevAuxIff fullRaw [] k).2 (Or.inl ((hRawMemEq k).1 hkM))
                              | inr hn => exact nomatch hn
                            · cases (memRevAuxIff fullRaw [] k).1 hk with
                              | inl hkF =>
                                exact (memRevAuxIff (reachedPrims.map (·.idx)) [] k).2
                                  (Or.inl ((hRawMemEq k).2 hkF))
                              | inr hn => exact nomatch hn
                          have hContainsEq : ∀ k, reachedIds.contains k = fullReached.contains k := by
                            intro k
                            change List.elem k reachedIds = List.elem k fullReached
                            cases hL : List.elem k reachedIds with
                            | true =>
                              exact (elemMonoSub k reachedIds fullReached
                                (fun x hx => (hFinalMemEq x).1 hx) hL).symm
                            | false =>
                              cases hR : List.elem k fullReached with
                              | false => rfl
                              | true =>
                                have hImp := elemMonoSub k fullReached reachedIds
                                  (fun x hx => (hFinalMemEq x).2 hx) hR
                                rw [hL] at hImp
                                exact nomatch hImp
                          have hNidOk : checkSingleNetBlindLvsBool fuel indexed fPairs nid = true := by
                            dsimp only [checkSingleNetBlindLvsBool]
                            rw [hPins]
                            dsimp only
                            rw [hFullExt]
                            dsimp only
                            rw [forceListRevOptEq (fun x kx => forceNatK x kx)
                                  (fun x => forceNatKEq x Option.some) fullRaw []]
                            dsimp only
                            have hAll1 : restNetPins.all (fun p => fullReached.contains p) =
                                restNetPins.all (fun p => reachedIds.contains p) :=
                              listAllCongr
                                (fun p => fullReached.contains p)
                                (fun p => reachedIds.contains p)
                                restNetPins (fun p _ => (hContainsEq p).symm)
                            have hAll2 : fPairs.all (fun pn => (pn.2 == nid) || !(fullReached.contains pn.1)) =
                                fPairs.all (fun pn => (pn.2 == nid) || !(reachedIds.contains pn.1)) :=
                              listAllCongr
                                (fun pn => (pn.2 == nid) || !(fullReached.contains pn.1))
                                (fun pn => (pn.2 == nid) || !(reachedIds.contains pn.1))
                                fPairs (fun pn _ => congrArg (fun b => (pn.2 == nid) || !b) (hContainsEq pn.1).symm)
                            rw [hAll1, hAll2]
                            exact hPinGate
                          have hInvClosed := quotientBfs_closed_component_invariant
                            fuel [rootItem] [rootItem] curUnreached reachedPrims nextPool
                            hBfs (fun _ hp => Or.inr hp)
                          have hSubNext : ∀ p, p ∈ nextPool → p ∈ indexed := by
                            intro p hp
                            exact ((hUnrRestrict p).1 (hInvClosed.2.2.1 p hp)).2 |> hSub p
                          have hNdNext : NoDupIdx nextPool := hInvClosed.2.2.2 hNdCurUnr
                          have hClopenNext : ∀ p, p ∈ nextPool → ∀ q, q ∈ indexed →
                              indexedPrimTouchesBool p q = true → q ∈ nextPool := by
                            intro p hpNext q hqIdx hTouch
                            have hpCur : p ∈ curPool := ((hUnrRestrict p).1 (hInvClosed.2.2.1 p hpNext)).2
                            have hqCur : q ∈ curPool := hClopen p hpCur q hqIdx hTouch
                            have hqRootOrUnr : q ∈ [rootItem] ∨ q ∈ curUnreached := by
                              cases Nat.decEq q.idx rootPin with
                              | isTrue hqEq =>
                                have hqEqRoot : q = rootItem :=
                                  noDupIdxUnique curPool hNdCur q rootItem hqCur hRootCur
                                    (hqEq.trans hRootIdx.symm)
                                rw [hqEqRoot]
                                exact Or.inl (.head [])
                              | isFalse hqNe =>
                                exact Or.inr ((hCurUnrMem q).2 (Or.inl ⟨hqCur, hqNe⟩))
                            cases (hInvClosed.2.1 q).2 hqRootOrUnr with
                            | inr hqNext => exact hqNext
                            | inl hqReached =>
                              have hDisjQP : indexedPrimTouchesBool q p = false :=
                                hInvClosed.1 q hqReached p hpNext
                              rw [indexedPrimTouchesBool_symm q p] at hDisjQP
                              rw [hDisjQP] at hTouch
                              exact nomatch hTouch
                          have hSeenNext : ∀ s, s ∈ nid :: seenNets →
                              checkSingleNetBlindLvsBool fuel indexed fPairs s = true := by
                            intro s hs
                            cases hs with
                            | head _ => exact hNidOk
                            | tail _ htl => exact hSeen s htl
                          have hRestOk := goNets restNets nextPool (nid :: seenNets)
                            hSubNext hNdNext hClopenNext hSeenNext hGo
                          unfold List.all
                          rw [hNidOk, hRestOk]
                          rfl
      exact goNets declaredNetIds indexed []
        (fun _ h => h) hFullNoDup (fun _ _ _ hq _ => hq) (fun _ hn => nomatch hn) hProg

end TurnkeyPcba

end AxiomaticCircuits
