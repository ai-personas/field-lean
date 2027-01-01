import FieldLean.Hardware.TurnkeyPcbaLayoutGeometry

set_option autoImplicit false

/-!
# Turnkey PCBA Fast Multi-Layer DRC, Tag-Blind 3D Copper LVS & Physical Fab E-Category

Continuation of `TurnkeyPcbaLayoutGeometry` (`0` axioms): fast multi-layer IPC copper DRC,
tag-blind 3D excised-pour copper LVS, stitched physical board E-category (`PcbaPhysicalFabECat`),
and end-to-end 4-family requirement-to-routed-board soundness theorems.
-/

namespace AxiomaticCircuits

namespace TurnkeyPcba

/-! ## Part 5: Fast Constructive Multi-Layer DRC & Tag-Blind 3D Copper LVS Checker -/

/-- Lower a `RoutedPcbaBoard` into its ordered list of `TaggedCuPrim`s, where indices
    `0 .. worldPads.length - 1` correspond 1-to-1 with `board.worldPads`! -/
def boardToTaggedCuPrims (b : RoutedPcbaBoard) : List TaggedCuPrim :=
  let padPrims : List TaggedCuPrim :=
    b.worldPads.map fun p =>
      let bx := worldPadBox p 0
      match p.layerKind with
      | .topSmd    => { netId := p.netId, prim := .topCuRect bx }
      | .botSmd    => { netId := p.netId, prim := .botCuRect bx }
      | .thtPlated => { netId := p.netId, prim := .platedBarrel bx bx }
      | .npthMech  => { netId := p.netId, prim := .topCuRect bx }
  let tracePrims : List TaggedCuPrim :=
    b.traces.map fun t =>
      let bx := traceSegBox t 0
      match t.layer with
      | .topCu => { netId := t.netId, prim := .topCuRect bx }
      | .botCu => { netId := t.netId, prim := .botCuRect bx }
  let viaPrims : List TaggedCuPrim :=
    b.vias.map fun v =>
      let bx := viaPadBox v 0
      { netId := v.netId, prim := .platedBarrel bx bx }
  let pourPrim : TaggedCuPrim :=
    { netId := b.gndPour.netId
      prim  := .excisedBotPlane b.gndPour.pourBox b.gndPour.antipadBoxes }
  padPrims ++ tracePrims ++ viaPrims ++ [pourPrim]

private def revAuxStep {α : Type} : Nat → List α → List α → StrictPair (List α) (List α)
  | 0, xs, acc => .ok xs acc
  | _ + 1, [], acc => .ok [] acc
  | n + 1, x :: xs, acc => revAuxStep n xs (x :: acc)

private def revAuxChunks {α : Type} : Nat → List α → List α → List α
  | 0, xs, acc => List.reverseAux xs acc
  | k + 1, xs, acc =>
    match xs with
    | [] => acc
    | _ :: _ =>
      match revAuxStep 16 xs acc with
      | .err => List.reverseAux xs acc
      | .ok rem acc' => revAuxChunks k rem acc'

/-- Stride-16 chunked `List.reverseAux` (`≤ 32` consecutive `whnf` unfolds per chunk, `0` axioms). -/
def revAuxChunk16 {α : Type} (xs acc : List α) : List α :=
  revAuxChunks 256 xs acc

theorem revAuxChunk16_eq_reverseAux {α : Type} (xs acc : List α) :
    revAuxChunk16 xs acc = List.reverseAux xs acc := by
  have hStep : ∀ (n : Nat) (ls ac : List α),
      match revAuxStep n ls ac with
      | .err => False
      | .ok rem ac' => List.reverseAux rem ac' = List.reverseAux ls ac := by
    intro n; induction n with
    | zero => intro _ _; rfl
    | succ n0 ih =>
      intro ls ac; cases ls with
      | nil => rfl
      | cons a r => exact ih r (a :: ac)
  have hChunks : ∀ (k : Nat) (ls ac : List α), revAuxChunks k ls ac = List.reverseAux ls ac := by
    intro k; induction k with
    | zero => intro _ _; rfl
    | succ k0 ih =>
      intro ls ac; cases ls with
      | nil => rfl
      | cons a r =>
        dsimp only [revAuxChunks]
        have hS := hStep 16 (a :: r) ac
        cases hEq : revAuxStep 16 (a :: r) ac with
        | err => rfl
        | ok rem ac' =>
          rw [hEq] at hS; dsimp only at hS ⊢
          rw [ih rem ac', hS]
  exact hChunks 256 xs acc

def mergeAscByKeyPlain {α : Type} (key : α → Int) :
    Nat → List α → List α → List α → List α
  | 0, xs, ys, acc => List.reverseAux acc (xs ++ ys)
  | _ + 1, [], ys, acc => List.reverseAux acc ys
  | _ + 1, x :: xs, [], acc => List.reverseAux acc (x :: xs)
  | fuel + 1, x :: xs, y :: ys, acc =>
    if intLeBool (key x) (key y) then mergeAscByKeyPlain key fuel xs (y :: ys) (x :: acc)
    else mergeAscByKeyPlain key fuel (x :: xs) ys (y :: acc)

private def mergeAscStep {α : Type} (key : α → Int) :
    Nat → Nat → List α → List α → List α → StrictQuad Nat (List α) (List α) (List α)
  | 0, fuel, xs, ys, acc => .ok fuel xs ys acc
  | _ + 1, 0, xs, ys, acc => .ok 0 xs ys acc
  | _ + 1, fuel + 1, [], ys, acc => .ok (fuel + 1) [] ys acc
  | _ + 1, fuel + 1, x :: xs, [], acc => .ok (fuel + 1) (x :: xs) [] acc
  | n + 1, fuel + 1, x :: xs, y :: ys, acc =>
    if intLeBool (key x) (key y) then mergeAscStep key n fuel xs (y :: ys) (x :: acc)
    else mergeAscStep key n fuel (x :: xs) ys (y :: acc)

private def mergeAscChunks {α : Type} (key : α → Int) :
    Nat → Nat → List α → List α → List α → List α
  | 0, fuel, xs, ys, acc => mergeAscByKeyPlain key fuel xs ys acc
  | _ + 1, 0, xs, ys, acc => revAuxChunk16 acc (xs ++ ys)
  | _ + 1, _ + 1, [], ys, acc => revAuxChunk16 acc ys
  | _ + 1, _ + 1, x :: xs, [], acc => revAuxChunk16 acc (x :: xs)
  | k + 1, fuel + 1, x :: xs, y :: ys, acc =>
    match mergeAscStep key 16 (fuel + 1) (x :: xs) (y :: ys) acc with
    | .err => mergeAscByKeyPlain key (fuel + 1) (x :: xs) (y :: ys) acc
    | .ok f' xs' ys' acc' => mergeAscChunks key k f' xs' ys' acc'

/-- Stride-16 chunked ascending merge (`≤ 64` consecutive `whnf` unfolds per chunk, `0` axioms). -/
def mergeAscByKeyGo {α : Type} (key : α → Int) (fuel : Nat) (xs ys acc : List α) : List α :=
  mergeAscChunks key 256 fuel xs ys acc

theorem mergeAscByKeyGo_eq_plain {α : Type} (key : α → Int) (fuel : Nat) (xs ys acc : List α) :
    mergeAscByKeyGo key fuel xs ys acc = mergeAscByKeyPlain key fuel xs ys acc := by
  have hStep : ∀ (n f : Nat) (ls rs ac : List α),
      match mergeAscStep key n f ls rs ac with
      | .err => False
      | .ok f' ls' rs' ac' =>
        mergeAscByKeyPlain key f' ls' rs' ac' = mergeAscByKeyPlain key f ls rs ac := by
    intro n; induction n with
    | zero => intro _ _ _ _; rfl
    | succ n0 ih =>
      intro f ls rs ac
      cases f with
      | zero => rfl
      | succ f0 =>
        cases ls with
        | nil => rfl
        | cons x lRest =>
          cases rs with
          | nil => rfl
          | cons y rRest =>
            dsimp only [mergeAscStep, mergeAscByKeyPlain]
            cases hCmp : intLeBool (key x) (key y) with
            | true => rw [if_pos rfl, if_pos rfl]; exact ih f0 lRest (y :: rRest) (x :: ac)
            | false => rw [if_neg Bool.noConfusion, if_neg Bool.noConfusion]; exact ih f0 (x :: lRest) rRest (y :: ac)
  have hChunks : ∀ (k f : Nat) (ls rs ac : List α),
      mergeAscChunks key k f ls rs ac = mergeAscByKeyPlain key f ls rs ac := by
    intro k; induction k with
    | zero => intro _ _ _ _; rfl
    | succ k0 ih =>
      intro f ls rs ac
      cases f with
      | zero => exact revAuxChunk16_eq_reverseAux ac (ls ++ rs)
      | succ f0 =>
        cases ls with
        | nil => exact revAuxChunk16_eq_reverseAux ac rs
        | cons x lRest =>
          cases rs with
          | nil => exact revAuxChunk16_eq_reverseAux ac (x :: lRest)
          | cons y rRest =>
            dsimp only [mergeAscChunks]
            have hS := hStep 16 (f0 + 1) (x :: lRest) (y :: rRest) ac
            cases hEq : mergeAscStep key 16 (f0 + 1) (x :: lRest) (y :: rRest) ac with
            | err => rfl
            | ok f' ls' rs' ac' =>
              rw [hEq] at hS; dsimp only at hS ⊢
              rw [ih f' ls' rs' ac', hS]
  exact hChunks 256 fuel xs ys acc

def mergePassByKeyPlain {α : Type} (key : α → Int) (pairFuel : Nat) :
    List (List α) → List (List α) → List (List α)
  | [], acc => List.reverseAux acc []
  | [c], acc => List.reverseAux (c :: acc) []
  | c1 :: c2 :: rest, acc =>
    mergePassByKeyPlain key pairFuel rest (mergeAscByKeyPlain key pairFuel c1 c2 [] :: acc)

private def mergePassStep {α : Type} (key : α → Int) (pairFuel : Nat) :
    Nat → List (List α) → List (List α) → StrictPair (List (List α)) (List (List α))
  | 0, cs, acc => .ok cs acc
  | _ + 1, [], acc => .ok [] acc
  | _ + 1, [c], acc => .ok [c] acc
  | n + 1, c1 :: c2 :: rest, acc =>
    mergePassStep key pairFuel n rest (mergeAscByKeyGo key pairFuel c1 c2 [] :: acc)

private def mergePassChunks {α : Type} (key : α → Int) (pairFuel : Nat) :
    Nat → List (List α) → List (List α) → List (List α)
  | 0, cs, acc => mergePassByKeyPlain key pairFuel cs acc
  | _ + 1, [], acc => revAuxChunk16 acc []
  | _ + 1, [c], acc => revAuxChunk16 (c :: acc) []
  | k + 1, c1 :: c2 :: rest, acc =>
    match mergePassStep key pairFuel 16 (c1 :: c2 :: rest) acc with
    | .err => mergePassByKeyPlain key pairFuel (c1 :: c2 :: rest) acc
    | .ok rem acc' => mergePassChunks key pairFuel k rem acc'

/-- Stride-16 chunked pairwise merge pass (`≤ 48` consecutive `whnf` unfolds per chunk, `0` axioms). -/
def mergePassByKeyGo {α : Type} (key : α → Int) (pairFuel : Nat)
    (cs acc : List (List α)) : List (List α) :=
  mergePassChunks key pairFuel 256 cs acc

theorem mergePassByKeyGo_eq_plain {α : Type} (key : α → Int) (pairFuel : Nat)
    (cs acc : List (List α)) :
    mergePassByKeyGo key pairFuel cs acc = mergePassByKeyPlain key pairFuel cs acc := by
  have hStep : ∀ (n : Nat) (ls ac : List (List α)),
      match mergePassStep key pairFuel n ls ac with
      | .err => False
      | .ok rem ac' =>
        mergePassByKeyPlain key pairFuel rem ac' = mergePassByKeyPlain key pairFuel ls ac := by
    intro n; induction n with
    | zero => intro _ _; rfl
    | succ n0 ih =>
      intro ls ac
      cases ls with
      | nil => rfl
      | cons c1 r1 =>
        cases r1 with
        | nil => rfl
        | cons c2 rest =>
          dsimp only [mergePassStep, mergePassByKeyPlain]
          rw [mergeAscByKeyGo_eq_plain]
          exact ih rest (mergeAscByKeyPlain key pairFuel c1 c2 [] :: ac)
  have hChunks : ∀ (k : Nat) (ls ac : List (List α)),
      mergePassChunks key pairFuel k ls ac = mergePassByKeyPlain key pairFuel ls ac := by
    intro k; induction k with
    | zero => intro _ _; rfl
    | succ k0 ih =>
      intro ls ac
      cases ls with
      | nil => exact revAuxChunk16_eq_reverseAux ac []
      | cons c1 r1 =>
        cases r1 with
        | nil => exact revAuxChunk16_eq_reverseAux (c1 :: ac) []
        | cons c2 rest =>
          dsimp only [mergePassChunks]
          have hS := hStep 16 (c1 :: c2 :: rest) ac
          cases hEq : mergePassStep key pairFuel 16 (c1 :: c2 :: rest) ac with
          | err => rfl
          | ok rem ac' =>
            rw [hEq] at hS; dsimp only at hS ⊢
            rw [ih rem ac', hS]
  exact hChunks 256 cs acc

def mergeRoundsByKeyGo {α : Type} (key : α → Int) :
    Nat → Nat → List (List α) → List α
  | 0, _, chunks => chunks.foldr (· ++ ·) []
  | roundFuel + 1, pairFuel, chunks =>
    match chunks with
    | [] => []
    | [c] => c
    | c1 :: c2 :: rest =>
      mergeRoundsByKeyGo key roundFuel (pairFuel + pairFuel)
        (mergePassByKeyGo key pairFuel (c1 :: c2 :: rest) [])

private def listLenSortStep {α : Type} : Nat → Nat → List α → StrictPair Nat (List α)
  | 0, acc, xs => .ok acc xs
  | _ + 1, acc, [] => .ok acc []
  | n + 1, acc, _ :: xs => listLenSortStep n (acc + 1) xs

private def listLenSortPlain {α : Type} : Nat → List α → Nat
  | acc, [] => acc
  | acc, _ :: xs => listLenSortPlain (acc + 1) xs

private def listLenSortChunks {α : Type} : Nat → Nat → List α → Nat
  | 0, acc, xs => listLenSortPlain acc xs
  | k + 1, acc, xs =>
    match xs with
    | [] => acc
    | _ :: _ =>
      match listLenSortStep 16 acc xs with
      | .err => listLenSortPlain acc xs
      | .ok acc' rem => listLenSortChunks k acc' rem

def listLenSortTR {α : Type} (acc : Nat) (xs : List α) : Nat :=
  listLenSortChunks 256 acc xs

theorem listLenSortTR_eq_add_length {α : Type} (acc : Nat) (xs : List α) :
    listLenSortTR acc xs = acc + xs.length := by
  have hPlain : ∀ (a : Nat) (ls : List α), listLenSortPlain a ls = a + ls.length := by
    intro a ls; induction ls generalizing a with
    | nil => rfl
    | cons _ tl ih =>
      change listLenSortPlain (a + 1) tl = a + (tl.length + 1)
      rw [ih (a + 1), Nat.add_assoc, Nat.add_comm 1 tl.length, ← Nat.add_assoc]
  have hStep : ∀ (n a : Nat) (ls : List α),
      match listLenSortStep n a ls with
      | .err => False
      | .ok a' rem => a' + rem.length = a + ls.length := by
    intro n; induction n with
    | zero => intro _ _; rfl
    | succ n0 ih =>
      intro a ls; cases ls with
      | nil => rfl
      | cons _ tl =>
        dsimp only [listLenSortStep]
        have hRec := ih (a + 1) tl
        cases hEq : listLenSortStep n0 (a + 1) tl with
        | err => rw [hEq] at hRec; exact False.elim hRec
        | ok a' rem =>
          rw [hEq] at hRec; dsimp only at hRec ⊢
          rw [hRec, Nat.add_assoc, Nat.add_comm 1 tl.length, ← Nat.add_assoc]; rfl
  have hChunks : ∀ (k a : Nat) (ls : List α), listLenSortChunks k a ls = a + ls.length := by
    intro k; induction k with
    | zero => intro a ls; exact hPlain a ls
    | succ k0 ih =>
      intro a ls; cases ls with
      | nil => rfl
      | cons h tl =>
        dsimp only [listLenSortChunks]
        have hS := hStep 16 a (h :: tl)
        cases hEq : listLenSortStep 16 a (h :: tl) with
        | err => rw [hEq] at hS; exact False.elim hS
        | ok a' rem =>
          rw [hEq] at hS; dsimp only at hS ⊢
          rw [ih a' rem, hS]
  exact hChunks 256 acc xs

def fastMergeSortByX1 {α : Type} (key : α → Int) (xs : List α) : List α :=
  mergeRoundsByKeyGo key (listLenSortTR 0 xs) 2 (xs.map fun x => [x])

def sortBoxesAscByX1Go (xs _ : List Box2DUm) : List Box2DUm :=
  fastMergeSortByX1 (·.x1) xs

def sortedAntipadsContainBool (b : Box2DUm) : List Box2DUm → Bool
  | [] => false
  | ap :: rest =>
    if intLtBool b.x1 ap.x1 then false
    else if boxContainedBool b ap then true
    else sortedAntipadsContainBool b rest

def fastPourTouchesBotFeatureBool (pourBox : Box2DUm) (sortedAps : List Box2DUm) (b : Box2DUm) : Bool :=
  !(boxDisjointBool pourBox b) && !(sortedAntipadsContainBool b sortedAps)

def fastBlindCuTouchesBool (p1 p2 : BlindCuPrim) : Bool :=
  match p1, p2 with
  | .topCuRect b1, .topCuRect b2 => !(boxDisjointBool b1 b2)
  | .topCuRect b1, .platedBarrel tb2 _ => !(boxDisjointBool b1 tb2)
  | .platedBarrel tb1 _, .topCuRect b2 => !(boxDisjointBool tb1 b2)
  | .botCuRect b1, .botCuRect b2 => !(boxDisjointBool b1 b2)
  | .botCuRect b1, .platedBarrel _ bb2 => !(boxDisjointBool b1 bb2)
  | .platedBarrel _ bb1, .botCuRect b2 => !(boxDisjointBool bb1 b2)
  | .platedBarrel tb1 bb1, .platedBarrel tb2 bb2 =>
    !(boxDisjointBool tb1 tb2) || !(boxDisjointBool bb1 bb2)
  | .botCuRect b1, .excisedBotPlane pb aps => fastPourTouchesBotFeatureBool pb aps b1
  | .excisedBotPlane pb aps, .botCuRect b2 => fastPourTouchesBotFeatureBool pb aps b2
  | .platedBarrel _ bb1, .excisedBotPlane pb aps => fastPourTouchesBotFeatureBool pb aps bb1
  | .excisedBotPlane pb aps, .platedBarrel _ bb2 => fastPourTouchesBotFeatureBool pb aps bb2
  | .excisedBotPlane pb1 _, .excisedBotPlane pb2 _ => !(boxDisjointBool pb1 pb2)
  | _, _ => false

def forceBlindPrimK {β : Type} (p : BlindCuPrim) (k : BlindCuPrim → β) : β :=
  match p with
  | .topCuRect bx => forceBoxK bx fun vbx => k (.topCuRect vbx)
  | .botCuRect bx => forceBoxK bx fun vbx => k (.botCuRect vbx)
  | .platedBarrel tb bb =>
    forceBoxK tb fun vtb =>
    forceBoxK bb fun vbb => k (.platedBarrel vtb vbb)
  | .excisedBotPlane pb aps =>
    forceBoxK pb fun vpb =>
    forceListK forceBoxK aps fun vaps => k (.excisedBotPlane vpb vaps)

structure IndexedBlindPrim where
  idx    : Nat
  minX   : Int
  maxX   : Int
  minY   : Int
  maxY   : Int
  hasTop : Bool
  hasBot : Bool
  prim   : BlindCuPrim

def mkIndexedBlindPrim (idx : Nat) (p : BlindCuPrim) : IndexedBlindPrim :=
  match p with
  | .topCuRect bx =>
    { idx := idx, minX := bx.x1, maxX := bx.x2, minY := bx.y1, maxY := bx.y2
      hasTop := true, hasBot := false, prim := .topCuRect bx }
  | .botCuRect bx =>
    { idx := idx, minX := bx.x1, maxX := bx.x2, minY := bx.y1, maxY := bx.y2
      hasTop := false, hasBot := true, prim := .botCuRect bx }
  | .platedBarrel tb bb =>
    let x1 := if intLeBool tb.x1 bb.x1 then tb.x1 else bb.x1
    let x2 := if intLeBool tb.x2 bb.x2 then bb.x2 else tb.x2
    let y1 := if intLeBool tb.y1 bb.y1 then tb.y1 else bb.y1
    let y2 := if intLeBool tb.y2 bb.y2 then bb.y2 else tb.y2
    { idx := idx, minX := x1, maxX := x2, minY := y1, maxY := y2
      hasTop := true, hasBot := true, prim := .platedBarrel tb bb }
  | .excisedBotPlane pb aps =>
    let sAps := sortBoxesAscByX1Go aps []
    { idx := idx, minX := pb.x1, maxX := pb.x2, minY := pb.y1, maxY := pb.y2
      hasTop := false, hasBot := true, prim := .excisedBotPlane pb sAps }

def indexBlindPrimsGo :
    Nat → List BlindCuPrim → List IndexedBlindPrim → List IndexedBlindPrim
  | _, [], acc => acc.reverse
  | i, p :: ps, acc => indexBlindPrimsGo (i + 1) ps (mkIndexedBlindPrim i p :: acc)

private def indexBlindPrimsStep :
    Nat → Nat → List BlindCuPrim → List IndexedBlindPrim →
      StrictTriple Nat (List BlindCuPrim) (List IndexedBlindPrim)
  | 0, i, ps, acc => .ok i ps acc
  | _ + 1, i, [], acc => .ok i [] acc
  | n + 1, i, p :: ps, acc => indexBlindPrimsStep n (i + 1) ps (mkIndexedBlindPrim i p :: acc)

private def indexBlindPrimsChunks :
    Nat → Nat → List BlindCuPrim → List IndexedBlindPrim → List IndexedBlindPrim
  | 0, i, ps, acc => indexBlindPrimsGo i ps acc
  | k + 1, i, ps, acc =>
    match ps with
    | [] => revAuxChunk16 acc []
    | _ :: _ =>
      match indexBlindPrimsStep 16 i ps acc with
      | .err => indexBlindPrimsGo i ps acc
      | .ok i' rem acc' => indexBlindPrimsChunks k i' rem acc'

/-- Stride-16 chunked tag-blind primitive indexer (`≤ 32` consecutive unfolds per chunk, `0` axioms). -/
def indexBlindPrimsChunk16 (i : Nat) (ps : List BlindCuPrim) (acc : List IndexedBlindPrim) :
    List IndexedBlindPrim :=
  indexBlindPrimsChunks 256 i ps acc

theorem indexBlindPrimsChunk16_eq_go (i : Nat) (ps : List BlindCuPrim) (acc : List IndexedBlindPrim) :
    indexBlindPrimsChunk16 i ps acc = indexBlindPrimsGo i ps acc := by
  have hStep : ∀ (n idx : Nat) (ls : List BlindCuPrim) (ac : List IndexedBlindPrim),
      match indexBlindPrimsStep n idx ls ac with
      | .err => False
      | .ok idx' rem ac' => indexBlindPrimsGo idx' rem ac' = indexBlindPrimsGo idx ls ac := by
    intro n; induction n with
    | zero => intro _ _ _; rfl
    | succ n0 ih =>
      intro idx ls ac; cases ls with
      | nil => rfl
      | cons p rest => exact ih (idx + 1) rest (mkIndexedBlindPrim idx p :: ac)
  have hChunks : ∀ (k idx : Nat) (ls : List BlindCuPrim) (ac : List IndexedBlindPrim),
      indexBlindPrimsChunks k idx ls ac = indexBlindPrimsGo idx ls ac := by
    intro k; induction k with
    | zero => intro _ _ _; rfl
    | succ k0 ih =>
      intro idx ls ac; cases ls with
      | nil => exact revAuxChunk16_eq_reverseAux ac []
      | cons p rest =>
        dsimp only [indexBlindPrimsChunks]
        have hS := hStep 16 idx (p :: rest) ac
        cases hEq : indexBlindPrimsStep 16 idx (p :: rest) ac with
        | err => rfl
        | ok idx' rem ac' =>
          rw [hEq] at hS; dsimp only at hS ⊢
          rw [ih idx' rem ac', hS]
  exact hChunks 256 i ps acc

def forceIndexedPrimK {β : Type} (ip : IndexedBlindPrim) (k : IndexedBlindPrim → β) : β :=
  forceNatK ip.idx fun vIdx =>
  forceIntK ip.minX fun vx1 =>
  forceIntK ip.maxX fun vx2 =>
  forceIntK ip.minY fun vy1 =>
  forceIntK ip.maxY fun vy2 =>
  forceBoolK ip.hasTop fun vt =>
  forceBoolK ip.hasBot fun vb =>
  forceBlindPrimK ip.prim fun vp =>
    k { idx := vIdx, minX := vx1, maxX := vx2, minY := vy1, maxY := vy2
        hasTop := vt, hasBot := vb, prim := vp }

def frontierEnvelopeK {β : Type} (minX maxX minY maxY : Int) (hasTop hasBot : Bool) :
    List IndexedBlindPrim → (Int → Int → Int → Int → Bool → Bool → β) → β
  | [], k =>
    forceIntK minX fun fx1 =>
    forceIntK maxX fun fx2 =>
    forceIntK minY fun fy1 =>
    forceIntK maxY fun fy2 =>
    forceBoolK hasTop fun ft =>
    forceBoolK hasBot fun fb =>
      k fx1 fx2 fy1 fy2 ft fb
  | fp :: rest, k =>
    let nx1 := if intLeBool fp.minX minX then fp.minX else minX
    let nx2 := if intLeBool maxX fp.maxX then fp.maxX else maxX
    let ny1 := if intLeBool fp.minY minY then fp.minY else minY
    let ny2 := if intLeBool maxY fp.maxY then fp.maxY else maxY
    frontierEnvelopeK nx1 nx2 ny1 ny2 (hasTop || fp.hasTop) (hasBot || fp.hasBot) rest k

def partitionFastFrontierGo (fMinX fMaxX fMinY fMaxY : Int) (fTop fBot : Bool)
    (frontier : List IndexedBlindPrim) :
    List IndexedBlindPrim → List IndexedBlindPrim → List IndexedBlindPrim →
      (List IndexedBlindPrim × List IndexedBlindPrim)
  | [], hitAcc, missAcc => (hitAcc, missAcc)
  | item :: rest, hitAcc, missAcc =>
    if ((fTop && item.hasTop) || (fBot && item.hasBot)) &&
       intLeBool fMinX item.maxX && intLeBool item.minX fMaxX &&
       intLeBool fMinY item.maxY && intLeBool item.minY fMaxY &&
       frontier.any (fun fp =>
         ((fp.hasTop && item.hasTop) || (fp.hasBot && item.hasBot)) &&
         intLeBool fp.minX item.maxX && intLeBool item.minX fp.maxX &&
         intLeBool fp.minY item.maxY && intLeBool item.minY fp.maxY &&
         fastBlindCuTouchesBool fp.prim item.prim) then
      partitionFastFrontierGo fMinX fMaxX fMinY fMaxY fTop fBot frontier rest (item :: hitAcc) missAcc
    else
      partitionFastFrontierGo fMinX fMaxX fMinY fMaxY fTop fBot frontier rest hitAcc (item :: missAcc)

/-- Tag-blind 2D-envelope & layer-pruned 3D copper BFS (`O(1)` `whnf` stack depth, `0` zeta duplication). -/
def expandFastBlindShrinkBfs :
    Nat → List Nat → List IndexedBlindPrim → List IndexedBlindPrim → List Nat
  | 0, reachedIds, _, _ => reachedIds
  | _ + 1, reachedIds, [], _ => reachedIds
  | fuel + 1, reachedIds, fp0 :: fpRest, unreached =>
    frontierEnvelopeK fp0.minX fp0.maxX fp0.minY fp0.maxY fp0.hasTop fp0.hasBot fpRest
      fun fx1 fx2 fy1 fy2 fTop fBot =>
        match partitionFastFrontierGo fx1 fx2 fy1 fy2 fTop fBot (fp0 :: fpRest) unreached [] [] with
        | ([], _) => reachedIds
        | (h0 :: hs, nextUnreached) =>
          expandFastBlindShrinkBfs fuel
            ((h0 :: hs).map (·.idx) ++ reachedIds)
            (h0 :: hs)
            nextUnreached

def forceNatPairK {β : Type} (p : Nat × Nat) (k : (Nat × Nat) → β) : β :=
  forceNatK p.1 fun a =>
  forceNatK p.2 fun b => k (a, b)

private def forceTaggedBoxK {β : Type} (p : Nat × Box2DUm) (k : (Nat × Box2DUm) → β) : β :=
  forceNatK p.1 fun a =>
  forceBoxK p.2 fun bx => k (a, bx)

def listLenTR {α : Type} : Nat → List α → Nat
  | acc, [] => acc
  | acc, _ :: xs => listLenTR (acc + 1) xs

theorem listLenSortTR_eq_listLenTR {α : Type} (acc : Nat) (xs : List α) :
    listLenSortTR acc xs = listLenTR acc xs := by
  have hTR : ∀ (a : Nat) (ls : List α), listLenTR a ls = a + ls.length := by
    intro a ls; induction ls generalizing a with
    | nil => rfl
    | cons _ tl ih =>
      change listLenTR (a + 1) tl = a + (tl.length + 1)
      rw [ih (a + 1), Nat.add_assoc, Nat.add_comm 1 tl.length, ← Nat.add_assoc]
  rw [listLenSortTR_eq_add_length, hTR]

def extractRootAndUnreachedGo (targetIdx : Nat) :
    List IndexedBlindPrim → Option IndexedBlindPrim → List IndexedBlindPrim →
      (Option IndexedBlindPrim × List IndexedBlindPrim)
  | [], foundOpt, acc => (foundOpt, acc)
  | ip :: rest, foundOpt, acc =>
    if ip.idx == targetIdx then
      extractRootAndUnreachedGo targetIdx rest (some ip) acc
    else
      extractRootAndUnreachedGo targetIdx rest foundOpt (ip :: acc)

def checkSingleNetBlindLvsBool (fuel : Nat) (indexed : List IndexedBlindPrim)
    (fPairs : List (Nat × Nat)) (nid : Nat) : Bool :=
  match (fPairs.filter (fun pn => pn.2 == nid)).map (·.1) with
  | [] => true
  | rootPin :: restNetPins =>
    match extractRootAndUnreachedGo rootPin indexed none [] with
    | (none, _) => false
    | (some rootItem, unreached0) =>
      match forceListRevOpt (fun x kx => forceNatK x kx)
              (expandFastBlindShrinkBfs fuel [rootPin] [rootItem] unreached0) [] with
      | none => false
      | some reached =>
        restNetPins.all (fun p => reached.contains p) &&
        fPairs.all (fun pn => (pn.2 == nid) || !(reached.contains pn.1))

/-- Purely tag-blind LVS check over `List BlindCuPrim`:
    Given only the tag-erased `blindPrims : List BlindCuPrim` and the schematic pin-partition
    `pinNetPairs : List (Nat × Nat)` (`(padPrimIdx, expectedSchemNetId)`), verifies that for every
    declared net `nid`, the tag-blind 3D copper connected component of its first pin contains
    **every** pin with `netId == nid` (`0` opens) and **zero** pins with `netId != nid` (`0` shorts)! -/
def checkBlindPinPartitionLvsBool (blindPrims : List BlindCuPrim)
    (declaredNetIds : List Nat) (pinNetPairs : List (Nat × Nat)) : Bool :=
  match forceListRevOpt (fun x kx => forceIndexedPrimK x kx) (indexBlindPrimsGo 0 blindPrims []) [] with
  | none => false
  | some indexed =>
    match forceListRevOpt (fun x kx => forceNatPairK x kx) pinNetPairs [] with
    | none => false
    | some fPairs =>
      forceNatK (listLenTR 1 blindPrims) fun fuel =>
        declaredNetIds.all (checkSingleNetBlindLvsBool fuel indexed fPairs)

private theorem list_all_append_eq {α : Type} (p : α → Bool) :
    ∀ (xs ys : List α), (xs ++ ys).all p = (xs.all p && ys.all p)
  | [], _ => by unfold List.all; rfl
  | x :: xs, ys => by
    change (p x && (xs ++ ys).all p) = ((p x && xs.all p) && ys.all p)
    rw [list_all_append_eq p xs ys]
    cases p x <;> rfl

/-- Net-list decomposition law for `checkBlindPinPartitionLvsBool` enabling modular per-slice
    kernel LVS verification without `maxHeartbeats` overrides (`0` axioms). -/
theorem checkBlindPinPartitionLvsBool_append
    (blindPrims : List BlindCuPrim) (nets1 nets2 : List Nat) (pinNetPairs : List (Nat × Nat)) :
    checkBlindPinPartitionLvsBool blindPrims (nets1 ++ nets2) pinNetPairs =
      (checkBlindPinPartitionLvsBool blindPrims nets1 pinNetPairs &&
       checkBlindPinPartitionLvsBool blindPrims nets2 pinNetPairs) := by
  unfold checkBlindPinPartitionLvsBool
  cases forceListRevOpt (fun x kx => forceIndexedPrimK x kx) (indexBlindPrimsGo 0 blindPrims []) [] with
  | none => rfl
  | some indexed =>
    dsimp only
    cases forceListRevOpt (fun x kx => forceNatPairK x kx) pinNetPairs [] with
    | none => rfl
    | some fPairs =>
      dsimp only
      unfold forceNatK
      cases listLenTR 1 blindPrims <;>
        exact list_all_append_eq (checkSingleNetBlindLvsBool _ indexed fPairs) nets1 nets2

/-- **Theorem TKP-L2 (`eraseCuNetTag_blind_lvs_strictly_tag_independent`)**:
    Tag-blind LVS depends **exclusively** on `taggedPrims.map eraseCuNetTag`: any two tagged layouts
    whose tag-erased `BlindCuPrim` geometries coincide produce identical LVS verdicts (`0` axioms). -/
theorem eraseCuNetTag_blind_lvs_strictly_tag_independent
    (t1 t2 : List TaggedCuPrim) (netIds : List Nat) (pinMap : List (Nat × Nat))
    (hGeomEq : t1.map eraseCuNetTag = t2.map eraseCuNetTag) :
    checkBlindPinPartitionLvsBool (t1.map eraseCuNetTag) netIds pinMap =
      checkBlindPinPartitionLvsBool (t2.map eraseCuNetTag) netIds pinMap := by
  rw [hGeomEq]

def enumeratePadsWithIdxGo :
    Nat → List PlacedWorldPad → List (Nat × PlacedWorldPad) → List (Nat × PlacedWorldPad)
  | _, [], acc => acc.reverse
  | i, p :: ps, acc => enumeratePadsWithIdxGo (i + 1) ps ((i, p) :: acc)

def enumeratePadsWithIdx (startIdx : Nat) (ps : List PlacedWorldPad) :
    List (Nat × PlacedWorldPad) :=
  enumeratePadsWithIdxGo startIdx ps []

private def scanUntaggedSweepFrom (bx : Box2DUm) : List Box2DUm → Bool
  | [] => true
  | bx2 :: tail =>
    if intLtBool bx.x2 bx2.x1 then true
    else if boxDisjointBool bx bx2 then scanUntaggedSweepFrom bx tail
    else false

private def checkUntaggedSweepSorted : List Box2DUm → Bool
  | [] => true
  | bx :: rest =>
    match scanUntaggedSweepFrom bx rest with
    | false => false
    | true  => checkUntaggedSweepSorted rest

/-- Ascending-`X` sweep-line pairwise box disjointness check (`O(N log N)` on spread PCB features). -/
def checkPairwiseBoxesDisjoint (boxes : List Box2DUm) : Bool :=
  checkUntaggedSweepSorted (sortBoxesAscByX1Go boxes [])

private def dropTargetsLeftOfX1 (qx1 : Int) : List Box2DUm → List Box2DUm
  | [] => []
  | t :: ts =>
    if intLtBool t.x2 qx1 then dropTargetsLeftOfX1 qx1 ts
    else t :: ts

private def scanQueryAgainstSortedTargets (q : Box2DUm) : List Box2DUm → Bool
  | [] => true
  | t :: ts =>
    if intLtBool q.x2 t.x1 then true
    else if boxDisjointBool q t then scanQueryAgainstSortedTargets q ts
    else false

private def checkSortedQueriesPlain : List Box2DUm → List Box2DUm → Bool
  | [], _ => true
  | q :: qs, targets =>
    match dropTargetsLeftOfX1 q.x1 targets with
    | [] => true
    | t0 :: ts =>
      match scanQueryAgainstSortedTargets q (t0 :: ts) with
      | false => false
      | true  => checkSortedQueriesPlain qs (t0 :: ts)

private def checkSortedQueriesStep :
    Nat → List Box2DUm → List Box2DUm → Option (List Box2DUm × List Box2DUm)
  | 0, qs, targets => some (qs, targets)
  | _ + 1, [], targets => some ([], targets)
  | n + 1, q :: qs, targets =>
    match dropTargetsLeftOfX1 q.x1 targets with
    | [] => some ([], [])
    | t0 :: ts =>
      match scanQueryAgainstSortedTargets q (t0 :: ts) with
      | false => none
      | true  => checkSortedQueriesStep n qs (t0 :: ts)

private def checkSortedQueriesChunks : Nat → List Box2DUm → List Box2DUm → Bool
  | 0, qs, targets => checkSortedQueriesPlain qs targets
  | k + 1, qs, targets =>
    match qs with
    | [] => true
    | _ :: _ =>
      match checkSortedQueriesStep 16 qs targets with
      | none => false
      | some (remQ, remT) => checkSortedQueriesChunks k remQ remT

private def checkSortedQueriesDisjointSortedTargets (qs targets : List Box2DUm) : Bool :=
  checkSortedQueriesChunks 256 qs targets

/-- Ascending-`X` two-list sweep-line check verifying every box in `queries` is disjoint from every
    box in `targets` without checking `queries` against each other or `targets` against each other. -/
def checkTwoBoxListsDisjointSweep (queries targets : List Box2DUm) : Bool :=
  checkSortedQueriesDisjointSortedTargets (sortBoxesAscByX1Go queries []) (sortBoxesAscByX1Go targets [])

def sortTaggedAscByX1Go (xs _ : List (Nat × Box2DUm)) : List (Nat × Box2DUm) :=
  fastMergeSortByX1 (·.2.x1) xs

def scanSweepLineFrom (nid : Nat) (bx : Box2DUm) : List (Nat × Box2DUm) → Bool
  | [] => true
  | nb2 :: tail =>
    if intLtBool bx.x2 nb2.2.x1 then true
    else if (nid == nb2.1) || boxDisjointBool bx nb2.2 then
      scanSweepLineFrom nid bx tail
    else false

def checkSweepLineSortedPlain : List (Nat × Box2DUm) → Bool
  | [] => true
  | nb :: rest =>
    match scanSweepLineFrom nb.1 nb.2 rest with
    | false => false
    | true  => checkSweepLineSortedPlain rest

private def checkSweepLineStep : Nat → List (Nat × Box2DUm) → Option (List (Nat × Box2DUm))
  | 0, xs => some xs
  | _ + 1, [] => some []
  | n + 1, nb :: rest =>
    match scanSweepLineFrom nb.1 nb.2 rest with
    | false => none
    | true  => checkSweepLineStep n rest

private def checkSweepLineChunks : Nat → List (Nat × Box2DUm) → Bool
  | 0, xs => checkSweepLineSortedPlain xs
  | k + 1, xs =>
    match xs with
    | [] => true
    | _ :: _ =>
      match checkSweepLineStep 16 xs with
      | none => false
      | some rem => checkSweepLineChunks k rem

def checkSweepLineSorted (xs : List (Nat × Box2DUm)) : Bool :=
  checkSweepLineChunks 256 xs

/-- Zero-axiom equivalence between stride-16 chunked `checkSweepLineSorted` and `checkSweepLineSortedPlain`. -/
theorem checkSweepLineSorted_eq_plain (xs : List (Nat × Box2DUm)) :
    checkSweepLineSorted xs = checkSweepLineSortedPlain xs := by
  have hStep : ∀ (n : Nat) (ls : List (Nat × Box2DUm)),
      match checkSweepLineStep n ls with
      | none => checkSweepLineSortedPlain ls = false
      | some rem => checkSweepLineSortedPlain ls = checkSweepLineSortedPlain rem := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n0 ih =>
      intro ls; cases ls with
      | nil => rfl
      | cons nb rest =>
        dsimp only [checkSweepLineStep, checkSweepLineSortedPlain]
        cases hSc : scanSweepLineFrom nb.1 nb.2 rest with
        | false => rfl
        | true => exact ih rest
  have hChunks : ∀ (k : Nat) (ls : List (Nat × Box2DUm)),
      checkSweepLineChunks k ls = checkSweepLineSortedPlain ls := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k0 ih =>
      intro ls; cases ls with
      | nil => rfl
      | cons nb rest =>
        dsimp only [checkSweepLineChunks]
        have hS := hStep 16 (nb :: rest)
        cases hEq : checkSweepLineStep 16 (nb :: rest) with
        | none => rw [hEq] at hS; exact hS.symm
        | some rem => rw [hEq] at hS; dsimp only at hS ⊢; rw [ih rem, ← hS]
  exact hChunks 256 xs

def checkTaggedLayerDisjoint (items : List (Nat × Box2DUm)) : Bool :=
  checkSweepLineSorted (sortTaggedAscByX1Go items [])

/-- Check IPC-2221B copper-to-copper clearance across all distinct-net primitives on the same layer,
    plus `%LPC*%` antipad containment of all non-`GND` `B_Cu` features inside the `GND` pour! -/
def checkMultiLayerCopperDrcBool (b : RoutedPcbaBoard) : Bool :=
  let boardBox : Box2DUm :=
    { x1 := 0, y1 := 0, x2 := Int.ofNat b.boardWUm, y2 := Int.ofNat b.boardHUm }
  -- 1. All component courtyards & mounting holes inside board outline and pairwise disjoint
  forceBoxK boardBox fun fBoardBox =>
  forceListK forceBoxK (b.placedComps.map placedCourtyardBox ++ b.mountingHoles) fun cyBoxes =>
  let courtyardsOk :=
    listAllChunk16 (fun bx => boxContainedBool bx fBoardBox) cyBoxes &&
    checkPairwiseBoxesDisjoint cyBoxes
  if !courtyardsOk then false else
  -- 2. Zero drills intersect any SMD copper pad (two-list ascending-X sweep-line)!
  forceListK forceBoxK
    ((b.worldPads.filter (fun p => (p.layerKind == .topSmd) || (p.layerKind == .botSmd))).map
      (fun p => worldPadBox p 50)) fun smdPadBoxes =>
  forceListK forceBoxK
    (b.drills.map fun d =>
      let r : Int := Int.ofNat (d.drillUm / 2)
      { x1 := d.cxUm - r, y1 := d.cyUm - r, x2 := d.cxUm + r, y2 := d.cyUm + r }) fun drillBoxes =>
  if !(checkTwoBoxListsDisjointSweep drillBoxes smdPadBoxes) then false else
  -- 3. Every top silkscreen body outline + every RefDes & Pin-1 tight envelope box inside board AND
  --    disjoint from +75 um mask openings (provably certifying 100% of emitted F_SilkS.gto strokes!),
  --    plus bottom X-mirrored silkscreen tight envelope inside >= 2.0 mm safe margin and disjoint from B_Mask!
  forceListK forceBoxK
    ((b.worldPads.filter (fun p => p.layerKind != .npthMech)).map (fun p => worldPadBox p 75)) fun maskOpenBoxes =>
  forceListK forceBoxK (b.silkTopSegs.map segBoundingBox ++ topSilkOverlayBoxes b.placedComps) fun silkBoxes =>
  if !(listAllChunk16 (fun sb => boxContainedBool sb fBoardBox) silkBoxes &&
       checkTwoBoxListsDisjointSweep silkBoxes maskOpenBoxes) then false else
  forceBoxK { x1 := 2000, y1 := 2000, x2 := Int.ofNat b.boardWUm - 2000, y2 := Int.ofNat b.boardHUm - 2000 } fun botSilkSafeBox =>
  forceBoxK (botSilkTextBox b.boardWUm) fun botSilkEnv =>
  if !(boxContainedBool botSilkEnv botSilkSafeBox) then false else
  if !(listAllChunk16 (fun p =>
        ((p.layerKind != .botSmd) && (p.layerKind != .thtPlated)) ||
        boxDisjointBool botSilkEnv (worldPadBox p 75)) b.worldPads) then false else
  -- 4. Distinct-net F_Cu features separated by >= 150 um (75 um half-expansion per box)
  forceListK forceTaggedBoxK
    (((b.worldPads.filter (fun p => (p.layerKind == .topSmd) || (p.layerKind == .thtPlated))).map
      fun p => (p.netId, worldPadBox p 75)) ++
    ((b.traces.filter (fun t => t.layer == .topCu)).map fun t => (t.netId, traceSegBox t 75)) ++
    (b.vias.map fun v => (v.netId, viaPadBox v 75))) fun topItems =>
  if !(checkTaggedLayerDisjoint topItems) then false else
  -- 5. Distinct-net B_Cu features separated by >= 150 um AND every non-GND B_Cu feature isolated by %LPC*% antipad!
  forceListK forceTaggedBoxK
    (((b.worldPads.filter (fun p => (p.layerKind == .botSmd) || (p.layerKind == .thtPlated))).map
      fun p => (p.netId, worldPadBox p 75)) ++
    ((b.traces.filter (fun t => t.layer == .botCu)).map fun t => (t.netId, traceSegBox t 75)) ++
    (b.vias.map fun v => (v.netId, viaPadBox v 75))) fun botItems =>
  if !(checkTaggedLayerDisjoint botItems) then false else
  forceBoxK b.gndPour.pourBox fun fPourBox =>
  forceListK forceBoxK (sortBoxesAscByX1Go b.gndPour.antipadBoxes []) fun sortedAps =>
  listAllChunk16 (fun (nid, bx0) =>
    (nid == 0) || !(fastPourTouchesBotFeatureBool fPourBox sortedAps bx0)) botItems

/-- Master physical signoff predicate combining Multi-Layer DRC + Tag-Blind 3D Copper LVS! -/
def checkPcbaDrcAndBlindLvsBool (b : RoutedPcbaBoard) : Bool :=
  let blindPrims := (boardToTaggedCuPrims b).map eraseCuNetTag
  let pinNetPairs := (enumeratePadsWithIdx 0 b.worldPads).map (fun (i, p) => (i, p.netId))
  checkMultiLayerCopperDrcBool b &&
  checkBlindPinPartitionLvsBool blindPrims (b.schem.nets.map (·.netId)) pinNetPairs

/-- **Physical Layout Functoriality Theorem (`footprintNetlistEquiv_preserves_drc_and_blind_lvs`, `0` axioms)**:
    Whenever two synthesized schematics `s1` and `s2` share identical nets and footprint/pin-netlist
    projections (`s1.components.map compInstGeom = s2.components.map compInstGeom`) — e.g., under any
    footprint-preserving passive value or second-source BOM substitution — their auto-routed boards
    have **strictly identical** multi-layer IPC DRC AND tag-blind 3D copper LVS verdicts! -/
theorem footprintNetlistEquiv_preserves_drc_and_blind_lvs
    (s1 s2 : SynthesizedSchematic)
    (hNets : s1.nets = s2.nets)
    (hGeom : s1.components.map compInstGeom = s2.components.map compInstGeom) :
    checkMultiLayerCopperDrcBool (placeAndRoutePcbaBoard s1) =
      checkMultiLayerCopperDrcBool (placeAndRoutePcbaBoard s2) ∧
    checkBlindPinPartitionLvsBool
        ((boardToTaggedCuPrims (placeAndRoutePcbaBoard s1)).map eraseCuNetTag)
        (s1.nets.map (·.netId))
        ((enumeratePadsWithIdx 0 (placeAndRoutePcbaBoard s1).worldPads).map (fun (i, p) => (i, p.netId))) =
      checkBlindPinPartitionLvsBool
        ((boardToTaggedCuPrims (placeAndRoutePcbaBoard s2)).map eraseCuNetTag)
        (s2.nets.map (·.netId))
        ((enumeratePadsWithIdx 0 (placeAndRoutePcbaBoard s2).worldPads).map (fun (i, p) => (i, p.netId))) := by
  have hIntK : ∀ {γ : Type} (z : Int) (k : Int → γ), forceIntK z k = k z :=
    fun z _ => by cases z with | ofNat m => cases m <;> rfl | negSucc m => cases m <;> rfl
  have hRotK : ∀ {γ : Type} (r : Rot90) (k : Rot90 → γ), forceRot90K r k = k r :=
    fun r _ => by cases r <;> rfl
  have hPlacedK : ∀ {γ : Type} (pc : PlacedPcbaComp) (k : PlacedPcbaComp → γ), forcePlacedCompK pc k = k pc := by
    intro _ pc k; cases pc; dsimp only [forcePlacedCompK]; rw [hIntK, hIntK, hRotK]
  have hForceListEq : ∀ {α β : Type} (f : {γ : Type} → α → (α → γ) → γ),
      (∀ {γ : Type} (a : α) (k : α → γ), f a k = k a) →
      ∀ (xs : List α) (k : List α → β), forceListK f xs k = k xs := by
    intro α _ f hf xs k
    have revRev : ∀ (ls ac : List α), List.reverseAux (List.reverseAux ls ac) [] = List.reverseAux ac ls := by
      intro ls; induction ls with | nil => intro _; rfl | cons a r ih => intro ac; exact ih (a :: ac)
    unfold forceListK
    rw [forceListRevOpt_eq_some_reverseAux (fun x kx => f x kx) (fun x => hf x Option.some) xs []]
    dsimp only
    rw [forceListRevOpt_eq_some_reverseAux (fun y ky => ky y) (fun _ => rfl) (List.reverseAux xs []) []]
    dsimp only; rw [revRev xs []]; rfl
  let placedGeomProj (pc : PlacedPcbaComp) : CompGeom × Int × Int × Rot90 :=
    (compInstGeom pc.compInst, pc.cxUm, pc.cyUm, pc.rot)
  have hBuildGeom : ∀ (x : Int) (ys : List (Nat × Int))
      (cs1 cs2 : List SynthesizedCompInst) (rcs : List RowRelComp),
      cs1.map compInstGeom = cs2.map compInstGeom →
      (buildPlacedCompsGo x ys cs1 rcs).map placedGeomProj =
      (buildPlacedCompsGo x ys cs2 rcs).map placedGeomProj := by
    intro x ys cs1; induction cs1 with
    | nil =>
      intro cs2 rcs h
      cases cs2 with
      | nil => rfl
      | cons _ _ => exact nomatch h
    | cons c1 r1 ih =>
      intro cs2 rcs h
      cases cs2 with
      | nil => exact nomatch h
      | cons c2 r2 =>
        have hHd : compInstGeom c1 = compInstGeom c2 := List.cons.inj h |>.1
        have hTl : r1.map compInstGeom = r2.map compInstGeom := List.cons.inj h |>.2
        cases rcs with
        | nil => rfl
        | cons rc rcs' =>
          dsimp only [buildPlacedCompsGo, List.map, placedGeomProj]
          rw [hHd, ih r2 rcs' hTl]
  have hCyEq : ∀ (ps1 ps2 : List PlacedPcbaComp),
      ps1.map placedGeomProj = ps2.map placedGeomProj →
      ps1.map placedCourtyardBox = ps2.map placedCourtyardBox := by
    intro ps1; induction ps1 with
    | nil => intro ps2 h; cases ps2 with | nil => rfl | cons _ _ => exact nomatch h
    | cons p1 r1 ih =>
      intro ps2 h; cases ps2 with
      | nil => exact nomatch h
      | cons p2 r2 =>
        have hHd := (List.cons.inj h).1
        have hTl := (List.cons.inj h).2
        have hG : compInstGeom p1.compInst = compInstGeom p2.compInst := congrArg Prod.fst hHd
        have hFp : p1.compInst.part.footprint = p2.compInst.part.footprint := congrArg CompGeom.footprint hG
        have hCx : p1.cxUm = p2.cxUm := congrArg (fun t => t.2.1) hHd
        have hCy : p1.cyUm = p2.cyUm := congrArg (fun t => t.2.2.1) hHd
        have hRot : p1.rot = p2.rot := congrArg (fun t => t.2.2.2) hHd
        dsimp only [List.map, placedCourtyardBox]
        rw [hFp, hCx, hCy, hRot, ih r2 hTl]
  have hRowTblEq : ∀ (ps1 ps2 : List PlacedPcbaComp) (tbl : List (Int × Nat)),
      ps1.map placedGeomProj = ps2.map placedGeomProj →
      ps1.foldl (fun t pc =>
        let (_, hh) := rotateDim90 pc.rot pc.compInst.part.footprint.courtyardHalfWUm
                                         pc.compInst.part.footprint.courtyardHalfHUm
        addRowHalfH pc.cyUm hh t) tbl =
      ps2.foldl (fun t pc =>
        let (_, hh) := rotateDim90 pc.rot pc.compInst.part.footprint.courtyardHalfWUm
                                         pc.compInst.part.footprint.courtyardHalfHUm
        addRowHalfH pc.cyUm hh t) tbl := by
    intro ps1; induction ps1 with
    | nil => intro ps2 tbl h; cases ps2 with | nil => rfl | cons _ _ => exact nomatch h
    | cons p1 r1 ih =>
      intro ps2 tbl h; cases ps2 with
      | nil => exact nomatch h
      | cons p2 r2 =>
        have hHd := (List.cons.inj h).1
        have hTl := (List.cons.inj h).2
        have hFp : p1.compInst.part.footprint = p2.compInst.part.footprint :=
          congrArg CompGeom.footprint (congrArg Prod.fst hHd)
        have hCy : p1.cyUm = p2.cyUm := congrArg (fun t => t.2.2.1) hHd
        have hRot : p1.rot = p2.rot := congrArg (fun t => t.2.2.2) hHd
        dsimp only [List.foldl]
        rw [hFp, hCy, hRot]
        exact ih r2 _ hTl
  have hSilkGoEq : ∀ (tbl : List (Int × Nat)) (idx : Nat) (ps1 ps2 : List PlacedPcbaComp) (acc : List Box2DUm),
      ps1.map placedGeomProj = ps2.map placedGeomProj →
      topSilkOverlayBoxesGo tbl idx ps1 acc = topSilkOverlayBoxesGo tbl idx ps2 acc := by
    intro tbl idx ps1; induction ps1 generalizing idx with
    | nil => intro ps2 acc h; cases ps2 with | nil => rfl | cons _ _ => exact nomatch h
    | cons p1 r1 ih =>
      intro ps2 acc h; cases ps2 with
      | nil => exact nomatch h
      | cons p2 r2 =>
        have hHd := (List.cons.inj h).1
        have hTl := (List.cons.inj h).2
        have hG : compInstGeom p1.compInst = compInstGeom p2.compInst := congrArg Prod.fst hHd
        have hRef : p1.compInst.refDes = p2.compInst.refDes := congrArg CompGeom.refDes hG
        have hFp : p1.compInst.part.footprint = p2.compInst.part.footprint := congrArg CompGeom.footprint hG
        have hCx : p1.cxUm = p2.cxUm := congrArg (fun t => t.2.1) hHd
        have hCy : p1.cyUm = p2.cyUm := congrArg (fun t => t.2.2.1) hHd
        have hRot : p1.rot = p2.rot := congrArg (fun t => t.2.2.2) hHd
        dsimp only [topSilkOverlayBoxesGo]
        rw [hRef, hFp, hCx, hCy, hRot]
        exact ih (idx + 1) r2 _ hTl
  have hSilkEq : ∀ (ps1 ps2 : List PlacedPcbaComp),
      ps1.map placedGeomProj = ps2.map placedGeomProj →
      topSilkOverlayBoxes ps1 = topSilkOverlayBoxes ps2 := by
    intro ps1 ps2 h
    unfold topSilkOverlayBoxes buildRowHalfHTable
    rw [hRowTblEq ps1 ps2 [] h]
    exact hSilkGoEq _ 0 ps1 ps2 [] h
  unfold placeAndRoutePcbaBoard
  rw [hNets, hGeom]
  cases routeBoardGeomCore s2.nets (s2.components.map compInstGeom) with
  | err =>
    refine ⟨rfl, rfl⟩
  | ok core =>
    dsimp only
    rw [hForceListEq forcePlacedCompK hPlacedK, hForceListEq forcePlacedCompK hPlacedK]
    have hPGeom := hBuildGeom core.xCompStart core.rowYs s1.components s2.components core.relComps hGeom
    refine ⟨?_, rfl⟩
    unfold checkMultiLayerCopperDrcBool
    dsimp only
    rw [hCyEq _ _ hPGeom, hSilkEq _ _ hPGeom]

/-! ## Part 6: Stitched Physical Board E-Category (`PcbaPhysicalFabECat`) & Parasitic `smc_ENatTrans` -/

/-- Physical board morphism in `PcbaPhysicalFabECat` carrying board width, copper feature count,
    stitched trace resistance (mΩ), and non-additive turnkey BOM valuation. -/
structure PcbaPhysicalFabHom (A B : PcbaPortSig) where
  widthUm          : Nat
  copperPrimCount  : Nat
  seriesTraceMohm  : Nat
  cost             : TurnkeyCostVal

/-- Boundary current-density figure `(A.maxCurrentMa + B.maxCurrentMa)` touching `PcbaPortSig`. -/
def PcbaPhysicalFabHom.boundaryCurrentSumMa {A B : PcbaPortSig} (_ : PcbaPhysicalFabHom A B) : Nat :=
  A.maxCurrentMa + B.maxCurrentMa

/-- Setoid-enriched E-Category of stitched physical PCB tiles (`0` axioms):
    Composition abuts two physical boards horizontally AND inserts an explicit boundary copper
    interconnect trace when both stages are non-empty! -/
def PcbaPhysicalFabECat : smc_ECategory PcbaPortSig where
  Hom := PcbaPhysicalFabHom
  equiv := fun f g =>
    f.widthUm = g.widthUm ∧
    f.copperPrimCount = g.copperPrimCount ∧
    f.seriesTraceMohm = g.seriesTraceMohm ∧
    f.cost.unitMicroUsd = g.cost.unitMicroUsd ∧
    skuMaskEquiv f.cost.activeSkus g.cost.activeSkus
  id := fun _ =>
    { widthUm         := 0
      copperPrimCount := 0
      seriesTraceMohm := 0
      cost            := TurnkeyCostVal.zero }
  comp := fun f g =>
    { widthUm         := f.widthUm + g.widthUm
      copperPrimCount := f.copperPrimCount + g.copperPrimCount
      seriesTraceMohm := f.seriesTraceMohm + g.seriesTraceMohm
      cost            := TurnkeyCostVal.combine f.cost g.cost }
  equiv_refl := fun f => ⟨rfl, rfl, rfl, rfl, skuMaskEquiv_refl f.cost.activeSkus⟩
  equiv_symm := fun ⟨h1, h2, h3, h4, h5⟩ =>
    ⟨h1.symm, h2.symm, h3.symm, h4.symm, skuMaskEquiv_symm h5⟩
  equiv_trans := fun ⟨h1, h2, h3, h4, h5⟩ ⟨k1, k2, k3, k4, k5⟩ =>
    ⟨h1.trans k1, h2.trans k2, h3.trans k3, h4.trans k4, skuMaskEquiv_trans h5 k5⟩
  comp_congr := fun {_ _ _} {f1 f2 g1 g2} ⟨hw1, hc1, hr1, hu1, hm1⟩ ⟨hw2, hc2, hr2, hu2, hm2⟩ => by
    dsimp only [TurnkeyCostVal.combine]
    rw [hw1, hw2, hc1, hc2, hr1, hr2, hu1, hu2]
    exact ⟨rfl, rfl, rfl, rfl, skuMaskUnion_congr hm1 hm2⟩
  id_comp := fun f => by
    dsimp only [TurnkeyCostVal.combine, TurnkeyCostVal.zero]
    exact ⟨Nat.zero_add f.widthUm, Nat.zero_add f.copperPrimCount, Nat.zero_add f.seriesTraceMohm,
           Nat.zero_add f.cost.unitMicroUsd, skuMaskEquiv_refl f.cost.activeSkus⟩
  comp_id := fun f => by
    dsimp only [TurnkeyCostVal.combine, TurnkeyCostVal.zero]
    refine ⟨Nat.add_zero f.widthUm, Nat.add_zero f.copperPrimCount, Nat.add_zero f.seriesTraceMohm,
            Nat.add_zero f.cost.unitMicroUsd, ?_⟩
    rw [skuMaskUnion_right_nil f.cost.activeSkus]
    exact skuMaskEquiv_refl _
  assoc := fun f g h => by
    dsimp only [TurnkeyCostVal.combine]
    exact ⟨Nat.add_assoc f.widthUm g.widthUm h.widthUm,
           Nat.add_assoc f.copperPrimCount g.copperPrimCount h.copperPrimCount,
           Nat.add_assoc f.seriesTraceMohm g.seriesTraceMohm h.seriesTraceMohm,
           Nat.add_assoc f.cost.unitMicroUsd g.cost.unitMicroUsd h.cost.unitMicroUsd,
           skuMaskUnion_assoc_equiv f.cost.activeSkus g.cost.activeSkus h.cost.activeSkus⟩

/-- Parametric ideal zero-trace-resistance layout realization E-Functor `PcbaSchemECat ⥤ PcbaPhysicalFabECat`. -/
def idealLayoutRealizationEFunctor (pitchUm primsPerPart : Nat) :
    smc_EFunctor PcbaSchemECat PcbaPhysicalFabECat where
  obj := fun P => P
  map := fun f =>
    { widthUm         := f.stageParts.length * pitchUm
      copperPrimCount := f.stageParts.length * primsPerPart
      seriesTraceMohm := 0
      cost            := f.cost }
  map_congr := fun ⟨hu, hm, hl⟩ => by
    dsimp only [PcbaPhysicalFabECat]
    rw [hl]
    exact ⟨rfl, rfl, rfl, hu, hm⟩
  map_id := fun _ => ⟨Nat.zero_mul pitchUm, Nat.zero_mul primsPerPart, rfl, rfl, skuMaskEquiv_refl []⟩
  map_comp := fun f g => by
    dsimp only [PcbaSchemECat, PcbaPhysicalFabECat, TurnkeyCostVal.combine]
    rw [cotsList_length_append f.stageParts g.stageParts,
        _root_.FieldLean.Core.uNat_add_mul f.stageParts.length g.stageParts.length pitchUm,
        _root_.FieldLean.Core.uNat_add_mul f.stageParts.length g.stageParts.length primsPerPart]
    exact ⟨rfl, rfl, rfl, rfl, skuMaskEquiv_refl _⟩

/-- Parametric post-layout copper-parasitic-extracted realization E-Functor. -/
def parasiticExtractedLayoutEFunctor (pitchUm primsPerPart rPerStagePartMohm : Nat) :
    smc_EFunctor PcbaSchemECat PcbaPhysicalFabECat where
  obj := fun P => P
  map := fun f =>
    { widthUm         := f.stageParts.length * pitchUm
      copperPrimCount := f.stageParts.length * primsPerPart
      seriesTraceMohm := f.stageParts.length * rPerStagePartMohm
      cost            := f.cost }
  map_congr := fun ⟨hu, hm, hl⟩ => by
    dsimp only [PcbaPhysicalFabECat]
    rw [hl]
    exact ⟨rfl, rfl, rfl, hu, hm⟩
  map_id := fun _ =>
    ⟨Nat.zero_mul pitchUm, Nat.zero_mul primsPerPart, Nat.zero_mul rPerStagePartMohm, rfl, skuMaskEquiv_refl []⟩
  map_comp := fun f g => by
    dsimp only [PcbaSchemECat, PcbaPhysicalFabECat, TurnkeyCostVal.combine]
    rw [cotsList_length_append f.stageParts g.stageParts,
        _root_.FieldLean.Core.uNat_add_mul f.stageParts.length g.stageParts.length pitchUm,
        _root_.FieldLean.Core.uNat_add_mul f.stageParts.length g.stageParts.length primsPerPart,
        _root_.FieldLean.Core.uNat_add_mul f.stageParts.length g.stageParts.length rPerStagePartMohm]
    exact ⟨rfl, rfl, rfl, rfl, skuMaskEquiv_refl _⟩

/-- Natural transformation `parasiticExtractedLayoutEFunctor pitchUm primsPerPart 0 ⟹ idealLayoutRealizationEFunctor pitchUm primsPerPart`
    lifted directly into `FieldLean.Core.UNatTrans` (`0` axioms), proving zero-sheet-resistance
    post-layout extraction recovers the ideal schematic realization functorially! -/
def zeroSheetResRecoveryENatTrans (pitchUm primsPerPart : Nat) :
    smc_ENatTrans (parasiticExtractedLayoutEFunctor pitchUm primsPerPart 0)
      (idealLayoutRealizationEFunctor pitchUm primsPerPart) where
  app := fun P => PcbaPhysicalFabECat.id P
  naturality := fun f => by
    dsimp only [PcbaPhysicalFabECat, parasiticExtractedLayoutEFunctor, idealLayoutRealizationEFunctor,
                TurnkeyCostVal.combine, TurnkeyCostVal.zero]
    refine ⟨(Nat.add_zero _).trans (Nat.zero_add _).symm,
            (Nat.add_zero _).trans (Nat.zero_add _).symm,
            ?_,
            (Nat.add_zero _).trans (Nat.zero_add _).symm,
            ?_⟩
    · rw [Nat.mul_zero]
    · rw [skuMaskUnion_right_nil f.cost.activeSkus]
      exact skuMaskEquiv_refl _

/-- **Theorem TKP-L3 (`layoutFunctor_core_unatTrans_coherence`)**:
    `zeroSheetResRecoveryENatTrans` transforms via `smcToCoreUNatTrans` into a verified
    `FieldLean.Core.UNatTrans` satisfying exact naturality across `smcToCoreUCat PcbaPhysicalFabECat`. -/
theorem layoutFunctor_core_unatTrans_coherence
    (pitchUm primsPerPart : Nat) {P Q : PcbaPortSig} (f : PcbaSchemHom P Q) :
    let coreNat := smcToCoreUNatTrans (zeroSheetResRecoveryENatTrans pitchUm primsPerPart)
    let coreFab := smcToCoreUCat PcbaPhysicalFabECat
    coreFab.equiv
      (coreFab.comp ((smcToCoreUFunctor (parasiticExtractedLayoutEFunctor pitchUm primsPerPart 0)).map f) (coreNat.app Q))
      (coreFab.comp (coreNat.app P) ((smcToCoreUFunctor (idealLayoutRealizationEFunctor pitchUm primsPerPart)).map f)) := by
  intro coreNat coreFab
  exact coreNat.naturality f

/-! ## Part 7: End-to-End Requirement-to-Routed-Board Verification Across All 4 Families -/

/-- Synthesize, place, and 2-layer route a complete PCB directly from a declarative `BoardRequirementSpec`. -/
def synthesizeAndRouteTurnkeyBoard (spec : BoardRequirementSpec) : Option RoutedPcbaBoard :=
  match synthesizeBoardSchematic spec with
  | none => none
  | some schem =>
    if checkPcbaDrcAndBlindLvsBool (placeAndRoutePcbaBoard schem) then
      some (placeAndRoutePcbaBoard schem)
    else none

/-- **Theorem TKP-L4 (`synthesizeAndRouteTurnkeyBoard_certified`)**:
    Whenever `synthesizeAndRouteTurnkeyBoard spec = some board`:
    1. `board.schem` satisfies worst-case electrical intervals, 80%/75% derating, thermal `T_J ≤ T_Jmax`,
       and **global turnkey BOM + feeder cost optimality**, AND
    2. `board` satisfies full multi-layer IPC DRC (disjoint courtyards, zero SMD drills, silkscreen
       outside mask openings, copper clearances, `%LPC*%` antipad plane isolation) AND **tag-blind
       3D copper LVS isomorphism** (`0` open pins, `0` shorted nets) (`0` axioms). -/
theorem synthesizeAndRouteTurnkeyBoard_certified
    (spec : BoardRequirementSpec) (board : RoutedPcbaBoard)
    (hOk : synthesizeAndRouteTurnkeyBoard spec = some board) :
    checkSchemElectricalTargetBool spec board.schem = true ∧
    checkPcbaDrcAndBlindLvsBool board = true ∧
    (∀ cand, cand ∈ enumerateCandidateSchematics spec →
      checkSchemElectricalTargetBool spec cand = true →
      schemTurnkeyCostMicroUsd board.schem ≤ schemTurnkeyCostMicroUsd cand) := by
  unfold synthesizeAndRouteTurnkeyBoard at hOk
  cases hs : synthesizeBoardSchematic spec with
  | none =>
    rw [hs] at hOk
    exact nomatch hOk
  | some schem =>
    rw [hs] at hOk
    dsimp only at hOk
    cases hd : checkPcbaDrcAndBlindLvsBool (placeAndRoutePcbaBoard schem) with
    | false =>
      rw [hd] at hOk
      exact nomatch hOk
    | true =>
      rw [hd] at hOk
      have hBoardEq : placeAndRoutePcbaBoard schem = board := Option.some.inj hOk
      have ⟨hElec, hOpt⟩ := synthesizeBoardSchematic_sound_and_globally_cost_optimal spec schem hs
      rw [← hBoardEq, placeAndRoutePcbaBoard_schem schem]
      exact ⟨hElec, hd, hOpt⟩

/-! ## Part 8: Excised `B_Cu` GND Pour Geometric Path-Connectivity Certificate (Split-Ground Immunity) -/

/-- All physical `B_Cu` copper exclusions on board `b`: every `%LPC*%` clear-polarity antipad cutout
    PLUS every non-plated mechanical drill hole (M3 mounting holes) cutout box. -/
def excisedPourObstacles (b : RoutedPcbaBoard) : List Box2DUm :=
  let npthBoxes : List Box2DUm :=
    (b.drills.filter (fun d => !d.isPlated)).map fun d =>
      let r : Int := Int.ofNat (d.drillUm / 2)
      { x1 := d.cxUm - r, y1 := d.cyUm - r, x2 := d.cxUm + r, y2 := d.cyUm + r }
  b.gndPour.antipadBoxes ++ npthBoxes

/-- Non-negative span `|b - a|` in micrometers (0 if `b < a`). -/
def intSpanUm (a b : Int) : Nat :=
  if intLeBool a b then (b - a).natAbs else 0

/-- Minimum side width (neck width, µm) of an axis-aligned copper corridor rectangle `r`. -/
def boxMinSpanUm (r : Box2DUm) : Nat :=
  let w := intSpanUm r.x1 r.x2
  let h := intSpanUm r.y1 r.y2
  if Nat.ble w h then w else h

/-- Maximum side length (µm) of an axis-aligned copper corridor rectangle `r`. -/
def boxMaxSpanUm (r : Box2DUm) : Nat :=
  let w := intSpanUm r.x1 r.x2
  let h := intSpanUm r.y1 r.y2
  if Nat.ble w h then h else w

/-- Exact `105°C` hot-copper (1 oz Cu, `660 µΩ/□`) series DC resistance upper bound (µΩ) of a
    copper corridor rectangle `r`. -/
def corridorRectResUohm (r : Box2DUm) : Nat :=
  let w := boxMinSpanUm r
  let l := boxMaxSpanUm r
  if w == 0 then 0 else (660 * l + w - 1) / w

/-- Additive `105°C` series copper DC resistance (µΩ) along a corridor rectangle chain. -/
def corridorChainResUohm : List Box2DUm → Nat
  | [] => 0
  | r :: rs => corridorRectResUohm r + corridorChainResUohm rs

theorem corridorChainResUohm_append (c1 c2 : List Box2DUm) :
    corridorChainResUohm (c1 ++ c2) = corridorChainResUohm c1 + corridorChainResUohm c2 := by
  induction c1 with
  | nil => exact (Nat.zero_add _).symm
  | cons r rs ih =>
    change corridorRectResUohm r + corridorChainResUohm (rs ++ c2) =
      (corridorRectResUohm r + corridorChainResUohm rs) + corridorChainResUohm c2
    rw [ih, Nat.add_assoc]

theorem corridorChainResUohm_reverse (c : List Box2DUm) :
    corridorChainResUohm c.reverse = corridorChainResUohm c := by
  have hAux : ∀ (ls acc : List Box2DUm),
      corridorChainResUohm (List.reverseAux ls acc) =
        corridorChainResUohm ls + corridorChainResUohm acc := by
    intro ls; induction ls with
    | nil => intro acc; exact (Nat.zero_add _).symm
    | cons r rs ih =>
      intro acc
      change corridorChainResUohm (List.reverseAux rs (r :: acc)) =
        (corridorRectResUohm r + corridorChainResUohm rs) + corridorChainResUohm acc
      rw [ih (r :: acc)]
      change corridorChainResUohm rs + (corridorRectResUohm r + corridorChainResUohm acc) = _
      rw [← Nat.add_assoc, Nat.add_comm (corridorChainResUohm rs) (corridorRectResUohm r), Nat.add_assoc]
  exact (hAux c []).trans (Nat.add_zero _)

/-- An axis-aligned copper rectangle `r` lies strictly inside `pourBox \ ⋃ obstacles` AND maintains
    at least `400 µm` IPC-2152 low-impedance copper neck width (`400 ≤ boxMinSpanUm r`). -/
def boxUnobstructedInPourBool (pourBox : Box2DUm) (obstacles : List Box2DUm) (r : Box2DUm) : Bool :=
  Nat.ble 400 (boxMinSpanUm r) && boxContainedBool r pourBox &&
    obstacles.all (fun o => boxDisjointBool r o)

/-- All bottom-layer `GND` (`netId == 0`) copper contact records `(cx, cy, contactBox)` of board `b`:
    every `GND` plated via AND every `GND` plated through-hole (`thtPlated`) barrel. -/
def gndBotContactPoints (b : RoutedPcbaBoard) : List (Int × Int × Box2DUm) :=
  let viaContacts :=
    (b.vias.filter (fun v => v.netId == 0)).map fun v => (v.cxUm, v.cyUm, viaPadBox v 0)
  let thtContacts :=
    (b.worldPads.filter (fun p => (p.netId == 0) && (p.layerKind == .thtPlated))).map fun p =>
      (p.cxUm, p.cyUm, worldPadBox p 0)
  viaContacts ++ thtContacts

/-- Right-margin vertical solid copper spine (`2150 µm` wide, strictly inside `pourBox` between
    the rightmost component boundary `W - 8000` and the right M3 mounting holes `W - 5600`,
    strictly outside all 4 M3 holes and all antipads). -/
def gndRightSpineBox (b : RoutedPcbaBoard) : Box2DUm :=
  let wInt : Int := Int.ofNat b.boardWUm
  let hInt : Int := Int.ofNat b.boardHUm
  { x1 := wInt - 7800, y1 := 1600, x2 := wInt - 5650, y2 := hInt - 1600 }

/-- Left-margin vertical solid copper spine (`700 µm` wide). -/
def gndLeftSpineBox (b : RoutedPcbaBoard) : Box2DUm :=
  let hInt : Int := Int.ofNat b.boardHUm
  { x1 := 1600, y1 := 1600, x2 := 2300, y2 := hInt - 1600 }

/-- Bottom-margin horizontal solid copper bridge linking `gndLeftSpineBox` and `gndRightSpineBox`. -/
def gndBottomSpineBox (b : RoutedPcbaBoard) : Box2DUm :=
  let wInt : Int := Int.ofNat b.boardWUm
  { x1 := 1600, y1 := 1600, x2 := wInt - 1600, y2 := 2300 }

/-- Top-margin horizontal solid copper bridge linking `gndLeftSpineBox` and `gndRightSpineBox`. -/
def gndTopSpineBox (b : RoutedPcbaBoard) : Box2DUm :=
  let wInt : Int := Int.ofNat b.boardWUm
  let hInt : Int := Int.ofNat b.boardHUm
  { x1 := 1600, y1 := hInt - 2300, x2 := wInt - 1600, y2 := hInt - 1600 }

private def intMaxLvs (a b : Int) : Int := if intLeBool a b then b else a
private def intMinLvs (a b : Int) : Int := if intLeBool a b then a else b

/-- Maximal-width vertical expansion of a valid horizontal copper strip `r` inside `pourBox \ ⋃ obs`:
    scans all obstacles overlapping `[r.x1, r.x2]` in `x` and expands `y1` downward to
    `max(pourBox.y1, max_{o below} (o.y2 + 1))` and `y2` upward to
    `min(pourBox.y2, min_{o above} (o.y1 - 1))`, accepting the expansion strictly when
    `boxUnobstructedInPourBool pourBox obs expanded && boxContainedBool r expanded` (`0` axioms). -/
def expandHStripToPourMax (pourBox : Box2DUm) (obs : List Box2DUm) (r : Box2DUm) : Box2DUm :=
  let (lo, hi) :=
    obs.foldl (fun (acc : Int × Int) o =>
      if !(intLtBool r.x2 o.x1 || intLtBool o.x2 r.x1) then
        if intLtBool o.y2 r.y1 then (intMaxLvs acc.1 (o.y2 + 1), acc.2)
        else if intLtBool r.y2 o.y1 then (acc.1, intMinLvs acc.2 (o.y1 - 1))
        else acc
      else acc) (pourBox.y1, pourBox.y2)
  let ny1 := if intLeBool lo r.y1 then lo else r.y1
  let ny2 := if intLeBool r.y2 hi then hi else r.y2
  let cand : Box2DUm := { x1 := r.x1, y1 := ny1, x2 := r.x2, y2 := ny2 }
  if boxUnobstructedInPourBool pourBox obs cand && boxContainedBool r cand then cand else r

/-- Maximal-width horizontal expansion of a valid vertical copper strip `r` inside `pourBox \ ⋃ obs`:
    scans all obstacles overlapping `[r.y1, r.y2]` in `y` and expands `x1` left to
    `max(pourBox.x1, max_{o left} (o.x2 + 1))` and `x2` right to
    `min(pourBox.x2, min_{o right} (o.x1 - 1))`, accepting the expansion strictly when
    `boxUnobstructedInPourBool pourBox obs expanded && boxContainedBool r expanded` (`0` axioms). -/
def expandVStripToPourMax (pourBox : Box2DUm) (obs : List Box2DUm) (r : Box2DUm) : Box2DUm :=
  let (lo, hi) :=
    obs.foldl (fun (acc : Int × Int) o =>
      if !(intLtBool r.y2 o.y1 || intLtBool o.y2 r.y1) then
        if intLtBool o.x2 r.x1 then (intMaxLvs acc.1 (o.x2 + 1), acc.2)
        else if intLtBool r.x2 o.x1 then (acc.1, intMinLvs acc.2 (o.x1 - 1))
        else acc
      else acc) (pourBox.x1, pourBox.x2)
  let nx1 := if intLeBool lo r.x1 then lo else r.x1
  let nx2 := if intLeBool r.x2 hi then hi else r.x2
  let cand : Box2DUm := { x1 := nx1, y1 := r.y1, x2 := nx2, y2 := r.y2 }
  if boxUnobstructedInPourBool pourBox obs cand && boxContainedBool r cand then cand else r

/-- Expand an individual corridor rectangle `r` along its minor (width) axis to maximal
    obstacle-free width inside `pourBox \ ⋃ obs` (preserving containment `r ⊆ r'`). -/
def expandCorridorBoxInPour (pourBox : Box2DUm) (obs : List Box2DUm) (r : Box2DUm) : Box2DUm :=
  let w := intSpanUm r.x1 r.x2
  let h := intSpanUm r.y1 r.y2
  if Nat.ble h w then expandHStripToPourMax pourBox obs r
  else expandVStripToPourMax pourBox obs r

/-- Expand every rectangle of a copper corridor chain to its maximal obstacle-free width in
    `pourBox \ ⋃ obs` (provably preserving `validCopperCorridorBool`, `0` axioms). -/
def expandCorridorChainInPour (pourBox : Box2DUm) (obs : List Box2DUm)
    (ch : List Box2DUm) : List Box2DUm :=
  ch.map (expandCorridorBoxInPour pourBox obs)

/-- Maximal obstacle-free expansion of `gndRightSpineBox b` inside `b.gndPour.pourBox \ ⋃ obs`. -/
def gndExpandedRightSpineBox (b : RoutedPcbaBoard) : Box2DUm :=
  expandVStripToPourMax b.gndPour.pourBox (excisedPourObstacles b) (gndRightSpineBox b)

/-- Executable check that consecutive rectangles in a copper corridor chain overlap. -/
def copperChainContiguousBool : List Box2DUm → Bool
  | [] => true
  | [_] => true
  | r1 :: r2 :: rest => !(boxDisjointBool r1 r2) && copperChainContiguousBool (r2 :: rest)

/-- Structural tail-box selector (definitional recursion for zero-axiom corridor proofs). -/
def lastBoxD (fallback : Box2DUm) : List Box2DUm → Box2DUm
  | [] => fallback
  | x :: xs => lastBoxD x xs

/-- Check that `chain` is a valid non-empty unobstructed copper corridor in `pourBox \ ⋃ obs`
    overlapping `startBox` at its head and `endBox` at its tail. -/
def validCopperCorridorBool (pourBox : Box2DUm) (obs : List Box2DUm)
    (startBox endBox : Box2DUm) : List Box2DUm → Bool
  | [] => false
  | r0 :: rest =>
    !(boxDisjointBool startBox r0) &&
    !(boxDisjointBool (lastBoxD r0 rest) endBox) &&
    (r0 :: rest).all (boxUnobstructedInPourBool pourBox obs) &&
    copperChainContiguousBool (r0 :: rest)

private def mkHCorridorStrip (xa xb y : Int) : Box2DUm :=
  let xLo := if intLeBool xa xb then xa else xb
  let xHi := if intLeBool xa xb then xb else xa
  { x1 := xLo - 200
    y1 := y - 200
    x2 := xHi + 200
    y2 := y + 200 }

private def mkVCorridorStrip (x ya yb : Int) : Box2DUm :=
  let yLo := if intLeBool ya yb then ya else yb
  let yHi := if intLeBool ya yb then yb else ya
  { x1 := x - 200
    y1 := yLo - 200
    x2 := x + 200
    y2 := yHi + 200 }

private def mkHStripBounds (xLo xHi y : Int) : Box2DUm :=
  { x1 := xLo, y1 := y - 200, x2 := xHi, y2 := y + 200 }

private def mkVStripBounds (x yLo yHi : Int) : Box2DUm :=
  { x1 := x - 200, y1 := yLo, x2 := x + 200, y2 := yHi }

/-- Zero-axiom lemma: `expandHStripToPourMax` always contains its input and preserves unobstructedness. -/
theorem expandHStripToPourMax_contains_and_unobstructed
    (pb : Box2DUm) (obs : List Box2DUm) (r : Box2DUm) :
    boxContainedBool r (expandHStripToPourMax pb obs r) = true ∧
    (boxUnobstructedInPourBool pb obs r = true →
      boxUnobstructedInPourBool pb obs (expandHStripToPourMax pb obs r) = true) := by
  have hBleRefl : ∀ n : Nat, Nat.ble n n = true := by
    intro n; induction n with | zero => rfl | succ _ ih => exact ih
  have hIntLeRefl : ∀ z : Int, intLeBool z z = true := fun z => by
    cases z with | ofNat m => exact hBleRefl m | negSucc m => exact hBleRefl m
  have hContRefl : ∀ bx : Box2DUm, boxContainedBool bx bx = true := fun bx => by
    unfold boxContainedBool
    rw [hIntLeRefl bx.x1, hIntLeRefl bx.x2, hIntLeRefl bx.y1, hIntLeRefl bx.y2]; rfl
  have hAnd : ∀ {a c : Bool}, (a && c) = true → a = true ∧ c = true := fun {a c} h => by
    cases a with | false => exact nomatch h | true => exact ⟨rfl, h⟩
  unfold expandHStripToPourMax
  dsimp only
  cases hG : (boxUnobstructedInPourBool pb obs _ && boxContainedBool r _) with
  | true =>
    rw [if_pos rfl]
    have ⟨hU, hC⟩ := hAnd hG
    exact ⟨hC, fun _ => hU⟩
  | false =>
    rw [if_neg Bool.noConfusion]
    exact ⟨hContRefl r, fun h => h⟩

/-- Zero-axiom lemma: `expandVStripToPourMax` always contains its input and preserves unobstructedness. -/
theorem expandVStripToPourMax_contains_and_unobstructed
    (pb : Box2DUm) (obs : List Box2DUm) (r : Box2DUm) :
    boxContainedBool r (expandVStripToPourMax pb obs r) = true ∧
    (boxUnobstructedInPourBool pb obs r = true →
      boxUnobstructedInPourBool pb obs (expandVStripToPourMax pb obs r) = true) := by
  have hBleRefl : ∀ n : Nat, Nat.ble n n = true := by
    intro n; induction n with | zero => rfl | succ _ ih => exact ih
  have hIntLeRefl : ∀ z : Int, intLeBool z z = true := fun z => by
    cases z with | ofNat m => exact hBleRefl m | negSucc m => exact hBleRefl m
  have hContRefl : ∀ bx : Box2DUm, boxContainedBool bx bx = true := fun bx => by
    unfold boxContainedBool
    rw [hIntLeRefl bx.x1, hIntLeRefl bx.x2, hIntLeRefl bx.y1, hIntLeRefl bx.y2]; rfl
  have hAnd : ∀ {a c : Bool}, (a && c) = true → a = true ∧ c = true := fun {a c} h => by
    cases a with | false => exact nomatch h | true => exact ⟨rfl, h⟩
  unfold expandVStripToPourMax
  dsimp only
  cases hG : (boxUnobstructedInPourBool pb obs _ && boxContainedBool r _) with
  | true =>
    rw [if_pos rfl]
    have ⟨hU, hC⟩ := hAnd hG
    exact ⟨hC, fun _ => hU⟩
  | false =>
    rw [if_neg Bool.noConfusion]
    exact ⟨hContRefl r, fun h => h⟩

private theorem boxDisjointBool_false_of_contained_left
    {a a' b : Box2DUm}
    (hCont : boxContainedBool a a' = true)
    (hOv : boxDisjointBool a b = false) :
    boxDisjointBool a' b = false := by
  have hBleTrans : ∀ (x y z : Nat), Nat.ble x y = true → Nat.ble y z = true → Nat.ble x z = true := by
    intro x; induction x with
    | zero => intro _ z _ _; cases z <;> rfl
    | succ x0 ih =>
      intro y z h1 h2
      cases y with
      | zero => exact nomatch h1
      | succ y0 =>
        cases z with
        | zero => exact nomatch h2
        | succ z0 => exact ih y0 z0 h1 h2
  have hIntLtOfLeLt : ∀ (x y z : Int), intLeBool x y = true → intLtBool y z = true → intLtBool x z = true := by
    intro x y z h1 h2
    cases x with
    | ofNat m =>
      cases y with
      | ofNat k =>
        cases z with
        | ofNat n => exact hBleTrans (m + 1) (k + 1) n h1 h2
        | negSucc _ => exact nomatch h2
      | negSucc _ => exact nomatch h1
    | negSucc m =>
      cases y with
      | ofNat k =>
        cases z with
        | ofNat _ => rfl
        | negSucc _ => exact nomatch h2
      | negSucc k =>
        cases z with
        | ofNat _ => rfl
        | negSucc n => exact hBleTrans (n + 1) k m h2 h1
  have hIntLtOfLtLe : ∀ (x y z : Int), intLtBool x y = true → intLeBool y z = true → intLtBool x z = true := by
    intro x y z h1 h2
    cases x with
    | ofNat m =>
      cases y with
      | ofNat k =>
        cases z with
        | ofNat n => exact hBleTrans (m + 1) k n h1 h2
        | negSucc _ => exact nomatch h2
      | negSucc _ => exact nomatch h1
    | negSucc m =>
      cases y with
      | ofNat k =>
        cases z with
        | ofNat _ => rfl
        | negSucc _ => exact nomatch h2
      | negSucc k =>
        cases z with
        | ofNat _ => rfl
        | negSucc n =>
          have hSucc : Nat.ble (n + 1) (k + 1) = true := h2
          exact hBleTrans (n + 1) (k + 1) m hSucc h1
  have hAnd : ∀ {u v : Bool}, (u && v) = true → u = true ∧ v = true := fun {u v} h => by
    cases u with | false => exact nomatch h | true => exact ⟨rfl, h⟩
  unfold boxContainedBool at hCont
  have ⟨h123, hy2⟩ := hAnd hCont
  have ⟨h12, hy1⟩ := hAnd h123
  have ⟨hx1, hx2⟩ := hAnd h12
  cases hD : boxDisjointBool a' b with
  | false => rfl
  | true =>
    unfold boxDisjointBool at hD hOv
    have hOrElim : ∀ {u v : Bool}, (u || v) = true → u = true ∨ v = true := fun {u v} h => by
      cases u with | true => exact .inl rfl | false => exact .inr h
    have hOrFalse : ∀ {u v : Bool}, (u || v) = false → u = false ∧ v = false := fun {u v} h => by
      cases u with | true => exact nomatch h | false => exact ⟨rfl, h⟩
    have ⟨hO123, hO4⟩ := hOrFalse hOv
    have ⟨hO12, hO3⟩ := hOrFalse hO123
    have ⟨hO1, hO2⟩ := hOrFalse hO12
    cases hOrElim hD with
    | inr hd4 =>
      have hc := hIntLtOfLtLe b.y2 a'.y1 a.y1 hd4 hy1
      rw [hc] at hO4; exact nomatch hO4
    | inl hd123 =>
      cases hOrElim hd123 with
      | inr hd3 =>
        have hc := hIntLtOfLeLt a.y2 a'.y2 b.y1 hy2 hd3
        rw [hc] at hO3; exact nomatch hO3
      | inl hd12 =>
        cases hOrElim hd12 with
        | inr hd2 =>
          have hc := hIntLtOfLtLe b.x2 a'.x1 a.x1 hd2 hx1
          rw [hc] at hO2; exact nomatch hO2
        | inl hd1 =>
          have hc := hIntLtOfLeLt a.x2 a'.x2 b.x1 hx2 hd1
          rw [hc] at hO1; exact nomatch hO1

/-- **Theorem TKP-L8 (`expandCorridorChainInPour_preserves_valid`, `0` axioms)**:
    Maximal-width obstacle-free corridor expansion `expandCorridorChainInPour` strictly preserves
    `validCopperCorridorBool` (endpoint overlaps, `≥ 400 µm` neck width, pour containment, obstacle
    disjointness, and rectangle-to-rectangle contiguity) for ANY `startBox`, `endBox`, and `ch`. -/
theorem expandCorridorChainInPour_preserves_valid
    (pb : Box2DUm) (obs : List Box2DUm) (startBox endBox : Box2DUm) (ch : List Box2DUm)
    (hValid : validCopperCorridorBool pb obs startBox endBox ch = true) :
    validCopperCorridorBool pb obs startBox endBox (expandCorridorChainInPour pb obs ch) = true := by
  have hAnd : ∀ {u v : Bool}, (u && v) = true → u = true ∧ v = true := fun {u v} h => by
    cases u with | false => exact nomatch h | true => exact ⟨rfl, h⟩
  have hNotTrue : ∀ {u : Bool}, (!u) = true → u = false := fun {u} h => by
    cases u with | false => rfl | true => exact nomatch h
  have hDisjSymm : ∀ a c : Box2DUm, boxDisjointBool a c = boxDisjointBool c a := fun a c => by
    unfold boxDisjointBool
    cases intLtBool a.x2 c.x1 <;> cases intLtBool c.x2 a.x1 <;>
    cases intLtBool a.y2 c.y1 <;> cases intLtBool c.y2 a.y1 <;> rfl
  have hBoxProp : ∀ r : Box2DUm,
      boxContainedBool r (expandCorridorBoxInPour pb obs r) = true ∧
      (boxUnobstructedInPourBool pb obs r = true →
        boxUnobstructedInPourBool pb obs (expandCorridorBoxInPour pb obs r) = true) := by
    intro r; unfold expandCorridorBoxInPour; dsimp only
    cases Nat.ble (intSpanUm r.y1 r.y2) (intSpanUm r.x1 r.x2) with
    | true => exact expandHStripToPourMax_contains_and_unobstructed pb obs r
    | false => exact expandVStripToPourMax_contains_and_unobstructed pb obs r
  have hLastMap : ∀ (r0 : Box2DUm) (rest : List Box2DUm),
      lastBoxD (expandCorridorBoxInPour pb obs r0) (rest.map (expandCorridorBoxInPour pb obs)) =
        expandCorridorBoxInPour pb obs (lastBoxD r0 rest) := by
    intro r0 rest; induction rest generalizing r0 with
    | nil => rfl
    | cons r1 rs ih => exact ih r1
  have hAllMap : ∀ (ls : List Box2DUm),
      ls.all (boxUnobstructedInPourBool pb obs) = true →
      (ls.map (expandCorridorBoxInPour pb obs)).all (boxUnobstructedInPourBool pb obs) = true := by
    intro ls; induction ls with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro h
      dsimp only [List.all] at h
      have ⟨hx, hxs⟩ := hAnd h
      dsimp only [List.map, List.all]
      rw [(hBoxProp x).2 hx, ih hxs]; rfl
  have hContigMap : ∀ (ls : List Box2DUm),
      copperChainContiguousBool ls = true →
      copperChainContiguousBool (ls.map (expandCorridorBoxInPour pb obs)) = true := by
    intro ls; induction ls with
    | nil => intro _; rfl
    | cons r1 rest ih =>
      cases rest with
      | nil => intro _; rfl
      | cons r2 tl =>
        intro h
        dsimp only [copperChainContiguousBool] at h
        have ⟨hAdj, hTl⟩ := hAnd h
        have hOv1 : boxDisjointBool (expandCorridorBoxInPour pb obs r1) r2 = false :=
          boxDisjointBool_false_of_contained_left (hBoxProp r1).1 (hNotTrue hAdj)
        have hOv2 : boxDisjointBool (expandCorridorBoxInPour pb obs r2) (expandCorridorBoxInPour pb obs r1) = false :=
          boxDisjointBool_false_of_contained_left (hBoxProp r2).1 ((hDisjSymm r2 _).trans hOv1)
        have hOv : boxDisjointBool (expandCorridorBoxInPour pb obs r1) (expandCorridorBoxInPour pb obs r2) = false :=
          (hDisjSymm _ _).trans hOv2
        dsimp only [List.map, copperChainContiguousBool]
        have hRec := ih hTl
        dsimp only [List.map] at hRec
        rw [hOv, hRec]; rfl
  cases ch with
  | nil => exact nomatch hValid
  | cons r0 rest =>
    unfold validCopperCorridorBool at hValid
    have ⟨h123, hCont⟩ := hAnd hValid
    have ⟨h12, hAll⟩ := hAnd h123
    have ⟨hStart, hEnd⟩ := hAnd h12
    have hStart' : boxDisjointBool startBox (expandCorridorBoxInPour pb obs r0) = false :=
      (hDisjSymm _ _).trans (boxDisjointBool_false_of_contained_left (hBoxProp r0).1
        ((hDisjSymm r0 startBox).trans (hNotTrue hStart)))
    have hEnd' : boxDisjointBool (lastBoxD (expandCorridorBoxInPour pb obs r0) (rest.map (expandCorridorBoxInPour pb obs))) endBox = false := by
      rw [hLastMap r0 rest]
      exact boxDisjointBool_false_of_contained_left (hBoxProp (lastBoxD r0 rest)).1 (hNotTrue hEnd)
    have hAll' := hAllMap (r0 :: rest) hAll
    dsimp only [List.map] at hAll'
    have hCont' := hContigMap (r0 :: rest) hCont
    dsimp only [List.map] at hCont'
    unfold expandCorridorChainInPour
    dsimp only [List.map, validCopperCorridorBool]
    rw [hStart', hEnd', hAll', hCont']; rfl

/-- Constructive geometric corridor witness finder from a `GND` contact `(gx, gy, gBox)` to
    `rightSpine` strictly inside `pourBox \ ⋃ obs` with certified `≥ 400 µm` copper neck width:
    tries direct East corridor (passing cleanly through `500 µm` IPC-2221B THT thermal-relief
    spokes), 2-segment L-corridors via clear row/perimeter `y`-highways, and West-escape corridors
    via the left+bottom solid copper perimeter frame. Fast in kernel WHNF! -/
def findGndCorridorToSpine (b : RoutedPcbaBoard) (obs : List Box2DUm)
    (gx gy : Int) (gBox : Box2DUm) : Option (List Box2DUm) :=
  let pb := b.gndPour.pourBox
  let rSpine := gndRightSpineBox b
  let lSpine := gndLeftSpineBox b
  let bSpine := gndBottomSpineBox b
  let rxMid : Int := rSpine.x1 + 250
  let lxMid : Int := lSpine.x2 - 250
  let yBot : Int := 1950
  let yTop : Int := Int.ofNat b.boardHUm - 1950
  let cands : List (List Box2DUm) :=
    [ [mkHCorridorStrip gx rxMid gy]
    , [mkHCorridorStrip lxMid gx gy, lSpine, bSpine] ] ++
    ([1400, -1400, 2000, -2000, 2600, -2600, 3200, -3200, 4000, -4000].map fun (dy : Int) =>
      let yH := gy + dy
      [mkVCorridorStrip gx gy yH, mkHCorridorStrip gx rxMid yH]) ++
    ([1400, -1400, 2000, -2000, 2600, -2600, 3200, -3200].map fun (dy : Int) =>
      let yH := gy + dy
      [mkVCorridorStrip gx gy yH, mkHCorridorStrip lxMid gx yH, lSpine, bSpine]) ++
    [ [mkVCorridorStrip gx gy yBot, mkHCorridorStrip gx rxMid yBot]
    , [mkVCorridorStrip gx gy yTop, mkHCorridorStrip gx rxMid yTop] ]
  cands.find? (fun ch => validCopperCorridorBool pb obs gBox rSpine ch)

private def expandAndSplitHStrip (pb : Box2DUm) (obs : List Box2DUm) (r : Box2DUm) : List Box2DUm :=
  let w := intSpanUm r.x1 r.x2
  let h := intSpanUm r.y1 r.y2
  let base := expandCorridorBoxInPour pb obs r
  if Nat.ble h w && Nat.ble 4500 w then
    let x1 := r.x1
    let x2 := r.x2
    let xm := x1 + Int.ofNat (w / 2)
    let mkSegs (xs : List (Int × Int)) : List Box2DUm :=
      xs.map fun (a, c) => expandHStripToPourMax pb obs { x1 := a, y1 := r.y1, x2 := c, y2 := r.y2 }
    let cands : List (List Box2DUm) :=
      [ mkSegs [(x1, x1 + 1900), (x1 + 1500, x2)]
      , mkSegs [(x1, x2 - 1500), (x2 - 1900, x2)]
      , mkSegs [(x1, x1 + 1900), (x1 + 1500, x2 - 1500), (x2 - 1900, x2)]
      , mkSegs [(x1, xm + 200), (xm - 200, x2)] ]
    cands.foldl (fun best cand =>
      if cand.all (boxUnobstructedInPourBool pb obs) && copperChainContiguousBool cand &&
         Nat.ble (corridorChainResUohm cand + 1) (corridorChainResUohm best) then cand else best) [base]
  else [base]

private def expandAndSplitChain (pb : Box2DUm) (obs : List Box2DUm) (ch : List Box2DUm) : List Box2DUm :=
  ch.foldr (fun box acc => expandAndSplitHStrip pb obs box ++ acc) []

private def pickBestValidCorridor (pb : Box2DUm) (obs : List Box2DUm) (gBox rSpine : Box2DUm)
    (initBest : List Box2DUm) (cands : List (List Box2DUm)) : List Box2DUm :=
  cands.foldl (fun best cand =>
    if validCopperCorridorBool pb obs gBox rSpine cand &&
       Nat.ble (corridorChainResUohm cand + 1) (corridorChainResUohm best) then
      cand
    else best) initBest

/-- Maximal-width obstacle-free corridor finder returning the lowest-resistance certified copper
    corridor from `(gx, gy, gBox)` to `gndRightSpineBox b` inside `pourBox \ ⋃ obs`:
    expands the seed corridor via `expandCorridorChainInPour` and also evaluates pinch-split East,
    offset East L-corridors (`±500..±4000 µm` + top/bottom perimeter), and West-escape corridors
    (pre-filtering raw candidates for fast evaluation), strictly guaranteeing
    `validCopperCorridorBool pb obs gBox rSpine ch = true` (`0` axioms). -/
def findExpandedGndCorridorToSpine (b : RoutedPcbaBoard) (obs : List Box2DUm)
    (gx gy : Int) (gBox : Box2DUm) : Option (List Box2DUm) :=
  match findGndCorridorToSpine b obs gx gy gBox with
  | none => none
  | some seed =>
    let pb := b.gndPour.pourBox
    let rSpine := gndRightSpineBox b
    let lSpine := gndLeftSpineBox b
    let bSpine := gndBottomSpineBox b
    let tSpine := gndTopSpineBox b
    let rxMid : Int := rSpine.x1 + 250
    let lxMid : Int := lSpine.x2 - 250
    let yBot : Int := 1950
    let yTop : Int := Int.ofNat b.boardHUm - 1950
    let baseExp := expandCorridorChainInPour pb obs seed
    let rawCands : List (List Box2DUm) :=
      [ [mkHCorridorStrip gx rxMid gy]
      , [mkHCorridorStrip gx (gx + 1750) gy, mkHCorridorStrip (gx + 1500) rxMid gy]
      , [mkHCorridorStrip lxMid gx gy, lSpine, bSpine]
      , [mkHCorridorStrip lxMid gx gy, lSpine, tSpine] ] ++
      ([500, -500, 1000, -1000, 1400, -1400, 2000, -2000, 2600, -2600, 3200, -3200, 4000, -4000].map fun (dy : Int) =>
        let yH := gy + dy
        [mkVCorridorStrip gx gy yH, mkHCorridorStrip gx rxMid yH]) ++
      [ [mkVCorridorStrip gx gy yBot, mkHCorridorStrip gx rxMid yBot]
      , [mkVCorridorStrip gx gy yTop, mkHCorridorStrip gx rxMid yTop] ]
    let validRaw := rawCands.filter (fun c => validCopperCorridorBool pb obs gBox rSpine c)
    let expCands :=
      (expandAndSplitChain pb obs seed) ::
      validRaw.foldr (fun c acc =>
        let e1 := expandCorridorChainInPour pb obs c
        let e2 := expandAndSplitChain pb obs c
        e1 :: e2 :: acc) []
    some (pickBestValidCorridor pb obs gBox rSpine baseExp expCands)

/-- Exact zero-axiom soundness of `findExpandedGndCorridorToSpine`: every returned expanded corridor
    is a certified `validCopperCorridorBool` reaching `gndRightSpineBox b` (`0` axioms). -/
theorem findExpandedGndCorridorToSpine_sound
    (b : RoutedPcbaBoard) (obs : List Box2DUm) (gx gy : Int) (gBox : Box2DUm) (ch : List Box2DUm)
    (hFound : findExpandedGndCorridorToSpine b obs gx gy gBox = some ch) :
    validCopperCorridorBool b.gndPour.pourBox obs gBox (gndRightSpineBox b) ch = true := by
  have hAnd : ∀ {u v : Bool}, (u && v) = true → u = true ∧ v = true := fun {u v} h => by
    cases u with | false => exact nomatch h | true => exact ⟨rfl, h⟩
  have hFindSome : ∀ {α : Type} (p : α → Bool) (xs : List α) {y : α},
      xs.find? p = some y → p y = true := by
    intro α p xs; induction xs with
    | nil => intro _ h; exact nomatch h
    | cons a tl ih =>
      intro y h; dsimp only [List.find?] at h
      cases hpa : p a with
      | true => rw [hpa] at h; exact Option.some.inj h ▸ hpa
      | false => rw [hpa] at h; exact ih h
  have hPick : ∀ (pb gB rS : Box2DUm) (initB : List Box2DUm) (cs : List (List Box2DUm)),
      validCopperCorridorBool pb obs gB rS initB = true →
      validCopperCorridorBool pb obs gB rS (pickBestValidCorridor pb obs gB rS initB cs) = true := by
    intro pb gB rS initB cs; induction cs generalizing initB with
    | nil => intro h; exact h
    | cons c rest ih =>
      intro hInit
      unfold pickBestValidCorridor; dsimp only [List.foldl]
      cases hG : (validCopperCorridorBool pb obs gB rS c &&
                  Nat.ble (corridorChainResUohm c + 1) (corridorChainResUohm initB)) with
      | true =>
        rw [if_pos rfl]
        exact ih c (hAnd hG).1
      | false =>
        rw [if_neg Bool.noConfusion]
        exact ih initB hInit
  unfold findExpandedGndCorridorToSpine at hFound
  cases hSeed : findGndCorridorToSpine b obs gx gy gBox with
  | none => rw [hSeed] at hFound; exact nomatch hFound
  | some seed =>
    rw [hSeed] at hFound; dsimp only at hFound
    have hSeedValid : validCopperCorridorBool b.gndPour.pourBox obs gBox (gndRightSpineBox b) seed = true :=
      hFindSome _ _ hSeed
    have hBaseValid := expandCorridorChainInPour_preserves_valid
      b.gndPour.pourBox obs gBox (gndRightSpineBox b) seed hSeedValid
    have hEq := Option.some.inj hFound
    rw [← hEq]
    exact hPick b.gndPour.pourBox gBox (gndRightSpineBox b) _ _ hBaseValid

/-- Exact ceiling upper bound on harmonic parallel resistance `R₁ · R₂ / (R₁ + R₂)` in µΩ (`0` axioms). -/
def parallelResUohm (r1 r2 : Nat) : Nat :=
  if r1 + r2 == 0 then 0 else (r1 * r2 + r1 + r2 - 1) / (r1 + r2)

/-- Executable predicate certifying that two copper corridor chains `c1` and `c2` are strictly
    interior-disjoint (every rectangle of `c1` is disjoint from every rectangle of `c2`). -/
def corridorChainsInteriorDisjointBool (c1 c2 : List Box2DUm) : Bool :=
  c1.all fun b1 => c2.all fun b2 => boxDisjointBool b1 b2

private def findBestValidCorridorFromCands (pb : Box2DUm) (obs : List Box2DUm)
    (gBox rSpine : Box2DUm) (cands : List (List Box2DUm)) : Option (List Box2DUm) :=
  cands.foldl (fun acc cand =>
    if validCopperCorridorBool pb obs gBox rSpine cand then
      match acc with
      | none => some cand
      | some best =>
        if Nat.ble (corridorChainResUohm cand + 1) (corridorChainResUohm best) then some cand else some best
    else acc) none

private def mergeParallelPairOpt
    (a o : Option (List Box2DUm × List Box2DUm)) : Option (List Box2DUm × List Box2DUm) :=
  match o with
  | none => a
  | some (x1, x2) =>
    let rNew := parallelResUohm (corridorChainResUohm x1) (corridorChainResUohm x2)
    match a with
    | none => some (x1, x2)
    | some (b1, b2) =>
      let rBest := parallelResUohm (corridorChainResUohm b1) (corridorChainResUohm b2)
      if Nat.ble (rNew + 1) rBest then some (x1, x2) else some (b1, b2)

private def checkParallelPairOpt (pb : Box2DUm) (obs : List Box2DUm) (gBox rSpine : Box2DUm)
    (o1 o2 : Option (List Box2DUm)) : Option (List Box2DUm × List Box2DUm) :=
  match o1, o2 with
  | some c1, some c2 =>
    if validCopperCorridorBool pb obs gBox rSpine c1 &&
       validCopperCorridorBool pb obs gBox rSpine c2 &&
       corridorChainsInteriorDisjointBool c1 c2 then
      some (c1, c2)
    else none
  | _, _ => none

/-- Parallel 2-corridor disjoint ground-return witness finder: searches for TWO strictly
    interior-disjoint expanded corridors `(c1, c2)` inside `pourBox \ ⋃ obs` connecting `gBox` to
    `gndRightSpineBox b` using half-plane-partitioned North+South (`y ≥ gy+1` vs `y ≤ gy-1`) and
    East+West (`x ≥ gx+1, y ≥ 2400` vs `x ≤ gx-1` + perimeter frame) exits so neither corridor
    cannibalizes the other's open copper plane, falling back cleanly to `(singleBest, none)` when
    only 1 path exists (`0` axioms). -/
def findParallelGndCorridorsToSpine (b : RoutedPcbaBoard) (obs : List Box2DUm)
    (gx gy : Int) (gBox : Box2DUm) : Option (List Box2DUm × Option (List Box2DUm)) :=
  match findExpandedGndCorridorToSpine b obs gx gy gBox with
  | none => none
  | some singleBest =>
    let pb := b.gndPour.pourBox
    let rSpine := gndRightSpineBox b
    let lSpine := gndLeftSpineBox b
    let bSpine := gndBottomSpineBox b
    let tSpine := gndTopSpineBox b
    let rxMid : Int := rSpine.x1 + 250
    let lxMid : Int := lSpine.x2 - 250
    let yBot : Int := 1950
    let yTop : Int := Int.ofNat b.boardHUm - 1950
    -- Partitioned half-plane pour boxes (`⊆ pb`) guaranteeing disjoint maximal-width expansion!
    let pbNorth : Box2DUm := { pb with y1 := intMaxLvs pb.y1 (gy + 1) }
    let pbSouth : Box2DUm := { pb with y2 := intMinLvs pb.y2 (gy - 1) }
    let pbEastAboveBot : Box2DUm := { pb with x1 := intMaxLvs pb.x1 (gx + 1), y1 := intMaxLvs pb.y1 2400 }
    let pbEastBelowTop : Box2DUm := { pb with x1 := intMaxLvs pb.x1 (gx + 1), y2 := intMinLvs pb.y2 (Int.ofNat b.boardHUm - 2400) }
    let expandValidInSub (subPb : Box2DUm) (curObs : List Box2DUm) (seeds : List (List Box2DUm)) :
        Option (List Box2DUm) :=
      let validSeeds := seeds.filter (fun c => validCopperCorridorBool subPb curObs gBox rSpine c)
      let expCands := validSeeds.foldr (fun c acc =>
        let e1 := expandCorridorChainInPour subPb curObs c
        let e2 := expandAndSplitChain subPb curObs c
        e1 :: e2 :: acc) []
      findBestValidCorridorFromCands pb curObs gBox rSpine expCands
    -- 1. North (`y ≥ gy+1`) vs South (`y ≤ gy-1`) half-plane corridors (works for BOTH SMD vias AND 4-spoke THT pads!)
    let northSeeds : List (List Box2DUm) :=
      [ [{ x1 := gx - 200, y1 := gy + 1, x2 := rxMid + 200, y2 := gy + 401 }] ] ++
      ([1200, 1750, 2200, 2800, 3600].map fun (dy : Int) =>
        let yH := gy + dy
        [mkVStripBounds gx (gy + 1) (yH + 200), mkHCorridorStrip gx rxMid yH]) ++
      [ [mkVStripBounds gx (gy + 1) (yTop + 200), mkHCorridorStrip gx rxMid yTop] ]
    let southSeeds : List (List Box2DUm) :=
      [ [{ x1 := gx - 200, y1 := gy - 401, x2 := rxMid + 200, y2 := gy - 1 }] ] ++
      ([1200, 1750, 2200, 2800, 3600].map fun (dy : Int) =>
        let yH := gy - dy
        [mkVStripBounds gx (yH - 200) (gy - 1), mkHCorridorStrip gx rxMid yH]) ++
      [ [mkVStripBounds gx (yBot - 200) (gy - 1), mkHCorridorStrip gx rxMid yBot] ]
    -- 2. East (`x ≥ gx+1`) vs West (`x ≤ gx-1` + perimeter) corridors
    let eastSeeds : List (List Box2DUm) :=
      [ [mkHStripBounds (gx + 1) (rxMid + 200) gy]
      , [mkHStripBounds (gx + 1) (gx + 1850) gy, mkHStripBounds (gx + 1450) (rxMid + 200) gy] ] ++
      ([1000, -1000, 1750, -1750].map fun (dy : Int) =>
        let yH := gy + dy
        [mkHStripBounds (gx + 1) (gx + 401) gy, mkVCorridorStrip (gx + 201) gy yH, mkHCorridorStrip (gx + 201) rxMid yH])
    let westBotSeeds : List (List Box2DUm) :=
      [ [mkHStripBounds (lxMid - 200) (gx - 1) gy, lSpine, bSpine]
      , [mkHStripBounds (gx - 1850) (gx - 1) gy, mkHStripBounds (lxMid - 200) (gx - 1450) gy, lSpine, bSpine] ] ++
      ([1750, -1750].map fun (dy : Int) =>
        let yH := gy + dy
        [mkHStripBounds (gx - 401) (gx - 1) gy, mkVCorridorStrip (gx - 201) gy yH, mkHCorridorStrip lxMid (gx - 201) yH, lSpine, bSpine])
    let westTopSeeds : List (List Box2DUm) :=
      [ [mkHStripBounds (lxMid - 200) (gx - 1) gy, lSpine, tSpine]
      , [mkHStripBounds (gx - 1850) (gx - 1) gy, mkHStripBounds (lxMid - 200) (gx - 1450) gy, lSpine, tSpine] ]
    let nsPair := checkParallelPairOpt pb obs gBox rSpine
      (expandValidInSub pbNorth obs northSeeds) (expandValidInSub pbSouth obs southSeeds)
    let ewBotPair :=
      match expandValidInSub pbEastAboveBot obs eastSeeds with
      | none => none
      | some cE =>
        checkParallelPairOpt pb obs gBox rSpine (some cE) (expandValidInSub pb (cE ++ obs) westBotSeeds)
    let ewTopPair :=
      match expandValidInSub pbEastBelowTop obs eastSeeds with
      | none => none
      | some cE =>
        checkParallelPairOpt pb obs gBox rSpine (some cE) (expandValidInSub pb (cE ++ obs) westTopSeeds)
    let bestPair := mergeParallelPairOpt (mergeParallelPairOpt nsPair ewBotPair) ewTopPair
    match bestPair with
    | none => some (singleBest, none)
    | some (c1, c2) =>
      let rPar := parallelResUohm (corridorChainResUohm c1) (corridorChainResUohm c2)
      if Nat.ble rPar (corridorChainResUohm singleBest) then
        some (c1, some c2)
      else
        some (singleBest, none)

/-- **Theorem TKP-L9 (`findParallelGndCorridorsToSpine_sound`, `0` axioms)**:
    Whenever `findParallelGndCorridorsToSpine` returns a parallel 2-corridor witness `some (c1, some c2)`,
    BOTH `c1` and `c2` are independently certified `validCopperCorridorBool` corridors inside
    `b.gndPour.pourBox \ ⋃ obs` reaching `gndRightSpineBox b`, AND they are strictly
    interior-disjoint (`corridorChainsInteriorDisjointBool c1 c2 = true`) (`0` axioms). -/
theorem findParallelGndCorridorsToSpine_sound
    (b : RoutedPcbaBoard) (obs : List Box2DUm) (gx gy : Int) (gBox : Box2DUm)
    (c1 c2 : List Box2DUm)
    (hFound : findParallelGndCorridorsToSpine b obs gx gy gBox = some (c1, some c2)) :
    validCopperCorridorBool b.gndPour.pourBox obs gBox (gndRightSpineBox b) c1 = true ∧
    validCopperCorridorBool b.gndPour.pourBox obs gBox (gndRightSpineBox b) c2 = true ∧
    corridorChainsInteriorDisjointBool c1 c2 = true := by
  have hAnd : ∀ {u v : Bool}, (u && v) = true → u = true ∧ v = true := fun {u v} h => by
    cases u with | false => exact nomatch h | true => exact ⟨rfl, h⟩
  let P (pr : List Box2DUm × List Box2DUm) : Prop :=
    validCopperCorridorBool b.gndPour.pourBox obs gBox (gndRightSpineBox b) pr.1 = true ∧
    validCopperCorridorBool b.gndPour.pourBox obs gBox (gndRightSpineBox b) pr.2 = true ∧
    corridorChainsInteriorDisjointBool pr.1 pr.2 = true
  have hMk : ∀ (o1 o2 : Option (List Box2DUm)) (pr : List Box2DUm × List Box2DUm),
      checkParallelPairOpt b.gndPour.pourBox obs gBox (gndRightSpineBox b) o1 o2 = some pr → P pr := by
    intro o1 o2 pr h
    unfold checkParallelPairOpt at h
    cases o1 with
    | none => exact nomatch h
    | some x1 =>
      cases o2 with
      | none => exact nomatch h
      | some x2 =>
        dsimp only at h
        cases hG : (validCopperCorridorBool b.gndPour.pourBox obs gBox (gndRightSpineBox b) x1 &&
                    validCopperCorridorBool b.gndPour.pourBox obs gBox (gndRightSpineBox b) x2 &&
                    corridorChainsInteriorDisjointBool x1 x2) with
        | false => rw [hG] at h; exact nomatch h
        | true =>
          rw [hG] at h
          have hEq := Option.some.inj h
          have ⟨h12, hDisj⟩ := hAnd hG
          have ⟨h1, h2⟩ := hAnd h12
          rw [← hEq]; exact ⟨h1, h2, hDisj⟩
  have hMerge : ∀ (a o : Option (List Box2DUm × List Box2DUm)),
      (∀ pr, a = some pr → P pr) → (∀ pr, o = some pr → P pr) →
      ∀ pr, mergeParallelPairOpt a o = some pr → P pr := by
    intro a o ha ho pr hRes
    unfold mergeParallelPairOpt at hRes
    cases o with
    | none => exact ha pr hRes
    | some p0 =>
      cases p0 with
      | mk x1 x2 =>
        have hP0 : P (x1, x2) := ho (x1, x2) rfl
        cases a with
        | none => exact Option.some.inj hRes ▸ hP0
        | some a0 =>
          cases a0 with
          | mk b1 b2 =>
            have hPa : P (b1, b2) := ha (b1, b2) rfl
            dsimp only at hRes
            cases hCmp : Nat.ble (parallelResUohm (corridorChainResUohm x1) (corridorChainResUohm x2) + 1)
                                 (parallelResUohm (corridorChainResUohm b1) (corridorChainResUohm b2)) with
            | true => rw [hCmp] at hRes; exact Option.some.inj hRes ▸ hP0
            | false => rw [hCmp] at hRes; exact Option.some.inj hRes ▸ hPa
  have hBindCheck : ∀ (oE : Option (List Box2DUm)) (fW : List Box2DUm → Option (List Box2DUm))
      (pr : List Box2DUm × List Box2DUm),
      (match oE with
       | none => none
       | some cE => checkParallelPairOpt b.gndPour.pourBox obs gBox (gndRightSpineBox b) (some cE) (fW cE)) =
        some pr → P pr := by
    intro oE fW pr h
    cases oE with
    | none => exact nomatch h
    | some cE => exact hMk (some cE) (fW cE) pr h
  have hFinal : ∀ (singleBest : List Box2DUm) (o1 o2 o3 : Option (List Box2DUm × List Box2DUm)),
      (∀ pr, o1 = some pr → P pr) → (∀ pr, o2 = some pr → P pr) → (∀ pr, o3 = some pr → P pr) →
      (match mergeParallelPairOpt (mergeParallelPairOpt o1 o2) o3 with
       | none => some (singleBest, none)
       | some (x1, x2) =>
         let rPar := parallelResUohm (corridorChainResUohm x1) (corridorChainResUohm x2)
         if Nat.ble rPar (corridorChainResUohm singleBest) then
           some (x1, some x2)
         else
           some (singleBest, none)) = some (c1, some c2) → P (c1, c2) := by
    intro singleBest o1 o2 o3 h1 h2 h3 hRes
    cases hBP : mergeParallelPairOpt (mergeParallelPairOpt o1 o2) o3 with
    | none => rw [hBP] at hRes; exact nomatch hRes
    | some bp =>
      rw [hBP] at hRes
      cases bp with
      | mk x1 x2 =>
        dsimp only at hRes
        cases hLe : Nat.ble (parallelResUohm (corridorChainResUohm x1) (corridorChainResUohm x2))
                            (corridorChainResUohm singleBest) with
        | false => rw [hLe] at hRes; exact nomatch hRes
        | true =>
          rw [hLe] at hRes
          have hPbp := hMerge _ _ (hMerge _ _ h1 h2) h3 (x1, x2) hBP
          have hEq := Option.some.inj hRes
          have hx1 : x1 = c1 := congrArg Prod.fst hEq
          have hx2 : x2 = c2 := Option.some.inj (congrArg Prod.snd hEq)
          rw [← hx1, ← hx2]
          exact hPbp
  unfold findParallelGndCorridorsToSpine at hFound
  cases hSingle : findExpandedGndCorridorToSpine b obs gx gy gBox with
  | none => rw [hSingle] at hFound; exact nomatch hFound
  | some singleBest =>
    rw [hSingle] at hFound; dsimp only at hFound
    exact hFinal singleBest _ _ _ (hMk _ _) (hBindCheck _ _) (hBindCheck _ _) hFound

/-- Worst-case certified `105°C` maximal-width expanded copper corridor resistance (µΩ) from any
    bottom-layer `GND` contact to `gndRightSpineBox b` (`0` if no contacts). -/
def excisedGndMaxContactToSpineResUohm (b : RoutedPcbaBoard) : Nat :=
  let obs := excisedPourObstacles b
  (gndBotContactPoints b).foldl (fun acc pt =>
    match findExpandedGndCorridorToSpine b obs pt.1 pt.2.1 pt.2.2 with
    | none => acc
    | some ch =>
      let r := corridorChainResUohm ch
      if Nat.ble acc r then r else acc) 0

/-- Conservative certified worst-case pairwise `105°C` ground-return resistance upper bound (µΩ)
    between ANY two bottom-layer `GND` contacts on board `b` (using maximal-width expanded corridors
    and the maximal-width expanded right copper spine). -/
def excisedGndMaxPairwiseResUohm (b : RoutedPcbaBoard) : Nat :=
  2 * excisedGndMaxContactToSpineResUohm b + corridorRectResUohm (gndExpandedRightSpineBox b)

/-- Worst-case certified `105°C` parallel 2-corridor interior-disjoint copper resistance (µΩ)
    from any bottom-layer `GND` contact to `gndRightSpineBox b` (falling back cleanly to the single
    expanded corridor resistance whenever only 1 path exists). -/
def excisedGndMaxParallelContactResUohm (b : RoutedPcbaBoard) : Nat :=
  let obs := excisedPourObstacles b
  (gndBotContactPoints b).foldl (fun acc pt =>
    match findParallelGndCorridorsToSpine b obs pt.1 pt.2.1 pt.2.2 with
    | none => acc
    | some (c1, none) =>
      let r := corridorChainResUohm c1
      if Nat.ble acc r then r else acc
    | some (c1, some c2) =>
      let r := parallelResUohm (corridorChainResUohm c1) (corridorChainResUohm c2)
      if Nat.ble acc r then r else acc) 0

/-- Certified worst-case pairwise `105°C` ground-return resistance upper bound (µΩ) using parallel
    2-corridor interior-disjoint return paths from each contact into the expanded copper spine. -/
def excisedGndMaxParallelPairwiseResUohm (b : RoutedPcbaBoard) : Nat :=
  2 * excisedGndMaxParallelContactResUohm b + corridorRectResUohm (gndExpandedRightSpineBox b)

/-- Executable split-ground immunity certificate: verifies that `gndRightSpineBox b` lies strictly
    inside `pourBox \ ⋃(antipads ∪ M3 holes)` AND every bottom-layer `GND` contact (`GND` via or
    `GND` THT plated barrel) has an explicit unobstructed geometric copper corridor inside
    `pourBox \ ⋃(antipads ∪ M3 holes)` reaching `gndRightSpineBox b`! -/
def checkExcisedGndPourConnectivityBool (b : RoutedPcbaBoard) : Bool :=
  let pb := b.gndPour.pourBox
  let obs := excisedPourObstacles b
  let rSpine := gndRightSpineBox b
  boxUnobstructedInPourBool pb obs rSpine &&
  (gndBotContactPoints b).all (fun pt =>
    (findGndCorridorToSpine b obs pt.1 pt.2.1 pt.2.2).isSome)

/-- Constructive `Prop`-level path-connectedness of a chain of unobstructed copper rectangles
    lying strictly inside `pourBox \ ⋃ obstacles`. -/
def CopperChainContiguous : List Box2DUm → Prop
  | [] => True
  | [_] => True
  | r1 :: r2 :: rest => boxDisjointBool r1 r2 = false ∧ CopperChainContiguous (r2 :: rest)

def ExcisedPourCorridorPath (pourBox : Box2DUm) (obs : List Box2DUm)
    (g1 g2 : Box2DUm) (chain : List Box2DUm) : Prop :=
  ∃ r0 rest, chain = r0 :: rest ∧
    boxDisjointBool g1 r0 = false ∧
    boxDisjointBool (lastBoxD r0 rest) g2 = false ∧
    (∀ r, r ∈ chain →
      400 ≤ boxMinSpanUm r ∧
      boxContainedBool r pourBox = true ∧
      ∀ o, o ∈ obs → boxDisjointBool r o = true) ∧
    CopperChainContiguous chain

/-- **Zero-Axiom Low-Impedance Split-Ground Immunity Theorem (`checkExcisedGndPourConnectivityBool_certifies_path_connected`)**:
    Whenever `checkExcisedGndPourConnectivityBool b = true`, for **ANY** two bottom-layer `GND`
    contacts `g₁, g₂` (vias or THT plated barrels) on board `b`, there exists an explicit finite
    contiguous chain of axis-aligned copper rectangles strictly contained inside `b.gndPour.pourBox`,
    strictly disjoint from **every** `%LPC*%` antipad AND **every** M3 NPTH drill hole, with
    **certified IPC-2152 neck width `≥ 400 µm` on every segment** AND bounded `105°C` series copper
    return resistance `corridorChainResUohm chain ≤ excisedGndMaxPairwiseResUohm b` (`0` axioms!). -/
theorem checkExcisedGndPourConnectivityBool_certifies_lowZ_path_connected
    (b : RoutedPcbaBoard)
    (hConn : checkExcisedGndPourConnectivityBool b = true) :
    ∀ p1 p2, p1 ∈ gndBotContactPoints b → p2 ∈ gndBotContactPoints b →
      ∃ chain : List Box2DUm,
        ExcisedPourCorridorPath b.gndPour.pourBox (excisedPourObstacles b) p1.2.2 p2.2.2 chain ∧
        corridorChainResUohm chain ≤ excisedGndMaxPairwiseResUohm b := by
  have hBleToLe : ∀ (m n : Nat), Nat.ble m n = true → m ≤ n := by
    intro m; induction m with
    | zero => intro n _; exact Nat.zero_le n
    | succ m0 ih => intro n h; cases n with | zero => exact nomatch h | succ n0 => exact Nat.succ_le_succ (ih n0 h)
  have hBleFalseGt : ∀ (m n : Nat), Nat.ble m n = false → n ≤ m := by
    intro m; induction m with
    | zero => intro n h; cases n <;> exact nomatch h
    | succ m0 ih => intro n h; cases n with | zero => exact Nat.zero_le _ | succ n0 => exact Nat.succ_le_succ (ih n0 h)
  have hDisjSymm : ∀ a c : Box2DUm, boxDisjointBool a c = boxDisjointBool c a := fun a c => by
    unfold boxDisjointBool
    cases intLtBool a.x2 c.x1 <;> cases intLtBool c.x2 a.x1 <;>
    cases intLtBool a.y2 c.y1 <;> cases intLtBool c.y2 a.y1 <;> rfl
  have hAnd : ∀ {x y : Bool}, (x && y) = true → x = true ∧ y = true := fun {x y} h => by
    cases x with | false => exact nomatch h | true => exact ⟨rfl, h⟩
  have hNotTrue : ∀ {x : Bool}, (!x) = true → x = false := fun {x} h => by
    cases x with | false => rfl | true => exact nomatch h
  have hAllMem : ∀ {α : Type} (p : α → Bool) (xs : List α), xs.all p = true → ∀ x, x ∈ xs → p x = true := by
    intro α p xs; induction xs with
    | nil => intro _ _ h; exact nomatch h
    | cons a tl ih =>
      intro hAll x hx
      dsimp only [List.all] at hAll
      have ⟨ha, htl⟩ := hAnd hAll
      cases hx with | head => exact ha | tail _ h => exact ih htl x h
  have hFindSome : ∀ {α : Type} (p : α → Bool) (xs : List α) {y : α},
      xs.find? p = some y → p y = true := by
    intro α p xs; induction xs with
    | nil => intro _ h; exact nomatch h
    | cons a tl ih =>
      intro y h; dsimp only [List.find?] at h
      cases hpa : p a with
      | true => rw [hpa] at h; exact Option.some.inj h ▸ hpa
      | false => rw [hpa] at h; exact ih h
  have hContigSound : ∀ (ls : List Box2DUm),
      copperChainContiguousBool ls = true → CopperChainContiguous ls := by
    intro ls; induction ls with
    | nil => intro _; exact trivial
    | cons r1 rest ih =>
      cases rest with
      | nil => intro _; exact trivial
      | cons r2 tl =>
        intro h; dsimp only [copperChainContiguousBool] at h
        have ⟨hAdj, hTl⟩ := hAnd h
        exact ⟨hNotTrue hAdj, ih hTl⟩
  have hContigAppend : ∀ (a : Box2DUm) (xs ys : List Box2DUm) (b0 : Box2DUm),
      CopperChainContiguous (a :: xs) →
      CopperChainContiguous (b0 :: ys) →
      boxDisjointBool (lastBoxD a xs) b0 = false →
      CopperChainContiguous ((a :: xs) ++ (b0 :: ys)) := by
    intro a xs ys b0
    induction xs generalizing a with
    | nil =>
      intro _ hY hLink
      exact ⟨hLink, hY⟩
    | cons x1 xr ih =>
      intro hX hY hLink
      dsimp only [CopperChainContiguous] at hX
      exact ⟨hX.1, ih x1 hX.2 hY hLink⟩
  have hLastBoxDAppend : ∀ (a : Box2DUm) (xs : List Box2DUm) (b0 : Box2DUm) (ys : List Box2DUm),
      lastBoxD a (xs ++ (b0 :: ys)) = lastBoxD b0 ys := by
    intro a xs b0 ys
    induction xs generalizing a with
    | nil => rfl
    | cons x xr ih => exact ih x
  have hRevContig : ∀ (ls : List Box2DUm),
      CopperChainContiguous ls → CopperChainContiguous ls.reverse := by
    have hAux : ∀ (ls acc : List Box2DUm),
        CopperChainContiguous ls →
        CopperChainContiguous acc →
        (∀ x xs y ys, ls = x :: xs → acc = y :: ys → boxDisjointBool x y = false) →
        CopperChainContiguous (List.reverseAux ls acc) := by
      intro ls; induction ls with
      | nil => intro acc _ hAcc _; exact hAcc
      | cons x xs ih =>
        intro acc hLs hAcc hBridge
        cases xs with
        | nil =>
          cases acc with
          | nil => exact trivial
          | cons y ys => exact ⟨hBridge x [] y ys rfl rfl, hAcc⟩
        | cons x2 xr =>
          dsimp only [CopperChainContiguous] at hLs
          apply ih (x :: acc) hLs.2
          · cases acc with
            | nil => exact trivial
            | cons y ys => exact ⟨hBridge x (x2 :: xr) y ys rfl rfl, hAcc⟩
          · intro a1 a1s b1 b1s h1 h2
            cases h1; cases h2
            exact (hDisjSymm x2 x).trans hLs.1
    intro ls hLs
    exact hAux ls [] hLs trivial (fun _ _ _ _ _ h => nomatch h)
  have hRevMem : ∀ (ls : List Box2DUm) (x : Box2DUm), x ∈ ls.reverse → x ∈ ls := by
    have hAux : ∀ (ls acc : List Box2DUm) (x : Box2DUm), x ∈ List.reverseAux ls acc → x ∈ ls ∨ x ∈ acc := by
      intro ls; induction ls with
      | nil => intro acc x hx; exact .inr hx
      | cons a tl ih =>
        intro acc x hx
        cases ih (a :: acc) x hx with
        | inl h => exact .inl (.tail a h)
        | inr h => cases h with | head => exact .inl (.head tl) | tail _ ht => exact .inr ht
    intro ls x hx
    cases hAux ls [] x hx with | inl h => exact h | inr h => exact nomatch h
  have hRevEndpoints : ∀ (a : Box2DUm) (rest : List Box2DUm),
      ∃ rTail, (a :: rest).reverse = (lastBoxD a rest) :: rTail ∧ lastBoxD (lastBoxD a rest) rTail = a := by
    intro a rest
    have hLastBoxD_snoc : ∀ (xs : List Box2DUm) (a0 z : Box2DUm),
        lastBoxD a0 (xs ++ [z]) = z := by
      intro xs; induction xs with
      | nil => intro _ _; rfl
      | cons x xr ih => intro _ z; exact ih x z
    induction rest generalizing a with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons b bs ih =>
      have ⟨rt, hEq, _⟩ := ih b
      have hSplit : (a :: b :: bs).reverse = (b :: bs).reverse ++ [a] := by
        have hAux : ∀ (ls acc : List Box2DUm),
            List.reverseAux ls (acc ++ [a]) = List.reverseAux ls acc ++ [a] := by
          intro ls; induction ls with
          | nil => intro _; rfl
          | cons x xr ihL => intro acc; exact ihL (x :: acc)
        exact hAux (b :: bs) []
      rw [hSplit, hEq]
      exact ⟨rt ++ [a], rfl, hLastBoxD_snoc rt (lastBoxD b bs) a⟩
  have hMemApp : ∀ (l1 l2 : List Box2DUm) (x : Box2DUm), x ∈ l1 ++ l2 → x ∈ l1 ∨ x ∈ l2 := by
    intro l1; induction l1 with
    | nil => intro _ _ h; exact .inr h
    | cons a tl ih =>
      intro l2 x hx; cases hx with
      | head => exact .inl (.head tl)
      | tail _ ht => cases ih l2 x ht with | inl h1 => exact .inl (.tail a h1) | inr h2 => exact .inr h2
  have hMaxFoldLe : ∀ (pts : List (Int × Int × Box2DUm)) (acc : Nat),
      acc ≤ pts.foldl (fun a pt =>
        match findExpandedGndCorridorToSpine b (excisedPourObstacles b) pt.1 pt.2.1 pt.2.2 with
        | none => a
        | some ch => let r := corridorChainResUohm ch; if Nat.ble a r then r else a) acc ∧
      ∀ pt ch, pt ∈ pts →
        findExpandedGndCorridorToSpine b (excisedPourObstacles b) pt.1 pt.2.1 pt.2.2 = some ch →
        corridorChainResUohm ch ≤ pts.foldl (fun a pt =>
          match findExpandedGndCorridorToSpine b (excisedPourObstacles b) pt.1 pt.2.1 pt.2.2 with
          | none => a
          | some ch => let r := corridorChainResUohm ch; if Nat.ble a r then r else a) acc := by
    intro pts; induction pts with
    | nil => intro acc; exact ⟨Nat.le_refl acc, fun _ _ h => nomatch h⟩
    | cons hd tl ih =>
      intro acc
      dsimp only [List.foldl]
      cases hF : findExpandedGndCorridorToSpine b (excisedPourObstacles b) hd.1 hd.2.1 hd.2.2 with
      | none =>
        have ⟨hAccLe, hTlLe⟩ := ih acc
        refine ⟨hAccLe, fun pt ch hMem hPtF => ?_⟩
        cases hMem with
        | head => rw [hF] at hPtF; exact nomatch hPtF
        | tail _ ht => exact hTlLe pt ch ht hPtF
      | some ch0 =>
        dsimp only
        cases hB : Nat.ble acc (corridorChainResUohm ch0) with
        | true =>
          rw [if_pos rfl]
          have ⟨hR0Le, hTlLe⟩ := ih (corridorChainResUohm ch0)
          refine ⟨Nat.le_trans (hBleToLe _ _ hB) hR0Le, fun pt ch hMem hPtF => ?_⟩
          cases hMem with
          | head =>
            rw [hF] at hPtF
            exact Option.some.inj hPtF ▸ hR0Le
          | tail _ ht => exact hTlLe pt ch ht hPtF
        | false =>
          rw [if_neg Bool.noConfusion]
          have ⟨hAccLe, hTlLe⟩ := ih acc
          refine ⟨hAccLe, fun pt ch hMem hPtF => ?_⟩
          cases hMem with
          | head =>
            rw [hF] at hPtF
            exact Option.some.inj hPtF ▸ Nat.le_trans (hBleFalseGt _ _ hB) hAccLe
          | tail _ ht => exact hTlLe pt ch ht hPtF
  unfold checkExcisedGndPourConnectivityBool at hConn
  dsimp only at hConn
  have ⟨hSpineOk, hAllContacts⟩ := hAnd hConn
  have hExpSpineProp := expandVStripToPourMax_contains_and_unobstructed
    b.gndPour.pourBox (excisedPourObstacles b) (gndRightSpineBox b)
  have hSpineExpCont : boxContainedBool (gndRightSpineBox b) (gndExpandedRightSpineBox b) = true :=
    hExpSpineProp.1
  have hSpineExpOk : boxUnobstructedInPourBool b.gndPour.pourBox (excisedPourObstacles b) (gndExpandedRightSpineBox b) = true :=
    hExpSpineProp.2 hSpineOk
  have hUnobSound : ∀ r, boxUnobstructedInPourBool b.gndPour.pourBox (excisedPourObstacles b) r = true →
      400 ≤ boxMinSpanUm r ∧
      boxContainedBool r b.gndPour.pourBox = true ∧
      ∀ o, o ∈ excisedPourObstacles b → boxDisjointBool r o = true := by
    intro r hr
    unfold boxUnobstructedInPourBool at hr
    have ⟨hWC, hD⟩ := hAnd hr
    have ⟨hW, hC⟩ := hAnd hWC
    exact ⟨hBleToLe _ _ hW, hC, hAllMem _ _ hD⟩
  have hExtractChain : ∀ pt, pt ∈ gndBotContactPoints b →
      ∃ r0 rest,
        boxDisjointBool pt.2.2 r0 = false ∧
        boxDisjointBool (lastBoxD r0 rest) (gndExpandedRightSpineBox b) = false ∧
        (∀ r, r ∈ r0 :: rest →
          400 ≤ boxMinSpanUm r ∧
          boxContainedBool r b.gndPour.pourBox = true ∧
          ∀ o, o ∈ excisedPourObstacles b → boxDisjointBool r o = true) ∧
        CopperChainContiguous (r0 :: rest) ∧
        corridorChainResUohm (r0 :: rest) ≤ excisedGndMaxContactToSpineResUohm b := by
    intro pt hpt
    have hSome := hAllMem _ _ hAllContacts pt hpt
    cases hSeed : findGndCorridorToSpine b (excisedPourObstacles b) pt.1 pt.2.1 pt.2.2 with
    | none => rw [hSeed] at hSome; exact nomatch hSome
    | some _ =>
      cases hF : findExpandedGndCorridorToSpine b (excisedPourObstacles b) pt.1 pt.2.1 pt.2.2 with
      | none =>
        unfold findExpandedGndCorridorToSpine at hF
        rw [hSeed] at hF
        exact nomatch hF
      | some ch =>
        have hValid := findExpandedGndCorridorToSpine_sound b (excisedPourObstacles b) pt.1 pt.2.1 pt.2.2 ch hF
        have hResLe : corridorChainResUohm ch ≤ excisedGndMaxContactToSpineResUohm b :=
          (hMaxFoldLe (gndBotContactPoints b) 0).2 pt ch hpt hF
        cases ch with
        | nil => exact nomatch hValid
        | cons r0 rest =>
          unfold validCopperCorridorBool at hValid
          have ⟨h123, hContB⟩ := hAnd hValid
          have ⟨h12, hAllU⟩ := hAnd h123
          have ⟨hStart, hEnd⟩ := hAnd h12
          have hEndExp : boxDisjointBool (lastBoxD r0 rest) (gndExpandedRightSpineBox b) = false :=
            (hDisjSymm _ _).trans (boxDisjointBool_false_of_contained_left hSpineExpCont
              ((hDisjSymm _ _).trans (hNotTrue hEnd)))
          exact ⟨r0, rest, hNotTrue hStart, hEndExp,
            fun r hr => hUnobSound r (hAllMem _ _ hAllU r hr), hContigSound _ hContB, hResLe⟩
  intro p1 p2 hp1 hp2
  have ⟨a0, as, hAStart, hAEnd, hAUnob, hACont, hARes⟩ := hExtractChain p1 hp1
  have ⟨b0, bs, hBStart, hBEnd, hBUnob, hBCont, hBRes⟩ := hExtractChain p2 hp2
  have ⟨bRevTail, hBRevEq, hBRevLast⟩ := hRevEndpoints b0 bs
  let spine := gndExpandedRightSpineBox b
  let fullTail : List Box2DUm := as ++ (spine :: (lastBoxD b0 bs) :: bRevTail)
  refine ⟨a0 :: fullTail, ⟨a0, fullTail, rfl, hAStart, ?_, ?_, ?_⟩, ?_⟩
  · change boxDisjointBool (lastBoxD a0 fullTail) p2.2.2 = false
    dsimp only [fullTail]
    rw [hLastBoxDAppend a0 as spine ((lastBoxD b0 bs) :: bRevTail)]
    change boxDisjointBool (lastBoxD (lastBoxD b0 bs) bRevTail) p2.2.2 = false
    rw [hBRevLast, hDisjSymm]
    exact hBStart
  · intro r hr
    cases hr with
    | head => exact hAUnob a0 (.head as)
    | tail _ htl =>
      cases hMemApp as (spine :: (lastBoxD b0 bs) :: bRevTail) r htl with
      | inl hInA => exact hAUnob r (.tail a0 hInA)
      | inr hInS =>
        cases hInS with
        | head => exact hUnobSound spine hSpineExpOk
        | tail _ hInRev =>
          have hInRev' : r ∈ (b0 :: bs).reverse := hBRevEq.symm ▸ hInRev
          exact hBUnob r (hRevMem (b0 :: bs) r hInRev')
  · change CopperChainContiguous ((a0 :: as) ++ (spine :: (lastBoxD b0 bs) :: bRevTail))
    apply hContigAppend a0 as ((lastBoxD b0 bs) :: bRevTail) spine hACont
    · refine ⟨(hDisjSymm spine (lastBoxD b0 bs)).trans hBEnd, ?_⟩
      have hRC := hRevContig (b0 :: bs) hBCont
      rw [hBRevEq] at hRC
      exact hRC
    · exact hAEnd
  · change corridorChainResUohm ((a0 :: as) ++ (spine :: (lastBoxD b0 bs) :: bRevTail)) ≤
      excisedGndMaxPairwiseResUohm b
    rw [corridorChainResUohm_append]
    change corridorChainResUohm (a0 :: as) +
        (corridorRectResUohm spine + corridorChainResUohm ((lastBoxD b0 bs) :: bRevTail)) ≤
      2 * excisedGndMaxContactToSpineResUohm b + corridorRectResUohm spine
    rw [← hBRevEq, corridorChainResUohm_reverse]
    have h2 : 2 * excisedGndMaxContactToSpineResUohm b =
        excisedGndMaxContactToSpineResUohm b + excisedGndMaxContactToSpineResUohm b := by
      rw [Nat.two_mul]
    rw [h2, Nat.add_comm (corridorRectResUohm spine) (corridorChainResUohm (b0 :: bs)),
        ← Nat.add_assoc]
    exact Nat.add_le_add_right (Nat.add_le_add hARes hBRes) (corridorRectResUohm spine)

/-- Backward-compatible projection certifying geometric `≥ 400 µm` corridor path-connectedness (`0` axioms). -/
theorem checkExcisedGndPourConnectivityBool_certifies_path_connected
    (b : RoutedPcbaBoard)
    (hConn : checkExcisedGndPourConnectivityBool b = true) :
    ∀ p1 p2, p1 ∈ gndBotContactPoints b → p2 ∈ gndBotContactPoints b →
      ∃ chain : List Box2DUm,
        ExcisedPourCorridorPath b.gndPour.pourBox (excisedPourObstacles b) p1.2.2 p2.2.2 chain :=
  fun p1 p2 h1 h2 =>
    let ⟨ch, hP, _⟩ := checkExcisedGndPourConnectivityBool_certifies_lowZ_path_connected b hConn p1 p2 h1 h2
    ⟨ch, hP⟩

end TurnkeyPcba

end AxiomaticCircuits
