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

end TurnkeyPcba

end AxiomaticCircuits
